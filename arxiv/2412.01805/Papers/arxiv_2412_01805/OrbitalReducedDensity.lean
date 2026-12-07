module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Liebert, Federico Castillo,
   Jean-Philippe Labbé, Tomasz Maciazek, Christian Schilling, "Solving one-body ensemble
   N-representability problems with spin", arXiv:2412.01805 (v2),
   https://arxiv.org/abs/2412.01805v2, DOI: https://doi.org/10.22331/q-2025-12-02-1921. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Quantum.EnsembleVariational
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2412_01805.FermionUnitaryAction
public import Papers.arxiv_2412_01805.SpinConfigDecomp

import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.LinearAlgebra.Trace
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# Orbital Reduced Density Matrices, Spin-Block Diagonality, and `U(d)` Covariance

Formalization of Sections 2.1–2.2, 3.1, and Figure 1 of Liebert–Castillo–Labbé–Maciazek–Schilling
(`arXiv:2412.01805v2`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Full 1RDM, spin-block diagonality (`Eq. (7)`), and orbital 1RDM (`Eqs. (8)–(11)`)**:
   `fullOneRDM`, `fullOneRDM_comm_spinSz_eq_zero`, `orbitalRDM`,
   `orbitalRDM_eq_sum_spinBlocks`, `trace_orbitalRDM_eq`, and `orbitalRDM_uOrbLift_conj`.
2. **Symmetry-sector matrix bridge via `spinConfigBasis`**: `sectorUGenMat`, `sectorOpOfMatrix`,
   `sectorEmbedOp`, `sectorOrbitalRDM`, `sectorOrbitalRDM_eq_orbitalRDM`, `sectorOrbitalRDMLin`,
   Hermiticity `sectorOrbitalRDMLin_isHermitian`, positivity `sectorOrbitalRDMLin_posSemidef`,
   trace normalization `trace_sectorOrbitalRDM_eq`, and `sectorOrbitalRDMLin_uOrbLiftSector_conj`.
3. **Pure and ensemble spin states and orbital 1RDM sets (Fig. 1, `Eqs. (5), (14)–(19)`)**:
   `pureSpinStates`, `ensembleSpinStates`, `pureState_w0_iff_rank_one_proj`,
   `convexHull_pureSpinStates_eq`, `fixedSpecOrbitalRDMs`, `relaxedOrbitalRDMs`,
   `convexHull_fixedSpecOrbitalRDMs_eq`, `isCompact_relaxedOrbitalRDMs`, `U(d)` invariance
   (`unitary_conj_mem_fixedSpecOrbitalRDMs_iff`, `unitary_conj_mem_relaxedOrbitalRDMs_iff`), and
   `twoM`-independence (`fixedSpecOrbitalRDMs_indep_twoM`, `relaxedOrbitalRDMs_indep_twoM`).

## Source correspondence

* `w-spin-v5quantum.tex` (`arXiv:2412.01805v2`), Section 2.1, Section 2.2
  (`w-spin-v5quantum.tex:220`, Figure 1), and Section 3.1 (`M`-independence).

## Formalization Notes

None in this module; see `ConfigurationPoset.lean`.
-/

public section

open scoped ComplexOrder InnerProductSpace Matrix

namespace Papers.arxiv_2412_01805

open Finset

section FullAndOrbitalOneRDM

private lemma fin2_cases_local (x : Fin 2) : x = 0 ∨ x = 1 := by revert x; decide

/-- Full spin-orbital one-body reduced density matrix (`γ_{p,q} = Tr_N[f_q^† f_p Γ]`). -/
noncomputable def fullOneRDM (N d : ℕ)
    (Γ : FermionHilbertSpace N d →ₗ[ℂ] FermionHilbertSpace N d) :
    Matrix (SpinOrbital d) (SpinOrbital d) ℂ :=
  fun p q ↦ LinearMap.trace ℂ (FermionHilbertSpace N d) (oneBodyFermionOp N d q p ∘ₗ Γ)

/-- Definitional unfolding of `fullOneRDM`. -/
theorem fullOneRDM_def (N d : ℕ) (Γ : FermionHilbertSpace N d →ₗ[ℂ] FermionHilbertSpace N d) :
    fullOneRDM N d Γ =
      fun p q ↦ LinearMap.trace ℂ (FermionHilbertSpace N d) (oneBodyFermionOp N d q p ∘ₗ Γ) := by
  rfl

/-- Coordinate evaluation of `fullOneRDM`. -/
@[simp, grind =]
theorem fullOneRDM_apply (N d : ℕ) (Γ : FermionHilbertSpace N d →ₗ[ℂ] FermionHilbertSpace N d)
    (p q : SpinOrbital d) :
    fullOneRDM N d Γ p q =
      LinearMap.trace ℂ (FermionHilbertSpace N d) (oneBodyFermionOp N d q p ∘ₗ Γ) := by
  rfl

private lemma spinSzOp_comm_oneBody_of_ne (N d : ℕ) (i j : Fin d) (σ τ : Fin 2) (hne : σ ≠ τ) :
    spinSzOp N d ∘ₗ oneBodyFermionOp N d (toLex (j, τ)) (toLex (i, σ)) -
        oneBodyFermionOp N d (toLex (j, τ)) (toLex (i, σ)) ∘ₗ spinSzOp N d =
      (if τ = 0 then (1 : ℂ) else -1) •
        oneBodyFermionOp N d (toLex (j, τ)) (toLex (i, σ)) := by
  have hcomp_sum : ∀ f : Fin d → FermionHilbertSpace N d →ₗ[ℂ] FermionHilbertSpace N d,
      (∑ k : Fin d, f k) ∘ₗ oneBodyFermionOp N d (toLex (j, τ)) (toLex (i, σ)) -
        oneBodyFermionOp N d (toLex (j, τ)) (toLex (i, σ)) ∘ₗ (∑ k : Fin d, f k) =
      ∑ k : Fin d, (f k ∘ₗ oneBodyFermionOp N d (toLex (j, τ)) (toLex (i, σ)) -
        oneBodyFermionOp N d (toLex (j, τ)) (toLex (i, σ)) ∘ₗ f k) := fun f ↦ by
    simp only [← Module.End.mul_eq_comp, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [spinSzOp_def, LinearMap.smul_comp, LinearMap.comp_smul, ← smul_sub, hcomp_sum]
  have hterm : ∀ k : Fin d,
      (oneBodyFermionOp N d (toLex (k, 0)) (toLex (k, 0)) -
          oneBodyFermionOp N d (toLex (k, 1)) (toLex (k, 1))) ∘ₗ
        oneBodyFermionOp N d (toLex (j, τ)) (toLex (i, σ)) -
      oneBodyFermionOp N d (toLex (j, τ)) (toLex (i, σ)) ∘ₗ
        (oneBodyFermionOp N d (toLex (k, 0)) (toLex (k, 0)) -
          oneBodyFermionOp N d (toLex (k, 1)) (toLex (k, 1))) =
      (if τ = 0 then
          (if k = j then oneBodyFermionOp N d (toLex (j, 0)) (toLex (i, 1)) else 0) +
          (if i = k then oneBodyFermionOp N d (toLex (j, 0)) (toLex (i, 1)) else 0)
        else
          -((if k = j then oneBodyFermionOp N d (toLex (j, 1)) (toLex (i, 0)) else 0) +
            (if i = k then oneBodyFermionOp N d (toLex (j, 1)) (toLex (i, 0)) else 0))) := by
    intro k
    rw [LinearMap.sub_comp, LinearMap.comp_sub, sub_sub_sub_comm,
      oneBodyFermionOp_comp_sub_comm, oneBodyFermionOp_comp_sub_comm]
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    rcases fin2_cases_local σ with rfl | rfl <;> rcases fin2_cases_local τ with rfl | rfl
    · exact absurd rfl hne
    · simp only [toLex_inj, Prod.mk.injEq, h01, h10, and_false, and_true, ite_false,
        sub_zero, zero_sub]
      rcases eq_or_ne k j with rfl | hkj <;> rcases eq_or_ne i k with rfl | hik
      · simp; abel
      · simp [hik]
      · simp [hkj]
      · simp [hkj, hik]
    · simp only [toLex_inj, Prod.mk.injEq, h10, and_false, and_true, ite_true, ite_false,
        sub_zero, zero_sub]
      rcases eq_or_ne k j with rfl | hkj <;> rcases eq_or_ne i k with rfl | hik
      · simp
      · simp [hik]
      · simp [hkj]
      · simp [hkj, hik]
    · exact absurd rfl hne
  simp_rw [hterm]
  rcases fin2_cases_local σ with rfl | rfl <;> rcases fin2_cases_local τ with rfl | rfl
  · exact absurd rfl hne
  · simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, Finset.sum_neg_distrib,
      Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ← two_smul ℂ]
    rw [smul_neg, smul_smul]; norm_num
  · simp only [↓reduceIte, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ← two_smul ℂ, smul_smul]; norm_num
  · exact absurd rfl hne

/-- Any `S_z`-commuting operator has vanishing spin-flip blocks in its full 1RDM (`Eq. (7)`). -/
theorem fullOneRDM_eq_zero_of_ne_spin {N d : ℕ}
    {Γ : FermionHilbertSpace N d →ₗ[ℂ] FermionHilbertSpace N d}
    (hcomm : spinSzOp N d ∘ₗ Γ = Γ ∘ₗ spinSzOp N d) (i j : Fin d) {σ τ : Fin 2} (hne : σ ≠ τ) :
    fullOneRDM N d Γ (toLex (i, σ)) (toLex (j, τ)) = 0 := by
  have htr_comm : LinearMap.trace ℂ (FermionHilbertSpace N d)
      ((spinSzOp N d ∘ₗ oneBodyFermionOp N d (toLex (j, τ)) (toLex (i, σ)) -
        oneBodyFermionOp N d (toLex (j, τ)) (toLex (i, σ)) ∘ₗ spinSzOp N d) ∘ₗ Γ) = 0 := by
    rw [LinearMap.sub_comp, map_sub,
      LinearMap.comp_assoc Γ (oneBodyFermionOp N d _ _) (spinSzOp N d),
      LinearMap.trace_comp_comm' (oneBodyFermionOp N d _ _ ∘ₗ Γ) (spinSzOp N d),
      LinearMap.comp_assoc (spinSzOp N d) Γ (oneBodyFermionOp N d _ _), ← hcomm,
      ← LinearMap.comp_assoc Γ (spinSzOp N d) (oneBodyFermionOp N d _ _), sub_self]
  rw [spinSzOp_comm_oneBody_of_ne N d i j σ τ hne, LinearMap.smul_comp, map_smul, smul_eq_mul,
    ← fullOneRDM_apply] at htr_comm
  have hc : (if τ = 0 then (1 : ℂ) else -1) ≠ 0 := by split_ifs <;> norm_num
  exact (mul_eq_zero.mp htr_comm).resolve_left hc

/-- Spin-block diagonality of the full 1RDM (`Eq. (7)`): if `[S_z, Γ] = 0`, then the `αβ` and
`βα` off-diagonal spin blocks vanish identically. -/
theorem fullOneRDM_comm_spinSz_eq_zero {N d : ℕ}
    {Γ : FermionHilbertSpace N d →ₗ[ℂ] FermionHilbertSpace N d}
    (hcomm : spinSzOp N d ∘ₗ Γ = Γ ∘ₗ spinSzOp N d) (i j : Fin d) :
    fullOneRDM N d Γ (toLex (i, 0)) (toLex (j, 1)) = 0 ∧
      fullOneRDM N d Γ (toLex (i, 1)) (toLex (j, 0)) = 0 :=
  ⟨fullOneRDM_eq_zero_of_ne_spin hcomm i j (by decide),
    fullOneRDM_eq_zero_of_ne_spin hcomm i j (by decide)⟩

/-- Spin-traced orbital 1RDM map `μ(Γ)_{ij} = Tr_N[E_{ij} Γ]` (`Eqs. (9)–(11)`). -/
noncomputable def orbitalRDM (N d : ℕ)
    (Γ : FermionHilbertSpace N d →ₗ[ℂ] FermionHilbertSpace N d) : Matrix (Fin d) (Fin d) ℂ :=
  fun i j ↦ LinearMap.trace ℂ (FermionHilbertSpace N d) (uGenOp N d i j ∘ₗ Γ)

/-- Definitional unfolding of `orbitalRDM`. -/
theorem orbitalRDM_def (N d : ℕ) (Γ : FermionHilbertSpace N d →ₗ[ℂ] FermionHilbertSpace N d) :
    orbitalRDM N d Γ =
      fun i j ↦ LinearMap.trace ℂ (FermionHilbertSpace N d) (uGenOp N d i j ∘ₗ Γ) := by
  rfl

/-- Coordinate evaluation of `orbitalRDM`. -/
@[simp, grind =]
theorem orbitalRDM_apply (N d : ℕ) (Γ : FermionHilbertSpace N d →ₗ[ℂ] FermionHilbertSpace N d)
    (i j : Fin d) :
    orbitalRDM N d Γ i j =
      LinearMap.trace ℂ (FermionHilbertSpace N d) (uGenOp N d i j ∘ₗ Γ) := by
  rfl

/-- `Eqs. (8)–(10)`: the orbital 1RDM equals the spin trace `γ_{αα} + γ_{ββ}` of `fullOneRDM`. -/
theorem orbitalRDM_eq_sum_spinBlocks (N d : ℕ)
    (Γ : FermionHilbertSpace N d →ₗ[ℂ] FermionHilbertSpace N d) (i j : Fin d) :
    orbitalRDM N d Γ i j =
      fullOneRDM N d Γ (toLex (i, 0)) (toLex (j, 0)) +
        fullOneRDM N d Γ (toLex (i, 1)) (toLex (j, 1)) := by
  rw [orbitalRDM_apply, uGenOp_def, LinearMap.add_comp, map_add]
  rfl

/-- Trace normalization of the orbital 1RDM: `Tr[μ(Γ)] = N Tr[Γ]`. -/
theorem trace_orbitalRDM_eq (N d : ℕ) (Γ : FermionHilbertSpace N d →ₗ[ℂ] FermionHilbertSpace N d) :
    (orbitalRDM N d Γ).trace = (N : ℂ) * LinearMap.trace ℂ (FermionHilbertSpace N d) Γ :=
  sum_trace_uGenOp_diag_comp N d Γ

/-- Orbital `U(d)` covariance of `μ`: conjugating `Γ` by `uOrbLift N d U` conjugates `orbitalRDM`
by `U`. -/
theorem orbitalRDM_uOrbLift_conj (N d : ℕ) (U : Matrix.unitaryGroup (Fin d) ℂ)
    (Γ : FermionHilbertSpace N d →ₗ[ℂ] FermionHilbertSpace N d) :
    orbitalRDM N d ((uOrbLift N d U).toLinearMap ∘ₗ Γ ∘ₗ (uOrbLift N d U).symm.toLinearMap) =
      U.1 * orbitalRDM N d Γ * star U.1 := by
  refine Matrix.ext fun i j ↦ ?_
  rw [orbitalRDM_apply,
    ← LinearMap.comp_assoc (uOrbLift N d U).symm.toLinearMap Γ (uOrbLift N d U).toLinearMap,
    ← LinearMap.comp_assoc (uOrbLift N d U).symm.toLinearMap
      ((uOrbLift N d U).toLinearMap ∘ₗ Γ) (uGenOp N d i j),
    LinearMap.trace_comp_comm' (uOrbLift N d U).symm.toLinearMap _,
    ← LinearMap.comp_assoc Γ (uOrbLift N d U).toLinearMap (uGenOp N d i j),
    ← LinearMap.comp_assoc Γ (uGenOp N d i j ∘ₗ (uOrbLift N d U).toLinearMap)
      (uOrbLift N d U).symm.toLinearMap,
    uOrbLift_uGenOp_conj]
  have hcomp_sum : ∀ f : Fin d → FermionHilbertSpace N d →ₗ[ℂ] FermionHilbertSpace N d,
      (∑ k : Fin d, f k) ∘ₗ Γ = ∑ k : Fin d, f k ∘ₗ Γ := fun f ↦ by
    simp only [← Module.End.mul_eq_comp, Finset.sum_mul]
  simp only [hcomp_sum, LinearMap.smul_comp, map_sum, map_smul, smul_eq_mul,
    Matrix.mul_apply, Matrix.star_apply, orbitalRDM_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  ring

end FullAndOrbitalOneRDM

section SectorMatrixBridge

private lemma inner_oneBodyFermionOp_eq_inner_fockAnnihilation (N d : ℕ) (p q : SpinOrbital d)
    (ψ φ : FermionHilbertSpace N d) :
    ⟪ψ, oneBodyFermionOp N d p q φ⟫_ℂ =
      ⟪fockAnnihilation (ofLex p).1 (ofLex p).2 (fockEmbed N d ψ),
        fockAnnihilation (ofLex q).1 (ofLex q).2 (fockEmbed N d φ)⟫_ℂ := by
  rw [oneBodyFermionOp_def, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    ← inner_fockEmbed_eq, ← inner_fockAnnihilation_eq]

/-- Matrix representation of the sector-restricted `U(d)` generator `E_{ij}` in
`spinConfigBasis N twoS twoM d hlo hhi hpar`. -/
noncomputable def sectorUGenMat (N twoS : ℕ) (twoM : ℤ) (d : ℕ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ))
    (hpar : Even ((twoS : ℤ) - twoM)) (i j : Fin d) :
    Matrix (SpinConfigState N twoS d) (SpinConfigState N twoS d) ℂ :=
  LinearMap.toMatrix (spinConfigBasis N twoS twoM d hlo hhi hpar).toBasis
    (spinConfigBasis N twoS twoM d hlo hhi hpar).toBasis
    ((uGenOp N d i j).restrict fun _ hv ↦ uGenOp_mem_symmSector i j hv)

/-- Definitional unfolding of `sectorUGenMat`. -/
theorem sectorUGenMat_def (N twoS : ℕ) (twoM : ℤ) (d : ℕ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ))
    (hpar : Even ((twoS : ℤ) - twoM)) (i j : Fin d) :
    sectorUGenMat N twoS twoM d hlo hhi hpar i j =
      LinearMap.toMatrix (spinConfigBasis N twoS twoM d hlo hhi hpar).toBasis
        (spinConfigBasis N twoS twoM d hlo hhi hpar).toBasis
        ((uGenOp N d i j).restrict fun _ hv ↦ uGenOp_mem_symmSector i j hv) := by
  rfl

/-- Matrix entry formula for `sectorUGenMat` as an inner product of `spinConfigBasis` states. -/
theorem sectorUGenMat_apply (N twoS : ℕ) (twoM : ℤ) (d : ℕ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ))
    (hpar : Even ((twoS : ℤ) - twoM)) (i j : Fin d) (s t : SpinConfigState N twoS d) :
    sectorUGenMat N twoS twoM d hlo hhi hpar i j s t =
      ⟪((spinConfigBasis N twoS twoM d hlo hhi hpar s : symmSector N twoS twoM d) :
          FermionHilbertSpace N d),
        uGenOp N d i j ((spinConfigBasis N twoS twoM d hlo hhi hpar t : symmSector N twoS twoM d) :
          FermionHilbertSpace N d)⟫_ℂ := by
  let b := spinConfigBasis N twoS twoM d hlo hhi hpar
  rw [sectorUGenMat_def, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, b.repr_apply_apply]
  rfl

/-- Conjugate transpose symmetry: `(sectorUGenMat ... i j)ᴴ = sectorUGenMat ... j i`. -/
theorem sectorUGenMat_conjTranspose (N twoS : ℕ) (twoM : ℤ) (d : ℕ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ))
    (hpar : Even ((twoS : ℤ) - twoM)) (i j : Fin d) :
    (sectorUGenMat N twoS twoM d hlo hhi hpar i j)ᴴ =
      sectorUGenMat N twoS twoM d hlo hhi hpar j i := by
  refine Matrix.ext fun s t ↦ ?_
  rw [Matrix.conjTranspose_apply, sectorUGenMat_apply, sectorUGenMat_apply, RCLike.star_def,
    inner_conj_symm, inner_uGenOp_eq]

/-- Diagonal generators `E_{ii}` are diagonal in `spinConfigBasis` with entries `s.1.1.occ i`. -/
theorem sectorUGenMat_diag (N twoS : ℕ) (twoM : ℤ) (d : ℕ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ))
    (hpar : Even ((twoS : ℤ) - twoM)) (i : Fin d) :
    sectorUGenMat N twoS twoM d hlo hhi hpar i i =
      Matrix.diagonal (fun s : SpinConfigState N twoS d ↦ (s.1.1.occ i : ℂ)) := by
  let b := spinConfigBasis N twoS twoM d hlo hhi hpar
  refine Matrix.ext fun s t ↦ ?_
  rw [sectorUGenMat_apply, uGenOp_diag_spinConfigBasis, inner_smul_right]
  change (t.1.1.occ i : ℂ) * ⟪b s, b t⟫_ℂ = _
  rw [orthonormal_iff_ite.mp b.orthonormal s t]
  by_cases hst : s = t
  · subst hst; simp
  · simp [hst]

/-- Sum of diagonal generator matrices equals `(N : ℂ) • 1`. -/
theorem sum_sectorUGenMat_diag (N twoS : ℕ) (twoM : ℤ) (d : ℕ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ))
    (hpar : Even ((twoS : ℤ) - twoM)) :
    ∑ i : Fin d, sectorUGenMat N twoS twoM d hlo hhi hpar i i = (N : ℂ) • 1 := by
  simp_rw [sectorUGenMat_diag]
  refine Matrix.ext fun s t ↦ ?_
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Matrix.diagonal_apply]
  by_cases hst : s = t
  · subst hst
    simp only [↓reduceIte, mul_one, ← Nat.cast_sum, OrbitalConfig.sum_occ]
  · simp [hst]

/-- Diagonal orbital Hamiltonian `∑ i, η_i E_{ii}` is diagonal in `spinConfigBasis` with
eigenvalues `∑ i, η_i * s.1.1.occVec i`. -/
theorem sum_smul_sectorUGenMat_diag (N twoS : ℕ) (twoM : ℤ) (d : ℕ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ))
    (hpar : Even ((twoS : ℤ) - twoM)) (η : Fin d → ℝ) :
    ∑ i : Fin d, (η i : ℂ) • sectorUGenMat N twoS twoM d hlo hhi hpar i i =
      Matrix.diagonal
        (fun s : SpinConfigState N twoS d ↦ ((∑ i : Fin d, η i * s.1.1.occVec i : ℝ) : ℂ)) := by
  simp_rw [sectorUGenMat_diag]
  refine Matrix.ext fun s t ↦ ?_
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply]
  by_cases hst : s = t
  · subst hst
    simp only [↓reduceIte, Complex.ofReal_sum, Complex.ofReal_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [OrbitalConfig.occVec_apply, Complex.ofReal_natCast]
  · simp [hst]

/-- Linear operator on `symmSector N twoS twoM d` represented by matrix `Γ` in `spinConfigBasis`. -/
noncomputable def sectorOpOfMatrix (N twoS : ℕ) (twoM : ℤ) (d : ℕ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ))
    (hpar : Even ((twoS : ℤ) - twoM))
    (Γ : Matrix (SpinConfigState N twoS d) (SpinConfigState N twoS d) ℂ) :
    ↥(symmSector N twoS twoM d) →ₗ[ℂ] ↥(symmSector N twoS twoM d) :=
  Matrix.toLin (spinConfigBasis N twoS twoM d hlo hhi hpar).toBasis
    (spinConfigBasis N twoS twoM d hlo hhi hpar).toBasis Γ

/-- Definitional unfolding of `sectorOpOfMatrix`. -/
theorem sectorOpOfMatrix_def (N twoS : ℕ) (twoM : ℤ) (d : ℕ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ))
    (hpar : Even ((twoS : ℤ) - twoM))
    (Γ : Matrix (SpinConfigState N twoS d) (SpinConfigState N twoS d) ℂ) :
    sectorOpOfMatrix N twoS twoM d hlo hhi hpar Γ =
      Matrix.toLin (spinConfigBasis N twoS twoM d hlo hhi hpar).toBasis
        (spinConfigBasis N twoS twoM d hlo hhi hpar).toBasis Γ := by
  rfl

/-- Ambient `FermionHilbertSpace N d` operator obtained by extending `sectorOpOfMatrix` by zero
on `(symmSector N twoS twoM d)ᗮ`. -/
noncomputable def sectorEmbedOp (N twoS : ℕ) (twoM : ℤ) (d : ℕ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ))
    (hpar : Even ((twoS : ℤ) - twoM))
    (Γ : Matrix (SpinConfigState N twoS d) (SpinConfigState N twoS d) ℂ) :
    FermionHilbertSpace N d →ₗ[ℂ] FermionHilbertSpace N d :=
  (symmSector N twoS twoM d).subtype ∘ₗ sectorOpOfMatrix N twoS twoM d hlo hhi hpar Γ ∘ₗ
    (symmSector N twoS twoM d).orthogonalProjectionOnto.toLinearMap

/-- Definitional unfolding of `sectorEmbedOp`. -/
theorem sectorEmbedOp_def (N twoS : ℕ) (twoM : ℤ) (d : ℕ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ))
    (hpar : Even ((twoS : ℤ) - twoM))
    (Γ : Matrix (SpinConfigState N twoS d) (SpinConfigState N twoS d) ℂ) :
    sectorEmbedOp N twoS twoM d hlo hhi hpar Γ =
      (symmSector N twoS twoM d).subtype ∘ₗ sectorOpOfMatrix N twoS twoM d hlo hhi hpar Γ ∘ₗ
        (symmSector N twoS twoM d).orthogonalProjectionOnto.toLinearMap := by
  rfl

private lemma proj_comp_subtype_symmSector (N twoS : ℕ) (twoM : ℤ) (d : ℕ) :
    (symmSector N twoS twoM d).orthogonalProjectionOnto.toLinearMap ∘ₗ
        (symmSector N twoS twoM d).subtype =
      LinearMap.id :=
  LinearMap.ext fun v ↦ by
    rw [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, Submodule.subtype_apply,
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
    rfl

/-- The Hilbert-space trace of `sectorEmbedOp ... Γ` equals `Γ.trace`. -/
theorem trace_sectorEmbedOp_eq (N twoS : ℕ) (twoM : ℤ) (d : ℕ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ))
    (hpar : Even ((twoS : ℤ) - twoM))
    (Γ : Matrix (SpinConfigState N twoS d) (SpinConfigState N twoS d) ℂ) :
    LinearMap.trace ℂ (FermionHilbertSpace N d)
        (sectorEmbedOp N twoS twoM d hlo hhi hpar Γ) =
      Γ.trace := by
  rw [sectorEmbedOp_def, ← LinearMap.comp_assoc, LinearMap.trace_comp_comm',
    ← LinearMap.comp_assoc, proj_comp_subtype_symmSector, LinearMap.id_comp,
    LinearMap.trace_eq_matrix_trace ℂ (spinConfigBasis N twoS twoM d hlo hhi hpar).toBasis,
    sectorOpOfMatrix_def, LinearMap.toMatrix_toLin]

/-- Every `sectorEmbedOp ... Γ` commutes with `spinSzOp N d` (so its full 1RDM is spin-block
diagonal). -/
theorem sectorEmbedOp_comm_spinSz (N twoS : ℕ) (twoM : ℤ) (d : ℕ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ))
    (hpar : Even ((twoS : ℤ) - twoM))
    (Γ : Matrix (SpinConfigState N twoS d) (SpinConfigState N twoS d) ℂ) :
    spinSzOp N d ∘ₗ sectorEmbedOp N twoS twoM d hlo hhi hpar Γ =
      sectorEmbedOp N twoS twoM d hlo hhi hpar Γ ∘ₗ spinSzOp N d := by
  let K := symmSector N twoS twoM d
  let T := sectorOpOfMatrix N twoS twoM d hlo hhi hpar Γ
  have hproj_sz : ∀ x : FermionHilbertSpace N d,
      K.orthogonalProjectionOnto (spinSzOp N d x) =
        Sl2StarRep.szEigenvalue twoM • K.orthogonalProjectionOnto x := by
    intro x
    apply ext_inner_left ℂ
    intro u
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
      ← (isSl2StarRep_fermionSpin N d).sz_isSymmetric (u : FermionHilbertSpace N d) x,
      (mem_symmSector_iff.mp u.2).2, inner_smul_left,
      ← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left u x,
      inner_smul_right, Sl2StarRep.szEigenvalue_def]
    simp only [map_div₀, map_intCast, map_ofNat]
  ext x
  simp only [sectorEmbedOp_def, LinearMap.comp_apply, Submodule.subtype_apply,
    ContinuousLinearMap.coe_coe]
  have hsz_T : (T (K.orthogonalProjectionOnto x) : FermionHilbertSpace N d) ∈ K :=
    (T (K.orthogonalProjectionOnto x)).2
  rw [(mem_symmSector_iff.mp hsz_T).2, hproj_sz x, map_smul]
  rfl

/-- Matrix-space orbital 1RDM map `μ(Γ)_{ij} = Tr[(sectorUGenMat i j) * Γ]` on `symmSector`. -/
noncomputable def sectorOrbitalRDM (N twoS : ℕ) (twoM : ℤ) (d : ℕ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ))
    (hpar : Even ((twoS : ℤ) - twoM))
    (Γ : Matrix (SpinConfigState N twoS d) (SpinConfigState N twoS d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  fun i j ↦ (sectorUGenMat N twoS twoM d hlo hhi hpar i j * Γ).trace

/-- Definitional unfolding of `sectorOrbitalRDM`. -/
theorem sectorOrbitalRDM_def (N twoS : ℕ) (twoM : ℤ) (d : ℕ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ))
    (hpar : Even ((twoS : ℤ) - twoM))
    (Γ : Matrix (SpinConfigState N twoS d) (SpinConfigState N twoS d) ℂ) :
    sectorOrbitalRDM N twoS twoM d hlo hhi hpar Γ =
      fun i j ↦ (sectorUGenMat N twoS twoM d hlo hhi hpar i j * Γ).trace := by
  rfl

/-- Coordinate evaluation of `sectorOrbitalRDM`. -/
@[simp, grind =]
theorem sectorOrbitalRDM_apply (N twoS : ℕ) (twoM : ℤ) (d : ℕ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ))
    (hpar : Even ((twoS : ℤ) - twoM))
    (Γ : Matrix (SpinConfigState N twoS d) (SpinConfigState N twoS d) ℂ) (i j : Fin d) :
    sectorOrbitalRDM N twoS twoM d hlo hhi hpar Γ i j =
      (sectorUGenMat N twoS twoM d hlo hhi hpar i j * Γ).trace := by
  rfl

/-- `sectorOrbitalRDM` coincides exactly with `orbitalRDM N d (sectorEmbedOp ... Γ)`. -/
theorem sectorOrbitalRDM_eq_orbitalRDM (N twoS : ℕ) (twoM : ℤ) (d : ℕ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ))
    (hpar : Even ((twoS : ℤ) - twoM))
    (Γ : Matrix (SpinConfigState N twoS d) (SpinConfigState N twoS d) ℂ) :
    sectorOrbitalRDM N twoS twoM d hlo hhi hpar Γ =
      orbitalRDM N d (sectorEmbedOp N twoS twoM d hlo hhi hpar Γ) := by
  let b := (spinConfigBasis N twoS twoM d hlo hhi hpar).toBasis
  let K := symmSector N twoS twoM d
  let T := sectorOpOfMatrix N twoS twoM d hlo hhi hpar Γ
  refine Matrix.ext fun i j ↦ ?_
  have hsub : K.orthogonalProjectionOnto.toLinearMap ∘ₗ uGenOp N d i j ∘ₗ K.subtype =
      (uGenOp N d i j).restrict fun _ hv ↦ uGenOp_mem_symmSector i j hv :=
    LinearMap.ext fun v ↦
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨_, uGenOp_mem_symmSector i j v.2⟩
  rw [sectorOrbitalRDM_apply, orbitalRDM_apply, sectorEmbedOp_def,
    ← LinearMap.comp_assoc K.orthogonalProjectionOnto.toLinearMap T K.subtype,
    ← LinearMap.comp_assoc K.orthogonalProjectionOnto.toLinearMap (K.subtype ∘ₗ T)
      (uGenOp N d i j),
    LinearMap.trace_comp_comm' K.orthogonalProjectionOnto.toLinearMap _,
    ← LinearMap.comp_assoc T K.subtype (uGenOp N d i j),
    ← LinearMap.comp_assoc T (uGenOp N d i j ∘ₗ K.subtype)
      K.orthogonalProjectionOnto.toLinearMap,
    hsub, LinearMap.trace_eq_matrix_trace ℂ b, LinearMap.toMatrix_comp b b b]
  dsimp only [T]
  rw [sectorOpOfMatrix_def, LinearMap.toMatrix_toLin]
  rfl

/-- Real-linear map `μ` sending sector matrices to `d × d` orbital 1RDMs (`Eqs. (9)–(10)`). -/
noncomputable def sectorOrbitalRDMLin (N twoS : ℕ) (twoM : ℤ) (d : ℕ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ))
    (hpar : Even ((twoS : ℤ) - twoM)) :
    Matrix (SpinConfigState N twoS d) (SpinConfigState N twoS d) ℂ →ₗ[ℝ]
      Matrix (Fin d) (Fin d) ℂ where
  toFun := sectorOrbitalRDM N twoS twoM d hlo hhi hpar
  map_add' Γ₁ Γ₂ := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [sectorOrbitalRDM_apply, Matrix.add_apply, Matrix.mul_add, Matrix.trace_add]
  map_smul' c Γ := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [sectorOrbitalRDM_apply, RingHom.id_apply, Matrix.smul_apply,
      Matrix.mul_smul, Matrix.trace_smul]

/-- Evaluation of `sectorOrbitalRDMLin` agrees with `sectorOrbitalRDM`. -/
@[simp, grind =]
theorem sectorOrbitalRDMLin_apply (N twoS : ℕ) (twoM : ℤ) (d : ℕ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ))
    (hpar : Even ((twoS : ℤ) - twoM))
    (Γ : Matrix (SpinConfigState N twoS d) (SpinConfigState N twoS d) ℂ) :
    sectorOrbitalRDMLin N twoS twoM d hlo hhi hpar Γ =
      sectorOrbitalRDM N twoS twoM d hlo hhi hpar Γ := by
  rfl

/-- `sectorOrbitalRDMLin` is continuous with respect to entrywise matrix topologies. -/
theorem continuous_sectorOrbitalRDMLin (N twoS : ℕ) (twoM : ℤ) (d : ℕ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ))
    (hpar : Even ((twoS : ℤ) - twoM)) :
    Continuous (sectorOrbitalRDMLin N twoS twoM d hlo hhi hpar) := by
  refine continuous_matrix fun i j ↦ ?_
  change Continuous fun Γ ↦ (sectorUGenMat N twoS twoM d hlo hhi hpar i j * Γ).trace
  refine Continuous.matrix_trace (Continuous.matrix_mul continuous_const continuous_id)

/-- `sectorOrbitalRDMLin` maps Hermitian matrices to Hermitian matrices. -/
theorem sectorOrbitalRDMLin_isHermitian {N twoS : ℕ} {twoM : ℤ} {d : ℕ}
    {hlo : -(twoS : ℤ) ≤ twoM} {hhi : twoM ≤ (twoS : ℤ)} {hpar : Even ((twoS : ℤ) - twoM)}
    {Γ : Matrix (SpinConfigState N twoS d) (SpinConfigState N twoS d) ℂ} (hΓ : Γ.IsHermitian) :
    (sectorOrbitalRDMLin N twoS twoM d hlo hhi hpar Γ).IsHermitian := by
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.conjTranspose_apply, sectorOrbitalRDMLin_apply, sectorOrbitalRDM_apply,
    sectorOrbitalRDM_apply, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
    hΓ.eq, sectorUGenMat_conjTranspose, Matrix.trace_mul_comm]

/-- `sectorOrbitalRDMLin` preserves positive semidefiniteness. -/
theorem sectorOrbitalRDMLin_posSemidef {N twoS : ℕ} {twoM : ℤ} {d : ℕ}
    {hlo : -(twoS : ℤ) ≤ twoM} {hhi : twoM ≤ (twoS : ℤ)} {hpar : Even ((twoS : ℤ) - twoM)}
    {Γ : Matrix (SpinConfigState N twoS d) (SpinConfigState N twoS d) ℂ} (hΓ : Γ.PosSemidef) :
    (sectorOrbitalRDMLin N twoS twoM d hlo hhi hpar Γ).PosSemidef := by
  let b := spinConfigBasis N twoS twoM d hlo hhi hpar
  let U : Matrix (SpinConfigState N twoS d) (SpinConfigState N twoS d) ℂ :=
    hΓ.isHermitian.eigenvectorUnitary
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (sectorOrbitalRDMLin_isHermitian hΓ.1)
    fun x ↦ ?_
  let ψ : SpinConfigState N twoS d → FermionHilbertSpace N d := fun k ↦
    ∑ s : SpinConfigState N twoS d,
      U s k • ((b s : symmSector N twoS twoM d) : FermionHilbertSpace N d)
  let w : SpinConfigState N twoS d → Fin 2 → FermionFockSpace d := fun k τ ↦
    ∑ i : Fin d, star (x i) • fockAnnihilation i τ (fockEmbed N d (ψ k))
  have hquad_term : ∀ (k : SpinConfigState N twoS d),
      (∑ i : Fin d, ∑ j : Fin d, star (x i) * x j *
          ⟪ψ k, uGenOp N d i j (ψ k)⟫_ℂ) =
        ((∑ τ : Fin 2, ‖w k τ‖ ^ 2 : ℝ) : ℂ) := fun k ↦ by
    have hτ (τ : Fin 2) :
        (∑ i : Fin d, ∑ j : Fin d, star (x i) * x j *
            ⟪ψ k, oneBodyFermionOp N d (toLex (j, τ)) (toLex (i, τ)) (ψ k)⟫_ℂ) =
          ((‖w k τ‖ ^ 2 : ℝ) : ℂ) := by
      have hnorm : ((‖w k τ‖ ^ 2 : ℝ) : ℂ) = ⟪w k τ, w k τ⟫_ℂ := by
        rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal]
        push_cast
        rfl
      rw [hnorm]
      simp only [w, inner_sum, sum_inner, inner_smul_left, inner_smul_right, Finset.mul_sum,
        starRingEnd_apply, star_star, inner_oneBodyFermionOp_eq_inner_fockAnnihilation,
        ofLex_toLex]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hsplit : (∑ i : Fin d, ∑ j : Fin d, star (x i) * x j * ⟪ψ k, uGenOp N d i j (ψ k)⟫_ℂ) =
        (∑ i : Fin d, ∑ j : Fin d, star (x i) * x j *
            ⟪ψ k, oneBodyFermionOp N d (toLex (j, 0)) (toLex (i, 0)) (ψ k)⟫_ℂ) +
          (∑ i : Fin d, ∑ j : Fin d, star (x i) * x j *
            ⟪ψ k, oneBodyFermionOp N d (toLex (j, 1)) (toLex (i, 1)) (ψ k)⟫_ℂ) := by
      simp_rw [uGenOp_def, LinearMap.add_apply, inner_add_right, mul_add, Finset.sum_add_distrib]
    rw [hsplit, hτ 0, hτ 1, Fin.sum_univ_two, Complex.ofReal_add]
  have hk_expand : ∀ k : SpinConfigState N twoS d,
      (∑ i : Fin d, ∑ j : Fin d, star (x i) * x j * ⟪ψ k, uGenOp N d i j (ψ k)⟫_ℂ) =
        ∑ i : Fin d, ∑ j : Fin d, ∑ s : SpinConfigState N twoS d,
          ∑ t : SpinConfigState N twoS d,
            (star (x i) * x j) * (star (U s k) * U t k *
              ⟪(b s : FermionHilbertSpace N d), uGenOp N d i j (b t)⟫_ℂ) := fun k ↦ by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [ψ, map_sum, map_smul, inner_sum, sum_inner, inner_smul_left, inner_smul_right,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [RCLike.star_def]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ by ring
  have hquad : star x ⬝ᵥ (sectorOrbitalRDMLin N twoS twoM d hlo hhi hpar Γ *ᵥ x) =
      ((∑ k : SpinConfigState N twoS d,
          hΓ.isHermitian.eigenvalues k * ∑ τ : Fin 2, ‖w k τ‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, sectorOrbitalRDMLin_apply,
      sectorOrbitalRDM_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      sectorUGenMat_apply]
    have hΓ_exp (s t : SpinConfigState N twoS d) :
        Γ t s = ∑ k, (hΓ.isHermitian.eigenvalues k : ℂ) * U t k * star (U s k) :=
      hΓ.isHermitian.apply_eq_sum_eigenvalues t s
    let F : Fin d → Fin d → SpinConfigState N twoS d → SpinConfigState N twoS d →
        SpinConfigState N twoS d → ℂ := fun i j s t k ↦
      (hΓ.isHermitian.eigenvalues k : ℂ) * ((star (x i) * x j) * (star (U s k) * U t k *
        ⟪(b s : FermionHilbertSpace N d), uGenOp N d i j (b t)⟫_ℂ))
    calc ∑ i : Fin d, star (x i) * ∑ j : Fin d,
            (∑ s : SpinConfigState N twoS d, ∑ t : SpinConfigState N twoS d,
              ⟪(b s : FermionHilbertSpace N d), uGenOp N d i j (b t)⟫_ℂ * Γ t s) * x j
        = ∑ i : Fin d, ∑ j : Fin d, ∑ s : SpinConfigState N twoS d,
            ∑ t : SpinConfigState N twoS d, ∑ k : SpinConfigState N twoS d, F i j s t k := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp_rw [hΓ_exp]
            simp only [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦
              Finset.sum_congr rfl fun k _ ↦ by dsimp [F]; ring
      _ = ∑ i : Fin d, ∑ j : Fin d, ∑ s : SpinConfigState N twoS d,
            ∑ k : SpinConfigState N twoS d, ∑ t : SpinConfigState N twoS d, F i j s t k :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ i : Fin d, ∑ j : Fin d, ∑ k : SpinConfigState N twoS d,
            ∑ s : SpinConfigState N twoS d, ∑ t : SpinConfigState N twoS d, F i j s t k :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ i : Fin d, ∑ k : SpinConfigState N twoS d, ∑ j : Fin d,
            ∑ s : SpinConfigState N twoS d, ∑ t : SpinConfigState N twoS d, F i j s t k :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ k : SpinConfigState N twoS d, ∑ i : Fin d, ∑ j : Fin d,
            ∑ s : SpinConfigState N twoS d, ∑ t : SpinConfigState N twoS d, F i j s t k :=
            Finset.sum_comm
      _ = ∑ k : SpinConfigState N twoS d, (hΓ.isHermitian.eigenvalues k : ℂ) *
            (∑ i : Fin d, ∑ j : Fin d, star (x i) * x j * ⟪ψ k, uGenOp N d i j (ψ k)⟫_ℂ) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [hk_expand k, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [Finset.mul_sum]
      _ = ((∑ k : SpinConfigState N twoS d,
              hΓ.isHermitian.eigenvalues k * ∑ τ : Fin 2, ‖w k τ‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.ofReal_sum]
            refine Finset.sum_congr rfl fun k _ ↦ by rw [hquad_term k, Complex.ofReal_mul]
  rw [hquad, Complex.nonneg_iff]
  refine ⟨Finset.sum_nonneg fun k _ ↦ mul_nonneg (hΓ.eigenvalues_nonneg k)
    (Finset.sum_nonneg fun τ _ ↦ sq_nonneg _), (Complex.ofReal_im _).symm⟩

/-- Trace normalization for `sectorOrbitalRDM`: `Tr[μ(Γ)] = N Tr[Γ]`. -/
theorem trace_sectorOrbitalRDM_eq (N twoS : ℕ) (twoM : ℤ) (d : ℕ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ))
    (hpar : Even ((twoS : ℤ) - twoM))
    (Γ : Matrix (SpinConfigState N twoS d) (SpinConfigState N twoS d) ℂ) :
    (sectorOrbitalRDM N twoS twoM d hlo hhi hpar Γ).trace = (N : ℂ) * Γ.trace := by
  rw [sectorOrbitalRDM_eq_orbitalRDM, trace_orbitalRDM_eq, trace_sectorEmbedOp_eq]

private lemma unitary_of_toMatrix_linearIsometryEquiv {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℂ E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    (b₁ : OrthonormalBasis ι₁ ℂ E₁) (b₂ : OrthonormalBasis ι₂ ℂ E₂) (L : E₁ ≃ₗᵢ[ℂ] E₂) :
    let Q : Matrix ι₂ ι₁ ℂ := LinearMap.toMatrix b₁.toBasis b₂.toBasis L.toLinearMap
    Qᴴ * Q = 1 ∧ Q * Qᴴ = 1 := by
  intro Q
  let P : Matrix ι₁ ι₂ ℂ := LinearMap.toMatrix b₂.toBasis b₁.toBasis L.symm.toLinearMap
  have hQ_entry (r : ι₂) (s : ι₁) : Q r s = ⟪b₂ r, L (b₁ s)⟫_ℂ := by
    rw [show Q r s = (b₂.toBasis.repr (L.toLinearMap (b₁.toBasis s))) r from
      LinearMap.toMatrix_apply _ _ _ _ _]
    exact b₂.repr_apply_apply (L (b₁ s)) r
  have hP_entry (s : ι₁) (r : ι₂) : P s r = ⟪b₁ s, L.symm (b₂ r)⟫_ℂ := by
    rw [show P s r = (b₁.toBasis.repr (L.symm.toLinearMap (b₂.toBasis r))) s from
      LinearMap.toMatrix_apply _ _ _ _ _]
    exact b₁.repr_apply_apply (L.symm (b₂ r)) s
  have hPQ_star : Qᴴ = P := by
    refine Matrix.ext fun s r ↦ ?_
    rw [Matrix.conjTranspose_apply, hQ_entry, hP_entry, RCLike.star_def, inner_conj_symm,
      ← L.inner_map_map (b₁ s) (L.symm (b₂ r)), L.apply_symm_apply]
  have hQP : Q * P = 1 := by
    have hcomp : Q * P =
        LinearMap.toMatrix b₂.toBasis b₂.toBasis (L.toLinearMap ∘ₗ L.symm.toLinearMap) :=
      (LinearMap.toMatrix_comp b₂.toBasis b₁.toBasis b₂.toBasis _ _).symm
    have hid : L.toLinearMap ∘ₗ L.symm.toLinearMap = LinearMap.id :=
      LinearMap.ext fun x ↦ L.apply_symm_apply x
    rw [hcomp, hid, LinearMap.toMatrix_id]
  have hPQ : P * Q = 1 := by
    have hcomp : P * Q =
        LinearMap.toMatrix b₁.toBasis b₁.toBasis (L.symm.toLinearMap ∘ₗ L.toLinearMap) :=
      (LinearMap.toMatrix_comp b₁.toBasis b₂.toBasis b₁.toBasis _ _).symm
    have hid : L.symm.toLinearMap ∘ₗ L.toLinearMap = LinearMap.id :=
      LinearMap.ext fun x ↦ L.symm_apply_apply x
    rw [hcomp, hid, LinearMap.toMatrix_id]
  rw [hPQ_star]
  exact ⟨hPQ, hQP⟩

/-- Matrix representation of `uOrbLiftSector U` in `spinConfigBasis` is unitary and intertwines
orbital `U(d)` conjugation on `sectorOrbitalRDMLin`. -/
theorem sectorOrbitalRDMLin_uOrbLiftSector_conj (N twoS : ℕ) (twoM : ℤ) (d : ℕ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ))
    (hpar : Even ((twoS : ℤ) - twoM)) (U : Matrix.unitaryGroup (Fin d) ℂ) :
    ∃ Q ∈ Matrix.unitaryGroup (SpinConfigState N twoS d) ℂ,
      ∀ Γ : Matrix (SpinConfigState N twoS d) (SpinConfigState N twoS d) ℂ,
        U.1 * sectorOrbitalRDMLin N twoS twoM d hlo hhi hpar Γ * star U.1 =
          sectorOrbitalRDMLin N twoS twoM d hlo hhi hpar (Q * Γ * star Q) := by
  let b := spinConfigBasis N twoS twoM d hlo hhi hpar
  let L := uOrbLiftSector N twoS twoM d U
  let Q : Matrix (SpinConfigState N twoS d) (SpinConfigState N twoS d) ℂ :=
    LinearMap.toMatrix b.toBasis b.toBasis L.toLinearMap
  have hQu := unitary_of_toMatrix_linearIsometryEquiv b b L
  have hQ : Q ∈ Matrix.unitaryGroup (SpinConfigState N twoS d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    exact hQu.2
  have hQL : LinearMap.toMatrix b.toBasis b.toBasis L.symm.toLinearMap = star Q := by
    have hmul : LinearMap.toMatrix b.toBasis b.toBasis L.symm.toLinearMap * Q = 1 := by
      rw [← LinearMap.toMatrix_comp b.toBasis b.toBasis b.toBasis,
        show L.symm.toLinearMap ∘ₗ L.toLinearMap = LinearMap.id from
          LinearMap.ext fun x ↦ L.symm_apply_apply x,
        LinearMap.toMatrix_id]
    have hinv := congrArg (· * star Q) hmul
    rw [Matrix.mul_assoc, Matrix.mem_unitaryGroup_iff.mp hQ, Matrix.mul_one,
      Matrix.one_mul] at hinv
    exact hinv
  have hconj_mat (i j : Fin d) :
      star Q * sectorUGenMat N twoS twoM d hlo hhi hpar i j * Q =
        ∑ a : Fin d, ∑ b' : Fin d,
          (U.1 i a * star (U.1 j b')) • sectorUGenMat N twoS twoM d hlo hhi hpar a b' := by
    have htop := congrArg (LinearMap.toMatrix b.toBasis b.toBasis)
      (uOrbLiftSector_uGenOp_restrict_conj N twoS twoM d U i j)
    rw [LinearMap.toMatrix_comp b.toBasis b.toBasis b.toBasis,
      LinearMap.toMatrix_comp b.toBasis b.toBasis b.toBasis, hQL, map_sum] at htop
    simp_rw [map_sum, map_smul] at htop
    rw [← Matrix.mul_assoc] at htop
    exact htop
  refine ⟨Q, hQ, fun Γ ↦ ?_⟩
  refine Matrix.ext fun i j ↦ ?_
  simp_rw [sectorOrbitalRDMLin_apply]
  rw [sectorOrbitalRDM_apply,
    show (sectorUGenMat N twoS twoM d hlo hhi hpar i j * (Q * Γ * star Q)).trace =
        (star Q * sectorUGenMat N twoS twoM d hlo hhi hpar i j * Q * Γ).trace by
      calc (sectorUGenMat N twoS twoM d hlo hhi hpar i j * (Q * Γ * star Q)).trace
          = (sectorUGenMat N twoS twoM d hlo hhi hpar i j * (Q * Γ) * star Q).trace := by
              rw [← Matrix.mul_assoc _ (Q * Γ) (star Q)]
        _ = (star Q * (sectorUGenMat N twoS twoM d hlo hhi hpar i j * (Q * Γ))).trace := by
              rw [Matrix.trace_mul_comm _ (star Q)]
        _ = (star Q * sectorUGenMat N twoS twoM d hlo hhi hpar i j * Q * Γ).trace := by
              rw [← Matrix.mul_assoc (star Q), ← Matrix.mul_assoc (star Q * _)],
    hconj_mat i j]
  simp only [Finset.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul,
    Matrix.mul_apply, Matrix.star_apply, sectorOrbitalRDM_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b' _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  ring

end SectorMatrixBridge

section PureAndRelaxedRDMs

/-- Fixed-spectrum `N`-fermion states in `symmSector N twoS twoM d` (`\mathcal{E}^N_{S,M}(w)`,
`Eq. (15)`). -/
noncomputable def pureSpinStates (N twoS d : ℕ)
    (w : Fin (Fintype.card (SpinConfigState N twoS d)) → ℝ) :
    Set (Matrix (SpinConfigState N twoS d) (SpinConfigState N twoS d) ℂ) :=
  Matrix.isoSpectralHermitianSet ℂ (SpinConfigState N twoS d) w

/-- Definitional unfolding of `pureSpinStates`. -/
theorem pureSpinStates_def (N twoS d : ℕ)
    (w : Fin (Fintype.card (SpinConfigState N twoS d)) → ℝ) :
    pureSpinStates N twoS d w =
      Matrix.isoSpectralHermitianSet ℂ (SpinConfigState N twoS d) w := by
  rfl

/-- Membership characterization for `pureSpinStates`. -/
@[simp, grind =]
theorem mem_pureSpinStates_iff {N twoS d : ℕ}
    {w : Fin (Fintype.card (SpinConfigState N twoS d)) → ℝ}
    {Γ : Matrix (SpinConfigState N twoS d) (SpinConfigState N twoS d) ℂ} :
    Γ ∈ pureSpinStates N twoS d w ↔
      ∃ hΓ : Γ.IsHermitian, hΓ.eigenvalues₀ = TauCeti.decSort w :=
  Matrix.mem_isoSpectralHermitianSet_iff

/-- Relaxed `w`-ensemble `N`-fermion states in `symmSector N twoS twoM d`
(`\bar{\mathcal{E}}^N_{S,M}(w)`, `Eq. (16)`). -/
noncomputable def ensembleSpinStates (N twoS d : ℕ)
    (w : Fin (Fintype.card (SpinConfigState N twoS d)) → ℝ) :
    Set (Matrix (SpinConfigState N twoS d) (SpinConfigState N twoS d) ℂ) :=
  Matrix.majorizedHermitianSet ℂ (SpinConfigState N twoS d) w

/-- Definitional unfolding of `ensembleSpinStates`. -/
theorem ensembleSpinStates_def (N twoS d : ℕ)
    (w : Fin (Fintype.card (SpinConfigState N twoS d)) → ℝ) :
    ensembleSpinStates N twoS d w =
      Matrix.majorizedHermitianSet ℂ (SpinConfigState N twoS d) w := by
  rfl

/-- Membership characterization for `ensembleSpinStates`. -/
@[simp, grind =]
theorem mem_ensembleSpinStates_iff {N twoS d : ℕ}
    {w : Fin (Fintype.card (SpinConfigState N twoS d)) → ℝ}
    {Γ : Matrix (SpinConfigState N twoS d) (SpinConfigState N twoS d) ℂ} :
    Γ ∈ ensembleSpinStates N twoS d w ↔
      ∃ hΓ : Γ.IsHermitian, TauCeti.MajorizedBy hΓ.eigenvalues₀ w :=
  Matrix.mem_majorizedHermitianSet_iff

/-- Pure-state reference spectrum `w_0 = (1, 0, ..., 0)` of length `D`. -/
def pureStateWeights (D : ℕ) : Fin D → ℝ := fun k ↦ if k.1 = 0 then 1 else 0

/-- Definitional unfolding of `pureStateWeights`. -/
theorem pureStateWeights_def (D : ℕ) :
    pureStateWeights D = fun k : Fin D ↦ if k.1 = 0 then (1 : ℝ) else 0 := by
  rfl

/-- Coordinate evaluation of `pureStateWeights`. -/
@[simp, grind =]
theorem pureStateWeights_apply (D : ℕ) (k : Fin D) :
    pureStateWeights D k = if k.1 = 0 then 1 else 0 := by
  rfl

/-- `pureStateWeights D` is antitone. -/
theorem pureStateWeights_antitone (D : ℕ) : Antitone (pureStateWeights D) := by
  intro i j hij
  simp only [pureStateWeights_apply]
  split_ifs with hj hi
  · exact le_rfl
  · exfalso; apply hi; have := Fin.le_def.mp hij; omega
  · exact zero_le_one
  · exact le_rfl

/-- All entries of `pureStateWeights D` are nonnegative. -/
theorem pureStateWeights_nonneg (D : ℕ) (k : Fin D) : 0 ≤ pureStateWeights D k := by
  simp only [pureStateWeights_apply]; split_ifs <;> norm_num

private lemma sum_eigenvalues₀_eq_re_trace_local {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℂ} (hM : M.IsHermitian) :
    ∑ k, hM.eigenvalues₀ k = RCLike.re M.trace := by
  rw [hM.trace_eq_sum_eigenvalues, map_sum,
    ← Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card m)))]
  simp only [RCLike.ofReal_re, hM.eigenvalues_apply_equivOfCardEq]

/-- `Eq. (5)`: on a nonempty symmetry sector, `Γ ∈ pureSpinStates N twoS d (pureStateWeights _)`
if and only if `Γ` is a rank-one projector density matrix (`Γ.IsDensityMatrix ∧ Γ * Γ = Γ`). -/
theorem pureState_w0_iff_rank_one_proj {N twoS d : ℕ} [Nonempty (SpinConfigState N twoS d)]
    {Γ : Matrix (SpinConfigState N twoS d) (SpinConfigState N twoS d) ℂ} :
    Γ ∈ pureSpinStates N twoS d (pureStateWeights (Fintype.card (SpinConfigState N twoS d))) ↔
      Γ.IsDensityMatrix ∧ Γ * Γ = Γ := by
  let D := Fintype.card (SpinConfigState N twoS d)
  let e := Fintype.equivOfCardEq (Fintype.card_fin D)
  have hw_sum : ∑ k : Fin D, pureStateWeights D k = 1 := by
    rw [Finset.sum_eq_single ⟨0, Fintype.card_pos⟩
      (fun k _ hk ↦ by
        rw [pureStateWeights_apply, ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hk])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    rw [pureStateWeights_apply]
    norm_num
  constructor
  · intro hΓ
    have hmaj :
        Γ ∈ Matrix.majorizedHermitianSet ℂ (SpinConfigState N twoS d) (pureStateWeights D) :=
      Matrix.isoSpectralHermitianSet_subset_majorizedHermitianSet _ hΓ
    have hdens : Γ.IsDensityMatrix :=
      Matrix.isDensityMatrix_of_mem_majorizedHermitianSet hmaj (pureStateWeights_nonneg D) hw_sum
    rcases (Matrix.mem_isoSpectralHermitianSet_iff_of_antitone
      (pureStateWeights_antitone D)).mp hΓ with ⟨hH, heig⟩
    have hidem : Γ * Γ = Γ := by
      let U : Matrix (SpinConfigState N twoS d) (SpinConfigState N twoS d) ℂ :=
        hH.eigenvectorUnitary
      let diag : Matrix (SpinConfigState N twoS d) (SpinConfigState N twoS d) ℂ :=
        Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)
      have hspec : Γ = U * diag * star U := by
        have hs := hH.spectral_theorem
        rw [Unitary.conjStarAlgAut_apply] at hs
        exact hs
      have hdiag2 : diag * diag = diag := by
        rw [Matrix.diagonal_mul_diagonal]
        congr 1
        funext i
        have hi : hH.eigenvalues i = pureStateWeights D (e.symm i) := by
          rw [← e.apply_symm_apply i, Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hH,
            e.apply_symm_apply, heig]
        simp only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
        rw [hi, pureStateWeights_apply]
        split_ifs <;> norm_num
      have hUU : star U * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
      calc Γ * Γ
          = U * (diag * (star U * U) * diag) * star U := by
              rw [hspec]; simp only [Matrix.mul_assoc]
        _ = U * diag * star U := by rw [hUU, Matrix.mul_one, hdiag2]
        _ = Γ := hspec.symm
    exact ⟨hdens, hidem⟩
  · rintro ⟨hdens, hidem⟩
    have hH : Γ.IsHermitian := hdens.isHermitian
    refine (Matrix.mem_isoSpectralHermitianSet_iff_of_antitone
      (pureStateWeights_antitone D)).mpr ⟨hH, ?_⟩
    have h01 : ∀ k : Fin D, hH.eigenvalues₀ k = 0 ∨ hH.eigenvalues₀ k = 1 := fun k ↦ by
      have hev := Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hH k
      have hmul : Γ.toEuclideanLin (Γ.toEuclideanLin (hH.eigenvectorBasis (e k))) =
          Γ.toEuclideanLin (hH.eigenvectorBasis (e k)) := by
        change (Matrix.toLpLin 2 2 Γ) ((Matrix.toLpLin 2 2 Γ) (hH.eigenvectorBasis (e k))) = _
        rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul 2 2 2 Γ Γ, hidem]
      rw [hH.toEuclideanLin_eigenvectorBasis, map_smul, hH.toEuclideanLin_eigenvectorBasis,
        smul_smul] at hmul
      have hne : hH.eigenvectorBasis (e k) ≠ 0 := hH.eigenvectorBasis.orthonormal.ne_zero (e k)
      have hsc : ((hH.eigenvalues (e k) : ℂ) * (hH.eigenvalues (e k) : ℂ)) =
          (hH.eigenvalues (e k) : ℂ) := smul_left_injective ℂ hne hmul
      have hreal : hH.eigenvalues (e k) * hH.eigenvalues (e k) = hH.eigenvalues (e k) := by
        exact_mod_cast hsc
      rw [hev] at hreal
      have hfac : hH.eigenvalues₀ k * (hH.eigenvalues₀ k - 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (sub_eq_zero.mp h1)
    have hsum1 : ∑ k : Fin D, hH.eigenvalues₀ k = 1 := by
      rw [sum_eigenvalues₀_eq_re_trace_local hH, hdens.trace, RCLike.one_re]
    have hnn : ∀ k : Fin D, 0 ≤ hH.eigenvalues₀ k := fun k ↦ by
      rw [← Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hH k]
      exact hdens.posSemidef.eigenvalues_nonneg (e k)
    let k0 : Fin D := ⟨0, Fintype.card_pos⟩
    have hk0 : hH.eigenvalues₀ k0 = 1 := by
      rcases h01 k0 with hk0_z | hk0_o
      · exfalso
        have hzero : ∀ k : Fin D, hH.eigenvalues₀ k = 0 := fun k ↦
          le_antisymm
            ((Matrix.IsHermitian.eigenvalues₀_antitone hH (Fin.zero_le k)).trans_eq hk0_z)
            (hnn k)
        rw [Finset.sum_eq_zero fun k _ ↦ hzero k] at hsum1
        norm_num at hsum1
      · exact hk0_o
    funext k
    rw [pureStateWeights_apply]
    by_cases hk : k.1 = 0
    · have hkeq : k = k0 := Fin.ext hk
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h, hkeq, hk0]
    · have hkpos : k0 < k := Fin.lt_def.mpr (by dsimp [k0]; omega)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]
      rcases h01 k with hkz | hko
      · exact hkz
      · exfalso
        have hge2 : 2 ≤ ∑ j : Fin D, hH.eigenvalues₀ j := by
          have hsub : ({k0, k} : Finset (Fin D)) ⊆ Finset.univ := Finset.subset_univ _
          have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ hnn j
          rw [Finset.sum_pair hkpos.ne, hk0, hko] at hle
          linarith
        linarith

/-- `Eq. (16)` (Fig. 1): `ensembleSpinStates` is the convex hull of `pureSpinStates`. -/
theorem convexHull_pureSpinStates_eq (N twoS d : ℕ)
    (w : Fin (Fintype.card (SpinConfigState N twoS d)) → ℝ) :
    convexHull ℝ (pureSpinStates N twoS d w) = ensembleSpinStates N twoS d w :=
  Matrix.convexHull_isoSpectralHermitianSet_eq w

/-- `pureSpinStates N twoS d w` is always nonempty. -/
theorem pureSpinStates_nonempty (N twoS d : ℕ)
    (w : Fin (Fintype.card (SpinConfigState N twoS d)) → ℝ) :
    (pureSpinStates N twoS d w).Nonempty :=
  Matrix.isoSpectralHermitianSet_nonempty w

/-- `ensembleSpinStates N twoS d w` is always nonempty. -/
theorem ensembleSpinStates_nonempty (N twoS d : ℕ)
    (w : Fin (Fintype.card (SpinConfigState N twoS d)) → ℝ) :
    (ensembleSpinStates N twoS d w).Nonempty :=
  Matrix.majorizedHermitianSet_nonempty w

/-- `ensembleSpinStates N twoS d w` is convex over `ℝ`. -/
theorem convex_ensembleSpinStates (N twoS d : ℕ)
    (w : Fin (Fintype.card (SpinConfigState N twoS d)) → ℝ) :
    Convex ℝ (ensembleSpinStates N twoS d w) :=
  Matrix.convex_majorizedHermitianSet w

/-- `pureSpinStates N twoS d w` is compact in the matrix topology. -/
theorem isCompact_pureSpinStates (N twoS d : ℕ)
    (w : Fin (Fintype.card (SpinConfigState N twoS d)) → ℝ) :
    IsCompact (pureSpinStates N twoS d w) := by
  let D := Fintype.card (SpinConfigState N twoS d)
  let e := Fintype.equivOfCardEq (Fintype.card_fin D)
  let diagW : Matrix (SpinConfigState N twoS d) (SpinConfigState N twoS d) ℂ :=
    Matrix.diagonal fun i ↦ (w (e.symm i) : ℂ)
  let f : Matrix.unitaryGroup (SpinConfigState N twoS d) ℂ →
      Matrix (SpinConfigState N twoS d) (SpinConfigState N twoS d) ℂ :=
    fun U ↦ U.1 * diagW * U.1ᴴ
  have hf_cont : Continuous f := by
    have hU : Continuous (fun U : Matrix.unitaryGroup (SpinConfigState N twoS d) ℂ ↦ U.1) :=
      continuous_subtype_val
    exact (hU.matrix_mul continuous_const).matrix_mul hU.matrix_conjTranspose
  have himg : pureSpinStates N twoS d w = Set.range f := by
    ext Γ
    rw [pureSpinStates_def, Matrix.mem_isoSpectralHermitianSet_iff_exists_unitaryGroup]
    simp only [Set.mem_range, Subtype.exists, exists_prop, Matrix.star_eq_conjTranspose,
      eq_comm (a := Γ), f, diagW, e]
    rfl
  rw [himg]
  exact isCompact_range hf_cont

/-- `ensembleSpinStates N twoS d w` is compact in the matrix topology. -/
theorem isCompact_ensembleSpinStates (N twoS d : ℕ)
    (w : Fin (Fintype.card (SpinConfigState N twoS d)) → ℝ) :
    IsCompact (ensembleSpinStates N twoS d w) := by
  let m := SpinConfigState N twoS d
  let eMat : Matrix m m ℂ ≃ₜ (m → m → ℂ) :=
    { toFun := fun M i j ↦ M i j
      invFun := Matrix.of
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_apply_apply i j
      continuous_invFun := continuous_matrix fun i j ↦
        (continuous_apply j).comp (continuous_apply i) }
  let eLin : Matrix m m ℂ ≃ₗ[ℝ] (m → m → ℂ) :=
    { toFun := fun M i j ↦ M i j
      invFun := Matrix.of
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hcomp : IsCompact (convexHull ℝ (eMat '' pureSpinStates N twoS d w)) :=
    ((isCompact_pureSpinStates N twoS d w).image eMat.continuous).convexHull
  have heq : ensembleSpinStates N twoS d w =
      eMat.symm '' convexHull ℝ (eMat '' pureSpinStates N twoS d w) := by
    rw [← convexHull_pureSpinStates_eq]
    have hcoe : (eLin.toLinearMap : Matrix m m ℂ → (m → m → ℂ)) = eMat := rfl
    have himg : eMat '' convexHull ℝ (pureSpinStates N twoS d w) =
        convexHull ℝ (eMat '' pureSpinStates N twoS d w) := by
      rw [← hcoe]
      exact eLin.toLinearMap.image_convexHull (pureSpinStates N twoS d w)
    rw [← himg, ← Set.image_comp,
      show (⇑eMat.symm ∘ ⇑eMat) = id from funext eMat.symm_apply_apply, Set.image_id]
  rw [heq]
  exact hcomp.image eMat.symm.continuous

/-- Pure-state / fixed-spectrum orbital 1RDM set `\mathcal{L}^1_{N,S}(w)` (`Eq. (18)`). -/
noncomputable def fixedSpecOrbitalRDMs (N twoS : ℕ) (twoM : ℤ) (d : ℕ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ))
    (hpar : Even ((twoS : ℤ) - twoM))
    (w : Fin (Fintype.card (SpinConfigState N twoS d)) → ℝ) :
    Set (Matrix (Fin d) (Fin d) ℂ) :=
  sectorOrbitalRDMLin N twoS twoM d hlo hhi hpar '' pureSpinStates N twoS d w

/-- Definitional unfolding of `fixedSpecOrbitalRDMs`. -/
theorem fixedSpecOrbitalRDMs_def (N twoS : ℕ) (twoM : ℤ) (d : ℕ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ))
    (hpar : Even ((twoS : ℤ) - twoM))
    (w : Fin (Fintype.card (SpinConfigState N twoS d)) → ℝ) :
    fixedSpecOrbitalRDMs N twoS twoM d hlo hhi hpar w =
      sectorOrbitalRDMLin N twoS twoM d hlo hhi hpar '' pureSpinStates N twoS d w := by
  rfl

/-- Membership characterization for `fixedSpecOrbitalRDMs`. -/
@[simp, grind =]
theorem mem_fixedSpecOrbitalRDMs_iff {N twoS : ℕ} {twoM : ℤ} {d : ℕ}
    {hlo : -(twoS : ℤ) ≤ twoM} {hhi : twoM ≤ (twoS : ℤ)} {hpar : Even ((twoS : ℤ) - twoM)}
    {w : Fin (Fintype.card (SpinConfigState N twoS d)) → ℝ} {γ : Matrix (Fin d) (Fin d) ℂ} :
    γ ∈ fixedSpecOrbitalRDMs N twoS twoM d hlo hhi hpar w ↔
      ∃ Γ ∈ pureSpinStates N twoS d w,
        sectorOrbitalRDMLin N twoS twoM d hlo hhi hpar Γ = γ :=
  Iff.rfl

/-- Relaxed `w`-ensemble orbital 1RDM set `\bar{\mathcal{L}}^1_{N,S}(w)` (`Eq. (18)`). -/
noncomputable def relaxedOrbitalRDMs (N twoS : ℕ) (twoM : ℤ) (d : ℕ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ))
    (hpar : Even ((twoS : ℤ) - twoM))
    (w : Fin (Fintype.card (SpinConfigState N twoS d)) → ℝ) :
    Set (Matrix (Fin d) (Fin d) ℂ) :=
  sectorOrbitalRDMLin N twoS twoM d hlo hhi hpar '' ensembleSpinStates N twoS d w

/-- Definitional unfolding of `relaxedOrbitalRDMs`. -/
theorem relaxedOrbitalRDMs_def (N twoS : ℕ) (twoM : ℤ) (d : ℕ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ))
    (hpar : Even ((twoS : ℤ) - twoM))
    (w : Fin (Fintype.card (SpinConfigState N twoS d)) → ℝ) :
    relaxedOrbitalRDMs N twoS twoM d hlo hhi hpar w =
      sectorOrbitalRDMLin N twoS twoM d hlo hhi hpar '' ensembleSpinStates N twoS d w := by
  rfl

/-- Membership characterization for `relaxedOrbitalRDMs`. -/
@[simp, grind =]
theorem mem_relaxedOrbitalRDMs_iff {N twoS : ℕ} {twoM : ℤ} {d : ℕ}
    {hlo : -(twoS : ℤ) ≤ twoM} {hhi : twoM ≤ (twoS : ℤ)} {hpar : Even ((twoS : ℤ) - twoM)}
    {w : Fin (Fintype.card (SpinConfigState N twoS d)) → ℝ} {γ : Matrix (Fin d) (Fin d) ℂ} :
    γ ∈ relaxedOrbitalRDMs N twoS twoM d hlo hhi hpar w ↔
      ∃ Γ ∈ ensembleSpinStates N twoS d w,
        sectorOrbitalRDMLin N twoS twoM d hlo hhi hpar Γ = γ :=
  Iff.rfl

/-- **Figure 1 / `Eq. (19)`**: `conv(L^1_{N,S}(w)) = \bar{L}^1_{N,S}(w)` by linearity of `μ`. -/
theorem convexHull_fixedSpecOrbitalRDMs_eq (N twoS : ℕ) (twoM : ℤ) (d : ℕ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ))
    (hpar : Even ((twoS : ℤ) - twoM))
    (w : Fin (Fintype.card (SpinConfigState N twoS d)) → ℝ) :
    convexHull ℝ (fixedSpecOrbitalRDMs N twoS twoM d hlo hhi hpar w) =
      relaxedOrbitalRDMs N twoS twoM d hlo hhi hpar w := by
  rw [fixedSpecOrbitalRDMs_def, relaxedOrbitalRDMs_def,
    ← LinearMap.image_convexHull, convexHull_pureSpinStates_eq]

/-- `fixedSpecOrbitalRDMs` is always nonempty. -/
theorem fixedSpecOrbitalRDMs_nonempty (N twoS : ℕ) (twoM : ℤ) (d : ℕ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ))
    (hpar : Even ((twoS : ℤ) - twoM))
    (w : Fin (Fintype.card (SpinConfigState N twoS d)) → ℝ) :
    (fixedSpecOrbitalRDMs N twoS twoM d hlo hhi hpar w).Nonempty :=
  (pureSpinStates_nonempty N twoS d w).image _

/-- `relaxedOrbitalRDMs` is always nonempty. -/
theorem relaxedOrbitalRDMs_nonempty (N twoS : ℕ) (twoM : ℤ) (d : ℕ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ))
    (hpar : Even ((twoS : ℤ) - twoM))
    (w : Fin (Fintype.card (SpinConfigState N twoS d)) → ℝ) :
    (relaxedOrbitalRDMs N twoS twoM d hlo hhi hpar w).Nonempty :=
  (ensembleSpinStates_nonempty N twoS d w).image _

/-- `relaxedOrbitalRDMs` is convex over `ℝ`. -/
theorem convex_relaxedOrbitalRDMs (N twoS : ℕ) (twoM : ℤ) (d : ℕ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ))
    (hpar : Even ((twoS : ℤ) - twoM))
    (w : Fin (Fintype.card (SpinConfigState N twoS d)) → ℝ) :
    Convex ℝ (relaxedOrbitalRDMs N twoS twoM d hlo hhi hpar w) :=
  (convex_ensembleSpinStates N twoS d w).linear_image _

/-- `relaxedOrbitalRDMs` is compact in `Matrix (Fin d) (Fin d) ℂ`. -/
theorem isCompact_relaxedOrbitalRDMs (N twoS : ℕ) (twoM : ℤ) (d : ℕ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ))
    (hpar : Even ((twoS : ℤ) - twoM))
    (w : Fin (Fintype.card (SpinConfigState N twoS d)) → ℝ) :
    IsCompact (relaxedOrbitalRDMs N twoS twoM d hlo hhi hpar w) :=
  (isCompact_ensembleSpinStates N twoS d w).image
    (continuous_sectorOrbitalRDMLin N twoS twoM d hlo hhi hpar)

/-- Every matrix in `relaxedOrbitalRDMs` is Hermitian. -/
theorem isHermitian_of_mem_relaxedOrbitalRDMs {N twoS : ℕ} {twoM : ℤ} {d : ℕ}
    {hlo : -(twoS : ℤ) ≤ twoM} {hhi : twoM ≤ (twoS : ℤ)} {hpar : Even ((twoS : ℤ) - twoM)}
    {w : Fin (Fintype.card (SpinConfigState N twoS d)) → ℝ} {γ : Matrix (Fin d) (Fin d) ℂ}
    (hγ : γ ∈ relaxedOrbitalRDMs N twoS twoM d hlo hhi hpar w) : γ.IsHermitian := by
  rcases mem_relaxedOrbitalRDMs_iff.mp hγ with ⟨Γ, hΓ, rfl⟩
  exact sectorOrbitalRDMLin_isHermitian (mem_ensembleSpinStates_iff.mp hΓ).1

/-- For nonnegative `w`, every matrix in `relaxedOrbitalRDMs` is positive semidefinite. -/
theorem posSemidef_of_mem_relaxedOrbitalRDMs {N twoS : ℕ} {twoM : ℤ} {d : ℕ}
    {hlo : -(twoS : ℤ) ≤ twoM} {hhi : twoM ≤ (twoS : ℤ)} {hpar : Even ((twoS : ℤ) - twoM)}
    {w : Fin (Fintype.card (SpinConfigState N twoS d)) → ℝ} (hw : ∀ k, 0 ≤ w k)
    {γ : Matrix (Fin d) (Fin d) ℂ}
    (hγ : γ ∈ relaxedOrbitalRDMs N twoS twoM d hlo hhi hpar w) : γ.PosSemidef := by
  rcases mem_relaxedOrbitalRDMs_iff.mp hγ with ⟨Γ, hΓ, rfl⟩
  exact sectorOrbitalRDMLin_posSemidef (Matrix.posSemidef_of_mem_majorizedHermitianSet hΓ hw)

/-- Trace normalization for orbital 1RDMs in `relaxedOrbitalRDMs`. -/
theorem trace_eq_of_mem_relaxedOrbitalRDMs {N twoS : ℕ} {twoM : ℤ} {d : ℕ}
    {hlo : -(twoS : ℤ) ≤ twoM} {hhi : twoM ≤ (twoS : ℤ)} {hpar : Even ((twoS : ℤ) - twoM)}
    {w : Fin (Fintype.card (SpinConfigState N twoS d)) → ℝ} {γ : Matrix (Fin d) (Fin d) ℂ}
    (hγ : γ ∈ relaxedOrbitalRDMs N twoS twoM d hlo hhi hpar w) :
    RCLike.re γ.trace = (N : ℝ) * ∑ k, w k := by
  rcases mem_relaxedOrbitalRDMs_iff.mp hγ with ⟨Γ, hΓ, rfl⟩
  have htr : RCLike.re ((N : ℂ) * Γ.trace) = (N : ℝ) * RCLike.re Γ.trace := by
    rw [← Complex.ofReal_natCast, ← RCLike.ofReal_eq_complex_ofReal, RCLike.re_ofReal_mul]
  rw [sectorOrbitalRDMLin_apply, trace_sectorOrbitalRDM_eq, htr,
    Matrix.re_trace_eq_of_mem_majorizedHermitianSet hΓ]

private lemma unitary_conj_eigenvalues₀ {m : Type*} [Fintype m] [DecidableEq m]
    {Γ Q : Matrix m m ℂ} (hΓ : Γ.IsHermitian) (hQ : Q ∈ Matrix.unitaryGroup m ℂ) :
    let Γ' : Matrix m m ℂ := Q * Γ * star Q
    ∃ hΓ' : Γ'.IsHermitian, hΓ'.eigenvalues₀ = hΓ.eigenvalues₀ := by
  intro Γ'
  have hΓ' : Γ'.IsHermitian := by
    dsimp only [Γ']
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose, hΓ.eq, Matrix.mul_assoc]
  have hchar : Γ'.charpoly = Γ.charpoly := by
    rw [show Γ' = Q * (Γ * star Q) from Matrix.mul_assoc _ _ _, Matrix.charpoly_mul_comm,
      Matrix.mul_assoc, Matrix.mem_unitaryGroup_iff'.mp hQ, Matrix.mul_one]
  refine ⟨hΓ', List.ofFn_injective ?_⟩
  rw [← hΓ'.sort_roots_charpoly_eq_eigenvalues₀, ← hΓ.sort_roots_charpoly_eq_eigenvalues₀, hchar]

private lemma unitary_conj_mem_pureSpinStates {N twoS d : ℕ}
    {w : Fin (Fintype.card (SpinConfigState N twoS d)) → ℝ}
    {Γ Q : Matrix (SpinConfigState N twoS d) (SpinConfigState N twoS d) ℂ}
    (hQ : Q ∈ Matrix.unitaryGroup (SpinConfigState N twoS d) ℂ)
    (hΓ : Γ ∈ pureSpinStates N twoS d w) :
    Q * Γ * star Q ∈ pureSpinStates N twoS d w := by
  rcases mem_pureSpinStates_iff.mp hΓ with ⟨hH, heig⟩
  obtain ⟨hH', heig'⟩ := unitary_conj_eigenvalues₀ hH hQ
  exact mem_pureSpinStates_iff.mpr ⟨hH', heig'.trans heig⟩

private lemma unitary_conj_mem_ensembleSpinStates {N twoS d : ℕ}
    {w : Fin (Fintype.card (SpinConfigState N twoS d)) → ℝ}
    {Γ Q : Matrix (SpinConfigState N twoS d) (SpinConfigState N twoS d) ℂ}
    (hQ : Q ∈ Matrix.unitaryGroup (SpinConfigState N twoS d) ℂ)
    (hΓ : Γ ∈ ensembleSpinStates N twoS d w) :
    Q * Γ * star Q ∈ ensembleSpinStates N twoS d w := by
  rcases mem_ensembleSpinStates_iff.mp hΓ with ⟨hH, hmaj⟩
  obtain ⟨hH', heig'⟩ := unitary_conj_eigenvalues₀ hH hQ
  exact mem_ensembleSpinStates_iff.mpr ⟨hH', by rw [heig']; exact hmaj⟩

private lemma unitary_conj_inv_cancel {m : Type*} [Fintype m] [DecidableEq m]
    {U : Matrix.unitaryGroup m ℂ} (γ : Matrix m m ℂ) :
    U⁻¹.1 * (U.1 * γ * star U.1) * star U⁻¹.1 = γ := by
  have h1 : U⁻¹.1 * U.1 = 1 := by
    rw [Matrix.UnitaryGroup.inv_val]
    exact Matrix.mem_unitaryGroup_iff'.mp U.2
  have h2 : star U.1 * star U⁻¹.1 = 1 := by
    rw [Matrix.UnitaryGroup.inv_val, star_star]
    exact Matrix.mem_unitaryGroup_iff'.mp U.2
  calc U⁻¹.1 * (U.1 * γ * star U.1) * star U⁻¹.1
      = (U⁻¹.1 * U.1) * γ * (star U.1 * star U⁻¹.1) := by simp only [Matrix.mul_assoc]
    _ = γ := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]

/-- **Orbital `U(d)` invariance of `fixedSpecOrbitalRDMs` (`Eq. (14)`)**. -/
theorem unitary_conj_mem_fixedSpecOrbitalRDMs_iff {N twoS : ℕ} {twoM : ℤ} {d : ℕ}
    {hlo : -(twoS : ℤ) ≤ twoM} {hhi : twoM ≤ (twoS : ℤ)} {hpar : Even ((twoS : ℤ) - twoM)}
    {w : Fin (Fintype.card (SpinConfigState N twoS d)) → ℝ}
    (U : Matrix.unitaryGroup (Fin d) ℂ) (γ : Matrix (Fin d) (Fin d) ℂ) :
    U.1 * γ * star U.1 ∈ fixedSpecOrbitalRDMs N twoS twoM d hlo hhi hpar w ↔
      γ ∈ fixedSpecOrbitalRDMs N twoS twoM d hlo hhi hpar w := by
  constructor
  · rintro ⟨Γ, hΓ, hμ⟩
    obtain ⟨Q, hQ, hconj⟩ := sectorOrbitalRDMLin_uOrbLiftSector_conj N twoS twoM d hlo hhi hpar U⁻¹
    refine ⟨Q * Γ * star Q, unitary_conj_mem_pureSpinStates hQ hΓ, ?_⟩
    rw [← hconj Γ, hμ, unitary_conj_inv_cancel]
  · rintro ⟨Γ, hΓ, rfl⟩
    obtain ⟨Q, hQ, hconj⟩ := sectorOrbitalRDMLin_uOrbLiftSector_conj N twoS twoM d hlo hhi hpar U
    exact ⟨Q * Γ * star Q, unitary_conj_mem_pureSpinStates hQ hΓ, (hconj Γ).symm⟩

/-- **Orbital `U(d)` invariance of `relaxedOrbitalRDMs` (`Eq. (14)`)**. -/
theorem unitary_conj_mem_relaxedOrbitalRDMs_iff {N twoS : ℕ} {twoM : ℤ} {d : ℕ}
    {hlo : -(twoS : ℤ) ≤ twoM} {hhi : twoM ≤ (twoS : ℤ)} {hpar : Even ((twoS : ℤ) - twoM)}
    {w : Fin (Fintype.card (SpinConfigState N twoS d)) → ℝ}
    (U : Matrix.unitaryGroup (Fin d) ℂ) (γ : Matrix (Fin d) (Fin d) ℂ) :
    U.1 * γ * star U.1 ∈ relaxedOrbitalRDMs N twoS twoM d hlo hhi hpar w ↔
      γ ∈ relaxedOrbitalRDMs N twoS twoM d hlo hhi hpar w := by
  constructor
  · rintro ⟨Γ, hΓ, hμ⟩
    obtain ⟨Q, hQ, hconj⟩ := sectorOrbitalRDMLin_uOrbLiftSector_conj N twoS twoM d hlo hhi hpar U⁻¹
    refine ⟨Q * Γ * star Q, unitary_conj_mem_ensembleSpinStates hQ hΓ, ?_⟩
    rw [← hconj Γ, hμ, unitary_conj_inv_cancel]
  · rintro ⟨Γ, hΓ, rfl⟩
    obtain ⟨Q, hQ, hconj⟩ := sectorOrbitalRDMLin_uOrbLiftSector_conj N twoS twoM d hlo hhi hpar U
    exact ⟨Q * Γ * star Q, unitary_conj_mem_ensembleSpinStates hQ hΓ, (hconj Γ).symm⟩

private lemma sectorOrbitalRDMLin_ladder_conj {N twoS : ℕ} {twoM twoM' : ℤ} {d : ℕ}
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ)) (hpar : Even ((twoS : ℤ) - twoM))
    (hlo' : -(twoS : ℤ) ≤ twoM') (hhi' : twoM' ≤ (twoS : ℤ))
    (hpar' : Even ((twoS : ℤ) - twoM')) :
    ∃ V ∈ Matrix.unitaryGroup (SpinConfigState N twoS d) ℂ,
      ∀ Γ : Matrix (SpinConfigState N twoS d) (SpinConfigState N twoS d) ℂ,
        sectorOrbitalRDMLin N twoS twoM d hlo hhi hpar Γ =
          sectorOrbitalRDMLin N twoS twoM' d hlo' hhi' hpar' (V * Γ * star V) := by
  let b := spinConfigBasis N twoS twoM d hlo hhi hpar
  let b' := spinConfigBasis N twoS twoM' d hlo' hhi' hpar'
  let L : ↥(symmSector N twoS twoM d) ≃ₗᵢ[ℂ] ↥(symmSector N twoS twoM' d) :=
    (isSl2StarRep_fermionSpin N d).ladderIsometry twoS twoM twoM' hlo hhi hpar hlo' hhi' hpar'
  let V : Matrix (SpinConfigState N twoS d) (SpinConfigState N twoS d) ℂ :=
    LinearMap.toMatrix b.toBasis b'.toBasis L.toLinearMap
  have hVu := unitary_of_toMatrix_linearIsometryEquiv b b' L
  have hV : V ∈ Matrix.unitaryGroup (SpinConfigState N twoS d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    exact hVu.2
  have hV_col (s : SpinConfigState N twoS d) :
      L (b s) = ∑ t : SpinConfigState N twoS d, V t s • b' t := by
    have hrep := b'.toBasis.sum_repr (L (b s))
    rw [← hrep]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    dsimp only [V]
    rw [LinearMap.toMatrix_apply]
    rfl
  have hUGen_ladder (i j : Fin d) :
      sectorUGenMat N twoS twoM d hlo hhi hpar i j =
        star V * sectorUGenMat N twoS twoM' d hlo' hhi' hpar' i j * V := by
    refine Matrix.ext fun s t ↦ ?_
    rw [sectorUGenMat_apply,
      ← inner_uGenOp_ladderIsometry_eq i j hlo hhi hpar hlo' hhi' hpar' (b s) (b t)]
    change ⟪(L (b s) : FermionHilbertSpace N d), uGenOp N d i j (L (b t))⟫_ℂ = _
    rw [hV_col s, hV_col t]
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, map_sum, map_smul, inner_sum,
      sum_inner, inner_smul_left, inner_smul_right, Matrix.mul_apply, Matrix.star_apply,
      sectorUGenMat_apply, RCLike.star_def]
    refine Finset.sum_congr rfl fun t' _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s' _ ↦ ?_
    dsimp only [b']
    ring
  refine ⟨V, hV, fun Γ ↦ ?_⟩
  refine Matrix.ext fun i j ↦ ?_
  simp only [sectorOrbitalRDMLin_apply, sectorOrbitalRDM_apply]
  rw [hUGen_ladder i j]
  calc (star V * sectorUGenMat N twoS twoM' d hlo' hhi' hpar' i j * V * Γ).trace
      = (star V * (sectorUGenMat N twoS twoM' d hlo' hhi' hpar' i j * (V * Γ))).trace := by
          simp only [Matrix.mul_assoc]
    _ = (sectorUGenMat N twoS twoM' d hlo' hhi' hpar' i j * (V * Γ) * star V).trace := by
          rw [Matrix.trace_mul_comm (star V)]
    _ = (sectorUGenMat N twoS twoM' d hlo' hhi' hpar' i j * (V * Γ * star V)).trace := by
          simp only [Matrix.mul_assoc]

/-- **`M`-independence of `fixedSpecOrbitalRDMs` (§2.2, §3.1)**: `L^1_{N,S}(w)` is independent
of the magnetization `twoM`. -/
theorem fixedSpecOrbitalRDMs_indep_twoM (N twoS : ℕ) (twoM twoM' : ℤ) (d : ℕ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ)) (hpar : Even ((twoS : ℤ) - twoM))
    (hlo' : -(twoS : ℤ) ≤ twoM') (hhi' : twoM' ≤ (twoS : ℤ))
    (hpar' : Even ((twoS : ℤ) - twoM'))
    (w : Fin (Fintype.card (SpinConfigState N twoS d)) → ℝ) :
    fixedSpecOrbitalRDMs N twoS twoM d hlo hhi hpar w =
      fixedSpecOrbitalRDMs N twoS twoM' d hlo' hhi' hpar' w := by
  have hsub : ∀ (m₁ m₂ : ℤ) (hl₁ : -(twoS : ℤ) ≤ m₁) (hh₁ : m₁ ≤ (twoS : ℤ))
      (hp₁ : Even ((twoS : ℤ) - m₁)) (hl₂ : -(twoS : ℤ) ≤ m₂) (hh₂ : m₂ ≤ (twoS : ℤ))
      (hp₂ : Even ((twoS : ℤ) - m₂)),
      fixedSpecOrbitalRDMs N twoS m₁ d hl₁ hh₁ hp₁ w ⊆
        fixedSpecOrbitalRDMs N twoS m₂ d hl₂ hh₂ hp₂ w := by
    rintro m₁ m₂ hl₁ hh₁ hp₁ hl₂ hh₂ hp₂ _ ⟨Γ, hΓ, rfl⟩
    obtain ⟨V, hV, hconj⟩ := sectorOrbitalRDMLin_ladder_conj hl₁ hh₁ hp₁ hl₂ hh₂ hp₂
    exact ⟨V * Γ * star V, unitary_conj_mem_pureSpinStates hV hΓ, (hconj Γ).symm⟩
  exact subset_antisymm (hsub twoM twoM' hlo hhi hpar hlo' hhi' hpar')
    (hsub twoM' twoM hlo' hhi' hpar' hlo hhi hpar)

/-- **`M`-independence of `relaxedOrbitalRDMs` (§2.2, §3.1)**: `\bar{L}^1_{N,S}(w)` is
independent of the magnetization `twoM`. -/
theorem relaxedOrbitalRDMs_indep_twoM (N twoS : ℕ) (twoM twoM' : ℤ) (d : ℕ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ)) (hpar : Even ((twoS : ℤ) - twoM))
    (hlo' : -(twoS : ℤ) ≤ twoM') (hhi' : twoM' ≤ (twoS : ℤ))
    (hpar' : Even ((twoS : ℤ) - twoM'))
    (w : Fin (Fintype.card (SpinConfigState N twoS d)) → ℝ) :
    relaxedOrbitalRDMs N twoS twoM d hlo hhi hpar w =
      relaxedOrbitalRDMs N twoS twoM' d hlo' hhi' hpar' w := by
  have hsub : ∀ (m₁ m₂ : ℤ) (hl₁ : -(twoS : ℤ) ≤ m₁) (hh₁ : m₁ ≤ (twoS : ℤ))
      (hp₁ : Even ((twoS : ℤ) - m₁)) (hl₂ : -(twoS : ℤ) ≤ m₂) (hh₂ : m₂ ≤ (twoS : ℤ))
      (hp₂ : Even ((twoS : ℤ) - m₂)),
      relaxedOrbitalRDMs N twoS m₁ d hl₁ hh₁ hp₁ w ⊆
        relaxedOrbitalRDMs N twoS m₂ d hl₂ hh₂ hp₂ w := by
    rintro m₁ m₂ hl₁ hh₁ hp₁ hl₂ hh₂ hp₂ _ ⟨Γ, hΓ, rfl⟩
    obtain ⟨V, hV, hconj⟩ := sectorOrbitalRDMLin_ladder_conj hl₁ hh₁ hp₁ hl₂ hh₂ hp₂
    exact ⟨V * Γ * star V, unitary_conj_mem_ensembleSpinStates hV hΓ, (hconj Γ).symm⟩
  exact subset_antisymm (hsub twoM twoM' hlo hhi hpar hlo' hhi' hpar')
    (hsub twoM' twoM hlo' hhi' hpar' hlo hhi hpar)

end PureAndRelaxedRDMs

end Papers.arxiv_2412_01805
