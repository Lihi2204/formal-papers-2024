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

public import PaperLib.Analysis.Convex.MajorizationPolytope
public import PaperLib.Analysis.Convex.NonconvexEnvelope
public import Papers.arxiv_2412_01805.SpectralPolytopeEquiv

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.UnitaryGroup.SchurHorn

/-!
# Functional Applications: GOK Ensemble Principle, Spin-Adapted `w`-RDMFT, and Lattice EDFT

Formalization of Sections 5, 5.1, and 5.2 of Liebert–Castillo–Labbé–Maciazek–Schilling
(`arXiv:2412.01805v2`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **GOK ensemble variational principle (`Eq. (53)`)**: `gokEnergy`,
   `isLeast_re_trace_mul_isoSpectral`, `isLeast_re_trace_mul_majorized`, and
   `gok_variational_principle`.
2. **Orbital one-body lift and sector GOK energy (`Eq. (54)`)**: `orbitalOneBodyOp` (with spin
   commutation and sector invariance), `sectorOrbitalHam` (Hermiticity, trace pairing with
   `sectorOrbitalRDMLin`, and diagonal specialization), `gokSectorEnergy`,
   `gokSectorEnergy_eq_sum_eigenvalues`, and concavity (`concaveOn_gokSectorEnergy`,
   `concaveOn_gokSectorEnergy_hermitian`).
3. **Spin-adapted `w`-RDMFT functionals (`Eqs. (55)–(57)`)**: `pureFunctionalCS`,
   `ensembleFunctionalCS`, `universalFunctionalLF`, exact domain characterizations and minimum
   attainment (`pureFunctionalCS_isLeast`, `ensembleFunctionalCS_isLeast`), convexity
   (`convexOn_ensembleFunctionalCS`), convex envelope theorem
   (`isConvexEnvelopeOf_ensembleFunctionalCS`, `ensembleFunctionalCS_eq_convexEnvelopeOf`),
   Legendre–Fenchel / constrained-search duality (`universalFunctionalLF_eq_ensembleFunctionalCS`),
   and unboundedness outside `relaxedOrbitalRDMs` (`not_bddAbove_universalFunctionalLF_of_notMem`).
4. **Lattice EDFT domain and Schur–Horn majorization (`Eqs. (58)–(60)`)**: `siteOccs`,
   `admissibleSiteOccs`, `latticeFunctionalCS` (minimum attainment and convexity),
   `siteOccs_majorizedBy_eigenvalues₀`, domain coincidence (`admissibleSiteOccs_eq_spectralSet`,
   `admissibleSiteOccs_eq_spectralPolytopeVRep`),
   `mem_spectralPolytopeVRep_iff_exists_convexComb_majorizedBy`, and the majorization chain
   `siteOccs_chain_majorizedBy`.

## Source correspondence

* `w-spin-v5quantum.tex` (`arXiv:2412.01805v2`), Section 5
  (`w-spin-v5quantum.tex:628`, lines 630–635), Section 5.1 (`w-spin-v5quantum.tex:637`,
  lines 639–660), and Section 5.2 (`w-spin-v5quantum.tex:661`, lines 661–681).

## Formalization Notes

None in this module; see `ConfigurationPoset.lean`.
-/

public section

open scoped ComplexOrder InnerProductSpace Matrix

namespace Papers.arxiv_2412_01805

open Finset

section GOKVariational

/-- Gross–Oliveira–Kohn `w`-weighted energy `E_w = ∑ k, w k * E_k` of a Hermitian matrix `H`
with increasingly ordered eigenvalues `hH.eigenvaluesInc` (`Eq. (53)`). -/
noncomputable def gokEnergy {m : Type*} [Fintype m] [DecidableEq m] {H : Matrix m m ℂ}
    (hH : H.IsHermitian) (w : Fin (Fintype.card m) → ℝ) : ℝ :=
  ∑ k, w k * hH.eigenvaluesInc k

/-- Definitional expansion of `gokEnergy`. -/
theorem gokEnergy_def {m : Type*} [Fintype m] [DecidableEq m] {H : Matrix m m ℂ}
    (hH : H.IsHermitian) (w : Fin (Fintype.card m) → ℝ) :
    gokEnergy hH w = ∑ k, w k * hH.eigenvaluesInc k := by
  rfl

/-- For antitone weights `w`, `gokEnergy hH w` is the minimum of `RCLike.re (H * Γ).trace` over
the fixed-spectrum unitary orbit `Matrix.isoSpectralHermitianSet ℂ m w`. -/
theorem isLeast_re_trace_mul_isoSpectral {m : Type*} [Fintype m] [DecidableEq m]
    {H : Matrix m m ℂ} (hH : H.IsHermitian) {w : Fin (Fintype.card m) → ℝ} (hw : Antitone w) :
    IsLeast ((fun Γ ↦ RCLike.re (H * Γ).trace) '' Matrix.isoSpectralHermitianSet ℂ m w)
      (gokEnergy hH w) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨Γ, hΓ, htr⟩ := hH.exists_mem_isoSpectralHermitianSet_re_trace_mul_eq_min w
    refine ⟨Γ, hΓ, ?_⟩
    dsimp only
    rw [htr, TauCeti.decSort_eq_self_of_antitone hw, gokEnergy_def]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  · rintro _ ⟨Γ, hΓ, rfl⟩
    have hle := hH.sum_eigenvaluesInc_mul_decSort_le_re_trace_mul
      (Matrix.isoSpectralHermitianSet_subset_majorizedHermitianSet w hΓ)
    rw [TauCeti.decSort_eq_self_of_antitone hw] at hle
    rw [gokEnergy_def]
    calc ∑ k, w k * hH.eigenvaluesInc k
        = ∑ k, hH.eigenvaluesInc k * w k := Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
      _ ≤ RCLike.re (H * Γ).trace := hle

/-- For antitone weights `w`, `gokEnergy hH w` is also the minimum of `RCLike.re (H * Γ).trace`
over the convex-relaxed majorized ensemble `Matrix.majorizedHermitianSet ℂ m w`. -/
theorem isLeast_re_trace_mul_majorized {m : Type*} [Fintype m] [DecidableEq m]
    {H : Matrix m m ℂ} (hH : H.IsHermitian) {w : Fin (Fintype.card m) → ℝ} (hw : Antitone w) :
    IsLeast ((fun Γ ↦ RCLike.re (H * Γ).trace) '' Matrix.majorizedHermitianSet ℂ m w)
      (gokEnergy hH w) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨Γ, hΓ, htr⟩ := hH.exists_mem_isoSpectralHermitianSet_re_trace_mul_eq_min w
    refine ⟨Γ, Matrix.isoSpectralHermitianSet_subset_majorizedHermitianSet w hΓ, ?_⟩
    dsimp only
    rw [htr, TauCeti.decSort_eq_self_of_antitone hw, gokEnergy_def]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  · rintro _ ⟨Γ, hΓ, rfl⟩
    have hle := hH.sum_eigenvaluesInc_mul_decSort_le_re_trace_mul hΓ
    rw [TauCeti.decSort_eq_self_of_antitone hw] at hle
    rw [gokEnergy_def]
    calc ∑ k, w k * hH.eigenvaluesInc k
        = ∑ k, hH.eigenvaluesInc k * w k := Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
      _ ≤ RCLike.re (H * Γ).trace := hle

/-- **GOK ensemble variational principle (`Eq. (53)`)**: for any Hermitian matrix `H` and
antitone weights `w`, `gokEnergy hH w` coincides with the infimum of `RCLike.re (H * Γ).trace`
over both `isoSpectralHermitianSet` and its convex hull `majorizedHermitianSet`. -/
theorem gok_variational_principle {m : Type*} [Fintype m] [DecidableEq m]
    {H : Matrix m m ℂ} (hH : H.IsHermitian) {w : Fin (Fintype.card m) → ℝ} (hw : Antitone w) :
    gokEnergy hH w =
        sInf ((fun Γ ↦ RCLike.re (H * Γ).trace) '' Matrix.isoSpectralHermitianSet ℂ m w) ∧
      sInf ((fun Γ ↦ RCLike.re (H * Γ).trace) '' Matrix.isoSpectralHermitianSet ℂ m w) =
        sInf ((fun Γ ↦ RCLike.re (H * Γ).trace) '' Matrix.majorizedHermitianSet ℂ m w) := by
  have h1 := hH.sInf_re_trace_mul_isoSpectral hw
  have h2 := hH.sInf_re_trace_mul_majorized hw
  rw [← gokEnergy_def] at h1 h2
  exact ⟨h1.symm, h1.trans h2.symm⟩

end GOKVariational

section OrbitalOneBodyAndSectorGOK

/-- Second-quantized lift of an orbital one-body operator `h_l : Matrix (Fin d) (Fin d) ℂ` to
`FermionHilbertSpace N d`, defined so that `Tr_N[orbitalOneBodyOp h_l ∘ Γ] = Tr_1[h_l * μ(Γ)]`.
-/
noncomputable def orbitalOneBodyOp (N d : ℕ) (h_l : Matrix (Fin d) (Fin d) ℂ) :
    FermionHilbertSpace N d →ₗ[ℂ] FermionHilbertSpace N d :=
  ∑ i : Fin d, ∑ j : Fin d, h_l i j • uGenOp N d j i

/-- Definitional expansion of `orbitalOneBodyOp`. -/
theorem orbitalOneBodyOp_def (N d : ℕ) (h_l : Matrix (Fin d) (Fin d) ℂ) :
    orbitalOneBodyOp N d h_l = ∑ i : Fin d, ∑ j : Fin d, h_l i j • uGenOp N d j i := by
  rfl

private lemma orbitalOneBodyOp_comm_of_uGenOp_comm {N d : ℕ}
    (h_l : Matrix (Fin d) (Fin d) ℂ)
    {T : FermionHilbertSpace N d →ₗ[ℂ] FermionHilbertSpace N d}
    (hcomm : ∀ i j : Fin d, uGenOp N d i j ∘ₗ T = T ∘ₗ uGenOp N d i j) :
    orbitalOneBodyOp N d h_l ∘ₗ T = T ∘ₗ orbitalOneBodyOp N d h_l := by
  refine LinearMap.ext fun ψ ↦ ?_
  rw [orbitalOneBodyOp_def]
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  exact LinearMap.congr_fun (hcomm j i) ψ

/-- `orbitalOneBodyOp N d h_l` commutes with `spinSzOp N d`. -/
theorem orbitalOneBodyOp_comm_spinSz (N d : ℕ) (h_l : Matrix (Fin d) (Fin d) ℂ) :
    orbitalOneBodyOp N d h_l ∘ₗ spinSzOp N d = spinSzOp N d ∘ₗ orbitalOneBodyOp N d h_l :=
  orbitalOneBodyOp_comm_of_uGenOp_comm h_l (uGenOp_comm_spinSz N d)

/-- `orbitalOneBodyOp N d h_l` commutes with `spinSpOp N d`. -/
theorem orbitalOneBodyOp_comm_spinSp (N d : ℕ) (h_l : Matrix (Fin d) (Fin d) ℂ) :
    orbitalOneBodyOp N d h_l ∘ₗ spinSpOp N d = spinSpOp N d ∘ₗ orbitalOneBodyOp N d h_l :=
  orbitalOneBodyOp_comm_of_uGenOp_comm h_l (uGenOp_comm_spinSp N d)

/-- `orbitalOneBodyOp N d h_l` commutes with `spinSmOp N d`. -/
theorem orbitalOneBodyOp_comm_spinSm (N d : ℕ) (h_l : Matrix (Fin d) (Fin d) ℂ) :
    orbitalOneBodyOp N d h_l ∘ₗ spinSmOp N d = spinSmOp N d ∘ₗ orbitalOneBodyOp N d h_l :=
  orbitalOneBodyOp_comm_of_uGenOp_comm h_l (uGenOp_comm_spinSm N d)

/-- `orbitalOneBodyOp N d h_l` commutes with `spinCasimirOp N d`. -/
theorem orbitalOneBodyOp_comm_spinCasimir (N d : ℕ) (h_l : Matrix (Fin d) (Fin d) ℂ) :
    orbitalOneBodyOp N d h_l ∘ₗ spinCasimirOp N d =
      spinCasimirOp N d ∘ₗ orbitalOneBodyOp N d h_l := by
  rw [spinCasimirOp_def]
  exact Sl2StarRep.IsSl2StarRep.comm_casimirOp_of_comm (orbitalOneBodyOp_comm_spinSz N d h_l)
    (orbitalOneBodyOp_comm_spinSp N d h_l) (orbitalOneBodyOp_comm_spinSm N d h_l)

/-- `orbitalOneBodyOp N d h_l` preserves every `(twoS, twoM)` spin symmetry sector. -/
theorem orbitalOneBodyOp_mem_symmSector {N twoS : ℕ} {twoM : ℤ} {d : ℕ}
    (h_l : Matrix (Fin d) (Fin d) ℂ) {v : FermionHilbertSpace N d}
    (hv : v ∈ symmSector N twoS twoM d) :
    orbitalOneBodyOp N d h_l v ∈ symmSector N twoS twoM d :=
  Sl2StarRep.IsSl2StarRep.mem_sector_map_of_comm (orbitalOneBodyOp_comm_spinSz N d h_l)
    (orbitalOneBodyOp_comm_spinSp N d h_l) (orbitalOneBodyOp_comm_spinSm N d h_l) hv

/-- Sector matrix representation of the orbital one-body Hamiltonian lifted from `h_l` in
`spinConfigBasis`. -/
noncomputable def sectorOrbitalHam (N twoS : ℕ) (twoM : ℤ) (d : ℕ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ))
    (hpar : Even ((twoS : ℤ) - twoM)) (h_l : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (SpinConfigState N twoS d) (SpinConfigState N twoS d) ℂ :=
  ∑ i : Fin d, ∑ j : Fin d, h_l i j • sectorUGenMat N twoS twoM d hlo hhi hpar j i

/-- Definitional expansion of `sectorOrbitalHam`. -/
theorem sectorOrbitalHam_def (N twoS : ℕ) (twoM : ℤ) (d : ℕ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ))
    (hpar : Even ((twoS : ℤ) - twoM)) (h_l : Matrix (Fin d) (Fin d) ℂ) :
    sectorOrbitalHam N twoS twoM d hlo hhi hpar h_l =
      ∑ i : Fin d, ∑ j : Fin d, h_l i j • sectorUGenMat N twoS twoM d hlo hhi hpar j i := by
  rfl

/-- `sectorOrbitalHam` is Hermitian whenever `h_l` is Hermitian. -/
theorem sectorOrbitalHam_isHermitian {N twoS : ℕ} {twoM : ℤ} {d : ℕ}
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ))
    (hpar : Even ((twoS : ℤ) - twoM)) {h_l : Matrix (Fin d) (Fin d) ℂ}
    (hh : h_l.IsHermitian) :
    (sectorOrbitalHam N twoS twoM d hlo hhi hpar h_l).IsHermitian := by
  rw [Matrix.IsHermitian, sectorOrbitalHam_def]
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, RCLike.star_def,
    sectorUGenMat_conjTranspose]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hij : star (h_l j i) = h_l i j := by
    rw [← Matrix.conjTranspose_apply, hh.eq]
  rw [RCLike.star_def] at hij
  rw [hij]

/-- Complex trace pairing identity between the orbital 1RDM map `μ = sectorOrbitalRDMLin` and the
sector orbital lift `sectorOrbitalHam`. -/
theorem trace_mul_sectorOrbitalRDMLin {N twoS : ℕ} {twoM : ℤ} {d : ℕ}
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ))
    (hpar : Even ((twoS : ℤ) - twoM)) (h_l : Matrix (Fin d) (Fin d) ℂ)
    (Γ : Matrix (SpinConfigState N twoS d) (SpinConfigState N twoS d) ℂ) :
    (h_l * sectorOrbitalRDMLin N twoS twoM d hlo hhi hpar Γ).trace =
      (sectorOrbitalHam N twoS twoM d hlo hhi hpar h_l * Γ).trace := by
  calc (h_l * sectorOrbitalRDMLin N twoS twoM d hlo hhi hpar Γ).trace
      = ∑ i : Fin d, ∑ j : Fin d,
          h_l i j * (sectorUGenMat N twoS twoM d hlo hhi hpar j i * Γ).trace := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
            sectorOrbitalRDMLin_apply, sectorOrbitalRDM_apply]
    _ = ∑ i : Fin d, ∑ j : Fin d,
          (h_l i j • sectorUGenMat N twoS twoM d hlo hhi hpar j i * Γ).trace := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    _ = ((∑ i : Fin d, ∑ j : Fin d,
            h_l i j • sectorUGenMat N twoS twoM d hlo hhi hpar j i) * Γ).trace := by
          simp only [Finset.sum_mul, Matrix.trace_sum]
    _ = (sectorOrbitalHam N twoS twoM d hlo hhi hpar h_l * Γ).trace := by
          rw [sectorOrbitalHam_def]

/-- Real-part trace pairing identity between `sectorOrbitalRDMLin` and `sectorOrbitalHam`. -/
theorem re_trace_mul_sectorOrbitalRDMLin {N twoS : ℕ} {twoM : ℤ} {d : ℕ}
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ))
    (hpar : Even ((twoS : ℤ) - twoM)) (h_l : Matrix (Fin d) (Fin d) ℂ)
    (Γ : Matrix (SpinConfigState N twoS d) (SpinConfigState N twoS d) ℂ) :
    RCLike.re ((h_l * sectorOrbitalRDMLin N twoS twoM d hlo hhi hpar Γ).trace) =
      RCLike.re ((sectorOrbitalHam N twoS twoM d hlo hhi hpar h_l * Γ).trace) :=
  congrArg RCLike.re (trace_mul_sectorOrbitalRDMLin hlo hhi hpar h_l Γ)

/-- Specialization of `sectorOrbitalHam` to a real diagonal orbital Hamiltonian `diag(η)`. -/
theorem sectorOrbitalHam_diagonal {N twoS : ℕ} {twoM : ℤ} {d : ℕ}
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ))
    (hpar : Even ((twoS : ℤ) - twoM)) (η : Fin d → ℝ) :
    sectorOrbitalHam N twoS twoM d hlo hhi hpar (Matrix.diagonal fun i ↦ (η i : ℂ)) =
      ∑ i : Fin d, (η i : ℂ) • sectorUGenMat N twoS twoM d hlo hhi hpar i i := by
  rw [sectorOrbitalHam_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i
    (fun j _ hji ↦ by rw [Matrix.diagonal_apply_ne _ hji.symm, zero_smul])
    (fun h ↦ absurd (Finset.mem_univ i) h), Matrix.diagonal_apply_eq]

private lemma sectorOrbitalHam_zero (N twoS : ℕ) (twoM : ℤ) (d : ℕ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ))
    (hpar : Even ((twoS : ℤ) - twoM)) :
    sectorOrbitalHam N twoS twoM d hlo hhi hpar 0 = 0 := by
  rw [sectorOrbitalHam_def]
  simp only [Matrix.zero_apply, zero_smul, Finset.sum_const_zero]

private lemma sectorOrbitalHam_add (N twoS : ℕ) (twoM : ℤ) (d : ℕ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ))
    (hpar : Even ((twoS : ℤ) - twoM)) (h₁ h₂ : Matrix (Fin d) (Fin d) ℂ) :
    sectorOrbitalHam N twoS twoM d hlo hhi hpar (h₁ + h₂) =
      sectorOrbitalHam N twoS twoM d hlo hhi hpar h₁ +
        sectorOrbitalHam N twoS twoM d hlo hhi hpar h₂ := by
  simp only [sectorOrbitalHam_def, Matrix.add_apply, add_smul, Finset.sum_add_distrib]

private lemma sectorOrbitalHam_smul_real (N twoS : ℕ) (twoM : ℤ) (d : ℕ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ))
    (hpar : Even ((twoS : ℤ) - twoM)) (a : ℝ) (h_l : Matrix (Fin d) (Fin d) ℂ) :
    sectorOrbitalHam N twoS twoM d hlo hhi hpar (a • h_l) =
      a • sectorOrbitalHam N twoS twoM d hlo hhi hpar h_l := by
  simp only [sectorOrbitalHam_def, Matrix.smul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  exact smul_assoc _ _ _

/-- Sector GOK ensemble ground-state energy functional `E^{(S,M)}_w(h_l)` for a fixed interaction
`W` and variable orbital one-body Hamiltonian `h_l` (`Eq. (54)`). -/
noncomputable def gokSectorEnergy (N twoS : ℕ) (twoM : ℤ) (d : ℕ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ))
    (hpar : Even ((twoS : ℤ) - twoM))
    (W : Matrix (SpinConfigState N twoS d) (SpinConfigState N twoS d) ℂ)
    (h_l : Matrix (Fin d) (Fin d) ℂ)
    (w : Fin (Fintype.card (SpinConfigState N twoS d)) → ℝ) : ℝ :=
  sInf ((fun Γ ↦
    RCLike.re (((W + sectorOrbitalHam N twoS twoM d hlo hhi hpar h_l) * Γ).trace)) ''
      ensembleSpinStates N twoS d w)

/-- Definitional expansion of `gokSectorEnergy`. -/
theorem gokSectorEnergy_def (N twoS : ℕ) (twoM : ℤ) (d : ℕ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ))
    (hpar : Even ((twoS : ℤ) - twoM))
    (W : Matrix (SpinConfigState N twoS d) (SpinConfigState N twoS d) ℂ)
    (h_l : Matrix (Fin d) (Fin d) ℂ)
    (w : Fin (Fintype.card (SpinConfigState N twoS d)) → ℝ) :
    gokSectorEnergy N twoS twoM d hlo hhi hpar W h_l w =
      sInf ((fun Γ ↦
        RCLike.re (((W + sectorOrbitalHam N twoS twoM d hlo hhi hpar h_l) * Γ).trace)) ''
          ensembleSpinStates N twoS d w) := by
  rfl

private lemma bddBelow_re_trace_mul_ensemble {N twoS d : ℕ}
    (H : Matrix (SpinConfigState N twoS d) (SpinConfigState N twoS d) ℂ)
    (w : Fin (Fintype.card (SpinConfigState N twoS d)) → ℝ) :
    BddBelow ((fun Γ ↦ RCLike.re (H * Γ).trace) '' ensembleSpinStates N twoS d w) := by
  have hcont : Continuous fun Γ : Matrix (SpinConfigState N twoS d) (SpinConfigState N twoS d) ℂ ↦
      RCLike.re (H * Γ).trace :=
    RCLike.continuous_re.comp
      (Continuous.matrix_trace (Continuous.matrix_mul continuous_const continuous_id))
  exact ((isCompact_ensembleSpinStates N twoS d w).image hcont).bddBelow

/-- Any ensemble state `Γ ∈ ensembleSpinStates N twoS d w` provides an upper bound on
`gokSectorEnergy`. -/
theorem gokSectorEnergy_le_re_trace {N twoS : ℕ} {twoM : ℤ} {d : ℕ}
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ))
    (hpar : Even ((twoS : ℤ) - twoM))
    (W : Matrix (SpinConfigState N twoS d) (SpinConfigState N twoS d) ℂ)
    (h_l : Matrix (Fin d) (Fin d) ℂ)
    {w : Fin (Fintype.card (SpinConfigState N twoS d)) → ℝ}
    {Γ : Matrix (SpinConfigState N twoS d) (SpinConfigState N twoS d) ℂ}
    (hΓ : Γ ∈ ensembleSpinStates N twoS d w) :
    gokSectorEnergy N twoS twoM d hlo hhi hpar W h_l w ≤
      RCLike.re (((W + sectorOrbitalHam N twoS twoM d hlo hhi hpar h_l) * Γ).trace) := by
  rw [gokSectorEnergy_def]
  exact csInf_le (bddBelow_re_trace_mul_ensemble _ w) ⟨Γ, hΓ, rfl⟩

/-- **Sector GOK variational principle (`Eq. (54)`)**: for Hermitian `W`, Hermitian `h_l`, and
zero-padded nonnegative antitone weights `w`, `gokSectorEnergy` equals the `w`-weighted sum of the
lowest `r` eigenvalues of `H = W + sectorOrbitalHam h_l`, and is attained as the minimum over both
`pureSpinStates` and `ensembleSpinStates`. -/
theorem gokSectorEnergy_eq_sum_eigenvalues {N twoS : ℕ} (twoM : ℤ) {d r : ℕ}
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ))
    (hpar : Even ((twoS : ℤ) - twoM))
    (hr : r ≤ Fintype.card (SpinConfigState N twoS d))
    {W : Matrix (SpinConfigState N twoS d) (SpinConfigState N twoS d) ℂ} (hW : W.IsHermitian)
    {h_l : Matrix (Fin d) (Fin d) ℂ} (hh : h_l.IsHermitian)
    {w : Fin r → ℝ} (hw : Antitone w) (hw0 : ∀ J : Fin r, 0 ≤ w J) :
    let H := W + sectorOrbitalHam N twoS twoM d hlo hhi hpar h_l
    let hH : H.IsHermitian := hW.add (sectorOrbitalHam_isHermitian hlo hhi hpar hh)
    gokSectorEnergy N twoS twoM d hlo hhi hpar W h_l (zeroPadWeights hr w) =
        ∑ J : Fin r, w J * hH.eigenvaluesInc ⟨J.1, lt_of_lt_of_le J.2 hr⟩ ∧
      gokSectorEnergy N twoS twoM d hlo hhi hpar W h_l (zeroPadWeights hr w) =
        sInf ((fun Γ ↦ RCLike.re ((H * Γ).trace)) ''
          pureSpinStates N twoS d (zeroPadWeights hr w)) ∧
      IsLeast ((fun Γ ↦ RCLike.re ((H * Γ).trace)) ''
          pureSpinStates N twoS d (zeroPadWeights hr w))
        (gokSectorEnergy N twoS twoM d hlo hhi hpar W h_l (zeroPadWeights hr w)) ∧
      IsLeast ((fun Γ ↦ RCLike.re ((H * Γ).trace)) ''
          ensembleSpinStates N twoS d (zeroPadWeights hr w))
        (gokSectorEnergy N twoS twoM d hlo hhi hpar W h_l (zeroPadWeights hr w)) := by
  intro H hH
  have hw_anti := zeroPadWeights_antitone hr hw hw0
  have hvg := gok_variational_principle hH hw_anti
  have hleast_iso := isLeast_re_trace_mul_isoSpectral hH hw_anti
  have hleast_maj := isLeast_re_trace_mul_majorized hH hw_anti
  have hgok_eq : gokEnergy hH (zeroPadWeights hr w) =
      gokSectorEnergy N twoS twoM d hlo hhi hpar W h_l (zeroPadWeights hr w) := by
    rw [gokSectorEnergy_def, ensembleSpinStates_def, ← hvg.2, ← hvg.1]
  rw [← hgok_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [gokEnergy_def, sum_zeroPadWeights_mul hr w hH.eigenvaluesInc]
  · rw [pureSpinStates_def]; exact hvg.1
  · simpa only [pureSpinStates_def] using hleast_iso
  · simpa only [ensembleSpinStates_def] using hleast_maj

/-- `gokSectorEnergy` is concave on `Matrix (Fin d) (Fin d) ℂ`. -/
theorem concaveOn_gokSectorEnergy (N twoS : ℕ) (twoM : ℤ) (d : ℕ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ))
    (hpar : Even ((twoS : ℤ) - twoM))
    (W : Matrix (SpinConfigState N twoS d) (SpinConfigState N twoS d) ℂ)
    (w : Fin (Fintype.card (SpinConfigState N twoS d)) → ℝ) :
    ConcaveOn ℝ Set.univ
      (fun h_l ↦ gokSectorEnergy N twoS twoM d hlo hhi hpar W h_l w) := by
  refine ⟨convex_univ, fun h₁ _ h₂ _ a b ha hb hab ↦ ?_⟩
  dsimp only
  conv_rhs => rw [gokSectorEnergy_def]
  refine le_csInf ((ensembleSpinStates_nonempty N twoS d w).image _) ?_
  rintro _ ⟨Γ, hΓ, rfl⟩
  have hlin :
      RCLike.re (((W + sectorOrbitalHam N twoS twoM d hlo hhi hpar (a • h₁ + b • h₂)) * Γ).trace) =
        a * RCLike.re (((W + sectorOrbitalHam N twoS twoM d hlo hhi hpar h₁) * Γ).trace) +
          b * RCLike.re (((W + sectorOrbitalHam N twoS twoM d hlo hhi hpar h₂) * Γ).trace) := by
    have hW_eq : (W : Matrix (SpinConfigState N twoS d) (SpinConfigState N twoS d) ℂ) =
        a • W + b • W := by
      rw [← add_smul, hab, one_smul]
    have hH_eq :
        W + sectorOrbitalHam N twoS twoM d hlo hhi hpar (a • h₁ + b • h₂) =
          a • (W + sectorOrbitalHam N twoS twoM d hlo hhi hpar h₁) +
            b • (W + sectorOrbitalHam N twoS twoM d hlo hhi hpar h₂) := by
      rw [sectorOrbitalHam_add, sectorOrbitalHam_smul_real, sectorOrbitalHam_smul_real]
      conv_lhs => rw [hW_eq]
      rw [smul_add, smul_add]
      abel
    rw [hH_eq, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_add,
      Matrix.trace_smul, Matrix.trace_smul, Complex.real_smul, Complex.real_smul, map_add]
    simp only [RCLike.re_to_complex, Complex.re_ofReal_mul]
  dsimp only
  rw [hlin]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (gokSectorEnergy_le_re_trace hlo hhi hpar W h₁ hΓ) ha)
    (mul_le_mul_of_nonneg_left (gokSectorEnergy_le_re_trace hlo hhi hpar W h₂ hΓ) hb)

/-- `gokSectorEnergy` is concave on the real subspace of Hermitian orbital Hamiltonians. -/
theorem concaveOn_gokSectorEnergy_hermitian (N twoS : ℕ) (twoM : ℤ) (d : ℕ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ))
    (hpar : Even ((twoS : ℤ) - twoM))
    (W : Matrix (SpinConfigState N twoS d) (SpinConfigState N twoS d) ℂ)
    (w : Fin (Fintype.card (SpinConfigState N twoS d)) → ℝ) :
    ConcaveOn ℝ { h_l : Matrix (Fin d) (Fin d) ℂ | h_l.IsHermitian }
      (fun h_l ↦ gokSectorEnergy N twoS twoM d hlo hhi hpar W h_l w) :=
  (concaveOn_gokSectorEnergy N twoS twoM d hlo hhi hpar W w).subset (Set.subset_univ _)
    fun _ h₁ _ h₂ a b _ _ _ ↦ (h₁.smul (IsSelfAdjoint.all a)).add (h₂.smul (IsSelfAdjoint.all b))

end OrbitalOneBodyAndSectorGOK

section SpinAdaptedRDMFT

/-- Pure / fixed-spectrum constrained-search functional `\mathcal{F}^{(S,M)}(w)` (`Eq. (57)`). -/
noncomputable def pureFunctionalCS (N twoS : ℕ) (twoM : ℤ) (d : ℕ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ))
    (hpar : Even ((twoS : ℤ) - twoM))
    (W : Matrix (SpinConfigState N twoS d) (SpinConfigState N twoS d) ℂ)
    (w : Fin (Fintype.card (SpinConfigState N twoS d)) → ℝ)
    (γ : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  sInf { e : ℝ | ∃ Γ ∈ pureSpinStates N twoS d w,
    sectorOrbitalRDMLin N twoS twoM d hlo hhi hpar Γ = γ ∧ e = RCLike.re (W * Γ).trace }

/-- Definitional expansion of `pureFunctionalCS`. -/
theorem pureFunctionalCS_def (N twoS : ℕ) (twoM : ℤ) (d : ℕ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ))
    (hpar : Even ((twoS : ℤ) - twoM))
    (W : Matrix (SpinConfigState N twoS d) (SpinConfigState N twoS d) ℂ)
    (w : Fin (Fintype.card (SpinConfigState N twoS d)) → ℝ)
    (γ : Matrix (Fin d) (Fin d) ℂ) :
    pureFunctionalCS N twoS twoM d hlo hhi hpar W w γ =
      sInf { e : ℝ | ∃ Γ ∈ pureSpinStates N twoS d w,
        sectorOrbitalRDMLin N twoS twoM d hlo hhi hpar Γ = γ ∧ e = RCLike.re (W * Γ).trace } := by
  rfl

/-- Ensemble constrained-search functional `\overline{\mathcal{F}}^{(S,M)}(w)` (`Eq. (56)`). -/
noncomputable def ensembleFunctionalCS (N twoS : ℕ) (twoM : ℤ) (d : ℕ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ))
    (hpar : Even ((twoS : ℤ) - twoM))
    (W : Matrix (SpinConfigState N twoS d) (SpinConfigState N twoS d) ℂ)
    (w : Fin (Fintype.card (SpinConfigState N twoS d)) → ℝ)
    (γ : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  sInf { e : ℝ | ∃ Γ ∈ ensembleSpinStates N twoS d w,
    sectorOrbitalRDMLin N twoS twoM d hlo hhi hpar Γ = γ ∧ e = RCLike.re (W * Γ).trace }

/-- Definitional expansion of `ensembleFunctionalCS`. -/
theorem ensembleFunctionalCS_def (N twoS : ℕ) (twoM : ℤ) (d : ℕ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ))
    (hpar : Even ((twoS : ℤ) - twoM))
    (W : Matrix (SpinConfigState N twoS d) (SpinConfigState N twoS d) ℂ)
    (w : Fin (Fintype.card (SpinConfigState N twoS d)) → ℝ)
    (γ : Matrix (Fin d) (Fin d) ℂ) :
    ensembleFunctionalCS N twoS twoM d hlo hhi hpar W w γ =
      sInf { e : ℝ | ∃ Γ ∈ ensembleSpinStates N twoS d w,
        sectorOrbitalRDMLin N twoS twoM d hlo hhi hpar Γ = γ ∧ e = RCLike.re (W * Γ).trace } := by
  rfl

/-- Legendre–Fenchel universal interaction functional `\overline{\mathcal{F}}^{(S,M)}(w)`
(`Eq. (55)`). -/
noncomputable def universalFunctionalLF (N twoS : ℕ) (twoM : ℤ) (d : ℕ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ))
    (hpar : Even ((twoS : ℤ) - twoM))
    (W : Matrix (SpinConfigState N twoS d) (SpinConfigState N twoS d) ℂ)
    (w : Fin (Fintype.card (SpinConfigState N twoS d)) → ℝ)
    (γ : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  sSup { e : ℝ | ∃ h_l : Matrix (Fin d) (Fin d) ℂ, h_l.IsHermitian ∧
    e = gokSectorEnergy N twoS twoM d hlo hhi hpar W h_l w - RCLike.re (h_l * γ).trace }

/-- Definitional expansion of `universalFunctionalLF`. -/
theorem universalFunctionalLF_def (N twoS : ℕ) (twoM : ℤ) (d : ℕ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ))
    (hpar : Even ((twoS : ℤ) - twoM))
    (W : Matrix (SpinConfigState N twoS d) (SpinConfigState N twoS d) ℂ)
    (w : Fin (Fintype.card (SpinConfigState N twoS d)) → ℝ)
    (γ : Matrix (Fin d) (Fin d) ℂ) :
    universalFunctionalLF N twoS twoM d hlo hhi hpar W w γ =
      sSup { e : ℝ | ∃ h_l : Matrix (Fin d) (Fin d) ℂ, h_l.IsHermitian ∧
        e = gokSectorEnergy N twoS twoM d hlo hhi hpar W h_l w - RCLike.re (h_l * γ).trace } := by
  rfl

/-- Domain of `pureFunctionalCS`: compatibility with `pureSpinStates` coincides with
`fixedSpecOrbitalRDMs`. -/
theorem pureFunctionalDomain_iff {N twoS : ℕ} {twoM : ℤ} {d : ℕ}
    {hlo : -(twoS : ℤ) ≤ twoM} {hhi : twoM ≤ (twoS : ℤ)}
    {hpar : Even ((twoS : ℤ) - twoM)}
    {w : Fin (Fintype.card (SpinConfigState N twoS d)) → ℝ}
    {γ : Matrix (Fin d) (Fin d) ℂ} :
    (∃ Γ ∈ pureSpinStates N twoS d w,
        sectorOrbitalRDMLin N twoS twoM d hlo hhi hpar Γ = γ) ↔
      γ ∈ fixedSpecOrbitalRDMs N twoS twoM d hlo hhi hpar w :=
  mem_fixedSpecOrbitalRDMs_iff.symm

/-- Domain of `ensembleFunctionalCS`: compatibility with `ensembleSpinStates` coincides with
`relaxedOrbitalRDMs`. -/
theorem ensembleFunctionalDomain_iff {N twoS : ℕ} {twoM : ℤ} {d : ℕ}
    {hlo : -(twoS : ℤ) ≤ twoM} {hhi : twoM ≤ (twoS : ℤ)}
    {hpar : Even ((twoS : ℤ) - twoM)}
    {w : Fin (Fintype.card (SpinConfigState N twoS d)) → ℝ}
    {γ : Matrix (Fin d) (Fin d) ℂ} :
    (∃ Γ ∈ ensembleSpinStates N twoS d w,
        sectorOrbitalRDMLin N twoS twoM d hlo hhi hpar Γ = γ) ↔
      γ ∈ relaxedOrbitalRDMs N twoS twoM d hlo hhi hpar w :=
  mem_relaxedOrbitalRDMs_iff.symm

/-- Explicit characterization of the domain of `ensembleFunctionalCS` via `spectralPolytopeVRep`
for zero-padded nonnegative antitone weights. -/
theorem ensembleFunctionalDomain_iff_spectralPolytopeVRep {N twoS : ℕ} {twoM : ℤ} {d r : ℕ}
    {hlo : -(twoS : ℤ) ≤ twoM} {hhi : twoM ≤ (twoS : ℤ)}
    {hpar : Even ((twoS : ℤ) - twoM)}
    (hr : r ≤ Fintype.card (SpinConfigState N twoS d))
    (hd_ne : Nonempty (Fin d)) {w : Fin r → ℝ} (hw : Antitone w) (hw0 : ∀ J, 0 ≤ w J)
    {γ : Matrix (Fin d) (Fin d) ℂ} :
    (∃ Γ ∈ ensembleSpinStates N twoS d (zeroPadWeights hr w),
        sectorOrbitalRDMLin N twoS twoM d hlo hhi hpar Γ = γ) ↔
      ∃ hγ : γ.IsHermitian,
        hγ.eigenvalues₀ ∘ (finCongr (Fintype.card_fin d)).symm ∈
          spectralPolytopeVRep N twoS d r w := by
  rw [ensembleFunctionalDomain_iff, mem_relaxedOrbitalRDMs_iff_eigenvalues₀]
  exact exists_congr fun hγ ↦ mem_spectralSet_iff_mem_spectralPolytopeVRep twoM hlo hhi hpar hr
    hd_ne hw hw0

private lemma isLeast_re_trace_fiber_of_isCompact {m β : Type*} [Fintype m]
    [TopologicalSpace β] [T2Space β]
    (W : Matrix m m ℂ) (μ : Matrix m m ℂ → β) (hμ : Continuous μ)
    {C : Set (Matrix m m ℂ)} (hC : IsCompact C) {y : β}
    (hne : (C ∩ μ ⁻¹' {y}).Nonempty) :
    IsLeast { e : ℝ | ∃ Γ ∈ C, μ Γ = y ∧ e = RCLike.re (W * Γ).trace }
      (sInf { e : ℝ | ∃ Γ ∈ C, μ Γ = y ∧ e = RCLike.re (W * Γ).trace }) := by
  let K : Set (Matrix m m ℂ) := C ∩ μ ⁻¹' {y}
  let Φ : Matrix m m ℂ → ℝ := fun Γ ↦ RCLike.re (W * Γ).trace
  have hK_cpt : IsCompact K := hC.inter_right (isClosed_singleton.preimage hμ)
  have hΦ_cont : Continuous Φ :=
    RCLike.continuous_re.comp
      (Continuous.matrix_trace (Continuous.matrix_mul continuous_const continuous_id))
  obtain ⟨Γ₀, hΓ₀K, hmin⟩ := hK_cpt.exists_isMinOn hne hΦ_cont.continuousOn
  have hset : { e : ℝ | ∃ Γ ∈ C, μ Γ = y ∧ e = RCLike.re (W * Γ).trace } = Φ '' K := by
    ext e
    simp only [Set.mem_ofPred_eq, Set.mem_image, K, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff, Φ]
    exact ⟨fun ⟨Γ, hΓC, hΓy, he⟩ ↦ ⟨Γ, ⟨hΓC, hΓy⟩, he.symm⟩,
      fun ⟨Γ, ⟨hΓC, hΓy⟩, he⟩ ↦ ⟨Γ, hΓC, hΓy, he.symm⟩⟩
  rw [hset]
  have hleast : IsLeast (Φ '' K) (Φ Γ₀) := ⟨⟨Γ₀, hΓ₀K, rfl⟩, fun _ ⟨Γ, hΓ, he⟩ ↦ he ▸ hmin hΓ⟩
  rw [hleast.csInf_eq]
  exact hleast

/-- `pureFunctionalCS` attains its minimum on `pureSpinStates` for every
`γ ∈ fixedSpecOrbitalRDMs`. -/
theorem pureFunctionalCS_isLeast {N twoS : ℕ} {twoM : ℤ} {d : ℕ}
    {hlo : -(twoS : ℤ) ≤ twoM} {hhi : twoM ≤ (twoS : ℤ)}
    {hpar : Even ((twoS : ℤ) - twoM)}
    (W : Matrix (SpinConfigState N twoS d) (SpinConfigState N twoS d) ℂ)
    (w : Fin (Fintype.card (SpinConfigState N twoS d)) → ℝ)
    {γ : Matrix (Fin d) (Fin d) ℂ}
    (hγ : γ ∈ fixedSpecOrbitalRDMs N twoS twoM d hlo hhi hpar w) :
    IsLeast { e : ℝ | ∃ Γ ∈ pureSpinStates N twoS d w,
        sectorOrbitalRDMLin N twoS twoM d hlo hhi hpar Γ = γ ∧ e = RCLike.re (W * Γ).trace }
      (pureFunctionalCS N twoS twoM d hlo hhi hpar W w γ) := by
  rw [pureFunctionalCS_def]
  obtain ⟨Γ, hΓ, hμ⟩ := mem_fixedSpecOrbitalRDMs_iff.mp hγ
  exact isLeast_re_trace_fiber_of_isCompact W
    (sectorOrbitalRDMLin N twoS twoM d hlo hhi hpar)
    (continuous_sectorOrbitalRDMLin N twoS twoM d hlo hhi hpar)
    (isCompact_pureSpinStates N twoS d w) ⟨Γ, hΓ, hμ⟩

/-- `ensembleFunctionalCS` attains its minimum on `ensembleSpinStates` for every
`γ ∈ relaxedOrbitalRDMs`. -/
theorem ensembleFunctionalCS_isLeast {N twoS : ℕ} {twoM : ℤ} {d : ℕ}
    {hlo : -(twoS : ℤ) ≤ twoM} {hhi : twoM ≤ (twoS : ℤ)}
    {hpar : Even ((twoS : ℤ) - twoM)}
    (W : Matrix (SpinConfigState N twoS d) (SpinConfigState N twoS d) ℂ)
    (w : Fin (Fintype.card (SpinConfigState N twoS d)) → ℝ)
    {γ : Matrix (Fin d) (Fin d) ℂ}
    (hγ : γ ∈ relaxedOrbitalRDMs N twoS twoM d hlo hhi hpar w) :
    IsLeast { e : ℝ | ∃ Γ ∈ ensembleSpinStates N twoS d w,
        sectorOrbitalRDMLin N twoS twoM d hlo hhi hpar Γ = γ ∧ e = RCLike.re (W * Γ).trace }
      (ensembleFunctionalCS N twoS twoM d hlo hhi hpar W w γ) := by
  rw [ensembleFunctionalCS_def]
  obtain ⟨Γ, hΓ, hμ⟩ := mem_relaxedOrbitalRDMs_iff.mp hγ
  exact isLeast_re_trace_fiber_of_isCompact W
    (sectorOrbitalRDMLin N twoS twoM d hlo hhi hpar)
    (continuous_sectorOrbitalRDMLin N twoS twoM d hlo hhi hpar)
    (isCompact_ensembleSpinStates N twoS d w) ⟨Γ, hΓ, hμ⟩

/-- `ensembleFunctionalCS` is convex on `relaxedOrbitalRDMs`. -/
theorem convexOn_ensembleFunctionalCS (N twoS : ℕ) (twoM : ℤ) (d : ℕ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ))
    (hpar : Even ((twoS : ℤ) - twoM))
    (W : Matrix (SpinConfigState N twoS d) (SpinConfigState N twoS d) ℂ)
    (w : Fin (Fintype.card (SpinConfigState N twoS d)) → ℝ) :
    ConvexOn ℝ (relaxedOrbitalRDMs N twoS twoM d hlo hhi hpar w)
      (ensembleFunctionalCS N twoS twoM d hlo hhi hpar W w) := by
  refine ⟨convex_relaxedOrbitalRDMs N twoS twoM d hlo hhi hpar w,
    fun γ₁ hγ₁ γ₂ hγ₂ a b ha hb hab ↦ ?_⟩
  obtain ⟨⟨Γ₁, hΓ₁, hμ₁, htr₁⟩, _⟩ := ensembleFunctionalCS_isLeast W w hγ₁
  obtain ⟨⟨Γ₂, hΓ₂, hμ₂, htr₂⟩, _⟩ := ensembleFunctionalCS_isLeast W w hγ₂
  have hcomb_mem : a • Γ₁ + b • Γ₂ ∈ ensembleSpinStates N twoS d w :=
    (convex_ensembleSpinStates N twoS d w) hΓ₁ hΓ₂ ha hb hab
  have hcomb_μ :
      sectorOrbitalRDMLin N twoS twoM d hlo hhi hpar (a • Γ₁ + b • Γ₂) = a • γ₁ + b • γ₂ := by
    rw [map_add, map_smul, map_smul, hμ₁, hμ₂]
  have hcomb_γ : a • γ₁ + b • γ₂ ∈ relaxedOrbitalRDMs N twoS twoM d hlo hhi hpar w :=
    mem_relaxedOrbitalRDMs_iff.mpr ⟨a • Γ₁ + b • Γ₂, hcomb_mem, hcomb_μ⟩
  have hle := (ensembleFunctionalCS_isLeast W w hcomb_γ).2
    ⟨a • Γ₁ + b • Γ₂, hcomb_mem, hcomb_μ, rfl⟩
  have htr : RCLike.re (W * (a • Γ₁ + b • Γ₂)).trace =
      a * ensembleFunctionalCS N twoS twoM d hlo hhi hpar W w γ₁ +
        b * ensembleFunctionalCS N twoS twoM d hlo hhi hpar W w γ₂ := by
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_smul, Complex.real_smul, Complex.real_smul, map_add, htr₁, htr₂]
    simp only [RCLike.re_to_complex, Complex.re_ofReal_mul]
  exact hle.trans_eq htr

/-- **Convex envelope theorem (`Eq. (57)`)**: `ensembleFunctionalCS` is the lower convex envelope
of `pureFunctionalCS` over `fixedSpecOrbitalRDMs`. -/
theorem isConvexEnvelopeOf_ensembleFunctionalCS (N twoS : ℕ) (twoM : ℤ) (d : ℕ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ))
    (hpar : Even ((twoS : ℤ) - twoM))
    (W : Matrix (SpinConfigState N twoS d) (SpinConfigState N twoS d) ℂ)
    (w : Fin (Fintype.card (SpinConfigState N twoS d)) → ℝ) :
    Convex.IsConvexEnvelopeOf (fixedSpecOrbitalRDMs N twoS twoM d hlo hhi hpar w)
      (pureFunctionalCS N twoS twoM d hlo hhi hpar W w)
      (ensembleFunctionalCS N twoS twoM d hlo hhi hpar W w) := by
  let μ := sectorOrbitalRDMLin N twoS twoM d hlo hhi hpar
  rw [Convex.isConvexEnvelopeOf_iff, convexHull_fixedSpecOrbitalRDMs_eq]
  refine ⟨⟨convexOn_ensembleFunctionalCS N twoS twoM d hlo hhi hpar W w, fun γ hγ ↦ ?_⟩,
    fun h hh_conv hh_le γ hγ ↦ ?_⟩
  · obtain ⟨⟨Γ, hΓ, hμ, htr⟩, _⟩ := pureFunctionalCS_isLeast W w hγ
    have hΓ_ens : Γ ∈ ensembleSpinStates N twoS d w := by
      rw [ensembleSpinStates_def]
      rw [pureSpinStates_def] at hΓ
      exact Matrix.isoSpectralHermitianSet_subset_majorizedHermitianSet w hΓ
    have hγ_rel : γ ∈ relaxedOrbitalRDMs N twoS twoM d hlo hhi hpar w :=
      mem_relaxedOrbitalRDMs_iff.mpr ⟨Γ, hΓ_ens, hμ⟩
    exact (ensembleFunctionalCS_isLeast W w hγ_rel).2 ⟨Γ, hΓ_ens, hμ, htr⟩
  · obtain ⟨⟨Γ, hΓ, hμ, htr⟩, _⟩ := ensembleFunctionalCS_isLeast W w hγ
    have hΓ_hull : Γ ∈ convexHull ℝ (pureSpinStates N twoS d w) := by
      rw [convexHull_pureSpinStates_eq]; exact hΓ
    obtain ⟨ι, _, c, z, hc0, hc1, hz, rfl⟩ := mem_convexHull_iff_exists_fintype.mp hΓ_hull
    have hγ_sum : ∑ i : ι, c i • μ (z i) = γ := by
      rw [← hμ]
      change ∑ i : ι, c i • μ (z i) = μ (∑ i : ι, c i • z i)
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul]
    have hmem_rel : ∀ i ∈ (Finset.univ : Finset ι),
        μ (z i) ∈ relaxedOrbitalRDMs N twoS twoM d hlo hhi hpar w := fun i _ ↦
      mem_relaxedOrbitalRDMs_iff.mpr ⟨z i, by
        rw [ensembleSpinStates_def]
        have hzi := hz i
        rw [pureSpinStates_def] at hzi
        exact Matrix.isoSpectralHermitianSet_subset_majorizedHermitianSet w hzi, rfl⟩
    have hjensen := hh_conv.map_sum_le (fun i _ ↦ hc0 i) hc1 hmem_rel
    rw [hγ_sum] at hjensen
    refine hjensen.trans ?_
    have hle_pure : ∑ i : ι, c i * h (μ (z i)) ≤
        ∑ i : ι, c i * pureFunctionalCS N twoS twoM d hlo hhi hpar W w (μ (z i)) :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
        (hh_le (μ (z i)) (mem_fixedSpecOrbitalRDMs_iff.mpr ⟨z i, hz i, rfl⟩)) (hc0 i)
    have hpure_le : ∑ i : ι, c i * pureFunctionalCS N twoS twoM d hlo hhi hpar W w (μ (z i)) ≤
        ∑ i : ι, c i * RCLike.re (W * z i).trace :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
        ((pureFunctionalCS_isLeast W w (mem_fixedSpecOrbitalRDMs_iff.mpr ⟨z i, hz i, rfl⟩)).2
          ⟨z i, hz i, rfl, rfl⟩)
        (hc0 i)
    have hsum_tr : ∑ i : ι, c i * RCLike.re (W * z i).trace =
        RCLike.re (W * ∑ i : ι, c i • z i).trace := by
      rw [Matrix.mul_sum, Matrix.trace_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul]
      simp only [RCLike.re_to_complex, Complex.re_ofReal_mul]
    exact hle_pure.trans (hpure_le.trans_eq (hsum_tr.trans htr.symm))

/-- Pointwise equality between `ensembleFunctionalCS` and `Convex.convexEnvelopeOf` on
`relaxedOrbitalRDMs` (`Eq. (57)`). -/
theorem ensembleFunctionalCS_eq_convexEnvelopeOf (N twoS : ℕ) (twoM : ℤ) (d : ℕ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ))
    (hpar : Even ((twoS : ℤ) - twoM))
    (W : Matrix (SpinConfigState N twoS d) (SpinConfigState N twoS d) ℂ)
    (w : Fin (Fintype.card (SpinConfigState N twoS d)) → ℝ) :
    Set.EqOn (ensembleFunctionalCS N twoS twoM d hlo hhi hpar W w)
      (Convex.convexEnvelopeOf (fixedSpecOrbitalRDMs N twoS twoM d hlo hhi hpar w)
        (pureFunctionalCS N twoS twoM d hlo hhi hpar W w))
      (relaxedOrbitalRDMs N twoS twoM d hlo hhi hpar w) := by
  have heq :=
    (isConvexEnvelopeOf_ensembleFunctionalCS N twoS twoM d hlo hhi hpar W w).eqOn_convexEnvelopeOf
  rwa [convexHull_fixedSpecOrbitalRDMs_eq] at heq

private def matFunHomeo (d : ℕ) : Matrix (Fin d) (Fin d) ℂ ≃ₜ (Fin d → Fin d → ℂ) where
  toFun := fun M i j ↦ M i j
  invFun := Matrix.of
  left_inv := fun _ ↦ rfl
  right_inv := fun _ ↦ rfl
  continuous_toFun := continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_apply_apply i j
  continuous_invFun := continuous_matrix fun i j ↦
    (continuous_apply j).comp (continuous_apply i)

private def matFunLinearEquiv (d : ℕ) : Matrix (Fin d) (Fin d) ℂ ≃ₗ[ℝ] (Fin d → Fin d → ℂ) where
  toFun := fun M i j ↦ M i j
  invFun := Matrix.of
  left_inv := fun _ ↦ rfl
  right_inv := fun _ ↦ rfl
  map_add' := fun _ _ ↦ rfl
  map_smul' := fun _ _ ↦ rfl

private lemma exists_hermitian_re_trace_eq_strongDual {d : ℕ}
    (l : StrongDual ℝ (Fin d → Fin d → ℂ)) :
    ∃ A : Matrix (Fin d) (Fin d) ℂ, A.IsHermitian ∧
      ∀ γ : Matrix (Fin d) (Fin d) ℂ, γ.IsHermitian →
        l (matFunHomeo d γ) = RCLike.re (A * γ).trace := by
  let E1 (i j : Fin d) : Fin d → Fin d → ℂ := Pi.single i (Pi.single j (1 : ℂ))
  let EI (i j : Fin d) : Fin d → Fin d → ℂ := Pi.single i (Pi.single j Complex.I)
  let B : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun j i ↦ ⟨l (E1 i j), -l (EI i j)⟩
  let A : Matrix (Fin d) (Fin d) ℂ := ((1 / 2 : ℝ) : ℂ) • (B + Bᴴ)
  have hB_eq : ∀ M : Matrix (Fin d) (Fin d) ℂ,
      l (matFunHomeo d M) = RCLike.re (B * M).trace := fun M ↦ by
    have hM_exp : matFunHomeo d M =
        ∑ i : Fin d, ∑ j : Fin d, ((M i j).re • E1 i j + (M i j).im • EI i j) := by
      ext a b
      change M a b = _
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Complex.real_smul]
      rw [Finset.sum_eq_single a
          (fun i _ hia ↦ Finset.sum_eq_zero fun j _ ↦ by simp [E1, EI, hia.symm])
          (fun h ↦ absurd (Finset.mem_univ a) h),
        Finset.sum_eq_single b
          (fun j _ hjb ↦ by simp [E1, EI, hjb.symm])
          (fun h ↦ absurd (Finset.mem_univ b) h)]
      simp only [E1, EI, Pi.single_eq_same, mul_one]
      exact (Complex.re_add_im (M a b)).symm
    have hl : l (matFunHomeo d M) =
        ∑ i : Fin d, ∑ j : Fin d, ((M i j).re * l (E1 i j) + (M i j).im * l (EI i j)) := by
      conv_lhs => rw [hM_exp]
      simp only [map_sum, map_add, map_smul, smul_eq_mul]
    have htr : RCLike.re (B * M).trace =
        ∑ i : Fin d, ∑ j : Fin d, ((M i j).re * l (E1 i j) + (M i j).im * l (EI i j)) := by
      change (∑ j : Fin d, (B * M) j j).re = _
      simp only [Matrix.mul_apply, Complex.re_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Complex.mul_re, B, Matrix.of_apply]
      ring
    exact hl.trans htr.symm
  have hA_herm : A.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal,
      Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]
  refine ⟨A, hA_herm, fun γ hγ ↦ ?_⟩
  have hskew : ((Bᴴ * γ).trace).re = ((B * γ).trace).re := by
    calc ((Bᴴ * γ).trace).re
        = (star (Bᴴ * γ).trace).re := (Complex.conj_re _).symm
      _ = (((Bᴴ * γ)ᴴ).trace).re := by rw [← Matrix.trace_conjTranspose]
      _ = ((γᴴ * B).trace).re := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      _ = ((γ * B).trace).re := by rw [hγ.eq]
      _ = ((B * γ).trace).re := by rw [Matrix.trace_mul_comm]
  have hhalf : RCLike.re (A * γ).trace = RCLike.re (B * γ).trace := by
    change ((A * γ).trace).re = ((B * γ).trace).re
    rw [show A * γ = ((1 / 2 : ℝ) : ℂ) • (B * γ + Bᴴ * γ) by
      simp only [A, Matrix.smul_mul, Matrix.add_mul]]
    rw [Matrix.trace_smul, Matrix.trace_add, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.add_re]
    linarith [hskew]
  rw [hhalf, hB_eq]

/-- **Legendre–Fenchel / constrained-search duality (`Eqs. (55)–(56)`)**: on the entire domain
`relaxedOrbitalRDMs` (including boundary points), `universalFunctionalLF` equals
`ensembleFunctionalCS`. -/
theorem universalFunctionalLF_eq_ensembleFunctionalCS {N twoS : ℕ} {twoM : ℤ} {d : ℕ}
    {hlo : -(twoS : ℤ) ≤ twoM} {hhi : twoM ≤ (twoS : ℤ)}
    {hpar : Even ((twoS : ℤ) - twoM)}
    (W : Matrix (SpinConfigState N twoS d) (SpinConfigState N twoS d) ℂ)
    (w : Fin (Fintype.card (SpinConfigState N twoS d)) → ℝ)
    {γ : Matrix (Fin d) (Fin d) ℂ}
    (hγ : γ ∈ relaxedOrbitalRDMs N twoS twoM d hlo hhi hpar w) :
    universalFunctionalLF N twoS twoM d hlo hhi hpar W w γ =
      ensembleFunctionalCS N twoS twoM d hlo hhi hpar W w γ := by
  let μ := sectorOrbitalRDMLin N twoS twoM d hlo hhi hpar
  let F0 := ensembleFunctionalCS N twoS twoM d hlo hhi hpar W w γ
  let SLF : Set ℝ := { e : ℝ | ∃ h_l : Matrix (Fin d) (Fin d) ℂ, h_l.IsHermitian ∧
    e = gokSectorEnergy N twoS twoM d hlo hhi hpar W h_l w - RCLike.re (h_l * γ).trace }
  have hSLF_ne : SLF.Nonempty := ⟨gokSectorEnergy N twoS twoM d hlo hhi hpar W 0 w -
    RCLike.re ((0 : Matrix (Fin d) (Fin d) ℂ) * γ).trace, 0, Matrix.isHermitian_zero, rfl⟩
  obtain ⟨⟨Γ₀, hΓ₀, hμ₀, htr₀⟩, hleast_Γ₀⟩ := ensembleFunctionalCS_isLeast W w hγ
  have hweak : ∀ e ∈ SLF, e ≤ F0 := by
    rintro _ ⟨h_l, _, rfl⟩
    have hle := gokSectorEnergy_le_re_trace hlo hhi hpar W h_l hΓ₀
    rw [Matrix.add_mul, Matrix.trace_add, map_add,
      ← re_trace_mul_sectorOrbitalRDMLin hlo hhi hpar h_l Γ₀, hμ₀] at hle
    dsimp only [F0]
    rw [htr₀]
    linarith
  have hSLF_bdd : BddAbove SLF := ⟨F0, hweak⟩
  rw [universalFunctionalLF_def]
  change sSup SLF = F0
  refine le_antisymm (csSup_le hSLF_ne hweak) ?_
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hε_sub : F0 - ε ≤ sSup SLF := by
    let E := (Fin d → Fin d → ℂ) × ℝ
    let φ : Matrix (SpinConfigState N twoS d) (SpinConfigState N twoS d) ℂ →ₗ[ℝ] E :=
      { toFun := fun Γ ↦ (matFunLinearEquiv d (μ Γ), RCLike.re (W * Γ).trace)
        map_add' := fun Γ₁ Γ₂ ↦ Prod.ext
          (by simp only [map_add]; rfl)
          (by simp only [Matrix.mul_add, Matrix.trace_add, map_add]; rfl)
        map_smul' := fun c Γ ↦ Prod.ext
          (by simp only [map_smul]; rfl)
          (by simp only [Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul,
            RCLike.re_to_complex, Complex.re_ofReal_mul, RingHom.id_apply]; rfl) }
    let S₀ : Set E := φ '' ensembleSpinStates N twoS d w
    have hφ_cont : Continuous φ := by
      refine Continuous.prodMk ((matFunHomeo d).continuous.comp (continuous_sectorOrbitalRDMLin
        N twoS twoM d hlo hhi hpar)) ?_
      exact RCLike.continuous_re.comp
        (Continuous.matrix_trace (Continuous.matrix_mul continuous_const continuous_id))
    have hS₀_conv : Convex ℝ S₀ := (convex_ensembleSpinStates N twoS d w).linear_image φ
    have hS₀_closed : IsClosed S₀ :=
      ((isCompact_ensembleSpinStates N twoS d w).image hφ_cont).isClosed
    have hnot : (matFunHomeo d γ, F0 - ε) ∉ S₀ := by
      rintro ⟨Γ, hΓ, hpair⟩
      have hμ_eq : μ Γ = γ := (matFunHomeo d).injective (congrArg Prod.fst hpair)
      have htr_eq : RCLike.re (W * Γ).trace = F0 - ε := congrArg Prod.snd hpair
      have hle := hleast_Γ₀ ⟨Γ, hΓ, hμ_eq, rfl⟩
      linarith
    obtain ⟨l, u, hlS₀, hlu⟩ := geometric_hahn_banach_closed_point hS₀_conv hS₀_closed hnot
    let l₁ : StrongDual ℝ (Fin d → Fin d → ℂ) :=
      l.comp (ContinuousLinearMap.inl ℝ (Fin d → Fin d → ℂ) ℝ)
    let c : ℝ := l (0, 1)
    have hl_decomp : ∀ (X : Fin d → Fin d → ℂ) (t : ℝ), l (X, t) = l₁ X + c * t := fun X t ↦ by
      have hpair : (X, t) = (X, (0 : ℝ)) + t • ((0 : Fin d → Fin d → ℂ), (1 : ℝ)) := by
        ext <;> simp
      conv_lhs => rw [hpair]
      simp only [map_add, map_smul, smul_eq_mul, l₁, ContinuousLinearMap.comp_apply, c]
      change l (X, 0) + t * l (0, 1) = l (X, 0) + l (0, 1) * t
      ring
    have hmem0 : (matFunHomeo d γ, F0) ∈ S₀ :=
      ⟨Γ₀, hΓ₀, Prod.ext (congrArg (matFunLinearEquiv d) hμ₀) htr₀.symm⟩
    have hc_neg : c < 0 := by
      have hlt := (hlS₀ _ hmem0).trans hlu
      rw [hl_decomp, hl_decomp] at hlt
      have hprod : 0 < (-c) * ε := by linarith
      nlinarith [mul_neg_iff.mp (show c * ε < 0 by linarith)]
    let α : ℝ := -c
    have hα_pos : 0 < α := neg_pos.mpr hc_neg
    obtain ⟨h_l, hh_l, hh_eq⟩ := exists_hermitian_re_trace_eq_strongDual ((-α⁻¹) • l₁)
    have hγ_herm : γ.IsHermitian := isHermitian_of_mem_relaxedOrbitalRDMs hγ
    have hinf_bound : F0 - ε + RCLike.re (h_l * γ).trace ≤
        gokSectorEnergy N twoS twoM d hlo hhi hpar W h_l w := by
      rw [gokSectorEnergy_def]
      refine le_csInf ((ensembleSpinStates_nonempty N twoS d w).image _) ?_
      rintro _ ⟨Γ, hΓ, rfl⟩
      have hμ_herm : (μ Γ).IsHermitian :=
        sectorOrbitalRDMLin_isHermitian (mem_ensembleSpinStates_iff.mp hΓ).1
      have hsep := (hlS₀ (φ Γ) ⟨Γ, hΓ, rfl⟩).trans hlu
      change l (matFunHomeo d (μ Γ), RCLike.re (W * Γ).trace) < l (matFunHomeo d γ, F0 - ε)
        at hsep
      rw [hl_decomp, hl_decomp] at hsep
      have hre1 : RCLike.re (h_l * μ Γ).trace = (-α⁻¹) * l₁ (matFunHomeo d (μ Γ)) := by
        rw [← hh_eq (μ Γ) hμ_herm]; rfl
      have hre2 : RCLike.re (h_l * γ).trace = (-α⁻¹) * l₁ (matFunHomeo d γ) := by
        rw [← hh_eq γ hγ_herm]; rfl
      dsimp only
      rw [Matrix.add_mul, Matrix.trace_add, map_add,
        ← re_trace_mul_sectorOrbitalRDMLin hlo hhi hpar h_l Γ, hre1, hre2]
      have hmul := mul_lt_mul_of_pos_left (show l₁ (matFunHomeo d (μ Γ)) - α *
          RCLike.re (W * Γ).trace < l₁ (matFunHomeo d γ) - α * (F0 - ε) by
          dsimp only [α]; linarith) (inv_pos.mpr hα_pos)
      have hcancel : α⁻¹ * (α * RCLike.re (W * Γ).trace) = RCLike.re (W * Γ).trace := by
        field_simp [hα_pos.ne']
      have hcancel2 : α⁻¹ * (α * (F0 - ε)) = F0 - ε := by field_simp [hα_pos.ne']
      linarith
    exact (le_sub_iff_add_le.mpr hinf_bound).trans (le_csSup hSLF_bdd ⟨h_l, hh_l, rfl⟩)
  linarith

/-- Outside `relaxedOrbitalRDMs`, the Legendre–Fenchel supremum set defining
`universalFunctionalLF` is unbounded above. -/
theorem not_bddAbove_universalFunctionalLF_of_notMem {N twoS : ℕ} {twoM : ℤ} {d : ℕ}
    {hlo : -(twoS : ℤ) ≤ twoM} {hhi : twoM ≤ (twoS : ℤ)}
    {hpar : Even ((twoS : ℤ) - twoM)}
    (W : Matrix (SpinConfigState N twoS d) (SpinConfigState N twoS d) ℂ)
    (w : Fin (Fintype.card (SpinConfigState N twoS d)) → ℝ)
    {γ : Matrix (Fin d) (Fin d) ℂ} (hγ : γ.IsHermitian)
    (hnot : γ ∉ relaxedOrbitalRDMs N twoS twoM d hlo hhi hpar w) :
    ¬ BddAbove { e : ℝ | ∃ h_l : Matrix (Fin d) (Fin d) ℂ, h_l.IsHermitian ∧
      e = gokSectorEnergy N twoS twoM d hlo hhi hpar W h_l w - RCLike.re (h_l * γ).trace } := by
  let C : Set (Fin d → Fin d → ℂ) :=
    matFunHomeo d '' relaxedOrbitalRDMs N twoS twoM d hlo hhi hpar w
  have hC_conv : Convex ℝ C := by
    change Convex ℝ ((matFunLinearEquiv d).toLinearMap ''
      relaxedOrbitalRDMs N twoS twoM d hlo hhi hpar w)
    exact (convex_relaxedOrbitalRDMs N twoS twoM d hlo hhi hpar w).linear_image _
  have hC_closed : IsClosed C :=
    ((isCompact_relaxedOrbitalRDMs N twoS twoM d hlo hhi hpar w).image
      (matFunHomeo d).continuous).isClosed
  have hγ_not_C : matFunHomeo d γ ∉ C := by
    rintro ⟨γ', hγ', heq⟩
    exact hnot ((matFunHomeo d).injective heq ▸ hγ')
  obtain ⟨l, u, hlC, hlu⟩ := geometric_hahn_banach_closed_point hC_conv hC_closed hγ_not_C
  obtain ⟨A, hA, hA_eq⟩ := exists_hermitian_re_trace_eq_strongDual (-l)
  let δ : ℝ := l (matFunHomeo d γ) - u
  have hδ_pos : 0 < δ := sub_pos.mpr hlu
  let MW : ℝ := gokSectorEnergy N twoS twoM d hlo hhi hpar W 0 w
  have hMW : ∀ Γ ∈ ensembleSpinStates N twoS d w, MW ≤ RCLike.re (W * Γ).trace := fun Γ hΓ ↦ by
    have hle := gokSectorEnergy_le_re_trace hlo hhi hpar W 0 hΓ
    rwa [sectorOrbitalHam_zero, add_zero] at hle
  rintro ⟨B, hB⟩
  let t : ℝ := max 0 ((B + 1 - MW) / δ)
  have ht0 : 0 ≤ t := le_max_left _ _
  have ht_herm : (t • A).IsHermitian := hA.smul (IsSelfAdjoint.all t)
  have hlow : MW + t * δ ≤
      gokSectorEnergy N twoS twoM d hlo hhi hpar W (t • A) w -
        RCLike.re ((t • A) * γ).trace := by
    refine le_sub_iff_add_le.mpr ?_
    rw [gokSectorEnergy_def]
    refine le_csInf ((ensembleSpinStates_nonempty N twoS d w).image _) ?_
    rintro _ ⟨Γ, hΓ, rfl⟩
    let μΓ := sectorOrbitalRDMLin N twoS twoM d hlo hhi hpar Γ
    have hμ_herm : μΓ.IsHermitian :=
      sectorOrbitalRDMLin_isHermitian (mem_ensembleSpinStates_iff.mp hΓ).1
    have hμ_C : matFunHomeo d μΓ ∈ C :=
      ⟨μΓ, mem_relaxedOrbitalRDMs_iff.mpr ⟨Γ, hΓ, rfl⟩, rfl⟩
    have hgap : δ ≤ RCLike.re (A * μΓ).trace - RCLike.re (A * γ).trace := by
      rw [← hA_eq μΓ hμ_herm, ← hA_eq γ hγ]
      have hlt := hlC _ hμ_C
      change -l (matFunHomeo d μΓ) - -l (matFunHomeo d γ) ≥ δ
      linarith
    have hsplit :
        RCLike.re (((W + sectorOrbitalHam N twoS twoM d hlo hhi hpar (t • A)) * Γ).trace) =
          RCLike.re (W * Γ).trace + t * RCLike.re (A * μΓ).trace := by
      rw [Matrix.add_mul, Matrix.trace_add, map_add,
        ← re_trace_mul_sectorOrbitalRDMLin hlo hhi hpar (t • A) Γ,
        Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul]
      simp only [RCLike.re_to_complex, Complex.re_ofReal_mul]
      rfl
    have hγ_smul : RCLike.re ((t • A) * γ).trace = t * RCLike.re (A * γ).trace := by
      rw [Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul]
      simp only [RCLike.re_to_complex, Complex.re_ofReal_mul]
    dsimp only
    rw [hsplit, hγ_smul]
    nlinarith [hMW Γ hΓ, mul_le_mul_of_nonneg_left hgap ht0]
  have hle_B : gokSectorEnergy N twoS twoM d hlo hhi hpar W (t • A) w -
      RCLike.re ((t • A) * γ).trace ≤ B := hB ⟨t • A, ht_herm, rfl⟩
  have hbig : B + 1 ≤ MW + t * δ := by
    have hdiv : (B + 1 - MW) / δ ≤ t := le_max_right _ _
    have hmul := mul_le_mul_of_nonneg_right hdiv hδ_pos.le
    rw [div_mul_cancel₀ _ hδ_pos.ne'] at hmul
    linarith
  linarith

end SpinAdaptedRDMFT

section LatticeEDFT

/-- Lattice site occupation number vector `ρ_i = Re(γ_{ii})` (`§5.2`). -/
noncomputable def siteOccs (d : ℕ) (γ : Matrix (Fin d) (Fin d) ℂ) : Fin d → ℝ :=
  fun i ↦ RCLike.re (γ i i)

/-- Definitional expansion of `siteOccs`. -/
theorem siteOccs_def (d : ℕ) (γ : Matrix (Fin d) (Fin d) ℂ) :
    siteOccs d γ = fun i ↦ RCLike.re (γ i i) := by
  rfl

/-- Coordinate evaluation of `siteOccs`. -/
@[simp, grind =]
theorem siteOccs_apply (d : ℕ) (γ : Matrix (Fin d) (Fin d) ℂ) (i : Fin d) :
    siteOccs d γ i = RCLike.re (γ i i) := by
  rfl

private noncomputable def siteOccsLin (d : ℕ) : Matrix (Fin d) (Fin d) ℂ →ₗ[ℝ] (Fin d → ℝ) where
  toFun := siteOccs d
  map_add' γ₁ γ₂ := by ext i; simp only [siteOccs_apply, Matrix.add_apply, Pi.add_apply, map_add]
  map_smul' c γ := by
    ext i
    simp only [siteOccs_apply, Matrix.smul_apply, Complex.real_smul, RCLike.re_to_complex,
      Complex.re_ofReal_mul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]

private lemma continuous_siteOccs (d : ℕ) : Continuous (siteOccs d) :=
  continuous_pi fun i ↦ RCLike.continuous_re.comp (continuous_apply_apply i i)

/-- Dual pairing between a local external potential `v : Fin d → ℝ` and an orbital 1RDM `γ`:
`Re Tr[diag(v) γ] = ∑ i, v i * siteOccs d γ i`. -/
theorem re_trace_diagonal_mul_eq_dot_siteOccs {d : ℕ} (v : Fin d → ℝ)
    (γ : Matrix (Fin d) (Fin d) ℂ) :
    RCLike.re ((Matrix.diagonal (fun i ↦ (v i : ℂ)) * γ).trace) =
      ∑ i : Fin d, v i * siteOccs d γ i := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, map_sum,
    RCLike.re_to_complex, Complex.re_ofReal_mul, siteOccs_apply]

/-- Set of admissible lattice site occupation vectors `ρ : Fin d → ℝ` compatible with an
`N`-fermion state in `ensembleSpinStates N twoS d (zeroPadWeights hr w)` (`§5.2`). -/
noncomputable def admissibleSiteOccs (N twoS : ℕ) (twoM : ℤ) (d : ℕ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ))
    (hpar : Even ((twoS : ℤ) - twoM)) (r : ℕ)
    (hr : r ≤ Fintype.card (SpinConfigState N twoS d)) (w : Fin r → ℝ) :
    Set (Fin d → ℝ) :=
  { ρ | ∃ Γ ∈ ensembleSpinStates N twoS d (zeroPadWeights hr w),
    siteOccs d (sectorOrbitalRDMLin N twoS twoM d hlo hhi hpar Γ) = ρ }

/-- Definitional expansion of `admissibleSiteOccs`. -/
theorem admissibleSiteOccs_def (N twoS : ℕ) (twoM : ℤ) (d : ℕ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ))
    (hpar : Even ((twoS : ℤ) - twoM)) (r : ℕ)
    (hr : r ≤ Fintype.card (SpinConfigState N twoS d)) (w : Fin r → ℝ) :
    admissibleSiteOccs N twoS twoM d hlo hhi hpar r hr w =
      { ρ | ∃ Γ ∈ ensembleSpinStates N twoS d (zeroPadWeights hr w),
        siteOccs d (sectorOrbitalRDMLin N twoS twoM d hlo hhi hpar Γ) = ρ } := by
  rfl

/-- Membership characterization for `admissibleSiteOccs`. -/
@[simp, grind =]
theorem mem_admissibleSiteOccs_iff {N twoS : ℕ} {twoM : ℤ} {d : ℕ}
    {hlo : -(twoS : ℤ) ≤ twoM} {hhi : twoM ≤ (twoS : ℤ)}
    {hpar : Even ((twoS : ℤ) - twoM)} {r : ℕ}
    {hr : r ≤ Fintype.card (SpinConfigState N twoS d)} {w : Fin r → ℝ}
    {ρ : Fin d → ℝ} :
    ρ ∈ admissibleSiteOccs N twoS twoM d hlo hhi hpar r hr w ↔
      ∃ Γ ∈ ensembleSpinStates N twoS d (zeroPadWeights hr w),
        siteOccs d (sectorOrbitalRDMLin N twoS twoM d hlo hhi hpar Γ) = ρ :=
  Iff.rfl

/-- `ρ ∈ admissibleSiteOccs` iff `ρ = siteOccs d γ` for some `γ ∈ relaxedOrbitalRDMs`. -/
theorem mem_admissibleSiteOccs_iff_exists_orbitalRDM {N twoS : ℕ} {twoM : ℤ} {d : ℕ}
    {hlo : -(twoS : ℤ) ≤ twoM} {hhi : twoM ≤ (twoS : ℤ)}
    {hpar : Even ((twoS : ℤ) - twoM)} {r : ℕ}
    {hr : r ≤ Fintype.card (SpinConfigState N twoS d)} {w : Fin r → ℝ}
    {ρ : Fin d → ℝ} :
    ρ ∈ admissibleSiteOccs N twoS twoM d hlo hhi hpar r hr w ↔
      ∃ γ ∈ relaxedOrbitalRDMs N twoS twoM d hlo hhi hpar (zeroPadWeights hr w),
        siteOccs d γ = ρ := by
  rw [mem_admissibleSiteOccs_iff]
  constructor
  · rintro ⟨Γ, hΓ, rfl⟩
    exact ⟨sectorOrbitalRDMLin N twoS twoM d hlo hhi hpar Γ,
      mem_relaxedOrbitalRDMs_iff.mpr ⟨Γ, hΓ, rfl⟩, rfl⟩
  · rintro ⟨γ, hγ, rfl⟩
    obtain ⟨Γ, hΓ, rfl⟩ := mem_relaxedOrbitalRDMs_iff.mp hγ
    exact ⟨Γ, hΓ, rfl⟩

/-- Ensemble universal lattice GOK-DFT functional `\overline{\mathcal{G}}^{(S,M)}(ρ)`
(`Eq. (58)`). -/
noncomputable def latticeFunctionalCS (N twoS : ℕ) (twoM : ℤ) (d : ℕ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ))
    (hpar : Even ((twoS : ℤ) - twoM))
    (T_W : Matrix (SpinConfigState N twoS d) (SpinConfigState N twoS d) ℂ)
    (w : Fin (Fintype.card (SpinConfigState N twoS d)) → ℝ)
    (ρ : Fin d → ℝ) : ℝ :=
  sInf { e : ℝ | ∃ Γ ∈ ensembleSpinStates N twoS d w,
    siteOccs d (sectorOrbitalRDMLin N twoS twoM d hlo hhi hpar Γ) = ρ ∧
      e = RCLike.re (T_W * Γ).trace }

/-- Definitional expansion of `latticeFunctionalCS`. -/
theorem latticeFunctionalCS_def (N twoS : ℕ) (twoM : ℤ) (d : ℕ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ))
    (hpar : Even ((twoS : ℤ) - twoM))
    (T_W : Matrix (SpinConfigState N twoS d) (SpinConfigState N twoS d) ℂ)
    (w : Fin (Fintype.card (SpinConfigState N twoS d)) → ℝ)
    (ρ : Fin d → ℝ) :
    latticeFunctionalCS N twoS twoM d hlo hhi hpar T_W w ρ =
      sInf { e : ℝ | ∃ Γ ∈ ensembleSpinStates N twoS d w,
        siteOccs d (sectorOrbitalRDMLin N twoS twoM d hlo hhi hpar Γ) = ρ ∧
          e = RCLike.re (T_W * Γ).trace } := by
  rfl

/-- Domain of `latticeFunctionalCS` for general weights `w`. -/
theorem latticeFunctionalDomain_iff {N twoS : ℕ} {twoM : ℤ} {d : ℕ}
    {hlo : -(twoS : ℤ) ≤ twoM} {hhi : twoM ≤ (twoS : ℤ)}
    {hpar : Even ((twoS : ℤ) - twoM)}
    {w : Fin (Fintype.card (SpinConfigState N twoS d)) → ℝ}
    {ρ : Fin d → ℝ} :
    (∃ Γ ∈ ensembleSpinStates N twoS d w,
        siteOccs d (sectorOrbitalRDMLin N twoS twoM d hlo hhi hpar Γ) = ρ) ↔
      ρ ∈ siteOccs d '' relaxedOrbitalRDMs N twoS twoM d hlo hhi hpar w := by
  constructor
  · rintro ⟨Γ, hΓ, rfl⟩
    exact ⟨sectorOrbitalRDMLin N twoS twoM d hlo hhi hpar Γ,
      mem_relaxedOrbitalRDMs_iff.mpr ⟨Γ, hΓ, rfl⟩, rfl⟩
  · rintro ⟨γ, hγ, rfl⟩
    obtain ⟨Γ, hΓ, rfl⟩ := mem_relaxedOrbitalRDMs_iff.mp hγ
    exact ⟨Γ, hΓ, rfl⟩

/-- Domain of `latticeFunctionalCS` for zero-padded weights coincides with
`admissibleSiteOccs`. -/
theorem latticeFunctionalDomain_iff_admissibleSiteOccs {N twoS : ℕ} {twoM : ℤ} {d r : ℕ}
    {hlo : -(twoS : ℤ) ≤ twoM} {hhi : twoM ≤ (twoS : ℤ)}
    {hpar : Even ((twoS : ℤ) - twoM)}
    (hr : r ≤ Fintype.card (SpinConfigState N twoS d)) (w : Fin r → ℝ) {ρ : Fin d → ℝ} :
    (∃ Γ ∈ ensembleSpinStates N twoS d (zeroPadWeights hr w),
        siteOccs d (sectorOrbitalRDMLin N twoS twoM d hlo hhi hpar Γ) = ρ) ↔
      ρ ∈ admissibleSiteOccs N twoS twoM d hlo hhi hpar r hr w :=
  Iff.rfl

/-- `latticeFunctionalCS` attains its minimum on `ensembleSpinStates` for every `ρ` in its
domain. -/
theorem latticeFunctionalCS_isLeast {N twoS : ℕ} {twoM : ℤ} {d : ℕ}
    {hlo : -(twoS : ℤ) ≤ twoM} {hhi : twoM ≤ (twoS : ℤ)}
    {hpar : Even ((twoS : ℤ) - twoM)}
    (T_W : Matrix (SpinConfigState N twoS d) (SpinConfigState N twoS d) ℂ)
    (w : Fin (Fintype.card (SpinConfigState N twoS d)) → ℝ)
    {ρ : Fin d → ℝ}
    (hρ : ρ ∈ siteOccs d '' relaxedOrbitalRDMs N twoS twoM d hlo hhi hpar w) :
    IsLeast { e : ℝ | ∃ Γ ∈ ensembleSpinStates N twoS d w,
        siteOccs d (sectorOrbitalRDMLin N twoS twoM d hlo hhi hpar Γ) = ρ ∧
          e = RCLike.re (T_W * Γ).trace }
      (latticeFunctionalCS N twoS twoM d hlo hhi hpar T_W w ρ) := by
  rw [latticeFunctionalCS_def]
  obtain ⟨Γ, hΓ, hμ⟩ := latticeFunctionalDomain_iff.mpr hρ
  exact isLeast_re_trace_fiber_of_isCompact T_W
    (fun Γ ↦ siteOccs d (sectorOrbitalRDMLin N twoS twoM d hlo hhi hpar Γ))
    ((continuous_siteOccs d).comp (continuous_sectorOrbitalRDMLin N twoS twoM d hlo hhi hpar))
    (isCompact_ensembleSpinStates N twoS d w) ⟨Γ, hΓ, hμ⟩

/-- `latticeFunctionalCS` is convex on its domain `siteOccs d '' relaxedOrbitalRDMs ... w`. -/
theorem convexOn_latticeFunctionalCS (N twoS : ℕ) (twoM : ℤ) (d : ℕ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ))
    (hpar : Even ((twoS : ℤ) - twoM))
    (T_W : Matrix (SpinConfigState N twoS d) (SpinConfigState N twoS d) ℂ)
    (w : Fin (Fintype.card (SpinConfigState N twoS d)) → ℝ) :
    ConvexOn ℝ (siteOccs d '' relaxedOrbitalRDMs N twoS twoM d hlo hhi hpar w)
      (latticeFunctionalCS N twoS twoM d hlo hhi hpar T_W w) := by
  have hconv : Convex ℝ (siteOccs d '' relaxedOrbitalRDMs N twoS twoM d hlo hhi hpar w) := by
    change Convex ℝ (siteOccsLin d '' relaxedOrbitalRDMs N twoS twoM d hlo hhi hpar w)
    exact (convex_relaxedOrbitalRDMs N twoS twoM d hlo hhi hpar w).linear_image _
  refine ⟨hconv, fun ρ₁ hρ₁ ρ₂ hρ₂ a b ha hb hab ↦ ?_⟩
  obtain ⟨⟨Γ₁, hΓ₁, hocc₁, htr₁⟩, _⟩ := latticeFunctionalCS_isLeast T_W w hρ₁
  obtain ⟨⟨Γ₂, hΓ₂, hocc₂, htr₂⟩, _⟩ := latticeFunctionalCS_isLeast T_W w hρ₂
  let μ := sectorOrbitalRDMLin N twoS twoM d hlo hhi hpar
  have hcomb_mem : a • Γ₁ + b • Γ₂ ∈ ensembleSpinStates N twoS d w :=
    (convex_ensembleSpinStates N twoS d w) hΓ₁ hΓ₂ ha hb hab
  have hcomb_occ : siteOccs d (μ (a • Γ₁ + b • Γ₂)) = a • ρ₁ + b • ρ₂ := by
    change siteOccsLin d (μ (a • Γ₁ + b • Γ₂)) = a • ρ₁ + b • ρ₂
    rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul]
    change a • siteOccs d (μ Γ₁) + b • siteOccs d (μ Γ₂) = a • ρ₁ + b • ρ₂
    rw [hocc₁, hocc₂]
  have hcomb_dom : a • ρ₁ + b • ρ₂ ∈
      siteOccs d '' relaxedOrbitalRDMs N twoS twoM d hlo hhi hpar w :=
    latticeFunctionalDomain_iff.mp ⟨a • Γ₁ + b • Γ₂, hcomb_mem, hcomb_occ⟩
  have hle := (latticeFunctionalCS_isLeast T_W w hcomb_dom).2
    ⟨a • Γ₁ + b • Γ₂, hcomb_mem, hcomb_occ, rfl⟩
  have htr : RCLike.re (T_W * (a • Γ₁ + b • Γ₂)).trace =
      a * latticeFunctionalCS N twoS twoM d hlo hhi hpar T_W w ρ₁ +
        b * latticeFunctionalCS N twoS twoM d hlo hhi hpar T_W w ρ₂ := by
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_smul, Complex.real_smul, Complex.real_smul, map_add, htr₁, htr₂]
    simp only [RCLike.re_to_complex, Complex.re_ofReal_mul]
  exact hle.trans_eq htr

/-- `latticeFunctionalCS` for zero-padded weights is convex on `admissibleSiteOccs`. -/
theorem convexOn_latticeFunctionalCS_admissibleSiteOccs (N twoS : ℕ) (twoM : ℤ) (d r : ℕ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ))
    (hpar : Even ((twoS : ℤ) - twoM)) (hr : r ≤ Fintype.card (SpinConfigState N twoS d))
    (T_W : Matrix (SpinConfigState N twoS d) (SpinConfigState N twoS d) ℂ) (w : Fin r → ℝ) :
    ConvexOn ℝ (admissibleSiteOccs N twoS twoM d hlo hhi hpar r hr w)
      (latticeFunctionalCS N twoS twoM d hlo hhi hpar T_W (zeroPadWeights hr w)) := by
  have himg : siteOccs d '' relaxedOrbitalRDMs N twoS twoM d hlo hhi hpar (zeroPadWeights hr w) =
      admissibleSiteOccs N twoS twoM d hlo hhi hpar r hr w := by
    ext ρ
    exact mem_admissibleSiteOccs_iff_exists_orbitalRDM.symm
  rw [← himg]
  exact convexOn_latticeFunctionalCS N twoS twoM d hlo hhi hpar T_W (zeroPadWeights hr w)

/-- **Schur–Horn theorem for orbital 1RDMs**: for every Hermitian `γ`, its site occupation vector
`siteOccs d γ` is majorized by its sorted eigenvalues
`hγ.eigenvalues₀ ∘ (finCongr (Fintype.card_fin d)).symm`. -/
theorem siteOccs_majorizedBy_eigenvalues₀ {d : ℕ} {γ : Matrix (Fin d) (Fin d) ℂ}
    (hγ : γ.IsHermitian) :
    TauCeti.MajorizedBy (siteOccs d γ)
      (hγ.eigenvalues₀ ∘ (finCongr (Fintype.card_fin d)).symm) := by
  let c : Fin (Fintype.card (Fin d)) ≃ Fin d := finCongr (Fintype.card_fin d)
  let e : Fin (Fintype.card (Fin d)) ≃ Fin d :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))
  let π : Equiv.Perm (Fin d) := e.symm.trans c
  let lam : Fin d → ℝ := hγ.eigenvalues₀ ∘ c.symm
  let U : Matrix (Fin d) (Fin d) ℂ := hγ.eigenvectorUnitary
  have hspec : γ = U * Matrix.diagonal (fun i : Fin d ↦ (hγ.eigenvalues i : ℂ)) * star U := by
    have hs := hγ.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    exact hs
  have hschur : siteOccs d γ ∈
      convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin d) ↦ hγ.eigenvalues ∘ σ) := by
    have hdiag : siteOccs d γ =
        fun k ↦ RCLike.re ((U * Matrix.diagonal (fun i ↦ (hγ.eigenvalues i : ℂ)) * star U) k k) :=
      funext fun k ↦ by rw [← hspec, siteOccs_apply]
    rw [hdiag]
    exact Matrix.re_diag_mul_diagonal_mul_star_mem_convexHull hγ.eigenvectorUnitary.2 hγ.eigenvalues
  have heig_perm : hγ.eigenvalues = lam ∘ π := by
    ext i
    have hk := hγ.eigenvalues_apply_equivOfCardEq (e.symm i)
    simp only [lam, Function.comp_apply, π, Equiv.trans_apply, c.symm_apply_apply]
    simpa [e] using hk
  have hrange : (Set.range fun σ : Equiv.Perm (Fin d) ↦ hγ.eigenvalues ∘ σ) =
      Set.range fun σ : Equiv.Perm (Fin d) ↦ lam ∘ σ := by
    ext x
    simp only [Set.mem_range, heig_perm]
    exact ⟨fun ⟨σ, hσ⟩ ↦ ⟨π * σ, hσ⟩, fun ⟨σ, hσ⟩ ↦ ⟨π⁻¹ * σ, by
      rw [← hσ]
      ext i
      simp [Function.comp_apply]⟩⟩
  rw [hrange, ← Convex.permOrbitHull_singleton, Convex.mem_permOrbitHull_singleton_iff_majorizedBy]
    at hschur
  exact hschur

/-- **Exact lattice EDFT domain coincidence with `spectralPolytopeVRep` (`§5.2`)**: for
nonnegative antitone weights `w` and `Nonempty (Fin d)`, `admissibleSiteOccs` equals
`spectralPolytopeVRep`. -/
theorem admissibleSiteOccs_eq_spectralPolytopeVRep {N twoS : ℕ} (twoM : ℤ) {d r : ℕ}
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ))
    (hpar : Even ((twoS : ℤ) - twoM)) (hr : r ≤ Fintype.card (SpinConfigState N twoS d))
    (hd_ne : Nonempty (Fin d)) {w : Fin r → ℝ} (hw : Antitone w) (hw0 : ∀ J, 0 ≤ w J) :
    admissibleSiteOccs N twoS twoM d hlo hhi hpar r hr w =
      spectralPolytopeVRep N twoS d r w := by
  refine subset_antisymm ?_ ?_
  · intro ρ hρ
    obtain ⟨γ, hγ, rfl⟩ := mem_admissibleSiteOccs_iff_exists_orbitalRDM.mp hρ
    have hγ_herm := isHermitian_of_mem_relaxedOrbitalRDMs hγ
    have hlam_spec := (isHermitian_mem_relaxedOrbitalRDMs_iff_eigenvalues₀ hγ_herm).mp hγ
    have hlam_poly := (mem_spectralSet_iff_mem_spectralPolytopeVRep twoM hlo hhi hpar hr hd_ne
      hw hw0).mp hlam_spec
    rw [spectralPolytopeVRep_def] at hlam_poly ⊢
    exact Convex.majorizedBy_mem_permOrbitHull hlam_poly (siteOccs_majorizedBy_eigenvalues₀ hγ_herm)
  · intro ρ hρ
    have hspec := (mem_spectralSet_iff_mem_spectralPolytopeVRep twoM hlo hhi hpar hr hd_ne
      hw hw0).mpr hρ
    have hdiag := mem_spectralSet_iff_diag_mem_relaxedOrbitalRDMs.mp hspec
    let σ : Equiv.Perm (Fin d) := Tuple.sortDesc ρ
    let P : Matrix (Fin d) (Fin d) ℂ := (σ⁻¹).permMatrix ℂ
    have hP : P ∈ Matrix.unitaryGroup (Fin d) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff]
      refine Matrix.ext fun i j ↦ ?_
      simp [P, Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, eq_comm]
    let D : Matrix (Fin d) (Fin d) ℂ :=
      Matrix.diagonal fun i : Fin d ↦ ((TauCeti.decSort ρ i : ℝ) : ℂ)
    have hPD_mem : P * D * star P ∈
        relaxedOrbitalRDMs N twoS twoM d hlo hhi hpar (zeroPadWeights hr w) :=
      (unitary_conj_mem_relaxedOrbitalRDMs_iff ⟨P, hP⟩ D).mpr hdiag
    have hocc : siteOccs d (P * D * star P) = ρ := by
      ext i
      have hP_entry (a b : Fin d) : P a b = if σ⁻¹ a = b then (1 : ℂ) else 0 := by
        simp [P, eq_comm]
      have hdiag_entry : (P * D * star P) i i = (ρ i : ℂ) := by
        rw [Matrix.mul_apply]
        simp only [D, Matrix.mul_diagonal, Matrix.star_apply, hP_entry]
        rw [Finset.sum_eq_single (σ⁻¹ i)]
        · simp only [↓reduceIte, one_mul, star_one, mul_one, TauCeti.decSort_eq_comp_sortDesc]
          simp [σ]
        · intro k _ hk
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hk), star_zero, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [siteOccs_apply, hdiag_entry]
      simp only [RCLike.re_to_complex, Complex.ofReal_re]
    exact mem_admissibleSiteOccs_iff_exists_orbitalRDM.mpr ⟨P * D * star P, hPD_mem, hocc⟩

/-- **Exact lattice EDFT domain coincidence with `spectralSet` (`§5.2`)**: for nonnegative
antitone weights `w` and `Nonempty (Fin d)`, `admissibleSiteOccs` equals `spectralSet`. -/
theorem admissibleSiteOccs_eq_spectralSet {N twoS : ℕ} (twoM : ℤ) {d r : ℕ}
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ))
    (hpar : Even ((twoS : ℤ) - twoM)) (hr : r ≤ Fintype.card (SpinConfigState N twoS d))
    (hd_ne : Nonempty (Fin d)) {w : Fin r → ℝ} (hw : Antitone w) (hw0 : ∀ J, 0 ≤ w J) :
    admissibleSiteOccs N twoS twoM d hlo hhi hpar r hr w =
      spectralSet N twoS twoM d hlo hhi hpar r hr w := by
  rw [admissibleSiteOccs_eq_spectralPolytopeVRep twoM hlo hhi hpar hr hd_ne hw hw0]
  ext lam
  exact (mem_spectralSet_iff_mem_spectralPolytopeVRep twoM hlo hhi hpar hr hd_ne hw hw0).symm

/-- **Majorization characterization of `spectralPolytopeVRep` (`Eq. (59)`)**: for nonnegative
antitone `w`, `lam ∈ spectralPolytopeVRep N twoS d r w` iff `lam` is majorized by a convex
combination of `generatingVertices N twoS d r w`. -/
theorem mem_spectralPolytopeVRep_iff_exists_convexComb_majorizedBy {N twoS d r : ℕ}
    {w : Fin r → ℝ} (hw : Antitone w) (hw0 : ∀ J : Fin r, 0 ≤ w J) {lam : Fin d → ℝ} :
    lam ∈ spectralPolytopeVRep N twoS d r w ↔
      ∃ u ∈ convexHull ℝ (generatingVertices N twoS d r w), TauCeti.MajorizedBy lam u := by
  rw [spectralPolytopeVRep_def]
  refine Convex.mem_permOrbitHull_iff_exists_mem_convexHull_majorizedBy ?_
  rintro v hv
  rw [generatingVertices_def] at hv
  rcases hv with ⟨l, hl, rfl⟩
  exact lineupVertex_antitone hw hw0 hl

/-- **Majorization chain for lattice site occupations (`Eq. (60)`)**: for any
`Γ ∈ ensembleSpinStates N twoS d (zeroPadWeights hr w)`, letting `γ := sectorOrbitalRDMLin ... Γ`
and `lam` its sorted eigenvalues, there exists a convex combination `u` of `generatingVertices`
such that `siteOccs d γ ≺ lam ≺ u`. -/
theorem siteOccs_chain_majorizedBy {N twoS : ℕ} {twoM : ℤ} {d r : ℕ}
    {hlo : -(twoS : ℤ) ≤ twoM} {hhi : twoM ≤ (twoS : ℤ)}
    {hpar : Even ((twoS : ℤ) - twoM)} (hr : r ≤ Fintype.card (SpinConfigState N twoS d))
    {w : Fin r → ℝ} (hw : Antitone w) (hw0 : ∀ J : Fin r, 0 ≤ w J)
    {Γ : Matrix (SpinConfigState N twoS d) (SpinConfigState N twoS d) ℂ}
    (hΓ : Γ ∈ ensembleSpinStates N twoS d (zeroPadWeights hr w)) :
    let γ := sectorOrbitalRDMLin N twoS twoM d hlo hhi hpar Γ
    let hγ : γ.IsHermitian := sectorOrbitalRDMLin_isHermitian (mem_ensembleSpinStates_iff.mp hΓ).1
    let lam := hγ.eigenvalues₀ ∘ (finCongr (Fintype.card_fin d)).symm
    ∃ u ∈ convexHull ℝ (generatingVertices N twoS d r w),
      TauCeti.MajorizedBy (siteOccs d γ) lam ∧ TauCeti.MajorizedBy lam u := by
  intro γ hγ lam
  have hmaj_site : TauCeti.MajorizedBy (siteOccs d γ) lam := siteOccs_majorizedBy_eigenvalues₀ hγ
  rcases isEmpty_or_nonempty (Fin d) with hd_empty | hd_ne
  · obtain ⟨u, hu⟩ := generatingVertices_nonempty hr w
    refine ⟨u, subset_convexHull ℝ _ hu, hmaj_site, ?_⟩
    have heq : lam = u := Subsingleton.elim lam u
    rw [heq]
    exact TauCeti.MajorizedBy.refl u
  · have hγ_mem : γ ∈ relaxedOrbitalRDMs N twoS twoM d hlo hhi hpar (zeroPadWeights hr w) :=
      mem_relaxedOrbitalRDMs_iff.mpr ⟨Γ, hΓ, rfl⟩
    have hlam_spec : lam ∈ spectralSet N twoS twoM d hlo hhi hpar r hr w :=
      (isHermitian_mem_relaxedOrbitalRDMs_iff_eigenvalues₀ hγ).mp hγ_mem
    have hlam_poly : lam ∈ spectralPolytopeVRep N twoS d r w :=
      (mem_spectralSet_iff_mem_spectralPolytopeVRep twoM hlo hhi hpar hr hd_ne hw hw0).mp
        hlam_spec
    obtain ⟨u, hu, hlam_u⟩ :=
      (mem_spectralPolytopeVRep_iff_exists_convexComb_majorizedBy hw hw0).mp hlam_poly
    exact ⟨u, hu, hmaj_site, hlam_u⟩

end LatticeEDFT

end Papers.arxiv_2412_01805
