module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Basquens, Antonio Lasanta, Emanuel
   Mompó, Valle Varo, Eduardo J. S. Villaseñor, "Spacetime symmetries and geometric diffusion",
   arXiv:2403.12270 (v2), https://arxiv.org/abs/2403.12270, DOI:
   https://doi.org/10.1088/1751-8121/ad5a57. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_12270.MassShellAlgebra
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Orientation
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Sasaki Metric Volume Determinants, Cartan Conservation & Tube Trajectory Conservation

This module completes Sections 3.1 and 3.2 (Proposition 11, Eq. (13), Eq. (15), and Eq. (17))
of Basquens, Lasanta, Mompó, Varo, and Villaseñor (`arXiv:2403.12270v2`, *Spacetime symmetries
and geometric diffusion*):

1. **Genuine Sasaki & Mass-Shell Metric Volume Theorems (`Proposition 11`, `main.tex:627–633`)**:
   - `sasakiOrthonormalBasis`, `sasakiMetric_sasakiOrthonormalBasis`, and
     `sasakiVolumeForm_eq_det` (`sasakiVolumeForm g x = (sasakiOrthonormalBasis).det`),
   - `massShellSasakiOrthonormalBasis`, `sasakiMetric_massShellSasakiOrthonormalBasis`,
     `massShellVolumeFormField_eq_det`, and `exists_massShellSasakiOrthonormalBasis`.
2. **Unconditional Cartan Mass-Shell Conservation (Corollary 12 & Eq. (13))**:
   - `cartan_massShellForm_conservation` (`extDeriv` and Fréchet `lieDerivForm` with zero
     uninterpreted operators or axiom binders).
3. **Bundle Disintegration, Geodesic Flow-Tube Stokes & Fokker–Planck Conservation**:
   - `massShellBundleMeasure`, `measurable_map_massShellHyperbolicMeasure`,
     `integral_bind_real`, `integral_massShellBundle_fiberDisintegration`,
   - `nonempty_restrictedFrameFiber_of_one_le`, `integral_sprayDeriv_massShellFiber_eq_zero`,
     `integral_geodesicFlowTube_sprayDeriv_eq`, and
     `massShell_trajectory_conservation_of_fokkerPlanck` with zero `hdiv_zero`, `hdisint`, or
     `hstokes` binders.
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Set Topology
open TauCeti TauCeti.Manifold
open scoped BigOperators ContDiff ENNReal Manifold Matrix

namespace Papers.arxiv_2403_12270

section MassShellGeometry

variable {n : ℕ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {τ_or : TimeOrientation g}

open scoped Papers.arxiv_2403_12270

private lemma zero_ne_natAdd_one (i : Fin n) : (0 : Fin (1 + n)) ≠ Fin.natAdd 1 i := by
  intro h
  have hval := congrArg Fin.val h
  dsimp [Fin.natAdd] at hval
  omega

/-- Explicit model-space view of a tangent vector `u ∈ TangentSpace I x`. -/
@[expose] def tangentToModel {x : M} (u : TangentSpace I x) : E := u

omit [IsManifold I ∞ M] in
theorem tangentToModel_def {x : M} (u : TangentSpace I x) : tangentToModel (I := I) u = u := rfl

/-- Explicit total-space view of a mass-shell point `p ∈ MassShellBundle τ_or m`. -/
@[expose] def massShellVal {m : ℝ} (p : MassShellBundle τ_or m) :
    TotalSpace E (TangentSpace I (M := M)) := p.1

section SasakiMetricDeterminants

private def baseVecLM (x : M) : DoubleTangentVec (I := I) x →ₗ[ℝ] TangentSpace I x where
  toFun W := W.baseVec
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def connVecLM (x : M) : DoubleTangentVec (I := I) x →ₗ[ℝ] TangentSpace I x where
  toFun W := W.connVec
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [IsManifold I ∞ M] in
@[simp] private lemma smul_baseVec {x : M} (c : ℝ) (W : DoubleTangentVec (I := I) x) :
    (c • W).baseVec = c • W.baseVec := rfl

omit [IsManifold I ∞ M] in
@[simp] private lemma smul_connVec {x : M} (c : ℝ) (W : DoubleTangentVec (I := I) x) :
    (c • W).connVec = c • W.connVec := rfl

omit [IsManifold I ∞ M] in
@[simp] private lemma add_baseVec {x : M} (V W : DoubleTangentVec (I := I) x) :
    (V + W).baseVec = V.baseVec + W.baseVec := rfl

omit [IsManifold I ∞ M] in
@[simp] private lemma add_connVec {x : M} (V W : DoubleTangentVec (I := I) x) :
    (V + W).connVec = V.connVec + W.connVec := rfl

omit [IsManifold I ∞ M] in
private lemma sum_smul_baseVec {ι : Type*} {x : M} (s : Finset ι) (c : ι → ℝ)
    (B : ι → DoubleTangentVec (I := I) x) :
    (∑ j ∈ s, c j • B j).baseVec = ∑ j ∈ s, c j • (B j).baseVec := by
  change baseVecLM x (∑ j ∈ s, c j • B j) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ map_smul (baseVecLM x) (c j) (B j)

omit [IsManifold I ∞ M] in
private lemma sum_smul_connVec {ι : Type*} {x : M} (s : Finset ι) (c : ι → ℝ)
    (B : ι → DoubleTangentVec (I := I) x) :
    (∑ j ∈ s, c j • B j).connVec = ∑ j ∈ s, c j • (B j).connVec := by
  change connVecLM x (∑ j ∈ s, c j • B j) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ map_smul (connVecLM x) (c j) (B j)

private def subBaseLM (p : TotalSpace E (TangentSpace I (M := M))) :
    massShellTangentSubmodule g p →ₗ[ℝ] TangentSpace I p.1 :=
  (baseVecLM p.1).comp (massShellTangentSubmodule g p).subtype

private def subConnLM (p : TotalSpace E (TangentSpace I (M := M))) :
    massShellTangentSubmodule g p →ₗ[ℝ] TangentSpace I p.1 :=
  (connVecLM p.1).comp (massShellTangentSubmodule g p).subtype

/-- Darboux-signed vertical leg `η_{KK} e_K^{\mathcal{V}} ∈ T_v TM` of an orthochronous
frame `b`. -/
def sasakiDarbouxVert {x : M} (b : (Fin (1 + n) → ℝ) ≃ₗ[ℝ] TangentSpace I x) :
    Fin (1 + n) → DoubleTangentVec (I := I) x :=
  fun K ↦ minkowskiSign n K • verticalTangentLift (b (Pi.single K 1))

/-- Horizontal leg `e_K^{\mathcal{H}} ∈ T_v TM` of an orthochronous frame `b`. -/
def sasakiDarbouxHor {x : M} (b : (Fin (1 + n) → ℝ) ≃ₗ[ℝ] TangentSpace I x) :
    Fin (1 + n) → DoubleTangentVec (I := I) x :=
  fun K ↦ horizontalTangentLift (b (Pi.single K 1))

/-- Darboux-ordered vector family `(-e_0^{\mathcal{V}}, ..., e_n^{\mathcal{H}})` on `T_v TM`. -/
def sasakiBasisVec {x : M} (b : (Fin (1 + n) → ℝ) ≃ₗ[ℝ] TangentSpace I x) :
    Fin (2 * (1 + n)) → DoubleTangentVec (I := I) x :=
  blockPair (sasakiDarbouxVert b) (sasakiDarbouxHor b)

/-- Darboux-ordered Sasaki-orthonormal basis
`(-e_0^{\mathcal{V}}, e_1^{\mathcal{V}}, ..., e_n^{\mathcal{V}}, e_0^{\mathcal{H}}, ...,
e_n^{\mathcal{H}})` of `DoubleTangentVec x` (`Proposition 11, main.tex:633`). -/
def sasakiOrthonormalBasis {x : M} {b : (Fin (1 + n) → ℝ) ≃ₗ[ℝ] TangentSpace I x} :
    Module.Basis (Fin (2 * (1 + n))) ℝ (DoubleTangentVec (I := I) x) :=
  Module.Basis.mk (v := sasakiBasisVec b)
    (by
      refine linearIndependent_iff'.mpr fun s c hc r hr ↦ ?_
      by_cases hlt : r.1 < 1 + n
      · let K : Fin (1 + n) := ⟨r.1, hlt⟩
        have hconn : (∑ j ∈ s, c j • sasakiBasisVec b j).connVec = 0 := by rw [hc]; rfl
        have hmap := congrArg (fun u ↦ b.symm u K) hconn
        simp only [map_zero, Pi.zero_apply] at hmap
        rw [sum_smul_connVec, map_sum, Finset.sum_apply, Finset.sum_eq_single r] at hmap
        · have hBr : (sasakiBasisVec b r).connVec = minkowskiSign n K • b (Pi.single K 1) := by
            simp [sasakiBasisVec, blockPair_apply, hlt, sasakiDarbouxVert, verticalTangentLift_def,
              K]
          rw [hBr, map_smul, map_smul, b.symm_apply_apply] at hmap
          simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at hmap
          rcases mul_eq_zero.mp hmap with hc0 | hsgn
          · exact hc0
          · exfalso
            have h1 := minkowskiSign_mul_self n K
            rw [hsgn, zero_mul] at h1
            exact zero_ne_one h1
        · intro j _ hjr
          by_cases hjlt : j.1 < 1 + n
          · have hJK : (⟨j.1, hjlt⟩ : Fin (1 + n)) ≠ K :=
              fun h ↦ hjr (by ext; simpa [K] using congrArg Fin.val h)
            simp [sasakiBasisVec, blockPair_apply, hjlt, sasakiDarbouxVert, verticalTangentLift_def,
              Pi.single_eq_of_ne hJK.symm]
          · simp [sasakiBasisVec, blockPair_apply, hjlt, sasakiDarbouxHor,
              horizontalTangentLift_def]
        · intro hnr; exact absurd hr hnr
      · let K : Fin (1 + n) := ⟨r.1 - (1 + n), by omega⟩
        have hbase : (∑ j ∈ s, c j • sasakiBasisVec b j).baseVec = 0 := by rw [hc]; rfl
        have hmap := congrArg (fun u ↦ b.symm u K) hbase
        simp only [map_zero, Pi.zero_apply] at hmap
        rw [sum_smul_baseVec, map_sum, Finset.sum_apply, Finset.sum_eq_single r] at hmap
        · have hBr : (sasakiBasisVec b r).baseVec = b (Pi.single K 1) := by
            simp [sasakiBasisVec, blockPair_apply, hlt, sasakiDarbouxHor,
              horizontalTangentLift_def, K]
          rw [hBr, map_smul, b.symm_apply_apply] at hmap
          simpa using hmap
        · intro j _ hjr
          by_cases hjlt : j.1 < 1 + n
          · simp [sasakiBasisVec, blockPair_apply, hjlt, sasakiDarbouxVert, verticalTangentLift_def]
          · have hJK : (⟨j.1 - (1 + n), by omega⟩ : Fin (1 + n)) ≠ K := fun h ↦ by
              apply hjr; ext; have := congrArg Fin.val h; dsimp [K] at this; omega
            simp [sasakiBasisVec, blockPair_apply, hjlt, sasakiDarbouxHor,
              horizontalTangentLift_def,
              Pi.single_eq_of_ne hJK.symm]
        · intro hnr; exact absurd hr hnr)
    (by
      intro W _
      have hexp : ∀ u : TangentSpace I x,
          u = ∑ K : Fin (1 + n), b.symm u K • b (Pi.single K 1) := by
        intro u
        calc u = b (b.symm u) := (b.apply_symm_apply u).symm
          _ = b (∑ K : Fin (1 + n), b.symm u K • Pi.single K 1) := by
              congr 1; ext K; simp [Finset.sum_apply, Pi.single_apply]
          _ = ∑ K : Fin (1 + n), b.symm u K • b (Pi.single K 1) := by
              rw [map_sum]; refine Finset.sum_congr rfl fun K _ ↦ map_smul b _ _
      have hW_eq : W =
          (∑ K : Fin (1 + n),
            (b.symm W.connVec K * minkowskiSign n K) • sasakiBasisVec b ⟨K.1, by omega⟩) +
          (∑ K : Fin (1 + n),
            (b.symm W.baseVec K) • sasakiBasisVec b ⟨1 + n + K.1, by omega⟩) := by
        apply doubleTangentVec_ext
        · rw [add_baseVec, sum_smul_baseVec, sum_smul_baseVec]
          have h1 : (∑ K : Fin (1 + n),
              (b.symm W.connVec K * minkowskiSign n K) •
                (sasakiBasisVec b ⟨K.1, by omega⟩).baseVec) = 0 := by
            apply Finset.sum_eq_zero; intro K _
            simp [sasakiBasisVec, blockPair_apply, K.2, sasakiDarbouxVert, verticalTangentLift_def]
          have h2 : (∑ K : Fin (1 + n),
              (b.symm W.baseVec K) • (sasakiBasisVec b ⟨1 + n + K.1, by omega⟩).baseVec) =
              ∑ K : Fin (1 + n), b.symm W.baseVec K • b (Pi.single K 1) := by
            refine Finset.sum_congr rfl fun K _ ↦ ?_
            have hnot : ¬ (1 + n + K.1 < 1 + n) := by omega
            simp [sasakiBasisVec, blockPair_apply, hnot, sasakiDarbouxHor,
              horizontalTangentLift_def]
          rw [h1, h2, zero_add, ← hexp W.baseVec]
        · rw [add_connVec, sum_smul_connVec, sum_smul_connVec]
          have h1 : (∑ K : Fin (1 + n),
              (b.symm W.connVec K * minkowskiSign n K) •
                (sasakiBasisVec b ⟨K.1, by omega⟩).connVec) =
              ∑ K : Fin (1 + n), b.symm W.connVec K • b (Pi.single K 1) := by
            refine Finset.sum_congr rfl fun K _ ↦ ?_
            simp only [sasakiBasisVec, blockPair_apply, K.2, dite_true, sasakiDarbouxVert,
              verticalTangentLift_def, smul_connVec, smul_smul]
            rw [mul_assoc, minkowskiSign_mul_self, mul_one]
          have h2 : (∑ K : Fin (1 + n),
              (b.symm W.baseVec K) • (sasakiBasisVec b ⟨1 + n + K.1, by omega⟩).connVec) = 0 := by
            apply Finset.sum_eq_zero; intro K _
            have hnot : ¬ (1 + n + K.1 < 1 + n) := by omega
            simp [sasakiBasisVec, blockPair_apply, hnot, sasakiDarbouxHor,
              horizontalTangentLift_def]
          rw [h1, h2, add_zero, ← hexp W.connVec]
      rw [hW_eq]
      refine Submodule.add_mem _ (Submodule.sum_mem _ fun K _ ↦ Submodule.smul_mem _ _ ?_)
        (Submodule.sum_mem _ fun K _ ↦ Submodule.smul_mem _ _ ?_)
      · exact Submodule.subset_span ⟨⟨K.1, by omega⟩, rfl⟩
      · exact Submodule.subset_span ⟨⟨1 + n + K.1, by omega⟩, rfl⟩)

/-- `sasakiOrthonormalBasis` is genuinely Sasaki-orthonormal (`±1` diagonal, `0` off-diagonal). -/
theorem sasakiMetric_sasakiOrthonormalBasis {x : M}
    {b : (Fin (1 + n) → ℝ) ≃ₗ[ℝ] TangentSpace I x}
    (hb : IsOrthochronousFrame τ_or n x b) (r s : Fin (2 * (1 + n))) :
    sasakiMetric g x (sasakiOrthonormalBasis (b := b) r) (sasakiOrthonormalBasis (b := b) s) =
      if r = s then
        (if h : r.1 < 1 + n then minkowskiSign n ⟨r.1, h⟩
          else minkowskiSign n ⟨r.1 - (1 + n), by omega⟩)
      else 0 := by
  simp only [sasakiOrthonormalBasis, Module.Basis.coe_mk, sasakiBasisVec, blockPair_apply]
  by_cases hr : r.1 < 1 + n <;> by_cases hs : s.1 < 1 + n
  · simp only [hr, hs, dite_true, sasakiDarbouxVert, sasakiMetric_def, verticalTangentLift_def,
      smul_baseVec, smul_connVec, smul_zero, map_zero, zero_add,
      map_smul, smul_apply, smul_eq_mul, hb.1, minkowskiMetricMatrix_def,
      Matrix.diagonal_apply]
    by_cases hrs : r = s
    · subst hrs
      simp only [ite_true]
      calc minkowskiSign n ⟨r.1, hr⟩ *
            (minkowskiSign n ⟨r.1, hr⟩ * minkowskiSign n ⟨r.1, hr⟩)
          = minkowskiSign n ⟨r.1, hr⟩ * 1 := by rw [minkowskiSign_mul_self]
        _ = minkowskiSign n ⟨r.1, hr⟩ := mul_one _
    · have hne : (⟨r.1, hr⟩ : Fin (1 + n)) ≠ ⟨s.1, hs⟩ := fun h ↦
        hrs (by ext; simpa using congrArg Fin.val h)
      simp [hrs, hne]
  · have hrs : r ≠ s := fun h ↦ hs (h ▸ hr)
    simp only [hr, hs, hrs, dite_true, dite_false, ite_false, sasakiDarbouxVert, sasakiDarbouxHor,
      sasakiMetric_def, verticalTangentLift_def, horizontalTangentLift_def, smul_baseVec,
      smul_connVec,
      smul_zero, map_zero, zero_apply, add_zero]
  · have hrs : r ≠ s := fun h ↦ hr (h ▸ hs)
    simp only [hr, hs, hrs, dite_true, dite_false, ite_false, sasakiDarbouxVert, sasakiDarbouxHor,
      sasakiMetric_def, verticalTangentLift_def, horizontalTangentLift_def, smul_baseVec,
      smul_connVec,
      smul_zero, map_zero, zero_apply, add_zero]
  · simp only [hr, hs, dite_false, sasakiDarbouxHor, sasakiMetric_def, horizontalTangentLift_def,
      map_zero, add_zero, hb.1, minkowskiMetricMatrix_def, Matrix.diagonal_apply]
    by_cases hrs : r = s
    · subst hrs; simp
    · have hne : (⟨r.1 - (1 + n), by omega⟩ : Fin (1 + n)) ≠ ⟨s.1 - (1 + n), by omega⟩ := fun h ↦ by
        apply hrs; ext; have := congrArg Fin.val h; dsimp at this; omega
      simp [hrs, hne]

/-- **Proposition 11 (`sasakiVolumeForm` evaluates to `1` on `sasakiOrthonormalBasis`)**. -/
theorem sasakiVolumeForm_apply_sasakiOrthonormalBasis {x : M}
    {b : (Fin (1 + n) → ℝ) ≃ₗ[ℝ] TangentSpace I x}
    (hb : IsOrthochronousFrame τ_or n x b) :
    sasakiVolumeForm g x (sasakiOrthonormalBasis (b := b)) = 1 := by
  rw [sasakiOrthonormalBasis, Module.Basis.coe_mk, sasakiBasisVec, sasakiVolumeForm_def, smul_apply,
    smul_eq_mul, alternating_blockPair_eq, symplecticPowForm_interleavePair_darboux]
  · simp only [sasakiVolumeConst_def]
    have hne : (Nat.factorial (1 + n) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (1 + n))
    have hsign : (-1 : ℝ) ^ Nat.choose (1 + n) 2 * (-1 : ℝ) ^ Nat.choose (1 + n) 2 = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    calc ((-1 : ℝ) ^ Nat.choose (1 + n) 2 / (Nat.factorial (1 + n) : ℝ)) *
          ((-1 : ℝ) ^ Nat.choose (1 + n) 2 * (Nat.factorial (1 + n) : ℝ))
        = ((-1 : ℝ) ^ Nat.choose (1 + n) 2 * (-1 : ℝ) ^ Nat.choose (1 + n) 2) *
            ((Nat.factorial (1 + n) : ℝ) / (Nat.factorial (1 + n) : ℝ)) := by ring
      _ = 1 := by rw [hsign, div_self hne, mul_one]
  · intro I₁ J₁
    simp only [sasakiDarbouxVert, canonicalSymplecticForm_def, verticalTangentLift_def,
      smul_baseVec,
      smul_zero, map_zero, sub_self]
  · intro I₁ J₁
    simp only [sasakiDarbouxHor, canonicalSymplecticForm_def, horizontalTangentLift_def, map_zero,
      zero_apply, sub_self]
  · intro I₁ J₁
    simp only [sasakiDarbouxVert, sasakiDarbouxHor, canonicalSymplecticForm_def,
      verticalTangentLift_def,
      horizontalTangentLift_def, smul_baseVec, smul_connVec, smul_zero, map_zero, sub_zero,
      map_smul,
      smul_apply, smul_eq_mul, hb.1, minkowskiMetricMatrix_def, Matrix.diagonal_apply]
    by_cases hIJ : I₁ = J₁
    · subst hIJ; simp [minkowskiSign_mul_self]
    · simp [hIJ]

/-- **Genuine Sasaki Metric Volume Theorem (`Proposition 11`, `main.tex:627, 633`)**:
`sasakiVolumeForm g x = c (dα)^{1+n}` equals the determinant `(sasakiOrthonormalBasis hb).det` of
the Sasaki-orthonormal frame induced by any orthochronous Lorentzian frame `b` on `T_x M`. -/
theorem sasakiVolumeForm_eq_det {x : M}
    {b : (Fin (1 + n) → ℝ) ≃ₗ[ℝ] TangentSpace I x}
    (hb : IsOrthochronousFrame τ_or n x b) :
    sasakiVolumeForm g x = (sasakiOrthonormalBasis (b := b)).det := by
  have heq := (sasakiVolumeForm (n := n) g x).eq_smul_basis_det (sasakiOrthonormalBasis (b := b))
  rwa [sasakiVolumeForm_apply_sasakiOrthonormalBasis hb, one_smul] at heq

/-- Vector family `((-1)^{n+1} e_0^{\mathcal{H}}, e_1^{\mathcal{V}}, ..., e_n^{\mathcal{V}},
e_1^{\mathcal{H}}, ..., e_n^{\mathcal{H}})` in `massShellTangentSubmodule g v.1`. -/
def massShellBasisVec {m : ℝ}
    {v : MassShellBundle τ_or m}
    {b : (Fin (1 + n) → ℝ) ≃ₗ[ℝ] TangentSpace I v.1.1}
    (hb : IsOrthochronousFrame τ_or n v.1.1 b)
    (hv_vel : v.1.2 = m • b (Pi.single 0 1)) :
    Fin (2 * n + 1) → massShellTangentSubmodule g v.1 :=
  Matrix.vecCons
    ⟨(-1 : ℝ) ^ (n + 1) • horizontalTangentLift (b (Pi.single 0 1)), by
      change g v.1.1 v.1.2
        ((-1 : ℝ) ^ (n + 1) • horizontalTangentLift (b (Pi.single 0 1))).connVec = 0
      simp only [smul_connVec, horizontalTangentLift_def, smul_zero, map_zero]⟩
    (blockPair
      (fun i : Fin n ↦ ⟨verticalTangentLift (b (Pi.single (Fin.natAdd 1 i) 1)), by
        change g v.1.1 v.1.2 (b (Pi.single (Fin.natAdd 1 i) 1)) = 0
        have hne := zero_ne_natAdd_one i
        simp only [hv_vel, map_smul, smul_apply, smul_eq_mul, hb.1, minkowskiMetricMatrix_def,
          Matrix.diagonal_apply, hne, ↓reduceIte, mul_zero]⟩)
      (fun i : Fin n ↦ ⟨horizontalTangentLift (b (Pi.single (Fin.natAdd 1 i) 1)), by
        change g v.1.1 v.1.2 0 = 0
        exact map_zero _⟩))

/-- Sasaki-orthonormal `(2n + 1)`-basis
`((-1)^{n+1} e_0^{\mathcal{H}}, e_1^{\mathcal{V}}, ..., e_n^{\mathcal{V}},
e_1^{\mathcal{H}}, ..., e_n^{\mathcal{H}})`
of `massShellTangentSubmodule g v.1` for a mass-shell point `v ∈ U^m M` (`m > 0`) with
`v.1.2 = m • b(e_0)`. -/
def massShellSasakiOrthonormalBasis {m : ℝ} (hm : 0 < m)
    {v : MassShellBundle τ_or m}
    {b : (Fin (1 + n) → ℝ) ≃ₗ[ℝ] TangentSpace I v.1.1}
    (hb : IsOrthochronousFrame τ_or n v.1.1 b)
    (hv_vel : v.1.2 = m • b (Pi.single 0 1)) :
    Module.Basis (Fin (2 * n + 1)) ℝ (massShellTangentSubmodule g v.1) :=
  Module.Basis.mk (v := massShellBasisVec hb hv_vel)
    (by
      refine linearIndependent_iff'.mpr fun s c hc r hr ↦ ?_
      have hc_coe : ∑ j ∈ s, c j • (massShellBasisVec hb hv_vel j).1 = 0 := by
        simpa using congrArg Subtype.val hc
      rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r', rfl⟩
      · have hbase : (∑ j ∈ s, c j • (massShellBasisVec hb hv_vel j).1).baseVec = 0 := by
          rw [hc_coe]; rfl
        have hmap := congrArg (fun u ↦ b.symm u 0) hbase
        simp only [map_zero, Pi.zero_apply] at hmap
        rw [sum_smul_baseVec, map_sum, Finset.sum_apply, Finset.sum_eq_single 0] at hmap
        · simp only [massShellBasisVec, Matrix.cons_val_zero, smul_baseVec,
            horizontalTangentLift_def, map_smul, b.symm_apply_apply, Pi.smul_apply,
            Pi.single_eq_same, smul_eq_mul, mul_one] at hmap
          exact (mul_eq_zero.mp hmap).resolve_right (pow_ne_zero _ (by norm_num))
        · intro j _ hj0
          rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
          · exact absurd rfl hj0
          · by_cases hjlt : j'.1 < n
            · simp [massShellBasisVec, blockPair_apply, hjlt, verticalTangentLift_def]
            · have hne := zero_ne_natAdd_one (⟨j'.1 - n, by omega⟩ : Fin n)
              simp only [massShellBasisVec, Matrix.cons_val_succ, blockPair_apply, hjlt, dite_false,
                horizontalTangentLift_def, map_smul, b.symm_apply_apply, Pi.smul_apply,
                Pi.single_eq_of_ne hne, smul_eq_mul, mul_zero]
        · intro hn0; exact absurd hr hn0
      · by_cases hlt : r'.1 < n
        · let i₀ : Fin n := ⟨r'.1, hlt⟩
          have hconn : (∑ j ∈ s, c j • (massShellBasisVec hb hv_vel j).1).connVec = 0 := by
            rw [hc_coe]; rfl
          have hmap := congrArg (fun u ↦ b.symm u (Fin.natAdd 1 i₀)) hconn
          simp only [map_zero, Pi.zero_apply] at hmap
          rw [sum_smul_connVec, map_sum, Finset.sum_apply, Finset.sum_eq_single r'.succ] at hmap
          · simpa [massShellBasisVec, blockPair_apply, hlt, verticalTangentLift_def, i₀] using hmap
          · intro j _ hjr
            rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
            · simp [massShellBasisVec, horizontalTangentLift_def]
            · by_cases hjlt : j'.1 < n
              · have hji : (⟨j'.1, hjlt⟩ : Fin n) ≠ i₀ := fun h ↦
                  hjr (congrArg Fin.succ (by ext; simpa [i₀] using congrArg Fin.val h))
                have hne : Fin.natAdd 1 (⟨j'.1, hjlt⟩ : Fin n) ≠ Fin.natAdd 1 i₀ :=
                  fun h ↦ hji ((Fin.natAdd_injective n 1) h)
                simp only [massShellBasisVec, Matrix.cons_val_succ, blockPair_apply, hjlt,
                  dite_true,
                  verticalTangentLift_def, map_smul, b.symm_apply_apply, Pi.smul_apply,
                  Pi.single_eq_of_ne hne.symm, smul_eq_mul, mul_zero]
              · simp [massShellBasisVec, blockPair_apply, hjlt, horizontalTangentLift_def]
          · intro hnr; exact absurd hr hnr
        · let i₀ : Fin n := ⟨r'.1 - n, by omega⟩
          have hbase : (∑ j ∈ s, c j • (massShellBasisVec hb hv_vel j).1).baseVec = 0 := by
            rw [hc_coe]; rfl
          have hmap := congrArg (fun u ↦ b.symm u (Fin.natAdd 1 i₀)) hbase
          simp only [map_zero, Pi.zero_apply] at hmap
          rw [sum_smul_baseVec, map_sum, Finset.sum_apply, Finset.sum_eq_single r'.succ] at hmap
          · simpa [massShellBasisVec, blockPair_apply, hlt, horizontalTangentLift_def,
              i₀] using hmap
          · intro j _ hjr
            rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
            · have hne := zero_ne_natAdd_one i₀
              simp only [massShellBasisVec, Matrix.cons_val_zero, smul_baseVec,
                horizontalTangentLift_def, map_smul, b.symm_apply_apply, Pi.smul_apply,
                Pi.single_eq_of_ne hne.symm, smul_eq_mul, mul_zero]
            · by_cases hjlt : j'.1 < n
              · simp [massShellBasisVec, blockPair_apply, hjlt, verticalTangentLift_def]
              · have hji : (⟨j'.1 - n, by omega⟩ : Fin n) ≠ i₀ := fun h ↦ by
                  apply hjr; apply congrArg Fin.succ; ext
                  have := congrArg Fin.val h; dsimp [i₀] at this; omega
                have hne : Fin.natAdd 1 (⟨j'.1 - n, by omega⟩ : Fin n) ≠ Fin.natAdd 1 i₀ :=
                  fun h ↦ hji ((Fin.natAdd_injective n 1) h)
                simp only [massShellBasisVec, Matrix.cons_val_succ, blockPair_apply, hjlt,
                  dite_false,
                  horizontalTangentLift_def, map_smul, b.symm_apply_apply, Pi.smul_apply,
                  Pi.single_eq_of_ne hne.symm, smul_eq_mul, mul_zero]
          · intro hnr; exact absurd hr hnr)
    (by
      intro W _
      let B := massShellBasisVec hb hv_vel
      have hexp : ∀ u : TangentSpace I v.1.1,
          u = b.symm u 0 • b (Pi.single 0 1) +
            ∑ i : Fin n, b.symm u (Fin.natAdd 1 i) • b (Pi.single (Fin.natAdd 1 i) 1) := by
        intro u
        have hc : b.symm u = ∑ K : Fin (1 + n), b.symm u K • Pi.single K 1 := by
          ext K; simp [Finset.sum_apply, Pi.single_apply]
        calc u = b (b.symm u) := (b.apply_symm_apply u).symm
          _ = ∑ K : Fin (1 + n), b.symm u K • b (Pi.single K 1) := by
              conv_lhs => rw [hc]
              rw [map_sum]; refine Finset.sum_congr rfl fun K _ ↦ map_smul b _ _
          _ = _ := sum_fin_one_add _
      have hconn0 : b.symm W.1.connVec 0 = 0 := by
        have hcalc : g (massShellVal v).1 (massShellVal v).2 W.1.connVec =
            -m * b.symm W.1.connVec 0 := by
          change g v.1.1 v.1.2 W.1.connVec = _
          conv_lhs => rw [hv_vel, hexp W.1.connVec]
          simp only [map_smul, smul_apply, map_add, map_sum, smul_eq_mul, hb.1,
            minkowskiMetricMatrix_def, Matrix.diagonal_apply, ite_true, minkowskiSign_zero]
          have hsp0 : (∑ i : Fin n, b.symm W.1.connVec (Fin.natAdd 1 i) *
              (m * if (0 : Fin (1 + n)) = Fin.natAdd 1 i then (-1 : ℝ) else 0)) = 0 := by
            apply Finset.sum_eq_zero; intro i _
            have hne := zero_ne_natAdd_one i
            simp only [hne, ↓reduceIte, mul_zero]
          rw [hsp0, add_zero]
          ring
        have hW_tan : g (massShellVal v).1 (massShellVal v).2 W.1.connVec = 0 := W.2
        have h0 : -m * b.symm W.1.connVec 0 = 0 := hcalc.symm.trans hW_tan
        rcases mul_eq_zero.mp h0 with hm0 | h2
        · exact absurd (neg_eq_zero.mp hm0) hm.ne'
        · exact h2
      let rhs : massShellTangentSubmodule g v.1 :=
        (b.symm W.1.baseVec 0 * (-1 : ℝ) ^ (n + 1)) • B 0 +
        (∑ i : Fin n, b.symm W.1.connVec (Fin.natAdd 1 i) • B (Fin.succ ⟨i.1, by omega⟩)) +
        (∑ i : Fin n,
          b.symm W.1.baseVec (Fin.natAdd 1 i) • B (Fin.succ ⟨n + i.1, by omega⟩))
      have hW_eq : W = rhs := by
        apply Subtype.ext
        apply doubleTangentVec_ext
        · change W.1.baseVec = subBaseLM v.1 rhs
          dsimp only [rhs]
          rw [map_add, map_add, map_smul, map_sum, map_sum]
          have h1 : (b.symm W.1.baseVec 0 * (-1 : ℝ) ^ (n + 1)) • subBaseLM v.1 (B 0) =
              b.symm W.1.baseVec 0 • b (Pi.single 0 1) := by
            change (b.symm W.1.baseVec 0 * (-1 : ℝ) ^ (n + 1)) • (B 0).1.baseVec = _
            simp only [B, massShellBasisVec, Matrix.cons_val_zero, smul_baseVec,
              horizontalTangentLift_def, smul_smul]
            have hsq : (-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ (n + 1) = 1 := by
              rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
            rw [mul_assoc, hsq, mul_one]
          have h2 : (∑ i : Fin n,
              subBaseLM v.1
                (b.symm W.1.connVec (Fin.natAdd 1 i) • B (Fin.succ ⟨i.1, by omega⟩))) = 0 := by
            apply Finset.sum_eq_zero; intro i _
            rw [map_smul]
            change _ • (B (Fin.succ ⟨i.1, by omega⟩)).1.baseVec = 0
            simp [B, massShellBasisVec, blockPair_apply, i.2, verticalTangentLift_def]
          have h3 : (∑ i : Fin n,
              subBaseLM v.1
                (b.symm W.1.baseVec (Fin.natAdd 1 i) • B (Fin.succ ⟨n + i.1, by omega⟩))) =
              ∑ i : Fin n,
                b.symm W.1.baseVec (Fin.natAdd 1 i) • b (Pi.single (Fin.natAdd 1 i) 1) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [map_smul]
            change _ • (B (Fin.succ ⟨n + i.1, by omega⟩)).1.baseVec = _
            have hnot : ¬ (n + i.1 < n) := by omega
            simp [B, massShellBasisVec, blockPair_apply, hnot, horizontalTangentLift_def]
          rw [h1, h2, h3, add_zero, ← hexp W.1.baseVec]
        · change W.1.connVec = subConnLM v.1 rhs
          dsimp only [rhs]
          rw [map_add, map_add, map_smul, map_sum, map_sum]
          have h1 : (b.symm W.1.baseVec 0 * (-1 : ℝ) ^ (n + 1)) • subConnLM v.1 (B 0) = 0 := by
            change _ • (B 0).1.connVec = 0
            simp [B, massShellBasisVec, horizontalTangentLift_def]
          have h2 : (∑ i : Fin n,
              subConnLM v.1
                (b.symm W.1.connVec (Fin.natAdd 1 i) • B (Fin.succ ⟨i.1, by omega⟩))) =
              ∑ i : Fin n,
                b.symm W.1.connVec (Fin.natAdd 1 i) • b (Pi.single (Fin.natAdd 1 i) 1) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [map_smul]
            change _ • (B (Fin.succ ⟨i.1, by omega⟩)).1.connVec = _
            simp [B, massShellBasisVec, blockPair_apply, i.2, verticalTangentLift_def]
          have h3 : (∑ i : Fin n,
              subConnLM v.1
                (b.symm W.1.baseVec (Fin.natAdd 1 i) • B (Fin.succ ⟨n + i.1, by omega⟩))) = 0 := by
            apply Finset.sum_eq_zero; intro i _
            rw [map_smul]
            change _ • (B (Fin.succ ⟨n + i.1, by omega⟩)).1.connVec = 0
            have hnot : ¬ (n + i.1 < n) := by omega
            simp [B, massShellBasisVec, blockPair_apply, hnot, horizontalTangentLift_def]
          rw [h1, h2, h3, zero_add, add_zero]
          conv_lhs => rw [hexp W.1.connVec, hconn0, zero_smul, zero_add]
      rw [hW_eq]
      refine Submodule.add_mem _
        (Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
          (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
            (Submodule.subset_span ⟨Fin.succ ⟨i.1, by omega⟩, rfl⟩)))
        (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
          (Submodule.subset_span ⟨Fin.succ ⟨n + i.1, by omega⟩, rfl⟩)))

/-- `massShellSasakiOrthonormalBasis` is Lorentz-orthonormal (`(-1, +1, ..., +1)`) for the
restricted Sasaki metric on `T_v U^m M`. -/
theorem sasakiMetric_massShellSasakiOrthonormalBasis {m : ℝ} (hm : 0 < m)
    {v : MassShellBundle τ_or m}
    {b : (Fin (1 + n) → ℝ) ≃ₗ[ℝ] TangentSpace I v.1.1}
    (hb : IsOrthochronousFrame τ_or n v.1.1 b)
    (hv_vel : v.1.2 = m • b (Pi.single 0 1))
    (r s : Fin (2 * n + 1)) :
    sasakiMetric g v.1.1 (massShellSasakiOrthonormalBasis hm hb hv_vel r).1
        (massShellSasakiOrthonormalBasis hm hb hv_vel s).1 =
      if r = s then (if r.1 = 0 then -1 else 1) else 0 := by
  simp only [massShellSasakiOrthonormalBasis, Module.Basis.coe_mk, massShellBasisVec]
  rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r', rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ s with rfl | ⟨s', rfl⟩
  · simp only [Matrix.cons_val_zero, Fin.val_zero, ite_true, sasakiMetric_def,
      smul_baseVec, smul_connVec, horizontalTangentLift_def, smul_zero, map_zero,
      add_zero, map_smul, smul_apply, smul_eq_mul, hb.1, minkowskiMetricMatrix_def,
      Matrix.diagonal_apply, minkowskiSign_zero]
    have hsq : (-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ (n + 1) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    linarith
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_succ, (Fin.succ_ne_zero s').symm, ite_false]
    by_cases hs : s'.1 < n
    · simp only [blockPair_apply, hs, dite_true, sasakiMetric_def, horizontalTangentLift_def,
        verticalTangentLift_def,
        smul_baseVec, smul_connVec, smul_zero, map_zero, zero_apply, add_zero]
    · have hne := zero_ne_natAdd_one (⟨s'.1 - n, by omega⟩ : Fin n)
      simp only [blockPair_apply, hs, dite_false, sasakiMetric_def, horizontalTangentLift_def,
        smul_baseVec, smul_connVec, smul_zero, map_zero, add_zero,
        map_smul, smul_apply, smul_eq_mul, hb.1, minkowskiMetricMatrix_def,
        Matrix.diagonal_apply, hne, ↓reduceIte, mul_zero]
  · simp only [Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.succ_ne_zero, ite_false]
    by_cases hr : r'.1 < n
    · simp only [blockPair_apply, hr, dite_true, sasakiMetric_def, horizontalTangentLift_def,
        verticalTangentLift_def,
        smul_baseVec, smul_connVec, smul_zero, map_zero, zero_apply, add_zero]
    · have hne := (zero_ne_natAdd_one (⟨r'.1 - n, by omega⟩ : Fin n)).symm
      simp only [blockPair_apply, hr, dite_false, sasakiMetric_def, horizontalTangentLift_def,
        smul_baseVec, smul_connVec, smul_zero, map_zero, add_zero,
        map_smul, smul_eq_mul, hb.1, minkowskiMetricMatrix_def,
        Matrix.diagonal_apply, hne, ↓reduceIte, mul_zero]
  · simp only [Matrix.cons_val_succ, Fin.succ_inj, Fin.val_succ, Nat.succ_ne_zero, ite_false]
    by_cases hr : r'.1 < n <;> by_cases hs : s'.1 < n
    · simp only [blockPair_apply, hr, hs, dite_true, sasakiMetric_def, verticalTangentLift_def,
        map_zero, zero_add, hb.1, minkowskiMetricMatrix_def,
        Matrix.diagonal_apply, minkowskiSign_natAdd]
      by_cases hrs : r' = s'
      · subst hrs; simp
      · have hne_val : r'.1 ≠ s'.1 := Fin.val_ne_of_ne hrs
        simp [hrs, hne_val]
    · have hrs : r' ≠ s' := fun h ↦ hs (h ▸ hr)
      simp only [blockPair_apply, hr, hs, hrs, dite_true, dite_false, ite_false, sasakiMetric_def,
        verticalTangentLift_def, horizontalTangentLift_def, map_zero, zero_apply, add_zero]
    · have hrs : r' ≠ s' := fun h ↦ hr (h ▸ hs)
      simp only [blockPair_apply, hr, hs, hrs, dite_true, dite_false, ite_false, sasakiMetric_def,
        verticalTangentLift_def, horizontalTangentLift_def, map_zero, zero_apply, add_zero]
    · simp only [blockPair_apply, hr, hs, dite_false, sasakiMetric_def, horizontalTangentLift_def,
        map_zero, add_zero, hb.1, minkowskiMetricMatrix_def,
        Matrix.diagonal_apply, minkowskiSign_natAdd]
      by_cases hrs : r' = s'
      · subst hrs; simp
      · have hne_val : r'.1 ≠ s'.1 := Fin.val_ne_of_ne hrs
        have hne_sub : r'.1 - n ≠ s'.1 - n := by omega
        simp [hrs, hne_sub]

/-- **Proposition 11 (`massShellVolumeFormField` evaluates to `1` on
`massShellSasakiOrthonormalBasis`)**. -/
theorem massShellVolumeFormField_apply_orthonormalBasis {m : ℝ} (hm : 0 < m)
    {v : MassShellBundle τ_or m}
    {b : (Fin (1 + n) → ℝ) ≃ₗ[ℝ] TangentSpace I v.1.1}
    (hb : IsOrthochronousFrame τ_or n v.1.1 b)
    (hv_vel : v.1.2 = m • b (Pi.single 0 1)) :
    massShellVolumeFormField g τ_or m v (massShellSasakiOrthonormalBasis hm hb hv_vel) = 1 := by
  let e0 : DoubleTangentVec (I := I) v.1.1 :=
    (-1 : ℝ) ^ (n + 1) • horizontalTangentLift (b (Pi.single 0 1))
  let V_sp : Fin n → DoubleTangentVec (I := I) v.1.1 :=
    fun i ↦ verticalTangentLift (b (Pi.single (Fin.natAdd 1 i) 1))
  let H_sp : Fin n → DoubleTangentVec (I := I) v.1.1 :=
    fun i ↦ horizontalTangentLift (b (Pi.single (Fin.natAdd 1 i) 1))
  have hcoe : ((massShellTangentSubmodule g v.1).subtype ∘
        ⇑(massShellSasakiOrthonormalBasis hm hb hv_vel)) =
      Matrix.vecCons e0 (blockPair V_sp H_sp) := by
    ext r : 1
    simp only [Function.comp_apply, massShellSasakiOrthonormalBasis, Module.Basis.coe_mk,
      massShellBasisVec]
    rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r', rfl⟩
    · rfl
    · simp only [Matrix.cons_val_succ, blockPair_apply]
      split_ifs <;> rfl
  change massShellVolumeForm g m v.1
    ((massShellTangentSubmodule g v.1).subtype ∘
      ⇑(massShellSasakiOrthonormalBasis hm hb hv_vel)) = 1
  rw [hcoe, massShellVolumeForm_def, smul_apply, smul_eq_mul, wedgeOne_apply, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_mul, Matrix.cons_val_zero, Fin.removeNth_zero,
    Matrix.cons_val_succ]
  have hα_e0 : tautologicalOneForm g v.1 (fun _ ↦ e0) = -m * (-1 : ℝ) ^ (n + 1) := by
    change g v.1.1 v.1.2 e0.baseVec = -m * (-1 : ℝ) ^ (n + 1)
    simp only [hv_vel, e0, smul_baseVec, horizontalTangentLift_def, map_smul,
      smul_apply, smul_eq_mul, hb.1, minkowskiMetricMatrix_def,
      Matrix.diagonal_apply, ite_true, minkowskiSign_zero]
    ring
  have htail0 :
      (∑ k : Fin (2 * n),
        (-1 : ℝ) ^ (k.succ : ℕ) *
          tautologicalOneForm g v.1 (fun _ ↦ blockPair V_sp H_sp k) *
          symplecticPowForm g v.1.1 n
            (Fin.removeNth k.succ (Matrix.vecCons e0 (blockPair V_sp H_sp)))) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    have hα0 : tautologicalOneForm g v.1 (fun _ ↦ blockPair V_sp H_sp k) = 0 := by
      change g v.1.1 v.1.2 (blockPair V_sp H_sp k).baseVec = 0
      by_cases hk : k.1 < n
      · simp only [blockPair_apply, hk, dite_true, V_sp, verticalTangentLift_def, map_zero]
      · have hne := zero_ne_natAdd_one (⟨k.1 - n, by omega⟩ : Fin n)
        simp only [hv_vel, blockPair_apply, hk, dite_false, H_sp, horizontalTangentLift_def,
          map_smul,
          smul_apply, smul_eq_mul, hb.1, minkowskiMetricMatrix_def,
          Matrix.diagonal_apply, hne, ↓reduceIte, mul_zero]
    rw [hα0, mul_zero, zero_mul]
  have hpow_blk :
      symplecticPowForm g v.1.1 n (blockPair V_sp H_sp) =
        (-1 : ℝ) ^ (Nat.choose n 2) * (Nat.factorial n : ℝ) := by
    rw [alternating_blockPair_eq, symplecticPowForm_interleavePair_darboux]
    · intro i j
      simp only [V_sp, canonicalSymplecticForm_def, verticalTangentLift_def, map_zero, sub_self]
    · intro i j
      simp only [H_sp, canonicalSymplecticForm_def, horizontalTangentLift_def, map_zero,
        zero_apply, sub_self]
    · intro i j
      simp only [V_sp, H_sp, canonicalSymplecticForm_def, verticalTangentLift_def,
        horizontalTangentLift_def,
        map_zero, sub_zero, hb.1, minkowskiMetricMatrix_def,
        Matrix.diagonal_apply, minkowskiSign_natAdd]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : Fin.natAdd 1 i ≠ Fin.natAdd 1 j :=
          fun h ↦ hij ((Fin.natAdd_injective n 1) h)
        simp [hij, hne]
  have htail_id : Fin.tail (Matrix.vecCons e0 (blockPair V_sp H_sp)) = blockPair V_sp H_sp := rfl
  rw [htail_id, htail0, add_zero, hα_e0, hpow_blk]
  simp only [massShellVolumeConst_def]
  have hchoose : Nat.choose (1 + n) 2 = Nat.choose n 2 + n := by
    rw [Nat.add_comm 1 n, Nat.choose_succ_succ' n 1, Nat.choose_one_right, Nat.add_comm]
  have hfac_ne : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hm_ne : m ≠ 0 := hm.ne'
  have hprod_ne : (Nat.factorial n : ℝ) * m ≠ 0 := mul_ne_zero hfac_ne hm_ne
  have hsign :
      (-1 : ℝ) ^ Nat.choose (1 + n) 2 * (-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ Nat.choose n 2 = -1 := by
    rw [hchoose, pow_add _ n 1, pow_one, mul_assoc]
    have h1 : (-1 : ℝ) ^ n * (-1 : ℝ) * (-1 : ℝ) ^ Nat.choose n 2 =
        -((-1 : ℝ) ^ (Nat.choose n 2 + n)) := by
      rw [pow_add]; ring
    rw [h1]
    have hsq : (-1 : ℝ) ^ (Nat.choose n 2 + n) * (-1 : ℝ) ^ (Nat.choose n 2 + n) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    linarith
  calc ((-1 : ℝ) ^ Nat.choose (1 + n) 2 / ((Nat.factorial n : ℝ) * m)) *
        ((-m * (-1 : ℝ) ^ (n + 1)) * ((-1 : ℝ) ^ Nat.choose n 2 * (Nat.factorial n : ℝ)))
      = -((-1 : ℝ) ^ Nat.choose (1 + n) 2 * (-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ Nat.choose n 2) *
          (((Nat.factorial n : ℝ) * m) / ((Nat.factorial n : ℝ) * m)) := by ring
    _ = 1 := by rw [hsign, neg_neg, div_self hprod_ne, mul_one]

/-- **Genuine Mass-Shell Metric Volume Theorem (`Proposition 11`, `main.tex:629, 633`)**:
`massShellVolumeFormField g τ_or m v = c_m α_m ∧ (dα_m)^n` equals the determinant
`(massShellSasakiOrthonormalBasis hm hb hv_vel).det` of the restricted Sasaki-orthonormal basis on
`T_v U^m M`. -/
theorem massShellVolumeFormField_eq_det {m : ℝ} (hm : 0 < m)
    {v : MassShellBundle τ_or m}
    {b : (Fin (1 + n) → ℝ) ≃ₗ[ℝ] TangentSpace I v.1.1}
    (hb : IsOrthochronousFrame τ_or n v.1.1 b)
    (hv_vel : v.1.2 = m • b (Pi.single 0 1)) :
    massShellVolumeFormField g τ_or m v =
      (massShellSasakiOrthonormalBasis hm hb hv_vel).det := by
  have heq := (massShellVolumeFormField (n := n) g τ_or m v).eq_smul_basis_det
    (massShellSasakiOrthonormalBasis hm hb hv_vel)
  rwa [massShellVolumeFormField_apply_orthonormalBasis hm hb hv_vel, one_smul] at heq

variable [FiniteDimensional ℝ E]

/-- Every point `v ∈ U^m M` (`m > 0`) on a time-oriented Lorentzian manifold admits an
orthochronous Lorentzian frame `b` at `v.1.1` with `v.1.2 = m • b(e_0)` (obtained by applying a
pure Lorentz boost to `canonicalOrthochronousFrame`), so `massShellVolumeFormField g τ_or m v` is
everywhere the determinant of a Sasaki-orthonormal basis on `T_v U^m M`. -/
theorem exists_massShellSasakiOrthonormalBasis
    (hg : IsLorentzianMetric n g) {m : ℝ} (hm : 0 < m)
    (v : MassShellBundle τ_or m) :
    ∃ B : Module.Basis (Fin (2 * n + 1)) ℝ (massShellTangentSubmodule g v.1),
      (∀ r s : Fin (2 * n + 1),
        sasakiMetric g v.1.1 (B r).1 (B s).1 =
          if r = s then (if r.1 = 0 then -1 else 1) else 0) ∧
      massShellVolumeFormField g τ_or m v = B.det := by
  let x := v.1.1
  let b₀ := canonicalOrthochronousFrame hg τ_or x
  have hb₀ : IsOrthochronousFrame τ_or n x b₀ := isOrthochronousFrame_canonical hg τ_or x
  let vf : MassShellFiber τ_or m x := ⟨v.1.2, v.2⟩
  let w : Fin n → ℝ := (massShellCoordHomeomorph hg hb₀ hm).symm vf
  let A := pureBoostRestricted n (m⁻¹ • w)
  let b : (Fin (1 + n) → ℝ) ≃ₗ[ℝ] TangentSpace I x :=
    (Matrix.GeneralLinearGroup.toLin A.1).toLinearEquiv.trans b₀
  have hA_prop := (mem_restrictedLorentzGroup_iff n A.1).mp A.2
  have hA_orth := (mem_lorentzGroup_iff n A.1).mp hA_prop.1
  have hmv : ∀ (M_mat : Matrix (Fin (1 + n)) (Fin (1 + n)) ℝ) (L K : Fin (1 + n)),
      (M_mat *ᵥ Pi.single L 1) K = M_mat K L := by
    intro M_mat L K
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hb_orth : ∀ I₁ J₁ : Fin (1 + n),
      g x (b (Pi.single I₁ 1)) (b (Pi.single J₁ 1)) = minkowskiMetricMatrix n I₁ J₁ := by
    intro I₁ J₁
    change g x (b₀ (A.1.val *ᵥ Pi.single I₁ 1)) (b₀ (A.1.val *ᵥ Pi.single J₁ 1)) = _
    rw [g_orthochronousFrame_sum hb₀]
    have hij := congrFun (congrFun hA_orth I₁) J₁
    simp only [hmv]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, minkowskiMetricMatrix_def,
      Matrix.diagonal_apply] at hij ⊢
    rw [← hij]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    rw [Finset.sum_eq_single K]
    · simp only [ite_true]; ring
    · intro L _ hLK; simp [hLK]
    · intro h; exact absurd (Finset.mem_univ K) h
  have hv_vel : v.1.2 = m • b (Pi.single 0 1) := by
    have hv_eq : v.1.2 = b₀ (prependCoord (massShellTimeCoord m w) w) := by
      have happ := congrArg Subtype.val
        ((massShellCoordHomeomorph hg hb₀ hm).apply_symm_apply vf)
      rw [massShellCoordHomeomorph_apply_coe] at happ
      exact happ.symm
    change v.1.2 = m • b₀ (pureBoostMatrix n (m⁻¹ • w) *ᵥ Pi.single 0 1)
    rw [← map_smul, hv_eq]
    congr 1
    have hγ_scale : m * massShellTimeCoord 1 (m⁻¹ • w) = massShellTimeCoord m w := by
      refine (sq_eq_sq₀ (mul_nonneg hm.le (massShellTimeCoord_pos zero_lt_one _).le)
        (massShellTimeCoord_pos hm w).le).mp ?_
      rw [mul_pow, massShellTimeCoord_sq, massShellTimeCoord_sq, mul_add, one_pow, mul_one,
        Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      have hm_ne : m ≠ 0 := hm.ne'
      field_simp [hm_ne]
    ext ⟨_ | i, hi⟩
    · have h0 : (⟨0, hi⟩ : Fin (1 + n)) = 0 := rfl
      rw [h0, Pi.smul_apply, smul_eq_mul, hmv, prependCoord_zero, pureBoostMatrix_zero_zero,
        hγ_scale]
    · have hK : (⟨i + 1, hi⟩ : Fin (1 + n)) = Fin.natAdd 1 ⟨i, by omega⟩ :=
        Fin.ext (Nat.add_comm i 1)
      rw [hK, Pi.smul_apply, smul_eq_mul, hmv, prependCoord_natAdd, pureBoostMatrix_natAdd_zero]
      simp only [Pi.smul_apply, smul_eq_mul]
      have hm_ne : m ≠ 0 := hm.ne'
      field_simp [hm_ne]
  have hb_fut : IsFutureTimelikeVector τ_or x (b (Pi.single 0 1)) := by
    have heq0 : b (Pi.single 0 1) = m⁻¹ • v.1.2 := by
      rw [hv_vel, smul_smul, inv_mul_cancel₀ hm.ne', one_smul]
    rw [heq0]
    exact v.2.2.smul (inv_pos.mpr hm)
  have hb : IsOrthochronousFrame τ_or n x b := ⟨hb_orth, hb_fut⟩
  exact ⟨massShellSasakiOrthonormalBasis hm hb hv_vel,
    sasakiMetric_massShellSasakiOrthonormalBasis hm hb hv_vel,
    massShellVolumeFormField_eq_det hm hb hv_vel⟩

/-- **Corollary 12 & Eq. (13) (`vol_m ≠ 0`, `ω_m ≠ 0`, `ω_m = -m² c_m (dα_m)^n`,
`L_m ⌟ ω_m = 0`, `dα_m`, `𝓛_{L_m} α_m = 0`, `d(vol_m) = 0`, `𝓛_{L_m} vol_m = 0`, `dω_m = 0`,
`𝓛_{L_m} ω_m = 0`, and `d(F ω_m) = L_m(F) vol_m`, `main.tex:667–718`)**:
Unconditional local chart theorem on `U^m M` proved with Mathlib's Fréchet exterior derivative
`extDeriv` and Lie derivative `lieDerivForm` (zero uninterpreted operators or axiom binders). -/
theorem cartan_massShellForm_conservation [I.Boundaryless]
    (hg : IsLorentzianMetric n g) (τ_or : TimeOrientation g)
    {m : ℝ} (hm : 0 < m) (x₀ : M) :
    ∃ (U_z : Set E) (ι_m : E × (Fin n → ℝ) → E × E)
      (L_m : E × (Fin n → ℝ) → E × (Fin n → ℝ)),
      IsOpen U_z ∧ extChartAt I x₀ x₀ ∈ U_z ∧ U_z ⊆ (extChartAt I x₀).target ∧
      ContDiffOn ℝ ∞ ι_m (U_z ×ˢ Set.univ) ∧
      ContDiffOn ℝ ∞ L_m (U_z ×ˢ Set.univ) ∧
      Set.InjOn ι_m (U_z ×ˢ Set.univ) ∧
      (∀ z ∈ U_z, ∀ w : Fin n → ℝ,
        (ι_m (z, w)).1 = z ∧
        g.chartMetric x₀ z (ι_m (z, w)).2 (ι_m (z, w)).2 = -(m ^ 2) ∧
        IsFutureTimelikeVector τ_or ((extChartAt I x₀).symm z)
          ((trivializationAt E (TangentSpace I) x₀).symmL ℝ
            ((extChartAt I x₀).symm z) (ι_m (z, w)).2) ∧
        Function.Injective (fderiv ℝ ι_m (z, w)) ∧
        fderiv ℝ ι_m (z, w) (L_m (z, w)) =
          ((ι_m (z, w)).2,
            -chartChristoffelMap g x₀ z (ι_m (z, w)).2 (ι_m (z, w)).2)) ∧
      (let α_m : E × (Fin n → ℝ) → (E × (Fin n → ℝ)) [⋀^Fin 1]→L[ℝ] ℝ :=
          fun q ↦ (chartTautologicalOneForm g x₀ (ι_m q)).compContinuousLinearMap (fderiv ℝ ι_m q)
        let dα_m : E × (Fin n → ℝ) → (E × (Fin n → ℝ)) [⋀^Fin 2]→L[ℝ] ℝ :=
          fun q ↦ (chartSymplecticTwoForm g x₀ (ι_m q)).compContinuousLinearMap (fderiv ℝ ι_m q)
        let vol_m : E × (Fin n → ℝ) → (E × (Fin n → ℝ)) [⋀^Fin (1 + 2 * n)]→L[ℝ] ℝ :=
          fun q ↦ massShellVolumeConst n m • (α_m q).wedge ((dα_m q).wedgePow n)
        let vol_m' : E × (Fin n → ℝ) → (E × (Fin n → ℝ)) [⋀^Fin (2 * n + 1)]→L[ℝ] ℝ :=
          fun q ↦ reindexForm (finCongr (Nat.add_comm 1 (2 * n))) (vol_m q)
        let η_m : E × (Fin n → ℝ) → (E × (Fin n → ℝ)) [⋀^Fin (2 * n)]→L[ℝ] ℝ :=
          interiorForm L_m vol_m'
        ∀ q ∈ U_z ×ˢ (Set.univ : Set (Fin n → ℝ)),
          vol_m' q ≠ 0 ∧
          η_m q ≠ 0 ∧
          η_m q = (-(m ^ 2) * massShellVolumeConst n m) • (dα_m q).wedgePow n ∧
          (∀ (i : Fin (2 * n)) (v : Fin (2 * n) → E × (Fin n → ℝ)),
            v i = L_m q → η_m q v = 0) ∧
          extDeriv α_m q = dα_m q ∧
          lieDerivForm L_m α_m q = 0 ∧
          extDeriv vol_m' q = 0 ∧
          lieDerivForm L_m vol_m' q = 0 ∧
          extDeriv η_m q = 0 ∧
          lieDerivForm L_m η_m q = 0 ∧
          ∀ (F : E × (Fin n → ℝ) → ℝ), DifferentiableAt ℝ F q →
            extDeriv (fun p ↦ F p • η_m p) q =
              (fderiv ℝ F q (L_m q)) • vol_m' q) :=
  exists_local_massShell_cartan_conservation hg τ_or hm x₀

end SasakiMetricDeterminants

/-! ### 5. Bundle Disintegration, Geodesic Flow-Tube Stokes & Fokker–Planck Conservation -/

/-- **Proposition 11 (`main.tex:624–640`, general measure disintegration)**:
Given a base measure `μ_M` and a measurable family of fiber measures `σ : α → Measure β`, the
bundle Lebesgue integral against `μ_M.bind (fun x ↦ (σ x).map (Prod.mk x))` equals the iterated
integral `∫⁻ x, (∫⁻ v, f (x, v) ∂(σ x)) ∂μ_M`. -/
theorem massShellFiberDisintegration
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ_M : Measure α) (σ : α → Measure β)
    (hσ_meas : Measurable fun x ↦ (σ x).map fun v ↦ (x, v))
    (f : α × β → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ p, f p ∂(μ_M.bind fun x ↦ (σ x).map fun v ↦ (x, v)) =
      ∫⁻ x, ∫⁻ v, f (x, v) ∂(σ x) ∂μ_M := by
  rw [Measure.lintegral_bind hσ_meas.aemeasurable hf.aemeasurable]
  refine lintegral_congr fun x ↦ lintegral_map hf measurable_prodMk_left

/-- Canonical embedding of a fiber point `v ∈ U^m_x M` into the mass-shell bundle `U^m M`. -/
@[expose] def massShellFiberToBundle {m : ℝ} (x : M) (v : MassShellFiber τ_or m x) :
    MassShellBundle τ_or m :=
  ⟨⟨x, v.1⟩, v.2⟩

/-- Canonical comap measurable space on `MassShellBundle τ_or m` induced by `(p.1.1, p.1.2)`. -/
scoped instance instMeasurableSpaceMassShellBundle
    (τ_or : TimeOrientation g) (m : ℝ) [MeasurableSpace M] [MeasurableSpace E] :
    MeasurableSpace (MassShellBundle τ_or m) :=
  MeasurableSpace.comap
    (fun p : MassShellBundle τ_or m ↦ ((massShellVal p).1, tangentToModel (massShellVal p).2))
    inferInstance

/-- `massShellFiberToBundle x` is automatically measurable for `instMeasurableSpaceMassShellBundle`
and `instMeasurableSpaceMassShellFiber`. -/
theorem measurable_massShellFiberToBundle
    [MeasurableSpace M] [MeasurableSpace E] {m : ℝ} (x : M) :
    Measurable (massShellFiberToBundle (τ_or := τ_or) (m := m) x) := by
  have hm_val : Measurable (fun v : MassShellFiber τ_or m x ↦ tangentToModel v.1) :=
    fun s hs ↦ ⟨s, hs, rfl⟩
  rw [measurable_iff_comap_le]
  dsimp only [instMeasurableSpaceMassShellBundle]
  rw [MeasurableSpace.comap_comp]
  exact (measurable_const.prodMk hm_val).comap_le

/-- **Proposition 11 (`main.tex:624–640`, mass-shell bundle Lebesgue disintegration,
line 637)**:
For a base measure `μ_M` on `M` and fiber measures `σ_x` on `MassShellFiber τ_or m x`, integration
of `f : U^m M → ℝ≥0∞` against `μ_M.bind (fun x ↦ (σ_x x).map (massShellFiberToBundle x))` equals
the iterated integral `∫⁻ x, ∫⁻ v, f (massShellFiberToBundle x v) ∂(σ_x x) ∂μ_M`. -/
theorem massShellBundle_fiberDisintegration
    {m : ℝ} [MeasurableSpace M] [MeasurableSpace E]
    (μ_M : Measure M) (σ_x : ∀ x : M, Measure (MassShellFiber τ_or m x))
    (hσ_meas : Measurable fun x : M ↦ (σ_x x).map (massShellFiberToBundle x))
    (f : MassShellBundle τ_or m → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ p : MassShellBundle τ_or m, f p
        ∂(μ_M.bind fun x : M ↦ (σ_x x).map (massShellFiberToBundle x)) =
      ∫⁻ x : M, ∫⁻ v : MassShellFiber τ_or m x,
        f (massShellFiberToBundle x v) ∂(σ_x x) ∂μ_M := by
  rw [Measure.lintegral_bind hσ_meas.aemeasurable hf.aemeasurable]
  exact lintegral_congr fun x ↦ lintegral_map hf (measurable_massShellFiberToBundle x)

private theorem integral_bind_nonneg_real
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (κ : α → Measure β) (hκ : Measurable κ)
    {g_fn : β → ℝ} (hg_nn : ∀ b, 0 ≤ g_fn b) (hg_meas : Measurable g_fn)
    (hg_int : Integrable g_fn (μ.bind κ)) :
    (∫ b, g_fn b ∂(μ.bind κ) = ∫ a, ∫ b, g_fn b ∂(κ a) ∂μ) ∧
      Integrable (fun a ↦ ∫ b, g_fn b ∂(κ a)) μ ∧
      (∀ᵐ a ∂μ, Integrable g_fn (κ a)) := by
  have hof_meas : Measurable fun b ↦ ENNReal.ofReal (g_fn b) :=
    ENNReal.measurable_ofReal.comp hg_meas
  let G : α → ℝ≥0∞ := fun a ↦ ∫⁻ b, ENNReal.ofReal (g_fn b) ∂(κ a)
  have hG_meas : Measurable G := (Measure.measurable_lintegral hof_meas).comp hκ
  have hen : ∀ b, ENNReal.ofReal (g_fn b) = ‖g_fn b‖ₑ :=
    fun b ↦ (Real.eNorm_eq_ofReal (hg_nn b)).symm
  have hlin_bind : ∫⁻ a, G a ∂μ = ∫⁻ b, ‖g_fn b‖ₑ ∂(μ.bind κ) := by
    rw [← Measure.lintegral_bind hκ.aemeasurable hof_meas.aemeasurable]
    exact lintegral_congr hen
  have hlin_lt : ∫⁻ a, G a ∂μ < ⊤ := hlin_bind.trans_lt hg_int.2
  have hae_lt : ∀ᵐ a ∂μ, G a < ⊤ := ae_lt_top hG_meas hlin_lt.ne
  have hG_toReal : ∀ a, ∫ b, g_fn b ∂(κ a) = (G a).toReal := fun a ↦
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hg_nn) hg_meas.aestronglyMeasurable
  refine ⟨?_, ?_, ?_⟩
  · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hg_nn)
      hg_meas.aestronglyMeasurable, Measure.lintegral_bind hκ.aemeasurable hof_meas.aemeasurable]
    change (∫⁻ a, G a ∂μ).toReal = ∫ a, ∫ b, g_fn b ∂(κ a) ∂μ
    rw [← integral_toReal hG_meas.aemeasurable hae_lt]
    exact integral_congr_ae (Eventually.of_forall fun a ↦ (hG_toReal a).symm)
  · simp_rw [hG_toReal]
    exact integrable_toReal_of_lintegral_ne_top hG_meas.aemeasurable hlin_lt.ne
  · filter_upwards [hae_lt] with a ha
    refine ⟨hg_meas.aestronglyMeasurable, ?_⟩
    change ∫⁻ b, ‖g_fn b‖ₑ ∂(κ a) < ⊤
    simpa [G, hen] using ha

/-- Real Bochner disintegration for `μ.bind κ`. -/
theorem integral_bind_real
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (κ : α → Measure β) (hκ : Measurable κ)
    {f : β → ℝ} (hf_meas : Measurable f) (hf_int : Integrable f (μ.bind κ)) :
    ∫ b, f b ∂(μ.bind κ) = ∫ a, ∫ b, f b ∂(κ a) ∂μ := by
  let f_pos : β → ℝ := fun b ↦ max (f b) 0
  let f_neg : β → ℝ := fun b ↦ max (-f b) 0
  have hpos_meas : Measurable f_pos := hf_meas.max measurable_const
  have hneg_meas : Measurable f_neg := hf_meas.neg.max measurable_const
  have hpos_int : Integrable f_pos (μ.bind κ) := hf_int.sup (integrable_zero _ _ _)
  have hneg_int : Integrable f_neg (μ.bind κ) := hf_int.neg.sup (integrable_zero _ _ _)
  obtain ⟨heq_pos, hint_pos_a, hae_pos⟩ :=
    integral_bind_nonneg_real μ κ hκ (fun _ ↦ le_max_right _ _) hpos_meas hpos_int
  obtain ⟨heq_neg, hint_neg_a, hae_neg⟩ :=
    integral_bind_nonneg_real μ κ hκ (fun _ ↦ le_max_right _ _) hneg_meas hneg_int
  have hf_split : ∀ b, f b = f_pos b - f_neg b := fun b ↦ by
    dsimp only [f_pos, f_neg]
    rcases le_total 0 (f b) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
  have hbind_sub :
      ∫ b, f b ∂(μ.bind κ) = ∫ b, f_pos b ∂(μ.bind κ) - ∫ b, f_neg b ∂(μ.bind κ) := by
    have hcongr : ∫ b, f b ∂(μ.bind κ) = ∫ b, (f_pos b - f_neg b) ∂(μ.bind κ) :=
      integral_congr_ae (Eventually.of_forall hf_split)
    rw [hcongr, integral_sub hpos_int hneg_int]
  rw [hbind_sub, heq_pos, heq_neg, ← integral_sub hint_pos_a hint_neg_a]
  refine integral_congr_ae ?_
  filter_upwards [hae_pos, hae_neg] with a hap han
  rw [← integral_sub hap han]
  exact integral_congr_ae (Eventually.of_forall fun b ↦ (hf_split b).symm)

/-- Average number of particle trajectories passing through a transverse hypersurface `S`:
`N(S) := m⁻¹ ∫_S f ω_m` for mass `m > 0` (Section 3.2, eq. on line 709). -/
@[expose] def avgParticleTrajectories {S : Type*} [MeasurableSpace S]
    (m : ℝ) (_hm : 0 < m) (μ_ω : Measure S) (f : S → ℝ) : ℝ :=
  m⁻¹ * ∫ s, f s ∂μ_ω

section DiffusionConservation

variable [FiniteDimensional ℝ E]

/-- Intrinsic mass-shell bundle measure `vol_m = σ^m_x ∧ μ_M` on `MassShellBundle τ_or m` formed
by binding a base measure `μ_M` on `M` with the intrinsic hyperbolic fiber measure
`massShellHyperbolicMeasure hg τ_or hm x` (`Proposition 11, main.tex:637`). -/
@[expose] def massShellBundleMeasure [MeasurableSpace M] [MeasurableSpace E] [BorelSpace E]
    (hg : IsLorentzianMetric n g) (τ_or : TimeOrientation g) {m : ℝ} (hm : 0 < m)
    (μ_M : Measure M) : Measure (MassShellBundle τ_or m) :=
  μ_M.bind fun x : M ↦ (massShellHyperbolicMeasure hg τ_or hm x).map (massShellFiberToBundle x)

/-- Whenever `(M, g, τ_or)` admits a jointly measurable orthochronous frame field `b`, the fiber
measure kernel `x ↦ (massShellHyperbolicMeasure hg τ_or hm x).map (massShellFiberToBundle x)` is
Giry-measurable. -/
theorem measurable_map_massShellHyperbolicMeasure
    [MeasurableSpace M] [MeasurableSpace E] [BorelSpace E]
    (hg : IsLorentzianMetric n g) {m : ℝ} (hm : 0 < m)
    (b : ∀ x : M, (Fin (1 + n) → ℝ) ≃ₗ[ℝ] TangentSpace I x)
    (hb : ∀ x : M, IsOrthochronousFrame τ_or n x (b x))
    (hb_meas : Measurable (fun p : M × (Fin n → ℝ) ↦
      (p.1, tangentToModel (b p.1 (prependCoord (massShellTimeCoord m p.2) p.2))))) :
    Measurable fun x : M ↦
      (massShellHyperbolicMeasure hg τ_or hm x).map (massShellFiberToBundle x) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  rcases hs with ⟨t, ht, rfl⟩
  have hcont_dens : Continuous (fun w : Fin n → ℝ ↦ m / massShellTimeCoord m w) :=
    continuous_const.div (contDiff_massShellTimeCoord hm).continuous
      fun w ↦ (massShellTimeCoord_pos hm w).ne'
  have hmeas_dens : Measurable (fun w : Fin n → ℝ ↦ ENNReal.ofReal (m / massShellTimeCoord m w)) :=
    ENNReal.continuous_ofReal.measurable.comp hcont_dens.measurable
  let projB : MassShellBundle τ_or m → M × E :=
    fun p ↦ ((massShellVal p).1, tangentToModel (massShellVal p).2)
  have heq : ∀ x : M,
      ((massShellHyperbolicMeasure hg τ_or hm x).map (massShellFiberToBundle x))
        (projB ⁻¹' t) =
      ∫⁻ w : Fin n → ℝ,
        t.indicator (fun _ ↦ (1 : ℝ≥0∞))
          (x, tangentToModel (b x (prependCoord (massShellTimeCoord m w) w))) *
          ENNReal.ofReal (m / massShellTimeCoord m w) ∂volume := by
    intro x
    let e_x := massShellCoordMeasurableEquiv hg (hb x) hm
    have hs_meas : MeasurableSet (projB ⁻¹' t) := ⟨t, ht, rfl⟩
    rw [massShellHyperbolicMeasure_eq_of_frame hg (hb x) hm, massShellHyperbolicMeasureOfFrame_def,
      Measure.map_apply (measurable_massShellFiberToBundle x) hs_meas,
      Measure.map_apply e_x.measurable ((measurable_massShellFiberToBundle x) hs_meas),
      withDensity_apply _ (e_x.measurable ((measurable_massShellFiberToBundle x) hs_meas)),
      ← lintegral_indicator (e_x.measurable ((measurable_massShellFiberToBundle x) hs_meas))]
    refine lintegral_congr fun w ↦ ?_
    by_cases hmem : (x, tangentToModel (b x (prependCoord (massShellTimeCoord m w) w))) ∈ t
    · have hw_in : w ∈ e_x ⁻¹' (massShellFiberToBundle x ⁻¹' (projB ⁻¹' t)) := hmem
      rw [Set.indicator_of_mem hw_in, Set.indicator_of_mem hmem, one_mul]
    · have hw_out : w ∉ e_x ⁻¹' (massShellFiberToBundle x ⁻¹' (projB ⁻¹' t)) := hmem
      rw [Set.indicator_of_notMem hw_out, Set.indicator_of_notMem hmem, zero_mul]
  change Measurable fun x : M ↦
    ((massShellHyperbolicMeasure hg τ_or hm x).map (massShellFiberToBundle x)) (projB ⁻¹' t)
  rw [funext heq]
  refine Measurable.lintegral_prod_right ?_
  exact ((measurable_one.indicator ht).comp hb_meas).mul (hmeas_dens.comp measurable_snd)

/-- **Proposition 11 (`main.tex:624–640`, real Bochner bundle disintegration,
`main.tex:637, 731`)**:
Bochner integral against `massShellBundleMeasure hg τ_or hm μ_M` disintegrates into the iterated
integral over `x ∈ M` and `v ∈ (U^m_x M, σ^m_x)`. -/
theorem integral_massShellBundle_fiberDisintegration
    [MeasurableSpace M] [MeasurableSpace E] [BorelSpace E]
    (hg : IsLorentzianMetric n g) {m : ℝ} (hm : 0 < m)
    (μ_M : Measure M)
    (hσ_meas : Measurable fun x : M ↦
      (massShellHyperbolicMeasure hg τ_or hm x).map (massShellFiberToBundle x))
    {φ : MassShellBundle τ_or m → ℝ}
    (hφ_meas : Measurable φ)
    (hφ_int : Integrable φ (massShellBundleMeasure hg τ_or hm μ_M)) :
    ∫ p : MassShellBundle τ_or m, φ p ∂(massShellBundleMeasure hg τ_or hm μ_M) =
      ∫ x : M, ∫ v : MassShellFiber τ_or m x,
        φ (massShellFiberToBundle x v) ∂(massShellHyperbolicMeasure hg τ_or hm x) ∂μ_M := by
  rw [massShellBundleMeasure, integral_bind_real μ_M _ hσ_meas hφ_meas hφ_int]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  exact MeasureTheory.integral_map (measurable_massShellFiberToBundle x).aemeasurable
    (hφ_meas.aestronglyMeasurable)

/-- Every point `x` of an oriented, time-oriented Lorentzian manifold of spatial dimension `n ≥ 1`
admits a restricted (proper orthochronous) Lorentzian orthonormal frame (`SO⁺_x(M)` is nonempty). -/
theorem nonempty_restrictedFrameFiber_of_one_le
    (hg : IsLorentzianMetric n g) (τ_or : TimeOrientation g)
    (o : TauCeti.Manifold.Orientation I M (Fin (1 + n))) (hn : 1 ≤ n) (x : M) :
    Nonempty (RestrictedFrameFiber hg τ_or o x) := by
  let b := canonicalOrthochronousFrame hg τ_or x
  have hb : IsOrthochronousFrame τ_or n x b := isOrthochronousFrame_canonical hg τ_or x
  let e₀ : Module.Basis (Fin (1 + n)) ℝ (TangentSpace I x) := (Pi.basisFun ℝ (Fin (1 + n))).map b
  rcases e₀.orientation_eq_or_eq_neg (o.orientationAt x) with hor | hor
  · exact ⟨⟨b, hb.1, hb.2, hor.symm⟩⟩
  · let idx : Fin (1 + n) := Fin.natAdd 1 ⟨0, hn⟩
    let u_flip : Fin (1 + n) → ℝˣ := Function.update 1 idx (-1)
    let e₁ : Module.Basis (Fin (1 + n)) ℝ (TangentSpace I x) := e₀.unitsSMul u_flip
    let b' : (Fin (1 + n) → ℝ) ≃ₗ[ℝ] TangentSpace I x := e₁.equivFun.symm
    have hb'_apply : ∀ K : Fin (1 + n),
        b' (Pi.single K 1) = (u_flip K : ℝ) • b (Pi.single K 1) := by
      intro K
      have h1 : b' (Pi.single K 1) = e₁ K := by
        simp [b', Module.Basis.equivFun_symm_apply, Pi.single_apply]
      rw [h1, Module.Basis.unitsSMul_apply, Units.smul_def]
      simp [e₀, Pi.basisFun_apply]
    have hidx0 : (0 : Fin (1 + n)) ≠ idx := zero_ne_natAdd_one ⟨0, hn⟩
    refine ⟨⟨b', fun I₁ J₁ ↦ ?_, ?_, ?_⟩⟩
    · rw [hb'_apply I₁, hb'_apply J₁, map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul,
        hb.1]
      by_cases hIJ : I₁ = J₁
      · subst hIJ
        have hsq : ((u_flip I₁ : ℝ)) * (u_flip I₁ : ℝ) = 1 := by
          by_cases hI : I₁ = idx
          · subst hI; simp [u_flip]
          · simp [u_flip, hI]
        calc (u_flip I₁ : ℝ) * ((u_flip I₁ : ℝ) * minkowskiMetricMatrix n I₁ I₁)
            = ((u_flip I₁ : ℝ) * (u_flip I₁ : ℝ)) * minkowskiMetricMatrix n I₁ I₁ := by ring
          _ = minkowskiMetricMatrix n I₁ I₁ := by rw [hsq, one_mul]
      · simp [minkowskiMetricMatrix_def, hIJ]
    · rw [hb'_apply 0]
      have hu0 : (u_flip 0 : ℝ) = 1 := by simp [u_flip, hidx0]
      rw [hu0, one_smul]
      exact hb.2
    · have hmap : (Pi.basisFun ℝ (Fin (1 + n))).map b' = e₁ := by
        ext K
        rw [Module.Basis.map_apply, Pi.basisFun_apply, hb'_apply K,
          Module.Basis.unitsSMul_apply, Units.smul_def]
        simp [e₀, Pi.basisFun_apply]
      rw [hmap, e₀.orientation_neg_single idx, hor]

/-- **Unconditional Fiber Conservation of `𝓛_{L_m} f` (`main.tex:735–741`)**:
If `f` satisfies the mass-shell Fokker–Planck equation `𝓛_{L_m} f = (σ² / 2) Δ^{\mathrm{ver}}_m f`
and has `C²` fiber regularity with `L¹` hyperbolic gradient flux at `x`, then
`∫_{U^m_x M} (𝓛_{L_m} f)(x, v) dσ^m_x(v) = 0` with ZERO `hdiv_zero` binder. -/
theorem integral_sprayDeriv_massShellFiber_eq_zero
    [MeasurableSpace E] [BorelSpace E]
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
    {o : TauCeti.Manifold.Orientation I M (Fin (1 + n))}
    {m σ : ℝ} (hm : 0 < m) {x : M}
    (hne : Nonempty (RestrictedFrameFiber hg τ_or o x))
    {b : (Fin (1 + n) → ℝ) ≃ₗ[ℝ] TangentSpace I x}
    (hb : IsOrthochronousFrame τ_or n x b)
    (f : TotalSpace E (TangentSpace I (M := M)) → ℝ)
    (hfp : SatisfiesMassShellFokkerPlanck (hg := hg) (τ_or := τ_or) (o := o) g m σ f)
    (hf_c2 : ContDiff ℝ 2 (fun z : E ↦ f ⟨x, z⟩))
    (hW_int : ∀ i : Fin n, Integrable (massShellLaplacianFlux m
      (fun w' ↦ f ⟨x, (massShellCoordHomeomorph hg hb hm w').1⟩) i) volume)
    (hdW_int : ∀ i : Fin n, Integrable (fun w : Fin n → ℝ ↦ fderiv ℝ (massShellLaplacianFlux m
      (fun w' ↦ f ⟨x, (massShellCoordHomeomorph hg hb hm w').1⟩) i) w (Pi.single i 1)) volume) :
    ∫ v : MassShellFiber τ_or m x,
      massShellGeodesicSprayDeriv g f ⟨x, v.1⟩ ∂(massShellHyperbolicMeasure hg τ_or hm x) = 0 := by
  obtain ⟨u₀⟩ := hne
  let u_of : MassShellFiber τ_or m x → RestrictedFrameBundle hg τ_or o :=
    boostToMassShellFrame hm u₀
  have hfun :
      (fun v : MassShellFiber τ_or m x ↦ massShellGeodesicSprayDeriv g f ⟨x, v.1⟩) =
      fun v : MassShellFiber τ_or m x ↦
        (σ ^ 2 / 2) * massShellVerticalLaplacian m f (u_of v) := by
    ext v
    have hpt : (⟨(u_of v).1, m • frameBasisVec (u_of v) 0⟩ :
        TotalSpace E (TangentSpace I (M := M))) = ⟨x, v.1⟩ := by
      dsimp only [u_of]
      rw [boostToMassShellFrame_vel hm u₀ v]
      rfl
    rw [← hpt]
    exact hfp (u_of v)
  rw [hfun, integral_const_mul,
    integral_massShellVerticalLaplacian_eq_zero hm hb u_of
      (fun v ↦ boostToMassShellFrame_fst hm u₀ v)
      (fun v ↦ boostToMassShellFrame_vel hm u₀ v) f hf_c2 hW_int hdW_int,
    mul_zero]

/-- Compact-support specialization of `integral_sprayDeriv_massShellFiber_eq_zero`. -/
theorem integral_sprayDeriv_massShellFiber_eq_zero_of_hasCompactSupport
    [MeasurableSpace E] [BorelSpace E]
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
    {o : TauCeti.Manifold.Orientation I M (Fin (1 + n))}
    {m σ : ℝ} (hm : 0 < m) {x : M}
    (hne : Nonempty (RestrictedFrameFiber hg τ_or o x))
    (f : TotalSpace E (TangentSpace I (M := M)) → ℝ)
    (hfp : SatisfiesMassShellFokkerPlanck (hg := hg) (τ_or := τ_or) (o := o) g m σ f)
    (hf_c2 : ContDiff ℝ 2 (fun z : E ↦ f ⟨x, z⟩))
    (hf_supp : HasCompactSupport (fun v : MassShellFiber τ_or m x ↦ f ⟨x, v.1⟩)) :
    ∫ v : MassShellFiber τ_or m x,
      massShellGeodesicSprayDeriv g f ⟨x, v.1⟩ ∂(massShellHyperbolicMeasure hg τ_or hm x) = 0 := by
  obtain ⟨u₀⟩ := hne
  let u_of := boostToMassShellFrame hm u₀
  have hfun :
      (fun v : MassShellFiber τ_or m x ↦ massShellGeodesicSprayDeriv g f ⟨x, v.1⟩) =
      fun v : MassShellFiber τ_or m x ↦
        (σ ^ 2 / 2) * massShellVerticalLaplacian m f (u_of v) := by
    ext v
    have hpt : (⟨(u_of v).1, m • frameBasisVec (u_of v) 0⟩ :
        TotalSpace E (TangentSpace I (M := M))) = ⟨x, v.1⟩ := by
      dsimp only [u_of]; rw [boostToMassShellFrame_vel hm u₀ v]; rfl
    rw [← hpt]; exact hfp (u_of v)
  rw [hfun, integral_const_mul,
    integral_massShellVerticalLaplacian_eq_zero_of_hasCompactSupport hm u_of
      (fun v ↦ boostToMassShellFrame_fst hm u₀ v)
      (fun v ↦ boostToMassShellFrame_vel hm u₀ v) f hf_c2 hf_supp,
    mul_zero]

/-- **Geodesic Flow-Tube Integral Relation (Eq. (13), `main.tex:713–718`)**:
Along a geodesic spray flow `Φ : ℝ → S → MassShellBundle τ_or m` (`t₁ ≤ t₂`) dragging a transverse
hypersurface `(S, μ_S)` from `S₁ = Φ(t₁, S)` to `S₂ = Φ(t₂, S)` across the tube
`μ_T = ((volume.restrict (Icc t₁ t₂)).prod μ_S).map (uncurry Φ)`, Fubini's theorem and the
Fundamental Theorem of Calculus yield
`∫_𝒯 (𝓛_{L_m} f) dμ_T = m (N(S₂) - N(S₁))` with ZERO `hstokes` equality binder. -/
theorem integral_geodesicFlowTube_sprayDeriv_eq
    [MeasurableSpace M] [MeasurableSpace E]
    {S : Type*} [MeasurableSpace S] (μ_S : Measure S) [SFinite μ_S]
    {m : ℝ} (hm : 0 < m) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂)
    (Φ : ℝ → S → MassShellBundle τ_or m)
    (hΦ_meas : Measurable (Function.uncurry Φ))
    (f : TotalSpace E (TangentSpace I (M := M)) → ℝ)
    (hf_meas : Measurable (fun p : MassShellBundle τ_or m ↦ f (massShellVal p)))
    (hL_meas : Measurable (fun p : MassShellBundle τ_or m ↦
      massShellGeodesicSprayDeriv g f (massShellVal p)))
    (hflow : ∀ (s : S), ∀ t ∈ Icc t₁ t₂,
      HasDerivAt (fun r ↦ f (massShellVal (Φ r s)))
        (massShellGeodesicSprayDeriv g f (massShellVal (Φ t s))) t)
    (hL_int : Integrable
      (fun q : ℝ × S ↦ massShellGeodesicSprayDeriv g f (massShellVal (Φ q.1 q.2)))
      ((volume.restrict (Icc t₁ t₂)).prod μ_S))
    (hf_S₁_int : Integrable (fun s : S ↦ f (massShellVal (Φ t₁ s))) μ_S)
    (hf_S₂_int : Integrable (fun s : S ↦ f (massShellVal (Φ t₂ s))) μ_S) :
    let μ_T : Measure (MassShellBundle τ_or m) :=
      ((volume.restrict (Icc t₁ t₂)).prod μ_S).map (Function.uncurry Φ)
    let μ_S₁ : Measure (MassShellBundle τ_or m) := μ_S.map (Φ t₁)
    let μ_S₂ : Measure (MassShellBundle τ_or m) := μ_S.map (Φ t₂)
    ∫ p : MassShellBundle τ_or m, massShellGeodesicSprayDeriv g f (massShellVal p) ∂μ_T =
      m * (avgParticleTrajectories m hm μ_S₂ (fun p ↦ f (massShellVal p)) -
           avgParticleTrajectories m hm μ_S₁ (fun p ↦ f (massShellVal p))) := by
  intro μ_T μ_S₁ μ_S₂
  have hΦ_t₁ : Measurable (Φ t₁) := hΦ_meas.comp (measurable_const.prodMk measurable_id)
  have hΦ_t₂ : Measurable (Φ t₂) := hΦ_meas.comp (measurable_const.prodMk measurable_id)
  have hL_int' : Integrable
      (fun z : ℝ × S ↦ massShellGeodesicSprayDeriv g f (massShellVal (Function.uncurry Φ z)))
      ((volume.restrict (Icc t₁ t₂)).prod μ_S) := hL_int
  rw [MeasureTheory.integral_map hΦ_meas.aemeasurable hL_meas.aestronglyMeasurable,
    integral_prod_symm _ hL_int']
  dsimp only [Function.uncurry]
  have hae_s : ∀ᵐ s : S ∂μ_S,
      Integrable (fun t : ℝ ↦ massShellGeodesicSprayDeriv g f (massShellVal (Φ t s)))
        (volume.restrict (Icc t₁ t₂)) :=
    (hL_int.swap).prod_right_ae
  have hae_ftc : ∀ᵐ s : S ∂μ_S,
      (∫ t in Icc t₁ t₂, massShellGeodesicSprayDeriv g f (massShellVal (Φ t s)) ∂volume) =
        f (massShellVal (Φ t₂ s)) - f (massShellVal (Φ t₁ s)) := by
    filter_upwards [hae_s] with s hs_int
    have hs_on : IntegrableOn
        (fun t : ℝ ↦ massShellGeodesicSprayDeriv g f (massShellVal (Φ t s)))
        (Icc t₁ t₂) volume := hs_int
    have hint_iv : IntervalIntegrable
        (fun t ↦ massShellGeodesicSprayDeriv g f (massShellVal (Φ t s))) volume t₁ t₂ :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).2
        (hs_on.mono_set Ioc_subset_Icc_self)
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht_mem ↦ hflow s t (by rwa [uIcc_of_le ht] at ht_mem)) hint_iv
  rw [integral_congr_ae hae_ftc, integral_sub hf_S₂_int hf_S₁_int]
  simp only [avgParticleTrajectories, μ_S₁, μ_S₂,
    MeasureTheory.integral_map hΦ_t₁.aemeasurable hf_meas.aestronglyMeasurable,
    MeasureTheory.integral_map hΦ_t₂.aemeasurable hf_meas.aestronglyMeasurable]
  have hm_ne : m ≠ 0 := hm.ne'
  field_simp [hm_ne]

/-- **Section 3.2 Tube Stokes & Fokker–Planck Trajectory Conservation
(Eqs. (13)–(17), `main.tex:713–741`)**:
For any solution `f` of `𝓛_{L_m} f = (σ² / 2) Δ^{\mathrm{ver}}_m f` (`m > 0`) with `C²` fiber
regularity and `L¹` hyperbolic Laplacian flux on `(U^m_x M, σ^m_x)`, and any volume-preserving
geodesic spray flow tube `Φ : [t₁, t₂] × S → U^m M` whose pushed-forward volume measure agrees with
the bundle measure `massShellBundleMeasure hg τ_or hm μ_M`:
1. `∫_{U^m_x M} (𝓛_{L_m} f)(x, v) dσ^m_x(v) = 0` for every `x ∈ M`,
2. `∫_𝒯 (𝓛_{L_m} f) d(vol_m) = 0`, and
3. the average number of particle trajectories is conserved across the boundary hypersurfaces
   (`N(S₂) = N(S₁)`),
proved with ZERO `hdiv_zero`, ZERO `hdisint`, and ZERO `hstokes` equality binders. -/
theorem massShell_trajectory_conservation_of_fokkerPlanck
    [MeasurableSpace M] [MeasurableSpace E] [BorelSpace E]
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
    {o : TauCeti.Manifold.Orientation I M (Fin (1 + n))}
    (hne : ∀ x : M, Nonempty (RestrictedFrameFiber hg τ_or o x))
    {m σ : ℝ} (hm : 0 < m)
    (μ_M : Measure M)
    (hσ_meas : Measurable fun x : M ↦
      (massShellHyperbolicMeasure hg τ_or hm x).map (massShellFiberToBundle x))
    {S : Type*} [MeasurableSpace S] (μ_S : Measure S) [SFinite μ_S]
    {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂)
    (Φ : ℝ → S → MassShellBundle τ_or m)
    (hΦ_meas : Measurable (Function.uncurry Φ))
    (hΦ_vol : ((volume.restrict (Icc t₁ t₂)).prod μ_S).map (Function.uncurry Φ) =
      massShellBundleMeasure hg τ_or hm μ_M)
    (f : TotalSpace E (TangentSpace I (M := M)) → ℝ)
    (hf_meas : Measurable (fun p : MassShellBundle τ_or m ↦ f (massShellVal p)))
    (hL_meas : Measurable (fun p : MassShellBundle τ_or m ↦
      massShellGeodesicSprayDeriv g f (massShellVal p)))
    (hfp : SatisfiesMassShellFokkerPlanck (hg := hg) (τ_or := τ_or) (o := o) g m σ f)
    (hf_c2 : ∀ x : M, ContDiff ℝ 2 (fun z : E ↦ f ⟨x, z⟩))
    (hW_int : ∀ (x : M) (i : Fin n), Integrable (massShellLaplacianFlux m
      (fun w' ↦ f ⟨x, (massShellCoordHomeomorph hg
        (isOrthochronousFrame_canonical hg τ_or x) hm w').1⟩) i) volume)
    (hdW_int : ∀ (x : M) (i : Fin n), Integrable (fun w : Fin n → ℝ ↦
      fderiv ℝ (massShellLaplacianFlux m
        (fun w' ↦ f ⟨x, (massShellCoordHomeomorph hg
          (isOrthochronousFrame_canonical hg τ_or x) hm w').1⟩) i) w (Pi.single i 1)) volume)
    (hflow : ∀ (s : S), ∀ t ∈ Icc t₁ t₂,
      HasDerivAt (fun r ↦ f (massShellVal (Φ r s)))
        (massShellGeodesicSprayDeriv g f (massShellVal (Φ t s))) t)
    (hL_int : Integrable
      (fun q : ℝ × S ↦ massShellGeodesicSprayDeriv g f (massShellVal (Φ q.1 q.2)))
      ((volume.restrict (Icc t₁ t₂)).prod μ_S))
    (hf_S₁_int : Integrable (fun s : S ↦ f (massShellVal (Φ t₁ s))) μ_S)
    (hf_S₂_int : Integrable (fun s : S ↦ f (massShellVal (Φ t₂ s))) μ_S) :
    (∀ x : M,
      ∫ v : MassShellFiber τ_or m x,
        massShellGeodesicSprayDeriv g f ⟨x, v.1⟩ ∂(massShellHyperbolicMeasure hg τ_or hm x) = 0) ∧
      (∫ p : MassShellBundle τ_or m,
        massShellGeodesicSprayDeriv g f (massShellVal p)
          ∂(massShellBundleMeasure hg τ_or hm μ_M) = 0) ∧
      avgParticleTrajectories m hm (μ_S.map (Φ t₂)) (fun p ↦ f (massShellVal p)) =
        avgParticleTrajectories m hm (μ_S.map (Φ t₁)) (fun p ↦ f (massShellVal p)) := by
  have hfiber : ∀ x : M,
      ∫ v : MassShellFiber τ_or m x,
        massShellGeodesicSprayDeriv g f ⟨x, v.1⟩ ∂(massShellHyperbolicMeasure hg τ_or hm x) = 0 :=
    fun x ↦ integral_sprayDeriv_massShellFiber_eq_zero hm (hne x)
      (isOrthochronousFrame_canonical hg τ_or x) f hfp (hf_c2 x) (hW_int x) (hdW_int x)
  have hbundle_int : Integrable (fun p : MassShellBundle τ_or m ↦
      massShellGeodesicSprayDeriv g f (massShellVal p))
      (massShellBundleMeasure hg τ_or hm μ_M) := by
    rw [← hΦ_vol]
    exact (integrable_map_measure hL_meas.aestronglyMeasurable hΦ_meas.aemeasurable).2 hL_int
  have htot :
      ∫ p : MassShellBundle τ_or m,
        massShellGeodesicSprayDeriv g f (massShellVal p)
          ∂(massShellBundleMeasure hg τ_or hm μ_M) = 0 := by
    rw [integral_massShellBundle_fiberDisintegration hg hm μ_M hσ_meas hL_meas hbundle_int]
    simp [massShellFiberToBundle, massShellVal, hfiber]
  refine ⟨hfiber, htot, ?_⟩
  have htube := integral_geodesicFlowTube_sprayDeriv_eq μ_S hm ht Φ hΦ_meas f hf_meas hL_meas
    hflow hL_int hf_S₁_int hf_S₂_int
  dsimp only at htube
  rw [hΦ_vol, htot] at htube
  exact sub_eq_zero.mp ((mul_eq_zero.mp htube.symm).resolve_left hm.ne')

end DiffusionConservation

end MassShellGeometry

end Papers.arxiv_2403_12270
