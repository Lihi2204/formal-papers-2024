module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Cerjan, Vasile Lauric, Terry A.
   Loring, "Multivariable pseudospectrum in C⁎-algebras", arXiv:2402.15934,
   https://arxiv.org/abs/2402.15934, DOI: https://doi.org/10.1016/j.jmaa.2025.129241. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_15934.CliffordLocalizer

import Mathlib.Algebra.Algebra.Spectrum.Pi
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Representation Independence and Orthogonal Symmetry of the Clifford Spectrum

This module continues `Papers.«arxiv-2402.15934».CliffordLocalizer`, establishing Clifford
representation independence (Lemma 2.3) and the $O(d)$ orthogonal action and symmetry theorems
(Lemma 2.4 and Theorem 2.5) of Section 2 (lines 212–260) of `arXiv:2402.15934`
(`multvariable_PS.tex`). All results in this module are proved
under standard Lean axioms. The Hilbert-space operator localizer and Calkin essential Clifford
spectrum live in `Papers.«arxiv-2402.15934».EssentialCliffordSpectrum`.

## Main declarations

- `isUnit_spectralLocalizerWith_iff`, `mem_cliffordSpectrum_iff_not_isUnit_spectralLocalizerWith`,
  `image_norm_spectrum_spectralLocalizerWith_eq`: Clifford representation independence of localizer
  invertibility and spectral moduli.
- `orthogonalAct`, `isSelfAdjoint_orthogonalAct`, `mem_cliffordSpectrum_orthogonalAct_iff`,
  `isSelfAdjoint_orthogonalAct_and_mem_cliffordSpectrum_iff`,
  `image_norm_spectrum_spectralLocalizer_orthogonalAct`, `mem_cliffordSpectrum_toEuclideanLin_iff`:
  $O(d)$ orthogonal action on $d$-tuples and orthogonal symmetry of the Clifford spectrum.

## Source correspondence

- `arXiv:2402.15934` (`multvariable_PS.tex`), Section 2
  (lines 212–260):
  - Lemma 2.3 (representation independence, lines 215–226): `isUnit_spectralLocalizerWith_iff`,
    `mem_cliffordSpectrum_iff_not_isUnit_spectralLocalizerWith`,
    `image_norm_spectrum_spectralLocalizerWith_eq`.
  - Lemma 2.4 (`\label{lem:Unitary_action_on_Clifford}`, lines 232–244): `orthogonalAct`,
    `isSelfAdjoint_orthogonalAct`, `mem_cliffordSpectrum_orthogonalAct_iff`,
    `isSelfAdjoint_orthogonalAct_and_mem_cliffordSpectrum_iff`,
    `image_norm_spectrum_spectralLocalizer_orthogonalAct`.
  - Theorem 2.5 (`\label{thm:symmetry_in_spectrum}`, lines 247–259):
    `mem_cliffordSpectrum_toEuclideanLin_iff`.
-/

public noncomputable section

namespace Papers.arxiv_2402_15934

open scoped CStarAlgebra ComplexOrder InnerProductSpace Matrix

/-! ### Clifford Representation Independence -/

section RepresentationAndSymmetry

variable {𝒜 : Type*} [CStarAlgebra 𝒜]

private def blockDiagStarAlgHom {o m : Type*} [Fintype o] [DecidableEq o]
    [Fintype m] [DecidableEq m] :
    (o → CStarMatrix m m 𝒜) →⋆ₐ[ℂ] CStarMatrix (m × o) (m × o) 𝒜 where
  toFun B := CStarMatrix.ofMatrix (Matrix.blockDiagonal (fun k ↦ CStarMatrix.ofMatrix.symm (B k)))
  map_one' := by
    ext ⟨i, k⟩ ⟨j, k'⟩
    simp only [CStarMatrix.ofMatrix_apply, Matrix.blockDiagonal_apply, Pi.one_apply,
      CStarMatrix.ofMatrix_symm_apply, CStarMatrix.one_apply]
    by_cases hk : k = k' <;> by_cases hij : i = j <;> simp [hk, hij]
  map_mul' B₁ B₂ := by
    ext ⟨i, k⟩ ⟨j, k'⟩
    have hmul := Matrix.blockDiagonal_mul (fun r ↦ CStarMatrix.ofMatrix.symm (B₁ r))
      (fun r ↦ CStarMatrix.ofMatrix.symm (B₂ r))
    have h := congr_fun (congr_fun hmul (i, k)) (j, k')
    simp only [Matrix.mul_apply, Matrix.blockDiagonal_apply] at h
    exact h
  map_zero' := by ext ⟨i, k⟩ ⟨j, k'⟩; simp [Matrix.blockDiagonal_apply]
  map_add' B₁ B₂ := by
    ext ⟨i, k⟩ ⟨j, k'⟩
    simp only [CStarMatrix.ofMatrix_apply, CStarMatrix.add_apply, Matrix.blockDiagonal_apply,
      Pi.add_apply, CStarMatrix.ofMatrix_symm_apply]
    split_ifs <;> simp
  commutes' z := by
    ext ⟨i, k⟩ ⟨j, k'⟩
    simp only [CStarMatrix.ofMatrix_apply, Matrix.blockDiagonal_apply, Pi.algebraMap_apply,
      CStarMatrix.ofMatrix_symm_apply, CStarMatrix.algebraMap_apply]
    by_cases hk : k = k' <;> by_cases hij : i = j <;> simp [hk, hij]
  map_star' B := by
    ext ⟨i, k⟩ ⟨j, k'⟩
    simp only [CStarMatrix.star_apply, CStarMatrix.ofMatrix_apply, Matrix.blockDiagonal_apply,
      Pi.star_apply, CStarMatrix.ofMatrix_symm_apply]
    by_cases h : k' = k
    · subst h; simp
    · simp [h, Ne.symm h]

private lemma isUnit_blockDiagStarAlgHom {o m : Type*} [Fintype o] [DecidableEq o]
    [Fintype m] [DecidableEq m] (B : o → CStarMatrix m m 𝒜) :
    IsUnit (blockDiagStarAlgHom B) ↔ ∀ k : o, IsUnit (B k) := by
  have hinj : Function.Injective (blockDiagStarAlgHom (𝒜 := 𝒜) (o := o) (m := m)) := by
    intro B₁ B₂ hB; ext k i j
    have hij := congr_fun (congr_fun hB (i, k)) (j, k)
    simpa [blockDiagStarAlgHom, Matrix.blockDiagonal_apply] using hij
  let _ : PartialOrder 𝒜 := CStarAlgebra.spectralOrder 𝒜
  let _ : StarOrderedRing 𝒜 := CStarAlgebra.spectralOrderedRing 𝒜
  rw [starAlgHom_isUnit_map_iff (a := B) hinj, Pi.isUnit_iff]

private lemma spectrum_blockDiagStarAlgHom {o m : Type*} [Fintype o] [DecidableEq o]
    [Fintype m] [DecidableEq m] (B : o → CStarMatrix m m 𝒜) :
    spectrum ℂ (blockDiagStarAlgHom B) = ⋃ k : o, spectrum ℂ (B k) := by
  have hinj : Function.Injective (blockDiagStarAlgHom (𝒜 := 𝒜) (o := o) (m := m)) := by
    intro B₁ B₂ hB; ext k i j
    have hij := congr_fun (congr_fun hB (i, k)) (j, k)
    simpa [blockDiagStarAlgHom, Matrix.blockDiagonal_apply] using hij
  let _ : PartialOrder 𝒜 := CStarAlgebra.spectralOrder 𝒜
  let _ : StarOrderedRing 𝒜 := CStarAlgebra.spectralOrderedRing 𝒜
  rw [starAlgHom_spectrum_map hinj B, Pi.spectrum_eq]

private lemma matrix_isCliffordRep_iff_toEuclideanLin {d r : ℕ}
    (Γ : Fin d → Matrix (Fin r) (Fin r) ℂ) :
    IsCliffordRep Γ ↔
      (∀ j, (Γ j).toEuclideanLin.IsSymmetric) ∧
      (∀ j, (Γ j).toEuclideanLin ∘ₗ (Γ j).toEuclideanLin = LinearMap.id) ∧
      (∀ j k, j ≠ k → (Γ j).toEuclideanLin ∘ₗ (Γ k).toEuclideanLin =
        -((Γ k).toEuclideanLin ∘ₗ (Γ j).toEuclideanLin)) := by
  have hsym (M : Matrix (Fin r) (Fin r) ℂ) :
      IsSelfAdjoint M ↔ M.toEuclideanLin.IsSymmetric := by
    rw [LinearMap.isSymmetric_iff_isSelfAdjoint, IsSelfAdjoint, IsSelfAdjoint,
      LinearMap.star_eq_adjoint, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.star_eq_conjTranspose]
    exact Matrix.toEuclideanLin.injective.eq_iff.symm
  have hmul (M N : Matrix (Fin r) (Fin r) ℂ) :
      (M * N).toEuclideanLin = M.toEuclideanLin ∘ₗ N.toEuclideanLin :=
    Matrix.toLin_mul (EuclideanSpace.basisFun (Fin r) ℂ).toBasis
      (EuclideanSpace.basisFun (Fin r) ℂ).toBasis
      (EuclideanSpace.basisFun (Fin r) ℂ).toBasis M N
  have hone : (1 : Matrix (Fin r) (Fin r) ℂ).toEuclideanLin = LinearMap.id :=
    Matrix.toLin_one (EuclideanSpace.basisFun (Fin r) ℂ).toBasis
  simp only [isCliffordRep_iff, hsym, ← hmul, ← hone, ← map_neg,
    Matrix.toEuclideanLin.injective.eq_iff]

private lemma involutive_eigenspace_decomp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {F : E →ₗ[ℂ] E} (hFs : F.IsSymmetric)
    (hF2 : F ∘ₗ F = LinearMap.id) :
    (Module.End.eigenspace F 1 ⊔ Module.End.eigenspace F (-1) = ⊤) ∧
    (∀ x ∈ Module.End.eigenspace F 1, ∀ y ∈ Module.End.eigenspace F (-1), ⟪x, y⟫_ℂ = 0) := by
  have hF_sub (x : E) : F (F x - x) = (-1 : ℂ) • (F x - x) := by
    have hFF : F (F x) = x := LinearMap.congr_fun hF2 x
    rw [map_sub, hFF, neg_one_smul, neg_sub]
  have hF_add (x : E) : F (F x + x) = (1 : ℂ) • (F x + x) := by
    have hFF : F (F x) = x := LinearMap.congr_fun hF2 x
    rw [map_add, hFF, one_smul, add_comm]
  refine ⟨eq_top_iff.mpr fun x _ ↦ ?_, fun x hx y hy ↦
    hFs.orthogonalFamily_eigenspaces (by norm_num : (1 : ℂ) ≠ -1) ⟨x, hx⟩ ⟨y, hy⟩⟩
  have hx : x = ((1 / 2 : ℂ) • (F x + x)) + ((-1 / 2 : ℂ) • (F x - x)) := by
    rw [smul_add, smul_sub]; module
  rw [hx]
  exact Submodule.add_mem _
    (Submodule.mem_sup_left (Submodule.smul_mem _ _
      (Module.End.mem_eigenspace_iff.mpr (hF_add x))))
    (Submodule.mem_sup_right (Submodule.smul_mem _ _
      (Module.End.mem_eigenspace_iff.mpr (hF_sub x))))

private lemma eigenspace_decomp_basis_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (T : Fin 1 → E →ₗ[ℂ] E) (hTs : ∀ j, (T j).IsSymmetric)
    (hT2 : ∀ j, T j ∘ₗ T j = LinearMap.id) :
    ∃ (p q : ℕ) (b : OrthonormalBasis (Fin 1 × (Fin p ⊕ Fin q)) ℂ E),
      ∀ s : Fin 1, ∀ (i₁ i₂ : Fin 1) (u₁ u₂ : Fin p ⊕ Fin q),
        ⟪b (i₁, u₁), T s (b (i₂, u₂))⟫_ℂ =
          match u₁, u₂ with
          | Sum.inl k₁, Sum.inl k₂ => if k₁ = k₂ then oddClifford 0 s i₁ i₂ else 0
          | Sum.inr k₁, Sum.inr k₂ => if k₁ = k₂ then -(oddClifford 0 s i₁ i₂) else 0
          | _, _ => 0 := by
  have hdec := involutive_eigenspace_decomp (hTs 0) (hT2 0)
  let V1 := Module.End.eigenspace (T 0) 1
  let Vn := Module.End.eigenspace (T 0) (-1)
  let p := Module.finrank ℂ V1; let q := Module.finrank ℂ Vn
  let fam : Bool → Submodule ℂ E := fun c ↦ if c then V1 else Vn
  have hfam_orth : OrthogonalFamily ℂ (fun c ↦ fam c) fun c ↦ (fam c).subtypeₗᵢ := by
    intro c₁ c₂ hc x y
    rcases c₁ with _ | _ <;> rcases c₂ with _ | _
    · exact absurd rfl hc
    · exact inner_eq_zero_symm.mpr (hdec.2 y.1 y.2 x.1 x.2)
    · exact hdec.2 x.1 x.2 y.1 y.2
    · exact absurd rfl hc
  have hfam_int : DirectSum.IsInternal fam :=
    hfam_orth.isInternal_iff.mpr (by
      rw [Submodule.orthogonal_eq_bot_iff, eq_top_iff]; intro x _
      have hx : x ∈ V1 ⊔ Vn := hdec.1 ▸ Submodule.mem_top
      rw [Submodule.mem_sup] at hx
      rcases hx with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
      exact Submodule.add_mem _
        (Submodule.mem_iSup_of_mem true hx₁) (Submodule.mem_iSup_of_mem false hx₂))
  let α : Bool → Type := fun c ↦ match c with | true => Fin p | false => Fin q
  let instFintype : ∀ c : Bool, Fintype (α c) := fun c ↦ match c with
    | true => inferInstanceAs (Fintype (Fin p))
    | false => inferInstanceAs (Fintype (Fin q))
  let vf : ∀ c, OrthonormalBasis (α c) ℂ (fam c) := fun c ↦ match c with
    | true => stdOrthonormalBasis ℂ V1
    | false => stdOrthonormalBasis ℂ Vn
  let b0 := hfam_int.collectedOrthonormalBasis hfam_orth vf
  let eidx : Fin 1 × (Fin p ⊕ Fin q) ≃ (c : Bool) × α c :=
    { toFun := fun ⟨_, u⟩ ↦ match u with | Sum.inl k => ⟨true, k⟩ | Sum.inr k => ⟨false, k⟩
      invFun := fun ⟨c, k⟩ ↦ match c, k with
        | true, k => (0, Sum.inl k) | false, k => (0, Sum.inr k)
      left_inv := fun ⟨i, u⟩ ↦ by
        have hi : i = 0 := Subsingleton.elim i 0; subst hi; rcases u with k | k <;> rfl
      right_inv := fun ⟨c, k⟩ ↦ by rcases c <;> rfl }
  refine ⟨p, q, b0.reindex eidx.symm, fun s i₁ i₂ u₁ u₂ ↦ ?_⟩
  have hs : s = 0 := Subsingleton.elim s 0
  have hi1 : i₁ = 0 := Subsingleton.elim i₁ 0
  have hi2 : i₂ = 0 := Subsingleton.elim i₂ 0
  subst hs; subst hi1; subst hi2
  rw [oddClifford_zero, Matrix.one_apply_eq]
  rcases u₁ with k₁ | k₁ <;> rcases u₂ with k₂ | k₂
  · have hm2 : b0 ⟨true, k₂⟩ ∈ V1 := hfam_int.collectedOrthonormalBasis_mem hfam_orth vf ⟨true, k₂⟩
    have hT : T 0 (b0 ⟨true, k₂⟩) = b0 ⟨true, k₂⟩ := by
      have hm' := Module.End.mem_eigenspace_iff.mp hm2; simpa using hm'
    simp only [OrthonormalBasis.reindex_apply, Equiv.symm_symm, eidx, Equiv.coe_fn_mk, hT]
    by_cases hk : k₁ = k₂
    · subst hk; simp
    · simp only [hk, ↓reduceIte]
      exact b0.inner_eq_zero (fun h ↦ hk (by simpa using h))
  · have hm2 : b0 ⟨false, k₂⟩ ∈ Vn :=
      hfam_int.collectedOrthonormalBasis_mem hfam_orth vf ⟨false, k₂⟩
    have hT : T 0 (b0 ⟨false, k₂⟩) = -(b0 ⟨false, k₂⟩) := by
      have hm' := Module.End.mem_eigenspace_iff.mp hm2; simpa using hm'
    simp only [OrthonormalBasis.reindex_apply, Equiv.symm_symm, eidx, Equiv.coe_fn_mk, hT,
      inner_neg_right]
    rw [b0.inner_eq_zero (by simp), neg_zero]
  · have hm2 : b0 ⟨true, k₂⟩ ∈ V1 :=
      hfam_int.collectedOrthonormalBasis_mem hfam_orth vf ⟨true, k₂⟩
    have hT : T 0 (b0 ⟨true, k₂⟩) = b0 ⟨true, k₂⟩ := by
      have hm' := Module.End.mem_eigenspace_iff.mp hm2; simpa using hm'
    simp only [OrthonormalBasis.reindex_apply, Equiv.symm_symm, eidx, Equiv.coe_fn_mk, hT]
    exact b0.inner_eq_zero (by simp)
  · have hm2 : b0 ⟨false, k₂⟩ ∈ Vn :=
      hfam_int.collectedOrthonormalBasis_mem hfam_orth vf ⟨false, k₂⟩
    have hT : T 0 (b0 ⟨false, k₂⟩) = -(b0 ⟨false, k₂⟩) := by
      have hm' := Module.End.mem_eigenspace_iff.mp hm2; simpa using hm'
    simp only [OrthonormalBasis.reindex_apply, Equiv.symm_symm, eidx, Equiv.coe_fn_mk, hT,
      inner_neg_right]
    by_cases hk : k₁ = k₂
    · subst hk; simp
    · simp only [hk, ↓reduceIte]
      rw [b0.inner_eq_zero (fun h ↦ hk (by simpa using h)), neg_zero]

private lemma linearIsometry_submatrix_fin {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {m : ℕ} (T : Fin (2 * m + 1) → E →ₗ[ℂ] E)
    (hTs : ∀ j, (T j).IsSymmetric)
    (hT2 : ∀ j, T j ∘ₗ T j = LinearMap.id)
    (hTac : ∀ j k, j ≠ k → T j ∘ₗ T k = -(T k ∘ₗ T j)) :
    ∃ (p q : ℕ) (b : OrthonormalBasis (Fin (2 ^ m) × (Fin p ⊕ Fin q)) ℂ E),
      ∀ s : Fin (2 * m + 1), ∀ (i₁ i₂ : Fin (2 ^ m)) (u₁ u₂ : Fin p ⊕ Fin q),
        ⟪b (i₁, u₁), T s (b (i₂, u₂))⟫_ℂ =
          match u₁, u₂ with
          | Sum.inl k₁, Sum.inl k₂ => if k₁ = k₂ then oddClifford m s i₁ i₂ else 0
          | Sum.inr k₁, Sum.inr k₂ => if k₁ = k₂ then -(oddClifford m s i₁ i₂) else 0
          | _, _ => 0 := by
  induction m generalizing E with
  | zero => exact eigenspace_decomp_basis_zero T hTs hT2
  | succ m ih =>
    let X := T ⟨0, by omega⟩; let Y := T ⟨1, by omega⟩
    let Z : E →ₗ[ℂ] E := (-Complex.I) • (X ∘ₗ Y)
    have hXY_ac : X ∘ₗ Y = -(Y ∘ₗ X) :=
      hTac ⟨0, by omega⟩ ⟨1, by omega⟩ (Fin.ne_of_val_ne (by simp))
    have hZs : Z.IsSymmetric := fun x y ↦ by
      rw [LinearMap.smul_apply, LinearMap.smul_apply, inner_smul_left, inner_smul_right,
        map_neg, Complex.conj_I, neg_neg]
      have hyx : X (Y y) = -(Y (X y)) := by
        simpa [LinearMap.comp_apply] using LinearMap.congr_fun hXY_ac y
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hTs ⟨0, by omega⟩ (Y x) y,
        hTs ⟨1, by omega⟩ x (X y),
        show (T ⟨0, by omega⟩) ((T ⟨1, by omega⟩) y) = X (Y y) from rfl,
        hyx, inner_neg_right]
      ring
    have hZ2 : Z ∘ₗ Z = LinearMap.id := by
      ext x
      simp only [Z, LinearMap.comp_smul, LinearMap.smul_comp, LinearMap.smul_apply,
        LinearMap.comp_apply, smul_smul, LinearMap.id_apply]
      have h1 : X (Y (X (Y x))) = -(X (X (Y (Y x)))) := by
        have hyx : X (Y (Y x)) = -(Y (X (Y x))) := by
          simpa [LinearMap.comp_apply] using LinearMap.congr_fun hXY_ac (Y x)
        have hyx' : Y (X (Y x)) = -(X (Y (Y x))) := by rw [hyx, neg_neg]
        rw [hyx', map_neg]
      have hY2 : Y (Y x) = x := LinearMap.congr_fun (hT2 ⟨1, by omega⟩) x
      have hX2 : X (X x) = x := LinearMap.congr_fun (hT2 ⟨0, by omega⟩) x
      rw [h1, show (T ⟨1, by omega⟩) (Y x) = Y (Y x) from rfl, hY2,
        show (T ⟨0, by omega⟩) (X x) = X (X x) from rfl, hX2, smul_neg]
      have hI : (-Complex.I) * (-Complex.I) = (-1 : ℂ) := by
        calc (-Complex.I) * (-Complex.I) = Complex.I * Complex.I := by ring
          _ = -1 := Complex.I_mul_I
      rw [hI, neg_one_smul, neg_neg]
    have hZX : Z ∘ₗ X = -(X ∘ₗ Z) := by
      ext x
      simp only [Z, LinearMap.comp_smul, LinearMap.smul_comp, LinearMap.smul_apply,
        LinearMap.comp_apply, LinearMap.neg_apply]
      have hxy : X (Y x) = -(Y (X x)) := by
        simpa [LinearMap.comp_apply] using LinearMap.congr_fun hXY_ac x
      have hX2 : X (X (Y x)) = Y x := LinearMap.congr_fun (hT2 ⟨0, by omega⟩) (Y x)
      have hyx' : Y (X x) = -(X (Y x)) := by rw [hxy, neg_neg]
      rw [hyx', map_neg, hX2, smul_neg]
    let shift (k : Fin (2 * m + 1)) : Fin (2 * (m + 1) + 1) :=
      ⟨k.val + 2, by rw [Nat.mul_succ, Nat.add_right_comm]; exact Nat.add_lt_add_right k.isLt 2⟩
    have hZ_comm (k : Fin (2 * m + 1)) : Z ∘ₗ T (shift k) = T (shift k) ∘ₗ Z := by
      have h0ne : (⟨0, by omega⟩ : Fin (2 * (m + 1) + 1)) ≠ shift k := fun h ↦ by
        have hv : (0 : ℕ) = k.val + 2 := congrArg Fin.val h; exact Nat.succ_ne_zero _ hv.symm
      have h1ne : (⟨1, by omega⟩ : Fin (2 * (m + 1) + 1)) ≠ shift k := fun h ↦ by
        have hv : (1 : ℕ) = k.val + 2 := congrArg Fin.val h
        exact Nat.succ_ne_zero _ (Nat.succ.inj hv).symm
      have hxk := hTac _ _ h0ne; have hyk := hTac _ _ h1ne
      ext x
      have h1 : X (T (shift k) (Y x)) = -(T (shift k) (X (Y x))) := by
        simpa [X, LinearMap.comp_apply] using LinearMap.congr_fun hxk (Y x)
      have h2 : Y (T (shift k) x) = -(T (shift k) (Y x)) := by
        simpa [Y, LinearMap.comp_apply] using LinearMap.congr_fun hyk x
      change (-Complex.I) • X (Y (T (shift k) x)) = T (shift k) ((-Complex.I) • X (Y x))
      rw [h2, map_neg, h1, neg_neg, map_smul]
    have hdec := involutive_eigenspace_decomp hZs hZ2
    let Vp := Module.End.eigenspace Z 1; let Vn := Module.End.eigenspace Z (-1)
    have hinv_Vp (k : Fin (2 * m + 1)) : ∀ v ∈ Vp, T (shift k) v ∈ Vp := fun v hv ↦ by
      rw [Module.End.mem_eigenspace_iff] at hv ⊢
      have hc := LinearMap.congr_fun (hZ_comm k) v; simp only [LinearMap.comp_apply] at hc
      rw [hc, hv, one_smul, one_smul]
    let Tsub (k : Fin (2 * m + 1)) : Vp →ₗ[ℂ] Vp := (T (shift k)).restrict (hinv_Vp k)
    have hTsub_s (k : Fin (2 * m + 1)) : (Tsub k).IsSymmetric := fun ⟨x, _⟩ ⟨y, _⟩ ↦
      hTs (shift k) x y
    have hTsub_2 (k : Fin (2 * m + 1)) : Tsub k ∘ₗ Tsub k = LinearMap.id := by
      ext ⟨x, hx⟩
      exact LinearMap.congr_fun (hT2 (shift k)) x
    have hTsub_ac (j k : Fin (2 * m + 1)) (hjk : j ≠ k) :
        Tsub j ∘ₗ Tsub k = -(Tsub k ∘ₗ Tsub j) := by
      ext ⟨x, hx⟩
      have hne : shift j ≠ shift k :=
        Fin.ne_of_val_ne (by simp [shift, Fin.val_inj.ne.mpr hjk])
      exact LinearMap.congr_fun (hTac _ _ hne) x
    obtain ⟨p, q, bsub, hbsub⟩ := ih Tsub hTsub_s hTsub_2 hTsub_ac
    have hX_maps : ∀ v ∈ Vp, X v ∈ Vn := fun v hv ↦ by
      rw [Module.End.mem_eigenspace_iff] at hv ⊢
      have hc := LinearMap.congr_fun hZX v
      simp only [LinearMap.comp_apply, LinearMap.neg_apply] at hc
      rw [hc, hv, one_smul, neg_one_smul]
    have hX_Y (v : E) (hv : v ∈ Vp) : Y v = Complex.I • X v := by
      have hz : Z v = v := by simpa using Module.End.mem_eigenspace_iff.mp hv
      have hX_apply : X (Z v) = X v := congrArg X hz
      have hX_Z : X (Z v) = (-Complex.I) • Y v := by
        simp only [Z, LinearMap.smul_apply, LinearMap.comp_apply, map_smul]
        have hX2 : X (X (Y v)) = Y v := LinearMap.congr_fun (hT2 ⟨0, by omega⟩) (Y v)
        rw [hX2]
      rw [hX_Z] at hX_apply
      calc Y v = Complex.I • ((-Complex.I) • Y v) := by
            rw [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
        _ = Complex.I • X v := congrArg (Complex.I • ·) hX_apply
    have hX_orth : ∀ v ∈ Vp, ∀ w ∈ Vp, ⟪v, X w⟫_ℂ = 0 :=
      fun v hv w hw ↦ hdec.2 v hv (X w) (hX_maps w hw)
    have hX_inner : ∀ v ∈ Vp, ∀ w ∈ Vp, ⟪X v, X w⟫_ℂ = ⟪v, w⟫_ℂ := fun v _ w _ ↦ by
      rw [hTs ⟨0, by omega⟩ v (X w),
        show (T ⟨0, by omega⟩) (X w) = (T ⟨0, by omega⟩ ∘ₗ T ⟨0, by omega⟩) w from rfl,
        LinearMap.congr_fun (hT2 ⟨0, by omega⟩) w, LinearMap.id_apply]
    have hX_Tk (k : Fin (2 * m + 1)) (v : E) : X (T (shift k) v) = -(T (shift k) (X v)) := by
      have h0ne : (⟨0, by omega⟩ : Fin (2 * (m + 1) + 1)) ≠ shift k := fun h ↦ by
        have hv : (0 : ℕ) = k.val + 2 := congrArg Fin.val h; exact Nat.succ_ne_zero _ hv.symm
      simpa [X, LinearMap.comp_apply, LinearMap.neg_apply] using
        LinearMap.congr_fun (hTac _ _ h0ne) v
    let sgn : Fin p ⊕ Fin q → ℂ := fun u ↦ match u with | Sum.inl _ => 1 | Sum.inr _ => -1
    have hsgn_mul (u : Fin p ⊕ Fin q) : sgn u * sgn u = 1 := by rcases u with _ | _ <;> simp [sgn]
    have hsgn_conj (u : Fin p ⊕ Fin q) : (starRingEnd ℂ) (sgn u) = sgn u := by
      rcases u with _ | _ <;> simp [sgn]
    let vec : Fin (2 ^ (m + 1)) × (Fin p ⊕ Fin q) → E := fun p0 ↦
      let ab := (finTwoMulTwoPowEquiv m).symm p0.1
      if ab.1 = 0 then (bsub (ab.2, p0.2) : E) else sgn p0.2 • X (bsub (ab.2, p0.2) : E)
    have hvec_orth : Orthonormal ℂ vec := by
      refine ⟨fun p0 ↦ ?_, fun ⟨p1, u1⟩ ⟨q1, u2⟩ hpq ↦ ?_⟩
      · dsimp only [vec]; split_ifs
        · exact bsub.orthonormal.1 _
        · rw [norm_smul, show ‖sgn p0.2‖ = 1 by rcases p0.2 with _ | _ <;> simp [sgn], one_mul,
            norm_eq_sqrt_re_inner (𝕜 := ℂ), hX_inner _ (bsub _).2 _ (bsub _).2,
            ← norm_eq_sqrt_re_inner (𝕜 := ℂ)]; exact bsub.orthonormal.1 _
      · dsimp only [vec]
        rcases h1 : (finTwoMulTwoPowEquiv m).symm p1 with ⟨a1, b1⟩
        rcases h2 : (finTwoMulTwoPowEquiv m).symm q1 with ⟨a2, b2⟩
        split_ifs with ha1 ha2 ha2
        · refine bsub.orthonormal.2 fun heq ↦ hpq ?_
          have hb : b1 = b2 := congrArg Prod.fst heq
          have hu : u1 = u2 := congrArg Prod.snd heq
          have ha1' : a1 = 0 := ha1
          have ha2' : a2 = 0 := ha2
          exact Prod.ext ((finTwoMulTwoPowEquiv m).symm.injective
            (by rw [h1, h2, ha1', ha2', hb])) hu
        · rw [inner_smul_right, hX_orth _ (bsub _).2 _ (bsub _).2, mul_zero]
        · rw [inner_smul_left, inner_eq_zero_symm.mpr (hX_orth _ (bsub _).2 _ (bsub _).2), mul_zero]
        · rw [inner_smul_left, inner_smul_right, hX_inner _ (bsub _).2 _ (bsub _).2]
          have h0 : ⟪(bsub (b1, u1) : E), (bsub (b2, u2) : E)⟫_ℂ = 0 := by
            refine bsub.orthonormal.2 fun heq ↦ hpq ?_
            have hb : b1 = b2 := congrArg Prod.fst heq
            have hu : u1 = u2 := congrArg Prod.snd heq
            have ha1_ne : a1 ≠ 0 := ha1
            have ha2_ne : a2 ≠ 0 := ha2
            have ha1' : a1 = 1 := by fin_cases a1 <;> [contradiction; rfl]
            have ha2' : a2 = 1 := by fin_cases a2 <;> [contradiction; rfl]
            exact Prod.ext ((finTwoMulTwoPowEquiv m).symm.injective
              (by rw [h1, h2, ha1', ha2', hb])) hu
          rw [h0, mul_zero, mul_zero]
    have hspan : (Submodule.span ℂ (Set.range vec))ᗮ = ⊥ := by
      rw [Submodule.eq_bot_iff]; intro v hv
      have hv_orth := (Submodule.mem_orthogonal _ _).mp hv
      have hVp_zero : ∀ w ∈ Vp, ⟪w, v⟫_ℂ = 0 := fun w hw ↦ by
        have hw_eq : w = ∑ k, bsub.repr ⟨w, hw⟩ k • (bsub k : E) := by
          simpa using congrArg Subtype.val (bsub.sum_repr ⟨w, hw⟩).symm
        rw [hw_eq, sum_inner]; refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [inner_smul_left]
        have hk := hv_orth _ (Submodule.subset_span
          (Set.mem_range.mpr ⟨(finTwoMulTwoPowEquiv m (0, k.1), k.2), rfl⟩))
        dsimp only [vec] at hk; simp only [Equiv.symm_apply_apply, ↓reduceIte] at hk
        rw [hk, mul_zero]
      have hVn_zero : ∀ w ∈ Vn, ⟪w, v⟫_ℂ = 0 := fun w hw ↦ by
        have hXw : X w ∈ Vp := by
          rw [Module.End.mem_eigenspace_iff] at hw ⊢
          have hc := LinearMap.congr_fun hZX w
          simp only [LinearMap.comp_apply, LinearMap.neg_apply] at hc
          rw [hc, hw, neg_one_smul, map_neg, neg_neg, one_smul]
        have hw_eq : w = ∑ k, bsub.repr ⟨X w, hXw⟩ k • X (bsub k : E) := by
          have h1 : X w = ∑ k, bsub.repr ⟨X w, hXw⟩ k • (bsub k : E) := by
            simpa using congrArg Subtype.val (bsub.sum_repr ⟨X w, hXw⟩).symm
          calc w = X (X w) := (LinearMap.congr_fun (hT2 ⟨0, by omega⟩) w).symm
            _ = ∑ k, bsub.repr ⟨X w, hXw⟩ k • X (bsub k : E) := by
                conv_lhs => rw [h1]
                rw [map_sum]; simp [map_smul]
        rw [hw_eq, sum_inner]; refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [inner_smul_left]
        have hk := hv_orth _ (Submodule.subset_span
          (Set.mem_range.mpr ⟨(finTwoMulTwoPowEquiv m (1, k.1), k.2), rfl⟩))
        dsimp only [vec] at hk
        have hne10 : (1 : Fin 2) ≠ 0 := by decide
        rw [Equiv.symm_apply_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne10),
          inner_smul_left, hsgn_conj] at hk
        have hX0 : ⟪X (bsub k : E), v⟫_ℂ = 0 := by
          have hsne : sgn k.2 ≠ 0 := by rcases k.2 with _ | _ <;> simp [sgn]
          exact (mul_eq_zero.mp hk).resolve_left hsne
        rw [hX0, mul_zero]
      have hv_sup : v ∈ Vp ⊔ Vn := hdec.1 ▸ Submodule.mem_top
      rw [Submodule.mem_sup] at hv_sup; rcases hv_sup with ⟨v1, hv1, v2, hv2, rfl⟩
      exact (inner_self_eq_zero (𝕜 := ℂ)).mp
        (by rw [inner_add_left, hVp_zero v1 hv1, hVn_zero v2 hv2, add_zero])
    let b := OrthonormalBasis.mkOfOrthogonalEqBot hvec_orth hspan
    refine ⟨p, q, b, fun s i₁ i₂ u₁ u₂ ↦ ?_⟩
    obtain ⟨⟨a1, j1⟩, rfl⟩ := (finTwoMulTwoPowEquiv m).surjective i₁
    obtain ⟨⟨a2, j2⟩, rfl⟩ := (finTwoMulTwoPowEquiv m).surjective i₂
    have hb_eval (x : Fin (2 ^ (m + 1)) × (Fin p ⊕ Fin q)) : b x = vec x := by simp [b]
    rw [hb_eval, hb_eval]; dsimp only [vec]; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    have hX_self (z : E) : X (X z) = z := LinearMap.congr_fun (hT2 ⟨0, by omega⟩) z
    have h_inner_b (c₁ : Fin (2 ^ m)) (v₁ : Fin p ⊕ Fin q) (c₂ : Fin (2 ^ m)) (v₂ : Fin p ⊕ Fin q) :
        ⟪(bsub (c₁, v₁) : E), (bsub (c₂, v₂) : E)⟫_ℂ = if c₁ = c₂ ∧ v₁ = v₂ then 1 else 0 := by
      by_cases hc : c₁ = c₂ <;> by_cases hv : v₁ = v₂
      · subst hc; subst hv
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨rfl, rfl⟩ h)]; exact bsub.inner_eq_one (c₁, v₁)
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hv)]
        exact bsub.orthonormal.2 (fun h ↦ hv (congrArg Prod.snd h))
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hc)]
        exact bsub.orthonormal.2 (fun h ↦ hc (congrArg Prod.fst h))
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hc)]
        exact bsub.orthonormal.2 (fun h ↦ hc (congrArg Prod.fst h))
    have hYx (w : E) (hw : w ∈ Vp) : Y (X w) = (-Complex.I) • w := by
      have hyx : X (Y w) = -(Y (X w)) := by
        simpa [LinearMap.comp_apply] using LinearMap.congr_fun hXY_ac w
      rw [← neg_neg (Y (X w)), ← hyx, hX_Y w hw, map_smul, hX_self, neg_smul]
    let matchBlock (v : ℂ) (v₁ v₂ : Fin p ⊕ Fin q) : ℂ := match v₁, v₂ with
      | Sum.inl k₁, Sum.inl k₂ => if k₁ = k₂ then v else 0
      | Sum.inr k₁, Sum.inr k₂ => if k₁ = k₂ then -v else 0
      | _, _ => 0
    have hmatch_zero : (0 : ℂ) = matchBlock 0 u₁ u₂ := by
      rcases u₁ with _ | _ <;> rcases u₂ with _ | _ <;> simp [matchBlock]
    have hmatch_sgn (c : ℂ) :
        sgn u₁ * (c * (if j1 = j2 ∧ u₁ = u₂ then (1 : ℂ) else 0)) =
          matchBlock (c * (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) j1 j2) u₁ u₂ := by
      rcases u₁ with k₁ | k₁ <;> rcases u₂ with k₂ | k₂ <;> simp only [matchBlock, sgn]
      · simp only [one_mul, Sum.inl.injEq, Matrix.one_apply]
        by_cases hk : k₁ = k₂ <;> by_cases hj : j1 = j2 <;> simp [hk, hj]
      · simp
      · simp
      · simp only [Sum.inr.injEq, Matrix.one_apply]
        by_cases hk : k₁ = k₂ <;> by_cases hj : j1 = j2 <;> simp [hk, hj]
    have hmatch_sgn2 (c : ℂ) :
        sgn u₂ * (c * (if j1 = j2 ∧ u₁ = u₂ then (1 : ℂ) else 0)) =
          matchBlock (c * (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) j1 j2) u₁ u₂ := by
      have hcomm : sgn u₂ * (c * (if j1 = j2 ∧ u₁ = u₂ then (1 : ℂ) else 0)) =
          sgn u₁ * (c * (if j1 = j2 ∧ u₁ = u₂ then (1 : ℂ) else 0)) := by
        split_ifs with h
        · rw [h.2]
        · ring
      rw [hcomm]; exact hmatch_sgn c
    have ha1_cases : a1 = 0 ∨ a1 = 1 := by omega
    have ha2_cases : a2 = 0 ∨ a2 = 1 := by omega
    by_cases hs0 : s.val = 0
    · have hs_eq : s = 0 := Fin.ext hs0
      rw [hs_eq]; change ⟪_, X _⟫_ℂ = _
      rw [oddClifford_succ_zero, pauliKron_apply_equiv]
      rcases ha1_cases with rfl | rfl <;> rcases ha2_cases with rfl | rfl
      · change ⟪(bsub (j1, u₁) : E), X (bsub (j2, u₂) : E)⟫_ℂ = matchBlock _ u₁ u₂
        rw [hX_orth _ (bsub _).2 _ (bsub _).2, pauliX_apply_zero_zero, zero_mul]
        exact hmatch_zero
      · change ⟪(bsub (j1, u₁) : E), X (sgn u₂ • X (bsub (j2, u₂) : E))⟫_ℂ = matchBlock _ u₁ u₂
        rw [map_smul, inner_smul_right, hX_self, h_inner_b, pauliX_apply_zero_one]
        simpa only [one_mul] using hmatch_sgn2 1
      · change ⟪sgn u₁ • X (bsub (j1, u₁) : E), X (bsub (j2, u₂) : E)⟫_ℂ = matchBlock _ u₁ u₂
        rw [inner_smul_left, hsgn_conj, hX_inner _ (bsub _).2 _ (bsub _).2, h_inner_b,
          pauliX_apply_one_zero]
        simpa only [one_mul] using hmatch_sgn 1
      · change ⟪sgn u₁ • X (bsub (j1, u₁) : E), X (sgn u₂ • X (bsub (j2, u₂) : E))⟫_ℂ =
            matchBlock _ u₁ u₂
        rw [map_smul, inner_smul_left, inner_smul_right, hX_self,
          inner_eq_zero_symm.mpr (hX_orth _ (bsub _).2 _ (bsub _).2), mul_zero, mul_zero,
          pauliX_apply_one_one, zero_mul]
        exact hmatch_zero
    · by_cases hs1 : s.val = 1
      · have hs_eq : s = 1 :=
          Fin.ext (hs1.trans (Nat.mod_eq_of_lt (by omega : 1 < 2 * (m + 1) + 1)).symm)
        rw [hs_eq]; change ⟪_, Y _⟫_ℂ = _
        rw [oddClifford_succ_one, pauliKron_apply_equiv]
        rcases ha1_cases with rfl | rfl <;> rcases ha2_cases with rfl | rfl
        · change ⟪(bsub (j1, u₁) : E), Y (bsub (j2, u₂) : E)⟫_ℂ = matchBlock _ u₁ u₂
          rw [hX_Y _ (bsub _).2, inner_smul_right, hX_orth _ (bsub _).2 _ (bsub _).2, mul_zero,
            pauliY_apply_zero_zero, zero_mul]
          exact hmatch_zero
        · change ⟪(bsub (j1, u₁) : E), Y (sgn u₂ • X (bsub (j2, u₂) : E))⟫_ℂ = matchBlock _ u₁ u₂
          rw [map_smul, inner_smul_right, hYx _ (bsub _).2, inner_smul_right, h_inner_b,
            pauliY_apply_zero_one]
          exact hmatch_sgn2 (-Complex.I)
        · change ⟪sgn u₁ • X (bsub (j1, u₁) : E), Y (bsub (j2, u₂) : E)⟫_ℂ = matchBlock _ u₁ u₂
          rw [inner_smul_left, hsgn_conj, hX_Y _ (bsub _).2, inner_smul_right,
            hX_inner _ (bsub _).2 _ (bsub _).2, h_inner_b, pauliY_apply_one_zero]
          exact hmatch_sgn Complex.I
        · change ⟪sgn u₁ • X (bsub (j1, u₁) : E), Y (sgn u₂ • X (bsub (j2, u₂) : E))⟫_ℂ =
              matchBlock _ u₁ u₂
          rw [map_smul, inner_smul_left, inner_smul_right, hYx _ (bsub _).2, inner_smul_right,
            inner_eq_zero_symm.mpr (hX_orth _ (bsub _).2 _ (bsub _).2), mul_zero, mul_zero,
            mul_zero, pauliY_apply_one_one, zero_mul]
          exact hmatch_zero
      · rw [oddClifford_succ_of_ne hs0 hs1, pauliKron_apply_equiv]
        let s' : Fin (2 * m + 1) := ⟨s.val - 2, by omega⟩
        have hs_rw : T s = T (shift s') := congrArg T (Fin.ext (by simp [shift, s']; omega))
        rw [hs_rw]
        rcases ha1_cases with rfl | rfl <;> rcases ha2_cases with rfl | rfl
        · change ⟪(bsub (j1, u₁) : E), T (shift s') (bsub (j2, u₂) : E)⟫_ℂ = _
          rw [pauliZ_apply_zero_zero, one_mul]; exact hbsub s' j1 j2 u₁ u₂
        · change ⟪(bsub (j1, u₁) : E),
            T (shift s') (sgn u₂ • X (bsub (j2, u₂) : E))⟫_ℂ = matchBlock _ u₁ u₂
          have hXT : T (shift s') (X (bsub (j2, u₂) : E)) =
              -(X (T (shift s') (bsub (j2, u₂) : E))) := by
            rw [hX_Tk s', neg_neg]
          rw [map_smul, inner_smul_right, hXT, inner_neg_right,
            hX_orth _ (bsub _).2 _ (hinv_Vp s' _ (bsub _).2), neg_zero, mul_zero,
            pauliZ_apply_zero_one, zero_mul]
          exact hmatch_zero
        · change ⟪sgn u₁ • X (bsub (j1, u₁) : E),
            T (shift s') (bsub (j2, u₂) : E)⟫_ℂ = matchBlock _ u₁ u₂
          rw [inner_smul_left, inner_eq_zero_symm.mpr
            (hX_orth _ (hinv_Vp s' _ (bsub _).2) _ (bsub _).2), mul_zero,
            pauliZ_apply_one_zero, zero_mul]
          exact hmatch_zero
        · change ⟪sgn u₁ • X (bsub (j1, u₁) : E),
            T (shift s') (sgn u₂ • X (bsub (j2, u₂) : E))⟫_ℂ = _
          have hXT : T (shift s') (X (bsub (j2, u₂) : E)) =
              -(X (T (shift s') (bsub (j2, u₂) : E))) := by
            rw [hX_Tk s', neg_neg]
          rw [map_smul, inner_smul_left, hsgn_conj, inner_smul_right, hXT, inner_neg_right,
            hX_inner _ (bsub _).2 _ (hinv_Vp s' _ (bsub _).2)]
          have hsub := hbsub s' j1 j2 u₁ u₂
          change sgn u₁ * (sgn u₂ * -⟪bsub (j1, u₁), (Tsub s') (bsub (j2, u₂))⟫_ℂ) = _
          rw [hsub, pauliZ_apply_one_one, neg_one_mul]
          rcases u₁ with k₁ | k₁ <;> rcases u₂ with k₂ | k₂ <;> simp only [sgn]
          · split_ifs <;> ring
          · ring
          · ring
          · split_ifs <;> ring

private lemma chirality_prod_props {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    ∀ (l : List (E →ₗ[ℂ] E)),
      (∀ F ∈ l, F.IsSymmetric) →
      (∀ F ∈ l, F ∘ₗ F = LinearMap.id) →
      l.Pairwise (fun F G ↦ F ∘ₗ G = -(G ∘ₗ F)) →
      let P : E →ₗ[ℂ] E := l.foldr (· ∘ₗ ·) LinearMap.id
      (∀ v w, ⟪P v, w⟫_ℂ = (-1 : ℂ) ^ (l.length * (l.length - 1) / 2) * ⟪v, P w⟫_ℂ) ∧
      (P ∘ₗ P = (-1 : ℂ) ^ (l.length * (l.length - 1) / 2) • LinearMap.id) ∧
      (∀ F ∈ l, F ∘ₗ P = (-1 : ℂ) ^ (l.length - 1) • (P ∘ₗ F))
  | [], _, _, _ => by
    refine ⟨fun v w ↦ by simp, by simp, fun F hF ↦ absurd hF List.not_mem_nil⟩
  | F :: l, hs, h2, hpw => by
    have hs_F : F.IsSymmetric := hs F List.mem_cons_self
    have h2_F : F ∘ₗ F = LinearMap.id := h2 F List.mem_cons_self
    have ih := chirality_prod_props l (fun G hG ↦ hs G (List.mem_cons_of_mem _ hG))
      (fun G hG ↦ h2 G (List.mem_cons_of_mem _ hG)) (List.pairwise_cons.mp hpw).2
    have hF_ac : ∀ G ∈ l, F ∘ₗ G = -(G ∘ₗ F) := (List.pairwise_cons.mp hpw).1
    let Pl : E →ₗ[ℂ] E := l.foldr (· ∘ₗ ·) LinearMap.id
    have hFP : F ∘ₗ Pl = (-1 : ℂ) ^ l.length • (Pl ∘ₗ F) := by
      clear ih
      have hgen : ∀ (l' : List (E →ₗ[ℂ] E)),
          (∀ G ∈ l', F ∘ₗ G = -(G ∘ₗ F)) →
          F ∘ₗ l'.foldr (· ∘ₗ ·) LinearMap.id =
            (-1 : ℂ) ^ l'.length • (l'.foldr (· ∘ₗ ·) LinearMap.id ∘ₗ F) := by
        intro l'
        induction l' with
        | nil => intro _; simp
        | cons G l'' ihl'' =>
          intro hGac
          have hFG : F ∘ₗ G = -(G ∘ₗ F) := hGac G List.mem_cons_self
          have ih_rec := ihl'' (fun H hH ↦ hGac H (List.mem_cons_of_mem _ hH))
          dsimp only [List.foldr_cons, List.length_cons]
          calc F ∘ₗ (G ∘ₗ l''.foldr (· ∘ₗ ·) LinearMap.id)
              = (F ∘ₗ G) ∘ₗ l''.foldr (· ∘ₗ ·) LinearMap.id := rfl
            _ = (-(G ∘ₗ F)) ∘ₗ l''.foldr (· ∘ₗ ·) LinearMap.id := by rw [hFG]
            _ = -(G ∘ₗ (F ∘ₗ l''.foldr (· ∘ₗ ·) LinearMap.id)) := by ext x; simp
            _ = -(G ∘ₗ ((-1 : ℂ) ^ l''.length • (l''.foldr (· ∘ₗ ·) LinearMap.id ∘ₗ F))) := by
                rw [ih_rec]
            _ = (-1 : ℂ) ^ (l''.length + 1) • ((G ∘ₗ l''.foldr (· ∘ₗ ·) LinearMap.id) ∘ₗ F) := by
                ext x; simp [pow_succ]
      exact hgen l hF_ac
    have hcomb : l.length + l.length * (l.length - 1) / 2 = (l.length + 1) * l.length / 2 := by
      rcases Nat.even_or_odd l.length with ⟨k, hk⟩ | ⟨k, hk⟩
      · rw [hk]
        rcases k with _ | k'
        · simp
        · rw [show k' + 1 + (k' + 1) = 2 * (k' + 1) by omega,
            show 2 * (k' + 1) - 1 = 2 * k' + 1 by omega,
            show 2 * (k' + 1) * (2 * k' + 1) = 2 * ((k' + 1) * (2 * k' + 1)) by ring,
            show (2 * (k' + 1) + 1) * (2 * (k' + 1)) = 2 * ((k' + 1) * (2 * k' + 3)) by ring,
            Nat.mul_div_right _ two_pos, Nat.mul_div_right _ two_pos]
          ring
      · rw [hk, show 2 * k + 1 - 1 = 2 * k by omega,
          show (2 * k + 1) * (2 * k) = 2 * ((2 * k + 1) * k) by ring,
          show (2 * k + 1 + 1) * (2 * k + 1) = 2 * ((k + 1) * (2 * k + 1)) by ring,
          Nat.mul_div_right _ two_pos, Nat.mul_div_right _ two_pos]
        ring
    have hP_def : (F :: l).foldr (· ∘ₗ ·) LinearMap.id = F ∘ₗ Pl := rfl
    refine ⟨fun v w ↦ ?_, ?_, fun G hG ↦ ?_⟩
    · rw [hP_def, LinearMap.comp_apply, hs_F (Pl v) w, ih.1 v (F w)]
      have hPl_w : ⟪v, Pl (F w)⟫_ℂ = (-1 : ℂ) ^ l.length * ⟪v, F (Pl w)⟫_ℂ := by
        have hc := LinearMap.congr_fun hFP w
        simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hc
        have hc' := congrArg (fun z ↦ (-1 : ℂ) ^ l.length • z) hc
        rw [smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul] at hc'
        rw [← hc', inner_smul_right]
      rw [hPl_w, ← mul_assoc, ← pow_add, add_comm (l.length * (l.length - 1) / 2) l.length,
        hcomb]
      simp
    · rw [hP_def]
      calc (F ∘ₗ Pl) ∘ₗ (F ∘ₗ Pl) = F ∘ₗ (Pl ∘ₗ F) ∘ₗ Pl := rfl
        _ = F ∘ₗ (((-1 : ℂ) ^ l.length • (F ∘ₗ Pl)) ∘ₗ Pl) := by
            rw [show Pl ∘ₗ F = (-1 : ℂ) ^ l.length • (F ∘ₗ Pl) by
              rw [hFP, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]]
        _ = (-1 : ℂ) ^ l.length • ((F ∘ₗ F) ∘ₗ (Pl ∘ₗ Pl)) := by
            ext x; simp [LinearMap.comp_apply, map_smul]
        _ = (-1 : ℂ) ^ l.length • ((-1 : ℂ) ^ (l.length * (l.length - 1) / 2) • LinearMap.id) := by
            rw [h2_F, LinearMap.id_comp, ih.2.1]
        _ = (-1 : ℂ) ^ ((l.length + 1) * l.length / 2) • LinearMap.id := by
            rw [smul_smul, ← pow_add, hcomb]
    · rcases List.mem_cons.mp hG with rfl | hG'
      · rw [hP_def]
        have hFF : G ∘ₗ (G ∘ₗ Pl) = Pl := by
          ext x; exact LinearMap.congr_fun h2_F (Pl x)
        have hFF2 : (G ∘ₗ Pl) ∘ₗ G = G ∘ₗ (Pl ∘ₗ G) := rfl
        have hc : Pl ∘ₗ G = (-1 : ℂ) ^ l.length • (G ∘ₗ Pl) := by
          rw [hFP, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]
        rw [hFF, hFF2, hc]
        ext x
        simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, smul_smul,
          List.length_cons, Nat.add_sub_cancel]
        have h2x : G (G (Pl x)) = Pl x := LinearMap.congr_fun h2_F (Pl x)
        rw [h2x, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]
      · rw [hP_def]
        have hFG := hF_ac G hG'; have hGl := ih.2.2 G hG'
        calc G ∘ₗ (F ∘ₗ Pl) = (G ∘ₗ F) ∘ₗ Pl := rfl
          _ = (-(F ∘ₗ G)) ∘ₗ Pl := by rw [← neg_neg (G ∘ₗ F), ← hFG]
          _ = -(F ∘ₗ (G ∘ₗ Pl)) := by ext x; simp
          _ = -(F ∘ₗ ((-1 : ℂ) ^ (l.length - 1) • (Pl ∘ₗ G))) := by rw [hGl]
          _ = (-1 : ℂ) ^ l.length • ((F ∘ₗ Pl) ∘ₗ G) := by
              rcases Nat.eq_zero_or_pos l.length with hl0 | hlpos
              · exact absurd (List.length_eq_zero_iff.mp hl0 ▸ hG') List.not_mem_nil
              · ext x
                simp only [LinearMap.neg_apply, LinearMap.comp_apply, LinearMap.smul_apply,
                  map_smul]
                have hlen : l.length = (l.length - 1) + 1 := by omega
                calc -((-1 : ℂ) ^ (l.length - 1) • F (Pl (G x)))
                    = ((-1 : ℂ) ^ (l.length - 1) * (-1 : ℂ)) • F (Pl (G x)) := by
                        rw [mul_neg_one, neg_smul]
                  _ = (-1 : ℂ) ^ l.length • F (Pl (G x)) := by
                        rw [← pow_succ, ← hlen]

private lemma chirality_extend_even {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (m : ℕ) (T : Fin (2 * m) → E →ₗ[ℂ] E)
    (hTs : ∀ j, (T j).IsSymmetric)
    (hT2 : ∀ j, T j ∘ₗ T j = LinearMap.id)
    (hTac : ∀ j k, j ≠ k → T j ∘ₗ T k = -(T k ∘ₗ T j)) :
    let P : Fin (2 * m + 1) → E →ₗ[ℂ] E := fun s ↦
      if hs : s.val < 2 * m then T ⟨s.val, hs⟩
      else (-Complex.I) ^ m • ((List.ofFn T).foldr (· ∘ₗ ·) LinearMap.id)
    (∀ j, (P j).IsSymmetric) ∧
    (∀ j, P j ∘ₗ P j = LinearMap.id) ∧
    (∀ j k, j ≠ k → P j ∘ₗ P k = -(P k ∘ₗ P j)) := by
  let l := List.ofFn T
  have hl_len : l.length = 2 * m := List.length_ofFn
  have hmem : ∀ F ∈ l, ∃ j, T j = F := fun F hF ↦ List.mem_ofFn.mp hF
  have hpw : l.Pairwise (fun F G ↦ F ∘ₗ G = -(G ∘ₗ F)) := by
    rw [List.pairwise_iff_get]; intro i j hij
    simp only [l, List.get_ofFn]
    exact hTac _ _ (Fin.ne_of_val_ne (by
      have hne : (i : ℕ) ≠ (j : ℕ) := Fin.val_inj.ne.mpr hij.ne
      simpa using hne))
  have hprops := chirality_prod_props l
    (fun F hF ↦ let ⟨j, hj⟩ := hmem F hF; hj ▸ hTs j)
    (fun F hF ↦ let ⟨j, hj⟩ := hmem F hF; hj ▸ hT2 j) hpw
  let Q : E →ₗ[ℂ] E := l.foldr (· ∘ₗ ·) LinearMap.id
  have hsign : (-1 : ℂ) ^ (l.length * (l.length - 1) / 2) = (-1 : ℂ) ^ m := by
    rw [hl_len]
    rcases m with _ | m'
    · simp
    · have hmul : (2 * (m' + 1)) * (2 * (m' + 1) - 1) =
          2 * ((m' + 1) * (2 * m' + 1)) := by
        rw [show 2 * (m' + 1) - 1 = 2 * m' + 1 by omega]; ring
      rw [hmul, Nat.mul_div_right _ two_pos, pow_mul']
      have hodd : (-1 : ℂ) ^ (2 * m' + 1) = -1 := by
        rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
      rw [hodd]
  have hconj_I : (starRingEnd ℂ) ((-Complex.I) ^ m) * (-1 : ℂ) ^ m = (-Complex.I) ^ m := by
    rw [map_pow, map_neg, Complex.conj_I, neg_neg, ← mul_pow]; congr 1; ring
  have hsq_I : (-Complex.I) ^ m * (-Complex.I) ^ m * (-1 : ℂ) ^ m = 1 := by
    rw [← mul_pow, ← mul_pow]
    have h1 : (-Complex.I) * (-Complex.I) * (-1 : ℂ) = 1 := by
      calc (-Complex.I) * (-Complex.I) * (-1 : ℂ) = -(Complex.I * Complex.I) := by ring
        _ = 1 := by rw [Complex.I_mul_I, neg_neg]
    rw [h1, one_pow]
  refine ⟨fun s ↦ ?_, fun s ↦ ?_, fun j k hjk ↦ ?_⟩
  · dsimp only; split_ifs with hs
    · exact hTs _
    · intro v w
      rw [LinearMap.smul_apply, LinearMap.smul_apply, inner_smul_left, inner_smul_right,
        hprops.1 v w, hsign]
      calc (starRingEnd ℂ) ((-Complex.I) ^ m) * ((-1 : ℂ) ^ m * ⟪v, Q w⟫_ℂ)
          = ((starRingEnd ℂ) ((-Complex.I) ^ m) * (-1 : ℂ) ^ m) * ⟪v, Q w⟫_ℂ := by ring
        _ = (-Complex.I) ^ m * ⟪v, Q w⟫_ℂ := by rw [hconj_I]
  · dsimp only; split_ifs with hs
    · exact hT2 _
    · ext x
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, LinearMap.id_apply]
      have hQ2 := LinearMap.congr_fun hprops.2.1 x
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] at hQ2
      rw [hQ2, hsign, smul_smul, smul_smul, hsq_I, one_smul]
  · dsimp only; split_ifs with hj hk hk
    · exact hTac _ _ (fun h ↦ hjk (Fin.ext (by have hv := congrArg Fin.val h; omega)))
    · have hTj := hprops.2.2 (T ⟨j.val, hj⟩) (List.mem_ofFn.mpr ⟨_, rfl⟩)
      have hodd : (-1 : ℂ) ^ (l.length - 1) = -1 := by
        rw [hl_len]
        rcases m with _ | m'
        · omega
        · rw [show 2 * (m' + 1) - 1 = 2 * m' + 1 by omega, pow_succ, pow_mul, neg_one_sq,
            one_pow, one_mul]
      rw [hodd, neg_one_smul] at hTj
      ext x
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.neg_apply, map_smul]
      have hTj_x := LinearMap.congr_fun hTj x
      simp only [LinearMap.comp_apply, LinearMap.neg_apply] at hTj_x
      rw [hTj_x, smul_neg]
    · have hTk := hprops.2.2 (T ⟨k.val, hk⟩) (List.mem_ofFn.mpr ⟨_, rfl⟩)
      have hodd : (-1 : ℂ) ^ (l.length - 1) = -1 := by
        rw [hl_len]
        rcases m with _ | m'
        · omega
        · rw [show 2 * (m' + 1) - 1 = 2 * m' + 1 by omega, pow_succ, pow_mul, neg_one_sq,
            one_pow, one_mul]
      rw [hodd, neg_one_smul] at hTk
      ext x
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.neg_apply, map_smul]
      have hTk_x := LinearMap.congr_fun hTk x
      simp only [LinearMap.comp_apply, LinearMap.neg_apply] at hTk_x
      change (-Complex.I) ^ m • Q ((T ⟨k.val, hk⟩) x) =
        -((-Complex.I) ^ m • (T ⟨k.val, hk⟩) (Q x))
      rw [← smul_neg, hTk_x, neg_neg]
    · exact absurd (Fin.ext (by omega)) hjk

private lemma clifford_rep_block_decomp {d r : ℕ} [NeZero r]
    {Γ : Fin d → Matrix (Fin r) (Fin r) ℂ} (hΓ : IsCliffordRep Γ)
    (A : Fin d → 𝒜) (lam : EuclideanSpace ℝ (Fin d)) :
    (IsUnit (spectralLocalizerWith Γ A lam) ↔ IsUnit (spectralLocalizer A lam)) ∧
    (norm '' spectrum ℂ (spectralLocalizerWith Γ A lam) =
      norm '' spectrum ℂ (spectralLocalizer A lam)) := by
  let m := d / 2
  have hT_props := (matrix_isCliffordRep_iff_toEuclideanLin Γ).mp hΓ
  have hP : ∃ P : Fin (2 * m + 1) → EuclideanSpace ℂ (Fin r) →ₗ[ℂ] EuclideanSpace ℂ (Fin r),
      (∀ j : Fin d, P ⟨j.val, by omega⟩ = (Γ j).toEuclideanLin) ∧
      (∀ j, (P j).IsSymmetric) ∧
      (∀ j, P j ∘ₗ P j = LinearMap.id) ∧
      (∀ j k, j ≠ k → P j ∘ₗ P k = -(P k ∘ₗ P j)) := by
    by_cases heven : d = 2 * m
    · let T0 : Fin (2 * m) → EuclideanSpace ℂ (Fin r) →ₗ[ℂ] EuclideanSpace ℂ (Fin r) :=
        fun j ↦ (Γ ⟨j.val, by omega⟩).toEuclideanLin
      have hce := chirality_extend_even m T0 (fun j ↦ hT_props.1 _) (fun j ↦ hT_props.2.1 _)
        (fun j k hjk ↦ hT_props.2.2 _ _ (fun h ↦ hjk (Fin.ext (by
          have hv := congrArg Fin.val h; exact hv))))
      refine ⟨fun s ↦ if hs : s.val < 2 * m then T0 ⟨s.val, hs⟩
        else (-Complex.I) ^ m • ((List.ofFn T0).foldr (· ∘ₗ ·) LinearMap.id),
        fun j ↦ ?_, hce.1, hce.2.1, hce.2.2⟩
      have hj2 : j.val < 2 * m := by omega
      simp only [hj2, ↓reduceDIte, T0, Fin.eta]
    · have hodd : d = 2 * m + 1 := by omega
      let T0 : Fin (2 * m + 1) → EuclideanSpace ℂ (Fin r) →ₗ[ℂ] EuclideanSpace ℂ (Fin r) :=
        fun j ↦ (Γ ⟨j.val, by omega⟩).toEuclideanLin
      exact ⟨T0, fun j ↦ by simp [T0, Fin.eta], fun j ↦ hT_props.1 _, fun j ↦ hT_props.2.1 _,
        fun j k hjk ↦ hT_props.2.2 _ _ (fun h ↦ hjk (Fin.ext (by
          have hv := congrArg Fin.val h; exact hv)))⟩
  rcases hP with ⟨P, hP_eq, hPs, hP2, hPac⟩
  obtain ⟨p, q, b, hb⟩ := linearIsometry_submatrix_fin P hPs hP2 hPac
  have hcard : Fintype.card (Fin (2 ^ m) × (Fin p ⊕ Fin q)) = Fintype.card (Fin r) := by
    have h1 := Module.finrank_eq_card_basis b.toBasis
    rw [finrank_euclideanSpace_fin] at h1
    rw [Fintype.card_fin]
    exact h1.symm
  have hpq : 0 < p + q := by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin] at hcard
    have hr : 0 < r := NeZero.pos r
    nlinarith [Nat.two_pow_pos m]
  let eFin : Fin (2 ^ m) × (Fin p ⊕ Fin q) ≃ Fin r := Fintype.equivOfCardEq hcard
  let b' := b.reindex eFin
  let U : Matrix (Fin r) (Fin r) ℂ :=
    (EuclideanSpace.basisFun (Fin r) ℂ).toBasis.toMatrix b'.toBasis
  have hU : U ∈ unitary (Matrix (Fin r) (Fin r) ℂ) :=
    (EuclideanSpace.basisFun (Fin r) ℂ).toMatrix_orthonormalBasis_mem_unitary b'
  have hconj (j : Fin d) :
      star U * Γ j * U = LinearMap.toMatrixOrthonormal b' (Γ j).toEuclideanLin := by
    have hstar : star U = b'.toBasis.toMatrix (EuclideanSpace.basisFun (Fin r) ℂ).toBasis := by
      have h_id : (star U) * U = 1 := hU.1
      have h_flip : U * b'.toBasis.toMatrix (EuclideanSpace.basisFun (Fin r) ℂ).toBasis = 1 :=
        Module.Basis.toMatrix_mul_toMatrix_flip _ _
      calc star U = star U * 1 := (Matrix.mul_one _).symm
        _ = star U * (U * b'.toBasis.toMatrix (EuclideanSpace.basisFun (Fin r) ℂ).toBasis) := by
            rw [h_flip]
        _ = (star U * U) * b'.toBasis.toMatrix (EuclideanSpace.basisFun (Fin r) ℂ).toBasis := by
            rw [Matrix.mul_assoc]
        _ = b'.toBasis.toMatrix (EuclideanSpace.basisFun (Fin r) ℂ).toBasis := by
            rw [h_id, Matrix.one_mul]
    rw [hstar]
    have hmat_std : Γ j = LinearMap.toMatrix (EuclideanSpace.basisFun (Fin r) ℂ).toBasis
        (EuclideanSpace.basisFun (Fin r) ℂ).toBasis (Γ j).toEuclideanLin := by
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]
    have hprod :
        b'.toBasis.toMatrix (EuclideanSpace.basisFun (Fin r) ℂ).toBasis *
          LinearMap.toMatrix (EuclideanSpace.basisFun (Fin r) ℂ).toBasis
            (EuclideanSpace.basisFun (Fin r) ℂ).toBasis (Γ j).toEuclideanLin *
          (EuclideanSpace.basisFun (Fin r) ℂ).toBasis.toMatrix b'.toBasis =
        LinearMap.toMatrix b'.toBasis b'.toBasis (Γ j).toEuclideanLin := by
      rw [basis_toMatrix_mul_linearMap_toMatrix, linearMap_toMatrix_mul_basis_toMatrix]
    conv_lhs =>
      arg 1; arg 2; rw [hmat_std]
    exact hprod
  let cU : CStarMatrix (Fin r) (Fin r) 𝒜 := cstarTensorMatrix (1 : 𝒜) U
  have hcU : cU ∈ unitary (CStarMatrix (Fin r) (Fin r) 𝒜) :=
    cstarTensorMatrix_mem_unitary (unitary 𝒜).one_mem hU
  let L0 := spectralLocalizerWith Γ A lam
  let L1 := spectralLocalizerWith (fun j ↦ star U * Γ j * U) A lam
  have hL1_conj : L1 = star cU * L0 * cU := by
    simp only [L0, L1, spectralLocalizerWith_def, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    calc cstarTensorMatrix (A j - algebraMap ℝ 𝒜 (lam.ofLp j)) (star U * Γ j * U)
        = (cstarTensorMatrix (1 : 𝒜) (star U) *
            cstarTensorMatrix (A j - algebraMap ℝ 𝒜 (lam.ofLp j)) (Γ j)) *
            cstarTensorMatrix (1 : 𝒜) U := by
          rw [cstarTensorMatrix_mul, cstarTensorMatrix_mul, one_mul, mul_one]
      _ = star cU * cstarTensorMatrix (A j - algebraMap ℝ 𝒜 (lam.ofLp j)) (Γ j) * cU := by
          simp [cU]
  let uC : (CStarMatrix (Fin r) (Fin r) 𝒜)ˣ :=
    ⟨cU, star cU, hcU.2, hcU.1⟩
  have hisUnit_conj : IsUnit L0 ↔ IsUnit L1 := by
    rw [hL1_conj]
    refine ⟨fun h ↦ (uC⁻¹.isUnit.mul h).mul uC.isUnit, fun h ↦ ?_⟩
    have h' : IsUnit (uC.1 * (star cU * L0 * cU) * uC⁻¹.1) := (uC.isUnit.mul h).mul uC⁻¹.isUnit
    have heq : uC.1 * (star cU * L0 * cU) * uC⁻¹.1 = L0 := by
      change cU * (star cU * L0 * cU) * star cU = L0
      calc cU * (star cU * L0 * cU) * star cU
          = (cU * star cU) * L0 * (cU * star cU) := by simp only [mul_assoc]
        _ = L0 := by rw [hcU.2, one_mul, mul_one]
    rwa [heq] at h'
  have hspec_conj : spectrum ℂ L1 = spectrum ℂ L0 := by
    ext z
    rw [spectrum.mem_iff, spectrum.mem_iff, not_iff_not, hL1_conj]
    have hsub : algebraMap ℂ _ z - star cU * L0 * cU =
        star cU * (algebraMap ℂ _ z - L0) * cU := by
      calc algebraMap ℂ _ z - star cU * L0 * cU
          = algebraMap ℂ _ z * (star cU * cU) - star cU * L0 * cU := by rw [hcU.1, mul_one]
        _ = star cU * (algebraMap ℂ _ z) * cU - star cU * L0 * cU := by
            rw [← mul_assoc, Algebra.commutes z (star cU)]
        _ = star cU * (algebraMap ℂ _ z - L0) * cU := by rw [mul_sub, sub_mul]
    rw [hsub]
    refine ⟨fun h ↦ ?_, fun h ↦ (uC⁻¹.isUnit.mul h).mul uC.isUnit⟩
    have h' := (uC.isUnit.mul h).mul uC⁻¹.isUnit
    have heq : uC.1 * (star cU * (algebraMap ℂ _ z - L0) * cU) * uC⁻¹.1 =
        algebraMap ℂ _ z - L0 := by
      change cU * (star cU * (algebraMap ℂ _ z - L0) * cU) * star cU = algebraMap ℂ _ z - L0
      calc cU * (star cU * (algebraMap ℂ _ z - L0) * cU) * star cU
          = (cU * star cU) * (algebraMap ℂ _ z - L0) * (cU * star cU) := by simp only [mul_assoc]
        _ = algebraMap ℂ _ z - L0 := by rw [hcU.2, one_mul, mul_one]
    rwa [heq] at h'
  let φ : CStarMatrix (Fin r) (Fin r) 𝒜 ≃⋆ₐ[ℂ]
      CStarMatrix (Fin (2 ^ m) × (Fin p ⊕ Fin q)) (Fin (2 ^ m) × (Fin p ⊕ Fin q)) 𝒜 :=
    CStarMatrix.reindexₐ ℂ 𝒜 eFin.symm
  let B : (Fin p ⊕ Fin q) → CStarMatrix (Fin (2 ^ m)) (Fin (2 ^ m)) 𝒜 := fun u ↦ match u with
    | Sum.inl _ => spectralLocalizer A lam
    | Sum.inr _ => -(spectralLocalizer A lam)
  have hsum_eval {n : Type} [Fintype n] [DecidableEq n] (s : Finset (Fin d))
      (f : Fin d → CStarMatrix n n 𝒜) (i j : n) :
      (∑ x ∈ s, f x) i j = ∑ x ∈ s, f x i j := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s' ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, CStarMatrix.add_apply, ih]
  have hφ_L1 : φ L1 = blockDiagStarAlgHom B := by
    ext ⟨i₁, u₁⟩ ⟨i₂, u₂⟩
    have hblock : ∀ j : Fin d,
        (star U * Γ j * U) (eFin (i₁, u₁)) (eFin (i₂, u₂)) =
          match u₁, u₂ with
          | Sum.inl k₁, Sum.inl k₂ => if k₁ = k₂ then stdGamma d j i₁ i₂ else 0
          | Sum.inr k₁, Sum.inr k₂ => if k₁ = k₂ then -(stdGamma d j i₁ i₂) else 0
          | _, _ => 0 := by
      intro j
      rw [hconj j, LinearMap.toMatrixOrthonormal_apply_apply]
      have hb1 : b' (eFin (i₁, u₁)) = b (i₁, u₁) := by
        rw [OrthonormalBasis.reindex_apply, Equiv.symm_apply_apply]
      have hb2 : b' (eFin (i₂, u₂)) = b (i₂, u₂) := by
        rw [OrthonormalBasis.reindex_apply, Equiv.symm_apply_apply]
      rw [hb1, hb2, ← hP_eq j, hb ⟨j.val, by omega⟩ i₁ i₂ u₁ u₂, stdGamma_def]
    have hφ_eval : (φ L1) (i₁, u₁) (i₂, u₂) =
        ∑ j : Fin d, ((star U * Γ j * U) (eFin (i₁, u₁)) (eFin (i₂, u₂))) •
          (A j - algebraMap ℝ 𝒜 (lam.ofLp j)) := by
      change L1 (eFin (i₁, u₁)) (eFin (i₂, u₂)) = _
      rw [show L1 = _ from spectralLocalizerWith_def _ _ _, hsum_eval Finset.univ]
      simp only [cstarTensorMatrix_apply]
    have hBD_eval : (blockDiagStarAlgHom B) (i₁, u₁) (i₂, u₂) =
        if u₁ = u₂ then B u₁ i₁ i₂ else 0 := by
      change Matrix.blockDiagonal (fun k ↦ CStarMatrix.ofMatrix.symm (B k)) (i₁, u₁) (i₂, u₂) = _
      rw [Matrix.blockDiagonal_apply]; split_ifs <;> rfl
    rw [hφ_eval, hBD_eval]
    simp_rw [hblock]
    rcases u₁ with k₁ | k₁ <;> rcases u₂ with k₂ | k₂
    · by_cases hk : k₁ = k₂
      · subst hk
        simp only [↓reduceIte, B, spectralLocalizer_def, spectralLocalizerWith_def]
        rw [hsum_eval Finset.univ]; simp only [cstarTensorMatrix_apply]
      · simp [hk]
    · simp
    · simp
    · by_cases hk : k₁ = k₂
      · subst hk
        simp only [↓reduceIte, neg_smul, Finset.sum_neg_distrib, B, CStarMatrix.neg_apply,
          spectralLocalizer_def, spectralLocalizerWith_def]
        rw [hsum_eval Finset.univ]; simp only [cstarTensorMatrix_apply]
      · simp [hk]
  have hisUnit_φ : IsUnit L1 ↔ IsUnit (blockDiagStarAlgHom B) := by
    rw [← hφ_L1]
    exact ⟨fun h ↦ h.map φ.toRingEquiv.toMonoidHom,
      fun h ↦ by simpa [φ] using h.map φ.symm.toRingEquiv.toMonoidHom⟩
  have hspec_φ : spectrum ℂ (blockDiagStarAlgHom B) = spectrum ℂ L1 := by
    rw [← hφ_L1]; exact AlgEquiv.spectrum_eq φ.toAlgEquiv L1
  have hisUnit_B : (∀ u : Fin p ⊕ Fin q, IsUnit (B u)) ↔ IsUnit (spectralLocalizer A lam) := by
    refine ⟨fun h ↦ ?_, fun h u ↦ ?_⟩
    · rcases Nat.eq_zero_or_pos p with hp0 | hppos
      · have hqpos : 0 < q := by omega
        simpa [B, IsUnit.neg_iff] using h (Sum.inr ⟨0, hqpos⟩)
      · exact h (Sum.inl ⟨0, hppos⟩)
    · rcases u with _ | _
      · exact h
      · simpa [B, IsUnit.neg_iff] using h
  have hspec_B : (norm '' spectrum ℂ (blockDiagStarAlgHom B)) =
      (norm '' spectrum ℂ (spectralLocalizer A lam)) := by
    rw [spectrum_blockDiagStarAlgHom]
    ext t; simp only [Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨z, ⟨u, hzu⟩, rfl⟩
      rcases u with _ | _
      · exact ⟨z, hzu, rfl⟩
      · change z ∈ spectrum ℂ (-(spectralLocalizer A lam)) at hzu
        rw [← spectrum.neg_eq, Set.mem_neg] at hzu
        exact ⟨-z, hzu, norm_neg z⟩
    · rintro ⟨z, hz, rfl⟩
      rcases Nat.eq_zero_or_pos p with hp0 | hppos
      · have hqpos : 0 < q := by omega
        refine ⟨-z, ⟨Sum.inr ⟨0, hqpos⟩, ?_⟩, norm_neg z⟩
        change -z ∈ spectrum ℂ (-(spectralLocalizer A lam))
        simpa [← spectrum.neg_eq] using hz
      · exact ⟨z, ⟨Sum.inl ⟨0, hppos⟩, hz⟩, rfl⟩
  refine ⟨hisUnit_conj.trans (hisUnit_φ.trans ((isUnit_blockDiagStarAlgHom B).trans hisUnit_B)), ?_⟩
  rw [← hspec_conj, ← hspec_φ, hspec_B]

/-- Representation independence of spectral localizer invertibility: for any two Clifford
representations $\Gamma : \mathrm{Fin}\,d \to M_r(\mathbb{C})$ and $\Gamma' : \mathrm{Fin}\,d \to
M_s(\mathbb{C})$ with $r, s \ge 1$, any $d$-tuple $A : \mathrm{Fin}\,d \to \mathcal{A}$, and any
$\boldsymbol{\lambda} \in \mathbb{R}^d$, $L_{\boldsymbol{\lambda}}^{\Gamma}(\mathbb{A})$ is
invertible if and only if $L_{\boldsymbol{\lambda}}^{\Gamma'}(\mathbb{A})$ is invertible. -/
theorem isUnit_spectralLocalizerWith_iff {d r s : ℕ} [NeZero r] [NeZero s]
    {Γ : Fin d → Matrix (Fin r) (Fin r) ℂ} (hΓ : IsCliffordRep Γ)
    {Γ' : Fin d → Matrix (Fin s) (Fin s) ℂ} (hΓ' : IsCliffordRep Γ')
    (A : Fin d → 𝒜) (lam : EuclideanSpace ℝ (Fin d)) :
    IsUnit (spectralLocalizerWith Γ A lam) ↔ IsUnit (spectralLocalizerWith Γ' A lam) :=
  (clifford_rep_block_decomp hΓ A lam).1.trans (clifford_rep_block_decomp hΓ' A lam).1.symm

/-- Membership in the Clifford spectrum tested against any Clifford representation $\Gamma$ of
nonzero dimension $r \ge 1$. -/
theorem mem_cliffordSpectrum_iff_not_isUnit_spectralLocalizerWith {d r : ℕ} [NeZero r]
    {Γ : Fin d → Matrix (Fin r) (Fin r) ℂ} (hΓ : IsCliffordRep Γ)
    (A : Fin d → 𝒜) (lam : EuclideanSpace ℝ (Fin d)) :
    lam ∈ cliffordSpectrum A ↔ ¬ IsUnit (spectralLocalizerWith Γ A lam) := by
  rw [mem_cliffordSpectrum_iff, spectralLocalizer_def,
    isUnit_spectralLocalizerWith_iff (isCliffordRep_stdGamma d) hΓ A lam]

/-- Representation independence of the set of spectral moduli $\{|z| : z \in
\sigma(L_{\boldsymbol{\lambda}}^{\Gamma}(\mathbb{A}))\}$ across all Clifford representations
$\Gamma, \Gamma'$ of nonzero dimensions $r, s \ge 1$. -/
theorem image_norm_spectrum_spectralLocalizerWith_eq {d r s : ℕ} [NeZero r] [NeZero s]
    {Γ : Fin d → Matrix (Fin r) (Fin r) ℂ} (hΓ : IsCliffordRep Γ)
    {Γ' : Fin d → Matrix (Fin s) (Fin s) ℂ} (hΓ' : IsCliffordRep Γ')
    (A : Fin d → 𝒜) (lam : EuclideanSpace ℝ (Fin d)) :
    (norm '' spectrum ℂ (spectralLocalizerWith Γ A lam)) =
      (norm '' spectrum ℂ (spectralLocalizerWith Γ' A lam)) :=
  (clifford_rep_block_decomp hΓ A lam).2.trans (clifford_rep_block_decomp hΓ' A lam).2.symm

/-! ### Orthogonal Group Action and Symmetry of the Clifford Spectrum -/

/-- The orthogonal matrix action $\hat{A}_j = \sum_s U_{j s} A_s$ on $d$-tuples of elements of a
unital $C^*$-algebra $\mathcal{A}$. -/
def orthogonalAct {d : ℕ} (U : Matrix (Fin d) (Fin d) ℝ) (A : Fin d → 𝒜) (j : Fin d) : 𝒜 :=
  ∑ s, U j s • A s

theorem orthogonalAct_def {d : ℕ} (U : Matrix (Fin d) (Fin d) ℝ) (A : Fin d → 𝒜) (j : Fin d) :
    orthogonalAct U A j = ∑ s, U j s • A s := by rfl

@[simp, grind =]
theorem orthogonalAct_apply {d : ℕ} (U : Matrix (Fin d) (Fin d) ℝ) (A : Fin d → 𝒜) (j : Fin d) :
    orthogonalAct U A j = ∑ s, U j s • A s := by rfl

/-- If each $A_s$ is self-adjoint, then every $\hat{A}_j = \sum_s U_{j s} A_s$ is self-adjoint. -/
theorem isSelfAdjoint_orthogonalAct {d : ℕ} (U : Matrix (Fin d) (Fin d) ℝ) {A : Fin d → 𝒜}
    (hA : ∀ s, IsSelfAdjoint (A s)) (j : Fin d) :
    IsSelfAdjoint (orthogonalAct U A j) := by
  rw [orthogonalAct_def, IsSelfAdjoint, star_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  change star (((U j s : ℝ) : ℂ) • A s) = ((U j s : ℝ) : ℂ) • A s
  rw [star_smul, Complex.star_def, Complex.conj_ofReal, (hA s).star_eq]

private lemma spectralLocalizer_orthogonalAct_eq {d : ℕ} (U : Matrix (Fin d) (Fin d) ℝ)
    (A : Fin d → 𝒜) (lam : EuclideanSpace ℝ (Fin d)) :
    spectralLocalizer (orthogonalAct U A) (Matrix.toEuclideanLin U lam) =
      spectralLocalizerWith (fun s ↦ ∑ j, ((U j s : ℝ) : ℂ) • stdGamma d j) A lam := by
  have htoEuc (j : Fin d) : (Matrix.toEuclideanLin U lam).ofLp j = ∑ s, U j s * lam.ofLp s := by
    simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
  have halg_lin (j : Fin d) :
      orthogonalAct U A j - algebraMap ℝ 𝒜 ((Matrix.toEuclideanLin U lam).ofLp j) =
        ∑ s, ((U j s : ℝ) : ℂ) • (A s - algebraMap ℝ 𝒜 (lam.ofLp s)) := by
    rw [orthogonalAct_def, htoEuc j, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have h1 : (U j s : ℝ) • A s = ((U j s : ℝ) : ℂ) • A s := rfl
    have h2 : algebraMap ℝ 𝒜 (U j s * lam.ofLp s) =
        ((U j s : ℝ) : ℂ) • algebraMap ℝ 𝒜 (lam.ofLp s) := by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
      change ((U j s * lam.ofLp s : ℝ) : ℂ) • (1 : 𝒜) =
        ((U j s : ℝ) : ℂ) • (((lam.ofLp s : ℝ) : ℂ) • (1 : 𝒜))
      rw [Complex.ofReal_mul, smul_smul]
    rw [h1, h2, ← smul_sub]
  simp only [spectralLocalizer_def, spectralLocalizerWith_def]
  simp_rw [halg_lin, cstarTensorMatrix_sum_left, cstarTensorMatrix_smul_left,
    ← cstarTensorMatrix_smul_right]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← cstarTensorMatrix_sum_right]

/-- Orthogonal equivariance of the Clifford spectrum: for $U \in O(d)$ and any $d$-tuple
$A : \mathrm{Fin}\,d \to \mathcal{A}$,
$\boldsymbol{\lambda} \in \Lambda(\mathbb{A}) \iff U\boldsymbol{\lambda} \in
\Lambda(\hat{\mathbb{A}})$. -/
theorem mem_cliffordSpectrum_orthogonalAct_iff {d : ℕ} {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ) (A : Fin d → 𝒜)
    (lam : EuclideanSpace ℝ (Fin d)) :
    lam ∈ cliffordSpectrum A ↔
      Matrix.toEuclideanLin U lam ∈ cliffordSpectrum (orthogonalAct U A) := by
  have hΓ' : IsCliffordRep (fun s ↦ ∑ j, ((U j s : ℝ) : ℂ) • stdGamma d j) :=
    (isCliffordRep_stdGamma d).orthogonalGroup_act_of_mem hU
  rw [mem_cliffordSpectrum_iff, mem_cliffordSpectrum_iff, not_iff_not,
    spectralLocalizer_orthogonalAct_eq U A lam, spectralLocalizer_def]
  exact isUnit_spectralLocalizerWith_iff (isCliffordRep_stdGamma d) hΓ' A lam

/-- For $U \in O(d)$ and self-adjoint $A_1, \dots, A_d \in \mathcal{A}$, each
$\hat{A}_j = \sum_s U_{j s} A_s$ is self-adjoint and
$\boldsymbol{\lambda} \in \Lambda(\mathbb{A}) \iff U\boldsymbol{\lambda} \in
\Lambda(\hat{\mathbb{A}})$. -/
theorem isSelfAdjoint_orthogonalAct_and_mem_cliffordSpectrum_iff {d : ℕ}
    {U : Matrix (Fin d) (Fin d) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {A : Fin d → 𝒜} (hA : ∀ j, IsSelfAdjoint (A j)) (lam : EuclideanSpace ℝ (Fin d)) :
    (∀ j, IsSelfAdjoint (orthogonalAct U A j)) ∧
      (lam ∈ cliffordSpectrum A ↔
        Matrix.toEuclideanLin U lam ∈ cliffordSpectrum (orthogonalAct U A)) :=
  ⟨isSelfAdjoint_orthogonalAct U hA, mem_cliffordSpectrum_orthogonalAct_iff hU A lam⟩

/-- Spectral-modulus invariance under $O(d)$ orthogonal transformation:
$\{|z| : z \in \sigma(L_{U\boldsymbol{\lambda}}(\hat{\mathbb{A}}))\} =
\{|z| : z \in \sigma(L_{\boldsymbol{\lambda}}(\mathbb{A}))\}$. -/
theorem image_norm_spectrum_spectralLocalizer_orthogonalAct {d : ℕ}
    {U : Matrix (Fin d) (Fin d) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (A : Fin d → 𝒜) (lam : EuclideanSpace ℝ (Fin d)) :
    (norm '' spectrum ℂ (spectralLocalizer (orthogonalAct U A) (Matrix.toEuclideanLin U lam))) =
      (norm '' spectrum ℂ (spectralLocalizer A lam)) := by
  have hΓ' : IsCliffordRep (fun s ↦ ∑ j, ((U j s : ℝ) : ℂ) • stdGamma d j) :=
    (isCliffordRep_stdGamma d).orthogonalGroup_act_of_mem hU
  rw [spectralLocalizer_orthogonalAct_eq U A lam, spectralLocalizer_def]
  exact image_norm_spectrum_spectralLocalizerWith_eq hΓ' (isCliffordRep_stdGamma d) A lam

/-- Orthogonal symmetry of the Clifford spectrum: if $U \in O(d)$ and there exists a unitary
$Q \in \mathcal{A}$ with $Q \hat{A}_j Q^* = A_j$ for all $j$, then
$\boldsymbol{\lambda} \in \Lambda(\mathbb{A}) \iff U\boldsymbol{\lambda} \in
\Lambda(\mathbb{A})$. -/
theorem mem_cliffordSpectrum_toEuclideanLin_iff {d : ℕ} {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ) {A : Fin d → 𝒜}
    (hQ : ∃ Q ∈ unitary 𝒜, ∀ j, Q * orthogonalAct U A j * star Q = A j)
    (lam : EuclideanSpace ℝ (Fin d)) :
    lam ∈ cliffordSpectrum A ↔ Matrix.toEuclideanLin U lam ∈ cliffordSpectrum A := by
  rcases hQ with ⟨Q, hQu, hQ_conj⟩
  rw [mem_cliffordSpectrum_orthogonalAct_iff hU A lam]
  have hconj : cliffordSpectrum (fun j ↦ Q * orthogonalAct U A j * star Q) =
      cliffordSpectrum (orthogonalAct U A) :=
    cliffordSpectrum_conj_of_mem_unitary hQu (orthogonalAct U A)
  have heq : (fun j ↦ Q * orthogonalAct U A j * star Q) = A := funext hQ_conj
  rw [heq] at hconj; rw [hconj]

end RepresentationAndSymmetry

end Papers.arxiv_2402_15934
