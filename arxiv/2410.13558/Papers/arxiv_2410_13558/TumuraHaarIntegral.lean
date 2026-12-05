module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoming Wang, "An explicit formula for
   zonal polynomials", arXiv:2410.13558, https://arxiv.org/abs/2410.13558. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_13558/README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2410_13558.OrthogonalPolar
public import Papers.arxiv_2410_13558.TumuraHaarCoordinates
public import TauCeti.Geometry.Euclidean.Volume.OrthogonalGroup
public import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.BlockSucc

import TauCeti.Data.Fin.Basic
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Measure.Haar.Unique

/-!
# Tumura's Haar Integration Formula on `O(n)` and `SO(n)` and Characteristic Manifold Volume

Formalizes Theorem 3.2 (Section 3.2, lines 274, 290–326) on both `O(n)` and `SO(n)`, canonical
bridges to `TauCeti.orthogonalBlockSucc` and `Matrix.householder`, and the characteristic manifold
volume formula (Section 5, line 555, Eq. (5.1)) of Haoming Wang, *An explicit formula for zonal
polynomials* (`arXiv:2410.13558`, `CC0 1.0`).

## Main declarations

* `Papers.arxiv_2410_13558.blockFrontOrth`,
  `Papers.arxiv_2410_13558.blockFront_orth_eq_conj_orthogonalBlockSucc`: orthogonal block
  embedding and conjugation bridge to `TauCeti.orthogonalBlockSucc ℝ n`.
* `Papers.arxiv_2410_13558.householder_mem_orthogonalGroup`,
  `Papers.arxiv_2410_13558.householder_sub_toEuclideanLin`,
  `Papers.arxiv_2410_13558.householder_firstCol_mulVec_single_zero`: bridges to
  `Matrix.householder` providing explicit orthogonal sections on `Sᵐ`.
* `Papers.arxiv_2410_13558.tumura_orth_integral_formula`,
  `Papers.arxiv_2410_13558.tumura_orth_prob_integral_formula`: Tumura's Haar integration formula
  on `O(n)` in Givens–reflection coordinates (Theorem 3.2).
* `Papers.arxiv_2410_13558.det_orthogonalParamProd_eq`,
  `Papers.arxiv_2410_13558.det_orthogonalParamProd_eq_one_iff`,
  `Papers.arxiv_2410_13558.tumura_orth_SO_integral_formula`,
  `Papers.arxiv_2410_13558.tumura_orth_SO_prob_integral_formula`: determinant parity of
  `orthogonalParamProd` and Tumura's Haar integration formula restricted to `SO(n)`.
* `Papers.arxiv_2410_13558.characteristicManifoldVol`,
  `Papers.arxiv_2410_13558.characteristicManifoldVol_eq_orthogonalGroupVolume_div_two_pow`,
  `Papers.arxiv_2410_13558.characteristicManifoldVol_pos`:
  volume `V(ℭ_II) = π^{n(n+1)/4} / ∏_{i=1}^n Γ((n + 1 - i)/2) = vol(O(n)) / 2^n` of Hua's
  characteristic manifold (Section 5, Eq. (5.1)).

## Source correspondence

* `inventiones.tex` Section 3.2 (lines 274, 290–326):
  * Theorem 3.2: `tumura_orth_integral_formula`, `tumura_orth_prob_integral_formula`,
    `det_orthogonalParamProd_eq`, `tumura_orth_SO_integral_formula`,
    `tumura_orth_SO_prob_integral_formula`.
* `inventiones.tex` Section 5 (line 555, Eq. (5.1)):
  * `characteristicManifoldVol`, `characteristicManifoldVol_eq_orthogonalGroupVolume_div_two_pow`,
    `characteristicManifoldVol_pos`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2410_13558

open MeasureTheory Metric Set
open scoped ENNReal Matrix

/-! ### Section 1: Block embedding and Householder section bridges -/

section Bridges

private abbrev Euc (k : ℕ) := EuclideanSpace ℝ (Fin k)
private noncomputable abbrev Sph (k : ℕ) := sphere (0 : Euc k) 1
private abbrev Orth (k : ℕ) := Matrix.orthogonalGroup (Fin k) ℝ
private abbrev Mat (k : ℕ) := Matrix (Fin k) (Fin k) ℝ

private lemma coordRefl_def (n : ℕ) (i : Fin n) :
    coordRefl n i = Matrix.diagonal fun j ↦ if j = i then (-1 : ℝ) else 1 := rfl
private lemma sphVec_zero (φ : Fin 0 → ℝ) : sphVec 0 φ = fun _ ↦ 1 := rfl
private lemma blockFront_apply {n : ℕ} (M : Mat n) (r c : Fin (n + 1)) :
    blockFront M r c =
      Fin.cases (Fin.cases 1 (fun _ ↦ 0) c) (fun r' ↦ Fin.cases 0 (fun c' ↦ M r' c') c) r := rfl
private lemma mem_sphereAngleBox_iff {m : ℕ} {φ : Fin m → ℝ} :
    φ ∈ sphereAngleBox m ↔ ∀ j : Fin m,
      if j.1 + 1 < m then φ j ∈ Set.Ico 0 Real.pi else φ j ∈ Set.Ico 0 (2 * Real.pi) := Iff.rfl
private lemma mem_tumuraAngleBox_iff {n : ℕ} {θ : Fin n → Fin n → ℝ} :
    θ ∈ tumuraAngleBox n ↔ ∀ i j : Fin n,
      if i.1 ≤ j.1 ∧ j.1 + 1 < n - 1 then θ i j ∈ Set.Ico 0 Real.pi
      else if i.1 ≤ j.1 ∧ j.1 + 1 = n - 1 then θ i j ∈ Set.Ico 0 (2 * Real.pi)
      else θ i j ∈ Set.Ico 0 1 := Iff.rfl
private lemma givensRot_apply (n : ℕ) (i : Fin (n - 1)) (θ : ℝ) (r c : Fin n) :
    givensRot n i θ r c = if r.1 = i.1 ∧ c.1 = i.1 then Real.cos θ
      else if r.1 = i.1 ∧ c.1 = i.1 + 1 then Real.sin θ
      else if r.1 = i.1 + 1 ∧ c.1 = i.1 then -Real.sin θ
      else if r.1 = i.1 + 1 ∧ c.1 = i.1 + 1 then Real.cos θ
      else if r = c then 1 else 0 := rfl
private lemma givensBlock_def (n : ℕ) (i : Fin n) (εᵢ : Bool) (θ : Fin n → Fin n → ℝ) :
    givensBlock n i εᵢ θ =
      (if εᵢ then coordRefl n i else 1) *
        ((List.finRange (n - 1)).drop i.1).foldr
          (fun j acc ↦ acc * givensRot n j (θ i ⟨j.1, by omega⟩)) 1 := rfl

private lemma blockFront_one (n : ℕ) : blockFront (1 : Mat n) = 1 := by
  ext r c; refine Fin.cases ?_ (fun _ ↦ ?_) r <;> refine Fin.cases ?_ (fun _ ↦ ?_) c <;>
    simp [blockFront_apply, Matrix.one_apply, Fin.succ_ne_zero, eq_comm]

private lemma blockFront_mul {n : ℕ} (A B : Mat n) :
    blockFront (A * B) = blockFront A * blockFront B := by
  ext r c; simp only [Matrix.mul_apply, blockFront_apply]
  refine Fin.cases ?_ (fun _ ↦ ?_) r <;> refine Fin.cases ?_ (fun _ ↦ ?_) c <;>
    simp [Fin.sum_univ_succ]

private lemma blockFront_transpose {n : ℕ} (A : Mat n) : (blockFront A)ᵀ = blockFront Aᵀ := by
  ext r c; simp only [Matrix.transpose_apply, blockFront_apply]
  refine Fin.cases ?_ (fun _ ↦ ?_) r <;> refine Fin.cases ?_ (fun _ ↦ ?_) c <;> simp

private lemma blockFront_mem_orthogonalGroup_iff {n : ℕ} {M : Mat n} :
    blockFront M ∈ Orth (n + 1) ↔ M ∈ Orth n := by
  rw [Matrix.mem_orthogonalGroup_iff', Matrix.mem_orthogonalGroup_iff']
  change (blockFront M)ᵀ * blockFront M = 1 ↔ Mᵀ * M = 1
  rw [blockFront_transpose, ← blockFront_mul, ← blockFront_one]
  refine ⟨fun h ↦ ?_, fun h ↦ congrArg blockFront h⟩
  ext i j; simpa [blockFront_apply] using congrFun (congrFun h i.succ) j.succ

/-- Upper-left `1`-bordered orthogonal embedding `O(n) → O(n + 1)`. -/
def blockFrontOrth {n : ℕ} (h : Matrix.orthogonalGroup (Fin n) ℝ) :
    Matrix.orthogonalGroup (Fin (n + 1)) ℝ :=
  ⟨blockFront (h : Matrix (Fin n) (Fin n) ℝ), blockFront_mem_orthogonalGroup_iff.mpr h.2⟩

@[simp]
theorem coe_blockFrontOrth {n : ℕ} (h : Matrix.orthogonalGroup (Fin n) ℝ) :
    (blockFrontOrth h : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) =
      blockFront (h : Matrix (Fin n) (Fin n) ℝ) := by
  rfl

theorem blockFrontOrth_apply {n : ℕ} (h : Matrix.orthogonalGroup (Fin n) ℝ) (r c : Fin (n + 1)) :
    (blockFrontOrth h : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) r c =
      blockFront (h : Matrix (Fin n) (Fin n) ℝ) r c := by
  rfl

private lemma blockFrontOrth_mul {n : ℕ} (h₁ h₂ : Orth n) :
    blockFrontOrth (h₁ * h₂) = blockFrontOrth h₁ * blockFrontOrth h₂ :=
  Subtype.ext (blockFront_mul _ _)

/-- Conjugation bridge relating `blockFrontOrth` to `TauCeti.orthogonalBlockSucc ℝ n` via the
cyclic shift permutation `(finRotate (n + 1)).symm`. -/
theorem blockFront_orth_eq_conj_orthogonalBlockSucc {n : ℕ}
    (h : Matrix.orthogonalGroup (Fin n) ℝ) :
    blockFrontOrth h =
      ⟨Equiv.Perm.permMatrix ℝ (finRotate (n + 1)).symm,
        Matrix.permMatrix_mem_orthogonalGroup ℝ _⟩ *
        TauCeti.orthogonalBlockSucc ℝ n h *
        ⟨Equiv.Perm.permMatrix ℝ (finRotate (n + 1)).symm,
          Matrix.permMatrix_mem_orthogonalGroup ℝ _⟩⁻¹ := by
  apply Subtype.ext
  have hinv :
      ((⟨Equiv.Perm.permMatrix ℝ (finRotate (n + 1)).symm,
          Matrix.permMatrix_mem_orthogonalGroup ℝ _⟩⁻¹ :
        Matrix.orthogonalGroup (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) =
        (Equiv.Perm.permMatrix ℝ (finRotate (n + 1)).symm)ᵀ := by
    simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  simp only [coe_blockFrontOrth, Submonoid.coe_mul, TauCeti.coe_orthogonalBlockSucc, hinv]
  exact blockFront_eq_conj_blockSucc (h : Matrix (Fin n) (Fin n) ℝ)

/-- Every real Householder reflection `Matrix.householder v` belongs to
`Matrix.orthogonalGroup I ℝ`. -/
theorem householder_mem_orthogonalGroup {I : Type*} [Fintype I] [DecidableEq I]
    (v : EuclideanSpace ℝ I) :
    Matrix.householder v ∈ Matrix.orthogonalGroup I ℝ :=
  Matrix.householder_mem_unitaryGroup v

/-- For any two vectors `x, y : EuclideanSpace ℝ I` of equal norm, the Householder reflection
`Matrix.householder (x - y)` maps `x` to `y`. -/
theorem householder_sub_toEuclideanLin {I : Type*} [Fintype I] [DecidableEq I]
    {x y : EuclideanSpace ℝ I} (hxy : ‖x‖ = ‖y‖) :
    (Matrix.householder (x - y)).toEuclideanLin x = y := by
  have horth : inner ℝ (x - y) (x + y) = 0 := by
    rw [inner_sub_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, real_inner_comm y x, hxy]
    ring
  have hx : x = (2 : ℝ)⁻¹ • ((x + y) + (x - y)) := by
    ext i; simp; ring
  calc
    (Matrix.householder (x - y)).toEuclideanLin x =
        (Matrix.householder (x - y)).toEuclideanLin ((2 : ℝ)⁻¹ • ((x + y) + (x - y))) :=
      congrArg (Matrix.householder (x - y)).toEuclideanLin hx
    _ = (2 : ℝ)⁻¹ • ((x + y) + -(x - y)) := by
      rw [map_smul, map_add, Matrix.householder_toEuclideanLin_of_inner_eq_zero horth,
        Matrix.householder_toEuclideanLin_self]
    _ = y := by ext i; simp; ring

/-- The Householder reflection `Matrix.householder (e₀ - u)` sends the first standard basis vector
`e₀` to any unit vector `u ∈ Sᵐ`. -/
theorem householder_firstCol_mulVec_single_zero (m : ℕ)
    (u : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    Matrix.householder (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ) - u.1) *ᵥ
        Pi.single 0 1 =
      (u : EuclideanSpace ℝ (Fin (m + 1))).ofLp := by
  have hnorm : ‖EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)‖ = ‖u.1‖ := by
    rw [PiLp.norm_single, norm_one, mem_sphere_zero_iff_norm.mp u.2]
  have hlin := congrArg WithLp.ofLp (householder_sub_toEuclideanLin hnorm)
  have hsingle : (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)).ofLp =
      (Pi.single 0 1 : Fin (m + 1) → ℝ) := by
    ext r; simp [EuclideanSpace.single, Pi.single_apply]
  have hmul :
      ((Matrix.householder (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ) - u.1)).toEuclideanLin
        (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ))).ofLp =
      Matrix.householder (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ) - u.1) *ᵥ
        Pi.single 0 1 := by
    ext r
    simp [Matrix.toEuclideanLin]
  exact hmul.symm.trans hlin

end Bridges

/-! ### Section 2: Tumura's Haar integration formula on `O(n)` (Theorem 3.2) -/

section TumuraHaarIntegral

private noncomputable def rotateSphereFirst (m : ℕ) (g : Orth (m + 1)) :
    Sph (m + 1) → Sph (m + 1) :=
  Subtype.map (Matrix.UnitaryGroup.toLinearIsometryEquiv g) fun _ hx ↦ by
    rwa [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, ← mem_sphere_zero_iff_norm]

private lemma measurePreserving_rotateSphereFirst (m : ℕ) (g : Orth (m + 1)) :
    MeasurePreserving (rotateSphereFirst m g)
      (volume : Measure (Euc (m + 1))).toSphere (volume : Measure (Euc (m + 1))).toSphere :=
  ⟨(Matrix.UnitaryGroup.toLinearIsometryEquiv g).continuous.measurable.subtype_map _, by
    rw [rotateSphereFirst, LinearIsometryEquiv.map_toSphere,
      (Matrix.UnitaryGroup.toLinearIsometryEquiv g).measurePreserving.map_eq]⟩

private noncomputable def signSphere {m : ℕ} (b : Bool) (u : Sph (m + 1)) : Sph (m + 1) :=
  if b then rotateSphereFirst m (coordReflOrth (m + 1) 0) u else u

private lemma map_signed_sphUnitVec_eq_toSphere (m : ℕ) (hm : 1 ≤ m) (ε₀ : Bool) :
    ((volume.restrict (sphereAngleBox m)).withDensity
        (fun φ ↦ ENNReal.ofReal (sphJacobian m φ))).map
        (fun φ ↦ signSphere ε₀ (sphUnitVec m φ)) =
      (volume : Measure (Euc (m + 1))).toSphere := by
  cases ε₀
  · simpa [signSphere] using map_sphUnitVec_eq_toSphere m hm
  · have hmp := measurePreserving_rotateSphereFirst m (coordReflOrth (m + 1) 0)
    rw [show (fun φ : Fin m → ℝ ↦ signSphere true (sphUnitVec m φ)) =
          rotateSphereFirst m (coordReflOrth (m + 1) 0) ∘ sphUnitVec m from rfl,
      ← Measure.map_map hmp.measurable (continuous_sphUnitVec m).measurable,
      map_sphUnitVec_eq_toSphere m hm, hmp.map_eq]

private lemma toSphere_fin_one_eq_add_dirac :
    (volume : Measure (Euc 1)).toSphere =
      Measure.dirac (sphUnitVec 0 (fun _ ↦ 0)) + Measure.dirac (-sphUnitVec 0 (fun _ ↦ 0)) := by
  let u₀ : Sph 1 := sphUnitVec 0 (fun _ ↦ 0)
  have huniv_eq : (Set.univ : Set (Sph 1)) = {u₀, -u₀} := by
    ext u; simp only [mem_univ, mem_insert_iff, mem_singleton_iff, true_iff]
    rcases sq_eq_one_iff.mp (by simpa using sphere_ofLp_norm_sq u : (u.1.ofLp 0) ^ 2 = 1) with
      h1 | hm1
    · left; ext r; fin_cases r; simp [u₀, sphUnitVec_coe_ofLp, sphVec_zero, h1]
    · right; ext r; fin_cases r; simp [u₀, sphUnitVec_coe_ofLp, sphVec_zero, hm1]
  have hne : u₀ ≠ -u₀ := fun h ↦ by
    have h0 := congrArg (fun x : Sph 1 ↦ x.1.ofLp 0) h
    simp [u₀, sphUnitVec_coe_ofLp, sphVec_zero] at h0; norm_num at h0
  let negSph : Sph 1 → Sph 1 :=
    Subtype.map (LinearIsometryEquiv.neg ℝ (E := Euc 1)) fun x hx ↦ by simpa using hx
  have hmass_eq : (volume : Measure (Euc 1)).toSphere {-u₀} =
      (volume : Measure (Euc 1)).toSphere {u₀} := by
    have h := congrArg (fun μ : Measure (Sph 1) ↦ μ {u₀})
      (by rw [LinearIsometryEquiv.map_toSphere,
            (LinearIsometryEquiv.neg ℝ).measurePreserving.map_eq] :
        ((volume : Measure (Euc 1)).toSphere).map negSph = _)
    have hcont : Continuous negSph :=
      Continuous.subtype_mk ((LinearIsometryEquiv.neg ℝ).continuous.comp continuous_subtype_val) _
    rwa [Measure.map_apply hcont.measurable (measurableSet_singleton u₀),
      show negSph ⁻¹' {u₀} = {-u₀} by
        ext u; simp only [mem_preimage, mem_singleton_iff, Subtype.ext_iff, negSph, Subtype.map]
        exact neg_eq_iff_eq_neg] at h
  have huniv_mass : (volume : Measure (Euc 1)).toSphere Set.univ = 2 := by
    rw [TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace_fin, Nat.cast_one,
      Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow,
      mul_div_cancel_right₀ _ (Real.sqrt_pos.2 Real.pi_pos).ne']; norm_num
  have hsum : (volume : Measure (Euc 1)).toSphere {u₀} +
      (volume : Measure (Euc 1)).toSphere {-u₀} = 2 := by
    rw [← measure_union (Set.disjoint_singleton.mpr hne) (measurableSet_singleton (-u₀)),
      ← Set.insert_eq, ← huniv_eq, huniv_mass]
  have hu₀_mass : (volume : Measure (Euc 1)).toSphere {u₀} = 1 := by
    rw [hmass_eq, ← two_mul] at hsum
    exact (ENNReal.mul_right_inj two_ne_zero (by norm_num)).mp
      (hsum.trans (mul_one (2 : ℝ≥0∞)).symm)
  ext S hS
  rw [show (volume : Measure (Euc 1)).toSphere S =
      (volume : Measure (Euc 1)).toSphere (Set.univ ∩ S) by rw [Set.univ_inter],
    huniv_eq, Set.insert_eq, Set.union_inter_distrib_right,
    measure_union
      ((Set.disjoint_singleton.mpr hne).mono Set.inter_subset_left Set.inter_subset_left)
      ((measurableSet_singleton (-u₀)).inter hS),
    add_apply, Measure.dirac_apply' _ hS, Measure.dirac_apply' _ hS]
  by_cases h1 : u₀ ∈ S <;> by_cases h2 : -u₀ ∈ S <;>
    simp [u₀, h1, h2, hu₀_mass, hmass_eq.trans hu₀_mass, Set.singleton_inter_of_notMem]

private lemma exists_blockFrontOrth_of_mulVec_zero {n : ℕ} (g : Orth (n + 1))
    (hcol : (g : Mat (n + 1)) *ᵥ Pi.single 0 1 = Pi.single 0 1) :
    ∃ h : Orth n, blockFrontOrth h = g := by
  let P : Orth (n + 1) :=
    ⟨Equiv.Perm.permMatrix ℝ (finRotate (n + 1)).symm,
      Matrix.permMatrix_mem_orthogonalGroup ℝ _⟩
  have hP_last : (P : Mat (n + 1)) *ᵥ Pi.single (Fin.last n) 1 = Pi.single 0 1 := by
    ext r
    simp only [P, Equiv.Perm.permMatrix, Matrix.mulVec_single_one, Matrix.col_apply,
      PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq,
      Pi.single_apply]
    have hiff : (finRotate (n + 1)).symm r = Fin.last n ↔ r = 0 := by
      rw [← Fin.finRotate_symm_zero (m := n)]
      exact (finRotate (n + 1)).symm.injective.eq_iff
    by_cases hr : r = 0
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hiff.mpr hr) h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hr h)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hr (hiff.mp h))),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hr h))]
  have hP_inv_zero : ((P⁻¹ : Orth (n + 1)) : Mat (n + 1)) *ᵥ Pi.single 0 1 =
      Pi.single (Fin.last n) 1 := by
    have hmul : ((P⁻¹ : Orth (n + 1)) : Mat (n + 1)) * (P : Mat (n + 1)) = 1 := by
      simpa only [Submonoid.coe_mul,
        Submonoid.coe_one] using congrArg Subtype.val (inv_mul_cancel P)
    rw [← hP_last, Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
  have hfix : ((P⁻¹ * g * P : Orth (n + 1)) : Mat (n + 1)) *ᵥ Pi.single (Fin.last n) 1 =
      Pi.single (Fin.last n) 1 := by
    rw [Submonoid.coe_mul, Submonoid.coe_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      hP_last, hcol, hP_inv_zero]
  obtain ⟨h, hh⟩ := (TauCeti.exists_orthogonalBlockSucc_eq_iff_mulVec_single
    (k := ℝ) (n := n) (P⁻¹ * g * P)).mpr hfix
  refine ⟨h, ?_⟩
  rw [blockFront_orth_eq_conj_orthogonalBlockSucc, hh]
  change P * (P⁻¹ * g * P) * P⁻¹ = g
  group

private noncomputable def firstColSection (m : ℕ) (u : Sph (m + 1)) : Orth (m + 1) :=
  ⟨Matrix.householder (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ) - u.1),
    householder_mem_orthogonalGroup _⟩

private lemma firstColSection_mulVec_zero (m : ℕ) (u : Sph (m + 1)) :
    (firstColSection m u : Mat (m + 1)) *ᵥ Pi.single 0 1 = (u : Euc (m + 1)).ofLp :=
  householder_firstCol_mulVec_single_zero m u

private lemma measurable_of_measurable_coe {α : Type*} [MeasurableSpace α] {k : ℕ}
    {f : α → Orth k} (hf : Measurable fun x ↦ (f x : Mat k)) : Measurable f :=
  hf.subtype_mk (h := fun x ↦ (f x).2)

private lemma measurable_firstColSection (m : ℕ) : Measurable (firstColSection m) := by
  let v : Sph (m + 1) → Euc (m + 1) :=
    fun u ↦ EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ) - u.1
  have hv_cont : Continuous v := continuous_const.sub continuous_subtype_val
  have hS₀ : MeasurableSet {u : Sph (m + 1) | v u = 0} :=
    (isClosed_eq hv_cont continuous_const).measurableSet
  have hcoord : ∀ r : Fin (m + 1), Continuous fun u : Sph (m + 1) ↦ (v u).ofLp r :=
    fun r ↦ (continuous_apply r).comp ((PiLp.continuous_ofLp 2 _).comp hv_cont)
  refine measurable_of_measurable_coe
    (Measurable.of_eval_matrix (fun u ↦ Matrix.householder (v u)) fun r c ↦ ?_)
  simp_rw [Matrix.householder_apply, star_trivial, smul_eq_mul]
  exact Measurable.ite hS₀ measurable_const (measurable_const.sub
    ((measurable_const.div (hv_cont.norm.pow 2).measurable).mul
      ((hcoord r).measurable.mul (hcoord c).measurable)))

private noncomputable def firstColDecomp (m : ℕ) (p : Sph (m + 1) × Orth m) : Orth (m + 1) :=
  firstColSection m p.1 * blockFrontOrth p.2

private lemma measurable_mul_orthogonalGroup (k : ℕ) :
    Measurable fun p : Orth k × Orth k ↦ p.1 * p.2 := by
  refine measurable_of_measurable_coe ?_; simp only [Submonoid.coe_mul]
  exact (measurable_subtype_coe.comp measurable_fst).mul
    (measurable_subtype_coe.comp measurable_snd)

private lemma continuous_blockFront (m : ℕ) : Continuous (blockFront (n := m)) := by
  refine continuous_matrix fun r c ↦ ?_
  refine Fin.cases ?_ (fun r' ↦ ?_) r <;> refine Fin.cases ?_ (fun c' ↦ ?_) c <;>
    simp only [blockFront_apply, Fin.cases_zero, Fin.cases_succ] <;>
    first | exact continuous_const | exact continuous_apply_apply r' c'

private lemma measurable_blockFrontOrth (m : ℕ) : Measurable (blockFrontOrth (n := m)) :=
  measurable_of_measurable_coe ((continuous_blockFront m).measurable.comp measurable_subtype_coe)

private lemma map_firstColDecomp_eq_orthogonalGroupMeasure (m : ℕ) :
    (((volume : Measure (Euc (m + 1))).toSphere).prod
        (TauCeti.orthogonalGroupMeasure m)).map (firstColDecomp m) =
      TauCeti.orthogonalGroupMeasure (m + 1) := by
  have hmeas_decomp : Measurable (firstColDecomp m) := (measurable_mul_orthogonalGroup (m + 1)).comp
    ((measurable_firstColSection m).prodMap (measurable_blockFrontOrth m))
  let ν := (((volume : Measure (Euc (m + 1))).toSphere).prod
      (TauCeti.orthogonalGroupMeasure m)).map (firstColDecomp m)
  have hleft : ν.IsMulLeftInvariant := by
    refine ⟨fun g ↦ ?_⟩
    let shift : Sph (m + 1) → Orth (m + 1) :=
      fun u ↦ (firstColSection m (rotateSphereFirst m g u))⁻¹ * g * firstColSection m u
    have hshift_fix : ∀ u, (shift u : Mat (m + 1)) *ᵥ Pi.single 0 1 = Pi.single 0 1 := fun u ↦ by
      have hgu : (g : Mat (m + 1)) *ᵥ (u : Euc (m + 1)).ofLp =
          (rotateSphereFirst m g u : Euc (m + 1)).ofLp := by
        simp [rotateSphereFirst, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
      have hinv_mat :
          (((firstColSection m (rotateSphereFirst m g u))⁻¹ : Orth (m + 1)) : Mat (m + 1)) *
            (firstColSection m (rotateSphereFirst m g u) : Mat (m + 1)) = 1 := by
        simpa only [Submonoid.coe_mul, Submonoid.coe_one] using
          congrArg Subtype.val (inv_mul_cancel (firstColSection m (rotateSphereFirst m g u)))
      have hinv :
          (((firstColSection m (rotateSphereFirst m g u))⁻¹ : Orth (m + 1)) : Mat (m + 1)) *ᵥ
            (rotateSphereFirst m g u : Euc (m + 1)).ofLp = Pi.single 0 1 := by
        rw [← firstColSection_mulVec_zero m (rotateSphereFirst m g u), Matrix.mulVec_mulVec,
          hinv_mat, Matrix.one_mulVec]
      dsimp only [shift]
      rw [Submonoid.coe_mul, Submonoid.coe_mul, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, firstColSection_mulVec_zero, hgu]
      exact hinv
    have hcorner_mem : ∀ u, (shift u : Mat (m + 1)).submatrix Fin.succ Fin.succ ∈ Orth m :=
      fun u ↦ by
        obtain ⟨h, hh⟩ := exists_blockFrontOrth_of_mulVec_zero (shift u) (hshift_fix u)
        rw [← hh]; exact h.2
    let corner : Sph (m + 1) → Orth m :=
      fun u ↦ ⟨(shift u : Mat (m + 1)).submatrix Fin.succ Fin.succ, hcorner_mem u⟩
    have hbf_corner : ∀ u, blockFrontOrth (corner u) = shift u := fun u ↦ by
      obtain ⟨h, hh⟩ := exists_blockFrontOrth_of_mulVec_zero (shift u) (hshift_fix u)
      have : corner u = h := Subtype.ext (by
        change (shift u : Mat (m + 1)).submatrix Fin.succ Fin.succ = (h : Mat m)
        rw [← hh]; rfl)
      rw [this, hh]
    have hmeas_shift : Measurable shift := (measurable_mul_orthogonalGroup (m + 1)).comp
      (((measurable_mul_orthogonalGroup (m + 1)).comp
        (((continuous_inv (G := Orth (m + 1))).measurable.comp
          ((measurable_firstColSection m).comp
            (measurePreserving_rotateSphereFirst m g).measurable)).prodMk
          measurable_const)).prodMk (measurable_firstColSection m))
    have hmeas_corner : Measurable corner :=
      measurable_of_measurable_coe (Measurable.of_eval_matrix
        (fun u ↦ (shift u : Mat (m + 1)).submatrix Fin.succ Fin.succ)
        fun _ _ ↦ (measurable_subtype_coe.comp hmeas_shift).eval_matrix)
    have hskew := (measurePreserving_rotateSphereFirst m g).skew_product
      (g := fun u h ↦ corner u * h)
      ((measurable_mul_orthogonalGroup m).comp
        ((hmeas_corner.comp measurable_fst).prodMk measurable_snd))
      (Filter.Eventually.of_forall fun u ↦
        map_mul_left_eq_self (TauCeti.orthogonalGroupMeasure m) (corner u))
    have hcomp : (fun x ↦ g * x) ∘ firstColDecomp m =
        firstColDecomp m ∘ fun p ↦ (rotateSphereFirst m g p.1, corner p.1 * p.2) := by
      ext p : 1; dsimp only [Function.comp_apply, firstColDecomp]
      rw [blockFrontOrth_mul, hbf_corner]; dsimp only [shift]
      rw [← mul_assoc (firstColSection m (rotateSphereFirst m g p.1)),
        ← mul_assoc (firstColSection m (rotateSphereFirst m g p.1)), mul_inv_cancel_left, mul_assoc]
    have hmul_g : Measurable fun x : Orth (m + 1) ↦ g * x :=
      (measurable_mul_orthogonalGroup (m + 1)).comp (measurable_const.prodMk measurable_id)
    rw [Measure.map_map hmul_g hmeas_decomp, hcomp,
      ← Measure.map_map hmeas_decomp hskew.measurable, hskew.map_eq]
  refine MeasureTheory.Measure.isMulLeftInvariant_eq_of_measure_univ_eq
    ν (TauCeti.orthogonalGroupMeasure (m + 1)) ?_
  rw [Measure.map_apply hmeas_decomp MeasurableSet.univ, Set.preimage_univ,
    ← Set.univ_prod_univ, Measure.prod_prod, TauCeti.orthogonalGroupMeasure_univ_succ]

private lemma integral_orthogonalGroup_mul_blockFront_eq_section (m : ℕ)
    (u : Sph (m + 1)) (B : Orth (m + 1))
    (hB : (B : Mat (m + 1)) *ᵥ Pi.single 0 1 = (u : Euc (m + 1)).ofLp) (F : Orth (m + 1) → ℝ) :
    ∫ h : Orth m, F (B * blockFrontOrth h) ∂TauCeti.orthogonalGroupMeasure m =
      ∫ h : Orth m, F (firstColSection m u * blockFrontOrth h)
        ∂TauCeti.orthogonalGroupMeasure m := by
  have hinv_mat : (((firstColSection m u)⁻¹ : Orth (m + 1)) : Mat (m + 1)) *
      (firstColSection m u : Mat (m + 1)) = 1 := by
    simpa only [Submonoid.coe_mul, Submonoid.coe_one] using
      congrArg Subtype.val (inv_mul_cancel (firstColSection m u))
  have hfix : (((firstColSection m u)⁻¹ * B : Orth (m + 1)) : Mat (m + 1)) *ᵥ Pi.single 0 1 =
      Pi.single 0 1 := by
    rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, hB, ← firstColSection_mulVec_zero m u,
      Matrix.mulVec_mulVec, hinv_mat, Matrix.one_mulVec]
  obtain ⟨h₀, hh₀⟩ := exists_blockFrontOrth_of_mulVec_zero ((firstColSection m u)⁻¹ * B) hfix
  have hB_eq : B = firstColSection m u * blockFrontOrth h₀ := by rw [hh₀, mul_inv_cancel_left]
  rw [← integral_mul_left_eq_self (fun h : Orth m ↦ F (firstColSection m u * blockFrontOrth h)) h₀]
  exact integral_congr_ae (Filter.Eventually.of_forall fun h ↦ by
    dsimp only; rw [hB_eq, mul_assoc, ← blockFrontOrth_mul])

private lemma measurableSet_sphereAngleBox (m : ℕ) : MeasurableSet (sphereAngleBox m) := by
  rw [show sphereAngleBox m = Set.pi Set.univ fun j : Fin m ↦
      if j.1 + 1 < m then Set.Ico (0 : ℝ) Real.pi else Set.Ico (0 : ℝ) (2 * Real.pi) by
    ext φ; simp only [mem_sphereAngleBox_iff, mem_pi, mem_univ, forall_true_left]
    exact forall_congr' fun _ ↦ by split_ifs <;> rfl]
  exact MeasurableSet.univ_pi fun _ ↦ by split_ifs <;> exact measurableSet_Ico

private lemma measurableSet_tumuraAngleBox (n : ℕ) : MeasurableSet (tumuraAngleBox n) := by
  rw [show tumuraAngleBox n = (MeasurableEquiv.curry (Fin n) (Fin n) ℝ).symm ⁻¹'
      Set.pi Set.univ fun p : Fin n × Fin n ↦
        if p.1.1 ≤ p.2.1 ∧ p.2.1 + 1 < n - 1 then Set.Ico (0 : ℝ) Real.pi
        else if p.1.1 ≤ p.2.1 ∧ p.2.1 + 1 = n - 1 then Set.Ico (0 : ℝ) (2 * Real.pi)
        else Set.Ico (0 : ℝ) 1 by
    ext θ; simp only [mem_tumuraAngleBox_iff, mem_preimage,
      MeasurableEquiv.curry_symm_apply, mem_pi, mem_univ, forall_true_left, Prod.forall]
    exact forall_congr' fun _ ↦ forall_congr' fun _ ↦ by split_ifs <;> rfl]
  exact (MeasurableSet.univ_pi fun _ ↦ by split_ifs <;> exact measurableSet_Ico).preimage
    (MeasurableEquiv.curry _ _ _).symm.measurable

private lemma continuous_givensBlock (n : ℕ) (i : Fin n) (εᵢ : Bool) :
    Continuous (givensBlock n i εᵢ) := by
  have hrot : ∀ (k : ℕ) (j : Fin (k - 1)), Continuous (givensRot k j) := fun k j ↦ by
    refine continuous_matrix fun _ _ ↦ ?_; simp only [givensRot_apply]; split_ifs <;> fun_prop
  rw [show givensBlock n i εᵢ = fun θ ↦ (if εᵢ then coordRefl n i else 1) *
      ((List.finRange (n - 1)).drop i.1).foldr
        (fun j acc ↦ acc * givensRot n j (θ i ⟨j.1, by omega⟩)) 1 by ext θ; rfl]
  refine continuous_const.mul ?_; generalize ((List.finRange (n - 1)).drop i.1) = l
  induction l with
  | nil => exact continuous_const
  | cons a _ ih =>
    simp only [List.foldr_cons]; exact ih.mul ((hrot n a).comp (continuous_apply_apply _ _))

private lemma continuous_orthogonalParamProd (n : ℕ) (ε : Fin n → Bool) :
    Continuous (orthogonalParamProd n ε) := by
  have hfold : ∀ (l : List (Fin n)) (f : (Fin n → Fin n → ℝ) → Mat n), Continuous f →
      Continuous fun θ ↦ l.foldl (fun acc i ↦ acc * givensBlock n i (ε i) θ) (f θ) := by
    intro l; induction l with
    | nil => intro _ hf; exact hf
    | cons a _ ih =>
      intro f hf; simp only [List.foldl_cons]
      exact ih _ (hf.mul (continuous_givensBlock n a (ε a)))
  exact hfold (List.finRange n) (fun _ ↦ 1) continuous_const

private lemma tumuraAngleBox_subset_cube (m : ℕ) :
    tumuraAngleBox m ⊆
      Set.pi Set.univ fun _ : Fin m ↦ Set.pi Set.univ fun _ : Fin m ↦
        Set.Icc (0 : ℝ) (2 * Real.pi) := fun θ' hθ' i _ j _ ↦ by
  have hp := hθ' i j; split_ifs at hp <;> exact ⟨hp.1, by linarith [hp.2, Real.two_le_pi]⟩

private lemma isCompact_closure_sphereAngleBox (m : ℕ) : IsCompact (closure (sphereAngleBox m)) :=
  (isCompact_univ_pi fun _ ↦ isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).of_isClosed_subset
    isClosed_closure ((isClosed_set_pi fun _ _ ↦ isClosed_Icc).closure_subset_iff.mpr
      fun φ hφ j _ ↦ by
        have hj := hφ j; split_ifs at hj <;> exact ⟨hj.1, by linarith [hj.2, Real.pi_pos]⟩)

private lemma isCompact_closure_tumuraAngleBox (m : ℕ) : IsCompact (closure (tumuraAngleBox m)) :=
  (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
    isClosed_closure ((isClosed_set_pi fun _ _ ↦ isClosed_set_pi fun _ _ ↦
      isClosed_Icc).closure_subset_iff.mpr (tumuraAngleBox_subset_cube m))

private lemma continuous_sphereAngleBox_integral_tumura (m : ℕ)
    {F : (Fin m → ℝ) → (Fin m → Fin m → ℝ) → ℝ}
    (hF : Continuous fun p : (Fin m → ℝ) × (Fin m → Fin m → ℝ) ↦ F p.1 p.2) :
    Continuous fun φ : Fin m → ℝ ↦ sphJacobian m φ * ∫ θ' in tumuraAngleBox m, F φ θ' := by
  have : IsFiniteMeasure (volume.restrict (tumuraAngleBox m)) := ⟨by
    simpa using (measure_mono (tumuraAngleBox_subset_cube m)).trans_lt (by
      rw [MeasureTheory.volume_pi_pi]; refine ENNReal.prod_lt_top fun _ _ ↦ ?_
      rw [MeasureTheory.volume_pi_pi]
      exact ENNReal.prod_lt_top fun _ _ ↦ by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)⟩
  refine (continuous_sphJacobian m).mul (continuous_iff_continuousAt.mpr fun φ₀ ↦ ?_)
  obtain ⟨M, hM⟩ := ((isCompact_closedBall φ₀ 1).prod
    (isCompact_closure_tumuraAngleBox m)).exists_bound_of_continuousOn hF.continuousOn
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ max M 0)
    (Filter.Eventually.of_forall fun _ ↦
      (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ?_ (integrable_const _)
    (Filter.Eventually.of_forall fun _ ↦
      (hF.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto)
  filter_upwards [Metric.closedBall_mem_nhds φ₀ zero_lt_one] with φ hφ
  filter_upwards [ae_restrict_mem (measurableSet_tumuraAngleBox m)] with θ' hθ'
  exact (hM (φ, θ') ⟨hφ, subset_closure hθ'⟩).trans (le_max_left M 0)

private lemma integrableOn_sphereAngleBox_integral_tumura (m : ℕ)
    {F : (Fin m → ℝ) → (Fin m → Fin m → ℝ) → ℝ}
    (hF : Continuous fun p : (Fin m → ℝ) × (Fin m → Fin m → ℝ) ↦ F p.1 p.2) :
    IntegrableOn (fun φ : Fin m → ℝ ↦ sphJacobian m φ * ∫ θ' in tumuraAngleBox m, F φ θ')
      (sphereAngleBox m) :=
  ((continuous_sphereAngleBox_integral_tumura m hF).continuousOn.integrableOn_compact
    (isCompact_closure_sphereAngleBox m)).mono_set subset_closure

private lemma integral_tumuraAngleBox_succ (m : ℕ) (g : (Fin m → ℝ) → (Fin m → Fin m → ℝ) → ℝ)
    (hg : Continuous fun p : (Fin m → ℝ) × (Fin m → Fin m → ℝ) ↦ g p.1 p.2) :
    (∫ θ in tumuraAngleBox (m + 1),
        sphJacobian m (fun j ↦ θ 0 j.castSucc) *
          g (fun j ↦ θ 0 j.castSucc) (fun i j ↦ θ i.succ j.succ)) =
      ∫ φ in sphereAngleBox m, sphJacobian m φ * ∫ θ' in tumuraAngleBox m, g φ θ' := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ Fin (m + 1) → ℝ) 0).trans
    (MeasurableEquiv.prodCongr
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m))
      ((MeasurableEquiv.piCongrRight fun _ ↦
          MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).trans
        (MeasurableEquiv.arrowProdEquivProdArrow ℝ (Fin m → ℝ) (Fin m))))
  have he_apply : ∀ θ : Fin (m + 1) → Fin (m + 1) → ℝ,
      e θ = ((θ 0 (Fin.last m), fun j ↦ θ 0 j.castSucc),
        ((fun i ↦ θ i.succ 0), fun i j ↦ θ i.succ j.succ)) := fun _ ↦ by
    simp only [e, MeasurableEquiv.prodCongr, MeasurableEquiv.trans, MeasurableEquiv.piCongrRight,
      MeasurableEquiv.arrowProdEquivProdArrow, Equiv.prodCongr, Equiv.trans, Equiv.piCongrRight,
      Equiv.arrowProdEquivProdArrow, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, Equiv.symm,
      Prod.map, Function.comp, Pi.map, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv,
      Fin.removeNth_apply, Fin.succAbove_zero]
    ext : 4 <;> simp <;> rfl
  have hmp : MeasurePreserving e volume ((volume.prod volume).prod (volume.prod volume)) := by
    have h3 : MeasurePreserving (MeasurableEquiv.piCongrRight fun _ : Fin m ↦
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0) volume
        (Measure.pi fun _ : Fin m ↦ (volume.prod volume)) := by
      rw [MeasureTheory.volume_pi]
      exact MeasureTheory.measurePreserving_pi
        (fun _ : Fin m ↦ (volume : Measure (Fin (m + 1) → ℝ)))
        (fun _ : Fin m ↦ (volume : Measure ℝ).prod volume)
        (fun _ ↦ MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0)
    have h4 := MeasureTheory.measurePreserving_arrowProdEquivProdArrow
      ℝ (Fin m → ℝ) (Fin m) (fun _ ↦ volume) (fun _ ↦ volume)
    rw [← MeasureTheory.volume_pi, ← MeasureTheory.volume_pi] at h4
    exact (MeasureTheory.volume_preserving_piFinSuccAbove _ 0).trans
      ((MeasureTheory.volume_preserving_piFinSuccAbove _ (Fin.last m)).prod (h3.trans h4))
  let S₁ : Set (ℝ × (Fin m → ℝ)) := Set.Ico (0 : ℝ) 1 ×ˢ sphereAngleBox m
  let S₂ : Set ((Fin m → ℝ) × (Fin m → Fin m → ℝ)) :=
    (Set.pi Set.univ fun _ : Fin m ↦ Set.Ico (0 : ℝ) 1) ×ˢ tumuraAngleBox m
  have hpre : e ⁻¹' (S₁ ×ˢ S₂) = tumuraAngleBox (m + 1) := by
    ext θ; simp only [mem_preimage, he_apply, S₁, S₂, mem_prod, mem_pi, mem_univ, forall_true_left,
      mem_tumuraAngleBox_iff, mem_sphereAngleBox_iff]
    refine ⟨fun ⟨⟨ha, hφ⟩, ⟨hb, hθ'⟩⟩ i j ↦ ?_, fun h ↦ ?_⟩
    · refine Fin.cases (Fin.lastCases (by simpa using ha) fun j' ↦ ?_)
        (fun i' ↦ Fin.cases (by simpa using hb i') fun j' ↦ ?_) i j
      · have hj' := hφ j'; simp only [Fin.val_zero, zero_le, Fin.val_castSucc, true_and]
        split_ifs at hj' ⊢ <;> first | exact hj' | omega
      · have h' := hθ' i' j'; simp only [Fin.val_succ, add_le_add_iff_right]
        split_ifs at h' ⊢ <;> first | exact h' | omega
    · refine ⟨⟨by simpa using h 0 (Fin.last m), fun j' ↦ ?_⟩,
        ⟨fun i' ↦ by simpa using h i'.succ 0, fun i' j' ↦ ?_⟩⟩
      · have h0 := h 0 j'.castSucc
        simp only [Fin.val_zero, zero_le, Fin.val_castSucc, true_and] at h0
        split_ifs at h0 ⊢ <;> first | exact h0 | omega
      · have h0 := h i'.succ j'.succ; simp only [Fin.val_succ, add_le_add_iff_right] at h0
        split_ifs at h0 ⊢ <;> first | exact h0 | omega
  let G : (ℝ × (Fin m → ℝ)) × ((Fin m → ℝ) × (Fin m → Fin m → ℝ)) → ℝ :=
    fun p ↦ sphJacobian m p.1.2 * g p.1.2 p.2.2
  have hclos_S₁ : IsCompact (closure S₁) := by
    rw [closure_prod_eq]; exact (isCompact_Icc.of_isClosed_subset isClosed_closure
      (closure_minimal Set.Ico_subset_Icc_self isClosed_Icc)).prod
      (isCompact_closure_sphereAngleBox m)
  have hclos_S₂ : IsCompact (closure S₂) := by
    rw [closure_prod_eq]; exact ((isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
      isClosed_closure (closure_minimal (Set.pi_mono fun _ _ ↦ Set.Ico_subset_Icc_self)
        (isClosed_set_pi fun _ _ ↦ isClosed_Icc))).prod (isCompact_closure_tumuraAngleBox m)
  have hclos_comp : IsCompact (closure (S₁ ×ˢ S₂)) :=
    closure_prod_eq (s := S₁) (t := S₂) ▸ hclos_S₁.prod hclos_S₂
  rw [← hpre,
    show (∫ θ in e ⁻¹' (S₁ ×ˢ S₂), sphJacobian m (fun j ↦ θ 0 j.castSucc) *
        g (fun j ↦ θ 0 j.castSucc) (fun i j ↦ θ i.succ j.succ)) =
      ∫ θ in e ⁻¹' (S₁ ×ˢ S₂), G (e θ) from
    setIntegral_congr_fun
      (((measurableSet_Ico.prod (measurableSet_sphereAngleBox m)).prod
        ((MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).prod
          (measurableSet_tumuraAngleBox m))).preimage e.measurable)
      (fun θ _ ↦ by dsimp only [G]; rw [he_apply]),
    hmp.setIntegral_preimage_emb e.measurableEmbedding G (S₁ ×ˢ S₂),
    MeasureTheory.setIntegral_prod G ((((continuous_sphJacobian m).comp
      (continuous_snd.comp continuous_fst)).mul
      (hg.comp ((continuous_snd.comp continuous_fst).prodMk
        (continuous_snd.comp continuous_snd)))).continuousOn.integrableOn_compact
      hclos_comp |>.mono_set subset_closure)]
  have hinner : ∀ x : ℝ × (Fin m → ℝ),
      (∫ y in S₂, G (x, y) ∂volume.prod volume) =
        sphJacobian m x.2 * ∫ θ' in tumuraAngleBox m, g x.2 θ' := fun x ↦ by
    dsimp only [S₂, G]
    rw [MeasureTheory.setIntegral_prod (fun y ↦ sphJacobian m x.2 * g x.2 y.2)
        ((continuous_const.mul (hg.comp (continuous_const.prodMk
          continuous_snd))).continuousOn.integrableOn_compact hclos_S₂ |>.mono_set subset_closure)]
    simp_rw [MeasureTheory.integral_const_mul]
    rw [MeasureTheory.setIntegral_const, Measure.real_def, MeasureTheory.volume_pi,
      Measure.pi_pi, Real.volume_Ico, sub_zero, ENNReal.ofReal_one, Finset.prod_const_one,
      ENNReal.toReal_one, one_smul]
  conv_lhs => arg 2; ext x; rw [hinner x]
  dsimp only [S₁]
  rw [MeasureTheory.setIntegral_prod
      (fun x : ℝ × (Fin m → ℝ) ↦ sphJacobian m x.2 * ∫ θ' in tumuraAngleBox m, g x.2 θ')
      (((continuous_sphereAngleBox_integral_tumura m hg).comp
        continuous_snd).continuousOn.integrableOn_compact hclos_S₁ |>.mono_set subset_closure)]
  dsimp only
  rw [MeasureTheory.setIntegral_const, Measure.real_def, Real.volume_Ico, sub_zero,
    ENNReal.ofReal_one, ENNReal.toReal_one, one_smul]

private lemma integral_sphereAngleBox_jac_mul (m : ℕ)
    (H : Sph (m + 1) → ℝ) (ε₀ : Bool)
    (hH_map : AEStronglyMeasurable H
      (((volume.restrict (sphereAngleBox m)).withDensity
        (fun φ ↦ ENNReal.ofReal (sphJacobian m φ))).map
        (fun φ ↦ signSphere ε₀ (sphUnitVec m φ)))) :
    (∫ φ in sphereAngleBox m, sphJacobian m φ * H (signSphere ε₀ (sphUnitVec m φ))) =
      ∫ u : Sph (m + 1), H u
        ∂(((volume.restrict (sphereAngleBox m)).withDensity
          (fun φ ↦ ENNReal.ofReal (sphJacobian m φ))).map
          (fun φ ↦ signSphere ε₀ (sphUnitVec m φ))) := by
  have hcont_u : Continuous fun φ : Fin m → ℝ ↦ signSphere ε₀ (sphUnitVec m φ) := by
    cases ε₀
    · exact continuous_sphUnitVec m
    · exact (Continuous.subtype_mk
        ((Matrix.UnitaryGroup.toLinearIsometryEquiv
          (coordReflOrth (m + 1) 0)).continuous.comp continuous_subtype_val) _).comp
        (continuous_sphUnitVec m)
  rw [integral_map hcont_u.aemeasurable hH_map,
    integral_withDensity_eq_integral_toReal_smul
      (Measurable.ennreal_ofReal (continuous_sphJacobian m).measurable)
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun φ ↦ ?_)
  dsimp only; rw [ENNReal.toReal_ofReal (sphJacobian_nonneg m φ), smul_eq_mul]

/-- **Tumura's Haar integration formula on `O(n)`**: the integral of any continuous function
`f : Matrix (Fin n) (Fin n) ℝ → ℝ` against the Euclidean Haar measure
`TauCeti.orthogonalGroupMeasure n` equals the weighted integral over sign choices `ε : Fin n → Bool`
and angle box `tumuraAngleBox n`. -/
theorem tumura_orth_integral_formula (n : ℕ)
    {f : Matrix (Fin n) (Fin n) ℝ → ℝ} (hf : Continuous f) :
    ∫ g : Matrix.orthogonalGroup (Fin n) ℝ,
        f (g : Matrix (Fin n) (Fin n) ℝ) ∂TauCeti.orthogonalGroupMeasure n =
      tumuraHaarIntegralWeight n *
        ∑ ε : Fin n → Bool, ∫ θ in tumuraAngleBox n,
          tumuraJacobianWeight n θ * f (orthogonalParamProd n ε θ) := by
  induction n with
  | zero =>
    rw [TauCeti.orthogonalGroupMeasure_zero, integral_dirac,
      show tumuraAngleBox 0 = Set.univ by ext θ; simp [mem_tumuraAngleBox_iff],
      Measure.restrict_univ, tumuraHaarIntegralWeight_def]
    simp only [Submonoid.coe_one, Nat.zero_sub, pow_zero, one_mul, Fintype.sum_unique,
      tumuraJacobianWeight_zero, integral_unique,
      show ∀ ε θ, orthogonalParamProd 0 ε θ = 1 from fun _ _ ↦ by ext i; exact Fin.elim0 i,
      Measure.real_def, MeasureTheory.volume_pi, Measure.pi_univ, Finset.univ_eq_empty,
      Finset.prod_empty, ENNReal.toReal_one, one_smul]
  | succ m ih =>
    let F : Orth (m + 1) → ℝ := fun g ↦ f (g : Mat (m + 1))
    have hF_cont : Continuous F := hf.comp continuous_subtype_val
    have hmeas_decomp : Measurable (firstColDecomp m) :=
      (measurable_mul_orthogonalGroup (m + 1)).comp
        ((measurable_firstColSection m).prodMap (measurable_blockFrontOrth m))
    have hprod_int : Integrable (fun p : Sph (m + 1) × Orth m ↦ F (firstColDecomp m p))
        (((volume : Measure (Euc (m + 1))).toSphere).prod
          (TauCeti.orthogonalGroupMeasure m)) := by
      change Integrable (F ∘ firstColDecomp m) _
      rw [← integrable_map_measure hF_cont.aestronglyMeasurable hmeas_decomp.aemeasurable,
        map_firstColDecomp_eq_orthogonalGroupMeasure m]
      exact integrableOn_univ.mp (hF_cont.continuousOn.integrableOn_compact isCompact_univ)
    let g_inner : Bool → (Fin m → ℝ) → (Fin m → Bool) → (Fin m → Fin m → ℝ) → ℝ :=
      fun ε₀ φ ε' θ' ↦
        f (givensBlock (m + 1) 0 ε₀
            (Fin.cases (fun j ↦ Fin.lastCases 0 φ j) (fun _ ↦ fun _ ↦ 0)) *
          blockFront (orthogonalParamProd m ε' θ'))
    have hsplit_eps : (∑ ε : Fin (m + 1) → Bool, ∫ θ in tumuraAngleBox (m + 1),
          tumuraJacobianWeight (m + 1) θ * f (orthogonalParamProd (m + 1) ε θ)) =
        ∑ ε₀ : Bool, ∑ ε' : Fin m → Bool, ∫ θ in tumuraAngleBox (m + 1),
          sphJacobian m (fun j ↦ θ 0 j.castSucc) *
            (tumuraJacobianWeight m (fun i j ↦ θ i.succ j.succ) *
              g_inner ε₀ (fun j ↦ θ 0 j.castSucc) ε' (fun i j ↦ θ i.succ j.succ)) := by
      rw [← Fintype.sum_prod_type']
      refine Finset.sum_bij (fun ε _ ↦ (ε 0, fun i ↦ ε i.succ)) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ by
          simp only [Prod.mk.injEq] at h; ext i; exact Fin.cases h.1 (congrFun h.2) i)
        (fun p _ ↦ ⟨Fin.cases p.1 p.2, Finset.mem_univ _, by ext : 1 <;> simp⟩)
        (fun ε _ ↦ setIntegral_congr_fun (measurableSet_tumuraAngleBox (m + 1)) fun θ _ ↦ ?_)
      rw [tumuraJacobianWeight_succ, orthogonalParamProd_succ, mul_assoc]; congr 2
      have hgb : givensBlock (m + 1) 0 (ε 0) θ = givensBlock (m + 1) 0 (ε 0)
          (Fin.cases (fun j ↦ Fin.lastCases 0 (fun k ↦ θ 0 k.castSucc) j) (fun _ ↦ fun _ ↦ 0)) := by
        rw [givensBlock_def, givensBlock_def]; congr 1
        generalize (List.finRange (m + 1 - 1)).drop (0 : Fin (m + 1)).1 = l
        induction l with
        | nil => rfl
        | cons j _ ih =>
          simp only [List.foldr_cons]; rw [ih]
          have hj : (⟨j.1, by omega⟩ : Fin (m + 1)) = (⟨j.1, j.2⟩ : Fin m).castSucc := rfl
          rw [hj]; simp [Fin.lastCases_castSucc]
      rw [hgb]
    have hinner_eq : ∀ (ε₀ : Bool) (φ : Fin m → ℝ),
        (tumuraHaarIntegralWeight m * ∑ ε' : Fin m → Bool, ∫ θ' in tumuraAngleBox m,
          tumuraJacobianWeight m θ' * g_inner ε₀ φ ε' θ') =
        ∫ h : Orth m,
          F (firstColSection m (signSphere ε₀ (sphUnitVec m φ)) * blockFrontOrth h)
          ∂TauCeti.orthogonalGroupMeasure m := fun ε₀ φ ↦ by
      let θ₀ : Fin (m + 1) → Fin (m + 1) → ℝ :=
        Fin.cases (fun j ↦ Fin.lastCases 0 φ j) (fun _ ↦ fun _ ↦ 0)
      let B : Orth (m + 1) :=
        ⟨givensBlock (m + 1) 0 ε₀ θ₀, givensBlock_mem_orthogonalGroup (m + 1) 0 ε₀ θ₀⟩
      have hB_col : (B : Mat (m + 1)) *ᵥ Pi.single 0 1 =
          ((signSphere ε₀ (sphUnitVec m φ)).1 : Euc (m + 1)).ofLp := by
        dsimp only [B]; rw [givensBlock_zero_mulVec_single_zero,
          show (fun j : Fin m ↦ θ₀ 0 j.castSucc) = φ by ext j; simp [θ₀, Fin.lastCases_castSucc]]
        cases ε₀
        · simp [signSphere, sphUnitVec_coe_ofLp]
        · ext r; simp [signSphere, rotateSphereFirst,
            Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, sphUnitVec_coe_ofLp]; rfl
      have hih := ih (f := fun X : Mat m ↦ f (givensBlock (m + 1) 0 ε₀ θ₀ * blockFront X))
        (hf.comp (continuous_const.mul (continuous_blockFront m)))
      rw [← integral_orthogonalGroup_mul_blockFront_eq_section m _ B hB_col F]
      exact hih.symm.trans (integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ rfl))
    have hstep_each : ∀ ε₀ : Bool,
        (tumuraHaarIntegralWeight m * ∑ ε' : Fin m → Bool, ∫ θ in tumuraAngleBox (m + 1),
          sphJacobian m (fun j ↦ θ 0 j.castSucc) *
            (tumuraJacobianWeight m (fun i j ↦ θ i.succ j.succ) *
              g_inner ε₀ (fun j ↦ θ 0 j.castSucc) ε' (fun i j ↦ θ i.succ j.succ))) =
        ∫ φ in sphereAngleBox m, sphJacobian m φ *
          ∫ h : Orth m, F (firstColSection m (signSphere ε₀ (sphUnitVec m φ)) * blockFrontOrth h)
            ∂TauCeti.orthogonalGroupMeasure m := fun ε₀ ↦ by
      have hmat_cont : Continuous fun p : (Fin m → ℝ) × (Fin m → Fin m → ℝ) ↦
          (Fin.cases (fun j ↦ Fin.lastCases (0 : ℝ) p.1 j) (fun _ _ ↦ 0) :
            Fin (m + 1) → Fin (m + 1) → ℝ) := by
        refine continuous_pi fun i ↦ Fin.cases ?_ (fun _ ↦ by simpa using continuous_const) i
        have hrew : (fun p : (Fin m → ℝ) × (Fin m → Fin m → ℝ) ↦
            (Fin.cases (fun j ↦ Fin.lastCases (0 : ℝ) p.1 j) (fun _ _ ↦ 0) :
              Fin (m + 1) → Fin (m + 1) → ℝ) 0) =
            fun p ↦ fun j : Fin (m + 1) ↦ if h : j.1 < m then p.1 ⟨j.1, h⟩ else 0 := by
          ext p j; by_cases hj : j = Fin.last m
          · subst hj; simp
          · obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr hj; simp
        rw [hrew]; refine continuous_pi fun j ↦ ?_; split_ifs with h
        · exact (continuous_apply (⟨j.1, h⟩ : Fin m)).comp continuous_fst
        · exact continuous_const
      have hjoint_cont : ∀ ε' : Fin m → Bool, Continuous fun p : (Fin m → ℝ) × (Fin m → Fin m → ℝ) ↦
          tumuraJacobianWeight m p.2 * g_inner ε₀ p.1 ε' p.2 := fun ε' ↦
        ((continuous_tumuraJacobianWeight m).comp continuous_snd).mul (hf.comp
          (((continuous_givensBlock (m + 1) 0 ε₀).comp hmat_cont).mul
            ((continuous_blockFront m).comp
              ((continuous_orthogonalParamProd m ε').comp continuous_snd))))
      simp_rw [fun ε' ↦ integral_tumuraAngleBox_succ m
        (fun φ θ' ↦ tumuraJacobianWeight m θ' * g_inner ε₀ φ ε' θ') (hjoint_cont ε')]
      rw [← MeasureTheory.integral_finsetSum _
          (fun ε' _ ↦ integrableOn_sphereAngleBox_integral_tumura m (hjoint_cont ε')),
        ← integral_const_mul]
      refine setIntegral_congr_fun (measurableSet_sphereAngleBox m) fun φ _ ↦ ?_
      rw [← hinner_eq ε₀ φ]; simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [← map_firstColDecomp_eq_orthogonalGroupMeasure m,
      integral_map hmeas_decomp.aemeasurable hF_cont.aestronglyMeasurable,
      integral_prod (fun p ↦ F (firstColDecomp m p)) hprod_int, hsplit_eps]
    let H : Sph (m + 1) → ℝ := fun u ↦
      ∫ h : Orth m, F (firstColSection m u * blockFrontOrth h) ∂TauCeti.orthogonalGroupMeasure m
    have hH_int : Integrable H (volume : Measure (Euc (m + 1))).toSphere :=
      hprod_int.integral_prod_left
    cases m with
    | zero =>
      have hmeas_zero : ∀ ε₀ : Bool, (((volume.restrict (sphereAngleBox 0)).withDensity
            (fun φ ↦ ENNReal.ofReal (sphJacobian 0 φ))).map
            (fun φ ↦ signSphere ε₀ (sphUnitVec 0 φ))) =
          Measure.dirac (signSphere ε₀ (sphUnitVec 0 (fun _ ↦ 0))) := fun ε₀ ↦ by
        rw [show sphereAngleBox 0 = Set.univ by ext φ; simp [mem_sphereAngleBox_iff],
          Measure.restrict_univ, show (fun φ : Fin 0 → ℝ ↦ ENNReal.ofReal (sphJacobian 0 φ)) = 1 by
            ext; simp [sphJacobian_zero],
          withDensity_one, MeasureTheory.Measure.volume_pi_eq_dirac (fun _ : Fin 0 ↦ (0 : ℝ)),
          Measure.map_dirac' (continuous_of_discreteTopology).measurable]
      have hneg_u₀ : signSphere true (sphUnitVec 0 (fun _ ↦ 0)) = -sphUnitVec 0 (fun _ ↦ 0) := by
        ext r; fin_cases r
        simp only [Nat.reduceAdd, Fin.zero_eta, Fin.isValue, coe_neg_sphere, PiLp.neg_apply,
          signSphere, rotateSphereFirst, ↓reduceIte, Subtype.map, Subtype.coe_mk,
          Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, WithLp.ofLp_toLp, sphUnitVec_coe_ofLp]
        change (coordRefl 1 0 *ᵥ sphVec 0 (fun _ ↦ 0)) 0 = -sphVec 0 (fun _ ↦ 0) 0
        simp [coordRefl_def, Matrix.mulVec_diagonal, sphVec_zero]
      have hw1 : tumuraHaarIntegralWeight 1 = tumuraHaarIntegralWeight 0 := by
        simp [tumuraHaarIntegralWeight_def]
      conv_rhs => rw [hw1, Fintype.sum_bool, mul_add, hstep_each true, hstep_each false,
        integral_sphereAngleBox_jac_mul 0 H true
          (by rw [hmeas_zero]; exact aestronglyMeasurable_dirac),
        integral_sphereAngleBox_jac_mul 0 H false
          (by rw [hmeas_zero]; exact aestronglyMeasurable_dirac),
        hmeas_zero true, hmeas_zero false, integral_dirac, integral_dirac, hneg_u₀]
      change ∫ u, H u ∂(volume : Measure (Euc 1)).toSphere = _
      rw [toSphere_fin_one_eq_add_dirac] at hH_int ⊢
      rw [integral_add_measure hH_int.left_of_add_measure hH_int.right_of_add_measure,
        integral_dirac, integral_dirac, add_comm]; rfl
    | succ k =>
      have hm_sp := fun b ↦ map_signed_sphUnitVec_eq_toSphere (k + 1) (by omega) b
      have hw_succ : tumuraHaarIntegralWeight (k + 2) =
          (2 : ℝ)⁻¹ * tumuraHaarIntegralWeight (k + 1) := by
        simp [tumuraHaarIntegralWeight_def, pow_succ']
      conv_rhs => rw [hw_succ, mul_assoc, Fintype.sum_bool, mul_add, hstep_each true,
        hstep_each false, integral_sphereAngleBox_jac_mul (k + 1) H true
          (by rw [hm_sp true]; exact hH_int.aestronglyMeasurable),
        integral_sphereAngleBox_jac_mul (k + 1) H false
          (by rw [hm_sp false]; exact hH_int.aestronglyMeasurable), hm_sp true, hm_sp false]
      change ∫ u, H u ∂(volume : Measure (Euc (k + 2))).toSphere = (2 : ℝ)⁻¹ *
        (∫ u, H u ∂(volume : Measure (Euc (k + 2))).toSphere +
          ∫ u, H u ∂(volume : Measure (Euc (k + 2))).toSphere)
      ring

end TumuraHaarIntegral

/-! ### Section 3: Determinant parity and Tumura's Haar formula on `SO(n)` -/

section SpecialOrthogonal

private lemma det_blockFront {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    (blockFront M).det = M.det := by
  rw [blockFront_eq_conj_blockSucc, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    Matrix.det_blockSucc]
  have hsq : (Equiv.Perm.permMatrix ℝ (finRotate (n + 1)).symm).det ^ 2 = 1 := by
    rcases TauCeti.det_eq_one_or_neg_one_of_mem_orthogonalGroup
        (Matrix.permMatrix_mem_orthogonalGroup ℝ (finRotate (n + 1)).symm) with h | h <;>
      simp [h]
  linear_combination M.det * hsq

private lemma det_givensBlock (n : ℕ) (i : Fin n) (εᵢ : Bool) (θ : Fin n → Fin n → ℝ) :
    (givensBlock n i εᵢ θ).det = if εᵢ then (-1 : ℝ) else 1 := by
  rw [givensBlock_def, Matrix.det_mul]
  have hfold : ∀ l : List (Fin (n - 1)),
      (l.foldr (fun j acc ↦ acc * givensRot n j (θ i ⟨j.1, by omega⟩)) 1).det = 1 := by
    intro l; induction l with
    | nil => simp
    | cons a _ ih => simp only [List.foldr_cons, Matrix.det_mul, ih, det_givensRot, mul_one]
  rw [hfold, mul_one]
  cases εᵢ <;> simp [det_coordRefl]

/-- The determinant of Tumura's product `orthogonalParamProd n ε θ` is determined solely by the
sign pattern `ε`: `det(orthogonalParamProd n ε θ) = ∏ i, (if ε i then -1 else 1)`. -/
theorem det_orthogonalParamProd_eq (n : ℕ) (ε : Fin n → Bool) (θ : Fin n → Fin n → ℝ) :
    (orthogonalParamProd n ε θ).det = ∏ i : Fin n, if ε i then (-1 : ℝ) else 1 := by
  induction n with
  | zero =>
    rw [show orthogonalParamProd 0 ε θ = 1 from by ext i; exact Fin.elim0 i]
    simp
  | succ m ih =>
    rw [orthogonalParamProd_succ, Matrix.det_mul, det_givensBlock, det_blockFront, ih,
      Fin.prod_univ_succ]

/-- `orthogonalParamProd n ε θ` has determinant `1` (lies in `SO(n)`) if and only if the number
of coordinate reflections `ε i = true` is even. -/
theorem det_orthogonalParamProd_eq_one_iff (n : ℕ) (ε : Fin n → Bool) (θ : Fin n → Fin n → ℝ) :
    (orthogonalParamProd n ε θ).det = 1 ↔ Even (Finset.univ.filter fun i ↦ ε i).card := by
  rw [det_orthogonalParamProd_eq, ← Finset.prod_filter, Finset.prod_const]
  have hneg : ((-1 : ℝ) ^ (Finset.univ.filter fun i ↦ ε i).card = 1) ↔
      Even (Finset.univ.filter fun i ↦ ε i).card := by
    rcases Nat.even_or_odd (Finset.univ.filter fun i ↦ ε i).card with h | h
    · simp [h, h.neg_one_pow]
    · have hne : ¬ Even (Finset.univ.filter fun i ↦ ε i).card := Nat.not_even_iff_odd.mpr h
      simp [hne, h.neg_one_pow]
      norm_num
  exact hneg

/-- **Tumura's Haar integration formula on `SO(n)`**: restricting the `O(n)` Haar integral of any
continuous function `f` to `{Q ∈ O(n) | det Q = 1}` equals the weighted Tumura integral summed
over the even-parity sign patterns `ε : Fin n → Bool`. -/
theorem tumura_orth_SO_integral_formula (n : ℕ)
    {f : Matrix (Fin n) (Fin n) ℝ → ℝ} (hf : Continuous f) :
    ∫ g in {Q : Matrix.orthogonalGroup (Fin n) ℝ | (Q : Matrix (Fin n) (Fin n) ℝ).det = 1},
        f (g : Matrix (Fin n) (Fin n) ℝ) ∂TauCeti.orthogonalGroupMeasure n =
      tumuraHaarIntegralWeight n *
        ∑ ε ∈ Finset.univ.filter (fun ε : Fin n → Bool ↦
            (Finset.univ.filter fun i ↦ ε i).card % 2 = 0),
          ∫ θ in tumuraAngleBox n,
            tumuraJacobianWeight n θ * f (orthogonalParamProd n ε θ) := by
  let S : Set (Orth n) := {Q : Orth n | (Q : Mat n).det = 1}
  have hS_meas : MeasurableSet S :=
    (isClosed_eq (continuous_id.matrix_det.comp continuous_subtype_val)
      continuous_const).measurableSet
  let fpos : Mat n → ℝ := fun M ↦ ((1 + M.det) / 2) * f M
  have hfpos_cont : Continuous fpos :=
    ((continuous_const.add continuous_id.matrix_det).div_const 2).mul hf
  have hind : ∀ g : Orth n,
      S.indicator (fun Q : Orth n ↦ f (Q : Mat n)) g = fpos (g : Mat n) := fun g ↦ by
    dsimp only [fpos]
    rcases TauCeti.det_eq_one_or_neg_one_of_mem_orthogonalGroup g.2 with h1 | hm1
    · rw [Set.indicator_of_mem h1, h1]; ring
    · rw [Set.indicator_of_notMem (by change (g : Mat n).det ≠ 1; linarith), hm1]; ring
  rw [← integral_indicator hS_meas]
  simp_rw [hind]
  rw [tumura_orth_integral_formula n hfpos_cont]
  congr 1
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun ε _ ↦ ?_
  by_cases he : (Finset.univ.filter fun i ↦ ε i).card % 2 = 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd he h]
    refine setIntegral_congr_fun (measurableSet_tumuraAngleBox n) fun θ _ ↦ ?_
    have hdet : (orthogonalParamProd n ε θ).det = 1 :=
      (det_orthogonalParamProd_eq_one_iff n ε θ).mpr (Nat.even_iff.mpr he)
    dsimp only [fpos]; rw [hdet]; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h he]
    have hdet : (orthogonalParamProd n ε (fun _ _ ↦ 0)).det ≠ 1 :=
      fun h ↦ he (Nat.even_iff.mp ((det_orthogonalParamProd_eq_one_iff n ε _).mp h))
    have hzero : ∀ θ, tumuraJacobianWeight n θ * fpos (orthogonalParamProd n ε θ) = 0 := fun θ ↦ by
      have hm1 : (orthogonalParamProd n ε θ).det = -1 := by
        rcases TauCeti.det_eq_one_or_neg_one_of_mem_orthogonalGroup
            (orthogonalParamProd_mem_orthogonalGroup n ε θ) with h1 | hm1
        · exact absurd ((det_orthogonalParamProd_eq_one_iff n ε (fun _ _ ↦ 0)).mpr
            ((det_orthogonalParamProd_eq_one_iff n ε θ).mp h1)) hdet
        · exact hm1
      dsimp only [fpos]; rw [hm1]; ring
    simp_rw [hzero, integral_zero]

end SpecialOrthogonal

/-! ### Section 4: Volume of Hua's characteristic manifold (Section 5, Eq. (5.1)) -/

section CharacteristicManifold

/-- Volume `V(ℭ_II) = π^{n(n+1)/4} / ∏_{i=1}^n Γ((n + 1 - i)/2)` of Hua's characteristic
manifold `ℭ_II` of real symmetric orthogonal matrices. -/
noncomputable def characteristicManifoldVol (n : ℕ) : ℝ :=
  Real.pi ^ ((n : ℝ) * (n + 1) / 4) / ∏ i ∈ Finset.Icc 1 n, Real.Gamma (((n + 1 - i : ℕ) : ℝ) / 2)

theorem characteristicManifoldVol_def (n : ℕ) : characteristicManifoldVol n =
    Real.pi ^ ((n : ℝ) * (n + 1) / 4) /
      ∏ i ∈ Finset.Icc 1 n, Real.Gamma (((n + 1 - i : ℕ) : ℝ) / 2) := by
  rfl

/-- Characteristic manifold volume identity `V(ℭ_II) = vol(O(n)) / 2 ^ n`, matching the quotient
`O(n) / {diag(±1)}` of `O(n)` by the `2 ^ n` sign matrices. -/
theorem characteristicManifoldVol_eq_orthogonalGroupVolume_div_two_pow (n : ℕ) :
    characteristicManifoldVol n = TauCeti.orthogonalGroupVolume n / 2 ^ n := by
  have hprod_refl : (∏ i ∈ Finset.Icc 1 n, Real.Gamma (((n + 1 - i : ℕ) : ℝ) / 2)) =
      ∏ j ∈ Finset.Icc 1 n, Real.Gamma ((j : ℝ) / 2) :=
    Finset.prod_bij (fun i _ ↦ n + 1 - i)
      (fun _ hi ↦ by simp only [Finset.mem_Icc] at hi ⊢; omega)
      (fun _ hi₁ _ hi₂ _ ↦ by simp only [Finset.mem_Icc] at hi₁ hi₂; omega)
      (fun j hj ↦ ⟨n + 1 - j, by simp only [Finset.mem_Icc] at hj ⊢; omega,
        by have := (Finset.mem_Icc.1 hj).2; omega⟩) (fun _ _ ↦ rfl)
  have hmass := TauCeti.two_mul_pi_rpow_mul_prod_Gamma_eq_two_pow_div_orthogonalGroupVolume n
  have hvol_pos := TauCeti.orthogonalGroupVolume_pos n
  have hpi_pos : 0 < Real.pi ^ ((n : ℝ) * (n + 1) / 4) := Real.rpow_pos_of_pos Real.pi_pos _
  have hgamma_pos : 0 < ∏ j ∈ Finset.Icc 1 n, Real.Gamma ((j : ℝ) / 2) :=
    Finset.prod_pos fun j hj ↦ Real.Gamma_pos_of_pos
      (div_pos (by exact_mod_cast (Finset.mem_Icc.1 hj).1) two_pos)
  rw [Real.rpow_neg Real.pi_pos.le _, pow_succ'] at hmass
  have hmass' : (Real.pi ^ ((n : ℝ) * (n + 1) / 4))⁻¹ *
      ∏ j ∈ Finset.Icc 1 n, Real.Gamma ((j : ℝ) / 2) = 2 ^ n / TauCeti.orthogonalGroupVolume n :=
    mul_left_cancel₀ two_ne_zero (by linear_combination hmass)
  rw [characteristicManifoldVol, hprod_refl, div_eq_div_iff hgamma_pos.ne' (by positivity),
    show Real.pi ^ ((n : ℝ) * (n + 1) / 4) * 2 ^ n = TauCeti.orthogonalGroupVolume n *
      ((Real.pi ^ ((n : ℝ) * (n + 1) / 4)) * (2 ^ n / TauCeti.orthogonalGroupVolume n)) by
      field_simp [hvol_pos.ne', hpi_pos.ne'],
    ← hmass', ← mul_assoc (Real.pi ^ ((n : ℝ) * (n + 1) / 4)), mul_inv_cancel₀ hpi_pos.ne', one_mul]

theorem characteristicManifoldVol_pos (n : ℕ) : 0 < characteristicManifoldVol n :=
  characteristicManifoldVol_eq_orthogonalGroupVolume_div_two_pow n ▸
    div_pos (TauCeti.orthogonalGroupVolume_pos n) (by positivity)

/-- **Normalized Haar expectation on `O(n)`**: normalizing by
`TauCeti.orthogonalGroupVolume n = 2 ^ n * characteristicManifoldVol n`, the Haar expectation of
`f` on `O(n)` equals `(2 ^ n * characteristicManifoldVol n)⁻¹ * tumuraHaarIntegralWeight n` times
the Tumura Givens–reflection integral. -/
theorem tumura_orth_prob_integral_formula (n : ℕ)
    {f : Matrix (Fin n) (Fin n) ℝ → ℝ} (hf : Continuous f) :
    (TauCeti.orthogonalGroupVolume n)⁻¹ *
        ∫ g : Matrix.orthogonalGroup (Fin n) ℝ,
          f (g : Matrix (Fin n) (Fin n) ℝ) ∂TauCeti.orthogonalGroupMeasure n =
      (2 ^ n * characteristicManifoldVol n)⁻¹ *
        (tumuraHaarIntegralWeight n *
          ∑ ε : Fin n → Bool, ∫ θ in tumuraAngleBox n,
            tumuraJacobianWeight n θ * f (orthogonalParamProd n ε θ)) := by
  rw [tumura_orth_integral_formula n hf,
    characteristicManifoldVol_eq_orthogonalGroupVolume_div_two_pow n,
    mul_div_cancel₀ _ (by positivity)]

/-- **Normalized Haar expectation on `SO(n)`**: for `1 ≤ n`, normalizing by
`TauCeti.specialOrthogonalGroupVolume n = 2 ^ (n - 1) * characteristicManifoldVol n`, the Haar
expectation of `f` on `SO(n)` equals `(2 ^ (n - 1) * characteristicManifoldVol n)⁻¹` times
Tumura's even-parity Givens–reflection integral. -/
theorem tumura_orth_SO_prob_integral_formula {n : ℕ} (hn : 1 ≤ n)
    {f : Matrix (Fin n) (Fin n) ℝ → ℝ} (hf : Continuous f) :
    (TauCeti.specialOrthogonalGroupVolume n)⁻¹ *
        ∫ g in {Q : Matrix.orthogonalGroup (Fin n) ℝ | (Q : Matrix (Fin n) (Fin n) ℝ).det = 1},
          f (g : Matrix (Fin n) (Fin n) ℝ) ∂TauCeti.orthogonalGroupMeasure n =
      (2 ^ (n - 1) * characteristicManifoldVol n)⁻¹ *
        (tumuraHaarIntegralWeight n *
          ∑ ε ∈ Finset.univ.filter (fun ε : Fin n → Bool ↦
              (Finset.univ.filter fun i ↦ ε i).card % 2 = 0),
            ∫ θ in tumuraAngleBox n,
              tumuraJacobianWeight n θ * f (orthogonalParamProd n ε θ)) := by
  have hvol :
      2 ^ (n - 1) * characteristicManifoldVol n = TauCeti.specialOrthogonalGroupVolume n := by
    rw [characteristicManifoldVol_eq_orthogonalGroupVolume_div_two_pow n,
      TauCeti.orthogonalGroupVolume_eq_two_mul_specialOrthogonalGroupVolume hn]
    have hpow : (2 : ℝ) ^ n = 2 * 2 ^ (n - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hn]
    rw [hpow]
    field_simp
  rw [tumura_orth_SO_integral_formula n hf, hvol]

end CharacteristicManifold

end Papers.arxiv_2410_13558
