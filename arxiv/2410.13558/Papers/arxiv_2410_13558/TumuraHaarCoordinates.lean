module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoming Wang, "An explicit formula for
   zonal polynomials", arXiv:2410.13558, https://arxiv.org/abs/2410.13558. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_13558/README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Papers.arxiv_2410_13558.OrthogonalPolar

import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# Spherical Coordinates and Jacobian Pushforward for Tumura's Haar Formula

Develops the spherical parametrization `sphUnitVec`, angular Jacobian weights `sphJacobian` and
`tumuraJacobianWeight`, and the Euclidean area-formula pushforward identifying the weighted
Lebesgue measure on `sphereAngleBox m` with the spherical surface measure `(volume).toSphere` on
`Sᵐ ⊆ ℝᵐ⁺¹`, supporting Theorem 3.2 (Section 3.2, lines 290–326) of Haoming Wang, *An explicit
formula for zonal polynomials* (`arXiv:2410.13558`, `CC0 1.0`).

## Main declarations

* `Papers.arxiv_2410_13558.tumuraJacobianWeight`,
  `Papers.arxiv_2410_13558.tumuraHaarIntegralWeight`,
  `Papers.arxiv_2410_13558.sphJacobian`: Tumura and spherical Jacobian weights.
* `Papers.arxiv_2410_13558.sphUnitVec`,
  `Papers.arxiv_2410_13558.continuous_sphUnitVec`: spherical parametrization of `Sᵐ`.
* `Papers.arxiv_2410_13558.map_sphUnitVec_eq_toSphere`: pushforward of the weighted
  angle-box measure to the spherical surface measure `(volume).toSphere`.

## Source correspondence

* `inventiones.tex` Section 3.2 (lines 290–326).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2410_13558

open MeasureTheory Metric Set
open scoped ENNReal Matrix

private abbrev Euc (k : ℕ) := EuclideanSpace ℝ (Fin k)
private noncomputable abbrev Sph (k : ℕ) := sphere (0 : Euc k) 1
private lemma sphVec_zero (φ : Fin 0 → ℝ) : sphVec 0 φ = fun _ ↦ 1 := rfl
private lemma sphVec_succ (m : ℕ) (φ : Fin (m + 1) → ℝ) :
    sphVec (m + 1) φ =
      Fin.cases (Real.cos (φ 0)) (fun r' ↦ -Real.sin (φ 0) * sphVec m (fun j ↦ φ j.succ) r') := rfl
private lemma mem_sphereAngleClosedBox_iff {m : ℕ} {φ : Fin m → ℝ} :
    φ ∈ sphereAngleClosedBox m ↔ ∀ j : Fin m,
      if j.1 + 1 < m then φ j ∈ Set.Icc 0 Real.pi else φ j ∈ Set.Ico 0 (2 * Real.pi) := Iff.rfl

/-! ### Section 1: Tumura and spherical Jacobian weights -/

/-- Tumura's angular Jacobian weight `∏_{i=0}^{n-3} ∏_{j=i}^{n-3} |sin(θ_{ij})|^{n - j - 2}`. -/
noncomputable def tumuraJacobianWeight (n : ℕ) (θ : Fin n → Fin n → ℝ) : ℝ :=
  ∏ i ∈ (Finset.range (n - 2)).attach, ∏ j ∈ (Finset.Ico i.1 (n - 2)).attach,
    |Real.sin (θ ⟨i.1, by have := Finset.mem_range.mp i.2; omega⟩
      ⟨j.1, by have := Finset.mem_Ico.mp j.2; omega⟩)| ^ (n - j.1 - 2)

theorem tumuraJacobianWeight_def (n : ℕ) (θ : Fin n → Fin n → ℝ) :
    tumuraJacobianWeight n θ =
      ∏ i ∈ (Finset.range (n - 2)).attach, ∏ j ∈ (Finset.Ico i.1 (n - 2)).attach,
        |Real.sin (θ ⟨i.1, by have := Finset.mem_range.mp i.2; omega⟩
          ⟨j.1, by have := Finset.mem_Ico.mp j.2; omega⟩)| ^ (n - j.1 - 2) := by rfl

theorem tumuraJacobianWeight_nonneg (n : ℕ) (θ : Fin n → Fin n → ℝ) :
    0 ≤ tumuraJacobianWeight n θ := by
  rw [tumuraJacobianWeight_def]; positivity

@[simp]
theorem tumuraJacobianWeight_zero (θ : Fin 0 → Fin 0 → ℝ) :
    tumuraJacobianWeight 0 θ = 1 := by simp [tumuraJacobianWeight]
@[simp]
theorem tumuraJacobianWeight_one (θ : Fin 1 → Fin 1 → ℝ) :
    tumuraJacobianWeight 1 θ = 1 := by simp [tumuraJacobianWeight]
@[simp]
theorem tumuraJacobianWeight_two (θ : Fin 2 → Fin 2 → ℝ) :
    tumuraJacobianWeight 2 θ = 1 := by simp [tumuraJacobianWeight]

/-- Normalization factor `((2 : ℝ)⁻¹) ^ (n - 1)` accounting for the `2 ^ (n - 1)` sign-choice
multiplicity in Tumura's Givens–reflection parametrization of `O(n)`. -/
noncomputable def tumuraHaarIntegralWeight (n : ℕ) : ℝ := ((2 : ℝ)⁻¹) ^ (n - 1)

theorem tumuraHaarIntegralWeight_def (n : ℕ) :
    tumuraHaarIntegralWeight n = ((2 : ℝ)⁻¹) ^ (n - 1) := by rfl

/-- Spherical surface Jacobian `∏_{k=0}^{m-2} |sin(φ_k)|^{m - 1 - k}` on `Sᵐ ⊆ ℝᵐ⁺¹`. -/
noncomputable def sphJacobian (m : ℕ) (φ : Fin m → ℝ) : ℝ :=
  ∏ k ∈ (Finset.range (m - 1)).attach,
    |Real.sin (φ ⟨k.1, by have := Finset.mem_range.mp k.2; omega⟩)| ^ (m - 1 - k.1)

theorem sphJacobian_def (m : ℕ) (φ : Fin m → ℝ) :
    sphJacobian m φ =
      ∏ k ∈ (Finset.range (m - 1)).attach,
        |Real.sin (φ ⟨k.1, by have := Finset.mem_range.mp k.2; omega⟩)| ^ (m - 1 - k.1) := by rfl

@[simp]
theorem sphJacobian_zero (φ : Fin 0 → ℝ) : sphJacobian 0 φ = 1 := by simp [sphJacobian]

theorem sphJacobian_nonneg (m : ℕ) (φ : Fin m → ℝ) : 0 ≤ sphJacobian m φ := by
  rw [sphJacobian_def]; positivity

private lemma continuous_prod_finset {ι α : Type*} (s : Finset ι) {f : ι → α → ℝ}
    [TopologicalSpace α] (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun a ↦ ∏ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem continuous_sphJacobian (m : ℕ) : Continuous (sphJacobian m) := by
  unfold sphJacobian
  exact continuous_prod_finset _ fun _ _ ↦
    ((Real.continuous_sin.comp (continuous_apply _)).abs.pow _)

theorem continuous_tumuraJacobianWeight (n : ℕ) : Continuous (tumuraJacobianWeight n) := by
  unfold tumuraJacobianWeight
  exact continuous_prod_finset _ fun _ _ ↦ continuous_prod_finset _ fun _ _ ↦
    ((Real.continuous_sin.comp (continuous_apply_apply _ _)).abs.pow _)

private lemma tumuraJacobianWeight_eq_prod_range (n : ℕ) (θ : Fin n → Fin n → ℝ) :
    tumuraJacobianWeight n θ =
      ∏ i ∈ Finset.range (n - 2), ∏ j ∈ Finset.Ico i (n - 2),
        if hi : i < n then if hj : j < n then
          |Real.sin (θ ⟨i, hi⟩ ⟨j, hj⟩)| ^ (n - j - 2) else 1 else 1 := by
  rw [tumuraJacobianWeight_def, ← Finset.prod_attach (Finset.range (n - 2))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Finset.prod_attach (Finset.Ico i.1 (n - 2))]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hi : i.1 < n := by have := Finset.mem_range.mp i.2; omega
  have hj : j.1 < n := by have := (Finset.mem_Ico.mp j.2).2; omega
  simp only [hi, hj, ↓reduceDIte]

private lemma sphJacobian_eq_prod_range (m : ℕ) (φ : Fin m → ℝ) :
    sphJacobian m φ =
      ∏ k ∈ Finset.range (m - 1),
        if hk : k < m then |Real.sin (φ ⟨k, hk⟩)| ^ (m - 1 - k) else 1 := by
  rw [sphJacobian_def, ← Finset.prod_attach (Finset.range (m - 1))]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hk : k.1 < m := by have := Finset.mem_range.mp k.2; omega
  simp only [hk, ↓reduceDIte]

/-- Recursive factorization of `tumuraJacobianWeight (m + 1)` into the first-row spherical
Jacobian `sphJacobian m` and the trailing `m × m` Tumura Jacobian weight. -/
theorem tumuraJacobianWeight_succ (m : ℕ) (θ : Fin (m + 1) → Fin (m + 1) → ℝ) :
    tumuraJacobianWeight (m + 1) θ =
      sphJacobian m (fun j ↦ θ 0 j.castSucc) *
        tumuraJacobianWeight m (fun i j ↦ θ i.succ j.succ) := by
  rcases m with _ | _ | d
  · simp [tumuraJacobianWeight, sphJacobian]
  · simp [tumuraJacobianWeight, sphJacobian]
  · rw [tumuraJacobianWeight_eq_prod_range, sphJacobian_eq_prod_range,
      tumuraJacobianWeight_eq_prod_range]
    have h1 : d + 2 + 1 - 2 = d + 1 := by omega
    have h2 : d + 2 - 1 = d + 1 := by omega
    have h3 : d + 2 - 2 = d := by omega
    rw [h1, h2, h3, Finset.prod_range_succ', mul_comm, ← Finset.range_eq_Ico]
    congr 1
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hj' := Finset.mem_range.mp hj
      have hja : j < d + 2 + 1 := by omega
      have hjb : j < d + 2 := by omega
      simp only [Nat.zero_lt_succ, hja, hjb, ↓reduceDIte]; congr 1; omega
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hi' := Finset.mem_range.mp hi
      refine Finset.prod_bij (fun j _ ↦ j - 1)
        (fun j hj ↦ Finset.mem_Ico.mpr
          ⟨by have := (Finset.mem_Ico.mp hj).1; omega,
           by have := (Finset.mem_Ico.mp hj).2; omega⟩)
        (fun j₁ hj₁ j₂ hj₂ h ↦ by
          have := (Finset.mem_Ico.mp hj₁).1; have := (Finset.mem_Ico.mp hj₂).1; omega)
        (fun q hq ↦ by
          have := Finset.mem_Ico.mp hq
          exact ⟨q + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun j hj ↦ by
          have := Finset.mem_Ico.mp hj
          have hia : i < d + 2 := by omega
          have hib : i + 1 < d + 2 + 1 := by omega
          have hja : j - 1 < d + 2 := by omega
          have hjb : j < d + 2 + 1 := by omega
          simp only [hia, hib, hja, hjb, ↓reduceDIte]
          have hidx : (⟨j - 1, hja⟩ : Fin (d + 2)).succ = ⟨j, hjb⟩ := by ext; simp; omega
          rw [hidx]; congr 1; omega)

/-! ### Section 2: Spherical parametrization, derivative norm-determinant, and area pushforward -/

theorem sphVec_norm_sq (m : ℕ) (φ : Fin m → ℝ) :
    ∑ r : Fin (m + 1), (sphVec m φ r) ^ 2 = 1 := by
  induction m with
  | zero => simp [sphVec_zero]
  | succ m ih =>
    rw [sphVec_succ]; simp only [Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ, neg_mul,
      neg_sq, mul_pow, ← Finset.mul_sum, ih, mul_one]; exact Real.cos_sq_add_sin_sq (φ 0)

theorem sphere_ofLp_norm_sq {k : ℕ} (u : sphere (0 : EuclideanSpace ℝ (Fin k)) 1) :
    ∑ r : Fin k, (u.1.ofLp r) ^ 2 = 1 := by
  have h := mem_sphere_zero_iff_norm.mp u.2
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg u.1) two_ne_zero, EuclideanSpace.norm_sq_eq] at h
  simpa [Real.norm_eq_abs, sq_abs] using h

/-- Spherical parametrization `φ ↦ sphVec m φ` bundled as a point on the unit sphere `Sᵐ`. -/
noncomputable def sphUnitVec (m : ℕ) (φ : Fin m → ℝ) :
    sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 :=
  ⟨WithLp.toLp 2 (sphVec m φ), by
    rw [mem_sphere_zero_iff_norm, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
      EuclideanSpace.norm_sq_eq]
    simpa [Real.norm_eq_abs, sq_abs] using sphVec_norm_sq m φ⟩

@[simp]
theorem sphUnitVec_coe_ofLp (m : ℕ) (φ : Fin m → ℝ) :
    ((sphUnitVec m φ : EuclideanSpace ℝ (Fin (m + 1))).ofLp) = sphVec m φ := by rfl

private noncomputable def sphLp (m : ℕ) (w : Euc m) : Euc (m + 1) := WithLp.toLp 2 (sphVec m w.ofLp)

private lemma contDiff_sphVec (m : ℕ) : ContDiff ℝ 1 (sphVec m) := by
  let proj (k : ℕ) (r : Fin k) : (Fin k → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) r
  induction m with
  | zero => exact contDiff_const
  | succ m ih =>
    refine contDiff_pi.mpr (Fin.cases ?_ fun r' ↦ ?_)
    · exact Real.contDiff_cos.comp ((proj (m + 1) 0).contDiff (n := 1))
    · have htail : ContDiff ℝ 1 fun φ : Fin (m + 1) → ℝ ↦ sphVec m (fun j ↦ φ j.succ) r' :=
        ((proj (m + 1) r').contDiff (n := 1)).comp
          (ih.comp (contDiff_pi.mpr fun j ↦ (proj (m + 1) j.succ).contDiff (n := 1)))
      exact ((Real.contDiff_sin.comp ((proj (m + 1) 0).contDiff (n := 1))).neg).mul htail

private lemma contDiff_sphLp (m : ℕ) : ContDiff ℝ 1 (sphLp m) :=
  (WithLp.linearEquiv 2 ℝ (Fin (m + 1) → ℝ)).symm.toContinuousLinearMap.contDiff.comp
    ((contDiff_sphVec m).comp (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).toContinuousLinearMap.contDiff)

theorem continuous_sphUnitVec (m : ℕ) : Continuous (sphUnitVec m) :=
  Continuous.subtype_mk ((contDiff_sphLp m).continuous.comp (PiLp.continuous_toLp 2 _)) _

private lemma fderiv_sphVec_succ_apply (m : ℕ) (φ h : Fin (m + 1) → ℝ) :
    fderiv ℝ (sphVec (m + 1)) φ h =
      Fin.cases (-Real.sin (φ 0) * h 0)
        (fun r' ↦ -Real.cos (φ 0) * sphVec m (fun j ↦ φ j.succ) r' * h 0 -
          Real.sin (φ 0) * fderiv ℝ (sphVec m) (fun j ↦ φ j.succ) (fun j ↦ h j.succ) r') := by
  let projR (r : Fin (m + 1)) :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) ↦ ℝ) r
  let tailL : (Fin (m + 1) → ℝ) →L[ℝ] (Fin m → ℝ) := ContinuousLinearMap.pi fun j ↦ projR j.succ
  have hdiff_m : DifferentiableAt ℝ (sphVec m) (tailL φ) :=
    ((contDiff_sphVec m).differentiable one_ne_zero).differentiableAt
  have hp0 : HasFDerivAt (fun x : Fin (m + 1) → ℝ ↦ x 0) (projR 0) φ := (projR 0).hasFDerivAt
  have hsin : HasFDerivAt (fun x : Fin (m + 1) → ℝ ↦ -Real.sin (x 0))
      ((-Real.cos (φ 0)) • projR 0) φ := by convert hp0.sin.neg using 1; ext; simp
  have hpi : HasFDerivAt (sphVec (m + 1))
      (ContinuousLinearMap.pi (Fin.cases ((-Real.sin (φ 0)) • projR 0) fun r' ↦
        (-Real.sin (φ 0)) • ((projR r').comp ((fderiv ℝ (sphVec m) (tailL φ)).comp tailL)) +
          sphVec m (tailL φ) r' • ((-Real.cos (φ 0)) • projR 0))) φ :=
    hasFDerivAt_pi.mpr (Fin.cases hp0.cos fun r' ↦
      hsin.mul ((projR r').hasFDerivAt.comp φ (hdiff_m.hasFDerivAt.comp φ tailL.hasFDerivAt)))
  have htail_eq : ∀ x : Fin (m + 1) → ℝ, tailL x = fun j : Fin m ↦ x j.succ := fun _ ↦ rfl
  rw [hpi.fderiv]; ext r; refine Fin.cases (by simp [projR]) (fun r' ↦ ?_) r
  simp only [ContinuousLinearMap.pi_apply, Fin.cases_succ, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, projR, ContinuousLinearMap.proj_apply, smul_eq_mul, htail_eq]
  ring

private lemma inner_sphVec_fderiv_eq_zero (m : ℕ) (φ h : Fin m → ℝ) :
    ∑ r : Fin (m + 1), sphVec m φ r * fderiv ℝ (sphVec m) φ h r = 0 := by
  let projR (r : Fin (m + 1)) :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) ↦ ℝ) r
  have hdiff : DifferentiableAt ℝ (sphVec m) φ :=
    ((contDiff_sphVec m).differentiable one_ne_zero).differentiableAt
  have hd : HasFDerivAt (fun x : Fin m → ℝ ↦ ∑ r : Fin (m + 1), sphVec m x r * sphVec m x r)
      (∑ r : Fin (m + 1), (sphVec m φ r • ((projR r).comp (fderiv ℝ (sphVec m) φ)) +
        sphVec m φ r • ((projR r).comp (fderiv ℝ (sphVec m) φ)))) φ :=
    HasFDerivAt.fun_sum fun r _ ↦ ((projR r).hasFDerivAt.comp φ hdiff.hasFDerivAt).mul
      ((projR r).hasFDerivAt.comp φ hdiff.hasFDerivAt)
  rw [show (fun x : Fin m → ℝ ↦ ∑ r : Fin (m + 1), sphVec m x r * sphVec m x r) = fun _ ↦ (1 : ℝ) by
    ext x; simpa [sq] using sphVec_norm_sq m x] at hd
  have heq := congrArg (fun L : (Fin m → ℝ) →L[ℝ] ℝ ↦ L h) ((hasFDerivAt_const (1 : ℝ) φ).unique hd)
  simp only [projR, zero_apply, FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    Finset.sum_add_distrib, ← two_mul] at heq; linarith

private lemma fderiv_sphVec_norm_sq (m : ℕ) (φ h : Fin m → ℝ) :
    ∑ r : Fin (m + 1), (fderiv ℝ (sphVec m) φ h r) ^ 2 =
      ∑ j : Fin m, (∏ k ∈ (Finset.range j.1).attach,
        (Real.sin (φ ⟨k.1, by have := Finset.mem_range.mp k.2; omega⟩)) ^ 2) * (h j) ^ 2 := by
  induction m with
  | zero => rw [Subsingleton.elim h 0, map_zero]; simp
  | succ m ih =>
    rw [fderiv_sphVec_succ_apply, Fin.sum_univ_succ]
    set u := sphVec m (fun j ↦ φ j.succ)
    set v := fderiv ℝ (sphVec m) (fun j ↦ φ j.succ) (fun j ↦ h j.succ)
    simp only [Fin.cases_zero, Fin.cases_succ]
    have hexp : ∑ r' : Fin (m + 1), (-Real.cos (φ 0) * u r' * h 0 - Real.sin (φ 0) * v r') ^ 2 =
        (Real.cos (φ 0)) ^ 2 * (h 0) ^ 2 * ∑ r' : Fin (m + 1), (u r') ^ 2 +
        2 * Real.cos (φ 0) * Real.sin (φ 0) * h 0 * ∑ r' : Fin (m + 1), u r' * v r' +
        (Real.sin (φ 0)) ^ 2 * ∑ r' : Fin (m + 1), (v r') ^ 2 := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hexp, sphVec_norm_sq m _, inner_sphVec_fderiv_eq_zero m _ _,
      ih (fun j ↦ φ j.succ) (fun j ↦ h j.succ), ← add_assoc,
      show (-Real.sin (φ 0) * h 0) ^ 2 + ((Real.cos (φ 0)) ^ 2 * (h 0) ^ 2 * 1 +
        2 * Real.cos (φ 0) * Real.sin (φ 0) * h 0 * 0) = (h 0) ^ 2 by
        linear_combination (h 0) ^ 2 * Real.sin_sq_add_cos_sq (φ 0),
      Fin.sum_univ_succ,
      show (∏ k ∈ (Finset.range (0 : Fin (m + 1)).1).attach,
        (Real.sin (φ ⟨k.1, by have := Finset.mem_range.mp k.2; omega⟩)) ^ 2) = 1 by simp,
      one_mul, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hA : (∏ k ∈ (Finset.range j.succ.1).attach,
        (Real.sin (φ ⟨k.1, by have := Finset.mem_range.mp k.2; omega⟩)) ^ 2) =
        ∏ k ∈ Finset.range j.succ.1,
          if hk : k < m + 1 then (Real.sin (φ ⟨k, hk⟩)) ^ 2 else 1 := by
      rw [← Finset.prod_attach (Finset.range j.succ.1)]
      exact Finset.prod_congr rfl fun k _ ↦ by
        have hk : k.1 < m + 1 := by have := Finset.mem_range.mp k.2; omega
        simp only [hk, ↓reduceDIte]
    have hB : (∏ k ∈ (Finset.range j.1).attach,
        (Real.sin (φ ⟨k.1 + 1, by have := Finset.mem_range.mp k.2; omega⟩)) ^ 2) =
        ∏ k ∈ Finset.range j.1,
          if hk : k + 1 < m + 1 then (Real.sin (φ ⟨k + 1, hk⟩)) ^ 2 else 1 := by
      rw [← Finset.prod_attach (Finset.range j.1)]
      exact Finset.prod_congr rfl fun k _ ↦ by
        have hk : k.1 + 1 < m + 1 := by have := Finset.mem_range.mp k.2; omega
        simp only [hk, ↓reduceDIte]
    simp only [Fin.succ_mk]
    rw [hA, hB, Fin.val_succ, Finset.prod_range_succ', mul_comm]
    simp only [Nat.zero_lt_succ, ↓reduceDIte, Fin.zero_eta]; ring

private lemma prod_range_sq_sin_eq_sphJacobian_sq (m : ℕ) (φ : Fin m → ℝ) :
    (∏ j : Fin m, ∏ k ∈ (Finset.range j.1).attach,
      (Real.sin (φ ⟨k.1, by have := Finset.mem_range.mp k.2; omega⟩)) ^ 2) =
      (sphJacobian m φ) ^ 2 := by
  symm; rw [sphJacobian_def, ← Finset.prod_pow,
    show (∏ k ∈ (Finset.range (m - 1)).attach,
      (|Real.sin (φ ⟨k.1, by have := Finset.mem_range.mp k.2; omega⟩)| ^ (m - 1 - k.1)) ^ 2) =
      ∏ k ∈ (Finset.range (m - 1)).attach, ∏ _j ∈ Finset.Ico (k.1 + 1) m,
        (Real.sin (φ ⟨k.1, by have := Finset.mem_range.mp k.2; omega⟩)) ^ 2 from
    Finset.prod_congr rfl fun k _ ↦ by
      have hk := Finset.mem_range.mp k.2
      rw [Finset.prod_const, Nat.card_Ico, ← pow_mul, mul_comm (m - 1 - k.1) 2, pow_mul, sq_abs]
      congr 1; omega,
    ← Finset.prod_sigma ((Finset.range (m - 1)).attach) (fun k ↦ Finset.Ico (k.1 + 1) m)
      (fun q ↦ (Real.sin (φ ⟨q.1.1, by have := Finset.mem_range.mp q.1.2; omega⟩)) ^ 2),
    ← Finset.prod_sigma Finset.univ (fun j : Fin m ↦ (Finset.range j.1).attach)
      (fun p ↦ (Real.sin (φ ⟨p.2.1, by have := Finset.mem_range.mp p.2.2; omega⟩)) ^ 2)]
  refine Finset.prod_bij
    (fun q hq ↦ ⟨⟨q.2, by
        have := Finset.mem_range.mp q.1.2
        have := (Finset.mem_Ico.mp (Finset.mem_sigma.mp hq).2).2; omega⟩,
      ⟨q.1.1, Finset.mem_range.mpr (by
        have := (Finset.mem_Ico.mp (Finset.mem_sigma.mp hq).2).1
        change q.1.1 < q.2; omega)⟩⟩)
    (fun _ _ ↦ Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_attach _ _⟩)
    (fun q₁ _ q₂ _ h ↦ by
      cases q₁ with | mk a₁ b₁ => cases q₂ with | mk a₂ b₂ =>
      simp only [Sigma.mk.inj_iff] at h; obtain rfl := Fin.mk.inj h.1
      have h2 := eq_of_heq h.2; injection h2 with hval; obtain rfl := Subtype.ext hval; rfl)
    (fun p _ ↦ by
      have hp := Finset.mem_range.mp p.2.2
      exact ⟨⟨⟨p.2.1, Finset.mem_range.mpr (by omega)⟩, p.1.1⟩,
        Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _,
          Finset.mem_Ico.mpr ⟨by dsimp only; omega, by dsimp only; omega⟩⟩, rfl⟩)
    (fun _ _ ↦ rfl)

private lemma fderiv_sphLp_eq (m : ℕ) (w : Euc m) :
    fderiv ℝ (sphLp m) w =
      ((WithLp.linearEquiv 2 ℝ (Fin (m + 1) → ℝ)).symm.toContinuousLinearMap).comp
        ((fderiv ℝ (sphVec m) w.ofLp).comp
          (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).toContinuousLinearMap) := by
  have hdiff : DifferentiableAt ℝ (sphVec m) w.ofLp :=
    ((contDiff_sphVec m).differentiable one_ne_zero).differentiableAt
  exact (((WithLp.linearEquiv 2 ℝ (Fin (m + 1) → ℝ)).symm.toContinuousLinearMap).hasFDerivAt.comp
    w (hdiff.hasFDerivAt.comp w
      (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).toContinuousLinearMap.hasFDerivAt)).fderiv

private lemma normDet_fderiv_sphLp (m : ℕ) (w : Euc m) :
    (fderiv ℝ (sphLp m) w).normDet = sphJacobian m w.ofLp := by
  let c : Fin m → ℝ := fun j ↦ ∏ k ∈ (Finset.range j.1).attach,
    |Real.sin (w.ofLp ⟨k.1, by have := Finset.mem_range.mp k.2; omega⟩)|
  let L := (fderiv ℝ (sphLp m) w).toLinearMap
  let D := Matrix.toEuclideanLin (Matrix.diagonal c)
  have hD_apply : ∀ (x : Euc m) (j : Fin m), (D x).ofLp j = c j * x.ofLp j :=
    fun _ _ ↦ by simp [D, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
  have hc_sq : ∀ j : Fin m, c j ^ 2 = ∏ k ∈ (Finset.range j.1).attach,
      (Real.sin (w.ofLp ⟨k.1, by have := Finset.mem_range.mp k.2; omega⟩)) ^ 2 := fun j ↦ by
    dsimp only [c]; rw [← Finset.prod_pow]; exact Finset.prod_congr rfl fun _ _ ↦ sq_abs _
  have hnorm_eq : ∀ h : Euc m, ‖L h‖ ^ 2 = ‖D h‖ ^ 2 := fun h ↦ by
    have hL : L h = WithLp.toLp 2 (fderiv ℝ (sphVec m) w.ofLp h.ofLp) := by
      change fderiv ℝ (sphLp m) w h = _; rw [fderiv_sphLp_eq]; rfl
    rw [hL, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]; rw [fderiv_sphVec_norm_sq]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hD_apply, mul_pow, hc_sq]
  have hadj_eq : L.adjoint ∘ₗ L = D.adjoint ∘ₗ D := by
    refine LinearMap.ext fun x ↦ ext_inner_left ℝ fun y ↦ ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.adjoint_inner_right]
    rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
      real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
      ← map_add, ← map_add, ← sq, ← sq, ← sq, ← sq, ← sq, ← sq,
      hnorm_eq (y + x), hnorm_eq y, hnorm_eq x]
  have hD_adj : D.adjoint ∘ₗ D = Matrix.toEuclideanLin (Matrix.diagonal fun j ↦ c j ^ 2) := by
    refine LinearMap.ext fun x ↦ ext_inner_left ℝ fun y ↦ ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.adjoint_inner_right,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, hD_apply,
      Matrix.toLpLin_apply, Matrix.mulVec_diagonal]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsq : L.normDet ^ 2 = (sphJacobian m w.ofLp) ^ 2 := by
    have hnsq := LinearMap.normDet_sq L
    rw [hadj_eq, hD_adj, LinearMap.det_toLpLin 2 _, Matrix.det_diagonal] at hnsq
    have hcast : (L.normDet ^ 2 : ℝ) = ∏ i : Fin m, c i ^ 2 := by exact_mod_cast hnsq
    rw [hcast, Finset.prod_congr rfl (fun j _ ↦ hc_sq j), prod_range_sq_sin_eq_sphJacobian_sq]
  nlinarith [(fderiv ℝ (sphLp m) w).toLinearMap.normDet_nonneg, sphJacobian_nonneg m w.ofLp]

private def openSphereAngleBox (m : ℕ) : Set (Fin m → ℝ) :=
  {φ | ∀ j : Fin m,
    if j.1 + 1 < m then φ j ∈ Set.Ioo 0 Real.pi else φ j ∈ Set.Ioo 0 (2 * Real.pi)}

private lemma isOpen_openSphereAngleBox (m : ℕ) : IsOpen (openSphereAngleBox m) := by
  have heq : openSphereAngleBox m = Set.pi Set.univ fun j : Fin m ↦
      if j.1 + 1 < m then Set.Ioo 0 Real.pi else Set.Ioo 0 (2 * Real.pi) := by
    ext φ; simp only [openSphereAngleBox, mem_ofPred_eq, mem_pi, mem_univ, forall_true_left]
    refine forall_congr' fun _ ↦ ?_; split_ifs <;> rfl
  rw [heq]; exact isOpen_set_pi Set.finite_univ fun _ _ ↦ by split_ifs <;> exact isOpen_Ioo

private lemma injOn_sphVec_openSphereAngleBox (m : ℕ) (hm : 1 ≤ m) :
    Set.InjOn (sphVec m) (openSphereAngleBox m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  induction k with
  | zero =>
    intro φ₁ hφ₁ φ₂ hφ₂ heq
    have h0₁ : φ₁ 0 ∈ Set.Ioo 0 (2 * Real.pi) := by simpa [openSphereAngleBox] using hφ₁ 0
    have h0₂ : φ₂ 0 ∈ Set.Ioo 0 (2 * Real.pi) := by simpa [openSphereAngleBox] using hφ₂ 0
    have hcos : Real.cos (φ₁ 0) = Real.cos (φ₂ 0) := by simpa [sphVec_succ] using congrFun heq 0
    have hsin : Real.sin (φ₁ 0) = Real.sin (φ₂ 0) := by
      have h1 := congrFun heq ⟨1, by omega⟩
      simp only [sphVec_succ, sphVec_zero,
        show (⟨1, by omega⟩ : Fin 2) = (0 : Fin 1).succ from rfl, Fin.cases_succ] at h1
      linarith
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp (by
      rw [Complex.exp_mul_I, Complex.exp_mul_I]
      simp [← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin] :
      Complex.exp ((φ₁ 0 : ℂ) * Complex.I) = Complex.exp ((φ₂ 0 : ℂ) * Complex.I))
    have hn_im := congrArg Complex.im hn
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.I_im, mul_one,
      Complex.ofReal_im, Complex.I_re, mul_zero, sub_zero, zero_mul, add_zero, Complex.add_im,
      Complex.intCast_im, Complex.intCast_re, Complex.re_ofNat] at hn_im
    have hpi : 0 < 2 * Real.pi := by linarith [Real.pi_pos]
    have h1 : n < 1 := by
      exact_mod_cast (mul_lt_mul_iff_of_pos_right hpi).mp
        (by linarith [h0₁.2, h0₂.1] : (n : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi))
    have h2 : (-1 : ℤ) < n := by
      exact_mod_cast (mul_lt_mul_iff_of_pos_right hpi).mp
        (by linarith [h0₁.1, h0₂.2] : (-1 : ℝ) * (2 * Real.pi) < (n : ℝ) * (2 * Real.pi))
    have hn0 : n = 0 := by omega
    subst hn0; simp only [Int.cast_zero, zero_mul, add_zero] at hn_im
    ext j; fin_cases j; exact hn_im
  | succ k ih =>
    intro φ₁ hφ₁ φ₂ hφ₂ heq
    have h0₁ : φ₁ 0 ∈ Set.Ioo 0 Real.pi := by simpa [openSphereAngleBox] using hφ₁ 0
    have h0₂ : φ₂ 0 ∈ Set.Ioo 0 Real.pi := by simpa [openSphereAngleBox] using hφ₂ 0
    have h0_eq : φ₁ 0 = φ₂ 0 :=
      Real.injOn_cos (Set.Ioo_subset_Icc_self h0₁) (Set.Ioo_subset_Icc_self h0₂)
        (by simpa [sphVec_succ] using congrFun heq 0)
    have htail_phi := ih (Nat.le_add_left 1 k)
      (fun j ↦ by simpa [openSphereAngleBox] using hφ₁ j.succ)
      (fun j ↦ by simpa [openSphereAngleBox] using hφ₂ j.succ) (by
        funext r'; have hr' := congrFun heq r'.succ
        simp only [sphVec_succ, Fin.cases_succ, h0_eq] at hr'
        exact mul_left_cancel₀ (neg_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi h0₂.1 h0₂.2).ne') hr')
    ext j; exact Fin.cases h0_eq (fun j' ↦ congrFun htail_phi j') j

private lemma exists_sphVec_mem_closedBox {m : ℕ} (hm : 1 ≤ m) {v : Fin (m + 1) → ℝ}
    (hv : ∑ r : Fin (m + 1), (v r) ^ 2 = 1) :
    ∃ φ ∈ sphereAngleClosedBox m, sphVec m φ = v := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  induction k with
  | zero =>
    let z : ℂ := (v 0 : ℂ) - (v 1 : ℂ) * Complex.I
    have hnorm : ‖z‖ = 1 := by
      have hsq : ‖z‖ ^ 2 = 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        have hv2 : (v 0) ^ 2 + (v 1) ^ 2 = 1 := by simpa [Fin.sum_univ_two] using hv
        simp only [z, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_self, sub_zero, Complex.sub_im,
          Complex.mul_im, zero_sub]
        linarith
      nlinarith [norm_nonneg z]
    have hz0 : z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnorm; norm_num at hnorm
    let a := Complex.arg z; let φ₀ := if 0 ≤ a then a else a + 2 * Real.pi
    have hφ₀ : φ₀ ∈ Set.Ico 0 (2 * Real.pi) := by
      dsimp only [φ₀]; split_ifs with ha
      · exact ⟨ha, lt_of_le_of_lt (Complex.arg_le_pi z) (by linarith [Real.pi_pos])⟩
      · push Not at ha; exact ⟨by linarith [Complex.neg_pi_lt_arg z], by linarith⟩
    have hcos : Real.cos φ₀ = v 0 := by
      have hc := Complex.cos_arg hz0; rw [hnorm, div_one] at hc
      dsimp only [φ₀]; split_ifs; · simpa [z] using hc
      · rw [Real.cos_add_two_pi]; simpa [z] using hc
    have hsin : Real.sin φ₀ = -v 1 := by
      have hs := Complex.sin_arg z; rw [hnorm, div_one] at hs
      dsimp only [φ₀]; split_ifs; · simpa [z] using hs
      · rw [Real.sin_add_two_pi]; simpa [z] using hs
    refine ⟨fun _ ↦ φ₀, fun j ↦ by fin_cases j; simpa using hφ₀, ?_⟩
    ext r; fin_cases r
    · simp [sphVec_succ, hcos]
    · simp only [sphVec_succ, sphVec_zero, hsin, mul_one, neg_neg]
      rw [show (⟨1, by omega⟩ : Fin 2) = (0 : Fin 1).succ from rfl, Fin.cases_succ]; rfl
  | succ k ih =>
    let tailSq := ∑ r' : Fin (k + 2), (v r'.succ) ^ 2
    have hv_split : (v 0) ^ 2 + tailSq = 1 := by simpa [Fin.sum_univ_succ, tailSq] using hv
    have htail_nonneg : 0 ≤ tailSq := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hbounds : -1 ≤ v 0 ∧ v 0 ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    let φ₀ := Real.arccos (v 0)
    have hcos0 : Real.cos φ₀ = v 0 := Real.cos_arccos hbounds.1 hbounds.2
    have hsin0 : Real.sin φ₀ = Real.sqrt tailSq := by
      rw [Real.sin_arccos, show 1 - (v 0) ^ 2 = tailSq by linarith]
    by_cases hρ : tailSq = 0
    · have hv_tail : ∀ r' : Fin (k + 2), v r'.succ = 0 := fun r' ↦ by
        have hle := Finset.single_le_sum (fun i _ ↦ sq_nonneg (v i.succ)) (Finset.mem_univ r')
        dsimp only [tailSq] at hρ; rw [hρ] at hle
        exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
      refine ⟨Fin.cases φ₀ (fun _ ↦ 0), Fin.cases
        (by simp [φ₀, Real.arccos_nonneg, Real.arccos_le_pi])
        fun _ ↦ by simp only [Fin.cases_succ]; split_ifs <;> constructor <;> positivity, ?_⟩
      ext r; refine Fin.cases ?_ (fun _ ↦ ?_) r <;> simp [sphVec_succ, hcos0, hsin0, hρ, hv_tail]
    · have hρ_pos : 0 < Real.sqrt tailSq :=
        Real.sqrt_pos.mpr (lt_of_le_of_ne htail_nonneg (Ne.symm hρ))
      obtain ⟨φ', hφ'_box, hφ'_eq⟩ := ih (Nat.le_add_left 1 k)
        (v := fun r' ↦ -v r'.succ / Real.sqrt tailSq) (by
          simp only [div_pow, neg_sq, Real.sq_sqrt htail_nonneg, ← Finset.sum_div]
          exact div_self hρ)
      refine ⟨Fin.cases φ₀ φ', Fin.cases
        (by simp [φ₀, Real.arccos_nonneg, Real.arccos_le_pi])
        (fun j' ↦ by
          have hj' := hφ'_box j'; simp only [Fin.cases_succ, Fin.val_succ]
          split_ifs at hj' ⊢ <;> first | exact hj' | omega), ?_⟩
      ext r; refine Fin.cases (by simp [sphVec_succ, hcos0]) (fun r' ↦ ?_) r
      have hrow := congrFun hφ'_eq r'; rw [sphVec_succ]
      simp only [Fin.cases_zero, Fin.cases_succ, hsin0, hrow]; field_simp [hρ_pos.ne']

private lemma volume_sphereAngleClosedBox_sdiff_open (m : ℕ) :
    (volume : Measure (Fin m → ℝ)) (sphereAngleClosedBox m \ openSphereAngleBox m) = 0 := by
  have hcoord : ∀ (j : Fin m) (c : ℝ), (volume : Measure (Fin m → ℝ)) {φ | φ j = c} = 0 :=
    fun j c ↦ by
      rw [show {φ : Fin m → ℝ | φ j = c} =
          Set.pi Set.univ (fun i : Fin m ↦ if i = j then {c} else Set.univ) by
            ext φ; simp [eq_comm],
        MeasureTheory.volume_pi_pi]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  have hsub : sphereAngleClosedBox m \ openSphereAngleBox m ⊆
      ⋃ j : Fin m, ({φ : Fin m → ℝ | φ j = 0} ∪ {φ : Fin m → ℝ | φ j = Real.pi}) := by
    intro φ ⟨hcl, hnotop⟩; simp only [openSphereAngleBox, mem_ofPred_eq, not_forall] at hnotop
    obtain ⟨j, hj⟩ := hnotop; simp only [mem_iUnion, mem_union, mem_ofPred_eq]; refine ⟨j, ?_⟩
    have hjcl := hcl j; split_ifs at hjcl hj
    · rcases eq_or_lt_of_le hjcl.1 with h0 | h0
      · exact Or.inl h0.symm
      · by_cases hpi : φ j = Real.pi
        · exact Or.inr hpi
        · exact False.elim (hj ⟨h0, lt_of_le_of_ne hjcl.2 hpi⟩)
    · rcases eq_or_lt_of_le hjcl.1 with h0 | h0
      · exact Or.inl h0.symm
      · exact False.elim (hj ⟨h0, hjcl.2⟩)
  exact measure_mono_null hsub
    (measure_iUnion_null fun j ↦ measure_union_null (hcoord j 0) (hcoord j Real.pi))

/-- Pushforward of the spherical Jacobian-weighted Lebesgue measure on `sphereAngleBox m` under
`sphUnitVec m` equals the spherical surface measure `(volume).toSphere` on `Sᵐ` for `1 ≤ m`. -/
theorem map_sphUnitVec_eq_toSphere (m : ℕ) (hm : 1 ≤ m) :
    ((volume.restrict (sphereAngleBox m)).withDensity
        (fun φ ↦ ENNReal.ofReal (sphJacobian m φ))).map
      (sphUnitVec m) = (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere := by
  let eLp := WithLp.linearEquiv 2 ℝ (Fin m → ℝ)
  let hLp : Euc m ≃ₜ (Fin m → ℝ) :=
    { toEquiv := eLp.toEquiv, continuous_toFun := PiLp.continuous_ofLp 2 _,
      continuous_invFun := PiLp.continuous_toLp 2 _ }
  have hae_box : (sphereAngleBox m : Set (Fin m → ℝ)) =ᵐ[volume] openSphereAngleBox m := by
    rw [Filter.eventuallyEqSet_iff]
    change (volume : Measure (Fin m → ℝ))
      {φ | ¬(φ ∈ sphereAngleBox m ↔ φ ∈ openSphereAngleBox m)} = 0
    refine measure_mono_null (fun φ hφ ↦ ?_) (volume_sphereAngleClosedBox_sdiff_open m)
    simp only [mem_ofPred_eq] at hφ
    have hsub_cl : sphereAngleBox m ⊆ sphereAngleClosedBox m := fun ψ hψ j ↦ by
      have hj := hψ j; split_ifs at hj ⊢; · exact Set.Ico_subset_Icc_self hj
      · exact hj
    have hop_sub : openSphereAngleBox m ⊆ sphereAngleBox m := fun ψ hψ j ↦ by
      have hj := hψ j; split_ifs at hj ⊢ <;> exact Set.Ioo_subset_Ico_self hj
    by_cases h1 : φ ∈ sphereAngleBox m
    · exact ⟨hsub_cl h1, fun h2 ↦ hφ ⟨fun _ ↦ h2, fun _ ↦ h1⟩⟩
    · exact False.elim (hφ ⟨fun h ↦ False.elim (h1 h), fun h2 ↦ False.elim (h1 (hop_sub h2))⟩)
  rw [Measure.restrict_congr_set hae_box]
  have hcont_lp : Continuous (sphLp m) := (contDiff_sphLp m).continuous
  have hcont_u : Continuous (sphUnitVec m) := continuous_sphUnitVec m
  let Bbox : Set (Euc m) :=
    WithLp.ofLp ⁻¹' Set.pi Set.univ fun _ : Fin m ↦ Set.Icc (0 : ℝ) (2 * Real.pi)
  have hfd_cont : Continuous fun w : Euc m ↦ fderiv ℝ (sphLp m) w := by
    rw [show (fun w : Euc m ↦ fderiv ℝ (sphLp m) w) =
        fun w ↦ ((WithLp.linearEquiv 2 ℝ (Fin (m + 1) → ℝ)).symm.toContinuousLinearMap).comp
          ((fderiv ℝ (sphVec m) w.ofLp).comp eLp.toContinuousLinearMap) from
        funext fun w ↦ fderiv_sphLp_eq m w]
    have h1 : Continuous fun w : Euc m ↦
        (fderiv ℝ (sphVec m) w.ofLp).comp eLp.toContinuousLinearMap :=
      (ContinuousLinearMap.compL ℝ (Euc m) (Fin m → ℝ)
        (Fin (m + 1) → ℝ)).isBoundedBilinearMap.continuous.comp
        ((((contDiff_sphVec m).continuous_fderiv one_ne_zero).comp
          (PiLp.continuous_ofLp 2 _)).prodMk continuous_const)
    exact ((ContinuousLinearMap.compL ℝ (Euc m) (Fin (m + 1) → ℝ)
      (Euc (m + 1))).isBoundedBilinearMap.continuous.comp (continuous_const.prodMk h1))
  obtain ⟨C, hC⟩ := (hLp.isCompact_preimage.mpr
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)).exists_bound_of_continuousOn hfd_cont.continuousOn
  have hconv_B : Convex ℝ Bbox := fun _ hx _ hy _ _ ha hb hab j _ ↦
    convex_Icc (0 : ℝ) (2 * Real.pi) (hx j trivial) (hy j trivial) ha hb hab
  have hlip : LipschitzOnWith ⟨max C 0, le_max_right C 0⟩ (sphLp m) Bbox :=
    hconv_B.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun w _ ↦ ((contDiff_sphLp m).differentiable one_ne_zero).differentiableAt)
      (fun w hw ↦ (hC w hw).trans (le_max_left C 0))
  have hcl_meas : MeasurableSet (sphereAngleClosedBox m) := by
    have heq : sphereAngleClosedBox m = (Set.pi Set.univ fun j : Fin m ↦
        if j.1 + 1 < m then Set.Icc (0 : ℝ) Real.pi else Set.Ico (0 : ℝ) (2 * Real.pi)) := by
      ext φ; simp only [mem_sphereAngleClosedBox_iff, mem_pi, mem_univ, forall_true_left]
      refine forall_congr' fun _ ↦ ?_; split_ifs <;> rfl
    rw [heq]; exact MeasurableSet.univ_pi fun _ ↦ by
      split_ifs <;> [exact measurableSet_Icc; exact measurableSet_Ico]
  have hdiff_meas : MeasurableSet (sphereAngleClosedBox m \ openSphereAngleBox m) :=
    hcl_meas.diff (isOpen_openSphereAngleBox m).measurableSet
  have hvp : MeasurePreserving (WithLp.ofLp : Euc m → Fin m → ℝ) volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin m)
  have hmiss_null : μHE[m] (Sph (m + 1) \
      sphLp m '' (WithLp.ofLp ⁻¹' openSphereAngleBox m)) = 0 := by
    have hbdry : μHE[m] (sphLp m ''
        (WithLp.ofLp ⁻¹' (sphereAngleClosedBox m \ openSphereAngleBox m))) = 0 := by
      have hle := (hlip.mono (s := WithLp.ofLp ⁻¹' (sphereAngleClosedBox m \ openSphereAngleBox m))
        fun w hw j _ ↦ by
          have hj := hw.1 j; split_ifs at hj
          · exact ⟨hj.1, hj.2.trans (by linarith [Real.pi_pos])⟩
          · exact ⟨hj.1, hj.2.le⟩).euclideanHausdorffMeasure_image_le m
      let sDiff : Set (Euc m) := WithLp.ofLp ⁻¹' (sphereAngleClosedBox m \ openSphereAngleBox m)
      have hhaus : μHE[m] sDiff = 0 := by
        have hvol0 : (volume : Measure (Euc m)) sDiff = 0 := by
          dsimp only [sDiff]
          rw [← Measure.map_apply hvp.measurable hdiff_meas, hvp.map_eq]
          exact volume_sphereAngleClosedBox_sdiff_open m
        rwa [← InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := Euc m),
          finrank_euclideanSpace_fin] at hvol0
      rw [hhaus, mul_zero] at hle; exact nonpos_iff_eq_zero.mp hle
    exact measure_mono_null (by
      rintro u ⟨hu_sph, hu_not_op⟩
      obtain ⟨φ, hφ_box, hφ_eq⟩ := exists_sphVec_mem_closedBox hm (sphere_ofLp_norm_sq ⟨u, hu_sph⟩)
      have himg : sphLp m (WithLp.toLp 2 φ) = u := by ext r; exact congrFun hφ_eq r
      exact ⟨WithLp.toLp 2 φ, ⟨hφ_box, fun hw_op ↦ hu_not_op ⟨WithLp.toLp 2 φ, hw_op, himg⟩⟩, himg⟩)
      hbdry
  have hop_img_meas : MeasurableSet (sphLp m '' (WithLp.ofLp ⁻¹' openSphereAngleBox m)) := by
    let subBox : ℕ → Set (Euc m) := fun k ↦
      WithLp.ofLp ⁻¹' Set.pi Set.univ fun j : Fin m ↦
        if j.1 + 1 < m then Set.Icc (1 / ((k : ℝ) + 2)) (Real.pi - 1 / ((k : ℝ) + 2))
        else Set.Icc (1 / ((k : ℝ) + 2)) (2 * Real.pi - 1 / ((k : ℝ) + 2))
    rw [show WithLp.ofLp ⁻¹' openSphereAngleBox m = ⋃ k : ℕ, subBox k by
      ext w; simp only [subBox, mem_preimage, openSphereAngleBox, mem_ofPred_eq, mem_iUnion,
        mem_pi, mem_univ, forall_true_left]
      refine ⟨fun hw ↦ ?_, fun ⟨k, hk⟩ j ↦ ?_⟩
      · have hex : ∀ j : Fin m, ∃ k : ℕ,
            if j.1 + 1 < m then
              w.ofLp j ∈ Set.Icc (1 / ((k : ℝ) + 2)) (Real.pi - 1 / ((k : ℝ) + 2))
            else
              w.ofLp j ∈ Set.Icc (1 / ((k : ℝ) + 2)) (2 * Real.pi - 1 / ((k : ℝ) + 2)) := by
          intro j; have hj := hw j; split_ifs at hj ⊢ <;>
          · obtain ⟨k, hk⟩ := exists_nat_one_div_lt (lt_min hj.1 (sub_pos.mpr hj.2))
            have hk1 : 1 / ((k : ℝ) + 2) ≤ 1 / ((k : ℝ) + 1) :=
              one_div_le_one_div_of_le (by positivity) (by linarith)
            exact ⟨k, by linarith [(lt_min_iff.mp hk).1], by linarith [(lt_min_iff.mp hk).2]⟩
        choose ks hks using hex
        refine ⟨Finset.univ.sup ks, fun j ↦ ?_⟩
        have hkj := hks j
        have hle : (ks j : ℝ) ≤ (Finset.univ.sup ks : ℕ) :=
          Nat.cast_le.mpr (Finset.le_sup (Finset.mem_univ j))
        have hdiv : 1 / (((Finset.univ.sup ks : ℕ) : ℝ) + 2) ≤ 1 / ((ks j : ℝ) + 2) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        split_ifs at hkj ⊢ <;> exact ⟨by linarith [hkj.1], by linarith [hkj.2]⟩
      · have hkj := hk j; have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
        split_ifs at hkj ⊢ <;> exact ⟨by linarith [hkj.1], by linarith [hkj.2]⟩, Set.image_iUnion]
    exact MeasurableSet.iUnion fun k ↦ (IsCompact.image (hLp.isCompact_preimage.mpr
      (isCompact_univ_pi fun _ ↦ by split_ifs <;> exact isCompact_Icc)) hcont_lp).measurableSet
  ext S hS
  let A : Set (Fin m → ℝ) := openSphereAngleBox m ∩ sphUnitVec m ⁻¹' S
  have hA_meas : MeasurableSet A :=
    (isOpen_openSphereAngleBox m).measurableSet.inter (hcont_u.measurable hS)
  let ALp : Set (Euc m) := WithLp.ofLp ⁻¹' A
  have hALp_meas : MeasurableSet ALp := hLp.measurable hA_meas
  have harea := MeasureTheory.lintegral_normDet_fderiv_eq_euclideanHausdorffMeasure_image hALp_meas
    (fun w _ ↦ ((contDiff_sphLp m).differentiable one_ne_zero).differentiableAt)
    (fun w hw ↦ by
      change Function.Injective (fderiv ℝ (sphLp m) w).toLinearMap
      rw [← LinearMap.ker_eq_bot, ← not_ne_iff,
        ← LinearMap.normDet_eq_zero_iff_ker_ne_bot, normDet_fderiv_sphLp, sphJacobian_def]
      refine Finset.prod_ne_zero_iff.mpr fun k _ ↦ pow_ne_zero _ (abs_ne_zero.mpr ?_)
      have hk := Finset.mem_range.mp k.2; have hk_box := hw.1 ⟨k.1, by omega⟩
      have hlt : k.1 + 1 < m := by omega
      simp only [hlt, ↓reduceIte] at hk_box
      exact (Real.sin_pos_of_pos_of_lt_pi hk_box.1 hk_box.2).ne')
    (fun w₁ hw₁ w₂ hw₂ heq ↦ by
      have hphi := injOn_sphVec_openSphereAngleBox m hm hw₁.1 hw₂.1
        (by ext r; exact congrArg (fun x : Euc (m + 1) ↦ x.ofLp r) heq)
      ext j; exact congrFun hphi j)
  rw [finrank_euclideanSpace_fin] at harea
  have himg_eq : sphLp m '' ALp =
      (Subtype.val '' S) ∩ (sphLp m '' (WithLp.ofLp ⁻¹' openSphereAngleBox m)) := by
    ext x; simp only [ALp, A, mem_image, mem_preimage, mem_inter_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨w, ⟨hw_op, hw_S⟩, rfl⟩
      exact ⟨⟨sphUnitVec m w.ofLp, hw_S, rfl⟩, ⟨w, hw_op, rfl⟩⟩
    · rintro ⟨⟨u, hu_S, rfl⟩, ⟨w, hw_op, hwu⟩⟩
      exact ⟨w, ⟨hw_op, (Subtype.ext hwu : sphUnitVec m w.ofLp = u) ▸ hu_S⟩, hwu⟩
  have hjac_eq :
      (∫⁻ w : Euc m in ALp, ENNReal.ofReal (sphJacobian m w.ofLp)) =
        ∫⁻ w : Euc m in ALp, ENNReal.ofReal (fderiv ℝ (sphLp m) w).normDet :=
    setLIntegral_congr_fun hALp_meas fun w _ ↦ by rw [normDet_fderiv_sphLp m w]
  rw [Measure.map_apply hcont_u.measurable hS, withDensity_apply _ (hcont_u.measurable hS),
    Measure.restrict_restrict (hcont_u.measurable hS), Set.inter_comm (sphUnitVec m ⁻¹' S),
    TauCeti.toSphere_volume_eq_comap_euclideanHausdorffMeasure,
    (MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet).comap_apply,
    finrank_euclideanSpace_fin, Nat.add_sub_cancel, ← hvp.map_eq,
    MeasureTheory.setLIntegral_map (s := A) hA_meas
      (Measurable.ennreal_ofReal (continuous_sphJacobian m).measurable)
      (PiLp.continuous_ofLp 2 _).measurable,
    hjac_eq, harea, himg_eq]
  have hsdiff_null :
      μHE[m] (Subtype.val '' S \ sphLp m '' (WithLp.ofLp ⁻¹' openSphereAngleBox m)) = 0 :=
    measure_mono_null (fun x hx ↦ by
      rcases hx with ⟨⟨u, _, rfl⟩, hnot⟩; exact ⟨u.2, hnot⟩) hmiss_null
  rw [← MeasureTheory.measure_inter_add_sdiff (Subtype.val '' S) hop_img_meas,
    hsdiff_null, add_zero]

end Papers.arxiv_2410_13558
