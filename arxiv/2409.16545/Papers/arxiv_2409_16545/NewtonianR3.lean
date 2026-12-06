module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toshiaki Fujiwara, Ernesto Pérez-Chavela,
   Shuqiang Zhu, "Equivalence of Rigid Motions and Relative Equilibria in the N-Body Problem on
   the Two-Sphere", arXiv:2409.16545v2, https://arxiv.org/abs/2409.16545. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_16545.EuclideanRigidity

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# Newtonian $N$-Body Problem in $\mathbb{R}^3$: Potential, Rigid-Motion Equivalence, and Witnesses

Specialization of `Papers.arxiv_2409_16545.EuclideanRigidity` to the Newtonian $N$-body potential
$U(Q) = \sum_{i \ne j} \frac{m_i m_j}{|Q_i - Q_j|}$ on the collision-free domain
`newtonianR3Domain ι` (Section 7, line 1029 of
`20250309Rigid-motion-revisionEPCTF.tex`):

1. **Collision-free domain and Newtonian potential**: `newtonianR3Domain`, openness,
   translation invariance, orthogonal equivariance, `newtonianR3Potential`, $\mathrm{SE}(3)$
   invariance (`isSE3InvariantOn_newtonianR3Potential`), Fréchet differentiability on
   `newtonianR3Domain ι`, and explicit partial gradient `partialGrad_newtonianR3Potential`.
2. **Newtonian rigid-motion equivalence (Theorem 2)**:
   `isRigidMotion_iff_isRelativeEquilibrium_newtonianR3` and the unconstrained-barycenter
   Galilean form `exists_galilean_relativeEquilibrium_newtonianR3`.
3. **Witnesses**: active rotating two-body circular Newtonian orbit
   (`exists_rotating_newtonianR3_equivalence_witness`), Galilean-drifted mutual-distance witness
   (`exists_drifted_newtonianR3_distanceRigidMotion_not_relativeEquilibrium`), stationary
   separated non-solution witness (`not_isEuclideanNBodySolution_stationary_newtonianR3`),
   collision-free radial-shear negative witness (`not_isRelativeEquilibrium_newtonianR3_radial`),
   and non-$\mathrm{SE}(3)$-invariance witness (`not_isSE3InvariantOn_coord`).

## Main declarations

- `newtonianR3Domain`, `newtonianR3Domain_def`, `mem_newtonianR3Domain_iff`,
  `isOpen_newtonianR3Domain`, `isTranslationInvariantDomain_newtonianR3Domain`,
  `newtonianR3Domain_comp_orthogonal` (in `Papers.arxiv_2409_16545`).
- `newtonianR3Potential`, `newtonianR3Potential_def`, `newtonianR3Potential_apply`,
  `isSE3InvariantOn_newtonianR3Potential`, `hasFDerivAt_newtonianR3Potential`,
  `differentiableAt_newtonianR3Potential`, `partialGrad_newtonianR3Potential`.
- `isRigidMotion_iff_isRelativeEquilibrium_newtonianR3`,
  `exists_galilean_relativeEquilibrium_newtonianR3`.
- `exists_rotating_newtonianR3_equivalence_witness`,
  `exists_drifted_newtonianR3_distanceRigidMotion_not_relativeEquilibrium`,
  `not_isEuclideanNBodySolution_stationary_newtonianR3`,
  `not_isRelativeEquilibrium_newtonianR3_radial`, `not_isSE3InvariantOn_coord`.

## Source correspondence

From `20250309Rigid-motion-revisionEPCTF.tex` (Section 7):
- Line 1029 ("When $U = \sum_{i \ne j} \frac{m_i m_j}{|q_i - q_j|}$, it corresponds to the Newtonian
  $N$-body problem"): `newtonianR3Domain`, `newtonianR3Potential`,
  `isSE3InvariantOn_newtonianR3Potential`, `differentiableAt_newtonianR3Potential`,
  `partialGrad_newtonianR3Potential`.
- Theorem 2 specialized to Newtonian gravity:
  `isRigidMotion_iff_isRelativeEquilibrium_newtonianR3`,
  `exists_galilean_relativeEquilibrium_newtonianR3`.

## Formalization notes

- See `EuclideanRigidity.lean` and `README.md` (`## Formalization Notes`)
  for the clarification between Gram `IsRigidMotion` and mutual-distance `IsDistanceRigidMotion`
  under Galilean drift, explicitly witnessed here by
  `exists_drifted_newtonianR3_distanceRigidMotion_not_relativeEquilibrium`.
-/

public section

namespace Papers.arxiv_2409_16545

open Dynamics Matrix
open scoped Matrix

/-! ### 1. Collision-free domain and Newtonian potential in $\mathbb{R}^3$ -/

section NewtonianPotentialR3

/-- Collision-free configuration domain $\{Q \mid \forall i \ne j,\, Q_i \ne Q_j\}$ for the
Newtonian $N$-body problem in $\mathbb{R}^3$. -/
@[nolint defsWithUnderscore]
def newtonianR3Domain (ι : Type*) : Set (ι → Fin 3 → ℝ) :=
  {Q | ∀ i j : ι, i ≠ j → Q i ≠ Q j}

/-- Definitional expansion of `newtonianR3Domain`. -/
theorem newtonianR3Domain_def (ι : Type*) :
    newtonianR3Domain ι = {Q | ∀ i j : ι, i ≠ j → Q i ≠ Q j} := by rfl

/-- Membership characterization for `newtonianR3Domain`. -/
@[simp, grind =]
theorem mem_newtonianR3Domain_iff {ι : Type*} {Q : ι → Fin 3 → ℝ} :
    Q ∈ newtonianR3Domain ι ↔ ∀ i j : ι, i ≠ j → Q i ≠ Q j := Iff.rfl

/-- For finite particle index `ι`, `newtonianR3Domain ι` is open. -/
theorem isOpen_newtonianR3Domain (ι : Type*) [Finite ι] :
    IsOpen (newtonianR3Domain ι) := by
  have heq : newtonianR3Domain ι =
      ⋂ p : {p : ι × ι // p.1 ≠ p.2}, {Q : ι → Fin 3 → ℝ | Q p.1.1 ≠ Q p.1.2} := by
    ext Q; simp
  rw [heq]
  exact isOpen_iInter_of_finite fun p ↦
    isOpen_ne_fun (continuous_apply p.1.1) (continuous_apply p.1.2)

/-- `newtonianR3Domain ι` is translation-invariant. -/
theorem isTranslationInvariantDomain_newtonianR3Domain (ι : Type*) :
    IsTranslationInvariantDomain (newtonianR3Domain ι) :=
  isTranslationInvariantDomain_iff.mpr fun _ _ hQ i j hij h ↦
    hQ i j hij (add_right_cancel h)

/-- Orthogonal transformations preserve `newtonianR3Domain`. -/
theorem newtonianR3Domain_comp_orthogonal {ι : Type*}
    {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (Q : ι → Fin 3 → ℝ) :
    (fun i ↦ R *ᵥ Q i) ∈ newtonianR3Domain ι ↔ Q ∈ newtonianR3Domain ι := by
  have hRtR : Rᵀ * R = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hR
  simp only [mem_newtonianR3Domain_iff]
  refine forall₃_congr fun i j _ ↦ ⟨fun hneq h ↦ hneq (by rw [h]), fun hneq h ↦ hneq ?_⟩
  have hmul := congrArg (fun v ↦ Rᵀ *ᵥ v) h
  rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hRtR, Matrix.one_mulVec,
    Matrix.one_mulVec] at hmul

/-- Newtonian $N$-body potential on $\mathbb{R}^3$:
$U(Q) = \sum_{i \ne j} \frac{m_i m_j}{|Q_i - Q_j|}$. -/
@[nolint defsWithUnderscore]
noncomputable def newtonianR3Potential {ι : Type*} [Fintype ι] (m : ι → ℝ)
    (Q : ι → Fin 3 → ℝ) : ℝ :=
  by
    classical
    exact ∑ i : ι, ∑ j ∈ Finset.univ.erase i,
      (m i * m j) / Real.sqrt ((Q i - Q j) ⬝ᵥ (Q i - Q j))

/-- Definitional expansion of `newtonianR3Potential`. -/
theorem newtonianR3Potential_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℝ) (Q : ι → Fin 3 → ℝ) :
    newtonianR3Potential m Q =
      ∑ i : ι, ∑ j ∈ Finset.univ.erase i,
        (m i * m j) / Real.sqrt ((Q i - Q j) ⬝ᵥ (Q i - Q j)) := by
  classical
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j; simp

/-- Evaluation of `newtonianR3Potential`. -/
@[simp, grind =]
theorem newtonianR3Potential_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℝ) (Q : ι → Fin 3 → ℝ) :
    newtonianR3Potential m Q =
      ∑ i : ι, ∑ j ∈ Finset.univ.erase i,
        (m i * m j) / Real.sqrt ((Q i - Q j) ⬝ᵥ (Q i - Q j)) :=
  newtonianR3Potential_def m Q

/-- `newtonianR3Potential` is $\mathrm{SE}(3)$-invariant on `newtonianR3Domain ι`. -/
theorem isSE3InvariantOn_newtonianR3Potential {ι : Type*} [Fintype ι] (m : ι → ℝ) :
    IsSE3InvariantOn (newtonianR3Domain ι) (newtonianR3Potential m) := by
  classical
  rw [isSE3InvariantOn_iff]
  intro R hR u Q _ _
  have hRtR : Rᵀ * R = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hR.1
  simp only [newtonianR3Potential_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hdiff : (R *ᵥ Q i + u) - (R *ᵥ Q j + u) = R *ᵥ (Q i - Q j) := by
    rw [add_sub_add_right_eq_sub, Matrix.mulVec_sub]
  have hdot : ((R *ᵥ Q i + u) - (R *ᵥ Q j + u)) ⬝ᵥ ((R *ᵥ Q i + u) - (R *ᵥ Q j + u)) =
      (Q i - Q j) ⬝ᵥ (Q i - Q j) := by
    rw [hdiff, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hRtR,
      Matrix.one_mulVec]
  rw [hdot]

/-- Exact Fréchet derivative of `newtonianR3Potential` on `newtonianR3Domain ι`. -/
theorem hasFDerivAt_newtonianR3Potential {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℝ) {Q : ι → Fin 3 → ℝ} (hQ : Q ∈ newtonianR3Domain ι) :
    HasFDerivAt (newtonianR3Potential m)
      (∑ i : ι, ∑ j ∈ Finset.univ.erase i,
        (-(m i * m j / Real.sqrt ((Q i - Q j) ⬝ᵥ (Q i - Q j)) ^ 3)) •
          ∑ a : Fin 3, (Q i a - Q j a) •
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) a).comp
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ Fin 3 → ℝ) i -
               ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ Fin 3 → ℝ) j))) Q := by
  classical
  let proj : ι → Fin 3 → (ι → Fin 3 → ℝ) →L[ℝ] ℝ := fun k a ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) a).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ Fin 3 → ℝ) k)
  have hsum_eq : newtonianR3Potential m = fun X : ι → Fin 3 → ℝ ↦
      ∑ i : ι, ∑ j ∈ Finset.univ.erase i,
        (m i * m j) * (Real.sqrt ((X i - X j) ⬝ᵥ (X i - X j)))⁻¹ :=
    funext fun X ↦ by simp only [newtonianR3Potential_apply, div_eq_mul_inv]
  rw [hsum_eq]
  refine HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j hj ↦ ?_
  have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
  have hdot_pos : 0 < (Q i - Q j) ⬝ᵥ (Q i - Q j) :=
    (Matrix.dotProduct_self_nonneg _).lt_of_ne'
      (mt dotProduct_self_eq_zero.mp (sub_ne_zero.mpr (mem_newtonianR3Domain_iff.mp hQ i j hij)))
  have hsqrt_pos : 0 < Real.sqrt ((Q i - Q j) ⬝ᵥ (Q i - Q j)) := Real.sqrt_pos.mpr hdot_pos
  let L : (ι → Fin 3 → ℝ) →L[ℝ] ℝ := ∑ a : Fin 3, (Q i a - Q j a) • (proj i a - proj j a)
  have hdot_fd : HasFDerivAt (fun X : ι → Fin 3 → ℝ ↦ (X i - X j) ⬝ᵥ (X i - X j))
      ((2 : ℝ) • L) Q := by
    have hcoord : ∀ a : Fin 3, HasFDerivAt (fun X : ι → Fin 3 → ℝ ↦ (X i a - X j a) ^ 2)
        ((2 * (Q i a - Q j a)) • (proj i a - proj j a)) Q := fun a ↦ by
      have hsub_fd : HasFDerivAt (fun X : ι → Fin 3 → ℝ ↦ X i a - X j a)
          (proj i a - proj j a) Q := (proj i a - proj j a).hasFDerivAt
      exact ((hsub_fd.fun_mul hsub_fd).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun X ↦ sq (X i a - X j a))).congr_fderiv
        (by ext H; simp only [add_apply, smul_apply, smul_eq_mul, sub_apply]; ring)
    have hsum_fd := HasFDerivAt.fun_sum (u := Finset.univ) fun a _ ↦ hcoord a
    refine (hsum_fd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun X ↦ ?_)).congr_fderiv ?_
    · simp only [dotProduct, Pi.sub_apply, sq]
    · ext H
      simp only [L, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  have hsqrt_fd : HasFDerivAt
      (fun X : ι → Fin 3 → ℝ ↦ Real.sqrt ((X i - X j) ⬝ᵥ (X i - X j)))
      ((Real.sqrt ((Q i - Q j) ⬝ᵥ (Q i - Q j)))⁻¹ • L) Q :=
    ((Real.hasDerivAt_sqrt hdot_pos.ne').comp_hasFDerivAt Q hdot_fd).congr_fderiv (by
      ext H
      simp only [smul_apply, smul_eq_mul]
      field_simp [hsqrt_pos.ne'])
  have hinv_fd : HasFDerivAt
      (fun X : ι → Fin 3 → ℝ ↦ (Real.sqrt ((X i - X j) ⬝ᵥ (X i - X j)))⁻¹)
      ((-(Real.sqrt ((Q i - Q j) ⬝ᵥ (Q i - Q j)) ^ 3)⁻¹) • L) Q :=
    ((hasDerivAt_inv hsqrt_pos.ne').comp_hasFDerivAt Q hsqrt_fd).congr_fderiv (by
      ext H
      simp only [smul_apply, smul_eq_mul]
      field_simp [hsqrt_pos.ne'])
  refine (hinv_fd.const_mul (m i * m j)).congr_fderiv ?_
  ext H
  simp only [L, proj, smul_apply, sum_apply, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.mul_sum, Pi.sub_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hne : Real.sqrt ((Q i - Q j) ⬝ᵥ (Q i - Q j)) ≠ 0 := hsqrt_pos.ne'
  field_simp [hne]

/-- `newtonianR3Potential` is differentiable on `newtonianR3Domain ι`. -/
theorem differentiableAt_newtonianR3Potential {ι : Type*} [Fintype ι] (m : ι → ℝ)
    {Q : ι → Fin 3 → ℝ} (hQ : Q ∈ newtonianR3Domain ι) :
    DifferentiableAt ℝ (newtonianR3Potential m) Q := by
  classical
  exact (hasFDerivAt_newtonianR3Potential m hQ).differentiableAt

/-- Explicit partial gradient of `newtonianR3Potential` on `newtonianR3Domain ι`:
$\frac{\partial U}{\partial Q_k}(Q) = 2 \sum_{j \ne k} \frac{m_k m_j}{|Q_k - Q_j|^3}(Q_j - Q_k)$. -/
theorem partialGrad_newtonianR3Potential {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℝ) {Q : ι → Fin 3 → ℝ} (hQ : Q ∈ newtonianR3Domain ι) (k : ι) :
    partialGrad (newtonianR3Potential m) Q k =
      (2 : ℝ) • ∑ j ∈ Finset.univ.erase k,
        (m k * m j / Real.sqrt ((Q k - Q j) ⬝ᵥ (Q k - Q j)) ^ 3) • (Q j - Q k) := by
  ext a
  rw [partialGrad_apply, (hasFDerivAt_newtonianR3Potential m hQ).fderiv]
  simp only [sum_apply, smul_apply, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply]
  let w : ι → ι → ℝ := fun i j ↦
    m i * m j / Real.sqrt ((Q i - Q j) ⬝ᵥ (Q i - Q j)) ^ 3 * (Q i a - Q j a)
  have hterm : ∀ i j : ι,
      -(m i * m j / Real.sqrt ((Q i - Q j) ⬝ᵥ (Q i - Q j)) ^ 3) *
          (∑ b : Fin 3, (Q i b - Q j b) *
            ((Pi.single k (Pi.single a (1 : ℝ)) : ι → Fin 3 → ℝ) i b -
              (Pi.single k (Pi.single a (1 : ℝ)) : ι → Fin 3 → ℝ) j b)) =
        -(if i = k then w i j else 0) + (if j = k then w i j else 0) := fun i j ↦ by
    have hsum_b : (∑ b : Fin 3, (Q i b - Q j b) *
        ((Pi.single k (Pi.single a (1 : ℝ)) : ι → Fin 3 → ℝ) i b -
          (Pi.single k (Pi.single a (1 : ℝ)) : ι → Fin 3 → ℝ) j b)) =
        (Q i a - Q j a) * ((if i = k then (1 : ℝ) else 0) - if j = k then 1 else 0) := by
      rw [Finset.sum_eq_single a]
      · simp [Pi.single_apply, ite_apply]
      · intro b _ hba
        simp only [Pi.single_apply]
        by_cases hik : i = k <;> by_cases hjk : j = k <;> simp [hik, hjk, hba]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    rw [hsum_b]
    simp only [w]
    by_cases hik : i = k <;> by_cases hjk : j = k <;> simp [hik, hjk]; ring
  have hsum_eq : (∑ i : ι, ∑ j ∈ Finset.univ.erase i,
      -(m i * m j / Real.sqrt ((Q i - Q j) ⬝ᵥ (Q i - Q j)) ^ 3) *
          (∑ b : Fin 3, (Q i b - Q j b) *
            ((Pi.single k (Pi.single a (1 : ℝ)) : ι → Fin 3 → ℝ) i b -
              (Pi.single k (Pi.single a (1 : ℝ)) : ι → Fin 3 → ℝ) j b))) =
      ∑ i : ι, ∑ j ∈ Finset.univ.erase i,
        (-(if i = k then w i j else 0) + if j = k then w i j else 0) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hterm i j
  rw [hsum_eq]
  have hw_skew : ∀ i j : ι, w j i = -w i j := fun i j ↦ by
    simp only [w]
    have hdot : (Q j - Q i) ⬝ᵥ (Q j - Q i) = (Q i - Q j) ⬝ᵥ (Q i - Q j) := by
      rw [← neg_sub (Q i) (Q j), neg_dotProduct, dotProduct_neg, neg_neg]
    rw [hdot, mul_comm (m j) (m i)]
    ring
  have h1 : (∑ i : ι, ∑ j ∈ Finset.univ.erase i, -(if i = k then w i j else 0)) =
      ∑ j ∈ Finset.univ.erase k, (-w k j) := by
    rw [Finset.sum_eq_single k]
    · simp [Finset.sum_neg_distrib]
    · intro i _ hik; simp [hik]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have h2 : (∑ i : ι, ∑ j ∈ Finset.univ.erase i, if j = k then w i j else 0) =
      ∑ i ∈ Finset.univ.erase k, w i k := by
    have hfilt : ∀ i : ι, (∑ j ∈ Finset.univ.erase i, if j = k then w i j else 0) =
        if i = k then 0 else w i k := fun i ↦ by
      by_cases hik : i = k
      · subst hik
        simp only [↓reduceIte]
        exact Finset.sum_eq_zero fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
      · rw [Finset.sum_eq_single k]
        · simp [hik]
        · intro j _ hjk; simp [hjk]
        · intro hk; exact absurd (Finset.mem_erase.mpr ⟨Ne.symm hik, Finset.mem_univ k⟩) hk
    simp only [hfilt]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    simp only [↓reduceIte, zero_add]
    exact Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_erase.mp hi).1]
  have hsplit : (∑ i : ι, ∑ j ∈ Finset.univ.erase i,
      (-(if i = k then w i j else 0) + if j = k then w i j else 0)) =
      (∑ i : ι, ∑ j ∈ Finset.univ.erase i, -(if i = k then w i j else 0)) +
        ∑ i : ι, ∑ j ∈ Finset.univ.erase i, (if j = k then w i j else 0) :=
    (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_add_distrib).trans Finset.sum_add_distrib
  rw [hsplit, h1, h2]
  have heq_neg : (∑ i ∈ Finset.univ.erase k, w i k) = ∑ j ∈ Finset.univ.erase k, (-w k j) :=
    Finset.sum_congr rfl fun j _ ↦ hw_skew k j
  rw [heq_neg, ← two_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [w]
  ring

end NewtonianPotentialR3

/-! ### 2. Newtonian rigid-motion equivalence (Theorem 2) and witnesses -/

section NewtonianTheoremAndWitnesses

/-- Specialization to the Newtonian $N$-body problem in $\mathbb{R}^3$ (`newtonianR3Domain`,
`newtonianR3Potential`): `IsRigidMotion q ↔ IsRelativeEquilibrium q`. -/
theorem isRigidMotion_iff_isRelativeEquilibrium_newtonianR3 {ι : Type*} [Fintype ι]
    {m : ι → ℝ} (hm : ∀ i, 0 < m i) {q : ℝ → ι → Fin 3 → ℝ}
    (hq_sol : IsEuclideanNBodySolution m (newtonianR3Domain ι) (newtonianR3Potential m) q) :
    IsRigidMotion q ↔ IsRelativeEquilibrium q :=
  isRigidMotion_iff_isRelativeEquilibrium_of_euclideanNBodySolution hm
    (isOpen_newtonianR3Domain ι)
    (isSE3InvariantOn_newtonianR3Potential m).isSO3InvariantOn hq_sol

/-- General Galilean relative-equilibrium theorem for the Newtonian $N$-body problem in
$\mathbb{R}^3$ (`IsDistanceRigidMotion q`). -/
theorem exists_galilean_relativeEquilibrium_newtonianR3 {ι : Type*} [Fintype ι] [Nonempty ι]
    {m : ι → ℝ} (hm : ∀ i, 0 < m i) {q : ℝ → ι → Fin 3 → ℝ}
    (hq_sol : IsEuclideanNBodySolution m (newtonianR3Domain ι) (newtonianR3Potential m) q)
    (hq_dist : IsDistanceRigidMotion q) :
    ∃ ω : Fin 3 → ℝ,
      let q₀ := centerOfMass m (q 0)
      let v₀ := centerOfMass m (fun i ↦ deriv (fun s ↦ q s i) 0)
      ∀ t i, q t i =
        q₀ + t • v₀ + NormedSpace.exp (t • TauCeti.crossProductMatrix ℝ ω) *ᵥ (q 0 i - q₀) :=
  exists_galilean_relativeEquilibrium_of_euclideanDistanceRigidMotion hm
    (isOpen_newtonianR3Domain ι) (isTranslationInvariantDomain_newtonianR3Domain ι)
    (isSE3InvariantOn_newtonianR3Potential m) hq_sol hq_dist

private noncomputable def newtonianCircularOrbit (t : ℝ) (i : Fin 2) : Fin 3 → ℝ :=
  if i = 0 then ![Real.cos t, Real.sin t, 0] else ![-Real.cos t, -Real.sin t, 0]

private lemma newtonianCircularOrbit_mem (t : ℝ) :
    newtonianCircularOrbit t ∈ newtonianR3Domain (Fin 2) := fun i j hij h ↦ by
  have hne : ![Real.cos t, Real.sin t, (0 : ℝ)] ≠ ![-Real.cos t, -Real.sin t, 0] := fun heq ↦ by
    have h0 := congrFun heq 0
    have h1 := congrFun heq 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have hc : Real.cos t = 0 := by linarith
    have hs : Real.sin t = 0 := by linarith
    have hsc := Real.cos_sq_add_sin_sq t
    rw [hc, hs] at hsc
    norm_num at hsc
  fin_cases i <;> fin_cases j <;> simp only [newtonianCircularOrbit] at h
  · exact hij rfl
  · exact hne h
  · exact hne h.symm
  · exact hij rfl

private lemma newtonianCircularOrbit_hasDerivAt_pos (t : ℝ) (i : Fin 2) :
    HasDerivAt (fun s ↦ newtonianCircularOrbit s i)
      (![0, 0, (1 : ℝ)] ⨯₃ newtonianCircularOrbit t i) t := by
  rw [hasDerivAt_pi]
  intro a
  fin_cases i <;> fin_cases a
  · simpa [newtonianCircularOrbit] using (Real.hasDerivAt_cos t).congr_deriv (by ring)
  · simpa [newtonianCircularOrbit] using (Real.hasDerivAt_sin t).congr_deriv (by ring)
  · simpa [newtonianCircularOrbit] using hasDerivAt_const t (0 : ℝ)
  · simpa [newtonianCircularOrbit] using (Real.hasDerivAt_cos t).fun_neg.congr_deriv (by ring)
  · simpa [newtonianCircularOrbit] using (Real.hasDerivAt_sin t).fun_neg.congr_deriv (by ring)
  · simpa [newtonianCircularOrbit] using hasDerivAt_const t (0 : ℝ)

private lemma newtonianCircularOrbit_isEuclideanNBodySolution :
    IsEuclideanNBodySolution (fun _ : Fin 2 ↦ (2 : ℝ)) (newtonianR3Domain (Fin 2))
      (newtonianR3Potential (fun _ : Fin 2 ↦ (2 : ℝ))) newtonianCircularOrbit := by
  let m : Fin 2 → ℝ := fun _ ↦ 2
  rw [isEuclideanNBodySolution_iff]
  intro t
  have hmem := newtonianCircularOrbit_mem t
  refine ⟨hmem, differentiableAt_newtonianR3Potential m hmem, fun i ↦ ?_⟩
  have haccel : HasDerivAt (fun s ↦ deriv (fun u ↦ newtonianCircularOrbit u i) s)
      (-newtonianCircularOrbit t i) t := by
    have hvel_fn : (fun s ↦ deriv (fun u ↦ newtonianCircularOrbit u i) s) =
        fun s ↦ ![0, 0, (1 : ℝ)] ⨯₃ newtonianCircularOrbit s i :=
      funext fun s ↦ (newtonianCircularOrbit_hasDerivAt_pos s i).deriv
    rw [hvel_fn]
    have hcr := hasDerivAt_cross (hasDerivAt_const t (![0, 0, (1 : ℝ)] : Fin 3 → ℝ))
      (newtonianCircularOrbit_hasDerivAt_pos t i)
    refine hcr.congr_deriv ?_
    ext a
    fin_cases i <;> fin_cases a <;> simp [newtonianCircularOrbit]
  refine ⟨(newtonianCircularOrbit_hasDerivAt_pos t i).differentiableAt, haccel.differentiableAt, ?_⟩
  rw [haccel.deriv, partialGrad_newtonianR3Potential m hmem i]
  have hdist : ∀ j : Fin 2, j ≠ i →
      Real.sqrt ((newtonianCircularOrbit t i - newtonianCircularOrbit t j) ⬝ᵥ
        (newtonianCircularOrbit t i - newtonianCircularOrbit t j)) = 2 := fun j hji ↦ by
    have hdot4 : (newtonianCircularOrbit t i - newtonianCircularOrbit t j) ⬝ᵥ
        (newtonianCircularOrbit t i - newtonianCircularOrbit t j) = 4 := by
      fin_cases i <;> fin_cases j <;> dsimp <;> try exact absurd rfl hji
      · simp only [newtonianCircularOrbit, ↓reduceIte, one_ne_zero, dotProduct,
          Fin.sum_univ_three, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        linear_combination 4 * Real.cos_sq_add_sin_sq t
      · simp only [newtonianCircularOrbit, ↓reduceIte, one_ne_zero, dotProduct,
          Fin.sum_univ_three, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        linear_combination 4 * Real.cos_sq_add_sin_sq t
    rw [hdot4, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have he0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  have he1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
  by_cases hi0 : i = 0
  · subst hi0
    rw [he0, Finset.sum_singleton, hdist 1 (by decide)]
    ext a; fin_cases a <;> simp [m, newtonianCircularOrbit] <;> ring
  · have hi1 : i = 1 := by omega
    subst hi1
    rw [he1, Finset.sum_singleton, hdist 0 (by decide)]
    ext a; fin_cases a <;> simp [m, newtonianCircularOrbit] <;> ring

/-- Active positive Newtonian witness: the rotating two-body circular orbit in $\mathbb{R}^3$
solves `IsEuclideanNBodySolution` for `newtonianR3Potential` with positive masses `![2, 2]`,
satisfies `IsRigidMotion q ↔ IsRelativeEquilibrium q` via
`isRigidMotion_iff_isRelativeEquilibrium_newtonianR3`, and evolves non-trivially. -/
theorem exists_rotating_newtonianR3_equivalence_witness :
    let m : Fin 2 → ℝ := fun _ ↦ 2
    let q : ℝ → Fin 2 → Fin 3 → ℝ :=
      fun t i ↦ if i = 0 then ![Real.cos t, Real.sin t, 0] else ![-Real.cos t, -Real.sin t, 0]
    (∀ t, q t ∈ newtonianR3Domain (Fin 2)) ∧
      IsEuclideanNBodySolution m (newtonianR3Domain (Fin 2)) (newtonianR3Potential m) q ∧
      (IsRigidMotion q ↔ IsRelativeEquilibrium q) ∧
      IsRigidMotion q ∧
      IsRelativeEquilibrium q ∧
      q (Real.pi / 2) 0 ≠ q 0 0 := by
  intro m q
  have hsol : IsEuclideanNBodySolution m (newtonianR3Domain (Fin 2)) (newtonianR3Potential m) q :=
    newtonianCircularOrbit_isEuclideanNBodySolution
  have hequiv := isRigidMotion_iff_isRelativeEquilibrium_newtonianR3 (m := m) (fun _ ↦ by norm_num)
    hsol
  have hre : IsRelativeEquilibrium q :=
    ⟨![0, 0, 1], fun t i ↦ eq_exp_mulVec_of_hasDerivAt_cross
      (fun s ↦ newtonianCircularOrbit_hasDerivAt_pos s i) t⟩
  have hnonconst : q (Real.pi / 2) 0 ≠ q 0 0 := fun h ↦ by
    have h0 := congrFun h 0
    simp [q] at h0
  exact ⟨newtonianCircularOrbit_mem, hsol, hequiv, hequiv.mpr hre, hre, hnonconst⟩

/-- Active Galilean-drifted Newtonian witness: shifting the circular orbit by `![0, 0, t]` produces
a solution of `IsEuclideanNBodySolution` for `newtonianR3Potential` that satisfies
`IsDistanceRigidMotion` and the Galilean decomposition of
`exists_galilean_relativeEquilibrium_newtonianR3`, yet fails both `IsRigidMotion` and
origin-centered `IsRelativeEquilibrium` (showing why fixing the center of mass and linear momentum
is essential when rigidity is phrased via mutual distances). -/
theorem exists_drifted_newtonianR3_distanceRigidMotion_not_relativeEquilibrium :
    let m : Fin 2 → ℝ := fun _ ↦ 2
    let q : ℝ → Fin 2 → Fin 3 → ℝ := fun t i ↦
      (if i = 0 then ![Real.cos t, Real.sin t, 0] else ![-Real.cos t, -Real.sin t, 0]) +
        ![0, 0, t]
    IsEuclideanNBodySolution m (newtonianR3Domain (Fin 2)) (newtonianR3Potential m) q ∧
      IsDistanceRigidMotion q ∧
      (∃ ω : Fin 3 → ℝ,
        let q₀ := centerOfMass m (q 0)
        let v₀ := centerOfMass m (fun i ↦ deriv (fun s ↦ q s i) 0)
        ∀ t i, q t i = q₀ + t • v₀ +
          NormedSpace.exp (t • TauCeti.crossProductMatrix ℝ ω) *ᵥ (q 0 i - q₀)) ∧
      ¬ IsRigidMotion q ∧
      ¬ IsRelativeEquilibrium q := by
  intro m q
  have hq_eq : q = fun t i ↦ newtonianCircularOrbit t i + ![0, 0, t] := rfl
  have hD := isOpen_newtonianR3Domain (Fin 2)
  have hDt := isTranslationInvariantDomain_newtonianR3Domain (Fin 2)
  have htr := (isSE3InvariantOn_newtonianR3Potential m).isTranslationInvariantOn
  have hmem : ∀ t, q t ∈ newtonianR3Domain (Fin 2) := fun t ↦ by
    simpa only [hq_eq] using isTranslationInvariantDomain_iff.mp hDt
      ![0, 0, t] (newtonianCircularOrbit t) (newtonianCircularOrbit_mem t)
  have hpos_d : ∀ t i, HasDerivAt (fun s ↦ q s i)
      (deriv (fun u ↦ newtonianCircularOrbit u i) t + ![0, 0, 1]) t := fun t i ↦ by
    have hdrift : HasDerivAt (fun s : ℝ ↦ (![0, 0, s] : Fin 3 → ℝ)) ![0, 0, 1] t := by
      rw [hasDerivAt_pi]; intro a; fin_cases a
      · simpa using hasDerivAt_const t (0 : ℝ)
      · simpa using hasDerivAt_const t (0 : ℝ)
      · simpa using hasDerivAt_id' t
    exact (newtonianCircularOrbit_isEuclideanNBodySolution.hasDerivAt_pos t i).fun_add hdrift
  have hvel_fn : ∀ i, (fun s ↦ deriv (fun u ↦ q u i) s) =
      fun s ↦ deriv (fun u ↦ newtonianCircularOrbit u i) s + ![0, 0, 1] :=
    fun i ↦ funext fun s ↦ (hpos_d s i).deriv
  have hvel_d : ∀ t i, HasDerivAt (fun s ↦ deriv (fun u ↦ q u i) s)
      (deriv (fun s ↦ deriv (fun u ↦ newtonianCircularOrbit u i) s) t) t := fun t i ↦ by
    rw [hvel_fn i]
    simpa only [add_zero] using
      (newtonianCircularOrbit_isEuclideanNBodySolution.hasDerivAt_vel t i).fun_add
        (hasDerivAt_const t (![0, 0, 1] : Fin 3 → ℝ))
  have hsol :
      IsEuclideanNBodySolution m (newtonianR3Domain (Fin 2)) (newtonianR3Potential m) q := by
    rw [isEuclideanNBodySolution_iff]
    intro t
    have hU : DifferentiableAt ℝ (newtonianR3Potential m) (q t) :=
      differentiableAt_newtonianR3Potential m (hmem t)
    refine ⟨hmem t, hU, fun i ↦
      ⟨(hpos_d t i).differentiableAt, (hvel_d t i).differentiableAt, ?_⟩⟩
    rw [(hvel_d t i).deriv,
      newtonianCircularOrbit_isEuclideanNBodySolution.mul_smul_accel_eq t i]
    have hp := partialGrad_comp_add hD htr ![0, 0, t] (newtonianCircularOrbit_mem t) (hmem t) hU i
    simpa only [hq_eq] using hp.symm
  have hre0 : IsRigidMotion newtonianCircularOrbit :=
    (isRigidMotion_iff_isRelativeEquilibrium_newtonianR3 (fun _ ↦ by norm_num)
      newtonianCircularOrbit_isEuclideanNBodySolution).mpr
      ⟨![0, 0, 1], fun t i ↦ eq_exp_mulVec_of_hasDerivAt_cross
        (fun s ↦ newtonianCircularOrbit_hasDerivAt_pos s i) t⟩
  have hdist : IsDistanceRigidMotion q :=
    isDistanceRigidMotion_add_const (fun t ↦ ![0, 0, t])
      (IsRigidMotion.isDistanceRigidMotion hre0)
  have hnrig : ¬ IsRigidMotion q := fun h ↦ by
    have h0 := isRigidMotion_iff.mp h 1 0 0 0
    simp [q, dotProduct, Fin.sum_univ_three, ← sq] at h0
  exact ⟨hsol, hdist, exists_galilean_relativeEquilibrium_newtonianR3 (fun _ ↦ by norm_num) hsol
    hdist, hnrig, fun hre ↦ hnrig (isRigidMotion_of_isRelativeEquilibrium hre)⟩

/-- Negative witness: stationary separated unit-mass particles in $\mathbb{R}^3$ lie in
`newtonianR3Domain (Fin 2)` and form a relative equilibrium (`IsRelativeEquilibrium q`), yet
fail `IsEuclideanNBodySolution` because Newtonian attraction is nonzero. -/
theorem not_isEuclideanNBodySolution_stationary_newtonianR3 :
    let m : Fin 2 → ℝ := fun _ ↦ 1
    let q : ℝ → Fin 2 → Fin 3 → ℝ :=
      fun _ i ↦ if i = 0 then ![1, 0, 0] else ![-1, 0, 0]
    (∀ t, q t ∈ newtonianR3Domain (Fin 2)) ∧
      IsRigidMotion q ∧
      IsRelativeEquilibrium q ∧
      ¬ IsEuclideanNBodySolution m (newtonianR3Domain (Fin 2)) (newtonianR3Potential m) q := by
  intro m q
  have hmem : ∀ t, q t ∈ newtonianR3Domain (Fin 2) := fun t i j hij h ↦ by
    fin_cases i <;> fin_cases j <;> simp only [q] at h
    · exact hij rfl
    · have h0 := congrFun h 0; simp at h0; norm_num at h0
    · have h0 := congrFun h 0; simp at h0; norm_num at h0
    · exact hij rfl
  have hre : IsRelativeEquilibrium q := ⟨0, fun t i ↦ by simp [q]⟩
  have hnsol :
      ¬ IsEuclideanNBodySolution m (newtonianR3Domain (Fin 2)) (newtonianR3Potential m) q := by
    intro hsol
    have hacc0 : deriv (fun s ↦ deriv (fun u ↦ q u 0) s) 0 = 0 := by
      have hv : (fun s ↦ deriv (fun u ↦ q u 0) s) = fun _ ↦ (0 : Fin 3 → ℝ) :=
        funext fun s ↦ (hasDerivAt_const s (q 0 0)).deriv
      rw [hv, (hasDerivAt_const (0 : ℝ) (0 : Fin 3 → ℝ)).deriv]
    have heq := hsol.mul_smul_accel_eq 0 0
    rw [hacc0, smul_zero, partialGrad_newtonianR3Potential m (hmem 0) 0] at heq
    have he0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
    have hdist : Real.sqrt ((q 0 0 - q 0 1) ⬝ᵥ (q 0 0 - q 0 1)) = 2 := by
      have hdot4 : (q 0 0 - q 0 1) ⬝ᵥ (q 0 0 - q 0 1) = 4 := by
        simp [q, dotProduct, Fin.sum_univ_three]; norm_num
      rw [hdot4, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [he0, Finset.sum_singleton, hdist] at heq
    have h0 := congrFun heq 0
    simp [m, q] at h0
    norm_num at h0
  exact ⟨hmem, isRigidMotion_of_isRelativeEquilibrium hre, hre, hnsol⟩

/-- Negative non-rigid witness in $\mathbb{R}^3$: a collision-free radial-shear curve fails
`IsDistanceRigidMotion`, `IsRigidMotion`, and `IsRelativeEquilibrium`. -/
theorem not_isRelativeEquilibrium_newtonianR3_radial :
    let q : ℝ → Fin 2 → Fin 3 → ℝ :=
      fun t i ↦ if i = 0 then ![t + 1, 1, 0] else ![-1, 0, 0]
    (∀ t, q t ∈ newtonianR3Domain (Fin 2)) ∧
      ¬ IsDistanceRigidMotion q ∧ ¬ IsRigidMotion q ∧ ¬ IsRelativeEquilibrium q := by
  intro q
  have hmem : ∀ t, q t ∈ newtonianR3Domain (Fin 2) := fun t i j hij h ↦ by
    fin_cases i <;> fin_cases j <;> simp only [q] at h
    · exact hij rfl
    · have h1 := congrFun h 1; simp at h1
    · have h1 := congrFun h 1; simp at h1
    · exact hij rfl
  have hndist : ¬ IsDistanceRigidMotion q := fun h ↦ by
    have h01 := isDistanceRigidMotion_iff.mp h 0 1 0 1
    simp [q, dotProduct, Fin.sum_univ_three] at h01
    norm_num at h01
  have hnrig : ¬ IsRigidMotion q := fun h ↦ hndist (IsRigidMotion.isDistanceRigidMotion h)
  exact ⟨hmem, hndist, hnrig, fun hre ↦ hnrig (isRigidMotion_of_isRelativeEquilibrium hre)⟩

/-- Negative witness: the coordinate projection `Q ↦ Q 0 0` is neither translation-invariant nor
$\mathrm{SE}(3)$-invariant on `newtonianR3Domain (Fin 2)`. -/
theorem not_isSE3InvariantOn_coord :
    ¬ IsTranslationInvariantOn (newtonianR3Domain (Fin 2)) (fun Q : Fin 2 → Fin 3 → ℝ ↦ Q 0 0) ∧
      ¬ IsSE3InvariantOn (newtonianR3Domain (Fin 2)) (fun Q : Fin 2 → Fin 3 → ℝ ↦ Q 0 0) := by
  let Q : Fin 2 → Fin 3 → ℝ := fun i ↦ if i = 0 then ![1, 0, 0] else ![0, 1, 0]
  let u : Fin 3 → ℝ := ![1, 0, 0]
  have hQ : Q ∈ newtonianR3Domain (Fin 2) := fun i j hij h ↦ by
    fin_cases i <;> fin_cases j <;> simp only [Q] at h
    · exact hij rfl
    · have h0 := congrFun h 0; simp at h0
    · have h0 := congrFun h 0; simp at h0
    · exact hij rfl
  have hQu : (fun i ↦ Q i + u) ∈ newtonianR3Domain (Fin 2) :=
    isTranslationInvariantDomain_iff.mp
      (isTranslationInvariantDomain_newtonianR3Domain (Fin 2)) u Q hQ
  have hne : (Q 0 + u) 0 ≠ Q 0 0 := by simp [Q, u]
  have hnt : ¬ IsTranslationInvariantOn (newtonianR3Domain (Fin 2))
      (fun X : Fin 2 → Fin 3 → ℝ ↦ X 0 0) :=
    fun htr ↦ hne (isTranslationInvariantOn_iff.mp htr u Q hQ hQu)
  exact ⟨hnt, fun hse ↦ hnt hse.isTranslationInvariantOn⟩

end NewtonianTheoremAndWitnesses

end Papers.arxiv_2409_16545
