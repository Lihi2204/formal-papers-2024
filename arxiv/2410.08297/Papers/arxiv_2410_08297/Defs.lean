module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Bresch, Dirk A. Lorenz, Felix
   Schneppe, Maximilian Winkler, "Matrix-Free Stochastic Calculation of Operator Norms Without
   Using Adjoints", arXiv:2410.08297 (v3), https://arxiv.org/abs/2410.08297, DOI:
   https://doi.org/10.1137/25m1772277. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Basic.Real.Sign
public import TauCeti.Analysis.InnerProductSpace.CourantFischer
public import TauCeti.Analysis.InnerProductSpace.SingularValues
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

/-!
# Definitions and Spectral Primitives for Adjoint-Free Operator Norm Calculation

This module develops the core operator-theoretic and algorithmic definitions for the formalization
of Jonas Bresch, Dirk A. Lorenz, Felix Schneppe, and Maximilian Winkler, *"Matrix-Free Stochastic
Calculation of Operator Norms Without Using Adjoints"* (`arXiv:2410.08297v3`), under standard
Lean axioms.

## Main Definitions

* `gramOp`: the source Gram operator $A^* A$ of $A : \mathbb{R}^d \to \mathbb{R}^m$.
* `firstSingularValue`, `leadingSingularSpace`, `secondSingularValue`: the top singular value
  $\sigma_1(A) = \|A\|$, the leading right singular subspace $\ker(A^* A - \|A\|^2 I)$, and the
  first strictly subleading singular value $\sigma_2(A)$ accounting for multiplicity.
* `IsRightSingularVector`, `NoHighMultSingularValue`: unit right singular vectors of $A$ and the
  multiplicity condition excluding singular values of geometric multiplicity $d - 1$ or $d$.
* `orthProjCompl`, `orthSearchDir`, `lineSearchObj`, `stepA`, `stepB`, `stepSize`, `stepUpdate`,
  `gaussUpdate`: step primitives of the adjoint-free stochastic subspace ascent method.
* `algV`, `algX`, `algA`, `algB`, `algTau`: stochastic iterate sequences generated from an initial
  random vector $v^0$ and random search samples $y^k$.
* `eigenvectorResidual`, `superlevelSetB`, `orthCapDirs`, `capDirsSphere`: auxiliary residual and
  spherical cap sets used in the almost sure convergence and rate analysis.
-/

public section

namespace Papers.arxiv_2410_08297

open scoped InnerProductSpace Real
open MeasureTheory Module

variable {d m : ℕ}

/-! ### Gram operator and singular spectrum -/

section GramAndSpectrum

variable (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))

/-- The source Gram operator $A^* A$ on $\mathbb{R}^d$ of $A : \mathbb{R}^d \to \mathbb{R}^m$. -/
noncomputable def gramOp : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  A.adjoint.comp A
/-- Unfolds `gramOp` as `A.adjoint.comp A`. -/
theorem gramOp_def : gramOp A = A.adjoint.comp A := by rfl
/-- Evaluates the Gram operator `gramOp A` at `v`. -/
@[simp] theorem gramOp_apply (v : EuclideanSpace ℝ (Fin d)) : gramOp A v = A.adjoint (A v) := by
  rfl

private theorem gramOp_toLinearMap :
    (gramOp A).toLinearMap = LinearMap.adjoint A.toLinearMap ∘ₗ A.toLinearMap := by
  refine LinearMap.ext fun v ↦ ext_inner_right ℝ fun w ↦ ?_
  change ⟪A.adjoint (A v), w⟫_ℝ = ⟪LinearMap.adjoint A.toLinearMap (A v), w⟫_ℝ
  rw [ContinuousLinearMap.adjoint_inner_left, LinearMap.adjoint_inner_left]; rfl

/-- Evaluating `gramOp A` in the left inner-product slot transfers `A` to both arguments. -/
theorem inner_gramOp_left (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪gramOp A u, v⟫_ℝ = ⟪A u, A v⟫_ℝ := by
  rw [gramOp_apply, ContinuousLinearMap.adjoint_inner_left]
/-- Evaluating `gramOp A` in the right inner-product slot transfers `A` to both arguments. -/
theorem inner_gramOp_right (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, gramOp A v⟫_ℝ = ⟪A u, A v⟫_ℝ := by
  rw [gramOp_apply, ContinuousLinearMap.adjoint_inner_right]
/-- The quadratic form of `gramOp A` equals `‖A v‖ ^ 2`. -/
theorem inner_gramOp_self (v : EuclideanSpace ℝ (Fin d)) : ⟪v, gramOp A v⟫_ℝ = ‖A v‖ ^ 2 := by
  rw [inner_gramOp_right, real_inner_self_eq_norm_sq]

/-- The Gram operator `gramOp A` is symmetric as a linear endomorphism. -/
theorem isSymmetric_gramOp : (gramOp A).toLinearMap.IsSymmetric := fun u v ↦ by
  change ⟪gramOp A u, v⟫_ℝ = ⟪u, gramOp A v⟫_ℝ
  rw [inner_gramOp_left, inner_gramOp_right]

/-- The largest singular value $\sigma_1(A)$ of $A$, indexed at $0$. -/
noncomputable def firstSingularValue : ℝ := A.toLinearMap.singularValues 0
/-- Unfolds `firstSingularValue` as the index-`0` singular value of `A.toLinearMap`. -/
theorem firstSingularValue_def : firstSingularValue A = A.toLinearMap.singularValues 0 := by rfl

/-- The largest singular value of $A$ equals its operator norm $\|A\|$. -/
@[simp] theorem firstSingularValue_eq_opNorm : firstSingularValue A = ‖A‖ := by
  rw [firstSingularValue_def]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · obtain rfl : A = 0 := Subsingleton.elim _ _; simp
  · have hpos : 0 < finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
      rw [finrank_euclideanSpace_fin]; exact hd
    refine le_antisymm ?_ (A.opNorm_le_bound (A.toLinearMap.singularValues_nonneg 0) fun x ↦ ?_)
    · let e₀ := A.toLinearMap.rightSingularBasis ⟨0, hpos⟩
      calc A.toLinearMap.singularValues 0 = ‖A e₀‖ :=
            (A.toLinearMap.norm_apply_rightSingularBasis ⟨0, hpos⟩).symm
        _ ≤ ‖A‖ * ‖e₀‖ := A.le_opNorm e₀
        _ = ‖A‖ := by rw [A.toLinearMap.rightSingularBasis.norm_eq_one, mul_one]
    · exact A.toLinearMap.norm_apply_le_singularValues_mul_norm
        (by simp [OrthonormalBasis.mem_spanIndices_iff])

/-- The leading right singular space of $A$, defined as the $\|A\|^2$-eigenspace of $A^* A$. -/
noncomputable def leadingSingularSpace : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
  Module.End.eigenspace (gramOp A).toLinearMap (‖A‖ ^ 2)
/-- Unfolds `leadingSingularSpace` as the `‖A‖ ^ 2`-eigenspace of `gramOp A`. -/
theorem leadingSingularSpace_def :
    leadingSingularSpace A = Module.End.eigenspace (gramOp A).toLinearMap (‖A‖ ^ 2) := by rfl
/-- A vector lies in `leadingSingularSpace A` if and only if $A^* A v = \|A\|^2 v$. -/
@[simp] theorem mem_leadingSingularSpace_iff (v : EuclideanSpace ℝ (Fin d)) :
    v ∈ leadingSingularSpace A ↔ A.adjoint (A v) = (‖A‖ ^ 2) • v := by
  rw [leadingSingularSpace_def, Module.End.mem_eigenspace_iff]; rfl

/-- The distinct second singular value $\sigma_2(A)$ after accounting for the multiplicity of
$\|A\|$. -/
noncomputable def secondSingularValue : ℝ :=
  A.toLinearMap.singularValues (Module.finrank ℝ (leadingSingularSpace A))
/-- Unfolds `secondSingularValue` at index `finrank (leadingSingularSpace A)`. -/
theorem secondSingularValue_def : secondSingularValue A =
    A.toLinearMap.singularValues (Module.finrank ℝ (leadingSingularSpace A)) := by rfl
/-- The second singular value is nonnegative. -/
theorem secondSingularValue_nonneg : 0 ≤ secondSingularValue A :=
  A.toLinearMap.singularValues_nonneg _
/-- The second singular value is bounded above by $\|A\|$. -/
theorem secondSingularValue_le_opNorm : secondSingularValue A ≤ ‖A‖ := by
  rw [← firstSingularValue_eq_opNorm, firstSingularValue_def, secondSingularValue_def]
  exact A.toLinearMap.singularValues_antitone (Nat.zero_le _)

end GramAndSpectrum

/-- In positive source dimension, `leadingSingularSpace A` contains a unit vector. -/
theorem exists_unit_mem_leadingSingularSpace (hd : 1 ≤ d)
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    ∃ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 ∧ v ∈ leadingSingularSpace A := by
  have hpos : 0 < finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    rw [finrank_euclideanSpace_fin]; exact hd
  let v := A.toLinearMap.rightSingularBasis ⟨0, hpos⟩
  refine ⟨v, A.toLinearMap.rightSingularBasis.norm_eq_one ⟨0, hpos⟩, ?_⟩
  rw [mem_leadingSingularSpace_iff]
  have h := A.toLinearMap.adjoint_comp_self_rightSingularBasis ⟨0, hpos⟩
  rw [← gramOp_toLinearMap] at h
  change A.adjoint (A v) = (A.toLinearMap.singularValues 0 ^ 2) • v at h
  rwa [show A.toLinearMap.singularValues 0 = ‖A‖ from firstSingularValue_eq_opNorm A] at h

/-- In positive source dimension, the leading right singular space is nontrivial. -/
theorem leadingSingularSpace_ne_bot (hd : 1 ≤ d)
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    leadingSingularSpace A ≠ ⊥ := by
  obtain ⟨v, hv1, hv⟩ := exists_unit_mem_leadingSingularSpace hd A
  intro hbot; rw [hbot, Submodule.mem_bot] at hv; simp [hv] at hv1

section SpectrumImplicit

variable {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)}

/-- A unit vector achieves $\|A v\| = \|A\|$ if and only if it lies in `leadingSingularSpace A`. -/
theorem norm_apply_eq_opNorm_iff_mem_leadingSingularSpace {v : EuclideanSpace ℝ (Fin d)}
    (hv : ‖v‖ = 1) : ‖A v‖ = ‖A‖ ↔ v ∈ leadingSingularSpace A := by
  rw [mem_leadingSingularSpace_iff]
  constructor
  · intro hnorm
    have hinner : ⟪A.adjoint (A v), v⟫_ℝ = ‖A‖ ^ 2 := by
      rw [ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq, hnorm]
    have hub : ‖A.adjoint (A v)‖ ≤ ‖A‖ ^ 2 := by
      calc ‖A.adjoint (A v)‖ ≤ ‖A.adjoint‖ * ‖A v‖ := A.adjoint.le_opNorm (A v)
        _ = ‖A‖ ^ 2 := by rw [ContinuousLinearMap.adjoint.norm_map A, hnorm, sq]
    have hsq : ‖A.adjoint (A v) - (‖A‖ ^ 2) • v‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq_real, real_inner_smul_right, hinner, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg ‖A‖), hv, mul_one]
      linarith [pow_le_pow_left₀ (norm_nonneg _) hub 2]
    exact sub_eq_zero.mp (norm_eq_zero.mp
      (by nlinarith [norm_nonneg (A.adjoint (A v) - (‖A‖ ^ 2) • v)]))
  · intro heig
    have hinner : ⟪v, A.adjoint (A v)⟫_ℝ = ‖A‖ ^ 2 := by
      rw [heig, real_inner_smul_right, real_inner_self_eq_norm_sq, hv, one_pow, mul_one]
    rw [ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq] at hinner
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hinner

/-- When `leadingSingularSpace A` has dimension `1`, `secondSingularValue A` is the index-`1`
singular value. -/
theorem secondSingularValue_eq_singularValues_one
    (hmult : Module.finrank ℝ (leadingSingularSpace A) = 1) :
    secondSingularValue A = A.toLinearMap.singularValues 1 := by
  rw [secondSingularValue_def, hmult]

private theorem ncard_singularValues_eq_opNorm (hA : 0 < ‖A‖) :
    {i : ℕ | A.toLinearMap.singularValues i = ‖A‖}.ncard =
      Module.finrank ℝ (leadingSingularSpace A) := by
  rw [leadingSingularSpace_def, gramOp_toLinearMap]
  simpa using A.toLinearMap.ncard_ofPred_singularValues_eq hA

private theorem finite_singularValues_eq_opNorm (hA : 0 < ‖A‖) :
    {i : ℕ | A.toLinearMap.singularValues i = ‖A‖}.Finite := by
  refine (Set.finite_Iio d).subset fun i hi ↦ ?_
  simp only [Set.mem_ofPred_eq] at hi; simp only [Set.mem_Iio]
  by_contra hle
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin d)) ≤ i := by
    rw [finrank_euclideanSpace_fin]; omega
  linarith [A.toLinearMap.singularValues_of_finrank_le hfin]

/-- Whenever `leadingSingularSpace A` is proper in positive dimension,
`secondSingularValue A < ‖A‖`. -/
theorem secondSingularValue_lt_opNorm (hd : 1 ≤ d) (hne : leadingSingularSpace A ≠ ⊤) :
    secondSingularValue A < ‖A‖ := by
  have hpos_dim : 0 < finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    rw [finrank_euclideanSpace_fin]; exact hd
  have hA_pos : 0 < ‖A‖ := norm_pos_iff.mpr fun h0 ↦ hne (eq_top_iff.mpr fun v _ ↦ by simp [h0])
  refine lt_of_le_of_ne (secondSingularValue_le_opNorm A) fun heq ↦ ?_
  set r := Module.finrank ℝ (leadingSingularSpace A)
  have hsv0 : A.toLinearMap.singularValues 0 ≤ ‖A‖ := by
    let e₀ := A.toLinearMap.rightSingularBasis ⟨0, hpos_dim⟩
    calc A.toLinearMap.singularValues 0 = ‖A e₀‖ :=
          (A.toLinearMap.norm_apply_rightSingularBasis ⟨0, hpos_dim⟩).symm
      _ ≤ ‖A‖ * ‖e₀‖ := A.le_opNorm e₀
      _ = ‖A‖ := by rw [A.toLinearMap.rightSingularBasis.norm_eq_one, mul_one]
  have hsub : (Finset.range (r + 1) : Set ℕ) ⊆
      {i : ℕ | A.toLinearMap.singularValues i = ‖A‖} := fun i hi ↦ by
    simp only [Finset.coe_range, Set.mem_Iio] at hi
    refine le_antisymm ((A.toLinearMap.singularValues_antitone (Nat.zero_le i)).trans hsv0) ?_
    rw [← heq, secondSingularValue_def]
    exact A.toLinearMap.singularValues_antitone (by omega)
  have hcard := Set.ncard_le_ncard hsub (finite_singularValues_eq_opNorm hA_pos)
  rw [Set.ncard_coe_finset, Finset.card_range, ncard_singularValues_eq_opNorm hA_pos] at hcard
  omega

/-- On `(leadingSingularSpace A)ᗮ`, $A$ is bounded in norm by `secondSingularValue A`. -/
theorem norm_apply_le_secondSingularValue_mul_norm {w : EuclideanSpace ℝ (Fin d)}
    (hw : w ∈ (leadingSingularSpace A)ᗮ) : ‖A w‖ ≤ secondSingularValue A * ‖w‖ := by
  rcases eq_or_ne A 0 with rfl | hA_ne
  · simp only [zero_apply, norm_zero]
    exact mul_nonneg (secondSingularValue_nonneg 0) (norm_nonneg w)
  · have hA_pos : 0 < ‖A‖ := norm_pos_iff.mpr hA_ne
    rw [secondSingularValue_def]
    refine A.toLinearMap.norm_apply_le_singularValues_mul_norm ?_
    rw [OrthonormalBasis.mem_spanIndices_iff]
    intro i hi
    simp only [Set.mem_ofPred_eq, not_le] at hi
    have hisv : A.toLinearMap.singularValues i = ‖A‖ := by
      by_contra hne
      have hsub : {k : ℕ | A.toLinearMap.singularValues k = ‖A‖} ⊆ Finset.range (i : ℕ) :=
        fun k hk ↦ by
          simp only [Set.mem_ofPred_eq] at hk; simp only [Finset.coe_range, Set.mem_Iio]
          by_contra hle
          have h1 : A.toLinearMap.singularValues i ≤ ‖A‖ := by
            rw [← firstSingularValue_eq_opNorm, firstSingularValue_def]
            exact A.toLinearMap.singularValues_antitone (Nat.zero_le _)
          exact hne (le_antisymm h1 (hk ▸ A.toLinearMap.singularValues_antitone (by omega)))
      have hcard := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      rw [Set.ncard_coe_finset, Finset.card_range, ncard_singularValues_eq_opNorm hA_pos] at hcard
      omega
    have hmem : A.toLinearMap.rightSingularBasis i ∈ leadingSingularSpace A := by
      rw [← norm_apply_eq_opNorm_iff_mem_leadingSingularSpace
        (A.toLinearMap.rightSingularBasis.norm_eq_one i)]
      exact (A.toLinearMap.norm_apply_rightSingularBasis i).trans hisv
    rw [OrthonormalBasis.repr_apply_apply]
    exact Submodule.inner_right_of_mem_orthogonal hmem hw

/-- Any eigenvalue of `gramOp A` strictly below $\|A\|^2$ is at most `secondSingularValue A ^ 2`. -/
theorem eigenvalue_le_secondSingularValue_sq_of_lt {μ : ℝ}
    (hμ : Module.End.HasEigenvalue (gramOp A).toLinearMap μ) (hlt : μ < ‖A‖ ^ 2) :
    μ ≤ secondSingularValue A ^ 2 := by
  obtain ⟨u, hu_mem, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hμ
  rw [Module.End.mem_eigenspace_iff] at hu_mem
  have hu_orth : u ∈ (leadingSingularSpace A)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    rw [mem_leadingSingularSpace_iff] at hv
    have hsym : ⟪gramOp A v, u⟫_ℝ = ⟪v, gramOp A u⟫_ℝ := isSymmetric_gramOp A v u
    have h1 : ⟪gramOp A v, u⟫_ℝ = ‖A‖ ^ 2 * ⟪v, u⟫_ℝ := by
      rw [gramOp_apply, hv, real_inner_smul_left]
    have h2 : ⟪v, gramOp A u⟫_ℝ = μ * ⟪v, u⟫_ℝ := by
      change ⟪v, (gramOp A).toLinearMap u⟫_ℝ = μ * ⟪v, u⟫_ℝ; rw [hu_mem, real_inner_smul_right]
    exact (mul_eq_zero.mp (by linarith : (‖A‖ ^ 2 - μ) * ⟪v, u⟫_ℝ = 0)).resolve_left
      (sub_ne_zero.mpr hlt.ne')
  have hquad : μ * ‖u‖ ^ 2 = ‖A u‖ ^ 2 := by
    calc μ * ‖u‖ ^ 2 = ⟪u, μ • u⟫_ℝ := by rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
      _ = ⟪u, gramOp A u⟫_ℝ := by
          change ⟪u, μ • u⟫_ℝ = ⟪u, (gramOp A).toLinearMap u⟫_ℝ; rw [hu_mem]
      _ = ‖A u‖ ^ 2 := inner_gramOp_self A u
  have hle : ‖A u‖ ^ 2 ≤ secondSingularValue A ^ 2 * ‖u‖ ^ 2 := by
    calc ‖A u‖ ^ 2 ≤ (secondSingularValue A * ‖u‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_apply_le_secondSingularValue_mul_norm hu_orth) 2
      _ = secondSingularValue A ^ 2 * ‖u‖ ^ 2 := mul_pow _ _ 2
  exact le_of_mul_le_mul_right (hquad.trans_le hle) (sq_pos_of_pos (norm_pos_iff.mpr hu_ne))

end SpectrumImplicit

/-! ### Right singular vectors and multiplicity condition -/

section SingularVectorsExplicit

variable (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))

/-- A unit vector $v \in \mathbb{R}^d$ is a right singular vector of $A$ if it is an eigenvector
of $A^* A$. -/
def IsRightSingularVector (v : EuclideanSpace ℝ (Fin d)) : Prop :=
  ‖v‖ = 1 ∧ ∃ μ : ℝ, A.adjoint (A v) = μ • v

/-- Unfolds `IsRightSingularVector`. -/
theorem isRightSingularVector_def (v : EuclideanSpace ℝ (Fin d)) :
    IsRightSingularVector A v ↔ ‖v‖ = 1 ∧ ∃ μ : ℝ, A.adjoint (A v) = μ • v := by rfl

/-- Characterization of unit right singular vectors by $A^* A v = \|A v\|^2 v$. -/
@[simp] theorem isRightSingularVector_iff (v : EuclideanSpace ℝ (Fin d)) :
    IsRightSingularVector A v ↔ ‖v‖ = 1 ∧ A.adjoint (A v) = (‖A v‖ ^ 2) • v := by
  rw [isRightSingularVector_def]
  refine ⟨?_, fun ⟨hv, heq⟩ ↦ ⟨hv, ‖A v‖ ^ 2, heq⟩⟩
  rintro ⟨hv, μ, hμ⟩
  have hinner : ⟪v, A.adjoint (A v)⟫_ℝ = μ := by
    rw [hμ, real_inner_smul_right, real_inner_self_eq_norm_sq, hv, one_pow, mul_one]
  rw [ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq] at hinner
  exact ⟨hv, hinner ▸ hμ⟩

/-- Condition that every eigenvalue of $A^* A$ has geometric multiplicity strictly below $d - 1$. -/
def NoHighMultSingularValue : Prop :=
  ∀ μ : ℝ, Module.End.HasEigenvalue (gramOp A).toLinearMap μ →
    Module.finrank ℝ (Module.End.eigenspace (gramOp A).toLinearMap μ) + 1 < d

/-- Unfolds `NoHighMultSingularValue`. -/
theorem noHighMultSingularValue_def : NoHighMultSingularValue A ↔
    ∀ μ : ℝ, Module.End.HasEigenvalue (gramOp A).toLinearMap μ →
      Module.finrank ℝ (Module.End.eigenspace (gramOp A).toLinearMap μ) + 1 < d := by rfl

/-- `NoHighMultSingularValue A` holds iff no eigenvalue of $A^* A$ has multiplicity $d - 1$ or
$d$. -/
theorem noHighMultSingularValue_iff_ne : NoHighMultSingularValue A ↔
    ∀ μ : ℝ, Module.End.HasEigenvalue (gramOp A).toLinearMap μ →
      Module.finrank ℝ (Module.End.eigenspace (gramOp A).toLinearMap μ) ≠ d - 1 ∧
        Module.finrank ℝ (Module.End.eigenspace (gramOp A).toLinearMap μ) ≠ d := by
  rw [noHighMultSingularValue_def]
  refine forall_congr' fun μ ↦ imp_congr_right fun hμ ↦ ?_
  have hpos := Submodule.one_le_finrank_iff.mpr hμ
  have hle : Module.finrank ℝ (Module.End.eigenspace (gramOp A).toLinearMap μ) ≤ d := by
    simpa [finrank_euclideanSpace_fin] using
      Submodule.finrank_le (Module.End.eigenspace (gramOp A).toLinearMap μ)
  omega

end SingularVectorsExplicit

section SingularVectorsImplicit

variable {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)}

/-- Every right singular vector has unit norm. -/
theorem IsRightSingularVector.norm_eq_one {v : EuclideanSpace ℝ (Fin d)}
    (h : IsRightSingularVector A v) : ‖v‖ = 1 := h.1

/-- The negation of a right singular vector is a right singular vector. -/
theorem IsRightSingularVector.neg {v : EuclideanSpace ℝ (Fin d)}
    (h : IsRightSingularVector A v) : IsRightSingularVector A (-v) := by
  rw [isRightSingularVector_iff] at h ⊢
  exact ⟨by rw [norm_neg, h.1], by simp [h.2]⟩

/-- For a right singular vector $v$, $\|A v\|^2$ is an eigenvalue of `gramOp A`. -/
theorem IsRightSingularVector.hasEigenvalue_norm_sq {v : EuclideanSpace ℝ (Fin d)}
    (h : IsRightSingularVector A v) :
    Module.End.HasEigenvalue (gramOp A).toLinearMap (‖A v‖ ^ 2) := by
  rw [isRightSingularVector_iff] at h
  exact Module.End.hasEigenvalue_of_hasEigenvector (x := v)
    ⟨Module.End.mem_eigenspace_iff.mpr h.2, fun h0 ↦ by simp [h0] at h⟩

/-- Existence of a unit vector that is not a right singular vector forces $d \ge 2$. -/
theorem two_le_of_not_isRightSingularVector {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1)
    (hns : ¬ IsRightSingularVector A v) : 2 ≤ d := by
  by_contra hlt
  rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl
  · simp [Subsingleton.elim v 0] at hv
  · have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv
    have htop : (ℝ ∙ v) = ⊤ := Submodule.eq_top_of_finrank_eq
      (by rw [finrank_span_singleton hv_ne, finrank_euclideanSpace_fin])
    obtain ⟨μ, hμ⟩ := Submodule.mem_span_singleton.mp
      (htop.symm ▸ Submodule.mem_top : A.adjoint (A v) ∈ (ℝ ∙ v))
    exact hns ⟨hv, μ, hμ.symm⟩

/-- Under `NoHighMultSingularValue A` in positive dimension, $d \ge 3$. -/
theorem NoHighMultSingularValue.three_le_of_pos (hd : 1 ≤ d) (hA : NoHighMultSingularValue A) :
    3 ≤ d := by
  have hne := leadingSingularSpace_ne_bot hd A
  have hlt := hA (‖A‖ ^ 2) hne
  have hpos := Submodule.one_le_finrank_iff.mpr hne
  change Module.finrank ℝ (leadingSingularSpace A) + 1 < d at hlt
  omega

/-- Under `NoHighMultSingularValue A` in positive dimension, `leadingSingularSpace A` is proper. -/
theorem NoHighMultSingularValue.leadingSingularSpace_ne_top (hd : 1 ≤ d)
    (hA : NoHighMultSingularValue A) : leadingSingularSpace A ≠ ⊤ := by
  intro htop
  have hlt := hA (‖A‖ ^ 2) (leadingSingularSpace_ne_bot hd A)
  change Module.finrank ℝ (leadingSingularSpace A) + 1 < d at hlt
  rw [htop, finrank_top, finrank_euclideanSpace_fin] at hlt
  omega

end SingularVectorsImplicit

/-! ### Step primitives and stochastic iterates -/

/-- Orthogonal component $y - \langle y, v \rangle v$ of $y$ perpendicular to $v$. -/
noncomputable def orthProjCompl (v y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  y - ⟪y, v⟫_ℝ • v
/-- Unfolds `orthProjCompl` as a binary vector operation. -/
theorem orthProjCompl_def : orthProjCompl (d := d) = fun v y ↦ y - ⟪y, v⟫_ℝ • v := by rfl
/-- Evaluates `orthProjCompl v y`. -/
@[simp] theorem orthProjCompl_apply (v y : EuclideanSpace ℝ (Fin d)) :
    orthProjCompl v y = y - ⟪y, v⟫_ℝ • v := by rfl

/-- For unit `v`, `orthProjCompl v y` is orthogonal to `v` on the right. -/
theorem inner_orthProjCompl_left {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1)
    (y : EuclideanSpace ℝ (Fin d)) : ⟪v, orthProjCompl v y⟫_ℝ = 0 := by
  rw [orthProjCompl_apply, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hv,
    one_pow, mul_one, real_inner_comm, sub_self]
/-- For unit `v`, `orthProjCompl v y` is orthogonal to `v` on the left. -/
theorem inner_orthProjCompl_right {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1)
    (y : EuclideanSpace ℝ (Fin d)) : ⟪orthProjCompl v y, v⟫_ℝ = 0 := by
  simpa [real_inner_comm] using inner_orthProjCompl_left hv y
/-- For unit `v`, `orthProjCompl v y` belongs to `(ℝ ∙ v)ᗮ`. -/
theorem orthProjCompl_mem_orthogonal {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1)
    (y : EuclideanSpace ℝ (Fin d)) : orthProjCompl v y ∈ (ℝ ∙ v)ᗮ :=
  Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (inner_orthProjCompl_right hv y)

/-- For unit `v`, `orthProjCompl v y` coincides with the orthogonal projection onto `(ℝ ∙ v)ᗮ`. -/
theorem orthProjCompl_eq_starProjection {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1)
    (y : EuclideanSpace ℝ (Fin d)) : orthProjCompl v y = (ℝ ∙ v)ᗮ.starProjection y := by
  have hy : y = orthProjCompl v y + ⟪y, v⟫_ℝ • v := by simp [orthProjCompl_apply]
  have h0 : (ℝ ∙ v)ᗮ.starProjection (⟪y, v⟫_ℝ • v) = 0 := by
    rw [Submodule.starProjection_apply_eq_zero_iff]
    exact Submodule.le_orthogonal_orthogonal (ℝ ∙ v)
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v))
  conv_rhs => rw [hy]
  rw [map_add, Submodule.starProjection_eq_self_iff.mpr (orthProjCompl_mem_orthogonal hv y),
    h0, add_zero]

/-- Continuity of `orthProjCompl` under continuous vector inputs. -/
@[fun_prop] theorem continuous_orthProjCompl {α : Type*} [TopologicalSpace α]
    {f g : α → EuclideanSpace ℝ (Fin d)} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun a ↦ orthProjCompl (f a) (g a)) := by
  simp only [orthProjCompl_apply]; fun_prop
/-- Measurability of `orthProjCompl` under measurable vector inputs. -/
@[fun_prop] theorem measurable_orthProjCompl {α : Type*} [MeasurableSpace α]
    {f g : α → EuclideanSpace ℝ (Fin d)} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a ↦ orthProjCompl (f a) (g a)) := by
  simp only [orthProjCompl_apply]; fun_prop

/-- Normalized orthogonal search direction $\|y - \langle y, v \rangle v\|^{-1}
(y - \langle y, v \rangle v)$. -/
noncomputable def orthSearchDir (v y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (‖orthProjCompl v y‖)⁻¹ • orthProjCompl v y
/-- Unfolds `orthSearchDir` as a binary vector operation. -/
theorem orthSearchDir_def :
    orthSearchDir (d := d) = fun v y ↦ (‖orthProjCompl v y‖)⁻¹ • orthProjCompl v y := by rfl
/-- Evaluates `orthSearchDir v y`. -/
@[simp] theorem orthSearchDir_apply (v y : EuclideanSpace ℝ (Fin d)) :
    orthSearchDir v y = (‖orthProjCompl v y‖)⁻¹ • orthProjCompl v y := by rfl

/-- For unit `v`, `orthSearchDir v y` is orthogonal to `v` on the right. -/
theorem inner_orthSearchDir_left {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1)
    (y : EuclideanSpace ℝ (Fin d)) : ⟪v, orthSearchDir v y⟫_ℝ = 0 := by
  rw [orthSearchDir_apply, real_inner_smul_right, inner_orthProjCompl_left hv, mul_zero]
/-- For unit `v`, `orthSearchDir v y` is orthogonal to `v` on the left. -/
theorem inner_orthSearchDir_right {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1)
    (y : EuclideanSpace ℝ (Fin d)) : ⟪orthSearchDir v y, v⟫_ℝ = 0 := by
  simpa [real_inner_comm] using inner_orthSearchDir_left hv y
/-- For unit `v`, `orthSearchDir v y` lies in `(ℝ ∙ v)ᗮ`. -/
theorem orthSearchDir_mem_orthogonal {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1)
    (y : EuclideanSpace ℝ (Fin d)) : orthSearchDir v y ∈ (ℝ ∙ v)ᗮ :=
  Submodule.smul_mem _ _ (orthProjCompl_mem_orthogonal hv y)

/-- When `orthProjCompl v y ≠ 0`, `orthSearchDir v y` has unit norm. -/
theorem norm_orthSearchDir_of_ne_zero {v y : EuclideanSpace ℝ (Fin d)}
    (h : orthProjCompl v y ≠ 0) : ‖orthSearchDir v y‖ = 1 := by
  rw [orthSearchDir_apply, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
/-- The norm of `orthSearchDir v y` is either `0` or `1`. -/
theorem norm_orthSearchDir_eq_zero_or_one (v y : EuclideanSpace ℝ (Fin d)) :
    ‖orthSearchDir v y‖ = 0 ∨ ‖orthSearchDir v y‖ = 1 := by
  by_cases h : orthProjCompl v y = 0
  · exact Or.inl (by rw [orthSearchDir_apply, h, norm_zero, inv_zero, zero_smul, norm_zero])
  · exact Or.inr (norm_orthSearchDir_of_ne_zero h)
/-- The norm of `orthSearchDir v y` never exceeds `1`. -/
theorem norm_orthSearchDir_le_one (v y : EuclideanSpace ℝ (Fin d)) :
    ‖orthSearchDir v y‖ ≤ 1 := by
  rcases norm_orthSearchDir_eq_zero_or_one v y with h | h <;> linarith

/-- Measurability of `orthSearchDir` under measurable vector inputs. -/
@[fun_prop] theorem measurable_orthSearchDir {α : Type*} [MeasurableSpace α]
    {f g : α → EuclideanSpace ℝ (Fin d)} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a ↦ orthSearchDir (f a) (g a)) := by
  simp only [orthSearchDir_apply]; fun_prop

section StepPrimitives

variable (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))

/-- Exact one-dimensional line-search objective $h(\tau) = \|A v + \tau A x\|^2 / (1 + \tau^2)$. -/
noncomputable def lineSearchObj (v x : EuclideanSpace ℝ (Fin d)) (τ : ℝ) : ℝ :=
  ‖A v + τ • A x‖ ^ 2 / (1 + τ ^ 2)
/-- Unfolds `lineSearchObj A v x` as a function of `τ`. -/
theorem lineSearchObj_def (v x : EuclideanSpace ℝ (Fin d)) :
    lineSearchObj A v x = fun τ ↦ ‖A v + τ • A x‖ ^ 2 / (1 + τ ^ 2) := by rfl
/-- Evaluates `lineSearchObj A v x τ`. -/
@[simp] theorem lineSearchObj_apply (v x : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    lineSearchObj A v x τ = ‖A v + τ • A x‖ ^ 2 / (1 + τ ^ 2) := by rfl
/-- At stepsize `τ = 0`, `lineSearchObj A v x 0 = ‖A v‖ ^ 2`. -/
theorem lineSearchObj_zero (v x : EuclideanSpace ℝ (Fin d)) :
    lineSearchObj A v x 0 = ‖A v‖ ^ 2 := by simp

/-- Directional cross-term coefficient $a = \langle A v, A x \rangle$. -/
noncomputable def stepA (v x : EuclideanSpace ℝ (Fin d)) : ℝ := ⟪A v, A x⟫_ℝ
/-- Unfolds `stepA A` as a binary vector functional. -/
theorem stepA_def : stepA A = fun v x ↦ ⟪A v, A x⟫_ℝ := by rfl
/-- Evaluates `stepA A v x`. -/
@[simp] theorem stepA_apply (v x : EuclideanSpace ℝ (Fin d)) : stepA A v x = ⟪A v, A x⟫_ℝ := by
  rfl
/-- Expresses `stepA A v x` via `gramOp A`. -/
theorem stepA_eq_inner_gramOp (v x : EuclideanSpace ℝ (Fin d)) :
    stepA A v x = ⟪gramOp A v, x⟫_ℝ := (inner_gramOp_left A v x).symm
/-- Continuity of `stepA A` under continuous vector inputs. -/
@[fun_prop] theorem continuous_stepA {α : Type*} [TopologicalSpace α]
    {f g : α → EuclideanSpace ℝ (Fin d)} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun a ↦ stepA A (f a) (g a)) := by simp only [stepA_apply]; fun_prop
/-- Measurability of `stepA A` under measurable vector inputs. -/
@[fun_prop] theorem measurable_stepA {α : Type*} [MeasurableSpace α]
    {f g : α → EuclideanSpace ℝ (Fin d)} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a ↦ stepA A (f a) (g a)) := by simp only [stepA_apply]; fun_prop

/-- Directional curvature difference $b = \|A x\|^2 - \|A v\|^2$. -/
noncomputable def stepB (v x : EuclideanSpace ℝ (Fin d)) : ℝ := ‖A x‖ ^ 2 - ‖A v‖ ^ 2
/-- Unfolds `stepB A` as a binary vector functional. -/
theorem stepB_def : stepB A = fun v x ↦ ‖A x‖ ^ 2 - ‖A v‖ ^ 2 := by rfl
/-- Evaluates `stepB A v x`. -/
@[simp] theorem stepB_apply (v x : EuclideanSpace ℝ (Fin d)) :
    stepB A v x = ‖A x‖ ^ 2 - ‖A v‖ ^ 2 := by rfl
/-- Continuity of `stepB A` under continuous vector inputs. -/
@[fun_prop] theorem continuous_stepB {α : Type*} [TopologicalSpace α]
    {f g : α → EuclideanSpace ℝ (Fin d)} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun a ↦ stepB A (f a) (g a)) := by simp only [stepB_apply]; fun_prop
/-- Measurability of `stepB A` under measurable vector inputs. -/
@[fun_prop] theorem measurable_stepB {α : Type*} [MeasurableSpace α]
    {f g : α → EuclideanSpace ℝ (Fin d)} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a ↦ stepB A (f a) (g a)) := by simp only [stepB_apply]; fun_prop

private theorem measurable_real_sign : Measurable Real.sign := by
  have heq : Real.sign = fun r : ℝ ↦ if r < 0 then (-1 : ℝ) else if 0 < r then 1 else 0 := by
    ext r
    rcases lt_trichotomy r 0 with h | rfl | h
    · simp [h, Real.sign_of_neg h]
    · simp
    · simp [h, not_lt.mpr h.le, Real.sign_of_pos h]
  rw [heq]
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_const measurable_id)
      measurable_const measurable_const)

/-- Closed-form optimal stepsize maximizing the two-dimensional Rayleigh quotient along `x`. -/
noncomputable def stepSize (v x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sign (stepA A v x) *
    (stepB A v x / (2 * |stepA A v x|) + √(stepB A v x ^ 2 / (4 * stepA A v x ^ 2) + 1))
/-- Unfolds `stepSize A` as a binary vector functional. -/
theorem stepSize_def : stepSize A = fun v x ↦ Real.sign (stepA A v x) *
    (stepB A v x / (2 * |stepA A v x|) + √(stepB A v x ^ 2 / (4 * stepA A v x ^ 2) + 1)) := by rfl
/-- Evaluates `stepSize A v x`. -/
@[simp] theorem stepSize_apply (v x : EuclideanSpace ℝ (Fin d)) :
    stepSize A v x = Real.sign (stepA A v x) *
      (stepB A v x / (2 * |stepA A v x|) + √(stepB A v x ^ 2 / (4 * stepA A v x ^ 2) + 1)) := by
  rfl
/-- Measurability of `stepSize A` under measurable vector inputs. -/
@[fun_prop] theorem measurable_stepSize {α : Type*} [MeasurableSpace α]
    {f g : α → EuclideanSpace ℝ (Fin d)} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a ↦ stepSize A (f a) (g a)) := by
  simp only [stepSize_apply]
  exact (measurable_real_sign.comp (measurable_stepA A hf hg)).mul (by fun_prop)

/-- Normalized iterate update $(1 + \tau^2)^{-1/2} (v + \tau x)$ with $\tau = \mathrm{stepSize}$. -/
noncomputable def stepUpdate (v x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (√(1 + stepSize A v x ^ 2))⁻¹ • (v + stepSize A v x • x)
/-- Unfolds `stepUpdate A` as a binary vector operation. -/
theorem stepUpdate_def :
    stepUpdate A = fun v x ↦ (√(1 + stepSize A v x ^ 2))⁻¹ • (v + stepSize A v x • x) := by rfl
/-- Evaluates `stepUpdate A v x`. -/
@[simp] theorem stepUpdate_apply (v x : EuclideanSpace ℝ (Fin d)) :
    stepUpdate A v x = (√(1 + stepSize A v x ^ 2))⁻¹ • (v + stepSize A v x • x) := by rfl
/-- Measurability of `stepUpdate A` under measurable vector inputs. -/
@[fun_prop] theorem measurable_stepUpdate {α : Type*} [MeasurableSpace α]
    {f g : α → EuclideanSpace ℝ (Fin d)} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a ↦ stepUpdate A (f a) (g a)) := by simp only [stepUpdate_apply]; fun_prop

/-- Full single-step transition mapping iterate `v` and sample `y` to the next unit iterate. -/
noncomputable def gaussUpdate (v y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  stepUpdate A v (orthSearchDir v y)
/-- Unfolds `gaussUpdate A` as a binary vector operation. -/
theorem gaussUpdate_def : gaussUpdate A = fun v y ↦ stepUpdate A v (orthSearchDir v y) := by rfl
/-- Evaluates `gaussUpdate A v y`. -/
@[simp] theorem gaussUpdate_apply (v y : EuclideanSpace ℝ (Fin d)) :
    gaussUpdate A v y = stepUpdate A v (orthSearchDir v y) := by rfl
/-- Measurability of `gaussUpdate A` under measurable vector inputs. -/
@[fun_prop] theorem measurable_gaussUpdate {α : Type*} [MeasurableSpace α]
    {f g : α → EuclideanSpace ℝ (Fin d)} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a ↦ gaussUpdate A (f a) (g a)) := by simp only [gaussUpdate_apply]; fun_prop

end StepPrimitives

section StepProps

variable {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)}

/-- For orthonormal `v` and `x`, `lineSearchObj A v x τ` equals the Rayleigh quotient along
`v + τ • x`. -/
theorem lineSearchObj_eq_rayleigh {v x : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) (hx : ‖x‖ = 1)
    (hvx : ⟪v, x⟫_ℝ = 0) (τ : ℝ) :
    lineSearchObj A v x τ = ‖A (v + τ • x)‖ ^ 2 / ‖v + τ • x‖ ^ 2 := by
  rw [lineSearchObj_apply, map_add, map_smul]; congr 1
  rw [norm_add_sq_real, real_inner_smul_right, hvx, mul_zero, mul_zero, add_zero, norm_smul,
    Real.norm_eq_abs, hv, hx, one_pow, mul_one, sq_abs]

/-- Whenever `stepA A v x = 0`, the closed-form stepsize vanishes. -/
theorem stepSize_of_stepA_eq_zero {v x : EuclideanSpace ℝ (Fin d)} (ha : stepA A v x = 0) :
    stepSize A v x = 0 := by
  rw [stepSize_apply, ha, Real.sign_zero, zero_mul]

/-- For orthonormal `v` and `x`, `stepUpdate A v x` has unit norm. -/
theorem norm_stepUpdate {v x : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) (hx : ‖x‖ = 1)
    (hvx : ⟪v, x⟫_ℝ = 0) : ‖stepUpdate A v x‖ = 1 := by
  rw [stepUpdate_apply, norm_smul, Real.norm_eq_abs]
  set τ := stepSize A v x
  have hpos : 0 < √(1 + τ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hnorm_sq : ‖v + τ • x‖ ^ 2 = 1 + τ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, hvx, mul_zero, mul_zero, add_zero, norm_smul,
      Real.norm_eq_abs, hv, hx, one_pow, mul_one, sq_abs]
  rw [abs_inv, abs_of_pos hpos, ← Real.sqrt_sq (norm_nonneg (v + τ • x)), hnorm_sq,
    inv_mul_cancel₀ hpos.ne']

/-- When `stepA A v x = 0`, `stepUpdate A v x` leaves `v` unchanged. -/
theorem stepUpdate_of_stepA_eq_zero {v x : EuclideanSpace ℝ (Fin d)} (ha : stepA A v x = 0) :
    stepUpdate A v x = v := by
  rw [stepUpdate_apply, stepSize_of_stepA_eq_zero ha]; simp

/-- For unit `v`, `gaussUpdate A v y` always has unit norm. -/
theorem norm_gaussUpdate {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1)
    (y : EuclideanSpace ℝ (Fin d)) : ‖gaussUpdate A v y‖ = 1 := by
  rw [gaussUpdate_apply]
  by_cases h : orthProjCompl v y = 0
  · have hx0 : orthSearchDir v y = 0 := by
      rw [orthSearchDir_apply, h, norm_zero, inv_zero, zero_smul]
    have ha0 : stepA A v (orthSearchDir v y) = 0 := by
      rw [hx0, stepA_apply, map_zero, inner_zero_right]
    rw [stepUpdate_of_stepA_eq_zero ha0, hv]
  · exact norm_stepUpdate hv (norm_orthSearchDir_of_ne_zero h) (inner_orthSearchDir_left hv y)

/-- For unit `v`, `gaussUpdate A v y` has strictly positive inner product with `v`. -/
theorem inner_gaussUpdate_self_pos {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1)
    (y : EuclideanSpace ℝ (Fin d)) : 0 < ⟪gaussUpdate A v y, v⟫_ℝ := by
  rw [gaussUpdate_apply, stepUpdate_apply, real_inner_smul_left, inner_add_left,
    real_inner_smul_left, inner_orthSearchDir_right hv y, mul_zero, add_zero,
    real_inner_self_eq_norm_sq, hv, one_pow, mul_one]
  positivity

end StepProps

/-! ### Stochastic algorithm sequences -/

section Sequences

variable {Ω : Type*}

/-- Stochastic iterate sequence $v^k$ generated recursively from $v^0$ and samples $y^k$. -/
noncomputable def algV (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (v₀ : Ω → EuclideanSpace ℝ (Fin d)) (y : ℕ → Ω → EuclideanSpace ℝ (Fin d)) :
    ℕ → Ω → EuclideanSpace ℝ (Fin d)
  | 0 => v₀
  | k + 1 => fun ω ↦ gaussUpdate A (algV A v₀ y k ω) (y k ω)
/-- Unfolds `algV` via `Nat.rec`. -/
theorem algV_def (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (v₀ : Ω → EuclideanSpace ℝ (Fin d)) (y : ℕ → Ω → EuclideanSpace ℝ (Fin d)) :
    ∀ k, algV A v₀ y k = Nat.rec v₀ (fun j prev ω ↦ gaussUpdate A (prev ω) (y j ω)) k
  | 0 => by rfl
  | k + 1 => by simp [algV, algV_def A v₀ y k]

section SeqDefs

variable (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
  (v₀ : Ω → EuclideanSpace ℝ (Fin d)) (y : ℕ → Ω → EuclideanSpace ℝ (Fin d))

/-- Initial iterate `algV A v₀ y 0 = v₀`. -/
@[simp] theorem algV_zero : algV A v₀ y 0 = v₀ := by rfl
/-- Recursive step of `algV` at iteration `k + 1`. -/
@[simp] theorem algV_succ (k : ℕ) (ω : Ω) :
    algV A v₀ y (k + 1) ω = gaussUpdate A (algV A v₀ y k ω) (y k ω) := by rfl

/-- Normalized orthogonal search direction $x^k$ at step $k$. -/
noncomputable def algX (k : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  orthSearchDir (algV A v₀ y k ω) (y k ω)
/-- Unfolds `algX A v₀ y k` as a random vector on `Ω`. -/
theorem algX_def (k : ℕ) : algX A v₀ y k = fun ω ↦ orthSearchDir (algV A v₀ y k ω) (y k ω) := by
  rfl
/-- Evaluates `algX A v₀ y k ω`. -/
@[simp] theorem algX_apply (k : ℕ) (ω : Ω) :
    algX A v₀ y k ω = orthSearchDir (algV A v₀ y k ω) (y k ω) := by rfl
/-- Expresses `algV A v₀ y (k + 1) ω` via `stepUpdate` along `algX`. -/
theorem algV_succ_eq_stepUpdate (k : ℕ) (ω : Ω) :
    algV A v₀ y (k + 1) ω = stepUpdate A (algV A v₀ y k ω) (algX A v₀ y k ω) := by rfl

/-- Cross-term scalar $a_k = \langle A v^k, A x^k \rangle$ at step $k$. -/
noncomputable def algA (k : ℕ) (ω : Ω) : ℝ := stepA A (algV A v₀ y k ω) (algX A v₀ y k ω)
/-- Unfolds `algA A v₀ y k` as a random variable on `Ω`. -/
theorem algA_def (k : ℕ) :
    algA A v₀ y k = fun ω ↦ stepA A (algV A v₀ y k ω) (algX A v₀ y k ω) := by rfl
/-- Evaluates `algA A v₀ y k ω`. -/
@[simp] theorem algA_apply (k : ℕ) (ω : Ω) :
    algA A v₀ y k ω = stepA A (algV A v₀ y k ω) (algX A v₀ y k ω) := by rfl

/-- Curvature-difference scalar $b_k = \|A x^k\|^2 - \|A v^k\|^2$ at step $k$. -/
noncomputable def algB (k : ℕ) (ω : Ω) : ℝ := stepB A (algV A v₀ y k ω) (algX A v₀ y k ω)
/-- Unfolds `algB A v₀ y k` as a random variable on `Ω`. -/
theorem algB_def (k : ℕ) :
    algB A v₀ y k = fun ω ↦ stepB A (algV A v₀ y k ω) (algX A v₀ y k ω) := by rfl
/-- Evaluates `algB A v₀ y k ω`. -/
@[simp] theorem algB_apply (k : ℕ) (ω : Ω) :
    algB A v₀ y k ω = stepB A (algV A v₀ y k ω) (algX A v₀ y k ω) := by rfl

/-- Optimal stepsize $\tau_k$ at step $k$. -/
noncomputable def algTau (k : ℕ) (ω : Ω) : ℝ := stepSize A (algV A v₀ y k ω) (algX A v₀ y k ω)
/-- Unfolds `algTau A v₀ y k` as a random variable on `Ω`. -/
theorem algTau_def (k : ℕ) :
    algTau A v₀ y k = fun ω ↦ stepSize A (algV A v₀ y k ω) (algX A v₀ y k ω) := by rfl
/-- Evaluates `algTau A v₀ y k ω`. -/
@[simp] theorem algTau_apply (k : ℕ) (ω : Ω) :
    algTau A v₀ y k ω = stepSize A (algV A v₀ y k ω) (algX A v₀ y k ω) := by rfl

end SeqDefs

section SeqProps

variable {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)}
  {v₀ : Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → EuclideanSpace ℝ (Fin d)}

/-- Every iterate `algV A v₀ y k ω` has unit norm whenever `v₀` is pointwise unit-norm. -/
theorem norm_algV (hv₀ : ∀ ω, ‖v₀ ω‖ = 1) (k : ℕ) (ω : Ω) : ‖algV A v₀ y k ω‖ = 1 := by
  induction k with
  | zero => exact hv₀ ω
  | succ k ih => exact norm_gaussUpdate ih (y k ω)
/-- At every iteration, `algX` is orthogonal to `algV`. -/
theorem inner_algV_algX (hv₀ : ∀ ω, ‖v₀ ω‖ = 1) (k : ℕ) (ω : Ω) :
    ⟪algV A v₀ y k ω, algX A v₀ y k ω⟫_ℝ = 0 :=
  inner_orthSearchDir_left (norm_algV hv₀ k ω) (y k ω)
/-- Successive iterates have strictly positive inner product. -/
theorem inner_algV_succ_self_pos (hv₀ : ∀ ω, ‖v₀ ω‖ = 1) (k : ℕ) (ω : Ω) :
    0 < ⟪algV A v₀ y (k + 1) ω, algV A v₀ y k ω⟫_ℝ :=
  inner_gaussUpdate_self_pos (norm_algV hv₀ k ω) (y k ω)

/-- Measurability of the iterate `algV A v₀ y k`. -/
@[fun_prop] theorem measurable_algV [MeasurableSpace Ω] (hv₀ : Measurable v₀)
    (hy : ∀ j, Measurable (y j)) (k : ℕ) : Measurable (algV A v₀ y k) := by
  induction k with
  | zero => exact hv₀
  | succ k ih => exact measurable_gaussUpdate A ih (hy k)
/-- Measurability of `algX A v₀ y k`. -/
@[fun_prop] theorem measurable_algX [MeasurableSpace Ω] (hv₀ : Measurable v₀)
    (hy : ∀ j, Measurable (y j)) (k : ℕ) : Measurable (algX A v₀ y k) :=
  measurable_orthSearchDir (measurable_algV hv₀ hy k) (hy k)
/-- Measurability of `algA A v₀ y k`. -/
@[fun_prop] theorem measurable_algA [MeasurableSpace Ω] (hv₀ : Measurable v₀)
    (hy : ∀ j, Measurable (y j)) (k : ℕ) : Measurable (algA A v₀ y k) :=
  measurable_stepA A (measurable_algV hv₀ hy k) (measurable_algX hv₀ hy k)
/-- Measurability of `algB A v₀ y k`. -/
@[fun_prop] theorem measurable_algB [MeasurableSpace Ω] (hv₀ : Measurable v₀)
    (hy : ∀ j, Measurable (y j)) (k : ℕ) : Measurable (algB A v₀ y k) :=
  measurable_stepB A (measurable_algV hv₀ hy k) (measurable_algX hv₀ hy k)
/-- Measurability of `algTau A v₀ y k`. -/
@[fun_prop] theorem measurable_algTau [MeasurableSpace Ω] (hv₀ : Measurable v₀)
    (hy : ∀ j, Measurable (y j)) (k : ℕ) : Measurable (algTau A v₀ y k) :=
  measurable_stepSize A (measurable_algV hv₀ hy k) (measurable_algX hv₀ hy k)

end SeqProps

end Sequences

/-! ### Eigenvector residual, superlevel set, and spherical cap sets -/

section ResidualAndSets

variable (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))

/-- Eigenvector residual $A^* A v - \|A v\|^2 v$. -/
noncomputable def eigenvectorResidual (v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  A.adjoint (A v) - ‖A v‖ ^ 2 • v
/-- Unfolds `eigenvectorResidual A` as a map on $\mathbb{R}^d$. -/
theorem eigenvectorResidual_def :
    eigenvectorResidual A = fun v ↦ A.adjoint (A v) - ‖A v‖ ^ 2 • v := by rfl
/-- Evaluates `eigenvectorResidual A v`. -/
@[simp] theorem eigenvectorResidual_apply (v : EuclideanSpace ℝ (Fin d)) :
    eigenvectorResidual A v = A.adjoint (A v) - ‖A v‖ ^ 2 • v := by rfl
/-- Continuity of `eigenvectorResidual A`. -/
@[fun_prop] theorem continuous_eigenvectorResidual : Continuous (eigenvectorResidual A) := by
  rw [eigenvectorResidual_def]; fun_prop
/-- Measurability of `eigenvectorResidual A`. -/
@[fun_prop] theorem measurable_eigenvectorResidual : Measurable (eigenvectorResidual A) :=
  (continuous_eigenvectorResidual A).measurable

/-- Spherical superlevel set $B = \{v \in \mathbb{S}^{d-1} : \|A v\|^2 > \sigma_2(A)^2\}$. -/
def superlevelSetB : Set (EuclideanSpace ℝ (Fin d)) :=
  {v | ‖v‖ = 1 ∧ secondSingularValue A ^ 2 < ‖A v‖ ^ 2}
/-- Unfolds `superlevelSetB A`. -/
theorem superlevelSetB_def :
    superlevelSetB A = {v | ‖v‖ = 1 ∧ secondSingularValue A ^ 2 < ‖A v‖ ^ 2} := by rfl
/-- Membership characterization for `superlevelSetB A`. -/
@[simp] theorem mem_superlevelSetB_iff (v : EuclideanSpace ℝ (Fin d)) :
    v ∈ superlevelSetB A ↔ ‖v‖ = 1 ∧ secondSingularValue A ^ 2 < ‖A v‖ ^ 2 := by rfl
/-- `superlevelSetB A` is Borel measurable. -/
theorem measurableSet_superlevelSetB : MeasurableSet (superlevelSetB A) := by
  rw [superlevelSetB_def, Set.ofPred_and]
  exact (isClosed_eq (continuous_norm (E := EuclideanSpace ℝ (Fin d)))
    continuous_const).measurableSet.inter (isOpen_lt continuous_const (by fun_prop)).measurableSet

end ResidualAndSets

/-- For unit `v`, the orthogonal projection onto `(ℝ ∙ v)ᗮ` equals `I - v ⊗ v`. -/
theorem starProjection_orthogonal_singleton_eq_id_sub_rankOne {v : EuclideanSpace ℝ (Fin d)}
    (hv : ‖v‖ = 1) : (ℝ ∙ v)ᗮ.starProjection =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - InnerProductSpace.rankOne ℝ v v := by
  ext y
  rw [← orthProjCompl_eq_starProjection hv y, orthProjCompl_apply, sub_apply,
    ContinuousLinearMap.id_apply, InnerProductSpace.rankOne_apply, real_inner_comm]

section ResidualProps

variable {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)}

/-- For unit `v`, `eigenvectorResidual A v` is the orthogonal projection of `gramOp A v` onto
`(ℝ ∙ v)ᗮ`. -/
theorem eigenvectorResidual_eq_starProjection {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) :
    eigenvectorResidual A v = (ℝ ∙ v)ᗮ.starProjection (gramOp A v) := by
  rw [← orthProjCompl_eq_starProjection hv (gramOp A v), orthProjCompl_apply, inner_gramOp_left,
    real_inner_self_eq_norm_sq, gramOp_apply, eigenvectorResidual_apply]
/-- For unit `v`, `eigenvectorResidual A v` equals `(I - v ⊗ v) (gramOp A v)`. -/
theorem eigenvectorResidual_eq_id_sub_rankOne {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) :
    eigenvectorResidual A v = (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) -
      InnerProductSpace.rankOne ℝ v v) (gramOp A v) := by
  rw [eigenvectorResidual_eq_starProjection hv,
    starProjection_orthogonal_singleton_eq_id_sub_rankOne hv]
/-- For unit `v`, `eigenvectorResidual A v = 0` iff `v` is a right singular vector of `A`. -/
theorem eigenvectorResidual_eq_zero_iff {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) :
    eigenvectorResidual A v = 0 ↔ IsRightSingularVector A v := by
  rw [eigenvectorResidual_apply, sub_eq_zero, isRightSingularVector_iff, and_iff_right hv]

end ResidualProps

/-- Set $D_v$ of vectors orthogonal to $v$ for which some line-search step lands in the open
$\varepsilon$-balls around $v^*$ or $-v^*$. -/
def orthCapDirs (ε : ℝ) (v v_star : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ⟪x, v⟫_ℝ = 0 ∧ ∃ τ : ℝ, ‖v + τ • x‖ ≠ 0 ∧
    (‖(‖v + τ • x‖)⁻¹ • (v + τ • x) - v_star‖ < ε ∨
      ‖(‖v + τ • x‖)⁻¹ • (v + τ • x) - (-v_star)‖ < ε)}
/-- Unfolds `orthCapDirs`. -/
theorem orthCapDirs_def (ε : ℝ) (v v_star : EuclideanSpace ℝ (Fin d)) :
    orthCapDirs ε v v_star = {x | ⟪x, v⟫_ℝ = 0 ∧ ∃ τ : ℝ, ‖v + τ • x‖ ≠ 0 ∧
      (‖(‖v + τ • x‖)⁻¹ • (v + τ • x) - v_star‖ < ε ∨
        ‖(‖v + τ • x‖)⁻¹ • (v + τ • x) - (-v_star)‖ < ε)} := by rfl
/-- Membership characterization for `orthCapDirs`. -/
@[simp] theorem mem_orthCapDirs_iff (ε : ℝ) (v v_star x : EuclideanSpace ℝ (Fin d)) :
    x ∈ orthCapDirs ε v v_star ↔ ⟪x, v⟫_ℝ = 0 ∧ ∃ τ : ℝ, ‖v + τ • x‖ ≠ 0 ∧
      (‖(‖v + τ • x‖)⁻¹ • (v + τ • x) - v_star‖ < ε ∨
        ‖(‖v + τ • x‖)⁻¹ • (v + τ • x) - (-v_star)‖ < ε) := by rfl

/-- Restriction of `orthCapDirs ε v v_star` to the unit sphere inside `(ℝ ∙ v)ᗮ`. -/
def capDirsSphere (ε : ℝ) (v v_star : EuclideanSpace ℝ (Fin d)) :
    Set (Metric.sphere (0 : (ℝ ∙ v)ᗮ) 1) :=
  {x : Metric.sphere (0 : (ℝ ∙ v)ᗮ) 1 |
    ((x : (ℝ ∙ v)ᗮ) : EuclideanSpace ℝ (Fin d)) ∈ orthCapDirs ε v v_star}
/-- Unfolds `capDirsSphere`. -/
theorem capDirsSphere_def (ε : ℝ) (v v_star : EuclideanSpace ℝ (Fin d)) :
    capDirsSphere ε v v_star = {x : Metric.sphere (0 : (ℝ ∙ v)ᗮ) 1 |
      ((x : (ℝ ∙ v)ᗮ) : EuclideanSpace ℝ (Fin d)) ∈ orthCapDirs ε v v_star} := by rfl
/-- Membership characterization for `capDirsSphere`. -/
@[simp] theorem mem_capDirsSphere_iff (ε : ℝ) (v v_star : EuclideanSpace ℝ (Fin d))
    (x : Metric.sphere (0 : (ℝ ∙ v)ᗮ) 1) :
    x ∈ capDirsSphere ε v v_star ↔
      ((x : (ℝ ∙ v)ᗮ) : EuclideanSpace ℝ (Fin d)) ∈ orthCapDirs ε v v_star := by rfl

end Papers.arxiv_2410_08297
end
