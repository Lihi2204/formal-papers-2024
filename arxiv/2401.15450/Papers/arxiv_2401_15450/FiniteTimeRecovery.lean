module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akram Aldroubi, Rocio Diaz Martin, Le Gong,
   Javad Mashreghi, Ivan Medri, "Characterization of frames for source recovery from dynamical
   samples", arXiv:2401.15450, https://arxiv.org/abs/2401.15450. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_15450.StrongRowSpace

import Mathlib.Analysis.PSeries

/-!
# Finite-Time Source Recovery in Discrete Dynamical Systems

Operator-theoretic formalization of finite-time source recovery for discrete-time affine dynamical
systems $x_{n+1} = A x_n + w$ in a complex Hilbert space $\mathcal{H}$ from spatial Bessel/frame
measurements $\mathcal{D}(x_0, w) = [\langle x_n, g_j \rangle]_{n \in [N], \, j \ge 1}$ in
$\mathcal{B}(\ell^2, \mathbb{C}^N)$, together with closedness of the measurement range, the exact
Hilbert-frame characterization of full-space recovery, the projected-resolvent frame necessity on
closed subspaces $W \subseteq \mathcal{H}$ when $1 \notin \sigma(A)$, unstable unbounded linear
recovery, time-dependent and continuous-time source reconstruction, and an infinite-dimensional
non-vacuity witness on $\ell^2(\mathbb{N}, \mathbb{C})$.

## Main declarations

- Affine discrete dynamical system and resolvent (`Papers.arxiv_2401_15450`): `affineOrbit`,
  `affineOrbit_eq_pow_add_geom_sum`, `affineOrbitCLM`, `affineOrbit_eq_const_of_fixed`,
  `affineOrbit_one_sub_apply`, `isUnit_one_sub_of_one_notMem_spectrum`,
  `isUnit_one_sub_adjoint_of_one_notMem_spectrum`, `adjoint_inverse_one_sub`,
  `affineOrbit_inverse_one_sub`, `affineOrbit_sub_inverse_one_sub`.
- Finite-time measurement space $\mathcal{B}(\ell^2, \mathbb{C}^N)$ and data operator
  (`Papers.arxiv_2401_15450`): `finiteMatrixEntry`, `hasSum_finiteMatrixEntry_mul`,
  `tsum_finiteMatrixEntry_mul`, `eq_of_finiteMatrixEntry_eq`, `memℓp_finiteMatrixEntry`,
  `finiteMatrixRow`, `finiteMatrixRowCLM`, `ofFiniteL2Rows`, `finiteRowEquiv`,
  `norm_finiteMatrixRow_le`, `norm_sq_le_sum_norm_finiteMatrixRow_sq`,
  `norm_le_sum_norm_finiteMatrixRow`, `sum_norm_finiteMatrixRow_le`, `finiteDataCLM`,
  `existsUnique_finiteDataOp`, `sum_tsum_finiteDataCLM_sq_le`, `isClosed_range_finiteDataCLM`.
- Finite-time stable source recovery and frame characterizations (`Papers.arxiv_2401_15450`):
  `IsStablyRecoverableFinite`, `IsStablyRecoverableFinite.mono_time`,
  `IsStablyRecoverableFinite.mono_subspace`, `not_isStablyRecoverableFinite_one_of_nontrivial`,
  `isHilbertFrame_orthogonalProjectionOnto_iff_starProjection`, `twoStepReconCLM`,
  `twoStepReconCLM_finiteDataCLM`, `norm_twoStepReconCLM_apply_sq_le`,
  `exists_isStablyRecoverableFinite_top_iff_isHilbertFrame`,
  `isHilbertFrame_projectedResolvent_of_isStablyRecoverableFinite`.
- Unstable linear recovery, generalizations, and infinite-dimensional witness
  (`Papers.arxiv_2401_15450`): `harmonicBasisSeq`, `isBesselFamily_harmonicBasisSeq`,
  `not_isHilbertFrame_harmonicBasisSeq`, `not_isStablyRecoverableFinite_harmonicBasisSeq`,
  `hasSum_unstableRecon_harmonicBasisSeq`, `exists_not_memℓp_scaled_diff`,
  `exists_unbounded_linear_recovery_harmonicBasisSeq`, `timeDepOrbit`,
  `twoStepReconCLM_timeDepOrbit`, `continuousTime_source_recovery`, `isParsevalFrame_lp_single`,
  `exists_infiniteDim_stablyRecoverableFinite_witness`.

## Source correspondence

From `main.tex`:
- Lines 175–182 (system (1.1), data matrix (1.2)), 886 (Section 5 state expansion), 1011
  (Section 6 stationary rewrite): `affineOrbit`, `affineOrbit_eq_pow_add_geom_sum`,
  `affineOrbitCLM`, `affineOrbit_inverse_one_sub`, `affineOrbit_sub_inverse_one_sub`.
- Lines 225–240 (equation (2.1)) and 589–597 (Lemma 5.1): `finiteMatrixEntry`,
  `finiteMatrixRow`, `finiteRowEquiv`, `norm_le_sum_norm_finiteMatrixRow`,
  `sum_norm_finiteMatrixRow_le`, `finiteDataCLM`, `existsUnique_finiteDataOp`,
  `sum_tsum_finiteDataCLM_sq_le`.
- Lines 285–290 (Section 2.3(i)): `IsStablyRecoverableFinite`.
- Lines 342–346 (Theorem 3.2) and 676–830 (two-step reconstruction formula): `twoStepReconCLM`,
  `twoStepReconCLM_finiteDataCLM`, `norm_twoStepReconCLM_apply_sq_le`,
  `exists_isStablyRecoverableFinite_top_iff_isHilbertFrame`.
- Lines 353–358 (Theorem 3.3) and 869–910:
  `isHilbertFrame_projectedResolvent_of_isStablyRecoverableFinite`,
  `isHilbertFrame_orthogonalProjectionOnto_iff_starProjection`.
- Lines 600–674 (Proposition 5.2): `isClosed_range_finiteDataCLM`.
- Lines 1162–1172 (Section 7.1): `harmonicBasisSeq`, `isBesselFamily_harmonicBasisSeq`,
  `not_isHilbertFrame_harmonicBasisSeq`, `not_isStablyRecoverableFinite_harmonicBasisSeq`,
  `hasSum_unstableRecon_harmonicBasisSeq`, `exists_not_memℓp_scaled_diff`,
  `exists_unbounded_linear_recovery_harmonicBasisSeq`.
- Lines 1178–1193 (Section 7.2.1, time-dependent source recovery): `timeDepOrbit`,
  `twoStepReconCLM_timeDepOrbit`.
- Lines 1195–1222 (Section 7.2.2, continuous-time system and observation curve):
  `continuousTime_source_recovery`.
-/

public noncomputable section

open Filter Set Topology ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate lp

namespace Papers.arxiv_2401_15450

/-! ### 1. Affine discrete dynamical system, closed form, fixed points, and resolvent -/

section AffineOrbit

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- State trajectory `n ↦ x_n` of `x_0 = x₀`, `x_{n+1} = A x_n + w`. -/
def affineOrbit (A : H →L[ℂ] H) (x₀ w : H) : ℕ → H := Nat.rec x₀ fun _ x ↦ A x + w

theorem affineOrbit_def (A : H →L[ℂ] H) (x₀ w : H) :
    affineOrbit A x₀ w = Nat.rec x₀ fun _ x ↦ A x + w := by rfl
@[simp, grind =] theorem affineOrbit_zero (A : H →L[ℂ] H) (x₀ w : H) :
    affineOrbit A x₀ w 0 = x₀ := by rfl
@[simp, grind =] theorem affineOrbit_succ (A : H →L[ℂ] H) (x₀ w : H) (n : ℕ) :
    affineOrbit A x₀ w (n + 1) = A (affineOrbit A x₀ w n) + w := by rfl
theorem affineOrbit_one (A : H →L[ℂ] H) (x₀ w : H) : affineOrbit A x₀ w 1 = A x₀ + w := by rfl

/-- Closed-form variation-of-constants identity
`affineOrbit A x₀ w n = (A ^ n) x₀ + ∑ k ∈ Finset.range n, (A ^ k) w`. -/
theorem affineOrbit_eq_pow_add_geom_sum (A : H →L[ℂ] H) (x₀ w : H) (n : ℕ) :
    affineOrbit A x₀ w n = (A ^ n) x₀ + ∑ k ∈ Finset.range n, (A ^ k) w := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [affineOrbit_succ, ih, map_add, map_sum, Finset.sum_range_succ']
    have hpow : A ((A ^ n) x₀) = (A ^ (n + 1)) x₀ := by rw [pow_succ']; rfl
    have hsum : ∑ k ∈ Finset.range n, A ((A ^ k) w) = ∑ k ∈ Finset.range n, (A ^ (k + 1)) w :=
      Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ']; rfl
    rw [hpow, hsum, pow_zero, one_apply_eq_self, add_assoc]

/-- The `n`-th affine state `(x₀, w) ↦ affineOrbit A x₀ w n` as a continuous linear map. -/
def affineOrbitCLM (A : H →L[ℂ] H) (n : ℕ) : H × H →L[ℂ] H :=
  (A ^ n).comp (ContinuousLinearMap.fst ℂ H H) +
    (∑ k ∈ Finset.range n, A ^ k).comp (ContinuousLinearMap.snd ℂ H H)

theorem affineOrbitCLM_def (A : H →L[ℂ] H) (n : ℕ) :
    affineOrbitCLM A n = (A ^ n).comp (ContinuousLinearMap.fst ℂ H H) +
      (∑ k ∈ Finset.range n, A ^ k).comp (ContinuousLinearMap.snd ℂ H H) := by rfl
@[simp, grind =] theorem affineOrbitCLM_apply (A : H →L[ℂ] H) (n : ℕ) (p : H × H) :
    affineOrbitCLM A n p = affineOrbit A p.1 p.2 n := by
  rw [affineOrbitCLM_def, affineOrbit_eq_pow_add_geom_sum]; simp

/-- Fixed-point stationarity: if `A x₀ + w = x₀`, then `affineOrbit A x₀ w n = x₀`. -/
theorem affineOrbit_eq_const_of_fixed {A : H →L[ℂ] H} {x₀ w : H} (h : A x₀ + w = x₀) (n : ℕ) :
    affineOrbit A x₀ w n = x₀ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [affineOrbit_succ, ih, h]

/-- Choosing `w = (1 - A) x₀` yields the stationary trajectory `affineOrbit A x₀ ((1 - A) x₀) n =
x₀` for every `n : ℕ`. -/
theorem affineOrbit_one_sub_apply (A : H →L[ℂ] H) (x₀ : H) (n : ℕ) :
    affineOrbit A x₀ ((1 - A) x₀) n = x₀ := affineOrbit_eq_const_of_fixed (by simp) n

/-- If `(1 : ℂ) ∉ spectrum ℂ A`, then `1 - A` is a unit in `H →L[ℂ] H`. -/
theorem isUnit_one_sub_of_one_notMem_spectrum {A : H →L[ℂ] H}
    (hspec : (1 : ℂ) ∉ spectrum ℂ A) : IsUnit (1 - A) := by
  simpa using spectrum.notMem_iff.mp hspec

/-- Stationary trajectory at `Ring.inverse (1 - A) w` when `(1 : ℂ) ∉ spectrum ℂ A`. -/
theorem affineOrbit_inverse_one_sub {A : H →L[ℂ] H} (hspec : (1 : ℂ) ∉ spectrum ℂ A) (w : H)
    (n : ℕ) : affineOrbit A (Ring.inverse (1 - A) w) w n = Ring.inverse (1 - A) w := by
  have hu := isUnit_one_sub_of_one_notMem_spectrum hspec
  have hmul : ((1 - A) * Ring.inverse (1 - A)) w = w := by
    rw [Ring.mul_inverse_cancel _ hu, one_apply_eq_self]
  refine affineOrbit_eq_const_of_fixed ?_ n
  have hsub : Ring.inverse (1 - A) w - A (Ring.inverse (1 - A) w) = w := by
    simpa [mul_apply_eq_comp, sub_apply] using hmul
  nth_rw 2 [← hsub]; abel

/-- Deviation from the stationary point `Ring.inverse (1 - A) w` evolves as `(A ^ n) (x₀ - s)` when
`(1 : ℂ) ∉ spectrum ℂ A`. -/
theorem affineOrbit_sub_inverse_one_sub {A : H →L[ℂ] H} (hspec : (1 : ℂ) ∉ spectrum ℂ A)
    (x₀ w : H) (n : ℕ) :
    affineOrbit A x₀ w n - Ring.inverse (1 - A) w = (A ^ n) (x₀ - Ring.inverse (1 - A) w) := by
  set s := Ring.inverse (1 - A) w
  have hs : A s + w = s := by
    simpa only [affineOrbit_one] using affineOrbit_inverse_one_sub hspec w 1
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : A (affineOrbit A x₀ w n) + w - s = A (affineOrbit A x₀ w n - s) := by
      nth_rw 1 [← hs]; rw [map_sub]; abel
    rw [affineOrbit_succ, hstep, ih, pow_succ']; rfl

end AffineOrbit

section AdjointResolvent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- If `(1 : ℂ) ∉ spectrum ℂ A` on a complete Hilbert space `H`, then `1 - A.adjoint` is a unit. -/
theorem isUnit_one_sub_adjoint_of_one_notMem_spectrum {A : H →L[ℂ] H}
    (hspec : (1 : ℂ) ∉ spectrum ℂ A) : IsUnit (1 - A.adjoint) := by
  simpa [ContinuousLinearMap.star_eq_adjoint] using
    (isUnit_one_sub_of_one_notMem_spectrum hspec).star

/-- Adjoint of the resolvent at `1`: `(Ring.inverse (1 - A)).adjoint = Ring.inverse (1 - A.adjoint)`
when `(1 : ℂ) ∉ spectrum ℂ A`. -/
theorem adjoint_inverse_one_sub {A : H →L[ℂ] H} (hspec : (1 : ℂ) ∉ spectrum ℂ A) :
    (Ring.inverse (1 - A)).adjoint = Ring.inverse (1 - A.adjoint) := by
  have hu := isUnit_one_sub_of_one_notMem_spectrum hspec
  have hua := isUnit_one_sub_adjoint_of_one_notMem_spectrum hspec
  have hmul : (1 - A.adjoint) * (Ring.inverse (1 - A)).adjoint = 1 := by
    have h1 : star (Ring.inverse (1 - A) * (1 - A)) = (1 : H →L[ℂ] H) := by
      rw [Ring.inverse_mul_cancel _ hu, star_one]
    simpa [star_mul, ContinuousLinearMap.star_eq_adjoint] using h1
  calc (Ring.inverse (1 - A)).adjoint
      = Ring.inverse (1 - A.adjoint) * ((1 - A.adjoint) * (Ring.inverse (1 - A)).adjoint) := by
        rw [← mul_assoc, Ring.inverse_mul_cancel _ hua, one_mul]
    _ = Ring.inverse (1 - A.adjoint) := by rw [hmul, mul_one]

end AdjointResolvent

/-! ### 2. Finite-time measurement space `ℓ²(ℕ, ℂ) →L[ℂ] EuclideanSpace ℂ (Fin N)` -/

section FiniteMeasurementSpace

/-- Canonical `(n, j)` matrix entry `D (lp.single 2 j 1) n` of
`D : ℓ²(ℕ, ℂ) →L[ℂ] EuclideanSpace ℂ (Fin N)`. -/
def finiteMatrixEntry {N : ℕ} (D : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] EuclideanSpace ℂ (Fin N))
    (n : Fin N) (j : ℕ) : ℂ := D (lp.single 2 j 1) n

theorem finiteMatrixEntry_def {N : ℕ} (D : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] EuclideanSpace ℂ (Fin N))
    (n : Fin N) (j : ℕ) : finiteMatrixEntry D n j = D (lp.single 2 j 1) n := by rfl
@[simp, grind =] theorem finiteMatrixEntry_apply {N : ℕ}
    (D : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] EuclideanSpace ℂ (Fin N)) (n : Fin N) (j : ℕ) :
    finiteMatrixEntry D n j = D (lp.single 2 j 1) n := by rfl

/-- Coordinatewise `HasSum` expansion `(D x) n = ∑' j, finiteMatrixEntry D n j * x j`. -/
theorem hasSum_finiteMatrixEntry_mul {N : ℕ}
    (D : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] EuclideanSpace ℂ (Fin N))
    (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : Fin N) :
    HasSum (fun j ↦ finiteMatrixEntry D n j * x j) (D x n) := by
  let φ : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] ℂ := (EuclideanSpace.proj (𝕜 := ℂ) n).comp D
  have hs := φ.hasSum (lp.hasSum_single (E := fun _ : ℕ ↦ ℂ) (p := 2) (by norm_num) x)
  have hterm : ∀ j : ℕ, φ (lp.single 2 j (x j)) = finiteMatrixEntry D n j * x j := fun j ↦ by
    have hsingle : lp.single 2 j (x j) = x j • (lp.single 2 j (1 : ℂ) : lp (fun _ : ℕ ↦ ℂ) 2) := by
      ext k; simp [lp.single_apply, Pi.single_apply]
    rw [hsingle, map_smul, smul_eq_mul, mul_comm]; rfl
  simp_rw [hterm] at hs; exact hs

/-- Coordinatewise series formula `∑' j, finiteMatrixEntry D n j * x j = D x n`. -/
theorem tsum_finiteMatrixEntry_mul {N : ℕ}
    (D : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] EuclideanSpace ℂ (Fin N))
    (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : Fin N) :
    (∑' j : ℕ, finiteMatrixEntry D n j * x j) = D x n :=
  (hasSum_finiteMatrixEntry_mul D x n).tsum_eq

/-- Extensionality of `D : ℓ²(ℕ, ℂ) →L[ℂ] EuclideanSpace ℂ (Fin N)` by canonical matrix entries. -/
theorem eq_of_finiteMatrixEntry_eq {N : ℕ}
    {D₁ D₂ : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] EuclideanSpace ℂ (Fin N)}
    (h : ∀ (n : Fin N) (j : ℕ), finiteMatrixEntry D₁ n j = finiteMatrixEntry D₂ n j) :
    D₁ = D₂ := by
  ext x n
  rw [← tsum_finiteMatrixEntry_mul D₁ x n, ← tsum_finiteMatrixEntry_mul D₂ x n]; simp_rw [h]

private def rieszFiniteRowDual {N : ℕ} (D : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] EuclideanSpace ℂ (Fin N))
    (n : Fin N) : lp (fun _ : ℕ ↦ ℂ) 2 :=
  (InnerProductSpace.toDual ℂ (lp (fun _ : ℕ ↦ ℂ) 2)).symm ((EuclideanSpace.proj (𝕜 := ℂ) n).comp D)

private lemma norm_rieszFiniteRowDual_apply {N : ℕ}
    (D : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] EuclideanSpace ℂ (Fin N)) (n : Fin N) (j : ℕ) :
    ‖rieszFiniteRowDual D n j‖ = ‖finiteMatrixEntry D n j‖ := by
  have hc : conj (rieszFiniteRowDual D n j) = finiteMatrixEntry D n j := by
    have h : ⟪rieszFiniteRowDual D n, (lp.single 2 j 1 : lp (fun _ : ℕ ↦ ℂ) 2)⟫_ℂ =
        ((EuclideanSpace.proj (𝕜 := ℂ) n).comp D) (lp.single 2 j 1) :=
      InnerProductSpace.toDual_symm_apply
    rw [lp.inner_single_right, RCLike.inner_apply, one_mul] at h; exact h
  rw [← hc, RCLike.norm_conj]

private lemma norm_rieszFiniteRowDual_le {N : ℕ}
    (D : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] EuclideanSpace ℂ (Fin N)) (n : Fin N) :
    ‖rieszFiniteRowDual D n‖ ≤ ‖D‖ := by
  rw [rieszFiniteRowDual, LinearIsometryEquiv.norm_map]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg D) fun x ↦ ?_
  have hsq : ‖D x n‖ ^ 2 ≤ ‖D x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.single_le_sum (f := fun i : Fin N ↦ ‖D x i‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ n)
  exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq).trans (D.le_opNorm x)

/-- Every row `j ↦ finiteMatrixEntry D n j` of `D` belongs to `ℓ²(ℕ, ℂ)`. -/
theorem memℓp_finiteMatrixEntry {N : ℕ}
    (D : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] EuclideanSpace ℂ (Fin N)) (n : Fin N) :
    Memℓp (finiteMatrixEntry D n) 2 := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hsum : Summable (fun j ↦ ‖rieszFiniteRowDual D n j‖ ^ (2 : ℝ)) := by
    simpa [h2] using (lp.memℓp (rieszFiniteRowDual D n)).summable (by rw [h2]; positivity)
  refine memℓp_gen ?_; rw [h2]; simp_rw [← norm_rieszFiniteRowDual_apply]; exact hsum

/-- The `n`-th row of `D : ℓ²(ℕ, ℂ) →L[ℂ] EuclideanSpace ℂ (Fin N)` as an element of `ℓ²(ℕ, ℂ)`. -/
def finiteMatrixRow {N : ℕ} (D : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] EuclideanSpace ℂ (Fin N))
    (n : Fin N) : lp (fun _ : ℕ ↦ ℂ) 2 := ⟨finiteMatrixEntry D n, memℓp_finiteMatrixEntry D n⟩

theorem finiteMatrixRow_def {N : ℕ} (D : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] EuclideanSpace ℂ (Fin N))
    (n : Fin N) :
    finiteMatrixRow D n = ⟨finiteMatrixEntry D n, memℓp_finiteMatrixEntry D n⟩ := by rfl
@[simp, grind =] theorem finiteMatrixRow_apply {N : ℕ}
    (D : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] EuclideanSpace ℂ (Fin N)) (n : Fin N) (j : ℕ) :
    finiteMatrixRow D n j = finiteMatrixEntry D n j := by rfl
@[simp] theorem finiteMatrixRow_zero {N : ℕ} (n : Fin N) :
    finiteMatrixRow (0 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] EuclideanSpace ℂ (Fin N)) n = 0 := by
  ext j; simp
@[simp] theorem finiteMatrixRow_add {N : ℕ}
    (D₁ D₂ : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] EuclideanSpace ℂ (Fin N)) (n : Fin N) :
    finiteMatrixRow (D₁ + D₂) n = finiteMatrixRow D₁ n + finiteMatrixRow D₂ n := by ext j; simp
@[simp] theorem finiteMatrixRow_sub {N : ℕ}
    (D₁ D₂ : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] EuclideanSpace ℂ (Fin N)) (n : Fin N) :
    finiteMatrixRow (D₁ - D₂) n = finiteMatrixRow D₁ n - finiteMatrixRow D₂ n := by ext j; simp
@[simp] theorem finiteMatrixRow_smul {N : ℕ} (c : ℂ)
    (D : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] EuclideanSpace ℂ (Fin N)) (n : Fin N) :
    finiteMatrixRow (c • D) n = c • finiteMatrixRow D n := by ext j; simp

/-- Squared `ℓ²` norm of the `n`-th row `finiteMatrixRow D n`. -/
theorem norm_finiteMatrixRow_sq {N : ℕ}
    (D : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] EuclideanSpace ℂ (Fin N)) (n : Fin N) :
    ‖finiteMatrixRow D n‖ ^ 2 = ∑' j : ℕ, ‖finiteMatrixEntry D n j‖ ^ 2 := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have h := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) (finiteMatrixRow D n)
  rw [h2] at h; simpa [Real.rpow_two, finiteMatrixRow_def] using h

private lemma norm_finiteMatrixRow_eq_norm_rieszFiniteRowDual {N : ℕ}
    (D : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] EuclideanSpace ℂ (Fin N)) (n : Fin N) :
    ‖finiteMatrixRow D n‖ = ‖rieszFiniteRowDual D n‖ := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have h := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) (rieszFiniteRowDual D n)
  rw [h2] at h
  have hsq : ‖finiteMatrixRow D n‖ ^ 2 = ‖rieszFiniteRowDual D n‖ ^ 2 := by
    rw [norm_finiteMatrixRow_sq]; simpa [Real.rpow_two, norm_rieszFiniteRowDual_apply] using h.symm
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq

/-- Row norm bound `‖finiteMatrixRow D n‖ ≤ ‖D‖` for every `n : Fin N`. -/
theorem norm_finiteMatrixRow_le {N : ℕ}
    (D : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] EuclideanSpace ℂ (Fin N)) (n : Fin N) :
    ‖finiteMatrixRow D n‖ ≤ ‖D‖ := by
  rw [norm_finiteMatrixRow_eq_norm_rieszFiniteRowDual]; exact norm_rieszFiniteRowDual_le D n

/-- Extraction of the `n`-th row as a continuous linear map. -/
def finiteMatrixRowCLM (N : ℕ) (n : Fin N) :
    (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] EuclideanSpace ℂ (Fin N)) →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun D ↦ finiteMatrixRow D n
      map_add' := fun D₁ D₂ ↦ finiteMatrixRow_add D₁ D₂ n
      map_smul' := fun c D ↦ finiteMatrixRow_smul c D n }
    1 (fun D ↦ by simpa using norm_finiteMatrixRow_le D n)

@[simp, grind =] theorem finiteMatrixRowCLM_apply (N : ℕ) (n : Fin N)
    (D : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] EuclideanSpace ℂ (Fin N)) :
    finiteMatrixRowCLM N n D = finiteMatrixRow D n := by rfl

/-- Squared operator norm bound `‖D‖ ^ 2 ≤ ∑ n : Fin N, ‖finiteMatrixRow D n‖ ^ 2`. -/
theorem norm_sq_le_sum_norm_finiteMatrixRow_sq {N : ℕ}
    (D : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] EuclideanSpace ℂ (Fin N)) :
    ‖D‖ ^ 2 ≤ ∑ n : Fin N, ‖finiteMatrixRow D n‖ ^ 2 := by
  set S := ∑ n : Fin N, ‖finiteMatrixRow D n‖ ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hbound : ‖D‖ ≤ Real.sqrt S := by
    refine ContinuousLinearMap.opNorm_le_bound D (Real.sqrt_nonneg S) fun x ↦ ?_
    have hsq : ‖D x‖ ^ 2 ≤ (Real.sqrt S * ‖x‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt hS_nn, Finset.sum_mul]
      refine Finset.sum_le_sum fun n _ ↦ ?_
      have heval : ‖D x n‖ ≤ ‖finiteMatrixRow D n‖ * ‖x‖ := by
        rw [norm_finiteMatrixRow_eq_norm_rieszFiniteRowDual, rieszFiniteRowDual,
          LinearIsometryEquiv.norm_map]
        exact ((EuclideanSpace.proj (𝕜 := ℂ) n).comp D).le_opNorm x
      exact (pow_le_pow_left₀ (norm_nonneg _) heval 2).trans_eq (mul_pow _ _ 2)
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  exact (pow_le_pow_left₀ (norm_nonneg _) hbound 2).trans_eq (Real.sq_sqrt hS_nn)

private lemma sum_sq_le_sq_sum_of_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) : (∑ i ∈ s, f i ^ 2) ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha_nn : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs_nn : 0 ≤ ∑ i ∈ s, f i :=
      Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    nlinarith [ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Operator norm bound `‖D‖ ≤ ∑ n : Fin N, ‖finiteMatrixRow D n‖`. -/
theorem norm_le_sum_norm_finiteMatrixRow {N : ℕ}
    (D : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] EuclideanSpace ℂ (Fin N)) :
    ‖D‖ ≤ ∑ n : Fin N, ‖finiteMatrixRow D n‖ := by
  have hsq := (norm_sq_le_sum_norm_finiteMatrixRow_sq D).trans
    (sum_sq_le_sq_sum_of_nonneg Finset.univ fun _ _ ↦ norm_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).mp hsq

/-- Reverse norm-equivalence bound `∑ n : Fin N, ‖finiteMatrixRow D n‖ ≤ N * ‖D‖`. -/
theorem sum_norm_finiteMatrixRow_le {N : ℕ}
    (D : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] EuclideanSpace ℂ (Fin N)) :
    (∑ n : Fin N, ‖finiteMatrixRow D n‖) ≤ N * ‖D‖ := by
  simpa using Finset.sum_le_sum fun n (_ : n ∈ Finset.univ) ↦ norm_finiteMatrixRow_le D n

private def conjSeqLpTwo (v : lp (fun _ : ℕ ↦ ℂ) 2) : lp (fun _ : ℕ ↦ ℂ) 2 :=
  ⟨fun j ↦ conj (v j), by
    have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
    refine memℓp_gen ?_; simpa [h2] using (lp.memℓp v).summable (by rw [h2]; positivity)⟩

/-- Bounded linear operator `ℓ²(ℕ, ℂ) →L[ℂ] EuclideanSpace ℂ (Fin N)` assembled from an `N`-tuple
of rows `r : Fin N → ℓ²(ℕ, ℂ)`. -/
def ofFiniteL2Rows {N : ℕ} (r : Fin N → lp (fun _ : ℕ ↦ ℂ) 2) :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] EuclideanSpace ℂ (Fin N) :=
  (EuclideanSpace.equiv (Fin N) ℂ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun n ↦ innerSL ℂ (conjSeqLpTwo (r n)))

/-- Coordinate evaluation `(ofFiniteL2Rows r x) n = ∑' j, r n j * x j`. -/
theorem ofFiniteL2Rows_apply {N : ℕ} (r : Fin N → lp (fun _ : ℕ ↦ ℂ) 2)
    (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : Fin N) :
    ofFiniteL2Rows r x n = ∑' j : ℕ, r n j * x j := by
  change ⟪conjSeqLpTwo (r n), x⟫_ℂ = _
  rw [lp.inner_eq_tsum]; exact tsum_congr fun j ↦ by simp [conjSeqLpTwo, mul_comm]

@[simp, grind =] theorem ofFiniteL2Rows_single_apply {N : ℕ} (r : Fin N → lp (fun _ : ℕ ↦ ℂ) 2)
    (j : ℕ) (a : ℂ) (n : Fin N) : (ofFiniteL2Rows r (lp.single 2 j a)).ofLp n = r n j * a := by
  change ⟪conjSeqLpTwo (r n), lp.single 2 j a⟫_ℂ = r n j * a
  rw [lp.inner_single_right]; simp [conjSeqLpTwo, mul_comm]
@[simp, grind =] theorem finiteMatrixEntry_ofFiniteL2Rows {N : ℕ}
    (r : Fin N → lp (fun _ : ℕ ↦ ℂ) 2) (n : Fin N) :
    finiteMatrixEntry (ofFiniteL2Rows r) n = r n := by ext j; simp
@[simp, grind =] theorem finiteMatrixRow_ofFiniteL2Rows {N : ℕ}
    (r : Fin N → lp (fun _ : ℕ ↦ ℂ) 2) (n : Fin N) :
    finiteMatrixRow (ofFiniteL2Rows r) n = r n := by ext j; simp
@[simp] theorem ofFiniteL2Rows_finiteMatrixRow {N : ℕ}
    (D : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] EuclideanSpace ℂ (Fin N)) :
    ofFiniteL2Rows (finiteMatrixRow D) = D := eq_of_finiteMatrixEntry_eq fun n j ↦ by simp

/-- Topological linear isomorphism `(ℓ²(ℕ, ℂ) →L[ℂ] EuclideanSpace ℂ (Fin N)) ≃L[ℂ]
(Fin N → ℓ²(ℕ, ℂ))` identifying a finite-horizon operator with its tuple of `ℓ²` rows. -/
def finiteRowEquiv (N : ℕ) :
    (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] EuclideanSpace ℂ (Fin N)) ≃L[ℂ] (Fin N → lp (fun _ : ℕ ↦ ℂ) 2) :=
  ContinuousLinearEquiv.equivOfInverse
    (ContinuousLinearMap.pi (finiteMatrixRowCLM N))
    (LinearMap.mkContinuous
      { toFun := ofFiniteL2Rows
        map_add' := fun r₁ r₂ ↦ eq_of_finiteMatrixEntry_eq fun n j ↦ by simp
        map_smul' := fun c r ↦ eq_of_finiteMatrixEntry_eq fun n j ↦ by simp }
      N (fun r ↦ by
        calc ‖ofFiniteL2Rows r‖
            ≤ ∑ n : Fin N, ‖finiteMatrixRow (ofFiniteL2Rows r) n‖ :=
              norm_le_sum_norm_finiteMatrixRow _
          _ = ∑ n : Fin N, ‖r n‖ := by simp
          _ ≤ N * ‖r‖ := by simpa using Finset.sum_le_sum fun n (_ : n ∈ Finset.univ) ↦
              norm_le_pi_norm r n))
    (fun D ↦ ofFiniteL2Rows_finiteMatrixRow D) (fun r ↦ by ext n j; simp)

@[simp, grind =] theorem finiteRowEquiv_apply (N : ℕ)
    (D : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] EuclideanSpace ℂ (Fin N)) (n : Fin N) :
    finiteRowEquiv N D n = finiteMatrixRow D n := by rfl
@[simp, grind =] theorem finiteRowEquiv_symm_apply (N : ℕ) (r : Fin N → lp (fun _ : ℕ ↦ ℂ) 2) :
    (finiteRowEquiv N).symm r = ofFiniteL2Rows r := by rfl

end FiniteMeasurementSpace

section FiniteDataOperator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Bounded linear finite-time measurement operator
`H × H →L[ℂ] (ℓ²(ℕ, ℂ) →L[ℂ] EuclideanSpace ℂ (Fin N))` with `(n, j)` entry
`⟪g j, affineOrbit A x₀ w n⟫_ℂ`. -/
def finiteDataCLM (A : H →L[ℂ] H) {g : ℕ → H} {B : ℝ} (hg : IsBesselFamily ℂ g B) (N : ℕ) :
    H × H →L[ℂ] (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] EuclideanSpace ℂ (Fin N)) :=
  (finiteRowEquiv N).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun n : Fin N ↦ hg.analysisCLM.comp (affineOrbitCLM A n))

theorem finiteDataCLM_def (A : H →L[ℂ] H) {g : ℕ → H} {B : ℝ} (hg : IsBesselFamily ℂ g B)
    (N : ℕ) : finiteDataCLM A hg N = (finiteRowEquiv N).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun n : Fin N ↦ hg.analysisCLM.comp (affineOrbitCLM A n)) := by rfl
@[simp, grind =] theorem finiteDataCLM_single_apply (A : H →L[ℂ] H) {g : ℕ → H} {B : ℝ}
    (hg : IsBesselFamily ℂ g B) (N : ℕ) (p : H × H) (j : ℕ) (a : ℂ) (n : Fin N) :
    (finiteDataCLM A hg N p (lp.single 2 j a)).ofLp n = ⟪g j, affineOrbit A p.1 p.2 n⟫_ℂ * a := by
  simp [finiteDataCLM_def]
@[simp, grind =] theorem finiteMatrixRow_finiteDataCLM (A : H →L[ℂ] H) {g : ℕ → H} {B : ℝ}
    (hg : IsBesselFamily ℂ g B) (N : ℕ) (p : H × H) (n : Fin N) :
    finiteMatrixRow (finiteDataCLM A hg N p) n = hg.analysisCLM (affineOrbit A p.1 p.2 n) := by
  simp [finiteDataCLM_def]
@[simp, grind =] theorem finiteMatrixEntry_finiteDataCLM (A : H →L[ℂ] H) {g : ℕ → H} {B : ℝ}
    (hg : IsBesselFamily ℂ g B) (N : ℕ) (p : H × H) (n : Fin N) :
    finiteMatrixEntry (finiteDataCLM A hg N p) n = hg.analysisCLM (affineOrbit A p.1 p.2 n) := by
  ext j; simp
theorem finiteMatrixEntry_finiteDataCLM_apply (A : H →L[ℂ] H) {g : ℕ → H} {B : ℝ}
    (hg : IsBesselFamily ℂ g B) (N : ℕ) (p : H × H) (n : Fin N) (j : ℕ) :
    finiteMatrixEntry (finiteDataCLM A hg N p) n j = ⟪g j, affineOrbit A p.1 p.2 n⟫_ℂ := by simp

/-- Independence of `finiteDataCLM A hg N` from the chosen Bessel bound `B`. -/
theorem finiteDataCLM_eq_of_isBesselFamily (A : H →L[ℂ] H) {g : ℕ → H} {B₁ B₂ : ℝ}
    (hg₁ : IsBesselFamily ℂ g B₁) (hg₂ : IsBesselFamily ℂ g B₂) (N : ℕ) :
    finiteDataCLM A hg₁ N = finiteDataCLM A hg₂ N :=
  ContinuousLinearMap.ext fun p ↦ eq_of_finiteMatrixEntry_eq fun n j ↦ by simp

/-- Existence and uniqueness of the bounded linear operator representing the finite-time
measurement matrix `[⟪g j, affineOrbit A x₀ w n⟫_ℂ]_{n ∈ Fin N, j ∈ ℕ}` of a Bessel family `g`. -/
theorem existsUnique_finiteDataOp (A : H →L[ℂ] H) {g : ℕ → H} {B : ℝ}
    (hg : IsBesselFamily ℂ g B) (N : ℕ) (x₀ w : H) :
    ∃! D : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] EuclideanSpace ℂ (Fin N),
      ∀ (n : Fin N) (j : ℕ), finiteMatrixEntry D n j = ⟪g j, affineOrbit A x₀ w n⟫_ℂ :=
  ⟨finiteDataCLM A hg N (x₀, w), fun n j ↦ by simp,
    fun D hD ↦ eq_of_finiteMatrixEntry_eq fun n j ↦ (hD n j).trans (by simp)⟩

/-- Optimal-Bessel Hilbert–Schmidt bound on the finite-time measurement matrix. -/
theorem sum_tsum_finiteDataCLM_sq_le (A : H →L[ℂ] H) {g : ℕ → H} {B : ℝ}
    (hg : IsBesselFamily ℂ g B) (N : ℕ) (x₀ w : H) :
    (∑ n : Fin N, ∑' j : ℕ, ‖finiteMatrixEntry (finiteDataCLM A hg N (x₀, w)) n j‖ ^ 2) ≤
      optimalBesselBound g * ∑ n : Fin N, ‖affineOrbit A x₀ w n‖ ^ 2 := by
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun n _ ↦ ?_
  simp only [finiteMatrixEntry_finiteDataCLM_apply]
  exact (isBesselFamily_optimalBesselBound hg).tsum_le (affineOrbit A x₀ w n)

end FiniteDataOperator

/-! ### 3. Closed range of the finite-time data operator for Hilbert frames -/

section ClosedRange

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- When `g : ℕ → H` is a Hilbert frame on a complete Hilbert space `H`, the range of
`finiteDataCLM A hf.isBesselFamily N` is closed for every horizon `N : ℕ`. -/
theorem isClosed_range_finiteDataCLM (A : H →L[ℂ] H) {g : ℕ → H} {c C : ℝ}
    (hf : IsHilbertFrame ℂ g c C) (N : ℕ) :
    IsClosed (Set.range (finiteDataCLM A hf.isBesselFamily N)) := by
  refine IsSeqClosed.isClosed fun u D hu hD ↦ ?_
  choose p hp using (hu : ∀ k, ∃ p : H × H, finiteDataCLM A hf.isBesselFamily N p = u k)
  let T := hf.isBesselFamily.analysisCLM
  let L := hf.isHilbertFrame_dualFamily.isBesselFamily.synthesisCLM
  have hLT : ∀ x : H, L (T x) = x := hf.dualFamily_synthesisCLM_analysisCLM
  match N with
  | 0 => exact ⟨(0, 0), by ext v i; exact Fin.elim0 i⟩
  | 1 =>
    let i₀ : Fin 1 := ⟨0, Nat.zero_lt_one⟩
    have hrow0 : Tendsto (fun k ↦ T (p k).1) atTop (𝓝 (finiteMatrixRow D i₀)) :=
      (((finiteMatrixRowCLM 1 i₀).continuous.tendsto D).comp hD).congr'
        (Eventually.of_forall fun k ↦ by simp [← hp k, T, i₀])
    let x₀ : H := L (finiteMatrixRow D i₀)
    have hx₀ : Tendsto (fun k ↦ (p k).1) atTop (𝓝 x₀) := by
      simpa [Function.comp_def, hLT, x₀] using (L.continuous.tendsto _).comp hrow0
    have hr0 : T x₀ = finiteMatrixRow D i₀ :=
      tendsto_nhds_unique ((T.continuous.tendsto x₀).comp hx₀) hrow0
    refine ⟨(x₀, 0), eq_of_finiteMatrixEntry_eq fun n j ↦ ?_⟩
    have hn : n = i₀ := Subsingleton.elim n i₀; subst hn
    simpa [T, i₀] using congrArg (fun v : lp (fun _ : ℕ ↦ ℂ) 2 ↦ v j) hr0
  | m + 2 =>
    let i₀ : Fin (m + 2) := ⟨0, by omega⟩; let i₁ : Fin (m + 2) := ⟨1, by omega⟩
    have hrow0 : Tendsto (fun k ↦ T (p k).1) atTop (𝓝 (finiteMatrixRow D i₀)) :=
      (((finiteMatrixRowCLM (m + 2) i₀).continuous.tendsto D).comp hD).congr'
        (Eventually.of_forall fun k ↦ by simp [← hp k, T, i₀])
    let x₀ : H := L (finiteMatrixRow D i₀)
    have hx₀ : Tendsto (fun k ↦ (p k).1) atTop (𝓝 x₀) := by
      simpa [Function.comp_def, hLT, x₀] using (L.continuous.tendsto _).comp hrow0
    have hrow1 : Tendsto (fun k ↦ T (A (p k).1 + (p k).2)) atTop (𝓝 (finiteMatrixRow D i₁)) :=
      (((finiteMatrixRowCLM (m + 2) i₁).continuous.tendsto D).comp hD).congr'
        (Eventually.of_forall fun k ↦ by simp [← hp k, T, i₁])
    have hTA : Tendsto (fun k ↦ T (A (p k).1)) atTop (𝓝 (T (A x₀))) :=
      ((T.comp A).continuous.tendsto x₀).comp hx₀
    have hTw : Tendsto (fun k ↦ T (p k).2) atTop (𝓝 (finiteMatrixRow D i₁ - T (A x₀))) :=
      (hrow1.sub hTA).congr fun k ↦ by rw [map_add, add_sub_cancel_left]
    let w : H := L (finiteMatrixRow D i₁ - T (A x₀))
    have hw : Tendsto (fun k ↦ (p k).2) atTop (𝓝 w) := by
      simpa [Function.comp_def, hLT, w] using (L.continuous.tendsto _).comp hTw
    have hlim : Tendsto (fun k ↦ finiteDataCLM A hf.isBesselFamily (m + 2) (p k)) atTop
        (𝓝 (finiteDataCLM A hf.isBesselFamily (m + 2) (x₀, w))) :=
      ((finiteDataCLM A hf.isBesselFamily (m + 2)).continuous.tendsto (x₀, w)).comp
        (hx₀.prodMk_nhds hw)
    simp_rw [hp] at hlim; exact ⟨(x₀, w), tendsto_nhds_unique hlim hD⟩

end ClosedRange

/-! ### 4. Finite-time stable source recovery, full-space frame iff, and subspace necessity -/

section StableRecoveryDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Stable finite-time recovery of sources `w ∈ W` in `N` steps via a bounded linear operator
`R : (ℓ²(ℕ, ℂ) →L[ℂ] EuclideanSpace ℂ (Fin N)) →L[ℂ] H`. -/
def IsStablyRecoverableFinite (A : H →L[ℂ] H) {g : ℕ → H} {B : ℝ}
    (hg : IsBesselFamily ℂ g B) (W : Submodule ℂ H) (N : ℕ) : Prop :=
  ∃ R : (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] EuclideanSpace ℂ (Fin N)) →L[ℂ] H,
    ∀ x₀ : H, ∀ w ∈ W, R (finiteDataCLM A hg N (x₀, w)) = w

theorem isStablyRecoverableFinite_def (A : H →L[ℂ] H) {g : ℕ → H} {B : ℝ}
    (hg : IsBesselFamily ℂ g B) (W : Submodule ℂ H) (N : ℕ) :
    IsStablyRecoverableFinite A hg W N =
      (∃ R : (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] EuclideanSpace ℂ (Fin N)) →L[ℂ] H,
        ∀ x₀ : H, ∀ w ∈ W, R (finiteDataCLM A hg N (x₀, w)) = w) := by rfl
@[simp, grind =] theorem isStablyRecoverableFinite_iff {A : H →L[ℂ] H} {g : ℕ → H} {B : ℝ}
    {hg : IsBesselFamily ℂ g B} {W : Submodule ℂ H} {N : ℕ} :
    IsStablyRecoverableFinite A hg W N ↔
      ∃ R : (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] EuclideanSpace ℂ (Fin N)) →L[ℂ] H,
        ∀ x₀ : H, ∀ w ∈ W, R (finiteDataCLM A hg N (x₀, w)) = w := by rfl

/-- Independence of `IsStablyRecoverableFinite` from the chosen Bessel bound `B`. -/
theorem isStablyRecoverableFinite_iff_of_isBesselFamily (A : H →L[ℂ] H) {g : ℕ → H} {B₁ B₂ : ℝ}
    (hg₁ : IsBesselFamily ℂ g B₁) (hg₂ : IsBesselFamily ℂ g B₂) (W : Submodule ℂ H) (N : ℕ) :
    IsStablyRecoverableFinite A hg₁ W N ↔ IsStablyRecoverableFinite A hg₂ W N := by
  simp only [isStablyRecoverableFinite_iff, finiteDataCLM_eq_of_isBesselFamily A hg₁ hg₂ N]

/-- Monotonicity of `IsStablyRecoverableFinite` in the time horizon `N ≤ M`. -/
theorem IsStablyRecoverableFinite.mono_time {A : H →L[ℂ] H} {g : ℕ → H} {B : ℝ}
    {hg : IsBesselFamily ℂ g B} {W : Submodule ℂ H} {N M : ℕ}
    (hrec : IsStablyRecoverableFinite A hg W N) (hNM : N ≤ M) :
    IsStablyRecoverableFinite A hg W M := by
  obtain ⟨R, hR⟩ := hrec
  let trunc : (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] EuclideanSpace ℂ (Fin M)) →L[ℂ]
      (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] EuclideanSpace ℂ (Fin N)) :=
    (finiteRowEquiv N).symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.pi fun n : Fin N ↦
        ContinuousLinearMap.proj (Fin.castLE hNM n)).comp (finiteRowEquiv M).toContinuousLinearMap)
  refine ⟨R.comp trunc, fun x₀ w hw ↦ ?_⟩
  have htrunc : trunc (finiteDataCLM A hg M (x₀, w)) = finiteDataCLM A hg N (x₀, w) :=
    eq_of_finiteMatrixEntry_eq fun n j ↦ by simp [trunc]
  rw [ContinuousLinearMap.comp_apply, htrunc, hR x₀ w hw]

/-- Antitonicity of `IsStablyRecoverableFinite` under source-subspace restriction `W₁ ≤ W₂`. -/
theorem IsStablyRecoverableFinite.mono_subspace {A : H →L[ℂ] H} {g : ℕ → H} {B : ℝ}
    {hg : IsBesselFamily ℂ g B} {W₁ W₂ : Submodule ℂ H} {N : ℕ}
    (hrec : IsStablyRecoverableFinite A hg W₂ N) (hW : W₁ ≤ W₂) :
    IsStablyRecoverableFinite A hg W₁ N := by
  obtain ⟨R, hR⟩ := hrec; exact ⟨R, fun x₀ w hw ↦ hR x₀ w (hW hw)⟩

/-- On a nontrivial source subspace `W`, `N = 1` never suffices for source recovery. -/
theorem not_isStablyRecoverableFinite_one_of_nontrivial (A : H →L[ℂ] H) {g : ℕ → H} {B : ℝ}
    (hg : IsBesselFamily ℂ g B) (W : Submodule ℂ H) [Nontrivial W] :
    ¬ IsStablyRecoverableFinite A hg W 1 := by
  rintro ⟨R, hR⟩; obtain ⟨w, hw⟩ := exists_ne (0 : W)
  have hzero : finiteDataCLM A hg 1 (0, (w : H)) = 0 :=
    eq_of_finiteMatrixEntry_eq fun n j ↦ by
      have hn : n = 0 := Subsingleton.elim n 0; subst hn; simp
  have h := hR 0 (w : H) w.2; rw [hzero, map_zero, eq_comm] at h; exact hw (Subtype.ext h)

/-- Equivalence between `IsHilbertFrame` on `↥W` for `j ↦ W.orthogonalProjectionOnto (v j)` and the
`W.starProjection` frame inequalities quantified over `w ∈ W` in `H`. -/
theorem isHilbertFrame_orthogonalProjectionOnto_iff_starProjection {ι : Type*}
    (W : Submodule ℂ H) [W.HasOrthogonalProjection] (v : ι → H) (c C : ℝ) :
    IsHilbertFrame ℂ (fun j ↦ W.orthogonalProjectionOnto (v j)) c C ↔
      0 < c ∧ c ≤ C ∧ ∀ w ∈ W,
        Summable (fun j ↦ ‖⟪W.starProjection (v j), w⟫_ℂ‖ ^ 2) ∧
          c * ‖w‖ ^ 2 ≤ (∑' j, ‖⟪W.starProjection (v j), w⟫_ℂ‖ ^ 2) ∧
          (∑' j, ‖⟪W.starProjection (v j), w⟫_ℂ‖ ^ 2) ≤ C * ‖w‖ ^ 2 := by
  rw [isHilbertFrame_iff]
  have hproj : ∀ (u : W) (j : ι),
      ⟪W.orthogonalProjectionOnto (v j), u⟫_ℂ = ⟪W.starProjection (v j), (u : H)⟫_ℂ := fun u j ↦ by
    rw [Submodule.coe_inner, Submodule.coe_orthogonalProjectionOnto_apply]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h w hw ↦ ?_, fun h u ↦ ?_⟩
  · have hu := h ⟨w, hw⟩; simp_rw [hproj ⟨w, hw⟩] at hu; exact hu
  · have hu := h u.1 u.2; simp_rw [← hproj u] at hu; exact hu

end StableRecoveryDefs

section MainFiniteTheorems

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Explicit two-step bounded linear source reconstruction operator
`D ↦ T_{\tilde{g}}^* (r_1 - T_g (A (T_{\tilde{g}}^* r_0)))` for a Hilbert frame `g`. -/
def twoStepReconCLM (A : H →L[ℂ] H) {g : ℕ → H} {c C : ℝ} (hf : IsHilbertFrame ℂ g c C) :
    (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] EuclideanSpace ℂ (Fin 2)) →L[ℂ] H :=
  let dual := hf.isHilbertFrame_dualFamily.isBesselFamily
  dual.synthesisCLM.comp (finiteMatrixRowCLM 2 1 -
    hf.isBesselFamily.analysisCLM.comp (A.comp (dual.synthesisCLM.comp (finiteMatrixRowCLM 2 0))))

theorem twoStepReconCLM_def (A : H →L[ℂ] H) {g : ℕ → H} {c C : ℝ} (hf : IsHilbertFrame ℂ g c C) :
    twoStepReconCLM A hf = hf.isHilbertFrame_dualFamily.isBesselFamily.synthesisCLM.comp
      (finiteMatrixRowCLM 2 1 - hf.isBesselFamily.analysisCLM.comp
        (A.comp (hf.isHilbertFrame_dualFamily.isBesselFamily.synthesisCLM.comp
          (finiteMatrixRowCLM 2 0)))) := by rfl
@[simp, grind =] theorem twoStepReconCLM_apply (A : H →L[ℂ] H) {g : ℕ → H} {c C : ℝ}
    (hf : IsHilbertFrame ℂ g c C) (D : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] EuclideanSpace ℂ (Fin 2)) :
    twoStepReconCLM A hf D = hf.isHilbertFrame_dualFamily.isBesselFamily.synthesisCLM
      (finiteMatrixRow D 1 - hf.isBesselFamily.analysisCLM
        (A (hf.isHilbertFrame_dualFamily.isBesselFamily.synthesisCLM (finiteMatrixRow D 0)))) := by
  rfl

/-- Exact two-step reconstruction identity
`twoStepReconCLM A hf (finiteDataCLM A hf.isBesselFamily 2 (x₀, w)) = w`. -/
theorem twoStepReconCLM_finiteDataCLM (A : H →L[ℂ] H) {g : ℕ → H} {c C : ℝ}
    (hf : IsHilbertFrame ℂ g c C) (x₀ w : H) :
    twoStepReconCLM A hf (finiteDataCLM A hf.isBesselFamily 2 (x₀, w)) = w := by simp

private lemma dualFamily_dualFamily_eq {g : ℕ → H} {c C : ℝ} (hf : IsHilbertFrame ℂ g c C) :
    hf.isHilbertFrame_dualFamily.dualFamily = g := by
  ext j; have hframe := hf.frameCLM_dualFamily
  have happ : hf.isHilbertFrame_dualFamily.frameEquiv (g j) = hf.frameEquiv.symm (g j) := by
    rw [IsHilbertFrame.frameEquiv_apply, hframe]; rfl
  calc hf.isHilbertFrame_dualFamily.dualFamily j
      = hf.isHilbertFrame_dualFamily.frameEquiv.symm (hf.frameEquiv.symm (g j)) := by
          rw [IsHilbertFrame.dualFamily_apply, IsHilbertFrame.dualFamily_apply]
    _ = hf.isHilbertFrame_dualFamily.frameEquiv.symm
          (hf.isHilbertFrame_dualFamily.frameEquiv (g j)) := by rw [← happ]
    _ = g j := hf.isHilbertFrame_dualFamily.frameEquiv.symm_apply_apply (g j)

/-- Minimal-norm contraction `‖T_g (T_{\tilde{g}}^* d)‖ ≤ ‖d‖` via
`IsHilbertFrame.norm_dualFamily_analysisCLM_le`. -/
theorem norm_analysisCLM_dualFamily_synthesisCLM_le {g : ℕ → H} {c C : ℝ}
    (hf : IsHilbertFrame ℂ g c C) (d : lp (fun _ : ℕ ↦ ℂ) 2) :
    ‖hf.isBesselFamily.analysisCLM
      (hf.isHilbertFrame_dualFamily.isBesselFamily.synthesisCLM d)‖ ≤ ‖d‖ := by
  set u := hf.isHilbertFrame_dualFamily.isBesselFamily.synthesisCLM d
  have hmin := hf.isHilbertFrame_dualFamily.norm_dualFamily_analysisCLM_le (x := u) (c := d) rfl
  have heq : hf.isHilbertFrame_dualFamily.isHilbertFrame_dualFamily.isBesselFamily.analysisCLM u =
      hf.isBesselFamily.analysisCLM u := by
    ext j; simp [IsBesselFamily.analysisCLM_apply, dualFamily_dualFamily_eq hf]
  rwa [heq] at hmin

/-- Explicit quadratic stability bound on `twoStepReconCLM A hf` in terms of `(c, C)` and `‖A‖`. -/
theorem norm_twoStepReconCLM_apply_sq_le (A : H →L[ℂ] H) {g : ℕ → H} {c C : ℝ}
    (hf : IsHilbertFrame ℂ g c C) (D : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] EuclideanSpace ℂ (Fin 2)) :
    ‖twoStepReconCLM A hf D‖ ^ 2 ≤ 2 * max c⁻¹ (C / c ^ 2 * ‖A‖ ^ 2) *
      (‖finiteMatrixRow D 1‖ ^ 2 + ‖finiteMatrixRow D 0‖ ^ 2) := by
  obtain ⟨hc_pos, hcC, hframe⟩ := isHilbertFrame_iff.mp hf
  have hC_nn : 0 ≤ C := (hc_pos.trans_le hcC).le
  let dual := hf.isHilbertFrame_dualFamily.isBesselFamily
  let r₀ := finiteMatrixRow D 0; let r₁ := finiteMatrixRow D 1
  let u := dual.synthesisCLM r₀; let v := hf.isBesselFamily.analysisCLM (A u)
  have hsyn_sq : ‖dual.synthesisCLM (r₁ - v)‖ ^ 2 ≤ c⁻¹ * ‖r₁ - v‖ ^ 2 := by
    calc ‖dual.synthesisCLM (r₁ - v)‖ ^ 2
        ≤ (‖dual.synthesisCLM‖ * ‖r₁ - v‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (dual.synthesisCLM.le_opNorm _) 2
      _ ≤ (Real.sqrt c⁻¹ * ‖r₁ - v‖) ^ 2 := by gcongr; exact dual.norm_synthesisCLM_le
      _ = c⁻¹ * ‖r₁ - v‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr hc_pos.le)]
  have hsub_sq : ‖r₁ - v‖ ^ 2 ≤ 2 * (‖r₁‖ ^ 2 + ‖v‖ ^ 2) := by
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le r₁ v) 2, sq_nonneg (‖r₁‖ - ‖v‖)]
  have hu_sq : ‖u‖ ^ 2 ≤ c⁻¹ * ‖r₀‖ ^ 2 := by
    have hlow : c * ‖u‖ ^ 2 ≤ ‖hf.isBesselFamily.analysisCLM u‖ ^ 2 := by
      rw [hf.isBesselFamily.norm_analysisCLM_apply_sq]; exact (hframe u).2.1
    exact (le_inv_mul_iff₀ hc_pos).mpr (hlow.trans
      (pow_le_pow_left₀ (norm_nonneg _) (norm_analysisCLM_dualFamily_synthesisCLM_le hf r₀) 2))
  have hv_sq : ‖v‖ ^ 2 ≤ C / c * ‖A‖ ^ 2 * ‖r₀‖ ^ 2 := by
    calc ‖v‖ ^ 2 ≤ C * ‖A u‖ ^ 2 := by
          rw [hf.isBesselFamily.norm_analysisCLM_apply_sq]; exact (hframe (A u)).2.2
      _ ≤ C * (‖A‖ * ‖u‖) ^ 2 := by gcongr; exact A.le_opNorm u
      _ = C * ‖A‖ ^ 2 * ‖u‖ ^ 2 := by ring
      _ ≤ C * ‖A‖ ^ 2 * (c⁻¹ * ‖r₀‖ ^ 2) := mul_le_mul_of_nonneg_left hu_sq (by positivity)
      _ = C / c * ‖A‖ ^ 2 * ‖r₀‖ ^ 2 := by ring
  set K := max c⁻¹ (C / c ^ 2 * ‖A‖ ^ 2)
  have hK1 : c⁻¹ ≤ K := le_max_left _ _; have hK2 : C / c ^ 2 * ‖A‖ ^ 2 ≤ K := le_max_right _ _
  calc ‖twoStepReconCLM A hf D‖ ^ 2 = ‖dual.synthesisCLM (r₁ - v)‖ ^ 2 := rfl
    _ ≤ c⁻¹ * (2 * (‖r₁‖ ^ 2 + ‖v‖ ^ 2)) :=
        hsyn_sq.trans (mul_le_mul_of_nonneg_left hsub_sq (inv_nonneg.mpr hc_pos.le))
    _ = 2 * (c⁻¹ * ‖r₁‖ ^ 2 + c⁻¹ * ‖v‖ ^ 2) := by ring
    _ ≤ 2 * (c⁻¹ * ‖r₁‖ ^ 2 + c⁻¹ * (C / c * ‖A‖ ^ 2 * ‖r₀‖ ^ 2)) := by gcongr
    _ = 2 * (c⁻¹ * ‖r₁‖ ^ 2 + (C / c ^ 2 * ‖A‖ ^ 2) * ‖r₀‖ ^ 2) := by ring
    _ ≤ 2 * (K * ‖r₁‖ ^ 2 + K * ‖r₀‖ ^ 2) := by gcongr
    _ = 2 * K * (‖r₁‖ ^ 2 + ‖r₀‖ ^ 2) := by ring

/-- **Full-space finite-time source recovery characterization**: for a Bessel sequence `g : ℕ → H`
and dynamic operator `A : H →L[ℂ] H` on a complete Hilbert space `H`, arbitrary sources `w ∈ H`
are stably recoverable in some finite number of iterations `N ≥ 1` if and only if `g` is a Hilbert
frame for `H`. -/
theorem exists_isStablyRecoverableFinite_top_iff_isHilbertFrame (A : H →L[ℂ] H)
    {g : ℕ → H} {B : ℝ} (hg : IsBesselFamily ℂ g B) :
    (∃ N ≥ 1, IsStablyRecoverableFinite A hg ⊤ N) ↔ ∃ c C : ℝ, IsHilbertFrame ℂ g c C := by
  refine ⟨?_, ?_⟩
  · rintro ⟨N, hN, R, hR⟩
    let T := hg.analysisCLM; set M := max ‖R‖ 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    set K := M ^ 2; have hK_pos : 0 < K := sq_pos_of_pos hM_pos
    have hB_nn : 0 ≤ B := hg.nonneg
    have hbase : ∀ x₀ w : H,
        ‖w‖ ^ 2 ≤ K * ∑ n : Fin N, ‖T (affineOrbit A x₀ w n)‖ ^ 2 := fun x₀ w ↦ by
      have hw : ‖w‖ ≤ M * ‖finiteDataCLM A hg N (x₀, w)‖ := by
        calc ‖w‖ = ‖R (finiteDataCLM A hg N (x₀, w))‖ := by rw [hR x₀ w Submodule.mem_top]
          _ ≤ ‖R‖ * ‖finiteDataCLM A hg N (x₀, w)‖ := R.le_opNorm _
          _ ≤ M * ‖finiteDataCLM A hg N (x₀, w)‖ :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      calc ‖w‖ ^ 2 ≤ (M * ‖finiteDataCLM A hg N (x₀, w)‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hw 2
        _ = K * ‖finiteDataCLM A hg N (x₀, w)‖ ^ 2 := mul_pow _ _ 2
        _ ≤ K * ∑ n : Fin N, ‖finiteMatrixRow (finiteDataCLM A hg N (x₀, w)) n‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (norm_sq_le_sum_norm_finiteMatrixRow_sq _) hK_pos.le
        _ = K * ∑ n : Fin N, ‖T (affineOrbit A x₀ w n)‖ ^ 2 := by simp [T]
    have hone_sub : ∀ u : H, ‖(1 - A) u‖ ^ 2 ≤ K * N * ‖T u‖ ^ 2 := fun u ↦ by
      have h := hbase u ((1 - A) u)
      simp only [affineOrbit_one_sub_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at h; linarith
    set α : ℝ := 1 + Real.sqrt (B * (K * N)); have hα_nn : 0 ≤ α := by positivity
    have hTA : ∀ u : H, ‖T (A u)‖ ≤ α * ‖T u‖ := fun u ↦ by
      have hsq : ‖T ((1 - A) u)‖ ^ 2 ≤ (Real.sqrt (B * (K * N)) * ‖T u‖) ^ 2 := by
        calc ‖T ((1 - A) u)‖ ^ 2 ≤ B * ‖(1 - A) u‖ ^ 2 := by
              rw [hg.norm_analysisCLM_apply_sq]; exact hg.tsum_le _
          _ ≤ B * (K * N * ‖T u‖ ^ 2) := mul_le_mul_of_nonneg_left (hone_sub u) hB_nn
          _ = (Real.sqrt (B * (K * N)) * ‖T u‖) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      have hle := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
      have hdecomp : A u = u - (1 - A) u := by simp
      calc ‖T (A u)‖ = ‖T u - T ((1 - A) u)‖ := by rw [hdecomp, map_sub]
        _ ≤ ‖T u‖ + ‖T ((1 - A) u)‖ := norm_sub_le _ _
        _ ≤ ‖T u‖ + Real.sqrt (B * (K * N)) * ‖T u‖ := by gcongr
        _ = α * ‖T u‖ := by ring
    have hTpow : ∀ (m : ℕ) (w : H), ‖T ((A ^ m) w)‖ ≤ α ^ m * ‖T w‖ := fun m w ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        have hstep : (A ^ (m + 1)) w = A ((A ^ m) w) := by rw [pow_succ']; rfl
        calc ‖T ((A ^ (m + 1)) w)‖ = ‖T (A ((A ^ m) w))‖ := by rw [hstep]
          _ ≤ α * ‖T ((A ^ m) w)‖ := hTA _
          _ ≤ α * (α ^ m * ‖T w‖) := mul_le_mul_of_nonneg_left ih hα_nn
          _ = α ^ (m + 1) * ‖T w‖ := by rw [← mul_assoc, ← pow_succ']
    set rowWeight : Fin N → ℝ := fun n ↦ (∑ m ∈ Finset.range (n : ℕ), α ^ m) ^ 2
    set Q : ℝ := 1 + K * ∑ n : Fin N, rowWeight n
    have hQ_pos : 0 < Q := by
      have hnn : 0 ≤ K * ∑ n : Fin N, rowWeight n :=
        mul_nonneg hK_pos.le (Finset.sum_nonneg fun n _ ↦ sq_nonneg _)
      linarith
    have hw_le_Q : ∀ w : H, ‖w‖ ^ 2 ≤ Q * ‖T w‖ ^ 2 := fun w ↦ by
      have horb : ∀ n : Fin N, ‖T (affineOrbit A 0 w n)‖ ^ 2 ≤ rowWeight n * ‖T w‖ ^ 2 :=
          fun n ↦ by
        have h1 : ‖T (affineOrbit A 0 w n)‖ ≤ (∑ m ∈ Finset.range (n : ℕ), α ^ m) * ‖T w‖ := by
          rw [affineOrbit_eq_pow_add_geom_sum, map_zero, zero_add, map_sum]
          exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun m _ ↦ hTpow m w).trans_eq
            (Finset.sum_mul _ _ _).symm)
        exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (mul_pow _ _ 2)
      calc ‖w‖ ^ 2 ≤ K * ∑ n : Fin N, ‖T (affineOrbit A 0 w n)‖ ^ 2 := hbase 0 w
        _ ≤ K * ∑ n : Fin N, rowWeight n * ‖T w‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ horb n) hK_pos.le
        _ = (K * ∑ n : Fin N, rowWeight n) * ‖T w‖ ^ 2 := by rw [← Finset.sum_mul, mul_assoc]
        _ ≤ Q * ‖T w‖ ^ 2 := by nlinarith [sq_nonneg ‖T w‖]
    refine ⟨Q⁻¹, max Q⁻¹ B, isHilbertFrame_iff.mpr ⟨inv_pos.mpr hQ_pos, le_max_left _ _,
      fun w ↦ ⟨hg.summable w, ?_, ?_⟩⟩⟩
    · rw [← hg.norm_analysisCLM_apply_sq]; exact (inv_mul_le_iff₀ hQ_pos).mpr (hw_le_Q w)
    · exact (hg.tsum_le w).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  · rintro ⟨c, C, hf⟩
    exact ⟨2, by omega, (isStablyRecoverableFinite_iff_of_isBesselFamily A hf.isBesselFamily
      hg ⊤ 2).mp ⟨twoStepReconCLM A hf, fun x₀ w _ ↦ twoStepReconCLM_finiteDataCLM A hf x₀ w⟩⟩

/-- **Subspace finite-time source recovery necessity**: if `(1 : ℂ) ∉ spectrum ℂ A`, `W` is a
closed subspace of `H`, `g : ℕ → H` is a Bessel sequence, and sources `w ∈ W` are stably
recoverable in some finite number of iterations `N ≥ 1`, then
`j ↦ W.orthogonalProjectionOnto (Ring.inverse (1 - A.adjoint) (g j))` is a Hilbert frame for `W`. -/
theorem isHilbertFrame_projectedResolvent_of_isStablyRecoverableFinite
    (A : H →L[ℂ] H) (hspec : (1 : ℂ) ∉ spectrum ℂ A) (W : Submodule ℂ H) [CompleteSpace W]
    {g : ℕ → H} {B : ℝ} (hg : IsBesselFamily ℂ g B)
    (hrec : ∃ N ≥ 1, IsStablyRecoverableFinite A hg W N) :
    ∃ c C : ℝ, IsHilbertFrame ℂ
      (fun j ↦ W.orthogonalProjectionOnto (Ring.inverse (1 - A.adjoint) (g j))) c C := by
  obtain ⟨N, hN, R, hR⟩ := hrec
  set S := Ring.inverse (1 - A); set K := max ‖R‖ 1 * N
  have hN_ge : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hK_pos : 0 < K := mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
    (lt_of_lt_of_le zero_lt_one hN_ge)
  set c := (K ^ 2)⁻¹; have hc_pos : 0 < c := inv_pos.mpr (sq_pos_of_pos hK_pos)
  set C := max c (B * ‖S‖ ^ 2)
  refine ⟨c, C, isHilbertFrame_iff.mpr ⟨hc_pos, le_max_left _ _, fun u ↦ ?_⟩⟩
  have hinner : ∀ j : ℕ, ⟪W.orthogonalProjectionOnto (Ring.inverse (1 - A.adjoint) (g j)), u⟫_ℂ =
      ⟪g j, S (u : H)⟫_ℂ := fun j ↦ by
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
      ← adjoint_inverse_one_sub hspec, ContinuousLinearMap.adjoint_inner_left]
  simp_rw [hinner]; refine ⟨hg.summable (S (u : H)), ?_, ?_⟩
  · have hnorm_u : ‖u‖ ≤ K * ‖hg.analysisCLM (S (u : H))‖ := by
      let D := finiteDataCLM A hg N (S (u : H), (u : H))
      have hrow : ∀ n : Fin N, finiteMatrixRow D n = hg.analysisCLM (S (u : H)) := fun n ↦ by
        simp [D, S, affineOrbit_inverse_one_sub hspec]
      calc ‖u‖ = ‖R D‖ := by rw [← Submodule.norm_coe, ← hR (S (u : H)) (u : H) u.2]
        _ ≤ ‖R‖ * ‖D‖ := R.le_opNorm D
        _ ≤ max ‖R‖ 1 * (∑ n : Fin N, ‖finiteMatrixRow D n‖) :=
            mul_le_mul (le_max_left _ _) (norm_le_sum_norm_finiteMatrixRow D)
              (norm_nonneg _) (le_trans zero_le_one (le_max_right _ _))
        _ = K * ‖hg.analysisCLM (S (u : H))‖ := by
            simp only [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, K]
            ring
    have hsq : ‖u‖ ^ 2 ≤ K ^ 2 * (∑' j : ℕ, ‖⟪g j, S (u : H)⟫_ℂ‖ ^ 2) := by
      rw [← hg.norm_analysisCLM_apply_sq, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hnorm_u 2
    exact (inv_mul_le_iff₀ (sq_pos_of_pos hK_pos)).mpr hsq
  · calc (∑' j : ℕ, ‖⟪g j, S (u : H)⟫_ℂ‖ ^ 2) ≤ B * ‖S (u : H)‖ ^ 2 := hg.tsum_le (S (u : H))
      _ ≤ B * (‖S‖ * ‖(u : H)‖) ^ 2 := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (S.le_opNorm (u : H)) 2) hg.nonneg
      _ = (B * ‖S‖ ^ 2) * ‖u‖ ^ 2 := by rw [Submodule.norm_coe]; ring
      _ ≤ C * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

end MainFiniteTheorems

/-! ### 5. Unstable recovery, time-dependent & continuous-time generalizations, and witness -/

section UnstableRecovery

/-- Weighted canonical sequence `harmonicBasisSeq j = (j + 1)⁻¹ • e_j` in `ℓ²(ℕ, ℂ)`. -/
def harmonicBasisSeq (j : ℕ) : lp (fun _ : ℕ ↦ ℂ) 2 := ((j + 1 : ℂ)⁻¹) • lp.single 2 j 1

theorem harmonicBasisSeq_def (j : ℕ) :
    harmonicBasisSeq j = ((j + 1 : ℂ)⁻¹) • lp.single 2 j 1 := by rfl
@[simp, grind =] theorem inner_harmonicBasisSeq_left (j : ℕ) (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    ⟪harmonicBasisSeq j, x⟫_ℂ = ((j + 1 : ℂ)⁻¹) * x j := by
  rw [harmonicBasisSeq_def, inner_smul_left, lp.inner_single_left]; simp

/-- The weighted basis sequence `harmonicBasisSeq` is a `1`-Bessel family in `ℓ²(ℕ, ℂ)`. -/
theorem isBesselFamily_harmonicBasisSeq : IsBesselFamily ℂ harmonicBasisSeq 1 := by
  refine isBesselFamily_iff.mpr ⟨zero_le_one, fun x ↦ ?_⟩
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hx_sum : Summable (fun j : ℕ ↦ ‖x j‖ ^ 2) := by
    simpa [h2, Real.rpow_two] using (lp.memℓp x).summable (by rw [h2]; positivity)
  have hx_tsum : (∑' j : ℕ, ‖x j‖ ^ 2) = ‖x‖ ^ 2 := by
    have h := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) x
    rw [h2] at h; simpa [Real.rpow_two] using h.symm
  have hterm_le : ∀ j : ℕ, ‖⟪harmonicBasisSeq j, x⟫_ℂ‖ ^ 2 ≤ ‖x j‖ ^ 2 := fun j ↦ by
    have hinv_le : ((j + 1 : ℝ)⁻¹) ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) j])
    have hcast : ‖(j + 1 : ℂ)‖ = (j + 1 : ℝ) := by
      rw [← Nat.cast_add_one, Complex.norm_natCast, Nat.cast_add_one]
    have hnorm : ‖⟪harmonicBasisSeq j, x⟫_ℂ‖ ≤ ‖x j‖ := by
      rw [inner_harmonicBasisSeq_left, norm_mul, norm_inv, hcast]
      exact (mul_le_mul_of_nonneg_right hinv_le (norm_nonneg _)).trans_eq (one_mul _)
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hsum := Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hterm_le hx_sum
  exact ⟨hsum, (hsum.tsum_le_tsum hterm_le hx_sum).trans_eq (by rw [hx_tsum, one_mul])⟩

/-- `harmonicBasisSeq` is not a Hilbert frame for `ℓ²(ℕ, ℂ)` for any bounds `c, C : ℝ`. -/
theorem not_isHilbertFrame_harmonicBasisSeq (c C : ℝ) :
    ¬ IsHilbertFrame ℂ harmonicBasisSeq c C := by
  intro hf; have hc_pos : 0 < c := (isHilbertFrame_iff.mp hf).1
  obtain ⟨k, hk⟩ := exists_nat_gt (Real.sqrt c⁻¹)
  let ek : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 k 1
  have hlow := ((isHilbertFrame_iff.mp hf).2.2 ek).2.1
  have hek : ‖ek‖ = 1 := by simp [ek, lp.norm_single]
  rw [hek, one_pow, mul_one] at hlow
  have htsum : (∑' j : ℕ, ‖⟪harmonicBasisSeq j, ek⟫_ℂ‖ ^ 2) = ((k + 1 : ℝ)⁻¹) ^ 2 := by
    have hterm : (fun j : ℕ ↦ ‖⟪harmonicBasisSeq j, ek⟫_ℂ‖ ^ 2) =
        fun j : ℕ ↦ if j = k then ((k + 1 : ℝ)⁻¹) ^ 2 else 0 := by
      ext j; rw [inner_harmonicBasisSeq_left]
      by_cases hjk : j = k
      · subst hjk; have hcast : ‖(j + 1 : ℂ)‖ = (j + 1 : ℝ) := by
          rw [← Nat.cast_add_one, Complex.norm_natCast, Nat.cast_add_one]
        simp [ek, lp.single_apply, hcast]
      · simp [hjk, ek, lp.single_apply]
    rw [hterm, tsum_ite_eq]
  rw [htsum] at hlow
  have hsq_gt : c⁻¹ < (k + 1 : ℝ) ^ 2 :=
    (Real.sq_sqrt (inv_nonneg.mpr hc_pos.le)).symm.trans_lt
      (pow_lt_pow_left₀ (hk.trans (by linarith)) (Real.sqrt_nonneg _) two_ne_zero)
  have hinv_lt : ((k + 1 : ℝ)⁻¹) ^ 2 < c := by
    rw [inv_pow]; exact (inv_lt_comm₀ hc_pos (by positivity)).mp hsq_gt
  linarith

/-- For `A = 1` on `ℓ²(ℕ, ℂ)` and `harmonicBasisSeq`, finite-time stable recovery fails for all
`N ≥ 1`. -/
theorem not_isStablyRecoverableFinite_harmonicBasisSeq {N : ℕ} (hN : 1 ≤ N) :
    ¬ IsStablyRecoverableFinite (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
      isBesselFamily_harmonicBasisSeq ⊤ N := fun hrec ↦
  let ⟨c, C, hf⟩ :=
    (exists_isStablyRecoverableFinite_top_iff_isHilbertFrame 1 isBesselFamily_harmonicBasisSeq).mp
      ⟨N, hN, hrec⟩
  not_isHilbertFrame_harmonicBasisSeq c C hf

/-- On `finiteDataCLM 1 isBesselFamily_harmonicBasisSeq 2 (x₀, w)`, the scaled difference series
`∑' j, ((j + 1) * (d_{1,j} - d_{0,j})) • e_j` converges unconditionally in `ℓ²(ℕ, ℂ)` to `w`. -/
theorem hasSum_unstableRecon_harmonicBasisSeq (x₀ w : lp (fun _ : ℕ ↦ ℂ) 2) :
    HasSum (fun j : ℕ ↦
      ((j + 1 : ℂ) *
        (finiteMatrixEntry
            (finiteDataCLM (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
              isBesselFamily_harmonicBasisSeq 2 (x₀, w)) 1 j -
          finiteMatrixEntry
            (finiteDataCLM (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
              isBesselFamily_harmonicBasisSeq 2 (x₀, w)) 0 j)) •
        (lp.single 2 j (1 : ℂ) : lp (fun _ : ℕ ↦ ℂ) 2)) w := by
  set D := finiteDataCLM (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
    isBesselFamily_harmonicBasisSeq 2 (x₀, w)
  have hterm : ∀ j : ℕ, ((j + 1 : ℂ) * (finiteMatrixEntry D 1 j - finiteMatrixEntry D 0 j)) •
      (lp.single 2 j (1 : ℂ) : lp (fun _ : ℕ ↦ ℂ) 2) = lp.single 2 j (w j) := fun j ↦ by
    have hj_ne : (j + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
    have h0 : finiteMatrixEntry D 0 j = ((j + 1 : ℂ)⁻¹) * x₀ j := by
      have horb : affineOrbit (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) x₀ w
          (0 : Fin 2) = x₀ := rfl
      rw [finiteMatrixEntry_finiteDataCLM_apply, horb, inner_harmonicBasisSeq_left]
    have h1 : finiteMatrixEntry D 1 j = ((j + 1 : ℂ)⁻¹) * (x₀ j + w j) := by
      have horb : affineOrbit (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) x₀ w
          (1 : Fin 2) = x₀ + w := rfl
      rw [finiteMatrixEntry_finiteDataCLM_apply, horb, inner_harmonicBasisSeq_left, lp.coeFn_add,
        Pi.add_apply]
    have hsc : (j + 1 : ℂ) * (((j + 1 : ℂ)⁻¹) * (x₀ j + w j) - ((j + 1 : ℂ)⁻¹) * x₀ j) = w j := by
      calc (j + 1 : ℂ) * (((j + 1 : ℂ)⁻¹) * (x₀ j + w j) - ((j + 1 : ℂ)⁻¹) * x₀ j)
          = (j + 1 : ℂ) * ((j + 1 : ℂ)⁻¹) * w j := by ring
        _ = w j := by rw [mul_inv_cancel₀ hj_ne, one_mul]
    rw [h0, h1, hsc]; ext k; simp [lp.single_apply, Pi.single_apply]
  simp_rw [hterm]; exact lp.hasSum_single (E := fun _ : ℕ ↦ ℂ) (p := 2) (by norm_num) w

/-- There exists `D : ℓ²(ℕ, ℂ) →L[ℂ] EuclideanSpace ℂ (Fin 2)` for which the scaled row difference
`j ↦ (j + 1) * (finiteMatrixEntry D 1 j - finiteMatrixEntry D 0 j)` does not lie in `ℓ²(ℕ, ℂ)`. -/
theorem exists_not_memℓp_scaled_diff :
    ∃ D : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] EuclideanSpace ℂ (Fin 2),
      ¬ Memℓp (fun j : ℕ ↦ (j + 1 : ℂ) * (finiteMatrixEntry D 1 j - finiteMatrixEntry D 0 j))
        2 := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hharm : Memℓp (fun j : ℕ ↦ ((j + 1 : ℂ)⁻¹)) 2 := by
    refine memℓp_gen ?_; rw [h2]
    have hshift : Summable (fun j : ℕ ↦ (((j + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
      (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr one_lt_two)
    refine hshift.congr fun j ↦ ?_
    have hcast : ‖(j + 1 : ℂ)‖ = ((j + 1 : ℕ) : ℝ) := by
      rw [← Nat.cast_add_one, Complex.norm_natCast]
    rw [Real.rpow_two, norm_inv, hcast, inv_pow]
  let v : lp (fun _ : ℕ ↦ ℂ) 2 := ⟨fun j : ℕ ↦ ((j + 1 : ℂ)⁻¹), hharm⟩
  let D := ofFiniteL2Rows ![0, v]
  refine ⟨D, fun hmem ↦ ?_⟩
  have hconst : (fun j : ℕ ↦ (j + 1 : ℂ) * (finiteMatrixEntry D 1 j - finiteMatrixEntry D 0 j)) =
      fun _ : ℕ ↦ (1 : ℂ) := by
    ext j; have hj_ne : (j + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
    simp [D, v, mul_inv_cancel₀ hj_ne]
  rw [hconst] at hmem
  have hsum : Summable (fun _ : ℕ ↦ (1 : ℝ)) := by
    simpa [h2] using hmem.summable (by rw [h2]; positivity)
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hsum.tendsto_atTop_zero)

/-- Unbounded linear source reconstruction for `harmonicBasisSeq`: there exists a discontinuous
linear map `R : (ℓ²(ℕ, ℂ) →L[ℂ] EuclideanSpace ℂ (Fin 2)) →ₗ[ℂ] ℓ²(ℕ, ℂ)` recovering `w`. -/
theorem exists_unbounded_linear_recovery_harmonicBasisSeq :
    ∃ R : (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] EuclideanSpace ℂ (Fin 2)) →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
      (∀ x₀ w : lp (fun _ : ℕ ↦ ℂ) 2,
        R (finiteDataCLM 1 isBesselFamily_harmonicBasisSeq 2 (x₀, w)) = w) ∧ ¬ Continuous R := by
  let F := (finiteDataCLM (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
    isBesselFamily_harmonicBasisSeq 2).toLinearMap
  have hker : LinearMap.ker F = ⊥ := by
    rw [LinearMap.ker_eq_bot']; rintro ⟨x₀, w⟩ hF
    have horb_zero : ∀ (i : Fin 2) (j : ℕ),
        (affineOrbit (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) x₀ w i) j = 0 := by
      intro i j
      have hi : finiteMatrixEntry (F (x₀, w)) i j = 0 := by rw [hF]; rfl
      change finiteMatrixEntry (finiteDataCLM 1 isBesselFamily_harmonicBasisSeq 2 (x₀, w)) i j = 0
        at hi
      rw [finiteMatrixEntry_finiteDataCLM_apply, inner_harmonicBasisSeq_left, mul_eq_zero] at hi
      exact hi.resolve_left (inv_ne_zero (by exact_mod_cast Nat.succ_ne_zero j))
    have hx₀ : x₀ = 0 := by ext j; exact horb_zero 0 j
    have hw : w = 0 := by
      ext j; have h1 := horb_zero 1 j; change (x₀ + w) j = 0 at h1; simpa [hx₀] using h1
    exact Prod.ext hx₀ hw
  obtain ⟨G, hG⟩ := F.exists_leftInverse_of_injective hker
  let R := (LinearMap.snd ℂ (lp (fun _ : ℕ ↦ ℂ) 2) (lp (fun _ : ℕ ↦ ℂ) 2)).comp G
  have hrec : ∀ x₀ w : lp (fun _ : ℕ ↦ ℂ) 2,
      R (finiteDataCLM 1 isBesselFamily_harmonicBasisSeq 2 (x₀, w)) = w :=
    fun x₀ w ↦ congrArg Prod.snd (LinearMap.congr_fun hG (x₀, w))
  exact ⟨R, hrec, fun hcont ↦ not_isStablyRecoverableFinite_harmonicBasisSeq (by omega : 1 ≤ 2)
    ⟨⟨R, hcont⟩, fun x₀ w _ ↦ hrec x₀ w⟩⟩

end UnstableRecovery

section TimeDepOrbit

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- State trajectory `n ↦ x_n` of `x_0 = x₀`, `x_{n+1} = A x_n + w n` for time-dependent forcing. -/
def timeDepOrbit (A : H →L[ℂ] H) (x₀ : H) (w : ℕ → H) : ℕ → H := Nat.rec x₀ fun n x ↦ A x + w n

theorem timeDepOrbit_def (A : H →L[ℂ] H) (x₀ : H) (w : ℕ → H) :
    timeDepOrbit A x₀ w = Nat.rec x₀ fun n x ↦ A x + w n := by rfl
@[simp, grind =] theorem timeDepOrbit_zero (A : H →L[ℂ] H) (x₀ : H) (w : ℕ → H) :
    timeDepOrbit A x₀ w 0 = x₀ := by rfl
@[simp, grind =] theorem timeDepOrbit_succ (A : H →L[ℂ] H) (x₀ : H) (w : ℕ → H) (n : ℕ) :
    timeDepOrbit A x₀ w (n + 1) = A (timeDepOrbit A x₀ w n) + w n := by rfl
@[simp] theorem timeDepOrbit_const (A : H →L[ℂ] H) (x₀ w : H) (n : ℕ) :
    timeDepOrbit A x₀ (fun _ ↦ w) n = affineOrbit A x₀ w n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [timeDepOrbit_succ, affineOrbit_succ, ih]

end TimeDepOrbit

section TimeDepAndContinuousRecovery

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Recovery of instantaneous forcing `w n` from consecutive spatial measurement rows at `n` and
`n + 1` via `twoStepReconCLM A hf`. -/
theorem twoStepReconCLM_timeDepOrbit (A : H →L[ℂ] H) {g : ℕ → H} {c C : ℝ}
    (hf : IsHilbertFrame ℂ g c C) (x₀ : H) (w : ℕ → H) (n : ℕ) :
    twoStepReconCLM A hf
      (ofFiniteL2Rows ![hf.isBesselFamily.analysisCLM (timeDepOrbit A x₀ w n),
        hf.isBesselFamily.analysisCLM (timeDepOrbit A x₀ w (n + 1))]) = w n := by
  have heq : ofFiniteL2Rows ![hf.isBesselFamily.analysisCLM (timeDepOrbit A x₀ w n),
        hf.isBesselFamily.analysisCLM (timeDepOrbit A x₀ w (n + 1))] =
      finiteDataCLM A hf.isBesselFamily 2 (timeDepOrbit A x₀ w n, w n) :=
    eq_of_finiteMatrixEntry_eq fun i j ↦ by fin_cases i <;> simp [inner_add_right]
  rw [heq, twoStepReconCLM_finiteDataCLM]

/-- Continuous-time source recovery at `t = 0` from initial value `x 0 = x₀` and ODE derivative
`HasDerivAt x (A (x 0) + w) 0` via `twoStepReconCLM A hf`. -/
theorem continuousTime_source_recovery (A : H →L[ℂ] H) {g : ℕ → H} {c C : ℝ}
    (hf : IsHilbertFrame ℂ g c C) {x : ℝ → H} {x₀ w : H} (hx₀ : x 0 = x₀)
    (hx : HasDerivAt x (A (x 0) + w) 0) :
    HasDerivAt (fun t : ℝ ↦ hf.isBesselFamily.analysisCLM (x t))
        (hf.isBesselFamily.analysisCLM (A x₀ + w)) 0 ∧
      ∀ d' : lp (fun _ : ℕ ↦ ℂ) 2,
        HasDerivAt (fun t : ℝ ↦ hf.isBesselFamily.analysisCLM (x t)) d' 0 →
          twoStepReconCLM A hf (ofFiniteL2Rows ![hf.isBesselFamily.analysisCLM x₀, d']) = w := by
  let Tℝ : H →L[ℝ] lp (fun _ : ℕ ↦ ℂ) 2 := hf.isBesselFamily.analysisCLM.restrictScalars ℝ
  have hderiv : HasDerivAt (fun t : ℝ ↦ hf.isBesselFamily.analysisCLM (x t))
      (hf.isBesselFamily.analysisCLM (A x₀ + w)) 0 := by
    have hcomp : HasDerivAt (fun t : ℝ ↦ Tℝ (x t)) (Tℝ (A (x 0) + w)) 0 :=
      (Tℝ.hasFDerivAt (x := x 0)).comp_hasDerivAt 0 hx
    rw [hx₀] at hcomp; exact hcomp
  refine ⟨hderiv, fun d' hd' ↦ ?_⟩; rw [hd'.unique hderiv]
  have heq : ofFiniteL2Rows
      ![hf.isBesselFamily.analysisCLM x₀, hf.isBesselFamily.analysisCLM (A x₀ + w)] =
      finiteDataCLM A hf.isBesselFamily 2 (x₀, w) :=
    eq_of_finiteMatrixEntry_eq fun i j ↦ by fin_cases i <;> simp [inner_add_right]
  rw [heq, twoStepReconCLM_finiteDataCLM]

end TimeDepAndContinuousRecovery

section InfiniteDimensionalWitness

/-- The canonical unit vectors `j ↦ lp.single 2 j 1` form a Parseval frame for `ℓ²(ℕ, ℂ)`. -/
theorem isParsevalFrame_lp_single :
    IsParsevalFrame ℂ (fun j : ℕ ↦ (lp.single 2 j (1 : ℂ) : lp (fun _ : ℕ ↦ ℂ) 2)) := by
  refine isParsevalFrame_iff.mpr (isHilbertFrame_iff.mpr ⟨zero_lt_one, le_rfl, fun x ↦ ?_⟩)
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hinner : ∀ j : ℕ, ⟪(lp.single 2 j (1 : ℂ) : lp (fun _ : ℕ ↦ ℂ) 2), x⟫_ℂ = x j := fun j ↦ by
    rw [lp.inner_single_left]; simp
  simp_rw [hinner]
  have hsum : Summable (fun j : ℕ ↦ ‖x j‖ ^ 2) := by
    simpa [h2, Real.rpow_two] using (lp.memℓp x).summable (by rw [h2]; positivity)
  have htsum : (∑' j : ℕ, ‖x j‖ ^ 2) = ‖x‖ ^ 2 := by
    have h := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) x
    rw [h2] at h; simpa [Real.rpow_two] using h.symm
  exact ⟨hsum, by simp [htsum], by simp [htsum]⟩

/-- Non-degenerate infinite-dimensional witness on `H = ℓ²(ℕ, ℂ)` simultaneously satisfying all
hypotheses and conclusions of the full-space and subspace finite-time recovery theorems with
`¬ FiniteDimensional ℂ H`, `A ≠ 0`, `A ≠ 1`, `(1 : ℂ) ∉ spectrum ℂ A`, `W ≠ ⊥`, and `W ≠ ⊤`. -/
theorem exists_infiniteDim_stablyRecoverableFinite_witness :
    ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) ∧
      ∃ (A : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
        (W : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) (g : ℕ → lp (fun _ : ℕ ↦ ℂ) 2)
        (hg : IsBesselFamily ℂ g 1),
        A ≠ 0 ∧ A ≠ 1 ∧ (1 : ℂ) ∉ spectrum ℂ A ∧ W ≠ ⊥ ∧ W ≠ ⊤ ∧ CompleteSpace W ∧
        IsStablyRecoverableFinite A hg ⊤ 2 ∧ IsStablyRecoverableFinite A hg W 2 := by
  refine ⟨not_finiteDimensional_lp_nat_two, ?_⟩
  let A : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := ((2 : ℂ)⁻¹) • 1
  let W : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
    LinearMap.ker (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 0).toLinearMap
  have hCW : CompleteSpace W :=
    (ContinuousLinearMap.isClosed_ker (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 0)).completeSpace_coe
  let g : ℕ → lp (fun _ : ℕ ↦ ℂ) 2 := fun j ↦ lp.single 2 j 1
  have hf : IsHilbertFrame ℂ g 1 1 := isParsevalFrame_iff.mp isParsevalFrame_lp_single
  let hg : IsBesselFamily ℂ g 1 := hf.isBesselFamily
  let e₀ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 0 1
  have hA0 : A ≠ 0 := fun h0 ↦ by
    have he := congrArg (fun T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 ↦ ‖T e₀‖) h0
    simp [A, e₀, norm_smul, lp.norm_single] at he
  have hA1 : A ≠ 1 := fun h1 ↦ by
    have he := congrArg (fun T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 ↦ ‖T e₀‖) h1
    simp [A, e₀, norm_smul, lp.norm_single] at he
  have hspec : (1 : ℂ) ∉ spectrum ℂ A := by
    rw [spectrum.notMem_iff]
    have hsub : algebraMap ℂ (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) 1 - A = A :=
      ContinuousLinearMap.ext fun x ↦ by
        rw [map_one, sub_apply, one_apply_eq_self]
        change x - ((2 : ℂ)⁻¹) • x = ((2 : ℂ)⁻¹) • x; module
    rw [hsub]; refine ⟨⟨A, (2 : ℂ) • 1, ?_, ?_⟩, rfl⟩
    · exact ContinuousLinearMap.ext fun x ↦ by
        change ((2 : ℂ)⁻¹) • (2 : ℂ) • x = x; rw [smul_smul]; norm_num
    · exact ContinuousLinearMap.ext fun x ↦ by
        change (2 : ℂ) • ((2 : ℂ)⁻¹) • x = x; rw [smul_smul]; norm_num
  have hW_bot : W ≠ ⊥ := fun hbot ↦ by
    have hmem : (lp.single 2 1 (1 : ℂ) : lp (fun _ : ℕ ↦ ℂ) 2) ∈ W := by
      change (lp.single 2 1 (1 : ℂ) : lp (fun _ : ℕ ↦ ℂ) 2) 0 = 0; simp [lp.single_apply]
    rw [hbot, Submodule.mem_bot] at hmem
    have h1 := congrArg (fun x : lp (fun _ : ℕ ↦ ℂ) 2 ↦ x 1) hmem; simp [lp.single_apply] at h1
  have hW_top : W ≠ ⊤ := fun htop ↦ by
    have hmem : e₀ ∈ W := htop ▸ Submodule.mem_top
    change e₀ 0 = 0 at hmem; simp [e₀, lp.single_apply] at hmem
  have hrec_top : IsStablyRecoverableFinite A hg ⊤ 2 :=
    ⟨twoStepReconCLM A hf, fun x₀ w _ ↦ twoStepReconCLM_finiteDataCLM A hf x₀ w⟩
  exact ⟨A, W, g, hg, hA0, hA1, hspec, hW_bot, hW_top, hCW, hrec_top,
    hrec_top.mono_subspace le_top⟩

end InfiniteDimensionalWitness

end Papers.arxiv_2401_15450
end
