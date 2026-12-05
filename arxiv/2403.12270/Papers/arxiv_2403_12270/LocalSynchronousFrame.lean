module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Basquens, Antonio Lasanta, Emanuel
   Mompó, Valle Varo, Eduardo J. S. Villaseñor, "Spacetime symmetries and geometric diffusion",
   arXiv:2403.12270 (v1), https://arxiv.org/abs/2403.12270, DOI:
   https://doi.org/10.1088/1751-8121/ad5a57. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Papers.arxiv_2403_12270.FrameBundleChartCalculus
public import Papers.arxiv_2403_12270.MassShellMeasure

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Christoffel
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion

/-!
# Pure Lorentz Boost Sections & Local Synchronous Orthonormal Frames

This module constructs pure Lorentz boost sections on `SO⁺(M)` and smooth local orthochronous
Lorentzian frames parallel at a prescribed spacetime point (`(∇ E_I)(x₀) = 0`), providing the
differential-geometric infrastructure for mass-shell frame lifts and Ehlers' transport-divergence
identity in `arXiv:2403.12270v1`:

1. **Pure Lorentz boosts on `SO⁺(1, n)` and `SO⁺(M)`**:
   `pureBoostMatrix`, `pureBoostRestricted`, and `boostToMassShellFrame` mapping any base frame
   `u₀ ∈ SO⁺_x(M)` and `v ∈ U^m_x M` canonically to `u ∈ SO⁺_x(M)` with `m • u(e_0) = v`.
2. **Smooth local orthochronous frames synchronous at `x₀` (`(∇ E_I)(x₀) = 0`)**:
   `exists_local_parallel_orthochronousFrame` constructing an open neighborhood `U` of `x₀` and
   smooth orthochronous frame vector fields `E_vec K` (`K : Fin (1 + n)`) with
   `g.leviCivitaConnection (E_vec K) x₀ = 0`.

## Main declarations

* `Papers.«arxiv-2403.12270».pureBoostMatrix`,
  `Papers.«arxiv-2403.12270».pureBoostRestricted`,
  `Papers.«arxiv-2403.12270».boostToMassShellFrame`
* `Papers.«arxiv-2403.12270».exists_local_parallel_orthochronousFrame`

## Source correspondence

* `main.tex` (`arXiv:2403.12270v1`, Sections 2.1, 3.2, 3.3).

-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Metric Set Topology
open TauCeti TauCeti.Manifold
open scoped BigOperators ContDiff Manifold Matrix

namespace Papers.arxiv_2403_12270

/-! ### 1. Pure Lorentz Boosts on `SO⁺(1, n)` and Canonical Frame Lift on `U^m_x M` -/

section PureBoost

/-- Pure Lorentz boost matrix `Λ(u) ∈ SO⁺(1, n)` associated with dimensionless spatial velocity
`u ∈ ℝ^n` (`γ = √(1 + ‖u‖²)`), mapping `e_0 ↦ (γ, u)`. -/
@[expose] def pureBoostMatrix (n : ℕ) (u : Fin n → ℝ) : Matrix (Fin (1 + n)) (Fin (1 + n)) ℝ :=
  let γ := massShellTimeCoord 1 u
  Matrix.reindex (finOneSumEquiv n) (finOneSumEquiv n)
    (Matrix.fromBlocks (Matrix.of fun _ _ ↦ γ) (Matrix.of fun _ j ↦ u j)
      (Matrix.of fun i _ ↦ u i)
      (1 + Matrix.of fun i j ↦ (u i * u j) / (1 + γ)))

@[simp]
theorem pureBoostMatrix_zero_zero (n : ℕ) (u : Fin n → ℝ) :
    pureBoostMatrix n u 0 0 = massShellTimeCoord 1 u := by
  rw [← finOneSumEquiv_inl_zero n]
  dsimp only [pureBoostMatrix, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [(finOneSumEquiv n).symm_apply_apply]
  rfl

@[simp]
theorem pureBoostMatrix_zero_natAdd (n : ℕ) (u : Fin n → ℝ) (j : Fin n) :
    pureBoostMatrix n u 0 (Fin.natAdd 1 j) = u j := by
  rw [← finOneSumEquiv_inl_zero n, ← finOneSumEquiv_inr n j]
  dsimp only [pureBoostMatrix, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [(finOneSumEquiv n).symm_apply_apply, (finOneSumEquiv n).symm_apply_apply]
  rfl

@[simp]
theorem pureBoostMatrix_natAdd_zero (n : ℕ) (u : Fin n → ℝ) (i : Fin n) :
    pureBoostMatrix n u (Fin.natAdd 1 i) 0 = u i := by
  rw [← finOneSumEquiv_inr n i, ← finOneSumEquiv_inl_zero n]
  dsimp only [pureBoostMatrix, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [(finOneSumEquiv n).symm_apply_apply, (finOneSumEquiv n).symm_apply_apply]
  rfl

@[simp]
theorem pureBoostMatrix_natAdd_natAdd (n : ℕ) (u : Fin n → ℝ) (i j : Fin n) :
    pureBoostMatrix n u (Fin.natAdd 1 i) (Fin.natAdd 1 j) =
      (if i = j then 1 else 0) + (u i * u j) / (1 + massShellTimeCoord 1 u) := by
  rw [← finOneSumEquiv_inr n i, ← finOneSumEquiv_inr n j]
  dsimp only [pureBoostMatrix, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [(finOneSumEquiv n).symm_apply_apply, (finOneSumEquiv n).symm_apply_apply]
  simp [Matrix.one_apply]

theorem pureBoostMatrix_zero (n : ℕ) :
    pureBoostMatrix n 0 = 1 := by
  have hγ0 : massShellTimeCoord 1 (0 : Fin n → ℝ) = 1 := by
    simp [massShellTimeCoord_def]
  ext I₁ J₁
  obtain ⟨sI, rfl⟩ := (finOneSumEquiv n).surjective I₁
  obtain ⟨sJ, rfl⟩ := (finOneSumEquiv n).surjective J₁
  rcases sI with i0 | i <;> rcases sJ with j0 | j
  · rw [Subsingleton.elim i0 0, Subsingleton.elim j0 0, finOneSumEquiv_inl_zero,
      pureBoostMatrix_zero_zero, hγ0, Matrix.one_apply]
    simp
  · rw [Subsingleton.elim i0 0, finOneSumEquiv_inl_zero, finOneSumEquiv_inr,
      pureBoostMatrix_zero_natAdd]
    have hne : (0 : Fin (1 + n)) ≠ Fin.natAdd 1 j := by
      intro h; have := congrArg Fin.val h; simp [Fin.natAdd] at this; omega
    rw [Matrix.one_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
    rfl
  · rw [Subsingleton.elim j0 0, finOneSumEquiv_inr, finOneSumEquiv_inl_zero,
      pureBoostMatrix_natAdd_zero]
    have hne : Fin.natAdd 1 i ≠ (0 : Fin (1 + n)) := by
      intro h; have := congrArg Fin.val h; simp [Fin.natAdd] at this
    rw [Matrix.one_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
    rfl
  · rw [finOneSumEquiv_inr, finOneSumEquiv_inr, pureBoostMatrix_natAdd_natAdd, Matrix.one_apply]
    simp [(Fin.natAdd_injective n 1).eq_iff]

theorem pureBoostMatrix_lorentz_orthog (n : ℕ) (u : Fin n → ℝ) :
    (pureBoostMatrix n u)ᵀ * minkowskiMetricMatrix n * pureBoostMatrix n u =
      minkowskiMetricMatrix n := by
  set γ := massShellTimeCoord 1 u with hγ_def
  have hγ_pos : 0 < γ := massShellTimeCoord_pos zero_lt_one u
  have h1γ_ne : 1 + γ ≠ 0 := by linarith
  have hnorm_sq : (∑ k : Fin n, (u k) ^ 2) = γ ^ 2 - 1 := by
    have hsq := massShellTimeCoord_sq (m := 1) u
    rw [← hγ_def] at hsq
    linarith
  ext I₁ J₁
  obtain ⟨sI, rfl⟩ := (finOneSumEquiv n).surjective I₁
  obtain ⟨sJ, rfl⟩ := (finOneSumEquiv n).surjective J₁
  simp only [Matrix.mul_apply, Matrix.transpose_apply, minkowskiMetricMatrix_def,
    Matrix.diagonal_apply]
  have hcollapse : ∀ K : Fin (1 + n),
      (∑ L : Fin (1 + n), pureBoostMatrix n u L (finOneSumEquiv n sI) *
        (if L = K then minkowskiSign n L else 0)) =
      minkowskiSign n K * pureBoostMatrix n u K (finOneSumEquiv n sI) := by
    intro K
    rw [Finset.sum_eq_single K]
    · simp [mul_comm]
    · intro L _ hLK; simp [hLK]
    · intro h; exact absurd (Finset.mem_univ K) h
  simp_rw [hcollapse]
  rw [sum_fin_one_add]
  simp only [minkowskiSign_zero, minkowskiSign_natAdd, one_mul, neg_one_mul]
  rcases sI with i0 | i <;> rcases sJ with j0 | j
  · rw [Subsingleton.elim i0 0, Subsingleton.elim j0 0, finOneSumEquiv_inl_zero]
    simp only [pureBoostMatrix_zero_zero, pureBoostMatrix_natAdd_zero,
      ite_true, minkowskiSign_zero, ← sq, ← hγ_def, hnorm_sq]
    ring
  · rw [Subsingleton.elim i0 0, finOneSumEquiv_inl_zero, finOneSumEquiv_inr]
    have hne : (0 : Fin (1 + n)) ≠ Fin.natAdd 1 j := by
      intro h; have := congrArg Fin.val h; simp [Fin.natAdd] at this; omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
    simp only [pureBoostMatrix_zero_zero, pureBoostMatrix_zero_natAdd, pureBoostMatrix_natAdd_zero,
      pureBoostMatrix_natAdd_natAdd, ← hγ_def, mul_add, Finset.sum_add_distrib]
    have h1 : (∑ k : Fin n, u k * if k = j then (1 : ℝ) else 0) = u j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [hkj]
      · intro h; exact absurd (Finset.mem_univ j) h
    have h2 : (∑ k : Fin n, u k * (u k * u j / (1 + γ))) =
        (u j / (1 + γ)) * ∑ k : Fin n, (u k) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [h1, h2, hnorm_sq]
    field_simp [h1γ_ne]
    ring
  · rw [Subsingleton.elim j0 0, finOneSumEquiv_inr, finOneSumEquiv_inl_zero]
    have hne : Fin.natAdd 1 i ≠ (0 : Fin (1 + n)) := by
      intro h; have := congrArg Fin.val h; simp [Fin.natAdd] at this
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
    simp only [pureBoostMatrix_zero_natAdd, pureBoostMatrix_zero_zero,
      pureBoostMatrix_natAdd_natAdd, pureBoostMatrix_natAdd_zero, ← hγ_def,
      add_mul, Finset.sum_add_distrib]
    have h1 : (∑ k : Fin n, (if k = i then (1 : ℝ) else 0) * u k) = u i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [hki]
      · intro h; exact absurd (Finset.mem_univ i) h
    have h2 : (∑ k : Fin n, (u k * u i / (1 + γ)) * u k) =
        (u i / (1 + γ)) * ∑ k : Fin n, (u k) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [h1, h2, hnorm_sq]
    field_simp [h1γ_ne]
    ring
  · rw [finOneSumEquiv_inr, finOneSumEquiv_inr]
    simp only [pureBoostMatrix_zero_natAdd, pureBoostMatrix_natAdd_natAdd,
      (Fin.natAdd_injective n 1).eq_iff, minkowskiSign_natAdd, ← hγ_def]
    have hexpand : ∀ k : Fin n,
        ((if k = i then (1 : ℝ) else 0) + u k * u i / (1 + γ)) *
          ((if k = j then (1 : ℝ) else 0) + u k * u j / (1 + γ)) =
        (if k = i then (if k = j then (1 : ℝ) else 0) else 0) +
          (if k = i then u k * u j / (1 + γ) else 0) +
          (if k = j then u k * u i / (1 + γ) else 0) +
          (u i * u j / (1 + γ) ^ 2) * (u k) ^ 2 := by
      intro k
      by_cases hki : k = i <;> by_cases hkj : k = j
      · subst hki; simp only [hkj, ite_true]; field_simp [h1γ_ne]; ring
      · subst hki; simp only [hkj, ite_true, ite_false]; field_simp [h1γ_ne]; ring
      · subst hkj; simp only [hki, ite_true, ite_false]; field_simp [h1γ_ne]; ring
      · simp only [hki, hkj, ite_false]; field_simp [h1γ_ne]; ring
    simp_rw [hexpand, Finset.sum_add_distrib, ← Finset.mul_sum, hnorm_sq]
    have hs1 : (∑ k : Fin n, if k = i then (if k = j then (1 : ℝ) else 0) else 0) =
        if i = j then 1 else 0 := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [hki]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hs2 : (∑ k : Fin n, if k = i then u k * u j / (1 + γ) else 0) =
        u i * u j / (1 + γ) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [hki]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hs3 : (∑ k : Fin n, if k = j then u k * u i / (1 + γ) else 0) =
        u j * u i / (1 + γ) := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [hkj]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hs1, hs2, hs3]
    field_simp [h1γ_ne]
    ring

private lemma contDiff_finset_prod {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) :
    ContDiff ℝ ∞ (fun t ↦ ∏ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [contDiff_const]
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem pureBoostMatrix_det_eq_one (n : ℕ) (u : Fin n → ℝ) :
    (pureBoostMatrix n u).det = 1 := by
  let f : ℝ → ℝ := fun t ↦ (pureBoostMatrix n (t • u)).det
  have hf_cont : Continuous f := by
    refine ContDiff.continuous (n := ∞) (𝕜 := ℝ) ?_
    dsimp only [f]
    rw [show (fun t : ℝ ↦ (pureBoostMatrix n (t • u)).det) =
        fun t : ℝ ↦ ∑ σ : Equiv.Perm (Fin (1 + n)),
          (Equiv.Perm.sign σ : ℝ) * ∏ K, pureBoostMatrix n (t • u) (σ K) K by
      ext t; rw [Matrix.det_apply]; simp [Units.smul_def]]
    refine ContDiff.sum fun σ _ ↦ contDiff_const.mul <|
      contDiff_finset_prod Finset.univ fun K _ ↦ ?_
    have hγ_cd : ContDiff ℝ ∞ (fun t : ℝ ↦ massShellTimeCoord 1 (t • u)) :=
      (contDiff_massShellTimeCoord zero_lt_one).comp (contDiff_id.smul contDiff_const)
    obtain ⟨sI, hI⟩ := (finOneSumEquiv n).surjective (σ K)
    obtain ⟨sJ, hJ⟩ := (finOneSumEquiv n).surjective K
    rw [← hI, ← hJ]
    rcases sI with i0 | i <;> rcases sJ with j0 | j
    · rw [Subsingleton.elim i0 0, Subsingleton.elim j0 0, finOneSumEquiv_inl_zero]
      simpa using hγ_cd
    · rw [Subsingleton.elim i0 0, finOneSumEquiv_inl_zero, finOneSumEquiv_inr]
      simpa using contDiff_id.mul contDiff_const
    · rw [Subsingleton.elim j0 0, finOneSumEquiv_inr, finOneSumEquiv_inl_zero]
      simpa using contDiff_id.mul contDiff_const
    · rw [finOneSumEquiv_inr, finOneSumEquiv_inr]
      simp only [pureBoostMatrix_natAdd_natAdd, Pi.smul_apply, smul_eq_mul]
      refine contDiff_const.add <|
        ((contDiff_id.mul contDiff_const).mul (contDiff_id.mul contDiff_const)).div
          (contDiff_const.add hγ_cd) fun t ↦ ?_
      linarith [massShellTimeCoord_pos zero_lt_one (t • u)]
  have hf_sq : ∀ t : ℝ, f t = 1 ∨ f t = -1 := fun t ↦
    (abs_eq (by norm_num)).mp
      (abs_det_of_lorentz_orthog _ (pureBoostMatrix_lorentz_orthog n (t • u)))
  have hf0 : f 0 = 1 := by simp [f, pureBoostMatrix_zero]
  have hconst : f 1 = f 0 := by
    by_contra hne
    rcases hf_sq 1 with h1 | h1
    · exact hne (h1.trans hf0.symm)
    · have h0_lt : f 1 < 0 ∧ 0 < f 0 := ⟨by linarith, by linarith⟩
      obtain ⟨t₀, _, ht₀⟩ := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1)
        hf_cont.continuousOn ⟨h0_lt.1.le, h0_lt.2.le⟩
      rcases hf_sq t₀ with ht1 | ht1 <;> linarith
  simpa [f, hf0] using hconst

/-- Pure Lorentz boost `Λ(u) ∈ SO⁺(1, n)` as an element of `RestrictedLorentzGroup n`. -/
@[expose] def pureBoostRestricted (n : ℕ) (u : Fin n → ℝ) : RestrictedLorentzGroup n :=
  ⟨Matrix.GeneralLinearGroup.mk'' (pureBoostMatrix n u)
      (isUnit_iff_ne_zero.mpr (by rw [pureBoostMatrix_det_eq_one]; exact one_ne_zero)), by
    rw [mem_restrictedLorentzGroup_iff, mem_lorentzGroup_iff]
    exact ⟨pureBoostMatrix_lorentz_orthog n u, pureBoostMatrix_det_eq_one n u,
      massShellTimeCoord_pos zero_lt_one u⟩⟩

/-- Canonical pure-boost section `U^m_x M → SO⁺(M)` over `x` associated with a base restricted
frame `u₀ ∈ SO⁺_x(M)`: maps `v ∈ U^m_x M` to `u₀ · Λ(w / m)` whose timelike leg satisfies
`m • frameBasisVec _ 0 = v.1`. -/
@[expose] def boostToMassShellFrame {n : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
    {o : TauCeti.Manifold.Orientation I M (Fin (1 + n))}
    {m : ℝ} (hm : 0 < m) {x : M}
    (u₀ : RestrictedFrameFiber hg τ_or o x)
    (v : MassShellFiber τ_or m x) :
    RestrictedFrameBundle hg τ_or o :=
  let w : Fin n → ℝ := (massShellCoordHomeomorph hg u₀.isOrthochronousFrame hm).symm v
  frameRightAction ⟨x, u₀⟩ (pureBoostRestricted n (m⁻¹ • w))

@[simp]
theorem boostToMassShellFrame_fst {n : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
    {o : TauCeti.Manifold.Orientation I M (Fin (1 + n))}
    {m : ℝ} (hm : 0 < m) {x : M}
    (u₀ : RestrictedFrameFiber hg τ_or o x)
    (v : MassShellFiber τ_or m x) :
    (boostToMassShellFrame hm u₀ v).1 = x := rfl

theorem boostToMassShellFrame_vel {n : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
    {o : TauCeti.Manifold.Orientation I M (Fin (1 + n))}
    {m : ℝ} (hm : 0 < m) {x : M}
    (u₀ : RestrictedFrameFiber hg τ_or o x)
    (v : MassShellFiber τ_or m x) :
    m • frameBasisVec (boostToMassShellFrame hm u₀ v) 0 = v.1 := by
  let w : Fin n → ℝ := (massShellCoordHomeomorph hg u₀.isOrthochronousFrame hm).symm v
  have hv_eq : v.1 = u₀.1 (prependCoord (massShellTimeCoord m w) w) := by
    have happ := congrArg Subtype.val
      ((massShellCoordHomeomorph hg u₀.isOrthochronousFrame hm).apply_symm_apply v)
    rw [massShellCoordHomeomorph_apply_coe] at happ
    exact happ.symm
  change m • u₀.1 (pureBoostMatrix n (m⁻¹ • w) *ᵥ Pi.single 0 1) = v.1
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
  ext K
  obtain ⟨sK, rfl⟩ := (finOneSumEquiv n).surjective K
  rcases sK with k0 | i
  · rw [Subsingleton.elim k0 0, finOneSumEquiv_inl_zero]
    simp [Matrix.mulVec_single, hγ_scale]
  · rw [finOneSumEquiv_inr]
    simp only [Pi.smul_apply, Matrix.mulVec_single, Matrix.col_apply, pureBoostMatrix_natAdd_zero,
      prependCoord_natAdd, MulOpposite.op_one, one_smul, smul_eq_mul]
    exact mul_inv_cancel_left₀ hm.ne' (w i)

end PureBoost

/-! ### 2. Smooth Local Orthochronous Frame Parallel at `x₀` (`(∇ E_I)(x₀) = 0`) -/

section LocalParallelFrame

variable {n : ℕ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}

/-- Recursive Lorentzian Gram–Schmidt on a family of chart vectors `w : E → Fin (1 + n) → E`
with respect to `G_z = g.chartMetric x₀ z`, starting from `w_I(z) = v_I - Γ_{z₀}(z - z₀, v_I)` so
that at `z₀` every normalized leg `E_I` has `E_I(z₀) = v_I` and
`fderiv ℝ E_I z₀ u = -Γ_{z₀}(u, v_I)`. -/
private theorem exists_chart_parallel_orthochronousFrame
    (x₀ : M) {z₀ : E} (hz₀ : z₀ ∈ (extChartAt I x₀).target)
    (hint : z₀ ∈ interior (Set.range I))
    (v₀ : Fin (1 + n) → E)
    (hv₀_metric : ∀ I₁ J₁ : Fin (1 + n),
      g.chartMetric x₀ z₀ (v₀ I₁) (v₀ J₁) = minkowskiMetricMatrix n I₁ J₁) :
    ∃ (U_z : Set E) (E_z : E → Fin (1 + n) → E),
      IsOpen U_z ∧ z₀ ∈ U_z ∧ U_z ⊆ (extChartAt I x₀).target ∩ interior (Set.range I) ∧
      (∀ K : Fin (1 + n), ContDiffOn ℝ ∞ (fun z ↦ E_z z K) U_z) ∧
      (∀ z ∈ U_z, ∀ I₁ J₁ : Fin (1 + n),
        g.chartMetric x₀ z (E_z z I₁) (E_z z J₁) = minkowskiMetricMatrix n I₁ J₁) ∧
      (∀ K : Fin (1 + n), E_z z₀ K = v₀ K) ∧
      (∀ (K : Fin (1 + n)) (u : E),
        fderiv ℝ (fun z ↦ E_z z K) z₀ u = -chartChristoffelMap g x₀ z₀ u (v₀ K)) := by
  set ψ₀ := extChartAt I x₀
  have hy₀_src : ψ₀.symm z₀ ∈ ψ₀.source := ψ₀.map_target hz₀
  have hint_y₀ : ψ₀ (ψ₀.symm z₀) ∈ interior (Set.range I) := by rwa [ψ₀.right_inv hz₀]
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  have htarget_nhds : ψ₀.target ∈ 𝓝 z₀ := by
    rw [← nhdsWithin_eq_nhds.2 (mem_interior_iff_mem_nhds.1 hint)]
    exact extChartAt_target_mem_nhdsWithin_of_mem hz₀
  let D₀ : Set E := interior (ψ₀.target ∩ interior (Set.range I))
  have hD₀_open : IsOpen D₀ := isOpen_interior
  have hz₀_D₀ : z₀ ∈ D₀ := mem_interior_iff_mem_nhds.mpr
    (Filter.inter_mem htarget_nhds (isOpen_interior.mem_nhds hint))
  have hD₀_sub : D₀ ⊆ ψ₀.target ∩ interior (Set.range I) := interior_subset
  have hG_smooth : ContDiffOn ℝ ∞ (g.chartMetric x₀) D₀ :=
    (g.contDiffOn_chartMetric x₀).mono (hD₀_sub.trans Set.inter_subset_left)
  have hΓ_symm : ∀ a b : E,
      chartChristoffelMap g x₀ z₀ a b = chartChristoffelMap g x₀ z₀ b a :=
    christoffelMap_comm ((CovariantDerivative.isTorsionFree_iff_torsion_eq_zero _).2
      g.isLeviCivitaConnection_leviCivitaConnection.torsion)
      (Module.finBasis ℝ E) x₀ hy₀_src
  have hmc : ∀ u a b : E,
      fderiv ℝ (g.chartMetric x₀) z₀ u a b =
        g.chartMetric x₀ z₀ (chartChristoffelMap g x₀ z₀ u a) b +
          g.chartMetric x₀ z₀ a (chartChristoffelMap g x₀ z₀ u b) := by
    intro u a b
    have hm :=
      (g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible).fderiv_chartMetric_apply
        (Module.finBasis ℝ E) hy₀_src hint_y₀ u a b
    rw [ψ₀.right_inv hz₀] at hm
    change fderiv ℝ (g.chartMetric x₀) z₀ u a b =
      g.chartMetric x₀ z₀ (chartChristoffelMap g x₀ z₀ a u) b +
        g.chartMetric x₀ z₀ a (chartChristoffelMap g x₀ z₀ b u) at hm
    rw [hΓ_symm a u, hΓ_symm b u] at hm
    exact hm
  have hfderiv_G_pair : ∀ {A B : E → E},
      DifferentiableAt ℝ A z₀ → DifferentiableAt ℝ B z₀ →
      (∀ u : E, fderiv ℝ A z₀ u = -chartChristoffelMap g x₀ z₀ u (A z₀)) →
      (∀ u : E, fderiv ℝ B z₀ u = -chartChristoffelMap g x₀ z₀ u (B z₀)) →
      fderiv ℝ (fun z ↦ g.chartMetric x₀ z (A z) (B z)) z₀ = 0 := by
    intro A B hA hB hA' hB'
    have hG_diff : DifferentiableAt ℝ (g.chartMetric x₀) z₀ :=
      (hG_smooth.contDiffAt (hD₀_open.mem_nhds hz₀_D₀)).differentiableAt (by simp)
    have h1 : HasFDerivAt (fun z ↦ g.chartMetric x₀ z (A z))
        ((g.chartMetric x₀ z₀).comp (fderiv ℝ A z₀) +
          (fderiv ℝ (g.chartMetric x₀) z₀).flip (A z₀)) z₀ :=
      hG_diff.hasFDerivAt.clm_apply hA.hasFDerivAt
    have h2 : HasFDerivAt (fun z ↦ g.chartMetric x₀ z (A z) (B z))
        ((g.chartMetric x₀ z₀ (A z₀)).comp (fderiv ℝ B z₀) +
          (((g.chartMetric x₀ z₀).comp (fderiv ℝ A z₀) +
            (fderiv ℝ (g.chartMetric x₀) z₀).flip (A z₀))).flip (B z₀)) z₀ :=
      h1.clm_apply hB.hasFDerivAt
    rw [h2.fderiv]
    ext u
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, zero_apply, hA' u, hB' u, hmc u,
      map_neg, neg_apply]
    ring
  let w_raw : Fin (1 + n) → E → E := fun K z ↦
    v₀ K - (chartChristoffelMap g x₀ z₀).flip (v₀ K) (z - z₀)
  have hw_smooth : ∀ K, ContDiff ℝ ∞ (w_raw K) := fun K ↦
    contDiff_const.sub (((chartChristoffelMap g x₀ z₀).flip (v₀ K)).contDiff.comp
      (contDiff_id.sub contDiff_const))
  have hw_at : ∀ K, w_raw K z₀ = v₀ K := fun K ↦ by simp [w_raw]
  have hw_deriv : ∀ K u, fderiv ℝ (w_raw K) z₀ u = -chartChristoffelMap g x₀ z₀ u (v₀ K) := by
    intro K u
    let L_K : E →L[ℝ] E := (chartChristoffelMap g x₀ z₀).flip (v₀ K)
    have hsub : HasFDerivAt (fun z : E ↦ z - z₀) (ContinuousLinearMap.id ℝ E) z₀ :=
      (hasFDerivAt_id z₀).sub_const z₀
    have hd : HasFDerivAt (w_raw K) (0 - L_K.comp (ContinuousLinearMap.id ℝ E)) z₀ :=
      (hasFDerivAt_const (v₀ K) z₀).sub (L_K.hasFDerivAt.comp z₀ hsub)
    rw [hd.fderiv]
    simp [L_K, ContinuousLinearMap.flip_apply]
  have hind : ∀ m : ℕ, (hm_le : m ≤ 1 + n) →
      ∃ (U_m : Set E) (E_m : E → Fin m → E),
        IsOpen U_m ∧ z₀ ∈ U_m ∧ U_m ⊆ D₀ ∧
        (∀ i : Fin m, ContDiffOn ℝ ∞ (fun z ↦ E_m z i) U_m) ∧
        (∀ z ∈ U_m, ∀ i j : Fin m,
          g.chartMetric x₀ z (E_m z i) (E_m z j) =
            minkowskiMetricMatrix n ⟨i.1, by omega⟩ ⟨j.1, by omega⟩) ∧
        (∀ i : Fin m, E_m z₀ i = v₀ ⟨i.1, by omega⟩) ∧
        (∀ (i : Fin m) (u : E),
          fderiv ℝ (fun z ↦ E_m z i) z₀ u =
            -chartChristoffelMap g x₀ z₀ u (v₀ ⟨i.1, by omega⟩)) := by
    intro m hm_le
    induction m with
    | zero =>
      exact ⟨D₀, fun _ ↦ Fin.elim0, hD₀_open, hz₀_D₀, Subset.rfl,
        fun i ↦ Fin.elim0 i, fun _ _ i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
    | succ k ih =>
      obtain ⟨U_k, E_k, hUk_open, hz₀_Uk, hUk_sub, hEk_smooth, hEk_orth, hEk_at, hEk_deriv⟩ :=
        ih (Nat.le_of_succ_le hm_le)
      let K_idx : Fin (1 + n) := ⟨k, by omega⟩
      let ε_k : ℝ := minkowskiSign n K_idx
      have hε_sq : ε_k * ε_k = 1 := minkowskiSign_mul_self n K_idx
      let u_cand : E → E := fun z ↦
        w_raw K_idx z -
          ∑ r : Fin k,
            (minkowskiSign n ⟨r.1, by omega⟩ *
              g.chartMetric x₀ z (E_k z r) (w_raw K_idx z)) • E_k z r
      have hu_smooth : ContDiffOn ℝ ∞ u_cand U_k := by
        refine (hw_smooth K_idx).contDiffOn.sub (ContDiffOn.sum fun r _ ↦ ?_)
        have hpair_sm : ContDiffOn ℝ ∞
            (fun z ↦ g.chartMetric x₀ z (E_k z r) (w_raw K_idx z)) U_k :=
          ((hG_smooth.mono hUk_sub).clm_apply (hEk_smooth r)).clm_apply (hw_smooth K_idx).contDiffOn
        exact (contDiffOn_const.mul hpair_sm).smul (hEk_smooth r)
      have hpair_at_zero : ∀ r : Fin k,
          g.chartMetric x₀ z₀ (E_k z₀ r) (w_raw K_idx z₀) = 0 := by
        intro r
        rw [hEk_at r, hw_at K_idx, hv₀_metric]
        have hne : (⟨r.1, by omega⟩ : Fin (1 + n)) ≠ K_idx := by
          intro h; have := congrArg Fin.val h; dsimp [K_idx] at this; omega
        simp [minkowskiMetricMatrix_def, hne]
      have hpair_deriv_zero : ∀ r : Fin k,
          fderiv ℝ (fun z ↦ g.chartMetric x₀ z (E_k z r) (w_raw K_idx z)) z₀ = 0 := by
        intro r
        have hEr_diff : DifferentiableAt ℝ (fun z ↦ E_k z r) z₀ :=
          ((hEk_smooth r).contDiffAt (hUk_open.mem_nhds hz₀_Uk)).differentiableAt (by simp)
        refine hfderiv_G_pair hEr_diff
          ((hw_smooth K_idx).contDiffAt.differentiableAt (by simp)) ?_ ?_
        · intro u; rw [hEk_at r]; exact hEk_deriv r u
        · intro u; rw [hw_at K_idx]; exact hw_deriv K_idx u
      have hu_at : u_cand z₀ = v₀ K_idx := by
        dsimp only [u_cand]
        have hsum0 : (∑ r : Fin k,
            (minkowskiSign n ⟨r.1, by omega⟩ *
              g.chartMetric x₀ z₀ (E_k z₀ r) (w_raw K_idx z₀)) • E_k z₀ r) = 0 := by
          refine Finset.sum_eq_zero fun r _ ↦ ?_
          rw [hpair_at_zero r, mul_zero, zero_smul]
        rw [hsum0, sub_zero, hw_at]
      have hu_deriv : ∀ u : E,
          fderiv ℝ u_cand z₀ u = -chartChristoffelMap g x₀ z₀ u (v₀ K_idx) := by
        intro u
        have hsum_hd : HasFDerivAt
            (fun z ↦ ∑ r : Fin k,
              (minkowskiSign n ⟨r.1, by omega⟩ *
                g.chartMetric x₀ z (E_k z r) (w_raw K_idx z)) • E_k z r)
            (0 : E →L[ℝ] E) z₀ := by
          have h0_sum :
              (0 : E →L[ℝ] E) = ∑ _r ∈ (Finset.univ : Finset (Fin k)), (0 : E →L[ℝ] E) := by
            simp
          rw [h0_sum]
          refine HasFDerivAt.fun_sum fun r (_ : r ∈ Finset.univ) ↦ ?_
          let c_r : E → ℝ := fun z ↦
            minkowskiSign n ⟨r.1, by omega⟩ * g.chartMetric x₀ z (E_k z r) (w_raw K_idx z)
          have hc_at : c_r z₀ = 0 := by simp [c_r, hpair_at_zero r]
          have hp_diff : DifferentiableAt ℝ
              (fun z ↦ g.chartMetric x₀ z (E_k z r) (w_raw K_idx z)) z₀ :=
            ((((hG_smooth.mono hUk_sub).clm_apply (hEk_smooth r)).clm_apply
              (hw_smooth K_idx).contDiffOn).contDiffAt
              (hUk_open.mem_nhds hz₀_Uk)).differentiableAt (by simp)
          have hc_diff : DifferentiableAt ℝ c_r z₀ := hp_diff.const_mul _
          have hc_hd : HasFDerivAt c_r (0 : E →L[ℝ] ℝ) z₀ := by
            have hfd : fderiv ℝ c_r z₀ = 0 := by
              dsimp only [c_r]
              rw [fderiv_const_mul hp_diff, hpair_deriv_zero r, smul_zero]
            simpa [hfd] using hc_diff.hasFDerivAt
          have hEr_diff : DifferentiableAt ℝ (fun z ↦ E_k z r) z₀ :=
            ((hEk_smooth r).contDiffAt (hUk_open.mem_nhds hz₀_Uk)).differentiableAt (by simp)
          have hsmul_hd := (hc_hd.smul hEr_diff.hasFDerivAt).congr_of_eventuallyEq
            (f := fun z ↦ c_r z • E_k z r) (Filter.Eventually.of_forall fun _ ↦ rfl)
          simpa [hc_at] using hsmul_hd
        have hu_hd : HasFDerivAt u_cand (fderiv ℝ (w_raw K_idx) z₀ - 0) z₀ :=
          ((hw_smooth K_idx).contDiffAt.differentiableAt (by simp)).hasFDerivAt.sub hsum_hd
        rw [hu_hd.fderiv, sub_zero, hw_deriv K_idx u]
      have hu_ortho : ∀ z ∈ U_k, ∀ r : Fin k, g.chartMetric x₀ z (E_k z r) (u_cand z) = 0 := by
        intro z hz r
        simp only [u_cand, map_sub, map_sum, map_smul, smul_eq_mul, hEk_orth z hz]
        rw [Finset.sum_eq_single r]
        · simp only [minkowskiMetricMatrix_def, Matrix.diagonal_apply, ite_true]
          have hsq := minkowskiSign_mul_self n ⟨r.1, by omega⟩
          calc g.chartMetric x₀ z (E_k z r) (w_raw K_idx z) -
                minkowskiSign n ⟨r.1, by omega⟩ *
                  g.chartMetric x₀ z (E_k z r) (w_raw K_idx z) *
                  minkowskiSign n ⟨r.1, by omega⟩
              = (1 - minkowskiSign n ⟨r.1, by omega⟩ * minkowskiSign n ⟨r.1, by omega⟩) *
                  g.chartMetric x₀ z (E_k z r) (w_raw K_idx z) := by ring
            _ = 0 := by rw [hsq, sub_self, zero_mul]
        · intro s _ hsr
          have hne : (⟨r.1, by omega⟩ : Fin (1 + n)) ≠ ⟨s.1, by omega⟩ := by
            intro h
            have hv := congrArg (Fin.val : Fin (1 + n) → ℕ) h
            exact hsr (Fin.ext hv.symm)
          rw [minkowskiMetricMatrix_def, Matrix.diagonal_apply,
            ite_eq_right_iff.mpr fun h ↦ absurd h hne, mul_zero]
        · intro h; exact absurd (Finset.mem_univ r) h
      let q_norm : E → ℝ := fun z ↦ ε_k * g.chartMetric x₀ z (u_cand z) (u_cand z)
      have hq_smooth : ContDiffOn ℝ ∞ q_norm U_k :=
        contDiffOn_const.mul (((hG_smooth.mono hUk_sub).clm_apply hu_smooth).clm_apply hu_smooth)
      have hq_at : q_norm z₀ = 1 := by
        simp only [q_norm, hu_at, hv₀_metric, minkowskiMetricMatrix_def, Matrix.diagonal_apply,
          ite_true]
        exact hε_sq
      have hq_deriv : fderiv ℝ q_norm z₀ = 0 := by
        have hu_diff : DifferentiableAt ℝ u_cand z₀ :=
          (hu_smooth.contDiffAt (hUk_open.mem_nhds hz₀_Uk)).differentiableAt (by simp)
        have h0 := hfderiv_G_pair hu_diff hu_diff
          (fun u ↦ by rw [hu_at]; exact hu_deriv u)
          (fun u ↦ by rw [hu_at]; exact hu_deriv u)
        dsimp only [q_norm]
        rw [fderiv_const_mul (((((hG_smooth.mono hUk_sub).clm_apply hu_smooth).clm_apply
          hu_smooth).contDiffAt (hUk_open.mem_nhds hz₀_Uk)).differentiableAt (by simp)),
          h0, smul_zero]
      let U_next : Set E := U_k ∩ {z : E | 0 < q_norm z}
      have hUnext_open : IsOpen U_next :=
        hq_smooth.continuousOn.isOpen_inter_preimage hUk_open isOpen_Ioi
      have hz₀_Unext : z₀ ∈ U_next := by
        refine ⟨hz₀_Uk, ?_⟩
        change 0 < q_norm z₀
        rw [hq_at]
        exact zero_lt_one
      let E_last : E → E := fun z ↦ (Real.sqrt (q_norm z))⁻¹ • u_cand z
      have hElast_smooth : ContDiffOn ℝ ∞ E_last U_next := by
        have hsqrt_sm : ContDiffOn ℝ ∞ (fun z ↦ Real.sqrt (q_norm z)) U_next := by
          intro z hz
          have hz_pos : 0 < q_norm z := hz.2
          exact (Real.contDiffAt_sqrt hz_pos.ne').comp_contDiffWithinAt z
            ((hq_smooth z hz.1).mono Set.inter_subset_left)
        exact (hsqrt_sm.inv fun z hz ↦ (Real.sqrt_pos.mpr hz.2).ne').smul
          (hu_smooth.mono Set.inter_subset_left)
      have hElast_at : E_last z₀ = v₀ K_idx := by
        simp [E_last, hq_at, hu_at]
      have hElast_deriv : ∀ u : E,
          fderiv ℝ E_last z₀ u = -chartChristoffelMap g x₀ z₀ u (v₀ K_idx) := by
        intro u
        have hq_diff : DifferentiableAt ℝ q_norm z₀ :=
          (hq_smooth.contDiffAt (hUk_open.mem_nhds hz₀_Uk)).differentiableAt (by simp)
        have hq_ne : q_norm z₀ ≠ 0 := by rw [hq_at]; exact one_ne_zero
        have hsqrt_ne : Real.sqrt (q_norm z₀) ≠ 0 := by rw [hq_at, Real.sqrt_one]; exact one_ne_zero
        have hs := (Real.hasDerivAt_sqrt hq_ne).comp_hasFDerivAt z₀ hq_diff.hasFDerivAt
        have hscale_hd := ((hasDerivAt_inv hsqrt_ne).comp_hasFDerivAt z₀ hs).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ rfl)
        have hu_diff : DifferentiableAt ℝ u_cand z₀ :=
          (hu_smooth.contDiffAt (hUk_open.mem_nhds hz₀_Uk)).differentiableAt (by simp)
        have hprod := (hscale_hd.smul hu_diff.hasFDerivAt).congr_of_eventuallyEq
          (f := E_last) (Filter.Eventually.of_forall fun _ ↦ rfl)
        rw [hprod.fderiv]
        simp [hq_at, hq_deriv, hu_deriv u]
      refine ⟨U_next, fun z ↦ Fin.snoc (E_k z) (E_last z), hUnext_open, hz₀_Unext,
        Set.inter_subset_left.trans hUk_sub, ?_, ?_, ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ (fun r ↦ ?_) i
        · simpa [Fin.snoc_last] using hElast_smooth
        · simpa [Fin.snoc_castSucc] using (hEk_smooth r).mono Set.inter_subset_left
      · intro z hz i j
        refine Fin.lastCases ?_ (fun r ↦ ?_) i <;> refine Fin.lastCases ?_ (fun s ↦ ?_) j
        · simp only [Fin.snoc_last, E_last, map_smul, smul_apply, smul_eq_mul,
            minkowskiMetricMatrix_def, Matrix.diagonal_apply, ite_true]
          have hsq : Real.sqrt (q_norm z) ^ 2 = q_norm z := Real.sq_sqrt hz.2.le
          have hgu : g.chartMetric x₀ z (u_cand z) (u_cand z) = ε_k * q_norm z := by
            dsimp only [q_norm]
            calc g.chartMetric x₀ z (u_cand z) (u_cand z)
                = (ε_k * ε_k) * g.chartMetric x₀ z (u_cand z) (u_cand z) := by rw [hε_sq, one_mul]
              _ = ε_k * (ε_k * g.chartMetric x₀ z (u_cand z) (u_cand z)) := by ring
          rw [hgu]
          have hlast_eq : (⟨(Fin.last k).1, by omega⟩ : Fin (1 + n)) = K_idx := rfl
          rw [hlast_eq]
          change (Real.sqrt (q_norm z))⁻¹ * ((Real.sqrt (q_norm z))⁻¹ * (ε_k * q_norm z)) = ε_k
          calc (Real.sqrt (q_norm z))⁻¹ * ((Real.sqrt (q_norm z))⁻¹ * (ε_k * q_norm z))
              = ε_k * (q_norm z / (Real.sqrt (q_norm z) ^ 2)) := by ring
            _ = ε_k * (q_norm z / q_norm z) := by rw [hsq]
            _ = ε_k := by rw [div_self hz.2.ne', mul_one]
        · have hne : (⟨(Fin.last k).1, by omega⟩ : Fin (1 + n)) ≠ ⟨s.castSucc.1, by omega⟩ := by
            intro h
            have hv := congrArg Fin.val h
            simp at hv
            omega
          simp only [Fin.snoc_last, Fin.snoc_castSucc, E_last, map_smul, smul_apply, smul_eq_mul,
            minkowskiMetricMatrix_def, Matrix.diagonal_apply,
            ite_eq_right_iff.mpr fun h ↦ absurd h hne]
          have hsymm : g.chartMetric x₀ z (u_cand z) (E_k z s) =
              g.chartMetric x₀ z (E_k z s) (u_cand z) := by
            have hy_src : ψ₀.symm z ∈ ψ₀.source := ψ₀.map_target (hD₀_sub (hUk_sub hz.1)).1
            have hr1 := g.chartMetric_extChartAt_apply hy_src (u_cand z) (E_k z s)
            have hr2 := g.chartMetric_extChartAt_apply hy_src (E_k z s) (u_cand z)
            rw [ψ₀.right_inv (hD₀_sub (hUk_sub hz.1)).1] at hr1 hr2
            rw [hr1, hr2, g.apply_comm]
          rw [hsymm, hu_ortho z hz.1 s, mul_zero]
        · have hne : (⟨r.castSucc.1, by omega⟩ : Fin (1 + n)) ≠ ⟨(Fin.last k).1, by omega⟩ := by
            intro h
            have hv := congrArg Fin.val h
            simp at hv
            omega
          simp only [Fin.snoc_castSucc, Fin.snoc_last, E_last, map_smul, smul_eq_mul,
            minkowskiMetricMatrix_def, Matrix.diagonal_apply,
            ite_eq_right_iff.mpr fun h ↦ absurd h hne,
            hu_ortho z hz.1 r, mul_zero]
        · simpa [Fin.snoc_castSucc] using hEk_orth z hz.1 r s
      · intro i
        refine Fin.lastCases ?_ (fun r ↦ ?_) i
        · simpa [Fin.snoc_last] using hElast_at
        · simpa [Fin.snoc_castSucc] using hEk_at r
      · intro i u
        refine Fin.lastCases ?_ (fun r ↦ ?_) i
        · simpa [Fin.snoc_last] using hElast_deriv u
        · simpa [Fin.snoc_castSucc] using hEk_deriv r u
  obtain ⟨U_top, E_top, hU_open, hz₀_U, hU_sub, hE_smooth, hE_orth, hE_at, hE_deriv⟩ :=
    hind (1 + n) le_rfl
  exact ⟨U_top, E_top, hU_open, hz₀_U, hU_sub.trans hD₀_sub, hE_smooth, hE_orth, hE_at, hE_deriv⟩

/-- **Existence of a smooth local orthochronous frame synchronous at `x₀` (`(∇ E_I)(x₀) = 0`)**:
Around every interior point `x₀` of a boundaryless time-oriented Lorentzian manifold `(M, g, τ_or)`,
there exist an open neighborhood `U ⊆ (extChartAt I x₀).source` of `x₀` and smooth vector fields
`E_vec : Fin (1 + n) → ∀ y : M, TangentSpace I y` along `U` that form an orthochronous Lorentzian
orthonormal frame `(b_loc y : (Fin (1 + n) → ℝ) ≃ₗ[ℝ] TangentSpace I y)` at every `y ∈ U` and
satisfy `g.leviCivitaConnection (E_vec K) x₀ = 0` for all `K : Fin (1 + n)`. -/
theorem exists_local_parallel_orthochronousFrame [I.Boundaryless]
    (hg : IsLorentzianMetric n g) (τ_or : TimeOrientation g) (x₀ : M) :
    ∃ (U : Set M) (E_vec : Fin (1 + n) → (y : M) → TangentSpace I y)
      (b_loc : (y : M) → (Fin (1 + n) → ℝ) ≃ₗ[ℝ] TangentSpace I y),
      IsOpen U ∧ x₀ ∈ U ∧ U ⊆ (extChartAt I x₀).source ∧
      (∀ K : Fin (1 + n), ContMDiffOn I I.tangent ∞ (T% (E_vec K)) U) ∧
      (∀ y ∈ U, ∀ K : Fin (1 + n), b_loc y (Pi.single K 1) = E_vec K y) ∧
      (∀ y ∈ U, IsOrthochronousFrame τ_or n y (b_loc y)) ∧
      (∀ K : Fin (1 + n), g.leviCivitaConnection (E_vec K) x₀ = 0) := by
  set ψ₀ := extChartAt I x₀
  set e₀ := trivializationAt E (TangentSpace I) x₀
  let z₀ : E := ψ₀ x₀
  have hx₀_src : x₀ ∈ ψ₀.source := mem_extChartAt_source x₀
  have hz₀_tgt : z₀ ∈ ψ₀.target := ψ₀.map_source hx₀_src
  have hint : z₀ ∈ interior (Set.range I) := by
    rw [I.range_eq_univ, interior_univ]; trivial
  obtain ⟨b₀, hb₀⟩ := exists_orthochronousFrame hg τ_or x₀
  let v₀ : Fin (1 + n) → E := fun K ↦ e₀.continuousLinearMapAt ℝ x₀ (b₀ (Pi.single K 1))
  have hx₀_base : x₀ ∈ e₀.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x₀
  have hv₀_symm : ∀ K, e₀.symm x₀ (v₀ K) = b₀ (Pi.single K 1) := fun K ↦ by
    rw [← e₀.symmL_apply (R := ℝ) hx₀_base]
    exact e₀.symmL_continuousLinearMapAt hx₀_base _
  have hv₀_metric : ∀ I₁ J₁ : Fin (1 + n),
      g.chartMetric x₀ z₀ (v₀ I₁) (v₀ J₁) = minkowskiMetricMatrix n I₁ J₁ := by
    intro I₁ J₁
    rw [g.chartMetric_extChartAt_apply hx₀_src, hv₀_symm I₁, hv₀_symm J₁, hb₀.1 I₁ J₁]
  obtain ⟨U_z, E_z, hUz_open, hz₀_Uz, hUz_sub, hEz_smooth, hEz_orth, hEz_at, hEz_deriv⟩ :=
    exists_chart_parallel_orthochronousFrame x₀ hz₀_tgt hint v₀ hv₀_metric
  let E_raw : Fin (1 + n) → (y : M) → TangentSpace I y := fun K y ↦ e₀.symm y (E_z (ψ₀ y) K)
  have hEraw_x₀ : E_raw 0 x₀ = b₀ (Pi.single 0 1) := by
    dsimp only [E_raw, z₀]
    rw [hEz_at 0, hv₀_symm 0]
  have hU0_open : IsOpen (ψ₀.source ∩ ψ₀ ⁻¹' U_z) :=
    (continuousOn_extChartAt x₀).isOpen_inter_preimage (isOpen_extChartAt_source x₀) hUz_open
  have hx₀_U0 : x₀ ∈ ψ₀.source ∩ ψ₀ ⁻¹' U_z := ⟨hx₀_src, hz₀_Uz⟩
  have hEraw_smooth : ∀ K : Fin (1 + n),
      ContMDiffOn I I.tangent ∞ (T% (E_raw K)) (ψ₀.source ∩ ψ₀ ⁻¹' U_z) := by
    intro K y hy
    have hy_src : y ∈ (extChartAt I x₀).source := hy.1
    have hy_chart : y ∈ (chartAt H x₀).source := by rwa [← extChartAt_source I x₀]
    have hy_base : y ∈ e₀.baseSet := by
      rwa [TangentBundle.trivializationAt_baseSet]
    have hsec : ContMDiffAt I 𝓘(ℝ, E) ∞ (fun w ↦ E_z (ψ₀ w) K) y := by
      have hψ_sm : ContMDiffAt I 𝓘(ℝ, E) ∞ ψ₀ y :=
        (contMDiffOn_extChartAt (x := x₀) y hy_chart).contMDiffAt
          ((chartAt H x₀).open_source.mem_nhds hy_chart)
      have hEz_sm : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun z ↦ E_z z K) (ψ₀ y) :=
        ((hEz_smooth K).contDiffAt (hUz_open.mem_nhds hy.2)).contMDiffAt
      exact hEz_sm.comp y hψ_sm
    have hev : (fun w ↦ (e₀ ⟨w, E_raw K w⟩).2) =ᶠ[𝓝 y] fun w ↦ E_z (ψ₀ w) K := by
      filter_upwards [e₀.open_baseSet.mem_nhds hy_base] with w hw_base
      exact congrArg Prod.snd (e₀.apply_mk_symm hw_base _)
    exact ((e₀.contMDiffAt_section_iff hy_base).mpr
      (hsec.congr_of_eventuallyEq hev)).contMDiffWithinAt
  let pair_τ : M → ℝ := fun y ↦ g y (τ_or y) (E_raw 0 y)
  have hpair_cont : ContinuousOn pair_τ (ψ₀.source ∩ ψ₀ ⁻¹' U_z) := by
    intro y hy
    have hE0_at : ContMDiffAt I I.tangent ∞ (T% (E_raw 0)) y :=
      (hEraw_smooth 0 y hy).contMDiffAt (hU0_open.mem_nhds hy)
    have hclm :=
      (g.contMDiff.contMDiffAt.clm_bundle_apply τ_or.contMDiff.contMDiffAt).clm_bundle_apply hE0_at
    exact (contMDiffAt_totalSpace_iff.mp hclm).2.continuousAt.continuousWithinAt
  let U : Set M := (ψ₀.source ∩ ψ₀ ⁻¹' U_z) ∩ {y : M | pair_τ y < 0}
  have hU_open : IsOpen U := hpair_cont.isOpen_inter_preimage hU0_open isOpen_Iio
  have hx₀_U : x₀ ∈ U := by
    refine ⟨hx₀_U0, ?_⟩
    change pair_τ x₀ < 0
    dsimp only [pair_τ]
    rw [hEraw_x₀]
    exact ((isFutureTimelikeVector_iff _ _ _).mp hb₀.2).2
  have hU_sub_src : U ⊆ ψ₀.source := Set.inter_subset_left.trans Set.inter_subset_left
  have hortho_U : ∀ y ∈ U, ∃ b : (Fin (1 + n) → ℝ) ≃ₗ[ℝ] TangentSpace I y,
      (∀ K, b (Pi.single K 1) = E_raw K y) ∧ IsOrthochronousFrame τ_or n y b := by
    intro y hy
    have hy_src : y ∈ ψ₀.source := hy.1.1
    have hy_Uz : ψ₀ y ∈ U_z := hy.1.2
    have hmetric_y : ∀ I₁ J₁ : Fin (1 + n),
        g y (E_raw I₁ y) (E_raw J₁ y) = minkowskiMetricMatrix n I₁ J₁ := by
      intro I₁ J₁
      have hr := g.chartMetric_extChartAt_apply hy_src (E_z (ψ₀ y) I₁) (E_z (ψ₀ y) J₁)
      rw [← hr]
      exact hEz_orth (ψ₀ y) hy_Uz I₁ J₁
    have hli : LinearIndependent ℝ (fun K ↦ E_raw K y) := by
      refine linearIndependent_iff'.mpr fun s c hc K hKs ↦ ?_
      have hpair : g y (∑ L ∈ s, c L • E_raw L y) (E_raw K y) = 0 := by
        rw [hc, map_zero, zero_apply]
      rw [map_sum] at hpair
      simp only [FunLike.coe_sum, Finset.sum_apply, map_smul, FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul, hmetric_y, minkowskiMetricMatrix_def, Matrix.diagonal_apply] at hpair
      rw [Finset.sum_eq_single K] at hpair
      · simp only [ite_true] at hpair
        rcases K with ⟨_ | k, hk⟩
        · have h0 : c ⟨0, hk⟩ * (-1 : ℝ) = 0 := hpair
          linarith
        · change c ⟨k + 1, hk⟩ * 1 = 0 at hpair
          linarith
      · intro L _ hLK; simp [hLK]
      · intro hnK; exact absurd hKs hnK
    let bas : Module.Basis (Fin (1 + n)) ℝ (TangentSpace I y) :=
      basisOfLinearIndependentOfCardEqFinrank hli
        (by rw [Fintype.card_fin, finrank_tangentSpace_of_isLorentzianMetric hg y])
    have hbas_single : ∀ K : Fin (1 + n), bas.equivFun.symm (Pi.single K 1) = E_raw K y := by
      intro K
      rw [Module.Basis.equivFun_symm_apply, Finset.sum_eq_single K]
      · simp [bas]
      · intro L _ hLK
        rw [Pi.single_eq_of_ne hLK, zero_smul]
      · intro h; exact absurd (Finset.mem_univ K) h
    refine ⟨bas.equivFun.symm, hbas_single, ?_, ?_⟩
    · intro I₁ J₁
      rw [hbas_single I₁, hbas_single J₁, hmetric_y]
    · rw [hbas_single 0, isFutureTimelikeVector_iff]
      refine ⟨?_, hy.2⟩
      rw [hmetric_y 0 0]
      simp [minkowskiMetricMatrix_def, minkowskiSign_zero]
  classical
  let b_loc : (y : M) → (Fin (1 + n) → ℝ) ≃ₗ[ℝ] TangentSpace I y :=
    fun y ↦ if hy : y ∈ U then Classical.choose (hortho_U y hy)
      else canonicalOrthochronousFrame hg τ_or y
  refine ⟨U, E_raw, b_loc, hU_open, hx₀_U, hU_sub_src,
    fun K ↦ (hEraw_smooth K).mono Set.inter_subset_left,
    fun y hy K ↦ ?_, fun y hy ↦ ?_, fun K ↦ ?_⟩
  · dsimp only [b_loc]
    simp only [hy, ↓reduceDIte]
    exact (Classical.choose_spec (hortho_U y hy)).1 K
  · dsimp only [b_loc]
    simp only [hy, ↓reduceDIte]
    exact (Classical.choose_spec (hortho_U y hy)).2
  · have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
    ext w
    obtain ⟨u_E, rfl⟩ : ∃ u_E : E, e₀.symm x₀ u_E = w :=
      ⟨e₀.continuousLinearMapAt ℝ x₀ w, by
        rw [← e₀.symmL_apply (R := ℝ) hx₀_base]
        exact e₀.symmL_continuousLinearMapAt hx₀_base w⟩
    have hx₀_chart : x₀ ∈ (chartAt H x₀).source := mem_chart_source H x₀
    have hcoord_mdiff : MDifferentiableAt I 𝓘(ℝ, E) (fun y ↦ E_z (ψ₀ y) K) x₀ := by
      have hψ_sm : ContMDiffAt I 𝓘(ℝ, E) ∞ ψ₀ x₀ :=
        (contMDiffOn_extChartAt (x := x₀) x₀ hx₀_chart).contMDiffAt
          ((chartAt H x₀).open_source.mem_nhds hx₀_chart)
      have hEz_sm : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun z ↦ E_z z K) z₀ :=
        ((hEz_smooth K).contDiffAt (hUz_open.mem_nhds hz₀_Uz)).contMDiffAt
      exact (hEz_sm.comp x₀ hψ_sm).mdifferentiableAt (by simp)
    rw [covariantDerivative_symm_comp_apply_symm (Module.finBasis ℝ E)
      (g.leviCivitaConnection.isCovariantDerivativeOn (s := e₀.baseSet)) hx₀_base hcoord_mdiff u_E]
    have hmvf : mvfderiv I (fun y ↦ E_z (ψ₀ y) K) x₀ (e₀.symm x₀ u_E) =
        fderiv ℝ (fun z ↦ E_z z K) z₀ u_E := by
      have hEz_diff : DifferentiableAt ℝ (fun z ↦ E_z z K) z₀ :=
        ((hEz_smooth K).contDiffAt (hUz_open.mem_nhds hz₀_Uz)).differentiableAt (by simp)
      have hψ_mdiff : MDifferentiableAt I 𝓘(ℝ, E) ψ₀ x₀ :=
        mdifferentiableAt_extChartAt hx₀_chart
      have hmf_inv : mfderiv I 𝓘(ℝ, E) ψ₀ x₀ (e₀.symm x₀ u_E) = u_E := by
        have hid := TangentBundle.symmL_trivializationAt
          (𝕜 := ℝ) (E := E) (H := H) (M := M) (I := I) (x₀ := x₀)
          (extChartAt_source I x₀ ▸ hx₀_src)
        have hsymm : e₀.symmL ℝ x₀ u_E = e₀.symm x₀ u_E := e₀.symmL_apply (R := ℝ) hx₀_base u_E
        rw [← hsymm, hid]
        exact congrArg (fun L : E →L[ℝ] E ↦ L u_E)
          (mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm' hx₀_src)
      rw [mvfderiv_apply_eq_mfderiv_apply]
      change mfderiv I 𝓘(ℝ, E) ((fun z ↦ E_z z K) ∘ ψ₀) x₀ (e₀.symm x₀ u_E) = _
      rw [mfderiv_comp x₀ hEz_diff.mdifferentiableAt hψ_mdiff,
        ContinuousLinearMap.comp_apply, hmf_inv, mfderiv_eq_fderiv]
      rfl
    have hΓ_comm : christoffelMap (Module.finBasis ℝ E)
        (g.leviCivitaConnection.isCovariantDerivativeOn (s := e₀.baseSet)) x₀
        (E_z (ψ₀ x₀) K) u_E =
        chartChristoffelMap g x₀ z₀ u_E (v₀ K) := by
      have hc := christoffelMap_comm ((CovariantDerivative.isTorsionFree_iff_torsion_eq_zero _).2
        g.isLeviCivitaConnection_leviCivitaConnection.torsion)
        (Module.finBasis ℝ E) x₀ hx₀_src (E_z (ψ₀ x₀) K) u_E
      rw [hc, chartChristoffelMap_def]
      dsimp only [z₀]
      rw [extChartAt_to_inv x₀, hEz_at K]
    rw [hmvf, hEz_deriv K u_E, hΓ_comm, neg_add_cancel, ← e₀.symmL_apply (R := ℝ) hx₀_base,
      map_zero, zero_apply]

end LocalParallelFrame

end Papers.arxiv_2403_12270
