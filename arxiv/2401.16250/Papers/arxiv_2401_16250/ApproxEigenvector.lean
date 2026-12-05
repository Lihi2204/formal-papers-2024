module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Griebel, Tim Jahn, "Efficient
   solution of ill-posed integral equations through averaging", arXiv:2401.16250,
   https://arxiv.org/abs/2401.16250, DOI: https://doi.org/10.1093/imanum/draf038. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Order.Filter.Cofinite
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic
import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.Analysis.InnerProductSpace.Schmidt
import TauCeti.Analysis.Normed.Lp.Diagonal.Positive

/-!
# Approximate Eigenvectors of Compact Positive Operators

This module formalizes the spectral approximation estimates for compact positive self-adjoint
operators on a real Hilbert space (Lemma `\ref{lem1}` of Griebel and Jahn, 2025,
`arXiv:2401.16250`), together with spectral-subspace projection helpers and a concrete
infinite-dimensional witness on `lp (fun _ : ℕ ↦ ℝ) 2`.

## Main declarations

- `eigenSubspace`, `eigenSubspace_def`, `instCompleteSpaceEigenSubspace`, `eigenProj`,
  `eigenProj_def`: closed eigensubspace spanned by a subset of a Hilbert basis and its orthogonal
  projection.
- `hasSum_sq_eigenvalue_sub_mul_inner_sq`, `tsum_sq_eigenvalue_sub_mul_inner_sq`: Parseval identity
  for `‖K v - r • v‖²`.
- `tendsto_eigenvalues_zero`, `exists_min_abs_eigenvalue_sub`: eigenvalue convergence to `0` and
  existence of a closest eigenvalue to `r > 0`.
- `norm_mul_sInf_abs_eigenvalue_sub_le`, `sInf_abs_eigenvalue_sub_le_div`: distance bound from `r`
  to the spectrum in terms of `‖K v - r • v‖ / ‖v‖`.
- `inner_eigenProj_eq_tsum`, `norm_sub_eigenProj_sq_eq`, `inner_eigenProj_le_norm_sq`,
  `eigenProj_eq_self_of_univ`: Parseval and norm-splitting identities for `eigenProj`.
- `inner_eigenProj_ge_of_spectral_gap`, `norm_sub_eigenProj_sq_le_of_spectral_gap`: spectral-gap
  projection bounds for arbitrary index subsets.
- `approx_eigenvector_proj_bound`: exact projection dichotomy and lower bound for the minimizing
  eigengroup.
- `invSuccDiagOp`, `invSuccDiagOp_def`, `isCompactOperator_invSuccDiagOp`,
  `isSelfAdjoint_invSuccDiagOp`, `invSuccDiagOp_apply_stdBasis`, `approx_eigenvector_witness_l2`:
  concrete infinite-dimensional witness on `lp (fun _ : ℕ ↦ ℝ) 2`.

## Source correspondence

- `\label{lem1}`, `\eqref{lem1:e01}`, `\eqref{lem1:e02}`:
  `sInf_abs_eigenvalue_sub_le_div`, `approx_eigenvector_proj_bound`
- Helper for `\label{lem002}` (`\eqref{lem002:e2}`):
  `inner_eigenProj_ge_of_spectral_gap`

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_16250

open Filter Topology ContinuousLinearMap
open scoped BigOperators InnerProductSpace Real NNReal

section EigenSubspaceAndProj

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Closed subspace spanned by the Hilbert basis vectors indexed by `I : Set ℕ`. -/
def eigenSubspace (b : HilbertBasis ℕ ℝ E) (I : Set ℕ) : Submodule ℝ E :=
  (Submodule.span ℝ (b '' I)).topologicalClosure

/-- Definitional unfolding of `eigenSubspace`. -/
theorem eigenSubspace_def (b : HilbertBasis ℕ ℝ E) (I : Set ℕ) :
    eigenSubspace b I = (Submodule.span ℝ (b '' I)).topologicalClosure := by rfl

/-- `eigenSubspace b I` is complete because it is a topological closure in a complete space. -/
instance instCompleteSpaceEigenSubspace [CompleteSpace E] (b : HilbertBasis ℕ ℝ E) (I : Set ℕ) :
    CompleteSpace (eigenSubspace b I) := by
  rw [eigenSubspace_def]; exact (Submodule.isClosed_topologicalClosure _).completeSpace_coe

variable [CompleteSpace E]

/-- Orthogonal projection onto `eigenSubspace b I`, viewed as a continuous linear endomorphism of
`E`. -/
def eigenProj (b : HilbertBasis ℕ ℝ E) (I : Set ℕ) : E →L[ℝ] E :=
  (eigenSubspace b I).subtypeL.comp (eigenSubspace b I).orthogonalProjectionOnto

/-- Definitional unfolding of `eigenProj`. -/
theorem eigenProj_def (b : HilbertBasis ℕ ℝ E) (I : Set ℕ) :
    eigenProj b I =
      (eigenSubspace b I).subtypeL.comp (eigenSubspace b I).orthogonalProjectionOnto := by rfl

theorem eigenProj_eq_starProjection (b : HilbertBasis ℕ ℝ E) (I : Set ℕ) :
    eigenProj b I = (eigenSubspace b I).starProjection := by rfl

@[simp]
theorem eigenProj_apply_mem (b : HilbertBasis ℕ ℝ E) (I : Set ℕ) (v : E) :
    eigenProj b I v ∈ eigenSubspace b I := by
  rw [eigenProj_eq_starProjection]; exact (eigenSubspace b I).starProjection_apply_mem v

@[simp]
theorem eigenProj_apply_basis_of_mem (b : HilbertBasis ℕ ℝ E) {I : Set ℕ} {i : ℕ} (hi : i ∈ I) :
    eigenProj b I (b i) = b i := by
  rw [eigenProj_eq_starProjection, Submodule.starProjection_eq_self_iff]
  exact (Submodule.span ℝ (b '' I)).le_topologicalClosure (Submodule.subset_span ⟨i, hi, rfl⟩)

@[simp]
theorem eigenProj_apply_basis_of_notMem (b : HilbertBasis ℕ ℝ E) {I : Set ℕ} {i : ℕ}
    (hi : i ∉ I) : eigenProj b I (b i) = 0 := by
  rw [eigenProj_eq_starProjection, Submodule.starProjection_apply_eq_zero_iff]
  have hmem : b i ∈ (Submodule.span ℝ (b '' I))ᗮ := by
    rw [Submodule.mem_orthogonal]
    rintro u hu
    refine Submodule.span_induction (p := fun w _ ↦ ⟪w, b i⟫_ℝ = 0) ?_ (by simp)
      (fun _ _ _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
      (fun a _ _ hx ↦ by rw [inner_smul_left, starRingEnd_apply, star_trivial, hx, mul_zero]) hu
    rintro _ ⟨j, hj, rfl⟩
    exact b.orthonormal.inner_eq_zero fun hji ↦ hi (hji ▸ hj)
  rwa [eigenSubspace_def, ← Submodule.orthogonal_orthogonal_eq_closure,
    Submodule.orthogonal_orthogonal]

@[simp]
theorem eigenProj_eq_self_of_univ (b : HilbertBasis ℕ ℝ E) {I : Set ℕ} (hI : I = Set.univ)
    (v : E) : eigenProj b I v = v := by
  subst hI
  rw [eigenProj_eq_starProjection, Submodule.starProjection_eq_self_iff, eigenSubspace_def,
    Set.image_univ, b.dense_span]
  trivial

/-- Orthogonal decomposition `⟪v, eigenProj b I v⟫_ℝ = ∑' i : I, ⟪v, b i⟫_ℝ ^ 2`. -/
theorem inner_eigenProj_eq_tsum (b : HilbertBasis ℕ ℝ E) (I : Set ℕ) (v : E) :
    ⟪v, eigenProj b I v⟫_ℝ = ∑' i : I, ⟪v, b i⟫_ℝ ^ 2 := by
  classical
  have hhas : HasSum (fun i : ℕ ↦ ⟪v, b i⟫_ℝ * ⟪b i, eigenProj b I v⟫_ℝ)
      ⟪v, eigenProj b I v⟫_ℝ :=
    b.hasSum_inner_mul_inner v (eigenProj b I v)
  have hterm : ∀ i : ℕ, ⟪v, b i⟫_ℝ * ⟪b i, eigenProj b I v⟫_ℝ =
      I.indicator (fun j ↦ ⟪v, b j⟫_ℝ ^ 2) i := by
    intro i
    rw [eigenProj_eq_starProjection, ← (eigenSubspace b I).inner_starProjection_left_eq_right,
      ← eigenProj_eq_starProjection]
    by_cases hi : i ∈ I
    · rw [eigenProj_apply_basis_of_mem b hi, Set.indicator_of_mem hi, real_inner_comm, sq]
    · rw [eigenProj_apply_basis_of_notMem b hi, Set.indicator_of_notMem hi, inner_zero_left,
        mul_zero]
  have hhas_ind : HasSum (I.indicator (fun j ↦ ⟪v, b j⟫_ℝ ^ 2)) ⟪v, eigenProj b I v⟫_ℝ :=
    hhas.congr_fun fun i ↦ (hterm i).symm
  exact (hasSum_subtype_iff_indicator.mpr hhas_ind).tsum_eq.symm

/-- Pythagorean identity `‖v - eigenProj b I v‖ ^ 2 = ‖v‖ ^ 2 - ⟪v, eigenProj b I v⟫_ℝ`. -/
theorem norm_sub_eigenProj_sq_eq (b : HilbertBasis ℕ ℝ E) (I : Set ℕ) (v : E) :
    ‖v - eigenProj b I v‖ ^ 2 = ‖v‖ ^ 2 - ⟪v, eigenProj b I v⟫_ℝ := by
  have horth : ⟪v - eigenProj b I v, eigenProj b I v⟫_ℝ = 0 := by
    rw [eigenProj_eq_starProjection]
    exact (eigenSubspace b I).starProjection_inner_eq_zero v _
      ((eigenSubspace b I).starProjection_apply_mem v)
  have hpyth : ‖v‖ ^ 2 = ‖v - eigenProj b I v‖ ^ 2 + ‖eigenProj b I v‖ ^ 2 := by
    conv_lhs => rw [← sub_add_cancel v (eigenProj b I v)]
    simpa [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  have hinner : ⟪v, eigenProj b I v⟫_ℝ = ‖eigenProj b I v‖ ^ 2 := by
    calc ⟪v, eigenProj b I v⟫_ℝ
        = ⟪(v - eigenProj b I v) + eigenProj b I v, eigenProj b I v⟫_ℝ := by
          rw [sub_add_cancel]
      _ = ⟪v - eigenProj b I v, eigenProj b I v⟫_ℝ + ⟪eigenProj b I v, eigenProj b I v⟫_ℝ :=
          inner_add_left _ _ _
      _ = ‖eigenProj b I v‖ ^ 2 := by
          rw [horth, zero_add, real_inner_self_eq_norm_sq]
  linarith

/-- Upper bound `⟪v, eigenProj b I v⟫_ℝ ≤ ‖v‖ ^ 2`. -/
theorem inner_eigenProj_le_norm_sq (b : HilbertBasis ℕ ℝ E) (I : Set ℕ) (v : E) :
    ⟪v, eigenProj b I v⟫_ℝ ≤ ‖v‖ ^ 2 := by
  have := norm_sub_eigenProj_sq_eq b I v
  linarith [sq_nonneg ‖v - eigenProj b I v‖]

end EigenSubspaceAndProj

section ParsevalAndSpectrum

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Parseval identity for `(K - r I) v` when `K` diagonalizes in `b` with eigenvalues `μ`:
`HasSum (fun i ↦ (μ i - r) ^ 2 * ⟪v, b i⟫_ℝ ^ 2) (‖K v - r • v‖ ^ 2)`. -/
theorem hasSum_sq_eigenvalue_sub_mul_inner_sq (K : E →L[ℝ] E) (b : HilbertBasis ℕ ℝ E)
    (μ : ℕ → ℝ) (hK_eig : ∀ i, K (b i) = μ i • b i) (r : ℝ) (v : E) :
    HasSum (fun i ↦ (μ i - r) ^ 2 * ⟪v, b i⟫_ℝ ^ 2) (‖K v - r • v‖ ^ 2) := by
  let T : E →L[ℝ] E := K - r • ContinuousLinearMap.id ℝ E
  have hT_orth : Pairwise fun i j ↦ ⟪T (b i), T (b j)⟫_ℝ = 0 := by
    intro i j hij
    have hTi : T (b i) = (μ i - r) • b i := by
      simp [T, hK_eig i, sub_smul]
    have hTj : T (b j) = (μ j - r) • b j := by
      simp [T, hK_eig j, sub_smul]
    rw [hTi, hTj, inner_smul_left, inner_smul_right, b.orthonormal.inner_eq_zero hij]
    simp
  have hparse := b.hasSum_norm_sq_inner_mul_norm_sq_apply hT_orth v
  have hTv : T v = K v - r • v := by simp [T]
  rw [hTv] at hparse
  refine hparse.congr_fun fun i ↦ ?_
  have hTi : T (b i) = (μ i - r) • b i := by simp [T, hK_eig i, sub_smul]
  rw [hTi, norm_smul, Real.norm_eq_abs, b.orthonormal.1 i, mul_one, sq_abs, real_inner_comm,
    Real.norm_eq_abs, sq_abs, mul_comm]

/-- `tsum` form of `hasSum_sq_eigenvalue_sub_mul_inner_sq`. -/
theorem tsum_sq_eigenvalue_sub_mul_inner_sq (K : E →L[ℝ] E) (b : HilbertBasis ℕ ℝ E)
    (μ : ℕ → ℝ) (hK_eig : ∀ i, K (b i) = μ i • b i) (r : ℝ) (v : E) :
    ∑' i, (μ i - r) ^ 2 * ⟪v, b i⟫_ℝ ^ 2 = ‖K v - r • v‖ ^ 2 :=
  (hasSum_sq_eigenvalue_sub_mul_inner_sq K b μ hK_eig r v).tsum_eq

/-- The eigenvalues `(μ i)` of a compact operator along an orthonormal basis `b` satisfy
`μ i → 0` as `i → ∞`. -/
theorem tendsto_eigenvalues_zero {K : E →L[ℝ] E} (hK : IsCompactOperator K)
    {b : HilbertBasis ℕ ℝ E} {μ : ℕ → ℝ} (hK_eig : ∀ i, K (b i) = μ i • b i) :
    Tendsto μ atTop (𝓝 0) := by
  have hnorm : Tendsto (fun i ↦ ‖K (b i)‖) cofinite (𝓝 0) :=
    b.orthonormal.tendsto_norm_apply_cofinite hK
  rw [Nat.cofinite_eq_atTop] at hnorm
  have heq : (fun i ↦ ‖K (b i)‖) = fun i ↦ |μ i| := by
    ext i
    rw [hK_eig i, norm_smul, Real.norm_eq_abs, b.orthonormal.1 i, mul_one]
  rw [heq] at hnorm
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm

/-- For any compact positive-eigenvalue operator `K` diagonalized by `(b, μ)` and any `r > 0`,
there exists an index `i₀` minimizing `|μ i - r|` over `i : ℕ`. -/
theorem exists_min_abs_eigenvalue_sub {K : E →L[ℝ] E} (hK : IsCompactOperator K)
    {b : HilbertBasis ℕ ℝ E} {μ : ℕ → ℝ} (hK_eig : ∀ i, K (b i) = μ i • b i)
    (hμ : ∀ i, 0 ≤ μ i) {r : ℝ} (hr : 0 < r) :
    ∃ i₀ : ℕ, ∀ i : ℕ, |μ i₀ - r| ≤ |μ i - r| := by
  have hlim : Tendsto μ atTop (𝓝 0) := tendsto_eigenvalues_zero hK hK_eig
  by_cases hhit : ∃ j : ℕ, 0 < μ j ∧ μ j < 2 * r
  · obtain ⟨j, hj_pos, hj_lt⟩ := hhit
    have hδ : 0 < r - |μ j - r| := by
      have habs : |μ j - r| < r := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
      linarith
    have hev : ∀ᶠ i in atTop, μ i < r - |μ j - r| := hlim.eventually (gt_mem_nhds hδ)
    rw [eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    let M := max N j
    let s := Finset.range (M + 1)
    have hs : s.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos M)⟩
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image s (fun i ↦ |μ i - r|) hs
    refine ⟨i₀, fun i ↦ ?_⟩
    rcases lt_or_ge i (M + 1) with hi | hi
    · exact hi₀ i (Finset.mem_range.mpr hi)
    · have hiN : N ≤ i := (le_max_left N j).trans (Nat.le_of_lt hi)
      have hμi : μ i < r - |μ j - r| := hN i hiN
      have hir : |μ i - r| = r - μ i := by
        rw [abs_of_neg (by linarith [abs_nonneg (μ j - r)])]
        linarith
      have hj_mem : j ∈ s := Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_right N j))
      calc |μ i₀ - r| ≤ |μ j - r| := hi₀ j hj_mem
        _ ≤ r - μ i := by linarith
        _ = |μ i - r| := hir.symm
  · push Not at hhit
    have hev : ∀ᶠ i in atTop, μ i < 2 * r := hlim.eventually (gt_mem_nhds (by positivity))
    rw [eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    let s := Finset.range (N + 1)
    have hs : s.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image s (fun i ↦ |μ i - r|) hs
    refine ⟨i₀, fun i ↦ ?_⟩
    rcases lt_or_ge i (N + 1) with hi | hi
    · exact hi₀ i (Finset.mem_range.mpr hi)
    · have hiN : N ≤ i := Nat.le_of_lt hi
      have hμi_zero : μ i = 0 := le_antisymm (by
        by_contra hgt
        push Not at hgt
        exact (hN i hiN).not_ge (hhit i hgt)) (hμ i)
      have hμN_zero : μ N = 0 := le_antisymm (by
        by_contra hgt
        push Not at hgt
        exact (hN N le_rfl).not_ge (hhit N hgt)) (hμ N)
      have hN_mem : N ∈ s := Finset.mem_range.mpr (Nat.lt_succ_self N)
      calc |μ i₀ - r| ≤ |μ N - r| := hi₀ N hN_mem
        _ = |μ i - r| := by rw [hμN_zero, hμi_zero]

/-- Scaled distance bound (Lemma \ref{lem1}, eq. \eqref{lem1:e01}):
`‖v‖ * sInf (Set.range (fun i ↦ |μ i - r|)) ≤ ε` when `‖K v - r • v‖ ≤ ε`. -/
theorem norm_mul_sInf_abs_eigenvalue_sub_le (K : E →L[ℝ] E) (b : HilbertBasis ℕ ℝ E)
    (μ : ℕ → ℝ) (hK_eig : ∀ i, K (b i) = μ i • b i) (r : ℝ) {v : E} {ε : ℝ}
    (hε : 0 ≤ ε) (hv_approx : ‖K v - r • v‖ ≤ ε) :
    ‖v‖ * sInf (Set.range (fun i ↦ |μ i - r|)) ≤ ε := by
  let d : ℝ := sInf (Set.range (fun i ↦ |μ i - r|))
  have hbdd : BddBelow (Set.range (fun i ↦ |μ i - r|)) :=
    ⟨0, by rintro _ ⟨i, rfl⟩; exact abs_nonneg _⟩
  have hd_nonneg : 0 ≤ d := le_csInf ⟨|μ 0 - r|, ⟨0, rfl⟩⟩ fun _ ⟨i, hi⟩ ↦ hi ▸ abs_nonneg _
  have hd_le : ∀ i : ℕ, d ≤ |μ i - r| := fun i ↦ csInf_le hbdd ⟨i, rfl⟩
  have hparse_v : HasSum (fun i ↦ ⟪v, b i⟫_ℝ ^ 2) (‖v‖ ^ 2) := by
    simpa only [real_inner_comm, Real.norm_eq_abs, sq_abs] using b.hasSum_norm_sq_inner v
  have hparse_Kv := hasSum_sq_eigenvalue_sub_mul_inner_sq K b μ hK_eig r v
  have hle_hasSum : d ^ 2 * ‖v‖ ^ 2 ≤ ‖K v - r • v‖ ^ 2 := by
    have hmul := hparse_v.mul_left (d ^ 2)
    refine hasSum_le (fun i ↦ ?_) hmul hparse_Kv
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [← sq_abs (μ i - r)]
    exact pow_le_pow_left₀ hd_nonneg (hd_le i) 2
  have hsq : (‖v‖ * d) ^ 2 ≤ ε ^ 2 := by
    calc (‖v‖ * d) ^ 2 = d ^ 2 * ‖v‖ ^ 2 := by ring
      _ ≤ ‖K v - r • v‖ ^ 2 := hle_hasSum
      _ ≤ ε ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv_approx 2
  exact (pow_le_pow_iff_left₀ (mul_nonneg (norm_nonneg _) hd_nonneg) hε two_ne_zero).mp hsq

/-- Spectrum distance bound (Lemma \ref{lem1}, eq. \eqref{lem1:e01}):
`sInf (Set.range (fun i ↦ |μ i - r|)) ≤ ε / ‖v‖` when `v ≠ 0` and `‖K v - r • v‖ ≤ ε`. -/
theorem sInf_abs_eigenvalue_sub_le_div (K : E →L[ℝ] E) (b : HilbertBasis ℕ ℝ E)
    (μ : ℕ → ℝ) (hK_eig : ∀ i, K (b i) = μ i • b i) (r : ℝ) {v : E} {ε : ℝ}
    (hv : v ≠ 0) (hε : 0 ≤ ε) (hv_approx : ‖K v - r • v‖ ≤ ε) :
    sInf (Set.range (fun i ↦ |μ i - r|)) ≤ ε / ‖v‖ := by
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  rw [le_div_iff₀ hv_pos, mul_comm]
  exact norm_mul_sInf_abs_eigenvalue_sub_le K b μ hK_eig r hε hv_approx

end ParsevalAndSpectrum

section SpectralGapAndLemma1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Flexible spectral-gap lower bound on the projected inner product `⟪v, eigenProj b I v⟫_ℝ`:
for any index subset `I : Set ℕ` and any `c > 0` with `∀ i ∉ I, c ≤ |μ i - r|`, if
`‖K v - r • v‖ ≤ ε`, then `‖v‖ ^ 2 - ε ^ 2 / c ^ 2 ≤ ⟪v, eigenProj b I v⟫_ℝ`. -/
theorem inner_eigenProj_ge_of_spectral_gap (K : E →L[ℝ] E) (b : HilbertBasis ℕ ℝ E)
    (μ : ℕ → ℝ) (hK_eig : ∀ i, K (b i) = μ i • b i) {r c ε : ℝ}
    (hc : 0 < c) {I : Set ℕ} (hgap : ∀ i ∉ I, c ≤ |μ i - r|)
    {v : E} (_hε : 0 ≤ ε) (hv_approx : ‖K v - r • v‖ ≤ ε) :
    ‖v‖ ^ 2 - ε ^ 2 / c ^ 2 ≤ ⟪v, eigenProj b I v⟫_ℝ := by
  classical
  have hv_sum : Summable (fun i : ℕ ↦ ⟪v, b i⟫_ℝ ^ 2) := by
    simpa only [real_inner_comm, Real.norm_eq_abs, sq_abs] using b.summable_norm_sq_inner v
  have hparse_v : ∑' i : ℕ, ⟪v, b i⟫_ℝ ^ 2 = ‖v‖ ^ 2 := by
    simpa only [real_inner_comm, Real.norm_eq_abs, sq_abs] using b.tsum_norm_sq_inner v
  have hsplit : (∑' i : I, ⟪v, b i⟫_ℝ ^ 2) + ∑' i : (Iᶜ : Set ℕ), ⟪v, b i⟫_ℝ ^ 2 =
      ∑' i : ℕ, ⟪v, b i⟫_ℝ ^ 2 :=
    hv_sum.tsum_subtype_add_tsum_subtype_compl I
  have hparse_Kv := hasSum_sq_eigenvalue_sub_mul_inner_sq K b μ hK_eig r v
  have hKv_le : ‖K v - r • v‖ ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv_approx 2
  have hcompl_mul : c ^ 2 * ∑' i : (Iᶜ : Set ℕ), ⟪v, b i⟫_ℝ ^ 2 ≤ ‖K v - r • v‖ ^ 2 := by
    have hsub_sum : HasSum (fun i : (Iᶜ : Set ℕ) ↦ c ^ 2 * ⟪v, b i⟫_ℝ ^ 2)
        (c ^ 2 * ∑' i : (Iᶜ : Set ℕ), ⟪v, b i⟫_ℝ ^ 2) :=
      ((hv_sum.subtype (· ∈ Iᶜ)).hasSum).mul_left (c ^ 2)
    have hind_has : HasSum (Iᶜ.indicator (fun i ↦ (μ i - r) ^ 2 * ⟪v, b i⟫_ℝ ^ 2))
        (∑' i : (Iᶜ : Set ℕ), (μ i - r) ^ 2 * ⟪v, b i⟫_ℝ ^ 2) :=
      hasSum_subtype_iff_indicator.mp (hparse_Kv.summable.subtype (· ∈ Iᶜ)).hasSum
    have hle_compl : c ^ 2 * ∑' i : (Iᶜ : Set ℕ), ⟪v, b i⟫_ℝ ^ 2 ≤
        ∑' i : (Iᶜ : Set ℕ), (μ i - r) ^ 2 * ⟪v, b i⟫_ℝ ^ 2 := by
      refine hasSum_le (fun i ↦ ?_) hsub_sum (hparse_Kv.summable.subtype (· ∈ Iᶜ)).hasSum
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [← sq_abs (μ i - r)]
      exact pow_le_pow_left₀ hc.le (hgap i i.2) 2
    have hle_full : ∑' i : (Iᶜ : Set ℕ), (μ i - r) ^ 2 * ⟪v, b i⟫_ℝ ^ 2 ≤ ‖K v - r • v‖ ^ 2 := by
      refine hasSum_le (fun i ↦ ?_) hind_has hparse_Kv
      by_cases hi : i ∈ Iᶜ
      · rw [Set.indicator_of_mem hi]
      · rw [Set.indicator_of_notMem hi]
        exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
    exact hle_compl.trans hle_full
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
  have hcompl_bound : ∑' i : (Iᶜ : Set ℕ), ⟪v, b i⟫_ℝ ^ 2 ≤ ε ^ 2 / c ^ 2 := by
    rw [le_div_iff₀ hc2, mul_comm]
    exact hcompl_mul.trans hKv_le
  rw [inner_eigenProj_eq_tsum]
  linarith [hsplit, hparse_v]

/-- Equivalent squared-residual projection bound: under the hypotheses of
`inner_eigenProj_ge_of_spectral_gap`, `‖v - eigenProj b I v‖ ^ 2 ≤ ε ^ 2 / c ^ 2`. -/
theorem norm_sub_eigenProj_sq_le_of_spectral_gap (K : E →L[ℝ] E) (b : HilbertBasis ℕ ℝ E)
    (μ : ℕ → ℝ) (hK_eig : ∀ i, K (b i) = μ i • b i) {r c ε : ℝ}
    (hc : 0 < c) {I : Set ℕ} (hgap : ∀ i ∉ I, c ≤ |μ i - r|)
    {v : E} (_hε : 0 ≤ ε) (hv_approx : ‖K v - r • v‖ ≤ ε) :
    ‖v - eigenProj b I v‖ ^ 2 ≤ ε ^ 2 / c ^ 2 := by
  have hε_nonneg : 0 ≤ ε := (norm_nonneg (K v - r • v)).trans hv_approx
  have h := inner_eigenProj_ge_of_spectral_gap K b μ hK_eig hc hgap hε_nonneg hv_approx
  rw [norm_sub_eigenProj_sq_eq]
  linarith

omit [CompleteSpace E] in
/-- Helper: if `I = {i : ℕ | ∀ j, |μ i - r| ≤ |μ j - r|}` is not `Set.univ`, then under
`IsCompactOperator K`, `0 ≤ μ i`, and `0 < r`, the complementary gap
`c = sInf ((fun i ↦ |μ i - r|) '' Iᶜ)` is strictly positive and attained. -/
private lemma exists_min_compl_of_ne_univ {K : E →L[ℝ] E} (hK : IsCompactOperator K)
    {b : HilbertBasis ℕ ℝ E} {μ : ℕ → ℝ} (hK_eig : ∀ i, K (b i) = μ i • b i)
    (hμ : ∀ i, 0 ≤ μ i) {r : ℝ} (hr : 0 < r)
    {I : Set ℕ} (hI_def : I = {i : ℕ | ∀ j : ℕ, |μ i - r| ≤ |μ j - r|})
    (hI_ne : I ≠ Set.univ) :
    0 < sInf ((fun i ↦ |μ i - r|) '' Iᶜ) ∧
      ∀ i ∉ I, sInf ((fun i ↦ |μ i - r|) '' Iᶜ) ≤ |μ i - r| := by
  classical
  obtain ⟨i₀, hi₀⟩ := exists_min_abs_eigenvalue_sub hK hK_eig hμ hr
  have hne : Iᶜ.Nonempty := Set.nonempty_compl.mpr hI_ne
  obtain ⟨k₀, hk₀⟩ := hne
  have hlim : Tendsto μ atTop (𝓝 0) := tendsto_eigenvalues_zero hK hK_eig
  have hex_min : ∃ m₀ ∈ Iᶜ, ∀ i ∈ Iᶜ, |μ m₀ - r| ≤ |μ i - r| := by
    by_cases hhit : ∃ j ∈ Iᶜ, |μ j - r| < r
    · obtain ⟨j, hj_mem, hj_lt⟩ := hhit
      have hδ : 0 < r - |μ j - r| := sub_pos.mpr hj_lt
      have hev : ∀ᶠ i in atTop, μ i < r - |μ j - r| := hlim.eventually (gt_mem_nhds hδ)
      rw [eventually_atTop] at hev
      obtain ⟨N, hN⟩ := hev
      let M := max N j
      let S : Finset ℕ := (Finset.range (M + 1)).filter (· ∈ Iᶜ)
      have hjS : j ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_right N j)), hj_mem⟩
      obtain ⟨m₀, hm₀S, hm₀_min⟩ := Finset.exists_min_image S (fun i ↦ |μ i - r|) ⟨j, hjS⟩
      refine ⟨m₀, (Finset.mem_filter.mp hm₀S).2, fun i hi ↦ ?_⟩
      rcases lt_or_ge i (M + 1) with hilt | hige
      · exact hm₀_min i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hilt, hi⟩)
      · have hiN : N ≤ i := (le_max_left N j).trans (Nat.le_of_lt hige)
        have hμi : μ i < r - |μ j - r| := hN i hiN
        have hir : |μ i - r| = r - μ i := by
          rw [abs_of_neg (by linarith [abs_nonneg (μ j - r)])]
          linarith
        calc |μ m₀ - r| ≤ |μ j - r| := hm₀_min j hjS
          _ ≤ r - μ i := by linarith
          _ = |μ i - r| := hir.symm
    · have hge_r : ∀ j ∈ Iᶜ, r ≤ |μ j - r| := fun j hj ↦ by
        by_contra hlt
        exact hhit ⟨j, hj, not_le.mp hlt⟩
      by_cases heq_r : ∃ j ∈ Iᶜ, |μ j - r| = r
      · obtain ⟨j, hj_mem, hj_eq⟩ := heq_r
        refine ⟨j, hj_mem, fun i hi ↦ ?_⟩
        rw [hj_eq]
        exact hge_r i hi
      · have hfin : Iᶜ.Finite := by
          have hev : ∀ᶠ i in atTop, μ i < 2 * r := hlim.eventually (gt_mem_nhds (by positivity))
          rw [eventually_atTop] at hev
          obtain ⟨N, hN⟩ := hev
          refine (Finset.range N).finite_toSet.subset fun i hi ↦ ?_
          rw [Finset.mem_coe, Finset.mem_range]
          by_contra hiN
          push Not at hiN
          have hμi : μ i < 2 * r := hN i hiN
          have hr_lt : r < |μ i - r| := lt_of_le_of_ne (hge_r i hi) fun h ↦ heq_r ⟨i, hi, h.symm⟩
          have habs_le : |μ i - r| ≤ r := abs_sub_le_iff.mpr ⟨by linarith, by linarith [hμ i]⟩
          linarith
        obtain ⟨m₀, hm₀_mem, hm₀_min⟩ := Set.exists_min_image Iᶜ (fun i ↦ |μ i - r|) hfin ⟨k₀, hk₀⟩
        exact ⟨m₀, hm₀_mem, hm₀_min⟩
  obtain ⟨m₀, hm₀_compl, hm₀_min⟩ := hex_min
  have hm₀_gt : |μ i₀ - r| < |μ m₀ - r| := by
    have hm₀_not : m₀ ∉ I := hm₀_compl
    rw [hI_def, Set.mem_ofPred_eq] at hm₀_not
    push Not at hm₀_not
    obtain ⟨j, hj⟩ := hm₀_not
    exact (hi₀ j).trans_lt hj
  have hsInf_eq : sInf ((fun i ↦ |μ i - r|) '' Iᶜ) = |μ m₀ - r| := by
    refine le_antisymm ?_ ?_
    · exact csInf_le ⟨0, by rintro _ ⟨i, _, rfl⟩; exact abs_nonneg _⟩ ⟨m₀, hm₀_compl, rfl⟩
    · refine le_csInf ⟨|μ m₀ - r|, m₀, hm₀_compl, rfl⟩ ?_
      rintro _ ⟨i, hi, rfl⟩
      exact hm₀_min i hi
  rw [hsInf_eq]
  exact ⟨lt_of_le_of_lt (abs_nonneg _) hm₀_gt, fun i hi ↦ hm₀_min i hi⟩

/-- Exact statement of Lemma \ref{lem1}, eq. \eqref{lem1:e02}:
let `I := {i : ℕ | ∀ j : ℕ, |μ i - r| ≤ |μ j - r|}` and
`c := sInf ((fun i ↦ |μ i - r|) '' Iᶜ)`.
Under `IsCompactOperator K`, `∀ i, K (b i) = μ i • b i`, `∀ i, 0 ≤ μ i`, `0 < r`, `0 < ε`, and
`‖K v - r • v‖ ≤ ε`, either `I = Set.univ ∧ eigenProj b I v = v`, or
`0 < c ∧ ‖v‖ ^ 2 - ε ^ 2 / c ^ 2 ≤ ⟪v, eigenProj b I v⟫_ℝ ∧ ⟪v, eigenProj b I v⟫_ℝ ≤ ‖v‖ ^ 2`.
-/
theorem approx_eigenvector_proj_bound (K : E →L[ℝ] E) (hK : IsCompactOperator K)
    (b : HilbertBasis ℕ ℝ E) (μ : ℕ → ℝ) (hK_eig : ∀ i, K (b i) = μ i • b i)
    (hμ : ∀ i, 0 ≤ μ i) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε)
    {v : E} (hv_approx : ‖K v - r • v‖ ≤ ε) :
    let I : Set ℕ := {i : ℕ | ∀ j : ℕ, |μ i - r| ≤ |μ j - r|}
    let c : ℝ := sInf ((fun i ↦ |μ i - r|) '' Iᶜ)
    (I = Set.univ ∧ eigenProj b I v = v) ∨
      (0 < c ∧ ‖v‖ ^ 2 - ε ^ 2 / c ^ 2 ≤ ⟪v, eigenProj b I v⟫_ℝ ∧
        ⟪v, eigenProj b I v⟫_ℝ ≤ ‖v‖ ^ 2) := by
  intro I c
  by_cases hI : I = Set.univ
  · exact Or.inl ⟨hI, eigenProj_eq_self_of_univ b hI v⟩
  · right
    have ⟨hc_pos, hgap⟩ := exists_min_compl_of_ne_univ hK hK_eig hμ hr rfl hI
    refine ⟨hc_pos, ?_, inner_eigenProj_le_norm_sq b I v⟩
    exact inner_eigenProj_ge_of_spectral_gap K b μ hK_eig hc_pos hgap hε.le hv_approx

end SpectralGapAndLemma1

section NonVacuityWitness

/-- Monotone decay of `n ↦ (n + 1 : ℝ≥0)⁻¹`. -/
theorem antitone_inv_succ_nnreal : Antitone (fun n : ℕ ↦ ((n + 1 : ℝ≥0)⁻¹)) :=
  fun _ _ hmn ↦ inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)

/-- Concrete diagonal compact positive self-adjoint operator on `lp (fun _ : ℕ ↦ ℝ) 2`
multiplying the `n`-th coordinate by `1 / (n + 1)`. -/
def invSuccDiagOp : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  lp.diagonalCLM (p := 2) (lp.ofAntitone ℝ antitone_inv_succ_nnreal)

/-- Definitional unfolding of `invSuccDiagOp`. -/
theorem invSuccDiagOp_def :
    invSuccDiagOp = lp.diagonalCLM (p := 2) (lp.ofAntitone ℝ antitone_inv_succ_nnreal) := by rfl

@[simp]
theorem invSuccDiagOp_apply (u : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) :
    invSuccDiagOp u n = (1 / ((n : ℝ) + 1)) * u n := by
  rw [invSuccDiagOp_def, lp.diagonalCLM_apply, lp.ofAntitone_apply]
  norm_num [one_div]

@[simp]
theorem invSuccDiagOp_single (n : ℕ) (a : ℝ) :
    invSuccDiagOp (lp.single 2 n a) = lp.single 2 n ((1 / ((n : ℝ) + 1)) * a) := by
  rw [invSuccDiagOp_def, lp.diagonalCLM_single, lp.ofAntitone_apply]
  norm_num [one_div]

/-- `invSuccDiagOp` is compact since its eigenvalues `1 / (n + 1)` converge to `0`. -/
theorem isCompactOperator_invSuccDiagOp : IsCompactOperator invSuccDiagOp := by
  rw [invSuccDiagOp_def]
  refine lp.isCompactOperator_diagonalCLM _ ?_
  rw [Nat.cofinite_eq_atTop]
  have hnorm : (fun n : ℕ ↦ ‖lp.ofAntitone ℝ antitone_inv_succ_nnreal n‖) =
      fun n : ℕ ↦ 1 / ((n : ℝ) + 1) := by
    ext n
    rw [lp.ofAntitone_apply, Real.norm_of_nonneg (by positivity)]
    norm_num [one_div]
  exact hnorm ▸ tendsto_one_div_add_atTop_nhds_zero_nat

/-- `invSuccDiagOp` is self-adjoint on `lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem isSelfAdjoint_invSuccDiagOp : IsSelfAdjoint invSuccDiagOp :=
  invSuccDiagOp_def ▸ (lp.isPositive_diagonalCLM_ofAntitone antitone_inv_succ_nnreal).isSelfAdjoint

/-- Action of `invSuccDiagOp` on the canonical Hilbert basis `default` of
`lp (fun _ : ℕ ↦ ℝ) 2`. -/
@[simp]
theorem invSuccDiagOp_apply_stdBasis (n : ℕ) :
    invSuccDiagOp ((default : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) n) =
      (1 / ((n : ℝ) + 1)) • (default : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) n := by
  have hdef : (default : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) n = lp.single 2 n 1 := by
    rw [← HilbertBasis.repr_symm_single
      (b := (default : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))) n]
    rfl
  rw [hdef, invSuccDiagOp_single, mul_one, ← lp.single_smul, smul_eq_mul, mul_one]

/-- Concrete non-vacuity witness for Lemma \ref{lem1} on the infinite-dimensional real Hilbert
space `lp (fun _ : ℕ ↦ ℝ) 2`: taking `K = invSuccDiagOp`, `μ i = 1 / (i + 1)`, `r = 1 / 2`,
`v = b 1 + (1 / 10) • b 2`, and `ε = 1 / 50`, all hypotheses of `approx_eigenvector_proj_bound`
hold jointly and yield the explicit lower bound `‖v‖ ^ 2 - ε ^ 2 / c ^ 2 ≤ ⟪v, eigenProj b I v⟫_ℝ`
with `I = {1}` and `c = 1 / 6`. -/
theorem approx_eigenvector_witness_l2 :
    let E := lp (fun _ : ℕ ↦ ℝ) 2
    let b : HilbertBasis ℕ ℝ E := default
    let μ : ℕ → ℝ := fun i ↦ 1 / ((i : ℝ) + 1)
    let v : E := b 1 + (1 / 10 : ℝ) • b 2
    let r : ℝ := 1 / 2
    let ε : ℝ := 1 / 50
    let I : Set ℕ := {i : ℕ | ∀ j : ℕ, |μ i - r| ≤ |μ j - r|}
    let c : ℝ := sInf ((fun i ↦ |μ i - r|) '' Iᶜ)
    ¬ FiniteDimensional ℝ E ∧
      IsCompactOperator invSuccDiagOp ∧
      IsSelfAdjoint invSuccDiagOp ∧
      (∀ i, invSuccDiagOp (b i) = μ i • b i) ∧
      (∀ i, 0 ≤ μ i) ∧
      0 < r ∧ 0 < ε ∧
      ‖invSuccDiagOp v - r • v‖ ≤ ε ∧
      I = {1} ∧ c = 1 / 6 ∧
      0 < c ∧
      ‖v‖ ^ 2 - ε ^ 2 / c ^ 2 ≤ ⟪v, eigenProj b I v⟫_ℝ ∧
      ⟪v, eigenProj b I v⟫_ℝ ≤ ‖v‖ ^ 2 := by
  intro E b μ v r ε I c
  have hinf : ¬ FiniteDimensional ℝ E :=
    fun _ ↦ Infinite.not_finite (lp.linearIndependent_single_one (ι := ℕ) (p := 2) (𝕜 := ℝ)).finite
  have hcomp : IsCompactOperator invSuccDiagOp := isCompactOperator_invSuccDiagOp
  have hsa : IsSelfAdjoint invSuccDiagOp := isSelfAdjoint_invSuccDiagOp
  have heig : ∀ i, invSuccDiagOp (b i) = μ i • b i := invSuccDiagOp_apply_stdBasis
  have hμ_nonneg : ∀ i, 0 ≤ μ i := fun i ↦ by dsimp [μ]; positivity
  have hr : 0 < r := by norm_num [r]
  have hε : 0 < ε := by norm_num [ε]
  have hv_approx : ‖invSuccDiagOp v - r • v‖ ≤ ε := by
    have h1 : invSuccDiagOp (b 1) - r • b 1 = 0 := by
      rw [heig 1]
      norm_num [μ, r]
    have h2 : invSuccDiagOp (b 2) - r • b 2 = (-1 / 6 : ℝ) • b 2 := by
      rw [heig 2, ← sub_smul]
      norm_num [μ, r]
    have hdiff : invSuccDiagOp v - r • v = (-1 / 60 : ℝ) • b 2 := by
      dsimp [v]
      rw [map_add, map_smul, smul_add, smul_smul]
      calc invSuccDiagOp (b 1) + (1 / 10 : ℝ) • invSuccDiagOp (b 2) -
            (r • b 1 + (r * (1 / 10)) • b 2)
          = (invSuccDiagOp (b 1) - r • b 1) +
              (1 / 10 : ℝ) • (invSuccDiagOp (b 2) - r • b 2) := by
            rw [smul_sub, smul_smul]
            abel_nf
            rw [mul_comm r (1 / 10 : ℝ)]
        _ = (-1 / 60 : ℝ) • b 2 := by
            rw [h1, zero_add, h2, smul_smul]; norm_num
    rw [hdiff, norm_smul, Real.norm_eq_abs, b.orthonormal.1 2, mul_one]
    norm_num [ε]
  have hI_eq : I = {1} := by
    ext i
    rw [Set.mem_singleton_iff]
    constructor
    · intro hi
      have hle : |μ i - r| ≤ |μ 1 - r| := hi 1
      have hzero : |μ i - r| = 0 := by
        have : |μ 1 - r| = 0 := by norm_num [μ, r]
        linarith [abs_nonneg (μ i - r)]
      have heq : 1 / ((i : ℝ) + 1) = 1 / 2 := by
        simpa [μ, r, sub_eq_zero] using abs_eq_zero.mp hzero
      have hpos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
      field_simp at heq
      exact_mod_cast show (i : ℝ) = 1 by linarith
    · rintro rfl
      intro j
      have hzero : |μ 1 - r| = 0 := by norm_num [μ, r]
      rw [hzero]
      exact abs_nonneg _
  have hc_eq : c = 1 / 6 := by
    have hmin_compl : ∀ i ∈ Iᶜ, (1 / 6 : ℝ) ≤ |μ i - r| := by
      intro i hi
      rw [hI_eq, Set.mem_compl_iff, Set.mem_singleton_iff] at hi
      rcases lt_trichotomy i 1 with hlt | heq | hgt
      · have hi0 : i = 0 := by omega
        subst hi0
        norm_num [μ, r]
      · exact (hi heq).elim
      · have hi2 : 2 ≤ i := hgt
        have hμ_le : μ i ≤ 1 / 3 := by
          dsimp [μ]
          rw [one_div_le (by positivity) (by norm_num)]
          norm_num
          have hri : (2 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi2
          linarith
        have hsub_le : μ i - r ≤ -(1 / 6 : ℝ) := by
          dsimp [r]
          linarith
        rw [abs_of_nonpos (hsub_le.trans (by norm_num))]
        linarith
    have h2_mem : (2 : ℕ) ∈ Iᶜ := by
      rw [hI_eq, Set.mem_compl_iff, Set.mem_singleton_iff]
      omega
    have h2_val : |μ 2 - r| = 1 / 6 := by norm_num [μ, r]
    refine le_antisymm ?_ ?_
    · exact csInf_le ⟨0, by rintro _ ⟨i, _, rfl⟩; exact abs_nonneg _⟩ ⟨2, h2_mem, h2_val⟩
    · refine le_csInf ⟨|μ 2 - r|, 2, h2_mem, rfl⟩ ?_
      rintro _ ⟨i, hi, rfl⟩
      exact hmin_compl i hi
  have hbound :=
    approx_eigenvector_proj_bound invSuccDiagOp hcomp b μ heig hμ_nonneg hr hε hv_approx
  have hI_ne : I ≠ Set.univ := by
    intro huniv
    have h0 : (0 : ℕ) ∈ I := huniv ▸ Set.mem_univ 0
    rw [hI_eq, Set.mem_singleton_iff] at h0
    omega
  rcases hbound with ⟨hI_top, _⟩ | ⟨hc_pos, hlow, hhigh⟩
  · exact (hI_ne hI_top).elim
  · exact ⟨hinf, hcomp, hsa, heig, hμ_nonneg, hr, hε, hv_approx, hI_eq, hc_eq, hc_pos, hlow,
      hhigh⟩

end NonVacuityWitness

end Papers.arxiv_2401_16250
