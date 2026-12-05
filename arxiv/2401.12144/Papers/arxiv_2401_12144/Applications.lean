module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Soumitra Ghara, Surjit Kumar, and Shailesh
Trivedi, "A short note on similarity of operator-valued multishifts", arXiv:2401.12144 (v1),
https://arxiv.org/abs/2401.12144. Original paper copyright (c) 2024 Soumitra Ghara, Surjit Kumar,
and Shailesh Trivedi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2401_12144/README.md.
-/

public import Papers.arxiv_2401_12144.HolomorphicRKHS
public import Papers.arxiv_2401_12144.Similarity

import TauCeti.Analysis.SpecificLimits.Normed

/-!
# Applications to Finite Perturbations and Diagonal Wallach Kernels

Applications of the similarity characterization (`Similarity.lean`) to commuting coordinate
multiplication tuples $\mathscr{M}_z$ on reproducing kernel Hilbert spaces with diagonal kernels,
corresponding to Section 3 (Propositions 3.1 and 3.2) of Ghara–Kumar–Trivedi (`arXiv:2401.12144v1`).

## Main declarations

* **Finite perturbations of diagonal kernels (`RKHS`, Section 3, Proposition 3.1)**:
  - `RKHS.finitePerturbWeights`, `RKHS.isPositive_finitePerturbWeights`,
    `RKHS.isConvergentDiagonalKernel_finitePerturbWeights`,
    `RKHS.diagonalKernel_finitePerturbWeights_eq`: finitely perturbed diagonal kernel
    $\tilde{\kappa}(z, w) = \sum_{|\alpha| \le n} D_\alpha z^\alpha \bar{w}^\alpha +
    \sum_{|\alpha| \ge n+1} C_\alpha z^\alpha \bar{w}^\alpha$.
  - `RKHS.finitePerturb_hasBoundedCoordMul`, `RKHS.finitePerturb_areSimilarTuple`: boundedness of
    $\mathscr{M}_z$ on $\mathcal{H}(\tilde{\kappa})$ and similarity of $\mathscr{M}_z$ on
    $\mathcal{H}(\kappa)$ and $\mathcal{H}(\tilde{\kappa})$.
  - `RKHS.ell2NatFinitePerturb_witness`: infinite-dimensional witness on $\ell^2(\mathbb{N})$
    ($d = 2$) where $\mathscr{M}_z$ on $\mathcal{H}(\kappa)$ and $\mathcal{H}(\tilde{\kappa})$
    are similar yet not unitarily equivalent.
* **Diagonal Wallach kernels on $\mathbb{B}_d$ (`RKHS`, Section 3, Proposition 3.2)**:
  - `RKHS.wallachDiagonalKernel`, `RKHS.wallachDiagWeights`,
    `RKHS.diagonalKernel_wallachDiagWeights_eq`, `RKHS.wallachDiagonalKernel_hasBoundedCoordMul`,
    `RKHS.wallachDiagonalKernel_isUnitaryHomogeneous`,
    `RKHS.wallachDiagonalKernel_areSimilarTuple_iff`: boundedness, $\mathcal{U}(d)$-homogeneity,
    and similarity iff $\{\lambda, \mu\} = \{\tilde{\lambda}, \tilde{\mu}\}$ on $\mathbb{B}_d$
    ($d \ge 1$).

## Source correspondence

* `main.tex` (`arXiv:2401.12144v1`, Section 3):
  - Lines 324–334 and 355 (Proposition 3.1 and non-unitary-equivalence remark):
    `RKHS.finitePerturb_hasBoundedCoordMul`, `RKHS.finitePerturb_areSimilarTuple`,
    `RKHS.ell2NatFinitePerturb_witness`.
  - Lines 357–472 and 478–479 (Proposition 3.2 and $\mathcal{U}(d)$-homogeneity):
    `RKHS.wallachDiagonalKernel`, `RKHS.wallachDiagonalKernel_hasBoundedCoordMul`,
    `RKHS.wallachDiagonalKernel_isUnitaryHomogeneous`,
    `RKHS.wallachDiagonalKernel_areSimilarTuple_iff`.
-/

public section

noncomputable section

open Filter Finset
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace MatrixOrder Topology

namespace Papers.arxiv_2401_12144

open Papers.arxiv_2401_12144.InnerProductSpace

namespace RKHS

section OrderHelpers

private lemma smul_real_le_smul_real_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {c : ℝ} (hc : 0 < c) {T₁ T₂ : E →L[ℂ] E} :
    c • T₁ ≤ c • T₂ ↔ T₁ ≤ T₂ := by
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.le_def,
    ContinuousLinearMap.isPositive_iff_complex, ContinuousLinearMap.isPositive_iff_complex]
  have hclm : c • T₂ - c • T₁ = (c : ℂ) • (T₂ - T₁) := by
    ext y; simp [smul_sub]
  have hinner : ∀ x : E,
      ⟪(c • T₂ - c • T₁) x, x⟫_ℂ = (c : ℂ) * ⟪(T₂ - T₁) x, x⟫_ℂ := fun x ↦ by
    rw [hclm, smul_apply, inner_smul_left, Complex.conj_ofReal]
  have hre : ∀ x : E,
      RCLike.re ⟪(c • T₂ - c • T₁) x, x⟫_ℂ = c * RCLike.re ⟪(T₂ - T₁) x, x⟫_ℂ := fun x ↦ by
    rw [hinner x]
    exact Complex.re_ofReal_mul c ⟪(T₂ - T₁) x, x⟫_ℂ
  constructor
  · intro h x
    obtain ⟨h1, h2⟩ := h x
    refine ⟨?_, (mul_nonneg_iff_of_pos_left hc).mp (hre x ▸ h2)⟩
    have hmul : (c : ℂ) * ((RCLike.re ⟪(T₂ - T₁) x, x⟫_ℂ : ℝ) : ℂ) =
        (c : ℂ) * ⟪(T₂ - T₁) x, x⟫_ℂ := by
      calc (c : ℂ) * ((RCLike.re ⟪(T₂ - T₁) x, x⟫_ℂ : ℝ) : ℂ)
          = ((c * RCLike.re ⟪(T₂ - T₁) x, x⟫_ℂ : ℝ) : ℂ) := by norm_cast
        _ = ((RCLike.re ⟪(c • T₂ - c • T₁) x, x⟫_ℂ : ℝ) : ℂ) := by rw [hre x]
        _ = ⟪(c • T₂ - c • T₁) x, x⟫_ℂ := h1
        _ = (c : ℂ) * ⟪(T₂ - T₁) x, x⟫_ℂ := hinner x
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hc.ne') hmul
  · intro h x
    obtain ⟨h1, h2⟩ := h x
    refine ⟨?_, ?_⟩
    · rw [hre x, hinner x, Complex.ofReal_mul, h1]
    · rw [hre x]
      exact mul_nonneg hc.le h2

private lemma inner_adjoint_comp_self_eq' {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (S : E →L[ℂ] E) (x : E) :
    ⟪(S.adjoint ∘L S) x, x⟫_ℂ = ((‖S x‖ ^ 2 : ℝ) : ℂ) := by
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
    inner_self_eq_norm_sq_to_K]
  norm_cast

private lemma smul_adjoint_comp_self_le_of_norm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (S T : E →L[ℂ] E) (r : ℝ)
    (h : ∀ x : E, r * ‖S x‖ ^ 2 ≤ ‖T x‖ ^ 2) :
    r • (S.adjoint ∘L S) ≤ T.adjoint ∘L T := by
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_iff_complex]
  intro x
  have hval : ⟪(T.adjoint ∘L T - r • (S.adjoint ∘L S)) x, x⟫_ℂ =
      ((‖T x‖ ^ 2 - r * ‖S x‖ ^ 2 : ℝ) : ℂ) := by
    have h1 := inner_adjoint_comp_self_eq' T x
    have h2 : ⟪(r • (S.adjoint ∘L S)) x, x⟫_ℂ = ((r * ‖S x‖ ^ 2 : ℝ) : ℂ) := by
      rw [smul_apply, ← algebraMap_smul ℂ r, RCLike.algebraMap_eq_ofReal, inner_smul_left,
        inner_adjoint_comp_self_eq' S x, RCLike.conj_ofReal, Complex.ofReal_mul]
      rfl
    rw [sub_apply, inner_sub_left, h1, h2, Complex.ofReal_sub]
  rw [hval]
  change (Complex.re ((‖T x‖ ^ 2 - r * ‖S x‖ ^ 2 : ℝ) : ℂ) : ℂ) = _ ∧
    0 ≤ Complex.re ((‖T x‖ ^ 2 - r * ‖S x‖ ^ 2 : ℝ) : ℂ)
  rw [Complex.ofReal_re]
  exact ⟨rfl, sub_nonneg.mpr (h x)⟩

private lemma adjoint_comp_self_le_smul_of_norm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (S T : E →L[ℂ] E) (r : ℝ)
    (h : ∀ x : E, ‖T x‖ ^ 2 ≤ r * ‖S x‖ ^ 2) :
    T.adjoint ∘L T ≤ r • (S.adjoint ∘L S) := by
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_iff_complex]
  intro x
  have hval : ⟪(r • (S.adjoint ∘L S) - T.adjoint ∘L T) x, x⟫_ℂ =
      ((r * ‖S x‖ ^ 2 - ‖T x‖ ^ 2 : ℝ) : ℂ) := by
    have h1 := inner_adjoint_comp_self_eq' T x
    have h2 : ⟪(r • (S.adjoint ∘L S)) x, x⟫_ℂ = ((r * ‖S x‖ ^ 2 : ℝ) : ℂ) := by
      rw [smul_apply, ← algebraMap_smul ℂ r, RCLike.algebraMap_eq_ofReal, inner_smul_left,
        inner_adjoint_comp_self_eq' S x, RCLike.conj_ofReal, Complex.ofReal_mul]
      rfl
    rw [sub_apply, inner_sub_left, h1, h2, Complex.ofReal_sub]
  rw [hval]
  change (Complex.re ((r * ‖S x‖ ^ 2 - ‖T x‖ ^ 2 : ℝ) : ℂ) : ℂ) = _ ∧
    0 ≤ Complex.re ((r * ‖S x‖ ^ 2 - ‖T x‖ ^ 2 : ℝ) : ℂ)
  rw [Complex.ofReal_re]
  exact ⟨rfl, sub_nonneg.mpr (h x)⟩

end OrderHelpers

/-! ### Section 3, Proposition 1: Finite perturbations of diagonal kernels -/

section FinitePerturbation

/-- Finite set of multi-indices `α : Fin d → ℕ` with `multiIndexDeg α ≤ n`. -/
@[expose]
def degLeFinset (d n : ℕ) : Finset (Fin d → ℕ) :=
  (Finset.range (n + 1)).biUnion fun m ↦ (Finset.univ : Finset (Fin d)).piAntidiag m

private lemma mem_degLeFinset_iff {d n : ℕ} {α : Fin d → ℕ} :
    α ∈ degLeFinset d n ↔ multiIndexDeg α ≤ n := by
  simp only [degLeFinset, Finset.mem_biUnion, Finset.mem_range, mem_piAntidiag_iff_multiIndexDeg]
  exact ⟨fun ⟨_, hm, hdeg⟩ ↦ hdeg ▸ Nat.lt_succ_iff.mp hm,
    fun h ↦ ⟨multiIndexDeg α, Nat.lt_succ_of_le h, rfl⟩⟩

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Finitely perturbed operator coefficient family equal to `D α` for `|α| ≤ n` and `C α` for
`|α| ≥ n + 1`. -/
@[expose]
def finitePerturbWeights (C D : (Fin d → ℕ) → (E ≃L[ℂ] E)) (n : ℕ) :
    (Fin d → ℕ) → (E ≃L[ℂ] E) :=
  fun α ↦ if multiIndexDeg α ≤ n then D α else C α

/-- Definitional unfolding of `RKHS.finitePerturbWeights`. -/
theorem finitePerturbWeights_def (C D : (Fin d → ℕ) → (E ≃L[ℂ] E)) (n : ℕ) (α : Fin d → ℕ) :
    finitePerturbWeights C D n α = if multiIndexDeg α ≤ n then D α else C α := by
  rw [finitePerturbWeights]

@[simp]
theorem finitePerturbWeights_apply_le {C D : (Fin d → ℕ) → (E ≃L[ℂ] E)} {n : ℕ}
    {α : Fin d → ℕ} (hα : multiIndexDeg α ≤ n) :
    finitePerturbWeights C D n α = D α :=
  ite_eq_left_iff.mpr fun h ↦ absurd hα h

@[simp]
theorem finitePerturbWeights_apply_gt {C D : (Fin d → ℕ) → (E ≃L[ℂ] E)} {n : ℕ}
    {α : Fin d → ℕ} (hα : n < multiIndexDeg α) :
    finitePerturbWeights C D n α = C α :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hα)

/-- Positivity of `finitePerturbWeights C D n`. -/
theorem isPositive_finitePerturbWeights {C D : (Fin d → ℕ) → (E ≃L[ℂ] E)} {n : ℕ}
    (hposC : ∀ α, (C α : E →L[ℂ] E).IsPositive)
    (hposD : ∀ α, (D α : E →L[ℂ] E).IsPositive) (α : Fin d → ℕ) :
    (finitePerturbWeights C D n α : E →L[ℂ] E).IsPositive := by
  rw [finitePerturbWeights_def]
  split_ifs
  · exact hposD α
  · exact hposC α

/-- Convergence of the diagonal kernel series is preserved under finite-degree coefficient
perturbation. -/
theorem isConvergentDiagonalKernel_finitePerturbWeights
    {Ω : Set (EuclideanSpace ℂ (Fin d))}
    {C D : (Fin d → ℕ) → (E ≃L[ℂ] E)} (n : ℕ)
    (hconv : IsConvergentDiagonalKernel Ω C) :
    IsConvergentDiagonalKernel Ω (finitePerturbWeights C D n) := by
  intro z hz w hw
  let diff : (Fin d → ℕ) → (E →L[ℂ] E) := fun α ↦
    if α ∈ degLeFinset d n then
      (multiIndexMonomial z α * star (multiIndexMonomial w α)) •
        ((D α : E →L[ℂ] E) - (C α : E →L[ℂ] E))
    else 0
  have hdiff_sum : Summable diff :=
    summable_of_ne_finset_zero (s := degLeFinset d n) fun α hα ↦ by simp [diff, hα]
  refine ((hconv z hz w hw).add hdiff_sum).congr fun α ↦ ?_
  dsimp only [diff]
  by_cases hα : multiIndexDeg α ≤ n
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (mem_degLeFinset_iff.mpr hα) h),
      finitePerturbWeights_apply_le hα, smul_sub, add_sub_cancel]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (mem_degLeFinset_iff.mp h) hα), add_zero,
      finitePerturbWeights_apply_gt (not_le.mp hα)]

/-- Decomposition of `diagonalKernel Ω (finitePerturbWeights C D n)` into the degree `≤ n`
polynomial sum and the tail series of degree `≥ n + 1`. -/
theorem diagonalKernel_finitePerturbWeights_eq
    {Ω : Set (EuclideanSpace ℂ (Fin d))}
    {C D : (Fin d → ℕ) → (E ≃L[ℂ] E)} (n : ℕ)
    (hconv : IsConvergentDiagonalKernel Ω C) (z w : ↥Ω) :
    diagonalKernel Ω (finitePerturbWeights C D n) z w =
      (∑ α ∈ degLeFinset d n,
        (multiIndexMonomial z.1 α * star (multiIndexMonomial w.1 α)) • (D α : E →L[ℂ] E)) +
      ∑' α : Fin d → ℕ,
        if n + 1 ≤ multiIndexDeg α then
          (multiIndexMonomial z.1 α * star (multiIndexMonomial w.1 α)) • (C α : E →L[ℂ] E)
        else 0 := by
  rw [diagonalKernel_apply]
  have hsum : Summable fun α : Fin d → ℕ ↦
      (multiIndexMonomial z.1 α * star (multiIndexMonomial w.1 α)) •
        (finitePerturbWeights C D n α : E →L[ℂ] E) :=
    isConvergentDiagonalKernel_finitePerturbWeights n hconv z.1 z.2 w.1 w.2
  rw [← hsum.sum_add_tsum_compl (s := degLeFinset d n)]
  congr 1
  · refine Finset.sum_congr rfl fun α hα ↦ ?_
    rw [finitePerturbWeights_apply_le (mem_degLeFinset_iff.mp hα)]
  · rw [tsum_subtype ((degLeFinset d n : Set (Fin d → ℕ))ᶜ)
      (fun α ↦ (multiIndexMonomial z.1 α * star (multiIndexMonomial w.1 α)) •
        (finitePerturbWeights C D n α : E →L[ℂ] E))]
    refine tsum_congr fun α ↦ ?_
    by_cases hα : n + 1 ≤ multiIndexDeg α
    · have hnot : α ∈ (degLeFinset d n : Set (Fin d → ℕ))ᶜ := by
        simp [mem_degLeFinset_iff]; omega
      rw [Set.indicator_of_mem hnot, ite_eq_left_iff.mpr (fun h ↦ absurd hα h),
        finitePerturbWeights_apply_gt (by omega)]
    · have hmem : α ∉ (degLeFinset d n : Set (Fin d → ℕ))ᶜ := by
        simp [mem_degLeFinset_iff]; omega
      rw [Set.indicator_of_notMem hmem, ite_eq_right_iff.mpr (fun h ↦ absurd h hα)]

variable [CompleteSpace E]

/-- If $\mathscr{M}_z$ is bounded on $\mathcal{H}(\kappa)$, then $\mathscr{M}_z$ is also bounded
on $\mathcal{H}(\tilde{\kappa})$, where $\tilde{\kappa}$ differs from $\kappa$ only in
coefficients of degree $|\alpha| \le n$. -/
theorem finitePerturb_hasBoundedCoordMul
    {Ω : Set (EuclideanSpace ℂ (Fin d))}
    {C D : (Fin d → ℕ) → (E ≃L[ℂ] E)} (n : ℕ)
    {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
    [RKHS ℂ H (↥Ω) E] [RKHS ℂ H' (↥Ω) E]
    (hK : RKHS.kernel H = diagonalKernel Ω C)
    (hK' : RKHS.kernel H' = diagonalKernel Ω (finitePerturbWeights C D n))
    (hΩ : IsOpen Ω) (h0 : (0 : EuclideanSpace ℂ (Fin d)) ∈ Ω)
    (hconv : IsConvergentDiagonalKernel Ω C)
    (hposC : ∀ α, (C α : E →L[ℂ] E).IsPositive)
    (hposD : ∀ α, (D α : E →L[ℂ] E).IsPositive)
    (hH : HasBoundedCoordMul (Ω := Ω) H) :
    HasBoundedCoordMul (Ω := Ω) H' := by
  have hconv' := isConvergentDiagonalKernel_finitePerturbWeights (D := D) n hconv
  have hpos' := isPositive_finitePerturbWeights hposC hposD (n := n)
  rw [hasBoundedCoordMul_iff_isBoundedCoordMul hK' hΩ h0 hconv' hpos',
    isBoundedCoordMul_iff_bddAbove]
  have hB : IsBoundedCoordMul (invSqrtWeights C hposC) :=
    (hasBoundedCoordMul_iff_isBoundedCoordMul hK hΩ h0 hconv hposC).mp hH
  rw [isBoundedCoordMul_iff_bddAbove] at hB
  intro j
  obtain ⟨M, hM⟩ := hB j
  let g : (Fin d → ℕ) → ℝ := fun β ↦
    ‖(invSqrtWeights (finitePerturbWeights C D n) hpos' (β + Pi.single j 1) : E →L[ℂ] E) ∘L
      ((invSqrtWeights (finitePerturbWeights C D n) hpos' β).symm : E →L[ℂ] E)‖
  refine ⟨max M (∑ β ∈ degLeFinset d n, g β), ?_⟩
  rintro _ ⟨α, rfl⟩
  dsimp only
  by_cases hα : multiIndexDeg α ≤ n
  · refine le_trans ?_ (le_max_right M _)
    exact Finset.single_le_sum (f := g) (fun _ _ ↦ norm_nonneg _) (mem_degLeFinset_iff.mpr hα)
  · refine le_trans ?_ (le_max_left M _)
    have hgt : n < multiIndexDeg α := not_le.mp hα
    have hgt1 : n < multiIndexDeg (α + Pi.single j 1) := by
      rw [multiIndexDeg_add, multiIndexDeg_single]; omega
    have hB1 : invSqrtWeights (finitePerturbWeights C D n) hpos' α =
        invSqrtWeights C hposC α :=
      invSqrtWeights_congr_at (finitePerturbWeights_apply_gt hgt)
    have hB2 : invSqrtWeights (finitePerturbWeights C D n) hpos' (α + Pi.single j 1) =
        invSqrtWeights C hposC (α + Pi.single j 1) :=
      invSqrtWeights_congr_at (finitePerturbWeights_apply_gt hgt1)
    rw [hB1, hB2]
    exact hM ⟨α, rfl⟩

/-- If $\mathscr{M}_z$ is bounded on $\mathcal{H}(\kappa)$ and $\tilde{\kappa}$ differs from
$\kappa$ only in coefficients of degree $|\alpha| \le n$, then $\mathscr{M}_z$ on
$\mathcal{H}(\kappa)$ is similar to $\mathscr{M}_z$ on $\mathcal{H}(\tilde{\kappa})$. -/
theorem finitePerturb_areSimilarTuple
    {Ω : Set (EuclideanSpace ℂ (Fin d))}
    {C D : (Fin d → ℕ) → (E ≃L[ℂ] E)} (n : ℕ)
    {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
    [RKHS ℂ H (↥Ω) E] [RKHS ℂ H' (↥Ω) E]
    (hK : RKHS.kernel H = diagonalKernel Ω C)
    (hK' : RKHS.kernel H' = diagonalKernel Ω (finitePerturbWeights C D n))
    (hΩ : IsOpen Ω) (h0 : (0 : EuclideanSpace ℂ (Fin d)) ∈ Ω)
    (hconv : IsConvergentDiagonalKernel Ω C)
    (hposC : ∀ α, (C α : E →L[ℂ] E).IsPositive)
    (hposD : ∀ α, (D α : E →L[ℂ] E).IsPositive)
    (hH : HasBoundedCoordMul (Ω := Ω) H) :
    ContinuousLinearMap.AreSimilarTuple
      (coordMulTuple (Ω := Ω) H hH)
      (coordMulTuple (Ω := Ω) H'
        (finitePerturb_hasBoundedCoordMul n hK hK' hΩ h0 hconv hposC hposD hH)) := by
  have hconv' := isConvergentDiagonalKernel_finitePerturbWeights (D := D) n hconv
  have hpos' := isPositive_finitePerturbWeights hposC hposD (n := n)
  have hH' := finitePerturb_hasBoundedCoordMul n hK hK' hΩ h0 hconv hposC hposD hH
  have hu₁ := areUnitarilyEquivalentTuple_coordMulTuple_diagonalKernel hK hΩ h0 hconv hposC hH
  have hu₂ := areUnitarilyEquivalentTuple_coordMulTuple_diagonalKernel hK' hΩ h0 hconv' hpos' hH'
  rw [hu₁.areSimilarTuple_iff hu₂, coordMulTuple_areSimilar_iff]
  let B := invSqrtWeights C hposC
  let B' := invSqrtWeights (finitePerturbWeights C D n) hpos'
  let S₁ : ℝ := ∑ β ∈ degLeFinset d n,
    ‖(B β : E →L[ℂ] E) ∘L ((B' β).symm : E →L[ℂ] E)‖ ^ 2
  let S₂ : ℝ := ∑ β ∈ degLeFinset d n,
    ‖(B' β : E →L[ℂ] E) ∘L ((B β).symm : E →L[ℂ] E)‖ ^ 2
  have hS₁ : 0 ≤ S₁ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hS₂ : 0 ≤ S₂ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  let m₁ : ℝ := (1 + S₁)⁻¹
  let m₂ : ℝ := 1 + S₂
  refine ⟨ContinuousLinearEquiv.refl ℂ E, m₁, inv_pos.mpr (by linarith), m₂, by linarith,
    fun α ↦ ?_⟩
  simp only [ContinuousLinearEquiv.coe_refl, ContinuousLinearMap.adjoint_id,
    ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp]
  refine ⟨smul_adjoint_comp_self_le_of_norm (B α : E →L[ℂ] E) (B' α : E →L[ℂ] E) m₁ fun x ↦ ?_,
    adjoint_comp_self_le_smul_of_norm (B α : E →L[ℂ] E) (B' α : E →L[ℂ] E) m₂ fun x ↦ ?_⟩
  · by_cases hα : multiIndexDeg α ≤ n
    · have hle : ‖(B α : E →L[ℂ] E) ∘L ((B' α).symm : E →L[ℂ] E)‖ ^ 2 ≤ S₁ :=
        Finset.single_le_sum (f := fun β ↦ ‖(B β : E →L[ℂ] E) ∘L ((B' β).symm : E →L[ℂ] E)‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (mem_degLeFinset_iff.mpr hα)
      have hnorm : ‖(B α : E →L[ℂ] E) x‖ ≤
          ‖(B α : E →L[ℂ] E) ∘L ((B' α).symm : E →L[ℂ] E)‖ * ‖(B' α : E →L[ℂ] E) x‖ := by
        have hx : (B α : E →L[ℂ] E) x =
            ((B α : E →L[ℂ] E) ∘L ((B' α).symm : E →L[ℂ] E)) ((B' α : E →L[ℂ] E) x) := by simp
        rw [hx]
        exact ContinuousLinearMap.le_opNorm _ _
      have hsq : ‖(B α : E →L[ℂ] E) x‖ ^ 2 ≤ (1 + S₁) * ‖(B' α : E →L[ℂ] E) x‖ ^ 2 := by
        calc ‖(B α : E →L[ℂ] E) x‖ ^ 2
            ≤ (‖(B α : E →L[ℂ] E) ∘L ((B' α).symm : E →L[ℂ] E)‖ *
                ‖(B' α : E →L[ℂ] E) x‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hnorm 2
          _ = ‖(B α : E →L[ℂ] E) ∘L ((B' α).symm : E →L[ℂ] E)‖ ^ 2 *
                ‖(B' α : E →L[ℂ] E) x‖ ^ 2 := mul_pow _ _ 2
          _ ≤ (1 + S₁) * ‖(B' α : E →L[ℂ] E) x‖ ^ 2 :=
              mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      have hm₁ : m₁ * ‖(B α : E →L[ℂ] E) x‖ ^ 2 = ‖(B α : E →L[ℂ] E) x‖ ^ 2 / (1 + S₁) := by
        simp [m₁, div_eq_inv_mul]
      rw [hm₁, div_le_iff₀ (by linarith)]
      linarith
    · have hBeq : B' α = B α :=
        invSqrtWeights_congr_at (finitePerturbWeights_apply_gt (not_le.mp hα))
      rw [hBeq]
      exact mul_le_of_le_one_left (sq_nonneg _) (inv_le_one_of_one_le₀ (by linarith))
  · by_cases hα : multiIndexDeg α ≤ n
    · have hle : ‖(B' α : E →L[ℂ] E) ∘L ((B α).symm : E →L[ℂ] E)‖ ^ 2 ≤ S₂ :=
        Finset.single_le_sum (f := fun β ↦ ‖(B' β : E →L[ℂ] E) ∘L ((B β).symm : E →L[ℂ] E)‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (mem_degLeFinset_iff.mpr hα)
      have hnorm : ‖(B' α : E →L[ℂ] E) x‖ ≤
          ‖(B' α : E →L[ℂ] E) ∘L ((B α).symm : E →L[ℂ] E)‖ * ‖(B α : E →L[ℂ] E) x‖ := by
        have hx : (B' α : E →L[ℂ] E) x =
            ((B' α : E →L[ℂ] E) ∘L ((B α).symm : E →L[ℂ] E)) ((B α : E →L[ℂ] E) x) := by simp
        rw [hx]
        exact ContinuousLinearMap.le_opNorm _ _
      calc ‖(B' α : E →L[ℂ] E) x‖ ^ 2
          ≤ (‖(B' α : E →L[ℂ] E) ∘L ((B α).symm : E →L[ℂ] E)‖ *
              ‖(B α : E →L[ℂ] E) x‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hnorm 2
        _ = ‖(B' α : E →L[ℂ] E) ∘L ((B α).symm : E →L[ℂ] E)‖ ^ 2 *
              ‖(B α : E →L[ℂ] E) x‖ ^ 2 := mul_pow _ _ 2
        _ ≤ m₂ * ‖(B α : E →L[ℂ] E) x‖ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    · have hBeq : B' α = B α :=
        invSqrtWeights_congr_at (finitePerturbWeights_apply_gt (not_le.mp hα))
      rw [hBeq]
      exact le_mul_of_one_le_left (sq_nonneg _) (by linarith)

/-- Constant identity kernel weights on $\ell^2(\mathbb{N})$ ($d = 2$). -/
@[expose]
def ell2NatIdKernelCoeff :
    (Fin 2 → ℕ) → (lp (fun _ : ℕ ↦ ℂ) 2 ≃L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) :=
  fun _ ↦ ContinuousLinearEquiv.refl ℂ (lp (fun _ : ℕ ↦ ℂ) 2)

/-- Perturbed kernel weights on $\ell^2(\mathbb{N})$ ($d = 2$): $I$ at $\alpha = 0$ and $(1/4)I$
for $\alpha \neq 0$. -/
@[expose]
def ell2NatPerturbKernelCoeff :
    (Fin 2 → ℕ) → (lp (fun _ : ℕ ↦ ℂ) 2 ≃L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) :=
  fun α ↦
    if α = 0 then ContinuousLinearEquiv.refl ℂ (lp (fun _ : ℕ ↦ ℂ) 2)
    else Units.mk0 ((4⁻¹ : ℝ) : ℂ) (by norm_num) •
      ContinuousLinearEquiv.refl ℂ (lp (fun _ : ℕ ↦ ℂ) 2)

/-- Positivity of `ell2NatIdKernelCoeff`. -/
theorem isPositive_ell2NatIdKernelCoeff (α : Fin 2 → ℕ) :
    (ell2NatIdKernelCoeff α :
      lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2).IsPositive := by
  change (ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) 2)).IsPositive
  exact ContinuousLinearMap.isPositive_id

/-- Positivity of `ell2NatPerturbKernelCoeff`. -/
theorem isPositive_ell2NatPerturbKernelCoeff (α : Fin 2 → ℕ) :
    (ell2NatPerturbKernelCoeff α :
      lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2).IsPositive := by
  rw [ell2NatPerturbKernelCoeff]
  split_ifs
  · exact ContinuousLinearMap.isPositive_id
  · exact ContinuousLinearMap.isPositive_id.smul_of_nonneg (Complex.zero_le_real.mpr (by norm_num))

/-- Convergence of the diagonal kernel for `ell2NatIdKernelCoeff` on `unitBall 2`. -/
theorem isConvergent_ell2NatIdKernelCoeff :
    IsConvergentDiagonalKernel (unitBall 2) ell2NatIdKernelCoeff := by
  intro z hz w hw
  have hnorm_lt : ∀ j : Fin 2, ‖z j * star (w j)‖ < 1 := fun j ↦ by
    have hzj : ‖z j‖ < 1 := (PiLp.norm_apply_le z j).trans_lt (mem_unitBall_iff.mp hz)
    have hwj : ‖w j‖ < 1 := (PiLp.norm_apply_le w j).trans_lt (mem_unitBall_iff.mp hw)
    rw [norm_mul, norm_star]
    nlinarith [norm_nonneg (z j), norm_nonneg (w j)]
  have hgeom : Summable fun α : Fin 2 → ℕ ↦ ∏ j : Fin 2, ‖z j * star (w j)‖ ^ (α j) :=
    (TauCeti.hasSum_prod_geometric_of_norm_lt_one fun j ↦ by simpa using hnorm_lt j).summable
  refine Summable.of_norm_bounded
    (hgeom.mul_right ‖(1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)‖) fun α ↦ ?_
  have hprod : multiIndexMonomial z α * star (multiIndexMonomial w α) =
      ∏ j : Fin 2, (z j * star (w j)) ^ (α j) := by
    simp [multiIndexMonomial_def, star_pow, mul_pow, Finset.prod_mul_distrib]
  change ‖(multiIndexMonomial z α * star (multiIndexMonomial w α)) •
    (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)‖ ≤ _
  rw [hprod, norm_smul, norm_prod]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  simp [norm_pow]

private lemma invSqrtWeights_eq_refl_of_eq_refl {d : ℕ} {C : (Fin d → ℕ) → (E ≃L[ℂ] E)}
    (hpos : ∀ α, (C α : E →L[ℂ] E).IsPositive) {α : Fin d → ℕ}
    (hC : C α = ContinuousLinearEquiv.refl ℂ E) :
    invSqrtWeights C hpos α = ContinuousLinearEquiv.refl ℂ E := by
  have hsymm_sq : ((invSqrtWeights C hpos α).symm : E →L[ℂ] E) = CFC.sqrt (C α : E →L[ℂ] E) :=
    coe_invSqrtWeights_symm C hpos α
  have hC1 : (C α : E →L[ℂ] E) = 1 := by
    ext x; simp [hC]
  have hsqrt1 : CFC.sqrt (1 : E →L[ℂ] E) = 1 := by
    calc CFC.sqrt (1 : E →L[ℂ] E)
        = CFC.sqrt ((1 : E →L[ℂ] E) * (1 : E →L[ℂ] E)) := by rw [one_mul]
      _ = 1 := CFC.sqrt_mul_self (1 : E →L[ℂ] E) zero_le_one
  have hsymm_eq : (invSqrtWeights C hpos α).symm = ContinuousLinearEquiv.refl ℂ E := by
    ext x
    have hx := DFunLike.congr_fun hsymm_sq x
    change (invSqrtWeights C hpos α).symm x = (CFC.sqrt (C α : E →L[ℂ] E)) x at hx
    rw [hC1, hsqrt1] at hx
    simpa using hx
  have hinv := congrArg ContinuousLinearEquiv.symm hsymm_eq
  simpa using hinv

private lemma ell2NatId_hasBoundedCoordMul :
    HasBoundedCoordMul (Ω := unitBall 2)
      (DiagonalHolomorphicRKHS (unitBall 2) ell2NatIdKernelCoeff
        isConvergent_ell2NatIdKernelCoeff isPositive_ell2NatIdKernelCoeff) := by
  rw [hasBoundedCoordMul_iff_isBoundedCoordMul
    (kernel_diagonalHolomorphicRKHS (unitBall 2) ell2NatIdKernelCoeff
      isConvergent_ell2NatIdKernelCoeff isPositive_ell2NatIdKernelCoeff)
    (isOpen_unitBall 2) (zero_mem_unitBall 2) isConvergent_ell2NatIdKernelCoeff
    isPositive_ell2NatIdKernelCoeff, isBoundedCoordMul_iff_bddAbove]
  intro j
  refine ⟨1, ?_⟩
  rintro _ ⟨α, rfl⟩
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  have hid : ∀ γ : Fin 2 → ℕ,
      invSqrtWeights ell2NatIdKernelCoeff isPositive_ell2NatIdKernelCoeff γ =
        ContinuousLinearEquiv.refl ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := fun γ ↦
    invSqrtWeights_eq_refl_of_eq_refl isPositive_ell2NatIdKernelCoeff rfl
  simp [hid (α + Pi.single j 1), hid α]

/-- Infinite-dimensional witness on $\ell^2(\mathbb{N})$ ($d = 2$, $n = 1$): $\mathscr{M}_z$
on the unperturbed and finitely perturbed holomorphic reproducing kernel Hilbert spaces are
similar yet not unitarily equivalent. -/
theorem ell2NatFinitePerturb_witness :
    ∃ (hH : HasBoundedCoordMul (Ω := unitBall 2)
        (DiagonalHolomorphicRKHS (unitBall 2) ell2NatIdKernelCoeff
          isConvergent_ell2NatIdKernelCoeff isPositive_ell2NatIdKernelCoeff))
      (hH' : HasBoundedCoordMul (Ω := unitBall 2)
        (DiagonalHolomorphicRKHS (unitBall 2)
          (finitePerturbWeights ell2NatIdKernelCoeff ell2NatPerturbKernelCoeff 1)
          (isConvergentDiagonalKernel_finitePerturbWeights 1 isConvergent_ell2NatIdKernelCoeff)
          (isPositive_finitePerturbWeights isPositive_ell2NatIdKernelCoeff
            isPositive_ell2NatPerturbKernelCoeff))),
      ContinuousLinearMap.AreSimilarTuple
        (coordMulTuple (Ω := unitBall 2)
          (DiagonalHolomorphicRKHS (unitBall 2) ell2NatIdKernelCoeff
            isConvergent_ell2NatIdKernelCoeff isPositive_ell2NatIdKernelCoeff) hH)
        (coordMulTuple (Ω := unitBall 2)
          (DiagonalHolomorphicRKHS (unitBall 2)
            (finitePerturbWeights ell2NatIdKernelCoeff ell2NatPerturbKernelCoeff 1)
            (isConvergentDiagonalKernel_finitePerturbWeights 1 isConvergent_ell2NatIdKernelCoeff)
            (isPositive_finitePerturbWeights isPositive_ell2NatIdKernelCoeff
              isPositive_ell2NatPerturbKernelCoeff)) hH') ∧
      ¬ ContinuousLinearMap.AreUnitarilyEquivalentTuple
        (coordMulTuple (Ω := unitBall 2)
          (DiagonalHolomorphicRKHS (unitBall 2) ell2NatIdKernelCoeff
            isConvergent_ell2NatIdKernelCoeff isPositive_ell2NatIdKernelCoeff) hH)
        (coordMulTuple (Ω := unitBall 2)
          (DiagonalHolomorphicRKHS (unitBall 2)
            (finitePerturbWeights ell2NatIdKernelCoeff ell2NatPerturbKernelCoeff 1)
            (isConvergentDiagonalKernel_finitePerturbWeights 1 isConvergent_ell2NatIdKernelCoeff)
            (isPositive_finitePerturbWeights isPositive_ell2NatIdKernelCoeff
              isPositive_ell2NatPerturbKernelCoeff)) hH') := by
  let C := ell2NatIdKernelCoeff
  let D := ell2NatPerturbKernelCoeff
  let C' := finitePerturbWeights C D 1
  have hconv' := isConvergentDiagonalKernel_finitePerturbWeights (D := D) 1
    isConvergent_ell2NatIdKernelCoeff
  have hpos' := isPositive_finitePerturbWeights isPositive_ell2NatIdKernelCoeff
    isPositive_ell2NatPerturbKernelCoeff (n := 1)
  have hK := kernel_diagonalHolomorphicRKHS (unitBall 2) C isConvergent_ell2NatIdKernelCoeff
    isPositive_ell2NatIdKernelCoeff
  have hK' := kernel_diagonalHolomorphicRKHS (unitBall 2) C' hconv' hpos'
  have hH' := finitePerturb_hasBoundedCoordMul 1 hK hK' (isOpen_unitBall 2) (zero_mem_unitBall 2)
    isConvergent_ell2NatIdKernelCoeff isPositive_ell2NatIdKernelCoeff
    isPositive_ell2NatPerturbKernelCoeff ell2NatId_hasBoundedCoordMul
  refine ⟨ell2NatId_hasBoundedCoordMul, hH',
    finitePerturb_areSimilarTuple 1 hK hK' (isOpen_unitBall 2) (zero_mem_unitBall 2)
      isConvergent_ell2NatIdKernelCoeff isPositive_ell2NatIdKernelCoeff
      isPositive_ell2NatPerturbKernelCoeff ell2NatId_hasBoundedCoordMul, ?_⟩
  intro hu
  have hu₁ := areUnitarilyEquivalentTuple_coordMulTuple_diagonalKernel hK (isOpen_unitBall 2)
    (zero_mem_unitBall 2) isConvergent_ell2NatIdKernelCoeff isPositive_ell2NatIdKernelCoeff
    ell2NatId_hasBoundedCoordMul
  have hu₂ := areUnitarilyEquivalentTuple_coordMulTuple_diagonalKernel hK' (isOpen_unitBall 2)
    (zero_mem_unitBall 2) hconv' hpos' hH'
  have huB : ContinuousLinearMap.AreUnitarilyEquivalentTuple
      (InnerProductSpace.coordMulTuple (invSqrtWeights C isPositive_ell2NatIdKernelCoeff)
        ((hasBoundedCoordMul_iff_isBoundedCoordMul hK (isOpen_unitBall 2) (zero_mem_unitBall 2)
          isConvergent_ell2NatIdKernelCoeff isPositive_ell2NatIdKernelCoeff).mp
            ell2NatId_hasBoundedCoordMul))
      (InnerProductSpace.coordMulTuple (invSqrtWeights C' hpos')
        ((hasBoundedCoordMul_iff_isBoundedCoordMul hK' (isOpen_unitBall 2) (zero_mem_unitBall 2)
          hconv' hpos').mp hH')) :=
    hu₁.symm.trans (hu.trans hu₂)
  rw [coordMulTuple_areUnitarilyEquivalent_iff] at huB
  obtain ⟨V, hV⟩ := huB
  have hC0 : C 0 = ContinuousLinearEquiv.refl ℂ _ := rfl
  have hC'0 : C' 0 = ContinuousLinearEquiv.refl ℂ _ := by
    change finitePerturbWeights C D 1 0 = _
    rw [finitePerturbWeights_apply_le (by simp)]
    simp [D, ell2NatPerturbKernelCoeff]
  have hV0 := hV 0
  have hB0 : (invSqrtWeights C isPositive_ell2NatIdKernelCoeff 0 :
      lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2).adjoint ∘L
      (invSqrtWeights C isPositive_ell2NatIdKernelCoeff 0 :
        lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) =
      ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := by
    rw [adjoint_invSqrtWeights_comp_self, hC0]; rfl
  have hB'0 : (invSqrtWeights C' hpos' 0 :
      lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2).adjoint ∘L
      (invSqrtWeights C' hpos' 0 :
        lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) =
      ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := by
    rw [adjoint_invSqrtWeights_comp_self, hC'0]; rfl
  have hV_id : (V : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2).adjoint ∘L
      (V : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) =
      ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := by
    have hV0' : (invSqrtWeights C' hpos' 0 :
        lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2).adjoint ∘L
        (invSqrtWeights C' hpos' 0 :
          lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) =
        (V : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2).adjoint ∘L
          ((invSqrtWeights C isPositive_ell2NatIdKernelCoeff 0 :
            lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2).adjoint ∘L
          (invSqrtWeights C isPositive_ell2NatIdKernelCoeff 0 :
            lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)) ∘L
          (V : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) := by
      simpa only [← ContinuousLinearMap.comp_assoc] using hV0
    rw [hB0, hB'0, ContinuousLinearMap.id_comp] at hV0'
    exact hV0'.symm
  let α₁ : Fin 2 → ℕ := Pi.single 0 1
  have hV1 : (invSqrtWeights C' hpos' α₁ :
      lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2).adjoint ∘L
      (invSqrtWeights C' hpos' α₁ :
        lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) =
      (V : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2).adjoint ∘L
        ((invSqrtWeights C isPositive_ell2NatIdKernelCoeff α₁ :
          lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2).adjoint ∘L
        (invSqrtWeights C isPositive_ell2NatIdKernelCoeff α₁ :
          lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)) ∘L
        (V : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) := by
    simpa only [← ContinuousLinearMap.comp_assoc] using hV α₁
  have hC1 : C α₁ = ContinuousLinearEquiv.refl ℂ _ := rfl
  have hC'1 : (C' α₁).symm = Units.mk0 (4 : ℂ) (by norm_num) •
      ContinuousLinearEquiv.refl ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := by
    have hdeg : multiIndexDeg α₁ ≤ 1 := by simp [α₁]
    have hne : α₁ ≠ 0 := fun h ↦ by simpa [α₁] using congrFun h 0
    have hC'eq : C' α₁ = Units.mk0 ((4⁻¹ : ℝ) : ℂ) (by norm_num) •
        ContinuousLinearEquiv.refl ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := by
      change finitePerturbWeights C D 1 α₁ = _
      rw [finitePerturbWeights_apply_le hdeg]
      simp [D, ell2NatPerturbKernelCoeff, hne]
    ext x i
    rw [hC'eq]
    simp [ContinuousLinearEquiv.smul_apply]
  have hB1 : (invSqrtWeights C isPositive_ell2NatIdKernelCoeff α₁ :
      lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2).adjoint ∘L
      (invSqrtWeights C isPositive_ell2NatIdKernelCoeff α₁ :
        lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) =
      ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := by
    rw [adjoint_invSqrtWeights_comp_self, hC1]; rfl
  rw [hB1, ContinuousLinearMap.id_comp, hV_id] at hV1
  have hC'1_coe : ((C' α₁).symm : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) =
      (4 : ℂ) • ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := by
    ext x i
    change ((C' α₁).symm x) i = _
    rw [hC'1]
    simp
  rw [adjoint_invSqrtWeights_comp_self, hC'1_coe] at hV1
  let e₀ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 (0 : ℕ) (1 : ℂ)
  have heq := congrArg (fun T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 ↦ T e₀ 0) hV1
  simp [e₀] at heq

end FinitePerturbation

/-! ### Section 3, Proposition 2: Diagonal Wallach kernels on $\mathbb{B}_d$ -/

section WallachDiagonal

/-- Diagonal matrix-valued Wallach kernel
$\kappa(z, w) = \mathrm{diag}\big((1 - \langle z, w\rangle)^{-\lambda},
(1 - \langle z, w\rangle)^{-\mu}\big)$ on the open unit ball $\mathbb{B}_d$. -/
@[expose]
def wallachDiagonalKernel (d : ℕ) (lam mu : ℝ) :
    Matrix (↥(unitBall d)) (↥(unitBall d))
      (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
  Matrix.of fun z w ↦
    Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
      (Matrix.diagonal
        ![1 / (1 - ⟪w.1, z.1⟫_ℂ) ^ (lam : ℂ), 1 / (1 - ⟪w.1, z.1⟫_ℂ) ^ (mu : ℂ)])

/-- Definitional unfolding of `RKHS.wallachDiagonalKernel`. -/
theorem wallachDiagonalKernel_def (d : ℕ) (lam mu : ℝ) (z w : ↥(unitBall d)) :
    wallachDiagonalKernel d lam mu z w =
      Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
        (Matrix.diagonal
          ![1 / (1 - ⟪w.1, z.1⟫_ℂ) ^ (lam : ℂ), 1 / (1 - ⟪w.1, z.1⟫_ℂ) ^ (mu : ℂ)]) :=
  rfl

@[simp]
theorem wallachDiagonalKernel_apply (d : ℕ) (lam mu : ℝ) (z w : ↥(unitBall d)) :
    wallachDiagonalKernel d lam mu z w =
      Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
        (Matrix.diagonal
          ![1 / (1 - ⟪w.1, z.1⟫_ℂ) ^ (lam : ℂ), 1 / (1 - ⟪w.1, z.1⟫_ℂ) ^ (mu : ℂ)]) :=
  rfl

/-- Positive invertible operator coefficients
$C_\alpha = \frac{1}{\alpha!} \mathrm{diag}((\lambda)_{|\alpha|}, (\mu)_{|\alpha|})$ for
`wallachDiagonalKernel d lam mu`. -/
@[expose]
def wallachDiagWeights (d : ℕ) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) :
    (Fin d → ℕ) → (EuclideanSpace ℂ (Fin 2) ≃L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
  fun α ↦
    Matrix.toEuclideanCLE
      (((multiIndexFactorial α : ℝ)⁻¹ : ℝ) • Matrix.pochhammerDiag lam mu (multiIndexDeg α))
      (((Matrix.pochhammerDiag_posDef hlam hmu (multiIndexDeg α)).smul
        (inv_pos.mpr (Nat.cast_pos.mpr (multiIndexFactorial_pos α)))).det_pos.ne')

private lemma coe_wallachDiagWeights (d : ℕ) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (α : Fin d → ℕ) :
    (wallachDiagWeights d hlam hmu α :
        EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
      (multiIndexFactorial α : ℝ)⁻¹ •
        Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
          (Matrix.pochhammerDiag lam mu (multiIndexDeg α)) := by
  rw [wallachDiagWeights, Matrix.coe_toEuclideanCLE, Matrix.toEuclideanCLM_smul_real]

/-- Positivity of `wallachDiagWeights d hlam hmu`. -/
theorem isPositive_wallachDiagWeights (d : ℕ) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (α : Fin d → ℕ) :
    (wallachDiagWeights d hlam hmu α :
      EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).IsPositive := by
  rw [coe_wallachDiagWeights, ← Matrix.toEuclideanCLM_smul_real,
    Matrix.isPositive_toEuclideanCLM_iff]
  exact ((Matrix.pochhammerDiag_posDef hlam hmu (multiIndexDeg α)).smul
    (inv_pos.mpr (Nat.cast_pos.mpr (multiIndexFactorial_pos α)))).posSemidef

private lemma hasSum_wallachDiagSeries {d : ℕ} {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    {z w : EuclideanSpace ℂ (Fin d)} (hz : z ∈ unitBall d) (hw : w ∈ unitBall d) :
    HasSum
      (fun α : Fin d → ℕ ↦
        (multiIndexMonomial z α * star (multiIndexMonomial w α)) •
          (wallachDiagWeights d hlam hmu α :
            EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
        (Matrix.diagonal
          ![1 / (1 - ⟪w, z⟫_ℂ) ^ (lam : ℂ), 1 / (1 - ⟪w, z⟫_ℂ) ^ (mu : ℂ)])) := by
  have hz' : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 := by simpa [unitBall_def] using hz
  have hw' : w ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 := by simpa [unitBall_def] using hw
  have h1 := hasSum_wallachScalarKernel hlam hz' hw'
  have h2 := hasSum_wallachScalarKernel hmu hz' hw'
  let M : (Fin d → ℕ) → Matrix (Fin 2) (Fin 2) ℂ := fun α ↦
    Matrix.diagonal
      ![((Real.risingFactorial lam (multiIndexDeg α) : ℂ) / (multiIndexFactorial α : ℂ)) *
          (multiIndexMonomial z α * star (multiIndexMonomial w α)),
        ((Real.risingFactorial mu (multiIndexDeg α) : ℂ) / (multiIndexFactorial α : ℂ)) *
          (multiIndexMonomial z α * star (multiIndexMonomial w α))]
  have hM_sum : HasSum M
      (Matrix.diagonal
        ![1 / (1 - ⟪w, z⟫_ℂ) ^ (lam : ℂ), 1 / (1 - ⟪w, z⟫_ℂ) ^ (mu : ℂ)]) := by
    change HasSum (fun (α : Fin d → ℕ) (i : Fin 2) (j : Fin 2) ↦ M α i j)
      (fun i j ↦ (Matrix.diagonal
        ![1 / (1 - ⟪w, z⟫_ℂ) ^ (lam : ℂ), 1 / (1 - ⟪w, z⟫_ℂ) ^ (mu : ℂ)]) i j)
    rw [Pi.hasSum]
    intro i
    rw [Pi.hasSum]
    intro j
    fin_cases i <;> fin_cases j
    · simpa [M, one_div] using h1
    · simp [M, hasSum_zero]
    · simp [M, hasSum_zero]
    · simpa [M, one_div] using h2
  have hCLM := hM_sum.map (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).toAddMonoidHom
    Matrix.continuous_toEuclideanCLM
  refine hCLM.congr_fun fun α ↦ ?_
  dsimp only [M]
  change (multiIndexMonomial z α * star (multiIndexMonomial w α)) •
      (wallachDiagWeights d hlam hmu α :
        EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
    Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
      (Matrix.diagonal
        ![↑(Real.risingFactorial lam (multiIndexDeg α)) / ↑(multiIndexFactorial α) *
            (multiIndexMonomial z α * star (multiIndexMonomial w α)),
          ↑(Real.risingFactorial mu (multiIndexDeg α)) / ↑(multiIndexFactorial α) *
            (multiIndexMonomial z α * star (multiIndexMonomial w α))])
  rw [coe_wallachDiagWeights, ← Matrix.toEuclideanCLM_smul_real]
  have hreal : ((multiIndexFactorial α : ℝ)⁻¹ •
      Matrix.pochhammerDiag lam mu (multiIndexDeg α)) =
      ((multiIndexFactorial α : ℂ)⁻¹) • Matrix.pochhammerDiag lam mu (multiIndexDeg α) := by
    ext i j; simp [Complex.real_smul]
  rw [hreal, ← map_smul (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ))]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.pochhammerDiag_def] <;> ring

/-- Convergence of the diagonal series for `wallachDiagWeights d hlam hmu` on `unitBall d`. -/
theorem isConvergentDiagonalKernel_wallachDiagWeights (d : ℕ) {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) :
    IsConvergentDiagonalKernel (unitBall d) (wallachDiagWeights d hlam hmu) :=
  fun _ hz _ hw ↦ (hasSum_wallachDiagSeries hlam hmu hz hw).summable

/-- Identification `diagonalKernel (unitBall d) (wallachDiagWeights d hlam hmu) =
wallachDiagonalKernel d lam mu`. -/
@[simp]
theorem diagonalKernel_wallachDiagWeights_eq (d : ℕ) {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) :
    diagonalKernel (unitBall d) (wallachDiagWeights d hlam hmu) =
      wallachDiagonalKernel d lam mu := by
  refine Matrix.ext fun z w ↦ ?_
  rw [diagonalKernel_apply, wallachDiagonalKernel_apply]
  exact (hasSum_wallachDiagSeries hlam hmu z.2 w.2).tsum_eq

private lemma coord_succ_div_rising_le {x : ℝ} (hx : 0 < x) {d : ℕ}
    (α : Fin d → ℕ) (j : Fin d) :
    ((α j + 1 : ℕ) : ℝ) / (x + multiIndexDeg α) ≤ max 1 x⁻¹ := by
  rw [div_le_iff₀ (by positivity)]
  have hj_le : (α j : ℝ) ≤ multiIndexDeg α := by
    rw [multiIndexDeg_def]
    exact_mod_cast Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  by_cases hx1 : 1 ≤ x
  · calc ((α j + 1 : ℕ) : ℝ) = (α j : ℝ) + 1 := by push_cast; ring
      _ ≤ (multiIndexDeg α : ℝ) + x := by linarith
      _ = 1 * (x + (multiIndexDeg α : ℝ)) := by ring
      _ ≤ max 1 x⁻¹ * (x + (multiIndexDeg α : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_left 1 x⁻¹) (by positivity)
  · have hx_lt : x < 1 := not_le.mp hx1
    have h1_le : 1 ≤ x⁻¹ := (one_le_inv₀ hx).mpr hx_lt.le
    calc ((α j + 1 : ℕ) : ℝ) = (α j : ℝ) + 1 := by push_cast; ring
      _ ≤ (multiIndexDeg α : ℝ) + 1 := by linarith
      _ ≤ x⁻¹ * (multiIndexDeg α : ℝ) + x⁻¹ * x := by
          rw [inv_mul_cancel₀ hx.ne']
          linarith [le_mul_of_one_le_left (Nat.cast_nonneg (multiIndexDeg α)) h1_le]
      _ = x⁻¹ * (x + (multiIndexDeg α : ℝ)) := by ring
      _ ≤ max 1 x⁻¹ * (x + (multiIndexDeg α : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_right 1 x⁻¹) (by positivity)

private lemma wallachDiagWeights_symm_coe {d : ℕ} {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (γ : Fin d → ℕ) :
    ((wallachDiagWeights d hx hy γ).symm :
        EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
      (multiIndexFactorial γ : ℝ) •
        Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
          (Matrix.pochhammerInvDiag x y (multiIndexDeg γ)) := by
  let c : ℝ := (multiIndexFactorial γ : ℝ)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (Nat.cast_pos.mpr (multiIndexFactorial_pos γ))
  let Wcle := wallachDiagWeights d hx hy γ
  let Mcle := Matrix.toEuclideanCLE (Matrix.pochhammerDiag x y (multiIndexDeg γ))
    (Matrix.pochhammerDiag_posDef hx hy (multiIndexDeg γ)).det_pos.ne'
  have hW_coe : (Wcle : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
      c • (Mcle : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := by
    dsimp only [Wcle, Mcle, c]
    rw [coe_wallachDiagWeights, Matrix.coe_toEuclideanCLE]
  have hleft :
      (Wcle : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ∘L
        (c⁻¹ • (Mcle.symm : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) =
        ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)) := by
    rw [hW_coe, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul,
      mul_inv_cancel₀ hc_pos.ne', one_smul]
    ext v
    simp
  have hWsymm_eq : (Wcle.symm : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
      c⁻¹ • (Mcle.symm : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have hv := DFunLike.congr_fun hleft v
    have hv' := congrArg (fun u ↦ Wcle.symm u) hv
    change Wcle.symm (Wcle (c⁻¹ • Mcle.symm v)) = Wcle.symm v at hv'
    rw [Wcle.symm_apply_apply] at hv'
    exact hv'.symm
  change (Wcle.symm : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) = _
  rw [hWsymm_eq]
  dsimp only [Mcle]
  rw [Matrix.coe_toEuclideanCLE_symm, ← Matrix.pochhammerInvDiag_eq_inv hx hy]
  simp [c, inv_inv]

/-- Boundedness of the coordinate multiplication tuple $\mathscr{M}_z$ on any `RKHS` over
`↥(unitBall d)` with kernel `wallachDiagonalKernel d lam mu`. -/
theorem wallachDiagonalKernel_hasBoundedCoordMul {d : ℕ} {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [RKHS ℂ H (↥(unitBall d)) (EuclideanSpace ℂ (Fin 2))]
    (hK : RKHS.kernel H = wallachDiagonalKernel d lam mu) :
    HasBoundedCoordMul (Ω := unitBall d) H := by
  have hK' : RKHS.kernel H = diagonalKernel (unitBall d) (wallachDiagWeights d hlam hmu) :=
    hK.trans (diagonalKernel_wallachDiagWeights_eq d hlam hmu).symm
  have hconv := isConvergentDiagonalKernel_wallachDiagWeights d hlam hmu
  have hpos := isPositive_wallachDiagWeights d hlam hmu
  rw [hasBoundedCoordMul_iff_isBoundedCoordMul hK' (isOpen_unitBall d) (zero_mem_unitBall d)
    hconv hpos, isBoundedCoordMul_iff_bddAbove]
  let B := invSqrtWeights (wallachDiagWeights d hlam hmu) hpos
  let K : ℝ := max (max 1 lam⁻¹) (max 1 mu⁻¹)
  have hK_pos : 0 < K :=
    lt_of_lt_of_le zero_lt_one (le_trans (le_max_left 1 lam⁻¹) (le_max_left _ _))
  intro j
  refine ⟨Real.sqrt K, ?_⟩
  rintro _ ⟨α, rfl⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg K) fun x ↦ ?_
  let y := (B α).symm x
  have hBx : (B α : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) y = x :=
    ContinuousLinearEquiv.apply_symm_apply (B α) x
  have hnorm_y : ‖x‖ ^ 2 = RCLike.re
      ⟪((B α : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).adjoint ∘L
        (B α : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) y, y⟫_ℂ := by
    rw [← hBx, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
      inner_self_eq_norm_sq_to_K]
    change RCLike.re ((‖(B α : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) y‖ ^ 2 :
      ℝ) : ℂ) = _
    simp
  have hnorm_lhs :
      ‖(B (α + Pi.single j 1) :
          EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ((B α).symm x)‖ ^ 2 =
        RCLike.re ⟪((B (α + Pi.single j 1) :
            EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).adjoint ∘L
          (B (α + Pi.single j 1) :
            EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) y, y⟫_ℂ := by
    change ‖(B (α + Pi.single j 1) :
      EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) y‖ ^ 2 = _
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
      inner_self_eq_norm_sq_to_K]
    change RCLike.re ((‖(B (α + Pi.single j 1) :
      EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) y‖ ^ 2 : ℝ) : ℂ) = _
    simp
  have hle_op :
      ((B (α + Pi.single j 1) :
          EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).adjoint ∘L
        (B (α + Pi.single j 1) :
          EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) ≤
      K • ((B α : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).adjoint ∘L
        (B α : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) := by
    rw [adjoint_invSqrtWeights_comp_self, adjoint_invSqrtWeights_comp_self]
    rw [wallachDiagWeights_symm_coe hlam hmu (α + Pi.single j 1),
      wallachDiagWeights_symm_coe hlam hmu α, smul_smul,
      ← Matrix.toEuclideanCLM_smul_real, ← Matrix.toEuclideanCLM_smul_real,
      Matrix.toEuclideanCLM_le_iff, Matrix.le_iff]
    have hmat_eq :
        (K * (multiIndexFactorial α : ℝ)) • Matrix.pochhammerInvDiag lam mu (multiIndexDeg α) -
          (multiIndexFactorial (α + Pi.single j 1) : ℝ) •
            Matrix.pochhammerInvDiag lam mu (multiIndexDeg (α + Pi.single j 1)) =
          Matrix.diagonal ![((K * (multiIndexFactorial α : ℝ) *
              (Real.risingFactorial lam (multiIndexDeg α))⁻¹ -
            (multiIndexFactorial (α + Pi.single j 1) : ℝ) *
              (Real.risingFactorial lam (multiIndexDeg (α + Pi.single j 1)))⁻¹ : ℝ) : ℂ),
            ((K * (multiIndexFactorial α : ℝ) *
              (Real.risingFactorial mu (multiIndexDeg α))⁻¹ -
            (multiIndexFactorial (α + Pi.single j 1) : ℝ) *
              (Real.risingFactorial mu (multiIndexDeg (α + Pi.single j 1)))⁻¹ : ℝ) : ℂ)] := by
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [Matrix.pochhammerInvDiag_def, Complex.real_smul]
    rw [hmat_eq, Matrix.posSemidef_diagonal_iff]
    intro i
    have hentry_le : ∀ {r : ℝ} (hr : 0 < r), max 1 r⁻¹ ≤ K →
        (multiIndexFactorial (α + Pi.single j 1) : ℝ) *
          (Real.risingFactorial r (multiIndexDeg (α + Pi.single j 1)))⁻¹ ≤
          K * (multiIndexFactorial α : ℝ) * (Real.risingFactorial r (multiIndexDeg α))⁻¹ := by
      intro r hr hrK
      rw [multiIndexFactorial_add_single, multiIndexDeg_add, multiIndexDeg_single,
        Real.risingFactorial_succ hr, Nat.cast_mul, mul_inv,
        mul_comm (r + (multiIndexDeg α : ℝ))⁻¹]
      have hfac : ((α j + 1 : ℕ) : ℝ) * (multiIndexFactorial α : ℝ) *
          ((Real.risingFactorial r (multiIndexDeg α))⁻¹ * (r + (multiIndexDeg α : ℝ))⁻¹) =
          (((α j + 1 : ℕ) : ℝ) / (r + multiIndexDeg α)) *
            ((multiIndexFactorial α : ℝ) * (Real.risingFactorial r (multiIndexDeg α))⁻¹) := by
        ring
      rw [hfac, mul_assoc K]
      exact mul_le_mul_of_nonneg_right ((coord_succ_div_rising_le hr α j).trans hrK)
        (mul_nonneg (Nat.cast_nonneg _) (inv_nonneg.mpr (Real.risingFactorial_pos hr _).le))
    fin_cases i
    · dsimp
      rw [Complex.zero_le_real, sub_nonneg]
      exact hentry_le hlam (le_max_left _ _)
    · dsimp
      rw [Complex.zero_le_real, sub_nonneg]
      exact hentry_le hmu (le_max_right _ _)
  have hsq_le :
      ‖(B (α + Pi.single j 1) :
        EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ((B α).symm x)‖ ^ 2 ≤
        K * ‖x‖ ^ 2 := by
    have hdiff := ContinuousLinearMap.le_def.mp hle_op
    have hy_nn := ((ContinuousLinearMap.isPositive_iff_complex _).mp hdiff y).2
    have hre : RCLike.re ⟪(K •
        ((B α : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).adjoint ∘L
          (B α : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) -
        ((B (α + Pi.single j 1) :
            EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).adjoint ∘L
          (B (α + Pi.single j 1) :
            EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))) y, y⟫_ℂ =
        K * ‖x‖ ^ 2 - ‖(B (α + Pi.single j 1) :
          EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ((B α).symm x)‖ ^ 2 := by
      rw [sub_apply, smul_apply, inner_sub_left, ← algebraMap_smul ℂ K,
        RCLike.algebraMap_eq_ofReal, inner_smul_left, RCLike.conj_ofReal, map_sub,
        RCLike.re_ofReal_mul, hnorm_y, hnorm_lhs]
    rw [hre] at hy_nn
    linarith
  have hsqrt := Real.sqrt_le_sqrt hsq_le
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hK_pos.le, Real.sqrt_sq (norm_nonneg _)] at hsqrt
  exact hsqrt

/-- The kernel `wallachDiagonalKernel d lam mu` is $\mathcal{U}(d)$-invariant (hence
quasi-invariant with $J_u = I$). -/
theorem wallachDiagonalKernel_isUnitaryQuasiInvariant (d : ℕ) (lam mu : ℝ) :
    IsUnitaryQuasiInvariantKernel (wallachDiagonalKernel d lam mu) := by
  intro u
  refine ⟨LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ (Fin 2)), fun z w ↦ ?_⟩
  have hid : ((LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ (Fin 2)) :
      EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) =
      ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)) := rfl
  rw [hid, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.comp_id,
    ContinuousLinearMap.id_comp, wallachDiagonalKernel_apply, wallachDiagonalKernel_apply,
    inner_unitaryBallAct u w z]

/-- The coordinate multiplication tuple $\mathscr{M}_z$ on any `RKHS` over `↥(unitBall d)` with
kernel `wallachDiagonalKernel d lam mu` is $\mathcal{U}(d)$-homogeneous. -/
theorem wallachDiagonalKernel_isUnitaryHomogeneous {d : ℕ} {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [RKHS ℂ H (↥(unitBall d)) (EuclideanSpace ℂ (Fin 2))]
    (hK : RKHS.kernel H = wallachDiagonalKernel d lam mu) :
    IsUnitaryHomogeneous
      (coordMulTuple (Ω := unitBall d) H (wallachDiagonalKernel_hasBoundedCoordMul hlam hmu hK)) :=
  isUnitaryHomogeneous_of_isUnitaryQuasiInvariantKernel
    (wallachDiagonalKernel_hasBoundedCoordMul hlam hmu hK)
    (hK ▸ wallachDiagonalKernel_isUnitaryQuasiInvariant d lam mu)

/-- For $d \ge 1$ and strictly positive real parameters $\lambda, \mu, \tilde{\lambda},
\tilde{\mu} > 0$, the commuting coordinate multiplication tuples $\mathscr{M}_z$ on
$\mathcal{H}(\kappa)$ and $\mathcal{H}(\tilde{\kappa})$ over $\mathbb{B}_d$ are similar if and
only if $\{\lambda, \mu\} = \{\tilde{\lambda}, \tilde{\mu}\}$. -/
theorem wallachDiagonalKernel_areSimilarTuple_iff {d : ℕ} [NeZero d]
    {lam mu lam' mu' : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (hlam' : 0 < lam') (hmu' : 0 < mu')
    {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
    [RKHS ℂ H (↥(unitBall d)) (EuclideanSpace ℂ (Fin 2))]
    [RKHS ℂ H' (↥(unitBall d)) (EuclideanSpace ℂ (Fin 2))]
    (hK : RKHS.kernel H = wallachDiagonalKernel d lam mu)
    (hK' : RKHS.kernel H' = wallachDiagonalKernel d lam' mu') :
    ContinuousLinearMap.AreSimilarTuple
      (coordMulTuple (Ω := unitBall d) H (wallachDiagonalKernel_hasBoundedCoordMul hlam hmu hK))
      (coordMulTuple (Ω := unitBall d) H'
        (wallachDiagonalKernel_hasBoundedCoordMul hlam' hmu' hK')) ↔
      ({lam, mu} : Set ℝ) = {lam', mu'} := by
  have hK_diag : RKHS.kernel H = diagonalKernel (unitBall d) (wallachDiagWeights d hlam hmu) :=
    hK.trans (diagonalKernel_wallachDiagWeights_eq d hlam hmu).symm
  have hK'_diag : RKHS.kernel H' = diagonalKernel (unitBall d) (wallachDiagWeights d hlam' hmu') :=
    hK'.trans (diagonalKernel_wallachDiagWeights_eq d hlam' hmu').symm
  have hconv := isConvergentDiagonalKernel_wallachDiagWeights d hlam hmu
  have hconv' := isConvergentDiagonalKernel_wallachDiagWeights d hlam' hmu'
  have hpos := isPositive_wallachDiagWeights d hlam hmu
  have hpos' := isPositive_wallachDiagWeights d hlam' hmu'
  have hH := wallachDiagonalKernel_hasBoundedCoordMul hlam hmu hK
  have hH' := wallachDiagonalKernel_hasBoundedCoordMul hlam' hmu' hK'
  have hu := areUnitarilyEquivalentTuple_coordMulTuple_diagonalKernel hK_diag (isOpen_unitBall d)
    (zero_mem_unitBall d) hconv hpos hH
  have hu' := areUnitarilyEquivalentTuple_coordMulTuple_diagonalKernel hK'_diag (isOpen_unitBall d)
    (zero_mem_unitBall d) hconv' hpos' hH'
  rw [hu.areSimilarTuple_iff hu', coordMulTuple_areSimilar_iff,
    ← Matrix.pochhammerInvDiag_loewner_iff_pair_eq hlam hmu hlam' hmu']
  have hsmul_real : ∀ (r : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ), (r : ℂ) • M = r • M :=
    fun r M ↦ by ext i j; simp [Complex.real_smul]
  have hgram : ∀ {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (α : Fin d → ℕ),
      (invSqrtWeights (wallachDiagWeights d hx hy)
          (isPositive_wallachDiagWeights d hx hy) α :
          EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).adjoint ∘L
        (invSqrtWeights (wallachDiagWeights d hx hy)
          (isPositive_wallachDiagWeights d hx hy) α :
          EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
        (multiIndexFactorial α : ℝ) •
          Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
            (Matrix.pochhammerInvDiag x y (multiIndexDeg α)) := fun hx hy α ↦ by
    rw [adjoint_invSqrtWeights_comp_self, wallachDiagWeights_symm_coe hx hy α]
  have hgram1 : ∀ α : Fin d → ℕ,
      (invSqrtWeights (wallachDiagWeights d hlam hmu) hpos α :
          EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).adjoint ∘L
        (invSqrtWeights (wallachDiagWeights d hlam hmu) hpos α :
          EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
        (multiIndexFactorial α : ℝ) •
          Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
            (Matrix.pochhammerInvDiag lam mu (multiIndexDeg α)) :=
    hgram hlam hmu
  have hgram2 : ∀ α : Fin d → ℕ,
      (invSqrtWeights (wallachDiagWeights d hlam' hmu') hpos' α :
          EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).adjoint ∘L
        (invSqrtWeights (wallachDiagWeights d hlam' hmu') hpos' α :
          EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
        (multiIndexFactorial α : ℝ) •
          Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
            (Matrix.pochhammerInvDiag lam' mu' (multiIndexDeg α)) :=
    hgram hlam' hmu'
  have hstep1 :
      (∃ C : EuclideanSpace ℂ (Fin 2) ≃L[ℂ] EuclideanSpace ℂ (Fin 2),
        ∃ m₁ > (0 : ℝ), ∃ m₂ > (0 : ℝ), ∀ α : Fin d → ℕ,
          m₁ • ((C : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).adjoint ∘L
            (invSqrtWeights (wallachDiagWeights d hlam hmu) hpos α :
              EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).adjoint ∘L
            (invSqrtWeights (wallachDiagWeights d hlam hmu) hpos α :
              EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ∘L
            (C : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) ≤
            (invSqrtWeights (wallachDiagWeights d hlam' hmu') hpos' α :
              EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).adjoint ∘L
              (invSqrtWeights (wallachDiagWeights d hlam' hmu') hpos' α :
                EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ∧
          (invSqrtWeights (wallachDiagWeights d hlam' hmu') hpos' α :
            EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).adjoint ∘L
            (invSqrtWeights (wallachDiagWeights d hlam' hmu') hpos' α :
              EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ≤
            m₂ • ((C : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).adjoint ∘L
              (invSqrtWeights (wallachDiagWeights d hlam hmu) hpos α :
                EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).adjoint ∘L
              (invSqrtWeights (wallachDiagWeights d hlam hmu) hpos α :
                EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ∘L
              (C : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))) ↔
      (∃ C : Matrix (Fin 2) (Fin 2) ℂ, IsUnit C ∧ ∃ m₁ > (0 : ℝ), ∃ m₂ > (0 : ℝ), ∀ n : ℕ,
        (m₁ : ℂ) • (C.conjTranspose * Matrix.pochhammerInvDiag lam mu n * C) ≤
          Matrix.pochhammerInvDiag lam' mu' n ∧
        Matrix.pochhammerInvDiag lam' mu' n ≤
          (m₂ : ℂ) • (C.conjTranspose * Matrix.pochhammerInvDiag lam mu n * C)) := by
    constructor
    · rintro ⟨K, m₁, hm₁, m₂, hm₂, hbound⟩
      let uK := Matrix.GeneralLinearGroup.ofEuclideanCLE K
      refine ⟨(uK : Matrix (Fin 2) (Fin 2) ℂ), uK.isUnit, m₁, hm₁, m₂, hm₂, fun n ↦ ?_⟩
      obtain ⟨α, rfl⟩ := multiIndexDeg_surjective (d := d) n
      have hKcoe : (K : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
          Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (uK : Matrix (Fin 2) (Fin 2) ℂ) :=
        (Matrix.GeneralLinearGroup.toEuclideanCLM_ofEuclideanCLE K).symm
      have hpos_fac : (0 : ℝ) < (multiIndexFactorial α : ℝ) :=
        Nat.cast_pos.mpr (multiIndexFactorial_pos α)
      obtain ⟨hb1, hb2⟩ := hbound α
      have hb1_mid : m₁ • ((K : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).adjoint ∘L
          ((invSqrtWeights (wallachDiagWeights d hlam hmu) hpos α :
              EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).adjoint ∘L
            (invSqrtWeights (wallachDiagWeights d hlam hmu) hpos α :
              EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) ∘L
          (K : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) ≤
          (invSqrtWeights (wallachDiagWeights d hlam' hmu') hpos' α :
            EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).adjoint ∘L
            (invSqrtWeights (wallachDiagWeights d hlam' hmu') hpos' α :
              EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := by
        simpa only [ContinuousLinearMap.comp_assoc] using hb1
      have hb2_mid : (invSqrtWeights (wallachDiagWeights d hlam' hmu') hpos' α :
            EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).adjoint ∘L
            (invSqrtWeights (wallachDiagWeights d hlam' hmu') hpos' α :
              EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ≤
          m₂ • ((K : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).adjoint ∘L
            ((invSqrtWeights (wallachDiagWeights d hlam hmu) hpos α :
                EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).adjoint ∘L
              (invSqrtWeights (wallachDiagWeights d hlam hmu) hpos α :
                EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) ∘L
            (K : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) := by
        simpa only [ContinuousLinearMap.comp_assoc] using hb2
      rw [hgram1 α, hgram2 α] at hb1_mid hb2_mid
      let Kclm : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := K
      have h1' : (multiIndexFactorial α : ℝ) •
          (m₁ • (Kclm.adjoint ∘L
            Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
              (Matrix.pochhammerInvDiag lam mu (multiIndexDeg α)) ∘L Kclm)) ≤
          (multiIndexFactorial α : ℝ) •
            Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
              (Matrix.pochhammerInvDiag lam' mu' (multiIndexDeg α)) := by
        simpa only [Kclm, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
          ContinuousLinearMap.comp_assoc, smul_comm m₁ (multiIndexFactorial α : ℝ)] using hb1_mid
      have h2' : (multiIndexFactorial α : ℝ) •
          Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
            (Matrix.pochhammerInvDiag lam' mu' (multiIndexDeg α)) ≤
          (multiIndexFactorial α : ℝ) •
            (m₂ • (Kclm.adjoint ∘L
              Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
                (Matrix.pochhammerInvDiag lam mu (multiIndexDeg α)) ∘L Kclm)) := by
        simpa only [Kclm, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
          ContinuousLinearMap.comp_assoc, smul_comm m₂ (multiIndexFactorial α : ℝ)] using hb2_mid
      rw [smul_real_le_smul_real_iff hpos_fac] at h1' h2'
      dsimp only [Kclm] at h1' h2'
      rw [hKcoe, ← Matrix.toEuclideanCLM_conjTranspose, ← Matrix.toEuclideanCLM_comp,
        ← Matrix.toEuclideanCLM_comp, ← Matrix.toEuclideanCLM_smul_real,
        Matrix.toEuclideanCLM_le_iff, ← hsmul_real, ← Matrix.mul_assoc] at h1' h2'
      exact ⟨h1', h2'⟩
    · rintro ⟨C, hC, m₁, hm₁, m₂, hm₂, hbound⟩
      have hCdet : C.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det C).mp hC |>.ne_zero
      let K := Matrix.toEuclideanCLE C hCdet
      refine ⟨K, m₁, hm₁, m₂, hm₂, fun α ↦ ?_⟩
      have hpos_fac : (0 : ℝ) < (multiIndexFactorial α : ℝ) :=
        Nat.cast_pos.mpr (multiIndexFactorial_pos α)
      obtain ⟨hb1, hb2⟩ := hbound (multiIndexDeg α)
      rw [Matrix.mul_assoc] at hb1 hb2
      rw [hsmul_real, ← Matrix.toEuclideanCLM_le_iff, Matrix.toEuclideanCLM_smul_real,
        Matrix.toEuclideanCLM_comp, Matrix.toEuclideanCLM_comp,
        Matrix.toEuclideanCLM_conjTranspose, ← Matrix.coe_toEuclideanCLE C hCdet] at hb1 hb2
      have h1' := (smul_real_le_smul_real_iff hpos_fac).mpr hb1
      have h2' := (smul_real_le_smul_real_iff hpos_fac).mpr hb2
      let Kclm : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := K
      have hmid1 : (multiIndexFactorial α : ℝ) •
          (m₁ • (Kclm.adjoint ∘L
            Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
              (Matrix.pochhammerInvDiag lam mu (multiIndexDeg α)) ∘L Kclm)) =
          m₁ • (Kclm.adjoint ∘L
            ((invSqrtWeights (wallachDiagWeights d hlam hmu) hpos α :
                EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).adjoint ∘L
              (invSqrtWeights (wallachDiagWeights d hlam hmu) hpos α :
                EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) ∘L Kclm) := by
        rw [hgram1 α, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
          smul_comm m₁ (multiIndexFactorial α : ℝ)]
      have hmid2 : (multiIndexFactorial α : ℝ) •
          (m₂ • (Kclm.adjoint ∘L
            Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
              (Matrix.pochhammerInvDiag lam mu (multiIndexDeg α)) ∘L Kclm)) =
          m₂ • (Kclm.adjoint ∘L
            ((invSqrtWeights (wallachDiagWeights d hlam hmu) hpos α :
                EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).adjoint ∘L
              (invSqrtWeights (wallachDiagWeights d hlam hmu) hpos α :
                EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) ∘L Kclm) := by
        rw [hgram1 α, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
          smul_comm m₂ (multiIndexFactorial α : ℝ)]
      rw [hmid1, ← hgram2 α] at h1'
      rw [hmid2, ← hgram2 α] at h2'
      refine ⟨?_, ?_⟩
      · simpa only [Kclm, K, ContinuousLinearMap.comp_assoc] using h1'
      · simpa only [Kclm, K, ContinuousLinearMap.comp_assoc] using h2'
  exact hstep1

/-- Non-vacuity witness on `DiagonalHolomorphicRKHS` over $\mathbb{B}_2$: parameters `(1, 2)` and
`(2, 1)` yield similar coordinate multiplication tuples, whereas `(1, 2)` and `(1, 3)` do not. -/
theorem wallachDiagonalKernel_witness :
    let h2 : (0 : ℝ) < 2 := by norm_num
    let h3 : (0 : ℝ) < 3 := by norm_num
    let H₁₂ := DiagonalHolomorphicRKHS (unitBall 2) (wallachDiagWeights 2 one_pos h2)
      (isConvergentDiagonalKernel_wallachDiagWeights 2 one_pos h2)
      (isPositive_wallachDiagWeights 2 one_pos h2)
    let H₂₁ := DiagonalHolomorphicRKHS (unitBall 2) (wallachDiagWeights 2 h2 one_pos)
      (isConvergentDiagonalKernel_wallachDiagWeights 2 h2 one_pos)
      (isPositive_wallachDiagWeights 2 h2 one_pos)
    let H₁₃ := DiagonalHolomorphicRKHS (unitBall 2) (wallachDiagWeights 2 one_pos h3)
      (isConvergentDiagonalKernel_wallachDiagWeights 2 one_pos h3)
      (isPositive_wallachDiagWeights 2 one_pos h3)
    let hK₁₂ := (kernel_diagonalHolomorphicRKHS (unitBall 2) (wallachDiagWeights 2 one_pos h2)
      (isConvergentDiagonalKernel_wallachDiagWeights 2 one_pos h2)
      (isPositive_wallachDiagWeights 2 one_pos h2)).trans
      (diagonalKernel_wallachDiagWeights_eq 2 one_pos h2)
    let hK₂₁ := (kernel_diagonalHolomorphicRKHS (unitBall 2) (wallachDiagWeights 2 h2 one_pos)
      (isConvergentDiagonalKernel_wallachDiagWeights 2 h2 one_pos)
      (isPositive_wallachDiagWeights 2 h2 one_pos)).trans
      (diagonalKernel_wallachDiagWeights_eq 2 h2 one_pos)
    let hK₁₃ := (kernel_diagonalHolomorphicRKHS (unitBall 2) (wallachDiagWeights 2 one_pos h3)
      (isConvergentDiagonalKernel_wallachDiagWeights 2 one_pos h3)
      (isPositive_wallachDiagWeights 2 one_pos h3)).trans
      (diagonalKernel_wallachDiagWeights_eq 2 one_pos h3)
    ContinuousLinearMap.AreSimilarTuple
      (coordMulTuple (Ω := unitBall 2) H₁₂
        (wallachDiagonalKernel_hasBoundedCoordMul one_pos h2 hK₁₂))
      (coordMulTuple (Ω := unitBall 2) H₂₁
        (wallachDiagonalKernel_hasBoundedCoordMul h2 one_pos hK₂₁)) ∧
    ¬ ContinuousLinearMap.AreSimilarTuple
      (coordMulTuple (Ω := unitBall 2) H₁₂
        (wallachDiagonalKernel_hasBoundedCoordMul one_pos h2 hK₁₂))
      (coordMulTuple (Ω := unitBall 2) H₁₃
        (wallachDiagonalKernel_hasBoundedCoordMul one_pos h3 hK₁₃)) := by
  dsimp only
  let h2 : (0 : ℝ) < 2 := by norm_num
  let h3 : (0 : ℝ) < 3 := by norm_num
  let hK₁₂ := (kernel_diagonalHolomorphicRKHS (unitBall 2) (wallachDiagWeights 2 one_pos h2)
    (isConvergentDiagonalKernel_wallachDiagWeights 2 one_pos h2)
    (isPositive_wallachDiagWeights 2 one_pos h2)).trans
    (diagonalKernel_wallachDiagWeights_eq 2 one_pos h2)
  let hK₂₁ := (kernel_diagonalHolomorphicRKHS (unitBall 2) (wallachDiagWeights 2 h2 one_pos)
    (isConvergentDiagonalKernel_wallachDiagWeights 2 h2 one_pos)
    (isPositive_wallachDiagWeights 2 h2 one_pos)).trans
    (diagonalKernel_wallachDiagWeights_eq 2 h2 one_pos)
  let hK₁₃ := (kernel_diagonalHolomorphicRKHS (unitBall 2) (wallachDiagWeights 2 one_pos h3)
    (isConvergentDiagonalKernel_wallachDiagWeights 2 one_pos h3)
    (isPositive_wallachDiagWeights 2 one_pos h3)).trans
    (diagonalKernel_wallachDiagWeights_eq 2 one_pos h3)
  constructor
  · rw [wallachDiagonalKernel_areSimilarTuple_iff one_pos h2 h2 one_pos hK₁₂ hK₂₁]
    exact Set.pair_comm 1 2
  · rw [wallachDiagonalKernel_areSimilarTuple_iff one_pos h2 one_pos h3 hK₁₂ hK₁₃]
    intro h
    have hmem : (3 : ℝ) ∈ ({1, 2} : Set ℝ) := h ▸ Set.mem_insert_of_mem 1 (Set.mem_singleton 3)
    norm_num at hmem

end WallachDiagonal

end RKHS

end Papers.arxiv_2401_12144
