module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingru Li, "Simple, unified analysis of
   Johnson-Lindenstrauss with applications", arXiv:2402.10232 (v4),
   https://arxiv.org/abs/2402.10232. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_10232.Defs
public import TauCeti.Analysis.Normed.Module.CoveringNumber

import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Unit-Sphere Covering Numbers and Spectral Norm `ε`-Net Bounds for `arXiv:2402.10232v4`

Section 5 (`\label{sec:streaming}`, `sections/cov-factor.tex`) of Yingru Li, *"Simple, unified
analysis of Johnson-Lindenstrauss with applications"* (`arXiv:2402.10232v4`): unit-sphere covering
number bound (`lem:covering-sphere-1`) and repaired spectral norm `ε`-net bound
(`lem:spectral-norm-eps-net`, `1 ≤ d`, `0 < ε < 1 / 2`).

## Formalization notes
* `lem:spectral-norm-eps-net` (`sections/cov-factor.tex`) states `ε ∈ (0, 1)`, where
  `(1 - 2 ε)⁻¹ ≤ 0` for `ε ≥ 1 / 2`. We formalize `0 < ε < 1 / 2` (with `1 ≤ d` entailed by
  a nonempty cover `C ⊆ sphere 0 1`, and directly for all `d` in the `sSup` variant).
-/

public section

namespace Papers.arxiv_2402_10232

open scoped NNReal Matrix Matrix.Norms.L2Operator
open scoped RealInnerProductSpace InnerProductSpace

/-! ### 1. Sphere Covering and Repaired Spectral Norm Net Bound -/
section CoveringAndNet

/-- **Covering number of the unit sphere (`lem:covering-sphere-1`)**: for `d : ℕ` and `0 < ε`,
there is a finite `ε`-cover `C ⊆ Metric.sphere 0 1` in `ℝ^d` with `C.card ≤ (1 + 2 / ε) ^ d`. -/
theorem exists_finset_isCover_sphere_card_le (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : Finset (EuclideanSpace ℝ (Fin d)), (C : Set (EuclideanSpace ℝ (Fin d))) ⊆
      Metric.sphere 0 1 ∧ Metric.IsCover ⟨ε, hε.le⟩
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) C ∧ (C.card : ℝ) ≤ (1 + 2 / ε) ^ d := by
  obtain ⟨C, h1, h2, h3⟩ := TauCeti.exists_finset_isCover_sphere (E := EuclideanSpace ℝ (Fin d))
    (fun h ↦ hε.ne' (congrArg NNReal.toReal h) : (⟨ε, hε.le⟩ : ℝ≥0) ≠ 0)
  exact ⟨C, h1, h2, by rwa [finrank_euclideanSpace_fin] at h3⟩

private lemma norm_toEuclideanLin_le {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d)) : ‖A.toEuclideanLin u‖ ≤ ‖A‖ * ‖u‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM, ← Matrix.toEuclideanCLM_apply]
  exact ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℝ) A) u

private lemma isHermitian_abs_inner_le_l2_opNorm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    |⟪x, A.toEuclideanLin x⟫_ℝ| ≤ ‖A‖ :=
  (abs_real_inner_le_norm _ _).trans <| (mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le A x)
    (norm_nonneg x)).trans_eq (by rw [mem_sphere_zero_iff_norm.mp hx]; ring)

/-- For `1 ≤ d` (`[NeZero d]`), a real symmetric matrix `A` attains `‖A‖` at a unit eigenvector. -/
theorem isHermitian_exists_unit_eigen_attaining_l2_opNorm {d : ℕ} [NeZero d]
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) :
    ∃ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ‖A‖ = |⟪x, A.toEuclideanLin x⟫_ℝ| := by
  classical
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := Finset.univ_nonempty
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' hne (fun i : Fin d ↦ ‖hA.eigenvalues i‖₊)
  have hnormA : ‖A‖ = |hA.eigenvalues i₀| := by
    rw [hA.l2_opNorm_eq_norm_eigenvalues, Pi.norm_def, ← Finset.sup'_eq_sup hne, hi₀,
      coe_nnNorm, Real.norm_eq_abs]
  have hx1 : (hA.eigenvectorBasis i₀ : EuclideanSpace ℝ (Fin d)) ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    mem_sphere_zero_iff_norm.mpr (hA.eigenvectorBasis.norm_eq_one i₀)
  have heig : A.toEuclideanLin (hA.eigenvectorBasis i₀) =
      hA.eigenvalues i₀ • hA.eigenvectorBasis i₀ :=
    WithLp.ofLp_injective 2 (by simpa [Matrix.toLpLin_apply] using hA.mulVec_eigenvectorBasis i₀)
  exact ⟨_, hx1, by rw [hnormA, heig, real_inner_smul_right, real_inner_self_eq_norm_sq,
    mem_sphere_zero_iff_norm.mp hx1, one_pow, mul_one]⟩

/-- **Spectral norm as sphere Rayleigh-quotient supremum (`lem:spectral-norm-eps-net`)**. -/
theorem isHermitian_l2_opNorm_eq_iSup_sphere {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) : ‖A‖ = sSup { |⟪x, A.toEuclideanLin x⟫_ℝ| |
      x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 } := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hs0 : Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1 = ∅ := by
      ext x; simp [Subsingleton.elim x (0 : EuclideanSpace ℝ (Fin 0))]
    simp [Subsingleton.elim A 0, hs0]
  · have : NeZero d := ⟨hd.ne'⟩
    obtain ⟨x₀, hx₀, hx₀_eq⟩ := isHermitian_exists_unit_eigen_attaining_l2_opNorm hA
    have hbdd : BddAbove { |⟪x, A.toEuclideanLin x⟫_ℝ| |
        x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 } :=
      ⟨‖A‖, by rintro _ ⟨x, hx, rfl⟩; exact isHermitian_abs_inner_le_l2_opNorm A hx⟩
    exact le_antisymm (hx₀_eq ▸ le_csSup hbdd ⟨x₀, hx₀, rfl⟩)
      (csSup_le ⟨_, x₀, hx₀, rfl⟩ fun _ ⟨x, hx, h⟩ ↦ h ▸ isHermitian_abs_inner_le_l2_opNorm A hx)

/-- **Repaired spectral norm bound on an `ε`-covering net (`lem:spectral-norm-eps-net`)**:
for symmetric `A`, `0 < ε < 1 / 2`, and nonempty `ε`-cover `C ⊆ sphere 0 1` (entailing `1 ≤ d`),
`‖A‖ ≤ (1 - 2 * ε)⁻¹ * max_{y ∈ C} |⟪y, A y⟫_ℝ|`. -/
theorem isHermitian_l2_opNorm_le_of_isCover {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    {C : Finset (EuclideanSpace ℝ (Fin d))}
    (hC_sub : (C : Set (EuclideanSpace ℝ (Fin d))) ⊆ Metric.sphere 0 1)
    (hC_cov : Metric.IsCover ⟨ε, hε0.le⟩ (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) C)
    (hC_ne : C.Nonempty) :
    ‖A‖ ≤ (1 - 2 * ε)⁻¹ * (C.sup' hC_ne fun y ↦ ‖⟪y, A.toEuclideanLin y⟫_ℝ‖₊ : ℝ) := by
  have : NeZero d := ⟨by
    rintro rfl
    obtain ⟨c, hc⟩ := hC_ne
    have h1 := mem_sphere_zero_iff_norm.mp (hC_sub hc)
    simp [Subsingleton.elim c 0] at h1⟩
  obtain ⟨x, hx_sph, hx_eq⟩ := isHermitian_exists_unit_eigen_attaining_l2_opNorm hA
  have hcov := hC_cov.subset_iUnion_closedBall hx_sph
  simp only [Set.mem_iUnion, Finset.mem_coe, Metric.mem_closedBall, dist_eq_norm, exists_prop]
    at hcov
  obtain ⟨y, hyC, hxy⟩ := hcov; change ‖x - y‖ ≤ ε at hxy
  have h1 : |⟪x - y, A.toEuclideanLin x⟫_ℝ| ≤ ε * ‖A‖ := (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul hxy (norm_toEuclideanLin_le A x) (norm_nonneg _) hε0.le).trans_eq
      (by rw [mem_sphere_zero_iff_norm.mp hx_sph, mul_one]))
  have h2 : |⟪y, A.toEuclideanLin (x - y)⟫_ℝ| ≤ ε * ‖A‖ := (abs_real_inner_le_norm _ _).trans <| by
    rw [mem_sphere_zero_iff_norm.mp (hC_sub hyC), one_mul]
    exact (norm_toEuclideanLin_le A _).trans
      ((mul_le_mul_of_nonneg_left hxy (norm_nonneg A)).trans_eq (mul_comm _ _))
  have hdiff : |⟪x, A.toEuclideanLin x⟫_ℝ - ⟪y, A.toEuclideanLin y⟫_ℝ| ≤ 2 * ε * ‖A‖ := by
    rw [show ⟪x, A.toEuclideanLin x⟫_ℝ - ⟪y, A.toEuclideanLin y⟫_ℝ =
      ⟪x - y, A.toEuclideanLin x⟫_ℝ + ⟪y, A.toEuclideanLin (x - y)⟫_ℝ by
        rw [map_sub, inner_sub_left, inner_sub_right]; ring]
    exact (abs_add_le _ _).trans (by linarith)
  have hsub := (abs_sub_abs_le_abs_sub ⟪x, A.toEuclideanLin x⟫_ℝ
    ⟪y, A.toEuclideanLin y⟫_ℝ).trans hdiff
  have hmul : (1 - 2 * ε) * ‖A‖ ≤ (C.sup' hC_ne fun z ↦ (‖⟪z, A.toEuclideanLin z⟫_ℝ‖₊ : ℝ)) := by
    refine (by linarith [hx_eq] : (1 - 2 * ε) * ‖A‖ ≤ |⟪y, A.toEuclideanLin y⟫_ℝ|).trans ?_
    rw [← Real.norm_eq_abs, ← coe_nnNorm]
    exact Finset.le_sup' (fun z ↦ (‖⟪z, A.toEuclideanLin z⟫_ℝ‖₊ : ℝ)) hyC
  rw [← le_div_iff₀' (by linarith : 0 < 1 - 2 * ε)] at hmul
  simpa only [div_eq_inv_mul] using hmul

/-- `sSup` variant of `isHermitian_l2_opNorm_le_of_isCover` (`lem:spectral-norm-eps-net`). -/
theorem isHermitian_l2_opNorm_le_sSup_of_isCover {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    {C : Finset (EuclideanSpace ℝ (Fin d))}
    (hC_sub : (C : Set (EuclideanSpace ℝ (Fin d))) ⊆ Metric.sphere 0 1)
    (hC_cov : Metric.IsCover ⟨ε, hε0.le⟩ (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) C) :
    ‖A‖ ≤ (1 - 2 * ε)⁻¹ *
      sSup { |⟪y, A.toEuclideanLin y⟫_ℝ| | y ∈ (C : Set (EuclideanSpace ℝ (Fin d))) } := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hC0 : C = ∅ := Finset.eq_empty_of_forall_notMem fun y hy ↦ by
      have h1 := mem_sphere_zero_iff_norm.mp (hC_sub hy)
      simp [Subsingleton.elim y 0] at h1
    simp [Subsingleton.elim A 0, hC0]
  · have : NeZero d := ⟨hd.ne'⟩
    have hC_ne : C.Nonempty := by
      let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 1
      simpa [Finset.Nonempty] using
        hC_cov.nonempty ⟨e0, mem_sphere_zero_iff_norm.mpr (by simp [e0])⟩
    refine (isHermitian_l2_opNorm_le_of_isCover hA hε0 hε1 hC_sub hC_cov hC_ne).trans
      (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (by linarith)))
    obtain ⟨y₀, hy₀, hy₀_eq⟩ := Finset.exists_mem_eq_sup' hC_ne
      (fun z ↦ (‖⟪z, A.toEuclideanLin z⟫_ℝ‖₊ : ℝ))
    rw [hy₀_eq, coe_nnNorm, Real.norm_eq_abs]
    exact le_csSup (C.finite_toSet.image _).bddAbove ⟨y₀, hy₀, rfl⟩

end CoveringAndNet

end Papers.arxiv_2402_10232
