module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rongbiao Wang, JungHo Lee, Lek-Heng Lim,
   "Summing divergent matrix series", arXiv:2405.19713v2, https://arxiv.org/abs/2405.19713v2,
   journal DOI: https://doi.org/10.1007/s00211-025-01493-4. Original preprint copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_19713.Defs
import PaperLib.Analysis.Matrix.HermitianInverse
import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.Analysis.Matrix.SchurTriangular
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Section 3.0–3.1: General Sequential, Nörlund, and Cesàro Summation

Formalization of Sections 3.0–3.1 (excluding Proposition 3.6 / Fejér's theorem) of Rongbiao Wang,
JungHo Lee, and Lek-Heng Lim, *Summing divergent matrix series* (`arXiv:2405.19713v2`,
Numerische Mathematik, 2025). Section 3.2 (Euler summation) is formalized in
`Papers.arxiv_2405_19713.Euler`.

## Main declarations

* `Papers.arxiv_2405_19713.sequential_summation_regular`: regularity characterization for
  sequential matrix summation methods (Theorem 3.1).
* `Papers.arxiv_2405_19713.norlundSummable_of_convSummable_of_bound` and
  `Papers.arxiv_2405_19713.norlundSummable_of_convSummable_of_commute`: repaired regularity
  theorems for matrix Nörlund means (Corollary 3.3).
* `Papers.arxiv_2405_19713.cesaroSummable_of_convSummable`: regularity of Cesàro summation.
* `Papers.arxiv_2405_19713.cesaroMean_scalar_geom_eq`,
  `Papers.arxiv_2405_19713.tendsto_cesaro_scalar_geom`,
  `Papers.arxiv_2405_19713.cesaroSummable_grandi`,
  `Papers.arxiv_2405_19713.tendsto_cesaro_grandi_padded`, and
  `Papers.arxiv_2405_19713.cesaroSummable_grandi_padded`: scalar geometric Cesàro identity and
  Grandi / zero-padded Grandi series examples.
* `Papers.arxiv_2405_19713.convSummable_neumann_iff`: conventional Neumann series convergence
  criterion.
* `Papers.arxiv_2405_19713.cesaroSummable_neumann_iff`: characterization of Cesàro summability
  for matrix Neumann series (Proposition 3.5).

## Source correspondence

Corresponds to Section 3.0 and Section 3.1 (excluding Proposition 3.6) of
`arXiv.tex`.

## Formalization notes

See `Papers/arxiv_2405_19713/README.md` (`## Formalization Notes`) for Corollary 3.3.
-/

public section

namespace Papers.arxiv_2405_19713

open Filter Topology Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace

/-! ### Section 3.0: General Sequential Summation (Theorem 3.1) -/

private theorem exists_pos_norm_le_of_tendsto {d : ℕ}
    {B : ℕ → Matrix (Fin d) (Fin d) ℂ} {L : Matrix (Fin d) (Fin d) ℂ}
    (hB : Tendsto B atTop (𝓝 L)) : ∃ β > 0, ∀ k, ‖B k‖ ≤ β := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hB 1 one_pos
  refine ⟨1 + ‖L‖ + ∑ k ∈ Finset.range N, ‖B k‖, by positivity, fun k ↦ ?_⟩
  by_cases hk : N ≤ k
  · have hdist : ‖B k - L‖ < 1 := by simpa [dist_eq_norm] using hN k hk
    calc ‖B k‖ = ‖(B k - L) + L‖ := by simp
      _ ≤ ‖B k - L‖ + ‖L‖ := norm_add_le _ _
      _ ≤ 1 + ‖L‖ := by linarith
      _ ≤ 1 + ‖L‖ + ∑ j ∈ Finset.range N, ‖B j‖ :=
        le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  · have hklt : k ∈ Finset.range N := Finset.mem_range.mpr (lt_of_not_ge hk)
    calc ‖B k‖ ≤ ∑ j ∈ Finset.range N, ‖B j‖ :=
        Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) hklt
      _ ≤ 1 + ‖L‖ + ∑ j ∈ Finset.range N, ‖B j‖ :=
        le_add_of_nonneg_left (by positivity)

private theorem sequential_tendsto_zero {d : ℕ}
    (C : ℕ → ℕ → Matrix (Fin d) (Fin d) ℂ) {η : ℝ} (hη_pos : 0 < η)
    (hη : ∀ n, Summable (fun k ↦ ‖C n k‖) ∧ ∑' k, ‖C n k‖ < η)
    (h2 : ∀ k, Tendsto (fun n ↦ C n k) atTop (𝓝 0))
    {B : ℕ → Matrix (Fin d) (Fin d) ℂ} (hB : Tendsto B atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑' k, C n k * B k) atTop (𝓝 0) := by
  obtain ⟨β, _, hβ⟩ := exists_pos_norm_le_of_tendsto hB
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp hB (ε / (2 * η)) (by positivity)
  have hhead : Tendsto (fun n ↦ ∑ k ∈ Finset.range m, C n k * B k) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.range m) fun k _ ↦ (h2 k).mul tendsto_const_nhds
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hhead (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hsumm_norm : Summable (fun k ↦ ‖C n k * B k‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      ((hη n).1.mul_right β)
    calc ‖C n k * B k‖ ≤ ‖C n k‖ * ‖B k‖ := norm_mul_le _ _
      _ ≤ ‖C n k‖ * β := mul_le_mul_of_nonneg_left (hβ k) (norm_nonneg _)
  have hsumm : Summable (fun k ↦ C n k * B k) := hsumm_norm.of_norm
  rw [dist_zero_right, ← hsumm.sum_add_tsum_nat_add m]
  have hhead_lt : ‖∑ k ∈ Finset.range m, C n k * B k‖ < ε / 2 := by
    simpa [dist_zero_right] using hN n hn
  have htail_summ_norm : Summable (fun k ↦ ‖C n (k + m) * B (k + m)‖) :=
    hsumm_norm.comp_injective (add_left_injective m)
  have htail_norm_C : Summable (fun k ↦ ‖C n (k + m)‖) :=
    (hη n).1.comp_injective (add_left_injective m)
  have htail_tsum_le : ∑' k, ‖C n (k + m)‖ ≤ ∑' k, ‖C n k‖ := by
    rw [← (hη n).1.sum_add_tsum_nat_add m]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have htail_le : ‖∑' k, C n (k + m) * B (k + m)‖ ≤ ε / 2 := by
    calc ‖∑' k, C n (k + m) * B (k + m)‖
        ≤ ∑' k, ‖C n (k + m) * B (k + m)‖ := norm_tsum_le_tsum_norm htail_summ_norm
      _ ≤ ∑' k, ‖C n (k + m)‖ * (ε / (2 * η)) := by
          refine htail_summ_norm.tsum_le_tsum (fun k ↦ ?_) (htail_norm_C.mul_right _)
          have hBk : ‖B (k + m)‖ ≤ ε / (2 * η) := by
            have := hm (k + m) (Nat.le_add_left m k)
            simpa [dist_zero_right] using le_of_lt this
          exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hBk (norm_nonneg _))
      _ = (∑' k, ‖C n (k + m)‖) * (ε / (2 * η)) := tsum_mul_right
      _ ≤ η * (ε / (2 * η)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact htail_tsum_le.trans (le_of_lt (hη n).2)
      _ = ε / 2 := by field_simp
  have hhalf : ε / 2 + ε / 2 = ε := add_halves ε
  rw [← hhalf]
  exact (norm_add_le _ _).trans_lt (add_lt_add_of_lt_of_le hhead_lt htail_le)

/-- **Theorem 3.1** (`thm:LinearCharacterization`): regularity of sequential matrix summation
methods. Under uniform absolute summability `(i)`, column-wise decay `(ii)`, and row-sum
convergence to `1` `(iii)`, every conventionally summable matrix series `A` with sum `S` is
transformed into a sequence of conventionally summable series whose sums converge to `S`. -/
theorem sequential_summation_regular {d : ℕ}
    (C : ℕ → ℕ → Matrix (Fin d) (Fin d) ℂ)
    (h1 : ∃ η > 0, ∀ n, Summable (fun k ↦ ‖C n k‖) ∧ ∑' k, ‖C n k‖ < η)
    (h2 : ∀ k, Tendsto (fun n ↦ C n k) atTop (𝓝 0))
    (h3 : Tendsto (fun n ↦ ∑' k, C n k) atTop (𝓝 1))
    {A : ℕ → Matrix (Fin d) (Fin d) ℂ} {S : Matrix (Fin d) (Fin d) ℂ}
    (hA : ConvSummable A S) :
    (∀ n, ∃ L, ConvSummable (fun k ↦ C n k * partialSum A k) L) ∧
      Tendsto (fun n ↦ convSum (fun k ↦ C n k * partialSum A k)) atTop (𝓝 S) := by
  obtain ⟨η, hη_pos, hη⟩ := h1
  have hA_lim : Tendsto (partialSum A) atTop (𝓝 S) := convSummable_iff.mp hA
  obtain ⟨β, _, hβ⟩ := exists_pos_norm_le_of_tendsto hA_lim
  have hsumm : ∀ n, Summable (fun k ↦ C n k * partialSum A k) := fun n ↦ by
    refine Summable.of_norm_bounded ((hη n).1.mul_right β) fun k ↦ ?_
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hβ k) (norm_nonneg _))
  refine ⟨fun n ↦ ⟨∑' k, C n k * partialSum A k, ConvSummable.of_hasSum (hsumm n).hasSum⟩, ?_⟩
  have hconv_eq : (fun n ↦ convSum (fun k ↦ C n k * partialSum A k)) =
      fun n ↦ ∑' k, C n k * partialSum A k := by
    ext n i j
    rw [ConvSummable.hasSum_eq_convSum (hsumm n).hasSum]
  rw [hconv_eq]
  let B : ℕ → Matrix (Fin d) (Fin d) ℂ := fun k ↦ partialSum A k - S
  have hB : Tendsto B atTop (𝓝 0) := by
    simpa [B, sub_self] using hA_lim.sub (tendsto_const_nhds (x := S))
  have hsplit : (fun n ↦ ∑' k, C n k * partialSum A k) =
      fun n ↦ (∑' k, C n k * B k) + (∑' k, C n k) * S := by
    ext n i j
    have hs1 : Summable (fun k ↦ C n k * B k) := by
      refine Summable.of_norm_bounded ((hη n).1.mul_right (β + ‖S‖)) fun k ↦ ?_
      refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      linarith [norm_sub_le (partialSum A k) S, hβ k]
    have hs2 : Summable (fun k ↦ C n k * S) := (hη n).1.of_norm.mul_right S
    have hfun : (fun k ↦ C n k * partialSum A k) = fun k ↦ C n k * B k + C n k * S := by
      ext k a b
      simp [B, mul_sub]
    rw [hfun, hs1.tsum_add hs2, (hη n).1.of_norm.tsum_mul_right]
  rw [hsplit]
  simpa using (sequential_tendsto_zero C hη_pos hη h2 hB).add (h3.mul tendsto_const_nhds)

/-! ### Section 3.1: Nörlund Means and Cesàro Summation (Corollary 3.3 and Proposition 3.5) -/

private theorem posDef_sum_range {d : ℕ} (P : ℕ → Matrix (Fin d) (Fin d) ℂ)
    (hP : ∀ k, (P k).PosDef) (n : ℕ) : (∑ j ∈ Finset.range (n + 1), P j).PosDef :=
  Matrix.PosDef.finset_sum ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩ fun j _ ↦ hP j

private theorem posDef_inv_norm_le_of_le {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosDef) (hab : A ≤ B) : ‖B⁻¹‖ ≤ ‖A⁻¹‖ := by
  by_cases hd : d = 0
  · subst hd
    rw [Subsingleton.elim B⁻¹ A⁻¹]
  have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
  have hB : B.PosDef := by
    simpa only [add_sub_cancel] using hA.add_posSemidef (Matrix.le_iff.mp hab)
  have hinv_le : B⁻¹ ≤ A⁻¹ := hA.inv_le_inv hab
  have hAi : A⁻¹.PosDef := hA.inv
  have hBi : B⁻¹.PosDef := hB.inv
  rw [hBi.posSemidef.l2_opNorm_eq_maxEigenvalue, hAi.posSemidef.l2_opNorm_eq_maxEigenvalue]
  obtain ⟨i, hi⟩ := hBi.isHermitian.isGreatest_range_eigenvalues_maxEigenvalue.1
  rw [← hi, hBi.isHermitian.eigenvalues_eq i]
  let v : EuclideanSpace ℂ (Fin d) := hBi.isHermitian.eigenvectorBasis i
  have hdiff : 0 ≤ RCLike.re (star v.ofLp ⬝ᵥ ((A⁻¹ - B⁻¹) *ᵥ v.ofLp)) :=
    (Matrix.le_iff.mp hinv_le).re_dotProduct_nonneg v.ofLp
  have hdot_le :
      RCLike.re (star v.ofLp ⬝ᵥ (B⁻¹ *ᵥ v.ofLp)) ≤ RCLike.re (star v.ofLp ⬝ᵥ (A⁻¹ *ᵥ v.ofLp)) := by
    have hsub : star v.ofLp ⬝ᵥ ((A⁻¹ - B⁻¹) *ᵥ v.ofLp) =
        star v.ofLp ⬝ᵥ (A⁻¹ *ᵥ v.ofLp) - star v.ofLp ⬝ᵥ (B⁻¹ *ᵥ v.ofLp) := by
      rw [Matrix.sub_mulVec, dotProduct_sub]
    rw [hsub, map_sub] at hdiff
    linarith
  have hnorm_v : ‖v‖ = 1 := hBi.isHermitian.eigenvectorBasis.orthonormal.1 i
  have hinner_A :
      RCLike.re (star v.ofLp ⬝ᵥ (A⁻¹ *ᵥ v.ofLp)) = RCLike.re ⟪v, A⁻¹.toEuclideanLin v⟫_ℂ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change RCLike.re (star v.ofLp ⬝ᵥ (A⁻¹ *ᵥ v.ofLp)) =
      RCLike.re ((A⁻¹ *ᵥ v.ofLp) ⬝ᵥ star v.ofLp)
    rw [dotProduct_comm]
  refine hdot_le.trans ?_
  rw [hinner_A]
  simpa [hnorm_v] using hAi.isHermitian.re_inner_le_maxEigenvalue_mul_norm_sq v

private theorem posDef_conj_unitary {d : ℕ} {A U : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosDef) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) : (star U * A * U).PosDef := by
  have hU_unit : IsUnit U := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hmul : (star U * U).det = 1 := by
      rw [Matrix.mem_unitaryGroup_iff'.mp hU, Matrix.det_one]
    rw [Matrix.det_mul] at hmul
    exact IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact hmul)
  rw [Matrix.star_eq_conjTranspose]
  exact hA.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hU_unit)

private theorem posDef_mul_of_commute {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosDef) (hB : B.PosDef) (hcomm : Commute A B) : (A * B).PosDef := by
  let F : Bool → Matrix (Fin d) (Fin d) ℂ := fun b ↦ if b then B else A
  have hpair : Pairwise fun b₁ b₂ : Bool ↦ Commute (F b₁) (F b₂) := by
    intro b₁ b₂ hne
    cases b₁ <;> cases b₂
    · exact absurd rfl hne
    · exact hcomm
    · exact hcomm.symm
    · exact absurd rfl hne
  obtain ⟨U, hU, htri⟩ :=
    Matrix.exists_mem_unitaryGroup_forall_isUpperTriangular_of_pairwise_commute F hpair
  have hTA_tri : (star U * A * U).IsUpperTriangular := htri false
  have hTB_tri : (star U * B * U).IsUpperTriangular := htri true
  have hTA_pd : (star U * A * U).PosDef := posDef_conj_unitary hA hU
  have hTB_pd : (star U * B * U).PosDef := posDef_conj_unitary hB hU
  have : IsStarNormal (star U * A * U) :=
    ⟨by rw [Matrix.star_eq_conjTranspose, hTA_pd.isHermitian.eq]⟩
  have : IsStarNormal (star U * B * U) :=
    ⟨by rw [Matrix.star_eq_conjTranspose, hTB_pd.isHermitian.eq]⟩
  have hTA_diag : (star U * A * U).IsDiag := hTA_tri.isDiag_of_isStarNormal
  have hTB_diag : (star U * B * U).IsDiag := hTB_tri.isDiag_of_isStarNormal
  have hconj_mul : star U * (A * B) * U =
      Matrix.diagonal (fun i ↦ (star U * A * U) i i * (star U * B * U) i i) := by
    have hU_mul : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU
    calc star U * (A * B) * U
        = (star U * A * U) * (star U * B * U) := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc U (star U), hU_mul, Matrix.one_mul]
      _ = Matrix.diagonal (star U * A * U).diag * Matrix.diagonal (star U * B * U).diag := by
            rw [hTA_diag.diagonal_diag, hTB_diag.diagonal_diag]
      _ = Matrix.diagonal (fun i ↦ (star U * A * U) i i * (star U * B * U) i i) := by
            rw [Matrix.diagonal_mul_diagonal]; rfl
  have hdiag_pd :
      (Matrix.diagonal (fun i ↦ (star U * A * U) i i * (star U * B * U) i i)).PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro i
    have ha := (Matrix.posDef_diagonal_iff.mp (hTA_diag.diagonal_diag ▸ hTA_pd)) i
    have hb := (Matrix.posDef_diagonal_iff.mp (hTB_diag.diagonal_diag ▸ hTB_pd)) i
    have ha_im : ((star U * A * U) i i).im = 0 := by
      have hconj : star ((star U * A * U) i i) = (star U * A * U) i i :=
        hTA_pd.isHermitian.apply i i
      have := congrArg Complex.im hconj
      simp only [Complex.star_def, Complex.conj_im] at this
      linarith
    have hb_im : ((star U * B * U) i i).im = 0 := by
      have hconj : star ((star U * B * U) i i) = (star U * B * U) i i :=
        hTB_pd.isHermitian.apply i i
      have := congrArg Complex.im hconj
      simp only [Complex.star_def, Complex.conj_im] at this
      linarith
    have ha_pos : 0 < ((star U * A * U) i i).re := (Complex.lt_def.mp ha).1
    have hb_pos : 0 < ((star U * B * U) i i).re := (Complex.lt_def.mp hb).1
    rw [Complex.lt_def]
    refine ⟨?_, by simp [ha_im, hb_im]⟩
    simpa [ha_im, hb_im] using mul_pos ha_pos hb_pos
  have hstar_U : star U ∈ Matrix.unitaryGroup (Fin d) ℂ := Unitary.star_mem hU
  have hAB_eq : A * B = star (star U) * (star U * (A * B) * U) * star U := by
    have hU_mul : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU
    simp only [star_star, Matrix.mul_assoc, hU_mul, Matrix.mul_one]
    rw [← Matrix.mul_assoc U (star U), hU_mul, Matrix.one_mul]
  rw [hAB_eq]
  exact posDef_conj_unitary (hconj_mul ▸ hdiag_pd) hstar_U

private theorem l2_opNorm_le_trace_re_of_posSemidef {d : ℕ}
    {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.PosSemidef) : ‖M‖ ≤ M.trace.re := by
  by_cases hd : d = 0
  · subst hd
    rw [Subsingleton.elim M 0, norm_zero, Matrix.trace_zero, Complex.zero_re]
  have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
  rw [hM.l2_opNorm_eq_maxEigenvalue]
  obtain ⟨i, hi⟩ := hM.isHermitian.isGreatest_range_eigenvalues_maxEigenvalue.1
  rw [← hi, hM.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
  exact Finset.single_le_sum (fun j _ ↦ hM.eigenvalues_nonneg j) (Finset.mem_univ i)

/-- **Corollary 3.3 (repaired, norm-bounded case)** (`cor:norlund`): if `P` is a Nörlund weight
sequence satisfying the uniform `ℓ¹` matrix-weight bound `∑_{k=0}^n ‖Q_n⁻¹ P_{n-k}‖ < η`, then
Nörlund summation is regular. -/
theorem norlundSummable_of_convSummable_of_bound {d : ℕ}
    (P : ℕ → Matrix (Fin d) (Fin d) ℂ) (hP : NorlundWeight P)
    (hbdd : ∃ η > 0,
      ∀ n, ∑ k ∈ Finset.range (n + 1), ‖(∑ j ∈ Finset.range (n + 1), P j)⁻¹ * P (n - k)‖ < η)
    {A : ℕ → Matrix (Fin d) (Fin d) ℂ} {S : Matrix (Fin d) (Fin d) ℂ}
    (hA : ConvSummable A S) : NorlundSummable P A S := by
  obtain ⟨hP_pd, hP_lim⟩ := (norlundWeight_iff).mp hP
  let Q : ℕ → Matrix (Fin d) (Fin d) ℂ := fun n ↦ ∑ j ∈ Finset.range (n + 1), P j
  let C : ℕ → ℕ → Matrix (Fin d) (Fin d) ℂ :=
    fun n k ↦ if k ≤ n then (Q n)⁻¹ * P (n - k) else 0
  have h1 : ∃ η > 0, ∀ n, Summable (fun k ↦ ‖C n k‖) ∧ ∑' k, ‖C n k‖ < η := by
    obtain ⟨η, hη_pos, hη⟩ := hbdd
    refine ⟨η, hη_pos, fun n ↦ ?_⟩
    have hfin : ∀ k ∉ Finset.range (n + 1), ‖C n k‖ = 0 := fun k hk ↦ by
      have hgt : ¬ k ≤ n := by simpa [Finset.mem_range, Nat.lt_succ_iff] using hk
      simp [C, hgt]
    refine ⟨summable_of_ne_finset_zero hfin, ?_⟩
    rw [tsum_eq_sum hfin]
    have hsum_eq : ∑ k ∈ Finset.range (n + 1), ‖C n k‖ =
        ∑ k ∈ Finset.range (n + 1), ‖(Q n)⁻¹ * P (n - k)‖ := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simp [C, hle]
    rw [hsum_eq]
    exact hη n
  have h2 : ∀ k, Tendsto (fun n ↦ C n k) atTop (𝓝 0) := fun k ↦ by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim_shift : Tendsto (fun n ↦ ‖(Q (n - k))⁻¹‖ * ‖P (n - k)‖) atTop (𝓝 0) :=
      hP_lim.comp (tendsto_sub_atTop_nat k)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_shift
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    rw [eventually_atTop]
    refine ⟨k, fun n hn ↦ ?_⟩
    simp only [C, ite_eq_left_iff.mpr fun h ↦ absurd hn h]
    have hQ_le : Q (n - k) ≤ Q n := by
      rw [Matrix.le_iff]
      have hsub_eq : Q n - Q (n - k) = ∑ j ∈ Finset.Ico (n - k + 1) (n + 1), P j := by
        dsimp [Q]
        have hIco : Finset.range (n - k + 1) ∪ Finset.Ico (n - k + 1) (n + 1) =
            Finset.range (n + 1) := by
          rw [Finset.range_eq_Ico, Finset.range_eq_Ico]
          exact Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _) (by omega)
        have hdisj : Disjoint (Finset.range (n - k + 1)) (Finset.Ico (n - k + 1) (n + 1)) := by
          rw [Finset.range_eq_Ico]
          exact Finset.Ico_disjoint_Ico_consecutive 0 (n - k + 1) (n + 1)
        rw [← hIco, Finset.sum_union hdisj, add_sub_cancel_left]
      rw [hsub_eq]
      exact Finset.sum_induction _ (fun X : Matrix (Fin d) (Fin d) ℂ ↦ X.PosSemidef)
        (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero fun j _ ↦ (hP_pd j).posSemidef
    have hinv_norm : ‖(Q n)⁻¹‖ ≤ ‖(Q (n - k))⁻¹‖ :=
      posDef_inv_norm_le_of_le (posDef_sum_range P hP_pd (n - k)) hQ_le
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hinv_norm (norm_nonneg _))
  have h3 : Tendsto (fun n ↦ ∑' k, C n k) atTop (𝓝 1) := by
    have hrow : ∀ n, ∑' k, C n k = 1 := fun n ↦ by
      have hfin : ∀ k ∉ Finset.range (n + 1), C n k = 0 := fun k hk ↦ by
        have hgt : ¬ k ≤ n := by simpa [Finset.mem_range, Nat.lt_succ_iff] using hk
        simp [C, hgt]
      rw [tsum_eq_sum hfin]
      have hsum_eq : ∑ k ∈ Finset.range (n + 1), C n k =
          (Q n)⁻¹ * ∑ k ∈ Finset.range (n + 1), P (n - k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        simp [C, hle]
      have hrefl : ∑ k ∈ Finset.range (n + 1), P (n - k) = Q n := by
        simpa [Q] using Finset.sum_range_reflect P (n + 1)
      rw [hsum_eq, hrefl]
      exact Matrix.nonsing_inv_mul _
        ((Matrix.isUnit_iff_isUnit_det _).mp (posDef_sum_range P hP_pd n).isUnit)
    simp [hrow]
  have hreg := (sequential_summation_regular C h1 h2 h3 hA).2
  rw [norlundSummable_iff]
  refine hreg.congr fun n ↦ ?_
  have hfin : ∀ k ∉ Finset.range (n + 1), C n k * partialSum A k = 0 := fun k hk ↦ by
    have hgt : ¬ k ≤ n := by simpa [Finset.mem_range, Nat.lt_succ_iff] using hk
    simp [C, hgt]
  have hsumm : Summable (fun k ↦ C n k * partialSum A k) := summable_of_ne_finset_zero hfin
  rw [ConvSummable.hasSum_eq_convSum hsumm.hasSum, tsum_eq_sum hfin, norlundMean_def,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp [C, Q, hle, Matrix.mul_assoc]

/-- **Corollary 3.3 (repaired, commuting case)** (`cor:norlund`): if `P` is a Nörlund weight
sequence whose matrices pairwise commute, then the uniform `ℓ¹` norm bound holds with bound `d`
and Nörlund summation is regular. -/
theorem norlundSummable_of_convSummable_of_commute {d : ℕ}
    (P : ℕ → Matrix (Fin d) (Fin d) ℂ) (hP : NorlundWeight P)
    (hcomm : ∀ j k, Commute (P j) (P k))
    {A : ℕ → Matrix (Fin d) (Fin d) ℂ} {S : Matrix (Fin d) (Fin d) ℂ}
    (hA : ConvSummable A S) : NorlundSummable P A S := by
  obtain ⟨hP_pd, _⟩ := (norlundWeight_iff).mp hP
  refine norlundSummable_of_convSummable_of_bound P hP ⟨(d : ℝ) + 1, by positivity, fun n ↦ ?_⟩ hA
  let Q : Matrix (Fin d) (Fin d) ℂ := ∑ j ∈ Finset.range (n + 1), P j
  have hQ_pd : Q.PosDef := posDef_sum_range P hP_pd n
  have hQ_det : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det _).mp hQ_pd.isUnit
  have hsum_le : ∑ k ∈ Finset.range (n + 1), ‖Q⁻¹ * P (n - k)‖ ≤ (d : ℝ) := by
    have hterm_le : ∀ k ∈ Finset.range (n + 1),
        ‖Q⁻¹ * P (n - k)‖ ≤ (Q⁻¹ * P (n - k)).trace.re := fun k _ ↦ by
      have hcomm_QP : Commute Q (P (n - k)) :=
        Commute.sum_left (Finset.range (n + 1)) P (P (n - k)) fun j _ ↦ hcomm j (n - k)
      have hcomm_inv : Commute Q⁻¹ (P (n - k)) := by
        rw [Commute, SemiconjBy]
        calc Q⁻¹ * P (n - k)
            = Q⁻¹ * (P (n - k) * Q) * Q⁻¹ := by
                rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hQ_det,
                  Matrix.mul_one]
          _ = Q⁻¹ * (Q * P (n - k)) * Q⁻¹ := by rw [hcomm_QP.symm.eq]
          _ = P (n - k) * Q⁻¹ := by
                rw [← Matrix.mul_assoc Q⁻¹ Q, Matrix.nonsing_inv_mul _ hQ_det, Matrix.one_mul]
      exact l2_opNorm_le_trace_re_of_posSemidef
        (posDef_mul_of_commute hQ_pd.inv (hP_pd (n - k)) hcomm_inv).posSemidef
    have hrefl : ∑ k ∈ Finset.range (n + 1), P (n - k) = Q := by
      simpa [Q] using Finset.sum_range_reflect P (n + 1)
    calc ∑ k ∈ Finset.range (n + 1), ‖Q⁻¹ * P (n - k)‖
        ≤ ∑ k ∈ Finset.range (n + 1), (Q⁻¹ * P (n - k)).trace.re :=
          Finset.sum_le_sum hterm_le
      _ = (∑ k ∈ Finset.range (n + 1), (Q⁻¹ * P (n - k)).trace).re := by
          rw [Complex.re_sum]
      _ = (Q⁻¹ * ∑ k ∈ Finset.range (n + 1), P (n - k)).trace.re := by
          rw [← Matrix.trace_sum, ← Finset.mul_sum]
      _ = (Q⁻¹ * Q).trace.re := by rw [hrefl]
      _ = (1 : Matrix (Fin d) (Fin d) ℂ).trace.re := by
          rw [Matrix.nonsing_inv_mul _ hQ_det]
      _ = (d : ℝ) := by simp
  linarith

/-- Regularity of matrix Cesàro summation, derived as the constant-weight `P_k = I` case of
Nörlund summation. -/
theorem cesaroSummable_of_convSummable {d : ℕ}
    {A : ℕ → Matrix (Fin d) (Fin d) ℂ} {S : Matrix (Fin d) (Fin d) ℂ}
    (hA : ConvSummable A S) : CesaroSummable A S := by
  let P : ℕ → Matrix (Fin d) (Fin d) ℂ := fun _ ↦ 1
  have hsum_P : ∀ k : ℕ, ∑ j ∈ Finset.range (k + 1), P j =
      ((k + 1 : ℕ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := fun k ↦ by
    simp only [P, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℂ]
  have hinv_P : ∀ k : ℕ, (∑ j ∈ Finset.range (k + 1), P j)⁻¹ =
      ((k + 1 : ℂ)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℂ) := fun k ↦ by
    have hne : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    rw [hsum_P k]
    refine Matrix.inv_eq_right_inv ?_
    rw [smul_mul_smul_comm, mul_one, ← Nat.cast_add_one, mul_inv_cancel₀ hne, one_smul]
  have h1_le : ‖(1 : Matrix (Fin d) (Fin d) ℂ)‖ ≤ 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by norm_num
  have hP : NorlundWeight P := by
    rw [norlundWeight_iff]
    refine ⟨fun _ ↦ Matrix.PosDef.one, ?_⟩
    have hbound : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
      (Eventually.of_forall fun _ ↦ by positivity) (Eventually.of_forall fun k ↦ ?_)
    rw [hinv_P k, norm_smul, norm_inv]
    have hnorm_cast : ‖(k : ℂ) + 1‖ = ((k + 1 : ℕ) : ℝ) := by
      rw [← Nat.cast_add_one, Complex.norm_natCast]
    rw [hnorm_cast]
    calc (((k + 1 : ℕ) : ℝ)⁻¹ * ‖(1 : Matrix (Fin d) (Fin d) ℂ)‖) * ‖P k‖
        ≤ (((k + 1 : ℕ) : ℝ)⁻¹ * 1) * 1 := by
          gcongr
      _ = ((k + 1 : ℕ) : ℝ)⁻¹ := by ring
  have hnor := norlundSummable_of_convSummable_of_commute P hP (fun _ _ ↦ Commute.one_left 1) hA
  rw [norlundSummable_iff] at hnor
  rw [cesaroSummable_iff, ← tendsto_add_atTop_iff_nat 1]
  refine hnor.congr fun n ↦ ?_
  rw [norlundMean_def, cesaroMean_def, hinv_P n, smul_mul_assoc, Matrix.one_mul]
  congr 1
  · push_cast; rfl
  · simp [P]

/-- Finite-sum identity (`eq:scalar-cesaro`) for the Cesàro mean of a scalar geometric series
`∑ x^k` with `x ≠ 1`. -/
theorem cesaroMean_scalar_geom_eq {x : ℂ} (hx : x ≠ 1) (n : ℕ) :
    ((n : ℂ)⁻¹) * ∑ m ∈ Finset.range n, ∑ k ∈ Finset.range (m + 1), x ^ k =
      ∑ m ∈ Finset.range n, (1 - x ^ (m + 1)) / ((n : ℂ) * (1 - x)) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [geom_sum_eq hx (m + 1)]
  have hne : 1 - x ≠ 0 := sub_ne_zero.mpr hx.symm
  have hne' : x - 1 ≠ 0 := sub_ne_zero.mpr hx
  field_simp [hne, hne']
  ring

/-- Scalar Cesàro geometric series identity: for `‖x‖ ≤ 1` with `x ≠ 1`, `∑_{k=0}^∞ x^k` is
Cesàro summable to `(1 - x)⁻¹`. -/
theorem tendsto_cesaro_scalar_geom {x : ℂ} (hx_norm : ‖x‖ ≤ 1) (hx_ne : x ≠ 1) :
    Tendsto (fun n : ℕ ↦
        ((n : ℂ)⁻¹) * ∑ m ∈ Finset.range n, ∑ k ∈ Finset.range (m + 1), x ^ k)
      atTop (𝓝 ((1 - x)⁻¹)) := by
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx_ne.symm
  have hform : ∀ᶠ n : ℕ in atTop,
      ((n : ℂ)⁻¹) * ∑ m ∈ Finset.range n, ∑ k ∈ Finset.range (m + 1), x ^ k =
        (1 - x)⁻¹ - ((n : ℂ)⁻¹) * (x * (1 - x ^ n) / (1 - x) ^ 2) := by
    rw [eventually_atTop]
    refine ⟨1, fun n hn ↦ ?_⟩
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [cesaroMean_scalar_geom_eq hx_ne n]
    have hsplit : ∑ m ∈ Finset.range n, (1 - x ^ (m + 1)) / ((n : ℂ) * (1 - x)) =
        (1 - x)⁻¹ - (∑ m ∈ Finset.range n, x ^ (m + 1)) / ((n : ℂ) * (1 - x)) := by
      rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_one, sub_div]
      congr 1
      field_simp [hn_ne, h1x]
    have hgeom : ∑ m ∈ Finset.range n, x ^ (m + 1) = x * (1 - x ^ n) / (1 - x) := by
      have hpow : ∑ m ∈ Finset.range n, x ^ (m + 1) = x * ∑ m ∈ Finset.range n, x ^ m := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        ring
      rw [hpow, geom_sum_eq hx_ne n]
      field_simp [h1x, sub_ne_zero.mpr hx_ne]
      ring
    rw [hsplit, hgeom]
    field_simp [hn_ne, h1x]
  have htail : Tendsto (fun n : ℕ ↦ ((n : ℂ)⁻¹) * (x * (1 - x ^ n) / (1 - x) ^ 2)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    let B : ℝ := 2 / ‖1 - x‖ ^ 2
    have hbound : Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹) * B) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const B
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun n ↦ ?_)
    rw [norm_mul, norm_inv, Complex.norm_natCast, norm_div, norm_mul, norm_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hnum : ‖x‖ * ‖1 - x ^ n‖ ≤ 1 * 2 := by
      refine mul_le_mul hx_norm ?_ (norm_nonneg _) zero_le_one
      calc ‖1 - x ^ n‖ ≤ ‖(1 : ℂ)‖ + ‖x ^ n‖ := norm_sub_le _ _
        _ = 1 + ‖x‖ ^ n := by rw [norm_one, norm_pow]
        _ ≤ 1 + 1 ^ n := by gcongr
        _ = 2 := by norm_num
    simpa [B] using div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hlim : Tendsto (fun n : ℕ ↦ (1 - x)⁻¹ - ((n : ℂ)⁻¹) * (x * (1 - x ^ n) / (1 - x) ^ 2))
      atTop (𝓝 ((1 - x)⁻¹)) := by
    simpa using tendsto_const_nhds.sub htail
  exact hlim.congr' (hform.mono fun n hn ↦ hn.symm)

/-- The Grandi series `∑_{k=0}^∞ (-1)^k I` is Cesàro summable to `(1 / 2) I`. -/
theorem cesaroSummable_grandi {d : ℕ} :
    CesaroSummable (fun k ↦ ((-1 : ℂ) ^ k) • (1 : Matrix (Fin d) (Fin d) ℂ)) ((1 / 2 : ℂ) • 1) := by
  rw [cesaroSummable_iff]
  have hscal : Tendsto (fun n : ℕ ↦
      ((n : ℂ)⁻¹) * ∑ m ∈ Finset.range n, ∑ k ∈ Finset.range (m + 1), (-1 : ℂ) ^ k)
      atTop (𝓝 (1 / 2 : ℂ)) := by
    have h := tendsto_cesaro_scalar_geom (x := (-1 : ℂ)) (by norm_num) (by norm_num)
    rwa [show (1 - (-1 : ℂ))⁻¹ = (1 / 2 : ℂ) by norm_num] at h
  have heq : cesaroMean (fun k ↦ ((-1 : ℂ) ^ k) • (1 : Matrix (Fin d) (Fin d) ℂ)) =
      fun n : ℕ ↦ (((n : ℂ)⁻¹) * ∑ m ∈ Finset.range n, ∑ k ∈ Finset.range (m + 1), (-1 : ℂ) ^ k) •
        (1 : Matrix (Fin d) (Fin d) ℂ) := by
    ext n i j
    rw [cesaroMean_def]
    simp only [partialSum_def, ← Finset.sum_smul, smul_smul]
  rw [heq]
  exact hscal.smul tendsto_const_nhds

/-- Inserting a `0` at every third term of the Grandi series (`1 - 1 + 0 + 1 - 1 + 0 + ⋯`)
lowers its Cesàro sum from `1 / 2` to `1 / 3`. -/
theorem tendsto_cesaro_grandi_padded :
    Tendsto (fun n : ℕ ↦ ((n : ℂ)⁻¹) * ∑ m ∈ Finset.range n, ∑ k ∈ Finset.range (m + 1),
        (if k % 3 = 0 then (1 : ℂ) else if k % 3 = 1 then -1 else 0))
      atTop (𝓝 (1 / 3 : ℂ)) := by
  let g : ℕ → ℂ := fun k ↦ if k % 3 = 0 then 1 else if k % 3 = 1 then -1 else 0
  have hpart : ∀ m : ℕ, ∑ k ∈ Finset.range (m + 1), g k =
      if m % 3 = 0 then 1 else 0 := by
    intro m
    induction m with
    | zero => simp [g]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      have hm_eq : (m + 1) % 3 = (m % 3 + 1) % 3 := Nat.add_mod m 1 3
      rcases (by omega : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2) with h | h | h <;>
        simp [g, hm_eq, h]
  have hces_sum : ∀ n : ℕ,
      ‖∑ m ∈ Finset.range n, (if m % 3 = 0 then (1 : ℂ) else 0) - (n : ℂ) / 3‖ ≤ 1 := by
    intro n
    have hnat : ∀ q r : ℕ, r < 3 →
        (∑ m ∈ Finset.range (3 * q + r), if m % 3 = 0 then (1 : ℂ) else 0) =
          (q : ℂ) + if r = 0 then 0 else 1 := by
      intro q r hr
      induction q with
      | zero =>
        rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl
        · simp
        · rw [Finset.sum_range_one]; norm_num
        · rw [Finset.sum_range_succ, Finset.sum_range_one]; norm_num
      | succ q ih =>
        rw [show 3 * (q + 1) + r = (3 * q + r) + 3 by omega, Finset.sum_range_add, ih]
        have h3 : ∑ x ∈ Finset.range 3, (if (3 * q + r + x) % 3 = 0 then (1 : ℂ) else 0) = 1 := by
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
          have hmod0 : (3 * q + r + 0) % 3 = r := by omega
          have hmod1 : (3 * q + r + 1) % 3 = (r + 1) % 3 := by omega
          have hmod2 : (3 * q + r + 2) % 3 = (r + 2) % 3 := by omega
          rw [hmod0, hmod1, hmod2]
          rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;> norm_num
        rw [h3]
        push_cast
        split_ifs <;> ring
    have hmod := Nat.mod_lt n (by norm_num : 0 < 3)
    have hdiv : 3 * (n / 3) + n % 3 = n := Nat.div_add_mod n 3
    have hval := hnat (n / 3) (n % 3) hmod
    rw [hdiv] at hval
    rw [hval]
    have hncast : (n : ℂ) = 3 * ((n / 3 : ℕ) : ℂ) + ((n % 3 : ℕ) : ℂ) := by
      exact_mod_cast hdiv.symm
    rw [hncast]
    rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h | h | h <;>
      simp [h] <;> ring_nf <;> norm_num
  have hlim : Tendsto (fun n : ℕ ↦ ((n : ℂ)⁻¹) * ∑ m ∈ Finset.range n,
      (if m % 3 = 0 then (1 : ℂ) else 0)) atTop (𝓝 (1 / 3 : ℂ)) := by
    have hdiff : Tendsto (fun n : ℕ ↦ ((n : ℂ)⁻¹) *
        (∑ m ∈ Finset.range n, (if m % 3 = 0 then (1 : ℂ) else 0) - (n : ℂ) / 3))
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
        (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun n ↦ ?_)
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      calc (n : ℝ)⁻¹ * ‖∑ m ∈ Finset.range n, (if m % 3 = 0 then (1 : ℂ) else 0) - (n : ℂ) / 3‖
          ≤ (n : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left (hces_sum n) (by positivity)
        _ = (n : ℝ)⁻¹ := mul_one _
    have hconst : ∀ᶠ n : ℕ in atTop,
        ((n : ℂ)⁻¹) * ∑ m ∈ Finset.range n, (if m % 3 = 0 then (1 : ℂ) else 0) =
          (1 / 3 : ℂ) + ((n : ℂ)⁻¹) *
            (∑ m ∈ Finset.range n, (if m % 3 = 0 then (1 : ℂ) else 0) - (n : ℂ) / 3) := by
      rw [eventually_atTop]
      refine ⟨1, fun n hn ↦ ?_⟩
      have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hne]
      ring
    have hlim' : Tendsto (fun n : ℕ ↦ (1 / 3 : ℂ) + ((n : ℂ)⁻¹) *
        (∑ m ∈ Finset.range n, (if m % 3 = 0 then (1 : ℂ) else 0) - (n : ℂ) / 3))
        atTop (𝓝 (1 / 3 : ℂ)) := by
      simpa using tendsto_const_nhds.add hdiff
    exact hlim'.congr' (hconst.mono fun n hn ↦ hn.symm)
  exact hlim.congr fun n ↦ by simp_rw [← hpart, g]

/-- The matrix padded Grandi series `(1 - 1 + 0 + 1 - 1 + 0 + ⋯) I` is Cesàro summable to
`(1 / 3) I`. -/
theorem cesaroSummable_grandi_padded {d : ℕ} :
    CesaroSummable
      (fun k ↦ (if k % 3 = 0 then (1 : ℂ) else if k % 3 = 1 then -1 else 0) •
        (1 : Matrix (Fin d) (Fin d) ℂ))
      ((1 / 3 : ℂ) • 1) := by
  rw [cesaroSummable_iff]
  have heq : cesaroMean (fun k ↦
        (if k % 3 = 0 then (1 : ℂ) else if k % 3 = 1 then -1 else 0) •
          (1 : Matrix (Fin d) (Fin d) ℂ)) =
      fun n : ℕ ↦ (((n : ℂ)⁻¹) * ∑ m ∈ Finset.range n, ∑ k ∈ Finset.range (m + 1),
        (if k % 3 = 0 then (1 : ℂ) else if k % 3 = 1 then -1 else 0)) •
          (1 : Matrix (Fin d) (Fin d) ℂ) := by
    ext n i j
    rw [cesaroMean_def]
    simp only [partialSum_def, ← Finset.sum_smul, smul_smul]
  rw [heq]
  exact tendsto_cesaro_grandi_padded.smul tendsto_const_nhds

private theorem mem_spectrum_iff_hasEigenvalue {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) (lam : ℂ) :
    lam ∈ spectrum ℂ X ↔ Module.End.HasEigenvalue X.mulVecLin lam := by
  rw [spectrum.mem_iff, Module.End.hasEigenvalue_iff, Module.End.eigenspace_def]
  have hsub : X.mulVecLin - lam • 1 =
      (X - algebraMap ℂ (Matrix (Fin d) (Fin d) ℂ) lam).mulVecLin := by
    ext v i
    simp [Algebra.algebraMap_eq_smul_one]
  rw [hsub]
  have hker : LinearMap.ker (X - algebraMap ℂ (Matrix (Fin d) (Fin d) ℂ) lam).mulVecLin ≠ ⊥ ↔
      ∃ v : Fin d → ℂ, v ≠ 0 ∧ (X - algebraMap ℂ (Matrix (Fin d) (Fin d) ℂ) lam) *ᵥ v = 0 := by
    constructor
    · intro hne
      obtain ⟨v, hv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      exact ⟨v, hv.2, LinearMap.mem_ker.mp hv.1⟩
    · rintro ⟨v, hv, hmul⟩ hbot
      have hmem : v ∈ LinearMap.ker (X - algebraMap ℂ (Matrix (Fin d) (Fin d) ℂ) lam).mulVecLin :=
        LinearMap.mem_ker.mpr hmul
      rw [hbot] at hmem
      exact hv hmem
  rw [hker, Matrix.exists_mulVec_eq_zero_iff, Matrix.isUnit_iff_isUnit_det]
  have hneg : algebraMap ℂ (Matrix (Fin d) (Fin d) ℂ) lam - X =
      -(X - algebraMap ℂ (Matrix (Fin d) (Fin d) ℂ) lam) := by abel
  rw [hneg, Matrix.det_neg, isUnit_iff_ne_zero, ne_eq, mul_eq_zero]
  simp

private theorem summable_choose_mul_pow {x : ℂ} (hx : ‖x‖ < 1) (s : ℕ) :
    Summable (fun k : ℕ ↦ (k.choose s : ℂ) * x ^ (k - s)) := by
  have hnorm_summ : Summable (fun k : ℕ ↦ (k : ℝ) ^ s * ‖x‖ ^ (k - s)) := by
    let r : ℝ := (‖x‖ + 1) / 2
    have hr_lt : r < 1 := by dsimp [r]; linarith
    refine summable_of_ratio_norm_eventually_le hr_lt ?_
    have hlim : Tendsto (fun k : ℕ ↦ (1 + (k : ℝ)⁻¹) ^ s * ‖x‖) atTop (𝓝 ‖x‖) := by
      have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) + (k : ℝ)⁻¹) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      simpa using (h1.pow s).mul_const ‖x‖
    have hev : ∀ᶠ k : ℕ in atTop, (1 + (k : ℝ)⁻¹) ^ s * ‖x‖ < r :=
      hlim.eventually_lt_const (by dsimp [r]; linarith)
    filter_upwards [hev, eventually_ge_atTop (max s 1)] with k hk hkge
    have hks : s ≤ k := le_trans (le_max_left _ _) hkge
    have hk1 : 1 ≤ k := le_trans (le_max_right _ _) hkge
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    have hnonneg : 0 ≤ (k : ℝ) ^ s * ‖x‖ ^ (k - s) := by positivity
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hnonneg,
      show k + 1 - s = (k - s) + 1 by omega, pow_succ, Nat.cast_add_one,
      show (k : ℝ) + 1 = (k : ℝ) * (1 + (k : ℝ)⁻¹) by field_simp [hk_pos.ne'],
      mul_pow]
    calc ((k : ℝ) ^ s * (1 + (k : ℝ)⁻¹) ^ s) * (‖x‖ ^ (k - s) * ‖x‖)
        = ((1 + (k : ℝ)⁻¹) ^ s * ‖x‖) * ((k : ℝ) ^ s * ‖x‖ ^ (k - s)) := by ring
      _ ≤ r * ((k : ℝ) ^ s * ‖x‖ ^ (k - s)) :=
          mul_le_mul_of_nonneg_right (le_of_lt hk) hnonneg
  refine Summable.of_norm_bounded hnorm_summ fun k ↦ ?_
  rw [norm_mul, Complex.norm_natCast, norm_pow]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact_mod_cast Nat.choose_le_pow k s

private theorem summable_matrix_of_entrywise {d : ℕ}
    (F : ℕ → Matrix (Fin d) (Fin d) ℂ) (hF : ∀ i j, Summable (fun k ↦ F k i j)) :
    Summable F := by
  have hsum : F = fun k ↦ ∑ i : Fin d, ∑ j : Fin d, F k i j • Matrix.single i j (1 : ℂ) := by
    ext k a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
    rw [Finset.sum_eq_single a, Finset.sum_eq_single b] <;> simp_all
  rw [hsum]
  exact summable_sum fun i _ ↦ summable_sum fun j _ ↦ (hF i j).smul_const _

private theorem continuous_mulVec_left {d : ℕ} (v : Fin d → ℂ) :
    Continuous (fun M : Matrix (Fin d) (Fin d) ℂ ↦ M *ᵥ v) :=
  let L : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] (Fin d → ℂ) :=
    { toFun := fun M ↦ M *ᵥ v
      map_add' := fun A B ↦ Matrix.add_mulVec A B v
      map_smul' := fun c A ↦ Matrix.smul_mulVec c A v }
  L.continuous_of_finiteDimensional

private theorem mulVec_pow_of_hasEigenvector {d : ℕ} {X : Matrix (Fin d) (Fin d) ℂ}
    {lam : ℂ} {v : Fin d → ℂ} (hv : Module.End.HasEigenvector X.mulVecLin lam v) :
    ∀ k : ℕ, (X ^ k) *ᵥ v = (lam ^ k) • v := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul]
    have hx : X *ᵥ v = lam • v := hv.apply_eq_smul
    rw [hx, smul_smul, pow_succ', mul_comm]

private theorem mulVecLin_pow {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (k : ℕ) :
    M.mulVecLin ^ k = (M ^ k).mulVecLin := by
  induction k with
  | zero => ext v i; simp
  | succ k ih => rw [pow_succ, pow_succ, Matrix.mulVecLin_mul, ih]; rfl

private theorem conj_units_pow {d : ℕ} (P : (Matrix (Fin d) (Fin d) ℂ)ˣ)
    (A B : Matrix (Fin d) (Fin d) ℂ) (hsim : P.val * A * P.inv = B) (k : ℕ) :
    P.val * A ^ k * P.inv = B ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc P.val * A ^ (k + 1) * P.inv
        = (P.val * A ^ k * P.inv) * (P.val * A * P.inv) := by
            simp only [pow_succ, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc P.inv, P.inv_val, Matrix.one_mul]
      _ = B ^ (k + 1) := by rw [ih, hsim, pow_succ]

private theorem inv_conj_units {d : ℕ} (P : (Matrix (Fin d) (Fin d) ℂ)ˣ)
    (A B : Matrix (Fin d) (Fin d) ℂ) (hsim : P.val * A * P.inv = B) :
    P.inv * B * P.val = A := by
  calc P.inv * B * P.val = P.inv * (P.val * A * P.inv) * P.val := by rw [← hsim]
    _ = (P.inv * P.val) * A * (P.inv * P.val) := by simp only [Matrix.mul_assoc]
    _ = A := by rw [P.inv_val, Matrix.one_mul, Matrix.mul_one]

/-- Conventional Neumann series convergence criterion: `∑_{k=0}^∞ X^k = (I - X)⁻¹` conventionally
if and only if `spectrum ℂ X ⊆ openUnitDisc`. -/
theorem convSummable_neumann_iff {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) :
    ConvSummable (fun k ↦ X ^ k) (1 - X)⁻¹ ↔ spectrum ℂ X ⊆ openUnitDisc := by
  constructor
  · intro hconv lam hlam
    rw [mem_openUnitDisc]
    obtain ⟨v, hv⟩ := Module.End.HasEigenvalue.exists_hasEigenvector
      ((mem_spectrum_iff_hasEigenvalue X lam).mp hlam)
    have hpow : ∀ k : ℕ, (X ^ k) *ᵥ v = (lam ^ k) • v := mulVec_pow_of_hasEigenvector hv
    rw [Module.End.hasEigenvector_iff] at hv
    have htend : Tendsto (fun k ↦ (X ^ k) *ᵥ v) atTop (𝓝 0) := by
      have h0 := ((continuous_mulVec_left v).tendsto 0).comp hconv.tendsto_zero
      simpa only [Function.comp_def, Matrix.zero_mulVec] using h0
    have hpow_lim : Tendsto (fun k ↦ lam ^ k • v) atTop (𝓝 0) :=
      htend.congr fun k ↦ hpow k
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv.2
    have hscal : Tendsto (fun k ↦ lam ^ k * v i) atTop (𝓝 0) := by
      have h0 := ((continuous_apply i).tendsto 0).comp hpow_lim
      simpa only [Function.comp_def, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using h0
    have hlam_pow : Tendsto (fun k ↦ lam ^ k) atTop (𝓝 0) := by
      simpa [hi] using hscal.div_const (v i)
    by_contra! hge
    have hge_norm : ∀ k : ℕ, 1 ≤ ‖lam ^ k‖ := fun k ↦ by
      rw [norm_pow]
      exact one_le_pow₀ hge
    have hnorm0 : Tendsto (fun k ↦ ‖lam ^ k‖) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp hlam_pow
    have h1_le_0 : (1 : ℝ) ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hnorm0 (Eventually.of_forall hge_norm)
    linarith
  · intro hspec
    obtain ⟨p, r, μ, hsum, hpos, hsim_rel⟩ := Matrix.exists_isSimilar_jordanNormalMatrix X
    obtain ⟨P, hsim⟩ := Matrix.isSimilar_iff.mp hsim_rel
    let J := Matrix.jordanNormalMatrix r μ hsum
    have hJ_spec : ∀ i : Fin p, ‖μ i‖ < 1 := fun i ↦ by
      have heig : Module.End.HasEigenvalue J.mulVecLin (μ i) :=
        (Matrix.hasEigenvalue_jordanNormalMatrix_iff r μ hsum hpos (μ i)).mpr ⟨i, rfl⟩
      have heigX : Module.End.HasEigenvalue X.mulVecLin (μ i) :=
        (hsim_rel.hasEigenvalue_iff (μ i)).mpr heig
      exact mem_openUnitDisc.mp (hspec ((mem_spectrum_iff_hasEigenvalue X (μ i)).mpr heigX))
    have hsumm_J : Summable (fun k : ℕ ↦ J ^ k) := by
      refine summable_matrix_of_entrywise (fun k ↦ J ^ k) fun a b ↦ ?_
      let e := finSigmaFinEquiv.trans (finCongr hsum)
      obtain ⟨⟨ka, ia⟩, ha⟩ := e.surjective a
      obtain ⟨⟨kb, ib⟩, hb⟩ := e.surjective b
      have ha' : a = Fin.cast hsum (finSigmaFinEquiv ⟨ka, ia⟩) := ha.symm
      have hb' : b = Fin.cast hsum (finSigmaFinEquiv ⟨kb, ib⟩) := hb.symm
      by_cases hkab : ka = kb
      · subst hkab
        have hpow_entry : ∀ k : ℕ, (J ^ k) a b =
            ((Matrix.upperJordanBlock (r ka) (μ ka)) ^ k) ia ib := fun k ↦ by
          rw [ha', hb', show J ^ k = Matrix.sigmaBlockDiag r hsum
            (fun i ↦ (Matrix.upperJordanBlock (r i) (μ i)) ^ k) from by
            dsimp only [J]
            rw [Matrix.jordanNormalMatrix_def, ← Matrix.sigmaBlockDiag_pow]]
          exact Matrix.sigmaBlockDiag_apply_same r hsum _ ka ia ib
        simp_rw [hpow_entry, Matrix.upperJordanBlock_pow_apply]
        by_cases hiab : (ia : ℕ) ≤ ib
        · simp only [ite_eq_left_iff.mpr fun h ↦ absurd hiab h]
          exact summable_choose_mul_pow (hJ_spec ka) ((ib : ℕ) - ia)
        · simp [hiab]
      · have hzero : ∀ k : ℕ, (J ^ k) a b = 0 := fun k ↦ by
          rw [ha', hb', show J ^ k = Matrix.sigmaBlockDiag r hsum
            (fun i ↦ (Matrix.upperJordanBlock (r i) (μ i)) ^ k) from by
            dsimp only [J]
            rw [Matrix.jordanNormalMatrix_def, ← Matrix.sigmaBlockDiag_pow]]
          exact Matrix.sigmaBlockDiag_apply_ne r hsum _ hkab ia ib
        simp [hzero]
    have hsim' : P⁻¹.val * J * P⁻¹.inv = X := inv_conj_units P X J hsim
    have hX_eq : ∀ k : ℕ, X ^ k = P.inv * J ^ k * P.val := fun k ↦
      (conj_units_pow P⁻¹ J X hsim' k).symm
    have hsumm_X : Summable (fun k : ℕ ↦ X ^ k) := by
      simp_rw [hX_eq]
      exact (hsumm_J.mul_left P.inv).mul_right P.val
    let L := ∑' k : ℕ, X ^ k
    have hL_eq : (1 - X) * L = 1 := by
      have hshift : ∑' k : ℕ, X ^ (k + 1) = X * L := by
        have hpow_succ : (fun k : ℕ ↦ X ^ (k + 1)) = fun k ↦ X * X ^ k :=
          funext fun k ↦ pow_succ' X k
        rw [hpow_succ]
        exact hsumm_X.tsum_mul_left X
      have hsplit : L = X ^ 0 + ∑' k : ℕ, X ^ (k + 1) := hsumm_X.tsum_eq_zero_add
      rw [pow_zero, hshift] at hsplit
      calc (1 - X) * L = L - X * L := by rw [sub_mul, one_mul]
        _ = 1 := by
          conv_lhs => lhs; rw [hsplit]
          rw [add_sub_cancel_right]
    have hinv_eq : (1 - X)⁻¹ = L := Matrix.inv_eq_right_inv hL_eq
    rw [hinv_eq]
    exact ConvSummable.of_hasSum hsumm_X.hasSum

private theorem finrank_eigenspace_eq_maxGen_iff_blocks_one {d p : ℕ}
    {r : Fin p → ℕ} {μ : Fin p → ℂ} {hsum : ∑ i, r i = d} (hr : ∀ i, 0 < r i)
    {X : Matrix (Fin d) (Fin d) ℂ}
    (hsim : Matrix.IsSimilar X (Matrix.jordanNormalMatrix r μ hsum)) (lam : ℂ) :
    Module.finrank ℂ (Module.End.eigenspace X.mulVecLin lam) =
        Module.finrank ℂ (Module.End.maxGenEigenspace X.mulVecLin lam) ↔
      ∀ i : Fin p, μ i = lam → r i = 1 := by
  have h1 : Module.finrank ℂ (Module.End.eigenspace X.mulVecLin lam) =
      (Finset.univ.filter fun i : Fin p ↦ μ i = lam).card := by
    rw [Module.End.eigenspace_def]
    have hsubX : X.mulVecLin - lam • 1 =
        (X - algebraMap ℂ (Matrix (Fin d) (Fin d) ℂ) lam).mulVecLin := by
      ext v k; simp [Algebra.algebraMap_eq_smul_one]
    rw [hsubX, (hsim.sub_algebraMap lam).finrank_ker_eq,
      Matrix.finrank_ker_jordanNormalMatrix_sub r μ hsum hr lam]
  have hmax : Module.finrank ℂ (Module.End.maxGenEigenspace X.mulVecLin lam) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ μ i = lam), r i := by
    rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank, Module.End.genEigenspace_nat,
      Module.finrank_fin_fun]
    have hsub : (X.mulVecLin - lam • 1) ^ d =
        (((X - algebraMap ℂ (Matrix (Fin d) (Fin d) ℂ) lam) ^ d).mulVecLin) := by
      have h1' : X.mulVecLin - lam • 1 =
          (X - algebraMap ℂ (Matrix (Fin d) (Fin d) ℂ) lam).mulVecLin := by
        ext v k; simp [Algebra.algebraMap_eq_smul_one]
      rw [h1', ← mulVecLin_pow]
    rw [hsub, hsim.finrank_ker_sub_pow_eq lam d,
      Matrix.finrank_ker_jordanNormalMatrix_sub_pow r μ hsum lam d]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hle : r i ≤ d := by
      rw [← hsum]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    exact min_eq_right hle
  rw [h1, hmax, Finset.card_eq_sum_ones]
  constructor
  · intro heq i hi
    have hle : ∀ j ∈ Finset.univ.filter (fun j ↦ μ j = lam), (1 : ℕ) ≤ r j := fun j _ ↦ hr j
    have heq_at :=
      (Finset.sum_eq_sum_iff_of_le hle).mp heq i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
    exact heq_at.symm
  · intro hones
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    exact (hones i (Finset.mem_filter.mp hi).2).symm

private theorem not_tendsto_cesaro_scalar_of_norm_gt_one {lam : ℂ} (hlam : 1 < ‖lam‖) :
    ¬ ∃ L : ℂ, Tendsto (fun n : ℕ ↦
        ((n : ℂ)⁻¹) * ∑ m ∈ Finset.range n, ∑ k ∈ Finset.range (m + 1), lam ^ k)
      atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hne1 : lam ≠ 1 := fun h ↦ by subst h; norm_num at hlam
  have hL_bdd : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      ‖((n : ℂ)⁻¹) * ∑ m ∈ Finset.range n, ∑ k ∈ Finset.range (m + 1), lam ^ k‖ ≤ C := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hL 1 one_pos
    refine ⟨1 + ‖L‖ + ∑ n ∈ Finset.range N,
      ‖((n : ℂ)⁻¹) * ∑ m ∈ Finset.range n, ∑ k ∈ Finset.range (m + 1), lam ^ k‖,
      by positivity, fun n ↦ ?_⟩
    by_cases hn : N ≤ n
    · have h1 := hN n hn
      rw [dist_eq_norm] at h1
      calc ‖((n : ℂ)⁻¹) * ∑ m ∈ Finset.range n, ∑ k ∈ Finset.range (m + 1), lam ^ k‖
          ≤ ‖_ - L‖ + ‖L‖ := norm_le_norm_sub_add _ _
        _ ≤ 1 + ‖L‖ := by linarith
        _ ≤ _ := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    · have hn_mem : n ∈ Finset.range N := Finset.mem_range.mpr (lt_of_not_ge hn)
      have hsingle := Finset.single_le_sum (f := fun j : ℕ ↦
        ‖((j : ℂ)⁻¹) * ∑ m ∈ Finset.range j, ∑ k ∈ Finset.range (m + 1), lam ^ k‖)
        (fun _ _ ↦ norm_nonneg _) hn_mem
      linarith [norm_nonneg L]
  obtain ⟨C, hC_pos, hC⟩ := hL_bdd
  have hidentity : ∀ n : ℕ, 1 ≤ n →
      (((n : ℂ)⁻¹) * ∑ m ∈ Finset.range n, ∑ k ∈ Finset.range (m + 1), lam ^ k) *
        (1 - lam) ^ 2 =
        (1 - lam) - lam * (1 - lam ^ n) / (n : ℂ) := by
    intro n hn
    have hne_n : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h1lam : 1 - lam ≠ 0 := sub_ne_zero.mpr hne1.symm
    have hlam1 : lam - 1 ≠ 0 := sub_ne_zero.mpr hne1
    rw [cesaroMean_scalar_geom_eq hne1 n]
    have hsplit : ∑ m ∈ Finset.range n, (1 - lam ^ (m + 1)) / ((n : ℂ) * (1 - lam)) =
        (1 - lam)⁻¹ - (∑ m ∈ Finset.range n, lam ^ (m + 1)) / ((n : ℂ) * (1 - lam)) := by
      rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, sub_div]
      congr 1
      field_simp [hne_n, h1lam]
    have hgeom : ∑ m ∈ Finset.range n, lam ^ (m + 1) = lam * (1 - lam ^ n) / (1 - lam) := by
      have hpow : ∑ m ∈ Finset.range n, lam ^ (m + 1) = lam * ∑ m ∈ Finset.range n, lam ^ m := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by ring
      rw [hpow, geom_sum_eq hne1 n]
      field_simp [h1lam, hlam1]
      ring
    rw [hsplit, hgeom]
    field_simp [hne_n, h1lam]
  have hnorm_bound : ∀ n : ℕ, 1 ≤ n →
      ‖lam‖ ^ n / (n : ℝ) ≤ (C * ‖1 - lam‖ ^ 2 + ‖1 - lam‖ + ‖lam‖) / ‖lam‖ := by
    intro n hn
    have h1 := congrArg norm (hidentity n hn)
    have hL_le : ‖lam * (1 - lam ^ n) / (n : ℂ)‖ ≤ C * ‖1 - lam‖ ^ 2 + ‖1 - lam‖ := by
      have hlhs : ‖(((n : ℂ)⁻¹) * ∑ m ∈ Finset.range n, ∑ k ∈ Finset.range (m + 1), lam ^ k) *
          (1 - lam) ^ 2‖ ≤ C * ‖1 - lam‖ ^ 2 := by
        rw [norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_right (hC n) (by positivity)
      rw [h1] at hlhs
      have hsub : ‖lam * (1 - lam ^ n) / (n : ℂ)‖ ≤
          ‖(1 - lam) - lam * (1 - lam ^ n) / (n : ℂ)‖ + ‖1 - lam‖ := by
        calc ‖lam * (1 - lam ^ n) / (n : ℂ)‖
            = ‖(1 - lam) - ((1 - lam) - lam * (1 - lam ^ n) / (n : ℂ))‖ := by ring_nf
          _ ≤ ‖1 - lam‖ + ‖(1 - lam) - lam * (1 - lam ^ n) / (n : ℂ)‖ := norm_sub_le _ _
          _ = _ := add_comm _ _
      linarith
    have hlam_pos : 0 < ‖lam‖ := by linarith
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [norm_div, norm_mul, Complex.norm_natCast] at hL_le
    have htri : ‖lam‖ ^ n - 1 ≤ ‖1 - lam ^ n‖ := by
      have hle : ‖lam ^ n‖ ≤ ‖(1 : ℂ)‖ + ‖1 - lam ^ n‖ := by
        simpa [sub_sub_cancel] using norm_sub_le (1 : ℂ) (1 - lam ^ n)
      rw [norm_one, norm_pow] at hle
      linarith
    calc ‖lam‖ ^ n / (n : ℝ)
        = (‖lam‖ * (‖lam‖ ^ n - 1) / n + ‖lam‖ / n) / ‖lam‖ := by
          field_simp [hlam_pos.ne', hn_pos.ne']; ring
      _ ≤ (‖lam‖ * ‖1 - lam ^ n‖ / n + ‖lam‖) / ‖lam‖ := by
          have hlam_div : ‖lam‖ / (n : ℝ) ≤ ‖lam‖ := div_le_self hlam_pos.le (by exact_mod_cast hn)
          have hdiv : ‖lam‖ * (‖lam‖ ^ n - 1) / (n : ℝ) ≤ ‖lam‖ * ‖1 - lam ^ n‖ / (n : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htri hlam_pos.le) hn_pos.le
          exact div_le_div_of_nonneg_right (add_le_add hdiv hlam_div) hlam_pos.le
      _ ≤ (C * ‖1 - lam‖ ^ 2 + ‖1 - lam‖ + ‖lam‖) / ‖lam‖ :=
          div_le_div_of_nonneg_right (by linarith) hlam_pos.le
  have hlim_zero : Tendsto (fun n : ℕ ↦ (n : ℝ) * ‖lam‖⁻¹ ^ n) atTop (𝓝 0) := by
    have hinv_lt : ‖(lam⁻¹ : ℂ)‖ < 1 := by
      rw [norm_inv]
      exact inv_lt_one_of_one_lt₀ hlam
    have ht := (summable_choose_mul_pow hinv_lt 1).norm.tendsto_atTop_zero.mul_const ‖lam‖⁻¹
    have hcongr : ∀ᶠ n : ℕ in atTop,
        ‖((n.choose 1 : ℂ) * (lam⁻¹) ^ (n - 1))‖ * ‖lam‖⁻¹ = (n : ℝ) * ‖lam‖⁻¹ ^ n := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [norm_mul, Complex.norm_natCast, norm_pow, norm_inv, Nat.choose_one_right, mul_assoc,
        ← pow_succ, Nat.sub_add_cancel hn]
    simpa using ht.congr' hcongr
  let M : ℝ := (C * ‖1 - lam‖ ^ 2 + ‖1 - lam‖ + ‖lam‖) / ‖lam‖
  have hprod : Tendsto (fun n : ℕ ↦ ((n : ℝ) * ‖lam‖⁻¹ ^ n) * M) atTop (𝓝 0) := by
    simpa using hlim_zero.mul_const M
  have hge1 : ∀ᶠ n : ℕ in atTop, 1 ≤ ((n : ℝ) * ‖lam‖⁻¹ ^ n) * M := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hlam_pos : 0 < ‖lam‖ := by linarith
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have h1 : ((n : ℝ) * ‖lam‖⁻¹ ^ n) * (‖lam‖ ^ n / (n : ℝ)) = 1 := by
      rw [inv_pow]
      field_simp [hlam_pos.ne', hn_pos.ne']
    rw [← h1]
    exact mul_le_mul_of_nonneg_left (hnorm_bound n hn) (by positivity)
  have h1_le_0 : (1 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hprod hge1
  linarith

private theorem not_tendsto_cesaro_scalar_one :
    ¬ ∃ L : ℂ, Tendsto (fun n : ℕ ↦
        ((n : ℂ)⁻¹) * ∑ m ∈ Finset.range n, ∑ k ∈ Finset.range (m + 1), (1 : ℂ) ^ k)
      atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hsum_nat : ∀ n : ℕ, ∑ m ∈ Finset.range n, (m + 1 : ℂ) = (n : ℂ) * (n + 1) / 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  have hval : ∀ᶠ n : ℕ in atTop,
      ((n : ℂ)⁻¹) * ∑ m ∈ Finset.range n, ∑ k ∈ Finset.range (m + 1), (1 : ℂ) ^ k =
        ((n + 1 : ℂ) / 2) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hsum1 : ∀ m : ℕ, ∑ k ∈ Finset.range (m + 1), (1 : ℂ) ^ k = (m + 1 : ℂ) := fun m ↦ by
      simp
    simp_rw [hsum1]
    have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hsum_nat n]
    field_simp [hne]
  have hlim_half : Tendsto (fun n : ℕ ↦ (n + 1 : ℂ) / 2) atTop (𝓝 L) := hL.congr' hval
  have hnorm_lim : Tendsto (fun n : ℕ ↦ ‖(n + 1 : ℂ) / 2‖) atTop (𝓝 ‖L‖) := hlim_half.norm
  have hnorm_eq : ∀ n : ℕ, ‖(n + 1 : ℂ) / 2‖ = ((n + 1 : ℕ) : ℝ) / 2 := fun n ↦ by
    rw [norm_div, ← Nat.cast_add_one, Complex.norm_natCast, show ‖(2 : ℂ)‖ = 2 by norm_num]
  have hbound : ∃ N : ℕ, ∀ n ≥ N, ‖(n + 1 : ℂ) / 2‖ < ‖L‖ + 1 :=
    Metric.tendsto_atTop.mp hnorm_lim 1 one_pos |>.imp fun N hN n hn ↦ by
      have := hN n hn
      rw [Real.dist_eq] at this
      linarith [abs_lt.mp this]
  obtain ⟨N, hN⟩ := hbound
  let k := max N (Nat.ceil (2 * (‖L‖ + 1)))
  have hlt := hN k (le_max_left _ _)
  rw [hnorm_eq] at hlt
  have hge : ‖L‖ + 1 ≤ ((k + 1 : ℕ) : ℝ) / 2 := by
    have hk_le : (Nat.ceil (2 * (‖L‖ + 1)) : ℝ) ≤ (k : ℝ) :=
      Nat.cast_le.mpr (le_max_right _ _)
    have hceil : 2 * (‖L‖ + 1) ≤ (Nat.ceil (2 * (‖L‖ + 1)) : ℝ) := Nat.le_ceil _
    push_cast
    linarith
  linarith

private theorem not_tendsto_cesaro_superdiag_of_unit_circle {lam : ℂ}
    (hnorm : ‖lam‖ = 1) (hne1 : lam ≠ 1) :
    ¬ ∃ L : ℂ, Tendsto (fun n : ℕ ↦
        ((n : ℂ)⁻¹) * ∑ m ∈ Finset.range n,
          ∑ k ∈ Finset.range (m + 1), (k : ℂ) * lam ^ (k - 1))
      atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  let T : ℕ → ℂ := fun m ↦ ∑ k ∈ Finset.range (m + 1), (k : ℂ) * lam ^ (k - 1)
  have hT_div : Tendsto (fun n : ℕ ↦ T n / (n : ℂ)) atTop (𝓝 0) := by
    let σ : ℕ → ℂ := fun n ↦ ((n : ℂ)⁻¹) * ∑ m ∈ Finset.range n, T m
    have hcongr : ∀ᶠ n : ℕ in atTop,
        T n / (n : ℂ) = ((n + 1 : ℂ) / (n : ℂ)) * σ (n + 1) - σ n := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hne1' : (n + 1 : ℂ) ≠ 0 := by
        exact_mod_cast Nat.succ_ne_zero n
      dsimp [σ]
      rw [Finset.sum_range_succ, mul_add]
      push_cast
      field_simp [hne, hne1']
      ring
    have hratio : Tendsto (fun n : ℕ ↦ (n + 1 : ℂ) / (n : ℂ)) atTop (𝓝 1) := by
      have hcongr1 : ∀ᶠ n : ℕ in atTop, (n + 1 : ℂ) / (n : ℂ) = 1 + (n : ℂ)⁻¹ := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hne]
      have hinv : Tendsto (fun n : ℕ ↦ (n : ℂ)⁻¹) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have h0 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
          (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
        simpa [Complex.norm_natCast] using h0
      have hlim0 : Tendsto (fun n : ℕ ↦ (1 : ℂ) + (n : ℂ)⁻¹) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℂ))).add hinv
      exact hlim0.congr' (hcongr1.mono fun _ h ↦ h.symm)
    have hσ_succ : Tendsto (fun n : ℕ ↦ σ (n + 1)) atTop (𝓝 L) :=
      hL.comp (tendsto_add_atTop_nat 1)
    have hlim : Tendsto (fun n : ℕ ↦ ((n + 1 : ℂ) / (n : ℂ)) * σ (n + 1) - σ n)
        atTop (𝓝 (1 * L - L)) := (hratio.mul hσ_succ).sub hL
    rw [one_mul, sub_self] at hlim
    exact hlim.congr' (hcongr.mono fun _ h ↦ h.symm)
  have hT_id : ∀ n : ℕ, (1 - lam) * T n = (∑ k ∈ Finset.range n, lam ^ k) - (n : ℂ) * lam ^ n := by
    intro n
    induction n with
    | zero => dsimp [T]; simp
    | succ n ih =>
      dsimp [T] at ih ⊢
      rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_range_succ]
      simp only [Nat.add_sub_cancel]
      push_cast
      ring
  have hlam_pow_lim : Tendsto (fun n : ℕ ↦ lam ^ n) atTop (𝓝 0) := by
    have hgeom_div :
        Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, lam ^ k) / (n : ℂ)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      let B : ℝ := 2 / ‖1 - lam‖
      have hbound : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * B) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const B
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
        (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun n ↦ ?_)
      rw [norm_div, Complex.norm_natCast, div_eq_inv_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [geom_sum_eq hne1 n]
      have h1lam : ‖1 - lam‖ = ‖lam - 1‖ := norm_sub_rev 1 lam
      rw [norm_div, ← h1lam]
      refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
      calc ‖lam ^ n - 1‖ ≤ ‖lam ^ n‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = ‖lam‖ ^ n + 1 := by rw [norm_pow, norm_one]
        _ = 2 := by rw [hnorm, one_pow]; norm_num
    have hcongr2 : ∀ᶠ n : ℕ in atTop,
        (∑ k ∈ Finset.range n, lam ^ k) / (n : ℂ) - (1 - lam) * (T n / (n : ℂ)) = lam ^ n := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hmul_div : (1 - lam) * (T n / (n : ℂ)) = ((1 - lam) * T n) / (n : ℂ) := by ring
      rw [hmul_div, hT_id n]
      field_simp [hne]
      ring
    have hlim2 : Tendsto
        (fun n : ℕ ↦ (∑ k ∈ Finset.range n, lam ^ k) / (n : ℂ) - (1 - lam) * (T n / (n : ℂ)))
        atTop (𝓝 0) := by
      simpa using hgeom_div.sub (tendsto_const_nhds.mul hT_div)
    exact hlim2.congr' hcongr2
  have hnorm_zero : Tendsto (fun n : ℕ ↦ ‖lam ^ n‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp hlam_pow_lim
  have hnorm_one : ∀ n : ℕ, ‖lam ^ n‖ = 1 := fun n ↦ by rw [norm_pow, hnorm, one_pow]
  simp_rw [hnorm_one] at hnorm_zero
  have h1_eq_0 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hnorm_zero
  norm_num at h1_eq_0

private theorem cesaroMean_conj_units {d : ℕ} (P : (Matrix (Fin d) (Fin d) ℂ)ˣ)
    (A : ℕ → Matrix (Fin d) (Fin d) ℂ) (n : ℕ) :
    cesaroMean (fun k ↦ P.val * A k * P.inv) n = P.val * cesaroMean A n * P.inv := by
  rw [cesaroMean_def, cesaroMean_def]
  have hps : ∀ m : ℕ, partialSum (fun k ↦ P.val * A k * P.inv) m =
      P.val * partialSum A m * P.inv := fun m ↦ by
    rw [partialSum_mul_right, partialSum_mul_left]
  simp_rw [hps]
  calc ((n : ℂ)⁻¹) • ∑ m ∈ Finset.range n, (P.val * partialSum A m * P.inv)
      = ((n : ℂ)⁻¹) • ((P.val * ∑ m ∈ Finset.range n, partialSum A m) * P.inv) := by
          simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ = P.val * (((n : ℂ)⁻¹) • ∑ m ∈ Finset.range n, partialSum A m) * P.inv := by
          rw [← smul_mul_assoc, ← mul_smul_comm]

/-- **Proposition 3.5** (`prop:cesaro`, `arXiv.tex:377–383`): the Neumann series `∑_{k=0}^∞ X^k`
is Cesàro summable to `(I - X)⁻¹` if and only if `spectrum ℂ X ⊆ closedUnitDisc \ {1}` and
every eigenvalue of `X` on the unit circle has equal geometric and algebraic multiplicities. -/
theorem cesaroSummable_neumann_iff {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) :
    CesaroSummable (fun k ↦ X ^ k) (1 - X)⁻¹ ↔
      spectrum ℂ X ⊆ closedUnitDisc \ {1} ∧
        ∀ lam ∈ spectrum ℂ X, ‖lam‖ = 1 →
          Module.finrank ℂ (Module.End.eigenspace X.mulVecLin lam) =
            Module.finrank ℂ (Module.End.maxGenEigenspace X.mulVecLin lam) := by
  constructor
  · intro hces
    obtain ⟨p, r, μ, hsum, hpos, hsim_rel⟩ := Matrix.exists_isSimilar_jordanNormalMatrix X
    obtain ⟨P, hsim⟩ := Matrix.isSimilar_iff.mp hsim_rel
    let J := Matrix.jordanNormalMatrix r μ hsum
    have hspec_dom : spectrum ℂ X ⊆ closedUnitDisc \ {1} := by
      intro lam hlam
      obtain ⟨v, hv⟩ :=
        Module.End.HasEigenvalue.exists_hasEigenvector
          ((mem_spectrum_iff_hasEigenvalue X lam).mp hlam)
      have hpow : ∀ k : ℕ, (X ^ k) *ᵥ v = (lam ^ k) • v := mulVec_pow_of_hasEigenvector hv
      rw [Module.End.hasEigenvector_iff] at hv
      have hpart_v : ∀ m : ℕ, partialSum (fun k ↦ X ^ k) m *ᵥ v =
          (∑ k ∈ Finset.range (m + 1), lam ^ k) • v := fun m ↦ by
        induction m with
        | zero => simp [partialSum_zero]
        | succ m ihm =>
          rw [partialSum_succ, Finset.sum_range_succ, Matrix.add_mulVec, ihm, hpow (m + 1),
            add_smul]
      have hces_mul : ∀ n : ℕ, cesaroMean (fun k ↦ X ^ k) n *ᵥ v =
          (((n : ℂ)⁻¹) * ∑ m ∈ Finset.range n, ∑ k ∈ Finset.range (m + 1), lam ^ k) • v := by
        intro n
        rw [cesaroMean_def, Matrix.smul_mulVec]
        have hsum_v : (∑ m ∈ Finset.range n, partialSum (fun k ↦ X ^ k) m) *ᵥ v =
            (∑ m ∈ Finset.range n, ∑ k ∈ Finset.range (m + 1), lam ^ k) • v := by
          induction n with
          | zero => simp
          | succ n ih =>
            rw [Finset.sum_range_succ, Finset.sum_range_succ, Matrix.add_mulVec, ih, hpart_v n,
              add_smul]
        rw [hsum_v, smul_smul]
      obtain ⟨i₀, hi₀⟩ : ∃ i₀, v i₀ ≠ 0 := Function.ne_iff.mp hv.2
      have hcont_mul : Continuous (fun M : Matrix (Fin d) (Fin d) ℂ ↦ (M *ᵥ v) i₀) :=
        (continuous_apply i₀).comp (continuous_mulVec_left v)
      have hlim_vec : Tendsto (fun n : ℕ ↦ (cesaroMean (fun k ↦ X ^ k) n *ᵥ v) i₀) atTop
          (𝓝 (((1 - X)⁻¹ *ᵥ v) i₀)) :=
        (hcont_mul.tendsto _).comp (cesaroSummable_iff.mp hces)
      have hlim_scal : Tendsto (fun n : ℕ ↦
          ((n : ℂ)⁻¹) * ∑ m ∈ Finset.range n, ∑ k ∈ Finset.range (m + 1), lam ^ k)
          atTop (𝓝 (((1 - X)⁻¹ *ᵥ v) i₀ / v i₀)) := by
        have h1 : Tendsto (fun n : ℕ ↦
            (((n : ℂ)⁻¹) * ∑ m ∈ Finset.range n, ∑ k ∈ Finset.range (m + 1), lam ^ k) * v i₀)
            atTop (𝓝 (((1 - X)⁻¹ *ᵥ v) i₀)) :=
          hlim_vec.congr fun n ↦ by rw [hces_mul n, Pi.smul_apply, smul_eq_mul]
        simpa [hi₀] using h1.div_const (v i₀)
      have hne1 : lam ≠ 1 := fun h ↦ by
        subst h
        exact not_tendsto_cesaro_scalar_one ⟨_, hlim_scal⟩
      have hle1 : ‖lam‖ ≤ 1 := by
        by_contra! hgt
        exact not_tendsto_cesaro_scalar_of_norm_gt_one hgt ⟨_, hlim_scal⟩
      exact ⟨mem_closedUnitDisc.mpr hle1, hne1⟩
    refine ⟨hspec_dom, fun lam hlam hnorm ↦ ?_⟩
    rw [finrank_eigenspace_eq_maxGen_iff_blocks_one hpos hsim_rel lam]
    intro i hi
    by_contra hne1_r
    have hr2 : 2 ≤ r i := by have := hpos i; omega
    have hlam_ne1 : lam ≠ 1 := (hspec_dom hlam).2
    have hJ_pow : ∀ k : ℕ, P.val * X ^ k * P.inv = J ^ k := conj_units_pow P X J hsim
    have hJ_ces : CesaroSummable (fun k ↦ J ^ k) (P.val * (1 - X)⁻¹ * P.inv) := by
      rw [cesaroSummable_iff]
      have hcongr : cesaroMean (fun k ↦ J ^ k) =
          fun n ↦ P.val * cesaroMean (fun k ↦ X ^ k) n * P.inv := by
        ext n a b
        rw [← cesaroMean_conj_units P (fun k ↦ X ^ k) n]
        simp_rw [hJ_pow]
      rw [hcongr]
      have hcont : Continuous (fun M : Matrix (Fin d) (Fin d) ℂ ↦ P.val * M * P.inv) :=
        (continuous_const.mul continuous_id).mul continuous_const
      exact (hcont.tendsto _).comp (cesaroSummable_iff.mp hces)
    let a : Fin d := Fin.cast hsum (finSigmaFinEquiv ⟨i, ⟨0, by omega⟩⟩)
    let b : Fin d := Fin.cast hsum (finSigmaFinEquiv ⟨i, ⟨1, by omega⟩⟩)
    have hcont_ab : Continuous (fun M : Matrix (Fin d) (Fin d) ℂ ↦ M a b) :=
      (continuous_apply b).comp (continuous_apply a)
    have hentry_lim : Tendsto (fun n : ℕ ↦ cesaroMean (fun k ↦ J ^ k) n a b) atTop
        (𝓝 ((P.val * (1 - X)⁻¹ * P.inv) a b)) :=
      (hcont_ab.tendsto _).comp (cesaroSummable_iff.mp hJ_ces)
    have hentry_eq : ∀ n : ℕ, cesaroMean (fun k ↦ J ^ k) n a b =
        ((n : ℂ)⁻¹) * ∑ m ∈ Finset.range n,
          ∑ k ∈ Finset.range (m + 1), (k : ℂ) * lam ^ (k - 1) := by
      intro n
      rw [cesaroMean_def, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
      congr 1
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [partialSum_def, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hpow_entry : (J ^ k) a b =
          ((Matrix.upperJordanBlock (r i) (μ i)) ^ k) ⟨0, by omega⟩ ⟨1, by omega⟩ := by
        rw [show J ^ k = Matrix.sigmaBlockDiag r hsum
          (fun j ↦ (Matrix.upperJordanBlock (r j) (μ j)) ^ k) from by
          dsimp only [J]
          rw [Matrix.jordanNormalMatrix_def, ← Matrix.sigmaBlockDiag_pow]]
        exact Matrix.sigmaBlockDiag_apply_same r hsum _ i ⟨0, by omega⟩ ⟨1, by omega⟩
      rw [hpow_entry, Matrix.upperJordanBlock_pow_apply, hi]
      simp [Nat.choose_one_right]
    rw [show (fun n : ℕ ↦ cesaroMean (fun k ↦ J ^ k) n a b) =
        fun n : ℕ ↦ ((n : ℂ)⁻¹) * ∑ m ∈ Finset.range n,
          ∑ k ∈ Finset.range (m + 1), (k : ℂ) * lam ^ (k - 1) from funext hentry_eq] at hentry_lim
    exact not_tendsto_cesaro_superdiag_of_unit_circle hnorm hlam_ne1 ⟨_, hentry_lim⟩
  · rintro ⟨hspec_dom, hmult⟩
    obtain ⟨p, r, μ, hsum, hpos, hsim_rel⟩ := Matrix.exists_isSimilar_jordanNormalMatrix X
    obtain ⟨P, hsim⟩ := Matrix.isSimilar_iff.mp hsim_rel
    let J := Matrix.jordanNormalMatrix r μ hsum
    have hμ_mem : ∀ i : Fin p, μ i ∈ spectrum ℂ X := fun i ↦ by
      have heigJ : Module.End.HasEigenvalue J.mulVecLin (μ i) :=
        (Matrix.hasEigenvalue_jordanNormalMatrix_iff r μ hsum hpos (μ i)).mpr ⟨i, rfl⟩
      exact (mem_spectrum_iff_hasEigenvalue X (μ i)).mpr
        ((hsim_rel.hasEigenvalue_iff (μ i)).mpr heigJ)
    have hblock_ces : ∀ i : Fin p,
        CesaroSummable (fun k ↦ (Matrix.upperJordanBlock (r i) (μ i)) ^ k)
          (1 - Matrix.upperJordanBlock (r i) (μ i))⁻¹ := fun i ↦ by
      have hdom := hspec_dom (hμ_mem i)
      have hnorm_le : ‖μ i‖ ≤ 1 := mem_closedUnitDisc.mp hdom.1
      have hne1 : μ i ≠ 1 := hdom.2
      rcases lt_or_eq_of_le hnorm_le with hlt | heq
      · refine cesaroSummable_of_convSummable ((convSummable_neumann_iff _).mpr ?_)
        intro ν hν
        have heig := (mem_spectrum_iff_hasEigenvalue _ ν).mp hν
        rw [Module.End.hasEigenvalue_iff, Module.End.eigenspace_def] at heig
        have hsub : (Matrix.upperJordanBlock (r i) (μ i)).mulVecLin - ν • 1 =
            (Matrix.upperJordanBlock (r i) (μ i) -
              algebraMap ℂ (Matrix (Fin (r i)) (Fin (r i)) ℂ) ν).mulVecLin := by
          ext v k; simp [Algebra.algebraMap_eq_smul_one]
        rw [hsub] at heig
        have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker
            ((Matrix.upperJordanBlock (r i) (μ i) -
              algebraMap ℂ (Matrix (Fin (r i)) (Fin (r i)) ℂ) ν).mulVecLin)) := by
          rw [Nat.pos_iff_ne_zero, ne_eq, Submodule.finrank_eq_zero]
          exact heig
        have hpow1 := Matrix.finrank_ker_upperJordanBlock_sub_pow (r i) (μ i) ν 1
        rw [pow_one] at hpow1
        rw [hpow1] at hker_pos
        split_ifs at hker_pos with hμν
        · subst hμν; exact mem_openUnitDisc.mpr hlt
        · simp at hker_pos
      · have hr1 : r i = 1 :=
          (finrank_eigenspace_eq_maxGen_iff_blocks_one hpos hsim_rel (μ i)).mp
            (hmult (μ i) (hμ_mem i) heq) i rfl
        have hblock_eq : Matrix.upperJordanBlock (r i) (μ i) =
            Matrix.diagonal (fun _ : Fin (r i) ↦ μ i) := by
          rw [hr1]
          exact Matrix.upperJordanBlock_one (μ i)
        have hpow_eq : ∀ k : ℕ, (Matrix.upperJordanBlock (r i) (μ i)) ^ k =
            Matrix.diagonal (fun _ : Fin (r i) ↦ (μ i) ^ k) := fun k ↦ by
          rw [hblock_eq, Matrix.diagonal_pow]
          rfl
        have hinv_eq : (1 - Matrix.upperJordanBlock (r i) (μ i))⁻¹ =
            Matrix.diagonal (fun _ : Fin (r i) ↦ (1 - μ i)⁻¹) := by
          rw [hblock_eq]
          refine Matrix.inv_eq_right_inv ?_
          have hsub_diag :
              (1 : Matrix (Fin (r i)) (Fin (r i)) ℂ) - Matrix.diagonal (fun _ ↦ μ i) =
                Matrix.diagonal (fun _ ↦ 1 - μ i) := by
            ext a b
            simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply]
            split_ifs <;> simp
          have h1μ : 1 - μ i ≠ 0 := sub_ne_zero.mpr hne1.symm
          rw [hsub_diag, Matrix.diagonal_mul_diagonal]
          ext a b
          simp [Matrix.diagonal_apply, Matrix.one_apply, mul_inv_cancel₀ h1μ]
        rw [cesaroSummable_iff, hinv_eq]
        have hces_diag : cesaroMean (fun k ↦ (Matrix.upperJordanBlock (r i) (μ i)) ^ k) =
            fun n : ℕ ↦ Matrix.diagonal (fun _ : Fin (r i) ↦
              ((n : ℂ)⁻¹) * ∑ m ∈ Finset.range n, ∑ k ∈ Finset.range (m + 1), (μ i) ^ k) := by
          ext n a b
          simp_rw [cesaroMean_def, partialSum_def, hpow_eq]
          simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.diagonal_apply, smul_eq_mul]
          split_ifs with hab
          · subst hab; rfl
          · simp
        rw [hces_diag]
        have hscal := tendsto_cesaro_scalar_geom hnorm_le hne1
        refine tendsto_pi_nhds.mpr fun a ↦ tendsto_pi_nhds.mpr fun b ↦ ?_
        by_cases hab : a = b
        · subst hab; simpa [Matrix.diagonal_apply] using hscal
        · simp [hab]
    have hJ_unit_blocks :
        ∀ i : Fin p, IsUnit (1 - Matrix.upperJordanBlock (r i) (μ i)) := fun i ↦ by
      rw [Matrix.isUnit_iff_isUnit_det]
      have htri_one : (1 : Matrix (Fin (r i)) (Fin (r i)) ℂ).IsUpperTriangular :=
        fun _ _ h ↦ Matrix.one_apply_ne h.ne'
      have htri : (1 - Matrix.upperJordanBlock (r i) (μ i)).IsUpperTriangular :=
        htri_one.sub (Matrix.upperJordanBlock_isUpperTriangular (r i) (μ i))
      rw [Matrix.det_of_isUpperTriangular htri]
      simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.upperJordanBlock_apply_diag,
        Finset.prod_const, Finset.card_fin]
      have hne : μ i ≠ 1 := by simpa using (hspec_dom (hμ_mem i)).2
      exact (pow_ne_zero (r i) (sub_ne_zero.mpr hne.symm)).isUnit
    have h1J : 1 - J = Matrix.sigmaBlockDiag r hsum
        (fun i ↦ 1 - Matrix.upperJordanBlock (r i) (μ i)) := by
      dsimp only [J]
      rw [Matrix.jordanNormalMatrix_def, ← Matrix.sigmaBlockDiag_one r hsum,
        ← Matrix.sigmaBlockDiag_sub]; rfl
    have hprod1 : (fun i : Fin p ↦ (1 - Matrix.upperJordanBlock (r i) (μ i)) *
        (1 - Matrix.upperJordanBlock (r i) (μ i))⁻¹) = 1 := by
      ext i a b
      rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hJ_unit_blocks i))]; rfl
    have hJ_inv : (1 - J)⁻¹ = Matrix.sigmaBlockDiag r hsum
        (fun i ↦ (1 - Matrix.upperJordanBlock (r i) (μ i))⁻¹) := by
      refine Matrix.inv_eq_right_inv ?_
      rw [h1J, ← Matrix.sigmaBlockDiag_mul, hprod1, Matrix.sigmaBlockDiag_one]
    have hsim' : P⁻¹.val * J * P⁻¹.inv = X := inv_conj_units P X J hsim
    have hX : X = P.inv * J * P.val := hsim'.symm
    have hX_inv : (1 - X)⁻¹ = P.inv * (1 - J)⁻¹ * P.val := by
      refine Matrix.inv_eq_right_inv ?_
      have h1X : 1 - X = P.inv * (1 - J) * P.val := by
        calc 1 - X = P.inv * P.val - P.inv * J * P.val := by rw [P.inv_val, hX]
          _ = P.inv * (1 - J) * P.val := by rw [mul_sub, sub_mul, Matrix.mul_one]
      have h1J_unit : IsUnit (1 - J) := by
        rw [h1J]
        exact IsUnit.of_mul_eq_one (Matrix.sigmaBlockDiag r hsum
          (fun i ↦ (1 - Matrix.upperJordanBlock (r i) (μ i))⁻¹)) (by
          rw [← Matrix.sigmaBlockDiag_mul, hprod1, Matrix.sigmaBlockDiag_one])
      calc (1 - X) * (P.inv * (1 - J)⁻¹ * P.val)
          = P.inv * ((1 - J) * (P.val * P.inv) * (1 - J)⁻¹) * P.val := by
              rw [h1X]; simp only [Matrix.mul_assoc]
        _ = P.inv * ((1 - J) * (1 - J)⁻¹) * P.val := by simp [Matrix.mul_assoc]
        _ = P.inv * 1 * P.val := by
              rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h1J_unit)]
        _ = 1 := by simp
    have hJ_ces : CesaroSummable (fun k ↦ J ^ k) (1 - J)⁻¹ := by
      rw [cesaroSummable_iff]
      let f : ℕ → ∀ i : Fin p, Matrix (Fin (r i)) (Fin (r i)) ℂ := fun n i ↦
        cesaroMean (fun k ↦ (Matrix.upperJordanBlock (r i) (μ i)) ^ k) n
      let g : ∀ i : Fin p, Matrix (Fin (r i)) (Fin (r i)) ℂ := fun i ↦
        (1 - Matrix.upperJordanBlock (r i) (μ i))⁻¹
      have hces_J : cesaroMean (fun k ↦ J ^ k) = fun n ↦ Matrix.sigmaBlockDiag r hsum (f n) := by
        ext n a b
        rw [cesaroMean_def]
        have hpow_diag : ∀ k : ℕ, J ^ k = Matrix.sigmaBlockDiag r hsum
            (fun i ↦ (Matrix.upperJordanBlock (r i) (μ i)) ^ k) := fun k ↦ by
          dsimp only [J]; rw [Matrix.jordanNormalMatrix_def, ← Matrix.sigmaBlockDiag_pow]
        have hs_diag : ∀ m : ℕ, partialSum (fun k ↦ J ^ k) m = Matrix.sigmaBlockDiag r hsum
            (fun i ↦ partialSum (fun k ↦ (Matrix.upperJordanBlock (r i) (μ i)) ^ k) m) := by
          intro m
          induction m with
          | zero =>
            simp only [partialSum_zero, pow_zero]; rw [← Matrix.sigmaBlockDiag_one r hsum]; rfl
          | succ m ih =>
            simp only [partialSum_succ, ih, hpow_diag (m + 1), ← Matrix.sigmaBlockDiag_add]; rfl
        have hsum_diag : ∑ m ∈ Finset.range n, partialSum (fun k ↦ J ^ k) m =
            Matrix.sigmaBlockDiag r hsum (fun i ↦ ∑ m ∈ Finset.range n,
              partialSum (fun k ↦ (Matrix.upperJordanBlock (r i) (μ i)) ^ k) m) := by
          induction n with
          | zero =>
            simp only [Finset.range_zero, Finset.sum_empty]
            rw [← Matrix.sigmaBlockDiag_zero r hsum]; rfl
          | succ n ih =>
            simp only [Finset.sum_range_succ, ih, hs_diag n, ← Matrix.sigmaBlockDiag_add]; rfl
        rw [hsum_diag, ← Matrix.sigmaBlockDiag_smul]
        congr 1; funext i; dsimp only [f]; rw [cesaroMean_def]; rfl
      have hcont_σ : Continuous (Matrix.sigmaBlockDiag (R := ℂ) r hsum) := by
        let L : ((i : Fin p) → Matrix (Fin (r i)) (Fin (r i)) ℂ) →ₗ[ℂ]
            Matrix (Fin d) (Fin d) ℂ :=
          { toFun := Matrix.sigmaBlockDiag r hsum
            map_add' := fun _ _ ↦ Matrix.sigmaBlockDiag_add r hsum _ _
            map_smul' := fun c _ ↦ Matrix.sigmaBlockDiag_smul r hsum c _ }
        exact L.continuous_of_finiteDimensional
      have hf_lim : Tendsto f atTop (𝓝 g) := tendsto_pi_nhds.mpr fun i ↦
        cesaroSummable_iff.mp (hblock_ces i)
      rw [hces_J, hJ_inv]
      exact (hcont_σ.tendsto g).comp hf_lim
    rw [cesaroSummable_iff, hX_inv]
    have hX_pow : ∀ k : ℕ, X ^ k = P.inv * J ^ k * P.val := fun k ↦
      (conj_units_pow P⁻¹ J X hsim' k).symm
    have hces_X : cesaroMean (fun k ↦ X ^ k) =
        fun n ↦ P.inv * cesaroMean (fun k ↦ J ^ k) n * P.val := by
      ext n a b
      have hconj := cesaroMean_conj_units P⁻¹ (fun k ↦ J ^ k) n
      have hfun : (fun k ↦ P⁻¹.val * J ^ k * P⁻¹.inv) = fun k ↦ X ^ k :=
        funext fun k ↦ (hX_pow k).symm
      rw [hfun] at hconj
      exact congrFun (congrFun hconj a) b
    rw [hces_X]
    have hcont : Continuous (fun M : Matrix (Fin d) (Fin d) ℂ ↦ P.inv * M * P.val) :=
      (continuous_const.mul continuous_id).mul continuous_const
    exact (hcont.tendsto _).comp (cesaroSummable_iff.mp hJ_ces)

end Papers.arxiv_2405_19713
