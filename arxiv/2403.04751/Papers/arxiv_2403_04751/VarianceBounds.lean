module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Onorati, J. Kitzinger, J. Helsen, M.
   Ioannou, A. H. Werner, I. Roth, J. Eisert, "Noise-mitigated randomized measurements and
   self-calibrating shadow estimation", arXiv:2403.04751 (v1), https://arxiv.org/abs/2403.04751.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_04751.CNOTDihedralCalibration
public import PaperLib.InformationTheory.UnitaryDesign.ShadowSecondMoment

/-!
# Variance Bounds for CNOT-Dihedral and Global Clifford Shadow Schemes (`arXiv:2403.04751v1`)

Formalizes Appendix `app:variance` (`RobustShadowPRLFinal.tex:2327-2459`) from E. Onorati,
J. Kitzinger, J. Helsen, M. Ioannou, A. H. Werner, I. Roth, and J. Eisert,
*Noise-mitigated randomized measurements and self-calibrating shadow estimation*,
`arXiv:2403.04751v1`:

* **Theorem 1** (`app:variance_dihedral`, `RobustShadowPRLFinal.tex:2348-2366`): for any
  traceless Hermitian observable `O`, density matrix `ρ`, quantum channel `Λ`, and circuit
  length `m`, the single-shot filtered CNOT-dihedral shadow observable has variance at most
  `3 Re Tr(O²)` (independent of `n` and `m`), and the rescaled calibrated shadow estimator
  has variance at most `3 / λ_Z(Λ)^{2(m+1)} * Re Tr(O²)`.
* **Theorem 2** (`app:variance`, `RobustShadowPRLFinal.tex:2374-2458`): sharp variance bound
  `Var[ξ̂] ≤ (3 / λ_adj(Λ)²) Re Tr(Π_adj(O)²) ≤ (3 / λ_adj(Λ)²) Re Tr(O²)` for all `n ≥ 1`,
  together with the factor-`6`-restored rational bound for `n ≥ 2` and a concrete `3`-qubit
  (`Fin 3`) counterexample (`7 / 5 > 48 / 35`) to the literal inequality at
  `RobustShadowPRLFinal.tex:2379` (which divides by a spurious factor of `6` at L2419 and
  tacitly requires `n ≥ 2` for `2^{2n} - 4 ≠ 0`).

## Main declarations
* `Papers.arxiv_2403_04751.cnotDihedralFilteredSample`,
  `Papers.arxiv_2403_04751.cnotDihedralFilteredMean`,
  `Papers.arxiv_2403_04751.cnotDihedralFilteredSecondMoment`,
  `Papers.arxiv_2403_04751.cnotDihedralFilteredVariance`: CNOT-dihedral shadow statistics.
* `Papers.arxiv_2403_04751.theorem_cnotDihedral_variance`: **Theorem 1** (`≤ 3 Re Tr(O²)`).
* `Papers.arxiv_2403_04751.calibratedCircuitShadowSample`,
  `Papers.arxiv_2403_04751.calibratedCircuitShadowVariance`,
  `Papers.arxiv_2403_04751.calibratedCircuitShadowVariance_le`: rescaled circuit shadow variance.
* `Papers.arxiv_2403_04751.globalCliffordSample`,
  `Papers.arxiv_2403_04751.globalCliffordMean`,
  `Papers.arxiv_2403_04751.globalCliffordVariance`: global Clifford shadow statistics.
* `Papers.arxiv_2403_04751.theorem_globalClifford_variance_sharp`,
  `Papers.arxiv_2403_04751.theorem_globalClifford_variance_trace_sq`,
  `Papers.arxiv_2403_04751.theorem_globalClifford_variance_rational_repaired`,
  `Papers.arxiv_2403_04751.theorem_globalClifford_variance_literal_denom_zero_fin1`,
  `Papers.arxiv_2403_04751.theorem_globalClifford_variance_literal_counterexample`: **Theorem 2**
  sharp repair, rational repair, `n = 1` denominator vanishing, and `3`-qubit counterexample.
-/

public section
noncomputable section

open scoped Matrix ComplexOrder
open Matrix

namespace Papers.arxiv_2403_04751

/-! ### 1. Channel-adjoint POVMs, reality of decay parameters, and variance helpers -/

section Helpers

private lemma posSemidef_single {d : Type*} [Finite d] [DecidableEq d] (x : d) :
    (Matrix.single x x (1 : ℂ)).PosSemidef := by
  let _ : Fintype d := Fintype.ofFinite d
  have heq : Matrix.single x x (1 : ℂ) =
      Matrix.vecMulVec (Pi.single x (1 : ℂ)) (star (Pi.single x (1 : ℂ))) := by
    ext i j
    simp only [Matrix.single_apply, Matrix.vecMulVec_apply, Pi.star_apply, Pi.single_apply,
      ite_and]
    split_ifs <;> subst_vars <;> simp_all
  rw [heq]
  exact Matrix.posSemidef_vecMulVec_self_star _

private lemma isEffect_single {d : Type*} [Finite d] [DecidableEq d] (x : d) :
    (Matrix.single x x (1 : ℂ)).IsEffect := by
  let _ : Fintype d := Fintype.ofFinite d
  refine Matrix.isEffect_iff.2 ⟨posSemidef_single x, ?_⟩
  have heq : (1 : Matrix d d ℂ) - Matrix.single x x 1 =
      Matrix.diagonal (fun y : d ↦ if y = x then (0 : ℂ) else 1) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.single_apply, Matrix.diagonal_apply,
      ite_and]
    split_ifs <;> subst_vars <;> simp_all
  rw [heq, posSemidef_diagonal_iff]
  intro y
  by_cases hyx : y = x <;> simp [hyx]

private lemma adjointMap_single_posSemidef {d : Type*} [Fintype d] [DecidableEq d]
    {Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ} (hΦ : IsQuantumChannel Φ) (x : d) :
    (adjointMap Φ (Matrix.single x x 1)).PosSemidef :=
  (Matrix.isEffect_iff.1 (hΦ.adjointMap_isEffect (isEffect_single x))).1

private lemma sum_single_eq_one {d : Type*} [Fintype d] [DecidableEq d] :
    (∑ x : d, Matrix.single x x (1 : ℂ)) = 1 := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simp [Finset.sum_ite_eq']
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hxi : x = i <;> simp [hxi, hij]

private lemma sum_diag_smul_single_eq {d : Type*} [Fintype d] [DecidableEq d]
    (A : Matrix d d ℂ) :
    (∑ b : d, A b b • Matrix.single b b (1 : ℂ)) = computationalDephasing d A := by
  ext i j
  rw [computationalDephasing_apply, Matrix.diagonal_apply, Matrix.diag_apply, Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
  by_cases hij : i = j
  · subst hij; simp [Finset.sum_ite_eq']
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    by_cases hbi : b = i <;> simp [hbi, hij]

private lemma sum_adjointMap_single {d : Type*} [Fintype d] [DecidableEq d]
    {Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ} (hΦ : IsTracePreservingMap Φ) :
    (∑ x : d, adjointMap Φ (Matrix.single x x 1)) = 1 := by
  rw [← map_sum, sum_single_eq_one, hΦ.adjointMap_one]

private lemma sum_born_prob {d : Type*} [Fintype d]
    {Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ} (hΦ : IsTracePreservingMap Φ)
    {ρ : Matrix d d ℂ} (hρ : ρ.IsDensityMatrix) :
    (∑ x : d, Complex.re (Φ ρ x x)) = 1 := by
  rw [← Complex.re_sum]
  change Complex.re (Φ ρ).trace = 1
  rw [hΦ ρ, (isDensityMatrix_iff.1 hρ).2, Complex.one_re]

private lemma born_prob_eq_re_trace_adjoint {d : Type*} [Fintype d] [DecidableEq d]
    (Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) (X : Matrix d d ℂ) (x : d) :
    Complex.re (Φ X x x) = Complex.re (adjointMap Φ (Matrix.single x x 1) * X).trace := by
  rw [trace_mul_adjointMap_eq, trace_single_mul, one_smul]

private lemma lambdaZ_im_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Λ : SuperOp ι} (hΛ : IsQuantumChannel Λ) : (lambdaZ Λ).im = 0 := by
  rw [lambdaZ_of_tp hΛ.isTracePreservingMap]
  have hsum : (∑ b : ι → ZMod 2, Λ (Matrix.single b b 1) b b).im = 0 := by
    rw [Complex.im_sum]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    have hpsd := hΛ.isPositiveMap (posSemidef_single b)
    exact (Complex.le_def.1 (by simpa using hpsd.diag_nonneg (i := b))).2.symm
  have hnum : ((∑ b : ι → ZMod 2, Λ (Matrix.single b b 1) b b) - 1) =
      (((∑ b : ι → ZMod 2, Λ (Matrix.single b b 1) b b).re - 1 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [hsum]
  have hden : (((2 ^ Fintype.card ι : ℕ) : ℂ) - 1) =
      ((((2 ^ Fintype.card ι : ℕ) : ℝ) - 1 : ℝ) : ℂ) := by push_cast; rfl
  rw [hnum, hden, ← Complex.ofReal_div, Complex.ofReal_im]

private lemma lambdaAdj_im_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Λ : SuperOp ι} (hΛ : IsQuantumChannel Λ) : (lambdaAdj Λ).im = 0 := by
  rw [lambdaAdj_of_tp hΛ.isTracePreservingMap]
  have htr : (superopTrace Λ).im = 0 := by
    rw [superopTrace_eq_sum_pauliHermOp]
    have hinv : (((2 ^ Fintype.card ι : ℕ) : ℂ)⁻¹) =
        ((((2 ^ Fintype.card ι : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [hinv, Complex.im_ofReal_mul]
    have him : (∑ a : ι → ZMod 2, ∑ b : ι → ZMod 2,
        (pauliHermOp a b * Λ (pauliHermOp a b)).trace).im = 0 := by
      rw [Complex.im_sum]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      rw [Complex.im_sum]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      have hP : (pauliHermOp a b).IsHermitian := pauliHermOp_conjTranspose a b
      have hΛP : (Λ (pauliHermOp a b)).IsHermitian := hΛ.isHermitian hP
      have hconj : (pauliHermOp a b * Λ (pauliHermOp a b))ᴴ.trace =
          (pauliHermOp a b * Λ (pauliHermOp a b)).trace := by
        rw [conjTranspose_mul, hΛP.eq, hP.eq, trace_mul_comm]
      have h1 := congrArg Complex.im hconj
      rw [trace_conjTranspose, Complex.star_def, Complex.conj_im] at h1
      linarith
    rw [him, mul_zero]
  have hnum : (superopTrace Λ - 1) = (((superopTrace Λ).re - 1 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [htr]
  have hden : (((2 ^ Fintype.card ι : ℕ) : ℂ) ^ 2 - 1) =
      ((((2 ^ Fintype.card ι : ℕ) : ℝ) ^ 2 - 1 : ℝ) : ℂ) := by push_cast; rfl
  rw [hnum, hden, ← Complex.ofReal_div, Complex.ofReal_im]

private lemma hsInner_herm_unitary_single {d : Type*} [Fintype d] [DecidableEq d]
    {O : Matrix d d ℂ} (hO : O.IsHermitian) (U : Matrix d d ℂ) (x : d) :
    hsInner O (unitaryChannel Uᴴ (Matrix.single x x 1)) = (U * O * Uᴴ) x x := by
  rw [hsInner_def, hO.eq, unitaryChannel_apply, conjTranspose_conjTranspose]
  have htr : (O * (Uᴴ * Matrix.single x x 1 * U)).trace =
      (Matrix.single x x 1 * (U * O * Uᴴ)).trace := by
    calc (O * (Uᴴ * Matrix.single x x 1 * U)).trace
        = ((Uᴴ * Matrix.single x x 1 * U) * O).trace := trace_mul_comm _ _
      _ = (Uᴴ * (Matrix.single x x 1 * (U * O))).trace := by
          simp only [Matrix.mul_assoc]
      _ = ((Matrix.single x x 1 * (U * O)) * Uᴴ).trace := trace_mul_comm _ _
      _ = (Matrix.single x x 1 * (U * O * Uᴴ)).trace := by
          simp only [Matrix.mul_assoc]
  rw [htr, trace_single_mul, one_smul]

private lemma hsInner_im_eq_zero_of_isHermitian {d : Type*} [Fintype d]
    {A B : Matrix d d ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (hsInner A B).im = 0 := by
  rw [hsInner_def, hA.eq]
  have hconj : (A * B)ᴴ.trace = (A * B).trace := by
    rw [conjTranspose_mul, hB.eq, hA.eq, trace_mul_comm]
  have h1 := congrArg Complex.im hconj
  rw [trace_conjTranspose, Complex.star_def, Complex.conj_im] at h1
  linarith

private lemma re_unitary_conj_diag_eq {d : Type*} [Fintype d]
    {O U : Matrix d d ℂ} (hO : O.IsHermitian) (x : d) :
    ((Complex.re ((U * O * Uᴴ) x x) : ℝ) : ℂ) = (U * O * Uᴴ) x x := by
  apply Complex.ext
  · rfl
  · simp only [Complex.ofReal_im]
    have hconj : (U * O * Uᴴ)ᴴ = U * O * Uᴴ := by
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hO.eq,
        Matrix.mul_assoc]
    have h1 := congrArg Complex.im (congrFun₂ hconj x x)
    simp only [conjTranspose_apply, Complex.star_def, Complex.conj_im] at h1
    linarith

private lemma noisyImpl_id_apply {d : Type*} [Fintype d] (U X : Matrix d d ℂ) :
    noisyImpl (LinearMap.id : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) U X = U * X * Uᴴ := by
  rw [noisyImpl_apply, LinearMap.id_apply]

private lemma isQuantumChannel_noisyImpl {d : Type*} [Fintype d] [DecidableEq d]
    {Λ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ} (hΛ : IsQuantumChannel Λ)
    {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) :
    IsQuantumChannel (noisyImpl Λ U) := by
  rw [noisyImpl_def]
  exact hΛ.comp (isQuantumChannel_unitaryChannel_of_mem_unitaryGroup hU)

private lemma isQuantumChannel_noisySeq {d : Type*} [Fintype d] [DecidableEq d]
    {Λ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ} (hΛ : IsQuantumChannel Λ)
    {S : Finset (Matrix d d ℂ)} (hS : ∀ U ∈ S, U ∈ unitaryGroup d ℂ) :
    ∀ {m : ℕ} (ks : Fin m → S),
      IsQuantumChannel (noisySeq Λ (fun i ↦ (ks i).1))
  | 0, _ => by rw [noisySeq_zero]; exact IsQuantumChannel.id
  | m + 1, ks => by
      rw [noisySeq_succ]
      exact (isQuantumChannel_noisyImpl hΛ (hS (ks (Fin.last m)).1 (ks (Fin.last m)).2)).comp
        (isQuantumChannel_noisySeq hΛ hS (fun i : Fin m ↦ ks i.castSucc))

private lemma cliffordFinset_nonempty {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (cliffordFinset ι).Nonempty := by
  rw [cliffordFinset_def]
  exact subgroupFinset_nonempty _ _

private lemma cnotDihedralFinset_nonempty {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (cnotDihedralFinset ι).Nonempty := by
  rw [cnotDihedralFinset_def]
  exact subgroupFinset_nonempty _ _

private lemma mem_unitaryGroup_of_mem_cliffordFinset {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ} (hU : U ∈ cliffordFinset ι) :
    U ∈ unitaryGroup (ι → ZMod 2) ℂ := by
  rw [cliffordFinset_def] at hU
  exact mem_unitaryGroup_of_mem_subgroupFinset hU

private lemma mem_unitaryGroup_of_mem_cnotDihedralFinset {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ} (hU : U ∈ cnotDihedralFinset ι) :
    U ∈ unitaryGroup (ι → ZMod 2) ℂ := by
  rw [cnotDihedralFinset_def] at hU
  exact mem_unitaryGroup_of_mem_subgroupFinset hU

private lemma seqProd_mem_cnotDihedralSubgroup {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∀ {m : ℕ} (ks : Fin m → cnotDihedralFinset ι),
      seqProd (fun i ↦ (ks i).1) ∈
        subgroupFinset (cnotDihedralGroup ι) cnotDihedralGroup_finite
  | 0, _ => by
      rw [seqProd_zero]
      exact (mem_subgroupFinset _ _ 1).2 ⟨1, (cnotDihedralGroup ι).one_mem, rfl⟩
  | m + 1, ks => by
      rw [seqProd_succ]
      have hlast : (ks (Fin.last m)).1 ∈
          subgroupFinset (cnotDihedralGroup ι) cnotDihedralGroup_finite := by
        rw [← cnotDihedralFinset_def]; exact (ks (Fin.last m)).2
      rcases (mem_subgroupFinset _ _ _).1 hlast with ⟨U, hU, hUeq⟩
      rcases (mem_subgroupFinset _ _ _).1
        (seqProd_mem_cnotDihedralSubgroup (fun i : Fin m ↦ ks i.castSucc)) with ⟨V, hV, hVeq⟩
      exact (mem_subgroupFinset _ _ _).2 ⟨U * V, (cnotDihedralGroup ι).mul_mem hU hV,
        by rw [← hUeq, ← hVeq]; rfl⟩

private lemma seqProd_cnotDihedral_mem_cliffordFinset {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (ks : Fin m → cnotDihedralFinset ι) :
    seqProd (fun i ↦ (ks i).1) ∈ cliffordFinset ι := by
  rw [cliffordFinset_def]
  rcases (mem_subgroupFinset _ _ _).1 (seqProd_mem_cnotDihedralSubgroup ks) with ⟨U, hU, hUeq⟩
  exact (mem_subgroupFinset _ _ _).2 ⟨U, cnotDihedralGroup_le_cliffordGroup hU, hUeq⟩

private lemma clifford_sum_mul_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ} (hK : K ∈ cliffordFinset ι)
    (f : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ → ℝ) :
    ∑ c ∈ cliffordFinset ι, f (K * c) = ∑ U ∈ cliffordFinset ι, f U := by
  have hKu : K ∈ unitaryGroup (ι → ZMod 2) ℂ := mem_unitaryGroup_of_mem_cliffordFinset hK
  have hK1 : K * Kᴴ = 1 := by
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hKu
  have hK2 : Kᴴ * K = 1 := by
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hKu
  rw [cliffordFinset_def] at hK ⊢
  rcases (mem_subgroupFinset _ _ K).1 hK with ⟨Ku, hKu', hKeq⟩
  refine Finset.sum_nbij (fun c ↦ K * c) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro c hc
    rcases (mem_subgroupFinset _ _ c).1 hc with ⟨C, hC, rfl⟩
    exact (mem_subgroupFinset _ _ _).2 ⟨Ku * C, (cliffordGroup ι).mul_mem hKu' hC,
      by rw [← hKeq]; rfl⟩
  · intro c₁ _ c₂ _ hEq
    have := congrArg (Kᴴ * ·) hEq
    simpa [← Matrix.mul_assoc, hK2] using this
  · intro U hU
    rcases (mem_subgroupFinset _ _ U).1 hU with ⟨Uu, hUu, rfl⟩
    refine ⟨Kᴴ * Uu.1, (mem_subgroupFinset _ _ _).2
      ⟨Ku⁻¹ * Uu, (cliffordGroup ι).mul_mem ((cliffordGroup ι).inv_mem hKu') hUu,
        by
          rw [← hKeq]
          change (Ku⁻¹ : unitaryGroup (ι → ZMod 2) ℂ).1 * Uu.1 =
            (Ku : unitaryGroup (ι → ZMod 2) ℂ).1ᴴ * Uu.1
          rw [coe_unitaryGroup_inv]⟩, ?_⟩
    simp [← Matrix.mul_assoc, hK1]

end Helpers

/-! ### 2. Theorem 1: Variance bound for the CNOT-dihedral shadow scheme -/

section CNOTDihedralVariance

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Single-shot filtered observable `(d + 1) Re ⟨⟨O | Π_adj Ad†(g_end) | x⟩⟩` of the
self-calibrating CNOT-dihedral shadow scheme (`RobustShadowPRLFinal.tex:1712, 2356`). -/
def cnotDihedralFilteredSample (O g_end : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)
    (x : ι → ZMod 2) : ℝ :=
  (((2 ^ Fintype.card ι : ℕ) : ℝ) + 1) *
    Complex.re (hsInner O (adjProj (ι → ZMod 2) (unitaryChannel g_endᴴ (Matrix.single x x 1))))

/-- Definitional expansion of `cnotDihedralFilteredSample`. -/
theorem cnotDihedralFilteredSample_def (O g_end : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)
    (x : ι → ZMod 2) :
    cnotDihedralFilteredSample O g_end x =
      (((2 ^ Fintype.card ι : ℕ) : ℝ) + 1) *
        Complex.re (hsInner O (adjProj (ι → ZMod 2)
          (unitaryChannel g_endᴴ (Matrix.single x x 1)))) := by rfl

/-- Expected value of `cnotDihedralFilteredSample` over random `c ∈ 𝒞`, `k_1,...,k_m ∈ 𝕂`,
and Born-rule outcome `x`. -/
def cnotDihedralFilteredMean (m : ℕ) (Λ : SuperOp ι)
    (O ρ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) : ℝ :=
  ((cliffordFinset ι).card : ℝ)⁻¹ * (((cnotDihedralFinset ι).card : ℝ) ^ m)⁻¹ *
    ∑ c ∈ cliffordFinset ι, ∑ ks : Fin m → cnotDihedralFinset ι, ∑ x : ι → ZMod 2,
      Complex.re ((noisySeq Λ (fun i ↦ (ks i).1) ∘ₗ noisyImpl Λ c) ρ x x) *
        cnotDihedralFilteredSample O (seqProd (fun i ↦ (ks i).1) * c) x

/-- Second moment of `cnotDihedralFilteredSample` over random `c ∈ 𝒞`, `k_1,...,k_m ∈ 𝕂`,
and Born-rule outcome `x` (`RobustShadowPRLFinal.tex:2356`). -/
def cnotDihedralFilteredSecondMoment (m : ℕ) (Λ : SuperOp ι)
    (O ρ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) : ℝ :=
  ((cliffordFinset ι).card : ℝ)⁻¹ * (((cnotDihedralFinset ι).card : ℝ) ^ m)⁻¹ *
    ∑ c ∈ cliffordFinset ι, ∑ ks : Fin m → cnotDihedralFinset ι, ∑ x : ι → ZMod 2,
      Complex.re ((noisySeq Λ (fun i ↦ (ks i).1) ∘ₗ noisyImpl Λ c) ρ x x) *
        (cnotDihedralFilteredSample O (seqProd (fun i ↦ (ks i).1) * c) x) ^ 2

/-- Variance `𝕍` of `cnotDihedralFilteredSample` at sequence length `m`
(`RobustShadowPRLFinal.tex:2348-2351`). -/
def cnotDihedralFilteredVariance (m : ℕ) (Λ : SuperOp ι)
    (O ρ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) : ℝ :=
  ((cliffordFinset ι).card : ℝ)⁻¹ * (((cnotDihedralFinset ι).card : ℝ) ^ m)⁻¹ *
    ∑ c ∈ cliffordFinset ι, ∑ ks : Fin m → cnotDihedralFinset ι, ∑ x : ι → ZMod 2,
      Complex.re ((noisySeq Λ (fun i ↦ (ks i).1) ∘ₗ noisyImpl Λ c) ρ x x) *
        (cnotDihedralFilteredSample O (seqProd (fun i ↦ (ks i).1) * c) x -
          cnotDihedralFilteredMean m Λ O ρ) ^ 2

private lemma cnotDihedralFilteredSample_of_traceless
    {O : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ}
    (hO : O.IsHermitian) (hO_tr : O.trace = 0)
    (g_end : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) (x : ι → ZMod 2) :
    cnotDihedralFilteredSample O g_end x =
      (((2 ^ Fintype.card ι : ℕ) : ℝ) + 1) * Complex.re ((g_end * O * g_endᴴ) x x) := by
  rw [cnotDihedralFilteredSample_def]
  have htr : hsInner O (adjProj (ι → ZMod 2) (unitaryChannel g_endᴴ (Matrix.single x x 1))) =
      hsInner O (unitaryChannel g_endᴴ (Matrix.single x x 1)) := by
    rw [hsInner_def, hsInner_def, adjProj_apply, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
      Matrix.trace_sub, Matrix.trace_smul, hO.eq, hO_tr, smul_zero, sub_zero]
  rw [htr, hsInner_herm_unitary_single hO g_end x]

private lemma cnotDihedral_secondMoment_le_three_trace_sq [Nonempty ι] (m : ℕ)
    {Λ : SuperOp ι} (hΛ : IsQuantumChannel Λ)
    {O ρ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ}
    (hO : O.IsHermitian) (hO_tr : O.trace = 0) (hρ : ρ.IsDensityMatrix) :
    cnotDihedralFilteredSecondMoment m Λ O ρ ≤ 3 * Complex.re (O * O).trace := by
  have hd : 2 ≤ Fintype.card (ι → ZMod 2) := by
    rw [Fintype.card_fun, ZMod.card]
    exact le_trans (by norm_num) (Nat.pow_le_pow_right (by omega) Fintype.card_pos)
  have hcard_eq : (Fintype.card (ι → ZMod 2) : ℝ) = ((2 ^ Fintype.card ι : ℕ) : ℝ) := by
    rw [Fintype.card_fun, ZMod.card]
  have hks_bound : ∀ ks : Fin m → cnotDihedralFinset ι,
      ((cliffordFinset ι).card : ℝ)⁻¹ * ∑ c ∈ cliffordFinset ι, ∑ x : ι → ZMod 2,
        Complex.re ((noisySeq Λ (fun i ↦ (ks i).1) ∘ₗ noisyImpl Λ c) ρ x x) *
          (cnotDihedralFilteredSample O (seqProd (fun i ↦ (ks i).1) * c) x) ^ 2 ≤
      3 * Complex.re (O * O).trace := by
    intro ks
    have hKc : seqProd (fun i ↦ (ks i).1) ∈ cliffordFinset ι :=
      seqProd_cnotDihedral_mem_cliffordFinset ks
    have hKu : seqProd (fun i ↦ (ks i).1) ∈ unitaryGroup (ι → ZMod 2) ℂ :=
      mem_unitaryGroup_of_mem_cliffordFinset hKc
    have hK1 : seqProd (fun i ↦ (ks i).1) * (seqProd (fun i ↦ (ks i).1))ᴴ = 1 := by
      simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hKu
    have hK2 : (seqProd (fun i ↦ (ks i).1))ᴴ * seqProd (fun i ↦ (ks i).1) = 1 := by
      simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hKu
    let Φ : SuperOp ι :=
      noisySeq Λ (fun i ↦ (ks i).1) ∘ₗ Λ ∘ₗ unitaryChannel (seqProd (fun i ↦ (ks i).1))ᴴ
    have hΦ : IsQuantumChannel Φ :=
      (isQuantumChannel_noisySeq hΛ
        (fun _ h ↦ mem_unitaryGroup_of_mem_cnotDihedralFinset h) ks).comp
        (hΛ.comp (isQuantumChannel_unitaryChannel (by rw [conjTranspose_conjTranspose, hK1])))
    have hterm_eq : ∀ U : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ,
        (∑ x : ι → ZMod 2,
          Complex.re ((noisySeq Λ (fun i ↦ (ks i).1) ∘ₗ
            noisyImpl Λ ((seqProd (fun i ↦ (ks i).1))ᴴ * U)) ρ x x) *
            (cnotDihedralFilteredSample O
              (seqProd (fun i ↦ (ks i).1) * ((seqProd (fun i ↦ (ks i).1))ᴴ * U)) x) ^ 2) =
        ∑ x : ι → ZMod 2,
          (((Fintype.card (ι → ZMod 2) : ℝ) + 1) * Complex.re ((U * O * Uᴴ) x x)) ^ 2 *
            Complex.re (adjointMap Φ (Matrix.single x x 1) * (U * ρ * Uᴴ)).trace := by
      intro U
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hKU : seqProd (fun i ↦ (ks i).1) * ((seqProd (fun i ↦ (ks i).1))ᴴ * U) = U := by
        rw [← Matrix.mul_assoc, hK1, Matrix.one_mul]
      have hmat : (noisySeq Λ (fun i ↦ (ks i).1) ∘ₗ
            noisyImpl Λ ((seqProd (fun i ↦ (ks i).1))ᴴ * U)) ρ = Φ (U * ρ * Uᴴ) := by
        simp only [Φ, LinearMap.comp_apply, noisyImpl_apply, unitaryChannel_apply,
          conjTranspose_conjTranspose, conjTranspose_mul, Matrix.mul_assoc]
      rw [hKU, cnotDihedralFilteredSample_of_traceless hO hO_tr U x, hcard_eq,
        congrArg (fun M : Matrix _ _ ℂ ↦ Complex.re (M x x)) hmat,
        born_prob_eq_re_trace_adjoint Φ (U * ρ * Uᴴ) x, mul_comm]
    have hbij :
        ∑ c ∈ cliffordFinset ι, ∑ x : ι → ZMod 2,
          Complex.re ((noisySeq Λ (fun i ↦ (ks i).1) ∘ₗ noisyImpl Λ c) ρ x x) *
            (cnotDihedralFilteredSample O (seqProd (fun i ↦ (ks i).1) * c) x) ^ 2 =
        ∑ U ∈ cliffordFinset ι, ∑ x : ι → ZMod 2,
          (((Fintype.card (ι → ZMod 2) : ℝ) + 1) * Complex.re ((U * O * Uᴴ) x x)) ^ 2 *
            Complex.re (adjointMap Φ (Matrix.single x x 1) * (U * ρ * Uᴴ)).trace := by
      have hK_inv : (seqProd (fun i ↦ (ks i).1))ᴴ ∈ cliffordFinset ι := by
        have hKu_mem : (seqProd (fun i ↦ (ks i).1))ᴴ ∈ unitaryGroup (ι → ZMod 2) ℂ :=
          Unitary.star_mem hKu
        rw [cliffordFinset_def] at hKc ⊢
        rcases (mem_subgroupFinset _ _ _).1 hKc with ⟨Ku', hKu'', hKeq⟩
        exact (mem_subgroupFinset _ _ _).2 ⟨Ku'⁻¹, (cliffordGroup ι).inv_mem hKu'',
          by rw [coe_unitaryGroup_inv, hKeq]⟩
      rw [← clifford_sum_mul_left hK_inv
        (fun c ↦ ∑ x : ι → ZMod 2,
          Complex.re ((noisySeq Λ (fun i ↦ (ks i).1) ∘ₗ noisyImpl Λ c) ρ x x) *
            (cnotDihedralFilteredSample O (seqProd (fun i ↦ (ks i).1) * c) x) ^ 2)]
      exact Finset.sum_congr rfl fun U _ ↦ hterm_eq U
    rw [hbij]
    exact shadow_second_moment_le_three_trace_sq hd (isUnitaryDesign_three_cliffordFinset ι)
      hO hO_tr hρ (fun x ↦ adjointMap Φ (Matrix.single x x 1))
      (adjointMap_single_posSemidef hΦ) (sum_adjointMap_single hΦ.isTracePreservingMap)
  have hcardK : (0 : ℝ) < ((cnotDihedralFinset ι).card : ℝ) ^ m := by
    have hpos : 0 < (cnotDihedralFinset ι).card :=
      Finset.Nonempty.card_pos cnotDihedralFinset_nonempty
    positivity
  rw [cnotDihedralFilteredSecondMoment, mul_comm ((cliffordFinset ι).card : ℝ)⁻¹, mul_assoc,
    Finset.sum_comm, Finset.mul_sum]
  calc (((cnotDihedralFinset ι).card : ℝ) ^ m)⁻¹ *
        ∑ ks : Fin m → cnotDihedralFinset ι,
          (((cliffordFinset ι).card : ℝ)⁻¹ * ∑ c ∈ cliffordFinset ι, ∑ x : ι → ZMod 2,
            Complex.re ((noisySeq Λ (fun i ↦ (ks i).1) ∘ₗ noisyImpl Λ c) ρ x x) *
              (cnotDihedralFilteredSample O (seqProd (fun i ↦ (ks i).1) * c) x) ^ 2)
      ≤ (((cnotDihedralFinset ι).card : ℝ) ^ m)⁻¹ *
          ∑ _ks : Fin m → cnotDihedralFinset ι, (3 * Complex.re (O * O).trace) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ks _ ↦ hks_bound ks)
          (inv_nonneg.2 hcardK.le)
    _ = 3 * Complex.re (O * O).trace := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_coe, nsmul_eq_mul, Nat.cast_pow, inv_mul_cancel_left₀ hcardK.ne']

/-- **Theorem 1** (`app:variance_dihedral`, `RobustShadowPRLFinal.tex:2348-2366`):
for any traceless Hermitian observable `O`, density matrix `ρ`, quantum channel `Λ`, and
sequence length `m`, the variance of the CNOT-dihedral shadow scheme is bounded by
`3 Re Tr(O²)` (independent of qubit count `n` and sequence length `m`). -/
theorem theorem_cnotDihedral_variance [Nonempty ι] (m : ℕ)
    {Λ : SuperOp ι} (hΛ : IsQuantumChannel Λ)
    {O ρ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ}
    (hO : O.IsHermitian) (hO_tr : O.trace = 0) (hρ : ρ.IsDensityMatrix) :
    cnotDihedralFilteredVariance m Λ O ρ ≤ 3 * Complex.re (O * O).trace := by
  let w : ℝ := ((cliffordFinset ι).card : ℝ)⁻¹ * (((cnotDihedralFinset ι).card : ℝ) ^ m)⁻¹
  have hw_sum : w * ∑ c ∈ cliffordFinset ι, ∑ ks : Fin m → cnotDihedralFinset ι,
      ∑ x : ι → ZMod 2, Complex.re
        ((noisySeq Λ (fun i ↦ (ks i).1) ∘ₗ noisyImpl Λ c) ρ x x) = 1 := by
    have hcardC : (0 : ℝ) < (cliffordFinset ι).card :=
      Nat.cast_pos.2 (Finset.Nonempty.card_pos cliffordFinset_nonempty)
    have hcardK : (0 : ℝ) < ((cnotDihedralFinset ι).card : ℝ) ^ m := by
      have hpos : 0 < (cnotDihedralFinset ι).card :=
        Finset.Nonempty.card_pos cnotDihedralFinset_nonempty
      positivity
    have hinner : ∀ c ∈ cliffordFinset ι, ∀ ks : Fin m → cnotDihedralFinset ι,
        (∑ x : ι → ZMod 2, Complex.re
          ((noisySeq Λ (fun i ↦ (ks i).1) ∘ₗ noisyImpl Λ c) ρ x x)) = 1 := by
      intro c hc ks
      have hch : IsQuantumChannel (noisySeq Λ (fun i ↦ (ks i).1) ∘ₗ noisyImpl Λ c) :=
        (isQuantumChannel_noisySeq hΛ
          (fun _ h ↦ mem_unitaryGroup_of_mem_cnotDihedralFinset h) ks).comp
          (isQuantumChannel_noisyImpl hΛ (mem_unitaryGroup_of_mem_cliffordFinset hc))
      exact sum_born_prob hch.isTracePreservingMap hρ
    rw [Finset.sum_congr rfl fun c hc ↦ Finset.sum_congr rfl fun ks _ ↦ hinner c hc ks]
    simp only [w, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_coe, nsmul_eq_mul, mul_one, Nat.cast_pow]
    field_simp [hcardC.ne', hcardK.ne']
  set μ := cnotDihedralFilteredMean m Λ O ρ
  have hvar_eq : cnotDihedralFilteredVariance m Λ O ρ =
      cnotDihedralFilteredSecondMoment m Λ O ρ - μ ^ 2 := by
    have h1 : ∀ (c : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)
        (ks : Fin m → cnotDihedralFinset ι) (x : ι → ZMod 2),
        Complex.re ((noisySeq Λ (fun i ↦ (ks i).1) ∘ₗ noisyImpl Λ c) ρ x x) *
          (cnotDihedralFilteredSample O (seqProd (fun i ↦ (ks i).1) * c) x - μ) ^ 2 =
        Complex.re ((noisySeq Λ (fun i ↦ (ks i).1) ∘ₗ noisyImpl Λ c) ρ x x) *
            (cnotDihedralFilteredSample O (seqProd (fun i ↦ (ks i).1) * c) x) ^ 2 -
          2 * μ * (Complex.re ((noisySeq Λ (fun i ↦ (ks i).1) ∘ₗ noisyImpl Λ c) ρ x x) *
            cnotDihedralFilteredSample O (seqProd (fun i ↦ (ks i).1) * c) x) +
          μ ^ 2 * Complex.re ((noisySeq Λ (fun i ↦ (ks i).1) ∘ₗ noisyImpl Λ c) ρ x x) :=
      fun c ks x ↦ by ring
    have hsum1 : ∑ c ∈ cliffordFinset ι, ∑ ks : Fin m → cnotDihedralFinset ι,
        ∑ x : ι → ZMod 2,
          Complex.re ((noisySeq Λ (fun i ↦ (ks i).1) ∘ₗ noisyImpl Λ c) ρ x x) *
            (cnotDihedralFilteredSample O (seqProd (fun i ↦ (ks i).1) * c) x - μ) ^ 2 =
        (∑ c ∈ cliffordFinset ι, ∑ ks : Fin m → cnotDihedralFinset ι, ∑ x : ι → ZMod 2,
          Complex.re ((noisySeq Λ (fun i ↦ (ks i).1) ∘ₗ noisyImpl Λ c) ρ x x) *
            (cnotDihedralFilteredSample O (seqProd (fun i ↦ (ks i).1) * c) x) ^ 2) -
        2 * μ * (∑ c ∈ cliffordFinset ι, ∑ ks : Fin m → cnotDihedralFinset ι, ∑ x : ι → ZMod 2,
          Complex.re ((noisySeq Λ (fun i ↦ (ks i).1) ∘ₗ noisyImpl Λ c) ρ x x) *
            cnotDihedralFilteredSample O (seqProd (fun i ↦ (ks i).1) * c) x) +
        μ ^ 2 * (∑ c ∈ cliffordFinset ι, ∑ ks : Fin m → cnotDihedralFinset ι, ∑ x : ι → ZMod 2,
          Complex.re ((noisySeq Λ (fun i ↦ (ks i).1) ∘ₗ noisyImpl Λ c) ρ x x)) := by
      rw [Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun ks _ ↦
        Finset.sum_congr rfl fun x _ ↦ h1 c ks x]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hmean_def : w * ∑ c ∈ cliffordFinset ι, ∑ ks : Fin m → cnotDihedralFinset ι,
        ∑ x : ι → ZMod 2, Complex.re ((noisySeq Λ (fun i ↦ (ks i).1) ∘ₗ noisyImpl Λ c) ρ x x) *
          cnotDihedralFilteredSample O (seqProd (fun i ↦ (ks i).1) * c) x = μ := rfl
    have hvar_def : cnotDihedralFilteredVariance m Λ O ρ =
        w * ∑ c ∈ cliffordFinset ι, ∑ ks : Fin m → cnotDihedralFinset ι, ∑ x : ι → ZMod 2,
          Complex.re ((noisySeq Λ (fun i ↦ (ks i).1) ∘ₗ noisyImpl Λ c) ρ x x) *
            (cnotDihedralFilteredSample O (seqProd (fun i ↦ (ks i).1) * c) x - μ) ^ 2 := rfl
    have hsec_def : cnotDihedralFilteredSecondMoment m Λ O ρ =
        w * ∑ c ∈ cliffordFinset ι, ∑ ks : Fin m → cnotDihedralFinset ι, ∑ x : ι → ZMod 2,
          Complex.re ((noisySeq Λ (fun i ↦ (ks i).1) ∘ₗ noisyImpl Λ c) ρ x x) *
            (cnotDihedralFilteredSample O (seqProd (fun i ↦ (ks i).1) * c) x) ^ 2 := rfl
    have hlin_alg : ∀ (a b c : ℝ),
        w * (a - 2 * μ * b + μ ^ 2 * c) = w * a - 2 * μ * (w * b) + μ ^ 2 * (w * c) :=
      fun _ _ _ ↦ by ring
    rw [hvar_def, hsec_def, hsum1, hlin_alg, hmean_def, hw_sum]
    ring
  rw [hvar_eq]
  linarith [sq_nonneg μ, cnotDihedral_secondMoment_le_three_trace_sq m hΛ hO hO_tr hρ]

/-- Single-shot calibrated circuit shadow observable `Re ⟨⟨O | ρ̂_{m+1}(g_end, x)⟩⟩`
(`RobustShadowPRLFinal.tex:2339`). -/
def calibratedCircuitShadowSample (m : ℕ) (Λ : SuperOp ι)
    (O g_end : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) (x : ι → ZMod 2) : ℝ :=
  Complex.re (hsInner O (calibratedCircuitShadow m Λ g_end x))

/-- Expected value of `calibratedCircuitShadowSample`. -/
def calibratedCircuitShadowMean (m : ℕ) (Λ : SuperOp ι)
    (O ρ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) : ℝ :=
  ((cliffordFinset ι).card : ℝ)⁻¹ * (((cnotDihedralFinset ι).card : ℝ) ^ m)⁻¹ *
    ∑ c ∈ cliffordFinset ι, ∑ ks : Fin m → cnotDihedralFinset ι, ∑ x : ι → ZMod 2,
      Complex.re ((noisySeq Λ (fun i ↦ (ks i).1) ∘ₗ noisyImpl Λ c) ρ x x) *
        calibratedCircuitShadowSample m Λ O (seqProd (fun i ↦ (ks i).1) * c) x

/-- Variance of the calibrated single-shot circuit shadow estimator `ρ̂_{m+1}`
(`RobustShadowPRLFinal.tex:2339`). -/
def calibratedCircuitShadowVariance (m : ℕ) (Λ : SuperOp ι)
    (O ρ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) : ℝ :=
  ((cliffordFinset ι).card : ℝ)⁻¹ * (((cnotDihedralFinset ι).card : ℝ) ^ m)⁻¹ *
    ∑ c ∈ cliffordFinset ι, ∑ ks : Fin m → cnotDihedralFinset ι, ∑ x : ι → ZMod 2,
      Complex.re ((noisySeq Λ (fun i ↦ (ks i).1) ∘ₗ noisyImpl Λ c) ρ x x) *
        (calibratedCircuitShadowSample m Λ O (seqProd (fun i ↦ (ks i).1) * c) x -
          calibratedCircuitShadowMean m Λ O ρ) ^ 2

/-- Rescaled variance bound for the calibrated CNOT-dihedral circuit shadow estimator
`ρ̂_{m+1}` when `λ_Z(Λ) ≠ 0`:
`Var[⟨⟨O | ρ̂_{m+1}⟩⟩] ≤ (3 / λ_Z(Λ)^{2(m+1)}) Re Tr(O²)`. -/
theorem calibratedCircuitShadowVariance_le [Nonempty ι] (m : ℕ)
    {Λ : SuperOp ι} (hΛ : IsQuantumChannel Λ)
    {O ρ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ}
    (hO : O.IsHermitian) (hO_tr : O.trace = 0) (hρ : ρ.IsDensityMatrix) :
    calibratedCircuitShadowVariance m Λ O ρ ≤
      (3 / (lambdaZ Λ).re ^ (2 * (m + 1))) * Complex.re (O * O).trace := by
  have hZ_real : lambdaZ Λ = ((lambdaZ Λ).re : ℂ) :=
    Complex.ext rfl (by simp [lambdaZ_im_eq_zero hΛ])
  set scale : ℝ := ((lambdaZ Λ).re ^ (m + 1))⁻¹
  have hsample : ∀ g_end : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ, ∀ x : ι → ZMod 2,
      calibratedCircuitShadowSample m Λ O g_end x =
        scale * cnotDihedralFilteredSample O g_end x := by
    intro g_end x
    rw [calibratedCircuitShadowSample, calibratedCircuitShadow_def, calibratedFrameOpInv_def,
      cnotDihedralFilteredSample_def]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, hsInner_add_right, hsInner_smul_right]
    have htriv : hsInner O (trivProj (ι → ZMod 2)
        (unitaryChannel g_endᴴ (Matrix.single x x 1))) = 0 := by
      rw [hsInner_def, trivProj_apply, Matrix.mul_smul, Matrix.mul_one, trace_smul, hO.eq, hO_tr,
        smul_zero]
    rw [htriv, zero_add]
    let r : ℝ := (((2 ^ Fintype.card ι : ℕ) : ℝ) + 1) / (lambdaZ Λ).re ^ (m + 1)
    have hr : ((((2 ^ Fintype.card ι : ℕ) : ℂ) + 1) / (lambdaZ Λ) ^ (m + 1)) = (r : ℂ) := by
      conv_lhs => rw [hZ_real]
      dsimp [r]; push_cast; rfl
    rw [hr, Complex.re_ofReal_mul]
    dsimp [r, scale]; ring
  have hmean : calibratedCircuitShadowMean m Λ O ρ =
      scale * cnotDihedralFilteredMean m Λ O ρ := by
    rw [calibratedCircuitShadowMean, cnotDihedralFilteredMean]
    have hsum :
        (∑ c ∈ cliffordFinset ι, ∑ ks : Fin m → cnotDihedralFinset ι, ∑ x : ι → ZMod 2,
          Complex.re ((noisySeq Λ (fun i ↦ (ks i).1) ∘ₗ noisyImpl Λ c) ρ x x) *
            calibratedCircuitShadowSample m Λ O (seqProd (fun i ↦ (ks i).1) * c) x) =
        scale * ∑ c ∈ cliffordFinset ι, ∑ ks : Fin m → cnotDihedralFinset ι, ∑ x : ι → ZMod 2,
          Complex.re ((noisySeq Λ (fun i ↦ (ks i).1) ∘ₗ noisyImpl Λ c) ρ x x) *
            cnotDihedralFilteredSample O (seqProd (fun i ↦ (ks i).1) * c) x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ks _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [hsample]; ring
    rw [hsum]; ring
  have hvar : calibratedCircuitShadowVariance m Λ O ρ =
      scale ^ 2 * cnotDihedralFilteredVariance m Λ O ρ := by
    rw [calibratedCircuitShadowVariance, cnotDihedralFilteredVariance]
    have hsum :
        (∑ c ∈ cliffordFinset ι, ∑ ks : Fin m → cnotDihedralFinset ι, ∑ x : ι → ZMod 2,
          Complex.re ((noisySeq Λ (fun i ↦ (ks i).1) ∘ₗ noisyImpl Λ c) ρ x x) *
            (calibratedCircuitShadowSample m Λ O (seqProd (fun i ↦ (ks i).1) * c) x -
              calibratedCircuitShadowMean m Λ O ρ) ^ 2) =
        scale ^ 2 * ∑ c ∈ cliffordFinset ι, ∑ ks : Fin m → cnotDihedralFinset ι,
          ∑ x : ι → ZMod 2,
            Complex.re ((noisySeq Λ (fun i ↦ (ks i).1) ∘ₗ noisyImpl Λ c) ρ x x) *
              (cnotDihedralFilteredSample O (seqProd (fun i ↦ (ks i).1) * c) x -
                cnotDihedralFilteredMean m Λ O ρ) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ks _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [hsample, hmean]; ring
    rw [hsum]; ring
  have hpow2 : scale ^ 2 = ((lambdaZ Λ).re ^ (2 * (m + 1)))⁻¹ := by
    dsimp [scale]
    rw [inv_pow, ← pow_mul, mul_comm (m + 1) 2]
  calc calibratedCircuitShadowVariance m Λ O ρ
      = scale ^ 2 * cnotDihedralFilteredVariance m Λ O ρ := hvar
    _ ≤ scale ^ 2 * (3 * Complex.re (O * O).trace) :=
        mul_le_mul_of_nonneg_left (theorem_cnotDihedral_variance m hΛ hO hO_tr hρ) (sq_nonneg scale)
    _ = (3 / (lambdaZ Λ).re ^ (2 * (m + 1))) * Complex.re (O * O).trace := by
        rw [hpow2]; ring

end CNOTDihedralVariance

/-! ### 3. Theorem 2: Variance bound for the global Clifford shadow scheme -/

section GlobalCliffordVariance

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Single-round global Clifford calibrated shadow observable
`ξ̂(O, ρ, g, b) = Re ⟨⟨O | ℳ̂_adj⁻¹ Ad†(g) | b⟩⟩` (`RobustShadowPRLFinal.tex:2375`). -/
def globalCliffordSample (Λ : SuperOp ι)
    (O g : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) (b : ι → ZMod 2) : ℝ :=
  Complex.re (hsInner O
    (calibratedFrameOpInv (ι := ι) (lambdaAdj Λ) (unitaryChannel gᴴ (Matrix.single b b 1))))

/-- Definitional expansion of `globalCliffordSample`. -/
theorem globalCliffordSample_def (Λ : SuperOp ι)
    (O g : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) (b : ι → ZMod 2) :
    globalCliffordSample Λ O g b =
      Complex.re (hsInner O (calibratedFrameOpInv (ι := ι) (lambdaAdj Λ)
        (unitaryChannel gᴴ (Matrix.single b b 1)))) := by rfl

/-- Expected value `𝔼[ξ̂]` of the single-round global Clifford shadow observable. -/
def globalCliffordMean (Λ : SuperOp ι)
    (O ρ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) : ℝ :=
  ((cliffordFinset ι).card : ℝ)⁻¹ *
    ∑ U ∈ cliffordFinset ι, ∑ b : ι → ZMod 2,
      Complex.re ((noisyImpl Λ U ρ) b b) * globalCliffordSample Λ O U b

/-- Variance `Var[ξ̂]` of the single-round global Clifford shadow observable
(`RobustShadowPRLFinal.tex:2377`). -/
def globalCliffordVariance (Λ : SuperOp ι)
    (O ρ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) : ℝ :=
  ((cliffordFinset ι).card : ℝ)⁻¹ *
    ∑ U ∈ cliffordFinset ι, ∑ b : ι → ZMod 2,
      Complex.re ((noisyImpl Λ U ρ) b b) *
        (globalCliffordSample Λ O U b - globalCliffordMean Λ O ρ) ^ 2

private lemma adjProj_isHermitian {d : Type*} [Fintype d] [DecidableEq d]
    {O : Matrix d d ℂ} (hO : O.IsHermitian) : (adjProj d O).IsHermitian := by
  have him : O.trace.im = 0 := by
    have h1 := congrArg Complex.im (congrArg Matrix.trace hO.eq)
    rw [trace_conjTranspose, Complex.star_def, Complex.conj_im] at h1
    linarith
  have htr : O.trace = (O.trace.re : ℂ) := Complex.ext rfl (by simp [him])
  rw [adjProj_apply, htr, Matrix.IsHermitian, conjTranspose_sub, conjTranspose_smul,
    conjTranspose_one, hO.eq, Complex.star_def, map_div₀, Complex.conj_ofReal,
    Complex.conj_natCast]

private lemma adjProj_trace_eq_zero {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (O : Matrix d d ℂ) : (adjProj d O).trace = 0 := by
  rw [adjProj_apply, trace_sub, trace_smul, trace_one, smul_eq_mul,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), sub_self]

private lemma globalCliffordSample_eq_shift {Λ : SuperOp ι}
    (hΛ : IsQuantumChannel Λ) {O U : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ}
    (hO : O.IsHermitian) (hU : U ∈ unitaryGroup (ι → ZMod 2) ℂ) (b : ι → ZMod 2) :
    globalCliffordSample Λ O U b =
      Complex.re O.trace / ((2 ^ Fintype.card ι : ℕ) : ℝ) +
        ((((2 ^ Fintype.card ι : ℕ) : ℝ) + 1) / (lambdaAdj Λ).re) *
          Complex.re ((U * adjProj (ι → ZMod 2) O * Uᴴ) b b) := by
  have hlam_real : lambdaAdj Λ = ((lambdaAdj Λ).re : ℂ) :=
    Complex.ext rfl (by simp [lambdaAdj_im_eq_zero hΛ])
  have hU1 : U * Uᴴ = 1 := by
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  have hX_tr : (unitaryChannel Uᴴ (Matrix.single b b 1)).trace = 1 := by
    rw [unitaryChannel_apply, conjTranspose_conjTranspose, trace_mul_comm, ← Matrix.mul_assoc,
      hU1, Matrix.one_mul, Matrix.trace_single_eq_same]
  have htriv : hsInner O (trivProj (ι → ZMod 2) (unitaryChannel Uᴴ (Matrix.single b b 1))) =
      O.trace / (((2 ^ Fintype.card ι : ℕ) : ℂ)) := by
    rw [hsInner_def, trivProj_apply, hX_tr, Matrix.mul_smul, Matrix.mul_one, trace_smul, hO.eq,
      Fintype.card_fun, ZMod.card, smul_eq_mul]
    ring
  have hadj : hsInner O (adjProj (ι → ZMod 2) (unitaryChannel Uᴴ (Matrix.single b b 1))) =
      (U * adjProj (ι → ZMod 2) O * Uᴴ) b b := by
    calc hsInner O (adjProj (ι → ZMod 2) (unitaryChannel Uᴴ (Matrix.single b b 1)))
        = (O * adjProj (ι → ZMod 2) (unitaryChannel Uᴴ (Matrix.single b b 1))).trace := by
            rw [hsInner_def, hO.eq]
      _ = (adjProj (ι → ZMod 2) O * unitaryChannel Uᴴ (Matrix.single b b 1)).trace :=
            trace_mul_adjProj O _
      _ = hsInner (adjProj (ι → ZMod 2) O) (unitaryChannel Uᴴ (Matrix.single b b 1)) := by
            rw [hsInner_def, (adjProj_isHermitian hO).eq]
      _ = (U * adjProj (ι → ZMod 2) O * Uᴴ) b b :=
            hsInner_herm_unitary_single (adjProj_isHermitian hO) U b
  rw [globalCliffordSample_def, calibratedFrameOpInv_def]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, hsInner_add_right, hsInner_smul_right]
  rw [htriv, hadj]
  have h1 : Complex.re (O.trace / (((2 ^ Fintype.card ι : ℕ) : ℂ))) =
      Complex.re O.trace / ((2 ^ Fintype.card ι : ℕ) : ℝ) := by
    have hd : (((2 ^ Fintype.card ι : ℕ) : ℂ)) = ((((2 ^ Fintype.card ι : ℕ) : ℝ)) : ℂ) := by
      push_cast; rfl
    rw [hd, div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.re_ofReal_mul, div_eq_inv_mul]
  let r : ℝ := (((2 ^ Fintype.card ι : ℕ) : ℝ) + 1) / (lambdaAdj Λ).re
  have hr : ((((2 ^ Fintype.card ι : ℕ) : ℂ) + 1) / ((lambdaAdj Λ).re : ℂ)) = (r : ℂ) := by
    dsimp [r]; push_cast; rfl
  have h2 : Complex.re (((((2 ^ Fintype.card ι : ℕ) : ℂ) + 1) / lambdaAdj Λ) *
        (U * adjProj (ι → ZMod 2) O * Uᴴ) b b) =
      r * Complex.re ((U * adjProj (ι → ZMod 2) O * Uᴴ) b b) := by
    conv_lhs => rw [hlam_real, hr]
    exact Complex.re_ofReal_mul r _
  rw [Complex.add_re, h1, h2]

private lemma globalClifford_prob_sum {Λ : SuperOp ι} (hΛ : IsQuantumChannel Λ)
    {ρ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ} (hρ : ρ.IsDensityMatrix) :
    ∑ U ∈ cliffordFinset ι, ∑ b : ι → ZMod 2,
      ((cliffordFinset ι).card : ℝ)⁻¹ * Complex.re ((noisyImpl Λ U ρ) b b) = 1 := by
  have hcard : (0 : ℝ) < (cliffordFinset ι).card :=
    Nat.cast_pos.2 (Finset.Nonempty.card_pos cliffordFinset_nonempty)
  have hinner : ∀ U ∈ cliffordFinset ι,
      (∑ b : ι → ZMod 2, ((cliffordFinset ι).card : ℝ)⁻¹ *
        Complex.re ((noisyImpl Λ U ρ) b b)) = ((cliffordFinset ι).card : ℝ)⁻¹ := by
    intro U hU
    rw [← Finset.mul_sum,
      sum_born_prob (isQuantumChannel_noisyImpl hΛ
        (mem_unitaryGroup_of_mem_cliffordFinset hU)).isTracePreservingMap hρ, mul_one]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard.ne']

/-- **Theorem 2 (sharp repair for all `n ≥ 1`)**
(`app:variance`, `RobustShadowPRLFinal.tex:2374-2458`): for any `n ≥ 1` (`[Nonempty ι]`),
quantum channel `Λ` with `λ_adj(Λ) ≠ 0`, Hermitian observable `O`, and density matrix `ρ`,
`Var[ξ̂] ≤ (3 / λ_adj(Λ)²) Re Tr(Π_adj(O)²)`. -/
theorem theorem_globalClifford_variance_sharp [Nonempty ι]
    {Λ : SuperOp ι} (hΛ : IsQuantumChannel Λ)
    {O ρ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ} (hO : O.IsHermitian) (hρ : ρ.IsDensityMatrix) :
    globalCliffordVariance Λ O ρ ≤
      (3 / (lambdaAdj Λ).re ^ 2) *
        Complex.re (adjProj (ι → ZMod 2) O * adjProj (ι → ZMod 2) O).trace := by
  have hd : 2 ≤ Fintype.card (ι → ZMod 2) := by
    rw [Fintype.card_fun, ZMod.card]
    exact le_trans (by norm_num) (Nat.pow_le_pow_right (by omega) Fintype.card_pos)
  have hcard_eq : (Fintype.card (ι → ZMod 2) : ℝ) = ((2 ^ Fintype.card ι : ℕ) : ℝ) := by
    rw [Fintype.card_fun, ZMod.card]
  let w : ℝ := ((cliffordFinset ι).card : ℝ)⁻¹
  let c₀ : ℝ := Complex.re O.trace / ((2 ^ Fintype.card ι : ℕ) : ℝ)
  have hw_sum : w * ∑ U ∈ cliffordFinset ι, ∑ b : ι → ZMod 2,
      Complex.re ((noisyImpl Λ U ρ) b b) = 1 := by
    have hps := globalClifford_prob_sum hΛ hρ
    simp_rw [← Finset.mul_sum] at hps
    exact hps
  have hvar_le_shift : globalCliffordVariance Λ O ρ ≤
      w * ∑ U ∈ cliffordFinset ι, ∑ b : ι → ZMod 2,
        Complex.re ((noisyImpl Λ U ρ) b b) * (globalCliffordSample Λ O U b - c₀) ^ 2 := by
    set μ := globalCliffordMean Λ O ρ
    have h1 : ∀ U b,
        Complex.re ((noisyImpl Λ U ρ) b b) * (globalCliffordSample Λ O U b - c₀) ^ 2 =
        Complex.re ((noisyImpl Λ U ρ) b b) * (globalCliffordSample Λ O U b - μ) ^ 2 +
          2 * (μ - c₀) * (Complex.re ((noisyImpl Λ U ρ) b b) *
            (globalCliffordSample Λ O U b - μ)) +
          (μ - c₀) ^ 2 * Complex.re ((noisyImpl Λ U ρ) b b) := fun U b ↦ by ring
    have horth : ∑ U ∈ cliffordFinset ι, ∑ b : ι → ZMod 2,
        Complex.re ((noisyImpl Λ U ρ) b b) * (globalCliffordSample Λ O U b - μ) = 0 := by
      have h2 : ∀ U b,
          Complex.re ((noisyImpl Λ U ρ) b b) * (globalCliffordSample Λ O U b - μ) =
          Complex.re ((noisyImpl Λ U ρ) b b) * globalCliffordSample Λ O U b -
            μ * Complex.re ((noisyImpl Λ U ρ) b b) := fun U b ↦ by ring
      have hmean_eq : w * ∑ U ∈ cliffordFinset ι, ∑ b : ι → ZMod 2,
          Complex.re ((noisyImpl Λ U ρ) b b) * globalCliffordSample Λ O U b = μ := rfl
      rw [Finset.sum_congr rfl fun U _ ↦ Finset.sum_congr rfl fun b _ ↦ h2 U b]
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hw0 : w ≠ 0 := by
        have hpos : (0 : ℝ) < (cliffordFinset ι).card :=
          Nat.cast_pos.2 (Finset.Nonempty.card_pos cliffordFinset_nonempty)
        exact inv_ne_zero hpos.ne'
      apply mul_left_cancel₀ hw0
      rw [mul_zero, mul_sub, hmean_eq]
      calc μ - w * (μ * ∑ U ∈ cliffordFinset ι, ∑ b : ι → ZMod 2,
            Complex.re ((noisyImpl Λ U ρ) b b))
          = μ - μ * (w * ∑ U ∈ cliffordFinset ι, ∑ b : ι → ZMod 2,
            Complex.re ((noisyImpl Λ U ρ) b b)) := by ring
        _ = μ - μ * 1 := by rw [hw_sum]
        _ = 0 := by ring
    have hvar_def : w * ∑ U ∈ cliffordFinset ι, ∑ b : ι → ZMod 2,
        Complex.re ((noisyImpl Λ U ρ) b b) * (globalCliffordSample Λ O U b - μ) ^ 2 =
        globalCliffordVariance Λ O ρ := rfl
    have hexp : w * ∑ U ∈ cliffordFinset ι, ∑ b : ι → ZMod 2,
        Complex.re ((noisyImpl Λ U ρ) b b) * (globalCliffordSample Λ O U b - c₀) ^ 2 =
        globalCliffordVariance Λ O ρ + (μ - c₀) ^ 2 := by
      rw [Finset.sum_congr rfl fun U _ ↦ Finset.sum_congr rfl fun b _ ↦ h1 U b]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [horth, mul_add, mul_add]
      calc w * ∑ U ∈ cliffordFinset ι, ∑ b : ι → ZMod 2,
              Complex.re ((noisyImpl Λ U ρ) b b) * (globalCliffordSample Λ O U b - μ) ^ 2 +
            w * (2 * (μ - c₀) * 0) +
            w * ((μ - c₀) ^ 2 * ∑ U ∈ cliffordFinset ι, ∑ b : ι → ZMod 2,
              Complex.re ((noisyImpl Λ U ρ) b b))
          = globalCliffordVariance Λ O ρ + (μ - c₀) ^ 2 * (w * ∑ U ∈ cliffordFinset ι,
              ∑ b : ι → ZMod 2, Complex.re ((noisyImpl Λ U ρ) b b)) := by
            rw [hvar_def]; ring
        _ = globalCliffordVariance Λ O ρ + (μ - c₀) ^ 2 * 1 := by rw [hw_sum]
        _ = globalCliffordVariance Λ O ρ + (μ - c₀) ^ 2 := by ring
    linarith [sq_nonneg (μ - c₀)]
  set O₀ := adjProj (ι → ZMod 2) O
  have hshift_sum : w * ∑ U ∈ cliffordFinset ι, ∑ b : ι → ZMod 2,
      Complex.re ((noisyImpl Λ U ρ) b b) * (globalCliffordSample Λ O U b - c₀) ^ 2 =
      ((lambdaAdj Λ).re ^ 2)⁻¹ *
        (((cliffordFinset ι).card : ℝ)⁻¹ * ∑ U ∈ cliffordFinset ι, ∑ b : ι → ZMod 2,
          (((Fintype.card (ι → ZMod 2) : ℝ) + 1) * Complex.re ((U * O₀ * Uᴴ) b b)) ^ 2 *
            Complex.re (adjointMap Λ (Matrix.single b b 1) * (U * ρ * Uᴴ)).trace) := by
    have hinner : ∀ U ∈ cliffordFinset ι,
        (∑ b : ι → ZMod 2, Complex.re ((noisyImpl Λ U ρ) b b) *
          (globalCliffordSample Λ O U b - c₀) ^ 2) =
        ((lambdaAdj Λ).re ^ 2)⁻¹ * ∑ b : ι → ZMod 2,
          (((Fintype.card (ι → ZMod 2) : ℝ) + 1) * Complex.re ((U * O₀ * Uᴴ) b b)) ^ 2 *
            Complex.re (adjointMap Λ (Matrix.single b b 1) * (U * ρ * Uᴴ)).trace := by
      intro U hU
      have hUu := mem_unitaryGroup_of_mem_cliffordFinset hU
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [globalCliffordSample_eq_shift hΛ hO hUu b]
      dsimp [c₀, O₀]
      rw [add_sub_cancel_left, noisyImpl_apply, born_prob_eq_re_trace_adjoint Λ (U * ρ * Uᴴ) b,
        hcard_eq]
      ring
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
    dsimp [w]
    ring
  have hsm := shadow_second_moment_le_three_trace_sq hd (isUnitaryDesign_three_cliffordFinset ι)
    (adjProj_isHermitian hO) (adjProj_trace_eq_zero O) hρ
    (fun b ↦ adjointMap Λ (Matrix.single b b 1))
    (adjointMap_single_posSemidef hΛ) (sum_adjointMap_single hΛ.isTracePreservingMap)
  calc globalCliffordVariance Λ O ρ
      ≤ w * ∑ U ∈ cliffordFinset ι, ∑ b : ι → ZMod 2,
          Complex.re ((noisyImpl Λ U ρ) b b) * (globalCliffordSample Λ O U b - c₀) ^ 2 :=
        hvar_le_shift
    _ = ((lambdaAdj Λ).re ^ 2)⁻¹ *
          (((cliffordFinset ι).card : ℝ)⁻¹ * ∑ U ∈ cliffordFinset ι, ∑ b : ι → ZMod 2,
            (((Fintype.card (ι → ZMod 2) : ℝ) + 1) * Complex.re ((U * O₀ * Uᴴ) b b)) ^ 2 *
              Complex.re (adjointMap Λ (Matrix.single b b 1) * (U * ρ * Uᴴ)).trace) := hshift_sum
    _ ≤ ((lambdaAdj Λ).re ^ 2)⁻¹ * (3 * Complex.re (O₀ * O₀).trace) :=
        mul_le_mul_of_nonneg_left hsm (inv_nonneg.2 (sq_nonneg _))
    _ = (3 / (lambdaAdj Λ).re ^ 2) * Complex.re (O₀ * O₀).trace := by ring

private lemma re_trace_adjProj_sq_le {O : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ}
    (hO : O.IsHermitian) :
    Complex.re (adjProj (ι → ZMod 2) O * adjProj (ι → ZMod 2) O).trace ≤
      Complex.re (O * O).trace := by
  have him : O.trace.im = 0 := by
    have h1 := congrArg Complex.im (congrArg Matrix.trace hO.eq)
    rw [trace_conjTranspose, Complex.star_def, Complex.conj_im] at h1
    linarith
  have htr : O.trace = (O.trace.re : ℂ) := Complex.ext rfl (by simp [him])
  set dR : ℝ := (Fintype.card (ι → ZMod 2) : ℝ)
  have hd : 0 < dR := Nat.cast_pos.2 Fintype.card_pos
  have hd0 : (dR : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have htr_id : (adjProj (ι → ZMod 2) O * adjProj (ι → ZMod 2) O).trace =
      (O * O).trace - ((O.trace.re ^ 2 / dR : ℝ) : ℂ) := by
    rw [adjProj_apply]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, trace_sub, trace_smul, trace_one, smul_eq_mul]
    have hcard : (Fintype.card (ι → ZMod 2) : ℂ) = (dR : ℂ) := by simp [dR]
    rw [hcard, htr, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_re]
    field_simp [hd0]
    ring
  rw [htr_id, Complex.sub_re, Complex.ofReal_re]
  linarith [div_nonneg (sq_nonneg (Complex.re O.trace)) hd.le]

/-- **Theorem 2 (`Tr(O²)` form for all `n ≥ 1`)**:
`Var[ξ̂] ≤ (3 / λ_adj(Λ)²) Re Tr(O²)`. -/
theorem theorem_globalClifford_variance_trace_sq [Nonempty ι]
    {Λ : SuperOp ι} (hΛ : IsQuantumChannel Λ)
    {O ρ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ} (hO : O.IsHermitian) (hρ : ρ.IsDensityMatrix) :
    globalCliffordVariance Λ O ρ ≤ (3 / (lambdaAdj Λ).re ^ 2) * Complex.re (O * O).trace := by
  have hnonneg : 0 ≤ 3 / (lambdaAdj Λ).re ^ 2 := div_nonneg (by norm_num) (sq_nonneg _)
  exact le_trans (theorem_globalClifford_variance_sharp hΛ hO hρ)
    (mul_le_mul_of_nonneg_left (re_trace_adjProj_sq_le hO) hnonneg)

/-- **Theorem 2 (factor-`6`-restored rational bound for `n ≥ 2`)**
(`RobustShadowPRLFinal.tex:2379`, restoring the missing factor of `6` dropped at L2419 and
requiring `n ≥ 2` so `2^{2n} - 4 > 0`):
`Var[ξ̂] ≤ (6 (2^n + 1) 2^{2n - 1} / (λ_adj(Λ)² (2^n - 1)(2^{2n} - 4))) (Re(Tr O)² + Re Tr(O²))`. -/
theorem theorem_globalClifford_variance_rational_repaired
    (hn : 2 ≤ Fintype.card ι)
    {Λ : SuperOp ι} (hΛ : IsQuantumChannel Λ) (hlam : lambdaAdj Λ ≠ 0)
    {O ρ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ} (hO : O.IsHermitian) (hρ : ρ.IsDensityMatrix) :
    globalCliffordVariance Λ O ρ ≤
      (6 * (((2 ^ Fintype.card ι : ℕ) : ℝ) + 1) * (2 : ℝ) ^ (2 * Fintype.card ι - 1)) /
        ((lambdaAdj Λ).re ^ 2 * (((2 ^ Fintype.card ι : ℕ) : ℝ) - 1) *
          ((2 : ℝ) ^ (2 * Fintype.card ι) - 4)) *
        ((Complex.re O.trace) ^ 2 + Complex.re (O * O).trace) := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hlam_real : lambdaAdj Λ = ((lambdaAdj Λ).re : ℂ) :=
    Complex.ext rfl (by simp [lambdaAdj_im_eq_zero hΛ])
  have hlam_re : (lambdaAdj Λ).re ≠ 0 := fun h0 ↦ hlam (by rw [hlam_real, h0, Complex.ofReal_zero])
  set D : ℝ := ((2 ^ Fintype.card ι : ℕ) : ℝ)
  have hD4 : 4 ≤ D := by
    have h4 : 4 ≤ 2 ^ Fintype.card ι :=
      le_trans (by norm_num) (Nat.pow_le_pow_right (by omega) hn)
    dsimp only [D]
    exact_mod_cast h4
  have hpow2 : (2 : ℝ) ^ (2 * Fintype.card ι) = D ^ 2 := by
    dsimp [D]; push_cast; rw [mul_comm, pow_mul]
  have hpow2m1 : (2 : ℝ) ^ (2 * Fintype.card ι - 1) * 2 = D ^ 2 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega), hpow2]
  have hden_pos : 0 < (lambdaAdj Λ).re ^ 2 * (D - 1) * ((2 : ℝ) ^ (2 * Fintype.card ι) - 4) := by
    rw [hpow2]
    exact mul_pos (mul_pos (sq_pos_of_ne_zero hlam_re) (by linarith)) (by nlinarith)
  have hcoeff : 3 / (lambdaAdj Λ).re ^ 2 ≤
      (6 * (D + 1) * (2 : ℝ) ^ (2 * Fintype.card ι - 1)) /
        ((lambdaAdj Λ).re ^ 2 * (D - 1) * ((2 : ℝ) ^ (2 * Fintype.card ι) - 4)) := by
    rw [div_le_div_iff₀ (sq_pos_of_ne_zero hlam_re) hden_pos, hpow2]
    have h1 : 3 * ((lambdaAdj Λ).re ^ 2 * (D - 1) * (D ^ 2 - 4)) =
        (3 * (D - 1) * (D ^ 2 - 4)) * (lambdaAdj Λ).re ^ 2 := by ring
    have h2 : 6 * (D + 1) * (2 : ℝ) ^ (2 * Fintype.card ι - 1) * (lambdaAdj Λ).re ^ 2 =
        (3 * (D + 1) * D ^ 2) * (lambdaAdj Λ).re ^ 2 := by
      calc 6 * (D + 1) * (2 : ℝ) ^ (2 * Fintype.card ι - 1) * (lambdaAdj Λ).re ^ 2
          = 3 * (D + 1) * ((2 : ℝ) ^ (2 * Fintype.card ι - 1) * 2) * (lambdaAdj Λ).re ^ 2 := by ring
        _ = (3 * (D + 1) * D ^ 2) * (lambdaAdj Λ).re ^ 2 := by rw [hpow2m1]
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  have htr_le : Complex.re (O * O).trace ≤ (Complex.re O.trace) ^ 2 + Complex.re (O * O).trace :=
    le_add_of_nonneg_left (sq_nonneg _)
  have hOO_nonneg : 0 ≤ Complex.re (O * O).trace := by
    have hOO_psd : (O * O).PosSemidef := by
      simpa [hO.eq] using posSemidef_conjTranspose_mul_self O
    have hdiag : ∀ i, 0 ≤ Complex.re ((O * O) i i) := fun i ↦
      (Complex.le_def.1 (by simpa using hOO_psd.diag_nonneg (i := i))).1
    rw [Matrix.trace, Complex.re_sum]
    exact Finset.sum_nonneg fun i _ ↦ hdiag i
  exact le_trans (theorem_globalClifford_variance_trace_sq hΛ hO hρ)
    (mul_le_mul hcoeff htr_le hOO_nonneg (le_trans (div_nonneg (by norm_num) (sq_nonneg _)) hcoeff))

/-- At `n = 1` (`Fin 1`), the denominator `2^{2n} - 4` in `RobustShadowPRLFinal.tex:2379`
vanishes identically. -/
theorem theorem_globalClifford_variance_literal_denom_zero_fin1 :
    (2 : ℝ) ^ (2 * Fintype.card (Fin 1)) - 4 = 0 := by
  rw [Fintype.card_fin]; norm_num

private lemma globalCliffordMean_id_single_zero :
    globalCliffordMean (LinearMap.id : SuperOp (Fin 3))
      (Matrix.single (0 : Fin 3 → ZMod 2) (0 : Fin 3 → ZMod 2) (1 : ℂ))
      (Matrix.single (0 : Fin 3 → ZMod 2) (0 : Fin 3 → ZMod 2) (1 : ℂ)) = 1 := by
  let O : Matrix (Fin 3 → ZMod 2) (Fin 3 → ZMod 2) ℂ := Matrix.single 0 0 1
  have hΛ : IsQuantumChannel (LinearMap.id : SuperOp (Fin 3)) := IsQuantumChannel.id
  have hlam : lambdaAdj (LinearMap.id : SuperOp (Fin 3)) = 1 := by
    rw [lambdaAdj_def, LinearMap.comp_id, div_self]
    rw [superopTrace_adjProj, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    norm_num
  have hZ : lambdaZ (LinearMap.id : SuperOp (Fin 3)) = 1 := by
    rw [lambdaZ_def, LinearMap.comp_id, div_self]
    rw [superopTrace_pauliZProj, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    norm_num
  have hO : O.IsHermitian := by
    rw [Matrix.IsHermitian]
    ext i j
    simp only [O, conjTranspose_apply, Matrix.single_apply]
    rcases eq_or_ne i 0 with rfl | hi <;> rcases eq_or_ne j 0 with rfl | hj
    · simp
    · simp [hj.symm]
    · simp [hi.symm]
    · by_cases hij : i = j <;> simp [hij, hi.symm, hj.symm]
  have hOO : O * O = O := by
    ext i j
    simp only [O, Matrix.mul_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)
      (fun k _ hk ↦ by simp [hk.symm])]
    rcases eq_or_ne i 0 with rfl | hi <;> rcases eq_or_ne j 0 with rfl | hj
    · simp
    · simp [hj.symm]
    · simp [hi.symm]
    · by_cases hij : i = j <;> simp [hij, hi.symm, hj.symm]
  have hOO_tr : (O * O).trace = 1 := by rw [hOO]; simp [O, Matrix.trace_single_eq_same]
  have hcal_herm : ∀ (U : Matrix (Fin 3 → ZMod 2) (Fin 3 → ZMod 2) ℂ) (b : Fin 3 → ZMod 2),
      (calibratedFrameOpInv (ι := Fin 3) 1
        (unitaryChannel Uᴴ (Matrix.single b b 1))).IsHermitian := by
    intro U b
    let Y := unitaryChannel Uᴴ (Matrix.single b b 1)
    have hY : Y.IsHermitian := by
      dsimp only [Y]
      rw [unitaryChannel_apply, conjTranspose_conjTranspose, Matrix.IsHermitian,
        conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
        (posSemidef_single b).isHermitian.eq, Matrix.mul_assoc]
    have hY_tr : Y.trace.im = 0 := by
      have h1 := congrArg Complex.im (congrArg Matrix.trace hY.eq)
      rw [trace_conjTranspose, Complex.star_def, Complex.conj_im] at h1
      linarith
    have htriv_h : (trivProj (Fin 3 → ZMod 2) Y).IsHermitian := by
      rw [trivProj_apply, Matrix.IsHermitian, conjTranspose_smul, conjTranspose_one]
      congr 1
      rw [Complex.star_def, map_div₀, Complex.conj_natCast]
      congr 1
      exact Complex.ext rfl (by simp [hY_tr])
    have hadj_h : (adjProj (Fin 3 → ZMod 2) Y).IsHermitian := adjProj_isHermitian hY
    rw [calibratedFrameOpInv_def, LinearMap.add_apply, LinearMap.smul_apply, Matrix.IsHermitian,
      conjTranspose_add, conjTranspose_smul, htriv_h.eq, hadj_h.eq]
    congr 2
    rw [Complex.star_def, map_div₀, map_add, Complex.conj_natCast, map_one]
  have hlin : (globalCliffordMean (LinearMap.id : SuperOp (Fin 3)) O O : ℂ) =
      hsInner O ((calibratedFrameOpInv (ι := Fin 3) 1 ∘ₗ
        physicalFrameOp (cliffordFinset (Fin 3)) (LinearMap.id : SuperOp (Fin 3))) O) := by
    rw [globalCliffordMean, LinearMap.comp_apply, physicalFrameOp_def,
      fourierTransformAd_apply]
    have hnoisy_diag : ∀ (U : Matrix (Fin 3 → ZMod 2) (Fin 3 → ZMod 2) ℂ) (b : Fin 3 → ZMod 2),
        ((noisyImpl (LinearMap.id : SuperOp (Fin 3)) U O) b b) = (U * O * Uᴴ) b b :=
      fun U b ↦ congrArg (fun M : Matrix _ _ ℂ ↦ M b b) (noisyImpl_id_apply U O)
    have hnoisy_mat : ∀ U : Matrix (Fin 3 → ZMod 2) (Fin 3 → ZMod 2) ℂ,
        noisyImpl (LinearMap.id : SuperOp (Fin 3)) U O = U * O * Uᴴ :=
      fun U ↦ noisyImpl_id_apply U O
    rw [Finset.sum_congr rfl fun U _ ↦ Finset.sum_congr rfl fun b _ ↦ by rw [hnoisy_diag U b]]
    simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
      Complex.ofReal_sum, map_smul, map_sum, hsInner_smul_right, hsInner_sum_right]
    congr 1
    refine Finset.sum_congr rfl fun U _ ↦ ?_
    rw [hnoisy_mat U]
    have hdiag : ∀ b : Fin 3 → ZMod 2,
        ((Complex.re ((U * O * Uᴴ) b b) : ℂ)) = (U * O * Uᴴ) b b := fun b ↦
      re_unitary_conj_diag_eq hO b
    have hterm : ∀ b : Fin 3 → ZMod 2,
        ((Complex.re ((U * O * Uᴴ) b b) : ℂ) *
          (globalCliffordSample (LinearMap.id : SuperOp (Fin 3)) O U b : ℂ)) =
        hsInner O (calibratedFrameOpInv (ι := Fin 3) 1
          (unitaryChannel Uᴴ ((U * O * Uᴴ) b b • Matrix.single b b 1))) := by
      intro b
      rw [globalCliffordSample_def, hlam]
      have hre : ((Complex.re (hsInner O (calibratedFrameOpInv (ι := Fin 3) 1
            (unitaryChannel Uᴴ (Matrix.single b b 1)))) : ℝ) : ℂ) =
          hsInner O (calibratedFrameOpInv (ι := Fin 3) 1
            (unitaryChannel Uᴴ (Matrix.single b b 1))) :=
        Complex.ext rfl
          (by rw [Complex.ofReal_im, hsInner_im_eq_zero_of_isHermitian hO (hcal_herm U b)])
      rw [hre, hdiag b, ← hsInner_smul_right, ← map_smul, ← map_smul]
    rw [Finset.sum_congr rfl fun b _ ↦ hterm b, ← hsInner_sum_right, ← map_sum, ← map_sum,
      sum_diag_smul_single_eq, unitaryChannel_apply, conjTranspose_conjTranspose]
  rw [physicalFrameOp_clifford hΛ.isTracePreservingMap, hZ,
    calibratedFrameOpInv_comp_calibratedFrameOp one_ne_zero, LinearMap.id_apply,
    hsInner_def, hO.eq, hOO_tr] at hlin
  have hre := congrArg Complex.re hlin
  simpa using hre

/-- **Case-1 counterexample to the literal inequality in Theorem 2**
(`RobustShadowPRLFinal.tex:2379`): on `3` qubits (`Fin 3`, `d = 8`) under the noiseless
identity channel `Λ = id` (`λ_adj(id) = 1`), with observable `O = |0⟩⟨0|` and state
`ρ = |0⟩⟨0|`, the exact single-round variance is `Var[ξ̂] = 7 / 5`, whereas the literal RHS
of `RobustShadowPRLFinal.tex:2379` evaluates to `48 / 35` (`7 / 5 > 48 / 35`). -/
theorem theorem_globalClifford_variance_literal_counterexample :
    IsQuantumChannel (LinearMap.id : SuperOp (Fin 3)) ∧
      lambdaAdj (LinearMap.id : SuperOp (Fin 3)) = 1 ∧
      (Matrix.single (0 : Fin 3 → ZMod 2) (0 : Fin 3 → ZMod 2) (1 : ℂ)).IsHermitian ∧
      (Matrix.single (0 : Fin 3 → ZMod 2) (0 : Fin 3 → ZMod 2) (1 : ℂ)).IsDensityMatrix ∧
      globalCliffordVariance (LinearMap.id : SuperOp (Fin 3))
        (Matrix.single (0 : Fin 3 → ZMod 2) (0 : Fin 3 → ZMod 2) (1 : ℂ))
        (Matrix.single (0 : Fin 3 → ZMod 2) (0 : Fin 3 → ZMod 2) (1 : ℂ)) = (7 / 5 : ℝ) ∧
      ((((2 ^ Fintype.card (Fin 3) : ℕ) : ℝ) + 1) * (2 : ℝ) ^ (2 * Fintype.card (Fin 3) - 1)) /
        ((lambdaAdj (LinearMap.id : SuperOp (Fin 3))).re ^ 2 *
          (((2 ^ Fintype.card (Fin 3) : ℕ) : ℝ) - 1) *
          ((2 : ℝ) ^ (2 * Fintype.card (Fin 3)) - 4)) *
        ((Complex.re (Matrix.single (0 : Fin 3 → ZMod 2) (0 : Fin 3 → ZMod 2) (1 : ℂ)).trace) ^ 2 +
          Complex.re ((Matrix.single (0 : Fin 3 → ZMod 2) (0 : Fin 3 → ZMod 2) (1 : ℂ)) *
            (Matrix.single (0 : Fin 3 → ZMod 2) (0 : Fin 3 → ZMod 2) (1 : ℂ))).trace) =
        (48 / 35 : ℝ) ∧
      ((((2 ^ Fintype.card (Fin 3) : ℕ) : ℝ) + 1) * (2 : ℝ) ^ (2 * Fintype.card (Fin 3) - 1)) /
        ((lambdaAdj (LinearMap.id : SuperOp (Fin 3))).re ^ 2 *
          (((2 ^ Fintype.card (Fin 3) : ℕ) : ℝ) - 1) *
          ((2 : ℝ) ^ (2 * Fintype.card (Fin 3)) - 4)) *
        ((Complex.re (Matrix.single (0 : Fin 3 → ZMod 2) (0 : Fin 3 → ZMod 2) (1 : ℂ)).trace) ^ 2 +
          Complex.re ((Matrix.single (0 : Fin 3 → ZMod 2) (0 : Fin 3 → ZMod 2) (1 : ℂ)) *
            (Matrix.single (0 : Fin 3 → ZMod 2) (0 : Fin 3 → ZMod 2) (1 : ℂ))).trace) <
        globalCliffordVariance (LinearMap.id : SuperOp (Fin 3))
          (Matrix.single (0 : Fin 3 → ZMod 2) (0 : Fin 3 → ZMod 2) (1 : ℂ))
          (Matrix.single (0 : Fin 3 → ZMod 2) (0 : Fin 3 → ZMod 2) (1 : ℂ)) := by
  let O : Matrix (Fin 3 → ZMod 2) (Fin 3 → ZMod 2) ℂ := Matrix.single 0 0 1
  change IsQuantumChannel (LinearMap.id : SuperOp (Fin 3)) ∧
    lambdaAdj (LinearMap.id : SuperOp (Fin 3)) = 1 ∧
    O.IsHermitian ∧ O.IsDensityMatrix ∧
    globalCliffordVariance (LinearMap.id : SuperOp (Fin 3)) O O = (7 / 5 : ℝ) ∧
    ((((2 ^ Fintype.card (Fin 3) : ℕ) : ℝ) + 1) * (2 : ℝ) ^ (2 * Fintype.card (Fin 3) - 1)) /
      ((lambdaAdj (LinearMap.id : SuperOp (Fin 3))).re ^ 2 *
        (((2 ^ Fintype.card (Fin 3) : ℕ) : ℝ) - 1) *
        ((2 : ℝ) ^ (2 * Fintype.card (Fin 3)) - 4)) *
      ((Complex.re O.trace) ^ 2 + Complex.re (O * O).trace) = (48 / 35 : ℝ) ∧
    ((((2 ^ Fintype.card (Fin 3) : ℕ) : ℝ) + 1) * (2 : ℝ) ^ (2 * Fintype.card (Fin 3) - 1)) /
      ((lambdaAdj (LinearMap.id : SuperOp (Fin 3))).re ^ 2 *
        (((2 ^ Fintype.card (Fin 3) : ℕ) : ℝ) - 1) *
        ((2 : ℝ) ^ (2 * Fintype.card (Fin 3)) - 4)) *
      ((Complex.re O.trace) ^ 2 + Complex.re (O * O).trace) <
      globalCliffordVariance (LinearMap.id : SuperOp (Fin 3)) O O
  have hΛ : IsQuantumChannel (LinearMap.id : SuperOp (Fin 3)) := IsQuantumChannel.id
  have hlam : lambdaAdj (LinearMap.id : SuperOp (Fin 3)) = 1 := by
    rw [lambdaAdj_def, LinearMap.comp_id, div_self]
    rw [superopTrace_adjProj, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    norm_num
  have hO : O.IsHermitian := by
    rw [Matrix.IsHermitian]
    ext i j
    simp only [O, conjTranspose_apply, Matrix.single_apply]
    rcases eq_or_ne i 0 with rfl | hi <;> rcases eq_or_ne j 0 with rfl | hj
    · simp
    · simp [hj.symm]
    · simp [hi.symm]
    · by_cases hij : i = j <;> simp [hij, hi.symm, hj.symm]
  have hρ : O.IsDensityMatrix := by
    refine Matrix.isDensityMatrix_iff.2 ⟨posSemidef_single 0, ?_⟩
    simp [O, Matrix.trace_single_eq_same]
  have hOO : O * O = O := by
    ext i j
    simp only [O, Matrix.mul_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)
      (fun k _ hk ↦ by simp [hk.symm])]
    rcases eq_or_ne i 0 with rfl | hi <;> rcases eq_or_ne j 0 with rfl | hj
    · simp
    · simp [hj.symm]
    · simp [hi.symm]
    · by_cases hij : i = j <;> simp [hij, hi.symm, hj.symm]
  have hO_tr : O.trace = 1 := by simp [O, Matrix.trace_single_eq_same]
  have hOO_tr : (O * O).trace = 1 := by rw [hOO, hO_tr]
  have hcard : Fintype.card (Fin 3 → ZMod 2) = 8 := by
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]; norm_num
  set O₀ := adjProj (Fin 3 → ZMod 2) O
  have hO₀_sq : (O₀ * O₀).trace = (7 / 8 : ℂ) := by
    dsimp only [O₀]
    rw [adjProj_apply, hO_tr, hcard]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, trace_sub, trace_smul, trace_one, hOO_tr, hO_tr, hcard,
      smul_eq_mul, Nat.cast_ofNat]
    norm_num
  have hO₀_sq_ρ : (O₀ * O₀ * O).trace = (49 / 64 : ℂ) := by
    have hO₀_ρ : O₀ * O = (7 / 8 : ℂ) • O := by
      dsimp only [O₀]
      rw [adjProj_apply, hO_tr, hcard, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, hOO]
      calc O - ((1 : ℂ) / 8) • O
          = (1 : ℂ) • O - ((1 : ℂ) / 8) • O := by rw [one_smul]
        _ = ((1 : ℂ) - 1 / 8) • O := (sub_smul _ _ _).symm
        _ = (7 / 8 : ℂ) • O := by norm_num
    rw [Matrix.mul_assoc, hO₀_ρ, Matrix.mul_smul, trace_smul, hO₀_ρ, trace_smul,
      hO_tr, smul_eq_mul, smul_eq_mul]
    norm_num
  have hmean_val : globalCliffordMean (LinearMap.id : SuperOp (Fin 3)) O O = 1 :=
    globalCliffordMean_id_single_zero
  have hvar_val : globalCliffordVariance (LinearMap.id : SuperOp (Fin 3)) O O = (7 / 5 : ℝ) := by
    have hd8 : 2 ≤ Fintype.card (Fin 3 → ZMod 2) := by rw [hcard]; norm_num
    have hsm := shadow_second_moment_eq_of_isUnitaryDesign_three hd8
      (isUnitaryDesign_three_cliffordFinset (Fin 3)) (adjProj_isHermitian hO)
      (adjProj_trace_eq_zero O) hO hO_tr
      (fun b ↦ Matrix.single b b 1) sum_single_eq_one
    have hsm_val : ((cliffordFinset (Fin 3)).card : ℝ)⁻¹ *
        ∑ U ∈ cliffordFinset (Fin 3), ∑ b : Fin 3 → ZMod 2,
          (((Fintype.card (Fin 3 → ZMod 2) : ℝ) + 1) * Complex.re ((U * O₀ * Uᴴ) b b)) ^ 2 *
            Complex.re (Matrix.single b b 1 * (U * O * Uᴴ)).trace = (693 / 320 : ℝ) := by
      rw [hsm, hcard, hO₀_sq, hO₀_sq_ρ]
      simp only [Matrix.single_apply, and_self, ↓reduceIte, Complex.one_re, Finset.sum_const,
        Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card, nsmul_eq_mul,
        Nat.cast_ofNat]
      norm_num
    let w : ℝ := ((cliffordFinset (Fin 3)).card : ℝ)⁻¹
    have hw_sum : w * ∑ U ∈ cliffordFinset (Fin 3), ∑ b : Fin 3 → ZMod 2,
        Complex.re ((noisyImpl (LinearMap.id : SuperOp (Fin 3)) U O) b b) = 1 := by
      have hps := globalClifford_prob_sum hΛ hρ
      simp_rw [← Finset.mul_sum] at hps
      exact hps
    set μ := globalCliffordMean (LinearMap.id : SuperOp (Fin 3)) O O
    have hvar_exp : globalCliffordVariance (LinearMap.id : SuperOp (Fin 3)) O O =
        (w * ∑ U ∈ cliffordFinset (Fin 3), ∑ b : Fin 3 → ZMod 2,
          Complex.re ((noisyImpl (LinearMap.id : SuperOp (Fin 3)) U O) b b) *
            (globalCliffordSample (LinearMap.id : SuperOp (Fin 3)) O U b - 1 / 8) ^ 2) -
          (1 - 1 / 8) ^ 2 := by
      have horth : ∑ U ∈ cliffordFinset (Fin 3), ∑ b : Fin 3 → ZMod 2,
          Complex.re ((noisyImpl (LinearMap.id : SuperOp (Fin 3)) U O) b b) *
            (globalCliffordSample (LinearMap.id : SuperOp (Fin 3)) O U b - μ) = 0 := by
        have h2 : ∀ U b,
            Complex.re ((noisyImpl (LinearMap.id : SuperOp (Fin 3)) U O) b b) *
              (globalCliffordSample (LinearMap.id : SuperOp (Fin 3)) O U b - μ) =
            Complex.re ((noisyImpl (LinearMap.id : SuperOp (Fin 3)) U O) b b) *
              globalCliffordSample (LinearMap.id : SuperOp (Fin 3)) O U b -
              μ * Complex.re ((noisyImpl (LinearMap.id : SuperOp (Fin 3)) U O) b b) :=
          fun U b ↦ by ring
        have hmean_eq : w * ∑ U ∈ cliffordFinset (Fin 3), ∑ b : Fin 3 → ZMod 2,
            Complex.re ((noisyImpl (LinearMap.id : SuperOp (Fin 3)) U O) b b) *
              globalCliffordSample (LinearMap.id : SuperOp (Fin 3)) O U b = μ := rfl
        have hw0 : w ≠ 0 := by
          have hpos : (0 : ℝ) < (cliffordFinset (Fin 3)).card :=
            Nat.cast_pos.2 (Finset.Nonempty.card_pos cliffordFinset_nonempty)
          exact inv_ne_zero hpos.ne'
        rw [Finset.sum_congr rfl fun U _ ↦ Finset.sum_congr rfl fun b _ ↦ h2 U b]
        simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
        apply mul_left_cancel₀ hw0
        rw [mul_zero, mul_sub, hmean_eq]
        calc μ - w * (μ * ∑ U ∈ cliffordFinset (Fin 3), ∑ b : Fin 3 → ZMod 2,
              Complex.re ((noisyImpl (LinearMap.id : SuperOp (Fin 3)) U O) b b))
            = μ - μ * (w * ∑ U ∈ cliffordFinset (Fin 3), ∑ b : Fin 3 → ZMod 2,
              Complex.re ((noisyImpl (LinearMap.id : SuperOp (Fin 3)) U O) b b)) := by ring
          _ = μ - μ * 1 := by rw [hw_sum]
          _ = 0 := by ring
      have hvar_def : w * ∑ U ∈ cliffordFinset (Fin 3), ∑ b : Fin 3 → ZMod 2,
          Complex.re ((noisyImpl (LinearMap.id : SuperOp (Fin 3)) U O) b b) *
            (globalCliffordSample (LinearMap.id : SuperOp (Fin 3)) O U b - μ) ^ 2 =
          globalCliffordVariance (LinearMap.id : SuperOp (Fin 3)) O O := rfl
      have hexp : w * ∑ U ∈ cliffordFinset (Fin 3), ∑ b : Fin 3 → ZMod 2,
          Complex.re ((noisyImpl (LinearMap.id : SuperOp (Fin 3)) U O) b b) *
            (globalCliffordSample (LinearMap.id : SuperOp (Fin 3)) O U b - 1 / 8) ^ 2 =
          globalCliffordVariance (LinearMap.id : SuperOp (Fin 3)) O O + (μ - 1 / 8) ^ 2 := by
        have h1 : ∀ U b,
            Complex.re ((noisyImpl (LinearMap.id : SuperOp (Fin 3)) U O) b b) *
              (globalCliffordSample (LinearMap.id : SuperOp (Fin 3)) O U b - 1 / 8) ^ 2 =
            Complex.re ((noisyImpl (LinearMap.id : SuperOp (Fin 3)) U O) b b) *
              (globalCliffordSample (LinearMap.id : SuperOp (Fin 3)) O U b - μ) ^ 2 +
              2 * (μ - 1 / 8) * (Complex.re
                ((noisyImpl (LinearMap.id : SuperOp (Fin 3)) U O) b b) *
                (globalCliffordSample (LinearMap.id : SuperOp (Fin 3)) O U b - μ)) +
              (μ - 1 / 8) ^ 2 *
                Complex.re ((noisyImpl (LinearMap.id : SuperOp (Fin 3)) U O) b b) :=
          fun U b ↦ by ring
        rw [Finset.sum_congr rfl fun U _ ↦ Finset.sum_congr rfl fun b _ ↦ h1 U b]
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [horth, mul_add, mul_add]
        calc w * ∑ U ∈ cliffordFinset (Fin 3), ∑ b : Fin 3 → ZMod 2,
                Complex.re ((noisyImpl (LinearMap.id : SuperOp (Fin 3)) U O) b b) *
                  (globalCliffordSample (LinearMap.id : SuperOp (Fin 3)) O U b - μ) ^ 2 +
              w * (2 * (μ - 1 / 8) * 0) +
              w * ((μ - 1 / 8) ^ 2 * ∑ U ∈ cliffordFinset (Fin 3), ∑ b : Fin 3 → ZMod 2,
                Complex.re ((noisyImpl (LinearMap.id : SuperOp (Fin 3)) U O) b b))
            = globalCliffordVariance (LinearMap.id : SuperOp (Fin 3)) O O +
              (μ - 1 / 8) ^ 2 * (w * ∑ U ∈ cliffordFinset (Fin 3), ∑ b : Fin 3 → ZMod 2,
                Complex.re ((noisyImpl (LinearMap.id : SuperOp (Fin 3)) U O) b b)) := by
              rw [hvar_def]; ring
          _ = globalCliffordVariance (LinearMap.id : SuperOp (Fin 3)) O O +
              (μ - 1 / 8) ^ 2 * 1 := by rw [hw_sum]
          _ = globalCliffordVariance (LinearMap.id : SuperOp (Fin 3)) O O + (μ - 1 / 8) ^ 2 :=
              by ring
      rw [hexp, show μ = 1 from hmean_val]
      ring
    have hshift : w * ∑ U ∈ cliffordFinset (Fin 3), ∑ b : Fin 3 → ZMod 2,
        Complex.re ((noisyImpl (LinearMap.id : SuperOp (Fin 3)) U O) b b) *
          (globalCliffordSample (LinearMap.id : SuperOp (Fin 3)) O U b - 1 / 8) ^ 2 =
        (693 / 320 : ℝ) := by
      have hinner : ∀ U ∈ cliffordFinset (Fin 3),
          (∑ b : Fin 3 → ZMod 2,
            Complex.re ((noisyImpl (LinearMap.id : SuperOp (Fin 3)) U O) b b) *
              (globalCliffordSample (LinearMap.id : SuperOp (Fin 3)) O U b - 1 / 8) ^ 2) =
          ∑ b : Fin 3 → ZMod 2,
            (((Fintype.card (Fin 3 → ZMod 2) : ℝ) + 1) * Complex.re ((U * O₀ * Uᴴ) b b)) ^ 2 *
              Complex.re (Matrix.single b b 1 * (U * O * Uᴴ)).trace := by
        intro U hU
        have hUu := mem_unitaryGroup_of_mem_cliffordFinset hU
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [globalCliffordSample_eq_shift hΛ hO hUu b, hlam, Complex.one_re, hO_tr, Complex.one_re,
          Fintype.card_fin]
        have h8 : (((2 ^ 3 : ℕ) : ℝ)) = 8 := by norm_num
        rw [h8, add_sub_cancel_left, noisyImpl_id_apply, trace_single_mul, one_smul,
          show adjProj (Fin 3 → ZMod 2) O = O₀ from rfl, hcard]
        norm_num
        ring
      rw [Finset.sum_congr rfl hinner]
      exact hsm_val
    rw [hvar_exp, hshift]
    norm_num
  have hlit :
      ((((2 ^ Fintype.card (Fin 3) : ℕ) : ℝ) + 1) * (2 : ℝ) ^ (2 * Fintype.card (Fin 3) - 1)) /
        ((lambdaAdj (LinearMap.id : SuperOp (Fin 3))).re ^ 2 *
          (((2 ^ Fintype.card (Fin 3) : ℕ) : ℝ) - 1) *
          ((2 : ℝ) ^ (2 * Fintype.card (Fin 3)) - 4)) *
        ((Complex.re O.trace) ^ 2 + Complex.re (O * O).trace) = (48 / 35 : ℝ) := by
    rw [Fintype.card_fin, hlam, Complex.one_re, hO_tr, hOO_tr, Complex.one_re]
    norm_num
  refine ⟨hΛ, hlam, hO, hρ, hvar_val, hlit, ?_⟩
  rw [hvar_val, hlit]
  norm_num

end GlobalCliffordVariance

end Papers.arxiv_2403_04751
