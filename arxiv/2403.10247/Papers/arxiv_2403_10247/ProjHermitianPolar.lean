module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillermina Fongi, María Celeste Gonzalez,
   "Proper splittings of Hilbert space operators", arXiv:2403.10247 (v1),
   https://arxiv.org/abs/2403.10247, DOI: https://doi.org/10.1016/j.jmaa.2024.129093.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2403_10247.ProjHermitianDilation
import PaperLib.Analysis.InnerProductSpace.BlockOperator
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.MetricSpace.Antilipschitz
import TauCeti.Analysis.InnerProductSpace.Coercive

/-!
# Closed-Range Self-Adjoint Dilations and Polar Convergence in `𝒫 · ℒ^h`

Formalization of the closed-range self-adjoint dilation theorem and the polar proper splitting
convergence characterization in *Proper splittings of Hilbert space operators* by Guillermina Fongi
and María Celeste Gonzalez (`arXiv:2403.10247v1`), proved under standard Lean axioms:

1. **Invertible closed-range self-adjoint dilation**: every closed-range operator `S` in
   `MemProjMulHermitian` with `‖S‖ < 2` admits an invertible (hence closed-range) self-adjoint
   dilation `T₀` satisfying `S = rangeProj S ∘L T₀` and `‖T₀‖ < 2`, obtained by spectral-threshold
   decomposition, Schur-complement reduction, and arbitrarily small self-adjoint Borel-calculus
   perturbations of the minimum-norm dilation.
2. **Polar proper splitting equivalence**: for closed-range `S` in `MemProjMulHermitian`,
   `PolarSplittingConverges S hS` holds if and only if there exists a closed-range self-adjoint
   operator `T₀` with `S = rangeProj S ∘L T₀` whose polar proper splitting converges.
-/

public section

open scoped InnerProduct InnerProductSpace ENNReal NNReal Topology

namespace Papers.arxiv_2403_10247

section PrivateHelpers

private lemma opNorm_blockOp_diag {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    (Z₁ : E₁ →L[ℂ] E₁) (Z₂ : E₂ →L[ℂ] E₂) :
    ‖ContinuousLinearMap.blockOp Z₁ 0 0 Z₂‖ ≤ max ‖Z₁‖ ‖Z₂‖ := by
  have hm : 0 ≤ max ‖Z₁‖ ‖Z₂‖ := le_max_of_le_left (norm_nonneg Z₁)
  refine ContinuousLinearMap.opNorm_le_bound _ hm fun z ↦ ?_
  have h1 : ‖(ContinuousLinearMap.blockOp Z₁ 0 0 Z₂) z‖ ^ 2 =
      ‖Z₁ z.fst‖ ^ 2 + ‖Z₂ z.snd‖ ^ 2 := by
    rw [ContinuousLinearMap.blockOp_apply, WithLp.prod_norm_sq_eq_of_L2]
    simp
  have hz : ‖z‖ ^ 2 = ‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 z
  have hZ1 : ‖Z₁ z.fst‖ ^ 2 ≤ (max ‖Z₁‖ ‖Z₂‖) ^ 2 * ‖z.fst‖ ^ 2 := by
    have ha : ‖Z₁ z.fst‖ ≤ max ‖Z₁‖ ‖Z₂‖ * ‖z.fst‖ :=
      (ContinuousLinearMap.le_opNorm Z₁ z.fst).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    nlinarith [norm_nonneg (Z₁ z.fst), mul_nonneg hm (norm_nonneg z.fst)]
  have hZ2 : ‖Z₂ z.snd‖ ^ 2 ≤ (max ‖Z₁‖ ‖Z₂‖) ^ 2 * ‖z.snd‖ ^ 2 := by
    have hb : ‖Z₂ z.snd‖ ≤ max ‖Z₁‖ ‖Z₂‖ * ‖z.snd‖ :=
      (ContinuousLinearMap.le_opNorm Z₂ z.snd).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    nlinarith [norm_nonneg (Z₂ z.snd), mul_nonneg hm (norm_nonneg z.snd)]
  have hsq : ‖(ContinuousLinearMap.blockOp Z₁ 0 0 Z₂) z‖ ^ 2 ≤ (max ‖Z₁‖ ‖Z₂‖ * ‖z‖) ^ 2 := by
    calc
      ‖(ContinuousLinearMap.blockOp Z₁ 0 0 Z₂) z‖ ^ 2
          = ‖Z₁ z.fst‖ ^ 2 + ‖Z₂ z.snd‖ ^ 2 := h1
      _ ≤ (max ‖Z₁‖ ‖Z₂‖) ^ 2 * ‖z.fst‖ ^ 2 + (max ‖Z₁‖ ‖Z₂‖) ^ 2 * ‖z.snd‖ ^ 2 := by linarith
      _ = (max ‖Z₁‖ ‖Z₂‖ * ‖z‖) ^ 2 := by rw [mul_pow, hz]; ring
  nlinarith [norm_nonneg ((ContinuousLinearMap.blockOp Z₁ 0 0 Z₂) z),
    mul_nonneg hm (norm_nonneg z)]

private lemma opNorm_blockOp_topLeft {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] (W : E₁ →L[ℂ] E₁) :
    ‖ContinuousLinearMap.blockOp W 0 0 (0 : E₂ →L[ℂ] E₂)‖ ≤ ‖W‖ :=
  (opNorm_blockOp_diag W (0 : E₂ →L[ℂ] E₂)).trans_eq (by simp [norm_nonneg W])

private lemma opNorm_blockOp_botRight {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] (Z : E₂ →L[ℂ] E₂) :
    ‖ContinuousLinearMap.blockOp (0 : E₁ →L[ℂ] E₁) 0 0 Z‖ ≤ ‖Z‖ :=
  (opNorm_blockOp_diag (0 : E₁ →L[ℂ] E₁) Z).trans_eq (by simp [norm_nonneg Z])

private lemma isUnit_blockOp_one_offdiag_iff {F₀ : Type*}
    [NormedAddCommGroup F₀] [NormedSpace ℂ F₀] (A M : F₀ →L[ℂ] F₀) :
    IsUnit (ContinuousLinearMap.blockOp A 1 1 M) ↔ IsUnit (1 - M ∘L A) := by
  let J : WithLp 2 (F₀ × F₀) →L[ℂ] WithLp 2 (F₀ × F₀) := ContinuousLinearMap.blockOp 0 1 1 0
  have hJJ : J * J = 1 := by
    dsimp [J]
    rw [ContinuousLinearMap.blockOp_mul_blockOp, ← ContinuousLinearMap.blockOp_one]
    simp [ContinuousLinearMap.one_def]
  have hJunit : IsUnit J := isUnit_iff_exists.mpr ⟨J, hJJ, hJJ⟩
  have hswap : ContinuousLinearMap.blockOp A 1 1 M * J =
      ContinuousLinearMap.blockOp (1 : F₀ →L[ℂ] F₀) A M 1 := by
    dsimp [J]
    rw [ContinuousLinearMap.blockOp_mul_blockOp]
    simp [ContinuousLinearMap.one_def]
  have hmul : IsUnit (ContinuousLinearMap.blockOp A 1 1 M) ↔
      IsUnit (ContinuousLinearMap.blockOp A 1 1 M * J) :=
    ⟨fun h ↦ h.mul hJunit, fun h ↦ by simpa [mul_assoc, hJJ] using h.mul hJunit⟩
  rw [hmul, hswap]
  have h1 : (1 : F₀ →L[ℂ] F₀) ∘L (1 : F₀ →L[ℂ] F₀) = 1 := by
    rw [ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]
  rw [ContinuousLinearMap.isUnit_blockOp_iff_of_inverse11 A M 1 h1 h1,
    ContinuousLinearMap.opSchurComplement11_def, ContinuousLinearMap.one_def,
    ContinuousLinearMap.id_comp]

private lemma isSelfAdjoint_adjoint_comp_selfAdjoint {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (K : E →L[ℂ] F) {D : F →L[ℂ] F} (hD : IsSelfAdjoint D) :
    IsSelfAdjoint (K.adjoint ∘L D ∘L K) := by
  rw [isSelfAdjoint_iff, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint, ← ContinuousLinearMap.star_eq_adjoint D, hD.star_eq,
    ContinuousLinearMap.comp_assoc]

private lemma isSelfAdjoint_comp_selfAdjoint_adjoint {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (K : F →L[ℂ] E) {D : F →L[ℂ] F} (hD : IsSelfAdjoint D) :
    IsSelfAdjoint (K ∘L D ∘L K.adjoint) := by
  simpa only [ContinuousLinearMap.adjoint_adjoint] using
    isSelfAdjoint_adjoint_comp_selfAdjoint K.adjoint hD

private lemma isSelfAdjoint_comp_oneSubInv {F₀ : Type*}
    [NormedAddCommGroup F₀] [InnerProductSpace ℂ F₀] [CompleteSpace F₀]
    {A₀' M₂₂ : F₀ →L[ℂ] F₀} (hA₀'sa : IsSelfAdjoint A₀') (hM₂₂sa : IsSelfAdjoint M₂₂)
    (u₂₂ : (F₀ →L[ℂ] F₀)ˣ) (hu₂₂ : (u₂₂ : F₀ →L[ℂ] F₀) = 1 - M₂₂ ∘L A₀') :
    IsSelfAdjoint (A₀' ∘L (↑u₂₂⁻¹ : F₀ →L[ℂ] F₀)) := by
  set S₂₂ : F₀ →L[ℂ] F₀ := (u₂₂ : F₀ →L[ℂ] F₀)
  set S₂₂inv : F₀ →L[ℂ] F₀ := ↑u₂₂⁻¹
  have hA₀'adj : A₀'.adjoint = A₀' := by
    rw [← ContinuousLinearMap.star_eq_adjoint, hA₀'sa.star_eq]
  have hM₂₂adj : M₂₂.adjoint = M₂₂ := by
    rw [← ContinuousLinearMap.star_eq_adjoint, hM₂₂sa.star_eq]
  have hS₂₂_mul : S₂₂ ∘L S₂₂inv = 1 := u₂₂.mul_inv
  have h_inter : S₂₂.adjoint ∘L A₀' = A₀' ∘L S₂₂ := by
    rw [hu₂₂, map_sub, ContinuousLinearMap.adjoint_one, ContinuousLinearMap.adjoint_comp,
      hA₀'adj, hM₂₂adj, ContinuousLinearMap.sub_comp, ContinuousLinearMap.one_def,
      ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id,
      ContinuousLinearMap.comp_assoc]
  rw [isSelfAdjoint_iff, ContinuousLinearMap.star_eq_adjoint]
  calc
    (A₀' ∘L S₂₂inv).adjoint = S₂₂inv.adjoint ∘L A₀' := by
      rw [ContinuousLinearMap.adjoint_comp, hA₀'adj]
    _ = S₂₂inv.adjoint ∘L (A₀' ∘L (S₂₂ ∘L S₂₂inv)) := by
      rw [hS₂₂_mul]; ext x; simp
    _ = S₂₂inv.adjoint ∘L ((A₀' ∘L S₂₂) ∘L S₂₂inv) := by
      rw [← ContinuousLinearMap.comp_assoc A₀' S₂₂ S₂₂inv]
    _ = S₂₂inv.adjoint ∘L (S₂₂.adjoint ∘L A₀') ∘L S₂₂inv := by rw [h_inter]
    _ = (S₂₂inv.adjoint ∘L S₂₂.adjoint) ∘L (A₀' ∘L S₂₂inv) := by
      simp only [ContinuousLinearMap.comp_assoc]
    _ = 1 ∘L (A₀' ∘L S₂₂inv) := by
      rw [← ContinuousLinearMap.adjoint_comp, hS₂₂_mul, ContinuousLinearMap.adjoint_one]
    _ = A₀' ∘L S₂₂inv := by
      rw [ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]

private lemma exists_selfAdjoint_perturbation_isUnit_one_sub {F₀ : Type*}
    [NormedAddCommGroup F₀] [InnerProductSpace ℂ F₀] [CompleteSpace F₀]
    (A₀ M : F₀ →L[ℂ] F₀) (hA₀sa : IsSelfAdjoint A₀) (hMsa : IsSelfAdjoint M)
    {η : ℝ} (hη : 0 < η) :
    ∃ W : F₀ →L[ℂ] F₀, IsSelfAdjoint W ∧ ‖W‖ ≤ η ∧ IsUnit (1 - (M + W) ∘L A₀) := by
  let ρ : ℝ := 1 / (2 * (‖M‖ + 1))
  have hρ : 0 < ρ := by positivity
  obtain ⟨G₁, _, e, A₁, B₁, A₀', hA₁sa, hB₁sa, hA₀'sa, hA₁B₁, hB₁A₁, hA₀'norm, heA₀⟩ :=
    exists_spectral_threshold_split hA₀sa hρ
  let N := e.conjStarAlgEquiv M
  have hNsa : IsSelfAdjoint N := (isSelfAdjoint_conjStarAlgEquiv_iff e).mpr hMsa
  let M₁₁ := N.blockEntry11
  let M₁₂ := N.blockEntry12
  let M₂₂ := N.blockEntry22
  have hN_blocks := (ContinuousLinearMap.blockOp_blockEntries N).symm
  have hNsa_blocks := hNsa
  rw [hN_blocks, ContinuousLinearMap.isSelfAdjoint_blockOp_iff] at hNsa_blocks
  have hM₁₁sa : IsSelfAdjoint M₁₁ := hNsa_blocks.1
  have hM₂₂sa : IsSelfAdjoint M₂₂ := hNsa_blocks.2.1
  have hM₂₁ : N.blockEntry21 = M₁₂.adjoint := by
    have h := congrArg ContinuousLinearMap.adjoint hNsa_blocks.2.2
    rw [ContinuousLinearMap.adjoint_adjoint] at h
    exact h.symm
  have hN_eq : N = ContinuousLinearMap.blockOp M₁₁ M₁₂ M₁₂.adjoint M₂₂ := by
    calc
      N = ContinuousLinearMap.blockOp M₁₁ M₁₂ N.blockEntry21 M₂₂ := hN_blocks
      _ = ContinuousLinearMap.blockOp M₁₁ M₁₂ M₁₂.adjoint M₂₂ := by rw [hM₂₁]
  have hM₂₂_norm : ‖M₂₂‖ ≤ ‖M‖ :=
    (ContinuousLinearMap.opNorm_blockEntry22_le N).trans_eq (norm_conjStarAlgEquiv e M)
  have hprod_lt : ‖M₂₂ ∘L A₀'‖ < 1 := by
    have h1 : ‖M₂₂ ∘L A₀'‖ ≤ ‖M‖ * ρ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul hM₂₂_norm hA₀'norm (norm_nonneg A₀') (norm_nonneg M))
    have h2 : ‖M‖ * ρ < 1 := by
      dsimp [ρ]
      rw [mul_one_div, div_lt_one (by positivity)]
      linarith [norm_nonneg M]
    exact h1.trans_lt h2
  let u₂₂ : (G₁ᗮ →L[ℂ] G₁ᗮ)ˣ := Units.oneSub (M₂₂ ∘L A₀') hprod_lt
  let S₂₂inv : G₁ᗮ →L[ℂ] G₁ᗮ := ↑u₂₂⁻¹
  have hA₀S₂₂_sa : IsSelfAdjoint (A₀' ∘L S₂₂inv) :=
    isSelfAdjoint_comp_oneSubInv hA₀'sa hM₂₂sa u₂₂ rfl
  let K₁ : G₁ →L[ℂ] G₁ := B₁ - M₁₁ - M₁₂ ∘L (A₀' ∘L S₂₂inv) ∘L M₁₂.adjoint
  have hK₁sa : IsSelfAdjoint K₁ :=
    (hB₁sa.sub hM₁₁sa).sub (isSelfAdjoint_comp_selfAdjoint_adjoint M₁₂ hA₀S₂₂_sa)
  obtain ⟨Z₁, hZ₁sa, hZ₁norm, hK₁Z₁_unit⟩ := exists_selfAdjoint_perturbation_isUnit K₁ hK₁sa hη
  let W_blk : WithLp 2 (G₁ × G₁ᗮ) →L[ℂ] WithLp 2 (G₁ × G₁ᗮ) :=
    ContinuousLinearMap.blockOp (-Z₁) 0 0 (0 : G₁ᗮ →L[ℂ] G₁ᗮ)
  let W : F₀ →L[ℂ] F₀ := e.conjStarAlgEquiv.symm W_blk
  have hWsa : IsSelfAdjoint W := by
    rw [← isSelfAdjoint_conjStarAlgEquiv_iff e, StarAlgEquiv.apply_symm_apply]
    exact ContinuousLinearMap.isSelfAdjoint_blockOp_iff.mpr
      ⟨hZ₁sa.neg, IsSelfAdjoint.zero _, by simp⟩
  have hWnorm : ‖W‖ ≤ η := by
    calc
      ‖W‖ = ‖e.conjStarAlgEquiv W‖ := (norm_conjStarAlgEquiv e W).symm
      _ = ‖W_blk‖ := by rw [StarAlgEquiv.apply_symm_apply]
      _ ≤ ‖-Z₁‖ := opNorm_blockOp_topLeft (-Z₁)
      _ = ‖Z₁‖ := norm_neg Z₁
      _ ≤ η := hZ₁norm
  have hconj : e.conjStarAlgEquiv (1 - (M + W) ∘L A₀) =
      ContinuousLinearMap.blockOp
        (1 - (M₁₁ - Z₁) ∘L A₁) (-(M₁₂ ∘L A₀')) (-(M₁₂.adjoint ∘L A₁)) (1 - M₂₂ ∘L A₀') := by
    rw [map_sub, map_one, ← ContinuousLinearMap.mul_def, map_mul, map_add,
      StarAlgEquiv.apply_symm_apply,
      show e.conjStarAlgEquiv M = ContinuousLinearMap.blockOp M₁₁ M₁₂ M₁₂.adjoint M₂₂ from hN_eq,
      heA₀, ← ContinuousLinearMap.blockOp_one]
    dsimp [W_blk]
    rw [← ContinuousLinearMap.blockOp_add, ContinuousLinearMap.blockOp_mul_blockOp,
      ← ContinuousLinearMap.blockOp_sub, ContinuousLinearMap.blockOp_eq_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [ContinuousLinearMap.comp_zero, sub_eq_add_neg]
    · simp [ContinuousLinearMap.comp_zero]
    · simp [ContinuousLinearMap.comp_zero]
    · simp [ContinuousLinearMap.comp_zero]
  have hSchur_eq :
      ContinuousLinearMap.opSchurComplement22 (1 - (M₁₁ - Z₁) ∘L A₁)
          (-(M₁₂ ∘L A₀')) (-(M₁₂.adjoint ∘L A₁)) S₂₂inv = (K₁ + Z₁) ∘L A₁ := by
    rw [ContinuousLinearMap.opSchurComplement22_def]
    dsimp [K₁]
    simp only [ContinuousLinearMap.sub_comp, ContinuousLinearMap.add_comp, hB₁A₁,
      ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg, neg_neg,
      ContinuousLinearMap.comp_assoc]
    abel
  have hA₁unit : IsUnit A₁ := isUnit_iff_exists.mpr ⟨B₁, hA₁B₁, hB₁A₁⟩
  have hSchur_unit : IsUnit ((K₁ + Z₁) ∘L A₁) := hK₁Z₁_unit.mul hA₁unit
  have hconj_unit : IsUnit (e.conjStarAlgEquiv (1 - (M + W) ∘L A₀)) := by
    rw [hconj]
    exact (ContinuousLinearMap.isUnit_blockOp_iff_of_inverse22 _ _ _
      u₂₂.mul_inv u₂₂.inv_mul).mpr (hSchur_eq ▸ hSchur_unit)
  have hunit : IsUnit (1 - (M + W) ∘L A₀) := by
    simpa only [StarAlgEquiv.symm_apply_apply] using hconj_unit.map e.conjStarAlgEquiv.symm
  exact ⟨W, hWsa, hWnorm, hunit⟩

private lemma exists_selfAdjoint_perturbation_isUnit_blockOp_equiv {E₂ F₀ : Type*}
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
    [NormedAddCommGroup F₀] [InnerProductSpace ℂ F₀] [CompleteSpace F₀]
    (A₀ : F₀ →L[ℂ] F₀) (hA₀sa : IsSelfAdjoint A₀)
    (L₂₂ : E₂ →L[ℂ] E₂) (hL₂₂sa : IsSelfAdjoint L₂₂) (eC : E₂ ≃L[ℂ] F₀)
    {η : ℝ} (hη : 0 < η) :
    ∃ Z₂ : E₂ →L[ℂ] E₂, IsSelfAdjoint Z₂ ∧ ‖Z₂‖ ≤ η ∧
      IsUnit (ContinuousLinearMap.blockOp A₀ eC.toContinuousLinearMap
        eC.toContinuousLinearMap.adjoint (L₂₂ + Z₂)) := by
  let C : E₂ →L[ℂ] F₀ := eC.toContinuousLinearMap
  let Cinv : F₀ →L[ℂ] E₂ := eC.symm.toContinuousLinearMap
  have hCCinv : C ∘L Cinv = 1 := by ext x; simp [C, Cinv]
  have hCinvC : Cinv ∘L C = 1 := by ext x; simp [C, Cinv]
  have hCinvAdj_Cadj : Cinv.adjoint ∘L C.adjoint = 1 := by
    rw [← ContinuousLinearMap.adjoint_comp, hCCinv, ContinuousLinearMap.adjoint_one]
  have hCadj_CinvAdj : C.adjoint ∘L Cinv.adjoint = 1 := by
    rw [← ContinuousLinearMap.adjoint_comp, hCinvC, ContinuousLinearMap.adjoint_one]
  let M_F : F₀ →L[ℂ] F₀ := Cinv.adjoint ∘L L₂₂ ∘L Cinv
  have hMFsa : IsSelfAdjoint M_F := isSelfAdjoint_adjoint_comp_selfAdjoint Cinv hL₂₂sa
  let η' : ℝ := η / (‖C‖ ^ 2 + 1)
  have hη' : 0 < η' := by positivity
  obtain ⟨W, hWsa, hWnorm, hunit⟩ :=
    exists_selfAdjoint_perturbation_isUnit_one_sub A₀ M_F hA₀sa hMFsa hη'
  let Z₂ : E₂ →L[ℂ] E₂ := C.adjoint ∘L W ∘L C
  have hZ₂sa : IsSelfAdjoint Z₂ := isSelfAdjoint_adjoint_comp_selfAdjoint C hWsa
  have hZ₂norm : ‖Z₂‖ ≤ η := by
    have h1 : ‖Z₂‖ ≤ ‖C.adjoint‖ * (‖W‖ * ‖C‖) :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    rw [LinearIsometryEquiv.norm_map] at h1
    have h2 : ‖C‖ * (‖W‖ * ‖C‖) ≤ ‖C‖ ^ 2 * η' := by
      calc
        ‖C‖ * (‖W‖ * ‖C‖) = ‖C‖ ^ 2 * ‖W‖ := by ring
        _ ≤ ‖C‖ ^ 2 * η' := mul_le_mul_of_nonneg_left hWnorm (sq_nonneg _)
    have h3 : ‖C‖ ^ 2 * η' ≤ η := by
      dsimp [η']
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [hη.le]
    exact h1.trans (h2.trans h3)
  have hconjZ₂ : Cinv.adjoint ∘L Z₂ ∘L Cinv = W := by
    calc
      Cinv.adjoint ∘L (C.adjoint ∘L W ∘L C) ∘L Cinv
          = (Cinv.adjoint ∘L C.adjoint) ∘L W ∘L (C ∘L Cinv) := by
        simp only [ContinuousLinearMap.comp_assoc]
      _ = W := by
        rw [hCinvAdj_Cadj, hCCinv, ContinuousLinearMap.one_def,
          ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]
  let Φ_R : WithLp 2 (F₀ × F₀) →L[ℂ] WithLp 2 (F₀ × E₂) :=
    ContinuousLinearMap.blockOp 1 0 0 Cinv
  let Φ_R_inv : WithLp 2 (F₀ × E₂) →L[ℂ] WithLp 2 (F₀ × F₀) :=
    ContinuousLinearMap.blockOp 1 0 0 C
  let Φ_L : WithLp 2 (F₀ × E₂) →L[ℂ] WithLp 2 (F₀ × F₀) :=
    ContinuousLinearMap.blockOp 1 0 0 Cinv.adjoint
  let Φ_L_inv : WithLp 2 (F₀ × F₀) →L[ℂ] WithLp 2 (F₀ × E₂) :=
    ContinuousLinearMap.blockOp 1 0 0 C.adjoint
  have hΦL : Φ_L_inv ∘L Φ_L = 1 := by
    dsimp [Φ_L_inv, Φ_L]
    rw [ContinuousLinearMap.blockOp_comp_blockOp, ← ContinuousLinearMap.blockOp_one]
    simp [ContinuousLinearMap.one_def, hCadj_CinvAdj]
  have hΦR : Φ_R ∘L Φ_R_inv = 1 := by
    dsimp [Φ_R, Φ_R_inv]
    rw [ContinuousLinearMap.blockOp_comp_blockOp, ← ContinuousLinearMap.blockOp_one]
    simp [ContinuousLinearMap.one_def, hCinvC]
  let B := ContinuousLinearMap.blockOp A₀ C C.adjoint (L₂₂ + Z₂)
  have hconjB : Φ_L ∘L B ∘L Φ_R = ContinuousLinearMap.blockOp A₀ 1 1 (M_F + W) := by
    dsimp [Φ_L, B, Φ_R]
    rw [ContinuousLinearMap.blockOp_comp_blockOp, ContinuousLinearMap.blockOp_comp_blockOp,
      ContinuousLinearMap.blockOp_eq_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [ContinuousLinearMap.one_def]
    · simp [ContinuousLinearMap.one_def, hCCinv]
    · simp [ContinuousLinearMap.one_def, hCinvAdj_Cadj]
    · simp only [ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp, zero_add,
        ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp, M_F, hconjZ₂]
  obtain ⟨u, hu⟩ := (isUnit_blockOp_one_offdiag_iff A₀ (M_F + W)).mpr hunit
  have hBunit : IsUnit B := by
    refine isUnit_iff_exists.mpr ⟨Φ_R ∘L ↑u⁻¹ ∘L Φ_L, ?_, ?_⟩
    · change B ∘L (Φ_R ∘L ↑u⁻¹ ∘L Φ_L) = 1
      calc
        B ∘L (Φ_R ∘L ↑u⁻¹ ∘L Φ_L)
            = (Φ_L_inv ∘L Φ_L) ∘L B ∘L Φ_R ∘L ↑u⁻¹ ∘L Φ_L := by
          rw [hΦL, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]
        _ = Φ_L_inv ∘L ((Φ_L ∘L B ∘L Φ_R) ∘L ↑u⁻¹) ∘L Φ_L := by
          simp only [ContinuousLinearMap.comp_assoc]
        _ = Φ_L_inv ∘L ((u : WithLp 2 (F₀ × F₀) →L[ℂ] WithLp 2 (F₀ × F₀)) ∘L ↑u⁻¹) ∘L Φ_L := by
          rw [hconjB, hu]
        _ = 1 := by
          conv_lhs =>
            rw [← ContinuousLinearMap.mul_def, u.mul_inv, ContinuousLinearMap.one_def,
              ContinuousLinearMap.id_comp]
          exact hΦL
    · change (Φ_R ∘L ↑u⁻¹ ∘L Φ_L) ∘L B = 1
      calc
        (Φ_R ∘L ↑u⁻¹ ∘L Φ_L) ∘L B
            = Φ_R ∘L ↑u⁻¹ ∘L Φ_L ∘L B ∘L (Φ_R ∘L Φ_R_inv) := by
          conv_rhs => rw [hΦR, ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id]
          simp only [ContinuousLinearMap.comp_assoc]
        _ = Φ_R ∘L (↑u⁻¹ ∘L (Φ_L ∘L B ∘L Φ_R)) ∘L Φ_R_inv := by
          simp only [ContinuousLinearMap.comp_assoc]
        _ = Φ_R ∘L (↑u⁻¹ ∘L (u : WithLp 2 (F₀ × F₀) →L[ℂ] WithLp 2 (F₀ × F₀))) ∘L Φ_R_inv := by
          rw [hconjB, hu]
        _ = 1 := by
          conv_lhs =>
            rw [← ContinuousLinearMap.mul_def, u.inv_mul, ContinuousLinearMap.one_def,
              ContinuousLinearMap.id_comp]
          exact hΦR
  exact ⟨Z₂, hZ₂sa, hZ₂norm, hBunit⟩

private lemma closedRange_adjoint_equiv_of_coercive {E₁' F₀ : Type*}
    [NormedAddCommGroup E₁'] [InnerProductSpace ℂ E₁'] [CompleteSpace E₁']
    [NormedAddCommGroup F₀] [InnerProductSpace ℂ F₀] [CompleteSpace F₀]
    (C₀ : E₁' →L[ℂ] F₀) {η : ℝ} (hη : 0 < η)
    (hcoer : ∀ x₀ : F₀, η * ‖x₀‖ ^ 2 ≤ ‖C₀.adjoint x₀‖ ^ 2) :
    IsClosed (C₀.adjoint.range : Set E₁') ∧
      (∀ w : C₀.adjoint.rangeᗮ, C₀ (w : E₁') = 0) ∧
      ∃ (_ : CompleteSpace C₀.adjoint.range) (eC : C₀.adjoint.range ≃L[ℂ] F₀),
        eC.toContinuousLinearMap = C₀ ∘L C₀.adjoint.range.subtypeL := by
  let δ : ℝ := Real.sqrt η
  have hδ : 0 < δ := Real.sqrt_pos.mpr hη
  have hnorm_le : ∀ x₀ : F₀, ‖x₀‖ ≤ δ⁻¹ * ‖C₀.adjoint x₀‖ := fun x₀ ↦ by
    have h1 : δ * ‖x₀‖ ≤ ‖C₀.adjoint x₀‖ := by
      have hsq : (δ * ‖x₀‖) ^ 2 ≤ ‖C₀.adjoint x₀‖ ^ 2 := by
        calc
          (δ * ‖x₀‖) ^ 2 = δ ^ 2 * ‖x₀‖ ^ 2 := by ring
          _ = η * ‖x₀‖ ^ 2 := by rw [Real.sq_sqrt hη.le]
          _ ≤ ‖C₀.adjoint x₀‖ ^ 2 := hcoer x₀
      nlinarith [norm_nonneg (C₀.adjoint x₀), mul_nonneg hδ.le (norm_nonneg x₀)]
    rw [inv_mul_eq_div, le_div_iff₀ hδ]
    linarith
  have hanti : AntilipschitzWith ⟨δ⁻¹, by positivity⟩ C₀.adjoint := by
    refine AntilipschitzWith.of_le_mul_dist fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact hnorm_le (x - y)
  have hclosed : IsClosed (C₀.adjoint.range : Set E₁') := by
    simpa [LinearMap.coe_range, ContinuousLinearMap.coe_coe] using
      hanti.isClosed_range C₀.adjoint.uniformContinuous
  have horth : ∀ w : C₀.adjoint.rangeᗮ, C₀ (w : E₁') = 0 := fun w ↦ by
    refine ext_inner_right ℂ fun x₀ ↦ ?_
    rw [inner_zero_left, ← ContinuousLinearMap.adjoint_inner_right]
    exact inner_eq_zero_symm.mp
      ((Submodule.mem_orthogonal _ _).mp w.2 (C₀.adjoint x₀) (LinearMap.mem_range_self _ x₀))
  have : CompleteSpace C₀.adjoint.range := hclosed.completeSpace_coe
  let C₀_res : C₀.adjoint.range →L[ℂ] F₀ := C₀ ∘L C₀.adjoint.range.subtypeL
  have hker : C₀_res.ker = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro ⟨u, ⟨x₀, hx₀⟩⟩ hu
    have h0 : C₀ u = 0 := hu
    have hx₀_sq : ‖x₀‖ ^ 2 ≤ 0 := by
      have hsq : η * ‖x₀‖ ^ 2 ≤ 0 := by
        calc
          η * ‖x₀‖ ^ 2 ≤ ‖C₀.adjoint x₀‖ ^ 2 := hcoer x₀
          _ = RCLike.re ⟪C₀.adjoint x₀, C₀.adjoint x₀⟫_ℂ := (inner_self_eq_norm_sq _).symm
          _ = RCLike.re ⟪x₀, C₀ (C₀.adjoint x₀)⟫_ℂ := by
            rw [ContinuousLinearMap.adjoint_inner_left]
          _ = RCLike.re ⟪x₀, C₀ u⟫_ℂ := by rw [show C₀.adjoint x₀ = u from hx₀]
          _ = 0 := by rw [h0, inner_zero_right, map_zero]
      nlinarith
    have hx₀0 : x₀ = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hx₀_sq (sq_nonneg _)))
    ext
    change u = 0
    rw [← hx₀, hx₀0, map_zero]
  have hGram_coer :
      ∀ x₀ : F₀, η * ‖x₀‖ ^ 2 ≤ RCLike.re ⟪(C₀ ∘L C₀.adjoint) x₀, x₀⟫_ℂ := fun x₀ ↦ by
    rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_right,
      inner_self_eq_norm_sq]
    exact hcoer x₀
  obtain ⟨R₀, hCR₀, _⟩ :=
    isUnit_iff_exists.mp (ContinuousLinearMap.isUnit_of_coercive _ hη hGram_coer)
  have hsurj : C₀_res.range = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro y
    refine ⟨⟨C₀.adjoint (R₀ y), LinearMap.mem_range_self _ _⟩, ?_⟩
    change C₀ (C₀.adjoint (R₀ y)) = y
    exact DFunLike.congr_fun hCR₀ y
  let eC : C₀.adjoint.range ≃L[ℂ] F₀ := ContinuousLinearEquiv.ofBijective C₀_res hker hsurj
  exact ⟨hclosed, horth, inferInstance, eC, by ext x; rfl⟩

private noncomputable def prodAssocLeftEquiv {E₁ E₂ F₁ F₀ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    [NormedAddCommGroup F₁] [NormedSpace ℂ F₁]
    [NormedAddCommGroup F₀] [NormedSpace ℂ F₀]
    (e₁ : E₁ ≃ₗᵢ[ℂ] WithLp 2 (F₁ × F₀)) :
    WithLp 2 (E₁ × E₂) ≃ₗᵢ[ℂ] WithLp 2 (F₁ × WithLp 2 (F₀ × E₂)) :=
  { toLinearEquiv :=
    { toFun := fun z ↦ WithLp.toLp 2 ((e₁ z.fst).fst, WithLp.toLp 2 ((e₁ z.fst).snd, z.snd))
      map_add' := fun x y ↦ WithLp.ofLp_injective 2 <| Prod.ext (by simp)
        (WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp))
      map_smul' := fun c x ↦ WithLp.ofLp_injective 2 <| Prod.ext (by simp)
        (WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp))
      invFun := fun w ↦ WithLp.toLp 2 (e₁.symm (WithLp.toLp 2 (w.fst, w.snd.fst)), w.snd.snd)
      left_inv := fun z ↦ by
        refine WithLp.ofLp_injective 2 <| Prod.ext ?_ rfl
        change e₁.symm (WithLp.toLp 2 ((e₁ z.fst).fst, (e₁ z.fst).snd)) = z.fst
        have h : WithLp.toLp 2 ((e₁ z.fst).fst, (e₁ z.fst).snd) = e₁ z.fst := rfl
        rw [h, e₁.symm_apply_apply]
      right_inv := fun w ↦ WithLp.ofLp_injective 2 <| Prod.ext (by simp)
        (WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp)) }
    norm_map' := fun z ↦ by
      change ‖WithLp.toLp 2 ((e₁ z.fst).fst, WithLp.toLp 2 ((e₁ z.fst).snd, z.snd))‖ = ‖z‖
      have hsq :
          ‖WithLp.toLp 2 ((e₁ z.fst).fst, WithLp.toLp 2 ((e₁ z.fst).snd, z.snd))‖ ^ 2 =
            ‖z‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2,
          WithLp.prod_norm_sq_eq_of_L2]
        change ‖(e₁ z.fst).fst‖ ^ 2 + (‖(e₁ z.fst).snd‖ ^ 2 + ‖z.snd‖ ^ 2) =
          ‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2
        have hesq : ‖(e₁ z.fst).fst‖ ^ 2 + ‖(e₁ z.fst).snd‖ ^ 2 = ‖z.fst‖ ^ 2 := by
          rw [← WithLp.prod_norm_sq_eq_of_L2, e₁.norm_map]
        linarith
      nlinarith [norm_nonneg (WithLp.toLp 2 ((e₁ z.fst).fst,
        WithLp.toLp 2 ((e₁ z.fst).snd, z.snd))), norm_nonneg z] }

private lemma prodAssocLeftEquiv_conj_blockOp {E₁ E₂ F₁ F₀ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
    [NormedAddCommGroup F₁] [InnerProductSpace ℂ F₁] [CompleteSpace F₁]
    [NormedAddCommGroup F₀] [InnerProductSpace ℂ F₀] [CompleteSpace F₀]
    (e₁ : E₁ ≃ₗᵢ[ℂ] WithLp 2 (F₁ × F₀))
    {A : E₁ →L[ℂ] E₁} {A₁ : F₁ →L[ℂ] F₁} {A₀ : F₀ →L[ℂ] F₀}
    (he₁A : e₁.conjStarAlgEquiv A = ContinuousLinearMap.blockOp A₁ 0 0 A₀)
    (C : E₂ →L[ℂ] E₁) (D : E₂ →L[ℂ] E₂) :
    let C₁ : E₂ →L[ℂ] F₁ :=
      WithLp.fstL 2 ℂ F₁ F₀ ∘L e₁.toLinearIsometry.toContinuousLinearMap ∘L C
    let C₀ : E₂ →L[ℂ] F₀ :=
      WithLp.sndL 2 ℂ F₁ F₀ ∘L e₁.toLinearIsometry.toContinuousLinearMap ∘L C
    let B_top : WithLp 2 (F₀ × E₂) →L[ℂ] F₁ := C₁ ∘L WithLp.sndL 2 ℂ F₀ E₂
    (prodAssocLeftEquiv e₁).conjStarAlgEquiv (ContinuousLinearMap.blockOp A C C.adjoint D) =
      ContinuousLinearMap.blockOp A₁ B_top B_top.adjoint
        (ContinuousLinearMap.blockOp A₀ C₀ C₀.adjoint D) := by
  intro C₁ C₀ B_top
  ext w
  refine WithLp.ofLp_injective 2 <| Prod.ext ?_ (WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_)
  · have hA : e₁ (A (e₁.symm (WithLp.toLp 2 (w.fst, w.snd.fst)))) =
        WithLp.toLp 2 (A₁ w.fst, A₀ w.snd.fst) := by
      have h1 := DFunLike.congr_fun he₁A (WithLp.toLp 2 (w.fst, w.snd.fst))
      simpa [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply] using h1
    change (e₁ (A (e₁.symm (WithLp.toLp 2 (w.fst, w.snd.fst))) + C w.snd.snd)).fst =
      A₁ w.fst + C₁ w.snd.snd
    rw [map_add, WithLp.add_fst, hA]
    rfl
  · have hA : e₁ (A (e₁.symm (WithLp.toLp 2 (w.fst, w.snd.fst)))) =
        WithLp.toLp 2 (A₁ w.fst, A₀ w.snd.fst) := by
      have h1 := DFunLike.congr_fun he₁A (WithLp.toLp 2 (w.fst, w.snd.fst))
      simpa [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply] using h1
    have hBadj : B_top.adjoint w.fst = WithLp.toLp 2 (0, C₁.adjoint w.fst) := by
      dsimp [B_top]
      rw [ContinuousLinearMap.adjoint_comp, WithLp.adjoint_sndL]
      rfl
    change (e₁ (A (e₁.symm (WithLp.toLp 2 (w.fst, w.snd.fst))) + C w.snd.snd)).snd =
      (B_top.adjoint w.fst).fst + (A₀ w.snd.fst + C₀ w.snd.snd)
    rw [map_add, WithLp.add_snd, hA, hBadj]
    simp [C₀]
  · have hBadj : B_top.adjoint w.fst = WithLp.toLp 2 (0, C₁.adjoint w.fst) := by
      dsimp [B_top]
      rw [ContinuousLinearMap.adjoint_comp, WithLp.adjoint_sndL]
      rfl
    have hCadj : C.adjoint (e₁.symm (WithLp.toLp 2 (w.fst, w.snd.fst))) =
        C₁.adjoint w.fst + C₀.adjoint w.snd.fst := by
      refine ext_inner_right ℂ fun y ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_left, inner_add_left,
        ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
      calc
        ⟪e₁.symm (WithLp.toLp 2 (w.fst, w.snd.fst)), C y⟫_ℂ
            = ⟪e₁ (e₁.symm (WithLp.toLp 2 (w.fst, w.snd.fst))), e₁ (C y)⟫_ℂ :=
          (e₁.inner_map_map _ _).symm
        _ = ⟪WithLp.toLp 2 (w.fst, w.snd.fst), e₁ (C y)⟫_ℂ := by rw [e₁.apply_symm_apply]
        _ = ⟪w.fst, C₁ y⟫_ℂ + ⟪w.snd.fst, C₀ y⟫_ℂ := by
          rw [WithLp.prod_inner_apply]; rfl
    change C.adjoint (e₁.symm (WithLp.toLp 2 (w.fst, w.snd.fst))) + D w.snd.snd =
      (B_top.adjoint w.fst).snd + (C₀.adjoint w.snd.fst + D w.snd.snd)
    rw [hBadj, hCadj]
    simp [add_assoc]

private noncomputable def prodAssocRightEquiv {F₀ E₁' E₂ E₃ : Type*}
    [NormedAddCommGroup F₀] [NormedSpace ℂ F₀]
    [NormedAddCommGroup E₁'] [NormedSpace ℂ E₁']
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℂ E₃]
    (e₂ : E₁' ≃ₗᵢ[ℂ] WithLp 2 (E₂ × E₃)) :
    WithLp 2 (F₀ × E₁') ≃ₗᵢ[ℂ] WithLp 2 (WithLp 2 (F₀ × E₂) × E₃) :=
  { toLinearEquiv :=
    { toFun := fun z ↦ WithLp.toLp 2 (WithLp.toLp 2 (z.fst, (e₂ z.snd).fst), (e₂ z.snd).snd)
      map_add' := fun x y ↦ WithLp.ofLp_injective 2 <| Prod.ext
        (WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp)) (by simp)
      map_smul' := fun c x ↦ WithLp.ofLp_injective 2 <| Prod.ext
        (WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp)) (by simp)
      invFun := fun w ↦ WithLp.toLp 2 (w.fst.fst, e₂.symm (WithLp.toLp 2 (w.fst.snd, w.snd)))
      left_inv := fun z ↦ by
        refine WithLp.ofLp_injective 2 <| Prod.ext rfl ?_
        change e₂.symm (WithLp.toLp 2 ((e₂ z.snd).fst, (e₂ z.snd).snd)) = z.snd
        have h : WithLp.toLp 2 ((e₂ z.snd).fst, (e₂ z.snd).snd) = e₂ z.snd := rfl
        rw [h, e₂.symm_apply_apply]
      right_inv := fun w ↦ WithLp.ofLp_injective 2 <| Prod.ext
        (WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp)) (by simp) }
    norm_map' := fun z ↦ by
      change ‖WithLp.toLp 2 (WithLp.toLp 2 (z.fst, (e₂ z.snd).fst), (e₂ z.snd).snd)‖ = ‖z‖
      have hsq :
          ‖WithLp.toLp 2 (WithLp.toLp 2 (z.fst, (e₂ z.snd).fst), (e₂ z.snd).snd)‖ ^ 2 =
            ‖z‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2,
          WithLp.prod_norm_sq_eq_of_L2]
        change (‖z.fst‖ ^ 2 + ‖(e₂ z.snd).fst‖ ^ 2) + ‖(e₂ z.snd).snd‖ ^ 2 =
          ‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2
        have hesq : ‖(e₂ z.snd).fst‖ ^ 2 + ‖(e₂ z.snd).snd‖ ^ 2 = ‖z.snd‖ ^ 2 := by
          rw [← WithLp.prod_norm_sq_eq_of_L2, e₂.norm_map]
        linarith
      nlinarith [norm_nonneg (WithLp.toLp 2
        (WithLp.toLp 2 (z.fst, (e₂ z.snd).fst), (e₂ z.snd).snd)), norm_nonneg z] }

private lemma prodAssocRightEquiv_conj_blockOp {F₀ E₁' : Type*}
    [NormedAddCommGroup F₀] [InnerProductSpace ℂ F₀] [CompleteSpace F₀]
    [NormedAddCommGroup E₁'] [InnerProductSpace ℂ E₁'] [CompleteSpace E₁']
    (E₂ : Submodule ℂ E₁') [CompleteSpace E₂]
    (A₀ : F₀ →L[ℂ] F₀) (C₀ : E₁' →L[ℂ] F₀) (D : E₁' →L[ℂ] E₁')
    (eC : E₂ ≃L[ℂ] F₀) (heC : eC.toContinuousLinearMap = C₀ ∘L E₂.subtypeL)
    (hC₀orth : ∀ v : E₂ᗮ, C₀ (v : E₁') = 0)
    {K₂₂ : E₂ →L[ℂ] E₂} {K₂₃ : E₂ᗮ →L[ℂ] E₂} {K₃₃ : E₂ᗮ →L[ℂ] E₂ᗮ}
    (he₂D : (orthDecompEquiv E₂).conjStarAlgEquiv D =
      ContinuousLinearMap.blockOp K₂₂ K₂₃ K₂₃.adjoint K₃₃) :
    let B_side : E₂ᗮ →L[ℂ] WithLp 2 (F₀ × E₂) := WithLp.inrL 2 ℂ F₀ E₂ ∘L K₂₃
    (prodAssocRightEquiv (orthDecompEquiv E₂)).conjStarAlgEquiv
        (ContinuousLinearMap.blockOp A₀ C₀ C₀.adjoint D) =
      ContinuousLinearMap.blockOp
        (ContinuousLinearMap.blockOp A₀ eC.toContinuousLinearMap
          eC.toContinuousLinearMap.adjoint K₂₂) B_side B_side.adjoint K₃₃ := by
  intro B_side
  let e₂ := orthDecompEquiv E₂
  have hC₀_apply : ∀ (x₂ : E₂) (x₃ : E₂ᗮ),
      C₀ (e₂.symm (WithLp.toLp 2 (x₂, x₃))) = eC x₂ := fun x₂ x₃ ↦ by
    have hsymm : e₂.symm (WithLp.toLp 2 (x₂, x₃)) = (x₂ : E₁') + (x₃ : E₁') := by
      simp [e₂]
    have heCx₂ : eC x₂ = C₀ (x₂ : E₁') := DFunLike.congr_fun heC x₂
    rw [hsymm, map_add, hC₀orth x₃, add_zero, heCx₂]
  have hC₀adj_fst : ∀ u₀ : F₀, (e₂ (C₀.adjoint u₀)).fst = eC.toContinuousLinearMap.adjoint u₀ :=
      fun u₀ ↦ by
    refine ext_inner_right ℂ fun x₂ ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    have hx₂ : e₂ (x₂ : E₁') = WithLp.toLp 2 (x₂, 0) := by
      refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
      · simp [e₂, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
      · simp [e₂]
    calc
      ⟪(e₂ (C₀.adjoint u₀)).fst, x₂⟫_ℂ
          = ⟪e₂ (C₀.adjoint u₀), WithLp.toLp 2 (x₂, 0)⟫_ℂ := by
        rw [WithLp.prod_inner_apply]; simp
      _ = ⟪e₂ (C₀.adjoint u₀), e₂ (x₂ : E₁')⟫_ℂ := by rw [hx₂]
      _ = ⟪C₀.adjoint u₀, (x₂ : E₁')⟫_ℂ := e₂.inner_map_map _ _
      _ = ⟪u₀, C₀ (x₂ : E₁')⟫_ℂ := ContinuousLinearMap.adjoint_inner_left _ _ _
      _ = ⟪u₀, eC.toContinuousLinearMap x₂⟫_ℂ := by rw [heC]; rfl
  have hC₀adj_snd : ∀ u₀ : F₀, (e₂ (C₀.adjoint u₀)).snd = 0 := fun u₀ ↦ by
    refine ext_inner_right ℂ fun x₃ ↦ ?_
    rw [inner_zero_left]
    have hx₃ : e₂ (x₃ : E₁') = WithLp.toLp 2 (0, x₃) := by
      refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
      · simp [e₂]
      · simp [e₂, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
    calc
      ⟪(e₂ (C₀.adjoint u₀)).snd, x₃⟫_ℂ
          = ⟪e₂ (C₀.adjoint u₀), WithLp.toLp 2 (0, x₃)⟫_ℂ := by
        rw [WithLp.prod_inner_apply]; simp
      _ = ⟪e₂ (C₀.adjoint u₀), e₂ (x₃ : E₁')⟫_ℂ := by rw [hx₃]
      _ = ⟪C₀.adjoint u₀, (x₃ : E₁')⟫_ℂ := e₂.inner_map_map _ _
      _ = ⟪u₀, C₀ (x₃ : E₁')⟫_ℂ := ContinuousLinearMap.adjoint_inner_left _ _ _
      _ = 0 := by rw [hC₀orth x₃, inner_zero_right]
  ext w
  refine WithLp.ofLp_injective 2 <| Prod.ext (WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_) ?_
  · change A₀ w.fst.fst + C₀ (e₂.symm (WithLp.toLp 2 (w.fst.snd, w.snd))) =
      (A₀ w.fst.fst + eC w.fst.snd) + (B_side w.snd).fst
    rw [hC₀_apply]
    simp [B_side]
  · have hD : e₂ (D (e₂.symm (WithLp.toLp 2 (w.fst.snd, w.snd)))) =
        WithLp.toLp 2 (K₂₂ w.fst.snd + K₂₃ w.snd, K₂₃.adjoint w.fst.snd + K₃₃ w.snd) := by
      have h1 := DFunLike.congr_fun he₂D (WithLp.toLp 2 (w.fst.snd, w.snd))
      simpa [e₂, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply] using h1
    change (e₂ (C₀.adjoint w.fst.fst + D (e₂.symm (WithLp.toLp 2 (w.fst.snd, w.snd))))).fst =
      (eC.toContinuousLinearMap.adjoint w.fst.fst + K₂₂ w.fst.snd) + (B_side w.snd).snd
    rw [map_add, WithLp.add_fst, hC₀adj_fst, hD]
    simp [B_side, add_assoc]
  · have hD : e₂ (D (e₂.symm (WithLp.toLp 2 (w.fst.snd, w.snd)))) =
        WithLp.toLp 2 (K₂₂ w.fst.snd + K₂₃ w.snd, K₂₃.adjoint w.fst.snd + K₃₃ w.snd) := by
      have h1 := DFunLike.congr_fun he₂D (WithLp.toLp 2 (w.fst.snd, w.snd))
      simpa [e₂, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply] using h1
    have hBadj : B_side.adjoint = K₂₃.adjoint ∘L WithLp.sndL 2 ℂ F₀ E₂ := by
      dsimp [B_side]
      rw [ContinuousLinearMap.adjoint_comp, WithLp.adjoint_inrL]
    change (e₂ (C₀.adjoint w.fst.fst + D (e₂.symm (WithLp.toLp 2 (w.fst.snd, w.snd))))).snd =
      B_side.adjoint w.fst + K₃₃ w.snd
    rw [map_add, WithLp.add_snd, hC₀adj_snd, zero_add, hD, hBadj]
    simp

private lemma row_gram_coercive_of_isClosed_range {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : H →L[ℂ] H) (hS : IsClosed (S.range : Set H)) [CompleteSpace S.range]
    {A : S.range →L[ℂ] S.range} (hAsa : IsSelfAdjoint A) (C : S.rangeᗮ →L[ℂ] S.range)
    (heS : (orthDecompEquiv S.range).conjStarAlgEquiv S =
      ContinuousLinearMap.blockOp A C 0 0) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ x : S.range, γ * ‖x‖ ^ 2 ≤ ‖A x‖ ^ 2 + ‖C.adjoint x‖ ^ 2 := by
  let _ := hS
  let e := orthDecompEquiv S.range
  let T_row : WithLp 2 (↥S.range × ↥S.rangeᗮ) →L[ℂ] ↥S.range :=
    WithLp.fstL 2 ℂ ↥S.range ↥S.rangeᗮ ∘L e.conjStarAlgEquiv S
  have hT_row_surj : T_row.range = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro x
    obtain ⟨w, hw⟩ : ∃ w : H, S w = (x : H) := x.2
    refine ⟨e w, ?_⟩
    change (e (S (e.symm (e w)))).fst = x
    rw [e.symm_apply_apply, hw]
    simp [e, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  obtain ⟨c, hc0, hc⟩ :=
    ((ContinuousLinearMap.douglas_range_tfae (ContinuousLinearMap.id ℂ ↥S.range) T_row).out 1 2).mp
      (hT_row_surj.symm ▸ le_top)
  let γ : ℝ := 1 / (c + 1) ^ 2
  refine ⟨γ, by positivity, fun x ↦ ?_⟩
  have h1 : ‖x‖ ≤ (c + 1) * ‖T_row.adjoint x‖ := by
    have h0 : ‖(ContinuousLinearMap.id ℂ ↥S.range).adjoint x‖ = ‖x‖ := by
      rw [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply]
    have hcx := hc x
    rw [h0] at hcx
    nlinarith [norm_nonneg (T_row.adjoint x)]
  have h2 : γ * ‖x‖ ^ 2 ≤ ‖T_row.adjoint x‖ ^ 2 := by
    have hsq : ‖x‖ ^ 2 ≤ ‖T_row.adjoint x‖ ^ 2 * (c + 1) ^ 2 := by
      have hsq0 := pow_le_pow_left₀ (norm_nonneg x) h1 2
      rw [mul_pow] at hsq0
      linarith
    calc
      γ * ‖x‖ ^ 2 = ‖x‖ ^ 2 / (c + 1) ^ 2 := by simp [γ, div_eq_inv_mul]
      _ ≤ ‖T_row.adjoint x‖ ^ 2 := by rw [div_le_iff₀ (by positivity)]; exact hsq
  have hTadj : T_row.adjoint x = WithLp.toLp 2 (A x, C.adjoint x) := by
    have hAadj : A.adjoint = A := by rw [← ContinuousLinearMap.star_eq_adjoint, hAsa.star_eq]
    dsimp [T_row]
    rw [heS, ContinuousLinearMap.adjoint_comp, WithLp.adjoint_fstL,
      ContinuousLinearMap.adjoint_blockOp, hAadj]
    simp
  have hnorm_sq : ‖T_row.adjoint x‖ ^ 2 = ‖A x‖ ^ 2 + ‖C.adjoint x‖ ^ 2 := by
    rw [hTadj, WithLp.prod_norm_sq_eq_of_L2]; simp
  linarith

private lemma c₀_coercive_of_spectral_split {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
    (A : E₁ →L[ℂ] E₁) (C : E₂ →L[ℂ] E₁) {γ : ℝ} (hγ : 0 < γ)
    (hrow : ∀ x : E₁, γ * ‖x‖ ^ 2 ≤ ‖A x‖ ^ 2 + ‖C.adjoint x‖ ^ 2)
    (F₁ : Submodule ℂ E₁) [CompleteSpace F₁]
    (e₁ : E₁ ≃ₗᵢ[ℂ] WithLp 2 (F₁ × F₁ᗮ))
    (A₁ : F₁ →L[ℂ] F₁) (A₀ : F₁ᗮ →L[ℂ] F₁ᗮ)
    (hA₀norm : ‖A₀‖ ≤ Real.sqrt (γ / 2))
    (he₁A : e₁.conjStarAlgEquiv A = ContinuousLinearMap.blockOp A₁ 0 0 A₀) :
    let C₀ : E₂ →L[ℂ] F₁ᗮ :=
      WithLp.sndL 2 ℂ F₁ F₁ᗮ ∘L e₁.toLinearIsometry.toContinuousLinearMap ∘L C
    ∀ x₀ : F₁ᗮ, (γ / 2) * ‖x₀‖ ^ 2 ≤ ‖C₀.adjoint x₀‖ ^ 2 := by
  intro C₀ x₀
  let x : E₁ := e₁.symm (WithLp.toLp 2 (0, x₀))
  have hx_norm : ‖x‖ ^ 2 = ‖x₀‖ ^ 2 := by
    have hesq : ‖e₁ x‖ ^ 2 = ‖x‖ ^ 2 := by rw [e₁.norm_map]
    rw [← hesq, show e₁ x = WithLp.toLp 2 (0, x₀) from e₁.apply_symm_apply _,
      WithLp.prod_norm_sq_eq_of_L2]
    simp
  have hAx_norm : ‖A x‖ ^ 2 ≤ (γ / 2) * ‖x₀‖ ^ 2 := by
    have hAx : e₁ (A x) = WithLp.toLp 2 (0, A₀ x₀) := by
      have h1 := DFunLike.congr_fun he₁A (WithLp.toLp 2 (0, x₀))
      simpa [x, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply] using h1
    have hAn : ‖A x‖ = ‖A₀ x₀‖ := by
      have hsq : ‖e₁ (A x)‖ ^ 2 = ‖A₀ x₀‖ ^ 2 := by
        rw [hAx, WithLp.prod_norm_sq_eq_of_L2]; simp
      rw [e₁.norm_map] at hsq
      nlinarith [norm_nonneg (A x), norm_nonneg (A₀ x₀)]
    have hle : ‖A x‖ ≤ Real.sqrt (γ / 2) * ‖x₀‖ := by
      rw [hAn]
      exact (ContinuousLinearMap.le_opNorm A₀ x₀).trans
        (mul_le_mul_of_nonneg_right hA₀norm (norm_nonneg x₀))
    calc
      ‖A x‖ ^ 2 ≤ (Real.sqrt (γ / 2) * ‖x₀‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
      _ = (γ / 2) * ‖x₀‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hCadj_eq : C₀.adjoint x₀ = C.adjoint x := by
    refine ext_inner_right ℂ fun y ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
    calc
      ⟪x₀, C₀ y⟫_ℂ = ⟪WithLp.toLp 2 (0, x₀), e₁ (C y)⟫_ℂ := by
        rw [WithLp.prod_inner_apply]; simp [C₀]
      _ = ⟪e₁ x, e₁ (C y)⟫_ℂ := by rw [e₁.apply_symm_apply]
      _ = ⟪x, C y⟫_ℂ := e₁.inner_map_map x (C y)
  have hrx := hrow x
  rw [hx_norm, ← hCadj_eq] at hrx
  linarith

private lemma schur11_dilation_eq {E₂ F₁ F₀ : Type*}
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
    [NormedAddCommGroup F₁] [InnerProductSpace ℂ F₁] [CompleteSpace F₁]
    [NormedAddCommGroup F₀] [InnerProductSpace ℂ F₀] [CompleteSpace F₀]
    (B₁ : F₁ →L[ℂ] F₁) (C₁ : E₂ →L[ℂ] F₁) (A₀ : F₀ →L[ℂ] F₀) (C₀ : E₂ →L[ℂ] F₀)
    (D₀ Z : E₂ →L[ℂ] E₂) :
    let B_top : WithLp 2 (F₀ × E₂) →L[ℂ] F₁ := C₁ ∘L WithLp.sndL 2 ℂ F₀ E₂
    ContinuousLinearMap.opSchurComplement11 B₁ B_top B_top.adjoint
        (ContinuousLinearMap.blockOp A₀ C₀ C₀.adjoint (D₀ + Z)) =
      ContinuousLinearMap.blockOp A₀ C₀ C₀.adjoint ((D₀ - C₁.adjoint ∘L B₁ ∘L C₁) + Z) := by
  intro B_top
  rw [ContinuousLinearMap.opSchurComplement11_def]
  have hcross : B_top.adjoint ∘L B₁ ∘L B_top =
      ContinuousLinearMap.blockOp (0 : F₀ →L[ℂ] F₀) 0 0 (C₁.adjoint ∘L B₁ ∘L C₁) := by
    have hBadj : B_top.adjoint = WithLp.inrL 2 ℂ F₀ E₂ ∘L C₁.adjoint := by
      dsimp [B_top]; rw [ContinuousLinearMap.adjoint_comp, WithLp.adjoint_sndL]
    rw [hBadj]
    ext z
    simp [B_top, ContinuousLinearMap.comp_assoc]
  rw [hcross, ← ContinuousLinearMap.blockOp_sub]
  simp only [sub_zero, ContinuousLinearMap.blockOp_eq_iff, true_and]
  abel

private lemma schur22_dilation_eq {F₀ E₂ E₃ : Type*}
    [NormedAddCommGroup F₀] [InnerProductSpace ℂ F₀] [CompleteSpace F₀]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
    [NormedAddCommGroup E₃] [InnerProductSpace ℂ E₃] [CompleteSpace E₃]
    (A₀ : F₀ →L[ℂ] F₀) (C₀' : E₂ →L[ℂ] F₀)
    (K₂₂ Z₂ : E₂ →L[ℂ] E₂) (K₂₃ : E₃ →L[ℂ] E₂) (K₃₃inv : E₃ →L[ℂ] E₃) :
    let B_side : E₃ →L[ℂ] WithLp 2 (F₀ × E₂) := WithLp.inrL 2 ℂ F₀ E₂ ∘L K₂₃
    ContinuousLinearMap.opSchurComplement22
        (ContinuousLinearMap.blockOp A₀ C₀' C₀'.adjoint (K₂₂ + Z₂))
        B_side B_side.adjoint K₃₃inv =
      ContinuousLinearMap.blockOp A₀ C₀' C₀'.adjoint
        ((K₂₂ - K₂₃ ∘L K₃₃inv ∘L K₂₃.adjoint) + Z₂) := by
  intro B_side
  rw [ContinuousLinearMap.opSchurComplement22_def]
  have hcross : B_side ∘L K₃₃inv ∘L B_side.adjoint =
      ContinuousLinearMap.blockOp (0 : F₀ →L[ℂ] F₀) 0 0 (K₂₃ ∘L K₃₃inv ∘L K₂₃.adjoint) := by
    have hBadj : B_side.adjoint = K₂₃.adjoint ∘L WithLp.sndL 2 ℂ F₀ E₂ := by
      dsimp [B_side]; rw [ContinuousLinearMap.adjoint_comp, WithLp.adjoint_inrL]
    rw [hBadj]
    ext z
    simp [B_side, ContinuousLinearMap.comp_assoc]
  rw [hcross, ← ContinuousLinearMap.blockOp_sub]
  simp only [sub_zero, ContinuousLinearMap.blockOp_eq_iff, true_and]
  abel

private lemma dilation_isUnit_of_schur_blocks {E₁ E₁' F₁ F₀ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₁'] [InnerProductSpace ℂ E₁'] [CompleteSpace E₁']
    [NormedAddCommGroup F₁] [InnerProductSpace ℂ F₁] [CompleteSpace F₁]
    [NormedAddCommGroup F₀] [InnerProductSpace ℂ F₀] [CompleteSpace F₀]
    (e₁ : E₁ ≃ₗᵢ[ℂ] WithLp 2 (F₁ × F₀))
    (E₂ : Submodule ℂ E₁') [CompleteSpace E₂]
    (A : E₁ →L[ℂ] E₁) (C : E₁' →L[ℂ] E₁) (D₀ Z : E₁' →L[ℂ] E₁')
    {A₁ B₁ : F₁ →L[ℂ] F₁} {A₀ : F₀ →L[ℂ] F₀}
    (he₁A : e₁.conjStarAlgEquiv A = ContinuousLinearMap.blockOp A₁ 0 0 A₀)
    (hA₁B₁ : A₁ ∘L B₁ = 1) (hB₁A₁ : B₁ ∘L A₁ = 1)
    (eC : E₂ ≃L[ℂ] F₀)
    (heC : eC.toContinuousLinearMap =
      (WithLp.sndL 2 ℂ F₁ F₀ ∘L e₁.toLinearIsometry.toContinuousLinearMap ∘L C) ∘L E₂.subtypeL)
    (hC₀orth : ∀ v : E₂ᗮ,
      (WithLp.sndL 2 ℂ F₁ F₀ ∘L e₁.toLinearIsometry.toContinuousLinearMap ∘L C) (v : E₁') = 0)
    {K₂₂ Z₂ : E₂ →L[ℂ] E₂} {K₂₃ : E₂ᗮ →L[ℂ] E₂} {K₃₃ Z₃ K₃₃inv : E₂ᗮ →L[ℂ] E₂ᗮ}
    (hK : (orthDecompEquiv E₂).conjStarAlgEquiv
        (D₀ - (WithLp.fstL 2 ℂ F₁ F₀ ∘L e₁.toLinearIsometry.toContinuousLinearMap ∘L C).adjoint ∘L
          B₁ ∘L (WithLp.fstL 2 ℂ F₁ F₀ ∘L e₁.toLinearIsometry.toContinuousLinearMap ∘L C)) =
      ContinuousLinearMap.blockOp K₂₂ K₂₃ K₂₃.adjoint K₃₃)
    (hZ : (orthDecompEquiv E₂).conjStarAlgEquiv Z = ContinuousLinearMap.blockOp Z₂ 0 0 Z₃)
    (hK₃₃_mul : (K₃₃ + Z₃) ∘L K₃₃inv = 1) (hK₃₃_inv_mul : K₃₃inv ∘L (K₃₃ + Z₃) = 1)
    (hBlkUnit : IsUnit (ContinuousLinearMap.blockOp A₀ eC.toContinuousLinearMap
      eC.toContinuousLinearMap.adjoint ((K₂₂ - K₂₃ ∘L K₃₃inv ∘L K₂₃.adjoint) + Z₂))) :
    IsUnit (ContinuousLinearMap.blockOp A C C.adjoint (D₀ + Z)) := by
  let C₁ : E₁' →L[ℂ] F₁ :=
    WithLp.fstL 2 ℂ F₁ F₀ ∘L e₁.toLinearIsometry.toContinuousLinearMap ∘L C
  let C₀ : E₁' →L[ℂ] F₀ :=
    WithLp.sndL 2 ℂ F₁ F₀ ∘L e₁.toLinearIsometry.toContinuousLinearMap ∘L C
  let D₁ : E₁' →L[ℂ] E₁' := D₀ - C₁.adjoint ∘L B₁ ∘L C₁
  let e₂ := orthDecompEquiv E₂
  have hDZ_eq : e₂.conjStarAlgEquiv (D₁ + Z) =
      ContinuousLinearMap.blockOp (K₂₂ + Z₂) K₂₃ K₂₃.adjoint (K₃₃ + Z₃) := by
    rw [map_add, hK, hZ, ← ContinuousLinearMap.blockOp_add]
    simp
  have hStep2_unit : IsUnit (ContinuousLinearMap.blockOp A₀ C₀ C₀.adjoint (D₁ + Z)) := by
    have hconj : (prodAssocRightEquiv e₂).conjStarAlgEquiv
          (ContinuousLinearMap.blockOp A₀ C₀ C₀.adjoint (D₁ + Z)) =
        ContinuousLinearMap.blockOp
          (ContinuousLinearMap.blockOp A₀ eC.toContinuousLinearMap
            eC.toContinuousLinearMap.adjoint (K₂₂ + Z₂))
          (WithLp.inrL 2 ℂ F₀ E₂ ∘L K₂₃)
          (WithLp.inrL 2 ℂ F₀ E₂ ∘L K₂₃).adjoint (K₃₃ + Z₃) :=
      prodAssocRightEquiv_conj_blockOp E₂ A₀ C₀ (D₁ + Z) eC heC hC₀orth hDZ_eq
    have hSchur2 := schur22_dilation_eq A₀ eC.toContinuousLinearMap K₂₂ Z₂ K₂₃ K₃₃inv
    have hunit_conj : IsUnit ((prodAssocRightEquiv e₂).conjStarAlgEquiv
        (ContinuousLinearMap.blockOp A₀ C₀ C₀.adjoint (D₁ + Z))) := by
      rw [hconj]
      exact (ContinuousLinearMap.isUnit_blockOp_iff_of_inverse22 _ _ _
        hK₃₃_mul hK₃₃_inv_mul).mpr (hSchur2.symm ▸ hBlkUnit)
    simpa only [StarAlgEquiv.symm_apply_apply] using
      hunit_conj.map (prodAssocRightEquiv e₂).conjStarAlgEquiv.symm
  have hconj := prodAssocLeftEquiv_conj_blockOp e₁ he₁A C (D₀ + Z)
  have hSchur1 := schur11_dilation_eq B₁ C₁ A₀ C₀ D₀ Z
  have hunit_conj : IsUnit ((prodAssocLeftEquiv e₁).conjStarAlgEquiv
      (ContinuousLinearMap.blockOp A C C.adjoint (D₀ + Z))) := by
    rw [hconj]
    exact (ContinuousLinearMap.isUnit_blockOp_iff_of_inverse11 _ _ _
      hA₁B₁ hB₁A₁).mpr (hSchur1.symm ▸ hStep2_unit)
  simpa only [StarAlgEquiv.symm_apply_apply] using
    hunit_conj.map (prodAssocLeftEquiv e₁).conjStarAlgEquiv.symm

private lemma exists_botRight_perturbation_isUnit {E₁ E₁' : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₁'] [InnerProductSpace ℂ E₁'] [CompleteSpace E₁']
    (A : E₁ →L[ℂ] E₁) (hAsa : IsSelfAdjoint A) (C : E₁' →L[ℂ] E₁)
    (D₀ : E₁' →L[ℂ] E₁') (hD₀sa : IsSelfAdjoint D₀)
    {γ η : ℝ} (hγ : 0 < γ) (hη : 0 < η)
    (hrow_coer : ∀ x : E₁, γ * ‖x‖ ^ 2 ≤ ‖A x‖ ^ 2 + ‖C.adjoint x‖ ^ 2) :
    ∃ Z : E₁' →L[ℂ] E₁', IsSelfAdjoint Z ∧ ‖Z‖ ≤ η ∧
      IsUnit (ContinuousLinearMap.blockOp A C C.adjoint (D₀ + Z)) := by
  obtain ⟨F₁, _, e₁, A₁, B₁, A₀, hA₁sa, hB₁sa, hA₀sa, hA₁B₁, hB₁A₁, hA₀norm, he₁A⟩ :=
    exists_spectral_threshold_split hAsa (r := Real.sqrt (γ / 2))
      (Real.sqrt_pos.mpr (by positivity))
  let C₁ : E₁' →L[ℂ] F₁ :=
    WithLp.fstL 2 ℂ F₁ F₁ᗮ ∘L e₁.toLinearIsometry.toContinuousLinearMap ∘L C
  let C₀ : E₁' →L[ℂ] F₁ᗮ :=
    WithLp.sndL 2 ℂ F₁ F₁ᗮ ∘L e₁.toLinearIsometry.toContinuousLinearMap ∘L C
  have hC₀_coer : ∀ x₀ : F₁ᗮ, (γ / 2) * ‖x₀‖ ^ 2 ≤ ‖C₀.adjoint x₀‖ ^ 2 :=
    c₀_coercive_of_spectral_split A C hγ hrow_coer F₁ e₁ A₁ A₀ hA₀norm he₁A
  obtain ⟨_, hC₀orth, instE₂, eC, heC⟩ :=
    closedRange_adjoint_equiv_of_coercive C₀ (by positivity) hC₀_coer
  let E₂ := C₀.adjoint.range
  have : CompleteSpace E₂ := instE₂
  let e₂ : E₁' ≃ₗᵢ[ℂ] WithLp 2 (E₂ × E₂ᗮ) := orthDecompEquiv E₂
  let D₁ : E₁' →L[ℂ] E₁' := D₀ - C₁.adjoint ∘L B₁ ∘L C₁
  have hD₁sa : IsSelfAdjoint D₁ :=
    hD₀sa.sub (isSelfAdjoint_adjoint_comp_selfAdjoint C₁ hB₁sa)
  let K := e₂.conjStarAlgEquiv D₁
  have hKsa : IsSelfAdjoint K := (isSelfAdjoint_conjStarAlgEquiv_iff e₂).mpr hD₁sa
  let K₂₂ := K.blockEntry11
  let K₂₃ := K.blockEntry12
  let K₃₃ := K.blockEntry22
  have hK_eq : K = ContinuousLinearMap.blockOp K₂₂ K₂₃ K₂₃.adjoint K₃₃ := by
    have hfull := (ContinuousLinearMap.blockOp_blockEntries K).symm
    have hKsa' := hKsa
    rw [hfull, ContinuousLinearMap.isSelfAdjoint_blockOp_iff] at hKsa'
    have h21 : K.blockEntry21 = K₂₃.adjoint := by
      have h1 := congrArg ContinuousLinearMap.adjoint hKsa'.2.2
      rw [ContinuousLinearMap.adjoint_adjoint] at h1
      exact h1.symm
    calc
      K = ContinuousLinearMap.blockOp K₂₂ K₂₃ K.blockEntry21 K₃₃ := hfull
      _ = ContinuousLinearMap.blockOp K₂₂ K₂₃ K₂₃.adjoint K₃₃ := by rw [h21]
  have hKsa_blocks := hKsa
  rw [hK_eq, ContinuousLinearMap.isSelfAdjoint_blockOp_iff] at hKsa_blocks
  have hK₂₂sa : IsSelfAdjoint K₂₂ := hKsa_blocks.1
  have hK₃₃sa : IsSelfAdjoint K₃₃ := hKsa_blocks.2.1
  obtain ⟨Z₃, hZ₃sa, hZ₃norm, hK₃₃unit⟩ :=
    exists_selfAdjoint_perturbation_isUnit K₃₃ hK₃₃sa hη
  obtain ⟨K₃₃inv, hK₃₃inv_sa, hK₃₃_mul, hK₃₃_inv_mul⟩ :=
    exists_inv_of_isSelfAdjoint_isUnit (hK₃₃sa.add hZ₃sa) hK₃₃unit
  let L₂₂ : E₂ →L[ℂ] E₂ := K₂₂ - K₂₃ ∘L K₃₃inv ∘L K₂₃.adjoint
  have hL₂₂sa : IsSelfAdjoint L₂₂ :=
    hK₂₂sa.sub (isSelfAdjoint_comp_selfAdjoint_adjoint K₂₃ hK₃₃inv_sa)
  obtain ⟨Z₂, hZ₂sa, hZ₂norm, hBlkUnit⟩ :=
    exists_selfAdjoint_perturbation_isUnit_blockOp_equiv A₀ hA₀sa L₂₂ hL₂₂sa eC hη
  let Z_blk := ContinuousLinearMap.blockOp Z₂ 0 0 Z₃
  let Z : E₁' →L[ℂ] E₁' := e₂.conjStarAlgEquiv.symm Z_blk
  have hZsa : IsSelfAdjoint Z := by
    rw [← isSelfAdjoint_conjStarAlgEquiv_iff e₂, StarAlgEquiv.apply_symm_apply]
    exact ContinuousLinearMap.isSelfAdjoint_blockOp_iff.mpr ⟨hZ₂sa, hZ₃sa, by simp⟩
  have hZnorm : ‖Z‖ ≤ η := by
    calc
      ‖Z‖ = ‖e₂.conjStarAlgEquiv Z‖ := (norm_conjStarAlgEquiv e₂ Z).symm
      _ = ‖Z_blk‖ := by rw [StarAlgEquiv.apply_symm_apply]
      _ ≤ max ‖Z₂‖ ‖Z₃‖ := opNorm_blockOp_diag Z₂ Z₃
      _ ≤ η := max_le hZ₂norm hZ₃norm
  have hZ_conj : e₂.conjStarAlgEquiv Z = ContinuousLinearMap.blockOp Z₂ 0 0 Z₃ :=
    StarAlgEquiv.apply_symm_apply e₂.conjStarAlgEquiv Z_blk
  have hK_blk : (orthDecompEquiv E₂).conjStarAlgEquiv
      (D₀ - C₁.adjoint ∘L B₁ ∘L C₁) =
      ContinuousLinearMap.blockOp K₂₂ K₂₃ K₂₃.adjoint K₃₃ := hK_eq
  have hBlkUnit' : IsUnit (ContinuousLinearMap.blockOp A₀ eC.toContinuousLinearMap
      eC.toContinuousLinearMap.adjoint
      ((K₂₂ - K₂₃ ∘L K₃₃inv ∘L K₂₃.adjoint) + Z₂)) := hBlkUnit
  have hunit := dilation_isUnit_of_schur_blocks (A₀ := A₀) (B₁ := B₁)
    (K₂₂ := K₂₂) (K₂₃ := K₂₃) (K₃₃ := K₃₃) (Z₂ := Z₂) (Z₃ := Z₃) (K₃₃inv := K₃₃inv)
    e₁ E₂ A C D₀ Z he₁A hA₁B₁ hB₁A₁ eC heC hC₀orth
    hK_blk hZ_conj hK₃₃_mul hK₃₃_inv_mul hBlkUnit'
  exact ⟨Z, hZsa, hZnorm, hunit⟩

end PrivateHelpers

/-! ### 4. Invertible closed-range dilations and polar convergence equivalence -/

section ClosedRangeDilation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Every closed-range operator `S` in `MemProjMulHermitian` with `‖S‖ < 2` admits an invertible
(hence closed-range) self-adjoint dilation `T₀` satisfying `S = rangeProj S ∘L T₀` and
`‖T₀‖ < 2`. -/
theorem MemProjMulHermitian.exists_isSelfAdjoint_isUnit_dilation_lt_two {S : H →L[ℂ] H}
    (h : MemProjMulHermitian S) (hS : IsClosed (S.range : Set H)) (hSnorm : ‖S‖ < 2) :
    ∃ T₀ : H →L[ℂ] H, IsSelfAdjoint T₀ ∧ IsUnit T₀ ∧ S = rangeProj S ∘L T₀ ∧ ‖T₀‖ < 2 := by
  obtain ⟨B₀, hB₀sa, hSB₀, hB₀norm⟩ := h.exists_selfAdjoint_dilation_opNorm_eq
  let E₁ : Submodule ℂ H := S.range
  have : CompleteSpace E₁ := hS.completeSpace_coe
  let e : H ≃ₗᵢ[ℂ] WithLp 2 (E₁ × E₁ᗮ) := orthDecompEquiv E₁
  have heProj : e.conjStarAlgEquiv (rangeProj S) =
      ContinuousLinearMap.blockOp (1 : E₁ →L[ℂ] E₁) 0 0 (0 : E₁ᗮ →L[ℂ] E₁ᗮ) := by
    rw [rangeProj_eq_starProjection_of_hasOrthogonalProjection hS]
    exact conj_orthDecompEquiv_starProjection E₁
  let M₀ := e.conjStarAlgEquiv B₀
  have hM₀sa : IsSelfAdjoint M₀ := (isSelfAdjoint_conjStarAlgEquiv_iff e).mpr hB₀sa
  let A : E₁ →L[ℂ] E₁ := M₀.blockEntry11
  let C : E₁ᗮ →L[ℂ] E₁ := M₀.blockEntry12
  let D₀ : E₁ᗮ →L[ℂ] E₁ᗮ := M₀.blockEntry22
  have hM₀_eq : M₀ = ContinuousLinearMap.blockOp A C C.adjoint D₀ := by
    have hfull := (ContinuousLinearMap.blockOp_blockEntries M₀).symm
    have hM₀sa' := hM₀sa
    rw [hfull, ContinuousLinearMap.isSelfAdjoint_blockOp_iff] at hM₀sa'
    have h21 : M₀.blockEntry21 = C.adjoint := by
      have h1 := congrArg ContinuousLinearMap.adjoint hM₀sa'.2.2
      rw [ContinuousLinearMap.adjoint_adjoint] at h1
      exact h1.symm
    calc
      M₀ = ContinuousLinearMap.blockOp A C M₀.blockEntry21 D₀ := hfull
      _ = ContinuousLinearMap.blockOp A C C.adjoint D₀ := by rw [h21]
  have hM₀sa_blocks := hM₀sa
  rw [hM₀_eq, ContinuousLinearMap.isSelfAdjoint_blockOp_iff] at hM₀sa_blocks
  have hAsa : IsSelfAdjoint A := hM₀sa_blocks.1
  have hD₀sa : IsSelfAdjoint D₀ := hM₀sa_blocks.2.1
  have heS : e.conjStarAlgEquiv S = ContinuousLinearMap.blockOp A C 0 0 := by
    have h1 := congrArg e.conjStarAlgEquiv hSB₀
    rw [← ContinuousLinearMap.mul_def, map_mul, heProj] at h1
    change e.conjStarAlgEquiv S = ContinuousLinearMap.blockOp 1 0 0 0 * M₀ at h1
    rw [hM₀_eq, ContinuousLinearMap.blockOp_mul_blockOp] at h1
    simpa [ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp,
      ContinuousLinearMap.zero_comp] using h1
  obtain ⟨γ, hγ, hrow_coer⟩ := row_gram_coercive_of_isClosed_range S hS hAsa C heS
  let η : ℝ := (2 - ‖S‖) / 2
  have hη : 0 < η := by dsimp [η]; linarith
  obtain ⟨Z, hZsa, hZnorm, hBlkUnit⟩ :=
    exists_botRight_perturbation_isUnit A hAsa C D₀ hD₀sa hγ hη hrow_coer
  let M : WithLp 2 (E₁ × E₁ᗮ) →L[ℂ] WithLp 2 (E₁ × E₁ᗮ) :=
    M₀ + ContinuousLinearMap.blockOp 0 0 0 Z
  let T₀ : H →L[ℂ] H := e.conjStarAlgEquiv.symm M
  have hT₀sa : IsSelfAdjoint T₀ := by
    rw [← isSelfAdjoint_conjStarAlgEquiv_iff e, StarAlgEquiv.apply_symm_apply]
    exact hM₀sa.add (ContinuousLinearMap.isSelfAdjoint_blockOp_iff.mpr
      ⟨IsSelfAdjoint.zero _, hZsa, by simp⟩)
  have hST₀ : S = rangeProj S ∘L T₀ := by
    apply e.conjStarAlgEquiv.injective
    change e.conjStarAlgEquiv S = e.conjStarAlgEquiv (rangeProj S ∘L T₀)
    rw [heS, ← ContinuousLinearMap.mul_def, map_mul, heProj, StarAlgEquiv.apply_symm_apply]
    dsimp [M]
    rw [hM₀_eq, ← ContinuousLinearMap.blockOp_add, ContinuousLinearMap.blockOp_mul_blockOp]
    simp [ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp,
      ContinuousLinearMap.zero_comp, add_zero]
  have hT₀norm : ‖T₀‖ < 2 := by
    have hM₀norm : ‖M₀‖ = ‖S‖ := (norm_conjStarAlgEquiv e B₀).trans hB₀norm
    have hZblknorm : ‖ContinuousLinearMap.blockOp (0 : E₁ →L[ℂ] E₁) 0 0 Z‖ ≤ η :=
      (opNorm_blockOp_botRight Z).trans hZnorm
    calc
      ‖T₀‖ = ‖e.conjStarAlgEquiv T₀‖ := (norm_conjStarAlgEquiv e T₀).symm
      _ = ‖M‖ := by rw [StarAlgEquiv.apply_symm_apply]
      _ ≤ ‖M₀‖ + ‖ContinuousLinearMap.blockOp (0 : E₁ →L[ℂ] E₁) 0 0 Z‖ := norm_add_le _ _
      _ ≤ ‖S‖ + η := by linarith
      _ < 2 := by dsimp [η]; linarith
  have hM_eq : M = ContinuousLinearMap.blockOp A C C.adjoint (D₀ + Z) := by
    dsimp [M]
    conv_lhs => rw [hM₀_eq, ← ContinuousLinearMap.blockOp_add]
    simp
  have hM_unit : IsUnit M := by
    rw [hM_eq]
    exact hBlkUnit
  have hT₀unit : IsUnit T₀ := hM_unit.map e.conjStarAlgEquiv.symm
  exact ⟨T₀, hT₀sa, hT₀unit, hST₀, hT₀norm⟩

/-- For a closed-range operator `S` in `MemProjMulHermitian`, the polar proper splitting of `S`
converges if and only if there exists a closed-range self-adjoint dilation `T₀` with
`S = rangeProj S ∘L T₀` whose polar proper splitting converges. -/
theorem MemProjMulHermitian.polarSplittingConverges_iff_exists_selfAdjoint_dilation
    {S : H →L[ℂ] H} (h : MemProjMulHermitian S) (hS : IsClosed (S.range : Set H)) :
    PolarSplittingConverges S hS ↔
      ∃ (T₀ : H →L[ℂ] H) (hT₀ : IsClosed (T₀.range : Set H)),
        IsSelfAdjoint T₀ ∧ S = rangeProj S ∘L T₀ ∧ PolarSplittingConverges T₀ hT₀ := by
  refine ⟨fun hconv ↦ ?_, ?_⟩
  · have hSnorm : ‖S‖ < 2 := (polarSplittingConverges_iff_opNorm_lt_two hS).mp hconv
    obtain ⟨T₀, hT₀sa, hT₀unit, hST₀, hT₀norm⟩ :=
      h.exists_isSelfAdjoint_isUnit_dilation_lt_two hS hSnorm
    have hT₀top : T₀.range = ⊤ :=
      LinearMap.range_eq_top.mpr (ContinuousLinearMap.isUnit_iff_bijective.mp hT₀unit).surjective
    have hT₀univ : (T₀.range : Set H) = Set.univ := by rw [hT₀top]; rfl
    have hT₀closed : IsClosed (T₀.range : Set H) := by rw [hT₀univ]; exact isClosed_univ
    exact ⟨T₀, hT₀closed, hT₀sa, hST₀,
      (polarSplittingConverges_iff_opNorm_lt_two hT₀closed).mpr hT₀norm⟩
  · rintro ⟨T₀, hT₀closed, _, hST₀, hconv⟩
    exact polarSplittingConverges_of_eq_rangeProj_comp hS hT₀closed hST₀ hconv

end ClosedRangeDilation

end Papers.arxiv_2403_10247
