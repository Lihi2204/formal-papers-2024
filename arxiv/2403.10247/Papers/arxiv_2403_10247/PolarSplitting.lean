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

public import PaperLib.Analysis.InnerProductSpace.OperatorOrder
public import Papers.arxiv_2403_10247.Defs
import PaperLib.Analysis.InnerProductSpace.BlockPositivity
import PaperLib.Analysis.InnerProductSpace.MoorePenroseOrder
import TauCeti.Analysis.InnerProductSpace.BorelCalculus.Basic

/-!
# Polar Proper Splittings of Hilbert Space Operators

Formalization of Section 4 (Definition 4.1 through Remark 4.7, *The polar proper splitting*,
through finite-dimensional order separation examples) of *Proper splittings of Hilbert space
operators* by Guillermina Fongi and María Celeste Gonzalez (`arXiv:2403.10247v1`), proved under
standard Lean axioms:

1. **Polar splitting identities**: algebraic formulas `U_T* V = P_{T*} - |T|` and
   `V U_T* = P_T - |T*|`, self-adjointness, conjugation formulas, and norm equality
   `‖U_T - T‖ = ‖P_{T*} - |T|‖`.
2. **Positivity characterization and sign correction**: counterexample on `ℂ¹` (`T = (1/2) I`)
   refuting the transposed-sign inequality `(P_T - |T*|)^2 ≤ λ (|T*| - P_T)`, together with the
   repaired equivalence `0 ≤ U_T* V ↔ ‖T‖ ≤ 1 ↔ ∃ λ ≥ 0, (P_T - |T*|)^2 ≤ λ (P_T - |T*|)`.
3. **Convergence theorem**: four-way equivalence between `PolarSplittingConverges T hT`,
   `‖U_T - T‖ < 1`, `‖P_{T*} - |T|‖ < 1`, and `‖T‖ < 2` for closed-range operators `T`.
4. **Star-order monotonicity and induced splittings**: convergence transfer, spectral-radius
   monotonicity `ρ(U_S* W) ≤ ρ(U_T* V)`, and projection formulas `U_S = P_S U_T` and `W = P_S V`
   whenever `S` is below `T` in the star order.
5. **Finite-dimensional separation examples**: explicit operators on `EuclideanSpace ℂ (Fin 3)`
   exhibiting strict spectral-radius decrease under `StarOrder` and failure of convergence
   transfer under `MinusOrder` and `SharpOrder`.
-/

public section

open scoped InnerProduct InnerProductSpace ENNReal NNReal Topology

namespace Papers.arxiv_2403_10247

section PolarIdentities

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma rangeProj_comp_polarFactor (T : H →L[ℂ] H) :
    rangeProj T ∘L T.polarFactor = T.polarFactor := by
  ext x; rw [ContinuousLinearMap.comp_apply, rangeProj_def, Submodule.starProjection_eq_self_iff,
    ← T.range_polarFactor]; exact LinearMap.mem_range_self _ x

private lemma polarFactor_comp_rangeProj_adjoint (T : H →L[ℂ] H) :
    T.polarFactor ∘L rangeProj T.adjoint = T.polarFactor := by
  apply ContinuousLinearMap.adjoint.injective
  rw [ContinuousLinearMap.adjoint_comp, adjoint_rangeProj, ← T.polarFactor_adjoint,
    rangeProj_comp_polarFactor]

private lemma modulus_comp_rangeProj_adjoint (T : H →L[ℂ] H) :
    T.modulus ∘L rangeProj T.adjoint = T.modulus := by
  rw [← T.adjoint_polarFactor_comp, ContinuousLinearMap.comp_assoc, self_comp_rangeProj_adjoint]

private lemma rangeProj_adjoint_comp_modulus (T : H →L[ℂ] H) :
    rangeProj T.adjoint ∘L T.modulus = T.modulus := by
  apply ContinuousLinearMap.adjoint.injective
  rw [ContinuousLinearMap.adjoint_comp, T.adjoint_modulus, adjoint_rangeProj,
    modulus_comp_rangeProj_adjoint]

private lemma opNorm_polarFactor_le_one (T : H →L[ℂ] H) : ‖T.polarFactor‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul, ← polarFactor_comp_rangeProj_adjoint T, ContinuousLinearMap.comp_apply,
    rangeProj_adjoint_eq_starProjection_ker_orthogonal,
    T.norm_polarFactor_apply (Submodule.starProjection_apply_mem _ x),
    ← rangeProj_adjoint_eq_starProjection_ker_orthogonal]
  exact (ContinuousLinearMap.le_opNorm (rangeProj T.adjoint) x).trans
    (mul_le_of_le_one_left (norm_nonneg x) (opNorm_rangeProj_le_one T.adjoint))

/-- For any bounded Hilbert-space operator `T`, the product `U_T* V` of the polar partial
isometry adjoint and the polar splitting remainder equals `rangeProj T.adjoint - T.modulus`. -/
theorem adjoint_polarFactor_comp_polarSplittingRest (T : H →L[ℂ] H) :
    T.polarFactor.adjoint ∘L polarSplittingRest T = rangeProj T.adjoint - T.modulus := by
  rw [polarSplittingRest_def, ContinuousLinearMap.comp_sub,
    T.adjoint_polarFactor_comp_polarFactor, T.adjoint_polarFactor_comp,
    rangeProj_adjoint_eq_starProjection_ker_orthogonal]

/-- Dual algebraic identity `V U_T* = rangeProj T - T.adjoint.modulus` for the polar splitting
remainder `V = polarSplittingRest T`. -/
theorem polarSplittingRest_comp_adjoint_polarFactor (T : H →L[ℂ] H) :
    polarSplittingRest T ∘L T.polarFactor.adjoint = rangeProj T - T.adjoint.modulus := by
  rw [polarSplittingRest_def, ContinuousLinearMap.sub_comp,
    T.polarFactor_comp_adjoint_polarFactor, ← T.modulus_adjoint, rangeProj_def]

/-- The polar splitting iteration operator `U_T* V` is always self-adjoint. -/
theorem isSelfAdjoint_adjoint_polarFactor_comp_polarSplittingRest (T : H →L[ℂ] H) :
    IsSelfAdjoint (T.polarFactor.adjoint ∘L polarSplittingRest T) := by
  rw [adjoint_polarFactor_comp_polarSplittingRest]
  exact (isSelfAdjoint_rangeProj T.adjoint).sub T.isSelfAdjoint_modulus

/-- Exact norm equality `‖T.polarFactor - T‖ = ‖rangeProj T.adjoint - T.modulus‖`. -/
theorem opNorm_polarFactor_sub_self_eq (T : H →L[ℂ] H) :
    ‖T.polarFactor - T‖ = ‖rangeProj T.adjoint - T.modulus‖ := by
  apply le_antisymm
  · have hrestore : T.polarFactor ∘L (rangeProj T.adjoint - T.modulus) = T.polarFactor - T := by
      rw [ContinuousLinearMap.comp_sub, polarFactor_comp_rangeProj_adjoint,
        T.polarFactor_comp_modulus]
    rw [← hrestore]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (opNorm_polarFactor_le_one T))
  · rw [← adjoint_polarFactor_comp_polarSplittingRest, polarSplittingRest_def]
    have hadj : ‖T.polarFactor.adjoint‖ ≤ 1 :=
      (ContinuousLinearMap.adjoint.norm_map T.polarFactor).trans_le (opNorm_polarFactor_le_one T)
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hadj)

private lemma conj_polarFactor_rangeProj_adjoint_sub_modulus (T : H →L[ℂ] H) :
    T.polarFactor ∘L (rangeProj T.adjoint - T.modulus) ∘L T.polarFactor.adjoint =
      rangeProj T - T.adjoint.modulus := by
  have hrange : rangeProj T ∘L polarSplittingRest T = polarSplittingRest T := by
    rw [polarSplittingRest_def, ContinuousLinearMap.comp_sub, rangeProj_comp_polarFactor,
      rangeProj_comp_self]
  calc
    T.polarFactor ∘L (rangeProj T.adjoint - T.modulus) ∘L T.polarFactor.adjoint
        = T.polarFactor ∘L (T.polarFactor.adjoint ∘L polarSplittingRest T) ∘L
            T.polarFactor.adjoint := by rw [← adjoint_polarFactor_comp_polarSplittingRest]
    _ = ((T.polarFactor ∘L T.polarFactor.adjoint) ∘L polarSplittingRest T) ∘L
          T.polarFactor.adjoint := by simp only [ContinuousLinearMap.comp_assoc]
    _ = (rangeProj T ∘L polarSplittingRest T) ∘L T.polarFactor.adjoint := by
        rw [T.polarFactor_comp_adjoint_polarFactor, ← rangeProj_def]
    _ = rangeProj T - T.adjoint.modulus := by
        rw [hrange, polarSplittingRest_comp_adjoint_polarFactor]

private lemma conj_adjoint_polarFactor_rangeProj_sub_adjoint_modulus (T : H →L[ℂ] H) :
    T.polarFactor.adjoint ∘L (rangeProj T - T.adjoint.modulus) ∘L T.polarFactor =
      rangeProj T.adjoint - T.modulus := by
  have hdom : polarSplittingRest T ∘L rangeProj T.adjoint = polarSplittingRest T := by
    rw [polarSplittingRest_def, ContinuousLinearMap.sub_comp, polarFactor_comp_rangeProj_adjoint,
      self_comp_rangeProj_adjoint]
  calc
    T.polarFactor.adjoint ∘L (rangeProj T - T.adjoint.modulus) ∘L T.polarFactor
        = T.polarFactor.adjoint ∘L (polarSplittingRest T ∘L T.polarFactor.adjoint) ∘L
            T.polarFactor := by rw [← polarSplittingRest_comp_adjoint_polarFactor]
    _ = T.polarFactor.adjoint ∘L polarSplittingRest T ∘L
          (T.polarFactor.adjoint ∘L T.polarFactor) := by simp only [ContinuousLinearMap.comp_assoc]
    _ = T.polarFactor.adjoint ∘L (polarSplittingRest T ∘L rangeProj T.adjoint) := by
        rw [T.adjoint_polarFactor_comp_polarFactor,
          ← rangeProj_adjoint_eq_starProjection_ker_orthogonal, ← ContinuousLinearMap.comp_assoc]
    _ = rangeProj T.adjoint - T.modulus := by
        rw [hdom, adjoint_polarFactor_comp_polarSplittingRest]

end PolarIdentities

/-! ### 2. Positivity of the polar splitting operator and Erratum counterexample -/

section PolarPositivity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Counterexample on `EuclideanSpace ℂ (Fin 1)` (`T = (1/2) • 1`) showing that closed-range
contractions with `0 ≤ T.polarFactor.adjoint ∘L polarSplittingRest T` and `‖T‖ ≤ 1` need not
satisfy the sign-flipped inequality `(rangeProj T - |T*|) ^ 2 ≤ λ (|T*| - rangeProj T)` for any
`λ ≥ 0`. -/
theorem polar_splitting_pos_erratum_counterexample :
    let T : EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 1) := ((1 / 2 : ℝ) : ℂ) • 1
    IsClosed (T.range : Set (EuclideanSpace ℂ (Fin 1))) ∧
      0 ≤ T.polarFactor.adjoint ∘L polarSplittingRest T ∧
      ‖T‖ ≤ 1 ∧
      ¬ ∃ lam : ℝ, 0 ≤ lam ∧
        (rangeProj T - T.adjoint.modulus) ^ 2 ≤
          (lam : ℂ) • (T.adjoint.modulus - rangeProj T) := by
  intro T
  let e₀ : EuclideanSpace ℂ (Fin 1) := EuclideanSpace.single 0 1
  have hT_pos : T.IsPositive := by
    refine ContinuousLinearMap.nonneg_iff_isPositive.mp ?_
    change 0 ≤ (1 / 2 : ℝ) • (1 : EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 1))
    exact smul_nonneg (by positivity) zero_le_one
  have hT_adj : T.adjoint = T := by
    rw [← ContinuousLinearMap.star_eq_adjoint, hT_pos.isSelfAdjoint.star_eq]
  have hT_mod : T.modulus = T := hT_pos.modulus_eq
  have hT_range : T.range = ⊤ := by
    rw [eq_top_iff]; intro y _; refine ⟨(2 : ℂ) • y, ?_⟩
    change ((1 / 2 : ℝ) : ℂ) • (2 : ℂ) • y = y; rw [smul_smul]; norm_num
  have hrp : rangeProj T = 1 := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    rw [rangeProj_def, one_apply_eq_self, hT_range]
    exact Submodule.starProjection_eq_self_iff.mpr (Submodule.le_topologicalClosure ⊤ trivial)
  have hsub1 : (1 : EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 1)) - T = T := by
    ext x; simp [T]; ring_nf
  have hsub2 : T - (1 : EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 1)) = -T := by
    ext x; simp [T]; ring_nf
  have hnorm : ‖T‖ ≤ 1 := by
    rw [show T = ((1 / 2 : ℝ) : ℂ) • 1 from rfl, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), norm_one]; norm_num
  have hnonneg : 0 ≤ T.polarFactor.adjoint ∘L polarSplittingRest T := by
    rw [adjoint_polarFactor_comp_polarSplittingRest, hT_adj, hrp, hT_mod, hsub1]
    exact ContinuousLinearMap.nonneg_iff_isPositive.mpr hT_pos
  refine ⟨T.range.isClosed_of_finiteDimensional, hnonneg, hnorm, ?_⟩
  rintro ⟨lam, _, hle⟩
  rw [hrp, hT_adj, hT_mod, hsub1, hsub2] at hle
  have hquad := ContinuousLinearMap.re_inner_le_of_le hle e₀
  have hTe₀ : T e₀ = ((1 / 2 : ℝ) : ℂ) • e₀ := rfl
  have hT2e₀ : (T ^ 2) e₀ = ((1 / 4 : ℝ) : ℂ) • e₀ := by
    rw [sq, mul_apply_eq_comp, hTe₀, map_smul, hTe₀, smul_smul]; norm_num
  have he₀_inner : ⟪e₀, e₀⟫_ℂ = 1 := by simp [e₀]
  rw [hT2e₀, smul_apply, neg_apply, hTe₀, inner_smul_left, smul_neg, inner_neg_left,
    inner_smul_left, inner_smul_left, he₀_inner] at hquad
  simp only [mul_one, Complex.conj_ofReal, map_neg, RCLike.re_to_complex, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hquad
  linarith

/-- Equivalence characterizing positivity of the polar splitting operator `U_T* V` for a
closed-range operator `T`: `0 ≤ U_T* V`, `‖T‖ ≤ 1`, and existence of `λ ≥ 0` with
`(rangeProj T - T.adjoint.modulus) ^ 2 ≤ λ • (rangeProj T - T.adjoint.modulus)` are equivalent. -/
theorem polarSplitting_pos_tfae {T : H →L[ℂ] H} (hT : IsClosed (T.range : Set H)) :
    [0 ≤ T.polarFactor.adjoint ∘L polarSplittingRest T,
      ‖T‖ ≤ 1,
      ∃ lam : ℝ, 0 ≤ lam ∧
        (rangeProj T - T.adjoint.modulus) ^ 2 ≤
          (lam : ℂ) • (rangeProj T - T.adjoint.modulus)].TFAE := by
  tfae_have 1 ↔ 2 := by
    rw [adjoint_polarFactor_comp_polarSplittingRest, sub_nonneg]
    refine ⟨fun hpos ↦ ?_, fun hnorm ↦ ?_⟩
    · exact T.norm_modulus.symm.trans_le ((ContinuousLinearMap.norm_le_norm_of_nonneg_le
        T.modulus_nonneg hpos).trans (opNorm_rangeProj_le_one T.adjoint))
    · let R : H →L[ℂ] H := CFC.sqrt T.modulus
      have hR_adj : R.adjoint = R := by
        rw [← ContinuousLinearMap.star_eq_adjoint,
          (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg T.modulus)).star_eq]
      have hRR : R ∘L R = T.modulus := CFC.sqrt_mul_sqrt_self T.modulus T.modulus_nonneg
      have hP_range : (rangeProj T.adjoint).range = T.kerᗮ := by
        rw [rangeProj_adjoint_eq_starProjection_ker_orthogonal, Submodule.range_starProjection]
      have hPcl : IsClosed ((rangeProj T.adjoint).range : Set H) :=
        hP_range ▸ T.ker.isClosed_orthogonal
      have hR_range_eq : R.range = (rangeProj T.adjoint).range := by
        rw [hP_range]; refine le_antisymm ?_ ?_
        · rintro _ ⟨x, rfl⟩; rw [Submodule.mem_orthogonal]; intro z hz
          rw [← T.ker_modulus, LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hz
          have hz_R : R z = 0 := by
            refine norm_eq_zero.mp (sq_eq_zero_iff.mp ?_)
            rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← ContinuousLinearMap.adjoint_inner_left,
              hR_adj, ← ContinuousLinearMap.comp_apply, hRR, hz, inner_zero_left, map_zero]
          rw [ContinuousLinearMap.coe_coe, ← R.adjoint_inner_left x z, hR_adj, hz_R,
            inner_zero_left]
        · rw [← T.range_modulus_eq_orthogonal_ker_of_isClosed_range hT]
          rintro _ ⟨x, rfl⟩; exact ⟨R x, DFunLike.congr_fun hRR x⟩
      have hRP : rangeProj T.adjoint ∘L R = R := by
        ext x; rw [ContinuousLinearMap.comp_apply,
          rangeProj_adjoint_eq_starProjection_ker_orthogonal]
        exact Submodule.starProjection_eq_self_iff.mpr
          (hP_range ▸ hR_range_eq ▸ LinearMap.mem_range_self _ x)
      have hprod : R ∘L (rangeProj T.adjoint).moorePenrose hPcl ∘L R = T.modulus := by
        rw [moorePenrose_rangeProj T.adjoint hPcl, hRP, hRR]
      have hspec :
          (spectralRadius ℂ (R ∘L (rangeProj T.adjoint).moorePenrose hPcl ∘L R)).toReal ≤ 1 := by
        rwa [hprod, ← opSpectralRadius_def,
          opSpectralRadius_eq_opNorm_of_isSelfAdjoint T.isSelfAdjoint_modulus, T.norm_modulus]
      exact (ContinuousLinearMap.le_iff_toReal_spectralRadius_sqrt_moorePenrose_le_one
        T.modulus_nonneg (isStarProjection_rangeProj T.adjoint).nonneg hPcl).mpr
        ⟨hspec, hR_range_eq.le⟩
  tfae_have 1 → 3 := fun hpos ↦ by
    rw [adjoint_polarFactor_comp_polarSplittingRest, sub_nonneg] at hpos
    let A : H →L[ℂ] H := rangeProj T - T.adjoint.modulus
    have hA_eq : A = (T.polarFactor.adjoint).adjoint ∘L
        (rangeProj T.adjoint - T.modulus) ∘L T.polarFactor.adjoint := by
      rw [ContinuousLinearMap.adjoint_adjoint, conj_polarFactor_rangeProj_adjoint_sub_modulus]
    have hA_nonneg : 0 ≤ A := by
      rw [hA_eq]; simpa using ContinuousLinearMap.conj_le_conj_of_le (sub_nonneg.mpr hpos)
        T.polarFactor.adjoint
    have hA_le_one : A ≤ 1 := by
      have hconj := ContinuousLinearMap.conj_le_conj_of_le
        (sub_le_self (rangeProj T.adjoint) T.modulus_nonneg) T.polarFactor.adjoint
      rw [← hA_eq, ContinuousLinearMap.adjoint_adjoint] at hconj; refine hconj.trans ?_
      rw [← ContinuousLinearMap.comp_assoc, polarFactor_comp_rangeProj_adjoint,
        T.polarFactor_comp_adjoint_polarFactor, ← rangeProj_def]
      exact (isStarProjection_rangeProj T).le_one
    refine ⟨1, zero_le_one, ?_⟩; rw [Complex.ofReal_one, one_smul]
    let S : H →L[ℂ] H := CFC.sqrt A
    have hS_adj : S.adjoint = S := by
      rw [← ContinuousLinearMap.star_eq_adjoint,
        (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg A)).star_eq]
    have hSS : S ∘L S = A := CFC.sqrt_mul_sqrt_self A hA_nonneg
    have hconj := ContinuousLinearMap.conj_le_conj_of_le hA_le_one S
    rw [hS_adj, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp, hSS] at hconj
    rwa [show S ∘L A ∘L S = A ^ 2 by
      rw [← hSS, sq, ContinuousLinearMap.mul_def]; simp only [ContinuousLinearMap.comp_assoc]]
      at hconj
  tfae_have 3 → 1 := fun ⟨lam, hlam, hle⟩ ↦ by
    let A : H →L[ℂ] H := rangeProj T - T.adjoint.modulus
    have hAsa : IsSelfAdjoint A := (isSelfAdjoint_rangeProj T).sub T.adjoint.isSelfAdjoint_modulus
    have hA_adj : A.adjoint = A := by rw [← ContinuousLinearMap.star_eq_adjoint, hAsa.star_eq]
    have hA_nonneg : 0 ≤ A := by
      rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def]
      refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hAsa, fun x ↦ ?_⟩
      rw [ContinuousLinearMap.reApplyInnerSelf_apply]
      have hquad := ContinuousLinearMap.re_inner_le_of_le hle x
      have hsq : RCLike.re ⟪(A ^ 2) x, x⟫_ℂ = ‖A x‖ ^ 2 := by
        rw [sq, ContinuousLinearMap.mul_def]; nth_rw 1 [← hA_adj]
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
          inner_self_eq_norm_sq]
      have hrhs : RCLike.re ⟪((lam : ℂ) • A) x, x⟫_ℂ = lam * RCLike.re ⟪A x, x⟫_ℂ := by
        rw [smul_apply, inner_smul_left]; simp
      rw [hsq, hrhs] at hquad
      rcases eq_or_lt_of_le hlam with rfl | hlam_pos
      · rw [zero_mul] at hquad
        simp [norm_eq_zero.mp (by nlinarith [norm_nonneg (A x)] : ‖A x‖ = 0)]
      · nlinarith [sq_nonneg ‖A x‖]
    rw [adjoint_polarFactor_comp_polarSplittingRest,
      ← conj_adjoint_polarFactor_rangeProj_sub_adjoint_modulus]
    simpa only [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero] using
      ContinuousLinearMap.conj_le_conj_of_le hA_nonneg T.polarFactor
  tfae_finish

end PolarPositivity

/-! ### 3. Norm and modulus characterizations of convergence -/

section PolarConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma opNorm_selfAdjoint_le_of_re_inner_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {D : E →L[ℂ] E} (hD : IsSelfAdjoint D)
    {r : ℝ} (hr : 0 ≤ r) (hbound : ∀ u : E, |RCLike.re ⟪u, D u⟫_ℂ| ≤ r * ‖u‖ ^ 2) :
    ‖D‖ ≤ r := by
  rw [D.norm_eq_iSup_rayleighQuotient (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hD)]
  refine ciSup_le fun u ↦ ?_
  by_cases hu : u = 0
  · subst hu; simp [ContinuousLinearMap.rayleighQuotient, hr]
  · rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
      abs_div, abs_of_nonneg (sq_nonneg ‖u‖),
      div_le_iff₀ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hu))]
    simpa only [inner_re_symm] using hbound u

/-- Four-way equivalence characterizing convergence of the polar proper splitting of a
closed-range Hilbert-space operator `T`: `PolarSplittingConverges T hT`, `‖T.polarFactor - T‖ < 1`,
`‖rangeProj T.adjoint - T.modulus‖ < 1`, and `‖T‖ < 2` are mutually equivalent. -/
theorem polarSplitting_converges_tfae {T : H →L[ℂ] H} (hT : IsClosed (T.range : Set H)) :
    [PolarSplittingConverges T hT,
      ‖T.polarFactor - T‖ < 1,
      ‖rangeProj T.adjoint - T.modulus‖ < 1,
      ‖T‖ < 2].TFAE := by
  tfae_have 1 ↔ 3 := by
    rw [polarSplittingConverges_iff, adjoint_polarFactor_comp_polarSplittingRest,
      opSpectralRadius_eq_opNorm_of_isSelfAdjoint
        ((isSelfAdjoint_rangeProj T.adjoint).sub T.isSelfAdjoint_modulus)]
  tfae_have 2 ↔ 3 := by rw [opNorm_polarFactor_sub_self_eq]
  tfae_have 3 ↔ 4 := by
    let M : Submodule ℂ H := T.kerᗮ
    let A_M : M →L[ℂ] M := M.orthogonalProjectionOnto ∘L T.modulus ∘L M.subtypeL
    have hmod_rp : ∀ x : H, T.modulus (rangeProj T.adjoint x) = T.modulus x :=
      fun x ↦ DFunLike.congr_fun (modulus_comp_rangeProj_adjoint T) x
    have hmod_mem : ∀ x : H, T.modulus x ∈ M := fun x ↦ by
      change T.modulus x ∈ T.kerᗮ; rw [← T.topologicalClosure_range_modulus]
      exact T.modulus.range.le_topologicalClosure (LinearMap.mem_range_self _ x)
    have hAM_coe : ∀ u : M, (A_M u : H) = T.modulus u := fun u ↦ by
      simp only [A_M, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
        Submodule.coe_orthogonalProjectionOnto_apply]
      exact Submodule.starProjection_eq_self_iff.mpr (hmod_mem u)
    have hlift_norm :
        ∀ B : M →L[ℂ] M, ‖M.subtypeL ∘L B ∘L M.orthogonalProjectionOnto‖ = ‖B‖ := fun B ↦ by
      apply le_antisymm
      · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun x ↦ ?_
        simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, Submodule.norm_coe]
        have hproj_le : ‖M.orthogonalProjectionOnto x‖ ≤ ‖x‖ :=
          (ContinuousLinearMap.le_opNorm M.orthogonalProjectionOnto x).trans
            (mul_le_of_le_one_left (norm_nonneg x) M.orthogonalProjectionOnto_norm_le)
        exact (ContinuousLinearMap.le_opNorm B _).trans
          (mul_le_mul_of_nonneg_left hproj_le (norm_nonneg B))
      · refine ContinuousLinearMap.opNorm_le_bound _
            (norm_nonneg (M.subtypeL ∘L B ∘L M.orthogonalProjectionOnto)) fun u ↦ ?_
        calc ‖B u‖ = ‖(M.subtypeL ∘L B ∘L M.orthogonalProjectionOnto) (u : H)‖ := by
              simp [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self u]
          _ ≤ ‖M.subtypeL ∘L B ∘L M.orthogonalProjectionOnto‖ * ‖u‖ := by
              simpa [Submodule.norm_coe] using ContinuousLinearMap.le_opNorm
                (M.subtypeL ∘L B ∘L M.orthogonalProjectionOnto) (u : H)
    have hlift_AM : M.subtypeL ∘L A_M ∘L M.orthogonalProjectionOnto = T.modulus := by
      ext x; simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, hAM_coe,
        Submodule.coe_orthogonalProjectionOnto_apply]
      change T.modulus (T.kerᗮ.starProjection x) = T.modulus x
      rw [← rangeProj_adjoint_eq_starProjection_ker_orthogonal, hmod_rp]
    have hlift_sub : M.subtypeL ∘L (1 - A_M) ∘L M.orthogonalProjectionOnto =
        rangeProj T.adjoint - T.modulus := by
      ext x; simp only [ContinuousLinearMap.comp_apply, sub_apply, one_apply_eq_self, map_sub,
        Submodule.subtypeL_apply, Submodule.coe_orthogonalProjectionOnto_apply, hAM_coe]
      change T.kerᗮ.starProjection x - T.modulus (T.kerᗮ.starProjection x) =
        rangeProj T.adjoint x - T.modulus x
      rw [← rangeProj_adjoint_eq_starProjection_ker_orthogonal, hmod_rp]
    have hnorm_AM : ‖A_M‖ = ‖T‖ := by rw [← hlift_norm A_M, hlift_AM, T.norm_modulus]
    have hnorm_sub : ‖(1 : M →L[ℂ] M) - A_M‖ = ‖rangeProj T.adjoint - T.modulus‖ := by
      rw [← hlift_norm (1 - A_M), hlift_sub]
    rw [← hnorm_sub, ← hnorm_AM]
    by_cases hnt : Nontrivial M
    · refine ⟨fun hlt ↦ ?_, fun hlt2 ↦ ?_⟩
      · calc ‖A_M‖ = ‖(1 : M →L[ℂ] M) - (1 - A_M)‖ := by abel_nf
          _ ≤ ‖(1 : M →L[ℂ] M)‖ + ‖(1 : M →L[ℂ] M) - A_M‖ := norm_sub_le _ _
          _ < 2 := by rw [norm_one]; linarith
      · have hAM_pos : A_M.IsPositive := T.isPositive_modulus.orthogonalProjectionOnto_comp M
        have hAM_bij : Function.Bijective A_M := by
          refine ⟨fun u v huv ↦ Subtype.ext ?_, fun v ↦ ?_⟩
          · have hdiff : T.modulus ((u : H) - (v : H)) = 0 := by
              rw [map_sub, ← hAM_coe u, ← hAM_coe v, huv, sub_self]
            have hker : (u : H) - (v : H) ∈ T.ker := by
              rw [← T.ker_modulus]; exact LinearMap.mem_ker.mpr hdiff
            have hbot : (u : H) - (v : H) ∈ M ⊓ T.ker := ⟨M.sub_mem u.2 v.2, hker⟩
            rwa [T.ker.isCompl_orthogonal.symm.inf_eq_bot, Submodule.mem_bot, sub_eq_zero] at hbot
          · obtain ⟨x, hx⟩ : (v : H) ∈ T.modulus.range := by
              rw [T.range_modulus_eq_orthogonal_ker_of_isClosed_range hT]; exact v.2
            refine ⟨M.orthogonalProjectionOnto x, Subtype.ext ?_⟩
            rw [hAM_coe, Submodule.coe_orthogonalProjectionOnto_apply]
            change T.modulus (T.kerᗮ.starProjection x) = v
            rwa [← rangeProj_adjoint_eq_starProjection_ker_orthogonal, hmod_rp]
        let eAM : M ≃L[ℂ] M := ContinuousLinearEquiv.ofBijective A_M
          (LinearMap.ker_eq_bot.mpr hAM_bij.1) (LinearMap.range_eq_top.mpr hAM_bij.2)
        have hAM_unit : IsUnit A_M := isUnit_iff_exists.mpr
          ⟨eAM.symm.toContinuousLinearMap, ContinuousLinearMap.ext eAM.apply_symm_apply,
            ContinuousLinearMap.ext eAM.symm_apply_apply⟩
        obtain ⟨_, c, hc_pos, hcoer⟩ :=
          (ContinuousLinearMap.isStrictlyPositive_iff_exists_coercive (A := A_M)).mp
            (hAM_unit.isStrictlyPositive (ContinuousLinearMap.nonneg_iff_isPositive.mpr hAM_pos))
        let r : ℝ := max (max 0 (1 - c)) (‖A_M‖ - 1)
        have hr_nonneg : 0 ≤ r := le_trans (le_max_left 0 (1 - c)) (le_max_left _ _)
        have hr_lt_one : r < 1 := by
          simp only [r, max_lt_iff]; exact ⟨⟨zero_lt_one, by linarith⟩, by linarith⟩
        refine (opNorm_selfAdjoint_le_of_re_inner_le
          ((IsSelfAdjoint.one (R := M →L[ℂ] M)).sub hAM_pos.isSelfAdjoint) hr_nonneg
          fun u ↦ ?_).trans_lt hr_lt_one
        have hlow : c * ‖u‖ ^ 2 ≤ RCLike.re ⟪u, A_M u⟫_ℂ := hcoer u
        have hupp : RCLike.re ⟪u, A_M u⟫_ℂ ≤ ‖A_M‖ * ‖u‖ ^ 2 :=
          (RCLike.re_le_norm _).trans ((norm_inner_le_norm u (A_M u)).trans
            ((mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm A_M u)
              (norm_nonneg u)).trans_eq (by ring)))
        rw [sub_apply, inner_sub_right, one_apply_eq_self, map_sub, inner_self_eq_norm_sq, abs_le]
        have hc_le : 1 - c ≤ r := le_trans (le_max_right 0 (1 - c)) (le_max_left _ _)
        have ha_le : ‖A_M‖ - 1 ≤ r := le_max_right _ _
        exact ⟨by nlinarith [sq_nonneg ‖u‖], by nlinarith [sq_nonneg ‖u‖]⟩
    · rw [not_nontrivial_iff_subsingleton] at hnt
      have : Subsingleton (M →L[ℂ] M) := inferInstance
      rw [Subsingleton.elim ((1 : M →L[ℂ] M) - A_M) 0, Subsingleton.elim A_M 0, norm_zero]
      exact ⟨fun _ ↦ by norm_num, fun _ ↦ zero_lt_one⟩
  tfae_finish

/-- Convergence of the polar proper splitting of `T` is equivalent to `‖T.polarFactor - T‖ < 1`. -/
theorem polarSplittingConverges_iff_opNorm_polarFactor_sub_lt_one {T : H →L[ℂ] H}
    (hT : IsClosed (T.range : Set H)) :
    PolarSplittingConverges T hT ↔ ‖T.polarFactor - T‖ < 1 :=
  (polarSplitting_converges_tfae hT).out 1 2

/-- Convergence of the polar proper splitting of `T` is equivalent to
`‖rangeProj T.adjoint - T.modulus‖ < 1`. -/
theorem polarSplittingConverges_iff_opNorm_rangeProj_adjoint_sub_modulus_lt_one {T : H →L[ℂ] H}
    (hT : IsClosed (T.range : Set H)) :
    PolarSplittingConverges T hT ↔ ‖rangeProj T.adjoint - T.modulus‖ < 1 :=
  (polarSplitting_converges_tfae hT).out 1 3

/-- Convergence of the polar proper splitting of a closed-range operator `T` is equivalent to
`‖T‖ < 2`. -/
theorem polarSplittingConverges_iff_opNorm_lt_two {T : H →L[ℂ] H}
    (hT : IsClosed (T.range : Set H)) :
    PolarSplittingConverges T hT ↔ ‖T‖ < 2 :=
  (polarSplitting_converges_tfae hT).out 1 4

end PolarConvergence

/-! ### 4. Monotonicity and induced splittings under the star order -/

section PolarStarOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Under the star order `S.StarOrder T` between closed-range operators `S` and `T`, convergence of
the polar proper splitting transfers from `T` to `S`, the iteration spectral radius satisfies
`opSpectralRadius (U_S* W) ≤ opSpectralRadius (U_T* V)`, and the polar proper splitting of `S` is
induced by left-projection via `S.polarFactor = rangeProj S ∘L T.polarFactor` and
`polarSplittingRest S = rangeProj S ∘L polarSplittingRest T`. -/
theorem polarSplitting_starOrder {S T : H →L[ℂ] H}
    (hS : IsClosed (S.range : Set H)) (hT : IsClosed (T.range : Set H)) (hST : S.StarOrder T) :
    (PolarSplittingConverges T hT → PolarSplittingConverges S hS) ∧
      opSpectralRadius (S.polarFactor.adjoint ∘L polarSplittingRest S) ≤
        opSpectralRadius (T.polarFactor.adjoint ∘L polarSplittingRest T) ∧
      S.polarFactor = rangeProj S ∘L T.polarFactor ∧
      polarSplittingRest S = rangeProj S ∘L polarSplittingRest T := by
  have hrho : opSpectralRadius (S.polarFactor.adjoint ∘L polarSplittingRest S) ≤
      opSpectralRadius (T.polarFactor.adjoint ∘L polarSplittingRest T) := by
    rw [adjoint_polarFactor_comp_polarSplittingRest, adjoint_polarFactor_comp_polarSplittingRest,
      opSpectralRadius_eq_opNorm_of_isSelfAdjoint
        ((isSelfAdjoint_rangeProj S.adjoint).sub S.isSelfAdjoint_modulus),
      opSpectralRadius_eq_opNorm_of_isSelfAdjoint
        ((isSelfAdjoint_rangeProj T.adjoint).sub T.isSelfAdjoint_modulus)]
    have hproj_absorb : rangeProj S.adjoint ∘L rangeProj T.adjoint = rangeProj S.adjoint := by
      apply ContinuousLinearMap.adjoint.injective
      rw [ContinuousLinearMap.adjoint_comp, adjoint_rangeProj, adjoint_rangeProj]; ext x
      rw [ContinuousLinearMap.comp_apply, rangeProj_adjoint_eq_starProjection_ker_orthogonal,
        rangeProj_adjoint_eq_starProjection_ker_orthogonal]
      exact Submodule.starProjection_eq_self_iff.mpr
        ((Submodule.orthogonal_le hST.ker_le) (Submodule.starProjection_apply_mem _ x))
    have hmod_eq : S.modulus = rangeProj S.adjoint ∘L T.modulus :=
      rangeProj_adjoint_eq_starProjection_ker_orthogonal S ▸ hST.modulus_eq
    rw [show rangeProj S.adjoint - S.modulus =
        rangeProj S.adjoint ∘L (rangeProj T.adjoint - T.modulus) by
      rw [ContinuousLinearMap.comp_sub, hproj_absorb, hmod_eq]]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (opNorm_rangeProj_le_one S.adjoint))
  have hU : S.polarFactor = rangeProj S ∘L T.polarFactor := rangeProj_def S ▸ hST.polarFactor_eq.2
  have hS_eq : S = rangeProj S ∘L T :=
    rangeProj_def S ▸ ((ContinuousLinearMap.starOrder_iff_starProjection S T).mp hST).1
  exact ⟨by rw [polarSplittingConverges_iff, polarSplittingConverges_iff]; exact hrho.trans_lt,
    hrho, hU, by rw [polarSplittingRest_def, polarSplittingRest_def, ContinuousLinearMap.comp_sub,
      ← hU, ← hS_eq]⟩

/-- Under `S.StarOrder T`, the polar proper splitting of `S` decomposes directly as
`S = rangeProj S ∘L T.polarFactor - rangeProj S ∘L polarSplittingRest T`. -/
theorem eq_rangeProj_polarSplitting_of_starOrder {S T : H →L[ℂ] H} (hST : S.StarOrder T) :
    S = rangeProj S ∘L T.polarFactor - rangeProj S ∘L polarSplittingRest T := by
  have hS_eq : S = rangeProj S ∘L T :=
    rangeProj_def S ▸ ((ContinuousLinearMap.starOrder_iff_starProjection S T).mp hST).1
  rw [← ContinuousLinearMap.comp_sub, polarSplittingRest_def, sub_sub_cancel, ← hS_eq]

end PolarStarOrder

/-! ### 5. Finite-dimensional separation examples for operator orders -/

section PolarOrderExamples

private abbrev E₃ := EuclideanSpace ℂ (Fin 3)

private lemma norm_e_fin3 (i : Fin 3) : ‖(EuclideanSpace.single i (1 : ℂ) : E₃)‖ = 1 := by simp

private lemma inner_e_self (i : Fin 3) :
    ⟪(EuclideanSpace.single i (1 : ℂ) : E₃), EuclideanSpace.single i (1 : ℂ)⟫_ℂ = 1 := by simp

private lemma inner_e_ne {i j : Fin 3} (h : i ≠ j) :
    ⟪(EuclideanSpace.single i (1 : ℂ) : E₃), EuclideanSpace.single j (1 : ℂ)⟫_ℂ = 0 := by
  rw [EuclideanSpace.inner_single_right, PiLp.ofLp_single, Pi.single_eq_of_ne h.symm, map_zero,
    mul_zero]

private lemma rankOne_e_self (u : E₃) (i : Fin 3) :
    InnerProductSpace.rankOne ℂ u (EuclideanSpace.single i (1 : ℂ))
      (EuclideanSpace.single i (1 : ℂ)) = u := by
  rw [InnerProductSpace.rankOne_apply, inner_e_self, one_smul]

private lemma rankOne_e_ne (u : E₃) {i j : Fin 3} (h : i ≠ j) :
    InnerProductSpace.rankOne ℂ u (EuclideanSpace.single i (1 : ℂ))
      (EuclideanSpace.single j (1 : ℂ)) = 0 := by
  rw [InnerProductSpace.rankOne_apply, inner_e_ne h, zero_smul]

private lemma rankOne_comp_rankOne (u₁ v₁ u₂ v₂ : E₃) :
    InnerProductSpace.rankOne ℂ u₁ v₁ ∘L InnerProductSpace.rankOne ℂ u₂ v₂ =
      ⟪v₁, u₂⟫_ℂ • InnerProductSpace.rankOne ℂ u₁ v₂ := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  rw [ContinuousLinearMap.comp_apply, InnerProductSpace.rankOne_apply,
    InnerProductSpace.rankOne_apply, inner_smul_right, smul_apply,
    InnerProductSpace.rankOne_apply, smul_smul, mul_comm]

private lemma clm_fin3_ext {A B : E₃ →L[ℂ] E₃}
    (h0 : A (EuclideanSpace.single 0 (1 : ℂ)) = B (EuclideanSpace.single 0 (1 : ℂ)))
    (h1 : A (EuclideanSpace.single 1 (1 : ℂ)) = B (EuclideanSpace.single 1 (1 : ℂ)))
    (h2 : A (EuclideanSpace.single 2 (1 : ℂ)) = B (EuclideanSpace.single 2 (1 : ℂ))) : A = B := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  have hx : x = x.ofLp 0 • EuclideanSpace.single 0 (1 : ℂ) +
      x.ofLp 1 • EuclideanSpace.single 1 (1 : ℂ) + x.ofLp 2 • EuclideanSpace.single 2 (1 : ℂ) := by
    ext i; fin_cases i <;> simp
  rw [hx, map_add, map_add, map_smul, map_smul, map_smul, h0, h1, h2,
    map_add, map_add, map_smul, map_smul, map_smul]

private lemma isPositive_ofReal_smul_rankOne_self {c : ℝ} (hc : 0 ≤ c) (u : E₃) :
    ((c : ℂ) • InnerProductSpace.rankOne ℂ u u).IsPositive := by
  rw [ContinuousLinearMap.isPositive_def]; refine ⟨?_, fun x ↦ ?_⟩
  · rw [← ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric, IsSelfAdjoint, star_smul,
      ContinuousLinearMap.star_eq_adjoint, InnerProductSpace.adjoint_rankOne, RCLike.star_def,
      Complex.conj_ofReal]
  · rw [ContinuousLinearMap.reApplyInnerSelf_apply, smul_apply, InnerProductSpace.rankOne_apply,
      inner_smul_left, inner_smul_left, Complex.conj_ofReal, ← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul]
    simp only [RCLike.re_to_complex, Complex.ofReal_re]; positivity

private lemma opNorm_ofReal_smul_rankOne_single (c : ℝ) (i : Fin 3) :
    ‖(c : ℂ) • InnerProductSpace.rankOne ℂ
      (EuclideanSpace.single i (1 : ℂ)) (EuclideanSpace.single i (1 : ℂ))‖ = |c| := by
  rw [norm_smul, InnerProductSpace.norm_rankOne, norm_e_fin3, mul_one, mul_one,
    Complex.norm_real, Real.norm_eq_abs]

private lemma opNorm_diag_fin3_le (c₀ c₁ c₂ : ℂ) {r : ℝ} (hr : 0 ≤ r)
    (h0 : ‖c₀‖ ≤ r) (h1 : ‖c₁‖ ≤ r) (h2 : ‖c₂‖ ≤ r) :
    ‖c₀ • InnerProductSpace.rankOne ℂ (EuclideanSpace.single (0 : Fin 3) (1 : ℂ))
          (EuclideanSpace.single (0 : Fin 3) (1 : ℂ)) +
      c₁ • InnerProductSpace.rankOne ℂ (EuclideanSpace.single (1 : Fin 3) (1 : ℂ))
          (EuclideanSpace.single (1 : Fin 3) (1 : ℂ)) +
      c₂ • InnerProductSpace.rankOne ℂ (EuclideanSpace.single (2 : Fin 3) (1 : ℂ))
          (EuclideanSpace.single (2 : Fin 3) (1 : ℂ))‖ ≤ r := by
  let e : Fin 3 → E₃ := fun i ↦ EuclideanSpace.single i (1 : ℂ)
  let D : E₃ →L[ℂ] E₃ := c₀ • InnerProductSpace.rankOne ℂ (e 0) (e 0) +
    c₁ • InnerProductSpace.rankOne ℂ (e 1) (e 1) + c₂ • InnerProductSpace.rankOne ℂ (e 2) (e 2)
  refine ContinuousLinearMap.opNorm_le_bound D hr fun x ↦ ?_
  have hcoord : ∀ i : Fin 3, InnerProductSpace.rankOne ℂ (e i) (e i) x = x.ofLp i • e i :=
    fun i ↦ by rw [InnerProductSpace.rankOne_apply, EuclideanSpace.inner_single_left, map_one,
      one_mul]
  have hDx : D x = (c₀ * x.ofLp 0) • e 0 + (c₁ * x.ofLp 1) • e 1 + (c₂ * x.ofLp 2) • e 2 := by
    simp only [D, add_apply, smul_apply, hcoord, smul_smul]
  have hD_sq : ‖D x‖ ^ 2 =
      ‖c₀‖ ^ 2 * ‖x.ofLp 0‖ ^ 2 + ‖c₁‖ ^ 2 * ‖x.ofLp 1‖ ^ 2 + ‖c₂‖ ^ 2 * ‖x.ofLp 2‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, hDx]; simp [e, mul_pow]
  have hx_sq : ‖x‖ ^ 2 = ‖x.ofLp 0‖ ^ 2 + ‖x.ofLp 1‖ ^ 2 + ‖x.ofLp 2‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have hsq_le : ‖D x‖ ^ 2 ≤ (r * ‖x‖) ^ 2 := by
    rw [hD_sq, mul_pow, hx_sq]
    have hc0 : ‖c₀‖ ^ 2 ≤ r ^ 2 := sq_le_sq' (by linarith [norm_nonneg c₀]) h0
    have hc1 : ‖c₁‖ ^ 2 ≤ r ^ 2 := sq_le_sq' (by linarith [norm_nonneg c₁]) h1
    have hc2 : ‖c₂‖ ^ 2 ≤ r ^ 2 := sq_le_sq' (by linarith [norm_nonneg c₂]) h2
    nlinarith [sq_nonneg ‖x.ofLp 0‖, sq_nonneg ‖x.ofLp 1‖, sq_nonneg ‖x.ofLp 2‖]
  nlinarith [norm_nonneg (D x), mul_nonneg hr (norm_nonneg x)]

private lemma norm_le_opNorm_of_apply_single (A : E₃ →L[ℂ] E₃) (i j : Fin 3) (c : ℂ)
    (h : A (EuclideanSpace.single i (1 : ℂ)) = c • EuclideanSpace.single j (1 : ℂ)) :
    ‖c‖ ≤ ‖A‖ := by
  calc
    ‖c‖ = ‖A (EuclideanSpace.single i (1 : ℂ))‖ := by rw [h, norm_smul, norm_e_fin3, mul_one]
    _ ≤ ‖A‖ := (ContinuousLinearMap.le_opNorm A _).trans_eq (by rw [norm_e_fin3, mul_one])

private lemma polar_rankOne_single (u : E₃) (hu : u ≠ 0) (i : Fin 3) :
    let e : E₃ := EuclideanSpace.single i (1 : ℂ)
    (InnerProductSpace.rankOne ℂ u e).modulus = (‖u‖ : ℂ) • InnerProductSpace.rankOne ℂ e e ∧
      rangeProj (InnerProductSpace.rankOne ℂ u e).adjoint = InnerProductSpace.rankOne ℂ e e := by
  intro e
  set R : E₃ →L[ℂ] E₃ := InnerProductSpace.rankOne ℂ u e
  set P : E₃ →L[ℂ] E₃ := InnerProductSpace.rankOne ℂ e e
  have hn : (‖u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu)
  have hRR : R.adjoint ∘L R = ((‖u‖ : ℂ) ^ 2) • P := by
    rw [InnerProductSpace.adjoint_rankOne, rankOne_comp_rankOne, inner_self_eq_norm_sq_to_K]; rfl
  have hPP : P ∘L P = P := by rw [rankOne_comp_rankOne, inner_e_self, one_smul]
  have hRP : R ∘L P = R := by rw [rankOne_comp_rankOne, inner_e_self, one_smul]
  have hmod : R.modulus = (‖u‖ : ℂ) • P := by
    symm; rw [ContinuousLinearMap.eq_modulus_iff]
    refine ⟨isPositive_ofReal_smul_rankOne_self (norm_nonneg u) e, ?_⟩
    rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul, hPP, hRR, sq]
  let U : E₃ →L[ℂ] E₃ := (‖u‖ : ℂ)⁻¹ • R
  have hU : U = R.polarFactor := ContinuousLinearMap.eq_polarFactor
    (by rw [hmod, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, hRP, smul_smul,
          inv_mul_cancel₀ hn, one_smul])
    (fun x hx ↦ by rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hx; simp [U, hx])
  have hrp : rangeProj R.adjoint = P := by
    rw [rangeProj_adjoint_eq_starProjection_ker_orthogonal,
      ← R.adjoint_polarFactor_comp_polarFactor, ← hU]
    have hU_adj : U.adjoint = (‖u‖ : ℂ)⁻¹ • R.adjoint := by
      rw [← ContinuousLinearMap.star_eq_adjoint, star_smul, ContinuousLinearMap.star_eq_adjoint,
        RCLike.star_def, ← Complex.ofReal_inv, Complex.conj_ofReal, Complex.ofReal_inv]
    rw [hU_adj, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul, hRR,
      smul_smul, show (‖u‖ : ℂ)⁻¹ * (‖u‖ : ℂ)⁻¹ * (‖u‖ : ℂ) ^ 2 = 1 by field_simp [hn], one_smul]
  exact ⟨hmod, hrp⟩

/-- Explicit operators `S, T` on `EuclideanSpace ℂ (Fin 3)` showing that under `S.StarOrder T`,
the polar proper splitting of `S` can converge strictly faster than that of `T`:
`opSpectralRadius (U_S* W) = (2 - √2) / 2 < 1 / 2 = opSpectralRadius (U_T* V)`. -/
theorem polarSplitting_starOrder_strict_ineq_example :
    let e₀ : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 1 1
    let e₂ : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 2 1
    let S : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
      InnerProductSpace.rankOne ℂ ((1 / 2 : ℂ) • e₁ + (1 / 2 : ℂ) • e₂) e₁
    let T : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
      (1 / 2 : ℂ) • InnerProductSpace.rankOne ℂ e₀ e₀ + S
    ∃ (hS : IsClosed (S.range : Set (EuclideanSpace ℂ (Fin 3))))
      (hT : IsClosed (T.range : Set (EuclideanSpace ℂ (Fin 3)))),
      S e₀ = 0 ∧ S e₁ = (1 / 2 : ℂ) • e₁ + (1 / 2 : ℂ) • e₂ ∧ S e₂ = 0 ∧
      T e₀ = (1 / 2 : ℂ) • e₀ ∧ T e₁ = (1 / 2 : ℂ) • e₁ + (1 / 2 : ℂ) • e₂ ∧ T e₂ = 0 ∧
      S.StarOrder T ∧ PolarSplittingConverges T hT ∧ PolarSplittingConverges S hS ∧
      opSpectralRadius (S.polarFactor.adjoint ∘L polarSplittingRest S) = (2 - Real.sqrt 2) / 2 ∧
      opSpectralRadius (T.polarFactor.adjoint ∘L polarSplittingRest T) = 1 / 2 ∧
      opSpectralRadius (S.polarFactor.adjoint ∘L polarSplittingRest S) <
        opSpectralRadius (T.polarFactor.adjoint ∘L polarSplittingRest T) := by
  intro e₀ e₁ e₂ S T
  let u₁ : E₃ := (1 / 2 : ℂ) • e₁ + (1 / 2 : ℂ) • e₂
  let P₀ : E₃ →L[ℂ] E₃ := InnerProductSpace.rankOne ℂ e₀ e₀
  let P₁ : E₃ →L[ℂ] E₃ := InnerProductSpace.rankOne ℂ e₁ e₁
  have hS0 : S e₀ = 0 := rankOne_e_ne u₁ (by decide)
  have hS1 : S e₁ = (1 / 2 : ℂ) • e₁ + (1 / 2 : ℂ) • e₂ := rankOne_e_self u₁ 1
  have hS2 : S e₂ = 0 := rankOne_e_ne u₁ (by decide)
  have hT0 : T e₀ = (1 / 2 : ℂ) • e₀ := by rw [add_apply, smul_apply, rankOne_e_self, hS0, add_zero]
  have hT1 : T e₁ = (1 / 2 : ℂ) • e₁ + (1 / 2 : ℂ) • e₂ := by
    rw [add_apply, smul_apply, rankOne_e_ne e₀ (by decide), smul_zero, zero_add, hS1]
  have hT2 : T e₂ = 0 := by
    rw [add_apply, smul_apply, rankOne_e_ne e₀ (by decide), smul_zero, zero_add, hS2]
  have hSadj0 : S.adjoint e₀ = 0 := by
    rw [InnerProductSpace.adjoint_rankOne u₁ e₁, InnerProductSpace.rankOne_apply, inner_add_left,
      inner_smul_left, inner_smul_left, inner_e_ne (by decide), inner_e_ne (by decide), mul_zero,
      add_zero, zero_smul]
  have hSadj1 : S.adjoint e₁ = (1 / 2 : ℂ) • e₁ := by
    rw [InnerProductSpace.adjoint_rankOne u₁ e₁, InnerProductSpace.rankOne_apply, inner_add_left,
      inner_smul_left, inner_smul_left, inner_e_self, inner_e_ne (by decide), mul_zero, add_zero,
      mul_one, map_div₀, map_one, map_ofNat]
  have hSadj2 : S.adjoint e₂ = (1 / 2 : ℂ) • e₁ := by
    rw [InnerProductSpace.adjoint_rankOne u₁ e₁, InnerProductSpace.rankOne_apply, inner_add_left,
      inner_smul_left, inner_smul_left, inner_e_ne (by decide), inner_e_self, mul_zero, zero_add,
      mul_one, map_div₀, map_one, map_ofNat]
  have hstar : S.StarOrder T := (ContinuousLinearMap.starOrder_iff_adjoint_comp_eq S T).mpr
    ⟨clm_fin3_ext (by rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hS0,
          hT0, map_zero, map_smul, hSadj0, smul_zero])
        (by rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hS1, hT1])
        (by rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hS2, hT2]),
      clm_fin3_ext (by rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hSadj0,
          map_zero, map_zero])
        (by rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hSadj1, map_smul,
          map_smul, hS1, hT1])
        (by rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hSadj2, map_smul,
          map_smul, hS1, hT1])⟩
  have hu₁_norm : ‖u₁‖ = Real.sqrt 2 / 2 := by
    have hsq : ‖u₁‖ ^ 2 = (Real.sqrt 2 / 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, div_pow, Real.sq_sqrt zero_le_two]
      simp only [u₁, e₁, e₂, PiLp.add_apply, PiLp.smul_apply, PiLp.ofLp_single]; norm_num
    nlinarith [norm_nonneg u₁, Real.sqrt_nonneg 2]
  have hu₁_ne : u₁ ≠ 0 := fun h ↦ by
    rw [h, norm_zero] at hu₁_norm; linarith [Real.sqrt_pos.mpr zero_lt_two]
  obtain ⟨hS_mod, hS_rp⟩ := polar_rankOne_single u₁ hu₁_ne 1
  have hP0_pos : ((1 / 2 : ℂ) • P₀).IsPositive := by
    simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using
      isPositive_ofReal_smul_rankOne_self (by positivity : (0 : ℝ) ≤ 1 / 2) e₀
  have hT_adj : T.adjoint = (1 / 2 : ℂ) • P₀ + S.adjoint := by
    rw [map_add, ← ContinuousLinearMap.star_eq_adjoint, hP0_pos.isSelfAdjoint.star_eq]
  have hTadj0 : T.adjoint e₀ = (1 / 2 : ℂ) • e₀ := by
    rw [hT_adj, add_apply, smul_apply, rankOne_e_self, hSadj0, add_zero]
  have hTadj1 : T.adjoint e₁ = (1 / 2 : ℂ) • e₁ := by
    rw [hT_adj, add_apply, smul_apply, rankOne_e_ne e₀ (by decide), smul_zero, zero_add, hSadj1]
  have hTadj2 : T.adjoint e₂ = (1 / 2 : ℂ) • e₁ := by
    rw [hT_adj, add_apply, smul_apply, rankOne_e_ne e₀ (by decide), smul_zero, zero_add, hSadj2]
  let M : E₃ →L[ℂ] E₃ := (1 / 2 : ℂ) • P₀ + ((Real.sqrt 2 / 2 : ℝ) : ℂ) • P₁
  have hM0 : M e₀ = (1 / 2 : ℂ) • e₀ := by
    rw [add_apply, smul_apply, smul_apply, rankOne_e_self, rankOne_e_ne e₁ (by decide), smul_zero,
      add_zero]
  have hM1 : M e₁ = ((Real.sqrt 2 / 2 : ℝ) : ℂ) • e₁ := by
    rw [add_apply, smul_apply, smul_apply, rankOne_e_ne e₀ (by decide), rankOne_e_self, smul_zero,
      zero_add]
  have hM2 : M e₂ = 0 := by
    rw [add_apply, smul_apply, smul_apply, rankOne_e_ne e₀ (by decide), rankOne_e_ne e₁ (by decide),
      smul_zero, smul_zero, add_zero]
  have hT_mod : T.modulus = M := by
    symm; rw [ContinuousLinearMap.eq_modulus_iff]
    refine ⟨hP0_pos.add (isPositive_ofReal_smul_rankOne_self (by positivity) e₁),
      clm_fin3_ext ?_ ?_ ?_⟩
    · rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hM0, map_smul, hM0,
        hT0, map_smul, hTadj0, smul_smul]
    · rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hM1, map_smul, hM1,
        smul_smul, hT1, map_add, map_smul, map_smul, hTadj1, hTadj2, smul_smul, ← add_smul]
      congr 1; rw [← Complex.ofReal_mul, ← sq, div_pow, Real.sq_sqrt zero_le_two]
      push_cast; norm_num
    · rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hM2, hT2, map_zero,
        map_zero]
  have hT_rp : rangeProj T.adjoint = P₀ + P₁ := clm_fin3_ext
    (by rw [rangeProj_def, add_apply, rankOne_e_self, rankOne_e_ne e₁ (by decide), add_zero]
        exact Submodule.starProjection_eq_self_iff.mpr (Submodule.le_topologicalClosure _ ⟨(2 : ℂ) •
          e₀, by rw [ContinuousLinearMap.coe_coe, map_smul, hTadj0, smul_smul]; norm_num; rfl⟩))
    (by rw [rangeProj_def, add_apply, rankOne_e_ne e₀ (by decide), rankOne_e_self, zero_add]
        exact Submodule.starProjection_eq_self_iff.mpr (Submodule.le_topologicalClosure _ ⟨(2 : ℂ) •
          e₁, by rw [ContinuousLinearMap.coe_coe, map_smul, hTadj1, smul_smul]; norm_num; rfl⟩))
    (by rw [rangeProj_adjoint_eq_starProjection_ker_orthogonal,
          Submodule.starProjection_orthogonal_val,
          Submodule.starProjection_eq_self_iff.mpr (LinearMap.mem_ker.mpr hT2), sub_self, add_apply,
          rankOne_e_ne e₀ (by decide), rankOne_e_ne e₁ (by decide), add_zero])
  let cS : ℝ := (2 - Real.sqrt 2) / 2
  have hcS_pos : 0 < cS := by
    have : Real.sqrt 2 < 2 := (Real.sqrt_sq zero_le_two).symm ▸ Real.sqrt_lt_sqrt (by positivity)
      (by norm_num); dsimp [cS]; linarith
  have hcS_lt_half : cS < 1 / 2 := by
    have : 1 < Real.sqrt 2 := Real.sqrt_one.symm ▸ Real.sqrt_lt_sqrt zero_le_one one_lt_two
    dsimp [cS]; linarith
  have hP1_sub : P₁ - ((Real.sqrt 2 / 2 : ℝ) : ℂ) • P₁ = (cS : ℂ) • P₁ := by
    nth_rw 1 [← one_smul ℂ P₁]; rw [← sub_smul]; congr 1; dsimp [cS]; push_cast; ring
  have hiterS : S.polarFactor.adjoint ∘L polarSplittingRest S = (cS : ℂ) • P₁ := by
    rw [adjoint_polarFactor_comp_polarSplittingRest]
    change rangeProj (InnerProductSpace.rankOne ℂ u₁ e₁).adjoint -
      (InnerProductSpace.rankOne ℂ u₁ e₁).modulus = (cS : ℂ) • P₁
    rw [hS_rp, hS_mod, hu₁_norm]; exact hP1_sub
  have hrhoS : opSpectralRadius (S.polarFactor.adjoint ∘L polarSplittingRest S) = cS := by
    rw [opSpectralRadius_eq_opNorm_of_isSelfAdjoint
      (isSelfAdjoint_adjoint_polarFactor_comp_polarSplittingRest S), hiterS,
      opNorm_ofReal_smul_rankOne_single, abs_of_pos hcS_pos]
  have hiterT : T.polarFactor.adjoint ∘L polarSplittingRest T =
      (1 / 2 : ℂ) • P₀ + (cS : ℂ) • P₁ := by
    rw [adjoint_polarFactor_comp_polarSplittingRest, hT_rp, hT_mod, add_sub_add_comm, hP1_sub]
    congr 1; nth_rw 1 [← one_smul ℂ P₀]; rw [← sub_smul]; congr 1; norm_num
  have hrhoT : opSpectralRadius (T.polarFactor.adjoint ∘L polarSplittingRest T) = 1 / 2 := by
    rw [opSpectralRadius_eq_opNorm_of_isSelfAdjoint
      (isSelfAdjoint_adjoint_polarFactor_comp_polarSplittingRest T), hiterT]
    refine le_antisymm ?_ ?_
    · rw [show (1 / 2 : ℂ) • P₀ + (cS : ℂ) • P₁ =
        (1 / 2 : ℂ) • P₀ + (cS : ℂ) • P₁ + (0 : ℂ) • InnerProductSpace.rankOne ℂ e₂ e₂ by simp]
      refine opNorm_diag_fin3_le (1 / 2 : ℂ) (cS : ℂ) 0 (r := 1 / 2) (by positivity)
        (by norm_num) ?_ (by norm_num)
      rw [Complex.norm_real, Real.norm_of_nonneg hcS_pos.le]; exact hcS_lt_half.le
    · have happ : ((1 / 2 : ℂ) • P₀ + (cS : ℂ) • P₁) e₀ = (1 / 2 : ℂ) • e₀ := by
        rw [add_apply, smul_apply, smul_apply, rankOne_e_self, rankOne_e_ne e₁ (by decide),
          smul_zero, add_zero]
      simpa using norm_le_opNorm_of_apply_single _ 0 0 (1 / 2 : ℂ) happ
  exact ⟨S.range.isClosed_of_finiteDimensional, T.range.isClosed_of_finiteDimensional,
    hS0, hS1, hS2, hT0, hT1, hT2, hstar,
    by rw [polarSplittingConverges_iff, hrhoT]; norm_num,
    by rw [polarSplittingConverges_iff, hrhoS]; linarith,
    hrhoS, hrhoT, by rw [hrhoS, hrhoT]; exact hcS_lt_half⟩

/-- Explicit operators `S, T` on `EuclideanSpace ℂ (Fin 3)` showing that `S.MinusOrder T` and
convergence of the polar proper splitting of `T` do not imply convergence of the polar proper
splitting of `S`. -/
theorem polarSplitting_minusOrder_not_converges_example :
    let e₀ : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 1 1
    let e₂ : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 2 1
    let S : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
      InnerProductSpace.rankOne ℂ (e₀ + (2 : ℂ) • e₁) e₀
    let T : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
      InnerProductSpace.rankOne ℂ e₀ e₀ + (1 / 2 : ℂ) • InnerProductSpace.rankOne ℂ e₁ e₁
    ∃ (hS : IsClosed (S.range : Set (EuclideanSpace ℂ (Fin 3))))
      (hT : IsClosed (T.range : Set (EuclideanSpace ℂ (Fin 3)))),
      S e₀ = e₀ + (2 : ℂ) • e₁ ∧ S e₁ = 0 ∧ S e₂ = 0 ∧
      T e₀ = e₀ ∧ T e₁ = (1 / 2 : ℂ) • e₁ ∧ T e₂ = 0 ∧
      S.MinusOrder T ∧ ¬ S.StarOrder T ∧ PolarSplittingConverges T hT ∧
      ‖rangeProj S.adjoint - S.modulus‖ = Real.sqrt 5 - 1 ∧ ¬ PolarSplittingConverges S hS := by
  intro e₀ e₁ e₂ S T
  let uS : E₃ := e₀ + (2 : ℂ) • e₁
  have hS0 : S e₀ = e₀ + (2 : ℂ) • e₁ := rankOne_e_self uS 0
  have hS1 : S e₁ = 0 := rankOne_e_ne uS (by decide)
  have hS2 : S e₂ = 0 := rankOne_e_ne uS (by decide)
  have hT0 : T e₀ = e₀ := by
    rw [add_apply, smul_apply, rankOne_e_self, rankOne_e_ne e₁ (by decide), smul_zero, add_zero]
  have hT1 : T e₁ = (1 / 2 : ℂ) • e₁ := by
    rw [add_apply, smul_apply, rankOne_e_ne e₀ (by decide), rankOne_e_self, zero_add]
  have hT2 : T e₂ = 0 := by
    rw [add_apply, smul_apply, rankOne_e_ne e₀ (by decide), rankOne_e_ne e₁ (by decide), smul_zero,
      add_zero]
  have hSadj0 : S.adjoint e₀ = e₀ := by
    rw [InnerProductSpace.adjoint_rankOne uS e₀, InnerProductSpace.rankOne_apply, inner_add_left,
      inner_smul_left, inner_e_self, inner_e_ne (by decide), mul_zero, add_zero, one_smul]
  have hSadj1 : S.adjoint e₁ = (2 : ℂ) • e₀ := by
    rw [InnerProductSpace.adjoint_rankOne uS e₀, InnerProductSpace.rankOne_apply, inner_add_left,
      inner_smul_left, inner_e_ne (by decide), inner_e_self, mul_one, zero_add, map_ofNat]
  have hSadj2 : S.adjoint e₂ = 0 := by
    rw [InnerProductSpace.adjoint_rankOne uS e₀, InnerProductSpace.rankOne_apply, inner_add_left,
      inner_smul_left, inner_e_ne (by decide), inner_e_ne (by decide), mul_zero, add_zero,
      zero_smul]
  have hT_adj : T.adjoint = T := by
    have h0 : (InnerProductSpace.rankOne ℂ e₀ e₀).IsPositive := by simp
    have h1 : ((1 / 2 : ℂ) • InnerProductSpace.rankOne ℂ e₁ e₁).IsPositive := by
      simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using
        isPositive_ofReal_smul_rankOne_self (by positivity : (0 : ℝ) ≤ 1 / 2) e₁
    rw [← ContinuousLinearMap.star_eq_adjoint, (h0.add h1).isSelfAdjoint.star_eq]
  let Q : E₃ →L[ℂ] E₃ := InnerProductSpace.rankOne ℂ e₀ (e₀ + (4 : ℂ) • e₁)
  have hQ0 : Q e₀ = e₀ := by
    rw [InnerProductSpace.rankOne_apply, inner_add_left, inner_smul_left, inner_e_self,
      inner_e_ne (by decide), mul_zero, add_zero, one_smul]
  have hQ1 : Q e₁ = (4 : ℂ) • e₀ := by
    rw [InnerProductSpace.rankOne_apply, inner_add_left, inner_smul_left, inner_e_ne (by decide),
      inner_e_self, mul_one, zero_add, map_ofNat]
  have hQ2 : Q e₂ = 0 := by
    rw [InnerProductSpace.rankOne_apply, inner_add_left, inner_smul_left, inner_e_ne (by decide),
      inner_e_ne (by decide), mul_zero, add_zero, zero_smul]
  have hS_idem : IsIdempotentElem S := by
    rw [IsIdempotentElem, ContinuousLinearMap.mul_def]
    exact clm_fin3_ext (by rw [ContinuousLinearMap.comp_apply, hS0, map_add, map_smul, hS1,
      smul_zero, add_zero, hS0]) (by rw [ContinuousLinearMap.comp_apply, hS1, map_zero])
      (by rw [ContinuousLinearMap.comp_apply, hS2, map_zero])
  have hQ_idem : IsIdempotentElem Q := by
    rw [IsIdempotentElem, ContinuousLinearMap.mul_def]
    exact clm_fin3_ext (by rw [ContinuousLinearMap.comp_apply, hQ0, hQ0])
      (by rw [ContinuousLinearMap.comp_apply, hQ1, map_smul, hQ0])
      (by rw [ContinuousLinearMap.comp_apply, hQ2, map_zero])
  have hminus : S.MinusOrder T := (ContinuousLinearMap.minusOrder_iff S T).mpr ⟨S, Q, hS_idem,
    hQ_idem, clm_fin3_ext (by rw [ContinuousLinearMap.comp_apply, hT0])
      (by rw [ContinuousLinearMap.comp_apply, hT1, map_smul, hS1, smul_zero])
      (by rw [ContinuousLinearMap.comp_apply, hT2, map_zero, hS2]),
    clm_fin3_ext (by rw [ContinuousLinearMap.comp_apply, hT_adj, hT0, hQ0, hSadj0])
      (by rw [ContinuousLinearMap.comp_apply, hT_adj, hT1, map_smul, hQ1, hSadj1, smul_smul]
          norm_num)
      (by rw [ContinuousLinearMap.comp_apply, hT_adj, hT2, map_zero, hSadj2])⟩
  have hnot_star : ¬ S.StarOrder T := fun hst ↦ by
    have hev := DFunLike.congr_fun (((ContinuousLinearMap.starOrder_iff_adjoint_comp_eq S T).mp
      hst).1) e₀
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hS0, hT0, map_add,
      map_smul, hSadj0, hSadj1, smul_smul] at hev
    have hcoord := congr_arg (fun v : E₃ ↦ v.ofLp 0) hev
    simp only [e₀, PiLp.add_apply, PiLp.smul_apply, PiLp.ofLp_single, Pi.single_eq_same] at hcoord
    norm_num at hcoord
  have hnormT_le : ‖T‖ ≤ 1 := by
    rw [show T = (1 : ℂ) • InnerProductSpace.rankOne ℂ e₀ e₀ + (1 / 2 : ℂ) •
      InnerProductSpace.rankOne ℂ e₁ e₁ + (0 : ℂ) • InnerProductSpace.rankOne ℂ e₂ e₂ by simp [T]]
    exact opNorm_diag_fin3_le 1 (1 / 2 : ℂ) 0 (r := 1) zero_le_one (by norm_num) (by norm_num)
      (by norm_num)
  have huS_norm : ‖uS‖ = Real.sqrt 5 := by
    have hsq : ‖uS‖ ^ 2 = (Real.sqrt 5) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 5)]
      simp only [uS, e₀, e₁, PiLp.add_apply, PiLp.smul_apply, PiLp.ofLp_single]; norm_num
    nlinarith [norm_nonneg uS, Real.sqrt_nonneg 5]
  have huS_ne : uS ≠ 0 := fun h ↦ by
    rw [h, norm_zero] at huS_norm; linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)]
  obtain ⟨hS_mod, hS_rp⟩ := polar_rankOne_single uS huS_ne 0
  let P₀ : E₃ →L[ℂ] E₃ := InnerProductSpace.rankOne ℂ e₀ e₀
  have hgt2 : 2 < Real.sqrt 5 :=
    (Real.sqrt_sq zero_le_two).symm ▸ Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  have hnorm_diff : ‖rangeProj S.adjoint - S.modulus‖ = Real.sqrt 5 - 1 := by
    have hdiff : rangeProj S.adjoint - S.modulus = (((1 - Real.sqrt 5) : ℝ) : ℂ) • P₀ := by
      change rangeProj (InnerProductSpace.rankOne ℂ uS e₀).adjoint -
        (InnerProductSpace.rankOne ℂ uS e₀).modulus = (((1 - Real.sqrt 5) : ℝ) : ℂ) • P₀
      rw [hS_rp, hS_mod, huS_norm]; change P₀ - ((Real.sqrt 5 : ℝ) : ℂ) • P₀ = _
      nth_rw 1 [← one_smul ℂ P₀]; rw [← sub_smul]; congr 1; push_cast; ring
    rw [hdiff, opNorm_ofReal_smul_rankOne_single, abs_of_neg (by linarith)]; ring
  exact ⟨S.range.isClosed_of_finiteDimensional, T.range.isClosed_of_finiteDimensional,
    hS0, hS1, hS2, hT0, hT1, hT2, hminus, hnot_star,
    (polarSplittingConverges_iff_opNorm_lt_two _).mpr (by linarith), hnorm_diff,
    by rw [polarSplittingConverges_iff_opNorm_rangeProj_adjoint_sub_modulus_lt_one
         S.range.isClosed_of_finiteDimensional, hnorm_diff]; linarith⟩

/-- Explicit operators `S, T` on `EuclideanSpace ℂ (Fin 3)` showing that `S.SharpOrder T` and
convergence of the polar proper splitting of `T` do not imply convergence of the polar proper
splitting of `S`. -/
theorem polarSplitting_sharpOrder_not_converges_example :
    let e₀ : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 1 1
    let e₂ : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 2 1
    let T : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
      (3 / 2 : ℂ) • InnerProductSpace.rankOne ℂ e₀ e₀ +
        (3 / 2 : ℂ) • InnerProductSpace.rankOne ℂ e₂ e₂
    let S : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
      (3 / 2 : ℂ) • InnerProductSpace.rankOne ℂ e₀ e₀ +
        (9 / 2 : ℂ) • InnerProductSpace.rankOne ℂ e₀ e₂
    ∃ (hS : IsClosed (S.range : Set (EuclideanSpace ℂ (Fin 3))))
      (hT : IsClosed (T.range : Set (EuclideanSpace ℂ (Fin 3)))),
      T e₀ = (3 / 2 : ℂ) • e₀ ∧ T e₁ = 0 ∧ T e₂ = (3 / 2 : ℂ) • e₂ ∧
      S e₀ = (3 / 2 : ℂ) • e₀ ∧ S e₁ = 0 ∧ S e₂ = (9 / 2 : ℂ) • e₀ ∧
      S.SharpOrder T ∧ ‖T‖ = 3 / 2 ∧ PolarSplittingConverges T hT ∧
      2 < ‖S‖ ∧ ¬ PolarSplittingConverges S hS := by
  intro e₀ e₁ e₂ T S
  have hT0 : T e₀ = (3 / 2 : ℂ) • e₀ := by
    rw [add_apply, smul_apply, smul_apply, rankOne_e_self, rankOne_e_ne e₂ (by decide), smul_zero,
      add_zero]
  have hT1 : T e₁ = 0 := by
    rw [add_apply, smul_apply, smul_apply, rankOne_e_ne e₀ (by decide), rankOne_e_ne e₂ (by decide),
      smul_zero, add_zero]
  have hT2 : T e₂ = (3 / 2 : ℂ) • e₂ := by
    rw [add_apply, smul_apply, smul_apply, rankOne_e_ne e₀ (by decide), rankOne_e_self, smul_zero,
      zero_add]
  have hS0 : S e₀ = (3 / 2 : ℂ) • e₀ := by
    rw [add_apply, smul_apply, smul_apply, rankOne_e_self, rankOne_e_ne e₀ (by decide), smul_zero,
      add_zero]
  have hS1 : S e₁ = 0 := by
    rw [add_apply, smul_apply, smul_apply, rankOne_e_ne e₀ (by decide), rankOne_e_ne e₀ (by decide),
      smul_zero, smul_zero, add_zero]
  have hS2 : S e₂ = (9 / 2 : ℂ) • e₀ := by
    rw [add_apply, smul_apply, smul_apply, rankOne_e_ne e₀ (by decide), rankOne_e_self, smul_zero,
      zero_add]
  let Q : E₃ →L[ℂ] E₃ := InnerProductSpace.rankOne ℂ e₀ (e₀ + (3 : ℂ) • e₂)
  have hQ0 : Q e₀ = e₀ := by
    rw [InnerProductSpace.rankOne_apply, inner_add_left, inner_smul_left, inner_e_self,
      inner_e_ne (by decide), mul_zero, add_zero, one_smul]
  have hQ1 : Q e₁ = 0 := by
    rw [InnerProductSpace.rankOne_apply, inner_add_left, inner_smul_left, inner_e_ne (by decide),
      inner_e_ne (by decide), mul_zero, add_zero, zero_smul]
  have hQ2 : Q e₂ = (3 : ℂ) • e₀ := by
    rw [InnerProductSpace.rankOne_apply, inner_add_left, inner_smul_left, inner_e_ne (by decide),
      inner_e_self, mul_one, zero_add, map_ofNat]
  have hSQ : S = (3 / 2 : ℂ) • Q := clm_fin3_ext (by rw [smul_apply, hS0, hQ0])
    (by rw [smul_apply, hS1, hQ1, smul_zero]) (by rw [smul_apply, hS2, hQ2, smul_smul]; norm_num)
  have hQ_idem : IsIdempotentElem Q := by
    rw [IsIdempotentElem, ContinuousLinearMap.mul_def]
    exact clm_fin3_ext (by rw [ContinuousLinearMap.comp_apply, hQ0, hQ0])
      (by rw [ContinuousLinearMap.comp_apply, hQ1, map_zero])
      (by rw [ContinuousLinearMap.comp_apply, hQ2, map_smul, hQ0])
  have h32_ne : (3 / 2 : ℂ) ≠ 0 := by norm_num
  have hQ_range : Q.range = S.range := by
    rw [hSQ]; ext y; simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, smul_apply]
    refine ⟨fun ⟨x, hx⟩ ↦ ⟨(2 / 3 : ℂ) • x, ?_⟩,
      fun ⟨x, hx⟩ ↦ ⟨(3 / 2 : ℂ) • x, by rw [map_smul, hx]⟩⟩
    rw [map_smul, smul_smul, show (3 / 2 : ℂ) * (2 / 3 : ℂ) = 1 by norm_num, one_smul, hx]
  have hQ_ker : Q.ker = S.ker := by rw [hSQ]; ext x; simp [LinearMap.mem_ker, h32_ne]
  have hsharp : S.SharpOrder T := (ContinuousLinearMap.sharpOrder_iff S T).mpr <| Or.inr ⟨Q,
    hQ_idem, hQ_range, hQ_ker,
    clm_fin3_ext (by rw [ContinuousLinearMap.comp_apply, hT0, map_smul, hQ0, hS0])
      (by rw [ContinuousLinearMap.comp_apply, hT1, map_zero, hS1])
      (by rw [ContinuousLinearMap.comp_apply, hT2, map_smul, hQ2, hS2, smul_smul]; norm_num),
    clm_fin3_ext (by rw [ContinuousLinearMap.comp_apply, hQ0, hT0, hS0])
      (by rw [ContinuousLinearMap.comp_apply, hQ1, map_zero, hS1])
      (by rw [ContinuousLinearMap.comp_apply, hQ2, map_smul, hT0, hS2, smul_smul]; norm_num)⟩
  have hnormT : ‖T‖ = 3 / 2 := le_antisymm
    (by rw [show T = (3 / 2 : ℂ) • InnerProductSpace.rankOne ℂ e₀ e₀ + (0 : ℂ) •
          InnerProductSpace.rankOne ℂ e₁ e₁ + (3 / 2 : ℂ) • InnerProductSpace.rankOne ℂ e₂ e₂
          by simp [T]]
        exact opNorm_diag_fin3_le (3 / 2 : ℂ) 0 (3 / 2 : ℂ) (r := 3 / 2) (by positivity)
          (by norm_num) (by norm_num) (by norm_num))
    (by simpa using norm_le_opNorm_of_apply_single T 0 0 (3 / 2 : ℂ) hT0)
  have hnormS_gt : 2 < ‖S‖ := by
    linarith [show (9 / 2 : ℝ) ≤ ‖S‖ by
      simpa using norm_le_opNorm_of_apply_single S 2 0 (9 / 2 : ℂ) hS2]
  exact ⟨S.range.isClosed_of_finiteDimensional, T.range.isClosed_of_finiteDimensional,
    hT0, hT1, hT2, hS0, hS1, hS2, hsharp, hnormT,
    (polarSplittingConverges_iff_opNorm_lt_two _).mpr (by rw [hnormT]; norm_num), hnormS_gt,
    by rw [polarSplittingConverges_iff_opNorm_lt_two S.range.isClosed_of_finiteDimensional]
       linarith⟩

end PolarOrderExamples

end Papers.arxiv_2403_10247
