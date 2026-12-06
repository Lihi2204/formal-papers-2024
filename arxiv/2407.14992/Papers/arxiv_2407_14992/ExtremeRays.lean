module

/- Source paper attribution (adapted work):
   Adapted from: Fatma Kılınç-Karzan and Shengding Sun, "On the strength of Burer's lifted
   convex relaxation to quadratic programming with ball constraints", arXiv:2407.14992 (v1),
   https://arxiv.org/abs/2407.14992v1 (DOI: 10.1007/s10107-025-02278-1). Copyright (c) 2024
   Fatma Kılınç-Karzan and Shengding Sun, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the preprint; no endorsement by
   the original authors is implied.
-/

public import PaperLib.Optimization.Conic.RankOneGenerated
public import Papers.arxiv_2407_14992.Defs

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Extreme Rays and Rank-One Generation in Burer's Two-Ball Lifted Relaxation

This module formalizes Section 3.2 of `arXiv:2407.14992v1`: rank-one generation (ROG) of the
single-ball lifted second-order cone `burerSingleCone` and Burer's exact two-ball cone
`burerExactConeTwo`, preservation of ROG under homogeneous supporting-hyperplane faces (together
with a concrete positive-level slice counterexample on Burer cones), the exact rank-`r`
decomposition of non-rank-one extreme rays of `burerConeTwo`, and an explicit rational rank-`3`
extreme-ray witness on `Fin 3`.

## Main declarations

- `Papers.arxiv_2407_14992.isRankOneGenerated_hyperplaneFace_of_le_zero`: homogeneous (`β = 0`)
  valid-inequality face preservation for `ProperCone.IsRankOneGenerated`.
- `Papers.arxiv_2407_14992.isRankOneGenerated_burerSingleCone`: rank-one generation of
  `burerSingleCone d` for every `d : EuclideanSpace ℝ (Fin (n + 2))`.
- `Papers.arxiv_2407_14992.isRankOneGenerated_burerExactConeTwo`: rank-one generation of
  `burerExactConeTwo c₁ r₁ c₂ r₂`.
- `Papers.arxiv_2407_14992.burerSingleCone_hyperplaneSlice_eq_empty_of_pos`: concrete `β > 0`
  counterexample on genuine `n = 1` Burer cones showing that inhomogeneous valid-inequality
  equality slices are empty and do not form cones.
- `Papers.arxiv_2407_14992.non_rank_one_extreme_ray_burerConeTwo`: exact rank-`r` decomposition of
  any extreme ray `Z` of `burerConeTwo c₁ r₁ c₂ r₂` with `1 < Z.toMatrix.rank` into one strictly
  interior lifted point of both balls and `r - 1` boundary points of the first ball, with second
  Lorentz image on `frontier (lorentzConeLast n)`.
- `Papers.arxiv_2407_14992.rankThreeWitnessZ`,
  `Papers.arxiv_2407_14992.rankThreeWitnessNormalizedZ`,
  `Papers.arxiv_2407_14992.isExtremeRay_rankThreeWitnessZ`,
  `Papers.arxiv_2407_14992.rank_toMatrix_rankThreeWitnessZ`,
  `Papers.arxiv_2407_14992.isExtremeRay_rankThreeWitnessNormalizedZ`,
  `Papers.arxiv_2407_14992.rank_toMatrix_rankThreeWitnessNormalizedZ`: explicit rational rank-`3`
  extreme-ray witnesses of `burerConeTwo` for `n = 1`.

## Source correspondence

Formalizes Section 3.2 of `main2.4.tex` (`arXiv:2407.14992v1`):
- Theorem 3 (`main2.4.tex:240-242`): `Papers.arxiv_2407_14992.isRankOneGenerated_burerExactConeTwo`.
- Proposition 2 (`main2.4.tex:244-251`):
  `Papers.arxiv_2407_14992.isRankOneGenerated_burerSingleCone`.
- Lemma 1 (`main2.4.tex:256-258`):
  `Papers.arxiv_2407_14992.isRankOneGenerated_hyperplaneFace_of_le_zero`,
  `Papers.arxiv_2407_14992.burerSingleCone_hyperplaneSlice_eq_empty_of_pos`.
- Theorem 4 (`main2.4.tex:265-276`):
  `Papers.arxiv_2407_14992.non_rank_one_extreme_ray_burerConeTwo`,
  `Papers.arxiv_2407_14992.rankThreeWitnessZ`,
  `Papers.arxiv_2407_14992.isExtremeRay_rankThreeWitnessZ`,
  `Papers.arxiv_2407_14992.rank_toMatrix_rankThreeWitnessZ`.

## Formalization Notes

- Lemma 1 (`main2.4.tex:256-261`, homogeneity omission): The preprint states that if $K$ is an ROG
  cone and $\langle \alpha, \xi \rangle \le \beta$ is a valid inequality for $K$, then
  $K \cap \{\xi : \langle \alpha, \xi \rangle = \beta\}$ is ROG, without explicitly recording
  $\beta = 0$. Every invocation in Section 3.2 uses $\beta = 0$ (namely $\langle -Q, Z \rangle \le
  0$ and $\langle -\mathrm{symmOuter}(d^1, d^2), Z \rangle \le 0$). For $\beta > 0$, conic scaling
  forces $\langle \alpha, \xi \rangle \le 0$ on $K$, so the level set
  $K \cap \{\xi : \langle \alpha, \xi \rangle = \beta\}$ is empty, omits $0$, and is not a cone
  (`Papers.arxiv_2407_14992.burerSingleCone_hyperplaneSlice_eq_empty_of_pos`). The homogeneous
  statement ($\beta = 0$) is formalized as
  `Papers.arxiv_2407_14992.isRankOneGenerated_hyperplaneFace_of_le_zero`.
-/

public section

open Set Filter
open scoped Topology Pointwise InnerProductSpace Matrix

namespace Papers.arxiv_2407_14992

/-! ### 1. Positive Semidefinite Schur-Deflation and Lorentz Interior Helpers -/

section DeflationHelpers

variable {ι : Type*} [Fintype ι]

private lemma outerSelf_mulVec (w d : EuclideanSpace ℝ ι) :
    (Matrix.SymmFrobenius.outerSelf w).toMatrix *ᵥ d.ofLp = inner ℝ w d • w.ofLp := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.SymmFrobenius.toMatrix_outerSelf_apply,
    Pi.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma dotProduct_ofLp_eq_inner (u v : EuclideanSpace ℝ ι) :
    u.ofLp ⬝ᵥ v.ofLp = inner ℝ u v := by
  rw [PiLp.inner_apply, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma dotProduct_mulVec_symm (Z : Matrix.SymmFrobenius ι) (u v : EuclideanSpace ℝ ι) :
    u.ofLp ⬝ᵥ (Z.toMatrix *ᵥ v.ofLp) = v.ofLp ⬝ᵥ (Z.toMatrix *ᵥ u.ofLp) := by
  rw [← inner_symmOuter_left, ← inner_symmOuter_left, symmOuter_comm]

private lemma inner_toLp_mulVec_eq_dotProduct (Z : Matrix.SymmFrobenius ι)
    (u v : EuclideanSpace ℝ ι) :
    inner ℝ (WithLp.toLp 2 (Z.toMatrix *ᵥ u.ofLp)) v = u.ofLp ⬝ᵥ (Z.toMatrix *ᵥ v.ofLp) := by
  rw [← dotProduct_ofLp_eq_inner, WithLp.ofLp_toLp, dotProduct_comm,
    ← dotProduct_mulVec_symm Z u v]

private lemma psd_mulVec_eq_zero_of_dotProduct_eq_zero {Z : Matrix.SymmFrobenius ι}
    (hZ : Z.toMatrix.PosSemidef) {d : EuclideanSpace ℝ ι}
    (hd : d.ofLp ⬝ᵥ (Z.toMatrix *ᵥ d.ofLp) = 0) :
    Z.toMatrix *ᵥ d.ofLp = 0 :=
  hZ.dotProduct_mulVec_zero_iff.mp (by rwa [star_trivial])

private lemma psd_sub_inv_smul_outerSelf {M : Matrix.SymmFrobenius ι}
    (hM : M.toMatrix.PosSemidef) {d : EuclideanSpace ℝ ι}
    (hd : M.toMatrix *ᵥ d.ofLp ≠ 0) :
    let w : EuclideanSpace ℝ ι := WithLp.toLp 2 (M.toMatrix *ᵥ d.ofLp)
    let γ : ℝ := inner ℝ d w
    w ≠ 0 ∧ 0 < γ ∧
      (M - γ⁻¹ • Matrix.SymmFrobenius.outerSelf w).toMatrix.PosSemidef ∧
      (M - γ⁻¹ • Matrix.SymmFrobenius.outerSelf w).toMatrix *ᵥ d.ofLp = 0 ∧
      (γ⁻¹ • Matrix.SymmFrobenius.outerSelf w).toMatrix *ᵥ d.ofLp = M.toMatrix *ᵥ d.ofLp := by
  intro w γ
  have hw_ne : w ≠ 0 := fun h0 ↦ hd (congrArg WithLp.ofLp h0)
  have hγ_eq : γ = d.ofLp ⬝ᵥ (M.toMatrix *ᵥ d.ofLp) := by
    dsimp [γ, w]
    rw [real_inner_comm, inner_toLp_mulVec_eq_dotProduct]
  have hγ_nn : 0 ≤ γ := by
    rw [hγ_eq]
    simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg d.ofLp
  have hγ_pos : 0 < γ := hγ_nn.lt_of_ne' fun h0 ↦
    hd (psd_mulVec_eq_zero_of_dotProduct_eq_zero hM (hγ_eq ▸ h0))
  have hA_mul :
      (γ⁻¹ • Matrix.SymmFrobenius.outerSelf w).toMatrix *ᵥ d.ofLp = M.toMatrix *ᵥ d.ofLp := by
    rw [map_smul, Matrix.smul_mulVec, outerSelf_mulVec, real_inner_comm d w]
    change γ⁻¹ • (γ • w.ofLp) = M.toMatrix *ᵥ d.ofLp
    rw [inv_smul_smul₀ hγ_pos.ne']
  have hR_mul : (M - γ⁻¹ • Matrix.SymmFrobenius.outerSelf w).toMatrix *ᵥ d.ofLp = 0 := by
    rw [map_sub, Matrix.sub_mulVec, hA_mul, sub_self]
  have hR_psd : (M - γ⁻¹ • Matrix.SymmFrobenius.outerSelf w).toMatrix.PosSemidef := by
    rw [Matrix.SymmFrobenius.posSemidef_toMatrix_iff]
    intro v
    let α : ℝ := inner ℝ w v / γ
    let vHat : EuclideanSpace ℝ ι := v - α • d
    have hnn : 0 ≤ vHat.ofLp ⬝ᵥ (M.toMatrix *ᵥ vHat.ofLp) := by
      simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg vHat.ofLp
    have hdv : d.ofLp ⬝ᵥ (M.toMatrix *ᵥ v.ofLp) = inner ℝ w v :=
      (inner_toLp_mulVec_eq_dotProduct M d v).symm
    have hv_dot : v.ofLp ⬝ᵥ ((Matrix.SymmFrobenius.outerSelf w).toMatrix *ᵥ v.ofLp) =
        (inner ℝ w v) ^ 2 := by
      rw [outerSelf_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_ofLp_eq_inner,
        real_inner_comm w v, sq]
    have hexpand : vHat.ofLp ⬝ᵥ (M.toMatrix *ᵥ vHat.ofLp) =
        inner ℝ v (WithLp.toLp 2
          ((M - γ⁻¹ • Matrix.SymmFrobenius.outerSelf w).toMatrix *ᵥ v.ofLp)) := by
      rw [← Matrix.SymmFrobenius.inner_outerSelf_eq_inner_toLp,
        Matrix.SymmFrobenius.inner_outerSelf_left, map_sub, map_smul, Matrix.sub_mulVec,
        Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, hv_dot]
      change (v.ofLp - α • d.ofLp) ⬝ᵥ (M.toMatrix *ᵥ (v.ofLp - α • d.ofLp)) = _
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, sub_dotProduct, sub_dotProduct,
        dotProduct_smul, smul_dotProduct, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        dotProduct_mulVec_symm M v d, hdv, ← hγ_eq]
      dsimp [α]
      field_simp [hγ_pos.ne']
      ring
    rwa [← hexpand]
  exact ⟨hw_ne, hγ_pos, hR_psd, hR_mul, hA_mul⟩

private lemma mem_interior_lorentzConeLast_of_not_mem_frontier {n : ℕ}
    {u : EuclideanSpace ℝ (Fin (n + 2))} (hu : u ∈ lorentzConeLast n)
    (hfr : u ∉ frontier (lorentzConeLast n : Set (EuclideanSpace ℝ (Fin (n + 2))))) :
    u ∈ interior (lorentzConeLast n : Set (EuclideanSpace ℝ (Fin (n + 2)))) := by
  rw [mem_lorentzConeLast_iff] at hu
  rw [mem_frontier_lorentzConeLast_iff] at hfr
  exact mem_interior_lorentzConeLast_iff.mpr (hu.lt_of_ne hfr)

end DeflationHelpers

/-! ### 2. Rank-One Generation of `burerSingleCone` and `burerExactConeTwo` -/

section RankOneGeneratedBurerCones

/-- Homogeneous supporting-hyperplane preservation of `ProperCone.IsRankOneGenerated`: if `K` is a
rank-one generated proper cone in `Matrix.SymmFrobenius ι` and `inner ℝ α ξ ≤ 0` holds for every
`ξ ∈ K`, then the hyperplane face `K.hyperplaneFace α = {ξ ∈ K | inner ℝ α ξ = 0}` is rank-one
generated. -/
theorem isRankOneGenerated_hyperplaneFace_of_le_zero {ι : Type*} [Fintype ι]
    {K : ProperCone ℝ (Matrix.SymmFrobenius ι)} (hK : K.IsRankOneGenerated)
    {α : Matrix.SymmFrobenius ι} (hα : ∀ ξ ∈ K, inner ℝ α ξ ≤ 0) :
    (K.hyperplaneFace α).IsRankOneGenerated :=
  hK.hyperplaneFace hα

section DimParam

variable {n : ℕ}

private lemma isSalient_burerSingleCone (d : EuclideanSpace ℝ (Fin (n + 2))) :
    (burerSingleCone d).IsSalient :=
  (ProperCone.isSalient_psdCone (Fin (n + 2))).anti
    (fun _ hZ ↦ ProperCone.mem_psdCone_iff.mpr (mem_burerSingleCone_iff.mp hZ).1)

/-- For every vector `d : EuclideanSpace ℝ (Fin (n + 2))`, the single-second-order-cone Burer
relaxation `burerSingleCone d = {Z ⪰ 0 | 0 ≤ inner ℝ (burerQ n) Z ∧ burerAct n d Z ∈
lorentzConeLast n}` is rank-one generated. -/
theorem isRankOneGenerated_burerSingleCone (d : EuclideanSpace ℝ (Fin (n + 2))) :
    (burerSingleCone d).IsRankOneGenerated := by
  rw [ProperCone.isRankOneGenerated_iff]
  refine ⟨fun _ hZ ↦ ProperCone.mem_psdCone_iff.mpr (mem_burerSingleCone_iff.mp hZ).1,
    fun Z hZ ↦ ?_⟩
  obtain ⟨hZ_psd, hZ_Q, hZ_L⟩ := mem_burerSingleCone_iff.mp hZ.mem
  by_cases hd0 : Z.toMatrix *ᵥ d.ofLp = 0
  · let F₀ := (ProperCone.psdHalfspace (burerQ n)).hyperplaneFace
      (-Matrix.SymmFrobenius.outerSelf d)
    have hF₀_rog : F₀.IsRankOneGenerated :=
      (ProperCone.isRankOneGenerated_psdHalfspace (burerQ n)).hyperplaneFace fun Y hY ↦ by
        have hY_psd : Y.toMatrix.PosSemidef :=
          ProperCone.mem_psdCone_iff.mp (ProperCone.mem_psdHalfspace_iff.mp hY).1
        rw [inner_neg_left, Matrix.SymmFrobenius.inner_outerSelf_left, neg_nonpos]
        simpa only [star_trivial] using hY_psd.dotProduct_mulVec_nonneg d.ofLp
    have hZ_F₀ : Z ∈ F₀ := by
      refine ProperCone.mem_hyperplaneFace_iff.mpr
        ⟨ProperCone.mem_psdHalfspace_iff.mpr ⟨ProperCone.mem_psdCone_iff.mpr hZ_psd, hZ_Q⟩, ?_⟩
      rw [inner_neg_left, Matrix.SymmFrobenius.inner_outerSelf_left, hd0, dotProduct_zero,
        neg_zero]
    have hle : F₀ ≤ burerSingleCone d := fun Y hY ↦ by
      obtain ⟨hY_half, hY_orth⟩ := ProperCone.mem_hyperplaneFace_iff.mp hY
      obtain ⟨hY_psd', hY_Q⟩ := ProperCone.mem_psdHalfspace_iff.mp hY_half
      have hY_psd : Y.toMatrix.PosSemidef := ProperCone.mem_psdCone_iff.mp hY_psd'
      rw [inner_neg_left, Matrix.SymmFrobenius.inner_outerSelf_left, neg_eq_zero] at hY_orth
      have hYd0 : Y.toMatrix *ᵥ d.ofLp = 0 :=
        psd_mulVec_eq_zero_of_dotProduct_eq_zero hY_psd hY_orth
      refine mem_burerSingleCone_iff.mpr ⟨hY_psd, hY_Q, ?_⟩
      rw [burerAct_apply, hYd0, Matrix.mulVec_zero, WithLp.toLp_zero]
      exact (lorentzConeLast n).zero_mem
    exact (ProperCone.isRankOneGenerated_iff.mp hF₀_rog).2 Z (hZ.mono hle hZ_F₀)
  · obtain ⟨hw₁_ne, hγ_pos, hR_psd, hR_mul, hA₁_mul⟩ := psd_sub_inv_smul_outerSelf hZ_psd hd0
    let w₁ : EuclideanSpace ℝ (Fin (n + 2)) := WithLp.toLp 2 (Z.toMatrix *ᵥ d.ofLp)
    let γ : ℝ := inner ℝ d w₁
    let A₁ : Matrix.SymmFrobenius (Fin (n + 2)) := γ⁻¹ • Matrix.SymmFrobenius.outerSelf w₁
    let R : Matrix.SymmFrobenius (Fin (n + 2)) := Z - A₁
    have hPw₁ : WithLp.toLp 2 (burerP n *ᵥ w₁.ofLp) ∈ lorentzConeLast n := by
      simpa only [burerAct_apply] using hZ_L
    have hQw₁_nn : 0 ≤ inner ℝ (burerQ n) (Matrix.SymmFrobenius.outerSelf w₁) :=
      (inner_burerQ_outerSelf_nonneg_iff w₁).mpr (Or.inl hPw₁)
    have hq₁_nn : 0 ≤ inner ℝ (burerQ n) A₁ := by
      dsimp [A₁]; rw [inner_smul_right]
      exact mul_nonneg (inv_nonneg.mpr hγ_pos.le) hQw₁_nn
    have hA₁_psd : A₁.toMatrix.PosSemidef := by
      dsimp [A₁]; rw [map_smul]
      exact (Matrix.SymmFrobenius.posSemidef_toMatrix_outerSelf w₁).smul (inv_nonneg.mpr hγ_pos.le)
    have hA₁_mem : A₁ ∈ burerSingleCone d := by
      refine mem_burerSingleCone_iff.mpr ⟨hA₁_psd, hq₁_nn, ?_⟩
      rw [burerAct_apply, hA₁_mul]; exact hPw₁
    have hZ_split : A₁ + R = Z := add_sub_cancel A₁ Z
    rcases le_or_gt 0 (inner ℝ (burerQ n) R) with hqR_nn | hqR_neg
    · have hR_mem : R ∈ burerSingleCone d := by
        refine mem_burerSingleCone_iff.mpr ⟨hR_psd, hqR_nn, ?_⟩
        rw [burerAct_apply, hR_mul, Matrix.mulVec_zero, WithLp.toLp_zero]
        exact (lorentzConeLast n).zero_mem
      have hR_ray : R ∈ (ℝ ∙₊ Z) :=
        ((ProperCone.isExtremeRay_iff_forall_add_eq
          (isSalient_burerSingleCone d)).mp hZ).2.2 hA₁_mem hR_mem hZ_split |>.2
      obtain ⟨c, -, hcZ⟩ := PointedCone.mem_hull_singleton.mp hR_ray
      have hc_mul : c • (Z.toMatrix *ᵥ d.ofLp) = 0 := by
        calc c • (Z.toMatrix *ᵥ d.ofLp)
          _ = (c • Z).toMatrix *ᵥ d.ofLp := by rw [map_smul, Matrix.smul_mulVec]
          _ = R.toMatrix *ᵥ d.ofLp := by rw [hcZ]
          _ = 0 := hR_mul
      have hc0 : c = 0 := (smul_eq_zero.mp hc_mul).resolve_right hd0
      have hR0 : R = 0 := by rw [← hcZ, hc0, zero_smul]
      have hZ_eq : Z = Matrix.SymmFrobenius.outerSelf (Real.sqrt γ⁻¹ • w₁) := by
        calc Z = A₁ + R := hZ_split.symm
          _ = A₁ := by rw [hR0, add_zero]
          _ = Matrix.SymmFrobenius.outerSelf (Real.sqrt γ⁻¹ • w₁) := by
              dsimp [A₁]
              rw [Matrix.SymmFrobenius.outerSelf_smul, Real.sq_sqrt (inv_nonneg.mpr hγ_pos.le)]
      exact (Matrix.SymmFrobenius.rank_eq_one_iff_exists_outerSelf
        (ProperCone.mem_psdCone_iff.mpr hZ_psd)).mpr
        ⟨Real.sqrt γ⁻¹ • w₁,
          smul_ne_zero (Real.sqrt_pos.mpr (inv_pos.mpr hγ_pos)).ne' hw₁_ne, hZ_eq⟩
    · have hsum_Q : inner ℝ (burerQ n) A₁ + inner ℝ (burerQ n) R = inner ℝ (burerQ n) Z := by
        rw [← inner_add_right, hZ_split]
      have hq₁_pos : 0 < inner ℝ (burerQ n) A₁ := by linarith
      have hQw₁_ne : inner ℝ (burerQ n) (Matrix.SymmFrobenius.outerSelf w₁) ≠ 0 := fun h0 ↦ by
        dsimp [A₁] at hq₁_pos
        rw [inner_smul_right, h0, mul_zero] at hq₁_pos
        exact lt_irrefl 0 hq₁_pos
      have hnot_fr : WithLp.toLp 2 (burerP n *ᵥ w₁.ofLp) ∉
          frontier (lorentzConeLast n : Set (EuclideanSpace ℝ (Fin (n + 2)))) := fun hfr ↦
        hQw₁_ne ((inner_burerQ_outerSelf_eq_zero_iff_mem_frontier w₁).mpr (Or.inl hfr))
      have hint : burerAct n d Z ∈
          interior (lorentzConeLast n : Set (EuclideanSpace ℝ (Fin (n + 2)))) :=
        mem_interior_lorentzConeLast_of_not_mem_frontier hZ_L hnot_fr
      let U : Set (Matrix.SymmFrobenius (Fin (n + 2))) :=
        (burerAct n d) ⁻¹' interior (lorentzConeLast n : Set (EuclideanSpace ℝ (Fin (n + 2))))
      have hU_nhds : U ∈ 𝓝 Z := (isOpen_interior.preimage (burerAct n d).continuous).mem_nhds hint
      have hsub : (burerSingleCone d : Set (Matrix.SymmFrobenius (Fin (n + 2)))) ⊆
          ProperCone.psdHalfspace (burerQ n) := fun X hX ↦ by
        obtain ⟨hp, hq, -⟩ := mem_burerSingleCone_iff.mp hX
        exact ProperCone.mem_psdHalfspace_iff.mpr ⟨ProperCone.mem_psdCone_iff.mpr hp, hq⟩
      have hinter : (ProperCone.psdHalfspace (burerQ n) :
          Set (Matrix.SymmFrobenius (Fin (n + 2)))) ∩ U ⊆ burerSingleCone d :=
        fun X ⟨hX_half, hX_U⟩ ↦ by
          obtain ⟨hp, hq⟩ := ProperCone.mem_psdHalfspace_iff.mp hX_half
          exact mem_burerSingleCone_iff.mpr
            ⟨ProperCone.mem_psdCone_iff.mp hp, hq, interior_subset hX_U⟩
      have hsal_half : (ProperCone.psdHalfspace (burerQ n)).IsSalient :=
        (ProperCone.isSalient_psdCone (Fin (n + 2))).anti
          (fun _ hX ↦ (ProperCone.mem_psdHalfspace_iff.mp hX).1)
      exact (ProperCone.isRankOneGenerated_iff.mp
        (ProperCone.isRankOneGenerated_psdHalfspace (burerQ n))).2 Z
        (hZ.of_nhds_inter_subset hsal_half hsub hU_nhds hinter)

private noncomputable def burerExactConeGen (d₁ d₂ : EuclideanSpace ℝ (Fin (n + 2))) :
    ProperCone ℝ (Matrix.SymmFrobenius (Fin (n + 2))) :=
  ProperCone.psdCone (Fin (n + 2)) ⊓
    ((ProperCone.positive ℝ ℝ).comap (innerSL ℝ (burerQ n)) ⊓
      ((lorentzConeLast n).comap (burerAct n d₁) ⊓
        ((lorentzConeLast n).comap (burerAct n d₂) ⊓
          (⊥ : ProperCone ℝ ℝ).comap (innerSL ℝ (symmOuter d₁ d₂)))))

private lemma mem_burerExactConeGen_iff {d₁ d₂ : EuclideanSpace ℝ (Fin (n + 2))}
    {Z : Matrix.SymmFrobenius (Fin (n + 2))} :
    Z ∈ burerExactConeGen d₁ d₂ ↔ Z.toMatrix.PosSemidef ∧ 0 ≤ inner ℝ (burerQ n) Z ∧
      burerAct n d₁ Z ∈ lorentzConeLast n ∧
      burerAct n d₂ Z ∈ lorentzConeLast n ∧
      d₁.ofLp ⬝ᵥ (Z.toMatrix *ᵥ d₂.ofLp) = 0 := by
  simp [burerExactConeGen]

private lemma burerExactConeGen_symm (d₁ d₂ : EuclideanSpace ℝ (Fin (n + 2))) :
    burerExactConeGen d₁ d₂ = burerExactConeGen d₂ d₁ := by
  ext Z
  simp only [mem_burerExactConeGen_iff, dotProduct_mulVec_symm Z d₁ d₂]
  tauto

private lemma rank_eq_one_of_mulVec_left_eq_zero_burerExactConeGen
    {d₁ d₂ : EuclideanSpace ℝ (Fin (n + 2))} {Z : Matrix.SymmFrobenius (Fin (n + 2))}
    (hZ : (burerExactConeGen d₁ d₂).IsExtremeRay Z) (hd₁ : Z.toMatrix *ᵥ d₁.ofLp = 0) :
    Z.toMatrix.rank = 1 := by
  obtain ⟨hZ_psd, hZ_Q, -, hZ_L2, -⟩ := mem_burerExactConeGen_iff.mp hZ.mem
  let F := (burerSingleCone d₂).hyperplaneFace (-Matrix.SymmFrobenius.outerSelf d₁)
  have hF_rog : F.IsRankOneGenerated :=
    (isRankOneGenerated_burerSingleCone d₂).hyperplaneFace fun Y hY ↦ by
      have hY_psd := (mem_burerSingleCone_iff.mp hY).1
      rw [inner_neg_left, Matrix.SymmFrobenius.inner_outerSelf_left, neg_nonpos]
      simpa only [star_trivial] using hY_psd.dotProduct_mulVec_nonneg d₁.ofLp
  have hZ_F : Z ∈ F := by
    refine ProperCone.mem_hyperplaneFace_iff.mpr
      ⟨mem_burerSingleCone_iff.mpr ⟨hZ_psd, hZ_Q, hZ_L2⟩, ?_⟩
    rw [inner_neg_left, Matrix.SymmFrobenius.inner_outerSelf_left, hd₁, dotProduct_zero, neg_zero]
  have hle : F ≤ burerExactConeGen d₁ d₂ := fun Y hY ↦ by
    obtain ⟨hY_s, hY_orth⟩ := ProperCone.mem_hyperplaneFace_iff.mp hY
    obtain ⟨hY_psd, hY_Q, hY_L2⟩ := mem_burerSingleCone_iff.mp hY_s
    rw [inner_neg_left, Matrix.SymmFrobenius.inner_outerSelf_left, neg_eq_zero] at hY_orth
    have hYd₁ : Y.toMatrix *ᵥ d₁.ofLp = 0 :=
      psd_mulVec_eq_zero_of_dotProduct_eq_zero hY_psd hY_orth
    refine mem_burerExactConeGen_iff.mpr ⟨hY_psd, hY_Q, ?_, hY_L2, ?_⟩
    · rw [burerAct_apply, hYd₁, Matrix.mulVec_zero, WithLp.toLp_zero]
      exact (lorentzConeLast n).zero_mem
    · rw [dotProduct_mulVec_symm Y d₁ d₂, hYd₁, dotProduct_zero]
  exact (ProperCone.isRankOneGenerated_iff.mp hF_rog).2 Z (hZ.mono hle hZ_F)

private lemma mem_burerExactConeGen_add_smul {d₁ d₂ : EuclideanSpace ℝ (Fin (n + 2))}
    {A R : Matrix.SymmFrobenius (Fin (n + 2))} {t : ℝ}
    (hA_psd : A.toMatrix.PosSemidef) (hR_psd : R.toMatrix.PosSemidef) (ht : 0 ≤ t)
    (hQ : 0 ≤ inner ℝ (burerQ n) A + t * inner ℝ (burerQ n) R)
    (hAct₁ : burerAct n d₁ A ∈ lorentzConeLast n)
    (hAd₂ : A.toMatrix *ᵥ d₂.ofLp = 0)
    (hRd₁ : R.toMatrix *ᵥ d₁.ofLp = 0) (hRd₂ : R.toMatrix *ᵥ d₂.ofLp = 0) :
    A + t • R ∈ burerExactConeGen d₁ d₂ := by
  have hd₂0 : (A + t • R).toMatrix *ᵥ d₂.ofLp = 0 := by
    rw [map_add, map_smul, Matrix.add_mulVec, Matrix.smul_mulVec, hAd₂, hRd₂, smul_zero, add_zero]
  refine mem_burerExactConeGen_iff.mpr ⟨?_, ?_, ?_, ?_, by rw [hd₂0, dotProduct_zero]⟩
  · rw [map_add, map_smul]; exact hA_psd.add (hR_psd.smul ht)
  · rwa [inner_add_right, inner_smul_right]
  · have hd₁_eq : (A + t • R).toMatrix *ᵥ d₁.ofLp = A.toMatrix *ᵥ d₁.ofLp := by
      rw [map_add, map_smul, Matrix.add_mulVec, Matrix.smul_mulVec, hRd₁, smul_zero, add_zero]
    rw [burerAct_apply, hd₁_eq, ← burerAct_apply]
    exact hAct₁
  · rw [burerAct_apply, hd₂0, Matrix.mulVec_zero, WithLp.toLp_zero]
    exact (lorentzConeLast n).zero_mem

private lemma isRankOneGenerated_burerExactConeGen (d₁ d₂ : EuclideanSpace ℝ (Fin (n + 2))) :
    (burerExactConeGen d₁ d₂).IsRankOneGenerated := by
  have hsub : (burerExactConeGen d₁ d₂ : Set (Matrix.SymmFrobenius (Fin (n + 2)))) ⊆
      ProperCone.psdCone (Fin (n + 2)) :=
    fun _ hZ ↦ ProperCone.mem_psdCone_iff.mpr (mem_burerExactConeGen_iff.mp hZ).1
  have hsal : (burerExactConeGen d₁ d₂).IsSalient :=
    (ProperCone.isSalient_psdCone (Fin (n + 2))).anti hsub
  rw [ProperCone.isRankOneGenerated_iff]
  refine ⟨hsub, fun Z hZ ↦ ?_⟩
  by_cases hd₁ : Z.toMatrix *ᵥ d₁.ofLp = 0
  · exact rank_eq_one_of_mulVec_left_eq_zero_burerExactConeGen hZ hd₁
  by_cases hd₂ : Z.toMatrix *ᵥ d₂.ofLp = 0
  · exact rank_eq_one_of_mulVec_left_eq_zero_burerExactConeGen
      (burerExactConeGen_symm d₁ d₂ ▸ hZ) hd₂
  exfalso
  obtain ⟨hZ_psd, hZ_Q, hZ_L1, hZ_L2, hZ_orth⟩ := mem_burerExactConeGen_iff.mp hZ.mem
  have hdef₁ := psd_sub_inv_smul_outerSelf hZ_psd hd₁
  set w₁ : EuclideanSpace ℝ (Fin (n + 2)) := WithLp.toLp 2 (Z.toMatrix *ᵥ d₁.ofLp)
  set γ₁ : ℝ := inner ℝ d₁ w₁
  set A₁ : Matrix.SymmFrobenius (Fin (n + 2)) := γ₁⁻¹ • Matrix.SymmFrobenius.outerSelf w₁
  set M₁ : Matrix.SymmFrobenius (Fin (n + 2)) := Z - A₁
  obtain ⟨-, hγ₁_pos, hM₁_psd, hM₁_d₁, hA₁_d₁⟩ :
      w₁ ≠ 0 ∧ 0 < γ₁ ∧ M₁.toMatrix.PosSemidef ∧ M₁.toMatrix *ᵥ d₁.ofLp = 0 ∧
      A₁.toMatrix *ᵥ d₁.ofLp = Z.toMatrix *ᵥ d₁.ofLp := hdef₁
  have hw₁_d₂ : inner ℝ w₁ d₂ = 0 := by
    rw [inner_toLp_mulVec_eq_dotProduct, hZ_orth]
  have hA₁_d₂ : A₁.toMatrix *ᵥ d₂.ofLp = 0 := by
    rw [map_smul, Matrix.smul_mulVec, outerSelf_mulVec, hw₁_d₂, zero_smul, smul_zero]
  have hM₁_d₂_eq : M₁.toMatrix *ᵥ d₂.ofLp = Z.toMatrix *ᵥ d₂.ofLp := by
    rw [map_sub, Matrix.sub_mulVec, hA₁_d₂, sub_zero]
  have hM₁_d₂_ne : M₁.toMatrix *ᵥ d₂.ofLp ≠ 0 := hM₁_d₂_eq.symm ▸ hd₂
  have hdef₂ := psd_sub_inv_smul_outerSelf hM₁_psd hM₁_d₂_ne
  set w₂ : EuclideanSpace ℝ (Fin (n + 2)) := WithLp.toLp 2 (M₁.toMatrix *ᵥ d₂.ofLp)
  set γ₂ : ℝ := inner ℝ d₂ w₂
  set A₂ : Matrix.SymmFrobenius (Fin (n + 2)) := γ₂⁻¹ • Matrix.SymmFrobenius.outerSelf w₂
  set R : Matrix.SymmFrobenius (Fin (n + 2)) := M₁ - A₂
  obtain ⟨-, hγ₂_pos, hR_psd, hR_d₂, hA₂_d₂⟩ :
      w₂ ≠ 0 ∧ 0 < γ₂ ∧ R.toMatrix.PosSemidef ∧ R.toMatrix *ᵥ d₂.ofLp = 0 ∧
      A₂.toMatrix *ᵥ d₂.ofLp = M₁.toMatrix *ᵥ d₂.ofLp := hdef₂
  have hw₂_eq : w₂ = WithLp.toLp 2 (Z.toMatrix *ᵥ d₂.ofLp) := congrArg (WithLp.toLp 2) hM₁_d₂_eq
  have hw₂_d₁ : inner ℝ w₂ d₁ = 0 := by
    rw [hw₂_eq, inner_toLp_mulVec_eq_dotProduct, dotProduct_mulVec_symm Z d₂ d₁, hZ_orth]
  have hA₂_d₁ : A₂.toMatrix *ᵥ d₁.ofLp = 0 := by
    rw [map_smul, Matrix.smul_mulVec, outerSelf_mulVec, hw₂_d₁, zero_smul, smul_zero]
  have hR_d₁ : R.toMatrix *ᵥ d₁.ofLp = 0 := by
    change (M₁ - A₂).toMatrix *ᵥ d₁.ofLp = 0
    rw [map_sub, Matrix.sub_mulVec, hM₁_d₁, hA₂_d₁, sub_self]
  have hA₁_psd : A₁.toMatrix.PosSemidef := by
    rw [map_smul]
    exact (Matrix.SymmFrobenius.posSemidef_toMatrix_outerSelf w₁).smul (inv_nonneg.mpr hγ₁_pos.le)
  have hA₂_psd : A₂.toMatrix.PosSemidef := by
    rw [map_smul]
    exact (Matrix.SymmFrobenius.posSemidef_toMatrix_outerSelf w₂).smul (inv_nonneg.mpr hγ₂_pos.le)
  have hAct_A₁ : burerAct n d₁ A₁ ∈ lorentzConeLast n := by
    rw [burerAct_apply, hA₁_d₁, ← burerAct_apply]; exact hZ_L1
  have hAct_A₂ : burerAct n d₂ A₂ ∈ lorentzConeLast n := by
    rw [burerAct_apply, hA₂_d₂, hM₁_d₂_eq, ← burerAct_apply]; exact hZ_L2
  have hq₁_nn : 0 ≤ inner ℝ (burerQ n) A₁ := by
    rw [inner_smul_right]
    have hPw₁ : WithLp.toLp 2 (burerP n *ᵥ w₁.ofLp) ∈ lorentzConeLast n := by
      simpa only [burerAct_apply] using hZ_L1
    exact mul_nonneg (inv_nonneg.mpr hγ₁_pos.le)
      ((inner_burerQ_outerSelf_nonneg_iff w₁).mpr (Or.inl hPw₁))
  have hq₂_nn : 0 ≤ inner ℝ (burerQ n) A₂ := by
    rw [inner_smul_right]
    have hPw₂ : WithLp.toLp 2 (burerP n *ᵥ w₂.ofLp) ∈ lorentzConeLast n := by
      rw [hw₂_eq]; simpa only [burerAct_apply] using hZ_L2
    exact mul_nonneg (inv_nonneg.mpr hγ₂_pos.le)
      ((inner_burerQ_outerSelf_nonneg_iff w₂).mpr (Or.inl hPw₂))
  have hZ_sum : A₁ + A₂ + R = Z := by change A₁ + A₂ + (Z - A₁ - A₂) = Z; abel
  have hQ_sum : inner ℝ (burerQ n) A₁ + inner ℝ (burerQ n) A₂ + inner ℝ (burerQ n) R =
      inner ℝ (burerQ n) Z := by
    rw [← inner_add_right, ← inner_add_right, hZ_sum]
  have hex_t : ∃ t₁ t₂ : ℝ, 0 ≤ t₁ ∧ 0 ≤ t₂ ∧ t₁ + t₂ = 1 ∧
      0 ≤ inner ℝ (burerQ n) A₁ + t₁ * inner ℝ (burerQ n) R ∧
      0 ≤ inner ℝ (burerQ n) A₂ + t₂ * inner ℝ (burerQ n) R := by
    rcases le_or_gt 0 (inner ℝ (burerQ n) R) with hqR_nn | hqR_neg
    · exact ⟨0, 1, le_rfl, zero_le_one, zero_add 1, by simpa using hq₁_nn,
        by simpa using add_nonneg hq₂_nn hqR_nn⟩
    · set q₁ := inner ℝ (burerQ n) A₁
      set q₂ := inner ℝ (burerQ n) A₂
      set qR := inner ℝ (burerQ n) R
      have hq12_pos : 0 < q₁ + q₂ := by linarith
      refine ⟨q₁ / (q₁ + q₂), q₂ / (q₁ + q₂), div_nonneg hq₁_nn hq12_pos.le,
        div_nonneg hq₂_nn hq12_pos.le, by field_simp [hq12_pos.ne'], ?_, ?_⟩
      · have h1 : q₁ + q₁ / (q₁ + q₂) * qR = q₁ / (q₁ + q₂) * (q₁ + q₂ + qR) := by
          field_simp [hq12_pos.ne']
        rw [h1]
        exact mul_nonneg (div_nonneg hq₁_nn hq12_pos.le) (by linarith)
      · have h2 : q₂ + q₂ / (q₁ + q₂) * qR = q₂ / (q₁ + q₂) * (q₁ + q₂ + qR) := by
          field_simp [hq12_pos.ne']
        rw [h2]
        exact mul_nonneg (div_nonneg hq₂_nn hq12_pos.le) (by linarith)
  obtain ⟨t₁, t₂, ht₁_nn, ht₂_nn, ht12, hQ₁, hQ₂⟩ := hex_t
  let B₁ := A₁ + t₁ • R
  let B₂ := A₂ + t₂ • R
  have hB₁ : B₁ ∈ burerExactConeGen d₁ d₂ :=
    mem_burerExactConeGen_add_smul hA₁_psd hR_psd ht₁_nn hQ₁ hAct_A₁ hA₁_d₂ hR_d₁ hR_d₂
  have hB₂ : B₂ ∈ burerExactConeGen d₁ d₂ := by
    rw [burerExactConeGen_symm]
    exact mem_burerExactConeGen_add_smul hA₂_psd hR_psd ht₂_nn hQ₂ hAct_A₂ hA₂_d₁ hR_d₂ hR_d₁
  have hB12 : B₁ + B₂ = Z := by
    calc (A₁ + t₁ • R) + (A₂ + t₂ • R)
      _ = A₁ + A₂ + (t₁ + t₂) • R := by module
      _ = A₁ + A₂ + R := by rw [ht12, one_smul]
      _ = Z := hZ_sum
  have hB₂_ray : B₂ ∈ (ℝ ∙₊ Z) :=
    ((ProperCone.isExtremeRay_iff_forall_add_eq hsal).mp hZ).2.2 hB₁ hB₂ hB12 |>.2
  obtain ⟨c, -, hcZ⟩ := PointedCone.mem_hull_singleton.mp hB₂_ray
  have hB₂_d₁ : B₂.toMatrix *ᵥ d₁.ofLp = 0 := by
    change (A₂ + t₂ • R).toMatrix *ᵥ d₁.ofLp = 0
    rw [map_add, Matrix.add_mulVec, hA₂_d₁, zero_add, map_smul, Matrix.smul_mulVec, hR_d₁,
      smul_zero]
  have hB₂_d₂ : B₂.toMatrix *ᵥ d₂.ofLp = Z.toMatrix *ᵥ d₂.ofLp := by
    change (A₂ + t₂ • R).toMatrix *ᵥ d₂.ofLp = Z.toMatrix *ᵥ d₂.ofLp
    rw [map_add, Matrix.add_mulVec, hA₂_d₂, map_smul, Matrix.smul_mulVec, hR_d₂, smul_zero,
      add_zero, hM₁_d₂_eq]
  have hc_d₁ : c • (Z.toMatrix *ᵥ d₁.ofLp) = 0 := by
    calc c • (Z.toMatrix *ᵥ d₁.ofLp)
      _ = (c • Z).toMatrix *ᵥ d₁.ofLp := by rw [map_smul, Matrix.smul_mulVec]
      _ = B₂.toMatrix *ᵥ d₁.ofLp := by rw [hcZ]
      _ = 0 := hB₂_d₁
  have hc0 : c = 0 := (smul_eq_zero.mp hc_d₁).resolve_right hd₁
  have hB₂_zero : B₂ = 0 := by rw [← hcZ, hc0, zero_smul]
  rw [hB₂_zero, map_zero, Matrix.zero_mulVec] at hB₂_d₂
  exact hd₂ hB₂_d₂.symm

/-- Burer's exact two-ball lifted relaxation cone `burerExactConeTwo c₁ r₁ c₂ r₂` is rank-one
generated for all centers `c₁, c₂ : EuclideanSpace ℝ (Fin n)` and radii `r₁, r₂ : ℝ`. -/
theorem isRankOneGenerated_burerExactConeTwo (c₁ : EuclideanSpace ℝ (Fin n)) (r₁ : ℝ)
    (c₂ : EuclideanSpace ℝ (Fin n)) (r₂ : ℝ) :
    (burerExactConeTwo c₁ r₁ c₂ r₂).IsRankOneGenerated := by
  have heq : burerExactConeTwo c₁ r₁ c₂ r₂ =
      burerExactConeGen (burerBallVecSingle c₁ r₁) (burerBallVecSingle c₂ r₂) := by
    ext Z
    rw [mem_burerExactConeTwo_iff, mem_burerExactConeGen_iff]
  rw [heq]
  exact isRankOneGenerated_burerExactConeGen _ _

end DimParam

/-- Concrete `β > 0` counterexample on genuine `n = 1` Burer cones: for `c₁ = c₂ = 0` and
`r₁ = r₂ = 1`, `(ballConstraintSet ![c₁, c₂] ![1, 1]).Nonempty` holds, both
`K₁ := burerSingleCone (burerBallVecSingle c₁ 1)` and `K₂ := burerExactConeTwo c₁ 1 c₂ 1` are
nontrivial rank-one generated proper cones, and `α = 0`, `β = 1 > 0` gives a valid inequality
`∀ ξ ∈ Kᵢ, inner ℝ α ξ ≤ β` whose equality slice `{ξ ∈ Kᵢ | inner ℝ α ξ = β}` is empty, omits `0`,
and is not the carrier of any pointed cone. -/
theorem burerSingleCone_hyperplaneSlice_eq_empty_of_pos :
    let c₀ : EuclideanSpace ℝ (Fin 1) := 0
    let K₁ : ProperCone ℝ (Matrix.SymmFrobenius (Fin 3)) :=
      burerSingleCone (burerBallVecSingle c₀ 1)
    let K₂ : ProperCone ℝ (Matrix.SymmFrobenius (Fin 3)) := burerExactConeTwo c₀ 1 c₀ 1
    let α : Matrix.SymmFrobenius (Fin 3) := 0
    let β : ℝ := 1
    (ballConstraintSet ![c₀, c₀] ![1, 1]).Nonempty ∧
      K₁.IsRankOneGenerated ∧ K₂.IsRankOneGenerated ∧
      (K₁ : Set (Matrix.SymmFrobenius (Fin 3))) ≠ {0} ∧
      (K₂ : Set (Matrix.SymmFrobenius (Fin 3))) ≠ {0} ∧
      0 < β ∧
      (∀ ξ ∈ K₁, inner ℝ α ξ ≤ β) ∧
      (∀ ξ ∈ K₂, inner ℝ α ξ ≤ β) ∧
      {ξ : Matrix.SymmFrobenius (Fin 3) | ξ ∈ K₁ ∧ inner ℝ α ξ = β} = ∅ ∧
      {ξ : Matrix.SymmFrobenius (Fin 3) | ξ ∈ K₂ ∧ inner ℝ α ξ = β} = ∅ ∧
      ¬ (∃ C : PointedCone ℝ (Matrix.SymmFrobenius (Fin 3)),
          (C : Set (Matrix.SymmFrobenius (Fin 3))) = {ξ | ξ ∈ K₁ ∧ inner ℝ α ξ = β}) ∧
      ¬ (∃ C : PointedCone ℝ (Matrix.SymmFrobenius (Fin 3)),
          (C : Set (Matrix.SymmFrobenius (Fin 3))) = {ξ | ξ ∈ K₂ ∧ inner ℝ α ξ = β}) := by
  intro c₀ K₁ K₂ α β
  have hS : (ballConstraintSet ![c₀, c₀] ![1, 1]).Nonempty :=
    ⟨0, fun i ↦ by fin_cases i <;> simp [c₀]⟩
  let u : EuclideanSpace ℝ (Fin 3) := liftVec c₀ 1 1
  have hu_ne : u ≠ 0 := fun h0 ↦ by
    have h1 := congrArg liftHomog h0
    simp [u] at h1
  have hZu_ne : Matrix.SymmFrobenius.outerSelf u ≠ 0 :=
    Matrix.SymmFrobenius.outerSelf_eq_zero_iff.not.mpr hu_ne
  have hinner_u : inner ℝ (burerBallVecSingle c₀ 1) u = 0 := by
    simp [u, c₀, inner_burerBallVecSingle_liftVec]
  have hdu : (burerBallVecSingle c₀ 1).ofLp ⬝ᵥ
      ((Matrix.SymmFrobenius.outerSelf u).toMatrix *ᵥ (burerBallVecSingle c₀ 1).ofLp) = 0 := by
    rw [outerSelf_mulVec, real_inner_comm (burerBallVecSingle c₀ 1) u, hinner_u, zero_smul,
      dotProduct_zero]
  have hAct_u : burerAct 1 (burerBallVecSingle c₀ 1) (Matrix.SymmFrobenius.outerSelf u) = 0 := by
    rw [burerAct_outerSelf, real_inner_comm (burerBallVecSingle c₀ 1) u, hinner_u, zero_smul]
  have hQ_u : 0 ≤ inner ℝ (burerQ 1) (Matrix.SymmFrobenius.outerSelf u) := by
    simp [u, c₀]
  have hu_K₁ : Matrix.SymmFrobenius.outerSelf u ∈ K₁ :=
    mem_burerSingleCone_iff.mpr ⟨Matrix.SymmFrobenius.posSemidef_toMatrix_outerSelf u, hQ_u,
      hAct_u.symm ▸ (lorentzConeLast 1).zero_mem⟩
  have hu_K₂ : Matrix.SymmFrobenius.outerSelf u ∈ K₂ :=
    mem_burerExactConeTwo_iff.mpr ⟨Matrix.SymmFrobenius.posSemidef_toMatrix_outerSelf u, hQ_u,
      hAct_u.symm ▸ (lorentzConeLast 1).zero_mem,
      hAct_u.symm ▸ (lorentzConeLast 1).zero_mem, hdu⟩
  have hvalid₁ : ∀ ξ ∈ K₁, inner ℝ α ξ ≤ β := fun ξ _ ↦ by simp [α, β]
  have hvalid₂ : ∀ ξ ∈ K₂, inner ℝ α ξ ≤ β := fun ξ _ ↦ by simp [α, β]
  have hemp₁ : {ξ : Matrix.SymmFrobenius (Fin 3) | ξ ∈ K₁ ∧ inner ℝ α ξ = β} = ∅ :=
    ProperCone.hyperplaneSlice_eq_empty_of_pos hvalid₁ zero_lt_one
  have hemp₂ : {ξ : Matrix.SymmFrobenius (Fin 3) | ξ ∈ K₂ ∧ inner ℝ α ξ = β} = ∅ :=
    ProperCone.hyperplaneSlice_eq_empty_of_pos hvalid₂ zero_lt_one
  have hK₁_ne : (K₁ : Set (Matrix.SymmFrobenius (Fin 3))) ≠ {0} := fun h0 ↦ by
    have hm : Matrix.SymmFrobenius.outerSelf u ∈ ({0} : Set _) := by rw [← h0]; exact hu_K₁
    exact hZu_ne hm
  have hK₂_ne : (K₂ : Set (Matrix.SymmFrobenius (Fin 3))) ≠ {0} := fun h0 ↦ by
    have hm : Matrix.SymmFrobenius.outerSelf u ∈ ({0} : Set _) := by rw [← h0]; exact hu_K₂
    exact hZu_ne hm
  refine ⟨hS, isRankOneGenerated_burerSingleCone _, isRankOneGenerated_burerExactConeTwo c₀ 1 c₀ 1,
    hK₁_ne, hK₂_ne, zero_lt_one, hvalid₁, hvalid₂, hemp₁, hemp₂, ?_, ?_⟩
  · rintro ⟨C, hC⟩
    have hmem : (0 : Matrix.SymmFrobenius (Fin 3)) ∈ (∅ : Set (Matrix.SymmFrobenius (Fin 3))) := by
      rw [← hemp₁, ← hC]; exact C.zero_mem
    exact hmem
  · rintro ⟨C, hC⟩
    have hmem : (0 : Matrix.SymmFrobenius (Fin 3)) ∈ (∅ : Set (Matrix.SymmFrobenius (Fin 3))) := by
      rw [← hemp₂, ← hC]; exact C.zero_mem
    exact hmem

end RankOneGeneratedBurerCones

/-! ### 3. Decomposition of Non-Rank-One Extreme Rays of `burerConeTwo` -/

section NonRankOneExtremeRays

variable {n : ℕ}

private lemma dotProduct_pos_of_non_rank_one_extreme_ray
    {c₁ : EuclideanSpace ℝ (Fin n)} {r₁ : ℝ} {c₂ : EuclideanSpace ℝ (Fin n)} {r₂ : ℝ}
    {Z : Matrix.SymmFrobenius (Fin (n + 2))}
    (hZ : (burerConeTwo c₁ r₁ c₂ r₂).IsExtremeRay Z) (hrank : 1 < Z.toMatrix.rank) :
    0 < (burerBallVecSingle c₁ r₁).ofLp ⬝ᵥ
      (Z.toMatrix *ᵥ (burerBallVecSingle c₂ r₂).ofLp) := by
  obtain ⟨hZ_psd, hZ_Q, hZ_L1, hZ_L2, hZ_d12⟩ := mem_burerConeTwo_iff.mp hZ.mem
  refine hZ_d12.lt_of_ne' fun h0 ↦ ?_
  let F := (burerExactConeTwo c₁ r₁ c₂ r₂).hyperplaneFace (-burerQ n)
  have hF_rog : F.IsRankOneGenerated :=
    isRankOneGenerated_hyperplaneFace_of_le_zero
      (isRankOneGenerated_burerExactConeTwo c₁ r₁ c₂ r₂) fun Y hY ↦ by
        rw [inner_neg_left, neg_nonpos]
        exact (mem_burerExactConeTwo_iff.mp hY).2.1
  have hZ_F : Z ∈ F := by
    refine ProperCone.mem_hyperplaneFace_iff.mpr
      ⟨mem_burerExactConeTwo_iff.mpr ⟨hZ_psd, hZ_Q.ge, hZ_L1, hZ_L2, h0⟩, ?_⟩
    rw [inner_neg_left, hZ_Q, neg_zero]
  have hle : F ≤ burerConeTwo c₁ r₁ c₂ r₂ := fun Y hY ↦ by
    obtain ⟨hY_ex, hY_Q0⟩ := ProperCone.mem_hyperplaneFace_iff.mp hY
    obtain ⟨hp, -, hl1, hl2, hd⟩ := mem_burerExactConeTwo_iff.mp hY_ex
    rw [inner_neg_left, neg_eq_zero] at hY_Q0
    exact mem_burerConeTwo_iff.mpr ⟨hp, hY_Q0, hl1, hl2, hd.ge⟩
  have hrk1 := (ProperCone.isRankOneGenerated_iff.mp hF_rog).2 Z (hZ.mono hle hZ_F)
  omega

private lemma burerAct_mem_frontier_of_non_rank_one_extreme_ray
    {c₁ : EuclideanSpace ℝ (Fin n)} {r₁ : ℝ} {c₂ : EuclideanSpace ℝ (Fin n)} {r₂ : ℝ}
    {Z : Matrix.SymmFrobenius (Fin (n + 2))}
    (hZ : (burerConeTwo c₁ r₁ c₂ r₂).IsExtremeRay Z) (hrank : 1 < Z.toMatrix.rank) :
    burerAct n (burerBallVecSingle c₁ r₁) Z ∈
      frontier (lorentzConeLast n : Set (EuclideanSpace ℝ (Fin (n + 2)))) := by
  let d₁ := burerBallVecSingle c₁ r₁
  let d₂ := burerBallVecSingle c₂ r₂
  have hd12_pos : 0 < d₁.ofLp ⬝ᵥ (Z.toMatrix *ᵥ d₂.ofLp) :=
    dotProduct_pos_of_non_rank_one_extreme_ray hZ hrank
  obtain ⟨hZ_psd, hZ_Q, hZ_L1, hZ_L2, -⟩ := mem_burerConeTwo_iff.mp hZ.mem
  by_contra hnot_fr
  have hint : burerAct n d₁ Z ∈
      interior (lorentzConeLast n : Set (EuclideanSpace ℝ (Fin (n + 2)))) :=
    mem_interior_lorentzConeLast_of_not_mem_frontier hZ_L1 hnot_fr
  let F₂ := (burerSingleCone d₂).hyperplaneFace (-burerQ n)
  have hF₂_rog : F₂.IsRankOneGenerated :=
    isRankOneGenerated_hyperplaneFace_of_le_zero (isRankOneGenerated_burerSingleCone d₂)
      fun Y hY ↦ by
        rw [inner_neg_left, neg_nonpos]
        exact (mem_burerSingleCone_iff.mp hY).2.1
  have hsal_F₂ : F₂.IsSalient :=
    (ProperCone.isSalient_psdCone (Fin (n + 2))).anti
      (ProperCone.isRankOneGenerated_iff.mp hF₂_rog).1
  let U : Set (Matrix.SymmFrobenius (Fin (n + 2))) :=
    (burerAct n d₁) ⁻¹' interior (lorentzConeLast n : Set (EuclideanSpace ℝ (Fin (n + 2)))) ∩
      {X | 0 < inner ℝ (symmOuter d₁ d₂) X}
  have hU_open : IsOpen U :=
    (isOpen_interior.preimage (burerAct n d₁).continuous).inter
      (isOpen_lt continuous_const (continuous_const.inner continuous_id))
  have hZ_U : Z ∈ U := ⟨hint, by change 0 < inner ℝ (symmOuter d₁ d₂) Z; rwa [inner_symmOuter_left]⟩
  have hsub : (burerConeTwo c₁ r₁ c₂ r₂ : Set (Matrix.SymmFrobenius (Fin (n + 2)))) ⊆ F₂ :=
    fun X hX ↦ by
      obtain ⟨hp, hq, -, hl2, -⟩ := mem_burerConeTwo_iff.mp hX
      refine ProperCone.mem_hyperplaneFace_iff.mpr
        ⟨mem_burerSingleCone_iff.mpr ⟨hp, hq.ge, hl2⟩, ?_⟩
      rw [inner_neg_left, hq, neg_zero]
  have hinter : (F₂ : Set (Matrix.SymmFrobenius (Fin (n + 2)))) ∩ U ⊆ burerConeTwo c₁ r₁ c₂ r₂ :=
    fun X ⟨hX_F, hX_int, hX_pos⟩ ↦ by
      obtain ⟨hX_s, hX_Q0⟩ := ProperCone.mem_hyperplaneFace_iff.mp hX_F
      obtain ⟨hp, -, hl2⟩ := mem_burerSingleCone_iff.mp hX_s
      rw [inner_neg_left, neg_eq_zero] at hX_Q0
      change 0 < inner ℝ (symmOuter d₁ d₂) X at hX_pos
      rw [inner_symmOuter_left] at hX_pos
      exact mem_burerConeTwo_iff.mpr ⟨hp, hX_Q0, interior_subset hX_int, hl2, hX_pos.le⟩
  have hrk1 := (ProperCone.isRankOneGenerated_iff.mp hF₂_rog).2 Z
    (hZ.of_nhds_inter_subset hsal_F₂ hsub (hU_open.mem_nhds hZ_U) hinter)
  omega

private lemma rank_add_smul_outerSelf_of_mulVec_eq_zero
    {B : Matrix.SymmFrobenius (Fin (n + 2))} (hB : B.toMatrix.PosSemidef)
    {d w₀ : EuclideanSpace ℝ (Fin (n + 2))} {α₀ : ℝ}
    (hBd : B.toMatrix *ᵥ d.ofLp = 0) (hα₀ : 0 < α₀) (hdw : inner ℝ w₀ d ≠ 0) :
    (α₀ • Matrix.SymmFrobenius.outerSelf w₀ + B).toMatrix.rank = B.toMatrix.rank + 1 := by
  let A : Matrix.SymmFrobenius (Fin (n + 2)) := α₀ • Matrix.SymmFrobenius.outerSelf w₀
  let LB := B.toMatrix.toEuclideanLin
  let LAB := (A + B).toMatrix.toEuclideanLin
  have hA_psd : A.toMatrix.PosSemidef := by
    dsimp [A]; rw [map_smul]
    exact (Matrix.SymmFrobenius.posSemidef_toMatrix_outerSelf w₀).smul hα₀.le
  have hker_iff : ∀ x : EuclideanSpace ℝ (Fin (n + 2)),
      x ∈ LinearMap.ker LAB ↔ x ∈ LinearMap.ker LB ∧ inner ℝ w₀ x = 0 := by
    intro x
    change LAB x = 0 ↔ LB x = 0 ∧ inner ℝ w₀ x = 0
    constructor
    · intro h0
      have hmul0 : (A + B).toMatrix *ᵥ x.ofLp = 0 := congrArg WithLp.ofLp h0
      have hdot0 : x.ofLp ⬝ᵥ ((A + B).toMatrix *ᵥ x.ofLp) = 0 := by rw [hmul0, dotProduct_zero]
      rw [map_add, Matrix.add_mulVec, dotProduct_add] at hdot0
      have hAx_nn : 0 ≤ x.ofLp ⬝ᵥ (A.toMatrix *ᵥ x.ofLp) := by
        simpa only [star_trivial] using hA_psd.dotProduct_mulVec_nonneg x.ofLp
      have hBx_nn : 0 ≤ x.ofLp ⬝ᵥ (B.toMatrix *ᵥ x.ofLp) := by
        simpa only [star_trivial] using hB.dotProduct_mulVec_nonneg x.ofLp
      have hBx0 : B.toMatrix *ᵥ x.ofLp = 0 :=
        psd_mulVec_eq_zero_of_dotProduct_eq_zero hB (by linarith)
      have hAx_dot0 : x.ofLp ⬝ᵥ (A.toMatrix *ᵥ x.ofLp) = 0 := by linarith
      have hw0x : inner ℝ w₀ x = 0 := by
        dsimp [A] at hAx_dot0
        rw [map_smul, Matrix.smul_mulVec, outerSelf_mulVec, dotProduct_smul, dotProduct_smul,
          smul_eq_mul, smul_eq_mul, dotProduct_ofLp_eq_inner, real_inner_comm w₀ x] at hAx_dot0
        rcases mul_eq_zero.mp hAx_dot0 with hα0 | hsq0
        · exact False.elim (hα₀.ne' hα0)
        · exact mul_self_eq_zero.mp hsq0
      exact ⟨(WithLp.ofLp_eq_zero 2).mp hBx0, hw0x⟩
    · rintro ⟨hBx, hw0x⟩
      ext i
      change ((A + B).toMatrix *ᵥ x.ofLp) i = 0
      have hBx' : B.toMatrix *ᵥ x.ofLp = 0 := congrArg WithLp.ofLp hBx
      have hAx' : A.toMatrix *ᵥ x.ofLp = 0 := by
        dsimp [A]
        rw [map_smul, Matrix.smul_mulVec, outerSelf_mulVec, hw0x, zero_smul, smul_zero]
      rw [map_add, Matrix.add_mulVec, hAx', hBx', add_zero, Pi.zero_apply]
  let φ : LinearMap.ker LB →ₗ[ℝ] ℝ := (innerSL ℝ w₀).toLinearMap.comp (LinearMap.ker LB).subtype
  have hd_KB : d ∈ LinearMap.ker LB := (WithLp.ofLp_eq_zero 2).mp hBd
  have hφ_surj : Function.Surjective φ := fun t ↦
    ⟨(t / inner ℝ w₀ d) • ⟨d, hd_KB⟩, by
      change inner ℝ w₀ ((t / inner ℝ w₀ d) • d) = t
      rw [inner_smul_right, div_mul_cancel₀ t hdw]⟩
  have hfin_range_φ : Module.finrank ℝ (LinearMap.range φ) = 1 := by
    rw [LinearMap.range_eq_top.mpr hφ_surj, finrank_top, Module.finrank_self]
  have hmap_ker_φ : Submodule.map (LinearMap.ker LB).subtype (LinearMap.ker φ) =
      LinearMap.ker LAB := by
    ext x
    rw [hker_iff x, Submodule.mem_map]
    exact ⟨fun ⟨⟨y, hyKB⟩, hy0, hyx⟩ ↦ hyx ▸ ⟨hyKB, hy0⟩,
      fun ⟨hxKB, hx0⟩ ↦ ⟨⟨x, hxKB⟩, hx0, rfl⟩⟩
  have hfin_ker_eq : Module.finrank ℝ (LinearMap.ker φ) = Module.finrank ℝ (LinearMap.ker LAB) := by
    rw [← hmap_ker_φ, Submodule.finrank_map_subtype_eq]
  have hnull_φ := LinearMap.finrank_range_add_finrank_ker φ
  have hnull_B := LinearMap.finrank_range_add_finrank_ker LB
  have hnull_AB := LinearMap.finrank_range_add_finrank_ker LAB
  have hrk_B : B.toMatrix.rank = Module.finrank ℝ (LinearMap.range LB) :=
    Matrix.rank_eq_finrank_range_toEuclideanLin B.toMatrix
  have hrk_AB : (α₀ • Matrix.SymmFrobenius.outerSelf w₀ + B).toMatrix.rank =
      Module.finrank ℝ (LinearMap.range LAB) :=
    Matrix.rank_eq_finrank_range_toEuclideanLin (A + B).toMatrix
  omega

private lemma normalize_rank_one_burerSingle
    {c₁ : EuclideanSpace ℝ (Fin n)} {r₁ : ℝ} {v : EuclideanSpace ℝ (Fin (n + 2))} (hv : v ≠ 0)
    (hmem : Matrix.SymmFrobenius.outerSelf v ∈
      (burerSingleCone (burerBallVecSingle c₁ r₁)).hyperplaneFace (-burerQ n)) :
    let y : EuclideanSpace ℝ (Fin n) := (liftHomog v)⁻¹ • liftHead v
    let w : EuclideanSpace ℝ (Fin (n + 2)) := liftVec y (‖y‖ ^ 2) 1
    let β : ℝ := (liftHomog v) ^ 2
    0 < β ∧ Matrix.SymmFrobenius.outerSelf v = β • Matrix.SymmFrobenius.outerSelf w ∧
      0 ≤ inner ℝ (burerBallVecSingle c₁ r₁) w := by
  intro y w β
  let d₁ := burerBallVecSingle c₁ r₁
  have hv_out_ne : Matrix.SymmFrobenius.outerSelf v ≠ 0 :=
    Matrix.SymmFrobenius.outerSelf_eq_zero_iff.not.mpr hv
  obtain ⟨hv_s, hv_Qneg⟩ := ProperCone.mem_hyperplaneFace_iff.mp hmem
  obtain ⟨-, -, hv_L1⟩ := mem_burerSingleCone_iff.mp hv_s
  rw [inner_neg_left, neg_eq_zero] at hv_Qneg
  obtain ⟨hquad, hx₀_ne, -⟩ :=
    rank_one_mem_burerSingleCone_eq_zero (liftVec_eta v).symm hv_out_ne hv_Qneg hv_L1
  have hβ_pos : 0 < β := sq_pos_of_ne_zero hx₀_ne
  have hw_eq : (liftHomog v)⁻¹ • v = w := by
    calc (liftHomog v)⁻¹ • v
      _ = (liftHomog v)⁻¹ • liftVec (liftHead v) (liftQuad v) (liftHomog v) := by
          nth_rw 2 [← liftVec_eta v]
      _ = liftVec ((liftHomog v)⁻¹ • liftHead v) ((liftHomog v)⁻¹ * liftQuad v) 1 := by
          rw [smul_liftVec, inv_mul_cancel₀ hx₀_ne]
      _ = w := by
          dsimp [w, y]
          congr 1
          rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, hquad]
          field_simp [hx₀_ne]
  have hout_eq : Matrix.SymmFrobenius.outerSelf v = β • Matrix.SymmFrobenius.outerSelf w := by
    have hv_rec : v = liftHomog v • w := by rw [← hw_eq, smul_inv_smul₀ hx₀_ne]
    conv_lhs => rw [hv_rec]
    exact Matrix.SymmFrobenius.outerSelf_smul (liftHomog v) w
  have hw_L1 : burerAct n d₁ (Matrix.SymmFrobenius.outerSelf w) ∈ lorentzConeLast n := by
    have hscaled := (lorentzConeLast n).smul_mem hv_L1 (inv_nonneg.mpr hβ_pos.le)
    rwa [← map_smul, hout_eq, inv_smul_smul₀ hβ_pos.ne'] at hscaled
  have hw_Q : inner ℝ (burerQ n) (Matrix.SymmFrobenius.outerSelf w) = 0 := by
    dsimp [w]; rw [inner_burerQ_outerSelf_liftVec]; ring
  have hw_ne : Matrix.SymmFrobenius.outerSelf w ≠ 0 := by
    rw [ne_eq, Matrix.SymmFrobenius.outerSelf_eq_zero_iff]
    intro h0; have h1 := congrArg liftHomog h0; simp [w] at h1
  have hw_d1 := (rank_one_mem_burerSingleCone_eq_zero (rfl : w = liftVec y (‖y‖ ^ 2) 1)
    hw_ne hw_Q hw_L1).2.2 zero_lt_one
  rw [real_inner_comm] at hw_d1
  exact ⟨hβ_pos, hout_eq, hw_d1⟩

private lemma liftVec_one_eq_of_sum_burerP_face {ι : Type*} {S : Finset ι}
    {y : ι → EuclideanSpace ℝ (Fin n)} {c : ι → ℝ} {u : EuclideanSpace ℝ (Fin (n + 2))}
    (hface : (ℝ ∙₊ u).IsFaceOf (lorentzConeLast n).toPointedCone)
    (hc : ∀ k ∈ S, 0 < c k)
    (hsum : u = ∑ k ∈ S, c k • WithLp.toLp 2
      (burerP n *ᵥ (liftVec (y k) (‖y k‖ ^ 2) 1).ofLp))
    {k k₀ : ι} (hk : k ∈ S) (hk₀ : k₀ ∈ S) :
    liftVec (y k) (‖y k‖ ^ 2) 1 = liftVec (y k₀) (‖y k₀‖ ^ 2) 1 := by
  classical
  let w : ι → EuclideanSpace ℝ (Fin (n + 2)) := fun j ↦ liftVec (y j) (‖y j‖ ^ 2) 1
  let Pw : ι → EuclideanSpace ℝ (Fin (n + 2)) := fun j ↦ WithLp.toLp 2 (burerP n *ᵥ (w j).ofLp)
  have hPw_prop : ∀ j, Pw j ∈ lorentzConeLast n ∧ Pw j ≠ 0 := fun j ↦ by
    obtain ⟨hfr_j, hne_j⟩ := burerP_mulVec_mem_frontier_lorentzConeLast_of_pos
      (x := y j) (t := ‖y j‖ ^ 2) (x₀ := 1) (by ring) zero_lt_one
    exact ⟨mem_lorentzConeLast_iff.mpr (mem_frontier_lorentzConeLast_iff.mp hfr_j).le, hne_j⟩
  have hPw_ray : ∀ i ∈ S, Pw i ∈ (ℝ ∙₊ u) := fun i hi ↦ by
    have hci : 0 < c i := hc i hi
    have hleft : c i • Pw i ∈ lorentzConeLast n :=
      (lorentzConeLast n).smul_mem (hPw_prop i).1 hci.le
    have hright : ∑ j ∈ S.erase i, c j • Pw j ∈ lorentzConeLast n :=
      Submodule.sum_mem (lorentzConeLast n).toPointedCone fun j hj ↦
        (lorentzConeLast n).smul_mem (hPw_prop j).1 (hc j (Finset.mem_of_mem_erase hj)).le
    have hadd : c i • Pw i + ∑ j ∈ S.erase i, c j • Pw j = u := by
      rw [Finset.add_sum_erase S (fun j ↦ c j • Pw j) hi, ← hsum]
    have hray : c i • Pw i ∈ (ℝ ∙₊ u) := hface.mem_of_add_mem_left hleft hright
      (hadd.symm ▸ PointedCone.subset_hull (mem_singleton _))
    simpa only [inv_smul_smul₀ hci.ne'] using (ℝ ∙₊ u).smul_mem (inv_nonneg.mpr hci.le) hray
  obtain ⟨μ₁, -, hμ₁⟩ := PointedCone.mem_hull_singleton.mp (hPw_ray k hk)
  obtain ⟨μ₀, -, hμ₀⟩ := PointedCone.mem_hull_singleton.mp (hPw_ray k₀ hk₀)
  have hμ₀_ne : μ₀ ≠ 0 := fun h0 ↦ (hPw_prop k₀).2 (by rw [← hμ₀, h0, zero_smul])
  have hPw_eq : Pw k = (μ₁ / μ₀) • Pw k₀ := calc
    Pw k = μ₁ • u := hμ₁.symm
    _ = (μ₁ / μ₀) • (μ₀ • u) := by rw [smul_smul, div_mul_cancel₀ _ hμ₀_ne]
    _ = (μ₁ / μ₀) • Pw k₀ := by rw [hμ₀]
  have hmul_eq : burerP n *ᵥ (w k).ofLp = burerP n *ᵥ ((μ₁ / μ₀) • w k₀).ofLp := by
    simpa only [Pw, WithLp.ofLp_smul, Matrix.mulVec_smul] using congrArg WithLp.ofLp hPw_eq
  have hw_smul : w k = (μ₁ / μ₀) • w k₀ :=
    (WithLp.ofLp_injective 2) (mulVec_burerP_injective n hmul_eq)
  have hhomog := congrArg liftHomog hw_smul
  simp only [w, liftHomog_smul, liftHomog_liftVec, mul_one] at hhomog
  rwa [← hhomog, one_smul] at hw_smul

private lemma exists_interior_and_boundary_split_burerConeTwo
    {c₁ : EuclideanSpace ℝ (Fin n)} {r₁ : ℝ} {c₂ : EuclideanSpace ℝ (Fin n)} {r₂ : ℝ}
    {Z : Matrix.SymmFrobenius (Fin (n + 2))}
    (hZ : (burerConeTwo c₁ r₁ c₂ r₂).IsExtremeRay Z) (hrank : 1 < Z.toMatrix.rank) :
    ∃ (y₀ : EuclideanSpace ℝ (Fin n)) (α₀ : ℝ) (Z_bd : Matrix.SymmFrobenius (Fin (n + 2))),
      0 < α₀ ∧
      Z = α₀ • Matrix.SymmFrobenius.outerSelf (liftVec y₀ (‖y₀‖ ^ 2) 1) + Z_bd ∧
      Z_bd.toMatrix.PosSemidef ∧
      inner ℝ (burerQ n) Z_bd = 0 ∧
      Z_bd.toMatrix *ᵥ (burerBallVecSingle c₁ r₁).ofLp = 0 ∧
      0 < inner ℝ (burerBallVecSingle c₁ r₁) (liftVec y₀ (‖y₀‖ ^ 2) 1) ∧
      0 < inner ℝ (burerBallVecSingle c₂ r₂) (liftVec y₀ (‖y₀‖ ^ 2) 1) := by
  classical
  let d₁ := burerBallVecSingle c₁ r₁
  let d₂ := burerBallVecSingle c₂ r₂
  have hd12_pos : 0 < d₁.ofLp ⬝ᵥ (Z.toMatrix *ᵥ d₂.ofLp) :=
    dotProduct_pos_of_non_rank_one_extreme_ray hZ hrank
  have hu_fr : burerAct n d₁ Z ∈
      frontier (lorentzConeLast n : Set (EuclideanSpace ℝ (Fin (n + 2)))) :=
    burerAct_mem_frontier_of_non_rank_one_extreme_ray hZ hrank
  have hu_ne : burerAct n d₁ Z ≠ 0 := fun h0 ↦ by
    have hmul0 : burerP n *ᵥ (Z.toMatrix *ᵥ d₁.ofLp) = 0 := by
      simpa only [burerAct_apply, WithLp.ofLp_toLp, WithLp.ofLp_zero] using congrArg WithLp.ofLp h0
    have hZd₁ : Z.toMatrix *ᵥ d₁.ofLp = 0 :=
      mulVec_burerP_injective n (hmul0.trans (Matrix.mulVec_zero (burerP n)).symm)
    rw [dotProduct_mulVec_symm Z d₁ d₂, hZd₁, dotProduct_zero] at hd12_pos
    exact lt_irrefl 0 hd12_pos
  have hface_u : (ℝ ∙₊ burerAct n d₁ Z).IsFaceOf (lorentzConeLast n).toPointedCone :=
    isFaceOf_lorentzConeLast_of_mem_frontier hu_fr hu_ne
  obtain ⟨hZ_psd, hZ_Q, hZ_L1, -, -⟩ := mem_burerConeTwo_iff.mp hZ.mem
  let F₁ := (burerSingleCone d₁).hyperplaneFace (-burerQ n)
  have hF₁_rog : F₁.IsRankOneGenerated :=
    isRankOneGenerated_hyperplaneFace_of_le_zero (isRankOneGenerated_burerSingleCone d₁)
      fun Y hY ↦ by
        rw [inner_neg_left, neg_nonpos]
        exact (mem_burerSingleCone_iff.mp hY).2.1
  have hZ_F₁ : Z ∈ F₁ := by
    refine ProperCone.mem_hyperplaneFace_iff.mpr
      ⟨mem_burerSingleCone_iff.mpr ⟨hZ_psd, hZ_Q.ge, hZ_L1⟩, ?_⟩
    rw [inner_neg_left, hZ_Q, neg_zero]
  obtain ⟨M, v, hv_mem, hv_sum⟩ := hF₁_rog.exists_sum_outerSelf hZ_F₁
  let S_nz : Finset (Fin M) := Finset.univ.filter fun k ↦ v k ≠ 0
  let y : Fin M → EuclideanSpace ℝ (Fin n) := fun k ↦ (liftHomog (v k))⁻¹ • liftHead (v k)
  let w : Fin M → EuclideanSpace ℝ (Fin (n + 2)) := fun k ↦ liftVec (y k) (‖y k‖ ^ 2) 1
  let β : Fin M → ℝ := fun k ↦ (liftHomog (v k)) ^ 2
  have hv_norm : ∀ k ∈ S_nz,
      0 < β k ∧ Matrix.SymmFrobenius.outerSelf (v k) = β k • Matrix.SymmFrobenius.outerSelf (w k) ∧
      0 ≤ inner ℝ d₁ (w k) := fun k hk ↦
    normalize_rank_one_burerSingle (Finset.mem_filter.mp hk).2 (hv_mem k)
  have hZ_S_nz : Z = ∑ k ∈ S_nz, β k • Matrix.SymmFrobenius.outerSelf (w k) := by
    rw [← hv_sum]
    have hsub_sum : ∑ k : Fin M, Matrix.SymmFrobenius.outerSelf (v k) =
        ∑ k ∈ S_nz, Matrix.SymmFrobenius.outerSelf (v k) :=
      (Finset.sum_subset (Finset.subset_univ S_nz) fun k _ hk ↦ by
        have hk0 : v k = 0 := by simpa [S_nz] using hk
        simp [hk0]).symm
    rw [hsub_sum]
    exact Finset.sum_congr rfl fun k hk ↦ (hv_norm k hk).2.1
  let S_pos : Finset (Fin M) := S_nz.filter fun k ↦ 0 < inner ℝ d₁ (w k)
  let S_bd : Finset (Fin M) := S_nz.filter fun k ↦ ¬ 0 < inner ℝ d₁ (w k)
  have hZ_part : Z = (∑ k ∈ S_pos, β k • Matrix.SymmFrobenius.outerSelf (w k)) +
      ∑ k ∈ S_bd, β k • Matrix.SymmFrobenius.outerSelf (w k) := by
    rw [hZ_S_nz, ← Finset.sum_filter_add_sum_filter_not S_nz (fun k ↦ 0 < inner ℝ d₁ (w k))]
  have hbd_zero : ∀ k ∈ S_bd, inner ℝ d₁ (w k) = 0 := fun k hk ↦ by
    obtain ⟨hk_nz, hk_not⟩ := Finset.mem_filter.mp hk
    exact le_antisymm (not_lt.mp hk_not) (hv_norm k hk_nz).2.2
  let Z_bd : Matrix.SymmFrobenius (Fin (n + 2)) :=
    ∑ k ∈ S_bd, β k • Matrix.SymmFrobenius.outerSelf (w k)
  have hZbd_d₁ : Z_bd.toMatrix *ᵥ d₁.ofLp = 0 := by
    dsimp [Z_bd]; rw [map_sum, Matrix.sum_mulVec]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [map_smul, Matrix.smul_mulVec, outerSelf_mulVec, real_inner_comm d₁ (w k), hbd_zero k hk,
      zero_smul, smul_zero]
  have hS_pos_ne : S_pos.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hZ_eq_bd : Z = Z_bd := by rw [hZ_part, hemp, Finset.sum_empty, zero_add]
    rw [hZ_eq_bd, dotProduct_mulVec_symm Z_bd d₁ d₂, hZbd_d₁, dotProduct_zero] at hd12_pos
    exact lt_irrefl 0 hd12_pos
  rcases hS_pos_ne with ⟨k₀, hk₀⟩
  have hu_sum : burerAct n d₁ Z =
      ∑ k ∈ S_pos, (β k * inner ℝ d₁ (w k)) • WithLp.toLp 2 (burerP n *ᵥ (w k).ofLp) := by
    rw [hZ_part, map_add, show burerAct n d₁ Z_bd = 0 by
      rw [burerAct_apply, hZbd_d₁, Matrix.mulVec_zero, WithLp.toLp_zero], add_zero, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, burerAct_outerSelf, real_inner_comm d₁ (w k), smul_smul]
  have hc_pos : ∀ k ∈ S_pos, 0 < β k * inner ℝ d₁ (w k) := fun k hk ↦ by
    obtain ⟨hk_nz, hk_p⟩ := Finset.mem_filter.mp hk
    exact mul_pos (hv_norm k hk_nz).1 hk_p
  have hw_eq_k₀ : ∀ k ∈ S_pos, w k = w k₀ := fun k hk ↦
    liftVec_one_eq_of_sum_burerP_face hface_u hc_pos hu_sum hk hk₀
  let α₀ : ℝ := ∑ k ∈ S_pos, β k
  have hα₀_pos : 0 < α₀ := Finset.sum_pos
    (fun k hk ↦ (hv_norm k (Finset.mem_filter.mp hk).1).1) ⟨k₀, hk₀⟩
  have hsum_pos : ∑ k ∈ S_pos, β k • Matrix.SymmFrobenius.outerSelf (w k) =
      α₀ • Matrix.SymmFrobenius.outerSelf (w k₀) := by
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun k hk ↦ by rw [hw_eq_k₀ k hk]
  have hZ_split : Z = α₀ • Matrix.SymmFrobenius.outerSelf (w k₀) + Z_bd := by
    rw [hZ_part, hsum_pos]
  have hZbd_psd : Z_bd.toMatrix.PosSemidef := by
    rw [← ProperCone.mem_psdCone_iff]
    exact Submodule.sum_mem (ProperCone.psdCone (Fin (n + 2))).toPointedCone fun k hk ↦
      (ProperCone.psdCone (Fin (n + 2))).smul_mem (ProperCone.outerSelf_mem_psdCone (w k))
        (hv_norm k (Finset.mem_filter.mp hk).1).1.le
  have hZbd_Q : inner ℝ (burerQ n) Z_bd = 0 := by
    dsimp [Z_bd]; rw [inner_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [inner_smul_right]; dsimp [w]; rw [inner_burerQ_outerSelf_liftVec]; ring
  have hd₁_w₀ : 0 < inner ℝ d₁ (w k₀) := (Finset.mem_filter.mp hk₀).2
  have hd₂_w₀ : 0 < inner ℝ d₂ (w k₀) := by
    have hd12_calc : d₁.ofLp ⬝ᵥ (Z.toMatrix *ᵥ d₂.ofLp) =
        (α₀ * inner ℝ d₁ (w k₀)) * inner ℝ d₂ (w k₀) := by
      rw [hZ_split, map_add, map_smul, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
        dotProduct_mulVec_symm Z_bd d₁ d₂, hZbd_d₁, dotProduct_zero, add_zero,
        outerSelf_mulVec, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        real_inner_comm d₂ (w k₀), dotProduct_ofLp_eq_inner]
      ring
    rw [hd12_calc] at hd12_pos
    exact pos_of_mul_pos_right hd12_pos (mul_pos hα₀_pos hd₁_w₀).le
  exact ⟨y k₀, α₀, Z_bd, hα₀_pos, hZ_split, hZbd_psd, hZbd_Q, hZbd_d₁, hd₁_w₀, hd₂_w₀⟩

private lemma exists_fin_rank_boundary_sum_burerSingle
    {c₁ : EuclideanSpace ℝ (Fin n)} {r₁ : ℝ} {Z_bd : Matrix.SymmFrobenius (Fin (n + 2))}
    (hpsd : Z_bd.toMatrix.PosSemidef) (hQ : inner ℝ (burerQ n) Z_bd = 0)
    (hd₁ : Z_bd.toMatrix *ᵥ (burerBallVecSingle c₁ r₁).ofLp = 0) :
    ∃ (x' : Fin Z_bd.toMatrix.rank → EuclideanSpace ℝ (Fin n))
      (α' : Fin Z_bd.toMatrix.rank → ℝ),
      (∀ j, 0 < α' j) ∧
      (∀ j, inner ℝ (burerBallVecSingle c₁ r₁) (liftVec (x' j) (‖x' j‖ ^ 2) 1) = 0) ∧
      Z_bd = ∑ j, α' j • Matrix.SymmFrobenius.outerSelf (liftVec (x' j) (‖x' j‖ ^ 2) 1) := by
  let d₁ := burerBallVecSingle c₁ r₁
  obtain ⟨u, hu_ne, hu_Q, hu_sum⟩ :=
    Matrix.SymmFrobenius.exists_fin_rank_sum_outerSelf_inner_eq_zero
      (burerQ n) Z_bd (ProperCone.mem_psdCone_iff.mpr hpsd) hQ
  have hu_d₁ : ∀ j, inner ℝ d₁ (u j) = 0 := by
    have hsum0 : ∑ j : Fin Z_bd.toMatrix.rank, (inner ℝ d₁ (u j)) ^ 2 = 0 := by
      have h0 : inner ℝ (Matrix.SymmFrobenius.outerSelf d₁) Z_bd = 0 := by
        rw [Matrix.SymmFrobenius.inner_outerSelf_left, hd₁, dotProduct_zero]
      rw [hu_sum, inner_sum] at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.SymmFrobenius.inner_outerSelf_left, outerSelf_mulVec, dotProduct_smul,
        smul_eq_mul, real_inner_comm d₁ (u j), dotProduct_ofLp_eq_inner, sq]
    intro j
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg _).mp hsum0 j
      (Finset.mem_univ j))
  have hs_ne : ∀ j, liftHomog (u j) ≠ 0 := fun j hs0 ↦ by
    have hQj := hu_Q j
    conv at hQj => rw [← liftVec_eta (u j), inner_burerQ_outerSelf_liftVec]
    rw [hs0, mul_zero, zero_sub] at hQj
    have hhead0 : liftHead (u j) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
    have hd1j := hu_d₁ j
    conv at hd1j =>
      rw [← liftVec_eta (u j), hhead0, hs0, inner_burerBallVecSingle_liftVec]
    simp only [inner_zero_right, mul_zero, zero_sub, add_zero, neg_eq_zero] at hd1j
    apply hu_ne j
    rw [← liftVec_eta (u j), hhead0, hd1j, hs0, liftVec_zero]
  let x' : Fin Z_bd.toMatrix.rank → EuclideanSpace ℝ (Fin n) :=
    fun j ↦ (liftHomog (u j))⁻¹ • liftHead (u j)
  let α' : Fin Z_bd.toMatrix.rank → ℝ := fun j ↦ (liftHomog (u j)) ^ 2
  have hu_eq : ∀ j, u j = liftHomog (u j) • liftVec (x' j) (‖x' j‖ ^ 2) 1 := fun j ↦ by
    have hQj := hu_Q j
    conv at hQj => rw [← liftVec_eta (u j), inner_burerQ_outerSelf_liftVec]
    have hquad : liftQuad (u j) * liftHomog (u j) = ‖liftHead (u j)‖ ^ 2 := by linarith
    conv_lhs => rw [← liftVec_eta (u j)]
    rw [smul_liftVec, mul_one]
    dsimp [x']
    rw [smul_inv_smul₀ (hs_ne j)]
    congr 1
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, ← hquad]
    field_simp [hs_ne j]
  refine ⟨x', α', fun j ↦ sq_pos_of_ne_zero (hs_ne j), fun j ↦ ?_,
    hu_sum.trans (Finset.sum_congr rfl fun j _ ↦ ?_)⟩
  · have hd1j := hu_d₁ j
    rw [hu_eq j, inner_smul_right, mul_eq_zero] at hd1j
    exact hd1j.resolve_left (hs_ne j)
  · conv_lhs => rw [hu_eq j]
    exact Matrix.SymmFrobenius.outerSelf_smul (liftHomog (u j)) _

/-- Structure of non-rank-one extreme rays of Burer's two-ball cone `burerConeTwo c₁ r₁ c₂ r₂`:
under `(ballConstraintSet ![c₁, c₂] ![r₁, r₂]).Nonempty`, every extreme ray `Z` of
`burerConeTwo c₁ r₁ c₂ r₂` with `1 < Z.toMatrix.rank` decomposes into `Z.toMatrix.rank` strictly
positive lifted rank-one terms `α i • outerSelf (liftVec (x i) (‖x i‖ ^ 2) 1)` such that `x 0` lies
in the open interior of both balls (`‖x 0 - c₁‖ < r₁` and `‖x 0 - c₂‖ < r₂`), every remaining point
`x i` (`0 < i.val`) lies on the boundary sphere `‖x i - c₁‖ = r₁` of the first ball, and
`burerAct n (burerBallVecSingle c₂ r₂) Z` lies on `frontier (lorentzConeLast n)`. -/
theorem non_rank_one_extreme_ray_burerConeTwo
    {c₁ : EuclideanSpace ℝ (Fin n)} {r₁ : ℝ} {c₂ : EuclideanSpace ℝ (Fin n)} {r₂ : ℝ}
    (hS : (ballConstraintSet ![c₁, c₂] ![r₁, r₂]).Nonempty)
    {Z : Matrix.SymmFrobenius (Fin (n + 2))}
    (hZ : (burerConeTwo c₁ r₁ c₂ r₂).IsExtremeRay Z) (hrank : 1 < Z.toMatrix.rank) :
    ∃ (x : Fin Z.toMatrix.rank → EuclideanSpace ℝ (Fin n)) (α : Fin Z.toMatrix.rank → ℝ),
      (∀ i, 0 < α i) ∧
      Z = ∑ i, α i • Matrix.SymmFrobenius.outerSelf (liftVec (x i) (‖x i‖ ^ 2) 1) ∧
      ‖x ⟨0, by omega⟩ - c₁‖ < r₁ ∧
      ‖x ⟨0, by omega⟩ - c₂‖ < r₂ ∧
      (∀ i : Fin Z.toMatrix.rank, 0 < i.val → ‖x i - c₁‖ = r₁) ∧
      burerAct n (burerBallVecSingle c₂ r₂) Z ∈
        frontier (lorentzConeLast n : Set (EuclideanSpace ℝ (Fin (n + 2)))) := by
  have hr₁ : 0 ≤ r₁ := by simpa using radius_nonneg_of_nonempty hS 0
  have hr₂ : 0 ≤ r₂ := by simpa using radius_nonneg_of_nonempty hS 1
  have hfr₂ : burerAct n (burerBallVecSingle c₂ r₂) Z ∈
      frontier (lorentzConeLast n : Set (EuclideanSpace ℝ (Fin (n + 2)))) :=
    burerAct_mem_frontier_of_non_rank_one_extreme_ray (burerConeTwo_symm c₁ r₁ c₂ r₂ ▸ hZ) hrank
  obtain ⟨y₀, α₀, Z_bd, hα₀_pos, hZ_split, hZbd_psd, hZbd_Q, hZbd_d₁, hd₁_y₀, hd₂_y₀⟩ :=
    exists_interior_and_boundary_split_burerConeTwo hZ hrank
  have hdw₀_ne :
      inner ℝ (liftVec y₀ (‖y₀‖ ^ 2) 1) (burerBallVecSingle c₁ r₁) ≠ 0 := by
    rw [real_inner_comm]; exact hd₁_y₀.ne'
  have hrk_eq : Z.toMatrix.rank = Z_bd.toMatrix.rank + 1 := by
    rw [hZ_split]
    exact rank_add_smul_outerSelf_of_mulVec_eq_zero hZbd_psd hZbd_d₁ hα₀_pos hdw₀_ne
  obtain ⟨x', α', hα'_pos, hx'_d₁, hZbd_sum⟩ :=
    exists_fin_rank_boundary_sum_burerSingle hZbd_psd hZbd_Q hZbd_d₁
  let e : Fin Z.toMatrix.rank ≃ Fin (Z_bd.toMatrix.rank + 1) := (Fin.castOrderIso hrk_eq).toEquiv
  let xPre : Fin (Z_bd.toMatrix.rank + 1) → EuclideanSpace ℝ (Fin n) :=
    Fin.cons (α := fun _ ↦ EuclideanSpace ℝ (Fin n)) y₀ x'
  let αPre : Fin (Z_bd.toMatrix.rank + 1) → ℝ :=
    Fin.cons (α := fun _ ↦ ℝ) α₀ α'
  let x : Fin Z.toMatrix.rank → EuclideanSpace ℝ (Fin n) := fun i ↦ xPre (e i)
  let α : Fin Z.toMatrix.rank → ℝ := fun i ↦ αPre (e i)
  have he_zero : e ⟨0, by omega⟩ = 0 := rfl
  have hy₀_r₁ : ‖y₀ - c₁‖ < r₁ := by
    rw [inner_burerBallVecSingle_liftVec_one, sub_pos] at hd₁_y₀
    exact (sq_lt_sq₀ (norm_nonneg _) hr₁).mp hd₁_y₀
  have hy₀_r₂ : ‖y₀ - c₂‖ < r₂ := by
    rw [inner_burerBallVecSingle_liftVec_one, sub_pos] at hd₂_y₀
    exact (sq_lt_sq₀ (norm_nonneg _) hr₂).mp hd₂_y₀
  refine ⟨x, α, fun i ↦ ?_, ?_, ?_, ?_, ?_, hfr₂⟩
  · change 0 < αPre (e i)
    exact Fin.cases hα₀_pos hα'_pos (e i)
  · have hsum_e :
        ∑ i : Fin Z.toMatrix.rank,
            α i • Matrix.SymmFrobenius.outerSelf (liftVec (x i) (‖x i‖ ^ 2) 1) =
          ∑ k : Fin (Z_bd.toMatrix.rank + 1),
            αPre k • Matrix.SymmFrobenius.outerSelf (liftVec (xPre k) (‖xPre k‖ ^ 2) 1) :=
      Equiv.sum_comp e fun k ↦
        αPre k • Matrix.SymmFrobenius.outerSelf (liftVec (xPre k) (‖xPre k‖ ^ 2) 1)
    rw [hsum_e, Fin.sum_univ_succ]
    simp only [xPre, αPre, Fin.cons_zero, Fin.cons_succ, ← hZbd_sum, hZ_split]
  · change ‖xPre (e ⟨0, by omega⟩) - c₁‖ < r₁
    rw [he_zero]
    exact hy₀_r₁
  · change ‖xPre (e ⟨0, by omega⟩) - c₂‖ < r₂
    rw [he_zero]
    exact hy₀_r₂
  · intro i hi
    have hei_pos : 0 < (e i).val := hi
    change ‖xPre (e i) - c₁‖ = r₁
    revert hei_pos
    refine Fin.cases (fun h0 ↦ absurd h0 (lt_irrefl 0)) (fun j _ ↦ ?_) (e i)
    simp only [xPre, Fin.cons_succ]
    have hxj := hx'_d₁ j
    rw [inner_burerBallVecSingle_liftVec_one, sub_eq_zero] at hxj
    exact (sq_eq_sq₀ (norm_nonneg _) hr₁).mp hxj.symm

end NonRankOneExtremeRays

/-! ### 4. Explicit Rational Rank-3 Extreme-Ray Witness on `Fin 3` (`n = 1`) -/

section RankThreeWitness

/-- Explicit rational rank-`3` symmetric matrix in `Matrix.SymmFrobenius (Fin 3)` forming a
non-rank-one extreme-ray generator of `burerConeTwo 0 1 (WithLp.toLp 2 ![1]) 1` on `n = 1`:
`1 • outerSelf (liftVec ![1/2] (1/4) 1) + (1/73) • outerSelf (liftVec ![-1] 1 1) +
3 • outerSelf (liftVec ![1] 1 1)`. -/
@[nolint defsWithUnderscore]
noncomputable def rankThreeWitnessZ : Matrix.SymmFrobenius (Fin 3) :=
  (1 : ℝ) • Matrix.SymmFrobenius.outerSelf (liftVec (WithLp.toLp 2 ![(1 / 2 : ℝ)]) (1 / 4) 1) +
    (1 / 73 : ℝ) • Matrix.SymmFrobenius.outerSelf (liftVec (WithLp.toLp 2 ![(-1 : ℝ)]) 1 1) +
    (3 : ℝ) • Matrix.SymmFrobenius.outerSelf (liftVec (WithLp.toLp 2 ![(1 : ℝ)]) 1 1)

lemma rankThreeWitnessZ_def :
    rankThreeWitnessZ =
      (1 : ℝ) • Matrix.SymmFrobenius.outerSelf (liftVec (WithLp.toLp 2 ![(1 / 2 : ℝ)]) (1 / 4) 1) +
        (1 / 73 : ℝ) • Matrix.SymmFrobenius.outerSelf (liftVec (WithLp.toLp 2 ![(-1 : ℝ)]) 1 1) +
        (3 : ℝ) • Matrix.SymmFrobenius.outerSelf (liftVec (WithLp.toLp 2 ![(1 : ℝ)]) 1 1) := by
  rfl

/-- Normalized rational rank-`3` extreme-ray witness `(73 / 293 : ℝ) • rankThreeWitnessZ` whose
bottom-right homogenizing entry `(Fin.natAdd 1 (1 : Fin 2), Fin.natAdd 1 (1 : Fin 2))` equals
`1`. -/
@[nolint defsWithUnderscore]
noncomputable def rankThreeWitnessNormalizedZ : Matrix.SymmFrobenius (Fin 3) :=
  (73 / 293 : ℝ) • rankThreeWitnessZ

lemma rankThreeWitnessNormalizedZ_def :
    rankThreeWitnessNormalizedZ = (73 / 293 : ℝ) • rankThreeWitnessZ := by rfl

/-- Nonemptiness of the `n = 1` two-ball feasible region
`ballConstraintSet ![0, WithLp.toLp 2 ![1]] ![1, 1]`, witnessed by `1 / 2`. -/
theorem nonempty_ballConstraintSet_rankThreeWitness :
    (ballConstraintSet
      ![(0 : EuclideanSpace ℝ (Fin 1)), WithLp.toLp 2 ![(1 : ℝ)]] ![1, 1]).Nonempty := by
  refine ⟨WithLp.toLp 2 ![(1 / 2 : ℝ)], fun i ↦ ?_⟩
  fin_cases i
  · have hsq : ‖WithLp.toLp 2 ![(1 / 2 : ℝ)] - (0 : EuclideanSpace ℝ (Fin 1))‖ ^ 2 ≤ 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      norm_num
    exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  · have hsq : ‖WithLp.toLp 2 ![(1 / 2 : ℝ)] - WithLp.toLp 2 ![(1 : ℝ)]‖ ^ 2 ≤ 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      simp only [PiLp.sub_apply, Matrix.cons_val_zero, Real.norm_eq_abs, sq_abs]
      norm_num
    exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp hsq

private lemma liftVec_one_ofLp (a b c : ℝ) :
    (liftVec (WithLp.toLp 2 ![a]) b c).ofLp = ![a, b, c] := by
  ext i; fin_cases i
  · exact liftVec_castAdd (WithLp.toLp 2 ![a]) b c 0
  · exact liftVec_natAdd_zero (WithLp.toLp 2 ![a]) b c
  · exact liftVec_natAdd_one (WithLp.toLp 2 ![a]) b c

private lemma burerP_one_mulVec_vec3 (a b c : ℝ) :
    burerP 1 *ᵥ ![a, b, c] = ![2 * a, b - c, b + c] := by
  have h := congrArg WithLp.ofLp (burerP_mulVec_liftVec (WithLp.toLp 2 ![a]) b c)
  have h2 : (2 : ℝ) • WithLp.toLp 2 ![a] = WithLp.toLp 2 ![2 * a] := by
    ext k; fin_cases k; simp
  rw [liftVec_one_ofLp, WithLp.ofLp_toLp, h2, liftVec_one_ofLp] at h
  exact h

private lemma toMatrix_rankThreeWitnessZ_entries :
    rankThreeWitnessZ.toMatrix 0 0 = 953 / 292 ∧
      rankThreeWitnessZ.toMatrix 0 1 = 1817 / 584 ∧
      rankThreeWitnessZ.toMatrix 0 2 = 509 / 146 ∧
      rankThreeWitnessZ.toMatrix 1 0 = 1817 / 584 ∧
      rankThreeWitnessZ.toMatrix 1 1 = 3593 / 1168 ∧
      rankThreeWitnessZ.toMatrix 1 2 = 953 / 292 ∧
      rankThreeWitnessZ.toMatrix 2 0 = 509 / 146 ∧
      rankThreeWitnessZ.toMatrix 2 1 = 953 / 292 ∧
      rankThreeWitnessZ.toMatrix 2 2 = 293 / 73 := by
  simp only [rankThreeWitnessZ_def, map_add, map_smul, Matrix.add_apply, Matrix.smul_apply,
    Matrix.SymmFrobenius.toMatrix_outerSelf_apply, smul_eq_mul, liftVec_one_ofLp]
  norm_num

/-- `rankThreeWitnessZ` has full matrix rank `3` in `Matrix (Fin 3) (Fin 3) ℝ`. -/
theorem rank_toMatrix_rankThreeWitnessZ : rankThreeWitnessZ.toMatrix.rank = 3 := by
  obtain ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩ := toMatrix_rankThreeWitnessZ_entries
  have hdet : rankThreeWitnessZ.toMatrix.det ≠ 0 := by
    rw [Matrix.det_fin_three, h00, h01, h02, h10, h11, h12, h20, h21, h22]
    norm_num
  have hunit : IsUnit rankThreeWitnessZ.toMatrix :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  simpa using Matrix.rank_of_isUnit rankThreeWitnessZ.toMatrix hunit

private lemma rankThreeWitness_vectors_and_actions :
    let c₁ : EuclideanSpace ℝ (Fin 1) := 0
    let c₂ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(1 : ℝ)]
    let d₁ : EuclideanSpace ℝ (Fin 3) := burerBallVecSingle c₁ 1
    let d₂ : EuclideanSpace ℝ (Fin 3) := burerBallVecSingle c₂ 1
    d₁.ofLp = ![0, -1, 1] ∧
      d₂.ofLp = ![2, -1, 0] ∧
      burerAct 1 d₁ rankThreeWitnessZ = WithLp.toLp 2 ![3 / 4, -9 / 16, 15 / 16] ∧
      burerAct 1 d₂ rankThreeWitnessZ = WithLp.toLp 2 ![1995 / 292, -9 / 16, 8007 / 1168] ∧
      d₁.ofLp ⬝ᵥ (rankThreeWitnessZ.toMatrix *ᵥ d₂.ofLp) = 9 / 16 := by
  intro c₁ c₂ d₁ d₂
  obtain ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩ := toMatrix_rankThreeWitnessZ_entries
  have hc₁_eq : (2 : ℝ) • c₁ = WithLp.toLp 2 ![(0 : ℝ)] := by ext k; fin_cases k; simp [c₁]
  have hc₂_eq : (2 : ℝ) • c₂ = WithLp.toLp 2 ![(2 : ℝ)] := by ext k; fin_cases k; simp [c₂]
  have hc₂_norm : ‖c₂‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp [c₂]
  have hd₁ : d₁.ofLp = ![0, -1, 1] := by
    change (burerBallVecSingle c₁ 1).ofLp = ![0, -1, 1]
    rw [burerBallVecSingle_def, hc₁_eq, liftVec_one_ofLp]
    simp [c₁]
  have hd₂ : d₂.ofLp = ![2, -1, 0] := by
    change (burerBallVecSingle c₂ 1).ofLp = ![2, -1, 0]
    rw [burerBallVecSingle_def, hc₂_eq, hc₂_norm, liftVec_one_ofLp]
    norm_num
  have hZd₁ : rankThreeWitnessZ.toMatrix *ᵥ d₁.ofLp = ![3 / 8, 3 / 16, 3 / 4] := by
    ext i
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, hd₁, h00, h01, h02, h10, h11, h12, h20, h21, h22,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] <;>
      norm_num
  have hZd₂ : rankThreeWitnessZ.toMatrix *ᵥ d₂.ofLp = ![1995 / 584, 3675 / 1168, 1083 / 292] := by
    ext i
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, hd₂, h00, h01, h02, h10, h11, h12, h20, h21, h22,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] <;>
      norm_num
  have hAct₁ : burerAct 1 d₁ rankThreeWitnessZ = WithLp.toLp 2 ![3 / 4, -9 / 16, 15 / 16] := by
    rw [burerAct_apply, hZd₁, burerP_one_mulVec_vec3]
    congr 1; norm_num
  have hAct₂ : burerAct 1 d₂ rankThreeWitnessZ =
      WithLp.toLp 2 ![1995 / 292, -9 / 16, 8007 / 1168] := by
    rw [burerAct_apply, hZd₂, burerP_one_mulVec_vec3]
    congr 1; norm_num
  have hd12 : d₁.ofLp ⬝ᵥ (rankThreeWitnessZ.toMatrix *ᵥ d₂.ofLp) = 9 / 16 := by
    rw [hZd₂, hd₁, dotProduct, Fin.sum_univ_three]
    norm_num
  exact ⟨hd₁, hd₂, hAct₁, hAct₂, hd12⟩

private lemma vec3_mem_frontier_lorentzConeLast {a b c : ℝ} (hc : 0 < c)
    (hsq : a ^ 2 + b ^ 2 = c ^ 2) :
    WithLp.toLp 2 ![a, b, c] ∈ frontier (lorentzConeLast 1 : Set (EuclideanSpace ℝ (Fin 3))) ∧
      WithLp.toLp 2 ![a, b, c] ≠ 0 := by
  refine ⟨mem_frontier_lorentzConeLast_iff.mpr ?_, fun h0 ↦ hc.ne' ?_⟩
  · have hnorm : ‖lorentzInit (WithLp.toLp 2 ![a, b, c])‖ ^ 2 = c ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [lorentzInit_apply, Fin.castSucc_zero, Matrix.cons_val_zero, Real.norm_eq_abs,
        sq_abs, Fin.castSucc_one, Matrix.cons_val_one, hsq]
    simpa using (sq_eq_sq₀ (norm_nonneg _) hc.le).mp hnorm
  · simpa using congrFun (congrArg WithLp.ofLp h0) 2

/-- `rankThreeWitnessZ` generates an extreme ray of `burerConeTwo 0 1 (WithLp.toLp 2 ![1]) 1`,
witnessing that `burerConeTwo` admits rank-`3` extreme rays even for `n = 1`. -/
theorem isExtremeRay_rankThreeWitnessZ :
    (burerConeTwo (0 : EuclideanSpace ℝ (Fin 1)) 1 (WithLp.toLp 2 ![(1 : ℝ)]) 1).IsExtremeRay
      rankThreeWitnessZ := by
  let c₁ : EuclideanSpace ℝ (Fin 1) := 0
  let c₂ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(1 : ℝ)]
  let d₁ : EuclideanSpace ℝ (Fin 3) := burerBallVecSingle c₁ 1
  let d₂ : EuclideanSpace ℝ (Fin 3) := burerBallVecSingle c₂ 1
  obtain ⟨hd₁, hd₂, hAct₁, hAct₂, hd12⟩ := rankThreeWitness_vectors_and_actions
  obtain ⟨h00, -, -, -, -, h12, -, -, -⟩ := toMatrix_rankThreeWitnessZ_entries
  obtain ⟨hfr₁, hAct₁_ne⟩ : burerAct 1 d₁ rankThreeWitnessZ ∈
      frontier (lorentzConeLast 1 : Set (EuclideanSpace ℝ (Fin 3))) ∧
      burerAct 1 d₁ rankThreeWitnessZ ≠ 0 := by
    rw [hAct₁]; exact vec3_mem_frontier_lorentzConeLast (by norm_num) (by norm_num)
  obtain ⟨hfr₂, hAct₂_ne⟩ : burerAct 1 d₂ rankThreeWitnessZ ∈
      frontier (lorentzConeLast 1 : Set (EuclideanSpace ℝ (Fin 3))) ∧
      burerAct 1 d₂ rankThreeWitnessZ ≠ 0 := by
    rw [hAct₂]; exact vec3_mem_frontier_lorentzConeLast (by norm_num) (by norm_num)
  have hpsd : rankThreeWitnessZ.toMatrix.PosSemidef := by
    rw [← ProperCone.mem_psdCone_iff, rankThreeWitnessZ_def]
    exact (ProperCone.psdCone (Fin 3)).add_mem
      ((ProperCone.psdCone (Fin 3)).add_mem
        ((ProperCone.psdCone (Fin 3)).smul_mem (ProperCone.outerSelf_mem_psdCone _) zero_le_one)
        ((ProperCone.psdCone (Fin 3)).smul_mem (ProperCone.outerSelf_mem_psdCone _)
          (by positivity)))
      ((ProperCone.psdCone (Fin 3)).smul_mem (ProperCone.outerSelf_mem_psdCone _) (by positivity))
  have hQ0 : inner ℝ (burerQ 1) rankThreeWitnessZ = 0 := by
    rw [inner_burerQ_eq, Fin.sum_univ_one]
    change -2 * rankThreeWitnessZ.toMatrix 0 0 + 2 * rankThreeWitnessZ.toMatrix 1 2 = 0
    rw [h00, h12]; norm_num
  have hZ_mem : rankThreeWitnessZ ∈ burerConeTwo c₁ 1 c₂ 1 :=
    mem_burerConeTwo_iff.mpr
      ⟨hpsd, hQ0, mem_lorentzConeLast_iff.mpr (mem_frontier_lorentzConeLast_iff.mp hfr₁).le,
        mem_lorentzConeLast_iff.mpr (mem_frontier_lorentzConeLast_iff.mp hfr₂).le,
        by rw [hd12]; norm_num⟩
  have hZ_ne : rankThreeWitnessZ ≠ 0 := fun h0 ↦ by
    have hrk := rank_toMatrix_rankThreeWitnessZ
    rw [h0, map_zero, Matrix.rank_zero] at hrk
    omega
  have hsal : (burerConeTwo c₁ 1 c₂ 1).IsSalient :=
    (ProperCone.isSalient_psdCone (Fin 3)).anti
      (fun _ hX ↦ ProperCone.mem_psdCone_iff.mpr (mem_burerConeTwo_iff.mp hX).1)
  have hpart : ∀ ⦃U V : Matrix.SymmFrobenius (Fin 3)⦄,
      U ∈ burerConeTwo c₁ 1 c₂ 1 → V ∈ burerConeTwo c₁ 1 c₂ 1 →
      U + V = rankThreeWitnessZ → U ∈ (ℝ ∙₊ rankThreeWitnessZ) := by
    intro U V hU hV hUV
    obtain ⟨-, hUQ, hUL1, hUL2, -⟩ := mem_burerConeTwo_iff.mp hU
    obtain ⟨-, -, hVL1, hVL2, -⟩ := mem_burerConeTwo_iff.mp hV
    have hface₁ := isFaceOf_lorentzConeLast_of_mem_frontier hfr₁ hAct₁_ne
    have hface₂ := isFaceOf_lorentzConeLast_of_mem_frontier hfr₂ hAct₂_ne
    have hU1_ray : burerAct 1 d₁ U ∈ (ℝ ∙₊ burerAct 1 d₁ rankThreeWitnessZ) :=
      hface₁.mem_of_add_mem_left hUL1 hVL1 (by
        rw [← map_add, hUV]; exact PointedCone.subset_hull (mem_singleton _))
    have hU2_ray : burerAct 1 d₂ U ∈ (ℝ ∙₊ burerAct 1 d₂ rankThreeWitnessZ) :=
      hface₂.mem_of_add_mem_left hUL2 hVL2 (by
        rw [← map_add, hUV]; exact PointedCone.subset_hull (mem_singleton _))
    obtain ⟨μ₁, hμ₁_nn, hμ₁⟩ := PointedCone.mem_hull_singleton.mp hU1_ray
    obtain ⟨μ₂, -, hμ₂⟩ := PointedCone.mem_hull_singleton.mp hU2_ray
    have hUd₁ : U.toMatrix *ᵥ d₁.ofLp = (μ₁ • rankThreeWitnessZ).toMatrix *ᵥ d₁.ofLp := by
      apply mulVec_burerP_injective 1
      have h := congrArg WithLp.ofLp hμ₁.symm
      simpa only [burerAct_apply, WithLp.ofLp_smul, map_smul, Matrix.smul_mulVec,
        Matrix.mulVec_smul] using h
    have hUd₂ : U.toMatrix *ᵥ d₂.ofLp = (μ₂ • rankThreeWitnessZ).toMatrix *ᵥ d₂.ofLp := by
      apply mulVec_burerP_injective 1
      have h := congrArg WithLp.ofLp hμ₂.symm
      simpa only [burerAct_apply, WithLp.ofLp_smul, map_smul, Matrix.smul_mulVec,
        Matrix.mulVec_smul] using h
    have hμ_eq : μ₂ = μ₁ := by
      have h1 : d₁.ofLp ⬝ᵥ (U.toMatrix *ᵥ d₂.ofLp) = μ₂ * (9 / 16) := by
        rw [hUd₂, map_smul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hd12]
      have h2 : d₁.ofLp ⬝ᵥ (U.toMatrix *ᵥ d₂.ofLp) = μ₁ * (9 / 16) := by
        rw [dotProduct_mulVec_symm U d₁ d₂, hUd₁, map_smul, Matrix.smul_mulVec, dotProduct_smul,
          smul_eq_mul, dotProduct_mulVec_symm rankThreeWitnessZ d₂ d₁, hd12]
      linarith
    rw [hμ_eq] at hUd₂
    refine PointedCone.mem_hull_singleton.mpr ⟨μ₁, hμ₁_nn, ?_⟩
    let D : Matrix.SymmFrobenius (Fin 3) := U - μ₁ • rankThreeWitnessZ
    suffices hD0 : D = 0 by exact (sub_eq_zero.mp hD0).symm
    have hDd₁ : D.toMatrix *ᵥ ![0, -1, 1] = 0 := by
      rw [← (hd₁ : d₁.ofLp = ![0, -1, 1])]; dsimp [D]
      rw [map_sub, Matrix.sub_mulVec, hUd₁, sub_self]
    have hDd₂ : D.toMatrix *ᵥ ![2, -1, 0] = 0 := by
      rw [← (hd₂ : d₂.ofLp = ![2, -1, 0])]; dsimp [D]
      rw [map_sub, Matrix.sub_mulVec, hUd₂, sub_self]
    have hDQ : -2 * D.toMatrix 0 0 + 2 * D.toMatrix 1 2 = 0 := by
      have hq : inner ℝ (burerQ 1) D = 0 := by
        dsimp [D]; rw [inner_sub_right, inner_smul_right, hUQ, hQ0, mul_zero, sub_zero]
      rw [inner_burerQ_eq, Fin.sum_univ_one] at hq
      exact hq
    have eq10 := congrFun hDd₁ 0
    have eq11 := congrFun hDd₁ 1
    have eq12 := congrFun hDd₁ 2
    have eq20 := congrFun hDd₂ 0
    have eq21 := congrFun hDd₂ 1
    norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at eq10 eq11 eq12 eq20 eq21
    have hs01 : D.toMatrix 1 0 = D.toMatrix 0 1 := D.toMatrix_apply_comm 1 0
    have hs02 : D.toMatrix 2 0 = D.toMatrix 0 2 := D.toMatrix_apply_comm 2 0
    have hs12 : D.toMatrix 2 1 = D.toMatrix 1 2 := D.toMatrix_apply_comm 2 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, map_zero, Matrix.zero_apply] <;>
      linarith
  exact (ProperCone.isExtremeRay_iff_forall_add_eq hsal).mpr
    ⟨hZ_mem, hZ_ne, fun U V hU hV hUV ↦
      ⟨hpart hU hV hUV, hpart hV hU ((add_comm V U).trans hUV)⟩⟩

/-- The normalized witness `rankThreeWitnessNormalizedZ` generates an extreme ray of
`burerConeTwo 0 1 (WithLp.toLp 2 ![1]) 1`. -/
theorem isExtremeRay_rankThreeWitnessNormalizedZ :
    (burerConeTwo (0 : EuclideanSpace ℝ (Fin 1)) 1 (WithLp.toLp 2 ![(1 : ℝ)]) 1).IsExtremeRay
      rankThreeWitnessNormalizedZ := by
  rw [rankThreeWitnessNormalizedZ_def]
  exact isExtremeRay_rankThreeWitnessZ.smul (by positivity)

/-- `rankThreeWitnessNormalizedZ` has full matrix rank `3`. -/
theorem rank_toMatrix_rankThreeWitnessNormalizedZ :
    rankThreeWitnessNormalizedZ.toMatrix.rank = 3 := by
  obtain ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩ := toMatrix_rankThreeWitnessZ_entries
  have hdet : rankThreeWitnessNormalizedZ.toMatrix.det ≠ 0 := by
    rw [rankThreeWitnessNormalizedZ_def, map_smul, Matrix.det_smul, Fintype.card_fin,
      Matrix.det_fin_three, h00, h01, h02, h10, h11, h12, h20, h21, h22]
    norm_num
  have hunit : IsUnit rankThreeWitnessNormalizedZ.toMatrix :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  simpa using Matrix.rank_of_isUnit rankThreeWitnessNormalizedZ.toMatrix hunit

/-- The bottom-right homogenizing entry `(Fin.natAdd 1 (1 : Fin 2), Fin.natAdd 1 (1 : Fin 2))` of
`rankThreeWitnessNormalizedZ` equals `1`, placing `rankThreeWitnessNormalizedZ` in the inhomogeneous
Burer SDP slice `Z_{n+2, n+2} = 1`. -/
theorem toMatrix_rankThreeWitnessNormalizedZ_natAdd_one :
    rankThreeWitnessNormalizedZ.toMatrix (Fin.natAdd 1 (1 : Fin 2))
      (Fin.natAdd 1 (1 : Fin 2)) = 1 := by
  obtain ⟨-, -, -, -, -, -, -, -, h22⟩ := toMatrix_rankThreeWitnessZ_entries
  change ((73 / 293 : ℝ) • rankThreeWitnessZ).toMatrix 2 2 = 1
  rw [map_smul, Matrix.smul_apply, smul_eq_mul, h22]
  norm_num

end RankThreeWitness

end Papers.arxiv_2407_14992
