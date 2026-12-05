module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valery V. Ryzhikov, "Non-recurrence and
   divergent $\bf ({p(n)},{q(n)})$-averages for deterministic automorphisms", arXiv:2410.11787,
   https://arxiv.org/abs/2410.11787. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Spectral.LebesgueDecomposition.Basic
public import PaperLib.Analysis.Spectral.LebesgueDecomposition.Decomposition
public import PaperLib.Dynamics.KoopmanOperator.Basic
public import PaperLib.Dynamics.KoopmanOperator.SpectralMeasure
public import Papers.arxiv_2410_11787.CubicSidonMoments
public import Papers.arxiv_2410_11787.CubicSidonOverlap
public import Papers.arxiv_2410_11787.CubicSidonRankOne
public import Papers.arxiv_2410_11787.RankOne
public import Papers.arxiv_2410_11787.RankOneDynamics
public import Papers.arxiv_2410_11787.SpectralProperties
public import Papers.arxiv_2410_11787.UnitarySpectrum

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Purely Singular Continuous Spectrum of the Cubic $B_3$ Sidon Base Automorphism

Proves that the unitary Koopman operator of `cubicSidonParams.equiv` on `Lp ℂ 2 phaseVol` has
purely singular continuous spectral measure (`continuousSubspace = ⊤`, `singularSubspace = ⊤`, and
`singularContinuousSubspace = ⊤`) by combining weak operator convergence to zero
(`cubicSidon_tendsto_inner_zero`) with Markov and Borel–Cantelli estimates on the Riesz-product
$L^1$ decay bounds (`cubicSidon_riesz_sphere_prod_integral_le`).

## Main declarations

- `Papers.«arxiv-2410.11787».cubicSidonBaseFloorVec`,
  `Papers.«arxiv-2410.11787».cubicSidonBaseFloorVec_ne_zero`: stage-`j` base floor indicator
  vector in `Lp ℂ 2 phaseVol` and its nonvanishing.
- `Papers.«arxiv-2410.11787».cubicSidon_base_continuousSubspace_eq_top`: purely continuous Koopman
  spectrum on `Lp ℂ 2 phaseVol`.
- `Papers.«arxiv-2410.11787».cubicSidon_base_singularSubspace_eq_top`: purely singular Koopman
  spectrum on `Lp ℂ 2 phaseVol`.
- `Papers.«arxiv-2410.11787».cubicSidon_base_singularContinuousSubspace_eq_top`,
  `Papers.«arxiv-2410.11787».cubicSidon_base_floorZero_mem_singularContinuousSubspace`: purely
  singular continuous Koopman spectrum and membership of `cubicSidonBaseFloorVec 0`.

## Source correspondence

Formalizes the purely singular continuous spectrum of the $B_3$ Sidon base automorphism cited in
Section 4 (`main.tex` line 204, citing Ryzhikov, *Mat. Sb.* 215:7 (2024)) of `arXiv:2410.11787`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set TauCeti
open scoped ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2410_11787

/-! ### 1. Base Floor Vectors and Stage Shift Identities -/

section BaseFloorVectors

/-- Stage-`j` base floor indicator vector `1_{floorSetIoi j 0}` in `Lp ℂ 2 phaseVol`. -/
def cubicSidonBaseFloorVec (j : ℕ) : Lp ℂ 2 phaseVol :=
  indicatorConstLp 2 (cubicSidonParams.measurableSet_floorSetIoi j 0)
    (cubicSidonParams.volume_floorSetIoi_ne_top j 0) (1 : ℂ)

/-- Unfolding lemma for `cubicSidonBaseFloorVec`. -/
theorem cubicSidonBaseFloorVec_def :
    cubicSidonBaseFloorVec = fun j : ℕ ↦
      indicatorConstLp 2 (cubicSidonParams.measurableSet_floorSetIoi j 0)
        (cubicSidonParams.volume_floorSetIoi_ne_top j 0) (1 : ℂ) := by
  rfl

/-- Evaluation formula for `cubicSidonBaseFloorVec`. -/
@[simp]
theorem cubicSidonBaseFloorVec_apply (j : ℕ) :
    cubicSidonBaseFloorVec j =
      indicatorConstLp 2 (cubicSidonParams.measurableSet_floorSetIoi j 0)
        (cubicSidonParams.volume_floorSetIoi_ne_top j 0) (1 : ℂ) := by
  rfl

private lemma norm_cubicSidonBaseFloorVec (j : ℕ) :
    ‖cubicSidonBaseFloorVec j‖ = Real.sqrt (cubicSidonParams.floorLen j) := by
  rw [cubicSidonBaseFloorVec_apply, norm_indicatorConstLp (by norm_num) (by norm_num),
    norm_one, one_mul, measureReal_def, cubicSidonParams.volume_floorSetIoi,
    ENNReal.toReal_ofReal (cubicSidonParams.floorLen_pos j).le, ENNReal.toReal_ofNat,
    (Real.sqrt_eq_rpow _).symm]

/-- Each stage-`j` base floor indicator `cubicSidonBaseFloorVec j` is nonzero. -/
theorem cubicSidonBaseFloorVec_ne_zero (j : ℕ) : cubicSidonBaseFloorVec j ≠ 0 := by
  intro h
  have hnorm := norm_cubicSidonBaseFloorVec j
  rw [h, norm_zero] at hnorm
  linarith [Real.sqrt_pos.mpr (cubicSidonParams.floorLen_pos j)]

private def unitStageVec (j : ℕ) : Lp ℂ 2 phaseVol :=
  ((Real.sqrt (cubicSidonParams.floorLen j))⁻¹ : ℂ) • cubicSidonBaseFloorVec j

private lemma norm_unitStageVec (j : ℕ) : ‖unitStageVec j‖ = 1 := by
  rw [unitStageVec, norm_smul, norm_cubicSidonBaseFloorVec, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _),
    inv_mul_cancel₀ (Real.sqrt_pos.mpr (cubicSidonParams.floorLen_pos j)).ne']

private lemma indicatorConstLp_comp_equiv (j : ℕ) {k : ℕ}
    (hk : k + 1 < cubicSidonParams.height j) :
    koopmanL2CLM cubicSidonParams.equiv cubicSidonParams.measurePreserving
        (indicatorConstLp 2 (cubicSidonParams.measurableSet_floorSetIoi j (k + 1))
          (cubicSidonParams.volume_floorSetIoi_ne_top j (k + 1)) (1 : ℂ)) =
      indicatorConstLp 2 (cubicSidonParams.measurableSet_floorSetIoi j k)
        (cubicSidonParams.volume_floorSetIoi_ne_top j k) (1 : ℂ) := by
  let p := cubicSidonParams
  ext1
  have hpre : (p.equiv : PhaseSpace → PhaseSpace) ⁻¹' p.floorSetIoi j (k + 1) =
      p.floorSetIoi j k := by
    simpa using p.preimage_iterate_floorSetIoi j (i := k) (k := 1) hk
  filter_upwards [coeFn_koopmanL2 p.equiv p.measurePreserving _,
    p.measurePreserving.quasiMeasurePreserving.ae_eq_comp
      (indicatorConstLp_coeFn (E := ℂ) (p := 2) (hs := p.measurableSet_floorSetIoi j (k + 1))
        (hμs := p.volume_floorSetIoi_ne_top j (k + 1)) (c := (1 : ℂ))),
    indicatorConstLp_coeFn (E := ℂ) (p := 2) (hs := p.measurableSet_floorSetIoi j k)
      (hμs := p.volume_floorSetIoi_ne_top j k) (c := (1 : ℂ))] with x hx1 hx2 hx3
  simp only [Function.comp_apply] at hx2
  rw [koopmanL2CLM_apply, hx1, Function.comp_apply, hx2, hx3]
  have hmem : p.equiv x ∈ p.floorSetIoi j (k + 1) ↔ x ∈ p.floorSetIoi j k := by
    rw [← Set.mem_preimage, hpre]
  by_cases hx : x ∈ p.floorSetIoi j k
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hmem.mpr hx)]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem fun h ↦ hx (hmem.mp h)]

private lemma pow_indicator_floorSetIoi (j i : ℕ) (hi : i < cubicSidonParams.height j) :
    (koopmanL2CLM cubicSidonParams.equiv cubicSidonParams.measurePreserving ^ i)
        (indicatorConstLp 2 (cubicSidonParams.measurableSet_floorSetIoi j i)
          (cubicSidonParams.volume_floorSetIoi_ne_top j i) (1 : ℂ)) =
      cubicSidonBaseFloorVec j := by
  induction i with
  | zero => simp [cubicSidonBaseFloorVec_apply]
  | succ k ih =>
    rw [pow_succ, mul_apply_eq_comp]
    exact (congrArg (koopmanL2CLM cubicSidonParams.equiv cubicSidonParams.measurePreserving ^ k)
      (indicatorConstLp_comp_equiv j hi)).trans (ih (Nat.lt_of_succ_lt hi))

private lemma floorSetIoi_zero_eq_sum_colStarts (j : ℕ) :
    cubicSidonBaseFloorVec j =
      ∑ c ∈ Finset.range (cubicSidonParams.r j),
        indicatorConstLp 2
          (cubicSidonParams.measurableSet_floorSetIoi (j + 1) (cubicSidonParams.colStart j c))
          (cubicSidonParams.volume_floorSetIoi_ne_top (j + 1) (cubicSidonParams.colStart j c))
          (1 : ℂ) := by
  let p := cubicSidonParams
  have heq : p.floorSetIoi j 0 =
      ⋃ c ∈ Finset.range (p.r j), p.floorSetIoi (j + 1) (p.colStart j c) := by
    simpa using p.floorSetIoi_eq_biUnion_cols j (p.height_pos j)
  have hdisj : (Finset.range (p.r j) : Set ℕ).PairwiseDisjoint
      fun c ↦ p.floorSetIoi (j + 1) (p.colStart j c) := by
    intro c₁ hc₁ c₂ hc₂ hne
    rw [Finset.mem_coe, Finset.mem_range] at hc₁ hc₂
    refine p.pairwiseDisjoint_floorSetIoi (j + 1)
      (Finset.mem_coe.mpr (Finset.mem_range.mpr
        (Nat.lt_of_succ_lt (p.colStart_add_lt_top j ⟨c₁, hc₁⟩ (p.height_pos j)))))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr
        (Nat.lt_of_succ_lt (p.colStart_add_lt_top j ⟨c₂, hc₂⟩ (p.height_pos j)))))
      fun hcol ↦ hne ?_
    rw [p.colStart_def, p.colStart_def] at hcol
    exact (colStartNat_mono_of_pos (p.height_pos j) (p.r j) (p.s j)).injective hcol
  ext1
  have h1 := indicatorConstLp_coeFn (E := ℂ) (p := 2) (hs := p.measurableSet_floorSetIoi j 0)
    (hμs := p.volume_floorSetIoi_ne_top j 0) (c := (1 : ℂ))
  have h2 := Lp.coeFn_finsetSum (Finset.range (p.r j))
    (fun c ↦ indicatorConstLp 2 (p.measurableSet_floorSetIoi (j + 1) (p.colStart j c))
      (p.volume_floorSetIoi_ne_top (j + 1) (p.colStart j c)) (1 : ℂ))
  have h3 : ∀ᵐ x ∂phaseVol, ∀ c ∈ Finset.range (p.r j),
      (indicatorConstLp 2 (p.measurableSet_floorSetIoi (j + 1) (p.colStart j c))
        (p.volume_floorSetIoi_ne_top (j + 1) (p.colStart j c)) (1 : ℂ) : PhaseSpace → ℂ) x =
        (p.floorSetIoi (j + 1) (p.colStart j c)).indicator (fun _ ↦ (1 : ℂ)) x :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr fun c _ ↦ indicatorConstLp_coeFn (E := ℂ)
      (p := 2) (hs := p.measurableSet_floorSetIoi (j + 1) (p.colStart j c))
      (hμs := p.volume_floorSetIoi_ne_top (j + 1) (p.colStart j c)) (c := (1 : ℂ))
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  rw [cubicSidonBaseFloorVec_apply, hx1, hx2, Finset.sum_apply,
    Finset.sum_congr rfl fun c hc ↦ hx3 c hc]
  by_cases hx0 : x ∈ p.floorSetIoi j 0
  · obtain ⟨c₀, hc₀, hxc₀⟩ := Set.mem_iUnion₂.mp (heq ▸ hx0)
    rw [Set.indicator_of_mem hx0, Finset.sum_eq_single c₀ (fun c hc hne ↦
      Set.indicator_of_notMem (Set.disjoint_right.mp (hdisj hc hc₀ hne) hxc₀) _)
      (fun h ↦ absurd hc₀ h), Set.indicator_of_mem hxc₀]
  · exact (Set.indicator_of_notMem hx0 _).trans (Finset.sum_eq_zero fun c hc ↦
      Set.indicator_of_notMem (fun hx' ↦ hx0 (heq ▸ Set.mem_iUnion₂.mpr ⟨c, hc, hx'⟩)) _).symm

end BaseFloorVectors

/-! ### 2. Continuous Spectral Subspace -/

section ContinuousSpectrum

/-- The Koopman operator of `cubicSidonParams.equiv` has purely continuous spectral measure on
`Lp ℂ 2 phaseVol`. -/
theorem cubicSidon_base_continuousSubspace_eq_top :
    ((unitarySpectralPVM
        (koopmanL2CLM cubicSidonParams.equiv cubicSidonParams.measurePreserving)
        (koopmanL2CLM_mem_unitary cubicSidonParams.measurePreserving
          cubicSidonParams.measurePreserving_symm
          (Eventually.of_forall cubicSidonParams.equiv.apply_symm_apply))).map
        circleArg measurable_circleArg).continuousSubspace = ⊤ := by
  let U := koopmanL2CLM cubicSidonParams.equiv cubicSidonParams.measurePreserving
  let hU := koopmanL2CLM_mem_unitary cubicSidonParams.measurePreserving
    cubicSidonParams.measurePreserving_symm
    (Eventually.of_forall cubicSidonParams.equiv.apply_symm_apply)
  let P := unitarySpectralPVM U hU
  let Pa := P.map circleArg measurable_circleArg
  rw [Pa.continuousSubspace_eq_purePointSubspace_orthogonal, Submodule.orthogonal_eq_top_iff,
    Pa.purePointSubspace_eq_topologicalClosure_iSup_range]
  have hsup_bot : (⨆ θ : ℝ, (Pa.proj {θ} (measurableSet_singleton θ)).range) = ⊥ := by
    rw [iSup_eq_bot]; intro θ; rw [eq_bot_iff]; rintro _ ⟨g, rfl⟩
    let w := Pa.proj {θ} (measurableSet_singleton θ) g
    change w ∈ (⊥ : Submodule ℂ (Lp ℂ 2 phaseVol))
    have hdiag_compl : P.diag w (circleArg ⁻¹' {θ})ᶜ = 0 := by
      have hpa : Pa.diag w ({θ} : Set ℝ)ᶜ = 0 := by
        rw [← Pa.proj_apply_eq_self_iff_diag_compl_eq_zero (measurableSet_singleton θ) w]
        exact Pa.proj_apply_proj {θ} (measurableSet_singleton θ) g
      dsimp only [Pa] at hpa
      rwa [ProjValMeasure.map_diag,
        Measure.map_apply measurable_circleArg (measurableSet_singleton θ).compl] at hpa
    let z : Metric.sphere (0 : ℂ) 1 := ⟨Complex.exp (Complex.I * (θ : ℂ)), by
      rw [Metric.mem_sphere, dist_zero_right, mul_comm, Complex.norm_exp_ofReal_mul_I]⟩
    have hUw_eq : U w = (z : ℂ) • w := by
      let f_diff : C(Metric.sphere (0 : ℂ) 1, ℂ) :=
        ⟨fun η ↦ (η : ℂ) - (z : ℂ), continuous_subtype_val.sub continuous_const⟩
      have hU_rep : unitaryCircleRep U hU f_diff =
          U - (z : ℂ) • ContinuousLinearMap.id ℂ (Lp ℂ 2 phaseVol) := by
        have hfd : f_diff =
            (⟨Subtype.val, continuous_subtype_val⟩ : C(Metric.sphere (0 : ℂ) 1, ℂ)) -
              algebraMap ℂ C(Metric.sphere (0 : ℂ) 1, ℂ) (z : ℂ) := rfl
        rw [hfd, map_sub, unitaryCircleRep_id, AlgHomClass.commutes,
          Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.one_def]
      have hnorm_sq : ‖unitaryCircleRep U hU f_diff w‖ ^ 2 = 0 := by
        rw [← unitarySpectralPVM_integral_continuous U hU f_diff, P.norm_sq_integral_apply]
        simp only [BoundedBorelFunction.ofContinuousMap_apply]
        have hae_zero : (fun η : Metric.sphere (0 : ℂ) 1 ↦ ‖f_diff η‖ ^ 2) =ᵐ[P.diag w] 0 := by
          have hae_in : ∀ᵐ η ∂(P.diag w), η ∈ circleArg ⁻¹' ({θ} : Set ℝ) :=
            mem_ae_iff.mpr hdiag_compl
          refine hae_in.mono fun η hη ↦ ?_
          rw [Set.mem_preimage, Set.mem_singleton_iff] at hη
          have hval : (η : ℂ) = (z : ℂ) := by rw [← exp_I_mul_circleArg η, hη]
          change ‖(η : ℂ) - (z : ℂ)‖ ^ 2 = 0; simp [hval]
        rw [integral_congr_ae hae_zero]; exact integral_zero _ _
      have hw_sub : (U - (z : ℂ) • ContinuousLinearMap.id ℂ (Lp ℂ 2 phaseVol)) w = 0 := by
        rw [← hU_rep]; exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq)
      simpa [sub_eq_zero] using hw_sub
    have hUpow_w : ∀ n : ℕ, (U ^ n) w = (z : ℂ) ^ n • w := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hUw_eq, smul_smul, ← pow_succ]
    have hnorm_const : ∀ n : ℕ, ‖⟪(U ^ n) w, w⟫_ℂ‖ = ‖w‖ ^ 2 := fun n ↦ by
      have hz_norm : ‖(z : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp z.2
      rw [hUpow_w n, inner_smul_left, norm_mul, Complex.norm_conj, norm_pow, hz_norm, one_pow,
        one_mul, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
        Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    have hsq0 : ‖w‖ ^ 2 = 0 := tendsto_nhds_unique
      (tendsto_const_nhds.congr fun n ↦ (hnorm_const n).symm)
      (tendsto_zero_iff_norm_tendsto_zero.mp (cubicSidon_tendsto_inner_zero w w))
    rw [Submodule.mem_bot]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  rw [hsup_bot]
  exact (isClosed_singleton (x := (0 : Lp ℂ 2 phaseVol))).submodule_topologicalClosure_eq

end ContinuousSpectrum

/-! ### 3. Riesz-Product Recursion, Borel–Cantelli, and Singular Spectrum -/

section SingularSpectrum

private def sphereExp (θ : ℝ) : Metric.sphere (0 : ℂ) 1 :=
  ⟨Complex.exp (Complex.I * (θ : ℂ)),
    mem_sphere_zero_iff_norm.mpr (Complex.norm_exp_I_mul_ofReal θ)⟩

private lemma sphereExp_circleArg (z : Metric.sphere (0 : ℂ) 1) :
    sphereExp (circleArg z) = z := Subtype.ext (exp_I_mul_circleArg z)

private lemma star_pow_baseFloorVec (j n : ℕ) (hn : n < cubicSidonParams.height j) :
    (star (koopmanL2CLM cubicSidonParams.equiv cubicSidonParams.measurePreserving) ^ n)
        (cubicSidonBaseFloorVec j) =
      indicatorConstLp 2 (cubicSidonParams.measurableSet_floorSetIoi j n)
        (cubicSidonParams.volume_floorSetIoi_ne_top j n) (1 : ℂ) := by
  let U := koopmanL2CLM cubicSidonParams.equiv cubicSidonParams.measurePreserving
  let hU := koopmanL2CLM_mem_unitary cubicSidonParams.measurePreserving
    cubicSidonParams.measurePreserving_symm
    (Eventually.of_forall cubicSidonParams.equiv.apply_symm_apply)
  let x := indicatorConstLp 2 (cubicSidonParams.measurableSet_floorSetIoi j n)
    (cubicSidonParams.volume_floorSetIoi_ne_top j n) (1 : ℂ)
  calc (star U ^ n) (cubicSidonBaseFloorVec j)
      = (star U ^ n) ((U ^ n) x) := by rw [pow_indicator_floorSetIoi j n hn]
    _ = (unitaryZPow U hU (-(n : ℤ)) * unitaryZPow U hU (n : ℤ)) x := by
        rw [unitaryZPow_neg_ofNat, unitaryZPow_ofNat, mul_apply_eq_comp]
    _ = x := by
        rw [← unitaryZPow_add, neg_add_cancel, unitaryZPow_zero, ContinuousLinearMap.id_apply]

private lemma unitaryCircleRep_cubicSidonSpherePoly (i : ℕ) :
    unitaryCircleRep
        (koopmanL2CLM cubicSidonParams.equiv cubicSidonParams.measurePreserving)
        (koopmanL2CLM_mem_unitary cubicSidonParams.measurePreserving
          cubicSidonParams.measurePreserving_symm
          (Eventually.of_forall cubicSidonParams.equiv.apply_symm_apply))
        (cubicSidonSpherePoly i) (unitStageVec (i + 1)) = unitStageVec i := by
  let U := koopmanL2CLM cubicSidonParams.equiv cubicSidonParams.measurePreserving
  let hU := koopmanL2CLM_mem_unitary cubicSidonParams.measurePreserving
    cubicSidonParams.measurePreserving_symm
    (Eventually.of_forall cubicSidonParams.equiv.apply_symm_apply)
  let sMap : C(Metric.sphere (0 : ℂ) 1, ℂ) :=
    ⟨fun z ↦ star (z : ℂ), continuous_star.comp continuous_subtype_val⟩
  let c₀ : ℂ := ((Real.sqrt (cubicSidonParams.r i : ℝ))⁻¹ : ℂ)
  have hpoly : cubicSidonSpherePoly i = algebraMap ℂ C(Metric.sphere (0 : ℂ) 1, ℂ) c₀ *
      ∑ c ∈ Finset.range (cubicSidonParams.r i), sMap ^ (cubicSidonParams.colStart i c) := by
    ext z; simp [c₀, sMap, cubicSidonSpherePoly_apply]
  have hrep : unitaryCircleRep U hU (cubicSidonSpherePoly i) =
      c₀ • ∑ c ∈ Finset.range (cubicSidonParams.r i),
        (star U) ^ (cubicSidonParams.colStart i c) := by
    rw [hpoly, map_mul, AlgHomClass.commutes, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul, map_sum]
    congr 1; exact Finset.sum_congr rfl fun c _ ↦ by rw [map_pow, unitaryCircleRep_star]
  have hr_pos : (0 : ℝ) < (cubicSidonParams.r i : ℝ) := by
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_two (cubicSidonParams.hr i)
  have hsqrt_eq : Real.sqrt (cubicSidonParams.r i : ℝ) *
      Real.sqrt (cubicSidonParams.floorLen (i + 1)) = Real.sqrt (cubicSidonParams.floorLen i) := by
    rw [cubicSidonParams.floorLen_succ i, ← Real.sqrt_mul (Nat.cast_nonneg _),
      mul_div_cancel₀ _ hr_pos.ne']
  rw [hrep, smul_apply, sum_apply]
  dsimp only [unitStageVec]
  simp_rw [map_smul, ← Finset.smul_sum, smul_smul]
  have hsum : ∑ c ∈ Finset.range (cubicSidonParams.r i),
      ((star U) ^ (cubicSidonParams.colStart i c)) (cubicSidonBaseFloorVec (i + 1)) =
      cubicSidonBaseFloorVec i := by
    rw [floorSetIoi_zero_eq_sum_colStarts i]
    exact Finset.sum_congr rfl fun c hc ↦ star_pow_baseFloorVec (i + 1)
      (cubicSidonParams.colStart i c)
      (cubicSidonParams_colStart_lt_height i (Finset.mem_range.mp hc))
  rw [hsum]; congr 1
  have hscalar : (Real.sqrt (cubicSidonParams.r i : ℝ))⁻¹ *
      (Real.sqrt (cubicSidonParams.floorLen (i + 1)))⁻¹ =
      (Real.sqrt (cubicSidonParams.floorLen i))⁻¹ := by rw [← mul_inv, hsqrt_eq]
  dsimp only [c₀]; exact_mod_cast hscalar

private lemma unitaryCircleRep_prod_cubicSidonSpherePoly {m j : ℕ} (hmj : m ≤ j) :
    unitaryCircleRep
        (koopmanL2CLM cubicSidonParams.equiv cubicSidonParams.measurePreserving)
        (koopmanL2CLM_mem_unitary cubicSidonParams.measurePreserving
          cubicSidonParams.measurePreserving_symm
          (Eventually.of_forall cubicSidonParams.equiv.apply_symm_apply))
        (∏ k ∈ Finset.Ico m j, cubicSidonSpherePoly k) (unitStageVec j) = unitStageVec m := by
  induction j, hmj using Nat.le_induction with
  | base => simp
  | succ j hmj ih =>
    rw [Finset.prod_Ico_succ_top hmj, map_mul, mul_apply_eq_comp,
      unitaryCircleRep_cubicSidonSpherePoly j, ih]

private lemma diag_goodSet_le (m k : ℕ) :
    let U := koopmanL2CLM cubicSidonParams.equiv cubicSidonParams.measurePreserving
    let hU := koopmanL2CLM_mem_unitary cubicSidonParams.measurePreserving
      cubicSidonParams.measurePreserving_symm
      (Eventually.of_forall cubicSidonParams.equiv.apply_symm_apply)
    let Pa := (unitarySpectralPVM U hU).map circleArg measurable_circleArg
    let Q := ∏ i ∈ Finset.Ico m (m + 2 * k), cubicSidonSpherePoly i
    let δ : ℝ := (127 / 128 : ℝ) ^ k
    let E : Set ℝ := Set.Ioc (-Real.pi) Real.pi ∩ {θ : ℝ | ‖Q (sphereExp θ)‖ ≤ δ}
    (Pa.diag (unitStageVec m) E).toReal ≤ δ ^ 2 := by
  intro U hU Pa Q δ E
  let P₀ := unitarySpectralPVM U hU
  let j := m + 2 * k
  have hQ_cont : Continuous fun θ : ℝ ↦ ‖Q (sphereExp θ)‖ :=
    (Q.continuous.comp (Continuous.subtype_mk (by fun_prop) _)).norm
  have hEm : MeasurableSet E :=
    measurableSet_Ioc.inter (isClosed_le hQ_cont continuous_const).measurableSet
  let A : Set (Metric.sphere (0 : ℂ) 1) := circleArg ⁻¹' E
  have hAm : MeasurableSet A := measurable_circleArg hEm
  have hdiag_eq : (Pa.diag (unitStageVec m) E).toReal = ‖P₀.proj A hAm (unitStageVec m)‖ ^ 2 := by
    dsimp only [Pa]
    rw [ProjValMeasure.map_diag, Measure.map_apply measurable_circleArg hEm,
      ← P₀.norm_sq_proj_apply A hAm (unitStageVec m)]
  let f : BoundedBorelFunction (Metric.sphere (0 : ℂ) 1) :=
    BoundedBorelFunction.indicator A hAm 1 * BoundedBorelFunction.ofContinuousMap Q
  have hproj_eq : P₀.proj A hAm (unitStageVec m) = P₀.integral f (unitStageVec j) := by
    rw [← unitaryCircleRep_prod_cubicSidonSpherePoly (show m ≤ j by omega)]
    change P₀.proj A hAm (unitaryCircleRep U hU Q (unitStageVec j)) = _
    rw [← P₀.integral_indicator hAm, ← unitarySpectralPVM_integral_continuous U hU Q,
      ← mul_apply_eq_comp, ← map_mul]
  have hpt : ∀ z : Metric.sphere (0 : ℂ) 1, ‖f z‖ ^ 2 ≤ δ ^ 2 := fun z ↦ by
    simp only [f, BoundedBorelFunction.mul_apply, BoundedBorelFunction.indicator_apply,
      BoundedBorelFunction.ofContinuousMap_apply]
    by_cases hz : z ∈ A
    · have hle : ‖Q z‖ ≤ δ := by
        have hmem : ‖Q (sphereExp (circleArg z))‖ ≤ δ := hz.2
        rwa [sphereExp_circleArg] at hmem
      rw [Set.indicator_of_mem hz, BoundedBorelFunction.one_apply, one_mul]
      exact pow_le_pow_left₀ (norm_nonneg _) hle 2
    · rw [Set.indicator_of_notMem hz, zero_mul, norm_zero, zero_pow two_ne_zero]
      exact sq_nonneg δ
  have hint_f : Integrable (fun z ↦ ‖f z‖ ^ 2) (P₀.diag (unitStageVec j)) :=
    Integrable.of_bound (f.measurable.norm.pow_const 2).aestronglyMeasurable (δ ^ 2)
      (Eventually.of_forall fun z ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt z)
  calc (Pa.diag (unitStageVec m) E).toReal
      = ‖P₀.integral f (unitStageVec j)‖ ^ 2 := by rw [hdiag_eq, hproj_eq]
    _ = ∫ z, ‖f z‖ ^ 2 ∂(P₀.diag (unitStageVec j)) := P₀.norm_sq_integral_apply f (unitStageVec j)
    _ ≤ ∫ _, δ ^ 2 ∂(P₀.diag (unitStageVec j)) := integral_mono hint_f (integrable_const _) hpt
    _ = δ ^ 2 := by
        rw [integral_const, smul_eq_mul, P₀.diag_real_univ, norm_unitStageVec j, one_pow, one_mul]

private lemma volume_badSet_le (m k : ℕ) :
    let Q := ∏ i ∈ Finset.Ico m (m + 2 * k), cubicSidonSpherePoly i
    let δ : ℝ := (127 / 128 : ℝ) ^ k
    let E : Set ℝ := Set.Ioc (-Real.pi) Real.pi ∩ {θ : ℝ | ‖Q (sphereExp θ)‖ ≤ δ}
    volume (Set.Ioc (-Real.pi) Real.pi \ E) ≤ ENNReal.ofReal (2 * Real.pi * δ) := by
  intro Q δ E
  let B := Set.Ioc (-Real.pi) Real.pi \ E
  have hQ_cont : Continuous fun θ : ℝ ↦ ‖Q (sphereExp θ)‖ :=
    (Q.continuous.comp (Continuous.subtype_mk (by fun_prop) _)).norm
  have hBm : MeasurableSet B := measurableSet_Ioc.diff
    (measurableSet_Ioc.inter (isClosed_le hQ_cont continuous_const).measurableSet)
  have hB_fin : volume B ≠ ⊤ :=
    ne_top_of_le_ne_top measure_Ioc_lt_top.ne (measure_mono Set.sdiff_subset)
  have h_int_le1 : ∫ _ in B, δ ≤ ∫ θ in B, ‖Q (sphereExp θ)‖ := by
    refine setIntegral_mono_on (integrableOn_const hB_fin)
      ((hQ_cont.integrableOn_Ioc).mono_set Set.sdiff_subset) hBm fun θ hθ ↦ ?_
    by_contra hlt; exact hθ.2 ⟨hθ.1, (not_le.mp hlt).le⟩
  have h_int_le2 : ∫ θ in B, ‖Q (sphereExp θ)‖ ≤
      ∫ θ in Set.Ioc (-Real.pi) Real.pi, ‖Q (sphereExp θ)‖ :=
    setIntegral_mono_set hQ_cont.integrableOn_Ioc
      (Eventually.of_forall fun _ ↦ norm_nonneg _) Set.sdiff_subset.eventuallySubset
  have h_riesz : ∫ θ in Set.Ioc (-Real.pi) Real.pi, ‖Q (sphereExp θ)‖ ≤
      (2 * Real.pi) * δ ^ 2 := by
    have hr := cubicSidon_riesz_sphere_prod_integral_le m (m + 2 * k) (by omega)
    rwa [show m + 2 * k - m = 2 * k by omega, pow_mul'] at hr
  have hreal_le : (volume B).toReal ≤ 2 * Real.pi * δ := by
    refine le_of_mul_le_mul_right ?_ (by positivity : 0 < δ)
    calc (volume B).toReal * δ = ∫ _ in B, δ := by
          rw [setIntegral_const, smul_eq_mul, measureReal_def]
      _ ≤ (2 * Real.pi) * δ ^ 2 := (h_int_le1.trans h_int_le2).trans h_riesz
      _ = (2 * Real.pi * δ) * δ := by ring
  rw [← ENNReal.ofReal_toReal hB_fin]
  exact ENNReal.ofReal_le_ofReal hreal_le

private lemma tendsto_diag_badSet (Pa : ProjValMeasure ℝ (Lp ℂ 2 phaseVol))
    {g : Lp ℂ 2 phaseVol} (hg : g ∈ Pa.absolutelyContinuousSubspace) (m : ℕ) :
    let B : ℕ → Set ℝ := fun k ↦ Set.Ioc (-Real.pi) Real.pi \
      (Set.Ioc (-Real.pi) Real.pi ∩
        {θ : ℝ | ‖(∏ i ∈ Finset.Ico m (m + 2 * k), cubicSidonSpherePoly i) (sphereExp θ)‖ ≤
          (127 / 128 : ℝ) ^ k})
    Tendsto (fun k : ℕ ↦ (Pa.diag g (B k)).toReal) atTop (𝓝 0) := by
  intro B
  have hsumm : Summable (fun k : ℕ ↦ 2 * Real.pi * (127 / 128 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (2 * Real.pi)
  have htsum_ne_top : ∑' k : ℕ, volume (B k) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum fun k ↦ volume_badSet_le m k)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsumm]
    exact ENNReal.ofReal_ne_top
  rw [TauCeti.ProjValMeasure.mem_absolutelyContinuousSubspace_iff] at hg
  have hlim_diag : Pa.diag g (limsup B atTop) = 0 := hg (measure_limsup_atTop_eq_zero htsum_ne_top)
  let U : ℕ → Set ℝ := fun n ↦ ⋃ k ≥ n, B k
  have hBm : ∀ k : ℕ, MeasurableSet (B k) := fun k ↦ measurableSet_Ioc.diff (measurableSet_Ioc.inter
    (isClosed_le (((∏ i ∈ Finset.Ico m (m + 2 * k), cubicSidonSpherePoly i).continuous.comp
      (Continuous.subtype_mk (by fun_prop) _)).norm) continuous_const).measurableSet)
  have hUm : ∀ n : ℕ, MeasurableSet (U n) := fun n ↦
    MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun _ ↦ hBm k
  have hUanti : Antitone U := fun a b hab x hx ↦ by
    simp only [U, Set.mem_iUnion, exists_prop] at hx ⊢
    rcases hx with ⟨k, hbk, hxk⟩; exact ⟨k, hab.trans hbk, hxk⟩
  have hU_tend : Tendsto (fun n ↦ Pa.diag g (U n)) atTop (𝓝 0) := by
    have hi := tendsto_measure_iInter_atTop (fun n ↦ (hUm n).nullMeasurableSet) hUanti
      ⟨0, measure_ne_top (Pa.diag g) (U 0)⟩
    have hinter : (⋂ n : ℕ, U n) = limsup B atTop := by rw [limsup_eq_iInf_iSup_of_nat]; rfl
    rwa [hinter, hlim_diag] at hi
  have hB_tend : Tendsto (fun k ↦ Pa.diag g (B k)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hU_tend
      (fun _ ↦ zero_le) fun k ↦ measure_mono (Set.subset_iUnion₂_of_subset k (le_refl k) Subset.rfl)
  have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hB_tend
  rwa [ENNReal.toReal_zero] at ht

private lemma inner_eq_zero_of_absolutelyContinuous {g : Lp ℂ 2 phaseVol}
    (hg : g ∈ ((unitarySpectralPVM
        (koopmanL2CLM cubicSidonParams.equiv cubicSidonParams.measurePreserving)
        (koopmanL2CLM_mem_unitary cubicSidonParams.measurePreserving
          cubicSidonParams.measurePreserving_symm
          (Eventually.of_forall cubicSidonParams.equiv.apply_symm_apply))).map
        circleArg measurable_circleArg).absolutelyContinuousSubspace)
    (m : ℕ) : ⟪g, cubicSidonBaseFloorVec m⟫_ℂ = 0 := by
  let U := koopmanL2CLM cubicSidonParams.equiv cubicSidonParams.measurePreserving
  let hU := koopmanL2CLM_mem_unitary cubicSidonParams.measurePreserving
    cubicSidonParams.measurePreserving_symm
    (Eventually.of_forall cubicSidonParams.equiv.apply_symm_apply)
  let Pa := (unitarySpectralPVM U hU).map circleArg measurable_circleArg
  let E : ℕ → Set ℝ := fun k ↦ Set.Ioc (-Real.pi) Real.pi ∩
    {θ : ℝ | ‖(∏ i ∈ Finset.Ico m (m + 2 * k), cubicSidonSpherePoly i) (sphereExp θ)‖ ≤
      (127 / 128 : ℝ) ^ k}
  let B : ℕ → Set ℝ := fun k ↦ Set.Ioc (-Real.pi) Real.pi \ E k
  have hEk : ∀ k : ℕ, MeasurableSet (E k) := fun k ↦ measurableSet_Ioc.inter
    (isClosed_le (((∏ i ∈ Finset.Ico m (m + 2 * k), cubicSidonSpherePoly i).continuous.comp
      (Continuous.subtype_mk (by fun_prop) _)).norm) continuous_const).measurableSet
  have hIoc_null : Pa.diag g (Set.Ioc (-Real.pi) Real.pi)ᶜ = 0 := by
    dsimp only [Pa]
    rw [ProjValMeasure.map_diag, Measure.map_apply measurable_circleArg measurableSet_Ioc.compl,
      show circleArg ⁻¹' (Set.Ioc (-Real.pi) Real.pi)ᶜ = ∅ from by
        ext z; simp [circleArg_mem_Ioc z], measure_empty]
  have hEcompl_le : ∀ k : ℕ, Pa.diag g (E k)ᶜ ≤ Pa.diag g (B k) := fun k ↦ by
    have hsub : (E k)ᶜ ⊆ B k ∪ (Set.Ioc (-Real.pi) Real.pi)ᶜ := fun θ hθ ↦
      by_cases (p := θ ∈ Set.Ioc (-Real.pi) Real.pi) (fun hI ↦ Or.inl ⟨hI, hθ⟩) Or.inr
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [hIoc_null, add_zero]))
  have hbound : ∀ k : ℕ, ‖⟪g, unitStageVec m⟫_ℂ‖ ≤
      ‖g‖ * (127 / 128 : ℝ) ^ k + Real.sqrt ((Pa.diag g (B k)).toReal) := fun k ↦ by
    have hsplit : g = Pa.proj (E k) (hEk k) g + Pa.proj (E k)ᶜ (hEk k).compl g := by
      rw [Pa.proj_compl (E k) (hEk k), sub_apply, ContinuousLinearMap.id_apply, add_sub_cancel]
    have hsym : ⟪Pa.proj (E k) (hEk k) g, unitStageVec m⟫_ℂ =
        ⟪g, Pa.proj (E k) (hEk k) (unitStageVec m)⟫_ℂ :=
      (Pa.isSelfAdjoint_proj (E k) (hEk k)).isSymmetric g (unitStageVec m)
    have hinner_split : ⟪g, unitStageVec m⟫_ℂ =
        ⟪g, Pa.proj (E k) (hEk k) (unitStageVec m)⟫_ℂ +
          ⟪Pa.proj (E k)ᶜ (hEk k).compl g, unitStageVec m⟫_ℂ := by
      conv_lhs => rw [hsplit, inner_add_left, hsym]
    have hterm1 : ‖⟪g, Pa.proj (E k) (hEk k) (unitStageVec m)⟫_ℂ‖ ≤
        ‖g‖ * (127 / 128 : ℝ) ^ k := by
      refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg g))
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [Pa.norm_sq_proj_apply (E k) (hEk k) (unitStageVec m)]
      exact diag_goodSet_le m k
    have hterm2 : ‖⟪Pa.proj (E k)ᶜ (hEk k).compl g, unitStageVec m⟫_ℂ‖ ≤
        Real.sqrt ((Pa.diag g (B k)).toReal) := by
      refine (norm_inner_le_norm _ _).trans ?_
      rw [norm_unitStageVec m, mul_one, ← Real.sqrt_sq (norm_nonneg _),
        Pa.norm_sq_proj_apply (E k)ᶜ (hEk k).compl g]
      exact Real.sqrt_le_sqrt (ENNReal.toReal_mono (measure_ne_top _ _) (hEcompl_le k))
    calc ‖⟪g, unitStageVec m⟫_ℂ‖
        ≤ ‖⟪g, Pa.proj (E k) (hEk k) (unitStageVec m)⟫_ℂ‖ +
            ‖⟪Pa.proj (E k)ᶜ (hEk k).compl g, unitStageVec m⟫_ℂ‖ := by
          rw [hinner_split]; exact norm_add_le _ _
      _ ≤ ‖g‖ * (127 / 128 : ℝ) ^ k + Real.sqrt ((Pa.diag g (B k)).toReal) :=
          add_le_add hterm1 hterm2
  have htend1 : Tendsto (fun k : ℕ ↦ ‖g‖ * (127 / 128 : ℝ) ^ k) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (127 / 128 : ℝ)) (by norm_num) (by norm_num))
  have htend2 : Tendsto (fun k : ℕ ↦ Real.sqrt ((Pa.diag g (B k)).toReal)) atTop (𝓝 0) := by
    have ht := (Real.continuous_sqrt.tendsto 0).comp (tendsto_diag_badSet Pa hg m)
    rwa [Real.sqrt_zero] at ht
  have hnorm0 : ‖⟪g, unitStageVec m⟫_ℂ‖ = 0 := le_antisymm
    (ge_of_tendsto (by simpa using htend1.add htend2) (Eventually.of_forall hbound)) (norm_nonneg _)
  have hfloor_eq : cubicSidonBaseFloorVec m =
      (Real.sqrt (cubicSidonParams.floorLen m) : ℂ) • unitStageVec m := by
    dsimp only [unitStageVec]
    rw [smul_smul, mul_inv_cancel₀
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (cubicSidonParams.floorLen_pos m)).ne'),
      one_smul]
  rw [hfloor_eq, inner_smul_right, norm_eq_zero.mp hnorm0, mul_zero]

private lemma star_unitaryZPow {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) (k : ℤ) :
    star (unitaryZPow U hU k) = unitaryZPow U hU (-k) := by
  rw [unitaryZPow_def, unitaryZPow_def, ← Unitary.coe_star, Unitary.star_eq_inv, zpow_neg]

private lemma diag_unitaryZPow_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) (k : ℤ) (f : H) :
    ((unitarySpectralPVM U hU).map circleArg measurable_circleArg).diag (unitaryZPow U hU k f) =
      ((unitarySpectralPVM U hU).map circleArg measurable_circleArg).diag f := by
  let P₀ := unitarySpectralPVM U hU
  let Pa := P₀.map circleArg measurable_circleArg
  have hcomm_proj : ∀ (B : Set (Metric.sphere (0 : ℂ) 1)) (hB : MeasurableSet B),
      Commute (unitaryZPow U hU k) (P₀.proj B hB) := by
    rw [show P₀ = ProjValMeasure.ofRepresentation (unitaryCircleRep U hU) from rfl,
      ProjValMeasure.forall_commute_proj_ofRepresentation_iff]
    intro h
    let u : C(Metric.sphere (0 : ℂ) 1, ℂ) := ⟨fun z ↦ (z : ℂ) ^ k,
      continuous_subtype_val.zpow₀ k fun z ↦
        Or.inl (norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp z.2]; exact one_ne_zero))⟩
    rw [unitaryZPow_def, ← unitaryCircleRep_zpow U hU k]
    change unitaryCircleRep U hU u * unitaryCircleRep U hU h =
      unitaryCircleRep U hU h * unitaryCircleRep U hU u
    rw [← map_mul, ← map_mul, mul_comm]
  ext S hS
  have hreal : ((Pa.diag (unitaryZPow U hU k f)) S).toReal = ((Pa.diag f) S).toReal := by
    rw [← Pa.norm_sq_proj_apply S hS, ← Pa.norm_sq_proj_apply S hS]
    dsimp only [Pa]
    rw [ProjValMeasure.map_proj, ← mul_apply_eq_comp,
      ← (hcomm_proj (circleArg ⁻¹' S) (measurable_circleArg hS)).eq, mul_apply_eq_comp,
      norm_unitaryZPow_apply]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hreal

/-- The Koopman operator of `cubicSidonParams.equiv` has purely singular spectral measure on
`Lp ℂ 2 phaseVol`. -/
theorem cubicSidon_base_singularSubspace_eq_top :
    ((unitarySpectralPVM
        (koopmanL2CLM cubicSidonParams.equiv cubicSidonParams.measurePreserving)
        (koopmanL2CLM_mem_unitary cubicSidonParams.measurePreserving
          cubicSidonParams.measurePreserving_symm
          (Eventually.of_forall cubicSidonParams.equiv.apply_symm_apply))).map
        circleArg measurable_circleArg).singularSubspace = ⊤ := by
  let U := koopmanL2CLM cubicSidonParams.equiv cubicSidonParams.measurePreserving
  let hU := koopmanL2CLM_mem_unitary cubicSidonParams.measurePreserving
    cubicSidonParams.measurePreserving_symm
    (Eventually.of_forall cubicSidonParams.equiv.apply_symm_apply)
  let Pa := (unitarySpectralPVM U hU).map circleArg measurable_circleArg
  rw [← Pa.orthogonal_absolutelyContinuousSubspace, Submodule.orthogonal_eq_top_iff,
    Submodule.eq_bot_iff]
  intro f hf
  have hshift_ac : ∀ z : ℤ, unitaryZPow U hU (-z) f ∈ Pa.absolutelyContinuousSubspace := fun z ↦ by
    rw [TauCeti.ProjValMeasure.mem_absolutelyContinuousSubspace_iff, diag_unitaryZPow_eq]
    rw [TauCeti.ProjValMeasure.mem_absolutelyContinuousSubspace_iff] at hf
    exact hf
  have horth_floor : ∀ (j i : ℕ), i < cubicSidonParams.height j →
      ⟪f, indicatorConstLp 2 (cubicSidonParams.measurableSet_floorSetIoi j i)
        (cubicSidonParams.volume_floorSetIoi_ne_top j i) (1 : ℂ)⟫_ℂ = 0 := by
    intro j i hi
    let x := indicatorConstLp 2 (cubicSidonParams.measurableSet_floorSetIoi j i)
      (cubicSidonParams.volume_floorSetIoi_ne_top j i) (1 : ℂ)
    have hx_eq : x = unitaryZPow U hU (-(i : ℤ)) (cubicSidonBaseFloorVec j) := by
      calc x = (unitaryZPow U hU (-(i : ℤ)) * unitaryZPow U hU (i : ℤ)) x := by
            rw [← unitaryZPow_add, neg_add_cancel, unitaryZPow_zero, ContinuousLinearMap.id_apply]
        _ = unitaryZPow U hU (-(i : ℤ)) (cubicSidonBaseFloorVec j) := by
            rw [mul_apply_eq_comp, unitaryZPow_ofNat, pow_indicator_floorSetIoi j i hi]
    change ⟪f, x⟫_ℂ = 0
    rw [hx_eq, ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      star_unitaryZPow, neg_neg]
    exact inner_eq_zero_of_absolutelyContinuous
      (by simpa only [neg_neg] using hshift_ac (-(i : ℤ))) j
  let S : Submodule ℂ (Lp ℂ 2 phaseVol) := Submodule.span ℂ
    {v : Lp ℂ 2 phaseVol | ∃ (j i : ℕ), i < cubicSidonParams.height j ∧
      v = indicatorConstLp 2 (cubicSidonParams.measurableSet_floorSetIoi j i)
        (cubicSidonParams.volume_floorSetIoi_ne_top j i) (1 : ℂ)}
  have hf_orth : f ∈ S.topologicalClosureᗮ := by
    rw [Submodule.orthogonal_closure, Submodule.mem_orthogonal]
    intro u hu
    induction hu using Submodule.span_induction with
    | mem _ hv => rcases hv with ⟨j, i, hi, rfl⟩; exact inner_eq_zero_symm.mpr (horth_floor j i hi)
    | zero => simp
    | add _ _ _ _ ih1 ih2 => rw [inner_add_left, ih1, ih2, add_zero]
    | smul _ _ _ ih => rw [inner_smul_left, ih, mul_zero]
  rw [Submodule.dense_iff_topologicalClosure_eq_top.mp
    cubicSidonParams.dense_span_floorSetIoi_indicator, Submodule.top_orthogonal_eq_bot,
    Submodule.mem_bot] at hf_orth
  exact hf_orth

/-- The Koopman operator of `cubicSidonParams.equiv` has purely singular continuous spectral
measure on `Lp ℂ 2 phaseVol`. -/
theorem cubicSidon_base_singularContinuousSubspace_eq_top :
    ((unitarySpectralPVM
        (koopmanL2CLM cubicSidonParams.equiv cubicSidonParams.measurePreserving)
        (koopmanL2CLM_mem_unitary cubicSidonParams.measurePreserving
          cubicSidonParams.measurePreserving_symm
          (Eventually.of_forall cubicSidonParams.equiv.apply_symm_apply))).map
        circleArg measurable_circleArg).singularContinuousSubspace = ⊤ := by
  rw [TauCeti.ProjValMeasure.singularContinuousSubspace_def,
    cubicSidon_base_continuousSubspace_eq_top,
    cubicSidon_base_singularSubspace_eq_top, top_inf_eq]

/-- The stage-`0` base floor vector `cubicSidonBaseFloorVec 0` belongs to the singular continuous
spectral subspace of the Koopman operator of `cubicSidonParams.equiv`. -/
theorem cubicSidon_base_floorZero_mem_singularContinuousSubspace :
    cubicSidonBaseFloorVec 0 ∈
      ((unitarySpectralPVM
          (koopmanL2CLM cubicSidonParams.equiv cubicSidonParams.measurePreserving)
          (koopmanL2CLM_mem_unitary cubicSidonParams.measurePreserving
            cubicSidonParams.measurePreserving_symm
            (Eventually.of_forall cubicSidonParams.equiv.apply_symm_apply))).map
          circleArg measurable_circleArg).singularContinuousSubspace := by
  rw [cubicSidon_base_singularContinuousSubspace_eq_top]
  exact Submodule.mem_top

end SingularSpectrum

end Papers.arxiv_2410_11787
