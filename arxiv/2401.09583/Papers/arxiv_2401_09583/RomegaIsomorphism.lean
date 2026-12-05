module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantinos Konstantos, Pavlos Motakis,
   "Orthogonal factors of operators on the Rosenthal X, spaces and the
   Bourgain-Rosenthal-Schechtman Rωp space", arXiv:2401.09583, https://arxiv.org/abs/2401.09583,
   DOI: https://doi.org/10.1016/j.jfa.2024.110802. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_09583.XpComplemented
public import Papers.arxiv_2401_09583.RomegaSpace

import PaperLib.Probability.Moments.Rosenthal
import PaperLib.Probability.Moments.RosenthalSymmetric
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Papers.arxiv_2401_09583.BrsOrdinalComplemented
import Papers.arxiv_2401_09583.RomegaXpDecomposition

/-!
# Isomorphism of `R_ω^{p,0}`, `R_ω^p`, and Rosenthal's `X_p` Spaces

This module formalizes Proposition 4.8 (`\label{isomorphic romegap rosenthal}`,
`R_omega_p.tex:713-718`) of `arXiv:2401.09583` under standard Lean axioms, together with the
`p = 2` Hilbert-space equivalence and the `1 < q < 2` dual equivalence:
1. `romegaZeroSubspace_equiv_rosenthalXp` and `romegaSubspace_equiv_rosenthalXp` (`2 < p < ∞`):
   `R_ω^{p,0} ≃L[ℝ] X_p` and `R_ω^p ≃L[ℝ] X_p`.
2. `romegaZeroSubspace_two_equiv_l2`: `R_ω^{2,0} ≃L[ℝ] ℓ_2`.
3. `romegaZeroSubspace_equiv_rosenthalXqw` (`1 < q < 2`): `R_ω^{q,0} ≃L[ℝ] X_{q,w}`.
4. `romegaSubspace_equiv_romegaZeroSubspace` (`1 < p < ∞`): `R_ω^p ≃L[ℝ] R_ω^{p,0}`.

## Source correspondence

Formalizes Proposition 4.8 (`\label{isomorphic romegap rosenthal}`, `R_omega_p.tex:713-718`) of
`arXiv:2401.09583`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_09583

open Filter Finset Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal InnerProductSpace lp RosenthalXpw

/-! ### Private helpers -/

private lemma lp_le_l2_of_two_le {p : ℝ} (hp : 2 ≤ p) (y : lp (fun _ : ℕ ↦ ℝ) 2) :
    Memℓp (y : ℕ → ℝ) (ENNReal.ofReal p) ∧
      ‖(⟨y, (lp.memℓp y).of_exponent_ge (by simpa using ENNReal.ofReal_le_ofReal hp)⟩ :
        lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))‖ ≤ ‖y‖ := by
  have hp0 : 0 < p := by linarith
  have hpr : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  refine ⟨(lp.memℓp y).of_exponent_ge (by simpa using ENNReal.ofReal_le_ofReal hp),
    lp.norm_le_of_forall_sum_le (by rw [hpr]; exact hp0) (norm_nonneg y) fun s ↦ ?_⟩
  rw [hpr]; rcases (norm_nonneg y).eq_or_lt with hy0 | hy_pos
  · have hyz : y = 0 := norm_eq_zero.mp hy0.symm; subst hyz; simp [Real.zero_rpow hp0.ne']
  · have hsum : ∑ n ∈ s, |y n| ^ p / ‖y‖ ^ p ≤ ∑ n ∈ s, |y n| ^ (2 : ℝ) / ‖y‖ ^ (2 : ℝ) :=
      Finset.sum_le_sum fun n _ ↦ by
        rw [← Real.div_rpow (abs_nonneg _) hy_pos.le, ← Real.div_rpow (abs_nonneg _) hy_pos.le]
        exact Real.rpow_le_rpow_of_exponent_ge' (div_nonneg (abs_nonneg _) hy_pos.le)
          ((div_le_one hy_pos).mpr (by
            simpa only [Real.norm_eq_abs] using lp.norm_apply_le_norm (by norm_num) y n))
          (by norm_num) hp
    rw [← Finset.sum_div, ← Finset.sum_div, div_le_div_iff₀ (Real.rpow_pos_of_pos hy_pos p)
      (Real.rpow_pos_of_pos hy_pos 2)] at hsum
    have h2 : ∑ n ∈ s, |y n| ^ (2 : ℝ) ≤ ‖y‖ ^ (2 : ℝ) := by
      simpa only [show (2 : ℝ≥0∞).toReal = 2 by rfl, Real.norm_eq_abs] using
        lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) y s
    exact le_of_mul_le_mul_right (hsum.trans ((mul_le_mul_of_nonneg_right h2
      (Real.rpow_nonneg hy_pos.le p)).trans_eq (mul_comm _ _))) (Real.rpow_pos_of_pos hy_pos 2)

private lemma lp_finset_sum_apply {q : ℝ≥0∞} (s : Finset ℕ)
    (f : ℕ → lp (fun _ : ℕ ↦ ℝ) q) (k : ℕ) :
    ((∑ n ∈ s, f n : lp (fun _ : ℕ ↦ ℝ) q) : ℕ → ℝ) k = ∑ n ∈ s, (f n : ℕ → ℝ) k := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply, ih]

private def equivOfLowDenseRange {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Φ : E →L[ℝ] F) {c : ℝ} (hc : 0 < c) (hlow : ∀ x, c * ‖x‖ ≤ ‖Φ x‖)
    (hdense : Dense (Set.range Φ)) : E ≃L[ℝ] F :=
  have hinj : Injective Φ := fun x y hxy ↦ by
    have h0 := hlow (x - y); rw [map_sub, hxy, sub_self, norm_zero] at h0
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by nlinarith))
  have hclosed : IsClosed (Set.range Φ) := by
    let K : ℝ≥0 := ⟨c⁻¹, inv_nonneg.mpr hc.le⟩
    have hK : (K : ℝ) = c⁻¹ := rfl
    exact (Φ.isUniformEmbedding_of_bound (K := K) fun x ↦ by
      rw [hK, inv_mul_eq_div, le_div_iff₀' hc]; exact hlow x).isUniformInducing
      |>.isComplete_range.isClosed
  have hsurj : Surjective Φ := fun y ↦
    Set.mem_range.mp (by rw [← hclosed.closure_eq]; exact hdense y)
  let eLin := LinearEquiv.ofBijective Φ.toLinearMap ⟨hinj, hsurj⟩
  { toLinearEquiv := eLin
    continuous_toFun := Φ.continuous
    continuous_invFun := AddMonoidHomClass.continuous_of_bound eLin.symm c⁻¹ fun z ↦ by
      have h := hlow (eLin.symm z)
      change c * ‖eLin.symm z‖ ≤ ‖eLin (eLin.symm z)‖ at h
      rw [eLin.apply_symm_apply] at h
      rw [inv_mul_eq_div, le_div_iff₀' hc]; exact h }

/-! ### Part 3: Complemented `ℓ_2` copy in `R_ω^{p,0}` and Pełczyński decomposition (`2 < p < ∞`) -/

section PelczynskiRomega

private def rademacherRootIdx (n : ℕ) : BRS.DOmegaIdx :=
  ⟨n + 1, Nat.succ_pos n, BRS.DyadicIdx.root,
    BRS.mem_dyadicUpTo_iff_toBreadthFirst_lt.mpr (by simp)⟩

private def romegaRadFun (n : ℕ) (t : unitInterval) : ℝ :=
  BRS.romegaHaarFun (n + 1) BRS.DyadicIdx.root t

private lemma root_haarFun_ae_eq_step3 :
    BRS.DyadicIdx.root.haarFun =ᵐ[volume] XpComplemented.step3 (1 / 2) := by
  have hne : ∀ᵐ u : unitInterval ∂volume, u ≠ ⟨1 / 2, by norm_num, by norm_num⟩ := by
    rw [ae_iff]; simp
  refine hne.mono fun u hu ↦ ?_
  have hval : (u : ℝ) ≠ 1 / 2 := fun h ↦ hu (Subtype.ext h)
  rcases lt_or_gt_of_ne hval with hlt | hgt
  · have hl : u ∈ BRS.DyadicIdx.root.left.toSet := by
      rw [BRS.DyadicIdx.mem_toSet_iff_cellIdx, BRS.DyadicIdx.left_level,
        BRS.DyadicIdx.root_level, BRS.DyadicIdx.left_pos, BRS.DyadicIdx.root_pos, pow_one,
        mul_zero, TauCeti.unitInterval.cellIdx_eq_iff_of_succ_lt (by norm_num) u]
      simp [u.2.1]; linarith
    rw [BRS.DyadicIdx.haarFun_eq_one_of_mem_left hl, XpComplemented.step3_def, ite_eq_left hlt]
  · have hr : u ∈ BRS.DyadicIdx.root.right.toSet := by
      rw [BRS.DyadicIdx.mem_toSet_iff_cellIdx, BRS.DyadicIdx.right_level,
        BRS.DyadicIdx.root_level, BRS.DyadicIdx.right_pos, BRS.DyadicIdx.root_pos, pow_one,
        mul_zero, zero_add, TauCeti.unitInterval.cellIdx_eq_sub_one_iff (by norm_num) u]
      norm_num; exact hgt.le
    rw [BRS.DyadicIdx.haarFun_eq_neg_one_of_mem_right hr, XpComplemented.step3_def,
      ite_eq_right (not_lt.mpr hgt.le), ite_eq_left (by linarith : (1 - (1 / 2 : ℝ)) < u)]

private lemma measurable_root_haarFun : Measurable BRS.DyadicIdx.root.haarFun := by
  rw [BRS.DyadicIdx.haarFun_def]; exact TauCeti.unitInterval.measurable_haarFun _

private lemma romegaRadFun_sq_ae (n : ℕ) :
    (fun t ↦ (romegaRadFun n t) ^ 2) =ᵐ[volume] fun _ ↦ (1 : ℝ) :=
  Eventually.of_forall fun t ↦ by
    dsimp only [romegaRadFun]
    rw [BRS.romegaHaarFun_apply, BRS.DyadicIdx.haarFun_sq, Set.indicator_of_mem]
    · rfl
    · rw [BRS.DyadicIdx.mem_toSet_iff_cellIdx, BRS.DyadicIdx.root_level,
        BRS.DyadicIdx.root_pos, pow_zero]
      have := TauCeti.unitInterval.cellIdx_lt Nat.one_pos (BRS.romegaSeqMap t (n + 1))
      omega

private lemma integral_romegaRadFun_sq (n : ℕ) :
    ∫ t : unitInterval, (romegaRadFun n t) ^ 2 ∂volume = 1 := by
  rw [integral_congr_ae (romegaRadFun_sq_ae n), integral_const]; simp

private lemma iIndepFun_romegaRadFun : iIndepFun romegaRadFun (volume : Measure unitInterval) :=
  ((BRS.iIndepFun_romegaCoord.precomp Nat.succ_injective).comp
    (fun _ ↦ BRS.DyadicIdx.root.haarFun) (fun _ ↦ measurable_root_haarFun)).congr
    fun _ ↦ Eventually.of_forall fun t ↦ (BRS.romegaHaarFun_apply _ _ t).symm

private lemma identDistrib_romegaRadFun_neg (n : ℕ) :
    IdentDistrib (romegaRadFun n) (-romegaRadFun n) (volume : Measure unitInterval) volume := by
  have h1 : IdentDistrib (romegaRadFun n) BRS.DyadicIdx.root.haarFun volume volume :=
    BRS.identDistrib_romegaHaarFun (n + 1) BRS.DyadicIdx.root
  have hs : IdentDistrib BRS.DyadicIdx.root.haarFun (XpComplemented.step3 (1 / 2)) volume volume :=
    IdentDistrib.of_ae_eq measurable_root_haarFun.aemeasurable root_haarFun_ae_eq_step3
  exact ((h1.trans hs).trans (XpComplemented.identDistrib_step3_neg (by norm_num))).trans
    (h1.trans hs).neg.symm

private def radL2 (n : ℕ) : Lp ℝ 2 (volume : Measure unitInterval) :=
  (BRS.memLp_romegaHaarFun 2 (n + 1) BRS.DyadicIdx.root).toLp (romegaRadFun n)

private def radLp (p : ℝ) (n : ℕ) : Lp ℝ (ENNReal.ofReal p) (volume : Measure unitInterval) :=
  BRS.romegaHaarLp (ENNReal.ofReal p) (n + 1) BRS.DyadicIdx.root

private def radSpanL2 : Submodule ℝ (Lp ℝ 2 (volume : Measure unitInterval)) :=
  (Submodule.span ℝ (Set.range radL2)).topologicalClosure

private instance instHasOrthogProj_radSpanL2 : radSpanL2.HasOrthogonalProjection :=
  have : CompleteSpace radSpanL2 := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  Submodule.HasOrthogonalProjection.ofCompleteSpace radSpanL2

private def radProjL2 :
    Lp ℝ 2 (volume : Measure unitInterval) →L[ℝ] Lp ℝ 2 (volume : Measure unitInterval) :=
  radSpanL2.starProjection

private def radFinSpanL2 (N : ℕ) : Submodule ℝ (Lp ℝ 2 (volume : Measure unitInterval)) :=
  Submodule.span ℝ (radL2 '' (Finset.range N : Set ℕ))

private instance instHasOrthogProj_radFinSpanL2 (N : ℕ) :
    (radFinSpanL2 N).HasOrthogonalProjection :=
  have : FiniteDimensional ℝ (radFinSpanL2 N) :=
    FiniteDimensional.span_of_finite ℝ ((Finset.range N).finite_toSet.image _)
  Submodule.HasOrthogonalProjection.ofCompleteSpace (radFinSpanL2 N)

private lemma radL2_inner_eq_ite (m n : ℕ) :
    ⟪radL2 m, radL2 n⟫_ℝ = if m = n then 1 else 0 := by
  have hm : (radL2 m : unitInterval → ℝ) =ᵐ[volume] romegaRadFun m :=
    (BRS.memLp_romegaHaarFun 2 (m + 1) BRS.DyadicIdx.root).coeFn_toLp
  have hn : (radL2 n : unitInterval → ℝ) =ᵐ[volume] romegaRadFun n :=
    (BRS.memLp_romegaHaarFun 2 (n + 1) BRS.DyadicIdx.root).coeFn_toLp
  rw [L2.inner_def, integral_congr_ae (by
    filter_upwards [hm, hn] with t h1 h2
    change inner ℝ ((radL2 m : unitInterval → ℝ) t) ((radL2 n : unitInterval → ℝ) t) =
      romegaRadFun m t * romegaRadFun n t
    rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm])]
  by_cases hmn : m = n
  · subst hmn; simp only [↓reduceIte, ← sq, integral_romegaRadFun_sq]
  · simp only [hmn, ↓reduceIte]
    exact BRS.integral_romegaHaarFun_mul_ne (by omega) BRS.DyadicIdx.root BRS.DyadicIdx.root

private lemma starProjection_radFinSpanL2_eq (N : ℕ)
    (g : Lp ℝ 2 (volume : Measure unitInterval)) :
    (radFinSpanL2 N).starProjection g =
      ∑ n ∈ Finset.range N,
        ((∫ t, romegaRadFun n t * (g : unitInterval → ℝ) t ∂volume) /
          (∫ t, (romegaRadFun n t) ^ 2 ∂volume)) • radL2 n := by
  let c : ℕ → ℝ := fun n ↦
    (∫ t, romegaRadFun n t * (g : unitInterval → ℝ) t ∂volume) /
      (∫ t, (romegaRadFun n t) ^ 2 ∂volume)
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (Submodule.sum_mem _ fun n hn ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, hn, rfl⟩))
    fun w hw ↦ ?_
  induction hw using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
  | smul _ _ _ hx => rw [inner_smul_right, hx, mul_zero]
  | mem _ hm =>
    rcases hm with ⟨m, hm, rfl⟩; rw [inner_sub_left, sum_inner]
    have h1 : ⟪g, radL2 m⟫_ℝ = ∫ t, romegaRadFun m t * (g : unitInterval → ℝ) t ∂volume := by
      have hm_ae : (radL2 m : unitInterval → ℝ) =ᵐ[volume] romegaRadFun m :=
        (BRS.memLp_romegaHaarFun 2 (m + 1) BRS.DyadicIdx.root).coeFn_toLp
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [hm_ae] with t ht
      change inner ℝ ((g : unitInterval → ℝ) t) ((radL2 m : unitInterval → ℝ) t) = _
      rw [ht, RCLike.inner_apply, conj_trivial]
    have h2 : ∑ n ∈ Finset.range N, ⟪c n • radL2 n, radL2 m⟫_ℝ =
        ∫ t, romegaRadFun m t * (g : unitInterval → ℝ) t ∂volume := by
      rw [Finset.sum_eq_single m (fun n _ hnm ↦ by
          rw [inner_smul_left, radL2_inner_eq_ite n m, ite_eq_right hnm, mul_zero])
        (fun h ↦ absurd hm h), inner_smul_left, radL2_inner_eq_ite m m,
        ite_eq_left rfl, mul_one]
      dsimp only [c]; rw [integral_romegaRadFun_sq, div_one, RCLike.conj_to_real]
    rw [h1, h2, sub_self]

private lemma starProjection_radFinSpanL2_tendsto (g : Lp ℝ 2 (volume : Measure unitInterval)) :
    Tendsto (fun N ↦ (radFinSpanL2 N).starProjection g) atTop (𝓝 (radProjL2 g)) := by
  have hcl : (⨆ N : ℕ, radFinSpanL2 N).topologicalClosure = radSpanL2 := by
    rw [radSpanL2]; congr 1
    refine le_antisymm (iSup_le fun N ↦ Submodule.span_mono (Set.image_subset_range _ _))
      (Submodule.span_le.mpr (by
        rintro _ ⟨n, rfl⟩
        exact Submodule.mem_iSup_of_mem (n + 1)
          (Submodule.subset_span ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n), rfl⟩)))
  have : (⨆ N : ℕ, radFinSpanL2 N).topologicalClosure.HasOrthogonalProjection := by
    rw [hcl]; infer_instance
  simpa only [hcl, radProjL2] using Submodule.starProjection_tendsto_closure_iSup
    radFinSpanL2 (fun _ _ hMN ↦ Submodule.span_mono (Set.image_mono (Finset.range_mono hMN))) g

private lemma isLpBoundedOrthogProj_radProjL2 {p : ℝ} (hp : 2 < p) :
    IsLpBoundedOrthogProj (ENNReal.ofReal p) (rosenthalSymmetricConst p) radProjL2 := by
  have horth : IsOrthogProj radProjL2 := by
    rw [radProjL2]
    exact ⟨radSpanL2.isIdempotentElem_starProjection, isSelfAdjoint_starProjection _⟩
  refine ⟨horth, rosenthalSymmetricConst_pos hp.le, fun g hg ↦ ?_⟩
  obtain ⟨ns, _, hns_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (starProjection_radFinSpanL2_tendsto g)).exists_seq_tendsto_ae
  have hae_eq : ∀ k, (((radFinSpanL2 (ns k)).starProjection g :
      Lp ℝ 2 (volume : Measure unitInterval)) : unitInterval → ℝ) =ᵐ[volume]
      orthogProjFinset romegaRadFun (Finset.range (ns k)) volume (g : unitInterval → ℝ) :=
    fun k ↦ by
      rw [starProjection_radFinSpanL2_eq (ns k) g]
      refine (Lp.coeFn_fun_finsetSum (Finset.range (ns k)) _).trans ?_
      have hterms : ∀ n ∈ Finset.range (ns k),
          ((((∫ t, romegaRadFun n t * (g : unitInterval → ℝ) t ∂volume) /
            (∫ t, (romegaRadFun n t) ^ 2 ∂volume)) • radL2 n :
            Lp ℝ 2 (volume : Measure unitInterval)) : unitInterval → ℝ) =ᵐ[volume]
          fun t ↦ ((∫ x, romegaRadFun n x * (g : unitInterval → ℝ) x ∂volume) /
            (∫ x, (romegaRadFun n x) ^ 2 ∂volume)) * romegaRadFun n t := fun n _ ↦ by
        have hn_ae : (radL2 n : unitInterval → ℝ) =ᵐ[volume] romegaRadFun n :=
          (BRS.memLp_romegaHaarFun 2 (n + 1) BRS.DyadicIdx.root).coeFn_toLp
        filter_upwards [Lp.coeFn_smul
            ((∫ x, romegaRadFun n x * (g : unitInterval → ℝ) x ∂volume) /
              (∫ x, (romegaRadFun n x) ^ 2 ∂volume)) (radL2 n), hn_ae] with t h1 h2
        rw [h1, Pi.smul_apply, smul_eq_mul]; exact congrArg (_ * ·) h2
      filter_upwards [(Finset.eventually_all (Finset.range (ns k))).mpr hterms] with t ht
      rw [orthogProjFinset_def]; exact Finset.sum_congr rfl fun n hn ↦ ht n hn
  have hns_proj : ∀ᵐ t ∂volume,
      Tendsto (fun k ↦ orthogProjFinset romegaRadFun (Finset.range (ns k)) volume
        (g : unitInterval → ℝ) t) atTop (𝓝 ((radProjL2 g : unitInterval → ℝ) t)) := by
    filter_upwards [hns_ae, ae_all_iff.mpr hae_eq] with t ht hteq; exact ht.congr fun k ↦ hteq k
  have hbound : ∀ k, eLpNorm (orthogProjFinset romegaRadFun (Finset.range (ns k)) volume
      (g : unitInterval → ℝ)) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (rosenthalSymmetricConst p) *
        eLpNorm (g : unitInterval → ℝ) (ENNReal.ofReal p) volume := fun k ↦
    eLpNorm_orthogProj_indep_threeValued_le hp.le iIndepFun_romegaRadFun
      (fun n _ ↦ identDistrib_romegaRadFun_neg n)
      (fun n _ t ↦ BRS.romegaHaarFun_mem_threeValued (n + 1) BRS.DyadicIdx.root t)
      (fun n _ ↦ by rw [integral_romegaRadFun_sq]; exact zero_lt_one) hg
  have hmeas_seq : ∀ k, AEStronglyMeasurable (orthogProjFinset romegaRadFun
      (Finset.range (ns k)) volume (g : unitInterval → ℝ)) volume := fun k ↦ by
    rw [show orthogProjFinset romegaRadFun (Finset.range (ns k)) volume (g : unitInterval → ℝ) =
        fun t ↦ ∑ n ∈ Finset.range (ns k),
          ((∫ x, romegaRadFun n x * (g : unitInterval → ℝ) x ∂volume) /
            (∫ x, (romegaRadFun n x) ^ 2 ∂volume)) * romegaRadFun n t by
        ext t; exact orthogProjFinset_def _ _ _ _ t]
    exact Finset.aestronglyMeasurable_fun_sum _ fun n _ ↦
      ((BRS.measurable_romegaHaarFun (n + 1) BRS.DyadicIdx.root).aestronglyMeasurable.const_mul _)
  exact Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall hbound) hmeas_seq
    (Lp.memLp (radProjL2 g)).aestronglyMeasurable hns_proj

private def radSubspace (p : ℝ) [Fact (1 ≤ p)] :
    Submodule ℝ (Lp ℝ (ENNReal.ofReal p) (volume : Measure unitInterval)) :=
  (Submodule.span ℝ (Set.range (radLp p))).topologicalClosure

private lemma radSubspace_le_romegaZero (p : ℝ) [Fact (1 ≤ p)] :
    radSubspace p ≤ BRS.romegaZeroSubspace (ENNReal.ofReal p) :=
  Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr (by
    rintro _ ⟨n, rfl⟩
    exact BRS.romegaHaarLp_mem_romegaZeroSubspace _ (rademacherRootIdx n)))
    (BRS.isClosed_romegaZeroSubspace _)

private lemma eLpNorm_const_mul_romegaRadFun_rpow {r : ℝ} (hr : 0 < r) (c : ℝ) (n : ℕ) :
    (eLpNorm (fun t ↦ c * romegaRadFun n t) (ENNReal.ofReal r) volume) ^ r =
      ENNReal.ofReal (|c| ^ r) := by
  have hsq : (fun t ↦ ‖c * romegaRadFun n t‖ₑ ^ r) =
      fun t ↦ ENNReal.ofReal (|c| ^ r) * ENNReal.ofReal ((romegaRadFun n t) ^ 2) :=
    funext fun t ↦ by
      have hval : romegaRadFun n t = -1 ∨ romegaRadFun n t = 0 ∨ romegaRadFun n t = 1 := by
        simpa only [romegaRadFun, Set.mem_insert_iff, Set.mem_singleton_iff] using
          BRS.romegaHaarFun_mem_threeValued (n + 1) BRS.DyadicIdx.root t
      rcases hval with h | h | h
      · rw [h, mul_neg_one, eNorm_neg, Real.eNorm_eq_ofReal_abs,
          ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr.le]
        norm_num
      · rw [h, mul_zero, eNorm_zero, ENNReal.zero_rpow_of_pos hr]
        norm_num
      · rw [h, mul_one, Real.eNorm_eq_ofReal_abs,
          ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr.le]
        norm_num
  have hm_rad : Measurable (romegaRadFun n) :=
    BRS.measurable_romegaHaarFun (n + 1) BRS.DyadicIdx.root
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hr)
      ENNReal.ofReal_ne_top (hm_rad.const_mul c).aestronglyMeasurable,
    ENNReal.toReal_ofReal hr.le, ← ENNReal.rpow_mul, one_div_mul_cancel hr.ne', ENNReal.rpow_one]
  simp_rw [hsq]
  rw [lintegral_const_mul _ (hm_rad.pow_const 2).ennreal_ofReal,
    ← ofReal_integral_eq_lintegral_ofReal
      ((integrable_const (1 : ℝ)).congr (romegaRadFun_sq_ae n).symm)
      (Eventually.of_forall fun _ ↦ sq_nonneg _),
    integral_romegaRadFun_sq, ENNReal.ofReal_one, mul_one]

private def l2EquivRadSubspace {p : ℝ} [Fact (1 ≤ p)] (hp : 2 < p) :
    { e : lp (fun _ : ℕ ↦ ℝ) 2 ≃L[ℝ] radSubspace p //
      ∀ n : ℕ, (e (lp.single (2 : ℝ≥0∞) n (1 : ℝ)) :
        Lp ℝ (ENNReal.ofReal p) (volume : Measure unitInterval)) = radLp p n } := by
  have hp0 : 0 < p := by linarith
  have hp2 : 2 ≤ p := hp.le
  have hpr : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  let b : ℕ → radSubspace p := fun n ↦
    ⟨radLp p n, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩)⟩
  have hsum_bounds : ∀ (s : Finset ℕ) (c : ℕ → ℝ),
      ‖∑ n ∈ s, lp.single (2 : ℝ≥0∞) n (c n)‖ ≤ ‖∑ n ∈ s, c n • b n‖ ∧
      ‖∑ n ∈ s, c n • b n‖ ≤
        rosenthalSymmetricConst p * ‖∑ n ∈ s, lp.single (2 : ℝ≥0∞) n (c n)‖ := by
    intro s c
    let Y : ℕ → unitInterval → ℝ := fun n t ↦ c n * romegaRadFun n t
    have hY_indep : iIndepFun Y volume := iIndepFun_romegaRadFun.comp
      (fun n u ↦ c n * u) fun _ ↦ measurable_const.mul measurable_id
    have hY_sym : ∀ n ∈ s, IdentDistrib (Y n) (-Y n) volume volume := fun n _ ↦ by
      rw [show (-(Y n)) = (fun u ↦ c n * u) ∘ (-romegaRadFun n) from funext fun _ ↦ by simp [Y]]
      exact (identDistrib_romegaRadFun_neg n).comp (measurable_const.mul measurable_id)
    have hY_Lp : ∀ n ∈ s, MemLp (Y n) (ENNReal.ofReal p) volume := fun n _ ↦
      (BRS.memLp_romegaHaarFun (ENNReal.ofReal p) (n + 1) BRS.DyadicIdx.root).const_mul _
    have hY_L2 : ∀ n ∈ s, MemLp (Y n) 2 volume := fun n _ ↦
      (BRS.memLp_romegaHaarFun 2 (n + 1) BRS.DyadicIdx.root).const_mul _
    have hY_mean : ∀ n ∈ s, ∫ t : unitInterval, Y n t = 0 := fun n _ ↦ by
      dsimp only [Y]; rw [integral_const_mul]; exact mul_eq_zero_of_right _
        (BRS.integral_romegaHaarFun (n + 1) BRS.DyadicIdx.root)
    have hy_ae : ((∑ n ∈ s, c n • b n : radSubspace p) : Lp ℝ (ENNReal.ofReal p) volume)
        =ᵐ[volume] fun t ↦ ∑ n ∈ s, Y n t := by
      have hcoe : ((∑ n ∈ s, c n • b n : radSubspace p) : Lp ℝ (ENNReal.ofReal p) volume) =
          ∑ n ∈ s, c n • radLp p n := by
        simp only [Submodule.coe_sum, Submodule.coe_smul, b]
      rw [hcoe]
      have hterms : ∀ n ∈ s, ((c n • radLp p n : Lp ℝ (ENNReal.ofReal p) volume) :
          unitInterval → ℝ) =ᵐ[volume] Y n := fun n _ ↦ by
        filter_upwards [Lp.coeFn_smul (c n) (radLp p n),
          BRS.coeFn_romegaHaarLp (ENNReal.ofReal p) (n + 1) BRS.DyadicIdx.root] with t h1 h2
        rw [h1, Pi.smul_apply, smul_eq_mul, radLp, h2]; rfl
      filter_upwards [Lp.coeFn_fun_finsetSum s (fun n ↦ c n • radLp p n),
        (Finset.eventually_all s).mpr hterms] with t h1 h2
      rw [h1]; exact Finset.sum_congr rfl h2
    have hnorm_y : eLpNorm (fun t ↦ ∑ n ∈ s, Y n t) (ENNReal.ofReal p) volume =
        ENNReal.ofReal ‖∑ n ∈ s, c n • b n‖ := by
      rw [← eLpNorm_congr_ae hy_ae, ← Submodule.norm_coe, Lp.norm_def,
        ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    let u : lp (fun _ : ℕ ↦ ℝ) 2 := ∑ n ∈ s, lp.single (2 : ℝ≥0∞) n (c n)
    have hu_sq : ∑ n ∈ s, |c n| ^ (2 : ℝ) = ‖u‖ ^ (2 : ℝ) := by
      have hu_norm : ‖u‖ ^ (2 : ℝ≥0∞).toReal = ∑ n ∈ s, ‖c n‖ ^ (2 : ℝ≥0∞).toReal :=
        lp.norm_sum_single (by norm_num) c s
      simpa only [show (2 : ℝ≥0∞).toReal = 2 by rfl, Real.norm_eq_abs] using hu_norm.symm
    have h2_eq : eLpNorm (fun t ↦ ∑ n ∈ s, Y n t) 2 volume = ENNReal.ofReal ‖u‖ := by
      rw [hY_indep.eLpNorm_sum_two_eq hY_mean hY_L2]
      have hterm2 : ∀ n ∈ s, (eLpNorm (Y n) 2 volume) ^ (2 : ℝ) =
        ENNReal.ofReal (|c n| ^ (2 : ℝ)) :=
        fun n _ ↦ by
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
          exact eLpNorm_const_mul_romegaRadFun_rpow zero_lt_two (c n) n
      rw [Finset.sum_congr rfl hterm2, ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦
          Real.rpow_nonneg (abs_nonneg _) _, hu_sq,
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg u) 2) (by norm_num),
        ← Real.rpow_mul (norm_nonneg u), show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]
    have hp_le_2 : (∑ n ∈ s, (eLpNorm (Y n) (ENNReal.ofReal p) volume) ^ p) ^ (1 / p) ≤
        ENNReal.ofReal ‖u‖ := by
      have hterm_p : ∀ n ∈ s, (eLpNorm (Y n) (ENNReal.ofReal p) volume) ^ p =
          ENNReal.ofReal (|c n| ^ p) :=
        fun n _ ↦ eLpNorm_const_mul_romegaRadFun_rpow hp0 (c n) n
      rw [Finset.sum_congr rfl hterm_p, ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦
          Real.rpow_nonneg (abs_nonneg _) _,
        ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _ ↦
          Real.rpow_nonneg (abs_nonneg _) _) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      let up : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p) :=
        ∑ n ∈ s, lp.single (ENNReal.ofReal p) n (c n)
      have hup_norm : (∑ n ∈ s, |c n| ^ p) ^ (1 / p) = ‖up‖ := by
        have h1 := lp.norm_sum_single (E := fun _ : ℕ ↦ ℝ) (p := ENNReal.ofReal p)
          (by rw [hpr]; exact hp0) c s
        have h2 : ∑ n ∈ s, |c n| ^ p = ‖up‖ ^ p := by
          simpa only [hpr, Real.norm_eq_abs] using h1.symm
        rw [h2, ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
      have hup_le : ‖up‖ ≤ ‖u‖ := by
        have hup_eq : up = ⟨u, (lp.memℓp u).of_exponent_ge
            (by simpa using ENNReal.ofReal_le_ofReal hp2)⟩ := by
          ext k
          dsimp only [up, u]
          change ((∑ n ∈ s, lp.single (ENNReal.ofReal p) n (c n) :
              lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) : ℕ → ℝ) k =
            ((∑ n ∈ s, lp.single (2 : ℝ≥0∞) n (c n) : lp (fun _ : ℕ ↦ ℝ) 2) : ℕ → ℝ) k
          rw [lp_finset_sum_apply, lp_finset_sum_apply]
          exact Finset.sum_congr rfl fun n _ ↦ by simp only [lp.single_apply]
        rw [hup_eq]; exact (lp_le_l2_of_two_le hp2 u).2
      exact hup_norm.le.trans hup_le
    have hros := eLpNorm_sum_two_sided_rosenthal_symmetric hp2 hY_indep hY_sym hY_Lp (s := s)
    rw [hnorm_y, h2_eq, max_eq_left hp_le_2,
      ← ENNReal.ofReal_mul (rosenthalSymmetricConst_pos hp2).le] at hros
    exact ⟨(ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).mp hros.1,
      (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (rosenthalSymmetricConst_pos hp2).le
        (norm_nonneg _))).mp hros.2⟩
  let e : (ℕ →₀ ℝ) →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
    Finsupp.linearCombination ℝ (fun n ↦ lp.single (2 : ℝ≥0∞) n (1 : ℝ))
  let f : (ℕ →₀ ℝ) →ₗ[ℝ] radSubspace p := Finsupp.linearCombination ℝ b
  have he_eq : ∀ a : ℕ →₀ ℝ, e a = ∑ n ∈ a.support, lp.single (2 : ℝ≥0∞) n (a n) := fun a ↦ by
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [← lp.single_smul, smul_eq_mul, mul_one]
  have hf_eq : ∀ a : ℕ →₀ ℝ, f a = ∑ n ∈ a.support, a n • b n := fun a ↦ rfl
  have h_dense : DenseRange e := by
    rw [DenseRange, ← LinearMap.coe_range, Finsupp.range_linearCombination]
    intro x
    rw [mem_closure_iff]
    intro U hU hxU
    have ht := (lp.hasSum_single (p := (2 : ℝ≥0∞)) (by norm_num) x).tendsto_sum_nat
    obtain ⟨N, hN⟩ := (ht.eventually (hU.mem_nhds hxU)).exists
    exact ⟨_, hN, Submodule.sum_mem _ fun n _ ↦ by
      rw [← mul_one (x n), ← smul_eq_mul, lp.single_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)⟩
  have h_bdd : ∃ C, ∀ a : ℕ →₀ ℝ, ‖f a‖ ≤ C * ‖e a‖ :=
    ⟨rosenthalSymmetricConst p, fun a ↦ by rw [hf_eq, he_eq]; exact (hsum_bounds a.support a).2⟩
  have : CompleteSpace (radSubspace p) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let Φ : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] radSubspace p := f.extendOfNorm e
  have h_low : ∀ x, 1 * ‖x‖ ≤ ‖Φ x‖ := by
    simp_rw [one_mul]; refine h_dense.induction ?_ (isClosed_le continuous_norm (by fun_prop))
    rintro _ ⟨a, rfl⟩
    rw [LinearMap.extendOfNorm_eq h_dense h_bdd a, hf_eq, he_eq]
    exact (hsum_bounds a.support a).1
  have hsingle : ∀ n, Φ (lp.single (2 : ℝ≥0∞) n (1 : ℝ)) = b n := fun n ↦ by
    simpa [e, f, Φ, Finsupp.linearCombination_single] using
      LinearMap.extendOfNorm_eq h_dense h_bdd (Finsupp.single n 1)
  have hdense_rng : Dense (Set.range Φ) := by
    have hsub : (Submodule.span ℝ (Set.range (radLp p)) :
        Set (Lp ℝ (ENNReal.ofReal p) volume)) ⊆ (radSubspace p).subtype '' Set.range Φ := by
      have hle : Submodule.span ℝ (Set.range (radLp p)) ≤
          Submodule.map (radSubspace p).subtype (LinearMap.range Φ.toLinearMap) :=
        Submodule.span_le.mpr (by
          rintro _ ⟨n, rfl⟩
          exact ⟨b n, ⟨lp.single (2 : ℝ≥0∞) n (1 : ℝ), hsingle n⟩, rfl⟩)
      rintro z hz; rcases hle hz with ⟨w, hw, rfl⟩; exact ⟨w, hw, rfl⟩
    intro y
    obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp
      (show y.1 ∈ closure (Submodule.span ℝ (Set.range (radLp p)) :
        Set (Lp ℝ (ENNReal.ofReal p) volume)) from y.2)
    choose z hz_mem hzu using fun k ↦ hsub (hu_mem k)
    exact mem_closure_iff_seq_limit.mpr ⟨z, hz_mem,
      tendsto_subtype_rng.mpr (hu_lim.congr fun k ↦ (hzu k).symm)⟩
  exact ⟨equivOfLowDenseRange Φ zero_lt_one h_low hdense_rng,
    fun n ↦ congrArg Subtype.val (hsingle n)⟩

private lemma range_extendLp_radProjL2 {p : ℝ} [Fact (1 ≤ p)] (hp : 2 < p) :
    LinearMap.range ((isLpBoundedOrthogProj_radProjL2 hp).extendLp
      ENNReal.ofReal_ne_top).toLinearMap = radSubspace p := by
  have hP := isLpBoundedOrthogProj_radProjL2 hp
  let Q := hP.extendLp (ENNReal.ofReal_ne_top (r := p))
  have h2le : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]; exact ENNReal.ofReal_le_ofReal hp.le
  refine le_antisymm ?_ ?_
  · have hclosed : IsClosed (radSubspace p :
        Set (Lp ℝ (ENNReal.ofReal p) (volume : Measure unitInterval))) :=
      Submodule.isClosed_topologicalClosure _
    have hmem_int : ∀ f ∈ lpTwoSubmodule (E := ℝ) (p := ENNReal.ofReal p)
        (μ := (volume : Measure unitInterval)), Q f ∈ radSubspace p := by
      intro f hf
      let f_sub : lpTwoSubmodule (E := ℝ) (p := ENNReal.ofReal p)
          (μ := (volume : Measure unitInterval)) := ⟨f, hf⟩
      let g₂ : Lp ℝ 2 (volume : Measure unitInterval) := lpTwoSubmodule.toL2 f_sub
      have hfp : MemLp (g₂ : unitInterval → ℝ) (ENNReal.ofReal p) volume :=
        (Lp.memLp f).ae_eq (lpTwoSubmodule.toL2_ae f_sub).symm
      have hf_eq : hfp.toLp (g₂ : unitInterval → ℝ) = f :=
        Lp.ext (hfp.coeFn_toLp.trans (lpTwoSubmodule.toL2_ae f_sub))
      have hQf : (Q f : unitInterval → ℝ) =ᵐ[volume] (radProjL2 g₂ : unitInterval → ℝ) := by
        rw [← hf_eq]; exact hP.extendLp_apply_of_memLp ENNReal.ofReal_ne_top g₂ hfp
      let c : ℕ → ℝ := fun n ↦
        (∫ t, romegaRadFun n t * (g₂ : unitInterval → ℝ) t ∂volume) /
          (∫ t, (romegaRadFun n t) ^ 2 ∂volume)
      have hc_l2 : Summable (fun n ↦ ‖c n‖ ^ (2 : ℝ)) := by
        refine summable_of_sum_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
          (c := ‖g₂‖ ^ 2) fun s ↦ ?_
        let N := s.sup id + 1
        refine (Finset.sum_le_sum_of_subset_of_nonneg (fun n hn ↦
          Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn)))
          fun _ _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _).trans ?_
        have hproj_sq : ‖(radFinSpanL2 N).starProjection g₂‖ ^ 2 =
            ∑ n ∈ Finset.range N, ‖c n‖ ^ (2 : ℝ) := by
          rw [← real_inner_self_eq_norm_sq, starProjection_radFinSpanL2_eq N g₂, sum_inner]
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          rw [inner_sum, Finset.sum_eq_single m (fun n _ hnm ↦ by
            rw [inner_smul_left, inner_smul_right, radL2_inner_eq_ite m n,
              ite_eq_right hnm.symm]; ring) (fun h ↦ absurd hm h),
            real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow,
            ← real_inner_self_eq_norm_sq (radL2 m), radL2_inner_eq_ite m m,
            ite_eq_left rfl]
          simp
        rw [← hproj_sq]
        exact sq_le_sq'
          (by linarith [norm_nonneg ((radFinSpanL2 N).starProjection g₂), norm_nonneg g₂])
          (le_trans ((radFinSpanL2 N).starProjection.le_opNorm g₂)
            (mul_le_of_le_one_left (norm_nonneg g₂) (radFinSpanL2 N).starProjection_norm_le))
      let u : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨c, memℓp_gen hc_l2⟩
      obtain ⟨eRad, heRad⟩ := l2EquivRadSubspace hp
      let z : radSubspace p := eRad u
      have htend_Lp : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, c n • radLp p n)
          atTop (𝓝 z.1) := by
        have hcomp := ((radSubspace p).subtypeL.continuous.tendsto z).comp
          ((eRad.continuous.tendsto u).comp
            (lp.hasSum_single (p := (2 : ℝ≥0∞)) (by norm_num) u).tendsto_sum_nat)
        refine hcomp.congr fun N ↦ ?_
        change (radSubspace p).subtype (eRad (∑ n ∈ Finset.range N,
          lp.single (2 : ℝ≥0∞) n (c n))) = _
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        conv_lhs =>
          rw [← mul_one (c n), ← smul_eq_mul, lp.single_smul, map_smul, map_smul]
        change c n • (eRad (lp.single (2 : ℝ≥0∞) n (1 : ℝ)) :
          Lp ℝ (ENNReal.ofReal p) volume) = c n • radLp p n
        rw [heRad n]
      let incl := lpInclusionCLM h2le
      have htend_L2_z : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, c n • radL2 n)
          atTop (𝓝 (incl z.1)) := by
        refine ((incl.continuous.tendsto z.1).comp htend_Lp).congr fun N ↦ ?_
        dsimp only [Function.comp_apply]
        rw [map_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [map_smul]; congr 1
        exact Lp.ext (((Lp.memLp (radLp p n)).mono_exponent h2le).coeFn_toLp.trans
          ((BRS.coeFn_romegaHaarLp (ENNReal.ofReal p) (n + 1) BRS.DyadicIdx.root).trans
            (BRS.memLp_romegaHaarFun 2 (n + 1) BRS.DyadicIdx.root).coeFn_toLp.symm))
      have hz2_eq : incl z.1 = radProjL2 g₂ := tendsto_nhds_unique htend_L2_z
        ((starProjection_radFinSpanL2_tendsto g₂).congr fun N ↦ starProjection_radFinSpanL2_eq N g₂)
      have hQ_eq : Q f = z.1 := by
        apply Lp.ext
        filter_upwards [hQf, ((Lp.memLp z.1).mono_exponent h2le).coeFn_toLp] with t ht1 ht2
        rw [ht1, ← hz2_eq]; exact ht2
      rw [hQ_eq]; exact z.2
    rintro _ ⟨g, rfl⟩
    have hg_cl : g ∈ closure (lpTwoSubmodule (E := ℝ) (p := ENNReal.ofReal p)
        (μ := (volume : Measure unitInterval)) : Set _) := by
      rw [(dense_lpTwoSubmodule ENNReal.ofReal_ne_top).closure_eq]; trivial
    exact (hclosed.preimage Q.continuous).closure_subset_iff.mpr hmem_int hg_cl
  · refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨n, rfl⟩
      refine ⟨radLp p n, Lp.ext ?_⟩
      have hfp : MemLp (radL2 n : unitInterval → ℝ) (ENNReal.ofReal p) volume :=
        (BRS.memLp_romegaHaarFun (ENNReal.ofReal p) (n + 1) BRS.DyadicIdx.root).ae_eq
          (BRS.memLp_romegaHaarFun 2 (n + 1) BRS.DyadicIdx.root).coeFn_toLp.symm
      have h_eq : hfp.toLp (radL2 n : unitInterval → ℝ) = radLp p n :=
        Lp.ext (hfp.coeFn_toLp.trans ((BRS.memLp_romegaHaarFun 2 (n + 1)
          BRS.DyadicIdx.root).coeFn_toLp.trans (BRS.coeFn_romegaHaarLp (ENNReal.ofReal p)
            (n + 1) BRS.DyadicIdx.root).symm))
      have hPfix : radProjL2 (radL2 n) = radL2 n :=
        radSpanL2.starProjection_eq_self_iff.mpr
          (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩))
      have hQapp := hP.extendLp_apply_of_memLp ENNReal.ofReal_ne_top (radL2 n) hfp
      rw [h_eq, hPfix] at hQapp
      exact hQapp.trans ((BRS.memLp_romegaHaarFun 2 (n + 1) BRS.DyadicIdx.root).coeFn_toLp.trans
        (BRS.coeFn_romegaHaarLp (ENNReal.ofReal p) (n + 1) BRS.DyadicIdx.root).symm)
    · have hid : Q.comp Q = Q := hP.extendLp_comp_self ENNReal.ofReal_ne_top
      have heq : (LinearMap.range Q.toLinearMap :
          Set (Lp ℝ (ENNReal.ofReal p) (volume : Measure unitInterval))) = {x | Q x = x} := by
        ext x; exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ DFunLike.congr_fun hid y, fun hx ↦ ⟨x, hx⟩⟩
      change IsClosed (LinearMap.range Q.toLinearMap :
        Set (Lp ℝ (ENNReal.ofReal p) (volume : Measure unitInterval)))
      rw [heq]; exact isClosed_eq Q.continuous continuous_id

private lemma isOrthogComplemented_radSubspace {p : ℝ} [Fact (1 ≤ p)] (hp : 2 < p) :
    IsOrthogComplemented (ENNReal.ofReal p) (7.35 * (p / Real.log p)) (radSubspace p) := by
  have hconst : rosenthalSymmetricConst p = 7.35 * (p / Real.log p) := by
    rw [rosenthalSymmetricConst_def]; norm_num
  have hP : IsLpBoundedOrthogProj (ENNReal.ofReal p) (7.35 * (p / Real.log p)) radProjL2 := by
    rw [← hconst]; exact isLpBoundedOrthogProj_radProjL2 hp
  refine ⟨Submodule.isClosed_topologicalClosure _, ENNReal.ofReal_ne_top, radProjL2, hP, ?_⟩
  rw [hP.extendLp_eq_of_eq (isLpBoundedOrthogProj_radProjL2 hp) ENNReal.ofReal_ne_top]
  exact (range_extendLp_radProjL2 hp).symm

private theorem romegaZeroSubspaceEquivProdL2 {p : ℝ} [Fact (1 ≤ p)] (hp : 2 < p) :
    ∃ W : Type, ∃ (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W),
      Nonempty (BRS.romegaZeroSubspace (ENNReal.ofReal p) ≃L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 × W) := by
  have hRad := isOrthogComplemented_radSubspace hp
  let Qrad := hRad.orthogProjLp
  let Q : BRS.romegaZeroSubspace (ENNReal.ofReal p) →L[ℝ]
      BRS.romegaZeroSubspace (ENNReal.ofReal p) :=
    (Qrad.comp (BRS.romegaZeroSubspace (ENNReal.ofReal p)).subtypeL).codRestrict _ fun x ↦
      radSubspace_le_romegaZero p (hRad.orthogProjLp_mem x.1)
  have hQ_idem : Q.comp Q = Q := by
    ext1 x; apply Subtype.ext
    change Qrad (Qrad x.1) = Qrad x.1
    exact DFunLike.congr_fun hRad.orthogProjLp_comp_self x.1
  have hQ_range : LinearMap.range Q.toLinearMap ≃L[ℝ] radSubspace p := by
    let toRadLM : LinearMap.range Q.toLinearMap →ₗ[ℝ] radSubspace p :=
      { toFun := fun y ↦ ⟨y.1.1, by
          rcases y.2 with ⟨x, hx⟩; rw [← hx]; exact hRad.orthogProjLp_mem x.1⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let toRad : LinearMap.range Q.toLinearMap →L[ℝ] radSubspace p :=
      toRadLM.mkContinuous 1 fun y ↦ by rw [one_mul]; exact le_rfl
    let ofRadLM : radSubspace p →ₗ[ℝ] LinearMap.range Q.toLinearMap :=
      { toFun := fun z ↦ ⟨⟨z.1, radSubspace_le_romegaZero p z.2⟩,
          ⟨⟨z.1, radSubspace_le_romegaZero p z.2⟩,
            Subtype.ext (hRad.orthogProjLp_apply_of_mem z.2)⟩⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let ofRad : radSubspace p →L[ℝ] LinearMap.range Q.toLinearMap :=
      ofRadLM.mkContinuous 1 fun z ↦ by rw [one_mul]; exact le_rfl
    exact ContinuousLinearEquiv.equivOfInverse toRad ofRad
      (fun _ ↦ rfl) (fun _ ↦ rfl)
  obtain ⟨eRad, _⟩ := l2EquivRadSubspace hp
  refine ⟨LinearMap.ker Q.toLinearMap, inferInstance, inferInstance,
    ⟨(equivRangeProdKer Q hQ_idem).trans
      (ContinuousLinearEquiv.prodCongr (hQ_range.trans eRad.symm)
        (ContinuousLinearEquiv.refl ℝ _))⟩⟩

private def natEquivSumNat : ℕ ≃ ℕ ⊕ ℕ where
  toFun n := if Even n then Sum.inl (n / 2) else Sum.inr (n / 2)
  invFun
    | Sum.inl k => 2 * k
    | Sum.inr k => 2 * k + 1
  left_inv n := by
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · simp
    · simp only [Nat.not_even_two_mul_add_one, ↓reduceIte]; omega
  right_inv := by
    rintro (k | k)
    · simp
    · simp only [Nat.not_even_two_mul_add_one, ↓reduceIte]; congr 1; omega

private lemma memℓp_sumElim_l2 (x : lp (fun _ : ℕ ↦ ℝ) 2 × lp (fun _ : ℕ ↦ ℝ) 2) :
    Memℓp (fun n ↦ Sum.elim x.1 x.2 (natEquivSumNat n)) 2 := by
  refine memℓp_gen (summable_of_sum_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
    (c := ∑' k, ‖x.1 k‖ ^ (2 : ℝ≥0∞).toReal + ∑' k, ‖x.2 k‖ ^ (2 : ℝ≥0∞).toReal) fun s ↦ ?_)
  have hs1 : Summable (fun k ↦ ‖x.1 k‖ ^ (2 : ℝ≥0∞).toReal) :=
    (lp.memℓp x.1).summable (by norm_num)
  have hs2 : Summable (fun k ↦ ‖x.2 k‖ ^ (2 : ℝ≥0∞).toReal) :=
    (lp.memℓp x.2).summable (by norm_num)
  let s1 : Finset ℕ := s.image (fun n ↦ n / 2)
  have hsub : s ⊆ s1.image (fun k ↦ 2 * k) ∪ s1.image (fun k ↦ 2 * k + 1) := by
    intro n hn
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k, Finset.mem_image.mpr
        ⟨2 * k, hn, by omega⟩, rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_image.mpr
        ⟨2 * k + 1, hn, by omega⟩, rfl⟩)
  have hdisj : Disjoint (s1.image (fun k ↦ 2 * k)) (s1.image (fun k ↦ 2 * k + 1)) := by
    rw [Finset.disjoint_left]
    rintro _ h1 h2
    rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
    omega
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun _ _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)).trans ?_
  rw [Finset.sum_union hdisj]
  refine add_le_add ?_ ?_
  · rw [Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
    refine (Finset.sum_le_sum fun k _ ↦ le_of_eq ?_).trans
      (hs1.sum_le_tsum s1 (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _))
    rw [show natEquivSumNat (2 * k) = Sum.inl k from natEquivSumNat.right_inv (Sum.inl k)]; rfl
  · rw [Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
    refine (Finset.sum_le_sum fun k _ ↦ le_of_eq ?_).trans
      (hs2.sum_le_tsum s1 (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _))
    rw [show natEquivSumNat (2 * k + 1) = Sum.inr k from natEquivSumNat.right_inv (Sum.inr k)]; rfl

private lemma memℓp_even_l2 (y : lp (fun _ : ℕ ↦ ℝ) 2) :
    Memℓp (fun k ↦ y (2 * k)) 2 :=
  memℓp_gen (((lp.memℓp y).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) :
    Summable (fun k ↦ ‖y k‖ ^ (2 : ℝ≥0∞).toReal)).comp_injective fun _ _ h ↦ by omega)

private lemma memℓp_odd_l2 (y : lp (fun _ : ℕ ↦ ℝ) 2) :
    Memℓp (fun k ↦ y (2 * k + 1)) 2 :=
  memℓp_gen (((lp.memℓp y).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) :
    Summable (fun k ↦ ‖y k‖ ^ (2 : ℝ≥0∞).toReal)).comp_injective fun _ _ h ↦ by omega)

private def l2ProdL2_toFun (x : lp (fun _ : ℕ ↦ ℝ) 2 × lp (fun _ : ℕ ↦ ℝ) 2) :
    lp (fun _ : ℕ ↦ ℝ) 2 :=
  ⟨fun n ↦ Sum.elim x.1 x.2 (natEquivSumNat n), memℓp_sumElim_l2 x⟩

private lemma l2ProdL2_toFun_apply (x : lp (fun _ : ℕ ↦ ℝ) 2 × lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) :
    l2ProdL2_toFun x n = Sum.elim x.1 x.2 (natEquivSumNat n) := rfl

private def l2ProdL2_toL2 :
    (lp (fun _ : ℕ ↦ ℝ) 2 × lp (fun _ : ℕ ↦ ℝ) 2) →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  let lm : (lp (fun _ : ℕ ↦ ℝ) 2 × lp (fun _ : ℕ ↦ ℝ) 2) →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
    { toFun := l2ProdL2_toFun
      map_add' := fun x y ↦ by
        ext n
        rw [lp.coeFn_add, Pi.add_apply, l2ProdL2_toFun_apply, l2ProdL2_toFun_apply,
          l2ProdL2_toFun_apply]
        rcases natEquivSumNat n with k | k <;>
          simp only [Sum.elim_inl, Sum.elim_inr, Prod.fst_add, Prod.snd_add, lp.coeFn_add,
            Pi.add_apply]
      map_smul' := fun c x ↦ by
        ext n
        rw [RingHom.id_apply, lp.coeFn_smul, Pi.smul_apply, l2ProdL2_toFun_apply,
          l2ProdL2_toFun_apply]
        rcases natEquivSumNat n with k | k
        · change (c • x.1 : lp (fun _ : ℕ ↦ ℝ) 2) k = c • x.1 k
          rw [lp.coeFn_smul, Pi.smul_apply]
        · change (c • x.2 : lp (fun _ : ℕ ↦ ℝ) 2) k = c • x.2 k
          rw [lp.coeFn_smul, Pi.smul_apply] }
  lm.mkContinuous 2 fun x ↦ by
    have h2r : (2 : ℝ≥0∞).toReal = 2 := rfl
    have hsq : ‖l2ProdL2_toFun x‖ ^ (2 : ℝ≥0∞).toReal =
        ‖x.1‖ ^ (2 : ℝ≥0∞).toReal + ‖x.2‖ ^ (2 : ℝ≥0∞).toReal := by
      rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num),
        lp.norm_eq_tsum_rpow (by norm_num)]
      simp only [h2r, one_div]
      rw [← Real.rpow_mul (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
        ← Real.rpow_mul (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
        ← Real.rpow_mul (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
        inv_mul_cancel₀ two_ne_zero, Real.rpow_one, Real.rpow_one, Real.rpow_one]
      have hs1 : Summable (fun k ↦ ‖x.1 k‖ ^ (2 : ℝ)) := by
        simpa only [h2r] using (lp.memℓp x.1).summable (by norm_num)
      have hs2 : Summable (fun k ↦ ‖x.2 k‖ ^ (2 : ℝ)) := by
        simpa only [h2r] using (lp.memℓp x.2).summable (by norm_num)
      exact (Equiv.tsum_eq natEquivSumNat (fun z ↦ ‖Sum.elim x.1 x.2 z‖ ^ (2 : ℝ))).trans
        (hs1.hasSum.sum hs2.hasSum).tsum_eq
    rw [h2r] at hsq
    have hsq_nat : ‖l2ProdL2_toFun x‖ ^ 2 = ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 := by
      simpa only [Real.rpow_two] using hsq
    have h1 : ‖x.1‖ ^ 2 ≤ ‖x‖ ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg x.1, norm_nonneg x]) (norm_fst_le x)
    have h2 : ‖x.2‖ ^ 2 ≤ ‖x‖ ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg x.2, norm_nonneg x]) (norm_snd_le x)
    have h3 : ‖l2ProdL2_toFun x‖ ^ 2 ≤ (2 * ‖x‖) ^ 2 := by
      calc ‖l2ProdL2_toFun x‖ ^ 2
          = ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 := hsq_nat
        _ ≤ ‖x‖ ^ 2 + ‖x‖ ^ 2 := add_le_add h1 h2
        _ ≤ (2 * ‖x‖) ^ 2 := by
          have h0 : 0 ≤ ‖x‖ ^ 2 := sq_nonneg ‖x‖
          linarith [show (2 * ‖x‖) ^ 2 = 4 * ‖x‖ ^ 2 by ring]
    change ‖l2ProdL2_toFun x‖ ≤ 2 * ‖x‖
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp h3

private lemma l2ProdL2_toL2_apply (x : lp (fun _ : ℕ ↦ ℝ) 2 × lp (fun _ : ℕ ↦ ℝ) 2) :
    l2ProdL2_toL2 x = l2ProdL2_toFun x := rfl

private def l2ProdL2_ofFun (y : lp (fun _ : ℕ ↦ ℝ) 2) :
    lp (fun _ : ℕ ↦ ℝ) 2 × lp (fun _ : ℕ ↦ ℝ) 2 :=
  (⟨fun k ↦ y (2 * k), memℓp_even_l2 y⟩, ⟨fun k ↦ y (2 * k + 1), memℓp_odd_l2 y⟩)

private def l2ProdL2_ofL2 :
    lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] (lp (fun _ : ℕ ↦ ℝ) 2 × lp (fun _ : ℕ ↦ ℝ) 2) :=
  let lm : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] (lp (fun _ : ℕ ↦ ℝ) 2 × lp (fun _ : ℕ ↦ ℝ) 2) :=
    { toFun := l2ProdL2_ofFun
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  lm.mkContinuous 1 fun y ↦ by
    rw [one_mul]; refine max_le ?_ ?_
    · rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
      exact Real.rpow_le_rpow (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        (Summable.tsum_le_tsum_of_inj (fun k ↦ 2 * k) (fun (a b : ℕ) (h : 2 * a = 2 * b) ↦ by omega)
          (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (fun _ ↦ le_rfl)
          ((memℓp_even_l2 y).summable (by norm_num)) ((lp.memℓp y).summable (by norm_num)))
        (by norm_num)
    · rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
      exact Real.rpow_le_rpow (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        (Summable.tsum_le_tsum_of_inj (fun k ↦ 2 * k + 1)
          (fun (a b : ℕ) (h : 2 * a + 1 = 2 * b + 1) ↦ by omega)
          (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (fun _ ↦ le_rfl)
          ((memℓp_odd_l2 y).summable (by norm_num)) ((lp.memℓp y).summable (by norm_num)))
        (by norm_num)

private lemma l2ProdL2_ofL2_apply (y : lp (fun _ : ℕ ↦ ℝ) 2) :
    l2ProdL2_ofL2 y = l2ProdL2_ofFun y := rfl

private def l2ProdL2EquivL2 :
    (lp (fun _ : ℕ ↦ ℝ) 2 × lp (fun _ : ℕ ↦ ℝ) 2) ≃L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  ContinuousLinearEquiv.equivOfInverse l2ProdL2_toL2 l2ProdL2_ofL2
    (fun x ↦ by
      rw [l2ProdL2_toL2_apply, l2ProdL2_ofL2_apply]
      apply Prod.ext <;> ext k
      · change Sum.elim x.1 x.2 (natEquivSumNat (2 * k)) = x.1 k
        rw [show natEquivSumNat (2 * k) = Sum.inl k from natEquivSumNat.right_inv (Sum.inl k)]; rfl
      · change Sum.elim x.1 x.2 (natEquivSumNat (2 * k + 1)) = x.2 k
        rw [show natEquivSumNat (2 * k + 1) = Sum.inr k from
          natEquivSumNat.right_inv (Sum.inr k)]; rfl)
    (fun y ↦ by
      rw [l2ProdL2_ofL2_apply, l2ProdL2_toL2_apply]
      ext n
      change Sum.elim (fun k ↦ y (2 * k)) (fun k ↦ y (2 * k + 1)) (natEquivSumNat n) = y n
      rcases Nat.even_or_odd' n with ⟨k, hk | hk⟩
      · rw [show natEquivSumNat n = Sum.inl k from by
          rw [hk]; exact natEquivSumNat.right_inv (Sum.inl k), Sum.elim_inl, ← hk]
      · rw [show natEquivSumNat n = Sum.inr k from by
          rw [hk]; exact natEquivSumNat.right_inv (Sum.inr k), Sum.elim_inr, ← hk])

/-- **Proposition 4.8 (`\label{isomorphic romegap rosenthal}`, `R_omega_p.tex:713-718`)**:
for every `2 < p < ∞`, the mean-zero Bourgain–Rosenthal–Schechtman space `R_ω^{p,0}` is
isomorphic to Rosenthal's space `X_p`. -/
theorem romegaZeroSubspace_equiv_rosenthalXp {p : ℝ} (hp : 2 < p) [Fact (1 ≤ p)] :
    Nonempty (BRS.romegaZeroSubspace (ENNReal.ofReal p) ≃L[ℝ] RosenthalXp p) := by
  obtain ⟨W, _, _, ⟨eW⟩⟩ := romegaZeroSubspaceEquivProdL2 hp
  let eX := rosenthalXpEquivRomegaZeroProdL2 hp
  exact ⟨((((eW.trans
    (ContinuousLinearEquiv.prodCongr l2ProdL2EquivL2.symm (ContinuousLinearEquiv.refl ℝ _))).trans
    (ContinuousLinearEquiv.prodAssoc ℝ _ _ _)).trans
    (ContinuousLinearEquiv.prodCongr (ContinuousLinearEquiv.refl ℝ _) eW.symm)).trans
    (ContinuousLinearEquiv.prodComm ℝ _ _)).trans eX.symm⟩

private def realProdL2Fun (x : ℝ × lp (fun _ : ℕ ↦ ℝ) 2) : ℕ → ℝ
  | 0 => x.1
  | k + 1 => x.2 k

private lemma memℓp_realProdL2 (x : ℝ × lp (fun _ : ℕ ↦ ℝ) 2) :
    Memℓp (realProdL2Fun x) 2 :=
  memℓp_gen ((summable_nat_add_iff 1).mp (by
    simpa only [realProdL2Fun] using
      (lp.memℓp x.2).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)))

private lemma memℓp_tail_l2 (y : lp (fun _ : ℕ ↦ ℝ) 2) :
    Memℓp (fun k : ℕ ↦ y (k + 1)) 2 :=
  memℓp_gen (((lp.memℓp y).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) :
    Summable (fun k ↦ ‖y k‖ ^ (2 : ℝ≥0∞).toReal)).comp_injective Nat.succ_injective)

private def realProdL2_toFun (x : ℝ × lp (fun _ : ℕ ↦ ℝ) 2) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  ⟨realProdL2Fun x, memℓp_realProdL2 x⟩

private def realProdL2_toL2 :
    (ℝ × lp (fun _ : ℕ ↦ ℝ) 2) →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  let lm : (ℝ × lp (fun _ : ℕ ↦ ℝ) 2) →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
    { toFun := realProdL2_toFun
      map_add' := fun _ _ ↦ by ext (_ | k) <;> rfl
      map_smul' := fun _ _ ↦ by ext (_ | k) <;> rfl }
  lm.mkContinuous 2 fun x ↦ by
    have h2r : (2 : ℝ≥0∞).toReal = 2 := rfl
    have hsq : ‖realProdL2_toFun x‖ ^ (2 : ℝ≥0∞).toReal =
        ‖x.1‖ ^ (2 : ℝ≥0∞).toReal + ‖x.2‖ ^ (2 : ℝ≥0∞).toReal := by
      rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
      simp only [h2r, one_div]
      rw [← Real.rpow_mul (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
        ← Real.rpow_mul (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
        inv_mul_cancel₀ two_ne_zero, Real.rpow_one, Real.rpow_one]
      have hs_to : Summable (fun n : ℕ ↦ ‖realProdL2_toFun x n‖ ^ (2 : ℝ)) := by
        change Summable (fun n : ℕ ↦ ‖realProdL2Fun x n‖ ^ (2 : ℝ))
        simpa only [h2r] using (memℓp_realProdL2 x).summable (by norm_num)
      rw [← hs_to.sum_add_tsum_nat_add 1]
      simp [realProdL2_toFun, realProdL2Fun]
    rw [h2r] at hsq
    have hsq_nat : ‖realProdL2_toFun x‖ ^ 2 = ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 := by
      simpa only [Real.rpow_two] using hsq
    have h1 : ‖x.1‖ ^ 2 ≤ ‖x‖ ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg x.1, norm_nonneg x]) (norm_fst_le x)
    have h2 : ‖x.2‖ ^ 2 ≤ ‖x‖ ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg x.2, norm_nonneg x]) (norm_snd_le x)
    have h3 : ‖realProdL2_toFun x‖ ^ 2 ≤ (2 * ‖x‖) ^ 2 := by
      calc ‖realProdL2_toFun x‖ ^ 2
          = ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 := hsq_nat
        _ ≤ ‖x‖ ^ 2 + ‖x‖ ^ 2 := add_le_add h1 h2
        _ ≤ (2 * ‖x‖) ^ 2 := by
          have h0 : 0 ≤ ‖x‖ ^ 2 := sq_nonneg ‖x‖
          linarith [show (2 * ‖x‖) ^ 2 = 4 * ‖x‖ ^ 2 by ring]
    change ‖realProdL2_toFun x‖ ≤ 2 * ‖x‖
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp h3

private lemma realProdL2_toL2_apply (x : ℝ × lp (fun _ : ℕ ↦ ℝ) 2) :
    realProdL2_toL2 x = realProdL2_toFun x := rfl

private def realProdL2_ofFun (y : lp (fun _ : ℕ ↦ ℝ) 2) : ℝ × lp (fun _ : ℕ ↦ ℝ) 2 :=
  (y 0, ⟨fun k ↦ y (k + 1), memℓp_tail_l2 y⟩)

private def realProdL2_ofL2 :
    lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] (ℝ × lp (fun _ : ℕ ↦ ℝ) 2) :=
  let lm : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] (ℝ × lp (fun _ : ℕ ↦ ℝ) 2) :=
    { toFun := realProdL2_ofFun
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  lm.mkContinuous 1 fun y ↦ by
    rw [one_mul]; refine max_le (lp.norm_apply_le_norm (by norm_num) y 0) ?_
    rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
    exact Real.rpow_le_rpow (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (Summable.tsum_le_tsum_of_inj Nat.succ Nat.succ_injective
        (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (fun _ ↦ le_rfl)
        ((memℓp_tail_l2 y).summable (by norm_num)) ((lp.memℓp y).summable (by norm_num)))
      (by norm_num)

private lemma realProdL2_ofL2_apply (y : lp (fun _ : ℕ ↦ ℝ) 2) :
    realProdL2_ofL2 y = realProdL2_ofFun y := rfl

private def realProdL2EquivL2 :
    (ℝ × lp (fun _ : ℕ ↦ ℝ) 2) ≃L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  ContinuousLinearEquiv.equivOfInverse realProdL2_toL2 realProdL2_ofL2
    (fun x ↦ by
      rw [realProdL2_toL2_apply, realProdL2_ofL2_apply]
      exact Prod.ext rfl (by ext k; rfl))
    (fun y ↦ by
      rw [realProdL2_ofL2_apply, realProdL2_toL2_apply]
      ext (_ | k) <;> rfl)

private lemma coeFn_haarConstLp_ae (p : ℝ≥0∞) :
    (BRS.haarConstLp p : unitInterval → ℝ) =ᵐ[volume] fun _ ↦ 1 :=
  ((TauCeti.unitInterval.memLp_haarFun p 0).coeFn_toLp).trans
    (Eventually.of_forall fun _ ↦ by simp [TauCeti.unitInterval.haarFun_zero])

private def romegaSubspaceEquivRealProdRomegaZero (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    BRS.romegaSubspace p ≃L[ℝ] ℝ × BRS.romegaZeroSubspace p := by
  let Q0 : Lp ℝ p (volume : Measure unitInterval) →L[ℝ] Lp ℝ p (volume : Measure unitInterval) :=
    ContinuousLinearMap.id ℝ _ - (BRS.integralLpCLM p).smulRight (BRS.haarConstLp p)
  have hQ0_const : Q0 (BRS.haarConstLp p) = 0 := by
    simp only [Q0, sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, BRS.integralLpCLM_apply]
    have hint : ∫ t, (BRS.haarConstLp p : unitInterval → ℝ) t = 1 := by
      rw [integral_congr_ae (coeFn_haarConstLp_ae p), integral_const]; simp
    rw [hint, one_smul, sub_self]
  have hQ0_mem : ∀ f : BRS.romegaSubspace p, Q0 f.1 ∈ BRS.romegaZeroSubspace p := by
    have hle : BRS.romegaSubspace p ≤ (BRS.romegaZeroSubspace p).comap Q0.toLinearMap := by
      rw [BRS.romegaSubspace_def]
      refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
        ((BRS.isClosed_romegaZeroSubspace p).preimage Q0.continuous)
      rintro _ (rfl | ⟨x, rfl⟩)
      · change Q0 (BRS.haarConstLp p) ∈ BRS.romegaZeroSubspace p
        rw [hQ0_const]; exact Submodule.zero_mem _
      · change Q0 (BRS.romegaHaarLp p x.level x.interval) ∈ BRS.romegaZeroSubspace p
        have hint : ∫ t, (BRS.romegaHaarLp p x.level x.interval : unitInterval → ℝ) t = 0 := by
          rw [integral_congr_ae (BRS.coeFn_romegaHaarLp p x.level x.interval)]
          exact BRS.integral_romegaHaarFun x.level x.interval
        simp only [Q0, sub_apply, ContinuousLinearMap.id_apply,
          ContinuousLinearMap.smulRight_apply, BRS.integralLpCLM_apply, hint, zero_smul, sub_zero]
        exact BRS.romegaHaarLp_mem_romegaZeroSubspace p x
    exact fun f ↦ hle f.2
  let toProd : BRS.romegaSubspace p →L[ℝ] ℝ × BRS.romegaZeroSubspace p :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ (BRS.integralLpCLM p f.1, ⟨Q0 f.1, hQ0_mem f⟩)
        map_add' := fun f g ↦ Prod.ext (map_add _ _ _) (Subtype.ext (map_add Q0 _ _))
        map_smul' := fun c f ↦ Prod.ext (map_smul _ _ _) (Subtype.ext (map_smul Q0 _ _)) }
      (max ‖BRS.integralLpCLM p‖ ‖Q0‖) fun f ↦
        max_le ((BRS.integralLpCLM p).le_opNorm f.1 |>.trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
          ((Q0.le_opNorm f.1).trans
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
  let ofProd : ℝ × BRS.romegaZeroSubspace p →L[ℝ] BRS.romegaSubspace p :=
    LinearMap.mkContinuous
      { toFun := fun x ↦ ⟨x.1 • BRS.haarConstLp p + x.2.1,
          (BRS.romegaSubspace p).add_mem
            ((BRS.romegaSubspace p).smul_mem x.1 (BRS.haarConstLp_mem_romegaSubspace p))
            (BRS.romegaZeroSubspace_le_romegaSubspace p x.2.2)⟩
        map_add' := fun x y ↦ Subtype.ext (by simp [add_smul]; abel)
        map_smul' := fun c x ↦ Subtype.ext (by simp [smul_add, smul_smul]) }
      (‖BRS.haarConstLp p‖ + 1) fun x ↦ by
        have h1 : ‖x.1 • BRS.haarConstLp p + x.2.1‖ ≤ ‖x.1‖ * ‖BRS.haarConstLp p‖ + ‖x.2‖ :=
          (norm_add_le _ _).trans (by rw [norm_smul]; rfl)
        have hx1 : ‖x.1‖ ≤ ‖x‖ := le_max_left _ _
        have hx2 : ‖x.2‖ ≤ ‖x‖ := le_max_right _ _
        exact h1.trans ((add_le_add (mul_le_mul_of_nonneg_right hx1 (norm_nonneg _)) hx2).trans_eq
          (by ring))
  refine ContinuousLinearEquiv.equivOfInverse toProd ofProd (fun f ↦ Subtype.ext ?_) (fun x ↦ ?_)
  · change BRS.integralLpCLM p f.1 • BRS.haarConstLp p +
      (f.1 - BRS.integralLpCLM p f.1 • BRS.haarConstLp p) = f.1
    abel
  · have h1 : ∫ t, (BRS.haarConstLp p : unitInterval → ℝ) t = 1 := by
      rw [integral_congr_ae (coeFn_haarConstLp_ae p), integral_const]; simp
    have h2 : ∫ t, (x.2.1 : unitInterval → ℝ) t = 0 :=
      (BRS.mem_lpZero p).mp (BRS.romegaZeroSubspace_le_lpZero p x.2.2)
    have hint : BRS.integralLpCLM p (x.1 • BRS.haarConstLp p + x.2.1) = x.1 := by
      rw [map_add, map_smul, BRS.integralLpCLM_apply, BRS.integralLpCLM_apply, h1, h2,
        smul_eq_mul, mul_one, add_zero]
    refine Prod.ext hint (Subtype.ext ?_)
    change (x.1 • BRS.haarConstLp p + x.2.1) -
      BRS.integralLpCLM p (x.1 • BRS.haarConstLp p + x.2.1) • BRS.haarConstLp p = x.2.1
    rw [hint]; abel

/-- **Proposition 4.8 (`\label{isomorphic romegap rosenthal}`, `R_omega_p.tex:713-718`)**:
for every `2 < p < ∞`, the full Bourgain–Rosenthal–Schechtman space `R_ω^p` is isomorphic to
Rosenthal's space `X_p`. -/
theorem romegaSubspace_equiv_rosenthalXp {p : ℝ} (hp : 2 < p) [Fact (1 ≤ p)] :
    Nonempty (BRS.romegaSubspace (ENNReal.ofReal p) ≃L[ℝ] RosenthalXp p) := by
  obtain ⟨e0⟩ := romegaZeroSubspace_equiv_rosenthalXp hp
  let eX := rosenthalXpEquivRomegaZeroProdL2 hp
  exact ⟨((((((romegaSubspaceEquivRealProdRomegaZero (ENNReal.ofReal p)).trans
    (ContinuousLinearEquiv.prodCongr (ContinuousLinearEquiv.refl ℝ _) (e0.trans eX))).trans
    (ContinuousLinearEquiv.prodAssoc ℝ _ _ _).symm).trans
    (ContinuousLinearEquiv.prodCongr (ContinuousLinearEquiv.prodComm ℝ _ _)
      (ContinuousLinearEquiv.refl ℝ _))).trans
    (ContinuousLinearEquiv.prodAssoc ℝ _ _ _)).trans
    (ContinuousLinearEquiv.prodCongr (ContinuousLinearEquiv.refl ℝ _) realProdL2EquivL2)).trans
    eX.symm⟩

end PelczynskiRomega

/-! ### Part 4: Hilbert-space equivalence `R_ω^{2,0} ≃L[ℝ] ℓ_2` -/

section HilbertRomegaTwo

private def romegaOrthoVec (n : ℕ) : BRS.romegaZeroSubspace 2 :=
  let x := BRS.DOmegaIdx.toNatEquiv.symm n
  (x.interval.measure ^ (-1 / 2 : ℝ)) • BRS.romegaHaarZero 2 x

private lemma orthonormal_romegaOrthoVec : Orthonormal ℝ romegaOrthoVec := by
  rw [orthonormal_iff_ite]; intro m n
  let x := BRS.DOmegaIdx.toNatEquiv.symm m
  let y := BRS.DOmegaIdx.toNatEquiv.symm n
  rw [Submodule.coe_inner]
  simp only [romegaOrthoVec, Submodule.coe_smul, BRS.coe_romegaHaarZero, inner_smul_left,
    inner_smul_right, starRingEnd_apply, star_trivial]
  have hxy_inner : ⟪BRS.romegaHaarLp 2 x.level x.interval,
      BRS.romegaHaarLp 2 y.level y.interval⟫_ℝ = if x = y then x.interval.measure else 0 := by
    rw [L2.inner_def, integral_congr_ae (by
      filter_upwards [BRS.coeFn_romegaHaarLp 2 x.level x.interval,
        BRS.coeFn_romegaHaarLp 2 y.level y.interval] with t h1 h2
      change inner ℝ ((BRS.romegaHaarLp 2 x.level x.interval : unitInterval → ℝ) t)
        ((BRS.romegaHaarLp 2 y.level y.interval : unitInterval → ℝ) t) =
        BRS.romegaHaarFun y.level y.interval t * BRS.romegaHaarFun x.level x.interval t
      rw [h1, h2, RCLike.inner_apply, conj_trivial])]
    by_cases hlev : x.level = y.level
    · rw [hlev, BRS.integral_romegaHaarFun_mul_same]
      split_ifs with hij hxy hxy
      · rw [hxy]
      · exact absurd (BRS.DOmegaIdx.ext hlev hij.symm) hxy
      · exact absurd (congrArg BRS.DOmegaIdx.interval hxy).symm hij
      · rfl
    · have hne : x ≠ y := fun h ↦ hlev (congrArg BRS.DOmegaIdx.level h)
      rw [ite_eq_right hne, BRS.integral_romegaHaarFun_mul_ne (Ne.symm hlev)]
  rw [hxy_inner]
  by_cases hmn : m = n
  · subst hmn
    rw [ite_eq_left rfl, ite_eq_left rfl]
    have hpos : 0 < x.interval.measure := x.interval.measure_pos
    change x.interval.measure ^ (-1 / 2 : ℝ) *
      (x.interval.measure ^ (-1 / 2 : ℝ) * x.interval.measure) = 1
    rw [← mul_assoc, ← Real.rpow_add hpos, show (-1 / 2 : ℝ) + -1 / 2 = -1 by norm_num,
      Real.rpow_neg_one, inv_mul_cancel₀ hpos.ne']
  · have hxy : x ≠ y := fun h ↦ hmn (BRS.DOmegaIdx.toNatEquiv.symm.injective h)
    rw [ite_eq_right hmn, ite_eq_right hxy]
    simp only [mul_zero]

/-- Hilbert-space isomorphism `R_ω^{2,0} ≃L[ℝ] ℓ_2`. -/
theorem romegaZeroSubspace_two_equiv_l2 :
    Nonempty (BRS.romegaZeroSubspace 2 ≃L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) := by
  have hsp : ⊤ ≤ (Submodule.span ℝ (Set.range romegaOrthoVec)).topologicalClosure := by
    rintro ⟨f, hf⟩ _; clear ‹True›
    have hsub : Submodule.span ℝ (Set.range fun x : BRS.DOmegaIdx ↦
        BRS.romegaHaarLp 2 x.level x.interval) ≤
        Submodule.map (BRS.romegaZeroSubspace 2).subtype
          (Submodule.span ℝ (Set.range romegaOrthoVec)) := by
      refine Submodule.span_le.mpr ?_; rintro _ ⟨x, rfl⟩
      let n := BRS.DOmegaIdx.toNatEquiv x
      have hn : BRS.DOmegaIdx.toNatEquiv.symm n = x := BRS.DOmegaIdx.toNatEquiv.symm_apply_apply x
      refine ⟨x.interval.measure ^ (1 / 2 : ℝ) • romegaOrthoVec n,
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩), ?_⟩
      rw [map_smul, Submodule.subtype_apply]
      simp only [romegaOrthoVec, hn, Submodule.coe_smul, BRS.coe_romegaHaarZero, smul_smul,
        ← Real.rpow_add x.interval.measure_pos, show (1 / 2 : ℝ) + -1 / 2 = 0 by norm_num,
        Real.rpow_zero, one_smul]
    rw [BRS.romegaZeroSubspace_def, ← SetLike.mem_coe, Submodule.topologicalClosure_coe,
      Metric.mem_closure_iff] at hf
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff]
    intro ε hε; obtain ⟨g, hg, hfg⟩ := hf ε hε
    rcases hsub hg with ⟨w, hw, rfl⟩
    exact ⟨w, hw, hfg⟩
  exact ⟨(HilbertBasis.mk orthonormal_romegaOrthoVec hsp).repr.toContinuousLinearEquiv⟩

end HilbertRomegaTwo

/-! ### Part 5: Dual equivalence `R_ω^{q,0} ≃L[ℝ] X_{q,w}` (`1 < q < 2`) -/

section DualRomegaQ

private def strongDualEquiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F) :
    StrongDual ℝ F ≃L[ℝ] StrongDual ℝ E :=
  ContinuousLinearEquiv.equivOfInverse
    (ContinuousLinearMap.precomp ℝ (e : E →L[ℝ] F))
    (ContinuousLinearMap.precomp ℝ (e.symm : F →L[ℝ] E))
    (fun φ ↦ by ext x; simp) (fun ψ ↦ by ext y; simp)

private def strongDualRealEquiv : StrongDual ℝ ℝ ≃L[ℝ] ℝ :=
  let toR : StrongDual ℝ ℝ →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun φ ↦ φ 1
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1 fun φ ↦ by
        change ‖φ 1‖ ≤ 1 * ‖φ‖
        rw [one_mul]
        simpa only [norm_one, mul_one] using φ.le_opNorm (1 : ℝ)
  let ofR : ℝ →L[ℝ] StrongDual ℝ ℝ :=
    LinearMap.mkContinuous
      { toFun := fun c ↦ c • ContinuousLinearMap.id ℝ ℝ
        map_add' := fun a b ↦ add_smul a b _
        map_smul' := fun a b ↦ mul_smul a b _ }
      1 fun c ↦ by
        rw [one_mul]
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg c) fun x ↦ ?_
        change ‖(c • ContinuousLinearMap.id ℝ ℝ) x‖ ≤ ‖c‖ * ‖x‖
        rw [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, norm_mul]
  ContinuousLinearEquiv.equivOfInverse toR ofR
    (fun φ ↦ DFunLike.ext _ _ fun x ↦ by
      change (φ 1 • ContinuousLinearMap.id ℝ ℝ) x = φ x
      rw [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_comm,
        ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one])
    (fun c ↦ by
      change (c • ContinuousLinearMap.id ℝ ℝ) 1 = c
      rw [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one])

private def strongDualProdEquiv (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    StrongDual ℝ (E × F) ≃L[ℝ] StrongDual ℝ E × StrongDual ℝ F :=
  let toProd : StrongDual ℝ (E × F) →L[ℝ] StrongDual ℝ E × StrongDual ℝ F :=
    LinearMap.mkContinuous
      { toFun := fun φ ↦
          (φ.comp (ContinuousLinearMap.inl ℝ E F), φ.comp (ContinuousLinearMap.inr ℝ E F))
        map_add' := fun _ _ ↦ Prod.ext (by ext x; simp) (by ext y; simp)
        map_smul' := fun _ _ ↦ Prod.ext (by ext x; simp) (by ext y; simp) }
      1 fun φ ↦ by
        rw [one_mul]
        refine max_le ?_ ?_
        · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg φ) fun x ↦ ?_
          change ‖φ (x, (0 : F))‖ ≤ ‖φ‖ * ‖x‖
          refine (φ.le_opNorm (x, (0 : F))).trans_eq ?_
          rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg x)]
        · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg φ) fun y ↦ ?_
          change ‖φ ((0 : E), y)‖ ≤ ‖φ‖ * ‖y‖
          refine (φ.le_opNorm ((0 : E), y)).trans_eq ?_
          rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg y)]
  let ofProd : StrongDual ℝ E × StrongDual ℝ F →L[ℝ] StrongDual ℝ (E × F) :=
    LinearMap.mkContinuous
      { toFun := fun p ↦ p.1.coprod p.2
        map_add' := fun _ _ ↦ DFunLike.ext _ _ fun z ↦ by
          simp only [add_apply, ContinuousLinearMap.coprod_apply, Prod.fst_add, Prod.snd_add]
          ring
        map_smul' := fun _ _ ↦ DFunLike.ext _ _ fun z ↦ by
          simp only [RingHom.id_apply, smul_apply, ContinuousLinearMap.coprod_apply,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          ring }
      2 fun p ↦ by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ ?_
        change ‖(p.1.coprod p.2) z‖ ≤ 2 * ‖p‖ * ‖z‖
        rw [ContinuousLinearMap.coprod_apply]
        have h1 : ‖p.1 z.1‖ ≤ ‖p.1‖ * ‖z.1‖ := p.1.le_opNorm z.1
        have h2 : ‖p.2 z.2‖ ≤ ‖p.2‖ * ‖z.2‖ := p.2.le_opNorm z.2
        have hp1 : ‖p.1‖ ≤ ‖p‖ := norm_fst_le p
        have hp2 : ‖p.2‖ ≤ ‖p‖ := norm_snd_le p
        have hz1 : ‖z.1‖ ≤ ‖z‖ := norm_fst_le z
        have hz2 : ‖z.2‖ ≤ ‖z‖ := norm_snd_le z
        calc ‖p.1 z.1 + p.2 z.2‖ ≤ ‖p.1 z.1‖ + ‖p.2 z.2‖ := norm_add_le _ _
          _ ≤ ‖p.1‖ * ‖z.1‖ + ‖p.2‖ * ‖z.2‖ := add_le_add h1 h2
          _ ≤ ‖p‖ * ‖z‖ + ‖p‖ * ‖z‖ :=
              add_le_add (mul_le_mul hp1 hz1 (norm_nonneg _) (norm_nonneg _))
                (mul_le_mul hp2 hz2 (norm_nonneg _) (norm_nonneg _))
          _ = 2 * ‖p‖ * ‖z‖ := by ring
  ContinuousLinearEquiv.equivOfInverse toProd ofProd
    (fun φ ↦ DFunLike.ext _ _ fun ⟨x, y⟩ ↦ by
      change φ (x, (0 : F)) + φ ((0 : E), y) = φ (x, y)
      rw [← map_add]
      congr 1
      exact Prod.ext (add_zero x) (zero_add y))
    (fun p ↦ Prod.ext
      (DFunLike.ext _ _ fun v ↦ by
        change p.1 v + p.2 0 = p.1 v
        rw [map_zero, add_zero])
      (DFunLike.ext _ _ fun v ↦ by
        change p.1 0 + p.2 v = p.2 v
        rw [map_zero, zero_add]))

private lemma holderConjugate_ofReal_conj {q : ℝ} (hq₁ : 1 < q) :
    (ENNReal.ofReal (q / (q - 1))).HolderConjugate (ENNReal.ofReal q) := by
  have hq0 : 0 < q := zero_lt_one.trans hq₁
  have hp0 : 0 < q / (q - 1) := div_pos hq0 (sub_pos.mpr hq₁)
  rw [ENNReal.holderConjugate_iff, ← ENNReal.ofReal_inv_of_pos hp0,
    ← ENNReal.ofReal_inv_of_pos hq0, ← ENNReal.ofReal_add (inv_nonneg.mpr hp0.le)
      (inv_nonneg.mpr hq0.le), show (q / (q - 1))⁻¹ + q⁻¹ = 1 by field_simp; ring,
    ENNReal.ofReal_one]

private lemma romegaZeroSubspace_equiv_strongDual_conj {q : ℝ} (hq₁ : 1 < q) (hq₂ : q < 2)
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ q / (q - 1))] :
    Nonempty (BRS.romegaZeroSubspace (ENNReal.ofReal q) ≃L[ℝ]
      StrongDual ℝ (BRS.romegaZeroSubspace (ENNReal.ofReal (q / (q - 1))))) := by
  let p := q / (q - 1)
  have hp : 2 < p := RosenthalXqw.two_lt_conjExponent hq₁ hq₂
  have hp1 : 1 < p := by linarith
  have hpE_gt : (1 : ℝ≥0∞) < ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hp1
  have hqE_le2 : ENNReal.ofReal q ≤ 2 := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]; exact ENNReal.ofReal_le_ofReal hq₂.le
  have h2le_p : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]; exact ENNReal.ofReal_le_ofReal hp.le
  have hconj : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal q) :=
    holderConjugate_ofReal_conj hq₁
  have hX := BRS.isOrthogComplemented_romegaZeroSubspace hp1
  obtain ⟨_, Φ, _, _, _⟩ :=
    hX.dualEquiv (q := ENNReal.ofReal q) hpE_gt ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hPq := hX.isLpBoundedOrthogProj_orthogProjL2.holderConjugate (q := ENNReal.ofReal q)
    ENNReal.ofReal_ne_top
  let Qq := hPq.extendLp (ENNReal.ofReal_ne_top (r := q))
  let Xq : Submodule ℝ (Lp ℝ (ENNReal.ofReal q) (volume : Measure unitInterval)) :=
    LinearMap.range Qq.toLinearMap
  have hProjL2_eq : hX.orthogProjL2 = (BRS.romegaZeroSubspace 2).starProjection := by
    refine ContinuousLinearMap.IsStarProjection.ext
      hX.isLpBoundedOrthogProj_orthogProjL2.1.isStarProjection
      ⟨(BRS.romegaZeroSubspace 2).isIdempotentElem_starProjection,
        isSelfAdjoint_starProjection _⟩ (le_antisymm ?_ ?_)
    · rw [Submodule.range_starProjection]
      rintro _ ⟨f, rfl⟩
      have hcl := BRS.isClosed_romegaZeroSubspace 2
      obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp
        ((Lp.simpleFunc.denseRange (E := ℝ) (p := 2) (μ := volume) (by norm_num)) f)
      choose s hs using hu_mem
      refine hcl.mem_of_tendsto ((hX.orthogProjL2.continuous.tendsto f).comp hu_lim)
        (Eventually.of_forall fun k ↦ ?_)
      let sf := Lp.simpleFunc.toSimpleFunc (s k)
      have hsf_mem : MemLp (sf : unitInterval → ℝ) (ENNReal.ofReal p) volume :=
        SimpleFunc.memLp_of_isFiniteMeasure sf _ _
      have huk_ae : (u k : unitInterval → ℝ) =ᵐ[volume] (sf : unitInterval → ℝ) := by
        rw [← hs k]; exact (Lp.simpleFunc.toSimpleFunc_eq_toFun (s k)).symm
      have huk_mem : MemLp (u k : unitInterval → ℝ) (ENNReal.ofReal p) volume :=
        hsf_mem.ae_eq huk_ae.symm
      have hP_ae : (hX.orthogProjLp (hsf_mem.toLp sf) : unitInterval → ℝ) =ᵐ[volume]
          (hX.orthogProjL2 (u k) : unitInterval → ℝ) := by
        have h1 := hX.isLpBoundedOrthogProj_orthogProjL2.extendLp_apply_of_memLp
          ENNReal.ofReal_ne_top (u k) huk_mem
        have h2 : huk_mem.toLp (u k) = hsf_mem.toLp sf :=
          Lp.ext (huk_mem.coeFn_toLp.trans (huk_ae.trans hsf_mem.coeFn_toLp.symm))
        rw [← hX.orthogProjLp_def, h2] at h1; exact h1
      have heq_proj : hX.orthogProjL2 (u k) =
          lpInclusionCLM h2le_p (hX.orthogProjLp (hsf_mem.toLp sf)) :=
        Lp.ext (hP_ae.symm.trans
          (((Lp.memLp (hX.orthogProjLp (hsf_mem.toLp sf))).mono_exponent h2le_p).coeFn_toLp).symm)
      dsimp only [Function.comp_apply]
      rw [heq_proj]
      exact lpInclusionCLM_romegaZeroSubspace h2le_p (hX.orthogProjLp_mem (hsf_mem.toLp sf))
    · rw [Submodule.range_starProjection, BRS.romegaZeroSubspace_def]
      have hcl_P : IsClosed (↑(LinearMap.range hX.orthogProjL2.toLinearMap) :
          Set (Lp ℝ 2 (volume : Measure unitInterval))) := by
        have hid := hX.isLpBoundedOrthogProj_orthogProjL2.1.1
        have heq : (↑(LinearMap.range hX.orthogProjL2.toLinearMap) :
            Set (Lp ℝ 2 (volume : Measure unitInterval))) = {x | hX.orthogProjL2 x = x} :=
          Set.ext fun x ↦ ⟨fun ⟨y, hy⟩ ↦ hy ▸ DFunLike.congr_fun hid y, fun hx ↦ ⟨x, hx⟩⟩
        rw [heq]; exact isClosed_eq hX.orthogProjL2.continuous continuous_id
      refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hcl_P
      rintro _ ⟨x, rfl⟩
      refine ⟨BRS.romegaHaarLp 2 x.level x.interval, Lp.ext ?_⟩
      have hfp : MemLp (BRS.romegaHaarLp 2 x.level x.interval : unitInterval → ℝ)
          (ENNReal.ofReal p) volume :=
        (BRS.memLp_romegaHaarFun (ENNReal.ofReal p) x.level x.interval).ae_eq
          (BRS.coeFn_romegaHaarLp 2 x.level x.interval).symm
      have heq : hfp.toLp (BRS.romegaHaarLp 2 x.level x.interval : unitInterval → ℝ) =
          BRS.romegaHaarLp (ENNReal.ofReal p) x.level x.interval :=
        Lp.ext (hfp.coeFn_toLp.trans ((BRS.coeFn_romegaHaarLp 2 x.level x.interval).trans
          (BRS.coeFn_romegaHaarLp (ENNReal.ofReal p) x.level x.interval).symm))
      have hfix := hX.orthogProjLp_apply_of_mem (BRS.romegaHaarLp_mem_romegaZeroSubspace _ x)
      have happ := hX.isLpBoundedOrthogProj_orthogProjL2.extendLp_apply_of_memLp
        ENNReal.ofReal_ne_top (BRS.romegaHaarLp 2 x.level x.interval) hfp
      rw [← hX.orthogProjLp_def, heq, hfix] at happ
      exact happ.symm.trans ((BRS.coeFn_romegaHaarLp (ENNReal.ofReal p) x.level x.interval).trans
        (BRS.coeFn_romegaHaarLp 2 x.level x.interval).symm)
  have hXq_eq : Xq = BRS.romegaZeroSubspace (ENNReal.ofReal q) := by
    refine le_antisymm ?_ ?_
    · have hclosed := BRS.isClosed_romegaZeroSubspace (ENNReal.ofReal q)
      have hmem_int : ∀ g ∈ lpTwoSubmodule (E := ℝ) (p := ENNReal.ofReal q)
          (μ := (volume : Measure unitInterval)),
          Qq g ∈ BRS.romegaZeroSubspace (ENNReal.ofReal q) := by
        intro g hg
        let g_sub : lpTwoSubmodule (E := ℝ) (p := ENNReal.ofReal q)
            (μ := (volume : Measure unitInterval)) := ⟨g, hg⟩
        let g₂ : Lp ℝ 2 (volume : Measure unitInterval) := lpTwoSubmodule.toL2 g_sub
        have hgq : MemLp (g₂ : unitInterval → ℝ) (ENNReal.ofReal q) volume :=
          (Lp.memLp g).ae_eq (lpTwoSubmodule.toL2_ae g_sub).symm
        have hg_eq : hgq.toLp (g₂ : unitInterval → ℝ) = g :=
          Lp.ext (hgq.coeFn_toLp.trans (lpTwoSubmodule.toL2_ae g_sub))
        have hQg : (Qq g : unitInterval → ℝ) =ᵐ[volume]
            ((BRS.romegaZeroSubspace 2).starProjection g₂ : unitInterval → ℝ) := by
          rw [← hg_eq, ← hProjL2_eq]
          exact hPq.extendLp_apply_of_memLp ENNReal.ofReal_ne_top g₂ hgq
        have heq2 : (lpInclusionCLM hqE_le2 ((BRS.romegaZeroSubspace 2).starProjection g₂) :
            unitInterval → ℝ) =ᵐ[volume]
            ((BRS.romegaZeroSubspace 2).starProjection g₂ : unitInterval → ℝ) :=
          ((Lp.memLp ((BRS.romegaZeroSubspace 2).starProjection g₂)).mono_exponent
            hqE_le2).coeFn_toLp
        have hQq_eq : Qq g =
            lpInclusionCLM hqE_le2 ((BRS.romegaZeroSubspace 2).starProjection g₂) :=
          Lp.ext (hQg.trans heq2.symm)
        rw [hQq_eq]
        exact lpInclusionCLM_romegaZeroSubspace hqE_le2 (Submodule.starProjection_apply_mem _ _)
      rintro _ ⟨g, rfl⟩
      have hg_cl : g ∈ closure (lpTwoSubmodule (E := ℝ) (p := ENNReal.ofReal q)
          (μ := (volume : Measure unitInterval)) : Set _) := by
        rw [(dense_lpTwoSubmodule ENNReal.ofReal_ne_top).closure_eq]; trivial
      exact (hclosed.preimage Qq.continuous).closure_subset_iff.mpr hmem_int hg_cl
    · have hcl_Q : IsClosed (↑Xq : Set (Lp ℝ (ENNReal.ofReal q) (volume : Measure unitInterval)))
      := by
        have hid := hPq.extendLp_comp_self (ENNReal.ofReal_ne_top (r := q))
        have heq : (↑Xq : Set (Lp ℝ (ENNReal.ofReal q) (volume : Measure unitInterval))) =
            {x | Qq x = x} :=
          Set.ext fun x ↦ ⟨fun ⟨y, hy⟩ ↦ hy ▸ DFunLike.congr_fun hid y, fun hx ↦ ⟨x, hx⟩⟩
        rw [heq]; exact isClosed_eq Qq.continuous continuous_id
      rw [BRS.romegaZeroSubspace_def]
      refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hcl_Q
      rintro _ ⟨x, rfl⟩
      refine ⟨BRS.romegaHaarLp (ENNReal.ofReal q) x.level x.interval, Lp.ext ?_⟩
      have hfq : MemLp (BRS.romegaHaarLp 2 x.level x.interval : unitInterval → ℝ)
          (ENNReal.ofReal q) volume :=
        (BRS.memLp_romegaHaarFun (ENNReal.ofReal q) x.level x.interval).ae_eq
          (BRS.coeFn_romegaHaarLp 2 x.level x.interval).symm
      have heq : hfq.toLp (BRS.romegaHaarLp 2 x.level x.interval : unitInterval → ℝ) =
          BRS.romegaHaarLp (ENNReal.ofReal q) x.level x.interval :=
        Lp.ext (hfq.coeFn_toLp.trans ((BRS.coeFn_romegaHaarLp 2 x.level x.interval).trans
          (BRS.coeFn_romegaHaarLp (ENNReal.ofReal q) x.level x.interval).symm))
      have hfix : hX.orthogProjL2 (BRS.romegaHaarLp 2 x.level x.interval) =
          BRS.romegaHaarLp 2 x.level x.interval := by
        rw [hProjL2_eq]
        exact (BRS.romegaZeroSubspace 2).starProjection_eq_self_iff.mpr
          (BRS.romegaHaarLp_mem_romegaZeroSubspace 2 x)
      have happ := hPq.extendLp_apply_of_memLp ENNReal.ofReal_ne_top
        (BRS.romegaHaarLp 2 x.level x.interval) hfq
      rw [heq, hfix] at happ
      exact happ.trans ((BRS.coeFn_romegaHaarLp 2 x.level x.interval).trans
        (BRS.coeFn_romegaHaarLp (ENNReal.ofReal q) x.level x.interval).symm)
  let eSub : Xq ≃L[ℝ] BRS.romegaZeroSubspace (ENNReal.ofReal q) :=
    (LinearIsometryEquiv.ofEq Xq (BRS.romegaZeroSubspace (ENNReal.ofReal q))
      hXq_eq).toContinuousLinearEquiv
  exact ⟨eSub.symm.trans Φ⟩

/-- **Proposition 4.8 (`\label{isomorphic romegap rosenthal}`, dual case `1 < q < 2`)**:
for every `1 < q < 2`, `R_ω^{q,0}` is isomorphic to `X_{q,w}`. -/
theorem romegaZeroSubspace_equiv_rosenthalXqw {q : ℝ} (hq₁ : 1 < q) (hq₂ : q < 2)
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ q / (q - 1))] :
    Nonempty (BRS.romegaZeroSubspace (ENNReal.ofReal q) ≃L[ℝ]
      RosenthalXqw q (canonicalRosenthalWeight (q / (q - 1)))) := by
  have hp : 2 < q / (q - 1) := RosenthalXqw.two_lt_conjExponent hq₁ hq₂
  obtain ⟨eDual⟩ := romegaZeroSubspace_equiv_strongDual_conj hq₁ hq₂
  obtain ⟨eP⟩ := romegaZeroSubspace_equiv_rosenthalXp hp
  exact ⟨eDual.trans (strongDualEquiv eP.symm)⟩

end DualRomegaQ

/-! ### Part 6: Isomorphism `R_ω^p ≃L[ℝ] R_ω^{p,0}` (`1 < p < ∞`) -/

section RomegaHyperplane

private def romegaZeroSubspaceOfEq {p q : ℝ≥0∞} (hpq : p = q) [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    BRS.romegaZeroSubspace p ≃L[ℝ] BRS.romegaZeroSubspace q := by
  subst hpq
  exact ContinuousLinearEquiv.refl ℝ (BRS.romegaZeroSubspace p)

/-- For every `1 < p < ∞`, the full Bourgain–Rosenthal–Schechtman space `R_ω^p` is isomorphic
to its mean-zero hyperplane `R_ω^{p,0}` (`R_omega_p.tex:718`). -/
theorem romegaSubspace_equiv_romegaZeroSubspace {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] :
    Nonempty (BRS.romegaSubspace (ENNReal.ofReal p) ≃L[ℝ]
      BRS.romegaZeroSubspace (ENNReal.ofReal p)) := by
  rcases lt_trichotomy p 2 with hp_lt | rfl | hp_gt
  · let r := p / (p - 1)
    have hr2 : 2 < r := RosenthalXqw.two_lt_conjExponent hp hp_lt
    have : Fact (1 ≤ r) := ⟨by linarith⟩
    obtain ⟨er1⟩ := romegaSubspace_equiv_rosenthalXp hr2
    obtain ⟨er2⟩ := romegaZeroSubspace_equiv_rosenthalXp hr2
    let er_prod : BRS.romegaZeroSubspace (ENNReal.ofReal r) ≃L[ℝ]
        ℝ × BRS.romegaZeroSubspace (ENNReal.ofReal r) :=
      (er2.trans er1.symm).trans (romegaSubspaceEquivRealProdRomegaZero (ENNReal.ofReal r))
    obtain ⟨ep_dual⟩ := romegaZeroSubspace_equiv_strongDual_conj hp hp_lt
    let ep_prod : BRS.romegaZeroSubspace (ENNReal.ofReal p) ≃L[ℝ]
        ℝ × BRS.romegaZeroSubspace (ENNReal.ofReal p) :=
      (((ep_dual.trans (strongDualEquiv er_prod.symm)).trans
        (strongDualProdEquiv ℝ (BRS.romegaZeroSubspace (ENNReal.ofReal r)))).trans
        (ContinuousLinearEquiv.prodCongr strongDualRealEquiv
          (ContinuousLinearEquiv.refl ℝ _))).trans
        (ContinuousLinearEquiv.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ) ep_dual.symm)
    exact ⟨(romegaSubspaceEquivRealProdRomegaZero (ENNReal.ofReal p)).trans ep_prod.symm⟩
  · have h2eq : ENNReal.ofReal 2 = 2 := by norm_num
    let e2 : BRS.romegaZeroSubspace (ENNReal.ofReal 2) ≃L[ℝ] BRS.romegaZeroSubspace 2 :=
      romegaZeroSubspaceOfEq h2eq
    obtain ⟨eL2⟩ := romegaZeroSubspace_two_equiv_l2
    let e0 : BRS.romegaZeroSubspace (ENNReal.ofReal 2) ≃L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
      e2.trans eL2
    exact ⟨((romegaSubspaceEquivRealProdRomegaZero (ENNReal.ofReal 2)).trans
      ((ContinuousLinearEquiv.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ) e0).trans
        realProdL2EquivL2)).trans e0.symm⟩
  · have : Fact (1 ≤ p) := ⟨by linarith⟩
    obtain ⟨e1⟩ := romegaSubspace_equiv_rosenthalXp hp_gt
    obtain ⟨e2⟩ := romegaZeroSubspace_equiv_rosenthalXp hp_gt
    exact ⟨e1.trans e2.symm⟩

end RomegaHyperplane

end Papers.arxiv_2401_09583
