module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Bartman-Szwarc, Anna Ochal, Mircea
   Sofonea, Domingo A. Tarzia, "A new penalty method for elliptic quasivariational
   inequalities", arXiv:2409.16031v1, https://arxiv.org/abs/2409.16031v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_16031.ContactConvergence
public import Papers.arxiv_2409_16031.ContactSetup

import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# Literal Counterexample and Non-Vacuity Witness for Theorem 6 (`arxiv-2409.16031`, §4)

Companion to `ContactConvergence.lean` on the unit disk `B(0, 1) ⊂ ℝ²` with positive-measure
clamped/free/contact boundary partition (`Γ₁`, `Γ₂`, `Γ₃`), proving under standard Lean axioms:

1. `theorem_6_literal_counterexample`: without the omitted friction-bound nonnegativity
   `0 ≤ᵐ[σ₃] F_b` (`main.tex:825`), taking `F_b ≡ -c < 0` satisfying `(sm)` yields a concrete
   instance satisfying EVERY literal hypothesis of Theorem 6 (`\label{t5}`) for which
   `\mathcal{P}^c` admits no solution.
2. `exists_section_4_nonvacuity_witness`: with `0 ≤ᵐ[σ₃] F_b` (`F_b ≡ c > 0`) and body force
   `f₀ = (1, 0)`, ALL hypotheses of `theorem_6_repaired` hold jointly with nontrivial solution
   `u ≠ 0` and convergent penalty sequence `u_n → u`.
-/

public section

noncomputable section

namespace Papers.arxiv_2409_16031

open Bornology Filter Function MeasureTheory Metric Set TauCeti.PDE TopologicalSpace Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal

section UnitDiskCounterexampleAndWitness

private abbrev Euc2 := EuclideanSpace ℝ (Fin 2)
local notation "σ∂" => euclideanSurfaceMeasure

private def unitDisk : Opens Euc2 := ⟨ball (0 : Euc2) 1, isOpen_ball⟩
private def unitDiskΓ₁ : Set Euc2 := {x ∈ sphere (0 : Euc2) 1 | (1 / 2 : ℝ) ≤ x 1}
private def unitDiskΓ₃ : Set Euc2 := {x ∈ sphere (0 : Euc2) 1 | x 1 ≤ -(1 / 2 : ℝ)}
private def unitDiskΓ₂ : Set Euc2 := sphere (0 : Euc2) 1 \ (unitDiskΓ₁ ∪ unitDiskΓ₃)

private lemma unitDisk_isBoundedLipschitzDomain :
    IsBoundedLipschitzDomain (unitDisk : Set Euc2) :=
  (isBoundedCkHolderDomain_ball (d := 2) (k := 1) (γ := 0) le_rfl le_rfl le_rfl zero_le_one
    one_pos (0 : Euc2)).isBoundedLipschitzDomain

private lemma unitDisk_isConnected : IsConnected (unitDisk : Set Euc2) :=
  (convex_ball (0 : Euc2) 1).isConnected ⟨0, mem_ball_self one_pos⟩

private lemma unitDisk_isBoundaryOutwardNormal : IsBoundaryOutwardNormal (unitDisk : Set Euc2) id :=
  by simpa [unitDisk] using isBoundaryOutwardNormal_ball one_pos (0 : Euc2)

private lemma unitDisk_isFiniteMeasure_surfaceRestrict (Γ : Set Euc2) :
    IsFiniteMeasure ((σ∂ ↑unitDisk).restrict Γ) :=
  ⟨by rw [Measure.restrict_apply_univ]
      refine lt_of_le_of_lt (measure_mono (subset_univ _)) ?_
      rw [euclideanSurfaceMeasure_univ]
      have hlt := euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain
        unitDisk_isBoundedLipschitzDomain
      rwa [euclideanSurfaceMeasure_apply _ isClosed_frontier.measurableSet, inter_self] at hlt⟩

private lemma unitDisk_isContactBoundaryPartition :
    IsContactBoundaryPartition unitDisk unitDiskΓ₁ unitDiskΓ₂ unitDiskΓ₃ := by
  have hΓ₁_m : MeasurableSet unitDiskΓ₁ := (isClosed_sphere.inter (isClosed_le continuous_const
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))).measurableSet
  have hΓ₃_m : MeasurableSet unitDiskΓ₃ := (isClosed_sphere.inter (isClosed_le
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1) continuous_const)).measurableSet
  have hΓ₂_m : MeasurableSet unitDiskΓ₂ := isClosed_sphere.measurableSet.diff (hΓ₁_m.union hΓ₃_m)
  have hfr : frontier (unitDisk : Set Euc2) = sphere (0 : Euc2) 1 := frontier_ball 0 one_ne_zero
  have hcov : unitDiskΓ₁ ∪ unitDiskΓ₂ ∪ unitDiskΓ₃ = frontier (unitDisk : Set Euc2) := by
    rw [hfr]; refine Subset.antisymm (fun x h ↦ by rcases h with (h | h) | h <;> exact h.1)
      fun x hx ↦ by by_cases h13 : x ∈ unitDiskΓ₁ ∪ unitDiskΓ₃
                    · rcases h13 with h | h <;> simp [h]
                    · exact Or.inl (Or.inr ⟨hx, h13⟩)
  have hsub₁ : unitDiskΓ₁ ⊆ frontier (unitDisk : Set Euc2) := by rw [hfr]; exact fun _ h ↦ h.1
  have hσ₁_pos : 0 < σ∂ ↑unitDisk unitDiskΓ₁ := by
    rw [euclideanSurfaceMeasure_apply _ hΓ₁_m, inter_eq_self_of_subset_left hsub₁]
    let proj : Euc2 → EuclideanSpace ℝ (Fin 1) := fun x ↦ WithLp.toLp 2 (fun _ ↦ x 0)
    have hproj_lip : LipschitzOnWith 1 proj unitDiskΓ₁ := LipschitzOnWith.of_dist_le_mul
      fun a _ b _ ↦ by
        rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
        refine le_of_sq_le_sq ?_ (norm_nonneg _)
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one,
          Fin.sum_univ_two]
        simp only [proj, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
        exact le_add_of_nonneg_right (sq_nonneg _)
    have hball_sub : ball (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2) ⊆ proj '' unitDiskΓ₁ := by
      intro t ht; rw [mem_ball_zero_iff] at ht
      have ht0_sq : (t 0) ^ 2 < 1 / 4 := by
        nlinarith [abs_lt.1 (lt_of_le_of_lt
          (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le t 0) ht)]
      refine ⟨!₂[t 0, Real.sqrt (1 - (t 0) ^ 2)], ⟨?_, ?_⟩, by ext i; fin_cases i; simp [proj]⟩
      · rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
          EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Real.norm_eq_abs, sq_abs, one_pow, Real.sq_sqrt (by linarith : 0 ≤ 1 - (t 0) ^ 2)]; ring
      · have hsqrt : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
          rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        simpa only [Matrix.cons_val_one, Matrix.cons_val_fin_one, hsqrt] using
          Real.sqrt_le_sqrt (by linarith : (1 / 4 : ℝ) ≤ 1 - (t 0) ^ 2)
    have hvol_pos : 0 < (μHE[1] : Measure (EuclideanSpace ℝ (Fin 1)))
        (ball (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2)) := by
      rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume 1]
      exact measure_ball_pos volume _ (by norm_num)
    have hle1 := (measure_mono (μ := (μHE[1] : Measure (EuclideanSpace ℝ (Fin 1)))) hball_sub).trans
      (hproj_lip.euclideanHausdorffMeasure_image_le 1)
    simp only [ENNReal.coe_one, one_pow, one_mul] at hle1
    simpa only [show (2 - 1 : ℕ) = 1 from rfl] using hvol_pos.trans_le hle1
  have hσ₃_pos : 0 < σ∂ ↑unitDisk unitDiskΓ₃ := by
    have hsub₃ : unitDiskΓ₃ ⊆ frontier (unitDisk : Set Euc2) := by rw [hfr]; exact fun _ h ↦ h.1
    have himg : (Neg.neg : Euc2 → Euc2) '' unitDiskΓ₁ = unitDiskΓ₃ := by
      ext x; refine ⟨?_, fun hx ↦ ⟨-x, ⟨by simpa [mem_sphere_zero_iff_norm] using hx.1,
        by simp only [PiLp.neg_apply]; linarith [hx.2]⟩, neg_neg x⟩⟩
      rintro ⟨y, hy, rfl⟩
      exact ⟨by simpa [mem_sphere_zero_iff_norm] using hy.1,
        by simp only [PiLp.neg_apply]; linarith [hy.2]⟩
    rw [euclideanSurfaceMeasure_apply _ hΓ₃_m, inter_eq_self_of_subset_left hsub₃, ← himg,
      (isometry_neg : Isometry (Neg.neg : Euc2 → Euc2)).euclideanHausdorffMeasure_image]
    simpa only [euclideanSurfaceMeasure_apply _ hΓ₁_m, inter_eq_self_of_subset_left hsub₁] using
      hσ₁_pos
  exact isContactBoundaryPartition_iff.2 ⟨hΓ₁_m, hΓ₂_m, hΓ₃_m,
    disjoint_sdiff_self_right.mono_left subset_union_left,
    disjoint_left.2 (fun _ h₁ h₃ ↦ by linarith [h₁.2, h₃.2]),
    disjoint_sdiff_self_left.mono_right subset_union_right, hcov, hσ₁_pos, hσ₃_pos⟩

private lemma unitDisk_id_isAdmissibleElasticityOp :
    IsAdmissibleElasticityOp unitDisk 1 1 (fun (_ : Euc2) (ε : SymmTensor 2) ↦ ε) := by
  have : IsFiniteMeasure (volume.restrict (unitDisk : Set Euc2)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  refine isAdmissibleElasticityOp_iff.2 ⟨zero_lt_one, zero_lt_one,
    Eventually.of_forall fun _ _ _ ↦ (one_mul _).symm.le,
    Eventually.of_forall fun _ _ _ ↦ by rw [one_mul, real_inner_self_eq_norm_sq],
    fun _ ↦ aestronglyMeasurable_const, memLp_const _⟩

private abbrev DiskV := ContactSpace Nat.zero_lt_two unitDisk_isBoundedLipschitzDomain unitDiskΓ₁
private abbrev diskγ₃ : DiskV →L[ℝ] TraceSpace unitDisk unitDiskΓ₃ :=
  contactTraceL Nat.zero_lt_two unitDisk_isBoundedLipschitzDomain unitDiskΓ₁ unitDiskΓ₃
private abbrev diskN₃ :
    TraceSpace unitDisk unitDiskΓ₃ →L[ℝ] Lp ℝ 2 ((σ∂ ↑unitDisk).restrict unitDiskΓ₃) :=
  normalCompL unitDiskΓ₃ id unitDisk_isBoundaryOutwardNormal measurable_id
private abbrev diskT₃ : TraceSpace unitDisk unitDiskΓ₃ →L[ℝ] TraceSpace unitDisk unitDiskΓ₃ :=
  tangentialCompL unitDiskΓ₃ id unitDisk_isBoundaryOutwardNormal measurable_id
private abbrev diskK : Set DiskV :=
  contactK Nat.zero_lt_two unitDisk_isBoundedLipschitzDomain unitDiskΓ₁ unitDiskΓ₃ id
    unitDisk_isBoundaryOutwardNormal measurable_id
private abbrev diskOpA : DiskV → StrongDual ℝ DiskV :=
  contactOpA Nat.zero_lt_two unitDisk_isBoundedLipschitzDomain unitDiskΓ₁
    unitDisk_id_isAdmissibleElasticityOp
private abbrev diskPhi (F_b : Euc2 → ℝ) : DiskV → ℝ :=
  contactPhi Nat.zero_lt_two unitDisk_isBoundedLipschitzDomain unitDiskΓ₁ unitDiskΓ₃ id
    unitDisk_isBoundaryOutwardNormal measurable_id F_b

private def smoothGate (t : ℝ) : ℝ := Real.smoothTransition (-2 * t + 1 / 2)
private lemma smoothGate_contDiff : ContDiff ℝ ∞ smoothGate :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const)
private lemma smoothGate_eq_zero {t : ℝ} (ht : 1 / 2 ≤ t) : smoothGate t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)
private lemma smoothGate_eq_one {t : ℝ} (ht : t ≤ -(1 / 2)) : smoothGate t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private lemma exists_contactSpace_of_contDiff_eq_zero_on_Γ₁
    {g : Euc2 → Euc2} (hg : ContDiff ℝ ∞ g) (hg₁ : ∀ x ∈ unitDiskΓ₁, g x = 0) :
    ∃ v : DiskV,
      valueVecEval (v : SobolevH1Vec unitDisk) =ᵐ[volume.restrict ↑unitDisk] g ∧
      (∀ᵐ x ∂((σ∂ ↑unitDisk).restrict unitDiskΓ₃), traceVecEval (diskγ₃ v) x = g x) ∧
      ((diskN₃ (diskγ₃ v) : Euc2 → ℝ) =ᵐ[(σ∂ ↑unitDisk).restrict unitDiskΓ₃]
        fun x ↦ ⟪g x, x⟫_ℝ) := by
  have hcomp : ∀ i : Fin 2, ∃ ui : TauCeti.W1p volume unitDisk 2,
      TauCeti.W1p.value ui =ᵐ[volume.restrict ↑unitDisk] (fun x ↦ g x i) := fun i ↦
    let ⟨ui, hui, _⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
      (mu := volume) (Omega := unitDisk) (p := 2) isOpen_univ
      ((((EuclideanSpace.proj (𝕜 := ℝ) i : Euc2 →L[ℝ] ℝ).contDiff.comp hg).of_le
        (WithTop.coe_le_coe.2 le_top)).contDiffOn)
      (isCompact_closedBall (0 : Euc2) 1) ball_subset_closedBall (subset_univ _)
    ⟨ui, hui⟩
  choose u_fn hu_ae using hcomp
  let u : SobolevH1Vec unitDisk := WithLp.toLp 2 u_fn
  have hfr_ae : ∀ i : Fin 2,
      frontierTraceEuclidL Nat.zero_lt_two unitDisk_isBoundedLipschitzDomain (u i) =ᵐ[σ∂ ↑unitDisk]
        fun x ↦ g x i := fun i ↦
    frontierTraceEuclidL_ae_eq_of_continuousOn Nat.zero_lt_two unitDisk_isBoundedLipschitzDomain
      ((PiLp.continuous_apply 2 _ i).comp hg.continuous).continuousOn (hu_ae i)
  have hu_mem : u ∈ mixedDirichletSubmodule Nat.zero_lt_two unitDisk_isBoundedLipschitzDomain
      unitDiskΓ₁ := by
    rw [mem_mixedDirichletSubmodule_iff]; refine PiLp.ext fun i ↦ Lp.eq_zero_iff_ae_eq_zero.2 ?_
    have hΓ₁_m := (isContactBoundaryPartition_iff.1 unitDisk_isContactBoundaryPartition).1
    filter_upwards [partialBoundaryTraceL_ae_eq Nat.zero_lt_two unitDisk_isBoundedLipschitzDomain
        unitDiskΓ₁ (u i), ae_mono Measure.restrict_le_self (hfr_ae i),
      ae_restrict_mem hΓ₁_m] with x h1 h2 hxΓ₁
    rw [vecPartialBoundaryTraceL_apply, h1, h2, hg₁ x hxΓ₁, PiLp.zero_apply, Pi.zero_apply]
  let v : DiskV := ⟨u, hu_mem⟩
  have htr_ae : ∀ᵐ x ∂((σ∂ ↑unitDisk).restrict unitDiskΓ₃), traceVecEval (diskγ₃ v) x = g x := by
    have hcoord : ∀ i : Fin 2, ((diskγ₃ v i : Lp ℝ 2 _) : Euc2 → ℝ) =ᵐ[
        (σ∂ ↑unitDisk).restrict unitDiskΓ₃] fun x ↦ g x i := fun i ↦ by
      filter_upwards [partialBoundaryTraceL_ae_eq Nat.zero_lt_two unitDisk_isBoundedLipschitzDomain
          unitDiskΓ₃ (u i), ae_mono Measure.restrict_le_self (hfr_ae i)] with x h1 h2
      rw [contactTraceL_apply, vecPartialBoundaryTraceL_apply]; exact h1.trans h2
    filter_upwards [ae_all_iff.2 hcoord] with x hx; exact PiLp.ext hx
  have hval_ae : valueVecEval (v : SobolevH1Vec unitDisk) =ᵐ[volume.restrict ↑unitDisk] g := by
    filter_upwards [ae_all_iff.2 hu_ae] with x hx
    exact PiLp.ext fun i ↦ by rw [valueVecEval_apply, sobolevH1VecValueL_apply]; exact hx i
  have hnorm_ae :
      (diskN₃ (diskγ₃ v) : Euc2 → ℝ) =ᵐ[(σ∂ ↑unitDisk).restrict unitDiskΓ₃] fun x ↦ ⟪g x, x⟫_ℝ := by
    filter_upwards [normalCompL_ae_eq unitDiskΓ₃ unitDisk_isBoundaryOutwardNormal measurable_id
      (diskγ₃ v), htr_ae] with x hn htr; rw [hn, htr, id_eq]
  exact ⟨v, hval_ae, htr_ae, hnorm_ae⟩

private lemma unitDisk_hasConstantNormalTrace :
    HasConstantNormalTrace Nat.zero_lt_two unitDisk_isBoundedLipschitzDomain unitDiskΓ₁ unitDiskΓ₃
      id unitDisk_isBoundaryOutwardNormal measurable_id := by
  refine hasConstantNormalTrace_iff.2 fun s ↦ ?_
  let g : Euc2 → Euc2 := fun x ↦ (s * smoothGate (x 1)) • x
  have hg_cd : ContDiff ℝ ∞ g := ((contDiff_const.mul (smoothGate_contDiff.comp
    (EuclideanSpace.proj (𝕜 := ℝ) 1 : Euc2 →L[ℝ] ℝ).contDiff)).smul contDiff_id)
  obtain ⟨v, _, _, hnorm_ae⟩ := exists_contactSpace_of_contDiff_eq_zero_on_Γ₁ hg_cd
    (fun x hx ↦ by simp only [g, smoothGate_eq_zero hx.2, mul_zero, zero_smul])
  refine ⟨v, ?_⟩
  have hΓ₃_m := (isContactBoundaryPartition_iff.1 unitDisk_isContactBoundaryPartition).2.2.1
  filter_upwards [hnorm_ae, ae_restrict_mem hΓ₃_m] with x hnx hxΓ₃
  rw [hnx]; dsimp only [g]
  rw [smoothGate_eq_one hxΓ₃.2, mul_one, real_inner_smul_left, real_inner_self_eq_norm_sq,
    mem_sphere_zero_iff_norm.1 hxΓ₃.1, one_pow, mul_one]

private def quadFun (r : ℝ) : ℝ := (max r 0) ^ 2 / 2
private def quadNormalPotential (_ : Euc2) (r : ℝ) : ℝ := quadFun r

private lemma abs_max_zero_sub_le (a b : ℝ) : |max a 0 - max b 0| ≤ |a - b| := by
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
  · simp [max_eq_right ha, max_eq_right hb]
  · rw [max_eq_right ha, max_eq_left hb, zero_sub, abs_neg, abs_of_nonneg hb, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 (ha.trans hb))]; linarith
  · rw [max_eq_left ha, max_eq_right hb, sub_zero, abs_of_nonneg ha,
      abs_of_nonneg (sub_nonneg.2 (hb.trans ha))]; linarith
  · rw [max_eq_left ha, max_eq_left hb]

private lemma quadFun_bound (x y : ℝ) :
    |quadFun y - quadFun x - max x 0 * (y - x)| ≤ |y - x| ^ 2 := by
  dsimp [quadFun]; rcases le_total x 0 with hx | hx <;> rcases le_total y 0 with hy | hy
  · simp [max_eq_right hx, max_eq_right hy, sq_nonneg]
  · simp only [max_eq_right hx, max_eq_left hy, zero_pow two_ne_zero, zero_div, sub_zero,
      zero_mul, abs_div, abs_of_nonneg (sq_nonneg y), abs_two, sq_abs]; nlinarith
  · simp only [max_eq_left hx, max_eq_right hy, zero_pow two_ne_zero, zero_div, zero_sub]
    rw [abs_le, sq_abs]; constructor <;> nlinarith
  · simp only [max_eq_left hx, max_eq_left hy]
    rw [show y ^ 2 / 2 - x ^ 2 / 2 - x * (y - x) = (y - x) ^ 2 / 2 by ring,
      abs_div, abs_of_nonneg (sq_nonneg _), abs_two, sq_abs]; nlinarith

private lemma quadFun_hasStrictDerivAt (r : ℝ) : HasStrictDerivAt quadFun (max r 0) r := by
  refine HasStrictFDerivAt.of_isLittleO (Asymptotics.isLittleO_iff.2 fun c hc ↦ ?_)
  rw [nhds_prod_eq]
  refine Filter.eventually_prod_iff.2 ⟨(· ∈ ball r (c / 3)), ball_mem_nhds r (by positivity),
    (· ∈ ball r (c / 3)), ball_mem_nhds r (by positivity), fun {y} hy {x} hx ↦ ?_⟩
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, Real.norm_eq_abs]
  have hx_lt : |x - r| < c / 3 := by simpa [mem_ball, Real.dist_eq] using hx
  have hy_lt : |y - r| < c / 3 := by simpa [mem_ball, Real.dist_eq] using hy
  have hyx_lt : |y - x| < 2 * (c / 3) := by
    have hsum : |y - x| ≤ |y - r| + |x - r| := by
      simpa only [sub_add_sub_cancel, abs_sub_comm x r] using abs_add_le (y - r) (r - x)
    linarith
  have h2 : |quadFun y - quadFun x - (y - x) * max r 0| ≤
      |quadFun y - quadFun x - max x 0 * (y - x)| + |max x 0 - max r 0| * |y - x| :=
    ((congrArg abs (by ring : quadFun y - quadFun x - (y - x) * max r 0 =
      (quadFun y - quadFun x - max x 0 * (y - x)) + (max x 0 - max r 0) * (y - x))).trans_le
      (abs_add_le _ _)).trans_eq (by rw [abs_mul])
  calc |quadFun y - quadFun x - (y - x) * max r 0|
      ≤ |y - x| ^ 2 + |x - r| * |y - x| := h2.trans (add_le_add (quadFun_bound x y)
          (mul_le_mul_of_nonneg_right (abs_max_zero_sub_le x r) (abs_nonneg _)))
    _ = (|y - x| + |x - r|) * |y - x| := by ring
    _ ≤ c * |y - x| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)

private lemma quadNormalPotential_props {Γ₃ : Set Euc2} :
    IsAdmissibleNormalPotential unitDisk Γ₃ 0 1 0 quadNormalPotential ∧
      IsNormalPotentialNegCone unitDisk Γ₃ quadNormalPotential ∧
      IsNormalPotentialPosNeg unitDisk Γ₃ quadNormalPotential := by
  have hg_strict : ∀ r : ℝ,
      HasStrictFDerivAt quadFun (max r 0 • ContinuousLinearMap.id ℝ ℝ) r := fun r ↦
    (quadFun_hasStrictDerivAt r).hasStrictFDerivAt.congr_fderiv
      (ContinuousLinearMap.ext fun t ↦ by simp [smul_eq_mul, mul_comm])
  have hg_dir : ∀ r v : ℝ, TauCeti.clarkeDirDeriv quadFun r v = max r 0 * v := fun r v ↦ by
    simpa [smul_eq_mul] using TauCeti.clarkeDirDeriv_eq_of_hasStrictFDerivAt (hg_strict r) v
  have hg_loc : LocallyLipschitz quadFun := fun r₀ ↦ by
    refine ⟨(2 * (|r₀| + 1)).toNNReal, ball r₀ 1, ball_mem_nhds r₀ one_pos,
      LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_⟩
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
    rw [mem_ball_iff_norm, Real.norm_eq_abs] at ha hb
    have ha1 : |a| ≤ |r₀| + 1 := by linarith [abs_sub_abs_le_abs_sub a r₀]
    have hb1 : |b| ≤ |r₀| + 1 := by linarith [abs_sub_abs_le_abs_sub b r₀]
    have hsum : |max a 0 + max b 0| ≤ 2 * (|r₀| + 1) := by
      rw [abs_of_nonneg (add_nonneg (le_max_right _ _) (le_max_right _ _))]
      linarith [max_le (le_trans (le_abs_self a) ha1) (by positivity),
        max_le (le_trans (le_abs_self b) hb1) (by positivity)]
    rw [show quadFun a - quadFun b = (max a 0 + max b 0) / 2 * (max a 0 - max b 0) by
        dsimp [quadFun]; ring, abs_mul, abs_div, abs_two]
    nlinarith [abs_max_zero_sub_le a b, abs_nonneg (a - b), abs_nonneg (max a 0 - max b 0),
      abs_nonneg (max a 0 + max b 0)]
  have hg_reg : IsClarkeRegular quadFun := isClarkeRegular_iff.2 fun r v ↦ by
    rw [hg_dir r v, Metric.tendsto_nhds]; intro ε hε
    filter_upwards [Ioo_mem_nhdsGT (div_pos hε (by positivity : 0 < v ^ 2 + 1))] with t ⟨ht0, ht1⟩
    rw [Real.dist_eq, smul_eq_mul]
    have hb := quadFun_bound r (r + t * v); rw [add_sub_cancel_left] at hb
    have hdiv : (quadFun (r + t * v) - quadFun r) / t - max r 0 * v =
        (quadFun (r + t * v) - quadFun r - max r 0 * (t * v)) / t := by field_simp [ht0.ne']
    calc |(quadFun (r + t * v) - quadFun r) / t - max r 0 * v|
        = |quadFun (r + t * v) - quadFun r - max r 0 * (t * v)| / t := by
          rw [hdiv, abs_div, abs_of_pos ht0]
      _ ≤ |t * v| ^ 2 / t := div_le_div_of_nonneg_right hb ht0.le
      _ = t * v ^ 2 := by rw [sq_abs]; field_simp [ht0.ne']
      _ ≤ t * (v ^ 2 + 1) := mul_le_mul_of_nonneg_left (by linarith) ht0.le
      _ < ε := (lt_div_iff₀ (by positivity)).1 ht1
  have hfin := unitDisk_isFiniteMeasure_surfaceRestrict Γ₃
  refine ⟨isAdmissibleNormalPotential_iff.2 ⟨le_rfl, zero_le_one, le_rfl,
      fun _ ↦ aestronglyMeasurable_const,
      ⟨fun _ ↦ 0, MemLp.zero, (integrable_zero _ _ _).congr
        (Eventually.of_forall fun _ ↦ by simp [quadNormalPotential, quadFun])⟩,
      Eventually.of_forall fun _ ↦ hg_loc, Eventually.of_forall fun _ r ζ hζ ↦ ?_,
      Eventually.of_forall fun _ r ↦ ?_, Eventually.of_forall fun _ ↦ hg_reg⟩,
    isNormalPotentialNegCone_iff.2 (Eventually.of_forall fun _ r s hs ↦ ?_),
    isNormalPotentialPosNeg_iff.2 (Eventually.of_forall fun _ r hr ↦ ?_)⟩
  · change ζ ∈ TauCeti.clarkeSubdiff quadFun r at hζ
    rw [TauCeti.clarkeSubdiff_eq_singleton_of_hasStrictFDerivAt (hg_strict r),
      mem_singleton_iff] at hζ
    rw [hζ, norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs, zero_add, one_mul]
    rcases le_or_gt r 0 with hr0 | hr0 <;> simp [hr0, le_of_lt]
  · change TauCeti.clarkeDirDeriv quadFun r (-r) ≤ 0 * (1 + |r|); rw [hg_dir r (-r), zero_mul]
    rcases le_or_gt r 0 with hr0 | hr0
    · simp [max_eq_right hr0]
    · rw [max_eq_left hr0.le]; nlinarith
  · change TauCeti.clarkeDirDeriv quadFun r (s - r) ≤ 0; rw [hg_dir r (s - r)]
    rcases le_or_gt r 0 with hr0 | hr0
    · simp [max_eq_right hr0]
    · rw [max_eq_left hr0.le]; exact mul_nonpos_of_nonneg_of_nonpos hr0.le (by linarith)
  · by_contra! hr_pos; have h0 := hr (-1) (by norm_num)
    change 0 ≤ TauCeti.clarkeDirDeriv quadFun r (-1 - r) at h0
    rw [hg_dir r (-1 - r), max_eq_left hr_pos.le] at h0; nlinarith

private lemma unitDisk_traceBound_exists :
    ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ w : DiskV,
      ‖vecFrontierTraceEuclidL Nat.zero_lt_two unitDisk_isBoundedLipschitzDomain
        (w : SobolevH1Vec unitDisk)‖ ≤ d₀ * strainNorm w := by
  have hpart := unitDisk_isContactBoundaryPartition
  obtain ⟨hΓ₁_m, _, _, _, _, _, _, hσ₁_pos, _⟩ := isContactBoundaryPartition_iff.1 hpart
  exact exists_traceBound_strain Nat.zero_lt_two unitDisk_isBoundedLipschitzDomain
    unitDisk_isConnected hΓ₁_m hpart.subset_frontier_one hσ₁_pos

private def diskD₀ : ℝ := Classical.choose unitDisk_traceBound_exists
private lemma diskD₀_pos : 0 < diskD₀ := (Classical.choose_spec unitDisk_traceBound_exists).1
private lemma diskD₀_htr (w : DiskV) :
    ‖vecFrontierTraceEuclidL Nat.zero_lt_two unitDisk_isBoundedLipschitzDomain
      (w : SobolevH1Vec unitDisk)‖ ≤ diskD₀ * strainNorm w :=
  (Classical.choose_spec unitDisk_traceBound_exists).2 w

private def diskC : ℝ :=
  1 / (2 * diskD₀ ^ 2 * Real.sqrt (((σ∂ ↑unitDisk).restrict unitDiskΓ₃).real univ) + 1)

private lemma diskC_props :
    0 < diskC ∧ IsSmallFrictionBound unitDisk unitDiskΓ₃ (fun _ ↦ diskC) diskD₀ 1 ∧
      IsSmallFrictionBound unitDisk unitDiskΓ₃ (fun _ ↦ -diskC) diskD₀ 1 := by
  have := unitDisk_isFiniteMeasure_surfaceRestrict unitDiskΓ₃
  let σ₃ := (σ∂ ↑unitDisk).restrict unitDiskΓ₃
  have hc_pos : 0 < diskC := by dsimp [diskC]; positivity
  have hnorm : ∀ a : ℝ, |a| = diskC → (eLpNorm (fun _ : Euc2 ↦ a) 2 σ₃).toReal =
      diskC * Real.sqrt (σ₃.real univ) := fun a ha ↦ by
    have hsq : (eLpNorm (fun _ : Euc2 ↦ a) 2 σ₃).toReal ^ 2 =
        (diskC * Real.sqrt (σ₃.real univ)) ^ 2 := by
      rw [← Lp.norm_toLp (fun _ : Euc2 ↦ a) (memLp_const a), MemLp.norm_toLp_sq (memLp_const a),
        integral_const, smul_eq_mul, Real.norm_eq_abs, ha, mul_pow,
        Real.sq_sqrt measureReal_nonneg, mul_comm]
    exact le_antisymm (le_of_sq_le_sq hsq.le (by positivity))
      (le_of_sq_le_sq hsq.ge ENNReal.toReal_nonneg)
  have hlt : diskD₀ ^ 2 * (diskC * Real.sqrt (σ₃.real univ)) < 1 :=
    (show diskD₀ ^ 2 * (diskC * Real.sqrt (σ₃.real univ)) =
      (diskD₀ ^ 2 * Real.sqrt (σ₃.real univ)) /
        (2 * diskD₀ ^ 2 * Real.sqrt (σ₃.real univ) + 1) by dsimp [diskC]; ring).trans_lt
      ((div_lt_one (by positivity)).2
        (by nlinarith [sq_nonneg diskD₀, Real.sqrt_nonneg (σ₃.real univ)]))
  exact ⟨hc_pos, by rwa [isSmallFrictionBound_iff, hnorm diskC (abs_of_pos hc_pos)],
    by rwa [isSmallFrictionBound_iff, hnorm (-diskC) (by rw [abs_neg, abs_of_pos hc_pos])]⟩

private lemma unitDisk_lam_props :
    (∀ n : ℕ, 0 < ((n : ℝ) + 1)⁻¹) ∧ Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
  ⟨fun _ ↦ by positivity,
    by simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)⟩

private lemma diskN₃_add_smul (u w : DiskV) (r : ℝ) :
    diskN₃ (diskγ₃ (u + r • w)) = diskN₃ (diskγ₃ u) + r • diskN₃ (diskγ₃ w) := by
  simp only [map_add, map_smul]

private lemma diskT₃_add_smul (u w : DiskV) (r : ℝ) :
    diskT₃ (diskγ₃ (u + r • w)) = diskT₃ (diskγ₃ u) + r • diskT₃ (diskγ₃ w) := by
  simp only [map_add, map_smul]

private def rotVec (x : Euc2) : Euc2 := (-x 1) • !₂[1, 0] + x 0 • !₂[0, 1]

private lemma unitDisk_rotational_test :
    ∃ w : DiskV,
      diskN₃ (diskγ₃ w) = 0 ∧
      ∀ᵐ x ∂((σ∂ ↑unitDisk).restrict unitDiskΓ₃), ‖traceVecEval (diskT₃ (diskγ₃ w)) x‖ = 1 := by
  have hΓ₃_m := (isContactBoundaryPartition_iff.1 unitDisk_isContactBoundaryPartition).2.2.1
  let g_rot : Euc2 → Euc2 := fun x ↦ smoothGate (x 1) • rotVec x
  have hrot_cd : ContDiff ℝ ∞ rotVec :=
    (((EuclideanSpace.proj (𝕜 := ℝ) 1 : Euc2 →L[ℝ] ℝ).contDiff.neg).smul contDiff_const).add
      ((EuclideanSpace.proj (𝕜 := ℝ) 0 : Euc2 →L[ℝ] ℝ).contDiff.smul contDiff_const)
  have hg_rot_cd : ContDiff ℝ ∞ g_rot :=
    (smoothGate_contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) 1 : Euc2 →L[ℝ] ℝ).contDiff).smul hrot_cd
  have hw_ex := exists_contactSpace_of_contDiff_eq_zero_on_Γ₁ hg_rot_cd
    (fun x hx ↦ by simp only [g_rot, smoothGate_eq_zero hx.2, zero_smul])
  let w := hw_ex.choose; have hw_tr := hw_ex.choose_spec.2.1; have hw_norm := hw_ex.choose_spec.2.2
  have hrot_perp : ∀ x : Euc2, ⟪rotVec x, x⟫_ℝ = 0 := fun x ↦ by
    rw [rotVec, inner_add_left, real_inner_smul_left, real_inner_smul_left, PiLp.inner_apply,
      PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Real.inner_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]; ring
  have hw_N0_ae : (diskN₃ (diskγ₃ w) : Euc2 → ℝ) =ᵐ[(σ∂ ↑unitDisk).restrict unitDiskΓ₃] 0 := by
    filter_upwards [hw_norm] with x hx
    rw [hx, Pi.zero_apply]; dsimp only [g_rot]; rw [real_inner_smul_left, hrot_perp x, mul_zero]
  have hw_N0 : diskN₃ (diskγ₃ w) = 0 := Lp.eq_zero_iff_ae_eq_zero.2 hw_N0_ae
  refine ⟨w, hw_N0, ?_⟩
  filter_upwards [traceVecEval_tangentialCompL_ae unitDiskΓ₃ unitDisk_isBoundaryOutwardNormal
      measurable_id (diskγ₃ w), hw_tr, ae_restrict_mem hΓ₃_m, hw_N0_ae] with x hτ htr_x hxΓ₃ hN0
  have hR : ‖rotVec x‖ = 1 := by
    rw [← mem_sphere_zero_iff_norm.1 hxΓ₃.1, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [rotVec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
  rw [hτ, hN0, Pi.zero_apply, zero_smul, sub_zero, htr_x]
  dsimp only [g_rot]; rw [smoothGate_eq_one hxΓ₃.2, one_smul, hR]

private lemma traceVecEval_add_ae (ξ η : TraceSpace unitDisk unitDiskΓ₃) :
    traceVecEval (ξ + η) =ᵐ[(σ∂ ↑unitDisk).restrict unitDiskΓ₃]
      fun x ↦ traceVecEval ξ x + traceVecEval η x :=
  (ae_all_iff.mpr fun i ↦ (Lp.coeFn_add (ξ i) (η i)).mono fun _ h ↦ h).mono fun _ h ↦ PiLp.ext h

private lemma traceVecEval_smul_ae (c : ℝ) (ξ : TraceSpace unitDisk unitDiskΓ₃) :
    traceVecEval (c • ξ) =ᵐ[(σ∂ ↑unitDisk).restrict unitDiskΓ₃]
      fun x ↦ c • traceVecEval ξ x :=
  (ae_all_iff.mpr fun i ↦ (Lp.coeFn_smul c (ξ i)).mono fun _ h ↦ h).mono fun _ h ↦ PiLp.ext h

private lemma trace_neg_midpoint_pt (ξ η : TraceSpace unitDisk unitDiskΓ₃) {c t : ℝ}
    (hc : 0 ≤ c) (ht : 0 ≤ t)
    (hη : ∀ᵐ x ∂((σ∂ ↑unitDisk).restrict unitDiskΓ₃), ‖traceVecEval η x‖ = 1) :
    (fun x ↦ (-c) * ‖traceVecEval (ξ + t • η) x‖ + (-c) * ‖traceVecEval (ξ + (-t) • η) x‖ -
      2 * ((-c) * ‖traceVecEval ξ x‖)) ≤ᵐ[(σ∂ ↑unitDisk).restrict unitDiskΓ₃]
      fun x ↦ (-2 * c) * (t - ‖traceVecEval ξ x‖) := by
  filter_upwards [traceVecEval_add_ae ξ (t • η), traceVecEval_add_ae ξ ((-t) • η),
    traceVecEval_smul_ae t η, traceVecEval_smul_ae (-t) η, hη] with x hp hm hsp hsm hxτ
  have htri : 2 * t ≤ ‖traceVecEval (ξ + t • η) x‖ + ‖traceVecEval (ξ + (-t) • η) x‖ := by
    rw [hp, hm, hsp, hsm]
    have hdiff_v : (2 * t) • traceVecEval η x =
        (traceVecEval ξ x + t • traceVecEval η x) -
          (traceVecEval ξ x + (-t) • traceVecEval η x) := by
      rw [neg_smul, sub_add_eq_sub_sub, add_sub_cancel_left, sub_neg_eq_add, ← add_smul,
        show t + t = 2 * t by ring]
    calc 2 * t = ‖(2 * t) • traceVecEval η x‖ := by
          rw [norm_smul, Real.norm_of_nonneg (mul_nonneg zero_le_two ht), hxτ, mul_one]
      _ ≤ _ := hdiff_v ▸ norm_sub_le _ _
  calc (-c) * ‖traceVecEval (ξ + t • η) x‖ + (-c) * ‖traceVecEval (ξ + (-t) • η) x‖ -
        2 * ((-c) * ‖traceVecEval ξ x‖)
      = (-c) * (‖traceVecEval (ξ + t • η) x‖ + ‖traceVecEval (ξ + (-t) • η) x‖) +
          2 * c * ‖traceVecEval ξ x‖ := by ring
    _ ≤ (-c) * (2 * t) + 2 * c * ‖traceVecEval ξ x‖ :=
        add_le_add_left (mul_le_mul_of_nonpos_left htri (neg_nonpos.2 hc)) _
    _ = (-2 * c) * (t - ‖traceVecEval ξ x‖) := by ring

private lemma unitDisk_phi_neg_midpoint (u w : DiskV) {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t)
    (hw_τ : ∀ᵐ x ∂((σ∂ ↑unitDisk).restrict unitDiskΓ₃), ‖traceVecEval (diskT₃ (diskγ₃ w)) x‖ = 1) :
    diskPhi (fun _ ↦ -c) (u + t • w) + diskPhi (fun _ ↦ -c) (u + (-t) • w) -
      2 * diskPhi (fun _ ↦ -c) u ≤
      ∫ x in unitDiskΓ₃, (-2 * c) * (t - ‖traceVecEval (diskT₃ (diskγ₃ u)) x‖) ∂σ∂ ↑unitDisk := by
  have := unitDisk_isFiniteMeasure_surfaceRestrict unitDiskΓ₃
  let F_b : Euc2 → ℝ := fun _ ↦ -c
  have hFb : MemLp F_b 2 ((σ∂ ↑unitDisk).restrict unitDiskΓ₃) := memLp_const (-c)
  have hIp := integrable_friction_tangential Nat.zero_lt_two unitDisk_isBoundaryOutwardNormal
    measurable_id hFb (u + t • w)
  have hIm := integrable_friction_tangential Nat.zero_lt_two unitDisk_isBoundaryOutwardNormal
    measurable_id hFb (u + (-t) • w)
  have hIu := integrable_friction_tangential Nat.zero_lt_two unitDisk_isBoundaryOutwardNormal
    measurable_id hFb u
  have hpa : ∀ v : DiskV, diskPhi F_b v = ∫ x in unitDiskΓ₃,
      F_b x * ‖traceVecEval (diskT₃ (diskγ₃ v)) x‖ ∂σ∂ ↑unitDisk := fun v ↦
    contactPhi_apply Nat.zero_lt_two unitDisk_isBoundedLipschitzDomain unitDiskΓ₁ unitDiskΓ₃ id
      unitDisk_isBoundaryOutwardNormal measurable_id v
  have hlhs : diskPhi F_b (u + t • w) + diskPhi F_b (u + (-t) • w) - 2 * diskPhi F_b u =
      ∫ x in unitDiskΓ₃, (F_b x * ‖traceVecEval (diskT₃ (diskγ₃ (u + t • w))) x‖ +
        F_b x * ‖traceVecEval (diskT₃ (diskγ₃ (u + (-t) • w))) x‖) -
        2 * (F_b x * ‖traceVecEval (diskT₃ (diskγ₃ u)) x‖) ∂σ∂ ↑unitDisk :=
    (congrArg₂ (· - ·) ((congrArg₂ (· + ·) (hpa _) (hpa _)).trans (integral_add hIp hIm).symm)
      ((congrArg (2 * ·) (hpa _)).trans (integral_const_mul 2 _).symm)).trans
      (integral_sub (hIp.add hIm) (hIu.const_mul 2)).symm
  have hpt : (fun x ↦ (F_b x * ‖traceVecEval (diskT₃ (diskγ₃ (u + t • w))) x‖ +
      F_b x * ‖traceVecEval (diskT₃ (diskγ₃ (u + (-t) • w))) x‖) -
      2 * (F_b x * ‖traceVecEval (diskT₃ (diskγ₃ u)) x‖)) ≤ᵐ[
      (σ∂ ↑unitDisk).restrict unitDiskΓ₃]
      fun x ↦ (-2 * c) * (t - ‖traceVecEval (diskT₃ (diskγ₃ u)) x‖) := by
    filter_upwards [trace_neg_midpoint_pt (diskT₃ (diskγ₃ u)) (diskT₃ (diskγ₃ w)) hc ht hw_τ]
      with x hx
    have h1 := congrArg (fun ξ ↦ (-c) * ‖traceVecEval ξ x‖) (diskT₃_add_smul u w t)
    have h2 := congrArg (fun ξ ↦ (-c) * ‖traceVecEval ξ x‖) (diskT₃_add_smul u w (-t))
    exact (congrArg₂ (· - ·) (congrArg₂ (· + ·) h1 h2) rfl).trans_le hx
  have hu_τ_int := (memLp_traceVecEval (diskT₃ (diskγ₃ u))).norm.integrable one_le_two
  have hint := integral_mono_ae ((hIp.add hIm).sub (hIu.const_mul 2))
    (((integrable_const t).sub hu_τ_int).const_mul (-2 * c)) hpt
  exact hlhs.trans_le hint

private lemma unitDisk_no_solPc_neg (u : DiskV)
    (hu : IsSolPc Nat.zero_lt_two unitDisk_isBoundedLipschitzDomain unitDiskΓ₁ unitDiskΓ₂
      unitDiskΓ₃ id unitDisk_isBoundaryOutwardNormal measurable_id
      (fun _ ε ↦ ε) (fun _ ↦ -diskC) 0 0 u) : False := by
  have hσ₃_pos :=
    (isContactBoundaryPartition_iff.1 unitDisk_isContactBoundaryPartition).2.2.2.2.2.2.2.2
  have := unitDisk_isFiniteMeasure_surfaceRestrict unitDiskΓ₃
  have := unitDisk_isFiniteMeasure_surfaceRestrict unitDiskΓ₂
  let F_b : Euc2 → ℝ := fun _ ↦ -diskC
  have hFb_mem : MemLp F_b 2 ((σ∂ ↑unitDisk).restrict unitDiskΓ₃) := memLp_const (-diskC)
  have hu' := isSolP_iff.1
    ((isSolPc_iff_isSolP unitDisk_id_isAdmissibleElasticityOp hFb_mem MemLp.zero MemLp.zero).1 hu)
  obtain ⟨w, hw_N0, hw_τ⟩ := unitDisk_rotational_test
  have hσ₃_pos_real : 0 < ((σ∂ ↑unitDisk).restrict unitDiskΓ₃).real univ := ENNReal.toReal_pos
    (by rw [Measure.restrict_apply_univ]; exact hσ₃_pos.ne')
    (measure_ne_top ((σ∂ ↑unitDisk).restrict unitDiskΓ₃) univ)
  have ht_ex : ∃ t : ℝ, 0 < t ∧ ((σ∂ ↑unitDisk).restrict unitDiskΓ₃).real univ * t =
      ∫ x in unitDiskΓ₃, ‖traceVecEval (diskT₃ (diskγ₃ u)) x‖ ∂σ∂ ↑unitDisk + 1 :=
    ⟨(∫ x in unitDiskΓ₃, ‖traceVecEval (diskT₃ (diskγ₃ u)) x‖ ∂σ∂ ↑unitDisk + 1) /
      ((σ∂ ↑unitDisk).restrict unitDiskΓ₃).real univ,
     div_pos (add_pos_of_nonneg_of_pos (integral_nonneg fun _ ↦ norm_nonneg _) zero_lt_one)
       hσ₃_pos_real, mul_div_cancel₀ _ hσ₃_pos_real.ne'⟩
  obtain ⟨t, ht_pos, ht_eq⟩ := ht_ex
  have hu_τ_int := (memLp_traceVecEval (diskT₃ (diskγ₃ u))).norm.integrable one_le_two
  have hmemK : ∀ r : ℝ, u + r • w ∈ diskK := fun r ↦ by
    rw [mem_contactK_iff, diskN₃_add_smul u w r, hw_N0, smul_zero, add_zero]
    exact mem_contactK_iff.1 hu'.1
  have hrhs0 : ∀ v : DiskV, contactRhs Nat.zero_lt_two unitDisk_isBoundedLipschitzDomain
      unitDiskΓ₁ unitDiskΓ₂ MemLp.zero MemLp.zero v = 0 := fun v ↦
    (contactRhs_apply Nat.zero_lt_two unitDisk_isBoundedLipschitzDomain unitDiskΓ₁ unitDiskΓ₂
      MemLp.zero MemLp.zero v).trans (by simp)
  have htest : ∀ r : ℝ, 0 ≤ diskOpA u (r • w) + diskPhi F_b (u + r • w) - diskPhi F_b u :=
    fun r ↦ by
      have hvi := hu'.2 (u + r • w) (hmemK r)
      have hsub : u + r • w - u = r • w := add_sub_cancel_left u (r • w)
      have hlhs : contactRhs Nat.zero_lt_two unitDisk_isBoundedLipschitzDomain unitDiskΓ₁ unitDiskΓ₂
          MemLp.zero MemLp.zero (u + r • w - u) = 0 := (congrArg _ hsub).trans (hrhs0 (r • w))
      have hA : diskOpA u (u + r • w - u) = diskOpA u (r • w) := congrArg (diskOpA u) hsub
      exact hlhs.symm.trans_le
        (hvi.trans_eq (congrArg (fun x ↦ x + diskPhi F_b (u + r • w) - diskPhi F_b u) hA))
  have h0w : t • w + (-t) • w = 0 :=
    ((add_smul t (-t) w).symm.trans (congrArg (· • w) (add_neg_cancel t))).trans (zero_smul ℝ w)
  have hA0 : diskOpA u (t • w) + diskOpA u ((-t) • w) = 0 :=
    ((diskOpA u).map_add (t • w) ((-t) • w)).symm.trans
      ((congrArg (diskOpA u) h0w).trans (map_zero (diskOpA u)))
  have hphi_sum : 0 ≤ diskPhi F_b (u + t • w) + diskPhi F_b (u + (-t) • w) - 2 * diskPhi F_b u :=
    by linarith only [htest t, htest (-t), hA0]
  have hc_pos := diskC_props.1
  have hle_rhs := hphi_sum.trans (unitDisk_phi_neg_midpoint u w hc_pos.le ht_pos.le hw_τ)
  have hrhs_val : ∫ x in unitDiskΓ₃, (-2 * diskC) *
      (t - ‖traceVecEval (diskT₃ (diskγ₃ u)) x‖) ∂σ∂ ↑unitDisk = -2 * diskC :=
    ((integral_const_mul (-2 * diskC) _).trans (congrArg ((-2 * diskC) * ·)
      ((integral_sub (integrable_const t) hu_τ_int).trans
        (congrArg₂ (· - ·) ((integral_const t).trans ((smul_eq_mul _ t).trans ht_eq)) rfl)))).trans
      (by ring)
  rw [hrhs_val] at hle_rhs; linarith only [hle_rhs, hc_pos]

/-- **Literal Counterexample to Theorem 6 without `IsNonnegFrictionBound`** (`\label{t5}`,
`main.tex:949-1036`): on the unit disk `B(0, 1) ⊂ ℝ²` with positive-measure clamped/free/contact
partition and constant negative friction bound `F_b ≡ -c < 0` satisfying `(sm)`, EVERY literal
hypothesis of Theorem 6 holds, yet Problem `\mathcal{P}^c` has no solution. -/
theorem theorem_6_literal_counterexample :
    ∃ (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
      (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
      (Γ₁ Γ₂ Γ₃ : Set (EuclideanSpace ℝ (Fin 2)))
      (ν : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (hν : IsBoundaryOutwardNormal (Ω : Set (EuclideanSpace ℝ (Fin 2))) ν)
      (hν_meas : Measurable ν) (Lℱ mℱ d₀ : ℝ)
      (ℱ : EuclideanSpace ℝ (Fin 2) → SymmTensor 2 → SymmTensor 2)
      (F_b : EuclideanSpace ℝ (Fin 2) → ℝ)
      (f₀ f₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (c₀ν c₁ν dν : ℝ) (jν : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) (lam : ℕ → ℝ),
      IsConnected (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
      (∀ k : ℕ, 1 ≤ k → IsBoundedCkHolderDomain k 0 (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      ContDiff ℝ ∞ ν ∧
      IsContactBoundaryPartition Ω Γ₁ Γ₂ Γ₃ ∧
      IsAdmissibleElasticityOp Ω Lℱ mℱ ℱ ∧ IsAdmissibleContactLoads Ω Γ₂ Γ₃ F_b f₀ f₂ ∧
      (0 < d₀ ∧ ∀ w : ContactSpace Nat.zero_lt_two hΩ Γ₁,
        ‖vecFrontierTraceEuclidL Nat.zero_lt_two hΩ (w : SobolevH1Vec Ω)‖ ≤ d₀ * strainNorm w) ∧
      IsSmallFrictionBound Ω Γ₃ F_b d₀ mℱ ∧ (∀ n, 0 < lam n) ∧ Tendsto lam atTop (𝓝 0) ∧
      IsAdmissibleNormalPotential Ω Γ₃ c₀ν c₁ν dν jν ∧ IsNormalPotentialNegCone Ω Γ₃ jν ∧
      IsNormalPotentialPosNeg Ω Γ₃ jν ∧
      HasConstantNormalTrace Nat.zero_lt_two hΩ Γ₁ Γ₃ ν hν hν_meas ∧ (∀ x, F_b x < 0) ∧
      ¬ ∃ u : ContactSpace Nat.zero_lt_two hΩ Γ₁,
        IsSolPc Nat.zero_lt_two hΩ Γ₁ Γ₂ Γ₃ ν hν hν_meas ℱ F_b f₀ f₂ u := by
  have := unitDisk_isFiniteMeasure_surfaceRestrict unitDiskΓ₃
  have := unitDisk_isFiniteMeasure_surfaceRestrict unitDiskΓ₂
  have hLoads : IsAdmissibleContactLoads unitDisk unitDiskΓ₂ unitDiskΓ₃ (fun _ ↦ -diskC) 0 0 :=
    isAdmissibleContactLoads_iff.2 ⟨memLp_const (-diskC), MemLp.zero, MemLp.zero⟩
  have hj := quadNormalPotential_props (Γ₃ := unitDiskΓ₃)
  have hSmooth : ∀ k : ℕ, 1 ≤ k → IsBoundedCkHolderDomain k 0 (unitDisk : Set Euc2) :=
    fun k hk ↦ isBoundedCkHolderDomain_ball le_rfl hk le_rfl zero_le_one one_pos 0
  refine ⟨unitDisk, unitDisk_isBoundedLipschitzDomain, unitDiskΓ₁, unitDiskΓ₂, unitDiskΓ₃, id,
    unitDisk_isBoundaryOutwardNormal, measurable_id, 1, 1, diskD₀, fun _ ε ↦ ε, fun _ ↦ -diskC,
    0, 0, 0, 1, 0, quadNormalPotential, fun n ↦ ((n : ℝ) + 1)⁻¹, unitDisk_isConnected, hSmooth,
    contDiff_id, unitDisk_isContactBoundaryPartition, unitDisk_id_isAdmissibleElasticityOp, hLoads,
    ⟨diskD₀_pos, diskD₀_htr⟩, diskC_props.2.2, unitDisk_lam_props.1, unitDisk_lam_props.2, hj.1,
    hj.2.1, hj.2.2, unitDisk_hasConstantNormalTrace, fun _ ↦ neg_lt_zero.2 diskC_props.1, ?_⟩
  rintro ⟨u, hu⟩; exact unitDisk_no_solPc_neg u hu

private def bumpChi (x : Euc2) : ℝ :=
  Real.smoothTransition (2 - 8 * ((x 0) ^ 2 + (x 1) ^ 2))

private lemma bumpChi_props :
    ContDiff ℝ ∞ bumpChi ∧ (∀ x ∈ sphere (0 : Euc2) 1, bumpChi x = 0) ∧
      0 < ∫ x in ↑unitDisk, bumpChi x := by
  have hcd : ContDiff ℝ ∞ bumpChi := Real.smoothTransition.contDiff.comp (contDiff_const.sub
    (contDiff_const.mul (((EuclideanSpace.proj (𝕜 := ℝ) 0 : Euc2 →L[ℝ] ℝ).contDiff.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) 1 : Euc2 →L[ℝ] ℝ).contDiff.pow 2))))
  have hsphere : ∀ x ∈ sphere (0 : Euc2) 1, bumpChi x = 0 := fun x hx ↦ by
    have hn := mem_sphere_zero_iff_norm.1 hx
    rw [← sq_eq_sq₀ (norm_nonneg x) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hn
    simp only [Real.norm_eq_abs, sq_abs, one_pow] at hn
    dsimp only [bumpChi]; rw [hn, Real.smoothTransition.zero_of_nonpos (by norm_num)]
  have hint : Integrable bumpChi (volume.restrict ↑unitDisk) :=
    (hcd.continuous.continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : Euc2) 1)).mono_set ball_subset_closedBall
  have hpos_int : (volume.restrict (ball (0 : Euc2) (1 / 4))).real univ ≤
      ∫ x in ↑unitDisk, bumpChi x := by
    have hset : ∫ x in ball (0 : Euc2) (1 / 4), (1 : ℝ) ≤ ∫ x in ↑unitDisk, bumpChi x :=
      calc ∫ x in ball (0 : Euc2) (1 / 4), (1 : ℝ)
          = ∫ x in ball (0 : Euc2) (1 / 4), bumpChi x := integral_congr_ae <| by
            filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
            have hn2 : (x 0) ^ 2 + (x 1) ^ 2 = ‖x‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
            have h_lt : (x 0) ^ 2 + (x 1) ^ 2 < 1 / 16 := by
              rw [hn2]; nlinarith [mem_ball_zero_iff.1 hx, norm_nonneg x]
            exact (Real.smoothTransition.one_of_one_le (by linarith)).symm
        _ ≤ ∫ x in ↑unitDisk, bumpChi x := setIntegral_mono_set hint
            (Eventually.of_forall fun _ ↦ Real.smoothTransition.nonneg _)
            (Eventually.of_forall fun _ hx ↦ ball_subset_ball (by norm_num) hx)
    simpa [integral_const, smul_eq_mul] using hset
  have hvol_pos : 0 < (volume.restrict (ball (0 : Euc2) (1 / 4))).real univ := by
    rw [Measure.real_def, Measure.restrict_apply_univ]
    exact ENNReal.toReal_pos (measure_ball_pos volume _ (by norm_num)).ne' measure_ball_lt_top.ne
  exact ⟨hcd, hsphere, hvol_pos.trans_le hpos_int⟩

private lemma unitDisk_solPc_pos_ne_zero (u : DiskV)
    (hu : IsSolPc Nat.zero_lt_two unitDisk_isBoundedLipschitzDomain unitDiskΓ₁ unitDiskΓ₂
      unitDiskΓ₃ id unitDisk_isBoundaryOutwardNormal measurable_id
      (fun _ ε ↦ ε) (fun _ ↦ diskC) (fun _ ↦ !₂[1, 0]) 0 u) : u ≠ 0 := by
  have hΓ₃_m := (isContactBoundaryPartition_iff.1 unitDisk_isContactBoundaryPartition).2.2.1
  have := unitDisk_isFiniteMeasure_surfaceRestrict unitDiskΓ₃
  have := unitDisk_isFiniteMeasure_surfaceRestrict unitDiskΓ₂
  have : IsFiniteMeasure (volume.restrict (unitDisk : Set Euc2)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  let F_b : Euc2 → ℝ := fun _ ↦ diskC; let f₀ : Euc2 → Euc2 := fun _ ↦ !₂[1, 0]
  have hFb_mem : MemLp F_b 2 ((σ∂ ↑unitDisk).restrict unitDiskΓ₃) := memLp_const diskC
  have hf₀ : MemLp f₀ 2 (volume.restrict ↑unitDisk) := memLp_const _
  have hu' := isSolP_iff.1
    ((isSolPc_iff_isSolP unitDisk_id_isAdmissibleElasticityOp hFb_mem hf₀ MemLp.zero).1 hu)
  intro hu0; rw [hu0] at hu'
  let g_bump : Euc2 → Euc2 := fun x ↦ bumpChi x • !₂[1, 0]
  have hg_sphere : ∀ x ∈ sphere (0 : Euc2) 1, g_bump x = 0 := fun x hx ↦ by
    dsimp only [g_bump]; rw [bumpChi_props.2.1 x hx, zero_smul]
  obtain ⟨v, hv_val, hv_tr, hv_norm⟩ := exists_contactSpace_of_contDiff_eq_zero_on_Γ₁
    (bumpChi_props.1.smul contDiff_const) (fun x hx ↦ hg_sphere x hx.1)
  have hv_K : v ∈ diskK := by
    rw [mem_contactK_iff]
    filter_upwards [hv_norm, ae_restrict_mem hΓ₃_m] with x hnx hxΓ₃
    rw [Pi.zero_apply, hnx]; change ⟪g_bump x, x⟫_ℝ ≤ 0; rw [hg_sphere x hxΓ₃.1, inner_zero_left]
  have hvi := hu'.2 v hv_K
  have hA0 : diskOpA 0 (v - 0) = 0 := by
    rw [sub_zero, contactOpA_apply]; refine integral_eq_zero_of_ae ?_
    have h0 : ∀ i j : Fin 2, ((sobolevSymmStrainL (0 : SobolevH1Vec unitDisk) i j : Lp ℝ 2 _) :
        Euc2 → ℝ) =ᵐ[volume.restrict ↑unitDisk] 0 := fun i j ↦ by
      rw [map_zero, PiLp.zero_apply, PiLp.zero_apply]; exact Lp.coeFn_zero ℝ 2 _
    filter_upwards [ae_all_iff.2 fun i ↦ ae_all_iff.2 (h0 i)] with x hx
    have hs0 : strainEval ((0 : DiskV) : SobolevH1Vec unitDisk) x = 0 :=
      Subtype.ext (PiLp.ext fun i ↦ PiLp.ext fun j ↦ by
        simp only [Submodule.coe_zero, strainEval_apply, hx i j, Pi.zero_apply]; rfl)
    rw [hs0, inner_zero_left]; rfl
  have hnorm0 : ∀ x ∈ sphere (0 : Euc2) 1, ‖g_bump x - ⟪g_bump x, x⟫_ℝ • id x‖ = 0 :=
    fun x hx ↦ by rw [hg_sphere x hx, inner_zero_left, zero_smul, sub_zero, norm_zero]
  have hphi_v : diskPhi F_b v = 0 := by
    refine (contactPhi_apply Nat.zero_lt_two unitDisk_isBoundedLipschitzDomain unitDiskΓ₁ unitDiskΓ₃
      id unitDisk_isBoundaryOutwardNormal measurable_id v).trans (integral_eq_zero_of_ae ?_)
    filter_upwards [traceVecEval_tangentialCompL_ae unitDiskΓ₃ unitDisk_isBoundaryOutwardNormal
        measurable_id (diskγ₃ v), hv_tr, hv_norm, ae_restrict_mem hΓ₃_m] with x hτ htx hnx hxΓ₃
    have heq : traceVecEval (diskT₃ (diskγ₃ v)) x = g_bump x - ⟪g_bump x, x⟫_ℝ • id x :=
      hτ.trans (congrArg₂ (· - ·) htx (congrArg (· • id x) hnx))
    have hval : F_b x * ‖traceVecEval (diskT₃ (diskγ₃ v)) x‖ = 0 := by
      rw [heq, hnorm0 x hxΓ₃.1, mul_zero]
    exact hval.trans (@Pi.zero_apply _ (fun _ ↦ ℝ) _ x).symm
  have hphi_0 : diskPhi F_b 0 = 0 := by
    refine (contactPhi_apply Nat.zero_lt_two unitDisk_isBoundedLipschitzDomain unitDiskΓ₁ unitDiskΓ₃
      id unitDisk_isBoundaryOutwardNormal measurable_id 0).trans (integral_eq_zero_of_ae ?_)
    have h0t : ∀ i : Fin 2, (((diskT₃ (diskγ₃ 0) i : Lp ℝ 2 _) : Euc2 → ℝ)) =ᵐ[
        (σ∂ ↑unitDisk).restrict unitDiskΓ₃] 0 :=
      fun i ↦ by
        rw [(diskγ₃).map_zero, (diskT₃).map_zero, PiLp.zero_apply]
        exact Lp.coeFn_zero ℝ 2 _
    filter_upwards [ae_all_iff.2 h0t] with x hx
    have hval : F_b x * ‖traceVecEval (diskT₃ (diskγ₃ 0)) x‖ = 0 := by
      rw [show traceVecEval (diskT₃ (diskγ₃ 0)) x = 0 from PiLp.ext fun i ↦ hx i,
        norm_zero, mul_zero]
    exact hval.trans (@Pi.zero_apply _ (fun _ ↦ ℝ) _ x).symm
  have hrhs_eq : contactRhs Nat.zero_lt_two unitDisk_isBoundedLipschitzDomain unitDiskΓ₁ unitDiskΓ₂
      hf₀ MemLp.zero (v - 0) = ∫ x in ↑unitDisk, bumpChi x := by
    have hf0_eq : ∫ x in ↑unitDisk, ⟪f₀ x, valueVecEval (v : SobolevH1Vec unitDisk) x⟫_ℝ =
        ∫ x in ↑unitDisk, bumpChi x := by
      refine integral_congr_ae ?_; filter_upwards [hv_val] with x hx
      rw [hx]; dsimp only [f₀]; change ⟪(!₂[1, 0] : Euc2), g_bump x⟫_ℝ = bumpChi x
      dsimp only [g_bump]
      rw [real_inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial, Fin.sum_univ_two, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
    have h0₂ : ∫ x in unitDiskΓ₂, ⟪(0 : Euc2 → Euc2) x,
        traceVecEval (contactTraceL Nat.zero_lt_two unitDisk_isBoundedLipschitzDomain
          unitDiskΓ₁ unitDiskΓ₂ v) x⟫_ℝ ∂σ∂ ↑unitDisk = 0 := by simp
    exact (congrArg (contactRhs Nat.zero_lt_two unitDisk_isBoundedLipschitzDomain unitDiskΓ₁
      unitDiskΓ₂ hf₀ MemLp.zero) (sub_zero v)).trans
      ((contactRhs_apply Nat.zero_lt_two unitDisk_isBoundedLipschitzDomain unitDiskΓ₁ unitDiskΓ₂
        hf₀ MemLp.zero v).trans ((congrArg₂ (· + ·) hf0_eq h0₂).trans (add_zero _)))
  have hrhs0_eq : diskOpA 0 (v - 0) + diskPhi F_b v - diskPhi F_b 0 = 0 :=
    (congrArg₂ (· - ·) ((congrArg₂ (· + ·) hA0 hphi_v).trans (zero_add 0)) hphi_0).trans
      (sub_zero 0)
  exact not_lt_of_ge (hrhs_eq.symm.trans_le (hvi.trans_eq hrhs0_eq)) bumpChi_props.2.2

/-- **Joint Non-Vacuity Witness for Section 4 (`theorem_6_repaired`)**: on the unit disk
`B(0, 1) ⊂ ℝ²` with positive-measure clamped/free/contact partition, body force `f₀ = (1, 0)`, and
positive constant friction bound `F_b ≡ c > 0` satisfying `(sm)`, ALL hypotheses of
`theorem_6_repaired` hold jointly and the unique solution `u` is nontrivial (`u ≠ 0`). -/
theorem exists_section_4_nonvacuity_witness :
    ∃ (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
      (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
      (Γ₁ Γ₂ Γ₃ : Set (EuclideanSpace ℝ (Fin 2)))
      (ν : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (hν : IsBoundaryOutwardNormal (Ω : Set (EuclideanSpace ℝ (Fin 2))) ν)
      (hν_meas : Measurable ν) (Lℱ mℱ d₀ : ℝ)
      (ℱ : EuclideanSpace ℝ (Fin 2) → SymmTensor 2 → SymmTensor 2)
      (F_b : EuclideanSpace ℝ (Fin 2) → ℝ)
      (f₀ f₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (c₀ν c₁ν dν : ℝ) (jν : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) (lam : ℕ → ℝ)
      (u : ContactSpace Nat.zero_lt_two hΩ Γ₁)
      (uSeq : ℕ → ContactSpace Nat.zero_lt_two hΩ Γ₁),
      IsConnected (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
      (∀ k : ℕ, 1 ≤ k → IsBoundedCkHolderDomain k 0 (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      ContDiff ℝ ∞ ν ∧
      IsContactBoundaryPartition Ω Γ₁ Γ₂ Γ₃ ∧
      IsAdmissibleElasticityOp Ω Lℱ mℱ ℱ ∧ IsAdmissibleContactLoads Ω Γ₂ Γ₃ F_b f₀ f₂ ∧
      IsNonnegFrictionBound Ω Γ₃ F_b ∧
      (0 < d₀ ∧ ∀ w : ContactSpace Nat.zero_lt_two hΩ Γ₁,
        ‖vecFrontierTraceEuclidL Nat.zero_lt_two hΩ (w : SobolevH1Vec Ω)‖ ≤ d₀ * strainNorm w) ∧
      IsSmallFrictionBound Ω Γ₃ F_b d₀ mℱ ∧
      IsAdmissibleNormalPotential Ω Γ₃ c₀ν c₁ν dν jν ∧ IsNormalPotentialNegCone Ω Γ₃ jν ∧
      IsNormalPotentialPosNeg Ω Γ₃ jν ∧
      HasConstantNormalTrace Nat.zero_lt_two hΩ Γ₁ Γ₃ ν hν hν_meas ∧
      (∀ n, 0 < lam n) ∧ Tendsto lam atTop (𝓝 0) ∧
      IsSolPc Nat.zero_lt_two hΩ Γ₁ Γ₂ Γ₃ ν hν hν_meas ℱ F_b f₀ f₂ u ∧
      (∀ n, IsSolPcn Nat.zero_lt_two hΩ Γ₁ Γ₂ Γ₃ ν hν hν_meas ℱ F_b f₀ f₂ jν
        (lam n) (uSeq n)) ∧
      Tendsto uSeq atTop (𝓝 u) ∧ Tendsto (fun n ↦ strainNorm (uSeq n - u)) atTop (𝓝 0) ∧
      u ≠ 0 := by
  have := unitDisk_isFiniteMeasure_surfaceRestrict unitDiskΓ₃
  have := unitDisk_isFiniteMeasure_surfaceRestrict unitDiskΓ₂
  have : IsFiniteMeasure (volume.restrict (unitDisk : Set Euc2)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hLoads : IsAdmissibleContactLoads unitDisk unitDiskΓ₂ unitDiskΓ₃ (fun _ ↦ diskC)
      (fun _ ↦ !₂[1, 0]) 0 :=
    isAdmissibleContactLoads_iff.2 ⟨memLp_const diskC, memLp_const _, MemLp.zero⟩
  have hFb_nn : IsNonnegFrictionBound unitDisk unitDiskΓ₃ (fun _ ↦ diskC) :=
    isNonnegFrictionBound_iff.2 (Eventually.of_forall fun _ ↦ diskC_props.1.le)
  have hj := quadNormalPotential_props (Γ₃ := unitDiskΓ₃)
  have hSmooth : ∀ k : ℕ, 1 ≤ k → IsBoundedCkHolderDomain k 0 (unitDisk : Set Euc2) :=
    fun k hk ↦ isBoundedCkHolderDomain_ball le_rfl hk le_rfl zero_le_one one_pos 0
  have ht6 := theorem_6_repaired Nat.zero_lt_two
    unitDisk_isBoundedLipschitzDomain unitDisk_isConnected unitDisk_isContactBoundaryPartition
    unitDisk_isBoundaryOutwardNormal measurable_id unitDisk_id_isAdmissibleElasticityOp
    hLoads hFb_nn diskD₀_pos diskD₀_htr diskC_props.2.1 hj.1 hj.2.1 hj.2.2
    unitDisk_hasConstantNormalTrace unitDisk_lam_props.1 unitDisk_lam_props.2
  let u := ht6.1.choose; have hu := ht6.1.choose_spec.1
  choose uSeq huSeq using ht6.2.1; have hconv := ht6.2.2 u hu uSeq huSeq
  exact ⟨unitDisk, unitDisk_isBoundedLipschitzDomain, unitDiskΓ₁, unitDiskΓ₂, unitDiskΓ₃, id,
    unitDisk_isBoundaryOutwardNormal, measurable_id, 1, 1, diskD₀, fun _ ε ↦ ε, fun _ ↦ diskC,
    fun _ ↦ !₂[1, 0], 0, 0, 1, 0, quadNormalPotential, fun n ↦ ((n : ℝ) + 1)⁻¹, u, uSeq,
    unitDisk_isConnected, hSmooth, contDiff_id, unitDisk_isContactBoundaryPartition,
    unitDisk_id_isAdmissibleElasticityOp, hLoads, hFb_nn, ⟨diskD₀_pos, diskD₀_htr⟩,
    diskC_props.2.1, hj.1, hj.2.1, hj.2.2, unitDisk_hasConstantNormalTrace, unitDisk_lam_props.1,
    unitDisk_lam_props.2, hu, huSeq, hconv.1, hconv.2, unitDisk_solPc_pos_ne_zero u hu⟩

end UnitDiskCounterexampleAndWitness

end Papers.arxiv_2409_16031
