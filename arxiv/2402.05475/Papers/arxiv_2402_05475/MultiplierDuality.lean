module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Kushpel, "Optimal linear
   approximation and isometric extensions", arXiv:2402.05475v1, https://arxiv.org/abs/2402.05475.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2402.05475/README.md.
-/

public import Papers.arxiv_2402_05475.FourierBlockOperators
public import PaperLib.Analysis.BanachLocalTheory.BanachMazur
public import TauCeti.MeasureTheory.Function.Lp.Dual

import Mathlib.Analysis.Normed.Module.TransferInstance
import Mathlib.Analysis.Normed.Module.WeakDual
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Normed.Module.Dual.Functoriality
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank
import TauCeti.MeasureTheory.Function.Lp.UniformConvex

/-!
# Multiplier Operators, Compactness, Adjoint Duality, and Preabsolute Width Bridges

Formalization of the operator-theoretic duality and multiplier-approximation bridges needed for
Section 3 of Alexander Kushpel, *"Optimal linear approximation and isometric extensions"*
(`arXiv:2402.05475v1`), together with the non-dense-range counterexample to unrestricted
`\eqref{dl1}` (`main.tex:105-113`), proved under standard Lean axioms on canonical `Mathlib`,
`TauCeti`, and `PaperLib` carriers:

1. **Counterexample to unrestricted `\eqref{dl1}`**: `errata_dl1_non_dense_range` constructs the
   compact composite `u = j ∘ ι : ℓ₁³ → ℓ₂³ → Z` into a 4-dimensional Theorem-1 isometric
   extension `Z` (so `u` is compact and `Z` is reflexive), where `¬ DenseRange u` yields strict
   inequalities `operatorKolmogorovWidth u 1 < operatorGelfandWidth (precomp ℝ u) 1` and
   `operatorLinearWidth u 1 < operatorLinearWidth (precomp ℝ u) 1`.
2. **Truncated and limit multiplier operators**: `realCosCoeff_phaseShiftLp`,
   `realSinCoeff_phaseShiftLp`, `truncMultiplierCLM`, `isCompactOperator_truncMultiplierCLM`,
   `exists_multiplierOpCLM_of_cauchySeq`, `multiplierClassHaar_eq_image_closedBall`, and
   `isCompact_multiplierClassHaar` / `isCompact_multiplierClass`.
3. **$L_p$–$L_q$ adjoint duality and partial-sum width bridges**: `multiplierOpAdjoint`,
   `truncMultiplierCLM_adjoint_eq`, `multiplierOp_adjoint_tendsto`,
   `kolmogorovWidth_multiplierClassHaar_dual_le_preabsoluteLinearWidth`,
   `kolmogorovWidth_multiplierClass_dual_le_preabsoluteLinearWidth`, and
   `preabsoluteLinearWidth_multiplierClass_le_of_tendsto`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_2402_05475

/-! ### 1. Non-Dense-Range Counterexample to Unrestricted `\eqref{dl1}` -/

section AdjointDualityErrata

private lemma exists_three_dual_ortho (a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    let ι : PiLp 1 (fun _ : Fin 3 ↦ ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      PiLp.idCLM ℝ (Fin 3) 1 2
    ∃ (k : Fin 3) (ψY : StrongDual ℝ (EuclideanSpace ℝ (Fin 3))),
      ‖ψY‖ ≤ 1 ∧ ψY (ι a) = 0 ∧ Real.sqrt (2 / 3) ≤ |ψY (EuclideanSpace.single k 1)| := by
  intro ι
  let Y := EuclideanSpace ℝ (Fin 3)
  by_cases ha0 : a = 0
  · refine ⟨0, innerSL ℝ (EuclideanSpace.single 0 (1 : ℝ)), ?_, ?_, ?_⟩
    · rw [innerSL_apply_norm]; simp
    · simp [ha0]
    · have heval : innerSL ℝ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
          (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) = 1 := by
        rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]; simp
      rw [heval, abs_one]; exact Real.sqrt_le_one.mpr (by norm_num)
  · let y : Y := ι a
    have hy_ne : y ≠ 0 := fun hy ↦ ha0 <| by
      ext i; simpa [y, ι, PiLp.idCLM_apply] using congrArg (fun z : Y ↦ z.ofLp i) hy
    have hy_sq_pos : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hy_ne)
    have hex_k : ∃ k : Fin 3, 3 * (y.ofLp k) ^ 2 ≤ ‖y‖ ^ 2 := by
      have hnorm_sq : ‖y‖ ^ 2 = y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2 + y.ofLp 2 ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
          Fin.sum_univ_three]
        simp only [Real.norm_eq_abs, sq_abs, add_assoc]
      by_contra hnot; push Not at hnot
      have h0 := hnot 0; have h1 := hnot 1; have h2 := hnot 2
      linarith
    obtain ⟨k, hk⟩ := hex_k
    let ek : Y := EuclideanSpace.single k (1 : ℝ)
    let α : ℝ := y.ofLp k / ‖y‖ ^ 2
    let v : Y := ek - α • y
    have hiy_ek : inner ℝ y ek = y.ofLp k := by
      rw [PiLp.inner_apply, Finset.sum_eq_single k]
      · simp [ek]
      · intro i _ hik; simp [ek, hik]
      · intro hk'; exact absurd (Finset.mem_univ k) hk'
    have hiek_y : inner ℝ ek y = y.ofLp k := by
      rw [PiLp.inner_apply, Finset.sum_eq_single k]
      · simp [ek]
      · intro i _ hik; simp [ek, hik]
      · intro hk'; exact absurd (Finset.mem_univ k) hk'
    have hiy_y : inner ℝ y y = ‖y‖ ^ 2 := real_inner_self_eq_norm_sq y
    have hiv_y : inner ℝ v y = 0 := by
      dsimp [v]
      rw [inner_sub_left, real_inner_smul_left, hiek_y, hiy_y]
      dsimp [α]; field_simp [hy_sq_pos.ne']; ring
    have hiek_ek : inner ℝ ek ek = 1 := by
      rw [real_inner_self_eq_norm_sq, PiLp.norm_single]; norm_num
    have hv_sq : ‖v‖ ^ 2 = 1 - y.ofLp k ^ 2 / ‖y‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq v]
      calc inner ℝ (ek - α • y) (ek - α • y)
          = inner ℝ ek ek - 2 * α * inner ℝ y ek + α ^ 2 * inner ℝ y y := by
            rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
              real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, hiek_y, hiy_ek]
            ring
        _ = 1 - 2 * α * y.ofLp k + α ^ 2 * ‖y‖ ^ 2 := by rw [hiek_ek, hiy_ek, hiy_y]
        _ = 1 - y.ofLp k ^ 2 / ‖y‖ ^ 2 := by dsimp [α]; field_simp [hy_sq_pos.ne']; ring
    have hv_sq_ge : 2 / 3 ≤ ‖v‖ ^ 2 := by
      have hdiv : y.ofLp k ^ 2 / ‖y‖ ^ 2 ≤ 1 / 3 := by
        rw [div_le_div_iff₀ hy_sq_pos (by norm_num : (0 : ℝ) < 3)]; linarith
      linarith
    have hv_pos : 0 < ‖v‖ := by
      by_contra h0
      have hv0 : ‖v‖ = 0 := le_antisymm (not_lt.mp h0) (norm_nonneg v)
      rw [hv0] at hv_sq_ge; norm_num at hv_sq_ge
    have hv_ge : Real.sqrt (2 / 3) ≤ ‖v‖ := by
      rw [← Real.sqrt_sq hv_pos.le]; exact Real.sqrt_le_sqrt hv_sq_ge
    refine ⟨k, ‖v‖⁻¹ • innerSL ℝ v, ?_, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, innerSL_apply_norm, abs_of_pos (inv_pos.mpr hv_pos),
        inv_mul_cancel₀ hv_pos.ne']
    · change ‖v‖⁻¹ * inner ℝ v y = 0; rw [hiv_y, mul_zero]
    · have heval : (‖v‖⁻¹ • innerSL ℝ v) ek = ‖v‖ := by
        change ‖v‖⁻¹ * inner ℝ v ek = ‖v‖
        have hv_ek : inner ℝ v ek = ‖v‖ ^ 2 := by
          have h1 : inner ℝ v v = inner ℝ v ek - α * inner ℝ v y := by
            dsimp [v]; rw [inner_sub_right, real_inner_smul_right]
          rw [hiv_y, mul_zero, sub_zero, real_inner_self_eq_norm_sq] at h1; exact h1.symm
        rw [hv_ek]; field_simp [hv_pos.ne']
      rw [heval, abs_of_pos hv_pos]; exact hv_ge

private lemma sqrt_two_thirds_le_gelfand_errata
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (j : EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ] Z) :
    Real.sqrt (2 / 3) ≤
      operatorGelfandWidth (ContinuousLinearMap.precomp ℝ
        (j.toContinuousLinearMap.comp (PiLp.idCLM ℝ (Fin 3) 1 2) :
          PiLp 1 (fun _ : Fin 3 ↦ ℝ) →L[ℝ] Z) :
        StrongDual ℝ Z →L[ℝ] StrongDual ℝ (PiLp 1 (fun _ : Fin 3 ↦ ℝ))) 1 := by
  let X := PiLp 1 (fun _ : Fin 3 ↦ ℝ)
  let Y := EuclideanSpace ℝ (Fin 3)
  let ι : X →L[ℝ] Y := PiLp.idCLM ℝ (Fin 3) 1 2
  let u : X →L[ℝ] Z := j.toContinuousLinearMap.comp ι
  let u' : StrongDual ℝ Z →L[ℝ] StrongDual ℝ X := ContinuousLinearMap.precomp ℝ u
  have hu'_bdd : Bornology.IsBounded (u' '' Metric.closedBall (0 : StrongDual ℝ Z) 1) :=
    u'.lipschitzWith.isBounded_image Metric.isBounded_closedBall
  rw [operatorGelfandWidth_apply]
  refine (Metric.le_setGelfandWidth_iff hu'_bdd).mpr fun M _ hM_rank ↦ ?_
  obtain ⟨Φ, hM_eq⟩ := Metric.exists_strongDual_fin_iInf_ker_eq
    (Submodule.isClosed_of_finiteDimensional M) hM_rank
  obtain ⟨a, ha_eq⟩ :=
    (TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional :
      Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X)) (Φ 0)
  have ha_mem (ψ : StrongDual ℝ X) : ψ ∈ M ↔ ψ a = 0 := by
    rw [hM_eq, Submodule.mem_iInf]
    refine ⟨fun h ↦ ?_, fun h i ↦ ?_⟩
    · have h0 := h 0
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ← ha_eq] at h0; exact h0
    · obtain rfl : i = 0 := Subsingleton.elim i 0
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ← ha_eq]; exact h
  obtain ⟨k, ψY, hψY, hψYa, hψY_ek⟩ := exists_three_dual_ortho a
  obtain ⟨ψZ, hψZ_ext, hψZ_norm⟩ := LinearIsometry.exists_extension_norm_eq j ψY
  have hψZ_mem : ψZ ∈ Metric.closedBall (0 : StrongDual ℝ Z) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, hψZ_norm]; exact hψY
  have hψZa : (u' ψZ) a = ψY (ι a) := DFunLike.congr_fun hψZ_ext (ι a)
  have hψZ_ek : |ψY (EuclideanSpace.single k 1)| ≤ ‖u' ψZ‖ := by
    let ekX : X := PiLp.single 1 k (1 : ℝ)
    have hekX_norm : ‖ekX‖ = 1 := by
      rw [PiLp.norm_eq_of_L1, Finset.sum_eq_single k]
      · simp [ekX]
      · intro i _ hik; simp [ekX, hik]
      · intro hk'; exact absurd (Finset.mem_univ k) hk'
    have hιek : ι ekX = EuclideanSpace.single k (1 : ℝ) := by
      ext i
      change (ι ekX) i = (EuclideanSpace.single k (1 : ℝ)) i
      rw [PiLp.idCLM_apply]
      simp [ekX]
    have hev : (u' ψZ) ekX = ψY (EuclideanSpace.single k 1) := by
      rw [← hιek]; exact DFunLike.congr_fun hψZ_ext (ι ekX)
    rw [← hev]; simpa [Real.norm_eq_abs, hekX_norm] using (u' ψZ).le_opNorm ekX
  have hmem_inter : u' ψZ ∈ (u' '' Metric.closedBall (0 : StrongDual ℝ Z) 1) ∩ (M : Set _) :=
    ⟨⟨ψZ, hψZ_mem, rfl⟩, (ha_mem (u' ψZ)).mpr (by rw [hψZa, hψYa])⟩
  have hbdd_norm : BddAbove ((norm : StrongDual ℝ X → ℝ) ''
      ((u' '' Metric.closedBall (0 : StrongDual ℝ Z) 1) ∩ (M : Set _))) := by
    obtain ⟨C, hC⟩ := hu'_bdd.subset_closedBall 0
    refine ⟨C, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using hC hw.1
  exact (hψY_ek.trans hψZ_ek).trans (le_csSup hbdd_norm ⟨u' ψZ, hmem_inter, rfl⟩)

private lemma errata_dl1_non_dense_range_aux
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (j : EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ] Z)
    (hZ_fin : FiniteDimensional ℝ Z)
    (hr_lt : Metric.linearWidth ℝ (j '' Metric.euclideanThreeOctahedron) 1 < Real.sqrt (2 / 3)) :
    let X := PiLp 1 (fun _ : Fin 3 ↦ ℝ)
    let u : X →L[ℝ] Z := j.toContinuousLinearMap.comp (PiLp.idCLM ℝ (Fin 3) 1 2)
    IsCompactOperator u ∧
      Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Z) ∧
      ¬ DenseRange u ∧
      operatorKolmogorovWidth u 1 <
        operatorGelfandWidth (ContinuousLinearMap.precomp ℝ u :
          StrongDual ℝ Z →L[ℝ] StrongDual ℝ X) 1 ∧
      operatorLinearWidth u 1 <
        operatorLinearWidth (ContinuousLinearMap.precomp ℝ u :
          StrongDual ℝ Z →L[ℝ] StrongDual ℝ X) 1 := by
  intro X u
  let Y := EuclideanSpace ℝ (Fin 3)
  let ι : X →L[ℝ] Y := PiLp.idCLM ℝ (Fin 3) 1 2
  have himg_ι : ι '' Metric.closedBall (0 : X) 1 = Metric.euclideanThreeOctahedron := by
    ext y; simp only [Set.mem_image, Metric.mem_closedBall, dist_zero_right]
    rw [Metric.mem_euclideanThreeOctahedron_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [PiLp.norm_eq_of_L1] at hx
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_)) hx
      change |ι x i| = |x i|; rw [PiLp.idCLM_apply]
    · intro hy
      refine ⟨WithLp.toLp 1 y.ofLp, ?_, ?_⟩
      · rw [PiLp.norm_eq_of_L1]; exact hy
      · ext i; change (ι (WithLp.toLp 1 y.ofLp)) i = y i; rw [PiLp.idCLM_apply]
  have himg_u : u '' Metric.closedBall (0 : X) 1 = j '' Metric.euclideanThreeOctahedron := by
    change (j.toContinuousLinearMap ∘ ι) '' Metric.closedBall (0 : X) 1 =
      j '' Metric.euclideanThreeOctahedron
    rw [Set.image_comp, himg_ι]; rfl
  have hu_comp : IsCompactOperator u :=
    LinearMap.HasFiniteRange.isCompactOperator (IsNoetherian.noetherian _)
  have hZ_refl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Z) :=
    TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional
  have hu_lin_lt : operatorLinearWidth u 1 < Real.sqrt (2 / 3) := by
    rw [operatorLinearWidth_apply, himg_u]; exact hr_lt
  have hu_kol_lt : operatorKolmogorovWidth u 1 < Real.sqrt (2 / 3) := by
    rw [operatorKolmogorovWidth_apply]
    exact (Metric.kolmogorovWidth_image_closedBall_le_linearWidth u 1).trans_lt
      (by simpa [operatorLinearWidth_apply] using hu_lin_lt)
  have hnot_dense : ¬ DenseRange u := by
    intro hdense
    have hclosed : IsClosed (Set.range u) := by
      change IsClosed ((u.range : Submodule ℝ Z) : Set Z)
      exact Submodule.isClosed_of_finiteDimensional u.range
    have hsurj_u : Function.Surjective u := by
      rw [← Set.range_eq_univ, ← hclosed.closure_eq]; exact hdense.closure_range
    have hsurj_j : Function.Surjective j := fun z ↦ by
      obtain ⟨x, rfl⟩ := hsurj_u z; exact ⟨ι x, rfl⟩
    let ej : Y ≃ₗᵢ[ℝ] Z := LinearIsometryEquiv.ofSurjective j hsurj_j
    have heq : j '' Metric.euclideanThreeOctahedron = ej '' Metric.euclideanThreeOctahedron := rfl
    have hlw_eq : Metric.linearWidth ℝ (j '' Metric.euclideanThreeOctahedron) 1 =
        Real.sqrt (2 / 3) := by
      rw [heq, Metric.linearWidth_image_linearIsometryEquiv,
        Metric.linearWidth_euclideanThreeOctahedron_one]
    exact lt_irrefl (Real.sqrt (2 / 3)) (hlw_eq ▸ hr_lt)
  have hu_star_ge : Real.sqrt (2 / 3) ≤
      operatorGelfandWidth (ContinuousLinearMap.precomp ℝ u :
        StrongDual ℝ Z →L[ℝ] StrongDual ℝ X) 1 :=
    sqrt_two_thirds_le_gelfand_errata j
  have hu_lin_star_ge : Real.sqrt (2 / 3) ≤
      operatorLinearWidth (ContinuousLinearMap.precomp ℝ u :
        StrongDual ℝ Z →L[ℝ] StrongDual ℝ X) 1 := by
    rw [operatorLinearWidth_apply]
    rw [operatorGelfandWidth_apply] at hu_star_ge
    exact hu_star_ge.trans (Metric.setGelfandWidth_image_closedBall_le_linearWidth _ 1)
  exact ⟨hu_comp, hZ_refl, hnot_dense, hu_kol_lt.trans_le hu_star_ge,
    hu_lin_lt.trans_le hu_lin_star_ge⟩

private structure DualBallExtBox
    (c : Fin 1 → NormedSpace.DualBallBoundedSpace ℝ (EuclideanSpace ℝ (Fin 3))) where
  toSubmodule : NormedSpace.dualBallSubspaceExtension c

private def dualBallExtBoxEquiv
    (c : Fin 1 → NormedSpace.DualBallBoundedSpace ℝ (EuclideanSpace ℝ (Fin 3))) :
    DualBallExtBox c ≃ NormedSpace.dualBallSubspaceExtension c where
  toFun := DualBallExtBox.toSubmodule
  invFun := DualBallExtBox.mk
  left_inv _ := rfl
  right_inv _ := rfl

private instance instNormedAddCommGroupDualBallExtBox
    (c : Fin 1 → NormedSpace.DualBallBoundedSpace ℝ (EuclideanSpace ℝ (Fin 3))) :
    NormedAddCommGroup (DualBallExtBox c) :=
  (dualBallExtBoxEquiv c).normedAddCommGroup

private instance instNormedSpaceDualBallExtBox
    (c : Fin 1 → NormedSpace.DualBallBoundedSpace ℝ (EuclideanSpace ℝ (Fin 3))) :
    NormedSpace ℝ (DualBallExtBox c) where
  smul := fun a x ↦ ⟨a • x.toSubmodule⟩
  one_smul := fun x ↦ by
    change DualBallExtBox.mk ((1 : ℝ) • x.toSubmodule) = x
    rw [one_smul]
  mul_smul := fun a b x ↦ by
    change DualBallExtBox.mk ((a * b) • x.toSubmodule) =
      DualBallExtBox.mk (a • (b • x.toSubmodule))
    rw [mul_smul]
  smul_zero := fun a ↦ by
    change DualBallExtBox.mk (a • (0 : NormedSpace.dualBallSubspaceExtension c)) =
      DualBallExtBox.mk 0
    rw [smul_zero]
  smul_add := fun a x y ↦ by
    change DualBallExtBox.mk (a • (x.toSubmodule + y.toSubmodule)) =
      DualBallExtBox.mk (a • x.toSubmodule + a • y.toSubmodule)
    rw [smul_add]
  add_smul := fun a b x ↦ by
    change DualBallExtBox.mk ((a + b) • x.toSubmodule) =
      DualBallExtBox.mk (a • x.toSubmodule + b • x.toSubmodule)
    rw [add_smul]
  zero_smul := fun x ↦ by
    change DualBallExtBox.mk ((0 : ℝ) • x.toSubmodule) = DualBallExtBox.mk 0
    rw [zero_smul]
  norm_smul_le := fun a x ↦ by
    change ‖a • x.toSubmodule‖ ≤ ‖a‖ * ‖x.toSubmodule‖
    exact norm_smul_le a x.toSubmodule

private def dualBallExtBoxLinearIsometryEquiv
    (c : Fin 1 → NormedSpace.DualBallBoundedSpace ℝ (EuclideanSpace ℝ (Fin 3))) :
    DualBallExtBox c ≃ₗᵢ[ℝ] NormedSpace.dualBallSubspaceExtension c where
  toFun := DualBallExtBox.toSubmodule
  invFun := DualBallExtBox.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

/-- Concrete counterexample to the unrestricted duality claim `\eqref{dl1}` (`main.tex:105-113`):
taking `X = ℓ₁³` (`PiLp 1 (fun _ : Fin 3 ↦ ℝ)`), `ι = PiLp.idCLM ℝ (Fin 3) 1 2 : X →L[ℝ] ℓ₂³`,
and `j : ℓ₂³ → Z` to be a finite-dimensional Theorem-1 isometric extension (isometrically
equivalent to `dualBallSubspaceExtension c`) strictly beating `√(2/3)` on
`euclideanThreeOctahedron`, the composite `u = j ∘ ι : X →L[ℝ] Z` is compact and `Z` is
reflexive (finite-dimensional), yet `¬ DenseRange u`, so
`operatorKolmogorovWidth u 1 < operatorGelfandWidth (precomp ℝ u) 1` and
`operatorLinearWidth u 1 < operatorLinearWidth (precomp ℝ u) 1`. -/
theorem errata_dl1_non_dense_range :
    let X := PiLp 1 (fun _ : Fin 3 ↦ ℝ)
    ∃ (c : Fin 1 → NormedSpace.DualBallBoundedSpace ℝ (EuclideanSpace ℝ (Fin 3)))
      (Z : Type) (_ : NormedAddCommGroup Z) (_ : NormedSpace ℝ Z)
      (e : Z ≃ₗᵢ[ℝ] NormedSpace.dualBallSubspaceExtension c),
      let j : EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ] Z :=
        e.symm.toLinearIsometry.comp (NormedSpace.universalIsometricExtensionSubspace c)
      let u : X →L[ℝ] Z := j.toContinuousLinearMap.comp (PiLp.idCLM ℝ (Fin 3) 1 2)
      FiniteDimensional ℝ Z ∧
        IsCompactOperator u ∧
        Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Z) ∧
        ¬ DenseRange u ∧
        operatorKolmogorovWidth u 1 <
          operatorGelfandWidth (ContinuousLinearMap.precomp ℝ u :
            StrongDual ℝ Z →L[ℝ] StrongDual ℝ X) 1 ∧
        operatorLinearWidth u 1 <
          operatorLinearWidth (ContinuousLinearMap.precomp ℝ u :
            StrongDual ℝ Z →L[ℝ] StrongDual ℝ X) 1 := by
  intro X
  have hlt_width :
      preabsoluteLinearWidth (EuclideanSpace ℝ (Fin 3)) Metric.euclideanThreeOctahedron 1 1 <
        Real.sqrt (2 / 3) := by
    rw [← preabsoluteLinearWidth_euclideanThreeOctahedron_one_zero]
    exact preabsoluteLinearWidth_strict_lt_euclideanThreeOctahedron
  have hbdd_set :
      BddBelow { r : ℝ | ∃ c : Fin 1 → NormedSpace.DualBallBoundedSpace ℝ
          (EuclideanSpace ℝ (Fin 3)),
        Metric.linearWidth ℝ (NormedSpace.universalIsometricExtensionSubspace c ''
          Metric.euclideanThreeOctahedron) 1 = r } :=
    ⟨0, by rintro _ ⟨c, rfl⟩; exact Metric.linearWidth_nonneg ℝ _ 1⟩
  have hne_set :
      { r : ℝ | ∃ c : Fin 1 → NormedSpace.DualBallBoundedSpace ℝ (EuclideanSpace ℝ (Fin 3)),
        Metric.linearWidth ℝ (NormedSpace.universalIsometricExtensionSubspace c ''
          Metric.euclideanThreeOctahedron) 1 = r }.Nonempty := ⟨_, 0, rfl⟩
  rw [preabsoluteLinearWidth_def] at hlt_width
  obtain ⟨r, ⟨c, rfl⟩, hr_lt⟩ := (csInf_lt_iff hbdd_set hne_set).mp hlt_width
  have hfinSub : FiniteDimensional ℝ (NormedSpace.dualBallSubspaceExtension c) := by
    rw [NormedSpace.dualBallSubspaceExtension_def]
    have h1 : FiniteDimensional ℝ
        (LinearMap.range
          (NormedSpace.universalIsometricExtension ℝ (EuclideanSpace ℝ (Fin 3))).toLinearMap) :=
      Module.Finite.range _
    have h2 : FiniteDimensional ℝ (Submodule.span ℝ (Set.range c)) :=
      FiniteDimensional.span_of_finite ℝ (Set.finite_range c)
    exact Submodule.finiteDimensional_sup _ _
  let e : DualBallExtBox c ≃ₗᵢ[ℝ] NormedSpace.dualBallSubspaceExtension c :=
    dualBallExtBoxLinearIsometryEquiv c
  have hfinBox : FiniteDimensional ℝ (DualBallExtBox c) :=
    e.symm.toLinearEquiv.finiteDimensional
  let j : EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ] DualBallExtBox c :=
    e.symm.toLinearIsometry.comp (NormedSpace.universalIsometricExtensionSubspace c)
  have hr_box :
      Metric.linearWidth ℝ (j '' Metric.euclideanThreeOctahedron) 1 < Real.sqrt (2 / 3) := by
    have himg : j '' Metric.euclideanThreeOctahedron =
        e.symm '' (NormedSpace.universalIsometricExtensionSubspace c ''
          Metric.euclideanThreeOctahedron) := by
      rw [← Set.image_comp]; rfl
    rwa [himg, Metric.linearWidth_image_linearIsometryEquiv]
  refine ⟨c, DualBallExtBox c, inferInstance, inferInstance, e, hfinBox, ?_⟩
  exact errata_dl1_non_dense_range_aux j hfinBox hr_box

end AdjointDualityErrata

/-! ### 2. Truncated and Limit Multiplier Operators, Compactness, and $L_p$–$L_q$ Duality -/

section MultiplierOperatorsAndDuality

local instance instFactPosTwoPiMultDuality : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

private lemma fourierCoeff_realConjugateLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p)
    (hp_top : p ≠ ∞) (f : CircleHaarLp p) {k : ℕ} (hk : 1 ≤ k) :
    fourierCoeff (fun x : AddCircle (2 * Real.pi) ↦
        (AddCircle.realConjugateLp (2 * Real.pi) p hp1 hp_top f x : ℂ)) (k : ℤ) =
      -Complex.I * fourierCoeff (fun x : AddCircle (2 * Real.pi) ↦ (f x : ℂ)) (k : ℤ) := by
  let fℂ := Complex.ofRealCLM.compLpL p (AddCircle.haarAddCircle (T := 2 * Real.pi)) f
  let gℂ := Complex.ofRealCLM.compLpL p (AddCircle.haarAddCircle (T := 2 * Real.pi))
    (AddCircle.realConjugateLp (2 * Real.pi) p hp1 hp_top f)
  have hg_eq : gℂ = AddCircle.conjugateLp (2 * Real.pi) p hp1 hp_top fℂ :=
    AddCircle.ofReal_realConjugateLp p hp1 hp_top f
  have hfc1 : fourierCoeff gℂ (k : ℤ) =
      fourierCoeff (fun x : AddCircle (2 * Real.pi) ↦
        (AddCircle.realConjugateLp (2 * Real.pi) p hp1 hp_top f x : ℂ)) (k : ℤ) :=
    congr_fun (fourierCoeff_congr_ae (Complex.ofRealCLM.coeFn_compLpL
      (AddCircle.realConjugateLp (2 * Real.pi) p hp1 hp_top f))) (k : ℤ)
  have hfc2 : fourierCoeff fℂ (k : ℤ) =
      fourierCoeff (fun x : AddCircle (2 * Real.pi) ↦ (f x : ℂ)) (k : ℤ) :=
    congr_fun (fourierCoeff_congr_ae (Complex.ofRealCLM.coeFn_compLpL f)) (k : ℤ)
  have hconj_fc := AddCircle.fourierCoeff_conjugateLp (T := 2 * Real.pi) p hp1 hp_top fℂ (k : ℤ)
  rw [← hg_eq] at hconj_fc
  have hksign : ((k : ℤ).sign : ℂ) = 1 := by
    have hk0 : (0 : ℤ) < (k : ℤ) := by exact_mod_cast hk
    simp [Int.sign_eq_one_of_pos hk0]
  rw [← hfc1, hconj_fc, hksign, mul_one, hfc2]

private lemma coeFn_phaseShiftLp_ae (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (β : ℝ) (f : CircleHaarLp p) :
    (AddCircle.phaseShiftLp (2 * Real.pi) p hp1 hp_top β f : AddCircle (2 * Real.pi) → ℝ) =ᵐ[
        AddCircle.haarAddCircle]
      Real.cos (β * Real.pi / 2) • (f : AddCircle (2 * Real.pi) → ℝ) +
        Real.sin (β * Real.pi / 2) •
          (AddCircle.realConjugateLp (2 * Real.pi) p hp1 hp_top f :
            AddCircle (2 * Real.pi) → ℝ) := by
  have hps := Lp.coeFn_add (Real.cos (β * Real.pi / 2) • f)
    (Real.sin (β * Real.pi / 2) • AddCircle.realConjugateLp (2 * Real.pi) p hp1 hp_top f)
  have hs1 := Lp.coeFn_smul (Real.cos (β * Real.pi / 2)) f
  have hs2 := Lp.coeFn_smul (Real.sin (β * Real.pi / 2))
    (AddCircle.realConjugateLp (2 * Real.pi) p hp1 hp_top f)
  rw [AddCircle.phaseShiftLp_def]
  filter_upwards [hps, hs1, hs2] with x hadd h1 h2
  change (Real.cos (β * Real.pi / 2) • f +
    Real.sin (β * Real.pi / 2) • AddCircle.realConjugateLp (2 * Real.pi) p hp1 hp_top f) x = _
  rw [hadd, Pi.add_apply, h1, h2]; rfl

/-- Real cosine Fourier coefficients of `AddCircle.phaseShiftLp (2 * Real.pi) p hp1 hp_top β f`. -/
theorem realCosCoeff_phaseShiftLp (p : ℝ≥0∞) [hp : Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (β : ℝ) (f : CircleHaarLp p) {k : ℕ} (hk : 1 ≤ k) :
    AddCircle.realCosCoeff (AddCircle.phaseShiftLp (2 * Real.pi) p hp1 hp_top β f) k =
      AddCircle.realCosCoeff f k * Real.cos (β * Real.pi / 2) -
        AddCircle.realSinCoeff f k * Real.sin (β * Real.pi / 2) := by
  have hc_conj :
      AddCircle.realCosCoeff (AddCircle.realConjugateLp (2 * Real.pi) p hp1 hp_top f) k =
        -AddCircle.realSinCoeff f k := by
    rw [AddCircle.realCosCoeff_def, fourierCoeff_realConjugateLp p hp1 hp_top f hk,
      AddCircle.realSinCoeff_def]
    simp only [Complex.mul_re, Complex.neg_re, Complex.I_re, neg_zero, Complex.neg_im,
      Complex.I_im, zero_mul, zero_sub]
    ring
  rw [AddCircle.realCosCoeff_congr_ae (coeFn_phaseShiftLp_ae p hp1 hp_top β f),
    AddCircle.realCosCoeff_add (((Lp.memLp f).integrable hp.out).smul _)
      (((Lp.memLp _).integrable hp.out).smul _),
    AddCircle.realCosCoeff_smul, AddCircle.realCosCoeff_smul, hc_conj]
  ring

/-- Real sine Fourier coefficients of `AddCircle.phaseShiftLp (2 * Real.pi) p hp1 hp_top β f`. -/
theorem realSinCoeff_phaseShiftLp (p : ℝ≥0∞) [hp : Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (β : ℝ) (f : CircleHaarLp p) {k : ℕ} (hk : 1 ≤ k) :
    AddCircle.realSinCoeff (AddCircle.phaseShiftLp (2 * Real.pi) p hp1 hp_top β f) k =
      AddCircle.realCosCoeff f k * Real.sin (β * Real.pi / 2) +
        AddCircle.realSinCoeff f k * Real.cos (β * Real.pi / 2) := by
  have hs_conj :
      AddCircle.realSinCoeff (AddCircle.realConjugateLp (2 * Real.pi) p hp1 hp_top f) k =
        AddCircle.realCosCoeff f k := by
    rw [AddCircle.realSinCoeff_def, fourierCoeff_realConjugateLp p hp1 hp_top f hk,
      AddCircle.realCosCoeff_def]
    simp only [Complex.mul_im, Complex.neg_re, Complex.I_re, neg_zero, Complex.neg_im,
      Complex.I_im, zero_mul]
    ring
  rw [AddCircle.realSinCoeff_congr_ae (coeFn_phaseShiftLp_ae p hp1 hp_top β f),
    AddCircle.realSinCoeff_add (((Lp.memLp f).integrable hp.out).smul _)
      (((Lp.memLp _).integrable hp.out).smul _),
    AddCircle.realSinCoeff_smul, AddCircle.realSinCoeff_smul, hs_conj]
  ring

private lemma harmBlockLpCLM_eq {k : ℕ} (hk : 1 ≤ k) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (f : CircleHaarLp p) :
    harmBlockLpCLM k p q f =
      AddCircle.realCosCoeff f k •
          ContinuousMap.toLp q (AddCircle.haarAddCircle (T := 2 * Real.pi)) ℝ
            (AddCircle.realFourierCos (2 * Real.pi) k) +
        AddCircle.realSinCoeff f k •
          ContinuousMap.toLp q (AddCircle.haarAddCircle (T := 2 * Real.pi)) ℝ
            (AddCircle.realFourierSin (2 * Real.pi) k) := by
  let cCos := ContinuousMap.toLp q (AddCircle.haarAddCircle (T := 2 * Real.pi)) ℝ
    (AddCircle.realFourierCos (2 * Real.pi) k)
  let cSin := ContinuousMap.toLp q (AddCircle.haarAddCircle (T := 2 * Real.pi)) ℝ
    (AddCircle.realFourierSin (2 * Real.pi) k)
  apply Lp.ext
  filter_upwards [coeFn_harmBlockLpCLM hk p q f,
    Lp.coeFn_add (AddCircle.realCosCoeff f k • cCos) (AddCircle.realSinCoeff f k • cSin),
    Lp.coeFn_smul (AddCircle.realCosCoeff f k) cCos,
    Lp.coeFn_smul (AddCircle.realSinCoeff f k) cSin,
    ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := q) AddCircle.haarAddCircle
      (AddCircle.realFourierCos (2 * Real.pi) k),
    ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := q) AddCircle.haarAddCircle
      (AddCircle.realFourierSin (2 * Real.pi) k)] with x h1 h2 hs1 hs2 hc hs
  rw [h1, h2, Pi.add_apply, hs1, hs2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    hc, hs, AddCircle.harmBlock_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]

/-- Finite-truncation Fourier multiplier operator `∑ k ∈ Icc 1 N, lam k • A_k (S_β f)` as a
continuous linear map `CircleHaarLp p →L[ℝ] CircleHaarLp q` (`1 < p < ∞`, `1 ≤ q`). -/
noncomputable def truncMultiplierCLM (lam : ℕ → ℝ) (β : ℝ) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp1 : 1 < p) (hp_top : p ≠ ∞) (N : ℕ) :
    CircleHaarLp p →L[ℝ] CircleHaarLp q :=
  ∑ k ∈ Finset.Icc 1 N,
    lam k • ((harmBlockLpCLM k p q).comp (AddCircle.phaseShiftLp (2 * Real.pi) p hp1 hp_top β))

/-- `truncMultiplierCLM lam β p q hp1 hp_top N` has finite rank, hence is a compact operator. -/
theorem isCompactOperator_truncMultiplierCLM (lam : ℕ → ℝ) (β : ℝ) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp1 : 1 < p) (hp_top : p ≠ ∞) (N : ℕ) :
    IsCompactOperator (truncMultiplierCLM lam β p q hp1 hp_top N) := by
  classical
  let S : Finset (CircleHaarLp q) :=
    (Finset.Icc 1 N).image (fun k ↦ ContinuousMap.toLp q AddCircle.haarAddCircle ℝ
      (AddCircle.realFourierCos (2 * Real.pi) k)) ∪
    (Finset.Icc 1 N).image (fun k ↦ ContinuousMap.toLp q AddCircle.haarAddCircle ℝ
      (AddCircle.realFourierSin (2 * Real.pi) k))
  have hsub : LinearMap.range ((truncMultiplierCLM lam β p q hp1 hp_top N :
        CircleHaarLp p →L[ℝ] CircleHaarLp q) : CircleHaarLp p →ₗ[ℝ] CircleHaarLp q) ≤
      Submodule.span ℝ (S : Set (CircleHaarLp q)) := by
    rintro _ ⟨f, rfl⟩
    change (truncMultiplierCLM lam β p q hp1 hp_top N f) ∈ Submodule.span ℝ (S : Set _)
    rw [truncMultiplierCLM, sum_apply]
    refine Submodule.sum_mem _ fun k hk ↦ ?_
    rw [smul_apply, ContinuousLinearMap.comp_apply,
      harmBlockLpCLM_eq (Finset.mem_Icc.mp hk).1 p q _]
    refine Submodule.smul_mem _ _ (Submodule.add_mem _ ?_ ?_)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨k, hk, rfl⟩)))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨k, hk, rfl⟩)))
  have hfg : ((truncMultiplierCLM lam β p q hp1 hp_top N :
      CircleHaarLp p →L[ℝ] CircleHaarLp q) : CircleHaarLp p →ₗ[ℝ] CircleHaarLp q).HasFiniteRange :=
    Submodule.FG.of_le (Submodule.fg_span (Finset.finite_toSet S)) hsub
  exact hfg.isCompactOperator

private lemma finset_Icc_sum_ite_eq {N j : ℕ} (v : ℕ → ℝ) :
    (∑ k ∈ Finset.Icc 1 N, if j = k then v k else 0) = if j ∈ Finset.Icc 1 N then v j else 0 := by
  split_ifs with hj
  · exact (Finset.sum_eq_single j
      (fun k _ hkj ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hkj)
      (fun h ↦ absurd hj h)).trans (ite_eq_left_iff.mpr fun h ↦ absurd rfl h)
  · exact Finset.sum_eq_zero fun k hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd (h.symm ▸ hk) hj

/-- Real cosine Fourier coefficients of `truncMultiplierCLM lam β p q hp1 hp_top N f`. -/
theorem realCosCoeff_truncMultiplierCLM (lam : ℕ → ℝ) (β : ℝ) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp1 : 1 < p) (hp_top : p ≠ ∞) (N : ℕ)
    (f : CircleHaarLp p) (j : ℕ) :
    AddCircle.realCosCoeff (truncMultiplierCLM lam β p q hp1 hp_top N f) j =
      if j ∈ Finset.Icc 1 N then
        lam j * (AddCircle.realCosCoeff f j * Real.cos (β * Real.pi / 2) -
          AddCircle.realSinCoeff f j * Real.sin (β * Real.pi / 2))
      else 0 := by
  let g := AddCircle.phaseShiftLp (2 * Real.pi) p hp1 hp_top β f
  rw [← realCosCoeffCLM_apply j q, truncMultiplierCLM, sum_apply, map_sum]
  have hterm (k : ℕ) (hk : k ∈ Finset.Icc 1 N) :
      realCosCoeffCLM j q
        ((lam k • ((harmBlockLpCLM k p q).comp
          (AddCircle.phaseShiftLp (2 * Real.pi) p hp1 hp_top β))) f) =
        if j = k then lam k * AddCircle.realCosCoeff g k else 0 := by
    rw [smul_apply, ContinuousLinearMap.comp_apply, map_smul, smul_eq_mul,
      realCosCoeffCLM_apply, realCosCoeff_harmBlockLpCLM (Finset.mem_Icc.mp hk).1 p q g j]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm, finset_Icc_sum_ite_eq]
  split_ifs with hj
  · rw [realCosCoeff_phaseShiftLp p hp1 hp_top β f (Finset.mem_Icc.mp hj).1]
  · rfl

/-- Real sine Fourier coefficients of `truncMultiplierCLM lam β p q hp1 hp_top N f`. -/
theorem realSinCoeff_truncMultiplierCLM (lam : ℕ → ℝ) (β : ℝ) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp1 : 1 < p) (hp_top : p ≠ ∞) (N : ℕ)
    (f : CircleHaarLp p) (j : ℕ) :
    AddCircle.realSinCoeff (truncMultiplierCLM lam β p q hp1 hp_top N f) j =
      if j ∈ Finset.Icc 1 N then
        lam j * (AddCircle.realCosCoeff f j * Real.sin (β * Real.pi / 2) +
          AddCircle.realSinCoeff f j * Real.cos (β * Real.pi / 2))
      else 0 := by
  let g := AddCircle.phaseShiftLp (2 * Real.pi) p hp1 hp_top β f
  rw [← realSinCoeffCLM_apply j q, truncMultiplierCLM, sum_apply, map_sum]
  have hterm (k : ℕ) (hk : k ∈ Finset.Icc 1 N) :
      realSinCoeffCLM j q
        ((lam k • ((harmBlockLpCLM k p q).comp
          (AddCircle.phaseShiftLp (2 * Real.pi) p hp1 hp_top β))) f) =
        if j = k then lam k * AddCircle.realSinCoeff g k else 0 := by
    rw [smul_apply, ContinuousLinearMap.comp_apply, map_smul, smul_eq_mul,
      realSinCoeffCLM_apply, realSinCoeff_harmBlockLpCLM (Finset.mem_Icc.mp hk).1 p q g j]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm, finset_Icc_sum_ite_eq]
  split_ifs with hj
  · rw [realSinCoeff_phaseShiftLp p hp1 hp_top β f (Finset.mem_Icc.mp hj).1]
  · rfl

private lemma harmBlockLpCLM_phaseShiftLp_eq_zero {β : ℝ} {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp1 : 1 < p) (hp_top : p ≠ ∞) {j : ℕ} (hj : 1 ≤ j)
    {g : CircleHaarLp p} (hc : AddCircle.realCosCoeff g j = 0)
    (hs : AddCircle.realSinCoeff g j = 0) :
    harmBlockLpCLM j p q (AddCircle.phaseShiftLp (2 * Real.pi) p hp1 hp_top β g) = 0 := by
  rw [harmBlockLpCLM_eq hj p q _, realCosCoeff_phaseShiftLp p hp1 hp_top β g hj,
    realSinCoeff_phaseShiftLp p hp1 hp_top β g hj, hc, hs]
  simp

private lemma truncMultiplierCLM_toLp_one (lam : ℕ → ℝ) (β : ℝ) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp1 : 1 < p) (hp_top : p ≠ ∞) (N : ℕ) :
    truncMultiplierCLM lam β p q hp1 hp_top N
      (ContinuousMap.toLp p (AddCircle.haarAddCircle (T := 2 * Real.pi)) ℝ 1) = 0 := by
  rw [truncMultiplierCLM, sum_apply]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have h1ae : ((ContinuousMap.toLp p (AddCircle.haarAddCircle (T := 2 * Real.pi)) ℝ 1 :
      CircleHaarLp p) : AddCircle (2 * Real.pi) → ℝ) =ᵐ[AddCircle.haarAddCircle]
      (1 : AddCircle (2 * Real.pi) → ℝ) :=
    ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := p) AddCircle.haarAddCircle 1
  have hc : AddCircle.realCosCoeff
      (ContinuousMap.toLp p (AddCircle.haarAddCircle (T := 2 * Real.pi)) ℝ 1) j = 0 := by
    rw [AddCircle.realCosCoeff_congr_ae h1ae, realCosCoeff_one]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
  have hs : AddCircle.realSinCoeff
      (ContinuousMap.toLp p (AddCircle.haarAddCircle (T := 2 * Real.pi)) ℝ 1) j = 0 := by
    rw [AddCircle.realSinCoeff_congr_ae h1ae]
    exact realSinCoeff_one j
  rw [smul_apply, ContinuousLinearMap.comp_apply,
    harmBlockLpCLM_phaseShiftLp_eq_zero hp1 hp_top hj1 hc hs, smul_zero]

private lemma truncMultiplierCLM_eq_single_mode (lam : ℕ → ℝ) (β : ℝ) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp1 : 1 < p) (hp_top : p ≠ ∞) (N k : ℕ) (hk : 1 ≤ k)
    (g : CircleHaarLp p)
    (hc : ∀ j : ℕ, 1 ≤ j → j ≠ k → AddCircle.realCosCoeff g j = 0)
    (hs : ∀ j : ℕ, 1 ≤ j → j ≠ k → AddCircle.realSinCoeff g j = 0) :
    truncMultiplierCLM lam β p q hp1 hp_top N g =
      if k ≤ N then
        lam k • ((AddCircle.realCosCoeff g k * Real.cos (β * Real.pi / 2) -
            AddCircle.realSinCoeff g k * Real.sin (β * Real.pi / 2)) •
              ContinuousMap.toLp q (AddCircle.haarAddCircle (T := 2 * Real.pi)) ℝ
                (AddCircle.realFourierCos (2 * Real.pi) k) +
          (AddCircle.realCosCoeff g k * Real.sin (β * Real.pi / 2) +
            AddCircle.realSinCoeff g k * Real.cos (β * Real.pi / 2)) •
              ContinuousMap.toLp q (AddCircle.haarAddCircle (T := 2 * Real.pi)) ℝ
                (AddCircle.realFourierSin (2 * Real.pi) k))
      else 0 := by
  rw [truncMultiplierCLM, sum_apply]
  have hterm0 : ∀ j ∈ Finset.Icc 1 N, j ≠ k →
      (lam j • ((harmBlockLpCLM j p q).comp
        (AddCircle.phaseShiftLp (2 * Real.pi) p hp1 hp_top β))) g = 0 := fun j hj hjk ↦ by
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    rw [smul_apply, ContinuousLinearMap.comp_apply,
      harmBlockLpCLM_phaseShiftLp_eq_zero hp1 hp_top hj1 (hc j hj1 hjk) (hs j hj1 hjk), smul_zero]
  split_ifs with hkN
  · rw [Finset.sum_eq_single k (fun j hj hjk ↦ hterm0 j hj hjk)
      (fun hk_not ↦ absurd (Finset.mem_Icc.mpr ⟨hk, hkN⟩) hk_not)]
    rw [smul_apply, ContinuousLinearMap.comp_apply, harmBlockLpCLM_eq hk p q _,
      realCosCoeff_phaseShiftLp p hp1 hp_top β g hk,
      realSinCoeff_phaseShiftLp p hp1 hp_top β g hk]
  · refine Finset.sum_eq_zero fun j hj ↦ hterm0 j hj fun hjk ↦ hkN (hjk ▸ (Finset.mem_Icc.mp hj).2)

private lemma truncMultiplierCLM_toLp_cos (lam : ℕ → ℝ) (β : ℝ) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp1 : 1 < p) (hp_top : p ≠ ∞) (N k : ℕ) (hk : 1 ≤ k) :
    truncMultiplierCLM lam β p q hp1 hp_top N
      (ContinuousMap.toLp p (AddCircle.haarAddCircle (T := 2 * Real.pi)) ℝ
        (AddCircle.realFourierCos (2 * Real.pi) k)) =
      if k ≤ N then
        lam k • (Real.cos (β * Real.pi / 2) •
            ContinuousMap.toLp q (AddCircle.haarAddCircle (T := 2 * Real.pi)) ℝ
              (AddCircle.realFourierCos (2 * Real.pi) k) +
          Real.sin (β * Real.pi / 2) •
            ContinuousMap.toLp q (AddCircle.haarAddCircle (T := 2 * Real.pi)) ℝ
              (AddCircle.realFourierSin (2 * Real.pi) k))
      else 0 := by
  let g := ContinuousMap.toLp p (AddCircle.haarAddCircle (T := 2 * Real.pi)) ℝ
    (AddCircle.realFourierCos (2 * Real.pi) k)
  have hc (j : ℕ) : AddCircle.realCosCoeff g j = if j = k then 1 else 0 := by
    rw [AddCircle.realCosCoeff_congr_ae (ContinuousMap.coeFn_toLp _ _)]
    exact realCosCoeff_realFourierCos hk j
  have hs (j : ℕ) : AddCircle.realSinCoeff g j = 0 := by
    rw [AddCircle.realSinCoeff_congr_ae (ContinuousMap.coeFn_toLp _ _)]
    exact realSinCoeff_realFourierCos hk j
  rw [truncMultiplierCLM_eq_single_mode lam β p q hp1 hp_top N k hk g
    (fun j _ hjk ↦ by rw [hc j]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hjk)
    (fun j _ _ ↦ hs j), hc k, hs k]
  simp

private lemma truncMultiplierCLM_toLp_sin (lam : ℕ → ℝ) (β : ℝ) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp1 : 1 < p) (hp_top : p ≠ ∞) (N k : ℕ) (hk : 1 ≤ k) :
    truncMultiplierCLM lam β p q hp1 hp_top N
      (ContinuousMap.toLp p (AddCircle.haarAddCircle (T := 2 * Real.pi)) ℝ
        (AddCircle.realFourierSin (2 * Real.pi) k)) =
      if k ≤ N then
        lam k • (-Real.sin (β * Real.pi / 2) •
            ContinuousMap.toLp q (AddCircle.haarAddCircle (T := 2 * Real.pi)) ℝ
              (AddCircle.realFourierCos (2 * Real.pi) k) +
          Real.cos (β * Real.pi / 2) •
            ContinuousMap.toLp q (AddCircle.haarAddCircle (T := 2 * Real.pi)) ℝ
              (AddCircle.realFourierSin (2 * Real.pi) k))
      else 0 := by
  let g := ContinuousMap.toLp p (AddCircle.haarAddCircle (T := 2 * Real.pi)) ℝ
    (AddCircle.realFourierSin (2 * Real.pi) k)
  have hc (j : ℕ) : AddCircle.realCosCoeff g j = 0 := by
    rw [AddCircle.realCosCoeff_congr_ae (ContinuousMap.coeFn_toLp _ _)]
    exact realCosCoeff_realFourierSin hk j
  have hs (j : ℕ) : AddCircle.realSinCoeff g j = if j = k then 1 else 0 := by
    rw [AddCircle.realSinCoeff_congr_ae (ContinuousMap.coeFn_toLp _ _)]
    exact realSinCoeff_realFourierSin hk j
  rw [truncMultiplierCLM_eq_single_mode lam β p q hp1 hp_top N k hk g
    (fun j _ _ ↦ hc j)
    (fun j _ hjk ↦ by rw [hs j]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hjk), hc k, hs k]
  simp [neg_smul]

/-- Existence of a limit multiplier operator `T : CircleHaarLp p →L[ℝ] CircleHaarLp q` from
operator-norm Cauchy convergence of `truncMultiplierCLM`. -/
theorem exists_multiplierOpCLM_of_cauchySeq {lam : ℕ → ℝ} {β : ℝ} {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (hcauchy : CauchySeq (truncMultiplierCLM lam β p q hp1 hp_top)) :
    ∃ T : CircleHaarLp p →L[ℝ] CircleHaarLp q,
      Tendsto (truncMultiplierCLM lam β p q hp1 hp_top) atTop (𝓝 T) :=
  CompleteSpace.complete hcauchy

/-- Any operator-norm limit of `truncMultiplierCLM` is a compact operator. -/
theorem isCompactOperator_of_tendsto_truncMultiplierCLM {lam : ℕ → ℝ} {β : ℝ} {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {T : CircleHaarLp p →L[ℝ] CircleHaarLp q}
    (hT : Tendsto (truncMultiplierCLM lam β p q hp1 hp_top) atTop (𝓝 T)) :
    IsCompactOperator T :=
  isCompactOperator_of_tendsto hT
    (Eventually.of_forall fun N ↦ isCompactOperator_truncMultiplierCLM lam β p q hp1 hp_top N)

/-- If `truncMultiplierCLM lam β p q hp1 hp_top N → T` in operator norm, then `T φ` satisfies
`IsShiftedMultiplierOf lam β φ (T φ)` for every `φ : CircleHaarLp p`. -/
theorem isShiftedMultiplierOf_of_tendsto_truncMultiplierCLM {lam : ℕ → ℝ} {β : ℝ} {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {T : CircleHaarLp p →L[ℝ] CircleHaarLp q}
    (hT : Tendsto (truncMultiplierCLM lam β p q hp1 hp_top) atTop (𝓝 T))
    (φ : CircleHaarLp p) : IsShiftedMultiplierOf lam β φ (T φ) := by
  have hev (j : ℕ) :
      Tendsto (fun N ↦ AddCircle.realCosCoeff (truncMultiplierCLM lam β p q hp1 hp_top N φ) j)
        atTop (𝓝 (AddCircle.realCosCoeff (T φ) j)) := by
    have ht := ((ContinuousLinearMap.apply ℝ (CircleHaarLp q) φ).continuous.tendsto T).comp hT
    simpa only [Function.comp_def, ContinuousLinearMap.apply_apply, realCosCoeffCLM_apply] using
      ((realCosCoeffCLM j q).continuous.tendsto (T φ)).comp ht
  have hev_sin (j : ℕ) :
      Tendsto (fun N ↦ AddCircle.realSinCoeff (truncMultiplierCLM lam β p q hp1 hp_top N φ) j)
        atTop (𝓝 (AddCircle.realSinCoeff (T φ) j)) := by
    have ht := ((ContinuousLinearMap.apply ℝ (CircleHaarLp q) φ).continuous.tendsto T).comp hT
    simpa only [Function.comp_def, ContinuousLinearMap.apply_apply, realSinCoeffCLM_apply] using
      ((realSinCoeffCLM j q).continuous.tendsto (T φ)).comp ht
  refine isShiftedMultiplierOf_iff.mpr ⟨?_, fun k hk ↦ ⟨?_, ?_⟩⟩
  · have h0 : (fun N ↦ AddCircle.realCosCoeff (truncMultiplierCLM lam β p q hp1 hp_top N φ) 0) =
        fun _ ↦ 0 := funext fun N ↦ by rw [realCosCoeff_truncMultiplierCLM]; simp
    exact tendsto_nhds_unique (hev 0) (by rw [h0]; exact tendsto_const_nhds)
  · have hev_eq : ∀ᶠ N in atTop,
        AddCircle.realCosCoeff (truncMultiplierCLM lam β p q hp1 hp_top N φ) k =
          lam k * (AddCircle.realCosCoeff φ k * Real.cos (β * Real.pi / 2) -
            AddCircle.realSinCoeff φ k * Real.sin (β * Real.pi / 2)) :=
      eventually_atTop.mpr ⟨k, fun N hkN ↦ by
        rw [realCosCoeff_truncMultiplierCLM]
        exact ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_Icc.mpr ⟨hk, hkN⟩) h⟩
    exact tendsto_nhds_unique (hev k) (tendsto_const_nhds.congr' (hev_eq.mono fun _ h ↦ h.symm))
  · have hev_eq : ∀ᶠ N in atTop,
        AddCircle.realSinCoeff (truncMultiplierCLM lam β p q hp1 hp_top N φ) k =
          lam k * (AddCircle.realCosCoeff φ k * Real.sin (β * Real.pi / 2) +
            AddCircle.realSinCoeff φ k * Real.cos (β * Real.pi / 2)) :=
      eventually_atTop.mpr ⟨k, fun N hkN ↦ by
        rw [realSinCoeff_truncMultiplierCLM]
        exact ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_Icc.mpr ⟨hk, hkN⟩) h⟩
    exact tendsto_nhds_unique (hev_sin k)
      (tendsto_const_nhds.congr' (hev_eq.mono fun _ h ↦ h.symm))

/-- Uniqueness: if `T` is an operator-norm limit of `truncMultiplierCLM` and `f : CircleHaarLp q`
satisfies `IsShiftedMultiplierOf lam β φ f`, then `f = T φ`. -/
theorem eq_of_isShiftedMultiplierOf_of_tendsto {lam : ℕ → ℝ} {β : ℝ} {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {T : CircleHaarLp p →L[ℝ] CircleHaarLp q}
    (hT : Tendsto (truncMultiplierCLM lam β p q hp1 hp_top) atTop (𝓝 T))
    {φ : CircleHaarLp p} {f : CircleHaarLp q} (hf : IsShiftedMultiplierOf lam β φ f) :
    f = T φ := by
  have hTφ := isShiftedMultiplierOf_iff.mp
    (isShiftedMultiplierOf_of_tendsto_truncMultiplierCLM hp1 hp_top hT φ)
  have hf' := isShiftedMultiplierOf_iff.mp hf
  refine ext_realCosSinCoeff_Lp (hf'.1.trans hTφ.1.symm) (fun k hk ↦ ?_) (fun k hk ↦ ?_)
  · exact (hf'.2 k hk).1.trans (hTφ.2 k hk).1.symm
  · exact (hf'.2 k hk).2.trans (hTφ.2 k hk).2.symm

/-- Exact realization `multiplierClassHaar lam β p q = T '' closedBall 0 1` whenever `T` is the
operator-norm limit of `truncMultiplierCLM lam β p q hp1 hp_top`. -/
theorem multiplierClassHaar_eq_image_closedBall {lam : ℕ → ℝ} {β : ℝ} {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {T : CircleHaarLp p →L[ℝ] CircleHaarLp q}
    (hT : Tendsto (truncMultiplierCLM lam β p q hp1 hp_top) atTop (𝓝 T)) :
    multiplierClassHaar lam β p q = T '' Metric.closedBall (0 : CircleHaarLp p) 1 := by
  ext f; simp only [mem_multiplierClassHaar_iff, Set.mem_image, Metric.mem_closedBall,
    dist_zero_right]
  refine ⟨?_, ?_⟩
  · rintro ⟨φ, hφ, hf⟩
    exact ⟨φ, hφ, (eq_of_isShiftedMultiplierOf_of_tendsto hp1 hp_top hT hf).symm⟩
  · rintro ⟨φ, hφ, rfl⟩
    exact ⟨φ, hφ, isShiftedMultiplierOf_of_tendsto_truncMultiplierCLM hp1 hp_top hT φ⟩

universe u v

/-- A compact continuous linear operator from a reflexive normed space into a normed space maps
the closed unit ball to a norm-compact set. -/
theorem isCompact_image_closedBall_of_isCompactOperator_of_reflexive
    {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {T : E →L[ℝ] F}
    (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    (hT : IsCompactOperator T) :
    IsCompact (T '' Metric.closedBall (0 : E) 1) := by
  have hcomp_cl : IsCompact (closure (T '' Metric.closedBall (0 : E) 1)) :=
    hT.isCompact_closure_image_closedBall 1
  suffices hclosed : IsClosed (T '' Metric.closedBall (0 : E) 1) by
    rwa [hclosed.closure_eq] at hcomp_cl
  let K₀ : Set (WeakDual ℝ (StrongDual ℝ E)) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ E)) 1
  have hK₀ : IsCompact K₀ := WeakDual.isCompact_closedBall 0 1
  let W : WeakDual ℝ (StrongDual ℝ E) → WeakDual ℝ (StrongDual ℝ F) :=
    fun Ψ ↦ StrongDual.toWeakDual
      ((WeakDual.toStrongDual Ψ).comp (ContinuousLinearMap.precomp ℝ T))
  have hW_cont : Continuous W := by
    refine WeakBilin.continuous_of_continuous_eval _ fun ψ ↦ ?_
    change Continuous fun Ψ : WeakDual ℝ (StrongDual ℝ E) ↦
      (topDualPairing ℝ (StrongDual ℝ E)) Ψ (ContinuousLinearMap.precomp ℝ T ψ)
    exact WeakBilin.eval_continuous (topDualPairing ℝ (StrongDual ℝ E)) _
  have hWK₀_closed : IsClosed (W '' K₀) := (hK₀.image hW_cont).isClosed
  let ιF : F → WeakDual ℝ (StrongDual ℝ F) :=
    fun y ↦ StrongDual.toWeakDual (NormedSpace.inclusionInDoubleDual ℝ F y)
  have hιF_cont : Continuous ιF :=
    NormedSpace.Dual.toWeakDual_continuous.comp (NormedSpace.inclusionInDoubleDual ℝ F).continuous
  have hpre_eq : ιF ⁻¹' (W '' K₀) = T '' Metric.closedBall (0 : E) 1 := by
    ext y; simp only [Set.mem_preimage, Set.mem_image, Metric.mem_closedBall, dist_zero_right]
    constructor
    · rintro ⟨Ψ, hΨ, hy⟩
      let Φ : StrongDual ℝ (StrongDual ℝ E) := WeakDual.toStrongDual Ψ
      have hΦ1 : ‖Φ‖ ≤ 1 := mem_closedBall_zero_iff.mp hΨ
      obtain ⟨x, hx⟩ := hE Φ
      have hx1 : ‖x‖ ≤ 1 := by
        rwa [← (NormedSpace.inclusionInDoubleDualLi ℝ (E := E)).norm_map x,
          show (NormedSpace.inclusionInDoubleDualLi ℝ (E := E) x :
            StrongDual ℝ (StrongDual ℝ E)) = NormedSpace.inclusionInDoubleDual ℝ E x from rfl, hx]
      refine ⟨x, hx1, ?_⟩
      by_contra hne
      obtain ⟨ψ, -, hψ⟩ :=
        exists_dual_vector ℝ (T x - y) (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))
      have heq_ψ : ιF y ψ = W Ψ ψ := by rw [hy]
      have hval1 : ιF y ψ = ψ y := rfl
      have hval2 : W Ψ ψ = ψ (T x) := by
        change Φ (ContinuousLinearMap.precomp ℝ T ψ) = ψ (T x)
        rw [← hx]; rfl
      rw [hval1, hval2] at heq_ψ
      have h0 : ψ (T x - y) = 0 := by rw [map_sub, heq_ψ, sub_self]
      rw [h0] at hψ; exact sub_ne_zero.mpr hne (norm_eq_zero.mp hψ.symm)
    · rintro ⟨x, hx1, rfl⟩
      refine ⟨StrongDual.toWeakDual (NormedSpace.inclusionInDoubleDual ℝ E x), ?_, ?_⟩
      · change NormedSpace.inclusionInDoubleDual ℝ E x ∈
          Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ E)) 1
        have hli : (NormedSpace.inclusionInDoubleDualLi ℝ (E := E) x :
            StrongDual ℝ (StrongDual ℝ E)) = NormedSpace.inclusionInDoubleDual ℝ E x := rfl
        rw [mem_closedBall_zero_iff, ← hli,
          (NormedSpace.inclusionInDoubleDualLi ℝ (E := E)).norm_map x]
        exact hx1
      · exact DFunLike.ext _ _ fun _ ↦ rfl
  rw [← hpre_eq]
  exact hWK₀_closed.preimage hιF_cont

/-- Compactness of `multiplierClassHaar lam β p q` when `truncMultiplierCLM` converges in operator
norm (`1 < p < ∞`, `1 ≤ q`). -/
theorem isCompact_multiplierClassHaar {lam : ℕ → ℝ} {β : ℝ} {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {T : CircleHaarLp p →L[ℝ] CircleHaarLp q}
    (hT : Tendsto (truncMultiplierCLM lam β p q hp1 hp_top) atTop (𝓝 T)) :
    IsCompact (multiplierClassHaar lam β p q) := by
  rw [multiplierClassHaar_eq_image_closedBall hp1 hp_top hT]
  exact isCompact_image_closedBall_of_isCompactOperator_of_reflexive
    (MeasureTheory.Lp.surjective_inclusionInDoubleDual (𝕜 := ℝ) (E := ℝ) hp1 hp_top)
    (isCompactOperator_of_tendsto_truncMultiplierCLM hp1 hp_top hT)

/-- Compactness of `multiplierClass lam β p q` on Lebesgue `volume` when `truncMultiplierCLM`
converges in operator norm (`1 < p < ∞`, `1 ≤ q`). -/
theorem isCompact_multiplierClass {lam : ℕ → ℝ} {β : ℝ} {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {T : CircleHaarLp p →L[ℝ] CircleHaarLp q}
    (hT : Tendsto (truncMultiplierCLM lam β p q hp1 hp_top) atTop (𝓝 T)) :
    IsCompact (multiplierClass lam β p q) := by
  have heq : multiplierClass lam β p q =
      (circleLpVolumeEquivHaar q).symm ''
        (((2 * Real.pi) ^ (1 / q.toReal - 1 / p.toReal)) • multiplierClassHaar lam β p q) := by
    rw [← multiplierClass_eq_haar_bridge]
    ext f; simp only [Set.mem_image]
    exact ⟨fun hf ↦ ⟨circleLpVolumeEquivHaar q f, ⟨f, hf, rfl⟩,
      (circleLpVolumeEquivHaar q).symm_apply_apply f⟩,
      by rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩; simpa using hg⟩
  rw [heq]
  exact ((isCompact_multiplierClassHaar hp1 hp_top hT).smul _).image
    (circleLpVolumeEquivHaar q).symm.continuous

/-- The $L_p$–$L_q$ Banach-space adjoint operator `CircleHaarLp q' →L[ℝ] CircleHaarLp p'` via
`MeasureTheory.Lp.dualEquiv` (`1 < p, q < ∞`). -/
noncomputable def multiplierOpAdjoint (p p' q q' : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ p')] [Fact (1 ≤ q')]
    [p.HolderConjugate p'] [q.HolderConjugate q']
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (hq1 : 1 < q) (hq_top : q ≠ ∞)
    (T : CircleHaarLp p →L[ℝ] CircleHaarLp q) :
    CircleHaarLp q' →L[ℝ] CircleHaarLp p' :=
  (MeasureTheory.Lp.dualEquiv ℝ (AddCircle.haarAddCircle (T := 2 * Real.pi)) p' p hp1
      hp_top).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((ContinuousLinearMap.precomp ℝ T).comp
      (MeasureTheory.Lp.dualEquiv ℝ (AddCircle.haarAddCircle (T := 2 * Real.pi)) q' q hq1
        hq_top).toContinuousLinearEquiv.toContinuousLinearMap)

/-- Unapplied definitional formula for `multiplierOpAdjoint`. -/
theorem multiplierOpAdjoint_def (p p' q q' : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ p')] [Fact (1 ≤ q')]
    [p.HolderConjugate p'] [q.HolderConjugate q']
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (hq1 : 1 < q) (hq_top : q ≠ ∞)
    (T : CircleHaarLp p →L[ℝ] CircleHaarLp q) :
    multiplierOpAdjoint p p' q q' hp1 hp_top hq1 hq_top T =
      (MeasureTheory.Lp.dualEquiv ℝ (AddCircle.haarAddCircle (T := 2 * Real.pi)) p' p hp1
          hp_top).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((ContinuousLinearMap.precomp ℝ T).comp
          (MeasureTheory.Lp.dualEquiv ℝ (AddCircle.haarAddCircle (T := 2 * Real.pi)) q' q hq1
            hq_top).toContinuousLinearEquiv.toContinuousLinearMap) := by rfl

@[simp]
theorem multiplierOpAdjoint_apply (p p' q q' : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ p')] [Fact (1 ≤ q')]
    [p.HolderConjugate p'] [q.HolderConjugate q']
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (hq1 : 1 < q) (hq_top : q ≠ ∞)
    (T : CircleHaarLp p →L[ℝ] CircleHaarLp q) (g : CircleHaarLp q') :
    multiplierOpAdjoint p p' q q' hp1 hp_top hq1 hq_top T g =
      (MeasureTheory.Lp.dualEquiv ℝ (AddCircle.haarAddCircle (T := 2 * Real.pi)) p' p hp1
        hp_top).symm ((ContinuousLinearMap.precomp ℝ T)
        (MeasureTheory.Lp.dualEquiv ℝ (AddCircle.haarAddCircle (T := 2 * Real.pi)) q' q hq1
          hq_top g)) := by rfl

private lemma two_mul_integral_mul_cos_sin_comb {q' : ℝ≥0∞} [hq' : Fact (1 ≤ q')]
    (g : CircleHaarLp q') (u v : ℝ) (k : ℕ) :
    2 * ∫ x : AddCircle (2 * Real.pi),
      g x * (u * AddCircle.realFourierCos (2 * Real.pi) k x +
        v * AddCircle.realFourierSin (2 * Real.pi) k x)
      ∂AddCircle.haarAddCircle =
      u * AddCircle.realCosCoeff g k + v * AddCircle.realSinCoeff g k := by
  have hg := (Lp.memLp g).integrable hq'.out
  have hnorm_f (x : AddCircle (2 * Real.pi)) : ‖fourier (T := 2 * Real.pi) (k : ℤ) x‖ = 1 := by
    simp
  have hc : Integrable (fun x ↦ g x * AddCircle.realFourierCos (2 * Real.pi) k x)
      AddCircle.haarAddCircle :=
    hg.mul_bdd (by fun_prop) (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, AddCircle.realFourierCos_apply]
      exact (Complex.abs_re_le_norm _).trans (hnorm_f x).le)
  have hs : Integrable (fun x ↦ g x * AddCircle.realFourierSin (2 * Real.pi) k x)
      AddCircle.haarAddCircle :=
    hg.mul_bdd (by fun_prop) (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, AddCircle.realFourierSin_apply]
      exact (Complex.abs_im_le_norm _).trans (hnorm_f x).le)
  have hae : (fun x ↦ g x * (u * AddCircle.realFourierCos (2 * Real.pi) k x +
      v * AddCircle.realFourierSin (2 * Real.pi) k x)) =
      fun x ↦ u * (g x * AddCircle.realFourierCos (2 * Real.pi) k x) +
        v * (g x * AddCircle.realFourierSin (2 * Real.pi) k x) := by
    ext x; ring
  rw [hae, integral_add (hc.const_mul u) (hs.const_mul v), integral_const_mul, integral_const_mul,
    realCosCoeff_eq_two_mul_integral hg k, realSinCoeff_eq_two_mul_integral hg k]
  ring

private lemma integral_multiplierOpAdjoint_pair {p p' q q' : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ p')] [Fact (1 ≤ q')]
    [p.HolderConjugate p'] [q.HolderConjugate q']
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (hq1 : 1 < q) (hq_top : q ≠ ∞)
    (T : CircleHaarLp p →L[ℝ] CircleHaarLp q) (g : CircleHaarLp q') (f : CircleHaarLp p) :
    ∫ x : AddCircle (2 * Real.pi),
        multiplierOpAdjoint p p' q q' hp1 hp_top hq1 hq_top T g x * f x ∂AddCircle.haarAddCircle =
      ∫ x : AddCircle (2 * Real.pi), g x * T f x ∂AddCircle.haarAddCircle := by
  rw [multiplierOpAdjoint_apply, MeasureTheory.Lp.integral_dualEquiv_symm_mul,
    ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply,
    MeasureTheory.Lp.dualEquiv_apply]

private lemma realCoeff_adjoint_toLp {p p' q q' : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ p')] [Fact (1 ≤ q')]
    [p.HolderConjugate p'] [q.HolderConjugate q']
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (hq1 : 1 < q) (hq_top : q ≠ ∞)
    (T : CircleHaarLp p →L[ℝ] CircleHaarLp q) (g : CircleHaarLp q')
    (fC : C(AddCircle (2 * Real.pi), ℝ)) :
    2 * ∫ x : AddCircle (2 * Real.pi),
        multiplierOpAdjoint p p' q q' hp1 hp_top hq1 hq_top T g x * fC x
        ∂AddCircle.haarAddCircle =
      2 * ∫ x : AddCircle (2 * Real.pi),
        g x * T (ContinuousMap.toLp p (AddCircle.haarAddCircle (T := 2 * Real.pi)) ℝ fC) x
        ∂AddCircle.haarAddCircle := by
  let fP : CircleHaarLp p :=
    ContinuousMap.toLp p (AddCircle.haarAddCircle (T := 2 * Real.pi)) ℝ fC
  have hae : (fun x ↦ multiplierOpAdjoint p p' q q' hp1 hp_top hq1 hq_top T g x * fC x) =ᵐ[
      AddCircle.haarAddCircle]
      fun x ↦ multiplierOpAdjoint p p' q q' hp1 hp_top hq1 hq_top T g x * fP x := by
    filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := p) AddCircle.haarAddCircle fC]
      with x hx; rw [hx]
  rw [integral_congr_ae hae, integral_multiplierOpAdjoint_pair]

private lemma coeFn_comb_cos_sin {q : ℝ≥0∞} [Fact (1 ≤ q)] (u v : ℝ) (k : ℕ) :
    ((u • ContinuousMap.toLp q (AddCircle.haarAddCircle (T := 2 * Real.pi)) ℝ
          (AddCircle.realFourierCos (2 * Real.pi) k) +
        v • ContinuousMap.toLp q (AddCircle.haarAddCircle (T := 2 * Real.pi)) ℝ
          (AddCircle.realFourierSin (2 * Real.pi) k) :
        CircleHaarLp q) : AddCircle (2 * Real.pi) → ℝ) =ᵐ[AddCircle.haarAddCircle]
      fun x ↦ u * AddCircle.realFourierCos (2 * Real.pi) k x +
        v * AddCircle.realFourierSin (2 * Real.pi) k x := by
  let cCos := ContinuousMap.toLp q (AddCircle.haarAddCircle (T := 2 * Real.pi)) ℝ
    (AddCircle.realFourierCos (2 * Real.pi) k)
  let cSin := ContinuousMap.toLp q (AddCircle.haarAddCircle (T := 2 * Real.pi)) ℝ
    (AddCircle.realFourierSin (2 * Real.pi) k)
  filter_upwards [Lp.coeFn_add (u • cCos) (v • cSin), Lp.coeFn_smul u cCos,
    Lp.coeFn_smul v cSin,
    ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := q) AddCircle.haarAddCircle
      (AddCircle.realFourierCos (2 * Real.pi) k),
    ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := q) AddCircle.haarAddCircle
      (AddCircle.realFourierSin (2 * Real.pi) k)] with x hadd hs1 hs2 hc hs
  rw [hadd, Pi.add_apply, hs1, hs2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hc, hs]

private lemma two_mul_integral_mul_smul_comb {q q' : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ q')]
    (g : CircleHaarLp q') (c u v : ℝ) (k : ℕ) :
    2 * ∫ x : AddCircle (2 * Real.pi), g x * (c •
        (u • ContinuousMap.toLp q (AddCircle.haarAddCircle (T := 2 * Real.pi)) ℝ
            (AddCircle.realFourierCos (2 * Real.pi) k) +
          v • ContinuousMap.toLp q (AddCircle.haarAddCircle (T := 2 * Real.pi)) ℝ
            (AddCircle.realFourierSin (2 * Real.pi) k))) x
      ∂AddCircle.haarAddCircle =
      c * (u * AddCircle.realCosCoeff g k + v * AddCircle.realSinCoeff g k) := by
  have hsm : c • (u • ContinuousMap.toLp q (AddCircle.haarAddCircle (T := 2 * Real.pi)) ℝ
        (AddCircle.realFourierCos (2 * Real.pi) k) +
      v • ContinuousMap.toLp q (AddCircle.haarAddCircle (T := 2 * Real.pi)) ℝ
        (AddCircle.realFourierSin (2 * Real.pi) k)) =
      (c * u) • ContinuousMap.toLp q (AddCircle.haarAddCircle (T := 2 * Real.pi)) ℝ
        (AddCircle.realFourierCos (2 * Real.pi) k) +
      (c * v) • ContinuousMap.toLp q (AddCircle.haarAddCircle (T := 2 * Real.pi)) ℝ
        (AddCircle.realFourierSin (2 * Real.pi) k) := by
    rw [smul_add, smul_smul, smul_smul]
  have hae : (fun x ↦ g x * (c • (u • ContinuousMap.toLp q (AddCircle.haarAddCircle (T :=
        2 * Real.pi)) ℝ (AddCircle.realFourierCos (2 * Real.pi) k) +
      v • ContinuousMap.toLp q (AddCircle.haarAddCircle (T := 2 * Real.pi)) ℝ
        (AddCircle.realFourierSin (2 * Real.pi) k))) x) =ᵐ[AddCircle.haarAddCircle]
      fun x ↦ g x * ((c * u) * AddCircle.realFourierCos (2 * Real.pi) k x +
        (c * v) * AddCircle.realFourierSin (2 * Real.pi) k x) := by
    rw [hsm]
    filter_upwards [coeFn_comb_cos_sin (q := q) (c * u) (c * v) k] with x hx; rw [hx]
  rw [integral_congr_ae hae, two_mul_integral_mul_cos_sin_comb]
  ring

private lemma two_mul_integral_mul_zero_right {q q' : ℝ≥0∞} (g : CircleHaarLp q') :
    2 * ∫ x : AddCircle (2 * Real.pi), g x * (0 : CircleHaarLp q) x ∂AddCircle.haarAddCircle =
      0 := by
  have hzero_ae :
      (fun x ↦ g x * (0 : CircleHaarLp q) x) =ᵐ[AddCircle.haarAddCircle] fun _ ↦ (0 : ℝ) := by
    filter_upwards [Lp.coeFn_zero ℝ q AddCircle.haarAddCircle] with x hx
    rw [hx, Pi.zero_apply, mul_zero]
  rw [integral_congr_ae hzero_ae, integral_zero, mul_zero]

/-- Adjoint of `truncMultiplierCLM lam β p q` under `Lp.dualEquiv` equals
`truncMultiplierCLM lam (-β) q' p'`. -/
theorem truncMultiplierCLM_adjoint_eq (lam : ℕ → ℝ) (β : ℝ) (p p' q q' : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [hp' : Fact (1 ≤ p')] [Fact (1 ≤ q')]
    [p.HolderConjugate p'] [q.HolderConjugate q']
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (hq1 : 1 < q) (hq_top : q ≠ ∞) (N : ℕ) :
    multiplierOpAdjoint p p' q q' hp1 hp_top hq1 hq_top
        (truncMultiplierCLM lam β p q hp1 hp_top N) =
      truncMultiplierCLM lam (-β) q' p' ((ENNReal.HolderConjugate.lt_top_iff_one_lt q q').mp
        (lt_top_iff_ne_top.mpr hq_top))
        ((ENNReal.HolderConjugate.ne_top_iff_ne_one q' q).mpr hq1.ne') N := by
  refine ContinuousLinearMap.ext fun g ↦ ?_
  refine ext_realCosSinCoeff_Lp (p := p') ?_ ?_ ?_
  · rw [realCosCoeff_truncMultiplierCLM]
    rw [realCosCoeff_eq_two_mul_integral ((Lp.memLp _).integrable hp'.out)]
    have hcos0 : AddCircle.realFourierCos (2 * Real.pi) 0 = 1 := by
      ext x; simp [AddCircle.realFourierCos_apply]
    rw [hcos0, realCoeff_adjoint_toLp, truncMultiplierCLM_toLp_one lam β p q hp1 hp_top N,
      two_mul_integral_mul_zero_right]
    simp
  · intro k hk
    rw [realCosCoeff_truncMultiplierCLM,
      realCosCoeff_eq_two_mul_integral ((Lp.memLp _).integrable hp'.out),
      realCoeff_adjoint_toLp, truncMultiplierCLM_toLp_cos lam β p q hp1 hp_top N k hk]
    by_cases hkN : k ≤ N
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hkN h),
        ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_Icc.mpr ⟨hk, hkN⟩) h),
        two_mul_integral_mul_smul_comb]
      simp only [neg_mul, neg_div, Real.cos_neg, Real.sin_neg]
      ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkN),
        ite_eq_right_iff.mpr (fun h ↦ absurd (Finset.mem_Icc.mp h).2 hkN),
        two_mul_integral_mul_zero_right]
  · intro k hk
    rw [realSinCoeff_truncMultiplierCLM,
      realSinCoeff_eq_two_mul_integral ((Lp.memLp _).integrable hp'.out),
      realCoeff_adjoint_toLp, truncMultiplierCLM_toLp_sin lam β p q hp1 hp_top N k hk]
    by_cases hkN : k ≤ N
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hkN h),
        ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_Icc.mpr ⟨hk, hkN⟩) h),
        two_mul_integral_mul_smul_comb]
      simp only [neg_mul, neg_div, Real.cos_neg, Real.sin_neg]
      ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkN),
        ite_eq_right_iff.mpr (fun h ↦ absurd (Finset.mem_Icc.mp h).2 hkN),
        two_mul_integral_mul_zero_right]

/-- Operator-norm bound `‖multiplierOpAdjoint ... S₁ - multiplierOpAdjoint ... S₂‖ ≤ ‖S₁ - S₂‖`. -/
theorem norm_multiplierOpAdjoint_sub_le (p p' q q' : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ p')] [Fact (1 ≤ q')]
    [p.HolderConjugate p'] [q.HolderConjugate q']
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (hq1 : 1 < q) (hq_top : q ≠ ∞)
    (S₁ S₂ : CircleHaarLp p →L[ℝ] CircleHaarLp q) :
    ‖multiplierOpAdjoint p p' q q' hp1 hp_top hq1 hq_top S₁ -
        multiplierOpAdjoint p p' q q' hp1 hp_top hq1 hq_top S₂‖ ≤ ‖S₁ - S₂‖ := by
  let eP := MeasureTheory.Lp.dualEquiv ℝ (AddCircle.haarAddCircle (T := 2 * Real.pi)) p' p hp1
    hp_top
  let eQ := MeasureTheory.Lp.dualEquiv ℝ (AddCircle.haarAddCircle (T := 2 * Real.pi)) q' q hq1
    hq_top
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (S₁ - S₂)) fun g ↦ ?_
  have hsub : multiplierOpAdjoint p p' q q' hp1 hp_top hq1 hq_top S₁ g -
      multiplierOpAdjoint p p' q q' hp1 hp_top hq1 hq_top S₂ g =
      eP.symm (ContinuousLinearMap.precomp ℝ (S₁ - S₂) (eQ g)) := by
    apply eP.injective
    ext f
    rw [map_sub, multiplierOpAdjoint_apply, multiplierOpAdjoint_apply,
      eP.apply_symm_apply, eP.apply_symm_apply, eP.apply_symm_apply]
    simp only [sub_apply, ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply]
    rw [map_sub]
  rw [sub_apply, hsub, eP.symm.norm_map, ContinuousLinearMap.precomp_apply]
  calc ‖(eQ g).comp (S₁ - S₂)‖
      ≤ ‖eQ g‖ * ‖S₁ - S₂‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖g‖ * ‖S₁ - S₂‖ := by rw [eQ.norm_map]
    _ = ‖S₁ - S₂‖ * ‖g‖ := mul_comm _ _

/-- If `truncMultiplierCLM lam β p q` converges in operator norm to `T`, then the dual
truncations `truncMultiplierCLM lam (-β) q' p'` converge in operator norm to
`multiplierOpAdjoint p p' q q' hp1 hp_top hq1 hq_top T`. -/
theorem multiplierOp_adjoint_tendsto {lam : ℕ → ℝ} {β : ℝ} (p p' q q' : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ p')] [Fact (1 ≤ q')]
    [p.HolderConjugate p'] [q.HolderConjugate q']
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (hq1 : 1 < q) (hq_top : q ≠ ∞)
    {T : CircleHaarLp p →L[ℝ] CircleHaarLp q}
    (hT : Tendsto (truncMultiplierCLM lam β p q hp1 hp_top) atTop (𝓝 T)) :
    Tendsto
      (truncMultiplierCLM lam (-β) q' p' ((ENNReal.HolderConjugate.lt_top_iff_one_lt q q').mp
        (lt_top_iff_ne_top.mpr hq_top))
        ((ENNReal.HolderConjugate.ne_top_iff_ne_one q' q).mpr hq1.ne'))
      atTop (𝓝 (multiplierOpAdjoint p p' q q' hp1 hp_top hq1 hq_top T)) := by
  rw [Metric.tendsto_atTop] at hT ⊢
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := hT ε hε
  refine ⟨N₀, fun N hN ↦ ?_⟩
  rw [← truncMultiplierCLM_adjoint_eq lam β p p' q q' hp1 hp_top hq1 hq_top N, dist_eq_norm]
  exact (norm_multiplierOpAdjoint_sub_le p p' q q' hp1 hp_top hq1 hq_top _ _).trans_lt
    (by simpa [dist_eq_norm] using hN₀ N hN)

/-- Unconditional Haar-measure duality lower bound for multiplier classes (`1 < p, q < ∞`):
`kolmogorovWidth ℝ (multiplierClassHaar lam β q' p') n ≤
  preabsoluteLinearWidth (CircleHaarLp q) (multiplierClassHaar lam β p q) n m`. -/
theorem kolmogorovWidth_multiplierClassHaar_dual_le_preabsoluteLinearWidth
    {lam : ℕ → ℝ} {β : ℝ} (p p' q q' : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ p')] [Fact (1 ≤ q')]
    [p.HolderConjugate p'] [q.HolderConjugate q']
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (hq1 : 1 < q) (hq_top : q ≠ ∞)
    {T : CircleHaarLp p →L[ℝ] CircleHaarLp q}
    (hT : Tendsto (truncMultiplierCLM lam β p q hp1 hp_top) atTop (𝓝 T)) (n m : ℕ) :
    Metric.kolmogorovWidth ℝ (multiplierClassHaar lam β q' p') n ≤
      preabsoluteLinearWidth (CircleHaarLp q) (multiplierClassHaar lam β p q) n m := by
  have hq'1 : 1 < q' := (ENNReal.HolderConjugate.lt_top_iff_one_lt q q').mp
    (lt_top_iff_ne_top.mpr hq_top)
  have hq'_top : q' ≠ ∞ := (ENNReal.HolderConjugate.ne_top_iff_ne_one q' q).mpr hq1.ne'
  let T' := multiplierOpAdjoint p p' q q' hp1 hp_top hq1 hq_top T
  have hT'_lim := multiplierOp_adjoint_tendsto p p' q q' hp1 hp_top hq1 hq_top hT
  have himg_T : multiplierClassHaar lam β p q = T '' Metric.closedBall (0 : CircleHaarLp p) 1 :=
    multiplierClassHaar_eq_image_closedBall hp1 hp_top hT
  have himg_T' : multiplierClassHaar lam (-β) q' p' =
      T' '' Metric.closedBall (0 : CircleHaarLp q') 1 :=
    multiplierClassHaar_eq_image_closedBall hq'1 hq'_top hT'_lim
  let eP := MeasureTheory.Lp.dualEquiv ℝ (AddCircle.haarAddCircle (T := 2 * Real.pi)) p' p hp1
    hp_top
  let eQ := MeasureTheory.Lp.dualEquiv ℝ (AddCircle.haarAddCircle (T := 2 * Real.pi)) q' q hq1
    hq_top
  have heQ_ball : eQ '' Metric.closedBall (0 : CircleHaarLp q') 1 =
      Metric.closedBall (0 : StrongDual ℝ (CircleHaarLp q)) 1 := by
    ext ψ; simp only [Set.mem_image, Metric.mem_closedBall, dist_zero_right]
    exact ⟨by rintro ⟨g, hg, rfl⟩; simpa [eQ.norm_map] using hg,
      fun hψ ↦ ⟨eQ.symm ψ, by simpa [eQ.symm.norm_map] using hψ, eQ.apply_symm_apply ψ⟩⟩
  have himg_precomp :
      T' '' Metric.closedBall (0 : CircleHaarLp q') 1 =
        eP.symm '' ((ContinuousLinearMap.precomp ℝ T :
          StrongDual ℝ (CircleHaarLp q) →L[ℝ] StrongDual ℝ (CircleHaarLp p)) ''
            Metric.closedBall (0 : StrongDual ℝ (CircleHaarLp q)) 1) := by
    change (eP.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((ContinuousLinearMap.precomp ℝ T).comp eQ.toContinuousLinearEquiv.toContinuousLinearMap)) ''
      Metric.closedBall (0 : CircleHaarLp q') 1 = _
    rw [← heQ_ball, ← Set.image_comp, ← Set.image_comp]
    rfl
  calc Metric.kolmogorovWidth ℝ (multiplierClassHaar lam β q' p') n
      = Metric.kolmogorovWidth ℝ (multiplierClassHaar lam (-β) q' p') n :=
        (kolmogorovWidth_multiplierClassHaar_neg_shift lam β q' p' n).symm
    _ = Metric.kolmogorovWidth ℝ (T' '' Metric.closedBall (0 : CircleHaarLp q') 1) n := by
        rw [himg_T']
    _ = Metric.kolmogorovWidth ℝ ((ContinuousLinearMap.precomp ℝ T :
          StrongDual ℝ (CircleHaarLp q) →L[ℝ] StrongDual ℝ (CircleHaarLp p)) ''
          Metric.closedBall (0 : StrongDual ℝ (CircleHaarLp q)) 1) n := by
        rw [himg_precomp, kolmogorovWidth_image_linearIsometryEquiv]
    _ = ((ContinuousLinearMap.precomp ℝ T :
          StrongDual ℝ (CircleHaarLp q) →L[ℝ] StrongDual ℝ (CircleHaarLp p)).kolmogorovNumber n :
          ℝ) :=
        Metric.kolmogorovWidth_image_closedBall_eq_kolmogorovNumber _ n
    _ ≤ Metric.setGelfandWidth ℝ (T '' Metric.closedBall (0 : CircleHaarLp p) 1) n :=
        Metric.kolmogorovNumber_precomp_le_setGelfandWidth_image_closedBall T n
    _ ≤ preabsoluteLinearWidth (CircleHaarLp q) (multiplierClassHaar lam β p q) n m := by
        rw [himg_T]
        exact gelfandWidth_le_preabsoluteLinearWidth
          (T.lipschitzWith.isBounded_image Metric.isBounded_closedBall) n m

/-- Exact exponent symmetry `1 / p'.toReal - 1 / q'.toReal = 1 / q.toReal - 1 / p.toReal` for
Hölder conjugate pairs `(p, p')` and `(q, q')`. -/
theorem one_div_conj_sub_one_div_conj (p p' q q' : ℝ≥0∞)
    [hp_hc : p.HolderConjugate p'] [hq_hc : q.HolderConjugate q'] :
    1 / p'.toReal - 1 / q'.toReal = 1 / q.toReal - 1 / p.toReal := by
  have hp_sum : p.toReal⁻¹ + p'.toReal⁻¹ = 1 := by
    rw [← ENNReal.toReal_inv, ← ENNReal.toReal_inv,
      ← ENNReal.toReal_add (ENNReal.inv_ne_top.mpr hp_hc.ne_zero)
        (ENNReal.inv_ne_top.mpr hp_hc.symm.ne_zero),
      hp_hc.inv_add_inv_eq_one, ENNReal.toReal_one]
  have hq_sum : q.toReal⁻¹ + q'.toReal⁻¹ = 1 := by
    rw [← ENNReal.toReal_inv, ← ENNReal.toReal_inv,
      ← ENNReal.toReal_add (ENNReal.inv_ne_top.mpr hq_hc.ne_zero)
        (ENNReal.inv_ne_top.mpr hq_hc.symm.ne_zero),
      hq_hc.inv_add_inv_eq_one, ENNReal.toReal_one]
  simp only [one_div]
  linarith

/-- Unconditional Lebesgue-`volume` duality lower bound for multiplier classes (`1 < p, q < ∞`):
`kolmogorovWidth ℝ (multiplierClass lam β q' p') n ≤
  preabsoluteLinearWidth (CircleLp q) (multiplierClass lam β p q) n m`. -/
theorem kolmogorovWidth_multiplierClass_dual_le_preabsoluteLinearWidth
    {lam : ℕ → ℝ} {β : ℝ} (p p' q q' : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ p')] [Fact (1 ≤ q')]
    [p.HolderConjugate p'] [q.HolderConjugate q']
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (hq1 : 1 < q) (hq_top : q ≠ ∞)
    {T : CircleHaarLp p →L[ℝ] CircleHaarLp q}
    (hT : Tendsto (truncMultiplierCLM lam β p q hp1 hp_top) atTop (𝓝 T)) (n m : ℕ) :
    Metric.kolmogorovWidth ℝ (multiplierClass lam β q' p') n ≤
      preabsoluteLinearWidth (CircleLp q) (multiplierClass lam β p q) n m := by
  have hq'1 : 1 < q' := (ENNReal.HolderConjugate.lt_top_iff_one_lt q q').mp
    (lt_top_iff_ne_top.mpr hq_top)
  have hq'_top : q' ≠ ∞ := (ENNReal.HolderConjugate.ne_top_iff_ne_one q' q).mpr hq1.ne'
  have hT'_lim := multiplierOp_adjoint_tendsto p p' q q' hp1 hp_top hq1 hq_top hT
  have hbdd_pq : Bornology.IsBounded (multiplierClassHaar lam β p q) :=
    (isCompact_multiplierClassHaar hp1 hp_top hT).isBounded
  have hbdd_q'p' : Bornology.IsBounded (multiplierClassHaar lam β q' p') := by
    have hcomp_neg : IsCompact (multiplierClassHaar lam (-β) q' p') :=
      isCompact_multiplierClassHaar hq'1 hq'_top hT'_lim
    have heq : multiplierClassHaar lam β q' p' =
        reflectHaarLp p' '' multiplierClassHaar lam (-β) q' p' :=
      (reflectHaarLp_image_multiplierClassHaar lam β q' p').symm
    rw [heq]
    exact (hcomp_neg.image (reflectHaarLp p').continuous).isBounded
  rw [kolmogorovWidth_multiplierClass_eq_haar hbdd_q'p' n,
    preabsoluteLinearWidth_multiplierClass_eq_haar hbdd_pq n m,
    one_div_conj_sub_one_div_conj p p' q q']
  exact mul_le_mul_of_nonneg_left
    (kolmogorovWidth_multiplierClassHaar_dual_le_preabsoluteLinearWidth p p' q q' hp1 hp_top hq1
      hq_top hT n m)
    (Real.rpow_pos_of_pos Real.two_pi_pos _).le

/-- Partial-sum factorization `(realFourierPartialSumLpCLM q q N).comp T = truncMultiplierCLM N`
whenever `truncMultiplierCLM lam β p q hp1 hp_top` converges in operator norm to `T`. -/
theorem realFourierPartialSumLpCLM_comp_of_tendsto {lam : ℕ → ℝ} {β : ℝ} {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {T : CircleHaarLp p →L[ℝ] CircleHaarLp q}
    (hT : Tendsto (truncMultiplierCLM lam β p q hp1 hp_top) atTop (𝓝 T)) (N : ℕ) :
    (realFourierPartialSumLpCLM q q N).comp T = truncMultiplierCLM lam β p q hp1 hp_top N := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  have hmult := isShiftedMultiplierOf_iff.mp
    (isShiftedMultiplierOf_of_tendsto_truncMultiplierCLM hp1 hp_top hT f)
  refine ext_realCosSinCoeff_Lp (p := q) ?_ ?_ ?_
  · rw [ContinuousLinearMap.comp_apply, realCosCoeff_realFourierPartialSumLpCLM,
      realCosCoeff_truncMultiplierCLM]
    simp
  · intro j hj
    rw [ContinuousLinearMap.comp_apply, realCosCoeff_realFourierPartialSumLpCLM,
      realCosCoeff_truncMultiplierCLM, (hmult.2 j hj).1]
  · intro j hj
    rw [ContinuousLinearMap.comp_apply, realSinCoeff_realFourierPartialSumLpCLM,
      realSinCoeff_truncMultiplierCLM, (hmult.2 j hj).2]

/-- Fourier partial-sum upper bound for `preabsoluteLinearWidth` on `CircleHaarLp q`:
if `truncMultiplierCLM lam β p q hp1 hp_top` converges to `T`, `2 * N ≤ n`, and
`‖T - truncMultiplierCLM lam β p q hp1 hp_top N‖ ≤ B` (`0 ≤ B`), then
`preabsoluteLinearWidth (CircleHaarLp q) (multiplierClassHaar lam β p q) n m ≤ B`. -/
theorem preabsoluteLinearWidth_multiplierClassHaar_le_of_tendsto {lam : ℕ → ℝ} {β : ℝ}
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {T : CircleHaarLp p →L[ℝ] CircleHaarLp q}
    (hT : Tendsto (truncMultiplierCLM lam β p q hp1 hp_top) atTop (𝓝 T))
    {N n m : ℕ} (hNn : 2 * N ≤ n) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ‖T - truncMultiplierCLM lam β p q hp1 hp_top N‖ ≤ B) :
    preabsoluteLinearWidth (CircleHaarLp q) (multiplierClassHaar lam β p q) n m ≤ B := by
  refine (preabsoluteLinearWidth_antitone_right (CircleHaarLp q) (multiplierClassHaar lam β p q) n
    (Nat.zero_le m)).trans ?_
  rw [preabsoluteLinearWidth_zero_right]
  refine Metric.linearWidth_le_of_forall_norm_sub_le (P := realFourierPartialSumLpCLM q q N)
    ((rank_realFourierPartialSumLpCLM_le q q N).trans (by exact_mod_cast hNn)) hB0 fun f hf ↦ ?_
  rw [multiplierClassHaar_eq_image_closedBall hp1 hp_top hT] at hf
  rcases hf with ⟨φ, hφ, rfl⟩
  have hφ1 : ‖φ‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hφ
  have hdiff : T φ - realFourierPartialSumLpCLM q q N (T φ) =
      (T - truncMultiplierCLM lam β p q hp1 hp_top N) φ := by
    have hcomp := congrArg (fun S : CircleHaarLp p →L[ℝ] CircleHaarLp q ↦ S φ)
      (realFourierPartialSumLpCLM_comp_of_tendsto hp1 hp_top hT N)
    simpa [sub_apply] using congrArg (fun y ↦ T φ - y) hcomp
  rw [hdiff]
  exact ((T - truncMultiplierCLM lam β p q hp1 hp_top N).le_opNorm φ).trans
    ((mul_le_mul hB hφ1 (norm_nonneg φ) hB0).trans_eq (mul_one B))

/-- Fourier partial-sum upper bound for `preabsoluteLinearWidth` on `CircleLp q` (Lebesgue
`volume`). -/
theorem preabsoluteLinearWidth_multiplierClass_le_of_tendsto {lam : ℕ → ℝ} {β : ℝ}
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {T : CircleHaarLp p →L[ℝ] CircleHaarLp q}
    (hT : Tendsto (truncMultiplierCLM lam β p q hp1 hp_top) atTop (𝓝 T))
    {N n m : ℕ} (hNn : 2 * N ≤ n) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ‖T - truncMultiplierCLM lam β p q hp1 hp_top N‖ ≤ B) :
    preabsoluteLinearWidth (CircleLp q) (multiplierClass lam β p q) n m ≤
      (2 * Real.pi) ^ (1 / q.toReal - 1 / p.toReal) * B := by
  have hbdd : Bornology.IsBounded (multiplierClassHaar lam β p q) :=
    (isCompact_multiplierClassHaar hp1 hp_top hT).isBounded
  rw [preabsoluteLinearWidth_multiplierClass_eq_haar hbdd n m]
  exact mul_le_mul_of_nonneg_left
    (preabsoluteLinearWidth_multiplierClassHaar_le_of_tendsto hp1 hp_top hT hNn hB0 hB)
    (Real.rpow_pos_of_pos Real.two_pi_pos _).le

end MultiplierOperatorsAndDuality

end Papers.arxiv_2402_05475
