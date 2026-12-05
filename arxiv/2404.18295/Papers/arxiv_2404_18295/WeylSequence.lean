module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaïs Ammari, Rachid Assel, Mouez Dimassi,
   "Spectral analysis and best decay rate of the wave propagator on the tadpole graph",
   arXiv:2404.18295 (v1), https://arxiv.org/abs/2404.18295. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnboundedOperator.WeylSpectrum
public import Papers.arxiv_2404_18295.Operator
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.MeasureTheory.Function.Lp.Norm

/-! # Weyl Sequence on the Imaginary Axis $i\mathbb{R}$
Sec. 3 (`main.tex` L615–626) of `arXiv:2404.18295v1`:
- Compactly supported smooth Weyl sequence on $R_1$ along dyadic scales $j = 2^k$, proving
  $i\mathbb{R} \subset \sigma_{\mathrm{W}}(\mathcal{A}_\alpha) \subset \sigma(\mathcal{A}_\alpha)$
  for all $\alpha \in \mathbb{R}$ and $L > 0$.
Uses standard Lean axioms. Source discrepancies: None. -/

public noncomputable section
namespace Papers.arxiv_2404_18295
open MeasureTheory Set Filter TopologicalSpace intervalIntegral TauCeti
open scoped InnerProductSpace Distributions Topology

private theorem h1r1_t0_smul (z : ℂ) (u : H1R1) : (z • u).traceZero = z * u.traceZero := by
  change DotH1R1.traceZero (H1R1.toDotH1 (z • u)) = _; rw [map_smul, map_smul]; rfl

private theorem h1r2_t0_zero (L : ℝ) : (0 : H1R2 L).traceZero = 0 := by
  change DotH1R2.traceZero L (H1R2.toDotH1 L 0) = 0; rw [map_zero, map_zero]

private theorem h1r2_tL_zero (L : ℝ) : (0 : H1R2 L).traceL = 0 := by
  change DotH1R2.traceL L (H1R2.toDotH1 L 0) = 0; rw [map_zero, map_zero]

private theorem derivLM_derivLIE_symm {L : ℝ} [Fact (0 < L)]
    (gU : zeroMeanL2GraphSubmodule L) :
    HatH1Graph.derivLM L ((HatH1Graph.derivLIE L).symm gU) = gU.1 :=
  (HatH1Graph.derivLIE_apply L _).symm.trans
    (congrArg Subtype.val ((HatH1Graph.derivLIE L).apply_symm_apply gU))

private theorem toL2L_edge1' {L : ℝ} (x : H1Graph L) :
    (H1Graph.toL2L L x).edge1 = H1R1.valL x.edge1 :=
  (H1Graph.toL2L_edge1 x).trans (H1R1.valL_apply x.edge1).symm

private theorem toL2L_edge2' {L : ℝ} (x : H1Graph L) :
    (H1Graph.toL2L L x).edge2 = H1R2.valL L x.edge2 :=
  (H1Graph.toL2L_edge2 x).trans (H1R2.valL_apply x.edge2).symm

private theorem deriv_eq_zero_outside_Ioo {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hsupp : ∀ x ∉ Ioo (1 : ℝ) 2, f x = 0) {x : ℝ} (hx : x ∉ Ioo (1 : ℝ) 2) :
    deriv f x = 0 := by
  rcases le_or_gt x 1 with hx1 | hx2
  · have hu : UniqueDiffWithinAt ℝ (Iic 1) x := uniqueDiffOn_Iic 1 x hx1
    have hdc : HasDerivWithinAt f 0 (Iic 1) x :=
      (hasDerivWithinAt_const x (Iic 1) (0 : ℝ)).congr
        (fun y hy ↦ hsupp y fun h ↦ not_le.2 h.1 hy) (hsupp x hx)
    exact ((hdc.derivWithin hu).symm.trans ((hf x).hasDerivAt.hasDerivWithinAt.derivWithin hu)).symm
  · have hx2' : 2 ≤ x := not_lt.1 fun h ↦ hx ⟨hx2, h⟩
    have hu : UniqueDiffWithinAt ℝ (Ici 2) x := uniqueDiffOn_Ici 2 x hx2'
    have hdc : HasDerivWithinAt f 0 (Ici 2) x :=
      (hasDerivWithinAt_const x (Ici 2) (0 : ℝ)).congr
        (fun y hy ↦ hsupp y fun h ↦ not_lt.2 hy h.2) (hsupp x hx)
    exact ((hdc.derivWithin hu).symm.trans ((hf x).hasDerivAt.hasDerivWithinAt.derivWithin hu)).symm

private theorem exists_smooth_bump_Ioo_1_2 :
    ∃ χ : ℝ → ℝ, ContDiff ℝ 2 χ ∧ (∀ x ∉ Ioo (1 : ℝ) 2, χ x = 0) ∧
      ∫ x in Ioi (0 : ℝ), (χ x) ^ 2 = 1 := by
  obtain ⟨ψ, hψ_cd, _, _, hψ_supp, hψ_one, _⟩ :=
    TauCeti.exists_contDiff_plateau (a := (1 : ℝ)) (b := 2) (δ := (1 / 4 : ℝ)) (by norm_num)
  have hcs : HasCompactSupport fun x ↦ (ψ x) ^ 2 := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := 1) (b := 2)) ?_
    intro x hx; by_contra hnx
    have hx0 : ψ x = 0 := hψ_supp x (fun h ↦ hnx (Ioo_subset_Icc_self h))
    simp [hx0] at hx
  have hint_R : Integrable fun x ↦ (ψ x) ^ 2 :=
    (hψ_cd.continuous.pow 2).integrable_of_hasCompactSupport hcs
  have hI_eq : ∫ x in Ioi (0 : ℝ), (ψ x) ^ 2 = ∫ x in Ioo (1 : ℝ) 2, (ψ x) ^ 2 := by
    rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
      ← MeasureTheory.integral_indicator measurableSet_Ioo]
    congr 1; ext x; by_cases hx : x ∈ Ioo (1 : ℝ) 2
    · simp [hx, mem_Ioi.2 (by linarith [hx.1] : 0 < x)]
    · simp [hx, hψ_supp x hx]
  have hpos : 0 < ∫ x in Ioi (0 : ℝ), (ψ x) ^ 2 := by
    rw [hI_eq]
    have hsub : Ioo (5 / 4 : ℝ) (7 / 4) ⊆ Ioo 1 2 := fun _ hx ↦
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hmono : ∫ x in Ioo (5 / 4 : ℝ) (7 / 4), (ψ x) ^ 2 ≤ ∫ x in Ioo (1 : ℝ) 2, (ψ x) ^ 2 :=
      setIntegral_mono_set hint_R.integrableOn (.of_forall fun _ ↦ sq_nonneg _)
        hsub.eventuallySubset
    have hlow : ∫ x in Ioo (5 / 4 : ℝ) (7 / 4), (ψ x) ^ 2 = 1 / 2 := by
      have hc : ∫ x in Ioo (5 / 4 : ℝ) (7 / 4), (ψ x) ^ 2 =
          ∫ _ in Ioo (5 / 4 : ℝ) (7 / 4), (1 : ℝ) :=
        setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
          simp [hψ_one x ⟨by linarith [hx.1], by linarith [hx.2]⟩]
      rw [hc, setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo_of_le (by norm_num)]
      norm_num
    linarith
  let c : ℝ := (Real.sqrt (∫ x in Ioi (0 : ℝ), (ψ x) ^ 2))⁻¹
  refine ⟨fun x ↦ c * ψ x, (hψ_cd.of_le (by simp)).const_smul c,
    fun x hx ↦ by simp [hψ_supp x hx], ?_⟩
  have hsq : ∀ x, (c * ψ x) ^ 2 = c ^ 2 * (ψ x) ^ 2 := fun x ↦ by ring
  simp_rw [hsq, MeasureTheory.integral_const_mul]
  have hc2 : c ^ 2 = (∫ x in Ioi (0 : ℝ), (ψ x) ^ 2)⁻¹ := by
    dsimp only [c]; rw [inv_pow, Real.sq_sqrt hpos.le]
  rw [hc2, inv_mul_cancel₀ hpos.ne']

private theorem memLp_of_compact_Ioo_1_2 {f : ℝ → ℂ} (hc : Continuous f)
    (hsupp : ∀ x ∉ Ioo (1 : ℝ) 2, f x = 0) :
    MemLp f 2 (volume.restrict (Ioi (0 : ℝ))) := by
  have hcs : HasCompactSupport f := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := 1) (b := 2)) ?_
    intro x hx; by_contra hnx
    exact hx (hsupp x fun h ↦ hnx (Ioo_subset_Icc_self h))
  exact (hc.memLp_of_hasCompactSupport hcs).mono_measure Measure.restrict_le_self

private theorem memLp_scale_Ioo_1_2 {f : ℝ → ℂ} (hc : Continuous f)
    (hsupp : ∀ x ∉ Ioo (1 : ℝ) 2, f x = 0) {j : ℝ} (hj : 0 < j) :
    MemLp (fun x : ℝ ↦ f (x / j)) 2 (volume.restrict (Ioi (0 : ℝ))) := by
  have hcs : HasCompactSupport fun x : ℝ ↦ f (x / j) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := j) (b := 2 * j)) ?_
    intro x hx; by_contra hnx
    apply hx; apply hsupp; intro ⟨h1, h2⟩
    exact hnx ⟨le_trans (by linarith) ((lt_div_iff₀ hj).1 h1).le, ((div_lt_iff₀ hj).1 h2).le⟩
  exact ((hc.comp (continuous_id.div_const j)).memLp_of_hasCompactSupport hcs).mono_measure
    Measure.restrict_le_self

private theorem memLp_scale_exp {e_fun : ℝ → ℂ} (he_cont : Continuous e_fun)
    (he_norm : ∀ x, ‖e_fun x‖ = 1) {ψ : ℝ → ℝ} (hψ_cont : Continuous ψ)
    (hψ_supp : ∀ x ∉ Ioo (1 : ℝ) 2, ψ x = 0) {j : ℝ} (hj : 0 < j) (p : ℝ) :
    MemLp (fun x : ℝ ↦ (j ^ p : ℝ) • (e_fun x * ((ψ (x / j) : ℝ) : ℂ))) 2
      (volume.restrict (Ioi (0 : ℝ))) :=
  (memLp_scale_Ioo_1_2 (Complex.continuous_ofReal.comp hψ_cont)
    (fun x hx ↦ by simp [hψ_supp x hx]) hj).of_le_mul (c := |j ^ p|)
    (Continuous.aestronglyMeasurable (by have := he_cont; have := hψ_cont; fun_prop))
    (Filter.Eventually.of_forall fun x ↦ by
      simp only [norm_smul, norm_mul, he_norm, one_mul, Real.norm_eq_abs, Function.comp_apply,
        Complex.norm_real, le_refl])

private theorem norm_sq_scale_Ioi {f : ℝ → ℂ} {j : ℝ} (hj : 0 < j) {g : ℝ → ℂ} (p : ℝ)
    (hgnorm : ∀ x : ℝ, ‖g x‖ = j ^ p * ‖f (x / j)‖)
    (hm : MemLp g 2 (volume.restrict (Ioi (0 : ℝ)))) :
    ‖hm.toLp g‖ ^ 2 = j ^ (2 * p + 1) * ∫ y in Ioi (0 : ℝ), ‖f y‖ ^ 2 := by
  rw [MemLp.norm_toLp_sq]
  have hae : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)),
      ‖g x‖ ^ 2 = j ^ (2 * p) * ‖f (x / j)‖ ^ 2 :=
    .of_forall fun x ↦ by
      rw [hgnorm x, mul_pow, ← Real.rpow_natCast (j ^ p) 2, ← Real.rpow_mul hj.le,
        show p * ((2 : ℕ) : ℝ) = 2 * p by norm_num; ring]
  rw [setIntegral_congr_ae measurableSet_Ioi ((ae_restrict_iff' measurableSet_Ioi).1 hae),
    MeasureTheory.integral_const_mul]
  have hchange := MeasureTheory.integral_comp_mul_left_Ioi (fun y ↦ ‖f y‖ ^ 2) 0 (inv_pos.2 hj)
  simp only [inv_inv, mul_zero, smul_eq_mul] at hchange
  rw [show (fun x ↦ ‖f (x / j)‖ ^ 2) = (fun x ↦ ‖f (j⁻¹ * x)‖ ^ 2) from
    funext fun x ↦ by rw [div_eq_inv_mul], hchange, ← mul_assoc]
  congr 1
  conv_lhs => arg 2; rw [← Real.rpow_one j]
  exact (Real.rpow_add hj (2 * p) 1).symm

private theorem pow2_rpow_neg_sq (k m : ℕ) (p : ℝ) (hp : 2 * p + 1 = -(2 * (m : ℝ))) :
    ((2 : ℝ) ^ k) ^ (2 * p + 1) = ((2⁻¹ : ℝ) ^ (m * k)) ^ 2 := by
  rw [hp, ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num),
    show (k : ℝ) * -(2 * (m : ℝ)) = -((m * k * 2 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_neg (by norm_num), Real.rpow_natCast, pow_mul, inv_pow, inv_pow]

private theorem weyl_mem_domain_and_apply (α L : ℝ) [Fact (0 < L)]
    (u₁ u₂' : H1R1) (hu₂ : H1R1.valL u₂' = H1R1.derivL u₁) (hu0 : u₁.traceZero = 0)
    (hu'0 : u₂'.traceZero = 0) (z : ℂ) :
    let v₁ : H1R1 := z • u₁
    let vH : H1Graph L := H1Graph.mk v₁ 0
      (by rw [h1r1_t0_smul, hu0, mul_zero, h1r2_t0_zero])
      (by rw [h1r1_t0_smul, hu0, mul_zero, h1r2_tL_zero])
    let gU : zeroMeanL2GraphSubmodule L := ⟨L2Graph.mk (H1R1.derivL u₁) 0,
      (mem_zeroMeanL2GraphSubmodule_iff (Fact.out : 0 < L)).2 (by
        rw [L2Graph.edge2_mk, intervalIntegral.integral_of_le (Fact.out : 0 < L).le,
          integral_Ioc_eq_integral_Ioo]
        exact (MeasureTheory.integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
          (coe_edgeR2 L).ge (Lp.coeFn_zero ℂ 2 _))).trans (integral_zero _ _))⟩
    let U : EnergySpace L :=
      EnergySpace.mk ((HatH1Graph.derivLIE L).symm gU) (H1Graph.toL2L L vH)
    ∃ hU : U ∈ (tadpoleOp α L).domain,
      tadpoleOp α L ⟨U, hU⟩ - z • U =
        EnergySpace.mk 0 (L2Graph.mk (H1R1.derivL u₂' - (z ^ 2) • H1R1.valL u₁) 0) := by
  intro v₁ vH gU U
  have hu_deriv := derivLM_derivLIE_symm gU
  have hv₁_t0 : v₁.traceZero = 0 := by rw [show v₁ = z • u₁ from rfl, h1r1_t0_smul, hu0, mul_zero]
  have hTrans : TransmissionCond α u₂' 0 vH := by
    rw [transmissionCond_iff, hu'0, h1r2_t0_zero, h1r2_tL_zero, H1Graph.trace_mk, hv₁_t0]; ring
  have h1 : u₂'.val = (HatH1Graph.derivLM L U.first).edge1 := by
    rw [EnergySpace.first_mk, hu_deriv, L2Graph.edge1_mk, ← hu₂, H1R1.valL_apply]
  have h2 : (0 : H1R2 L).val = (HatH1Graph.derivLM L U.first).edge2 := by
    rw [← H1R2.valL_apply, map_zero, EnergySpace.first_mk, hu_deriv, L2Graph.edge2_mk]
  have hU : U ∈ (tadpoleOp α L).domain := by
    rw [mem_tadpoleOp_domain_iff]; exact ⟨vH, u₂', 0, rfl, h1, h2, hTrans⟩
  refine ⟨hU, ?_⟩
  rw [tadpoleOp_apply_eq hU rfl h1 h2]
  refine EnergySpace.ext ?_ ?_
  · rw [EnergySpace.first_sub, EnergySpace.first_smul, EnergySpace.first_mk,
      EnergySpace.first_mk, EnergySpace.first_mk]
    apply (HatH1Graph.derivLIE L).injective
    apply Subtype.ext
    rw [map_sub, map_smul, map_zero, Submodule.coe_sub, Submodule.coe_smul, ZeroMemClass.coe_zero,
      HatH1Graph.derivLIE_apply, HatH1Graph.derivLIE_apply, H1Graph.derivLM_toHatH1, hu_deriv]
    refine L2Graph.ext ?_ ?_
    · rw [L2Graph.edge1_sub, L2Graph.edge1_smul, L2Graph.edge1_zero, H1Graph.derivL2L_edge1,
        H1Graph.edge1_mk, L2Graph.edge1_mk, show v₁ = z • u₁ from rfl, ← H1R1.derivL_apply,
        map_smul, sub_self]
    · rw [L2Graph.edge2_sub, L2Graph.edge2_smul, L2Graph.edge2_zero, H1Graph.derivL2L_edge2,
        H1Graph.edge2_mk, L2Graph.edge2_mk, ← H1R2.derivL_apply, map_zero, smul_zero, sub_self]
  · rw [EnergySpace.second_sub, EnergySpace.second_smul, EnergySpace.second_mk,
      EnergySpace.second_mk, EnergySpace.second_mk]
    refine L2Graph.ext ?_ ?_
    · rw [L2Graph.edge1_sub, L2Graph.edge1_smul, L2Graph.edge1_mk, L2Graph.edge1_mk,
        toL2L_edge1', H1Graph.edge1_mk, show v₁ = z • u₁ from rfl, map_smul, smul_smul, ← pow_two]
    · rw [L2Graph.edge2_sub, L2Graph.edge2_smul, L2Graph.edge2_mk, L2Graph.edge2_mk,
        toL2L_edge2', H1Graph.edge2_mk, map_zero, map_zero, smul_zero, sub_self]

private theorem inner_l2R1_eq_zero_of_disjoint_Ioo {f g : L2R1} {a₁ b₁ a₂ b₂ : ℝ}
    (hb : b₁ ≤ a₂) (hf : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), x ∉ Ioo a₁ b₁ → f x = 0)
    (hg : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), x ∉ Ioo a₂ b₂ → g x = 0) :
    ⟪f, g⟫_ℂ = 0 := by
  rw [L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hf, hg] with x hx1 hx2
  by_cases hmem : x ∈ Ioo a₁ b₁
  · have hnot : x ∉ Ioo a₂ b₂ := fun h ↦ by linarith [hmem.2, h.1]
    simp [hx2 hnot]
  · simp [hx1 hmem]

private theorem weyl_inner_lt {α L : ℝ} [Fact (0 < L)] (U : ℕ → (tadpoleOp α L).domain)
    (hsupp1 : ∀ k, ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)),
      x ∉ Ioo ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)) →
        ((HatH1Graph.derivLM L (U k : EnergySpace L).first).edge1 : ℝ → ℂ) x = 0)
    (hsupp2 : ∀ k, ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)),
      x ∉ Ioo ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)) →
        ((U k : EnergySpace L).second.edge1 : ℝ → ℂ) x = 0)
    (hzero1 : ∀ k, (HatH1Graph.derivLM L (U k : EnergySpace L).first).edge2 = 0)
    (hzero2 : ∀ k, (U k : EnergySpace L).second.edge2 = 0)
    {k₁ k₂ : ℕ} (hlt : k₁ < k₂) :
    ⟪(U k₁ : EnergySpace L), (U k₂ : EnergySpace L)⟫_ℂ = 0 := by
  have hpow : (2 : ℝ) ^ (k₁ + 1) ≤ (2 : ℝ) ^ k₂ := pow_le_pow_right₀ (by norm_num) hlt
  rw [EnergySpace.inner_eq, HatH1Graph.inner_eq, L2Graph.inner_eq, L2Graph.inner_eq,
    hzero1 k₁, hzero1 k₂, hzero2 k₁, hzero2 k₂, inner_zero_left, add_zero, add_zero,
    inner_l2R1_eq_zero_of_disjoint_Ioo hpow (hsupp1 k₁) (hsupp1 k₂),
    inner_l2R1_eq_zero_of_disjoint_Ioo hpow (hsupp2 k₁) (hsupp2 k₂), add_zero]

private theorem weyl_orthonormal_from_disjoint {α L : ℝ} [Fact (0 < L)]
    (U : ℕ → (tadpoleOp α L).domain) (hnorm : ∀ k, (U k : EnergySpace L) ≠ 0)
    (hsupp1 : ∀ k, ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)),
      x ∉ Ioo ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)) →
        ((HatH1Graph.derivLM L (U k : EnergySpace L).first).edge1 : ℝ → ℂ) x = 0)
    (hsupp2 : ∀ k, ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)),
      x ∉ Ioo ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)) →
        ((U k : EnergySpace L).second.edge1 : ℝ → ℂ) x = 0)
    (hzero1 : ∀ k, (HatH1Graph.derivLM L (U k : EnergySpace L).first).edge2 = 0)
    (hzero2 : ∀ k, (U k : EnergySpace L).second.edge2 = 0)
    {z : ℂ} (hlim : Tendsto (fun k ↦ ‖tadpoleOp α L (U k) - z • (U k : EnergySpace L)‖ /
      ‖(U k : EnergySpace L)‖) atTop (𝓝 0)) :
    z ∈ (tadpoleOp α L).weylSpectrum := by
  rw [LinearPMap.mem_weylSpectrum_iff]
  let W : ℕ → (tadpoleOp α L).domain := fun k ↦ ((‖(U k : EnergySpace L)‖ : ℝ)⁻¹ : ℂ) • U k
  refine ⟨W, ⟨fun k ↦ ?_, fun {k₁ k₂} hne ↦ ?_⟩, ?_⟩
  · dsimp only [W]
    rw [Submodule.coe_smul, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.2 (hnorm k))]
  · dsimp only [W]
    rw [Submodule.coe_smul, Submodule.coe_smul, inner_smul_left, inner_smul_right]
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · rw [weyl_inner_lt U hsupp1 hsupp2 hzero1 hzero2 hlt, mul_zero, mul_zero]
    · exact absurd rfl hne
    · rw [← inner_conj_symm (U k₁ : EnergySpace L) (U k₂ : EnergySpace L),
        weyl_inner_lt U hsupp1 hsupp2 hzero1 hzero2 hgt, map_zero, mul_zero, mul_zero]
  · refine hlim.congr fun k ↦ ?_
    dsimp only [W]
    rw [(tadpoleOp α L).map_smul, Submodule.coe_smul, smul_comm, ← smul_sub, norm_smul, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), inv_mul_eq_div]

private theorem scale_notMem_Ioo {f : ℝ → ℂ} (hsupp : ∀ x ∉ Ioo (1 : ℝ) 2, f x = 0)
    {j x : ℝ} (hj : 0 < j) (hx : x ∉ Ioo j (2 * j)) : f (x / j) = 0 :=
  hsupp (x / j) fun ⟨h1, h2⟩ ↦ hx ⟨by linarith [(lt_div_iff₀ hj).1 h1], (div_lt_iff₀ hj).1 h2⟩

private theorem mem_weylSpectrum_zero (α L : ℝ) [Fact (0 < L)] :
    (0 : ℂ) ∈ (tadpoleOp α L).weylSpectrum := by
  obtain ⟨χ, hχ_cd, hχ_supp, hχ_int⟩ := exists_smooth_bump_Ioo_1_2
  let χ' : ℝ → ℝ := deriv χ
  let χ'' : ℝ → ℝ := deriv χ'
  have hχ'_cd : ContDiff ℝ 1 χ' := (contDiff_succ_iff_deriv.1 hχ_cd).2.2
  have hχ'_supp : ∀ x ∉ Ioo (1 : ℝ) 2, χ' x = 0 := fun x hx ↦
    deriv_eq_zero_outside_Ioo (hχ_cd.differentiable (by simp)) hχ_supp hx
  have hχ''_supp : ∀ x ∉ Ioo (1 : ℝ) 2, χ'' x = 0 := fun x hx ↦
    deriv_eq_zero_outside_Ioo (hχ'_cd.differentiable one_ne_zero) hχ'_supp hx
  have hχ''_cont : Continuous χ'' := hχ'_cd.continuous_deriv le_rfl
  have hχ'_mem : MemLp (fun x ↦ ((χ' x : ℝ) : ℂ)) 2 (volume.restrict (Ioi (0 : ℝ))) :=
    memLp_of_compact_Ioo_1_2 (by fun_prop) fun x hx ↦ by simp [hχ'_supp x hx]
  let I' : ℝ := ∫ x in Ioi (0 : ℝ), ‖((χ' x : ℝ) : ℂ)‖ ^ 2
  let I'' : ℝ := ∫ x in Ioi (0 : ℝ), ‖((χ'' x : ℝ) : ℂ)‖ ^ 2
  let C' : ℝ := Real.sqrt I'
  let C'' : ℝ := Real.sqrt I''
  have hI'_nonneg : 0 ≤ I' := setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ sq_nonneg _
  have hI''_nonneg : 0 ≤ I'' := setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ sq_nonneg _
  have hI'_pos : 0 < I' := by
    have hnz : ‖hχ'_mem.toLp _‖ ^ 2 ≠ 0 := by
      intro h0
      have hae : (fun x ↦ ((χ' x : ℝ) : ℂ)) =ᵐ[volume.restrict (Ioi 0)] 0 :=
        hχ'_mem.coeFn_toLp.symm.trans ((norm_eq_zero.1 (sq_eq_zero_iff.1 h0)) ▸
          Lp.coeFn_zero ℂ 2 _)
      have h_eq : EqOn χ' 0 (Ioi 0) := Measure.eqOn_open_of_ae_eq
        (hae.mono fun x hx ↦ by simpa [Complex.ofReal_eq_zero] using hx) isOpen_Ioi
        hχ'_cd.continuous.continuousOn continuousOn_const
      have hI0 : ∫ x in Ioi (0 : ℝ), (χ x) ^ 2 = 0 := by
        refine integral_eq_zero_of_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ ?_)
        have hx0 : χ x = χ 1 := isPreconnected_Ioi.eq_of_hasDerivWithinAt_zero
          (fun t ht ↦ ((hχ_cd.differentiable (by simp) t).hasDerivAt.hasDerivWithinAt
            ).congr_deriv (h_eq ht)) hx (by norm_num)
        simp [hx0, hχ_supp 1 (by simp)]
      linarith
    rw [MemLp.norm_toLp_sq] at hnz; exact lt_of_le_of_ne hI'_nonneg (fun h ↦ hnz h.symm)
  have hC'_pos : 0 < C' := Real.sqrt_pos.2 hI'_pos
  let u₁ (k : ℕ) : H1R1 :=
    let j : ℝ := (2 : ℝ) ^ k
    have hj : 0 < j := by positivity
    let f0 (x : ℝ) : ℂ := (j ^ (1 / 2 : ℝ) : ℝ) • ((1 : ℂ) * ((χ (x / j) : ℝ) : ℂ))
    let f1 (x : ℝ) : ℂ := (j ^ (-(1 / 2 : ℝ)) : ℝ) • ((1 : ℂ) * ((χ' (x / j) : ℝ) : ℂ))
    have hm0 := memLp_scale_exp continuous_const (fun _ ↦ norm_one) hχ_cd.continuous hχ_supp hj
      (1 / 2 : ℝ)
    have hm1 := memLp_scale_exp continuous_const (fun _ ↦ norm_one) hχ'_cd.continuous hχ'_supp hj
      (-(1 / 2 : ℝ))
    H1R1.ofHasDerivAt (fun x _ ↦ by
      have hch := (((hχ_cd.differentiable (by simp) _).hasDerivAt).comp x
        ((hasDerivAt_id x).div_const j)).ofReal_comp
      refine ((hch.const_mul (1 : ℂ)).const_smul (j ^ (1 / 2 : ℝ))).congr_deriv ?_
      have hpow : ((j ^ (1 / 2 : ℝ) : ℝ) : ℂ) * (j : ℂ)⁻¹ = ((j ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Real.rpow_neg_one j,
          ← Real.rpow_add hj]
        norm_num
      have hpow' : ((j ^ (2⁻¹ : ℝ) : ℝ) : ℂ) * (j : ℂ)⁻¹ = ((j ^ (-2⁻¹ : ℝ) : ℝ) : ℂ) := by
        simpa [one_div] using hpow
      simp only [id_eq, one_div, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_inv]
      linear_combination ((deriv χ (x / j) : ℝ) : ℂ) * hpow') hm0 hm1
  let u₂' (k : ℕ) : H1R1 :=
    let j : ℝ := (2 : ℝ) ^ k
    have hj : 0 < j := by positivity
    let f1 (x : ℝ) : ℂ := (j ^ (-(1 / 2 : ℝ)) : ℝ) • ((1 : ℂ) * ((χ' (x / j) : ℝ) : ℂ))
    let f2 (x : ℝ) : ℂ := (j ^ (-(3 / 2 : ℝ)) : ℝ) • ((1 : ℂ) * ((χ'' (x / j) : ℝ) : ℂ))
    have hm1 := memLp_scale_exp continuous_const (fun _ ↦ norm_one) hχ'_cd.continuous hχ'_supp hj
      (-(1 / 2 : ℝ))
    have hm2 := memLp_scale_exp continuous_const (fun _ ↦ norm_one) hχ''_cont hχ''_supp hj
      (-(3 / 2 : ℝ))
    H1R1.ofHasDerivAt (fun x _ ↦ by
      have hch := (((hχ'_cd.differentiable one_ne_zero _).hasDerivAt).comp x
        ((hasDerivAt_id x).div_const j)).ofReal_comp
      refine ((hch.const_mul (1 : ℂ)).const_smul (j ^ (-(1 / 2 : ℝ)))).congr_deriv ?_
      have hpow : ((j ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (j : ℂ)⁻¹ =
          ((j ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Real.rpow_neg_one j,
          ← Real.rpow_add hj]
        norm_num
      have hpow' : ((j ^ (-2⁻¹ : ℝ) : ℝ) : ℂ) * (j : ℂ)⁻¹ =
          ((j ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) := by
        simpa [one_div] using hpow
      dsimp only [χ'']
      simp only [id_eq, one_div, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_inv]
      linear_combination ((deriv χ' (x / j) : ℝ) : ℂ) * hpow') hm1 hm2
  have hu_rel (k : ℕ) : H1R1.valL (u₂' k) = H1R1.derivL (u₁ k) := by
    dsimp only [u₂', u₁]
    rw [H1R1.valL_apply, H1R1.derivL_apply, H1R1.ofHasDerivAt_val, H1R1.ofHasDerivAt_deriv]
  have hu0 (k : ℕ) : (u₁ k).traceZero = 0 := by
    have hc : Continuous fun x : ℝ ↦ (((2 : ℝ) ^ k) ^ (1 / 2 : ℝ) : ℝ) •
        ((1 : ℂ) * ((χ (x / (2 : ℝ) ^ k) : ℝ) : ℂ)) := by
      have := hχ_cd.continuous; fun_prop
    dsimp only [u₁]; rw [H1R1.ofHasDerivAt_traceZero _ _ _ hc.continuousOn]
    simp [hχ_supp 0 (by simp)]
  have hu'0 (k : ℕ) : (u₂' k).traceZero = 0 := by
    have hc : Continuous fun x : ℝ ↦ (((2 : ℝ) ^ k) ^ (-(1 / 2 : ℝ)) : ℝ) •
        ((1 : ℂ) * ((χ' (x / (2 : ℝ) ^ k) : ℝ) : ℂ)) := by
      have := hχ'_cd.continuous; fun_prop
    dsimp only [u₂']; rw [H1R1.ofHasDerivAt_traceZero _ _ _ hc.continuousOn]
    simp [hχ'_supp 0 (by simp)]
  let U : ℕ → (tadpoleOp α L).domain :=
    fun k ↦ ⟨_, (weyl_mem_domain_and_apply α L (u₁ k) (u₂' k) (hu_rel k) (hu0 k) (hu'0 k) 0).1⟩
  have hU_norm (k : ℕ) : ‖(U k : EnergySpace L)‖ = C' := by
    refine (sq_eq_sq₀ (norm_nonneg _) hC'_pos.le).1 ?_
    have hn_sub (s : zeroMeanL2GraphSubmodule L) : ‖s‖ = ‖(s : L2Graph L)‖ := rfl
    dsimp only [U]
    rw [EnergySpace.norm_sq_eq, EnergySpace.first_mk, (HatH1Graph.derivLIE L).symm.norm_map,
      hn_sub, Submodule.coe_mk, EnergySpace.second_mk, L2Graph.norm_sq_eq, L2Graph.norm_sq_eq,
      L2Graph.edge1_mk, L2Graph.edge2_mk, toL2L_edge1', toL2L_edge2',
      H1Graph.edge1_mk, H1Graph.edge2_mk, map_zero, zero_smul, map_zero,
      norm_zero, zero_pow two_ne_zero, add_zero, add_zero, H1R1.derivL_apply]
    dsimp only [u₁]; rw [H1R1.ofHasDerivAt_deriv]
    rw [norm_sq_scale_Ioi (f := fun y : ℝ ↦ ((χ' y : ℝ) : ℂ))
      (pow_pos two_pos k : (0 : ℝ) < (2 : ℝ) ^ k) (-(1 / 2 : ℝ))
      (fun x ↦ by
        rw [one_mul, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)])]
    rw [show (2 : ℝ) * (-(1 / 2 : ℝ)) + 1 = 0 by norm_num, Real.rpow_zero, one_mul,
      Real.sq_sqrt hI'_nonneg, norm_zero, zero_pow two_ne_zero, add_zero]
  refine weyl_orthonormal_from_disjoint U
    (fun k h0 ↦ by
      have hn := congrArg (‖·‖) h0; rw [hU_norm k, norm_zero] at hn; exact hC'_pos.ne' hn)
    (fun k ↦ ?_) (fun k ↦ ?_) (fun k ↦ ?_) (fun k ↦ ?_) ?_
  · dsimp only [U]
    rw [EnergySpace.first_mk, derivLM_derivLIE_symm, L2Graph.edge1_mk, H1R1.derivL_apply]
    dsimp only [u₁]; rw [H1R1.ofHasDerivAt_deriv]
    filter_upwards [MemLp.coeFn_toLp (E := ℂ) (p := 2) _] with x hx hnx
    rw [hx]
    have hnt : x ∉ Ioo ((2 : ℝ) ^ k) (2 * (2 : ℝ) ^ k) := fun h ↦
      hnx ⟨h.1, h.2.trans_eq (by rw [pow_succ'])⟩
    have hnt2 : x / (2 : ℝ) ^ k ∉ Ioo (1 : ℝ) 2 := fun ⟨h1, h2⟩ ↦
      hnt ⟨by linarith [(lt_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ k)).1 h1],
        (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 ^ k)).1 h2⟩
    simp [hχ'_supp _ hnt2]
  · dsimp only [U]
    rw [EnergySpace.second_mk, toL2L_edge1', H1Graph.edge1_mk, zero_smul, map_zero]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (coe_edgeR1).ge
      (Lp.coeFn_zero ℂ 2 (volume.restrict (edgeR1 : Set ℝ)))] with x hx _
    exact hx
  · dsimp only [U]; rw [EnergySpace.first_mk, derivLM_derivLIE_symm, L2Graph.edge2_mk]
  · dsimp only [U]; rw [EnergySpace.second_mk, toL2L_edge2', H1Graph.edge2_mk, map_zero]
  · have heq : ∀ k : ℕ, ‖tadpoleOp α L (U k) - (0 : ℂ) • (U k : EnergySpace L)‖ /
        ‖(U k : EnergySpace L)‖ = (C'' / C') * (2⁻¹ : ℝ) ^ k := fun k ↦ by
      have hnum : ‖tadpoleOp α L (U k) - (0 : ℂ) • (U k : EnergySpace L)‖ =
          C'' * (2⁻¹ : ℝ) ^ k := by
        dsimp only [U]
        rw [(weyl_mem_domain_and_apply α L (u₁ k) (u₂' k) (hu_rel k) (hu0 k) (hu'0 k) 0).2]
        refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (by positivity))).1 ?_
        rw [EnergySpace.norm_sq_eq, EnergySpace.first_mk, EnergySpace.second_mk, norm_zero,
          zero_pow two_ne_zero, zero_add, L2Graph.norm_sq_eq, L2Graph.edge1_mk, L2Graph.edge2_mk]
        simp only [norm_zero, zero_pow two_ne_zero, add_zero, zero_smul, sub_zero]
        rw [H1R1.derivL_apply]
        dsimp only [u₂']; rw [H1R1.ofHasDerivAt_deriv]
        rw [norm_sq_scale_Ioi (f := fun y : ℝ ↦ ((χ'' y : ℝ) : ℂ))
          (pow_pos two_pos k : (0 : ℝ) < (2 : ℝ) ^ k) (-(3 / 2 : ℝ)) (fun x ↦ by
            rw [one_mul, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)])]
        rw [pow2_rpow_neg_sq k 1 (-(3 / 2 : ℝ)) (by norm_num), one_mul, mul_pow,
          Real.sq_sqrt hI''_nonneg, mul_comm I'']
      rw [hU_norm k, hnum]; ring
    simp_rw [heq]
    simpa using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num) (by norm_num))

private theorem hasDerivAt_cexp_mul (w : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (w * s)) (w * Complex.exp (w * t)) t :=
  ((Complex.hasDerivAt_exp (w * t)).comp t (Complex.ofRealCLM.hasDerivAt.const_mul w)).congr_deriv
    (by simp [mul_comm])

private theorem mem_weylSpectrum_nonzero (α L : ℝ) [Fact (0 < L)] {lam : ℝ} (hlam : lam ≠ 0) :
    ((lam : ℂ) * Complex.I) ∈ (tadpoleOp α L).weylSpectrum := by
  obtain ⟨χ, hχ_cd, hχ_supp, hχ_int⟩ := exists_smooth_bump_Ioo_1_2
  let χ' : ℝ → ℝ := deriv χ
  let χ'' : ℝ → ℝ := deriv χ'
  have hχ'_cd : ContDiff ℝ 1 χ' := (contDiff_succ_iff_deriv.1 hχ_cd).2.2
  have hχ'_supp : ∀ x ∉ Ioo (1 : ℝ) 2, χ' x = 0 := fun x hx ↦
    deriv_eq_zero_outside_Ioo (hχ_cd.differentiable (by simp)) hχ_supp hx
  have hχ''_supp : ∀ x ∉ Ioo (1 : ℝ) 2, χ'' x = 0 := fun x hx ↦
    deriv_eq_zero_outside_Ioo (hχ'_cd.differentiable one_ne_zero) hχ'_supp hx
  have hχ''_cont : Continuous χ'' := hχ'_cd.continuous_deriv le_rfl
  have hχ_c_int : ∫ x in Ioi (0 : ℝ), ‖((χ x : ℝ) : ℂ)‖ ^ 2 = 1 := by
    simpa [Complex.norm_real] using hχ_int
  let I' : ℝ := ∫ x in Ioi (0 : ℝ), ‖((χ' x : ℝ) : ℂ)‖ ^ 2
  let I'' : ℝ := ∫ x in Ioi (0 : ℝ), ‖((χ'' x : ℝ) : ℂ)‖ ^ 2
  let C' : ℝ := Real.sqrt I'
  let C'' : ℝ := Real.sqrt I''
  have hI'_nonneg : 0 ≤ I' := setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ sq_nonneg _
  have hI''_nonneg : 0 ≤ I'' := setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ sq_nonneg _
  let z : ℂ := (lam : ℂ) * Complex.I
  have hlam_pos : 0 < |lam| := abs_pos.2 hlam
  let e_fun (x : ℝ) : ℂ := Complex.exp (z * x)
  have he_cont : Continuous e_fun := by dsimp only [e_fun]; fun_prop
  have he_hd (x : ℝ) : HasDerivAt e_fun (z * e_fun x) x := hasDerivAt_cexp_mul z x
  have he_norm (x : ℝ) : ‖e_fun x‖ = 1 := by
    dsimp only [e_fun, z]; rw [mul_assoc, Complex.norm_exp]; simp [Complex.mul_re]
  let u₁ (k : ℕ) : H1R1 :=
    let j : ℝ := (2 : ℝ) ^ k
    have hj : 0 < j := by positivity
    let f0 (x : ℝ) : ℂ := (j ^ (-(1 / 2 : ℝ)) : ℝ) • (e_fun x * ((χ (x / j) : ℝ) : ℂ))
    let f1 (x : ℝ) : ℂ := z * f0 x +
      (j ^ (-(3 / 2 : ℝ)) : ℝ) • (e_fun x * ((χ' (x / j) : ℝ) : ℂ))
    have hm0 := memLp_scale_exp he_cont he_norm hχ_cd.continuous hχ_supp hj (-(1 / 2 : ℝ))
    have hm1b := memLp_scale_exp he_cont he_norm hχ'_cd.continuous hχ'_supp hj (-(3 / 2 : ℝ))
    have hm1 : MemLp f1 2 (volume.restrict (Ioi 0)) := (hm0.const_smul z).add hm1b
    H1R1.ofHasDerivAt (fun x _ ↦ by
      have hch := (((hχ_cd.differentiable (by simp) _).hasDerivAt).comp x
        ((hasDerivAt_id x).div_const j)).ofReal_comp
      refine (((he_hd x).mul hch).const_smul (j ^ (-(1 / 2 : ℝ)))).congr_deriv ?_
      have hpow : ((j ^ (-2⁻¹ : ℝ) : ℝ) : ℂ) * (j : ℂ)⁻¹ =
          ((j ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) := by
        rw [← one_div (2 : ℝ), ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Real.rpow_neg_one j,
          ← Real.rpow_add hj]
        norm_num
      dsimp only [f1, f0, χ']
      simp only [Function.comp_apply, id_eq, one_div, Complex.real_smul, Complex.ofReal_mul,
        Complex.ofReal_inv]
      linear_combination e_fun x * ((deriv χ (x / j) : ℝ) : ℂ) * hpow) hm0 hm1
  let u₂' (k : ℕ) : H1R1 :=
    let j : ℝ := (2 : ℝ) ^ k
    have hj : 0 < j := by positivity
    let f0 (x : ℝ) : ℂ := (j ^ (-(1 / 2 : ℝ)) : ℝ) • (e_fun x * ((χ (x / j) : ℝ) : ℂ))
    let g1 (x : ℝ) : ℂ := (j ^ (-(3 / 2 : ℝ)) : ℝ) • (e_fun x * ((χ' (x / j) : ℝ) : ℂ))
    let g2 (x : ℝ) : ℂ := (j ^ (-(5 / 2 : ℝ)) : ℝ) • (e_fun x * ((χ'' (x / j) : ℝ) : ℂ))
    let f1 (x : ℝ) : ℂ := z * f0 x + g1 x
    let f2 (x : ℝ) : ℂ := z ^ 2 * f0 x + (2 * z * g1 x + g2 x)
    have hm0 := memLp_scale_exp he_cont he_norm hχ_cd.continuous hχ_supp hj (-(1 / 2 : ℝ))
    have hmg1 := memLp_scale_exp he_cont he_norm hχ'_cd.continuous hχ'_supp hj (-(3 / 2 : ℝ))
    have hmg2 := memLp_scale_exp he_cont he_norm hχ''_cont hχ''_supp hj (-(5 / 2 : ℝ))
    have hm1 : MemLp f1 2 (volume.restrict (Ioi 0)) := (hm0.const_smul z).add hmg1
    have hm2 : MemLp f2 2 (volume.restrict (Ioi 0)) :=
      (hm0.const_smul (z ^ 2)).add ((hmg1.const_smul (2 * z)).add hmg2)
    H1R1.ofHasDerivAt (fun x _ ↦ by
      have hch := (((hχ_cd.differentiable (by simp) _).hasDerivAt).comp x
        ((hasDerivAt_id x).div_const j)).ofReal_comp
      have hd0 := ((he_hd x).mul hch).const_smul (j ^ (-(1 / 2 : ℝ)))
      have hch' := (((hχ'_cd.differentiable one_ne_zero _).hasDerivAt).comp x
        ((hasDerivAt_id x).div_const j)).ofReal_comp
      have hd1 := ((he_hd x).mul hch').const_smul (j ^ (-(3 / 2 : ℝ)))
      refine ((hd0.const_mul z).add hd1).congr_deriv ?_
      have hp1 : ((j ^ (-2⁻¹ : ℝ) : ℝ) : ℂ) * (j : ℂ)⁻¹ =
          ((j ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) := by
        rw [← one_div (2 : ℝ), ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Real.rpow_neg_one j,
          ← Real.rpow_add hj]
        norm_num
      have hp2 : ((j ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) * (j : ℂ)⁻¹ =
          ((j ^ (-(5 / 2 : ℝ)) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Real.rpow_neg_one j,
          ← Real.rpow_add hj]
        norm_num
      dsimp only [f2, f0, g1, g2, χ'', χ']
      simp only [Function.comp_apply, id_eq, one_div, Complex.real_smul, Complex.ofReal_mul,
        Complex.ofReal_inv]
      linear_combination z * e_fun x * ((deriv χ (x / j) : ℝ) : ℂ) * hp1 +
        e_fun x * ((deriv (deriv χ) (x / j) : ℝ) : ℂ) * hp2) hm1 hm2
  have hu_rel (k : ℕ) : H1R1.valL (u₂' k) = H1R1.derivL (u₁ k) := by
    dsimp only [u₂', u₁]
    rw [H1R1.valL_apply, H1R1.derivL_apply, H1R1.ofHasDerivAt_val, H1R1.ofHasDerivAt_deriv]
  have hu0 (k : ℕ) : (u₁ k).traceZero = 0 := by
    have hc : Continuous fun x : ℝ ↦ (((2 : ℝ) ^ k) ^ (-(1 / 2 : ℝ)) : ℝ) •
        (e_fun x * ((χ (x / (2 : ℝ) ^ k) : ℝ) : ℂ)) := by
      have := hχ_cd.continuous; fun_prop
    dsimp only [u₁]
    rw [H1R1.ofHasDerivAt_traceZero _ _ _ hc.continuousOn]
    simp [hχ_supp 0 (by simp)]
  have hu'0 (k : ℕ) : (u₂' k).traceZero = 0 := by
    have hc : Continuous fun x : ℝ ↦ z * (((2 : ℝ) ^ k) ^ (-(1 / 2 : ℝ)) : ℝ) •
        (e_fun x * ((χ (x / (2 : ℝ) ^ k) : ℝ) : ℂ)) +
        (((2 : ℝ) ^ k) ^ (-(3 / 2 : ℝ)) : ℝ) •
        (e_fun x * ((χ' (x / (2 : ℝ) ^ k) : ℝ) : ℂ)) := by
      have := hχ_cd.continuous; have := hχ'_cd.continuous; fun_prop
    dsimp only [u₂']
    rw [H1R1.ofHasDerivAt_traceZero _ _ _ hc.continuousOn]
    simp [hχ_supp 0 (by simp), hχ'_supp 0 (by simp)]
  let U : ℕ → (tadpoleOp α L).domain :=
    fun k ↦ ⟨_, (weyl_mem_domain_and_apply α L (u₁ k) (u₂' k) (hu_rel k) (hu0 k) (hu'0 k) z).1⟩
  have hU_ge (k : ℕ) : |lam| ≤ ‖(U k : EnergySpace L)‖ := by
    have hsec : |lam| = ‖(U k : EnergySpace L).second‖ := by
      dsimp only [U]
      rw [EnergySpace.second_mk]
      refine (sq_eq_sq₀ (abs_nonneg lam) (norm_nonneg _)).1 ?_
      rw [L2Graph.norm_sq_eq, toL2L_edge1', toL2L_edge2', H1Graph.edge1_mk,
        H1Graph.edge2_mk, map_zero, norm_zero, zero_pow two_ne_zero, add_zero,
        map_smul, norm_smul, H1R1.valL_apply, mul_pow, show ‖z‖ = |lam| by simp [z]]
      dsimp only [u₁]; rw [H1R1.ofHasDerivAt_val]
      rw [norm_sq_scale_Ioi (f := fun y : ℝ ↦ ((χ y : ℝ) : ℂ))
        (pow_pos two_pos k : (0 : ℝ) < (2 : ℝ) ^ k) (-(1 / 2 : ℝ))
        (fun x ↦ by
          rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
            norm_mul, he_norm, one_mul])]
      rw [show (2 : ℝ) * (-(1 / 2 : ℝ)) + 1 = 0 by norm_num, Real.rpow_zero, one_mul, hχ_c_int,
        mul_one, sq_abs]
    rw [hsec]
    have hle : ‖(U k : EnergySpace L).second‖ ^ 2 ≤ ‖(U k : EnergySpace L)‖ ^ 2 := by
      rw [EnergySpace.norm_sq_eq]; linarith [sq_nonneg (‖(U k : EnergySpace L).first‖)]
    exact le_of_sq_le_sq hle (norm_nonneg _)
  refine weyl_orthonormal_from_disjoint U
    (fun k h0 ↦ by have := hU_ge k; rw [h0, norm_zero] at this; linarith)
    (fun k ↦ ?_) (fun k ↦ ?_) (fun k ↦ ?_) (fun k ↦ ?_) ?_
  · dsimp only [U]
    rw [EnergySpace.first_mk, derivLM_derivLIE_symm, L2Graph.edge1_mk, H1R1.derivL_apply]
    dsimp only [u₁]; rw [H1R1.ofHasDerivAt_deriv]
    filter_upwards [MemLp.coeFn_toLp (E := ℂ) (p := 2) _] with x hx hnx
    rw [hx]
    have hnt : x ∉ Ioo ((2 : ℝ) ^ k) (2 * (2 : ℝ) ^ k) := fun h ↦
      hnx ⟨h.1, h.2.trans_eq (by rw [pow_succ'])⟩
    have hnt2 : x / (2 : ℝ) ^ k ∉ Ioo (1 : ℝ) 2 := fun ⟨h1, h2⟩ ↦
      hnt ⟨by linarith [(lt_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ k)).1 h1],
        (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 ^ k)).1 h2⟩
    simp [hχ_supp _ hnt2, hχ'_supp _ hnt2]
  · dsimp only [U]
    rw [EnergySpace.second_mk, toL2L_edge1', H1Graph.edge1_mk, map_smul, H1R1.valL_apply]
    dsimp only [u₁]; rw [H1R1.ofHasDerivAt_val]
    filter_upwards [Lp.coeFn_smul (E := ℂ) (p := 2) z _,
      MemLp.coeFn_toLp (E := ℂ) (p := 2) _] with x hxs hx hnx
    rw [hxs, Pi.smul_apply, hx]
    have hnt : x ∉ Ioo ((2 : ℝ) ^ k) (2 * (2 : ℝ) ^ k) := fun h ↦
      hnx ⟨h.1, h.2.trans_eq (by rw [pow_succ'])⟩
    have hnt2 : x / (2 : ℝ) ^ k ∉ Ioo (1 : ℝ) 2 := fun ⟨h1, h2⟩ ↦
      hnt ⟨by linarith [(lt_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ k)).1 h1],
        (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 ^ k)).1 h2⟩
    simp [hχ_supp _ hnt2]
  · dsimp only [U]; rw [EnergySpace.first_mk, derivLM_derivLIE_symm, L2Graph.edge2_mk]
  · dsimp only [U]; rw [EnergySpace.second_mk, toL2L_edge2', H1Graph.edge2_mk, map_zero]
  · have hbd (k : ℕ) : ‖tadpoleOp α L (U k) - z • (U k : EnergySpace L)‖ /
        ‖(U k : EnergySpace L)‖ ≤ (2 * |lam| * C' * (2⁻¹ : ℝ) ^ k +
          C'' * (2⁻¹ : ℝ) ^ (2 * k)) / |lam| := by
      have hnum : ‖tadpoleOp α L (U k) - z • (U k : EnergySpace L)‖ ≤
          2 * |lam| * C' * (2⁻¹ : ℝ) ^ k + C'' * (2⁻¹ : ℝ) ^ (2 * k) := by
        dsimp only [U]
        rw [(weyl_mem_domain_and_apply α L (u₁ k) (u₂' k) (hu_rel k) (hu0 k) (hu'0 k) z).2]
        have hnorm_eq : ‖EnergySpace.mk (0 : HatH1Graph L)
            (L2Graph.mk (H1R1.derivL (u₂' k) - z ^ 2 • H1R1.valL (u₁ k)) 0)‖ =
            ‖H1R1.derivL (u₂' k) - z ^ 2 • H1R1.valL (u₁ k)‖ := by
          refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
          rw [EnergySpace.norm_sq_eq, EnergySpace.first_mk, EnergySpace.second_mk, norm_zero,
            zero_pow two_ne_zero, zero_add, L2Graph.norm_sq_eq, L2Graph.edge1_mk, L2Graph.edge2_mk,
            norm_zero, zero_pow two_ne_zero, add_zero]
        rw [hnorm_eq]
        let j : ℝ := (2 : ℝ) ^ k
        have hj : 0 < j := by positivity
        have hm1 := memLp_scale_exp he_cont he_norm hχ'_cd.continuous hχ'_supp hj (-(3 / 2 : ℝ))
        have hm2 := memLp_scale_exp he_cont he_norm hχ''_cont hχ''_supp hj (-(5 / 2 : ℝ))
        have hsplit : H1R1.derivL (u₂' k) - z ^ 2 • H1R1.valL (u₁ k) =
            (2 * z) • hm1.toLp _ + hm2.toLp _ := by
          dsimp only [u₂', u₁]
          rw [H1R1.derivL_apply, H1R1.valL_apply, H1R1.ofHasDerivAt_deriv, H1R1.ofHasDerivAt_val]
          refine Lp.ext ?_
          filter_upwards [Lp.coeFn_sub (E := ℂ) (p := 2) _ _,
            Lp.coeFn_add (E := ℂ) (p := 2) _ _, Lp.coeFn_smul (E := ℂ) (p := 2) (z ^ 2) _,
            Lp.coeFn_smul (E := ℂ) (p := 2) (2 * z) _, MemLp.coeFn_toLp (E := ℂ) (p := 2) _,
            MemLp.coeFn_toLp (E := ℂ) (p := 2) _, hm1.coeFn_toLp, hm2.coeFn_toLp]
            with x hsub hadd hs1 hs2 ha hb hc hd
          rw [hsub, Pi.sub_apply, hadd, Pi.add_apply, hs1, Pi.smul_apply, hs2, Pi.smul_apply,
            ha, hb, hc, hd, smul_eq_mul, smul_eq_mul]; ring
        rw [hsplit]
        have h1 : ‖(2 * z) • hm1.toLp _‖ = 2 * |lam| * C' * (2⁻¹ : ℝ) ^ k := by
          rw [norm_smul, norm_mul, Complex.norm_ofNat, show ‖z‖ = |lam| by simp [z]]
          have hn1 : ‖hm1.toLp _‖ = C' * (2⁻¹ : ℝ) ^ k :=
            (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (by positivity))).1 <| by
              rw [norm_sq_scale_Ioi (f := fun y : ℝ ↦ ((χ' y : ℝ) : ℂ)) hj (-(3 / 2 : ℝ))
                (fun x ↦ by
                  rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hj.le _),
                    norm_mul, he_norm, one_mul])]
              rw [pow2_rpow_neg_sq k 1 (-(3 / 2 : ℝ)) (by norm_num), one_mul, mul_pow,
                Real.sq_sqrt hI'_nonneg, mul_comm I']
          rw [hn1]; ring
        have h2 : ‖hm2.toLp _‖ = C'' * (2⁻¹ : ℝ) ^ (2 * k) :=
          (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (by positivity))).1 <| by
            rw [norm_sq_scale_Ioi (f := fun y : ℝ ↦ ((χ'' y : ℝ) : ℂ)) hj (-(5 / 2 : ℝ))
              (fun x ↦ by
                rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hj.le _),
                  norm_mul, he_norm, one_mul])]
            rw [pow2_rpow_neg_sq k 2 (-(5 / 2 : ℝ)) (by norm_num), mul_pow,
              Real.sq_sqrt hI''_nonneg, mul_comm I'']
        exact (norm_add_le _ _).trans_eq (by rw [h1, h2])
      exact div_le_div₀ (by positivity) hnum hlam_pos (hU_ge k)
    refine squeeze_zero (fun k ↦ by positivity) hbd ?_
    have hlim1 : Tendsto (fun k : ℕ ↦ 2 * |lam| * C' * (2⁻¹ : ℝ) ^ k) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num) (by norm_num))
    have hlim2 : Tendsto (fun k : ℕ ↦ C'' * (2⁻¹ : ℝ) ^ (2 * k)) atTop (𝓝 0) := by
      have hp2 (k : ℕ) : ((2⁻¹ : ℝ) ^ (2 : ℕ)) ^ k = (2⁻¹ : ℝ) ^ (2 * k) := by rw [← pow_mul]
      simpa only [hp2, mul_zero] using (tendsto_const_nhds (x := C'')).mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ) ^ (2 : ℕ)) (by norm_num)
          (by norm_num))
    simpa using (hlim1.add hlim2).div_const |lam|

/-- **Theorem 3.5 (continuous/Weyl part)**: Every point $i\lambda \in i\mathbb{R}$ belongs to
$\sigma_{\mathrm{W}}(\mathcal{A}_\alpha)$ (via a compactly supported Weyl sequence on $R_1$ along
dyadic scales $j = 2^k$). -/
theorem mem_weylSpectrum_of_im_axis (α L : ℝ) [Fact (0 < L)] (lam : ℝ) :
    ((lam : ℂ) * Complex.I) ∈ (tadpoleOp α L).weylSpectrum := by
  by_cases hlam : lam = 0
  · subst hlam; simpa using mem_weylSpectrum_zero α L
  · exact mem_weylSpectrum_nonzero α L hlam

/-- The imaginary axis $i\mathbb{R}$ lies in $\sigma(\mathcal{A}_\alpha)$. -/
theorem imAxis_subset_spectrum (α L : ℝ) [Fact (0 < L)] (lam : ℝ) :
    ((lam : ℂ) * Complex.I) ∈ (tadpoleOp α L).spectrum :=
  (tadpoleOp α L).weylSpectrum_subset_spectrum (mem_weylSpectrum_of_im_axis α L lam)

end Papers.arxiv_2404_18295
