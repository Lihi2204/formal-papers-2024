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

public import PaperLib.Analysis.InnerProductSpace.ComplexGarding
public import Papers.arxiv_2404_18295.Operator
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.Lp.Norm

/-! # Adjoint Operator $\mathcal{A}_\alpha^*$ and Resolvent on $\mathbb{C}^+$
Sec. 3 of `arXiv:2404.18295v1` (`main.tex` L400–583):
- Proposition 3.2(3) (`\label{P0,U2adj}`): $\mathcal{A}_\alpha^* = -\mathcal{A}_{-\alpha}$ with
  $\mathcal{D}(\mathcal{A}_\alpha^*) = \mathcal{D}(\mathcal{A}_{-\alpha})$ and its quadratic form.
- Lemma 3.3 (`\label{P2,UI1,UI2,UI02}`): $\mathbb{G}_\alpha(z) : H^1(\mathcal{R}) \to
  H^{-1}(\mathcal{R})$ is bounded and boundedly invertible on $\mathbb{C}^+$, solving the
  Helmholtz/transmission problem and $(\mathcal{A}_\alpha - z) U = (f, g)$.
- Corollary 3.4 (`\label{Res,0000}`): $\mathbb{C}^+ \subset \rho(\mathcal{A}_\alpha)$ with
  $\|(\mathcal{A}_\alpha - z)^{-1}\| \le (\mathrm{Re}\, z)^{-1}$.
Standard Lean axioms. Source discrepancies: `main.tex` L488–490 prints $\omega_1(0)$ instead of
$\Omega_1(0)$ in the proof of Prop. 3.2(3); the theorem statement itself is exact. -/

public noncomputable section
namespace Papers.arxiv_2404_18295
open MeasureTheory Set Filter TopologicalSpace intervalIntegral TauCeti
open scoped InnerProductSpace Distributions Topology

/-! ### 1. Adjoint Operator $\mathcal{A}_\alpha^* = -\mathcal{A}_{-\alpha}$ (Prop. 3.2(3)) -/

private theorem h1r1_t0_zero' : (0 : H1R1).traceZero = 0 := by
  change DotH1R1.traceZero (H1R1.toDotH1 0) = 0; rw [map_zero, map_zero]
private theorem h1r2_t0_zero' (L : ℝ) : (0 : H1R2 L).traceZero = 0 := by
  change DotH1R2.traceZero L (H1R2.toDotH1 L 0) = 0; rw [map_zero, map_zero]
private theorem h1r2_tL_zero' (L : ℝ) : (0 : H1R2 L).traceL = 0 := by
  change DotH1R2.traceL L (H1R2.toDotH1 L 0) = 0; rw [map_zero, map_zero]
private theorem h1r1_t0_smul' (c : ℂ) (a : H1R1) : (c • a).traceZero = c * a.traceZero := by
  change DotH1R1.traceZero (H1R1.toDotH1 (c • a)) = _; rw [map_smul, map_smul]; rfl
private theorem h1r2_t0_sub' {L : ℝ} (a b : H1R2 L) :
    (a - b).traceZero = a.traceZero - b.traceZero := by
  change DotH1R2.traceZero L (H1R2.toDotH1 L (a - b)) = _; rw [map_sub, map_sub]; rfl
private theorem h1r2_tL_sub' {L : ℝ} (a b : H1R2 L) :
    (a - b).traceL = a.traceL - b.traceL := by
  change DotH1R2.traceL L (H1R2.toDotH1 L (a - b)) = _; rw [map_sub, map_sub]; rfl
private theorem h1r2_t0_smul' {L : ℝ} (c : ℂ) (a : H1R2 L) :
    (c • a).traceZero = c * a.traceZero := by
  change DotH1R2.traceZero L (H1R2.toDotH1 L (c • a)) = _; rw [map_smul, map_smul]; rfl
private theorem h1r2_tL_smul' {L : ℝ} (c : ℂ) (a : H1R2 L) :
    (c • a).traceL = c * a.traceL := by
  change DotH1R2.traceL L (H1R2.toDotH1 L (c • a)) = _; rw [map_smul, map_smul]; rfl

private theorem toL2L_edge1' {L : ℝ} (x : H1Graph L) :
    (H1Graph.toL2L L x).edge1 = H1R1.valL x.edge1 :=
  (H1Graph.toL2L_edge1 x).trans (H1R1.valL_apply x.edge1).symm
private theorem toL2L_edge2' {L : ℝ} (x : H1Graph L) :
    (H1Graph.toL2L L x).edge2 = H1R2.valL L x.edge2 :=
  (H1Graph.toL2L_edge2 x).trans (H1R2.valL_apply x.edge2).symm
private theorem derivL2L_edge1' {L : ℝ} (x : H1Graph L) :
    (H1Graph.derivL2L L x).edge1 = H1R1.derivL x.edge1 :=
  (H1Graph.derivL2L_edge1 x).trans (H1R1.derivL_apply x.edge1).symm
private theorem derivL2L_edge2' {L : ℝ} (x : H1Graph L) :
    (H1Graph.derivL2L L x).edge2 = H1R2.derivL L x.edge2 :=
  (H1Graph.derivL2L_edge2 x).trans (H1R2.derivL_apply x.edge2).symm

private theorem ibp_H1R1' (u v : H1R1) :
    ⟪H1R1.derivL u, H1R1.valL v⟫_ℂ + ⟪H1R1.valL u, H1R1.derivL v⟫_ℂ =
      -starRingEnd ℂ u.traceZero * v.traceZero := by
  rw [H1R1.derivL_apply, H1R1.valL_apply, H1R1.valL_apply, H1R1.derivL_apply]
  exact ibp_H1R1 u v

private theorem ibp_H1R2' {L : ℝ} (hL : 0 < L) (u v : H1R2 L) :
    ⟪H1R2.derivL L u, H1R2.valL L v⟫_ℂ + ⟪H1R2.valL L u, H1R2.derivL L v⟫_ℂ =
      starRingEnd ℂ u.traceL * v.traceL - starRingEnd ℂ u.traceZero * v.traceZero := by
  rw [H1R2.derivL_apply, H1R2.valL_apply, H1R2.valL_apply, H1R2.derivL_apply]
  exact ibp_H1R2 hL u v

private def mkOneR1 (u u' : L2R1) (h : HasWeakLineDerivOn volume edgeR1 u u' 1) : H1R1 :=
  EdgeHm.mkOne u u' h
private theorem mkOneR1_val {u u' : L2R1} {h : HasWeakLineDerivOn volume edgeR1 u u' 1} :
    H1R1.valL (mkOneR1 u u' h) = u :=
  (H1R1.valL_apply _).trans (EdgeHm.mkOne_val (Ω := edgeR1) (u := u) (u' := u') (h := h))
private theorem mkOneR1_deriv {u u' : L2R1} {h : HasWeakLineDerivOn volume edgeR1 u u' 1} :
    H1R1.derivL (mkOneR1 u u' h) = u' :=
  (H1R1.derivL_apply _).trans (EdgeHm.mkOne_deriv (Ω := edgeR1) (u := u) (u' := u') (h := h))

private def mkOneR2 {L : ℝ} (u u' : L2R2 L)
    (h : HasWeakLineDerivOn volume (edgeR2 L) u u' 1) : H1R2 L :=
  EdgeHm.mkOne u u' h
private theorem mkOneR2_val {L : ℝ} {u u' : L2R2 L}
    {h : HasWeakLineDerivOn volume (edgeR2 L) u u' 1} :
    H1R2.valL L (mkOneR2 u u' h) = u :=
  (H1R2.valL_apply _).trans (EdgeHm.mkOne_val (Ω := edgeR2 L) (u := u) (u' := u') (h := h))
private theorem mkOneR2_deriv {L : ℝ} {u u' : L2R2 L}
    {h : HasWeakLineDerivOn volume (edgeR2 L) u u' 1} :
    H1R2.derivL L (mkOneR2 u u' h) = u' :=
  (H1R2.derivL_apply _).trans (EdgeHm.mkOne_deriv (Ω := edgeR2 L) (u := u) (u' := u') (h := h))

private theorem tadpoleOp_neg_le_adjoint (α L : ℝ) [Fact (0 < L)] :
    -(tadpoleOp (-α) L) ≤ (tadpoleOp α L).adjoint := by
  have hL : 0 < L := Fact.out
  refine LinearPMap.IsFormalAdjoint.le_adjoint dense_tadpoleOpDomain ?_
  rintro ⟨U, hU⟩ ⟨F, hF⟩
  obtain ⟨vH, u1', u2', hv, hu1, hu2, hTU, hAU⟩ := tadpoleOp_exists ⟨U, hU⟩
  obtain ⟨gH, f1', f2', hg, hf1, hf2, hTF, hAF⟩ := tadpoleOp_exists ⟨F, hF⟩
  have hv1 : H1R1.valL u1' = (HatH1Graph.derivLM L U.first).edge1 :=
    (H1R1.valL_apply _).trans hu1
  have hv2 : H1R2.valL L u2' = (HatH1Graph.derivLM L U.first).edge2 :=
    (H1R2.valL_apply _).trans hu2
  have hf1' : H1R1.valL f1' = (HatH1Graph.derivLM L F.first).edge1 :=
    (H1R1.valL_apply _).trans hf1
  have hf2' : H1R2.valL L f2' = (HatH1Graph.derivLM L F.first).edge2 :=
    (H1R2.valL_apply _).trans hf2
  have ha1 := ibp_H1R1' u1' gH.edge1
  have hb1 := ibp_H1R1' vH.edge1 f1'
  rw [← gH.trace_eq_edge1_traceZero] at ha1
  rw [← vH.trace_eq_edge1_traceZero] at hb1
  have ha2 := ibp_H1R2' hL u2' gH.edge2
  have hb2 := ibp_H1R2' hL vH.edge2 f2'
  rw [← gH.trace_eq_edge2_traceL, ← gH.trace_eq_edge2_traceZero] at ha2
  rw [← vH.trace_eq_edge2_traceL, ← vH.trace_eq_edge2_traceZero] at hb2
  have hTUc : starRingEnd ℂ (u1'.traceZero + u2'.traceZero - u2'.traceL) =
      (α : ℂ) * starRingEnd ℂ vH.trace := by
    rw [transmissionCond_iff.1 hTU, map_mul, Complex.conj_ofReal]
  have hTF' : f1'.traceZero + f2'.traceZero - f2'.traceL = -(α : ℂ) * gH.trace := by
    rw [transmissionCond_iff] at hTF; push_cast at hTF; linear_combination hTF
  have hlhs : ⟪tadpoleOp α L ⟨U, hU⟩, F⟫_ℂ =
      ⟪H1R1.derivL vH.edge1, H1R1.valL f1'⟫_ℂ +
        ⟪H1R2.derivL L vH.edge2, H1R2.valL L f2'⟫_ℂ +
        (⟪H1R1.derivL u1', H1R1.valL gH.edge1⟫_ℂ +
          ⟪H1R2.derivL L u2', H1R2.valL L gH.edge2⟫_ℂ) := by
    rw [hAU, EnergySpace.inner_eq, EnergySpace.first_mk, EnergySpace.second_mk,
      HatH1Graph.inner_eq, H1Graph.derivLM_toHatH1, L2Graph.inner_eq, L2Graph.inner_eq,
      L2Graph.edge1_mk, L2Graph.edge2_mk, derivL2L_edge1', derivL2L_edge2', ← hf1', ← hf2',
      ← hg, toL2L_edge1', toL2L_edge2']
  have hrhs : ⟪U, (-(tadpoleOp (-α) L)) ⟨F, hF⟩⟫_ℂ =
      -(⟪H1R1.valL u1', H1R1.derivL gH.edge1⟫_ℂ +
          ⟪H1R2.valL L u2', H1R2.derivL L gH.edge2⟫_ℂ +
        (⟪H1R1.valL vH.edge1, H1R1.derivL f1'⟫_ℂ +
          ⟪H1R2.valL L vH.edge2, H1R2.derivL L f2'⟫_ℂ)) := by
    change ⟪U, -(tadpoleOp (-α) L ⟨F, hF⟩)⟫_ℂ = _
    rw [inner_neg_right, hAF, EnergySpace.inner_eq, EnergySpace.first_mk, EnergySpace.second_mk,
      HatH1Graph.inner_eq, H1Graph.derivLM_toHatH1, L2Graph.inner_eq, L2Graph.inner_eq,
      L2Graph.edge1_mk, L2Graph.edge2_mk, derivL2L_edge1', derivL2L_edge2', ← hv1, ← hv2,
      ← hv, toL2L_edge1', toL2L_edge2']
  rw [hlhs, hrhs]
  have hbd1 : starRingEnd ℂ (u1'.traceZero + u2'.traceZero - u2'.traceL) =
      starRingEnd ℂ u1'.traceZero + starRingEnd ℂ u2'.traceZero - starRingEnd ℂ u2'.traceL := by
    rw [map_sub, map_add]
  linear_combination ha1 + hb1 + ha2 + hb2 + gH.trace * hbd1 - gH.trace * hTUc -
    starRingEnd ℂ vH.trace * hTF'

private theorem testFun_inner_R1_deriv (φ : 𝓓(edgeR1, ℝ)) (w : L2R1) :
    ⟪H1R1.derivL (testH1R1 φ), w⟫_ℂ =
      ∫ x : ℝ, lineDeriv ℝ (φ : ℝ → ℝ) x 1 • (w : ℝ → ℂ) x := by
  have hi : ⟪H1R1.derivL (testH1R1 φ), w⟫_ℂ =
      ∫ x in Ioi (0 : ℝ), ⟪(H1R1.derivL (testH1R1 φ) : ℝ → ℂ) x, (w : ℝ → ℂ) x⟫_ℂ :=
    L2.inner_def _ _
  rw [hi, ← TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul φ (1 : ℝ), coe_edgeR1]
  refine setIntegral_congr_ae isOpen_Ioi.measurableSet ?_
  have hae : ((H1R1.derivL (testH1R1 φ) : L2R1) : ℝ → ℂ) =ᵐ[volume.restrict (Ioi 0)]
      fun x ↦ ((deriv (φ : ℝ → ℝ) x : ℝ) : ℂ) := by
    rw [H1R1.derivL_apply]; exact testH1R1_coeFn_deriv φ
  filter_upwards [(ae_restrict_iff' isOpen_Ioi.measurableSet).1 hae] with x hx hmem
  have hx' := hx hmem
  have hld : lineDeriv ℝ (φ : ℝ → ℝ) x 1 = deriv (φ : ℝ → ℝ) x := by simp
  simp only [hx', RCLike.inner_apply, Complex.conj_ofReal, Complex.real_smul, hld]; ring

private theorem testFun_inner_R1_val (φ : 𝓓(edgeR1, ℝ)) (w : L2R1) :
    ⟪H1R1.valL (testH1R1 φ), w⟫_ℂ = ∫ x : ℝ, (φ : ℝ → ℝ) x • (w : ℝ → ℂ) x := by
  have hi : ⟪H1R1.valL (testH1R1 φ), w⟫_ℂ =
      ∫ x in Ioi (0 : ℝ), ⟪(H1R1.valL (testH1R1 φ) : ℝ → ℂ) x, (w : ℝ → ℂ) x⟫_ℂ :=
    L2.inner_def _ _
  rw [hi, ← TauCeti.setIntegral_smul_eq_integral_smul (w := (w : ℝ → ℂ)) φ, coe_edgeR1]
  refine setIntegral_congr_ae isOpen_Ioi.measurableSet ?_
  have hae : ((H1R1.valL (testH1R1 φ) : L2R1) : ℝ → ℂ) =ᵐ[volume.restrict (Ioi 0)]
      fun x ↦ (φ x : ℂ) := by
    rw [H1R1.valL_apply]; exact testH1R1_coeFn_val φ
  filter_upwards [(ae_restrict_iff' isOpen_Ioi.measurableSet).1 hae] with x hx hmem
  have hx' := hx hmem
  simp only [hx', RCLike.inner_apply, Complex.conj_ofReal, Complex.real_smul]; ring

private theorem testFun_inner_R2_deriv {L : ℝ} (hL : 0 < L) (φ : 𝓓(edgeR2 L, ℝ)) (w : L2R2 L) :
    ⟪H1R2.derivL L (testH1R2 hL φ), w⟫_ℂ =
      ∫ x : ℝ, lineDeriv ℝ (φ : ℝ → ℝ) x 1 • (w : ℝ → ℂ) x := by
  have hi : ⟪H1R2.derivL L (testH1R2 hL φ), w⟫_ℂ =
      ∫ x in Ioo 0 L, ⟪(H1R2.derivL L (testH1R2 hL φ) : ℝ → ℂ) x, (w : ℝ → ℂ) x⟫_ℂ :=
    L2.inner_def _ _
  rw [hi, ← TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul φ (1 : ℝ), coe_edgeR2 L]
  refine setIntegral_congr_ae isOpen_Ioo.measurableSet ?_
  have hae : ((H1R2.derivL L (testH1R2 hL φ) : L2R2 L) : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 L)]
      fun x ↦ ((deriv (φ : ℝ → ℝ) x : ℝ) : ℂ) := by
    rw [H1R2.derivL_apply]; exact testH1R2_coeFn_deriv hL φ
  filter_upwards [(ae_restrict_iff' isOpen_Ioo.measurableSet).1 hae] with x hx hmem
  have hx' := hx hmem
  have hld : lineDeriv ℝ (φ : ℝ → ℝ) x 1 = deriv (φ : ℝ → ℝ) x := by simp
  simp only [hx', RCLike.inner_apply, Complex.conj_ofReal, Complex.real_smul, hld]; ring

private theorem testFun_inner_R2_val {L : ℝ} (hL : 0 < L) (φ : 𝓓(edgeR2 L, ℝ)) (w : L2R2 L) :
    ⟪H1R2.valL L (testH1R2 hL φ), w⟫_ℂ = ∫ x : ℝ, (φ : ℝ → ℝ) x • (w : ℝ → ℂ) x := by
  have hi : ⟪H1R2.valL L (testH1R2 hL φ), w⟫_ℂ =
      ∫ x in Ioo 0 L, ⟪(H1R2.valL L (testH1R2 hL φ) : ℝ → ℂ) x, (w : ℝ → ℂ) x⟫_ℂ :=
    L2.inner_def _ _
  rw [hi, ← TauCeti.setIntegral_smul_eq_integral_smul (w := (w : ℝ → ℂ)) φ, coe_edgeR2 L]
  refine setIntegral_congr_ae isOpen_Ioo.measurableSet ?_
  have hae : ((H1R2.valL L (testH1R2 hL φ) : L2R2 L) : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 L)]
      fun x ↦ (φ x : ℂ) := by
    rw [H1R2.valL_apply]; exact testH1R2_coeFn_val hL φ
  filter_upwards [(ae_restrict_iff' isOpen_Ioo.measurableSet).1 hae] with x hx hmem
  have hx' := hx hmem
  simp only [hx', RCLike.inner_apply, Complex.conj_ofReal, Complex.real_smul]; ring

private theorem locallyIntegrableOn_lp {S : Set ℝ} (Ω : Opens ℝ) (hΩ : (Ω : Set ℝ) ⊆ S)
    (w : Lp ℂ 2 (volume.restrict S)) : LocallyIntegrableOn (w : ℝ → ℂ) Ω volume := by
  rw [locallyIntegrableOn_iff Ω.isOpen.isLocallyClosed]
  intro K hK hKc
  have : Fact (volume K < ⊤) := ⟨hKc.measure_lt_top⟩
  exact ((Lp.memLp w).mono_measure (Measure.restrict_mono (hK.trans hΩ) le_rfl)).integrable
    one_le_two

private theorem hasWeakLineDerivOn_of_testFun_R1 {u u' : L2R1}
    (h : ∀ φ : 𝓓(edgeR1, ℝ),
      ⟪H1R1.derivL (testH1R1 φ), u⟫_ℂ = ⟪H1R1.valL (testH1R1 φ), -u'⟫_ℂ) :
    HasWeakLineDerivOn volume edgeR1 (u : ℝ → ℂ) (u' : ℝ → ℂ) 1 := by
  rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
  refine ⟨inferInstance, locallyIntegrableOn_lp edgeR1 coe_edgeR1.ge u,
    locallyIntegrableOn_lp edgeR1 coe_edgeR1.ge u', fun φ ↦ ?_⟩
  have h1 := h φ
  rw [testFun_inner_R1_deriv, testFun_inner_R1_val,
    ← TauCeti.setIntegral_smul_eq_integral_smul (w := ((-u' : L2R1) : ℝ → ℂ)) φ] at h1
  rw [← TauCeti.setIntegral_smul_eq_integral_smul (w := (u' : ℝ → ℂ)) φ, coe_edgeR1]
  have hneg : -∫ x in (edgeR1 : Set ℝ), (φ : ℝ → ℝ) x • (u' : ℝ → ℂ) x =
      ∫ x in (edgeR1 : Set ℝ), (φ : ℝ → ℝ) x • ((-u' : L2R1) : ℝ → ℂ) x := by
    rw [← MeasureTheory.integral_neg]
    exact setIntegral_congr_ae edgeR1.isOpen.measurableSet
      (((ae_restrict_iff' edgeR1.isOpen.measurableSet).1
        (ae_restrict_of_ae_restrict_of_subset coe_edgeR1.ge (Lp.coeFn_neg u'))).mono
        fun _ hx hmem ↦ by rw [hx hmem, Pi.neg_apply, smul_neg])
  rw [coe_edgeR1] at hneg
  exact h1.trans hneg.symm

private theorem hasWeakLineDerivOn_of_testFun_R2 {L : ℝ} (hL : 0 < L) {u u' : L2R2 L}
    (h : ∀ φ : 𝓓(edgeR2 L, ℝ),
      ⟪H1R2.derivL L (testH1R2 hL φ), u⟫_ℂ = ⟪H1R2.valL L (testH1R2 hL φ), -u'⟫_ℂ) :
    HasWeakLineDerivOn volume (edgeR2 L) (u : ℝ → ℂ) (u' : ℝ → ℂ) 1 := by
  rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
  refine ⟨inferInstance, locallyIntegrableOn_lp (edgeR2 L) (coe_edgeR2 L).ge u,
    locallyIntegrableOn_lp (edgeR2 L) (coe_edgeR2 L).ge u', fun φ ↦ ?_⟩
  have h1 := h φ
  rw [testFun_inner_R2_deriv, testFun_inner_R2_val,
    ← TauCeti.setIntegral_smul_eq_integral_smul (w := ((-u' : L2R2 L) : ℝ → ℂ)) φ] at h1
  rw [← TauCeti.setIntegral_smul_eq_integral_smul (w := (u' : ℝ → ℂ)) φ, coe_edgeR2 L]
  have hneg : -∫ x in (edgeR2 L : Set ℝ), (φ : ℝ → ℝ) x • (u' : ℝ → ℂ) x =
      ∫ x in (edgeR2 L : Set ℝ), (φ : ℝ → ℝ) x • ((-u' : L2R2 L) : ℝ → ℂ) x := by
    rw [← MeasureTheory.integral_neg]
    exact setIntegral_congr_ae (edgeR2 L).isOpen.measurableSet
      (((ae_restrict_iff' (edgeR2 L).isOpen.measurableSet).1
        (ae_restrict_of_ae_restrict_of_subset (coe_edgeR2 L).ge (Lp.coeFn_neg u'))).mono
        fun _ hx hmem ↦ by rw [hx hmem, Pi.neg_apply, smul_neg])
  rw [coe_edgeR2 L] at hneg
  exact h1.trans hneg.symm

private theorem mk_domain_u_only {α L : ℝ} [Fact (0 < L)] (u1' : H1R1) (u2' : H1R2 L)
    (hInt : ∫ t in (0 : ℝ)..L, H1R2.valL L u2' t = 0)
    (hT : u1'.traceZero + u2'.traceZero - u2'.traceL = 0) :
    let hL : 0 < L := Fact.out
    let gU : zeroMeanL2GraphSubmodule L :=
      ⟨L2Graph.mk (H1R1.valL u1') (H1R2.valL L u2'),
        (mem_zeroMeanL2GraphSubmodule_iff hL).2 (by rw [L2Graph.edge2_mk]; exact hInt)⟩
    let u := (HatH1Graph.derivLIE L).symm gU
    let U : EnergySpace L := EnergySpace.mk u 0
    ∃ hU : U ∈ (tadpoleOp α L).domain,
      tadpoleOp α L ⟨U, hU⟩ =
        EnergySpace.mk 0 (L2Graph.mk (H1R1.derivL u1') (H1R2.derivL L u2')) := by
  intro hL gU u U
  have hu_deriv : HatH1Graph.derivLM L u = gU.1 :=
    (HatH1Graph.derivLIE_apply L u).symm.trans
      (congrArg Subtype.val ((HatH1Graph.derivLIE L).apply_symm_apply gU))
  have hTrans : TransmissionCond α u1' u2' (0 : H1Graph L) := by
    rw [transmissionCond_iff, H1Graph.trace_zero, mul_zero]; exact hT
  have hU : U ∈ (tadpoleOp α L).domain := by
    rw [mem_tadpoleOp_domain_iff]
    exact ⟨0, u1', u2', map_zero _,
      by rw [EnergySpace.first_mk, hu_deriv, L2Graph.edge1_mk, H1R1.valL_apply],
      by rw [EnergySpace.first_mk, hu_deriv, L2Graph.edge2_mk, H1R2.valL_apply], hTrans⟩
  refine ⟨hU, ?_⟩
  rw [tadpoleOp_apply_eq hU (map_zero _)
    (by rw [EnergySpace.first_mk, hu_deriv, L2Graph.edge1_mk, H1R1.valL_apply])
    (by rw [EnergySpace.first_mk, hu_deriv, L2Graph.edge2_mk, H1R2.valL_apply]), map_zero]

private theorem memLp_const_R2 (L : ℝ) :
    MemLp (fun _ : ℝ ↦ (1 : ℂ)) 2 (volume.restrict (Ioo 0 L)) :=
  have : Fact (volume (Ioo (0 : ℝ) L) < ⊤) := ⟨by simp⟩
  memLp_const 1

private theorem intervalIntegral_testH1R2 {L : ℝ} (hL : 0 < L) (φ : 𝓓(edgeR2 L, ℝ)) :
    ∫ t in (0 : ℝ)..L, H1R2.valL L (testH1R2 hL φ) t = ∫ t in (0 : ℝ)..L, (φ t : ℂ) := by
  rw [intervalIntegral.integral_of_le hL.le, intervalIntegral.integral_of_le hL.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  have hae : ((H1R2.valL L (testH1R2 hL φ) : L2R2 L) : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 L)]
      fun x ↦ (φ x : ℂ) := by
    rw [H1R2.valL_apply]; exact testH1R2_coeFn_val hL φ
  exact setIntegral_congr_ae measurableSet_Ioo ((ae_restrict_iff' measurableSet_Ioo).1 hae)

private theorem intervalIntegral_testFun_ofReal {L : ℝ} (_hL : 0 < L) (φ : 𝓓(edgeR2 L, ℝ)) :
    ∫ t in (0 : ℝ)..L, (φ t : ℂ) = ((∫ t in (0 : ℝ)..L, (φ t : ℝ) : ℝ) : ℂ) :=
  Complex.ofRealCLM.intervalIntegral_comp_comm (φ.continuous.intervalIntegrable (μ := volume) 0 L)

private theorem adjoint_mem_neg_domain_and_eq {α L : ℝ} [Fact (0 < L)]
    (G : EnergySpace L) (hG : G ∈ (tadpoleOp α L).adjoint.domain) :
    ∃ hGn : G ∈ (tadpoleOp (-α) L).domain,
      (tadpoleOp α L).adjoint ⟨G, hG⟩ = -(tadpoleOp (-α) L ⟨G, hGn⟩) := by
  have hL : 0 < L := Fact.out
  let F : EnergySpace L := (tadpoleOp α L).adjoint ⟨G, hG⟩
  let ω := G.first
  let Ω := G.second
  let f := F.first
  let g := F.second
  let f1' := (HatH1Graph.derivLM L f).edge1
  let f2' := (HatH1Graph.derivLM L f).edge2
  have htest : ∀ U : (tadpoleOp α L).domain,
      ⟪tadpoleOp α L U, G⟫_ℂ = ⟪(U : EnergySpace L), F⟫_ℂ := fun U ↦ by
    simpa only [inner_conj_symm] using (congrArg (starRingEnd ℂ)
      (LinearPMap.adjoint_isFormalAdjoint dense_tadpoleOpDomain ⟨G, hG⟩ U)).symm
  have hwd_ω1 : HasWeakLineDerivOn volume edgeR1
      (((HatH1Graph.derivLM L ω).edge1 : L2R1) : ℝ → ℂ) ((-g.edge1 : L2R1) : ℝ → ℂ) 1 := by
    refine hasWeakLineDerivOn_of_testFun_R1 fun φ ↦ ?_
    let v1 := testH1R1 φ
    let vH := H1Graph.mk v1 0 ((testH1R1_traceZero φ).trans (h1r2_t0_zero' L).symm)
      ((testH1R1_traceZero φ).trans (h1r2_tL_zero' L).symm)
    have hU : EnergySpace.mk 0 (H1Graph.toL2L L vH) ∈ (tadpoleOp α L).domain := by
      rw [mem_tadpoleOp_domain_iff]
      refine ⟨vH, 0, 0, rfl, by simp; rfl, by simp; rfl, ?_⟩
      rw [transmissionCond_iff, h1r1_t0_zero', h1r2_t0_zero', h1r2_tL_zero', H1Graph.trace_mk,
        testH1R1_traceZero]; ring
    have hA := tadpoleOp_apply_eq hU (vH := vH) (u1' := 0) (u2' := 0) rfl (by simp; rfl)
      (by simp; rfl)
    have ht := htest ⟨EnergySpace.mk 0 (H1Graph.toL2L L vH), hU⟩
    rw [hA] at ht
    dsimp only [vH, v1] at ht
    simp only [EnergySpace.inner_eq, EnergySpace.first_mk, EnergySpace.second_mk,
      HatH1Graph.inner_eq, H1Graph.derivLM_toHatH1, L2Graph.inner_eq, L2Graph.edge1_mk,
      L2Graph.edge2_mk, map_zero, derivL2L_edge1', derivL2L_edge2', toL2L_edge1', toL2L_edge2',
      H1Graph.edge1_mk, H1Graph.edge2_mk, inner_zero_left, add_zero, zero_add] at ht
    change _ = ⟪H1R1.valL (testH1R1 φ), -(-g.edge1)⟫_ℂ
    rw [neg_neg]; exact ht
  have hwd_ω2 : HasWeakLineDerivOn volume (edgeR2 L)
      (((HatH1Graph.derivLM L ω).edge2 : L2R2 L) : ℝ → ℂ) ((-g.edge2 : L2R2 L) : ℝ → ℂ) 1 := by
    refine hasWeakLineDerivOn_of_testFun_R2 hL fun φ ↦ ?_
    let v2 := testH1R2 hL φ
    let vH := H1Graph.mk 0 v2 (h1r1_t0_zero'.trans (testH1R2_traceZero hL φ).symm)
      (h1r1_t0_zero'.trans (testH1R2_traceL hL φ).symm)
    have hU : EnergySpace.mk 0 (H1Graph.toL2L L vH) ∈ (tadpoleOp α L).domain := by
      rw [mem_tadpoleOp_domain_iff]
      refine ⟨vH, 0, 0, rfl, by simp; rfl, by simp; rfl, ?_⟩
      rw [transmissionCond_iff, h1r1_t0_zero', h1r2_t0_zero', h1r2_tL_zero', H1Graph.trace_mk,
        h1r1_t0_zero']; ring
    have hA := tadpoleOp_apply_eq hU (vH := vH) (u1' := 0) (u2' := 0) rfl (by simp; rfl)
      (by simp; rfl)
    have ht := htest ⟨EnergySpace.mk 0 (H1Graph.toL2L L vH), hU⟩
    rw [hA] at ht
    dsimp only [vH, v2] at ht
    simp only [EnergySpace.inner_eq, EnergySpace.first_mk, EnergySpace.second_mk,
      HatH1Graph.inner_eq, H1Graph.derivLM_toHatH1, L2Graph.inner_eq, L2Graph.edge1_mk,
      L2Graph.edge2_mk, map_zero, derivL2L_edge1', derivL2L_edge2', toL2L_edge1', toL2L_edge2',
      H1Graph.edge1_mk, H1Graph.edge2_mk, inner_zero_left, add_zero, zero_add] at ht
    change _ = ⟪H1R2.valL L (testH1R2 hL φ), -(-g.edge2)⟫_ℂ
    rw [neg_neg]; exact ht
  let ω1' : H1R1 := mkOneR1 (HatH1Graph.derivLM L ω).edge1 (-g.edge1) hwd_ω1
  let ω2' : H1R2 L := mkOneR2 (HatH1Graph.derivLM L ω).edge2 (-g.edge2) hwd_ω2
  have hω1'_valL : H1R1.valL ω1' = (HatH1Graph.derivLM L ω).edge1 := mkOneR1_val
  have hω2'_valL : H1R2.valL L ω2' = (HatH1Graph.derivLM L ω).edge2 := mkOneR2_val
  have hω1'_val : ω1'.val = (HatH1Graph.derivLM L ω).edge1 :=
    (H1R1.valL_apply _).symm.trans hω1'_valL
  have hω2'_val : ω2'.val = (HatH1Graph.derivLM L ω).edge2 :=
    (H1R2.valL_apply _).symm.trans hω2'_valL
  have hω1'_derivL : H1R1.derivL ω1' = -g.edge1 := mkOneR1_deriv
  have hω2'_derivL : H1R2.derivL L ω2' = -g.edge2 := mkOneR2_deriv
  have hwd_Ω1 : HasWeakLineDerivOn volume edgeR1 (Ω.edge1 : ℝ → ℂ)
      ((-f1' : L2R1) : ℝ → ℂ) 1 := by
    refine hasWeakLineDerivOn_of_testFun_R1 fun φ ↦ ?_
    obtain ⟨hU, hA⟩ := mk_domain_u_only (α := α) (testH1R1 φ) (0 : H1R2 L) (by
      rw [map_zero, intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo]
      exact (MeasureTheory.integral_congr_ae
        (ae_restrict_of_ae_restrict_of_subset (coe_edgeR2 L).ge
          (Lp.coeFn_zero ℂ 2 _))).trans (integral_zero _ _))
      (by rw [testH1R1_traceZero, h1r2_t0_zero', h1r2_tL_zero']; ring)
    have ht := htest ⟨_, hU⟩
    rw [hA] at ht
    simp only [EnergySpace.inner_eq, EnergySpace.first_mk, EnergySpace.second_mk,
      L2Graph.inner_eq, L2Graph.edge1_mk, L2Graph.edge2_mk, map_zero, inner_zero_left,
      add_zero, zero_add, HatH1Graph.inner_eq,
      (HatH1Graph.derivLIE_apply L _).symm.trans
        (congrArg Subtype.val ((HatH1Graph.derivLIE L).apply_symm_apply _))] at ht
    rw [ht, neg_neg]
  let Ω1 : H1R1 := mkOneR1 Ω.edge1 (-f1') hwd_Ω1
  obtain ⟨η₀, hη₀⟩ := exists_bump_testFun_R2 hL
  let h0 : H1R2 L := testH1R2 hL η₀
  have hh0_int : ∫ t in (0 : ℝ)..L, H1R2.valL L h0 t = 1 :=
    (intervalIntegral_testH1R2 hL η₀).trans hη₀
  let C : ℂ := ⟪H1R2.derivL L h0, Ω.edge2⟫_ℂ - ⟪H1R2.valL L h0, f2'⟫_ℂ
  let constOneR2 : L2R2 L := (memLp_const_R2 L).toLp (fun _ ↦ (1 : ℂ))
  have hwd_Ω2C : HasWeakLineDerivOn volume (edgeR2 L) (Ω.edge2 : ℝ → ℂ)
      ((-f2' - C • constOneR2 : L2R2 L) : ℝ → ℂ) 1 := by
    refine hasWeakLineDerivOn_of_testFun_R2 hL fun φ ↦ ?_
    let c : ℝ := ∫ t in (0 : ℝ)..L, (φ t : ℝ)
    let u2' : H1R2 L := testH1R2 hL φ - (c : ℂ) • h0
    have hInt_u2 : ∫ t in (0 : ℝ)..L, H1R2.valL L u2' t = 0 := by
      have hi1 := (Lp.memLp (H1R2.valL L (testH1R2 hL φ))).integrableOn_of_subset
        one_le_two Subset.rfl (by simp)
      have hi2 := (Lp.memLp ((c : ℂ) • H1R2.valL L h0)).integrableOn_of_subset
        one_le_two Subset.rfl (by simp)
      rw [show u2' = testH1R2 hL φ - (c : ℂ) • h0 from rfl, map_sub, map_smul,
        intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo]
      calc
        ∫ t in Ioo 0 L, (H1R2.valL L (testH1R2 hL φ) - (c : ℂ) • H1R2.valL L h0) t
            = ∫ t in Ioo 0 L, H1R2.valL L (testH1R2 hL φ) t - ((c : ℂ) • H1R2.valL L h0) t :=
              setIntegral_congr_ae measurableSet_Ioo ((ae_restrict_iff' measurableSet_Ioo).1
                (Lp.coeFn_sub _ _))
        _ = (∫ t in Ioo 0 L, H1R2.valL L (testH1R2 hL φ) t) -
              (c : ℂ) * ∫ t in Ioo 0 L, H1R2.valL L h0 t := by
            rw [integral_sub hi1 hi2, ← smul_eq_mul, ← MeasureTheory.integral_smul]
            congr 1; exact setIntegral_congr_ae measurableSet_Ioo
              ((ae_restrict_iff' measurableSet_Ioo).1 (Lp.coeFn_smul (c : ℂ) _))
        _ = (c : ℂ) - (c : ℂ) * 1 := by
            rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hL.le,
              ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hL.le,
              intervalIntegral_testH1R2 hL φ, intervalIntegral_testFun_ofReal hL φ, hh0_int]
        _ = 0 := by ring
    have hT_u2 : (0 : H1R1).traceZero + u2'.traceZero - u2'.traceL = 0 := by
      rw [h1r1_t0_zero', show u2' = testH1R2 hL φ - (c : ℂ) • h0 from rfl,
        h1r2_t0_sub', h1r2_tL_sub', h1r2_t0_smul', h1r2_tL_smul',
        testH1R2_traceZero, testH1R2_traceZero, testH1R2_traceL, testH1R2_traceL]; ring
    obtain ⟨hU, hA⟩ := mk_domain_u_only (α := α) 0 u2' hInt_u2 hT_u2
    have ht := htest ⟨_, hU⟩
    rw [hA] at ht
    simp only [EnergySpace.inner_eq, EnergySpace.first_mk, EnergySpace.second_mk,
      L2Graph.inner_eq, L2Graph.edge1_mk, L2Graph.edge2_mk, map_zero, inner_zero_left,
      add_zero, zero_add, HatH1Graph.inner_eq,
      (HatH1Graph.derivLIE_apply L _).symm.trans
        (congrArg Subtype.val ((HatH1Graph.derivLIE L).apply_symm_apply _))] at ht
    have hd_sub : H1R2.derivL L u2' =
        H1R2.derivL L (testH1R2 hL φ) - (c : ℂ) • H1R2.derivL L h0 := by
      rw [show u2' = testH1R2 hL φ - (c : ℂ) • h0 from rfl, map_sub, map_smul]
    rw [hd_sub, map_sub, map_smul, inner_sub_left, inner_sub_left, inner_smul_left,
      inner_smul_left, Complex.conj_ofReal] at ht
    have hconst : ⟪H1R2.valL L (testH1R2 hL φ), constOneR2⟫_ℂ = (c : ℂ) := by
      rw [testFun_inner_R2_val, ← TauCeti.setIntegral_smul_eq_integral_smul
        (w := (constOneR2 : ℝ → ℂ)) φ, coe_edgeR2 L]
      refine (setIntegral_congr_ae measurableSet_Ioo ((ae_restrict_iff' measurableSet_Ioo).1
        ((memLp_const_R2 L).coeFn_toLp.mono fun x hx ↦ by
          change (φ x : ℝ) • (constOneR2 : ℝ → ℂ) x = (φ x : ℂ)
          rw [hx, Complex.real_smul, mul_one]))).trans ?_
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hL.le]
      exact intervalIntegral_testFun_ofReal hL φ
    rw [show -(-f2' - C • constOneR2) = f2' + C • constOneR2 by abel,
      inner_add_right, inner_smul_right, hconst]
    linear_combination ht
  let Ω2 : H1R2 L := mkOneR2 Ω.edge2 (-f2' - C • constOneR2) hwd_Ω2C
  have hΩ2_per : Ω2.traceL = Ω2.traceZero := by
    let p : ℝ → ℂ := fun t ↦
      6 * (Complex.ofRealCLM (t / L)) ^ 2 - 6 * (Complex.ofRealCLM (t / L)) + 1
    have hp_cd : ContDiffOn ℝ 1 p (Icc 0 L) := by
      have hp' : ContDiff ℝ 1 p := by dsimp only [p]; fun_prop
      exact hp'.contDiffOn
    let u2' := H1R2.ofContDiffOn hL hp_cd
    have hu2_int : ∫ t in (0 : ℝ)..L, H1R2.valL L u2' t = 0 := by
      have hae : ((H1R2.valL L u2' : L2R2 L) : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 L)] p := by
        rw [H1R2.valL_apply]; exact H1R2.coeFn_ofContDiffOn_val hL hp_cd
      rw [intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo,
        setIntegral_congr_ae measurableSet_Ioo ((ae_restrict_iff' measurableSet_Ioo).1 hae),
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hL.le]
      let P : ℝ → ℂ := fun t ↦ 2 * (((t : ℂ) * (t : ℂ) * (t : ℂ)) / (L : ℂ) ^ 2) -
        3 * (((t : ℂ) * (t : ℂ)) / (L : ℂ)) + t
      have hP : ∀ t ∈ uIcc (0 : ℝ) L, HasDerivAt P (p t) t := fun t _ ↦ by
        have hId : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 t := by
          simpa [Complex.real_smul] using (hasDerivAt_id t).smul_const (1 : ℂ)
        have hd1 := ((hId.mul hId).mul hId).div_const ((L : ℂ) ^ 2)
        have hd2 := (hId.mul hId).div_const (L : ℂ)
        have hsum := ((hd1.const_mul 2).sub (hd2.const_mul 3)).add hId
        refine hsum.congr_deriv ?_
        dsimp only [p, Complex.ofRealCLM_apply]; simp only [Pi.mul_apply]
        push_cast; field_simp [hL.ne']; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hP
        ((hp_cd.continuousOn.mono (uIcc_of_le hL.le).subset).intervalIntegrable)]
      dsimp only [P]; push_cast; field_simp [hL.ne']; ring
    have hu2_0 : u2'.traceZero = 1 := by
      rw [H1R2.ofContDiffOn_traceZero hL hp_cd]; simp [p]
    have hu2_L : u2'.traceL = 1 := by
      rw [H1R2.ofContDiffOn_traceL hL hp_cd]
      dsimp only [p]; simp [div_self hL.ne']
    have hT_u2 : (0 : H1R1).traceZero + u2'.traceZero - u2'.traceL = 0 := by
      rw [h1r1_t0_zero', hu2_0, hu2_L]; ring
    obtain ⟨hU, hA⟩ := mk_domain_u_only (α := α) 0 u2' hu2_int hT_u2
    have ht := htest ⟨_, hU⟩
    rw [hA] at ht
    simp only [EnergySpace.inner_eq, EnergySpace.first_mk, EnergySpace.second_mk,
      L2Graph.inner_eq, L2Graph.edge1_mk, L2Graph.edge2_mk, map_zero, inner_zero_left,
      add_zero, zero_add, HatH1Graph.inner_eq,
      (HatH1Graph.derivLIE_apply L _).symm.trans
        (congrArg Subtype.val ((HatH1Graph.derivLIE L).apply_symm_apply _))] at ht
    have hconst : ⟪H1R2.valL L u2', constOneR2⟫_ℂ = 0 := by
      have hi : ⟪H1R2.valL L u2', constOneR2⟫_ℂ =
          ∫ t in Ioo 0 L, ⟪H1R2.valL L u2' t, constOneR2 t⟫_ℂ := L2.inner_def _ _
      rw [hi]
      have hconj : ∫ t in Ioo 0 L, ⟪H1R2.valL L u2' t, constOneR2 t⟫_ℂ =
          starRingEnd ℂ (∫ t in (0 : ℝ)..L, H1R2.valL L u2' t) := by
        rw [intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo,
          ← integral_conj]
        refine setIntegral_congr_ae measurableSet_Ioo ((ae_restrict_iff' measurableSet_Ioo).1
          ((memLp_const_R2 L).coeFn_toLp.mono fun t ht ↦ ?_))
        change ⟪H1R2.valL L u2' t, (constOneR2 : ℝ → ℂ) t⟫_ℂ = starRingEnd ℂ (H1R2.valL L u2' t)
        rw [ht, RCLike.inner_apply, one_mul]
      rw [hconj, hu2_int, map_zero]
    have hibp := ibp_H1R2' hL u2' Ω2
    have hΩ2v : H1R2.valL L Ω2 = Ω.edge2 := mkOneR2_val
    have hΩ2d : H1R2.derivL L Ω2 = -f2' - C • constOneR2 := mkOneR2_deriv
    rw [hΩ2v, hΩ2d, inner_sub_right, inner_neg_right, inner_smul_right, hconst,
      mul_zero, sub_zero, hu2_0, hu2_L, map_one, one_mul, one_mul] at hibp
    rw [ht] at hibp
    dsimp only [f2', f] at hibp
    rw [add_neg_cancel] at hibp
    exact eq_of_sub_eq_zero hibp.symm
  have hC0 : C = 0 := by
    have hsub : Ω2.traceL - Ω2.traceZero = ∫ t in (0 : ℝ)..L, H1R2.derivL L Ω2 t := by
      rw [H1R2.derivL_apply]; exact Ω2.traceL_sub_traceZero hL
    have hΩ2d : H1R2.derivL L Ω2 = -f2' - C • constOneR2 := mkOneR2_deriv
    rw [hΩ2_per, sub_self, hΩ2d] at hsub
    have hf2_int : ∫ t in (0 : ℝ)..L, f2' t = 0 :=
      (mem_zeroMeanL2GraphSubmodule_iff hL).1 (by
        rw [← HatH1Graph.derivLIE_apply L f]; exact (HatH1Graph.derivLIE L f).2)
    have h1_int : ∫ t in (0 : ℝ)..L, constOneR2 t = (L : ℂ) := by
      rw [intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo]
      refine (setIntegral_congr_ae measurableSet_Ioo ((ae_restrict_iff' measurableSet_Ioo).1
        ((memLp_const_R2 L).coeFn_toLp.mono fun _ ht ↦ ht))).trans ?_
      simp [Measure.real, hL.le]
    have hi1 := (Lp.memLp f2').integrableOn_of_subset one_le_two Subset.rfl (by simp)
    have hi2 := (Lp.memLp (C • constOneR2)).integrableOn_of_subset one_le_two Subset.rfl (by simp)
    have hcalc : ∫ t in (0 : ℝ)..L, (-f2' - C • constOneR2) t = -C * (L : ℂ) := by
      rw [intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo]
      calc
        ∫ t in Ioo 0 L, (-f2' - C • constOneR2) t
            = ∫ t in Ioo 0 L, (-f2' t) - (C • constOneR2) t :=
              setIntegral_congr_ae measurableSet_Ioo ((ae_restrict_iff' measurableSet_Ioo).1
                ((Lp.coeFn_sub (-f2') (C • constOneR2)).and (Lp.coeFn_neg f2') |>.mono
                  fun _ ⟨h1, h2⟩ ↦ by rw [h1, Pi.sub_apply, h2, Pi.neg_apply]))
        _ = (∫ t in Ioo 0 L, -f2' t) - ∫ t in Ioo 0 L, (C • constOneR2) t :=
            integral_sub hi1.neg hi2
        _ = -(∫ t in Ioo 0 L, f2' t) - C * ∫ t in Ioo 0 L, constOneR2 t := by
            rw [MeasureTheory.integral_neg, ← smul_eq_mul, ← MeasureTheory.integral_smul]
            congr 1; exact MeasureTheory.integral_congr_ae (Lp.coeFn_smul C constOneR2)
        _ = -C * (L : ℂ) := by
            rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hL.le,
              ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hL.le,
              hf2_int, h1_int]; ring
    have hCL : C * (L : ℂ) = 0 := by linear_combination hsub.trans hcalc
    exact (mul_eq_zero.1 hCL).resolve_right (Complex.ofReal_ne_zero.2 hL.ne')
  have hΩ2_deriv : H1R2.derivL L Ω2 = -f2' := by
    have hΩ2d : H1R2.derivL L Ω2 = -f2' - C • constOneR2 := mkOneR2_deriv
    rw [hΩ2d, hC0, zero_smul, sub_zero]
  have hΩ12 : Ω1.traceZero = Ω2.traceZero := by
    let q : ℝ → ℂ := fun t ↦ 1 - 2 * Complex.ofRealCLM (t / L)
    have hq_cd : ContDiffOn ℝ 1 q (Icc 0 L) := by
      have hq' : ContDiff ℝ 1 q := by dsimp only [q]; fun_prop
      exact hq'.contDiffOn
    let u1' : H1R1 := (-2 : ℂ) • H1R1.exp (-1) (by simp)
    let u2' : H1R2 L := H1R2.ofContDiffOn hL hq_cd
    have hu1_t0 : u1'.traceZero = -2 := by
      rw [h1r1_t0_smul', H1R1.exp_traceZero, mul_one]
    have hu2_t0 : u2'.traceZero = 1 := by
      rw [H1R2.ofContDiffOn_traceZero hL hq_cd]; simp [q]
    have hu2_tL : u2'.traceL = -1 := by
      rw [H1R2.ofContDiffOn_traceL hL hq_cd]
      dsimp only [q]; simp [div_self hL.ne']; ring
    have hu2_int : ∫ t in (0 : ℝ)..L, H1R2.valL L u2' t = 0 := by
      have hae : ((H1R2.valL L u2' : L2R2 L) : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 L)] q := by
        rw [H1R2.valL_apply]; exact H1R2.coeFn_ofContDiffOn_val hL hq_cd
      rw [intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo,
        setIntegral_congr_ae measurableSet_Ioo ((ae_restrict_iff' measurableSet_Ioo).1 hae),
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hL.le]
      let Q : ℝ → ℂ := fun t ↦ t - (t : ℂ) * (t : ℂ) / (L : ℂ)
      have hQ : ∀ t ∈ uIcc (0 : ℝ) L, HasDerivAt Q (q t) t := fun t _ ↦ by
        have hId : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 t := by
          simpa [Complex.real_smul] using (hasDerivAt_id t).smul_const (1 : ℂ)
        have hd := hId.sub ((hId.mul hId).div_const (L : ℂ))
        refine hd.congr_deriv ?_
        dsimp only [q, Complex.ofRealCLM_apply]; push_cast; field_simp [hL.ne']; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hQ
        ((hq_cd.continuousOn.mono (uIcc_of_le hL.le).subset).intervalIntegrable)]
      dsimp only [Q]; push_cast; field_simp [hL.ne']; ring
    have hT_u : u1'.traceZero + u2'.traceZero - u2'.traceL = 0 := by
      rw [hu1_t0, hu2_t0, hu2_tL]; ring
    obtain ⟨hU, hA⟩ := mk_domain_u_only (α := α) u1' u2' hu2_int hT_u
    have ht := htest ⟨_, hU⟩
    rw [hA] at ht
    simp only [EnergySpace.inner_eq, EnergySpace.first_mk, EnergySpace.second_mk,
      L2Graph.inner_eq, L2Graph.edge1_mk, L2Graph.edge2_mk, inner_zero_left,
      add_zero, zero_add, HatH1Graph.inner_eq,
      (HatH1Graph.derivLIE_apply L _).symm.trans
        (congrArg Subtype.val ((HatH1Graph.derivLIE L).apply_symm_apply _))] at ht
    have hibp1 := ibp_H1R1' u1' Ω1
    have hibp2 := ibp_H1R2' hL u2' Ω2
    have hΩ1v : H1R1.valL Ω1 = Ω.edge1 := mkOneR1_val
    have hΩ1d : H1R1.derivL Ω1 = -f1' := mkOneR1_deriv
    have hΩ2v : H1R2.valL L Ω2 = Ω.edge2 := mkOneR2_val
    rw [hΩ1v, hΩ1d, inner_neg_right, hu1_t0, map_neg, map_ofNat] at hibp1
    rw [hΩ2v, hΩ2_deriv, inner_neg_right, hu2_tL, hu2_t0, hΩ2_per, map_neg, map_one]
      at hibp2
    have hdiff : 2 * Ω1.traceZero - 2 * Ω2.traceZero = 0 := by
      linear_combination -hibp1 - hibp2 + ht
    linear_combination hdiff / 2
  let ΩH : H1Graph L := H1Graph.mk Ω1 Ω2 hΩ12 (hΩ12.trans hΩ2_per.symm)
  have hΩH_L2 : H1Graph.toL2L L ΩH = Ω := L2Graph.ext
    (by rw [toL2L_edge1', H1Graph.edge1_mk]; exact mkOneR1_val)
    (by rw [toL2L_edge2', H1Graph.edge2_mk]; exact mkOneR2_val)
  have hΩH_hat : H1Graph.toHatH1 L ΩH = -f := (HatH1Graph.derivLIE L).injective <| Subtype.ext <| by
    rw [HatH1Graph.derivLIE_apply, HatH1Graph.derivLIE_apply, H1Graph.derivLM_toHatH1, map_neg]
    exact L2Graph.ext
      (by rw [derivL2L_edge1', H1Graph.edge1_mk, L2Graph.edge1_neg]; exact mkOneR1_deriv)
      (by rw [derivL2L_edge2', H1Graph.edge2_mk, L2Graph.edge2_neg, hΩ2_deriv])
  have hTrans : TransmissionCond (-α) ω1' ω2' ΩH := by
    let v1 : H1R1 := H1R1.exp (-1) (by simp)
    let v2 : H1R2 L := H1R2.ofContDiffOn hL (contDiffOn_const (c := (1 : ℂ)))
    have hv1_t0 : v1.traceZero = 1 := H1R1.exp_traceZero (-1) (by simp)
    have hv2_t0 : v2.traceZero = 1 := H1R2.ofContDiffOn_traceZero hL _
    have hv2_tL : v2.traceL = 1 := H1R2.ofContDiffOn_traceL hL _
    let vH : H1Graph L := H1Graph.mk v1 v2 (hv1_t0.trans hv2_t0.symm) (hv1_t0.trans hv2_tL.symm)
    let u1' : H1R1 := (α : ℂ) • H1R1.exp (-1) (by simp)
    have hu1_t0 : u1'.traceZero = (α : ℂ) := by
      rw [h1r1_t0_smul', H1R1.exp_traceZero, mul_one]
    let gU : zeroMeanL2GraphSubmodule L := ⟨L2Graph.mk (H1R1.valL u1') 0,
      (mem_zeroMeanL2GraphSubmodule_iff hL).2 (by
        rw [L2Graph.edge2_mk, intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo]
        exact (MeasureTheory.integral_congr_ae
          (ae_restrict_of_ae_restrict_of_subset (coe_edgeR2 L).ge
            (Lp.coeFn_zero ℂ 2 _))).trans (integral_zero _ _))⟩
    let u := (HatH1Graph.derivLIE L).symm gU
    have hu_deriv : HatH1Graph.derivLM L u = gU.1 :=
      (HatH1Graph.derivLIE_apply L u).symm.trans
        (congrArg Subtype.val ((HatH1Graph.derivLIE L).apply_symm_apply gU))
    let U : EnergySpace L := EnergySpace.mk u (H1Graph.toL2L L vH)
    have hTU : TransmissionCond α u1' 0 vH := by
      rw [transmissionCond_iff, hu1_t0, h1r2_t0_zero', h1r2_tL_zero', H1Graph.trace_mk, hv1_t0]
      ring
    have hU : U ∈ (tadpoleOp α L).domain := by
      rw [mem_tadpoleOp_domain_iff]
      exact ⟨vH, u1', 0, rfl,
        by rw [EnergySpace.first_mk, hu_deriv, L2Graph.edge1_mk, H1R1.valL_apply],
        by rw [EnergySpace.first_mk, hu_deriv, L2Graph.edge2_mk]; simp; rfl, hTU⟩
    have hA := tadpoleOp_apply_eq hU (vH := vH) (u1' := u1') (u2' := 0) rfl
      (by rw [EnergySpace.first_mk, hu_deriv, L2Graph.edge1_mk, H1R1.valL_apply])
      (by rw [EnergySpace.first_mk, hu_deriv, L2Graph.edge2_mk]; simp; rfl)
    have ht := htest ⟨U, hU⟩
    rw [hA] at ht
    dsimp only [U, vH] at ht
    simp only [EnergySpace.inner_eq, EnergySpace.first_mk, EnergySpace.second_mk,
      HatH1Graph.inner_eq, H1Graph.derivLM_toHatH1, L2Graph.inner_eq, L2Graph.edge1_mk,
      L2Graph.edge2_mk, map_zero, inner_zero_left, add_zero, derivL2L_edge1', derivL2L_edge2',
      toL2L_edge1', toL2L_edge2', H1Graph.edge1_mk, H1Graph.edge2_mk, hu_deriv] at ht
    dsimp only [gU] at ht
    rw [L2Graph.edge1_mk, L2Graph.edge2_mk, inner_zero_left, add_zero] at ht
    dsimp only [ω] at hω1'_valL hω2'_valL
    rw [← hω1'_valL, ← hω2'_valL] at ht
    have hibp1 := ibp_H1R1' v1 ω1'
    have hibp2 := ibp_H1R2' hL v2 ω2'
    have hibp3 := ibp_H1R1' u1' Ω1
    have hΩ1v : H1R1.valL Ω1 = Ω.edge1 := mkOneR1_val
    have hΩ1d : H1R1.derivL Ω1 = -f1' := mkOneR1_deriv
    rw [hv1_t0, map_one, hω1'_derivL, inner_neg_right] at hibp1
    rw [hv2_tL, hv2_t0, map_one, one_mul, one_mul, hω2'_derivL, inner_neg_right] at hibp2
    rw [hu1_t0, Complex.conj_ofReal, hΩ1v, hΩ1d, inner_neg_right,
      show Ω1.traceZero = ΩH.trace from
        (H1Graph.trace_mk Ω1 Ω2 hΩ12 (hΩ12.trans hΩ2_per.symm)).symm] at hibp3
    dsimp only [Ω, f1', f, g] at ht hibp1 hibp2 hibp3
    rw [transmissionCond_iff]
    push_cast
    linear_combination hibp1 + hibp2 + hibp3 - ht
  have hG_neg : G ∈ (tadpoleOp (-α) L).domain := by
    rw [mem_tadpoleOp_domain_iff]
    exact ⟨ΩH, ω1', ω2', hΩH_L2, hω1'_val, hω2'_val, hTrans⟩
  refine ⟨hG_neg, ?_⟩
  rw [tadpoleOp_apply_eq hG_neg hΩH_L2 hω1'_val hω2'_val]
  refine (EnergySpace.ext ?_ ?_).symm
  · rw [EnergySpace.first_neg, EnergySpace.first_mk, hΩH_hat, neg_neg]
  · rw [EnergySpace.second_neg, EnergySpace.second_mk]
    refine L2Graph.ext ?_ ?_
    · rw [L2Graph.edge1_neg, L2Graph.edge1_mk, hω1'_derivL, neg_neg]
    · rw [L2Graph.edge2_neg, L2Graph.edge2_mk, hω2'_derivL, neg_neg]

private theorem tadpoleOp_adjoint_le_neg (α L : ℝ) [Fact (0 < L)] :
    (tadpoleOp α L).adjoint ≤ -(tadpoleOp (-α) L) :=
  ⟨fun G hG ↦ (adjoint_mem_neg_domain_and_eq G hG).1,
   fun {G F} hGF ↦ by
     obtain ⟨hGn, heq⟩ := adjoint_mem_neg_domain_and_eq G.1 G.2
     have hFeq : F = ⟨G.1, hGn⟩ := Subtype.ext hGF.symm
     rw [hFeq]; exact heq⟩

/-- **Proposition 3.2(3) (`\label{P0,U2adj}`)**:
$\mathcal{A}_\alpha^* = -\mathcal{A}_{-\alpha}$ with
$\mathcal{D}(\mathcal{A}_\alpha^*) = \mathcal{D}(\mathcal{A}_{-\alpha})$. -/
theorem tadpoleOp_adjoint_eq (α L : ℝ) [Fact (0 < L)] :
    (tadpoleOp α L).adjoint = -(tadpoleOp (-α) L) :=
  le_antisymm (tadpoleOp_adjoint_le_neg α L) (tadpoleOp_neg_le_adjoint α L)

theorem tadpoleOp_adjoint_domain (α L : ℝ) [Fact (0 < L)] :
    (tadpoleOp α L).adjoint.domain = (tadpoleOp (-α) L).domain := by
  rw [tadpoleOp_adjoint_eq]; rfl

/-- **Proposition 3.2(3) (`\label{U2adj}`)**: quadratic form identity for $\mathcal{A}_\alpha^*$. -/
theorem inner_tadpoleOp_adjoint_self {α L : ℝ} [Fact (0 < L)]
    (U : (tadpoleOp α L).adjoint.domain) :
    ∃ vH : H1Graph L, H1Graph.toL2L L vH = (U : EnergySpace L).second ∧
      ⟪(tadpoleOp α L).adjoint U, (U : EnergySpace L)⟫_ℂ =
        2 * Complex.I *
          ((⟪(HatH1Graph.derivLM L (U : EnergySpace L).first).edge1,
              (H1Graph.derivL2L L vH).edge1⟫_ℂ).im +
           (⟪(HatH1Graph.derivLM L (U : EnergySpace L).first).edge2,
              (H1Graph.derivL2L L vH).edge2⟫_ℂ).im) -
        (α : ℂ) * ‖vH.trace‖ ^ 2 := by
  have hU_neg : (U : EnergySpace L) ∈ (tadpoleOp (-α) L).domain := by
    rw [← tadpoleOp_adjoint_domain α L]; exact U.2
  let U' : (tadpoleOp (-α) L).domain := ⟨U.1, hU_neg⟩
  refine ⟨domVH U', domVH_toL2L U', ?_⟩
  have hadj : (tadpoleOp α L).adjoint U = -(tadpoleOp (-α) L U') :=
    (tadpoleOp_adjoint_le_neg α L).2 (x := U) (y := U') rfl
  rw [hadj, inner_neg_left, inner_tadpoleOp_self U']
  push_cast; ring

/-! ### 2. The Bounded Invertible Operator $\mathbb{G}_\alpha(z)$ (Lemma 3.3) -/

private def l2ToHMinus1Deriv (L : ℝ) : L2Graph L →L[ℂ] HMinus1Graph L := LinearMap.mkContinuous
  { toFun := fun h ↦ (innerSLFlip (𝕜 := ℂ) h).comp (H1Graph.derivL2L L)
    map_add' := fun h₁ h₂ ↦ by ext φ; simp
    map_smul' := fun c h ↦ by ext φ; simp } 1 fun h ↦ by
  simp only [one_mul]; refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun φ ↦ ?_
  refine (norm_inner_le_norm (H1Graph.derivL2L L φ) h).trans ?_
  rw [mul_comm]; refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg h)
  exact le_of_sq_le_sq (by linarith [φ.norm_sq_eq, sq_nonneg ‖H1Graph.toL2L L φ‖])
    (norm_nonneg _)

@[simp] private theorem l2ToHMinus1Deriv_apply {L : ℝ} (h : L2Graph L) (φ : H1Graph L) :
    l2ToHMinus1Deriv L h φ = ⟪H1Graph.derivL2L L φ, h⟫_ℂ := by rfl

/-- The operator $\mathbb{G}_\alpha(z) : H^1(\mathcal{R}) \to H^{-1}(\mathcal{R})$
(`main.tex` L507). -/
def opG (α L : ℝ) (z : ℂ) : H1Graph L →L[ℂ] HMinus1Graph L :=
  -((l2ToHMinus1Deriv L).comp (H1Graph.derivL2L L)) -
    ((α : ℂ) * z) • ((H1Graph.traceL L).smulRight (deltaVertex L)) -
    (z ^ 2) • ((l2ToHMinus1L L).comp (H1Graph.toL2L L))

@[simp] theorem opG_apply (α L : ℝ) (z : ℂ) (φ ψ : H1Graph L) :
    opG α L z φ ψ =
      -⟪H1Graph.derivL2L L ψ, H1Graph.derivL2L L φ⟫_ℂ -
        (α : ℂ) * z * starRingEnd ℂ ψ.trace * φ.trace -
        z ^ 2 * ⟪H1Graph.toL2L L ψ, H1Graph.toL2L L φ⟫_ℂ := by
  simp only [opG, sub_apply, neg_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, H1Graph.traceL_apply, l2ToHMinus1Deriv_apply,
    l2ToHMinus1L_apply, deltaVertex_apply, smul_eq_mul]
  ring

private def sesqFormG_row (α L : ℝ) (z : ℂ) (φ : H1Graph L) : H1Graph L →L[ℂ] ℂ :=
  z • ((innerSL ℂ (H1Graph.derivL2L L φ)).comp (H1Graph.derivL2L L)) +
    (((α : ℂ) * ((‖z‖ : ℂ) ^ 2)) * starRingEnd ℂ φ.trace) • (H1Graph.traceL L) +
    (starRingEnd ℂ z * ((‖z‖ : ℂ) ^ 2)) •
      ((innerSL ℂ (H1Graph.toL2L L φ)).comp (H1Graph.toL2L L))

private theorem sesqFormG_row_apply (α L : ℝ) (z : ℂ) (φ ψ : H1Graph L) :
    sesqFormG_row α L z φ ψ =
      z * ⟪H1Graph.derivL2L L φ, H1Graph.derivL2L L ψ⟫_ℂ +
        ((α : ℂ) * ((‖z‖ : ℂ) ^ 2)) * starRingEnd ℂ φ.trace * ψ.trace +
        (starRingEnd ℂ z * ((‖z‖ : ℂ) ^ 2)) *
          ⟪H1Graph.toL2L L φ, H1Graph.toL2L L ψ⟫_ℂ := by
  simp [sesqFormG_row, H1Graph.traceL_apply]

private theorem norm_H1Graph_trace_le {L : ℝ} (φ : H1Graph L) : ‖φ.trace‖ ≤ 2 * ‖φ‖ := by
  simpa only [deltaVertex_apply, Complex.norm_conj] using
    (deltaVertex L).le_opNorm φ |>.trans <|
      mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun ψ ↦ by
        rw [deltaVertex_apply, H1Graph.trace_eq_edge1_traceZero, Complex.norm_conj]
        refine (H1R1.norm_traceZero_le ψ.edge1).trans ?_
        gcongr
        refine le_of_sq_le_sq ?_ (norm_nonneg _)
        calc
          ‖ψ.edge1‖ ^ 2 = ‖H1R1.valL ψ.edge1‖ ^ 2 + ‖H1R1.derivL ψ.edge1‖ ^ 2 := by
            rw [H1R1.valL_apply, H1R1.derivL_apply]; exact ψ.edge1.norm_sq_one_eq
          _ = ‖(H1Graph.toL2L L ψ).edge1‖ ^ 2 + ‖(H1Graph.derivL2L L ψ).edge1‖ ^ 2 := by
            rw [toL2L_edge1', derivL2L_edge1']
          _ ≤ ‖H1Graph.toL2L L ψ‖ ^ 2 + ‖H1Graph.derivL2L L ψ‖ ^ 2 :=
            add_le_add (pow_le_pow_left₀ (norm_nonneg _) (L2Graph.norm_edge1_le _) 2)
              (pow_le_pow_left₀ (norm_nonneg _) (L2Graph.norm_edge1_le _) 2)
          _ = ‖ψ‖ ^ 2 := by rw [ψ.norm_sq_eq, add_comm]) (norm_nonneg φ)

private theorem norm_derivL2L_le {L : ℝ} (φ : H1Graph L) : ‖H1Graph.derivL2L L φ‖ ≤ ‖φ‖ :=
  le_of_sq_le_sq (by linarith [φ.norm_sq_eq, sq_nonneg ‖H1Graph.toL2L L φ‖]) (norm_nonneg _)

private theorem norm_toL2L_le {L : ℝ} (φ : H1Graph L) : ‖H1Graph.toL2L L φ‖ ≤ ‖φ‖ :=
  le_of_sq_le_sq (by linarith [φ.norm_sq_eq, sq_nonneg ‖H1Graph.derivL2L L φ‖]) (norm_nonneg _)

private def sesqFormG (α L : ℝ) (z : ℂ) : H1Graph L →L⋆[ℂ] H1Graph L →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := sesqFormG_row α L z
      map_add' := fun φ₁ φ₂ ↦ by
        ext ψ
        simp only [sesqFormG_row_apply, H1Graph.trace_add, map_add, inner_add_left, add_apply]
        ring
      map_smul' := fun c φ ↦ by
        ext ψ
        simp only [sesqFormG_row_apply, H1Graph.trace_smul, smul_eq_mul, map_mul, map_smul,
          inner_smul_left, smul_apply]
        ring }
    (‖z‖ + 4 * |α| * ‖z‖ ^ 2 + ‖z‖ ^ 3) fun φ ↦ by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ψ ↦ ?_
      rw [LinearMap.coe_mk, AddHom.coe_mk, sesqFormG_row_apply]
      have h1 : ‖z * ⟪H1Graph.derivL2L L φ, H1Graph.derivL2L L ψ⟫_ℂ‖ ≤ ‖z‖ * ‖φ‖ * ‖ψ‖ := by
        rw [norm_mul, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg z)
        exact (norm_inner_le_norm _ _).trans
          (mul_le_mul (norm_derivL2L_le φ) (norm_derivL2L_le ψ) (norm_nonneg _) (norm_nonneg _))
      have h2 : ‖((α : ℂ) * ((‖z‖ : ℂ) ^ 2)) * starRingEnd ℂ φ.trace * ψ.trace‖ ≤
          4 * |α| * ‖z‖ ^ 2 * ‖φ‖ * ‖ψ‖ := by
        simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_of_nonneg (norm_nonneg z), Complex.norm_conj]
        have hf := norm_H1Graph_trace_le φ
        have hs := norm_H1Graph_trace_le ψ
        calc
          |α| * ‖z‖ ^ 2 * ‖φ.trace‖ * ‖ψ.trace‖
              ≤ |α| * ‖z‖ ^ 2 * (2 * ‖φ‖) * (2 * ‖ψ‖) := by gcongr
          _ = 4 * |α| * ‖z‖ ^ 2 * ‖φ‖ * ‖ψ‖ := by ring
      have h3 : ‖(starRingEnd ℂ z * ((‖z‖ : ℂ) ^ 2)) *
          ⟪H1Graph.toL2L L φ, H1Graph.toL2L L ψ⟫_ℂ‖ ≤ ‖z‖ ^ 3 * ‖φ‖ * ‖ψ‖ := by
        rw [norm_mul, norm_mul, norm_pow, Complex.norm_conj, Complex.norm_real,
          Real.norm_of_nonneg (norm_nonneg z),
          show ‖z‖ * ‖z‖ ^ 2 * ‖⟪H1Graph.toL2L L φ, H1Graph.toL2L L ψ⟫_ℂ‖ =
            ‖z‖ ^ 3 * ‖⟪H1Graph.toL2L L φ, H1Graph.toL2L L ψ⟫_ℂ‖ by ring]
        rw [mul_assoc (‖z‖ ^ 3)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact (norm_inner_le_norm _ _).trans
          (mul_le_mul (norm_toL2L_le φ) (norm_toL2L_le ψ) (norm_nonneg _) (norm_nonneg _))
      calc
        ‖z * ⟪H1Graph.derivL2L L φ, H1Graph.derivL2L L ψ⟫_ℂ +
            ((α : ℂ) * ((‖z‖ : ℂ) ^ 2)) * starRingEnd ℂ φ.trace * ψ.trace +
            (starRingEnd ℂ z * ((‖z‖ : ℂ) ^ 2)) *
              ⟪H1Graph.toL2L L φ, H1Graph.toL2L L ψ⟫_ℂ‖
            ≤ ‖z * ⟪H1Graph.derivL2L L φ, H1Graph.derivL2L L ψ⟫_ℂ +
                ((α : ℂ) * ((‖z‖ : ℂ) ^ 2)) * starRingEnd ℂ φ.trace * ψ.trace‖ +
              ‖(starRingEnd ℂ z * ((‖z‖ : ℂ) ^ 2)) *
                ⟪H1Graph.toL2L L φ, H1Graph.toL2L L ψ⟫_ℂ‖ := norm_add_le _ _
        _ ≤ ‖z * ⟪H1Graph.derivL2L L φ, H1Graph.derivL2L L ψ⟫_ℂ‖ +
              ‖((α : ℂ) * ((‖z‖ : ℂ) ^ 2)) * starRingEnd ℂ φ.trace * ψ.trace‖ +
              ‖(starRingEnd ℂ z * ((‖z‖ : ℂ) ^ 2)) *
                ⟪H1Graph.toL2L L φ, H1Graph.toL2L L ψ⟫_ℂ‖ := by
            gcongr; exact norm_add_le _ _
        _ ≤ ‖z‖ * ‖φ‖ * ‖ψ‖ + 4 * |α| * ‖z‖ ^ 2 * ‖φ‖ * ‖ψ‖ + ‖z‖ ^ 3 * ‖φ‖ * ‖ψ‖ :=
            add_le_add (add_le_add h1 h2) h3
        _ = (‖z‖ + 4 * |α| * ‖z‖ ^ 2 + ‖z‖ ^ 3) * ‖φ‖ * ‖ψ‖ := by ring

private theorem sesqFormG_apply (α L : ℝ) (z : ℂ) (φ ψ : H1Graph L) :
    sesqFormG α L z φ ψ =
      z * ⟪H1Graph.derivL2L L φ, H1Graph.derivL2L L ψ⟫_ℂ +
        ((α : ℂ) * ((‖z‖ : ℂ) ^ 2)) * starRingEnd ℂ φ.trace * ψ.trace +
        (starRingEnd ℂ z * ((‖z‖ : ℂ) ^ 2)) * ⟪H1Graph.toL2L L φ, H1Graph.toL2L L ψ⟫_ℂ := by
  change sesqFormG_row α L z φ ψ = _; exact sesqFormG_row_apply α L z φ ψ

private theorem conj_sesqFormG_eq (α L : ℝ) (z : ℂ) (φ ψ : H1Graph L) :
    starRingEnd ℂ (sesqFormG α L z φ ψ) = -(starRingEnd ℂ z) * opG α L z φ ψ := by
  rw [sesqFormG_apply, opG_apply]
  simp only [map_add, map_mul, map_pow, Complex.conj_ofReal, starRingEnd_self_apply,
    inner_conj_symm]
  have hzz : starRingEnd ℂ z * z = (‖z‖ : ℂ) ^ 2 := Complex.conj_mul' z
  linear_combination (-(α : ℂ) * φ.trace * starRingEnd ℂ ψ.trace -
    z * ⟪H1Graph.toL2L L ψ, H1Graph.toL2L L φ⟫_ℂ) * hzz

private theorem sesqFormG_isSesqCoercive {α L : ℝ} (hα : 0 ≤ α)
    {z : ℂ} (hz : 0 < z.re) : (sesqFormG α L z).IsSesqCoercive := by
  have hz_ne : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hz_norm_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hz_ne)
  refine ⟨z.re * min 1 (‖z‖ ^ 2), mul_pos hz (lt_min zero_lt_one hz_norm_pos), fun φ ↦ ?_⟩
  rw [RCLike.re_eq_complex_re, sesqFormG_apply]
  have hid1 : ⟪H1Graph.derivL2L L φ, H1Graph.derivL2L L φ⟫_ℂ =
      ((‖H1Graph.derivL2L L φ‖ : ℂ) ^ 2) := inner_self_eq_norm_sq_to_K _
  have hid2 : ⟪H1Graph.toL2L L φ, H1Graph.toL2L L φ⟫_ℂ =
      ((‖H1Graph.toL2L L φ‖ : ℂ) ^ 2) := inner_self_eq_norm_sq_to_K _
  have hid3 : starRingEnd ℂ φ.trace * φ.trace = ((‖φ.trace‖ : ℂ) ^ 2) := Complex.conj_mul' _
  rw [hid1, hid2, mul_assoc ((α : ℂ) * _), hid3,
    show ((‖H1Graph.derivL2L L φ‖ : ℂ) ^ 2) = ((‖H1Graph.derivL2L L φ‖ ^ 2 : ℝ) : ℂ) by
      push_cast; rfl,
    show ((‖H1Graph.toL2L L φ‖ : ℂ) ^ 2) = ((‖H1Graph.toL2L L φ‖ ^ 2 : ℝ) : ℂ) by
      push_cast; rfl,
    show ((‖φ.trace‖ : ℂ) ^ 2) = ((‖φ.trace‖ ^ 2 : ℝ) : ℂ) by push_cast; rfl,
    show ((α : ℂ) * ((‖z‖ : ℂ) ^ 2)) = (((α * ‖z‖ ^ 2 : ℝ) : ℂ)) by push_cast; rfl,
    show (starRingEnd ℂ z * ((‖z‖ : ℂ) ^ 2)) =
      starRingEnd ℂ z * ((‖z‖ ^ 2 : ℝ) : ℂ) by push_cast; rfl]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
    Complex.conj_im, mul_zero, sub_zero]
  have htr : 0 ≤ α * ‖z‖ ^ 2 * ‖φ.trace‖ ^ 2 := by positivity
  have h1 : min 1 (‖z‖ ^ 2) * ‖H1Graph.derivL2L L φ‖ ^ 2 ≤ 1 * ‖H1Graph.derivL2L L φ‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
  have h2 : min 1 (‖z‖ ^ 2) * ‖H1Graph.toL2L L φ‖ ^ 2 ≤ ‖z‖ ^ 2 * ‖H1Graph.toL2L L φ‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
  have hsum : min 1 (‖z‖ ^ 2) * ‖φ‖ ^ 2 ≤
      ‖H1Graph.derivL2L L φ‖ ^ 2 + ‖z‖ ^ 2 * ‖H1Graph.toL2L L φ‖ ^ 2 := by
    rw [φ.norm_sq_eq, mul_add]; linarith
  nlinarith [mul_le_mul_of_nonneg_left hsum hz.le]

private def conjRotDual {L : ℝ} (z : ℂ) (ℓ : HMinus1Graph L) : StrongDual ℂ (H1Graph L) :=
  ((starRingEnd ℂ).toSemilinearMap.comp
    ((-starRingEnd ℂ z) • ℓ : H1Graph L →ₛₗ[starRingEnd ℂ] ℂ) :
      H1Graph L →ₗ[ℂ] ℂ).mkContinuous (‖z‖ * ‖ℓ‖) fun ψ ↦ by
    change ‖starRingEnd ℂ (-(starRingEnd ℂ z) * ℓ ψ)‖ ≤ ‖z‖ * ‖ℓ‖ * ‖ψ‖
    rw [Complex.norm_conj, norm_mul, norm_neg, Complex.norm_conj, mul_assoc]
    exact mul_le_mul_of_nonneg_left (ℓ.le_opNorm ψ) (norm_nonneg z)

private theorem conjRotDual_apply {L : ℝ} (z : ℂ) (ℓ : HMinus1Graph L) (ψ : H1Graph L) :
    conjRotDual z ℓ ψ = starRingEnd ℂ (-(starRingEnd ℂ z) * ℓ ψ) := by rfl

/-- Bounded inverse of $\mathbb{G}_\alpha(z)$ for $\alpha \ge 0$ and $\mathrm{Re}\, z > 0$. -/
def opGInv (α L : ℝ) [Fact (0 < L)] (hα : 0 ≤ α) {z : ℂ} (hz : 0 < z.re) :
    HMinus1Graph L →L[ℂ] H1Graph L :=
  let hB := sesqFormG_isSesqCoercive (L := L) hα hz
  let c : ℝ := z.re * min 1 (‖z‖ ^ 2)
  have hc : 0 < c := mul_pos hz (lt_min zero_lt_one (sq_pos_of_pos (norm_pos_iff.2 fun h ↦ by
    simp [h] at hz)))
  have hcoer : ∀ φ : H1Graph L, c * ‖φ‖ ^ 2 ≤ RCLike.re (sesqFormG α L z φ φ) := by
    intro φ; rw [RCLike.re_eq_complex_re, sesqFormG_apply]
    have hid1 : ⟪H1Graph.derivL2L L φ, H1Graph.derivL2L L φ⟫_ℂ =
        ((‖H1Graph.derivL2L L φ‖ : ℂ) ^ 2) := inner_self_eq_norm_sq_to_K _
    have hid2 : ⟪H1Graph.toL2L L φ, H1Graph.toL2L L φ⟫_ℂ =
        ((‖H1Graph.toL2L L φ‖ : ℂ) ^ 2) := inner_self_eq_norm_sq_to_K _
    have hid3 : starRingEnd ℂ φ.trace * φ.trace = ((‖φ.trace‖ : ℂ) ^ 2) := Complex.conj_mul' _
    rw [hid1, hid2, mul_assoc ((α : ℂ) * _), hid3,
      show ((‖H1Graph.derivL2L L φ‖ : ℂ) ^ 2) = ((‖H1Graph.derivL2L L φ‖ ^ 2 : ℝ) : ℂ) by
        push_cast; rfl,
      show ((‖H1Graph.toL2L L φ‖ : ℂ) ^ 2) = ((‖H1Graph.toL2L L φ‖ ^ 2 : ℝ) : ℂ) by
        push_cast; rfl,
      show ((‖φ.trace‖ : ℂ) ^ 2) = ((‖φ.trace‖ ^ 2 : ℝ) : ℂ) by push_cast; rfl,
      show ((α : ℂ) * ((‖z‖ : ℂ) ^ 2)) = (((α * ‖z‖ ^ 2 : ℝ) : ℂ)) by push_cast; rfl,
      show (starRingEnd ℂ z * ((‖z‖ : ℂ) ^ 2)) =
        starRingEnd ℂ z * ((‖z‖ ^ 2 : ℝ) : ℂ) by push_cast; rfl]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im, mul_zero, sub_zero]
    have htr : 0 ≤ α * ‖z‖ ^ 2 * ‖φ.trace‖ ^ 2 := by positivity
    have h1 : min 1 (‖z‖ ^ 2) * ‖H1Graph.derivL2L L φ‖ ^ 2 ≤
        1 * ‖H1Graph.derivL2L L φ‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
    have h2 : min 1 (‖z‖ ^ 2) * ‖H1Graph.toL2L L φ‖ ^ 2 ≤
        ‖z‖ ^ 2 * ‖H1Graph.toL2L L φ‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
    have hsum : min 1 (‖z‖ ^ 2) * ‖φ‖ ^ 2 ≤
        ‖H1Graph.derivL2L L φ‖ ^ 2 + ‖z‖ ^ 2 * ‖H1Graph.toL2L L φ‖ ^ 2 := by
      rw [φ.norm_sq_eq, mul_add]; linarith
    nlinarith [mul_le_mul_of_nonneg_left hsum hz.le]
  LinearMap.mkContinuous
    { toFun := fun ℓ ↦ hB.solutionOfFunctional (conjRotDual z ℓ)
      map_add' := fun ℓ₁ ℓ₂ ↦ (hB.eq_solutionOfFunctional fun ψ ↦ by
        have hcd : conjRotDual z (ℓ₁ + ℓ₂) = conjRotDual z ℓ₁ + conjRotDual z ℓ₂ := by
          ext ψ'; simp [conjRotDual_apply, mul_add]
        simp only [hcd, map_add, add_apply, hB.apply_solutionOfFunctional_eq]).symm
      map_smul' := fun r ℓ ↦ (hB.eq_solutionOfFunctional fun ψ ↦ by
        have hcd : conjRotDual z (r • ℓ) = (starRingEnd ℂ r) • conjRotDual z ℓ := by
          ext ψ'; simp [conjRotDual_apply, smul_eq_mul, map_mul]; ring
        simp only [hcd, RingHom.id_apply, map_smulₛₗ, smul_apply,
          hB.apply_solutionOfFunctional_eq, smul_eq_mul]).symm }
    (‖z‖ / c) fun ℓ ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      refine (hB.norm_solutionOfFunctional_apply_le hc hcoer (conjRotDual z ℓ)).trans ?_
      rw [div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right (ContinuousLinearMap.opNorm_le_bound _ (by positivity)
        fun ψ ↦ ?_) hc.le
      rw [conjRotDual_apply, Complex.norm_conj, norm_mul, norm_neg, Complex.norm_conj, mul_assoc]
      exact mul_le_mul_of_nonneg_left (ℓ.le_opNorm ψ) (norm_nonneg z)

theorem opG_opGInv {α L : ℝ} [Fact (0 < L)] (hα : 0 ≤ α) {z : ℂ} (hz : 0 < z.re)
    (ℓ : HMinus1Graph L) : opG α L z (opGInv α L hα hz ℓ) = ℓ := by
  have hz_ne : -(starRingEnd ℂ z) ≠ 0 := neg_ne_zero.2 <| (map_ne_zero _).2 fun h ↦ by
    simp [h] at hz
  ext ψ
  have hB := (sesqFormG_isSesqCoercive (L := L) hα hz).apply_solutionOfFunctional_eq
    (conjRotDual z ℓ) ψ
  change sesqFormG α L z (opGInv α L hα hz ℓ) ψ = conjRotDual z ℓ ψ at hB
  have hc := congrArg (starRingEnd ℂ) hB
  rw [conj_sesqFormG_eq, conjRotDual_apply, starRingEnd_self_apply] at hc
  exact mul_left_cancel₀ hz_ne hc

theorem opGInv_opG {α L : ℝ} [Fact (0 < L)] (hα : 0 ≤ α) {z : ℂ} (hz : 0 < z.re)
    (φ : H1Graph L) : opGInv α L hα hz (opG α L z φ) = φ := by
  have hB := sesqFormG_isSesqCoercive (L := L) hα hz
  exact (hB.eq_solutionOfFunctional fun ψ ↦ by
    have hc := congrArg (starRingEnd ℂ) (conj_sesqFormG_eq α L z φ ψ)
    rw [starRingEnd_self_apply] at hc
    exact hc.trans (conjRotDual_apply z (opG α L z φ) ψ).symm).symm

/-- **Lemma 3.3(1) (`\label{P2}`)**: $\mathbb{G}_\alpha(z) : H^1(\mathcal{R}) \simeq_{\mathrm{L}}
H^{-1}(\mathcal{R})$ is boundedly invertible for $\alpha \ge 0$ and $z \in \mathbb{C}^+$. -/
def opGEquiv {α L : ℝ} [Fact (0 < L)] (hα : 0 ≤ α) {z : ℂ} (hz : 0 < z.re) :
    H1Graph L ≃L[ℂ] HMinus1Graph L where
  toLinearMap := (opG α L z).toLinearMap
  invFun := opGInv α L hα hz
  left_inv := opGInv_opG hα hz
  right_inv := opG_opGInv hα hz
  continuous_toFun := (opG α L z).continuous
  continuous_invFun := (opGInv α L hα hz).continuous

@[simp] theorem opGEquiv_apply {α L : ℝ} [Fact (0 < L)] (hα : 0 ≤ α) {z : ℂ} (hz : 0 < z.re)
    (φ : H1Graph L) : opGEquiv hα hz φ = opG α L z φ := by rw [opGEquiv]; rfl

@[simp] theorem opGEquiv_symm_apply {α L : ℝ} [Fact (0 < L)] (hα : 0 ≤ α) {z : ℂ} (hz : 0 < z.re)
    (ℓ : HMinus1Graph L) : (opGEquiv hα hz).symm ℓ = opGInv α L hα hz ℓ := by
  rw [opGEquiv]; rfl

/-- **Lemma 3.3(2) (`\label{UI1,UI2}`)**: for $w = \mathbb{G}_\alpha(z)^{-1}(h + \nu \delta)$,
$w_k'' - z^2 w_k = h_k$ in $L^2(R_k)$ and $w_1'(0) + w_2'(0) - w_2'(L) - \alpha z w_1(0) = \nu$. -/
theorem opGEquiv_symm_helmholtz {α L : ℝ} [Fact (0 < L)] (hα : 0 ≤ α) {z : ℂ} (hz : 0 < z.re)
    (h : L2Graph L) (ν : ℂ) :
    let w := (opGEquiv hα hz (L := L)).symm (l2ToHMinus1L L h + ν • deltaVertex L)
    ∃ (w1' : H1R1) (w2' : H1R2 L),
      w1'.val = w.edge1.deriv ∧ w2'.val = w.edge2.deriv ∧
      w1'.deriv - (z ^ 2) • w.edge1.val = h.edge1 ∧
      w2'.deriv - (z ^ 2) • w.edge2.val = h.edge2 ∧
      w1'.traceZero + w2'.traceZero - w2'.traceL - (α : ℂ) * z * w.trace = ν := by
  have hL : 0 < L := Fact.out
  intro w
  have hw : ∀ ψ : H1Graph L, opG α L z w ψ = ⟪H1Graph.toL2L L ψ, h⟫_ℂ + ν * starRingEnd ℂ ψ.trace :=
    fun ψ ↦ by
      have he := congrArg (fun ℓ : HMinus1Graph L ↦ ℓ ψ)
        (opG_opGInv hα hz (l2ToHMinus1L L h + ν • deltaVertex L))
      simpa only [w, opGEquiv_symm_apply, add_apply, smul_apply, l2ToHMinus1L_apply,
        deltaVertex_apply, smul_eq_mul] using he
  have hwd1 : HasWeakLineDerivOn volume edgeR1 ((H1R1.derivL w.edge1 : L2R1) : ℝ → ℂ)
      ((z ^ 2 • H1R1.valL w.edge1 + h.edge1 : L2R1) : ℝ → ℂ) 1 := by
    refine hasWeakLineDerivOn_of_testFun_R1 fun φ ↦ ?_
    let ψ := H1Graph.mk (testH1R1 φ) 0 ((testH1R1_traceZero φ).trans (h1r2_t0_zero' L).symm)
      ((testH1R1_traceZero φ).trans (h1r2_tL_zero' L).symm)
    have h1 := hw ψ
    dsimp only [ψ] at h1
    simp only [opG_apply, L2Graph.inner_eq, derivL2L_edge1', derivL2L_edge2', toL2L_edge1',
      toL2L_edge2', H1Graph.edge1_mk, H1Graph.edge2_mk, H1Graph.trace_mk, testH1R1_traceZero,
      map_zero, inner_zero_left, add_zero, mul_zero] at h1
    rw [inner_neg_right, inner_add_right, inner_smul_right]
    linear_combination -h1
  have hwd2 : HasWeakLineDerivOn volume (edgeR2 L) ((H1R2.derivL L w.edge2 : L2R2 L) : ℝ → ℂ)
      ((z ^ 2 • H1R2.valL L w.edge2 + h.edge2 : L2R2 L) : ℝ → ℂ) 1 := by
    refine hasWeakLineDerivOn_of_testFun_R2 hL fun φ ↦ ?_
    let ψ := H1Graph.mk 0 (testH1R2 hL φ) (h1r1_t0_zero'.trans (testH1R2_traceZero hL φ).symm)
      (h1r1_t0_zero'.trans (testH1R2_traceL hL φ).symm)
    have h2 := hw ψ
    dsimp only [ψ] at h2
    simp only [opG_apply, L2Graph.inner_eq, derivL2L_edge1', derivL2L_edge2', toL2L_edge1',
      toL2L_edge2', H1Graph.edge1_mk, H1Graph.edge2_mk, H1Graph.trace_mk, h1r1_t0_zero',
      map_zero, inner_zero_left, zero_add, mul_zero, add_zero] at h2
    rw [inner_neg_right, inner_add_right, inner_smul_right]
    linear_combination -h2
  let w1' : H1R1 := mkOneR1 (H1R1.derivL w.edge1) (z ^ 2 • H1R1.valL w.edge1 + h.edge1) hwd1
  let w2' : H1R2 L :=
    mkOneR2 (H1R2.derivL L w.edge2) (z ^ 2 • H1R2.valL L w.edge2 + h.edge2) hwd2
  have hw1_valL : H1R1.valL w1' = H1R1.derivL w.edge1 := mkOneR1_val
  have hw2_valL : H1R2.valL L w2' = H1R2.derivL L w.edge2 := mkOneR2_val
  have hw1_derivL : H1R1.derivL w1' = z ^ 2 • H1R1.valL w.edge1 + h.edge1 := mkOneR1_deriv
  have hw2_derivL : H1R2.derivL L w2' = z ^ 2 • H1R2.valL L w.edge2 + h.edge2 := mkOneR2_deriv
  have hw1_val : w1'.val = w.edge1.deriv :=
    (H1R1.valL_apply _).symm.trans (hw1_valL.trans (H1R1.derivL_apply _))
  have hw2_val : w2'.val = w.edge2.deriv :=
    (H1R2.valL_apply _).symm.trans (hw2_valL.trans (H1R2.derivL_apply _))
  refine ⟨w1', w2', hw1_val, hw2_val, ?_, ?_, ?_⟩
  · rw [← H1R1.derivL_apply, hw1_derivL, ← H1R1.valL_apply]; exact add_sub_cancel_left _ _
  · rw [← H1R2.derivL_apply, hw2_derivL, ← H1R2.valL_apply]; exact add_sub_cancel_left _ _
  · let ψ1 : H1R1 := H1R1.exp (-1) (by simp)
    let ψ2 : H1R2 L := H1R2.ofContDiffOn hL (contDiffOn_const (c := (1 : ℂ)))
    have hψ1 : ψ1.traceZero = 1 := H1R1.exp_traceZero (-1) (by simp)
    have hψ20 : ψ2.traceZero = 1 := H1R2.ofContDiffOn_traceZero hL _
    have hψ2L : ψ2.traceL = 1 := H1R2.ofContDiffOn_traceL hL _
    let ψ : H1Graph L := H1Graph.mk ψ1 ψ2 (hψ1.trans hψ20.symm) (hψ1.trans hψ2L.symm)
    have hψ := hw ψ
    dsimp only [ψ] at hψ
    simp only [opG_apply, L2Graph.inner_eq, derivL2L_edge1', derivL2L_edge2', toL2L_edge1',
      toL2L_edge2', H1Graph.edge1_mk, H1Graph.edge2_mk, H1Graph.trace_mk] at hψ
    rw [hψ1, map_one, mul_one, mul_one] at hψ
    have hibp1 := ibp_H1R1' ψ1 w1'
    have hibp2 := ibp_H1R2' hL ψ2 w2'
    rw [hψ1, map_one, hw1_valL, hw1_derivL, inner_add_right, inner_smul_right] at hibp1
    rw [hψ2L, hψ20, map_one, one_mul, one_mul, hw2_valL, hw2_derivL, inner_add_right,
      inner_smul_right] at hibp2
    linear_combination hψ + hibp1 + hibp2

/-- **Lemma 3.3(3) (`\label{UI02}`)**: explicit solution of $(\mathcal{A}_\alpha - z) U =
(f, g)$ for $(f, g) \in H^1(\mathcal{R}) \times L^2(\mathcal{R})$ and $z \in \mathbb{C}^+$. -/
theorem opGEquiv_symm_tadpoleOp {α L : ℝ} [Fact (0 < L)] (hα : 0 ≤ α) {z : ℂ} (hz : 0 < z.re)
    (f : H1Graph L) (g : L2Graph L) :
    let uH := (opGEquiv hα hz (L := L)).symm
      (l2ToHMinus1L L (z • H1Graph.toL2L L f + g) + ((α : ℂ) * f.trace) • deltaVertex L)
    let vH := f + z • uH
    let U : EnergySpace L := EnergySpace.mk (H1Graph.toHatH1 L uH) (H1Graph.toL2L L vH)
    ∃ hU : U ∈ (tadpoleOp α L).domain,
      tadpoleOp α L ⟨U, hU⟩ - z • U = EnergySpace.mk (H1Graph.toHatH1 L f) g := by
  intro uH vH U
  obtain ⟨u1', u2', hu1, hu2, hd1, hd2, hbc⟩ :=
    opGEquiv_symm_helmholtz hα hz (z • H1Graph.toL2L L f + g) ((α : ℂ) * f.trace)
  change u1'.val = uH.edge1.deriv at hu1
  change u2'.val = uH.edge2.deriv at hu2
  have hu1_eq : u1'.val = (HatH1Graph.derivLM L U.first).edge1 := by
    rw [EnergySpace.first_mk, H1Graph.derivLM_toHatH1, H1Graph.derivL2L_edge1, hu1]
  have hu2_eq : u2'.val = (HatH1Graph.derivLM L U.first).edge2 := by
    rw [EnergySpace.first_mk, H1Graph.derivLM_toHatH1, H1Graph.derivL2L_edge2, hu2]
  have hTrans : TransmissionCond α u1' u2' vH := by
    rw [transmissionCond_iff, show vH = f + z • uH from rfl, H1Graph.trace_add,
      H1Graph.trace_smul, smul_eq_mul]
    linear_combination hbc
  have hU : U ∈ (tadpoleOp α L).domain := by
    rw [mem_tadpoleOp_domain_iff]
    exact ⟨vH, u1', u2', rfl, hu1_eq, hu2_eq, hTrans⟩
  refine ⟨hU, ?_⟩
  rw [tadpoleOp_apply_eq hU rfl hu1_eq hu2_eq]
  refine EnergySpace.ext ?_ ?_
  · rw [EnergySpace.first_sub, EnergySpace.first_smul, EnergySpace.first_mk, EnergySpace.first_mk,
      EnergySpace.first_mk, show vH = f + z • uH from rfl, map_add, map_smul]; abel
  · rw [EnergySpace.second_sub, EnergySpace.second_smul, EnergySpace.second_mk,
      EnergySpace.second_mk, EnergySpace.second_mk]
    refine L2Graph.ext ?_ ?_
    · rw [L2Graph.edge1_sub, L2Graph.edge1_smul, L2Graph.edge1_mk, show vH = f + z • uH from rfl,
        map_add, map_smul, L2Graph.edge1_add, L2Graph.edge1_smul, toL2L_edge1', toL2L_edge1']
      rw [L2Graph.edge1_add, L2Graph.edge1_smul, toL2L_edge1'] at hd1
      have hd1' : H1R1.derivL u1' =
          z ^ 2 • H1R1.valL uH.edge1 + (z • H1R1.valL f.edge1 + g.edge1) := by
        dsimp only [uH]
        rw [H1R1.derivL_apply, H1R1.valL_apply]
        exact (eq_add_of_sub_eq hd1).trans (add_comm _ _)
      rw [hd1', smul_add, smul_smul, pow_two]
      abel
    · rw [L2Graph.edge2_sub, L2Graph.edge2_smul, L2Graph.edge2_mk, show vH = f + z • uH from rfl,
        map_add, map_smul, L2Graph.edge2_add, L2Graph.edge2_smul, toL2L_edge2', toL2L_edge2']
      rw [L2Graph.edge2_add, L2Graph.edge2_smul, toL2L_edge2'] at hd2
      have hd2' : H1R2.derivL L u2' =
          z ^ 2 • H1R2.valL L uH.edge2 + (z • H1R2.valL L f.edge2 + g.edge2) := by
        dsimp only [uH]
        rw [H1R2.derivL_apply, H1R2.valL_apply]
        exact (eq_add_of_sub_eq hd2).trans (add_comm _ _)
      rw [hd2', smul_add, smul_smul, pow_two]
      abel

/-! ### 3. Resolvent Set $\mathbb{C}^+ \subset \rho(\mathcal{A}_\alpha)$ and Bound (Cor. 3.4) -/

/-- Dissipative lower bound $\mathrm{Re}\, z \cdot \|U\| \le \|(z - \mathcal{A}_\alpha) U\|$
for $\alpha \ge 0$ and $\mathrm{Re}\, z > 0$. -/
theorem re_mul_norm_le_smul_sub_tadpoleOp {α L : ℝ} [Fact (0 < L)] (hα : 0 ≤ α)
    {z : ℂ} (_hz : 0 < z.re) (U : (tadpoleOp α L).domain) :
    z.re * ‖(U : EnergySpace L)‖ ≤ ‖z • (U : EnergySpace L) - tadpoleOp α L U‖ := by
  by_cases hU0 : (U : EnergySpace L) = 0
  · simp [hU0]
  have hpos : 0 < ‖(U : EnergySpace L)‖ := norm_pos_iff.2 hU0
  have h1 : (⟪z • (U : EnergySpace L), (U : EnergySpace L)⟫_ℂ).re =
      z.re * ‖(U : EnergySpace L)‖ ^ 2 := by
    rw [inner_smul_left, inner_self_eq_norm_sq_to_K]
    rw [show (starRingEnd ℂ z * _ : ℂ) = starRingEnd ℂ z * ((‖(U : EnergySpace L)‖ ^ 2 : ℝ) : ℂ)
      by norm_cast]
    rw [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have h2 : (⟪tadpoleOp α L U, (U : EnergySpace L)⟫_ℂ).re =
      -α * ‖(domVH U).trace‖ ^ 2 := by
    rw [inner_tadpoleOp_self U, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.sub_re,
      Complex.ofReal_re]
    have h0 : ((-2 : ℂ) * Complex.I *
        (((((⟪(HatH1Graph.derivLM L (U : EnergySpace L).first).edge1,
            (H1Graph.derivL2L L (domVH U)).edge1⟫_ℂ).im : ℝ) : ℂ) +
          (((⟪(HatH1Graph.derivLM L (U : EnergySpace L).first).edge2,
            (H1Graph.derivL2L L (domVH U)).edge2⟫_ℂ).im : ℝ) : ℂ)))).re = 0 := by
      rw [← Complex.ofReal_add]; simp [Complex.mul_re]
    rw [h0, zero_sub, neg_mul]
  have hre : z.re * ‖(U : EnergySpace L)‖ ^ 2 ≤
      (⟪z • (U : EnergySpace L) - tadpoleOp α L U, (U : EnergySpace L)⟫_ℂ).re := by
    rw [inner_sub_left, Complex.sub_re, h1, h2]
    nlinarith [sq_nonneg ‖(domVH U).trace‖]
  have hcs : (⟪z • (U : EnergySpace L) - tadpoleOp α L U, (U : EnergySpace L)⟫_ℂ).re ≤
      ‖z • (U : EnergySpace L) - tadpoleOp α L U‖ * ‖(U : EnergySpace L)‖ :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  have hmul : z.re * ‖(U : EnergySpace L)‖ ^ 2 ≤
      ‖z • (U : EnergySpace L) - tadpoleOp α L U‖ * ‖(U : EnergySpace L)‖ := hre.trans hcs
  nlinarith

private theorem existsUnique_smul_sub_tadpoleOp {α L : ℝ} [Fact (0 < L)] (hα : 0 ≤ α)
    {z : ℂ} (hz : 0 < z.re) (Y : EnergySpace L) :
    ∃! U : (tadpoleOp α L).domain, z • (U : EnergySpace L) - tadpoleOp α L U = Y := by
  have hd_sub : ∀ U₁ U₂ : (tadpoleOp α L).domain,
      z • (U₁ : EnergySpace L) - tadpoleOp α L U₁ =
        z • (U₂ : EnergySpace L) - tadpoleOp α L U₂ → U₁ = U₂ := by
    intro U₁ U₂ h12
    have hbd := re_mul_norm_le_smul_sub_tadpoleOp hα hz (U₁ - U₂)
    have h0 : z • ((U₁ - U₂ : (tadpoleOp α L).domain) : EnergySpace L) -
        tadpoleOp α L (U₁ - U₂) = 0 := by
      have hdiff : z • ((U₁ - U₂ : (tadpoleOp α L).domain) : EnergySpace L) -
          tadpoleOp α L (U₁ - U₂) =
          (z • (U₁ : EnergySpace L) - tadpoleOp α L U₁) -
            (z • (U₂ : EnergySpace L) - tadpoleOp α L U₂) := by
        rw [Submodule.coe_sub, (tadpoleOp α L).map_sub, smul_sub]; abel
      rw [hdiff, h12, sub_self]
    rw [h0, norm_zero] at hbd
    have hn0 : ‖((U₁ - U₂ : (tadpoleOp α L).domain) : EnergySpace L)‖ = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hbd hz) (norm_nonneg _)
    exact sub_eq_zero.1 (Subtype.ext (norm_eq_zero.1 hn0))
  have hdense : ∀ n : ℕ, ∃ U : (tadpoleOp α L).domain,
      ‖(z • (U : EnergySpace L) - tadpoleOp α L U) - Y‖ < 1 / ((n : ℝ) + 1) := by
    intro n
    have hd := h1Graph_prod_l2Graph_dense L
    rw [Metric.dense_iff] at hd
    obtain ⟨W, hW_ball, f, hfW⟩ := hd (-Y) (1 / ((n : ℝ) + 1)) (by positivity)
    let uH := (opGEquiv hα hz (L := L)).symm
      (l2ToHMinus1L L (z • H1Graph.toL2L L f + W.second) + ((α : ℂ) * f.trace) • deltaVertex L)
    let vH := f + z • uH
    let U₀ : EnergySpace L := EnergySpace.mk (H1Graph.toHatH1 L uH) (H1Graph.toL2L L vH)
    obtain ⟨hU, hA⟩ := opGEquiv_symm_tadpoleOp hα hz f W.second
    refine ⟨⟨U₀, hU⟩, ?_⟩
    have hW_eq : EnergySpace.mk (H1Graph.toHatH1 L f) W.second = W :=
      EnergySpace.ext (by rw [EnergySpace.first_mk, hfW]) (by rw [EnergySpace.second_mk])
    rw [hW_eq] at hA
    have hsub : (z • U₀ - tadpoleOp α L ⟨U₀, hU⟩) - Y = -(W - (-Y)) := by
      have hA' : z • U₀ - tadpoleOp α L ⟨U₀, hU⟩ = -W :=
        (neg_sub (tadpoleOp α L ⟨U₀, hU⟩) (z • U₀)).symm.trans (congrArg Neg.neg hA)
      rw [hA']; abel
    rw [hsub, norm_neg]
    simpa [dist_eq_norm] using hW_ball
  choose U hU_approx using hdense
  let y : ℕ → EnergySpace L := fun n ↦ z • (U n : EnergySpace L) - tadpoleOp α L (U n)
  have hy_lim : Tendsto y atTop (𝓝 Y) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
    exact (hU_approx n).trans_le hle |>.trans hN
  have hU_cauchy : CauchySeq fun n ↦ (U n : EnergySpace L) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hyc := hy_lim.cauchySeq
    rw [Metric.cauchySeq_iff] at hyc
    obtain ⟨N, hN⟩ := hyc (z.re * ε) (mul_pos hz hε)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hbd := re_mul_norm_le_smul_sub_tadpoleOp hα hz (U m - U n)
    have hsub : z • ((U m - U n : (tadpoleOp α L).domain) : EnergySpace L) -
        tadpoleOp α L (U m - U n) = y m - y n := by
      dsimp only [y]; rw [Submodule.coe_sub, (tadpoleOp α L).map_sub, smul_sub]; abel
    rw [hsub] at hbd
    have hdist : ‖y m - y n‖ < z.re * ε := by simpa [dist_eq_norm] using hN m hm n hn
    rw [dist_eq_norm, ← Submodule.coe_sub]
    nlinarith
  obtain ⟨U₀, hU₀_lim⟩ := cauchySeq_tendsto_of_complete hU_cauchy
  have hAU_lim : Tendsto (fun n ↦ tadpoleOp α L (U n)) atTop (𝓝 (z • U₀ - Y)) := by
    have heq : (fun n ↦ tadpoleOp α L (U n)) = fun n ↦ z • (U n : EnergySpace L) - y n := by
      ext1 n; dsimp only [y]; abel
    rw [heq]
    exact (tendsto_const_nhds.smul hU₀_lim).sub hy_lim
  have hmem_graph : (U₀, z • U₀ - Y) ∈ (tadpoleOp α L).graph :=
    (isClosed_tadpoleOp).mem_of_tendsto (hU₀_lim.prodMk_nhds hAU_lim)
      (Filter.Eventually.of_forall fun n ↦ (tadpoleOp α L).mem_graph_iff.2 ⟨U n, rfl, rfl⟩)
  obtain ⟨W, hW1, hW2⟩ := (tadpoleOp α L).mem_graph_iff.1 hmem_graph
  refine ⟨W, ?_, fun W' hW' ↦ hd_sub W' W (hW'.trans ?_.symm)⟩
  · dsimp only; rw [hW1, hW2]; exact sub_sub_cancel _ _
  · rw [hW1, hW2]; exact (sub_sub_cancel _ _).symm

/-- **Corollary 3.4 (`\label{Res}`)**: $\mathbb{C}^+ \subset \rho(\mathcal{A}_\alpha)$ for
$\alpha \ge 0$. -/
theorem mem_resolventSet_of_re_pos {α L : ℝ} [Fact (0 < L)] (hα : 0 ≤ α)
    {z : ℂ} (hz : 0 < z.re) : z ∈ (tadpoleOp α L).resolventSet := by
  let e := LinearEquiv.ofBijective
    { toFun := fun U : (tadpoleOp α L).domain ↦ z • (U : EnergySpace L) - tadpoleOp α L U
      map_add' := fun U₁ U₂ ↦ by
        rw [Submodule.coe_add, (tadpoleOp α L).map_add, smul_add]; abel
      map_smul' := fun c U ↦ by
        rw [Submodule.coe_smul, (tadpoleOp α L).map_smul, RingHom.id_apply, smul_comm, smul_sub] }
    ⟨fun U₁ U₂ h ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk] at h
      exact (existsUnique_smul_sub_tadpoleOp hα hz
        (z • (U₁ : EnergySpace L) - tadpoleOp α L U₁)).unique rfl h.symm,
     fun Y ↦ (existsUnique_smul_sub_tadpoleOp hα hz Y).exists⟩
  let R : EnergySpace L →L[ℂ] EnergySpace L := LinearMap.mkContinuous
    ((tadpoleOp α L).domain.subtype.comp e.symm.toLinearMap) (1 / z.re) fun Y ↦ by
      dsimp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
        Submodule.coe_subtype]
      have hbd := re_mul_norm_le_smul_sub_tadpoleOp hα hz (e.symm Y)
      have he : z • ((e.symm Y : (tadpoleOp α L).domain) : EnergySpace L) -
          tadpoleOp α L (e.symm Y) = Y := e.apply_symm_apply Y
      rw [he] at hbd
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hz]; linarith
  refine LinearPMap.IsResolventAt.mem_resolventSet (R := R) ⟨?_, ?_, ?_⟩
  · intro Y; exact (e.symm Y).2
  · intro Y
    have he := e.apply_symm_apply Y
    change z • ((e.symm Y : (tadpoleOp α L).domain) : EnergySpace L) -
      tadpoleOp α L (e.symm Y) = Y at he
    exact he
  · intro U
    have hinv : e.symm (z • (U : EnergySpace L) - tadpoleOp α L U) = U := e.symm_apply_apply U
    exact congrArg Subtype.val hinv

/-- **Corollary 3.4 (`\label{0000}`)**:
$\|(\mathcal{A}_\alpha - z)^{-1}\| \le (\mathrm{Re}\, z)^{-1}$
on $\mathbb{C}^+$ for $\alpha \ge 0$. -/
theorem norm_resolvent_le_of_re_pos {α L : ℝ} [Fact (0 < L)] (hα : 0 ≤ α)
    {z : ℂ} (hz : 0 < z.re) : ‖(tadpoleOp α L).resolvent z‖ ≤ 1 / z.re := by
  have hres := mem_resolventSet_of_re_pos (L := L) hα hz
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun Y ↦ ?_
  have hU := LinearPMap.resolvent_mem_domain hres Y
  have hbd := re_mul_norm_le_smul_sub_tadpoleOp hα hz ⟨_, hU⟩
  rw [LinearPMap.smul_sub_apply_resolvent hres Y] at hbd
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hz]; linarith

end Papers.arxiv_2404_18295

