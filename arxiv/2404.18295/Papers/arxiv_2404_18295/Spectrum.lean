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

public import PaperLib.Analysis.UnboundedOperator.EssentialSpectrum
public import Papers.arxiv_2404_18295.PointSpectrum
public import Papers.arxiv_2404_18295.Resolvent
import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.Normed.Operator.Resolvent.Spectrum

/-! # Full Spectrum, Continuous Spectrum, and Discrete Spectrum (Theorem 2.1)
Sec. 2 & 3 (`main.tex` L298–318, L589–920) of `arXiv:2404.18295v1`:
- **Theorem 2.1 (`\label{Intr}`)**: Complete spectral characterization for $\alpha \ge 0$:
  1. $\sigma_p(\mathcal{A}_\alpha) = \Sigma_p \cup \Sigma_{p,\alpha}$ (`pointSpectrum_eq`).
  2. $\sigma_c(\mathcal{A}_\alpha) = i\mathbb{R} \setminus \Sigma_p$ (`continuousSpectrum_eq`).
  3. $\sigma(\mathcal{A}_\alpha) = i\mathbb{R} \cup \Sigma_{p,\alpha} = i\mathbb{R} \cup
     \sigma_p(\mathcal{A}_\alpha)$ (`spectrum_eq`, `spectrum_eq_imAxis_union_pointSpectrum`).
  4. $i\mathbb{R} \subset \sigma_{\mathrm{W}}(\mathcal{A}_\alpha)$, $\sigma_d(\mathcal{A}_\alpha) =
     \Sigma_{p,\alpha}$, and $\sigma_{\mathrm{ess}}(\mathcal{A}_\alpha) = i\mathbb{R}$.
Uses standard Lean axioms. Source discrepancies: None. -/

public noncomputable section
namespace Papers.arxiv_2404_18295
open MeasureTheory Set Filter TopologicalSpace TauCeti
open scoped InnerProductSpace Topology

/-! ### 1. Full Spectrum Characterization (Theorem 2.1) -/

/-- Embedded eigenvalues $\Sigma_p$ lie on the imaginary axis $i\mathbb{R}$. -/
theorem sigmaP_subset_imAxis (L : ℝ) :
    sigmaP L ⊆ Set.range fun lam : ℝ ↦ (lam : ℂ) * Complex.I := by
  rintro z hz
  obtain ⟨n, _, rfl⟩ := mem_sigmaP_iff.1 hz
  exact ⟨2 * Real.pi * (n : ℝ) / L, (zP_def L n).symm⟩

/-- Discrete eigenvalues $\Sigma_{p,\alpha}$ lie strictly in the open left half-plane and are
disjoint from $i\mathbb{R}$. -/
theorem disjoint_imAxis_sigmaPAlpha {α L : ℝ} (hL : 0 < L) :
    Disjoint (Set.range fun lam : ℝ ↦ (lam : ℂ) * Complex.I) (sigmaPAlpha α L) := by
  refine Set.disjoint_left.2 ?_
  rintro z ⟨lam, rfl⟩ hz
  obtain ⟨hα, n, hzn⟩ := mem_sigmaPAlpha_iff.1 hz
  have hre : (((lam : ℂ) * Complex.I)).re = (zPAlpha α L n).re := congrArg Complex.re hzn.symm
  have hneg := zPAlpha_re_neg hL hα n
  simp at hre
  linarith

/-- **Theorem 2.1 (`\label{Intr}`, spectrum identity)**:
$\sigma(\mathcal{A}_\alpha) = i\mathbb{R} \cup \Sigma_{p,\alpha}$ for $\alpha \ge 0$. -/
theorem spectrum_eq {α L : ℝ} [Fact (0 < L)] (hα : 0 ≤ α) :
    (tadpoleOp α L).spectrum =
      (Set.range fun lam : ℝ ↦ (lam : ℂ) * Complex.I) ∪ sigmaPAlpha α L := by
  refine Set.Subset.antisymm ?_ ?_
  · intro z hz
    rw [LinearPMap.mem_spectrum_iff] at hz
    rcases lt_trichotomy z.re 0 with hzlt | hzeq | hzgt
    · right
      by_contra hnot
      exact hz (mem_resolventSet_left hα (mem_leftHalfPlaneReg_iff.2 ⟨hzlt, hnot⟩))
    · left
      refine ⟨z.im, Complex.ext ?_ ?_⟩ <;> simp [hzeq]
    · exact absurd (mem_resolventSet_of_re_pos hα hzgt) hz
  · rintro z (⟨lam, rfl⟩ | hz)
    · exact imAxis_subset_spectrum α L lam
    · refine (tadpoleOp α L).pointSpectrum_subset_spectrum ?_
      rw [pointSpectrum_eq hα]
      exact Or.inr hz

/-- **Theorem 2.1 (`\label{Intr}`)**:
$\sigma(\mathcal{A}_\alpha) = i\mathbb{R} \cup \sigma_p(\mathcal{A}_\alpha)$ for $\alpha \ge 0$. -/
theorem spectrum_eq_imAxis_union_pointSpectrum {α L : ℝ} [Fact (0 < L)] (hα : 0 ≤ α) :
    (tadpoleOp α L).spectrum =
      (Set.range fun lam : ℝ ↦ (lam : ℂ) * Complex.I) ∪ (tadpoleOp α L).pointSpectrum := by
  rw [spectrum_eq hα, pointSpectrum_eq hα, ← Set.union_assoc,
    Set.union_eq_self_of_subset_right (sigmaP_subset_imAxis L)]

/-! ### 2. Kernel of $\mathcal{A}_{-\alpha} - i\lambda$ on $i\mathbb{R} \setminus \Sigma_p$ -/

private theorem h1r1_t0_add_s (a b : H1R1) : (a + b).traceZero = a.traceZero + b.traceZero := by
  change DotH1R1.traceZero (H1R1.toDotH1 (a + b)) = _; rw [map_add, map_add]; rfl
private theorem h1r1_t0_sub_s (a b : H1R1) : (a - b).traceZero = a.traceZero - b.traceZero := by
  change DotH1R1.traceZero (H1R1.toDotH1 (a - b)) = _; rw [map_sub, map_sub]; rfl
private theorem h1r1_t0_zero_s : (0 : H1R1).traceZero = 0 := by
  change DotH1R1.traceZero (H1R1.toDotH1 0) = 0; rw [map_zero, map_zero]
private theorem h1r2_t0_add_s {L : ℝ} (a b : H1R2 L) :
    (a + b).traceZero = a.traceZero + b.traceZero := by
  change DotH1R2.traceZero L (H1R2.toDotH1 L (a + b)) = _; rw [map_add, map_add]; rfl
private theorem h1r2_t0_sub_s {L : ℝ} (a b : H1R2 L) :
    (a - b).traceZero = a.traceZero - b.traceZero := by
  change DotH1R2.traceZero L (H1R2.toDotH1 L (a - b)) = _; rw [map_sub, map_sub]; rfl
private theorem h1r2_tL_add_s {L : ℝ} (a b : H1R2 L) :
    (a + b).traceL = a.traceL + b.traceL := by
  change DotH1R2.traceL L (H1R2.toDotH1 L (a + b)) = _; rw [map_add, map_add]; rfl
private theorem h1r2_tL_sub_s {L : ℝ} (a b : H1R2 L) :
    (a - b).traceL = a.traceL - b.traceL := by
  change DotH1R2.traceL L (H1R2.toDotH1 L (a - b)) = _; rw [map_sub, map_sub]; rfl
private theorem toL2L_edge1_s {L : ℝ} (x : H1Graph L) :
    (H1Graph.toL2L L x).edge1 = H1R1.valL x.edge1 :=
  (H1Graph.toL2L_edge1 x).trans (H1R1.valL_apply x.edge1).symm
private theorem toL2L_edge2_s {L : ℝ} (x : H1Graph L) :
    (H1Graph.toL2L L x).edge2 = H1R2.valL L x.edge2 :=
  (H1Graph.toL2L_edge2 x).trans (H1R2.valL_apply x.edge2).symm
private theorem derivL2L_edge1_s {L : ℝ} (x : H1Graph L) :
    (H1Graph.derivL2L L x).edge1 = H1R1.derivL x.edge1 :=
  (H1Graph.derivL2L_edge1 x).trans (H1R1.derivL_apply x.edge1).symm
private theorem derivL2L_edge2_s {L : ℝ} (x : H1Graph L) :
    (H1Graph.derivL2L L x).edge2 = H1R2.derivL L x.edge2 :=
  (H1Graph.derivL2L_edge2 x).trans (H1R2.derivL_apply x.edge2).symm

private theorem h1r2_contRep_add_s {L : ℝ} (hL : 0 < L) (a b : H1R2 L) {x : ℝ}
    (hx : x ∈ Icc 0 L) : (a + b).contRep x = a.contRep x + b.contRep x := by
  refine ((a + b).contRep_unique hL ((a.continuousOn_contRep hL).add (b.continuousOn_contRep hL))
    ?_ hx).symm
  rw [EdgeHm.val_add]
  exact (Lp.coeFn_add (E := ℂ) (p := 2) a.val b.val).trans
    ((a.ae_eq_contRep hL).add (b.ae_eq_contRep hL))

private theorem h1r2_contRep_sub_s {L : ℝ} (hL : 0 < L) (a b : H1R2 L) {x : ℝ}
    (hx : x ∈ Icc 0 L) : (a - b).contRep x = a.contRep x - b.contRep x := by
  refine ((a - b).contRep_unique hL ((a.continuousOn_contRep hL).sub (b.continuousOn_contRep hL))
    ?_ hx).symm
  rw [EdgeHm.val_sub]
  exact (Lp.coeFn_sub (E := ℂ) (p := 2) a.val b.val).trans
    ((a.ae_eq_contRep hL).sub (b.ae_eq_contRep hL))

private theorem eigen_zero_eq_zero_s {α L : ℝ} [Fact (0 < L)] (U : (tadpoleOp α L).domain)
    (hEig : tadpoleOp α L U = 0) : (U : EnergySpace L) = 0 := by
  have hL : 0 < L := Fact.out
  obtain ⟨vH, u1', u2', hv, hu1, hu2, _, hAU⟩ := tadpoleOp_exists U
  rw [hEig] at hAU
  have hf := congrArg EnergySpace.first hAU
  rw [EnergySpace.first_zero, EnergySpace.first_mk, eq_comm] at hf
  have hv0 : vH = 0 := H1Graph.toHatH1_injective hL (hf.trans (map_zero _).symm)
  have hs := congrArg EnergySpace.second hAU
  rw [EnergySpace.second_zero, EnergySpace.second_mk, eq_comm] at hs
  have hu1d : u1'.deriv = 0 := by rw [← H1R1.derivL_apply]; exact congrArg L2Graph.edge1 hs
  have hu2d : u2'.deriv = 0 := by rw [← H1R2.derivL_apply]; exact congrArg L2Graph.edge2 hs
  have hu1z : u1' = 0 :=
    h1r1_eq_zero_of_deriv_eq_smul_re_nonneg u1' (μ := (0 : ℂ)) (by simp) (by simp [hu1d])
  have hu2c : ∀ x ∈ Icc 0 L, u2'.contRep x = u2'.traceZero := fun x hx ↦ by
    simpa using h1r2_eq_traceZero_mul_exp hL u2' 0 (by simp [hu2d]) x hx
  have hint : ∫ t in (0 : ℝ)..L, (u2'.val : ℝ → ℂ) t = 0 := by
    rw [hu2]
    exact (mem_zeroMeanL2GraphSubmodule_iff hL).1 (by
      rw [← HatH1Graph.derivLIE_apply]
      exact (HatH1Graph.derivLIE L (U : EnergySpace L).first).2)
  have hint2 : ∫ t in (0 : ℝ)..L, (u2'.val : ℝ → ℂ) t = L * u2'.traceZero := by
    rw [intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo]
    refine (setIntegral_congr_ae (g := fun _ ↦ u2'.traceZero) measurableSet_Ioo
      (((ae_restrict_iff' measurableSet_Ioo).1 (u2'.ae_eq_contRep hL)).mono fun x hx hmem ↦ by
        rw [hx hmem, hu2c x (Ioo_subset_Icc_self hmem)])).trans ?_
    rw [setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hL.le,
      Complex.real_smul]
  have ht0 : u2'.traceZero = 0 :=
    (mul_eq_zero.1 (hint2.symm.trans hint)).resolve_left (Complex.ofReal_ne_zero.2 hL.ne')
  have hu2z : u2' = 0 := h1r2_eq_zero_of_traceZero_zero hL u2' 0 (by simp [hu2d]) ht0
  have hfir : (U : EnergySpace L).first = 0 := by
    apply (HatH1Graph.derivLIE L).injective; apply Subtype.ext
    rw [HatH1Graph.derivLIE_apply, map_zero, ZeroMemClass.coe_zero]
    refine L2Graph.ext ?_ ?_
    · rw [← hu1, hu1z, EdgeHm.val_zero, L2Graph.edge1_zero]; rfl
    · rw [← hu2, hu2z, EdgeHm.val_zero, L2Graph.edge2_zero]; rfl
  have hsec : (U : EnergySpace L).second = 0 := by rw [← hv, hv0, map_zero]
  exact EnergySpace.ext hfir hsec

private theorem exp_mul_L_ne_one_of_imAxis_not_sigmaP {L : ℝ} (hL : 0 < L) {lam : ℝ}
    (hlam0 : lam ≠ 0) (hnot : ((lam : ℂ) * Complex.I) ∉ sigmaP L) :
    Complex.exp (((lam : ℂ) * Complex.I) * L) ≠ 1 := by
  intro hexp
  rw [Complex.exp_eq_one_iff] at hexp
  obtain ⟨n, hn⟩ := hexp
  apply hnot
  refine mem_sigmaP_iff.2 ⟨n, fun hn0 ↦ hlam0 ?_, ?_⟩
  · rw [hn0, Int.cast_zero, zero_mul] at hn
    have hm := mul_eq_zero.1 hn |>.resolve_right (Complex.ofReal_ne_zero.2 hL.ne')
    exact_mod_cast (mul_eq_zero.1 hm).resolve_right Complex.I_ne_zero
  · apply mul_right_cancel₀ (Complex.ofReal_ne_zero.2 hL.ne')
    rw [hn, zP_def]; push_cast; field_simp [hL.ne']

private theorem eigen_imAxis_neg_alpha_eq_zero {α L : ℝ} [Fact (0 < L)] (hα : 0 ≤ α)
    {lam : ℝ} (hnot : ((lam : ℂ) * Complex.I) ∉ sigmaP L)
    {G : (tadpoleOp (-α) L).domain}
    (hEig : tadpoleOp (-α) L G = ((lam : ℂ) * Complex.I) • (G : EnergySpace L)) :
    (G : EnergySpace L) = 0 := by
  have hL : 0 < L := Fact.out
  let z : ℂ := (lam : ℂ) * Complex.I
  by_cases hlam : lam = 0
  · subst hlam
    have h0 : tadpoleOp (-α) L G = 0 := by simpa [z] using hEig
    exact eigen_zero_eq_zero_s G h0
  have hz : z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 hlam) Complex.I_ne_zero
  have hzre : 0 ≤ z.re := by simp [z]
  have hev_ne1 : Complex.exp (z * L) ≠ 1 := exp_mul_L_ne_one_of_imAxis_not_sigmaP hL hlam hnot
  have hfac_ne : ((3 - (α : ℂ)) * Complex.exp (z * L) - (1 + (α : ℂ))) ≠ 0 := by
    intro h0
    have heq : (3 - (α : ℂ)) * Complex.exp (z * L) = 1 + (α : ℂ) := sub_eq_zero.1 h0
    by_cases ha1 : α = 1
    · subst ha1
      push_cast at heq
      have h2e : (2 : ℂ) * (Complex.exp (z * L) - 1) = 0 := by linear_combination heq
      exact hev_ne1 (sub_eq_zero.1 ((mul_eq_zero.1 h2e).resolve_left two_ne_zero))
    · have hnorm := congrArg (‖·‖) heq
      have hexp1 : ‖Complex.exp (z * L)‖ = 1 := by
        rw [Complex.norm_exp]; simp [z, Complex.mul_re]
      rw [norm_mul, hexp1, mul_one,
        show (3 : ℂ) - (α : ℂ) = ((3 - α : ℝ) : ℂ) by push_cast; rfl,
        show (1 : ℂ) + (α : ℂ) = ((1 + α : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_of_nonneg (by linarith)] at hnorm
      rcases abs_cases (3 - α) with ⟨ha, _⟩ | ⟨ha, _⟩
      · exact ha1 (by linarith)
      · linarith
  obtain ⟨vH, u1', u2', hv, hu1, hu2, hT, hAG⟩ := tadpoleOp_exists G
  rw [hEig] at hAG
  have hHat : H1Graph.toHatH1 L vH = z • (G : EnergySpace L).first := by
    have h := congrArg EnergySpace.first hAG
    rw [EnergySpace.first_smul, EnergySpace.first_mk] at h
    exact h.symm
  have hDeriv := congrArg (HatH1Graph.derivLM L) hHat
  rw [H1Graph.derivLM_toHatH1, map_smul] at hDeriv
  have hL2 : L2Graph.mk (H1R1.derivL u1') (H1R2.derivL L u2') = z • H1Graph.toL2L L vH := by
    have h := congrArg EnergySpace.second hAG
    rw [EnergySpace.second_smul, EnergySpace.second_mk, ← hv] at h
    exact h.symm
  have hv1d : vH.edge1.deriv = z • u1'.val := by
    have h := congrArg L2Graph.edge1 hDeriv
    rw [derivL2L_edge1_s, L2Graph.edge1_smul, ← hu1, H1R1.derivL_apply] at h; exact h
  have hv2d : vH.edge2.deriv = z • u2'.val := by
    have h := congrArg L2Graph.edge2 hDeriv
    rw [derivL2L_edge2_s, L2Graph.edge2_smul, ← hu2, H1R2.derivL_apply] at h; exact h
  have hu1d : u1'.deriv = z • vH.edge1.val := by
    have h := congrArg L2Graph.edge1 hL2
    rw [L2Graph.edge1_mk, L2Graph.edge1_smul, H1R1.derivL_apply, toL2L_edge1_s,
      H1R1.valL_apply] at h; exact h
  have hu2d : u2'.deriv = z • vH.edge2.val := by
    have h := congrArg L2Graph.edge2 hL2
    rw [L2Graph.edge2_mk, L2Graph.edge2_smul, H1R2.derivL_apply, toL2L_edge2_s,
      H1R2.valL_apply] at h; exact h
  have hwp1 : (vH.edge1 + u1').deriv = z • (vH.edge1 + u1').val := by
    rw [EdgeHm.deriv_add, EdgeHm.val_add, hv1d, hu1d, smul_add, add_comm]
  have hwm1 : (vH.edge1 - u1').deriv = (-z) • (vH.edge1 - u1').val := by
    rw [EdgeHm.deriv_sub, EdgeHm.val_sub, hv1d, hu1d, neg_smul, smul_sub]; abel
  have hwp0 : vH.edge1 + u1' = 0 := h1r1_eq_zero_of_deriv_eq_smul_re_nonneg _ hzre hwp1
  have htr1 : u1'.traceZero = -vH.trace := by
    have ht := congrArg H1R1.traceZero hwp0
    rw [h1r1_t0_add_s, h1r1_t0_zero_s, ← vH.trace_eq_edge1_traceZero] at ht
    exact eq_neg_of_add_eq_zero_right ht
  let wp := vH.edge2 + u2'
  let wm := vH.edge2 - u2'
  have hwp_rep := h1r2_eq_traceZero_mul_exp hL wp z (by
    rw [EdgeHm.deriv_add, EdgeHm.val_add, hv2d, hu2d, smul_add, add_comm])
  have hwm_rep := h1r2_eq_traceZero_mul_exp hL wm (-z) (by
    rw [EdgeHm.deriv_sub, EdgeHm.val_sub, hv2d, hu2d, neg_smul, smul_sub]; abel)
  let c₁ : ℂ := (1 / 2 : ℂ) * wp.traceZero
  let c₀ : ℂ := (1 / 2 : ℂ) * wm.traceZero
  have hv0 : vH.trace = c₀ + c₁ := by
    have h0 := h1r2_t0_add_s vH.edge2 u2'
    have h1 := h1r2_t0_sub_s vH.edge2 u2'
    rw [vH.trace_eq_edge2_traceZero]
    linear_combination -(h0 + h1) / 2
  have hvL : vH.trace = c₀ * Complex.exp (-z * L) + c₁ * Complex.exp (z * L) := by
    have h0 := h1r2_tL_add_s vH.edge2 u2'
    have h1 := h1r2_tL_sub_s vH.edge2 u2'
    have hw0 := hwp_rep L (right_mem_Icc.2 hL.le)
    have hw1 := hwm_rep L (right_mem_Icc.2 hL.le)
    rw [← H1R2.traceL_eq_contRep_L] at hw0 hw1
    rw [vH.trace_eq_edge2_traceL]
    linear_combination -(h0 + h1) / 2 + (hw0 + hw1) / 2
  have hu0 : u2'.traceZero = c₁ - c₀ := by
    have h0 := h1r2_t0_add_s vH.edge2 u2'
    have h1 := h1r2_t0_sub_s vH.edge2 u2'
    linear_combination -(h0 - h1) / 2
  have huL : u2'.traceL = c₁ * Complex.exp (z * L) - c₀ * Complex.exp (-z * L) := by
    have h0 := h1r2_tL_add_s vH.edge2 u2'
    have h1 := h1r2_tL_sub_s vH.edge2 u2'
    have hw0 := hwp_rep L (right_mem_Icc.2 hL.le)
    have hw1 := hwm_rep L (right_mem_Icc.2 hL.le)
    rw [← H1R2.traceL_eq_contRep_L] at hw0 hw1
    linear_combination -(h0 - h1) / 2 + (hw0 - hw1) / 2
  have hexp_inv : Complex.exp (z * L) * Complex.exp (-z * L) = 1 := by
    rw [← Complex.exp_add]; simp
  have hrel0 : (Complex.exp (z * L) - 1) * (c₀ - c₁ * Complex.exp (z * L)) = 0 := by
    dsimp only [c₀, c₁]
    linear_combination -(Complex.exp (z * L)) * (hv0 - hvL) +
      ((1 / 2 : ℂ) * wm.traceZero) * hexp_inv
  have hc0_eq : c₀ = c₁ * Complex.exp (z * L) :=
    sub_eq_zero.1 ((mul_eq_zero.1 hrel0).resolve_left (sub_ne_zero.2 hev_ne1))
  have hT_eq : c₁ * ((3 - (α : ℂ)) * Complex.exp (z * L) - (1 + (α : ℂ))) = 0 := by
    rw [transmissionCond_iff, htr1, hu0, huL, Complex.ofReal_neg] at hT
    dsimp only [c₀, c₁] at hc0_eq ⊢
    linear_combination -(hT + ((1 - (α : ℂ)) * hv0) +
      (2 - (α : ℂ) - Complex.exp (-z * L)) * hc0_eq) +
      ((1 / 2 : ℂ) * wp.traceZero) * hexp_inv
  have hc1 : c₁ = 0 := (mul_eq_zero.1 hT_eq).resolve_right hfac_ne
  have hc0 : c₀ = 0 := by rw [hc0_eq, hc1, zero_mul]
  have hvt : vH.trace = 0 := by rw [hv0, hc0, hc1, add_zero]
  have hu1t0 : u1'.traceZero = 0 := by rw [htr1, hvt, neg_zero]
  have hwmt : (vH.edge1 - u1').traceZero = 0 := by
    rw [h1r1_t0_sub_s, hu1t0, ← vH.trace_eq_edge1_traceZero, hvt, sub_zero]
  have hwm0 : vH.edge1 - u1' = 0 := by
    refine EdgeHm.ext_one <| Lp.ext <| (vH.edge1 - u1').ae_eq_contRep.trans ?_
    rw [EdgeHm.val_zero]
    refine EventuallyEq.trans ?_ (Lp.coeFn_zero (E := ℂ) (p := 2) _).symm
    exact (ae_restrict_mem isOpen_Ioi.measurableSet).mono fun x hx ↦ by
      rw [h1r1_eq_traceZero_mul_exp _ (-z) hwm1 x hx.le, hwmt, zero_mul]
      simp only [Pi.zero_apply]
  have hv1 : vH.edge1 = 0 := by
    have h2v : (2 : ℂ) • vH.edge1 = 0 := by
      calc (2 : ℂ) • vH.edge1 = vH.edge1 + vH.edge1 := two_smul ℂ vH.edge1
        _ = (vH.edge1 + u1') + (vH.edge1 - u1') := by abel
        _ = 0 + 0 := by rw [hwp0, hwm0]
        _ = 0 := add_zero 0
    exact (smul_eq_zero.1 h2v).resolve_left two_ne_zero
  have hv2 : vH.edge2 = 0 := by
    refine EdgeHm.ext_one <| Lp.ext <| (vH.edge2.ae_eq_contRep hL).trans ?_
    rw [EdgeHm.val_zero]
    refine EventuallyEq.trans ?_ (Lp.coeFn_zero (E := ℂ) (p := 2) _).symm
    exact (ae_restrict_mem isOpen_Ioo.measurableSet).mono fun x hx ↦ by
      have hsum : wp.contRep x + wm.contRep x = 2 * vH.edge2.contRep x := by
        dsimp only [wp, wm]
        rw [h1r2_contRep_add_s hL _ _ (Ioo_subset_Icc_self hx),
          h1r2_contRep_sub_s hL _ _ (Ioo_subset_Icc_self hx)]; ring
      have hwp0' : wp.contRep x = 0 := by
        rw [hwp_rep x (Ioo_subset_Icc_self hx)]
        have : wp.traceZero = 0 := by linear_combination 2 * hc1
        rw [this, zero_mul]
      have hwm0' : wm.contRep x = 0 := by
        rw [hwm_rep x (Ioo_subset_Icc_self hx)]
        have : wm.traceZero = 0 := by linear_combination 2 * hc0
        rw [this, zero_mul]
      have hmul2 : (2 : ℂ) * vH.edge2.contRep x = 0 := by linear_combination -hsum + hwp0' + hwm0'
      exact (mul_eq_zero.1 hmul2).resolve_left two_ne_zero
  have hv0 : vH = 0 := H1Graph.ext (hv1.trans H1Graph.edge1_zero.symm)
    (hv2.trans H1Graph.edge2_zero.symm)
  have hsec : (G : EnergySpace L).second = 0 := by rw [← hv, hv0, map_zero]
  have hfir : (G : EnergySpace L).first = 0 :=
    (smul_eq_zero.1 (by rw [← hHat, hv0, map_zero] : z • (G : EnergySpace L).first = 0)
      ).resolve_left hz
  exact EnergySpace.ext hfir hsec

/-! ### 3. Continuous, Discrete, and Non-Discrete Spectra (Theorem 2.1) -/

/-- **Theorem 2.1 (`\label{Intr}`, continuous spectrum)**:
For $\alpha \ge 0$, $\sigma_c(\mathcal{A}_\alpha) = i\mathbb{R} \setminus \Sigma_p$. -/
theorem continuousSpectrum_eq {α L : ℝ} [Fact (0 < L)] (hα : 0 ≤ α) :
    (tadpoleOp α L).continuousSpectrum =
      (Set.range fun lam : ℝ ↦ (lam : ℂ) * Complex.I) \ sigmaP L := by
  have hL : 0 < L := Fact.out
  ext z
  rw [LinearPMap.mem_continuousSpectrum_iff, Set.mem_sdiff, spectrum_eq hα, pointSpectrum_eq hα]
  constructor
  · rintro ⟨hz_spec, hz_npt, _⟩
    refine ⟨?_, fun hp ↦ hz_npt (Or.inl hp)⟩
    rcases hz_spec with h | h
    · exact h
    · exact absurd (Or.inr h) hz_npt
  · rintro ⟨⟨lam, rfl⟩, hnot⟩
    refine ⟨Or.inl ⟨lam, rfl⟩, ?_, ?_⟩
    · rintro (hp | hpa)
      · exact hnot hp
      · exact (Set.disjoint_left.1 (disjoint_imAxis_sigmaPAlpha (α := α) hL) ⟨lam, rfl⟩) hpa
    · let R := ((tadpoleOp α L).smulSub ((lam : ℂ) * Complex.I)).range
      change Dense (R : Set (EnergySpace L))
      rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
        eq_bot_iff]
      intro G hG
      rw [Submodule.mem_bot]
      have hG_orth : ∀ U : (tadpoleOp α L).domain,
          ⟪((lam : ℂ) * Complex.I) • (U : EnergySpace L) - tadpoleOp α L U, G⟫_ℂ = 0 := by
        intro U
        have hmem := hG _ ⟨U, rfl⟩
        rw [LinearPMap.smulSub_apply] at hmem
        exact hmem
      have hwadj : ∀ U : (tadpoleOp α L).domain,
          ⟪(starRingEnd ℂ ((lam : ℂ) * Complex.I)) • G, (U : EnergySpace L)⟫_ℂ =
            ⟪G, tadpoleOp α L U⟫_ℂ := by
        intro U
        rw [inner_smul_left, starRingEnd_self_apply]
        have hu := congrArg (starRingEnd ℂ) (hG_orth U)
        rw [map_zero, inner_conj_symm, inner_sub_right, inner_smul_right] at hu
        exact sub_eq_zero.1 hu
      have hGa : G ∈ (tadpoleOp α L).adjoint.domain :=
        LinearPMap.mem_adjoint_domain_of_exists _ ⟨_, hwadj⟩
      have hGa_eq : (tadpoleOp α L).adjoint ⟨G, hGa⟩ =
          (starRingEnd ℂ ((lam : ℂ) * Complex.I)) • G :=
        LinearPMap.adjoint_apply_eq dense_tadpoleOpDomain ⟨G, hGa⟩ hwadj
      have hGn : G ∈ (tadpoleOp (-α) L).domain := by
        rw [← tadpoleOp_adjoint_domain α L]; exact hGa
      have hG_eig : tadpoleOp (-α) L ⟨G, hGn⟩ = ((lam : ℂ) * Complex.I) • G := by
        have hle : (tadpoleOp α L).adjoint ≤ -(tadpoleOp (-α) L) := by
          rw [tadpoleOp_adjoint_eq]
        have hadj : (tadpoleOp α L).adjoint ⟨G, hGa⟩ = -(tadpoleOp (-α) L ⟨G, hGn⟩) :=
          hle.2 (x := ⟨G, hGa⟩) (y := ⟨G, hGn⟩) rfl
        have hstar : -(starRingEnd ℂ ((lam : ℂ) * Complex.I)) = (lam : ℂ) * Complex.I := by
          simp
        rw [hGa_eq] at hadj
        calc
          tadpoleOp (-α) L ⟨G, hGn⟩ = -(-(tadpoleOp (-α) L ⟨G, hGn⟩)) := (neg_neg _).symm
          _ = -((starRingEnd ℂ ((lam : ℂ) * Complex.I)) • G) := by rw [← hadj]
          _ = (-(starRingEnd ℂ ((lam : ℂ) * Complex.I))) • G := (neg_smul _ _).symm
          _ = ((lam : ℂ) * Complex.I) • G := by rw [hstar]
      exact eigen_imAxis_neg_alpha_eq_zero hα hnot hG_eig

/-- **Theorem 2.1 (discrete spectrum)**: For $\alpha \ge 0$, the discrete spectrum
$\sigma_d(\mathcal{A}_\alpha)$ equals $\Sigma_{p,\alpha}$. -/
theorem discreteSpectrum_eq {α L : ℝ} [Fact (0 < L)] (hα : 0 ≤ α) :
    (tadpoleOp α L).discreteSpectrum = sigmaPAlpha α L := by
  have hL : 0 < L := Fact.out
  ext z
  rw [LinearPMap.mem_discreteSpectrum_iff]
  constructor
  · rintro ⟨_, ⟨r, hr, hball⟩, hpt, _⟩
    rw [pointSpectrum_eq hα] at hpt
    rcases hpt with hp | hpa
    · obtain ⟨lam, rfl⟩ := sigmaP_subset_imAxis L hp
      let w : ℂ := ((lam + r / 2 : ℝ) : ℂ) * Complex.I
      have hw_ball : w ∈ Metric.ball ((lam : ℂ) * Complex.I) r := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hdiff : w - (lam : ℂ) * Complex.I = ((r / 2 : ℝ) : ℂ) * Complex.I := by
          dsimp only [w]; push_cast; ring
        rw [hdiff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
        linarith
      have hw_spec : w ∈ (tadpoleOp α L).spectrum := imAxis_subset_spectrum α L (lam + r / 2)
      have hweq : w = (lam : ℂ) * Complex.I := by
        have hm : w ∈ ({(lam : ℂ) * Complex.I} : Set ℂ) := hball ▸ ⟨hw_ball, hw_spec⟩
        exact hm
      have him := congrArg Complex.im hweq
      simp only [w, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
        Complex.I_re, mul_zero, add_zero] at him
      linarith
    · exact hpa
  · intro hz
    have hmem := (mem_sigmaPAlpha_iff.1 hz)
    obtain ⟨hα_rng, n, rfl⟩ := hmem
    have hω : 0 < decayRate α L := decayRate_pos hL hα_rng.1 hα_rng.2
    let r : ℝ := min (decayRate α L) (Real.pi / L)
    have hr : 0 < r := lt_min hω (div_pos Real.pi_pos hL)
    refine ⟨?_, ⟨r, hr, ?_⟩, ?_, ?_⟩
    · rw [spectrum_eq hα]; exact Or.inr hz
    · ext w
      simp only [Set.mem_inter_iff, Metric.mem_ball, dist_eq_norm, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hw_ball, hw_spec⟩
        rw [spectrum_eq hα] at hw_spec
        rcases hw_spec with ⟨lam, rfl⟩ | hw_pa
        · have hre : decayRate α L ≤ ‖((lam : ℂ) * Complex.I) - zPAlpha α L n‖ := by
            have h1 := Complex.abs_re_le_norm (((lam : ℂ) * Complex.I) - zPAlpha α L n)
            rw [Complex.sub_re, zPAlpha_re_eq] at h1
            simpa [abs_of_pos hω] using h1
          linarith [min_le_left (decayRate α L) (Real.pi / L)]
        · obtain ⟨_, m, rfl⟩ := mem_sigmaPAlpha_iff.1 hw_pa
          by_cases hmn : m = n
          · subst hmn; rfl
          · exfalso
            have hdiff : zPAlpha α L m - zPAlpha α L n =
                ((2 * Real.pi * ((m - n : ℤ) : ℝ) / L : ℝ) : ℂ) * Complex.I := by
              by_cases h3 : α < 3
              · rw [zPAlpha_lt_three h3, zPAlpha_lt_three h3]; push_cast; ring
              · have h3gt : 3 < α := lt_of_le_of_ne (not_lt.1 h3) hα_rng.2.symm
                rw [zPAlpha_gt_three h3gt, zPAlpha_gt_three h3gt]; push_cast; ring
            have hnorm : 2 * Real.pi / L ≤ ‖zPAlpha α L m - zPAlpha α L n‖ := by
              rw [hdiff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
                abs_div, abs_of_pos hL, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
              have h1 : (1 : ℝ) ≤ |((m - n : ℤ) : ℝ)| := by
                exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hmn)
              calc
                2 * Real.pi / L = 2 * Real.pi * 1 / L := by ring
                _ ≤ 2 * Real.pi * |((m - n : ℤ) : ℝ)| / L := by gcongr
            have hr2 : r ≤ Real.pi / L := min_le_right _ _
            have hhalf : Real.pi / L < 2 * Real.pi / L := by
              rw [show 2 * Real.pi / L = 2 * (Real.pi / L) by ring]
              linarith [div_pos Real.pi_pos hL]
            linarith
      · rintro rfl
        exact ⟨by simpa using hr, by rw [spectrum_eq hα]; exact Or.inr hz⟩
    · rw [pointSpectrum_eq hα]; exact Or.inr hz
    · let v₀ : (tadpoleOp α L).domain := eigenvectorSigmaPAlpha α L hα_rng n
      have hle : LinearMap.ker ((tadpoleOp α L).smulSub (zPAlpha α L n)) ≤
          Submodule.span ℂ {v₀} := by
        intro U hU
        rw [LinearMap.mem_ker, LinearPMap.smulSub_apply, sub_eq_zero] at hU
        obtain ⟨c, hc⟩ := eigenvector_eq_smul_sigmaPAlpha hα_rng n hU.symm
        exact Submodule.mem_span_singleton.2 ⟨c, Subtype.ext hc.symm⟩
      exact Submodule.finiteDimensional_of_le hle

/-- **Theorem 2.1 (non-discrete / essential spectrum)**:
For $\alpha \ge 0$, `(tadpoleOp α L).nonDiscreteSpectrum` equals $i\mathbb{R}$. -/
theorem nonDiscreteSpectrum_eq {α L : ℝ} [Fact (0 < L)] (hα : 0 ≤ α) :
    (tadpoleOp α L).nonDiscreteSpectrum =
      Set.range fun lam : ℝ ↦ (lam : ℂ) * Complex.I := by
  have hL : 0 < L := Fact.out
  rw [LinearPMap.nonDiscreteSpectrum_def, spectrum_eq hα, discreteSpectrum_eq hα,
    Set.union_sdiff_right, (disjoint_imAxis_sigmaPAlpha hL).sdiff_eq_left]

end Papers.arxiv_2404_18295
