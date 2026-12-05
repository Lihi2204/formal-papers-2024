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

public import PaperLib.Analysis.UnboundedOperator.ClosedRange
public import Papers.arxiv_2404_18295.GraphSpaces
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-! # The Wave Propagator $\mathcal{A}_\alpha$ on the Tadpole Graph
Sec. 2 (`main.tex` L253–282) and Sec. 3 (`main.tex` L392–449): transmission condition
$(A_\alpha)$, domain $\mathcal{D}(\mathcal{A}_\alpha)$, operator $\mathcal{A}_\alpha$,
Proposition 3.2(1)–(2) (`\label{P0,U2}`), and density of $\mathcal{D}(\mathcal{A}_\alpha)$.
Standard Lean axioms. Source discrepancies: None. -/

public noncomputable section
namespace Papers.arxiv_2404_18295
open MeasureTheory Set Filter TopologicalSpace intervalIntegral TauCeti
open scoped InnerProductSpace Distributions Topology

/-! ### 1. Injectivity and Test-Function Density Helpers -/

theorem H1Graph.toL2L_injective (L : ℝ) : Function.Injective (H1Graph.toL2L L) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  have h1 : f.edge1.val = (0 : H1R1).val := by
    rw [← H1Graph.edge1_zero (L := L), ← H1Graph.toL2L_edge1 f, ← H1Graph.toL2L_edge1 0,
      hf, map_zero]
  have h2 : f.edge2.val = (0 : H1R2 L).val := by
    rw [← H1Graph.edge2_zero (L := L), ← H1Graph.toL2L_edge2 f, ← H1Graph.toL2L_edge2 0,
      hf, map_zero]
  refine H1Graph.ext ?_ ?_
  · rw [H1Graph.edge1_zero]; exact EdgeHm.ext_one h1
  · rw [H1Graph.edge2_zero]; exact EdgeHm.ext_one h2

private theorem memLp_ofReal_testFun {Ω : Opens ℝ} (φ : 𝓓(Ω, ℝ)) :
    MemLp (fun x : ℝ ↦ (φ x : ℂ)) 2 (volume.restrict (Ω : Set ℝ)) :=
  Complex.ofRealCLM.comp_memLp' (TauCeti.memLp_testFunction 2 φ)

private theorem memLp_ofReal_deriv_testFun {Ω : Opens ℝ} (φ : 𝓓(Ω, ℝ)) :
    MemLp (fun x ↦ ((deriv (φ : ℝ → ℝ) x : ℝ) : ℂ)) 2 (volume.restrict (Ω : Set ℝ)) := by
  have hm : MemLp (fun x ↦ gradient (φ : ℝ → ℝ) x) 2 (volume.restrict (Ω : Set ℝ)) :=
    TauCeti.memLp_gradient_testFunction 2 φ
  have heq : (fun x ↦ deriv (φ : ℝ → ℝ) x) = fun x ↦ gradient (φ : ℝ → ℝ) x := by
    ext x; simp [gradient_eq_deriv]
  rw [← heq] at hm
  exact Complex.ofRealCLM.comp_memLp' hm

private theorem memLp_ofReal_testFun_R1 (φ : 𝓓(edgeR1, ℝ)) :
    MemLp (fun x : ℝ ↦ (φ x : ℂ)) 2 (volume.restrict (Ioi 0)) := by
  simpa only [coe_edgeR1] using memLp_ofReal_testFun φ

private theorem memLp_ofReal_deriv_testFun_R1 (φ : 𝓓(edgeR1, ℝ)) :
    MemLp (fun x ↦ ((deriv (φ : ℝ → ℝ) x : ℝ) : ℂ)) 2 (volume.restrict (Ioi 0)) := by
  simpa only [coe_edgeR1] using memLp_ofReal_deriv_testFun φ

theorem testFun_zero_at_boundary {Ω : Opens ℝ} (φ : 𝓓(Ω, ℝ)) {x : ℝ}
    (hx : x ∉ (Ω : Set ℝ)) : (φ : ℝ → ℝ) x = 0 ∧ deriv (φ : ℝ → ℝ) x = 0 := by
  have ht : x ∉ tsupport (φ : ℝ → ℝ) := fun h ↦ hx (φ.tsupport_subset h)
  have h0 : (φ : ℝ → ℝ) x = 0 := image_eq_zero_of_notMem_tsupport ht
  have hev : (φ : ℝ → ℝ) =ᶠ[𝓝 x] 0 :=
    Filter.eventually_of_mem ((isClosed_tsupport (φ : ℝ → ℝ)).isOpen_compl.mem_nhds ht)
      fun _ hy ↦ image_eq_zero_of_notMem_tsupport hy
  exact ⟨h0, hev.deriv_eq.trans (by simp)⟩

/-- Embed a real smooth compactly supported test function on $R_1$ into $H^1(R_1)$. -/
def testH1R1 (φ : 𝓓(edgeR1, ℝ)) : H1R1 :=
  H1R1.ofHasDerivAt (f := fun x : ℝ ↦ (φ x : ℂ))
    (f' := fun x : ℝ ↦ ((deriv (φ : ℝ → ℝ) x : ℝ) : ℂ))
    (fun x _ ↦ ((φ.contDiff.of_le (by simp)).differentiable one_ne_zero x).hasDerivAt.ofReal_comp)
    (memLp_ofReal_testFun_R1 φ) (memLp_ofReal_deriv_testFun_R1 φ)

theorem testH1R1_coeFn_val (φ : 𝓓(edgeR1, ℝ)) :
    ((testH1R1 φ).val : ℝ → ℂ) =ᵐ[volume.restrict (Ioi 0)] fun x ↦ (φ x : ℂ) := by
  rw [testH1R1, H1R1.ofHasDerivAt_val]
  exact (memLp_ofReal_testFun_R1 φ).coeFn_toLp

theorem testH1R1_coeFn_deriv (φ : 𝓓(edgeR1, ℝ)) :
    ((testH1R1 φ).deriv : ℝ → ℂ) =ᵐ[volume.restrict (Ioi 0)]
      fun x ↦ ((deriv (φ : ℝ → ℝ) x : ℝ) : ℂ) := by
  rw [testH1R1, H1R1.ofHasDerivAt_deriv]
  exact (memLp_ofReal_deriv_testFun_R1 φ).coeFn_toLp

theorem testH1R1_traceZero (φ : 𝓓(edgeR1, ℝ)) : (testH1R1 φ).traceZero = 0 := by
  rw [testH1R1, H1R1.ofHasDerivAt_traceZero _ _ _
    (Complex.continuous_ofReal.comp φ.continuous).continuousOn]
  have h0 := (testFun_zero_at_boundary φ (x := 0) (by simp [coe_edgeR1])).1
  simp [h0]

/-- Embed a real smooth compactly supported test function on $R_2$ into $H^1(R_2)$. -/
def testH1R2 {L : ℝ} (hL : 0 < L) (φ : 𝓓(edgeR2 L, ℝ)) : H1R2 L :=
  H1R2.ofContDiffOn hL
    ((Complex.ofRealCLM.contDiff.comp (φ.contDiff.of_le (by simp))).contDiffOn)

theorem testH1R2_coeFn_val {L : ℝ} (hL : 0 < L) (φ : 𝓓(edgeR2 L, ℝ)) :
    ((testH1R2 hL φ).val : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 L)] fun x ↦ (φ x : ℂ) :=
  H1R2.coeFn_ofContDiffOn_val hL _

theorem testH1R2_coeFn_deriv {L : ℝ} (hL : 0 < L) (φ : 𝓓(edgeR2 L, ℝ)) :
    ((testH1R2 hL φ).deriv : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 L)]
      fun x ↦ ((deriv (φ : ℝ → ℝ) x : ℝ) : ℂ) := by
  refine (H1R2.coeFn_ofContDiffOn_deriv hL _).trans ?_
  filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with x hx
  have hd : HasDerivAt (fun t : ℝ ↦ (φ t : ℂ)) ((deriv (φ : ℝ → ℝ) x : ℝ) : ℂ) x :=
    ((φ.contDiff.of_le (by simp)).differentiable one_ne_zero x).hasDerivAt.ofReal_comp
  exact hd.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Icc hL) x (Ioo_subset_Icc_self hx))

theorem testH1R2_traceZero {L : ℝ} (hL : 0 < L) (φ : 𝓓(edgeR2 L, ℝ)) :
    (testH1R2 hL φ).traceZero = 0 := by
  rw [testH1R2, H1R2.ofContDiffOn_traceZero]
  have h0 := (testFun_zero_at_boundary φ (x := 0) (by simp [coe_edgeR2])).1
  simp [h0]

theorem testH1R2_traceL {L : ℝ} (hL : 0 < L) (φ : 𝓓(edgeR2 L, ℝ)) :
    (testH1R2 hL φ).traceL = 0 := by
  rw [testH1R2, H1R2.ofContDiffOn_traceL]
  have hL0 := (testFun_zero_at_boundary φ (x := L) (by simp [coe_edgeR2])).1
  simp [hL0]

theorem exists_bump_testFun_R2 {L : ℝ} (hL : 0 < L) :
    ∃ η₀ : 𝓓(edgeR2 L, ℝ), ∫ t in (0 : ℝ)..L, (η₀ t : ℂ) = 1 := by
  let b : ContDiffBump (L / 2 : ℝ) := ⟨L / 8, L / 4, by positivity, by linarith⟩
  have hts : tsupport (b : ℝ → ℝ) ⊆ (edgeR2 L : Set ℝ) := by
    rw [b.tsupport_eq, Real.closedBall_eq_Icc, coe_edgeR2]
    intro x hx
    dsimp only [b] at hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  let φ : 𝓓(edgeR2 L, ℝ) := ⟨b, b.contDiff, b.hasCompactSupport, hts⟩
  have hpos : 0 < ∫ t in (0 : ℝ)..L, (φ t : ℝ) := by
    rw [intervalIntegral.integral_of_le hL.le]
    refine (MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae ?_ ?_).2 ?_
    · exact ae_of_all _ fun _ ↦ b.nonneg
    · exact b.continuous.integrableOn_Ioc
    · have hsub : Ioo (3 * L / 8) (5 * L / 8) ⊆ Function.support (φ : ℝ → ℝ) ∩ Ioc 0 L := by
        intro x hx
        refine ⟨?_, ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩
        have hmem : x ∈ Metric.closedBall (L / 2) b.rIn := by
          rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
          dsimp only [b]
          exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
        rw [Function.mem_support, show (φ : ℝ → ℝ) x = b x from rfl,
          b.one_of_mem_closedBall hmem]
        exact one_ne_zero
      have hv : 0 < volume (Ioo (3 * L / 8) (5 * L / 8)) := by
        simp only [Real.volume_Ioo, ENNReal.ofReal_pos]; linarith
      exact lt_of_lt_of_le hv (measure_mono hsub)
  let c₀ : ℝ := ∫ t in (0 : ℝ)..L, (φ t : ℝ)
  refine ⟨c₀⁻¹ • φ, ?_⟩
  have hI_eq : (∫ t in (0 : ℝ)..L, ((c₀⁻¹ • φ : 𝓓(edgeR2 L, ℝ)) t : ℂ)) =
      ((c₀⁻¹ : ℝ) : ℂ) * (c₀ : ℂ) := by
    have hc : (fun t : ℝ ↦ (((c₀⁻¹ • φ : 𝓓(edgeR2 L, ℝ)) t : ℝ) : ℂ)) =
        fun t ↦ ((c₀⁻¹ : ℝ) : ℂ) * ((φ t : ℝ) : ℂ) := by
      ext t; simp [smul_eq_mul, Complex.ofReal_mul]
    rw [hc, intervalIntegral.integral_const_mul]
    congr 1
    exact (Complex.ofRealCLM.intervalIntegral_comp_comm
      (φ.continuous.intervalIntegrable (μ := volume) 0 L)).trans rfl
  rw [hI_eq, ← Complex.ofReal_mul, inv_mul_cancel₀ hpos.ne', Complex.ofReal_one]

private theorem exists_testFun_lp_sub_lt {Ω : Opens ℝ} (f : Lp ℝ 2 (volume.restrict (Ω : Set ℝ)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : 𝓓(Ω, ℝ), ‖TauCeti.testFunctionLp (mu := volume) 2 φ - f‖ < ε := by
  have hd : DenseRange (TauCeti.W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)) :=
    TauCeti.W1p0.denseRange_valueL_two
  obtain ⟨u, hu⟩ := Metric.denseRange_iff.1 hd f (ε / 2) (half_pos hε)
  have hu_mem : (u : TauCeti.W1p volume Ω 2) ∈
      closure (Set.range (TauCeti.W1p.ofTestFunctionₗ volume Ω 2)) := by
    rw [← TauCeti.coe_w1p0Submodule]; exact u.2
  rw [Metric.mem_closure_iff] at hu_mem
  obtain ⟨w, ⟨φ, rfl⟩, hw⟩ := hu_mem (ε / 2) (half_pos hε)
  refine ⟨φ, ?_⟩
  have hv1 : TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) =
      TauCeti.testFunctionLp (mu := volume) 2 φ := TauCeti.W1p.value_ofTestFunctionₗ φ
  have hv2 : TauCeti.W1p0.valueL u = TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) :=
    TauCeti.W1p0.valueL_apply u
  have hnorm : ‖TauCeti.W1p.valueL (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ -
      (u : TauCeti.W1p volume Ω 2))‖ ≤
      ‖TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ - (u : TauCeti.W1p volume Ω 2)‖ := by
    rw [TauCeti.W1p.valueL_apply]; exact TauCeti.W1p.norm_value_le _
  have hsub : TauCeti.W1p.valueL (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ -
      (u : TauCeti.W1p volume Ω 2)) =
      TauCeti.testFunctionLp (mu := volume) 2 φ - TauCeti.W1p0.valueL u := by
    rw [map_sub, TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply, hv1, hv2]
  rw [dist_eq_norm] at hu hw
  calc
    ‖TauCeti.testFunctionLp (mu := volume) 2 φ - f‖
        ≤ ‖TauCeti.testFunctionLp (mu := volume) 2 φ - TauCeti.W1p0.valueL u‖ +
            ‖TauCeti.W1p0.valueL u - f‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (lt_of_le_of_lt (hsub ▸ hnorm)
        (by simpa [dist_eq_norm, norm_sub_rev] using hw))
        (by simpa [dist_eq_norm, norm_sub_rev] using hu)
    _ = ε := add_halves ε

private theorem exists_complex_testFun_lp_sub_lt {Ω : Opens ℝ}
    (f : Lp ℂ 2 (volume.restrict (Ω : Set ℝ))) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ₁ φ₂ : 𝓓(Ω, ℝ),
      ‖Complex.ofRealCLM.compLp (TauCeti.testFunctionLp (mu := volume) 2 φ₁) +
        Complex.I • Complex.ofRealCLM.compLp (TauCeti.testFunctionLp (mu := volume) 2 φ₂) - f‖ <
        ε := by
  let fRe : Lp ℝ 2 (volume.restrict (Ω : Set ℝ)) := Complex.reCLM.compLp f
  let fIm : Lp ℝ 2 (volume.restrict (Ω : Set ℝ)) := Complex.imCLM.compLp f
  obtain ⟨φ₁, hφ₁⟩ := exists_testFun_lp_sub_lt fRe (half_pos hε)
  obtain ⟨φ₂, hφ₂⟩ := exists_testFun_lp_sub_lt fIm (half_pos hε)
  refine ⟨φ₁, φ₂, ?_⟩
  let g₁ := Complex.ofRealCLM.compLp (TauCeti.testFunctionLp (mu := volume) 2 φ₁)
  let g₂ := Complex.ofRealCLM.compLp (TauCeti.testFunctionLp (mu := volume) 2 φ₂)
  have hf_eq : f = Complex.ofRealCLM.compLp fRe + Complex.I • Complex.ofRealCLM.compLp fIm := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_add (Complex.ofRealCLM.compLp fRe)
        (Complex.I • Complex.ofRealCLM.compLp fIm),
      Lp.coeFn_smul Complex.I (Complex.ofRealCLM.compLp fIm),
      Complex.ofRealCLM.coeFn_compLp fRe, Complex.ofRealCLM.coeFn_compLp fIm,
      Complex.reCLM.coeFn_compLp f, Complex.imCLM.coeFn_compLp f] with x ha hs h1 h2 hr hi
    rw [ha, Pi.add_apply, hs, Pi.smul_apply, h1, h2, hr, hi]
    simp [smul_eq_mul, mul_comm Complex.I]
  have hofReal_le : ‖Complex.ofRealCLM‖ ≤ 1 :=
    Complex.ofRealCLM.opNorm_le_bound zero_le_one fun _ ↦ by simp
  have hcomp_re : ‖g₁ - Complex.ofRealCLM.compLp fRe‖ ≤
      ‖TauCeti.testFunctionLp (mu := volume) 2 φ₁ - fRe‖ := by
    have heq : g₁ - Complex.ofRealCLM.compLp fRe =
        Complex.ofRealCLM.compLp (TauCeti.testFunctionLp (mu := volume) 2 φ₁ - fRe) := by
      refine Lp.ext ?_
      filter_upwards [Lp.coeFn_sub g₁ (Complex.ofRealCLM.compLp fRe),
        Complex.ofRealCLM.coeFn_compLp (TauCeti.testFunctionLp (mu := volume) 2 φ₁ - fRe),
        Complex.ofRealCLM.coeFn_compLp (TauCeti.testFunctionLp (mu := volume) 2 φ₁),
        Complex.ofRealCLM.coeFn_compLp fRe,
        Lp.coeFn_sub (TauCeti.testFunctionLp (mu := volume) 2 φ₁) fRe] with x hs hc h1 h2 hf
      rw [hs, Pi.sub_apply, hc, h1, h2, hf, Pi.sub_apply, map_sub]
    rw [heq]
    exact (Complex.ofRealCLM.norm_compLp_le _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hofReal_le)
  have hcomp_im : ‖g₂ - Complex.ofRealCLM.compLp fIm‖ ≤
      ‖TauCeti.testFunctionLp (mu := volume) 2 φ₂ - fIm‖ := by
    have heq : g₂ - Complex.ofRealCLM.compLp fIm =
        Complex.ofRealCLM.compLp (TauCeti.testFunctionLp (mu := volume) 2 φ₂ - fIm) := by
      refine Lp.ext ?_
      filter_upwards [Lp.coeFn_sub g₂ (Complex.ofRealCLM.compLp fIm),
        Complex.ofRealCLM.coeFn_compLp (TauCeti.testFunctionLp (mu := volume) 2 φ₂ - fIm),
        Complex.ofRealCLM.coeFn_compLp (TauCeti.testFunctionLp (mu := volume) 2 φ₂),
        Complex.ofRealCLM.coeFn_compLp fIm,
        Lp.coeFn_sub (TauCeti.testFunctionLp (mu := volume) 2 φ₂) fIm] with x hs hc h1 h2 hf
      rw [hs, Pi.sub_apply, hc, h1, h2, hf, Pi.sub_apply, map_sub]
    rw [heq]
    exact (Complex.ofRealCLM.norm_compLp_le _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hofReal_le)
  have hdiff : g₁ + Complex.I • g₂ - f =
      (g₁ - Complex.ofRealCLM.compLp fRe) + Complex.I • (g₂ - Complex.ofRealCLM.compLp fIm) := by
    conv_lhs => rw [hf_eq]
    rw [smul_sub]; abel
  calc
    ‖g₁ + Complex.I • g₂ - f‖
        ≤ ‖g₁ - Complex.ofRealCLM.compLp fRe‖ +
            ‖Complex.I • (g₂ - Complex.ofRealCLM.compLp fIm)‖ := hdiff ▸ norm_add_le _ _
    _ = ‖g₁ - Complex.ofRealCLM.compLp fRe‖ + ‖g₂ - Complex.ofRealCLM.compLp fIm‖ := by
        rw [norm_smul, Complex.norm_I, one_mul]
    _ < ε / 2 + ε / 2 := add_lt_add (lt_of_le_of_lt hcomp_re hφ₁) (lt_of_le_of_lt hcomp_im hφ₂)
    _ = ε := add_halves ε

private theorem exists_testH1R1_norm_sub_lt (f : L2R1) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : H1R1, w.traceZero = 0 ∧ ‖H1R1.valL w - f‖ < ε := by
  let hf : Lp ℂ 2 (volume.restrict (edgeR1 : Set ℝ)) := f
  obtain ⟨φ₁, φ₂, hlt⟩ := exists_complex_testFun_lp_sub_lt (Ω := edgeR1) hf hε
  refine ⟨testH1R1 φ₁ + Complex.I • testH1R1 φ₂, ?_, ?_⟩
  · have hadd : (testH1R1 φ₁ + Complex.I • testH1R1 φ₂).traceZero =
        (testH1R1 φ₁).traceZero + Complex.I * (testH1R1 φ₂).traceZero := by
      change DotH1R1.traceZero (H1R1.toDotH1 (testH1R1 φ₁ + Complex.I • testH1R1 φ₂)) = _
      rw [map_add, map_smul, map_add, map_smul]; rfl
    rw [hadd, testH1R1_traceZero, testH1R1_traceZero, mul_zero, add_zero]
  · have hval : ((testH1R1 φ₁ + Complex.I • testH1R1 φ₂).val :
          Lp ℂ 2 (volume.restrict (edgeR1 : Set ℝ))) =
        Complex.ofRealCLM.compLp (TauCeti.testFunctionLp (mu := volume) 2 φ₁) +
          Complex.I • Complex.ofRealCLM.compLp (TauCeti.testFunctionLp (mu := volume) 2 φ₂) := by
      refine Lp.ext ?_
      have h3 : ((testH1R1 φ₁).val : ℝ → ℂ) =ᵐ[volume.restrict (edgeR1 : Set ℝ)]
          fun x ↦ (φ₁ x : ℂ) := by simpa only [coe_edgeR1] using testH1R1_coeFn_val φ₁
      have h4 : ((testH1R1 φ₂).val : ℝ → ℂ) =ᵐ[volume.restrict (edgeR1 : Set ℝ)]
          fun x ↦ (φ₂ x : ℂ) := by simpa only [coe_edgeR1] using testH1R1_coeFn_val φ₂
      filter_upwards [Lp.coeFn_add (testH1R1 φ₁).val (Complex.I • (testH1R1 φ₂).val),
        Lp.coeFn_smul Complex.I (testH1R1 φ₂).val, h3, h4,
        Lp.coeFn_add (Complex.ofRealCLM.compLp (TauCeti.testFunctionLp (mu := volume) 2 φ₁))
          (Complex.I • Complex.ofRealCLM.compLp (TauCeti.testFunctionLp (mu := volume) 2 φ₂)),
        Lp.coeFn_smul Complex.I
          (Complex.ofRealCLM.compLp (TauCeti.testFunctionLp (mu := volume) 2 φ₂)),
        Complex.ofRealCLM.coeFn_compLp (TauCeti.testFunctionLp (mu := volume) 2 φ₁),
        Complex.ofRealCLM.coeFn_compLp (TauCeti.testFunctionLp (mu := volume) 2 φ₂),
        TauCeti.testFunctionLp_apply_ae (mu := volume) (Omega := edgeR1) 2 φ₁,
        TauCeti.testFunctionLp_apply_ae (mu := volume) (Omega := edgeR1) 2 φ₂]
        with x ha hs h3' h4' h5 h6 h7 h8 h9 h10
      rw [EdgeHm.val_add, EdgeHm.val_smul]
      simp only [Pi.add_apply, Pi.smul_apply] at ha hs h5 h6 ⊢
      rw [ha, hs, h3', h4', h5, h6, h7, h8, h9, h10]
      simp
    rw [H1R1.valL_apply]
    exact show ‖((testH1R1 φ₁ + Complex.I • testH1R1 φ₂).val :
        Lp ℂ 2 (volume.restrict (edgeR1 : Set ℝ))) - hf‖ < ε from hval ▸ hlt

private theorem exists_testH1R2_norm_sub_lt {L : ℝ} (hL : 0 < L) (f : L2R2 L) {ε : ℝ}
    (hε : 0 < ε) : ∃ w : H1R2 L, w.traceZero = 0 ∧ w.traceL = 0 ∧ ‖H1R2.valL L w - f‖ < ε := by
  let hf : Lp ℂ 2 (volume.restrict (edgeR2 L : Set ℝ)) := f
  obtain ⟨φ₁, φ₂, hlt⟩ := exists_complex_testFun_lp_sub_lt (Ω := edgeR2 L) hf hε
  refine ⟨testH1R2 hL φ₁ + Complex.I • testH1R2 hL φ₂, ?_, ?_, ?_⟩
  · have hadd : (testH1R2 hL φ₁ + Complex.I • testH1R2 hL φ₂).traceZero =
        (testH1R2 hL φ₁).traceZero + Complex.I * (testH1R2 hL φ₂).traceZero := by
      change DotH1R2.traceZero L (H1R2.toDotH1 L (testH1R2 hL φ₁ + Complex.I • testH1R2 hL φ₂)) = _
      rw [map_add, map_smul, map_add, map_smul]; rfl
    rw [hadd, testH1R2_traceZero, testH1R2_traceZero, mul_zero, add_zero]
  · have hadd : (testH1R2 hL φ₁ + Complex.I • testH1R2 hL φ₂).traceL =
        (testH1R2 hL φ₁).traceL + Complex.I * (testH1R2 hL φ₂).traceL := by
      change DotH1R2.traceL L (H1R2.toDotH1 L (testH1R2 hL φ₁ + Complex.I • testH1R2 hL φ₂)) = _
      rw [map_add, map_smul, map_add, map_smul]; rfl
    rw [hadd, testH1R2_traceL, testH1R2_traceL, mul_zero, add_zero]
  · have hval : ((testH1R2 hL φ₁ + Complex.I • testH1R2 hL φ₂).val :
          Lp ℂ 2 (volume.restrict (edgeR2 L : Set ℝ))) =
        Complex.ofRealCLM.compLp (TauCeti.testFunctionLp (mu := volume) 2 φ₁) +
          Complex.I • Complex.ofRealCLM.compLp (TauCeti.testFunctionLp (mu := volume) 2 φ₂) := by
      refine Lp.ext ?_
      have h3 : ((testH1R2 hL φ₁).val : ℝ → ℂ) =ᵐ[volume.restrict (edgeR2 L : Set ℝ)]
          fun x ↦ (φ₁ x : ℂ) := by simpa only [coe_edgeR2 L] using testH1R2_coeFn_val hL φ₁
      have h4 : ((testH1R2 hL φ₂).val : ℝ → ℂ) =ᵐ[volume.restrict (edgeR2 L : Set ℝ)]
          fun x ↦ (φ₂ x : ℂ) := by simpa only [coe_edgeR2 L] using testH1R2_coeFn_val hL φ₂
      filter_upwards [Lp.coeFn_add (testH1R2 hL φ₁).val (Complex.I • (testH1R2 hL φ₂).val),
        Lp.coeFn_smul Complex.I (testH1R2 hL φ₂).val, h3, h4,
        Lp.coeFn_add (Complex.ofRealCLM.compLp (TauCeti.testFunctionLp (mu := volume) 2 φ₁))
          (Complex.I • Complex.ofRealCLM.compLp (TauCeti.testFunctionLp (mu := volume) 2 φ₂)),
        Lp.coeFn_smul Complex.I
          (Complex.ofRealCLM.compLp (TauCeti.testFunctionLp (mu := volume) 2 φ₂)),
        Complex.ofRealCLM.coeFn_compLp (TauCeti.testFunctionLp (mu := volume) 2 φ₁),
        Complex.ofRealCLM.coeFn_compLp (TauCeti.testFunctionLp (mu := volume) 2 φ₂),
        TauCeti.testFunctionLp_apply_ae (mu := volume) (Omega := edgeR2 L) 2 φ₁,
        TauCeti.testFunctionLp_apply_ae (mu := volume) (Omega := edgeR2 L) 2 φ₂]
        with x ha hs h3' h4' h5 h6 h7 h8 h9 h10
      rw [EdgeHm.val_add, EdgeHm.val_smul]
      simp only [Pi.add_apply, Pi.smul_apply] at ha hs h5 h6 ⊢
      rw [ha, hs, h3', h4', h5, h6, h7, h8, h9, h10]
      simp
    rw [H1R2.valL_apply]
    exact show ‖((testH1R2 hL φ₁ + Complex.I • testH1R2 hL φ₂).val :
        Lp ℂ 2 (volume.restrict (edgeR2 L : Set ℝ))) - hf‖ < ε from hval ▸ hlt

private theorem exists_zeroMean_testH1R2_norm_sub_lt {L : ℝ} (hL : 0 < L)
    (g : zeroMeanL2GraphSubmodule L) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : H1R2 L, w.traceZero = 0 ∧ w.traceL = 0 ∧
      ∫ t in (0 : ℝ)..L, w.val t = 0 ∧ ‖H1R2.valL L w - (g : L2Graph L).edge2‖ < ε := by
  obtain ⟨η₀, hη₀⟩ := exists_bump_testFun_R2 hL
  let h0 : H1R2 L := testH1R2 hL η₀
  have hh0_int : ∫ t in (0 : ℝ)..L, h0.val t = 1 := by
    rw [← hη₀, intervalIntegral.integral_of_le hL.le, intervalIntegral.integral_of_le hL.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_ae measurableSet_Ioo
      ((ae_restrict_iff' measurableSet_Ioo).1 (testH1R2_coeFn_val hL η₀))
  let δ : ℝ := ε / (2 * (1 + Real.sqrt L * ‖H1R2.valL L h0‖))
  have hδ : 0 < δ := by positivity
  obtain ⟨w₀, hw₀0, hw₀L, hw₀_lt⟩ := exists_testH1R2_norm_sub_lt hL (g : L2Graph L).edge2 hδ
  let c : ℂ := ∫ t in (0 : ℝ)..L, H1R2.valL L w₀ t
  have hg_int : ∫ t in (0 : ℝ)..L, (g : L2Graph L).edge2 t = 0 :=
    (mem_zeroMeanL2GraphSubmodule_iff hL).1 g.2
  have hc_le : ‖c‖ ≤ Real.sqrt L * ‖H1R2.valL L w₀ - (g : L2Graph L).edge2‖ := by
    have hdiff : c = ∫ t in (0 : ℝ)..L, (H1R2.valL L w₀ - (g : L2Graph L).edge2) t := by
      have hi1 := (Lp.memLp (H1R2.valL L w₀)).integrableOn_of_subset one_le_two Subset.rfl (by simp)
      have hi2 := (Lp.memLp (g : L2Graph L).edge2).integrableOn_of_subset one_le_two Subset.rfl
        (by simp)
      have hc' : c = ∫ t in Ioo 0 L, H1R2.valL L w₀ t := by
        dsimp only [c]; rw [intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo]
      have hg' : ∫ t in Ioo 0 L, (g : L2Graph L).edge2 t = 0 := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hL.le]; exact hg_int
      rw [hc', ← sub_zero (∫ t in Ioo 0 L, H1R2.valL L w₀ t), ← hg',
        ← integral_sub hi1 hi2, intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_ae measurableSet_Ioo
        ((ae_restrict_iff' measurableSet_Ioo).1
          (Lp.coeFn_sub (H1R2.valL L w₀) (g : L2Graph L).edge2).symm)
    rw [hdiff, intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo]
    have hsq : (∫ t in Ioo 0 L, ‖(H1R2.valL L w₀ - (g : L2Graph L).edge2) t‖) ^ 2 ≤
        volume.real (Ioo 0 L) *
          ∫ t in Ioo 0 L, ‖(H1R2.valL L w₀ - (g : L2Graph L).edge2) t‖ ^ 2 :=
      TauCeti.MeasureTheory.sq_setIntegral_le_measureReal_mul_setIntegral_sq _ (Ioo 0 L) (by simp)
        (Lp.memLp _).norm.integrable_sq
    have hv : volume.real (Ioo 0 L) = L := by simp [Measure.real, hL.le]
    have hle : ∫ t in Ioo 0 L, ‖(H1R2.valL L w₀ - (g : L2Graph L).edge2) t‖ ^ 2 ≤
        ‖H1R2.valL L w₀ - (g : L2Graph L).edge2‖ ^ 2 :=
      Lp.setIntegral_norm_sq_le_norm_sq _ Subset.rfl
    have hsq2 : (∫ t in Ioo 0 L, ‖(H1R2.valL L w₀ - (g : L2Graph L).edge2) t‖) ^ 2 ≤
        L * ‖H1R2.valL L w₀ - (g : L2Graph L).edge2‖ ^ 2 := by
      calc
        (∫ t in Ioo 0 L, ‖(H1R2.valL L w₀ - (g : L2Graph L).edge2) t‖) ^ 2
            ≤ volume.real (Ioo 0 L) *
                ∫ t in Ioo 0 L, ‖(H1R2.valL L w₀ - (g : L2Graph L).edge2) t‖ ^ 2 := hsq
        _ = L * ∫ t in Ioo 0 L, ‖(H1R2.valL L w₀ - (g : L2Graph L).edge2) t‖ ^ 2 := by rw [hv]
        _ ≤ L * ‖H1R2.valL L w₀ - (g : L2Graph L).edge2‖ ^ 2 := mul_le_mul_of_nonneg_left hle hL.le
    exact (MeasureTheory.norm_integral_le_integral_norm _).trans <|
      (Real.le_sqrt_of_sq_le hsq2).trans_eq
        (by rw [Real.sqrt_mul hL.le, Real.sqrt_sq (norm_nonneg _)])
  refine ⟨w₀ - c • h0, ?_, ?_, ?_, ?_⟩
  · have hs : (w₀ - c • h0).traceZero = w₀.traceZero - c * h0.traceZero := by
      change DotH1R2.traceZero L (H1R2.toDotH1 L (w₀ - c • h0)) = _
      rw [map_sub, map_smul, map_sub, map_smul]; rfl
    rw [hs, hw₀0, testH1R2_traceZero, mul_zero, sub_zero]
  · have hs : (w₀ - c • h0).traceL = w₀.traceL - c * h0.traceL := by
      change DotH1R2.traceL L (H1R2.toDotH1 L (w₀ - c • h0)) = _
      rw [map_sub, map_smul, map_sub, map_smul]; rfl
    rw [hs, hw₀L, testH1R2_traceL, mul_zero, sub_zero]
  · have hi1 := (Lp.memLp (H1R2.valL L w₀)).integrableOn_of_subset one_le_two Subset.rfl (by simp)
    have hi2 := (Lp.memLp (c • H1R2.valL L h0)).integrableOn_of_subset one_le_two Subset.rfl
      (by simp)
    rw [← H1R2.valL_apply (w₀ - c • h0), map_sub, map_smul,
      intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo]
    calc
      ∫ t in Ioo 0 L, (H1R2.valL L w₀ - c • H1R2.valL L h0) t
          = ∫ t in Ioo 0 L, H1R2.valL L w₀ t - (c • H1R2.valL L h0) t :=
              setIntegral_congr_ae measurableSet_Ioo
                ((ae_restrict_iff' measurableSet_Ioo).1
                  (Lp.coeFn_sub (H1R2.valL L w₀) (c • H1R2.valL L h0)))
      _ = (∫ t in Ioo 0 L, H1R2.valL L w₀ t) - ∫ t in Ioo 0 L, (c • H1R2.valL L h0) t :=
          integral_sub hi1 hi2
      _ = c - c * ∫ t in Ioo 0 L, H1R2.valL L h0 t := by
          congr 1
          · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hL.le]
          · rw [← smul_eq_mul, ← MeasureTheory.integral_smul]
            exact setIntegral_congr_ae measurableSet_Ioo
              ((ae_restrict_iff' measurableSet_Ioo).1 (Lp.coeFn_smul c (H1R2.valL L h0)))
      _ = 0 := by
          rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hL.le]
          have hh0_valL : ∫ t in (0 : ℝ)..L, H1R2.valL L h0 t = 1 :=
            (congrArg (fun g : L2R2 L ↦ ∫ t in (0 : ℝ)..L, g t) (H1R2.valL_apply h0)).trans
              hh0_int
          rw [hh0_valL, mul_one, sub_self]
  · rw [map_sub, map_smul, sub_right_comm]
    have hsmul : ‖c • H1R2.valL L h0‖ ≤ Real.sqrt L * ‖H1R2.valL L h0‖ * δ := by
      rw [norm_smul]
      exact (mul_le_mul_of_nonneg_right (hc_le.trans (mul_le_mul_of_nonneg_left hw₀_lt.le
        (Real.sqrt_nonneg L))) (norm_nonneg _)).trans_eq (by ring)
    calc
      ‖H1R2.valL L w₀ - (g : L2Graph L).edge2 - c • H1R2.valL L h0‖
          ≤ ‖H1R2.valL L w₀ - (g : L2Graph L).edge2‖ + ‖c • H1R2.valL L h0‖ := norm_sub_le _ _
      _ < δ + Real.sqrt L * ‖H1R2.valL L h0‖ * δ := add_lt_add_of_lt_of_le hw₀_lt hsmul
      _ = (1 + Real.sqrt L * ‖H1R2.valL L h0‖) * δ := by ring
      _ = ε / 2 := by
          dsimp only [δ]
          have hdpos : 0 < 1 + Real.sqrt L * ‖H1R2.valL L h0‖ := by positivity
          field_simp [hdpos.ne']
      _ < ε := half_lt_self hε

/-! ### 2. The Domain $\mathcal{D}(\mathcal{A}_\alpha)$ and Operator $\mathcal{A}_\alpha$ -/

/-- Transmission condition $(A_\alpha)$ (`main.tex` L258):
`u₁'(0⁺) + u₂'(0⁺) - u₂'(L⁻) = α v₁(0)`. -/
def TransmissionCond (α : ℝ) {L : ℝ} (u1' : H1R1) (u2' : H1R2 L) (vH : H1Graph L) : Prop :=
  u1'.traceZero + u2'.traceZero - u2'.traceL = (α : ℂ) * vH.trace

theorem TransmissionCond.zero (α L : ℝ) :
    TransmissionCond α (0 : H1R1) (0 : H1R2 L) (0 : H1Graph L) := by
  change (0 : H1R1).traceZero + (0 : H1R2 L).traceZero - (0 : H1R2 L).traceL =
    (α : ℂ) * (0 : H1Graph L).trace
  have h1 : (0 : H1R1).traceZero = 0 := by
    change DotH1R1.traceZero (H1R1.toDotH1 0) = 0; rw [map_zero, map_zero]
  have h2 : (0 : H1R2 L).traceZero = 0 := by
    change DotH1R2.traceZero L (H1R2.toDotH1 L 0) = 0; rw [map_zero, map_zero]
  have h3 : (0 : H1R2 L).traceL = 0 := by
    change DotH1R2.traceL L (H1R2.toDotH1 L 0) = 0; rw [map_zero, map_zero]
  rw [h1, h2, h3, H1Graph.trace_zero, mul_zero]; ring

theorem TransmissionCond.add {α L : ℝ} {u1' w1' : H1R1} {u2' w2' : H1R2 L} {vH yH : H1Graph L}
    (hu : TransmissionCond α u1' u2' vH) (hw : TransmissionCond α w1' w2' yH) :
    TransmissionCond α (u1' + w1') (u2' + w2') (vH + yH) := by
  unfold TransmissionCond at *
  have h1 : (u1' + w1').traceZero = u1'.traceZero + w1'.traceZero := by
    change DotH1R1.traceZero (H1R1.toDotH1 (u1' + w1')) = _; rw [map_add, map_add]; rfl
  have h2 : (u2' + w2').traceZero = u2'.traceZero + w2'.traceZero := by
    change DotH1R2.traceZero L (H1R2.toDotH1 L (u2' + w2')) = _; rw [map_add, map_add]; rfl
  have h3 : (u2' + w2').traceL = u2'.traceL + w2'.traceL := by
    change DotH1R2.traceL L (H1R2.toDotH1 L (u2' + w2')) = _; rw [map_add, map_add]; rfl
  rw [h1, h2, h3, H1Graph.trace_add]
  linear_combination hu + hw

theorem TransmissionCond.smul {α L : ℝ} (c : ℂ) {u1' : H1R1} {u2' : H1R2 L} {vH : H1Graph L}
    (hu : TransmissionCond α u1' u2' vH) :
    TransmissionCond α (c • u1') (c • u2') (c • vH) := by
  unfold TransmissionCond at *
  have h1 : (c • u1').traceZero = c * u1'.traceZero := by
    change DotH1R1.traceZero (H1R1.toDotH1 (c • u1')) = _; rw [map_smul, map_smul]; rfl
  have h2 : (c • u2').traceZero = c * u2'.traceZero := by
    change DotH1R2.traceZero L (H1R2.toDotH1 L (c • u2')) = _; rw [map_smul, map_smul]; rfl
  have h3 : (c • u2').traceL = c * u2'.traceL := by
    change DotH1R2.traceL L (H1R2.toDotH1 L (c • u2')) = _; rw [map_smul, map_smul]; rfl
  rw [h1, h2, h3, H1Graph.trace_smul, smul_eq_mul]
  linear_combination c * hu

theorem transmissionCond_def (α : ℝ) {L : ℝ} (u1' : H1R1) (u2' : H1R2 L) (vH : H1Graph L) :
    TransmissionCond α u1' u2' vH =
      (u1'.traceZero + u2'.traceZero - u2'.traceL = (α : ℂ) * vH.trace) := by rfl

@[simp] theorem transmissionCond_iff {α L : ℝ} {u1' : H1R1} {u2' : H1R2 L} {vH : H1Graph L} :
    TransmissionCond α u1' u2' vH ↔
      u1'.traceZero + u2'.traceZero - u2'.traceL = (α : ℂ) * vH.trace := Iff.rfl

/-- Domain $\mathcal{D}(\mathcal{A}_\alpha) \subset \mathcal{H}$ (`main.tex` L268). -/
def tadpoleOpDomain (α L : ℝ) : Submodule ℂ (EnergySpace L) where
  carrier := { U | ∃ (vH : H1Graph L) (u1' : H1R1) (u2' : H1R2 L),
    H1Graph.toL2L L vH = U.second ∧
      u1'.val = (HatH1Graph.derivLM L U.first).edge1 ∧
      u2'.val = (HatH1Graph.derivLM L U.first).edge2 ∧
      TransmissionCond α u1' u2' vH }
  zero_mem' := ⟨0, 0, 0, map_zero _,
    by rw [← H1R1.valL_apply, map_zero, EnergySpace.first_zero, map_zero, L2Graph.edge1_zero],
    by rw [← H1R2.valL_apply (L := L), map_zero, EnergySpace.first_zero, map_zero,
      L2Graph.edge2_zero],
    TransmissionCond.zero α L⟩
  add_mem' := by
    rintro U V ⟨vH, u1', u2', hv, hu1, hu2, hT⟩ ⟨yH, w1', w2', hy, hw1, hw2, hTy⟩
    refine ⟨vH + yH, u1' + w1', u2' + w2', ?_, ?_, ?_, hT.add hTy⟩
    · rw [map_add, hv, hy, EnergySpace.second_add]
    · rw [← H1R1.valL_apply, map_add, H1R1.valL_apply, H1R1.valL_apply, hu1, hw1,
        EnergySpace.first_add, map_add, L2Graph.edge1_add]
    · rw [← H1R2.valL_apply (L := L), map_add, H1R2.valL_apply, H1R2.valL_apply, hu2, hw2,
        EnergySpace.first_add, map_add, L2Graph.edge2_add]
  smul_mem' c := by
    rintro U ⟨vH, u1', u2', hv, hu1, hu2, hT⟩
    refine ⟨c • vH, c • u1', c • u2', ?_, ?_, ?_, hT.smul c⟩
    · rw [map_smul, hv, EnergySpace.second_smul]
    · rw [← H1R1.valL_apply, map_smul, H1R1.valL_apply, hu1, EnergySpace.first_smul, map_smul,
        L2Graph.edge1_smul]
    · rw [← H1R2.valL_apply (L := L), map_smul, H1R2.valL_apply, hu2, EnergySpace.first_smul,
        map_smul, L2Graph.edge2_smul]

theorem mem_tadpoleOpDomain_iff {α L : ℝ} {U : EnergySpace L} :
    U ∈ tadpoleOpDomain α L ↔ ∃ (vH : H1Graph L) (u1' : H1R1) (u2' : H1R2 L),
      H1Graph.toL2L L vH = U.second ∧
        u1'.val = (HatH1Graph.derivLM L U.first).edge1 ∧
        u2'.val = (HatH1Graph.derivLM L U.first).edge2 ∧
        TransmissionCond α u1' u2' vH := Iff.rfl

theorem mem_tadpoleOpDomain_iff_dotH2 {α L : ℝ} (hL : 0 < L) {U : EnergySpace L} :
    U ∈ tadpoleOpDomain α L ↔
      (∃ vH : H1Graph L, H1Graph.toL2L L vH = U.second) ∧
      (HatH1Graph.repZeroAtOrigin hL U.first).edge1.1 ∈ edgeDotHmSubmodule edgeR1 2 ∧
      (HatH1Graph.repZeroAtOrigin hL U.first).edge2.1 ∈ edgeDotHmSubmodule (edgeR2 L) 2 ∧
      ∀ (vH : H1Graph L) (u1' : H1R1) (u2' : H1R2 L),
        H1Graph.toL2L L vH = U.second →
        u1'.val = (HatH1Graph.derivLM L U.first).edge1 →
        u2'.val = (HatH1Graph.derivLM L U.first).edge2 →
        TransmissionCond α u1' u2' vH := by
  let uRep := HatH1Graph.repZeroAtOrigin hL U.first
  have h1d : uRep.edge1.deriv = (HatH1Graph.derivLM L U.first).edge1 := by
    rw [← DotH1Graph.derivLM_edge1, HatH1Graph.derivLM_repZeroAtOrigin]
  have h2d : uRep.edge2.deriv = (HatH1Graph.derivLM L U.first).edge2 := by
    rw [← DotH1Graph.derivLM_edge2, HatH1Graph.derivLM_repZeroAtOrigin]
  constructor
  · rintro ⟨vH, u1', u2', hv, hu1, hu2, hT⟩
    refine ⟨⟨vH, hv⟩, (EdgeDotHm.mem_two_iff_exists_hmOne _).2 ⟨u1', hu1.trans h1d.symm⟩,
      (EdgeDotHm.mem_two_iff_exists_hmOne _).2 ⟨u2', hu2.trans h2d.symm⟩,
      fun vH' w1' w2' hv' hw1 hw2 ↦ ?_⟩
    have hvEq : vH' = vH := H1Graph.toL2L_injective L (hv'.trans hv.symm)
    have hw1Eq : w1' = u1' := EdgeHm.ext_one (hw1.trans hu1.symm)
    have hw2Eq : w2' = u2' := EdgeHm.ext_one (hw2.trans hu2.symm)
    rw [hvEq, hw1Eq, hw2Eq]; exact hT
  · rintro ⟨⟨vH, hv⟩, hd1, hd2, hcond⟩
    obtain ⟨u1', hu1⟩ := (EdgeDotHm.mem_two_iff_exists_hmOne _).1 hd1
    obtain ⟨u2', hu2⟩ := (EdgeDotHm.mem_two_iff_exists_hmOne _).1 hd2
    exact ⟨vH, u1', u2', hv, hu1.trans h1d, hu2.trans h2d,
      hcond vH u1' u2' hv (hu1.trans h1d) (hu2.trans h2d)⟩

private def domVH' {α L : ℝ} (U : tadpoleOpDomain α L) : H1Graph L := U.2.choose
private def domU1' {α L : ℝ} (U : tadpoleOpDomain α L) : H1R1 := U.2.choose_spec.choose
private def domU2' {α L : ℝ} (U : tadpoleOpDomain α L) : H1R2 L :=
  U.2.choose_spec.choose_spec.choose

private theorem domVH'_toL2L {α L : ℝ} (U : tadpoleOpDomain α L) :
    H1Graph.toL2L L (domVH' U) = (U : EnergySpace L).second :=
  U.2.choose_spec.choose_spec.choose_spec.1

private theorem domU1'_val {α L : ℝ} (U : tadpoleOpDomain α L) :
    (domU1' U).val = (HatH1Graph.derivLM L (U : EnergySpace L).first).edge1 :=
  U.2.choose_spec.choose_spec.choose_spec.2.1

private theorem domU1'_valL {α L : ℝ} (U : tadpoleOpDomain α L) :
    H1R1.valL (domU1' U) = (HatH1Graph.derivLM L (U : EnergySpace L).first).edge1 :=
  (H1R1.valL_apply _).trans (domU1'_val U)

private theorem domU2'_val {α L : ℝ} (U : tadpoleOpDomain α L) :
    (domU2' U).val = (HatH1Graph.derivLM L (U : EnergySpace L).first).edge2 :=
  U.2.choose_spec.choose_spec.choose_spec.2.2.1

private theorem domU2'_valL {α L : ℝ} (U : tadpoleOpDomain α L) :
    H1R2.valL L (domU2' U) = (HatH1Graph.derivLM L (U : EnergySpace L).first).edge2 :=
  (H1R2.valL_apply _).trans (domU2'_val U)

private theorem dom_transmission {α L : ℝ} (U : tadpoleOpDomain α L) :
    TransmissionCond α (domU1' U) (domU2' U) (domVH' U) :=
  U.2.choose_spec.choose_spec.choose_spec.2.2.2

private theorem domVH'_add {α L : ℝ} (U V : tadpoleOpDomain α L) :
    domVH' (U + V) = domVH' U + domVH' V :=
  H1Graph.toL2L_injective L <| by
    rw [domVH'_toL2L, map_add, domVH'_toL2L, domVH'_toL2L]; rfl

private theorem domVH'_smul {α L : ℝ} (c : ℂ) (U : tadpoleOpDomain α L) :
    domVH' (c • U) = c • domVH' U :=
  H1Graph.toL2L_injective L <| by
    rw [domVH'_toL2L, map_smul, domVH'_toL2L]; rfl

private theorem domU1'_add {α L : ℝ} (U V : tadpoleOpDomain α L) :
    domU1' (U + V) = domU1' U + domU1' V := by
  have h : H1R1.valL (domU1' (U + V)) = H1R1.valL (domU1' U + domU1' V) := by
    rw [map_add, domU1'_valL, domU1'_valL, domU1'_valL, Submodule.coe_add,
      EnergySpace.first_add, map_add, L2Graph.edge1_add]
  exact EdgeHm.ext_one ((H1R1.valL_apply _).symm.trans (h.trans (H1R1.valL_apply _)))

private theorem domU1'_smul {α L : ℝ} (c : ℂ) (U : tadpoleOpDomain α L) :
    domU1' (c • U) = c • domU1' U := by
  have h : H1R1.valL (domU1' (c • U)) = H1R1.valL (c • domU1' U) := by
    rw [map_smul, domU1'_valL, domU1'_valL, Submodule.coe_smul,
      EnergySpace.first_smul, map_smul, L2Graph.edge1_smul]
  exact EdgeHm.ext_one ((H1R1.valL_apply _).symm.trans (h.trans (H1R1.valL_apply _)))

private theorem domU2'_add {α L : ℝ} (U V : tadpoleOpDomain α L) :
    domU2' (U + V) = domU2' U + domU2' V := by
  have h : H1R2.valL L (domU2' (U + V)) = H1R2.valL L (domU2' U + domU2' V) := by
    rw [map_add, domU2'_valL, domU2'_valL, domU2'_valL, Submodule.coe_add,
      EnergySpace.first_add, map_add, L2Graph.edge2_add]
  exact EdgeHm.ext_one ((H1R2.valL_apply _).symm.trans (h.trans (H1R2.valL_apply _)))

private theorem domU2'_smul {α L : ℝ} (c : ℂ) (U : tadpoleOpDomain α L) :
    domU2' (c • U) = c • domU2' U := by
  have h : H1R2.valL L (domU2' (c • U)) = H1R2.valL L (c • domU2' U) := by
    rw [map_smul, domU2'_valL, domU2'_valL, Submodule.coe_smul,
      EnergySpace.first_smul, map_smul, L2Graph.edge2_smul]
  exact EdgeHm.ext_one ((H1R2.valL_apply _).symm.trans (h.trans (H1R2.valL_apply _)))

/-- The unbounded wave propagator $\mathcal{A}_\alpha$ (`main.tex` L274). -/
def tadpoleOp (α L : ℝ) : EnergySpace L →ₗ.[ℂ] EnergySpace L where
  domain := tadpoleOpDomain α L
  toFun := {
    toFun := fun U ↦
      EnergySpace.mk (H1Graph.toHatH1 L (domVH' U))
        (L2Graph.mk (H1R1.derivL (domU1' U)) (H1R2.derivL L (domU2' U)))
    map_add' := fun U V ↦ by
      refine EnergySpace.ext ?_ ?_
      · rw [EnergySpace.first_mk, EnergySpace.first_add, EnergySpace.first_mk,
          EnergySpace.first_mk, domVH'_add, map_add]
      · rw [EnergySpace.second_mk, EnergySpace.second_add, EnergySpace.second_mk,
          EnergySpace.second_mk, domU1'_add, domU2'_add, map_add, map_add]
        exact L2Graph.ext rfl rfl
    map_smul' := fun c U ↦ by
      refine EnergySpace.ext ?_ ?_
      · rw [EnergySpace.first_mk, EnergySpace.first_smul, EnergySpace.first_mk, domVH'_smul,
          map_smul, RingHom.id_apply]
      · rw [EnergySpace.second_mk, EnergySpace.second_smul, EnergySpace.second_mk, domU1'_smul,
          domU2'_smul, map_smul, map_smul, RingHom.id_apply]
        exact L2Graph.ext rfl rfl }

theorem tadpoleOp_domain (α L : ℝ) : (tadpoleOp α L).domain = tadpoleOpDomain α L := by rfl

theorem mem_tadpoleOp_domain_iff {α L : ℝ} {U : EnergySpace L} :
    U ∈ (tadpoleOp α L).domain ↔ ∃ (vH : H1Graph L) (u1' : H1R1) (u2' : H1R2 L),
      H1Graph.toL2L L vH = U.second ∧
        u1'.val = (HatH1Graph.derivLM L U.first).edge1 ∧
        u2'.val = (HatH1Graph.derivLM L U.first).edge2 ∧
        TransmissionCond α u1' u2' vH := Iff.rfl

/-- Extract the $H^1(\mathcal{R})$ second component from a vector in
$\mathcal{D}(\mathcal{A}_\alpha)$. -/
def domVH {α L : ℝ} (U : (tadpoleOp α L).domain) : H1Graph L :=
  domVH' ⟨U.1, by rw [← tadpoleOp_domain α L]; exact U.2⟩

theorem domVH_toL2L {α L : ℝ} (U : (tadpoleOp α L).domain) :
    H1Graph.toL2L L (domVH U) = (U : EnergySpace L).second :=
  domVH'_toL2L ⟨U.1, by rw [← tadpoleOp_domain α L]; exact U.2⟩

theorem tadpoleOp_apply_eq {α L : ℝ} {U : EnergySpace L} (hU : U ∈ (tadpoleOp α L).domain)
    {vH : H1Graph L} {u1' : H1R1} {u2' : H1R2 L}
    (hv : H1Graph.toL2L L vH = U.second)
    (hu1 : u1'.val = (HatH1Graph.derivLM L U.first).edge1)
    (hu2 : u2'.val = (HatH1Graph.derivLM L U.first).edge2) :
    tadpoleOp α L ⟨U, hU⟩ =
      EnergySpace.mk (H1Graph.toHatH1 L vH)
        (L2Graph.mk (H1R1.derivL u1') (H1R2.derivL L u2')) := by
  let U' : tadpoleOpDomain α L := ⟨U, by rw [← tadpoleOp_domain α L]; exact hU⟩
  have hvEq : domVH' U' = vH :=
    H1Graph.toL2L_injective L ((domVH'_toL2L U').trans hv.symm)
  have hu1Eq : domU1' U' = u1' := EdgeHm.ext_one ((domU1'_val U').trans hu1.symm)
  have hu2Eq : domU2' U' = u2' := EdgeHm.ext_one ((domU2'_val U').trans hu2.symm)
  change EnergySpace.mk (H1Graph.toHatH1 L (domVH' U'))
      (L2Graph.mk (H1R1.derivL (domU1' U')) (H1R2.derivL L (domU2' U'))) = _
  rw [hvEq, hu1Eq, hu2Eq]

theorem tadpoleOp_exists {α L : ℝ} (U : (tadpoleOp α L).domain) :
    ∃ (vH : H1Graph L) (u1' : H1R1) (u2' : H1R2 L),
      H1Graph.toL2L L vH = (U : EnergySpace L).second ∧
      u1'.val = (HatH1Graph.derivLM L (U : EnergySpace L).first).edge1 ∧
      u2'.val = (HatH1Graph.derivLM L (U : EnergySpace L).first).edge2 ∧
      TransmissionCond α u1' u2' vH ∧
      tadpoleOp α L U =
        EnergySpace.mk (H1Graph.toHatH1 L vH)
          (L2Graph.mk (H1R1.derivL u1') (H1R2.derivL L u2')) :=
  let U' : tadpoleOpDomain α L := ⟨U.1, by rw [← tadpoleOp_domain α L]; exact U.2⟩
  ⟨domVH' U', domU1' U', domU2' U', domVH'_toL2L U', domU1'_val U', domU2'_val U',
    dom_transmission U',
    tadpoleOp_apply_eq U.2 (domVH'_toL2L U') (domU1'_val U') (domU2'_val U')⟩

/-! ### 3. Proposition 3.2(1)–(2) and Domain Density (`\label{P0,U2}`) -/

private theorem conj_sub_self_eq (w : ℂ) : starRingEnd ℂ w - w = -2 * Complex.I * w.im := by
  apply Complex.ext
  · simp
  · simp; ring

/-- **Proposition 3.2(1) (`\label{P0,U2}`)**: quadratic form identity for $\mathcal{A}_\alpha$. -/
theorem inner_tadpoleOp_self {α L : ℝ} [Fact (0 < L)] (U : (tadpoleOp α L).domain) :
    ⟪tadpoleOp α L U, (U : EnergySpace L)⟫_ℂ =
      -2 * Complex.I *
        ((⟪(HatH1Graph.derivLM L (U : EnergySpace L).first).edge1,
            (H1Graph.derivL2L L (domVH U)).edge1⟫_ℂ).im +
         (⟪(HatH1Graph.derivLM L (U : EnergySpace L).first).edge2,
            (H1Graph.derivL2L L (domVH U)).edge2⟫_ℂ).im) -
      (α : ℂ) * ‖(domVH U).trace‖ ^ 2 := by
  have hL : 0 < L := Fact.out
  obtain ⟨vH, u1', u2', hv, hu1, hu2, hT, hAU⟩ := tadpoleOp_exists U
  have hvEq : domVH U = vH := H1Graph.toL2L_injective L ((domVH_toL2L U).trans hv.symm)
  rw [hvEq, hAU, EnergySpace.inner_eq, EnergySpace.first_mk, EnergySpace.second_mk]
  rw [HatH1Graph.inner_eq, H1Graph.derivLM_toHatH1, L2Graph.inner_eq, L2Graph.inner_eq,
    L2Graph.edge1_mk, L2Graph.edge2_mk, H1R1.derivL_apply, H1R2.derivL_apply,
    ← hv, H1Graph.toL2L_edge1, H1Graph.toL2L_edge2,
    ← hu1, ← hu2, H1Graph.derivL2L_edge1, H1Graph.derivL2L_edge2]
  have hibp1 := ibp_H1R1 u1' vH.edge1
  rw [← vH.trace_eq_edge1_traceZero] at hibp1
  have hibp2 := ibp_H1R2 hL u2' vH.edge2
  have huv1 : ⟪vH.edge1.deriv, u1'.val⟫_ℂ + ⟪u1'.deriv, vH.edge1.val⟫_ℂ =
      -2 * Complex.I * (⟪u1'.val, vH.edge1.deriv⟫_ℂ).im -
        starRingEnd ℂ u1'.traceZero * vH.trace := by
    have h1 : ⟪u1'.deriv, vH.edge1.val⟫_ℂ =
        -starRingEnd ℂ u1'.traceZero * vH.trace - ⟪u1'.val, vH.edge1.deriv⟫_ℂ :=
      eq_sub_of_add_eq hibp1
    have hconj : ⟪vH.edge1.deriv, u1'.val⟫_ℂ = starRingEnd ℂ ⟪u1'.val, vH.edge1.deriv⟫_ℂ :=
      (inner_conj_symm _ _).symm
    rw [h1, hconj]
    have hs := conj_sub_self_eq ⟪u1'.val, vH.edge1.deriv⟫_ℂ
    linear_combination hs
  have huv2 : ⟪vH.edge2.deriv, u2'.val⟫_ℂ + ⟪u2'.deriv, vH.edge2.val⟫_ℂ =
      -2 * Complex.I * (⟪u2'.val, vH.edge2.deriv⟫_ℂ).im +
        (starRingEnd ℂ u2'.traceL - starRingEnd ℂ u2'.traceZero) * vH.trace := by
    have h2 : ⟪u2'.deriv, vH.edge2.val⟫_ℂ =
        (starRingEnd ℂ u2'.traceL * vH.edge2.traceL -
          starRingEnd ℂ u2'.traceZero * vH.edge2.traceZero) - ⟪u2'.val, vH.edge2.deriv⟫_ℂ :=
      eq_sub_of_add_eq hibp2
    have hconj : ⟪vH.edge2.deriv, u2'.val⟫_ℂ = starRingEnd ℂ ⟪u2'.val, vH.edge2.deriv⟫_ℂ :=
      (inner_conj_symm _ _).symm
    rw [h2, ← vH.trace_eq_edge2_traceL, ← vH.trace_eq_edge2_traceZero, hconj]
    have hs := conj_sub_self_eq ⟪u2'.val, vH.edge2.deriv⟫_ℂ
    linear_combination hs
  have hTconj : starRingEnd ℂ (u1'.traceZero + u2'.traceZero - u2'.traceL) =
      (α : ℂ) * starRingEnd ℂ vH.trace := by
    rw [hT, map_mul, Complex.conj_ofReal]
  have hnorm : starRingEnd ℂ vH.trace * vH.trace = (‖vH.trace‖ ^ 2 : ℂ) := Complex.conj_mul' _
  calc
    ⟪vH.edge1.deriv, u1'.val⟫_ℂ + ⟪vH.edge2.deriv, u2'.val⟫_ℂ +
        (⟪u1'.deriv, vH.edge1.val⟫_ℂ + ⟪u2'.deriv, vH.edge2.val⟫_ℂ)
        = (⟪vH.edge1.deriv, u1'.val⟫_ℂ + ⟪u1'.deriv, vH.edge1.val⟫_ℂ) +
          (⟪vH.edge2.deriv, u2'.val⟫_ℂ + ⟪u2'.deriv, vH.edge2.val⟫_ℂ) := by ring
    _ = -2 * Complex.I * ((⟪u1'.val, vH.edge1.deriv⟫_ℂ).im +
            (⟪u2'.val, vH.edge2.deriv⟫_ℂ).im) -
          starRingEnd ℂ (u1'.traceZero + u2'.traceZero - u2'.traceL) * vH.trace := by
        rw [huv1, huv2, map_sub, map_add]; ring
    _ = -2 * Complex.I * ((⟪u1'.val, vH.edge1.deriv⟫_ℂ).im +
            (⟪u2'.val, vH.edge2.deriv⟫_ℂ).im) - (α : ℂ) * ‖vH.trace‖ ^ 2 := by
        rw [hTconj, mul_assoc (α : ℂ), hnorm]

theorem inner_tadpoleOp_self_with_vh {α L : ℝ} [Fact (0 < L)] {U : (tadpoleOp α L).domain}
    {vH : H1Graph L} (hv : H1Graph.toL2L L vH = (U : EnergySpace L).second) :
    ⟪tadpoleOp α L U, (U : EnergySpace L)⟫_ℂ =
      -2 * Complex.I *
        ((⟪(HatH1Graph.derivLM L (U : EnergySpace L).first).edge1,
            (H1Graph.derivL2L L vH).edge1⟫_ℂ).im +
         (⟪(HatH1Graph.derivLM L (U : EnergySpace L).first).edge2,
            (H1Graph.derivL2L L vH).edge2⟫_ℂ).im) -
      (α : ℂ) * ‖vH.trace‖ ^ 2 := by
  have hvEq : domVH U = vH := H1Graph.toL2L_injective L ((domVH_toL2L U).trans hv.symm)
  simpa [hvEq] using inner_tadpoleOp_self U

/-- **Proposition 3.2(2) (`\label{P0}`)**: $(\mathcal{A}_\alpha, \mathcal{D}(\mathcal{A}_\alpha))$
is closed on $\mathcal{H}$. -/
theorem isClosed_tadpoleOp {α L : ℝ} [Fact (0 < L)] : (tadpoleOp α L).IsClosed := by
  have hL : 0 < L := Fact.out
  change IsClosed ((tadpoleOp α L).graph : Set (EnergySpace L × EnergySpace L))
  rw [← isSeqClosed_iff_isClosed]
  rintro seq p hseq hlim
  have hp1 : Tendsto (fun n ↦ (seq n).1) atTop (𝓝 p.1) :=
    continuous_fst.continuousAt.tendsto.comp hlim
  have hp2 : Tendsto (fun n ↦ (seq n).2) atTop (𝓝 p.2) :=
    continuous_snd.continuousAt.tendsto.comp hlim
  have hmem : ∀ n, ∃ U : (tadpoleOp α L).domain,
      (U : EnergySpace L) = (seq n).1 ∧ tadpoleOp α L U = (seq n).2 :=
    fun n ↦ (LinearPMap.mem_graph_iff _).1 (hseq n)
  choose U h1U h2s using hmem
  let U' : ℕ → tadpoleOpDomain α L :=
    fun n ↦ ⟨(U n : EnergySpace L), by rw [← tadpoleOp_domain α L]; exact (U n).2⟩
  have h1s : ∀ n, (U' n : EnergySpace L) = (seq n).1 := h1U
  have hv_cauchy : CauchySeq (fun n ↦ domVH' (U' n)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hc1 := hp1.cauchySeq
    have hc2 := hp2.cauchySeq
    rw [Metric.cauchySeq_iff] at hc1 hc2
    obtain ⟨N₁, hN₁⟩ := hc1 (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := hc2 (ε / 2) (half_pos hε)
    refine ⟨max N₁ N₂, fun m hm n hn ↦ ?_⟩
    have hm1 := hN₁ m (le_trans (le_max_left _ _) hm) n (le_trans (le_max_left _ _) hn)
    have hm2 := hN₂ m (le_trans (le_max_right _ _) hm) n (le_trans (le_max_right _ _) hn)
    have hfirst_m : (seq m).1.second = H1Graph.toL2L L (domVH' (U' m)) := by
      rw [← h1s m]; exact (domVH'_toL2L (U' m)).symm
    have hfirst_n : (seq n).1.second = H1Graph.toL2L L (domVH' (U' n)) := by
      rw [← h1s n]; exact (domVH'_toL2L (U' n)).symm
    have hsec_m : (seq m).2.first = H1Graph.toHatH1 L (domVH' (U' m)) := by
      rw [← h2s m]; rfl
    have hsec_n : (seq n).2.first = H1Graph.toHatH1 L (domVH' (U' n)) := by
      rw [← h2s n]; rfl
    have hL2 : ‖H1Graph.toL2L L (domVH' (U' m) - domVH' (U' n))‖ ≤ dist (seq m).1 (seq n).1 := by
      rw [map_sub, hfirst_m.symm, hfirst_n.symm, ← EnergySpace.second_sub, dist_eq_norm]
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [EnergySpace.norm_sq_eq]; linarith [sq_nonneg ‖((seq m).1 - (seq n).1).first‖]
    have hDeriv : ‖H1Graph.derivL2L L (domVH' (U' m) - domVH' (U' n))‖ ≤
        dist (seq m).2 (seq n).2 := by
      rw [← H1Graph.derivLM_toHatH1, ← HatH1Graph.derivLIE_apply]
      change ‖HatH1Graph.derivLIE L (H1Graph.toHatH1 L (domVH' (U' m) - domVH' (U' n)))‖ ≤ _
      rw [(HatH1Graph.derivLIE L).norm_map, map_sub, hsec_m.symm, hsec_n.symm,
        ← EnergySpace.first_sub, dist_eq_norm]
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [EnergySpace.norm_sq_eq]; linarith [sq_nonneg ‖((seq m).2 - (seq n).2).second‖]
    have hsq : ‖domVH' (U' m) - domVH' (U' n)‖ ^ 2 ≤ (dist (seq m).1 (seq n).1) ^ 2 +
        (dist (seq m).2 (seq n).2) ^ 2 := by
      rw [H1Graph.norm_sq_eq]
      exact (add_le_add (pow_le_pow_left₀ (norm_nonneg _) hDeriv 2)
        (pow_le_pow_left₀ (norm_nonneg _) hL2 2)).trans_eq (add_comm _ _)
    have hsum : dist (seq m).1 (seq n).1 + dist (seq m).2 (seq n).2 < ε := by linarith
    have hnorm : ‖domVH' (U' m) - domVH' (U' n)‖ ≤
        dist (seq m).1 (seq n).1 + dist (seq m).2 (seq n).2 :=
      le_of_sq_le_sq (hsq.trans (by
        nlinarith [(dist_nonneg : 0 ≤ dist (seq m).1 (seq n).1),
          (dist_nonneg : 0 ≤ dist (seq m).2 (seq n).2)])) (by positivity)
    exact lt_of_le_of_lt (by simpa [dist_eq_norm] using hnorm) hsum
  obtain ⟨vH, hvH⟩ := cauchySeq_tendsto_of_complete hv_cauchy
  have hderiv_cont : Continuous (HatH1Graph.derivLM L) := by
    have hfun : (HatH1Graph.derivLM L : HatH1Graph L → L2Graph L) = fun q ↦
        (HatH1Graph.derivLIE L q : zeroMeanL2GraphSubmodule L).1 := by
      ext1 q; exact (HatH1Graph.derivLIE_apply L q).symm
    rw [hfun]
    exact continuous_subtype_val.comp (HatH1Graph.derivLIE L).continuous
  have hu1_cauchy : CauchySeq (fun n ↦ domU1' (U' n)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hc1 := hp1.cauchySeq
    have hc2 := hp2.cauchySeq
    rw [Metric.cauchySeq_iff] at hc1 hc2
    obtain ⟨N₁, hN₁⟩ := hc1 (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := hc2 (ε / 2) (half_pos hε)
    refine ⟨max N₁ N₂, fun m hm n hn ↦ ?_⟩
    have hm1 := hN₁ m (le_trans (le_max_left _ _) hm) n (le_trans (le_max_left _ _) hn)
    have hm2 := hN₂ m (le_trans (le_max_right _ _) hm) n (le_trans (le_max_right _ _) hn)
    rw [dist_eq_norm] at hm1 hm2
    have hv_diff : H1R1.valL (domU1' (U' m) - domU1' (U' n)) =
        (HatH1Graph.derivLM L ((seq m).1 - (seq n).1).first).edge1 := by
      rw [map_sub, domU1'_valL, domU1'_valL, h1s m, h1s n,
        EnergySpace.first_sub, map_sub, L2Graph.edge1_sub]
    have hd_diff : H1R1.derivL (domU1' (U' m) - domU1' (U' n)) =
        ((seq m).2 - (seq n).2).second.edge1 := by
      rw [map_sub, ← h2s m, ← h2s n]; rfl
    have hnv : ‖(domU1' (U' m) - domU1' (U' n)).val‖ ≤ dist (seq m).1 (seq n).1 := by
      rw [← H1R1.valL_apply, hv_diff, dist_eq_norm]
      refine (L2Graph.norm_edge1_le _).trans ?_
      rw [← HatH1Graph.derivLIE_apply L ((seq m).1 - (seq n).1).first]
      change ‖HatH1Graph.derivLIE L ((seq m).1 - (seq n).1).first‖ ≤ _
      rw [(HatH1Graph.derivLIE L).norm_map]
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [EnergySpace.norm_sq_eq]; linarith [sq_nonneg ‖((seq m).1 - (seq n).1).second‖]
    have hnd : ‖(domU1' (U' m) - domU1' (U' n)).deriv‖ ≤ dist (seq m).2 (seq n).2 := by
      rw [← H1R1.derivL_apply, hd_diff, dist_eq_norm]
      refine (L2Graph.norm_edge1_le _).trans ?_
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [EnergySpace.norm_sq_eq]; linarith [sq_nonneg ‖((seq m).2 - (seq n).2).first‖]
    have hsq : ‖domU1' (U' m) - domU1' (U' n)‖ ^ 2 ≤ (dist (seq m).1 (seq n).1) ^ 2 +
        (dist (seq m).2 (seq n).2) ^ 2 := by
      rw [EdgeHm.norm_sq_one_eq]
      exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hnv 2)
        (pow_le_pow_left₀ (norm_nonneg _) hnd 2)
    have hnorm : ‖domU1' (U' m) - domU1' (U' n)‖ ≤
        dist (seq m).1 (seq n).1 + dist (seq m).2 (seq n).2 :=
      le_of_sq_le_sq (hsq.trans (by
        nlinarith [(dist_nonneg : 0 ≤ dist (seq m).1 (seq n).1),
          (dist_nonneg : 0 ≤ dist (seq m).2 (seq n).2)])) (by positivity)
    simp only [dist_eq_norm] at hnorm hnv hnd ⊢
    linarith
  obtain ⟨u1', hu1'⟩ := cauchySeq_tendsto_of_complete hu1_cauchy
  have hu2_cauchy : CauchySeq (fun n ↦ domU2' (U' n)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hc1 := hp1.cauchySeq
    have hc2 := hp2.cauchySeq
    rw [Metric.cauchySeq_iff] at hc1 hc2
    obtain ⟨N₁, hN₁⟩ := hc1 (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := hc2 (ε / 2) (half_pos hε)
    refine ⟨max N₁ N₂, fun m hm n hn ↦ ?_⟩
    have hm1 := hN₁ m (le_trans (le_max_left _ _) hm) n (le_trans (le_max_left _ _) hn)
    have hm2 := hN₂ m (le_trans (le_max_right _ _) hm) n (le_trans (le_max_right _ _) hn)
    rw [dist_eq_norm] at hm1 hm2
    have hv_diff : H1R2.valL L (domU2' (U' m) - domU2' (U' n)) =
        (HatH1Graph.derivLM L ((seq m).1 - (seq n).1).first).edge2 := by
      rw [map_sub, domU2'_valL, domU2'_valL, h1s m, h1s n,
        EnergySpace.first_sub, map_sub, L2Graph.edge2_sub]
    have hd_diff : H1R2.derivL L (domU2' (U' m) - domU2' (U' n)) =
        ((seq m).2 - (seq n).2).second.edge2 := by
      rw [map_sub, ← h2s m, ← h2s n]; rfl
    have hnv : ‖(domU2' (U' m) - domU2' (U' n)).val‖ ≤ dist (seq m).1 (seq n).1 := by
      rw [← H1R2.valL_apply, hv_diff, dist_eq_norm]
      refine (L2Graph.norm_edge2_le _).trans ?_
      rw [← HatH1Graph.derivLIE_apply L ((seq m).1 - (seq n).1).first]
      change ‖HatH1Graph.derivLIE L ((seq m).1 - (seq n).1).first‖ ≤ _
      rw [(HatH1Graph.derivLIE L).norm_map]
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [EnergySpace.norm_sq_eq]; linarith [sq_nonneg ‖((seq m).1 - (seq n).1).second‖]
    have hnd : ‖(domU2' (U' m) - domU2' (U' n)).deriv‖ ≤ dist (seq m).2 (seq n).2 := by
      rw [← H1R2.derivL_apply, hd_diff, dist_eq_norm]
      refine (L2Graph.norm_edge2_le _).trans ?_
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [EnergySpace.norm_sq_eq]; linarith [sq_nonneg ‖((seq m).2 - (seq n).2).first‖]
    have hsq : ‖domU2' (U' m) - domU2' (U' n)‖ ^ 2 ≤ (dist (seq m).1 (seq n).1) ^ 2 +
        (dist (seq m).2 (seq n).2) ^ 2 := by
      rw [EdgeHm.norm_sq_one_eq]
      exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hnv 2)
        (pow_le_pow_left₀ (norm_nonneg _) hnd 2)
    have hnorm : ‖domU2' (U' m) - domU2' (U' n)‖ ≤
        dist (seq m).1 (seq n).1 + dist (seq m).2 (seq n).2 :=
      le_of_sq_le_sq (hsq.trans (by
        nlinarith [(dist_nonneg : 0 ≤ dist (seq m).1 (seq n).1),
          (dist_nonneg : 0 ≤ dist (seq m).2 (seq n).2)])) (by positivity)
    simp only [dist_eq_norm] at hnorm hnv hnd ⊢
    linarith
  obtain ⟨u2', hu2'⟩ := cauchySeq_tendsto_of_complete hu2_cauchy
  have hv_lim : H1Graph.toL2L L vH = p.1.second := by
    have ht1 : Tendsto (fun n ↦ H1Graph.toL2L L (domVH' (U' n))) atTop (𝓝 (H1Graph.toL2L L vH)) :=
      (H1Graph.toL2L L).continuous.tendsto _ |>.comp hvH
    have ht2 : Tendsto (fun n ↦ (seq n).1.second) atTop (𝓝 p.1.second) := by
      simpa only [Function.comp_def, EnergySpace.secondL_apply] using
        (EnergySpace.secondL L).continuous.tendsto _ |>.comp hp1
    have heq : (fun n ↦ H1Graph.toL2L L (domVH' (U' n))) = fun n ↦ (seq n).1.second := by
      ext1 n; rw [← h1s n]; exact domVH'_toL2L (U' n)
    exact tendsto_nhds_unique ht1 (heq ▸ ht2)
  have hu1_val : u1'.val = (HatH1Graph.derivLM L p.1.first).edge1 := by
    have ht1 : Tendsto (fun n ↦ H1R1.valL (domU1' (U' n))) atTop (𝓝 (H1R1.valL u1')) :=
      H1R1.valL.continuous.tendsto _ |>.comp hu1'
    have ht2 : Tendsto (fun n ↦ (HatH1Graph.derivLM L (seq n).1.first).edge1) atTop
        (𝓝 (HatH1Graph.derivLM L p.1.first).edge1) := by
      have hfst : Tendsto (fun n ↦ (seq n).1.first) atTop (𝓝 p.1.first) := by
        simpa only [Function.comp_def, EnergySpace.firstL_apply] using
          (EnergySpace.firstL L).continuous.tendsto _ |>.comp hp1
      simpa only [Function.comp_def, L2Graph.edge1L_apply] using
        (L2Graph.edge1L L).continuous.tendsto _ |>.comp (hderiv_cont.tendsto _ |>.comp hfst)
    have heq : (fun n ↦ H1R1.valL (domU1' (U' n))) =
        fun n ↦ (HatH1Graph.derivLM L (seq n).1.first).edge1 := by
      ext1 n; rw [← h1s n]; exact domU1'_valL (U' n)
    have hu1_valL : H1R1.valL u1' = (HatH1Graph.derivLM L p.1.first).edge1 :=
      tendsto_nhds_unique ht1 (heq ▸ ht2)
    exact (H1R1.valL_apply u1').symm.trans hu1_valL
  have hu2_val : u2'.val = (HatH1Graph.derivLM L p.1.first).edge2 := by
    have ht1 : Tendsto (fun n ↦ H1R2.valL L (domU2' (U' n))) atTop (𝓝 (H1R2.valL L u2')) :=
      (H1R2.valL L).continuous.tendsto _ |>.comp hu2'
    have ht2 : Tendsto (fun n ↦ (HatH1Graph.derivLM L (seq n).1.first).edge2) atTop
        (𝓝 (HatH1Graph.derivLM L p.1.first).edge2) := by
      have hfst : Tendsto (fun n ↦ (seq n).1.first) atTop (𝓝 p.1.first) := by
        simpa only [Function.comp_def, EnergySpace.firstL_apply] using
          (EnergySpace.firstL L).continuous.tendsto _ |>.comp hp1
      simpa only [Function.comp_def, L2Graph.edge2L_apply] using
        (L2Graph.edge2L L).continuous.tendsto _ |>.comp (hderiv_cont.tendsto _ |>.comp hfst)
    have heq : (fun n ↦ H1R2.valL L (domU2' (U' n))) =
        fun n ↦ (HatH1Graph.derivLM L (seq n).1.first).edge2 := by
      ext1 n; rw [← h1s n]; exact domU2'_valL (U' n)
    have hu2_valL : H1R2.valL L u2' = (HatH1Graph.derivLM L p.1.first).edge2 :=
      tendsto_nhds_unique ht1 (heq ▸ ht2)
    exact (H1R2.valL_apply u2').symm.trans hu2_valL
  have hTrans : TransmissionCond α u1' u2' vH := by
    have ht1 : Tendsto (fun n ↦ (domU1' (U' n)).traceZero) atTop (𝓝 u1'.traceZero) := by
      simpa only [Function.comp_def, H1R1.traceZeroL_apply] using
        H1R1.traceZeroL.continuous.tendsto _ |>.comp hu1'
    have ht2 : Tendsto (fun n ↦ (domU2' (U' n)).traceZero) atTop (𝓝 u2'.traceZero) := by
      simpa only [Function.comp_def, H1R2.traceZeroL_apply hL] using
        (H1R2.traceZeroL hL).continuous.tendsto _ |>.comp hu2'
    have ht3 : Tendsto (fun n ↦ (domU2' (U' n)).traceL) atTop (𝓝 u2'.traceL) := by
      simpa only [Function.comp_def, H1R2.traceLL_apply hL] using
        (H1R2.traceLL hL).continuous.tendsto _ |>.comp hu2'
    have htv : Tendsto (fun n ↦ (α : ℂ) * (domVH' (U' n)).trace) atTop
        (𝓝 ((α : ℂ) * vH.trace)) :=
      tendsto_const_nhds.mul (by simpa only [Function.comp_def, H1Graph.traceL_apply] using
        (H1Graph.traceL L).continuous.tendsto _ |>.comp hvH)
    have heq : (fun n ↦ (domU1' (U' n)).traceZero + (domU2' (U' n)).traceZero -
        (domU2' (U' n)).traceL) = fun n ↦ (α : ℂ) * (domVH' (U' n)).trace := by
      ext1 n; exact dom_transmission (U' n)
    exact tendsto_nhds_unique ((ht1.add ht2).sub ht3) (heq ▸ htv)
  have hp1_dom : p.1 ∈ (tadpoleOp α L).domain := ⟨vH, u1', u2', hv_lim, hu1_val, hu2_val, hTrans⟩
  have htoHat_cont : Continuous (H1Graph.toHatH1 L) := by
    have hmem_z : ∀ f : H1Graph L, H1Graph.derivL2L L f ∈ zeroMeanL2GraphSubmodule L := fun f ↦ by
      rw [← H1Graph.derivLM_toHatH1, ← HatH1Graph.derivLIE_apply]
      exact (HatH1Graph.derivLIE L (H1Graph.toHatH1 L f)).2
    have hfun : (H1Graph.toHatH1 L : H1Graph L → HatH1Graph L) = fun f ↦
        (HatH1Graph.derivLIE L).symm ⟨H1Graph.derivL2L L f, hmem_z f⟩ := by
      ext1 f; apply (HatH1Graph.derivLIE L).injective
      rw [LinearIsometryEquiv.apply_symm_apply]
      ext1; simp [HatH1Graph.derivLIE_apply, H1Graph.derivLM_toHatH1]
    rw [hfun]
    exact (HatH1Graph.derivLIE L).symm.continuous.comp
      ((H1Graph.derivL2L L).continuous.subtype_mk hmem_z)
  have hp2_first : H1Graph.toHatH1 L vH = p.2.first := by
    have ht1 : Tendsto (fun n ↦ H1Graph.toHatH1 L (domVH' (U' n))) atTop
        (𝓝 (H1Graph.toHatH1 L vH)) :=
      htoHat_cont.tendsto _ |>.comp hvH
    have ht2 : Tendsto (fun n ↦ (seq n).2.first) atTop (𝓝 p.2.first) := by
      simpa only [Function.comp_def, EnergySpace.firstL_apply] using
        (EnergySpace.firstL L).continuous.tendsto _ |>.comp hp2
    have heq : (fun n ↦ H1Graph.toHatH1 L (domVH' (U' n))) = fun n ↦ (seq n).2.first := by
      ext1 n; rw [← h2s n]; rfl
    exact tendsto_nhds_unique ht1 (heq ▸ ht2)
  have hp2_e1 : H1R1.derivL u1' = p.2.second.edge1 := by
    have ht1 : Tendsto (fun n ↦ H1R1.derivL (domU1' (U' n))) atTop (𝓝 (H1R1.derivL u1')) :=
      H1R1.derivL.continuous.tendsto _ |>.comp hu1'
    have ht2 : Tendsto (fun n ↦ (seq n).2.second.edge1) atTop (𝓝 p.2.second.edge1) := by
      have hsnd : Tendsto (fun n ↦ (seq n).2.second) atTop (𝓝 p.2.second) := by
        simpa only [Function.comp_def, EnergySpace.secondL_apply] using
          (EnergySpace.secondL L).continuous.tendsto _ |>.comp hp2
      simpa only [Function.comp_def, L2Graph.edge1L_apply] using
        (L2Graph.edge1L L).continuous.tendsto _ |>.comp hsnd
    have heq : (fun n ↦ H1R1.derivL (domU1' (U' n))) = fun n ↦ (seq n).2.second.edge1 := by
      ext1 n; rw [← h2s n]; rfl
    exact tendsto_nhds_unique ht1 (heq ▸ ht2)
  have hp2_e2 : H1R2.derivL L u2' = p.2.second.edge2 := by
    have ht1 : Tendsto (fun n ↦ H1R2.derivL L (domU2' (U' n))) atTop (𝓝 (H1R2.derivL L u2')) :=
      (H1R2.derivL L).continuous.tendsto _ |>.comp hu2'
    have ht2 : Tendsto (fun n ↦ (seq n).2.second.edge2) atTop (𝓝 p.2.second.edge2) := by
      have hsnd : Tendsto (fun n ↦ (seq n).2.second) atTop (𝓝 p.2.second) := by
        simpa only [Function.comp_def, EnergySpace.secondL_apply] using
          (EnergySpace.secondL L).continuous.tendsto _ |>.comp hp2
      simpa only [Function.comp_def, L2Graph.edge2L_apply] using
        (L2Graph.edge2L L).continuous.tendsto _ |>.comp hsnd
    have heq : (fun n ↦ H1R2.derivL L (domU2' (U' n))) = fun n ↦ (seq n).2.second.edge2 := by
      ext1 n; rw [← h2s n]; rfl
    exact tendsto_nhds_unique ht1 (heq ▸ ht2)
  refine (tadpoleOp α L).mem_graph_iff.2 ⟨⟨p.1, hp1_dom⟩, rfl, ?_⟩
  rw [tadpoleOp_apply_eq hp1_dom hv_lim hu1_val hu2_val]
  exact EnergySpace.ext hp2_first (L2Graph.ext hp2_e1 hp2_e2)

theorem dense_tadpoleOpDomain {α L : ℝ} [Fact (0 < L)] :
    Dense ((tadpoleOp α L).domain : Set (EnergySpace L)) := by
  have hL : 0 < L := Fact.out
  rw [Metric.dense_iff]
  rintro U ε hε
  let g := HatH1Graph.derivLIE L U.first
  obtain ⟨u1', hu1'0, hu1'_lt⟩ :=
    exists_testH1R1_norm_sub_lt (g : L2Graph L).edge1 (by linarith : 0 < ε / 4)
  obtain ⟨u2', hu2'0, hu2'L, hu2'_int, hu2'_lt⟩ :=
    exists_zeroMean_testH1R2_norm_sub_lt hL g (by linarith : 0 < ε / 4)
  obtain ⟨v1, hv10, hv1_lt⟩ := exists_testH1R1_norm_sub_lt U.second.edge1 (by linarith : 0 < ε / 4)
  obtain ⟨v2, hv20, hv2L, hv2_lt⟩ :=
    exists_testH1R2_norm_sub_lt hL U.second.edge2 (by linarith : 0 < ε / 4)
  let gU : zeroMeanL2GraphSubmodule L := ⟨L2Graph.mk (H1R1.valL u1') (H1R2.valL L u2'),
    (mem_zeroMeanL2GraphSubmodule_iff hL).2 (by
      rw [L2Graph.edge2_mk, H1R2.valL_apply]; exact hu2'_int)⟩
  let u := (HatH1Graph.derivLIE L).symm gU
  let vH := H1Graph.mk v1 v2 (hv10.trans hv20.symm) (hv10.trans hv2L.symm)
  have hu_deriv : HatH1Graph.derivLM L u = gU.1 := by
    have h1 := (HatH1Graph.derivLIE L).apply_symm_apply gU
    exact (HatH1Graph.derivLIE_apply L u).symm.trans (congrArg Subtype.val h1)
  have hTrans : TransmissionCond α u1' u2' vH := by
    unfold TransmissionCond
    rw [hu1'0, hu2'0, hu2'L, H1Graph.trace_mk, hv10]; ring
  let W : EnergySpace L := EnergySpace.mk u (H1Graph.toL2L L vH)
  have hW_mem : W ∈ (tadpoleOp α L).domain :=
    ⟨vH, u1', u2', rfl,
      by rw [EnergySpace.first_mk, hu_deriv, L2Graph.edge1_mk, H1R1.valL_apply],
      by rw [EnergySpace.first_mk, hu_deriv, L2Graph.edge2_mk, H1R2.valL_apply], hTrans⟩
  refine ⟨W, ?_, hW_mem⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have h1 : ‖W.first - U.first‖ ≤ ‖H1R1.valL u1' - (g : L2Graph L).edge1‖ +
      ‖H1R2.valL L u2' - (g : L2Graph L).edge2‖ := by
    rw [← (HatH1Graph.derivLIE L).norm_map (W.first - U.first), map_sub]
    have hsub_sq : ‖((HatH1Graph.derivLIE L W.first : zeroMeanL2GraphSubmodule L) : L2Graph L) -
        ((HatH1Graph.derivLIE L U.first : zeroMeanL2GraphSubmodule L) : L2Graph L)‖ ^ 2 =
        ‖H1R1.valL u1' - (g : L2Graph L).edge1‖ ^ 2 +
          ‖H1R2.valL L u2' - (g : L2Graph L).edge2‖ ^ 2 := by
      rw [HatH1Graph.derivLIE_apply, EnergySpace.first_mk, hu_deriv, L2Graph.norm_sq_eq]; rfl
    refine le_of_sq_le_sq ?_ (by positivity)
    change ‖((HatH1Graph.derivLIE L W.first : zeroMeanL2GraphSubmodule L) : L2Graph L) -
        ((HatH1Graph.derivLIE L U.first : zeroMeanL2GraphSubmodule L) : L2Graph L)‖ ^ 2 ≤ _
    rw [hsub_sq]; nlinarith [norm_nonneg (H1R1.valL u1' - (g : L2Graph L).edge1),
      norm_nonneg (H1R2.valL L u2' - (g : L2Graph L).edge2)]
  have h2 : ‖W.second - U.second‖ ≤
      ‖H1R1.valL v1 - U.second.edge1‖ + ‖H1R2.valL L v2 - U.second.edge2‖ := by
    have hsub_sq : ‖W.second - U.second‖ ^ 2 =
        ‖H1R1.valL v1 - U.second.edge1‖ ^ 2 + ‖H1R2.valL L v2 - U.second.edge2‖ ^ 2 := by
      rw [L2Graph.norm_sq_eq, L2Graph.edge1_sub, L2Graph.edge2_sub,
        show W.second = H1Graph.toL2L L vH from rfl, H1Graph.toL2L_edge1, H1Graph.toL2L_edge2,
        H1Graph.edge1_mk, H1Graph.edge2_mk, ← H1R1.valL_apply, ← H1R2.valL_apply]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [hsub_sq]; nlinarith [norm_nonneg (H1R1.valL v1 - U.second.edge1),
      norm_nonneg (H1R2.valL L v2 - U.second.edge2)]
  have hW : ‖W - U‖ ≤ ‖W.first - U.first‖ + ‖W.second - U.second‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [EnergySpace.norm_sq_eq, EnergySpace.first_sub, EnergySpace.second_sub]
    nlinarith [norm_nonneg (W.first - U.first), norm_nonneg (W.second - U.second)]
  linarith

end Papers.arxiv_2404_18295
