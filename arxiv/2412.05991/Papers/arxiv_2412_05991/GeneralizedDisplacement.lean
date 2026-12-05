module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Sowa, J. Fransson, "Nonlocal coherent
   states in an infinite array of boson sites", arXiv:2412.05991 (v1),
   https://arxiv.org/abs/2412.05991. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SymmetricFock.WeylConjugation
public import PaperLib.Analysis.UnboundedOperator.EssentialSelfAdjoint
public import Papers.arxiv_2412_05991.CollectiveOperatorClosures
public import Papers.arxiv_2412_05991.GeneralizedNcsSpectrum
public import TauCeti.Analysis.Semigroups.Group.Stone.Unbounded

import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Generalized Displacement Operators and Stone Generator Theory

Formalizes the skew-adjointness and essential self-adjointness of collective field operators
(Corollary 1 `\label{cor_C_closed}`, second assertion), the generalized bosonic displacement
operators $D_s = \exp(C_s^\dagger - C_s)$ and $D_{s, \vec{z}}$ (Section 6.3),
the fundamental displacement identity $D_s |1\rangle = |s^*\rangle$ (Theorem 3 `\label{theor_D}`)
and $D_{s, \vec{z}} |1\rangle = |s^*, \vec{z}^*\rangle$, the collective
commutator $[C_s^\dagger, -C_s] = P_1(2\sigma)$ on $D(\hat{N})$, and the normal-ordered
Baker–Campbell–Hausdorff expansion under standard Lean axioms
(`arXiv:2412.05991v1`, Section 3, lines 527–529, 568–615; Subsection 6.3, lines 1004–1016).
-/

public section

noncomputable section

open Complex Filter Finset MeasureTheory PaperLib Submodule
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap NNReal Topology

namespace Papers.arxiv_2412_05991

/-! ### Symmetric Fock Weyl $C_0$-group and skew-adjointness of `antiFieldOp` -/

section SymFockWeylGroup

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma symFock_dense_numberOpSqrt_domain :
    Dense ((SymmetricFock.numberOpSqrt (H := H)).domain : Set (SymmetricFock.SymFock H)) := by
  rw [SymmetricFock.numberOpSqrt_def, SymmetricFock.fockWeightOp_domain]
  exact SymmetricFock.dense_fockWeightDomain _

private lemma inner_self_eq_ofReal_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (v : E) : ⟪v, v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl

private lemma inner_real_smul_self_im (t : ℝ) (f : H) :
    (⟪(t : ℂ) • f, f⟫_ℂ).im = 0 := by
  have h : ⟪(t : ℂ) • f, f⟫_ℂ = ((t * ‖f‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_smul_left, Complex.conj_ofReal, inner_self_eq_ofReal_norm_sq]; push_cast; rfl
  rw [h, Complex.ofReal_im]

private lemma inner_real_smul_real_smul_im (s t : ℝ) (f : H) :
    (⟪(s : ℂ) • f, (t : ℂ) • f⟫_ℂ).im = 0 := by
  have h : ⟪(s : ℂ) • f, (t : ℂ) • f⟫_ℂ = ((s * t * ‖f‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, inner_self_eq_ofReal_norm_sq]
    push_cast; ring
  rw [h, Complex.ofReal_im]

/-- One-parameter strongly continuous unitary Weyl group $t \mapsto W(tf)$ on
`SymmetricFock.SymFock H`. -/
def weylLineGroup (f : H) :
    TauCeti.Semigroups.StronglyContinuousGroup (SymmetricFock.SymFock H) where
  toFun t :=
    (SymmetricFock.weylOp ((t : ℂ) • f)).toContinuousLinearEquiv.toContinuousLinearMap
      |>.restrictScalars ℝ
  map_zero' := by
    refine ContinuousLinearMap.ext fun Ψ ↦ ?_
    change SymmetricFock.weylOp (((0 : ℝ) : ℂ) • f) Ψ = Ψ
    rw [Complex.ofReal_zero, zero_smul, SymmetricFock.weylOp_zero]; rfl
  map_add' s t := by
    refine ContinuousLinearMap.ext fun Ψ ↦ ?_
    change SymmetricFock.weylOp (((s + t : ℝ) : ℂ) • f) Ψ =
      SymmetricFock.weylOp ((s : ℂ) • f) (SymmetricFock.weylOp ((t : ℂ) • f) Ψ)
    rw [SymmetricFock.weylOp_comp_apply, inner_real_smul_real_smul_im, Complex.ofReal_zero,
      mul_zero, Complex.exp_zero, one_smul, Complex.ofReal_add, add_smul]
  continuousAt_zero' Ψ :=
    (SymmetricFock.continuous_weylOp_line f Ψ).continuousAt

/-- Pointwise evaluation of `weylLineGroup f`. -/
@[simp]
theorem weylLineGroup_apply (f : H) (t : ℝ) (Ψ : SymmetricFock.SymFock H) :
    weylLineGroup f t Ψ = SymmetricFock.weylOp ((t : ℂ) • f) Ψ := by rfl

/-- The one-parameter Weyl group `weylLineGroup f` is unitary. -/
theorem weylLineGroup_isUnitary (f : H) : (weylLineGroup f).IsUnitary :=
  TauCeti.Semigroups.StronglyContinuousGroup.IsUnitary.intro fun t Ψ Φ ↦
    (SymmetricFock.weylOp ((t : ℂ) • f)).inner_map_map Ψ Φ

/-- The closure of `SymmetricFock.antiFieldOp f` equals the infinitesimal complex generator of
`weylLineGroup f`. -/
theorem closure_antiFieldOp_eq_complexGenerator (f : H) :
    (SymmetricFock.antiFieldOp f).closure =
      (weylLineGroup f).complexGenerator (weylLineGroup_isUnitary f) := by
  let Uc : @TauCeti.Semigroups.StronglyContinuousGroup (SymmetricFock.SymFock H) _
      NormedSpace.complexToReal := weylLineGroup f
  have hU : Uc.IsUnitary := weylLineGroup_isUnitary f
  let G := Uc.complexGenerator hU
  let A := SymmetricFock.antiFieldOp f
  have hAG : A ≤ G := by
    refine ⟨fun Ψ hΨ ↦ ?_, fun Ψ Φ hEq ↦ ?_⟩
    · have hder := SymmetricFock.hasDerivAt_weylOp_line_zero f ⟨Ψ, hΨ⟩
      have hmem : Ψ ∈ Uc.domain := Uc.mem_domain_of_hasDerivAt_zero hder
      rwa [Uc.complexGenerator_domain hU, Uc.mem_complexDomain_iff hU]
    · have hder := SymmetricFock.hasDerivAt_weylOp_line_zero f Ψ
      have hgen := Uc.generator_eq_of_hasDerivAt_zero hder
      rw [Uc.complexGenerator_apply hU]
      have hsub : (⟨(Φ : SymmetricFock.SymFock H), by
          rw [Uc.generator_domain, ← Uc.mem_complexDomain_iff hU,
            ← Uc.complexGenerator_domain hU]
          exact Φ.2⟩ : Uc.generator.domain) =
          ⟨(Ψ : SymmetricFock.SymFock H), by
            rw [Uc.generator_domain]; exact Uc.mem_domain_of_hasDerivAt_zero hder⟩ :=
        Subtype.ext hEq.symm
      rw [hsub, hgen]
  have hdG : Dense (G.domain : Set (SymmetricFock.SymFock H)) := by
    rw [Uc.complexGenerator_domain hU]; exact Uc.dense_complexDomain hU
  have hGcl : G.IsClosed := by
    have hneg_cl : (-G).IsClosed := by
      rw [← hU.complexGenerator_adjoint_eq_neg]
      exact LinearPMap.adjoint_isClosed hdG
    have hpre : (G.graph : Set (SymmetricFock.SymFock H × SymmetricFock.SymFock H)) =
        (fun p : SymmetricFock.SymFock H × SymmetricFock.SymFock H ↦ (p.1, -p.2)) ⁻¹'
          ((-G).graph : Set (SymmetricFock.SymFock H × SymmetricFock.SymFock H)) := by
      ext ⟨x, y⟩
      simp only [Set.mem_preimage, SetLike.mem_coe, LinearPMap.mem_graph_iff,
        LinearPMap.neg_domain, LinearPMap.neg_apply]
      constructor <;> rintro ⟨a, ha1, ha2⟩
      · exact ⟨a, ha1, by rw [ha2]⟩
      · exact ⟨a, ha1, neg_inj.mp ha2⟩
    have hcl : _root_.IsClosed
        (G.graph : Set (SymmetricFock.SymFock H × SymmetricFock.SymFock H)) := by
      rw [hpre]
      exact hneg_cl.preimage (continuous_fst.prodMk continuous_snd.neg)
    exact hcl
  have hAcl_closable : A.IsClosable := hGcl.isClosable.leIsClosable hAG
  have hAcl_cl : A.closure.IsClosed := hAcl_closable.closure_isClosed
  have hAcl_le : A.closure ≤ G := by
    simpa only [hGcl.closure_eq] using hGcl.isClosable.closure_mono hAG
  have hnorm_G : ∀ z : G.domain,
      ‖(z : SymmetricFock.SymFock H)‖ ≤ ‖(z : SymmetricFock.SymFock H) - G z‖ ∧
        ‖G z‖ ≤ ‖(z : SymmetricFock.SymFock H) - G z‖ := fun z ↦ by
    have hskew := hU.inner_complexGenerator_eq_neg z z
    have hsqc : ((‖(z : SymmetricFock.SymFock H) - G z‖ ^ 2 : ℝ) : ℂ) =
        ((‖(z : SymmetricFock.SymFock H)‖ ^ 2 + ‖G z‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_add, ← inner_self_eq_ofReal_norm_sq, inner_sub_left, inner_sub_right,
        inner_sub_right, hskew, inner_self_eq_ofReal_norm_sq, inner_self_eq_ofReal_norm_sq]
      ring
    have hsq : ‖(z : SymmetricFock.SymFock H) - G z‖ ^ 2 =
        ‖(z : SymmetricFock.SymFock H)‖ ^ 2 + ‖G z‖ ^ 2 :=
      Complex.ofReal_injective hsqc
    refine ⟨(sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_,
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_⟩ <;> linarith [sq_nonneg ‖G z‖,
        sq_nonneg ‖(z : SymmetricFock.SymFock H)‖]
  have hnorm_Acl : ∀ z : A.closure.domain,
      ‖(z : SymmetricFock.SymFock H)‖ ≤ ‖(z : SymmetricFock.SymFock H) - A.closure z‖ ∧
        ‖A.closure z‖ ≤ ‖(z : SymmetricFock.SymFock H) - A.closure z‖ := fun z ↦ by
    have hzG := hnorm_G ⟨(z : SymmetricFock.SymFock H), hAcl_le.1 z.2⟩
    have heq : A.closure z = G ⟨(z : SymmetricFock.SymFock H), hAcl_le.1 z.2⟩ :=
      hAcl_le.2 (x := z) (y := ⟨(z : SymmetricFock.SymFock H), hAcl_le.1 z.2⟩) rfl
    rwa [← heq] at hzG
  let S : Set (SymmetricFock.SymFock H) :=
    Set.range (fun z : A.closure.domain ↦ (z : SymmetricFock.SymFock H) - A.closure z)
  have hS_closed : _root_.IsClosed S := by
    rw [← isSeqClosed_iff_isClosed]
    intro u y hu hlim
    choose z hz using hu
    have hcau : CauchySeq u := hlim.cauchySeq
    have hcau_z : CauchySeq (fun n : ℕ ↦ (z n : SymmetricFock.SymFock H)) := by
      rw [Metric.cauchySeq_iff] at hcau ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hcau ε hε
      refine ⟨N, fun m hm k hk ↦ ?_⟩
      have hd := (hnorm_Acl (z m - z k)).1
      have hdiff : ((z m - z k : A.closure.domain) : SymmetricFock.SymFock H) -
          A.closure (z m - z k) = u m - u k := by
        rw [Submodule.coe_sub, A.closure.map_sub, ← hz m, ← hz k, sub_sub_sub_comm]
      rw [dist_eq_norm, ← Submodule.coe_sub]
      exact hd.trans_lt (by rw [hdiff, ← dist_eq_norm]; exact hN m hm k hk)
    have hcau_Az : CauchySeq (fun n : ℕ ↦ A.closure (z n)) := by
      rw [Metric.cauchySeq_iff] at hcau ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hcau ε hε
      refine ⟨N, fun m hm k hk ↦ ?_⟩
      have hd := (hnorm_Acl (z m - z k)).2
      have hdiff : ((z m - z k : A.closure.domain) : SymmetricFock.SymFock H) -
          A.closure (z m - z k) = u m - u k := by
        rw [Submodule.coe_sub, A.closure.map_sub, ← hz m, ← hz k, sub_sub_sub_comm]
      rw [dist_eq_norm, ← A.closure.map_sub]
      exact hd.trans_lt (by rw [hdiff, ← dist_eq_norm]; exact hN m hm k hk)
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcau_z
    obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hcau_Az
    have hmem_graph : (x, w) ∈ A.closure.graph :=
      hAcl_cl.mem_of_tendsto (hx.prodMk_nhds hw)
        (Eventually.of_forall fun n ↦ A.closure.mem_graph (z n))
    obtain ⟨x₀, hx₀, hAx₀⟩ := A.closure.mem_graph_iff.mp hmem_graph
    have hy_eq : x - w = y :=
      tendsto_nhds_unique ((hx.sub hw).congr fun n ↦ hz n) hlim
    refine ⟨x₀, ?_⟩
    change (x₀ : SymmetricFock.SymFock H) - A.closure x₀ = y
    rw [hx₀, hAx₀]; exact hy_eq
  have hAS : (A.domain : Set (SymmetricFock.SymFock H)) ⊆ S := fun Ψ₀ hΨ₀ ↦ by
    have hΨ_sqrt : Ψ₀ ∈ (SymmetricFock.numberOpSqrt (H := H)).domain := hΨ₀
    let Ψ : A.domain := ⟨Ψ₀, hΨ₀⟩
    have hcomm : ∀ t : ℝ, ∃ hdom : Uc t Ψ₀ ∈ A.domain, A ⟨Uc t Ψ₀, hdom⟩ = Uc t (A Ψ) :=
      fun t ↦ by
        refine ⟨SymmetricFock.weylOp_mem_numberOpSqrt_domain ((t : ℂ) • f) hΨ_sqrt, ?_⟩
        apply (SymmetricFock.weylOp ((t : ℂ) • f)).symm.injective
        have hW := SymmetricFock.weylOp_symm_antiFieldOp_weylOp ((t : ℂ) • f) f ⟨Ψ₀, hΨ_sqrt⟩
        rw [inner_real_smul_self_im, mul_zero, Complex.ofReal_zero, zero_mul, zero_smul,
          add_zero] at hW
        have hlhs : (SymmetricFock.weylOp ((t : ℂ) • f)).symm
            (A ⟨Uc t Ψ₀, SymmetricFock.weylOp_mem_numberOpSqrt_domain ((t : ℂ) • f) hΨ_sqrt⟩) =
            (SymmetricFock.weylOp ((t : ℂ) • f)).symm (SymmetricFock.antiFieldOp f
              ⟨SymmetricFock.weylOp ((t : ℂ) • f) Ψ₀,
                SymmetricFock.weylOp_mem_numberOpSqrt_domain ((t : ℂ) • f) hΨ_sqrt⟩) := rfl
        rw [hlhs]; erw [hW]
        change SymmetricFock.antiFieldOp f ⟨Ψ₀, hΨ_sqrt⟩ =
          (SymmetricFock.weylOp ((t : ℂ) • f)).symm (SymmetricFock.weylOp ((t : ℂ) • f) (A Ψ))
        rw [LinearIsometryEquiv.symm_apply_apply]
    let E₂ := WithLp 2 (SymmetricFock.SymFock H × SymmetricFock.SymFock H)
    let L := WithLp.prodContinuousLinearEquiv 2 ℂ
      (SymmetricFock.SymFock H) (SymmetricFock.SymFock H)
    let V : Submodule ℂ E₂ := A.closure.graph.comap (L : E₂ →L[ℂ] _).toLinearMap
    have hV_cl : _root_.IsClosed (V : Set E₂) := hAcl_cl.preimage L.continuous
    have : CompleteSpace V := hV_cl.completeSpace_coe
    have : V.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace V
    let g : ℝ → SymmetricFock.SymFock H × SymmetricFock.SymFock H :=
      fun t ↦ (Real.exp (-t) • Uc t Ψ₀, Real.exp (-t) • Uc t (A Ψ))
    have hg_cont : Continuous g := by
      have h1 : Continuous fun t : ℝ ↦ Uc t Ψ₀ := SymmetricFock.continuous_weylOp_line f Ψ₀
      have h2 : Continuous fun t : ℝ ↦ Uc t (A Ψ) :=
        SymmetricFock.continuous_weylOp_line f (A Ψ)
      have he : Continuous fun t : ℝ ↦ Real.exp (-t) := Real.continuous_exp.comp continuous_neg
      exact (he.smul h1).prodMk (he.smul h2)
    have hg_mem : ∀ t : ℝ, L.symm (g t) ∈ V := fun t ↦ by
      change g t ∈ A.closure.graph
      obtain ⟨hdom, heq⟩ := hcomm t
      have hgr : (Uc t Ψ₀, Uc t (A Ψ)) ∈ A.closure.graph := by
        refine A.closure.mem_graph_iff.mpr ⟨⟨Uc t Ψ₀, A.le_closure.1 hdom⟩, rfl, ?_⟩
        have hval := A.le_closure.2 (x := ⟨Uc t Ψ₀, hdom⟩) (y := ⟨Uc t Ψ₀, A.le_closure.1 hdom⟩)
          rfl
        exact hval.symm.trans heq
      have hsm : g t = (Real.exp (-t) : ℂ) • (Uc t Ψ₀, Uc t (A Ψ)) :=
        Prod.ext (Complex.coe_smul _ _).symm (Complex.coe_smul _ _).symm
      rw [hsm]
      exact A.closure.graph.smul_mem (Real.exp (-t) : ℂ) hgr
    have hxT : ∀ T : ℝ, ∃ hx : (∫ t in (0 : ℝ)..T, Real.exp (-t) • Uc t Ψ₀) ∈ A.closure.domain,
        A.closure ⟨∫ t in (0 : ℝ)..T, Real.exp (-t) • Uc t Ψ₀, hx⟩ =
          ∫ t in (0 : ℝ)..T, Real.exp (-t) • Uc t (A Ψ) := fun T ↦ by
      have hint : IntervalIntegrable (L.symm ∘ g) volume 0 T :=
        (L.symm.continuous.comp hg_cont).intervalIntegrable 0 T
      let I_T : E₂ := ∫ t in (0 : ℝ)..T, (L.symm ∘ g) t
      have hproj : V.starProjection I_T = I_T := by
        change V.starProjection (∫ t in (0 : ℝ)..T, (L.symm ∘ g) t) = _
        rw [← V.starProjection.intervalIntegral_comp_comm hint]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        exact Submodule.starProjection_eq_self_iff.mpr (hg_mem t)
      have hIV : L I_T ∈ A.closure.graph := Submodule.starProjection_eq_self_iff.mp hproj
      have hLI : L I_T = ∫ t in (0 : ℝ)..T, g t := by
        change L.toContinuousLinearMap (∫ t in (0 : ℝ)..T, (L.symm ∘ g) t) = _
        rw [← L.toContinuousLinearMap.intervalIntegral_comp_comm hint]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        exact L.apply_symm_apply (g t)
      have hint_g : IntervalIntegrable g volume 0 T := hg_cont.intervalIntegrable 0 T
      have hfst : (L I_T).1 = ∫ t in (0 : ℝ)..T, Real.exp (-t) • Uc t Ψ₀ := by
        rw [hLI]
        change ContinuousLinearMap.fst ℂ (SymmetricFock.SymFock H) (SymmetricFock.SymFock H)
            (∫ t in (0 : ℝ)..T, g t) = _
        rw [← (ContinuousLinearMap.fst ℂ (SymmetricFock.SymFock H)
          (SymmetricFock.SymFock H)).intervalIntegral_comp_comm hint_g]
        rfl
      have hsnd : (L I_T).2 = ∫ t in (0 : ℝ)..T, Real.exp (-t) • Uc t (A Ψ) := by
        rw [hLI]
        change ContinuousLinearMap.snd ℂ (SymmetricFock.SymFock H) (SymmetricFock.SymFock H)
            (∫ t in (0 : ℝ)..T, g t) = _
        rw [← (ContinuousLinearMap.snd ℂ (SymmetricFock.SymFock H)
          (SymmetricFock.SymFock H)).intervalIntegral_comp_comm hint_g]
        rfl
      obtain ⟨x₀, hx₀1, hx₀2⟩ := A.closure.mem_graph_iff.mp hIV
      rw [hfst] at hx₀1; rw [hsnd] at hx₀2
      exact ⟨hx₀1 ▸ x₀.2, by
        rw [show (⟨∫ t in (0 : ℝ)..T, Real.exp (-t) • Uc t Ψ₀, hx₀1 ▸ x₀.2⟩ :
          A.closure.domain) = x₀ from Subtype.ext hx₀1.symm, hx₀2]⟩
    have hftc : ∀ T : ℝ, Ψ₀ - Real.exp (-T) • Uc T Ψ₀ ∈ S := fun T ↦ by
      obtain ⟨hx, heq⟩ := hxT T
      have h1 : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := fun t ↦ by
        simpa using (hasDerivAt_id t).neg.exp
      have h2 : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Uc s Ψ₀) (Uc t (A Ψ)) t := fun t ↦
        SymmetricFock.hasDerivAt_weylOp_line f Ψ t
      have hi1 : IntervalIntegrable (fun t : ℝ ↦ (-Real.exp (-t)) • Uc t Ψ₀) volume 0 T :=
        ((Real.continuous_exp.comp continuous_neg).neg.smul
          (SymmetricFock.continuous_weylOp_line f Ψ₀)).intervalIntegrable 0 T
      have hi2 : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-t) • Uc t (A Ψ)) volume 0 T :=
        ((Real.continuous_exp.comp continuous_neg).smul
          (SymmetricFock.continuous_weylOp_line f (A Ψ))).intervalIntegrable 0 T
      have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s : ℝ ↦ Real.exp (-s) • Uc s Ψ₀)
        (f' := fun t : ℝ ↦ Real.exp (-t) • Uc t (A Ψ) + (-Real.exp (-t)) • Uc t Ψ₀)
        (fun t _ ↦ by convert (h1 t).smul (h2 t)) (hi2.add hi1)
      rw [intervalIntegral.integral_add hi2 hi1] at hI
      have hneg1 : (∫ t in (0 : ℝ)..T, (-Real.exp (-t)) • Uc t Ψ₀) =
          -(∫ t in (0 : ℝ)..T, Real.exp (-t) • Uc t Ψ₀) := by
        simp_rw [neg_smul, intervalIntegral.integral_neg]
      rw [hneg1, neg_zero, Real.exp_zero, one_smul, Uc.map_zero_apply] at hI
      refine ⟨⟨∫ t in (0 : ℝ)..T, Real.exp (-t) • Uc t Ψ₀, hx⟩, ?_⟩
      change (∫ t in (0 : ℝ)..T, Real.exp (-t) • Uc t Ψ₀) -
          A.closure ⟨∫ t in (0 : ℝ)..T, Real.exp (-t) • Uc t Ψ₀, hx⟩ = _
      rw [heq]
      have hI' : Real.exp (-T) • Uc T Ψ₀ =
          ((∫ t in (0 : ℝ)..T, Real.exp (-t) • Uc t (A Ψ)) -
            ∫ t in (0 : ℝ)..T, Real.exp (-t) • Uc t Ψ₀) + Ψ₀ := by
        rw [← sub_eq_add_neg] at hI
        exact sub_eq_iff_eq_add.mp hI.symm
      rw [hI']; abel
    have hnorm_lim : Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ)) • Uc (n : ℝ) Ψ₀) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hnorm_eq : (fun n : ℕ ↦ ‖Real.exp (-(n : ℝ)) • Uc (n : ℝ) Ψ₀‖) =
          fun n : ℕ ↦ Real.exp (-(n : ℝ)) * ‖Ψ₀‖ := by
        ext n
        have hsm : Real.exp (-(n : ℝ)) • Uc (n : ℝ) Ψ₀ =
            ((Real.exp (-(n : ℝ)) : ℝ) : ℂ) • Uc (n : ℝ) Ψ₀ :=
          (Complex.coe_smul _ _).symm
        rw [hsm, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
          show ‖Uc (n : ℝ) Ψ₀‖ = ‖Ψ₀‖ from (SymmetricFock.weylOp _).norm_map Ψ₀]
      rw [hnorm_eq]
      have hexp0 : Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
      simpa using hexp0.mul_const ‖Ψ₀‖
    exact hS_closed.mem_of_tendsto
      (by simpa only [sub_zero] using (tendsto_const_nhds (x := Ψ₀)).sub hnorm_lim)
      (Eventually.of_forall fun n : ℕ ↦ hftc n)
  have hS_univ : S = Set.univ := by
    rw [← hS_closed.closure_eq]
    exact Set.univ_subset_iff.mp
      ((symFock_dense_numberOpSqrt_domain (H := H)).closure_eq ▸ closure_mono hAS)
  have hdom_le : G.domain ≤ A.closure.domain := fun x hx ↦ by
    have hxS : x - G ⟨x, hx⟩ ∈ S := hS_univ ▸ Set.mem_univ _
    obtain ⟨z, hz⟩ := hxS
    have hdiff := (hnorm_G (⟨x, hx⟩ - ⟨(z : SymmetricFock.SymFock H), hAcl_le.1 z.2⟩)).1
    have hzero : ((⟨x, hx⟩ - ⟨(z : SymmetricFock.SymFock H), hAcl_le.1 z.2⟩ :
        G.domain) : SymmetricFock.SymFock H) -
        G (⟨x, hx⟩ - ⟨(z : SymmetricFock.SymFock H), hAcl_le.1 z.2⟩) = 0 := by
      have heq : G ⟨(z : SymmetricFock.SymFock H), hAcl_le.1 z.2⟩ = A.closure z :=
        (hAcl_le.2 (x := z) (y := ⟨(z : SymmetricFock.SymFock H), hAcl_le.1 z.2⟩) rfl).symm
      rw [Submodule.coe_sub, G.map_sub, heq]
      dsimp only at hz ⊢
      rw [sub_sub_sub_comm, hz, sub_self]
    rw [hzero, norm_zero, norm_le_zero_iff, Submodule.coe_sub, sub_eq_zero] at hdiff
    dsimp only at hdiff
    exact hdiff ▸ z.2
  exact LinearPMap.eq_of_le_of_domain_eq hAcl_le (le_antisymm hAcl_le.1 hdom_le)

/-- Skew-adjointness of `(SymmetricFock.antiFieldOp f).closure`. -/
theorem adjoint_closure_antiFieldOp (f : H) :
    ((SymmetricFock.antiFieldOp f).closure)† = -(SymmetricFock.antiFieldOp f).closure := by
  rw [closure_antiFieldOp_eq_complexGenerator,
    (weylLineGroup_isUnitary f).complexGenerator_adjoint_eq_neg]

private lemma isClosable_antiFieldOp (f : H) : (SymmetricFock.antiFieldOp f).IsClosable := by
  have hskew : (SymmetricFock.antiFieldOp f).IsFormalAdjoint (-SymmetricFock.antiFieldOp f) :=
    fun Ψ Φ ↦ by
      rw [LinearPMap.neg_apply, inner_neg_right]; exact SymmetricFock.inner_antiFieldOp_left f Ψ Φ
  exact hskew.isClosable (by rw [LinearPMap.neg_domain]; exact symFock_dense_numberOpSqrt_domain)

/-- Essential self-adjointness of `(-Complex.I) • SymmetricFock.antiFieldOp f`. -/
theorem isEssentiallySelfAdjoint_neg_I_smul_antiFieldOp (f : H) :
    ((-Complex.I) • SymmetricFock.antiFieldOp f).IsEssentiallySelfAdjoint := by
  have hd : Dense (((-Complex.I) • SymmetricFock.antiFieldOp f).domain :
      Set (SymmetricFock.SymFock H)) := by
    rw [LinearPMap.smul_domain]; exact symFock_dense_numberOpSqrt_domain
  have hsym : ((-Complex.I) • SymmetricFock.antiFieldOp f).IsFormalAdjoint
      ((-Complex.I) • SymmetricFock.antiFieldOp f) := fun Ψ Φ ↦ by
    let Ψ' : (SymmetricFock.numberOpSqrt (H := H)).domain :=
      ⟨Ψ.1, by simpa [LinearPMap.smul_domain] using Ψ.2⟩
    let Φ' : (SymmetricFock.numberOpSqrt (H := H)).domain :=
      ⟨Φ.1, by simpa [LinearPMap.smul_domain] using Φ.2⟩
    rw [LinearPMap.smul_apply, LinearPMap.smul_apply, inner_smul_left, inner_smul_right,
      starRingEnd_apply, star_neg, Complex.star_def, Complex.conj_I, neg_neg]
    change Complex.I * ⟪SymmetricFock.antiFieldOp f Ψ', (Φ' : SymmetricFock.SymFock H)⟫_ℂ =
      -Complex.I * ⟪(Ψ' : SymmetricFock.SymFock H), SymmetricFock.antiFieldOp f Φ'⟫_ℂ
    rw [SymmetricFock.inner_antiFieldOp_left]; ring
  let Uc : @TauCeti.Semigroups.StronglyContinuousGroup (SymmetricFock.SymFock H) _
      NormedSpace.complexToReal := weylLineGroup f
  have hU : Uc.IsUnitary := weylLineGroup_isUnitary f
  have hcl_eq : (SymmetricFock.antiFieldOp f).closure = Uc.complexGenerator hU :=
    closure_antiFieldOp_eq_complexGenerator f
  rw [LinearPMap.isEssentiallySelfAdjoint_iff_isSelfAdjoint_adjoint hd hsym,
    LinearPMap.adjoint_smul _ (neg_ne_zero.mpr Complex.I_ne_zero),
    ← (isClosable_antiFieldOp f).adjoint_closure symFock_dense_numberOpSqrt_domain,
    adjoint_closure_antiFieldOp, hcl_eq]
  have hstone : (starRingEnd ℂ) (-Complex.I) • (-(Uc.complexGenerator hU)) =
      Uc.stoneGenerator hU := by
    rw [Uc.stoneGenerator_def hU]
    refine LinearPMap.ext ?_ fun x hx1 hx2 ↦ ?_
    · rw [LinearPMap.smul_domain, LinearPMap.neg_domain, LinearPMap.smul_domain]
    · rw [LinearPMap.smul_apply, LinearPMap.neg_apply, LinearPMap.smul_apply]
      simp [smul_neg, Complex.conj_I]
  rw [hstone]
  exact Uc.isSelfAdjoint_stoneGenerator hU

/-- Self-adjointness of `((-Complex.I) • SymmetricFock.antiFieldOp f).closure`. -/
theorem isSelfAdjoint_closure_neg_I_smul_antiFieldOp (f : H) :
    IsSelfAdjoint ((-Complex.I) • SymmetricFock.antiFieldOp f).closure :=
  (isEssentiallySelfAdjoint_neg_I_smul_antiFieldOp f).isSelfAdjoint_closure

private def phaseScaleEquiv (z : ℂ) (hz : ‖z‖ = 1) : H ≃ₗᵢ[ℂ] H where
  toFun v := z • v
  invFun v := star z • v
  map_add' _ _ := smul_add z _ _
  map_smul' _ _ := smul_comm z _ _
  left_inv v := by
    dsimp only
    rw [smul_smul, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one, one_smul]
  right_inv v := by
    dsimp only
    rw [smul_smul, Complex.star_def, mul_comm, ← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one, one_smul]
  norm_map' v := by change ‖z • v‖ = ‖v‖; rw [norm_smul, hz, one_mul]

/-- Unitary second quantization of scalar phase multiplication $v \mapsto z v$ ($|z| = 1$) on
`SymmetricFock.SymFock H`. -/
def symFockPhaseEquiv (z : ℂ) (hz : ‖z‖ = 1) :
    SymmetricFock.SymFock H ≃ₗᵢ[ℂ] SymmetricFock.SymFock H :=
  SymmetricFock.secondQuantUnitary (phaseScaleEquiv z hz)

/-- Sectorwise evaluation of `symFockPhaseEquiv z hz`. -/
@[simp]
theorem symFockPhaseEquiv_apply (z : ℂ) (hz : ‖z‖ = 1)
    (Ψ : SymmetricFock.SymFock H) (n : ℕ) :
    symFockPhaseEquiv z hz Ψ n = (z ^ n) • Ψ n := by
  rw [symFockPhaseEquiv, SymmetricFock.secondQuantUnitary_apply]
  change SymmetricFock.symMap n (phaseScaleEquiv z hz).toContinuousLinearEquiv.toContinuousLinearMap
    (Ψ n) = (z ^ n) • Ψ n
  have hmap : SymmetricFock.symMap n
      (phaseScaleEquiv z hz).toContinuousLinearEquiv.toContinuousLinearMap =
      (z ^ n) • ContinuousLinearMap.id ℂ (SymmetricFock.SymSector H n) := by
    refine SymmetricFock.ext_symSector_clm fun v ↦ ?_
    rw [SymmetricFock.symMap_symPow]
    change SymmetricFock.symPow n (z • v) = _
    rw [SymmetricFock.symPow_smul]; rfl
  rw [hmap]; rfl

/-- Inverse of `symFockPhaseEquiv z hz` is `symFockPhaseEquiv (star z) _`. -/
theorem symFockPhaseEquiv_symm (z : ℂ) (hz : ‖z‖ = 1) :
    (symFockPhaseEquiv (H := H) z hz).symm =
      symFockPhaseEquiv (H := H) (star z) (by simpa using hz) := by
  refine LinearIsometryEquiv.ext fun Ψ ↦ ?_
  rw [(symFockPhaseEquiv (H := H) z hz).symm_apply_eq]
  ext n
  rw [symFockPhaseEquiv_apply, symFockPhaseEquiv_apply, smul_smul, ← mul_pow,
    Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow,
    Complex.ofReal_one, one_pow, one_smul]

/-- Action of `symFockPhaseEquiv z hz` on coherent vectors `SymmetricFock.expVec`. -/
theorem symFockPhaseEquiv_expVec (z : ℂ) (hz : ‖z‖ = 1) (f : H) :
    symFockPhaseEquiv z hz (SymmetricFock.expVec f) = SymmetricFock.expVec (z • f) :=
  SymmetricFock.secondQuantUnitary_expVec (phaseScaleEquiv z hz) f

private lemma symFockPhaseEquiv_mem_numberOpSqrt_iff (z : ℂ) (hz : ‖z‖ = 1)
    (Ψ : SymmetricFock.SymFock H) :
    symFockPhaseEquiv z hz Ψ ∈ (SymmetricFock.numberOpSqrt (H := H)).domain ↔
      Ψ ∈ (SymmetricFock.numberOpSqrt (H := H)).domain := by
  rw [SymmetricFock.mem_numberOpSqrt_domain_iff, SymmetricFock.mem_numberOpSqrt_domain_iff]
  refine summable_congr fun n ↦ ?_
  rw [symFockPhaseEquiv_apply, norm_smul, norm_pow, hz, one_pow, one_mul]

/-- Unitary equivalence between `(-Complex.I) • SymmetricFock.antiFieldOp f` and
`SymmetricFock.fieldOp f` via `symFockPhaseEquiv Complex.I`. -/
theorem unitaryConj_symFockPhaseEquiv_antiFieldOp (f : H) :
    LinearPMap.unitaryConj (symFockPhaseEquiv Complex.I (by simp))
        ((-Complex.I) • SymmetricFock.antiFieldOp f) =
      SymmetricFock.fieldOp f := by
  have hI : ‖Complex.I‖ = 1 := by simp
  let U := symFockPhaseEquiv (H := H) Complex.I hI
  refine LinearPMap.ext ?_ fun Ψ h1 h2 ↦ ?_
  · ext Ψ
    rw [LinearPMap.mem_unitaryConj_domain_iff, LinearPMap.smul_domain,
      SymmetricFock.antiFieldOp_domain, SymmetricFock.fieldOp_domain, symFockPhaseEquiv_symm]
    exact symFockPhaseEquiv_mem_numberOpSqrt_iff (star Complex.I) (by simp) Ψ
  · ext n
    let Φ : (SymmetricFock.numberOpSqrt (H := H)).domain :=
      ⟨U.symm Ψ, by
        have h1' := LinearPMap.mem_unitaryConj_domain_iff.mp h1
        rwa [LinearPMap.smul_domain, SymmetricFock.antiFieldOp_domain] at h1'⟩
    have hΦ_apply : ∀ m : ℕ, (Φ : SymmetricFock.SymFock H) m = ((-Complex.I) ^ m) • Ψ m :=
      fun m ↦ by
        change (U.symm Ψ) m = _
        dsimp only [U]
        rw [symFockPhaseEquiv_symm, symFockPhaseEquiv_apply, Complex.star_def, Complex.conj_I]
    have hL : (LinearPMap.unitaryConj U ((-Complex.I) • SymmetricFock.antiFieldOp f))
        ⟨Ψ, h1⟩ = U ((-Complex.I) • SymmetricFock.antiFieldOp f Φ) := by
      rw [LinearPMap.unitaryConj_apply]; rfl
    have hL' : (LinearPMap.unitaryConj (symFockPhaseEquiv Complex.I hI)
        ((-Complex.I) • SymmetricFock.antiFieldOp f)) ⟨Ψ, h1⟩ n =
        (U ((-Complex.I) • SymmetricFock.antiFieldOp f Φ)) n := congrArg (fun v ↦ v n) hL
    let Ψ' : (SymmetricFock.numberOpSqrt (H := H)).domain := ⟨Ψ, h2⟩
    have hfield : SymmetricFock.fieldOp f ⟨Ψ, h2⟩ =
        SymmetricFock.createOp f Ψ' + SymmetricFock.annihilOp f Ψ' := rfl
    have hAF : SymmetricFock.antiFieldOp f Φ =
        SymmetricFock.createOp f Φ - SymmetricFock.annihilOp f Φ :=
      SymmetricFock.antiFieldOp_apply f Φ
    rw [hL', hfield, map_smul, lp.coeFn_smul, Pi.smul_apply, symFockPhaseEquiv_apply,
      lp.coeFn_add, Pi.add_apply, hAF]
    cases n with
    | zero =>
      rw [lp.coeFn_sub, Pi.sub_apply, SymmetricFock.createOp_apply_zero,
        SymmetricFock.createOp_apply_zero, zero_add, zero_sub,
        SymmetricFock.annihilOp_apply, SymmetricFock.annihilOp_apply, hΦ_apply 1,
        map_smul, pow_zero, pow_one, one_smul, smul_neg, smul_smul]
      have hII : (-Complex.I * -Complex.I : ℂ) = -1 := by simp
      rw [hII, neg_one_smul, neg_neg]
    | succ m =>
      rw [lp.coeFn_sub, Pi.sub_apply, SymmetricFock.createOp_apply_succ,
        SymmetricFock.createOp_apply_succ, SymmetricFock.annihilOp_apply,
        SymmetricFock.annihilOp_apply, hΦ_apply m, hΦ_apply (m + 2), map_smul, map_smul,
        smul_sub, smul_smul, smul_smul, smul_sub, smul_smul, smul_smul]
      have hc1 : -Complex.I * (Complex.I ^ (m + 1) * (-Complex.I) ^ m) = 1 := by
        calc
          -Complex.I * (Complex.I ^ (m + 1) * (-Complex.I) ^ m)
            = Complex.I ^ (m + 1) * (-Complex.I * (-Complex.I) ^ m) := by ring
          _ = Complex.I ^ (m + 1) * (-Complex.I) ^ (m + 1) := by
              rw [← pow_succ' (-Complex.I) m]
          _ = (Complex.I * -Complex.I) ^ (m + 1) := (mul_pow _ _ _).symm
          _ = 1 := by simp
      have hc2 : -Complex.I * (Complex.I ^ (m + 1) * (-Complex.I) ^ (m + 2)) = -1 := by
        have hsq : (-Complex.I) ^ 2 = -1 := by simp
        calc
          -Complex.I * (Complex.I ^ (m + 1) * (-Complex.I) ^ (m + 2))
            = Complex.I ^ (m + 1) * ((-Complex.I * (-Complex.I) ^ m) * (-Complex.I) ^ 2) := by
              rw [pow_add]; ring
          _ = (Complex.I * -Complex.I) ^ (m + 1) * (-1) := by
              rw [← pow_succ' (-Complex.I) m, ← mul_assoc, ← mul_pow, hsq]
          _ = -1 := by simp
      rw [hc1, hc2, one_smul, neg_one_smul, sub_neg_eq_add]

/-- Essential self-adjointness of `SymmetricFock.fieldOp f`. -/
theorem isEssentiallySelfAdjoint_fieldOp (f : H) :
    (SymmetricFock.fieldOp f).IsEssentiallySelfAdjoint := by
  rw [← unitaryConj_symFockPhaseEquiv_antiFieldOp f,
    LinearPMap.isEssentiallySelfAdjoint_unitaryConj_iff]
  exact isEssentiallySelfAdjoint_neg_I_smul_antiFieldOp f

/-- Self-adjointness of `(SymmetricFock.fieldOp f).closure`. -/
theorem isSelfAdjoint_closure_fieldOp (f : H) :
    IsSelfAdjoint (SymmetricFock.fieldOp f).closure :=
  (isEssentiallySelfAdjoint_fieldOp f).isSelfAdjoint_closure

end SymFockWeylGroup

/-! ### Transfer to `BosonFock` (`\label{cor_C_closed}` pt 2 & Section 6.3) -/

section BosonFockSelfAdjointness

private lemma adjoint_unitaryConj {𝕜 H H' : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [NormedAddCommGroup H'] [InnerProductSpace 𝕜 H']
    [CompleteSpace H'] (U : H ≃ₗᵢ[𝕜] H') {T : H →ₗ.[𝕜] H} (hT : Dense (T.domain : Set H)) :
    (LinearPMap.unitaryConj U T)† = LinearPMap.unitaryConj U T† := by
  have hUT : Dense ((LinearPMap.unitaryConj U T).domain : Set H') :=
    (LinearPMap.dense_unitaryConj_domain_iff U T).mpr hT
  refine le_antisymm ?_
    ((LinearPMap.adjoint_isFormalAdjoint hT).unitaryConj (U := U) |>.symm.le_adjoint hUT)
  refine LinearPMap.le_of_eqLocus_ge fun y hy ↦ ?_
  set x₀ : H' := (LinearPMap.unitaryConj U T)† ⟨y, hy⟩
  have hfa := LinearPMap.adjoint_isFormalAdjoint hUT ⟨y, hy⟩
  have hwit : ∀ u : T.domain, ⟪U.symm x₀, (u : H)⟫_𝕜 = ⟪U.symm y, T u⟫_𝕜 := fun u ↦ by
    have h := hfa ⟨U (u : H), LinearPMap.map_mem_unitaryConj_domain U T u⟩
    rw [LinearPMap.unitaryConj_apply_map] at h
    rw [← U.inner_map_map (U.symm x₀) (u : H), U.apply_symm_apply, h,
      ← U.inner_map_map (U.symm y) (T u), U.apply_symm_apply]
  have hy_mem : U.symm y ∈ T†.domain := LinearPMap.mem_adjoint_domain_of_exists _ ⟨U.symm x₀, hwit⟩
  have hconj_mem : y ∈ (LinearPMap.unitaryConj U T†).domain :=
    (LinearPMap.mem_unitaryConj_domain_iff (U := U) (A := T†)).mpr hy_mem
  refine ⟨hy, hconj_mem, ?_⟩
  rw [LinearPMap.unitaryConj_apply, LinearPMap.adjoint_apply_eq hT
    ⟨U.symm y, (LinearPMap.mem_unitaryConj_domain_iff (U := U) (A := T†)).mp hconj_mem⟩ hwit,
    U.apply_symm_apply]

private lemma unitaryConj_neg {𝕜 H H' : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [NormedAddCommGroup H'] [InnerProductSpace 𝕜 H']
    (U : H ≃ₗᵢ[𝕜] H') (T : H →ₗ.[𝕜] H) :
    LinearPMap.unitaryConj U (-T) = -LinearPMap.unitaryConj U T := by
  refine LinearPMap.ext (by ext x; simp) fun x hx1 hx2 ↦ ?_
  rw [LinearPMap.unitaryConj_apply, LinearPMap.neg_apply, LinearPMap.neg_apply,
    LinearPMap.unitaryConj_apply, map_neg]

private lemma unitaryConj_smul {H H' : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    (U : H ≃ₗᵢ[ℂ] H') (c : ℂ) (T : H →ₗ.[ℂ] H) :
    LinearPMap.unitaryConj U (c • T) = c • LinearPMap.unitaryConj U T := by
  refine LinearPMap.ext (by ext x; simp [LinearPMap.smul_domain]) fun x hx1 hx2 ↦ ?_
  rw [LinearPMap.unitaryConj_apply, LinearPMap.smul_apply, LinearPMap.smul_apply,
    LinearPMap.unitaryConj_apply, map_smul]

private lemma add_comm_of_domain_eq {T S : BosonFock →ₗ.[ℂ] BosonFock} :
    T + S = S + T := by
  refine LinearPMap.ext (by rw [LinearPMap.add_domain, LinearPMap.add_domain, inf_comm])
    fun x h1 h2 ↦ ?_
  rw [LinearPMap.add_apply, LinearPMap.add_apply, add_comm]

private lemma neg_sub_of_domain_eq {T S : BosonFock →ₗ.[ℂ] BosonFock} (h : T.domain = S.domain) :
    -(T - S) = S - T := by
  refine LinearPMap.ext (by
      rw [LinearPMap.neg_domain, LinearPMap.sub_domain, LinearPMap.sub_domain, h, inf_idem])
    fun x h1 h2 ↦ ?_
  rw [LinearPMap.neg_apply, LinearPMap.sub_apply, LinearPMap.sub_apply, neg_sub]

private lemma adjoint_neg_eq_neg_adjoint {T : BosonFock →ₗ.[ℂ] BosonFock} :
    (-T)† = -(T†) := by
  have h : (-T) = (-1 : ℂ) • T := by
    refine LinearPMap.ext (by rw [LinearPMap.neg_domain, LinearPMap.smul_domain]) fun x _ _ ↦ by
      rw [LinearPMap.neg_apply, LinearPMap.smul_apply, neg_one_smul]
  rw [h, LinearPMap.adjoint_smul _ (by norm_num)]
  refine LinearPMap.ext (by rw [LinearPMap.smul_domain, LinearPMap.neg_domain]) fun x _ _ ↦ by
    rw [LinearPMap.smul_apply, LinearPMap.neg_apply, starRingEnd_apply, star_neg, star_one,
      neg_one_smul]

private lemma isClosed_neg_of_isClosed {T : BosonFock →ₗ.[ℂ] BosonFock} (hT : T.IsClosed) :
    (-T).IsClosed := by
  have hpre : ((-T).graph : Set (BosonFock × BosonFock)) =
      (fun p : BosonFock × BosonFock ↦ (p.1, -p.2)) ⁻¹'
        (T.graph : Set (BosonFock × BosonFock)) := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, SetLike.mem_coe, LinearPMap.mem_graph_iff,
      LinearPMap.neg_domain, LinearPMap.neg_apply]
    constructor <;> rintro ⟨a, ha1, ha2⟩
    · exact ⟨a, ha1, by rw [← ha2, neg_neg]⟩
    · exact ⟨a, ha1, by rw [ha2, neg_neg]⟩
  change _root_.IsClosed ((-T).graph : Set (BosonFock × BosonFock))
  rw [hpre]
  exact hT.preimage (continuous_fst.prodMk continuous_snd.neg)

private lemma le_neg_of_neg_le {T S : BosonFock →ₗ.[ℂ] BosonFock} (h : -T ≤ S) : T ≤ -S := by
  refine ⟨by rw [LinearPMap.neg_domain]; exact h.1, fun x y hxy ↦ ?_⟩
  have hx' : (x : BosonFock) ∈ (-T).domain := by rw [LinearPMap.neg_domain]; exact x.2
  have hy' : (y : BosonFock) ∈ S.domain := by simpa only [LinearPMap.neg_domain] using y.2
  have h' := h.2 (x := ⟨x.1, hx'⟩) (y := ⟨y.1, hy'⟩) hxy
  rw [LinearPMap.neg_apply] at h'
  rw [LinearPMap.neg_apply]
  exact neg_eq_iff_eq_neg.mp h'

private lemma neg_le_of_le_neg {T S : BosonFock →ₗ.[ℂ] BosonFock} (h : T ≤ -S) : -T ≤ S := by
  refine ⟨by rw [LinearPMap.neg_domain]; exact h.1, fun x y hxy ↦ ?_⟩
  have hx' : (x : BosonFock) ∈ T.domain := by simpa only [LinearPMap.neg_domain] using x.2
  have hy' : (y : BosonFock) ∈ (-S).domain := by rw [LinearPMap.neg_domain]; exact y.2
  have h' := h.2 (x := ⟨x.1, hx'⟩) (y := ⟨y.1, hy'⟩) hxy
  rw [LinearPMap.neg_apply] at h'
  rw [LinearPMap.neg_apply]
  exact neg_eq_iff_eq_neg.mpr h'

private lemma closure_neg_eq_neg_closure {T : BosonFock →ₗ.[ℂ] BosonFock} :
    (-T).closure = -T.closure := by
  by_cases hc : T.IsClosable
  · have hcl : (-T.closure).IsClosed := isClosed_neg_of_isClosed hc.closure_isClosed
    have hle1 : -T ≤ -T.closure := by
      refine ⟨by rw [LinearPMap.neg_domain, LinearPMap.neg_domain]; exact T.le_closure.1,
        fun x y hxy ↦ ?_⟩
      have hx' : (x : BosonFock) ∈ T.domain := by
        simpa only [LinearPMap.neg_domain] using x.2
      have hy' : (y : BosonFock) ∈ T.closure.domain := by
        simpa only [LinearPMap.neg_domain] using y.2
      rw [LinearPMap.neg_apply, LinearPMap.neg_apply]
      exact congrArg Neg.neg (T.le_closure.2 (x := ⟨x.1, hx'⟩) (y := ⟨y.1, hy'⟩) hxy)
    have hnc : (-T).IsClosable := hcl.isClosable.leIsClosable hle1
    refine le_antisymm ?_ ?_
    · simpa only [hcl.closure_eq] using hcl.isClosable.closure_mono hle1
    · have hcl2 : (-(-T).closure).IsClosed := isClosed_neg_of_isClosed hnc.closure_isClosed
      have hTle : T ≤ -(-T).closure := le_neg_of_neg_le (-T).le_closure
      have hcT : T.closure ≤ -(-T).closure := by
        simpa only [hcl2.closure_eq] using hcl2.isClosable.closure_mono hTle
      exact neg_le_of_le_neg hcT
  · have hnc : ¬(-T).IsClosable := fun h ↦ hc (by
      obtain ⟨G, hGcl, hTG⟩ := LinearPMap.isClosable_iff_exists_closed_extension.mp h
      exact LinearPMap.isClosable_iff_exists_closed_extension.mpr
        ⟨-G, isClosed_neg_of_isClosed hGcl, le_neg_of_neg_le hTG⟩)
    rw [LinearPMap.closure_def' hc, LinearPMap.closure_def' hnc]

/-- Essential self-adjointness of `collectiveCreateOf f + collectiveAnnihilOf f`. -/
theorem isEssentiallySelfAdjoint_collectiveCreateOf_add_collectiveAnnihilOf
    (f : lp (fun _ : Nat.Primes ↦ ℂ) 2) :
    (collectiveCreateOf f + collectiveAnnihilOf f).IsEssentiallySelfAdjoint := by
  rw [← LinearPMap.isEssentiallySelfAdjoint_unitaryConj_iff (U := bosonFockSymFockEquiv),
    unitaryConj_collectiveCreateOf_add_collectiveAnnihilOf]
  exact isEssentiallySelfAdjoint_fieldOp f

/-- Self-adjointness of `(collectiveCreateOf f + collectiveAnnihilOf f).closure`. -/
theorem isSelfAdjoint_closure_collectiveCreateOf_add_collectiveAnnihilOf
    (f : lp (fun _ : Nat.Primes ↦ ℂ) 2) :
    IsSelfAdjoint (collectiveCreateOf f + collectiveAnnihilOf f).closure :=
  (isEssentiallySelfAdjoint_collectiveCreateOf_add_collectiveAnnihilOf f).isSelfAdjoint_closure

/-- Skew-adjointness of `(collectiveCreateOf f - collectiveAnnihilOf f).closure`. -/
theorem adjoint_closure_collectiveCreateOf_sub_collectiveAnnihilOf
    (f : lp (fun _ : Nat.Primes ↦ ℂ) 2) :
    ((collectiveCreateOf f - collectiveAnnihilOf f).closure)† =
      -(collectiveCreateOf f - collectiveAnnihilOf f).closure := by
  have hd : Dense (((collectiveCreateOf f - collectiveAnnihilOf f).closure).domain :
      Set BosonFock) :=
    LinearPMap.dense_closure_domain
      (by rw [collectiveCreateOf_sub_collectiveAnnihilOf_domain]; exact dense_numberSqrtDomain)
  have heq : LinearPMap.unitaryConj bosonFockSymFockEquiv
      ((collectiveCreateOf f - collectiveAnnihilOf f).closure)† =
      LinearPMap.unitaryConj bosonFockSymFockEquiv
        (-(collectiveCreateOf f - collectiveAnnihilOf f).closure) := by
    rw [← adjoint_unitaryConj bosonFockSymFockEquiv hd, unitaryConj_neg,
      ← LinearPMap.closure_unitaryConj,
      unitaryConj_collectiveCreateOf_sub_collectiveAnnihilOf, adjoint_closure_antiFieldOp]
  simpa only [LinearPMap.unitaryConj_symm_unitaryConj] using
    congrArg (LinearPMap.unitaryConj bosonFockSymFockEquiv.symm) heq

/-- Essential self-adjointness of `(-Complex.I) • (collectiveCreateOf f - collectiveAnnihilOf f)`.
-/
theorem isEssentiallySelfAdjoint_neg_I_smul_collectiveCreateOf_sub_collectiveAnnihilOf
    (f : lp (fun _ : Nat.Primes ↦ ℂ) 2) :
    ((-Complex.I) • (collectiveCreateOf f - collectiveAnnihilOf f)).IsEssentiallySelfAdjoint := by
  rw [← LinearPMap.isEssentiallySelfAdjoint_unitaryConj_iff (U := bosonFockSymFockEquiv),
    unitaryConj_smul bosonFockSymFockEquiv (-Complex.I),
    unitaryConj_collectiveCreateOf_sub_collectiveAnnihilOf]
  exact isEssentiallySelfAdjoint_neg_I_smul_antiFieldOp f

/-- Corollary 1 (`\label{cor_C_closed}`, pt 2): essential self-adjointness of
`collectiveCreate s hs + collectiveAnnihil s hs`. -/
theorem isEssentiallySelfAdjoint_collectiveCreate_add_collectiveAnnihil {s : ℂ}
    (hs : 1 / 2 < s.re) :
    (collectiveCreate s hs + collectiveAnnihil s hs).IsEssentiallySelfAdjoint := by
  rw [collectiveCreate_def, collectiveAnnihil_def]
  exact isEssentiallySelfAdjoint_collectiveCreateOf_add_collectiveAnnihilOf (ampConj s hs)

/-- Corollary 1 (`\label{cor_C_closed}`, pt 2): self-adjointness of
`(collectiveAnnihil s hs + collectiveCreate s hs).closure`. -/
theorem isSelfAdjoint_closure_collectiveAnnihil_add_collectiveCreate {s : ℂ}
    (hs : 1 / 2 < s.re) :
    IsSelfAdjoint (collectiveAnnihil s hs + collectiveCreate s hs).closure := by
  rw [add_comm_of_domain_eq]
  exact (isEssentiallySelfAdjoint_collectiveCreate_add_collectiveAnnihil hs).isSelfAdjoint_closure

/-- Corollary 1 (`\label{cor_C_closed}`, pt 2): self-adjointness of
`(collectiveCreate s hs + collectiveAnnihil s hs).closure`. -/
theorem isSelfAdjoint_closure_collectiveCreate_add_collectiveAnnihil {s : ℂ}
    (hs : 1 / 2 < s.re) :
    IsSelfAdjoint (collectiveCreate s hs + collectiveAnnihil s hs).closure :=
  (isEssentiallySelfAdjoint_collectiveCreate_add_collectiveAnnihil hs).isSelfAdjoint_closure

/-- Corollary 1 (`\label{cor_C_closed}`, pt 2): skew-adjointness of
`(collectiveCreate s hs - collectiveAnnihil s hs).closure`. -/
theorem adjoint_closure_collectiveCreate_sub_collectiveAnnihil {s : ℂ} (hs : 1 / 2 < s.re) :
    ((collectiveCreate s hs - collectiveAnnihil s hs).closure)† =
      -(collectiveCreate s hs - collectiveAnnihil s hs).closure := by
  rw [collectiveCreate_def, collectiveAnnihil_def]
  exact adjoint_closure_collectiveCreateOf_sub_collectiveAnnihilOf (ampConj s hs)

/-- Corollary 1 (`\label{cor_C_closed}`, pt 2): skew-adjointness of
`(collectiveAnnihil s hs - collectiveCreate s hs).closure`. -/
theorem adjoint_closure_collectiveAnnihil_sub_collectiveCreate {s : ℂ} (hs : 1 / 2 < s.re) :
    ((collectiveAnnihil s hs - collectiveCreate s hs).closure)† =
      -(collectiveAnnihil s hs - collectiveCreate s hs).closure := by
  have hneg : collectiveAnnihil s hs - collectiveCreate s hs =
      -(collectiveCreate s hs - collectiveAnnihil s hs) :=
    (neg_sub_of_domain_eq (by rw [collectiveCreate_domain, collectiveAnnihil_domain])).symm
  rw [hneg, closure_neg_eq_neg_closure, adjoint_neg_eq_neg_adjoint,
    adjoint_closure_collectiveCreate_sub_collectiveAnnihil hs]

/-- Essential self-adjointness of `(-Complex.I) • (collectiveCreate s hs - collectiveAnnihil s hs)`.
-/
theorem isEssentiallySelfAdjoint_neg_I_smul_collectiveCreate_sub_collectiveAnnihil {s : ℂ}
    (hs : 1 / 2 < s.re) :
    ((-Complex.I) • (collectiveCreate s hs - collectiveAnnihil s hs)).IsEssentiallySelfAdjoint := by
  rw [collectiveCreate_def, collectiveAnnihil_def]
  exact isEssentiallySelfAdjoint_neg_I_smul_collectiveCreateOf_sub_collectiveAnnihilOf
    (ampConj s hs)

/-- Essential self-adjointness of weighted sum
`weightedCollectiveCreate + weightedCollectiveAnnihil`. -/
theorem isEssentiallySelfAdjoint_weightedCollectiveCreate_add_weightedCollectiveAnnihil
    (s : ℂ) (z : Nat.Primes → ℂ) (hz : IsPrimeWeightedL2 s.re z) :
    (weightedCollectiveCreate s z ((isPrimeWeightedL2_iff s.re z).mp hz) +
      weightedCollectiveAnnihil s z
        ((isPrimeWeightedL2_iff s.re z).mp hz)).IsEssentiallySelfAdjoint := by
  let hz' := (isPrimeWeightedL2_iff s.re z).mp hz
  rw [weightedCollectiveCreate_def, weightedCollectiveAnnihil_def]
  exact isEssentiallySelfAdjoint_collectiveCreateOf_add_collectiveAnnihilOf
    (weightedPrimeAmpLp s z hz')

/-- Self-adjointness of `(weightedCollectiveCreate + weightedCollectiveAnnihil).closure`. -/
theorem isSelfAdjoint_closure_weightedCollectiveCreate_add_weightedCollectiveAnnihil
    (s : ℂ) (z : Nat.Primes → ℂ) (hz : IsPrimeWeightedL2 s.re z) :
    IsSelfAdjoint (weightedCollectiveCreate s z ((isPrimeWeightedL2_iff s.re z).mp hz) +
      weightedCollectiveAnnihil s z ((isPrimeWeightedL2_iff s.re z).mp hz)).closure :=
  (isEssentiallySelfAdjoint_weightedCollectiveCreate_add_weightedCollectiveAnnihil s z
    hz).isSelfAdjoint_closure

/-- Skew-adjointness of `(weightedCollectiveCreate - weightedCollectiveAnnihil).closure`. -/
theorem adjoint_closure_weightedCollectiveCreate_sub_weightedCollectiveAnnihil
    (s : ℂ) (z : Nat.Primes → ℂ) (hz : IsPrimeWeightedL2 s.re z) :
    ((weightedCollectiveCreate s z ((isPrimeWeightedL2_iff s.re z).mp hz) -
        weightedCollectiveAnnihil s z ((isPrimeWeightedL2_iff s.re z).mp hz)).closure)† =
      -(weightedCollectiveCreate s z ((isPrimeWeightedL2_iff s.re z).mp hz) -
        weightedCollectiveAnnihil s z ((isPrimeWeightedL2_iff s.re z).mp hz)).closure := by
  let hz' := (isPrimeWeightedL2_iff s.re z).mp hz
  rw [weightedCollectiveCreate_def, weightedCollectiveAnnihil_def]
  exact adjoint_closure_collectiveCreateOf_sub_collectiveAnnihilOf (weightedPrimeAmpLp s z hz')

/-- Essential self-adjointness of
`(-Complex.I) • (weightedCollectiveCreate - weightedCollectiveAnnihil)`. -/
theorem isEssentiallySelfAdjoint_neg_I_smul_weightedCollectiveCreate_sub_weightedCollectiveAnnihil
    (s : ℂ) (z : Nat.Primes → ℂ) (hz : IsPrimeWeightedL2 s.re z) :
    ((-Complex.I) •
      (weightedCollectiveCreate s z ((isPrimeWeightedL2_iff s.re z).mp hz) -
        weightedCollectiveAnnihil s z
          ((isPrimeWeightedL2_iff s.re z).mp hz))).IsEssentiallySelfAdjoint := by
  let hz' := (isPrimeWeightedL2_iff s.re z).mp hz
  rw [weightedCollectiveCreate_def, weightedCollectiveAnnihil_def]
  exact isEssentiallySelfAdjoint_neg_I_smul_collectiveCreateOf_sub_collectiveAnnihilOf
    (weightedPrimeAmpLp s z hz')

end BosonFockSelfAdjointness

end Papers.arxiv_2412_05991

end
