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

public import PaperLib.Analysis.MetricGraph.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.RingTheory.Polynomial.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-! # Edge Function Spaces on the Tadpole Graph
Sec. 2 of `arXiv:2404.18295v1` (`main.tex` L208–224): tadpole graph, $L^2$, $H^m$, $\dot{H}^m$,
$\widehat{H}^{k+1}$, reps, traces, IBP. Uses standard Lean axioms. Source discrepancies: None. -/
public noncomputable section
namespace Papers.arxiv_2404_18295
open MeasureTheory Set Filter TopologicalSpace intervalIntegral TauCeti.intervalIntegral TauCeti
open scoped InnerProductSpace Distributions Topology
private abbrev μR (S : Set ℝ) := volume.restrict S
private abbrev AEE (Ω : Opens ℝ) := ℝ →ₘ[μR (Ω : Set ℝ)] ℂ
private abbrev L2E (Ω : Opens ℝ) := Lp ℂ 2 (μR (Ω : Set ℝ))
private abbrev WD (Ω : Opens ℝ) (u u' : ℝ → ℂ) := HasWeakLineDerivOn volume Ω u u' 1
private theorem ae_sub {S T : Set ℝ} (h : S ⊆ T) {p : ℝ → Prop} (hp : ∀ᵐ x ∂μR T, p x) :
    ∀ᵐ x ∂μR S, p x := ae_restrict_of_ae_restrict_of_subset h hp
private theorem mem_mono {S T : Set ℝ} (h : S ⊆ T) {f : ℝ → ℂ} (hf : MemLp f 2 (μR T)) :
    MemLp f 2 (μR S) := hf.mono_measure (Measure.restrict_mono h le_rfl)
/-! ### 1. Tadpole Metric Graph and Edge $L^2$ Spaces -/
/-- Tadpole graph with loop length `L > 0`. -/ def tadpoleMetricGraph (L : ℝ) (hL : 0 < L) :
    MetricGraph Unit Unit Unit := let u _ := (); .ofEdgeLen u u (fun _ ↦ L) (fun _ ↦ hL) u
@[simp] theorem tadpoleMetricGraph_edgeLen (L : ℝ) (hL : 0 < L) (e : Unit) :
    (tadpoleMetricGraph L hL).edgeLen e = L := by rfl
/-- Half-line $R_1 = (0, \infty)$. -/ @[expose] def edgeR1 : Opens ℝ := ⟨Ioi 0, isOpen_Ioi⟩
@[simp] theorem coe_edgeR1 : (edgeR1 : Set ℝ) = Ioi (0 : ℝ) := by rfl
@[simp] theorem mem_edgeR1 {x : ℝ} : x ∈ edgeR1 ↔ 0 < x := Iff.rfl
/-- Loop $R_2 = (0, L)$. -/ @[expose] def edgeR2 (L : ℝ) : Opens ℝ := ⟨Ioo 0 L, isOpen_Ioo⟩
@[simp] theorem coe_edgeR2 (L : ℝ) : (edgeR2 L : Set ℝ) = Ioo (0 : ℝ) L := by rfl
@[simp] theorem mem_edgeR2 {L x : ℝ} : x ∈ edgeR2 L ↔ 0 < x ∧ x < L := Iff.rfl
/-- $L^2(R_1)$. -/ abbrev L2R1 : Type := Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ)))
/-- $L^2(R_2)$. -/ abbrev L2R2 (L : ℝ) : Type := Lp ℂ 2 (volume.restrict (Ioo (0 : ℝ) L))
/-! ### 2. Local $L^2$ Spaces and Weak Derivative Uniqueness -/
/-- Local $L^2(\Omega)$. -/ def IsLocL2On (Ω : Opens ℝ) (u : ℝ →ₘ[volume.restrict Ω] ℂ) : Prop :=
  ∀ K : Set ℝ, K ⊆ Ω → IsCompact K → MemLp u 2 (volume.restrict K)
theorem isLocL2On_def (Ω : Opens ℝ) (u : ℝ →ₘ[volume.restrict Ω] ℂ) :
    IsLocL2On Ω u = ∀ K : Set ℝ, K ⊆ Ω → IsCompact K → MemLp u 2 (volume.restrict K) := by rfl
@[simp] theorem isLocL2On_iff {Ω : Opens ℝ} {u : ℝ →ₘ[volume.restrict Ω] ℂ} :
    IsLocL2On Ω u ↔ ∀ K : Set ℝ, K ⊆ Ω → IsCompact K → MemLp u 2 (volume.restrict K) := Iff.rfl
theorem weakLineDerivOn_unique {Ω : Opens ℝ} {u w₁ w₂ : ℝ → ℂ}
    (h₁ : HasWeakLineDerivOn volume Ω u w₁ 1) (h₂ : HasWeakLineDerivOn volume Ω u w₂ 1) :
    w₁ =ᵐ[volume.restrict Ω] w₂ := h₁.ae_eq h₂
private theorem wd_ae {Ω : Opens ℝ} {u u' v v' : ℝ → ℂ} (h : WD Ω u u') (hu : v =ᵐ[μR Ω] u)
    (hv : v' =ᵐ[μR Ω] u') : WD Ω v v' := (h.congr_ae hu.symm).congr_ae_deriv hv.symm
private theorem locInt_compact {Ω : Opens ℝ} {f : ℝ → ℂ}
    (hf : ∀ K ⊆ (Ω : Set ℝ), IsCompact K → MemLp f 2 (μR K)) : LocallyIntegrableOn f Ω :=
  (locallyIntegrableOn_iff Ω.isOpen.isLocallyClosed).2 fun K hKΩ hK ↦
    have : Fact (volume K < ⊤) := ⟨hK.measure_lt_top⟩; (hf K hKΩ hK).integrable one_le_two
private theorem locInt_memLp {Ω : Opens ℝ} {f : ℝ → ℂ} (hf : MemLp f 2 (μR Ω)) :
    LocallyIntegrableOn f Ω volume := locInt_compact fun _ h _ ↦ mem_mono h hf
private theorem memLp_cont {K : Set ℝ} (hK : IsCompact K) {f : ℝ → ℂ} (hf : ContinuousOn f K) :
    MemLp f 2 (μR K) := hf.memLp_restrict_of_subset_isCompact hK hK.measurableSet Subset.rfl 2
private theorem locL2_cont {Ω : Opens ℝ} {f : ℝ → ℂ} (hf : ContinuousOn f (Ω : Set ℝ)) :
    IsLocL2On Ω (AEEqFun.mk f (hf.aestronglyMeasurable Ω.isOpen.measurableSet)) :=
  fun _ h hK ↦ (memLp_cont hK (hf.mono h)).ae_eq (ae_sub h (AEEqFun.coeFn_mk f _).symm)
/-! ### 3. Inhomogeneous Sobolev Spaces $H^m(\Omega)$ -/
/-- Closed `ℂ`-submodule defining $H^m(\Omega)$. -/ def edgeHmSubmodule (Ω : Opens ℝ) (m : ℕ) :
    Submodule ℂ (PiLp 2 fun _ : Fin (m + 1) ↦ Lp ℂ 2 (volume.restrict (Ω : Set ℝ))) where
  carrier := { d | ∀ l : Fin m, WD Ω (d l.castSucc) (d l.succ) }
  zero_mem' _ := wd_ae (TauCeti.hasWeakLineDerivOn_zero ..) (Lp.coeFn_zero ..) (Lp.coeFn_zero ..)
  add_mem' h₁ h₂ l := wd_ae ((h₁ l).add (h₂ l)) (Lp.coeFn_add _ _) (Lp.coeFn_add _ _)
  smul_mem' c _ h l := wd_ae ((h l).clm_comp (.lsmul ℝ ℂ c)) (Lp.coeFn_smul ..) (Lp.coeFn_smul ..)
/-- $H^m(\Omega)$. -/ @[expose] def EdgeHm (Ω : Opens ℝ) (m : ℕ) : Type := edgeHmSubmodule Ω m
instance instNormedAddCommGroupEdgeHm (Ω : Opens ℝ) (m : ℕ) : NormedAddCommGroup (EdgeHm Ω m) :=
  inferInstanceAs (NormedAddCommGroup (edgeHmSubmodule Ω m))
instance instInnerProductSpaceEdgeHm (Ω : Opens ℝ) (m : ℕ) : InnerProductSpace ℂ (EdgeHm Ω m) :=
  inferInstanceAs (InnerProductSpace ℂ (edgeHmSubmodule Ω m))
instance instCompleteSpaceEdgeHm (Ω : Opens ℝ) (m : ℕ) : CompleteSpace (EdgeHm Ω m) :=
  (by
    let mM (g : ℝ → ℝ) (hc : Continuous g) (hs : HasCompactSupport g) :
        MemLp (fun x ↦ (g x : ℂ)) 2 (μR Ω) :=
      ((Complex.continuous_ofReal.comp hc).memLp_of_hasCompactSupport
        (HasCompactSupport.comp_left hs Complex.ofReal_zero) :
          MemLp (fun x ↦ (g x : ℂ)) 2 volume).mono_measure Measure.restrict_le_self
    have ieq {g : ℝ → ℝ} (hm : MemLp (fun x ↦ (g x : ℂ)) 2 (μR Ω)) (f : L2E Ω) :
        ⟪hm.toLp _, f⟫_ℂ = ∫ x in (Ω : Set ℝ), g x • (f : ℝ → ℂ) x := (L2.inner_def ..).trans <|
      integral_congr_ae <| hm.coeFn_toLp.mono fun _ hx ↦ by
        simp [Complex.real_smul, RCLike.inner_apply, hx, mul_comm]
    suffices (edgeHmSubmodule Ω m : Set (PiLp 2 fun _ : Fin (m + 1) ↦ L2E Ω)) = ⋂ l : Fin m,
        ⋂ φ : 𝓓(Ω, ℝ), { d | ⟪(mM (fun x ↦ lineDeriv ℝ (φ : ℝ → ℝ) x 1)
          (by simpa using (φ.contDiff.of_le (by simp) : ContDiff ℝ 1 _).continuous_deriv le_rfl)
          (by simpa using φ.hasCompactSupport.deriv)).toLp _, d l.castSucc⟫_ℂ =
          -⟪(mM φ φ.contDiff.continuous φ.hasCompactSupport).toLp _, d l.succ⟫_ℂ } from
      this ▸ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_eq (continuous_const.inner
        (PiLp.continuous_apply 2 _ _)) (continuous_const.inner (PiLp.continuous_apply 2 _ _)).neg
    ext d; simp only [SetLike.mem_coe, edgeHmSubmodule, mem_ofPred_eq, mem_iInter, ieq,
      hasWeakLineDerivOn_iff_testFunction, setIntegral_smul_eq_integral_smul,
      setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul _ (1 : ℝ)]
    exact forall_congr' fun l ↦ ⟨fun h ↦ h.2.2.2, fun h ↦ ⟨inferInstance,
      Lp.locallyIntegrableOn _ one_le_two, Lp.locallyIntegrableOn _ one_le_two, h⟩⟩ :
    IsClosed (edgeHmSubmodule Ω m : Set (PiLp 2 fun _ : Fin (m + 1) ↦ L2E Ω))).completeSpace_coe
namespace EdgeHm
variable {Ω : Opens ℝ} {m k : ℕ}
/-- $l$-th weak derivative of $f \in H^m(\Omega)$. -/ def iterDeriv (f : EdgeHm Ω m)
    (l : Fin (m + 1)) : Lp ℂ 2 (volume.restrict (Ω : Set ℝ)) := f.1 l
/-- Continuous projection onto the $l$-th derivative. -/ def iterDerivCLM (Ω : Opens ℝ) (m : ℕ)
    (l : Fin (m + 1)) : EdgeHm Ω m →L[ℂ] Lp ℂ 2 (volume.restrict (Ω : Set ℝ)) :=
  (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin (m + 1) ↦ L2E Ω) l).comp (edgeHmSubmodule Ω m).subtypeL
/-- Underlying $L^2(\Omega)$ function. -/ def val (f : EdgeHm Ω m) :
    Lp ℂ 2 (volume.restrict (Ω : Set ℝ)) := f.iterDeriv 0
/-- First weak derivative. -/ def deriv (f : EdgeHm Ω (k + 1)) :
    Lp ℂ 2 (volume.restrict (Ω : Set ℝ)) := f.iterDeriv 1
section
variable (c : ℂ) (f g : EdgeHm Ω m) (l : Fin (m + 1))
@[simp] theorem iterDerivCLM_apply : iterDerivCLM Ω m l f = f.iterDeriv l := by rfl
@[simp] theorem iterDeriv_zero : (0 : EdgeHm Ω m).iterDeriv l = 0 := by rfl
@[simp] theorem iterDeriv_add : (f + g).iterDeriv l = f.iterDeriv l + g.iterDeriv l := by rfl
@[simp] theorem iterDeriv_sub : (f - g).iterDeriv l = f.iterDeriv l - g.iterDeriv l := by rfl
@[simp] theorem iterDeriv_smul : (c • f).iterDeriv l = c • f.iterDeriv l := by rfl
@[simp] theorem val_zero : (0 : EdgeHm Ω m).val = 0 := by rfl
@[simp] theorem val_add : (f + g).val = f.val + g.val := by rfl
@[simp] theorem val_sub : (f - g).val = f.val - g.val := by rfl
@[simp] theorem val_smul : (c • f).val = c • f.val := by rfl
@[simp] theorem val_neg : (-f).val = -f.val := by rfl
end
@[simp] theorem deriv_zero : (0 : EdgeHm Ω (k + 1)).deriv = 0 := by rfl
@[simp] theorem deriv_add (f g : EdgeHm Ω (k + 1)) : (f + g).deriv = f.deriv + g.deriv := by rfl
@[simp] theorem deriv_sub (f g : EdgeHm Ω (k + 1)) : (f - g).deriv = f.deriv - g.deriv := by rfl
@[simp] theorem deriv_smul (c : ℂ) (f : EdgeHm Ω (k + 1)) : (c • f).deriv = c • f.deriv := by rfl
@[simp] theorem deriv_neg (f : EdgeHm Ω (k + 1)) : (-f).deriv = -f.deriv := by rfl
theorem hasWeakLineDerivOn_iterDeriv (f : EdgeHm Ω m) (l : Fin m) :
    HasWeakLineDerivOn volume Ω (f.iterDeriv l.castSucc) (f.iterDeriv l.succ) 1 := f.2 l
theorem inner_eq (f g : EdgeHm Ω m) :
    ⟪f, g⟫_ℂ = ∑ l : Fin (m + 1), ⟪f.iterDeriv l, g.iterDeriv l⟫_ℂ := PiLp.inner_apply f.1 g.1
theorem norm_sq_eq (f : EdgeHm Ω m) :
    ‖f‖ ^ 2 = ∑ l : Fin (m + 1), ‖f.iterDeriv l‖ ^ 2 := PiLp.norm_sq_eq_of_L2 _ f.1
theorem hasWeakLineDerivOn (f : EdgeHm Ω (k + 1)) :
    HasWeakLineDerivOn volume Ω f.val f.deriv 1 := f.hasWeakLineDerivOn_iterDeriv 0
@[ext] theorem ext_one {f g : EdgeHm Ω 1} (h : f.val = g.val) : f = g := Subtype.ext <|
  PiLp.ext fun l ↦ by fin_cases l; exacts [h, Lp.ext (weakLineDerivOn_unique
    (f.hasWeakLineDerivOn.congr_ae (by rw [h])) g.hasWeakLineDerivOn)]
/-- Assemble $H^1(\Omega)$ from $(u, u')$. -/ def mkOne
    (u u' : Lp ℂ 2 (volume.restrict (Ω : Set ℝ))) (h : HasWeakLineDerivOn volume Ω u u' 1) :
    EdgeHm Ω 1 := ⟨WithLp.toLp 2 (Fin.cases u fun _ ↦ u'), fun l ↦ by fin_cases l; exact h⟩
@[simp] theorem mkOne_val {u u' : Lp ℂ 2 (volume.restrict (Ω : Set ℝ))}
    {h : HasWeakLineDerivOn volume Ω u u' 1} : (mkOne u u' h).val = u := by rfl
@[simp] theorem mkOne_deriv {u u' : Lp ℂ 2 (volume.restrict (Ω : Set ℝ))}
    {h : HasWeakLineDerivOn volume Ω u u' 1} : (mkOne u u' h).deriv = u' := by rfl
theorem inner_one_eq (f g : EdgeHm Ω 1) :
    ⟪f, g⟫_ℂ = ⟪f.val, g.val⟫_ℂ + ⟪f.deriv, g.deriv⟫_ℂ := by rw [inner_eq, Fin.sum_univ_two]; rfl
theorem norm_sq_one_eq (f : EdgeHm Ω 1) :
    ‖f‖ ^ 2 = ‖f.val‖ ^ 2 + ‖f.deriv‖ ^ 2 := by rw [norm_sq_eq, Fin.sum_univ_two]; rfl
private def mkOneCLM2 (Ω : Opens ℝ) (i j : Fin 3) (hij : i ≠ j) (h : ∀ f : EdgeHm Ω 2,
    WD Ω (f.iterDeriv i) (f.iterDeriv j)) : EdgeHm Ω 2 →L[ℂ] EdgeHm Ω 1 := LinearMap.mkContinuous
  ⟨⟨fun f ↦ mkOne _ _ (h f), fun _ _ ↦ by ext1; rfl⟩, fun _ _ ↦ by ext1; rfl⟩ 1 fun f ↦ by
    simpa using le_of_sq_le_sq (by
      rw [norm_sq_one_eq, norm_sq_eq, mkOne_val, mkOne_deriv]
      simpa [Finset.sum_pair hij] using Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun l ↦ ‖f.iterDeriv l‖ ^ 2) (Finset.subset_univ {i, j})
        fun _ _ _ ↦ sq_nonneg _) (norm_nonneg f)
/-- Inclusion $H^2 \to H^1$. -/ def toHmOne (Ω : Opens ℝ) : EdgeHm Ω 2 →L[ℂ] EdgeHm Ω 1 :=
  mkOneCLM2 Ω 0 1 (by decide) fun f ↦ f.hasWeakLineDerivOn
/-- Derivative $H^2 \to H^1$. -/ def derivHmOne (Ω : Opens ℝ) : EdgeHm Ω 2 →L[ℂ] EdgeHm Ω 1 :=
  mkOneCLM2 Ω 1 2 (by decide) fun f ↦ f.hasWeakLineDerivOn_iterDeriv 1
@[simp] theorem toHmOne_val (f : EdgeHm Ω 2) : (toHmOne Ω f).val = f.val := by rfl
@[simp] theorem toHmOne_deriv (f : EdgeHm Ω 2) : (toHmOne Ω f).deriv = f.deriv := by rfl
@[simp] theorem derivHmOne_val (f : EdgeHm Ω 2) : (derivHmOne Ω f).val = f.deriv := by rfl
@[simp] theorem derivHmOne_deriv (f : EdgeHm Ω 2) :
    (derivHmOne Ω f).deriv = f.iterDeriv 2 := by rfl
variable (u w : EdgeHm Ω 1) (hw : w.val = u.deriv)
/-- Assemble $H^2$ from $H^1$ pair. -/ def mkTwo : EdgeHm Ω 2 :=
  ⟨WithLp.toLp 2 (Fin.cases u.val (Fin.cases w.val fun _ ↦ w.deriv)),
    fun l ↦ by fin_cases l; exacts [hw ▸ u.hasWeakLineDerivOn, w.hasWeakLineDerivOn]⟩
@[simp] theorem mkTwo_val : (mkTwo u w hw).val = u.val := by rfl
@[simp] theorem mkTwo_deriv : (mkTwo u w hw).deriv = w.val := by rfl
@[simp] theorem mkTwo_iterDeriv_two : (mkTwo u w hw).iterDeriv 2 = w.deriv := by rfl
end EdgeHm
/-- $H^1(R_1)$. -/ abbrev H1R1 : Type := EdgeHm edgeR1 1
/-- $H^1(R_2)$. -/ abbrev H1R2 (L : ℝ) : Type := EdgeHm (edgeR2 L) 1
/-- $H^2(R_1)$. -/ abbrev H2R1 : Type := EdgeHm edgeR1 2
/-- $H^2(R_2)$. -/ abbrev H2R2 (L : ℝ) : Type := EdgeHm (edgeR2 L) 2
/-- $H^1(R_1)$ val. -/ def H1R1.valL : H1R1 →L[ℂ] L2R1 := EdgeHm.iterDerivCLM _ 1 0
/-- $H^1(R_1)$ deriv. -/ def H1R1.derivL : H1R1 →L[ℂ] L2R1 := EdgeHm.iterDerivCLM _ 1 1
/-- $H^1(R_2)$ val. -/ def H1R2.valL (L : ℝ) : H1R2 L →L[ℂ] L2R2 L := EdgeHm.iterDerivCLM _ 1 0
/-- $H^1(R_2)$ $u'$. -/ def H1R2.derivL (L : ℝ) : H1R2 L →L[ℂ] L2R2 L := EdgeHm.iterDerivCLM _ 1 1
@[simp] theorem H1R1.valL_apply (u : H1R1) : H1R1.valL u = u.val := by rfl
@[simp] theorem H1R1.derivL_apply (u : H1R1) : H1R1.derivL u = u.deriv := by rfl
@[simp] theorem H1R2.valL_apply {L : ℝ} (u : H1R2 L) : H1R2.valL L u = u.val := by rfl
@[simp] theorem H1R2.derivL_apply {L : ℝ} (u : H1R2 L) : H1R2.derivL L u = u.deriv := by rfl
/-! ### 4. Homogeneous Spaces $\dot{H}^m(\Omega)$, Polynomials $\mathcal{P}_k$, Quotients -/
private def Chain (Ω : Opens ℝ) (m : ℕ) (u : AEE Ω) (w : Fin (m + 1) → AEE Ω) : Prop :=
  w 0 = u ∧ (∀ l : Fin m, WD Ω (w l.castSucc) (w l.succ)) ∧ MemLp (w (Fin.last m)) 2 (μR Ω)
private theorem chain_zero (Ω : Opens ℝ) (m : ℕ) : Chain Ω m 0 0 := ⟨rfl, fun _ ↦ wd_ae
  (TauCeti.hasWeakLineDerivOn_zero ..) AEEqFun.coeFn_zero AEEqFun.coeFn_zero,
  (MemLp.zero (p := 2)).ae_eq AEEqFun.coeFn_zero.symm⟩
private theorem chain_add {Ω : Opens ℝ} {m : ℕ} {u₁ u₂ : AEE Ω} {w₁ w₂ : Fin (m + 1) → AEE Ω}
    (h₁ : Chain Ω m u₁ w₁) (h₂ : Chain Ω m u₂ w₂) : Chain Ω m (u₁ + u₂) (w₁ + w₂) :=
  ⟨by simp [h₁.1, h₂.1], fun l ↦ wd_ae ((h₁.2.1 l).add (h₂.2.1 l)) (AEEqFun.coeFn_add _ _)
    (AEEqFun.coeFn_add _ _), (h₁.2.2.add h₂.2.2).ae_eq (AEEqFun.coeFn_add _ _).symm⟩
private theorem chain_smul {Ω : Opens ℝ} {m : ℕ} (c : ℂ) {u : AEE Ω} {w : Fin (m + 1) → AEE Ω}
    (h : Chain Ω m u w) : Chain Ω m (c • u) (c • w) := ⟨by simp [h.1], fun l ↦ wd_ae
  ((h.2.1 l).clm_comp (.lsmul ℝ ℂ c)) (AEEqFun.coeFn_smul c _) (AEEqFun.coeFn_smul c _),
  (h.2.2.const_smul c).ae_eq (AEEqFun.coeFn_smul c _).symm⟩
/-- `ℂ`-submodule for $\dot{H}^m(\Omega)$. -/ def edgeDotHmSubmodule (Ω : Opens ℝ) (m : ℕ) :
    Submodule ℂ (ℝ →ₘ[volume.restrict Ω] ℂ) where
  carrier := { u | IsLocL2On Ω u ∧ ∃ w, Chain Ω m u w }
  zero_mem' := ⟨fun _ h _ ↦ (MemLp.zero (p := 2)).ae_eq (ae_sub h AEEqFun.coeFn_zero.symm),
    ⟨0, chain_zero Ω m⟩⟩
  add_mem' := fun ⟨l₁, _, w₁⟩ ⟨l₂, _, w₂⟩ ↦ ⟨fun K h hK ↦ ((l₁ K h hK).add (l₂ K h hK)).ae_eq
    (ae_sub h (AEEqFun.coeFn_add _ _).symm), ⟨_, chain_add w₁ w₂⟩⟩
  smul_mem' c := fun ⟨lu, _, w⟩ ↦ ⟨fun K h hK ↦ ((lu K h hK).const_smul c).ae_eq
    (ae_sub h (AEEqFun.coeFn_smul c _).symm), ⟨_, chain_smul c w⟩⟩
/-- $\dot{H}^m$. -/ @[expose] def EdgeDotHm (Ω : Opens ℝ) (m : ℕ) : Type := edgeDotHmSubmodule Ω m
instance instAddCommGroupEdgeDotHm (Ω : Opens ℝ) (m : ℕ) : AddCommGroup (EdgeDotHm Ω m) :=
  inferInstanceAs (AddCommGroup (edgeDotHmSubmodule Ω m))
instance instModuleEdgeDotHm (Ω : Opens ℝ) (m : ℕ) : Module ℂ (EdgeDotHm Ω m) :=
  inferInstanceAs (Module ℂ (edgeDotHmSubmodule Ω m))
namespace EdgeDotHm
variable {Ω : Opens ℝ} {m : ℕ}
@[ext] theorem ext {u v : EdgeDotHm Ω m} (h : u.1 = v.1) : u = v := Subtype.ext h
theorem isLocL2On (u : EdgeDotHm Ω m) : IsLocL2On Ω u.1 := u.2.1
/-- $l$-th weak derivative of $u \in \dot{H}^m(\Omega)$. -/ def iterDeriv (u : EdgeDotHm Ω m)
    (l : Fin (m + 1)) : ℝ →ₘ[volume.restrict Ω] ℂ := u.2.2.choose l
private theorem eq_chain (u : EdgeDotHm Ω m) {w : Fin (m + 1) → AEE Ω} (hw : Chain Ω m u.1 w) :
    u.iterDeriv = w := funext <| Fin.induction (u.2.2.choose_spec.1.trans hw.1.symm)
  fun l ih ↦ AEEqFun.ext <| weakLineDerivOn_unique (ih ▸ u.2.2.choose_spec.2.1 l) (hw.2.1 l)
theorem hasWeakLineDerivOn_iterDeriv (u : EdgeDotHm Ω m) (l : Fin m) : HasWeakLineDerivOn
    volume Ω (u.iterDeriv l.castSucc) (u.iterDeriv l.succ) 1 := u.2.2.choose_spec.2.1 l
section
variable (c : ℂ) (u v : EdgeDotHm Ω m) (l : Fin (m + 1))
@[simp] theorem iterDeriv_zero_index : u.iterDeriv 0 = u.1 := u.2.2.choose_spec.1
theorem memLp_last : MemLp (u.iterDeriv (.last m)) 2 (volume.restrict Ω) := u.2.2.choose_spec.2.2
@[simp] theorem iterDeriv_zero : (0 : EdgeDotHm Ω m).iterDeriv l = 0 :=
  congr_fun (eq_chain 0 (chain_zero Ω m)) l
@[simp] theorem iterDeriv_add : (u + v).iterDeriv l = u.iterDeriv l + v.iterDeriv l :=
  congr_fun (eq_chain (u + v) (chain_add u.2.2.choose_spec v.2.2.choose_spec)) l
@[simp] theorem iterDeriv_smul : (c • u).iterDeriv l = c • u.iterDeriv l :=
  congr_fun (eq_chain (c • u) (chain_smul c u.2.2.choose_spec)) l
@[simp] theorem iterDeriv_sub : (u - v).iterDeriv l = u.iterDeriv l - v.iterDeriv l := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ v, iterDeriv_add, iterDeriv_smul, neg_one_smul]
  rw [sub_eq_add_neg]
end
/-- $m$-th weak derivative $\dot{H}^m \to L^2$. -/ def topDerivLM (Ω : Opens ℝ) (m : ℕ) :
    EdgeDotHm Ω m →ₗ[ℂ] Lp ℂ 2 (volume.restrict (Ω : Set ℝ)) :=
  ⟨⟨fun u ↦ ⟨u.iterDeriv (Fin.last m), Lp.mem_Lp_iff_memLp.2 u.memLp_last⟩,
    fun u v ↦ Subtype.ext (iterDeriv_add u v _)⟩, fun c u ↦ Subtype.ext (iterDeriv_smul c u _)⟩
theorem coeFn_topDerivLM (u : EdgeDotHm Ω m) :
    (topDerivLM Ω m u : ℝ → ℂ) =ᵐ[volume.restrict Ω] u.iterDeriv (Fin.last m) := EventuallyEq.rfl
/-- First weak derivative. -/ def deriv (u : EdgeDotHm Ω 1) :
    Lp ℂ 2 (volume.restrict (Ω : Set ℝ)) := topDerivLM Ω 1 u
@[simp] theorem deriv_zero : (0 : EdgeDotHm Ω 1).deriv = 0 := map_zero _
@[simp] theorem deriv_add (u v : EdgeDotHm Ω 1) : (u + v).deriv = u.deriv + v.deriv := map_add ..
@[simp] theorem deriv_sub (u v : EdgeDotHm Ω 1) : (u - v).deriv = u.deriv - v.deriv := map_sub ..
@[simp] theorem deriv_smul (c : ℂ) (u : EdgeDotHm Ω 1) :
    (c • u).deriv = c • u.deriv := map_smul ..
@[simp] theorem deriv_neg (u : EdgeDotHm Ω 1) : (-u).deriv = -u.deriv := map_neg _ _
variable (u : EdgeDotHm Ω 1)
theorem hasWeakLineDerivOn : HasWeakLineDerivOn volume Ω u.1 u.deriv 1 :=
  u.iterDeriv_zero_index ▸ u.hasWeakLineDerivOn_iterDeriv 0
private theorem chain_two (w : EdgeHm Ω 1) (hw : w.val = u.deriv) :
    Chain Ω 2 u.1 (Fin.cases u.1 (Fin.cases w.val.1 fun _ ↦ w.deriv.1)) :=
  ⟨rfl, fun l ↦ by fin_cases l; exacts [hw ▸ u.hasWeakLineDerivOn, w.hasWeakLineDerivOn],
    by dsimp only; rw [← Fin.succ_last, Fin.cases_succ]; exact Lp.memLp w.deriv⟩
/-- Lift $\dot{H}^1$ with $u' \in H^1$ to $\dot{H}^2$. -/ def toTwoOfDerivHmOne (w : EdgeHm Ω 1)
    (hw : w.val = u.deriv) : EdgeDotHm Ω 2 := ⟨u.1, u.isLocL2On, ⟨_, chain_two u w hw⟩⟩
@[simp] theorem topDerivLM_toTwoOfDerivHmOne (w : EdgeHm Ω 1) (hw : w.val = u.deriv) :
    topDerivLM Ω 2 (u.toTwoOfDerivHmOne w hw) = w.deriv :=
  Subtype.ext <| congr_fun (eq_chain (u.toTwoOfDerivHmOne w hw) (chain_two u w hw)) 2
/-- $u' \in H^1$ from $\dot{H}^1 \cap \dot{H}^2$. -/ def derivHmOne (v : EdgeDotHm Ω 2)
    (huv : v.1 = u.1) : EdgeHm Ω 1 := EdgeHm.mkOne u.deriv (topDerivLM Ω 2 v)
  ((v.hasWeakLineDerivOn_iterDeriv 1).congr_ae (weakLineDerivOn_unique
    (by simpa [huv] using v.hasWeakLineDerivOn_iterDeriv 0) u.hasWeakLineDerivOn))
@[simp] theorem derivHmOne_val (v : EdgeDotHm Ω 2) (huv : v.1 = u.1) :
    (u.derivHmOne v huv).val = u.deriv := by rfl
@[simp] theorem derivHmOne_deriv (v : EdgeDotHm Ω 2) (huv : v.1 = u.1) :
    (u.derivHmOne v huv).deriv = topDerivLM Ω 2 v := by rfl
theorem toTwoOfDerivHmOne_val (w : EdgeHm Ω 1) (hw : w.val = u.deriv) :
    (u.toTwoOfDerivHmOne w hw).1 = u.1 := by rfl
theorem derivHmOne_toTwoOfDerivHmOne (w : EdgeHm Ω 1) (hw : w.val = u.deriv) :
    u.derivHmOne (u.toTwoOfDerivHmOne w hw) (u.toTwoOfDerivHmOne_val w hw) = w :=
  EdgeHm.ext_one hw.symm
theorem mem_two_iff_exists_hmOne : u.1 ∈ edgeDotHmSubmodule Ω 2 ↔ ∃ w : EdgeHm Ω 1,
    w.val = u.deriv :=
  ⟨fun h ↦ ⟨u.derivHmOne ⟨u.1, h⟩ rfl, rfl⟩, fun ⟨w, hw⟩ ↦ (u.toTwoOfDerivHmOne w hw).2⟩
end EdgeDotHm
/-- $\dot{H}^1(R_1)$. -/ abbrev DotH1R1 : Type := EdgeDotHm edgeR1 1
/-- $\dot{H}^1(R_2)$. -/ abbrev DotH1R2 (L : ℝ) : Type := EdgeDotHm (edgeR2 L) 1
/-- $\dot{H}^2(R_1)$. -/ abbrev DotH2R1 : Type := EdgeDotHm edgeR1 2
/-- $\dot{H}^2(R_2)$. -/ abbrev DotH2R2 (L : ℝ) : Type := EdgeDotHm (edgeR2 L) 2
private theorem wd_deriv {Ω : Opens ℝ} {f f' : ℝ → ℂ} (hf : LocallyIntegrableOn f Ω)
    (hf' : LocallyIntegrableOn f' Ω) (hd : ∀ x ∈ (Ω : Set ℝ), HasDerivAt f (f' x) x) :
    WD Ω f f' := hasWeakLineDerivOn_of_hasLineDerivAt hf hf' fun x hx ↦ by
  simpa using (hd x hx).hasFDerivAt.hasLineDerivAt 1
private theorem wd_toLp {Ω : Opens ℝ} {f f' : ℝ → ℂ} (hf : MemLp f 2 (μR Ω)) (hf' : MemLp f' 2
    (μR Ω)) (hd : ∀ x ∈ (Ω : Set ℝ), HasDerivAt f (f' x) x) : WD Ω (hf.toLp f) (hf'.toLp f') :=
  wd_ae (wd_deriv (locInt_memLp hf) (locInt_memLp hf') hd) hf.coeFn_toLp hf'.coeFn_toLp
open Polynomial
private theorem poly_hd (q : Polynomial ℂ) (x : ℝ) : HasDerivAt (fun t : ℝ ↦ q.eval (t : ℂ))
    (q.derivative.eval (x : ℂ)) x := ((q.hasDerivAt (x : ℂ)).comp x
  Complex.ofRealCLM.hasDerivAt).congr_deriv (mul_one _)
private theorem poly_cont (q : Polynomial ℂ) : Continuous fun t : ℝ ↦ q.eval (t : ℂ) :=
  continuous_iff_continuousAt.2 fun x ↦ (poly_hd q x).continuousAt
private def pAE (Ω : Opens ℝ) (q : Polynomial ℂ) : AEE Ω :=
  AEEqFun.mk (fun x : ℝ ↦ q.eval (x : ℂ)) (poly_cont q).aestronglyMeasurable.restrict
private theorem coe_pAE (Ω : Opens ℝ) (q : Polynomial ℂ) :
    (pAE Ω q : ℝ → ℂ) =ᵐ[μR Ω] fun x ↦ q.eval (x : ℂ) := AEEqFun.coeFn_mk _ _
private def degLTC {k : ℕ} (c : ℂ) : degreeLT ℂ (k + 1) :=
  ⟨C c, mem_degreeLT.2 (lt_of_le_of_lt degree_C_le (WithBot.coe_lt_coe.2 k.succ_pos))⟩
private theorem poly_deriv0 {n : ℕ} {p : Polynomial ℂ} (hp : p ∈ degreeLT ℂ n) :
    derivative^[n] p = 0 := (eq_or_ne p 0).elim (fun h ↦ by rw [h]; exact iterate_derivative_zero)
  fun h0 ↦ iterate_derivative_eq_zero ((natDegree_lt_iff_degree_lt h0).2 (mem_degreeLT.1 hp))
private theorem poly_chain (Ω : Opens ℝ) {k : ℕ} (p : degreeLT ℂ (k + 1)) : Chain Ω (k + 1)
    (pAE Ω p.1) (fun l ↦ pAE Ω (derivative^[l.1] p.1)) :=
  let li r := (poly_cont r).locallyIntegrable.locallyIntegrableOn (Ω : Set ℝ)
  ⟨rfl, fun l ↦ wd_ae (wd_deriv (li _) (li _) fun x _ ↦
      by simpa [Function.iterate_succ_apply'] using poly_hd (derivative^[l.1] p.1) x)
    (coe_pAE Ω _) (coe_pAE Ω _), (MemLp.zero (p := 2)).ae_eq <| (coe_pAE Ω _).mono fun _ hx ↦ by
      dsimp only [Fin.val_last] at hx ⊢; rw [Pi.zero_apply, hx, poly_deriv0 p.2, eval_zero]⟩
/-- $\mathcal{P}_k \to \dot{H}^{k+1}(\Omega)$. -/ def polyToEdgeDotHm (Ω : Opens ℝ) (k : ℕ) :
    Polynomial.degreeLT ℂ (k + 1) →ₗ[ℂ] EdgeDotHm Ω (k + 1) where
  toFun p := ⟨pAE Ω p.1, locL2_cont (poly_cont p.1).continuousOn, ⟨_, poly_chain Ω p⟩⟩
  map_add' p q := EdgeDotHm.ext <|
    by change pAE Ω (p + q).1 = pAE Ω p.1 + pAE Ω q.1; dsimp only [pAE]; rw [AEEqFun.mk_add_mk]
       congr 1; ext; exact eval_add
  map_smul' c p := EdgeDotHm.ext <|
    by change pAE Ω (c • p).1 = c • pAE Ω p.1; dsimp only [pAE]; rw [AEEqFun.smul_mk]
       congr 1; ext; simp [smul_eq_C_mul]
theorem coeFn_polyToEdgeDotHm (Ω : Opens ℝ) (k : ℕ) (p : Polynomial.degreeLT ℂ (k + 1)) :
    ((polyToEdgeDotHm Ω k p).1 : ℝ → ℂ) =ᵐ[volume.restrict (Ω : Set ℝ)]
      fun x ↦ p.1.eval (x : ℂ) := coe_pAE Ω p.1
/-- $\mathcal{P}_k \subseteq \dot{H}^{k+1}(\Omega)$. -/ def edgePolySubmodule (Ω : Opens ℝ)
    (k : ℕ) : Submodule ℂ (EdgeDotHm Ω (k + 1)) := LinearMap.range (polyToEdgeDotHm Ω k)
theorem edgePolySubmodule_le_ker (Ω : Opens ℝ) (k : ℕ) :
    edgePolySubmodule Ω k ≤ LinearMap.ker (EdgeDotHm.topDerivLM Ω (k + 1)) := by
  rintro _ ⟨p, rfl⟩; refine LinearMap.mem_ker.2 <| Lp.ext <|
    (EdgeDotHm.coeFn_topDerivLM _).trans ?_
  rw [(polyToEdgeDotHm Ω k p).eq_chain (poly_chain Ω p)]; dsimp only [Fin.val_last]
  rw [poly_deriv0 p.2]; exact ((coe_pAE Ω 0).trans (.of_eq <| funext fun _ ↦ eval_zero)).trans
    (Lp.coeFn_zero ℂ 2 _).symm
theorem mem_edgePolySubmodule_zero_iff {Ω : Opens ℝ} {u : EdgeDotHm Ω 1} :
    u ∈ edgePolySubmodule Ω 0 ↔ ∃ c : ℂ, (u.1 : ℝ → ℂ) =ᵐ[volume.restrict Ω] fun _ ↦ c := by
  refine ⟨fun ⟨p, hp⟩ ↦ ⟨p.1.coeff 0, hp ▸ (coe_pAE Ω p.1).mono fun _ hx ↦ ?_⟩, fun ⟨c, hc⟩ ↦
    ⟨degLTC c, Subtype.ext <| AEEqFun.ext <| (coe_pAE Ω _).trans <| by
      simpa [degLTC] using hc.symm⟩⟩
  have h0 := eq_C_of_degree_le_zero <| mem_degreeLE.1 <| by
    simpa [degreeLT_succ_eq_degreeLE] using p.2
  change (pAE Ω p.1 : ℝ → ℂ) _ = _; rw [hx, h0]; simp
/-- Typeclass witnessing that $\Omega$ is one of the tadpole edges $R_1$ or $R_2(L)$. -/
class IsEdgeDomain (Ω : Opens ℝ) : Prop where
  /-- $\Omega$ is either $R_1 = (0, +\infty)$ or $R_2(L) = (0, L)$. -/
  eq_edgeR1_or_edgeR2 : Ω = edgeR1 ∨ ∃ L : ℝ, Ω = edgeR2 L
instance instIsEdgeDomainEdgeR1 : IsEdgeDomain edgeR1 := ⟨Or.inl rfl⟩
instance instIsEdgeDomainEdgeR2 (L : ℝ) : IsEdgeDomain (edgeR2 L) := ⟨Or.inr ⟨L, rfl⟩⟩
private theorem ae_eq_add_Ioi {u f : ℝ → ℂ} (h : ∀ n : ℕ, ∃ c : ℂ,
    u =ᵐ[μR (Ioo 0 (n + 2 : ℝ))] fun t ↦ c + f t) :
    ∃ c : ℂ, u =ᵐ[μR (Ioi 0)] fun t ↦ c + f t := by
  choose c hc using h; have hU : (⋃ n : ℕ, Ioo (0 : ℝ) (n + 2)) = Ioi 0 := Set.ext fun x ↦
    ⟨fun hx ↦ let ⟨_, h⟩ := mem_iUnion.1 hx; h.1, fun hx ↦ let ⟨n, _⟩ := exists_nat_gt x
      mem_iUnion.2 ⟨n, hx, by linarith⟩⟩
  have : (ae (μR (Ioo (0 : ℝ) ((0 : ℕ) + 2 : ℝ)))).NeBot := ae_restrict_neBot.2 (by simp)
  refine ⟨c 0, hU ▸ (ae_restrict_iUnion_iff _ _).2 fun n ↦ ?_⟩
  obtain ⟨_, h1, h0⟩ := ((ae_sub (Ioo_subset_Ioo le_rfl (by simp)) (hc n)).and (hc 0)).exists
  exact add_right_cancel (h1.symm.trans h0) ▸ hc n
private theorem const_wd0 {Ω : Opens ℝ} [IsEdgeDomain Ω] {u : ℝ → ℂ} (h : WD Ω u 0) :
    ∃ c : ℂ, u =ᵐ[μR Ω] fun _ ↦ c := by
  rcases IsEdgeDomain.eq_edgeR1_or_edgeR2 (Ω := Ω) with rfl | ⟨_, rfl⟩
  · simpa [coe_edgeR1] using ae_eq_add_Ioi (f := 0) fun n ↦ by simpa using
      (h.mono (Ω' := ⟨Ioo 0 (n + 2 : ℝ), isOpen_Ioo⟩) Ioo_subset_Ioi_self).exists_ae_eq_const
  · exact h.exists_ae_eq_const
private theorem locL2_wd {Ω : Opens ℝ} [IsEdgeDomain Ω] {u : AEE Ω} {u' : ℝ → ℂ} (h : WD Ω u u') :
    IsLocL2On Ω u := fun K hKΩ hK ↦ by
  rcases K.eq_empty_or_nonempty with rfl | hne; · simp
  have ha := hKΩ (hK.sInf_mem hne); have hb := hKΩ (hK.sSup_mem hne)
  obtain ⟨b, hsa, hsb, hI⟩ : ∃ b, sInf K / 2 < sInf K ∧ sSup K < b ∧ Icc (sInf K / 2) b ⊆ Ω := by
    rcases IsEdgeDomain.eq_edgeR1_or_edgeR2 (Ω := Ω) with rfl | ⟨L, rfl⟩
    · exact ⟨_, half_lt_self ha, lt_add_one _, fun _ hx ↦ (half_pos ha).trans_le hx.1⟩
    · exact ⟨(sSup K + L) / 2, half_lt_self ha.1, by linarith [hb.2], fun _ hx ↦
        ⟨(half_pos ha.1).trans_le hx.1, hx.2.trans_lt (by linarith [hb.2])⟩⟩
  have hKI : K ⊆ Ioo (sInf K / 2) b := fun _ hx ↦ ⟨hsa.trans_le (csInf_le hK.bddBelow hx),
    (le_csSup hK.bddAbove hx).trans_lt hsb⟩
  obtain ⟨_, hv, hae⟩ := (h.mono (Ω' := ⟨Ioo _ b, isOpen_Ioo⟩) (Ioo_subset_Icc_self.trans
    hI)).exists_continuousOn_ae_eq ((h.locallyIntegrableOn_deriv.integrableOn_compact_subset hI
    isCompact_Icc).mono_set Ioo_subset_Icc_self)
  exact (memLp_cont hK (hv.mono (hKI.trans Ioo_subset_Icc_self))).ae_eq (ae_sub hKI hae.symm)
theorem ker_topDerivLM_eq_edgePolySubmodule (Ω : Opens ℝ) [IsEdgeDomain Ω] (k : ℕ) :
    LinearMap.ker (EdgeDotHm.topDerivLM Ω (k + 1)) = edgePolySubmodule Ω k := by
  refine le_antisymm ?_ (edgePolySubmodule_le_ker Ω k); induction k with
  | zero =>
    exact fun u hu ↦ mem_edgePolySubmodule_zero_iff.2 <| const_wd0 <|
      u.hasWeakLineDerivOn.congr_ae_deriv
        ((show u.deriv = 0 from LinearMap.mem_ker.1 hu) ▸ Lp.coeFn_zero ℂ 2 _)
  | succ k ih =>
    intro u hu; let tc : Chain Ω (k + 1) (u.iterDeriv 1) (fun l ↦ u.iterDeriv l.succ) := ⟨rfl,
      fun l ↦ by simpa [Fin.castSucc_succ] using u.hasWeakLineDerivOn_iterDeriv l.succ,
      by simpa [Fin.succ_last] using u.memLp_last⟩
    obtain ⟨q, hq⟩ := ih (LinearMap.mem_ker.2 <| Subtype.ext <| (Fin.succ_last (k + 1) ▸
      congr_fun (EdgeDotHm.eq_chain ⟨_, locL2_wd (tc.2.1 0), ⟨_, tc⟩⟩ tc) (Fin.last _)).trans
        (congrArg Subtype.val (LinearMap.mem_ker.1 hu)))
    let Q : degreeLT ℂ (k + 2) := ⟨∑ i : Fin (k + 1), monomial i.succ (q.1.coeff i /
      (i + 1 : ℂ)), Submodule.sum_mem _ fun _ _ ↦ monomial_coe_mem_degreeLT _ _⟩
    have hQd : Q.1.derivative = q.1 := by
      simp only [Q, map_sum, derivative_monomial, Fin.val_succ, Nat.add_sub_cancel, Nat.cast_add,
        Nat.cast_one, div_mul_cancel₀ _ (Nat.cast_add_one_ne_zero (R := ℂ) _)]
      exact (q.1.sum_fin (monomial ·) (by simp) (mem_degreeLT.1 q.2)).trans (sum_monomial_eq q.1)
    have hq1 : pAE Ω q.1 = u.iterDeriv 1 := congrArg Subtype.val hq
    have hd := (u - polyToEdgeDotHm Ω (k + 1) Q).hasWeakLineDerivOn_iterDeriv 0
    simp [(polyToEdgeDotHm Ω (k + 1) Q).eq_chain (poly_chain Ω Q), hQd, hq1] at hd
    obtain ⟨c, hc⟩ := const_wd0 (hd.congr_ae_deriv AEEqFun.coeFn_zero)
    exact ⟨Q + degLTC c, by rw [map_add, ← eq_sub_iff_add_eq']; exact EdgeDotHm.ext <|
      AEEqFun.ext <| (coe_pAE Ω _).trans (by simpa [degLTC] using hc.symm)⟩
theorem surjective_topDerivLM (Ω : Opens ℝ) [IsEdgeDomain Ω] (m : ℕ) :
    Function.Surjective (EdgeDotHm.topDerivLM Ω m) := by induction m with
  | zero =>
    exact fun g ↦ let hc : Chain Ω 0 g.1 (fun _ ↦ g.1) := ⟨rfl, Fin.elim0, Lp.memLp g⟩
    let v : EdgeDotHm Ω 0 := ⟨g.1, fun _ h _ ↦ mem_mono h (Lp.memLp g), ⟨_, hc⟩⟩
    ⟨v, Subtype.ext <| congr_fun (v.eq_chain hc) 0⟩
  | succ m ih =>
    intro g; obtain ⟨u, rfl⟩ := ih g; have hl := locInt_compact u.isLocL2On
    let mkU {f : ℝ → ℂ} (hc : ContinuousOn f Ω) (hw : WD Ω f u.1) :
        ∃ v, EdgeDotHm.topDerivLM Ω (m + 1) v = EdgeDotHm.topDerivLM Ω m u :=
      let W : AEE Ω := AEEqFun.mk f (hc.aestronglyMeasurable Ω.isOpen.measurableSet)
      let hcW : Chain Ω (m + 1) W (Fin.cases W u.iterDeriv) := ⟨rfl, fun l ↦ by
        cases l using Fin.cases; exacts [(u.iterDeriv_zero_index ▸ hw.congr_ae
          (AEEqFun.coeFn_mk f _).symm : WD Ω W _), u.hasWeakLineDerivOn_iterDeriv _],
        by dsimp only; rw [← Fin.succ_last, Fin.cases_succ]; exact u.memLp_last⟩
      let v : EdgeDotHm Ω (m + 1) := ⟨W, locL2_cont hc, ⟨_, hcW⟩⟩
      ⟨v, Subtype.ext <| (congr_fun (v.eq_chain hcW) (Fin.last _)).trans
        (by simp [← Fin.succ_last]; rfl)⟩
    rcases IsEdgeDomain.eq_edgeR1_or_edgeR2 (Ω := Ω) with rfl | ⟨L, rfl⟩
    · let h1 (x : ℝ) := hl.mono_set (Ioo_subset_Ioi_self : Ioo 0 (x + 2) ⊆ Ioi 0)
      let ht x (hx : 0 < x) : (1 : ℝ) ∈ Ioo 0 (x + 2) := ⟨zero_lt_one, by linarith⟩
      exact mkU (fun x hx ↦ ((continuousOn_primitive_interval_of_locallyIntegrableOn (h1 x)
        (ht x hx)).continuousAt (Ioo_mem_nhds hx (by linarith))).continuousWithinAt)
        (hasWeakLineDerivOn_iff_locally.2 fun x hx ↦ ⟨⟨Ioo 0 (x + 2), isOpen_Ioo⟩,
          ⟨hx, by linarith⟩, hasWeakLineDerivOn_intervalIntegral (h1 x) (ht x hx)⟩)
    · rcases le_or_gt L 0 with hL | hL
      · exact mkU continuousOn_const ((hasWeakLineDerivOn_zero ..).congr_ae_deriv
          (by simp [Ioo_eq_empty_of_le hL, EventuallyEq]))
      · have ht₀ : L / 2 ∈ Ioo (0 : ℝ) L := ⟨by linarith, by linarith⟩
        exact mkU (continuousOn_primitive_interval_of_locallyIntegrableOn hl ht₀)
          (hasWeakLineDerivOn_intervalIntegral hl ht₀)
/-- Quotient $\widehat{H}^{k+1}$. -/ @[expose] def EdgeHatHm (Ω : Opens ℝ) (k : ℕ) : Type :=
  EdgeDotHm Ω (k + 1) ⧸ edgePolySubmodule Ω k
instance instAddCommGroupEdgeHatHm (Ω : Opens ℝ) (k : ℕ) : AddCommGroup (EdgeHatHm Ω k) :=
  inferInstanceAs (AddCommGroup (EdgeDotHm Ω (k + 1) ⧸ edgePolySubmodule Ω k))
instance instModuleEdgeHatHm (Ω : Opens ℝ) (k : ℕ) : Module ℂ (EdgeHatHm Ω k) :=
  inferInstanceAs (Module ℂ (EdgeDotHm Ω (k + 1) ⧸ edgePolySubmodule Ω k))
namespace EdgeHatHm
/-- Quotient map to $\widehat{H}^{k+1}$. -/ def mk {Ω : Opens ℝ} {k : ℕ} :
    EdgeDotHm Ω (k + 1) →ₗ[ℂ] EdgeHatHm Ω k := (edgePolySubmodule Ω k).mkQ
/-- Induced $(k+1)$-th derivative map. -/ def derivLM (Ω : Opens ℝ) (k : ℕ) :
    EdgeHatHm Ω k →ₗ[ℂ] Lp ℂ 2 (volume.restrict (Ω : Set ℝ)) :=
  (edgePolySubmodule Ω k).liftQ (EdgeDotHm.topDerivLM Ω (k + 1)) (edgePolySubmodule_le_ker Ω k)
@[simp] theorem derivLM_mk {Ω : Opens ℝ} {k : ℕ} (u : EdgeDotHm Ω (k + 1)) :
    derivLM Ω k (mk u) = EdgeDotHm.topDerivLM Ω (k + 1) u := by rfl
/-- $\widehat{H}^{k+1}(\Omega) \simeq L^2(\Omega)$. -/ def derivEquiv (Ω : Opens ℝ)
    [IsEdgeDomain Ω] (k : ℕ) : EdgeHatHm Ω k ≃ₗ[ℂ] Lp ℂ 2 (volume.restrict (Ω : Set ℝ)) :=
  (Submodule.quotEquivOfEq _ _ (ker_topDerivLM_eq_edgePolySubmodule Ω k).symm).trans
    ((EdgeDotHm.topDerivLM Ω (k + 1)).quotKerEquivOfSurjective (surjective_topDerivLM Ω (k + 1)))
@[simp] theorem derivEquiv_apply (Ω : Opens ℝ) [IsEdgeDomain Ω] (k : ℕ) (q : EdgeHatHm Ω k) :
    derivEquiv Ω k q = derivLM Ω k q := by induction q using Submodule.Quotient.induction_on; rfl
end EdgeHatHm
section
variable (Ω : Opens ℝ) [IsEdgeDomain Ω] (k : ℕ)
/-- Inner product core on $\widehat{H}^{k+1}$. -/ @[expose, instance_reducible]
def edgeHatHmCore : InnerProductSpace.Core ℂ (EdgeHatHm Ω k) where
  inner x y := ⟪EdgeHatHm.derivLM Ω k x, EdgeHatHm.derivLM Ω k y⟫_ℂ
  conj_inner_symm _ _ := inner_conj_symm _ _; re_inner_nonneg _ := inner_self_nonneg
  add_left _ _ _ := by rw [map_add, inner_add_left]
  smul_left _ _ _ := by rw [map_smul, inner_smul_left]
  definite x hx := (EdgeHatHm.derivEquiv Ω k).injective (by simpa using inner_self_eq_zero.1 hx)
instance instNormedAddCommGroupEdgeHatHm : NormedAddCommGroup (EdgeHatHm Ω k) :=
  (edgeHatHmCore Ω k).toNormedAddCommGroup
instance instInnerProductSpaceEdgeHatHm : InnerProductSpace ℂ (EdgeHatHm Ω k) :=
  InnerProductSpace.ofCore (edgeHatHmCore Ω k).toCore
/-- $\widehat{H}^{k+1} \simeq_{\mathrm{li}} L^2$. -/ def EdgeHatHm.derivLIE :
    EdgeHatHm Ω k ≃ₗᵢ[ℂ] Lp ℂ 2 (volume.restrict (Ω : Set ℝ)) := { EdgeHatHm.derivEquiv Ω k with
  norm_map' q := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 <| by
    simp only [norm_sq_eq_re_inner (𝕜 := ℂ), EdgeHatHm.derivEquiv_apply]; rfl }
@[simp] theorem EdgeHatHm.derivLIE_apply (q : EdgeHatHm Ω k) :
    EdgeHatHm.derivLIE Ω k q = EdgeHatHm.derivLM Ω k q := EdgeHatHm.derivEquiv_apply Ω k q
instance instCompleteSpaceEdgeHatHm : CompleteSpace (EdgeHatHm Ω k) :=
  (completeSpace_congr (e := (EdgeHatHm.derivLIE Ω k).toEquiv)
    (EdgeHatHm.derivLIE Ω k).isometry.isUniformEmbedding).2 inferInstance
end
@[simp] theorem EdgeHatHm.inner_mk_mk {Ω : Opens ℝ} [IsEdgeDomain Ω] {k : ℕ}
    (f g : EdgeDotHm Ω (k + 1)) : ⟪EdgeHatHm.mk f, EdgeHatHm.mk g⟫_ℂ =
      ⟪EdgeDotHm.topDerivLM Ω (k + 1) f, EdgeDotHm.topDerivLM Ω (k + 1) g⟫_ℂ := by rfl
@[simp] theorem EdgeHatHm.norm_mk {Ω : Opens ℝ} [IsEdgeDomain Ω] {k : ℕ}
    (f : EdgeDotHm Ω (k + 1)) : ‖EdgeHatHm.mk f‖ = ‖EdgeDotHm.topDerivLM Ω (k + 1) f‖ :=
  ((EdgeHatHm.derivLIE Ω k).norm_map (EdgeHatHm.mk f)).symm
/-- $\widehat{H}^{k+1}(R_1)$. -/ abbrev HatHmR1 (k : ℕ) : Type := EdgeHatHm edgeR1 k
/-- $\widehat{H}^{k+1}(R_2)$. -/ abbrev HatHmR2 (L : ℝ) (k : ℕ) : Type := EdgeHatHm (edgeR2 L) k
/-! ### 5. Continuous Representatives, Traces, Second-Order Bridges, IBP & Constructors -/
private theorem int_Ioo {S : Set ℝ} {a b : ℝ} (h : Ioo a b ⊆ S) (f : Lp ℂ 2 (μR S)) :
    IntegrableOn f (Ioo a b) volume := (Lp.memLp f).integrableOn_of_subset one_le_two h (by simp)
private theorem memLp_Ioo {L : ℝ} {f : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 L)) : MemLp f 2
    (μR (Ioo 0 L)) := hf.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
  Ioo_subset_Icc_self 2
private theorem sq_int_le {S A : Set ℝ} (hAS : A ⊆ S) (hfin : volume A < ⊤) (f : Lp ℂ 2 (μR S)) :
    (∫ t in A, ‖f t‖) ^ 2 ≤ volume.real A * ∫ t in A, ‖f t‖ ^ 2 :=
  TauCeti.MeasureTheory.sq_setIntegral_le_measureReal_mul_setIntegral_sq _ A hfin.ne
    (mem_mono hAS (Lp.memLp f)).norm.integrable_sq
private theorem int_sq_mono {S A B : Set ℝ} (hAB : A ⊆ B) (hBS : B ⊆ S) (f : Lp ℂ 2 (μR S)) :
    ∫ t in A, ‖f t‖ ^ 2 ≤ ∫ t in B, ‖f t‖ ^ 2 := setIntegral_mono_set
  (mem_mono hBS (Lp.memLp f)).norm.integrable_sq (.of_forall fun _ ↦ sq_nonneg _)
  (Eventually.of_forall fun (x : ℝ) (hx : x ∈ A) ↦ hAB hx)
private theorem sqrt_le_norm {Ω : Opens ℝ} {A : Set ℝ} (hA : A ⊆ Ω) (g : L2E Ω) :
    Real.sqrt (∫ s in A, ‖g s‖ ^ 2) ≤ ‖g‖ :=
  Real.sqrt_le_iff.2 ⟨norm_nonneg _, Lp.setIntegral_norm_sq_le_norm_sq g hA⟩
private theorem chain_one {Ω : Opens ℝ} {u u' : AEE Ω} (hd : WD Ω u u') (hm : MemLp u' 2 (μR Ω)) :
    Chain Ω 1 u (Fin.cases u fun _ ↦ u') := ⟨rfl, fun l ↦ by fin_cases l; exact hd, hm⟩
private theorem norm_Ioo {S : Set ℝ} {a b t : ℝ} (hab : a < b) (hsub : Ioo a b ⊆ S)
    {u u' : Lp ℂ 2 (μR S)} {uc : ℝ → ℂ} (huc : ContinuousOn uc (Icc a b))
    (hae : (u : ℝ → ℂ) =ᵐ[μR (Ioo a b)] uc) (hw : WD ⟨Ioo a b, isOpen_Ioo⟩ u u')
    (ht : t ∈ Icc a b) : ‖uc t‖ ≤ (b - a)⁻¹ * (√(b - a) * √(∫ s in Ioo a b, ‖u s‖ ^ 2)) +
      √(b - a) * √(∫ s in Ioo a b, ‖u' s‖ ^ 2) :=
  have hv : volume.real (Ioo a b) = b - a := by simp [Measure.real, hab.le]
  have bd g := (Real.le_sqrt_of_sq_le (hv ▸ sq_int_le hsub (by simp) g)).trans_eq
    (Real.sqrt_mul (sub_nonneg.2 hab.le) _)
  (hw.norm_le_setAverage_add_integral hab (int_Ioo hsub u') huc hae ht).trans <| by
    rw [setAverage_eq, hv, smul_eq_mul]; gcongr; exacts [bd u, bd u']
namespace DotH1R1
section
variable (u : DotH1R1)
private theorem ae_Ioi :
    ∃ c : ℂ, (u.1 : ℝ → ℂ) =ᵐ[μR (Ioi 0)] fun x ↦ c + ∫ t in 0..x, u.deriv t :=
  ae_eq_add_Ioi fun n ↦ (u.hasWeakLineDerivOn.mono (Ω' := ⟨Ioo 0 (n + 2 : ℝ), isOpen_Ioo⟩)
    Ioo_subset_Ioi_self).exists_ae_eq_add_intervalIntegral_left (int_Ioo Ioo_subset_Ioi_self _)
/-- Continuous rep on $[0, \infty)$ of $u \in \dot{H}^1(R_1)$. -/ def contRep (x : ℝ) : ℂ :=
  u.ae_Ioi.choose + ∫ t in (0 : ℝ)..max x 0, u.deriv t
theorem contRep_sub_contRep {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    u.contRep b - u.contRep a = ∫ t in a..b, u.deriv t :=
  have ii {x : ℝ} (hx : 0 ≤ x) : IntervalIntegrable u.deriv volume 0 x := intervalIntegrable_iff.2
    ((int_Ioo (Ioo_subset_Ioi_self : Ioo 0 (x + 1) ⊆ _) u.deriv).mono_set
      (uIoc_of_le hx ▸ Ioc_subset_Ioo_right (lt_add_one x)))
  by simpa [contRep, ha, hb] using integral_interval_sub_left (ii hb) (ii ha)
theorem continuousOn_contRep : ContinuousOn u.contRep (Ici (0 : ℝ)) := fun x hx ↦
  (((continuousOn_const.add (continuousOn_primitive_interval_of_integrableOn_Ioo (a := 0)
    (b := x + 1) (int_Ioo Ioo_subset_Ioi_self u.deriv) ⟨le_rfl, by linarith [mem_Ici.1 hx]⟩)
    ).congr fun _ hy ↦ by simp [contRep, hy.1]; rfl).continuousWithinAt
    ⟨hx, (lt_add_one x).le⟩).mono_of_mem_nhdsWithin <| mem_nhdsWithin.2
    ⟨Iio (x + 1), isOpen_Iio, lt_add_one x, fun _ h ↦ ⟨h.2, h.1.le⟩⟩
theorem ae_eq_contRep : (u.1 : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))] u.contRep := by
  filter_upwards [u.ae_Ioi.choose_spec, ae_restrict_mem isOpen_Ioi.measurableSet] with x hx hm
  simp [contRep, hx, max_eq_left hm.le]
theorem hasWeakLineDerivOn_contRep : HasWeakLineDerivOn volume edgeR1 u.contRep u.deriv 1 :=
  u.hasWeakLineDerivOn.congr_ae u.ae_eq_contRep
theorem contRep_unique {v : ℝ → ℂ} (hv : ContinuousOn v (Ici (0 : ℝ)))
    (hae : (u.1 : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))] v) : EqOn v u.contRep (Ici 0) :=
  (Measure.eqOn_open_of_ae_eq (hae.symm.trans u.ae_eq_contRep) isOpen_Ioi (hv.mono
    Ioi_subset_Ici_self) (u.continuousOn_contRep.mono Ioi_subset_Ici_self)).of_subset_closure
    hv u.continuousOn_contRep Ioi_subset_Ici_self (by rw [closure_Ioi])
theorem norm_contRep_sub_sq_le_setIntegral_Ioi {T x : ℝ} (hT : 0 ≤ T) (hx : T ≤ x) :
    ‖u.contRep x - u.contRep T‖ ^ 2 ≤ (x - T) * ∫ t in Ioi T, ‖u.deriv t‖ ^ 2 := by
  rw [u.contRep_sub_contRep hT (hT.trans hx), integral_of_le hx]
  have hTx : Ioc T x ⊆ Ioi T := Ioc_subset_Ioi_self
  exact ((pow_le_pow_left₀ (norm_nonneg _) (MeasureTheory.norm_integral_le_integral_norm _) 2
    ).trans <| (by simp [Measure.real, hx] : volume.real (Ioc T x) = x - T) ▸ sq_int_le
    (hTx.trans (Ioi_subset_Ioi hT)) (by simp) _).trans <| mul_le_mul_of_nonneg_left
    (int_sq_mono hTx (Ioi_subset_Ioi hT) u.deriv) (sub_nonneg.2 hx)
theorem norm_contRep_sub_le {a x : ℝ} (ha : 0 ≤ a) (hx : a ≤ x) :
    ‖u.contRep x - u.contRep a‖ ≤ Real.sqrt (x - a) * ‖u.deriv‖ :=
  ((Real.le_sqrt_of_sq_le (u.norm_contRep_sub_sq_le_setIntegral_Ioi ha hx)).trans_eq
    (Real.sqrt_mul (sub_nonneg.2 hx) _)).trans <| mul_le_mul_of_nonneg_left
    (sqrt_le_norm (coe_edgeR1.symm ▸ Ioi_subset_Ioi ha) u.deriv) (Real.sqrt_nonneg _)
end
/-- Trace $u(0^+)$ on $\dot{H}^1(R_1)$. -/ def traceZero : DotH1R1 →ₗ[ℂ] ℂ := ⟨⟨(·.contRep 0),
  fun u v ↦ ((u + v).contRep_unique (u.continuousOn_contRep.add v.continuousOn_contRep)
    ((AEEqFun.coeFn_add _ _).trans (u.ae_eq_contRep.add v.ae_eq_contRep)) self_mem_Ici).symm⟩,
  fun c u ↦ ((c • u).contRep_unique (u.continuousOn_contRep.const_smul c)
    ((AEEqFun.coeFn_smul c _).trans (u.ae_eq_contRep.const_smul c)) self_mem_Ici).symm⟩
@[simp] theorem traceZero_apply (u : DotH1R1) : traceZero u = u.contRep 0 := by rfl
end DotH1R1
namespace DotH1R2
variable {L : ℝ}
private theorem ex_rep (u : DotH1R2 L) :
    ∃ v : ℝ → ℂ, ContinuousOn v (Icc 0 L) ∧ (u.1 : ℝ → ℂ) =ᵐ[μR (Ioo 0 L)] v :=
  u.hasWeakLineDerivOn.exists_continuousOn_ae_eq (int_Ioo Subset.rfl u.deriv)
/-- Continuous rep on $[0, L]$ ($0$ if $L \le 0$). -/ def contRep (u : DotH1R2 L) : ℝ → ℂ :=
  if 0 < L then u.ex_rep.choose else 0
section
variable (hL : 0 < L) (u : DotH1R2 L)
include hL
theorem continuousOn_contRep : ContinuousOn u.contRep (Icc 0 L) := by
  simpa [contRep, hL] using u.ex_rep.choose_spec.1
theorem ae_eq_contRep : (u.1 : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 L)] u.contRep := by
  simpa [contRep, hL] using u.ex_rep.choose_spec.2
theorem hasWeakLineDerivOn_contRep : HasWeakLineDerivOn volume (edgeR2 L) u.contRep u.deriv 1 :=
  u.hasWeakLineDerivOn.congr_ae (u.ae_eq_contRep hL)
theorem contRep_unique {v : ℝ → ℂ} (hv : ContinuousOn v (Icc 0 L))
    (hae : (u.1 : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 L)] v) : EqOn v u.contRep (Icc 0 L) :=
  (Measure.eqOn_open_of_ae_eq (hae.symm.trans (u.ae_eq_contRep hL)) isOpen_Ioo (hv.mono
    Ioo_subset_Icc_self) ((u.continuousOn_contRep hL).mono Ioo_subset_Icc_self)).of_subset_closure
    hv (u.continuousOn_contRep hL) Ioo_subset_Icc_self (closure_Ioo hL.ne).ge
theorem contRep_sub_contRep {a b : ℝ} (ha : a ∈ Icc 0 L) (hb : b ∈ Icc 0 L) :
    u.contRep b - u.contRep a = ∫ t in a..b, u.deriv t := (u.hasWeakLineDerivOn.integral_eq_sub
  (int_Ioo Subset.rfl u.deriv) (u.continuousOn_contRep hL) (u.ae_eq_contRep hL) ha hb).symm
end
private def evalLM (L t : ℝ) (ht : 0 < L → t ∈ Icc 0 L) : DotH1R2 L →ₗ[ℂ] ℂ :=
  ⟨⟨fun u ↦ u.contRep t, fun u v ↦ (le_or_gt L 0).elim (fun h ↦ by simp [contRep, not_lt.2 h])
    fun h ↦ ((u + v).contRep_unique h ((u.continuousOn_contRep h).add (v.continuousOn_contRep h))
      ((AEEqFun.coeFn_add _ _).trans ((u.ae_eq_contRep h).add (v.ae_eq_contRep h)))
        (ht h)).symm⟩, fun c u ↦ (le_or_gt L 0).elim (fun h ↦ by simp [contRep, not_lt.2 h])
    fun h ↦ ((c • u).contRep_unique h ((u.continuousOn_contRep h).const_smul c)
      ((AEEqFun.coeFn_smul c _).trans ((u.ae_eq_contRep h).const_smul c)) (ht h)).symm⟩
/-- Trace $u(0^+)$ on $\dot{H}^1(R_2)$. -/ def traceZero (L : ℝ) : DotH1R2 L →ₗ[ℂ] ℂ :=
  evalLM L 0 fun hL ↦ left_mem_Icc.2 hL.le
/-- Trace $u(L^-)$ on $\dot{H}^1(R_2)$. -/ def traceL (L : ℝ) : DotH1R2 L →ₗ[ℂ] ℂ :=
  evalLM L L fun hL ↦ right_mem_Icc.2 hL.le
@[simp] theorem traceZero_apply {L : ℝ} (u : DotH1R2 L) : traceZero L u = u.contRep 0 := by rfl
@[simp] theorem traceL_apply {L : ℝ} (u : DotH1R2 L) : traceL L u = u.contRep L := by rfl
theorem traceL_sub_traceZero {L : ℝ} (hL : 0 < L) (u : DotH1R2 L) : traceL L u - traceZero L u =
    ∫ t in 0..L, u.deriv t := u.contRep_sub_contRep hL ⟨le_rfl, hL.le⟩ ⟨hL.le, le_rfl⟩
end DotH1R2
/-- Inclusion $H^1(\Omega) \to \dot{H}^1(\Omega)$. -/ def EdgeHm.toDotH1LM (Ω : Opens ℝ) :
    EdgeHm Ω 1 →ₗ[ℂ] EdgeDotHm Ω 1 where
  toFun w := ⟨w.val.1, fun _ h _ ↦ mem_mono h (Lp.memLp w.val), ⟨_, chain_one
    w.hasWeakLineDerivOn (Lp.memLp w.deriv)⟩⟩; map_add' _ _ := rfl; map_smul' _ _ := rfl
theorem EdgeHm.coeFn_toDotH1LM {Ω : Opens ℝ} (w : EdgeHm Ω 1) :
    ((EdgeHm.toDotH1LM Ω w).1 : ℝ → ℂ) =ᵐ[volume.restrict Ω] w.val := EventuallyEq.rfl
@[simp] theorem EdgeHm.toDotH1LM_deriv {Ω : Opens ℝ} (w : EdgeHm Ω 1) :
    (EdgeHm.toDotH1LM Ω w).deriv = w.deriv :=
  Lp.ext (weakLineDerivOn_unique (EdgeHm.toDotH1LM Ω w).hasWeakLineDerivOn w.hasWeakLineDerivOn)
private theorem chain_h2 {Ω : Opens ℝ} (w : EdgeHm Ω 2) :
    Chain Ω 2 w.val.1 (Fin.cases w.val.1 (Fin.cases w.deriv.1 fun _ ↦ (w.iterDeriv 2).1)) :=
  ⟨rfl, fun l ↦ by
    fin_cases l; exacts [w.hasWeakLineDerivOn, w.hasWeakLineDerivOn_iterDeriv 1],
    Lp.memLp (w.iterDeriv 2)⟩
/-- Inclusion $H^2(\Omega) \to \dot{H}^2(\Omega)$. -/ def EdgeHm.toDotH2LM (Ω : Opens ℝ) :
    EdgeHm Ω 2 →ₗ[ℂ] EdgeDotHm Ω 2 where
  toFun w := ⟨w.val.1, fun _ h _ ↦ mem_mono h (Lp.memLp w.val), ⟨_, chain_h2 w⟩⟩
  map_add' _ _ := rfl; map_smul' _ _ := rfl
theorem EdgeHm.toDotH2LM_val {Ω : Opens ℝ} (w : EdgeHm Ω 2) :
    (EdgeHm.toDotH2LM Ω w).1 = w.val.1 := by rfl
theorem EdgeHm.coeFn_toDotH2LM {Ω : Opens ℝ} (w : EdgeHm Ω 2) :
    ((EdgeHm.toDotH2LM Ω w).1 : ℝ → ℂ) =ᵐ[volume.restrict Ω] w.val := EventuallyEq.rfl
@[simp] theorem EdgeHm.toDotH2LM_iterDeriv_one {Ω : Opens ℝ} (w : EdgeHm Ω 2) :
    (EdgeHm.toDotH2LM Ω w).iterDeriv 1 = w.deriv.1 :=
  congr_fun ((EdgeHm.toDotH2LM Ω w).eq_chain (chain_h2 w)) 1
@[simp] theorem EdgeHm.toDotH2LM_topDerivLM {Ω : Opens ℝ} (w : EdgeHm Ω 2) :
    EdgeDotHm.topDerivLM Ω 2 (EdgeHm.toDotH2LM Ω w) = w.iterDeriv 2 :=
  Subtype.ext <| congr_fun ((EdgeHm.toDotH2LM Ω w).eq_chain (chain_h2 w)) 2
/-- Inclusion $H^2(R_1) \to \dot{H}^2(R_1)$. -/ def H2R1.toDotH2 : H2R1 →ₗ[ℂ] DotH2R1 :=
  EdgeHm.toDotH2LM edgeR1
/-- Inclusion $H^2(R_2) \to \dot{H}^2(R_2)$. -/ def H2R2.toDotH2 (L : ℝ) : H2R2 L →ₗ[ℂ] DotH2R2 L :=
  EdgeHm.toDotH2LM (edgeR2 L)
private theorem h1_norm_le {Ω : Opens ℝ} (f : EdgeHm Ω 1) : ‖f.val‖ ≤ ‖f‖ ∧ ‖f.deriv‖ ≤ ‖f‖ :=
  ⟨le_of_sq_le_sq (by linarith [EdgeHm.norm_sq_one_eq f, sq_nonneg ‖f.deriv‖]) (norm_nonneg _),
   le_of_sq_le_sq (by linarith [EdgeHm.norm_sq_one_eq f, sq_nonneg ‖f.val‖]) (norm_nonneg _)⟩
namespace H1R2
/-- $H^1(R_2) \to \dot{H}^1(R_2)$. -/ def toDotH1 (L : ℝ) : H1R2 L →ₗ[ℂ] DotH1R2 L :=
  EdgeHm.toDotH1LM (edgeR2 L)
section
variable {L : ℝ} (u : H1R2 L)
theorem toDotH1_val : ((toDotH1 L u).1 : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 L)] u.val :=
  EdgeHm.coeFn_toDotH1LM u
@[simp] theorem toDotH1_deriv : (toDotH1 L u).deriv = u.deriv := EdgeHm.toDotH1LM_deriv u
/-- Continuous rep on $[0, L]$. -/ @[expose] def contRep : ℝ → ℂ := (toDotH1 L u).contRep
/-- Trace at $0^+$. -/ @[expose] def traceZero : ℂ := DotH1R2.traceZero L (toDotH1 L u)
/-- Trace at $L^-$. -/ @[expose] def traceL : ℂ := DotH1R2.traceL L (toDotH1 L u)
@[simp] theorem traceZero_eq_contRep_zero : u.traceZero = u.contRep 0 := by rfl
@[simp] theorem traceL_eq_contRep_L : u.traceL = u.contRep L := by rfl
end
variable {L : ℝ} (hL : 0 < L)
include hL
theorem ae_eq_contRep (u : H1R2 L) : (u.val : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 L)] u.contRep :=
  (toDotH1 L u).ae_eq_contRep hL
theorem continuousOn_contRep (u : H1R2 L) : ContinuousOn u.contRep (Icc 0 L) :=
  (toDotH1 L u).continuousOn_contRep hL
theorem contRep_unique (u : H1R2 L) {v : ℝ → ℂ} (hv : ContinuousOn v (Icc 0 L))
    (hae : (u.val : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 L)] v) : EqOn v u.contRep (Icc 0 L) :=
  (toDotH1 L u).contRep_unique hL hv hae
theorem traceL_sub_traceZero (u : H1R2 L) : u.traceL - u.traceZero = ∫ t in (0 : ℝ)..L,
    u.deriv t := by simpa [traceL, traceZero] using (toDotH1 L u).traceL_sub_traceZero hL
private theorem norm_contRep_le (u : H1R2 L) {t : ℝ} (ht : t ∈ Icc 0 L) : ‖u.contRep t‖ ≤
    (L⁻¹ * √L + √L) * ‖u‖ := (sub_zero L ▸ norm_Ioo hL (by simp) (u.continuousOn_contRep hL)
  (u.ae_eq_contRep hL) u.hasWeakLineDerivOn ht).trans <| by
    rw [add_mul, mul_assoc]; gcongr; exacts [(sqrt_le_norm (coe_edgeR2 L).ge u.val).trans
      (h1_norm_le u).1, (sqrt_le_norm (coe_edgeR2 L).ge u.deriv).trans (h1_norm_le u).2]
/-- Bounded trace $u(0^+)$ on $H^1(R_2)$. -/ def traceZeroL : H1R2 L →L[ℂ] ℂ :=
  ((DotH1R2.traceZero L).comp (toDotH1 L)).mkContinuous (L⁻¹ * Real.sqrt L + Real.sqrt L)
    fun v ↦ v.norm_contRep_le hL (left_mem_Icc.2 hL.le)
/-- Bounded trace $u(L^-)$ on $H^1(R_2)$. -/ def traceLL : H1R2 L →L[ℂ] ℂ :=
  ((DotH1R2.traceL L).comp (toDotH1 L)).mkContinuous (L⁻¹ * Real.sqrt L + Real.sqrt L)
    fun v ↦ v.norm_contRep_le hL (right_mem_Icc.2 hL.le)
@[simp] theorem traceZeroL_apply (u : H1R2 L) : traceZeroL hL u = u.traceZero := by rfl
@[simp] theorem traceLL_apply (u : H1R2 L) : traceLL hL u = u.traceL := by rfl
variable {f : ℝ → ℂ} (hf : ContDiffOn ℝ 1 f (Icc 0 L))
/-- $u \in H^1(R_2)$ from $C^1$. -/ def ofContDiffOn : H1R2 L :=
  have h1 := memLp_Ioo hf.continuousOn; EdgeHm.mkOne (h1.toLp f) ((memLp_Ioo
    (hf.continuousOn_derivWithin (uniqueDiffOn_Icc hL) le_rfl)).toLp _) <| wd_toLp h1 _ fun _ hx ↦
    ((hf.differentiableOn one_ne_zero _ (Ioo_subset_Icc_self hx)).hasDerivWithinAt).hasDerivAt
      (Icc_mem_nhds hx.1 hx.2)
theorem coeFn_ofContDiffOn_val :
    ((ofContDiffOn hL hf).val : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 L)] f :=
  (memLp_Ioo hf.continuousOn).coeFn_toLp
theorem coeFn_ofContDiffOn_deriv :
    ((ofContDiffOn hL hf).deriv : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 L)] derivWithin f (Icc 0 L) :=
  (memLp_Ioo (hf.continuousOn_derivWithin (uniqueDiffOn_Icc hL) le_rfl)).coeFn_toLp
@[simp] theorem ofContDiffOn_contRep {x : ℝ} (hx : x ∈ Icc 0 L) : (ofContDiffOn hL hf).contRep x =
    f x := (((toDotH1 L (ofContDiffOn hL hf)).contRep_unique hL hf.continuousOn
  (memLp_Ioo hf.continuousOn).coeFn_toLp) hx).symm
theorem ofContDiffOn_traceZero :
    (ofContDiffOn hL hf).traceZero = f 0 := ofContDiffOn_contRep hL hf (left_mem_Icc.2 hL.le)
theorem ofContDiffOn_traceL :
    (ofContDiffOn hL hf).traceL = f L := ofContDiffOn_contRep hL hf (right_mem_Icc.2 hL.le)
end H1R2
namespace DotH1R2
variable {L : ℝ} (hL : 0 < L)
/-- $\dot{H}^1(R_2) \simeq H^1(R_2)$ for $L > 0$. -/ def toH1R2 : DotH1R2 L ≃ₗ[ℂ] H1R2 L :=
  (LinearEquiv.ofBijective (H1R2.toDotH1 L) ⟨fun _ _ h ↦ EdgeHm.ext_one (Subtype.ext
    (congrArg (fun z : DotH1R2 L ↦ z.1) h)), fun u ↦
    let hm := memLp_Ioo (u.continuousOn_contRep hL)
    ⟨EdgeHm.mkOne (hm.toLp u.contRep) u.deriv ((u.hasWeakLineDerivOn_contRep hL).congr_ae
      hm.coeFn_toLp.symm), Subtype.ext (AEEqFun.ext (hm.coeFn_toLp.trans
      (u.ae_eq_contRep hL).symm))⟩⟩).symm
@[simp] theorem toH1R2_symm_apply (w : H1R2 L) : (toH1R2 hL).symm w = H1R2.toDotH1 L w := by rfl
@[simp] theorem toH1R2_deriv (u : DotH1R2 L) : (toH1R2 hL u).deriv = u.deriv := by
  simpa [← toH1R2_symm_apply hL] using (H1R2.toDotH1_deriv (toH1R2 hL u)).symm
@[simp] theorem toH1R2_contRep (u : DotH1R2 L) : (toH1R2 hL u).contRep = u.contRep := by
  rw [H1R2.contRep, ← toH1R2_symm_apply hL, LinearEquiv.symm_apply_apply]
/-- $u \in \dot{H}^1(R_2)$ from `HasDerivAt`. -/ def ofHasDerivAt {f f' : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 L)) (hd : ∀ x ∈ Ioo 0 L, HasDerivAt f (f' x) x)
    (hf' : MemLp f' 2 (volume.restrict (Ioo 0 L))) : DotH1R2 L :=
  H1R2.toDotH1 L (EdgeHm.mkOne (memLp_Ioo hf).toLp (hf'.toLp f') (wd_toLp (memLp_Ioo hf) hf' hd))
theorem coeFn_ofHasDerivAt {f f' : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 L))
    (hd : ∀ x ∈ Ioo 0 L, HasDerivAt f (f' x) x) (hf' : MemLp f' 2 (volume.restrict (Ioo 0 L))) :
    ((ofHasDerivAt hf hd hf').1 : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 L)] f :=
  (memLp_Ioo hf).coeFn_toLp
@[simp] theorem ofHasDerivAt_deriv {f f' : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 L))
    (hd : ∀ x ∈ Ioo 0 L, HasDerivAt f (f' x) x) (hf' : MemLp f' 2 (volume.restrict (Ioo 0 L))) :
    (ofHasDerivAt hf hd hf').deriv = hf'.toLp f' := by
  rw [ofHasDerivAt, H1R2.toDotH1_deriv]; exact EdgeHm.mkOne_deriv
theorem ofHasDerivAt_contRep (hL : 0 < L) {f f' : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 L))
    (hd : ∀ x ∈ Ioo 0 L, HasDerivAt f (f' x) x) (hf' : MemLp f' 2 (volume.restrict (Ioo 0 L)))
    {x : ℝ} (hx : x ∈ Icc 0 L) : (ofHasDerivAt hf hd hf').contRep x = f x :=
  ((ofHasDerivAt hf hd hf').contRep_unique hL hf (coeFn_ofHasDerivAt hf hd hf') hx).symm
theorem ofHasDerivAt_traceZero (hL : 0 < L) {f f' : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 L))
    (hd : ∀ x ∈ Ioo 0 L, HasDerivAt f (f' x) x) (hf' : MemLp f' 2 (volume.restrict (Ioo 0 L))) :
    traceZero L (ofHasDerivAt hf hd hf') = f 0 :=
  ofHasDerivAt_contRep hL hf hd hf' (left_mem_Icc.2 hL.le)
theorem ofHasDerivAt_traceL (hL : 0 < L) {f f' : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 L))
    (hd : ∀ x ∈ Ioo 0 L, HasDerivAt f (f' x) x) (hf' : MemLp f' 2 (volume.restrict (Ioo 0 L))) :
    traceL L (ofHasDerivAt hf hd hf') = f L :=
  ofHasDerivAt_contRep hL hf hd hf' (right_mem_Icc.2 hL.le)
/-- $u \in \dot{H}^1(R_2)$ from $C^1$. -/ def ofContDiffOn {f : ℝ → ℂ}
    (hf : ContDiffOn ℝ 1 f (Icc 0 L)) : DotH1R2 L := H1R2.toDotH1 L (H1R2.ofContDiffOn hL hf)
theorem coeFn_ofContDiffOn {f : ℝ → ℂ} (hf : ContDiffOn ℝ 1 f (Icc 0 L)) :
    ((ofContDiffOn hL hf).1 : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 L)] f :=
  (memLp_Ioo hf.continuousOn).coeFn_toLp
@[simp] theorem ofContDiffOn_deriv {f : ℝ → ℂ} (hf : ContDiffOn ℝ 1 f (Icc 0 L)) :
    (ofContDiffOn hL hf).deriv = (H1R2.ofContDiffOn hL hf).deriv :=
  H1R2.toDotH1_deriv (H1R2.ofContDiffOn hL hf)
@[simp] theorem ofContDiffOn_contRep {f : ℝ → ℂ} (hf : ContDiffOn ℝ 1 f (Icc 0 L)) {x : ℝ}
    (hx : x ∈ Icc 0 L) : (ofContDiffOn hL hf).contRep x = f x :=
  H1R2.ofContDiffOn_contRep hL hf hx
theorem ofContDiffOn_traceZero {f : ℝ → ℂ} (hf : ContDiffOn ℝ 1 f (Icc 0 L)) :
    traceZero L (ofContDiffOn hL hf) = f 0 := H1R2.ofContDiffOn_traceZero hL hf
theorem ofContDiffOn_traceL {f : ℝ → ℂ} (hf : ContDiffOn ℝ 1 f (Icc 0 L)) :
    traceL L (ofContDiffOn hL hf) = f L := H1R2.ofContDiffOn_traceL hL hf
end DotH1R2
private theorem memLp_cexp_mul (z : ℂ) (hz : z.re < 0) : MemLp (fun t : ℝ ↦ Complex.exp (z * t))
    2 (μR (Ioi 0)) := (memLp_two_iff_integrable_sq_norm (by fun_prop)).2 <|
  (by ext t; simp [Complex.norm_exp, ← Real.exp_nat_mul, Complex.mul_re]; ring :
    (fun t : ℝ ↦ ‖Complex.exp (z * t)‖ ^ 2) = fun t ↦ Real.exp (2 * z.re * t)) ▸
  integrableOn_exp_mul_Ioi (by linarith) 0
namespace H1R1
/-- $H^1(R_1) \to \dot{H}^1(R_1)$. -/ def toDotH1 : H1R1 →ₗ[ℂ] DotH1R1 := EdgeHm.toDotH1LM edgeR1
section
variable (u : H1R1)
theorem toDotH1_val : ((toDotH1 u).1 : ℝ → ℂ) =ᵐ[volume.restrict (Ioi 0)] u.val :=
  EdgeHm.coeFn_toDotH1LM u
@[simp] theorem toDotH1_deriv : (toDotH1 u).deriv = u.deriv := EdgeHm.toDotH1LM_deriv u
/-- Continuous rep on $[0, \infty)$. -/ @[expose] def contRep : ℝ → ℂ := (toDotH1 u).contRep
/-- Trace at $0^+$. -/ @[expose] def traceZero : ℂ := DotH1R1.traceZero (toDotH1 u)
theorem ae_eq_contRep : (u.val : ℝ → ℂ) =ᵐ[volume.restrict (Ioi 0)] u.contRep :=
  (toDotH1 u).ae_eq_contRep
theorem continuousOn_contRep : ContinuousOn u.contRep (Ici 0) := (toDotH1 u).continuousOn_contRep
theorem contRep_unique {v : ℝ → ℂ} (hv : ContinuousOn v (Ici (0 : ℝ)))
    (hae : (u.val : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))] v) : EqOn v u.contRep (Ici 0) :=
  (toDotH1 u).contRep_unique hv hae
@[simp] theorem traceZero_eq_contRep_zero : u.traceZero = u.contRep 0 := by rfl
private theorem norm_tail {x : ℝ} (hx : 0 ≤ x) : ‖u.contRep x‖ ≤
    √(∫ s in Ioi x, ‖u.val s‖ ^ 2) + √(∫ s in Ioi x, ‖u.deriv s‖ ^ 2) :=
  have hs : Ioo x (x + 1) ⊆ Ioi 0 := fun _ h ↦ hx.trans_lt h.1
  have bd (g : L2R1) := Real.sqrt_le_sqrt (int_sq_mono Ioo_subset_Ioi_self (Ioi_subset_Ioi hx) g)
  le_trans (by simpa using norm_Ioo (lt_add_one x) hs (u.continuousOn_contRep.mono fun _ h ↦
    hx.trans h.1) (ae_sub hs u.ae_eq_contRep) (u.hasWeakLineDerivOn.mono
    (Ω' := ⟨Ioo x (x + 1), isOpen_Ioo⟩) hs) ⟨le_rfl, (lt_add_one x).le⟩)
    (add_le_add (bd _) (bd _))
theorem norm_traceZero_le : ‖u.traceZero‖ ≤ 2 * ‖u‖ := by
  change ‖u.contRep 0‖ ≤ 2 * ‖u‖; linarith [u.norm_tail le_rfl, sqrt_le_norm coe_edgeR1.ge u.val,
    sqrt_le_norm coe_edgeR1.ge u.deriv, (h1_norm_le u).1, (h1_norm_le u).2]
/-- Bounded trace $u(0^+)$ on $H^1(R_1)$. -/ def traceZeroL : H1R1 →L[ℂ] ℂ :=
  (DotH1R1.traceZero.comp toDotH1).mkContinuous 2 norm_traceZero_le
@[simp] theorem traceZeroL_apply : traceZeroL u = u.traceZero := by rfl
theorem tendsto_contRep_atTop : Tendsto u.contRep atTop (nhds 0) := by
  have tg (g : L2R1) : Tendsto (fun x ↦ Real.sqrt (∫ s in Ioi x, ‖g s‖ ^ 2)) atTop (nhds 0) := by
    have h0 := (Real.continuous_sqrt.tendsto 0).comp (tendsto_integral_Ioi_zero (μ := volume)
      (f := fun s ↦ ‖g s‖ ^ 2) tendsto_id); rwa [Real.sqrt_zero] at h0
  have hsum := (tg u.val).add (tg u.deriv); rw [add_zero] at hsum
  exact tendsto_zero_iff_norm_tendsto_zero.2 <| squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _)
    ((eventually_ge_atTop 0).mono fun _ hx ↦ u.norm_tail hx) hsum
end
theorem tendsto_conj_mul_contRep_atTop (u v : H1R1) :
    Tendsto (fun x ↦ starRingEnd ℂ (u.contRep x) * v.contRep x) atTop (nhds 0) := by
  simpa using ((Complex.continuous_conj.tendsto 0).comp u.tendsto_contRep_atTop).mul
    v.tendsto_contRep_atTop
section
variable {f f' : ℝ → ℂ} (hd : ∀ x > 0, HasDerivAt f (f' x) x)
  (hf : MemLp f 2 (volume.restrict (Ioi 0))) (hf' : MemLp f' 2 (volume.restrict (Ioi 0)))
/-- $u \in H^1(R_1)$ from `HasDerivAt`. -/ def ofHasDerivAt : H1R1 :=
  EdgeHm.mkOne (hf.toLp f) (hf'.toLp f') (wd_toLp hf hf' hd)
@[simp] theorem ofHasDerivAt_val : (ofHasDerivAt hd hf hf').val = hf.toLp f := by rfl
@[simp] theorem ofHasDerivAt_deriv : (ofHasDerivAt hd hf hf').deriv = hf'.toLp f' := by rfl
theorem ofHasDerivAt_contRep (hf_cont : ContinuousOn f (Ici 0)) {x : ℝ} (hx : 0 ≤ x) :
    (ofHasDerivAt hd hf hf').contRep x = f x :=
  ((toDotH1 (ofHasDerivAt hd hf hf')).contRep_unique hf_cont hf.coeFn_toLp hx).symm
theorem ofHasDerivAt_traceZero (hf_cont : ContinuousOn f (Ici 0)) :
    (ofHasDerivAt hd hf hf').traceZero = f 0 := ofHasDerivAt_contRep hd hf hf' hf_cont le_rfl
end
section
variable {f : ℝ → ℂ} (hf_cd : ContDiffOn ℝ 1 f (Ici 0)) (hf : MemLp f 2 (volume.restrict
  (Ioi 0))) (hf' : MemLp (derivWithin f (Ici 0)) 2 (volume.restrict (Ioi 0)))
/-- $u \in H^1(R_1)$ from $C^1$. -/ @[expose] def ofContDiffOn : H1R1 :=
  ofHasDerivAt (fun x hx ↦ ((hf_cd.differentiableOn one_ne_zero x hx.le).hasDerivWithinAt
    ).hasDerivAt (Ici_mem_nhds hx)) hf hf'
@[simp] theorem ofContDiffOn_val : (ofContDiffOn hf_cd hf hf').val = hf.toLp f := by rfl
@[simp] theorem ofContDiffOn_deriv :
    (ofContDiffOn hf_cd hf hf').deriv = hf'.toLp (derivWithin f (Ici 0)) := by rfl
@[simp] theorem ofContDiffOn_contRep {x : ℝ} (hx : 0 ≤ x) : (ofContDiffOn hf_cd hf hf').contRep
    x = f x := ofHasDerivAt_contRep _ hf hf' hf_cd.continuousOn hx
theorem ofContDiffOn_traceZero : (ofContDiffOn hf_cd hf hf').traceZero = f 0 :=
  ofContDiffOn_contRep hf_cd hf hf' le_rfl
end
variable (z : ℂ) (hz : z.re < 0)
/-- Decaying exponential $e^{zx}$ in $H^1(R_1)$. -/ def exp : H1R1 := ofHasDerivAt (fun x _ ↦
  ((Complex.hasDerivAt_exp (z * x)).comp x (Complex.ofRealCLM.hasDerivAt.const_mul z)).congr_deriv
    (by simp [mul_comm])) (memLp_cexp_mul z hz) ((memLp_cexp_mul z hz).const_smul z)
theorem coeFn_exp_val : ((exp z hz).val : ℝ → ℂ) =ᵐ[volume.restrict (Ioi 0)]
    fun t : ℝ ↦ Complex.exp (z * t) := (memLp_cexp_mul z hz).coeFn_toLp
@[simp] theorem exp_contRep {x : ℝ} (hx : 0 ≤ x) : (exp z hz).contRep x = Complex.exp (z * x) :=
  ofHasDerivAt_contRep _ _ _ (Continuous.continuousOn (by fun_prop)) hx
theorem exp_traceZero : (exp z hz).traceZero = 1 := by simp [exp_contRep z hz le_rfl]
@[simp] theorem exp_deriv : (exp z hz).deriv = z • (exp z hz).val := Lp.ext <|
  ((memLp_cexp_mul z hz).const_smul z).coeFn_toLp.trans <|
    ((Lp.coeFn_smul z _).trans ((memLp_cexp_mul z hz).coeFn_toLp.const_smul z)).symm
end H1R1
namespace DotH1R1
section
variable {f f' : ℝ → ℂ} (hf : ContinuousOn f (Ici 0)) (hd : ∀ x > 0, HasDerivAt f (f' x) x)
  (hf' : MemLp f' 2 (volume.restrict (Ioi 0)))
/-- $u \in \dot{H}^1(R_1)$ from `HasDerivAt`. -/ def ofHasDerivAt : DotH1R1 :=
  let hfi := hf.mono Ioi_subset_Ici_self
  ⟨AEEqFun.mk f (hfi.aestronglyMeasurable isOpen_Ioi.measurableSet), locL2_cont hfi, ⟨_, chain_one
    (wd_ae (wd_deriv (hfi.locallyIntegrableOn isOpen_Ioi.measurableSet) (locInt_memLp hf') hd)
      (AEEqFun.coeFn_mk f _) hf'.coeFn_toLp) (Lp.memLp (hf'.toLp f'))⟩⟩
theorem coeFn_ofHasDerivAt :
    ((ofHasDerivAt hf hd hf').1 : ℝ → ℂ) =ᵐ[volume.restrict (Ioi 0)] f := AEEqFun.coeFn_mk f _
theorem ofHasDerivAt_contRep {x : ℝ} (hx : 0 ≤ x) : (ofHasDerivAt hf hd hf').contRep x = f x :=
  ((ofHasDerivAt hf hd hf').contRep_unique hf (coeFn_ofHasDerivAt hf hd hf') hx).symm
theorem ofHasDerivAt_traceZero : (ofHasDerivAt hf hd hf').traceZero = f 0 :=
  ofHasDerivAt_contRep hf hd hf' le_rfl
@[simp] theorem ofHasDerivAt_deriv : (ofHasDerivAt hf hd hf').deriv = hf'.toLp f' :=
  Lp.ext <| weakLineDerivOn_unique (ofHasDerivAt hf hd hf').hasWeakLineDerivOn <|
    wd_ae (wd_deriv ((hf.mono Ioi_subset_Ici_self).locallyIntegrableOn
      isOpen_Ioi.measurableSet) (locInt_memLp hf') hd)
      (coeFn_ofHasDerivAt hf hd hf') hf'.coeFn_toLp
end
section
variable {f : ℝ → ℂ} (hf : ContDiffOn ℝ 1 f (Ici 0))
  (hf' : MemLp (derivWithin f (Ici 0)) 2 (volume.restrict (Ioi 0)))
/-- $u \in \dot{H}^1(R_1)$ from $C^1$. -/ def ofContDiffOn : DotH1R1 :=
  ofHasDerivAt hf.continuousOn (fun _ hx ↦
    ((hf.differentiableOn one_ne_zero _ hx.le).hasDerivWithinAt).hasDerivAt (Ici_mem_nhds hx)) hf'
theorem coeFn_ofContDiffOn :
    ((ofContDiffOn hf hf').1 : ℝ → ℂ) =ᵐ[volume.restrict (Ioi 0)] f :=
  coeFn_ofHasDerivAt hf.continuousOn _ hf'
@[simp] theorem ofContDiffOn_contRep {x : ℝ} (hx : 0 ≤ x) :
    (ofContDiffOn hf hf').contRep x = f x := ofHasDerivAt_contRep hf.continuousOn _ hf' hx
theorem ofContDiffOn_traceZero : (ofContDiffOn hf hf').traceZero = f 0 :=
  ofContDiffOn_contRep hf hf' le_rfl
@[simp] theorem ofContDiffOn_deriv :
    (ofContDiffOn hf hf').deriv = hf'.toLp (derivWithin f (Ici 0)) :=
  ofHasDerivAt_deriv hf.continuousOn _ hf'
end
end DotH1R1
theorem DotH2R1.mem_dotH1_iff_memLp_iterDeriv_one (v : DotH2R1) :
    v.1 ∈ edgeDotHmSubmodule edgeR1 1 ↔ MemLp (v.iterDeriv 1) 2 (volume.restrict (Ioi 0)) :=
  have hv0 := v.iterDeriv_zero_index ▸ v.hasWeakLineDerivOn_iterDeriv 0
  ⟨fun hv1 ↦ let u : DotH1R1 := ⟨v.1, hv1⟩
    (Lp.memLp u.deriv).ae_eq (weakLineDerivOn_unique u.hasWeakLineDerivOn hv0),
    fun hm1 ↦ ⟨v.isLocL2On, ⟨_, chain_one hv0 hm1⟩⟩⟩
/-- $u' \in H^1(R_1)$ when $u' \in L^2$. -/ def DotH2R1.derivH1OfMemLp (v : DotH2R1)
    (hm1 : MemLp (v.iterDeriv 1) 2 (volume.restrict (Ioi 0))) : H1R1 :=
  EdgeDotHm.derivHmOne ⟨v.1, v.mem_dotH1_iff_memLp_iterDeriv_one.2 hm1⟩ v rfl
theorem DotH2R1.derivH1OfMemLp_val_eq (v : DotH2R1)
    (hm1 : MemLp (v.iterDeriv 1) 2 (volume.restrict (Ioi 0))) :
    (v.derivH1OfMemLp hm1).val.1 = v.iterDeriv 1 := by
  change (EdgeDotHm.deriv (⟨v.1, v.mem_dotH1_iff_memLp_iterDeriv_one.2 hm1⟩ : DotH1R1)).1 = _
  exact AEEqFun.ext <| weakLineDerivOn_unique
    (EdgeDotHm.hasWeakLineDerivOn (⟨v.1, v.mem_dotH1_iff_memLp_iterDeriv_one.2 hm1⟩ : DotH1R1))
    (v.iterDeriv_zero_index ▸ v.hasWeakLineDerivOn_iterDeriv 0)
theorem DotH2R1.coeFn_derivH1OfMemLp_val (v : DotH2R1)
    (hm1 : MemLp (v.iterDeriv 1) 2 (volume.restrict (Ioi 0))) :
    ((v.derivH1OfMemLp hm1).val : ℝ → ℂ) =ᵐ[volume.restrict (Ioi 0)] v.iterDeriv 1 :=
  EventuallyEq.of_eq <| congrArg (fun z : ℝ →ₘ[volume.restrict (Ioi 0)] ℂ ↦ (z : ℝ → ℂ))
    (v.derivH1OfMemLp_val_eq hm1)
@[simp] theorem DotH2R1.derivH1OfMemLp_deriv (v : DotH2R1)
    (hm1 : MemLp (v.iterDeriv 1) 2 (volume.restrict (Ioi 0))) :
    (v.derivH1OfMemLp hm1).deriv = EdgeDotHm.topDerivLM edgeR1 2 v := by rfl
private def d2ToD1 {L : ℝ} : DotH2R2 L →ₗ[ℂ] DotH1R2 L := ⟨⟨fun v ↦ ⟨v.iterDeriv 1,
  locL2_wd (v.hasWeakLineDerivOn_iterDeriv 1), ⟨_, chain_one (v.hasWeakLineDerivOn_iterDeriv 1)
  v.memLp_last⟩⟩, fun u v ↦ EdgeDotHm.ext (EdgeDotHm.iterDeriv_add u v 1)⟩,
  fun c v ↦ EdgeDotHm.ext (EdgeDotHm.iterDeriv_smul c v 1)⟩
/-- Derivative $\dot{H}^2(R_2) \to H^1(R_2)$. -/ def DotH2R2.derivH1 {L : ℝ} (hL : 0 < L) :
    DotH2R2 L →ₗ[ℂ] H1R2 L := (DotH1R2.toH1R2 hL).toLinearMap.comp d2ToD1
theorem DotH2R2.derivH1_val_eq {L : ℝ} (hL : 0 < L) (v : DotH2R2 L) :
    (DotH2R2.derivH1 hL v).val.1 = v.iterDeriv 1 :=
  congrArg (fun z : DotH1R2 L ↦ z.1) ((DotH1R2.toH1R2 hL).symm_apply_apply (d2ToD1 v))
theorem DotH2R2.coeFn_derivH1_val {L : ℝ} (hL : 0 < L) (v : DotH2R2 L) :
    ((DotH2R2.derivH1 hL v).val : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 L)] v.iterDeriv 1 :=
  EventuallyEq.of_eq <| congrArg (fun z : ℝ →ₘ[volume.restrict (Ioo 0 L)] ℂ ↦ (z : ℝ → ℂ))
    (DotH2R2.derivH1_val_eq hL v)
@[simp] theorem DotH2R2.derivH1_deriv {L : ℝ} (hL : 0 < L) (v : DotH2R2 L) :
    (DotH2R2.derivH1 hL v).deriv = EdgeDotHm.topDerivLM (edgeR2 L) 2 v := Lp.ext <|
  weakLineDerivOn_unique (DotH1R2.toH1R2_deriv hL (d2ToD1 v) ▸ (d2ToD1 v).hasWeakLineDerivOn)
    ((v.hasWeakLineDerivOn_iterDeriv 1).congr_ae_deriv (EdgeDotHm.coeFn_topDerivLM v).symm)
private theorem ibp_Ioo {Ω : Opens ℝ} {T : ℝ} (hT : 0 < T) (hs : Ioo 0 T ⊆ Ω) {u v : EdgeHm Ω 1}
    {uc vc : ℝ → ℂ} (huc : ContinuousOn uc (Icc 0 T)) (hvc : ContinuousOn vc (Icc 0 T))
    (haeu : (u.val : ℝ → ℂ) =ᵐ[μR (Ioo 0 T)] uc) (haev : (v.val : ℝ → ℂ) =ᵐ[μR (Ioo 0 T)] vc) :
    (∫ t in (0 : ℝ)..T, ⟪u.deriv t, v.val t⟫_ℂ) + (∫ t in (0 : ℝ)..T, ⟪u.val t, v.deriv t⟫_ℂ) =
      starRingEnd ℂ (uc T) * vc T - starRingEnd ℂ (uc 0) * vc 0 := by
  let C := (Complex.conjCLE : ℂ →L[ℝ] ℂ); have hCuc := C.continuous.comp_continuousOn huc
  have wd {w : EdgeHm Ω 1} {wc} (hw : (w.val : ℝ → ℂ) =ᵐ[μR (Ioo 0 T)] wc) :=
    (w.hasWeakLineDerivOn.mono (Ω' := ⟨Ioo 0 T, isOpen_Ioo⟩) hs).congr_ae hw
  have hCu := (wd haeu).clm_comp C; have hv := wd haev
  have hi := (hCu.absolutelyContinuousOnInterval (C.integrable_comp (int_Ioo hs u.deriv))
    hCuc .rfl hT.le).integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
    (hv.absolutelyContinuousOnInterval (int_Ioo hs v.deriv) hvc .rfl hT.le)
    (hCu.ae_hasDerivAt (hCuc.mono Ioo_subset_Icc_self) .rfl hT.le)
    (hv.ae_hasDerivAt (hvc.mono Ioo_subset_Icc_self) .rfl hT.le)
  have ic {a a' b b' : ℝ → ℂ} (ha : a =ᵐ[μR (Ioo 0 T)] a') (hb : b =ᵐ[μR (Ioo 0 T)] b') :
      ∫ t in Ioo 0 T, ⟪a t, b t⟫_ℂ = ∫ t in Ioo 0 T, C (a' t) * b' t := integral_congr_ae
    ((ha.and hb).mono fun _ ⟨h1, h2⟩ ↦ by simp [C, RCLike.inner_apply, h1, h2, mul_comm])
  simp_rw [integral_of_le hT.le, integral_Ioc_eq_integral_Ioo] at hi ⊢
  rw [ic .rfl haev, ic haeu .rfl, add_comm]; exact eq_sub_iff_add_eq.1 hi
/-- Integration by parts on $H^1(R_2)$ for $L > 0$. -/ theorem ibp_H1R2 {L : ℝ} (hL : 0 < L)
    (u v : H1R2 L) : ⟪u.deriv, v.val⟫_ℂ + ⟪u.val, v.deriv⟫_ℂ =
    starRingEnd ℂ u.traceL * v.traceL - starRingEnd ℂ u.traceZero * v.traceZero := by
  have hi (f g : L2E (edgeR2 L)) : ⟪f, g⟫_ℂ = ∫ t in (0 : ℝ)..L, ⟪f t, g t⟫_ℂ := by
    rw [L2.inner_def, integral_of_le hL.le, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_set (by simp [coe_edgeR2])
  rw [hi, hi]; exact ibp_Ioo hL Subset.rfl (u.continuousOn_contRep hL) (v.continuousOn_contRep hL)
    (u.ae_eq_contRep hL) (v.ae_eq_contRep hL)
/-- Integration by parts on $H^1(R_1)$, using decay at $+\infty$. -/
theorem ibp_H1R1 (u v : H1R1) :
    ⟪u.deriv, v.val⟫_ℂ + ⟪u.val, v.deriv⟫_ℂ = -starRingEnd ℂ u.traceZero * v.traceZero :=
  have ht (f g : L2R1) : Tendsto (fun T : ℝ ↦ ∫ t in 0..T, ⟪f t, g t⟫_ℂ) atTop (nhds ⟪f, g⟫_ℂ) :=
    (L2.inner_def (𝕜 := ℂ) (f := f) (g := g)) ▸
      intervalIntegral_tendsto_integral_Ioi 0 (L2.integrable_inner f g) tendsto_id
  tendsto_nhds_unique ((ht u.deriv v.val).add (ht u.val v.deriv))
    ((by simpa [neg_mul] using (u.tendsto_conj_mul_contRep_atTop v).sub tendsto_const_nhds :
      Tendsto (fun T : ℝ ↦ starRingEnd ℂ (u.contRep T) * v.contRep T -
        starRingEnd ℂ u.traceZero * v.traceZero) atTop _).congr' <|
      (eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦ (ibp_Ioo hT Ioo_subset_Ioi_self
        (u.continuousOn_contRep.mono Icc_subset_Ici_self) (v.continuousOn_contRep.mono
        Icc_subset_Ici_self) (ae_sub Ioo_subset_Ioi_self u.ae_eq_contRep)
        (ae_sub Ioo_subset_Ioi_self v.ae_eq_contRep)).symm)
end Papers.arxiv_2404_18295
