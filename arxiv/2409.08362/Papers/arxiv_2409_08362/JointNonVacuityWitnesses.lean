module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgios Grekas, Charalambos G. Makridakis,
   "Deep Ritz-Finite Element methods: Neural Network Methods trained with Finite Elements",
   arXiv:2409.08362 (v1), https://arxiv.org/abs/2409.08362, DOI:
   https://doi.org/10.1016/j.cma.2025.117798. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_08362.GammaConvergence
public import Papers.arxiv_2409_08362.UnitIntervalEndToEnd

import PaperLib.NumericalAnalysis.FiniteElement.BrambleHilbert
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Concrete 1D Case 1 Joint Non-Vacuity Witness (H² → H¹ Interpolation and Smooth Trial Space)

Concrete 1D joint non-vacuity witness on `unitIntervalOpen = (0, 1)` from Section 2.2 of
`DeepRitz_FE.tex` (`arXiv:2409.08362v1`):

- `norm_firstOrder_sub_interpW1p_unitIntervalFull_le`: explicit `H^2(0, 1) \to H^1(0, 1)` finite
  element interpolation bound (`C_FE = 2`) for `unitIntervalFullLagrangeFE N`.
- `unitIntervalCInf`, `mem_unitIntervalCInf_iff`, `hasCoherentH2NNTestApprox_unitIntervalCInf`,
  `exists_isFEDeepRitzMinimizer_unitIntervalCInf`, and
  `theorem_convergence_of_discrete_minimizers_case1_unitIntervalWitness`: parameter-free 1D
  joint non-vacuity witness for Theorem 2.1 (`\label{Thrm:Gamma_funct}`) Case 1 (`V_\ell \subset
  H^2`).

## Main declarations

- `norm_firstOrder_sub_interpW1p_unitIntervalFull_le`
- `unitIntervalCInf`, `mem_unitIntervalCInf_iff`
- `hasCoherentH2NNTestApprox_unitIntervalCInf`
- `exists_isFEDeepRitzMinimizer_unitIntervalCInf`
- `theorem_convergence_of_discrete_minimizers_case1_unitIntervalWitness`

## Source correspondence

- Theorem 2.1 (`\label{Thrm:Gamma_funct}`, Case 1 `V_\ell \subset H^2`) in Section 2.2 of
  `DeepRitz_FE.tex`.
-/

public section

namespace Papers.arxiv_2409_08362

open MeasureTheory Set Filter TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Matrix NNReal Polynomial
open scoped Topology

private abbrev Vec1 := EuclideanSpace ℝ (Fin 1)

private noncomputable def euclid1EquivReal'' : Vec1 ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private lemma measurePreserving_euclid1EquivReal'' :
    MeasurePreserving euclid1EquivReal'' (volume : Measure Vec1) volume :=
  (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))

private noncomputable def iota1CLM'' : ℝ →L[ℝ] Vec1 :=
  ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (WithLp.toLp 2 fun _ ↦ (1 : ℝ))

private lemma iota1CLM''_apply (t : ℝ) : iota1CLM'' t = WithLp.toLp 2 (fun _ : Fin 1 ↦ t) := by
  ext i; rw [Subsingleton.elim i 0]; simp [iota1CLM'']

private def coord0CLM'' : Vec1 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0

private lemma norm_toLp_fin1'' (c : ℝ) :
    ‖(WithLp.toLp 2 (fun _ : Fin 1 ↦ c) : Vec1)‖ = |c| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]; simp [Real.sqrt_sq_eq_abs]

private lemma sum_Icc_one_eq_sum_range'' {α : Type*} [AddCommMonoid α] (N : ℕ) (f : ℕ → α) :
    ∑ j ∈ Finset.Icc 1 N, f j = ∑ k ∈ Finset.range N, f (k + 1) := by
  induction N with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ih]

private lemma integrableOn_Ioo_comp_iota {f : Vec1 → ℝ}
    (hf : IntegrableOn f (unitIntervalOpen : Set Vec1) volume) :
    IntegrableOn (fun t ↦ f (iota1CLM'' t)) (Ioo (0 : ℝ) 1) volume := by
  have hmpInv := measurePreserving_euclid1EquivReal''.symm
  have hresEq := hmpInv.restrict_preimage_emb euclid1EquivReal''.symm.measurableEmbedding
    (unitIntervalOpen : Set Vec1)
  have hpre : euclid1EquivReal''.symm ⁻¹' (unitIntervalOpen : Set Vec1) = Ioo (0 : ℝ) 1 := by
    ext t; rfl
  rw [hpre] at hresEq
  have hint := (hresEq.integrable_comp_emb euclid1EquivReal''.symm.measurableEmbedding).mpr hf
  exact IntegrableOn.congr_fun hint (fun t _ ↦ by
    change f (WithLp.toLp 2 fun _ ↦ t) = f (iota1CLM'' t); rw [iota1CLM''_apply])
    measurableSet_Ioo

private lemma hasWeakLineDerivOn_pullback_1d {uVec dVec : Vec1 → ℝ}
    (huInt : IntegrableOn uVec (unitIntervalOpen : Set Vec1) volume)
    (hdInt : IntegrableOn dVec (unitIntervalOpen : Set Vec1) volume)
    (hw : TauCeti.HasWeakLineDerivOn volume unitIntervalOpen uVec dVec
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) :
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩
      (fun t ↦ uVec (iota1CLM'' t)) (fun t ↦ dVec (iota1CLM'' t)) 1 := by
  let ι : ℝ → Vec1 := iota1CLM''
  have hι_apply : ∀ t : ℝ, ι t = WithLp.toLp 2 (fun _ : Fin 1 ↦ t) := iota1CLM''_apply
  let π : Vec1 → ℝ := fun x ↦ x 0
  let e₀ : Vec1 := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  let πCLM : Vec1 →L[ℝ] ℝ := coord0CLM''
  have hι_cont : Continuous ι := iota1CLM''.continuous
  have hπ_cont : Continuous π := coord0CLM''.continuous
  refine (TauCeti.hasWeakLineDerivOn_iff (integrableOn_Ioo_comp_iota huInt).locallyIntegrableOn
    (integrableOn_Ioo_comp_iota hdInt).locallyIntegrableOn).mpr fun φ hφC hφSupp hφSub ↦ ?_
  let ψ : Vec1 → ℝ := fun x ↦ φ (π x)
  have hψC : ContDiff ℝ ∞ ψ := hφC.comp πCLM.contDiff
  have hsupp_pre : tsupport ψ ⊆ π ⁻¹' tsupport φ := fun x hx ↦ by
    by_contra hnot
    have hnhds : π ⁻¹' (tsupport φ)ᶜ ∈ 𝓝 x :=
      hπ_cont.continuousAt.preimage_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds hnot)
    exact (notMem_tsupport_iff_eventuallyEq.mpr
      (Filter.eventually_of_mem hnhds fun y hy ↦ image_eq_zero_of_notMem_tsupport hy)) hx
  have hψSub : tsupport ψ ⊆ (unitIntervalOpen : Set Vec1) := hsupp_pre.trans fun _ hx ↦ hφSub hx
  have hψComp : HasCompactSupport ψ := by
    let eHomeo : Vec1 ≃ₜ ℝ :=
      { toFun := π
        invFun := ι
        left_inv := fun x ↦ by ext i; rw [Subsingleton.elim i 0, hι_apply]
        right_inv := fun t ↦ by dsimp only [π]; rw [hι_apply]
        continuous_toFun := hπ_cont
        continuous_invFun := hι_cont }
    have hpreEq : π ⁻¹' tsupport φ = eHomeo.symm '' tsupport φ := by
      ext x; constructor
      · intro hx
        exact ⟨x 0, hx, by ext i; change (ι (x 0)) i = x i; rw [Subsingleton.elim i 0, hι_apply]⟩
      · rintro ⟨t, ht, rfl⟩
        change π (ι t) ∈ tsupport φ; dsimp only [π]; rwa [hι_apply]
    exact HasCompactSupport.of_support_subset_isCompact
      (hφSupp.isCompact.image eHomeo.symm.continuous)
      ((subset_tsupport ψ).trans (hsupp_pre.trans_eq hpreEq))
  have hw_id := ((TauCeti.hasWeakLineDerivOn_iff hw.locallyIntegrableOn
    hw.locallyIntegrableOn_deriv).mp hw) ψ hψC hψComp hψSub
  have hLderiv : ∀ x : Vec1, lineDeriv ℝ ψ x e₀ = lineDeriv ℝ φ (π x) 1 := fun x ↦ by
    have h1 := (hφC.differentiable (by simp) (π x)).hasFDerivAt
    have h2 : HasFDerivAt ψ ((fderiv ℝ φ (π x)).comp πCLM) x := h1.comp x πCLM.hasFDerivAt
    rw [(hψC.differentiable (by simp) x).lineDeriv_eq_fderiv,
      (hφC.differentiable (by simp) (π x)).lineDeriv_eq_fderiv, h2.fderiv]
    change fderiv ℝ φ (π x) (πCLM e₀) = fderiv ℝ φ (π x) 1
    simp [πCLM, coord0CLM'', e₀, EuclideanSpace.single]
  have hpreO : euclid1EquivReal'' ⁻¹' Ioo (0 : ℝ) 1 = (unitIntervalOpen : Set Vec1) := rfl
  have hL_eq : (∫ t, lineDeriv ℝ φ t 1 • uVec (ι t)) =
      ∫ x, lineDeriv ℝ ψ x e₀ • uVec x := by
    have hL1 : (∫ t, lineDeriv ℝ φ t 1 • uVec (ι t)) =
        ∫ t in Ioo (0 : ℝ) 1, lineDeriv ℝ φ t 1 • uVec (ι t) :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
        have hφ0 : φ =ᶠ[𝓝 t] 0 := notMem_tsupport_iff_eventuallyEq.mp fun hm ↦ ht (hφSub hm)
        rw [(hφC.differentiable (by simp) t).lineDeriv_eq_fderiv, hφ0.fderiv_eq,
          show (0 : ℝ → ℝ) = fun _ ↦ (0 : ℝ) from rfl,
          (hasFDerivAt_const (0 : ℝ) t).fderiv, zero_apply, zero_smul]).symm
    have hL2 : (∫ t in Ioo (0 : ℝ) 1, lineDeriv ℝ φ t 1 • uVec (ι t)) =
        ∫ x in (unitIntervalOpen : Set Vec1), lineDeriv ℝ ψ x e₀ • uVec x := by
      rw [← measurePreserving_euclid1EquivReal''.setIntegral_preimage_emb
        euclid1EquivReal''.measurableEmbedding (fun t ↦ lineDeriv ℝ φ t 1 • uVec (ι t)) (Ioo 0 1),
        hpreO]
      refine setIntegral_congr_ae unitIntervalOpen.isOpen.measurableSet
        (Filter.Eventually.of_forall fun x _ ↦ ?_)
      change lineDeriv ℝ φ (x 0) 1 • uVec (ι (x 0)) = lineDeriv ℝ ψ x e₀ • uVec x
      rw [hLderiv x, show ι (x 0) = x by ext i; rw [Subsingleton.elim i 0, hι_apply]]
    have hL3 : (∫ x in (unitIntervalOpen : Set Vec1), lineDeriv ℝ ψ x e₀ • uVec x) =
        ∫ x, lineDeriv ℝ ψ x e₀ • uVec x :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        have hψ0 : ψ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp fun hm ↦ hx (hψSub hm)
        rw [(hψC.differentiable (by simp) x).lineDeriv_eq_fderiv, hψ0.fderiv_eq,
          show (0 : Vec1 → ℝ) = fun _ ↦ (0 : ℝ) from rfl,
          (hasFDerivAt_const (0 : ℝ) x).fderiv, zero_apply, zero_smul]
    exact hL1.trans (hL2.trans hL3)
  have hR_eq : -(∫ t, φ t • dVec (ι t)) = -∫ x, ψ x • dVec x := by
    congr 1
    have hR1 : (∫ t, φ t • dVec (ι t)) = ∫ t in Ioo (0 : ℝ) 1, φ t • dVec (ι t) :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
        rw [image_eq_zero_of_notMem_tsupport fun hm ↦ ht (hφSub hm), zero_smul]).symm
    have hR2 : (∫ t in Ioo (0 : ℝ) 1, φ t • dVec (ι t)) =
        ∫ x in (unitIntervalOpen : Set Vec1), ψ x • dVec x := by
      rw [← measurePreserving_euclid1EquivReal''.setIntegral_preimage_emb
        euclid1EquivReal''.measurableEmbedding (fun t ↦ φ t • dVec (ι t)) (Ioo 0 1), hpreO]
      refine setIntegral_congr_ae unitIntervalOpen.isOpen.measurableSet
        (Filter.Eventually.of_forall fun x _ ↦ ?_)
      change φ (x 0) • dVec (ι (x 0)) = ψ x • dVec x
      rw [show ι (x 0) = x by ext i; rw [Subsingleton.elim i 0, hι_apply]]
    have hR3 : (∫ x in (unitIntervalOpen : Set Vec1), ψ x • dVec x) = ∫ x, ψ x • dVec x :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hψSub hm), zero_smul]
    exact hR1.trans (hR2.trans hR3)
  exact hL_eq.trans (hw_id.trans hR_eq.symm)

/-! ### 1. H² → H¹ 1D Finite Element Interpolation Bound (`C_FE = 2`) -/

section Case1Interpolation

private lemma interp_unitIntervalFullLagrangeFE_eq_endpointLinearInterp (N : ℕ) (g : Vec1 → ℝ)
    {j : ℕ} (hj1 : 1 ≤ j) (hjN : j ≤ N + 1) {t : ℝ}
    (ht : t ∈ Icc (Real.uniformMeshNode 0 1 (N + 1) (j - 1))
      (Real.uniformMeshNode 0 1 (N + 1) j)) :
    (unitIntervalFullLagrangeFE N).interp g (iota1CLM'' t) =
      Real.endpointLinearInterp (Real.uniformMeshNode 0 1 (N + 1) (j - 1))
        (Real.uniformMeshNode 0 1 (N + 1) j) (fun s ↦ g (iota1CLM'' s)) t := by
  let xL := Real.uniformMeshNode 0 1 (N + 1) (j - 1)
  let xR := Real.uniformMeshNode 0 1 (N + 1) j
  let h := Real.uniformMeshStep 0 1 (N + 1)
  have hh_pos : 0 < h := Real.uniformMeshStep_pos zero_lt_one (Nat.succ_pos N)
  have hdiff : xR - xL = h := Real.uniformMeshNode_sub_pred 0 1 (N + 1) hj1
  let kL : Fin (N + 2) := ⟨j - 1, by omega⟩
  let kR : Fin (N + 2) := ⟨j, by omega⟩
  have hkNe : kL ≠ kR := fun heq ↦ by
    have hv := congrArg Fin.val heq; dsimp only [kL, kR] at hv; omega
  have hι0 : ∀ s : ℝ, (iota1CLM'' s) 0 = s := fun s ↦ by rw [iota1CLM''_apply]
  have hdof : ∀ k : Fin (N + 2),
      (unitIntervalFullLagrangeFE N).dofNode k =
        iota1CLM'' (Real.uniformMeshNode 0 1 (N + 1) k.1) :=
    fun k ↦ by rw [unitIntervalFullLagrangeFE_dofNode, iota1CLM''_apply]
  rw [LagrangeFESpace.interp_def]
  have hOut : ∀ k : Fin (N + 2), k ∉ ({kL, kR} : Finset (Fin (N + 2))) →
      g ((unitIntervalFullLagrangeFE N).dofNode k) *
        (unitIntervalFullLagrangeFE N).basis k (iota1CLM'' t) = 0 := fun k hk ↦ by
    rw [unitIntervalFullLagrangeFE_basis, hι0]
    have h1 : k.1 ≠ j - 1 := fun heq ↦ hk (by simp [show k = kL from Fin.ext heq])
    have h2 : k.1 ≠ j := fun heq ↦ hk (by simp [show k = kR from Fin.ext heq])
    have hcases : k.1 + 1 ≤ j - 1 ∨ j ≤ k.1 - 1 := by omega
    rcases hcases with hleft | hright
    · rw [Real.hatBasisFun_eq_zero_of_succ_le zero_lt_one (Nat.succ_pos N) k.1
        ((Real.uniformMeshNode_mono zero_le_one (N + 1) hleft).trans ht.1), mul_zero]
    · rw [Real.hatBasisFun_eq_zero_of_le_pred zero_lt_one (Nat.succ_pos N) (by omega)
        (ht.2.trans (Real.uniformMeshNode_mono zero_le_one (N + 1) hright)), mul_zero]
  rw [← Finset.sum_subset (Finset.subset_univ ({kL, kR} : Finset (Fin (N + 2))))
    (fun k _ hnk ↦ hOut k hnk), Finset.sum_pair hkNe]
  have hbL : (unitIntervalFullLagrangeFE N).basis kL (iota1CLM'' t) = 1 - (t - xL) / h := by
    rw [unitIntervalFullLagrangeFE_basis, hι0, Real.hatBasisFun_def,
      abs_of_nonneg (sub_nonneg.mpr ht.1), max_eq_right]
    rw [sub_nonneg, div_le_one hh_pos]; linarith [ht.2, hdiff]
  have hbR : (unitIntervalFullLagrangeFE N).basis kR (iota1CLM'' t) = (t - xL) / h := by
    rw [unitIntervalFullLagrangeFE_basis, hι0, Real.hatBasisFun_def, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr ht.2), max_eq_right]
    · dsimp only [xL, xR, h] at hh_pos hdiff ⊢
      field_simp [hh_pos.ne']; linarith [hdiff]
    · rw [sub_nonneg, div_le_one hh_pos]; linarith [ht.1, hdiff]
  rw [hdof kL, hdof kR, hbL, hbR, Real.endpointLinearInterp_def, hdiff]
  field_simp [hh_pos.ne']; ring

/-- General `H^2(0, 1) \to H^1(0, 1)` finite element interpolation bound (`C_FE = 2`) for
`unitIntervalFullLagrangeFE N` and any continuous Sobolev representative `(g, u2)`. -/
theorem norm_firstOrder_sub_interpW1p_unitIntervalFull_le (N : ℕ)
    {g : EuclideanSpace ℝ (Fin 1) → ℝ} {u2 : TauCeti.Wkp volume unitIntervalOpen 2 2}
    (hRep : HasSobolevRep unitIntervalOpen 2 2 g u2) :
    ‖TauCeti.Wkp.firstOrder 1 u2 -
        (unitIntervalFullLagrangeFE N).interpW1p isBounded_unitIntervalOpen
          (hasLipschitzBasisOn_unitIntervalFullLagrangeFE N) g‖ ≤
      2 * (1 / ((N : ℝ) + 1)) * wkpSeminorm 1 u2 := by
  rw [hasSobolevRep_iff] at hRep
  let h : ℝ := 1 / ((N : ℝ) + 1)
  have hh_pos : 0 < h := by positivity
  have hh_step : Real.uniformMeshStep 0 1 (N + 1) = h := by
    rw [Real.uniformMeshStep_def]; simp [h]
  have hh_le_one : h ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  let u1 : TauCeti.W1p volume unitIntervalOpen 2 := TauCeti.Wkp.firstOrder 1 u2
  have hu1_val : (TauCeti.W1p.value u1 : Vec1 → ℝ) =ᵐ[volume.restrict unitIntervalOpen] g := by
    dsimp only [u1]
    rw [TauCeti.Wkp.firstOrder_one u2, TauCeti.Wkp.value_lowerOrder_one u2]
    exact hRep.2
  let ι : ℝ → Vec1 := iota1CLM''
  have hι_apply : ∀ t : ℝ, ι t = WithLp.toLp 2 (fun _ : Fin 1 ↦ t) := iota1CLM''_apply
  let e₀ : Vec1 := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have he₀_eq : e₀ = ι 1 := by ext i; rw [Subsingleton.elim i 0, hι_apply]; simp [e₀]
  let g1d : ℝ → ℝ := fun t ↦ g (ι t)
  let vVec : Vec1 → ℝ := fun x ↦ (TauCeti.W1p.gradient u1 x) 0
  let v1d : ℝ → ℝ := fun t ↦ vVec (ι t)
  let hVec : Vec1 → ℝ := fun x ↦ ((TauCeti.Wkp.iteratedGradient 1 u2 x) e₀) 0
  let h1d : ℝ → ℝ := fun t ↦ hVec (ι t)
  have hι_cont : Continuous ι := iota1CLM''.continuous
  have hg1d_cont : ContinuousOn g1d (Icc (0 : ℝ) 1) :=
    hRep.1.comp hι_cont.continuousOn fun t ht ↦ by
      rw [closure_unitIntervalOpen]; change (ι t) 0 ∈ Icc (0 : ℝ) 1; rwa [hι_apply]
  have hfin : IsFiniteMeasure (volume.restrict (unitIntervalOpen : Set Vec1)) :=
    ⟨by rw [Measure.restrict_apply_univ, volume_unitIntervalOpen]; exact ENNReal.one_lt_top⟩
  have hgInt : IntegrableOn g (unitIntervalOpen : Set Vec1) volume :=
    memLp_one_iff_integrable.mp <| ContinuousOn.memLp_restrict_of_subset_isCompact hRep.1
      isBounded_unitIntervalOpen.isCompact_closure unitIntervalOpen.isOpen.measurableSet
      subset_closure 1
  have hvMem2 : MemLp vVec 2 (volume.restrict (unitIntervalOpen : Set Vec1)) := by
    have hmem := Lp.memLp (TauCeti.W1p.gradient u1)
    exact hmem.norm.mono' (coord0CLM''.continuous.measurable.comp_aemeasurable
      hmem.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by
        simpa [vVec] using PiLp.norm_apply_le (TauCeti.W1p.gradient u1 x) (0 : Fin 1))
  have hvInt : IntegrableOn vVec (unitIntervalOpen : Set Vec1) volume :=
    memLp_one_iff_integrable.mp (hvMem2.mono_exponent (by norm_num))
  let L_eval : TauCeti.IteratedGradient Vec1 1 →L[ℝ] ℝ :=
    coord0CLM''.comp (ContinuousLinearMap.apply ℝ Vec1 e₀)
  have hL_eval_norm : ∀ A : TauCeti.IteratedGradient Vec1 1, ‖L_eval A‖ ≤ ‖A‖ := fun A ↦ by
    change |(A e₀) 0| ≤ ‖A‖
    have he1 : ‖e₀‖ = 1 := by rw [he₀_eq, hι_apply, norm_toLp_fin1'', abs_one]
    exact ((PiLp.norm_apply_le (A e₀) (0 : Fin 1)).trans
      (ContinuousLinearMap.le_opNorm A e₀)).trans_eq (by rw [he1, mul_one])
  have hhMem2 : MemLp hVec 2 (volume.restrict (unitIntervalOpen : Set Vec1)) := by
    have hmem := Lp.memLp (TauCeti.Wkp.iteratedGradient 1 u2)
    have hmeas : AEStronglyMeasurable hVec (volume.restrict (unitIntervalOpen : Set Vec1)) :=
      (L_eval.continuous.measurable.comp_aemeasurable
        hmem.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    exact hmem.norm.mono' hmeas (Filter.Eventually.of_forall fun x ↦ hL_eval_norm _)
  have hhInt : IntegrableOn hVec (unitIntervalOpen : Set Vec1) volume :=
    memLp_one_iff_integrable.mp (hhMem2.mono_exponent (by norm_num))
  have hw1 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ g1d v1d 1 :=
    hasWeakLineDerivOn_pullback_1d hgInt hvInt <| by
      refine (((TauCeti.W1p.hasWeakFDerivOn u1).congr_ae hu1_val).hasWeakLineDerivOn
        e₀).congr_ae_deriv (Filter.Eventually.of_forall fun x ↦ ?_)
      change ⟪TauCeti.W1p.gradient u1 x, e₀⟫_ℝ = vVec x
      rw [EuclideanSpace.inner_single_right]; simp [vVec]
  have hw2 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ v1d h1d 1 :=
    hasWeakLineDerivOn_pullback_1d hvInt hhInt <| by
      have heqU : (fun x ↦ coord0CLM'' (TauCeti.Wkp.iteratedGradient 0
          (TauCeti.Wkp.lowerOrder 1 u2) x)) = vVec := by
        ext x; rw [TauCeti.Wkp.iteratedGradient_zero, ← TauCeti.Wkp.firstOrder_one u2]; rfl
      refine ((((TauCeti.Wkp.hasWeakFDerivOn_iteratedGradient (0 : ℕ) u2).clm_comp
        coord0CLM'').congr_ae (Filter.Eventually.of_forall fun x ↦ by
          dsimp only; rw [← heqU])).hasWeakLineDerivOn e₀).congr_ae_deriv
        (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hv1d_int : IntegrableOn v1d (Ioo (0 : ℝ) 1) volume := integrableOn_Ioo_comp_iota hvInt
  have hh1d_int : IntegrableOn h1d (Ioo (0 : ℝ) 1) volume := integrableOn_Ioo_comp_iota hhInt
  have hh1d_mem2 : MemLp h1d 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
    have hmpInv := measurePreserving_euclid1EquivReal''.symm
    have hresEq := hmpInv.restrict_preimage_emb euclid1EquivReal''.symm.measurableEmbedding
      (unitIntervalOpen : Set Vec1)
    have hpre : euclid1EquivReal''.symm ⁻¹' (unitIntervalOpen : Set Vec1) = Ioo (0 : ℝ) 1 := by
      ext t; rfl
    rw [hpre] at hresEq
    have hm := hhMem2.comp_measurePreserving hresEq
    exact hm.ae_eq (Filter.Eventually.of_forall fun t ↦ by
      change hVec (WithLp.toLp 2 fun _ ↦ t) = h1d t; dsimp only [h1d]; rw [hι_apply])
  have hh1d_sq_le : ∫ t in (0 : ℝ)..1, (h1d t) ^ 2 ≤ (wkpSeminorm 1 u2) ^ 2 := by
    rw [wkpSeminorm_def, ← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq
        (TauCeti.Wkp.iteratedGradient 1 u2),
      ← setIntegral_unitIntervalOpen_eq_intervalIntegral (fun t ↦ (h1d t) ^ 2)]
    refine integral_mono_ae ?_ (Lp.memLp (TauCeti.Wkp.iteratedGradient 1 u2)).integrable_norm_pow'
      (Filter.Eventually.of_forall fun x ↦ ?_)
    · have hm : MemLp (fun x : Vec1 ↦ h1d (x 0)) 2
          (volume.restrict (unitIntervalOpen : Set Vec1)) := by
        refine hhMem2.ae_eq (Filter.Eventually.of_forall fun x ↦ ?_)
        change hVec x = hVec (ι (x 0))
        rw [show ι (x 0) = x by ext i; rw [Subsingleton.elim i 0, hι_apply]]
      exact hm.integrable_sq
    · dsimp only; rw [← sq_abs (h1d (x 0))]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      change ‖hVec (ι (x 0))‖ ≤ ‖TauCeti.Wkp.iteratedGradient 1 u2 x‖
      rw [show ι (x 0) = x by ext i; rw [Subsingleton.elim i 0, hι_apply]]
      exact hL_eval_norm _
  obtain ⟨v', hv'_cont, hv'_ae⟩ := hw2.exists_continuousOn_ae_eq hh1d_int
  have hv_int_eq : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ∫ r in s..t, v1d r = ∫ r in s..t, v' r := fun s hs t ht ↦ by
    wlog hst : s ≤ t generalizing s t
    · have h1 := this t ht s hs (le_of_not_ge hst)
      calc ∫ r in s..t, v1d r = -∫ r in t..s, v1d r := intervalIntegral.integral_symm t s
        _ = -∫ r in t..s, v' r := by rw [h1]
        _ = ∫ r in s..t, v' r := (intervalIntegral.integral_symm t s).symm
    rw [intervalIntegral.integral_of_le hst, intervalIntegral.integral_of_le hst,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_ae measurableSet_Ioo ((ae_restrict_iff' measurableSet_Ioo).mp
      (ae_mono (Measure.restrict_mono (show Ioo s t ⊆ Ioo 0 1 from fun _ hr ↦
        ⟨hs.1.trans_lt hr.1, hr.2.trans_le ht.2⟩) le_rfl) hv'_ae))
  let gProto : ℝ → ℝ := fun t ↦ g1d 0 + ∫ r in (0 : ℝ)..t, v' r
  have hgProto_eq : ∀ t ∈ Icc (0 : ℝ) 1, gProto t = g1d t := fun t ht ↦ by
    dsimp only [gProto]
    rw [← hv_int_eq 0 (left_mem_Icc.mpr zero_le_one) t ht,
      hw1.integral_eq_sub hv1d_int hg1d_cont Filter.EventuallyEq.rfl
        (left_mem_Icc.mpr zero_le_one) ht]
    ring
  have hg1d_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt g1d (v' t) t := fun t ht ↦ by
    have hint : IntervalIntegrable v' volume 0 t :=
      (hv'_cont.mono (uIcc_subset_Icc (left_mem_Icc.mpr zero_le_one)
        (Ioo_subset_Icc_self ht))).intervalIntegrable
    have hsm : StronglyMeasurableAtFilter v' (𝓝 t) volume :=
      ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo
        (fun r hr ↦ hv'_cont.continuousAt (Icc_mem_nhds hr.1 hr.2)) t ht
    have hp := intervalIntegral.integral_hasDerivAt_right hint hsm
      (hv'_cont.continuousAt (Icc_mem_nhds ht.1 ht.2))
    refine ((hp.const_add (g1d 0)).congr_of_eventuallyEq ?_)
    exact Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦
      (hgProto_eq s (Ioo_subset_Icc_self hs)).symm
  obtain ⟨M_v0, hM_v0⟩ := isCompact_Icc.exists_bound_of_continuousOn hv'_cont
  let M_v : ℝ≥0 := Real.toNNReal (max M_v0 0)
  have hg1d_lip : LipschitzOnWith M_v g1d (Icc (0 : ℝ) 1) := by
    have hIoo : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Ioo (0 : ℝ) 1, |g1d x - g1d y| ≤ (M_v : ℝ) * |x - y| :=
      fun x hx y hy ↦ by
        simpa only [Real.norm_eq_abs, Real.dist_eq] using Convex.norm_image_sub_le_of_norm_deriv_le
          (fun t ht ↦ (hg1d_deriv t ht).differentiableAt)
          (fun t ht ↦ by
            rw [(hg1d_deriv t ht).deriv, Real.coe_toNNReal _ (le_max_right _ _)]
            exact (hM_v0 t (Ioo_subset_Icc_self ht)).trans (le_max_left _ _))
          (convex_Ioo 0 1) hy hx
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    wlog hxy : x ≤ y generalizing x y
    · rw [dist_comm, dist_comm x y]; exact this y hy x hx (le_of_not_ge hxy)
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · simp
    let xSeq : ℕ → ℝ := fun k ↦ x + (y - x) / ((k : ℝ) + 3)
    let ySeq : ℕ → ℝ := fun k ↦ y - (y - x) / ((k : ℝ) + 3)
    have hmem : ∀ k : ℕ, xSeq k ∈ Ioo (0 : ℝ) 1 ∧ ySeq k ∈ Ioo (0 : ℝ) 1 := fun k ↦ by
      have hk3 : (3 : ℝ) ≤ (k : ℝ) + 3 := by linarith
      have hdpos : 0 < (y - x) / ((k : ℝ) + 3) := div_pos (sub_pos.mpr hlt) (by positivity)
      have hdlt : (y - x) / ((k : ℝ) + 3) ≤ (y - x) / 3 :=
        div_le_div_of_nonneg_left (sub_pos.mpr hlt).le (by norm_num) hk3
      exact ⟨⟨by linarith [hx.1], by linarith [hy.2]⟩, ⟨by linarith [hx.1], by linarith [hy.2]⟩⟩
    have hxTend : Tendsto xSeq atTop (𝓝 x) := by
      simpa using tendsto_const_nhds.add
        ((tendsto_const_nhds (x := y - x)).div_atTop (tendsto_natCast_atTop_atTop.atTop_add
          tendsto_const_nhds))
    have hyTend : Tendsto ySeq atTop (𝓝 y) := by
      simpa using tendsto_const_nhds.sub
        ((tendsto_const_nhds (x := y - x)).div_atTop (tendsto_natCast_atTop_atTop.atTop_add
          tendsto_const_nhds))
    have hxW : Tendsto xSeq atTop (𝓝[Icc (0 : ℝ) 1] x) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hxTend
        (Filter.Eventually.of_forall fun k ↦ Ioo_subset_Icc_self (hmem k).1)
    have hyW : Tendsto ySeq atTop (𝓝[Icc (0 : ℝ) 1] y) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hyTend
        (Filter.Eventually.of_forall fun k ↦ Ioo_subset_Icc_self (hmem k).2)
    have hL : Tendsto (fun k ↦ |g1d (xSeq k) - g1d (ySeq k)|) atTop (𝓝 |g1d x - g1d y|) :=
      ((hg1d_cont x hx).tendsto.comp hxW).sub ((hg1d_cont y hy).tendsto.comp hyW) |>.abs
    have hR : Tendsto (fun k ↦ (M_v : ℝ) * |xSeq k - ySeq k|) atTop (𝓝 ((M_v : ℝ) * |x - y|)) :=
      tendsto_const_nhds.mul (hxTend.sub hyTend).abs
    rw [Real.dist_eq, Real.dist_eq]
    exact le_of_tendsto_of_tendsto hL hR
      (Filter.Eventually.of_forall fun k ↦ hIoo _ (hmem k).1 _ (hmem k).2)
  let err1d : ℝ → ℝ := fun t ↦ g1d t - (unitIntervalFullLagrangeFE N).interp g (ι t)
  let errFun : Vec1 → ℝ := fun x ↦ err1d (x 0)
  have herrFun_eq : ∀ x : Vec1,
      errFun x = g x - (unitIntervalFullLagrangeFE N).interp g x := fun x ↦ by
    have hxEq : ι (x 0) = x := by ext i; rw [Subsingleton.elim i 0, hι_apply]
    dsimp only [errFun, err1d, g1d]; rw [hxEq]
  obtain ⟨K_interp, hK_interp⟩ :=
    (unitIntervalFullLagrangeFE N).lipschitzOnWith_interp
      (hasLipschitzBasisOn_unitIntervalFullLagrangeFE N) g
  let K_err : ℝ≥0 := M_v + K_interp
  have hLipErr : LipschitzOnWith K_err errFun (closure (unitIntervalOpen : Set Vec1)) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    rw [closure_unitIntervalOpen] at hx hy
    have h1 : |g1d (x 0) - g1d (y 0)| ≤ (M_v : ℝ) * |x 0 - y 0| := by
      simpa only [Real.dist_eq] using hg1d_lip.dist_le_mul (x 0) hx (y 0) hy
    have hdx : |x 0 - y 0| ≤ dist x y := by
      rw [dist_eq_norm]; simpa using PiLp.norm_apply_le (x - y) (0 : Fin 1)
    have h2 : |(unitIntervalFullLagrangeFE N).interp g x -
        (unitIntervalFullLagrangeFE N).interp g y| ≤ (K_interp : ℝ) * dist x y := by
      simpa only [Real.dist_eq] using
        hK_interp.dist_le_mul x (closure_unitIntervalOpen ▸ hx) y (closure_unitIntervalOpen ▸ hy)
    rw [herrFun_eq x, herrFun_eq y, Real.dist_eq]
    calc |(g x - (unitIntervalFullLagrangeFE N).interp g x) -
            (g y - (unitIntervalFullLagrangeFE N).interp g y)|
        = |(g1d (x 0) - g1d (y 0)) -
            ((unitIntervalFullLagrangeFE N).interp g x -
              (unitIntervalFullLagrangeFE N).interp g y)| := by
          have hx0 : ι (x 0) = x := by ext i; rw [Subsingleton.elim i 0, hι_apply]
          have hy0 : ι (y 0) = y := by ext i; rw [Subsingleton.elim i 0, hι_apply]
          dsimp only [g1d]; rw [hx0, hy0]; congr 1; ring
      _ ≤ |g1d (x 0) - g1d (y 0)| +
            |(unitIntervalFullLagrangeFE N).interp g x -
              (unitIntervalFullLagrangeFE N).interp g y| := abs_sub _ _
      _ ≤ (M_v : ℝ) * dist x y + (K_interp : ℝ) * dist x y :=
          add_le_add (h1.trans (mul_le_mul_of_nonneg_left hdx M_v.coe_nonneg)) h2
      _ = (K_err : ℝ) * dist x y := by push_cast [K_err]; ring
  have hLipErr1d : LipschitzOnWith K_err err1d (Ioo (0 : ℝ) 1) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro s hs t ht
    have hsC : ι s ∈ closure (unitIntervalOpen : Set Vec1) := by
      rw [closure_unitIntervalOpen]; change (ι s) 0 ∈ Icc 0 1; rw [hι_apply]
      exact Ioo_subset_Icc_self hs
    have htC : ι t ∈ closure (unitIntervalOpen : Set Vec1) := by
      rw [closure_unitIntervalOpen]; change (ι t) 0 ∈ Icc 0 1; rw [hι_apply]
      exact Ioo_subset_Icc_self ht
    have hd := (lipschitzOnWith_iff_dist_le_mul.mp hLipErr) (ι s) hsC (ι t) htC
    have hs0 : (ι s) 0 = s := by rw [hι_apply]
    have ht0 : (ι t) 0 = t := by rw [hι_apply]
    have hde : dist (ι s) (ι t) = |s - t| := by
      rw [dist_eq_norm, ← map_sub, iota1CLM''_apply, norm_toLp_fin1'']
    rwa [show errFun (ι s) = err1d s by dsimp only [errFun]; rw [hs0],
      show errFun (ι t) = err1d t by dsimp only [errFun]; rw [ht0], hde, ← Real.dist_eq] at hd
  have herr_cont : ContinuousOn err1d (Icc (0 : ℝ) 1) :=
    hg1d_cont.sub (hK_interp.continuousOn.comp hι_cont.continuousOn fun t ht ↦ by
      rw [closure_unitIntervalOpen]; change (ι t) 0 ∈ Icc (0 : ℝ) 1; rwa [hι_apply])
  let gDeriv1d : ℝ → ℝ := (Ioo (0 : ℝ) 1).indicator (deriv err1d)
  have hgDeriv_meas : Measurable gDeriv1d := (measurable_deriv err1d).indicator measurableSet_Ioo
  have hgDeriv_bdd : ∀ t : ℝ, |gDeriv1d t| ≤ (K_err : ℝ) := fun t ↦ by
    by_cases ht : t ∈ Ioo (0 : ℝ) 1
    · dsimp only [gDeriv1d]; rw [Set.indicator_of_mem ht]
      simpa [Real.norm_eq_abs] using
        norm_deriv_le_of_lipschitzOn (isOpen_Ioo.mem_nhds ht) hLipErr1d
    · dsimp only [gDeriv1d]; rw [Set.indicator_of_notMem ht, abs_zero]; exact K_err.coe_nonneg
  let gVec : Vec1 → Vec1 := fun x ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ gDeriv1d (x 0))
  have hmemU : MemLp errFun 2 (volume.restrict (unitIntervalOpen : Set Vec1)) :=
    ContinuousOn.memLp_restrict_of_subset_isCompact hLipErr.continuousOn
      isBounded_unitIntervalOpen.isCompact_closure unitIntervalOpen.isOpen.measurableSet
      subset_closure 2
  have hgMeas : Measurable gVec :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).measurable.comp
      (Measurable.of_eval fun _ ↦ hgDeriv_meas.comp coord0CLM''.measurable)
  have hmemG : MemLp gVec 2 (volume.restrict (unitIntervalOpen : Set Vec1)) :=
    MemLp.of_bound hgMeas.aestronglyMeasurable (K_err : ℝ) <|
      Filter.Eventually.of_forall fun x ↦
        (norm_toLp_fin1'' (gDeriv1d (x 0))).trans_le (hgDeriv_bdd (x 0))
  let nodeSet : Set ℝ := Set.range fun k : Fin (N + 2) ↦ Real.uniformMeshNode 0 1 (N + 1) k.1
  have hnull : (volume : Measure Vec1) {x : Vec1 | x 0 ∈ nodeSet} = 0 := by
    have hFin : Set.Finite nodeSet := Set.finite_range _
    have hpre : {x : Vec1 | x 0 ∈ nodeSet} = euclid1EquivReal'' ⁻¹' nodeSet := rfl
    rw [hpre, measurePreserving_euclid1EquivReal''.measure_preimage
      hFin.measurableSet.nullMeasurableSet]
    exact hFin.countable.measure_zero volume
  have hcellOfIoo : ∀ t ∈ Ioo (0 : ℝ) 1, t ∉ nodeSet →
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ N + 1 ∧
        t ∈ Ioo (Real.uniformMeshNode 0 1 (N + 1) (j - 1))
          (Real.uniformMeshNode 0 1 (N + 1) j) := fun t ht htN ↦ by
    let S : Finset (Fin (N + 2)) :=
      Finset.univ.filter fun k ↦ Real.uniformMeshNode 0 1 (N + 1) k.1 < t
    have h0mem : (0 : Fin (N + 2)) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simpa [Real.uniformMeshNode_zero] using ht.1⟩
    let k0 := S.max' ⟨0, h0mem⟩
    have hk0_lt : Real.uniformMeshNode 0 1 (N + 1) k0.1 < t :=
      (Finset.mem_filter.mp (Finset.max'_mem S ⟨0, h0mem⟩)).2
    have hk0_lt_N1 : k0.1 < N + 1 := by
      by_contra hge
      have hlast : k0.1 = N + 1 := by omega
      rw [hlast, Real.uniformMeshNode_self 0 1 (Nat.succ_ne_zero N)] at hk0_lt
      linarith [ht.2]
    have hsucc_not : (⟨k0.1 + 1, by omega⟩ : Fin (N + 2)) ∉ S := fun hm ↦ by
      have hle := Finset.le_max' S ⟨k0.1 + 1, by omega⟩ hm
      change k0.1 + 1 ≤ k0.1 at hle; omega
    have hle : t ≤ Real.uniformMeshNode 0 1 (N + 1) (k0.1 + 1) := by
      simpa [S, not_lt] using hsucc_not
    have hlt : t < Real.uniformMeshNode 0 1 (N + 1) (k0.1 + 1) :=
      lt_of_le_of_ne hle fun heq ↦ htN ⟨⟨k0.1 + 1, by omega⟩, heq.symm⟩
    exact ⟨k0.1 + 1, Nat.succ_pos _, hk0_lt_N1, by simpa using hk0_lt, hlt⟩
  have hcellSub : ∀ (j : ℕ), 1 ≤ j → j ≤ N + 1 →
      Icc (Real.uniformMeshNode 0 1 (N + 1) (j - 1)) (Real.uniformMeshNode 0 1 (N + 1) j) ⊆
        Icc (0 : ℝ) 1 := fun j _ hjN _ ht ↦
    ⟨(Real.uniformMeshNode_zero 0 1 (N + 1)).symm.trans_le
        ((Real.uniformMeshNode_mono zero_le_one (N + 1) (Nat.zero_le _)).trans ht.1),
      ht.2.trans ((Real.uniformMeshNode_mono zero_le_one (N + 1) hjN).trans_eq
        (Real.uniformMeshNode_self 0 1 (Nat.succ_ne_zero N)))⟩
  have hcellDeriv : ∀ (j : ℕ), 1 ≤ j → j ≤ N + 1 → ∀ t ∈
      Ioo (Real.uniformMeshNode 0 1 (N + 1) (j - 1)) (Real.uniformMeshNode 0 1 (N + 1) j),
      HasDerivAt err1d
        (v' t - (g1d (Real.uniformMeshNode 0 1 (N + 1) j) -
          g1d (Real.uniformMeshNode 0 1 (N + 1) (j - 1))) / h) t := fun j hj1 hjN t ht ↦ by
    have ht01 : t ∈ Ioo (0 : ℝ) 1 :=
      ⟨(Real.uniformMeshNode_zero 0 1 (N + 1)).symm.trans_le
          (Real.uniformMeshNode_mono zero_le_one (N + 1) (Nat.zero_le _)) |>.trans_lt ht.1,
        ht.2.trans_le ((Real.uniformMeshNode_mono zero_le_one (N + 1) hjN).trans_eq
          (Real.uniformMeshNode_self 0 1 (Nat.succ_ne_zero N)))⟩
    have hloc : HasDerivAt (fun s ↦ (unitIntervalFullLagrangeFE N).interp g (ι s))
        ((g1d (Real.uniformMeshNode 0 1 (N + 1) j) -
          g1d (Real.uniformMeshNode 0 1 (N + 1) (j - 1))) / h) t := by
      have hev : (fun s ↦ (unitIntervalFullLagrangeFE N).interp g (ι s)) =ᶠ[𝓝 t]
          Real.endpointLinearInterp (Real.uniformMeshNode 0 1 (N + 1) (j - 1))
            (Real.uniformMeshNode 0 1 (N + 1) j) g1d :=
        Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦
          interp_unitIntervalFullLagrangeFE_eq_endpointLinearInterp N g hj1 hjN
            (Ioo_subset_Icc_self hs)
      refine ((Real.hasDerivAt_endpointLinearInterp _ _ g1d t).congr_of_eventuallyEq
        hev).congr_deriv ?_
      rw [Real.uniformMeshNode_sub_pred 0 1 (N + 1) hj1, hh_step]
    exact (hg1d_deriv t ht01).sub hloc
  have haeDeriv : ∀ᵐ x : Vec1 ∂volume, x ∈ unitIntervalOpen →
      HasFDerivAt errFun (innerSL ℝ (gVec x)) x := by
    filter_upwards [compl_mem_ae_iff.mpr hnull] with x hxNotN hxO
    obtain ⟨j, hj1, hjN, hjI⟩ := hcellOfIoo (x 0) hxO hxNotN
    have hd := hcellDeriv j hj1 hjN (x 0) hjI
    have hx0 : x 0 ∈ Ioo (0 : ℝ) 1 := hxO
    have hgEq : gDeriv1d (x 0) = deriv err1d (x 0) := Set.indicator_of_mem hx0 (deriv err1d)
    rw [← hd.deriv, ← hgEq] at hd
    refine (hd.comp_hasFDerivAt x coord0CLM''.hasFDerivAt).congr_fderiv ?_
    ext w; change gDeriv1d (x 0) * w 0 = ⟪gVec x, w⟫_ℝ
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one]
    simp [gVec, mul_comm]
  have hLocLip : LocallyLipschitzOn (unitIntervalOpen : Set Vec1) errFun := fun _ _ ↦
    ⟨K_err, (unitIntervalOpen : Set Vec1), self_mem_nhdsWithin, hLipErr.mono subset_closure⟩
  have hweak := _root_.LocallyLipschitzOn.hasWeakFDerivOn hLocLip haeDeriv
  let wModel : TauCeti.W1p volume unitIntervalOpen 2 :=
    TauCeti.W1p.mk (hmemU.toLp errFun) (hmemG.toLp gVec) <|
      ((hweak.congr_ae hmemU.coeFn_toLp.symm).congr_ae_deriv
        (hmemG.coeFn_toLp.mono fun x hx ↦ by ext w; simp [hx]))
  let diffW1p : TauCeti.W1p volume unitIntervalOpen 2 :=
    u1 - (unitIntervalFullLagrangeFE N).interpW1p isBounded_unitIntervalOpen
      (hasLipschitzBasisOn_unitIntervalFullLagrangeFE N) g
  have hwEq : diffW1p = wModel := by
    apply TauCeti.W1p.ext_value; apply Lp.ext
    have hsub : TauCeti.W1p.value diffW1p = TauCeti.W1p.value u1 -
        TauCeti.W1p.value ((unitIntervalFullLagrangeFE N).interpW1p isBounded_unitIntervalOpen
          (hasLipschitzBasisOn_unitIntervalFullLagrangeFE N) g) := by
      dsimp only [diffW1p]
      rw [← TauCeti.W1p.valueL_apply, map_sub, TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply]
    rw [hsub]
    filter_upwards [Lp.coeFn_sub (TauCeti.W1p.value u1)
        (TauCeti.W1p.value ((unitIntervalFullLagrangeFE N).interpW1p isBounded_unitIntervalOpen
          (hasLipschitzBasisOn_unitIntervalFullLagrangeFE N) g)),
      hu1_val,
      (unitIntervalFullLagrangeFE N).value_interpW1p_ae isBounded_unitIntervalOpen
        (hasLipschitzBasisOn_unitIntervalFullLagrangeFE N) g,
      show (TauCeti.W1p.value wModel : Vec1 → ℝ)
          =ᵐ[volume.restrict (unitIntervalOpen : Set Vec1)] errFun by
        dsimp only [wModel]; rw [TauCeti.W1p.value_mk]; exact hmemU.coeFn_toLp] with
      x hs h1 h2 h3
    rw [hs, Pi.sub_apply, h1, h2, ← herrFun_eq x, h3]
  have hcellBounds : ∀ (j : ℕ), 1 ≤ j → j ≤ N + 1 →
      let a := Real.uniformMeshNode 0 1 (N + 1) (j - 1)
      let b := Real.uniformMeshNode 0 1 (N + 1) j
      (∫ t in Ioc a b, (v' t - (g1d b - g1d a) / h) ^ 2 ≤ h * (h * ∫ r in Ioc a b, (h1d r) ^ 2)) ∧
      (∫ t in Ioc a b, (err1d t) ^ 2 ≤ h ^ 3 * (h * ∫ r in Ioc a b, (h1d r) ^ 2)) := by
    intro j hj1 hjN a b
    have hab : a < b := Real.uniformMeshNode_strictMono zero_lt_one (Nat.succ_pos N) (by omega)
    have hba : b - a = h := (Real.uniformMeshNode_sub_pred 0 1 (N + 1) hj1).trans hh_step
    have hsubIcc : Icc a b ⊆ Icc (0 : ℝ) 1 := hcellSub j hj1 hjN
    have hsubIoo : Ioo a b ⊆ Ioo (0 : ℝ) 1 := fun _ ht ↦
      ⟨(Real.uniformMeshNode_zero 0 1 (N + 1)).symm.trans_le
          (Real.uniformMeshNode_mono zero_le_one (N + 1) (Nat.zero_le _)) |>.trans_lt ht.1,
        ht.2.trans_le ((Real.uniformMeshNode_mono zero_le_one (N + 1) hjN).trans_eq
          (Real.uniformMeshNode_self 0 1 (Nat.succ_ne_zero N)))⟩
    have hmvt : ∃ ξ ∈ Ioo a b, v' ξ = (g1d b - g1d a) / (b - a) :=
      exists_hasDerivAt_eq_slope g1d v' hab (hg1d_cont.mono hsubIcc)
        fun t ht ↦ hg1d_deriv t (hsubIoo ht)
    obtain ⟨ξ, hξ, hξEq⟩ := hmvt
    rw [hba] at hξEq
    let I_j : ℝ := ∫ r in Ioc a b, (h1d r) ^ 2
    have hI_nn : 0 ≤ I_j := integral_nonneg fun _ ↦ sq_nonneg _
    have hptGrad : ∀ t ∈ Icc a b, (v' t - (g1d b - g1d a) / h) ^ 2 ≤ h * I_j := fun t ht ↦ by
      rw [← hξEq]
      have htsub : ∫ r in ξ..t, h1d r = v' t - v' ξ :=
        hw2.integral_eq_sub hh1d_int hv'_cont hv'_ae (hsubIcc (Ioo_subset_Icc_self hξ))
          (hsubIcc ht)
      have habs : |v' t - v' ξ| ≤ ∫ r in Ioc a b, |h1d r| := by
        rw [← htsub]
        wlog hxt : ξ ≤ t generalizing ξ t
        · rw [intervalIntegral.integral_symm, abs_neg, intervalIntegral.integral_of_le
            (le_of_not_ge hxt)]
          refine abs_integral_le_integral_abs.trans (setIntegral_mono_set ?_
            (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
            (Filter.Eventually.of_forall fun _ hr ↦ ⟨ht.1.trans_lt hr.1, hr.2.trans hξ.2.le⟩))
          rw [integrableOn_Ioc_iff_integrableOn_Ioo]
          exact IntegrableOn.mono_set hh1d_int.abs hsubIoo
        · rw [intervalIntegral.integral_of_le hxt]
          refine abs_integral_le_integral_abs.trans (setIntegral_mono_set ?_
            (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
            (Filter.Eventually.of_forall fun _ hr ↦ ⟨hξ.1.le.trans_lt hr.1, hr.2.trans ht.2⟩))
          rw [integrableOn_Ioc_iff_integrableOn_Ioo]
          exact IntegrableOn.mono_set hh1d_int.abs hsubIoo
      have hcs : (∫ r in Ioc a b, |h1d r|) ^ 2 ≤ h * I_j := by
        have hres : volume.restrict (Ioc a b) = volume.restrict (Ioo a b) :=
          Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
        have : IsFiniteMeasure (volume.restrict (Ioc a b)) :=
          ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
        have hm2 : MemLp (fun r ↦ |h1d r|) 2 (volume.restrict (Ioc a b)) := by
          rw [hres]; exact (hh1d_mem2.mono_measure (Measure.restrict_mono hsubIoo le_rfl)).norm
        have hsq := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq (memLp_const (1 : ℝ)) hm2
        simp only [one_mul, one_pow, sq_abs, integral_const, Measure.restrict_apply_univ,
          Real.volume_Ioc, smul_eq_mul, mul_one, Measure.real_def,
          ENNReal.toReal_ofReal (hba.symm ▸ hh_pos.le)] at hsq
        simpa [I_j, hba] using hsq
      rw [← sq_abs (v' t - v' ξ)]
      exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans hcs
    have hptErr : ∀ t ∈ Icc a b, (err1d t) ^ 2 ≤ h ^ 3 * I_j := fun t ht ↦ by
      have herra : err1d a = 0 := by
        dsimp only [err1d]
        rw [interp_unitIntervalFullLagrangeFE_eq_endpointLinearInterp N g hj1 hjN
          (left_mem_Icc.mpr hab.le), Real.endpointLinearInterp_left, sub_self]
      have herrb : err1d b = 0 := by
        dsimp only [err1d]
        rw [interp_unitIntervalFullLagrangeFE_eq_endpointLinearInterp N g hj1 hjN
          (right_mem_Icc.mpr hab.le), Real.endpointLinearInterp_right hab.ne, sub_self]
      rcases eq_or_lt_of_le ht.1 with rfl | hta
      · rw [herra, zero_pow two_ne_zero]; positivity
      · rcases eq_or_lt_of_le ht.2 with rfl | htb
        · rw [herrb, zero_pow two_ne_zero]; positivity
        · have hIoo : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b,
              |err1d x - err1d y| ≤ Real.sqrt (h * I_j) * |x - y| := fun x hx y hy ↦ by
            simpa only [Real.norm_eq_abs, Real.dist_eq] using
              Convex.norm_image_sub_le_of_norm_deriv_le
              (fun r hr ↦ (hcellDeriv j hj1 hjN r hr).differentiableAt)
              (fun r hr ↦ by
                rw [(hcellDeriv j hj1 hjN r hr).deriv, Real.norm_eq_abs]
                exact Real.le_sqrt_of_sq_le (by
                  rw [sq_abs]; exact hptGrad r (Ioo_subset_Icc_self hr)))
              (convex_Ioo a b) hy hx
          let uSeq : ℕ → ℝ := fun k ↦ a + (t - a) / ((k : ℝ) + 2)
          have huMem : ∀ k : ℕ, uSeq k ∈ Ioo a b := fun k ↦ by
            have hk2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith
            have hdpos : 0 < (t - a) / ((k : ℝ) + 2) := div_pos (sub_pos.mpr hta) (by positivity)
            have hdlt : (t - a) / ((k : ℝ) + 2) ≤ (t - a) / 2 :=
              div_le_div_of_nonneg_left (sub_pos.mpr hta).le (by norm_num) hk2
            exact ⟨by linarith, by linarith⟩
          have huTend : Tendsto uSeq atTop (𝓝 a) := by
            simpa using tendsto_const_nhds.add
              ((tendsto_const_nhds (x := t - a)).div_atTop (tendsto_natCast_atTop_atTop.atTop_add
                tendsto_const_nhds))
          have huW : Tendsto uSeq atTop (𝓝[Icc (0 : ℝ) 1] a) :=
            tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ huTend
              (Filter.Eventually.of_forall fun k ↦ hsubIcc (Ioo_subset_Icc_self (huMem k)))
          have hL : Tendsto (fun k ↦ |err1d t - err1d (uSeq k)|) atTop (𝓝 |err1d t - err1d a|) :=
            (tendsto_const_nhds.sub ((herr_cont a (hsubIcc (left_mem_Icc.mpr hab.le))).tendsto.comp
              huW)).abs
          have hR : Tendsto (fun k ↦ Real.sqrt (h * I_j) * |t - uSeq k|) atTop
              (𝓝 (Real.sqrt (h * I_j) * |t - a|)) :=
            tendsto_const_nhds.mul (tendsto_const_nhds.sub huTend).abs
          have hlim := le_of_tendsto_of_tendsto hL hR
            (Filter.Eventually.of_forall fun k ↦ hIoo t ⟨hta, htb⟩ (uSeq k) (huMem k))
          rw [herra, sub_zero, abs_of_pos (sub_pos.mpr hta)] at hlim
          have hbound : |err1d t| ≤ Real.sqrt (h * I_j) * h :=
            hlim.trans (mul_le_mul_of_nonneg_left (by linarith [ht.2, hba]) (Real.sqrt_nonneg _))
          rw [← sq_abs (err1d t)]
          exact (pow_le_pow_left₀ (abs_nonneg _) hbound 2).trans_eq <| by
            rw [mul_pow, Real.sq_sqrt (mul_nonneg hh_pos.le hI_nn)]; ring
    have hInt1 : IntegrableOn (fun t ↦ (v' t - (g1d b - g1d a) / h) ^ 2) (Ioc a b) volume :=
      (ContinuousOn.integrableOn_Icc
        ((hv'_cont.mono hsubIcc).sub continuousOn_const |>.pow 2)).mono_set
        Ioc_subset_Icc_self
    have hInt2 : IntegrableOn (fun t ↦ (err1d t) ^ 2) (Ioc a b) volume :=
      (ContinuousOn.integrableOn_Icc ((herr_cont.mono hsubIcc).pow 2)).mono_set Ioc_subset_Icc_self
    have hc1 := setIntegral_mono_on hInt1 (integrableOn_const (hs := Real.volume_Ioc.symm ▸
        ENNReal.ofReal_ne_top)) measurableSet_Ioc fun t ht ↦ hptGrad t (Ioc_subset_Icc_self ht)
    have hc2 := setIntegral_mono_on hInt2 (integrableOn_const (hs := Real.volume_Ioc.symm ▸
        ENNReal.ofReal_ne_top)) measurableSet_Ioc fun t ht ↦ hptErr t (Ioc_subset_Icc_self ht)
    simp only [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc, hba] at hc1 hc2
    rw [ENNReal.toReal_ofReal hh_pos.le] at hc1 hc2
    exact ⟨hc1, hc2.trans_eq (by ring)⟩
  have hSumCells : (∑ j ∈ Finset.Icc 1 (N + 1),
        ∫ r in Ioc (Real.uniformMeshNode 0 1 (N + 1) (j - 1))
          (Real.uniformMeshNode 0 1 (N + 1) j), (h1d r) ^ 2) ≤ (wkpSeminorm 1 u2) ^ 2 := by
    have hh1dSq_int01 : IntervalIntegrable (fun r ↦ (h1d r) ^ 2) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,
        integrableOn_Ioc_iff_integrableOn_Ioo]
      exact hh1d_mem2.integrable_sq
    have hsplit : ∑ j ∈ Finset.Icc 1 (N + 1),
          ∫ r in Ioc (Real.uniformMeshNode 0 1 (N + 1) (j - 1))
            (Real.uniformMeshNode 0 1 (N + 1) j), (h1d r) ^ 2 =
        ∫ r in (0 : ℝ)..1, (h1d r) ^ 2 := by
      have hcon : ∀ j ∈ Finset.Icc 1 (N + 1),
          (∫ r in Ioc (Real.uniformMeshNode 0 1 (N + 1) (j - 1))
              (Real.uniformMeshNode 0 1 (N + 1) j), (h1d r) ^ 2) =
            ∫ r in Real.uniformMeshNode 0 1 (N + 1) (j - 1)..
              Real.uniformMeshNode 0 1 (N + 1) j, (h1d r) ^ 2 := fun j _ ↦
        (intervalIntegral.integral_of_le
          (Real.uniformMeshNode_mono zero_le_one (N + 1) (by omega))).symm
      rw [Finset.sum_congr rfl hcon, sum_Icc_one_eq_sum_range'']
      simp only [Nat.add_sub_cancel]
      refine (intervalIntegral.sum_integral_adjacent_intervals fun k hk ↦ ?_).trans ?_
      · have hmem : ∀ r ≤ N + 1, Real.uniformMeshNode 0 1 (N + 1) r ∈ uIcc (0 : ℝ) 1 :=
          fun r hr ↦ by
          rw [uIcc_of_le zero_le_one]
          exact ⟨(Real.uniformMeshNode_zero 0 1 (N + 1)).symm.trans_le
              (Real.uniformMeshNode_mono zero_le_one (N + 1) (Nat.zero_le r)),
            (Real.uniformMeshNode_mono zero_le_one (N + 1) hr).trans_eq
              (Real.uniformMeshNode_self 0 1 (Nat.succ_ne_zero N))⟩
        exact hh1dSq_int01.mono_set (uIcc_subset_uIcc (hmem k (by omega)) (hmem (k + 1) (by omega)))
      · rw [Real.uniformMeshNode_zero, Real.uniformMeshNode_self 0 1 (Nat.succ_ne_zero N)]
    exact hsplit ▸ hh1d_sq_le
  have herrSq_int01 : IntervalIntegrable (fun t ↦ (err1d t) ^ 2) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact (ContinuousOn.integrableOn_Icc (herr_cont.pow 2)).mono_set Ioc_subset_Icc_self
  have hgDerivSq_int01 : IntervalIntegrable (fun t ↦ (gDeriv1d t) ^ 2) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,
      integrableOn_Ioc_iff_integrableOn_Ioo]
    have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
    exact (MemLp.of_bound (μ := volume.restrict (Ioo (0 : ℝ) 1)) hgDeriv_meas.aestronglyMeasurable
      (K_err : ℝ) (Filter.Eventually.of_forall fun t ↦
        (Real.norm_eq_abs _).trans_le (hgDeriv_bdd t))).integrable_sq
  have hSplitInt : ∀ (F : ℝ → ℝ), IntervalIntegrable F volume 0 1 →
      (∫ t in (0 : ℝ)..1, F t) = ∑ j ∈ Finset.Icc 1 (N + 1),
        ∫ t in Ioc (Real.uniformMeshNode 0 1 (N + 1) (j - 1))
          (Real.uniformMeshNode 0 1 (N + 1) j), F t := fun F hF ↦ by
    have hcon : ∀ j ∈ Finset.Icc 1 (N + 1),
        (∫ t in Ioc (Real.uniformMeshNode 0 1 (N + 1) (j - 1))
            (Real.uniformMeshNode 0 1 (N + 1) j), F t) =
          ∫ t in Real.uniformMeshNode 0 1 (N + 1) (j - 1)..
            Real.uniformMeshNode 0 1 (N + 1) j, F t := fun j _ ↦
      (intervalIntegral.integral_of_le
        (Real.uniformMeshNode_mono zero_le_one (N + 1) (by omega))).symm
    rw [Finset.sum_congr rfl hcon, sum_Icc_one_eq_sum_range'']
    simp only [Nat.add_sub_cancel]
    symm
    refine (intervalIntegral.sum_integral_adjacent_intervals fun k hk ↦ ?_).trans ?_
    · have hmem : ∀ r ≤ N + 1, Real.uniformMeshNode 0 1 (N + 1) r ∈ uIcc (0 : ℝ) 1 := fun r hr ↦ by
        rw [uIcc_of_le zero_le_one]
        exact ⟨(Real.uniformMeshNode_zero 0 1 (N + 1)).symm.trans_le
            (Real.uniformMeshNode_mono zero_le_one (N + 1) (Nat.zero_le r)),
          (Real.uniformMeshNode_mono zero_le_one (N + 1) hr).trans_eq
            (Real.uniformMeshNode_self 0 1 (Nat.succ_ne_zero N))⟩
      exact hF.mono_set (uIcc_subset_uIcc (hmem k (by omega)) (hmem (k + 1) (by omega)))
    · rw [Real.uniformMeshNode_zero, Real.uniformMeshNode_self 0 1 (Nat.succ_ne_zero N)]
  have hValSq : ‖TauCeti.W1p.value diffW1p‖ ^ 2 ≤ h ^ 4 * (wkpSeminorm 1 u2) ^ 2 := by
    rw [hwEq]; dsimp only [wModel]; rw [TauCeti.W1p.value_mk,
      ← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq (hmemU.toLp errFun)]
    have hIntEq : (∫ x in (unitIntervalOpen : Set Vec1), ‖(hmemU.toLp errFun) x‖ ^ 2) =
        ∫ t in (0 : ℝ)..1, (err1d t) ^ 2 := by
      rw [← setIntegral_unitIntervalOpen_eq_intervalIntegral (fun t ↦ (err1d t) ^ 2)]
      refine integral_congr_ae ?_
      filter_upwards [hmemU.coeFn_toLp] with x hx
      rw [hx, Real.norm_eq_abs, sq_abs]
    rw [hIntEq, hSplitInt _ herrSq_int01]
    calc ∑ j ∈ Finset.Icc 1 (N + 1),
          ∫ t in Ioc (Real.uniformMeshNode 0 1 (N + 1) (j - 1))
            (Real.uniformMeshNode 0 1 (N + 1) j), (err1d t) ^ 2
        ≤ ∑ j ∈ Finset.Icc 1 (N + 1),
            h ^ 4 * ∫ r in Ioc (Real.uniformMeshNode 0 1 (N + 1) (j - 1))
              (Real.uniformMeshNode 0 1 (N + 1) j), (h1d r) ^ 2 := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [Finset.mem_Icc] at hj
          exact ((hcellBounds j hj.1 hj.2).2).trans_eq (by ring)
      _ = h ^ 4 * ∑ j ∈ Finset.Icc 1 (N + 1),
            ∫ r in Ioc (Real.uniformMeshNode 0 1 (N + 1) (j - 1))
              (Real.uniformMeshNode 0 1 (N + 1) j), (h1d r) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ h ^ 4 * (wkpSeminorm 1 u2) ^ 2 := mul_le_mul_of_nonneg_left hSumCells (by positivity)
  have hGradSq : ‖TauCeti.W1p.gradient diffW1p‖ ^ 2 ≤ h ^ 2 * (wkpSeminorm 1 u2) ^ 2 := by
    rw [hwEq]; dsimp only [wModel]; rw [TauCeti.W1p.gradient_mk,
      ← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq (hmemG.toLp gVec)]
    have hIntEq : (∫ x in (unitIntervalOpen : Set Vec1), ‖(hmemG.toLp gVec) x‖ ^ 2) =
        ∫ t in (0 : ℝ)..1, (gDeriv1d t) ^ 2 := by
      rw [← setIntegral_unitIntervalOpen_eq_intervalIntegral (fun t ↦ (gDeriv1d t) ^ 2)]
      refine integral_congr_ae ?_
      filter_upwards [hmemG.coeFn_toLp] with x hx
      rw [hx, norm_toLp_fin1'', sq_abs]
    have hCellCongr : ∀ j ∈ Finset.Icc 1 (N + 1),
        (∫ t in Ioc (Real.uniformMeshNode 0 1 (N + 1) (j - 1))
            (Real.uniformMeshNode 0 1 (N + 1) j), (gDeriv1d t) ^ 2) =
          ∫ t in Ioc (Real.uniformMeshNode 0 1 (N + 1) (j - 1))
            (Real.uniformMeshNode 0 1 (N + 1) j),
            (v' t - (g1d (Real.uniformMeshNode 0 1 (N + 1) j) -
              g1d (Real.uniformMeshNode 0 1 (N + 1) (j - 1))) / h) ^ 2 := fun j hj ↦ by
      rw [Finset.mem_Icc] at hj
      rw [integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_ae measurableSet_Ioo (Filter.Eventually.of_forall fun t ht ↦ ?_)
      have ht01 : t ∈ Ioo (0 : ℝ) 1 :=
        ⟨(Real.uniformMeshNode_zero 0 1 (N + 1)).symm.trans_le
            (Real.uniformMeshNode_mono zero_le_one (N + 1) (Nat.zero_le _)) |>.trans_lt ht.1,
          ht.2.trans_le ((Real.uniformMeshNode_mono zero_le_one (N + 1) hj.2).trans_eq
            (Real.uniformMeshNode_self 0 1 (Nat.succ_ne_zero N)))⟩
      have hd := hcellDeriv j hj.1 hj.2 t ht
      have hg : gDeriv1d t = deriv err1d t := Set.indicator_of_mem ht01 _
      rw [hg, hd.deriv]
    rw [hIntEq, hSplitInt _ hgDerivSq_int01, Finset.sum_congr rfl hCellCongr]
    calc ∑ j ∈ Finset.Icc 1 (N + 1),
          ∫ t in Ioc (Real.uniformMeshNode 0 1 (N + 1) (j - 1))
            (Real.uniformMeshNode 0 1 (N + 1) j),
            (v' t - (g1d (Real.uniformMeshNode 0 1 (N + 1) j) -
              g1d (Real.uniformMeshNode 0 1 (N + 1) (j - 1))) / h) ^ 2
        ≤ ∑ j ∈ Finset.Icc 1 (N + 1),
            h ^ 2 * ∫ r in Ioc (Real.uniformMeshNode 0 1 (N + 1) (j - 1))
              (Real.uniformMeshNode 0 1 (N + 1) j), (h1d r) ^ 2 := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [Finset.mem_Icc] at hj
          exact ((hcellBounds j hj.1 hj.2).1).trans_eq (by ring)
      _ = h ^ 2 * ∑ j ∈ Finset.Icc 1 (N + 1),
            ∫ r in Ioc (Real.uniformMeshNode 0 1 (N + 1) (j - 1))
              (Real.uniformMeshNode 0 1 (N + 1) j), (h1d r) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ h ^ 2 * (wkpSeminorm 1 u2) ^ 2 := mul_le_mul_of_nonneg_left hSumCells (by positivity)
  have hSq : ‖diffW1p‖ ^ 2 ≤ (2 * h * wkpSeminorm 1 u2) ^ 2 := by
    have h4le2 : h ^ 4 ≤ h ^ 2 := by
      rw [show h ^ 4 = h ^ 2 * h ^ 2 by ring]
      exact mul_le_of_le_one_right (sq_nonneg h) (by nlinarith [hh_pos, hh_le_one])
    rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
    have h1 : ‖TauCeti.W1p.value diffW1p‖ ^ 2 + ‖TauCeti.W1p.gradient diffW1p‖ ^ 2 ≤
        (h ^ 4 + h ^ 2) * (wkpSeminorm 1 u2) ^ 2 := by
      nlinarith [hValSq, hGradSq]
    have h2 : (h ^ 4 + h ^ 2) * (wkpSeminorm 1 u2) ^ 2 ≤ (4 * h ^ 2) * (wkpSeminorm 1 u2) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith [h4le2, sq_nonneg h]) (sq_nonneg _)
    exact (h1.trans h2).trans_eq (by ring)
  have hrt := Real.sqrt_le_sqrt hSq
  have hCnn : 0 ≤ 2 * h * wkpSeminorm 1 u2 := by
    rw [wkpSeminorm_def]; exact mul_nonneg (mul_nonneg (by norm_num) hh_pos.le) (norm_nonneg _)
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hCnn] at hrt

end Case1Interpolation

/-! ### 2. Concrete 1D Case 1 Joint Non-Vacuity Witness -/

section Case1Witness

/-- Smooth trial family `V_\ell = C^\infty(\mathbb{R}^1, \mathbb{R}) \subset H^2(0, 1)` used to
instantiate Theorem 2.1 (`\label{Thrm:Gamma_funct}`) Case 1 without vacuity. -/
def unitIntervalCInf (_ℓ : ℕ) : Set (EuclideanSpace ℝ (Fin 1) → ℝ) :=
  {g | ContDiff ℝ ∞ g}

/-- Characterization of membership in `unitIntervalCInf`. -/
lemma mem_unitIntervalCInf_iff (ℓ : ℕ) (g : EuclideanSpace ℝ (Fin 1) → ℝ) :
    g ∈ unitIntervalCInf ℓ ↔ ContDiff ℝ ∞ g := Iff.rfl

/-- `unitIntervalCInf` satisfies `HasCoherentH2NNTestApprox` on `unitIntervalOpen = (0, 1)` with
`βTilde = 0` and `βInf = 0`. -/
theorem hasCoherentH2NNTestApprox_unitIntervalCInf :
    HasCoherentH2NNTestApprox unitIntervalOpen unitIntervalCInf (fun _ ↦ 0) (fun _ ↦ 0) := by
  rw [hasCoherentH2NNTestApprox_iff]
  refine ⟨tendsto_const_nhds, tendsto_const_nhds, fun φ ↦ ?_⟩
  refine ⟨fun _ ↦ (φ : Vec1 → ℝ),
    fun _ ↦ TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 φ, fun ℓ ↦ ?_⟩
  have hRep : HasSobolevRep unitIntervalOpen 2 2 (φ : Vec1 → ℝ)
      (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 φ) := by
    rw [hasSobolevRep_iff]
    refine ⟨φ.contDiff.continuous.continuousOn, ?_⟩
    rw [TauCeti.Wkp.value_ofTestFunctionₗ]
    exact TauCeti.testFunctionLp_apply_ae (mu := volume) 2 φ
  have hFO : TauCeti.Wkp.firstOrder 1 (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 φ) =
      TauCeti.W1p.ofTestFunctionₗ volume unitIntervalOpen 2 φ := by
    apply TauCeti.W1p.ext_value
    rw [TauCeti.Wkp.value_firstOrder 1, TauCeti.Wkp.value_ofTestFunctionₗ,
      TauCeti.W1p.value_ofTestFunctionₗ]
  refine ⟨φ.contDiff, hRep, ?_, ?_, fun x hx ↦ ?_⟩
  · rw [hFO, sub_self, norm_zero, zero_mul]
  · rw [wkpSeminorm_def, add_zero, one_mul]
    exact TauCeti.Wkp.norm_iteratedGradient_le 1 _
  · dsimp only; rw [frontier_eq_zero_of_testFunction φ hx, abs_zero, zero_mul]

/-- Unconditional existence of global discrete minimizers in `unitIntervalCInf ℓ`, constructed by
Lagrange polynomial interpolation of the unconstrained discrete `P_1` minimizer on the interior mesh
nodes. -/
theorem exists_isFEDeepRitzMinimizer_unitIntervalCInf (ℓ : ℕ)
    (f : EuclideanSpace ℝ (Fin 1) → ℝ) :
    ∃ uStar, IsFEDeepRitzMinimizer isBounded_unitIntervalOpen (unitIntervalLagrangeFE (ℓ + 1))
      (hasLipschitzBasisOn_unitIntervalLagrangeFE (ℓ + 1)) f (unitIntervalCInf ℓ) uStar := by
  let S := unitIntervalLagrangeFE (ℓ + 1)
  let hLip := hasLipschitzBasisOn_unitIntervalLagrangeFE (ℓ + 1)
  obtain ⟨uMin, huMin⟩ := exists_isFEDeepRitzMinimizer_unitIntervalLagrangeFE (ℓ + 1) f
    (V := Set.univ) (Set.subset_univ _)
  let nodes : Fin (ℓ + 1) → ℝ := fun i ↦ (S.dofNode i) 0
  have hInj : Set.InjOn nodes ((Finset.univ : Finset (Fin (ℓ + 1))) : Set (Fin (ℓ + 1))) :=
    fun i _ j _ heq ↦ by
      dsimp only [nodes, S] at heq
      rw [unitIntervalLagrangeFE_dofNode, unitIntervalLagrangeFE_dofNode] at heq
      have hv : Real.uniformMeshNode 0 1 (ℓ + 1 + 1) (i.1 + 1) =
          Real.uniformMeshNode 0 1 (ℓ + 1 + 1) (j.1 + 1) := heq
      rcases lt_trichotomy i.1 j.1 with hlt | heq' | hgt
      · exact absurd hv (Real.uniformMeshNode_strictMono zero_lt_one (Nat.succ_pos (ℓ + 1))
          (Nat.add_lt_add_right hlt 1)).ne
      · exact Fin.ext heq'
      · exact absurd hv.symm (Real.uniformMeshNode_strictMono zero_lt_one
          (Nat.succ_pos (ℓ + 1)) (Nat.add_lt_add_right hgt 1)).ne
  let P : ℝ[X] := Lagrange.interpolate Finset.univ nodes (fun i ↦ uMin (S.dofNode i))
  let uPoly : Vec1 → ℝ := fun x ↦ P.eval (x 0)
  have huPoly_smooth : ContDiff ℝ ∞ uPoly := by
    have heq : uPoly = fun x ↦ P.aeval (x 0) := funext fun x ↦ by simp [uPoly]
    rw [heq]; exact (P.contDiff_aeval ∞).comp coord0CLM''.contDiff
  have huPoly_dof : ∀ i : Fin (ℓ + 1), uPoly (S.dofNode i) = uMin (S.dofNode i) := fun i ↦
    Lagrange.eval_interpolate_at_node (fun k ↦ uMin (S.dofNode k)) hInj (Finset.mem_univ i)
  have hE_eq : feDeepRitzEnergy isBounded_unitIntervalOpen S hLip f uPoly =
      feDeepRitzEnergy isBounded_unitIntervalOpen S hLip f uMin := by
    have hW1p : S.interpW1p isBounded_unitIntervalOpen hLip uPoly =
        S.interpW1p isBounded_unitIntervalOpen hLip uMin := by
      rw [LagrangeFESpace.interpW1p_def, LagrangeFESpace.interpW1p_def]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [huPoly_dof i]
    have hProd : S.interp (fun y ↦ f y * uPoly y) = S.interp (fun y ↦ f y * uMin y) := by
      ext x; rw [LagrangeFESpace.interp_def, LagrangeFESpace.interp_def]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [huPoly_dof i]
    rw [feDeepRitzEnergy_def, feDeepRitzEnergy_def, hW1p, hProd]
  have hUniv := ((isFEDeepRitzMinimizer_iff _ _ _ _ _ _).mp huMin).2
  refine ⟨uPoly, (isFEDeepRitzMinimizer_iff _ _ _ _ _ _).mpr ⟨huPoly_smooth, fun v _ ↦ ?_⟩⟩
  rw [hE_eq]; exact hUniv (Set.mem_univ v)

/-- Parameter-free 1D joint non-vacuity witness for Theorem 2.1 (`\label{Thrm:Gamma_funct}`) Case 1
(`V_\ell \subset H^2`) on `unitIntervalOpen = (0, 1)`. -/
theorem theorem_convergence_of_discrete_minimizers_case1_unitIntervalWitness :
    ∃ uSeq : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ,
      (∀ ℓ, IsFEDeepRitzMinimizer isBounded_unitIntervalOpen (unitIntervalLagrangeFE (ℓ + 1))
        (hasLipschitzBasisOn_unitIntervalLagrangeFE (ℓ + 1)) unitIntervalForcingFun
        (unitIntervalCInf ℓ) (uSeq ℓ)) ∧
      Filter.Tendsto (fun ℓ ↦ TauCeti.W1p.value ((unitIntervalLagrangeFE (ℓ + 1)).interpW1p
          isBounded_unitIntervalOpen (hasLipschitzBasisOn_unitIntervalLagrangeFE (ℓ + 1))
          (uSeq ℓ)))
        Filter.atTop
        (𝓝 (TauCeti.W1p.value (unitIntervalExactW1p0 : TauCeti.W1p volume unitIntervalOpen 2))) ∧
      Filter.Tendsto (fun ℓ ↦ toWeakSpace ℝ (TauCeti.W1p volume unitIntervalOpen 2)
          ((unitIntervalLagrangeFE (ℓ + 1)).interpW1p isBounded_unitIntervalOpen
            (hasLipschitzBasisOn_unitIntervalLagrangeFE (ℓ + 1)) (uSeq ℓ)))
        Filter.atTop
        (𝓝 (toWeakSpace ℝ (TauCeti.W1p volume unitIntervalOpen 2)
          (unitIntervalExactW1p0 : TauCeti.W1p volume unitIntervalOpen 2))) ∧
      Filter.Tendsto (fun ℓ ↦ feDeepRitzEnergy isBounded_unitIntervalOpen
          (unitIntervalLagrangeFE (ℓ + 1)) (hasLipschitzBasisOn_unitIntervalLagrangeFE (ℓ + 1))
          unitIntervalForcingFun (uSeq ℓ))
        Filter.atTop
        (𝓝 (dirichletEnergy unitIntervalForcingLp
          (unitIntervalExactW1p0 : TauCeti.W1p volume unitIntervalOpen 2))) := by
  classical
  let uSeq : ℕ → Vec1 → ℝ := fun ℓ ↦
    (exists_isFEDeepRitzMinimizer_unitIntervalCInf ℓ unitIntervalForcingFun).choose
  have hMin : ∀ ℓ, IsFEDeepRitzMinimizer isBounded_unitIntervalOpen (unitIntervalLagrangeFE (ℓ + 1))
      (hasLipschitzBasisOn_unitIntervalLagrangeFE (ℓ + 1)) unitIntervalForcingFun
      (unitIntervalCInf ℓ) (uSeq ℓ) := fun ℓ ↦
    (exists_isFEDeepRitzMinimizer_unitIntervalCInf ℓ unitIntervalForcingFun).choose_spec
  let hStep : ℕ → ℝ := fun ℓ ↦ 1 / ((ℓ : ℝ) + 2)
  have hhStepPos : ∀ ℓ, 0 < hStep ℓ := fun _ ↦ by positivity
  have hhStepEq : ∀ ℓ, 1 / (((ℓ + 1 : ℕ) : ℝ) + 1) = hStep ℓ := fun ℓ ↦ by
    dsimp only [hStep]; push_cast; ring
  have hhStep0 : Filter.Tendsto hStep Filter.atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 1)).congr
      fun ℓ ↦ by dsimp only [Function.comp_apply, hStep]; push_cast; ring
  have hDiamTend : Filter.Tendsto (fun ℓ ↦ (2 : ℝ) / (((ℓ + 1 : ℕ) : ℝ) + 1)) Filter.atTop
      (𝓝 0) :=
    tendsto_unitIntervalSupportBound.comp (Filter.tendsto_add_atTop_nat 1)
  have hBdry : ∀ ℓ, HasBoundaryCutoffBound isBounded_unitIntervalOpen
      (unitIntervalFullLagrangeFE (ℓ + 1)) (hasLipschitzBasisOn_unitIntervalFullLagrangeFE (ℓ + 1))
      (unitIntervalLagrangeFE (ℓ + 1)) (hasLipschitzBasisOn_unitIntervalLagrangeFE (ℓ + 1))
      (hStep ℓ) 4 := fun ℓ ↦ by
    rw [hasBoundaryCutoffBound_iff]
    exact ⟨by norm_num, fun _ _ _ _ hB ↦
      (norm_interpW1p_unitIntervalFullLagrangeFE_sub_le (ℓ + 1) hB).trans_eq (by rw [hhStepEq ℓ])⟩
  have hConv := theorem_convergence_of_discrete_minimizers_case1
    isBounded_unitIntervalOpen
    (fun ℓ ↦ unitIntervalFullLagrangeFE (ℓ + 1))
    (fun ℓ ↦ hasLipschitzBasisOn_unitIntervalFullLagrangeFE (ℓ + 1))
    (fun ℓ ↦ unitIntervalLagrangeFE (ℓ + 1))
    (fun ℓ ↦ hasLipschitzBasisOn_unitIntervalLagrangeFE (ℓ + 1))
    (fun ℓ ↦ vanishesOnFrontier_unitIntervalLagrangeFE (ℓ + 1))
    (fun ℓ ↦ hasNodalL1ToL2Bound_unitIntervalLagrangeFE (ℓ + 1))
    (fun ℓ ↦ unitIntervalNodalSupport (ℓ + 1))
    (fun ℓ i ↦ diam_unitIntervalNodalSupport_le (ℓ + 1) i)
    hDiamTend
    hhStepPos
    hhStep0
    (fun _ ↦ le_rfl)
    (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num : (1 / 4 : ℝ) < 1 / 2)
    (C_mesh := (0 : ℝ))
    (fun ℓ ↦ by
      rw [show (1 : ℝ) - 2 * (1 / 4 : ℝ) = 1 / 2 by norm_num,
        Real.zero_rpow (by norm_num), mul_zero])
    hasCoherentH2NNTestApprox_unitIntervalCInf
    (fun ℓ _ _ hRep ↦
      (norm_firstOrder_sub_interpW1p_unitIntervalFull_le (ℓ + 1) hRep).trans_eq
        (by rw [hhStepEq ℓ]))
    hBdry
    contDiff_unitIntervalForcingFun.continuous.continuousOn
    coeFn_unitIntervalForcingLp_ae
    isWeakSolutionDirichlet_unitIntervalExactW1p0
    hMin
  exact ⟨uSeq, hMin, hConv.1, hConv.2.1, hConv.2.2⟩

end Case1Witness

end Papers.arxiv_2409_08362
