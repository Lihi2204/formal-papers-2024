module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgios Grekas, Charalambos G. Makridakis,
   "Deep Ritz-Finite Element methods: Neural Network Methods trained with Finite Elements",
   arXiv:2409.08362 (v4), https://arxiv.org/abs/2409.08362, DOI:
   https://doi.org/10.1016/j.cma.2025.117798. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_08362.GammaConvergence
public import Papers.arxiv_2409_08362.UnitIntervalClementWitness
public import Papers.arxiv_2409_08362.UnitIntervalEndToEnd

import PaperLib.NumericalAnalysis.FiniteElement.BrambleHilbert
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Concrete 1D Case 2 Joint Non-Vacuity Witness (ReLU Networks and Clément Interpolation)

Concrete 1D joint verification of all hypotheses of Theorem 2.1 (`\label{Thrm:Gamma_funct}`) Case 2
on `unitIntervalOpen = (0, 1)` from Section 2.2 of
`DeepRitz_FE.tex` (`arXiv:2409.08362v4`):

- `norm_ofTestFunction_sub_interpW1p_unitIntervalFull_le`: explicit `H^1(0, 1)` finite element
  interpolation estimate (`C_FE = 2`) for `φ : 𝓓(unitIntervalOpen, ℝ)` via 1D `P_1`
  Bramble–Hilbert bounds in `PaperLib.NumericalAnalysis.FiniteElement.BrambleHilbert`.
- `hasBoundaryCutoffBound_unitInterval`: uniform boundary cut-off inverse bound (`C_bdry = 4`).
- `hasCoherentLipNNTestApprox_unitIntervalReluFamily`: coherent `W^{1,\infty}` ReLU test-function
  approximation for `unitIntervalReluFamily`.
- `theorem_convergence_of_discrete_minimizers_case2_unitIntervalWitness`: parameter-free joint
  non-vacuity witness showing all hypotheses of `theorem_convergence_of_discrete_minimizers_case2`
  hold simultaneously with strong `L^2`, weak `H^1`, and energy convergence to `u(x) = \sin(\pi x)`.

## Main declarations

- `norm_ofTestFunction_sub_interpW1p_unitIntervalFull_le`
- `hasBoundaryCutoffBound_unitInterval`
- `hasCoherentLipNNTestApprox_unitIntervalReluFamily`
- `theorem_convergence_of_discrete_minimizers_case2_unitIntervalWitness`

## Source correspondence

- Theorem 2.1 (`\label{Thrm:Gamma_funct}`, Case 2 ReLU/Clément) in Section 2.2 of
  `DeepRitz_FE.tex`.

## Formalization notes

None (uses the repaired Case 2 Clément inequality via
`theorem_convergence_of_discrete_minimizers_case2`).
-/

public section

namespace Papers.arxiv_2409_08362

open MeasureTheory Set Filter TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Matrix NNReal Topology

private abbrev Vec1 := EuclideanSpace ℝ (Fin 1)

private noncomputable def euclid1EquivReal' : Vec1 ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private lemma measurePreserving_euclid1EquivReal' :
    MeasurePreserving euclid1EquivReal' (volume : Measure Vec1) volume :=
  (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))

private noncomputable def iota1CLM' : ℝ →L[ℝ] Vec1 :=
  ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (WithLp.toLp 2 fun _ ↦ (1 : ℝ))

private lemma iota1CLM'_apply (t : ℝ) : iota1CLM' t = WithLp.toLp 2 (fun _ : Fin 1 ↦ t) := by
  ext i; rw [Subsingleton.elim i 0]; simp [iota1CLM']

private def coord0CLM' : Vec1 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0

private lemma norm_toLp_fin1' (c : ℝ) : ‖(WithLp.toLp 2 (fun _ : Fin 1 ↦ c) : Vec1)‖ = |c| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]; simp [Real.sqrt_sq_eq_abs]

private lemma sum_Icc_one_eq_sum_range' {α : Type*} [AddCommMonoid α] (N : ℕ) (f : ℕ → α) :
    ∑ j ∈ Finset.Icc 1 N, f j = ∑ k ∈ Finset.range N, f (k + 1) := by
  induction N with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ih]

private lemma deriv_deriv_comp_iota1_norm_le (φ : 𝓓(unitIntervalOpen, ℝ)) (t : ℝ) :
    |deriv (deriv fun s ↦ (φ : Vec1 → ℝ) (iota1CLM' s)) t| ≤
      ‖TauCeti.iteratedGradientTestFunction φ 1 (iota1CLM' t)‖ := by
  let ψ : ℝ → ℝ := fun s ↦ (φ : Vec1 → ℝ) (iota1CLM' s)
  have hι1 : ‖iota1CLM' 1‖ = 1 := by rw [iota1CLM'_apply, norm_toLp_fin1', abs_one]
  have hd1 : ∀ s : ℝ,
      HasDerivAt ψ ((TauCeti.iteratedGradientTestFunction φ 0 (iota1CLM' s)) 0) s := fun s ↦ by
    have hg := hasGradientAt_iff_hasFDerivAt.mp
      (φ.contDiff.differentiable (by simp) (iota1CLM' s)).hasGradientAt
    refine (hg.comp_hasDerivAt s iota1CLM'.hasDerivAt).congr_deriv ?_
    rw [TauCeti.iteratedGradientTestFunction_zero]
    change ⟪∇ (φ : Vec1 → ℝ) (iota1CLM' s), iota1CLM' 1⟫_ℝ = _
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one, iota1CLM'_apply]
    simp
  have hderiv1 : deriv ψ =
      fun s ↦ coord0CLM' (TauCeti.iteratedGradientTestFunction φ 0 (iota1CLM' s)) :=
    funext fun s ↦ (hd1 s).deriv
  have hd2 : HasDerivAt (deriv ψ)
      (coord0CLM' ((TauCeti.iteratedGradientTestFunction φ 1 (iota1CLM' t)) (iota1CLM' 1))) t := by
    rw [hderiv1]
    have hg0 : HasFDerivAt (TauCeti.iteratedGradientTestFunction φ 0)
        (TauCeti.iteratedGradientTestFunction φ 1 (iota1CLM' t)) (iota1CLM' t) := by
      rw [TauCeti.iteratedGradientTestFunction_succ]
      exact ((TauCeti.contDiff_iteratedGradientTestFunction φ 0).differentiable
        (by simp) (iota1CLM' t)).hasFDerivAt
    exact (coord0CLM'.hasFDerivAt.comp (iota1CLM' t) hg0).comp_hasDerivAt t iota1CLM'.hasDerivAt
  rw [hd2.deriv]
  calc |coord0CLM' ((TauCeti.iteratedGradientTestFunction φ 1 (iota1CLM' t)) (iota1CLM' 1))|
      ≤ ‖(TauCeti.iteratedGradientTestFunction φ 1 (iota1CLM' t)) (iota1CLM' 1)‖ := by
        change |((TauCeti.iteratedGradientTestFunction φ 1 (iota1CLM' t)) (iota1CLM' 1)) 0| ≤ _
        simpa using PiLp.norm_apply_le
          ((TauCeti.iteratedGradientTestFunction φ 1 (iota1CLM' t)) (iota1CLM' 1)) (0 : Fin 1)
    _ ≤ ‖TauCeti.iteratedGradientTestFunction φ 1 (iota1CLM' t)‖ * ‖iota1CLM' 1‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ = ‖TauCeti.iteratedGradientTestFunction φ 1 (iota1CLM' t)‖ := by rw [hι1, mul_one]

private lemma intervalIntegral_deriv_deriv_comp_le_wkpSeminorm (φ : 𝓓(unitIntervalOpen, ℝ)) :
    ∫ t in (0 : ℝ)..1, (deriv (deriv fun s ↦ (φ : Vec1 → ℝ) (iota1CLM' s)) t) ^ 2 ≤
      (wkpSeminorm 1 (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 φ)) ^ 2 := by
  let ψ : ℝ → ℝ := fun s ↦ (φ : Vec1 → ℝ) (iota1CLM' s)
  have hψ : ContDiff ℝ 2 ψ := (φ.contDiff.comp iota1CLM'.contDiff).of_le (by simp)
  have hInt1 : IntervalIntegrable (fun t ↦ (deriv (deriv ψ) t) ^ 2) volume 0 1 :=
    ((hψ.deriv'.continuous_deriv_one).pow 2).intervalIntegrable 0 1
  have hInt2 : IntervalIntegrable
      (fun t ↦ ‖TauCeti.iteratedGradientTestFunction φ 1 (iota1CLM' t)‖ ^ 2) volume 0 1 :=
    (((TauCeti.contDiff_iteratedGradientTestFunction φ 1).continuous.comp
      iota1CLM'.continuous).norm.pow 2).intervalIntegrable 0 1
  have hMono := intervalIntegral.integral_mono_on zero_le_one hInt1 hInt2 fun t _ ↦ by
    rw [← sq_abs (deriv (deriv ψ) t)]
    exact pow_le_pow_left₀ (abs_nonneg _) (deriv_deriv_comp_iota1_norm_le φ t) 2
  have hNormSq :
      (wkpSeminorm 1 (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 φ)) ^ 2 =
        ∫ t in (0 : ℝ)..1, ‖TauCeti.iteratedGradientTestFunction φ 1 (iota1CLM' t)‖ ^ 2 := by
    rw [wkpSeminorm_def, TauCeti.Wkp.iteratedGradient_ofTestFunctionₗ 1 φ,
      ← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq
        (TauCeti.iteratedGradientTestFunctionLp (mu := volume) 2 1 φ)]
    have hEqO : (∫ x in (unitIntervalOpen : Set Vec1),
          ‖TauCeti.iteratedGradientTestFunctionLp (mu := volume) 2 1 φ x‖ ^ 2) =
        ∫ x in (unitIntervalOpen : Set Vec1),
          ‖TauCeti.iteratedGradientTestFunction φ 1 (iota1CLM' (x 0))‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [TauCeti.iteratedGradientTestFunctionLp_apply_ae (mu := volume) 2 1 φ] with
        x hx
      have hxEq : iota1CLM' (x 0) = x := by ext i; rw [Subsingleton.elim i 0, iota1CLM'_apply]
      rw [hx, hxEq]
    rw [hEqO, setIntegral_unitIntervalOpen_eq_intervalIntegral
      (fun t ↦ ‖TauCeti.iteratedGradientTestFunction φ 1 (iota1CLM' t)‖ ^ 2)]
  exact hMono.trans_eq hNormSq.symm

/-- Case 2 finite element `H^1(0, 1)` test-function interpolation estimate (`C_FE = 2`) for the
full non-homogeneous `P_1` space `unitIntervalFullLagrangeFE N`. -/
theorem norm_ofTestFunction_sub_interpW1p_unitIntervalFull_le (N : ℕ)
    (φ : 𝓓(unitIntervalOpen, ℝ)) :
    ‖TauCeti.W1p.ofTestFunctionₗ volume unitIntervalOpen 2 φ -
        (unitIntervalFullLagrangeFE N).interpW1p isBounded_unitIntervalOpen
          (hasLipschitzBasisOn_unitIntervalFullLagrangeFE N) (φ : EuclideanSpace ℝ (Fin 1) → ℝ)‖ ≤
      2 * (1 / ((N : ℝ) + 1)) *
        wkpSeminorm 1 (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 φ) := by
  let h : ℝ := 1 / ((N : ℝ) + 1)
  have hh_pos : 0 < h := by positivity
  have hh_step : Real.uniformMeshStep 0 1 (N + 1) = h := by
    rw [Real.uniformMeshStep_def]; simp [h]
  have hh_le_one : h ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  let u1d : ℝ → ℝ := fun t ↦ (φ : Vec1 → ℝ) (iota1CLM' t)
  have hu1d_c2 : ContDiff ℝ 2 u1d := (φ.contDiff.comp iota1CLM'.contDiff).of_le (by simp)
  have hu1d0 : u1d 0 = 0 := by
    dsimp only [u1d]; rw [map_zero]; exact frontier_eq_zero_of_testFunction φ (by simp)
  have hu1d1 : u1d 1 = 0 := by
    dsimp only [u1d]; rw [iota1CLM'_apply]; exact frontier_eq_zero_of_testFunction φ (by simp)
  let err1d : ℝ → ℝ := fun t ↦ u1d t - Real.globalP1Interp 0 1 (N + 1) u1d t
  let errFun : Vec1 → ℝ := fun x ↦ err1d (x 0)
  have hInterpEq : ∀ x : Vec1,
      (unitIntervalFullLagrangeFE N).interp (φ : Vec1 → ℝ) x =
        Real.globalP1Interp 0 1 (N + 1) u1d (x 0) := fun x ↦ by
    have hsub := interp_unitIntervalFullLagrangeFE_sub N (φ : Vec1 → ℝ) x
    rw [frontier_eq_zero_of_testFunction φ (by simp),
      frontier_eq_zero_of_testFunction φ (by simp), zero_mul, zero_mul, add_zero,
      sub_eq_zero] at hsub
    rw [hsub, interp_unitIntervalLagrangeFE]
    congr 1; ext t; dsimp only [u1d]; rw [iota1CLM'_apply]
  have herrFun_eq : ∀ x : Vec1,
      errFun x = (φ : Vec1 → ℝ) x - (unitIntervalFullLagrangeFE N).interp (φ : Vec1 → ℝ) x :=
    fun x ↦ by
      have hxEq : iota1CLM' (x 0) = x := by ext i; rw [Subsingleton.elim i 0, iota1CLM'_apply]
      dsimp only [errFun, err1d, u1d]
      rw [hxEq, hInterpEq x]
  let K_err : ℝ≥0 := Real.toNNReal ((2 / ((N : ℝ) + 1)) *
    wkpSeminorm 1 (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := ⊤) 2 φ))
  have hLipErr : LipschitzOnWith K_err errFun (closure (unitIntervalOpen : Set Vec1)) := by
    have hneg := lipschitzOnWith_interp_unitIntervalFullLagrangeFE_sub_testFunction N φ
    rw [lipschitzOnWith_iff_dist_le_mul] at hneg ⊢
    intro x hx y hy
    rw [herrFun_eq x, herrFun_eq y, Real.dist_eq, show
        ((φ : Vec1 → ℝ) x - (unitIntervalFullLagrangeFE N).interp (φ : Vec1 → ℝ) x) -
          ((φ : Vec1 → ℝ) y - (unitIntervalFullLagrangeFE N).interp (φ : Vec1 → ℝ) y) =
        -(((unitIntervalFullLagrangeFE N).interp (φ : Vec1 → ℝ) x - (φ : Vec1 → ℝ) x) -
          ((unitIntervalFullLagrangeFE N).interp (φ : Vec1 → ℝ) y - (φ : Vec1 → ℝ) y)) by ring,
      abs_neg, ← Real.dist_eq]
    exact hneg x hx y hy
  have hLipErr1d : LipschitzOnWith K_err err1d (Ioo (0 : ℝ) 1) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro s hs t ht
    have hsC : iota1CLM' s ∈ closure (unitIntervalOpen : Set Vec1) := by
      rw [closure_unitIntervalOpen]; change (iota1CLM' s) 0 ∈ Icc 0 1
      rw [iota1CLM'_apply]; exact Ioo_subset_Icc_self hs
    have htC : iota1CLM' t ∈ closure (unitIntervalOpen : Set Vec1) := by
      rw [closure_unitIntervalOpen]; change (iota1CLM' t) 0 ∈ Icc 0 1
      rw [iota1CLM'_apply]; exact Ioo_subset_Icc_self ht
    have hdist := (lipschitzOnWith_iff_dist_le_mul.mp hLipErr) (iota1CLM' s) hsC (iota1CLM' t) htC
    have hs0 : (iota1CLM' s) 0 = s := by rw [iota1CLM'_apply]
    have ht0 : (iota1CLM' t) 0 = t := by rw [iota1CLM'_apply]
    have hde : dist (iota1CLM' s) (iota1CLM' t) = |s - t| := by
      rw [dist_eq_norm, ← map_sub, iota1CLM'_apply, norm_toLp_fin1']
    rwa [show errFun (iota1CLM' s) = err1d s by dsimp only [errFun]; rw [hs0],
      show errFun (iota1CLM' t) = err1d t by dsimp only [errFun]; rw [ht0], hde,
      ← Real.dist_eq] at hdist
  let g1d : ℝ → ℝ := (Ioo (0 : ℝ) 1).indicator (deriv err1d)
  have hg1d_meas : Measurable g1d := (measurable_deriv err1d).indicator measurableSet_Ioo
  have hg1d_bdd : ∀ t : ℝ, |g1d t| ≤ (K_err : ℝ) := fun t ↦ by
    by_cases ht : t ∈ Ioo (0 : ℝ) 1
    · dsimp only [g1d]; rw [Set.indicator_of_mem ht]
      simpa [Real.norm_eq_abs] using
        norm_deriv_le_of_lipschitzOn (isOpen_Ioo.mem_nhds ht) hLipErr1d
    · dsimp only [g1d]; rw [Set.indicator_of_notMem ht, abs_zero]; exact K_err.coe_nonneg
  let gVec : Vec1 → Vec1 := fun x ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ g1d (x 0))
  have hfin : IsFiniteMeasure (volume.restrict (unitIntervalOpen : Set Vec1)) :=
    ⟨by rw [Measure.restrict_apply_univ, volume_unitIntervalOpen]; exact ENNReal.one_lt_top⟩
  have hmemU : MemLp errFun 2 (volume.restrict (unitIntervalOpen : Set Vec1)) :=
    ContinuousOn.memLp_restrict_of_subset_isCompact hLipErr.continuousOn
      isBounded_unitIntervalOpen.isCompact_closure unitIntervalOpen.isOpen.measurableSet
      subset_closure 2
  have hgMeas : Measurable gVec :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).measurable.comp
      (Measurable.of_eval fun _ ↦ hg1d_meas.comp coord0CLM'.measurable)
  have hmemG : MemLp gVec 2 (volume.restrict (unitIntervalOpen : Set Vec1)) :=
    MemLp.of_bound hgMeas.aestronglyMeasurable (K_err : ℝ) <|
      Filter.Eventually.of_forall fun x ↦ (norm_toLp_fin1' (g1d (x 0))).trans_le (hg1d_bdd (x 0))
  let nodeSet : Set ℝ := Set.range fun k : Fin (N + 2) ↦ Real.uniformMeshNode 0 1 (N + 1) k.1
  have hnull : (volume : Measure Vec1) {x : Vec1 | x 0 ∈ nodeSet} = 0 := by
    have hFin : Set.Finite nodeSet := Set.finite_range _
    have hpre : {x : Vec1 | x 0 ∈ nodeSet} = euclid1EquivReal' ⁻¹' nodeSet := rfl
    rw [hpre, measurePreserving_euclid1EquivReal'.measure_preimage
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
  have hcellDeriv : ∀ (j : ℕ), 1 ≤ j → j ≤ N + 1 → ∀ t ∈
      Ioo (Real.uniformMeshNode 0 1 (N + 1) (j - 1)) (Real.uniformMeshNode 0 1 (N + 1) j),
      HasDerivAt err1d
        (deriv u1d t - (u1d (Real.uniformMeshNode 0 1 (N + 1) j) -
          u1d (Real.uniformMeshNode 0 1 (N + 1) (j - 1))) / h) t := fun j hj1 hjN t ht ↦ by
    have hloc : HasDerivAt (Real.globalP1Interp 0 1 (N + 1) u1d)
        ((u1d (Real.uniformMeshNode 0 1 (N + 1) j) -
          u1d (Real.uniformMeshNode 0 1 (N + 1) (j - 1))) / h) t := by
      have hev : Real.globalP1Interp 0 1 (N + 1) u1d =ᶠ[𝓝 t]
          Real.endpointLinearInterp (Real.uniformMeshNode 0 1 (N + 1) (j - 1))
            (Real.uniformMeshNode 0 1 (N + 1) j) u1d :=
        Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦
          Real.globalP1Interp_eq_endpointLinearInterp zero_lt_one (Nat.succ_pos N) hu1d0 hu1d1
            hj1 hjN (Ioo_subset_Icc_self hs)
      refine ((Real.hasDerivAt_endpointLinearInterp _ _ u1d t).congr_of_eventuallyEq
        hev).congr_deriv ?_
      rw [Real.uniformMeshNode_sub_pred 0 1 (N + 1) hj1, hh_step]
    exact ((hu1d_c2.of_le one_le_two).differentiable one_ne_zero t).hasDerivAt.sub hloc
  have haeDeriv : ∀ᵐ x : Vec1 ∂volume, x ∈ unitIntervalOpen →
      HasFDerivAt errFun (innerSL ℝ (gVec x)) x := by
    filter_upwards [compl_mem_ae_iff.mpr hnull] with x hxNotN hxO
    obtain ⟨j, hj1, hjN, hjI⟩ := hcellOfIoo (x 0) hxO hxNotN
    have hd := hcellDeriv j hj1 hjN (x 0) hjI
    have hx0 : x 0 ∈ Ioo (0 : ℝ) 1 := hxO
    have hgEq : g1d (x 0) = deriv err1d (x 0) := Set.indicator_of_mem hx0 (deriv err1d)
    rw [← hd.deriv, ← hgEq] at hd
    refine (hd.comp_hasFDerivAt x coord0CLM'.hasFDerivAt).congr_fderiv ?_
    ext w; change g1d (x 0) * w 0 = ⟪gVec x, w⟫_ℝ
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
    TauCeti.W1p.ofTestFunctionₗ volume unitIntervalOpen 2 φ -
      (unitIntervalFullLagrangeFE N).interpW1p isBounded_unitIntervalOpen
        (hasLipschitzBasisOn_unitIntervalFullLagrangeFE N) (φ : Vec1 → ℝ)
  have hwEq : diffW1p = wModel := by
    apply TauCeti.W1p.ext_value; apply Lp.ext
    have hsub : TauCeti.W1p.value diffW1p =
        TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume unitIntervalOpen 2 φ) -
          TauCeti.W1p.value ((unitIntervalFullLagrangeFE N).interpW1p isBounded_unitIntervalOpen
            (hasLipschitzBasisOn_unitIntervalFullLagrangeFE N) (φ : Vec1 → ℝ)) := by
      dsimp only [diffW1p]
      rw [← TauCeti.W1p.valueL_apply, map_sub, TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply]
    rw [hsub, TauCeti.W1p.value_ofTestFunctionₗ]
    filter_upwards [Lp.coeFn_sub (TauCeti.testFunctionLp (mu := volume) 2 φ)
        (TauCeti.W1p.value ((unitIntervalFullLagrangeFE N).interpW1p isBounded_unitIntervalOpen
          (hasLipschitzBasisOn_unitIntervalFullLagrangeFE N) (φ : Vec1 → ℝ))),
      TauCeti.testFunctionLp_apply_ae (mu := volume) 2 φ,
      (unitIntervalFullLagrangeFE N).value_interpW1p_ae isBounded_unitIntervalOpen
        (hasLipschitzBasisOn_unitIntervalFullLagrangeFE N) (φ : Vec1 → ℝ),
      show (TauCeti.W1p.value wModel : Vec1 → ℝ)
          =ᵐ[volume.restrict (unitIntervalOpen : Set Vec1)] errFun by
        dsimp only [wModel]; rw [TauCeti.W1p.value_mk]; exact hmemU.coeFn_toLp] with
      x hs h1 h2 h3
    rw [hs, Pi.sub_apply, h1, h2, ← herrFun_eq x, h3]
  have hValSq : ‖TauCeti.W1p.value diffW1p‖ ^ 2 ≤
      h ^ 4 * ∫ t in (0 : ℝ)..1, (deriv (deriv u1d) t) ^ 2 := by
    rw [hwEq]; dsimp only [wModel]; rw [TauCeti.W1p.value_mk,
      ← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq (hmemU.toLp errFun)]
    have hIntEq : (∫ x in (unitIntervalOpen : Set Vec1), ‖(hmemU.toLp errFun) x‖ ^ 2) =
        ∫ t in (0 : ℝ)..1, (err1d t) ^ 2 := by
      rw [← setIntegral_unitIntervalOpen_eq_intervalIntegral (fun t ↦ (err1d t) ^ 2)]
      refine integral_congr_ae ?_
      filter_upwards [hmemU.coeFn_toLp] with x hx
      rw [hx, Real.norm_eq_abs, sq_abs]
    rw [hIntEq, ← hh_step]
    exact Real.intervalIntegral_sub_globalP1Interp_sq_le zero_lt_one (Nat.succ_pos N) hu1d_c2
      hu1d0 hu1d1
  have hGradSq : ‖TauCeti.W1p.gradient diffW1p‖ ^ 2 ≤
      h ^ 2 * ∫ t in (0 : ℝ)..1, (deriv (deriv u1d) t) ^ 2 := by
    rw [hwEq]; dsimp only [wModel]; rw [TauCeti.W1p.gradient_mk,
      ← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq (hmemG.toLp gVec)]
    have hIntEq : (∫ x in (unitIntervalOpen : Set Vec1), ‖(hmemG.toLp gVec) x‖ ^ 2) =
        ∫ t in (0 : ℝ)..1, (g1d t) ^ 2 := by
      rw [← setIntegral_unitIntervalOpen_eq_intervalIntegral (fun t ↦ (g1d t) ^ 2)]
      refine integral_congr_ae ?_
      filter_upwards [hmemG.coeFn_toLp] with x hx
      rw [hx, norm_toLp_fin1', sq_abs]
    have hg1dSq_int01 : IntervalIntegrable (fun t ↦ (g1d t) ^ 2) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,
        integrableOn_Ioc_iff_integrableOn_Ioo]
      have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
      exact (MemLp.of_bound (μ := volume.restrict (Ioo (0 : ℝ) 1)) hg1d_meas.aestronglyMeasurable
        (K_err : ℝ) (Filter.Eventually.of_forall fun t ↦
          (Real.norm_eq_abs _).trans_le (hg1d_bdd t))).integrable_sq
    have hSplit : ∫ t in (0 : ℝ)..1, (g1d t) ^ 2 =
        ∑ j ∈ Finset.Icc 1 (N + 1),
          ∫ t in Real.uniformMeshNode 0 1 (N + 1) (j - 1)..
            Real.uniformMeshNode 0 1 (N + 1) j, (g1d t) ^ 2 := by
      rw [sum_Icc_one_eq_sum_range']
      simp only [Nat.add_sub_cancel]
      symm
      refine (intervalIntegral.sum_integral_adjacent_intervals fun k hk ↦ ?_).trans ?_
      · have hk1 : Real.uniformMeshNode 0 1 (N + 1) k ∈ uIcc (0 : ℝ) 1 := by
          rw [uIcc_of_le zero_le_one]
          exact ⟨(Real.uniformMeshNode_zero 0 1 (N + 1)).symm.trans_le
              (Real.uniformMeshNode_mono zero_le_one (N + 1) (Nat.zero_le k)),
            (Real.uniformMeshNode_mono zero_le_one (N + 1) (by omega)).trans_eq
              (Real.uniformMeshNode_self 0 1 (Nat.succ_ne_zero N))⟩
        have hk2 : Real.uniformMeshNode 0 1 (N + 1) (k + 1) ∈ uIcc (0 : ℝ) 1 := by
          rw [uIcc_of_le zero_le_one]
          exact ⟨(Real.uniformMeshNode_zero 0 1 (N + 1)).symm.trans_le
              (Real.uniformMeshNode_mono zero_le_one (N + 1) (Nat.zero_le (k + 1))),
            (Real.uniformMeshNode_mono zero_le_one (N + 1) (by omega)).trans_eq
              (Real.uniformMeshNode_self 0 1 (Nat.succ_ne_zero N))⟩
        exact hg1dSq_int01.mono_set (uIcc_subset_uIcc hk1 hk2)
      · rw [Real.uniformMeshNode_zero, Real.uniformMeshNode_self 0 1 (Nat.succ_ne_zero N)]
    have hCellCongr : ∀ j ∈ Finset.Icc 1 (N + 1),
        (∫ t in Real.uniformMeshNode 0 1 (N + 1) (j - 1)..
            Real.uniformMeshNode 0 1 (N + 1) j, (g1d t) ^ 2) =
          ∫ t in Real.uniformMeshNode 0 1 (N + 1) (j - 1)..
            Real.uniformMeshNode 0 1 (N + 1) j,
            (deriv u1d t - (u1d (Real.uniformMeshNode 0 1 (N + 1) j) -
              u1d (Real.uniformMeshNode 0 1 (N + 1) (j - 1))) / h) ^ 2 := fun j hj ↦ by
      rw [Finset.mem_Icc] at hj
      have hle : Real.uniformMeshNode 0 1 (N + 1) (j - 1) ≤
          Real.uniformMeshNode 0 1 (N + 1) j :=
        Real.uniformMeshNode_mono zero_le_one (N + 1) (by omega)
      rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_ae measurableSet_Ioo (Filter.Eventually.of_forall fun t ht ↦ ?_)
      have ht01 : t ∈ Ioo (0 : ℝ) 1 :=
        ⟨(Real.uniformMeshNode_zero 0 1 (N + 1)).symm.trans_le
            (Real.uniformMeshNode_mono zero_le_one (N + 1) (Nat.zero_le _)) |>.trans_lt ht.1,
          ht.2.trans_le ((Real.uniformMeshNode_mono zero_le_one (N + 1) hj.2).trans_eq
            (Real.uniformMeshNode_self 0 1 (Nat.succ_ne_zero N)))⟩
      have hd := hcellDeriv j hj.1 hj.2 t ht
      have hg : g1d t = deriv err1d t := Set.indicator_of_mem ht01 _
      rw [hg, hd.deriv]
    rw [hIntEq, hSplit, Finset.sum_congr rfl hCellCongr, ← hh_step]
    exact Real.sum_intervalIntegral_deriv_sub_globalP1Interp_sq_le zero_lt_one (Nat.succ_pos N)
      hu1d_c2
  have hS2 : ∫ t in (0 : ℝ)..1, (deriv (deriv u1d) t) ^ 2 ≤
      (wkpSeminorm 1 (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 φ)) ^ 2 :=
    intervalIntegral_deriv_deriv_comp_le_wkpSeminorm φ
  have hSq : ‖diffW1p‖ ^ 2 ≤
      (2 * h * wkpSeminorm 1 (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 φ)) ^ 2 := by
    have h4le2 : h ^ 4 ≤ h ^ 2 := by
      rw [show h ^ 4 = h ^ 2 * h ^ 2 by ring]
      exact mul_le_of_le_one_right (sq_nonneg h)
        (by nlinarith [hh_pos, hh_le_one])
    have hIntNn : 0 ≤ ∫ t in (0 : ℝ)..1, (deriv (deriv u1d) t) ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
    rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
    have h1 : ‖TauCeti.W1p.value diffW1p‖ ^ 2 + ‖TauCeti.W1p.gradient diffW1p‖ ^ 2 ≤
        (h ^ 4 + h ^ 2) * ∫ t in (0 : ℝ)..1, (deriv (deriv u1d) t) ^ 2 := by
      linarith [hValSq, hGradSq]
    have h2 : (h ^ 4 + h ^ 2) * ∫ t in (0 : ℝ)..1, (deriv (deriv u1d) t) ^ 2 ≤
        (4 * h ^ 2) *
          (wkpSeminorm 1 (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 φ)) ^ 2 :=
      mul_le_mul (by linarith [sq_nonneg h]) hS2 hIntNn (by positivity)
    exact (h1.trans h2).trans_eq (by ring)
  have hrt := Real.sqrt_le_sqrt hSq
  have hCnn : 0 ≤
      2 * h * wkpSeminorm 1 (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 φ) := by
    rw [wkpSeminorm_def]; exact mul_nonneg (mul_nonneg (by norm_num) hh_pos.le) (norm_nonneg _)
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hCnn] at hrt

/-- Boundary nodal cut-off inverse estimate (`C_bdry = 4`) between `unitIntervalFullLagrangeFE N`
and `unitIntervalLagrangeFE N`. -/
theorem hasBoundaryCutoffBound_unitInterval (N : ℕ) :
    HasBoundaryCutoffBound isBounded_unitIntervalOpen (unitIntervalFullLagrangeFE N)
      (hasLipschitzBasisOn_unitIntervalFullLagrangeFE N) (unitIntervalLagrangeFE N)
      (hasLipschitzBasisOn_unitIntervalLagrangeFE N) (1 / ((N : ℝ) + 1)) 4 := by
  rw [hasBoundaryCutoffBound_iff]
  exact ⟨by norm_num, fun _ _ _ _ hB ↦ norm_interpW1p_unitIntervalFullLagrangeFE_sub_le N hB⟩

/-- Coherent Case 2 `W^{1,\infty}` ReLU test-function approximation for `unitIntervalReluFamily`
on `unitIntervalOpen = (0, 1)`. -/
theorem hasCoherentLipNNTestApprox_unitIntervalReluFamily :
    HasCoherentLipNNTestApprox unitIntervalOpen unitIntervalReluFamily
      (fun ℓ : ℕ ↦ (2 : ℝ) / ((ℓ : ℝ) + 2) ^ 2)
      (fun ℓ : ℕ ↦ (1 : ℝ) / ((ℓ : ℝ) + 2) ^ 4) := by
  rw [hasCoherentLipNNTestApprox_iff]
  have hRate2 : Filter.Tendsto (fun ℓ : ℕ ↦ (2 : ℝ) / ((ℓ : ℝ) + 2) ^ 2) Filter.atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ by positivity) (fun ℓ ↦ ?_) tendsto_unitIntervalReluRate
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have hRate4 : Filter.Tendsto (fun ℓ : ℕ ↦ (1 : ℝ) / ((ℓ : ℝ) + 2) ^ 4) Filter.atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ by positivity) (fun ℓ ↦ ?_) tendsto_unitIntervalReluRate
    have hpow : ((ℓ : ℝ) + 2) ^ 2 ≤ ((ℓ : ℝ) + 2) ^ 4 :=
      pow_le_pow_right₀ (by linarith) (by decide)
    exact (div_le_div_of_nonneg_left zero_le_one (by positivity) hpow).trans
      (div_le_div_of_nonneg_right (by norm_num) (by positivity))
  refine ⟨hRate2, hRate4, fun φ ↦ ?_⟩
  obtain ⟨g, _, hSpec⟩ := exists_relu_w1inf_approx_testFunction φ
  let C₂ := wkpSeminorm 1 (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := ⊤) 2 φ)
  have hC₂ : 0 ≤ C₂ := by dsimp only [C₂]; rw [wkpSeminorm_def]; exact norm_nonneg _
  refine ⟨g, fun ℓ ↦ Real.toNNReal ((2 / ((ℓ : ℝ) + 2) ^ 2) * C₂), fun ℓ ↦ ?_⟩
  refine ⟨(hSpec ℓ).1, (hSpec ℓ).2.2.2.2.1, ?_, (hSpec ℓ).2.2.2.1⟩
  rw [Real.coe_toNNReal _ (by positivity)]

/-- Parameter-free 1D joint non-vacuity witness for Theorem 2.1 (`\label{Thrm:Gamma_funct}`) Case 2
using 2-layer ReLU networks `unitIntervalReluFamily` and 1D `P_1` Clément quasi-interpolation. -/
theorem theorem_convergence_of_discrete_minimizers_case2_unitIntervalWitness :
    ∃ uSeq : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ,
      (∀ ℓ, IsFEDeepRitzMinimizer isBounded_unitIntervalOpen (unitIntervalLagrangeFE (ℓ + 1))
        (hasLipschitzBasisOn_unitIntervalLagrangeFE (ℓ + 1)) unitIntervalForcingFun
        (unitIntervalReluFamily ℓ) (uSeq ℓ)) ∧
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
    (exists_isFEDeepRitzMinimizer_unitIntervalReluFamily ℓ unitIntervalForcingFun).choose
  have hMin : ∀ ℓ, IsFEDeepRitzMinimizer isBounded_unitIntervalOpen (unitIntervalLagrangeFE (ℓ + 1))
      (hasLipschitzBasisOn_unitIntervalLagrangeFE (ℓ + 1)) unitIntervalForcingFun
      (unitIntervalReluFamily ℓ) (uSeq ℓ) := fun ℓ ↦
    (exists_isFEDeepRitzMinimizer_unitIntervalReluFamily ℓ unitIntervalForcingFun).choose_spec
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
  have hMeshNN : ∀ ℓ : ℕ,
      (hStep ℓ) ^ (-(1 / 2 : ℝ)) * ((1 : ℝ) / ((ℓ : ℝ) + 2) ^ 4) ^ (1 - 2 * (1 / 4 : ℝ)) ≤
        (1 : ℝ) := fun ℓ ↦ by
    let x : ℝ := (ℓ : ℝ) + 2
    have hx1 : 1 ≤ x := by dsimp only [x]; linarith
    have hx0 : 0 < x := by positivity
    have h1 : (1 / x) ^ (-(1 / 2 : ℝ)) = x ^ (1 / 2 : ℝ) := by
      rw [one_div, Real.inv_rpow hx0.le, ← Real.rpow_neg hx0.le, neg_neg]
    have h2 : (1 / x ^ 4) ^ (1 - 2 * (1 / 4 : ℝ)) = x ^ (-2 : ℝ) := by
      rw [show (1 : ℝ) - 2 * (1 / 4 : ℝ) = 1 / 2 by norm_num, one_div,
        Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hx0.le,
        ← Real.rpow_neg hx0.le]; norm_num
    change (1 / x) ^ (-(1 / 2 : ℝ)) * (1 / x ^ 4) ^ (1 - 2 * (1 / 4 : ℝ)) ≤ 1
    rw [h1, h2, ← Real.rpow_add hx0, show (1 / 2 : ℝ) + (-2 : ℝ) = -(3 / 2 : ℝ) by norm_num]
    exact Real.rpow_le_one_of_one_le_of_nonpos hx1 (by norm_num)
  have hConv := theorem_convergence_of_discrete_minimizers_case2
    isBounded_unitIntervalOpen
    (fun ℓ ↦ unitIntervalFullLagrangeFE (ℓ + 1))
    (fun ℓ ↦ hasLipschitzBasisOn_unitIntervalFullLagrangeFE (ℓ + 1))
    (fun ℓ ↦ unitIntervalFullNodalSupport (ℓ + 1))
    (fun ℓ ↦ unitIntervalFullCellCover (ℓ + 1))
    (fun ℓ _ _ hh ↦ norm_clementInterpW1p_unitIntervalFull_le (ℓ + 1) hh)
    (fun ℓ ↦ unitIntervalLagrangeFE (ℓ + 1))
    (fun ℓ ↦ hasLipschitzBasisOn_unitIntervalLagrangeFE (ℓ + 1))
    (fun ℓ ↦ vanishesOnFrontier_unitIntervalLagrangeFE (ℓ + 1))
    (fun ℓ ↦ hasNodalL1ToL2Bound_unitIntervalLagrangeFE (ℓ + 1))
    (fun ℓ ↦ unitIntervalNodalSupport (ℓ + 1))
    (fun ℓ i ↦ diam_unitIntervalNodalSupport_le (ℓ + 1) i)
    hDiamTend
    hhStepPos
    hhStep0
    (fun _ ↦ by positivity)
    (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num : (1 / 4 : ℝ) < 1 / 2)
    hMeshNN
    hasCoherentLipNNTestApprox_unitIntervalReluFamily
    (fun ℓ φ ↦ (norm_ofTestFunction_sub_interpW1p_unitIntervalFull_le (ℓ + 1) φ).trans_eq
      (by rw [hhStepEq ℓ]))
    (fun ℓ ↦ hhStepEq ℓ ▸ hasBoundaryCutoffBound_unitInterval (ℓ + 1))
    contDiff_unitIntervalForcingFun.continuous.continuousOn
    coeFn_unitIntervalForcingLp_ae
    isWeakSolutionDirichlet_unitIntervalExactW1p0
    hMin
  exact ⟨uSeq, hMin, hConv.1, hConv.2.1, hConv.2.2⟩

end Papers.arxiv_2409_08362
