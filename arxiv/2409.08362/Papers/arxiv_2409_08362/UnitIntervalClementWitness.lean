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
public import Papers.arxiv_2409_08362.UnitIntervalEndToEnd

import PaperLib.NumericalAnalysis.FiniteElement.BrambleHilbert
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Concrete 1D Clément Nodal Support, Cell Cover, and H¹ Stability

Concrete 1D finite-element verification on `unitIntervalOpen = (0, 1)` for the Clément stability
ingredients of Theorem 2.1 Case 2 (`\label{Thrm:Gamma_funct}`) in Section 2.2 of
`DeepRitz_FE.tex` (`arXiv:2409.08362v4`):

- `unitIntervalFullNodalSupport` and `unitIntervalFullCellCover`: nodal patch family and cell
  cover on `(0, 1)` for `unitIntervalFullLagrangeFE N`.
- `norm_clementInterpW1p_unitIntervalFull_le`: explicit uniform `H^1(0, 1)` Clément stability
  bound (`C_Clem = 4`) using the 1D weak-line-derivative fundamental theorem of calculus.

The Case 2 `H^2 \to H^1` Bramble–Hilbert bound, boundary cut-off, `W^{1,\infty}` ReLU test
approximation, and parameter-free joint witnesses for Case 1, Case 2, and general elliptic
convergence live in `UnitIntervalCase2Witness.lean`, `JointNonVacuityWitnesses.lean`, and
`UnitIntervalEllipticWitness.lean`.

## Main declarations

- `unitIntervalFullNodalSupport`, `unitIntervalFullCellCover`
- `norm_clementInterpW1p_unitIntervalFull_le`

## Source correspondence

- Clément stability ingredient for Theorem 2.1 (`\label{Thrm:Gamma_funct}`, Case 2 ReLU/Clément)
  in Section 2.2 of `DeepRitz_FE.tex`.
-/

public section

namespace Papers.arxiv_2409_08362

open MeasureTheory Set Filter TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Matrix NNReal Topology

private abbrev Vec1 := EuclideanSpace ℝ (Fin 1)

private lemma dist_euclid1_eq (x y : Vec1) : dist x y = |x 0 - y 0| := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_one]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

private lemma norm_toLp1_eq (c : ℝ) : ‖(WithLp.toLp 2 (fun _ : Fin 1 ↦ c) : Vec1)‖ = |c| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]; simp [Real.sqrt_sq_eq_abs]

private noncomputable def euclid1EquivReal : Vec1 ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private lemma measurePreserving_euclid1EquivReal :
    MeasurePreserving euclid1EquivReal (volume : Measure Vec1) volume :=
  (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))

private lemma measure_euclid1_preimage_Icc (a b : ℝ) :
    (volume : Measure Vec1) {x : Vec1 | x 0 ∈ Icc a b} = ENNReal.ofReal (b - a) := by
  change volume (euclid1EquivReal ⁻¹' Icc a b) = ENNReal.ofReal (b - a)
  rw [measurePreserving_euclid1EquivReal.measure_preimage measurableSet_Icc.nullMeasurableSet,
    Real.volume_Icc]

private lemma measure_euclid1_preimage_Ioo (a b : ℝ) :
    (volume : Measure Vec1) {x : Vec1 | x 0 ∈ Ioo a b} = ENNReal.ofReal (b - a) := by
  change volume (euclid1EquivReal ⁻¹' Ioo a b) = ENNReal.ofReal (b - a)
  rw [measurePreserving_euclid1EquivReal.measure_preimage measurableSet_Ioo.nullMeasurableSet,
    Real.volume_Ioo]

private lemma uniformMeshNode_unit (N r : ℕ) :
    Real.uniformMeshNode 0 1 (N + 1) r = (r : ℝ) / ((N : ℝ) + 1) := by
  rw [Real.uniformMeshNode_def, Real.uniformMeshStep_def]
  simp [div_eq_mul_inv]

/-! ### 1. Full 1D P₁ Nodal Support Family and Cell Cover -/

section FullNodalAndCellCover

/-- Nodal support patches for `unitIntervalFullLagrangeFE N`:
`K_j = [x_{j-1}, x_{\min(j+1, N+1)}]` for `j : Fin (N + 2)`. -/
noncomputable def unitIntervalFullNodalSupport (N : ℕ) :
    NodalSupportFamily (unitIntervalFullLagrangeFE N) unitIntervalOpen where
  supp j := {x : Vec1 |
    x 0 ∈ Icc (Real.uniformMeshNode 0 1 (N + 1) (j.1 - 1))
      (Real.uniformMeshNode 0 1 (N + 1) (min (j.1 + 1) (N + 1)))}
  dof_mem j := by
    simp only [Set.mem_ofPred_eq, unitIntervalFullLagrangeFE_dofNode, mem_Icc]
    exact ⟨Real.uniformMeshNode_mono zero_le_one (N + 1) (Nat.sub_le j.1 1),
      Real.uniformMeshNode_mono zero_le_one (N + 1) (le_min (Nat.le_succ j.1) (by omega))⟩
  supp_subset j x hx := by
    rw [closure_unitIntervalOpen]
    change x 0 ∈ Icc (0 : ℝ) 1
    have h0 : (0 : ℝ) ≤ Real.uniformMeshNode 0 1 (N + 1) (j.1 - 1) :=
      (Real.uniformMeshNode_zero 0 1 (N + 1)).symm.trans_le
        (Real.uniformMeshNode_mono zero_le_one (N + 1) (Nat.zero_le _))
    have h1 : Real.uniformMeshNode 0 1 (N + 1) (min (j.1 + 1) (N + 1)) ≤ 1 :=
      (Real.uniformMeshNode_mono zero_le_one (N + 1) (min_le_right _ _)).trans_eq
        (Real.uniformMeshNode_self 0 1 (Nat.succ_ne_zero N))
    exact ⟨h0.trans hx.1, hx.2.trans h1⟩
  eq_zero_of_not_mem j x _ hx := by
    rw [unitIntervalFullLagrangeFE_basis]
    have hnot : ¬ (Real.uniformMeshNode 0 1 (N + 1) (j.1 - 1) ≤ x 0 ∧
        x 0 ≤ Real.uniformMeshNode 0 1 (N + 1) (min (j.1 + 1) (N + 1))) := hx
    rw [not_and_or] at hnot
    rcases hnot with hL | hR
    · by_cases hj0 : j.1 = 0
      · rw [hj0, Nat.zero_sub, Real.uniformMeshNode_zero] at hL
        have hx0 : 0 < x 0 := ‹x ∈ (unitIntervalOpen : Set Vec1)›.1
        exact absurd hx0.le hL
      · refine Real.hatBasisFun_eq_zero_of_le_pred zero_lt_one (Nat.succ_pos N) (by omega) ?_
        exact (not_le.mp hL).le
    · by_cases hjtop : j.1 + 1 ≤ N + 1
      · rw [min_eq_left hjtop] at hR
        exact Real.hatBasisFun_eq_zero_of_succ_le zero_lt_one (Nat.succ_pos N) j.1
          (not_le.mp hR).le
      · have hjEq : j.1 = N + 1 := by omega
        rw [min_eq_right (by omega : N + 1 ≤ j.1 + 1),
          Real.uniformMeshNode_self 0 1 (Nat.succ_ne_zero N)] at hR
        have hx1 : x 0 < 1 := ‹x ∈ (unitIntervalOpen : Set Vec1)›.2
        exact absurd hx1.le hR

private lemma measurableSet_unitIntervalFullNodalSupport (N : ℕ) (j : Fin (N + 2)) :
    MeasurableSet ((unitIntervalFullNodalSupport N).supp j) :=
  measurableSet_Icc.preimage (PiLp.continuous_apply 2 _ (0 : Fin 1)).measurable

private lemma diam_unitIntervalFullNodalSupport_le (N : ℕ) (j : Fin (N + 2)) :
    Metric.diam ((unitIntervalFullNodalSupport N).supp j) ≤ 2 / ((N : ℝ) + 1) := by
  refine Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy ↦ ?_
  have hxL : Real.uniformMeshNode 0 1 (N + 1) (j.1 - 1) =
      ((j.1 - 1 : ℕ) : ℝ) / ((N : ℝ) + 1) := uniformMeshNode_unit N _
  have hxR : Real.uniformMeshNode 0 1 (N + 1) (min (j.1 + 1) (N + 1)) =
      ((min (j.1 + 1) (N + 1) : ℕ) : ℝ) / ((N : ℝ) + 1) := uniformMeshNode_unit N _
  have hDiffNat : min (j.1 + 1) (N + 1) - (j.1 - 1) ≤ 2 := by omega
  have hLeNat : j.1 - 1 ≤ min (j.1 + 1) (N + 1) := by omega
  have hwidth : Real.uniformMeshNode 0 1 (N + 1) (min (j.1 + 1) (N + 1)) -
      Real.uniformMeshNode 0 1 (N + 1) (j.1 - 1) ≤ 2 / ((N : ℝ) + 1) := by
    rw [hxL, hxR, ← sub_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hcast : ((min (j.1 + 1) (N + 1) : ℕ) : ℝ) - ((j.1 - 1 : ℕ) : ℝ) =
        ((min (j.1 + 1) (N + 1) - (j.1 - 1) : ℕ) : ℝ) := by
      rw [Nat.cast_sub hLeNat]
    rw [hcast]
    exact_mod_cast hDiffNat
  rw [dist_euclid1_eq, abs_le]
  exact ⟨by linarith [hx.1, hy.2, hwidth], by linarith [hx.2, hy.1, hwidth]⟩

private lemma measure_unitIntervalFullNodalSupport_ge (N : ℕ) (j : Fin (N + 2)) :
    1 / ((N : ℝ) + 1) ≤ (volume ((unitIntervalFullNodalSupport N).supp j)).toReal := by
  have hle : j.1 - 1 ≤ min (j.1 + 1) (N + 1) := by omega
  have hstep : 1 ≤ min (j.1 + 1) (N + 1) - (j.1 - 1) := by omega
  have hmono := Real.uniformMeshNode_mono zero_le_one (N + 1) hle
  rw [show (unitIntervalFullNodalSupport N).supp j =
      {x : Vec1 | x 0 ∈ Icc (Real.uniformMeshNode 0 1 (N + 1) (j.1 - 1))
        (Real.uniformMeshNode 0 1 (N + 1) (min (j.1 + 1) (N + 1)))} from rfl,
    measure_euclid1_preimage_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hmono),
    uniformMeshNode_unit, uniformMeshNode_unit, ← sub_div, ← Nat.cast_sub hle]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hstep) (by positivity)

private lemma unitIntervalFullNodalSupport_volume_pos (N : ℕ) (j : Fin (N + 2)) :
    0 < volume ((unitIntervalFullNodalSupport N).supp j) := by
  have htoReal : 0 < (volume ((unitIntervalFullNodalSupport N).supp j)).toReal :=
    lt_of_lt_of_le (by positivity) (measure_unitIntervalFullNodalSupport_ge N j)
  exact (ENNReal.toReal_pos_iff.mp htoReal).1

private def unitCellSet (N : ℕ) (e : Fin (N + 1)) : Set Vec1 :=
  {x : Vec1 | x 0 ∈ Ioo (Real.uniformMeshNode 0 1 (N + 1) e.1)
    (Real.uniformMeshNode 0 1 (N + 1) (e.1 + 1))}

private def unitCellOpens (N : ℕ) (e : Fin (N + 1)) : Opens Vec1 where
  carrier := unitCellSet N e
  is_open' := isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ (0 : Fin 1))

private lemma unitCellOpens_le (N : ℕ) (e : Fin (N + 1)) :
    unitCellOpens N e ≤ unitIntervalOpen := fun x hx ↦ by
  have hx' : x 0 ∈ Ioo (Real.uniformMeshNode 0 1 (N + 1) e.1)
      (Real.uniformMeshNode 0 1 (N + 1) (e.1 + 1)) := hx
  have h0 : (0 : ℝ) ≤ Real.uniformMeshNode 0 1 (N + 1) e.1 :=
    (Real.uniformMeshNode_zero 0 1 (N + 1)).symm.trans_le
      (Real.uniformMeshNode_mono zero_le_one (N + 1) (Nat.zero_le _))
  have h1 : Real.uniformMeshNode 0 1 (N + 1) (e.1 + 1) ≤ 1 :=
    (Real.uniformMeshNode_mono zero_le_one (N + 1) (Nat.succ_le_of_lt e.isLt)).trans_eq
      (Real.uniformMeshNode_self 0 1 (Nat.succ_ne_zero N))
  exact ⟨h0.trans_lt hx'.1, hx'.2.trans_le h1⟩

private lemma measure_unitCellSet (N : ℕ) (e : Fin (N + 1)) :
    (volume (unitCellSet N e)).toReal = 1 / ((N : ℝ) + 1) := by
  have hdiff : Real.uniformMeshNode 0 1 (N + 1) (e.1 + 1) -
      Real.uniformMeshNode 0 1 (N + 1) e.1 = 1 / ((N : ℝ) + 1) := by
    rw [Real.uniformMeshNode_succ_sub, Real.uniformMeshStep_def]; simp
  have hle : Real.uniformMeshNode 0 1 (N + 1) e.1 ≤
      Real.uniformMeshNode 0 1 (N + 1) (e.1 + 1) :=
    Real.uniformMeshNode_mono zero_le_one (N + 1) (Nat.le_succ e.1)
  rw [unitCellSet, measure_euclid1_preimage_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hle), hdiff]

private lemma norm_gradient_unitIntervalFull_cell_le (N : ℕ) (e : Fin (N + 1))
    (j : Fin (N + 2)) :
    ∫ x in unitCellSet N e,
      ‖TauCeti.W1p.gradient ((unitIntervalFullLagrangeFE N).basisW1p isBounded_unitIntervalOpen
        (hasLipschitzBasisOn_unitIntervalFullLagrangeFE N) j) x‖ ^ 2 ≤
      ((N : ℝ) + 1) ^ 2 * (1 / ((N : ℝ) + 1)) := by
  have hstep : Real.uniformMeshStep 0 1 (N + 1) = 1 / ((N : ℝ) + 1) := by
    rw [Real.uniformMeshStep_def]; simp
  let K0 : ℝ≥0 := ⟨(N : ℝ) + 1, by positivity⟩
  let u0 : Vec1 → ℝ := fun x ↦ Real.hatBasisFun 0 1 (N + 1) j.1 (x 0)
  have hu0Lip : LipschitzWith K0 u0 := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    have hhat :=
      (lipschitzWith_hatBasisFun zero_lt_one (Nat.succ_pos N) j.1).dist_le_mul (x 0) (y 0)
    have hK0 : (K0 : ℝ) = (Real.uniformMeshStep 0 1 (N + 1))⁻¹ := by
      change (N : ℝ) + 1 = _; rw [hstep, one_div, inv_inv]
    have hK0' : (⟨(Real.uniformMeshStep 0 1 (N + 1))⁻¹, by
        have := Real.uniformMeshStep_pos zero_lt_one (Nat.succ_pos N); positivity⟩ : ℝ≥0) = K0 :=
      Subtype.ext hK0.symm
    rw [hK0'] at hhat
    change dist (Real.hatBasisFun 0 1 (N + 1) j.1 (x 0))
        (Real.hatBasisFun 0 1 (N + 1) j.1 (y 0)) ≤ (K0 : ℝ) * dist x y
    rw [Real.dist_eq, dist_euclid1_eq]
    simpa [Real.dist_eq] using hhat
  have hLipOn : LipschitzOnWith K0 ((unitIntervalFullLagrangeFE N).basis j)
      (closure (unitIntervalOpen : Set Vec1)) := by
    rw [show (unitIntervalFullLagrangeFE N).basis j = u0 from
      funext fun x ↦ unitIntervalFullLagrangeFE_basis N j x]
    exact hu0Lip.lipschitzOnWith
  have hBasisEq : (unitIntervalFullLagrangeFE N).basisW1p isBounded_unitIntervalOpen
      (hasLipschitzBasisOn_unitIntervalFullLagrangeFE N) j =
      w1pOfLipschitzOn isBounded_unitIntervalOpen hLipOn :=
    (unitIntervalFullLagrangeFE N).basisW1p_eq_w1pOfLipschitzOn isBounded_unitIntervalOpen
      (hasLipschitzBasisOn_unitIntervalFullLagrangeFE N) hLipOn
  have hfin : IsFiniteMeasure (volume.restrict (unitIntervalOpen : Set Vec1)) :=
    ⟨by rw [Measure.restrict_apply_univ, volume_unitIntervalOpen]; exact ENNReal.one_lt_top⟩
  have hmemU : MemLp u0 2 (volume.restrict (unitIntervalOpen : Set Vec1)) :=
    ContinuousOn.memLp_restrict_of_subset_isCompact
      (hu0Lip.continuous.continuousOn (s := closure (unitIntervalOpen : Set Vec1)))
      isBounded_unitIntervalOpen.isCompact_closure unitIntervalOpen.isOpen.measurableSet
      subset_closure 2
  let gFun : Vec1 → Vec1 := fun x ↦ (InnerProductSpace.toDual ℝ Vec1).symm (fderiv ℝ u0 x)
  have hbound : ∀ x, ‖gFun x‖ ≤ (N : ℝ) + 1 := fun x ↦ by
    dsimp only [gFun]; rw [LinearIsometryEquiv.norm_map]
    exact norm_fderiv_le_of_lipschitz ℝ hu0Lip
  have hdual : MemLp gFun 2 (volume.restrict (unitIntervalOpen : Set Vec1)) :=
    MemLp.of_bound
      ((InnerProductSpace.toDual ℝ Vec1).symm.continuous.measurable.comp
        (measurable_fderiv ℝ u0)).aestronglyMeasurable ((N : ℝ) + 1)
      (Filter.Eventually.of_forall hbound)
  have hweak : TauCeti.HasWeakFDerivOn volume unitIntervalOpen u0 (fderiv ℝ u0) :=
    _root_.LocallyLipschitzOn.hasWeakFDerivOn_fderiv
      (hu0Lip.locallyLipschitz.locallyLipschitzOn (s := (unitIntervalOpen : Set Vec1)))
  let wModel : TauCeti.W1p volume unitIntervalOpen 2 :=
    TauCeti.W1p.mk (hmemU.toLp u0) (hdual.toLp gFun) <|
      ((hweak.congr_ae hmemU.coeFn_toLp.symm).congr_ae_deriv
        (hdual.coeFn_toLp.mono fun x hx ↦ by ext w; simp [gFun, hx]))
  have hwEq : w1pOfLipschitzOn isBounded_unitIntervalOpen hLipOn = wModel := by
    apply TauCeti.W1p.ext_value; apply Lp.ext
    filter_upwards [value_w1pOfLipschitzOn_ae isBounded_unitIntervalOpen hLipOn,
      show (TauCeti.W1p.value wModel : Vec1 → ℝ)
          =ᵐ[volume.restrict (unitIntervalOpen : Set Vec1)] u0 by
        dsimp only [wModel]; rw [TauCeti.W1p.value_mk]; exact hmemU.coeFn_toLp] with x hx1 hx2
    exact hx1.trans ((unitIntervalFullLagrangeFE_basis N j x).trans hx2.symm)
  rw [hBasisEq, hwEq]
  dsimp only [wModel]; rw [TauCeti.W1p.gradient_mk]
  have haeC : ∀ᵐ x ∂volume.restrict (unitCellSet N e),
      ‖(hdual.toLp gFun) x‖ ^ 2 ≤ ((N : ℝ) + 1) ^ 2 := by
    filter_upwards [ae_mono (Measure.restrict_mono (unitCellOpens_le N e) le_rfl)
      hdual.coeFn_toLp] with x hx
    rw [hx]; exact pow_le_pow_left₀ (norm_nonneg _) (hbound x) 2
  have hIntCell : IntegrableOn (fun x ↦ ‖(hdual.toLp gFun) x‖ ^ 2) (unitCellSet N e) volume :=
    (Lp.memLp (hdual.toLp gFun)).integrable_norm_pow'.mono_measure
      (Measure.restrict_mono (unitCellOpens_le N e) le_rfl)
  have hfinC : volume (unitCellSet N e) < ⊤ :=
    (measure_mono (unitCellOpens_le N e)).trans_lt
      (by rw [volume_unitIntervalOpen]; exact ENNReal.one_lt_top)
  have hconstInt : IntegrableOn (fun _ : Vec1 ↦ ((N : ℝ) + 1) ^ 2) (unitCellSet N e) volume :=
    integrableOn_const (hs := hfinC.ne)
  refine (integral_mono_ae hIntCell hconstInt haeC).trans_eq ?_
  rw [setIntegral_const, Measure.real_def, measure_unitCellSet, smul_eq_mul]; ring

/-- Explicit 1D Clément cell cover on `(0, 1)` with `N + 1` open intervals, overlap `2`, and
inverse constant `C_inv = 2`. -/
noncomputable def unitIntervalFullCellCover (N : ℕ) :
    ClementCellCover isBounded_unitIntervalOpen (unitIntervalFullLagrangeFE N)
      (hasLipschitzBasisOn_unitIntervalFullLagrangeFE N) (unitIntervalFullNodalSupport N)
      (N + 1) 2 2 where
  cell := unitCellSet N
  measurableSet_cell e := (unitCellOpens N e).isOpen.measurableSet
  cell_subset e := unitCellOpens_le N e
  ae_mem_iUnion := by
    let nodeSet : Set Vec1 := {x : Vec1 | ∃ k : Fin (N + 2),
      x 0 = Real.uniformMeshNode 0 1 (N + 1) k.1}
    have hnull : (volume : Measure Vec1) nodeSet = 0 := by
      have hFin : Set.Finite (Set.range (fun k : Fin (N + 2) ↦
          Real.uniformMeshNode 0 1 (N + 1) k.1)) := Set.finite_range _
      have hpre : nodeSet = euclid1EquivReal ⁻¹'
          Set.range (fun k : Fin (N + 2) ↦ Real.uniformMeshNode 0 1 (N + 1) k.1) := by
        ext x; simp [nodeSet, euclid1EquivReal, eq_comm]
      rw [hpre, measurePreserving_euclid1EquivReal.measure_preimage
        hFin.measurableSet.nullMeasurableSet]
      exact hFin.countable.measure_zero volume
    have hae : ∀ᵐ x : Vec1 ∂volume.restrict (unitIntervalOpen : Set Vec1), x ∉ nodeSet :=
      ae_restrict_of_ae (compl_mem_ae_iff.mpr hnull)
    filter_upwards [hae, ae_restrict_mem unitIntervalOpen.isOpen.measurableSet] with x hxN hxO
    rw [mem_iUnion]
    have hxIoo : x 0 ∈ Ioo (0 : ℝ) 1 := hxO
    let S : Finset (Fin (N + 2)) :=
      Finset.univ.filter fun k ↦ Real.uniformMeshNode 0 1 (N + 1) k.1 < x 0
    have h0mem : (0 : Fin (N + 2)) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simpa [Real.uniformMeshNode_zero] using hxIoo.1⟩
    let k0 := S.max' ⟨0, h0mem⟩
    have hk0_mem : k0 ∈ S := Finset.max'_mem S ⟨0, h0mem⟩
    have hk0_lt : Real.uniformMeshNode 0 1 (N + 1) k0.1 < x 0 :=
      (Finset.mem_filter.mp hk0_mem).2
    have hk0_not_last : k0.1 < N + 1 := by
      by_contra hge
      have hlast : k0.1 = N + 1 := by omega
      rw [hlast, Real.uniformMeshNode_self 0 1 (Nat.succ_ne_zero N)] at hk0_lt
      linarith [hxIoo.2]
    let e : Fin (N + 1) := ⟨k0.1, hk0_not_last⟩
    refine ⟨e, hk0_lt, ?_⟩
    have hsucc_not : (⟨k0.1 + 1, by omega⟩ : Fin (N + 2)) ∉ S := fun hm ↦ by
      have hle := Finset.le_max' S ⟨k0.1 + 1, by omega⟩ hm
      change k0.1 + 1 ≤ k0.1 at hle; omega
    have hle : x 0 ≤ Real.uniformMeshNode 0 1 (N + 1) (k0.1 + 1) := by
      simpa [S, not_lt] using hsucc_not
    exact lt_of_le_of_ne hle fun heq ↦ hxN ⟨⟨k0.1 + 1, by omega⟩, heq⟩
  sum_volume_le := by
    rw [volume_unitIntervalOpen, ENNReal.toReal_one]
    simp_rw [measure_unitCellSet, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hpos : (N : ℝ) + 1 ≠ 0 := by positivity
    exact le_of_eq (by push_cast; field_simp [hpos])
  supp_measurable := measurableSet_unitIntervalFullNodalSupport N
  supp_volume_pos := unitIntervalFullNodalSupport_volume_pos N
  active e := {e.castSucc, e.succ}
  card_active_le e := (Finset.card_insert_le _ _).trans (by simp)
  grad_zero_outside e j hj := by
    have hj1 : j ≠ e.castSucc := fun h ↦ hj (by simp [h])
    have hj2 : j ≠ e.succ := fun h ↦ hj (by simp [h])
    have hjcases : j.1 + 1 ≤ e.1 ∨ e.1 + 1 ≤ j.1 - 1 := by
      have hv1 : j.1 ≠ e.1 := fun h ↦ hj1 (Fin.ext h)
      have hv2 : j.1 ≠ e.1 + 1 := fun h ↦ hj2 (Fin.ext h)
      omega
    have hval0 : ∀ x ∈ (unitCellOpens N e : Set Vec1),
        (unitIntervalFullLagrangeFE N).basis j x = 0 := fun x hx ↦ by
      rw [unitIntervalFullLagrangeFE_basis]
      have hx' : x 0 ∈ Ioo (Real.uniformMeshNode 0 1 (N + 1) e.1)
          (Real.uniformMeshNode 0 1 (N + 1) (e.1 + 1)) := hx
      rcases hjcases with hL | hR
      · exact Real.hatBasisFun_eq_zero_of_succ_le zero_lt_one (Nat.succ_pos N) j.1
          ((Real.uniformMeshNode_mono zero_le_one (N + 1) hL).trans hx'.1.le)
      · exact Real.hatBasisFun_eq_zero_of_le_pred zero_lt_one (Nat.succ_pos N) (by omega)
          (hx'.2.le.trans (Real.uniformMeshNode_mono zero_le_one (N + 1) hR))
    have haeVal : ∀ᵐ x ∂volume.restrict (unitCellOpens N e : Set Vec1),
        TauCeti.W1p.value ((unitIntervalFullLagrangeFE N).basisW1p isBounded_unitIntervalOpen
          (hasLipschitzBasisOn_unitIntervalFullLagrangeFE N) j) x = 0 := by
      have hres := ae_mono (Measure.restrict_mono (unitCellOpens_le N e) le_rfl)
        (LagrangeFESpace.basisW1p_def isBounded_unitIntervalOpen (unitIntervalFullLagrangeFE N)
          (hasLipschitzBasisOn_unitIntervalFullLagrangeFE N) j ▸
          value_w1pOfLipschitzOn_ae isBounded_unitIntervalOpen
            (hasLipschitzBasisOn_unitIntervalFullLagrangeFE N j).choose_spec)
      filter_upwards [hres, ae_restrict_mem (unitCellOpens N e).isOpen.measurableSet] with x hx1 hxC
      exact hx1.trans (hval0 x hxC)
    exact TauCeti.W1p.gradient_ae_eq_zero_of_value_ae_eq_zero (unitCellOpens_le N e) haeVal
  inv_nonneg := by norm_num
  diam_grad_sq_le e j _ := by
    have hdiam : (Metric.diam ((unitIntervalFullNodalSupport N).supp j)) ^ 2 ≤
        (2 / ((N : ℝ) + 1)) ^ 2 :=
      pow_le_pow_left₀ Metric.diam_nonneg (diam_unitIntervalFullNodalSupport_le N j) 2
    have hvol := measure_unitCellSet N e
    have hintNn : 0 ≤ ∫ x in unitCellSet N e,
        ‖TauCeti.W1p.gradient ((unitIntervalFullLagrangeFE N).basisW1p isBounded_unitIntervalOpen
          (hasLipschitzBasisOn_unitIntervalFullLagrangeFE N) j) x‖ ^ 2 :=
      integral_nonneg fun _ ↦ sq_nonneg _
    refine (mul_le_mul hdiam (norm_gradient_unitIntervalFull_cell_le N e j) hintNn
      (by positivity)).trans_eq ?_
    rw [hvol]
    have hpos : (N : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hpos]

end FullNodalAndCellCover

/-! ### 2. Explicit Uniform 1D Clément H¹ Stability -/

section Clement1DStability

private lemma measurableSet_unitCell (N : ℕ) (e : Fin (N + 1)) :
    MeasurableSet (unitCellSet N e) :=
  (unitCellOpens N e).isOpen.measurableSet

private lemma unitCellSet_subset (N : ℕ) (e : Fin (N + 1)) :
    unitCellSet N e ⊆ (unitIntervalOpen : Set Vec1) :=
  unitCellOpens_le N e

private lemma abs_clementNodeAvg_le_l2_patch (N : ℕ) (j : Fin (N + 2))
    {K : ℝ≥0} {h : Vec1 → ℝ} (hh : LipschitzOnWith K h (closure (unitIntervalOpen : Set Vec1))) :
    |clementNodeAvg (unitIntervalFullNodalSupport N) h j| ^ 2 ≤
      ((N : ℝ) + 1) * ∫ x in (unitIntervalFullNodalSupport N).supp j,
        (TauCeti.W1p.value (w1pOfLipschitzOn isBounded_unitIntervalOpen hh) x) ^ 2 := by
  let supp := unitIntervalFullNodalSupport N
  let w := w1pOfLipschitzOn isBounded_unitIntervalOpen hh
  have hmeas := measurableSet_unitIntervalFullNodalSupport N j
  have hvolPos : 0 < (volume (supp.supp j)).toReal :=
    lt_of_lt_of_le (by positivity) (measure_unitIntervalFullNodalSupport_ge N j)
  have hltTop : volume (supp.supp j) < ⊤ :=
    (measure_mono (supp.supp_subset j)).trans_lt
      (isBounded_unitIntervalOpen.isCompact_closure.measure_lt_top (μ := volume))
  have hfin : IsFiniteMeasure (volume.restrict (supp.supp j)) :=
    ⟨by rwa [Measure.restrict_apply_univ]⟩
  have hmem1 : MemLp (fun _ : Vec1 ↦ (1 : ℝ)) 2 (volume.restrict (supp.supp j)) :=
    memLp_const 1
  have hmemH : MemLp h 2 (volume.restrict (supp.supp j)) :=
    ContinuousOn.memLp_restrict_of_subset_isCompact hh.continuousOn
      isBounded_unitIntervalOpen.isCompact_closure hmeas (supp.supp_subset j) 2
  have hCS : (∫ y in supp.supp j, h y) ^ 2 ≤
      (volume (supp.supp j)).toReal * ∫ y in supp.supp j, h y ^ 2 := by
    have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hmem1 hmemH
    simpa [integral_const, Measure.real_def, Measure.restrict_apply_univ] using hcs
  have hAvg : |clementNodeAvg supp h j| ^ 2 ≤
      (volume (supp.supp j)).toReal⁻¹ * ∫ y in supp.supp j, h y ^ 2 := by
    rw [clementNodeAvg_def, sq_abs, mul_pow, inv_pow]
    calc ((volume (supp.supp j)).toReal ^ 2)⁻¹ * (∫ y in supp.supp j, h y) ^ 2
        ≤ ((volume (supp.supp j)).toReal ^ 2)⁻¹ *
            ((volume (supp.supp j)).toReal * ∫ y in supp.supp j, h y ^ 2) :=
          mul_le_mul_of_nonneg_left hCS (by positivity)
      _ = (volume (supp.supp j)).toReal⁻¹ * ∫ y in supp.supp j, h y ^ 2 := by
          field_simp [hvolPos.ne']
  have hInv : (volume (supp.supp j)).toReal⁻¹ ≤ (N : ℝ) + 1 := by
    have hle : ((N : ℝ) + 1)⁻¹ ≤ (volume (supp.supp j)).toReal :=
      (one_div ((N : ℝ) + 1)).symm ▸ measure_unitIntervalFullNodalSupport_ge N j
    exact (inv_anti₀ (by positivity) hle).trans_eq (inv_inv _)
  have hCongr : ∫ y in supp.supp j, h y ^ 2 =
      ∫ y in supp.supp j, (TauCeti.W1p.value w y) ^ 2 := by
    have hfrontNull : (volume : Measure Vec1)
        (frontier (unitIntervalOpen : Set Vec1)) = 0 := by
      have heq : frontier (unitIntervalOpen : Set Vec1) =
          {x : Vec1 | x 0 = 0} ∪ {x : Vec1 | x 0 = 1} := by
        ext x; rw [mem_frontier_unitIntervalOpen_iff]; rfl
      rw [heq]
      refine measure_union_null ?_ ?_
      · change volume (euclid1EquivReal ⁻¹' ({0} : Set ℝ)) = 0
        rw [measurePreserving_euclid1EquivReal.measure_preimage
          (measurableSet_singleton _).nullMeasurableSet]
        simp
      · change volume (euclid1EquivReal ⁻¹' ({1} : Set ℝ)) = 0
        rw [measurePreserving_euclid1EquivReal.measure_preimage
          (measurableSet_singleton _).nullMeasurableSet]
        simp
    have hsuppInter : supp.supp j ∩ (unitIntervalOpen : Set Vec1) =ᵐ[volume] supp.supp j := by
      have hdiff : supp.supp j \ (supp.supp j ∩ (unitIntervalOpen : Set Vec1)) ⊆
          frontier (unitIntervalOpen : Set Vec1) := fun x ⟨hxS, hxno⟩ ↦
        ⟨closure_minimal subset_closure isClosed_closure (supp.supp_subset j hxS),
          fun hxint ↦ hxno ⟨hxS, unitIntervalOpen.isOpen.interior_eq ▸ hxint⟩⟩
      exact ae_eq_set.mpr
        ⟨measure_mono_null (fun x ⟨⟨hxS, _⟩, hxnS⟩ ↦ absurd hxS hxnS) measure_empty,
          measure_mono_null hdiff hfrontNull⟩
    calc ∫ y in supp.supp j, h y ^ 2
        = ∫ y in supp.supp j ∩ (unitIntervalOpen : Set Vec1), h y ^ 2 :=
          (setIntegral_congr_set hsuppInter).symm
      _ = ∫ y in supp.supp j ∩ (unitIntervalOpen : Set Vec1), (TauCeti.W1p.value w y) ^ 2 := by
          refine setIntegral_congr_ae (hmeas.inter unitIntervalOpen.isOpen.measurableSet) ?_
          have hval := (ae_restrict_iff' unitIntervalOpen.isOpen.measurableSet).mp
            (value_w1pOfLipschitzOn_ae isBounded_unitIntervalOpen hh)
          filter_upwards [hval] with x hx ⟨_, hxO⟩
          rw [hx hxO]
      _ = ∫ y in supp.supp j, (TauCeti.W1p.value w y) ^ 2 := setIntegral_congr_set hsuppInter
  rw [hCongr] at hAvg
  exact hAvg.trans (mul_le_mul_of_nonneg_right hInv (integral_nonneg fun _ ↦ sq_nonneg _))

private lemma hasWeakLineDerivOn_1d_of_w1p {K : ℝ≥0} {h : Vec1 → ℝ}
    (hh : LipschitzOnWith K h (closure (unitIntervalOpen : Set Vec1))) :
    let w := w1pOfLipschitzOn isBounded_unitIntervalOpen hh
    let g1d : ℝ → ℝ := fun t ↦ (TauCeti.W1p.gradient w (WithLp.toLp 2 fun _ ↦ t)) 0
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩
      (fun t ↦ h (WithLp.toLp 2 fun _ ↦ t)) g1d 1 := by
  intro w g1d
  let ι : ℝ → Vec1 := fun t ↦ WithLp.toLp 2 fun _ ↦ t
  let π : Vec1 → ℝ := fun x ↦ x 0
  have hι_cont : Continuous ι :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp (continuous_pi fun _ ↦ continuous_id)
  have hπ_cont : Continuous π := PiLp.continuous_apply 2 _ (0 : Fin 1)
  let h1d : ℝ → ℝ := fun t ↦ h (ι t)
  have hh1d_cont : ContinuousOn h1d (Icc (0 : ℝ) 1) :=
    hh.continuousOn.comp hι_cont.continuousOn fun t ht ↦ by
      rw [closure_unitIntervalOpen]; exact ht
  have hhu : LocallyIntegrableOn h1d (Ioo (0 : ℝ) 1) volume :=
    (hh1d_cont.mono Ioo_subset_Icc_self).locallyIntegrableOn measurableSet_Ioo
  have hg1d_int : IntegrableOn g1d (Ioo (0 : ℝ) 1) volume := by
    let gVec : Vec1 → ℝ := fun x ↦ (TauCeti.W1p.gradient w x) 0
    have hfin : IsFiniteMeasure (volume.restrict (unitIntervalOpen : Set Vec1)) :=
      ⟨by rw [Measure.restrict_apply_univ, volume_unitIntervalOpen]; exact ENNReal.one_lt_top⟩
    have hmemG := Lp.memLp (TauCeti.W1p.gradient w)
    have hgVec_meas : AEStronglyMeasurable gVec
        (volume.restrict (unitIntervalOpen : Set Vec1)) :=
      (hπ_cont.measurable.comp_aemeasurable
        hmemG.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    have hmem : MemLp gVec 2 (volume.restrict (unitIntervalOpen : Set Vec1)) :=
      hmemG.norm.mono' hgVec_meas (Filter.Eventually.of_forall fun x ↦ by
        simpa [gVec] using PiLp.norm_apply_le (TauCeti.W1p.gradient w x) (0 : Fin 1))
    have hintVec : IntegrableOn gVec (unitIntervalOpen : Set Vec1) volume :=
      memLp_one_iff_integrable.mp (hmem.mono_exponent (by norm_num))
    have hmpInv : MeasurePreserving euclid1EquivReal.symm volume volume :=
      measurePreserving_euclid1EquivReal.symm
    have hresEq := hmpInv.restrict_preimage_emb euclid1EquivReal.symm.measurableEmbedding
      (unitIntervalOpen : Set Vec1)
    have hpreSymm : euclid1EquivReal.symm ⁻¹' (unitIntervalOpen : Set Vec1) = Ioo (0 : ℝ) 1 := by
      ext t; rfl
    rw [hpreSymm] at hresEq
    exact (hresEq.integrable_comp_emb euclid1EquivReal.symm.measurableEmbedding).mpr hintVec
  let e₀ : Vec1 := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have hw_weak : TauCeti.HasWeakLineDerivOn volume unitIntervalOpen (TauCeti.W1p.value w)
      (fun x ↦ TauCeti.W1p.gradient w x 0) e₀ := by
    refine (TauCeti.W1p.hasWeakFDerivOn w).hasWeakLineDerivOn e₀ |>.congr_ae_deriv ?_
    filter_upwards with x
    change ⟪TauCeti.W1p.gradient w x, e₀⟫_ℝ = _
    rw [EuclideanSpace.inner_single_right]; simp
  refine (TauCeti.hasWeakLineDerivOn_iff hhu hg1d_int.locallyIntegrableOn).mpr
    fun φ hφC hφSupp hφSub ↦ ?_
  let πCLM : Vec1 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0
  let ψ : Vec1 → ℝ := fun x ↦ φ (π x)
  have hψC : ContDiff ℝ ∞ ψ := hφC.comp πCLM.contDiff
  have hsupp_pre : tsupport ψ ⊆ π ⁻¹' tsupport φ := fun x hx ↦ by
    by_contra hnot
    have hopen : IsOpen ((tsupport φ)ᶜ) := isClosed_closure.isOpen_compl
    have hnhds : π ⁻¹' (tsupport φ)ᶜ ∈ 𝓝 x := hπ_cont.continuousAt.preimage_mem_nhds
      (hopen.mem_nhds hnot)
    have hnotMem : x ∉ tsupport ψ := notMem_tsupport_iff_eventuallyEq.mpr
      (Filter.eventually_of_mem hnhds fun y hy ↦ by
        dsimp only [ψ]; exact image_eq_zero_of_notMem_tsupport hy)
    exact hnotMem hx
  have hψSub : tsupport ψ ⊆ (unitIntervalOpen : Set Vec1) := hsupp_pre.trans fun _ hx ↦ hφSub hx
  have hψComp : HasCompactSupport ψ := by
    let eHomeo : Vec1 ≃ₜ ℝ :=
      { toFun := fun x ↦ x 0
        invFun := ι
        left_inv := fun x ↦ by ext i; fin_cases i; rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := hπ_cont
        continuous_invFun := hι_cont }
    have hpreEq : π ⁻¹' tsupport φ = eHomeo.symm '' tsupport φ := by
      ext x; constructor
      · intro hx; exact ⟨x 0, hx, by ext i; fin_cases i; rfl⟩
      · rintro ⟨t, ht, rfl⟩; exact ht
    exact HasCompactSupport.of_support_subset_isCompact
      (hφSupp.isCompact.image eHomeo.symm.continuous)
      ((subset_tsupport ψ).trans (hsupp_pre.trans_eq hpreEq))
  have hw_id := ((TauCeti.hasWeakLineDerivOn_iff hw_weak.locallyIntegrableOn
    hw_weak.locallyIntegrableOn_deriv).mp hw_weak) ψ hψC hψComp hψSub
  have hLderiv : ∀ x : Vec1, lineDeriv ℝ ψ x e₀ = lineDeriv ℝ φ (π x) 1 := fun x ↦ by
    have h1 := (hφC.differentiable (by simp) (π x)).hasFDerivAt
    have h2 : HasFDerivAt ψ ((fderiv ℝ φ (π x)).comp πCLM) x := h1.comp x πCLM.hasFDerivAt
    rw [(hψC.differentiable (by simp) x).lineDeriv_eq_fderiv,
      (hφC.differentiable (by simp) (π x)).lineDeriv_eq_fderiv, h2.fderiv]
    change fderiv ℝ φ (π x) (πCLM e₀) = fderiv ℝ φ (π x) 1
    simp [πCLM, e₀, EuclideanSpace.single]
  have hpreO : euclid1EquivReal ⁻¹' Ioo (0 : ℝ) 1 = (unitIntervalOpen : Set Vec1) := rfl
  have hL_eq : ∫ t, lineDeriv ℝ φ t 1 • h1d t =
      ∫ x, lineDeriv ℝ ψ x e₀ • (TauCeti.W1p.value w : Vec1 → ℝ) x := by
    have hL1 : ∫ t, lineDeriv ℝ φ t 1 • h1d t =
        ∫ t in Ioo (0 : ℝ) 1, lineDeriv ℝ φ t 1 • h1d t :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
        have hφ0 : φ =ᶠ[𝓝 t] 0 := notMem_tsupport_iff_eventuallyEq.mp fun hm ↦ ht (hφSub hm)
        rw [(hφC.differentiable (by simp) t).lineDeriv_eq_fderiv, hφ0.fderiv_eq,
          show (0 : ℝ → ℝ) = fun _ ↦ (0 : ℝ) from rfl,
          (hasFDerivAt_const (0 : ℝ) t).fderiv, zero_apply, zero_smul]).symm
    have hL2 : ∫ t in Ioo (0 : ℝ) 1, lineDeriv ℝ φ t 1 • h1d t =
        ∫ x in (unitIntervalOpen : Set Vec1), lineDeriv ℝ ψ x e₀ • h x := by
      rw [← measurePreserving_euclid1EquivReal.setIntegral_preimage_emb
        euclid1EquivReal.measurableEmbedding (fun t ↦ lineDeriv ℝ φ t 1 • h1d t) (Ioo 0 1), hpreO]
      refine setIntegral_congr_ae unitIntervalOpen.isOpen.measurableSet
        (Filter.Eventually.of_forall fun x _ ↦ ?_)
      change lineDeriv ℝ φ (x 0) 1 • h (ι (x 0)) = lineDeriv ℝ ψ x e₀ • h x
      rw [hLderiv x, show ι (x 0) = x from by ext i; fin_cases i; rfl]
    have hL3 : ∫ x in (unitIntervalOpen : Set Vec1), lineDeriv ℝ ψ x e₀ • h x =
        ∫ x in (unitIntervalOpen : Set Vec1),
          lineDeriv ℝ ψ x e₀ • (TauCeti.W1p.value w : Vec1 → ℝ) x := by
      refine setIntegral_congr_ae unitIntervalOpen.isOpen.measurableSet ?_
      have hval := (ae_restrict_iff' unitIntervalOpen.isOpen.measurableSet).mp
        (value_w1pOfLipschitzOn_ae isBounded_unitIntervalOpen hh)
      filter_upwards [hval] with x hx hxO
      rw [hx hxO]
    have hL4 : ∫ x in (unitIntervalOpen : Set Vec1),
          lineDeriv ℝ ψ x e₀ • (TauCeti.W1p.value w : Vec1 → ℝ) x =
        ∫ x, lineDeriv ℝ ψ x e₀ • (TauCeti.W1p.value w : Vec1 → ℝ) x :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        have hψ0 : ψ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp fun hm ↦ hx (hψSub hm)
        rw [(hψC.differentiable (by simp) x).lineDeriv_eq_fderiv, hψ0.fderiv_eq,
          show (0 : Vec1 → ℝ) = fun _ ↦ (0 : ℝ) from rfl,
          (hasFDerivAt_const (0 : ℝ) x).fderiv, zero_apply, zero_smul]
    exact hL1.trans (hL2.trans (hL3.trans hL4))
  have hR_eq : -∫ t, φ t • g1d t = -∫ x, ψ x • (TauCeti.W1p.gradient w x 0) := by
    congr 1
    have hR1 : ∫ t, φ t • g1d t = ∫ t in Ioo (0 : ℝ) 1, φ t • g1d t :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
        have hφ0 : φ t = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ ht (hφSub hm)
        rw [hφ0, zero_smul]).symm
    have hR2 : ∫ t in Ioo (0 : ℝ) 1, φ t • g1d t =
        ∫ x in (unitIntervalOpen : Set Vec1), ψ x • (TauCeti.W1p.gradient w x 0) := by
      rw [← measurePreserving_euclid1EquivReal.setIntegral_preimage_emb
        euclid1EquivReal.measurableEmbedding (fun t ↦ φ t • g1d t) (Ioo 0 1), hpreO]
      refine setIntegral_congr_ae unitIntervalOpen.isOpen.measurableSet
        (Filter.Eventually.of_forall fun x _ ↦ ?_)
      change φ (x 0) • (TauCeti.W1p.gradient w (ι (x 0)) 0) = ψ x • (TauCeti.W1p.gradient w x 0)
      rw [show ι (x 0) = x from by ext i; fin_cases i; rfl]
    have hR3 : ∫ x in (unitIntervalOpen : Set Vec1), ψ x • (TauCeti.W1p.gradient w x 0) =
        ∫ x, ψ x • (TauCeti.W1p.gradient w x 0) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        have hψ0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hψSub hm)
        rw [hψ0, zero_smul]
    exact hR1.trans (hR2.trans hR3)
  exact hL_eq.trans (hw_id.trans hR_eq.symm)

private lemma volume_frontier_unitIntervalOpen :
    (volume : Measure Vec1) (frontier (unitIntervalOpen : Set Vec1)) = 0 := by
  have heq : frontier (unitIntervalOpen : Set Vec1) =
      {x : Vec1 | x 0 = 0} ∪ {x : Vec1 | x 0 = 1} := by
    ext x; rw [mem_frontier_unitIntervalOpen_iff]; rfl
  rw [heq]
  refine measure_union_null ?_ ?_
  · change volume (euclid1EquivReal ⁻¹' ({0} : Set ℝ)) = 0
    rw [measurePreserving_euclid1EquivReal.measure_preimage
      (measurableSet_singleton _).nullMeasurableSet]
    simp
  · change volume (euclid1EquivReal ⁻¹' ({1} : Set ℝ)) = 0
    rw [measurePreserving_euclid1EquivReal.measure_preimage
      (measurableSet_singleton _).nullMeasurableSet]
    simp

private lemma basis_unitIntervalFull_eq_zero_of_not_active (N : ℕ) (e : Fin (N + 1))
    {j : Fin (N + 2)} (hj1 : j ≠ e.castSucc) (hj2 : j ≠ e.succ)
    {x : Vec1} (hx : x ∈ unitCellSet N e) :
    (unitIntervalFullLagrangeFE N).basis j x = 0 := by
  have hjcases : j.1 + 1 ≤ e.1 ∨ e.1 + 1 ≤ j.1 - 1 := by
    have hv1 : j.1 ≠ e.1 := fun h ↦ hj1 (Fin.ext h)
    have hv2 : j.1 ≠ e.1 + 1 := fun h ↦ hj2 (Fin.ext h)
    omega
  rw [unitIntervalFullLagrangeFE_basis]
  have hx' : x 0 ∈ Ioo (Real.uniformMeshNode 0 1 (N + 1) e.1)
      (Real.uniformMeshNode 0 1 (N + 1) (e.1 + 1)) := hx
  rcases hjcases with hL | hR
  · exact Real.hatBasisFun_eq_zero_of_succ_le zero_lt_one (Nat.succ_pos N) j.1
      ((Real.uniformMeshNode_mono zero_le_one (N + 1) hL).trans hx'.1.le)
  · exact Real.hatBasisFun_eq_zero_of_le_pred zero_lt_one (Nat.succ_pos N) (by omega)
      (hx'.2.le.trans (Real.uniformMeshNode_mono zero_le_one (N + 1) hR))

private lemma basis_unitIntervalFull_cell_sum_one (N : ℕ) (e : Fin (N + 1))
    {x : Vec1} (hx : x ∈ unitCellSet N e) :
    (unitIntervalFullLagrangeFE N).basis e.castSucc x +
      (unitIntervalFullLagrangeFE N).basis e.succ x = 1 := by
  have hx' : x 0 ∈ Ioo (Real.uniformMeshNode 0 1 (N + 1) e.1)
      (Real.uniformMeshNode 0 1 (N + 1) (e.1 + 1)) := hx
  let h : ℝ := Real.uniformMeshStep 0 1 (N + 1)
  have hh_pos : 0 < h := Real.uniformMeshStep_pos zero_lt_one (Nat.succ_pos N)
  have hdiff : Real.uniformMeshNode 0 1 (N + 1) (e.1 + 1) -
      Real.uniformMeshNode 0 1 (N + 1) e.1 = h :=
    Real.uniformMeshNode_succ_sub 0 1 (N + 1) e.1
  have hb1 : (unitIntervalFullLagrangeFE N).basis e.castSucc x =
      1 - (x 0 - Real.uniformMeshNode 0 1 (N + 1) e.1) / h := by
    rw [unitIntervalFullLagrangeFE_basis, Fin.val_castSucc, Real.hatBasisFun_def,
      abs_of_pos (sub_pos.mpr hx'.1), max_eq_right]
    rw [sub_nonneg, div_le_one hh_pos]; linarith [hx'.2, hdiff]
  have hb2 : (unitIntervalFullLagrangeFE N).basis e.succ x =
      1 - (Real.uniformMeshNode 0 1 (N + 1) (e.1 + 1) - x 0) / h := by
    rw [unitIntervalFullLagrangeFE_basis, Fin.val_succ, Real.hatBasisFun_def, abs_sub_comm,
      abs_of_pos (sub_pos.mpr hx'.2), max_eq_right]
    rw [sub_nonneg, div_le_one hh_pos]; linarith [hx'.1, hdiff]
  rw [hb1, hb2]
  have hh_ne : h ≠ 0 := hh_pos.ne'
  field_simp [hh_ne]; linarith [hdiff]

private lemma sum_setIntegral_nodalSupport_le (N : ℕ) {g : Vec1 → ℝ}
    (hg_int : IntegrableOn g (unitIntervalOpen : Set Vec1) volume)
    (hg_nn : ∀ x, 0 ≤ g x) :
    ∑ j : Fin (N + 2), ∫ x in (unitIntervalFullNodalSupport N).supp j, g x ≤
      2 * ∫ x in (unitIntervalOpen : Set Vec1), g x := by
  let supp := unitIntervalFullNodalSupport N
  have hEq : ∀ j : Fin (N + 2), ∫ x in (unitIntervalFullNodalSupport N).supp j, g x =
      ∫ x in (unitIntervalOpen : Set Vec1), (supp.supp j).indicator g x := fun j ↦ by
    have hmeas := measurableSet_unitIntervalFullNodalSupport N j
    have hsuppInter : supp.supp j ∩ (unitIntervalOpen : Set Vec1) =ᵐ[volume] supp.supp j := by
      have hdiff : supp.supp j \ (supp.supp j ∩ (unitIntervalOpen : Set Vec1)) ⊆
          frontier (unitIntervalOpen : Set Vec1) := fun x ⟨hxS, hxno⟩ ↦
        ⟨closure_minimal subset_closure isClosed_closure (supp.supp_subset j hxS),
          fun hxint ↦ hxno ⟨hxS, unitIntervalOpen.isOpen.interior_eq ▸ hxint⟩⟩
      exact ae_eq_set.mpr
        ⟨measure_mono_null (fun x ⟨⟨hxS, _⟩, hxnS⟩ ↦ absurd hxS hxnS) measure_empty,
          measure_mono_null hdiff volume_frontier_unitIntervalOpen⟩
    change ∫ x in supp.supp j, g x = _
    rw [← setIntegral_congr_set hsuppInter, inter_comm,
      ← setIntegral_indicator hmeas (s := (unitIntervalOpen : Set Vec1))]
  simp_rw [hEq]
  have hIndInt (j : Fin (N + 2)) :
      IntegrableOn ((supp.supp j).indicator g) (unitIntervalOpen : Set Vec1) volume :=
    hg_int.indicator (measurableSet_unitIntervalFullNodalSupport N j)
  rw [← integral_finsetSum Finset.univ fun j _ ↦ hIndInt j]
  refine (integral_mono_ae (integrable_finsetSum Finset.univ fun j _ ↦ hIndInt j)
    (hg_int.const_mul 2) ?_).trans_eq (integral_const_mul 2 _)
  filter_upwards [(unitIntervalFullCellCover N).ae_mem_iUnion] with x hxU
  obtain ⟨e, he⟩ := mem_iUnion.mp hxU
  have hx' : x 0 ∈ Ioo (Real.uniformMeshNode 0 1 (N + 1) e.1)
      (Real.uniformMeshNode 0 1 (N + 1) (e.1 + 1)) := he
  let act : Finset (Fin (N + 2)) := {e.castSucc, e.succ}
  have hOut : ∀ j : Fin (N + 2), j ∉ act → (supp.supp j).indicator g x = 0 := fun j hj ↦ by
    have hj1 : j ≠ e.castSucc := fun h ↦ hj (by simp [act, h])
    have hj2 : j ≠ e.succ := fun h ↦ hj (by simp [act, h])
    have hjcases : j.1 + 1 ≤ e.1 ∨ e.1 + 1 ≤ j.1 - 1 := by
      have hv1 : j.1 ≠ e.1 := fun h ↦ hj1 (Fin.ext h)
      have hv2 : j.1 ≠ e.1 + 1 := fun h ↦ hj2 (Fin.ext h)
      omega
    have hxNot : x ∉ supp.supp j := fun hm ↦ by
      rcases hjcases with hL | hR
      · have hmin : min (j.1 + 1) (N + 1) ≤ e.1 := min_le_of_left_le hL
        linarith [hm.2, Real.uniformMeshNode_mono zero_le_one (N + 1) hmin, hx'.1]
      · linarith [hm.1, Real.uniformMeshNode_mono zero_le_one (N + 1) hR, hx'.2]
    exact indicator_of_notMem hxNot g
  calc ∑ j : Fin (N + 2), (supp.supp j).indicator g x
      = ∑ j ∈ act, (supp.supp j).indicator g x := by
        symm; refine Finset.sum_subset (Finset.subset_univ act) fun j _ hnj ↦ hOut j hnj
    _ ≤ ∑ _j ∈ act, g x := Finset.sum_le_sum fun j _ ↦
        indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ hg_nn x) x
    _ = (act.card : ℝ) * g x := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * g x := by
        have hcard : (act.card : ℝ) ≤ 2 := by
          exact_mod_cast (Finset.card_insert_le _ _).trans (by simp)
        exact mul_le_mul_of_nonneg_right hcard (hg_nn x)

private noncomputable def patch3Interval (N : ℕ) (e : Fin (N + 1)) : Set ℝ :=
  Ioo (Real.uniformMeshNode 0 1 (N + 1) (e.1 - 1))
    (Real.uniformMeshNode 0 1 (N + 1) (min (e.1 + 2) (N + 1)))

private lemma measurableSet_patch3Interval (N : ℕ) (e : Fin (N + 1)) :
    MeasurableSet (patch3Interval N e) := measurableSet_Ioo

private lemma patch3Interval_subset_Ioo (N : ℕ) (e : Fin (N + 1)) :
    patch3Interval N e ⊆ Ioo (0 : ℝ) 1 := fun _ ht ↦
  ⟨(Real.uniformMeshNode_zero 0 1 (N + 1)).symm.trans_le
      (Real.uniformMeshNode_mono zero_le_one (N + 1) (Nat.zero_le _)) |>.trans_lt ht.1,
    ht.2.trans_le ((Real.uniformMeshNode_mono zero_le_one (N + 1) (min_le_right _ _)).trans_eq
      (Real.uniformMeshNode_self 0 1 (Nat.succ_ne_zero N)))⟩

private lemma volume_patch3Interval_le (N : ℕ) (e : Fin (N + 1)) :
    (volume (patch3Interval N e)).toReal ≤ 3 / ((N : ℝ) + 1) := by
  have hle : e.1 - 1 ≤ min (e.1 + 2) (N + 1) := by omega
  have hdiffNat : min (e.1 + 2) (N + 1) - (e.1 - 1) ≤ 3 := by omega
  have hmono := Real.uniformMeshNode_mono zero_le_one (N + 1) hle
  rw [patch3Interval, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hmono),
    uniformMeshNode_unit, uniformMeshNode_unit, ← sub_div, ← Nat.cast_sub hle]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hdiffNat) (by positivity)

private lemma sum_setIntegral_patch3Interval_le (N : ℕ) {f : ℝ → ℝ}
    (hf_int : IntegrableOn f (Ioo (0 : ℝ) 1) volume) (hf_nn : ∀ t, 0 ≤ f t) :
    ∑ e : Fin (N + 1), ∫ t in patch3Interval N e, f t ≤ 3 * ∫ t in Ioo (0 : ℝ) 1, f t := by
  classical
  have hEq : ∀ e : Fin (N + 1), ∫ t in patch3Interval N e, f t =
      ∫ t in Ioo (0 : ℝ) 1, (patch3Interval N e).indicator f t := fun e ↦ by
    rw [setIntegral_indicator (measurableSet_patch3Interval N e),
      inter_eq_right.mpr (patch3Interval_subset_Ioo N e)]
  simp_rw [hEq]
  have hIndInt (e : Fin (N + 1)) :
      IntegrableOn ((patch3Interval N e).indicator f) (Ioo (0 : ℝ) 1) volume :=
    hf_int.indicator (measurableSet_patch3Interval N e)
  rw [← integral_finsetSum Finset.univ fun e _ ↦ hIndInt e]
  refine (integral_mono_ae (integrable_finsetSum Finset.univ fun e _ ↦ hIndInt e)
    (hf_int.const_mul 3) ?_).trans_eq (integral_const_mul 3 _)
  let nodes : Set ℝ := Set.range fun k : Fin (N + 2) ↦ Real.uniformMeshNode 0 1 (N + 1) k.1
  have hnull : (volume : Measure ℝ) nodes = 0 := (Set.finite_range _).countable.measure_zero volume
  have haeN : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), t ∉ nodes :=
    ae_restrict_of_ae (compl_mem_ae_iff.mpr hnull)
  filter_upwards [haeN, ae_restrict_mem measurableSet_Ioo] with t htN htIoo
  let S : Finset (Fin (N + 2)) :=
    Finset.univ.filter fun k ↦ Real.uniformMeshNode 0 1 (N + 1) k.1 < t
  have h0mem : (0 : Fin (N + 2)) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    simpa [Real.uniformMeshNode_zero] using htIoo.1⟩
  let k0 := S.max' ⟨0, h0mem⟩
  have hk0_lt : Real.uniformMeshNode 0 1 (N + 1) k0.1 < t :=
    (Finset.mem_filter.mp (Finset.max'_mem S ⟨0, h0mem⟩)).2
  have hk0_not_last : k0.1 < N + 1 := by
    by_contra hge
    have hlast : k0.1 = N + 1 := by omega
    rw [hlast, Real.uniformMeshNode_self 0 1 (Nat.succ_ne_zero N)] at hk0_lt
    linarith [htIoo.2]
  have hsucc_not : (⟨k0.1 + 1, by omega⟩ : Fin (N + 2)) ∉ S := fun hm ↦ by
    have hle := Finset.le_max' S ⟨k0.1 + 1, by omega⟩ hm
    change k0.1 + 1 ≤ k0.1 at hle; omega
  have hle_succ : t ≤ Real.uniformMeshNode 0 1 (N + 1) (k0.1 + 1) := by
    simpa [S, not_lt] using hsucc_not
  have hlt_succ : t < Real.uniformMeshNode 0 1 (N + 1) (k0.1 + 1) :=
    lt_of_le_of_ne hle_succ fun heq ↦ htN ⟨⟨k0.1 + 1, by omega⟩, heq.symm⟩
  let hit : Finset (Fin (N + 1)) := Finset.univ.filter fun e ↦ t ∈ patch3Interval N e
  have hcard : hit.card ≤ 3 := by
    have hsub : hit.image (fun e : Fin (N + 1) ↦ e.1) ⊆ Finset.Icc (k0.1 - 1) (k0.1 + 1) := by
      intro m hm
      rw [Finset.mem_image] at hm
      obtain ⟨e, he, rfl⟩ := hm
      have hmem : t ∈ patch3Interval N e := (Finset.mem_filter.mp he).2
      have h1 : e.1 - 1 < k0.1 + 1 := by
        by_contra hge; rw [not_lt] at hge
        linarith [hmem.1, Real.uniformMeshNode_mono zero_le_one (N + 1) hge, hlt_succ]
      have h2 : k0.1 < min (e.1 + 2) (N + 1) := by
        by_contra hge; rw [not_lt] at hge
        linarith [hmem.2, Real.uniformMeshNode_mono zero_le_one (N + 1) hge, hk0_lt]
      rw [Finset.mem_Icc]; omega
    have hinj : Set.InjOn (fun e : Fin (N + 1) ↦ e.1) hit := fun _ _ _ _ h ↦ Fin.ext h
    calc hit.card = (hit.image (fun e : Fin (N + 1) ↦ e.1)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.Icc (k0.1 - 1) (k0.1 + 1)).card := Finset.card_le_card hsub
      _ ≤ 3 := by rw [Nat.card_Icc]; omega
  calc ∑ e : Fin (N + 1), (patch3Interval N e).indicator f t
      = ∑ e ∈ hit, (patch3Interval N e).indicator f t := by
        symm; refine Finset.sum_subset (Finset.subset_univ hit) fun e _ hne ↦ ?_
        have hn : t ∉ patch3Interval N e := fun hm ↦
          hne (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
        exact indicator_of_notMem hn f
    _ ≤ ∑ _e ∈ hit, f t := Finset.sum_le_sum fun e _ ↦
        indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ hf_nn t) t
    _ = (hit.card : ℝ) * f t := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 3 * f t := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (hf_nn t)

private lemma gradient_clementInterpW1p_cell_ae (N : ℕ) (h : Vec1 → ℝ) (e : Fin (N + 1)) :
    let S := unitIntervalFullLagrangeFE N
    let hLip := hasLipschitzBasisOn_unitIntervalFullLagrangeFE N
    let supp := unitIntervalFullNodalSupport N
    let u := clementInterpW1p isBounded_unitIntervalOpen S hLip supp h
    let c := clementNodeAvg supp h
    ∀ᵐ x ∂volume.restrict (unitCellSet N e),
      TauCeti.W1p.gradient u x =
        (c e.succ - c e.castSucc) • TauCeti.W1p.gradient (S.basisW1p isBounded_unitIntervalOpen
          hLip e.succ) x := by
  intro S hLip supp u c
  let M := unitIntervalFullCellCover N
  let b (j : Fin (N + 2)) := S.basisW1p isBounded_unitIntervalOpen hLip j
  have huGrad : TauCeti.W1p.gradient u = ∑ j : Fin (N + 2), c j • TauCeti.W1p.gradient (b j) :=
    gradient_clementInterpW1p isBounded_unitIntervalOpen S hLip supp h
  have hSumAe : ∀ᵐ x ∂volume.restrict (unitCellSet N e),
      TauCeti.W1p.gradient u x = ∑ j : Fin (N + 2), c j • TauCeti.W1p.gradient (b j) x := by
    refine ae_mono (Measure.restrict_mono (unitCellSet_subset N e) le_rfl) ?_
    rw [huGrad]
    induction (Finset.univ : Finset (Fin (N + 2))) using Finset.induction_on with
    | empty => exact (Lp.coeFn_zero Vec1 2 _).mono fun _ hx ↦ by simpa using hx
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (c a • TauCeti.W1p.gradient (b a))
          (∑ j ∈ s, c j • TauCeti.W1p.gradient (b j)),
        Lp.coeFn_smul (c a) (TauCeti.W1p.gradient (b a)), ih] with x hadd hsmul hsum
      rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, hsum]
  have hOutAe : ∀ᵐ x ∂volume.restrict (unitCellSet N e),
      ∀ j : Fin (N + 2), j ∉ M.active e → TauCeti.W1p.gradient (b j) x = 0 :=
    Filter.eventually_all.mpr fun j ↦
      if hj : j ∈ M.active e then Filter.Eventually.of_forall fun _ hnj ↦ absurd hj hnj
      else (M.grad_zero_outside e j hj).mono fun _ hx _ ↦ hx
  let const1 : TauCeti.W1p volume unitIntervalOpen 2 :=
    w1pOfLipschitzOn isBounded_unitIntervalOpen (LipschitzWith.const (1 : ℝ)).lipschitzOnWith
  have hconst1Grad0 : TauCeti.W1p.gradient const1 = 0 := by
    have hb := norm_gradient_w1pOfLipschitzOn_le isBounded_unitIntervalOpen
      (LipschitzWith.const (1 : ℝ)).lipschitzOnWith
    rw [NNReal.coe_zero, zero_mul] at hb
    exact norm_le_zero_iff.mp hb
  have hconst1_ae : ∀ᵐ x ∂volume.restrict (unitCellSet N e),
      TauCeti.W1p.gradient const1 x = 0 :=
    ae_mono (Measure.restrict_mono (unitCellSet_subset N e) le_rfl)
      (hconst1Grad0 ▸ Lp.coeFn_zero Vec1 2 _)
  have hValComb0 : ∀ᵐ x ∂volume.restrict (unitCellSet N e),
      TauCeti.W1p.value (b e.castSucc + b e.succ - const1) x = 0 := by
    have hVSub0 : ∀ᵐ x ∂volume.restrict (unitIntervalOpen : Set Vec1),
        TauCeti.W1p.value (b e.castSucc + b e.succ - const1) x =
          (unitIntervalFullLagrangeFE N).basis e.castSucc x +
            (unitIntervalFullLagrangeFE N).basis e.succ x - 1 := by
      rw [← TauCeti.W1p.valueL_apply, map_sub, map_add, TauCeti.W1p.valueL_apply,
        TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply]
      filter_upwards [Lp.coeFn_sub (TauCeti.W1p.value (b e.castSucc) +
          TauCeti.W1p.value (b e.succ)) (TauCeti.W1p.value const1),
        Lp.coeFn_add (TauCeti.W1p.value (b e.castSucc)) (TauCeti.W1p.value (b e.succ)),
        LagrangeFESpace.basisW1p_def isBounded_unitIntervalOpen S hLip e.castSucc ▸
          value_w1pOfLipschitzOn_ae isBounded_unitIntervalOpen (hLip e.castSucc).choose_spec,
        LagrangeFESpace.basisW1p_def isBounded_unitIntervalOpen S hLip e.succ ▸
          value_w1pOfLipschitzOn_ae isBounded_unitIntervalOpen (hLip e.succ).choose_spec,
        value_w1pOfLipschitzOn_ae isBounded_unitIntervalOpen
          (LipschitzWith.const (1 : ℝ)).lipschitzOnWith] with x hs ha hb1 hb2 hc1
      rw [hs, Pi.sub_apply, ha, Pi.add_apply, hb1, hb2, hc1]
    have hVSub := ae_mono (Measure.restrict_mono (unitCellSet_subset N e) le_rfl) hVSub0
    filter_upwards [hVSub, ae_restrict_mem (measurableSet_unitCell N e)] with x hx hxC
    rw [hx, basis_unitIntervalFull_cell_sum_one N e hxC, sub_self]
  have hGradComb0 : ∀ᵐ x ∂volume.restrict (unitCellSet N e),
      TauCeti.W1p.gradient (b e.castSucc) x + TauCeti.W1p.gradient (b e.succ) x -
        TauCeti.W1p.gradient const1 x = 0 := by
    have hG0 := TauCeti.W1p.gradient_ae_eq_zero_of_value_ae_eq_zero (unitCellOpens_le N e) hValComb0
    have hGLin : TauCeti.W1p.gradient (b e.castSucc + b e.succ - const1) =
        TauCeti.W1p.gradient (b e.castSucc) + TauCeti.W1p.gradient (b e.succ) -
          TauCeti.W1p.gradient const1 := by
      rw [← TauCeti.W1p.gradientL_apply, map_sub, map_add, TauCeti.W1p.gradientL_apply,
        TauCeti.W1p.gradientL_apply, TauCeti.W1p.gradientL_apply]
    have hGLinAe0 : ∀ᵐ x ∂volume.restrict (unitIntervalOpen : Set Vec1),
        TauCeti.W1p.gradient (b e.castSucc + b e.succ - const1) x =
          TauCeti.W1p.gradient (b e.castSucc) x + TauCeti.W1p.gradient (b e.succ) x -
            TauCeti.W1p.gradient const1 x := by
      rw [hGLin]
      filter_upwards [Lp.coeFn_sub (TauCeti.W1p.gradient (b e.castSucc) +
          TauCeti.W1p.gradient (b e.succ)) (TauCeti.W1p.gradient const1),
        Lp.coeFn_add (TauCeti.W1p.gradient (b e.castSucc)) (TauCeti.W1p.gradient (b e.succ))]
        with x hs ha
      rw [hs, Pi.sub_apply, ha, Pi.add_apply]
    have hGLinAe := ae_mono (Measure.restrict_mono (unitCellSet_subset N e) le_rfl) hGLinAe0
    filter_upwards [hG0, hGLinAe] with x hx0 hxEq
    exact hxEq.symm.trans hx0
  filter_upwards [hSumAe, hOutAe, hconst1_ae, hGradComb0] with x hxS hxOut hc1 hComb
  have hne : e.castSucc ≠ e.succ := fun h ↦ by
    have hv := congrArg Fin.val h; simp at hv
  have hAct : ∑ j : Fin (N + 2), c j • TauCeti.W1p.gradient (b j) x =
      c e.castSucc • TauCeti.W1p.gradient (b e.castSucc) x +
        c e.succ • TauCeti.W1p.gradient (b e.succ) x := by
    rw [← Finset.sum_subset (Finset.subset_univ (M.active e))
      (fun j _ hnj ↦ by rw [hxOut j hnj, smul_zero])]
    change ∑ j ∈ ({e.castSucc, e.succ} : Finset (Fin (N + 2))), _ = _
    rw [Finset.sum_pair hne]
  have hNeg : TauCeti.W1p.gradient (b e.castSucc) x = -TauCeti.W1p.gradient (b e.succ) x := by
    rw [hc1, sub_zero] at hComb
    exact eq_neg_of_add_eq_zero_left hComb
  rw [hxS, hAct, hNeg, smul_neg, sub_smul]
  abel

private lemma abs_clementNodeAvg_succ_sub_castSucc_le (N : ℕ) {K : ℝ≥0} {h : Vec1 → ℝ}
    (hh : LipschitzOnWith K h (closure (unitIntervalOpen : Set Vec1))) (e : Fin (N + 1)) :
    let w := w1pOfLipschitzOn isBounded_unitIntervalOpen hh
    let g1d : ℝ → ℝ := fun t ↦ (TauCeti.W1p.gradient w (WithLp.toLp 2 fun _ ↦ t)) 0
    |clementNodeAvg (unitIntervalFullNodalSupport N) h e.succ -
        clementNodeAvg (unitIntervalFullNodalSupport N) h e.castSucc| ≤
      ∫ t in patch3Interval N e, |g1d t| := by
  intro w g1d
  let supp := unitIntervalFullNodalSupport N
  let ι : ℝ → Vec1 := fun t ↦ WithLp.toLp 2 fun _ ↦ t
  let a_e : ℝ := Real.uniformMeshNode 0 1 (N + 1) (e.1 - 1)
  let b_e : ℝ := Real.uniformMeshNode 0 1 (N + 1) (min (e.1 + 2) (N + 1))
  have ha0 : (0 : ℝ) ≤ a_e :=
    (Real.uniformMeshNode_zero 0 1 (N + 1)).symm.trans_le
      (Real.uniformMeshNode_mono zero_le_one (N + 1) (Nat.zero_le _))
  have hb1 : b_e ≤ 1 :=
    (Real.uniformMeshNode_mono zero_le_one (N + 1) (min_le_right _ _)).trans_eq
      (Real.uniformMeshNode_self 0 1 (Nat.succ_ne_zero N))
  have hab_e : a_e ≤ b_e := Real.uniformMeshNode_mono zero_le_one (N + 1) (by omega)
  have hweak := hasWeakLineDerivOn_1d_of_w1p hh
  have hg1d_int : IntegrableOn g1d (Ioo (0 : ℝ) 1) volume := by
    let π : Vec1 → ℝ := fun x ↦ x 0
    have hfin : IsFiniteMeasure (volume.restrict (unitIntervalOpen : Set Vec1)) :=
      ⟨by rw [Measure.restrict_apply_univ, volume_unitIntervalOpen]; exact ENNReal.one_lt_top⟩
    have hmemG := Lp.memLp (TauCeti.W1p.gradient w)
    let gVec : Vec1 → ℝ := fun x ↦ (TauCeti.W1p.gradient w x) 0
    have hgVec_meas : AEStronglyMeasurable gVec
        (volume.restrict (unitIntervalOpen : Set Vec1)) :=
      ((PiLp.continuous_apply 2 _ (0 : Fin 1)).measurable.comp_aemeasurable
        hmemG.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    have hintVec : IntegrableOn gVec (unitIntervalOpen : Set Vec1) volume :=
      memLp_one_iff_integrable.mp <|
        (hmemG.norm.mono' hgVec_meas (Filter.Eventually.of_forall fun x ↦ by
          simpa [gVec] using
            PiLp.norm_apply_le (TauCeti.W1p.gradient w x) (0 : Fin 1))).mono_exponent
          (by norm_num)
    have hresEq := measurePreserving_euclid1EquivReal.symm.restrict_preimage_emb
      euclid1EquivReal.symm.measurableEmbedding (unitIntervalOpen : Set Vec1)
    have hpreSymm : euclid1EquivReal.symm ⁻¹' (unitIntervalOpen : Set Vec1) = Ioo (0 : ℝ) 1 := by
      ext t; rfl
    rw [hpreSymm] at hresEq
    exact (hresEq.integrable_comp_emb euclid1EquivReal.symm.measurableEmbedding).mpr hintVec
  have hι_cont : Continuous ι :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp (continuous_pi fun _ ↦ continuous_id)
  have hh1d_cont : ContinuousOn (fun t ↦ h (ι t)) (Icc (0 : ℝ) 1) :=
    hh.continuousOn.comp hι_cont.continuousOn fun t ht ↦ by
      rw [closure_unitIntervalOpen]; exact ht
  let M_e : ℝ := ∫ t in patch3Interval N e, |g1d t|
  have hM_e_nn : 0 ≤ M_e := integral_nonneg fun _ ↦ abs_nonneg _
  have hftc : ∀ s ∈ Icc a_e b_e, ∀ t ∈ Icc a_e b_e,
      |h (ι t) - h (ι s)| ≤ M_e := fun s hs t ht ↦ by
    have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨ha0.trans hs.1, hs.2.trans hb1⟩
    have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨ha0.trans ht.1, ht.2.trans hb1⟩
    rw [← hweak.integral_eq_sub hg1d_int hh1d_cont Filter.EventuallyEq.rfl hs01 ht01]
    wlog hst : s ≤ t generalizing s t
    · rw [intervalIntegral.integral_symm, abs_neg]
      exact this t ht s hs ht01 hs01 (le_of_not_ge hst)
    rw [intervalIntegral.integral_of_le hst]
    refine (abs_integral_le_integral_abs).trans ?_
    have hIntAbs : IntegrableOn (fun u ↦ |g1d u|) (Ioc a_e b_e) volume := by
      rw [integrableOn_Ioc_iff_integrableOn_Ioo]
      have hAbsIoo : IntegrableOn (fun u ↦ |g1d u|) (Ioo (0 : ℝ) 1) volume := hg1d_int.abs
      exact hAbsIoo.mono_set (patch3Interval_subset_Ioo N e)
    calc ∫ u in Ioc s t, |g1d u|
        ≤ ∫ u in Ioc a_e b_e, |g1d u| := setIntegral_mono_set hIntAbs
            (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
            (Filter.Eventually.of_forall fun _ hu ↦ ⟨hs.1.trans_lt hu.1, hu.2.trans ht.2⟩)
      _ = M_e := integral_Ioc_eq_integral_Ioo
  have havg_bound : ∀ (j : Fin (N + 2))
      (hs_meas : MeasurableSet (supp.supp j))
      (hs_sub : ∀ z ∈ supp.supp j, z 0 ∈ Icc a_e b_e),
      ∀ ⦃f₀ : ℝ⦄, (∀ z ∈ supp.supp j, |h z - f₀| ≤ M_e) →
        |clementNodeAvg supp h j - f₀| ≤ M_e := fun j hs_meas hs_sub f₀ hf₀ ↦ by
    have hltTop : volume (supp.supp j) < ⊤ :=
      (measure_mono (supp.supp_subset j)).trans_lt
        (isBounded_unitIntervalOpen.isCompact_closure.measure_lt_top (μ := volume))
    have hvolPos : 0 < (volume (supp.supp j)).toReal :=
      lt_of_lt_of_le (by positivity) (measure_unitIntervalFullNodalSupport_ge N j)
    have hfin : IsFiniteMeasure (volume.restrict (supp.supp j)) :=
      ⟨by rwa [Measure.restrict_apply_univ]⟩
    have hIntH : IntegrableOn h (supp.supp j) volume :=
      memLp_one_iff_integrable.mp <| ContinuousOn.memLp_restrict_of_subset_isCompact
        hh.continuousOn isBounded_unitIntervalOpen.isCompact_closure hs_meas (supp.supp_subset j) 1
    have hIntC : IntegrableOn (fun _ : Vec1 ↦ f₀) (supp.supp j) volume :=
      integrableOn_const (hs := hltTop.ne)
    have hdiff : clementNodeAvg supp h j - f₀ =
        (volume (supp.supp j)).toReal⁻¹ * ∫ z in supp.supp j, (h z - f₀) := by
      rw [integral_sub hIntH hIntC, setIntegral_const, smul_eq_mul, Measure.real_def, mul_sub,
        inv_mul_cancel_left₀ hvolPos.ne', clementNodeAvg_def]
    rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr hvolPos)]
    calc (volume (supp.supp j)).toReal⁻¹ * |∫ z in supp.supp j, (h z - f₀)|
        ≤ (volume (supp.supp j)).toReal⁻¹ * ∫ z in supp.supp j, |h z - f₀| :=
          mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (inv_nonneg.mpr hvolPos.le)
      _ ≤ (volume (supp.supp j)).toReal⁻¹ * ∫ _z in supp.supp j, M_e :=
          mul_le_mul_of_nonneg_left (setIntegral_mono_on (hIntH.sub hIntC).abs
            (integrableOn_const (hs := hltTop.ne)) hs_meas fun z hz ↦ hf₀ z hz)
            (inv_nonneg.mpr hvolPos.le)
      _ = M_e := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, inv_mul_cancel_left₀ hvolPos.ne']
  have hSubL : ∀ y ∈ supp.supp e.castSucc, y 0 ∈ Icc a_e b_e := fun y hy ↦
    ⟨hy.1, hy.2.trans (Real.uniformMeshNode_mono zero_le_one (N + 1) (by
      change min (e.1 + 1) (N + 1) ≤ min (e.1 + 2) (N + 1); omega))⟩
  have hSubR : ∀ z ∈ supp.supp e.succ, z 0 ∈ Icc a_e b_e := fun z hz ↦
    ⟨(Real.uniformMeshNode_mono zero_le_one (N + 1) (by
      change e.1 - 1 ≤ e.1 + 1 - 1; omega)).trans hz.1, hz.2⟩
  have hMid : ∀ y ∈ supp.supp e.castSucc, |clementNodeAvg supp h e.succ - h y| ≤ M_e :=
    fun y hy ↦ havg_bound e.succ (measurableSet_unitIntervalFullNodalSupport N e.succ) hSubR
      fun z hz ↦ by
        have hEqZ : ι (z 0) = z := by ext i; fin_cases i; rfl
        have hEqY : ι (y 0) = y := by ext i; fin_cases i; rfl
        simpa only [hEqZ, hEqY] using hftc (y 0) (hSubL y hy) (z 0) (hSubR z hz)
  have hFinal : |clementNodeAvg supp h e.castSucc - clementNodeAvg supp h e.succ| ≤ M_e :=
    havg_bound e.castSucc (measurableSet_unitIntervalFullNodalSupport N e.castSucc) hSubL
      fun y hy ↦ by rw [abs_sub_comm]; exact hMid y hy
  rwa [abs_sub_comm] at hFinal

/-- Explicit uniform `H^1(0, 1)` Clément stability bound (`C_Clem = 4`) for
`unitIntervalFullLagrangeFE N` and `unitIntervalFullNodalSupport N`. -/
theorem norm_clementInterpW1p_unitIntervalFull_le (N : ℕ) {K : ℝ≥0}
    {h : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hh : LipschitzOnWith K h (closure (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))))) :
    ‖clementInterpW1p isBounded_unitIntervalOpen (unitIntervalFullLagrangeFE N)
        (hasLipschitzBasisOn_unitIntervalFullLagrangeFE N) (unitIntervalFullNodalSupport N) h‖ ≤
      4 * ‖w1pOfLipschitzOn isBounded_unitIntervalOpen hh‖ := by
  let S := unitIntervalFullLagrangeFE N
  let hLip := hasLipschitzBasisOn_unitIntervalFullLagrangeFE N
  let supp := unitIntervalFullNodalSupport N
  let u := clementInterpW1p isBounded_unitIntervalOpen S hLip supp h
  let w := w1pOfLipschitzOn isBounded_unitIntervalOpen hh
  let c := clementNodeAvg supp h
  let M := unitIntervalFullCellCover N
  have hN1pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hfinO : IsFiniteMeasure (volume.restrict (unitIntervalOpen : Set Vec1)) :=
    ⟨by rw [Measure.restrict_apply_univ, volume_unitIntervalOpen]; exact ENNReal.one_lt_top⟩
  have hValSq : ‖TauCeti.W1p.value u‖ ^ 2 ≤ 4 * ‖TauCeti.W1p.value w‖ ^ 2 := by
    have hIntU : IntegrableOn (fun x ↦ (TauCeti.W1p.value u x) ^ 2)
        (unitIntervalOpen : Set Vec1) volume := by
      rw [IntegrableOn]
      simpa only [Real.norm_eq_abs, sq_abs] using
        (Lp.memLp (TauCeti.W1p.value u)).integrable_norm_pow'
    have hIntW : IntegrableOn (fun x ↦ (TauCeti.W1p.value w x) ^ 2)
        (unitIntervalOpen : Set Vec1) volume := by
      rw [IntegrableOn]
      simpa only [Real.norm_eq_abs, sq_abs] using
        (Lp.memLp (TauCeti.W1p.value w)).integrable_norm_pow'
    have hCellVal : ∀ e : Fin (N + 1),
        ∫ x in unitCellSet N e, (TauCeti.W1p.value u x) ^ 2 ≤
          (∫ j in supp.supp e.castSucc, (TauCeti.W1p.value w j) ^ 2) +
            (∫ j in supp.supp e.succ, (TauCeti.W1p.value w j) ^ 2) := fun e ↦ by
      have haeCell := ae_mono (Measure.restrict_mono (unitCellSet_subset N e) le_rfl)
        (value_clementInterpW1p_ae isBounded_unitIntervalOpen S hLip supp h)
      have hPtSq : ∀ x ∈ unitCellSet N e,
          (clementInterp S supp h x) ^ 2 ≤ (c e.castSucc) ^ 2 + (c e.succ) ^ 2 := fun x hx ↦ by
        have hne : e.castSucc ≠ e.succ := fun heq ↦ by have hv := congrArg Fin.val heq; simp at hv
        have hcSum : clementInterp S supp h x =
            c e.castSucc * S.basis e.castSucc x + c e.succ * S.basis e.succ x := by
          rw [clementInterp_def, ← Finset.sum_subset (Finset.subset_univ ({e.castSucc, e.succ} :
              Finset (Fin (N + 2)))) fun j _ hnj ↦ by
            have hj1 : j ≠ e.castSucc := fun heq ↦ hnj (by simp [heq])
            have hj2 : j ≠ e.succ := fun heq ↦ hnj (by simp [heq])
            rw [basis_unitIntervalFull_eq_zero_of_not_active N e hj1 hj2 hx, mul_zero],
            Finset.sum_pair hne]
        have hb1_nn : 0 ≤ S.basis e.castSucc x := by
          rw [unitIntervalFullLagrangeFE_basis]
          exact Real.hatBasisFun_nonneg 0 1 (N + 1) e.castSucc.1 (x 0)
        have hb2_nn : 0 ≤ S.basis e.succ x := by
          rw [unitIntervalFullLagrangeFE_basis]
          exact Real.hatBasisFun_nonneg 0 1 (N + 1) e.succ.1 (x 0)
        have hSum1 : S.basis e.castSucc x + S.basis e.succ x = 1 :=
          basis_unitIntervalFull_cell_sum_one N e hx
        have hMax : |clementInterp S supp h x| ≤ max |c e.castSucc| |c e.succ| := by
          rw [hcSum]
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg hb1_nn, abs_of_nonneg hb2_nn]
          calc |c e.castSucc| * S.basis e.castSucc x + |c e.succ| * S.basis e.succ x
              ≤ max |c e.castSucc| |c e.succ| * S.basis e.castSucc x +
                  max |c e.castSucc| |c e.succ| * S.basis e.succ x :=
                add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hb1_nn)
                  (mul_le_mul_of_nonneg_right (le_max_right _ _) hb2_nn)
            _ = max |c e.castSucc| |c e.succ| *
                  (S.basis e.castSucc x + S.basis e.succ x) := by ring
            _ = max |c e.castSucc| |c e.succ| := by rw [hSum1, mul_one]
        have hsq : (clementInterp S supp h x) ^ 2 ≤ (max |c e.castSucc| |c e.succ|) ^ 2 := by
          rw [← sq_abs (clementInterp S supp h x)]
          exact pow_le_pow_left₀ (abs_nonneg _) hMax 2
        rcases le_total |c e.castSucc| |c e.succ| with hle | hle
        · rw [max_eq_right hle, sq_abs] at hsq; linarith [sq_nonneg (c e.castSucc)]
        · rw [max_eq_left hle, sq_abs] at hsq; linarith [sq_nonneg (c e.succ)]
      have haeSq : ∀ᵐ x ∂volume.restrict (unitCellSet N e),
          (TauCeti.W1p.value u x) ^ 2 ≤ (c e.castSucc) ^ 2 + (c e.succ) ^ 2 := by
        filter_upwards [haeCell, ae_restrict_mem (measurableSet_unitCell N e)] with x hx hxC
        rw [hx]; exact hPtSq x hxC
      have hfinC : volume (unitCellSet N e) < ⊤ :=
        (measure_mono (unitCellSet_subset N e)).trans_lt
          (by rw [volume_unitIntervalOpen]; exact ENNReal.one_lt_top)
      have hIntCell : IntegrableOn (fun x ↦ (TauCeti.W1p.value u x) ^ 2)
          (unitCellSet N e) volume :=
        hIntU.mono_set (unitCellSet_subset N e)
      have hIntLe :=
        (integral_mono_ae hIntCell (integrableOn_const (hs := hfinC.ne)) haeSq).trans_eq
          (by rw [setIntegral_const, Measure.real_def, measure_unitCellSet, smul_eq_mul])
      have hAvg1 : (1 / ((N : ℝ) + 1)) * (c e.castSucc) ^ 2 ≤
          ∫ y in supp.supp e.castSucc, (TauCeti.W1p.value w y) ^ 2 := by
        have ha := abs_clementNodeAvg_le_l2_patch N e.castSucc hh
        rw [sq_abs] at ha
        calc (1 / ((N : ℝ) + 1)) * (c e.castSucc) ^ 2
            ≤ (1 / ((N : ℝ) + 1)) * (((N : ℝ) + 1) *
                ∫ y in supp.supp e.castSucc, (TauCeti.W1p.value w y) ^ 2) :=
              mul_le_mul_of_nonneg_left ha (by positivity)
          _ = ∫ y in supp.supp e.castSucc, (TauCeti.W1p.value w y) ^ 2 := by
              field_simp [hN1pos.ne']
      have hAvg2 : (1 / ((N : ℝ) + 1)) * (c e.succ) ^ 2 ≤
          ∫ y in supp.supp e.succ, (TauCeti.W1p.value w y) ^ 2 := by
        have ha := abs_clementNodeAvg_le_l2_patch N e.succ hh
        rw [sq_abs] at ha
        calc (1 / ((N : ℝ) + 1)) * (c e.succ) ^ 2
            ≤ (1 / ((N : ℝ) + 1)) * (((N : ℝ) + 1) *
                ∫ y in supp.supp e.succ, (TauCeti.W1p.value w y) ^ 2) :=
              mul_le_mul_of_nonneg_left ha (by positivity)
          _ = ∫ y in supp.supp e.succ, (TauCeti.W1p.value w y) ^ 2 := by
              field_simp [hN1pos.ne']
      linarith [hIntLe, hAvg1, hAvg2]
    have hCover : (∫ x in (unitIntervalOpen : Set Vec1), (TauCeti.W1p.value u x) ^ 2) ≤
        ∑ e : Fin (N + 1), ∫ x in unitCellSet N e, (TauCeti.W1p.value u x) ^ 2 := by
      have hIndInt (e : Fin (N + 1)) := hIntU.indicator (measurableSet_unitCell N e)
      refine (integral_mono_ae hIntU (integrable_finsetSum Finset.univ fun e _ ↦ hIndInt e)
        ?_).trans_eq ?_
      · filter_upwards [M.ae_mem_iUnion] with x hx
        obtain ⟨e₀, he₀⟩ := mem_iUnion.mp hx
        rw [(indicator_of_mem he₀ (fun y ↦ (TauCeti.W1p.value u y) ^ 2)).symm]
        exact Finset.single_le_sum (fun _ _ ↦ indicator_nonneg (fun _ _ ↦ sq_nonneg _) x)
          (Finset.mem_univ e₀)
      · rw [integral_finsetSum Finset.univ fun e _ ↦ hIndInt e]
        exact Finset.sum_congr rfl fun e _ ↦ by
          rw [setIntegral_indicator (measurableSet_unitCell N e),
            inter_eq_right.mpr (unitCellSet_subset N e)]
    have hSum1 : (∑ e : Fin (N + 1), ∫ y in supp.supp e.castSucc, (TauCeti.W1p.value w y) ^ 2) ≤
        ∑ j : Fin (N + 2), ∫ y in supp.supp j, (TauCeti.W1p.value w y) ^ 2 := by
      have hMap : (∑ e : Fin (N + 1), ∫ y in supp.supp e.castSucc, (TauCeti.W1p.value w y) ^ 2) =
          ∑ j ∈ Finset.univ.map ⟨Fin.castSucc, Fin.castSucc_injective _⟩,
            ∫ y in supp.supp j, (TauCeti.W1p.value w y) ^ 2 :=
        (Finset.sum_map Finset.univ ⟨Fin.castSucc, Fin.castSucc_injective _⟩
          (fun j ↦ ∫ y in supp.supp j, (TauCeti.W1p.value w y) ^ 2)).symm
      rw [hMap]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun _ _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    have hSum2 : (∑ e : Fin (N + 1), ∫ y in supp.supp e.succ, (TauCeti.W1p.value w y) ^ 2) ≤
        ∑ j : Fin (N + 2), ∫ y in supp.supp j, (TauCeti.W1p.value w y) ^ 2 := by
      have hMap : (∑ e : Fin (N + 1), ∫ y in supp.supp e.succ, (TauCeti.W1p.value w y) ^ 2) =
          ∑ j ∈ Finset.univ.map ⟨Fin.succ, Fin.succ_injective _⟩,
            ∫ y in supp.supp j, (TauCeti.W1p.value w y) ^ 2 :=
        (Finset.sum_map Finset.univ ⟨Fin.succ, Fin.succ_injective _⟩
          (fun j ↦ ∫ y in supp.supp j, (TauCeti.W1p.value w y) ^ 2)).symm
      rw [hMap]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun _ _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    have hPatch := sum_setIntegral_nodalSupport_le N hIntW (fun _ ↦ sq_nonneg _)
    rw [← TauCeti.W1p.integral_value_sq_eq_norm_value_sq u,
      ← TauCeti.W1p.integral_value_sq_eq_norm_value_sq w]
    calc ∫ x in (unitIntervalOpen : Set Vec1), (TauCeti.W1p.value u x) ^ 2
        ≤ ∑ e : Fin (N + 1), ∫ x in unitCellSet N e, (TauCeti.W1p.value u x) ^ 2 := hCover
      _ ≤ ∑ e : Fin (N + 1), ((∫ y in supp.supp e.castSucc, (TauCeti.W1p.value w y) ^ 2) +
            (∫ y in supp.supp e.succ, (TauCeti.W1p.value w y) ^ 2)) :=
          Finset.sum_le_sum fun e _ ↦ hCellVal e
      _ = (∑ e : Fin (N + 1), ∫ y in supp.supp e.castSucc, (TauCeti.W1p.value w y) ^ 2) +
            (∑ e : Fin (N + 1), ∫ y in supp.supp e.succ, (TauCeti.W1p.value w y) ^ 2) := by
          rw [Finset.sum_add_distrib]
      _ ≤ 2 * ∑ j : Fin (N + 2), ∫ y in supp.supp j, (TauCeti.W1p.value w y) ^ 2 := by
          linarith [hSum1, hSum2]
      _ ≤ 4 * ∫ y in (unitIntervalOpen : Set Vec1), (TauCeti.W1p.value w y) ^ 2 := by linarith
  have hGradSq : ‖TauCeti.W1p.gradient u‖ ^ 2 ≤ 9 * ‖TauCeti.W1p.gradient w‖ ^ 2 := by
    let g1d : ℝ → ℝ := fun t ↦ (TauCeti.W1p.gradient w (WithLp.toLp 2 fun _ ↦ t)) 0
    have hresEq := measurePreserving_euclid1EquivReal.symm.restrict_preimage_emb
      euclid1EquivReal.symm.measurableEmbedding (unitIntervalOpen : Set Vec1)
    have hpreSymm : euclid1EquivReal.symm ⁻¹' (unitIntervalOpen : Set Vec1) = Ioo (0 : ℝ) 1 := by
      ext t; rfl
    rw [hpreSymm] at hresEq
    have hmemG := Lp.memLp (TauCeti.W1p.gradient w)
    let gVec : Vec1 → ℝ := fun x ↦ (TauCeti.W1p.gradient w x) 0
    have hgVec_meas : AEStronglyMeasurable gVec (volume.restrict (unitIntervalOpen : Set Vec1)) :=
      ((PiLp.continuous_apply 2 _ (0 : Fin 1)).measurable.comp_aemeasurable
        hmemG.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    have hg1d_meas : AEStronglyMeasurable g1d (volume.restrict (Ioo (0 : ℝ) 1)) :=
      (hresEq.aestronglyMeasurable_comp_iff euclid1EquivReal.symm.measurableEmbedding).mpr
        hgVec_meas
    have hgVecSq_int :
        IntegrableOn (fun x ↦ (gVec x) ^ 2) (unitIntervalOpen : Set Vec1) volume := by
      have hnorm : (fun x ↦ (gVec x) ^ 2) = fun x ↦ ‖TauCeti.W1p.gradient w x‖ ^ 2 := by
        ext x; dsimp only [gVec]; rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
      rw [hnorm]; exact hmemG.integrable_norm_pow'
    have hg1dSq_int : IntegrableOn (fun t ↦ (g1d t) ^ 2) (Ioo (0 : ℝ) 1) volume :=
      (hresEq.integrable_comp_emb euclid1EquivReal.symm.measurableEmbedding).mpr hgVecSq_int
    have hg1d_memLp : MemLp g1d 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
      (memLp_two_iff_integrable_sq hg1d_meas).mpr hg1dSq_int
    have hNormG_eq : ∫ t in Ioo (0 : ℝ) 1, (g1d t) ^ 2 = ‖TauCeti.W1p.gradient w‖ ^ 2 := by
      rw [← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq w]
      rw [← hpreSymm, ← measurePreserving_euclid1EquivReal.symm.setIntegral_preimage_emb
        euclid1EquivReal.symm.measurableEmbedding
        (fun x : Vec1 ↦ ‖TauCeti.W1p.gradient w x‖ ^ 2) (unitIntervalOpen : Set Vec1)]
      refine setIntegral_congr_ae measurableSet_Ioo (Filter.Eventually.of_forall fun t _ ↦ ?_)
      change (TauCeti.W1p.gradient w (euclid1EquivReal.symm t) 0) ^ 2 =
        ‖TauCeti.W1p.gradient w (euclid1EquivReal.symm t)‖ ^ 2
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
    have hCellGrad : ∀ e : Fin (N + 1),
        ∫ x in unitCellSet N e, ‖TauCeti.W1p.gradient u x‖ ^ 2 ≤
          3 * ∫ t in patch3Interval N e, (g1d t) ^ 2 := fun e ↦ by
      let bSucc := S.basisW1p isBounded_unitIntervalOpen hLip e.succ
      let d := c e.succ - c e.castSucc
      have haeEq : ∀ᵐ x ∂volume.restrict (unitCellSet N e),
          ‖TauCeti.W1p.gradient u x‖ ^ 2 = d ^ 2 * ‖TauCeti.W1p.gradient bSucc x‖ ^ 2 := by
        filter_upwards [gradient_clementInterpW1p_cell_ae N h e] with x hx
        rw [hx, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have hEq1 : ∫ x in unitCellSet N e, ‖TauCeti.W1p.gradient u x‖ ^ 2 =
          d ^ 2 * ∫ x in unitCellSet N e, ‖TauCeti.W1p.gradient bSucc x‖ ^ 2 := by
        rw [integral_congr_ae haeEq, integral_const_mul]
      have hBasis := norm_gradient_unitIntervalFull_cell_le N e e.succ
      have hBasis' : ∫ x in unitCellSet N e, ‖TauCeti.W1p.gradient bSucc x‖ ^ 2 ≤
          (N : ℝ) + 1 := by
        refine hBasis.trans_eq ?_
        field_simp [hN1pos.ne']
      have hDiff : d ^ 2 ≤ (3 / ((N : ℝ) + 1)) * ∫ t in patch3Interval N e, (g1d t) ^ 2 := by
        have hltP : volume (patch3Interval N e) < ⊤ :=
          (measure_mono (patch3Interval_subset_Ioo N e)).trans_lt
            (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
        have hfinP : IsFiniteMeasure (volume.restrict (patch3Interval N e)) :=
          ⟨by rwa [Measure.restrict_apply_univ]⟩
        have hmem1 : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 (volume.restrict (patch3Interval N e)) :=
          memLp_const 1
        have hmemG : MemLp (fun t ↦ |g1d t|) 2 (volume.restrict (patch3Interval N e)) :=
          (hg1d_memLp.mono_measure (Measure.restrict_mono (patch3Interval_subset_Ioo N e)
            le_rfl)).abs
        have hCS := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hmem1 hmemG
        simp only [one_mul, integral_const, Measure.real_def, Measure.restrict_apply_univ,
          smul_eq_mul, one_pow, mul_one, sq_abs] at hCS
        have hd0 := abs_clementNodeAvg_succ_sub_castSucc_le N hh e
        have hdSq : d ^ 2 ≤ (∫ t in patch3Interval N e, |g1d t|) ^ 2 := by
          rw [← sq_abs d]
          exact pow_le_pow_left₀ (abs_nonneg _) hd0 2
        refine hdSq.trans (hCS.trans (mul_le_mul_of_nonneg_right
          (volume_patch3Interval_le N e) (integral_nonneg fun _ ↦ sq_nonneg _)))
      calc ∫ x in unitCellSet N e, ‖TauCeti.W1p.gradient u x‖ ^ 2
          = d ^ 2 * ∫ x in unitCellSet N e, ‖TauCeti.W1p.gradient bSucc x‖ ^ 2 := hEq1
        _ ≤ d ^ 2 * ((N : ℝ) + 1) := mul_le_mul_of_nonneg_left hBasis' (sq_nonneg d)
        _ ≤ ((3 / ((N : ℝ) + 1)) * ∫ t in patch3Interval N e, (g1d t) ^ 2) * ((N : ℝ) + 1) :=
            mul_le_mul_of_nonneg_right hDiff hN1pos.le
        _ = 3 * ∫ t in patch3Interval N e, (g1d t) ^ 2 := by field_simp [hN1pos.ne']
    have hIntGradU : Integrable (fun x ↦ ‖TauCeti.W1p.gradient u x‖ ^ 2)
        (volume.restrict (unitIntervalOpen : Set Vec1)) :=
      (Lp.memLp (TauCeti.W1p.gradient u)).integrable_norm_pow'
    have hCover : (∫ x in (unitIntervalOpen : Set Vec1), ‖TauCeti.W1p.gradient u x‖ ^ 2) ≤
        ∑ e : Fin (N + 1), ∫ x in unitCellSet N e, ‖TauCeti.W1p.gradient u x‖ ^ 2 := by
      have hIndInt (e : Fin (N + 1)) := hIntGradU.indicator (measurableSet_unitCell N e)
      refine (integral_mono_ae hIntGradU (integrable_finsetSum Finset.univ fun e _ ↦ hIndInt e)
        ?_).trans_eq ?_
      · filter_upwards [M.ae_mem_iUnion] with x hx
        obtain ⟨e₀, he₀⟩ := mem_iUnion.mp hx
        rw [(indicator_of_mem he₀ (fun y ↦ ‖TauCeti.W1p.gradient u y‖ ^ 2)).symm]
        exact Finset.single_le_sum (fun _ _ ↦ indicator_nonneg (fun _ _ ↦ sq_nonneg _) x)
          (Finset.mem_univ e₀)
      · rw [integral_finsetSum Finset.univ fun e _ ↦ hIndInt e]
        exact Finset.sum_congr rfl fun e _ ↦ by
          rw [setIntegral_indicator (measurableSet_unitCell N e),
            inter_eq_right.mpr (unitCellSet_subset N e)]
    rw [← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq u, ← hNormG_eq]
    calc ∫ x in (unitIntervalOpen : Set Vec1), ‖TauCeti.W1p.gradient u x‖ ^ 2
        ≤ ∑ e : Fin (N + 1), ∫ x in unitCellSet N e, ‖TauCeti.W1p.gradient u x‖ ^ 2 := hCover
      _ ≤ ∑ e : Fin (N + 1), 3 * ∫ t in patch3Interval N e, (g1d t) ^ 2 :=
          Finset.sum_le_sum fun e _ ↦ hCellGrad e
      _ = 3 * ∑ e : Fin (N + 1), ∫ t in patch3Interval N e, (g1d t) ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ 3 * (3 * ∫ t in Ioo (0 : ℝ) 1, (g1d t) ^ 2) := mul_le_mul_of_nonneg_left
          (sum_setIntegral_patch3Interval_le N hg1dSq_int (fun _ ↦ sq_nonneg _)) (by norm_num)
      _ = 9 * ∫ t in Ioo (0 : ℝ) 1, (g1d t) ^ 2 := by ring
  have hTotalSq : ‖u‖ ^ 2 ≤ (4 * ‖w‖) ^ 2 := by
    rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u, mul_pow,
      TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq w]
    linarith [hValSq, hGradSq, sq_nonneg ‖TauCeti.W1p.value w‖, sq_nonneg ‖TauCeti.W1p.gradient w‖]
  have hrt := Real.sqrt_le_sqrt hTotalSq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hrt

end Clement1DStability

end Papers.arxiv_2409_08362
