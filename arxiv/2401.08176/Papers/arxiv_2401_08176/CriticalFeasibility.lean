module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Regina S. Burachik, C. Yalçın Kaya, Walaa
   M. Moursi, "Infeasible and Critically Feasible Optimal Control", arXiv:2401.08176 (v1),
   https://arxiv.org/abs/2401.08176. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.LosslessConvexification
public import Mathlib.Analysis.Analytic.Basic
public import Papers.arxiv_2401_08176.DuhamelAndSets

import PaperLib.Analysis.ODE.AnalyticSystem
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.LinearAlgebra.Dimension.Submodule
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Critical Feasibility, Maximum Principle for (Pcf2), and Repaired Theorem 4

Formalizes Section 4.1--4.2 (`infeas_OC.tex`, lines 517--615) of Burachik, Kaya, and Moursi,
*Infeasible and Critically Feasible Optimal Control* (`arXiv:2401.08176v1`).

## Main declarations and source correspondence

- Critical bound existence, attainment, monotonicity, and `(Pcf1)` $L^\infty$ equivalence
  (lines 520--544): `exists_symmBox_inter_nonempty_of_nonempty_setA`, `criticalBound_nonneg`,
  `not_isFeasible_symmBox_of_lt_criticalBound`, `exists_isCriticallyFeasible`,
  `isFeasible_symmBox_of_criticalBound_le`, `criticalBound_eq_sInf_controlLInfNorm`,
  `isCriticallyFeasible_iff_controlLInfNorm`.
- Maximum Principle for `(Pcf2)` (lines 546--593, `\eqref{adjoint_mu}`, `\eqref{opt_w}`,
  `\eqref{opt_wi}`): `pcf2_maximumPrinciple`.
- Repaired Theorem 4 (`\label{theo:crit}`, `\eqref{u_crit_feas}`, Remark, lines 595--615):
  `criticallyFeasible_no_singular_arc`, `criticallyFeasible_bangBang_ae_of_analytic`,
  `criticallyFeasible_bangBang_ae_lti`, `criticallyFeasible_gap_zero_remark`.

## Formalization Notes

Theorem 4 in `infeas_OC.tex` claims a.e. bang--bang behavior from smoothness alone by ruling out
nontrivial singular intervals, overlooking fat Cantor zero sets of $C^\infty$ switching functions.
`criticallyFeasible_no_singular_arc` gives the valid no-singular-arc form under continuity, while
`criticallyFeasible_bangBang_ae_of_analytic` and `criticallyFeasible_bangBang_ae_lti` repair a.e.
bang--bang recovery for real-analytic LTV and Kalman-controllable LTI systems.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Operator

namespace Papers.arxiv_2401_08176

/-! ### 1. Private auxiliary lemmas -/

section AuxHelpers

private lemma isFiniteMeasure_unitIoo_cf :
    IsFiniteMeasure (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) := ⟨by simp⟩

private def projIccMat {a b : ℕ} (M : ℝ → Matrix (Fin a) (Fin b) ℝ) :
    ℝ → Matrix (Fin a) (Fin b) ℝ := fun t ↦ M (Set.projIcc 0 1 zero_le_one t)

private lemma continuous_projIccMat {a b : ℕ} {M : ℝ → Matrix (Fin a) (Fin b) ℝ}
    (hM : ContinuousOn M (Set.Icc (0 : ℝ) 1)) : Continuous (projIccMat M) :=
  hM.comp_continuous continuous_projIcc.subtype_val fun t ↦
    (Set.projIcc (0 : ℝ) 1 zero_le_one t).2

private lemma projIccMat_eq_of_mem {a b : ℕ} (M : ℝ → Matrix (Fin a) (Fin b) ℝ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : projIccMat M t = M t := by
  simp only [projIccMat, Set.projIcc_of_mem zero_le_one ht]

private lemma setA_eq_projIccMat {n m r : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (φ : (Fin n → ℝ) × (Fin n → ℝ) →ᵃ[ℝ] (Fin r → ℝ)) :
    setA A B φ = setA (projIccMat A) (projIccMat B) φ := by
  ext u; simp only [mem_setA_iff, solvesStateODE_iff]
  refine exists_congr fun x ↦ and_congr_left fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
  · filter_upwards [h, ae_restrict_mem measurableSet_Ioo] with t ht htIoo i
    have htIcc := Ioo_subset_Icc_self htIoo
    simpa [projIccMat_eq_of_mem A htIcc, projIccMat_eq_of_mem B htIcc] using ht i

private lemma zero_mem_symmBox {m : ℕ} {a : ℝ} (ha : 0 ≤ a) :
    (0 : ControlSpace m) ∈ symmBox a := (mem_symmBox_iff a 0).mpr (by
  filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin m)) 2
    (volume.restrict (Set.Ioo (0 : ℝ) 1))] with t ht i
  have h0 : (0 : ControlSpace m) t i = 0 := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v i) ht
  rw [h0]; exact ⟨neg_nonpos.mpr ha, ha⟩)

private lemma smul_mem_symmBox {m : ℕ} {a : ℝ} (c : ℝ) {u : ControlSpace m}
    (hu : u ∈ symmBox a) : c • u ∈ symmBox (|c| * a) := by
  rw [mem_symmBox_iff] at hu ⊢
  filter_upwards [hu, Lp.coeFn_smul c u] with t ht hsm i
  have hsc : (c • u) t i = c * u t i := by
    simpa [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul] using
      congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v i) hsm
  rw [hsc]; refine abs_le.mp ?_; rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr (ht i)) (abs_nonneg c)

private lemma inv_smul_mem_symmBox_one {m : ℕ} {a : ℝ} (ha : 0 < a) {u : ControlSpace m}
    (hu : u ∈ symmBox a) : (1 / a) • u ∈ symmBox 1 := by
  have hsc : |1 / a| * a = 1 := by
    rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / a)]; field_simp [ha.ne']
  have h := smul_mem_symmBox (1 / a) hu; rwa [hsc] at h

private lemma hasDerivAt_adjointPropagator {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hA : Continuous A) (lmd₁ : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ (Matrix.stateTransitionMatrix A 1 s)ᵀ *ᵥ lmd₁)
      (-(A t)ᵀ *ᵥ ((Matrix.stateTransitionMatrix A 1 t)ᵀ *ᵥ lmd₁)) t := by
  refine hasDerivAt_pi.mpr fun i ↦ ?_
  rw [show (fun s ↦ ((Matrix.stateTransitionMatrix A 1 s)ᵀ *ᵥ lmd₁) i) =
      fun s ↦ ∑ j : Fin n, Matrix.stateTransitionMatrix A 1 s j i * lmd₁ j by
    ext s; simp [Matrix.mulVec, dotProduct]]
  have hdΦ := Matrix.hasDerivAt_stateTransitionMatrix_right hA 1 t
  refine (HasDerivAt.fun_sum fun j _ ↦
    ((hasDerivAt_pi.mp (hasDerivAt_pi.mp hdΦ j) i).mul_const (lmd₁ j))).congr_deriv ?_
  simp only [Matrix.neg_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, neg_mul, Finset.sum_neg_distrib, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma stateTransitionMatrix_transpose_mulVec_cancel {n : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : Continuous A) (t s : ℝ) (v : Fin n → ℝ) :
    (Matrix.stateTransitionMatrix A s t)ᵀ *ᵥ
      ((Matrix.stateTransitionMatrix A t s)ᵀ *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
    Matrix.stateTransitionMatrix_mul_swap hA t s, Matrix.transpose_one, Matrix.one_mulVec]

private lemma adjointPropagator_ne_zero {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hA : Continuous A) {lmd₁ : Fin n → ℝ} (hlmd₁ : lmd₁ ≠ 0) (t : ℝ) :
    (Matrix.stateTransitionMatrix A 1 t)ᵀ *ᵥ lmd₁ ≠ 0 := fun h0 ↦ hlmd₁ (by
  rw [← stateTransitionMatrix_transpose_mulVec_cancel hA 1 t lmd₁, h0, Matrix.mulVec_zero])

private lemma adjointSolution_eq_propagator_transpose {n : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : Continuous A) {lmd : ℝ → Fin n → ℝ}
    (hlmd : IsAdjointSolution A lmd) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    lmd t = (Matrix.stateTransitionMatrix A 1 t)ᵀ *ᵥ lmd 1 := by
  rw [isAdjointSolution_iff] at hlmd
  let g : ℝ → Fin n → ℝ := fun s ↦ (Matrix.stateTransitionMatrix A s 1)ᵀ *ᵥ lmd s
  have hg_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt g 0 (Set.Icc (0 : ℝ) 1) s := by
    intro s hs; refine hasDerivWithinAt_pi.mpr fun i ↦ ?_
    rw [show (fun r ↦ g r i) =
        fun r ↦ ∑ j : Fin n, Matrix.stateTransitionMatrix A r 1 j i * lmd r j by
      ext r; simp [g, Matrix.mulVec, dotProduct]]
    have hdΦ := (Matrix.hasDerivAt_stateTransitionMatrix_left hA s 1).hasDerivWithinAt
      (s := Set.Icc (0 : ℝ) 1)
    refine (HasDerivWithinAt.fun_sum fun j _ ↦
      ((hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp hdΦ j) i).mul
        (hasDerivWithinAt_pi.mp (hlmd.2 s hs) j))).congr_deriv ?_
    simp only [Pi.zero_apply, Matrix.mul_apply, Matrix.neg_apply, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, neg_mul, mul_neg, Finset.sum_mul, Finset.mul_sum,
      Finset.sum_neg_distrib, Finset.sum_add_distrib]
    have hswap :
        ∑ j : Fin n, ∑ k : Fin n, A s j k * Matrix.stateTransitionMatrix A s 1 k i * lmd s j =
        ∑ j : Fin n, ∑ k : Fin n,
          Matrix.stateTransitionMatrix A s 1 j i * (A s k j * lmd s k) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hswap, add_neg_cancel]
  have hgt : (Matrix.stateTransitionMatrix A t 1)ᵀ *ᵥ lmd t = lmd 1 :=
    ((convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
      (fun s hs ↦ (hg_deriv s hs).differentiableWithinAt)
      (fun s hs ↦ by
        rw [(hg_deriv s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc zero_lt_one s hs)]
        ext x; simp) ht (Set.right_mem_Icc.mpr zero_le_one)).trans
      (by simp [g, Matrix.stateTransitionMatrix_self hA 1])
  rw [← stateTransitionMatrix_transpose_mulVec_cancel hA t 1 (lmd t), hgt]

private lemma intervalIntegrable_dotProduct_control {m : ℕ}
    {g : ℝ → Fin m → ℝ} (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1)) (u : ControlSpace m) :
    IntervalIntegrable (fun s ↦ g s ⬝ᵥ ⇑(u s)) volume 0 1 := by
  have _ := isFiniteMeasure_unitIoo_cf
  rw [show (fun s ↦ g s ⬝ᵥ ⇑(u s)) = ∑ i : Fin m, fun s ↦ g s i * u s i by
    ext s; simp [dotProduct]]
  refine IntervalIntegrable.sum Finset.univ fun i _ ↦
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr ?_
  have hgi_c : ContinuousOn (fun s ↦ g s i) (Set.Icc (0 : ℝ) 1) :=
    (continuous_apply i).comp_continuousOn hg
  let proji : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin m ↦ ℝ) i
  exact (hgi_c.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
    Ioo_subset_Icc_self 2).integrable_mul (proji.comp_memLp' (Lp.memLp u))

private lemma duhamel_adjoint_pairing {n m : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    (hA : Continuous A) (hB : Continuous B) (lmd₁ : Fin n → ℝ) (w : ControlSpace m) :
    ∫ s in (0 : ℝ)..1,
        ((B s)ᵀ *ᵥ ((Matrix.stateTransitionMatrix A 1 s)ᵀ *ᵥ lmd₁)) ⬝ᵥ ⇑(w s) =
      lmd₁ ⬝ᵥ duhamelTerminalState A B w := by
  have _ := isFiniteMeasure_unitIoo_cf
  let L : (Fin n → ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ lmd₁ ⬝ᵥ v, map_add' := dotProduct_add lmd₁
      map_smul' := fun c v ↦ by simp [dotProduct_smul] }
  have hΦ : Continuous fun s ↦ Matrix.stateTransitionMatrix A 1 s :=
    (Matrix.continuous_stateTransitionMatrix hA).comp (continuous_const.prodMk continuous_id)
  have hΦB : Continuous fun s ↦ Matrix.stateTransitionMatrix A 1 s * B s :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_finsetSum Finset.univ fun k _ ↦
      ((continuous_apply k).comp ((continuous_apply i : Continuous fun M : _ ↦ M i).comp hΦ)).mul
      ((continuous_apply j).comp ((continuous_apply k : Continuous fun M : _ ↦ M k).comp hB))
  have hint : IntervalIntegrable
      (fun s ↦ Matrix.stateTransitionMatrix A 1 s *ᵥ (B s *ᵥ ⇑(w s))) volume 0 1 := by
    rw [show (fun s ↦ Matrix.stateTransitionMatrix A 1 s *ᵥ (B s *ᵥ ⇑(w s))) =
        ∑ i : Fin n, fun s ↦ Pi.single (M := fun _ : Fin n ↦ ℝ) i
          (((Matrix.stateTransitionMatrix A 1 s * B s) *ᵥ ⇑(w s)) i) by
      ext s i; simp [Pi.single_apply, Matrix.mulVec_mulVec]]
    refine IntervalIntegrable.sum Finset.univ fun i _ ↦ ?_
    let si := (LinearMap.single ℝ (fun _ : Fin n ↦ ℝ) i).toContinuousLinearMap
    have hi := intervalIntegrable_dotProduct_control
      (((continuous_apply i : Continuous fun M : _ ↦ M i).comp hΦB).continuousOn) w
    exact ⟨si.integrable_comp hi.1, si.integrable_comp hi.2⟩
  rw [duhamelTerminalState_def]
  change _ = L (∫ s in (0 : ℝ)..1, Matrix.stateTransitionMatrix A 1 s *ᵥ (B s *ᵥ ⇑(w s)))
  rw [← L.intervalIntegral_comp_comm hint]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  change ((B s)ᵀ *ᵥ ((Matrix.stateTransitionMatrix A 1 s)ᵀ *ᵥ lmd₁)) ⬝ᵥ ⇑(w s) =
    lmd₁ ⬝ᵥ (Matrix.stateTransitionMatrix A 1 s *ᵥ (B s *ᵥ ⇑(w s)))
  rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Matrix.mulVec_mulVec,
    ← Matrix.dotProduct_transpose_mulVec, dotProduct_comm]

private lemma zero_mem_interior_of_convex_symm_span {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {K : Set E}
    (hK_conv : Convex ℝ K) (hK_zero : (0 : E) ∈ K) (hK_neg : ∀ x ∈ K, -x ∈ K)
    (hK_span : Submodule.span ℝ K = ⊤) :
    ∃ δ : ℝ, 0 < δ ∧ Metric.ball (0 : E) δ ⊆ K := by
  let d : ℕ := Module.finrank ℝ E
  obtain ⟨v, hv_li, hv_mem⟩ := Submodule.le_finrank_span_iff_exists_linearIndependent.mp
    (show d ≤ Module.finrank ℝ (Submodule.span ℝ K) by rw [hK_span, finrank_top])
  let b := basisOfLinearIndependentOfCardEqFinrank' v hv_li (Fintype.card_fin d)
  let ψ : E → ℝ := fun x ↦ ∑ i : Fin d, |b.equivFun x i|
  have hopen : IsOpen (ψ ⁻¹' Set.Iio (1 : ℝ)) := isOpen_Iio.preimage
    (continuous_finsetSum Finset.univ fun i _ ↦
      (((LinearMap.proj i).comp b.equivFun.toLinearMap).continuous_of_finiteDimensional).abs)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hopen 0 (by simp [ψ])
  refine ⟨δ, hδ_pos, fun x hx ↦ ?_⟩
  let c : Fin d → ℝ := fun i ↦ b.equivFun x i
  let pt : Option (Fin d) → E := Option.elim' 0 fun i ↦ if 0 ≤ c i then b i else -b i
  let wt : Option (Fin d) → ℝ := Option.elim' (1 - ∑ i : Fin d, |c i|) fun i ↦ |c i|
  have hwt_nn : ∀ o ∈ (Finset.univ : Finset (Option (Fin d))), 0 ≤ wt o := fun o _ ↦ by
    cases o with | none => exact sub_nonneg.mpr (hδ_sub hx).le | some _ => exact abs_nonneg _
  have hwt_sum : ∑ o : Option (Fin d), wt o = 1 := by
    rw [Fintype.sum_option]; simp only [wt, Option.elim']; ring
  have hpt_mem : ∀ o ∈ (Finset.univ : Finset (Option (Fin d))), pt o ∈ K := fun o _ ↦ by
    cases o with
    | none => exact hK_zero
    | some i =>
      have hbi : b i ∈ K := by
        simpa [b, coe_basisOfLinearIndependentOfCardEqFinrank'] using hv_mem i
      simp only [pt, Option.elim']; split_ifs <;> [exact hbi; exact hK_neg _ hbi]
  have hx_eq : ∑ o : Option (Fin d), wt o • pt o = x := by
    rw [Fintype.sum_option]; simp only [wt, pt, Option.elim', smul_zero, zero_add]
    have hterm : ∀ i : Fin d, |c i| • (if 0 ≤ c i then b i else -b i) = c i • b i := fun i ↦ by
      split_ifs with hci
      · rw [abs_of_nonneg hci]
      · rw [abs_of_neg (not_le.mp hci), neg_smul, smul_neg, neg_neg]
    simp_rw [hterm]; exact b.sum_equivFun x
  exact hx_eq ▸ hK_conv.sum_mem hwt_nn hwt_sum hpt_mem

end AuxHelpers

/-! ### 2. Critical bound existence, monotonicity, attainment, and (Pcf1) equivalence -/

section CriticalBoundProps

/-- If $\mathcal{A}$ is nonempty and $A, B$ are continuous on $[0, 1]$, then $\mathcal{A}$ meets
some symmetric control box $\mathcal{B}_a$ with $a \ge 0$. -/
theorem exists_symmBox_inter_nonempty_of_nonempty_setA {n m r : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    (hA : ContinuousOn A (Set.Icc (0 : ℝ) 1)) (hB : ContinuousOn B (Set.Icc (0 : ℝ) 1))
    {φ : (Fin n → ℝ) × (Fin n → ℝ) →ᵃ[ℝ] (Fin r → ℝ)}
    (hne : (setA A B φ).Nonempty) :
    ∃ a : ℝ, 0 ≤ a ∧ (setA A B φ ∩ symmBox a).Nonempty := by
  let A' := projIccMat A; let B' := projIccMat B
  have hA' := continuous_projIccMat hA; have hB' := continuous_projIccMat hB
  rw [setA_eq_projIccMat A B φ] at hne ⊢
  obtain ⟨u₀, hu₀⟩ := hne
  let W : Submodule ℝ (ControlSpace m) :=
    { carrier := {u : ControlSpace m | ∃ a : ℝ, 0 ≤ a ∧ u ∈ symmBox a}
      zero_mem' := ⟨0, le_rfl, zero_mem_symmBox le_rfl⟩
      add_mem' := fun {u v} ⟨a, ha, hua⟩ ⟨b, hb, hvb⟩ ↦
        ⟨a + b, add_nonneg ha hb, (mem_symmBox_iff _ _).mpr (by
          filter_upwards [(mem_symmBox_iff _ _).mp hua, (mem_symmBox_iff _ _).mp hvb,
            Lp.coeFn_add u v] with t htu htv hadd i
          have hsum : (u + v) t i = u t i + v t i := by
            simpa [Pi.add_apply, PiLp.add_apply] using congrArg (fun w : _ ↦ w i) hadd
          rw [hsum]
          exact ⟨by linarith [(htu i).1, (htv i).1], by linarith [(htu i).2, (htv i).2]⟩)⟩
      smul_mem' := fun c _ ⟨a, ha, hua⟩ ↦
        ⟨|c| * a, mul_nonneg (abs_nonneg c) ha, smul_mem_symmBox c hua⟩ }
  have hW_dense : Dense (W : Set (ControlSpace m)) :=
    (MeasureTheory.Lp.simpleFunc.dense (E := EuclideanSpace ℝ (Fin m))
      (p := 2) (μ := volume.restrict (Set.Ioo (0 : ℝ) 1)) (by norm_num)).mono fun u hu ↦ by
      let f : Lp.simpleFunc (EuclideanSpace ℝ (Fin m)) 2 _ := ⟨u, hu⟩
      let g := MeasureTheory.Lp.simpleFunc.toSimpleFunc f
      refine ⟨∑ v ∈ g.range, ‖v‖, Finset.sum_nonneg fun _ _ ↦ norm_nonneg _,
        (mem_symmBox_iff _ _).mpr ?_⟩
      filter_upwards [MeasureTheory.Lp.simpleFunc.toSimpleFunc_eq_toFun f] with t ht i
      rw [show u t i = g t i by simpa [f, g] using congrArg (fun v : _ ↦ v i) ht.symm]
      exact abs_le.mp ((show |g t i| ≤ ‖g t‖ by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (g t) i).trans
        (Finset.single_le_sum (fun v _ ↦ norm_nonneg v) (g.mem_range_self t)))
  let T := duhamelControlOp hA' hB'; let R : Submodule ℝ (Fin n → ℝ) := W.map T.toLinearMap
  obtain ⟨w, ⟨a, ha, hwa⟩, hw_eq⟩ : T u₀ ∈ R :=
    (show Set.univ ⊆ T ⁻¹' (R : Set (Fin n → ℝ)) by
      rw [← hW_dense.closure_eq]
      exact closure_minimal (fun w hw ↦ ⟨w, hw, rfl⟩)
        (R.isClosed_of_finiteDimensional.preimage T.continuous)) (Set.mem_univ u₀)
  refine ⟨a, ha, w, ?_, hwa⟩
  rw [mem_setA_iff_exists_duhamel hA' hB' φ] at hu₀ ⊢
  obtain ⟨x₀, hx₀⟩ := hu₀
  have hdu : duhamelControlOp hA' hB' w = duhamelControlOp hA' hB' u₀ := hw_eq
  rw [← duhamelControlOp_apply hA' hB' w, hdu, duhamelControlOp_apply hA' hB' u₀]
  exact ⟨x₀, hx₀⟩

/-- The critical bound $a_c$ is always nonnegative. -/
theorem criticalBound_nonneg {n m r : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (φ : (Fin n → ℝ) × (Fin n → ℝ) →ᵃ[ℝ] (Fin r → ℝ)) :
    0 ≤ criticalBound A B φ := by
  rw [criticalBound_def]; exact Real.sInf_nonneg fun _ ha ↦ ha.1

/-- For every nonnegative bound $a < a_c$, the symmetric box problem is infeasible:
$\mathcal{A} \cap \mathcal{B}_a = \emptyset$. -/
theorem not_isFeasible_symmBox_of_lt_criticalBound {n m r : ℕ}
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (φ : (Fin n → ℝ) × (Fin n → ℝ) →ᵃ[ℝ] (Fin r → ℝ)) {a : ℝ}
    (ha : 0 ≤ a) (hlt : a < criticalBound A B φ) :
    ¬ IsFeasible A B φ (fun _ _ ↦ -a) (fun _ _ ↦ a) := fun hfeas ↦ by
  rw [isFeasible_iff, ← symmBox_def] at hfeas; rw [criticalBound_def] at hlt
  linarith [csInf_le (s := {b : ℝ | 0 ≤ b ∧ (setA A B φ ∩ symmBox b).Nonempty})
    ⟨0, fun _ hb ↦ hb.1⟩ ⟨ha, hfeas⟩]

/-- Attainment of the critical bound: if $A, B$ are continuous on $[0, 1]$ and $\mathcal{A}$ is
nonempty, there exists a critically feasible control in $\mathcal{A} \cap \mathcal{B}_{a_c}$. -/
theorem exists_isCriticallyFeasible {n m r : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    (hA : ContinuousOn A (Set.Icc (0 : ℝ) 1)) (hB : ContinuousOn B (Set.Icc (0 : ℝ) 1))
    {φ : (Fin n → ℝ) × (Fin n → ℝ) →ᵃ[ℝ] (Fin r → ℝ)} (hne : (setA A B φ).Nonempty) :
    ∃ u : ControlSpace m, IsCriticallyFeasible A B φ (criticalBound A B φ) u := by
  let S : Set ℝ := {a : ℝ | 0 ≤ a ∧ (setA A B φ ∩ symmBox a).Nonempty}
  have hS_ne : S.Nonempty := exists_symmBox_inter_nonempty_of_nonempty_setA hA hB hne
  let ac : ℝ := criticalBound A B φ
  have hseq_ex : ∀ k : ℕ, ∃ u : ControlSpace m,
      u ∈ setA A B φ ∧ u ∈ symmBox (ac + 1 / ((k : ℝ) + 1)) := fun k ↦ by
    obtain ⟨_, ⟨_, u, huA, huB⟩, halt⟩ := exists_lt_of_csInf_lt hS_ne (show sInf S < ac +
      1 / ((k : ℝ) + 1) by have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
                           dsimp only [ac]; rw [criticalBound_def]; linarith)
    exact ⟨u, huA, symmBox_mono halt.le huB⟩
  choose uSeq huSeqA huSeqB using hseq_ex
  have hcomp : IsCompact (toWeakSpace ℝ (ControlSpace m) '' symmBox (ac + 1)) :=
    TauCeti.isCompact_toWeakSpace_of_isClosed_of_convex_of_isBounded
      TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace
      (isClosed_symmBox (ac + 1)) (convex_symmBox (ac + 1)) (isBounded_symmBox (ac + 1))
  obtain ⟨_, ⟨u, _, rfl⟩, ns, hns_mono, hlim⟩ :=
    TauCeti.isSeqCompact_toWeakSpace_of_isCompact hcomp fun k ↦
      Set.mem_image_of_mem _ (symmBox_mono (by
        have : 1 / ((k : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
        linarith) (huSeqB k))
  have huA : u ∈ setA A B φ :=
    (TauCeti.isWeakSeqClosed_iff.mp (isWeakSeqClosed_setA hA hB φ)) (fun k ↦ huSeqA (ns k)) hlim
  have huB_k : ∀ j : ℕ, u ∈ symmBox (ac + 1 / ((j : ℝ) + 1)) := fun j ↦ by
    have hmem : ∀ k : ℕ, uSeq (ns (k + j)) ∈ symmBox (ac + 1 / ((j : ℝ) + 1)) := fun k ↦
      symmBox_mono (by
        have hge : j ≤ ns (k + j) := (Nat.le_add_left j k).trans (hns_mono.id_le (k + j))
        linarith [one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (j : ℝ) + 1)
          (by exact_mod_cast Nat.add_le_add_right hge 1 : ((j : ℝ) + 1) ≤ (ns (k + j) : ℝ) + 1)])
        (huSeqB (ns (k + j)))
    rw [symmBox_def] at hmem ⊢
    exact (TauCeti.isWeakSeqClosed_iff.mp (isWeakSeqClosed_setB _ _)) hmem
      (hlim.comp (tendsto_add_atTop_nat j))
  refine ⟨u, (isCriticallyFeasible_iff A B φ ac u).mpr ⟨rfl, huA, (mem_symmBox_iff _ _).mpr ?_⟩⟩
  filter_upwards [ae_all_iff.mpr fun j ↦ (mem_symmBox_iff _ _).mp (huB_k j)] with t ht i
  refine ⟨le_of_forall_pos_le_add fun ε hε ↦ ?_, le_of_forall_pos_le_add fun ε hε ↦ ?_⟩ <;>
  · obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε; linarith [(ht j i).1, (ht j i).2, hj]

/-- For every bound $a \ge a_c$, the symmetric box problem is feasible:
$\mathcal{A} \cap \mathcal{B}_a \neq \emptyset$. -/
theorem isFeasible_symmBox_of_criticalBound_le {n m r : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    (hA : ContinuousOn A (Set.Icc (0 : ℝ) 1)) (hB : ContinuousOn B (Set.Icc (0 : ℝ) 1))
    {φ : (Fin n → ℝ) × (Fin n → ℝ) →ᵃ[ℝ] (Fin r → ℝ)} (hne : (setA A B φ).Nonempty)
    {a : ℝ} (hle : criticalBound A B φ ≤ a) :
    IsFeasible A B φ (fun _ _ ↦ -a) (fun _ _ ↦ a) := by
  obtain ⟨u, hu⟩ := exists_isCriticallyFeasible hA hB hne
  obtain ⟨_, huA, huB⟩ := (isCriticallyFeasible_iff A B φ _ u).mp hu
  rw [isFeasible_iff, ← symmBox_def]; exact ⟨u, huA, symmBox_mono hle huB⟩

private lemma ofReal_criticalBound_le_controlLInfNorm {n m r : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {φ : (Fin n → ℝ) × (Fin n → ℝ) →ᵃ[ℝ] (Fin r → ℝ)} {w : ControlSpace m} (hw : w ∈ setA A B φ) :
    ENNReal.ofReal (criticalBound A B φ) ≤ controlLInfNorm w := by
  by_cases htop : controlLInfNorm w = ⊤
  · rw [htop]; exact le_top
  · have hbeq : ENNReal.ofReal (controlLInfNorm w).toReal = controlLInfNorm w :=
      ENNReal.ofReal_toReal htop
    have hwb := (mem_symmBox_iff_controlLInfNorm_le ENNReal.toReal_nonneg w).mpr hbeq.ge
    rw [← hbeq]; refine ENNReal.ofReal_le_ofReal ?_
    rw [criticalBound_def]
    exact csInf_le ⟨0, fun _ ha ↦ ha.1⟩ ⟨ENNReal.toReal_nonneg, w, hw, hwb⟩

/-- Equivalence of the optimal value of Problem~(Pcf) with the $L^\infty$-norm minimization
Problem~(Pcf1): $a_c = \inf_{u \in \mathcal{A}} \|u\|_{L^\infty}$. -/
theorem criticalBound_eq_sInf_controlLInfNorm {n m r : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    (hA : ContinuousOn A (Set.Icc (0 : ℝ) 1)) (hB : ContinuousOn B (Set.Icc (0 : ℝ) 1))
    {φ : (Fin n → ℝ) × (Fin n → ℝ) →ᵃ[ℝ] (Fin r → ℝ)}
    (hne : (setA A B φ).Nonempty) :
    ENNReal.ofReal (criticalBound A B φ) = sInf (controlLInfNorm '' setA A B φ) := by
  refine le_antisymm
    (le_sInf fun _ ⟨w, hw, heq⟩ ↦ heq ▸ ofReal_criticalBound_le_controlLInfNorm hw) ?_
  obtain ⟨u, hu⟩ := exists_isCriticallyFeasible hA hB hne
  obtain ⟨_, huA, huB⟩ := (isCriticallyFeasible_iff A B φ _ u).mp hu
  exact (sInf_le (Set.mem_image_of_mem controlLInfNorm huA)).trans
    ((mem_symmBox_iff_controlLInfNorm_le (criticalBound_nonneg A B φ) u).mp huB)

/-- Equivalence of solutions between Problem~(Pcf) and Problem~(Pcf1) for $a \ge 0$:
$(a, u)$ is critically feasible if and only if $u \in \mathcal{A}$ achieves minimal $L^\infty$
norm $\|u\|_{L^\infty} = a$ over $\mathcal{A}$. -/
theorem isCriticallyFeasible_iff_controlLInfNorm {n m r : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    (hA : ContinuousOn A (Set.Icc (0 : ℝ) 1)) (hB : ContinuousOn B (Set.Icc (0 : ℝ) 1))
    {φ : (Fin n → ℝ) × (Fin n → ℝ) →ᵃ[ℝ] (Fin r → ℝ)}
    (hne : (setA A B φ).Nonempty) {a : ℝ} (ha : 0 ≤ a) (u : ControlSpace m) :
    IsCriticallyFeasible A B φ a u ↔
      u ∈ setA A B φ ∧ controlLInfNorm u = ENNReal.ofReal a ∧
        ∀ w ∈ setA A B φ, controlLInfNorm u ≤ controlLInfNorm w := by
  rw [isCriticallyFeasible_iff]; constructor
  · rintro ⟨rfl, huA, huB⟩
    have heq := le_antisymm
      ((mem_symmBox_iff_controlLInfNorm_le (criticalBound_nonneg A B φ) u).mp huB)
      (ofReal_criticalBound_le_controlLInfNorm huA)
    exact ⟨huA, heq, fun w hw ↦ heq.le.trans (ofReal_criticalBound_le_controlLInfNorm hw)⟩
  · rintro ⟨huA, hnorm, hmin⟩
    have huB := (mem_symmBox_iff_controlLInfNorm_le ha u).mpr hnorm.le
    have hac_le : criticalBound A B φ ≤ a := by
      rw [criticalBound_def]; exact csInf_le ⟨0, fun _ hb ↦ hb.1⟩ ⟨ha, u, huA, huB⟩
    obtain ⟨u₀, hu₀⟩ := exists_isCriticallyFeasible hA hB hne
    obtain ⟨_, hu₀A, hu₀B⟩ := (isCriticallyFeasible_iff A B φ _ u₀).mp hu₀
    have ha_le := (ENNReal.ofReal_le_ofReal_iff (criticalBound_nonneg A B φ)).mp (by
      rw [← hnorm]; exact (hmin u₀ hu₀A).trans
        ((mem_symmBox_iff_controlLInfNorm_le (criticalBound_nonneg A B φ) u₀).mp hu₀B))
    exact ⟨le_antisymm ha_le hac_le, huA, huB⟩

end CriticalBoundProps

/-! ### 3. Maximum Principle for Problem (Pcf2) -/

section MaximumPrinciplePcf2

private lemma exists_dual_multiplier_pcf2 {n m r : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    (hA : Continuous A) (hB : Continuous B)
    {φ : (Fin n → ℝ) × (Fin n → ℝ) →ᵃ[ℝ] (Fin r → ℝ)}
    (ha_pos : 0 < criticalBound A B φ) {u : ControlSpace m}
    (hu : IsCriticallyFeasible A B φ (criticalBound A B φ) u) :
    ∃ lmd₁ : Fin n → ℝ, lmd₁ ≠ 0 ∧
      lmd₁ ⬝ᵥ duhamelTerminalState A B ((1 / criticalBound A B φ) • u) = -1 ∧
      ∀ w ∈ symmBox 1,
        lmd₁ ⬝ᵥ duhamelTerminalState A B ((1 / criticalBound A B φ) • u) ≤
          lmd₁ ⬝ᵥ duhamelTerminalState A B w := by
  let ac : ℝ := criticalBound A B φ
  have hac_pos : 0 < ac := ha_pos; have hac_ne : ac ≠ 0 := hac_pos.ne'
  obtain ⟨_, huA, huB⟩ := (isCriticallyFeasible_iff A B φ ac u).mp hu
  let wStar : ControlSpace m := (1 / ac) • u
  have hwStar_box : wStar ∈ symmBox 1 := inv_smul_mem_symmBox_one hac_pos huB
  let L₀ := φ.linear.comp
    (LinearMap.prod LinearMap.id (Matrix.stateTransitionMatrix A 1 0).mulVecLin)
  let L₁ := φ.linear.comp (LinearMap.inr ℝ (Fin n → ℝ) (Fin n → ℝ))
  let c₀ : Fin r → ℝ := -(φ 0)
  let toE : (Fin r → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin r) :=
    (WithLp.linearEquiv 2 ℝ (Fin r → ℝ)).symm.toLinearMap
  let W₀ : Submodule ℝ (EuclideanSpace ℝ (Fin r)) := (LinearMap.range L₀).map toE
  let P : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r) := W₀ᗮ.starProjection
  let S : ControlSpace m →L[ℝ] EuclideanSpace ℝ (Fin r) :=
    P.comp (toE.toContinuousLinearMap.comp
      (L₁.toContinuousLinearMap.comp (duhamelControlOp hA hB)))
  let q : EuclideanSpace ℝ (Fin r) := P (toE c₀)
  have hmemA_iff : ∀ w : ControlSpace m, w ∈ setA A B φ ↔ S w = q := fun w ↦ by
    rw [mem_setA_iff_exists_duhamel hA hB φ w]
    have hsplit : ∀ x₀ : Fin n → ℝ,
        φ (x₀, Matrix.stateTransitionMatrix A 1 0 *ᵥ x₀ + duhamelTerminalState A B w) =
          L₀ x₀ + L₁ (duhamelTerminalState A B w) - c₀ := fun x₀ ↦ by
      have hv := φ.map_vadd (0 : (Fin n → ℝ) × (Fin n → ℝ))
        (x₀, Matrix.stateTransitionMatrix A 1 0 *ᵥ x₀ + duhamelTerminalState A B w)
      simp only [vadd_eq_add, add_zero] at hv
      rw [hv, show (x₀, Matrix.stateTransitionMatrix A 1 0 *ᵥ x₀ + duhamelTerminalState A B w) =
          (x₀, Matrix.stateTransitionMatrix A 1 0 *ᵥ x₀) + (0, duhamelTerminalState A B w) by
        ext <;> simp, map_add]
      change L₀ x₀ + L₁ (duhamelTerminalState A B w) + φ 0 = _; simp [c₀, sub_eq_add_neg]
    have hsub_iff : S w = q ↔ toE (L₁ (duhamelTerminalState A B w) - c₀) ∈ W₀ := by
      have hsub_eq : S w - q =
          W₀ᗮ.starProjection (toE (L₁ (duhamelTerminalState A B w) - c₀)) := by
        simp only [S, q, P, ContinuousLinearMap.comp_apply, duhamelControlOp_apply,
          LinearMap.coe_toContinuousLinearMap', map_sub]
      rw [← sub_eq_zero, hsub_eq]; change _ ∈ W₀ᗮ.starProjection.ker ↔ _
      rw [Submodule.ker_starProjection, Submodule.orthogonal_orthogonal]
    rw [hsub_iff]
    exact ⟨fun ⟨x₀, hx₀⟩ ↦ ⟨L₁ (duhamelTerminalState A B w) - c₀, ⟨-x₀, by
        rw [hsplit] at hx₀; rw [map_neg]
        exact (eq_neg_of_add_eq_zero_right (by simpa [add_sub_assoc] using hx₀)).symm⟩, rfl⟩,
      fun ⟨_, ⟨y₀, rfl⟩, hy⟩ ↦ ⟨-y₀, by
        rw [hsplit, map_neg, (WithLp.linearEquiv 2 ℝ (Fin r → ℝ)).symm.injective hy]; abel⟩⟩
  let zStar := S wStar
  have hzStar_eq : zStar = (1 / ac) • q := by
    simp only [zStar, wStar, map_smul, (hmemA_iff u).mp huA]
  let K : Set (EuclideanSpace ℝ (Fin r)) := S '' symmBox 1
  have hK_no_scale : ∀ t : ℝ, 1 < t → t • zStar ∉ K := fun t ht ⟨w, hw, hSw⟩ ↦ by
    have ht_pos : 0 < t := zero_lt_one.trans ht
    let a' : ℝ := ac / t; have ha'_pos : 0 < a' := div_pos hac_pos ht_pos
    have haw_A : a' • w ∈ setA A B φ := by
      rw [hmemA_iff, map_smul, hSw, hzStar_eq, smul_smul, smul_smul,
        show a' * t * (1 / ac) = 1 by dsimp only [a']; field_simp [hac_ne, ht_pos.ne'], one_smul]
    have haw_B : a' • w ∈ symmBox a' := by
      have h := smul_mem_symmBox a' hw; rwa [abs_of_pos ha'_pos, mul_one] at h
    exact not_isFeasible_symmBox_of_lt_criticalBound A B φ ha'_pos.le
      ((div_lt_iff₀ ht_pos).mpr (by nlinarith))
      ((isFeasible_iff A B φ _ _).mpr (by rw [← symmBox_def]; exact ⟨a' • w, haw_A, haw_B⟩))
  let M : Submodule ℝ (EuclideanSpace ℝ (Fin r)) := Submodule.span ℝ K
  have hM_le : M ≤ W₀ᗮ := Submodule.span_le.mpr (by
    rintro _ ⟨w, _, rfl⟩; exact Submodule.starProjection_apply_mem W₀ᗮ _)
  let K_M : Set ↥M := M.subtype ⁻¹' K
  have hKM_conv : Convex ℝ K_M :=
    ((convex_symmBox 1).linear_image S.toLinearMap).linear_preimage _
  have hKM_span : Submodule.span ℝ K_M = ⊤ := by
    refine Submodule.map_injective_of_injective M.injective_subtype ?_
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype,
      show M.subtype '' K_M = K by
        ext y; exact ⟨fun ⟨⟨_, _⟩, hx, h⟩ ↦ h ▸ hx,
          fun hy ↦ ⟨⟨y, Submodule.subset_span hy⟩, hy, rfl⟩⟩]
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := zero_mem_interior_of_convex_symm_span hKM_conv
    ⟨0, zero_mem_symmBox zero_le_one, map_zero S⟩
    (fun y ⟨w, hw, hSw⟩ ↦ ⟨-w, by simpa using smul_mem_symmBox (-1 : ℝ) hw, by
      rw [map_neg, hSw, map_neg]⟩) hKM_span
  have hKM_int_ne : (interior K_M).Nonempty := ⟨0, mem_interior.mpr
    ⟨Metric.ball 0 δ, hδ_ball, Metric.isOpen_ball, Metric.mem_ball_self hδ_pos⟩⟩
  let zM : ↥M := ⟨zStar, Submodule.subset_span ⟨wStar, hwStar_box, rfl⟩⟩
  have hzM_not_int : zM ∉ interior K_M := fun hz_int ↦ by
    have hcont : Continuous fun t : ℝ ↦ t • zM := continuous_id.smul continuous_const
    obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhds_iff.mp
      ((hcont.continuousAt (x := (1 : ℝ))).preimage_mem_nhds
        (by simpa [one_smul] using isOpen_interior.mem_nhds hz_int))
    exact hK_no_scale (1 + ε / 2) (by linarith) (hε_sub (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith))
  obtain ⟨f, hf_ne, hf_max⟩ :=
    geometric_hahn_banach_of_nonempty_interior_point hKM_conv hzM_not_int hKM_int_ne
  let eM : ↥M := (InnerProductSpace.toDual ℝ ↥M).symm f
  have heM_ne : eM ≠ 0 := fun h0 ↦ hf_ne (by
    ext x; change f x = 0
    rw [← InnerProductSpace.toDual_symm_apply, show (InnerProductSpace.toDual ℝ ↥M).symm f = eM
      from rfl, h0, inner_zero_left])
  have heM_max : ∀ y ∈ K_M, ⟪eM, y⟫_ℝ ≤ ⟪eM, zM⟫_ℝ := fun y hy ↦ by
    simpa [eM, InnerProductSpace.toDual_symm_apply] using hf_max y hy
  have hα_pos : 0 < ⟪eM, zM⟫_ℝ := by
    have hne_norm : 0 < ‖eM‖ := norm_pos_iff.mpr heM_ne
    let y₀ : ↥M := (δ / (2 * ‖eM‖)) • eM
    have hy₀_mem : y₀ ∈ K_M := hδ_ball (by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
      calc (δ / (2 * ‖eM‖)) * ‖eM‖ = δ / 2 := by field_simp [hne_norm.ne']
        _ < δ := by linarith)
    have hinner_y₀ : ⟪eM, y₀⟫_ℝ = (δ / 2) * ‖eM‖ := by
      change ⟪eM, (δ / (2 * ‖eM‖)) • eM⟫_ℝ = _
      rw [real_inner_smul_right eM eM, real_inner_self_eq_norm_sq, sq]; field_simp [hne_norm.ne']
    exact (show (0 : ℝ) < ⟪eM, y₀⟫_ℝ by rw [hinner_y₀]; positivity).trans_le (heM_max y₀ hy₀_mem)
  let η₀ : EuclideanSpace ℝ (Fin r) := (eM : EuclideanSpace ℝ (Fin r))
  have hinner_P : ∀ v : EuclideanSpace ℝ (Fin r), ⟪η₀, P v⟫_ℝ = ⟪η₀, v⟫_ℝ := fun v ↦ by
    have horth := Submodule.starProjection_inner_eq_zero (K := W₀ᗮ) v η₀ (hM_le eM.2)
    rw [inner_sub_left, sub_eq_zero] at horth; rw [real_inner_comm, ← horth, real_inner_comm]
  let p₁ : Fin n → ℝ := fun k ↦ η₀.ofLp ⬝ᵥ L₁ (Pi.single k (1 : ℝ))
  have hp₁_dot : ∀ z : Fin n → ℝ, p₁ ⬝ᵥ z = η₀.ofLp ⬝ᵥ L₁ z := fun z ↦ by
    conv_rhs => rw [show z = ∑ k : Fin n, z k • Pi.single (M := fun _ : Fin n ↦ ℝ) k (1 : ℝ) by
      ext j; simp [Pi.single_apply], map_sum]
    simp only [map_smul, p₁, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hpairing : ∀ (w : ControlSpace m) (hw : w ∈ symmBox 1),
      p₁ ⬝ᵥ duhamelTerminalState A B w = ⟪eM, ⟨S w, Submodule.subset_span ⟨w, hw, rfl⟩⟩⟫_ℝ := by
    intro w hw; rw [hp₁_dot]; change _ = ⟪η₀, S w⟫_ℝ; dsimp only [S]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, duhamelControlOp_apply,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_toContinuousLinearMap', hinner_P,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]; rfl
  let α : ℝ := ⟪eM, zM⟫_ℝ; have hα_ne : α ≠ 0 := hα_pos.ne'
  have hp₁_wStar : p₁ ⬝ᵥ duhamelTerminalState A B wStar = α := hpairing wStar hwStar_box
  let lmd₁ : Fin n → ℝ := -(1 / α) • p₁
  have hlmd₁_wStar : lmd₁ ⬝ᵥ duhamelTerminalState A B wStar = -1 := by
    dsimp only [lmd₁]; rw [smul_dotProduct, smul_eq_mul, hp₁_wStar]; field_simp [hα_ne]
  refine ⟨lmd₁, fun h0 ↦ by rw [h0, zero_dotProduct] at hlmd₁_wStar; norm_num at hlmd₁_wStar,
    hlmd₁_wStar, fun w hw ↦ ?_⟩
  have hle : p₁ ⬝ᵥ duhamelTerminalState A B w ≤ p₁ ⬝ᵥ duhamelTerminalState A B wStar := by
    rw [hpairing w hw, hp₁_wStar]
    exact heM_max ⟨S w, Submodule.subset_span ⟨w, hw, rfl⟩⟩ ⟨w, hw, rfl⟩
  dsimp only [lmd₁]; rw [smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  exact mul_le_mul_of_nonpos_left hle (neg_nonpos.mpr (by positivity))

/-- **Maximum Principle for Problem~(Pcf2)**: for continuous $A, B$ on $[0, 1]$, positive critical
bound $a_c > 0$, and a critically feasible control $u$, there exist continuous adjoint variables
$\lambda$ and $\mu$ solving $\dot{\lambda} = -A^\top \lambda$ with $\lambda(t) \neq 0$ on $[0, 1]$
and $\mu(t) = \int_0^t -w(s)^\top B(s)^\top \lambda(s)\,ds$ with $\mu(0) = 0$, $\mu(1) = 1$, such
that $w = u / a_c$ pointwise a.e. minimizes the control Hamiltonian on $[-1, 1]^m$. -/
theorem pcf2_maximumPrinciple {n m r : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    (hA : ContinuousOn A (Set.Icc (0 : ℝ) 1)) (hB : ContinuousOn B (Set.Icc (0 : ℝ) 1))
    {φ : (Fin n → ℝ) × (Fin n → ℝ) →ᵃ[ℝ] (Fin r → ℝ)}
    (ha_pos : 0 < criticalBound A B φ) {u : ControlSpace m}
    (hu : IsCriticallyFeasible A B φ (criticalBound A B φ) u) :
    ∃ (lmd : ℝ → Fin n → ℝ) (μ : ℝ → ℝ),
      IsAdjointSolution A lmd ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, lmd t ≠ 0) ∧
      μ 0 = 0 ∧ μ 1 = 1 ∧ ContinuousOn μ (Set.Icc (0 : ℝ) 1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        μ t = ∫ s in (0 : ℝ)..t,
          -(((1 / criticalBound A B φ) • ⇑(u s)) ⬝ᵥ ((B s)ᵀ *ᵥ lmd s))) ∧
      (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1), ∀ i : Fin m,
        ∀ v ∈ Set.Icc (-1 : ℝ) 1,
          criticalBound A B φ * ((B t)ᵀ *ᵥ lmd t) i * ((1 / criticalBound A B φ) * u t i) ≤
            criticalBound A B φ * ((B t)ᵀ *ᵥ lmd t) i * v) ∧
      (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1), ∀ i : Fin m,
        (((B t)ᵀ *ᵥ lmd t) i < 0 → u t i = criticalBound A B φ) ∧
        (0 < ((B t)ᵀ *ᵥ lmd t) i → u t i = -criticalBound A B φ)) := by
  have _ := isFiniteMeasure_unitIoo_cf
  let A' := projIccMat A; let B' := projIccMat B
  have hA' := continuous_projIccMat hA; have hB' := continuous_projIccMat hB
  have hcrit : criticalBound A B φ = criticalBound A' B' φ := by
    rw [criticalBound_def, criticalBound_def, setA_eq_projIccMat A B φ]
  have hu' : IsCriticallyFeasible A' B' φ (criticalBound A' B' φ) u := by
    rw [isCriticallyFeasible_iff] at hu ⊢; rw [← hcrit, ← setA_eq_projIccMat A B φ]; exact hu
  obtain ⟨lmd₁, hlmd₁_ne, hlmd₁_val, hlmd₁_min⟩ :=
    exists_dual_multiplier_pcf2 hA' hB' (hcrit ▸ ha_pos) hu'
  rw [← hcrit] at hlmd₁_val hlmd₁_min
  let ac : ℝ := criticalBound A B φ; have hac_ne : ac ≠ 0 := ha_pos.ne'
  let wStar : ControlSpace m := (1 / ac) • u
  let lmd : ℝ → Fin n → ℝ := fun t ↦ (Matrix.stateTransitionMatrix A' 1 t)ᵀ *ᵥ lmd₁
  have hlmd_cont : Continuous lmd :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_adjointPropagator hA' lmd₁ t).continuousAt
  have hlmd_sol : IsAdjointSolution A lmd := (isAdjointSolution_iff A lmd).mpr
    ⟨hlmd_cont.continuousOn, fun t ht ↦ by
      have hd := (hasDerivAt_adjointPropagator hA' lmd₁ t).hasDerivWithinAt (s := Set.Icc 0 1)
      rwa [projIccMat_eq_of_mem A ht] at hd⟩
  let g : ℝ → Fin m → ℝ := fun t ↦ (B' t)ᵀ *ᵥ lmd t
  have hg_cont : Continuous g := continuous_pi fun i ↦ continuous_finsetSum Finset.univ fun j _ ↦
    ((continuous_apply i).comp ((continuous_apply j : Continuous fun M : _ ↦ M j).comp hB')).mul
    ((continuous_apply j).comp hlmd_cont)
  let μ : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, -(((1 / ac) • ⇑(u s)) ⬝ᵥ g s)
  have hμ_ae : (fun s ↦ -(((1 / ac) • ⇑(u s)) ⬝ᵥ g s)) =ᵐ[
      volume.restrict (Set.uIoc 0 1)] fun s ↦ -(g s ⬝ᵥ ⇑(wStar s)) := by
    rw [Set.uIoc_of_le zero_le_one, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    filter_upwards [Lp.coeFn_smul (1 / ac) u] with s hs
    have hvec : ⇑(wStar s) = (1 / ac) • ⇑(u s) := by
      ext i; simpa [wStar, Pi.smul_apply, PiLp.smul_apply] using congrArg (fun v : _ ↦ v i) hs
    rw [hvec, dotProduct_comm]
  have hg_wStar_int := intervalIntegrable_dotProduct_control hg_cont.continuousOn wStar
  have hμ_cont : ContinuousOn μ (Set.Icc (0 : ℝ) 1) := by
    have h := intervalIntegral.continuousOn_primitive_interval'
      (hg_wStar_int.neg.congr_ae hμ_ae.symm) (Set.left_mem_uIcc (a := (0 : ℝ)) (b := 1))
    rwa [Set.uIcc_of_le zero_le_one] at h
  have hμ1 : μ 1 = 1 := by
    dsimp only [μ]
    rw [intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).mp hμ_ae),
      intervalIntegral.integral_neg, duhamel_adjoint_pairing hA' hB' lmd₁ wStar, hlmd₁_val]
    norm_num
  let wOptFun : ℝ → EuclideanSpace ℝ (Fin m) := fun t ↦
    WithLp.toLp 2 fun i ↦ if g t i < 0 then (1 : ℝ) else if 0 < g t i then -1 else 0
  have hwOpt_memLp : MemLp wOptFun 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) := MemLp.of_bound
    (((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.continuous.measurable.comp
      (Measurable.of_eval fun i ↦ by
        have hgi : Measurable fun t ↦ g t i := ((continuous_apply i).comp hg_cont).measurable
        exact Measurable.ite (measurableSet_lt hgi measurable_const) measurable_const
          (Measurable.ite (measurableSet_lt measurable_const hgi) measurable_const
            measurable_const))).aestronglyMeasurable)
    (Real.sqrt m) (Eventually.of_forall fun t ↦ (sq_le_sq₀ (norm_nonneg _)
      (Real.sqrt_nonneg _)).mp (by
        rw [PiLp.norm_sq_eq_of_L2, Real.sq_sqrt (Nat.cast_nonneg m)]
        calc ∑ i : Fin m, ‖wOptFun t i‖ ^ 2 ≤ ∑ _i : Fin m, (1 : ℝ) :=
              Finset.sum_le_sum fun i _ ↦ by
                change ‖if g t i < 0 then (1 : ℝ) else if 0 < g t i then -1 else 0‖ ^ 2 ≤ 1
                split_ifs <;> norm_num
          _ = (m : ℝ) := by simp))
  let wOpt : ControlSpace m := hwOpt_memLp.toLp wOptFun
  have hwOpt_eval : ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1), ∀ i : Fin m,
      wOpt t i = if g t i < 0 then (1 : ℝ) else if 0 < g t i then -1 else 0 := by
    filter_upwards [hwOpt_memLp.coeFn_toLp] with t ht i
    simpa [wOpt, wOptFun] using congrArg (fun v : _ ↦ v i) ht
  have hwOpt_box : wOpt ∈ symmBox 1 := (mem_symmBox_iff 1 wOpt).mpr (by
    filter_upwards [hwOpt_eval] with t ht i; rw [ht i]; split_ifs <;> norm_num)
  have hmin_int : ∫ s in (0 : ℝ)..1, g s ⬝ᵥ ⇑(wStar s) ≤ ∫ s in (0 : ℝ)..1, g s ⬝ᵥ ⇑(wOpt s) := by
    rw [duhamel_adjoint_pairing hA' hB' lmd₁ wStar, duhamel_adjoint_pairing hA' hB' lmd₁ wOpt]
    exact hlmd₁_min wOpt hwOpt_box
  have hdiff_nn : ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
      ∀ i : Fin m, 0 ≤ g t i * wStar t i - g t i * wOpt t i := by
    have hws_box :=
      inv_smul_mem_symmBox_one ha_pos ((isCriticallyFeasible_iff A B φ ac u).mp hu).2.2
    filter_upwards [(mem_symmBox_iff 1 wStar).mp hws_box, hwOpt_eval] with t hws hopt i
    rw [hopt i]; split_ifs with hlt hgt
    · nlinarith [(hws i).2]
    · nlinarith [(hws i).1]
    · simp [le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)]
  have hnn_sum : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun s ↦ g s ⬝ᵥ ⇑(wStar s) - g s ⬝ᵥ ⇑(wOpt s) := by
    filter_upwards [hdiff_nn] with t ht
    change 0 ≤ ∑ i : Fin m, g t i * wStar t i - ∑ i : Fin m, g t i * wOpt t i
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_nonneg fun i _ ↦ ht i
  have hdiff_ae0 : (fun s ↦ g s ⬝ᵥ ⇑(wStar s) - g s ⬝ᵥ ⇑(wOpt s)) =ᵐ[
      volume.restrict (Set.Ioo (0 : ℝ) 1)] 0 := by
    have hg_wOpt_int := intervalIntegrable_dotProduct_control hg_cont.continuousOn wOpt
    have hle0 : ∫ s in Set.Ioo (0 : ℝ) 1, (g s ⬝ᵥ ⇑(wStar s) - g s ⬝ᵥ ⇑(wOpt s)) ≤ 0 := by
      rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_sub hg_wStar_int hg_wOpt_int]; linarith
    exact (integral_eq_zero_iff_of_nonneg_ae hnn_sum
      (((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hg_wStar_int).sub
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hg_wOpt_int))).mp
      (le_antisymm hle0 (integral_nonneg_of_ae hnn_sum))
  have hcoord_eq : ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1), ∀ i : Fin m,
      g t i * ((1 / ac) * u t i) = -|g t i| := by
    filter_upwards [hdiff_ae0, hdiff_nn, Lp.coeFn_smul (1 / ac) u, hwOpt_eval]
      with t hsum hnn hsm hopt i
    have hwi : wStar t i = (1 / ac) * u t i := by
      simpa [wStar, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul] using
        congrArg (fun v : _ ↦ v i) hsm
    have hzero_i : g t i * wStar t i - g t i * wOpt t i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hnn j).mp
        (by rw [Finset.sum_sub_distrib]; exact hsum) i (Finset.mem_univ i)
    rw [← hwi, sub_eq_zero.mp hzero_i, hopt i]; split_ifs with hlt hgt'
    · rw [abs_of_neg hlt]; ring
    · rw [abs_of_pos hgt']; ring
    · simp [le_antisymm (not_lt.mp hgt') (not_lt.mp hlt)]
  refine ⟨lmd, μ, hlmd_sol, fun t _ ↦ adjointPropagator_ne_zero hA' hlmd₁_ne t,
    by simp [μ], hμ1, hμ_cont, fun t ht ↦ intervalIntegral.integral_congr fun s hs ↦ ?_, ?_, ?_⟩
  · rw [Set.uIcc_of_le ht.1] at hs
    simp only [ac, g, B', projIccMat_eq_of_mem B ⟨hs.1, hs.2.trans ht.2⟩]
  · filter_upwards [hcoord_eq, ae_restrict_mem measurableSet_Ioo] with t ht htIoo i v hv
    have hmin_v : -|g t i| ≤ g t i * v := (abs_le.mp (by
      rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (abs_le.mpr hv) (abs_nonneg _)).trans
        (by rw [mul_one]))).1
    have hle := mul_le_mul_of_nonneg_left ((ht i).le.trans hmin_v) ha_pos.le
    simpa [g, B', projIccMat_eq_of_mem B (Ioo_subset_Icc_self htIoo), mul_assoc] using hle
  · filter_upwards [hcoord_eq, ae_restrict_mem measurableSet_Ioo] with t ht htIoo i
    have heq := ht i
    rw [show g t i = ((B t)ᵀ *ᵥ lmd t) i by
      simp [g, B', projIccMat_eq_of_mem B (Ioo_subset_Icc_self htIoo)]] at heq
    refine ⟨fun hlt ↦ ?_, fun hgt ↦ ?_⟩
    · have h1 : (1 / ac) * u t i = 1 := mul_left_cancel₀ hlt.ne
        (by rw [abs_of_neg hlt, neg_neg] at heq; simpa [mul_one] using heq)
      simpa [ac, mul_assoc, hac_ne] using congrArg (fun x ↦ ac * x) h1
    · have h1 : (1 / ac) * u t i = -1 := mul_left_cancel₀ hgt.ne'
        (by rw [abs_of_pos hgt] at heq; simpa [mul_neg_one] using heq)
      simpa [ac, mul_assoc, hac_ne] using congrArg (fun x ↦ ac * x) h1

end MaximumPrinciplePcf2

/-! ### 4. Repaired Theorem 4 (`theo:crit`) and zero-gap remark -/

section Theorem4

private lemma continuous_inputCol {n m : ℕ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    (hB : Continuous B) (i : Fin m) : Continuous (inputCol B i) :=
  continuous_pi fun k ↦ by
    rw [show (fun t ↦ inputCol B i t k) = fun t ↦ B t k i by ext t; simp]
    exact (continuous_apply i).comp
      ((continuous_apply k : Continuous fun M : Matrix (Fin n) (Fin m) ℝ ↦ M k).comp hB)

private lemma not_switching_eq_zero_on {n m : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    (hA : Continuous A) (hB : Continuous B) {i : Fin m} {t' t'' : ℝ}
    (ht' : 0 ≤ t') (htlt : t' < t'') (ht'' : t'' ≤ 1)
    (hctrl : IsComponentControllableOn A B i t' t'') {lmd : ℝ → Fin n → ℝ}
    (hlmd_sol : IsAdjointSolution A lmd) (hlmd₁ : lmd 1 ≠ 0)
    (hzero : ∀ t ∈ Set.Ioo t' t'', ((B t)ᵀ *ᵥ lmd t) i = 0) : False := by
  have hdot0 : ∀ t ∈ Set.Ioo t' t'',
      inputCol B i t ⬝ᵥ ((Matrix.stateTransitionMatrix A 1 t)ᵀ *ᵥ lmd 1) = 0 := fun t ht ↦ by
    rw [dotProduct_inputCol, ← adjointSolution_eq_propagator_transpose hA hlmd_sol
      ⟨ht'.trans ht.1.le, ht.2.le.trans ht''⟩]
    exact hzero t ht
  have hall0 := Matrix.eq_zero_of_dotProduct_adjoint_eq_zero_on hA (continuous_inputCol hB i)
    (hasDerivAt_adjointPropagator hA (lmd 1)) htlt
    ((isComponentControllableOn_iff A B i t' t'').mp hctrl) hdot0
  exact hlmd₁ (by simpa [Matrix.stateTransitionMatrix_self hA 1] using hall0 1)

/-- **Continuous LTV no-singular-arc characterization of critical feasibility**: if $A, B$ are
continuous on $\mathbb{R}$, $a_c > 0$, $u$ is critically feasible, and $(A, b_i)$ is controllable
on every nontrivial subinterval $[t', t''] \subseteq [0, 1]$, then there exists a
nowhere-vanishing adjoint $\lambda$ on $[0, 1]$ such that $b_i^\top \lambda$ vanishes on no
nontrivial subinterval and $u_i$ equals $\pm a_c$ a.e. where $b_i(t)^\top \lambda(t) \neq 0$. -/
theorem criticallyFeasible_no_singular_arc {n m r : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    (hA : Continuous A) (hB : Continuous B)
    {φ : (Fin n → ℝ) × (Fin n → ℝ) →ᵃ[ℝ] (Fin r → ℝ)}
    (ha_pos : 0 < criticalBound A B φ) {u : ControlSpace m}
    (hu : IsCriticallyFeasible A B φ (criticalBound A B φ) u) (i : Fin m)
    (hctrl : ∀ t' t'' : ℝ, 0 ≤ t' → t' < t'' → t'' ≤ 1 → IsComponentControllableOn A B i t' t'') :
    ∃ lmd : ℝ → Fin n → ℝ,
      IsAdjointSolution A lmd ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, lmd t ≠ 0) ∧
      (∀ t' t'' : ℝ, 0 ≤ t' → t' < t'' → t'' ≤ 1 →
        ¬ ∀ t ∈ Set.Ioo t' t'', ((B t)ᵀ *ᵥ lmd t) i = 0) ∧
      (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1),
        ((B t)ᵀ *ᵥ lmd t) i ≠ 0 →
          u t i = if ((B t)ᵀ *ᵥ lmd t) i ≤ 0 then criticalBound A B φ
            else -criticalBound A B φ) := by
  obtain ⟨lmd, _, hlmd_sol, hlmd_ne, _, _, _, _, _, hbang⟩ :=
    pcf2_maximumPrinciple hA.continuousOn hB.continuousOn ha_pos hu
  refine ⟨lmd, hlmd_sol, hlmd_ne, fun t' t'' ht' htlt ht'' hzero ↦
    not_switching_eq_zero_on hA hB ht' htlt ht'' (hctrl t' t'' ht' htlt ht'') hlmd_sol
      (hlmd_ne 1 (Set.right_mem_Icc.mpr zero_le_one)) hzero, ?_⟩
  filter_upwards [hbang] with t ht hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · simp only [hlt.le, ↓reduceIte]; exact (ht i).1 hlt
  · simp only [not_le.mpr hgt, ↓reduceIte]; exact (ht i).2 hgt

private lemma bangBang_ae_of_finite_zeros {n m r : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    (hA : Continuous A) (hB : Continuous B)
    {φ : (Fin n → ℝ) × (Fin n → ℝ) →ᵃ[ℝ] (Fin r → ℝ)}
    (hn : 1 ≤ n) {u : ControlSpace m}
    (hu : IsCriticallyFeasible A B φ (criticalBound A B φ) u) (i : Fin m)
    (hfin_of_sol : ∀ lmd : ℝ → Fin n → ℝ, IsAdjointSolution A lmd →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, lmd t ≠ 0) →
      ({t ∈ Set.Icc (0 : ℝ) 1 | ((B t)ᵀ *ᵥ lmd t) i = 0}).Finite) :
    ∃ lmd : ℝ → Fin n → ℝ,
      IsAdjointSolution A lmd ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, lmd t ≠ 0) ∧
      ({t ∈ Set.Icc (0 : ℝ) 1 | ((B t)ᵀ *ᵥ lmd t) i = 0}).Finite ∧
      (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1),
        u t i = if ((B t)ᵀ *ᵥ lmd t) i ≤ 0 then criticalBound A B φ
          else -criticalBound A B φ) := by
  rcases eq_or_lt_of_le (criticalBound_nonneg A B φ) with hzero | hpos
  · let lmd₁ : Fin n → ℝ := Pi.single ⟨0, hn⟩ (1 : ℝ)
    let lmd : ℝ → Fin n → ℝ := fun t ↦ (Matrix.stateTransitionMatrix A 1 t)ᵀ *ᵥ lmd₁
    have hlmd_sol : IsAdjointSolution A lmd := (isAdjointSolution_iff A lmd).mpr
      ⟨(continuous_iff_continuousAt.mpr fun t ↦
          (hasDerivAt_adjointPropagator hA lmd₁ t).continuousAt).continuousOn,
       fun t _ ↦ (hasDerivAt_adjointPropagator hA lmd₁ t).hasDerivWithinAt⟩
    have hlmd_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, lmd t ≠ 0 := fun t _ ↦
      adjointPropagator_ne_zero hA (fun h0 ↦ by simpa [lmd₁] using congrFun h0 ⟨0, hn⟩) t
    obtain ⟨_, _, huB⟩ := (isCriticallyFeasible_iff A B φ _ u).mp hu
    rw [mem_symmBox_iff, ← hzero] at huB
    refine ⟨lmd, hlmd_sol, hlmd_ne, hfin_of_sol lmd hlmd_sol hlmd_ne, ?_⟩
    filter_upwards [huB] with t ht
    rw [le_antisymm (ht i).2 (by linarith [(ht i).1]), ← hzero]; simp
  · obtain ⟨lmd, _, hlmd_sol, hlmd_ne, _, _, _, _, _, hbang⟩ :=
      pcf2_maximumPrinciple hA.continuousOn hB.continuousOn hpos hu
    have hfin := hfin_of_sol lmd hlmd_sol hlmd_ne
    have hne_ae : ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1), ((B t)ᵀ *ᵥ lmd t) i ≠ 0 := by
      have hae : ∀ᵐ t ∂volume, t ∉ {t ∈ Set.Icc (0 : ℝ) 1 | ((B t)ᵀ *ᵥ lmd t) i = 0} :=
        ae_iff.mpr (by simpa only [not_not, Set.ofPred_mem_eq] using hfin.measure_zero volume)
      rw [ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [hae] with t ht htIoo h0; exact ht ⟨Ioo_subset_Icc_self htIoo, h0⟩
    refine ⟨lmd, hlmd_sol, hlmd_ne, hfin, ?_⟩
    filter_upwards [hbang, hne_ae] with t ht hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · simp only [hlt.le, ↓reduceIte]; exact (ht i).1 hlt
    · simp only [not_le.mpr hgt, ↓reduceIte]; exact (ht i).2 hgt

private lemma finite_zeros_switching_of_analytic {n m : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    (hA : Continuous A) (hB : Continuous B) {i : Fin m}
    (hA_an : ∀ j k : Fin n, AnalyticOnNhd ℝ (fun t ↦ A t j k) (Set.Icc (0 : ℝ) 1))
    (hB_an : ∀ k : Fin n, AnalyticOnNhd ℝ (fun t ↦ B t k i) (Set.Icc (0 : ℝ) 1))
    (hctrl : IsComponentControllableOn A B i 0 1) {lmd : ℝ → Fin n → ℝ}
    (hlmd_sol : IsAdjointSolution A lmd) (hlmd_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, lmd t ≠ 0) :
    ({t ∈ Set.Icc (0 : ℝ) 1 | ((B t)ᵀ *ᵥ lmd t) i = 0}).Finite := by
  let P : ℝ × (Fin n → ℝ) → ℝ × (Fin n → ℝ) := fun p ↦ (1, -(A p.1)ᵀ *ᵥ p.2)
  let Z : ℝ → ℝ × (Fin n → ℝ) := fun t ↦ (t, lmd t)
  have hP_an : ∀ t ∈ Set.Icc (0 : ℝ) 1, AnalyticAt ℝ P (Z t) := fun t ht ↦ by
    refine analyticAt_const.prod (analyticAt_pi_iff.mpr fun j ↦ ?_)
    rw [show (fun p : ℝ × (Fin n → ℝ) ↦ (-(A p.1)ᵀ *ᵥ p.2) j) =
        fun p ↦ -(∑ k : Fin n, A p.1 k j * p.2 k) by ext p; simp [Matrix.mulVec, dotProduct]]
    refine AnalyticAt.neg (Finset.analyticAt_fun_sum Finset.univ fun k _ ↦ AnalyticAt.mul
      (AnalyticAt.comp (g := fun s ↦ A s k j) (hA_an k j t ht)
        ((ContinuousLinearMap.fst ℝ ℝ (Fin n → ℝ)).analyticAt (Z t)))
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k).comp
        (ContinuousLinearMap.snd ℝ ℝ (Fin n → ℝ))).analyticAt (Z t)))
  obtain ⟨ε₁, hε₁_pos, Z_ext, hZ_an, hZ_eq, _⟩ :=
    ODE.exists_analyticOnNhd_Ioo_sub_add_of_hasDerivWithinAt_Icc zero_lt_one
      (continuousOn_id.prodMk ((isAdjointSolution_iff A lmd).mp hlmd_sol).1)
      (fun t ht ↦ (hasDerivWithinAt_id t (Set.Icc (0 : ℝ) 1)).prodMk
        (((isAdjointSolution_iff A lmd).mp hlmd_sol).2 t ht)) hP_an
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.eventually_nhds_iff.mp (eventually_all.mpr fun k ↦
    (hB_an k 0 (Set.left_mem_Icc.mpr zero_le_one)).eventually_analyticAt)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.mp (eventually_all.mpr fun k ↦
    (hB_an k 1 (Set.right_mem_Icc.mpr zero_le_one)).eventually_analyticAt)
  let ε : ℝ := min ε₁ (min δ₀ δ₁)
  have hε_pos : 0 < ε := lt_min hε₁_pos (lt_min hδ₀_pos hδ₁_pos)
  let f_ext : ℝ → ℝ := fun t ↦ ∑ k : Fin n, B t k i * (Z_ext t).2 k
  have hf_an : AnalyticOnNhd ℝ f_ext (Set.Ioo (-ε) (1 + ε)) := fun t ht ↦ by
    have ht_ext : t ∈ Set.Ioo (0 - ε₁) (1 + ε₁) :=
      ⟨by linarith [ht.1, min_le_left ε₁ (min δ₀ δ₁)],
       by linarith [ht.2, min_le_left ε₁ (min δ₀ δ₁)]⟩
    refine Finset.analyticAt_fun_sum Finset.univ fun k _ ↦ AnalyticAt.mul ?_
      ((((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k).comp
        (ContinuousLinearMap.snd ℝ ℝ (Fin n → ℝ))).analyticAt (Z_ext t)).comp (hZ_an t ht_ext))
    by_cases h0 : t < 0
    · exact hδ₀ (by rw [Real.dist_eq, sub_zero, abs_of_neg h0]
                    linarith [ht.1, (min_le_right ε₁ (min δ₀ δ₁)).trans (min_le_left δ₀ δ₁)]) k
    · by_cases h1 : t ≤ 1
      · exact hB_an k t ⟨not_lt.mp h0, h1⟩
      · exact hδ₁ (by rw [Real.dist_eq, abs_of_pos (by linarith [not_le.mp h1])]
                      linarith [ht.2, (min_le_right ε₁ (min δ₀ δ₁)).trans (min_le_right δ₀ δ₁)]) k
  have hf_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, f_ext t = ((B t)ᵀ *ᵥ lmd t) i := fun t ht ↦ by
    simp [f_ext, congrArg Prod.snd (hZ_eq ht), Matrix.mulVec, dotProduct]
  rcases hf_an.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_Ioo with hzero | hne
  · exact (not_switching_eq_zero_on hA hB le_rfl zero_lt_one le_rfl hctrl hlmd_sol
      (hlmd_ne 1 (Set.right_mem_Icc.mpr zero_le_one)) fun t ht ↦ by
        rw [← hf_eq t (Ioo_subset_Icc_self ht)]
        exact hzero ⟨by linarith [ht.1, hε_pos], by linarith [ht.2, hε_pos]⟩).elim
  · have hsub : Set.Icc (0 : ℝ) 1 ⊆ Set.Ioo (-ε) (1 + ε) := fun t ht ↦
      ⟨by linarith [ht.1, hε_pos], by linarith [ht.2, hε_pos]⟩
    have hfin := isCompact_Icc.finite_sdiff_of_mem_codiscreteWithin
      (Filter.codiscreteWithin_mono hsub hne)
    rwa [show {t ∈ Set.Icc (0 : ℝ) 1 | ((B t)ᵀ *ᵥ lmd t) i = 0} =
        Set.Icc (0 : ℝ) 1 \ {t : ℝ | f_ext t ≠ 0} by
      ext t; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, not_not]
      exact and_congr_right fun ht ↦ by rw [hf_eq t ht]]

/-- **Real-analytic LTV bang--bang characterization of critical feasibility**: when $A$ and column
$b_i$ are continuous on $\mathbb{R}$ and real-analytic on $[0, 1]$, $n \ge 1$, and $(A, b_i)$ is
controllable on $[0, 1]$, any critically feasible control $u$ admits a nowhere-vanishing adjoint
$\lambda$ whose switching function $b_i^\top \lambda$ has finitely many zeros in $[0, 1]$ and
determines $u_i = \pm a_c$ a.e. on $(0, 1)$. -/
theorem criticallyFeasible_bangBang_ae_of_analytic {n m r : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    (hA : Continuous A) (hB : Continuous B) (i : Fin m)
    (hA_an : ∀ j k : Fin n, AnalyticOnNhd ℝ (fun t ↦ A t j k) (Set.Icc (0 : ℝ) 1))
    (hB_an : ∀ k : Fin n, AnalyticOnNhd ℝ (fun t ↦ B t k i) (Set.Icc (0 : ℝ) 1))
    {φ : (Fin n → ℝ) × (Fin n → ℝ) →ᵃ[ℝ] (Fin r → ℝ)} (hn : 1 ≤ n) {u : ControlSpace m}
    (hu : IsCriticallyFeasible A B φ (criticalBound A B φ) u)
    (hctrl : IsComponentControllableOn A B i 0 1) :
    ∃ lmd : ℝ → Fin n → ℝ,
      IsAdjointSolution A lmd ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, lmd t ≠ 0) ∧
      ({t ∈ Set.Icc (0 : ℝ) 1 | ((B t)ᵀ *ᵥ lmd t) i = 0}).Finite ∧
      (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1),
        u t i = if ((B t)ᵀ *ᵥ lmd t) i ≤ 0 then criticalBound A B φ
          else -criticalBound A B φ) :=
  bangBang_ae_of_finite_zeros hA hB hn hu i fun _ hlmd_sol hlmd_ne ↦
    finite_zeros_switching_of_analytic hA hB hA_an hB_an hctrl hlmd_sol hlmd_ne

/-- **Time-invariant bang--bang characterization of critical feasibility**: for constant $(A, B)$
with $n \ge 1$ and single-column Kalman controllability of $(A, b_i)$, any critically feasible
control $u$ admits a nowhere-vanishing adjoint $\lambda$ whose switching function
$b_i^\top \lambda$ has finitely many zeros in $[0, 1]$ and determines $u_i = \pm a_c$ a.e. on
$(0, 1)$. -/
theorem criticallyFeasible_bangBang_ae_lti {n m r : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {φ : (Fin n → ℝ) × (Fin n → ℝ) →ᵃ[ℝ] (Fin r → ℝ)} (hn : 1 ≤ n) {u : ControlSpace m}
    (hu : IsCriticallyFeasible (fun _ ↦ A) (fun _ ↦ B) φ
      (criticalBound (fun _ ↦ A) (fun _ ↦ B) φ) u) (i : Fin m)
    (hctrl : Matrix.IsControllable A (Matrix.replicateCol (Fin 1) (fun k ↦ B k i))) :
    ∃ lmd : ℝ → Fin n → ℝ,
      IsAdjointSolution (fun _ ↦ A) lmd ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, lmd t ≠ 0) ∧
      ({t ∈ Set.Icc (0 : ℝ) 1 | (Bᵀ *ᵥ lmd t) i = 0}).Finite ∧
      (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1),
        u t i = if (Bᵀ *ᵥ lmd t) i ≤ 0 then criticalBound (fun _ ↦ A) (fun _ ↦ B) φ
          else -criticalBound (fun _ ↦ A) (fun _ ↦ B) φ) := by
  refine bangBang_ae_of_finite_zeros continuous_const continuous_const hn hu i
    fun lmd hlmd_sol hlmd_ne ↦ ?_
  let bCol : Matrix (Fin n) (Fin 1) ℝ := Matrix.replicateCol (Fin 1) (fun k ↦ B k i)
  have hfin := Dynamics.finite_zeros_adjoint_switching_of_isControllable hctrl
    (hlmd_ne 1 (Set.right_mem_Icc.mpr zero_le_one)) 0 1
  rwa [show {t ∈ Set.Icc (0 : ℝ) 1 | (Bᵀ *ᵥ lmd t) i = 0} =
      {t ∈ Set.Icc (0 : ℝ) 1 | bColᵀ *ᵥ (NormedSpace.exp ((1 - t) • Aᵀ) *ᵥ lmd 1) = 0} by
    ext t; refine and_congr_right fun ht ↦ ?_
    rw [adjointSolution_eq_propagator_transpose continuous_const hlmd_sol ht,
      Matrix.stateTransitionMatrix_const, ← Matrix.exp_transpose, Matrix.transpose_smul]
    exact ⟨fun h0 ↦ by ext j; simpa [bCol, Matrix.mulVec, dotProduct] using h0,
      fun h0 ↦ by simpa [bCol, Matrix.mulVec, dotProduct] using congrFun h0 0⟩]

/-- **Zero-gap property of critical feasibility**: at $a = a_c$, a critically feasible control $u$
satisfies $u_{\mathcal{A}} = u_{\mathcal{B}} = u$, so $(u, u)$ is a best approximation pair for
$(\mathcal{A}, \mathcal{B}_{a_c})$ with gap vector $v = u - u = 0$. -/
theorem criticallyFeasible_gap_zero_remark {n m r : ℕ}
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (φ : (Fin n → ℝ) × (Fin n → ℝ) →ᵃ[ℝ] (Fin r → ℝ)) {u : ControlSpace m}
    (hu : IsCriticallyFeasible A B φ (criticalBound A B φ) u) :
    IsBestApproxPair A B φ (fun _ _ ↦ -criticalBound A B φ)
      (fun _ _ ↦ criticalBound A B φ) u u ∧ gapVector u u = 0 := by
  obtain ⟨_, huA, huB⟩ := (isCriticallyFeasible_iff A B φ _ u).mp hu; rw [symmBox_def] at huB
  refine ⟨(isBestApproxPair_iff A B φ _ _ u u).mpr ⟨huA, huB, fun _ _ _ _ ↦ ?_⟩, ?_⟩
  · rw [bestApproxObj_apply, bestApproxObj_apply, sub_self, norm_zero, zero_pow two_ne_zero,
      mul_zero]; positivity
  · rw [gapVector_apply, sub_self]

end Theorem4

end Papers.arxiv_2401_08176
