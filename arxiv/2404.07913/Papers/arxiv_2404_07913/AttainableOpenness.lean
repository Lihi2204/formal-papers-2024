module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Agrachev, Bettina Kazandjian,
   "Optimal Control for Linear Systems with L1-norm cost", arXiv:2404.07913,
   https://arxiv.org/abs/2404.07913. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07913.Defs
public import Papers.arxiv_2404_07913.FiniteHorizon

import PaperLib.Optimization.Control.TrajectoryCompactness
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Topology.Algebra.InfiniteSum.UniformOn
import Mathlib.Topology.Sequences

/-!
# Openness of the Interior Attainable Domain and Continuity of Finite-Horizon $L^1$ Optimal Cost

Openness of the parameter-state domain
$\{(T, x_0, A, B) : T > 0,\; x_0 \in \mathrm{int}(\mathcal{A}_T(A, B))\}$
and joint continuity of the finite-horizon $L^1$-optimal stabilization cost $\mu_T(x_0; A, B)$ with
respect to the time horizon $T$, initial state $x_0$, and system matrices $(A, B)$.

## Main declarations

- `Papers.«arxiv-2404.07913».interiorAttainableDomain`,
  `Papers.«arxiv-2404.07913».interiorAttainableDomain_def`,
  `Papers.«arxiv-2404.07913».mem_interiorAttainableDomain_iff`: parameter-state domain where
  $T > 0$ and $x_0 \in \mathrm{int}(\mathcal{A}_T(A, B))$.
- `Papers.«arxiv-2404.07913».isOpen_interiorAttainableDomain`: Theorem 2 (part 1) — openness of
  `interiorAttainableDomain n m`.
- `Papers.«arxiv-2404.07913».continuousOn_optCostFinite`: Theorem 2 (part 2) — joint continuity
  of `(T, x₀, A, B) ↦ optCostFinite A B T x₀` on `interiorAttainableDomain n m`.

## Source correspondence

Formalizes Section 2 (`\section{Finite Horizon}`, lines 252–362, Theorem 2) of Andrei Agrachev and
Bettina Kazandjian, *Optimal Control for Linear Systems with $L^1$-norm Cost*, `arXiv:2404.07913`.
-/

public section

open Filter MeasureTheory NormedSpace Set
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator Pointwise Topology

namespace Papers.arxiv_2404_07913

/-! ### Weak-$*$ Sequential Compactness and Kernel Continuity Helpers -/

section WeakAndKernelHelpers

variable {n m : ℕ}

private theorem norm_ofLp_apply_le (x : EuclideanSpace ℝ (Fin m)) (k : Fin m) :
    ‖x.ofLp k‖ ≤ ‖x‖ := by
  have hsq : ‖x.ofLp k‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖x.ofLp i‖) (Finset.mem_univ k)
  nlinarith [norm_nonneg (x.ofLp k), norm_nonneg x]

private theorem abs_coord_le_one_of_adm {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin m)} (hu : IsAdmissibleControl T u) {t : ℝ}
    (ht : t ∈ Icc 0 T) (k : Fin m) :
    |(u t).ofLp k| ≤ 1 := by
  calc |(u t).ofLp k| = ‖(u t).ofLp k‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖u t‖ := norm_ofLp_apply_le (u t) k
    _ ≤ 1 := hu.2 t ht

/-- Weak-$*$ sequential compactness of admissible controls `u_j : [0, T] → B_1(0) ⊆ ℝ^m`
(`arXiv:2404.07913`, Section 2). -/
theorem exists_subseq_weak_tendsto_adm {T : ℝ} (hT : 0 ≤ T)
    {u : ℕ → ℝ → EuclideanSpace ℝ (Fin m)} (hu : ∀ j, IsAdmissibleControl T (u j)) :
    ∃ (φ : ℕ → ℕ) (u_lim : ℝ → EuclideanSpace ℝ (Fin m)),
      StrictMono φ ∧
      IsAdmissibleControl T u_lim ∧
      ∀ (k : Fin m) (ψ : ℝ → ℝ), IntegrableOn ψ (Icc 0 T) →
        Tendsto (fun r ↦ ∫ t in (0 : ℝ)..T, (u (φ r) t).ofLp k * ψ t) atTop
          (𝓝 (∫ t in (0 : ℝ)..T, (u_lim t).ofLp k * ψ t)) := by
  classical
  let e : EuclideanSpace ℝ (Fin m) ≃L[ℝ] (Fin m → ℝ) := EuclideanSpace.equiv (Fin m) ℝ
  let U : Set (Fin m → ℝ) := e '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1
  have hU_comp : IsCompact U :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) 1).image e.continuous
  have hU_conv : Convex ℝ U :=
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin m)) 1).linear_image
      e.toLinearEquiv.toLinearMap
  obtain ⟨φ, u'_lim, hφ_mono, hu'_lim_meas, hu'_lim_mem, hweak⟩ :=
    Dynamics.exists_subseq_weak_tendsto_mem_convex hT hU_comp hU_conv
      (fun j ↦ e.continuous.comp_aestronglyMeasurable (hu j).1)
      (fun j ↦ ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦
        ⟨u j t, by simpa using (hu j).2 t ht, rfl⟩)
  let u_lim : ℝ → EuclideanSpace ℝ (Fin m) :=
    fun t ↦ if u'_lim t ∈ U then e.symm (u'_lim t) else 0
  have hae_eq : u_lim =ᵐ[volume.restrict (Icc 0 T)] fun t ↦ e.symm (u'_lim t) :=
    hu'_lim_mem.mono fun t ht ↦ ite_eq_left_iff.mpr fun hnot ↦ absurd ht hnot
  have hu_lim_bdd : ∀ t ∈ Icc 0 T, ‖u_lim t‖ ≤ 1 := by
    intro t _
    by_cases htU : u'_lim t ∈ U
    · obtain ⟨y, hy, hy_eq⟩ := id htU
      have hsymm : e.symm (u'_lim t) = y := by rw [← hy_eq, e.symm_apply_apply]
      have hu_eq : u_lim t = y := by
        dsimp only [u_lim]
        rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd htU hnot), hsymm]
      rw [hu_eq]
      simpa using hy
    · have hu_eq : u_lim t = 0 := ite_eq_right_iff.mpr fun hmem ↦ absurd hmem htU
      rw [hu_eq, norm_zero]
      exact zero_le_one
  refine ⟨φ, u_lim, hφ_mono,
    ⟨(e.symm.continuous.comp_aestronglyMeasurable hu'_lim_meas).congr hae_eq.symm, hu_lim_bdd⟩,
    fun k ψ hψ ↦ ?_⟩
  have h_int_eq :
      (∫ t in (0 : ℝ)..T, (u_lim t).ofLp k * ψ t) = ∫ t in (0 : ℝ)..T, u'_lim t k * ψ t := by
    rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT,
      setIntegral_congr_set Ioc_ae_eq_Icc, setIntegral_congr_set Ioc_ae_eq_Icc]
    refine integral_congr_ae ?_
    filter_upwards [hae_eq] with t ht
    rw [ht]
    rfl
  rw [h_int_eq]
  exact hweak k ψ hψ

/-- Weak-$*$ continuity of the linear control-to-state integral
`u ↦ ∫_0^T exp(-τ A) B u(τ) dτ` on admissible controls. -/
theorem tendsto_integral_exp_mul_weak (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) {T : ℝ} (hT : 0 ≤ T)
    {u : ℕ → ℝ → EuclideanSpace ℝ (Fin m)} {u_lim : ℝ → EuclideanSpace ℝ (Fin m)}
    (hu : ∀ r, IsAdmissibleControl T (u r)) (hu_lim : IsAdmissibleControl T u_lim)
    (hweak : ∀ (k : Fin m) (ψ : ℝ → ℝ), IntegrableOn ψ (Icc 0 T) →
      Tendsto (fun r ↦ ∫ t in (0 : ℝ)..T, (u r t).ofLp k * ψ t) atTop
        (𝓝 (∫ t in (0 : ℝ)..T, (u_lim t).ofLp k * ψ t))) :
    Tendsto (fun r ↦ ∫ τ in (0 : ℝ)..T, matCLM (exp ((-τ) • A) * B) (u r τ)) atTop
      (𝓝 (∫ τ in (0 : ℝ)..T, matCLM (exp ((-τ) • A) * B) (u_lim τ))) := by
  let ψ : Fin m → ℝ → EuclideanSpace ℝ (Fin n) := fun k τ ↦
    matCLM (exp ((-τ) • A) * B) (EuclideanSpace.single k 1)
  have hψ_cont : ∀ k : Fin m, Continuous (ψ k) := fun k ↦
    (continuous_exp_neg_smul_mul A B).clm_apply continuous_const
  have hdecomp : ∀ v : ℝ → EuclideanSpace ℝ (Fin m), IsAdmissibleControl T v →
      (∫ τ in (0 : ℝ)..T, matCLM (exp ((-τ) • A) * B) (v τ)) =
        ∑ k : Fin m, ∫ τ in (0 : ℝ)..T, (v τ).ofLp k • ψ k τ := by
    intro v hv
    have hfun : (fun τ ↦ matCLM (exp ((-τ) • A) * B) (v τ)) =
        fun τ ↦ ∑ k : Fin m, (v τ).ofLp k • ψ k τ := by
      ext τ i
      simp [ψ, matCLM_apply, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    rw [hfun, intervalIntegral.integral_finsetSum]
    intro k _
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    refine IntegrableOn.mono_set ?_ Ioc_subset_Icc_self
    have hk_meas : AEStronglyMeasurable (fun τ ↦ (v τ).ofLp k) (volume.restrict (Icc 0 T)) :=
      ((continuous_apply k).comp (EuclideanSpace.equiv (Fin m) ℝ).continuous
        ).comp_aestronglyMeasurable hv.1
    obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := T)).image
      (continuous_norm.comp (hψ_cont k))).bddAbove
    refine IntegrableOn.of_bound measure_Icc_lt_top
      (hk_meas.smul (hψ_cont k).aestronglyMeasurable) (max C 0)
      (ae_restrict_of_forall_mem measurableSet_Icc fun τ hτ ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]
    calc |(v τ).ofLp k| * ‖ψ k τ‖ ≤ 1 * max C 0 := by
          gcongr
          · exact abs_coord_le_one_of_adm hv hτ k
          · exact (hC ⟨τ, hτ, rfl⟩).trans (le_max_left C 0)
      _ = max C 0 := one_mul _
  simp_rw [hdecomp (u _) (hu _), hdecomp u_lim hu_lim]
  refine tendsto_finsetSum Finset.univ fun k _ ↦ ?_
  have hw_meas : ∀ r, AEStronglyMeasurable (fun τ ↦ (u r τ).ofLp k)
      (volume.restrict (Icc 0 T)) := fun r ↦
    ((continuous_apply k).comp (EuclideanSpace.equiv (Fin m) ℝ).continuous
      ).comp_aestronglyMeasurable (hu r).1
  have hw_bdd : ∀ r, ∀ᵐ τ ∂volume.restrict (Icc 0 T), |(u r τ).ofLp k| ≤ 1 := fun r ↦
    ae_restrict_of_forall_mem measurableSet_Icc fun τ hτ ↦
      abs_coord_le_one_of_adm (hu r) hτ k
  have hw_lim_meas : AEStronglyMeasurable (fun τ ↦ (u_lim τ).ofLp k)
      (volume.restrict (Icc 0 T)) :=
    ((continuous_apply k).comp (EuclideanSpace.equiv (Fin m) ℝ).continuous
      ).comp_aestronglyMeasurable hu_lim.1
  have hw_lim_bdd : ∀ᵐ τ ∂volume.restrict (Icc 0 T), |(u_lim τ).ofLp k| ≤ 1 :=
    ae_restrict_of_forall_mem measurableSet_Icc fun τ hτ ↦
      abs_coord_le_one_of_adm hu_lim hτ k
  exact Dynamics.tendsto_intervalIntegral_smul_of_tendsto_mul hT
    ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT hw_meas hw_bdd hw_lim_meas hw_lim_bdd
    (hweak k) (hψ_cont k).integrableOn_Icc

/-- Weak-$*$ lower semicontinuity of the $L^1$ control cost `costFinite T`. -/
theorem costFinite_le_of_weak {T : ℝ} (hT : 0 ≤ T)
    {u : ℕ → ℝ → EuclideanSpace ℝ (Fin m)} {u_lim : ℝ → EuclideanSpace ℝ (Fin m)}
    (hu : ∀ r, IsAdmissibleControl T (u r)) (hu_lim : IsAdmissibleControl T u_lim)
    (hweak : ∀ (k : Fin m) (ψ : ℝ → ℝ), IntegrableOn ψ (Icc 0 T) →
      Tendsto (fun r ↦ ∫ t in (0 : ℝ)..T, (u r t).ofLp k * ψ t) atTop
        (𝓝 (∫ t in (0 : ℝ)..T, (u_lim t).ofLp k * ψ t)))
    {a : ℝ} (hcost : ∀ r, costFinite T (u r) ≤ a) :
    costFinite T u_lim ≤ a := by
  let v : ℝ → EuclideanSpace ℝ (Fin m) := fun t ↦ ‖u_lim t‖⁻¹ • u_lim t
  have hv_meas : AEStronglyMeasurable v (volume.restrict (Icc 0 T)) :=
    hu_lim.1.norm.aemeasurable.inv.aestronglyMeasurable.smul hu_lim.1
  have hv_norm : ∀ t : ℝ, ‖v t‖ ≤ 1 := by
    intro t
    by_cases ht : u_lim t = 0
    · simp [v, ht]
    · simp [v, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr ht)]
  have hv_coord_int : ∀ k : Fin m, IntegrableOn (fun t ↦ (v t).ofLp k) (Icc 0 T) := fun k ↦
    IntegrableOn.of_bound measure_Icc_lt_top
      (((continuous_apply k).comp (EuclideanSpace.equiv (Fin m) ℝ).continuous
        ).comp_aestronglyMeasurable hv_meas) 1
      (Eventually.of_forall fun t ↦ (norm_ofLp_apply_le (v t) k).trans (hv_norm t))
  have hcoord_int_Ioc : ∀ (w : ℝ → EuclideanSpace ℝ (Fin m)), IsAdmissibleControl T w →
      ∀ k : Fin m, IntegrableOn (fun t ↦ (w t).ofLp k * (v t).ofLp k) (Ioc 0 T) := by
    intro w hw k
    refine IntegrableOn.mono_set ?_ Ioc_subset_Icc_self
    have hw_meas : AEStronglyMeasurable (fun t ↦ (w t).ofLp k) (volume.restrict (Icc 0 T)) :=
      ((continuous_apply k).comp (EuclideanSpace.equiv (Fin m) ℝ).continuous
        ).comp_aestronglyMeasurable hw.1
    refine Integrable.bdd_mul (c := 1) (hv_coord_int k) hw_meas ?_
    exact ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ by
      simpa [Real.norm_eq_abs] using abs_coord_le_one_of_adm hw ht k
  have hcoord_int : ∀ (w : ℝ → EuclideanSpace ℝ (Fin m)), IsAdmissibleControl T w →
      ∀ k : Fin m, IntervalIntegrable (fun t ↦ (w t).ofLp k * (v t).ofLp k) volume 0 T :=
    fun w hw k ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr (hcoord_int_Ioc w hw k)
  have hpair_eq : ∀ w : ℝ → EuclideanSpace ℝ (Fin m), IsAdmissibleControl T w →
      (∫ t in (0 : ℝ)..T, inner ℝ (v t) (w t)) =
        ∑ k : Fin m, ∫ t in (0 : ℝ)..T, (w t).ofLp k * (v t).ofLp k := by
    intro w hw
    have hfun : (fun t ↦ inner ℝ (v t) (w t)) =
        fun t ↦ ∑ k : Fin m, (w t).ofLp k * (v t).ofLp k := by
      ext t
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    rw [hfun, intervalIntegral.integral_finsetSum fun k _ ↦ hcoord_int w hw k]
  have hlim_pair :
      Tendsto (fun r ↦ ∫ t in (0 : ℝ)..T, inner ℝ (v t) (u r t)) atTop
        (𝓝 (∫ t in (0 : ℝ)..T, inner ℝ (v t) (u_lim t))) := by
    simp_rw [hpair_eq (u _) (hu _), hpair_eq u_lim hu_lim]
    exact tendsto_finsetSum Finset.univ fun k _ ↦ hweak k _ (hv_coord_int k)
  have hcost_lim : costFinite T u_lim = ∫ t in (0 : ℝ)..T, inner ℝ (v t) (u_lim t) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    by_cases ht : u_lim t = 0
    · simp [v, ht]
    · simp only [v, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_mul_norm]
      rw [← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr ht), one_mul]
  have hle_seq : ∀ r, ∫ t in (0 : ℝ)..T, inner ℝ (v t) (u r t) ≤ a := by
    intro r
    refine le_trans ?_ (hcost r)
    have hint1 : IntervalIntegrable (fun t ↦ inner ℝ (v t) (u r t)) volume 0 T := by
      have hfun : (fun t ↦ inner ℝ (v t) (u r t)) =
          fun t ↦ ∑ k : Fin m, (u r t).ofLp k * (v t).ofLp k := by
        ext t
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
      rw [hfun, intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
      have hsum_int : ∀ s : Finset (Fin m),
          IntegrableOn (fun t ↦ ∑ k ∈ s, (u r t).ofLp k * (v t).ofLp k) (Ioc 0 T) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert b s' hb ih =>
          simp_rw [Finset.sum_insert hb]
          exact (hcoord_int_Ioc (u r) (hu r) b).add ih
      exact hsum_int Finset.univ
    refine intervalIntegral.integral_mono_on hT hint1 ((hu r).intervalIntegrable hT).norm ?_
    intro t _
    calc inner ℝ (v t) (u r t) ≤ ‖v t‖ * ‖u r t‖ := real_inner_le_norm (v t) (u r t)
      _ ≤ 1 * ‖u r t‖ := mul_le_mul_of_nonneg_right (hv_norm t) (norm_nonneg _)
      _ = ‖u r t‖ := one_mul _
  rw [hcost_lim]
  exact le_of_tendsto hlim_pair (Eventually.of_forall hle_seq)

/-- Restriction of coordinatewise weak-$*$ convergence from `[0, T + 1]` to `[0, T]`. -/
theorem tendsto_weak_restrict_left {T : ℝ} (hT : 0 ≤ T)
    {u : ℕ → ℝ → EuclideanSpace ℝ (Fin m)} {u_lim : ℝ → EuclideanSpace ℝ (Fin m)}
    (hweak : ∀ (k : Fin m) (ψ : ℝ → ℝ), IntegrableOn ψ (Icc 0 (T + 1)) →
      Tendsto (fun r ↦ ∫ t in (0 : ℝ)..(T + 1), (u r t).ofLp k * ψ t) atTop
        (𝓝 (∫ t in (0 : ℝ)..(T + 1), (u_lim t).ofLp k * ψ t))) :
    ∀ (k : Fin m) (ψ : ℝ → ℝ), IntegrableOn ψ (Icc 0 T) →
      Tendsto (fun r ↦ ∫ t in (0 : ℝ)..T, (u r t).ofLp k * ψ t) atTop
        (𝓝 (∫ t in (0 : ℝ)..T, (u_lim t).ofLp k * ψ t)) := by
  intro k ψ hψ
  let ψExt : ℝ → ℝ := (Icc 0 T).indicator ψ
  have hψExt_int : IntegrableOn ψExt (Icc 0 (T + 1)) :=
    (hψ.integrable_indicator measurableSet_Icc).integrableOn
  have hinter : Ioc 0 (T + 1) ∩ Icc 0 T = Ioc 0 T := by
    ext t
    simp only [mem_inter_iff, mem_Ioc, mem_Icc]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.1, h2.2⟩,
      fun h ↦ ⟨⟨h.1, by linarith [h.2]⟩, ⟨h.1.le, h.2⟩⟩⟩
  have h_eq : ∀ v : ℝ → EuclideanSpace ℝ (Fin m),
      (∫ t in (0 : ℝ)..(T + 1), (v t).ofLp k * ψExt t) =
        ∫ t in (0 : ℝ)..T, (v t).ofLp k * ψ t := by
    intro v
    rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le hT]
    have hmul : (fun t ↦ (v t).ofLp k * ψExt t) =
        (Icc 0 T).indicator (fun t ↦ (v t).ofLp k * ψ t) := by
      ext t; by_cases ht : t ∈ Icc 0 T <;> simp [ψExt, ht]
    rw [hmul, setIntegral_indicator measurableSet_Icc, hinter]
  simpa only [h_eq] using hweak k ψExt hψExt_int

private theorem continuous_matrix_exp :
    Continuous (NormedSpace.exp : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) := by
  have : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℝ) := NormedAlgebra.restrictScalars ℚ ℝ _
  exact NormedSpace.exp_continuous

/-- Joint continuity of the matrix kernel `(A, B, t) ↦ matCLM (exp (-t • A) * B)`. -/
theorem continuous_exp_neg_smul_mul_joint :
    Continuous fun q : (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ) × ℝ ↦
      matCLM (exp ((-q.2) • q.1.1) * q.1.2) := by
  refine continuous_matCLM.comp ?_
  have hexp : Continuous fun q : (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ) × ℝ ↦
      exp ((-q.2) • q.1.1) :=
    continuous_matrix_exp.comp (continuous_snd.neg.smul (continuous_fst.comp continuous_fst))
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  simp only [Matrix.mul_apply]
  have hsum : ∀ s : Finset (Fin n), Continuous
      (fun q : (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ) × ℝ ↦
        ∑ k ∈ s, exp ((-q.2) • q.1.1) i k * q.1.2 k j) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact continuous_const
    | @insert a s' ha ih =>
      simp_rw [Finset.sum_insert ha]
      have h1 : Continuous fun q : (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ) × ℝ ↦
          exp ((-q.2) • q.1.1) i a :=
        (continuous_apply a).comp ((continuous_apply i).comp hexp)
      have h2 : Continuous fun q : (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ) × ℝ ↦
          q.1.2 a j :=
        (continuous_apply j).comp ((continuous_apply a).comp (continuous_snd.comp continuous_fst))
      exact (h1.mul h2).add ih
  exact hsum Finset.univ

end WeakAndKernelHelpers

/-! ### Interval Attainable Sets and Controllability from Interiority -/

section IntervalAttainableSets

variable {n m : ℕ}

/-- Admissibility of a control `u : ℝ → EuclideanSpace ℝ (Fin m)` on a compact interval `[a, b]`:
measurable on `[a, b]` with Euclidean norm bounded by `1` everywhere on `[a, b]`. -/
@[expose] def IsAdmissibleOn (a b : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin m)) : Prop :=
  AEStronglyMeasurable u (volume.restrict (Icc a b)) ∧ ∀ t ∈ Icc a b, ‖u t‖ ≤ 1

/-- Definitional unfolding of `IsAdmissibleOn`. -/
theorem isAdmissibleOn_def (a b : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin m)) :
    IsAdmissibleOn a b u =
      (AEStronglyMeasurable u (volume.restrict (Icc a b)) ∧ ∀ t ∈ Icc a b, ‖u t‖ ≤ 1) :=
  rfl

/-- Characterization of `IsAdmissibleOn` on `[a, b]`. -/
@[simp, grind =]
theorem isAdmissibleOn_iff {a b : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin m)} :
    IsAdmissibleOn a b u ↔
      AEStronglyMeasurable u (volume.restrict (Icc a b)) ∧ ∀ t ∈ Icc a b, ‖u t‖ ≤ 1 :=
  Iff.rfl

/-- Interval attainable set `∫_a^b exp(-t A) B u(t) dt` over controls admissible on `[a, b]`. -/
@[expose] def attainableSetInterval (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (a b : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {z | ∃ u, IsAdmissibleOn a b u ∧
    z = ∫ t in a..b, matCLM (exp ((-t) • A) * B) (u t)}

/-- Definitional unfolding of `attainableSetInterval`. -/
theorem attainableSetInterval_def (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (a b : ℝ) :
    attainableSetInterval A B a b =
      {z | ∃ u, IsAdmissibleOn a b u ∧
        z = ∫ t in a..b, matCLM (exp ((-t) • A) * B) (u t)} :=
  rfl

/-- Membership characterization for `attainableSetInterval`. -/
@[simp, grind =]
theorem mem_attainableSetInterval_iff {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {a b : ℝ} {z : EuclideanSpace ℝ (Fin n)} :
    z ∈ attainableSetInterval A B a b ↔
      ∃ u, IsAdmissibleOn a b u ∧
        z = ∫ t in a..b, matCLM (exp ((-t) • A) * B) (u t) :=
  Iff.rfl

/-- Identification of `attainableSetInterval A B 0 T` with `attainableSet A B T`. -/
theorem attainableSetInterval_zero_eq (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (T : ℝ) :
    attainableSetInterval A B 0 T = attainableSet A B T := by
  ext x₀
  exact (mem_attainableSet_iff_integral (A := A) (B := B) (T := T) (x₀ := x₀)).symm

private theorem intervalIntegrable_exp_mul_on {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {a b : ℝ} (hab : a ≤ b)
    {u : ℝ → EuclideanSpace ℝ (Fin m)} (hu : IsAdmissibleOn a b u) :
    IntervalIntegrable (fun τ ↦ matCLM (exp ((-τ) • A) * B) (u τ)) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  refine IntegrableOn.mono_set ?_ Ioc_subset_Icc_self
  have hcont := continuous_exp_neg_smul_mul A B
  have haes : AEStronglyMeasurable
      (fun τ ↦ matCLM (exp ((-τ) • A) * B) (u τ)) (volume.restrict (Icc a b)) := by
    have hsum : (fun τ ↦ matCLM (exp ((-τ) • A) * B) (u τ)) =
        fun τ ↦ ∑ j : Fin m, (u τ).ofLp j •
          matCLM (exp ((-τ) • A) * B) (EuclideanSpace.single j 1) := by
      ext τ i
      simp [matCLM_apply, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    rw [hsum]
    refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦ ?_
    have hj_meas : AEStronglyMeasurable (fun τ ↦ (u τ).ofLp j) (volume.restrict (Icc a b)) :=
      ((continuous_apply j).comp (EuclideanSpace.equiv (Fin m) ℝ).continuous
        ).comp_aestronglyMeasurable hu.1
    exact hj_meas.smul (hcont.clm_apply continuous_const).aestronglyMeasurable
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := a) (b := b)).image
    (continuous_norm.comp hcont)).bddAbove
  refine IntegrableOn.of_bound measure_Icc_lt_top haes (max C 0)
    (ae_restrict_of_forall_mem measurableSet_Icc fun τ hτ ↦ ?_)
  calc ‖matCLM (exp ((-τ) • A) * B) (u τ)‖
      ≤ ‖matCLM (exp ((-τ) • A) * B)‖ * ‖u τ‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ max C 0 * 1 := by
        gcongr
        · exact (hC ⟨τ, hτ, rfl⟩).trans (le_max_left _ _)
        · exact hu.2 τ hτ
    _ = max C 0 := mul_one _

/-- Convexity of the interval attainable set `attainableSetInterval A B a b` for `a ≤ b`. -/
theorem convex_attainableSetInterval (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) {a b : ℝ} (hab : a ≤ b) :
    Convex ℝ (attainableSetInterval A B a b) := by
  rintro x₁ ⟨u₁, hu₁, rfl⟩ x₂ ⟨u₂, hu₂, rfl⟩ c₁ c₂ hc₁ hc₂ hsum
  refine ⟨fun t ↦ c₁ • u₁ t + c₂ • u₂ t,
    ⟨(hu₁.1.const_smul c₁).add (hu₂.1.const_smul c₂), fun t ht ↦ ?_⟩, ?_⟩
  · calc ‖c₁ • u₁ t + c₂ • u₂ t‖
        ≤ ‖c₁ • u₁ t‖ + ‖c₂ • u₂ t‖ := norm_add_le _ _
      _ = c₁ * ‖u₁ t‖ + c₂ * ‖u₂ t‖ := by
          simp [norm_smul, Real.norm_of_nonneg hc₁, Real.norm_of_nonneg hc₂]
      _ ≤ c₁ * 1 + c₂ * 1 := by
          gcongr
          · exact hu₁.2 t ht
          · exact hu₂.2 t ht
      _ = 1 := by linarith
  · have h1 := (intervalIntegrable_exp_mul_on (A := A) (B := B) hab hu₁).smul c₁
    have h2 := (intervalIntegrable_exp_mul_on (A := A) (B := B) hab hu₂).smul c₂
    rw [← intervalIntegral.integral_smul, ← intervalIntegral.integral_smul,
      ← intervalIntegral.integral_add
        (f := fun x ↦ c₁ • matCLM (exp ((-x) • A) * B) (u₁ x))
        (g := fun x ↦ c₂ • matCLM (exp ((-x) • A) * B) (u₂ x)) h1 h2]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    simp [map_add, map_smul]

private theorem shift_admissibleOn_to_zero {a b : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin m)} (hu : IsAdmissibleOn a b u) :
    IsAdmissibleControl (b - a) (fun s ↦ u (a + s)) := by
  refine ⟨?_, fun s hs ↦ hu.2 (a + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
  have hqmp : QuasiMeasurePreserving (fun s : ℝ ↦ a + s)
      (volume.restrict (Icc 0 (b - a))) (volume.restrict (Icc a b)) := by
    have hm : Measurable (fun s : ℝ ↦ a + s) := measurable_const_add a
    refine ⟨hm.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hzero ↦ ?_⟩
    rw [Measure.map_apply hm hs, Measure.restrict_apply (hm hs)]
    rw [Measure.restrict_apply hs] at hzero
    have hpre : (fun r : ℝ ↦ a + r) ⁻¹' s ∩ Icc 0 (b - a) =
        (fun r : ℝ ↦ a + r) ⁻¹' (s ∩ Icc a b) := by
      ext r; simp only [mem_inter_iff, mem_preimage, mem_Icc]
      exact ⟨fun ⟨hr, h0, hba⟩ ↦ ⟨hr, by linarith, by linarith⟩,
        fun ⟨hr, ha, hb⟩ ↦ ⟨hr, by linarith, by linarith⟩⟩
    rw [hpre, ← Measure.map_apply hm (hs.inter measurableSet_Icc),
      (measurePreserving_add_left volume a).map_eq, hzero]
  exact hu.1.comp_quasiMeasurePreserving hqmp

private theorem shift_admissibleControl_from_zero {a b : ℝ}
    {v : ℝ → EuclideanSpace ℝ (Fin m)} (hv : IsAdmissibleControl (b - a) v) :
    IsAdmissibleOn a b (fun t ↦ v (t - a)) := by
  refine ⟨?_, fun t ht ↦ hv.2 (t - a) ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
  have hqmp : QuasiMeasurePreserving (fun t : ℝ ↦ t - a)
      (volume.restrict (Icc a b)) (volume.restrict (Icc 0 (b - a))) := by
    have hm : Measurable (fun t : ℝ ↦ t - a) := measurable_sub_const a
    refine ⟨hm.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hzero ↦ ?_⟩
    rw [Measure.map_apply hm hs, Measure.restrict_apply (hm hs)]
    rw [Measure.restrict_apply hs] at hzero
    have hpre : (fun r : ℝ ↦ r - a) ⁻¹' s ∩ Icc a b =
        (fun r : ℝ ↦ r - a) ⁻¹' (s ∩ Icc 0 (b - a)) := by
      ext r; simp only [mem_inter_iff, mem_preimage, mem_Icc]
      exact ⟨fun ⟨hr, ha, hb⟩ ↦ ⟨hr, by linarith, by linarith⟩,
        fun ⟨hr, h0, hba⟩ ↦ ⟨hr, by linarith, by linarith⟩⟩
    rw [hpre, ← Measure.map_apply hm (hs.inter measurableSet_Icc),
      (measurePreserving_sub_right volume a).map_eq, hzero]
  exact hv.1.comp_quasiMeasurePreserving hqmp

private theorem attainableSetInterval_eq_image (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) {a b : ℝ} (hab : a ≤ b) :
    attainableSetInterval A B a b =
      (matCLM (exp ((-a) • A))) '' attainableSet A B (b - a) := by
  ext z
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hv := shift_admissibleOn_to_zero hu
    refine ⟨∫ s in (0 : ℝ)..(b - a), matCLM (exp ((-s) • A) * B) (u (a + s)),
      mem_attainableSet_iff_integral.mpr ⟨fun s ↦ u (a + s), hv, rfl⟩, ?_⟩
    rw [← (matCLM (exp ((-a) • A))).intervalIntegral_comp_comm
      (intervalIntegrable_exp_mul_control (A := A) (B := B) hba hv)]
    have hcomp := intervalIntegral.integral_comp_add_left
      (fun τ ↦ matCLM (exp ((-τ) • A) * B) (u τ)) a (a := 0) (b := b - a)
    simp only [add_zero, add_sub_cancel] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [← matCLM_mul]
    congr 2
    have hcomm : Commute ((-a) • A) ((-s) • A) :=
      ((Commute.refl A).smul_left (-a)).smul_right (-s)
    rw [neg_add, add_smul, Matrix.exp_add_of_commute _ _ hcomm, Matrix.mul_assoc]
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨v, hv, rfl⟩ := mem_attainableSet_iff_integral.mp hy
    refine ⟨fun t ↦ v (t - a), shift_admissibleControl_from_zero hv, ?_⟩
    rw [← (matCLM (exp ((-a) • A))).intervalIntegral_comp_comm
      (intervalIntegrable_exp_mul_control (A := A) (B := B) hba hv)]
    have hcomp := intervalIntegral.integral_comp_add_left
      (fun τ ↦ matCLM (exp ((-τ) • A) * B) (v (τ - a))) a (a := 0) (b := b - a)
    simp only [add_zero, add_sub_cancel, add_sub_cancel_left] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [← matCLM_mul]
    congr 2
    have hcomm : Commute ((-a) • A) ((-s) • A) :=
      ((Commute.refl A).smul_left (-a)).smul_right (-s)
    rw [neg_add, add_smul, Matrix.exp_add_of_commute _ _ hcomm, Matrix.mul_assoc]

private theorem zero_mem_interior_attainableSet_of_nonempty {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hne : (interior (attainableSet A B T)).Nonempty) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (attainableSet A B T) := by
  obtain ⟨x, hx⟩ := hne
  have hneg : -x ∈ interior (attainableSet A B T) := by
    refine mem_interior.mpr ⟨(Homeomorph.neg (EuclideanSpace ℝ (Fin n))) ''
      interior (attainableSet A B T), ?_,
      (Homeomorph.neg (EuclideanSpace ℝ (Fin n))).isOpenMap _ isOpen_interior, ⟨x, hx, rfl⟩⟩
    rintro _ ⟨y, hy, rfl⟩
    exact neg_mem_attainableSet (interior_subset hy)
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) = (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (-x) := by
    rw [smul_neg, ← sub_eq_add_neg, sub_self]
  rw [h0]
  exact (convex_attainableSet A B hT).interior hx hneg (by norm_num) (by norm_num) (by norm_num)

private theorem isControllable_of_nonempty_interior_attainableSet
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} {T : ℝ}
    (hT : 0 < T) (hne : (interior (attainableSet A B T)).Nonempty) :
    Matrix.IsControllable A B := by
  refine Matrix.isControllable_of_posDef_weightedControllabilityGramian
    (A := A) (B := B) (S := fun _ ↦ (1 : ℝ)) (a := 0) (b := T) hT.le
    (continuousOn_const (c := (1 : ℝ))) ?_
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isSymm_weightedControllabilityGramian A B (fun _ ↦ 1) 0 T) ?_
  intro ξ hξ
  rw [star_trivial, Matrix.dotProduct_weightedControllabilityGramian_mulVec A B hT.le
    (continuousOn_const (c := (1 : ℝ))) ξ]
  simp only [one_mul]
  let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 ξ
  have hx_ne : x ≠ 0 := fun h ↦ hξ (by ext i; exact congrFun (congrArg WithLp.ofLp h) i)
  have hx_norm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior 0
    (zero_mem_interior_attainableSet_of_nonempty hT.le hne)
  set c : ℝ := r / (2 * ‖x‖)
  have hc_pos : 0 < c := div_pos hr_pos (by positivity)
  have hcx_mem : c • x ∈ attainableSet A B T := by
    refine interior_subset (hr_sub ?_)
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hc_pos.le]
    calc c * ‖x‖ = r / 2 := by dsimp only [c]; field_simp
      _ < r := half_lt_self hr_pos
  obtain ⟨u, hu, hcx_eq⟩ := mem_attainableSet_iff_integral.mp hcx_mem
  let g : ℝ → EuclideanSpace ℝ (Fin m) := fun τ ↦ matCLM (Bᵀ * exp ((-τ) • Aᵀ)) x
  have hg_cont : Continuous g := by
    have hg_eq : g = fun τ : ℝ ↦
        matCLM Bᵀ (matCLM (exp ((-τ) • Aᵀ) * (1 : Matrix (Fin n) (Fin n) ℝ)) x) := by
      ext τ; simp [g]
    rw [hg_eq]
    exact (matCLM Bᵀ).continuous.comp
      ((continuous_exp_neg_smul_mul Aᵀ (1 : Matrix (Fin n) (Fin n) ℝ)).clm_apply continuous_const)
  have h_inner_eq : inner ℝ x (c • x) = ∫ τ in (0 : ℝ)..T, inner ℝ (g τ) (u τ) := by
    have hint := intervalIntegrable_exp_mul_control (A := A) (B := B) hT.le hu
    have hcomm := (innerSL ℝ x).intervalIntegral_comp_comm hint
    change (innerSL ℝ x) (c • x) = _
    rw [hcx_eq, ← hcomm]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    change inner ℝ x (matCLM (exp ((-τ) • A) * B) (u τ)) = _
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, star_trivial]
    simp only [g, matCLM_apply]
    rw [dotProduct_comm, ← Matrix.dotProduct_transpose_mulVec,
      Matrix.transpose_mul, ← Matrix.exp_transpose, Matrix.transpose_smul]
  have h_pos_norm : 0 < ∫ τ in (0 : ℝ)..T, ‖g τ‖ := by
    have h_lhs : 0 < inner ℝ x (c • x) := by
      rw [inner_smul_right, real_inner_self_eq_norm_mul_norm]
      positivity
    have hint_g : IntervalIntegrable (fun τ ↦ ‖g τ‖) volume 0 T :=
      (continuous_norm.comp hg_cont).intervalIntegrable 0 T
    have hint_gu : IntervalIntegrable (fun τ ↦ inner ℝ (g τ) (u τ)) volume 0 T := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
      refine IntegrableOn.mono_set ?_ Ioc_subset_Icc_self
      have haes :
          AEStronglyMeasurable (fun τ ↦ inner ℝ (g τ) (u τ)) (volume.restrict (Icc 0 T)) := by
        have hsum : (fun τ ↦ inner ℝ (g τ) (u τ)) =
            fun τ ↦ ∑ k : Fin m, (g τ).ofLp k * (u τ).ofLp k := by
          ext τ
          rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
          simp_rw [mul_comm]
        rw [hsum]
        refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ ↦ ?_
        have hg_k : AEStronglyMeasurable (fun τ ↦ (g τ).ofLp k) (volume.restrict (Icc 0 T)) :=
          ((continuous_apply k).comp
            ((EuclideanSpace.equiv (Fin m) ℝ).continuous.comp hg_cont)).aestronglyMeasurable
        have hu_k := ((continuous_apply k).comp
          (EuclideanSpace.equiv (Fin m) ℝ).continuous).comp_aestronglyMeasurable hu.1
        exact hg_k.mul hu_k
      obtain ⟨M₀, hM₀⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := T)).image
        (continuous_norm.comp hg_cont)).bddAbove
      refine IntegrableOn.of_bound measure_Icc_lt_top haes (max M₀ 0)
        (ae_restrict_of_forall_mem measurableSet_Icc fun τ hτ ↦ ?_)
      rw [Real.norm_eq_abs]
      calc |inner ℝ (g τ) (u τ)| ≤ ‖g τ‖ * ‖u τ‖ := abs_real_inner_le_norm (g τ) (u τ)
        _ ≤ max M₀ 0 * 1 := by
            gcongr
            · exact (hM₀ ⟨τ, hτ, rfl⟩).trans (le_max_left _ _)
            · exact hu.2 τ hτ
        _ = max M₀ 0 := mul_one _
    have hle := intervalIntegral.integral_mono_on hT.le hint_gu hint_g fun τ _ ↦
      (real_inner_le_norm (g τ) (u τ)).trans
        (mul_le_of_le_one_right (norm_nonneg _) (hu.2 τ ‹_›))
    linarith
  have h_sq_eq : ∀ τ : ℝ,
      (Bᵀ *ᵥ (exp ((-τ) • Aᵀ) *ᵥ ξ)) ⬝ᵥ (Bᵀ *ᵥ (exp ((-τ) • Aᵀ) *ᵥ ξ)) = ‖g τ‖ ^ 2 := by
    intro τ
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    simp only [g, matCLM_apply, Matrix.mulVec_mulVec]
    rfl
  have h_int_sq :
      (∫ τ in (0 : ℝ)..T, (Bᵀ *ᵥ (exp ((-τ) • Aᵀ) *ᵥ ξ)) ⬝ᵥ (Bᵀ *ᵥ (exp ((-τ) • Aᵀ) *ᵥ ξ))) =
        ∫ τ in (0 : ℝ)..T, ‖g τ‖ ^ 2 :=
    intervalIntegral.integral_congr fun τ _ ↦ h_sq_eq τ
  rw [h_int_sq]
  by_contra h_not_pos
  push Not at h_not_pos
  have h_eq_zero : (∫ τ in (0 : ℝ)..T, ‖g τ‖ ^ 2) = 0 :=
    le_antisymm h_not_pos (intervalIntegral.integral_nonneg hT.le fun _ _ ↦ sq_nonneg _)
  have h_ae_zero := (intervalIntegral.integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun _ ↦ sq_nonneg _)
    ((continuous_norm.comp hg_cont).pow 2 |>.intervalIntegrable 0 T)).mp h_eq_zero
  rw [Ioc_eq_empty (not_lt.mpr hT.le), union_empty] at h_ae_zero
  have h_all_zero : ∀ τ ∈ Icc 0 T, ‖g τ‖ = 0 := by
    intro τ hτ
    have hsq0 : ‖g τ‖ ^ 2 = 0 := by
      have hcont_sq : Continuous fun s : ℝ ↦ ‖g s‖ ^ 2 := (continuous_norm.comp hg_cont).pow 2
      have h_eq_on : EqOn (fun s ↦ ‖g s‖ ^ 2) 0 (Ioc 0 T) := by
        intro s hs
        by_contra hne_s
        obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp
          (isOpen_ne.preimage hcont_sq) s hne_s
        have hpos_meas : volume (Ioc 0 T ∩ Metric.ball s δ) ≠ 0 := by
          have hsub : Ioo (max 0 (s - δ)) (min T (s + δ)) ⊆ Ioc 0 T ∩ Metric.ball s δ := by
            intro y hy
            rw [mem_Ioo] at hy
            refine ⟨⟨lt_of_le_of_lt (le_max_left _ _) hy.1,
              le_of_lt (lt_of_lt_of_le hy.2 (min_le_left _ _))⟩, ?_⟩
            rw [Metric.mem_ball, Real.dist_eq, abs_lt]
            exact ⟨by linarith [le_max_right (0 : ℝ) (s - δ), hy.1],
              by linarith [min_le_right T (s + δ), hy.2]⟩
          have hlt : max 0 (s - δ) < min T (s + δ) :=
            max_lt (lt_min hT (by linarith [hs.1])) (lt_min (by linarith [hs.2]) (by linarith))
          intro hzero
          have h0 := measure_mono_null hsub hzero
          rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero, sub_nonpos] at h0
          linarith
        have h_in_ae : ∀ᵐ y ∂volume, y ∈ Ioc 0 T → ‖g y‖ ^ 2 = 0 :=
          (ae_restrict_iff' measurableSet_Ioc).mp h_ae_zero
        have h_ae_compl : ∀ᵐ y ∂volume, ¬(y ∈ Ioc 0 T ∩ Metric.ball s δ) := by
          filter_upwards [h_in_ae] with y hy hmem
          exact hδ_ball hmem.2 (hy hmem.1)
        have hnull : volume (Ioc 0 T ∩ Metric.ball s δ) = 0 := by
          have hset : {a | ¬¬(a ∈ Ioc 0 T ∩ Metric.ball s δ)} = Ioc 0 T ∩ Metric.ball s δ := by
            ext x; exact not_not
          rw [← hset]
          exact ae_iff.mp h_ae_compl
        exact hpos_meas hnull
      rcases eq_or_lt_of_le hτ.1 with rfl | hpos_τ
      · have ht : Tendsto (fun s ↦ ‖g s‖ ^ 2) (𝓝[Ioo 0 T] 0) (𝓝 (‖g 0‖ ^ 2)) :=
          (hcont_sq.tendsto 0).mono_left nhdsWithin_le_nhds
        have h0' : Tendsto (fun s ↦ ‖g s‖ ^ 2) (𝓝[Ioo 0 T] 0) (𝓝 0) :=
          tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun y hy ↦
            (h_eq_on (Ioo_subset_Ioc_self hy)).symm)
        have : NeBot (𝓝[Ioo 0 T] 0) := by
          rw [neBot_iff, ne_eq, ← empty_mem_iff_bot, mem_nhdsWithin_iff_exists_mem_nhds_inter]
          rintro ⟨U, hU, hsub⟩
          obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp isOpen_interior 0
            (mem_interior_iff_mem_nhds.mpr hU)
          have hmem : min (T / 2) (r / 2) ∈ U ∩ Ioo 0 T := by
            refine ⟨interior_subset (hr_ball ?_),
              lt_min (half_pos hT) (half_pos hr_pos),
              lt_of_le_of_lt (min_le_left _ _) (half_lt_self hT)⟩
            rw [Metric.mem_ball, Real.dist_eq, sub_zero,
              abs_of_pos (lt_min (half_pos hT) (half_pos hr_pos))]
            exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr_pos)
          exact hsub hmem
        exact tendsto_nhds_unique ht h0'
      · exact h_eq_on ⟨hpos_τ, hτ.2⟩
    exact sq_eq_zero_iff.mp hsq0
  have h_int_zero : (∫ τ in (0 : ℝ)..T, ‖g τ‖) = 0 := by
    rw [intervalIntegral.integral_of_le hT.le]
    exact setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ h_all_zero τ (Ioc_subset_Icc_self hτ)
  linarith

/-- If `interior (attainableSet A B T)` is nonempty for `0 < T` and `a < b`, then `0` lies in the
interior of `attainableSetInterval A B a b`. -/
theorem zero_mem_interior_attainableSetInterval
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} {a b T : ℝ}
    (hT : 0 < T) (hne : (interior (attainableSet A B T)).Nonempty) (hab : a < b) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (attainableSetInterval A B a b) := by
  have hctrl := isControllable_of_nonempty_interior_attainableSet hT hne
  let eA : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) :=
    { toFun := matCLM (exp ((-a) • A))
      invFun := matCLM (exp (a • A))
      left_inv := fun x ↦ by
        have hcomm : Commute (a • A) ((-a) • A) :=
          ((Commute.refl A).smul_left a).smul_right (-a)
        rw [← matCLM_mul, ← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul,
          add_neg_cancel, zero_smul, exp_zero, matCLM_one, ContinuousLinearMap.id_apply]
      right_inv := fun x ↦ by
        have hcomm : Commute ((-a) • A) (a • A) :=
          ((Commute.refl A).smul_left (-a)).smul_right a
        rw [← matCLM_mul, ← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul,
          neg_add_cancel, zero_smul, exp_zero, matCLM_one, ContinuousLinearMap.id_apply]
      continuous_toFun := (matCLM (exp ((-a) • A))).continuous
      continuous_invFun := (matCLM (exp (a • A))).continuous }
  rw [attainableSetInterval_eq_image A B hab.le]
  change (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (eA '' attainableSet A B (b - a))
  rw [← eA.image_interior]
  refine ⟨0, zero_mem_interior_attainableSet hctrl (sub_pos.mpr hab), ?_⟩
  simp [eA]

/-- Strict radial contraction of a point in a convex set containing `0` in its interior lies in
the interior of the set. -/
theorem smul_mem_interior_of_zero_mem_interior
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS_conv : Convex ℝ S)
    (h0_int : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior S)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ S) {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) :
    ν • z ∈ interior S := by
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp isOpen_interior 0 h0_int
  have h1ν : 0 < 1 - ν := sub_pos.mpr hν1
  refine mem_interior.mpr ⟨Metric.ball (ν • z) ((1 - ν) * r), ?_, Metric.isOpen_ball,
    Metric.mem_ball_self (mul_pos h1ν hr_pos)⟩
  intro w hw
  rw [Metric.mem_ball, dist_eq_norm] at hw
  let y : EuclideanSpace ℝ (Fin n) := (1 - ν)⁻¹ • (w - ν • z)
  have hy_mem : y ∈ S := by
    refine interior_subset (hr_ball ?_)
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h1ν.le)]
    calc (1 - ν)⁻¹ * ‖w - ν • z‖ < (1 - ν)⁻¹ * ((1 - ν) * r) :=
          mul_lt_mul_of_pos_left hw (inv_pos.mpr h1ν)
      _ = r := inv_mul_cancel_left₀ h1ν.ne' r
  have hw_eq : w = (1 - ν) • y + ν • z := by
    dsimp only [y]
    rw [smul_smul, mul_inv_cancel₀ h1ν.ne', one_smul, sub_add_cancel]
  rw [hw_eq]
  exact hS_conv hy_mem hz h1ν.le hν0.le (sub_add_cancel 1 ν)

end IntervalAttainableSets

/-! ### Simplex Perturbation and Continuity of Control Integrals -/

section SimplexPerturbation

variable {n m : ℕ}

private theorem exists_isAdmissibleControl_extension {M a b : ℝ} (hab : a ≤ b)
    {u : ℝ → EuclideanSpace ℝ (Fin m)} (hu : IsAdmissibleOn a b u) :
    ∃ uExt : ℝ → EuclideanSpace ℝ (Fin m),
      IsAdmissibleControl M uExt ∧
      (∀ a' b', 0 ≤ a' → a' ≤ b' → b' ≤ M → IsAdmissibleOn a' b' uExt) ∧
      ∀ (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ),
        (∫ t in a..b, matCLM (exp ((-t) • A) * B) (uExt t)) =
          ∫ t in a..b, matCLM (exp ((-t) • A) * B) (u t) := by
  classical
  let uExt : ℝ → EuclideanSpace ℝ (Fin m) := (Icc a b).indicator u
  have huExt_meas : AEStronglyMeasurable uExt (volume.restrict (Icc 0 M)) := by
    rw [aestronglyMeasurable_indicator_iff measurableSet_Icc,
      Measure.restrict_restrict measurableSet_Icc]
    refine hu.1.mono_measure (Measure.restrict_mono ?_ le_rfl)
    intro t ht; exact ht.1
  have huExt_bdd : ∀ t : ℝ, ‖uExt t‖ ≤ 1 := by
    intro t
    by_cases ht : t ∈ Icc a b
    · simp only [uExt, Set.indicator_of_mem ht]
      exact hu.2 t ht
    · simp only [uExt, Set.indicator_of_notMem ht, norm_zero, zero_le_one]
  refine ⟨uExt, ⟨huExt_meas, fun t _ ↦ huExt_bdd t⟩, ?_, ?_⟩
  · intro a' b' ha' hab' hb'M
    refine ⟨huExt_meas.mono_measure
      (Measure.restrict_mono (Icc_subset_Icc ha' hb'M) le_rfl), fun t _ ↦ huExt_bdd t⟩
  · intro A B
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have hmem : t ∈ Icc a b := Ioc_subset_Icc_self ht
    simp [uExt, hmem]

/-- Joint continuity of `(a, b, A, B) ↦ ∫_a^b exp(-t A) B u(t) dt` on `[0, M]^2 × ℝ^{n×n} × ℝ^{n×m}`
for a fixed admissible control `u` on `[0, M]`. -/
theorem continuousOn_integral_exp_mul {M : ℝ} (hM : 0 ≤ M)
    {u : ℝ → EuclideanSpace ℝ (Fin m)} (hu : IsAdmissibleControl M u) :
    ContinuousOn
      (fun q : ℝ × ℝ × Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ ↦
        ∫ t in q.1..q.2.1, matCLM (exp ((-t) • q.2.2.1) * q.2.2.2) (u t))
      (Icc 0 M ×ˢ Icc 0 M ×ˢ univ ×ˢ univ) := by
  rw [Metric.continuousOn_iff]
  rintro ⟨a, b, A, B⟩ ⟨ha, hb, _, _⟩ ε hε
  dsimp only at ha hb
  let K : (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ) → ℝ →
      (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    fun AB t ↦ matCLM (exp ((-t) • AB.1) * AB.2)
  have hK_cont : Continuous fun p : (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ) × ℝ ↦
      K p.1 p.2 :=
    continuous_exp_neg_smul_mul_joint
  obtain ⟨C₀, hC₀⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := M)).image
    (continuous_norm.comp (hK_cont.comp (continuous_const.prodMk continuous_id)))).bddAbove
  set C : ℝ := max C₀ 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right C₀ 1)
  have hK_bdd : ∀ t ∈ Icc 0 M, ‖K (A, B) t‖ ≤ C := fun t ht ↦
    (hC₀ ⟨t, ht, rfl⟩).trans (le_max_left C₀ 1)
  have h_unif : UniformContinuousOn
      (fun p : (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ) × ℝ ↦ K p.1 p.2)
      (Metric.closedBall (A, B) 1 ×ˢ Icc 0 M) :=
    ((ProperSpace.isCompact_closedBall (A, B) 1).prod
      isCompact_Icc).uniformContinuousOn_of_continuous hK_cont.continuousOn
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp h_unif
    (ε / (3 * (M + 1))) (div_pos hε (by positivity))
  set δ : ℝ := min 1 (min δ₁ (ε / (3 * C)))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (lt_min hδ₁_pos (div_pos hε (by positivity)))
  refine ⟨δ, hδ_pos, ?_⟩
  rintro ⟨a', b', A', B'⟩ ⟨ha', hb', _, _⟩ hdist
  dsimp only at ha' hb'
  rw [Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff] at hdist
  obtain ⟨hda, hdb, hdA, hdB⟩ := hdist
  have hdAB : dist (A', B') (A, B) < min 1 δ₁ := by
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨lt_min (hdA.trans_le (min_le_left _ _))
        (hdA.trans_le ((min_le_right _ _).trans (min_le_left _ _))),
      lt_min (hdB.trans_le (min_le_left _ _))
        (hdB.trans_le ((min_le_right _ _).trans (min_le_left _ _)))⟩
  have hint_AB : IntervalIntegrable (fun t ↦ K (A, B) t (u t)) volume 0 M :=
    intervalIntegrable_exp_mul_control (A := A) (B := B) hM hu
  have hint_A'B' : IntervalIntegrable (fun t ↦ K (A', B') t (u t)) volume 0 M :=
    intervalIntegrable_exp_mul_control (A := A') (B := B') hM hu
  have huIcc_sub : ∀ p q : ℝ, p ∈ Icc 0 M → q ∈ Icc 0 M → uIcc p q ⊆ Icc 0 M := by
    intro p q hp hq
    rw [← uIcc_of_le hM]
    exact uIcc_subset_uIcc (by rwa [uIcc_of_le hM]) (by rwa [uIcc_of_le hM])
  have h_part1 : ‖(∫ t in a'..b', K (A', B') t (u t)) - (∫ t in a'..b', K (A, B) t (u t))‖ ≤
      ε / 3 := by
    rw [← intervalIntegral.integral_sub
      (hint_A'B'.mono_set (by rw [uIcc_of_le hM]; exact huIcc_sub a' b' ha' hb'))
      (hint_AB.mono_set (by rw [uIcc_of_le hM]; exact huIcc_sub a' b' ha' hb'))]
    have hbound : ∀ t ∈ uIoc a' b',
        ‖K (A', B') t (u t) - K (A, B) t (u t)‖ ≤ ε / (3 * (M + 1)) := by
      intro t ht
      have htM : t ∈ Icc 0 M := huIcc_sub a' b' ha' hb' (uIoc_subset_uIcc ht)
      have hdist_p : dist ((A', B'), t) ((A, B), t) < δ₁ := by
        rw [Prod.dist_eq, max_lt_iff]
        exact ⟨lt_of_lt_of_le hdAB (min_le_right _ _), by simp [hδ₁_pos]⟩
      have hmem1 : ((A', B'), t) ∈ Metric.closedBall (A, B) 1 ×ˢ Icc 0 M :=
        ⟨Metric.mem_closedBall.mpr (le_of_lt (lt_of_lt_of_le hdAB (min_le_left _ _))), htM⟩
      have hmem2 : ((A, B), t) ∈ Metric.closedBall (A, B) 1 ×ˢ Icc 0 M :=
        ⟨Metric.mem_closedBall_self zero_le_one, htM⟩
      have hK_diff : ‖K (A', B') t - K (A, B) t‖ < ε / (3 * (M + 1)) := by
        simpa [dist_eq_norm] using hδ₁ _ hmem1 _ hmem2 hdist_p
      calc ‖K (A', B') t (u t) - K (A, B) t (u t)‖
          = ‖(K (A', B') t - K (A, B) t) (u t)‖ := rfl
        _ ≤ ‖K (A', B') t - K (A, B) t‖ * ‖u t‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (ε / (3 * (M + 1))) * 1 := by gcongr; exact hu.2 t htM
        _ = ε / (3 * (M + 1)) := mul_one _
    calc ‖∫ t in a'..b', (K (A', B') t (u t) - K (A, B) t (u t))‖
        ≤ (ε / (3 * (M + 1))) * |b' - a'| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hbound
      _ ≤ (ε / (3 * (M + 1))) * (M + 1) := by
          gcongr
          rw [abs_le]
          rw [mem_Icc] at ha' hb'
          have h01 : (0 : ℝ) < 1 := zero_lt_one
          exact ⟨by linarith, by linarith⟩
      _ = ε / 3 := by field_simp
  have h_seg_bound : ∀ p q : ℝ, p ∈ Icc 0 M → q ∈ Icc 0 M →
      ‖∫ t in p..q, K (A, B) t (u t)‖ ≤ C * |q - p| := by
    intro p q hp hq
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
    have htM : t ∈ Icc 0 M := huIcc_sub p q hp hq (uIoc_subset_uIcc ht)
    calc ‖K (A, B) t (u t)‖ ≤ ‖K (A, B) t‖ * ‖u t‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ C * 1 := by
          gcongr
          · exact hK_bdd t htM
          · exact hu.2 t htM
      _ = C := mul_one _
  have h_part2 : ‖(∫ t in a'..b', K (A, B) t (u t)) - (∫ t in a..b, K (A, B) t (u t))‖ <
      2 * (ε / 3) := by
    have hsplit :
        (∫ t in a'..b', K (A, B) t (u t)) - (∫ t in a..b, K (A, B) t (u t)) =
          (∫ t in b..b', K (A, B) t (u t)) - (∫ t in a..a', K (A, B) t (u t)) := by
      have hi1 : IntervalIntegrable (fun t ↦ K (A, B) t (u t)) volume a' a :=
        hint_AB.mono_set (by rw [uIcc_of_le hM]; exact huIcc_sub a' a ha' ha)
      have hi2 : IntervalIntegrable (fun t ↦ K (A, B) t (u t)) volume a b' :=
        hint_AB.mono_set (by rw [uIcc_of_le hM]; exact huIcc_sub a b' ha hb')
      have hi3 : IntervalIntegrable (fun t ↦ K (A, B) t (u t)) volume a b :=
        hint_AB.mono_set (by rw [uIcc_of_le hM]; exact huIcc_sub a b ha hb)
      have hi4 : IntervalIntegrable (fun t ↦ K (A, B) t (u t)) volume b b' :=
        hint_AB.mono_set (by rw [uIcc_of_le hM]; exact huIcc_sub b b' hb hb')
      have h1 : (∫ t in a'..b', K (A, B) t (u t)) =
          (∫ t in a'..a, K (A, B) t (u t)) + (∫ t in a..b', K (A, B) t (u t)) :=
        (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
      have h2 : (∫ t in a..b', K (A, B) t (u t)) =
          (∫ t in a..b, K (A, B) t (u t)) + (∫ t in b..b', K (A, B) t (u t)) :=
        (intervalIntegral.integral_add_adjacent_intervals hi3 hi4).symm
      rw [h1, h2, intervalIntegral.integral_symm a a']
      abel
    rw [hsplit]
    have hb_lt : ‖∫ t in b..b', K (A, B) t (u t)‖ < ε / 3 := by
      calc ‖∫ t in b..b', K (A, B) t (u t)‖ ≤ C * |b' - b| := h_seg_bound b b' hb hb'
        _ < C * (ε / (3 * C)) := by
            gcongr
            rw [← Real.dist_eq]
            exact hdb.trans_le ((min_le_right _ _).trans (min_le_right _ _))
        _ = ε / 3 := by field_simp
    have ha_lt : ‖∫ t in a..a', K (A, B) t (u t)‖ < ε / 3 := by
      calc ‖∫ t in a..a', K (A, B) t (u t)‖ ≤ C * |a' - a| := h_seg_bound a a' ha ha'
        _ < C * (ε / (3 * C)) := by
            gcongr
            rw [← Real.dist_eq]
            exact hda.trans_le ((min_le_right _ _).trans (min_le_right _ _))
        _ = ε / 3 := by field_simp
    calc ‖(∫ t in b..b', K (A, B) t (u t)) - (∫ t in a..a', K (A, B) t (u t))‖
        ≤ ‖∫ t in b..b', K (A, B) t (u t)‖ + ‖∫ t in a..a', K (A, B) t (u t)‖ := norm_sub_le _ _
      _ < ε / 3 + ε / 3 := add_lt_add hb_lt ha_lt
      _ = 2 * (ε / 3) := by ring
  rw [dist_eq_norm]
  calc ‖(∫ t in a'..b', K (A', B') t (u t)) - (∫ t in a..b, K (A, B) t (u t))‖
      ≤ ‖(∫ t in a'..b', K (A', B') t (u t)) - (∫ t in a'..b', K (A, B) t (u t))‖ +
          ‖(∫ t in a'..b', K (A, B) t (u t)) - (∫ t in a..b, K (A, B) t (u t))‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < ε / 3 + 2 * (ε / 3) := add_lt_add_of_le_of_lt h_part1 h_part2
    _ = ε := by ring

private noncomputable def baryMatrix (w : Fin (n + 1) → EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦ Fin.lastCases 1 (fun k ↦ (w j).ofLp k) i

private noncomputable def baryRhs (z : EuclideanSpace ℝ (Fin n)) : Fin (n + 1) → ℝ :=
  Fin.lastCases 1 (fun k ↦ z.ofLp k)

private theorem mulVec_baryMatrix_iff (w : Fin (n + 1) → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n)) (α : Fin (n + 1) → ℝ) :
    baryMatrix w *ᵥ α = baryRhs z ↔
      (∑ j : Fin (n + 1), α j • w j = z) ∧ (∑ j : Fin (n + 1), α j = 1) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · ext k
      have hk := congrFun h k.castSucc
      simp only [baryMatrix, baryRhs, Matrix.mulVec, dotProduct, Matrix.of_apply,
        Fin.lastCases_castSucc] at hk
      rw [WithLp.ofLp_sum]
      simp only [Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      simpa [mul_comm] using hk
    · have hlast := congrFun h (Fin.last n)
      simp only [baryMatrix, baryRhs, Matrix.mulVec, dotProduct, Matrix.of_apply,
        Fin.lastCases_last, one_mul] at hlast
      exact hlast
  · rintro ⟨hsum, h1⟩
    ext i
    induction i using Fin.lastCases with
    | last =>
      simp only [baryMatrix, baryRhs, Matrix.mulVec, dotProduct, Matrix.of_apply,
        Fin.lastCases_last, one_mul]
      exact h1
    | cast k =>
      have hk := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp k) hsum
      simp only [baryMatrix, baryRhs, Matrix.mulVec, dotProduct, Matrix.of_apply,
        Fin.lastCases_castSucc]
      rw [WithLp.ofLp_sum] at hk
      simp only [Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at hk
      simpa [mul_comm] using hk

private theorem isUnit_baryMatrix_simplex (hn : 0 < n) (z₀ : EuclideanSpace ℝ (Fin n))
    {r : ℝ} (hr : 0 < r) :
    let y : Fin (n + 1) → EuclideanSpace ℝ (Fin n) :=
      Fin.lastCases
        (z₀ - (r / (2 * (n : ℝ))) • ∑ k : Fin n, EuclideanSpace.single k 1)
        (fun i ↦ z₀ + (r / 2) • EuclideanSpace.single i 1)
    IsUnit (baryMatrix y) := by
  intro y
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let invCol : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ := fun v ↦
    let c : ℝ := v (Fin.last n)
    let S : ℝ := ∑ k : Fin n, (v k.castSucc - c * z₀.ofLp k)
    Fin.lastCases
      (c / 2 - S / r)
      (fun i ↦ c / (2 * (n : ℝ)) - S / (r * (n : ℝ)) + (2 / r) * (v i.castSucc - c * z₀.ofLp i))
  have hmul_invCol : ∀ v : Fin (n + 1) → ℝ, baryMatrix y *ᵥ invCol v = v := by
    intro v
    set c : ℝ := v (Fin.last n)
    set S : ℝ := ∑ k : Fin n, (v k.castSucc - c * z₀.ofLp k)
    let α : Fin (n + 1) → ℝ := invCol v
    ext i
    have hα_sum : ∑ j : Fin (n + 1), α j = c := by
      rw [Fin.sum_univ_castSucc]
      simp only [α, invCol, Fin.lastCases_castSucc, Fin.lastCases_last]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul, ← Finset.mul_sum]
      change (n : ℝ) * (c / (2 * (n : ℝ))) - (n : ℝ) * (S / (r * (n : ℝ))) +
        (2 / r) * S + (c / 2 - S / r) = c
      field_simp
      ring
    induction i using Fin.lastCases with
    | last =>
      change ∑ j : Fin (n + 1), baryMatrix y (Fin.last n) j * α j = c
      simp only [baryMatrix, Matrix.of_apply, Fin.lastCases_last, one_mul]
      exact hα_sum
    | cast k =>
      change ∑ j : Fin (n + 1), baryMatrix y k.castSucc j * α j = v k.castSucc
      rw [Fin.sum_univ_castSucc]
      simp only [baryMatrix, Matrix.of_apply, Fin.lastCases_castSucc, y, Fin.lastCases_last]
      have hsingle_sum : (∑ m : Fin n, (EuclideanSpace.single m (1 : ℝ))).ofLp k = 1 := by
        rw [WithLp.ofLp_sum, Finset.sum_apply]
        change ∑ m : Fin n, Pi.single m (1 : ℝ) k = 1
        simp [Pi.single_apply]
      have hlast_coord :
          (z₀ - (r / (2 * (n : ℝ))) • ∑ m : Fin n, EuclideanSpace.single m (1 : ℝ)).ofLp k =
            z₀.ofLp k - r / (2 * (n : ℝ)) := by
        simp [hsingle_sum]
      have hcast_coord : ∀ j : Fin n,
          (z₀ + (r / 2) • EuclideanSpace.single j (1 : ℝ)).ofLp k =
            z₀.ofLp k + (if k = j then r / 2 else 0) := by
        intro j
        have hsingle : (EuclideanSpace.single j (1 : ℝ)).ofLp k = (if k = j then 1 else 0) := by
          change (Pi.single j (1 : ℝ) : Fin n → ℝ) k = _
          simp [Pi.single_apply]
        simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          hsingle, mul_ite, mul_one, mul_zero]
      simp_rw [hlast_coord, hcast_coord]
      have hsplit1 :
          (∑ j : Fin n, (z₀.ofLp k + (if k = j then r / 2 else 0)) * α j.castSucc) =
            z₀.ofLp k * (∑ j : Fin n, α j.castSucc) + (r / 2) * α k.castSucc := by
        simp_rw [add_mul, ite_mul, zero_mul]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq Finset.univ k]
        simp
      have hsum_cast : ∑ j : Fin n, α j.castSucc = c - α (Fin.last n) := by
        have := hα_sum
        rw [Fin.sum_univ_castSucc] at this
        linarith
      rw [hsplit1, hsum_cast]
      have h_alg :
          z₀.ofLp k * (c - α (Fin.last n)) + (r / 2) * α k.castSucc +
            (z₀.ofLp k - r / (2 * (n : ℝ))) * α (Fin.last n) =
          c * z₀.ofLp k + (r / 2) * α k.castSucc - (r / (2 * (n : ℝ))) * α (Fin.last n) := by
        ring
      rw [h_alg]
      simp only [α, invCol, Fin.lastCases_castSucc, Fin.lastCases_last]
      field_simp
      ring
  classical
  let R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of fun j q ↦ invCol (Pi.single q 1) j
  have hmulR : baryMatrix y * R = 1 := by
    ext p q
    have hcol := congrFun (hmul_invCol (Pi.single q 1)) p
    simpa [R, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply, Pi.single_apply,
      eq_comm] using hcol
  exact ⟨⟨baryMatrix y, R, hmulR, mul_eq_one_comm.mp hmulR⟩, rfl⟩

/-- **Simplex perturbation lemma**: if `0 < n`, `0 ≤ a < b`, and
`z₀ ∈ interior (attainableSetInterval A B a b)`, then there exist open neighborhoods of
`(b, z₀, A, B)` on which `a < b'` and `z' ∈ interior (attainableSetInterval A' B' a b')`. -/
theorem eventually_mem_interior_attainableSetInterval (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    {z₀ : EuclideanSpace ℝ (Fin n)} (hz₀ : z₀ ∈ interior (attainableSetInterval A B a b)) :
    ∃ (Ub : Set ℝ) (Uz : Set (EuclideanSpace ℝ (Fin n)))
      (UA : Set (Matrix (Fin n) (Fin n) ℝ)) (UB : Set (Matrix (Fin n) (Fin m) ℝ)),
      IsOpen Ub ∧ b ∈ Ub ∧ IsOpen Uz ∧ z₀ ∈ Uz ∧
      IsOpen UA ∧ A ∈ UA ∧ IsOpen UB ∧ B ∈ UB ∧
      ∀ b' ∈ Ub, ∀ z' ∈ Uz, ∀ A' ∈ UA, ∀ B' ∈ UB,
        a < b' ∧ z' ∈ interior (attainableSetInterval A' B' a b') := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp isOpen_interior z₀ hz₀
  let y : Fin (n + 1) → EuclideanSpace ℝ (Fin n) :=
    Fin.lastCases
      (z₀ - (r / (2 * (n : ℝ))) • ∑ k : Fin n, EuclideanSpace.single k 1)
      (fun i ↦ z₀ + (r / 2) • EuclideanSpace.single i 1)
  have hy_mem : ∀ j : Fin (n + 1), y j ∈ attainableSetInterval A B a b := by
    intro j
    refine interior_subset (hr_ball ?_)
    rw [Metric.mem_ball, dist_eq_norm]
    induction j using Fin.lastCases with
    | last =>
      simp only [y, Fin.lastCases_last, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg (by positivity : 0 ≤ r / (2 * (n : ℝ)))]
      have hsum_norm : ‖∑ k : Fin n, EuclideanSpace.single k (1 : ℝ)‖ ≤ (n : ℝ) := by
        calc ‖∑ k : Fin n, EuclideanSpace.single k (1 : ℝ)‖
            ≤ ∑ k : Fin n, ‖EuclideanSpace.single k (1 : ℝ)‖ := norm_sum_le _ _
          _ = ∑ _k : Fin n, (1 : ℝ) := by simp [PiLp.norm_single]
          _ = (n : ℝ) := by simp
      calc (r / (2 * (n : ℝ))) * ‖∑ k : Fin n, EuclideanSpace.single k (1 : ℝ)‖
          ≤ (r / (2 * (n : ℝ))) * (n : ℝ) := mul_le_mul_of_nonneg_left hsum_norm (by positivity)
        _ = r / 2 := by field_simp
        _ < r := half_lt_self hr_pos
    | cast i =>
      simp only [y, Fin.lastCases_castSucc, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity : 0 ≤ r / 2), PiLp.norm_single, norm_one, mul_one]
      exact half_lt_self hr_pos
  choose u_raw hu_raw hy_eq using hy_mem
  set M : ℝ := b + 1
  have hM : 0 ≤ M := by linarith
  have hbM : b ≤ M := by linarith
  choose uExt huExt_adm huExt_on huExt_eq using
    fun j ↦ exists_isAdmissibleControl_extension (n := n) (M := M) hab.le (hu_raw j)
  have hM_unit : IsUnit (baryMatrix y) := isUnit_baryMatrix_simplex hn z₀ hr_pos
  have hbary_cont : Continuous (baryMatrix (n := n)) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    induction i using Fin.lastCases with
    | last => simp only [baryMatrix, Matrix.of_apply, Fin.lastCases_last]; exact continuous_const
    | cast k =>
      simp only [baryMatrix, Matrix.of_apply, Fin.lastCases_castSucc]
      exact ((continuous_apply k).comp (EuclideanSpace.equiv (Fin n) ℝ).continuous).comp
        (continuous_apply j)
  have hRhs_cont : Continuous (baryRhs (n := n)) := by
    refine continuous_pi fun i ↦ ?_
    induction i using Fin.lastCases with
    | last => simp only [baryRhs, Fin.lastCases_last]; exact continuous_const
    | cast k =>
      simp only [baryRhs, Fin.lastCases_castSucc]
      exact (continuous_apply k).comp (EuclideanSpace.equiv (Fin n) ℝ).continuous
  let αMap : (Fin (n + 1) → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) →
      Fin (n + 1) → ℝ :=
    fun wz ↦ Ring.inverse (baryMatrix wz.1) *ᵥ baryRhs wz.2
  have hα_contAt : ContinuousAt αMap (y, z₀) := by
    have hinv_contAt : ContinuousAt (fun w ↦ Ring.inverse (baryMatrix w)) y :=
      ContinuousAt.comp (g := Ring.inverse) (f := baryMatrix)
        (NormedRing.inverse_continuousAt hM_unit.unit) hbary_cont.continuousAt
    refine continuousAt_pi.mpr fun j ↦ ?_
    change ContinuousAt (fun wz : (Fin (n + 1) → EuclideanSpace ℝ (Fin n)) ×
      EuclideanSpace ℝ (Fin n) ↦
        ∑ k : Fin (n + 1), Ring.inverse (baryMatrix wz.1) j k * baryRhs wz.2 k) (y, z₀)
    have hsum_tend : ∀ s : Finset (Fin (n + 1)),
        ContinuousAt (fun wz : (Fin (n + 1) → EuclideanSpace ℝ (Fin n)) ×
          EuclideanSpace ℝ (Fin n) ↦
            ∑ k ∈ s, Ring.inverse (baryMatrix wz.1) j k * baryRhs wz.2 k) (y, z₀) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact continuousAt_const
      | @insert a s' ha ih =>
        simp_rw [Finset.sum_insert ha]
        have hentry : Continuous (fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ ↦ M j a) :=
          (continuous_apply a).comp (continuous_apply j)
        have hinv1 : ContinuousAt (fun wz : (Fin (n + 1) → EuclideanSpace ℝ (Fin n)) ×
            EuclideanSpace ℝ (Fin n) ↦ Ring.inverse (baryMatrix wz.1)) (y, z₀) :=
          ContinuousAt.comp (g := Ring.inverse ∘ baryMatrix) (f := Prod.fst)
            hinv_contAt continuous_fst.continuousAt
        have h1 : ContinuousAt (fun wz : (Fin (n + 1) → EuclideanSpace ℝ (Fin n)) ×
            EuclideanSpace ℝ (Fin n) ↦ Ring.inverse (baryMatrix wz.1) j a) (y, z₀) :=
          hentry.continuousAt.comp hinv1
        have h2 : ContinuousAt (fun wz : (Fin (n + 1) → EuclideanSpace ℝ (Fin n)) ×
            EuclideanSpace ℝ (Fin n) ↦ baryRhs wz.2 a) (y, z₀) :=
          (continuous_apply a).continuousAt.comp (hRhs_cont.comp continuous_snd).continuousAt
        exact (h1.mul h2).add ih
    exact hsum_tend Finset.univ
  have hα_pos_at : ∀ j : Fin (n + 1), 0 < αMap (y, z₀) j := by
    have hmul : baryMatrix y *ᵥ αMap (y, z₀) = baryRhs z₀ := by
      dsimp only [αMap]
      rw [Matrix.mulVec_mulVec, Ring.mul_inverse_cancel _ hM_unit, Matrix.one_mulVec]
    have h_ref : baryMatrix y *ᵥ
        Fin.lastCases ((1 : ℝ) / 2) (fun _ : Fin n ↦ (1 : ℝ) / (2 * (n : ℝ))) = baryRhs z₀ := by
      rw [mulVec_baryMatrix_iff]
      refine ⟨?_, ?_⟩
      · rw [Fin.sum_univ_castSucc]
        simp only [y, Fin.lastCases_castSucc, Fin.lastCases_last, smul_add, smul_sub,
          Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_smul]
        have hc1 : (n : ℝ) * (1 / (2 * (n : ℝ))) + 1 / 2 = 1 := by field_simp; ring
        have hc2 : (1 / (2 * (n : ℝ))) * (r / 2) = (1 / 2) * (r / (2 * (n : ℝ))) := by ring
        rw [← Finset.smul_sum, hc2, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
        have h_cancel : ∀ (a b c : ℝ) (z w : EuclideanSpace ℝ (Fin n)),
            a • z + b • w + (c • z - b • w) = (a + c) • z := fun a b c z w ↦ by module
        refine (h_cancel _ _ _ _ _).trans ?_
        rw [hc1, one_smul]
      · rw [Fin.sum_univ_castSucc]
        simp only [Fin.lastCases_castSucc, Fin.lastCases_last, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
        ring
    have h_eq_ref : αMap (y, z₀) =
        Fin.lastCases ((1 : ℝ) / 2) (fun _ : Fin n ↦ (1 : ℝ) / (2 * (n : ℝ))) := by
      have h1 : Ring.inverse (baryMatrix y) *ᵥ (baryMatrix y *ᵥ αMap (y, z₀)) =
          Ring.inverse (baryMatrix y) *ᵥ
            (baryMatrix y *ᵥ
              Fin.lastCases ((1 : ℝ) / 2) (fun _ : Fin n ↦ (1 : ℝ) / (2 * (n : ℝ)))) :=
        congrArg (Ring.inverse (baryMatrix y) *ᵥ ·) (hmul.trans h_ref.symm)
      simpa [Matrix.mulVec_mulVec, Ring.inverse_mul_cancel _ hM_unit] using h1
    intro j
    rw [h_eq_ref]
    induction j using Fin.lastCases with
    | last => simp only [Fin.lastCases_last]; norm_num
    | cast i =>
      simp only [Fin.lastCases_castSucc]
      exact div_pos zero_lt_one (mul_pos two_pos hn_pos)
  let W_unit : Set (Fin (n + 1) → EuclideanSpace ℝ (Fin n)) := {w | IsUnit (baryMatrix w)}
  have hW_unit_open : IsOpen W_unit := Units.isOpen.preimage hbary_cont
  let W_pos : Set ((Fin (n + 1) → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n)) :=
    (W_unit ×ˢ univ) ∩ ⋂ j : Fin (n + 1), {wz | 0 < αMap wz j}
  have hW_pos_nhds : W_pos ∈ 𝓝 (y, z₀) := by
    refine Filter.inter_mem (prod_mem_nhds (hW_unit_open.mem_nhds hM_unit) univ_mem) ?_
    refine Filter.iInter_mem.mpr fun j ↦ ?_
    exact ((continuous_apply j).continuousAt.comp hα_contAt).preimage_mem_nhds
      (Ioi_mem_nhds (hα_pos_at j))
  obtain ⟨Wy, Uz, hWy_open, hy_Wy, hUz_open, hz₀_Uz, hWyUz_sub⟩ :=
    mem_nhds_prod_iff'.mp hW_pos_nhds
  let Ymap : ℝ × Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ →
      Fin (n + 1) → EuclideanSpace ℝ (Fin n) :=
    fun q j ↦ ∫ t in a..q.1, matCLM (exp ((-t) • q.2.1) * q.2.2) (uExt j t)
  have hY_contAt : ContinuousAt Ymap (b, A, B) := by
    refine continuousAt_pi.mpr fun j ↦ ?_
    have hcontOn := continuousOn_integral_exp_mul (n := n) hM (huExt_adm j)
    have hcomp : Continuous fun q : ℝ × Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ ↦
        ((a, q.1, q.2.1, q.2.2) :
          ℝ × ℝ × Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ) :=
      continuous_const.prodMk (continuous_fst.prodMk
        ((continuous_fst.comp continuous_snd).prodMk (continuous_snd.comp continuous_snd)))
    have hnhds : {q : ℝ × Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ |
        q.1 ∈ Ioo a M} ∈ 𝓝 (b, A, B) :=
      continuous_fst.continuousAt.preimage_mem_nhds (Ioo_mem_nhds hab (by linarith))
    refine ContinuousOn.continuousAt (hcontOn.comp hcomp.continuousOn fun q hq ↦ ?_) hnhds
    exact ⟨⟨ha, hab.le.trans hbM⟩, ⟨ha.trans hq.1.le, hq.2.le⟩, trivial, trivial⟩
  have hY_eq : Ymap (b, A, B) = y := by
    ext j
    dsimp only [Ymap]
    rw [huExt_eq j A B, ← hy_eq j]
  have hY_nhds : Ymap ⁻¹' Wy ∈ 𝓝 (b, A, B) :=
    hY_contAt.preimage_mem_nhds (by rw [hY_eq]; exact hWy_open.mem_nhds hy_Wy)
  obtain ⟨Ub₀, VAB, hUb₀_open, hb_Ub₀, hVAB_open, hAB_VAB, hY_sub⟩ :=
    mem_nhds_prod_iff'.mp hY_nhds
  obtain ⟨UA, UB, hUA_open, hA_UA, hUB_open, hB_UB, hUAB_sub⟩ :=
    mem_nhds_prod_iff'.mp (hVAB_open.mem_nhds hAB_VAB)
  let Ub : Set ℝ := Ub₀ ∩ Ioo a M
  refine ⟨Ub, Uz, UA, UB,
    hUb₀_open.inter isOpen_Ioo, ⟨hb_Ub₀, hab, by linarith⟩,
    hUz_open, hz₀_Uz, hUA_open, hA_UA, hUB_open, hB_UB, ?_⟩
  intro b' hb' z' hz' A' hA' B' hB'
  refine ⟨hb'.2.1, mem_interior.mpr ⟨Uz, ?_, hUz_open, hz'⟩⟩
  intro w hw
  have hw_pos : (Ymap (b', A', B'), w) ∈ W_pos :=
    hWyUz_sub ⟨hY_sub ⟨hb'.1, hUAB_sub ⟨hA', hB'⟩⟩, hw⟩
  have h_unit_w : IsUnit (baryMatrix (Ymap (b', A', B'))) := hw_pos.1.1
  have h_mul_w : baryMatrix (Ymap (b', A', B')) *ᵥ αMap (Ymap (b', A', B'), w) = baryRhs w := by
    dsimp only [αMap]
    rw [Matrix.mulVec_mulVec, Ring.mul_inverse_cancel _ h_unit_w, Matrix.one_mulVec]
  obtain ⟨hw_comb, hw_sum1⟩ := (mulVec_baryMatrix_iff _ _ _).mp h_mul_w
  rw [← hw_comb]
  exact (convex_attainableSetInterval A' B' hb'.2.1.le).sum_mem
    (fun j _ ↦ le_of_lt (mem_iInter.mp hw_pos.2 j)) hw_sum1
    (fun j _ ↦ ⟨uExt j, huExt_on j a b' ha hb'.2.1.le hb'.2.2.le, rfl⟩)

end SimplexPerturbation

/-! ### Openness of the Interior Attainable Domain (Theorem 2, Part 1) -/

section InteriorAttainableDomain

/-- The open parameter-state domain
`{(T, x₀, A, B) : 0 < T ∧ x₀ ∈ interior (attainableSet A B T)}`. -/
@[expose] def interiorAttainableDomain (n m : ℕ) :
    Set (ℝ × EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ) :=
  {p | 0 < p.1 ∧ p.2.1 ∈ interior (attainableSet p.2.2.1 p.2.2.2 p.1)}

/-- Definitional unfolding of `interiorAttainableDomain`. -/
theorem interiorAttainableDomain_def (n m : ℕ) :
    interiorAttainableDomain n m =
      {p | 0 < p.1 ∧ p.2.1 ∈ interior (attainableSet p.2.2.1 p.2.2.2 p.1)} :=
  rfl

/-- Membership characterization for `interiorAttainableDomain`. -/
@[simp, grind =]
theorem mem_interiorAttainableDomain_iff {n m : ℕ}
    {p : ℝ × EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ} :
    p ∈ interiorAttainableDomain n m ↔
      0 < p.1 ∧ p.2.1 ∈ interior (attainableSet p.2.2.1 p.2.2.2 p.1) :=
  Iff.rfl

/-- **Theorem 2 (part 1)** (`arXiv:2404.07913`, Section 2): the set
`{(T, x₀, A, B) : 0 < T ∧ x₀ ∈ interior (attainableSet A B T)}` is open in
`ℝ × ℝ^n × ℝ^{n×n} × ℝ^{n×m}`. -/
theorem isOpen_interiorAttainableDomain (n m : ℕ) :
    IsOpen (interiorAttainableDomain n m) := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨T, x₀, A, B⟩ ⟨hT, hx₀⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine Filter.mem_of_superset
      (continuous_fst.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hT)) ?_
    rintro ⟨T', x', A', B'⟩ hT'
    refine ⟨hT', ?_⟩
    have huniv : attainableSet A' B' T' = univ := by
      ext z
      rw [Subsingleton.elim z 0]
      exact iff_of_true (zero_mem_attainableSet A' B' T') (mem_univ 0)
    rw [huniv, interior_univ]
    exact mem_univ x'
  · rw [← attainableSetInterval_zero_eq] at hx₀
    obtain ⟨UT, Ux, UA, UB, hUT, hT_UT, hUx, hx₀_Ux, hUA, hA_UA, hUB, hB_UB, hsub⟩ :=
      eventually_mem_interior_attainableSetInterval hn le_rfl hT hx₀
    refine Filter.mem_of_superset
      (prod_mem_nhds (hUT.mem_nhds hT_UT)
        (prod_mem_nhds (hUx.mem_nhds hx₀_Ux)
          (prod_mem_nhds (hUA.mem_nhds hA_UA) (hUB.mem_nhds hB_UB)))) ?_
    rintro ⟨T', x', A', B'⟩ ⟨h1, h2, h3, h4⟩
    obtain ⟨hT'_pos, hx'_int⟩ := hsub T' h1 x' h2 A' h3 B' h4
    rw [attainableSetInterval_zero_eq] at hx'_int
    exact ⟨hT'_pos, hx'_int⟩

end InteriorAttainableDomain


end Papers.arxiv_2404_07913
