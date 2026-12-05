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
public import PaperLib.Optimization.Control.Controllability.Basic

import PaperLib.Optimization.Control.Controllability.ContinuousGramian
import PaperLib.Optimization.Control.TrajectoryCompactness
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Finite-Horizon Attainable Sets and Existence of $L^1$-Optimal Controls

Compactness, interiority, and existence of optimal controls for the finite-horizon continuous-time
linear $L^1$-optimal stabilization problem
\[
  \dot{x}(t) = A x(t) + B u(t), \qquad \|u(t)\| \le 1, \qquad J_T(u) = \int_0^T \|u(t)\|\,dt.
\]

## Main declarations

- `Papers.«arxiv-2404.07913».isCompact_attainableSet`: compactness of the finite-horizon
  attainable set $\mathcal{A}_T$ for $T \ge 0$.
- `Papers.«arxiv-2404.07913».zero_mem_interior_attainableSet`: Proposition 1 — for a controllable
  pair $(A, B)$ and any $T > 0$, $0 \in \mathrm{int}(\mathcal{A}_T)$.
- `Papers.«arxiv-2404.07913».attainableSet_subset_interior_add`: Corollary 1 — for a controllable
  pair $(A, B)$, $T \ge 0$, and $\varepsilon > 0$,
  $\mathcal{A}_T \subseteq \mathrm{int}(\mathcal{A}_{T + \varepsilon})$.
- `Papers.«arxiv-2404.07913».IsOptimalFinite`,
  `Papers.«arxiv-2404.07913».exists_optimalControl_finite`: Proposition 2 — optimality predicate
  and existence of an admissible control attaining the minimum finite-horizon $L^1$ cost
  $\mu_T(x_0)$ for every $x_0 \in \mathcal{A}_T$.

## Source correspondence

Formalizes Section 2 (`\section{Finite Horizon}`, lines 80–106) of Andrei Agrachev and Bettina
Kazandjian, *Optimal Control for Linear Systems with $L^1$-norm Cost*, `arXiv:2404.07913`.
-/

public section

open Filter MeasureTheory NormedSpace Set
open scoped InnerProductSpace Matrix Topology

namespace Papers.arxiv_2404_07913

/-! ### Weak-$*$ Sequential Compactness of Admissible Controls -/

section WeakCompactness

variable {n m : ℕ}

/-- Each coordinate of a vector in `EuclideanSpace ℝ (Fin m)` has norm bounded by the Euclidean
norm. -/
private theorem norm_ofLp_apply_le (x : EuclideanSpace ℝ (Fin m)) (k : Fin m) :
    ‖x.ofLp k‖ ≤ ‖x‖ := by
  have hsq : ‖x.ofLp k‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖x.ofLp i‖) (Finset.mem_univ k)
  nlinarith [norm_nonneg (x.ofLp k), norm_nonneg x]

/-- Coordinate bound `|(u t).ofLp k| ≤ 1` for an admissible control `u` on `[0, T]` at
`t ∈ [0, T]`. -/
private theorem abs_coord_le_one_of_isAdmissibleControl {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin m)} (hu : IsAdmissibleControl T u) {t : ℝ}
    (ht : t ∈ Icc 0 T) (k : Fin m) :
    |(u t).ofLp k| ≤ 1 := by
  calc |(u t).ofLp k|
      = ‖(u t).ofLp k‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖u t‖ := norm_ofLp_apply_le (u t) k
    _ ≤ 1 := hu.2 t ht

/-- Weak-$*$ sequential compactness of the finite-horizon admissible control set `𝒰_T`: every
sequence of admissible controls on `[0, T]` (`0 ≤ T`) admits a subsequence converging weakly
against all scalar `L¹([0, T])` test functions to an admissible control on `[0, T]`. -/
private theorem exists_subseq_weak_tendsto_admissible {T : ℝ} (hT : 0 ≤ T)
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
  let u' : ℕ → ℝ → (Fin m → ℝ) := fun j t ↦ e (u j t)
  have hu'_meas : ∀ j, AEStronglyMeasurable (u' j) (volume.restrict (Icc 0 T)) := fun j ↦
    e.continuous.comp_aestronglyMeasurable (hu j).1
  have hu'_mem : ∀ j, ∀ᵐ t ∂volume.restrict (Icc 0 T), u' j t ∈ U := fun j ↦
    ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦
      ⟨u j t, by simpa using (hu j).2 t ht, rfl⟩
  obtain ⟨φ, u'_lim, hφ_mono, hu'_lim_meas, hu'_lim_mem, hweak⟩ :=
    Dynamics.exists_subseq_weak_tendsto_mem_convex hT hU_comp hU_conv hu'_meas hu'_mem
  let u_lim : ℝ → EuclideanSpace ℝ (Fin m) :=
    fun t ↦ if u'_lim t ∈ U then e.symm (u'_lim t) else 0
  have hae_eq : u_lim =ᵐ[volume.restrict (Icc 0 T)] fun t ↦ e.symm (u'_lim t) :=
    hu'_lim_mem.mono fun t ht ↦ ite_eq_left_iff.mpr fun hnot ↦ absurd ht hnot
  have hu_lim_meas : AEStronglyMeasurable u_lim (volume.restrict (Icc 0 T)) :=
    (e.symm.continuous.comp_aestronglyMeasurable hu'_lim_meas).congr hae_eq.symm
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
  refine ⟨φ, u_lim, hφ_mono, ⟨hu_lim_meas, hu_lim_bdd⟩, fun k ψ hψ ↦ ?_⟩
  have h_int_eq :
      (∫ t in (0 : ℝ)..T, (u_lim t).ofLp k * ψ t) =
        ∫ t in (0 : ℝ)..T, u'_lim t k * ψ t := by
    rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT,
      setIntegral_congr_set Ioc_ae_eq_Icc, setIntegral_congr_set Ioc_ae_eq_Icc]
    refine integral_congr_ae ?_
    filter_upwards [hae_eq] with t ht
    rw [ht]
    rfl
  rw [h_int_eq]
  exact hweak k ψ hψ

/-- Passage to the limit in the Cauchy input integral `∫_0^T exp(-τ A) B u_r(τ) dτ` under
coordinatewise weak-$*$ convergence on `[0, T]`. -/
private theorem tendsto_integral_exp_mul_of_weak_tendsto
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {T : ℝ} (hT : 0 ≤ T) {u : ℕ → ℝ → EuclideanSpace ℝ (Fin m)}
    {u_lim : ℝ → EuclideanSpace ℝ (Fin m)}
    (hu : ∀ r, IsAdmissibleControl T (u r)) (hu_lim : IsAdmissibleControl T u_lim)
    (hweak : ∀ (k : Fin m) (ψ : ℝ → ℝ), IntegrableOn ψ (Icc 0 T) →
      Tendsto (fun r ↦ ∫ t in (0 : ℝ)..T, (u r t).ofLp k * ψ t) atTop
        (𝓝 (∫ t in (0 : ℝ)..T, (u_lim t).ofLp k * ψ t))) :
    Tendsto
      (fun r ↦ ∫ τ in (0 : ℝ)..T, matCLM (exp ((-τ) • A) * B) (u r τ))
      atTop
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
    calc |(v τ).ofLp k| * ‖ψ k τ‖
        ≤ 1 * max C 0 := by
          gcongr
          · exact abs_coord_le_one_of_isAdmissibleControl hv hτ k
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
      abs_coord_le_one_of_isAdmissibleControl (hu r) hτ k
  have hw_lim_meas : AEStronglyMeasurable (fun τ ↦ (u_lim τ).ofLp k)
      (volume.restrict (Icc 0 T)) :=
    ((continuous_apply k).comp (EuclideanSpace.equiv (Fin m) ℝ).continuous
      ).comp_aestronglyMeasurable hu_lim.1
  have hw_lim_bdd : ∀ᵐ τ ∂volume.restrict (Icc 0 T), |(u_lim τ).ofLp k| ≤ 1 :=
    ae_restrict_of_forall_mem measurableSet_Icc fun τ hτ ↦
      abs_coord_le_one_of_isAdmissibleControl hu_lim hτ k
  exact Dynamics.tendsto_intervalIntegral_smul_of_tendsto_mul hT
    ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT hw_meas hw_bdd hw_lim_meas hw_lim_bdd
    (hweak k) (hψ_cont k).integrableOn_Icc

/-- For `0 ≤ T`, the finite-horizon attainable set `attainableSet A B T` is compact. -/
theorem isCompact_attainableSet (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {T : ℝ} (hT : 0 ≤ T) :
    IsCompact (attainableSet A B T) := by
  refine isCompact_iff_isSeqCompact.mpr fun x hx ↦ ?_
  choose u hu_adm hx_eq using fun j ↦ mem_attainableSet_iff_integral.mp (hx j)
  obtain ⟨φ, u_lim, hφ_mono, hu_lim_adm, hweak⟩ :=
    exists_subseq_weak_tendsto_admissible hT hu_adm
  let x_lim : EuclideanSpace ℝ (Fin n) :=
    ∫ τ in (0 : ℝ)..T, matCLM (exp ((-τ) • A) * B) (u_lim τ)
  refine ⟨x_lim, mem_attainableSet_iff_integral.mpr ⟨u_lim, hu_lim_adm, rfl⟩,
    φ, hφ_mono, ?_⟩
  have hcomp : x ∘ φ =
      fun r ↦ ∫ τ in (0 : ℝ)..T, matCLM (exp ((-τ) • A) * B) (u (φ r) τ) :=
    funext fun r ↦ hx_eq (φ r)
  rw [hcomp]
  exact tendsto_integral_exp_mul_of_weak_tendsto A B hT
    (fun r ↦ hu_adm (φ r)) hu_lim_adm hweak

end WeakCompactness

/-! ### Interiority of the Attainable Set under Kalman Controllability -/

section ControllabilityInterior

variable {n m : ℕ}

/-- Every boundary or exterior point `0 ∉ interior S` of a nonempty convex set `S` in
`EuclideanSpace ℝ (Fin n)` admits a nonzero separating normal `ξ ≠ 0` with `⟪ξ, x⟫ ≤ 0` on `S`. -/
private theorem exists_normal_le_zero_of_not_mem_interior
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS_conv : Convex ℝ S) (h0S : 0 ∈ S)
    (h0_not_int : (0 : EuclideanSpace ℝ (Fin n)) ∉ interior S) :
    ∃ ξ : EuclideanSpace ℝ (Fin n), ξ ≠ 0 ∧ ∀ x ∈ S, inner ℝ ξ x ≤ 0 := by
  by_cases hint : (interior S).Nonempty
  · obtain ⟨f, hf⟩ := geometric_hahn_banach_point_open hS_conv.interior isOpen_interior h0_not_int
    let η : EuclideanSpace ℝ (Fin n) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm f
    have hf_eq : ∀ b : EuclideanSpace ℝ (Fin n), f b = inner ℝ η b := fun b ↦ by
      simp [η]
    have hη_pos : ∀ b ∈ interior S, 0 < inner ℝ η b := fun b hb ↦ by
      have h0b := hf b hb
      rw [hf_eq 0, hf_eq b, inner_zero_right] at h0b
      exact h0b
    obtain ⟨b₀, hb₀⟩ := id hint
    have hη_ne : η ≠ 0 := by
      intro hzero
      have hpos := hη_pos b₀ hb₀
      rw [hzero, inner_zero_left] at hpos
      exact lt_irrefl 0 hpos
    have hclosed : IsClosed {x : EuclideanSpace ℝ (Fin n) | 0 ≤ inner ℝ η x} :=
      isClosed_le continuous_const (continuous_const.inner continuous_id)
    have hsub_cl : closure (interior S) ⊆ {x : EuclideanSpace ℝ (Fin n) | 0 ≤ inner ℝ η x} :=
      hclosed.closure_subset_iff.mpr fun b hb ↦ (hη_pos b hb).le
    rw [hS_conv.closure_interior_eq_closure_of_nonempty_interior hint] at hsub_cl
    refine ⟨-η, neg_ne_zero.mpr hη_ne, fun x hx ↦ ?_⟩
    have hnonneg : 0 ≤ inner ℝ η x := hsub_cl (subset_closure hx)
    rw [inner_neg_left]
    linarith
  · have hspan_ne_top : affineSpan ℝ S ≠ ⊤ := fun htop ↦
      hint (hS_conv.interior_nonempty_iff_affineSpan_eq_top.mpr htop)
    have hvspan_ne_top : vectorSpan ℝ S ≠ ⊤ := by
      intro hvtop
      apply hspan_ne_top
      rw [eq_top_iff]
      intro x _
      have hx_dir : x -ᵥ (0 : EuclideanSpace ℝ (Fin n)) ∈ (affineSpan ℝ S).direction := by
        rw [direction_affineSpan, hvtop]
        trivial
      have hmem := AffineSubspace.vadd_mem_of_mem_direction hx_dir
        (subset_affineSpan ℝ S h0S)
      rwa [vsub_vadd] at hmem
    have hortho_ne_bot : (vectorSpan ℝ S)ᗮ ≠ ⊥ := fun hbot ↦
      hvspan_ne_top (Submodule.orthogonal_eq_bot_iff.mp hbot)
    obtain ⟨ξ, hξ_mem, hξ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hortho_ne_bot
    refine ⟨ξ, hξ_ne, fun x hx ↦ ?_⟩
    have hx_vspan : x -ᵥ (0 : EuclideanSpace ℝ (Fin n)) ∈ vectorSpan ℝ S :=
      vsub_mem_vectorSpan ℝ hx h0S
    rw [vsub_eq_sub, sub_zero] at hx_vspan
    have horth : inner ℝ x ξ = 0 :=
      (Submodule.mem_orthogonal (vectorSpan ℝ S) ξ).mp hξ_mem x hx_vspan
    rw [real_inner_comm]
    exact horth.le

/-- **Proposition 1** (`arXiv:2404.07913`, Section 2): if `(A, B)` is controllable and `T > 0`,
then the origin `0` is an interior point of the attainable set `attainableSet A B T`. -/
theorem zero_mem_interior_attainableSet {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} (hctrl : Matrix.IsControllable A B)
    {T : ℝ} (hT : 0 < T) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (attainableSet A B T) := by
  by_contra h0
  obtain ⟨ξ, hξ_ne, hξ_le⟩ := exists_normal_le_zero_of_not_mem_interior
    (convex_attainableSet A B hT.le) (zero_mem_attainableSet A B T) h0
  let g : ℝ → EuclideanSpace ℝ (Fin m) := fun t ↦ matCLM (Bᵀ * exp ((-t) • Aᵀ)) ξ
  have hg_cont : Continuous g := by
    have hg_eq : g = fun t : ℝ ↦
        matCLM Bᵀ (matCLM (exp ((-t) • Aᵀ) * (1 : Matrix (Fin n) (Fin n) ℝ)) ξ) := by
      ext t
      simp [g]
    have h1 : Continuous fun t : ℝ ↦
        matCLM (exp ((-t) • Aᵀ) * (1 : Matrix (Fin n) (Fin n) ℝ)) :=
      continuous_exp_neg_smul_mul Aᵀ (1 : Matrix (Fin n) (Fin n) ℝ)
    rw [hg_eq]
    exact (matCLM Bᵀ).continuous.comp (h1.clm_apply continuous_const)
  obtain ⟨M₀, hM₀⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := T)).image
    (continuous_norm.comp hg_cont)).bddAbove
  set M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  set c : ℝ := M⁻¹
  have hc_pos : 0 < c := inv_pos.mpr hM_pos
  let u : ℝ → EuclideanSpace ℝ (Fin m) := fun t ↦ c • g t
  have hu_adm : IsAdmissibleControl T u := by
    refine ⟨(hg_cont.const_smul c).aestronglyMeasurable, fun t ht ↦ ?_⟩
    calc ‖c • g t‖
        = c * ‖g t‖ := by rw [norm_smul, Real.norm_of_nonneg hc_pos.le]
      _ ≤ M⁻¹ * M := by
          gcongr
          exact (hM₀ ⟨t, ht, rfl⟩).trans (le_max_left M₀ 1)
      _ = 1 := inv_mul_cancel₀ hM_pos.ne'
  let x₀ : EuclideanSpace ℝ (Fin n) :=
    ∫ τ in (0 : ℝ)..T, matCLM (exp ((-τ) • A) * B) (u τ)
  have hx₀_mem : x₀ ∈ attainableSet A B T :=
    mem_attainableSet_iff_integral.mpr ⟨u, hu_adm, rfl⟩
  have h_inner : inner ℝ ξ x₀ =
      c * (ξ.ofLp ⬝ᵥ
        (Matrix.weightedControllabilityGramian A B (fun _ ↦ 1) 0 T *ᵥ ξ.ofLp)) := by
    have hint := intervalIntegrable_exp_mul_control (A := A) (B := B) hT.le hu_adm
    have hcomm := (innerSL ℝ ξ).intervalIntegral_comp_comm hint
    change (innerSL ℝ ξ) x₀ = _
    rw [← hcomm]
    have hquad := Matrix.dotProduct_weightedControllabilityGramian_mulVec
      A B hT.le (continuousOn_const (c := (1 : ℝ))) ξ.ofLp
    rw [hquad, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    change inner ℝ ξ (matCLM (exp ((-τ) • A) * B) (c • g τ)) = _
    rw [map_smul, inner_smul_right, one_mul]
    congr 1
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    simp only [g, matCLM_apply]
    calc ((exp ((-τ) • A) * B) *ᵥ ((Bᵀ * exp ((-τ) • Aᵀ)) *ᵥ ξ.ofLp)) ⬝ᵥ ξ.ofLp
        = ((Bᵀ * exp ((-τ) • Aᵀ)) *ᵥ ξ.ofLp) ⬝ᵥ ((exp ((-τ) • A) * B)ᵀ *ᵥ ξ.ofLp) := by
            conv_lhs => rw [dotProduct_comm, ← Matrix.dotProduct_transpose_mulVec]
      _ = ((Bᵀ * exp ((-τ) • Aᵀ)) *ᵥ ξ.ofLp) ⬝ᵥ ((Bᵀ * exp ((-τ) • Aᵀ)) *ᵥ ξ.ofLp) := by
            rw [Matrix.transpose_mul, ← Matrix.exp_transpose, Matrix.transpose_smul]
      _ = (Bᵀ *ᵥ (exp ((-τ) • Aᵀ) *ᵥ ξ.ofLp)) ⬝ᵥ (Bᵀ *ᵥ (exp ((-τ) • Aᵀ) *ᵥ ξ.ofLp)) := by
            rw [Matrix.mulVec_mulVec]
  have hW_posDef := Matrix.posDef_weightedControllabilityGramian_of_isControllable
    hctrl hT (continuousOn_const (c := (1 : ℝ))) (fun _ _ ↦ zero_le_one)
    ⟨T / 2, ⟨by linarith, by linarith⟩, zero_lt_one⟩
  have hξ_ofLp_ne : ξ.ofLp ≠ 0 := fun h ↦ hξ_ne (by ext i; exact congrFun h i)
  have hquad_pos : 0 < ξ.ofLp ⬝ᵥ
      (Matrix.weightedControllabilityGramian A B (fun _ ↦ 1) 0 T *ᵥ ξ.ofLp) := by
    simpa [star_trivial] using hW_posDef.dotProduct_mulVec_pos hξ_ofLp_ne
  have h_inner_pos : 0 < inner ℝ ξ x₀ := by
    rw [h_inner]
    exact mul_pos hc_pos hquad_pos
  linarith [hξ_le x₀ hx₀_mem]

/-- **Corollary 1** (`arXiv:2404.07913`, Section 2): if `(A, B)` is controllable, `0 ≤ T`, and
`0 < ε`, then `attainableSet A B T ⊆ interior (attainableSet A B (T + ε))`. -/
theorem attainableSet_subset_interior_add {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} (hctrl : Matrix.IsControllable A B)
    {T ε : ℝ} (hT : 0 ≤ T) (hε : 0 < ε) :
    attainableSet A B T ⊆ interior (attainableSet A B (T + ε)) := by
  let eT : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) :=
    { toFun := matCLM (exp ((-T) • A))
      invFun := matCLM (exp (T • A))
      left_inv := fun x ↦ by
        have hcomm : Commute (T • A) ((-T) • A) :=
          ((Commute.refl A).smul_left T).smul_right (-T)
        rw [← matCLM_mul, ← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul,
          add_neg_cancel, zero_smul, exp_zero, matCLM_one, ContinuousLinearMap.id_apply]
      right_inv := fun x ↦ by
        have hcomm : Commute ((-T) • A) (T • A) :=
          ((Commute.refl A).smul_left (-T)).smul_right T
        rw [← matCLM_mul, ← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul,
          neg_add_cancel, zero_smul, exp_zero, matCLM_one, ContinuousLinearMap.id_apply]
      continuous_toFun := (matCLM (exp ((-T) • A))).continuous
      continuous_invFun := (matCLM (exp (T • A))).continuous }
  have h0_int : (0 : EuclideanSpace ℝ (Fin n)) ∈
      interior ((matCLM (exp ((-T) • A))) '' attainableSet A B ε) := by
    change (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (eT '' attainableSet A B ε)
    rw [← eT.image_interior]
    refine ⟨0, zero_mem_interior_attainableSet hctrl hε, ?_⟩
    simp [eT]
  intro x hx
  let U : Set (EuclideanSpace ℝ (Fin n)) :=
    (fun y ↦ x + y) '' interior ((matCLM (exp ((-T) • A))) '' attainableSet A B ε)
  have hU_open : IsOpen U :=
    (Homeomorph.addLeft x).isOpenMap _ isOpen_interior
  have hxU : x ∈ U := ⟨0, h0_int, add_zero x⟩
  have hU_sub : U ⊆ attainableSet A B (T + ε) := by
    rintro _ ⟨y, hy, rfl⟩
    rw [attainableSet_add_time A B hT hε.le]
    exact Set.add_mem_add hx (interior_subset hy)
  exact mem_interior.mpr ⟨U, hU_sub, hU_open, hxU⟩

end ControllabilityInterior

/-! ### Existence of Finite-Horizon $L^1$-Optimal Controls -/

section OptimalControlFinite

variable {n m : ℕ}

/-- An admissible control `u` on `[0, T]` is **finite-horizon optimal** for `(A, B, x₀)` if it
steers `x₀` to `0` at time `T` and achieves the infimal $L^1$ cost `optCostFinite A B T x₀`. -/
@[expose] def IsOptimalFinite (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (T : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℝ → EuclideanSpace ℝ (Fin m)) : Prop :=
  IsAdmissibleControl T u ∧ stateTrajectory A B x₀ u T = 0 ∧
    costFinite T u = optCostFinite A B T x₀

/-- Definitional unfolding of `IsOptimalFinite`. -/
theorem isOptimalFinite_def (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (T : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℝ → EuclideanSpace ℝ (Fin m)) :
    IsOptimalFinite A B T x₀ u =
      (IsAdmissibleControl T u ∧ stateTrajectory A B x₀ u T = 0 ∧
        costFinite T u = optCostFinite A B T x₀) :=
  rfl

/-- Characterization of `IsOptimalFinite`. -/
@[simp, grind =]
theorem isOptimalFinite_iff {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {T : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {u : ℝ → EuclideanSpace ℝ (Fin m)} :
    IsOptimalFinite A B T x₀ u ↔
      IsAdmissibleControl T u ∧ stateTrajectory A B x₀ u T = 0 ∧
        costFinite T u = optCostFinite A B T x₀ :=
  Iff.rfl

/-- An optimal finite-horizon control is admissible on `[0, T]`. -/
theorem IsOptimalFinite.isAdmissibleControl {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {T : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    {u : ℝ → EuclideanSpace ℝ (Fin m)} (hu : IsOptimalFinite A B T x₀ u) :
    IsAdmissibleControl T u :=
  hu.1

/-- An optimal finite-horizon control steers `x₀` to `0` at time `T`. -/
theorem IsOptimalFinite.stateTrajectory_eq_zero {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {T : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    {u : ℝ → EuclideanSpace ℝ (Fin m)} (hu : IsOptimalFinite A B T x₀ u) :
    stateTrajectory A B x₀ u T = 0 :=
  hu.2.1

/-- An optimal finite-horizon control attains `optCostFinite A B T x₀`. -/
theorem IsOptimalFinite.costFinite_eq {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {T : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    {u : ℝ → EuclideanSpace ℝ (Fin m)} (hu : IsOptimalFinite A B T x₀ u) :
    costFinite T u = optCostFinite A B T x₀ :=
  hu.2.2

/-- Weak-$*$ lower semicontinuity of `costFinite T`: if `u_r` are admissible on `[0, T]` (`0 ≤ T`)
and converge weakly to `u_lim` against all scalar `L¹([0, T])` test functions, and
`costFinite T (u r) ≤ c r` with `c r → L`, then `costFinite T u_lim ≤ L`. -/
private theorem costFinite_le_of_weak_tendsto {T : ℝ} (hT : 0 ≤ T)
    {u : ℕ → ℝ → EuclideanSpace ℝ (Fin m)} {u_lim : ℝ → EuclideanSpace ℝ (Fin m)}
    (hu : ∀ r, IsAdmissibleControl T (u r)) (hu_lim : IsAdmissibleControl T u_lim)
    (hweak : ∀ (k : Fin m) (ψ : ℝ → ℝ), IntegrableOn ψ (Icc 0 T) →
      Tendsto (fun r ↦ ∫ t in (0 : ℝ)..T, (u r t).ofLp k * ψ t) atTop
        (𝓝 (∫ t in (0 : ℝ)..T, (u_lim t).ofLp k * ψ t)))
    {c : ℕ → ℝ} {L : ℝ} (hcost : ∀ r, costFinite T (u r) ≤ c r)
    (hc : Tendsto c atTop (𝓝 L)) :
    costFinite T u_lim ≤ L := by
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
      simpa [Real.norm_eq_abs] using abs_coord_le_one_of_isAdmissibleControl hw ht k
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
  have hle_seq : ∀ r, ∫ t in (0 : ℝ)..T, inner ℝ (v t) (u r t) ≤ c r := by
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
        | @insert a s' ha ih =>
          simp_rw [Finset.sum_insert ha]
          exact (hcoord_int_Ioc (u r) (hu r) a).add ih
      exact hsum_int Finset.univ
    refine intervalIntegral.integral_mono_on hT hint1 ((hu r).intervalIntegrable hT).norm ?_
    intro t _
    calc inner ℝ (v t) (u r t)
        ≤ ‖v t‖ * ‖u r t‖ := real_inner_le_norm (v t) (u r t)
      _ ≤ 1 * ‖u r t‖ := mul_le_mul_of_nonneg_right (hv_norm t) (norm_nonneg _)
      _ = ‖u r t‖ := one_mul _
  rw [hcost_lim]
  exact le_of_tendsto_of_tendsto hlim_pair hc (Eventually.of_forall hle_seq)

/-- **Proposition 2** (`arXiv:2404.07913`, Section 2): for `0 ≤ T` and `x₀ ∈ attainableSet A B T`,
there exists an admissible control `u` steering `x₀` to `0` at time `T` that achieves the infimal
$L^1$ cost `optCostFinite A B T x₀`. -/
theorem exists_optimalControl_finite {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {T : ℝ} (hT : 0 ≤ T)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ attainableSet A B T) :
    ∃ u : ℝ → EuclideanSpace ℝ (Fin m), IsOptimalFinite A B T x₀ u := by
  let S : Set ℝ := {costFinite T v | (v : ℝ → EuclideanSpace ℝ (Fin m))
    (_ : IsAdmissibleControl T v ∧ stateTrajectory A B x₀ v T = 0)}
  have hS_ne : S.Nonempty := by
    obtain ⟨v₀, hv₀, hx₀'⟩ := hx₀
    exact ⟨costFinite T v₀, v₀, ⟨hv₀, hx₀'⟩, rfl⟩
  have hmin_seq : ∀ j : ℕ, ∃ v : ℝ → EuclideanSpace ℝ (Fin m),
      IsAdmissibleControl T v ∧ stateTrajectory A B x₀ v T = 0 ∧
        costFinite T v < optCostFinite A B T x₀ + 1 / ((j : ℝ) + 1) := by
    intro j
    have hpos : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    obtain ⟨y, ⟨v, hv, rfl⟩, hy⟩ :=
      exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right (sInf S) hpos)
    exact ⟨v, hv.1, hv.2, hy⟩
  choose u hu_adm hu_steer hu_cost using hmin_seq
  obtain ⟨φ, u_lim, hφ_mono, hu_lim_adm, hweak⟩ :=
    exists_subseq_weak_tendsto_admissible hT hu_adm
  have hu_lim_steer : stateTrajectory A B x₀ u_lim T = 0 := by
    rw [stateTrajectory_eq_zero_iff]
    have hlim := (tendsto_integral_exp_mul_of_weak_tendsto A B hT
      (fun r ↦ hu_adm (φ r)) hu_lim_adm hweak).neg
    have hconst : (fun r ↦ -∫ τ in (0 : ℝ)..T, matCLM (exp ((-τ) • A) * B) (u (φ r) τ)) =
        fun _ ↦ x₀ :=
      funext fun r ↦ ((stateTrajectory_eq_zero_iff A B x₀ (u (φ r)) T).mp (hu_steer (φ r))).symm
    rw [hconst] at hlim
    exact tendsto_nhds_unique tendsto_const_nhds hlim
  have hc_tend : Tendsto (fun r ↦ optCostFinite A B T x₀ + 1 / ((φ r : ℝ) + 1)) atTop
      (𝓝 (optCostFinite A B T x₀)) := by
    have h0 : Tendsto (fun r ↦ 1 / ((φ r : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
    simpa only [add_zero] using tendsto_const_nhds.add h0
  have hcost_le : costFinite T u_lim ≤ optCostFinite A B T x₀ :=
    costFinite_le_of_weak_tendsto hT (fun r ↦ hu_adm (φ r)) hu_lim_adm hweak
      (fun r ↦ (hu_cost (φ r)).le) hc_tend
  have hcost_eq : costFinite T u_lim = optCostFinite A B T x₀ :=
    le_antisymm hcost_le (optCostFinite_le_costFinite hT hu_lim_adm hu_lim_steer)
  exact ⟨u_lim, hu_lim_adm, hu_lim_steer, hcost_eq⟩

end OptimalControlFinite

end Papers.arxiv_2404_07913
