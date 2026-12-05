module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Guillermo Venegas-Pineda, Hildeberto
   Jardón-Kojakhmetov, Ming Cao, "Co-evolutionary control of a class of coupled mixed-feedback
   systems", arXiv:2410.19857 (v2), https://arxiv.org/abs/2410.19857v2. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Papers.arxiv_2410_19857.MainResult
public import Papers.arxiv_2410_19857.HebbianController

/-!
# Applications, Topologies, Mismatch Sensitivity, and Witnesses (`arXiv:2410.19857v2`)

This module formalizes the application scenarios, topology decompositions, synchronization and
assignment reductions, time-varying adjacency bounds, parameter-mismatch sensitivity, and
intended-domain witnesses of *Co-evolutionary control of a class of coupled mixed-feedback
systems* (`arXiv:2410.19857v2`) by Luis Guillermo Venegas-Pineda, Hildeberto Jardón-Kojakhmetov,
and Ming Cao:

1. **Cumulative square error & mean error norm (`§2.2, §2.3, §3`, `main.tex:312, 563`)**:
   - `cumulativeSquareError` and `meanErrorNorm` with `Filter.limsup` and `IsBigO` bounds for
     ideal, Hebbian, and active co-evolutionary ideal controllers.
2. **Same-topology & different-topology decompositions and star synthesis (`§§2, 2.2, 3.2`)**:
   - `forcingTerm_sameTopology`, `forcingTerm_sameTopology_zero`, and
     `forcingTerm_diffTopology_decomp`, plus $1$-hub real and $2$-hub complex-conjugate star
     basis syntheses.
3. **Synchronization & multi-node assignment (`§3.1`, `main.tex:748-759`)**:
   - Single-node reference embedding (`singleNodeRefMatrix`,
     `isStaticNetworkSolution_replicate_singleNode`, `pairwise_plant_sync_bound`) and general
     $n$-to-$m$ node assignment errors (`assignedErrorCoord`,
     `isStaticNetworkSolution_pullback_singleNodeRefMatrix`, `assignedErrorCoord_finOne_eq`).
4. **Entrywise time-varying adjacency matrices (`main.tex:312, 1220`)**:
   - Entrywise sinusoidal modulation $A_{ij}(t) = \bar{A}_{ij}(1 + \frac{1}{5}\sin(\omega_{ij} t))$
     (`timeVaryingAdjacency`, `timeVaryingAdjacency_bounds`,
     `hasDerivAt_timeVaryingAdjacency_and_bound`, `timeVarying_sigmoidArgDiff_eq_forcingTerm_sub`).
5. **Parameter mismatch sensitivity in `\eqref{eq:controlfull}` (`main.tex:312`, Fig. 2(d))**:
   - Reference-parameter mismatch bounds (`abs_forcingTerm_refMismatch_le`,
     `abs_coevTargetCoupling_refMismatch_le`, `prop_u_ideal_mismatch_bound`,
     `prop_u_ideal_mismatch_limsup_le`).
6. **Intended-domain joint non-vacuity (`N = 5` benchmark & gain-indexed `IsBigO` families)**:
   - `intended_domain_5node_nonvacuity`, `prop_u_ideal_family_nonvacuous`, and
     `prop_u_hebbian_family_nonvacuous`.
-/

public section

namespace Papers.arxiv_2410_19857

open Matrix Filter Topology BigOperators Set Asymptotics

/-! ## Section 1: Cumulative Square Error and Mean Error Norm (`§2.2, §2.3, §3`) -/

/-- Cumulative square error $CE^2 = \sum_{i=1}^N (X_i - x_i)^2$ between matching nodes of the
reference and plant networks. -/
@[expose] def cumulativeSquareError {N : ℕ} (X x : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, (X i - x i) ^ 2

theorem cumulativeSquareError_def {N : ℕ} (X x : Fin N → ℝ) :
    cumulativeSquareError X x = ∑ i : Fin N, (X i - x i) ^ 2 := rfl

theorem cumulativeSquareError_eq_sum_errorCoord_sq {N : ℕ} (X x : Fin N → ℝ) :
    cumulativeSquareError X x = ∑ i : Fin N, errorCoord X x i ^ 2 := rfl

theorem cumulativeSquareError_nonneg {N : ℕ} (X x : Fin N → ℝ) :
    0 ≤ cumulativeSquareError X x :=
  Finset.sum_nonneg fun i _ => sq_nonneg (X i - x i)

@[simp]
theorem cumulativeSquareError_self {N : ℕ} (X : Fin N → ℝ) :
    cumulativeSquareError X X = 0 := by
  simp [cumulativeSquareError]

/-- The cumulative square error $CE^2(X, x)$ vanishes iff $X = x$ at every node. -/
theorem cumulativeSquareError_eq_zero_iff {N : ℕ} (X x : Fin N → ℝ) :
    cumulativeSquareError X x = 0 ↔ X = x := by
  constructor
  · intro hsum
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (X i - x i)).mp hsum
    ext i; linarith [sq_eq_zero_iff.mp (hall i (Finset.mem_univ i))]
  · rintro rfl; exact cumulativeSquareError_self X

/-- Componentwise error bounds $|X_i - x_i| \le B_i$ imply $CE^2(X, x) \le \sum_{i=1}^N B_i^2$. -/
theorem cumulativeSquareError_le_of_component_le {N : ℕ} {X x B : Fin N → ℝ}
    (hB : ∀ i : Fin N, 0 ≤ B i) (hle : ∀ i : Fin N, |errorCoord X x i| ≤ B i) :
    cumulativeSquareError X x ≤ ∑ i : Fin N, B i ^ 2 :=
  Finset.sum_le_sum fun i _ => sq_le_sq.mpr (by rw [abs_of_nonneg (hB i)]; exact hle i)

/-- Normalized mean error norm $\frac{1}{n} \|e_X\|$ plotted in Figures 2–9 (`main.tex:312, 563`).
-/
@[expose] noncomputable def meanErrorNorm {N : ℕ} (X x : Fin N → ℝ) : ℝ :=
  ‖errorCoord X x‖ / (N : ℝ)

theorem meanErrorNorm_def {N : ℕ} (X x : Fin N → ℝ) :
    meanErrorNorm X x = ‖errorCoord X x‖ / (N : ℝ) := rfl

theorem meanErrorNorm_nonneg {N : ℕ} (X x : Fin N → ℝ) :
    0 ≤ meanErrorNorm X x :=
  div_nonneg (norm_nonneg _) (Nat.cast_nonneg N)

@[simp]
theorem meanErrorNorm_self {N : ℕ} (X : Fin N → ℝ) :
    meanErrorNorm X X = 0 := by
  rw [meanErrorNorm_def, show errorCoord X X = 0 from funext fun i => by simp [errorCoord_apply],
    norm_zero, zero_div]

private theorem limsup_nonneg_le_of_eventually_le_add {f : ℝ → ℝ} {B : ℝ}
    (hnn : ∀ t : ℝ, 0 ≤ f t)
    (hev : ∀ η : ℝ, 0 < η → ∀ᶠ t in atTop, f t ≤ B + η) :
    0 ≤ Filter.limsup f atTop ∧ Filter.limsup f atTop ≤ B := by
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop f :=
    (isBoundedUnder_of ⟨0, hnn⟩).isCoboundedUnder_le
  have hbdd : IsBoundedUnder (· ≤ ·) atTop f := ⟨_, hev 1 zero_lt_one⟩
  refine ⟨le_limsup_of_le hbdd fun b hb => ?_, le_of_forall_pos_le_add fun η hη => ?_⟩
  · rcases (hb.and (Eventually.of_forall hnn)).exists with ⟨t, ht1, ht2⟩
    exact ht2.trans ht1
  · exact limsup_le_of_le hcobdd (hev η hη)

private theorem cumulativeSquareError_limsup_le_of_eventually_add {N : ℕ}
    {X x : ℝ → Fin N → ℝ} {C : Fin N → ℝ} (hC : ∀ i : Fin N, 0 ≤ C i)
    (hev : ∀ η > 0, ∀ i : Fin N, ∀ᶠ t in atTop, |errorCoord (X t) (x t) i| ≤ C i + η) :
    0 ≤ Filter.limsup (fun t => cumulativeSquareError (X t) (x t)) atTop ∧
    Filter.limsup (fun t => cumulativeSquareError (X t) (x t)) atTop ≤ ∑ i : Fin N, C i ^ 2 := by
  have hsum_ev : ∀ η > 0, ∀ᶠ t in atTop,
      cumulativeSquareError (X t) (x t) ≤ ∑ i : Fin N, (C i + η) ^ 2 := by
    intro η hη
    filter_upwards [eventually_all.mpr (hev η hη)] with t ht
    refine Finset.sum_le_sum fun i _ => ?_
    exact sq_le_sq.mpr (by rw [abs_of_nonneg (add_nonneg (hC i) hη.le)]; exact ht i)
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop (fun t => cumulativeSquareError (X t) (x t)) :=
    (isBoundedUnder_of ⟨0, fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _⟩).isCoboundedUnder_le
  have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun t => cumulativeSquareError (X t) (x t)) :=
    ⟨_, hsum_ev 1 zero_lt_one⟩
  refine ⟨le_limsup_of_le hbdd fun b hb => ?_, le_of_forall_pos_le_add fun ε' hε' => ?_⟩
  · rcases (hb.and (Eventually.of_forall fun t =>
        cumulativeSquareError_nonneg (X t) (x t))).exists with ⟨t, ht1, ht2⟩
    exact ht2.trans ht1
  · set S₁ : ℝ := ∑ i : Fin N, (2 * C i + 1)
    have hS₁_nn : 0 ≤ S₁ := Finset.sum_nonneg fun i _ => by linarith [hC i]
    set η : ℝ := min 1 (ε' / (S₁ + 1))
    have hη_pos : 0 < η := lt_min zero_lt_one (div_pos hε' (by linarith))
    have hη_le1 : η ≤ 1 := min_le_left _ _
    have hη_le : η ≤ ε' / (S₁ + 1) := min_le_right _ _
    have hsum_le : ∑ i : Fin N, (C i + η) ^ 2 ≤ (∑ i : Fin N, C i ^ 2) + ε' := by
      calc ∑ i : Fin N, (C i + η) ^ 2
        _ ≤ ∑ i : Fin N, (C i ^ 2 + η * (2 * C i + 1)) := Finset.sum_le_sum fun i _ => by
            have hηsq : η ^ 2 ≤ η := by nlinarith
            nlinarith
        _ = (∑ i : Fin N, C i ^ 2) + η * S₁ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ ≤ (∑ i : Fin N, C i ^ 2) + η * (S₁ + 1) := by nlinarith
        _ ≤ (∑ i : Fin N, C i ^ 2) + ε' := by
            have hmul : η * (S₁ + 1) ≤ ε' := (le_div_iff₀ (by linarith)).mp hη_le
            linarith
    exact (limsup_le_of_le hcobdd (hsum_ev η hη_pos)).trans hsum_le

private theorem cumulativeSquareError_isBigO_of_div_bound {N : ℕ}
    {X x : ℝ → ℝ → Fin N → ℝ} {C : Fin N → ℝ} (hC : ∀ i : Fin N, 0 ≤ C i)
    {T : ℝ → Fin N → ℝ} (hT : ∀ᶠ k in atTop, ∀ i : Fin N, k ≤ T k i)
    (hlim : ∀ᶠ k in atTop,
      (∀ i : Fin N, 0 < T k i) →
      0 ≤ Filter.limsup (fun t => cumulativeSquareError (X k t) (x k t)) atTop ∧
      Filter.limsup (fun t => cumulativeSquareError (X k t) (x k t)) atTop ≤
        ∑ i : Fin N, (C i / T k i) ^ 2) :
    (fun k : ℝ => Filter.limsup (fun t => cumulativeSquareError (X k t) (x k t)) atTop)
      =O[atTop] (fun k : ℝ => 1 / k ^ 2) := by
  refine IsBigO.of_bound (∑ i : Fin N, C i ^ 2) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hT, hlim] with k hk_pos hTk hlim_k
  have hT_pos : ∀ i : Fin N, 0 < T k i := fun i => lt_of_lt_of_le hk_pos (hTk i)
  rcases hlim_k hT_pos with ⟨hnn, hle⟩
  rw [Real.norm_eq_abs, abs_of_nonneg hnn, Real.norm_eq_abs,
    abs_of_pos (one_div_pos.mpr (sq_pos_of_pos hk_pos))]
  calc Filter.limsup (fun t => cumulativeSquareError (X k t) (x k t)) atTop
    _ ≤ ∑ i : Fin N, (C i / T k i) ^ 2 := hle
    _ ≤ ∑ i : Fin N, (C i / k) ^ 2 := Finset.sum_le_sum fun i _ =>
        pow_le_pow_left₀ (div_nonneg (hC i) (hT_pos i).le)
          (div_le_div_of_nonneg_left (hC i) hk_pos (hTk i)) 2
    _ = (∑ i : Fin N, C i ^ 2) * (1 / k ^ 2) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring

private theorem osc_error_bounded_of_deriv {N : ℕ}
    {S : ℝ → ℝ} {S_max ε R₀ t₀ : ℝ}
    (hS_bd : ∀ u : ℝ, |S u| ≤ S_max) (hS_nn : 0 ≤ S_max) (hR : 0 ≤ R₀) (hε : 0 < ε)
    {X Y x y : ℝ → Fin N → ℝ} {dX dx : ℝ → Fin N → ℝ}
    (hXd : ∀ s ∈ Ici t₀, ∀ j : Fin N,
      HasDerivAt (fun r => X r j) (-X s j - Y s j + S (dX s j)) s)
    (hYd : ∀ s ∈ Ici t₀, ∀ j : Fin N, HasDerivAt (fun r => Y r j) (ε * (X s j - Y s j)) s)
    (hxd : ∀ s ∈ Ici t₀, ∀ j : Fin N,
      HasDerivAt (fun r => x r j) (-x s j - y s j + S (dx s j)) s)
    (hyd : ∀ s ∈ Ici t₀, ∀ j : Fin N, HasDerivAt (fun r => y r j) (ε * (x s j - y s j)) s)
    (hinit : ∀ j : Fin N, |x t₀ j| ≤ R₀ ∧ |y t₀ j| ≤ R₀ ∧ |X t₀ j| ≤ R₀ ∧ |Y t₀ j| ≤ R₀) :
    (∀ s ∈ Ici t₀, ∀ j : Fin N, |errorCoord (X s) (x s) j| ≤ 2 * oscStateBound ε S_max R₀) ∧
    (∀ s ∈ Ici t₀, ‖errorCoord (X s) (x s)‖ ≤ 2 * oscStateBound ε S_max R₀) := by
  have hcomp : ∀ s ∈ Ici t₀, ∀ j : Fin N,
      |errorCoord (X s) (x s) j| ≤ 2 * oscStateBound ε S_max R₀ := fun s hs j => by
    have hX := (oscillator_uniform_bound hε hS_nn hR (hinit j).2.2.1 (hinit j).2.2.2
      (fun r hr => hXd r hr j) (fun r hr => hYd r hr j) (fun _ _ => hS_bd _) hs).1
    have hx := (oscillator_uniform_bound hε hS_nn hR (hinit j).1 (hinit j).2.1
      (fun r hr => hxd r hr j) (fun r hr => hyd r hr j) (fun _ _ => hS_bd _) hs).1
    rw [errorCoord_apply]; exact (abs_sub _ _).trans (by linarith)
  refine ⟨hcomp, fun s hs => (pi_norm_le_iff_of_nonneg
    (mul_nonneg zero_le_two (oscStateBound_nonneg ε S_max R₀))).mpr fun j => ?_⟩
  rw [Real.norm_eq_abs]; exact hcomp s hs j

private theorem meanErrorNorm_isBigO_of_norm_isBigO {N : ℕ} {X x : ℝ → ℝ → Fin N → ℝ}
    (hO : (fun k : ℝ => Filter.limsup (fun t => ‖errorCoord (X k t) (x k t)‖) atTop)
      =O[atTop] (fun k : ℝ => 1 / k))
    (hbdd : ∀ᶠ k in atTop,
      IsBoundedUnder (· ≤ ·) atTop (fun t => ‖errorCoord (X k t) (x k t)‖)) :
    (fun k : ℝ => Filter.limsup (fun t => meanErrorNorm (X k t) (x k t)) atTop)
      =O[atTop] (fun k : ℝ => 1 / k) := by
  refine IsBigO.trans ?_ hO
  refine IsBigO.of_bound (N : ℝ)⁻¹ ?_
  filter_upwards [hbdd] with k ⟨B, hB⟩
  rcases eq_or_lt_of_le (Nat.cast_nonneg N : (0 : ℝ) ≤ N) with hN0 | hN_pos
  · have hfn : (fun t => meanErrorNorm (X k t) (x k t)) = fun _ => 0 := by
      ext t; simp [meanErrorNorm_def, ← hN0]
    rw [hfn, limsup_const, Real.norm_eq_abs, abs_zero, ← hN0, _root_.inv_zero, zero_mul]
  · set c : ℝ := (N : ℝ)⁻¹
    have hc_pos : 0 < c := inv_pos.mpr hN_pos
    have hbdd_c : IsBoundedUnder (· ≤ ·) atTop (fun t => c * ‖errorCoord (X k t) (x k t)‖) :=
      ⟨c * B, hB.mono fun _ ht => mul_le_mul_of_nonneg_left ht hc_pos.le⟩
    have hcobdd_c : IsCoboundedUnder (· ≤ ·) atTop (fun t => c * ‖errorCoord (X k t) (x k t)‖) :=
      (isBoundedUnder_of ⟨0, fun t => mul_nonneg hc_pos.le (norm_nonneg _)⟩).isCoboundedUnder_le
    have hmul_nn : 0 ≤ Filter.limsup (fun t => c * ‖errorCoord (X k t) (x k t)‖) atTop :=
      le_limsup_of_le hbdd_c fun _ hb' =>
        let ⟨_, ht1, ht2⟩ := (hb'.and (Eventually.of_forall fun t =>
          mul_nonneg hc_pos.le (norm_nonneg _))).exists; ht2.trans ht1
    have hlim_nn : 0 ≤ Filter.limsup (fun t => ‖errorCoord (X k t) (x k t)‖) atTop :=
      le_limsup_of_le ⟨B, hB⟩ fun _ hb' =>
        let ⟨_, ht1, ht2⟩ := (hb'.and (Eventually.of_forall fun _ => norm_nonneg _)).exists
        ht2.trans ht1
    have hle : Filter.limsup (fun t => c * ‖errorCoord (X k t) (x k t)‖) atTop ≤
        c * Filter.limsup (fun t => ‖errorCoord (X k t) (x k t)‖) atTop :=
      le_of_forall_pos_le_add fun η hη => limsup_le_of_le hcobdd_c <|
        (eventually_lt_add_pos_of_limsup_le ⟨B, hB⟩ le_rfl (div_pos hη hc_pos)).mono fun t ht => by
          have hm := mul_le_mul_of_nonneg_left ht.le hc_pos.le
          rwa [mul_add, mul_div_cancel₀ _ hc_pos.ne'] at hm
    have heq_fn : (fun t => meanErrorNorm (X k t) (x k t)) =
        fun t => c * ‖errorCoord (X k t) (x k t)‖ := by
      ext t; simp [meanErrorNorm_def, div_eq_inv_mul, c]
    rw [heq_fn, Real.norm_eq_abs, abs_of_nonneg hmul_nn, Real.norm_eq_abs, abs_of_nonneg hlim_nn]
    exact hle

private theorem eventually_abs_le_of_two_stage_exp_offset
    {e V : ℝ → ℝ} {μ k C₀ C_off E₀ M t₀ η : ℝ}
    (hμ : 0 < μ) (hk : 0 < k) (hC₀ : 0 ≤ C₀) (hCoff : 0 ≤ C_off)
    (hE₀ : 0 ≤ E₀) (hM : 0 ≤ M) (hη : 0 < η)
    (hbound : ∀ t₁ ≥ t₀, ∀ t ≥ t₁,
      e t ^ 2 ≤ 2 * V t₁ * Real.exp (-(μ * (t - t₁))) +
        (C_off + C₀ * (E₀ * Real.exp (-(k * (t₁ - t₀))) + M / k)) ^ 2 / μ) :
    ∀ᶠ t in atTop, |e t| ≤ (C_off + C₀ * M / k) / Real.sqrt μ + η := by
  have hsqrtμ : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ
  have hexp_zero : Tendsto (fun s => Real.exp (-(k * (s - t₀)))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_id.atTop_add tendsto_const_nhds).const_mul_atTop hk)
  have hsmall₁ : ∀ᶠ s in atTop,
      C₀ * (E₀ * Real.exp (-(k * (s - t₀)))) ≤ (Real.sqrt μ * η) / 2 :=
    (by simpa using (hexp_zero.const_mul E₀).const_mul C₀ :
      Tendsto (fun s => C₀ * (E₀ * Real.exp (-(k * (s - t₀))))) atTop (𝓝 0)).eventually
      (ge_mem_nhds (by positivity))
  obtain ⟨t₁, ht₁_ge, ht₁_bd⟩ := (eventually_ge_atTop t₀ |>.and hsmall₁).exists
  let D := C_off + C₀ * (E₀ * Real.exp (-(k * (t₁ - t₀))) + M / k)
  have hD_nn : 0 ≤ D := by dsimp [D]; positivity
  set B_asym := (C_off + C₀ * M / k) / Real.sqrt μ
  have hB_nn : 0 ≤ B_asym := by positivity
  have hD_div_lt : D / Real.sqrt μ < B_asym + η := by
    have hD_le : D ≤ (C_off + C₀ * M / k) + (Real.sqrt μ * η) / 2 := by
      have hsplit : D = C₀ * (E₀ * Real.exp (-(k * (t₁ - t₀)))) + (C_off + C₀ * M / k) := by
        dsimp [D]; ring
      linarith
    have hrew : ((C_off + C₀ * M / k) + (Real.sqrt μ * η) / 2) / Real.sqrt μ =
        B_asym + η / 2 := by dsimp only [B_asym]; field_simp [hsqrtμ.ne']
    linarith [(div_le_div_of_nonneg_right hD_le hsqrtμ.le).trans_eq hrew]
  have hTarget_gap : D ^ 2 / μ < (B_asym + η) ^ 2 := by
    have hsq_lt : (D / Real.sqrt μ) ^ 2 < (B_asym + η) ^ 2 := sq_lt_sq.mpr (by
      rw [abs_of_nonneg (div_nonneg hD_nn hsqrtμ.le), abs_of_pos (by linarith)]
      exact hD_div_lt)
    convert hsq_lt using 1; rw [div_pow, Real.sq_sqrt hμ.le]
  have hexp_μ : Tendsto (fun t => 2 * V t₁ * Real.exp (-(μ * (t - t₁)))) atTop (𝓝 0) := by
    have hlin : Tendsto (fun t => μ * (t - t₁)) atTop atTop :=
      (tendsto_id.atTop_add tendsto_const_nhds).const_mul_atTop hμ
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin).const_mul (2 * V t₁)
  filter_upwards [eventually_ge_atTop t₁,
    hexp_μ.eventually (ge_mem_nhds (sub_pos.mpr hTarget_gap))] with t ht₁t ht_small
  have hsq_le : e t ^ 2 ≤ (B_asym + η) ^ 2 := by linarith [hbound t₁ ht₁_ge t ht₁t]
  simpa only [abs_of_nonneg (show 0 ≤ B_asym + η by linarith)] using sq_le_sq.mp hsq_le

/-- **Ideal-controller `Filter.limsup` bound for $CE^2$ (`§2.2`)**. -/
theorem cumulativeSquareError_ideal_limsup_le {N : ℕ}
    {S : ℝ → ℝ} {L S_max α_r α_p β_r β_p ε R₀ t₀ : ℝ}
    (hS_lip : ∀ u v : ℝ, |S u - S v| ≤ L * |u - v|) (hL : 0 ≤ L)
    (hS_bd : ∀ u : ℝ, |S u| ≤ S_max) (hS_nn : 0 ≤ S_max) (hR : 0 ≤ R₀) (hε : 0 < ε)
    (A_p A_r : Matrix (Fin N) (Fin N) ℝ) (k : Fin N → ℝ) (hk : ∀ i : Fin N, 0 < k i)
    (u x y X Y : ℝ → Fin N → ℝ)
    (hsol : IsIdealClosedLoopSolution S α_r α_p β_r β_p ε A_p A_r k u x y X Y (Ici t₀))
    (hinit : ∀ j : Fin N, |x t₀ j| ≤ R₀ ∧ |y t₀ j| ≤ R₀ ∧ |X t₀ j| ≤ R₀ ∧ |Y t₀ j| ≤ R₀) :
    0 ≤ Filter.limsup (fun t => cumulativeSquareError (X t) (x t)) atTop ∧
    Filter.limsup (fun t => cumulativeSquareError (X t) (x t)) atTop ≤
      ∑ i : Fin N, (idealTrackingConst L α_r α_p β_r β_p ε S_max R₀ A_p A_r i / k i) ^ 2 :=
  cumulativeSquareError_limsup_le_of_eventually_add
    (fun i => div_nonneg (idealTrackingConst_nonneg hL hS_nn α_r α_p β_r β_p ε R₀ A_p A_r i)
      (hk i).le)
    fun _ hη i => prop_u_ideal_eventually_le_add hS_lip hL hS_bd hS_nn hR hε hη
      A_p A_r k i (hk i) u x y X Y hsol hinit

/-- **Ideal-controller $O(1 / k^2)$ asymptotic decay of $CE^2$ (`§2.2`)**. -/
theorem cumulativeSquareError_ideal_limsup_isBigO {N : ℕ}
    {S : ℝ → ℝ} {L S_max α_r α_p β_r β_p ε R₀ t₀ : ℝ}
    (hS_lip : ∀ u v : ℝ, |S u - S v| ≤ L * |u - v|) (hL : 0 ≤ L)
    (hS_bd : ∀ u : ℝ, |S u| ≤ S_max) (hS_nn : 0 ≤ S_max) (hR : 0 ≤ R₀) (hε : 0 < ε)
    (A_p A_r : Matrix (Fin N) (Fin N) ℝ)
    (K : ℝ → Fin N → ℝ) (u x y X Y : ℝ → ℝ → Fin N → ℝ)
    (hK : ∀ᶠ k in atTop, ∀ i : Fin N, k ≤ K k i)
    (hsol : ∀ᶠ k in atTop,
      IsIdealClosedLoopSolution S α_r α_p β_r β_p ε A_p A_r (K k)
        (u k) (x k) (y k) (X k) (Y k) (Ici t₀))
    (hinit : ∀ᶠ k in atTop,
      ∀ j : Fin N, |x k t₀ j| ≤ R₀ ∧ |y k t₀ j| ≤ R₀ ∧ |X k t₀ j| ≤ R₀ ∧ |Y k t₀ j| ≤ R₀) :
    (fun k : ℝ => Filter.limsup (fun t => cumulativeSquareError (X k t) (x k t)) atTop)
      =O[atTop] (fun k : ℝ => 1 / k ^ 2) :=
  cumulativeSquareError_isBigO_of_div_bound
    (fun i => idealTrackingConst_nonneg hL hS_nn α_r α_p β_r β_p ε R₀ A_p A_r i) hK
    (by filter_upwards [hsol, hinit] with k hsol_k hinit_k hK_pos
        exact cumulativeSquareError_ideal_limsup_le hS_lip hL hS_bd hS_nn hR hε A_p A_r
          (K k) hK_pos (u k) (x k) (y k) (X k) (Y k) hsol_k hinit_k)

/-- **Hebbian-controller `Filter.limsup` bound for $CE^2$ (`§2.3`)**. -/
theorem cumulativeSquareError_hebbian_limsup_le {N : ℕ}
    {S : ℝ → ℝ} {S_max α_r α_p β_r β_p ε τ lam k R₀ t₀ : ℝ}
    (hS_mono : StrictMono S) (hS_bd : ∀ v : ℝ, |S v| ≤ S_max)
    (hε : 0 < ε) (hlam : 0 < lam) (hk : 0 < k)
    (A_p A_r : Matrix (Fin N) (Fin N) ℝ) (u x y X Y : ℝ → Fin N → ℝ)
    (hsol : IsHebbianClosedLoopSolution S α_r α_p β_r β_p ε τ lam k A_p A_r u x y X Y (Ici t₀))
    (hinit : ∀ j : Fin N,
      |x t₀ j| ≤ R₀ ∧ |y t₀ j| ≤ R₀ ∧ |X t₀ j| ≤ R₀ ∧ |Y t₀ j| ≤ R₀)
    (hτ_ge : k * oscDerivBound ε (2 * S_max) (2 * R₀) / lam ^ 2 ≤ τ)
    (hk_gt : ∀ i : Fin N,
      let M_state := oscStateBound ε S_max R₀
      let B_r := zetaBound α_r β_r M_state A_r i
      let B_p := zetaBound α_p β_p M_state A_p i
      16 * ε * S_max * hebbianTrackingNumerator lam B_r B_p /
        ((2 * min 1 ε) * hebbianStrictGap S B_r ^ 2) < k) :
    let M_state := oscStateBound ε S_max R₀
    0 ≤ Filter.limsup (fun t => cumulativeSquareError (X t) (x t)) atTop ∧
    Filter.limsup (fun t => cumulativeSquareError (X t) (x t)) atTop ≤
      ∑ i : Fin N, (hebbianTrackingNumerator lam
        (zetaBound α_r β_r M_state A_r i) (zetaBound α_p β_p M_state A_p i) / k) ^ 2 := by
  intro M_state
  set C : Fin N → ℝ := fun i =>
    hebbianTrackingNumerator lam (zetaBound α_r β_r M_state A_r i)
      (zetaBound α_p β_p M_state A_p i) / k
  have hC_nn : ∀ i : Fin N, 0 ≤ C i := fun i => by
    have hR_nn : 0 ≤ R₀ := (abs_nonneg _).trans (hinit i).1
    have hM := oscStateBound_nonneg ε S_max R₀
    exact div_nonneg (hebbianTrackingNumerator_pos hlam
      (zetaBound_nonneg α_r β_r hM A_r i) (zetaBound_nonneg α_p β_p hM A_p i)).le hk.le
  refine cumulativeSquareError_limsup_le_of_eventually_add hC_nn fun _ hη i => ?_
  exact (prop_u_hebbian_closedLoop_eventually_le hS_mono hS_bd hε hlam hk
    A_p A_r u x y X Y i hsol hinit hτ_ge (hk_gt i)).mono fun _ ht =>
    ht.trans (le_add_of_nonneg_right hη.le)

/-- **Hebbian-controller $O(1 / k^2)$ asymptotic decay of $CE^2$ (`§2.3`)**. -/
theorem cumulativeSquareError_hebbian_limsup_isBigO {N : ℕ}
    {S : ℝ → ℝ} {S_max α_r α_p β_r β_p ε lam R₀ t₀ : ℝ}
    (hS_mono : StrictMono S) (hS_bd : ∀ v : ℝ, |S v| ≤ S_max)
    (hε : 0 < ε) (hlam : 0 < lam)
    (A_p A_r : Matrix (Fin N) (Fin N) ℝ)
    (K T : ℝ → ℝ) (u x y X Y : ℝ → ℝ → Fin N → ℝ)
    (hK : ∀ᶠ k in atTop, k ≤ K k)
    (hT : ∀ᶠ k in atTop,
      (oscDerivBound ε (2 * S_max) (2 * R₀) / lam ^ 2) * K k ≤ T k)
    (hsol : ∀ᶠ k in atTop,
      IsHebbianClosedLoopSolution S α_r α_p β_r β_p ε (T k) lam (K k)
        A_p A_r (u k) (x k) (y k) (X k) (Y k) (Ici t₀))
    (hinit : ∀ᶠ k in atTop, ∀ j : Fin N,
      |x k t₀ j| ≤ R₀ ∧ |y k t₀ j| ≤ R₀ ∧ |X k t₀ j| ≤ R₀ ∧ |Y k t₀ j| ≤ R₀) :
    (fun k : ℝ => Filter.limsup (fun t => cumulativeSquareError (X k t) (x k t)) atTop)
      =O[atTop] (fun k : ℝ => 1 / k ^ 2) := by
  by_cases hN : N = 0
  · subst hN
    have hzero : (fun k : ℝ => Filter.limsup
        (fun t => cumulativeSquareError (X k t) (x k t)) atTop) = 0 := by
      ext k; simp [cumulativeSquareError]
    rw [hzero]; exact isBigO_zero _ _
  · obtain ⟨i₀⟩ := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hN)
    set M_state := oscStateBound ε S_max R₀
    set C : Fin N → ℝ := fun i =>
      hebbianTrackingNumerator lam
        (zetaBound α_r β_r M_state A_r i) (zetaBound α_p β_p M_state A_p i)
    have hC_nn : ∀ i : Fin N, 0 ≤ C i := fun i =>
      (hebbianTrackingNumerator_pos hlam
        (zetaBound_nonneg α_r β_r (oscStateBound_nonneg ε S_max R₀) A_r i)
        (zetaBound_nonneg α_p β_p (oscStateBound_nonneg ε S_max R₀) A_p i)).le
    let k_req : Fin N → ℝ := fun i =>
      16 * ε * S_max * C i /
        ((2 * min 1 ε) * hebbianStrictGap S (zetaBound α_r β_r M_state A_r i) ^ 2)
    have hk_req_ev : ∀ᶠ k in atTop, ∀ i : Fin N, k_req i < k :=
      Filter.eventually_all.mpr fun i => eventually_gt_atTop (k_req i)
    refine cumulativeSquareError_isBigO_of_div_bound hC_nn
      (hK.mono fun k hk _ => hk) ?_
    filter_upwards [hk_req_ev, hK, hT, hsol, hinit] with
      k hk_req hKk hTk hsol_k hinit_k hK_pos
    have hR_nn : 0 ≤ R₀ := (abs_nonneg _).trans (hinit_k i₀).1
    have hτ_ge : K k * oscDerivBound ε (2 * S_max) (2 * R₀) / lam ^ 2 ≤ T k := by
      linarith [show K k * oscDerivBound ε (2 * S_max) (2 * R₀) / lam ^ 2 =
        (oscDerivBound ε (2 * S_max) (2 * R₀) / lam ^ 2) * K k by ring]
    exact cumulativeSquareError_hebbian_limsup_le hS_mono hS_bd hε hlam (hK_pos i₀)
      A_p A_r (u k) (x k) (y k) (X k) (Y k) hsol_k hinit_k hτ_ge
      (fun i => lt_of_lt_of_le (hk_req i) hKk)

/-- **Co-evolutionary ideal-law `Filter.limsup` bound for $CE^2$ (`§3`)**. -/
theorem cumulativeSquareError_coevIdeal_active_limsup_le {N : ℕ}
    {S : ℝ → ℝ} {L S_max α_r α_p α_c β_r β_p δ ε τ_c R₀ t₀ : ℝ}
    (hS_lip : ∀ u v : ℝ, |S u - S v| ≤ L * |u - v|) (hL : 0 ≤ L)
    (hS_bd : ∀ u : ℝ, |S u| ≤ S_max) (hS_nn : 0 ≤ S_max) (hR : 0 ≤ R₀)
    (hδ : 0 < δ) (hε : 0 < ε) (hτ : 0 < τ_c)
    (A_p A_r : Matrix (Fin N) (Fin N) ℝ)
    (x y : ℝ → Fin N → ℝ) (x_c y_c : ℝ → ℝ) (a X Y : ℝ → Fin N → ℝ)
    (hsol : IsCoevClosedLoopSolution S α_r α_p α_c β_r β_p ε τ_c A_p A_r
      (fun j a_j xc _ xv _ eXv _ =>
        coevIdealLaw (coevTargetCoupling δ xc (forcingTerm α_r α_p β_r β_p A_p A_r xv eXv j)) a_j)
      x y x_c y_c a X Y (Ici t₀))
    (hxc₀ : |x_c t₀| ≤ R₀) (hyc₀ : |y_c t₀| ≤ R₀)
    (hinit : ∀ j : Fin N, |x t₀ j| ≤ R₀ ∧ |y t₀ j| ≤ R₀ ∧ |X t₀ j| ≤ R₀ ∧ |Y t₀ j| ≤ R₀)
    (hxc_active : ∀ s ∈ Ici t₀, δ ≤ |x_c s|) :
    0 ≤ Filter.limsup (fun t => cumulativeSquareError (X t) (x t)) atTop ∧
    Filter.limsup (fun t => cumulativeSquareError (X t) (x t)) atTop ≤
      ∑ i : Fin N,
        (coevTrackingConst L α_r α_p β_r β_p δ ε S_max R₀ A_p A_r i / τ_c) ^ 2 := by
  have hcomp_bd := (osc_error_bounded_of_deriv hS_bd hS_nn hR hε
    (fun s hs j => ((hsol s hs).2.2 j).1) (fun s hs j => ((hsol s hs).2.2 j).2.1)
    (fun s hs j => (((hsol s hs).2.2 j).2.2.1).congr_deriv (by rw [coevPlantFastRHS_def]))
    (fun s hs j => ((hsol s hs).2.2 j).2.2.2.1) hinit).1
  refine cumulativeSquareError_limsup_le_of_eventually_add
    (fun i => div_nonneg (coevTrackingConst_nonneg hL hS_nn α_r α_p β_r β_p δ ε R₀ A_p A_r i)
      hτ.le)
    fun _ hη i => ?_
  have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun t => |errorCoord (X t) (x t) i|) :=
    ⟨2 * oscStateBound ε S_max R₀, eventually_atTop.mpr ⟨t₀, fun t ht => hcomp_bd t ht i⟩⟩
  have hlim := (coevIdeal_active_limsup_le hS_lip hL hS_bd hS_nn hR hδ hε hτ A_p A_r
    x y x_c y_c a X Y hsol hxc₀ hyc₀ hinit hxc_active i).2
  exact (eventually_lt_add_pos_of_limsup_le hbdd hlim hη).mono fun _ h => h.le

/-- **Co-evolutionary ideal-law $O(1 / \tau^2)$ asymptotic decay of $CE^2$ (`§3`)**. -/
theorem cumulativeSquareError_coevIdeal_active_limsup_isBigO {N : ℕ}
    {S : ℝ → ℝ} {L S_max α_r α_p α_c β_r β_p δ ε R₀ t₀ : ℝ}
    (hS_lip : ∀ u v : ℝ, |S u - S v| ≤ L * |u - v|) (hL : 0 ≤ L)
    (hS_bd : ∀ u : ℝ, |S u| ≤ S_max) (hS_nn : 0 ≤ S_max) (hR : 0 ≤ R₀)
    (hδ : 0 < δ) (hε : 0 < ε)
    (A_p A_r : Matrix (Fin N) (Fin N) ℝ)
    (T : ℝ → ℝ) (x y : ℝ → ℝ → Fin N → ℝ) (x_c y_c : ℝ → ℝ → ℝ) (a X Y : ℝ → ℝ → Fin N → ℝ)
    (hT : ∀ᶠ τ in atTop, τ ≤ T τ)
    (hsol : ∀ᶠ τ in atTop,
      IsCoevClosedLoopSolution S α_r α_p α_c β_r β_p ε (T τ) A_p A_r
        (fun j a_j xc _ xv _ eXv _ =>
          coevIdealLaw
            (coevTargetCoupling δ xc (forcingTerm α_r α_p β_r β_p A_p A_r xv eXv j)) a_j)
        (x τ) (y τ) (x_c τ) (y_c τ) (a τ) (X τ) (Y τ) (Ici t₀))
    (hxc₀ : ∀ᶠ τ in atTop, |x_c τ t₀| ≤ R₀)
    (hyc₀ : ∀ᶠ τ in atTop, |y_c τ t₀| ≤ R₀)
    (hinit : ∀ᶠ τ in atTop,
      ∀ j : Fin N, |x τ t₀ j| ≤ R₀ ∧ |y τ t₀ j| ≤ R₀ ∧ |X τ t₀ j| ≤ R₀ ∧ |Y τ t₀ j| ≤ R₀)
    (hxc_active : ∀ᶠ τ in atTop, ∀ s ∈ Ici t₀, δ ≤ |x_c τ s|) :
    (fun τ : ℝ => Filter.limsup (fun t => cumulativeSquareError (X τ t) (x τ t)) atTop)
      =O[atTop] (fun τ : ℝ => 1 / τ ^ 2) := by
  by_cases hN : N = 0
  · subst hN
    have hzero : (fun τ : ℝ => Filter.limsup
        (fun t => cumulativeSquareError (X τ t) (x τ t)) atTop) = 0 := by
      ext τ; simp [cumulativeSquareError]
    rw [hzero]; exact isBigO_zero _ _
  · obtain ⟨i₀⟩ := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hN)
    refine cumulativeSquareError_isBigO_of_div_bound
      (fun i => coevTrackingConst_nonneg hL hS_nn α_r α_p β_r β_p δ ε R₀ A_p A_r i)
      (hT.mono fun τ hτ _ => hτ) ?_
    filter_upwards [hsol, hxc₀, hyc₀, hinit, hxc_active] with
      τ hsol_τ hxc₀_τ hyc₀_τ hinit_τ hact_τ hT_pos
    exact cumulativeSquareError_coevIdeal_active_limsup_le hS_lip hL hS_bd hS_nn hR hδ hε
      (hT_pos i₀) A_p A_r (x τ) (y τ) (x_c τ) (y_c τ) (a τ) (X τ) (Y τ)
      hsol_τ hxc₀_τ hyc₀_τ hinit_τ hact_τ

/-- **Mean error norm $O(1 / k)$ decay for `\eqref{Eq:ClosedLoop_Ideal}` (`main.tex:312`)**. -/
theorem meanErrorNorm_ideal_limsup_isBigO {N : ℕ}
    {S : ℝ → ℝ} {L S_max α_r α_p β_r β_p ε R₀ t₀ : ℝ}
    (hS_lip : ∀ u v : ℝ, |S u - S v| ≤ L * |u - v|) (hL : 0 ≤ L)
    (hS_bd : ∀ u : ℝ, |S u| ≤ S_max) (hS_nn : 0 ≤ S_max) (hR : 0 ≤ R₀) (hε : 0 < ε)
    (A_p A_r : Matrix (Fin N) (Fin N) ℝ)
    (K : ℝ → Fin N → ℝ) (u x y X Y : ℝ → ℝ → Fin N → ℝ)
    (hK : ∀ᶠ k in atTop, ∀ i : Fin N, k ≤ K k i)
    (hsol : ∀ᶠ k in atTop,
      IsIdealClosedLoopSolution S α_r α_p β_r β_p ε A_p A_r (K k)
        (u k) (x k) (y k) (X k) (Y k) (Ici t₀))
    (hinit : ∀ᶠ k in atTop,
      ∀ j : Fin N, |x k t₀ j| ≤ R₀ ∧ |y k t₀ j| ≤ R₀ ∧ |X k t₀ j| ≤ R₀ ∧ |Y k t₀ j| ≤ R₀) :
    (fun k : ℝ => Filter.limsup (fun t => meanErrorNorm (X k t) (x k t)) atTop)
      =O[atTop] (fun k : ℝ => 1 / k) := by
  refine meanErrorNorm_isBigO_of_norm_isBigO
    (prop_u_ideal_norm_limsup_isBigO hS_lip hL hS_bd hS_nn hR hε A_p A_r K u x y X Y hK hsol hinit)
    ?_
  filter_upwards [hsol, hinit] with k hsol_k hinit_k
  have hnorm_bd := (osc_error_bounded_of_deriv hS_bd hS_nn hR hε
    (fun s hs j => (hsol_k.1 s hs j).1) (fun s hs j => (hsol_k.1 s hs j).2.1)
    (fun s hs j => ((hsol_k.1 s hs j).2.2.1).congr_deriv (by rw [closedLoopPlantFastRHS_def]))
    (fun s hs j => (hsol_k.1 s hs j).2.2.2) hinit_k).2
  exact ⟨2 * oscStateBound ε S_max R₀, eventually_atTop.mpr ⟨t₀, hnorm_bd⟩⟩

/-- **Mean error norm $O(1 / k)$ decay for `\eqref{eq:u_hebbian}` (`main.tex:563`)**. -/
theorem meanErrorNorm_hebbian_limsup_isBigO {N : ℕ}
    {S : ℝ → ℝ} {S_max α_r α_p β_r β_p ε lam R₀ t₀ : ℝ}
    (hS_mono : StrictMono S) (hS_bd : ∀ v : ℝ, |S v| ≤ S_max)
    (hε : 0 < ε) (hlam : 0 < lam)
    (A_p A_r : Matrix (Fin N) (Fin N) ℝ)
    (K T : ℝ → ℝ) (u x y X Y : ℝ → ℝ → Fin N → ℝ)
    (hK : ∀ᶠ k in atTop, k ≤ K k)
    (hT : ∀ᶠ k in atTop,
      (oscDerivBound ε (2 * S_max) (2 * R₀) / lam ^ 2) * K k ≤ T k)
    (hsol : ∀ᶠ k in atTop,
      IsHebbianClosedLoopSolution S α_r α_p β_r β_p ε (T k) lam (K k)
        A_p A_r (u k) (x k) (y k) (X k) (Y k) (Ici t₀))
    (hinit : ∀ᶠ k in atTop, ∀ j : Fin N,
      |x k t₀ j| ≤ R₀ ∧ |y k t₀ j| ≤ R₀ ∧ |X k t₀ j| ≤ R₀ ∧ |Y k t₀ j| ≤ R₀) :
    (fun k : ℝ => Filter.limsup (fun t => meanErrorNorm (X k t) (x k t)) atTop)
      =O[atTop] (fun k : ℝ => 1 / k) := by
  by_cases hN : N = 0
  · subst hN
    have hzero : (fun k : ℝ => Filter.limsup (fun t => meanErrorNorm (X k t) (x k t)) atTop) = 0 :=
      by ext k; simp [meanErrorNorm]
    rw [hzero]; exact isBigO_zero _ _
  · obtain ⟨i₀⟩ := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hN)
    have hS_nn : 0 ≤ S_max := by
      have h01 : S 0 < S 1 := hS_mono zero_lt_one
      linarith [(abs_le.mp (hS_bd 0)).1, (abs_le.mp (hS_bd 1)).2]
    refine meanErrorNorm_isBigO_of_norm_isBigO
      (prop_u_hebbian_norm_limsup_isBigO hS_mono hS_bd hε hlam A_p A_r
        K T u x y X Y hK hT hsol hinit) ?_
    filter_upwards [hsol, hinit] with k hsol_k hinit_k
    have hR : 0 ≤ R₀ := (abs_nonneg _).trans (hinit_k i₀).1
    have hnorm_bd := (osc_error_bounded_of_deriv hS_bd hS_nn hR hε
      (fun s hs j => (hsol_k.1 s hs j).1) (fun s hs j => (hsol_k.1 s hs j).2.1)
      (fun s hs j => ((hsol_k.1 s hs j).2.2.1).congr_deriv (by rw [closedLoopPlantFastRHS_def]))
      (fun s hs j => (hsol_k.1 s hs j).2.2.2) hinit_k).2
    exact ⟨2 * oscStateBound ε S_max R₀, eventually_atTop.mpr ⟨t₀, hnorm_bd⟩⟩

/-! ## Section 2: Topology Decompositions and Star Synthesis (`§§2, 2.2, 3.2`) -/

/-- **Same-topology simplification of $F_i$**: when the plant and reference share the same
parameters $(\alpha_r, \beta, A)$, `forcingTerm` reduces to `staticFastInput α_r β A e_X i`. -/
theorem forcingTerm_sameTopology {N : ℕ} (α_r β : ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) (x e_X : Fin N → ℝ) (i : Fin N) :
    forcingTerm α_r α_r β β A A x e_X i = staticFastInput α_r β A e_X i := by
  rw [forcingTerm_def, staticFastInput_def]
  simp only [Finset.sum_add_distrib, Finset.mul_sum, sub_self, zero_mul, Finset.sum_const_zero]
  ring

@[simp]
theorem forcingTerm_sameTopology_zero {N : ℕ} (α_r β : ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → ℝ) (i : Fin N) :
    forcingTerm α_r α_r β β A A x 0 i = 0 := by
  rw [forcingTerm_sameTopology, staticFastInput_zero]

/-- **Structural decomposition of $F_i$ for general distinct topologies (`§3.2`)**:
$F_i$ decomposes into reference dynamics on $e_X$ plus parameter/topology-mismatch compensation on
$x$. -/
theorem forcingTerm_diffTopology_decomp {N : ℕ} (α_r α_p β_r β_p : ℝ)
    (A_p A_r : Matrix (Fin N) (Fin N) ℝ) (x e_X : Fin N → ℝ) (i : Fin N) :
    forcingTerm α_r α_p β_r β_p A_p A_r x e_X i =
      staticFastInput α_r β_r A_r e_X i +
        ((α_r - α_p) * x i + ∑ j : Fin N, (β_r * A_r i j - β_p * A_p i j) * x j) := by
  simp only [forcingTerm_def, staticFastInput_def, Finset.sum_add_distrib, Finset.mul_sum]
  ring

/-- Real $1$-hub star-topology basis matrix $Q = (w_x, e_2, \dots, e_N)$ (`§2`). -/
@[expose] def starBasisMatrix {N : ℕ} [NeZero N] (w_x : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j => if j = 0 then w_x i else if i = j then 1 else 0

/-- Explicit inverse $Q^{-1}$ of `starBasisMatrix w_x` when $w_{x,0} = 1$. -/
@[expose] def starBasisInvMatrix {N : ℕ} [NeZero N] (w_x : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j => if j = 0 then (if i = 0 then 1 else -w_x i) else if i = j then 1 else 0

/-- `starBasisMatrix w_x * starBasisInvMatrix w_x = 1` whenever $w_{x,0} = 1$. -/
theorem starBasisMatrix_mul_inv {N : ℕ} [NeZero N] {w_x : Fin N → ℝ} (hw₀ : w_x 0 = 1) :
    starBasisMatrix w_x * starBasisInvMatrix w_x = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hj : j = 0
  · subst hj
    by_cases hi : i = 0
    · subst hi
      rw [Finset.sum_eq_single 0]
      · simp [starBasisMatrix, starBasisInvMatrix, hw₀]
      · intro k _ hk0; simp [starBasisMatrix, starBasisInvMatrix, hk0, Ne.symm hk0]
      · intro h0; exact absurd (Finset.mem_univ 0) h0
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0), Finset.sum_eq_single i]
      · simp [starBasisMatrix, starBasisInvMatrix, hi]
      · intro k hk hki
        simp [starBasisMatrix, starBasisInvMatrix, Finset.ne_of_mem_erase hk, Ne.symm hki]
      · intro hm; exact absurd (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩) hm
  · rw [Finset.sum_eq_single j]
    · simp [starBasisMatrix, starBasisInvMatrix, hj]
    · intro k _ hkj
      by_cases hk0 : k = 0
      · subst hk0; simp [starBasisMatrix, starBasisInvMatrix, hj, hkj]
      · simp [starBasisMatrix, starBasisInvMatrix, hk0, hj, hkj]
    · intro hm; exact absurd (Finset.mem_univ j) hm

/-- `starBasisInvMatrix w_x * starBasisMatrix w_x = 1` whenever $w_{x,0} = 1$. -/
theorem starBasisInvMatrix_mul_self {N : ℕ} [NeZero N] {w_x : Fin N → ℝ} (hw₀ : w_x 0 = 1) :
    starBasisInvMatrix w_x * starBasisMatrix w_x = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin N))).mp (starBasisMatrix_mul_inv hw₀)

/-- When $w_{x,0} = 1$, `starBasisMatrix w_x` is invertible with inverse `starBasisInvMatrix w_x`.
-/
theorem isUnit_det_starBasisMatrix {N : ℕ} [NeZero N] {w_x : Fin N → ℝ} (hw₀ : w_x 0 = 1) :
    IsUnit (starBasisMatrix w_x).det ∧
    (starBasisMatrix w_x)⁻¹ = starBasisInvMatrix w_x :=
  let hmul := starBasisMatrix_mul_inv hw₀
  ⟨Matrix.isUnit_det_of_right_inverse hmul, Matrix.inv_eq_right_inv hmul⟩

/-- **Star-topology theorem**: `synthesizedAdjacency (starBasisMatrix w_x) μ` has zero off-diagonal
entries in every non-hub column $j \neq 0$ ($i \neq j$). -/
theorem synthesizedAdjacency_starBasisMatrix_leaf_zero {N : ℕ} [NeZero N]
    {w_x μ : Fin N → ℝ} (hw₀ : w_x 0 = 1)
    {i j : Fin N} (hj : j ≠ 0) (hij : i ≠ j) :
    synthesizedAdjacency (starBasisMatrix w_x) μ i j = 0 := by
  rcases isUnit_det_starBasisMatrix hw₀ with ⟨_, hinv⟩
  rw [synthesizedAdjacency_def, hinv, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : k = j
  · subst hk; simp [starBasisInvMatrix, hj, Matrix.mul_diagonal, starBasisMatrix, hij]
  · simp [starBasisInvMatrix, hj, hk]

/-- Complex-conjugate $2$-hub basis matrix $Q = (w_x, \bar{w}_x, e_3, \dots, e_N) \in
\mathbb{C}^{N \times N}$ ($N \ge 2$, `main.tex:122-125`). -/
@[expose] def twoHubStarBasisMatrix {N : ℕ} (_hN : 2 ≤ N) (w_x : Fin N → ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  fun i j =>
    if j.val = 0 then w_x i
    else if j.val = 1 then star (w_x i)
    else if i = j then 1 else 0

/-- Closed-form inverse $Q^{-1}$ of `twoHubStarBasisMatrix hN w_x` when $w_{x,0} = 1$ and
$\mathrm{Im}(w_{x,1}) \neq 0$. -/
@[expose] noncomputable def twoHubStarBasisInvMatrix {N : ℕ} (hN : 2 ≤ N)
    (w_x : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  let z : ℂ := w_x ⟨1, by omega⟩
  let d : ℂ := star z - z
  let c₀ : ℂ := star z / d
  let c₁ : ℂ := -1 / d
  let d₀ : ℂ := -z / d
  let d₁ : ℂ := 1 / d
  fun i j =>
    if j.val = 0 then
      if i.val = 0 then c₀ else if i.val = 1 then d₀ else -(w_x i * c₀ + star (w_x i) * d₀)
    else if j.val = 1 then
      if i.val = 0 then c₁ else if i.val = 1 then d₁ else -(w_x i * c₁ + star (w_x i) * d₁)
    else if i = j then 1 else 0

private theorem twoHubStar_dot_col {N : ℕ} (hN : 2 ≤ N) (w_x : Fin N → ℂ)
    (i : Fin N) (a b : ℂ) :
    (∑ k : Fin N, twoHubStarBasisMatrix hN w_x i k *
      (if k.val = 0 then a else if k.val = 1 then b else -(w_x k * a + star (w_x k) * b))) =
      if i.val = 0 ∨ i.val = 1 then w_x i * a + star (w_x i) * b else 0 := by
  let e0 : Fin N := ⟨0, by omega⟩; let e1 : Fin N := ⟨1, by omega⟩
  have he01 : e0 ≠ e1 := by intro h; have := congrArg Fin.val h; simp [e0, e1] at this
  have hterm : ∀ k : Fin N, k ≠ e0 → k ≠ e1 →
      twoHubStarBasisMatrix hN w_x i k *
        (if k.val = 0 then a else if k.val = 1 then b else -(w_x k * a + star (w_x k) * b)) =
      if k = i then -(w_x i * a + star (w_x i) * b) else 0 := fun k hk0 hk1 => by
    have hk0v : k.val ≠ 0 := fun h => hk0 (Fin.ext h)
    have hk1v : k.val ≠ 1 := fun h => hk1 (Fin.ext h)
    by_cases hki : k = i
    · subst hki; simp [twoHubStarBasisMatrix, hk0v, hk1v]
    · simp [twoHubStarBasisMatrix, hk0v, hk1v, Ne.symm hki, hki]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e0),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨he01.symm, Finset.mem_univ e1⟩)]
  have hrest :
      (∑ k ∈ (Finset.univ.erase e0).erase e1,
        twoHubStarBasisMatrix hN w_x i k *
          (if k.val = 0 then a else if k.val = 1 then b
            else -(w_x k * a + star (w_x k) * b))) =
        if i.val = 0 ∨ i.val = 1 then 0 else -(w_x i * a + star (w_x i) * b) := by
    by_cases hi : i.val = 0 ∨ i.val = 1
    · simp only [hi, ↓reduceIte]; refine Finset.sum_eq_zero fun k hk => ?_
      have hk0 : k ≠ e0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
      have hk1 : k ≠ e1 := Finset.ne_of_mem_erase hk
      have hki : k ≠ i := fun h => by
        subst h; rcases hi with h0 | h1
        · exact hk0 (Fin.ext h0)
        · exact hk1 (Fin.ext h1)
      rw [hterm k hk0 hk1]; simp [hki]
    · simp only [hi, ↓reduceIte]
      refine (Finset.sum_eq_single i (fun k hk hki => ?_) fun hm => ?_).trans ?_
      · rw [hterm k (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk))
          (Finset.ne_of_mem_erase hk)]
        simp [hki]
      · exact absurd (Finset.mem_erase.mpr ⟨fun h => hi (Or.inr (congrArg Fin.val h)),
          Finset.mem_erase.mpr ⟨fun h => hi (Or.inl (congrArg Fin.val h)), Finset.mem_univ i⟩⟩) hm
      · rw [hterm i (fun h => hi (Or.inl (congrArg Fin.val h)))
          (fun h => hi (Or.inr (congrArg Fin.val h)))]; simp
  rw [hrest]; simp only [twoHubStarBasisMatrix, e0, e1, ↓reduceIte, Nat.one_ne_zero]
  by_cases hi : i.val = 0 ∨ i.val = 1 <;> simp [hi]

/-- `twoHubStarBasisMatrix hN w_x * twoHubStarBasisInvMatrix hN w_x = 1` whenever $w_{x,0} = 1$
and $\mathrm{Im}(w_{x,1}) \neq 0$. -/
theorem twoHubStarBasisMatrix_mul_inv {N : ℕ} (hN : 2 ≤ N) {w_x : Fin N → ℂ}
    (hw₀ : w_x ⟨0, by omega⟩ = 1) (hw₁ : (w_x ⟨1, by omega⟩).im ≠ 0) :
    twoHubStarBasisMatrix hN w_x * twoHubStarBasisInvMatrix hN w_x = 1 := by
  let e0 : Fin N := ⟨0, by omega⟩; let e1 : Fin N := ⟨1, by omega⟩
  let z : ℂ := w_x ⟨1, by omega⟩; let d : ℂ := star z - z
  have hd_ne : d ≠ 0 := fun h0 => hw₁ (Complex.conj_eq_iff_im.mp (by
    rw [← Complex.star_def]; exact sub_eq_zero.mp h0))
  have he01 : e0 ≠ e1 := by intro h; have := congrArg Fin.val h; simp [e0, e1] at this
  ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hj0 : j.val = 0
  · have hcol : ∀ k : Fin N, twoHubStarBasisInvMatrix hN w_x k j =
        if k.val = 0 then star z / d else if k.val = 1 then -z / d
        else -(w_x k * (star z / d) + star (w_x k) * (-z / d)) := fun k => by
      simp [twoHubStarBasisInvMatrix, hj0, z, d]
    simp_rw [hcol]; rw [twoHubStar_dot_col hN w_x i (star z / d) (-z / d)]
    have hj_eq : j = e0 := Fin.ext hj0; subst hj_eq
    by_cases hi0 : i.val = 0
    · have hi_eq : i = e0 := Fin.ext hi0; subst hi_eq
      simp [e0, hw₀]; field_simp [hd_ne]
      dsimp only [d]; simp only [Complex.star_def]; ring
    · by_cases hi1 : i.val = 1
      · have hi_eq : i = e1 := Fin.ext hi1; subst hi_eq
        simp [e0, e1, he01.symm, z]; field_simp [hd_ne]; ring
      · simp [hi0, hi1, show i ≠ e0 from fun h => hi0 (congrArg Fin.val h)]
  · by_cases hj1 : j.val = 1
    · have hcol : ∀ k : Fin N, twoHubStarBasisInvMatrix hN w_x k j =
          if k.val = 0 then -1 / d else if k.val = 1 then 1 / d
          else -(w_x k * (-1 / d) + star (w_x k) * (1 / d)) := fun k => by
        simp [twoHubStarBasisInvMatrix, hj1, d, z]
      simp_rw [hcol]; rw [twoHubStar_dot_col hN w_x i (-1 / d) (1 / d)]
      have hj_eq : j = e1 := Fin.ext hj1; subst hj_eq
      by_cases hi0 : i.val = 0
      · have hi_eq : i = e0 := Fin.ext hi0; subst hi_eq
        simp [e0, e1, he01, hw₀]; field_simp [hd_ne]; ring
      · by_cases hi1 : i.val = 1
        · have hi_eq : i = e1 := Fin.ext hi1; subst hi_eq
          simp [e1]; field_simp [hd_ne]
          dsimp only [d, z]; simp only [Complex.star_def]; ring
        · simp [hi0, hi1, show i ≠ e1 from fun h => hi1 (congrArg Fin.val h)]
    · rw [Finset.sum_eq_single j]
      · simp [twoHubStarBasisMatrix, twoHubStarBasisInvMatrix, hj0, hj1]
      · intro k _ hkj; simp [twoHubStarBasisInvMatrix, hj0, hj1, hkj]
      · intro hmem; exact absurd (Finset.mem_univ j) hmem

/-- When $w_{x,0} = 1$ and $\mathrm{Im}(w_{x,1}) \neq 0$, `twoHubStarBasisMatrix hN w_x` is
invertible with nonsingular inverse `twoHubStarBasisInvMatrix hN w_x`. -/
theorem isUnit_det_twoHubStarBasisMatrix {N : ℕ} (hN : 2 ≤ N) {w_x : Fin N → ℂ}
    (hw₀ : w_x ⟨0, by omega⟩ = 1) (hw₁ : (w_x ⟨1, by omega⟩).im ≠ 0) :
    IsUnit (twoHubStarBasisMatrix hN w_x).det ∧
    (twoHubStarBasisMatrix hN w_x)⁻¹ = twoHubStarBasisInvMatrix hN w_x :=
  let hmul := twoHubStarBasisMatrix_mul_inv hN hw₀ hw₁
  ⟨Matrix.isUnit_det_of_right_inverse hmul, Matrix.inv_eq_right_inv hmul⟩

/-- **Reality and $2$-hub star-topology theorem (`main.tex:122-125, 257-260`)**. -/
theorem synthesizedAdjacency_twoHubStar_real_and_leaf_zero {N : ℕ} (hN : 2 ≤ N)
    {w_x μ : Fin N → ℂ}
    (hw₀ : w_x ⟨0, by omega⟩ = 1) (hw₁ : (w_x ⟨1, by omega⟩).im ≠ 0)
    (hμ01 : μ ⟨1, by omega⟩ = star (μ ⟨0, by omega⟩))
    (hμ_real : ∀ j : Fin N, 2 ≤ j.val → (μ j).im = 0) :
    (∀ i j : Fin N, (synthesizedAdjacency (twoHubStarBasisMatrix hN w_x) μ i j).im = 0) ∧
    (∀ i j : Fin N, 2 ≤ j.val → i ≠ j →
      synthesizedAdjacency (twoHubStarBasisMatrix hN w_x) μ i j = 0) := by
  rcases isUnit_det_twoHubStarBasisMatrix hN hw₀ hw₁ with ⟨hunit, hinv⟩
  refine ⟨?_, ?_⟩
  · refine synthesizedAdjacency_im_eq_zero_of_conjPair hN (twoHubStarBasisMatrix hN w_x) μ hunit
      (fun i => by simp [twoHubStarBasisMatrix])
      (fun i j hj => by
        have hj0 : j.val ≠ 0 := by omega
        have hj1 : j.val ≠ 1 := by omega
        by_cases hij : i = j <;> simp [twoHubStarBasisMatrix, hj0, hj1, hij])
      hμ01 hμ_real
  · intro i j hj hij
    have hj0 : j.val ≠ 0 := by omega
    have hj1 : j.val ≠ 1 := by omega
    rw [synthesizedAdjacency_def, hinv, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k = j
    · subst hk; simp [twoHubStarBasisInvMatrix, hj0, hj1, Matrix.mul_diagonal,
        twoHubStarBasisMatrix, hij]
    · simp [twoHubStarBasisInvMatrix, hj0, hj1, hk]

/-! ## Section 3: Synchronization and Multi-Node Assignment (`§3.1`, `main.tex:748-759`) -/

/-- Diagonal $N \times N$ effective reference matrix $b_0 I_N$ embedding a single-node reference
oscillator $(X_0, Y_0)$ across all $N$ plant nodes (`§3.1`, Figs. 4–5). -/
@[expose] def singleNodeRefMatrix (N : ℕ) (b₀ : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal (fun _ => b₀)

theorem singleNodeRefMatrix_def (N : ℕ) (b₀ : ℝ) :
    singleNodeRefMatrix N b₀ = Matrix.diagonal (fun _ => b₀) := rfl

/-- Replicating any trajectory $(X_0, Y_0)$ of a single-node reference oscillator with self-weight
$b_0$ across $N$ nodes yields an exact solution of `IsStaticNetworkSolution` with
`singleNodeRefMatrix N b₀`. -/
theorem isStaticNetworkSolution_replicate_singleNode (N : ℕ)
    (S : ℝ → ℝ) (α_r β ε b₀ : ℝ) (X₀ Y₀ : ℝ → ℝ) (U : Set ℝ)
    (hX₀ : ∀ t ∈ U,
      HasDerivAt X₀ (-X₀ t - Y₀ t + S (α_r * X₀ t + β * (b₀ * X₀ t))) t ∧
      HasDerivAt Y₀ (ε * (X₀ t - Y₀ t)) t) :
    IsStaticNetworkSolution S α_r β ε (singleNodeRefMatrix N b₀)
      (fun t _ => X₀ t) (fun t _ => Y₀ t) U := by
  intro t ht i
  rcases hX₀ t ht with ⟨hfast, hslow⟩
  refine ⟨?_, hslow⟩
  convert hfast using 2
  simp [staticFastRHS_def, staticFastInput_def, singleNodeRefMatrix, Matrix.diagonal]

/-- **Pairwise plant synchronization bound (`§3.1`)**: $|x_i - x_j| \le \varepsilon_i +
\varepsilon_j$. -/
theorem pairwise_plant_sync_bound {N : ℕ} (X₀ : ℝ) (x : Fin N → ℝ)
    {ε_err : Fin N → ℝ}
    (herr : ∀ i : Fin N, |X₀ - x i| ≤ ε_err i) (i j : Fin N) :
    |x i - x j| ≤ ε_err i + ε_err j := by
  have hsplit : x i - x j = -(X₀ - x i) + (X₀ - x j) := by ring
  rw [hsplit]
  calc |-(X₀ - x i) + (X₀ - x j)|
    _ ≤ |-(X₀ - x i)| + |X₀ - x j| := abs_add_le _ _
    _ = |X₀ - x i| + |X₀ - x j| := by rw [abs_neg]
    _ ≤ ε_err i + ε_err j := add_le_add (herr i) (herr j)

/-- General assignment error coordinate $\tilde{x}_i = X_{\sigma(i)} - x_i$ between an $N$-node
plant and an $M$-node reference (`main.tex:757-759`). -/
@[expose] def assignedErrorCoord {N M : ℕ} (σ : Fin N → Fin M)
    (X : Fin M → ℝ) (x : Fin N → ℝ) (i : Fin N) : ℝ :=
  X (σ i) - x i

@[simp]
theorem assignedErrorCoord_apply {N M : ℕ} (σ : Fin N → Fin M)
    (X : Fin M → ℝ) (x : Fin N → ℝ) (i : Fin N) :
    assignedErrorCoord σ X x i = X (σ i) - x i := rfl

/-- When $X$ is synchronized along $\sigma$ ($X(\sigma(i)) = X_0$ for all $i$, e.g., constant
$\sigma$), `assignedErrorCoord σ X x` equals `errorCoord (fun _ => X₀) x`. -/
theorem assignedErrorCoord_eq_errorCoord_replicate {N M : ℕ} (σ : Fin N → Fin M)
    (X : Fin M → ℝ) (x : Fin N → ℝ) {X₀ : ℝ}
    (hsync : ∀ i : Fin N, X (σ i) = X₀) (i : Fin N) :
    assignedErrorCoord σ X x i = errorCoord (fun _ : Fin N => X₀) x i := by
  simp [assignedErrorCoord, errorCoord_apply, hsync i]

/-- For a single-node reference ($M = 1$), any assignment $\sigma : \mathrm{Fin}\,N \to
\mathrm{Fin}\,1$ reduces `assignedErrorCoord σ X x` to `errorCoord (fun _ => X 0) x`. -/
theorem assignedErrorCoord_finOne_eq {N : ℕ} (σ : Fin N → Fin 1)
    (X : Fin 1 → ℝ) (x : Fin N → ℝ) (i : Fin N) :
    assignedErrorCoord σ X x i = errorCoord (fun _ : Fin N => X 0) x i :=
  assignedErrorCoord_eq_errorCoord_replicate σ X x (fun j => by rw [Fin.eq_zero (σ j)]) i

/-- Pulling back a `singleNodeRefMatrix M b₀` reference solution along $\sigma : \mathrm{Fin}\,N
\to \mathrm{Fin}\,M$ gives an $N$-node solution with `singleNodeRefMatrix N b₀`. -/
theorem isStaticNetworkSolution_pullback_singleNodeRefMatrix {N M : ℕ}
    (σ : Fin N → Fin M) (S : ℝ → ℝ) (α_r β ε b₀ : ℝ)
    (X Y : ℝ → Fin M → ℝ) (U : Set ℝ)
    (hX : IsStaticNetworkSolution S α_r β ε (singleNodeRefMatrix M b₀) X Y U) :
    IsStaticNetworkSolution S α_r β ε (singleNodeRefMatrix N b₀)
      (fun t i => X t (σ i)) (fun t i => Y t (σ i)) U := by
  intro t ht i
  rcases hX t ht (σ i) with ⟨hfast, hslow⟩
  refine ⟨hfast.congr_deriv ?_, hslow⟩
  simp [staticFastRHS_def, staticFastInput_def, singleNodeRefMatrix, Matrix.diagonal]

/-- A $1$-node reference solution pulls back along any $\sigma : \mathrm{Fin}\,N \to
\mathrm{Fin}\,1$ to an $N$-node solution with `singleNodeRefMatrix N (B_r 0 0)`. -/
theorem isStaticNetworkSolution_finOne_pullback {N : ℕ} (σ : Fin N → Fin 1)
    (S : ℝ → ℝ) (α_r β ε : ℝ) (B_r : Matrix (Fin 1) (Fin 1) ℝ)
    (X Y : ℝ → Fin 1 → ℝ) (U : Set ℝ)
    (hX : IsStaticNetworkSolution S α_r β ε B_r X Y U) :
    IsStaticNetworkSolution S α_r β ε (singleNodeRefMatrix N (B_r 0 0))
      (fun t i => X t (σ i)) (fun t i => Y t (σ i)) U := by
  have hB : B_r = singleNodeRefMatrix 1 (B_r 0 0) := by
    ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simp [singleNodeRefMatrix, Matrix.diagonal]
  rw [hB] at hX
  exact isStaticNetworkSolution_pullback_singleNodeRefMatrix σ S α_r β ε (B_r 0 0) X Y U hX

/-- Pairwise plant discrepancy along $\sigma$ when $X(\sigma(i)) = X(\sigma(j))$. -/
theorem assignedErrorCoord_pairwise_sync_bound {N M : ℕ} (σ : Fin N → Fin M)
    (X : Fin M → ℝ) (x : Fin N → ℝ) {i j : Fin N} (heq : X (σ i) = X (σ j)) :
    |x i - x j| ≤ |assignedErrorCoord σ X x i| + |assignedErrorCoord σ X x j| := by
  have hsplit : x i - x j = -(X (σ i) - x i) + (X (σ j) - x j) := by rw [heq]; ring
  rw [hsplit]
  calc |-(X (σ i) - x i) + (X (σ j) - x j)|
    _ ≤ |-(X (σ i) - x i)| + |X (σ j) - x j| := abs_add_le _ _
    _ = |assignedErrorCoord σ X x i| + |assignedErrorCoord σ X x j| := by rw [abs_neg]; rfl

/-! ## Section 4: Entrywise Time-Varying Adjacency Matrices (`main.tex:312, 1220`) -/

/-- Entrywise sinusoidally modulated adjacency matrix
$A_{ij}(t) = \bar{A}_{ij} \left(1 + \frac{1}{5} \sin(\omega_{ij} t)\right)$ (`main.tex:312, 1220`).
-/
@[expose] noncomputable def timeVaryingAdjacency {N : ℕ} (A_bar : Matrix (Fin N) (Fin N) ℝ)
    (ω : Fin N → Fin N → ℝ) (t : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j => A_bar i j * (1 + (1 / 5 : ℝ) * Real.sin (ω i j * t))

theorem timeVaryingAdjacency_apply {N : ℕ} (A_bar : Matrix (Fin N) (Fin N) ℝ)
    (ω : Fin N → Fin N → ℝ) (t : ℝ) (i j : Fin N) :
    timeVaryingAdjacency A_bar ω t i j =
      A_bar i j * (1 + (1 / 5 : ℝ) * Real.sin (ω i j * t)) := rfl

/-- Uniform entrywise perturbation and sign-preserving bounds for `timeVaryingAdjacency`. -/
theorem timeVaryingAdjacency_bounds {N : ℕ} (A_bar : Matrix (Fin N) (Fin N) ℝ)
    (ω : Fin N → Fin N → ℝ) (t : ℝ) (i j : Fin N) :
    |timeVaryingAdjacency A_bar ω t i j - A_bar i j| ≤ |A_bar i j| / 5 ∧
    (0 ≤ A_bar i j →
      (4 / 5 : ℝ) * A_bar i j ≤ timeVaryingAdjacency A_bar ω t i j ∧
      timeVaryingAdjacency A_bar ω t i j ≤ (6 / 5 : ℝ) * A_bar i j) := by
  have hs := Real.abs_sin_le_one (ω i j * t)
  have hs_lo := Real.neg_one_le_sin (ω i j * t)
  have hs_hi := Real.sin_le_one (ω i j * t)
  refine ⟨?_, fun hnn => ?_⟩
  · have hdiff : timeVaryingAdjacency A_bar ω t i j - A_bar i j =
        A_bar i j * ((1 / 5 : ℝ) * Real.sin (ω i j * t)) := by
      rw [timeVaryingAdjacency_apply]; ring
    rw [hdiff, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 5)]
    nlinarith [abs_nonneg (A_bar i j)]
  · rw [timeVaryingAdjacency_apply]; constructor <;> nlinarith

/-- Time derivative of `timeVaryingAdjacency` and uniform derivative bound when `|ω i j| ≤ 1`. -/
theorem hasDerivAt_timeVaryingAdjacency_and_bound {N : ℕ} (A_bar : Matrix (Fin N) (Fin N) ℝ)
    (ω : Fin N → Fin N → ℝ) (t : ℝ) (i j : Fin N) :
    HasDerivAt (fun s => timeVaryingAdjacency A_bar ω s i j)
      (A_bar i j * ((1 / 5 : ℝ) * ω i j * Real.cos (ω i j * t))) t ∧
    (|ω i j| ≤ 1 →
      |A_bar i j * ((1 / 5 : ℝ) * ω i j * Real.cos (ω i j * t))| ≤ |A_bar i j| / 5) := by
  refine ⟨?_, fun hω => ?_⟩
  · have hlin : HasDerivAt (fun s : ℝ => ω i j * s) (ω i j) t := by
      simpa using (hasDerivAt_id t).const_mul (ω i j)
    exact ((hlin.sin.const_mul (1 / 5 : ℝ)).const_add 1).const_mul (A_bar i j) |>.congr_deriv
      (by ring)
  · have hprod : |(1 / 5 : ℝ) * ω i j * Real.cos (ω i j * t)| ≤ (1 / 5 : ℝ) := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 5), mul_assoc]
      exact mul_le_of_le_one_right (by norm_num)
        ((mul_le_mul_of_nonneg_right hω (abs_nonneg _)).trans
          (by simpa using Real.abs_cos_le_one (ω i j * t)))
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hprod (abs_nonneg _)).trans_eq (by ring)

/-- **Time-varying cancellation identities (`main.tex:312, 1220`)**: for time-varying
$A_p(t), A_r(t)$, both `closedLoopPlantInput` and `coevPlantInput` preserve the `forcingTerm`
decomposition. -/
theorem timeVarying_sigmoidArgDiff_eq_forcingTerm_sub {N : ℕ} (α_r α_p β_r β_p : ℝ)
    (A_p A_r : ℝ → Matrix (Fin N) (Fin N) ℝ)
    (X x u a : ℝ → Fin N → ℝ) (x_c : ℝ → ℝ) (t : ℝ) (i : Fin N) :
    (staticFastInput α_r β_r (A_r t) (X t) i -
        closedLoopPlantInput α_p β_p (A_p t) (x t) (u t) i =
      forcingTerm α_r α_p β_r β_p (A_p t) (A_r t) (x t) (errorCoord (X t) (x t)) i - u t i) ∧
    (staticFastInput α_r β_r (A_r t) (X t) i -
        coevPlantInput α_p β_p (A_p t) (x t) (a t) (x_c t) i =
      forcingTerm α_r α_p β_r β_p (A_p t) (A_r t) (x t) (errorCoord (X t) (x t)) i -
        a t i * x_c t) := by
  refine ⟨sigmoidArgDiff_eq_forcingTerm_sub α_r α_p β_r β_p (A_p t) (A_r t) (X t) (x t) (u t) i,
    ?_⟩
  rw [coevPlantInput_def, ← sub_sub, staticFastInput_ref_sub_plant_eq_forcingTerm]

/-! ## Section 5: Parameter Mismatch Sensitivity (`main.tex:312`, Fig. 2(d)) -/

/-- **Reference-parameter mismatch bound for $F_i$ (`main.tex:312`, Fig. 2(d))**. -/
theorem abs_forcingTerm_refMismatch_le {N : ℕ} (α_r α_r' α_p β_r β_r' β_p ζ : ℝ)
    (hα : |α_r' - α_r| ≤ ζ) (hβ : |β_r' - β_r| ≤ ζ)
    (A_p A_r A_r' : Matrix (Fin N) (Fin N) ℝ)
    (hA : ∀ l j : Fin N, |A_r' l j - A_r l j| ≤ ζ)
    (X x : Fin N → ℝ) (i : Fin N) :
    |forcingTerm α_r' α_p β_r' β_p A_p A_r' x (errorCoord X x) i -
      forcingTerm α_r α_p β_r β_p A_p A_r x (errorCoord X x) i| ≤
      ζ * (|X i| + ∑ j : Fin N, (|β_r| + |A_r i j| + ζ) * |X j|) := by
  have hζ : 0 ≤ ζ := (abs_nonneg _).trans hα
  have hdiff :
      forcingTerm α_r' α_p β_r' β_p A_p A_r' x (errorCoord X x) i -
        forcingTerm α_r α_p β_r β_p A_p A_r x (errorCoord X x) i =
        (α_r' - α_r) * X i + ∑ j : Fin N, (β_r' * A_r' i j - β_r * A_r i j) * X j := by
    rw [← staticFastInput_ref_sub_plant_eq_forcingTerm,
      ← staticFastInput_ref_sub_plant_eq_forcingTerm]
    simp only [staticFastInput_def, Finset.mul_sum]
    have hsum :
        (∑ j : Fin N, β_r' * (A_r' i j * X j)) - (∑ j : Fin N, β_r * (A_r i j * X j)) =
          ∑ j : Fin N, (β_r' * A_r' i j - β_r * A_r i j) * X j := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
    linarith
  have hterm : ∀ j : Fin N,
      |(β_r' * A_r' i j - β_r * A_r i j) * X j| ≤
        ζ * ((|β_r| + |A_r i j| + ζ) * |X j|) := fun j => by
    have hsplit : β_r' * A_r' i j - β_r * A_r i j =
        (β_r' - β_r) * (A_r' i j - A_r i j) + (β_r' - β_r) * A_r i j +
          β_r * (A_r' i j - A_r i j) := by ring
    have hcoeff : |β_r' * A_r' i j - β_r * A_r i j| ≤ ζ * (|β_r| + |A_r i j| + ζ) := by
      rw [hsplit]
      calc |(β_r' - β_r) * (A_r' i j - A_r i j) + (β_r' - β_r) * A_r i j +
              β_r * (A_r' i j - A_r i j)|
        _ ≤ |β_r' - β_r| * |A_r' i j - A_r i j| + |β_r' - β_r| * |A_r i j| +
              |β_r| * |A_r' i j - A_r i j| := by
            have h1 := abs_add_le ((β_r' - β_r) * (A_r' i j - A_r i j) +
              (β_r' - β_r) * A_r i j) (β_r * (A_r' i j - A_r i j))
            have h2 := abs_add_le ((β_r' - β_r) * (A_r' i j - A_r i j)) ((β_r' - β_r) * A_r i j)
            simp only [abs_mul] at h1 h2; linarith
        _ ≤ ζ * ζ + ζ * |A_r i j| + |β_r| * ζ := by gcongr <;> exact hA i j
        _ = ζ * (|β_r| + |A_r i j| + ζ) := by ring
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hcoeff (abs_nonneg _)).trans_eq (by ring)
  rw [hdiff]
  calc |(α_r' - α_r) * X i + ∑ j : Fin N, (β_r' * A_r' i j - β_r * A_r i j) * X j|
    _ ≤ |α_r' - α_r| * |X i| + ∑ j : Fin N, |(β_r' * A_r' i j - β_r * A_r i j) * X j| := by
        rw [← abs_mul]
        exact (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
    _ ≤ ζ * |X i| + ∑ j : Fin N, ζ * ((|β_r| + |A_r i j| + ζ) * |X j|) :=
        add_le_add (mul_le_mul_of_nonneg_right hα (abs_nonneg _))
          (Finset.sum_le_sum fun j _ => hterm j)
    _ = ζ * (|X i| + ∑ j : Fin N, (|β_r| + |A_r i j| + ζ) * |X j|) := by
        rw [← Finset.mul_sum, ← mul_add]

/-- **Co-evolutionary target-coupling mismatch bound**. -/
theorem abs_coevTargetCoupling_refMismatch_le {N : ℕ} {α_r α_r' α_p β_r β_r' β_p δ ζ : ℝ}
    (hδ : 0 < δ) (hα : |α_r' - α_r| ≤ ζ) (hβ : |β_r' - β_r| ≤ ζ)
    (A_p A_r A_r' : Matrix (Fin N) (Fin N) ℝ)
    (hA : ∀ l j : Fin N, |A_r' l j - A_r l j| ≤ ζ)
    (X x : Fin N → ℝ) (x_c : ℝ) (i : Fin N) :
    |coevTargetCoupling δ x_c
        (forcingTerm α_r' α_p β_r' β_p A_p A_r' x (errorCoord X x) i) -
      coevTargetCoupling δ x_c
        (forcingTerm α_r α_p β_r β_p A_p A_r x (errorCoord X x) i)| ≤
      (ζ / δ) * (|X i| + ∑ j : Fin N, (|β_r| + |A_r i j| + ζ) * |X j|) := by
  rw [coevTargetCoupling_sub]
  have hF := abs_forcingTerm_refMismatch_le α_r α_r' α_p β_r β_r' β_p ζ hα hβ
    A_p A_r A_r' hA X x i
  exact (abs_coevTargetCoupling_le (x_c := x_c) hδ hF).trans_eq (by ring)

private theorem closedLoop_pertForcing_deriv_bound {N : ℕ}
    {S : ℝ → ℝ} {S_max α_r α_r' α_p β_r β_r' β_p ε R₀ t₀ : ℝ}
    (hS_bd : ∀ u : ℝ, |S u| ≤ S_max) (hS_nn : 0 ≤ S_max) (hR : 0 ≤ R₀) (hε : 0 < ε)
    (A_p A_r A_r' : Matrix (Fin N) (Fin N) ℝ) (u x y X Y : ℝ → Fin N → ℝ)
    (hsol : IsClosedLoopControlSolution S α_r α_p β_r β_p ε A_p A_r u x y X Y (Ici t₀))
    (hinit : ∀ j : Fin N, |x t₀ j| ≤ R₀ ∧ |y t₀ j| ≤ R₀ ∧ |X t₀ j| ≤ R₀ ∧ |Y t₀ j| ≤ R₀)
    (i : Fin N) :
    ∃ F' : ℝ → ℝ,
      (∀ s ∈ Ici t₀, HasDerivAt
        (fun r => forcingTerm α_r' α_p β_r' β_p A_p A_r' (x r) (errorCoord (X r) (x r)) i)
        (F' s) s) ∧
      (∀ s ∈ Ici t₀, |F' s| ≤ idealForcingDerivBound α_r' α_p β_r' β_p ε S_max R₀ A_p A_r' i) := by
  let X' : ℝ → Fin N → ℝ := fun s j => staticFastRHS S α_r β_r A_r (X s) (Y s) j
  let x' : ℝ → Fin N → ℝ := fun s j => closedLoopPlantFastRHS S α_p β_p A_p (x s) (y s) (u s) j
  let F' : ℝ → ℝ := fun s =>
    α_r' * X' s i + β_r' * ∑ j : Fin N, A_r' i j * X' s j -
      (α_p * x' s i + β_p * ∑ j : Fin N, A_p i j * x' s j)
  have hX'_bd : ∀ s ∈ Ici t₀, ∀ j : Fin N, |X' s j| ≤ oscDerivBound ε S_max R₀ :=
    fun s hs j => (oscillator_uniform_bound hε hS_nn hR (hinit j).2.2.1 (hinit j).2.2.2
      (fun r hr => (hsol r hr j).1) (fun r hr => (hsol r hr j).2.1) (fun _ _ => hS_bd _) hs).2.2
  have hx'_bd : ∀ s ∈ Ici t₀, ∀ j : Fin N, |x' s j| ≤ oscDerivBound ε S_max R₀ :=
    fun s hs j => (oscillator_uniform_bound hε hS_nn hR (hinit j).1 (hinit j).2.1
      (fun r hr => (hsol r hr j).2.2.1) (fun r hr => (hsol r hr j).2.2.2)
      (fun _ _ => hS_bd _) hs).2.2
  refine ⟨F', fun s hs => ?_, fun s hs => ?_⟩
  · have hfn :
        (fun r => forcingTerm α_r' α_p β_r' β_p A_p A_r' (x r) (errorCoord (X r) (x r)) i) =
          fun r => α_r' * X r i + β_r' * ∑ j : Fin N, A_r' i j * X r j -
            (α_p * x r i + β_p * ∑ j : Fin N, A_p i j * x r j) := by
      ext r; simpa [staticFastInput_def] using
        (staticFastInput_ref_sub_plant_eq_forcingTerm α_r' α_p β_r' β_p A_p A_r' (X r) (x r) i).symm
    rw [hfn]
    exact ((((hsol s hs i).1).const_mul α_r').add
      ((HasDerivAt.fun_sum fun j _ => ((hsol s hs j).1).const_mul (A_r' i j)).const_mul β_r')).sub
      ((((hsol s hs i).2.2.1).const_mul α_p).add
        ((HasDerivAt.fun_sum fun j _ => ((hsol s hs j).2.2.1).const_mul (A_p i j)).const_mul β_p))
  · set M := oscDerivBound ε S_max R₀
    have hsumR : |∑ j : Fin N, A_r' i j * X' s j| ≤ ∑ j : Fin N, |A_r' i j| * M :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hX'_bd s hs j) (abs_nonneg _))
    have hsumP : |∑ j : Fin N, A_p i j * x' s j| ≤ ∑ j : Fin N, |A_p i j| * M :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hx'_bd s hs j) (abs_nonneg _))
    have h1 := abs_add_le (α_r' * X' s i) (β_r' * ∑ j : Fin N, A_r' i j * X' s j)
    have h2 := abs_add_le (α_p * x' s i) (β_p * ∑ j : Fin N, A_p i j * x' s j)
    simp only [abs_mul] at h1 h2
    have hsub := abs_sub (α_r' * X' s i + β_r' * ∑ j : Fin N, A_r' i j * X' s j)
      (α_p * x' s i + β_p * ∑ j : Fin N, A_p i j * x' s j)
    have m1 := mul_le_mul_of_nonneg_left (hX'_bd s hs i) (abs_nonneg α_r')
    have m2 := mul_le_mul_of_nonneg_left (hx'_bd s hs i) (abs_nonneg α_p)
    have m3 := mul_le_mul_of_nonneg_left hsumR (abs_nonneg β_r')
    have m4 := mul_le_mul_of_nonneg_left hsumP (abs_nonneg β_p)
    have hs1 :
        ∑ j : Fin N, |β_r'| * (|A_r' i j| * M) = (∑ j : Fin N, |β_r'| * |A_r' i j|) * M := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
    have hs2 :
        ∑ j : Fin N, |β_p| * (|A_p i j| * M) = (∑ j : Fin N, |β_p| * |A_p i j|) * M := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
    have hrew : (|α_r'| + |α_p| + ∑ j : Fin N, (|β_r'| * |A_r' i j| + |β_p| * |A_p i j|)) * M =
        (|α_r'| * M + |β_r'| * ∑ j : Fin N, |A_r' i j| * M) +
          (|α_p| * M + |β_p| * ∑ j : Fin N, |A_p i j| * M) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, add_mul, add_mul, add_mul,
        hs1, hs2]
      ring
    change |α_r' * X' s i + β_r' * ∑ j : Fin N, A_r' i j * X' s j -
        (α_p * x' s i + β_p * ∑ j : Fin N, A_p i j * x' s j)| ≤
      (|α_r'| + |α_p| + ∑ j : Fin N, (|β_r'| * |A_r' i j| + |β_p| * |A_p i j|)) * M
    linarith

/-- **Explicit tracking bound under controller parameter mismatch (`main.tex:312`, Fig. 2(d))**.
-/
theorem prop_u_ideal_mismatch_bound {N : ℕ}
    {S : ℝ → ℝ} {L S_max α_r α_r' α_p β_r β_r' β_p ζ ε R₀ t₀ t₁ : ℝ}
    (hS_lip : ∀ u v : ℝ, |S u - S v| ≤ L * |u - v|) (hL : 0 ≤ L)
    (hS_bd : ∀ u : ℝ, |S u| ≤ S_max) (hS_nn : 0 ≤ S_max) (hR : 0 ≤ R₀)
    (hε : 0 < ε) (ht₁ : t₀ ≤ t₁)
    (hα : |α_r' - α_r| ≤ ζ) (hβ : |β_r' - β_r| ≤ ζ)
    (A_p A_r A_r' : Matrix (Fin N) (Fin N) ℝ)
    (hA : ∀ l j : Fin N, |A_r' l j - A_r l j| ≤ ζ)
    (k : Fin N → ℝ) (i : Fin N) (hk : 0 < k i)
    (u x y X Y : ℝ → Fin N → ℝ)
    (hsol : IsClosedLoopControlSolution S α_r α_p β_r β_p ε A_p A_r u x y X Y (Ici t₀))
    (hu_pert : ∀ s ∈ Ici t₀,
      HasDerivAt (fun r => u r i)
        (adaptiveCouplingRHS (k i)
          (forcingTerm α_r' α_p β_r' β_p A_p A_r' (x s) (errorCoord (X s) (x s)) i)
          (u s i)) s)
    (hinit : ∀ j : Fin N, |x t₀ j| ≤ R₀ ∧ |y t₀ j| ≤ R₀ ∧ |X t₀ j| ≤ R₀ ∧ |Y t₀ j| ≤ R₀)
    {t : ℝ} (ht : t₁ ≤ t) :
    let μ := min 1 (2 * ε)
    let M_state := oscStateBound ε S_max R₀
    let Δ_F := ζ * (1 + ∑ j : Fin N, (|β_r| + |A_r i j| + ζ)) * M_state
    let M_F' := idealForcingDerivBound α_r' α_p β_r' β_p ε S_max R₀ A_p A_r' i
    let F_pert₀ := forcingTerm α_r' α_p β_r' β_p A_p A_r' (x t₀) (errorCoord (X t₀) (x t₀)) i
    let D := L * (Δ_F + |F_pert₀ - u t₀ i| * Real.exp (-(k i * (t₁ - t₀))) + M_F' / k i)
    errorCoord (X t) (x t) i ^ 2 ≤
      2 * errorLyapunov ε (errorCoord (X t₁) (x t₁) i) (errorCoord (Y t₁) (y t₁) i) *
        Real.exp (-(μ * (t - t₁))) + D ^ 2 / μ := by
  intro μ M_state Δ_F M_F' F_pert₀ D
  have hζ : 0 ≤ ζ := (abs_nonneg _).trans hα
  have hΔ_nn : 0 ≤ Δ_F := by
    have : 0 ≤ ∑ j : Fin N, (|β_r| + |A_r i j| + ζ) :=
      Finset.sum_nonneg fun j _ => by positivity
    have := oscStateBound_nonneg ε S_max R₀; dsimp [Δ_F]; positivity
  have hMF'_nn : 0 ≤ M_F' := idealForcingDerivBound_nonneg hS_nn α_r' α_p β_r' β_p ε R₀ A_p A_r' i
  have hD_nn : 0 ≤ D := by dsimp [D]; positivity
  have herr := isErrorControlSolution_of_isClosedLoopControlSolution S α_r α_p β_r β_p ε
    A_p A_r u x y X Y (Ici t₀) hsol
  obtain ⟨F', hFd, hF'bd⟩ := closedLoop_pertForcing_deriv_bound hS_bd hS_nn hR hε
    A_p A_r A_r' u x y X Y hsol hinit i
  let d : ℝ → ℝ := fun s =>
    S (staticFastInput α_r β_r A_r (X s) i) - S (closedLoopPlantInput α_p β_p A_p (x s) (u s) i)
  have heX_forced : ∀ s ∈ Ici t₁,
      HasDerivAt (fun r => errorCoord (X r) (x r) i)
        (-errorCoord (X s) (x s) i - errorCoord (Y s) (y s) i + d s) s := fun s hs => by
    convert (herr s (ht₁.trans hs) i).1 using 1; simp only [errorFastRHS_def, d]; ring
  have heY_forced : ∀ s ∈ Ici t₁,
      HasDerivAt (fun r => errorCoord (Y r) (y r) i)
        (ε * (errorCoord (X s) (x s) i - errorCoord (Y s) (y s) i)) s :=
    fun s hs => (herr s (ht₁.trans hs) i).2
  have hd_bd : ∀ s ∈ Ici t₁, |d s| ≤ D := fun s hs => by
    have hs0 : t₀ ≤ s := ht₁.trans hs
    have hX_bd : ∀ j : Fin N, |X s j| ≤ M_state := fun j =>
      (oscillator_uniform_bound hε hS_nn hR (hinit j).2.2.1 (hinit j).2.2.2
        (fun r hr => (hsol r hr j).1) (fun r hr => (hsol r hr j).2.1)
        (fun _ _ => hS_bd _) hs0).1
    have h2 : |X s i| + ∑ j : Fin N, (|β_r| + |A_r i j| + ζ) * |X s j| ≤
        (1 + ∑ j : Fin N, (|β_r| + |A_r i j| + ζ)) * M_state := by
      calc |X s i| + ∑ j : Fin N, (|β_r| + |A_r i j| + ζ) * |X s j|
        _ ≤ M_state + ∑ j : Fin N, (|β_r| + |A_r i j| + ζ) * M_state := add_le_add (hX_bd i)
            (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hX_bd j) (by positivity))
        _ = (1 + ∑ j : Fin N, (|β_r| + |A_r i j| + ζ)) * M_state := by rw [← Finset.sum_mul]; ring
    let F_nom := forcingTerm α_r α_p β_r β_p A_p A_r (x s) (errorCoord (X s) (x s)) i
    let F_pert := forcingTerm α_r' α_p β_r' β_p A_p A_r' (x s) (errorCoord (X s) (x s)) i
    have hmismatch : |F_nom - F_pert| ≤ Δ_F := by
      rw [abs_sub_comm]
      exact (abs_forcingTerm_refMismatch_le α_r α_r' α_p β_r β_r' β_p ζ hα hβ A_p A_r A_r' hA
        (X s) (x s) i).trans ((mul_le_mul_of_nonneg_left h2 hζ).trans_eq (by dsimp [Δ_F]; ring))
    have htrack := (adaptiveCoupling_error_bound hk hMF'_nn hFd hF'bd hu_pert hs0).2
    have hexp_mono : Real.exp (-(k i * (s - t₀))) ≤ Real.exp (-(k i * (t₁ - t₀))) :=
      Real.exp_le_exp.mpr (by nlinarith [hk, mem_Ici.mp hs])
    have htrack_t1 : |F_pert - u s i| ≤
        |F_pert₀ - u t₀ i| * Real.exp (-(k i * (t₁ - t₀))) + M_F' / k i :=
      htrack.trans (by gcongr)
    have htri : |F_nom - u s i| ≤
        Δ_F + |F_pert₀ - u t₀ i| * Real.exp (-(k i * (t₁ - t₀))) + M_F' / k i := by
      rw [show F_nom - u s i = (F_nom - F_pert) + (F_pert - u s i) by ring]
      linarith [abs_add_le (F_nom - F_pert) (F_pert - u s i)]
    exact (abs_ideal_nonlinearMismatch_le hS_lip α_r α_p β_r β_p A_p A_r (X s) (x s) (u s) i).trans
      (mul_le_mul_of_nonneg_left htri hL)
  exact (forcedError_lyapunov_bound hε hD_nn heX_forced heY_forced hd_bd ht).2

/-- **Asymptotic `Filter.limsup` mismatch floor (`main.tex:312`, Fig. 2(d))**. -/
theorem prop_u_ideal_mismatch_limsup_le {N : ℕ}
    {S : ℝ → ℝ} {L S_max α_r α_r' α_p β_r β_r' β_p ζ ε R₀ t₀ : ℝ}
    (hS_lip : ∀ u v : ℝ, |S u - S v| ≤ L * |u - v|) (hL : 0 ≤ L)
    (hS_bd : ∀ u : ℝ, |S u| ≤ S_max) (hS_nn : 0 ≤ S_max) (hR : 0 ≤ R₀) (hε : 0 < ε)
    (hα : |α_r' - α_r| ≤ ζ) (hβ : |β_r' - β_r| ≤ ζ)
    (A_p A_r A_r' : Matrix (Fin N) (Fin N) ℝ)
    (hA : ∀ l j : Fin N, |A_r' l j - A_r l j| ≤ ζ)
    (k : Fin N → ℝ) (i : Fin N) (hk : 0 < k i)
    (u x y X Y : ℝ → Fin N → ℝ)
    (hsol : IsClosedLoopControlSolution S α_r α_p β_r β_p ε A_p A_r u x y X Y (Ici t₀))
    (hu_pert : ∀ s ∈ Ici t₀,
      HasDerivAt (fun r => u r i)
        (adaptiveCouplingRHS (k i)
          (forcingTerm α_r' α_p β_r' β_p A_p A_r' (x s) (errorCoord (X s) (x s)) i)
          (u s i)) s)
    (hinit : ∀ j : Fin N, |x t₀ j| ≤ R₀ ∧ |y t₀ j| ≤ R₀ ∧ |X t₀ j| ≤ R₀ ∧ |Y t₀ j| ≤ R₀) :
    let Δ_F := ζ * (1 + ∑ j : Fin N, (|β_r| + |A_r i j| + ζ)) * oscStateBound ε S_max R₀
    0 ≤ Filter.limsup (fun t => |errorCoord (X t) (x t) i|) atTop ∧
    Filter.limsup (fun t => |errorCoord (X t) (x t) i|) atTop ≤
      (L * Δ_F) / Real.sqrt (min 1 (2 * ε)) +
        idealTrackingConst L α_r' α_p β_r' β_p ε S_max R₀ A_p A_r' i / k i := by
  intro Δ_F
  have hζ : 0 ≤ ζ := (abs_nonneg _).trans hα
  have hΔ_nn : 0 ≤ Δ_F := by
    have : 0 ≤ ∑ j : Fin N, (|β_r| + |A_r i j| + ζ) :=
      Finset.sum_nonneg fun j _ => by positivity
    have := oscStateBound_nonneg ε S_max R₀; dsimp [Δ_F]; positivity
  have hμ : 0 < min 1 (2 * ε) := lt_min zero_lt_one (by positivity)
  have hMF'_nn := idealForcingDerivBound_nonneg hS_nn α_r' α_p β_r' β_p ε R₀ A_p A_r' i
  refine limsup_nonneg_le_of_eventually_le_add (fun _ => abs_nonneg _) fun η hη => ?_
  have hev := eventually_abs_le_of_two_stage_exp_offset hμ hk hL (mul_nonneg hL hΔ_nn)
    (abs_nonneg _) hMF'_nn hη
    (V := fun s => errorLyapunov ε (errorCoord (X s) (x s) i) (errorCoord (Y s) (y s) i))
    fun t₁ ht₁ t ht => by
      have hp := prop_u_ideal_mismatch_bound hS_lip hL hS_bd hS_nn hR hε ht₁
        hα hβ A_p A_r A_r' hA k i hk u x y X Y hsol hu_pert hinit ht
      refine hp.trans_eq ?_; congr 2; ring
  filter_upwards [hev] with t ht
  convert ht using 1; rw [idealTrackingConst_def]; ring

/-! ## Section 6: Intended-Domain Joint Non-Vacuity (`N = 5` Benchmark & Families) -/

/-- Concrete 5-node rhythmic profile eigenvector
$w_x = (1, 1/2, 3/4, 2/5, 4/5) \in \mathbb{R}^5$. -/
@[expose] noncomputable def benchmarkProfile5 : Fin 5 → ℝ :=
  ![1, 1 / 2, 3 / 4, 2 / 5, 4 / 5]

/-- Concrete 5-node eigenvalue spectrum $\mu = (2, 1, 1, 1, 1) \in \mathbb{R}^5$. -/
@[expose] def benchmarkSpectrum5 : Fin 5 → ℝ :=
  ![2, 1, 1, 1, 1]

private theorem benchmark5_star_eig_and_ne :
    let Q := starBasisMatrix benchmarkProfile5
    let A_star := synthesizedAdjacency Q benchmarkSpectrum5
    let A_plant : Matrix (Fin 5) (Fin 5) ℝ := 1
    IsUnit Q.det ∧
    A_star *ᵥ benchmarkProfile5 = (2 : ℝ) • benchmarkProfile5 ∧
    A_plant ≠ A_star := by
  intro Q A_star A_plant
  have hw₀ : benchmarkProfile5 0 = 1 := by simp [benchmarkProfile5]
  have hQunit : IsUnit Q.det := (isUnit_det_starBasisMatrix hw₀).1
  have hcol0 : (fun i : Fin 5 => Q i 0) = benchmarkProfile5 := by
    ext i; simp [Q, starBasisMatrix]
  have heig : A_star *ᵥ benchmarkProfile5 = (2 : ℝ) • benchmarkProfile5 := by
    have h0 := synthesizedAdjacency_mulVec_col Q benchmarkSpectrum5 hQunit 0
    rwa [hcol0] at h0
  have hne : A_plant ≠ A_star := fun heq => by
    have h0 := congrFun (congrArg (fun M => M *ᵥ benchmarkProfile5) heq) 0
    rw [heig] at h0; simp [A_plant, benchmarkProfile5] at h0
  exact ⟨hQunit, heig, hne⟩

private theorem one_fourth_lt_artanh_half : (1 / 4 : ℝ) < Real.artanh (1 / 2 : ℝ) := by
  have hmem : (1 / 2 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by constructor <;> norm_num
  have hexp_q : Real.exp (1 / 4 : ℝ) < 4 / 3 := by
    linarith [Real.exp_bound_div_one_sub_of_interval'
      (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)]
  have hinv_q : Real.exp (1 / 4 : ℝ) * Real.exp (-(1 / 4 : ℝ)) = 1 := by
    rw [← Real.exp_add]; norm_num
  have htanh_q : Real.tanh (1 / 4 : ℝ) < (1 / 2 : ℝ) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have h3 : (1 : ℝ) < (4 / 3 : ℝ) * Real.exp (-(1 / 4 : ℝ)) :=
      hinv_q.symm.trans_lt (mul_lt_mul_of_pos_right hexp_q (Real.exp_pos _))
    rw [div_lt_iff₀ (by positivity)]; linarith
  exact Real.tanh_strictMono.lt_iff_lt.mp (by rw [Real.tanh_artanh hmem]; exact htanh_q)

private theorem family5_nondeg_init {u x y X Y : ℝ → ℝ → Fin 5 → ℝ}
    (hX0 : ∀ k, X k 0 = fun _ => 1 / 4) (hY0 : ∀ k, Y k 0 = fun _ => 1 / 4)
    (hx0 : ∀ k, x k 0 = fun _ => 1 / 8) (hy0 : ∀ k, y k 0 = fun _ => 1 / 8)
    (hu0 : ∀ k, u k 0 = fun _ => 1 / 2) :
    (∀ k : ℝ, X k 0 ≠ 0 ∧ x k 0 ≠ 0 ∧ u k 0 ≠ 0 ∧ X k 0 ≠ x k 0) ∧
    (∀ᶠ k in atTop, ∀ j : Fin 5,
      |x k 0 j| ≤ (1 / 4 : ℝ) ∧ |y k 0 j| ≤ (1 / 4 : ℝ) ∧
      |X k 0 j| ≤ (1 / 4 : ℝ) ∧ |Y k 0 j| ≤ (1 / 4 : ℝ)) := by
  refine ⟨fun k => ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩,
    Eventually.of_forall fun k j => ?_⟩
  · have h0 := congrFun h 0; rw [hX0 k] at h0; norm_num at h0
  · have h0 := congrFun h 0; rw [hx0 k] at h0; norm_num at h0
  · have h0 := congrFun h 0; rw [hu0 k] at h0; norm_num at h0
  · have h0 := congrFun h 0; rw [hX0 k, hx0 k] at h0; norm_num at h0
  · rw [hx0 k, hy0 k, hX0 k, hY0 k]; refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-- **Joint intended-domain non-vacuity theorem on the 5-node benchmark (`§§2–3`)**:
on $N = 5$ with $S = \tanh$, $\varepsilon = 1/100$, $\delta = 1/1000$, $\tau_c = 100$:
1. $A_{\mathrm{star}}$ realizes `benchmarkProfile5` and `benchmarkSpectrum5` as a $1$-hub star;
2. The leading Hopf block of `modeBlockJacobian` has zero trace and determinant $99/10000$;
3. There exists a full co-evolutionary `IsCoevClosedLoopSolution` under `coevIdealLaw` and
   `coevTargetCoupling` with $A_{\mathrm{plant}} = I_5 \neq B_{\mathrm{ref}}$, $\alpha_c > 1$,
   $\alpha_r > 0$, $\alpha_p > 0$, $x_c \equiv 1/4 \ge \delta$, $F_{\mathrm{val}} > 0$, and
   $a \equiv 4 F_{\mathrm{val}} > 0$, instantiating `coevIdeal_active_limsup_le`. -/
theorem intended_domain_5node_nonvacuity :
    let Q := starBasisMatrix benchmarkProfile5
    let A_star := synthesizedAdjacency Q benchmarkSpectrum5
    let B_ref := synthesizedAdjacency (starBasisMatrix (fun _ : Fin 5 => (1 : ℝ)))
      benchmarkSpectrum5
    let A_plant : Matrix (Fin 5) (Fin 5) ℝ := 1
    let α_c : ℝ := 4 * Real.artanh (1 / 2 : ℝ)
    let α_r : ℝ := 4 * Real.artanh (1 / 2 : ℝ) - 1
    let α_p : ℝ := 2 / 100
    let β_r : ℝ := 1 / 2
    let β_p : ℝ := 1 / 2
    let δ : ℝ := 1 / 1000
    let ε : ℝ := 1 / 100
    let τ_c : ℝ := 100
    let X : ℝ → Fin 5 → ℝ := fun _ _ => 1 / 4
    let Y : ℝ → Fin 5 → ℝ := fun _ _ => 1 / 4
    let x : ℝ → Fin 5 → ℝ := fun _ _ => 1 / 4
    let y : ℝ → Fin 5 → ℝ := fun _ _ => 1 / 4
    let x_c : ℝ → ℝ := fun _ => 1 / 4
    let y_c : ℝ → ℝ := fun _ => 1 / 4
    let F_val : ℝ := Real.artanh (1 / 2 : ℝ) - (α_p + β_p) / 4
    let a : ℝ → Fin 5 → ℝ := fun _ _ => 4 * F_val
    IsUnit Q.det ∧
    A_star *ᵥ benchmarkProfile5 = (2 : ℝ) • benchmarkProfile5 ∧
    (∀ i : Fin 5, i ≠ 0 → 0 < benchmarkSpectrum5 i ∧ benchmarkSpectrum5 i < benchmarkSpectrum5 0) ∧
    (∀ i j : Fin 5, i ≠ 0 → j ≠ 0 → i ≠ j → A_star i j = 0) ∧
    (modeBlockJacobian (hopfCritAlpha β_r ε 2) β_r ε 2).trace = 0 ∧
    (modeBlockJacobian (hopfCritAlpha β_r ε 2) β_r ε 2).det = (99 / 10000 : ℝ) ∧
    A_plant ≠ B_ref ∧
    1 < α_c ∧ 0 < α_r ∧ 0 < α_p ∧ 0 < F_val ∧ 0 < 4 * F_val ∧
    (∀ s : ℝ, δ ≤ |x_c s|) ∧
    IsCoevClosedLoopSolution Real.tanh α_r α_p α_c β_r β_p ε τ_c A_plant B_ref
      (fun j a_j xc _ xv _ eXv _ =>
        coevIdealLaw
          (coevTargetCoupling δ xc (forcingTerm α_r α_p β_r β_p A_plant B_ref xv eXv j)) a_j)
      x y x_c y_c a X Y (Ici 0) ∧
    (0 ≤ Filter.limsup (fun t => |errorCoord (X t) (x t) 0|) atTop ∧
     Filter.limsup (fun t => |errorCoord (X t) (x t) 0|) atTop ≤
       coevTrackingConst 1 α_r α_p β_r β_p δ ε 1 (1 / 4) A_plant B_ref 0 / τ_c) := by
  intro Q A_star B_ref A_plant α_c α_r α_p β_r β_p δ ε τ_c X Y x y x_c y_c F_val a
  have hw₀ : benchmarkProfile5 0 = 1 := by simp [benchmarkProfile5]
  rcases benchmark5_star_eig_and_ne with ⟨hQunit, heig, _⟩
  have hspec : ∀ i : Fin 5, i ≠ 0 →
      0 < benchmarkSpectrum5 i ∧ benchmarkSpectrum5 i < benchmarkSpectrum5 0 := fun i hi => by
    fin_cases i <;> first | exact absurd rfl hi | (constructor <;> norm_num [benchmarkSpectrum5])
  have hstar : ∀ i j : Fin 5, i ≠ 0 → j ≠ 0 → i ≠ j → A_star i j = 0 :=
    fun _ _ _ hj hij => synthesizedAdjacency_starBasisMatrix_leaf_zero hw₀ hj hij
  have hhopf := hopfCritAlpha_trace_zero_and_det_pos β_r ε 2 (by norm_num [ε]) (by norm_num [ε])
  have hdet_val : (modeBlockJacobian (hopfCritAlpha β_r ε 2) β_r ε 2).det = (99 / 10000 : ℝ) := by
    rw [hhopf.2.1]; norm_num [ε]
  have hB_eig : B_ref *ᵥ (fun _ : Fin 5 => (1 : ℝ)) = (2 : ℝ) • (fun _ : Fin 5 => (1 : ℝ)) := by
    have h0 := synthesizedAdjacency_mulVec_col (starBasisMatrix (fun _ : Fin 5 => (1 : ℝ)))
      benchmarkSpectrum5 (isUnit_det_starBasisMatrix rfl).1 0
    rwa [show (fun i : Fin 5 => starBasisMatrix (fun _ : Fin 5 => (1 : ℝ)) i 0) =
      fun _ => (1 : ℝ) by ext i; simp [starBasisMatrix]] at h0
  have hB_rowsum : ∀ i : Fin 5, ∑ j : Fin 5, B_ref i j = 2 := fun i => by
    simpa [Matrix.mulVec, dotProduct] using congrFun hB_eig i
  have hAB_ne : A_plant ≠ B_ref := fun heq => by
    have hsum1 : ∑ j : Fin 5, A_plant 0 j = 1 := by simp [A_plant, Matrix.one_apply]
    have hsum2 := hB_rowsum 0; rw [← heq] at hsum2; linarith
  have hmem_half : (1 / 2 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by constructor <;> norm_num
  have hartanh_gt := one_fourth_lt_artanh_half
  have hact : ∀ s : ℝ, δ ≤ |x_c s| := fun _ => by norm_num [δ, x_c]
  have hB_sum : ∀ t : ℝ, ∀ i : Fin 5, ∑ j : Fin 5, B_ref i j * X t j = 2 * (1 / 4 : ℝ) :=
    fun t i => by dsimp [X]; rw [← Finset.sum_mul, hB_rowsum i]
  have hA_sum : ∀ t : ℝ, ∀ i : Fin 5, ∑ j : Fin 5, A_plant i j * x t j = (1 / 4 : ℝ) :=
    fun t i => by simp [A_plant, x, Matrix.one_apply]
  have hF_eq : ∀ t : ℝ, ∀ i : Fin 5,
      forcingTerm α_r α_p β_r β_p A_plant B_ref (x t) (errorCoord (X t) (x t)) i = F_val := by
    intro t i; rw [← staticFastInput_ref_sub_plant_eq_forcingTerm, staticFastInput_def,
      staticFastInput_def, hB_sum t i, hA_sum t i]; dsimp [X, x, α_r, β_r, F_val]; ring
  have hsol : IsCoevClosedLoopSolution Real.tanh α_r α_p α_c β_r β_p ε τ_c A_plant B_ref
      (fun j a_j xc _ xv _ eXv _ =>
        coevIdealLaw
          (coevTargetCoupling δ xc (forcingTerm α_r α_p β_r β_p A_plant B_ref xv eXv j)) a_j)
      x y x_c y_c a X Y (Ici 0) := fun t _ => by
    refine ⟨?_, ?_, fun i => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
    · rw [show coevControllerFastRHS Real.tanh α_c (x_c t) (y_c t) = 0 by
        rw [coevControllerFastRHS_def, show α_c * x_c t = Real.artanh (1 / 2 : ℝ) by
          dsimp [α_c, x_c]; ring, Real.tanh_artanh hmem_half]; dsimp [x_c, y_c]; norm_num]
      exact hasDerivAt_const t (1 / 4 : ℝ)
    · simp only [coevControllerSlowRHS_def, x_c, y_c, sub_self, mul_zero]
      exact hasDerivAt_const t (1 / 4 : ℝ)
    · rw [show staticFastRHS Real.tanh α_r β_r B_ref (X t) (Y t) i = 0 by
        rw [staticFastRHS_def, staticFastInput_def, hB_sum t i,
          show α_r * X t i + β_r * (2 * (1 / 4 : ℝ)) = Real.artanh (1 / 2 : ℝ) by
            dsimp [X, α_r, β_r]; ring, Real.tanh_artanh hmem_half]; dsimp [X, Y]; norm_num]
      exact hasDerivAt_const t (1 / 4 : ℝ)
    · simp only [staticSlowRHS_def, X, Y, sub_self, mul_zero]; exact hasDerivAt_const t (1 / 4 : ℝ)
    · rw [show coevPlantFastRHS Real.tanh α_p β_p A_plant (x t) (y t) (a t) (x_c t) i = 0 by
        rw [coevPlantFastRHS_def, coevPlantInput_def, staticFastInput_def, hA_sum t i,
          show α_p * x t i + β_p * (1 / 4 : ℝ) + a t i * x_c t = Real.artanh (1 / 2 : ℝ) by
            dsimp [x, a, F_val, x_c]; ring, Real.tanh_artanh hmem_half]; dsimp [x, y]; norm_num]
      exact hasDerivAt_const t (1 / 4 : ℝ)
    · simp only [staticSlowRHS_def, x, y, sub_self, mul_zero]; exact hasDerivAt_const t (1 / 4 : ℝ)
    · rw [show τ_c * coevIdealLaw (coevTargetCoupling δ (x_c t) (forcingTerm α_r α_p β_r β_p
          A_plant B_ref (x t) (errorCoord (X t) (x t)) i)) (a t i) = 0 by
        rw [hF_eq t i, coevTargetCoupling_of_le_abs (hact t), coevIdealLaw_def]
        dsimp [a, x_c]; ring]
      exact hasDerivAt_const t (4 * F_val)
  have hlim := coevIdeal_active_limsup_le (R₀ := (1 / 4 : ℝ)) (t₀ := (0 : ℝ))
    (fun u v => by simpa only [one_mul] using abs_tanh_sub_tanh_le u v)
    zero_le_one (fun v => (abs_tanh_lt_one v).le) zero_le_one
    (by norm_num) (by norm_num [δ]) (by norm_num [ε]) (by norm_num [τ_c])
    A_plant B_ref x y x_c y_c a X Y hsol (by norm_num [x_c]) (by norm_num [y_c])
    (fun _ => by refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [x, y, X, Y]) (fun s _ => hact s) 0
  exact ⟨hQunit, heig, hspec, hstar, hhopf.1, hdet_val, hAB_ne,
    by dsimp [α_c]; linarith, by dsimp [α_r]; linarith, by norm_num [α_p],
    by dsimp [F_val, α_p, β_p]; linarith, by dsimp [F_val, α_p, β_p]; linarith,
    hact, hsol, hlim⟩

/-- **Gain-indexed `IsBigO` family non-vacuity for `prop_u_ideal_tanh_limsup_isBigO` (`N = 5`)**.
-/
theorem prop_u_ideal_family_nonvacuous :
    let A_p : Matrix (Fin 5) (Fin 5) ℝ := 1
    let A_r : Matrix (Fin 5) (Fin 5) ℝ :=
      synthesizedAdjacency (starBasisMatrix benchmarkProfile5) benchmarkSpectrum5
    let α_r : ℝ := 2
    let α_p : ℝ := 1
    let β_r : ℝ := 1 / 2
    let β_p : ℝ := 1 / 3
    let ε : ℝ := 1 / 100
    let K : ℝ → Fin 5 → ℝ := fun k _ => k
    ∃ u x y X Y : ℝ → ℝ → Fin 5 → ℝ,
      A_p ≠ A_r ∧
      (∀ k : ℝ, X k 0 ≠ 0 ∧ x k 0 ≠ 0 ∧ u k 0 ≠ 0 ∧ X k 0 ≠ x k 0) ∧
      (∀ k : ℝ,
        IsIdealClosedLoopSolution Real.tanh α_r α_p β_r β_p ε A_p A_r (K k)
          (u k) (x k) (y k) (X k) (Y k) Set.univ) ∧
      ((fun k : ℝ => Filter.limsup (fun t => ‖errorCoord (X k t) (x k t)‖) atTop)
        =O[atTop] (fun k : ℝ => 1 / k)) := by
  intro A_p A_r α_r α_p β_r β_p ε K
  have hex : ∀ k : ℝ, ∃ u x y X Y : ℝ → Fin 5 → ℝ,
      X 0 = (fun _ => 1 / 4) ∧ Y 0 = (fun _ => 1 / 4) ∧
      x 0 = (fun _ => 1 / 8) ∧ y 0 = (fun _ => 1 / 8) ∧ u 0 = (fun _ => 1 / 2) ∧
        IsIdealClosedLoopSolution Real.tanh α_r α_p β_r β_p ε A_p A_r (K k)
          u x y X Y Set.univ := fun k =>
    exists_isIdealClosedLoopSolution
      (fun a b => by simpa only [one_mul] using abs_tanh_sub_tanh_le a b)
      zero_le_one α_r α_p β_r β_p ε 0 A_p A_r (K k)
      (fun _ => 1 / 4) (fun _ => 1 / 4) (fun _ => 1 / 8) (fun _ => 1 / 8) (fun _ => 1 / 2)
  choose u x y X Y hX0 hY0 hx0 hy0 hu0 hsol using hex
  rcases family5_nondeg_init hX0 hY0 hx0 hy0 hu0 with ⟨hnondeg, hinit⟩
  have hO := prop_u_ideal_tanh_limsup_isBigO (R₀ := (1 / 4 : ℝ)) (t₀ := (0 : ℝ))
    (by norm_num) (by norm_num [ε]) A_p A_r K u x y X Y
    (Eventually.of_forall fun _ _ => le_rfl)
    (Eventually.of_forall fun k =>
      ⟨fun t _ => (hsol k).1 t (Set.mem_univ t), fun t _ => (hsol k).2 t (Set.mem_univ t)⟩) hinit
  exact ⟨u, x, y, X, Y, benchmark5_star_eig_and_ne.2.2, hnondeg, hsol, hO⟩

/-- **Gain-indexed `IsBigO` family non-vacuity for `prop_u_hebbian_tanh_limsup_isBigO` (`N = 5`)**.
-/
theorem prop_u_hebbian_family_nonvacuous :
    let A_p : Matrix (Fin 5) (Fin 5) ℝ := 1
    let A_r : Matrix (Fin 5) (Fin 5) ℝ :=
      synthesizedAdjacency (starBasisMatrix benchmarkProfile5) benchmarkSpectrum5
    let α_r : ℝ := 2
    let α_p : ℝ := 1
    let β_r : ℝ := 1 / 2
    let β_p : ℝ := 1 / 3
    let ε : ℝ := 1 / 100
    let lam : ℝ := 1
    let K : ℝ → ℝ := fun k => k
    let T : ℝ → ℝ := fun k => (oscDerivBound ε 2 (2 * (1 / 4 : ℝ)) / lam ^ 2) * k
    ∃ u x y X Y : ℝ → ℝ → Fin 5 → ℝ,
      A_p ≠ A_r ∧
      (∀ k : ℝ, X k 0 ≠ 0 ∧ x k 0 ≠ 0 ∧ u k 0 ≠ 0 ∧ X k 0 ≠ x k 0) ∧
      (∀ k : ℝ,
        IsHebbianClosedLoopSolution Real.tanh α_r α_p β_r β_p ε (T k) lam (K k)
          A_p A_r (u k) (x k) (y k) (X k) (Y k) Set.univ) ∧
      ((fun k : ℝ => Filter.limsup (fun t => ‖errorCoord (X k t) (x k t)‖) atTop)
        =O[atTop] (fun k : ℝ => 1 / k)) := by
  intro A_p A_r α_r α_p β_r β_p ε lam K T
  have hex : ∀ k : ℝ, ∃ u x y X Y : ℝ → Fin 5 → ℝ,
      X 0 = (fun _ => 1 / 4) ∧ Y 0 = (fun _ => 1 / 4) ∧
      x 0 = (fun _ => 1 / 8) ∧ y 0 = (fun _ => 1 / 8) ∧ u 0 = (fun _ => 1 / 2) ∧
        IsHebbianClosedLoopSolution Real.tanh α_r α_p β_r β_p ε (T k) lam (K k)
          A_p A_r u x y X Y Set.univ := fun k =>
    exists_isHebbianClosedLoopSolution
      (fun a b => by simpa only [one_mul] using abs_tanh_sub_tanh_le a b)
      zero_le_one α_r α_p β_r β_p ε (T k) lam (K k) 0 A_p A_r
      (fun _ => 1 / 4) (fun _ => 1 / 4) (fun _ => 1 / 8) (fun _ => 1 / 8) (fun _ => 1 / 2)
  choose u x y X Y hX0 hY0 hx0 hy0 hu0 hsol using hex
  rcases family5_nondeg_init hX0 hY0 hx0 hy0 hu0 with ⟨hnondeg, hinit⟩
  have hO := prop_u_hebbian_tanh_limsup_isBigO (R₀ := (1 / 4 : ℝ)) (t₀ := (0 : ℝ))
    (by norm_num [ε]) (by norm_num [lam]) A_p A_r K T u x y X Y
    (Eventually.of_forall fun _ => le_rfl) (Eventually.of_forall fun _ => le_rfl)
    (Eventually.of_forall fun k =>
      ⟨fun t _ => (hsol k).1 t (Set.mem_univ t), fun t _ => (hsol k).2 t (Set.mem_univ t)⟩) hinit
  exact ⟨u, x, y, X, Y, benchmark5_star_eig_and_ne.2.2, hnondeg, hsol, hO⟩

end Papers.arxiv_2410_19857
