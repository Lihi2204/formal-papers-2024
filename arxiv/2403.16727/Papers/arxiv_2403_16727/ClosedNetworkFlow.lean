module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renato Vizuete, Paolo Frasca, Elena
   Panteley, "SIS epidemics on open networks: A replacement-based approximation",
   arXiv:2403.16727 (v1), https://arxiv.org/abs/2403.16727. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2403_16727.ClosedNetwork
import PaperLib.Analysis.ODE.CompactExit
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Global Forward Flow for Closed-Network SIS Dynamics

Establishes global forward well-posedness, $[0, 1]^n$-invariance, continuity, joint measurability,
and the semigroup property of the continuous-time closed-network SIS semiflow
$\dot{x} = (\beta A - \delta I) x - \beta \mathrm{diag}(x) A x$ (`\label{eq:epidemics_network}`).

## Main declarations

* `Papers.«arxiv-2403.16727».unitCube`: the compact invariant state space $[0, 1]^n$.
* `Papers.«arxiv-2403.16727».contDiff_sisVectorField`: $C^1$ regularity of `sisVectorField A β δ`.
* `Papers.«arxiv-2403.16727».existsUnique_sis_solution`: global forward existence, uniqueness, and
  $[0, 1]^n$-invariance of closed-network SIS ODE trajectories.
* `Papers.«arxiv-2403.16727».sisFlow`: globally defined, jointly measurable, and continuous
  semiflow on $[0, 1]^n$ solving the closed-network SIS ODE.
* `Papers.«arxiv-2403.16727».sisFlow_add`, `Papers.«arxiv-2403.16727».lipschitzOn_sisFlow`,
  `Papers.«arxiv-2403.16727».continuousOn_sisFlow`,
  `Papers.«arxiv-2403.16727».measurable_sisFlow`: semigroup, Lipschitz, continuity, and global
  joint measurability properties of `sisFlow`.
* `Papers.«arxiv-2403.16727».prop_stability_epidemics_sisFlow`: instantiates global exponential
  and asymptotic stability of the disease-free equilibrium directly along `sisFlow`.
* `Papers.«arxiv-2403.16727».prop_stability_epidemics_sisFlow_twoNode_witness`: non-degenerate
  subcritical 2-agent network witness instantiating stability along `sisFlow`.

## Source correspondence

* `SIS.tex`, Section II (`lines 123–176`):
  `\label{eq:epidemics_network}`.
-/

public section

namespace Papers.arxiv_2403_16727

open Matrix MeasureTheory Filter Set
open scoped Topology

/-! ### Compact State Space, $C^1$ Regularity, and Forward Invariance -/

section UnitCubeAndRegularity

variable {n : ℕ}

/-- The closed unit hypercube $[0, 1]^n \subset \mathbb{R}^n$, the natural state space of
infection probabilities in the $n$-agent SIS network model. -/
def unitCube (n : ℕ) : Set (Fin n → ℝ) :=
  {x | ∀ i : Fin n, x i ∈ Icc (0 : ℝ) 1}

theorem unitCube_def (n : ℕ) :
    unitCube n = {x : Fin n → ℝ | ∀ i : Fin n, x i ∈ Icc (0 : ℝ) 1} := by
  unfold unitCube
  rfl

@[simp]
theorem mem_unitCube {x : Fin n → ℝ} :
    x ∈ unitCube n ↔ ∀ i : Fin n, x i ∈ Icc (0 : ℝ) 1 := by
  unfold unitCube
  rfl

theorem zero_mem_unitCube : (0 : Fin n → ℝ) ∈ unitCube n :=
  mem_unitCube.mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩

/-- The unit cube $[0, 1]^n$ is compact. -/
theorem isCompact_unitCube (n : ℕ) : IsCompact (unitCube n) := by
  have hpi : unitCube n = Set.univ.pi fun _ : Fin n ↦ Icc (0 : ℝ) 1 := by
    ext x
    simp only [mem_unitCube, Set.mem_pi, Set.mem_univ, forall_true_left]
  rw [hpi]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- The unit cube $[0, 1]^n$ is closed. -/
theorem isClosed_unitCube (n : ℕ) : IsClosed (unitCube n) :=
  (isCompact_unitCube n).isClosed

/-- The unit cube $[0, 1]^n$ is Borel measurable. -/
theorem measurableSet_unitCube (n : ℕ) : MeasurableSet (unitCube n) :=
  (isClosed_unitCube n).measurableSet

/-- The SIS vector field `sisVectorField A β δ` is $C^1$ on $\mathbb{R}^n$. -/
theorem contDiff_sisVectorField (A : Matrix (Fin n) (Fin n) ℝ) (β δ : ℝ) :
    ContDiff ℝ 1 (sisVectorField A β δ) := by
  have heq : sisVectorField A β δ =
      fun x i ↦ -δ * x i + ∑ j : Fin n, A i j * β * x j * (1 - x i) := by
    funext x i
    rw [sisVectorField_apply, sisVectorFieldCoord_apply]
  rw [heq, contDiff_pi]
  intro i
  refine (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) i)).add ?_
  refine ContDiff.sum fun j _ ↦ ?_
  exact (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) j)).mul
    (contDiff_const.sub (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) i))

/-- Entrywise Lipschitz constant $\delta + 2 \beta \sum_{i,j} a_{ij}$ of `sisVectorField A β δ`
on the unit cube $[0, 1]^n$. -/
private noncomputable def sisLipConst (A : Matrix (Fin n) (Fin n) ℝ) (β δ : ℝ) : NNReal :=
  Real.toNNReal (δ + 2 * β * ∑ i : Fin n, ∑ j : Fin n, A i j)

/-- On $[0, 1]^n$, the SIS vector field is globally Lipschitz with constant
`sisLipConst A β δ`. -/
private lemma lipschitzOnWith_sisVectorField {A : Matrix (Fin n) (Fin n) ℝ}
    (hA_nonneg : ∀ i j : Fin n, 0 ≤ A i j) {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ) :
    LipschitzOnWith (sisLipConst A β δ) (sisVectorField A β δ) (unitCube n) := by
  have hS_nonneg : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, A i j :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hA_nonneg i j
  have hL_nonneg : 0 ≤ δ + 2 * β * ∑ i : Fin n, ∑ j : Fin n, A i j := by positivity
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  rw [mem_unitCube] at hx hy
  simp only [sisLipConst, Real.coe_toNNReal _ hL_nonneg, dist_eq_norm]
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hL_nonneg (norm_nonneg _))]
  intro i
  rw [Pi.sub_apply, sisVectorField_apply, sisVectorField_apply, sisVectorFieldCoord_apply,
    sisVectorFieldCoord_apply]
  have hcoord :
      (-δ * x i + ∑ j : Fin n, A i j * β * x j * (1 - x i)) -
        (-δ * y i + ∑ j : Fin n, A i j * β * y j * (1 - y i)) =
      -δ * (x i - y i) +
        ∑ j : Fin n, A i j * β * ((x j - y j) * (1 - x i) - y j * (x i - y i)) := by
    have hsplit :
        (-δ * x i + ∑ j : Fin n, A i j * β * x j * (1 - x i)) -
          (-δ * y i + ∑ j : Fin n, A i j * β * y j * (1 - y i)) =
        -δ * (x i - y i) +
          ((∑ j : Fin n, A i j * β * x j * (1 - x i)) -
            ∑ j : Fin n, A i j * β * y j * (1 - y i)) := by ring
    rw [hsplit, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hcoord, Real.norm_eq_abs]
  have h1 : |(-δ) * (x i - y i)| ≤ δ * ‖x - y‖ := by
    rw [abs_mul, abs_neg, abs_of_nonneg hδ]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (x - y) i) hδ
  have h2 :
      |∑ j : Fin n, A i j * β * ((x j - y j) * (1 - x i) - y j * (x i - y i))| ≤
        (2 * β * ∑ a : Fin n, ∑ b : Fin n, A a b) * ‖x - y‖ := by
    calc |∑ j : Fin n, A i j * β * ((x j - y j) * (1 - x i) - y j * (x i - y i))|
        ≤ ∑ j : Fin n, |A i j * β * ((x j - y j) * (1 - x i) - y j * (x i - y i))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin n, A i j * β * (2 * ‖x - y‖) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (mul_nonneg (hA_nonneg i j) hβ)]
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hA_nonneg i j) hβ)
          have hxi1 : |1 - x i| ≤ 1 := by
            rw [abs_of_nonneg (sub_nonneg.mpr (hx i).2)]
            linarith [(hx i).1]
          have hyj1 : |y j| ≤ 1 := by
            rw [abs_of_nonneg (hy j).1]
            exact (hy j).2
          have hxj : |x j - y j| ≤ ‖x - y‖ := norm_le_pi_norm (x - y) j
          have hxi : |x i - y i| ≤ ‖x - y‖ := norm_le_pi_norm (x - y) i
          calc |(x j - y j) * (1 - x i) - y j * (x i - y i)|
              ≤ |(x j - y j) * (1 - x i)| + |y j * (x i - y i)| := abs_sub _ _
            _ = |x j - y j| * |1 - x i| + |y j| * |x i - y i| := by rw [abs_mul, abs_mul]
            _ ≤ ‖x - y‖ * 1 + 1 * ‖x - y‖ := by gcongr
            _ = 2 * ‖x - y‖ := by ring
      _ = (2 * β * ∑ j : Fin n, A i j) * ‖x - y‖ := by
          rw [← Finset.sum_mul]
          have : ∑ j : Fin n, A i j * β = β * ∑ j : Fin n, A i j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
          rw [this]
          ring
      _ ≤ (2 * β * ∑ a : Fin n, ∑ b : Fin n, A a b) * ‖x - y‖ := by
          have hrow : ∑ j : Fin n, A i j ≤ ∑ a : Fin n, ∑ b : Fin n, A a b :=
            Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ hA_nonneg a b)
              (Finset.mem_univ i)
          gcongr
  calc |-δ * (x i - y i) +
        ∑ j : Fin n, A i j * β * ((x j - y j) * (1 - x i) - y j * (x i - y i))|
      ≤ |-δ * (x i - y i)| +
        |∑ j : Fin n, A i j * β * ((x j - y j) * (1 - x i) - y j * (x i - y i))| := abs_add_le _ _
    _ ≤ δ * ‖x - y‖ + (2 * β * ∑ a : Fin n, ∑ b : Fin n, A a b) * ‖x - y‖ := add_le_add h1 h2
    _ = (δ + 2 * β * ∑ a : Fin n, ∑ b : Fin n, A a b) * ‖x - y‖ := by ring

/-- Uniform bound on `‖sisVectorField A β δ x‖` over the unit cube $[0, 1]^n$. -/
private lemma norm_sisVectorField_le_on_unitCube {A : Matrix (Fin n) (Fin n) ℝ}
    (hA_nonneg : ∀ i j : Fin n, 0 ≤ A i j) {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ)
    {x : Fin n → ℝ} (hx : x ∈ unitCube n) :
    ‖sisVectorField A β δ x‖ ≤ δ + β * ∑ a : Fin n, ∑ b : Fin n, A a b := by
  rw [mem_unitCube] at hx
  have hS : 0 ≤ ∑ a : Fin n, ∑ b : Fin n, A a b :=
    Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ hA_nonneg a b
  have hM : 0 ≤ δ + β * ∑ a : Fin n, ∑ b : Fin n, A a b := by positivity
  rw [pi_norm_le_iff_of_nonneg hM]
  intro i
  rw [sisVectorField_apply, sisVectorFieldCoord_apply, Real.norm_eq_abs]
  have h1 : |-δ * x i| ≤ δ := by
    rw [abs_mul, abs_neg, abs_of_nonneg hδ, abs_of_nonneg (hx i).1]
    nlinarith [(hx i).2]
  have h2 : |∑ j : Fin n, A i j * β * x j * (1 - x i)| ≤
      β * ∑ a : Fin n, ∑ b : Fin n, A a b := by
    have hterm : ∀ j : Fin n, 0 ≤ A i j * β * x j * (1 - x i) := fun j ↦
      mul_nonneg (mul_nonneg (mul_nonneg (hA_nonneg i j) hβ) (hx j).1) (sub_nonneg.mpr (hx i).2)
    rw [abs_of_nonneg (Finset.sum_nonneg fun j _ ↦ hterm j)]
    calc ∑ j : Fin n, A i j * β * x j * (1 - x i)
        ≤ ∑ j : Fin n, A i j * β := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hprod : x j * (1 - x i) ≤ 1 := by
            have h0 : 0 ≤ 1 - x i := sub_nonneg.mpr (hx i).2
            have h1' : 1 - x i ≤ 1 := by linarith [(hx i).1]
            nlinarith [(hx j).1, (hx j).2]
          calc A i j * β * x j * (1 - x i)
              = A i j * β * (x j * (1 - x i)) := by ring
            _ ≤ A i j * β * 1 := mul_le_mul_of_nonneg_left hprod (mul_nonneg (hA_nonneg i j) hβ)
            _ = A i j * β := mul_one _
      _ = β * ∑ j : Fin n, A i j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      _ ≤ β * ∑ a : Fin n, ∑ b : Fin n, A a b := by
          refine mul_le_mul_of_nonneg_left ?_ hβ
          exact Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ hA_nonneg a b)
            (Finset.mem_univ i)
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-! #### Squared-Distance Trapping Barrier for $[0, 1]^n$ -/

private def cubeBarrierCoord (u : ℝ) : ℝ :=
  (max 0 (-u)) ^ 2 + (max 0 (u - 1)) ^ 2

private lemma cubeBarrierCoord_nonneg (u : ℝ) : 0 ≤ cubeBarrierCoord u :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

private lemma cubeBarrierCoord_eq_zero_iff (u : ℝ) :
    cubeBarrierCoord u = 0 ↔ u ∈ Icc (0 : ℝ) 1 := by
  unfold cubeBarrierCoord
  rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _), sq_eq_zero_iff, sq_eq_zero_iff,
    max_eq_left_iff, max_eq_left_iff]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩

private lemma hasDerivAt_max_zero_neg_sq (u : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (max 0 (-s)) ^ 2) (-2 * max 0 (-u)) u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have hEq : (fun s : ℝ ↦ (max 0 (-s)) ^ 2) =ᶠ[𝓝 u] fun s : ℝ ↦ s ^ 2 := by
      filter_upwards [isOpen_Iio.mem_nhds hu] with s hs
      have hneg : 0 ≤ -s := by linarith [show s < 0 from hs]
      rw [max_eq_right hneg, neg_sq]
    have hd : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * u) u := by
      simpa using (hasDerivAt_pow 2 u)
    have hval : 2 * u = -2 * max 0 (-u) := by
      rw [max_eq_right (by linarith : (0 : ℝ) ≤ -u)]
      ring
    rw [← hval]
    exact hd.congr_of_eventuallyEq hEq
  · rw [neg_zero, max_self, mul_zero]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hnorm : Tendsto (fun t : ℝ ↦ |t|) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hnorm
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at ht
    simp only [smul_eq_mul, zero_add, neg_zero, max_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, sub_zero, Real.norm_eq_abs, abs_mul, abs_inv]
    have hle : max 0 (-t) ≤ |t| := max_le (abs_nonneg t) (neg_le_abs t)
    have hsq : (max 0 (-t)) ^ 2 ≤ |t| ^ 2 := by
      nlinarith [le_max_left (0 : ℝ) (-t)]
    rw [abs_of_nonneg (sq_nonneg (max 0 (-t)))]
    have habs : 0 < |t| := abs_pos.mpr ht
    calc |t|⁻¹ * (max 0 (-t)) ^ 2 ≤ |t|⁻¹ * |t| ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr habs.le)
      _ = |t| := by field_simp [habs.ne']
  · have hEq : (fun s : ℝ ↦ (max 0 (-s)) ^ 2) =ᶠ[𝓝 u] fun _ : ℝ ↦ (0 : ℝ) := by
      filter_upwards [isOpen_Ioi.mem_nhds hu] with s hs
      have hpos : -s ≤ 0 := by linarith [show 0 < s from hs]
      rw [max_eq_left hpos]
      norm_num
    have hval : (0 : ℝ) = -2 * max 0 (-u) := by
      rw [max_eq_left (by linarith : -u ≤ 0), mul_zero]
    rw [← hval]
    exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hEq

private lemma hasDerivAt_cubeBarrierCoord (u : ℝ) :
    HasDerivAt cubeBarrierCoord (2 * max 0 (u - 1) - 2 * max 0 (-u)) u := by
  have h1 := hasDerivAt_max_zero_neg_sq u
  have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) u := by
    simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)
  have h2_comp :
      HasDerivAt (fun s : ℝ ↦ (max 0 (-(1 - s))) ^ 2)
        ((-2 * max 0 (-(1 - u))) * (-1)) u :=
    (hasDerivAt_max_zero_neg_sq (1 - u)).comp u hsub
  have h2 : HasDerivAt (fun s : ℝ ↦ (max 0 (s - 1)) ^ 2) (2 * max 0 (u - 1)) u := by
    have hfun : (fun s : ℝ ↦ (max 0 (s - 1)) ^ 2) = fun s : ℝ ↦ (max 0 (-(1 - s))) ^ 2 := by
      funext s; congr 2; ring
    have hval : 2 * max 0 (u - 1) = (-2 * max 0 (-(1 - u))) * (-1) := by
      have : -(1 - u) = u - 1 := by ring
      rw [this]; ring
    rw [hfun, hval]
    exact h2_comp
  have hsum : HasDerivAt cubeBarrierCoord (-2 * max 0 (-u) + 2 * max 0 (u - 1)) u :=
    h1.fun_add h2
  have hval : 2 * max 0 (u - 1) - 2 * max 0 (-u) = -2 * max 0 (-u) + 2 * max 0 (u - 1) := by ring
  rw [hval]
  exact hsum

private def cubeBarrier (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, cubeBarrierCoord (x i)

private lemma cubeBarrier_nonneg (x : Fin n → ℝ) : 0 ≤ cubeBarrier x :=
  Finset.sum_nonneg fun i _ ↦ cubeBarrierCoord_nonneg (x i)

private lemma cubeBarrier_eq_zero_iff (x : Fin n → ℝ) :
    cubeBarrier x = 0 ↔ x ∈ unitCube n := by
  unfold cubeBarrier
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ cubeBarrierCoord_nonneg (x i))]
  simp [cubeBarrierCoord_eq_zero_iff, mem_unitCube]

private lemma cubeBarrier_drift_le {A : Matrix (Fin n) (Fin n) ℝ}
    (hA_nonneg : ∀ i j : Fin n, 0 ≤ A i j) {β δ R : ℝ}
    (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (hR : 0 ≤ R) {x : Fin n → ℝ}
    (hxR : ∀ k : Fin n, |x k| ≤ R) :
    ∑ i : Fin n, (2 * max 0 (x i - 1) - 2 * max 0 (-x i)) * sisVectorField A β δ x i ≤
      (2 + 4 * R) * β * (∑ a : Fin n, ∑ b : Fin n, A a b) * cubeBarrier x := by
  let S : ℝ := ∑ a : Fin n, ∑ b : Fin n, A a b
  have hS_nonneg : 0 ≤ S :=
    Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ hA_nonneg a b
  have hcoord : ∀ i : Fin n,
      (2 * max 0 (x i - 1) - 2 * max 0 (-x i)) * sisVectorField A β δ x i ≤
        (1 + R) * β * ∑ j : Fin n, A i j * (cubeBarrierCoord (x i) + cubeBarrierCoord (x j)) +
          2 * R * β * (∑ j : Fin n, A i j) * cubeBarrierCoord (x i) := by
    intro i
    have hrhs1_nonneg : 0 ≤ (1 + R) * β *
        ∑ j : Fin n, A i j * (cubeBarrierCoord (x i) + cubeBarrierCoord (x j)) :=
      mul_nonneg (mul_nonneg (by linarith) hβ)
        (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hA_nonneg i j)
          (add_nonneg (cubeBarrierCoord_nonneg _) (cubeBarrierCoord_nonneg _)))
    have hrhs2_nonneg : 0 ≤ 2 * R * β * (∑ j : Fin n, A i j) * cubeBarrierCoord (x i) :=
      mul_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ hA_nonneg i j))
        (cubeBarrierCoord_nonneg _)
    rw [sisVectorField_apply, sisVectorFieldCoord_apply]
    by_cases hlo : x i < 0
    · have hmax1 : max 0 (x i - 1) = 0 := max_eq_left (by linarith)
      have hmax0 : max 0 (-x i) = -x i := max_eq_right (by linarith)
      rw [hmax1, hmax0]
      have hxi_le_R : 1 - x i ≤ 1 + R := by linarith [neg_le_abs (x i), hxR i]
      have h1_sub_pos : 0 ≤ 1 - x i := by linarith
      have hterm_neg : -2 * (-x i) * (-δ * x i) ≤ 0 := by
        have : -2 * (-x i) * (-δ * x i) = -2 * δ * (x i) ^ 2 := by ring
        rw [this]
        nlinarith [sq_nonneg (x i)]
      have hsum_le :
          -2 * (-x i) * (∑ j : Fin n, A i j * β * x j * (1 - x i)) ≤
            (1 + R) * β *
              ∑ j : Fin n, A i j * (cubeBarrierCoord (x i) + cubeBarrierCoord (x j)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hxj_ge : -max 0 (-x j) ≤ x j := by
          have := le_max_right (0 : ℝ) (-x j); linarith
        have hstep1 : -2 * (-x i) * (A i j * β * x j * (1 - x i)) ≤
            (1 - x i) * β * A i j * (2 * (-x i) * max 0 (-x j)) := by
          have hfac : 0 ≤ 2 * (-x i) * A i j * β * (1 - x i) := by
            have : 0 ≤ -x i := by linarith
            have := hA_nonneg i j
            positivity
          nlinarith
        have hstep2 : 2 * (-x i) * max 0 (-x j) ≤
            cubeBarrierCoord (x i) + cubeBarrierCoord (x j) := by
          unfold cubeBarrierCoord
          rw [hmax0]
          nlinarith [sq_nonneg ((-x i) - max 0 (-x j)), sq_nonneg (max 0 (x i - 1)),
            sq_nonneg (max 0 (x j - 1))]
        have hstep3 : (1 - x i) * β * A i j * (2 * (-x i) * max 0 (-x j)) ≤
            (1 + R) * β * (A i j * (cubeBarrierCoord (x i) + cubeBarrierCoord (x j))) := by
          have hba : 0 ≤ β * A i j := mul_nonneg hβ (hA_nonneg i j)
          have hcc : 0 ≤ cubeBarrierCoord (x i) + cubeBarrierCoord (x j) :=
            add_nonneg (cubeBarrierCoord_nonneg _) (cubeBarrierCoord_nonneg _)
          calc (1 - x i) * β * A i j * (2 * (-x i) * max 0 (-x j))
              = (1 - x i) * (β * A i j) * (2 * (-x i) * max 0 (-x j)) := by ring
            _ ≤ (1 - x i) * (β * A i j) * (cubeBarrierCoord (x i) + cubeBarrierCoord (x j)) :=
                mul_le_mul_of_nonneg_left hstep2 (mul_nonneg h1_sub_pos hba)
            _ ≤ (1 + R) * (β * A i j) * (cubeBarrierCoord (x i) + cubeBarrierCoord (x j)) := by
                gcongr
            _ = (1 + R) * β * (A i j * (cubeBarrierCoord (x i) + cubeBarrierCoord (x j))) := by
                ring
        exact hstep1.trans hstep3
      have hexp :
          (2 * 0 - 2 * -x i) * (-δ * x i + ∑ j : Fin n, A i j * β * x j * (1 - x i)) =
            -2 * (-x i) * (-δ * x i) +
              (-2 * (-x i) * ∑ j : Fin n, A i j * β * x j * (1 - x i)) := by ring
      rw [hexp]
      linarith
    · push Not at hlo
      by_cases hhi : 1 < x i
      · have hmax0 : max 0 (-x i) = 0 := max_eq_left (by linarith)
        have hmax1 : max 0 (x i - 1) = x i - 1 := max_eq_right (by linarith)
        rw [hmax0, hmax1]
        have hsq_le : (x i - 1) ^ 2 ≤ cubeBarrierCoord (x i) := by
          unfold cubeBarrierCoord
          rw [hmax1]
          linarith [sq_nonneg (max 0 (-x i))]
        have hterm_neg : 2 * (x i - 1) * (-δ * x i) ≤ 0 := by nlinarith
        have hsum_le :
            2 * (x i - 1) * (∑ j : Fin n, A i j * β * x j * (1 - x i)) ≤
              2 * R * β * (∑ j : Fin n, A i j) * cubeBarrierCoord (x i) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hxj_ge : -R ≤ x j := by linarith [neg_le_abs (x j), hxR j]
          have hrew : 2 * (x i - 1) * (A i j * β * x j * (1 - x i)) =
              2 * (-x j) * β * A i j * (x i - 1) ^ 2 := by ring
          rw [hrew]
          have hAij : 0 ≤ A i j := hA_nonneg i j
          have hnon : 0 ≤ 2 * (β * A i j * (x i - 1) ^ 2) := by positivity
          have hstep1 : 2 * (-x j) * β * A i j * (x i - 1) ^ 2 ≤
              2 * R * β * A i j * (x i - 1) ^ 2 := by
            have h1 : (-x j) * (2 * (β * A i j * (x i - 1) ^ 2)) ≤
                R * (2 * (β * A i j * (x i - 1) ^ 2)) :=
              mul_le_mul_of_nonneg_right (by linarith) hnon
            linarith
          have hstep2 : 2 * R * β * A i j * (x i - 1) ^ 2 ≤
              2 * R * β * A i j * cubeBarrierCoord (x i) :=
            mul_le_mul_of_nonneg_left hsq_le (by positivity)
          exact hstep1.trans hstep2
        have hexp :
            (2 * (x i - 1) - 2 * 0) * (-δ * x i + ∑ j : Fin n, A i j * β * x j * (1 - x i)) =
              2 * (x i - 1) * (-δ * x i) +
                2 * (x i - 1) * (∑ j : Fin n, A i j * β * x j * (1 - x i)) := by ring
        rw [hexp]
        linarith
      · push Not at hhi
        have hmax0 : max 0 (-x i) = 0 := max_eq_left (by linarith)
        have hmax1 : max 0 (x i - 1) = 0 := max_eq_left (by linarith)
        rw [hmax0, hmax1]
        linarith
  calc ∑ i : Fin n, (2 * max 0 (x i - 1) - 2 * max 0 (-x i)) * sisVectorField A β δ x i
      ≤ ∑ i : Fin n, ((1 + R) * β *
          ∑ j : Fin n, A i j * (cubeBarrierCoord (x i) + cubeBarrierCoord (x j)) +
            2 * R * β * (∑ j : Fin n, A i j) * cubeBarrierCoord (x i)) :=
        Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = (1 + R) * β *
          (∑ i : Fin n, ∑ j : Fin n, A i j * cubeBarrierCoord (x i) +
            ∑ i : Fin n, ∑ j : Fin n, A i j * cubeBarrierCoord (x j)) +
          2 * R * β * ∑ i : Fin n, (∑ j : Fin n, A i j) * cubeBarrierCoord (x i) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_add_distrib]
        congr 1
        · congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ (1 + R) * β * (S * cubeBarrier x + S * cubeBarrier x) +
          2 * R * β * (S * cubeBarrier x) := by
        have hpart1 : ∑ i : Fin n, ∑ j : Fin n, A i j * cubeBarrierCoord (x i) ≤
            S * cubeBarrier x := by
          unfold cubeBarrier
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [← Finset.sum_mul]
          have hrow : ∑ j : Fin n, A i j ≤ S :=
            Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ hA_nonneg a b)
              (Finset.mem_univ i)
          exact mul_le_mul_of_nonneg_right hrow (cubeBarrierCoord_nonneg _)
        have hpart2 : ∑ i : Fin n, ∑ j : Fin n, A i j * cubeBarrierCoord (x j) ≤
            S * cubeBarrier x := by
          rw [Finset.sum_comm]
          unfold cubeBarrier
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [← Finset.sum_mul]
          have hcol : ∑ i : Fin n, A i j ≤ S := by
            calc ∑ i : Fin n, A i j
                ≤ ∑ i : Fin n, ∑ b : Fin n, A i b :=
                  Finset.sum_le_sum fun i _ ↦
                    Finset.single_le_sum (fun b _ ↦ hA_nonneg i b) (Finset.mem_univ j)
              _ = S := rfl
          exact mul_le_mul_of_nonneg_right hcol (cubeBarrierCoord_nonneg _)
        have hpart3 : ∑ i : Fin n, (∑ j : Fin n, A i j) * cubeBarrierCoord (x i) ≤
            S * cubeBarrier x := by
          simpa only [Finset.sum_mul] using hpart1
        have h1R : 0 ≤ (1 + R) * β := mul_nonneg (by linarith) hβ
        have h2R : 0 ≤ 2 * R * β := by positivity
        linarith [mul_le_mul_of_nonneg_left (add_le_add hpart1 hpart2) h1R,
          mul_le_mul_of_nonneg_left hpart3 h2R]
    _ = (2 + 4 * R) * β * S * cubeBarrier x := by ring

/-- Compact trapping of local forward SIS solutions inside $[0, 1]^n$ on any $[0, T]$. -/
private lemma sis_compactTrapping {A : Matrix (Fin n) (Fin n) ℝ}
    (hA_nonneg : ∀ i j : Fin n, 0 ≤ A i j) {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ)
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ unitCube n)
    (T : ℝ) (_hT : 0 ≤ T) (γ : ℝ → Fin n → ℝ)
    (hγ : ODE.IsLocalForwardODESol (sisVectorField A β δ) Set.univ x₀ T γ) :
    ∀ t ∈ Icc 0 T, γ t ∈ unitCube n := by
  intro t₀ ht₀
  rcases eq_or_lt_of_le ht₀.1 with rfl | ht₀_pos
  · rwa [hγ.apply_zero]
  have hγ_cont : ContinuousOn γ (Icc 0 t₀) :=
    hγ.continuousOn.mono (Icc_subset_Icc_right ht₀.2)
  obtain ⟨R, hR_bdd⟩ :=
    (isCompact_Icc.image_of_continuousOn hγ_cont).isBounded.subset_closedBall 0
  let R₀ : ℝ := max 0 R
  have hR₀_nonneg : 0 ≤ R₀ := le_max_left 0 R
  have hγ_bound : ∀ s ∈ Icc 0 t₀, ∀ k : Fin n, |γ s k| ≤ R₀ := by
    intro s hs k
    have hmem : γ s ∈ Metric.closedBall (0 : Fin n → ℝ) R := hR_bdd ⟨s, hs, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    exact (norm_le_pi_norm (γ s) k).trans (hmem.trans (le_max_right 0 R))
  let K : ℝ := (2 + 4 * R₀) * β * ∑ a : Fin n, ∑ b : Fin n, A a b
  let u : ℝ → ℝ := fun s ↦ cubeBarrier (γ s)
  let u' : ℝ → ℝ := fun s ↦
    ∑ i : Fin n, (2 * max 0 (γ s i - 1) - 2 * max 0 (-γ s i)) * sisVectorField A β δ (γ s) i
  have hγ_coord_cont : ∀ i : Fin n, ContinuousOn (fun s ↦ γ s i) (Icc 0 t₀) := fun i ↦
    (continuous_apply i).comp_continuousOn hγ_cont
  have hmax0 : Continuous fun r : ℝ ↦ max (0 : ℝ) r := continuous_const.max continuous_id
  have hu_cont : ContinuousOn u (Icc 0 t₀) := by
    unfold u cubeBarrier cubeBarrierCoord
    refine continuousOn_finsetSum Finset.univ fun i _ ↦ ?_
    exact ((hmax0.comp_continuousOn (hγ_coord_cont i).neg).pow 2).add
      ((hmax0.comp_continuousOn ((hγ_coord_cont i).sub continuousOn_const)).pow 2)
  have hu'_cont : ContinuousOn u' (Icc 0 t₀) := by
    unfold u'
    refine continuousOn_finsetSum Finset.univ fun i _ ↦ ?_
    have hvf : ContinuousOn (fun s ↦ sisVectorField A β δ (γ s) i) (Icc 0 t₀) :=
      ((continuous_apply i).comp (contDiff_sisVectorField A β δ).continuous).comp_continuousOn
        hγ_cont
    refine (((continuousOn_const.mul
      (hmax0.comp_continuousOn ((hγ_coord_cont i).sub continuousOn_const))).sub
        (continuousOn_const.mul (hmax0.comp_continuousOn
          (hγ_coord_cont i).neg)))).mul hvf
  have hu_deriv : ∀ s ∈ Ioo 0 t₀, HasDerivAt u (u' s) s := by
    intro s hs
    have hγ_d : HasDerivAt γ (sisVectorField A β δ (γ s)) s :=
      hγ.hasDerivAt ⟨hs.1, hs.2.trans_le ht₀.2⟩
    unfold u cubeBarrier
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have hcoord_d : HasDerivAt (fun τ ↦ γ τ i) (sisVectorField A β δ (γ s) i) s :=
      (hasDerivAt_pi.mp hγ_d) i
    exact (hasDerivAt_cubeBarrierCoord (γ s i)).comp s hcoord_d
  have hu_bound : ∀ s ∈ Ioo 0 t₀, u' s ≤ K * u s := fun s hs ↦
    cubeBarrier_drift_le hA_nonneg hβ hδ hR₀_nonneg (hγ_bound s (Ioo_subset_Icc_self hs))
  have hint :
      IntervalIntegrable (fun s ↦ (u' s - K * u s) * Real.exp (-K * s)) volume 0 t₀ := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht₀.1]
    refine (hu'_cont.sub (continuousOn_const.mul hu_cont)).mul ?_
    exact (Real.continuous_exp.comp (continuous_id.const_mul (-K))).continuousOn
  have hcomp := homogeneous_ode_comparison_of_Ioo ht₀.1 hu_cont hu_deriv hu_bound hint
  have hu0 : u 0 = 0 := by
    dsimp only [u]
    rw [hγ.apply_zero, cubeBarrier_eq_zero_iff]
    exact hx₀
  rw [hu0, zero_mul] at hcomp
  exact (cubeBarrier_eq_zero_iff (γ t₀)).mp (le_antisymm hcomp (cubeBarrier_nonneg (γ t₀)))

/-- **Global forward existence, uniqueness, and $[0, 1]^n$-invariance of closed-network SIS
trajectories**: for any non-negative adjacency matrix $A$, $\beta \ge 0$, $\delta \ge 0$, and
initial state $x_0 \in [0, 1]^n$, there is a unique forward solution $\gamma : [0, \infty) \to
[0, 1]^n$ of $\dot{\gamma}(t) = \mathrm{sisVectorField}(A, \beta, \delta, \gamma(t))$ with
$\gamma(0) = x_0$. -/
theorem existsUnique_sis_solution {A : Matrix (Fin n) (Fin n) ℝ}
    (hA_nonneg : ∀ i j : Fin n, 0 ≤ A i j) {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ)
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ unitCube n) :
    ∃ γ : ℝ → Fin n → ℝ,
      γ 0 = x₀ ∧
      (∀ t ≥ 0, γ t ∈ unitCube n ∧ HasDerivAt γ (sisVectorField A β δ (γ t)) t) ∧
      ∀ γ' : ℝ → Fin n → ℝ, γ' 0 = x₀ →
        (∀ t ≥ 0, HasDerivWithinAt γ' (sisVectorField A β δ (γ' t)) (Ici 0) t) →
        EqOn γ' γ (Ici 0) := by
  have hv_lip : LocallyLipschitzOn (Set.univ : Set (Fin n → ℝ)) (sisVectorField A β δ) :=
    (contDiff_sisVectorField A β δ).contDiffOn.locallyLipschitzOn convex_univ
  obtain ⟨γ, hγ_sol, hγ_cube, hγ_uniq⟩ :=
    ODE.existsUnique_globalForwardODESol_of_compact_trap isOpen_univ hv_lip
      (isCompact_unitCube n) (Set.subset_univ _) hx₀
      (fun T hT γ hγ ↦ sis_compactTrapping hA_nonneg hβ hδ hx₀ T hT γ hγ)
  have hv_neg : LocallyLipschitzOn (Set.univ : Set (Fin n → ℝ)) (-sisVectorField A β δ) :=
    (contDiff_sisVectorField A β δ).neg.contDiffOn.locallyLipschitzOn convex_univ
  obtain ⟨δb, hδb_pos, γb, hγb⟩ :=
    ODE.exists_localForwardODESol isOpen_univ hv_neg (Set.mem_univ x₀)
  let γ_ext : ℝ → Fin n → ℝ := fun t ↦ if 0 ≤ t then γ t else γb (-t)
  have hγ_ext_eqOn : EqOn γ_ext γ (Ici 0) := fun t ht ↦
    ite_eq_left_iff.mpr fun h ↦ absurd ht h
  have hγ_ext0 : γ_ext 0 = x₀ := by simp [γ_ext, hγ_sol.apply_zero]
  have hγ_ext_deriv0 : HasDerivAt γ_ext (sisVectorField A β δ (γ_ext 0)) 0 := by
    rw [hγ_ext0]
    have hright : HasDerivWithinAt γ_ext (sisVectorField A β δ x₀) (Ici 0) 0 := by
      have hr := hγ_sol.hasDerivWithinAt (by simp : (0 : ℝ) ∈ Ici 0)
      rw [hγ_sol.apply_zero] at hr
      exact hr.congr (fun t ht ↦ hγ_ext_eqOn ht) (hγ_ext_eqOn (by simp : (0 : ℝ) ∈ Ici 0))
    have hleft : HasDerivWithinAt γ_ext (sisVectorField A β δ x₀) (Iic 0) 0 := by
      have hmaps : MapsTo (fun s : ℝ ↦ -s) (Icc (-δb) 0) (Icc 0 δb) := fun s hs ↦
        ⟨neg_nonneg.mpr hs.2, by linarith [hs.1]⟩
      have hneg_d : HasDerivWithinAt (fun s : ℝ ↦ -s) (-1) (Icc (-δb) 0) 0 :=
        (hasDerivAt_neg (0 : ℝ)).hasDerivWithinAt
      have hb0 := hγb.hasDerivWithinAt ⟨le_rfl, hδb_pos.le⟩
      rw [hγb.apply_zero] at hb0
      have hb0' : HasDerivWithinAt γb ((-sisVectorField A β δ) x₀) (Icc 0 δb) (-0) := by
        simpa only [neg_zero] using hb0
      have hcomp := hb0'.scomp (0 : ℝ) hneg_d hmaps
      simp only [Pi.neg_apply, smul_neg, neg_smul, one_smul, neg_neg] at hcomp
      have hcongr : EqOn γ_ext (fun s ↦ γb (-s)) (Icc (-δb) 0) := by
        intro s hs
        by_cases hs0 : s = 0
        · subst hs0; simp [γ_ext, hγ_sol.apply_zero, hγb.apply_zero]
        · have hlt : ¬(0 ≤ s) := not_le.mpr (lt_of_le_of_ne hs.2 hs0)
          simp [γ_ext, hlt]
      have hcongr_val := hcomp.congr hcongr (by simp [γ_ext, hγ_sol.apply_zero, hγb.apply_zero])
      have hIcc_mem : Icc (-δb) 0 ∈ 𝓝[Iic (0 : ℝ)] 0 :=
        mem_of_superset (inter_mem_nhdsWithin (Iic 0) (Ici_mem_nhds (by linarith : -δb < 0)))
          fun _ hs ↦ ⟨hs.2, hs.1⟩
      exact (hasDerivWithinAt_iff_hasFDerivWithinAt.mpr
        (hcongr_val.hasFDerivWithinAt.mono_of_mem_nhdsWithin hIcc_mem))
    have hunion := hleft.union hright
    rw [Iic_union_Ici] at hunion
    exact hasDerivWithinAt_univ.mp hunion
  refine ⟨γ_ext, hγ_ext0, fun t ht ↦ ⟨?_, ?_⟩, fun γ' hγ'0 hγ' t ht ↦ ?_⟩
  · rw [hγ_ext_eqOn ht]
    exact hγ_cube t ht
  · rcases eq_or_lt_of_le ht with rfl | ht_pos
    · exact hγ_ext_deriv0
    · have hd := hγ_sol.hasDerivAt ht_pos
      have hev : γ_ext =ᶠ[𝓝 t] γ :=
        Filter.eventually_of_mem (isOpen_Ioi.mem_nhds ht_pos) fun s hs ↦ hγ_ext_eqOn hs.le
      rw [hγ_ext_eqOn ht]
      exact hd.congr_of_eventuallyEq hev
  · rw [hγ_ext_eqOn ht]
    exact hγ_uniq γ' ⟨hγ'0, fun s _ ↦ Set.mem_univ _, hγ'⟩ ht

end UnitCubeAndRegularity

/-! ### Semiflow `sisFlow`, Continuity, Semigroup, and Measurability -/

section Semiflow

variable {n : ℕ}

private noncomputable def sisFlowRaw (A : Matrix (Fin n) (Fin n) ℝ) (β δ : ℝ)
    (hA_nonneg : ∀ i j : Fin n, 0 ≤ A i j) (hβ : 0 ≤ β) (hδ : 0 ≤ δ)
    (x₀ : Fin n → ℝ) (hx₀ : x₀ ∈ unitCube n) : ℝ → Fin n → ℝ :=
  Classical.choose (existsUnique_sis_solution hA_nonneg hβ hδ hx₀)

private lemma sisFlowRaw_spec (A : Matrix (Fin n) (Fin n) ℝ) (β δ : ℝ)
    (hA_nonneg : ∀ i j : Fin n, 0 ≤ A i j) (hβ : 0 ≤ β) (hδ : 0 ≤ δ)
    (x₀ : Fin n → ℝ) (hx₀ : x₀ ∈ unitCube n) :
    sisFlowRaw A β δ hA_nonneg hβ hδ x₀ hx₀ 0 = x₀ ∧
    (∀ t ≥ 0, sisFlowRaw A β δ hA_nonneg hβ hδ x₀ hx₀ t ∈ unitCube n ∧
      HasDerivAt (sisFlowRaw A β δ hA_nonneg hβ hδ x₀ hx₀)
        (sisVectorField A β δ (sisFlowRaw A β δ hA_nonneg hβ hδ x₀ hx₀ t)) t) ∧
    ∀ γ' : ℝ → Fin n → ℝ, γ' 0 = x₀ →
      (∀ t ≥ 0, HasDerivWithinAt γ' (sisVectorField A β δ (γ' t)) (Ici 0) t) →
      EqOn γ' (sisFlowRaw A β δ hA_nonneg hβ hδ x₀ hx₀) (Ici 0) :=
  Classical.choose_spec (existsUnique_sis_solution hA_nonneg hβ hδ hx₀)

/-- Globally defined continuous-time SIS semiflow on $[0, 1]^n$: for non-negative $A$, $\beta \ge
0$, $\delta \ge 0$, and $x_0 \in [0, 1]^n$, `sisFlow A β δ t x₀` is the value at $\max(t, 0)$ of
the unique forward solution of the closed-network SIS ODE starting at $x_0$; outside the valid
parameter/state domain it returns $x_0$ so that `Function.uncurry (sisFlow A β δ)` is globally
measurable. -/
noncomputable def sisFlow (A : Matrix (Fin n) (Fin n) ℝ) (β δ : ℝ)
    (t : ℝ) (x₀ : Fin n → ℝ) : Fin n → ℝ := by
  classical
  exact if h : (∀ i j : Fin n, 0 ≤ A i j) ∧ 0 ≤ β ∧ 0 ≤ δ ∧ x₀ ∈ unitCube n then
    sisFlowRaw A β δ h.1 h.2.1 h.2.2.1 x₀ h.2.2.2 (max t 0)
  else x₀

private lemma sisFlow_eq_raw {A : Matrix (Fin n) (Fin n) ℝ}
    (hA_nonneg : ∀ i j : Fin n, 0 ≤ A i j) {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ)
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ unitCube n) (t : ℝ) :
    sisFlow A β δ t x₀ = sisFlowRaw A β δ hA_nonneg hβ hδ x₀ hx₀ (max t 0) := by
  unfold sisFlow
  split_ifs with h
  · rfl
  · exact absurd ⟨hA_nonneg, hβ, hδ, hx₀⟩ h

theorem sisFlow_zero {A : Matrix (Fin n) (Fin n) ℝ}
    (hA_nonneg : ∀ i j : Fin n, 0 ≤ A i j) {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ)
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ unitCube n) :
    sisFlow A β δ 0 x₀ = x₀ := by
  rw [sisFlow_eq_raw hA_nonneg hβ hδ hx₀, max_self]
  exact (sisFlowRaw_spec A β δ hA_nonneg hβ hδ x₀ hx₀).1

theorem sisFlow_mem_unitCube {A : Matrix (Fin n) (Fin n) ℝ}
    (hA_nonneg : ∀ i j : Fin n, 0 ≤ A i j) {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ)
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ unitCube n) (t : ℝ) :
    sisFlow A β δ t x₀ ∈ unitCube n := by
  rw [sisFlow_eq_raw hA_nonneg hβ hδ hx₀]
  exact ((sisFlowRaw_spec A β δ hA_nonneg hβ hδ x₀ hx₀).2.1 (max t 0) (le_max_right t 0)).1

theorem hasDerivWithinAt_sisFlow {A : Matrix (Fin n) (Fin n) ℝ}
    (hA_nonneg : ∀ i j : Fin n, 0 ≤ A i j) {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ)
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ unitCube n) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ sisFlow A β δ s x₀)
      (sisVectorField A β δ (sisFlow A β δ t x₀)) (Ici 0) t := by
  have hraw := ((sisFlowRaw_spec A β δ hA_nonneg hβ hδ x₀ hx₀).2.1 t ht).2.hasDerivWithinAt
    (s := Ici 0)
  have hcongr : EqOn (fun s ↦ sisFlow A β δ s x₀)
      (sisFlowRaw A β δ hA_nonneg hβ hδ x₀ hx₀) (Ici 0) := by
    intro s hs
    dsimp only
    rw [sisFlow_eq_raw hA_nonneg hβ hδ hx₀ s, max_eq_left hs]
  have hval : sisFlow A β δ t x₀ = sisFlowRaw A β δ hA_nonneg hβ hδ x₀ hx₀ t := hcongr ht
  rw [hval]
  exact hraw.congr hcongr hval

theorem hasDerivAt_sisFlow_of_pos {A : Matrix (Fin n) (Fin n) ℝ}
    (hA_nonneg : ∀ i j : Fin n, 0 ≤ A i j) {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ)
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ unitCube n) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ sisFlow A β δ s x₀)
      (sisVectorField A β δ (sisFlow A β δ t x₀)) t :=
  (hasDerivWithinAt_sisFlow hA_nonneg hβ hδ hx₀ ht.le).hasDerivAt (Ici_mem_nhds ht)

theorem hasDerivAt_sisFlow_coord_of_pos {A : Matrix (Fin n) (Fin n) ℝ}
    (hA_nonneg : ∀ i j : Fin n, 0 ≤ A i j) {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ)
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ unitCube n) {t : ℝ} (ht : 0 < t) (i : Fin n) :
    HasDerivAt (fun s ↦ sisFlow A β δ s x₀ i)
      (sisVectorField A β δ (sisFlow A β δ t x₀) i) t :=
  (hasDerivAt_pi.mp (hasDerivAt_sisFlow_of_pos hA_nonneg hβ hδ hx₀ ht)) i

/-- Uniqueness of forward solutions: any curve solving the SIS ODE on $[0, \infty)$ starting at
$x_0 \in [0, 1]^n$ agrees with `sisFlow A β δ · x₀` on $[0, \infty)$. -/
theorem sisFlow_eq_of_hasDerivWithinAt {A : Matrix (Fin n) (Fin n) ℝ}
    (hA_nonneg : ∀ i j : Fin n, 0 ≤ A i j) {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ)
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ unitCube n) {γ : ℝ → Fin n → ℝ} (hγ0 : γ 0 = x₀)
    (hγ : ∀ t ≥ 0, HasDerivWithinAt γ (sisVectorField A β δ (γ t)) (Ici 0) t) :
    ∀ t ≥ 0, γ t = sisFlow A β δ t x₀ := by
  intro t ht
  rw [sisFlow_eq_raw hA_nonneg hβ hδ hx₀, max_eq_left ht]
  exact (sisFlowRaw_spec A β δ hA_nonneg hβ hδ x₀ hx₀).2.2 γ hγ0 hγ ht

/-- **Semigroup property** of the closed-network SIS semiflow: for $s, t \ge 0$ and
$x_0 \in [0, 1]^n$, $\Phi_{s + t}(x_0) = \Phi_t(\Phi_s(x_0))$. -/
theorem sisFlow_add {A : Matrix (Fin n) (Fin n) ℝ}
    (hA_nonneg : ∀ i j : Fin n, 0 ≤ A i j) {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ)
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ unitCube n) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    sisFlow A β δ (s + t) x₀ = sisFlow A β δ t (sisFlow A β δ s x₀) := by
  let y₀ : Fin n → ℝ := sisFlow A β δ s x₀
  have hy₀ : y₀ ∈ unitCube n := sisFlow_mem_unitCube hA_nonneg hβ hδ hx₀ s
  let γ : ℝ → Fin n → ℝ := fun τ ↦ sisFlow A β δ (s + τ) x₀
  have hγ0 : γ 0 = y₀ := by simp [γ, y₀]
  have hγ : ∀ τ ≥ 0, HasDerivWithinAt γ (sisVectorField A β δ (γ τ)) (Ici 0) τ := by
    intro τ hτ
    have hshift : HasDerivWithinAt (fun r ↦ s + r) 1 (Ici 0) τ := by
      simpa using ((hasDerivAt_id τ).const_add s).hasDerivWithinAt (s := Ici 0)
    have hmap : MapsTo (fun r ↦ s + r) (Ici 0) (Ici 0) := fun r hr ↦ add_nonneg hs hr
    have hflow := hasDerivWithinAt_sisFlow hA_nonneg hβ hδ hx₀ (add_nonneg hs hτ)
    simpa [γ, Function.comp_def] using hflow.scomp τ hshift hmap
  exact sisFlow_eq_of_hasDerivWithinAt hA_nonneg hβ hδ hy₀ hγ0 hγ t ht

/-- **Grönwall Lipschitz bound** in the initial condition for `sisFlow A β δ t` on $[0, 1]^n$. -/
theorem dist_sisFlow_le {A : Matrix (Fin n) (Fin n) ℝ}
    (hA_nonneg : ∀ i j : Fin n, 0 ≤ A i j) {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ)
    {x₀ y₀ : Fin n → ℝ} (hx₀ : x₀ ∈ unitCube n) (hy₀ : y₀ ∈ unitCube n) {t : ℝ} (ht : 0 ≤ t) :
    dist (sisFlow A β δ t x₀) (sisFlow A β δ t y₀) ≤
      dist x₀ y₀ * Real.exp ((δ + 2 * β * ∑ i : Fin n, ∑ j : Fin n, A i j) * t) := by
  have hS : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, A i j :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hA_nonneg i j
  have hL_nonneg : 0 ≤ δ + 2 * β * ∑ i : Fin n, ∑ j : Fin n, A i j := by positivity
  have hcont_x : ContinuousOn (fun s ↦ sisFlow A β δ s x₀) (Icc 0 t) := fun s hs ↦
    ((hasDerivWithinAt_sisFlow hA_nonneg hβ hδ hx₀ hs.1).continuousWithinAt).mono
      (fun u hu ↦ hu.1)
  have hcont_y : ContinuousOn (fun s ↦ sisFlow A β δ s y₀) (Icc 0 t) := fun s hs ↦
    ((hasDerivWithinAt_sisFlow hA_nonneg hβ hδ hy₀ hs.1).continuousWithinAt).mono
      (fun u hu ↦ hu.1)
  have hgron := dist_le_of_trajectories_ODE_of_mem
    (K := sisLipConst A β δ) (v := fun _ ↦ sisVectorField A β δ) (s := fun _ ↦ unitCube n)
    (fun _ _ ↦ lipschitzOnWith_sisVectorField hA_nonneg hβ hδ)
    hcont_x
    (fun s hs ↦
      (hasDerivWithinAt_sisFlow hA_nonneg hβ hδ hx₀ hs.1).mono (Ici_subset_Ici.mpr hs.1))
    (fun s _ ↦ sisFlow_mem_unitCube hA_nonneg hβ hδ hx₀ s)
    hcont_y
    (fun s hs ↦
      (hasDerivWithinAt_sisFlow hA_nonneg hβ hδ hy₀ hs.1).mono (Ici_subset_Ici.mpr hs.1))
    (fun s _ ↦ sisFlow_mem_unitCube hA_nonneg hβ hδ hy₀ s)
    (by rw [sisFlow_zero hA_nonneg hβ hδ hx₀, sisFlow_zero hA_nonneg hβ hδ hy₀])
    t ⟨ht, le_rfl⟩
  simpa [sisLipConst, Real.coe_toNNReal _ hL_nonneg] using hgron

/-- For each fixed $t \ge 0$, `sisFlow A β δ t` is Lipschitz on $[0, 1]^n$. -/
theorem lipschitzOn_sisFlow {A : Matrix (Fin n) (Fin n) ℝ}
    (hA_nonneg : ∀ i j : Fin n, 0 ≤ A i j) {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ)
    {t : ℝ} (ht : 0 ≤ t) :
    LipschitzOnWith
      (Real.toNNReal (Real.exp ((δ + 2 * β * ∑ i : Fin n, ∑ j : Fin n, A i j) * t)))
      (sisFlow A β δ t) (unitCube n) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  rw [Real.coe_toNNReal _ (Real.exp_pos _).le, mul_comm]
  exact dist_sisFlow_le hA_nonneg hβ hδ hx hy ht

/-- Time-Lipschitz bound for `sisFlow A β δ · x₀` on $\mathbb{R}$. -/
private lemma dist_sisFlow_time_le {A : Matrix (Fin n) (Fin n) ℝ}
    (hA_nonneg : ∀ i j : Fin n, 0 ≤ A i j) {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ)
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ unitCube n) (s t : ℝ) :
    dist (sisFlow A β δ s x₀) (sisFlow A β δ t x₀) ≤
      (δ + β * ∑ a : Fin n, ∑ b : Fin n, A a b) * |max s 0 - max t 0| := by
  let M : ℝ := δ + β * ∑ a : Fin n, ∑ b : Fin n, A a b
  have hS : 0 ≤ ∑ a : Fin n, ∑ b : Fin n, A a b :=
    Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ hA_nonneg a b
  have hM : 0 ≤ M := by positivity
  have hdiff : ∀ u ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun r ↦ sisFlow A β δ r x₀)
        (sisVectorField A β δ (sisFlow A β δ u x₀)) (Ici 0) u :=
    fun u hu ↦ hasDerivWithinAt_sisFlow hA_nonneg hβ hδ hx₀ hu
  have hbound : ∀ u ∈ Ici (0 : ℝ), ‖sisVectorField A β δ (sisFlow A β δ u x₀)‖ ≤ M :=
    fun u _ ↦ norm_sisVectorField_le_on_unitCube hA_nonneg hβ hδ
      (sisFlow_mem_unitCube hA_nonneg hβ hδ hx₀ u)
  have hmvt := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hdiff hbound (le_max_right t 0) (le_max_right s 0)
  have hrew : sisFlow A β δ (max s 0) x₀ = sisFlow A β δ s x₀ ∧
      sisFlow A β δ (max t 0) x₀ = sisFlow A β δ t x₀ := by
    constructor <;> rw [sisFlow_eq_raw hA_nonneg hβ hδ hx₀, sisFlow_eq_raw hA_nonneg hβ hδ hx₀,
      max_eq_left (le_max_right _ 0)]
  rw [hrew.1, hrew.2] at hmvt
  simpa [dist_eq_norm, Real.norm_eq_abs] using hmvt

/-- Joint continuity of the SIS semiflow `(t, x₀) ↦ sisFlow A β δ t x₀` on
$\mathbb{R} \times [0, 1]^n$. -/
theorem continuousOn_sisFlow {A : Matrix (Fin n) (Fin n) ℝ}
    (hA_nonneg : ∀ i j : Fin n, 0 ≤ A i j) {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ) :
    ContinuousOn (Function.uncurry (sisFlow A β δ)) (Set.univ ×ˢ unitCube n) := by
  rw [Metric.continuousOn_iff]
  rintro ⟨t₀, x₀⟩ ⟨_, hx₀⟩ ε hε
  let L : ℝ := δ + 2 * β * ∑ i : Fin n, ∑ j : Fin n, A i j
  let M : ℝ := δ + β * ∑ i : Fin n, ∑ j : Fin n, A i j
  have hS : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, A i j :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hA_nonneg i j
  have hL : 0 ≤ L := by positivity
  have hM : 0 ≤ M := by positivity
  let C₁ : ℝ := Real.exp (L * (max t₀ 0 + 1))
  have hC₁ : 0 < C₁ := Real.exp_pos _
  let η : ℝ := min 1 (min (ε / (2 * C₁)) (ε / (2 * (M + 1))))
  have hη : 0 < η := by positivity
  refine ⟨η, hη, ?_⟩
  rintro ⟨t, x⟩ ⟨_, hx⟩ hdist
  have hdt : |t - t₀| < η := by
    have h1 : dist t t₀ ≤ dist (t, x) (t₀, x₀) := le_max_left _ _
    rw [Real.dist_eq] at h1
    exact lt_of_le_of_lt h1 hdist
  have hdx : dist x x₀ < η := lt_of_le_of_lt (le_max_right _ _) hdist
  have hmax_le : max t 0 ≤ max t₀ 0 + 1 := by
    have hη1 : η ≤ 1 := min_le_left _ _
    have htle : t ≤ t₀ + 1 := by linarith [(abs_lt.mp hdt).2]
    exact max_le (htle.trans (by linarith [le_max_left t₀ 0])) (by linarith [le_max_right t₀ 0])
  have hmax_diff : |max t 0 - max t₀ 0| ≤ |t - t₀| := by
    simpa [Real.dist_eq] using
      (LipschitzWith.id.max (LipschitzWith.const (0 : ℝ))).dist_le_mul t t₀
  have hstep1 : dist (sisFlow A β δ t x) (sisFlow A β δ t x₀) < ε / 2 := by
    have hrew : sisFlow A β δ t x = sisFlow A β δ (max t 0) x ∧
        sisFlow A β δ t x₀ = sisFlow A β δ (max t 0) x₀ := by
      constructor <;>
        rw [sisFlow_eq_raw hA_nonneg hβ hδ ‹_›, sisFlow_eq_raw hA_nonneg hβ hδ ‹_›,
          max_eq_left (le_max_right _ 0)]
    rw [hrew.1, hrew.2]
    have hgron := dist_sisFlow_le hA_nonneg hβ hδ hx hx₀ (le_max_right t 0)
    have hexp_le : Real.exp (L * max t 0) ≤ C₁ :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hmax_le hL)
    have hdx_lt : dist x x₀ < ε / (2 * C₁) :=
      lt_of_lt_of_le hdx ((min_le_right _ _).trans (min_le_left _ _))
    calc dist (sisFlow A β δ (max t 0) x) (sisFlow A β δ (max t 0) x₀)
        ≤ dist x x₀ * Real.exp (L * max t 0) := hgron
      _ ≤ dist x x₀ * C₁ := mul_le_mul_of_nonneg_left hexp_le dist_nonneg
      _ < (ε / (2 * C₁)) * C₁ := mul_lt_mul_of_pos_right hdx_lt hC₁
      _ = ε / 2 := by field_simp [hC₁.ne']
  have hstep2 : dist (sisFlow A β δ t x₀) (sisFlow A β δ t₀ x₀) < ε / 2 := by
    have hdt_lt : |t - t₀| < ε / (2 * (M + 1)) :=
      lt_of_lt_of_le hdt ((min_le_right _ _).trans (min_le_right _ _))
    have hM1 : 0 < M + 1 := by linarith
    calc dist (sisFlow A β δ t x₀) (sisFlow A β δ t₀ x₀)
        ≤ M * |max t 0 - max t₀ 0| := dist_sisFlow_time_le hA_nonneg hβ hδ hx₀ t t₀
      _ ≤ M * |t - t₀| := mul_le_mul_of_nonneg_left hmax_diff hM
      _ ≤ (M + 1) * |t - t₀| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < (M + 1) * (ε / (2 * (M + 1))) := mul_lt_mul_of_pos_left hdt_lt hM1
      _ = ε / 2 := by field_simp [hM1.ne']
  calc dist (sisFlow A β δ t x) (sisFlow A β δ t₀ x₀)
      ≤ dist (sisFlow A β δ t x) (sisFlow A β δ t x₀) +
          dist (sisFlow A β δ t x₀) (sisFlow A β δ t₀ x₀) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hstep1 hstep2
    _ = ε := add_halves ε

/-- **Global joint measurability** of the SIS semiflow `(t, x₀) ↦ sisFlow A β δ t x₀` on
$\mathbb{R} \times \mathbb{R}^n$. -/
theorem measurable_sisFlow (A : Matrix (Fin n) (Fin n) ℝ) (β δ : ℝ) :
    Measurable (Function.uncurry (sisFlow A β δ)) := by
  classical
  by_cases hpar : (∀ i j : Fin n, 0 ≤ A i j) ∧ 0 ≤ β ∧ 0 ≤ δ
  · let S : Set (ℝ × (Fin n → ℝ)) := Set.univ ×ˢ unitCube n
    have hS_meas : MeasurableSet S := MeasurableSet.univ.prod (measurableSet_unitCube n)
    have hcont : ContinuousOn (Function.uncurry (sisFlow A β δ)) S :=
      continuousOn_sisFlow hpar.1 hpar.2.1 hpar.2.2
    have hrestr : Measurable (S.domRestrict (Function.uncurry (sisFlow A β δ))) :=
      (continuousOn_iff_continuous_domRestrict.mp hcont).measurable
    intro u hu
    have hsplit : Function.uncurry (sisFlow A β δ) ⁻¹' u =
        (S ∩ Function.uncurry (sisFlow A β δ) ⁻¹' u) ∪ (Sᶜ ∩ Prod.snd ⁻¹' u) := by
      ext ⟨t, x⟩
      by_cases hx : x ∈ unitCube n
      · have hmem : (t, x) ∈ S := ⟨Set.mem_univ t, hx⟩
        simp [hmem]
      · have hmem : (t, x) ∉ S := by simp [S, hx]
        have hval : Function.uncurry (sisFlow A β δ) (t, x) = x := by
          change sisFlow A β δ t x = x
          unfold sisFlow
          split_ifs with h
          · exact absurd h.2.2.2 hx
          · rfl
        simp [hmem, hval]
    rw [hsplit]
    refine MeasurableSet.union ?_ (hS_meas.compl.inter (measurable_snd hu))
    have himg : S ∩ Function.uncurry (sisFlow A β δ) ⁻¹' u =
        Subtype.val '' ((S.domRestrict (Function.uncurry (sisFlow A β δ))) ⁻¹' u) := by
      ext p
      constructor
      · rintro ⟨hpS, hpu⟩
        exact ⟨⟨p, hpS⟩, hpu, rfl⟩
      · rintro ⟨⟨q, hqS⟩, hqu, rfl⟩
        exact ⟨hqS, hqu⟩
    rw [himg]
    exact (MeasurableEmbedding.subtype_coe hS_meas).measurableSet_image.mpr (hrestr hu)
  · have hEq : Function.uncurry (sisFlow A β δ) = Prod.snd := by
      funext ⟨t, x⟩
      change sisFlow A β δ t x = x
      unfold sisFlow
      split_ifs with h
      · exact absurd ⟨h.1, h.2.1, h.2.2.1⟩ hpar
      · rfl
    rw [hEq]
    exact measurable_snd

end Semiflow

/-! ### Stability Application to the Global SIS Semiflow -/

section StabilityApplication

variable {n : ℕ}

/-- Global exponential and asymptotic stability of the disease-free equilibrium along the
closed-network SIS semiflow `sisFlow`: under $\lambda_1 \frac{\beta}{\delta} < 1$, every
trajectory starting in $[0, 1]^n$ satisfies the exponential Lyapunov decay bound and converges
to $0$ coordinatewise. -/
theorem prop_stability_epidemics_sisFlow [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hA_nonneg : ∀ i j : Fin n, 0 ≤ A i j)
    {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 < δ)
    (hstab : hA.maxEigenvalue * (β / δ) < 1)
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ unitCube n) :
    (∀ t ≥ 0,
      aggregateV (sisFlow A β δ t x₀) ≤
        aggregateV x₀ * Real.exp (2 * (β * hA.maxEigenvalue - δ) * t)) ∧
      Tendsto (fun t ↦ aggregateV (sisFlow A β δ t x₀)) atTop (𝓝 0) ∧
      ∀ i : Fin n, Tendsto (fun t ↦ sisFlow A β δ t x₀ i) atTop (𝓝 0) := by
  have h := prop_stability_epidemics hA hA_nonneg hβ hδ hstab
    (x := fun t ↦ sisFlow A β δ t x₀)
    (fun t ht ↦ hasDerivWithinAt_pi.mp (hasDerivWithinAt_sisFlow hA_nonneg hβ hδ.le hx₀ ht))
    (fun t _ ↦ mem_unitCube.mp (sisFlow_mem_unitCube hA_nonneg hβ hδ.le hx₀ t))
  rwa [sisFlow_zero hA_nonneg hβ hδ.le hx₀] at h

/-- Non-degenerate subcritical deterministic witness instantiating `prop_stability_epidemics`
along `sisFlow` on the connected 2-agent network `twoNodeAdj` with $\beta = 1/2$, $\delta = 1$,
and initial state $x_0 = (1, 1/2) \in [0, 1]^2 \setminus \{0\}$. -/
theorem prop_stability_epidemics_sisFlow_twoNode_witness :
    let x₀ : Fin 2 → ℝ := ![1, 1 / 2]
    x₀ ∈ unitCube 2 ∧ x₀ ≠ 0 ∧
      twoNodeAdj_isHermitian.maxEigenvalue * ((1 / 2 : ℝ) / 1) < 1 ∧
      (∀ t ≥ 0,
        aggregateV (sisFlow twoNodeAdj (1 / 2) 1 t x₀) ≤
          aggregateV x₀ *
            Real.exp (2 * ((1 / 2 : ℝ) * twoNodeAdj_isHermitian.maxEigenvalue - 1) * t)) ∧
      Tendsto (fun t ↦ aggregateV (sisFlow twoNodeAdj (1 / 2) 1 t x₀)) atTop (𝓝 0) ∧
      ∀ i : Fin 2, Tendsto (fun t ↦ sisFlow twoNodeAdj (1 / 2) 1 t x₀ i) atTop (𝓝 0) := by
  intro x₀
  have hx₀ : x₀ ∈ unitCube 2 := by
    rw [mem_unitCube]
    intro i
    fin_cases i
    · simp [x₀]
    · simp [x₀]
      norm_num
  have hx₀_ne : x₀ ≠ 0 := by
    intro h
    have h0 := congr_fun h 0
    simp [x₀] at h0
  have hstab : twoNodeAdj_isHermitian.maxEigenvalue * ((1 / 2 : ℝ) / 1) < 1 := by
    rw [maxEigenvalue_twoNodeAdj]
    norm_num
  have hflow := prop_stability_epidemics_sisFlow twoNodeAdj_isHermitian twoNodeAdj_nonneg
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) < 1) hstab hx₀
  exact ⟨hx₀, hx₀_ne, hstab, hflow.1, hflow.2.1, hflow.2.2⟩

end StabilityApplication

end Papers.arxiv_2403_16727
