module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Nitzsche, Bernadette N Hahn,
   "Dynamic image reconstruction in MPI with RESESOP-Kaczmarz", arXiv:2401.14202,
   https://arxiv.org/abs/2401.14202. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.StripeProjection.ResesopKaczmarz
public import Papers.arxiv_2401_14202.DiscreteModel

import Mathlib.Analysis.InnerProductSpace.Convex

/-!
# Dynamic MPI Uncertainty Estimation and Two-Direction RESESOP-Kaczmarz Reconstruction

Formalization of the data-driven uncertainty estimation (`\zeta_i`), two-search-direction choice
(`J_n = \{n_-, n\}`), nonnegative orthant positivity projection (`K = \mathbb{R}_+^M`),
convergence and finite-step termination theorems for dynamic Magnetic Particle Imaging (MPI)
reconstruction, and the Algorithm 1 stripe-center discrepancy counterexample from Sections 2.2
and 2.3 of Marius Nitzsche and Bernadette N. Hahn, *Dynamic image reconstruction in MPI with
RESESOP-Kaczmarz* (`arXiv:2401.14202`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- Data-driven total inexactness estimation (Section 2.3.1):
  - `frameUncertainty`, `frameUncertainty_def`, `frameUncertainty_zero`,
    `frameUncertainty_nonneg`, `frameUncertainty_le_noise_add_motion`
  - `comparableSubframeDiff`, `cubicHermiteEval`, `subframeCubicUncertainty`,
    `subframeCubicUncertainty_nat`, `subframeCubicUncertainty_eq_zero_of_stationary`
  - `rkMseUncertainty`, `rkMseUncertainty_nonneg`, `rkMseUncertainty_self`
- Two-search-direction selection and positivity-constrained RESESOP-Kaczmarz (Sections 2.3.2–2.3.3):
  - `lastActiveIdx`, `lastActiveIdx_le`, `twoSearchDirSet`, `twoSearchDirSet_subset_Iic`,
    `self_mem_twoSearchDirSet`, `dynamicMpiSearchDir_eq`
  - `dynamicMpiResesopIter`, `dynamicMpiResesopTilde`, `dynamicMpiResesopIter_mem_posOrthant`
- Main dynamic MPI convergence, finite termination, and concrete witness:
  - `dynamicMpiResesop_stripe_containment`, `dynamicMpiResesop_fejer_monotone`,
    `dynamicMpiResesop_finite_termination`, `dynamicMpiResesop_exact_convergence`,
    `dynamicMpiResesop_twoFrame_witness`
- Compiled Algorithm 1 stripe-center stall counterexample
  (`README.md#formalization-notes`):
  - `rawAlg1StripeCenter`, `rawAlg1Step`, `mem_rawAlg1Stripe_self`, `rawAlg1Step_eq_self`,
    `rawAlg1_stalls_while_resesop_advances`

## Source correspondence (exact `arXiv:2401.14202`)

- Section 2.3.1: `frameUncertainty`, `frameUncertainty_le_noise_add_motion`,
  `comparableSubframeDiff`, `cubicHermiteEval`, `subframeCubicUncertainty`,
  `subframeCubicUncertainty_nat`, `rkMseUncertainty`.
- Section 2.3.2 & Section 2.3.3 (`J_n = \{n_-, n\}`, positivity constraint): `lastActiveIdx`,
  `twoSearchDirSet`, `dynamicMpiSearchDir_eq`, `dynamicMpiResesopIter`,
  `dynamicMpiResesopIter_mem_posOrthant`.
- Section 2.2 (`\label{Sec:II-II}`, Algorithm 1 `\label{alg:res}` with `\tau = 1.001`):
  `dynamicMpiResesop_stripe_containment`, `dynamicMpiResesop_fejer_monotone`,
  `dynamicMpiResesop_finite_termination`, `dynamicMpiResesop_exact_convergence`,
  `dynamicMpiResesop_twoFrame_witness`.

## Formalization Notes

- Algorithm 1 (`\label{alg:res}`, line 306) prints
  `\alpha_{n,j} = \langle u_{n,j}, c_{(n)} \rangle`, for which `c_{(n)}` lies in every stripe
  `H(u_{n,j}, \alpha_{n,j}, \xi_{n,j})` and `P_{H_{(n)}^{\eta,\delta}}(c_{(n)}) = c_{(n)}` stalls
  identically at `c_{(0)}` (`rawAlg1Step_eq_self`, `rawAlg1_stalls_while_resesop_advances`).
  Replacing `\alpha_{n,j}` by the RESESOP stripe center
  `\langle r_j, v_{[j]}^\delta \rangle = \langle u_{n,j}, c_{(j)} \rangle - \|r_j\|^2` from
  Section 2.2 yields active updates and finite-step convergence.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2401_14202

open Filter PaperLib.InnerProductSpace PaperLib.Optimization
open scoped InnerProductSpace Topology

/-! ### 1. Data-driven total inexactness estimation -/

/-- Full-frame data-difference uncertainty estimator `ζ_i := ‖v_0 - v_i‖` comparing the initial
frame measurement `v_0` with frame `i` (`Section 2.3.1`). -/
def frameUncertainty {Nτ : ℕ} [NeZero Nτ] {Y : Type*} [NormedAddCommGroup Y]
    (v : Fin Nτ → Y) (i : Fin Nτ) : ℝ :=
  ‖v 0 - v i‖

/-- Defining formula for `frameUncertainty`. -/
theorem frameUncertainty_def {Nτ : ℕ} [NeZero Nτ] {Y : Type*} [NormedAddCommGroup Y]
    (v : Fin Nτ → Y) (i : Fin Nτ) :
    frameUncertainty v i = ‖v 0 - v i‖ :=
  rfl

/-- At the reference frame `i = 0`, `frameUncertainty v 0 = 0`. -/
@[simp]
theorem frameUncertainty_zero {Nτ : ℕ} [NeZero Nτ] {Y : Type*} [NormedAddCommGroup Y]
    (v : Fin Nτ → Y) :
    frameUncertainty v 0 = 0 := by
  simp [frameUncertainty]

/-- Nonnegativity of `frameUncertainty`. -/
theorem frameUncertainty_nonneg {Nτ : ℕ} [NeZero Nτ] {Y : Type*} [NormedAddCommGroup Y]
    (v : Fin Nτ → Y) (i : Fin Nτ) :
    0 ≤ frameUncertainty v i :=
  norm_nonneg _

/-- Noise-and-motion decomposition bound for `frameUncertainty`: when `A_0 = A_i` is the common
static system matrix, `v_0^{exact} = A_0 c_0`, `v_i^{exact} = A_{i, Γ} c_0`,
`‖v_0 - v_0^{exact}‖ ≤ δ_0`, `‖v_i - v_i^{exact}‖ ≤ δ_i`, `‖A_i - A_{i, Γ}‖ ≤ η_i`, and
`‖c_0‖ ≤ ρ`, the data-driven estimate satisfies `ζ_i ≤ δ_0 + (η_i * ρ + δ_i)`. -/
theorem frameUncertainty_le_noise_add_motion {Nτ : ℕ} [NeZero Nτ]
    {H Y : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A AΓ : Fin Nτ → H →L[ℝ] Y) (v_exact vδ : Fin Nτ → Y)
    (η δ : Fin Nτ → ℝ) (ρ : ℝ) (c₀ : H) (i : Fin Nτ)
    (hstat : A 0 = A i) (hv0 : v_exact 0 = A 0 c₀) (hvi : v_exact i = AΓ i c₀)
    (hnoise0 : ‖v_exact 0 - vδ 0‖ ≤ δ 0) (hnoisei : ‖v_exact i - vδ i‖ ≤ δ i)
    (hA : ‖A i - AΓ i‖ ≤ η i) (hc₀ : ‖c₀‖ ≤ ρ) :
    frameUncertainty vδ i ≤ δ 0 + (η i * ρ + δ i) := by
  have hη : 0 ≤ η i := (norm_nonneg _).trans hA
  have hdecomp : vδ 0 - vδ i =
      (vδ 0 - v_exact 0) + (A i - AΓ i) c₀ + (v_exact i - vδ i) := by
    rw [hv0, hvi, hstat]
    simp only [sub_apply]
    abel
  calc
    frameUncertainty vδ i = ‖vδ 0 - vδ i‖ := rfl
    _ = ‖(vδ 0 - v_exact 0) + (A i - AΓ i) c₀ + (v_exact i - vδ i)‖ := by rw [hdecomp]
    _ ≤ ‖(vδ 0 - v_exact 0) + (A i - AΓ i) c₀‖ + ‖v_exact i - vδ i‖ := norm_add_le _ _
    _ ≤ ‖vδ 0 - v_exact 0‖ + ‖(A i - AΓ i) c₀‖ + ‖v_exact i - vδ i‖ := by
      gcongr
      exact norm_add_le _ _
    _ = ‖v_exact 0 - vδ 0‖ + ‖(A i - AΓ i) c₀‖ + ‖v_exact i - vδ i‖ := by rw [norm_sub_rev]
    _ ≤ δ 0 + ‖A i - AΓ i‖ * ‖c₀‖ + δ i := by
      gcongr
      exact ContinuousLinearMap.le_opNorm _ _
    _ ≤ δ 0 + η i * ‖c₀‖ + δ i := by
      gcongr
    _ ≤ δ 0 + (η i * ρ + δ i) := by
      have hm : η i * ‖c₀‖ ≤ η i * ρ := mul_le_mul_of_nonneg_left hc₀ hη
      linarith

/-- Pairwise discrepancy `‖v_{(0, s)} - v_{(f, s)}‖` between comparable subframe fragments at the
same intra-frame phase `s : Fin k` across frames `0` and `f` (`Section 2.3.1`). -/
def comparableSubframeDiff {Nframes k : ℕ} [NeZero Nframes] {Y : Type*} [NormedAddCommGroup Y]
    (v : Fin Nframes × Fin k → Y) (f : Fin Nframes) (s : Fin k) : ℝ :=
  ‖v (0, s) - v (f, s)‖

/-- Evaluation of a standard cubic Hermite polynomial segment on `[0, 1]` with endpoint values
`y₀, y₁` and endpoint slopes `m₀, m₁`. -/
def cubicHermiteEval (y₀ y₁ m₀ m₁ t : ℝ) : ℝ :=
  (2 * t ^ 3 - 3 * t ^ 2 + 1) * y₀ + (t ^ 3 - 2 * t ^ 2 + t) * m₀ +
    (-2 * t ^ 3 + 3 * t ^ 2) * y₁ + (t ^ 3 - t ^ 2) * m₁

/-- Exact endpoint interpolation `cubicHermiteEval y₀ y₁ m₀ m₁ 0 = y₀`. -/
@[simp]
theorem cubicHermiteEval_zero (y₀ y₁ m₀ m₁ : ℝ) :
    cubicHermiteEval y₀ y₁ m₀ m₁ 0 = y₀ := by
  simp [cubicHermiteEval]

/-- Exact endpoint interpolation `cubicHermiteEval y₀ y₁ m₀ m₁ 1 = y₁`. -/
@[simp]
theorem cubicHermiteEval_one (y₀ y₁ m₀ m₁ : ℝ) :
    cubicHermiteEval y₀ y₁ m₀ m₁ 1 = y₁ := by
  simp [cubicHermiteEval]
  ring

/-- Vanishing of `cubicHermiteEval` when endpoint values and slopes are zero. -/
@[simp]
theorem cubicHermiteEval_zero_all (t : ℝ) :
    cubicHermiteEval 0 0 0 0 t = 0 := by
  simp [cubicHermiteEval]

/-- Piecewise cubic Hermite interpolation of comparable subframe fragment discrepancies across
frame index `x ∈ [0, Nframes - 1]` for fixed intra-frame phase `s : Fin k`, using Catmull--Rom
finite-difference slopes (`Section 2.3.1`). -/
def subframeCubicUncertainty {Nframes k : ℕ} [NeZero Nframes]
    {Y : Type*} [NormedAddCommGroup Y]
    (v : Fin Nframes × Fin k → Y) (s : Fin k) (x : ℝ) : ℝ :=
  let val : ℕ → ℝ := fun f ↦
    if hf : f < Nframes then comparableSubframeDiff v ⟨f, hf⟩ s else 0
  let slope : ℕ → ℝ := fun f ↦
    if f = 0 then val 1 - val 0
    else if f + 1 < Nframes then (val (f + 1) - val (f - 1)) / 2
    else val f - val (f - 1)
  let f : ℕ := min (Nat.floor (max x 0)) (Nframes - 1)
  if f + 1 < Nframes then
    cubicHermiteEval (val f) (val (f + 1)) (slope f) (slope (f + 1)) (max x 0 - (f : ℝ))
  else
    val f

/-- Exact node interpolation: at every integer frame node `f : Fin Nframes`,
`subframeCubicUncertainty v s f` recovers `comparableSubframeDiff v f s`. -/
theorem subframeCubicUncertainty_nat {Nframes k : ℕ} [NeZero Nframes]
    {Y : Type*} [NormedAddCommGroup Y]
    (v : Fin Nframes × Fin k → Y) (f : Fin Nframes) (s : Fin k) :
    subframeCubicUncertainty v s (f.val : ℝ) = comparableSubframeDiff v f s := by
  have hf_nonneg : (0 : ℝ) ≤ (f.val : ℝ) := Nat.cast_nonneg f.val
  have hmax : max (f.val : ℝ) 0 = (f.val : ℝ) := max_eq_left hf_nonneg
  have hfloor : Nat.floor (max (f.val : ℝ) 0) = f.val := by
    rw [hmax, Nat.floor_natCast]
  have hmin : min (Nat.floor (max (f.val : ℝ) 0)) (Nframes - 1) = f.val := by
    rw [hfloor]
    exact Nat.min_eq_left (Nat.le_sub_one_of_lt f.isLt)
  dsimp only [subframeCubicUncertainty]
  rw [hmin, hmax, sub_self]
  by_cases hf1 : f.val + 1 < Nframes
  · simp [hf1, f.isLt]
  · simp [hf1, f.isLt]

/-- When data is stationary across frames (`v (f, s) = v (0, s)`), the cubic subframe uncertainty
interpolant vanishes identically. -/
theorem subframeCubicUncertainty_eq_zero_of_stationary {Nframes k : ℕ} [NeZero Nframes]
    {Y : Type*} [NormedAddCommGroup Y]
    (v : Fin Nframes × Fin k → Y) (s : Fin k)
    (hstat : ∀ f : Fin Nframes, v (f, s) = v (0, s)) (x : ℝ) :
    subframeCubicUncertainty v s x = 0 := by
  have hval : ∀ m : ℕ,
      (if hm : m < Nframes then comparableSubframeDiff v ⟨m, hm⟩ s else (0 : ℝ)) = 0 := by
    intro m
    split_ifs with hm
    · simp [comparableSubframeDiff, hstat ⟨m, hm⟩]
    · rfl
  dsimp only [subframeCubicUncertainty]
  simp only [hval, sub_self, zero_div, ite_self]
  split_ifs
  · exact cubicHermiteEval_zero_all _
  · rfl

/-- Alternative mean-squared-error uncertainty estimator
`ζ_i^{RK} := (1 / M) * ‖c_0^{RK} - c_i^{RK}‖²` computed from preliminary regularized Kaczmarz
reconstructions (`Section 2.3.1`). -/
def rkMseUncertainty {M : ℕ} (c₀ cᵢ : EuclideanSpace ℝ (Fin M)) : ℝ :=
  (1 / (M : ℝ)) * ‖c₀ - cᵢ‖ ^ 2

/-- Nonnegativity of `rkMseUncertainty`. -/
theorem rkMseUncertainty_nonneg {M : ℕ} (c₀ cᵢ : EuclideanSpace ℝ (Fin M)) :
    0 ≤ rkMseUncertainty c₀ cᵢ := by
  unfold rkMseUncertainty
  positivity

/-- Vanishing of `rkMseUncertainty` when `cᵢ = c₀`. -/
@[simp]
theorem rkMseUncertainty_self {M : ℕ} (c₀ : EuclideanSpace ℝ (Fin M)) :
    rkMseUncertainty c₀ c₀ = 0 := by
  simp [rkMseUncertainty]

/-! ### 2. Two-search-direction choice `J_n = {n_-, n}` and positivity-constrained RESESOP -/

/-- Most recent step index `n_- ≤ n` at which the discrepancy principle failed (defaulting to `0`
if no strictly earlier step was active), matching `Section 2.3.2`. -/
def lastActiveIdx {Nτ M : ℕ} [NeZero Nτ] {N : Fin Nτ → ℕ}
    (A : ∀ i : Fin Nτ, Matrix (Fin (N i * 3)) (Fin M) ℝ)
    (vδ : ∀ i : Fin Nτ, EuclideanSpace ℝ (Fin (N i * 3)))
    (η δ : Fin Nτ → ℝ) (ρ τ : ℝ) (seq : ℕ → EuclideanSpace ℝ (Fin M)) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    let i := resesopModIdx Nτ n
    if τ * (η i * ρ + δ i) < ‖subproblemOp (A i) (seq n) - vδ i‖ then
      n
    else
      lastActiveIdx A vδ η δ ρ τ seq n

/-- Every `lastActiveIdx` satisfies `n_- ≤ n`. -/
theorem lastActiveIdx_le {Nτ M : ℕ} [NeZero Nτ] {N : Fin Nτ → ℕ}
    (A : ∀ i : Fin Nτ, Matrix (Fin (N i * 3)) (Fin M) ℝ)
    (vδ : ∀ i : Fin Nτ, EuclideanSpace ℝ (Fin (N i * 3)))
    (η δ : Fin Nτ → ℝ) (ρ τ : ℝ) (seq : ℕ → EuclideanSpace ℝ (Fin M)) :
    ∀ n : ℕ, lastActiveIdx A vδ η δ ρ τ seq n ≤ n
  | 0 => le_rfl
  | n + 1 => by
    simp only [lastActiveIdx]
    split_ifs
    · exact Nat.le_succ n
    · exact (lastActiveIdx_le A vδ η δ ρ τ seq n).trans (Nat.le_succ n)

/-- Two-search-direction index set `J_n := {n_-, n}` (`Section 2.3.2`). -/
def twoSearchDirSet (nPrev n : ℕ) : Finset ℕ :=
  {nPrev, n}

/-- Membership of the current step index `n` in `twoSearchDirSet nPrev n`. -/
@[simp]
theorem self_mem_twoSearchDirSet (nPrev n : ℕ) :
    n ∈ twoSearchDirSet nPrev n := by
  simp [twoSearchDirSet]

/-- Whenever `nPrev ≤ n`, every element of `twoSearchDirSet nPrev n` lies in `Finset.Iic n`. -/
theorem twoSearchDirSet_subset_Iic {nPrev n : ℕ} (h : nPrev ≤ n) :
    twoSearchDirSet nPrev n ⊆ Finset.Iic n := by
  intro j hj
  simp only [twoSearchDirSet, Finset.mem_insert, Finset.mem_singleton] at hj
  simp only [Finset.mem_Iic]
  rcases hj with rfl | rfl
  · exact h
  · exact le_rfl

/-- Search direction identity matching Section 2.3.2:
`u_{n, j} = A_{[j]}^* (A_{[j]} c_{(j)} - v_{[j]}^δ)`. -/
theorem dynamicMpiSearchDir_eq {Nτ M : ℕ} [NeZero Nτ] {N : Fin Nτ → ℕ}
    (A : ∀ i : Fin Nτ, Matrix (Fin (N i * 3)) (Fin M) ℝ)
    (vδ : ∀ i : Fin Nτ, EuclideanSpace ℝ (Fin (N i * 3)))
    (seq : ℕ → EuclideanSpace ℝ (Fin M)) (j : ℕ) :
    resesopDir (subproblemOp (A (resesopModIdx Nτ j))) (vδ (resesopModIdx Nτ j)) (seq j) =
      (subproblemOp (A (resesopModIdx Nτ j))).adjoint
        (subproblemOp (A (resesopModIdx Nτ j)) (seq j) - vδ (resesopModIdx Nτ j)) :=
  rfl

/-- Positivity-constrained RESESOP-Kaczmarz iterate sequence `c_{(n)} ∈ ℝ_+^M` for dynamic MPI
(`Section 2.2` Algorithm 1 with discrepancy threshold `τ = 1001 / 1000` and `Section 2.3.3`
projection onto `posOrthant M`). -/
def dynamicMpiResesopIter {Nτ M : ℕ} [NeZero Nτ] {N : Fin Nτ → ℕ}
    (A : ∀ i : Fin Nτ, Matrix (Fin (N i * 3)) (Fin M) ℝ)
    (vδ : ∀ i : Fin Nτ, EuclideanSpace ℝ (Fin (N i * 3)))
    (η δ : Fin Nτ → ℝ) (ρ : ℝ) (J : ℕ → Finset ℕ)
    (c₀ : EuclideanSpace ℝ (Fin M)) (n : ℕ) : EuclideanSpace ℝ (Fin M) :=
  resesopIter (fun i ↦ subproblemOp (A i)) vδ η δ ρ (1001 / 1000 : ℝ) (posOrthant M) J c₀ n

/-- Intermediate stripe-projected iterate `c~_{(n)}` for dynamic MPI RESESOP-Kaczmarz. -/
def dynamicMpiResesopTilde {Nτ M : ℕ} [NeZero Nτ] {N : Fin Nτ → ℕ}
    (A : ∀ i : Fin Nτ, Matrix (Fin (N i * 3)) (Fin M) ℝ)
    (vδ : ∀ i : Fin Nτ, EuclideanSpace ℝ (Fin (N i * 3)))
    (η δ : Fin Nτ → ℝ) (ρ : ℝ) (J : ℕ → Finset ℕ)
    (c₀ : EuclideanSpace ℝ (Fin M)) (n : ℕ) : EuclideanSpace ℝ (Fin M) :=
  resesopTilde (fun i ↦ subproblemOp (A i)) vδ η δ ρ (1001 / 1000 : ℝ) (posOrthant M) J c₀ n

/-- Every iterate `n ≥ 1` (and `n ≥ 0` when `c₀ ∈ posOrthant M`) satisfies the MPI positivity
constraint `0 ≤ c_{(n)} m` for all voxels `m : Fin M`. -/
theorem dynamicMpiResesopIter_mem_posOrthant {Nτ M : ℕ} [NeZero Nτ] {N : Fin Nτ → ℕ}
    (A : ∀ i : Fin Nτ, Matrix (Fin (N i * 3)) (Fin M) ℝ)
    (vδ : ∀ i : Fin Nτ, EuclideanSpace ℝ (Fin (N i * 3)))
    (η δ : Fin Nτ → ℝ) (ρ : ℝ) (J : ℕ → Finset ℕ)
    {c₀ : EuclideanSpace ℝ (Fin M)} (hc₀ : c₀ ∈ posOrthant M) (n : ℕ) :
    dynamicMpiResesopIter A vδ η δ ρ J c₀ n ∈ posOrthant M := by
  cases n with
  | zero => exact hc₀
  | succ k =>
    exact resesopIter_succ_mem (fun i ↦ subproblemOp (A i)) vδ η δ ρ (1001 / 1000 : ℝ)
      ⟨0, zero_mem_posOrthant M⟩ (isClosed_posOrthant M) (convex_posOrthant M) J c₀ k

/-! ### 3. Dynamic MPI convergence, finite termination, and concrete witness -/

/-- **Universal stripe containment for dynamic MPI**: any nonnegative reference concentration
`cStar ∈ posOrthant M` with `‖cStar‖ ≤ ρ` solving `MotionCoupledSystem AΓ cStar v` lies in every
RESESOP stripe constructed from `(A, vδ, η, δ, ρ)`. -/
theorem dynamicMpiResesop_stripe_containment {Nτ M : ℕ} [NeZero Nτ] {N : Fin Nτ → ℕ}
    (A AΓ : ∀ i : Fin Nτ, Matrix (Fin (N i * 3)) (Fin M) ℝ)
    (v vδ : ∀ i : Fin Nτ, EuclideanSpace ℝ (Fin (N i * 3)))
    (η δ : Fin Nτ → ℝ) (ρ : ℝ) (J : ℕ → Finset ℕ)
    (c₀ : EuclideanSpace ℝ (Fin M))
    (hA : ∀ i, ‖subproblemOp (AΓ i) - subproblemOp (A i)‖ ≤ η i)
    (hv : ∀ i, ‖v i - vδ i‖ ≤ δ i)
    {cStar : EuclideanSpace ℝ (Fin M)} (hcStar_norm : ‖cStar‖ ≤ ρ)
    (hcStar_sol : MotionCoupledSystem AΓ cStar v) (j : ℕ) :
    cStar ∈ resesopStripe (subproblemOp (A (resesopModIdx Nτ j)))
      (vδ (resesopModIdx Nτ j)) (η (resesopModIdx Nτ j)) (δ (resesopModIdx Nτ j)) ρ
      (dynamicMpiResesopIter A vδ η δ ρ J c₀ j) := by
  let j₀ := resesopModIdx Nτ j
  exact mem_resesopStripe_of_sol (A := subproblemOp (AΓ j₀)) (Aη := subproblemOp (A j₀))
    (v := v j₀) (vδ := vδ j₀) (η := η j₀) (δ := δ j₀) (ρ := ρ)
    (hcStar_sol j₀) (hA j₀) (hv j₀) hcStar_norm (dynamicMpiResesopIter A vδ η δ ρ J c₀ j)

/-- **Two-stage Pythagorean Fejér monotonicity for dynamic MPI**:
`‖c_{(n+1)} - cStar‖² + ‖c_{(n+1)} - c~_{(n)}‖² + ‖c~_{(n)} - c_{(n)}‖² ≤ ‖c_{(n)} - cStar‖²`. -/
theorem dynamicMpiResesop_fejer_monotone {Nτ M : ℕ} [NeZero Nτ] {N : Fin Nτ → ℕ}
    (A AΓ : ∀ i : Fin Nτ, Matrix (Fin (N i * 3)) (Fin M) ℝ)
    (v vδ : ∀ i : Fin Nτ, EuclideanSpace ℝ (Fin (N i * 3)))
    (η δ : Fin Nτ → ℝ) (ρ : ℝ) (J : ℕ → Finset ℕ)
    (c₀ : EuclideanSpace ℝ (Fin M))
    (hA : ∀ i, ‖subproblemOp (AΓ i) - subproblemOp (A i)‖ ≤ η i)
    (hv : ∀ i, ‖v i - vδ i‖ ≤ δ i)
    {cStar : EuclideanSpace ℝ (Fin M)} (hcStarK : cStar ∈ posOrthant M)
    (hcStar_norm : ‖cStar‖ ≤ ρ) (hcStar_sol : MotionCoupledSystem AΓ cStar v) (n : ℕ) :
    ‖dynamicMpiResesopIter A vδ η δ ρ J c₀ (n + 1) - cStar‖ ^ 2 +
      ‖dynamicMpiResesopIter A vδ η δ ρ J c₀ (n + 1) -
        dynamicMpiResesopTilde A vδ η δ ρ J c₀ n‖ ^ 2 +
      ‖dynamicMpiResesopTilde A vδ η δ ρ J c₀ n -
        dynamicMpiResesopIter A vδ η δ ρ J c₀ n‖ ^ 2 ≤
      ‖dynamicMpiResesopIter A vδ η δ ρ J c₀ n - cStar‖ ^ 2 :=
  norm_resesopIter_succ_sub_sq_add_le (A := fun i ↦ subproblemOp (AΓ i))
    (Aη := fun i ↦ subproblemOp (A i)) (v := v) (vδ := vδ) (η := η) (δ := δ) (ρ := ρ)
    (1001 / 1000 : ℝ) J c₀ (isClosed_posOrthant M) (convex_posOrthant M)
    hA hv hcStarK hcStar_norm hcStar_sol n

/-- **Finite-step termination of dynamic MPI RESESOP-Kaczmarz**: starting from `c_{(0)} = 0` with
discrepancy factor `τ = 1.001`, positivity projection onto `ℝ_+^M`, two-direction search sets
`J n = {n_-, n}`, and positive total inexactness bounds `0 < η_i * ρ + δ_i`, the iteration stops in
finitely many steps `n_* ≤ Nτ * K_act` at a nonnegative concentration `c_{(n_*)} ∈ ℝ_+^M` whose
static residuals satisfy `‖A_i c_{(n_*)} - v_i^δ‖ ≤ 1.001 * (η_i * ρ + δ_i)` for all `i`. -/
theorem dynamicMpiResesop_finite_termination {Nτ M : ℕ} [NeZero Nτ] {N : Fin Nτ → ℕ}
    (A AΓ : ∀ i : Fin Nτ, Matrix (Fin (N i * 3)) (Fin M) ℝ)
    (v vδ : ∀ i : Fin Nτ, EuclideanSpace ℝ (Fin (N i * 3)))
    (η δ : Fin Nτ → ℝ) (ρ : ℝ) (nPrev : ℕ → ℕ)
    (hnoise : ∀ i, 0 < η i * ρ + δ i)
    (hA : ∀ i, ‖subproblemOp (AΓ i) - subproblemOp (A i)‖ ≤ η i)
    (hv : ∀ i, ‖v i - vδ i‖ ≤ δ i)
    {cStar : EuclideanSpace ℝ (Fin M)} (hcStarK : cStar ∈ posOrthant M)
    (hcStar_norm : ‖cStar‖ ≤ ρ) (hcStar_sol : MotionCoupledSystem AΓ cStar v) :
    let J : ℕ → Finset ℕ := fun n ↦ twoSearchDirSet (nPrev n) n
    let epsMin : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i : Fin Nτ ↦ η i * ρ + δ i)
    let MPlus : ℝ := max (1 : ℝ)
      (Finset.univ.sup' Finset.univ_nonempty (fun i : Fin Nτ ↦ ‖subproblemOp (A i)‖))
    let Kact : ℕ := Nat.floor (MPlus ^ 2 * ‖(0 : EuclideanSpace ℝ (Fin M)) - cStar‖ ^ 2 /
      (((1001 / 1000 : ℝ) - 1) ^ 2 * epsMin ^ 2))
    ∃ nStar ≤ Nτ * Kact,
      (∀ n ≥ nStar, dynamicMpiResesopIter A vδ η δ ρ J 0 n =
        dynamicMpiResesopIter A vδ η δ ρ J 0 nStar) ∧
      dynamicMpiResesopIter A vδ η δ ρ J 0 nStar ∈ posOrthant M ∧
      ∀ i : Fin Nτ,
        ‖subproblemOp (A i) (dynamicMpiResesopIter A vδ η δ ρ J 0 nStar) - vδ i‖ ≤
          (1001 / 1000 : ℝ) * (η i * ρ + δ i) :=
  exists_resesopIter_eq_const_and_norm_le_of_mem (A := fun i ↦ subproblemOp (AΓ i))
    (Aη := fun i ↦ subproblemOp (A i)) (v := v) (vδ := vδ) (η := η) (δ := δ) (ρ := ρ)
    (τ := (1001 / 1000 : ℝ)) (posOrthant M) (fun n ↦ twoSearchDirSet (nPrev n) n)
    (zero_mem_posOrthant M) (by norm_num) hnoise (isClosed_posOrthant M) (convex_posOrthant M)
    hA hv hcStarK hcStar_norm hcStar_sol (fun n ↦ self_mem_twoSearchDirSet (nPrev n) n)

/-- **Exact-data subproblem residual convergence for dynamic MPI**: when model inexactness and
data noise vanish (`η = 0`, `δ = 0`), every subproblem residual `‖A_{i, Γ} c_{(n)} - v_i‖`
converges to `0` as `n → ∞`. -/
theorem dynamicMpiResesop_exact_convergence {Nτ M : ℕ} [NeZero Nτ] {N : Fin Nτ → ℕ}
    (A AΓ : ∀ i : Fin Nτ, Matrix (Fin (N i * 3)) (Fin M) ℝ)
    (v vδ : ∀ i : Fin Nτ, EuclideanSpace ℝ (Fin (N i * 3)))
    (η δ : Fin Nτ → ℝ) (ρ : ℝ) (nPrev : ℕ → ℕ)
    (hη : ∀ i, η i = 0) (hδ : ∀ i, δ i = 0)
    (hA : ∀ i, ‖subproblemOp (AΓ i) - subproblemOp (A i)‖ ≤ η i)
    (hv : ∀ i, ‖v i - vδ i‖ ≤ δ i)
    {cStar : EuclideanSpace ℝ (Fin M)} (hcStarK : cStar ∈ posOrthant M)
    (hcStar_norm : ‖cStar‖ ≤ ρ) (hcStar_sol : MotionCoupledSystem AΓ cStar v) (i : Fin Nτ) :
    Tendsto (fun n ↦ ‖subproblemOp (AΓ i)
      (dynamicMpiResesopIter A vδ η δ ρ (fun m ↦ twoSearchDirSet (nPrev m) m) 0 n) - v i‖)
      atTop (𝓝 0) :=
  tendsto_norm_apply_resesopIter_sub_exact (A := fun k ↦ subproblemOp (AΓ k))
    (Aη := fun k ↦ subproblemOp (A k)) (v := v) (vδ := vδ) (η := η) (δ := δ) (ρ := ρ)
    (1001 / 1000 : ℝ) (fun m ↦ twoSearchDirSet (nPrev m) m) 0 hη hδ
    (isClosed_posOrthant M) (convex_posOrthant M) hA hv hcStarK hcStar_norm hcStar_sol
    (fun m ↦ self_mem_twoSearchDirSet (nPrev m) m) i

/-- Concrete joint non-vacuity witness for `dynamicMpiResesop_finite_termination` on the
two-voxel, two-frame dynamic MPI system with diagonal static calibration `A_i = diag(1, 1)` on
coils `0, 1`, cyclic voxel swap `cyclicSwapMatrix`, reference concentration
`cStar = (1, 0) ∈ ℝ_+^2`, and `c_{(0)} = 0`. -/
theorem dynamicMpiResesop_twoFrame_witness :
    let A : ∀ _ : Fin 2, Matrix (Fin (1 * 3)) (Fin 2) ℝ := fun _ ↦
      Matrix.of fun r m ↦ if r.val = m.val then (1 : ℝ) else 0
    let AΓ : ∀ _ : Fin 2, Matrix (Fin (1 * 3)) (Fin 2) ℝ :=
      motionSubproblemMatrix A cyclicSwapMatrix
    let cStar : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let v : Fin 2 → EuclideanSpace ℝ (Fin (1 * 3)) :=
      fun i ↦ subproblemOp (AΓ i) cStar
    let η : Fin 2 → ℝ := ![0, 2]
    let δ : Fin 2 → ℝ := ![1 / 4, 1 / 4]
    cStar ∈ posOrthant 2 ∧
      ‖cStar‖ ≤ 1 ∧
      MotionCoupledSystem AΓ cStar v ∧
      (∀ i, ‖subproblemOp (AΓ i) - subproblemOp (A i)‖ ≤ η i) ∧
      ∃ nStar : ℕ, ∀ i : Fin 2,
        ‖subproblemOp (A i) (dynamicMpiResesopIter A v η δ 1 (fun n ↦ {0, n}) 0 nStar) - v i‖ ≤
          (1001 / 1000 : ℝ) * (η i * 1 + δ i) := by
  dsimp only
  let A : ∀ _ : Fin 2, Matrix (Fin (1 * 3)) (Fin 2) ℝ := fun _ ↦
    Matrix.of fun r m ↦ if r.val = m.val then (1 : ℝ) else 0
  let AΓ : ∀ i : Fin 2, Matrix (Fin (1 * 3)) (Fin 2) ℝ :=
    motionSubproblemMatrix A cyclicSwapMatrix
  set cStar : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let v : Fin 2 → EuclideanSpace ℝ (Fin (1 * 3)) :=
    fun i ↦ subproblemOp (AΓ i) cStar
  let η : Fin 2 → ℝ := ![0, 2]
  let δ : Fin 2 → ℝ := ![1 / 4, 1 / 4]
  have hcStarK : cStar ∈ posOrthant 2 := by
    intro k
    fin_cases k <;> simp [cStar]
  have hcStar_norm : ‖cStar‖ ≤ 1 := by
    have hsq : ‖cStar‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [cStar]
    nlinarith [norm_nonneg cStar]
  have hA_bound : ∀ i : Fin 2, ‖subproblemOp (AΓ i) - subproblemOp (A i)‖ ≤ η i := by
    intro i
    fin_cases i
    · change ‖subproblemOp (AΓ 0) - subproblemOp (A 0)‖ ≤ η 0
      have heq : subproblemOp (AΓ 0) = subproblemOp (A 0) := by
        ext x r
        rw [motionSubproblemOp_apply]
        simp [subproblemOp_apply, Fin.sum_univ_two]
      rw [heq, sub_self, norm_zero]
      simp [η]
    · change ‖subproblemOp (AΓ 1) - subproblemOp (A 1)‖ ≤ η 1
      refine ContinuousLinearMap.opNorm_le_bound _ (by simp [η]) fun x ↦ ?_
      have hsq : ‖(subproblemOp (AΓ 1) - subproblemOp (A 1)) x‖ ^ 2 ≤ (η 1 * ‖x‖) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, mul_pow,
          EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        dsimp only [AΓ]
        simp [sub_apply, subproblemOp_apply, A, η, Fin.sum_univ_two]
        norm_num
        nlinarith [sq_nonneg (x.ofLp 0 + x.ofLp 1)]
      exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (by simp [η]) (norm_nonneg x))).2
  obtain ⟨nStar, _, _, _, hres⟩ :=
    dynamicMpiResesop_finite_termination A AΓ v v η δ 1 (fun _ ↦ 0)
      (fun i ↦ by fin_cases i <;> simp [η, δ]; norm_num)
      hA_bound (fun i ↦ by fin_cases i <;> simp [δ]) hcStarK hcStar_norm (fun _ ↦ rfl)
  exact ⟨hcStarK, hcStar_norm, fun _ ↦ rfl, hA_bound, nStar, hres⟩

/-! ### 4. Compiled Algorithm 1 stripe-center discrepancy and stall proof
(`README.md#formalization-notes`) -/

/-- Literal stripe-center formula `α_{n,j}^{raw} := ⟪u_{n,j}, c_{(n)}⟫_ℝ` printed in Algorithm 1
(`\label{alg:res}`, line 306 of `arxiv_submission.tex`), evaluating the inner product against the
current iterate `c_{(n)}` rather than `c_{(j)}` with residual subtraction `- ‖r_j‖²`. -/
def rawAlg1StripeCenter {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u cCurr : H) : ℝ :=
  ⟪u, cCurr⟫_ℝ

/-- Single stripe-projection step using `rawAlg1StripeCenter` across `J_n`. -/
def rawAlg1Step {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (J : Finset ℕ) (u : ℕ → H) (ξ : ℕ → ℝ) (cCurr : H) : H :=
  PaperLib.NormedSpace.generalizedProj
    (stripeInter J u (fun j ↦ rawAlg1StripeCenter (u j) cCurr) ξ) cCurr

/-- For any half-width `ξ ≥ 0`, `cCurr` belongs to `stripe u (rawAlg1StripeCenter u cCurr) ξ`. -/
theorem mem_rawAlg1Stripe_self {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u cCurr : H) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    cCurr ∈ stripe u (rawAlg1StripeCenter u cCurr) ξ := by
  simp [mem_stripe_iff, rawAlg1StripeCenter, hξ]

/-- **Unconditional stall of literal Algorithm 1**: whenever `ξ j ≥ 0` for all `j ∈ J`,
`cCurr` already lies in the stripe intersection `⋂ j ∈ J, H(u_j, ⟪u_j, cCurr⟫, ξ_j)`, so
metric projection returns `rawAlg1Step J u ξ cCurr = cCurr` on every step without updating. -/
theorem rawAlg1Step_eq_self {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (J : Finset ℕ) (u : ℕ → H) (ξ : ℕ → ℝ) (cCurr : H)
    (hξ : ∀ j ∈ J, 0 ≤ ξ j) :
    rawAlg1Step J u ξ cCurr = cCurr := by
  have hmem : cCurr ∈ stripeInter J u (fun j ↦ rawAlg1StripeCenter (u j) cCurr) ξ := by
    rw [mem_stripeInter_iff]
    exact fun j hj ↦ mem_rawAlg1Stripe_self (u j) cCurr (hξ j hj)
  exact PaperLib.NormedSpace.generalizedProj_eq_self hmem

/-- **Counterexample contrasting literal Algorithm 1 with corrected RESESOP**: on the 1D
problem `A = id`, `v = vδ = 1`, `η = 0`, `δ = 1/4`, `ρ = 1`, `τ = 1.001`, starting from
`c_{(0)} = 0`, the literal Algorithm 1 update `rawAlg1Step` stalls at `0`
(with residual `1 > 0.25025`), whereas the RESESOP update with
`α_{0,0} = ⟪r_0, vδ_0⟫ = ⟪u_{0,0}, c_{(0)}⟫ - ‖r_0‖² = -1` immediately steps to `3/4`
inside the discrepancy tolerance `1.001 * (1/4)`. -/
theorem rawAlg1_stalls_while_resesop_advances :
    let A : Fin 1 → ℝ →L[ℝ] ℝ := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
    let vδ : Fin 1 → ℝ := ![1]
    let η : Fin 1 → ℝ := ![0]
    let δ : Fin 1 → ℝ := ![1 / 4]
    let u₀ : ℝ := resesopDir (A 0) (vδ 0) 0
    let ξ₀ : ℝ := resesopWidth (A 0) (vδ 0) (η 0) (δ 0) 1 0
    rawAlg1Step {0} (fun _ ↦ u₀) (fun _ ↦ ξ₀) 0 = 0 ∧
      resesopIter A vδ η δ 1 (1001 / 1000 : ℝ) Set.univ (fun n ↦ {n}) 0 1 = 3 / 4 := by
  dsimp only
  let A : Fin 1 → ℝ →L[ℝ] ℝ := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
  let vδ : Fin 1 → ℝ := ![1]
  let η : Fin 1 → ℝ := ![0]
  let δ : Fin 1 → ℝ := ![1 / 4]
  let u₀ : ℝ := resesopDir (A 0) (vδ 0) 0
  let ξ₀ : ℝ := resesopWidth (A 0) (vδ 0) (η 0) (δ 0) 1 0
  have hξ₀ : 0 ≤ ξ₀ := by
    simp [ξ₀, resesopWidth_def, η, δ]
  have hstall : rawAlg1Step {0} (fun _ ↦ u₀) (fun _ ↦ ξ₀) 0 = 0 :=
    rawAlg1Step_eq_self {0} (fun _ ↦ u₀) (fun _ ↦ ξ₀) 0 (fun _ _ ↦ hξ₀)
  have hadv : resesopIter A vδ η δ 1 (1001 / 1000 : ℝ) Set.univ (fun n ↦ {n}) 0 1 = 3 / 4 := by
    have hmod0 : resesopModIdx 1 0 = 0 := rfl
    have hr0 : A 0 0 - vδ 0 = -1 := by simp [A, vδ]
    have hact0 : (1001 / 1000 : ℝ) * (η (resesopModIdx 1 0) * 1 + δ (resesopModIdx 1 0)) <
        ‖A (resesopModIdx 1 0) 0 - vδ (resesopModIdx 1 0)‖ := by
      rw [hmod0, hr0]
      simp [η, δ]
      norm_num
    have hadj : (ContinuousLinearMap.id ℝ ℝ).adjoint (-1 : ℝ) = -1 := by
      have hinner : ⟪(1 : ℝ), (ContinuousLinearMap.id ℝ ℝ).adjoint (-1 : ℝ)⟫_ℝ =
          ⟪ContinuousLinearMap.id ℝ ℝ (1 : ℝ), (-1 : ℝ)⟫_ℝ :=
        ContinuousLinearMap.adjoint_inner_right (ContinuousLinearMap.id ℝ ℝ) 1 (-1)
      simpa using hinner
    have hdir0 : resesopDir (A (resesopModIdx 1 0)) (vδ (resesopModIdx 1 0)) 0 = -1 := by
      rw [hmod0, resesopDir_def, hr0]
      exact hadj
    have hdir0_ne : resesopDir (A (resesopModIdx 1 0)) (vδ (resesopModIdx 1 0)) 0 ≠ 0 := by
      rw [hdir0]
      norm_num
    have hform := resesopTilde_singleton_eq A vδ η δ 1 (1001 / 1000 : ℝ) Set.univ
      (fun n ↦ {n}) 0 (n := 0) rfl (by norm_num) (by rw [hmod0]; simp [η, δ]) hact0 hdir0_ne
    dsimp only at hform
    rw [hmod0] at hform hdir0
    change resesopTilde A vδ η δ 1 (1001 / 1000 : ℝ) Set.univ (fun n ↦ {n}) 0 0 =
      0 - (‖A 0 0 - vδ 0‖ * (‖A 0 0 - vδ 0‖ - (η 0 * 1 + δ 0)) /
        ‖resesopDir (A 0) (vδ 0) 0‖ ^ 2) • resesopDir (A 0) (vδ 0) 0 at hform
    rw [hr0, hdir0] at hform
    rw [resesopIter_succ, PaperLib.NormedSpace.generalizedProj_eq_self (Set.mem_univ _), hform]
    simp [η, δ]
    norm_num
  exact ⟨hstall, hadv⟩

end Papers.arxiv_2401_14202
