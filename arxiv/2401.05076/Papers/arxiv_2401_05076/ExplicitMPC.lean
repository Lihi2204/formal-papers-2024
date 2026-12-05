module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Daniela Lupu and Ion Necoara, "Exact representation and efficient approximations of linear model
predictive control laws via HardTanh type deep neural networks", arXiv:2401.05076 (v1),
https://arxiv.org/abs/2401.05076 (Systems and Control Letters, 2024). Original paper copyright (c)
2024 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2401_05076.UnfoldedHTNN

import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
import Mathlib.Algebra.Order.Star.Real
import Papers.arxiv_2401_05076.ExactRepresentation

/-!
# Explicit Multi-Parametric MPC Laws and End-to-End Exact HardTanh Network Representation

This module connects the condensed linear model predictive control (MPC) quadratic program of
Section 2 with the min-max lattice and feed-forward HardTanh deep neural network (`HTNN`) theory of
Section 3 in Lupu and Necoara, *Exact representation and efficient approximations of linear model
predictive control laws via HardTanh type deep neural networks* (`arXiv:2401.05076v1`):

1. **Box-constrained parametric QP optimal control and KKT characterization (Section 2, Eq. (4))**:
   for $\mathbf{H} \succ 0$, $Q_2 \in \mathbb{R}^{\nu \times n_x}$, and box
   $[\underline{\mathbf{u}}, \overline{\mathbf{u}}]$, `Optimization.mpcOptControl` maps $x_0$ to
   $\mathbf{u}^*(x_0)$, characterized by the box variational inequality and coordinatewise KKT sign
   conditions.
2. **Global Lipschitz continuity**: $\|\mathbf{u}^*(x_1) - \mathbf{u}^*(x_2)\|_2 \le
   (\|Q_2\|_2 / \mu)\,\|x_1 - x_2\|_2$, yielding `LipschitzWith` regularity and continuity.
3. **Explicit active-set piecewise-affine partition (Section 2.1, Eq. `\label{pwl}`)**:
   signatures $\sigma : \mathrm{Fin}\,\nu \to \mathrm{Fin}\,3$ induce $3^\nu$ explicit affine laws
   $G_\sigma x_0 + g_\sigma$ and closed convex polyhedral critical regions $\mathcal{R}_\sigma$
   covering $\mathbb{R}^{n_x}$ with $\mathbf{u}^*(x_0) = G_\sigma x_0 + g_\sigma$ on
   $\mathcal{R}_\sigma$.
4. **Min-max representation and exact `HTNN` realization (Section 2.1, Eq. `\label{pwl-mm}`;
   Section 3, Theorems 1–2 and Eq. `\label{mm-htnn}`)**:
   every coordinate of $\mathbf{u}^*(x_0)$ is min-max affine, and on any compact state set
   $\mathbb{X} \subseteq \mathbb{R}^{n_x}$, $\mathbf{u}^*(x_0)$ is represented identically by a
   `HardTanhNetwork` within the explicit complexity bounds of Section 3.
5. **Condensed linear MPC bridge and oscillating-mass witness (Sections 2–5)**:
   instantiating on $(A, B, Q, P, R)$ ($Q, P \succeq 0$, $R \succ 0$) connects `HardTanhNetwork`
   exact representation to `mpcCost`, and a discretized oscillating-mass benchmark from Section 5
   witnesses joint non-affine exact `HTNN` representation and accelerated `U-HTNN` convergence.

## Main declarations

- `Papers.arxiv_2401_05076.mpcOptControl`, `Papers.arxiv_2401_05076.mpcOptControl_mem_box`,
  `Papers.arxiv_2401_05076.mpcOptControl_isMin`, `Papers.arxiv_2401_05076.mpcOptControl_unique`,
  `Papers.arxiv_2401_05076.mpcOptControl_vi`, `Papers.arxiv_2401_05076.mpcOptControl_vi_iff`,
  `Papers.arxiv_2401_05076.box_vi_iff_coord_kkt`, `Papers.arxiv_2401_05076.mpcOptControl_kkt_iff`.
- `Papers.arxiv_2401_05076.eucNorm_mpcOptControl_sub_le`,
  `Papers.arxiv_2401_05076.exists_lipschitz_mpcOptControl`,
  `Papers.arxiv_2401_05076.lipschitz_mpcOptControl`,
  `Papers.arxiv_2401_05076.continuous_mpcOptControl`.
- `Papers.arxiv_2401_05076.activeSetMatrix`, `Papers.arxiv_2401_05076.activeSetMatrix_posDef`,
  `Papers.arxiv_2401_05076.mpcFeedbackGain`, `Papers.arxiv_2401_05076.mpcFeedbackOffset`,
  `Papers.arxiv_2401_05076.mpcCriticalRegion`, `Papers.arxiv_2401_05076.mpcRegionMatrix`,
  `Papers.arxiv_2401_05076.mpcRegionBound`,
  `Papers.arxiv_2401_05076.mpcCriticalRegion_eq_polyhedron`,
  `Papers.arxiv_2401_05076.isClosed_mpcCriticalRegion`,
  `Papers.arxiv_2401_05076.convex_mpcCriticalRegion`,
  `Papers.arxiv_2401_05076.mpcOptControl_eq_on_criticalRegion`,
  `Papers.arxiv_2401_05076.exists_mem_mpcCriticalRegion`,
  `Papers.arxiv_2401_05076.exists_active_signature_eq`,
  `Papers.arxiv_2401_05076.iUnion_mpcCriticalRegion_eq_univ`,
  `Papers.arxiv_2401_05076.iUnion_inter_mpcCriticalRegion_eq`.
- `Papers.arxiv_2401_05076.isMinMaxAffineOn_univ_mpcOptControl`,
  `Papers.arxiv_2401_05076.isMinMaxAffineOn_mpcOptControl`,
  `Papers.arxiv_2401_05076.exists_minMax_mpcOptControl_of_cover`,
  `Papers.arxiv_2401_05076.exists_htnn_exact_mpcOptControl_of_cover`,
  `Papers.arxiv_2401_05076.exists_htnn_exact_mpcOptControl`.
- `Papers.arxiv_2401_05076.linearMPCOptControl`,
  `Papers.arxiv_2401_05076.linearMPCOptControl_mem_box`,
  `Papers.arxiv_2401_05076.linearMPCOptControl_minimizes_mpcCost`,
  `Papers.arxiv_2401_05076.exists_htnn_exact_linearMPC`,
  `Papers.arxiv_2401_05076.exists_htnn_exact_linearMPC_receding`,
  `Papers.arxiv_2401_05076.exists_oscillating_mass_mpc_witness`.

## Source correspondence

Corresponds to `main_rev1.tex` (`arXiv:2401.05076v1`):

- Section 2.1, Eq. (5) (lines 300–316): `Papers.arxiv_2401_05076.mpcOptControl`,
  `Papers.arxiv_2401_05076.mpcFeedbackGain`, `Papers.arxiv_2401_05076.mpcFeedbackOffset`,
  `Papers.arxiv_2401_05076.mpcCriticalRegion`,
  `Papers.arxiv_2401_05076.mpcCriticalRegion_eq_polyhedron`,
  `Papers.arxiv_2401_05076.mpcOptControl_eq_on_criticalRegion`,
  `Papers.arxiv_2401_05076.exists_active_signature_eq`,
  `Papers.arxiv_2401_05076.iUnion_inter_mpcCriticalRegion_eq`,
  `Papers.arxiv_2401_05076.continuous_mpcOptControl`.
- Section 2.1, Lemma 1 and Eq. (6) (lines 317–335):
  `Papers.arxiv_2401_05076.isMinMaxAffineOn_univ_mpcOptControl`,
  `Papers.arxiv_2401_05076.isMinMaxAffineOn_mpcOptControl`,
  `Papers.arxiv_2401_05076.exists_minMax_mpcOptControl_of_cover`.
- Section 3, Theorems 1–2 and Eq. (19) (lines 558–609):
  `Papers.arxiv_2401_05076.exists_htnn_exact_mpcOptControl_of_cover`,
  `Papers.arxiv_2401_05076.exists_htnn_exact_mpcOptControl`,
  `Papers.arxiv_2401_05076.exists_htnn_exact_linearMPC`,
  `Papers.arxiv_2401_05076.exists_htnn_exact_linearMPC_receding`.
- Section 5 (lines 785–822): `Papers.arxiv_2401_05076.exists_oscillating_mass_mpc_witness`.
-/

@[expose] public section

open Matrix Set Optimization
open scoped BigOperators Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_2401_05076

/-! ### 1. Box-constrained parametric QP optimal control and KKT characterization -/

section BoxMPCOptimalControl

variable {nx ν : ℕ}

/-- Parametric optimal control map $\mathbf{u}^*(x_0)$ of the box-constrained strictly convex QP
$\min_{\underline{\mathbf{u}} \le \mathbf{u} \le \overline{\mathbf{u}}}
\tfrac{1}{2}\mathbf{u}^\top H \mathbf{u} + (Q_2 x_0)^\top \mathbf{u}$. -/
noncomputable def mpcOptControl {H : Matrix (Fin ν) (Fin ν) ℝ} (hH : H.PosDef)
    (Q₂ : Matrix (Fin ν) (Fin nx) ℝ) {lo hi : Fin ν → ℝ} (hlohi : ∀ i, lo i ≤ hi i)
    (x₀ : Fin nx → ℝ) : Fin ν → ℝ :=
  (existsUnique_mpc_optimal_control hH (Q₂ *ᵥ x₀) hlohi).choose

/-- Defining formula for `Optimization.mpcOptControl`. -/
theorem mpcOptControl_def {H : Matrix (Fin ν) (Fin ν) ℝ} (hH : H.PosDef)
    (Q₂ : Matrix (Fin ν) (Fin nx) ℝ) {lo hi : Fin ν → ℝ} (hlohi : ∀ i, lo i ≤ hi i)
    (x₀ : Fin nx → ℝ) : mpcOptControl hH Q₂ hlohi x₀ =
      (existsUnique_mpc_optimal_control hH (Q₂ *ᵥ x₀) hlohi).choose := rfl

/-- Every coordinate of `mpcOptControl hH Q₂ hlohi x₀` lies in the box `[lo i, hi i]`. -/
theorem mpcOptControl_mem_box {H : Matrix (Fin ν) (Fin ν) ℝ} (hH : H.PosDef)
    (Q₂ : Matrix (Fin ν) (Fin nx) ℝ) {lo hi : Fin ν → ℝ} (hlohi : ∀ i, lo i ≤ hi i)
    (x₀ : Fin nx → ℝ) (i : Fin ν) : mpcOptControl hH Q₂ hlohi x₀ i ∈ Icc (lo i) (hi i) :=
  ((existsUnique_mpc_optimal_control hH (Q₂ *ᵥ x₀) hlohi).choose_spec.1).1 i

/-- Global optimality inequality of `mpcOptControl hH Q₂ hlohi x₀` over all box-feasible vectors. -/
theorem mpcOptControl_isMin {H : Matrix (Fin ν) (Fin ν) ℝ} (hH : H.PosDef)
    (Q₂ : Matrix (Fin ν) (Fin nx) ℝ) {lo hi : Fin ν → ℝ} (hlohi : ∀ i, lo i ≤ hi i)
    (x₀ : Fin nx → ℝ) {v : Fin ν → ℝ} (hv : ∀ i, v i ∈ Icc (lo i) (hi i)) :
    (1 / 2 : ℝ) * (mpcOptControl hH Q₂ hlohi x₀ ⬝ᵥ (H *ᵥ mpcOptControl hH Q₂ hlohi x₀)) +
        (Q₂ *ᵥ x₀) ⬝ᵥ mpcOptControl hH Q₂ hlohi x₀ ≤
      (1 / 2 : ℝ) * (v ⬝ᵥ (H *ᵥ v)) + (Q₂ *ᵥ x₀) ⬝ᵥ v :=
  ((existsUnique_mpc_optimal_control hH (Q₂ *ᵥ x₀) hlohi).choose_spec.1).2 v hv

/-- Uniqueness of `mpcOptControl hH Q₂ hlohi x₀` among box-feasible global minimizers. -/
theorem mpcOptControl_unique {H : Matrix (Fin ν) (Fin ν) ℝ} (hH : H.PosDef)
    (Q₂ : Matrix (Fin ν) (Fin nx) ℝ) {lo hi : Fin ν → ℝ} (hlohi : ∀ i, lo i ≤ hi i)
    (x₀ : Fin nx → ℝ) {u : Fin ν → ℝ} (hu_mem : ∀ i, u i ∈ Icc (lo i) (hi i))
    (hu_min : ∀ v : Fin ν → ℝ, (∀ i, v i ∈ Icc (lo i) (hi i)) →
      (1 / 2 : ℝ) * (u ⬝ᵥ (H *ᵥ u)) + (Q₂ *ᵥ x₀) ⬝ᵥ u ≤
        (1 / 2 : ℝ) * (v ⬝ᵥ (H *ᵥ v)) + (Q₂ *ᵥ x₀) ⬝ᵥ v) : u = mpcOptControl hH Q₂ hlohi x₀ :=
  (existsUnique_mpc_optimal_control hH (Q₂ *ᵥ x₀) hlohi).choose_spec.2 u ⟨hu_mem, hu_min⟩

/-- Box variational inequality characterization of `mpcOptControl`: a box-feasible vector `u`
equals `mpcOptControl hH Q₂ hlohi x₀` iff `0 ≤ (H *ᵥ u + Q₂ *ᵥ x₀) ⬝ᵥ (v - u)` for all `v` in the
box `[lo, hi]`. -/
theorem mpcOptControl_vi_iff {H : Matrix (Fin ν) (Fin ν) ℝ} (hH : H.PosDef)
    (Q₂ : Matrix (Fin ν) (Fin nx) ℝ) {lo hi : Fin ν → ℝ} (hlohi : ∀ i, lo i ≤ hi i)
    (x₀ : Fin nx → ℝ) {u : Fin ν → ℝ} (hu : ∀ i, u i ∈ Icc (lo i) (hi i)) :
    u = mpcOptControl hH Q₂ hlohi x₀ ↔
      ∀ v : Fin ν → ℝ, (∀ i, v i ∈ Icc (lo i) (hi i)) → 0 ≤ (H *ᵥ u + Q₂ *ᵥ x₀) ⬝ᵥ (v - u) := by
  have hHsymm : H.IsSymm := Matrix.isHermitian_iff_isSymm.mp hH.isHermitian
  set q := Q₂ *ᵥ x₀
  constructor
  · rintro rfl v hv
    let uStar := mpcOptControl hH Q₂ hlohi x₀
    let d : Fin ν → ℝ := v - uStar
    let c : ℝ := (H *ᵥ uStar + q) ⬝ᵥ d
    let qd : ℝ := (1 / 2 : ℝ) * (d ⬝ᵥ (H *ᵥ d))
    have hqd_nn : 0 ≤ qd := by
      have hnn : 0 ≤ d ⬝ᵥ (H *ᵥ d) := by simpa using hH.posSemidef.dotProduct_mulVec_nonneg d
      dsimp only [qd]; linarith
    change 0 ≤ c; by_contra hc_lt; push Not at hc_lt
    let t : ℝ := min 1 (-c / (2 * (qd + 1)))
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (neg_pos.mpr hc_lt) (by positivity))
    let w : Fin ν → ℝ := (1 - t) • uStar + t • v
    have hw_mem : ∀ i, w i ∈ Icc (lo i) (hi i) := fun i ↦
      convex_Icc (lo i) (hi i) (mpcOptControl_mem_box hH Q₂ hlohi x₀ i) (hv i)
        (sub_nonneg.mpr (min_le_left _ _)) ht_pos.le (sub_add_cancel 1 t)
    have hwu : w - uStar = t • d := by
      ext i; simp only [w, d, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hexp : qpObj H q w - qpObj H q uStar = t * c + t ^ 2 * qd := by
      rw [qpObj_sub_eq hHsymm q uStar w, hwu, add_comm q (H *ᵥ uStar), dotProduct_smul,
        mulVec_smul, smul_dotProduct, dotProduct_smul]; simp only [smul_eq_mul, c, qd]; ring
    have hw_min : qpObj H q uStar ≤ qpObj H q w := by
      rw [qpObj_def, qpObj_def]; linarith [mpcOptControl_isMin hH Q₂ hlohi x₀ hw_mem]
    have hquad_nn : 0 ≤ c + t * qd :=
      nonneg_of_mul_nonneg_right (by linarith : 0 ≤ t * (c + t * qd)) ht_pos
    have h2qd : t * (2 * (qd + 1)) ≤ -c := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    have h1 : (qd + 1) * (2 * t * qd) ≤ (qd + 1) * (-c) := by nlinarith
    linarith [le_of_mul_le_mul_left h1 (by positivity : 0 < qd + 1)]
  · intro hvi; refine mpcOptControl_unique hH Q₂ hlohi x₀ hu fun v hv ↦ ?_
    have hdiff := qpObj_sub_eq hHsymm q u v
    rw [qpObj_def, qpObj_def, add_comm q (H *ᵥ u)] at hdiff
    have hquad : 0 ≤ (v - u) ⬝ᵥ (H *ᵥ (v - u)) := by
      simpa using hH.posSemidef.dotProduct_mulVec_nonneg (v - u)
    linarith [hvi v hv]

/-- First-order box variational inequality satisfied by `mpcOptControl hH Q₂ hlohi x₀`. -/
theorem mpcOptControl_vi {H : Matrix (Fin ν) (Fin ν) ℝ} (hH : H.PosDef)
    (Q₂ : Matrix (Fin ν) (Fin nx) ℝ) {lo hi : Fin ν → ℝ} (hlohi : ∀ i, lo i ≤ hi i)
    (x₀ : Fin nx → ℝ) {v : Fin ν → ℝ} (hv : ∀ i, v i ∈ Icc (lo i) (hi i)) :
    0 ≤ (H *ᵥ mpcOptControl hH Q₂ hlohi x₀ + Q₂ *ᵥ x₀) ⬝ᵥ (v - mpcOptControl hH Q₂ hlohi x₀) :=
  (mpcOptControl_vi_iff hH Q₂ hlohi x₀ (mpcOptControl_mem_box hH Q₂ hlohi x₀)).mp rfl v hv

/-- Equivalence between a box variational inequality `0 ≤ g ⬝ᵥ (v - u)` on `[lo, hi]` and
coordinatewise Karush–Kuhn–Tucker complementarity/sign conditions. -/
theorem box_vi_iff_coord_kkt {lo hi u : Fin ν → ℝ} (hu : ∀ i, u i ∈ Icc (lo i) (hi i))
    (g : Fin ν → ℝ) :
    (∀ v : Fin ν → ℝ, (∀ i, v i ∈ Icc (lo i) (hi i)) → 0 ≤ g ⬝ᵥ (v - u)) ↔
      ∀ i : Fin ν, (0 < g i → u i = lo i) ∧ (g i < 0 → u i = hi i) ∧
        (lo i < u i ∧ u i < hi i → g i = 0) := by
  constructor
  · intro hvi i
    have hcoord : ∀ s ∈ Icc (lo i) (hi i), 0 ≤ g i * (s - u i) := fun s hs ↦ by
      let v : Fin ν → ℝ := Function.update u i s
      have hv : ∀ j, v j ∈ Icc (lo j) (hi j) := fun j ↦ by
        by_cases hji : j = i
        · subst hji; simpa [v] using hs
        · simpa [v, hji] using hu j
      have hdot : g ⬝ᵥ (v - u) = g i * (s - u i) := by
        simp only [dotProduct, Pi.sub_apply, v]; rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [hji]
        · intro hi_mem; exact absurd (Finset.mem_univ i) hi_mem
      linarith [hvi v hv]
    have h1 : 0 < g i → u i = lo i := fun hpos ↦ by
      linarith [(hu i).1, nonneg_of_mul_nonneg_right
        (hcoord (lo i) ⟨le_rfl, (hu i).1.trans (hu i).2⟩) hpos]
    have h2 : g i < 0 → u i = hi i := fun hneg ↦ by
      have hmul := hcoord (hi i) ⟨(hu i).1.trans (hu i).2, le_rfl⟩
      linarith [(hu i).2, nonneg_of_mul_nonneg_right (by linarith : 0 ≤ (-g i) * (u i - hi i))
        (neg_pos.mpr hneg)]
    refine ⟨h1, h2, fun ⟨hlo_lt, hhi_lt⟩ ↦ ?_⟩
    rcases lt_trichotomy (g i) 0 with hneg | hzero | hpos
    · linarith [h2 hneg]
    · exact hzero
    · linarith [h1 hpos]
  · intro hkkt v hv; simp only [dotProduct, Pi.sub_apply]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rcases lt_trichotomy (g i) 0 with hneg | hzero | hpos
    · rw [(hkkt i).2.1 hneg]; exact mul_nonneg_of_nonpos_of_nonpos hneg.le (sub_nonpos.mpr (hv i).2)
    · rw [hzero, zero_mul]
    · rw [(hkkt i).1 hpos]; exact mul_nonneg hpos.le (sub_nonneg.mpr (hv i).1)

/-- Coordinatewise first-order Karush–Kuhn–Tucker characterization of `mpcOptControl`:
for `u` in `[lo, hi]`, `u = mpcOptControl hH Q₂ hlohi x₀` iff positive gradient forces `u i = lo i`,
negative gradient forces `u i = hi i`, and strictly interior `u i` forces zero gradient. -/
theorem mpcOptControl_kkt_iff {H : Matrix (Fin ν) (Fin ν) ℝ} (hH : H.PosDef)
    (Q₂ : Matrix (Fin ν) (Fin nx) ℝ) {lo hi : Fin ν → ℝ} (hlohi : ∀ i, lo i ≤ hi i)
    (x₀ : Fin nx → ℝ) {u : Fin ν → ℝ} (hu : ∀ i, u i ∈ Icc (lo i) (hi i)) :
    u = mpcOptControl hH Q₂ hlohi x₀ ↔
      ∀ i : Fin ν, (0 < (H *ᵥ u + Q₂ *ᵥ x₀) i → u i = lo i) ∧
        ((H *ᵥ u + Q₂ *ᵥ x₀) i < 0 → u i = hi i) ∧
        (lo i < u i ∧ u i < hi i → (H *ᵥ u + Q₂ *ᵥ x₀) i = 0) :=
  (mpcOptControl_vi_iff hH Q₂ hlohi x₀ hu).trans (box_vi_iff_coord_kkt hu _)

end BoxMPCOptimalControl

/-! ### 2. Global Lipschitz continuity and continuity of `mpcOptControl` -/

section LipschitzAndContinuity

variable {nx ν : ℕ}

private lemma dotProduct_le_eucNorm_mul {n : ℕ} (w d : Fin n → ℝ) :
    w ⬝ᵥ d ≤ eucNorm w * eucNorm d := by
  have hinner : ⟪(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin n)), WithLp.toLp 2 d⟫ = w ⬝ᵥ d := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [← hinner, eucNorm_def, eucNorm_def]; exact real_inner_le_norm _ _

private lemma eucNorm_sub_comm {n : ℕ} (x y : Fin n → ℝ) : eucNorm (x - y) = eucNorm (y - x) := by
  rw [eucNorm_def, eucNorm_def, ← norm_neg]; congr 1; ext i; simp

/-- Global Euclidean Lipschitz bound for `mpcOptControl` under `μ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (H *ᵥ v)`. -/
theorem eucNorm_mpcOptControl_sub_le {H : Matrix (Fin ν) (Fin ν) ℝ} (hH : H.PosDef)
    {μ : ℝ} (hμ : 0 < μ) (hlower : ∀ v : Fin ν → ℝ, μ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (H *ᵥ v))
    (Q₂ : Matrix (Fin ν) (Fin nx) ℝ) {lo hi : Fin ν → ℝ} (hlohi : ∀ i, lo i ≤ hi i)
    (x₁ x₂ : Fin nx → ℝ) :
    eucNorm (mpcOptControl hH Q₂ hlohi x₁ - mpcOptControl hH Q₂ hlohi x₂) ≤
      (‖Q₂‖ / μ) * eucNorm (x₁ - x₂) := by
  have hvi₁ := mpcOptControl_vi hH Q₂ hlohi x₁ (mpcOptControl_mem_box hH Q₂ hlohi x₂)
  have hvi₂ := mpcOptControl_vi hH Q₂ hlohi x₂ (mpcOptControl_mem_box hH Q₂ hlohi x₁)
  set u₁ := mpcOptControl hH Q₂ hlohi x₁; set u₂ := mpcOptControl hH Q₂ hlohi x₂; set d := u₁ - u₂
  have hsum : d ⬝ᵥ (H *ᵥ d) ≤ (Q₂ *ᵥ (x₂ - x₁)) ⬝ᵥ d := by
    have halg : (H *ᵥ u₁ + Q₂ *ᵥ x₁) ⬝ᵥ (u₂ - u₁) + (H *ᵥ u₂ + Q₂ *ᵥ x₂) ⬝ᵥ d =
        (Q₂ *ᵥ (x₂ - x₁)) ⬝ᵥ d - d ⬝ᵥ (H *ᵥ d) := by
      have hsub21 : u₂ - u₁ = -d := by ext i; simp [d]
      have hvec : (H *ᵥ u₂ + Q₂ *ᵥ x₂) - (H *ᵥ u₁ + Q₂ *ᵥ x₁) = Q₂ *ᵥ (x₂ - x₁) - H *ᵥ d := by
        ext i; simp only [d, Pi.add_apply, Pi.sub_apply, mulVec_sub]; ring
      rw [hsub21, dotProduct_neg, neg_add_eq_sub, ← sub_dotProduct, hvec, sub_dotProduct,
        dotProduct_comm (H *ᵥ d) d]
    linarith
  have hdd : d ⬝ᵥ d = eucNorm d ^ 2 := by rw [eucNorm_sq]; simp only [dotProduct, sq]
  have hcs : (Q₂ *ᵥ (x₂ - x₁)) ⬝ᵥ d ≤ (‖Q₂‖ * eucNorm (x₁ - x₂)) * eucNorm d :=
    (dotProduct_le_eucNorm_mul _ _).trans <|
      (mul_le_mul_of_nonneg_right (eucNorm_mulVec_le Q₂ (x₂ - x₁)) (eucNorm_nonneg d)).trans_eq
        (by rw [eucNorm_sub_comm x₂ x₁])
  have hlo_d := hlower d; rw [hdd] at hlo_d
  rcases eq_or_lt_of_le (eucNorm_nonneg d) with hd0 | hd_pos
  · rw [← hd0]; exact mul_nonneg (div_nonneg (norm_nonneg Q₂) hμ.le) (eucNorm_nonneg _)
  · have hsq_eq : μ * eucNorm d ^ 2 = (μ * eucNorm d) * eucNorm d := by ring
    have hmul : (μ * eucNorm d) * eucNorm d ≤ (‖Q₂‖ * eucNorm (x₁ - x₂)) * eucNorm d := by linarith
    have hμd : μ * eucNorm d ≤ ‖Q₂‖ * eucNorm (x₁ - x₂) := le_of_mul_le_mul_right hmul hd_pos
    rw [div_mul_eq_mul_div, le_div_iff₀ hμ]; linarith

/-- Existence of a nonnegative Euclidean Lipschitz constant for `mpcOptControl hH Q₂ hlohi`. -/
theorem exists_lipschitz_mpcOptControl {H : Matrix (Fin ν) (Fin ν) ℝ} (hH : H.PosDef)
    (Q₂ : Matrix (Fin ν) (Fin nx) ℝ) {lo hi : Fin ν → ℝ} (hlohi : ∀ i, lo i ≤ hi i) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x₁ x₂ : Fin nx → ℝ,
      eucNorm (mpcOptControl hH Q₂ hlohi x₁ - mpcOptControl hH Q₂ hlohi x₂) ≤
        L * eucNorm (x₁ - x₂) := by
  obtain ⟨μ, hμ, hlower⟩ := exists_pos_le_dotProduct_mulVec_of_posDef hH
  exact ⟨‖Q₂‖ / μ, div_nonneg (norm_nonneg Q₂) hμ.le,
    eucNorm_mpcOptControl_sub_le hH hμ hlower Q₂ hlohi⟩

/-- Global metric `LipschitzWith` regularity of `mpcOptControl hH Q₂ hlohi` on `Fin nx → ℝ`. -/
theorem lipschitz_mpcOptControl {H : Matrix (Fin ν) (Fin ν) ℝ} (hH : H.PosDef)
    (Q₂ : Matrix (Fin ν) (Fin nx) ℝ) {lo hi : Fin ν → ℝ} (hlohi : ∀ i, lo i ≤ hi i) :
    ∃ K : NNReal, LipschitzWith K (mpcOptControl hH Q₂ hlohi) := by
  obtain ⟨L, hL, heuc⟩ := exists_lipschitz_mpcOptControl hH Q₂ hlohi
  let C : ℝ := L * Real.sqrt nx
  have hC : 0 ≤ C := mul_nonneg hL (Real.sqrt_nonneg _)
  refine ⟨Real.toNNReal C, LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_⟩
  rw [Real.coe_toNNReal C hC, dist_eq_norm, dist_eq_norm]
  set d := mpcOptControl hH Q₂ hlohi x₁ - mpcOptControl hH Q₂ hlohi x₂
  have hsup_le : ‖d‖ ≤ eucNorm d := by
    rw [pi_norm_le_iff_of_nonneg (eucNorm_nonneg d)]; intro i
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (eucNorm_nonneg d), eucNorm_sq]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j : Fin ν ↦ (d j) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
  have heuc_le : eucNorm (x₁ - x₂) ≤ Real.sqrt nx * ‖x₁ - x₂‖ := by
    have hsq : eucNorm (x₁ - x₂) ^ 2 ≤ (Real.sqrt nx * ‖x₁ - x₂‖) ^ 2 := by
      rw [eucNorm_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg nx)]
      calc ∑ j : Fin nx, ((x₁ - x₂) j) ^ 2 ≤ ∑ _j : Fin nx, ‖x₁ - x₂‖ ^ 2 :=
            Finset.sum_le_sum fun j _ ↦ by
              rw [← sq_abs ((x₁ - x₂) j), ← Real.norm_eq_abs]
              exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (x₁ - x₂) j) 2
        _ = (nx : ℝ) * ‖x₁ - x₂‖ ^ 2 := by simp
    nlinarith [eucNorm_nonneg (x₁ - x₂), mul_nonneg (Real.sqrt_nonneg nx) (norm_nonneg (x₁ - x₂))]
  calc ‖d‖ ≤ eucNorm d := hsup_le
    _ ≤ L * eucNorm (x₁ - x₂) := heuc x₁ x₂
    _ ≤ L * (Real.sqrt nx * ‖x₁ - x₂‖) := mul_le_mul_of_nonneg_left heuc_le hL
    _ = C * ‖x₁ - x₂‖ := by ring

/-- Global continuity of the box-constrained MPC optimal control map `mpcOptControl hH Q₂ hlohi`. -/
theorem continuous_mpcOptControl {H : Matrix (Fin ν) (Fin ν) ℝ} (hH : H.PosDef)
    (Q₂ : Matrix (Fin ν) (Fin nx) ℝ) {lo hi : Fin ν → ℝ} (hlohi : ∀ i, lo i ≤ hi i) :
    Continuous (mpcOptControl hH Q₂ hlohi) :=
  (lipschitz_mpcOptControl hH Q₂ hlohi).choose_spec.continuous

end LipschitzAndContinuity

/-! ### 3. Explicit active-set piecewise-affine partition and polyhedral critical regions -/

section ExplicitPWAPartition

variable {nx ν : ℕ}

/-- Bordered active-set matrix $H_\sigma \in \mathbb{R}^{\nu \times \nu}$ associated with signature
$\sigma : \mathrm{Fin}\,\nu \to \mathrm{Fin}\,3$ (`0` lower active, `1` upper active, `2` free). -/
def activeSetMatrix (H : Matrix (Fin ν) (Fin ν) ℝ) (σ : Fin ν → Fin 3) : Matrix (Fin ν) (Fin ν) ℝ :=
  Matrix.of fun i j ↦ if σ i = 2 ∧ σ j = 2 then H i j else if i = j then 1 else 0
/-- Defining formula for `Optimization.activeSetMatrix`. -/
theorem activeSetMatrix_def (H : Matrix (Fin ν) (Fin ν) ℝ) (σ : Fin ν → Fin 3) :
    activeSetMatrix H σ =
      Matrix.of fun i j ↦ if σ i = 2 ∧ σ j = 2 then H i j else if i = j then 1 else 0 := rfl
@[simp, grind =] theorem activeSetMatrix_apply (H : Matrix (Fin ν) (Fin ν) ℝ) (σ : Fin ν → Fin 3)
    (i j : Fin ν) : activeSetMatrix H σ i j =
      if σ i = 2 ∧ σ j = 2 then H i j else if i = j then 1 else 0 := rfl

/-- When `H` is positive definite, `activeSetMatrix H σ` is positive definite for every `σ`. -/
theorem activeSetMatrix_posDef {H : Matrix (Fin ν) (Fin ν) ℝ} (hH : H.PosDef)
    (σ : Fin ν → Fin 3) : (activeSetMatrix H σ).PosDef := by
  have hHsymm : H.IsSymm := Matrix.isHermitian_iff_isSymm.mp hH.isHermitian
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv ↦ ?_⟩
  · ext i j; simp only [Matrix.conjTranspose_apply, star_trivial, activeSetMatrix_apply]
    by_cases h : σ j = 2 ∧ σ i = 2
    · simp only [h]
      exact congrFun (congrFun hHsymm.eq i) j
    · have h' : ¬(σ i = 2 ∧ σ j = 2) := fun ⟨h1, h2⟩ ↦ h ⟨h2, h1⟩
      simp only [h, h', ↓reduceIte]
      by_cases hij : j = i
      · subst hij; simp
      · simp [hij, Ne.symm hij]
  · simp only [star_trivial]
    let vF : Fin ν → ℝ := fun i ↦ if σ i = 2 then v i else 0
    have hdecomp : v ⬝ᵥ (activeSetMatrix H σ *ᵥ v) =
        vF ⬝ᵥ (H *ᵥ vF) + ∑ i : Fin ν, if σ i = 2 then 0 else (v i) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, activeSetMatrix_apply, vF]
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : σ i = 2
      · simp only [hi, true_and, ↓reduceIte, add_zero]; congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : σ j = 2
        · simp [hj]
        · simp [hj, show i ≠ j from fun heq ↦ hj (heq ▸ hi)]
      · simp only [hi, false_and, ↓reduceIte, zero_mul, zero_add]
        rw [Finset.sum_eq_single i]
        · simp [sq]
        · intro j _ hji; simp [Ne.symm hji]
        · intro himem; exact absurd (Finset.mem_univ i) himem
    rw [hdecomp]
    have hvF_nn : 0 ≤ vF ⬝ᵥ (H *ᵥ vF) := by simpa using hH.posSemidef.dotProduct_mulVec_nonneg vF
    have hnn_term : ∀ i : Fin ν, 0 ≤ (if σ i = 2 then (0 : ℝ) else (v i) ^ 2) := fun i ↦ by
      split_ifs <;> positivity
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
    by_cases hσ0 : σ i₀ = 2
    · have hvF_ne : vF ≠ 0 := fun h0 ↦ hi₀ (by simpa [vF, hσ0] using congrFun h0 i₀)
      have hvF_pos : 0 < vF ⬝ᵥ (H *ᵥ vF) := by simpa using hH.dotProduct_mulVec_pos hvF_ne
      have hsum_nn : 0 ≤ ∑ i : Fin ν, if σ i = 2 then (0 : ℝ) else (v i) ^ 2 :=
        Finset.sum_nonneg fun i _ ↦ hnn_term i
      linarith
    · have hterm_pos : 0 < (if σ i₀ = 2 then (0 : ℝ) else (v i₀) ^ 2) := by
        simp [hσ0, sq_pos_of_ne_zero hi₀]
      have hsum_pos := Finset.sum_pos' (fun i _ ↦ hnn_term i) ⟨i₀, Finset.mem_univ i₀, hterm_pos⟩
      linarith

/-- Diagonal coordinate projection matrix onto free indices `{i | σ i = 2}`. -/
def mpcFreeProj (σ : Fin ν → Fin 3) : Matrix (Fin ν) (Fin ν) ℝ :=
  Matrix.of fun i j ↦ if i = j ∧ σ i = 2 then 1 else 0
/-- Defining formula for `Optimization.mpcFreeProj`. -/
theorem mpcFreeProj_def (σ : Fin ν → Fin 3) :
    mpcFreeProj σ = Matrix.of fun i j ↦ if i = j ∧ σ i = 2 then 1 else 0 := rfl

/-- Vector fixing active coordinates (`σ i = 0 ↦ lo i`, `σ i = 1 ↦ hi i`) and zeroing free ones. -/
def mpcActiveBound (lo hi : Fin ν → ℝ) (σ : Fin ν → Fin 3) : Fin ν → ℝ :=
  fun i ↦ if σ i = 0 then lo i else if σ i = 1 then hi i else 0
/-- Defining formula for `Optimization.mpcActiveBound`. -/
theorem mpcActiveBound_def (lo hi : Fin ν → ℝ) (σ : Fin ν → Fin 3) :
    mpcActiveBound lo hi σ = fun i ↦ if σ i = 0 then lo i else if σ i = 1 then hi i else 0 := rfl

private lemma mpcFreeProj_mulVec (σ : Fin ν → Fin 3) (w : Fin ν → ℝ) (i : Fin ν) :
    (mpcFreeProj σ *ᵥ w) i = if σ i = 2 then w i else 0 := by
  simp only [mpcFreeProj, Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [Finset.sum_eq_single i]
  · by_cases h : σ i = 2 <;> simp [h]
  · intro j _ hji; simp [Ne.symm hji]
  · intro hi_mem; exact absurd (Finset.mem_univ i) hi_mem

/-- Explicit state-feedback gain matrix $G_\sigma \in \mathbb{R}^{\nu \times n_x}$ for signature
$\sigma : \mathrm{Fin}\,\nu \to \mathrm{Fin}\,3$. -/
noncomputable def mpcFeedbackGain (H : Matrix (Fin ν) (Fin ν) ℝ)
    (Q₂ : Matrix (Fin ν) (Fin nx) ℝ) (σ : Fin ν → Fin 3) : Matrix (Fin ν) (Fin nx) ℝ :=
  -((activeSetMatrix H σ)⁻¹ * (mpcFreeProj σ * Q₂))
/-- Defining formula for `Optimization.mpcFeedbackGain`. -/
theorem mpcFeedbackGain_def (H : Matrix (Fin ν) (Fin ν) ℝ)
    (Q₂ : Matrix (Fin ν) (Fin nx) ℝ) (σ : Fin ν → Fin 3) :
    mpcFeedbackGain H Q₂ σ = -((activeSetMatrix H σ)⁻¹ * (mpcFreeProj σ * Q₂)) := rfl

/-- Explicit affine offset vector $g_\sigma \in \mathbb{R}^\nu$ for signature
$\sigma : \mathrm{Fin}\,\nu \to \mathrm{Fin}\,3$. -/
noncomputable def mpcFeedbackOffset (H : Matrix (Fin ν) (Fin ν) ℝ)
    (lo hi : Fin ν → ℝ) (σ : Fin ν → Fin 3) : Fin ν → ℝ :=
  (activeSetMatrix H σ)⁻¹ *ᵥ
    (mpcActiveBound lo hi σ - mpcFreeProj σ *ᵥ (H *ᵥ mpcActiveBound lo hi σ))
/-- Defining formula for `Optimization.mpcFeedbackOffset`. -/
theorem mpcFeedbackOffset_def (H : Matrix (Fin ν) (Fin ν) ℝ)
    (lo hi : Fin ν → ℝ) (σ : Fin ν → Fin 3) : mpcFeedbackOffset H lo hi σ =
      (activeSetMatrix H σ)⁻¹ *ᵥ
        (mpcActiveBound lo hi σ - mpcFreeProj σ *ᵥ (H *ᵥ mpcActiveBound lo hi σ)) := rfl

private lemma fin3_cases (c : Fin 3) : c = 0 ∨ c = 1 ∨ c = 2 := by fin_cases c <;> simp

private lemma activeSetMatrix_mulVec_feedback {H : Matrix (Fin ν) (Fin ν) ℝ} (hH : H.PosDef)
    (Q₂ : Matrix (Fin ν) (Fin nx) ℝ) (lo hi : Fin ν → ℝ) (σ : Fin ν → Fin 3) (x₀ : Fin nx → ℝ) :
    activeSetMatrix H σ *ᵥ (mpcFeedbackGain H Q₂ σ *ᵥ x₀ + mpcFeedbackOffset H lo hi σ) =
      -(mpcFreeProj σ *ᵥ (Q₂ *ᵥ x₀)) +
        (mpcActiveBound lo hi σ - mpcFreeProj σ *ᵥ (H *ᵥ mpcActiveBound lo hi σ)) := by
  have hdet : IsUnit (activeSetMatrix H σ).det :=
    (activeSetMatrix H σ).isUnit_iff_isUnit_det.mp (activeSetMatrix_posDef hH σ).isUnit
  rw [mulVec_add]; congr 1
  · rw [mpcFeedbackGain_def, neg_mulVec, mulVec_neg, mulVec_mulVec, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul, ← mulVec_mulVec]
  · rw [mpcFeedbackOffset_def, mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, one_mulVec]

private lemma activeSetMatrix_mulVec_of_not_free (H : Matrix (Fin ν) (Fin ν) ℝ)
    (σ : Fin ν → Fin 3) (u : Fin ν → ℝ) {i : Fin ν} (hi2 : σ i ≠ 2) :
    (activeSetMatrix H σ *ᵥ u) i = u i := by
  simp only [Matrix.mulVec, dotProduct, activeSetMatrix_apply, hi2, false_and, ↓reduceIte]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Ne.symm hji]
  · intro himem; exact absurd (Finset.mem_univ i) himem

private lemma activeSetMatrix_mulVec_of_free (H : Matrix (Fin ν) (Fin ν) ℝ)
    (lo hi : Fin ν → ℝ) (σ : Fin ν → Fin 3) {u : Fin ν → ℝ}
    (hu_act : ∀ j, σ j ≠ 2 → u j = mpcActiveBound lo hi σ j) {i : Fin ν} (hi2 : σ i = 2) :
    (activeSetMatrix H σ *ᵥ u) i = (H *ᵥ u) i - (H *ᵥ mpcActiveBound lo hi σ) i := by
  change (activeSetMatrix H σ *ᵥ u) i = (H *ᵥ u - H *ᵥ mpcActiveBound lo hi σ) i
  rw [← mulVec_sub]
  simp only [Matrix.mulVec, dotProduct, activeSetMatrix_apply, hi2, true_and, Pi.sub_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : σ j = 2
  · simp [hj, mpcActiveBound]
  · simp [hj, show i ≠ j from fun heq ↦ hj (heq ▸ hi2), hu_act j hj]

private lemma activeSetRhs_apply (H : Matrix (Fin ν) (Fin ν) ℝ) (Q₂ : Matrix (Fin ν) (Fin nx) ℝ)
    (lo hi : Fin ν → ℝ) (σ : Fin ν → Fin 3) (x₀ : Fin nx → ℝ) (i : Fin ν) :
    (-(mpcFreeProj σ *ᵥ (Q₂ *ᵥ x₀)) +
        (mpcActiveBound lo hi σ - mpcFreeProj σ *ᵥ (H *ᵥ mpcActiveBound lo hi σ))) i =
      if σ i = 2 then -(Q₂ *ᵥ x₀) i - (H *ᵥ mpcActiveBound lo hi σ) i
      else mpcActiveBound lo hi σ i := by
  simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply, mpcFreeProj_mulVec]
  by_cases h2 : σ i = 2
  · have h20 : (2 : Fin 3) ≠ 0 := by decide
    have h21 : (2 : Fin 3) ≠ 1 := by decide
    simp only [h2, ↓reduceIte, mpcActiveBound, h20, h21]; ring
  · simp only [h2, ↓reduceIte]; ring

private lemma mpcFeedback_properties {H : Matrix (Fin ν) (Fin ν) ℝ} (hH : H.PosDef)
    (Q₂ : Matrix (Fin ν) (Fin nx) ℝ) (lo hi : Fin ν → ℝ) (σ : Fin ν → Fin 3) (x₀ : Fin nx → ℝ) :
    (∀ i, σ i = 0 → (mpcFeedbackGain H Q₂ σ *ᵥ x₀ + mpcFeedbackOffset H lo hi σ) i = lo i) ∧
    (∀ i, σ i = 1 → (mpcFeedbackGain H Q₂ σ *ᵥ x₀ + mpcFeedbackOffset H lo hi σ) i = hi i) ∧
    (∀ i, σ i = 2 →
      (H *ᵥ (mpcFeedbackGain H Q₂ σ *ᵥ x₀ + mpcFeedbackOffset H lo hi σ) + Q₂ *ᵥ x₀) i = 0) := by
  set u := mpcFeedbackGain H Q₂ σ *ᵥ x₀ + mpcFeedbackOffset H lo hi σ
  have hsys := activeSetMatrix_mulVec_feedback hH Q₂ lo hi σ x₀
  have hact_eq : ∀ i, σ i ≠ 2 → u i = mpcActiveBound lo hi σ i := fun i hne ↦ by
    have hsys_i := congrFun hsys i
    rwa [activeSetMatrix_mulVec_of_not_free H σ u hne,
      activeSetRhs_apply H Q₂ lo hi σ x₀ i, ite_eq_right hne] at hsys_i
  refine ⟨fun i h0 ↦ ?_, fun i h1 ↦ ?_, fun i h2 ↦ ?_⟩
  · rw [hact_eq i (by rw [h0]; decide)]; simp [mpcActiveBound, h0]
  · rw [hact_eq i (by rw [h1]; decide)]; simp [mpcActiveBound, h1]
  · have hsys_i := congrFun hsys i
    rw [activeSetMatrix_mulVec_of_free H lo hi σ hact_eq h2,
      activeSetRhs_apply H Q₂ lo hi σ x₀ i, ite_eq_left h2] at hsys_i
    simp only [Pi.add_apply]; linarith

private lemma eq_mpcFeedback_of_signature {H : Matrix (Fin ν) (Fin ν) ℝ} (hH : H.PosDef)
    (Q₂ : Matrix (Fin ν) (Fin nx) ℝ) (lo hi : Fin ν → ℝ) (σ : Fin ν → Fin 3)
    (x₀ : Fin nx → ℝ) {u : Fin ν → ℝ}
    (h0 : ∀ i, σ i = 0 → u i = lo i) (h1 : ∀ i, σ i = 1 → u i = hi i)
    (h2 : ∀ i, σ i = 2 → (H *ᵥ u + Q₂ *ᵥ x₀) i = 0) :
    u = mpcFeedbackGain H Q₂ σ *ᵥ x₀ + mpcFeedbackOffset H lo hi σ := by
  have hdet : IsUnit (activeSetMatrix H σ).det :=
    (activeSetMatrix H σ).isUnit_iff_isUnit_det.mp (activeSetMatrix_posDef hH σ).isUnit
  have hu_act : ∀ j, σ j ≠ 2 → u j = mpcActiveBound lo hi σ j := fun j hj ↦ by
    rcases fin3_cases (σ j) with hj0 | hj1 | hj2
    · simp [mpcActiveBound, hj0, h0 j hj0]
    · simp [mpcActiveBound, hj1, h1 j hj1]
    · exact absurd hj2 hj
  have hmul : activeSetMatrix H σ *ᵥ u =
      activeSetMatrix H σ *ᵥ (mpcFeedbackGain H Q₂ σ *ᵥ x₀ + mpcFeedbackOffset H lo hi σ) := by
    rw [activeSetMatrix_mulVec_feedback hH Q₂ lo hi σ x₀]; ext i
    rw [activeSetRhs_apply H Q₂ lo hi σ x₀ i]
    by_cases hi2 : σ i = 2
    · rw [ite_eq_left hi2, activeSetMatrix_mulVec_of_free H lo hi σ hu_act hi2]
      have hgrad := h2 i hi2; simp only [Pi.add_apply] at hgrad; linarith
    · rw [ite_eq_right hi2, activeSetMatrix_mulVec_of_not_free H σ u hi2, hu_act i hi2]
  simpa only [mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, one_mulVec] using
    congrArg ((activeSetMatrix H σ)⁻¹ *ᵥ ·) hmul

/-- Closed convex polyhedral critical region $\mathcal{R}_\sigma \subseteq \mathbb{R}^{n_x}$
associated with active-set signature $\sigma : \mathrm{Fin}\,\nu \to \mathrm{Fin}\,3$. -/
def mpcCriticalRegion (H : Matrix (Fin ν) (Fin ν) ℝ) (Q₂ : Matrix (Fin ν) (Fin nx) ℝ)
    (lo hi : Fin ν → ℝ) (σ : Fin ν → Fin 3) : Set (Fin nx → ℝ) :=
  {x₀ | let u := mpcFeedbackGain H Q₂ σ *ᵥ x₀ + mpcFeedbackOffset H lo hi σ
    let grad := H *ᵥ u + Q₂ *ᵥ x₀
    (∀ i, σ i = 2 → lo i ≤ u i ∧ u i ≤ hi i) ∧ (∀ i, σ i = 0 → 0 ≤ grad i) ∧
      (∀ i, σ i = 1 → grad i ≤ 0)}
/-- Defining formula for `Optimization.mpcCriticalRegion`. -/
theorem mpcCriticalRegion_def (H : Matrix (Fin ν) (Fin ν) ℝ) (Q₂ : Matrix (Fin ν) (Fin nx) ℝ)
    (lo hi : Fin ν → ℝ) (σ : Fin ν → Fin 3) : mpcCriticalRegion H Q₂ lo hi σ =
      {x₀ | let u := mpcFeedbackGain H Q₂ σ *ᵥ x₀ + mpcFeedbackOffset H lo hi σ
        let grad := H *ᵥ u + Q₂ *ᵥ x₀
        (∀ i, σ i = 2 → lo i ≤ u i ∧ u i ≤ hi i) ∧ (∀ i, σ i = 0 → 0 ≤ grad i) ∧
          (∀ i, σ i = 1 → grad i ≤ 0)} := rfl
@[simp, grind =] theorem mem_mpcCriticalRegion_iff (H : Matrix (Fin ν) (Fin ν) ℝ)
    (Q₂ : Matrix (Fin ν) (Fin nx) ℝ) (lo hi : Fin ν → ℝ) (σ : Fin ν → Fin 3) (x₀ : Fin nx → ℝ) :
    x₀ ∈ mpcCriticalRegion H Q₂ lo hi σ ↔
      (∀ i, σ i = 2 → lo i ≤ (mpcFeedbackGain H Q₂ σ *ᵥ x₀ + mpcFeedbackOffset H lo hi σ) i ∧
        (mpcFeedbackGain H Q₂ σ *ᵥ x₀ + mpcFeedbackOffset H lo hi σ) i ≤ hi i) ∧
      (∀ i, σ i = 0 →
        0 ≤ (H *ᵥ (mpcFeedbackGain H Q₂ σ *ᵥ x₀ + mpcFeedbackOffset H lo hi σ) + Q₂ *ᵥ x₀) i) ∧
      (∀ i, σ i = 1 →
        (H *ᵥ (mpcFeedbackGain H Q₂ σ *ᵥ x₀ + mpcFeedbackOffset H lo hi σ) + Q₂ *ᵥ x₀) i ≤ 0) :=
  Iff.rfl

/-- Half-space constraint matrix $A_\sigma \in \mathbb{R}^{(\nu + \nu) \times n_x}$ representing
`mpcCriticalRegion H Q₂ lo hi σ` as `{x₀ | ∀ r, (A_σ *ᵥ x₀) r ≤ b_σ r}`. -/
noncomputable def mpcRegionMatrix (H : Matrix (Fin ν) (Fin ν) ℝ)
    (Q₂ : Matrix (Fin ν) (Fin nx) ℝ) (σ : Fin ν → Fin 3) : Matrix (Fin (ν + ν)) (Fin nx) ℝ :=
  let G := mpcFeedbackGain H Q₂ σ; let D := H * G + Q₂
  Matrix.of fun r j ↦ match finSumFinEquiv.symm r with
    | Sum.inl i => if σ i = 2 then -(G i j) else if σ i = 0 then -(D i j) else D i j
    | Sum.inr i => if σ i = 2 then G i j else 0
/-- Defining formula for `Optimization.mpcRegionMatrix`. -/
theorem mpcRegionMatrix_def (H : Matrix (Fin ν) (Fin ν) ℝ)
    (Q₂ : Matrix (Fin ν) (Fin nx) ℝ) (σ : Fin ν → Fin 3) : mpcRegionMatrix H Q₂ σ =
      let G := mpcFeedbackGain H Q₂ σ; let D := H * G + Q₂
      Matrix.of fun r j ↦ match finSumFinEquiv.symm r with
        | Sum.inl i => if σ i = 2 then -(G i j) else if σ i = 0 then -(D i j) else D i j
        | Sum.inr i => if σ i = 2 then G i j else 0 := rfl

/-- Half-space right-hand-side vector $b_\sigma \in \mathbb{R}^{\nu + \nu}$ representing
`mpcCriticalRegion H Q₂ lo hi σ` as `{x₀ | ∀ r, (A_σ *ᵥ x₀) r ≤ b_σ r}`. -/
noncomputable def mpcRegionBound (H : Matrix (Fin ν) (Fin ν) ℝ)
    (lo hi : Fin ν → ℝ) (σ : Fin ν → Fin 3) : Fin (ν + ν) → ℝ :=
  let g := mpcFeedbackOffset H lo hi σ; let d := H *ᵥ g
  fun r ↦ match finSumFinEquiv.symm r with
    | Sum.inl i => if σ i = 2 then g i - lo i else if σ i = 0 then d i else -(d i)
    | Sum.inr i => if σ i = 2 then hi i - g i else 0
/-- Defining formula for `Optimization.mpcRegionBound`. -/
theorem mpcRegionBound_def (H : Matrix (Fin ν) (Fin ν) ℝ)
    (lo hi : Fin ν → ℝ) (σ : Fin ν → Fin 3) : mpcRegionBound H lo hi σ =
      let g := mpcFeedbackOffset H lo hi σ; let d := H *ᵥ g
      fun r ↦ match finSumFinEquiv.symm r with
        | Sum.inl i => if σ i = 2 then g i - lo i else if σ i = 0 then d i else -(d i)
        | Sum.inr i => if σ i = 2 then hi i - g i else 0 := rfl

/-- Explicit polyhedral representation of each critical region `mpcCriticalRegion H Q₂ lo hi σ` as a
finite intersection of `2 ν` closed linear half-spaces. -/
theorem mpcCriticalRegion_eq_polyhedron (H : Matrix (Fin ν) (Fin ν) ℝ)
    (Q₂ : Matrix (Fin ν) (Fin nx) ℝ) (lo hi : Fin ν → ℝ) (σ : Fin ν → Fin 3) :
    mpcCriticalRegion H Q₂ lo hi σ = {x₀ : Fin nx → ℝ | ∀ r : Fin (ν + ν),
      (mpcRegionMatrix H Q₂ σ *ᵥ x₀) r ≤ mpcRegionBound H lo hi σ r} := by
  ext x₀
  have hsum_iff :
      (∀ r : Fin (ν + ν), (mpcRegionMatrix H Q₂ σ *ᵥ x₀) r ≤ mpcRegionBound H lo hi σ r) ↔
      (∀ s : Fin ν ⊕ Fin ν, (mpcRegionMatrix H Q₂ σ *ᵥ x₀) (finSumFinEquiv s) ≤
        mpcRegionBound H lo hi σ (finSumFinEquiv s)) :=
    ⟨fun h s ↦ h (finSumFinEquiv s), fun h r ↦ by simpa using h (finSumFinEquiv.symm r)⟩
  rw [mem_mpcCriticalRegion_iff, Set.mem_ofPred_eq, hsum_iff, Sum.forall]
  set G := mpcFeedbackGain H Q₂ σ; set g := mpcFeedbackOffset H lo hi σ
  have hgrad : ∀ i : Fin ν,
      (H *ᵥ (G *ᵥ x₀ + g) + Q₂ *ᵥ x₀) i = ((H * G + Q₂) *ᵥ x₀) i + (H *ᵥ g) i := fun i ↦ by
    rw [mulVec_add, mulVec_mulVec, add_mulVec]; simp only [Pi.add_apply]; ring
  have hinl : ∀ i : Fin ν, ((mpcRegionMatrix H Q₂ σ *ᵥ x₀) (finSumFinEquiv (Sum.inl i)) ≤
        mpcRegionBound H lo hi σ (finSumFinEquiv (Sum.inl i))) ↔
      (if σ i = 2 then lo i ≤ (G *ᵥ x₀ + g) i
       else if σ i = 0 then 0 ≤ (H *ᵥ (G *ᵥ x₀ + g) + Q₂ *ᵥ x₀) i
       else (H *ᵥ (G *ᵥ x₀ + g) + Q₂ *ᵥ x₀) i ≤ 0) := fun i ↦ by
    rw [mpcRegionMatrix_def, mpcRegionBound_def]
    by_cases h2 : σ i = 2
    · simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Equiv.symm_apply_apply, h2,
        ↓reduceIte, neg_mul, Finset.sum_neg_distrib, Pi.add_apply]
      dsimp only [G, g]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    · by_cases h0 : σ i = 0
      · rw [ite_eq_right h2, ite_eq_left h0, hgrad i]
        have h02 : (0 : Fin 3) ≠ 2 := by decide
        simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Equiv.symm_apply_apply, h0, h02,
          ↓reduceIte, neg_mul, Finset.sum_neg_distrib]
        dsimp only [G, g]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      · rw [ite_eq_right h2, ite_eq_right h0, hgrad i]
        simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Equiv.symm_apply_apply, h2, h0,
          ↓reduceIte]
        dsimp only [G, g]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hinr : ∀ i : Fin ν, ((mpcRegionMatrix H Q₂ σ *ᵥ x₀) (finSumFinEquiv (Sum.inr i)) ≤
        mpcRegionBound H lo hi σ (finSumFinEquiv (Sum.inr i))) ↔
      (σ i = 2 → (G *ᵥ x₀ + g) i ≤ hi i) := fun i ↦ by
    rw [mpcRegionMatrix_def, mpcRegionBound_def]
    by_cases h2 : σ i = 2
    · simp only [h2, ↓reduceIte, true_implies, Matrix.mulVec, dotProduct, Matrix.of_apply,
        Equiv.symm_apply_apply, Pi.add_apply]
      dsimp only [G, g]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    · simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Equiv.symm_apply_apply, h2,
        ↓reduceIte, zero_mul, Finset.sum_const_zero, false_implies, le_rfl]
  simp_rw [hinl, hinr]
  refine ⟨fun ⟨hfree, h0, h1⟩ ↦ ⟨fun i ↦ ?_, fun i h2 ↦ (hfree i h2).2⟩, fun ⟨hl, hr⟩ ↦
    ⟨fun i hi2 ↦ ⟨by simpa [hi2] using hl i, hr i hi2⟩,
      fun i hi0 ↦ by simpa [hi0] using hl i, fun i hi1 ↦ by simpa [hi1] using hl i⟩⟩
  rcases fin3_cases (σ i) with hi0 | hi1 | hi2
  · have h02 : (0 : Fin 3) ≠ 2 := by decide
    simp only [hi0, h02, ↓reduceIte]; exact h0 i hi0
  · have h12 : (1 : Fin 3) ≠ 2 := by decide
    have h10 : (1 : Fin 3) ≠ 0 := by decide
    simp only [hi1, h12, h10, ↓reduceIte]; exact h1 i hi1
  · simp only [hi2, ↓reduceIte]; exact (hfree i hi2).1

/-- Every critical region `mpcCriticalRegion H Q₂ lo hi σ` is closed. -/
theorem isClosed_mpcCriticalRegion (H : Matrix (Fin ν) (Fin ν) ℝ)
    (Q₂ : Matrix (Fin ν) (Fin nx) ℝ) (lo hi : Fin ν → ℝ) (σ : Fin ν → Fin 3) :
    IsClosed (mpcCriticalRegion H Q₂ lo hi σ) := by
  rw [mpcCriticalRegion_eq_polyhedron]
  exact isClosed_qpFeasibleSet (mpcRegionMatrix H Q₂ σ) (mpcRegionBound H lo hi σ)

/-- Every critical region `mpcCriticalRegion H Q₂ lo hi σ` is convex. -/
theorem convex_mpcCriticalRegion (H : Matrix (Fin ν) (Fin ν) ℝ)
    (Q₂ : Matrix (Fin ν) (Fin nx) ℝ) (lo hi : Fin ν → ℝ) (σ : Fin ν → Fin 3) :
    Convex ℝ (mpcCriticalRegion H Q₂ lo hi σ) := by
  rw [mpcCriticalRegion_eq_polyhedron]
  exact convex_qpFeasibleSet (mpcRegionMatrix H Q₂ σ) (mpcRegionBound H lo hi σ)

/-- On `mpcCriticalRegion H Q₂ lo hi σ`, `mpcOptControl hH Q₂ hlohi x₀` equals the affine feedback
law `mpcFeedbackGain H Q₂ σ *ᵥ x₀ + mpcFeedbackOffset H lo hi σ`. -/
theorem mpcOptControl_eq_on_criticalRegion {H : Matrix (Fin ν) (Fin ν) ℝ} (hH : H.PosDef)
    (Q₂ : Matrix (Fin ν) (Fin nx) ℝ) {lo hi : Fin ν → ℝ} (hlohi : ∀ i, lo i ≤ hi i)
    (σ : Fin ν → Fin 3) {x₀ : Fin nx → ℝ} (hx₀ : x₀ ∈ mpcCriticalRegion H Q₂ lo hi σ) :
    mpcOptControl hH Q₂ hlohi x₀ = mpcFeedbackGain H Q₂ σ *ᵥ x₀ + mpcFeedbackOffset H lo hi σ := by
  obtain ⟨h0_u, h1_u, h2_grad⟩ := mpcFeedback_properties hH Q₂ lo hi σ x₀
  obtain ⟨hfree_box, h0_grad, h1_grad⟩ := (mem_mpcCriticalRegion_iff H Q₂ lo hi σ x₀).mp hx₀
  have hu_box : ∀ i, (mpcFeedbackGain H Q₂ σ *ᵥ x₀ + mpcFeedbackOffset H lo hi σ) i ∈
      Icc (lo i) (hi i) := fun i ↦ by
    rcases fin3_cases (σ i) with hi0 | hi1 | hi2
    · rw [h0_u i hi0]; exact ⟨le_rfl, hlohi i⟩
    · rw [h1_u i hi1]; exact ⟨hlohi i, le_rfl⟩
    · exact hfree_box i hi2
  symm; rw [mpcOptControl_vi_iff hH Q₂ hlohi x₀ hu_box]
  intro v hv; simp only [dotProduct, Pi.sub_apply]; refine Finset.sum_nonneg fun i _ ↦ ?_
  rcases fin3_cases (σ i) with hi0 | hi1 | hi2
  · rw [h0_u i hi0]; exact mul_nonneg (h0_grad i hi0) (sub_nonneg.mpr (hv i).1)
  · rw [h1_u i hi1]; exact mul_nonneg_of_nonpos_of_nonpos (h1_grad i hi1) (sub_nonpos.mpr (hv i).2)
  · rw [h2_grad i hi2, zero_mul]

/-- Every initial state `x₀ ∈ ℝ^{nx}` belongs to at least one critical region
`mpcCriticalRegion H Q₂ lo hi σ`. -/
theorem exists_mem_mpcCriticalRegion {H : Matrix (Fin ν) (Fin ν) ℝ} (hH : H.PosDef)
    (Q₂ : Matrix (Fin ν) (Fin nx) ℝ) {lo hi : Fin ν → ℝ} (hlohi : ∀ i, lo i ≤ hi i)
    (x₀ : Fin nx → ℝ) : ∃ σ : Fin ν → Fin 3, x₀ ∈ mpcCriticalRegion H Q₂ lo hi σ := by
  let uStar := mpcOptControl hH Q₂ hlohi x₀; let gradStar := H *ᵥ uStar + Q₂ *ᵥ x₀
  have hu_box := mpcOptControl_mem_box hH Q₂ hlohi x₀
  have hkkt := (mpcOptControl_kkt_iff hH Q₂ hlohi x₀ hu_box).mp rfl
  let σ : Fin ν → Fin 3 := fun i ↦ if 0 < gradStar i then 0 else if gradStar i < 0 then 1 else 2
  have hσ0 : ∀ i, σ i = 0 → 0 < gradStar i := fun i h ↦ by
    by_contra hnp; simp only [σ, hnp, ↓reduceIte] at h; split_ifs at h <;> nomatch h
  have hσ1 : ∀ i, σ i = 1 → gradStar i < 0 := fun i h ↦ by
    by_cases hp : 0 < gradStar i
    · simp [σ, hp] at h
    · by_contra hnn; simp [σ, hp, hnn] at h
  have hσ2 : ∀ i, σ i = 2 → gradStar i = 0 := fun i h ↦ by
    by_cases hp : 0 < gradStar i
    · simp [σ, hp] at h
    · by_cases hn : gradStar i < 0
      · simp [σ, hp, hn] at h
      · linarith
  have hu_eq : uStar = mpcFeedbackGain H Q₂ σ *ᵥ x₀ + mpcFeedbackOffset H lo hi σ :=
    eq_mpcFeedback_of_signature hH Q₂ lo hi σ x₀
      (fun i hi ↦ (hkkt i).1 (hσ0 i hi)) (fun i hi ↦ (hkkt i).2.1 (hσ1 i hi)) hσ2
  refine ⟨σ, ?_⟩; rw [mem_mpcCriticalRegion_iff, ← hu_eq]
  exact ⟨fun i _ ↦ hu_box i, fun i hi ↦ (hσ0 i hi).le, fun i hi ↦ (hσ1 i hi).le⟩

/-- Pointwise piecewise-affine active-set cover: for every `x₀ : Fin nx → ℝ`, there exists
`σ : Fin ν → Fin 3` with
`mpcOptControl hH Q₂ hlohi x₀ = mpcFeedbackGain H Q₂ σ *ᵥ x₀ + mpcFeedbackOffset H lo hi σ`. -/
theorem exists_active_signature_eq {H : Matrix (Fin ν) (Fin ν) ℝ} (hH : H.PosDef)
    (Q₂ : Matrix (Fin ν) (Fin nx) ℝ) {lo hi : Fin ν → ℝ} (hlohi : ∀ i, lo i ≤ hi i)
    (x₀ : Fin nx → ℝ) :
    ∃ σ : Fin ν → Fin 3,
      mpcOptControl hH Q₂ hlohi x₀ = mpcFeedbackGain H Q₂ σ *ᵥ x₀ + mpcFeedbackOffset H lo hi σ :=
  let ⟨σ, hσ⟩ := exists_mem_mpcCriticalRegion hH Q₂ hlohi x₀
  ⟨σ, mpcOptControl_eq_on_criticalRegion hH Q₂ hlohi σ hσ⟩

/-- The `3 ^ ν` closed polyhedral critical regions cover the entire state space `ℝ^{nx}`. -/
theorem iUnion_mpcCriticalRegion_eq_univ {H : Matrix (Fin ν) (Fin ν) ℝ} (hH : H.PosDef)
    (Q₂ : Matrix (Fin ν) (Fin nx) ℝ) {lo hi : Fin ν → ℝ} (hlohi : ∀ i, lo i ≤ hi i) :
    (⋃ σ : Fin ν → Fin 3, mpcCriticalRegion H Q₂ lo hi σ) = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun x₀ ↦
    Set.mem_iUnion.mpr (exists_mem_mpcCriticalRegion hH Q₂ hlohi x₀)

/-- Restricting the `3 ^ ν` critical regions to any state set `X ⊆ ℝ^{nx}` decomposes `X` as
`X = ⋃ σ, (X ∩ mpcCriticalRegion H Q₂ lo hi σ)`. -/
theorem iUnion_inter_mpcCriticalRegion_eq {H : Matrix (Fin ν) (Fin ν) ℝ} (hH : H.PosDef)
    (Q₂ : Matrix (Fin ν) (Fin nx) ℝ) {lo hi : Fin ν → ℝ} (hlohi : ∀ i, lo i ≤ hi i)
    (X : Set (Fin nx → ℝ)) :
    (⋃ σ : Fin ν → Fin 3, X ∩ mpcCriticalRegion H Q₂ lo hi σ) = X := by
  rw [← Set.inter_iUnion, iUnion_mpcCriticalRegion_eq_univ hH Q₂ hlohi, Set.inter_univ]

end ExplicitPWAPartition

/-! ### 4. Min-max affine representation and exact HardTanh neural network realization -/

section MinMaxAndExactHTNN

variable {nx ν : ℕ}

private lemma deduplicate_minMaxEval {n m l₀ : ℕ} (hl₀ : 0 < l₀)
    (c : Fin m → Fin n → ℝ) (d : Fin m → ℝ)
    (C₀ : Fin l₀ → Finset (Fin m)) (hC₀ : ∀ i, (C₀ i).Nonempty) :
    ∃ (l : ℕ) (hl : 1 ≤ l), l ≤ 2 ^ m ∧
      ∃ (C : Fin l → Finset (Fin m)) (hC : ∀ i, (C i).Nonempty),
        ∀ x : Fin n → ℝ, minMaxEval hl c d C hC x = minMaxEval hl₀ c d C₀ hC₀ x := by
  classical
  let S : Finset (Finset (Fin m)) := Finset.univ.image C₀
  have hS_ne : S.Nonempty := ⟨C₀ ⟨0, hl₀⟩, Finset.mem_image_of_mem C₀ (Finset.mem_univ _)⟩
  have hl : 1 ≤ S.card := hS_ne.card_pos
  have hl_ub : S.card ≤ 2 ^ m := by
    calc S.card ≤ (Finset.univ : Finset (Fin m)).powerset.card :=
          Finset.card_le_card fun A _ ↦ Finset.mem_powerset.mpr (Finset.subset_univ A)
      _ = 2 ^ m := by simp
  let eS := S.equivFin; let C : Fin S.card → Finset (Fin m) := fun i ↦ (eS.symm i).1
  have hC : ∀ i : Fin S.card, (C i).Nonempty := fun i ↦ by
    rcases Finset.mem_image.mp (eS.symm i).2 with ⟨i₀, _, heq⟩
    change (eS.symm i).1.Nonempty; rw [← heq]; exact hC₀ i₀
  refine ⟨S.card, hl, hl_ub, C, hC, fun x ↦ ?_⟩
  rw [minMaxEval_def, minMaxEval_def]; refine le_antisymm ?_ ?_
  · refine Finset.le_inf' _ _ fun i₀ _ ↦ ?_
    let i : Fin S.card := eS ⟨C₀ i₀, Finset.mem_image_of_mem C₀ (Finset.mem_univ i₀)⟩
    have hCi : C i = C₀ i₀ := by simp [C, i]
    refine (Finset.inf'_le (f := fun r ↦ (C r).sup' (hC r) fun j ↦ c j ⬝ᵥ x + d j)
      (Finset.mem_univ i)).trans (Finset.sup'_le _ _ fun j hj ↦ ?_)
    exact Finset.le_sup' (fun k ↦ c k ⬝ᵥ x + d k) (hCi ▸ hj)
  · refine Finset.le_inf' _ _ fun i _ ↦ ?_
    rcases Finset.mem_image.mp (eS.symm i).2 with ⟨i₀, _, heq⟩
    refine (Finset.inf'_le (f := fun r ↦ (C₀ r).sup' (hC₀ r) fun j ↦ c j ⬝ᵥ x + d j)
      (Finset.mem_univ i₀)).trans (Finset.sup'_le _ _ fun j hj ↦ ?_)
    exact Finset.le_sup' (fun k ↦ c k ⬝ᵥ x + d k) (show j ∈ C i by simpa [C, heq] using hj)

/-- Given any convex nonempty state set `X ⊆ ℝ^{nx}` on which `mpcOptControl hH Q₂ hlohi` is
covered by `m` affine feedback laws `(G r, g r)`, every coordinate `k : Fin ν` admits a min-max
affine representation over those `m` pieces on `X` with `1 ≤ l ≤ 2 ^ m` outer minimum branches. -/
theorem exists_minMax_mpcOptControl_of_cover {m : ℕ}
    {H : Matrix (Fin ν) (Fin ν) ℝ} (hH : H.PosDef)
    (Q₂ : Matrix (Fin ν) (Fin nx) ℝ) {lo hi : Fin ν → ℝ} (hlohi : ∀ i, lo i ≤ hi i)
    {X : Set (Fin nx → ℝ)} (hXconv : Convex ℝ X) (hXne : X.Nonempty)
    (G : Fin m → Matrix (Fin ν) (Fin nx) ℝ) (g : Fin m → Fin ν → ℝ)
    (hcov : ∀ x₀ ∈ X, ∃ r : Fin m, mpcOptControl hH Q₂ hlohi x₀ = G r *ᵥ x₀ + g r) (k : Fin ν) :
    ∃ (l : ℕ) (hl : 1 ≤ l), l ≤ 2 ^ m ∧
      ∃ (C : Fin l → Finset (Fin m)) (hC : ∀ i, (C i).Nonempty),
        ∀ x₀ ∈ X, mpcOptControl hH Q₂ hlohi x₀ k =
          minMaxEval hl (fun r ↦ G r k) (fun r ↦ g r k) C hC x₀ := by
  have hcont : ContinuousOn (fun x₀ ↦ mpcOptControl hH Q₂ hlohi x₀ k) X :=
    ((continuous_apply k).comp (continuous_mpcOptControl hH Q₂ hlohi)).continuousOn
  have hcov_k : ∀ x₀ ∈ X, ∃ r : Fin m,
      mpcOptControl hH Q₂ hlohi x₀ k = G r k ⬝ᵥ x₀ + g r k := fun x₀ hx₀ ↦ by
    obtain ⟨r, hr⟩ := hcov x₀ hx₀; exact ⟨r, by simpa [Matrix.mulVec] using congrFun hr k⟩
  obtain ⟨l₀, hl₀, C₀, hC₀, hrep₀⟩ :=
    isMinMaxAffineOn_of_continuousOn_convex_pwa hXconv hXne hcont (fun r ↦ G r k) (fun r ↦ g r k)
      hcov_k
  obtain ⟨l, hl, hl_ub, C, hC, hdedup⟩ :=
    deduplicate_minMaxEval hl₀ (fun r ↦ G r k) (fun r ↦ g r k) C₀ hC₀
  exact ⟨l, hl, hl_ub, C, hC, fun x₀ hx₀ ↦ (hrep₀ x₀ hx₀).trans (hdedup x₀).symm⟩

/-- Every coordinate `k : Fin ν` of `mpcOptControl hH Q₂ hlohi` is globally min-max affine on
`ℝ^{nx}`. -/
theorem isMinMaxAffineOn_univ_mpcOptControl {H : Matrix (Fin ν) (Fin ν) ℝ} (hH : H.PosDef)
    (Q₂ : Matrix (Fin ν) (Fin nx) ℝ) {lo hi : Fin ν → ℝ} (hlohi : ∀ i, lo i ≤ hi i) (k : Fin ν) :
    IsMinMaxAffineOn Set.univ (fun x₀ ↦ mpcOptControl hH Q₂ hlohi x₀ k) := by
  let eSig : (Fin ν → Fin 3) ≃ Fin (3 ^ ν) := Fintype.equivFinOfCardEq (by simp)
  let G : Fin (3 ^ ν) → Matrix (Fin ν) (Fin nx) ℝ := fun r ↦ mpcFeedbackGain H Q₂ (eSig.symm r)
  let g : Fin (3 ^ ν) → Fin ν → ℝ := fun r ↦ mpcFeedbackOffset H lo hi (eSig.symm r)
  have hcov : ∀ x₀ ∈ (Set.univ : Set (Fin nx → ℝ)), ∃ r : Fin (3 ^ ν),
      mpcOptControl hH Q₂ hlohi x₀ = G r *ᵥ x₀ + g r := fun x₀ _ ↦
    let ⟨σ, hσ⟩ := exists_active_signature_eq hH Q₂ hlohi x₀
    ⟨eSig σ, by simpa [G, g] using hσ⟩
  obtain ⟨l, hl, _, C, hC, hrep⟩ :=
    exists_minMax_mpcOptControl_of_cover hH Q₂ hlohi convex_univ Set.univ_nonempty G g hcov k
  exact ⟨3 ^ ν, l, hl, fun r ↦ G r k, fun r ↦ g r k, C, hC, hrep⟩

/-- Every coordinate `k : Fin ν` of `mpcOptControl hH Q₂ hlohi` is min-max affine on any subset
`X ⊆ ℝ^{nx}`. -/
theorem isMinMaxAffineOn_mpcOptControl {H : Matrix (Fin ν) (Fin ν) ℝ} (hH : H.PosDef)
    (Q₂ : Matrix (Fin ν) (Fin nx) ℝ) {lo hi : Fin ν → ℝ} (hlohi : ∀ i, lo i ≤ hi i)
    (X : Set (Fin nx → ℝ)) (k : Fin ν) :
    IsMinMaxAffineOn X (fun x₀ ↦ mpcOptControl hH Q₂ hlohi x₀ k) :=
  (isMinMaxAffineOn_univ_mpcOptControl hH Q₂ hlohi k).mono (Set.subset_univ X)

private lemma exists_htnn_parallel_from_coord_minMax {d outDim m : ℕ} (hout : 1 ≤ outDim)
    (hm : 1 ≤ m) {X : Set (Fin d → ℝ)} (hX : IsCompact X) (target : (Fin d → ℝ) → Fin outDim → ℝ)
    (hcoord : ∀ k : Fin outDim, ∃ (lk : ℕ) (hlk : 1 ≤ lk), lk ≤ 2 ^ m ∧
      ∃ (ck : Fin m → Fin d → ℝ) (dk : Fin m → ℝ) (Ck : Fin lk → Finset (Fin m))
        (hCk : ∀ i, (Ck i).Nonempty), ∀ x ∈ X, target x k = minMaxEval hlk ck dk Ck hCk x) :
    ∃ (l : ℕ) (_ : 1 ≤ l), l ≤ 2 ^ m ∧
      ∃ (f : Fin outDim → HardTanhNetwork d 1) (F : HardTanhNetwork d outDim),
        let ζ : ℕ := Finset.univ.sup' ⟨⟨0, hout⟩, Finset.mem_univ _⟩ fun k ↦ (f k).numLayers
        (∀ k : Fin outDim, ∀ x ∈ X, (f k).eval x 0 = target x k) ∧
        (∀ x ∈ X, F.eval x = target x) ∧
        (∀ k : Fin outDim, IsMinMaxAffineOn Set.univ (fun x ↦ F.eval x k)) ∧
        F.numLayers = ζ ∧
        F.numHiddenNeurons =
          ∑ k : Fin outDim, ((f k).numHiddenNeurons + 2 * (ζ - (f k).numLayers)) ∧
        F.maxWidth ≤ ∑ k : Fin outDim, max (f k).maxWidth 2 ∧
        F.numLayers ≤ Nat.clog 2 l + Nat.clog 2 m + 1 ∧ F.maxWidth ≤ outDim * (l * max m 2) ∧
        F.numHiddenNeurons ≤ outDim * (2 * l * (1 + 2 * m + Nat.clog 2 m) - 2 +
          2 * (Nat.clog 2 l + Nat.clog 2 m)) := by
  choose lk hlk hlk_ub ck dk Ck hCk htarget using hcoord
  let l : ℕ := Finset.univ.sup' ⟨⟨0, hout⟩, Finset.mem_univ _⟩ lk
  have hl_pos : 1 ≤ l := (hlk ⟨0, hout⟩).trans (Finset.le_sup' lk (Finset.mem_univ ⟨0, hout⟩))
  have hl_ub : l ≤ 2 ^ m := Finset.sup'_le _ _ fun k _ ↦ hlk_ub k
  have hlk_le : ∀ k : Fin outDim, lk k ≤ l := fun k ↦ Finset.le_sup' lk (Finset.mem_univ k)
  have hbranch : ∀ k : Fin outDim, ∃ fk : HardTanhNetwork d 1,
      (∀ x ∈ X, fk.eval x 0 = target x k) ∧ fk.numLayers ≤ Nat.clog 2 l + Nat.clog 2 m + 1 ∧
      fk.maxWidth ≤ l * max m 2 ∧
      fk.numHiddenNeurons ≤ 2 * l * (1 + 2 * m + Nat.clog 2 m) - 2 := fun k ↦ by
    obtain ⟨fk, hev, hdep, _, hwid, hneu⟩ :=
      exists_htnn_scalar_minMax hm (hlk k) hX (ck k) (dk k) (Ck k) (hCk k)
    have hclog_lk : Nat.clog 2 (lk k) ≤ Nat.clog 2 l := Nat.clog_mono_right 2 (hlk_le k)
    refine ⟨fk, fun x hx ↦ (hev x hx).trans (htarget k x hx).symm, by omega,
      hwid.trans (Nat.mul_le_mul_right (max m 2) (hlk_le k)),
      hneu.trans (Nat.sub_le_sub_right ?_ 2)⟩
    calc 2 * lk k * (1 + 2 * m + Nat.clog 2 m) = lk k * (2 * (1 + 2 * m + Nat.clog 2 m)) := by ring
      _ ≤ l * (2 * (1 + 2 * m + Nat.clog 2 m)) := Nat.mul_le_mul_right _ (hlk_le k)
      _ = 2 * l * (1 + 2 * m + Nat.clog 2 m) := by ring
  choose f hf_eval hf_dep hf_wid hf_neu using hbranch
  obtain ⟨ePar, Fpar, hF_eval, hF_dep, hF_neu, hF_wid⟩ :=
    HardTanhNetwork.exists_parallel_of_isCompact hout (fun _ ↦ 1) f hX
  let eIdx : Fin outDim ≃ Fin (∑ _k : Fin outDim, 1) :=
    { toFun := fun k ↦ ePar ⟨k, 0⟩, invFun := fun idx ↦ (ePar.symm idx).1
      left_inv := fun k ↦ by simp
      right_inv := fun idx ↦ by
        have h0 : (ePar.symm idx).2 = 0 := Subsingleton.elim _ _
        have hp : (⟨(ePar.symm idx).1, 0⟩ : Σ _ : Fin outDim, Fin 1) = ePar.symm idx :=
          Sigma.ext rfl (heq_of_eq h0.symm)
        dsimp only; rw [hp, Equiv.apply_symm_apply] }
  let F : HardTanhNetwork d outDim := Fpar.reindexOut eIdx.symm
  let ζ : ℕ := Finset.univ.sup' ⟨⟨0, hout⟩, Finset.mem_univ _⟩ fun k ↦ (f k).numLayers
  have hζ_le : ζ ≤ Nat.clog 2 l + Nat.clog 2 m + 1 := Finset.sup'_le _ _ fun k _ ↦ hf_dep k
  refine ⟨l, hl_pos, hl_ub, f, F, hf_eval, ?_, fun k ↦ F.isMinMaxAffineOn_eval k,
    by rw [HardTanhNetwork.reindexOut_numLayers, hF_dep],
    by rw [HardTanhNetwork.reindexOut_numHiddenNeurons, hF_neu],
    by rw [HardTanhNetwork.reindexOut_maxWidth]; simpa using hF_wid,
    by rw [HardTanhNetwork.reindexOut_numLayers, hF_dep]; exact hζ_le, ?_, ?_⟩
  · intro x hx; funext k; rw [HardTanhNetwork.reindexOut_eval]
    exact (hF_eval x hx k 0).trans (hf_eval k x hx)
  · rw [HardTanhNetwork.reindexOut_maxWidth]
    calc Fpar.maxWidth ≤ ∑ k : Fin outDim, max (f k).maxWidth (2 * 1) := hF_wid
      _ ≤ ∑ _k : Fin outDim, (l * max m 2) := Finset.sum_le_sum fun k _ ↦ by
          have h2 : 2 ≤ l * max m 2 := by
            calc 2 = 1 * 2 := by ring
              _ ≤ l * max m 2 := Nat.mul_le_mul hl_pos (le_max_right m 2)
          have hwk := hf_wid k; omega
      _ = outDim * (l * max m 2) := by simp
  · rw [HardTanhNetwork.reindexOut_numHiddenNeurons, hF_neu]
    calc ∑ k : Fin outDim, ((f k).numHiddenNeurons + 2 * 1 * (ζ - (f k).numLayers))
        ≤ ∑ _k : Fin outDim,
            (2 * l * (1 + 2 * m + Nat.clog 2 m) - 2 + 2 * (Nat.clog 2 l + Nat.clog 2 m)) :=
          Finset.sum_le_sum fun k _ ↦ by
            have h1 := hf_neu k; have h2 := (f k).one_le_numLayers; omega
      _ = outDim * (2 * l * (1 + 2 * m + Nat.clog 2 m) - 2 +
            2 * (Nat.clog 2 l + Nat.clog 2 m)) := by simp

/-- **Exact HardTanh neural network representation of `mpcOptControl` from a local `m`-piece
affine cover**: for any compact convex nonempty `X ⊆ ℝ^{nx}` covered by `m ≥ 1` affine pieces
`(G r, g r)` (`ν ≥ 1`), there exist `1 ≤ l ≤ 2 ^ m`, scalar coordinate networks `f`, and a parallel
network `F : HardTanhNetwork nx ν` agreeing with `mpcOptControl hH Q₂ hlohi` on `X`. -/
theorem exists_htnn_exact_mpcOptControl_of_cover {m : ℕ} (hν : 1 ≤ ν) (hm : 1 ≤ m)
    {H : Matrix (Fin ν) (Fin ν) ℝ} (hH : H.PosDef)
    (Q₂ : Matrix (Fin ν) (Fin nx) ℝ) {lo hi : Fin ν → ℝ} (hlohi : ∀ i, lo i ≤ hi i)
    {X : Set (Fin nx → ℝ)} (hXcomp : IsCompact X) (hXconv : Convex ℝ X) (hXne : X.Nonempty)
    (G : Fin m → Matrix (Fin ν) (Fin nx) ℝ) (g : Fin m → Fin ν → ℝ)
    (hcov : ∀ x₀ ∈ X, ∃ r : Fin m, mpcOptControl hH Q₂ hlohi x₀ = G r *ᵥ x₀ + g r) :
    ∃ (l : ℕ) (_ : 1 ≤ l), l ≤ 2 ^ m ∧
      ∃ (f : Fin ν → HardTanhNetwork nx 1) (F : HardTanhNetwork nx ν),
        let ζ : ℕ := Finset.univ.sup' ⟨⟨0, hν⟩, Finset.mem_univ _⟩ fun k ↦ (f k).numLayers
        (∀ k : Fin ν, ∀ x₀ ∈ X, (f k).eval x₀ 0 = mpcOptControl hH Q₂ hlohi x₀ k) ∧
        (∀ x₀ ∈ X, F.eval x₀ = mpcOptControl hH Q₂ hlohi x₀) ∧
        (∀ k : Fin ν, IsMinMaxAffineOn Set.univ (fun x₀ ↦ F.eval x₀ k)) ∧ F.numLayers = ζ ∧
        F.numHiddenNeurons = ∑ k : Fin ν, ((f k).numHiddenNeurons + 2 * (ζ - (f k).numLayers)) ∧
        F.maxWidth ≤ ∑ k : Fin ν, max (f k).maxWidth 2 ∧
        F.numLayers ≤ Nat.clog 2 l + Nat.clog 2 m + 1 ∧ F.maxWidth ≤ ν * (l * max m 2) ∧
        F.numHiddenNeurons ≤
          ν * (2 * l * (1 + 2 * m + Nat.clog 2 m) - 2 + 2 * (Nat.clog 2 l + Nat.clog 2 m)) := by
  refine exists_htnn_parallel_from_coord_minMax hν hm hXcomp (mpcOptControl hH Q₂ hlohi) fun k ↦ ?_
  obtain ⟨lk, hlk, hlk_ub, Ck, hCk, hrep⟩ :=
    exists_minMax_mpcOptControl_of_cover hH Q₂ hlohi hXconv hXne G g hcov k
  exact ⟨lk, hlk, hlk_ub, fun r ↦ G r k, fun r ↦ g r k, Ck, hCk, hrep⟩

/-- **Unconditional exact HardTanh neural network representation of `mpcOptControl` on any compact
set**: for `1 ≤ ν`, positive definite `H`, box bounds `lo ≤ hi`, and any compact `X ⊆ ℝ^{nx}`,
setting `m = 3 ^ ν` yields `1 ≤ l ≤ 2 ^ (3 ^ ν)`, scalar networks `f`, and a parallel network
`F : HardTanhNetwork nx ν` agreeing identically with `mpcOptControl hH Q₂ hlohi` on `X`. -/
theorem exists_htnn_exact_mpcOptControl (hν : 1 ≤ ν)
    {H : Matrix (Fin ν) (Fin ν) ℝ} (hH : H.PosDef)
    (Q₂ : Matrix (Fin ν) (Fin nx) ℝ) {lo hi : Fin ν → ℝ} (hlohi : ∀ i, lo i ≤ hi i)
    {X : Set (Fin nx → ℝ)} (hX : IsCompact X) :
    let m : ℕ := 3 ^ ν
    ∃ (l : ℕ) (_ : 1 ≤ l), l ≤ 2 ^ m ∧
      ∃ (f : Fin ν → HardTanhNetwork nx 1) (F : HardTanhNetwork nx ν),
        let ζ : ℕ := Finset.univ.sup' ⟨⟨0, hν⟩, Finset.mem_univ _⟩ fun k ↦ (f k).numLayers
        (∀ k : Fin ν, ∀ x₀ ∈ X, (f k).eval x₀ 0 = mpcOptControl hH Q₂ hlohi x₀ k) ∧
        (∀ x₀ ∈ X, F.eval x₀ = mpcOptControl hH Q₂ hlohi x₀) ∧
        (∀ k : Fin ν, IsMinMaxAffineOn Set.univ (fun x₀ ↦ F.eval x₀ k)) ∧ F.numLayers = ζ ∧
        F.numHiddenNeurons = ∑ k : Fin ν, ((f k).numHiddenNeurons + 2 * (ζ - (f k).numLayers)) ∧
        F.maxWidth ≤ ∑ k : Fin ν, max (f k).maxWidth 2 ∧
        F.numLayers ≤ Nat.clog 2 l + Nat.clog 2 m + 1 ∧ F.maxWidth ≤ ν * (l * max m 2) ∧
        F.numHiddenNeurons ≤
          ν * (2 * l * (1 + 2 * m + Nat.clog 2 m) - 2 + 2 * (Nat.clog 2 l + Nat.clog 2 m)) := by
  intro m; have hm : 1 ≤ m := Nat.one_le_pow ν 3 (by decide)
  let eSig : (Fin ν → Fin 3) ≃ Fin m := Fintype.equivFinOfCardEq (by simp [m])
  let G : Fin m → Matrix (Fin ν) (Fin nx) ℝ := fun r ↦ mpcFeedbackGain H Q₂ (eSig.symm r)
  let g : Fin m → Fin ν → ℝ := fun r ↦ mpcFeedbackOffset H lo hi (eSig.symm r)
  have hcov : ∀ x₀ ∈ (Set.univ : Set (Fin nx → ℝ)), ∃ r : Fin m,
      mpcOptControl hH Q₂ hlohi x₀ = G r *ᵥ x₀ + g r := fun x₀ _ ↦
    let ⟨σ, hσ⟩ := exists_active_signature_eq hH Q₂ hlohi x₀
    ⟨eSig σ, by simpa [G, g] using hσ⟩
  refine exists_htnn_parallel_from_coord_minMax hν hm hX (mpcOptControl hH Q₂ hlohi) fun k ↦ ?_
  obtain ⟨lk, hlk, hlk_ub, Ck, hCk, hrep⟩ :=
    exists_minMax_mpcOptControl_of_cover hH Q₂ hlohi convex_univ Set.univ_nonempty G g hcov k
  exact ⟨lk, hlk, hlk_ub, fun r ↦ G r k, fun r ↦ g r k, Ck, hCk, fun x₀ _ ↦ hrep x₀ (mem_univ x₀)⟩

end MinMaxAndExactHTNN

/-! ### 5. Condensed linear MPC bridge and oscillating-mass benchmark witness -/

section LinearMPCBridgeAndWitness

private lemma reindex_mpcLinearTerm_eq {nx nu N : ℕ}
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (Q P : Matrix (Fin nx) (Fin nx) ℝ) (x₀ : Fin nx → ℝ) :
    Matrix.reindex finProdFinEquiv (Equiv.refl (Fin nx))
        ((mpcPredMatrix (N := N) A B)ᵀ * mpcStateCostMatrix (N := N) Q P *
          mpcFreeMatrix (N := N) A) *ᵥ x₀ =
      mpcLinearTerm (N := N) A B Q P x₀ ∘ finProdFinEquiv.symm := by
  ext i; rw [Function.comp_apply, mpcLinearTerm_def]; rfl

/-- Optimal horizon-`N` control sequence `u*(x₀) : Fin N → Fin nu → ℝ` for the discrete-time linear
MPC problem with dynamics `(A, B)`, weights `Q, P ⪰ 0`, `R ≻ 0`, and box `[lo, hi]`. -/
noncomputable def linearMPCOptControl {nx nu N : ℕ}
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    {Q P : Matrix (Fin nx) (Fin nx) ℝ} (hQ : Q.PosSemidef) (hP : P.PosSemidef)
    {R : Matrix (Fin nu) (Fin nu) ℝ} (hR : R.PosDef)
    {lo hi : Fin N × Fin nu → ℝ} (hlohi : ∀ p, lo p ≤ hi p) (x₀ : Fin nx → ℝ) :
    Fin N → Fin nu → ℝ := fun t j ↦
  mpcOptControl
    ((mpcHessian_posDef (N := N) A B hQ hP hR).submatrix finProdFinEquiv.symm.injective)
    (Matrix.reindex finProdFinEquiv (Equiv.refl (Fin nx))
      ((mpcPredMatrix (N := N) A B)ᵀ * mpcStateCostMatrix (N := N) Q P * mpcFreeMatrix (N := N) A))
    (lo := lo ∘ finProdFinEquiv.symm) (hi := hi ∘ finProdFinEquiv.symm)
    (fun i ↦ hlohi (finProdFinEquiv.symm i)) x₀ (finProdFinEquiv (t, j))

/-- Defining formula for `Optimization.linearMPCOptControl`. -/
theorem linearMPCOptControl_def {nx nu N : ℕ}
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    {Q P : Matrix (Fin nx) (Fin nx) ℝ} (hQ : Q.PosSemidef) (hP : P.PosSemidef)
    {R : Matrix (Fin nu) (Fin nu) ℝ} (hR : R.PosDef)
    {lo hi : Fin N × Fin nu → ℝ} (hlohi : ∀ p, lo p ≤ hi p) (x₀ : Fin nx → ℝ) :
    linearMPCOptControl A B hQ hP hR hlohi x₀ = fun t j ↦
      mpcOptControl
        ((mpcHessian_posDef (N := N) A B hQ hP hR).submatrix finProdFinEquiv.symm.injective)
        (Matrix.reindex finProdFinEquiv (Equiv.refl (Fin nx))
          ((mpcPredMatrix (N := N) A B)ᵀ * mpcStateCostMatrix (N := N) Q P *
            mpcFreeMatrix (N := N) A))
        (lo := lo ∘ finProdFinEquiv.symm) (hi := hi ∘ finProdFinEquiv.symm)
        (fun i ↦ hlohi (finProdFinEquiv.symm i)) x₀ (finProdFinEquiv (t, j)) := rfl

/-- Box feasibility of `linearMPCOptControl`: every `u_t(j)` lies in `[lo (t, j), hi (t, j)]`. -/
theorem linearMPCOptControl_mem_box {nx nu N : ℕ}
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    {Q P : Matrix (Fin nx) (Fin nx) ℝ} (hQ : Q.PosSemidef) (hP : P.PosSemidef)
    {R : Matrix (Fin nu) (Fin nu) ℝ} (hR : R.PosDef)
    {lo hi : Fin N × Fin nu → ℝ} (hlohi : ∀ p, lo p ≤ hi p)
    (x₀ : Fin nx → ℝ) (t : Fin N) (j : Fin nu) :
    linearMPCOptControl A B hQ hP hR hlohi x₀ t j ∈ Icc (lo (t, j)) (hi (t, j)) := by
  simpa [linearMPCOptControl_def] using mpcOptControl_mem_box
    ((mpcHessian_posDef (N := N) A B hQ hP hR).submatrix finProdFinEquiv.symm.injective)
    (Matrix.reindex finProdFinEquiv (Equiv.refl (Fin nx))
      ((mpcPredMatrix (N := N) A B)ᵀ * mpcStateCostMatrix (N := N) Q P * mpcFreeMatrix (N := N) A))
    (lo := lo ∘ finProdFinEquiv.symm) (hi := hi ∘ finProdFinEquiv.symm)
    (fun i ↦ hlohi (finProdFinEquiv.symm i)) x₀ (finProdFinEquiv (t, j))

private lemma condensed_obj_reindex_eq {nu N : ℕ}
    (H : Matrix (Fin N × Fin nu) (Fin N × Fin nu) ℝ)
    (q : Fin N × Fin nu → ℝ) (v : Fin (N * nu) → ℝ) :
    (1 / 2 : ℝ) * (v ⬝ᵥ (Matrix.reindex finProdFinEquiv finProdFinEquiv H *ᵥ v)) +
        (q ∘ finProdFinEquiv.symm) ⬝ᵥ v =
      (1 / 2 : ℝ) * ((v ∘ finProdFinEquiv) ⬝ᵥ (H *ᵥ (v ∘ finProdFinEquiv))) +
        q ⬝ᵥ (v ∘ finProdFinEquiv) := by
  have h1 : v ⬝ᵥ (Matrix.reindex finProdFinEquiv finProdFinEquiv H *ᵥ v) =
      (v ∘ finProdFinEquiv) ⬝ᵥ (H *ᵥ (v ∘ finProdFinEquiv)) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.reindex_apply, Matrix.submatrix_apply,
      Function.comp_apply]
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans
      (Equiv.sum_comp finProdFinEquiv.symm fun p ↦
        v (finProdFinEquiv p) * ∑ r : Fin N × Fin nu, H p r * v (finProdFinEquiv r))
    rw [finProdFinEquiv.apply_symm_apply]; congr 1
    exact (Finset.sum_congr rfl fun j _ ↦ by rw [finProdFinEquiv.apply_symm_apply]).trans
      (Equiv.sum_comp finProdFinEquiv.symm fun r ↦
        H (finProdFinEquiv.symm i) r * v (finProdFinEquiv r))
  have h2 : (q ∘ finProdFinEquiv.symm) ⬝ᵥ v = q ⬝ᵥ (v ∘ finProdFinEquiv) := by
    simp only [dotProduct, Function.comp_apply]
    exact (Finset.sum_congr rfl fun i _ ↦ by rw [finProdFinEquiv.apply_symm_apply]).trans
      (Equiv.sum_comp finProdFinEquiv.symm fun p ↦ q p * v (finProdFinEquiv p))
  rw [h1, h2]

private lemma mpcCost_sub_eq_condensed {nx nu N : ℕ} (hN : 0 < N)
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    {Q P : Matrix (Fin nx) (Fin nx) ℝ} (hQ : Q.PosSemidef) (hP : P.PosSemidef)
    (R : Matrix (Fin nu) (Fin nu) ℝ) (x₀ : Fin nx → ℝ) (u v : Fin N → Fin nu → ℝ) :
    mpcCost A B Q P R x₀ u - mpcCost A B Q P R x₀ v =
      ((1 / 2 : ℝ) * (stackControl u ⬝ᵥ (mpcHessian (N := N) A B Q P R *ᵥ stackControl u)) +
        mpcLinearTerm (N := N) A B Q P x₀ ⬝ᵥ stackControl u) -
      ((1 / 2 : ℝ) * (stackControl v ⬝ᵥ (mpcHessian (N := N) A B Q P R *ᵥ stackControl v)) +
        mpcLinearTerm (N := N) A B Q P x₀ ⬝ᵥ stackControl v) := by
  have hc1 := mpcCost_eq_condensed_qp hN A B
    (Matrix.isHermitian_iff_isSymm.mp hQ.isHermitian)
    (Matrix.isHermitian_iff_isSymm.mp hP.isHermitian) R x₀ u
  have hc2 := mpcCost_eq_condensed_qp hN A B
    (Matrix.isHermitian_iff_isSymm.mp hQ.isHermitian)
    (Matrix.isHermitian_iff_isSymm.mp hP.isHermitian) R x₀ v
  dsimp only at hc1 hc2; linarith

/-- **Exact multi-stage optimality and uniqueness of `linearMPCOptControl`**:
for `0 < N`, `linearMPCOptControl A B hQ hP hR hlohi x₀` is the unique box-feasible control
sequence minimizing the uncondensed horizon-`N` linear MPC cost `mpcCost A B Q P R x₀`. -/
theorem linearMPCOptControl_minimizes_mpcCost {nx nu N : ℕ} (hN : 0 < N)
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    {Q P : Matrix (Fin nx) (Fin nx) ℝ} (hQ : Q.PosSemidef) (hP : P.PosSemidef)
    {R : Matrix (Fin nu) (Fin nu) ℝ} (hR : R.PosDef)
    {lo hi : Fin N × Fin nu → ℝ} (hlohi : ∀ p, lo p ≤ hi p) (x₀ : Fin nx → ℝ) :
    let uStar := linearMPCOptControl A B hQ hP hR hlohi x₀
    (∀ v : Fin N → Fin nu → ℝ, (∀ t j, v t j ∈ Icc (lo (t, j)) (hi (t, j))) →
      mpcCost A B Q P R x₀ uStar ≤ mpcCost A B Q P R x₀ v) ∧
    (∀ v : Fin N → Fin nu → ℝ, (∀ t j, v t j ∈ Icc (lo (t, j)) (hi (t, j))) →
      (∀ w : Fin N → Fin nu → ℝ, (∀ t j, w t j ∈ Icc (lo (t, j)) (hi (t, j))) →
        mpcCost A B Q P R x₀ v ≤ mpcCost A B Q P R x₀ w) → v = uStar) := by
  intro uStar
  let H := mpcHessian (N := N) A B Q P R; let q := mpcLinearTerm (N := N) A B Q P x₀
  let hHFlat : (Matrix.reindex finProdFinEquiv finProdFinEquiv H).PosDef :=
    (mpcHessian_posDef (N := N) A B hQ hP hR).submatrix finProdFinEquiv.symm.injective
  let Q₂Flat := Matrix.reindex finProdFinEquiv (Equiv.refl (Fin nx))
    ((mpcPredMatrix (N := N) A B)ᵀ * mpcStateCostMatrix (N := N) Q P * mpcFreeMatrix (N := N) A)
  let hlohiFlat : ∀ i : Fin (N * nu), (lo ∘ finProdFinEquiv.symm) i ≤
      (hi ∘ finProdFinEquiv.symm) i := fun i ↦ hlohi (finProdFinEquiv.symm i)
  let uFlat := mpcOptControl hHFlat Q₂Flat hlohiFlat x₀
  have hqFlat : Q₂Flat *ᵥ x₀ = q ∘ finProdFinEquiv.symm := reindex_mpcLinearTerm_eq A B Q P x₀
  have huFlat_comp : uFlat ∘ finProdFinEquiv = stackControl uStar := by ext ⟨t, j⟩; rfl
  refine ⟨fun v hv ↦ ?_, fun v hv hv_min ↦ ?_⟩
  · have hvFlat_mem : ∀ i : Fin (N * nu), (stackControl v ∘ finProdFinEquiv.symm) i ∈
        Icc ((lo ∘ finProdFinEquiv.symm) i) ((hi ∘ finProdFinEquiv.symm) i) := fun i ↦ by
      dsimp only [Function.comp_apply]; rcases h : finProdFinEquiv.symm i with ⟨t, j⟩; exact hv t j
    have hmin := mpcOptControl_isMin hHFlat Q₂Flat hlohiFlat x₀ hvFlat_mem
    rw [hqFlat, condensed_obj_reindex_eq H q uFlat,
      condensed_obj_reindex_eq H q (stackControl v ∘ finProdFinEquiv.symm)] at hmin
    have hv_comp : (stackControl v ∘ finProdFinEquiv.symm) ∘ finProdFinEquiv = stackControl v := by
      ext p; simp
    rw [huFlat_comp, hv_comp] at hmin; linarith [mpcCost_sub_eq_condensed hN A B hQ hP R x₀ uStar v]
  · let vFlat : Fin (N * nu) → ℝ := stackControl v ∘ finProdFinEquiv.symm
    have hvFlat_mem : ∀ i : Fin (N * nu),
        vFlat i ∈ Icc ((lo ∘ finProdFinEquiv.symm) i) ((hi ∘ finProdFinEquiv.symm) i) := fun i ↦ by
      dsimp only [vFlat, Function.comp_apply]
      rcases h : finProdFinEquiv.symm i with ⟨t, j⟩; exact hv t j
    have hvFlat_min : ∀ wFlat : Fin (N * nu) → ℝ,
        (∀ i, wFlat i ∈ Icc ((lo ∘ finProdFinEquiv.symm) i) ((hi ∘ finProdFinEquiv.symm) i)) →
        (1 / 2 : ℝ) * (vFlat ⬝ᵥ (Matrix.reindex finProdFinEquiv finProdFinEquiv H *ᵥ vFlat)) +
          (Q₂Flat *ᵥ x₀) ⬝ᵥ vFlat ≤
        (1 / 2 : ℝ) * (wFlat ⬝ᵥ (Matrix.reindex finProdFinEquiv finProdFinEquiv H *ᵥ wFlat)) +
          (Q₂Flat *ᵥ x₀) ⬝ᵥ wFlat := fun wFlat hwFlat ↦ by
      let w : Fin N → Fin nu → ℝ := fun t j ↦ wFlat (finProdFinEquiv (t, j))
      have hcost_le := hv_min w fun t j ↦ by simpa [w] using hwFlat (finProdFinEquiv (t, j))
      rw [hqFlat, condensed_obj_reindex_eq H q vFlat, condensed_obj_reindex_eq H q wFlat]
      have hv_comp : vFlat ∘ finProdFinEquiv = stackControl v := by ext p; simp [vFlat]
      have hw_comp : wFlat ∘ finProdFinEquiv = stackControl w := by ext ⟨t, j⟩; rfl
      rw [hv_comp, hw_comp]; linarith [mpcCost_sub_eq_condensed hN A B hQ hP R x₀ v w]
    have heq := mpcOptControl_unique hHFlat Q₂Flat hlohiFlat x₀ hvFlat_mem hvFlat_min
    funext t j; have hij := congrFun heq (finProdFinEquiv (t, j))
    dsimp only [vFlat, Function.comp_apply] at hij
    rw [Equiv.symm_apply_apply, stackControl_apply] at hij; exact hij

/-- **End-to-end exact HardTanh neural network representation of the condensed linear MPC control
sequence**: for `Q, P ⪰ 0`, `R ≻ 0`, `1 ≤ N`, `1 ≤ nu`, box `lo ≤ hi`, and compact `X ⊆ ℝ^{nx}`,
there exists a `HardTanhNetwork nx (N * nu)` outputting the exact optimal MPC control sequence
`linearMPCOptControl A B hQ hP hR hlohi x₀` on `X` within the explicit complexity bounds. -/
theorem exists_htnn_exact_linearMPC {nx nu N : ℕ} (hN : 1 ≤ N) (hnu : 1 ≤ nu)
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    {Q P : Matrix (Fin nx) (Fin nx) ℝ} (hQ : Q.PosSemidef) (hP : P.PosSemidef)
    {R : Matrix (Fin nu) (Fin nu) ℝ} (hR : R.PosDef)
    {lo hi : Fin N × Fin nu → ℝ} (hlohi : ∀ p, lo p ≤ hi p)
    {X : Set (Fin nx → ℝ)} (hX : IsCompact X) :
    let ν : ℕ := N * nu; let m : ℕ := 3 ^ ν
    ∃ (l : ℕ) (_ : 1 ≤ l), l ≤ 2 ^ m ∧
      ∃ F : HardTanhNetwork nx ν,
        (∀ x₀ ∈ X, ∀ (t : Fin N) (j : Fin nu),
          F.eval x₀ (finProdFinEquiv (t, j)) = linearMPCOptControl A B hQ hP hR hlohi x₀ t j) ∧
        (∀ k : Fin ν, IsMinMaxAffineOn Set.univ (fun x₀ ↦ F.eval x₀ k)) ∧
        F.numLayers ≤ Nat.clog 2 l + Nat.clog 2 m + 1 ∧ F.maxWidth ≤ ν * (l * max m 2) ∧
        F.numHiddenNeurons ≤
          ν * (2 * l * (1 + 2 * m + Nat.clog 2 m) - 2 + 2 * (Nat.clog 2 l + Nat.clog 2 m)) := by
  intro ν m; have hν : 1 ≤ ν := Nat.mul_pos hN hnu
  let hHFlat : (Matrix.reindex finProdFinEquiv finProdFinEquiv
      (mpcHessian (N := N) A B Q P R)).PosDef :=
    (mpcHessian_posDef (N := N) A B hQ hP hR).submatrix finProdFinEquiv.symm.injective
  let Q₂Flat := Matrix.reindex finProdFinEquiv (Equiv.refl (Fin nx))
    ((mpcPredMatrix (N := N) A B)ᵀ * mpcStateCostMatrix (N := N) Q P * mpcFreeMatrix (N := N) A)
  let hlohiFlat : ∀ i : Fin ν, (lo ∘ finProdFinEquiv.symm) i ≤ (hi ∘ finProdFinEquiv.symm) i :=
    fun i ↦ hlohi (finProdFinEquiv.symm i)
  obtain ⟨l, hl, hl_ub, _, F, _, hF_eval, hF_mm, _, _, _, hF_dep, hF_wid, hF_neu⟩ :=
    exists_htnn_exact_mpcOptControl hν hHFlat Q₂Flat hlohiFlat hX
  exact ⟨l, hl, hl_ub, F,
    fun x₀ hx₀ t j ↦ congrFun (hF_eval x₀ hx₀) (finProdFinEquiv (t, j)),
    hF_mm, hF_dep, hF_wid, hF_neu⟩

/-- **End-to-end exact HardTanh neural network representation of the receding-horizon MPC feedback
law $x_0 \mapsto u_0^*(x_0) \in \mathbb{R}^{n_u}$**: parallelizing the `nu` initial-step coordinates
yields a `HardTanhNetwork nx nu` whose width and neuron bounds scale with `nu`. -/
theorem exists_htnn_exact_linearMPC_receding {nx nu N : ℕ} (hN : 1 ≤ N) (hnu : 1 ≤ nu)
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    {Q P : Matrix (Fin nx) (Fin nx) ℝ} (hQ : Q.PosSemidef) (hP : P.PosSemidef)
    {R : Matrix (Fin nu) (Fin nu) ℝ} (hR : R.PosDef)
    {lo hi : Fin N × Fin nu → ℝ} (hlohi : ∀ p, lo p ≤ hi p)
    {X : Set (Fin nx → ℝ)} (hX : IsCompact X) :
    let m : ℕ := 3 ^ (N * nu)
    ∃ (l : ℕ) (_ : 1 ≤ l), l ≤ 2 ^ m ∧
      ∃ F₀ : HardTanhNetwork nx nu,
        (∀ x₀ ∈ X, F₀.eval x₀ = linearMPCOptControl A B hQ hP hR hlohi x₀ ⟨0, hN⟩) ∧
        (∀ j : Fin nu, IsMinMaxAffineOn Set.univ (fun x₀ ↦ F₀.eval x₀ j)) ∧
        F₀.numLayers ≤ Nat.clog 2 l + Nat.clog 2 m + 1 ∧ F₀.maxWidth ≤ nu * (l * max m 2) ∧
        F₀.numHiddenNeurons ≤
          nu * (2 * l * (1 + 2 * m + Nat.clog 2 m) - 2 + 2 * (Nat.clog 2 l + Nat.clog 2 m)) := by
  intro m; have hm : 1 ≤ m := Nat.one_le_pow (N * nu) 3 (by decide)
  let HFlat := Matrix.reindex finProdFinEquiv finProdFinEquiv (mpcHessian (N := N) A B Q P R)
  let hHFlat : HFlat.PosDef :=
    (mpcHessian_posDef (N := N) A B hQ hP hR).submatrix finProdFinEquiv.symm.injective
  let Q₂Flat := Matrix.reindex finProdFinEquiv (Equiv.refl (Fin nx))
    ((mpcPredMatrix (N := N) A B)ᵀ * mpcStateCostMatrix (N := N) Q P * mpcFreeMatrix (N := N) A)
  let hlohiFlat : ∀ i : Fin (N * nu), (lo ∘ finProdFinEquiv.symm) i ≤
      (hi ∘ finProdFinEquiv.symm) i := fun i ↦ hlohi (finProdFinEquiv.symm i)
  let eSig : (Fin (N * nu) → Fin 3) ≃ Fin m := Fintype.equivFinOfCardEq (by simp [m])
  let G : Fin m → Matrix (Fin (N * nu)) (Fin nx) ℝ :=
    fun r ↦ mpcFeedbackGain HFlat Q₂Flat (eSig.symm r)
  let g : Fin m → Fin (N * nu) → ℝ := fun r ↦ mpcFeedbackOffset HFlat
    (lo ∘ finProdFinEquiv.symm) (hi ∘ finProdFinEquiv.symm) (eSig.symm r)
  have hcov : ∀ x₀ ∈ (Set.univ : Set (Fin nx → ℝ)), ∃ r : Fin m,
      mpcOptControl hHFlat Q₂Flat hlohiFlat x₀ = G r *ᵥ x₀ + g r := fun x₀ _ ↦
    let ⟨σ, hσ⟩ := exists_active_signature_eq hHFlat Q₂Flat hlohiFlat x₀
    ⟨eSig σ, by simpa [G, g] using hσ⟩
  obtain ⟨l, hl, hl_ub, _, F₀, _, hF₀_eval, hF₀_mm, _, _, _, hF₀_dep, hF₀_wid, hF₀_neu⟩ :=
    exists_htnn_parallel_from_coord_minMax hnu hm hX
      (fun x₀ ↦ linearMPCOptControl A B hQ hP hR hlohi x₀ ⟨0, hN⟩) fun j ↦ by
        let idx : Fin (N * nu) := finProdFinEquiv (⟨0, hN⟩, j)
        obtain ⟨lk, hlk, hlk_ub, Ck, hCk, hrep⟩ :=
          exists_minMax_mpcOptControl_of_cover hHFlat Q₂Flat hlohiFlat
            convex_univ Set.univ_nonempty G g hcov idx
        exact ⟨lk, hlk, hlk_ub, fun r ↦ G r idx, fun r ↦ g r idx, Ck, hCk,
          fun x₀ _ ↦ hrep x₀ (mem_univ x₀)⟩
  exact ⟨l, hl, hl_ub, F₀, hF₀_eval, hF₀_mm, hF₀_dep, hF₀_wid, hF₀_neu⟩

/-- **Joint intended-domain oscillating-mass MPC witness**:
on a discretized single oscillating mass-spring-damper system ($m_{\mathrm{mass}} = 1$, $k_s = 1$,
$c_d = 1/2$, forward-Euler step $\Delta t = 1/10$, $n_x = 2$, $n_u = 1$, horizon $N = 2$, unit
weights $Q = I_2$, $P = I_2$, $R = I_1$, $|u_t| \le 1$, and compact convex initial-state box
$X = [-4, 4] \times [-10, 10]$), both `exists_htnn_exact_linearMPC` (producing a genuinely
non-affine exact `HardTanhNetwork`) and `uhtnn_mpc_apgd_dist_sq_le` (with Rayleigh bounds
$\mu = 1 \le L = 2$) hold simultaneously on the exact same system. -/
theorem exists_oscillating_mass_mpc_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 1 else 1 / 10) else (if j = 0 then -1 / 10 else 19 / 20)
    let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 0 else 1 / 10
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 1; let P : Matrix (Fin 2) (Fin 2) ℝ := 1
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let lo : Fin 2 × Fin 1 → ℝ := fun _ ↦ -1; let hi : Fin 2 × Fin 1 → ℝ := fun _ ↦ 1
    let hlohi : ∀ p : Fin 2 × Fin 1, lo p ≤ hi p := fun _ ↦ by norm_num
    let X : Set (Fin 2 → ℝ) := {x₀ | x₀ 0 ∈ Icc (-4 : ℝ) 4 ∧ x₀ 1 ∈ Icc (-10 : ℝ) 10}
    let H := mpcHessian (N := 2) A B Q P R
    IsCompact X ∧ Convex ℝ X ∧ X.Nonempty ∧ H.PosDef ∧
    (∀ V : Fin 2 × Fin 1 → ℝ, 1 * (V ⬝ᵥ V) ≤ V ⬝ᵥ (H *ᵥ V) ∧ V ⬝ᵥ (H *ᵥ V) ≤ 2 * (V ⬝ᵥ V)) ∧
    ∃ (hQ : Q.PosSemidef) (hP : P.PosSemidef) (hR : R.PosDef),
      (∃ (l : ℕ) (_ : 1 ≤ l), l ≤ 512 ∧
        ∃ F : HardTanhNetwork 2 (2 * 1),
          (∀ x₀ ∈ X, ∀ (t : Fin 2) (j : Fin 1),
            F.eval x₀ (finProdFinEquiv (t, j)) = linearMPCOptControl A B hQ hP hR hlohi x₀ t j) ∧
          F.numLayers ≤ Nat.clog 2 l + 5 ∧ F.maxWidth ≤ 18 * l ∧
          F.numHiddenNeurons ≤ 2 * (46 * l - 2 + 2 * (Nat.clog 2 l + 4)) ∧
          ¬ ∃ (W : Matrix (Fin (2 * 1)) (Fin 2) ℝ) (b : Fin (2 * 1) → ℝ),
            ∀ x₀ ∈ X, F.eval x₀ = W *ᵥ x₀ + b) ∧
      (∀ (K : ℕ) (x₀ : Fin 2 → ℝ), x₀ ∈ X → ∀ u₀ : Fin (2 * 1) → ℝ,
        let β : ℝ := (Real.sqrt 2 - Real.sqrt 1) / (Real.sqrt 2 + Real.sqrt 1)
        let HFlat := Matrix.reindex finProdFinEquiv finProdFinEquiv H
        let Q₂Flat := Matrix.reindex finProdFinEquiv (Equiv.refl (Fin 2))
          ((mpcPredMatrix (N := 2) A B)ᵀ * mpcStateCostMatrix (N := 2) Q P *
            mpcFreeMatrix (N := 2) A)
        let P_net : UhtnnParams 2 (2 * 1) (K + 1) :=
          { Q₁ := fun _ ↦ HFlat, Q₂ := fun _ ↦ Q₂Flat, α := fun _ ↦ 1 / 2, β := fun _ ↦ β,
            lo := lo ∘ finProdFinEquiv.symm, hi := hi ∘ finProdFinEquiv.symm,
            lo_le_hi := fun i ↦ hlohi (finProdFinEquiv.symm i) }
        let uStarFlat : Fin (2 * 1) → ℝ :=
          stackControl (linearMPCOptControl A B hQ hP hR hlohi x₀) ∘ finProdFinEquiv.symm
        eucNorm (uStarFlat - uhtnnEval P_net u₀ x₀) ^ 2 ≤
          (1 - Real.sqrt (1 / 2)) ^ (K + 1) * (8 * eucNorm (u₀ - uStarFlat) ^ 2)) := by
  intro A B Q P R lo hi hlohi X H
  have hQ : Q.PosSemidef := Matrix.PosDef.one.posSemidef
  have hP : P.PosSemidef := Matrix.PosDef.one.posSemidef
  have hR : R.PosDef := Matrix.PosDef.one
  have hX_eq : X = Set.pi Set.univ ![Icc (-4 : ℝ) 4, Icc (-10 : ℝ) 10] := by
    ext x₀; simp only [X, mem_ofPred_eq, mem_pi, mem_univ, true_implies, Fin.forall_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  have hXcomp : IsCompact X :=
    hX_eq ▸ isCompact_univ_pi fun i ↦ by fin_cases i <;> exact isCompact_Icc
  have hXconv : Convex ℝ X := fun x hx y hy a b ha hb hab ↦
    ⟨convex_Icc (-4 : ℝ) 4 hx.1 hy.1 ha hb hab, convex_Icc (-10 : ℝ) 10 hx.2 hy.2 ha hb hab⟩
  have hXne : X.Nonempty := ⟨0, by norm_num [X]⟩
  have hHpos : H.PosDef := mpcHessian_posDef (N := 2) A B hQ hP hR
  have hHsymm : H.IsSymm := Matrix.isHermitian_iff_isSymm.mp hHpos.isHermitian
  have hH_entries : H (0, 0) (0, 0) = 40765 / 40000 ∧ H (0, 0) (1, 0) = 19 / 2000 ∧
      H (1, 0) (1, 0) = 101 / 100 := by
    dsimp only [H]; rw [mpcHessian_def]; refine ⟨?_, ?_, ?_⟩ <;>
    · simp only [Matrix.add_apply, mpcInputCostMatrix_apply, Matrix.mul_apply,
        Matrix.transpose_apply, mpcPredMatrix_apply, mpcStateCostMatrix_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue, Fin.val_zero, Fin.val_one,
        A, B, Q, P, R, Matrix.of_apply, Matrix.one_apply]
      norm_num
  have hH10 : H (1, 0) (0, 0) = 19 / 2000 := by
    simpa [Matrix.transpose_apply, hH_entries.2.1] using congrFun (congrFun hHsymm.eq (0, 0)) (1, 0)
  have hray : ∀ V : Fin 2 × Fin 1 → ℝ,
      1 * (V ⬝ᵥ V) ≤ V ⬝ᵥ (H *ᵥ V) ∧ V ⬝ᵥ (H *ᵥ V) ≤ 2 * (V ⬝ᵥ V) := fun V ↦ by
    have hvv : V ⬝ᵥ V = (V (0, 0)) ^ 2 + (V (1, 0)) ^ 2 := by
      simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one,
        Fin.isValue]; ring
    have hvHv : V ⬝ᵥ (H *ᵥ V) =
        (40765 / 40000 : ℝ) * (V (0, 0)) ^ 2 + (19 / 1000 : ℝ) * (V (0, 0) * V (1, 0)) +
          (101 / 100 : ℝ) * (V (1, 0)) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
        Fin.sum_univ_one, Fin.isValue, hH_entries.1, hH_entries.2.1, hH10, hH_entries.2.2]; ring
    rw [hvv, hvHv]
    exact
      ⟨by nlinarith [sq_nonneg (V (0, 0) + V (1, 0)), sq_nonneg (V (0, 0)), sq_nonneg (V (1, 0))],
       by nlinarith [sq_nonneg (V (0, 0) - V (1, 0)), sq_nonneg (V (0, 0)), sq_nonneg (V (1, 0))]⟩
  obtain ⟨l, hl, hl_ub, F, hF_eval, _, hF_dep, hF_wid, hF_neu⟩ :=
    exists_htnn_exact_linearMPC (by decide : 1 ≤ 2) (by decide : 1 ≤ 1) A B hQ hP hR hlohi hXcomp
  have hclog9 : Nat.clog 2 (3 ^ (2 * 1)) = 4 := by decide
  have hm9_max : max (3 ^ (2 * 1)) 2 = 9 := by decide
  have hm9 : 3 ^ (2 * 1) = 9 := by decide
  have hnonaff : ¬ ∃ (W : Matrix (Fin (2 * 1)) (Fin 2) ℝ) (b : Fin (2 * 1) → ℝ),
      ∀ x₀ ∈ X, F.eval x₀ = W *ᵥ x₀ + b := by
    rintro ⟨W, b, haff⟩
    let hHFlat : (Matrix.reindex finProdFinEquiv finProdFinEquiv H).PosDef :=
      hHpos.submatrix finProdFinEquiv.symm.injective
    let Q₂Flat := Matrix.reindex finProdFinEquiv (Equiv.refl (Fin 2))
      ((mpcPredMatrix (N := 2) A B)ᵀ * mpcStateCostMatrix (N := 2) Q P * mpcFreeMatrix (N := 2) A)
    let hlohiFlat : ∀ i : Fin (2 * 1), (lo ∘ finProdFinEquiv.symm) i ≤
        (hi ∘ finProdFinEquiv.symm) i := fun i ↦ hlohi (finProdFinEquiv.symm i)
    have hidx0 : finProdFinEquiv ((0 : Fin 2), (0 : Fin 1)) = (0 : Fin (2 * 1)) := rfl
    have hsymm0 : finProdFinEquiv.symm (0 : Fin (2 * 1)) = ((0 : Fin 2), (0 : Fin 1)) := rfl
    have hsymm1 : finProdFinEquiv.symm (1 : Fin (2 * 1)) = ((1 : Fin 2), (0 : Fin 1)) := rfl
    have hq0 : ∀ s : ℝ, (Q₂Flat *ᵥ ![0, s]) 0 = (14539 / 80000 : ℝ) * s := fun s ↦ by
      rw [reindex_mpcLinearTerm_eq, Function.comp_apply, hsymm0, mpcLinearTerm_def]
      have hA2 : (A ^ 2) 0 1 = 39 / 200 ∧ (A ^ 2) 1 1 = 357 / 400 := by
        rw [sq]; refine ⟨?_, ?_⟩ <;> (simp [Matrix.mul_apply, Fin.sum_univ_two, A]; norm_num)
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
        mpcPredMatrix_apply, mpcStateCostMatrix_apply, mpcFreeMatrix_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue, Fin.val_zero, Fin.val_one,
        hA2.1, hA2.2, A, B, Q, P, Matrix.of_apply, Matrix.one_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]; norm_num
    have hu_zero : mpcOptControl hHFlat Q₂Flat hlohiFlat ![0, 0] = 0 := by
      have h0_mem : ∀ i : Fin (2 * 1), (0 : Fin (2 * 1) → ℝ) i ∈
          Icc ((lo ∘ finProdFinEquiv.symm) i) ((hi ∘ finProdFinEquiv.symm) i) := fun _ ↦ by
        norm_num [lo, hi]
      have h0_zero : (![(0 : ℝ), 0] : Fin 2 → ℝ) = 0 := by ext i; fin_cases i <;> rfl
      symm; rw [mpcOptControl_vi_iff hHFlat Q₂Flat hlohiFlat ![0, 0] h0_mem]
      intro v _; rw [h0_zero, mulVec_zero, mulVec_zero, add_zero, zero_dotProduct]
    have hsat : ∀ s : ℝ, 8 ≤ s → mpcOptControl hHFlat Q₂Flat hlohiFlat ![0, s] 0 = -1 :=
      fun s hs ↦ by
        set u := mpcOptControl hHFlat Q₂Flat hlohiFlat ![0, s]
        have hu_box := mpcOptControl_mem_box hHFlat Q₂Flat hlohiFlat ![0, s]
        have hkkt := (mpcOptControl_kkt_iff hHFlat Q₂Flat hlohiFlat ![0, s] hu_box).mp rfl
        have hu0 : -1 ≤ u 0 := (hu_box 0).1; have hu1 : -1 ≤ u 1 := (hu_box 1).1
        have hHu0 : (Matrix.reindex finProdFinEquiv finProdFinEquiv H *ᵥ u) 0 =
            (40765 / 40000 : ℝ) * u 0 + (19 / 2000 : ℝ) * u 1 := by
          simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
            hsymm0]; rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
          change H (0, 0) (finProdFinEquiv.symm 0) * u 0 +
            H (0, 0) (finProdFinEquiv.symm 1) * u 1 = _
          rw [hsymm0, hsymm1, hH_entries.1, hH_entries.2.1]
        have hpos : 0 < (Matrix.reindex finProdFinEquiv finProdFinEquiv H *ᵥ u +
            Q₂Flat *ᵥ ![0, s]) 0 := by simp only [Pi.add_apply]; rw [hHu0, hq0 s]; linarith
        exact (hkkt 0).1 hpos
    have hx_a : (![(0 : ℝ), 0] : Fin 2 → ℝ) ∈ X := by norm_num [X]
    have hx_b : (![(0 : ℝ), 8] : Fin 2 → ℝ) ∈ X := by norm_num [X]
    have hx_c : (![(0 : ℝ), 10] : Fin 2 → ℝ) ∈ X := by norm_num [X]
    have hv_a : F.eval ![0, 0] 0 = 0 := by
      rw [← hidx0, hF_eval ![0, 0] hx_a 0 0, linearMPCOptControl_def]; dsimp only
      rw [hidx0]; exact congrFun hu_zero 0
    have hv_b : F.eval ![0, 8] 0 = -1 := by
      rw [← hidx0, hF_eval ![0, 8] hx_b 0 0, linearMPCOptControl_def]; dsimp only
      rw [hidx0]; exact hsat 8 le_rfl
    have hv_c : F.eval ![0, 10] 0 = -1 := by
      rw [← hidx0, hF_eval ![0, 10] hx_c 0 0, linearMPCOptControl_def]; dsimp only
      rw [hidx0]; exact hsat 10 (by norm_num)
    have ha := congrFun (haff ![0, 0] hx_a) 0; have hb := congrFun (haff ![0, 8] hx_b) 0
    have hc := congrFun (haff ![0, 10] hx_c) 0
    rw [hv_a] at ha; rw [hv_b] at hb; rw [hv_c] at hc
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one] at ha hb hc; linarith
  refine ⟨hXcomp, hXconv, hXne, hHpos, hray, hQ, hP, hR, ⟨l, hl, by simpa using hl_ub, F, hF_eval,
    by rw [hclog9] at hF_dep; omega, by rw [hm9_max] at hF_wid; omega, ?_, hnonaff⟩, ?_⟩
  · rw [hclog9, hm9] at hF_neu
    simpa [show 2 * l * (1 + 2 * 9 + 4) = 46 * l by ring] using hF_neu
  · intro K x₀ _ u₀
    let uStarSeq := linearMPCOptControl A B hQ hP hR hlohi x₀
    let uStar : Fin 2 × Fin 1 → ℝ := stackControl uStarSeq
    have huStar_mem : ∀ p : Fin 2 × Fin 1, uStar p ∈ Icc (lo p) (hi p) := fun ⟨t, j⟩ ↦
      linearMPCOptControl_mem_box A B hQ hP hR hlohi x₀ t j
    have huStar_min : ∀ V : Fin 2 × Fin 1 → ℝ, (∀ p, V p ∈ Icc (lo p) (hi p)) →
        (1 / 2 : ℝ) * (uStar ⬝ᵥ (H *ᵥ uStar)) + mpcLinearTerm (N := 2) A B Q P x₀ ⬝ᵥ uStar ≤
        (1 / 2 : ℝ) * (V ⬝ᵥ (H *ᵥ V)) + mpcLinearTerm (N := 2) A B Q P x₀ ⬝ᵥ V := fun V hV ↦ by
      let vSeq : Fin 2 → Fin 1 → ℝ := fun t j ↦ V (t, j)
      have hcost := (linearMPCOptControl_minimizes_mpcCost (by decide : 0 < 2)
        A B hQ hP hR hlohi x₀).1 vSeq fun t j ↦ hV (t, j)
      have hsub := mpcCost_sub_eq_condensed (by decide : 0 < 2) A B hQ hP R x₀ uStarSeq vSeq
      have hvSeq : stackControl vSeq = V := by ext ⟨t, j⟩; rfl
      rw [hvSeq] at hsub; change _ ≤ _; linarith
    have hapgd := uhtnn_mpc_apgd_dist_sq_le (K := K) A B Q P R hHsymm
      (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) ≤ 2)
      (fun V ↦ (hray V).1) (fun V ↦ (hray V).2) hlohi x₀ huStar_mem huStar_min u₀
    simpa only [show (4 * (2 : ℝ) / 1) = 8 by norm_num] using hapgd

end LinearMPCBridgeAndWitness

end Papers.arxiv_2401_05076
