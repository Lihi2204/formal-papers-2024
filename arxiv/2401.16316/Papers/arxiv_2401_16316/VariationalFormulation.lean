module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amanda E. Diegel, Cheng Wang, Steven M.
   Wise, "Convergence Analysis of a Preconditioned Steepest Descent Solver for the Cahn-Hilliard
   Equation with Logarithmic Potential", arXiv:2401.16316 (v1),
   https://arxiv.org/abs/2401.16316v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_16316.ConvexSplitting
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.Order.Compact

/-!
# Variational Formulation, Unconditional Solvability, and Positivity Preservation

Discrete strictly convex PSD energy functional $J_h(\phi)$, nonlinear operator
$\mathcal{N}_h(\phi)$, first and second Gateaux variations $\delta_\phi J_h$ and
$\delta_{\phi\phi} J_h$ on $\mathring{\mathcal{C}}_{\mathrm{per}}$, variational equivalence with
the convex-splitting scheme (Lemma 3.1), unconditional unique solvability, strict positivity
preservation $\|\phi^{k+1}\|_\infty < 1$, and mass conservation (Theorem 2.3), and the initial
PSD energy error bound $e_0 \le \Delta t R_k$ (Equation (4.30)).

## Main declarations

- `Papers.arxiv_2401_16316.psdEnergy`: discrete strictly convex functional $J_h(\phi)$ (3.4).
- `Papers.arxiv_2401_16316.nonlinearOp`: nonlinear discrete operator $\mathcal{N}_h(\phi)$ (3.1).
- `Papers.arxiv_2401_16316.psdFirstVar` and `Papers.arxiv_2401_16316.psdSecondVar`: first
  and second Gateaux variations of $J_h$.
- `Papers.arxiv_2401_16316.psdSecondVar_nonneg`: positive semi-definiteness of
  $\delta_{\phi\phi} J_h$ (3.8).
- `Papers.arxiv_2401_16316.psdEnergy_sub_ge_firstVar`: global convexity support inequality
  $J_h(u) - J_h(v) \ge \delta_\phi J_h(v)(u - v)$.
- `Papers.arxiv_2401_16316.isConvexSplittingStep_iff_psdFirstVar_zero`: variational
  equivalence of the nonlinear scheme and critical points of $J_h$ (Lemma 3.1).
- `Papers.arxiv_2401_16316.exists_unique_convexSplittingStep`: unconditional unique
  solvability, strict positivity preservation, and mass conservation (Theorem 2.3).
- `Papers.arxiv_2401_16316.rkQuantity` and `Papers.arxiv_2401_16316.psdEnergy_init_sub_sol_le`:
  discrete energy-increment decomposition $e_0 \le \Delta t R_k$ (Equation (4.30)).

## Source correspondence

- `psd_final.tex` (arXiv:2401.16316v1), Sections 2.2, 3, and 4:
  `\label{CH-positivity}`, `\label{error-phi-2}`.

## Formalization notes

None in the statements formalized in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_16316

open Finset

/-- Discrete strictly convex functional $J_h(\phi)$ (Equation (3.4)). -/
def psdEnergy {N : ℕ} [NeZero N] (θ₀ ε dt : ℝ) (uPrev u : GridFun N) : ℝ :=
  (1 / 2 : ℝ) * hMinusOneSq (u - uPrev) +
    dt * cellInner (fun p ↦ floryHugginsPotential (u p)) (fun _ ↦ 1) +
    (ε ^ 2 * dt / 2) * (gradNorm u) ^ 2 -
    cellInner (fun p ↦ θ₀ * dt * uPrev p) u

lemma psdEnergy_def {N : ℕ} [NeZero N] (θ₀ ε dt : ℝ) (uPrev u : GridFun N) :
    psdEnergy θ₀ ε dt uPrev u =
      (1 / 2 : ℝ) * hMinusOneSq (u - uPrev) +
        dt * cellInner (fun p ↦ floryHugginsPotential (u p)) (fun _ ↦ 1) +
        (ε ^ 2 * dt / 2) * (gradNorm u) ^ 2 -
        cellInner (fun p ↦ θ₀ * dt * uPrev p) u := by
  unfold psdEnergy; rfl

/-- Nonlinear operator $\mathcal{N}_h(\phi)$ (Equation (3.1)). -/
def nonlinearOp {N : ℕ} [NeZero N] (ε dt : ℝ) (uPrev u : GridFun N) : GridFun N :=
  fun p ↦ (weightedInvElliptic (unitEdgeCoeff N) (toMeanZero (u - uPrev))).1 p +
    dt * floryHugginsDeriv (u p) - ε ^ 2 * dt * discreteLaplacian u p

lemma nonlinearOp_apply {N : ℕ} [NeZero N] (ε dt : ℝ) (uPrev u : GridFun N) (p : GridIdx N) :
    nonlinearOp ε dt uPrev u p =
      (weightedInvElliptic (unitEdgeCoeff N) (toMeanZero (u - uPrev))).1 p +
        dt * floryHugginsDeriv (u p) - ε ^ 2 * dt * discreteLaplacian u p := by
  unfold nonlinearOp; rfl

/-- First Gateaux variation $\delta_\phi J_h(\phi)(v)$ (Equation (3.6)). -/
def psdFirstVar {N : ℕ} [NeZero N] (θ₀ ε dt : ℝ) (uPrev u v : GridFun N) : ℝ :=
  cellInner (weightedInvElliptic (unitEdgeCoeff N) (toMeanZero (u - uPrev))).1 v +
    dt * cellInner (fun p ↦ floryHugginsDeriv (u p)) v +
    ε ^ 2 * dt * edgeInner (discreteGrad u) (discreteGrad v) -
    cellInner (fun p ↦ θ₀ * dt * uPrev p) v

lemma psdFirstVar_def {N : ℕ} [NeZero N] (θ₀ ε dt : ℝ) (uPrev u v : GridFun N) :
    psdFirstVar θ₀ ε dt uPrev u v =
      cellInner (weightedInvElliptic (unitEdgeCoeff N) (toMeanZero (u - uPrev))).1 v +
        dt * cellInner (fun p ↦ floryHugginsDeriv (u p)) v +
        ε ^ 2 * dt * edgeInner (discreteGrad u) (discreteGrad v) -
        cellInner (fun p ↦ θ₀ * dt * uPrev p) v := by
  unfold psdFirstVar; rfl

/-- Second Gateaux variation $\delta_{\phi\phi} J_h(\phi)(v, w)$ (Equation (3.7)). -/
def psdSecondVar {N : ℕ} [NeZero N] (ε dt : ℝ) (u v w : GridFun N) : ℝ :=
  cellInner (weightedInvElliptic (unitEdgeCoeff N) (toMeanZero v)).1 w +
    dt * cellInner (fun p ↦ floryHugginsSecondDeriv (u p) * v p) w +
    ε ^ 2 * dt * edgeInner (discreteGrad v) (discreteGrad w)

lemma psdSecondVar_def {N : ℕ} [NeZero N] (ε dt : ℝ) (u v w : GridFun N) :
    psdSecondVar ε dt u v w =
      cellInner (weightedInvElliptic (unitEdgeCoeff N) (toMeanZero v)).1 w +
        dt * cellInner (fun p ↦ floryHugginsSecondDeriv (u p) * v p) w +
        ε ^ 2 * dt * edgeInner (discreteGrad v) (discreteGrad w) := by
  unfold psdSecondVar; rfl

lemma psdFirstVar_eq_cellInner_nonlinearOp {N : ℕ} [NeZero N] (θ₀ ε dt : ℝ)
    (uPrev u v : GridFun N) :
    psdFirstVar θ₀ ε dt uPrev u v =
      cellInner (fun p ↦ nonlinearOp ε dt uPrev u p - θ₀ * dt * uPrev p) v := by
  have heq : (fun p ↦ nonlinearOp ε dt uPrev u p - θ₀ * dt * uPrev p) =
      (weightedInvElliptic (unitEdgeCoeff N) (toMeanZero (u - uPrev))).1 +
        (dt • (fun p ↦ floryHugginsDeriv (u p)) -
          ((ε ^ 2 * dt) • discreteLaplacian u + (fun p ↦ θ₀ * dt * uPrev p))) := by
    ext p
    simp only [nonlinearOp_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [heq, cellInner_add_left, cellInner_sub_left, cellInner_add_left, cellInner_smul_left,
    cellInner_smul_left, cellInner_comm (discreteLaplacian u) v, inner_discreteLaplacian_eq_neg,
    edgeInner_grad_comm]
  rw [psdFirstVar_def]
  ring

private lemma cellInner_mul_self_nonneg {N : ℕ} [NeZero N] {w : GridFun N} (hw : ∀ p, 0 ≤ w p)
    (u : GridFun N) :
    0 ≤ cellInner (fun p ↦ w p * u p) u := by
  rw [cellInner_def]
  exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun p _ ↦ by
    have h := mul_nonneg (hw p) (mul_self_nonneg (u p))
    nlinarith)

/-- Equation (3.8): positive semi-definiteness $\delta_{\phi\phi} J_h(\phi)(v, v) \ge 0$
for all $v \in \mathring{\mathcal{C}}_{\mathrm{per}}$. -/
lemma psdSecondVar_nonneg {N : ℕ} [NeZero N] {ε dt : ℝ} (hdt : 0 ≤ dt)
    {u : GridFun N} (hu : ∀ p, |u p| < 1) (v : MeanZeroGrid N) :
    0 ≤ psdSecondVar ε dt u v.1 v.1 := by
  rw [psdSecondVar_def]
  have h1 : 0 ≤ cellInner (weightedInvElliptic (unitEdgeCoeff N) (toMeanZero v.1)).1 v.1 := by
    have hv : toMeanZero v.1 = v :=
      Subtype.ext (toMeanZero_val_of_mean_zero ((mem_meanZeroGrid_iff v.1).mp v.2))
    rw [hv, cellInner_comm, ← hMinusOneInner_eq_cellInner]
    exact hMinusOneInner_self_nonneg v
  have h2 : 0 ≤ cellInner (fun p ↦ floryHugginsSecondDeriv (u p) * v.1 p) v.1 := by
    refine cellInner_mul_self_nonneg (fun p ↦ ?_) v.1
    have hp := abs_lt.mp (hu p)
    exact le_of_lt (floryHugginsSecondDeriv_pos hp.1 hp.2)
  have h3 : 0 ≤ edgeInner (discreteGrad v.1) (discreteGrad v.1) := by
    rw [← sq_gradNorm]
    exact sq_nonneg _
  have ht2 : 0 ≤ dt * cellInner (fun p ↦ floryHugginsSecondDeriv (u p) * v.1 p) v.1 :=
    mul_nonneg hdt h2
  have ht3 : 0 ≤ ε ^ 2 * dt * edgeInner (discreteGrad v.1) (discreteGrad v.1) :=
    mul_nonneg (mul_nonneg (sq_nonneg ε) hdt) h3
  linarith

private lemma hMinusOneSq_sub_ge {N : ℕ} [NeZero N] (w₁ w₂ : MeanZeroGrid N) :
    2 * cellInner (weightedInvElliptic (unitEdgeCoeff N) w₂).1 (w₁.1 - w₂.1) ≤
      hMinusOneSq w₁.1 - hMinusOneSq w₂.1 := by
  rw [hMinusOneSq_eq_sq_norm, hMinusOneSq_eq_sq_norm, sq_hMinusOneNorm, sq_hMinusOneNorm]
  have hw₁ : w₁ = w₂ + (w₁ - w₂) := (add_sub_cancel w₂ w₁).symm
  have hdiff : hMinusOneInner w₁ w₁ - hMinusOneInner w₂ w₂ =
      2 * hMinusOneInner w₂ (w₁ - w₂) + hMinusOneInner (w₁ - w₂) (w₁ - w₂) := by
    conv_lhs => rw [hw₁]
    simp only [hMinusOneInner_add_left, hMinusOneInner_add_right]
    rw [hMinusOneInner_comm (w₁ - w₂) w₂]
    ring
  have hsym : hMinusOneInner w₂ (w₁ - w₂) =
      cellInner (weightedInvElliptic (unitEdgeCoeff N) w₂).1 (w₁.1 - w₂.1) := by
    rw [hMinusOneInner_comm, hMinusOneInner_eq_cellInner, cellInner_comm]
    rfl
  rw [hdiff, hsym]
  have hnonneg : 0 ≤ hMinusOneInner (w₁ - w₂) (w₁ - w₂) := hMinusOneInner_self_nonneg _
  linarith

/-- Global convexity support inequality for $J_h$: for $u \in W_h \cap \{|u| \le 1\}$ and
$v \in W_h \cap \{|v| < 1\}$, $J_h(u) - J_h(v) \ge \delta_\phi J_h(v)(u - v)$. -/
theorem psdEnergy_sub_ge_firstVar {N : ℕ} [NeZero N] {θ₀ ε dt : ℝ} (hdt : 0 ≤ dt)
    {uPrev u v : GridFun N} (huW : inAdmissibleSet uPrev u) (hvW : inAdmissibleSet uPrev v)
    (hu : ∀ p, |u p| ≤ 1) (hv : ∀ p, |v p| < 1) :
    psdFirstVar θ₀ ε dt uPrev v (u - v) ≤
      psdEnergy θ₀ ε dt uPrev u - psdEnergy θ₀ ε dt uPrev v := by
  have huMean : gridMean (u - uPrev) = 0 := (inAdmissibleSet_iff uPrev u).mp huW
  have hvMean : gridMean (v - uPrev) = 0 := (inAdmissibleSet_iff uPrev v).mp hvW
  let wu : MeanZeroGrid N := ⟨u - uPrev, (mem_meanZeroGrid_iff _).mpr huMean⟩
  let wv : MeanZeroGrid N := ⟨v - uPrev, (mem_meanZeroGrid_iff _).mpr hvMean⟩
  have hwv : toMeanZero (v - uPrev) = wv := Subtype.ext (toMeanZero_val_of_mean_zero hvMean)
  have hdiff_w : wu.1 - wv.1 = u - v := by
    ext p
    simp [wu, wv]
  have h1 : cellInner (weightedInvElliptic (unitEdgeCoeff N) (toMeanZero (v - uPrev))).1 (u - v) ≤
      (1 / 2 : ℝ) * hMinusOneSq (u - uPrev) - (1 / 2 : ℝ) * hMinusOneSq (v - uPrev) := by
    rw [hwv, ← hdiff_w]
    have hsub := hMinusOneSq_sub_ge wu wv
    dsimp [wu, wv] at hsub
    linarith
  have h2 : cellInner (fun p ↦ floryHugginsDeriv (v p)) (u - v) ≤
      cellInner (fun p ↦ floryHugginsPotential (u p)) (fun _ ↦ 1) -
      cellInner (fun p ↦ floryHugginsPotential (v p)) (fun _ ↦ 1) := by
    have hle := cellInner_le_cellInner_of_nonneg
      (u := fun p ↦ floryHugginsDeriv (v p) * (u p - v p))
      (v := fun p ↦ floryHugginsPotential (u p) - floryHugginsPotential (v p))
      (w := fun _ ↦ 1) (fun _ ↦ zero_le_one) fun p ↦ by
        have hup := abs_le.mp (hu p)
        have hvp := abs_lt.mp (hv p)
        exact floryHugginsPotential_sub_ge hup.1 hup.2 hvp.1 hvp.2
    have hleft : cellInner (fun p ↦ floryHugginsDeriv (v p)) (u - v) =
        cellInner (fun p ↦ floryHugginsDeriv (v p) * (u p - v p)) (fun _ ↦ 1) := by
      rw [cellInner_def, cellInner_def]
      congr 1
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp [mul_one]
    have hright : cellInner (fun p ↦ floryHugginsPotential (u p) - floryHugginsPotential (v p))
        (fun _ ↦ 1) =
        cellInner (fun p ↦ floryHugginsPotential (u p)) (fun _ ↦ 1) -
        cellInner (fun p ↦ floryHugginsPotential (v p)) (fun _ ↦ 1) := by
      rw [← cellInner_sub_left]
      rfl
    linarith
  have h3 : (ε ^ 2 * dt / 2) * (gradNorm v) ^ 2 +
      ε ^ 2 * dt * edgeInner (discreteGrad v) (discreteGrad (u - v)) ≤
      (ε ^ 2 * dt / 2) * (gradNorm u) ^ 2 := by
    have hg := gradNorm_sq_sub_ge u v
    have he2dt : 0 ≤ ε ^ 2 * dt := mul_nonneg (sq_nonneg ε) hdt
    nlinarith
  have h4 : cellInner (fun p ↦ θ₀ * dt * uPrev p) u -
      cellInner (fun p ↦ θ₀ * dt * uPrev p) v =
      cellInner (fun p ↦ θ₀ * dt * uPrev p) (u - v) :=
    (cellInner_sub_right _ u v).symm
  rw [psdFirstVar_def, psdEnergy_def, psdEnergy_def]
  nlinarith

private lemma cellInner_eq_zero_of_orth_meanZero {N : ℕ} [NeZero N] {g : GridFun N}
    (hg : ∀ v : MeanZeroGrid N, cellInner g v.1 = 0) (p q : GridIdx N) :
    g p = g q := by
  let v : MeanZeroGrid N := ⟨fun r ↦ (if r = p then 1 else 0) - (if r = q then 1 else 0), by
    rw [mem_meanZeroGrid_iff, gridMean_def, cellInner_def]
    simp [Finset.sum_sub_distrib]⟩
  have h0 := hg v
  rw [cellInner_def] at h0
  have hh2 : (meshSize N) ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos (meshSize_pos N))
  have hsum0 := (mul_eq_zero.mp h0).resolve_left hh2
  have hsum : ∑ r : GridIdx N,
      g r * ((if r = p then (1 : ℝ) else 0) - (if r = q then 1 else 0)) = g p - g q := by
    simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  dsimp [v] at hsum0
  linarith

/-- Lemma 3.1 (variational characterization): for $\Delta t \ne 0$, $\phi$ satisfies the
first-order convex-splitting scheme (2.6) iff $\phi \in W_h$ and $\delta_\phi J_h(\phi)(v) = 0$
for all $v \in \mathring{\mathcal{C}}_{\mathrm{per}}$. -/
theorem isConvexSplittingStep_iff_psdFirstVar_zero {N : ℕ} [NeZero N] {θ₀ ε dt : ℝ}
    (hdt : dt ≠ 0) {uPrev u : GridFun N} :
    IsConvexSplittingStep θ₀ ε dt uPrev u ↔
      inAdmissibleSet uPrev u ∧ ∀ v : MeanZeroGrid N, psdFirstVar θ₀ ε dt uPrev u v.1 = 0 := by
  constructor
  · intro hstep
    have hstep' := (isConvexSplittingStep_iff θ₀ ε dt uPrev u).mp hstep
    have hmean0 : gridMean (u - uPrev) = 0 := by
      have hdiff : u - uPrev = dt • discreteLaplacian (chemicalPotential θ₀ ε uPrev u) := by
        ext p
        have hp := hstep' p
        rw [div_eq_iff hdt] at hp
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        linarith
      rw [hdiff, gridMean_smul, gridMean_discreteLaplacian, mul_zero]
    have hmean : inAdmissibleSet uPrev u := (inAdmissibleSet_iff uPrev u).mpr hmean0
    refine ⟨hmean, fun v ↦ ?_⟩
    rw [psdFirstVar_eq_cellInner_nonlinearOp]
    let w : MeanZeroGrid N := ⟨u - uPrev, (mem_meanZeroGrid_iff _).mpr hmean0⟩
    have hw : toMeanZero (u - uPrev) = w := Subtype.ext (toMeanZero_val_of_mean_zero hmean0)
    have hlap_eq :
        discreteLaplacian (fun p ↦ nonlinearOp ε dt uPrev u p - θ₀ * dt * uPrev p) = 0 := by
      ext p
      have hlap_inv : discreteLaplacian (weightedInvElliptic (unitEdgeCoeff N) w).1 p =
          -(u p - uPrev p) :=
        congr_fun (discreteLaplacian_weightedInvElliptic w) p
      have hp := hstep' p
      rw [div_eq_iff hdt] at hp
      have hlin_lap : discreteLaplacian
          (fun q ↦ (weightedInvElliptic (unitEdgeCoeff N) w).1 q +
            dt * floryHugginsDeriv (u q) - ε ^ 2 * dt * discreteLaplacian u q -
            θ₀ * dt * uPrev q) p =
          discreteLaplacian (weightedInvElliptic (unitEdgeCoeff N) w).1 p +
            dt * discreteLaplacian (chemicalPotential θ₀ ε uPrev u) p := by
        simp only [discreteLaplacian_apply, chemicalPotential_apply]
        ring
      have harg : (fun q ↦ nonlinearOp ε dt uPrev u q - θ₀ * dt * uPrev q) =
          (fun q ↦ (weightedInvElliptic (unitEdgeCoeff N) w).1 q +
            dt * floryHugginsDeriv (u q) - ε ^ 2 * dt * discreteLaplacian u q -
            θ₀ * dt * uPrev q) := by
        ext q; simp [nonlinearOp_apply, hw]
      rw [harg]
      change discreteLaplacian
          (fun q ↦ (weightedInvElliptic (unitEdgeCoeff N) w).1 q +
            dt * floryHugginsDeriv (u q) - ε ^ 2 * dt * discreteLaplacian u q -
            θ₀ * dt * uPrev q) p = 0
      rw [hlin_lap, hlap_inv]
      linarith
    exact cellInner_const_meanZero (const_of_discreteLaplacian_zero hlap_eq) v
  · rintro ⟨hmean, horth⟩
    have hmean0 : gridMean (u - uPrev) = 0 := (inAdmissibleSet_iff uPrev u).mp hmean
    have horth' : ∀ v : MeanZeroGrid N,
        cellInner (fun p ↦ nonlinearOp ε dt uPrev u p - θ₀ * dt * uPrev p) v.1 = 0 := by
      intro v
      rw [← psdFirstVar_eq_cellInner_nonlinearOp]
      exact horth v
    have hconst := cellInner_eq_zero_of_orth_meanZero horth'
    let w : MeanZeroGrid N := ⟨u - uPrev, (mem_meanZeroGrid_iff _).mpr hmean0⟩
    have hw : toMeanZero (u - uPrev) = w := Subtype.ext (toMeanZero_val_of_mean_zero hmean0)
    rw [isConvexSplittingStep_iff]
    intro p
    have hlap0 : discreteLaplacian
        (fun q ↦ nonlinearOp ε dt uPrev u q - θ₀ * dt * uPrev q) p = 0 := by
      simp only [discreteLaplacian_apply]
      rw [hconst (p.1 + 1, p.2) p, hconst (p.1 - 1, p.2) p,
        hconst (p.1, p.2 + 1) p, hconst (p.1, p.2 - 1) p]
      ring
    have hlap_inv : discreteLaplacian (weightedInvElliptic (unitEdgeCoeff N) w).1 p =
        -(u p - uPrev p) :=
      congr_fun (discreteLaplacian_weightedInvElliptic w) p
    have hlin_lap : discreteLaplacian
        (fun q ↦ (weightedInvElliptic (unitEdgeCoeff N) w).1 q +
          dt * floryHugginsDeriv (u q) - ε ^ 2 * dt * discreteLaplacian u q -
          θ₀ * dt * uPrev q) p =
        discreteLaplacian (weightedInvElliptic (unitEdgeCoeff N) w).1 p +
          dt * discreteLaplacian (chemicalPotential θ₀ ε uPrev u) p := by
      simp only [discreteLaplacian_apply, chemicalPotential_apply]
      ring
    have harg : (fun q ↦ nonlinearOp ε dt uPrev u q - θ₀ * dt * uPrev q) =
        (fun q ↦ (weightedInvElliptic (unitEdgeCoeff N) w).1 q +
          dt * floryHugginsDeriv (u q) - ε ^ 2 * dt * discreteLaplacian u q -
          θ₀ * dt * uPrev q) := by
      ext q; simp [nonlinearOp_apply, hw]
    rw [harg] at hlap0
    change discreteLaplacian
        (fun q ↦ (weightedInvElliptic (unitEdgeCoeff N) w).1 q +
          dt * floryHugginsDeriv (u q) - ε ^ 2 * dt * discreteLaplacian u q -
          θ₀ * dt * uPrev q) p = 0 at hlap0
    rw [hlin_lap, hlap_inv] at hlap0
    rw [div_eq_iff hdt]
    linarith

private lemma psdEnergy_continuous {N : ℕ} [NeZero N] (θ₀ ε dt : ℝ) (uPrev : GridFun N) :
    Continuous (psdEnergy θ₀ ε dt uPrev) := by
  have heq : psdEnergy θ₀ ε dt uPrev = fun u ↦
      (1 / 2 : ℝ) * hMinusOneInner (toMeanZero (u - uPrev)) (toMeanZero (u - uPrev)) +
        dt * cellInner (fun p ↦ floryHugginsPotential (u p)) (fun _ ↦ 1) +
        (ε ^ 2 * dt / 2) * (gradNorm u) ^ 2 -
        cellInner (fun p ↦ θ₀ * dt * uPrev p) u := by
    ext u; rw [psdEnergy_def, hMinusOneSq_def]
  rw [heq]
  have hsub : Continuous (fun u : GridFun N ↦ u - uPrev) := continuous_id.sub continuous_const
  have htoMean : Continuous (fun w : GridFun N ↦ toMeanZero w) := by
    refine Continuous.subtype_mk ?_ _
    rw [continuous_pi_iff]
    intro p
    simp only [toMeanZero_apply]
    exact (continuous_apply p).sub continuous_gridMean
  have h1 : Continuous (fun u : GridFun N ↦
      hMinusOneInner (toMeanZero (u - uPrev)) (toMeanZero (u - uPrev))) :=
    continuous_hMinusOneInner_self.comp (htoMean.comp hsub)
  have h2 : Continuous (fun u : GridFun N ↦
      cellInner (fun p ↦ floryHugginsPotential (u p)) (fun _ ↦ 1)) :=
    continuous_cellInner_apply continuous_floryHugginsPotential (fun _ ↦ 1)
  have h3 : Continuous (fun u : GridFun N ↦ (gradNorm u) ^ 2) := continuous_gradNorm_sq
  have h4 : Continuous (fun u : GridFun N ↦ cellInner (fun p ↦ θ₀ * dt * uPrev p) u) :=
    continuous_cellInner_right _
  exact (((continuous_const.mul h1).add (continuous_const.mul h2)).add
    (continuous_const.mul h3)).sub h4

/-- Theorem 2.3 (unconditional unique solvability and strict positivity preservation):
for $\Delta t > 0$, $\varepsilon > 0$, and any $\phi^k \in \mathcal{C}_{\mathrm{per}}$ with
$|\overline{\phi^k}| < 1$, there exists a unique $\phi^{k+1} \in \mathcal{C}_{\mathrm{per}}$
solving the convex-splitting scheme (2.6) with $\|\phi^{k+1}\|_\infty < 1$. -/
theorem exists_unique_convexSplittingStep {N : ℕ} [NeZero N] {θ₀ ε dt : ℝ} (hε : 0 < ε)
    (hdt : 0 < dt) {uPrev : GridFun N} (hmean : |gridMean uPrev| < 1) :
    ∃! uNext : GridFun N, IsConvexSplittingStep θ₀ ε dt uPrev uNext ∧ linfNorm uNext < 1 := by
  let c := gridMean uPrev
  have hc : -1 < c ∧ c < 1 := abs_lt.mp hmean
  let box : Set (GridFun N) :=
    {u | inAdmissibleSet uPrev u ∧ ∀ p : GridIdx N, -1 ≤ u p ∧ u p ≤ 1}
  let uConst : GridFun N := fun _ ↦ c
  have huConst_mem : uConst ∈ box := by
    refine ⟨?_, fun _ ↦ ⟨le_of_lt hc.1, le_of_lt hc.2⟩⟩
    rw [inAdmissibleSet_iff, gridMean_sub, gridMean_const]
    dsimp [c]
    ring
  have hbox_closed : IsClosed box := by
    have h1 : IsClosed {u : GridFun N | inAdmissibleSet uPrev u} := by
      simp only [inAdmissibleSet_iff]
      exact isClosed_eq (continuous_gridMean.comp (continuous_id.sub continuous_const))
        continuous_const
    have h2 : IsClosed {u : GridFun N | ∀ p : GridIdx N, -1 ≤ u p ∧ u p ≤ 1} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun p ↦ (isClosed_le continuous_const (continuous_apply p)).inter
        (isClosed_le (continuous_apply p) continuous_const)
    exact h1.inter h2
  have hbox_compact : IsCompact box := by
    refine Metric.isCompact_of_isClosed_isBounded hbox_closed ?_
    rw [isBounded_iff_forall_norm_le]
    refine ⟨1, fun u hu ↦ ?_⟩
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro p
    rw [Real.norm_eq_abs, abs_le]
    exact hu.2 p
  obtain ⟨uStar, huStar_mem, huStar_min⟩ :=
    hbox_compact.exists_isMinOn ⟨uConst, huConst_mem⟩
      (psdEnergy_continuous θ₀ ε dt uPrev).continuousOn
  have huStar_strict : ∀ p : GridIdx N, |uStar p| < 1 := by
    by_contra hnot
    push Not at hnot
    obtain ⟨p₀, hp₀⟩ := hnot
    have hp₀_eq : uStar p₀ = 1 ∨ uStar p₀ = -1 := by
      have hb := huStar_mem.2 p₀
      rcases le_abs.mp hp₀ with h1 | h2 <;> [left; right] <;> linarith
    have hbar := mul_log_boundary_barrier hc.1 hc.2
    let wStar : MeanZeroGrid N :=
      ⟨uStar - uPrev, (mem_meanZeroGrid_iff _).mpr ((inAdmissibleSet_iff _ _).mp huStar_mem.1)⟩
    let wConst : MeanZeroGrid N :=
      ⟨uConst - uPrev, (mem_meanZeroGrid_iff _).mpr ((inAdmissibleSet_iff _ _).mp huConst_mem.1)⟩
    have hwStar : toMeanZero (uStar - uPrev) = wStar :=
      Subtype.ext (toMeanZero_val_of_mean_zero ((inAdmissibleSet_iff _ _).mp huStar_mem.1))
    have hwConst : toMeanZero (uConst - uPrev) = wConst :=
      Subtype.ext (toMeanZero_val_of_mean_zero ((inAdmissibleSet_iff _ _).mp huConst_mem.1))
    have hmul_log_anti : ∀ {y₁ y₂ : ℝ}, 0 < y₁ → y₁ ≤ y₂ → y₂ ≤ Real.exp (-1) →
        y₂ * Real.log y₂ ≤ y₁ * Real.log y₁ := by
      intro y₁ y₂ hy₁ hy12 hy2
      have hy₂ : 0 < y₂ := lt_of_lt_of_le hy₁ hy12
      have hconv := floryHugginsPotential_sub_ge (x := y₁ - 1) (y := y₂ - 1)
        (by linarith) (by linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)])
        (by linarith) (by linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)])
      have hlog : Real.log y₂ ≤ -1 := by
        calc Real.log y₂ ≤ Real.log (Real.exp (-1)) := Real.log_le_log hy₂ hy2
          _ = -1 := Real.log_exp (-1)
      have hconv' : (Real.log y₂ + 1) * (y₁ - y₂) ≤ y₁ * Real.log y₁ - y₂ * Real.log y₂ := by
        have hpos : 0 < y₂ / y₁ := div_pos hy₂ hy₁
        have hl := Real.log_le_sub_one_of_pos hpos
        rw [Real.log_div (ne_of_gt hy₂) (ne_of_gt hy₁)] at hl
        have hm : y₁ * (Real.log y₂ - Real.log y₁) ≤ y₁ * (y₂ / y₁ - 1) :=
          mul_le_mul_of_nonneg_left hl (le_of_lt hy₁)
        have h1 : y₁ * (y₂ / y₁ - 1) = y₂ - y₁ := by
          field_simp [ne_of_gt hy₁]
        nlinarith
      have hnonneg : 0 ≤ (Real.log y₂ + 1) * (y₁ - y₂) :=
        mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      linarith
    let Bq : ℝ := |hMinusOneInner wStar (wConst - wStar)| +
      (1 / 2 : ℝ) * hMinusOneInner (wConst - wStar) (wConst - wStar) +
      ε ^ 2 * dt * |edgeInner (discreteGrad uStar) (discreteGrad (uConst - uStar))| +
      (ε ^ 2 * dt / 2) * (gradNorm (uConst - uStar)) ^ 2 +
      |cellInner (fun p ↦ θ₀ * dt * uPrev p) (uConst - uStar)|
    have hB_pot : ∀ p : GridIdx N, ∃ Mp : ℝ, ∀ t : ℝ, 0 < t → t ≤ Real.exp (-1) / 2 →
        floryHugginsPotential ((1 - t) * uStar p + t * c) - floryHugginsPotential (uStar p) ≤
          t * (Mp + (if p = p₀ then (1 - |c|) * Real.log (t * (1 - |c|)) else 0)) := by
      intro p
      have hexp_lt1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      by_cases hp_eq : p = p₀
      · subst hp_eq
        rcases hp₀_eq with hp1 | hpm1
        · refine ⟨0, fun t ht0 ht1 ↦ ?_⟩
          rw [hp1]
          simp only [↓reduceIte, zero_add]
          have h1 := (hbar t ht0 (by linarith)).1
          have hdc : 1 - |c| ≤ 1 - c := by linarith [le_abs_self c]
          have hdc_pos : 0 < 1 - |c| := sub_pos.mpr hmean
          have hanti := hmul_log_anti
            (mul_pos ht0 hdc_pos) (mul_le_mul_of_nonneg_left hdc (le_of_lt ht0)) (by nlinarith)
          have hdist : t * ((1 - c) * Real.log (t * (1 - c))) =
              (t * (1 - c)) * Real.log (t * (1 - c)) := by ring
          have hdist2 : t * ((1 - |c|) * Real.log (t * (1 - |c|))) =
              (t * (1 - |c|)) * Real.log (t * (1 - |c|)) := by ring
          linarith
        · refine ⟨0, fun t ht0 ht1 ↦ ?_⟩
          rw [hpm1]
          simp only [↓reduceIte, zero_add]
          have h1 := (hbar t ht0 (by linarith)).2
          have hdc : 1 - |c| ≤ 1 + c := by linarith [neg_le_abs c]
          have hdc_pos : 0 < 1 - |c| := sub_pos.mpr hmean
          have hanti := hmul_log_anti
            (mul_pos ht0 hdc_pos) (mul_le_mul_of_nonneg_left hdc (le_of_lt ht0)) (by nlinarith)
          have hdist : t * ((1 + c) * Real.log (t * (1 + c))) =
              (t * (1 + c)) * Real.log (t * (1 + c)) := by ring
          have hdist2 : t * ((1 - |c|) * Real.log (t * (1 - |c|))) =
              (t * (1 - |c|)) * Real.log (t * (1 - |c|)) := by ring
          linarith
      · simp only [hp_eq, ↓reduceIte, add_zero]
        by_cases hup1 : uStar p = 1
        · refine ⟨0, fun t ht0 ht1 ↦ ?_⟩
          rw [hup1]
          have h1 := (hbar t ht0 (by linarith)).1
          have hlog_neg : Real.log (t * (1 - c)) ≤ 0 :=
            Real.log_nonpos (le_of_lt (mul_pos ht0 (sub_pos.mpr hc.2))) (by nlinarith)
          have hnonpos : t * ((1 - c) * Real.log (t * (1 - c))) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht0)
              (mul_nonpos_of_nonneg_of_nonpos (by linarith) hlog_neg)
          linarith [show (t * 0 : ℝ) = 0 by ring]
        · by_cases hupm1 : uStar p = -1
          · refine ⟨0, fun t ht0 ht1 ↦ ?_⟩
            rw [hupm1]
            have h1 := (hbar t ht0 (by linarith)).2
            have hlog_neg : Real.log (t * (1 + c)) ≤ 0 :=
              Real.log_nonpos (le_of_lt (mul_pos ht0 (by linarith : 0 < 1 + c))) (by nlinarith)
            have hnonpos : t * ((1 + c) * Real.log (t * (1 + c))) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht0)
                (mul_nonpos_of_nonneg_of_nonpos (by linarith) hlog_neg)
            linarith [show (t * 0 : ℝ) = 0 by ring]
          · have hlt1 : -1 < uStar p ∧ uStar p < 1 :=
              ⟨lt_of_le_of_ne (huStar_mem.2 p).1 (Ne.symm hupm1),
               lt_of_le_of_ne (huStar_mem.2 p).2 hup1⟩
            let lo := min (uStar p) c
            let hi := max (uStar p) c
            have hlo : -1 < lo := lt_min hlt1.1 hc.1
            have hhi : hi < 1 := max_lt hlt1.2 hc.2
            refine ⟨(|Real.log (1 + lo)| + |Real.log (1 + hi)| +
              |Real.log (1 - lo)| + |Real.log (1 - hi)|) * 2, fun t ht0 _ ↦ ?_⟩
            have hmem_lo : lo ≤ (1 - t) * uStar p + t * c := by
              nlinarith [min_le_left (uStar p) c, min_le_right (uStar p) c]
            have hmem_hi : (1 - t) * uStar p + t * c ≤ hi := by
              nlinarith [le_max_left (uStar p) c, le_max_right (uStar p) c]
            have hconv := floryHugginsPotential_sub_ge (le_of_lt hlt1.1) (le_of_lt hlt1.2)
              (lt_of_lt_of_le hlo hmem_lo) (lt_of_le_of_lt hmem_hi hhi)
            have hderiv_bnd : |floryHugginsDeriv ((1 - t) * uStar p + t * c)| ≤
                |Real.log (1 + lo)| + |Real.log (1 + hi)| +
                |Real.log (1 - lo)| + |Real.log (1 - hi)| := by
              rw [floryHugginsDeriv_def]
              have h1 : Real.log (1 + lo) ≤ Real.log (1 + ((1 - t) * uStar p + t * c)) :=
                Real.log_le_log (by linarith) (by linarith)
              have h2 : Real.log (1 + ((1 - t) * uStar p + t * c)) ≤ Real.log (1 + hi) :=
                Real.log_le_log (by linarith) (by linarith)
              have h3 : Real.log (1 - hi) ≤ Real.log (1 - ((1 - t) * uStar p + t * c)) :=
                Real.log_le_log (by linarith) (by linarith)
              have h4 : Real.log (1 - ((1 - t) * uStar p + t * c)) ≤ Real.log (1 - lo) :=
                Real.log_le_log (by linarith) (by linarith)
              rw [abs_le]
              constructor <;>
                linarith [neg_abs_le (Real.log (1 + lo)), le_abs_self (Real.log (1 + hi)),
                  neg_abs_le (Real.log (1 - hi)), le_abs_self (Real.log (1 - lo)),
                  abs_nonneg (Real.log (1 + lo)), abs_nonneg (Real.log (1 + hi)),
                  abs_nonneg (Real.log (1 - lo)), abs_nonneg (Real.log (1 - hi))]
            have hcu : |c - uStar p| ≤ 2 := by
              rw [abs_le]
              constructor <;> linarith
            have habs_prod :
                |floryHugginsDeriv ((1 - t) * uStar p + t * c) * (c - uStar p)| ≤
                  (|Real.log (1 + lo)| + |Real.log (1 + hi)| +
                    |Real.log (1 - lo)| + |Real.log (1 - hi)|) * 2 := by
              rw [abs_mul]
              exact mul_le_mul hderiv_bnd hcu (abs_nonneg _) (by positivity)
            have h1 : floryHugginsDeriv ((1 - t) * uStar p + t * c) *
                (((1 - t) * uStar p + t * c) - uStar p) ≤
                t * ((|Real.log (1 + lo)| + |Real.log (1 + hi)| +
                  |Real.log (1 - lo)| + |Real.log (1 - hi)|) * 2) := by
              have hle_abs := le_abs_self
                (floryHugginsDeriv ((1 - t) * uStar p + t * c) * (c - uStar p))
              have heq_sub : floryHugginsDeriv ((1 - t) * uStar p + t * c) *
                  (((1 - t) * uStar p + t * c) - uStar p) =
                  t * (floryHugginsDeriv ((1 - t) * uStar p + t * c) * (c - uStar p)) := by
                ring
              rw [heq_sub]
              exact mul_le_mul_of_nonneg_left (le_trans hle_abs habs_prod) (le_of_lt ht0)
            have hconv' : floryHugginsPotential ((1 - t) * uStar p + t * c) -
                floryHugginsPotential (uStar p) ≤
                floryHugginsDeriv ((1 - t) * uStar p + t * c) *
                  (((1 - t) * uStar p + t * c) - uStar p) := by
              have heq : floryHugginsDeriv ((1 - t) * uStar p + t * c) *
                  (((1 - t) * uStar p + t * c) - uStar p) =
                  -(floryHugginsDeriv ((1 - t) * uStar p + t * c) *
                    (uStar p - ((1 - t) * uStar p + t * c))) := by ring
              linarith
            linarith
    choose M hM using hB_pot
    let δ := 1 - |c|
    have hδ : 0 < δ := sub_pos.mpr hmean
    let α := dt * (meshSize N) ^ 2 * δ
    have hα : 0 < α := mul_pos (mul_pos hdt (sq_pos_of_pos (meshSize_pos N))) hδ
    let Btot := Bq + dt * (meshSize N) ^ 2 * ∑ p : GridIdx N, M p
    let t₀ := min (Real.exp (-1) / 2) (δ⁻¹ * Real.exp (-((|Btot| + 1) / α)))
    have ht₀_pos : 0 < t₀ :=
      lt_min (by positivity) (mul_pos (inv_pos.mpr hδ) (Real.exp_pos _))
    have ht₀_le : t₀ ≤ Real.exp (-1) / 2 := min_le_left _ _
    have ht₀_half : t₀ ≤ 1 / 2 := by
      have : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      linarith
    let ut : GridFun N := fun p ↦ (1 - t₀) * uStar p + t₀ * c
    have hut_mem : ut ∈ box := by
      refine ⟨?_, fun p ↦ ?_⟩
      · rw [inAdmissibleSet_iff]
        have heq : ut - uPrev = (1 - t₀) • (uStar - uPrev) + t₀ • (uConst - uPrev) := by
          ext p
          simp only [ut, uConst, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
        rw [heq, gridMean_add, gridMean_smul, gridMean_smul,
          (inAdmissibleSet_iff _ _).mp huStar_mem.1,
          (inAdmissibleSet_iff _ _).mp huConst_mem.1]
        ring
      · constructor <;>
          nlinarith [(huStar_mem.2 p).1, (huStar_mem.2 p).2, hc.1, hc.2]
    have hmin_le : psdEnergy θ₀ ε dt uPrev uStar ≤ psdEnergy θ₀ ε dt uPrev ut :=
      huStar_min hut_mem
    have hquad_bound :
        ((1 / 2 : ℝ) * hMinusOneSq (ut - uPrev) + (ε ^ 2 * dt / 2) * (gradNorm ut) ^ 2 -
          cellInner (fun p ↦ θ₀ * dt * uPrev p) ut) -
        ((1 / 2 : ℝ) * hMinusOneSq (uStar - uPrev) + (ε ^ 2 * dt / 2) * (gradNorm uStar) ^ 2 -
          cellInner (fun p ↦ θ₀ * dt * uPrev p) uStar) ≤ t₀ * Bq := by
      have hw_ut : toMeanZero (ut - uPrev) = wStar + t₀ • (wConst - wStar) := by
        ext p
        have hmean0 : gridMean (ut - uPrev) = 0 := (inAdmissibleSet_iff _ _).mp hut_mem.1
        simp only [toMeanZero_apply, hmean0, sub_zero, Submodule.coe_add,
          Submodule.coe_smul_of_tower, Submodule.coe_sub, Pi.add_apply, Pi.smul_apply,
          Pi.sub_apply, smul_eq_mul, wStar, wConst, ut, uConst]
        ring
      have hh1 : hMinusOneSq (ut - uPrev) - hMinusOneSq (uStar - uPrev) =
          2 * t₀ * hMinusOneInner wStar (wConst - wStar) +
          t₀ ^ 2 * hMinusOneInner (wConst - wStar) (wConst - wStar) := by
        rw [hMinusOneSq_def, hMinusOneSq_def, hwStar, hw_ut]
        simp only [hMinusOneInner_add_left, hMinusOneInner_add_right,
          hMinusOneInner_smul_left, hMinusOneInner_smul_right]
        rw [hMinusOneInner_comm (wConst - wStar) wStar]
        ring
      have hg1 : (gradNorm ut) ^ 2 - (gradNorm uStar) ^ 2 =
          2 * t₀ * edgeInner (discreteGrad uStar) (discreteGrad (uConst - uStar)) +
          t₀ ^ 2 * (gradNorm (uConst - uStar)) ^ 2 := by
        rw [sq_gradNorm, sq_gradNorm, sq_gradNorm]
        have heq_u : ut = uStar + t₀ • (uConst - uStar) := by
          ext p
          simp only [ut, uConst, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
          ring
        rw [heq_u]
        simp only [edgeInner_grad_add_left, edgeInner_grad_add_right,
          edgeInner_grad_smul_left, edgeInner_grad_smul_right]
        rw [edgeInner_grad_comm (uConst - uStar) uStar]
        ring
      have hlin : cellInner (fun p ↦ θ₀ * dt * uPrev p) ut -
          cellInner (fun p ↦ θ₀ * dt * uPrev p) uStar =
          t₀ * cellInner (fun p ↦ θ₀ * dt * uPrev p) (uConst - uStar) := by
        have hut_eq : ut = uStar + t₀ • (uConst - uStar) := by
          ext p
          simp only [ut, uConst, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
          ring
        rw [hut_eq, cellInner_add_right, cellInner_smul_right]
        ring
      have ht_sq : t₀ ^ 2 ≤ t₀ := by nlinarith
      have hh1_nn : 0 ≤ hMinusOneInner (wConst - wStar) (wConst - wStar) :=
        hMinusOneInner_self_nonneg _
      have hg_nn : 0 ≤ (gradNorm (uConst - uStar)) ^ 2 := sq_nonneg _
      have he2dt : 0 ≤ ε ^ 2 * dt := mul_nonneg (sq_nonneg ε) (le_of_lt hdt)
      have hterm1' : t₀ * hMinusOneInner wStar (wConst - wStar) ≤
          t₀ * |hMinusOneInner wStar (wConst - wStar)| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (le_of_lt ht₀_pos)
      have hterm2 : t₀ ^ 2 * hMinusOneInner (wConst - wStar) (wConst - wStar) ≤
          t₀ * hMinusOneInner (wConst - wStar) (wConst - wStar) :=
        mul_le_mul_of_nonneg_right ht_sq hh1_nn
      have hterm3' : t₀ * (ε ^ 2 * dt *
          edgeInner (discreteGrad uStar) (discreteGrad (uConst - uStar))) ≤
          t₀ * (ε ^ 2 * dt * |edgeInner (discreteGrad uStar) (discreteGrad (uConst - uStar))|) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (le_abs_self _) he2dt) (le_of_lt ht₀_pos)
      have hterm4 : (ε ^ 2 * dt / 2) * (t₀ ^ 2 * (gradNorm (uConst - uStar)) ^ 2) ≤
          t₀ * ((ε ^ 2 * dt / 2) * (gradNorm (uConst - uStar)) ^ 2) := by
        have h := mul_le_mul_of_nonneg_right ht_sq hg_nn
        have h2 := mul_le_mul_of_nonneg_left h (show 0 ≤ ε ^ 2 * dt / 2 by linarith)
        linarith
      have hterm5' : t₀ * (-(cellInner (fun p ↦ θ₀ * dt * uPrev p) (uConst - uStar))) ≤
          t₀ * |cellInner (fun p ↦ θ₀ * dt * uPrev p) (uConst - uStar)| :=
        mul_le_mul_of_nonneg_left (neg_le_abs _) (le_of_lt ht₀_pos)
      have hhalf_h : (1 / 2 : ℝ) * hMinusOneSq (ut - uPrev) -
          (1 / 2 : ℝ) * hMinusOneSq (uStar - uPrev) =
          t₀ * hMinusOneInner wStar (wConst - wStar) +
          (1 / 2 : ℝ) * (t₀ ^ 2 * hMinusOneInner (wConst - wStar) (wConst - wStar)) := by
        linear_combination (1 / 2 : ℝ) * hh1
      have hhalf_g : (ε ^ 2 * dt / 2) * (gradNorm ut) ^ 2 -
          (ε ^ 2 * dt / 2) * (gradNorm uStar) ^ 2 =
          t₀ * (ε ^ 2 * dt * edgeInner (discreteGrad uStar) (discreteGrad (uConst - uStar))) +
          (ε ^ 2 * dt / 2) * (t₀ ^ 2 * (gradNorm (uConst - uStar)) ^ 2) := by
        linear_combination (ε ^ 2 * dt / 2) * hg1
      dsimp [Bq]
      linarith
    have hpot_bound :
        dt * cellInner (fun p ↦ floryHugginsPotential (ut p)) (fun _ ↦ 1) -
        dt * cellInner (fun p ↦ floryHugginsPotential (uStar p)) (fun _ ↦ 1) ≤
          t₀ * (dt * (meshSize N) ^ 2 * ∑ p : GridIdx N, M p) +
          t₀ * α * Real.log (t₀ * δ) := by
      have hsum :
          ∑ p : GridIdx N, (floryHugginsPotential (ut p) - floryHugginsPotential (uStar p)) ≤
            t₀ * (∑ p : GridIdx N, M p) + t₀ * δ * Real.log (t₀ * δ) := by
        calc ∑ p : GridIdx N, (floryHugginsPotential (ut p) - floryHugginsPotential (uStar p))
            ≤ ∑ p : GridIdx N, t₀ *
                (M p + (if p = p₀ then δ * Real.log (t₀ * δ) else 0)) :=
              Finset.sum_le_sum fun p _ ↦ hM p t₀ ht₀_pos ht₀_le
          _ = t₀ * ∑ p : GridIdx N, (M p + (if p = p₀ then δ * Real.log (t₀ * δ) else 0)) := by
              rw [Finset.mul_sum]
          _ = t₀ * (∑ p : GridIdx N, M p) + t₀ * δ * Real.log (t₀ * δ) := by
              rw [Finset.sum_add_distrib]
              simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
              ring
      rw [cellInner_def, cellInner_def]
      have h1 : dt * ((meshSize N) ^ 2 * ∑ p : GridIdx N,
          (floryHugginsPotential (ut p) * 1 - floryHugginsPotential (uStar p) * 1)) =
          (dt * (meshSize N) ^ 2) * ∑ p : GridIdx N,
            (floryHugginsPotential (ut p) - floryHugginsPotential (uStar p)) := by
        simp only [mul_one]; ring
      have h2 : dt * ((meshSize N) ^ 2 * ∑ p : GridIdx N, floryHugginsPotential (ut p) * 1) -
          dt * ((meshSize N) ^ 2 * ∑ p : GridIdx N, floryHugginsPotential (uStar p) * 1) =
          dt * ((meshSize N) ^ 2 * ∑ p : GridIdx N,
            (floryHugginsPotential (ut p) * 1 - floryHugginsPotential (uStar p) * 1)) := by
        rw [Finset.sum_sub_distrib]; ring
      rw [h2, h1]
      have hdt_h2 : 0 ≤ dt * (meshSize N) ^ 2 := mul_nonneg (le_of_lt hdt) (sq_nonneg _)
      have hmul := mul_le_mul_of_nonneg_left hsum hdt_h2
      dsimp [α]
      linarith
    have hlog_le : Real.log (t₀ * δ) ≤ -((|Btot| + 1) / α) := by
      have ht₀_exp : t₀ * δ ≤ Real.exp (-((|Btot| + 1) / α)) := by
        have h1 : t₀ ≤ δ⁻¹ * Real.exp (-((|Btot| + 1) / α)) := min_le_right _ _
        calc t₀ * δ ≤ (δ⁻¹ * Real.exp (-((|Btot| + 1) / α))) * δ :=
              mul_le_mul_of_nonneg_right h1 (le_of_lt hδ)
          _ = Real.exp (-((|Btot| + 1) / α)) := by
              rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hδ), one_mul]
      calc Real.log (t₀ * δ) ≤ Real.log (Real.exp (-((|Btot| + 1) / α))) :=
            Real.log_le_log (mul_pos ht₀_pos hδ) ht₀_exp
        _ = -((|Btot| + 1) / α) := Real.log_exp _
    have hcontra : psdEnergy θ₀ ε dt uPrev ut < psdEnergy θ₀ ε dt uPrev uStar := by
      have h1 : t₀ * α * Real.log (t₀ * δ) ≤ -(t₀ * (|Btot| + 1)) := by
        have hmul := mul_le_mul_of_nonneg_left hlog_le (mul_nonneg (le_of_lt ht₀_pos) (le_of_lt hα))
        have hcancel : t₀ * α * -((|Btot| + 1) / α) = -(t₀ * (|Btot| + 1)) := by
          field_simp [ne_of_gt hα]
        linarith
      rw [psdEnergy_def, psdEnergy_def]
      have hB_le : Btot ≤ |Btot| := le_abs_self Btot
      dsimp [Btot] at hB_le
      nlinarith
    linarith
  have huStar_linf : linfNorm uStar < 1 :=
    (linfNorm_lt_iff uStar).mpr huStar_strict
  have huStar_var : ∀ v : MeanZeroGrid N, psdFirstVar θ₀ ε dt uPrev uStar v.1 = 0 := by
    intro v
    let vmax := linfNorm v.1 + 1
    have hvmax : 0 < vmax := by
      linarith [le_trans (abs_nonneg (v.1 (0, 0))) (abs_apply_le_linfNorm v.1 (0, 0))]
    let s₀ := (1 - linfNorm uStar) / (2 * vmax)
    have hs₀ : 0 < s₀ := div_pos (sub_pos.mpr huStar_linf) (by positivity)
    have hstrict_s : ∀ s : ℝ, |s| ≤ s₀ → ∀ p : GridIdx N, |uStar p + s * v.1 p| < 1 := by
      intro s hs p
      have hp1 := abs_apply_le_linfNorm uStar p
      have hp2 := abs_apply_le_linfNorm v.1 p
      have hmul : |s| * |v.1 p| ≤ (1 - linfNorm uStar) / 2 := by
        calc |s| * |v.1 p| ≤ s₀ * vmax :=
              mul_le_mul hs (by linarith) (abs_nonneg _) (le_of_lt hs₀)
          _ = (1 - linfNorm uStar) / 2 := by
              dsimp [s₀]
              field_simp [ne_of_gt hvmax]
      calc |uStar p + s * v.1 p| ≤ |uStar p| + |s * v.1 p| := abs_add_le _ _
        _ = |uStar p| + |s| * |v.1 p| := by rw [abs_mul]
        _ ≤ linfNorm uStar + (1 - linfNorm uStar) / 2 := add_le_add hp1 hmul
        _ < 1 := by linarith
    have hadm_s : ∀ s : ℝ, inAdmissibleSet uPrev (uStar + s • v.1) := by
      intro s
      rw [inAdmissibleSet_iff]
      have heq : (uStar + s • v.1) - uPrev = (uStar - uPrev) + s • v.1 := by
        ext p; simp; ring
      rw [heq, gridMean_add, gridMean_smul, (inAdmissibleSet_iff _ _).mp huStar_mem.1,
        (mem_meanZeroGrid_iff v.1).mp v.2, mul_zero, add_zero]
    have hmem_s : ∀ s : ℝ, |s| ≤ s₀ → (uStar + s • v.1) ∈ box := by
      intro s hs
      exact ⟨hadm_s s, fun p ↦ abs_le.mp (le_of_lt (hstrict_s s hs p))⟩
    have hfirst_s : ∀ s : ℝ, |s| ≤ s₀ →
        (-s) * psdFirstVar θ₀ ε dt uPrev (uStar + s • v.1) v.1 ≤ 0 := by
      intro s hs
      have hsub := psdEnergy_sub_ge_firstVar (θ₀ := θ₀) (ε := ε) (le_of_lt hdt)
        huStar_mem.1 (hadm_s s) (fun p ↦ abs_le.mpr (huStar_mem.2 p)) (hstrict_s s hs)
      have hmin : psdEnergy θ₀ ε dt uPrev uStar ≤ psdEnergy θ₀ ε dt uPrev (uStar + s • v.1) :=
        huStar_min (hmem_s s hs)
      have hlin : psdFirstVar θ₀ ε dt uPrev (uStar + s • v.1) (uStar - (uStar + s • v.1)) =
          (-s) * psdFirstVar θ₀ ε dt uPrev (uStar + s • v.1) v.1 := by
        have hdiff : uStar - (uStar + s • v.1) = (-s) • v.1 := by ext p; simp
        rw [hdiff, psdFirstVar_def, psdFirstVar_def, cellInner_smul_right, cellInner_smul_right,
          cellInner_smul_right, edgeInner_grad_smul_right]
        ring
      linarith
    let g : ℝ → ℝ := fun s ↦ psdFirstVar θ₀ ε dt uPrev (uStar + s • v.1) v.1
    have hg_cont : ContinuousAt g 0 := by
      have hw0 : toMeanZero ((uStar + (0 : ℝ) • v.1) - uPrev) = toMeanZero (uStar - uPrev) := by
        simp
      have hw_s : ∀ s : ℝ, toMeanZero ((uStar + s • v.1) - uPrev) =
          toMeanZero (uStar - uPrev) + s • v := by
        intro s
        ext p
        have hmean0 : gridMean (v.1) = 0 := (mem_meanZeroGrid_iff v.1).mp v.2
        have hsub : (uStar + s • v.1) - uPrev = (uStar - uPrev) + s • v.1 := by
          ext q; simp; ring
        simp only [toMeanZero_apply, hsub, gridMean_add, gridMean_smul, hmean0, mul_zero,
          add_zero, Submodule.coe_add, Submodule.coe_smul_of_tower, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul]
        ring
      have h1_lin : (fun s : ℝ ↦
          cellInner (weightedInvElliptic (unitEdgeCoeff N)
            (toMeanZero ((uStar + s • v.1) - uPrev))).1 v.1) =
          fun s : ℝ ↦
            cellInner (weightedInvElliptic (unitEdgeCoeff N) (toMeanZero (uStar - uPrev))).1 v.1 +
              s * cellInner (weightedInvElliptic (unitEdgeCoeff N) v).1 v.1 := by
        ext s
        rw [hw_s s, map_add, map_smul, Submodule.coe_add, Submodule.coe_smul_of_tower,
          cellInner_add_left, cellInner_smul_left]
      have h1 : ContinuousAt (fun s : ℝ ↦
          cellInner (weightedInvElliptic (unitEdgeCoeff N)
            (toMeanZero ((uStar + s • v.1) - uPrev))).1 v.1) 0 := by
        rw [h1_lin]
        exact (continuous_const.add (continuous_id.mul continuous_const)).continuousAt
      have h2 : ContinuousAt (fun s : ℝ ↦
          dt * cellInner (fun p ↦ floryHugginsDeriv ((uStar + s • v.1) p)) v.1) 0 := by
        have hsum : ContinuousAt (fun s : ℝ ↦
            cellInner (fun p ↦ floryHugginsDeriv ((uStar + s • v.1) p)) v.1) 0 := by
          simp only [cellInner_def]
          refine ContinuousAt.mul continuousAt_const ?_
          have hterm : ∀ p : GridIdx N,
              ContinuousAt (fun s : ℝ ↦ floryHugginsDeriv ((uStar + s • v.1) p) * v.1 p) 0 := by
            intro p
            refine ContinuousAt.mul ?_ continuousAt_const
            have hp := abs_lt.mp (huStar_strict p)
            have hlat : ContinuousAt floryHugginsDeriv (uStar p) := by
              rw [show floryHugginsDeriv = fun x ↦ Real.log (1 + x) - Real.log (1 - x) from
                funext floryHugginsDeriv_def]
              exact ((Real.continuousAt_log (by simp; linarith)).comp
                (continuousAt_const.add continuousAt_id)).sub
                ((Real.continuousAt_log (by simp; linarith)).comp
                  (continuousAt_const.sub continuousAt_id))
            have harg : ContinuousAt (fun s : ℝ ↦ (uStar + s • v.1) p) 0 := by
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              exact continuousAt_const.add (continuousAt_id.mul continuousAt_const)
            have hlat0 : ContinuousAt floryHugginsDeriv ((uStar + (0 : ℝ) • v.1) p) := by
              rwa [show (uStar + (0 : ℝ) • v.1) p = uStar p by simp]
            exact hlat0.comp (f := fun s : ℝ ↦ (uStar + s • v.1) p) harg
          induction (Finset.univ : Finset (GridIdx N)) using Finset.induction_on with
          | empty => simp [continuousAt_const]
          | @insert a s ha ih =>
            simp only [Finset.sum_insert ha]
            exact (hterm a).add ih
        exact continuousAt_const.mul hsum
      have h3_lin : (fun s : ℝ ↦
          ε ^ 2 * dt * edgeInner (discreteGrad (uStar + s • v.1)) (discreteGrad v.1)) =
          fun s : ℝ ↦
            ε ^ 2 * dt * (edgeInner (discreteGrad uStar) (discreteGrad v.1) +
              s * edgeInner (discreteGrad v.1) (discreteGrad v.1)) := by
        ext s
        rw [edgeInner_grad_add_left, edgeInner_grad_smul_left]
      have h3 : ContinuousAt (fun s : ℝ ↦
          ε ^ 2 * dt * edgeInner (discreteGrad (uStar + s • v.1)) (discreteGrad v.1)) 0 := by
        rw [h3_lin]
        exact (continuous_const.mul
          (continuous_const.add (continuous_id.mul continuous_const))).continuousAt
      have h4 : ContinuousAt (fun _ : ℝ ↦ cellInner (fun p ↦ θ₀ * dt * uPrev p) v.1) 0 :=
        continuousAt_const
      have hgeq : g = fun s ↦
          cellInner (weightedInvElliptic (unitEdgeCoeff N)
            (toMeanZero ((uStar + s • v.1) - uPrev))).1 v.1 +
          dt * cellInner (fun p ↦ floryHugginsDeriv ((uStar + s • v.1) p)) v.1 +
          ε ^ 2 * dt * edgeInner (discreteGrad (uStar + s • v.1)) (discreteGrad v.1) -
          cellInner (fun p ↦ θ₀ * dt * uPrev p) v.1 := by
        ext s; exact psdFirstVar_def θ₀ ε dt uPrev (uStar + s • v.1) v.1
      rw [hgeq]
      exact ((h1.add h2).add h3).sub h4
    have hg0_eq : g 0 = psdFirstVar θ₀ ε dt uPrev uStar v.1 := by
      simp [g]
    have hge0 : 0 ≤ g 0 := by
      have hev : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 ≤ g s := by
        filter_upwards [Ioo_mem_nhdsGT hs₀] with s hs
        have habs : |s| ≤ s₀ := by rw [abs_of_pos hs.1]; exact le_of_lt hs.2
        have hfs := hfirst_s s habs
        nlinarith [hs.1]
      exact ge_of_tendsto (hg_cont.tendsto.mono_left nhdsWithin_le_nhds) hev
    have hle0 : g 0 ≤ 0 := by
      have hev : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Iio 0), g s ≤ 0 := by
        filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr hs₀)] with s hs
        have habs : |s| ≤ s₀ := by rw [abs_of_neg hs.2]; linarith [hs.1]
        have hfs := hfirst_s s habs
        nlinarith [hs.2]
      exact le_of_tendsto (hg_cont.tendsto.mono_left nhdsWithin_le_nhds) hev
    linarith [hg0_eq]
  have huStar_step : IsConvexSplittingStep θ₀ ε dt uPrev uStar :=
    (isConvexSplittingStep_iff_psdFirstVar_zero (ne_of_gt hdt)).mpr ⟨huStar_mem.1, huStar_var⟩
  refine ⟨uStar, ⟨huStar_step, huStar_linf⟩, fun u₂ ⟨hu₂_step, hu₂_linf⟩ ↦ ?_⟩
  obtain ⟨hu₂_adm, hu₂_var⟩ :=
    (isConvexSplittingStep_iff_psdFirstVar_zero (ne_of_gt hdt)).mp hu₂_step
  have hu₂_strict : ∀ p, |u₂ p| < 1 := (linfNorm_lt_iff u₂).mp hu₂_linf
  let d : MeanZeroGrid N := ⟨u₂ - uStar, by
    rw [mem_meanZeroGrid_iff]
    have heq : u₂ - uStar = (u₂ - uPrev) - (uStar - uPrev) := by ext p; simp
    rw [heq, gridMean_sub, (inAdmissibleSet_iff _ _).mp hu₂_adm,
      (inAdmissibleSet_iff _ _).mp huStar_mem.1, sub_self]⟩
  have hdiff_var : psdFirstVar θ₀ ε dt uPrev u₂ d.1 - psdFirstVar θ₀ ε dt uPrev uStar d.1 = 0 := by
    rw [hu₂_var d, huStar_var d, sub_self]
  have hdiff_expand : psdFirstVar θ₀ ε dt uPrev u₂ d.1 - psdFirstVar θ₀ ε dt uPrev uStar d.1 =
      hMinusOneInner d d +
      dt * cellInner (fun p ↦ floryHugginsDeriv (u₂ p) - floryHugginsDeriv (uStar p)) d.1 +
      ε ^ 2 * dt * (gradNorm d.1) ^ 2 := by
    have hw_sub : toMeanZero (u₂ - uPrev) - toMeanZero (uStar - uPrev) = d := by
      ext p
      have hmean2 : gridMean (u₂ - uPrev) = 0 := (inAdmissibleSet_iff _ _).mp hu₂_adm
      have hmean1 : gridMean (uStar - uPrev) = 0 := (inAdmissibleSet_iff _ _).mp huStar_mem.1
      simp only [toMeanZero_apply, hmean2, hmean1, sub_zero, Submodule.coe_sub,
        Pi.sub_apply, d]
      ring
    have hcell_sub :
        cellInner (weightedInvElliptic (unitEdgeCoeff N) (toMeanZero (u₂ - uPrev))).1 d.1 -
        cellInner (weightedInvElliptic (unitEdgeCoeff N) (toMeanZero (uStar - uPrev))).1 d.1 =
        cellInner ((weightedInvElliptic (unitEdgeCoeff N) (toMeanZero (u₂ - uPrev))).1 -
          (weightedInvElliptic (unitEdgeCoeff N) (toMeanZero (uStar - uPrev))).1) d.1 :=
      (cellInner_sub_left _ _ d.1).symm
    have hlog_sub : cellInner (fun p ↦ floryHugginsDeriv (u₂ p)) d.1 -
        cellInner (fun p ↦ floryHugginsDeriv (uStar p)) d.1 =
        cellInner (fun p ↦ floryHugginsDeriv (u₂ p) - floryHugginsDeriv (uStar p)) d.1 := by
      rw [cellInner_def, cellInner_def, cellInner_def, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun p _ ↦ by ring
    have hgrad_sub : edgeInner (discreteGrad u₂) (discreteGrad d.1) -
        edgeInner (discreteGrad uStar) (discreteGrad d.1) =
        edgeInner (discreteGrad d.1) (discreteGrad d.1) := by
      have hd_eq : d.1 = u₂ - uStar := rfl
      rw [hd_eq, ← edgeInner_grad_sub_left]
    have hinv_eq :
        cellInner ((weightedInvElliptic (unitEdgeCoeff N) (toMeanZero (u₂ - uPrev))).1 -
          (weightedInvElliptic (unitEdgeCoeff N) (toMeanZero (uStar - uPrev))).1) d.1 =
        hMinusOneInner d d := by
      rw [← Submodule.coe_sub, ← map_sub, hw_sub, hMinusOneInner_eq_cellInner, cellInner_comm]
    rw [psdFirstVar_def, psdFirstVar_def, sq_gradNorm]
    linear_combination hcell_sub + hinv_eq + dt * hlog_sub + (ε ^ 2 * dt) * hgrad_sub
  have h1_nn : 0 ≤ hMinusOneInner d d := hMinusOneInner_self_nonneg d
  have h2_nn : 0 ≤
      dt * cellInner (fun p ↦ floryHugginsDeriv (u₂ p) - floryHugginsDeriv (uStar p)) d.1 := by
    refine mul_nonneg (le_of_lt hdt) ?_
    rw [cellInner_def]
    refine mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun p _ ↦ ?_)
    have hp1 := abs_lt.mp (hu₂_strict p)
    have hp2 := abs_lt.mp (huStar_strict p)
    dsimp [d]
    exact floryHugginsDeriv_sub_mul_ge hp1.1 hp1.2 hp2.1 hp2.2
  have h3_nn : 0 ≤ ε ^ 2 * dt * (gradNorm d.1) ^ 2 :=
    mul_nonneg (mul_nonneg (sq_nonneg ε) (le_of_lt hdt)) (sq_nonneg _)
  have hgrad0 : (gradNorm d.1) ^ 2 = 0 := by
    have hprod : ε ^ 2 * dt * (gradNorm d.1) ^ 2 = 0 := by linarith
    exact (mul_eq_zero.mp hprod).resolve_left (ne_of_gt (mul_pos (sq_pos_of_pos hε) hdt))
  have hd_zero : d = 0 := by
    have hd_l2 : (l2Norm d.1) ^ 2 = 0 := by
      have hint := l2Norm_le_sqrt_hMinusOne_mul_grad d
      have hg0 : gradNorm d.1 = 0 := sq_eq_zero_iff.mp hgrad0
      have hnn := l2Norm_nonneg d.1
      rw [hg0, Real.sqrt_zero, mul_zero] at hint
      nlinarith
    rw [sq_l2Norm, cellInner_def] at hd_l2
    have hsum0 := (mul_eq_zero.mp hd_l2).resolve_left (ne_of_gt (sq_pos_of_pos (meshSize_pos N)))
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun p _ ↦ mul_self_nonneg (d.1 p))] at hsum0
    ext p
    exact mul_self_eq_zero.mp (hsum0 p (Finset.mem_univ p))
  ext p
  have hp : u₂ p - uStar p = 0 := congr_fun (congr_arg Subtype.val hd_zero) p
  linarith

/-- Energy difference quantity $R_k$ defined in Equation (2.18). -/
def rkQuantity {N : ℕ} [NeZero N] (θ₀ ε : ℝ) (uPrev uNext : GridFun N) : ℝ :=
  (ε ^ 2 / 2) * ((gradNorm uPrev) ^ 2 - (gradNorm uNext) ^ 2) +
    cellInner (fun p ↦ floryHugginsPotential (uPrev p)) (fun _ ↦ 1) -
    cellInner (fun p ↦ floryHugginsPotential (uNext p)) (fun _ ↦ 1) -
    θ₀ * cellInner uPrev (uPrev - uNext)

lemma rkQuantity_def {N : ℕ} [NeZero N] (θ₀ ε : ℝ) (uPrev uNext : GridFun N) :
    rkQuantity θ₀ ε uPrev uNext =
      (ε ^ 2 / 2) * ((gradNorm uPrev) ^ 2 - (gradNorm uNext) ^ 2) +
        cellInner (fun p ↦ floryHugginsPotential (uPrev p)) (fun _ ↦ 1) -
        cellInner (fun p ↦ floryHugginsPotential (uNext p)) (fun _ ↦ 1) -
        θ₀ * cellInner uPrev (uPrev - uNext) := by
  unfold rkQuantity; rfl

/-- Equation (4.30): Exact bound on the initial PSD energy error
$e_0 = J_h(\phi^k) - J_h(\phi^{k+1}) =
-\frac{1}{2}\|\phi^{k+1}-\phi^k\|_{-1,h}^2 + \Delta t R_k \le \Delta t R_k$. -/
theorem psdEnergy_init_sub_sol_le {N : ℕ} [NeZero N] (θ₀ ε dt : ℝ) (uPrev uNext : GridFun N) :
    psdEnergy θ₀ ε dt uPrev uPrev - psdEnergy θ₀ ε dt uPrev uNext ≤
      dt * rkQuantity θ₀ ε uPrev uNext := by
  have hzero : hMinusOneSq (uPrev - uPrev) = 0 := by
    rw [hMinusOneSq_def]
    have h0 : toMeanZero (uPrev - uPrev) = 0 := by
      ext p
      simp [gridMean_def, cellInner_def]
    rw [h0, hMinusOneInner_eq_cellInner]
    simp [cellInner_def]
  have hnonneg : 0 ≤ hMinusOneSq (uNext - uPrev) := by
    rw [hMinusOneSq_def]
    exact hMinusOneInner_self_nonneg _
  have hlin : cellInner (fun p ↦ θ₀ * dt * uPrev p) uNext -
      cellInner (fun p ↦ θ₀ * dt * uPrev p) uPrev =
      -(dt * (θ₀ * cellInner uPrev (uPrev - uNext))) := by
    rw [cellInner_def, cellInner_def, cellInner_def, ← mul_sub, ← Finset.sum_sub_distrib]
    have hsum : ∑ p : GridIdx N,
        (θ₀ * dt * uPrev p * uNext p - θ₀ * dt * uPrev p * uPrev p) =
        -(dt * (θ₀ * ∑ p : GridIdx N, uPrev p * (uPrev - uNext) p)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp only [Pi.sub_apply]
      ring
    rw [hsum]
    ring
  rw [psdEnergy_def, psdEnergy_def, rkQuantity_def]
  linarith

end Papers.arxiv_2401_16316
