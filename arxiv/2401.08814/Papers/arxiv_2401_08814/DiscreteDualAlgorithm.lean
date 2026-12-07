module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uditnarayan Kouskiya, Amit Acharya,
   "Inviscid Burgers as a degenerate elliptic problem", arXiv:2401.08814,
   https://arxiv.org/abs/2401.08814v6. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08814.BurgersDual
public import Papers.arxiv_2401_08814.BurgersHJRecovery
public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Data.Matrix.Block

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Data.Finset.Fold
import Mathlib.Topology.Algebra.Polynomial

/-!
# Space-Time Stage Marching, 2-Point Gauss Quadrature, and Discrete FEM Jacobians

Formalizes the numerical algorithm and discrete FEM machinery from Sections 4.1–4.2 and 5.3 of
Kouskiya and Acharya (`arXiv:2401.08814v6`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`): stage time-marching and truncation, 2-point Gauss–Legendre
tensor quadrature with separable bicubic polynomial exactness, Gateaux Jacobians of the Burgers and
Burgers–HJ weak residuals, finite-element assembly, Jacobian symmetry and negative
semi-definiteness, active-DOF max-norm convergence, and Newton–Raphson step uniqueness.

## Source correspondence (`main.tex`, `arXiv:2401.08814v6`)

- `\label{sec:algorithm}`, ll. 441–576;
  `\label{sec:algo1}`, ll. 452–474,
  581–605; `\label{sec:algo2}`, ll. 617–655,
  1160.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_08814

open Set Filter MeasureTheory
open scoped Topology ContDiff Interval Matrix Polynomial

/-! ### Stage time-marching, truncation, nodal/Gauss timelines, and Gauss average -/

section StageTimeMarching

/-- Initial time $t_i^{(s)} = s (T_{\mathrm{stage}} - T_c)$ of stage $s$ (0-indexed). -/
def stageStartTime (TStage Tc : ℝ) (s : ℕ) : ℝ := (s : ℝ) * (TStage - Tc)
theorem stageStartTime_def (TStage Tc : ℝ) :
    stageStartTime TStage Tc = fun s : ℕ ↦ (s : ℝ) * (TStage - Tc) := (rfl)
@[simp, grind =] theorem stageStartTime_apply (TStage Tc : ℝ) (s : ℕ) :
    stageStartTime TStage Tc s = (s : ℝ) * (TStage - Tc) := (rfl)

/-- Final time $t_i^{(s)} + T_{\mathrm{stage}}$ of stage $s$ before truncation. -/
def stageEndTime (TStage Tc : ℝ) (s : ℕ) : ℝ := stageStartTime TStage Tc s + TStage
theorem stageEndTime_def (TStage Tc : ℝ) :
    stageEndTime TStage Tc = fun s : ℕ ↦ stageStartTime TStage Tc s + TStage := (rfl)
@[simp, grind =] theorem stageEndTime_apply (TStage Tc : ℝ) (s : ℕ) :
    stageEndTime TStage Tc s = stageStartTime TStage Tc s + TStage := (rfl)

/-- Cutoff time $t_f^{(s)} = t_i^{(s+1)}$ of stage $s$ after discarding duration $T_c$. -/
def stageCutoffTime (TStage Tc : ℝ) (s : ℕ) : ℝ := stageStartTime TStage Tc (s + 1)
theorem stageCutoffTime_def (TStage Tc : ℝ) :
    stageCutoffTime TStage Tc = fun s : ℕ ↦ stageStartTime TStage Tc (s + 1) := (rfl)
@[simp, grind =] theorem stageCutoffTime_apply (TStage Tc : ℝ) (s : ℕ) :
    stageCutoffTime TStage Tc s = stageStartTime TStage Tc (s + 1) := (rfl)

/-- Open stage domain $(0, L) \times (t_i^{(s)}, t_i^{(s)} + T_{\mathrm{stage}})$. -/
def stageDomain (L TStage Tc : ℝ) (s : ℕ) : Set (ℝ × ℝ) :=
  Set.Ioo 0 L ×ˢ Set.Ioo (stageStartTime TStage Tc s) (stageEndTime TStage Tc s)
theorem stageDomain_def (L TStage Tc : ℝ) (s : ℕ) : stageDomain L TStage Tc s =
    Set.Ioo 0 L ×ˢ Set.Ioo (stageStartTime TStage Tc s) (stageEndTime TStage Tc s) := (rfl)
@[simp, grind =] theorem mem_stageDomain {L TStage Tc : ℝ} {s : ℕ} {p : ℝ × ℝ} :
    p ∈ stageDomain L TStage Tc s ↔ (0 < p.1 ∧ p.1 < L) ∧
      (stageStartTime TStage Tc s < p.2 ∧ p.2 < stageEndTime TStage Tc s) := (Iff.rfl)

/-- Retained open space-time subdomain $(0, L) \times (t_i^{(s)}, t_f^{(s)})$ of stage $s$. -/
def stageRetainedDomain (L TStage Tc : ℝ) (s : ℕ) : Set (ℝ × ℝ) :=
  Set.Ioo 0 L ×ˢ Set.Ioo (stageStartTime TStage Tc s) (stageCutoffTime TStage Tc s)
theorem stageRetainedDomain_def (L TStage Tc : ℝ) (s : ℕ) : stageRetainedDomain L TStage Tc s =
    Set.Ioo 0 L ×ˢ Set.Ioo (stageStartTime TStage Tc s) (stageCutoffTime TStage Tc s) := (rfl)
@[simp, grind =] theorem mem_stageRetainedDomain {L TStage Tc : ℝ} {s : ℕ} {p : ℝ × ℝ} :
    p ∈ stageRetainedDomain L TStage Tc s ↔ (0 < p.1 ∧ p.1 < L) ∧
      (stageStartTime TStage Tc s < p.2 ∧ p.2 < stageCutoffTime TStage Tc s) := (Iff.rfl)

/-- Discarded open subdomain $(0, L) \times (t_f^{(s)}, t_i^{(s)} + T_{\mathrm{stage}})$. -/
def stageDiscardedDomain (L TStage Tc : ℝ) (s : ℕ) : Set (ℝ × ℝ) :=
  Set.Ioo 0 L ×ˢ Set.Ioo (stageCutoffTime TStage Tc s) (stageEndTime TStage Tc s)
theorem stageDiscardedDomain_def (L TStage Tc : ℝ) (s : ℕ) : stageDiscardedDomain L TStage Tc s =
    Set.Ioo 0 L ×ˢ Set.Ioo (stageCutoffTime TStage Tc s) (stageEndTime TStage Tc s) := (rfl)
@[simp, grind =] theorem mem_stageDiscardedDomain {L TStage Tc : ℝ} {s : ℕ} {p : ℝ × ℝ} :
    p ∈ stageDiscardedDomain L TStage Tc s ↔ (0 < p.1 ∧ p.1 < L) ∧
      (stageCutoffTime TStage Tc s < p.2 ∧ p.2 < stageEndTime TStage Tc s) := (Iff.rfl)

/-- Physical time of the $k$-th nodal timeline starting at $t_0$ with element height $T_e$. -/
def nodalTimelineTime (t0 Te : ℝ) (k : ℕ) : ℝ := t0 + (k : ℝ) * Te
theorem nodalTimelineTime_def (t0 Te : ℝ) :
    nodalTimelineTime t0 Te = fun k : ℕ ↦ t0 + (k : ℝ) * Te := (rfl)
@[simp, grind =] theorem nodalTimelineTime_apply (t0 Te : ℝ) (k : ℕ) :
    nodalTimelineTime t0 Te k = t0 + (k : ℝ) * Te := (rfl)

/-- Physical time of the $j$-th 2-point Gauss–Legendre timeline in element layer $k$. -/
def gaussTimelineTime (t0 Te : ℝ) (k : ℕ) (j : Fin 2) : ℝ :=
  t0 + (k : ℝ) * Te + Te * Quadrature.gaussLegendreUnitNodes 1 j
theorem gaussTimelineTime_def (t0 Te : ℝ) : gaussTimelineTime t0 Te = fun (k : ℕ) (j : Fin 2) ↦
    t0 + (k : ℝ) * Te + Te * Quadrature.gaussLegendreUnitNodes 1 j := (rfl)
@[simp, grind =] theorem gaussTimelineTime_apply (t0 Te : ℝ) (k : ℕ) (j : Fin 2) :
    gaussTimelineTime t0 Te k j =
      t0 + (k : ℝ) * Te + Te * Quadrature.gaussLegendreUnitNodes 1 j := (rfl)

/-- Element-wise arithmetic average of primal values at two spatial Gauss points. -/
def gaussTimelineAvg (u1 u2 : ℝ) : ℝ := (u1 + u2) / 2
theorem gaussTimelineAvg_def : gaussTimelineAvg = fun u1 u2 ↦ (u1 + u2) / 2 := (rfl)
@[simp, grind =] theorem gaussTimelineAvg_apply (u1 u2 : ℝ) :
    gaussTimelineAvg u1 u2 = (u1 + u2) / 2 := (rfl)

/-- Relation $t_f^{(s)} = (t_i^{(s)} + T_{\mathrm{stage}}) - T_c$. -/
theorem stageCutoff_eq_sub (TStage Tc : ℝ) (s : ℕ) :
    stageCutoffTime TStage Tc s = stageEndTime TStage Tc s - Tc := by
  simp only [stageCutoffTime_apply, stageEndTime_apply, stageStartTime_apply, Nat.cast_add,
    Nat.cast_one]; ring

/-- Stage start times increase strictly when $T_c < T_{\mathrm{stage}}$. -/
theorem stageStartTime_strictMono {TStage Tc : ℝ} (h : Tc < TStage) :
    StrictMono (stageStartTime TStage Tc) := fun _ _ hab ↦
  mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hab) (sub_pos.mpr h)

/-- Every target time $T$ is reached within finitely many stages when $T_c < T_{\mathrm{stage}}$. -/
theorem exists_stage_cover {TStage Tc : ℝ} (h : Tc < TStage) (T : ℝ) :
    ∃ N : ℕ, T ≤ stageStartTime TStage Tc N :=
  let ⟨N, hN⟩ := exists_nat_ge (T / (TStage - Tc)); ⟨N, (div_le_iff₀ (sub_pos.mpr h)).mp hN⟩

/-- Every closed space-time rectangle $[0, L] \times [0, T]$ with $0 \le T$ is covered by finitely
many closed retained stage rectangles when $T_c < T_{\mathrm{stage}}$. -/
theorem mem_stageRetainedDomain_cover {L T TStage Tc : ℝ} (_hT : 0 ≤ T) (hstep : Tc < TStage) :
    ∃ N : ℕ, ∀ p ∈ spaceTimeClosedRect 0 L T, ∃ s < N,
      p ∈ Set.Icc 0 L ×ˢ Set.Icc (stageStartTime TStage Tc s) (stageCutoffTime TStage Tc s) := by
  have hpos : 0 < TStage - Tc := sub_pos.mpr hstep
  refine ⟨Nat.floor (T / (TStage - Tc)) + 1, fun p hp ↦ ?_⟩; rw [mem_spaceTimeClosedRect] at hp
  refine ⟨Nat.floor (p.2 / (TStage - Tc)), Nat.lt_succ_of_le (Nat.floor_mono
    (div_le_div_of_nonneg_right hp.2.2 hpos.le)), hp.1,
    (le_div_iff₀ hpos).mp (Nat.floor_le (div_nonneg hp.2.1 hpos.le)), ?_⟩
  rw [stageCutoffTime_apply, stageStartTime_apply, Nat.cast_add, Nat.cast_one]
  exact ((div_lt_iff₀ hpos).mp (Nat.lt_floor_add_one (p.2 / (TStage - Tc)))).le

end StageTimeMarching

/-! ### 2-point Gauss–Legendre tensor quadrature and separable polynomial exactness -/

section GaussQuadrature2D

private lemma continuousOn_sum_fin {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} {S : Set α} (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]; exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuousOn_sum_mul {ι α : Type*} [TopologicalSpace α] [Fintype ι] {S : Set α}
    (c : ι → ℝ) (f : ι → α → ℝ) (hf : ∀ i, ContinuousOn (f i) S) :
    ContinuousOn (fun x ↦ ∑ i : ι, c i * f i x) S :=
  continuousOn_sum_fin Finset.univ fun i _ ↦ (continuousOn_const (c := c i)).mul (hf i)

/-- 1D 2-point Gauss–Legendre quadrature on $[a, b]$ via `Quadrature.gaussLegendreUnitRule 1`. -/
def gaussQuad1D (a b : ℝ) (f : ℝ → ℝ) : ℝ :=
  (Quadrature.gaussLegendreUnitRule 1).evalInterval a (b - a) f
theorem gaussQuad1D_def (a b : ℝ) :
    gaussQuad1D a b = (Quadrature.gaussLegendreUnitRule 1).evalInterval a (b - a) := (rfl)
@[simp, grind =] theorem gaussQuad1D_apply (a b : ℝ) (f : ℝ → ℝ) :
    gaussQuad1D a b f = (Quadrature.gaussLegendreUnitRule 1).evalInterval a (b - a) f := (rfl)

/-- Explicit 2-point Gauss–Legendre evaluation formula on $[a, b]$. -/
theorem gaussQuad1D_eq (a b : ℝ) (f : ℝ → ℝ) :
    gaussQuad1D a b f = ((b - a) / 2) *
      (f (a + (b - a) * ((Real.sqrt 3 - 1) / (2 * Real.sqrt 3))) +
        f (a + (b - a) * ((Real.sqrt 3 + 1) / (2 * Real.sqrt 3)))) := by
  rw [gaussQuad1D_apply, Quadrature.UnitRule.evalInterval_apply, smul_eq_mul, Fin.sum_univ_two]
  simp only [Fin.isValue, Quadrature.gaussLegendreUnitRule_nodes,
    Quadrature.gaussLegendreUnitRule_one_weights_zero, smul_eq_mul,
    Quadrature.gaussLegendreUnitRule_one_weights_one,
    Quadrature.gaussLegendreUnitNodes_one_zero, Quadrature.gaussLegendreUnitNodes_one_one]; ring

private lemma gaussQuad1D_sum {ι : Type*} (s : Finset ι) (a b : ℝ) (g : ι → ℝ → ℝ) :
    gaussQuad1D a b (fun t ↦ ∑ k ∈ s, g k t) = ∑ k ∈ s, gaussQuad1D a b (g k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gaussQuad1D_apply]
  | @insert k s hk ih =>
      simp only [Finset.sum_insert hk]; rw [gaussQuad1D_apply,
        Quadrature.UnitRule.evalInterval_add, ← gaussQuad1D_apply, ← gaussQuad1D_apply, ih]

private lemma gaussQuad1D_const_mul (a b c : ℝ) (f : ℝ → ℝ) :
    gaussQuad1D a b (fun t ↦ c * f t) = c * gaussQuad1D a b f := by
  simpa only [gaussQuad1D_apply, smul_eq_mul] using
    (Quadrature.gaussLegendreUnitRule 1).evalInterval_smul a (b - a) c f

/-- Degree-$\le 3$ polynomial exactness of 1D 2-point Gauss–Legendre quadrature on $[a, b]$. -/
theorem gaussQuad1D_exact_poly (a b : ℝ) {p : ℝ[X]} (hp : p.natDegree ≤ 3) :
    gaussQuad1D a b (fun t ↦ p.eval t) = ∫ t in a..b, p.eval t := by
  simpa only [gaussQuad1D_apply, add_sub_cancel] using
    (Quadrature.isExactOfDegree_gaussLegendreUnitRule 1).evalInterval_poly a (b - a) hp

/-- 2D tensor-product 2-point Gauss–Legendre quadrature on $[x_l, x_r] \times [t_0, t_1]$. -/
def rectGaussQuad2 (xl xr t0 t1 : ℝ) (f : ℝ × ℝ → ℝ) : ℝ :=
  gaussQuad1D xl xr (fun x ↦ gaussQuad1D t0 t1 (fun t ↦ f (x, t)))
theorem rectGaussQuad2_def (xl xr t0 t1 : ℝ) : rectGaussQuad2 xl xr t0 t1 =
    fun f ↦ gaussQuad1D xl xr (fun x ↦ gaussQuad1D t0 t1 (fun t ↦ f (x, t))) := (rfl)
@[simp, grind =] theorem rectGaussQuad2_apply (xl xr t0 t1 : ℝ) (f : ℝ × ℝ → ℝ) :
    rectGaussQuad2 xl xr t0 t1 f =
      gaussQuad1D xl xr (fun x ↦ gaussQuad1D t0 t1 (fun t ↦ f (x, t))) := (rfl)

/-- Explicit 4-point tensor-product Gauss–Legendre sum on $[x_l, x_r] \times [t_0, t_1]$. -/
theorem rectGaussQuad2_eq_sum (xl xr t0 t1 : ℝ) (f : ℝ × ℝ → ℝ) :
    rectGaussQuad2 xl xr t0 t1 f = ((xr - xl) * (t1 - t0) / 4) *
      (f (xl + (xr - xl) * Quadrature.gaussLegendreUnitNodes 1 0,
          t0 + (t1 - t0) * Quadrature.gaussLegendreUnitNodes 1 0) +
        f (xl + (xr - xl) * Quadrature.gaussLegendreUnitNodes 1 0,
          t0 + (t1 - t0) * Quadrature.gaussLegendreUnitNodes 1 1) +
        f (xl + (xr - xl) * Quadrature.gaussLegendreUnitNodes 1 1,
          t0 + (t1 - t0) * Quadrature.gaussLegendreUnitNodes 1 0) +
        f (xl + (xr - xl) * Quadrature.gaussLegendreUnitNodes 1 1,
          t0 + (t1 - t0) * Quadrature.gaussLegendreUnitNodes 1 1)) := by
  rw [rectGaussQuad2_apply, gaussQuad1D_eq]; simp only [gaussQuad1D_eq,
    Quadrature.gaussLegendreUnitNodes_one_zero, Quadrature.gaussLegendreUnitNodes_one_one]; ring

private lemma intervalIntegral_separable_t {K : ℕ} (a b : ℝ) (p q : Fin K → ℝ[X])
    (f : ℝ × ℝ → ℝ) (hf : ∀ x t, f (x, t) = ∑ k : Fin K, (p k).eval x * (q k).eval t) (x : ℝ) :
    (∫ t in a..b, f (x, t)) = ∑ k : Fin K, (∫ t in a..b, (q k).eval t) * (p k).eval x := by
  rw [show (fun t ↦ f (x, t)) = fun t ↦ ∑ k : Fin K, (p k).eval x * (q k).eval t from
      funext (hf x), intervalIntegral.integral_finsetSum fun k _ ↦
      ((q k).continuous.intervalIntegrable a b).const_mul _]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [intervalIntegral.integral_const_mul, mul_comm]

/-- Exactness of `rectGaussQuad2` for every finite sum of separable bicubic polynomials. -/
theorem rectGaussQuad2_exact_separable_poly {K : ℕ} (xl xr t0 t1 : ℝ) (p q : Fin K → ℝ[X])
    (hp : ∀ k, (p k).natDegree ≤ 3) (hq : ∀ k, (q k).natDegree ≤ 3) (f : ℝ × ℝ → ℝ)
    (hf : ∀ x t, f (x, t) = ∑ k : Fin K, (p k).eval x * (q k).eval t) :
    rectGaussQuad2 xl xr t0 t1 f = rectIntegral xl xr t0 t1 f := by
  have hq_in (x : ℝ) : gaussQuad1D t0 t1 (fun t ↦ f (x, t)) =
      ∑ k : Fin K, (∫ t in t0..t1, (q k).eval t) * (p k).eval x := by
    rw [show (fun t ↦ f (x, t)) = fun t ↦ ∑ k, (p k).eval x * (q k).eval t from funext (hf x),
      gaussQuad1D_sum]; exact Finset.sum_congr rfl fun k _ ↦ by
      rw [gaussQuad1D_const_mul, gaussQuad1D_exact_poly t0 t1 (hq k), mul_comm]
  rw [rectGaussQuad2_apply, rectIntegral_apply]
  simp_rw [hq_in, intervalIntegral_separable_t t0 t1 p q f hf]
  rw [gaussQuad1D_sum, intervalIntegral.integral_finsetSum fun k _ ↦
    ((p k).continuous.intervalIntegrable xl xr).const_mul _]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [gaussQuad1D_const_mul,
    gaussQuad1D_exact_poly xl xr (hp k), intervalIntegral.integral_const_mul]

/-- Composite $N_x \times N_t$ 2-point Gauss–Legendre rule on $[x_l, x_r] \times [t_0, t_1]$. -/
def meshGaussQuad2 (xl xr t0 t1 : ℝ) (Nx Nt : ℕ) (f : ℝ × ℝ → ℝ) : ℝ :=
  ∑ i : Fin Nx, ∑ j : Fin Nt, rectGaussQuad2
    (xl + (i : ℝ) * ((xr - xl) / Nx)) (xl + ((i : ℝ) + 1) * ((xr - xl) / Nx))
    (t0 + (j : ℝ) * ((t1 - t0) / Nt)) (t0 + ((j : ℝ) + 1) * ((t1 - t0) / Nt)) f
theorem meshGaussQuad2_def (xl xr t0 t1 : ℝ) (Nx Nt : ℕ) : meshGaussQuad2 xl xr t0 t1 Nx Nt =
    fun f ↦ ∑ i : Fin Nx, ∑ j : Fin Nt, rectGaussQuad2
      (xl + (i : ℝ) * ((xr - xl) / Nx)) (xl + ((i : ℝ) + 1) * ((xr - xl) / Nx))
      (t0 + (j : ℝ) * ((t1 - t0) / Nt)) (t0 + ((j : ℝ) + 1) * ((t1 - t0) / Nt)) f := (rfl)
@[simp, grind =] theorem meshGaussQuad2_apply (xl xr t0 t1 : ℝ) (Nx Nt : ℕ) (f : ℝ × ℝ → ℝ) :
    meshGaussQuad2 xl xr t0 t1 Nx Nt f = ∑ i : Fin Nx, ∑ j : Fin Nt, rectGaussQuad2
      (xl + (i : ℝ) * ((xr - xl) / Nx)) (xl + ((i : ℝ) + 1) * ((xr - xl) / Nx))
      (t0 + (j : ℝ) * ((t1 - t0) / Nt)) (t0 + ((j : ℝ) + 1) * ((t1 - t0) / Nt)) f := (rfl)

/-- Composite $N_x \times N_t$ 2-point Gauss–Legendre quadrature integrates every separable
bicubic polynomial exactly over $[x_l, x_r] \times [t_0, t_1]$ when $N_x > 0$ and $N_t > 0$. -/
theorem meshGaussQuad2_exact_separable_poly {K Nx Nt : ℕ} (hNx : 0 < Nx) (hNt : 0 < Nt)
    (xl xr t0 t1 : ℝ) (p q : Fin K → ℝ[X]) (hp : ∀ k, (p k).natDegree ≤ 3)
    (hq : ∀ k, (q k).natDegree ≤ 3) (f : ℝ × ℝ → ℝ)
    (hf : ∀ x t, f (x, t) = ∑ k : Fin K, (p k).eval x * (q k).eval t) :
    meshGaussQuad2 xl xr t0 t1 Nx Nt f = rectIntegral xl xr t0 t1 f := by
  let xn (k : ℕ) := xl + (k : ℝ) * ((xr - xl) / Nx)
  let tn (k : ℕ) := t0 + (k : ℝ) * ((t1 - t0) / Nt)
  have hx_end : xn Nx = xr := by dsimp [xn]; field_simp [Nat.cast_ne_zero.mpr hNx.ne']; ring
  have ht_end : tn Nt = t1 := by dsimp [tn]; field_simp [Nat.cast_ne_zero.mpr hNt.ne']; ring
  have hcont_t (a b : ℝ) : Continuous fun x ↦ ∫ t in a..b, f (x, t) :=
    (continuousOn_univ.mp (continuousOn_sum_fin Finset.univ fun k _ ↦
      (continuous_const.mul (p k).continuous).continuousOn)).congr fun x ↦
      (intervalIntegral_separable_t a b p q f hf x).symm
  have hsum_t (x : ℝ) : (∑ j : Fin Nt, ∫ t in tn j..tn (j + 1), f (x, t)) =
      ∫ t in t0..t1, f (x, t) := by
    have hcx : Continuous (fun t ↦ f (x, t)) := (continuousOn_univ.mp (continuousOn_sum_fin
      Finset.univ fun m _ ↦ (continuous_const.mul (q m).continuous).continuousOn)).congr fun t ↦
      (hf x t).symm
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ ∫ t in tn j..tn (j + 1), f (x, t)) Nt]
    simpa [tn, ht_end] using intervalIntegral.sum_integral_adjacent_intervals (a := tn) (n := Nt)
      (f := fun t ↦ f (x, t)) (μ := volume) fun k _ ↦ hcx.intervalIntegrable _ _
  calc meshGaussQuad2 xl xr t0 t1 Nx Nt f
      = ∑ i : Fin Nx, ∑ j : Fin Nt, rectIntegral (xn i) (xn (i + 1)) (tn j) (tn (j + 1)) f := by
          rw [meshGaussQuad2_apply]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl
            fun j _ ↦ by simpa only [xn, tn, Nat.cast_add, Nat.cast_one] using
              rectGaussQuad2_exact_separable_poly _ _ _ _ p q hp hq f hf
    _ = ∑ i : Fin Nx, ∫ x in xn i..xn (i + 1), ∫ t in t0..t1, f (x, t) :=
          Finset.sum_congr rfl fun i _ ↦ by
            simp only [rectIntegral_apply]
            rw [← intervalIntegral.integral_finsetSum (f := fun (j : Fin Nt) (x : ℝ) ↦
              ∫ t in tn j..tn (j + 1), f (x, t)) fun j _ ↦
                (hcont_t (tn j) (tn (j + 1))).intervalIntegrable _ _]
            exact intervalIntegral.integral_congr fun x _ ↦ hsum_t x
    _ = rectIntegral xl xr t0 t1 f := by
          rw [Fin.sum_univ_eq_sum_range (fun i ↦ ∫ x in xn i..xn (i + 1), ∫ t in t0..t1,
            f (x, t)) Nx, intervalIntegral.sum_integral_adjacent_intervals (a := xn) (n := Nx)
            (f := fun x ↦ ∫ t in t0..t1, f (x, t)) (μ := volume) fun k _ ↦
              (hcont_t t0 t1).intervalIntegrable _ _, rectIntegral_apply]; simp [xn, hx_end]

end GaussQuadrature2D

/-! ### Gateaux Jacobians and differentiation of weak residuals -/

section GateauxJacobians

private lemma c1_slice_props_of_contDiffAt {S : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℝ}
    (hu : ∀ p ∈ S, ContDiffAt ℝ 1 u p) :
    ContinuousOn u S ∧ (∀ p ∈ S, DifferentiableAt ℝ (fun y ↦ u (y, p.2)) p.1) ∧
      (∀ p ∈ S, DifferentiableAt ℝ (fun s ↦ u (p.1, s)) p.2) ∧
      ContinuousOn (fun p ↦ partialX u p.1 p.2) S ∧
      ContinuousOn (fun p ↦ partialT u p.1 p.2) S := by
  have hx q (hq : DifferentiableAt ℝ u q) :
      HasDerivAt (fun y ↦ u (y, q.2)) (fderiv ℝ u q (1, 0)) q.1 :=
    hq.hasFDerivAt.comp_hasDerivAt q.1 ((hasDerivAt_id' q.1).prodMk (hasDerivAt_const q.1 q.2))
  have ht q (hq : DifferentiableAt ℝ u q) :
      HasDerivAt (fun s ↦ u (q.1, s)) (fderiv ℝ u q (0, 1)) q.2 :=
    hq.hasFDerivAt.comp_hasDerivAt q.2 ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id' q.2))
  refine ⟨fun p hp ↦ (hu p hp).continuousAt.continuousWithinAt,
    fun p hp ↦ (hx p ((hu p hp).differentiableAt one_ne_zero)).differentiableAt,
    fun p hp ↦ (ht p ((hu p hp).differentiableAt one_ne_zero)).differentiableAt,
    fun p hp ↦ (((hu p hp).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const |>.congr
      (by filter_upwards [(hu p hp).eventually (by simp)] with q hq
          rw [partialX_apply, (hx q (hq.differentiableAt one_ne_zero)).deriv])).continuousWithinAt,
    fun p hp ↦ (((hu p hp).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const |>.congr
      (by filter_upwards [(hu p hp).eventually (by simp)] with q hq
          rw [partialT_apply, (ht q (hq.differentiableAt one_ne_zero)).deriv])).continuousWithinAt⟩

private lemma exists_radius_pos_add {L T : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T) {f g : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 L ×ˢ Set.Icc 0 T))
    (hg : ContinuousOn g (Set.Icc 0 L ×ˢ Set.Icc 0 T))
    (hpos : ∀ p ∈ Set.Icc 0 L ×ˢ Set.Icc 0 T, 0 < f p) :
    ∃ δ > 0, ∀ ε ∈ Set.Icc (-δ) δ, ∀ p ∈ Set.Icc 0 L ×ˢ Set.Icc 0 T, 0 < f p + ε * g p := by
  have hKR : IsCompact (Set.Icc 0 L ×ˢ Set.Icc 0 T) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨pMin, hpMin_mem, hpMin⟩ := hKR.exists_isMinOn ⟨(0, 0), ⟨le_rfl, hL⟩, ⟨le_rfl, hT⟩⟩ hf
  obtain ⟨B, hB⟩ := hKR.bddAbove_image hg.norm
  let M := max B 1; have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  have hδ : 0 < f pMin / (2 * M) := div_pos (hpos pMin hpMin_mem) (mul_pos zero_lt_two hM)
  refine ⟨f pMin / (2 * M), hδ, fun ε hε p hp ↦ ?_⟩
  have hgM : |g p| ≤ M :=
    (Real.norm_eq_abs (g p) ▸ (hB ⟨p, hp, rfl⟩ : ‖g p‖ ≤ B)).trans (le_max_left B 1)
  have hhalf : f pMin / 2 = (f pMin / (2 * M)) * M := by field_simp [hM.ne']
  have hprod : |ε * g p| ≤ f pMin / 2 := by
    rw [abs_mul, hhalf]; exact mul_le_mul (abs_le.mpr hε) hgM (abs_nonneg _) hδ.le
  have hpmin_le : f pMin ≤ f p := hpMin hp
  linarith [hpmin_le, (abs_le.mp hprod).1, hpos pMin hpMin_mem]

private lemma proj_P_cont {δ L T : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 L ×ˢ Set.Icc 0 T)) :
    ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ f q.2) (Set.Icc (-δ) δ ×ˢ (Set.Icc 0 L ×ˢ Set.Icc 0 T)) :=
  hf.comp continuousOn_snd fun _ hq ↦ hq.2

private lemma aff_P_cont {δ L T : ℝ} {f g : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 L ×ˢ Set.Icc 0 T))
    (hg : ContinuousOn g (Set.Icc 0 L ×ˢ Set.Icc 0 T)) :
    ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ f q.2 + q.1 * g q.2)
      (Set.Icc (-δ) δ ×ˢ (Set.Icc 0 L ×ˢ Set.Icc 0 T)) :=
  (proj_P_cont hf).add (continuousOn_fst.mul (proj_P_cont hg))

private lemma hasDerivAt_aff (a b ε : ℝ) : HasDerivAt (fun r ↦ a + r * b) b ε := by
  simpa using ((hasDerivAt_id' ε).mul_const b).const_add a

private lemma partialX_add_smul {S : Set (ℝ × ℝ)} {u v : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hu : ∀ q ∈ S, DifferentiableAt ℝ (fun y ↦ u (y, q.2)) q.1)
    (hv : ∀ q ∈ S, DifferentiableAt ℝ (fun y ↦ v (y, q.2)) q.1) (hp : p ∈ S) (ε : ℝ) :
    partialX (fun q ↦ u q + ε * v q) p.1 p.2 = partialX u p.1 p.2 + ε * partialX v p.1 p.2 := by
  rw [partialX_add (hu p hp) ((hv p hp).const_mul ε), partialX_smul]

private lemma partialT_add_smul {S : Set (ℝ × ℝ)} {u v : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hu : ∀ q ∈ S, DifferentiableAt ℝ (fun s ↦ u (q.1, s)) q.2)
    (hv : ∀ q ∈ S, DifferentiableAt ℝ (fun s ↦ v (q.1, s)) q.2) (hp : p ∈ S) (ε : ℝ) :
    partialT (fun q ↦ u q + ε * v q) p.1 p.2 = partialT u p.1 p.2 + ε * partialT v p.1 p.2 := by
  rw [partialT_add (hu p hp) ((hv p hp).const_mul ε), partialT_smul]

private lemma hasDerivAt_burgersDtPFormula_aff (βu uBar a0 a1 b0 b1 ε : ℝ)
    (hne : βu - (a0 + ε * a1) ≠ 0) :
    HasDerivAt (fun r ↦ burgersDtPFormula βu uBar (a0 + r * a1) (b0 + r * b1))
      ((b1 + burgersDtPFormula βu uBar (a0 + ε * a1) (b0 + ε * b1) * a1) /
        (βu - (a0 + ε * a1))) ε := by
  have ha := hasDerivAt_aff a0 a1 ε
  have hd := (((ha.const_mul uBar).fun_add (hasDerivAt_aff b0 b1 ε)).fun_div
    ((hasDerivAt_const ε βu).fun_sub ha) hne).const_add uBar; simp_rw [burgersDtPFormula_apply]
  exact hd.congr_deriv (by set D := βu - (a0 + ε * a1); field_simp [hne]; ring)

private lemma hasDerivAt_viscousBurgersHJDtPUFormula_aff (ν βu uBar l0 l1 g0 g1 x0 x1 ε : ℝ)
    (hne : βu + (l0 + ε * l1) ≠ 0) :
    HasDerivAt (fun r ↦ viscousBurgersHJDtPUFormula ν βu uBar (l0 + r * l1) (g0 + r * g1)
        (x0 + r * x1))
      ((-viscousBurgersHJDtPUFormula ν βu uBar (l0 + ε * l1) (g0 + ε * g1) (x0 + ε * x1) * l1 +
          g1 - ν * x1) / (βu + (l0 + ε * l1))) ε := by
  have hnum := ((hasDerivAt_aff g0 g1 ε).fun_sub ((hasDerivAt_aff l0 l1 ε).mul_const uBar)).fun_sub
    ((hasDerivAt_aff x0 x1 ε).const_mul ν)
  have hd := (hnum.fun_div ((hasDerivAt_aff l0 l1 ε).const_add βu) hne).const_add uBar
  simp_rw [viscousBurgersHJDtPUFormula_apply]
  exact hd.congr_deriv (by set D := βu + (l0 + ε * l1); field_simp [hne]; ring)

/-- Gateaux Jacobian bilinear form $J[\delta\lambda; d\lambda]$ of the dual Burgers weak
residual in test direction $\delta\lambda$ and increment direction $d\lambda$. -/
def burgersGateauxJacobian (L T βu : ℝ) (uBar lam δlam dlam : ℝ × ℝ → ℝ) : ℝ :=
  rectIntegral 0 L 0 T (fun p ↦
    -(partialT δlam p.1 p.2 + burgersDtP βu uBar lam p * partialX δlam p.1 p.2) *
      (partialT dlam p.1 p.2 + burgersDtP βu uBar lam p * partialX dlam p.1 p.2) /
      (βu - partialX lam p.1 p.2))
theorem burgersGateauxJacobian_def (L T βu : ℝ) (uBar lam δlam dlam : ℝ × ℝ → ℝ) :
    burgersGateauxJacobian L T βu uBar lam δlam dlam = rectIntegral 0 L 0 T (fun p ↦
      -(partialT δlam p.1 p.2 + burgersDtP βu uBar lam p * partialX δlam p.1 p.2) *
        (partialT dlam p.1 p.2 + burgersDtP βu uBar lam p * partialX dlam p.1 p.2) /
        (βu - partialX lam p.1 p.2)) := (rfl)
@[simp, grind =] theorem burgersGateauxJacobian_apply (L T βu : ℝ)
    (uBar lam δlam dlam : ℝ × ℝ → ℝ) : burgersGateauxJacobian L T βu uBar lam δlam dlam =
    rectIntegral 0 L 0 T (fun p ↦
      -(partialT δlam p.1 p.2 + burgersDtP βu uBar lam p * partialX δlam p.1 p.2) *
        (partialT dlam p.1 p.2 + burgersDtP βu uBar lam p * partialX dlam p.1 p.2) /
        (βu - partialX lam p.1 p.2)) := (rfl)

/-- Gateaux Jacobian bilinear form $J_\nu[\delta\lambda, \delta\gamma; d\lambda, d\gamma]$ of the
viscous dual Burgers–HJ weak residual. -/
def viscousBurgersHJGateauxJacobian (L T ν βY βu : ℝ)
    (uBar lam gam δlam δgam dlam dgam : ℝ × ℝ → ℝ) : ℝ :=
  rectIntegral 0 L 0 T (fun p ↦ (-partialT δlam p.1 p.2 - partialX δgam p.1 p.2) *
      ((partialT dlam p.1 p.2 + partialX dgam p.1 p.2) / βY) +
    (viscousBurgersHJDtPU ν βu uBar lam gam p * δlam p - δgam p + ν * partialX δlam p.1 p.2) *
      ((-viscousBurgersHJDtPU ν βu uBar lam gam p * dlam p + dgam p - ν * partialX dlam p.1 p.2)
        / (βu + lam p)))
theorem viscousBurgersHJGateauxJacobian_def (L T ν βY βu : ℝ)
    (uBar lam gam δlam δgam dlam dgam : ℝ × ℝ → ℝ) :
    viscousBurgersHJGateauxJacobian L T ν βY βu uBar lam gam δlam δgam dlam dgam =
      rectIntegral 0 L 0 T (fun p ↦ (-partialT δlam p.1 p.2 - partialX δgam p.1 p.2) *
          ((partialT dlam p.1 p.2 + partialX dgam p.1 p.2) / βY) +
        (viscousBurgersHJDtPU ν βu uBar lam gam p * δlam p - δgam p + ν * partialX δlam p.1 p.2) *
          ((-viscousBurgersHJDtPU ν βu uBar lam gam p * dlam p + dgam p -
            ν * partialX dlam p.1 p.2) / (βu + lam p))) := (rfl)
@[simp, grind =] theorem viscousBurgersHJGateauxJacobian_apply (L T ν βY βu : ℝ)
    (uBar lam gam δlam δgam dlam dgam : ℝ × ℝ → ℝ) :
    viscousBurgersHJGateauxJacobian L T ν βY βu uBar lam gam δlam δgam dlam dgam =
      rectIntegral 0 L 0 T (fun p ↦ (-partialT δlam p.1 p.2 - partialX δgam p.1 p.2) *
          ((partialT dlam p.1 p.2 + partialX dgam p.1 p.2) / βY) +
        (viscousBurgersHJDtPU ν βu uBar lam gam p * δlam p - δgam p + ν * partialX δlam p.1 p.2) *
          ((-viscousBurgersHJDtPU ν βu uBar lam gam p * dlam p + dgam p -
            ν * partialX dlam p.1 p.2) / (βu + lam p))) := (rfl)

/-- Gateaux Jacobian bilinear form $J[\delta\lambda, \delta\gamma; d\lambda, d\gamma]$ of the
inviscid dual Burgers–HJ weak residual ($\nu = 0$). -/
def burgersHJGateauxJacobian (L T βY βu : ℝ)
    (uBar lam gam δlam δgam dlam dgam : ℝ × ℝ → ℝ) : ℝ :=
  rectIntegral 0 L 0 T (fun p ↦ (-partialT δlam p.1 p.2 - partialX δgam p.1 p.2) *
      ((partialT dlam p.1 p.2 + partialX dgam p.1 p.2) / βY) +
    (burgersHJDtPU βu uBar lam gam p * δlam p - δgam p) *
      ((-burgersHJDtPU βu uBar lam gam p * dlam p + dgam p) / (βu + lam p)))
theorem burgersHJGateauxJacobian_def (L T βY βu : ℝ)
    (uBar lam gam δlam δgam dlam dgam : ℝ × ℝ → ℝ) :
    burgersHJGateauxJacobian L T βY βu uBar lam gam δlam δgam dlam dgam =
      rectIntegral 0 L 0 T (fun p ↦ (-partialT δlam p.1 p.2 - partialX δgam p.1 p.2) *
          ((partialT dlam p.1 p.2 + partialX dgam p.1 p.2) / βY) +
        (burgersHJDtPU βu uBar lam gam p * δlam p - δgam p) *
          ((-burgersHJDtPU βu uBar lam gam p * dlam p + dgam p) / (βu + lam p))) := (rfl)
@[simp, grind =] theorem burgersHJGateauxJacobian_apply (L T βY βu : ℝ)
    (uBar lam gam δlam δgam dlam dgam : ℝ × ℝ → ℝ) :
    burgersHJGateauxJacobian L T βY βu uBar lam gam δlam δgam dlam dgam =
      rectIntegral 0 L 0 T (fun p ↦ (-partialT δlam p.1 p.2 - partialX δgam p.1 p.2) *
          ((partialT dlam p.1 p.2 + partialX dgam p.1 p.2) / βY) +
        (burgersHJDtPU βu uBar lam gam p * δlam p - δgam p) *
          ((-burgersHJDtPU βu uBar lam gam p * dlam p + dgam p) / (βu + lam p))) := (rfl)

/-- Specialization of `viscousBurgersHJGateauxJacobian` at $\nu = 0$. -/
theorem viscousBurgersHJGateauxJacobian_zero_nu (L T βY βu : ℝ)
    (uBar lam gam δlam δgam dlam dgam : ℝ × ℝ → ℝ) :
    viscousBurgersHJGateauxJacobian L T 0 βY βu uBar lam gam δlam δgam dlam dgam =
      burgersHJGateauxJacobian L T βY βu uBar lam gam δlam δgam dlam dgam := by
  simp [viscousBurgersHJGateauxJacobian_apply, burgersHJGateauxJacobian_apply]

/-- **Gateaux differentiability of the dual Burgers weak residual**. -/
theorem hasDerivAt_burgersWeakResidual {L T βu : ℝ} {u0 ul : ℝ → ℝ}
    {uBar lam δlam dlam : ℝ × ℝ → ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T)
    (huBar : ContinuousOn uBar (spaceTimeClosedRect 0 L T))
    (hlam : ∀ p ∈ spaceTimeClosedRect 0 L T, ContDiffAt ℝ 1 lam p)
    (hδlam : ∀ p ∈ spaceTimeClosedRect 0 L T, ContDiffAt ℝ 1 δlam p)
    (hdlam : ∀ p ∈ spaceTimeClosedRect 0 L T, ContDiffAt ℝ 1 dlam p)
    (hgap : ∀ p ∈ spaceTimeClosedRect 0 L T, partialX lam p.1 p.2 < βu) :
    HasDerivAt (fun ε ↦ burgersWeakResidual L T βu u0 ul uBar (fun p ↦ lam p + ε * dlam p) δlam)
      (burgersGateauxJacobian L T βu uBar lam δlam dlam) 0 := by
  obtain ⟨_, hlam_dx, hlam_dt, hlam_px, hlam_pt⟩ := c1_slice_props_of_contDiffAt hlam
  obtain ⟨_, _, _, hδlam_px, hδlam_pt⟩ := c1_slice_props_of_contDiffAt hδlam
  obtain ⟨_, hdlam_dx, hdlam_dt, hdlam_px, hdlam_pt⟩ := c1_slice_props_of_contDiffAt hdlam
  simp only [spaceTimeClosedRect_def] at *
  obtain ⟨δ, hδ_pos, hden_pos⟩ := exists_radius_pos_add hL hT
    (continuousOn_const.sub hlam_px) hdlam_px.neg fun p hp ↦ sub_pos.mpr (hgap p hp)
  let dxEps (ε : ℝ) (p : ℝ × ℝ) := partialX lam p.1 p.2 + ε * partialX dlam p.1 p.2
  let dtEps (ε : ℝ) (p : ℝ × ℝ) := partialT lam p.1 p.2 + ε * partialT dlam p.1 p.2
  let uEps (ε : ℝ) (p : ℝ × ℝ) := burgersDtPFormula βu (uBar p) (dxEps ε p) (dtEps ε p)
  let F (ε : ℝ) (p : ℝ × ℝ) :=
    -uEps ε p * partialT δlam p.1 p.2 - (uEps ε p) ^ 2 * partialX δlam p.1 p.2 / 2
  let F' (ε : ℝ) (p : ℝ × ℝ) := -(partialT δlam p.1 p.2 + uEps ε p * partialX δlam p.1 p.2) *
    (partialT dlam p.1 p.2 + uEps ε p * partialX dlam p.1 p.2) / (βu - dxEps ε p)
  have hdx_P := aff_P_cont (δ := δ) hlam_px hdlam_px
  have hden_ne : ∀ q ∈ Set.Icc (-δ) δ ×ˢ (Set.Icc 0 L ×ˢ Set.Icc 0 T), βu - dxEps q.1 q.2 ≠ 0 :=
    fun q hq ↦ by have h := hden_pos q.1 hq.1 q.2 hq.2; dsimp [dxEps] at h ⊢; linarith
  have huE_P : ContinuousOn (Function.uncurry uEps)
      (Set.Icc (-δ) δ ×ˢ (Set.Icc 0 L ×ˢ Set.Icc 0 T)) :=
    ((proj_P_cont huBar).add ((((proj_P_cont huBar).mul hdx_P).add
      (aff_P_cont hlam_pt hdlam_pt)).div ((continuousOn_const (c := βu)).sub hdx_P)
      hden_ne)).congr fun ⟨_, _⟩ _ ↦ by simp [uEps, dxEps, dtEps, burgersDtPFormula_apply]
  have hBulk := hasDerivAt_rectIntegral_of_continuousOn hδ_pos hL hT (F := F) (F' := F')
    ((huE_P.neg.mul (proj_P_cont hδlam_pt)).sub
      (((huE_P.pow 2).mul (proj_P_cont hδlam_px)).div_const 2))
    ((((proj_P_cont hδlam_pt).add (huE_P.mul (proj_P_cont hδlam_px))).neg.mul
      ((proj_P_cont hdlam_pt).add (huE_P.mul (proj_P_cont hdlam_px)))).div
      ((continuousOn_const (c := βu)).sub hdx_P) hden_ne) fun ε hε p hp ↦ by
      have hne := hden_ne (ε, p) ⟨hε, hp⟩
      have hu_d := hasDerivAt_burgersDtPFormula_aff βu (uBar p) (partialX lam p.1 p.2)
        (partialX dlam p.1 p.2) (partialT lam p.1 p.2) (partialT dlam p.1 p.2) ε hne
      refine ((hu_d.fun_neg.mul_const _).fun_sub
        (((hu_d.fun_pow 2).mul_const _).div_const 2)).congr_deriv ?_
      dsimp only [F', uEps, dxEps, dtEps] at hne ⊢; field_simp [hne]; ring
  simp only [burgersWeakResidual_apply, burgersGateauxJacobian_apply]
  refine ((hBulk.congr_of_eventuallyEq (Eventually.of_forall fun ε ↦ rectIntegral_congr hL hT
    fun p hp ↦ by simp only [F, uEps, burgersDtP_apply, partialX_add_smul hlam_dx hdlam_dx hp,
      partialT_add_smul hlam_dt hdlam_dt hp, dxEps, dtEps])).congr_deriv (rectIntegral_congr hL
    hT fun p _ ↦ by simp [F', uEps, dxEps, dtEps, burgersDtP_apply])).sub_const _ |>.sub_const _

/-- **Gateaux differentiability of the viscous dual Burgers–HJ weak residual**. -/
theorem hasDerivAt_viscousBurgersHJWeakResidual {L T ν βY βu : ℝ}
    {Y0 Yl fLeft fRight : ℝ → ℝ} {YBar uBar lam gam δlam δgam dlam dgam : ℝ × ℝ → ℝ}
    (hL : 0 ≤ L) (hT : 0 ≤ T) (hβY : βY ≠ 0)
    (hYBar : ContinuousOn YBar (spaceTimeClosedRect 0 L T))
    (huBar : ContinuousOn uBar (spaceTimeClosedRect 0 L T))
    (hlam : ∀ p ∈ spaceTimeClosedRect 0 L T, ContDiffAt ℝ 1 lam p)
    (hgam : ∀ p ∈ spaceTimeClosedRect 0 L T, ContDiffAt ℝ 1 gam p)
    (hδlam : ∀ p ∈ spaceTimeClosedRect 0 L T, ContDiffAt ℝ 1 δlam p)
    (hδgam : ∀ p ∈ spaceTimeClosedRect 0 L T, ContDiffAt ℝ 1 δgam p)
    (hdlam : ∀ p ∈ spaceTimeClosedRect 0 L T, ContDiffAt ℝ 1 dlam p)
    (hdgam : ∀ p ∈ spaceTimeClosedRect 0 L T, ContDiffAt ℝ 1 dgam p)
    (hgap : ∀ p ∈ spaceTimeClosedRect 0 L T, 0 < βu + lam p) :
    HasDerivAt (fun ε ↦ viscousBurgersHJWeakResidual L T ν βY βu Y0 Yl fLeft fRight YBar uBar
        (fun p ↦ lam p + ε * dlam p) (fun p ↦ gam p + ε * dgam p) δlam δgam)
      (viscousBurgersHJGateauxJacobian L T ν βY βu uBar lam gam δlam δgam dlam dgam) 0 := by
  obtain ⟨hlam_c, hlam_dx, hlam_dt, hlam_px, hlam_pt⟩ := c1_slice_props_of_contDiffAt hlam
  obtain ⟨hgam_c, hgam_dx, _, hgam_px, _⟩ := c1_slice_props_of_contDiffAt hgam
  obtain ⟨hδlam_c, _, _, hδlam_px, hδlam_pt⟩ := c1_slice_props_of_contDiffAt hδlam
  obtain ⟨hδgam_c, _, _, hδgam_px, _⟩ := c1_slice_props_of_contDiffAt hδgam
  obtain ⟨hdlam_c, hdlam_dx, hdlam_dt, hdlam_px, hdlam_pt⟩ := c1_slice_props_of_contDiffAt hdlam
  obtain ⟨hdgam_c, hdgam_dx, _, hdgam_px, _⟩ := c1_slice_props_of_contDiffAt hdgam
  simp only [spaceTimeClosedRect_def] at *
  obtain ⟨δ, hδ_pos, hden_pos⟩ := exists_radius_pos_add hL hT
    ((continuousOn_const (c := βu)).add hlam_c) hdlam_c hgap
  let lamEps (ε : ℝ) (p : ℝ × ℝ) := lam p + ε * dlam p
  let gamEps (ε : ℝ) (p : ℝ × ℝ) := gam p + ε * dgam p
  let dtLamEps (ε : ℝ) (p : ℝ × ℝ) := partialT lam p.1 p.2 + ε * partialT dlam p.1 p.2
  let dxLamEps (ε : ℝ) (p : ℝ × ℝ) := partialX lam p.1 p.2 + ε * partialX dlam p.1 p.2
  let dxGamEps (ε : ℝ) (p : ℝ × ℝ) := partialX gam p.1 p.2 + ε * partialX dgam p.1 p.2
  let YEps (ε : ℝ) (p : ℝ × ℝ) := burgersHJDtPYFormula βY (YBar p) (dtLamEps ε p) (dxGamEps ε p)
  let uEps (ε : ℝ) (p : ℝ × ℝ) :=
    viscousBurgersHJDtPUFormula ν βu (uBar p) (lamEps ε p) (gamEps ε p) (dxLamEps ε p)
  let F (ε : ℝ) (p : ℝ × ℝ) := -YEps ε p * partialT δlam p.1 p.2 +
    (uEps ε p) ^ 2 * δlam p / 2 - YEps ε p * partialX δgam p.1 p.2 +
    ν * uEps ε p * partialX δlam p.1 p.2 - uEps ε p * δgam p
  let F' (ε : ℝ) (p : ℝ × ℝ) := (-partialT δlam p.1 p.2 - partialX δgam p.1 p.2) *
      ((partialT dlam p.1 p.2 + partialX dgam p.1 p.2) / βY) +
    (uEps ε p * δlam p - δgam p + ν * partialX δlam p.1 p.2) *
      ((-uEps ε p * dlam p + dgam p - ν * partialX dlam p.1 p.2) / (βu + lamEps ε p))
  let P := Set.Icc (-δ) δ ×ˢ (Set.Icc 0 L ×ˢ Set.Icc 0 T)
  have hden_ne : ∀ q ∈ P, βu + lamEps q.1 q.2 ≠ 0 := fun q hq ↦ by
    have h := hden_pos q.1 hq.1 q.2 hq.2; dsimp [lamEps] at h ⊢; linarith
  have hlamE_P := aff_P_cont (δ := δ) hlam_c hdlam_c
  let cP (c : ℝ) : ContinuousOn (fun _ : ℝ × (ℝ × ℝ) ↦ c) P := continuousOn_const
  have hYE_P : ContinuousOn (Function.uncurry YEps) P :=
    ((proj_P_cont hYBar).add (((aff_P_cont hlam_pt hdlam_pt).add
      (aff_P_cont hgam_px hdgam_px)).div_const βY)).congr
      fun ⟨_, _⟩ _ ↦ by simp [YEps, dtLamEps, dxGamEps, burgersHJDtPYFormula_apply]
  have huE_P : ContinuousOn (Function.uncurry uEps) P :=
    ((proj_P_cont huBar).add ((((aff_P_cont hgam_c hdgam_c).sub (hlamE_P.mul
      (proj_P_cont huBar))).sub ((cP ν).mul (aff_P_cont hlam_px hdlam_px))).div
      ((cP βu).add hlamE_P) hden_ne)).congr fun ⟨_, _⟩ _ ↦ by
        simp [uEps, lamEps, gamEps, dxLamEps, viscousBurgersHJDtPUFormula_apply]
  have hBulk := hasDerivAt_rectIntegral_of_continuousOn hδ_pos hL hT (F := F) (F' := F')
    (((((hYE_P.neg.mul (proj_P_cont hδlam_pt)).add (((huE_P.pow 2).mul
      (proj_P_cont hδlam_c)).div_const 2)).sub (hYE_P.mul (proj_P_cont hδgam_px))).add
      (((cP ν).mul huE_P).mul (proj_P_cont hδlam_px))).sub (huE_P.mul (proj_P_cont hδgam_c)))
    (((((proj_P_cont hδlam_pt).neg.sub (proj_P_cont hδgam_px)).mul (((proj_P_cont hdlam_pt).add
      (proj_P_cont hdgam_px)).div_const βY))).add ((((huE_P.mul (proj_P_cont hδlam_c)).sub
      (proj_P_cont hδgam_c)).add ((cP ν).mul (proj_P_cont hδlam_px))).mul
      ((((huE_P.neg.mul (proj_P_cont hdlam_c)).add (proj_P_cont hdgam_c)).sub
        ((cP ν).mul (proj_P_cont hdlam_px))).div ((cP βu).add hlamE_P) hden_ne)))
    fun ε hε p hp ↦ by
      have hne := hden_ne (ε, p) ⟨hε, hp⟩
      have hY : HasDerivAt (fun r ↦ YEps r p)
          ((partialT dlam p.1 p.2 + partialX dgam p.1 p.2) / βY) ε := by
        simp_rw [YEps, burgersHJDtPYFormula_eq_div hβY]
        exact (((hasDerivAt_aff _ _ ε).const_add (βY * YBar p)).fun_add
          (hasDerivAt_aff _ _ ε)).div_const βY
      have hu := hasDerivAt_viscousBurgersHJDtPUFormula_aff ν βu (uBar p) (lam p) (dlam p)
        (gam p) (dgam p) (partialX lam p.1 p.2) (partialX dlam p.1 p.2) ε hne
      refine (((((hY.fun_neg.mul_const _).fun_add
        (((hu.fun_pow 2).mul_const _).div_const 2)).fun_sub (hY.mul_const _)).fun_add
        ((hu.const_mul ν).mul_const _)).fun_sub (hu.mul_const _)).congr_deriv ?_
      dsimp only [F', uEps, lamEps, gamEps, dxLamEps]; ring
  simp only [viscousBurgersHJWeakResidual_apply, viscousBurgersHJGateauxJacobian_apply]
  refine ((((hBulk.congr_of_eventuallyEq (Eventually.of_forall fun ε ↦ rectIntegral_congr hL hT
    fun p hp ↦ by simp only [F, YEps, uEps, lamEps, gamEps, burgersHJDtPY_apply,
      viscousBurgersHJDtPU_apply, partialT_add_smul hlam_dt hdlam_dt hp,
      partialX_add_smul hlam_dx hdlam_dx hp, partialX_add_smul hgam_dx hdgam_dx hp, dtLamEps,
      dxLamEps, dxGamEps])).congr_deriv (rectIntegral_congr hL hT fun p _ ↦ by
      simp [F', uEps, lamEps, gamEps, dxLamEps, viscousBurgersHJDtPU_apply])).sub_const
    _).sub_const _).sub_const _

/-- **Gateaux differentiability of the inviscid dual Burgers–HJ weak residual** ($\nu = 0$). -/
theorem hasDerivAt_burgersHJWeakResidual {L T βY βu : ℝ} {Y0 Yl : ℝ → ℝ}
    {YBar uBar lam gam δlam δgam dlam dgam : ℝ × ℝ → ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T)
    (hβY : βY ≠ 0) (hYBar : ContinuousOn YBar (spaceTimeClosedRect 0 L T))
    (huBar : ContinuousOn uBar (spaceTimeClosedRect 0 L T))
    (hlam : ∀ p ∈ spaceTimeClosedRect 0 L T, ContDiffAt ℝ 1 lam p)
    (hgam : ∀ p ∈ spaceTimeClosedRect 0 L T, ContDiffAt ℝ 1 gam p)
    (hδlam : ∀ p ∈ spaceTimeClosedRect 0 L T, ContDiffAt ℝ 1 δlam p)
    (hδgam : ∀ p ∈ spaceTimeClosedRect 0 L T, ContDiffAt ℝ 1 δgam p)
    (hdlam : ∀ p ∈ spaceTimeClosedRect 0 L T, ContDiffAt ℝ 1 dlam p)
    (hdgam : ∀ p ∈ spaceTimeClosedRect 0 L T, ContDiffAt ℝ 1 dgam p)
    (hgap : ∀ p ∈ spaceTimeClosedRect 0 L T, 0 < βu + lam p) :
    HasDerivAt (fun ε ↦ burgersHJWeakResidual L T βY βu Y0 Yl YBar uBar
        (fun p ↦ lam p + ε * dlam p) (fun p ↦ gam p + ε * dgam p) δlam δgam)
      (burgersHJGateauxJacobian L T βY βu uBar lam gam δlam δgam dlam dgam) 0 := by
  simpa only [viscousBurgersHJWeakResidual_zero_nu, viscousBurgersHJGateauxJacobian_zero_nu] using
    hasDerivAt_viscousBurgersHJWeakResidual (ν := 0) (Y0 := Y0) (Yl := Yl) (fLeft := 0)
      (fRight := 0) hL hT hβY hYBar huBar hlam hgam hδlam hδgam hdlam hdgam hgap

end GateauxJacobians

/-! ### Finite-element discretization, bilinear assembly, symmetry, and negative semidefiniteness -/

section FEMDiscretization

/-- Finite-element basis expansion $D(p) = \sum_A D^A N^A(p)$. -/
def feEval {n : ℕ} (N : Fin n → ℝ × ℝ → ℝ) (D : Fin n → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∑ A : Fin n, D A * N A p
theorem feEval_def {n : ℕ} (N : Fin n → ℝ × ℝ → ℝ) (D : Fin n → ℝ) :
    feEval N D = fun p ↦ ∑ A : Fin n, D A * N A p := (rfl)
@[simp, grind =] theorem feEval_apply {n : ℕ} (N : Fin n → ℝ × ℝ → ℝ) (D : Fin n → ℝ)
    (p : ℝ × ℝ) : feEval N D p = ∑ A : Fin n, D A * N A p := (rfl)

/-- Spatial partial derivative of a finite-element expansion. -/
theorem partialX_feEval {n : ℕ} (N : Fin n → ℝ × ℝ → ℝ) (D : Fin n → ℝ) (x t : ℝ)
    (hN : ∀ A : Fin n, DifferentiableAt ℝ (fun y ↦ N A (y, t)) x) :
    partialX (feEval N D) x t = ∑ A : Fin n, D A * partialX (N A) x t := by
  simp only [partialX_apply]; simpa only [feEval_apply] using
    (HasDerivAt.fun_sum fun A _ ↦ ((hN A).hasDerivAt.const_mul (D A))).deriv

/-- Temporal partial derivative of a finite-element expansion. -/
theorem partialT_feEval {n : ℕ} (N : Fin n → ℝ × ℝ → ℝ) (D : Fin n → ℝ) (x t : ℝ)
    (hN : ∀ A : Fin n, DifferentiableAt ℝ (fun s ↦ N A (x, s)) t) :
    partialT (feEval N D) x t = ∑ A : Fin n, D A * partialT (N A) x t := by
  simp only [partialT_apply]; simpa only [feEval_apply] using
    (HasDerivAt.fun_sum fun A _ ↦ ((hN A).hasDerivAt.const_mul (D A))).deriv

private lemma c1_feEval {n : ℕ} {S : Set (ℝ × ℝ)} {N : Fin n → ℝ × ℝ → ℝ} (D : Fin n → ℝ)
    (hN : ∀ A : Fin n, ∀ p ∈ S, ContDiffAt ℝ 1 (N A) p) :
    ∀ p ∈ S, ContDiffAt ℝ 1 (feEval N D) p := fun p hp ↦ by
  simpa only [feEval_def, smul_eq_mul] using
    ContDiffAt.sum fun A _ ↦ ((hN A p hp).const_smul (D A) : ContDiffAt ℝ 1 _ p)

private lemma c1_fe_basis {n : ℕ} {L T : ℝ} {N : Fin n → ℝ × ℝ → ℝ}
    (hN : ∀ A : Fin n, ∀ p ∈ spaceTimeClosedRect 0 L T, ContDiffAt ℝ 1 (N A) p) (A : Fin n) :
    ContinuousOn (N A) (Set.Icc 0 L ×ˢ Set.Icc 0 T) ∧
      (∀ p ∈ Set.Icc 0 L ×ˢ Set.Icc 0 T, DifferentiableAt ℝ (fun y ↦ N A (y, p.2)) p.1) ∧
      (∀ p ∈ Set.Icc 0 L ×ˢ Set.Icc 0 T, DifferentiableAt ℝ (fun s ↦ N A (p.1, s)) p.2) ∧
      ContinuousOn (fun p ↦ partialX (N A) p.1 p.2) (Set.Icc 0 L ×ˢ Set.Icc 0 T) ∧
      ContinuousOn (fun p ↦ partialT (N A) p.1 p.2) (Set.Icc 0 L ×ˢ Set.Icc 0 T) :=
  c1_slice_props_of_contDiffAt fun p hp ↦ hN A p (spaceTimeClosedRect_def 0 L T ▸ hp)

private lemma continuousOn_burgersDtP {n : ℕ} {L T βu : ℝ} {uBar : ℝ × ℝ → ℝ}
    {N : Fin n → ℝ × ℝ → ℝ} {lamCoeffs : Fin n → ℝ}
    (huBar : ContinuousOn uBar (spaceTimeClosedRect 0 L T))
    (hN : ∀ A : Fin n, ∀ p ∈ spaceTimeClosedRect 0 L T, ContDiffAt ℝ 1 (N A) p)
    (hgap : ∀ p ∈ spaceTimeClosedRect 0 L T, partialX (feEval N lamCoeffs) p.1 p.2 < βu) :
    ContinuousOn (burgersDtP βu uBar (feEval N lamCoeffs)) (Set.Icc 0 L ×ˢ Set.Icc 0 T) := by
  obtain ⟨_, _, _, hpx, hpt⟩ := c1_slice_props_of_contDiffAt (c1_feEval lamCoeffs hN)
  rw [spaceTimeClosedRect_def] at huBar hpx hpt hgap
  convert huBar.add (((huBar.mul hpx).add hpt).div (continuousOn_const.sub hpx)
    fun p hp ↦ (sub_pos.mpr (hgap p hp)).ne') using 1; ext p; simp [burgersDtP_apply]

private lemma continuousOn_burgersHJDtPY {n : ℕ} {L T βY : ℝ} {YBar : ℝ × ℝ → ℝ}
    {N : Fin n → ℝ × ℝ → ℝ} {lamCoeffs gamCoeffs : Fin n → ℝ}
    (hYBar : ContinuousOn YBar (spaceTimeClosedRect 0 L T))
    (hN : ∀ A : Fin n, ∀ p ∈ spaceTimeClosedRect 0 L T, ContDiffAt ℝ 1 (N A) p) :
    ContinuousOn (burgersHJDtPY βY YBar (feEval N lamCoeffs) (feEval N gamCoeffs))
      (Set.Icc 0 L ×ˢ Set.Icc 0 T) := by
  obtain ⟨_, _, _, _, hptL⟩ := c1_slice_props_of_contDiffAt (c1_feEval lamCoeffs hN)
  obtain ⟨_, _, _, hpxG, _⟩ := c1_slice_props_of_contDiffAt (c1_feEval gamCoeffs hN)
  rw [spaceTimeClosedRect_def] at hYBar hptL hpxG
  convert hYBar.add ((hptL.add hpxG).div_const βY) using 1; ext p; simp [burgersHJDtPY_apply]

private lemma continuousOn_viscousBurgersHJDtPU {n : ℕ} {L T ν βu : ℝ} {uBar : ℝ × ℝ → ℝ}
    {N : Fin n → ℝ × ℝ → ℝ} {lamCoeffs gamCoeffs : Fin n → ℝ}
    (huBar : ContinuousOn uBar (spaceTimeClosedRect 0 L T))
    (hN : ∀ A : Fin n, ∀ p ∈ spaceTimeClosedRect 0 L T, ContDiffAt ℝ 1 (N A) p)
    (hgap : ∀ p ∈ spaceTimeClosedRect 0 L T, 0 < βu + feEval N lamCoeffs p) :
    ContinuousOn (viscousBurgersHJDtPU ν βu uBar (feEval N lamCoeffs) (feEval N gamCoeffs))
      (Set.Icc 0 L ×ˢ Set.Icc 0 T) := by
  obtain ⟨hcL, _, _, hpxL, _⟩ := c1_slice_props_of_contDiffAt (c1_feEval lamCoeffs hN)
  obtain ⟨hcG, _, _, _, _⟩ := c1_slice_props_of_contDiffAt (c1_feEval gamCoeffs hN)
  rw [spaceTimeClosedRect_def] at huBar hcL hpxL hcG hgap
  convert huBar.add (((hcG.sub (hcL.mul huBar)).sub ((continuousOn_const (c := ν)).mul hpxL)).div
    ((continuousOn_const (c := βu)).add hcL) fun p hp ↦ (hgap p hp).ne') using 1
  ext p; simp [viscousBurgersHJDtPU_apply]

private lemma rectIntegral_sum_mul {ι : Type*} [Fintype ι] {L T : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T)
    (c : ι → ℝ) (g : ι → ℝ × ℝ → ℝ)
    (hg : ∀ i : ι, ContinuousOn (g i) (Set.Icc 0 L ×ˢ Set.Icc 0 T)) :
    rectIntegral 0 L 0 T (fun p ↦ ∑ i : ι, c i * g i p) =
      ∑ i : ι, c i * rectIntegral 0 L 0 T (g i) := by
  classical
  suffices ∀ s : Finset ι, rectIntegral 0 L 0 T (fun p ↦ ∑ i ∈ s, c i * g i p) =
      ∑ i ∈ s, c i * rectIntegral 0 L 0 T (g i) from this Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]; rw [rectIntegral_add hL hT (f := fun p ↦ c i * g i p)
        (g := fun p ↦ ∑ j ∈ s, c j * g j p) (continuousOn_const.mul (hg i))
        (continuousOn_sum_fin s fun j _ ↦ continuousOn_const.mul (hg j)), rectIntegral_smul, ih]

private lemma intervalIntegral_sum_mul {ι : Type*} [Fintype ι] {b : ℝ} (hb : 0 ≤ b) (c : ι → ℝ)
    (w : ℝ → ℝ) (f : ι → ℝ → ℝ) (hw : ContinuousOn w (Set.Icc 0 b))
    (hf : ∀ i : ι, ContinuousOn (f i) (Set.Icc 0 b)) :
    (∫ s in 0..b, w s * ∑ i : ι, c i * f i s) = ∑ i : ι, c i * ∫ s in 0..b, w s * f i s := by
  have hi : ∀ i ∈ (Finset.univ : Finset ι), IntervalIntegrable (fun s ↦ c i * (w s * f i s))
      volume 0 b := fun i _ ↦ ((continuousOn_const.mul (hw.mul (hf i))).mono
    (by rw [uIcc_of_le hb])).intervalIntegrable
  rw [show (fun s ↦ w s * ∑ i : ι, c i * f i s) = fun s ↦ ∑ i : ι, c i * (w s * f i s) from
      funext fun s ↦ by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring,
    intervalIntegral.integral_finsetSum hi]
  exact Finset.sum_congr rfl fun i _ ↦ intervalIntegral.integral_const_mul _ _

private lemma boundary_sum_mul_x0 {n : ℕ} {L T : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T) (c : Fin n → ℝ)
    (w : ℝ → ℝ) (N : Fin n → ℝ × ℝ → ℝ) (hw : ContinuousOn w (Set.Icc 0 L))
    (hN : ∀ A, ContinuousOn (N A) (Set.Icc 0 L ×ˢ Set.Icc 0 T)) :
    (∫ x in 0..L, w x * feEval N c (x, 0)) = ∑ A : Fin n, c A * ∫ x in 0..L, w x * N A (x, 0) :=
  intervalIntegral_sum_mul hL c w (fun A x ↦ N A (x, 0)) hw fun A ↦
    (hN A).comp (continuousOn_id.prodMk continuousOn_const) fun _ hx ↦ ⟨hx, le_rfl, hT⟩

private lemma boundary_sum_mul_xconst {n : ℕ} {L T x0 : ℝ} (hx0 : x0 ∈ Set.Icc 0 L) (hT : 0 ≤ T)
    (c : Fin n → ℝ) (w : ℝ → ℝ) (N : Fin n → ℝ × ℝ → ℝ) (hw : ContinuousOn w (Set.Icc 0 T))
    (hN : ∀ A, ContinuousOn (N A) (Set.Icc 0 L ×ˢ Set.Icc 0 T)) :
    (∫ t in 0..T, w t * feEval N c (x0, t)) =
      ∑ A : Fin n, c A * ∫ t in 0..T, w t * N A (x0, t) :=
  intervalIntegral_sum_mul hT c w (fun A t ↦ N A (x0, t)) hw fun A ↦
    (hN A).comp (continuousOn_const.prodMk continuousOn_id) fun _ ht ↦ ⟨hx0, ht⟩

private lemma rectIntegral_bilinear {ι : Type*} [Fintype ι] {L T : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T)
    (u v : ι → ℝ) (w : ℝ × ℝ → ℝ) (f g : ι → ℝ × ℝ → ℝ)
    (hw : ContinuousOn w (Set.Icc 0 L ×ˢ Set.Icc 0 T))
    (hf : ∀ i : ι, ContinuousOn (f i) (Set.Icc 0 L ×ˢ Set.Icc 0 T))
    (hg : ∀ j : ι, ContinuousOn (g j) (Set.Icc 0 L ×ˢ Set.Icc 0 T)) :
    rectIntegral 0 L 0 T (fun p ↦ w p * (∑ i : ι, u i * f i p) * (∑ j : ι, v j * g j p)) =
      ∑ i : ι, u i * ∑ j : ι, rectIntegral 0 L 0 T (fun p ↦ w p * f i p * g j p) * v j := by
  have hpt : (fun p ↦ w p * (∑ i : ι, u i * f i p) * (∑ j : ι, v j * g j p)) =
      fun p ↦ ∑ i : ι, u i * ∑ j : ι, v j * (w p * f i p * g j p) := by
    ext p; rw [Finset.mul_sum (a := w p), Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hpt, rectIntegral_sum_mul hL hT u (fun i p ↦ ∑ j : ι, v j * (w p * f i p * g j p))
    fun i ↦ continuousOn_sum_mul v (fun j p ↦ w p * f i p * g j p)
      fun j ↦ (hw.mul (hf i)).mul (hg j)]
  refine Finset.sum_congr rfl fun i _ ↦ congr_arg (u i * ·) ?_
  rw [rectIntegral_sum_mul hL hT v (fun j p ↦ w p * f i p * g j p)
    fun j ↦ (hw.mul (hf i)).mul (hg j)]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

private lemma rectIntegral_nonpos {L T : ℝ} {f : ℝ × ℝ → ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T)
    (hf : ContinuousOn f (Set.Icc 0 L ×ˢ Set.Icc 0 T))
    (hnonpos : ∀ p ∈ Set.Icc 0 L ×ˢ Set.Icc 0 T, f p ≤ 0) : rectIntegral 0 L 0 T f ≤ 0 :=
  (rectIntegral_eq_setIntegral_Ioc hL hT hf).symm ▸ setIntegral_nonpos
    (measurableSet_Ioc.prod measurableSet_Ioc) fun p hp ↦
      hnonpos p (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self hp)

private lemma neg_posSemidef_of_isSymm_nonpos {ι : Type*} [Fintype ι] {J : Matrix ι ι ℝ}
    (hs : J.IsSymm) (hn : ∀ x : ι → ℝ, x ⬝ᵥ (J *ᵥ x) ≤ 0) : (-J).PosSemidef :=
  Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨Matrix.isHermitian_iff_isSymm.mpr hs.neg,
    fun x ↦ by rw [star_trivial, Matrix.neg_mulVec, dotProduct_neg]; exact neg_nonneg.mpr (hn x)⟩

/-- Discrete dual Burgers residual vector $R^A(\lambda)$ at finite-element node $A$. -/
def burgersDiscreteResidual {n : ℕ} (L T βu : ℝ) (u0 ul : ℝ → ℝ) (uBar : ℝ × ℝ → ℝ)
    (N : Fin n → ℝ × ℝ → ℝ) (lamCoeffs : Fin n → ℝ) (A : Fin n) : ℝ :=
  rectIntegral 0 L 0 T (fun p ↦ -burgersDtP βu uBar (feEval N lamCoeffs) p * partialT (N A) p.1 p.2
    - (burgersDtP βu uBar (feEval N lamCoeffs) p) ^ 2 * partialX (N A) p.1 p.2 / 2) -
    (∫ x in 0..L, u0 x * N A (x, 0)) - (∫ t in 0..T, (ul t) ^ 2 / 2 * N A (0, t))
theorem burgersDiscreteResidual_def {n : ℕ} (L T βu : ℝ) (u0 ul : ℝ → ℝ) (uBar : ℝ × ℝ → ℝ)
    (N : Fin n → ℝ × ℝ → ℝ) (lamCoeffs : Fin n → ℝ) :
    burgersDiscreteResidual L T βu u0 ul uBar N lamCoeffs = fun A ↦ rectIntegral 0 L 0 T (fun p ↦
      -burgersDtP βu uBar (feEval N lamCoeffs) p * partialT (N A) p.1 p.2 -
        (burgersDtP βu uBar (feEval N lamCoeffs) p) ^ 2 * partialX (N A) p.1 p.2 / 2) -
      (∫ x in 0..L, u0 x * N A (x, 0)) - (∫ t in 0..T, (ul t) ^ 2 / 2 * N A (0, t)) := (rfl)
@[simp, grind =] theorem burgersDiscreteResidual_apply {n : ℕ} (L T βu : ℝ) (u0 ul : ℝ → ℝ)
    (uBar : ℝ × ℝ → ℝ) (N : Fin n → ℝ × ℝ → ℝ) (lamCoeffs : Fin n → ℝ) (A : Fin n) :
    burgersDiscreteResidual L T βu u0 ul uBar N lamCoeffs A = rectIntegral 0 L 0 T (fun p ↦
      -burgersDtP βu uBar (feEval N lamCoeffs) p * partialT (N A) p.1 p.2 -
        (burgersDtP βu uBar (feEval N lamCoeffs) p) ^ 2 * partialX (N A) p.1 p.2 / 2) -
      (∫ x in 0..L, u0 x * N A (x, 0)) - (∫ t in 0..T, (ul t) ^ 2 / 2 * N A (0, t)) := (rfl)

/-- Discrete dual Burgers Jacobian matrix $J^{AB}(\lambda)$ on the finite-element basis. -/
def burgersDiscreteJacobianMatrix {n : ℕ} (L T βu : ℝ) (uBar : ℝ × ℝ → ℝ)
    (N : Fin n → ℝ × ℝ → ℝ) (lamCoeffs : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun A B ↦ rectIntegral 0 L 0 T (fun p ↦
    -(partialT (N A) p.1 p.2 + burgersDtP βu uBar (feEval N lamCoeffs) p * partialX (N A) p.1 p.2) *
      (partialT (N B) p.1 p.2 + burgersDtP βu uBar (feEval N lamCoeffs) p * partialX (N B) p.1 p.2)
      / (βu - partialX (feEval N lamCoeffs) p.1 p.2))
theorem burgersDiscreteJacobianMatrix_def {n : ℕ} (L T βu : ℝ) (uBar : ℝ × ℝ → ℝ)
    (N : Fin n → ℝ × ℝ → ℝ) (lamCoeffs : Fin n → ℝ) :
    burgersDiscreteJacobianMatrix L T βu uBar N lamCoeffs = Matrix.of fun A B ↦ rectIntegral 0 L 0 T
      (fun p ↦ -(partialT (N A) p.1 p.2 + burgersDtP βu uBar (feEval N lamCoeffs) p *
        partialX (N A) p.1 p.2) * (partialT (N B) p.1 p.2 + burgersDtP βu uBar (feEval N lamCoeffs)
        p * partialX (N B) p.1 p.2) / (βu - partialX (feEval N lamCoeffs) p.1 p.2)) := (rfl)
@[simp, grind =] theorem burgersDiscreteJacobianMatrix_apply {n : ℕ} (L T βu : ℝ)
    (uBar : ℝ × ℝ → ℝ) (N : Fin n → ℝ × ℝ → ℝ) (lamCoeffs : Fin n → ℝ) (A B : Fin n) :
    burgersDiscreteJacobianMatrix L T βu uBar N lamCoeffs A B = rectIntegral 0 L 0 T (fun p ↦
      -(partialT (N A) p.1 p.2 + burgersDtP βu uBar (feEval N lamCoeffs) p * partialX (N A) p.1 p.2)
        * (partialT (N B) p.1 p.2 + burgersDtP βu uBar (feEval N lamCoeffs) p *
          partialX (N B) p.1 p.2) / (βu - partialX (feEval N lamCoeffs) p.1 p.2)) := (rfl)

/-- DtP chain-rule form of `burgersDiscreteJacobianMatrix` entries. -/
theorem burgersDiscreteJacobianMatrix_entry_eq_dtp_deriv {n : ℕ} {L T βu : ℝ}
    {uBar : ℝ × ℝ → ℝ} {N : Fin n → ℝ × ℝ → ℝ} {lamCoeffs : Fin n → ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T)
    (hne : ∀ p ∈ spaceTimeClosedRect 0 L T, βu - partialX (feEval N lamCoeffs) p.1 p.2 ≠ 0)
    (A B : Fin n) : let lam := feEval N lamCoeffs; let uHat := burgersDtP βu uBar lam
    burgersDiscreteJacobianMatrix L T βu uBar N lamCoeffs A B = rectIntegral 0 L 0 T (fun p ↦
      (-partialT (N A) p.1 p.2 - uHat p * partialX (N A) p.1 p.2) *
        (deriv (fun s ↦ burgersDtPFormula βu (uBar p) (partialX lam p.1 p.2) s)
            (partialT lam p.1 p.2) * partialT (N B) p.1 p.2 +
          deriv (fun r ↦ burgersDtPFormula βu (uBar p) r (partialT lam p.1 p.2))
            (partialX lam p.1 p.2) * partialX (N B) p.1 p.2)) := by
  intro lam uHat; rw [burgersDiscreteJacobianMatrix_apply]
  refine rectIntegral_congr hL hT fun p hp ↦ ?_
  have hne' : βu - partialX lam p.1 p.2 ≠ 0 := hne p (spaceTimeClosedRect_def _ _ _ ▸ hp)
  rw [(hasDerivAt_burgersDtPFormula_dtLam hne').deriv,
    (hasDerivAt_burgersDtPFormula_dxLam hne').deriv]; simp only [uHat, lam, burgersDtP_apply]; ring

/-- Bilinear assembly of `burgersWeakResidual` on finite-element fields. -/
theorem burgersWeakResidual_feEval {n : ℕ} {L T βu : ℝ} {u0 ul : ℝ → ℝ} {uBar : ℝ × ℝ → ℝ}
    {N : Fin n → ℝ × ℝ → ℝ} {lamCoeffs δCoeffs : Fin n → ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T)
    (hu0 : ContinuousOn u0 (Set.Icc 0 L)) (hul : ContinuousOn ul (Set.Icc 0 T))
    (huBar : ContinuousOn uBar (spaceTimeClosedRect 0 L T))
    (hN : ∀ A : Fin n, ∀ p ∈ spaceTimeClosedRect 0 L T, ContDiffAt ℝ 1 (N A) p)
    (hgap : ∀ p ∈ spaceTimeClosedRect 0 L T, partialX (feEval N lamCoeffs) p.1 p.2 < βu) :
    burgersWeakResidual L T βu u0 ul uBar (feEval N lamCoeffs) (feEval N δCoeffs) =
      δCoeffs ⬝ᵥ burgersDiscreteResidual L T βu u0 ul uBar N lamCoeffs := by
  let uHat := burgersDtP βu uBar (feEval N lamCoeffs)
  have huHat := continuousOn_burgersDtP huBar hN hgap; have hNp := c1_fe_basis hN
  let g A p := -uHat p * partialT (N A) p.1 p.2 - (uHat p) ^ 2 * partialX (N A) p.1 p.2 / 2
  have hbulk : rectIntegral 0 L 0 T (fun p ↦ -uHat p * partialT (feEval N δCoeffs) p.1 p.2 -
        (uHat p) ^ 2 * partialX (feEval N δCoeffs) p.1 p.2 / 2) =
      ∑ A : Fin n, δCoeffs A * rectIntegral 0 L 0 T (g A) := by
    rw [← rectIntegral_sum_mul hL hT δCoeffs g fun A ↦
      (huHat.neg.mul (hNp A).2.2.2.2).sub (((huHat.pow 2).mul (hNp A).2.2.2.1).div_const 2)]
    refine rectIntegral_congr hL hT fun p hp ↦ ?_
    rw [partialT_feEval N δCoeffs p.1 p.2 fun A ↦ (hNp A).2.2.1 p hp,
      partialX_feEval N δCoeffs p.1 p.2 fun A ↦ (hNp A).2.1 p hp]
    simp_rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun A _ ↦ by dsimp only [g]; ring
  rw [burgersWeakResidual_apply, hbulk, boundary_sum_mul_x0 hL hT δCoeffs u0 N hu0 fun A ↦
      (hNp A).1, boundary_sum_mul_xconst ⟨le_rfl, hL⟩ hT δCoeffs (fun t ↦ (ul t) ^ 2 / 2) N
      ((hul.pow 2).div_const 2) fun A ↦ (hNp A).1, dotProduct]
  simp only [burgersDiscreteResidual_apply, g, uHat, mul_sub, Finset.sum_sub_distrib]

private lemma burgers_jac_cont {n : ℕ} {L T βu : ℝ} {uBar : ℝ × ℝ → ℝ}
    {N : Fin n → ℝ × ℝ → ℝ} {lamCoeffs : Fin n → ℝ}
    (huBar : ContinuousOn uBar (spaceTimeClosedRect 0 L T))
    (hN : ∀ A : Fin n, ∀ p ∈ spaceTimeClosedRect 0 L T, ContDiffAt ℝ 1 (N A) p)
    (hgap : ∀ p ∈ spaceTimeClosedRect 0 L T, partialX (feEval N lamCoeffs) p.1 p.2 < βu) :
    ContinuousOn (fun p ↦ -(1 / (βu - partialX (feEval N lamCoeffs) p.1 p.2)))
        (Set.Icc 0 L ×ˢ Set.Icc 0 T) ∧
      ∀ A : Fin n, ContinuousOn (fun p ↦ partialT (N A) p.1 p.2 +
        burgersDtP βu uBar (feEval N lamCoeffs) p * partialX (N A) p.1 p.2)
        (Set.Icc 0 L ×ˢ Set.Icc 0 T) := by
  have huHat := continuousOn_burgersDtP huBar hN hgap
  obtain ⟨_, _, _, hpx, _⟩ := c1_slice_props_of_contDiffAt (c1_feEval lamCoeffs hN)
  rw [spaceTimeClosedRect_def] at hpx hgap
  exact ⟨(continuousOn_const.div (continuousOn_const.sub hpx)
      fun p hp ↦ (sub_pos.mpr (hgap p hp)).ne').neg,
    fun A ↦ (c1_fe_basis hN A).2.2.2.2.add (huHat.mul (c1_fe_basis hN A).2.2.2.1)⟩

private lemma burgersGateauxJacobian_bilinear {n : ℕ} {L T βu : ℝ} {uBar : ℝ × ℝ → ℝ}
    {N : Fin n → ℝ × ℝ → ℝ} {lamCoeffs : Fin n → ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T)
    (huBar : ContinuousOn uBar (spaceTimeClosedRect 0 L T))
    (hN : ∀ A : Fin n, ∀ p ∈ spaceTimeClosedRect 0 L T, ContDiffAt ℝ 1 (N A) p)
    (hgap : ∀ p ∈ spaceTimeClosedRect 0 L T, partialX (feEval N lamCoeffs) p.1 p.2 < βu)
    (u v : Fin n → ℝ) :
    u ⬝ᵥ (burgersDiscreteJacobianMatrix L T βu uBar N lamCoeffs *ᵥ v) = rectIntegral 0 L 0 T
      (fun p ↦ -(1 / (βu - partialX (feEval N lamCoeffs) p.1 p.2)) *
        (∑ A : Fin n, u A * (partialT (N A) p.1 p.2 +
          burgersDtP βu uBar (feEval N lamCoeffs) p * partialX (N A) p.1 p.2)) *
        (∑ B : Fin n, v B * (partialT (N B) p.1 p.2 +
          burgersDtP βu uBar (feEval N lamCoeffs) p * partialX (N B) p.1 p.2))) := by
  obtain ⟨hw, hf⟩ := burgers_jac_cont huBar hN hgap
  rw [rectIntegral_bilinear hL hT u v _ _ _ hw hf hf]
  simp only [dotProduct, Matrix.mulVec, burgersDiscreteJacobianMatrix_apply]
  exact Finset.sum_congr rfl fun A _ ↦ congr_arg (u A * ·) <|
    Finset.sum_congr rfl fun B _ ↦ congr_arg (· * v B) <| rectIntegral_congr hL hT fun p _ ↦ by ring

/-- Bilinear assembly of `burgersGateauxJacobian` on finite-element fields. -/
theorem burgersGateauxJacobian_feEval {n : ℕ} {L T βu : ℝ} {uBar : ℝ × ℝ → ℝ}
    {N : Fin n → ℝ × ℝ → ℝ} {lamCoeffs δCoeffs dCoeffs : Fin n → ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T)
    (huBar : ContinuousOn uBar (spaceTimeClosedRect 0 L T))
    (hN : ∀ A : Fin n, ∀ p ∈ spaceTimeClosedRect 0 L T, ContDiffAt ℝ 1 (N A) p)
    (hgap : ∀ p ∈ spaceTimeClosedRect 0 L T, partialX (feEval N lamCoeffs) p.1 p.2 < βu) :
    burgersGateauxJacobian L T βu uBar (feEval N lamCoeffs) (feEval N δCoeffs) (feEval N dCoeffs) =
      δCoeffs ⬝ᵥ (burgersDiscreteJacobianMatrix L T βu uBar N lamCoeffs *ᵥ dCoeffs) := by
  have hNp := c1_fe_basis hN
  rw [burgersGateauxJacobian_apply, burgersGateauxJacobian_bilinear hL hT huBar hN hgap]
  refine rectIntegral_congr hL hT fun p hp ↦ ?_
  have hsum c : partialT (feEval N c) p.1 p.2 + burgersDtP βu uBar (feEval N lamCoeffs) p *
      partialX (feEval N c) p.1 p.2 = ∑ A : Fin n, c A * (partialT (N A) p.1 p.2 +
        burgersDtP βu uBar (feEval N lamCoeffs) p * partialX (N A) p.1 p.2) := by
    rw [partialT_feEval N c p.1 p.2 fun A ↦ (hNp A).2.2.1 p hp, partialX_feEval N c p.1 p.2
      fun A ↦ (hNp A).2.1 p hp, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun A _ ↦ by ring
  rw [hsum δCoeffs, hsum dCoeffs]; ring

/-- Symmetry of the discrete dual Burgers Jacobian matrix. -/
theorem isSymm_burgersDiscreteJacobianMatrix {n : ℕ} (L T βu : ℝ) (uBar : ℝ × ℝ → ℝ)
    (N : Fin n → ℝ × ℝ → ℝ) (lamCoeffs : Fin n → ℝ) :
    (burgersDiscreteJacobianMatrix L T βu uBar N lamCoeffs).IsSymm := by
  ext A B; simp only [Matrix.transpose_apply, burgersDiscreteJacobianMatrix_apply]
  exact congr_arg (rectIntegral 0 L 0 T) (funext fun p ↦ by ring)

/-- Negative semidefiniteness quadratic inequality $v^T J(\lambda) v \le 0$ for the discrete dual
Burgers Jacobian when $\partial_x\lambda < \beta_u$ on $[0, L] \times [0, T]$. -/
theorem dotProduct_burgersDiscreteJacobianMatrix_nonpos {n : ℕ} {L T βu : ℝ}
    {uBar : ℝ × ℝ → ℝ} {N : Fin n → ℝ × ℝ → ℝ} {lamCoeffs : Fin n → ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T)
    (huBar : ContinuousOn uBar (spaceTimeClosedRect 0 L T))
    (hN : ∀ A : Fin n, ∀ p ∈ spaceTimeClosedRect 0 L T, ContDiffAt ℝ 1 (N A) p)
    (hgap : ∀ p ∈ spaceTimeClosedRect 0 L T, partialX (feEval N lamCoeffs) p.1 p.2 < βu)
    (v : Fin n → ℝ) : v ⬝ᵥ (burgersDiscreteJacobianMatrix L T βu uBar N lamCoeffs *ᵥ v) ≤ 0 := by
  rw [burgersGateauxJacobian_bilinear hL hT huBar hN hgap]
  obtain ⟨hw, hf⟩ := burgers_jac_cont huBar hN hgap; have hS := continuousOn_sum_mul v _ hf
  refine rectIntegral_nonpos hL hT ((hw.mul hS).mul hS) fun p hp ↦ ?_
  rw [show ∀ a b : ℝ, -(1 / a) * b * b = -(b ^ 2 / a) from fun _ _ ↦ by ring]
  exact neg_nonpos.mpr
    (div_nonneg (sq_nonneg _) (sub_pos.mpr (hgap p (spaceTimeClosedRect_def 0 L T ▸ hp))).le)

/-- Positive semi-definiteness of `-burgersDiscreteJacobianMatrix`. -/
theorem posSemidef_neg_burgersDiscreteJacobianMatrix {n : ℕ} {L T βu : ℝ}
    {uBar : ℝ × ℝ → ℝ} {N : Fin n → ℝ × ℝ → ℝ} {lamCoeffs : Fin n → ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T)
    (huBar : ContinuousOn uBar (spaceTimeClosedRect 0 L T))
    (hN : ∀ A : Fin n, ∀ p ∈ spaceTimeClosedRect 0 L T, ContDiffAt ℝ 1 (N A) p)
    (hgap : ∀ p ∈ spaceTimeClosedRect 0 L T, partialX (feEval N lamCoeffs) p.1 p.2 < βu) :
    (-burgersDiscreteJacobianMatrix L T βu uBar N lamCoeffs).PosSemidef :=
  neg_posSemidef_of_isSymm_nonpos (isSymm_burgersDiscreteJacobianMatrix L T βu uBar N lamCoeffs)
    (dotProduct_burgersDiscreteJacobianMatrix_nonpos hL hT huBar hN hgap)

/-- First discrete component $R_1^A(\lambda, \gamma)$ of the viscous dual Burgers–HJ residual. -/
def viscousBurgersHJDiscreteResidual1 {n : ℕ} (L T ν βY βu : ℝ) (Y0 fLeft fRight : ℝ → ℝ)
    (YBar uBar : ℝ × ℝ → ℝ) (N : Fin n → ℝ × ℝ → ℝ) (lamCoeffs gamCoeffs : Fin n → ℝ)
    (A : Fin n) : ℝ := rectIntegral 0 L 0 T (fun p ↦ -burgersHJDtPY βY YBar (feEval N lamCoeffs)
    (feEval N gamCoeffs) p * partialT (N A) p.1 p.2 + (viscousBurgersHJDtPU ν βu uBar
    (feEval N lamCoeffs) (feEval N gamCoeffs) p) ^ 2 * N A p / 2 + ν * viscousBurgersHJDtPU ν βu
    uBar (feEval N lamCoeffs) (feEval N gamCoeffs) p * partialX (N A) p.1 p.2) - ((∫ t in 0..T,
    fRight t * N A (L, t)) - (∫ t in 0..T, fLeft t * N A (0, t))) - (∫ x in 0..L, Y0 x * N A (x, 0))
theorem viscousBurgersHJDiscreteResidual1_def {n : ℕ} (L T ν βY βu : ℝ) (Y0 fLeft fRight : ℝ → ℝ)
    (YBar uBar : ℝ × ℝ → ℝ) (N : Fin n → ℝ × ℝ → ℝ) (lamCoeffs gamCoeffs : Fin n → ℝ) :
    viscousBurgersHJDiscreteResidual1 L T ν βY βu Y0 fLeft fRight YBar uBar N lamCoeffs gamCoeffs =
    fun A ↦ rectIntegral 0 L 0 T (fun p ↦ -burgersHJDtPY βY YBar (feEval N lamCoeffs)
      (feEval N gamCoeffs) p * partialT (N A) p.1 p.2 + (viscousBurgersHJDtPU ν βu uBar
      (feEval N lamCoeffs) (feEval N gamCoeffs) p) ^ 2 * N A p / 2 + ν * viscousBurgersHJDtPU ν βu
      uBar (feEval N lamCoeffs) (feEval N gamCoeffs) p * partialX (N A) p.1 p.2) - ((∫ t in 0..T,
      fRight t * N A (L, t)) - (∫ t in 0..T, fLeft t * N A (0, t))) -
      (∫ x in 0..L, Y0 x * N A (x, 0)) := (rfl)
@[simp, grind =] theorem viscousBurgersHJDiscreteResidual1_apply {n : ℕ} (L T ν βY βu : ℝ)
    (Y0 fLeft fRight : ℝ → ℝ) (YBar uBar : ℝ × ℝ → ℝ) (N : Fin n → ℝ × ℝ → ℝ)
    (lamCoeffs gamCoeffs : Fin n → ℝ) (A : Fin n) :
    viscousBurgersHJDiscreteResidual1 L T ν βY βu Y0 fLeft fRight YBar uBar N lamCoeffs gamCoeffs A
    = rectIntegral 0 L 0 T (fun p ↦ -burgersHJDtPY βY YBar (feEval N lamCoeffs)
      (feEval N gamCoeffs) p * partialT (N A) p.1 p.2 + (viscousBurgersHJDtPU ν βu uBar
      (feEval N lamCoeffs) (feEval N gamCoeffs) p) ^ 2 * N A p / 2 + ν * viscousBurgersHJDtPU ν βu
      uBar (feEval N lamCoeffs) (feEval N gamCoeffs) p * partialX (N A) p.1 p.2) - ((∫ t in 0..T,
      fRight t * N A (L, t)) - (∫ t in 0..T, fLeft t * N A (0, t))) -
      (∫ x in 0..L, Y0 x * N A (x, 0)) := (rfl)

/-- Second discrete component $R_2^A(\lambda, \gamma)$ of the viscous dual Burgers–HJ residual. -/
def viscousBurgersHJDiscreteResidual2 {n : ℕ} (L T ν βY βu : ℝ) (Yl : ℝ → ℝ)
    (YBar uBar : ℝ × ℝ → ℝ) (N : Fin n → ℝ × ℝ → ℝ) (lamCoeffs gamCoeffs : Fin n → ℝ)
    (A : Fin n) : ℝ := rectIntegral 0 L 0 T (fun p ↦ -burgersHJDtPY βY YBar (feEval N lamCoeffs)
    (feEval N gamCoeffs) p * partialX (N A) p.1 p.2 - viscousBurgersHJDtPU ν βu uBar
    (feEval N lamCoeffs) (feEval N gamCoeffs) p * N A p) - (∫ t in 0..T, Yl t * N A (0, t))
theorem viscousBurgersHJDiscreteResidual2_def {n : ℕ} (L T ν βY βu : ℝ) (Yl : ℝ → ℝ)
    (YBar uBar : ℝ × ℝ → ℝ) (N : Fin n → ℝ × ℝ → ℝ) (lamCoeffs gamCoeffs : Fin n → ℝ) :
    viscousBurgersHJDiscreteResidual2 L T ν βY βu Yl YBar uBar N lamCoeffs gamCoeffs = fun A ↦
    rectIntegral 0 L 0 T (fun p ↦ -burgersHJDtPY βY YBar (feEval N lamCoeffs) (feEval N gamCoeffs)
      p * partialX (N A) p.1 p.2 - viscousBurgersHJDtPU ν βu uBar (feEval N lamCoeffs)
      (feEval N gamCoeffs) p * N A p) - (∫ t in 0..T, Yl t * N A (0, t)) := (rfl)
@[simp, grind =] theorem viscousBurgersHJDiscreteResidual2_apply {n : ℕ} (L T ν βY βu : ℝ)
    (Yl : ℝ → ℝ) (YBar uBar : ℝ × ℝ → ℝ) (N : Fin n → ℝ × ℝ → ℝ)
    (lamCoeffs gamCoeffs : Fin n → ℝ) (A : Fin n) :
    viscousBurgersHJDiscreteResidual2 L T ν βY βu Yl YBar uBar N lamCoeffs gamCoeffs A =
    rectIntegral 0 L 0 T (fun p ↦ -burgersHJDtPY βY YBar (feEval N lamCoeffs) (feEval N gamCoeffs)
      p * partialX (N A) p.1 p.2 - viscousBurgersHJDtPU ν βu uBar (feEval N lamCoeffs)
      (feEval N gamCoeffs) p * N A p) - (∫ t in 0..T, Yl t * N A (0, t)) := (rfl)

/-- Combined discrete viscous Burgers–HJ residual vector on `Fin n ⊕ Fin n`. -/
def viscousBurgersHJDiscreteResidual {n : ℕ} (L T ν βY βu : ℝ) (Y0 Yl fLeft fRight : ℝ → ℝ)
    (YBar uBar : ℝ × ℝ → ℝ) (N : Fin n → ℝ × ℝ → ℝ) (lamCoeffs gamCoeffs : Fin n → ℝ) :
    Fin n ⊕ Fin n → ℝ := Sum.elim (viscousBurgersHJDiscreteResidual1 L T ν βY βu Y0 fLeft fRight
  YBar uBar N lamCoeffs gamCoeffs) (viscousBurgersHJDiscreteResidual2 L T ν βY βu Yl YBar uBar N
  lamCoeffs gamCoeffs)
theorem viscousBurgersHJDiscreteResidual_def {n : ℕ} (L T ν βY βu : ℝ)
    (Y0 Yl fLeft fRight : ℝ → ℝ) (YBar uBar : ℝ × ℝ → ℝ) (N : Fin n → ℝ × ℝ → ℝ)
    (lamCoeffs gamCoeffs : Fin n → ℝ) : viscousBurgersHJDiscreteResidual L T ν βY βu Y0 Yl fLeft
      fRight YBar uBar N lamCoeffs gamCoeffs = Sum.elim (viscousBurgersHJDiscreteResidual1 L T ν βY
      βu Y0 fLeft fRight YBar uBar N lamCoeffs gamCoeffs) (viscousBurgersHJDiscreteResidual2 L T ν
      βY βu Yl YBar uBar N lamCoeffs gamCoeffs) := (rfl)
@[simp, grind =] theorem viscousBurgersHJDiscreteResidual_apply_inl {n : ℕ} (L T ν βY βu : ℝ)
    (Y0 Yl fLeft fRight : ℝ → ℝ) (YBar uBar : ℝ × ℝ → ℝ) (N : Fin n → ℝ × ℝ → ℝ)
    (lamCoeffs gamCoeffs : Fin n → ℝ) (A : Fin n) : viscousBurgersHJDiscreteResidual L T ν βY βu Y0
      Yl fLeft fRight YBar uBar N lamCoeffs gamCoeffs (Sum.inl A) =
    viscousBurgersHJDiscreteResidual1 L T ν βY βu Y0 fLeft fRight YBar uBar N lamCoeffs
      gamCoeffs A := (rfl)
@[simp, grind =] theorem viscousBurgersHJDiscreteResidual_apply_inr {n : ℕ} (L T ν βY βu : ℝ)
    (Y0 Yl fLeft fRight : ℝ → ℝ) (YBar uBar : ℝ × ℝ → ℝ) (N : Fin n → ℝ × ℝ → ℝ)
    (lamCoeffs gamCoeffs : Fin n → ℝ) (A : Fin n) : viscousBurgersHJDiscreteResidual L T ν βY βu Y0
      Yl fLeft fRight YBar uBar N lamCoeffs gamCoeffs (Sum.inr A) =
    viscousBurgersHJDiscreteResidual2 L T ν βY βu Yl YBar uBar N lamCoeffs gamCoeffs A := (rfl)

/-- First discrete component $R_1^A(\lambda, \gamma)$ of the inviscid dual Burgers–HJ residual. -/
def burgersHJDiscreteResidual1 {n : ℕ} (L T βY βu : ℝ) (Y0 : ℝ → ℝ) (YBar uBar : ℝ × ℝ → ℝ)
    (N : Fin n → ℝ × ℝ → ℝ) (lamCoeffs gamCoeffs : Fin n → ℝ) (A : Fin n) : ℝ := rectIntegral 0
  L 0 T (fun p ↦ -burgersHJDtPY βY YBar (feEval N lamCoeffs) (feEval N gamCoeffs) p * partialT
  (N A) p.1 p.2 + (burgersHJDtPU βu uBar (feEval N lamCoeffs) (feEval N gamCoeffs) p) ^ 2 * N A p
  / 2) - (∫ x in 0..L, Y0 x * N A (x, 0))
theorem burgersHJDiscreteResidual1_def {n : ℕ} (L T βY βu : ℝ) (Y0 : ℝ → ℝ)
    (YBar uBar : ℝ × ℝ → ℝ) (N : Fin n → ℝ × ℝ → ℝ) (lamCoeffs gamCoeffs : Fin n → ℝ) :
    burgersHJDiscreteResidual1 L T βY βu Y0 YBar uBar N lamCoeffs gamCoeffs = fun A ↦
    rectIntegral 0 L 0 T (fun p ↦ -burgersHJDtPY βY YBar (feEval N lamCoeffs) (feEval N gamCoeffs)
      p * partialT (N A) p.1 p.2 + (burgersHJDtPU βu uBar (feEval N lamCoeffs)
      (feEval N gamCoeffs) p) ^ 2 * N A p / 2) - (∫ x in 0..L, Y0 x * N A (x, 0)) := (rfl)
@[simp, grind =] theorem burgersHJDiscreteResidual1_apply {n : ℕ} (L T βY βu : ℝ) (Y0 : ℝ → ℝ)
    (YBar uBar : ℝ × ℝ → ℝ) (N : Fin n → ℝ × ℝ → ℝ) (lamCoeffs gamCoeffs : Fin n → ℝ)
    (A : Fin n) : burgersHJDiscreteResidual1 L T βY βu Y0 YBar uBar N lamCoeffs gamCoeffs A =
    rectIntegral 0 L 0 T (fun p ↦ -burgersHJDtPY βY YBar (feEval N lamCoeffs) (feEval N gamCoeffs)
      p * partialT (N A) p.1 p.2 + (burgersHJDtPU βu uBar (feEval N lamCoeffs)
      (feEval N gamCoeffs) p) ^ 2 * N A p / 2) - (∫ x in 0..L, Y0 x * N A (x, 0)) := (rfl)

/-- Second discrete component $R_2^A(\lambda, \gamma)$ of the inviscid dual Burgers–HJ residual. -/
def burgersHJDiscreteResidual2 {n : ℕ} (L T βY βu : ℝ) (Yl : ℝ → ℝ) (YBar uBar : ℝ × ℝ → ℝ)
    (N : Fin n → ℝ × ℝ → ℝ) (lamCoeffs gamCoeffs : Fin n → ℝ) (A : Fin n) : ℝ := rectIntegral 0
  L 0 T (fun p ↦ -burgersHJDtPY βY YBar (feEval N lamCoeffs) (feEval N gamCoeffs) p * partialX
  (N A) p.1 p.2 - burgersHJDtPU βu uBar (feEval N lamCoeffs) (feEval N gamCoeffs) p * N A p) -
  (∫ t in 0..T, Yl t * N A (0, t))
theorem burgersHJDiscreteResidual2_def {n : ℕ} (L T βY βu : ℝ) (Yl : ℝ → ℝ)
    (YBar uBar : ℝ × ℝ → ℝ) (N : Fin n → ℝ × ℝ → ℝ) (lamCoeffs gamCoeffs : Fin n → ℝ) :
    burgersHJDiscreteResidual2 L T βY βu Yl YBar uBar N lamCoeffs gamCoeffs = fun A ↦
    rectIntegral 0 L 0 T (fun p ↦ -burgersHJDtPY βY YBar (feEval N lamCoeffs) (feEval N gamCoeffs)
      p * partialX (N A) p.1 p.2 - burgersHJDtPU βu uBar (feEval N lamCoeffs) (feEval N gamCoeffs)
      p * N A p) - (∫ t in 0..T, Yl t * N A (0, t)) := (rfl)
@[simp, grind =] theorem burgersHJDiscreteResidual2_apply {n : ℕ} (L T βY βu : ℝ) (Yl : ℝ → ℝ)
    (YBar uBar : ℝ × ℝ → ℝ) (N : Fin n → ℝ × ℝ → ℝ) (lamCoeffs gamCoeffs : Fin n → ℝ)
    (A : Fin n) : burgersHJDiscreteResidual2 L T βY βu Yl YBar uBar N lamCoeffs gamCoeffs A =
    rectIntegral 0 L 0 T (fun p ↦ -burgersHJDtPY βY YBar (feEval N lamCoeffs) (feEval N gamCoeffs)
      p * partialX (N A) p.1 p.2 - burgersHJDtPU βu uBar (feEval N lamCoeffs) (feEval N gamCoeffs)
      p * N A p) - (∫ t in 0..T, Yl t * N A (0, t)) := (rfl)

/-- Specialization of `viscousBurgersHJDiscreteResidual1` at $\nu = 0$, $f_L = f_R = 0$. -/
theorem viscousBurgersHJDiscreteResidual1_zero_nu {n : ℕ} (L T βY βu : ℝ) (Y0 : ℝ → ℝ)
    (YBar uBar : ℝ × ℝ → ℝ) (N : Fin n → ℝ × ℝ → ℝ) (lamCoeffs gamCoeffs : Fin n → ℝ)
    (A : Fin n) :
    viscousBurgersHJDiscreteResidual1 L T 0 βY βu Y0 0 0 YBar uBar N lamCoeffs gamCoeffs A =
      burgersHJDiscreteResidual1 L T βY βu Y0 YBar uBar N lamCoeffs gamCoeffs A := by
  simp [viscousBurgersHJDiscreteResidual1_apply, burgersHJDiscreteResidual1_apply]

/-- Specialization of `viscousBurgersHJDiscreteResidual2` at $\nu = 0$. -/
theorem viscousBurgersHJDiscreteResidual2_zero_nu {n : ℕ} (L T βY βu : ℝ) (Yl : ℝ → ℝ)
    (YBar uBar : ℝ × ℝ → ℝ) (N : Fin n → ℝ × ℝ → ℝ) (lamCoeffs gamCoeffs : Fin n → ℝ)
    (A : Fin n) :
    viscousBurgersHJDiscreteResidual2 L T 0 βY βu Yl YBar uBar N lamCoeffs gamCoeffs A =
      burgersHJDiscreteResidual2 L T βY βu Yl YBar uBar N lamCoeffs gamCoeffs A := by
  simp [viscousBurgersHJDiscreteResidual2_apply, burgersHJDiscreteResidual2_apply]

/-- Block $2 \times 2$ discrete Jacobian matrix $J_\nu(\lambda, \gamma)$ of the viscous dual
Burgers–HJ formulation. -/
def viscousBurgersHJDiscreteJacobianMatrix {n : ℕ} (L T ν βY βu : ℝ) (uBar : ℝ × ℝ → ℝ)
    (N : Fin n → ℝ × ℝ → ℝ) (lamCoeffs gamCoeffs : Fin n → ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := Matrix.fromBlocks
  (Matrix.of fun A B ↦ rectIntegral 0 L 0 T (fun p ↦ -(partialT (N A) p.1 p.2 *
    partialT (N B) p.1 p.2) / βY - (viscousBurgersHJDtPU ν βu uBar (feEval N lamCoeffs)
    (feEval N gamCoeffs) p * N A p + ν * partialX (N A) p.1 p.2) * (viscousBurgersHJDtPU ν βu
    uBar (feEval N lamCoeffs) (feEval N gamCoeffs) p * N B p + ν * partialX (N B) p.1 p.2) /
    (βu + feEval N lamCoeffs p)))
  (Matrix.of fun A B ↦ rectIntegral 0 L 0 T (fun p ↦ -(partialT (N A) p.1 p.2 *
    partialX (N B) p.1 p.2) / βY + (viscousBurgersHJDtPU ν βu uBar (feEval N lamCoeffs)
    (feEval N gamCoeffs) p * N A p + ν * partialX (N A) p.1 p.2) * N B p /
    (βu + feEval N lamCoeffs p)))
  (Matrix.of fun A B ↦ rectIntegral 0 L 0 T (fun p ↦ -(partialX (N A) p.1 p.2 *
    partialT (N B) p.1 p.2) / βY + N A p * (viscousBurgersHJDtPU ν βu uBar (feEval N lamCoeffs)
    (feEval N gamCoeffs) p * N B p + ν * partialX (N B) p.1 p.2) / (βu + feEval N lamCoeffs p)))
  (Matrix.of fun A B ↦ rectIntegral 0 L 0 T (fun p ↦ -(partialX (N A) p.1 p.2 *
    partialX (N B) p.1 p.2) / βY - N A p * N B p / (βu + feEval N lamCoeffs p)))
theorem viscousBurgersHJDiscreteJacobianMatrix_def {n : ℕ} (L T ν βY βu : ℝ) (uBar : ℝ × ℝ → ℝ)
    (N : Fin n → ℝ × ℝ → ℝ) (lamCoeffs gamCoeffs : Fin n → ℝ) :
    viscousBurgersHJDiscreteJacobianMatrix L T ν βY βu uBar N lamCoeffs gamCoeffs =
      Matrix.fromBlocks (Matrix.of fun A B ↦ rectIntegral 0 L 0 T (fun p ↦ -(partialT (N A) p.1
        p.2 * partialT (N B) p.1 p.2) / βY - (viscousBurgersHJDtPU ν βu uBar (feEval N lamCoeffs)
        (feEval N gamCoeffs) p * N A p + ν * partialX (N A) p.1 p.2) * (viscousBurgersHJDtPU ν βu
        uBar (feEval N lamCoeffs) (feEval N gamCoeffs) p * N B p + ν * partialX (N B) p.1 p.2) /
        (βu + feEval N lamCoeffs p)))
      (Matrix.of fun A B ↦ rectIntegral 0 L 0 T (fun p ↦ -(partialT (N A) p.1 p.2 *
        partialX (N B) p.1 p.2) / βY + (viscousBurgersHJDtPU ν βu uBar (feEval N lamCoeffs)
        (feEval N gamCoeffs) p * N A p + ν * partialX (N A) p.1 p.2) * N B p /
        (βu + feEval N lamCoeffs p)))
      (Matrix.of fun A B ↦ rectIntegral 0 L 0 T (fun p ↦ -(partialX (N A) p.1 p.2 *
        partialT (N B) p.1 p.2) / βY + N A p * (viscousBurgersHJDtPU ν βu uBar
        (feEval N lamCoeffs) (feEval N gamCoeffs) p * N B p + ν * partialX (N B) p.1 p.2) /
        (βu + feEval N lamCoeffs p)))
      (Matrix.of fun A B ↦ rectIntegral 0 L 0 T (fun p ↦ -(partialX (N A) p.1 p.2 *
        partialX (N B) p.1 p.2) / βY - N A p * N B p / (βu + feEval N lamCoeffs p))) := (rfl)
@[simp, grind =] theorem viscousBurgersHJDiscreteJacobianMatrix_apply_inl_inl {n : ℕ} (L T ν
    βY βu : ℝ) (uBar : ℝ × ℝ → ℝ) (N : Fin n → ℝ × ℝ → ℝ) (lamCoeffs gamCoeffs : Fin n → ℝ)
    (A B : Fin n) : viscousBurgersHJDiscreteJacobianMatrix L T ν βY βu uBar N lamCoeffs gamCoeffs
      (Sum.inl A) (Sum.inl B) = rectIntegral 0 L 0 T (fun p ↦ -(partialT (N A) p.1 p.2 *
      partialT (N B) p.1 p.2) / βY - (viscousBurgersHJDtPU ν βu uBar (feEval N lamCoeffs)
      (feEval N gamCoeffs) p * N A p + ν * partialX (N A) p.1 p.2) * (viscousBurgersHJDtPU ν βu
      uBar (feEval N lamCoeffs) (feEval N gamCoeffs) p * N B p + ν * partialX (N B) p.1 p.2) /
      (βu + feEval N lamCoeffs p)) := (rfl)
@[simp, grind =] theorem viscousBurgersHJDiscreteJacobianMatrix_apply_inl_inr {n : ℕ} (L T ν
    βY βu : ℝ) (uBar : ℝ × ℝ → ℝ) (N : Fin n → ℝ × ℝ → ℝ) (lamCoeffs gamCoeffs : Fin n → ℝ)
    (A B : Fin n) : viscousBurgersHJDiscreteJacobianMatrix L T ν βY βu uBar N lamCoeffs gamCoeffs
      (Sum.inl A) (Sum.inr B) = rectIntegral 0 L 0 T (fun p ↦ -(partialT (N A) p.1 p.2 *
      partialX (N B) p.1 p.2) / βY + (viscousBurgersHJDtPU ν βu uBar (feEval N lamCoeffs)
      (feEval N gamCoeffs) p * N A p + ν * partialX (N A) p.1 p.2) * N B p /
      (βu + feEval N lamCoeffs p)) := (rfl)
@[simp, grind =] theorem viscousBurgersHJDiscreteJacobianMatrix_apply_inr_inl {n : ℕ} (L T ν
    βY βu : ℝ) (uBar : ℝ × ℝ → ℝ) (N : Fin n → ℝ × ℝ → ℝ) (lamCoeffs gamCoeffs : Fin n → ℝ)
    (A B : Fin n) : viscousBurgersHJDiscreteJacobianMatrix L T ν βY βu uBar N lamCoeffs gamCoeffs
      (Sum.inr A) (Sum.inl B) = rectIntegral 0 L 0 T (fun p ↦ -(partialX (N A) p.1 p.2 *
      partialT (N B) p.1 p.2) / βY + N A p * (viscousBurgersHJDtPU ν βu uBar (feEval N lamCoeffs)
      (feEval N gamCoeffs) p * N B p + ν * partialX (N B) p.1 p.2) /
      (βu + feEval N lamCoeffs p)) := (rfl)
@[simp, grind =] theorem viscousBurgersHJDiscreteJacobianMatrix_apply_inr_inr {n : ℕ} (L T ν
    βY βu : ℝ) (uBar : ℝ × ℝ → ℝ) (N : Fin n → ℝ × ℝ → ℝ) (lamCoeffs gamCoeffs : Fin n → ℝ)
    (A B : Fin n) : viscousBurgersHJDiscreteJacobianMatrix L T ν βY βu uBar N lamCoeffs gamCoeffs
      (Sum.inr A) (Sum.inr B) = rectIntegral 0 L 0 T (fun p ↦ -(partialX (N A) p.1 p.2 *
      partialX (N B) p.1 p.2) / βY - N A p * N B p / (βu + feEval N lamCoeffs p)) := (rfl)

/-- Block $2 \times 2$ discrete Jacobian matrix $J(\lambda, \gamma)$ of the inviscid dual
Burgers–HJ formulation ($\nu = 0$). -/
def burgersHJDiscreteJacobianMatrix {n : ℕ} (L T βY βu : ℝ) (uBar : ℝ × ℝ → ℝ)
    (N : Fin n → ℝ × ℝ → ℝ) (lamCoeffs gamCoeffs : Fin n → ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := Matrix.fromBlocks
  (Matrix.of fun A B ↦ rectIntegral 0 L 0 T (fun p ↦ -(partialT (N A) p.1 p.2 *
    partialT (N B) p.1 p.2) / βY - (burgersHJDtPU βu uBar (feEval N lamCoeffs)
    (feEval N gamCoeffs) p) ^ 2 * N A p * N B p / (βu + feEval N lamCoeffs p)))
  (Matrix.of fun A B ↦ rectIntegral 0 L 0 T (fun p ↦ -(partialT (N A) p.1 p.2 *
    partialX (N B) p.1 p.2) / βY + burgersHJDtPU βu uBar (feEval N lamCoeffs)
    (feEval N gamCoeffs) p * N A p * N B p / (βu + feEval N lamCoeffs p)))
  (Matrix.of fun A B ↦ rectIntegral 0 L 0 T (fun p ↦ -(partialX (N A) p.1 p.2 *
    partialT (N B) p.1 p.2) / βY + burgersHJDtPU βu uBar (feEval N lamCoeffs)
    (feEval N gamCoeffs) p * N A p * N B p / (βu + feEval N lamCoeffs p)))
  (Matrix.of fun A B ↦ rectIntegral 0 L 0 T (fun p ↦ -(partialX (N A) p.1 p.2 *
    partialX (N B) p.1 p.2) / βY - N A p * N B p / (βu + feEval N lamCoeffs p)))
theorem burgersHJDiscreteJacobianMatrix_def {n : ℕ} (L T βY βu : ℝ) (uBar : ℝ × ℝ → ℝ)
    (N : Fin n → ℝ × ℝ → ℝ) (lamCoeffs gamCoeffs : Fin n → ℝ) :
    burgersHJDiscreteJacobianMatrix L T βY βu uBar N lamCoeffs gamCoeffs = Matrix.fromBlocks
      (Matrix.of fun A B ↦ rectIntegral 0 L 0 T (fun p ↦ -(partialT (N A) p.1 p.2 *
        partialT (N B) p.1 p.2) / βY - (burgersHJDtPU βu uBar (feEval N lamCoeffs)
        (feEval N gamCoeffs) p) ^ 2 * N A p * N B p / (βu + feEval N lamCoeffs p)))
      (Matrix.of fun A B ↦ rectIntegral 0 L 0 T (fun p ↦ -(partialT (N A) p.1 p.2 *
        partialX (N B) p.1 p.2) / βY + burgersHJDtPU βu uBar (feEval N lamCoeffs)
        (feEval N gamCoeffs) p * N A p * N B p / (βu + feEval N lamCoeffs p)))
      (Matrix.of fun A B ↦ rectIntegral 0 L 0 T (fun p ↦ -(partialX (N A) p.1 p.2 *
        partialT (N B) p.1 p.2) / βY + burgersHJDtPU βu uBar (feEval N lamCoeffs)
        (feEval N gamCoeffs) p * N A p * N B p / (βu + feEval N lamCoeffs p)))
      (Matrix.of fun A B ↦ rectIntegral 0 L 0 T (fun p ↦ -(partialX (N A) p.1 p.2 *
        partialX (N B) p.1 p.2) / βY - N A p * N B p / (βu + feEval N lamCoeffs p))) := (rfl)
@[simp, grind =] theorem burgersHJDiscreteJacobianMatrix_apply_inl_inl {n : ℕ} (L T βY βu : ℝ)
    (uBar : ℝ × ℝ → ℝ) (N : Fin n → ℝ × ℝ → ℝ) (lamCoeffs gamCoeffs : Fin n → ℝ) (A B : Fin n) :
    burgersHJDiscreteJacobianMatrix L T βY βu uBar N lamCoeffs gamCoeffs (Sum.inl A) (Sum.inl B) =
      rectIntegral 0 L 0 T (fun p ↦ -(partialT (N A) p.1 p.2 * partialT (N B) p.1 p.2) / βY -
        (burgersHJDtPU βu uBar (feEval N lamCoeffs) (feEval N gamCoeffs) p) ^ 2 * N A p * N B p /
        (βu + feEval N lamCoeffs p)) := (rfl)
@[simp, grind =] theorem burgersHJDiscreteJacobianMatrix_apply_inl_inr {n : ℕ} (L T βY βu : ℝ)
    (uBar : ℝ × ℝ → ℝ) (N : Fin n → ℝ × ℝ → ℝ) (lamCoeffs gamCoeffs : Fin n → ℝ) (A B : Fin n) :
    burgersHJDiscreteJacobianMatrix L T βY βu uBar N lamCoeffs gamCoeffs (Sum.inl A) (Sum.inr B) =
      rectIntegral 0 L 0 T (fun p ↦ -(partialT (N A) p.1 p.2 * partialX (N B) p.1 p.2) / βY +
        burgersHJDtPU βu uBar (feEval N lamCoeffs) (feEval N gamCoeffs) p * N A p * N B p /
        (βu + feEval N lamCoeffs p)) := (rfl)
@[simp, grind =] theorem burgersHJDiscreteJacobianMatrix_apply_inr_inl {n : ℕ} (L T βY βu : ℝ)
    (uBar : ℝ × ℝ → ℝ) (N : Fin n → ℝ × ℝ → ℝ) (lamCoeffs gamCoeffs : Fin n → ℝ) (A B : Fin n) :
    burgersHJDiscreteJacobianMatrix L T βY βu uBar N lamCoeffs gamCoeffs (Sum.inr A) (Sum.inl B) =
      rectIntegral 0 L 0 T (fun p ↦ -(partialX (N A) p.1 p.2 * partialT (N B) p.1 p.2) / βY +
        burgersHJDtPU βu uBar (feEval N lamCoeffs) (feEval N gamCoeffs) p * N A p * N B p /
        (βu + feEval N lamCoeffs p)) := (rfl)
@[simp, grind =] theorem burgersHJDiscreteJacobianMatrix_apply_inr_inr {n : ℕ} (L T βY βu : ℝ)
    (uBar : ℝ × ℝ → ℝ) (N : Fin n → ℝ × ℝ → ℝ) (lamCoeffs gamCoeffs : Fin n → ℝ) (A B : Fin n) :
    burgersHJDiscreteJacobianMatrix L T βY βu uBar N lamCoeffs gamCoeffs (Sum.inr A) (Sum.inr B) =
      rectIntegral 0 L 0 T (fun p ↦ -(partialX (N A) p.1 p.2 * partialX (N B) p.1 p.2) / βY -
        N A p * N B p / (βu + feEval N lamCoeffs p)) := (rfl)

/-- Specialization of `viscousBurgersHJDiscreteJacobianMatrix` at $\nu = 0$. -/
theorem viscousBurgersHJDiscreteJacobianMatrix_zero_nu {n : ℕ} (L T βY βu : ℝ) (uBar : ℝ × ℝ → ℝ)
    (N : Fin n → ℝ × ℝ → ℝ) (lamCoeffs gamCoeffs : Fin n → ℝ) :
    viscousBurgersHJDiscreteJacobianMatrix L T 0 βY βu uBar N lamCoeffs gamCoeffs =
      burgersHJDiscreteJacobianMatrix L T βY βu uBar N lamCoeffs gamCoeffs := by
  ext (A | A) (B | B) <;> simp only [viscousBurgersHJDiscreteJacobianMatrix_apply_inl_inl,
    viscousBurgersHJDiscreteJacobianMatrix_apply_inl_inr,
    viscousBurgersHJDiscreteJacobianMatrix_apply_inr_inl,
    viscousBurgersHJDiscreteJacobianMatrix_apply_inr_inr,
    burgersHJDiscreteJacobianMatrix_apply_inl_inl, burgersHJDiscreteJacobianMatrix_apply_inl_inr,
    burgersHJDiscreteJacobianMatrix_apply_inr_inl, burgersHJDiscreteJacobianMatrix_apply_inr_inr,
    viscousBurgersHJDtPU_zero_nu, zero_mul, add_zero] <;>
    exact congr_arg (rectIntegral 0 L 0 T) (funext fun p ↦ by ring)

/-- Bilinear assembly of `viscousBurgersHJWeakResidual` on finite-element fields. -/
theorem viscousBurgersHJWeakResidual_feEval {n : ℕ} {L T ν βY βu : ℝ}
    {Y0 Yl fLeft fRight : ℝ → ℝ} {YBar uBar : ℝ × ℝ → ℝ} {N : Fin n → ℝ × ℝ → ℝ}
    {lamCoeffs gamCoeffs δlamCoeffs δgamCoeffs : Fin n → ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T)
    (hY0 : ContinuousOn Y0 (Set.Icc 0 L)) (hYl : ContinuousOn Yl (Set.Icc 0 T))
    (hfL : ContinuousOn fLeft (Set.Icc 0 T)) (hfR : ContinuousOn fRight (Set.Icc 0 T))
    (hYBar : ContinuousOn YBar (spaceTimeClosedRect 0 L T))
    (huBar : ContinuousOn uBar (spaceTimeClosedRect 0 L T))
    (hN : ∀ A : Fin n, ∀ p ∈ spaceTimeClosedRect 0 L T, ContDiffAt ℝ 1 (N A) p)
    (hgap : ∀ p ∈ spaceTimeClosedRect 0 L T, 0 < βu + feEval N lamCoeffs p) :
    viscousBurgersHJWeakResidual L T ν βY βu Y0 Yl fLeft fRight YBar uBar
        (feEval N lamCoeffs) (feEval N gamCoeffs) (feEval N δlamCoeffs) (feEval N δgamCoeffs) =
      Sum.elim δlamCoeffs δgamCoeffs ⬝ᵥ viscousBurgersHJDiscreteResidual L T ν βY βu Y0 Yl fLeft
        fRight YBar uBar N lamCoeffs gamCoeffs := by
  let YHat := burgersHJDtPY βY YBar (feEval N lamCoeffs) (feEval N gamCoeffs)
  let uHat := viscousBurgersHJDtPU ν βu uBar (feEval N lamCoeffs) (feEval N gamCoeffs)
  have hYHat := continuousOn_burgersHJDtPY (βY := βY) (lamCoeffs := lamCoeffs)
    (gamCoeffs := gamCoeffs) hYBar hN
  have huHat := continuousOn_viscousBurgersHJDtPU (ν := ν) (gamCoeffs := gamCoeffs) huBar hN hgap
  have hNp := c1_fe_basis hN
  let g1 A p := -YHat p * partialT (N A) p.1 p.2 + (uHat p) ^ 2 * N A p / 2 +
    ν * uHat p * partialX (N A) p.1 p.2
  let g2 A p := -YHat p * partialX (N A) p.1 p.2 - uHat p * N A p
  have hg1 A : ContinuousOn (g1 A) (Set.Icc 0 L ×ˢ Set.Icc 0 T) :=
    ((hYHat.neg.mul (hNp A).2.2.2.2).add (((huHat.pow 2).mul (hNp A).1).div_const 2)).add
      ((continuousOn_const.mul huHat).mul (hNp A).2.2.2.1)
  have hg2 A : ContinuousOn (g2 A) (Set.Icc 0 L ×ˢ Set.Icc 0 T) :=
    (hYHat.neg.mul (hNp A).2.2.2.1).sub (huHat.mul (hNp A).1)
  have hbulk : rectIntegral 0 L 0 T (fun p ↦ -YHat p * partialT (feEval N δlamCoeffs) p.1 p.2 +
        (uHat p) ^ 2 * feEval N δlamCoeffs p / 2 - YHat p * partialX (feEval N δgamCoeffs) p.1 p.2
        + ν * uHat p * partialX (feEval N δlamCoeffs) p.1 p.2 - uHat p * feEval N δgamCoeffs p) =
      ∑ A : Fin n, δlamCoeffs A * rectIntegral 0 L 0 T (g1 A) +
        ∑ A : Fin n, δgamCoeffs A * rectIntegral 0 L 0 T (g2 A) := by
    rw [← rectIntegral_sum_mul hL hT δlamCoeffs g1 hg1, ← rectIntegral_sum_mul hL hT δgamCoeffs g2
      hg2, ← rectIntegral_add hL hT (continuousOn_sum_mul δlamCoeffs g1 hg1)
        (continuousOn_sum_mul δgamCoeffs g2 hg2)]
    refine rectIntegral_congr hL hT fun p hp ↦ ?_
    rw [partialT_feEval N δlamCoeffs p.1 p.2 fun A ↦ (hNp A).2.2.1 p hp,
      partialX_feEval N δlamCoeffs p.1 p.2 fun A ↦ (hNp A).2.1 p hp,
      partialX_feEval N δgamCoeffs p.1 p.2 fun A ↦ (hNp A).2.1 p hp, feEval_apply, feEval_apply]
    simp_rw [Finset.mul_sum, Finset.sum_div, g1, g2, mul_add, mul_sub, neg_mul, mul_neg,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      show ∀ a b c : ℝ, a * (b * c) / 2 = b * (a * c / 2) from fun _ _ _ ↦ by ring,
      show ∀ a b c : ℝ, a * (b * c) = b * (a * c) from fun _ _ _ ↦ by ring]; ring
  rw [viscousBurgersHJWeakResidual_apply]; change rectIntegral 0 L 0 T _ - _ - _ - _ = _
  rw [hbulk, boundary_sum_mul_xconst ⟨hL, le_rfl⟩ hT δlamCoeffs fRight N hfR fun A ↦ (hNp A).1,
    boundary_sum_mul_xconst ⟨le_rfl, hL⟩ hT δlamCoeffs fLeft N hfL fun A ↦ (hNp A).1,
    boundary_sum_mul_x0 hL hT δlamCoeffs Y0 N hY0 fun A ↦ (hNp A).1,
    boundary_sum_mul_xconst ⟨le_rfl, hL⟩ hT δgamCoeffs Yl N hYl fun A ↦ (hNp A).1,
    dotProduct, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, viscousBurgersHJDiscreteResidual_apply_inl,
    viscousBurgersHJDiscreteResidual_apply_inr, viscousBurgersHJDiscreteResidual1_apply,
    viscousBurgersHJDiscreteResidual2_apply, g1, g2, YHat, uHat, mul_sub, Finset.sum_sub_distrib]
  ring

private lemma viscousHJ_jac_cont {n : ℕ} {L T ν βu : ℝ} {uBar : ℝ × ℝ → ℝ}
    {N : Fin n → ℝ × ℝ → ℝ} {lamCoeffs gamCoeffs : Fin n → ℝ}
    (huBar : ContinuousOn uBar (spaceTimeClosedRect 0 L T))
    (hN : ∀ A : Fin n, ∀ p ∈ spaceTimeClosedRect 0 L T, ContDiffAt ℝ 1 (N A) p)
    (hgap : ∀ p ∈ spaceTimeClosedRect 0 L T, 0 < βu + feEval N lamCoeffs p) :
    ContinuousOn (fun p ↦ -(1 / (βu + feEval N lamCoeffs p))) (Set.Icc 0 L ×ˢ Set.Icc 0 T) ∧
      (∀ i : Fin n ⊕ Fin n, ContinuousOn (Sum.elim (fun A p ↦ partialT (N A) p.1 p.2)
        (fun A p ↦ partialX (N A) p.1 p.2) i) (Set.Icc 0 L ×ˢ Set.Icc 0 T)) ∧
      (∀ i : Fin n ⊕ Fin n, ContinuousOn (Sum.elim (fun A p ↦ viscousBurgersHJDtPU ν βu uBar
          (feEval N lamCoeffs) (feEval N gamCoeffs) p * N A p + ν * partialX (N A) p.1 p.2)
        (fun A p ↦ -N A p) i) (Set.Icc 0 L ×ˢ Set.Icc 0 T)) := by
  have huHat := continuousOn_viscousBurgersHJDtPU (ν := ν) (gamCoeffs := gamCoeffs) huBar hN hgap
  obtain ⟨hcL, _, _, _, _⟩ := c1_slice_props_of_contDiffAt (c1_feEval lamCoeffs hN)
  rw [spaceTimeClosedRect_def] at hcL hgap; have hNp := c1_fe_basis hN
  refine ⟨(continuousOn_const.div (continuousOn_const.add hcL) fun p hp ↦ (hgap p hp).ne').neg,
    fun | .inl A => (hNp A).2.2.2.2 | .inr A => (hNp A).2.2.2.1,
    fun | .inl A => (huHat.mul (hNp A).1).add (continuousOn_const.mul (hNp A).2.2.2.1)
        | .inr A => (hNp A).1.neg⟩

private lemma viscousBurgersHJDiscreteJacobianMatrix_bilinear {n : ℕ} {L T ν βY βu : ℝ}
    {uBar : ℝ × ℝ → ℝ} {N : Fin n → ℝ × ℝ → ℝ} {lamCoeffs gamCoeffs : Fin n → ℝ}
    (hL : 0 ≤ L) (hT : 0 ≤ T) (hβY : βY ≠ 0) (huBar : ContinuousOn uBar (spaceTimeClosedRect 0 L T))
    (hN : ∀ A : Fin n, ∀ p ∈ spaceTimeClosedRect 0 L T, ContDiffAt ℝ 1 (N A) p)
    (hgap : ∀ p ∈ spaceTimeClosedRect 0 L T, 0 < βu + feEval N lamCoeffs p)
    (u v : Fin n ⊕ Fin n → ℝ) :
    let uHat := viscousBurgersHJDtPU ν βu uBar (feEval N lamCoeffs) (feEval N gamCoeffs)
    let φ : Fin n ⊕ Fin n → ℝ × ℝ → ℝ :=
      Sum.elim (fun A p ↦ partialT (N A) p.1 p.2) (fun A p ↦ partialX (N A) p.1 p.2)
    let ψ : Fin n ⊕ Fin n → ℝ × ℝ → ℝ :=
      Sum.elim (fun A p ↦ uHat p * N A p + ν * partialX (N A) p.1 p.2) (fun A p ↦ -N A p)
    u ⬝ᵥ (viscousBurgersHJDiscreteJacobianMatrix L T ν βY βu uBar N lamCoeffs gamCoeffs *ᵥ v) =
      rectIntegral 0 L 0 T (fun p ↦ -(1 / βY) * (∑ i, u i * φ i p) * (∑ j, v j * φ j p) +
        -(1 / (βu + feEval N lamCoeffs p)) * (∑ i, u i * ψ i p) * (∑ j, v j * ψ j p)) := by
  intro uHat φ ψ
  obtain ⟨hw2, hφ, hψ⟩ := viscousHJ_jac_cont (ν := ν) (gamCoeffs := gamCoeffs) huBar hN hgap
  let S := Set.Icc 0 L ×ˢ Set.Icc 0 T
  have hw1 : ContinuousOn (fun _ : ℝ × ℝ ↦ -(1 / βY)) S := continuousOn_const
  have hT1 : ContinuousOn (fun p ↦ -(1 / βY) * (∑ i, u i * φ i p) * (∑ j, v j * φ j p)) S :=
    (hw1.mul (continuousOn_sum_mul u φ hφ)).mul (continuousOn_sum_mul v φ hφ)
  have hT2 : ContinuousOn (fun p ↦
      -(1 / (βu + feEval N lamCoeffs p)) * (∑ i, u i * ψ i p) * (∑ j, v j * ψ j p)) S :=
    (hw2.mul (continuousOn_sum_mul u ψ hψ)).mul (continuousOn_sum_mul v ψ hψ)
  rw [rectIntegral_add hL hT hT1 hT2, rectIntegral_bilinear hL hT u v (fun _ ↦ -(1 / βY)) φ φ
    hw1 hφ hφ, rectIntegral_bilinear hL hT u v (fun p ↦ -(1 / (βu + feEval N lamCoeffs p))) ψ ψ
    hw2 hψ hψ]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← mul_add, ← add_mul]; refine congr_arg (u i * ·) (congr_arg (· * v j) ?_)
  have hc1 : ContinuousOn (fun p ↦ -(1 / βY) * φ i p * φ j p) S := (hw1.mul (hφ i)).mul (hφ j)
  have hc2 : ContinuousOn (fun p ↦ -(1 / (βu + feEval N lamCoeffs p)) * ψ i p * ψ j p) S :=
    (hw2.mul (hψ i)).mul (hψ j)
  rw [← rectIntegral_add hL hT hc1 hc2]; rcases i with A | A <;> rcases j with B | B <;>
    simp only [viscousBurgersHJDiscreteJacobianMatrix_apply_inl_inl,
      viscousBurgersHJDiscreteJacobianMatrix_apply_inl_inr,
      viscousBurgersHJDiscreteJacobianMatrix_apply_inr_inl,
      viscousBurgersHJDiscreteJacobianMatrix_apply_inr_inr] <;>
    exact rectIntegral_congr hL hT fun p hp ↦ by
      have hne := (hgap p (spaceTimeClosedRect_def 0 L T ▸ hp)).ne'
      simp only [φ, ψ, Sum.elim_inl, Sum.elim_inr, uHat]
      field_simp [hβY, hne]; first | done | ring

/-- Bilinear assembly of `viscousBurgersHJGateauxJacobian` on finite-element fields. -/
theorem viscousBurgersHJGateauxJacobian_feEval {n : ℕ} {L T ν βY βu : ℝ} {uBar : ℝ × ℝ → ℝ}
    {N : Fin n → ℝ × ℝ → ℝ}
    {lamCoeffs gamCoeffs δlamCoeffs δgamCoeffs dlamCoeffs dgamCoeffs : Fin n → ℝ}
    (hL : 0 ≤ L) (hT : 0 ≤ T) (hβY : βY ≠ 0) (huBar : ContinuousOn uBar (spaceTimeClosedRect 0 L T))
    (hN : ∀ A : Fin n, ∀ p ∈ spaceTimeClosedRect 0 L T, ContDiffAt ℝ 1 (N A) p)
    (hgap : ∀ p ∈ spaceTimeClosedRect 0 L T, 0 < βu + feEval N lamCoeffs p) :
    viscousBurgersHJGateauxJacobian L T ν βY βu uBar (feEval N lamCoeffs) (feEval N gamCoeffs)
        (feEval N δlamCoeffs) (feEval N δgamCoeffs) (feEval N dlamCoeffs)
        (feEval N dgamCoeffs) = Sum.elim δlamCoeffs δgamCoeffs ⬝ᵥ
      (viscousBurgersHJDiscreteJacobianMatrix L T ν βY βu uBar N lamCoeffs gamCoeffs *ᵥ
        Sum.elim dlamCoeffs dgamCoeffs) := by
  rw [viscousBurgersHJGateauxJacobian_apply,
    viscousBurgersHJDiscreteJacobianMatrix_bilinear hL hT hβY huBar hN hgap]
  have hNp := c1_fe_basis hN; refine rectIntegral_congr hL hT fun p hp ↦ ?_
  have hS1 (c1 c2 : Fin n → ℝ) : ∑ i : Fin n ⊕ Fin n, Sum.elim c1 c2 i * Sum.elim
      (fun A q ↦ partialT (N A) q.1 q.2) (fun A q ↦ partialX (N A) q.1 q.2) i p =
      partialT (feEval N c1) p.1 p.2 + partialX (feEval N c2) p.1 p.2 := by
    rw [Fintype.sum_sum_type, partialT_feEval N c1 p.1 p.2 fun A ↦ (hNp A).2.2.1 p hp,
      partialX_feEval N c2 p.1 p.2 fun A ↦ (hNp A).2.1 p hp]; rfl
  have hS2 (c1 c2 : Fin n → ℝ) : ∑ i : Fin n ⊕ Fin n, Sum.elim c1 c2 i *
      Sum.elim (fun A q ↦ viscousBurgersHJDtPU ν βu uBar (feEval N lamCoeffs)
        (feEval N gamCoeffs) q * N A q + ν * partialX (N A) q.1 q.2) (fun A q ↦ -N A q) i p =
      viscousBurgersHJDtPU ν βu uBar (feEval N lamCoeffs) (feEval N gamCoeffs) p *
        feEval N c1 p - feEval N c2 p + ν * partialX (feEval N c1) p.1 p.2 := by
    rw [Fintype.sum_sum_type, feEval_apply, feEval_apply,
      partialX_feEval N c1 p.1 p.2 fun A ↦ (hNp A).2.1 p hp]
    simp only [Sum.elim_inl, Sum.elim_inr, mul_add, mul_neg, Finset.sum_add_distrib,
      Finset.sum_neg_distrib, ← sub_eq_add_neg, Finset.mul_sum,
      show ∀ a b c : ℝ, a * (b * c) = b * (a * c) from fun _ _ _ ↦ by ring]; ring
  rw [hS1 δlamCoeffs δgamCoeffs, hS1 dlamCoeffs dgamCoeffs, hS2 δlamCoeffs δgamCoeffs,
    hS2 dlamCoeffs dgamCoeffs]; ring

/-- Symmetry of the discrete viscous dual Burgers–HJ Jacobian matrix. -/
theorem isSymm_viscousBurgersHJDiscreteJacobianMatrix {n : ℕ} (L T ν βY βu : ℝ)
    (uBar : ℝ × ℝ → ℝ) (N : Fin n → ℝ × ℝ → ℝ) (lamCoeffs gamCoeffs : Fin n → ℝ) :
    (viscousBurgersHJDiscreteJacobianMatrix L T ν βY βu uBar N lamCoeffs gamCoeffs).IsSymm := by
  ext (A | A) (B | B) <;> simp only [Matrix.transpose_apply,
    viscousBurgersHJDiscreteJacobianMatrix_apply_inl_inl,
    viscousBurgersHJDiscreteJacobianMatrix_apply_inl_inr,
    viscousBurgersHJDiscreteJacobianMatrix_apply_inr_inl,
    viscousBurgersHJDiscreteJacobianMatrix_apply_inr_inr] <;>
    exact congr_arg (rectIntegral 0 L 0 T) (funext fun p ↦ by ring)

/-- Negative semidefiniteness quadratic inequality $v^T J_\nu(\lambda, \gamma) v \le 0$ for the
discrete viscous dual Burgers–HJ Jacobian. -/
theorem dotProduct_viscousBurgersHJDiscreteJacobianMatrix_nonpos {n : ℕ} {L T ν βY βu : ℝ}
    {uBar : ℝ × ℝ → ℝ} {N : Fin n → ℝ × ℝ → ℝ} {lamCoeffs gamCoeffs : Fin n → ℝ}
    (hL : 0 ≤ L) (hT : 0 ≤ T) (hβY : 0 < βY) (huBar : ContinuousOn uBar (spaceTimeClosedRect 0 L T))
    (hN : ∀ A : Fin n, ∀ p ∈ spaceTimeClosedRect 0 L T, ContDiffAt ℝ 1 (N A) p)
    (hgap : ∀ p ∈ spaceTimeClosedRect 0 L T, 0 < βu + feEval N lamCoeffs p)
    (v : Fin n ⊕ Fin n → ℝ) :
    v ⬝ᵥ (viscousBurgersHJDiscreteJacobianMatrix L T ν βY βu uBar N lamCoeffs gamCoeffs *ᵥ v) ≤
      0 := by
  rw [viscousBurgersHJDiscreteJacobianMatrix_bilinear hL hT hβY.ne' huBar hN hgap]
  obtain ⟨hw2, hφ_i, hψ_i⟩ := viscousHJ_jac_cont (ν := ν) (gamCoeffs := gamCoeffs) huBar hN hgap
  have hφ := continuousOn_sum_mul v _ hφ_i; have hψ := continuousOn_sum_mul v _ hψ_i
  refine rectIntegral_nonpos hL hT
    (((continuousOn_const (c := -(1 / βY)).mul hφ).mul hφ).add ((hw2.mul hψ).mul hψ)) fun p hp ↦ ?_
  rw [show ∀ a1 b1 a2 b2 : ℝ, -(1 / a1) * b1 * b1 + -(1 / a2) * b2 * b2 =
      -(b1 ^ 2 / a1 + b2 ^ 2 / a2) from fun _ _ _ _ ↦ by ring]
  exact neg_nonpos.mpr (add_nonneg (div_nonneg (sq_nonneg _) hβY.le)
    (div_nonneg (sq_nonneg _) (hgap p (spaceTimeClosedRect_def 0 L T ▸ hp)).le))

/-- Positive semi-definiteness of `-viscousBurgersHJDiscreteJacobianMatrix`. -/
theorem posSemidef_neg_viscousBurgersHJDiscreteJacobianMatrix {n : ℕ} {L T ν βY βu : ℝ}
    {uBar : ℝ × ℝ → ℝ} {N : Fin n → ℝ × ℝ → ℝ} {lamCoeffs gamCoeffs : Fin n → ℝ}
    (hL : 0 ≤ L) (hT : 0 ≤ T) (hβY : 0 < βY) (huBar : ContinuousOn uBar (spaceTimeClosedRect 0 L T))
    (hN : ∀ A : Fin n, ∀ p ∈ spaceTimeClosedRect 0 L T, ContDiffAt ℝ 1 (N A) p)
    (hgap : ∀ p ∈ spaceTimeClosedRect 0 L T, 0 < βu + feEval N lamCoeffs p) :
    (-viscousBurgersHJDiscreteJacobianMatrix L T ν βY βu uBar N lamCoeffs gamCoeffs).PosSemidef :=
  neg_posSemidef_of_isSymm_nonpos
    (isSymm_viscousBurgersHJDiscreteJacobianMatrix L T ν βY βu uBar N lamCoeffs gamCoeffs)
    (dotProduct_viscousBurgersHJDiscreteJacobianMatrix_nonpos (ν := ν) (gamCoeffs := gamCoeffs)
      hL hT hβY huBar hN hgap)

end FEMDiscretization

/-! ### Active-DOF residual norm and Newton–Raphson step characterization -/

section ActiveDOFsAndNewton

/-- Maximum absolute residual $d = \max_{i \in \mathrm{active}} |R_i|$ over active DOFs
(returning $0$ when `active` is empty). -/
def activeResidualNorm {ι : Type*} (active : Finset ι) (R : ι → ℝ) : ℝ :=
  active.fold max 0 fun i ↦ |R i|
theorem activeResidualNorm_def {ι : Type*} (active : Finset ι) (R : ι → ℝ) :
    activeResidualNorm active R = active.fold max 0 fun i ↦ |R i| := (rfl)
@[simp, grind =] theorem activeResidualNorm_apply {ι : Type*} (active : Finset ι) (R : ι → ℝ) :
    activeResidualNorm active R = active.fold max 0 fun i ↦ |R i| := (rfl)

/-- Nonnegativity of `activeResidualNorm`. -/
theorem activeResidualNorm_nonneg {ι : Type*} (active : Finset ι) (R : ι → ℝ) :
    0 ≤ activeResidualNorm active R := by
  classical
  exact Finset.induction_on active (by simp) fun a s ha ih ↦ by
    rw [activeResidualNorm_apply, Finset.fold_insert ha]; exact le_max_of_le_right ih

/-- Convergence threshold equivalence: for $0 < \mathrm{tol}$,
$\max_{i \in \mathrm{active}} |R_i| < \mathrm{tol}$ iff $|R_i| < \mathrm{tol}$ for all active
degrees of freedom $i$. -/
theorem activeResidualNorm_lt_iff {ι : Type*} (active : Finset ι) (R : ι → ℝ) {tol : ℝ}
    (htol : 0 < tol) : activeResidualNorm active R < tol ↔ ∀ i ∈ active, |R i| < tol := by
  classical
  exact Finset.induction_on active (by simp [htol]) fun a s ha ih ↦ by
    rw [activeResidualNorm_apply, Finset.fold_insert ha, max_lt_iff, ← activeResidualNorm_apply, ih,
      Finset.forall_mem_insert]

/-- One Newton–Raphson correction step $J\,dD = -R$, $D_{\mathrm{next}} = D + dD$. -/
def IsNewtonUpdateStep {ι : Type*} [Fintype ι] (J : Matrix ι ι ℝ) (R D dD DNext : ι → ℝ) : Prop :=
  J *ᵥ dD = -R ∧ DNext = D + dD
theorem IsNewtonUpdateStep_def {ι : Type*} [Fintype ι] (J : Matrix ι ι ℝ) (R D dD DNext : ι → ℝ) :
    IsNewtonUpdateStep J R D dD DNext ↔ (J *ᵥ dD = -R ∧ DNext = D + dD) := (Iff.rfl)
@[simp, grind =] theorem IsNewtonUpdateStep_iff {ι : Type*} [Fintype ι] (J : Matrix ι ι ℝ)
    (R D dD DNext : ι → ℝ) :
    IsNewtonUpdateStep J R D dD DNext ↔ (J *ᵥ dD = -R ∧ DNext = D + dD) := (Iff.rfl)

/-- Every Newton–Raphson step cancels the first-order Taylor expansion $R + J\,dD = 0$. -/
theorem newtonResidual_linearization {ι : Type*} [Fintype ι] {J : Matrix ι ι ℝ}
    {R D dD DNext : ι → ℝ} (h : IsNewtonUpdateStep J R D dD DNext) : R + J *ᵥ dD = 0 := by
  rw [h.1, add_neg_cancel]

/-- Uniqueness of the Newton–Raphson increment and updated DOF vector when $J$ is invertible. -/
theorem newtonUpdate_unique_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι] {J : Matrix ι ι ℝ}
    {R D dD₁ DNext₁ dD₂ DNext₂ : ι → ℝ} (hJ : IsUnit J)
    (h1 : IsNewtonUpdateStep J R D dD₁ DNext₁) (h2 : IsNewtonUpdateStep J R D dD₂ DNext₂) :
    dD₁ = dD₂ ∧ DNext₁ = DNext₂ := by
  obtain ⟨u, rfl⟩ := hJ
  have hd : dD₁ = dD₂ := by
    simpa only [Matrix.mulVec_mulVec, ← Units.val_mul, u.inv_mul, Units.val_one,
      Matrix.one_mulVec] using congr_arg ((↑(u⁻¹) : Matrix ι ι ℝ) *ᵥ ·) (h1.1.trans h2.1.symm)
  exact ⟨hd, by rw [h1.2, h2.2, hd]⟩

end ActiveDOFsAndNewton

end Papers.arxiv_2401_08814
