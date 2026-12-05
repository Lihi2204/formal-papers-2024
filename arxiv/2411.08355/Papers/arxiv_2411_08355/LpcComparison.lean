module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neelkamal Bhuyan, Debankur Mukherjee, Adam
   Wierman, "Optimal Decentralized Smoothed Online Convex Optimization", arXiv:2411.08355 (v1),
   https://arxiv.org/abs/2411.08355. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2411_08355.LowerBounds
public import Papers.arxiv_2411_08355.LpcNeighborhoods

import PaperLib.Optimization.FirstOrder.ConvexGradient

/-!
# ACORD vs. Localized Predictive Control (LPC) and Localized Lower Bounds

This module formalizes the Localized Predictive Control (LPC) optimization subproblem, its
full-component MPC(`k`) collapse for `N ≤ r`, the `(k*, r*)`-localized online lower bounds (both
general and `L_f`-smooth), and the MPC window minimizer characterization for Section 4 of:

* Neelkamal Bhuyan, Debankur Mukherjee, and Adam Wierman, *Optimal Decentralized Smoothed Online
  Convex Optimization*, arXiv:2411.08355v1.

## Main declarations

* `lpcWindowObj`, `lpcWindowObj_def`: finite-window localized predictive control subproblem.
* `IsLpcSeq`, `isLpcSeq_def`, `isLpcSeq_iff`: LPC(`k`, `r`) trajectory predicate.
* `IsMpcSeq`, `isMpcSeq_def`, `isMpcSeq_iff`, `isLpcSeq_iff_isMpcSeq_of_le`: full-component
  MPC(`k`) trajectory predicate and exact collapse for `N ≤ r`.
* `IsKRLocalizedAlg`, `isKRLocalizedAlg_def`, `isKRLocalizedAlg_iff`: `(k*, r*)`-localized causal
  online algorithm predicate.
* `exists_kr_localized_cr_lb`, `smoothGlwLbCoeff`, `exists_kr_localized_smooth_cr_lb`:
  Goel–Lin–Wierman finite-horizon competitive ratio lower bounds for `(k*, r*)`-localized
  algorithms (including smooth `HasLipschitzGrad Lf` adversaries).

## Source correspondence

From `main.tex` (`arXiv:2411.08355v1`):

* Section `\ref{sec:lpc_comparison}` (`main.tex:296-313`, `\eqref{eqn: lpc formulation}`,
  Corollary `\ref{corr:lpc_sub_opt}`): `lpcWindowObj`, `IsLpcSeq`, `IsMpcSeq`,
  `isLpcSeq_iff_isMpcSeq_of_le`, `IsKRLocalizedAlg`, `exists_kr_localized_cr_lb`,
  `exists_kr_localized_smooth_cr_lb` (combined with the uniform-in-`T` MPC upper bound and
  `corr_lpc_sub_opt` in `Papers.arxiv_2411_08355.LpcSuboptimality`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2411_08355

/-! ### 1. LPC Optimization Subproblem and Corollary 3.7 Suboptimality -/

section LpcFormulation

/-- Windowed LPC local objective solved at round `t` by agent `i` over horizon length
`W = min k (T - t)` on variables `y : Fin (min k (T - t)) → Fin N → ℝ^d`, combining hitting costs
on `rHopBall G (r - 1) i` with switching and dissimilarity costs on `rHopBall G r i`. -/
def lpcWindowObj {T N d rDim : ℕ} {E : Type*} [Fintype E] (G : SimpleGraph (Fin N))
    (f : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (A : E → Matrix (Fin rDim) (Fin d) ℝ) (src tgt : E → Fin N) (β : ℝ) (r : ℕ)
    (i : Fin N) (t : Fin T) (k : ℕ) (prevX : Fin N → EuclideanSpace ℝ (Fin d))
    (y : Fin (min k (T - t.val)) → Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ τ : Fin (min k (T - t.val)),
    ((∑ j ∈ rHopBall G (r - 1) i, f ⟨t.val + τ.val, by omega⟩ j (y τ j)) +
      (β / 2) * ∑ e ∈ Finset.univ.filter
        (fun e ↦ src e ∈ rHopBall G r i ∧ tgt e ∈ rHopBall G r i),
        ‖(A e).toEuclideanLin (y τ (src e)) - (A e).toEuclideanLin (y τ (tgt e))‖ ^ 2 +
      ∑ j ∈ rHopBall G r i, (1 / 2 : ℝ) * ‖y τ j - prevAction y prevX τ j‖ ^ 2)

/-- Definitional unfolding of `lpcWindowObj`. -/
theorem lpcWindowObj_def {T N d rDim : ℕ} {E : Type*} [Fintype E] (G : SimpleGraph (Fin N))
    (f : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (A : E → Matrix (Fin rDim) (Fin d) ℝ) (src tgt : E → Fin N) (β : ℝ) (r : ℕ)
    (i : Fin N) (t : Fin T) (k : ℕ) (prevX : Fin N → EuclideanSpace ℝ (Fin d))
    (y : Fin (min k (T - t.val)) → Fin N → EuclideanSpace ℝ (Fin d)) :
    lpcWindowObj G f A src tgt β r i t k prevX y =
      ∑ τ : Fin (min k (T - t.val)),
        ((∑ j ∈ rHopBall G (r - 1) i, f ⟨t.val + τ.val, by omega⟩ j (y τ j)) +
          (β / 2) * ∑ e ∈ Finset.univ.filter
            (fun e ↦ src e ∈ rHopBall G r i ∧ tgt e ∈ rHopBall G r i),
            ‖(A e).toEuclideanLin (y τ (src e)) - (A e).toEuclideanLin (y τ (tgt e))‖ ^ 2 +
          ∑ j ∈ rHopBall G r i, (1 / 2 : ℝ) * ‖y τ j - prevAction y prevX τ j‖ ^ 2) := by rfl

private lemma lpcWindowObj_eq_of_le {T N d rDim : ℕ} {E : Type*} [Fintype E]
    (G : SimpleGraph (Fin N)) (f : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (A : E → Matrix (Fin rDim) (Fin d) ℝ) (src tgt : E → Fin N) (β : ℝ) {r : ℕ}
    (hr : N ≤ r) (i : Fin N) (t : Fin T) (k : ℕ)
    (prevX : Fin N → EuclideanSpace ℝ (Fin d))
    (y : Fin (min k (T - t.val)) → Fin N → EuclideanSpace ℝ (Fin d)) :
    lpcWindowObj G f A src tgt β r i t k prevX y =
      lpcWindowObj G f A src tgt β N i t k prevX y := by
  have hb1 : rHopBall G (r - 1) i = rHopBall G (N - 1) i := by
    rw [rHopBall_eq_reachable_of_pred_le G (by omega) i,
      rHopBall_eq_reachable_of_pred_le G (by omega) i]
  have hb2 : rHopBall G r i = rHopBall G N i := by
    rw [rHopBall_eq_reachable_of_pred_le G (by omega) i,
      rHopBall_eq_reachable_of_pred_le G (by omega) i]
  simp only [lpcWindowObj_def, hb1, hb2]

/-- Predicate asserting that `x` is a trajectory of LPC(`k`, `r`) on a stationary graph `G`:
at every round `t` and agent `i`, there is a minimizer `yStar` of `lpcWindowObj` supported on
`rHopBall G r i` whose initial step `yStar ⟨0, _⟩ i` equals `x t i`. -/
def IsLpcSeq {T N d rDim : ℕ} {E : Type*} [Fintype E] (G : SimpleGraph (Fin N))
    (f : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (A : E → Matrix (Fin rDim) (Fin d) ℝ) (src tgt : E → Fin N) (β : ℝ) (r k : ℕ)
    (x0 : Fin N → EuclideanSpace ℝ (Fin d))
    (x : Fin T → Fin N → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ (t : Fin T) (i : Fin N),
    ∃ yStar : Fin (min k (T - t.val)) → Fin N → EuclideanSpace ℝ (Fin d),
      (∀ τ j, j ∉ rHopBall G r i → yStar τ j = 0) ∧
      IsMinOn (lpcWindowObj G f A src tgt β r i t k (prevAction x x0 t))
        { y | ∀ τ j, j ∉ rHopBall G r i → y τ j = 0 } yStar ∧
      ∀ (hk : 0 < min k (T - t.val)), x t i = yStar ⟨0, hk⟩ i

/-- Definitional unfolding of `IsLpcSeq`. -/
theorem isLpcSeq_def {T N d rDim : ℕ} {E : Type*} [Fintype E] (G : SimpleGraph (Fin N))
    (f : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (A : E → Matrix (Fin rDim) (Fin d) ℝ) (src tgt : E → Fin N) (β : ℝ) (r k : ℕ)
    (x0 : Fin N → EuclideanSpace ℝ (Fin d))
    (x : Fin T → Fin N → EuclideanSpace ℝ (Fin d)) :
    IsLpcSeq G f A src tgt β r k x0 x =
      (∀ (t : Fin T) (i : Fin N),
        ∃ yStar : Fin (min k (T - t.val)) → Fin N → EuclideanSpace ℝ (Fin d),
          (∀ τ j, j ∉ rHopBall G r i → yStar τ j = 0) ∧
          IsMinOn (lpcWindowObj G f A src tgt β r i t k (prevAction x x0 t))
            { y | ∀ τ j, j ∉ rHopBall G r i → y τ j = 0 } yStar ∧
          ∀ (hk : 0 < min k (T - t.val)), x t i = yStar ⟨0, hk⟩ i) := by rfl

/-- Characterization of `IsLpcSeq`. -/
@[simp, grind =]
theorem isLpcSeq_iff {T N d rDim : ℕ} {E : Type*} [Fintype E] {G : SimpleGraph (Fin N)}
    {f : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {A : E → Matrix (Fin rDim) (Fin d) ℝ} {src tgt : E → Fin N} {β : ℝ} {r k : ℕ}
    {x0 : Fin N → EuclideanSpace ℝ (Fin d)}
    {x : Fin T → Fin N → EuclideanSpace ℝ (Fin d)} :
    IsLpcSeq G f A src tgt β r k x0 x ↔
      ∀ (t : Fin T) (i : Fin N),
        ∃ yStar : Fin (min k (T - t.val)) → Fin N → EuclideanSpace ℝ (Fin d),
          (∀ τ j, j ∉ rHopBall G r i → yStar τ j = 0) ∧
          IsMinOn (lpcWindowObj G f A src tgt β r i t k (prevAction x x0 t))
            { y | ∀ τ j, j ∉ rHopBall G r i → y τ j = 0 } yStar ∧
          ∀ (hk : 0 < min k (T - t.val)), x t i = yStar ⟨0, hk⟩ i := by rfl

/-- Full-component MPC(`k`) trajectory predicate obtained by setting `r = N` in `IsLpcSeq`. -/
def IsMpcSeq {T N d rDim : ℕ} {E : Type*} [Fintype E] (G : SimpleGraph (Fin N))
    (f : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (A : E → Matrix (Fin rDim) (Fin d) ℝ) (src tgt : E → Fin N) (β : ℝ) (k : ℕ)
    (x0 : Fin N → EuclideanSpace ℝ (Fin d))
    (x : Fin T → Fin N → EuclideanSpace ℝ (Fin d)) : Prop :=
  IsLpcSeq G f A src tgt β N k x0 x

/-- Definitional unfolding of `IsMpcSeq`. -/
theorem isMpcSeq_def {T N d rDim : ℕ} {E : Type*} [Fintype E] (G : SimpleGraph (Fin N))
    (f : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (A : E → Matrix (Fin rDim) (Fin d) ℝ) (src tgt : E → Fin N) (β : ℝ) (k : ℕ)
    (x0 : Fin N → EuclideanSpace ℝ (Fin d))
    (x : Fin T → Fin N → EuclideanSpace ℝ (Fin d)) :
    IsMpcSeq G f A src tgt β k x0 x = IsLpcSeq G f A src tgt β N k x0 x := by rfl

/-- Characterization of `IsMpcSeq`. -/
@[simp, grind =]
theorem isMpcSeq_iff {T N d rDim : ℕ} {E : Type*} [Fintype E] {G : SimpleGraph (Fin N)}
    {f : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {A : E → Matrix (Fin rDim) (Fin d) ℝ} {src tgt : E → Fin N} {β : ℝ} {k : ℕ}
    {x0 : Fin N → EuclideanSpace ℝ (Fin d)}
    {x : Fin T → Fin N → EuclideanSpace ℝ (Fin d)} :
    IsMpcSeq G f A src tgt β k x0 x ↔ IsLpcSeq G f A src tgt β N k x0 x := by rfl

/-- Exact collapse of LPC(`k`, `r`) to full-component MPC(`k`) whenever `N ≤ r`. -/
theorem isLpcSeq_iff_isMpcSeq_of_le {T N d rDim : ℕ} {E : Type*} [Fintype E]
    {G : SimpleGraph (Fin N)} (f : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (A : E → Matrix (Fin rDim) (Fin d) ℝ) (src tgt : E → Fin N) (β : ℝ) {r : ℕ}
    (hr : N ≤ r) (k : ℕ) (x0 : Fin N → EuclideanSpace ℝ (Fin d))
    (x : Fin T → Fin N → EuclideanSpace ℝ (Fin d)) :
    IsLpcSeq G f A src tgt β r k x0 x ↔ IsMpcSeq G f A src tgt β k x0 x := by
  have hb : ∀ i : Fin N, rHopBall G r i = rHopBall G N i := fun i ↦ by
    rw [rHopBall_eq_reachable_of_pred_le G (by omega) i,
      rHopBall_eq_reachable_of_pred_le G (by omega) i]
  have hobj : ∀ (t : Fin T) (i : Fin N),
      lpcWindowObj G f A src tgt β r i t k (prevAction x x0 t) =
        lpcWindowObj G f A src tgt β N i t k (prevAction x x0 t) := fun t i ↦ by
    funext y; exact lpcWindowObj_eq_of_le G f A src tgt β hr i t k _ y
  simp only [isLpcSeq_iff, isMpcSeq_iff, hb, hobj]

/-- `(kStar, rStar)`-localized online algorithm on a fixed graph `G` with initial state `x0`:
agent `i`'s decision at round `t` depends only on hitting costs `f τ j` for
`j ∈ rHopBall G rStar i` and `τ.val < t.val + kStar`, and edge data inside `rHopBall G rStar i`. -/
def IsKRLocalizedAlg {N d rDim : ℕ} {E : Type*} (G : SimpleGraph (Fin N)) (kStar rStar : ℕ)
    (alg : ∀ T : ℕ, (Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ) →
      (E → Matrix (Fin rDim) (Fin d) ℝ) → (E → Fin N) → (E → Fin N) →
      Fin T → Fin N → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ ⦃T : ℕ⦄ ⦃f₁ f₂ : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ⦄
    ⦃A₁ A₂ : E → Matrix (Fin rDim) (Fin d) ℝ⦄ ⦃src₁ tgt₁ src₂ tgt₂ : E → Fin N⦄
    ⦃t : Fin T⦄ ⦃i : Fin N⦄,
    (∀ (τ : Fin T) (j : Fin N), τ.val < t.val + kStar → j ∈ rHopBall G rStar i →
      f₁ τ j = f₂ τ j) →
    (∀ e : E, src₁ e ∈ rHopBall G rStar i ∧ tgt₁ e ∈ rHopBall G rStar i →
      A₁ e = A₂ e ∧ src₁ e = src₂ e ∧ tgt₁ e = tgt₂ e) →
    (∀ e : E, src₂ e ∈ rHopBall G rStar i ∧ tgt₂ e ∈ rHopBall G rStar i →
      A₁ e = A₂ e ∧ src₁ e = src₂ e ∧ tgt₁ e = tgt₂ e) →
    alg T f₁ A₁ src₁ tgt₁ t i = alg T f₂ A₂ src₂ tgt₂ t i

/-- Definitional unfolding of `IsKRLocalizedAlg`. -/
theorem isKRLocalizedAlg_def {N d rDim : ℕ} {E : Type*} (G : SimpleGraph (Fin N))
    (kStar rStar : ℕ)
    (alg : ∀ T : ℕ, (Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ) →
      (E → Matrix (Fin rDim) (Fin d) ℝ) → (E → Fin N) → (E → Fin N) →
      Fin T → Fin N → EuclideanSpace ℝ (Fin d)) :
    IsKRLocalizedAlg G kStar rStar alg =
      (∀ ⦃T : ℕ⦄ ⦃f₁ f₂ : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ⦄
        ⦃A₁ A₂ : E → Matrix (Fin rDim) (Fin d) ℝ⦄ ⦃src₁ tgt₁ src₂ tgt₂ : E → Fin N⦄
        ⦃t : Fin T⦄ ⦃i : Fin N⦄,
        (∀ (τ : Fin T) (j : Fin N), τ.val < t.val + kStar → j ∈ rHopBall G rStar i →
          f₁ τ j = f₂ τ j) →
        (∀ e : E, src₁ e ∈ rHopBall G rStar i ∧ tgt₁ e ∈ rHopBall G rStar i →
          A₁ e = A₂ e ∧ src₁ e = src₂ e ∧ tgt₁ e = tgt₂ e) →
        (∀ e : E, src₂ e ∈ rHopBall G rStar i ∧ tgt₂ e ∈ rHopBall G rStar i →
          A₁ e = A₂ e ∧ src₁ e = src₂ e ∧ tgt₁ e = tgt₂ e) →
        alg T f₁ A₁ src₁ tgt₁ t i = alg T f₂ A₂ src₂ tgt₂ t i) := by rfl

/-- Characterization of `IsKRLocalizedAlg`. -/
@[simp, grind =]
theorem isKRLocalizedAlg_iff {N d rDim : ℕ} {E : Type*} {G : SimpleGraph (Fin N)}
    {kStar rStar : ℕ}
    {alg : ∀ T : ℕ, (Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ) →
      (E → Matrix (Fin rDim) (Fin d) ℝ) → (E → Fin N) → (E → Fin N) →
      Fin T → Fin N → EuclideanSpace ℝ (Fin d)} :
    IsKRLocalizedAlg G kStar rStar alg ↔
      ∀ ⦃T : ℕ⦄ ⦃f₁ f₂ : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ⦄
        ⦃A₁ A₂ : E → Matrix (Fin rDim) (Fin d) ℝ⦄ ⦃src₁ tgt₁ src₂ tgt₂ : E → Fin N⦄
        ⦃t : Fin T⦄ ⦃i : Fin N⦄,
        (∀ (τ : Fin T) (j : Fin N), τ.val < t.val + kStar → j ∈ rHopBall G rStar i →
          f₁ τ j = f₂ τ j) →
        (∀ e : E, src₁ e ∈ rHopBall G rStar i ∧ tgt₁ e ∈ rHopBall G rStar i →
          A₁ e = A₂ e ∧ src₁ e = src₂ e ∧ tgt₁ e = tgt₂ e) →
        (∀ e : E, src₂ e ∈ rHopBall G rStar i ∧ tgt₂ e ∈ rHopBall G rStar i →
          A₁ e = A₂ e ∧ src₁ e = src₂ e ∧ tgt₁ e = tgt₂ e) →
        alg T f₁ A₁ src₁ tgt₁ t i = alg T f₂ A₂ src₂ tgt₂ t i := by rfl

private def geomSumSq (q : ℝ) (m : ℕ) : ℝ := ∑ t ∈ Finset.range m, q ^ (2 * t)

private lemma geomSumSq_pos {q : ℝ} (hq : 0 < q) {m : ℕ} (hm : 1 ≤ m) : 0 < geomSumSq q m := by
  dsimp only [geomSumSq]
  exact lt_of_lt_of_le (by positivity : 0 < q ^ (2 * 0))
    (Finset.single_le_sum (fun _ _ ↦ pow_nonneg hq.le _) (Finset.mem_range.2 hm))

private lemma geomSumSq_le_inv {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (m : ℕ) :
    geomSumSq q m ≤ 1 / (1 - q ^ 2) := by
  have h1q : 0 < 1 - q ^ 2 := sub_pos.2 (by nlinarith)
  have hid : (1 - q ^ 2) * geomSumSq q m = 1 - q ^ (2 * m) := by
    dsimp only [geomSumSq]; rw [Finset.mul_sum]
    have hterm : ∀ t : ℕ, (1 - q ^ 2) * q ^ (2 * t) = -(q ^ (2 * (t + 1)) - q ^ (2 * t)) :=
      fun t ↦ by rw [show 2 * (t + 1) = 2 * t + 2 by omega, pow_add]; ring
    simp_rw [hterm, Finset.sum_neg_distrib, Finset.sum_range_sub (fun t ↦ q ^ (2 * t)) m]
    simp only [mul_zero, pow_zero]; ring
  exact (le_div_iff₀' h1q).2 (by linarith [pow_nonneg hq0.le (2 * m)])

private lemma glwSeqCost_exact_lb {μ : ℝ} (hμ : 0 < μ) (n : ℕ) {y : ℕ → ℝ}
    (hy0 : y 0 = 0) (hyn : y (n + 1) = 1) :
    robdLambda μ / 2 +
        (robdQ μ) ^ (2 * n + 2) / (2 * robdQ μ * geomSumSq (robdQ μ) (n + 1)) ≤
      glwSeqCost μ n y := by
  set q := robdQ μ; have hq0 : 0 < q := robdQ_pos hμ
  have hg_pos : 0 < geomSumSq q (n + 1) := geomSumSq_pos hq0 (Nat.succ_pos n)
  have htel : ∑ t ∈ Finset.range (n + 1), q ^ t * (y t - q * y (t + 1)) = -q ^ (n + 1) := by
    have ht : ∀ t : ℕ, q ^ t * (y t - q * y (t + 1)) =
        -(q ^ (t + 1) * y (t + 1) - q ^ t * y t) := fun t ↦ by rw [pow_succ]; ring
    simp_rw [ht, Finset.sum_neg_distrib, Finset.sum_range_sub (fun t ↦ q ^ t * y t) (n + 1)]
    simp [hy0, hyn]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (n + 1))
    (fun t ↦ q ^ t) (fun t ↦ y t - q * y (t + 1))
  have hsum_q : ∑ t ∈ Finset.range (n + 1), (q ^ t) ^ 2 = geomSumSq q (n + 1) := by
    refine Finset.sum_congr rfl fun t _ ↦ by rw [← pow_mul, mul_comm]
  have hsq : q ^ (2 * n + 2) ≤
      geomSumSq q (n + 1) * ∑ t ∈ Finset.range (n + 1), (y t - q * y (t + 1)) ^ 2 := by
    rw [htel, neg_sq, ← pow_mul, mul_comm (n + 1) 2, hsum_q] at hcs
    simpa only [show 2 * (n + 1) = 2 * n + 2 by omega] using hcs
  have hdiv : q ^ (2 * n + 2) / (2 * q * geomSumSq q (n + 1)) ≤
      (1 / (2 * q)) * ∑ t ∈ Finset.range (n + 1), (y t - q * y (t + 1)) ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    calc q ^ (2 * n + 2) ≤ geomSumSq q (n + 1) *
          ∑ t ∈ Finset.range (n + 1), (y t - q * y (t + 1)) ^ 2 := hsq
      _ = 1 / (2 * q) * (∑ t ∈ Finset.range (n + 1), (y t - q * y (t + 1)) ^ 2) *
          (2 * q * geomSumSq q (n + 1)) := by field_simp [hq0.ne']
  rw [glwSeqCost_eq_add_sum_sq hμ n hy0 hyn]; linarith

private def optKktSeq (μ : ℝ) (k t : ℕ) : ℝ :=
  if t ≤ k + 1 then
    (geomSumSq (robdQ μ) t / geomSumSq (robdQ μ) (k + 1)) * (robdQ μ) ^ (k + 1 - t)
  else 1

private lemma glwSeqCost_optKktSeq {μ : ℝ} (hμ : 0 < μ) (k : ℕ) :
    optKktSeq μ k 0 = 0 ∧ optKktSeq μ k (k + 1) = 1 ∧
      glwSeqCost μ k (optKktSeq μ k) =
        robdLambda μ / 2 +
          (robdQ μ) ^ (2 * k + 2) / (2 * robdQ μ * geomSumSq (robdQ μ) (k + 1)) := by
  set q := robdQ μ; have hq0 : 0 < q := robdQ_pos hμ
  have hg_pos : 0 < geomSumSq q (k + 1) := geomSumSq_pos hq0 (Nat.succ_pos k)
  have h0 : optKktSeq μ k 0 = 0 := by simp [optKktSeq, geomSumSq]
  have hk1 : optKktSeq μ k (k + 1) = 1 := by
    dsimp only [optKktSeq]
    rw [ite_eq_left_iff.2 fun h ↦ absurd le_rfl h, Nat.sub_self, pow_zero, mul_one]
    exact div_self hg_pos.ne'
  refine ⟨h0, hk1, ?_⟩
  rw [glwSeqCost_eq_add_sum_sq hμ k h0 hk1]
  have hterm : ∀ t ∈ Finset.range (k + 1),
      (optKktSeq μ k t - q * optKktSeq μ k (t + 1)) ^ 2 =
        (q ^ (2 * k + 2) / (geomSumSq q (k + 1)) ^ 2) * q ^ (2 * t) := fun t ht ↦ by
    have htk : t ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 ht)
    have h1 : t ≤ k + 1 := by omega
    have h2 : t + 1 ≤ k + 1 := by omega
    have hsub : k + 1 - t = (k + 1 - (t + 1)) + 1 := by omega
    have hdiff_g : geomSumSq q t - geomSumSq q (t + 1) = -q ^ (2 * t) := by
      dsimp only [geomSumSq]; rw [Finset.sum_range_succ]; ring
    have hlin : optKktSeq μ k t - q * optKktSeq μ k (t + 1) =
        -(q ^ (k + 1 + t) / geomSumSq q (k + 1)) := by
      simp only [optKktSeq, h1, h2, ↓reduceIte, hsub, pow_succ']
      rw [show (geomSumSq q t / geomSumSq q (k + 1)) * (q * q ^ (k + 1 - (t + 1))) -
          q * ((geomSumSq q (t + 1) / geomSumSq q (k + 1)) * q ^ (k + 1 - (t + 1))) =
          ((geomSumSq q t - geomSumSq q (t + 1)) / geomSumSq q (k + 1)) *
            (q * q ^ (k + 1 - (t + 1))) by ring, hdiff_g]
      have hpow : q ^ (2 * t) * (q * q ^ (k + 1 - (t + 1))) = q ^ (k + 1 + t) := by
        rw [← pow_succ', ← pow_add]; congr 1; omega
      rw [show -q ^ (2 * t) / geomSumSq q (k + 1) * (q * q ^ (k + 1 - (t + 1))) =
        -(q ^ (2 * t) * (q * q ^ (k + 1 - (t + 1))) / geomSumSq q (k + 1)) by ring, hpow]
    rw [hlin, neg_sq, div_pow, ← pow_mul, show (k + 1 + t) * 2 = 2 * k + 2 + 2 * t by omega,
      pow_add]
    ring
  have hsum : ∑ t ∈ Finset.range (k + 1), (optKktSeq μ k t - q * optKktSeq μ k (t + 1)) ^ 2 =
      q ^ (2 * k + 2) / geomSumSq q (k + 1) := by
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    change (q ^ (2 * k + 2) / (geomSumSq q (k + 1)) ^ 2) * geomSumSq q (k + 1) = _
    field_simp [hg_pos.ne']
  rw [hsum]; dsimp only [q]; field_simp [hq0.ne', hg_pos.ne']

private lemma quad_tail_step_ge {d : ℕ} {μ' : ℝ} (hμ' : 0 < μ')
    (v u y : EuclideanSpace ℝ (Fin d)) :
    (μ' / (2 * (1 + μ'))) * ‖v - u‖ ^ 2 ≤ (μ' / 2) * ‖y - v‖ ^ 2 + (1 / 2) * ‖y - u‖ ^ 2 := by
  have htri : ‖v - u‖ ≤ ‖y - v‖ + ‖y - u‖ := calc
    ‖v - u‖ = ‖(v - y) + (y - u)‖ := by congr 1; abel
    _ ≤ ‖v - y‖ + ‖y - u‖ := norm_add_le _ _
    _ = ‖y - v‖ + ‖y - u‖ := by rw [norm_sub_rev]
  have hsq : (μ' / (2 * (1 + μ'))) * ‖v - u‖ ^ 2 ≤
      (μ' / (2 * (1 + μ'))) * (‖y - v‖ + ‖y - u‖) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) htri 2) (by positivity)
  have halg : (μ' / 2) * ‖y - v‖ ^ 2 + (1 / 2) * ‖y - u‖ ^ 2 -
      (μ' / (2 * (1 + μ'))) * (‖y - v‖ + ‖y - u‖) ^ 2 =
      (μ' * ‖y - v‖ - ‖y - u‖) ^ 2 / (2 * (1 + μ')) := by
    have h1 : (1 + μ') ≠ 0 := by linarith
    field_simp [h1]; ring
  linarith [div_nonneg (sq_nonneg (μ' * ‖y - v‖ - ‖y - u‖)) (by positivity : 0 ≤ 2 * (1 + μ'))]

private lemma scalar_glw_full_lb {d : ℕ} [NeZero d] {μ μ' : ℝ} (hμ : 0 < μ) (hμ' : 0 < μ')
    (n : ℕ) (x : Fin (n + 2) → EuclideanSpace ℝ (Fin d)) (hx0 : x 0 = 0) :
    let e₀ : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 fun j : Fin d ↦ if j = 0 then (1 : ℝ) else 0
    (1 / (1 + 1 / μ')) * (robdLambda μ / 2 +
        (robdQ μ) ^ (2 * n + 2) / (2 * robdQ μ * geomSumSq (robdQ μ) (n + 1))) ≤
      (∑ t : Fin (n + 1), (μ / 2) * ‖x ⟨t.val, by omega⟩‖ ^ 2) +
        (μ' / 2) * ‖x (Fin.last (n + 1)) - e₀‖ ^ 2 +
        ∑ t : Fin (n + 2),
          (1 / 2) * ‖x t - prevAction (fun s _ ↦ x s) (0 : Fin 1 → _) t (0 : Fin 1)‖ ^ 2 := by
  intro e₀
  have he0_norm : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single (0 : Fin d)]
      · simp [e₀]
      · intro j _ hj; simp [e₀, hj]
      · intro h0; exact False.elim (h0 (Finset.mem_univ 0))
    nlinarith [norm_nonneg e₀]
  let z : ℕ → ℝ := fun k ↦
    if k = 0 then 0
    else if hk : k - 1 < n + 2 then
      if k - 1 = n + 1 then 1 else ‖x ⟨k - 1, hk⟩‖
    else 1
  have hz0 : z 0 = 0 := rfl
  have hz1 : z 1 = 0 := by simp [z, hx0]
  have hzn2 : z (n + 2) = 1 := by simp [z]
  have hglw_tail : robdLambda μ / 2 +
        (robdQ μ) ^ (2 * n + 2) / (2 * robdQ μ * geomSumSq (robdQ μ) (n + 1)) ≤
      (∑ t ∈ Finset.range (n + 1), (μ / 2) * (z (t + 1)) ^ 2) +
        ∑ t ∈ Finset.range (n + 2), (1 / 2) * (z (t + 1) - z t) ^ 2 := by
    let y : ℕ → ℝ := fun k ↦ z (k + 1)
    have hmin_y := glwSeqCost_exact_lb hμ n hz1 hzn2 (y := y)
    have hs1 : ∑ t ∈ Finset.range (n + 1), (μ / 2) * (z (t + 1)) ^ 2 =
        ∑ t ∈ Finset.range n, (μ / 2) * (y (t + 1)) ^ 2 := by
      rw [Finset.sum_range_succ', hz1]; simp [y]
    have hs2 : ∑ t ∈ Finset.range (n + 2), (1 / 2) * (z (t + 1) - z t) ^ 2 =
        ∑ t ∈ Finset.range (n + 1), (1 / 2) * (y (t + 1) - y t) ^ 2 := by
      rw [Finset.sum_range_succ', hz0, hz1]; simp [y]
    rw [hs1, hs2, ← glwSeqCost_def]; exact hmin_y
  have hscale_le : 1 / (1 + 1 / μ') ≤ 1 :=
    div_le_one_of_le₀ (by linarith [one_div_pos.2 hμ']) (by positivity)
  have hhit_ge : (1 / (1 + 1 / μ')) * ∑ t ∈ Finset.range (n + 1), (μ / 2) * (z (t + 1)) ^ 2 ≤
      ∑ t : Fin (n + 1), (μ / 2) * ‖x ⟨t.val, by omega⟩‖ ^ 2 := by
    have hsum_z : ∑ t ∈ Finset.range (n + 1), (μ / 2) * (z (t + 1)) ^ 2 =
        ∑ t : Fin (n + 1), (μ / 2) * ‖x ⟨t.val, by omega⟩‖ ^ 2 := by
      rw [← Fin.sum_univ_eq_sum_range (fun t ↦ (μ / 2) * (z (t + 1)) ^ 2) (n + 1)]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hzt : z (t.val + 1) = ‖x ⟨t.val, by omega⟩‖ := by
        simp [z, show t.val < n + 2 by omega, show t.val ≠ n + 1 by omega]
      rw [hzt]
    rw [hsum_z]
    exact mul_le_of_le_one_left
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (div_nonneg hμ.le (by norm_num)) (sq_nonneg _))
      hscale_le
  have hsw_ge : (1 / (1 + 1 / μ')) * ∑ t ∈ Finset.range (n + 2), (1 / 2) * (z (t + 1) - z t) ^ 2 ≤
      (μ' / 2) * ‖x (Fin.last (n + 1)) - e₀‖ ^ 2 + ∑ t : Fin (n + 2),
        (1 / 2) * ‖x t - prevAction (fun s _ ↦ x s) (0 : Fin 1 → _) t (0 : Fin 1)‖ ^ 2 := by
    let sw : ℕ → ℝ := fun t ↦ if ht : t < n + 2 then (1 / 2 : ℝ) *
      ‖x ⟨t, ht⟩ - prevAction (fun s _ ↦ x s) (0 : Fin 1 → _) ⟨t, ht⟩ (0 : Fin 1)‖ ^ 2 else 0
    have hsum_univ : ∑ t : Fin (n + 2), (1 / 2 : ℝ) *
          ‖x t - prevAction (fun s _ ↦ x s) (0 : Fin 1 → _) t (0 : Fin 1)‖ ^ 2 =
        (∑ t ∈ Finset.range (n + 1), sw t) + sw (n + 1) := by
      rw [← Finset.sum_range_succ sw (n + 1), ← Fin.sum_univ_eq_sum_range sw (n + 2)]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      dsimp only [sw]; simp only [t.isLt, ↓reduceDIte]
    have hprefix : (1 / (1 + 1 / μ')) *
          ∑ t ∈ Finset.range (n + 1), (1 / 2 : ℝ) * (z (t + 1) - z t) ^ 2 ≤
        ∑ t ∈ Finset.range (n + 1), sw t := by
      refine (mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (by norm_num) (sq_nonneg _)) hscale_le).trans
        (Finset.sum_le_sum fun t ht ↦ ?_)
      have ht1 : t < n + 1 := Finset.mem_range.1 ht
      have hlt_cur : t < n + 2 := by omega
      have hne_cur : t ≠ n + 1 := by omega
      have hz_cur : z (t + 1) = ‖x ⟨t, hlt_cur⟩‖ := by simp [z, hlt_cur, hne_cur]
      have hz_prev :
          z t = ‖prevAction (fun s _ ↦ x s) (0 : Fin 1 → _) ⟨t, hlt_cur⟩ (0 : Fin 1)‖ := by
        by_cases ht0 : t = 0
        · subst ht0; simp [hz0, prevAction_def]
        · have ht_lt : t - 1 < n + 2 := by omega
          have ht_ne : t - 1 ≠ n + 1 := by omega
          dsimp only [z]
          simp only [ht0, ht_lt, ht_ne, ↓reduceIte, ↓reduceDIte, prevAction_def]
      have htri : |z (t + 1) - z t| ≤ ‖x ⟨t, hlt_cur⟩ -
          prevAction (fun s _ ↦ x s) (0 : Fin 1 → _) ⟨t, hlt_cur⟩ (0 : Fin 1)‖ := by
        rw [hz_cur, hz_prev]; exact abs_norm_sub_norm_le _ _
      simp only [sw, hlt_cur, ↓reduceDIte]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) htri 2
    have hlast : (1 / (1 + 1 / μ')) * ((1 / 2 : ℝ) * (z (n + 2) - z (n + 1)) ^ 2) ≤
        (μ' / 2) * ‖x (Fin.last (n + 1)) - e₀‖ ^ 2 + sw (n + 1) := by
      have hprev_eq : prevAction (fun s _ ↦ x s) (0 : Fin 1 → _) (Fin.last (n + 1)) (0 : Fin 1) =
          x ⟨n, by omega⟩ := by
        rw [prevAction_def]; simp [Fin.last]
      have hz_n1 : z (n + 1) = ‖x ⟨n, by omega⟩‖ := by simp [z]
      have htri : |1 - z (n + 1)| ≤ ‖e₀ -
          prevAction (fun s _ ↦ x s) (0 : Fin 1 → _) (Fin.last (n + 1)) (0 : Fin 1)‖ := by
        have h1 := abs_norm_sub_norm_le e₀ (x ⟨n, by omega⟩)
        rw [he0_norm, ← hz_n1] at h1
        rwa [hprev_eq]
      have hdiff_le : (1 - z (n + 1)) ^ 2 ≤ ‖e₀ -
          prevAction (fun s _ ↦ x s) (0 : Fin 1 → _) (Fin.last (n + 1)) (0 : Fin 1)‖ ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) htri 2
      have hcoef : (1 / (1 + 1 / μ')) * (1 / 2 : ℝ) = μ' / (2 * (1 + μ')) := by
        field_simp [hμ'.ne']; ring
      have hsw_n1 : sw (n + 1) = (1 / 2 : ℝ) * ‖x (Fin.last (n + 1)) -
          prevAction (fun s _ ↦ x s) (0 : Fin 1 → _) (Fin.last (n + 1)) (0 : Fin 1)‖ ^ 2 := by
        simp [sw, Fin.last]
      rw [hzn2, ← mul_assoc, hcoef, hsw_n1]
      exact (mul_le_mul_of_nonneg_left hdiff_le (by positivity)).trans (quad_tail_step_ge hμ' e₀
        (prevAction (fun s _ ↦ x s) (0 : Fin 1 → _) (Fin.last (n + 1)) (0 : Fin 1)) _)
    rw [Finset.sum_range_succ _ (n + 1), mul_add, hsum_univ]; linarith
  have hglw_mul := mul_le_mul_of_nonneg_left hglw_tail (by positivity : 0 ≤ 1 / (1 + 1 / μ'))
  rw [mul_add] at hglw_mul; linarith

private lemma quad_strongConvex {d : ℕ} {μ c : ℝ} (hμc : μ ≤ c) (v : EuclideanSpace ℝ (Fin d)) :
    StrongConvexOn Set.univ μ (fun y : EuclideanSpace ℝ (Fin d) ↦ (c / 2) * ‖y - v‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩; simp only [smul_eq_mul]
  have h1 : (a • x + b • y) - v = a • (x - v) + b • (y - v) := calc
    (a • x + b • y) - v = a • x + b • y - (a + b) • v := by rw [hab, one_smul]
    _ = a • (x - v) + b • (y - v) := by rw [add_smul]; module
  have h2 : x - y = (x - v) - (y - v) := by module
  have hnorm_id : ∀ p q : EuclideanSpace ℝ (Fin d),
      ‖a • p + b • q‖ ^ 2 = a * ‖p‖ ^ 2 + b * ‖q‖ ^ 2 - a * b * ‖p - q‖ ^ 2 := fun p q ↦ by
    rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left,
      inner_smul_right]; simp only [mul_pow, Real.norm_eq_abs, sq_abs]
    obtain rfl := eq_sub_of_add_eq hab; ring
  rw [h1, hnorm_id (x - v) (y - v), ← h2]
  linarith [mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (by linarith : μ / 2 ≤ c / 2) (sq_nonneg ‖x - y‖))
    (mul_nonneg ha hb)]

private lemma glw_ratio_ge_one_add {μ μ' : ℝ} (hμ : 0 < μ) (kStar : ℕ) (hk : 1 ≤ kStar)
    (hμ' : 4 * robdQ μ * (robdLambda μ + 1) /
      ((1 - (robdQ μ) ^ 2) ^ 2 * (robdQ μ) ^ (2 * kStar)) ≤ μ') :
    let q := robdQ μ; let lam := robdLambda μ; let n := kStar - 1
    let lb := lam / 2 + q ^ (2 * n + 2) / (2 * q * geomSumSq q (n + 1))
    let ub := lam / 2 + q ^ (2 * kStar + 2) / (2 * q * geomSumSq q (kStar + 1))
    1 + ((1 - q ^ 2) ^ 2 / (4 * q * (lam + 1))) * q ^ (2 * kStar) ≤
      (1 / (1 + 1 / μ')) * lb / ub := by
  intro q lam n lb ub
  have hq0 : 0 < q := robdQ_pos hμ; have hq1 : q < 1 := robdQ_lt_one hμ
  have hlam0 : 0 < lam := robdLambda_pos hμ
  have hq2 : 0 < 1 - q ^ 2 := sub_pos.2 (by nlinarith)
  have hg1_pos : 0 < geomSumSq q (n + 1) := geomSumSq_pos hq0 (Nat.succ_pos n)
  have hg2_pos : 0 < geomSumSq q (kStar + 1) := geomSumSq_pos hq0 (Nat.succ_pos kStar)
  have hg_le : geomSumSq q (n + 1) ≤ geomSumSq q (kStar + 1) := by
    rw [show n + 1 = kStar by omega]; dsimp only [geomSumSq]
    rw [Finset.sum_range_succ]; linarith [pow_nonneg hq0.le (2 * kStar)]
  have hg2_le_inv : geomSumSq q (kStar + 1) ≤ 1 / (1 - q ^ 2) :=
    geomSumSq_le_inv hq0 hq1 (kStar + 1)
  have h2n2 : 2 * n + 2 = 2 * kStar := by omega
  have h2k2 : q ^ (2 * kStar + 2) = q ^ 2 * q ^ (2 * kStar) := by rw [pow_add]; ring
  have hdiff_c : ((1 - q ^ 2) ^ 2 / (2 * q)) * q ^ (2 * kStar) ≤ lb - ub := by
    have hsub : q ^ (2 * n + 2) / (2 * q * geomSumSq q (n + 1)) -
          q ^ (2 * kStar + 2) / (2 * q * geomSumSq q (kStar + 1)) ≥
        ((1 - q ^ 2) * q ^ (2 * kStar)) / (2 * q * geomSumSq q (kStar + 1)) := by
      have h1 : q ^ (2 * n + 2) / (2 * q * geomSumSq q (n + 1)) ≥
          q ^ (2 * kStar) / (2 * q * geomSumSq q (kStar + 1)) := by
        rw [h2n2]
        exact div_le_div_of_nonneg_left (pow_nonneg hq0.le _) (by positivity)
          (mul_le_mul_of_nonneg_left hg_le (by positivity))
      linarith [show q ^ (2 * kStar) / (2 * q * geomSumSq q (kStar + 1)) -
        q ^ (2 * kStar + 2) / (2 * q * geomSumSq q (kStar + 1)) =
        ((1 - q ^ 2) * q ^ (2 * kStar)) / (2 * q * geomSumSq q (kStar + 1)) by
        rw [h2k2]; ring]
    have hgeo : ((1 - q ^ 2) ^ 2 / (2 * q)) * q ^ (2 * kStar) ≤
        ((1 - q ^ 2) * q ^ (2 * kStar)) / (2 * q * geomSumSq q (kStar + 1)) := by
      rw [show ((1 - q ^ 2) ^ 2 / (2 * q)) * q ^ (2 * kStar) =
        ((1 - q ^ 2) * q ^ (2 * kStar)) / (2 * q * (1 / (1 - q ^ 2))) by
        field_simp [hq0.ne', hq2.ne']]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hg2_le_inv (by positivity))
    dsimp only [lb, ub]; linarith
  have hden_pos : 0 < ub := by dsimp only [ub]; positivity
  have hden_le : ub ≤ (lam + 1) / 2 := by
    have hg2_ge1 : 1 ≤ geomSumSq q (kStar + 1) := by
      dsimp only [geomSumSq]
      have h0 := Finset.single_le_sum (f := fun t ↦ q ^ (2 * t)) (fun _ _ ↦ pow_nonneg hq0.le _)
        (Finset.mem_range.2 (Nat.succ_pos kStar))
      simpa only [mul_zero, pow_zero] using h0
    have hq_le1 : q ^ (2 * kStar + 1) ≤ 1 := pow_le_one₀ hq0.le hq1.le
    have hfrac : q ^ (2 * kStar + 2) / (2 * q * geomSumSq q (kStar + 1)) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      calc q ^ (2 * kStar + 2) = q * q ^ (2 * kStar + 1) := by rw [pow_succ']
        _ ≤ q * 1 := mul_le_mul_of_nonneg_left hq_le1 hq0.le
        _ ≤ (1 / 2) * (2 * q * geomSumSq q (kStar + 1)) := by nlinarith
    dsimp only [ub]; linarith
  let μ0 : ℝ := 4 * q * (lam + 1) / ((1 - q ^ 2) ^ 2 * q ^ (2 * kStar))
  have hμ0_pos : 0 < μ0 := by dsimp only [μ0]; positivity
  have hμ'_pos : 0 < μ' := hμ0_pos.trans_le hμ'
  have hden_le_one : ub / μ' ≤ ((1 - q ^ 2) ^ 2 / (8 * q)) * q ^ (2 * kStar) := calc
    ub / μ' ≤ ub / μ0 := div_le_div_of_nonneg_left hden_pos.le hμ0_pos hμ'
    _ ≤ ((lam + 1) / 2) / μ0 := div_le_div_of_nonneg_right hden_le hμ0_pos.le
    _ = ((1 - q ^ 2) ^ 2 / (8 * q)) * q ^ (2 * kStar) := by
      dsimp only [μ0]; field_simp [hq2.ne', hq0.ne', (add_pos hlam0 one_pos).ne']; ring
  have hμ0_ge1 : 1 ≤ μ0 := by
    dsimp only [μ0]; rw [le_div_iff₀ (by positivity)]
    have h1 : (1 - q ^ 2) ^ 2 ≤ 1 := by nlinarith
    have h2 : q ^ (2 * kStar) ≤ q := by
      simpa only [pow_one] using pow_le_pow_of_le_one hq0.le hq1.le (by omega : 1 ≤ 2 * kStar)
    have h3 : (1 - q ^ 2) ^ 2 * q ^ (2 * kStar) ≤ q :=
      calc (1 - q ^ 2) ^ 2 * q ^ (2 * kStar) ≤ 1 * q :=
          mul_le_mul h1 h2 (pow_nonneg hq0.le _) (by norm_num)
        _ = q := one_mul q
    nlinarith [mul_le_mul_of_nonneg_left (by linarith : 4 * (lam + 1) ≥ 4) hq0.le]
  have hmu'_ge : 1 / 2 ≤ 1 / (1 + 1 / μ') := by
    have : 1 / μ' ≤ 1 := div_le_one_of_le₀ (hμ0_ge1.trans hμ') hμ'_pos.le
    rw [le_div_iff₀ (by positivity)]; linarith
  have hnum_ge : ((3 * (1 - q ^ 2) ^ 2 / (8 * q)) * q ^ (2 * kStar)) / (1 + 1 / μ') ≤
      (1 / (1 + 1 / μ')) * lb - ub := by
    have hid : (1 / (1 + 1 / μ')) * lb - ub = (lb - ub - ub / μ') / (1 + 1 / μ') := by
      have h1 : 1 + 1 / μ' ≠ 0 := by positivity
      field_simp [h1, hμ'_pos.ne']; ring
    have hsub : (3 * (1 - q ^ 2) ^ 2 / (8 * q)) * q ^ (2 * kStar) ≤ lb - ub - ub / μ' := by
      have hsub_eq : (3 * (1 - q ^ 2) ^ 2 / (8 * q)) * q ^ (2 * kStar) =
          ((1 - q ^ 2) ^ 2 / (2 * q)) * q ^ (2 * kStar) -
            ((1 - q ^ 2) ^ 2 / (8 * q)) * q ^ (2 * kStar) := by ring
      linarith
    rw [hid]; exact div_le_div_of_nonneg_right hsub (by positivity)
  have hnum_ge2 : (3 * (1 - q ^ 2) ^ 2 / (16 * q)) * q ^ (2 * kStar) ≤
      (1 / (1 + 1 / μ')) * lb - ub := calc
    (3 * (1 - q ^ 2) ^ 2 / (16 * q)) * q ^ (2 * kStar) =
        (1 / 2) * ((3 * (1 - q ^ 2) ^ 2 / (8 * q)) * q ^ (2 * kStar)) := by ring
    _ ≤ (1 / (1 + 1 / μ')) * ((3 * (1 - q ^ 2) ^ 2 / (8 * q)) * q ^ (2 * kStar)) :=
      mul_le_mul_of_nonneg_right hmu'_ge (by positivity)
    _ = ((3 * (1 - q ^ 2) ^ 2 / (8 * q)) * q ^ (2 * kStar)) / (1 + 1 / μ') := by ring
    _ ≤ (1 / (1 + 1 / μ')) * lb - ub := hnum_ge
  have hdiv : ((3 * (1 - q ^ 2) ^ 2 / (16 * q)) * q ^ (2 * kStar)) / ((lam + 1) / 2) ≤
      ((1 / (1 + 1 / μ')) * lb - ub) / ub :=
    (div_le_div_of_nonneg_left (by positivity) hden_pos hden_le).trans
      (div_le_div_of_nonneg_right hnum_ge2 hden_pos.le)
  have hsplit : (1 / (1 + 1 / μ')) * lb / ub = 1 + ((1 / (1 + 1 / μ')) * lb - ub) / ub := by
    field_simp [hden_pos.ne']; ring
  have h38 : ((1 - q ^ 2) ^ 2 / (4 * q * (lam + 1))) * q ^ (2 * kStar) ≤
      ((3 * (1 - q ^ 2) ^ 2 / (16 * q)) * q ^ (2 * kStar)) / ((lam + 1) / 2) := by
    have hlam_p : 0 < lam + 1 := by linarith
    rw [show ((3 * (1 - q ^ 2) ^ 2 / (16 * q)) * q ^ (2 * kStar)) / ((lam + 1) / 2) =
      (3 / 2 : ℝ) * (((1 - q ^ 2) ^ 2 / (4 * q * (lam + 1))) * q ^ (2 * kStar)) by
      field_simp [hq0.ne', hlam_p.ne']; ring]
    linarith [show 0 ≤ ((1 - q ^ 2) ^ 2 / (4 * q * (lam + 1))) * q ^ (2 * kStar) by positivity]
  rw [hsplit]; linarith

/-- Lower bound for any `(kStar, rStar)`-localized causal online algorithm on a stationary graph
`G` with `kStar ≥ 1`, `N ≥ 1`, `d ≥ 1`, `μ > 0`, and `β ≥ 0`: if `alg` achieves multiplicative
competitive ratio `c` across all `μ`-strongly convex quadratic hitting-cost instances, then
`1 + (1 - (robdQ μ) ^ 2) ^ 2 / (4 * robdQ μ * (robdLambda μ + 1)) * (robdQ μ) ^ (2 * kStar) ≤ c`.
-/
theorem exists_kr_localized_cr_lb {N d rDim kStar rStar : ℕ} [NeZero N] [NeZero d]
    (hk : 1 ≤ kStar) {E : Type*} [Fintype E] (G : SimpleGraph (Fin N))
    (A : E → Matrix (Fin rDim) (Fin d) ℝ) (src tgt : E → Fin N) {μ β c : ℝ} (hμ : 0 < μ)
    (hβ : 0 ≤ β)
    (alg : ∀ T : ℕ, (Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ) →
      (E → Matrix (Fin rDim) (Fin d) ℝ) → (E → Fin N) → (E → Fin N) →
      Fin T → Fin N → EuclideanSpace ℝ (Fin d))
    (hloc : IsKRLocalizedAlg G kStar rStar alg)
    (hc_bound : ∀ (T : ℕ) (f : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ),
      (∀ t i, StrongConvexOn Set.univ μ (f t i)) → (∀ t i y, 0 ≤ f t i y) →
      totalCost f (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) β 0 (alg T f A src tgt) ≤
        c * optTotalCost f (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) β 0) :
    1 + (1 - (robdQ μ) ^ 2) ^ 2 / (4 * robdQ μ * (robdLambda μ + 1)) * (robdQ μ) ^ (2 * kStar) ≤
      c := by
  let q := robdQ μ; let lam := robdLambda μ; let n := kStar - 1
  let e₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun j : Fin d ↦ if j = 0 then (1 : ℝ) else 0
  have he0_norm : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single (0 : Fin d)]
      · simp [e₀]
      · intro j _ hj; simp [e₀, hj]
      · intro h0; exact False.elim (h0 (Finset.mem_univ 0))
    nlinarith [norm_nonneg e₀]
  let μ' : ℝ := max μ (4 * q * (lam + 1) / ((1 - q ^ 2) ^ 2 * q ^ (2 * kStar)))
  have hμ'_ge_μ : μ ≤ μ' := le_max_left _ _
  have hμ'_ge_thresh : 4 * q * (lam + 1) / ((1 - q ^ 2) ^ 2 * q ^ (2 * kStar)) ≤ μ' :=
    le_max_right _ _
  have hμ'_pos : 0 < μ' := hμ.trans_le hμ'_ge_μ
  let fA : Fin (n + 2) → Fin N → EuclideanSpace ℝ (Fin d) → ℝ := fun _ _ y ↦ (μ / 2) * ‖y‖ ^ 2
  have hfA_sc : ∀ t i, StrongConvexOn Set.univ μ (fA t i) := fun _ _ ↦ by
    simpa only [sub_zero] using quad_strongConvex le_rfl 0
  have hfA_nn : ∀ t i y, 0 ≤ fA t i y := fun _ _ _ ↦
    mul_nonneg (div_nonneg hμ.le (by norm_num)) (sq_nonneg _)
  have hoptA : optTotalCost fA (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) β 0 = 0 := by
    refine le_antisymm ?_ (optTotalCost_nonneg hfA_nn _ _ _ hβ 0)
    have h0 : totalCost fA (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) β 0 0 = 0 := by
      rw [totalCost_def]; refine Finset.sum_eq_zero fun t _ ↦ ?_
      have hp : prevAction (0 : Fin (n + 2) → Fin N → EuclideanSpace ℝ (Fin d)) 0 t = 0 := by
        simp only [prevAction_def, Pi.zero_apply, ite_self]
      have h0t : (0 : Fin (n + 2) → Fin N → EuclideanSpace ℝ (Fin d)) t = 0 := rfl
      have hc0 : (0 : Fin N → EuclideanSpace ℝ (Fin d)) = fun _ ↦ 0 := rfl
      rw [hp, h0t, roundSwitchingCost_self, roundHittingPlusDissim_def, hc0,
        roundDissimCost_const]
      simp [fA]
    exact h0 ▸ optTotalCost_le_totalCost (bddBelow_range_totalCost hfA_nn _ _ _ hβ 0) 0
  have halgA_zero : totalCost fA (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) β 0
      (alg (n + 2) fA A src tgt) = 0 := by
    have hle := hc_bound (n + 2) fA hfA_sc hfA_nn
    rw [hoptA, mul_zero] at hle
    exact le_antisymm hle (totalCost_nonneg hfA_nn _ _ _ hβ 0 _)
  have hxA0 : ∀ i : Fin N, alg (n + 2) fA A src tgt 0 i = 0 := fun i ↦ by
    have h0_le : fA 0 i (alg (n + 2) fA A src tgt 0 i) ≤ 0 := by
      have hterm := Finset.single_le_sum (f := fun t ↦
          roundHittingPlusDissim (fA t) A src tgt β (alg (n + 2) fA A src tgt t) +
            roundSwitchingCost (prevAction (alg (n + 2) fA A src tgt) 0 t)
              (alg (n + 2) fA A src tgt t))
        (fun t _ ↦ add_nonneg (roundHittingPlusDissim_nonneg (hfA_nn t) hβ _)
          (roundSwitchingCost_nonneg _ _)) (Finset.mem_univ (0 : Fin (n + 2)))
      have hi_le : fA 0 i (alg (n + 2) fA A src tgt 0 i) ≤
          roundHittingPlusDissim (fA 0) A src tgt β (alg (n + 2) fA A src tgt 0) := by
        rw [roundHittingPlusDissim_def]
        exact (Finset.single_le_sum (fun j _ ↦ hfA_nn 0 j _) (Finset.mem_univ i)).trans
          (le_add_of_nonneg_right (roundDissimCost_nonneg hβ _))
      rw [totalCost_def] at halgA_zero
      linarith [roundSwitchingCost_nonneg (prevAction (alg (n + 2) fA A src tgt) 0 0)
        (alg (n + 2) fA A src tgt 0)]
    have hsq : ‖alg (n + 2) fA A src tgt 0 i‖ ^ 2 ≤ 0 :=
      nonpos_of_mul_nonpos_right h0_le (by positivity)
    exact norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hsq (sq_nonneg _)))
  let fB : Fin (n + 2) → Fin N → EuclideanSpace ℝ (Fin d) → ℝ := fun t _ y ↦
    if t.val = n + 1 then (μ' / 2) * ‖y - e₀‖ ^ 2 else (μ / 2) * ‖y‖ ^ 2
  have hfB_sc : ∀ t i, StrongConvexOn Set.univ μ (fB t i) := fun t _ ↦ by
    by_cases ht : t.val = n + 1
    · simp only [fB, ht, ↓reduceIte]; exact quad_strongConvex hμ'_ge_μ e₀
    · simp only [fB, ht, ↓reduceIte]; simpa only [sub_zero] using quad_strongConvex le_rfl 0
  have hfB_nn : ∀ t i y, 0 ≤ fB t i y := fun t _ y ↦ by
    by_cases ht : t.val = n + 1
    · simp only [fB, ht, ↓reduceIte]; positivity
    · simp only [fB, ht, ↓reduceIte]
      exact mul_nonneg (div_nonneg hμ.le (by norm_num)) (sq_nonneg _)
  have hxB0 : ∀ i : Fin N, alg (n + 2) fB A src tgt 0 i = 0 := fun i ↦ by
    have hagree : alg (n + 2) fB A src tgt 0 i = alg (n + 2) fA A src tgt 0 i := by
      refine hloc (fun τ j hτ _ ↦ ?_) (fun _ _ ↦ ⟨rfl, rfl, rfl⟩) (fun _ _ ↦ ⟨rfl, rfl, rfl⟩)
      have hτ_ne : τ.val ≠ n + 1 := by simp only [Fin.val_zero, zero_add] at hτ; omega
      simp only [fB, fA, hτ_ne, ↓reduceIte]
    rw [hagree, hxA0 i]
  let xB := alg (n + 2) fB A src tgt
  let lb : ℝ := lam / 2 + q ^ (2 * n + 2) / (2 * q * geomSumSq q (n + 1))
  let ub : ℝ := lam / 2 + q ^ (2 * kStar + 2) / (2 * q * geomSumSq q (kStar + 1))
  have hcostB_ge : (N : ℝ) * ((1 / (1 + 1 / μ')) * lb) ≤
      totalCost fB (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) β 0 xB := by
    rw [totalCost_def]
    have hsum_drop : ∑ t : Fin (n + 2), (∑ i : Fin N, (fB t i (xB t i) +
          (1 / 2 : ℝ) * ‖xB t i - prevAction xB 0 t i‖ ^ 2)) ≤
        ∑ t : Fin (n + 2), (roundHittingPlusDissim (fB t) A src tgt β (xB t) +
          roundSwitchingCost (prevAction xB 0 t) (xB t)) :=
      Finset.sum_le_sum fun t _ ↦ by
        rw [roundHittingPlusDissim_def, roundSwitchingCost_def, Finset.sum_add_distrib]
        linarith [roundDissimCost_nonneg hβ (xB t) (A := A) (src := src) (tgt := tgt)]
    have hagent_ge : ∀ i : Fin N, (1 / (1 + 1 / μ')) * lb ≤
        (∑ t : Fin (n + 2), fB t i (xB t i)) +
          ∑ t : Fin (n + 2), (1 / 2 : ℝ) * ‖xB t i - prevAction xB 0 t i‖ ^ 2 := fun i ↦ by
      have hlb := scalar_glw_full_lb hμ hμ'_pos n (fun t ↦ xB t i) (hxB0 i)
      have hfB_split : ∑ t : Fin (n + 2), fB t i (xB t i) =
          (∑ t : Fin (n + 1), (μ / 2) * ‖xB ⟨t.val, by omega⟩ i‖ ^ 2) +
            (μ' / 2) * ‖xB (Fin.last (n + 1)) i - e₀‖ ^ 2 := by
        rw [Fin.sum_univ_castSucc]
        congr 1
        · refine Finset.sum_congr rfl fun t _ ↦ ?_
          have hne : t.castSucc.val ≠ n + 1 := by rw [Fin.val_castSucc]; exact Nat.ne_of_lt t.isLt
          dsimp only [fB]; rw [ite_eq_right_iff.2 fun h ↦ absurd h hne]; rfl
        · simp [fB, Fin.last]
      have hsw_eq : ∑ t : Fin (n + 2), (1 / 2 : ℝ) * ‖xB t i - prevAction xB 0 t i‖ ^ 2 =
          ∑ t : Fin (n + 2), (1 / 2 : ℝ) *
            ‖xB t i - prevAction (fun s _ ↦ xB s i) (0 : Fin 1 → _) t (0 : Fin 1)‖ ^ 2 :=
        Finset.sum_congr rfl fun t _ ↦ by by_cases ht0 : t.val = 0 <;> simp [prevAction_def, ht0]
      rw [hfB_split, hsw_eq]; exact hlb
    have hsumN : (N : ℝ) * ((1 / (1 + 1 / μ')) * lb) ≤
        ∑ t : Fin (n + 2), (∑ i : Fin N, (fB t i (xB t i) +
          (1 / 2 : ℝ) * ‖xB t i - prevAction xB 0 t i‖ ^ 2)) := by
      rw [Finset.sum_comm]
      have hsum_add : ∀ i : Fin N, (∑ t : Fin (n + 2), (fB t i (xB t i) +
            (1 / 2 : ℝ) * ‖xB t i - prevAction xB 0 t i‖ ^ 2)) =
          (∑ t : Fin (n + 2), fB t i (xB t i)) +
            ∑ t : Fin (n + 2), (1 / 2 : ℝ) * ‖xB t i - prevAction xB 0 t i‖ ^ 2 :=
        fun _ ↦ Finset.sum_add_distrib
      simp_rw [hsum_add]
      simpa [Finset.sum_const, nsmul_eq_mul] using
        Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hagent_ge i
    exact hsumN.trans hsum_drop
  let xStar : Fin (n + 2) → Fin N → EuclideanSpace ℝ (Fin d) :=
    fun t _ ↦ optKktSeq μ kStar (t.val + 1) • e₀
  obtain ⟨hkkt0, hkkt1, hkkt_cost⟩ := glwSeqCost_optKktSeq hμ kStar
  have hxStar_cost :
      totalCost fB (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) β 0 xStar = (N : ℝ) * ub := by
    rw [totalCost_def]
    have hround : ∀ t : Fin (n + 2),
        roundHittingPlusDissim (fB t) A src tgt β (xStar t) +
          roundSwitchingCost (prevAction xStar 0 t) (xStar t) =
        ∑ i : Fin N, (fB t i (xStar t i) +
          (1 / 2 : ℝ) * ‖xStar t i - prevAction xStar 0 t i‖ ^ 2) := fun t ↦ by
      rw [roundHittingPlusDissim_def, roundDissimCost_const, add_zero, roundSwitchingCost_def,
        Finset.sum_add_distrib]
    simp_rw [hround]; rw [Finset.sum_comm]
    have hagent : ∀ i : Fin N,
        (∑ t : Fin (n + 2), (fB t i (xStar t i) +
          (1 / 2 : ℝ) * ‖xStar t i - prevAction xStar 0 t i‖ ^ 2)) = ub := fun i ↦ by
      have hhit_i : ∀ t : Fin (n + 2), fB t i (xStar t i) =
          if t.val = n + 1 then 0 else (μ / 2) * (optKktSeq μ kStar (t.val + 1)) ^ 2 :=
        fun t ↦ by
          by_cases htl : t.val = n + 1
          · have htk : optKktSeq μ kStar (n + 1 + 1) = 1 := by
              rw [show n + 1 + 1 = kStar + 1 by omega]; exact hkkt1
            dsimp only [fB, xStar]
            simp only [htl, ↓reduceIte, htk, one_smul, sub_self, norm_zero]
            norm_num
          · have hnorm_sq : ‖optKktSeq μ kStar (t.val + 1) • e₀‖ ^ 2 =
                (optKktSeq μ kStar (t.val + 1)) ^ 2 := by
              rw [norm_smul, he0_norm, mul_one, Real.norm_eq_abs, sq_abs]
            simp [fB, htl, xStar, hnorm_sq]
      have hsw_i : ∀ t : Fin (n + 2),
          (1 / 2 : ℝ) * ‖xStar t i - prevAction xStar 0 t i‖ ^ 2 =
            (1 / 2 : ℝ) * (optKktSeq μ kStar (t.val + 1) - optKktSeq μ kStar t.val) ^ 2 :=
        fun t ↦ by
          have hp : prevAction xStar 0 t i = optKktSeq μ kStar t.val • e₀ := by
            by_cases ht0 : t.val = 0
            · simp [prevAction_def, ht0, hkkt0]
            · simp [prevAction_def, ht0, xStar, Nat.sub_add_cancel (Nat.pos_of_ne_zero ht0)]
          rw [hp]; dsimp only [xStar]
          rw [← sub_smul, norm_smul, he0_norm, mul_one, Real.norm_eq_abs, sq_abs]
      simp_rw [hhit_i, hsw_i]
      let term : ℕ → ℝ := fun k ↦
        (if k = n + 1 then 0 else (μ / 2) * (optKktSeq μ kStar (k + 1)) ^ 2) +
          (1 / 2) * (optKktSeq μ kStar (k + 1) - optKktSeq μ kStar k) ^ 2
      have hsum_term : ∑ t : Fin (n + 2), term t.val = ∑ k ∈ Finset.range (n + 2), term k :=
        Fin.sum_univ_eq_sum_range term (n + 2)
      have hsub_len : n + 2 = kStar + 1 := by omega
      change ∑ t : Fin (n + 2), term t.val = ub
      dsimp only [ub, lam, q]
      rw [hsum_term, ← hkkt_cost, glwSeqCost_def]
      dsimp only [term]; rw [Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_range_succ (fun x ↦ if x = n + 1 then 0 else
            (μ / 2) * (optKktSeq μ kStar (x + 1)) ^ 2) (n + 1),
          ite_eq_left_iff.2 fun h ↦ absurd rfl h, add_zero]
        have heq_f : ∑ k ∈ Finset.range (n + 1), (if k = n + 1 then 0 else
              (μ / 2) * (optKktSeq μ kStar (k + 1)) ^ 2) =
            ∑ k ∈ Finset.range (n + 1), (μ / 2) * (optKktSeq μ kStar (k + 1)) ^ 2 := by
          refine Finset.sum_congr rfl fun k hk_m ↦ ?_
          have hk_ne : k ≠ n + 1 := by rw [Finset.mem_range] at hk_m; omega
          exact ite_eq_right_iff.2 fun h ↦ absurd h hk_ne
        rw [heq_f, show n + 1 = kStar by omega]
      · rw [hsub_len]
    simp_rw [hagent]; simp [Finset.sum_const, nsmul_eq_mul]
  have hoptB_le : optTotalCost fB (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) β 0 ≤ (N : ℝ) * ub :=
    hxStar_cost ▸ optTotalCost_le_totalCost (bddBelow_range_totalCost hfB_nn _ _ _ hβ 0) xStar
  have hoptB_pos : 0 < optTotalCost fB (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) β 0 := by
    have hlb : 0 < (μ' / (2 * (1 + μ' * ((n + 2 : ℕ) : ℝ)))) := by positivity
    refine lt_of_lt_of_le hlb ?_
    rw [optTotalCost_def]
    refine le_csInf (Set.range_nonempty _) (Set.forall_mem_range.2 fun x ↦ ?_)
    have hsum_i0 : (∑ t : Fin (n + 2), (1 / 2 : ℝ) * ‖x t 0 - prevAction x 0 t 0‖ ^ 2) +
          (μ' / 2) * ‖x (Fin.last (n + 1)) 0 - e₀‖ ^ 2 ≤
        totalCost fB (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) β 0 x := by
      rw [totalCost_def]
      have hdrop : ∑ t : Fin (n + 2), (fB t 0 (x t 0) +
            (1 / 2 : ℝ) * ‖x t 0 - prevAction x 0 t 0‖ ^ 2) ≤
          ∑ t : Fin (n + 2), (roundHittingPlusDissim (fB t) A src tgt β (x t) +
            roundSwitchingCost (prevAction x 0 t) (x t)) :=
        Finset.sum_le_sum fun t _ ↦ by
          rw [roundHittingPlusDissim_def, roundSwitchingCost_def]
          have hf_t :=
            Finset.single_le_sum (fun j _ ↦ hfB_nn t j (x t j)) (Finset.mem_univ (0 : Fin N))
          have hs_t := Finset.single_le_sum
            (f := fun j : Fin N ↦ (1 / 2 : ℝ) * ‖x t j - prevAction x 0 t j‖ ^ 2)
            (fun _ _ ↦ mul_nonneg (by norm_num) (sq_nonneg _)) (Finset.mem_univ (0 : Fin N))
          linarith [roundDissimCost_nonneg hβ (x t) (A := A) (src := src) (tgt := tgt)]
      have hf_last : (μ' / 2) * ‖x (Fin.last (n + 1)) 0 - e₀‖ ^ 2 ≤
          ∑ t : Fin (n + 2), fB t 0 (x t 0) := by
        simpa [fB] using Finset.single_le_sum (fun t _ ↦ hfB_nn t 0 (x t 0))
          (Finset.mem_univ (Fin.last (n + 1)))
      rw [Finset.sum_add_distrib] at hdrop; linarith
    have hsw_le : (1 / (2 * ((n + 2 : ℕ) : ℝ))) * ‖x (Fin.last (n + 1)) 0‖ ^ 2 ≤
        ∑ t : Fin (n + 2), (1 / 2 : ℝ) * ‖x t 0 - prevAction x 0 t 0‖ ^ 2 := by
      let g : ℕ → EuclideanSpace ℝ (Fin d) := fun k ↦
        if k = 0 then 0 else if hk_m : k - 1 < n + 2 then x ⟨k - 1, hk_m⟩ 0 else 0
      have htel : x (Fin.last (n + 1)) 0 = ∑ t ∈ Finset.range (n + 2), (g (t + 1) - g t) := by
        rw [Finset.sum_range_sub g (n + 2)]; simp [g, Fin.last]
      let df : ℕ → ℝ := fun t ↦
        if ht : t < n + 2 then ‖x ⟨t, ht⟩ 0 - prevAction x 0 ⟨t, ht⟩ 0‖ else 0
      have hstep : ∑ t : Fin (n + 2), ‖x t 0 - prevAction x 0 t 0‖ =
          ∑ t ∈ Finset.range (n + 2), ‖g (t + 1) - g t‖ := by
        rw [(Finset.sum_congr rfl fun t _ ↦ by simp [df, t.isLt]).trans
          (Fin.sum_univ_eq_sum_range df (n + 2))]
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        have htn : t < n + 2 := Finset.mem_range.1 ht
        have hg1 : g (t + 1) = x ⟨t, htn⟩ 0 := by simp [g, htn]
        have hg0 : g t = prevAction x 0 ⟨t, htn⟩ 0 := by
          by_cases ht0 : t = 0
          · subst ht0; simp [g, prevAction_def]
          · simp [g, ht0, show t - 1 < n + 2 by omega, prevAction_def]
        simp only [df, htn, ↓reduceDIte, hg1, hg0]
      have htri : ‖x (Fin.last (n + 1)) 0‖ ≤ ∑ t : Fin (n + 2), ‖x t 0 - prevAction x 0 t 0‖ := by
        rw [htel, hstep]; exact norm_sum_le _ _
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun t : Fin (n + 2) ↦ ‖x t 0 - prevAction x 0 t 0‖) (fun _ ↦ (1 : ℝ))
      simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at hcs
      have hsq : ‖x (Fin.last (n + 1)) 0‖ ^ 2 ≤
          ((n + 2 : ℕ) : ℝ) * ∑ t : Fin (n + 2), ‖x t 0 - prevAction x 0 t 0‖ ^ 2 := by
        linarith [pow_le_pow_left₀ (norm_nonneg _) htri 2]
      rw [← Finset.mul_sum]
      have hn_pos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
      linarith [(div_le_iff₀' hn_pos).2 hsq,
        show (1 / (2 * ((n + 2 : ℕ) : ℝ))) * ‖x (Fin.last (n + 1)) 0‖ ^ 2 =
          (1 / 2 : ℝ) * (‖x (Fin.last (n + 1)) 0‖ ^ 2 / ((n + 2 : ℕ) : ℝ)) by ring]
    have hnorm_ge : (1 : ℝ) ≤ ‖x (Fin.last (n + 1)) 0 - e₀‖ + ‖x (Fin.last (n + 1)) 0‖ := by
      have h := norm_le_norm_sub_add e₀ (x (Fin.last (n + 1)) 0)
      rwa [he0_norm, norm_sub_rev e₀ _] at h
    set A1 := ‖x (Fin.last (n + 1)) 0 - e₀‖; set B1 := ‖x (Fin.last (n + 1)) 0‖
    have hden_p : 0 < 1 + μ' * ((n + 2 : ℕ) : ℝ) := by positivity
    have halg : (μ' / 2) * A1 ^ 2 + (1 / (2 * ((n + 2 : ℕ) : ℝ))) * B1 ^ 2 -
        (μ' / (2 * (1 + μ' * ((n + 2 : ℕ) : ℝ)))) * (A1 + B1) ^ 2 =
        (μ' * ((n + 2 : ℕ) : ℝ) * A1 - B1) ^ 2 /
          (2 * ((n + 2 : ℕ) : ℝ) * (1 + μ' * ((n + 2 : ℕ) : ℝ))) := by
      have hn0 : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hn0, hden_p.ne']; ring
    have hsq_p : (1 : ℝ) ≤ (A1 + B1) ^ 2 := by nlinarith
    have hnonneg : 0 ≤ (μ' * ((n + 2 : ℕ) : ℝ) * A1 - B1) ^ 2 /
        (2 * ((n + 2 : ℕ) : ℝ) * (1 + μ' * ((n + 2 : ℕ) : ℝ))) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hsq_p
      (by positivity : 0 ≤ μ' / (2 * (1 + μ' * ((n + 2 : ℕ) : ℝ))))]
  have halg_bound := hc_bound (n + 2) fB hfB_sc hfB_nn
  have hc_nn : 0 ≤ c := by
    by_contra! hc_neg
    have := mul_neg_of_neg_of_pos hc_neg hoptB_pos
    linarith [totalCost_nonneg hfB_nn (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) hβ 0 xB]
  have hcombine : (N : ℝ) * ((1 / (1 + 1 / μ')) * lb) ≤ c * ((N : ℝ) * ub) :=
    hcostB_ge.trans (halg_bound.trans (mul_le_mul_of_nonneg_left hoptB_le hc_nn))
  have hcancelN : (1 / (1 + 1 / μ')) * lb ≤ c * ub :=
    le_of_mul_le_mul_left (by nlinarith) (Nat.cast_pos.2 (NeZero.pos N) : (0 : ℝ) < N)
  have hden_pos : 0 < ub := by
    have hlam0 := robdLambda_pos hμ; have hq0 := robdQ_pos hμ
    dsimp only [ub, lam, q]
    exact add_pos (div_pos hlam0 two_pos)
      (div_pos (pow_pos hq0 _) (mul_pos (mul_pos two_pos hq0) (geomSumSq_pos hq0 (Nat.succ_pos _))))
  exact (glw_ratio_ge_one_add hμ kStar hk hμ'_ge_thresh).trans ((div_le_iff₀ hden_pos).2 hcancelN)

/-- Positive `μ`-dependent prefactor in the smooth `(k*, r*)`-localized lower bound. -/
def smoothGlwLbCoeff (μ : ℝ) : ℝ :=
  (μ / 2) * ((1 - (robdQ μ) ^ 2) ^ 2 / (2 * robdQ μ)) /
    (((robdLambda μ + 1) / 2) * (robdLambda μ / 2 + 1 / (2 * robdQ μ) + μ / 2))

/-- Definitional unfolding of `smoothGlwLbCoeff`. -/
theorem smoothGlwLbCoeff_def (μ : ℝ) :
    smoothGlwLbCoeff μ =
      (μ / 2) * ((1 - (robdQ μ) ^ 2) ^ 2 / (2 * robdQ μ)) /
        (((robdLambda μ + 1) / 2) * (robdLambda μ / 2 + 1 / (2 * robdQ μ) + μ / 2)) := by rfl

/-- Positivity `0 < smoothGlwLbCoeff μ` for `0 < μ`. -/
theorem smoothGlwLbCoeff_pos {μ : ℝ} (hμ : 0 < μ) : 0 < smoothGlwLbCoeff μ := by
  have hq0 : 0 < robdQ μ := robdQ_pos hμ
  have hq1 : robdQ μ < 1 := robdQ_lt_one hμ
  have hlam0 : 0 < robdLambda μ := robdLambda_pos hμ
  have h1q : 0 < 1 - (robdQ μ) ^ 2 := sub_pos.2 (by nlinarith)
  rw [smoothGlwLbCoeff_def]; positivity

private lemma quad_hasLipschitzGrad {d : ℕ} {μ Lf : ℝ} (hμ : 0 < μ) (hμL : μ ≤ Lf)
    (v : EuclideanSpace ℝ (Fin d)) :
    TauCeti.HasLipschitzGrad Lf (fun y : EuclideanSpace ℝ (Fin d) ↦ (μ / 2) * ‖y - v‖ ^ 2)
      (gradient (fun y : EuclideanSpace ℝ (Fin d) ↦ (μ / 2) * ‖y - v‖ ^ 2)) := by
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ (μ / 2) * ‖y - v‖ ^ 2
  have hd : ∀ y, HasFDerivAt φ (innerSL ℝ (μ • (y - v))) y := fun y ↦ by
    have hnsq := ((hasFDerivAt_id y).sub_const v).norm_sq.const_mul (μ / 2)
    refine hnsq.congr_fderiv ?_
    ext w
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      id_eq, innerSL_apply_apply, smul_eq_mul, real_inner_smul_left]
    ring
  have hgrad : ∀ y, gradient φ y = μ • (y - v) := fun y ↦
    (PaperLib.Optimization.FirstOrder.hasGradientAt_iff_hasFDerivAt_innerSL.2 (hd y)).gradient
  refine TauCeti.hasLipschitzGrad_iff.2 ⟨hμ.le.trans hμL, fun y ↦ ?_, fun x y ↦ ?_⟩
  · simpa only [φ, hgrad y] using hd y
  · rw [show gradient (fun z ↦ (μ / 2) * ‖z - v‖ ^ 2) x = gradient φ x from rfl,
      show gradient (fun z ↦ (μ / 2) * ‖z - v‖ ^ 2) y = gradient φ y from rfl,
      hgrad x, hgrad y, show μ • (x - v) - μ • (y - v) = μ • (x - y) by module,
      norm_smul, Real.norm_of_nonneg hμ.le]
    exact mul_le_mul_of_nonneg_right hμL (norm_nonneg _)

private lemma smooth_glw_ratio_ge_one_add {μ : ℝ} (hμ : 0 < μ) (kStar : ℕ) (hk : 1 ≤ kStar) :
    let q := robdQ μ; let lam := robdLambda μ; let n := kStar - 1
    let lb := lam / 2 + q ^ (2 * n + 2) / (2 * q * geomSumSq q (n + 1))
    let ub := lam / 2 + q ^ (2 * kStar + 2) / (2 * q * geomSumSq q (kStar + 1))
    1 + smoothGlwLbCoeff μ * q ^ (2 * kStar) ≤
      (lb * (μ / 2) / (lb + μ / 2)) / (ub * (μ / 2) / (ub + μ / 2)) := by
  intro q lam n lb ub
  have hq0 : 0 < q := robdQ_pos hμ; have hq1 : q < 1 := robdQ_lt_one hμ
  have hlam0 : 0 < lam := robdLambda_pos hμ
  have hq2 : 0 < 1 - q ^ 2 := sub_pos.2 (by nlinarith)
  have hg1_pos : 0 < geomSumSq q (n + 1) := geomSumSq_pos hq0 (Nat.succ_pos n)
  have hg2_pos : 0 < geomSumSq q (kStar + 1) := geomSumSq_pos hq0 (Nat.succ_pos kStar)
  have hlb_pos : 0 < lb := by dsimp only [lb]; positivity
  have hub_pos : 0 < ub := by dsimp only [ub]; positivity
  have hsplit : (lb * (μ / 2) / (lb + μ / 2)) / (ub * (μ / 2) / (ub + μ / 2)) =
      1 + ((μ / 2) * (lb - ub)) / (ub * (lb + μ / 2)) := by
    have h1 : lb + μ / 2 ≠ 0 := by positivity
    have h2 : ub + μ / 2 ≠ 0 := by positivity
    field_simp [h1, h2, hub_pos.ne', hμ.ne']; ring
  have hg_ge : geomSumSq q (n + 1) ≤ geomSumSq q (kStar + 1) := by
    rw [show n + 1 = kStar by omega]; dsimp only [geomSumSq]
    rw [Finset.sum_range_succ]; linarith [pow_nonneg hq0.le (2 * kStar)]
  have hg2_le_inv : geomSumSq q (kStar + 1) ≤ 1 / (1 - q ^ 2) :=
    geomSumSq_le_inv hq0 hq1 (kStar + 1)
  have hdiff_c : ((1 - q ^ 2) ^ 2 / (2 * q)) * q ^ (2 * kStar) ≤ lb - ub := by
    have h2n2 : 2 * n + 2 = 2 * kStar := by omega
    have h2k2 : q ^ (2 * kStar + 2) = q ^ 2 * q ^ (2 * kStar) := by rw [pow_add]; ring
    have h1 : q ^ (2 * n + 2) / (2 * q * geomSumSq q (n + 1)) ≥
        q ^ (2 * kStar) / (2 * q * geomSumSq q (kStar + 1)) := by
      rw [h2n2]
      exact div_le_div_of_nonneg_left (pow_nonneg hq0.le _) (by positivity)
        (mul_le_mul_of_nonneg_left hg_ge (by positivity))
    have hsub : q ^ (2 * n + 2) / (2 * q * geomSumSq q (n + 1)) -
          q ^ (2 * kStar + 2) / (2 * q * geomSumSq q (kStar + 1)) ≥
        ((1 - q ^ 2) * q ^ (2 * kStar)) / (2 * q * geomSumSq q (kStar + 1)) := by
      linarith [show q ^ (2 * kStar) / (2 * q * geomSumSq q (kStar + 1)) -
        q ^ (2 * kStar + 2) / (2 * q * geomSumSq q (kStar + 1)) =
        ((1 - q ^ 2) * q ^ (2 * kStar)) / (2 * q * geomSumSq q (kStar + 1)) by
        rw [h2k2]; ring]
    have hgeo : ((1 - q ^ 2) ^ 2 / (2 * q)) * q ^ (2 * kStar) ≤
        ((1 - q ^ 2) * q ^ (2 * kStar)) / (2 * q * geomSumSq q (kStar + 1)) := by
      rw [show ((1 - q ^ 2) ^ 2 / (2 * q)) * q ^ (2 * kStar) =
        ((1 - q ^ 2) * q ^ (2 * kStar)) / (2 * q * (1 / (1 - q ^ 2))) by
        field_simp [hq0.ne', hq2.ne']]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hg2_le_inv (by positivity))
    dsimp only [lb, ub]; linarith
  have hub_le : ub ≤ (lam + 1) / 2 := by
    have hg2_ge1 : 1 ≤ geomSumSq q (kStar + 1) := by
      dsimp only [geomSumSq]
      have h0 := Finset.single_le_sum (f := fun t ↦ q ^ (2 * t)) (fun _ _ ↦ pow_nonneg hq0.le _)
        (Finset.mem_range.2 (Nat.succ_pos kStar))
      simpa only [mul_zero, pow_zero] using h0
    have hq_le1 : q ^ (2 * kStar + 1) ≤ 1 := pow_le_one₀ hq0.le hq1.le
    have hfrac : q ^ (2 * kStar + 2) / (2 * q * geomSumSq q (kStar + 1)) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      calc q ^ (2 * kStar + 2) = q * q ^ (2 * kStar + 1) := by rw [pow_succ']
        _ ≤ q * 1 := mul_le_mul_of_nonneg_left hq_le1 hq0.le
        _ ≤ (1 / 2) * (2 * q * geomSumSq q (kStar + 1)) := by nlinarith
    dsimp only [ub]; linarith
  have hlb_le : lb ≤ lam / 2 + 1 / (2 * q) := by
    have hg1_ge1 : 1 ≤ geomSumSq q (n + 1) := by
      dsimp only [geomSumSq]
      have h0 := Finset.single_le_sum (f := fun t ↦ q ^ (2 * t)) (fun _ _ ↦ pow_nonneg hq0.le _)
        (Finset.mem_range.2 (Nat.succ_pos n))
      simpa only [mul_zero, pow_zero] using h0
    have hq_le1 : q ^ (2 * n + 2) ≤ 1 := pow_le_one₀ hq0.le hq1.le
    have hfrac : q ^ (2 * n + 2) / (2 * q * geomSumSq q (n + 1)) ≤ 1 / (2 * q) :=
      div_le_div₀ (by norm_num) hq_le1 (by positivity) (by nlinarith)
    dsimp only [lb]; linarith
  have hden_le : ub * (lb + μ / 2) ≤ ((lam + 1) / 2) * (lam / 2 + 1 / (2 * q) + μ / 2) :=
    mul_le_mul hub_le (by linarith) (by positivity) (by positivity)
  rw [hsplit, add_le_add_iff_left, smoothGlwLbCoeff_def, div_mul_eq_mul_div]
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le).trans
    (div_le_div_of_nonneg_right ?_ (by positivity))
  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hdiff_c (by positivity)

/-- Smooth `(kStar, rStar)`-localized lower bound: even when hitting costs are restricted to have
`Lf`-Lipschitz gradients (`μ ≤ Lf`), any `(kStar, rStar)`-localized algorithm (`1 ≤ kStar`) with
competitive ratio `c` satisfies `1 + smoothGlwLbCoeff μ * (robdQ μ) ^ (2 * kStar) ≤ c`. -/
theorem exists_kr_localized_smooth_cr_lb {N d rDim kStar rStar : ℕ} [NeZero N] [NeZero d]
    (hk : 1 ≤ kStar) {E : Type*} [Fintype E] (G : SimpleGraph (Fin N))
    (A : E → Matrix (Fin rDim) (Fin d) ℝ) (src tgt : E → Fin N) {μ Lf β c : ℝ} (hμ : 0 < μ)
    (hμL : μ ≤ Lf) (hβ : 0 ≤ β)
    (alg : ∀ T : ℕ, (Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ) →
      (E → Matrix (Fin rDim) (Fin d) ℝ) → (E → Fin N) → (E → Fin N) →
      Fin T → Fin N → EuclideanSpace ℝ (Fin d))
    (hloc : IsKRLocalizedAlg G kStar rStar alg)
    (hc_bound : ∀ (T : ℕ) (f : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ),
      (∀ t i, StrongConvexOn Set.univ μ (f t i)) →
      (∀ t i, TauCeti.HasLipschitzGrad Lf (f t i) (gradient (f t i))) →
      (∀ t i y, 0 ≤ f t i y) →
      totalCost f (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) β 0 (alg T f A src tgt) ≤
        c * optTotalCost f (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) β 0) :
    1 + smoothGlwLbCoeff μ * (robdQ μ) ^ (2 * kStar) ≤ c := by
  let q := robdQ μ; let lam := robdLambda μ; let n := kStar - 1
  have hq0 : 0 < q := robdQ_pos hμ; have hlam0 : 0 < lam := robdLambda_pos hμ
  let e₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun j : Fin d ↦ if j = 0 then (1 : ℝ) else 0
  have he0_norm : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single (0 : Fin d)]
      · simp [e₀]
      · intro j _ hj; simp [e₀, hj]
      · intro h0; exact False.elim (h0 (Finset.mem_univ 0))
    nlinarith [norm_nonneg e₀]
  let fA : Fin (n + 2) → Fin N → EuclideanSpace ℝ (Fin d) → ℝ := fun _ _ y ↦ (μ / 2) * ‖y‖ ^ 2
  have hfA_sc : ∀ t i, StrongConvexOn Set.univ μ (fA t i) := fun _ _ ↦ by
    simpa only [sub_zero] using quad_strongConvex le_rfl 0
  have hfA_sm : ∀ t i, TauCeti.HasLipschitzGrad Lf (fA t i) (gradient (fA t i)) := fun _ _ ↦ by
    simpa only [sub_zero] using quad_hasLipschitzGrad hμ hμL (0 : EuclideanSpace ℝ (Fin d))
  have hfA_nn : ∀ t i y, 0 ≤ fA t i y := fun _ _ _ ↦
    mul_nonneg (div_nonneg hμ.le (by norm_num)) (sq_nonneg _)
  have hoptA : optTotalCost fA (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) β 0 = 0 := by
    refine le_antisymm ?_ (optTotalCost_nonneg hfA_nn _ _ _ hβ 0)
    have h0 : totalCost fA (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) β 0 0 = 0 := by
      rw [totalCost_def]; refine Finset.sum_eq_zero fun t _ ↦ ?_
      have hp : prevAction (0 : Fin (n + 2) → Fin N → EuclideanSpace ℝ (Fin d)) 0 t = 0 := by
        simp only [prevAction_def, Pi.zero_apply, ite_self]
      have h0t : (0 : Fin (n + 2) → Fin N → EuclideanSpace ℝ (Fin d)) t = 0 := rfl
      have hc0 : (0 : Fin N → EuclideanSpace ℝ (Fin d)) = fun _ ↦ 0 := rfl
      rw [hp, h0t, roundSwitchingCost_self, roundHittingPlusDissim_def, hc0, roundDissimCost_const]
      simp [fA]
    exact h0 ▸ optTotalCost_le_totalCost (bddBelow_range_totalCost hfA_nn _ _ _ hβ 0) 0
  have halgA_zero : totalCost fA (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) β 0
      (alg (n + 2) fA A src tgt) = 0 := by
    have hle := hc_bound (n + 2) fA hfA_sc hfA_sm hfA_nn
    rw [hoptA, mul_zero] at hle
    exact le_antisymm hle (totalCost_nonneg hfA_nn _ _ _ hβ 0 _)
  have hxA0 : ∀ i : Fin N, alg (n + 2) fA A src tgt 0 i = 0 := fun i ↦ by
    have h0_le : fA 0 i (alg (n + 2) fA A src tgt 0 i) ≤ 0 := by
      have hterm := Finset.single_le_sum (f := fun t ↦
          roundHittingPlusDissim (fA t) A src tgt β (alg (n + 2) fA A src tgt t) +
            roundSwitchingCost (prevAction (alg (n + 2) fA A src tgt) 0 t)
              (alg (n + 2) fA A src tgt t))
        (fun t _ ↦ add_nonneg (roundHittingPlusDissim_nonneg (hfA_nn t) hβ _)
          (roundSwitchingCost_nonneg _ _)) (Finset.mem_univ (0 : Fin (n + 2)))
      have hi_le : fA 0 i (alg (n + 2) fA A src tgt 0 i) ≤
          roundHittingPlusDissim (fA 0) A src tgt β (alg (n + 2) fA A src tgt 0) := by
        rw [roundHittingPlusDissim_def]
        exact (Finset.single_le_sum (fun j _ ↦ hfA_nn 0 j _) (Finset.mem_univ i)).trans
          (le_add_of_nonneg_right (roundDissimCost_nonneg hβ _))
      rw [totalCost_def] at halgA_zero
      linarith [roundSwitchingCost_nonneg (prevAction (alg (n + 2) fA A src tgt) 0 0)
        (alg (n + 2) fA A src tgt 0)]
    have hsq : ‖alg (n + 2) fA A src tgt 0 i‖ ^ 2 ≤ 0 :=
      nonpos_of_mul_nonpos_right h0_le (by positivity)
    exact norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hsq (sq_nonneg _)))
  let fB : Fin (n + 2) → Fin N → EuclideanSpace ℝ (Fin d) → ℝ := fun t _ y ↦
    if t.val = n + 1 then (μ / 2) * ‖y - e₀‖ ^ 2 else (μ / 2) * ‖y‖ ^ 2
  have hfB_sc : ∀ t i, StrongConvexOn Set.univ μ (fB t i) := fun t _ ↦ by
    by_cases ht : t.val = n + 1
    · simp only [fB, ht, ↓reduceIte]; exact quad_strongConvex le_rfl e₀
    · simp only [fB, ht, ↓reduceIte]; simpa only [sub_zero] using quad_strongConvex le_rfl 0
  have hfB_sm : ∀ t i, TauCeti.HasLipschitzGrad Lf (fB t i) (gradient (fB t i)) := fun t _ ↦ by
    by_cases ht : t.val = n + 1
    · simp only [fB, ht, ↓reduceIte]; exact quad_hasLipschitzGrad hμ hμL e₀
    · simp only [fB, ht, ↓reduceIte]; simpa only [sub_zero] using quad_hasLipschitzGrad hμ hμL 0
  have hfB_nn : ∀ t i y, 0 ≤ fB t i y := fun t _ y ↦ by
    by_cases ht : t.val = n + 1
    · simp only [fB, ht, ↓reduceIte]; positivity
    · simp only [fB, ht, ↓reduceIte]
      exact mul_nonneg (div_nonneg hμ.le (by norm_num)) (sq_nonneg _)
  have hxB0 : ∀ i : Fin N, alg (n + 2) fB A src tgt 0 i = 0 := fun i ↦ by
    have hagree : alg (n + 2) fB A src tgt 0 i = alg (n + 2) fA A src tgt 0 i := by
      refine hloc (fun τ j hτ _ ↦ ?_) (fun _ _ ↦ ⟨rfl, rfl, rfl⟩) (fun _ _ ↦ ⟨rfl, rfl, rfl⟩)
      have hτ_ne : τ.val ≠ n + 1 := by simp only [Fin.val_zero, zero_add] at hτ; omega
      simp only [fB, fA, hτ_ne, ↓reduceIte]
    rw [hagree, hxA0 i]
  let xB := alg (n + 2) fB A src tgt
  have hxB0' : ∀ i : Fin N, xB 0 i = 0 := hxB0
  let lb : ℝ := lam / 2 + q ^ (2 * n + 2) / (2 * q * geomSumSq q (n + 1))
  let ub : ℝ := lam / 2 + q ^ (2 * kStar + 2) / (2 * q * geomSumSq q (kStar + 1))
  have hlb_pos : 0 < lb := by
    have := geomSumSq_pos hq0 (Nat.succ_pos n); dsimp only [lb]; positivity
  have hub_pos : 0 < ub := by
    have := geomSumSq_pos hq0 (Nat.succ_pos kStar); dsimp only [ub]; positivity
  have hcostB_ge : (N : ℝ) * (lb * (μ / 2) / (lb + μ / 2)) ≤
      totalCost fB (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) β 0 xB := by
    rw [totalCost_def]
    have hsum_drop : ∑ t : Fin (n + 2), (∑ i : Fin N, (fB t i (xB t i) +
          (1 / 2 : ℝ) * ‖xB t i - prevAction xB 0 t i‖ ^ 2)) ≤
        ∑ t : Fin (n + 2), (roundHittingPlusDissim (fB t) A src tgt β (xB t) +
          roundSwitchingCost (prevAction xB 0 t) (xB t)) :=
      Finset.sum_le_sum fun t _ ↦ by
        rw [roundHittingPlusDissim_def, roundSwitchingCost_def, Finset.sum_add_distrib]
        linarith [roundDissimCost_nonneg hβ (xB t) (A := A) (src := src) (tgt := tgt)]
    have hagent_ge : ∀ i : Fin N, lb * (μ / 2) / (lb + μ / 2) ≤
        (∑ t : Fin (n + 2), fB t i (xB t i)) +
          ∑ t : Fin (n + 2), (1 / 2 : ℝ) * ‖xB t i - prevAction xB 0 t i‖ ^ 2 := fun i ↦ by
      let rLast : ℝ := ‖xB (Fin.last (n + 1)) i‖
      have hfB_split : ∑ t : Fin (n + 2), fB t i (xB t i) =
          (∑ t : Fin (n + 1), (μ / 2) * ‖xB ⟨t.val, by omega⟩ i‖ ^ 2) +
            (μ / 2) * ‖xB (Fin.last (n + 1)) i - e₀‖ ^ 2 := by
        rw [Fin.sum_univ_castSucc]; congr 1
        · refine Finset.sum_congr rfl fun t _ ↦ ?_
          have hne : t.castSucc.val ≠ n + 1 := by rw [Fin.val_castSucc]; exact Nat.ne_of_lt t.isLt
          dsimp only [fB]; rw [ite_eq_right_iff.2 fun h ↦ absurd h hne]; rfl
        · simp [fB, Fin.last]
      have hlast_ge : (μ / 2) * (1 - rLast) ^ 2 ≤ (μ / 2) * ‖xB (Fin.last (n + 1)) i - e₀‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have htri : |1 - rLast| ≤ ‖xB (Fin.last (n + 1)) i - e₀‖ := by
          rw [← he0_norm, norm_sub_rev (xB (Fin.last (n + 1)) i) e₀]
          exact abs_norm_sub_norm_le e₀ (xB (Fin.last (n + 1)) i)
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) htri 2
      have hprefix_ge : lb * rLast ^ 2 ≤
          (∑ t : Fin (n + 1), (μ / 2) * ‖xB ⟨t.val, by omega⟩ i‖ ^ 2) +
            ∑ t : Fin (n + 2), (1 / 2 : ℝ) * ‖xB t i - prevAction xB 0 t i‖ ^ 2 := by
        rcases (norm_nonneg (xB (Fin.last (n + 1)) i)).eq_or_lt with hr0 | hrpos
        · have hr' : rLast = 0 := hr0.symm
          rw [hr', sq, mul_zero, mul_zero]
          exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)
            (Finset.sum_nonneg fun _ _ ↦ by positivity)
        · have hrpos' : rLast ≠ 0 := hrpos.ne'
          let u : ℕ → ℝ := fun k ↦
            if k = 0 then 0 else if hk_m : k - 1 < n + 2 then ‖xB ⟨k - 1, hk_m⟩ i‖ / rLast else 1
          let y : ℕ → ℝ := fun k ↦ u (k + 1)
          have hy0 : y 0 = 0 := by
            simp only [y, u, zero_add, one_ne_zero, ↓reduceIte, Nat.sub_self, Nat.zero_lt_succ,
              ↓reduceDIte]
            change ‖xB 0 i‖ / rLast = 0
            rw [hxB0' i, norm_zero, zero_div]
          have hy_last : y (n + 1) = 1 := by
            simp only [y, u, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
              Nat.add_sub_cancel, show n + 1 < n + 2 by omega, ↓reduceDIte]
            exact div_self hrpos'
          have hglw := glwSeqCost_exact_lb hμ n hy0 hy_last
          change lb ≤ glwSeqCost μ n y at hglw
          have hglw_mul := mul_le_mul_of_nonneg_left hglw (sq_nonneg rLast)
          have hhit_eq : rLast ^ 2 * ∑ t ∈ Finset.range n, (μ / 2) * (y (t + 1)) ^ 2 =
              ∑ t : Fin (n + 1), (μ / 2) * ‖xB ⟨t.val, by omega⟩ i‖ ^ 2 := by
            have hconv1 : ∑ t : Fin (n + 1), (μ / 2) * ‖xB ⟨t.val, by omega⟩ i‖ ^ 2 =
                ∑ t ∈ Finset.range (n + 1), (if ht : t < n + 2 then
                  (μ / 2) * ‖xB ⟨t, ht⟩ i‖ ^ 2 else 0) := by
              rw [← Fin.sum_univ_eq_sum_range _ (n + 1)]
              exact Finset.sum_congr rfl fun t _ ↦ by
                simp only [show t.val < n + 2 by omega, ↓reduceDIte]
            rw [hconv1, Finset.sum_range_succ' _ n]
            simp only [Nat.zero_lt_succ, ↓reduceDIte]
            have h0z : (μ / 2) * ‖xB ⟨0, Nat.zero_lt_succ _⟩ i‖ ^ 2 = 0 := by
              change (μ / 2) * ‖xB 0 i‖ ^ 2 = 0
              rw [hxB0' i, norm_zero, sq, mul_zero, mul_zero]
            rw [h0z, add_zero, Finset.mul_sum]
            refine Finset.sum_congr rfl fun t ht ↦ ?_
            have hlt : t + 1 < n + 2 := by rw [Finset.mem_range] at ht; omega
            simp only [hlt, ↓reduceDIte]
            have hy_eq : y (t + 1) = ‖xB ⟨t + 1, hlt⟩ i‖ / rLast := by
              simp [y, u, hlt]
            rw [hy_eq, div_pow]; field_simp [hrpos']
          have hsw_le :
              rLast ^ 2 * ∑ t ∈ Finset.range (n + 1), (1 / 2 : ℝ) * (y (t + 1) - y t) ^ 2 ≤
                ∑ t : Fin (n + 2), (1 / 2 : ℝ) * ‖xB t i - prevAction xB 0 t i‖ ^ 2 := by
            have hconv : ∑ t : Fin (n + 2), (1 / 2 : ℝ) * ‖xB t i - prevAction xB 0 t i‖ ^ 2 =
                ∑ t ∈ Finset.range (n + 2), (if ht : t < n + 2 then
                  (1 / 2 : ℝ) * ‖xB ⟨t, ht⟩ i - prevAction xB 0 ⟨t, ht⟩ i‖ ^ 2 else 0) := by
              rw [← Fin.sum_univ_eq_sum_range _ (n + 2)]
              exact Finset.sum_congr rfl fun t _ ↦ by simp [t.isLt]
            rw [hconv, Finset.sum_range_succ' _ (n + 1)]
            simp only [Nat.zero_lt_succ, ↓reduceDIte]
            have h0term : (1 / 2 : ℝ) * ‖xB ⟨0, Nat.zero_lt_succ _⟩ i -
                prevAction xB 0 ⟨0, Nat.zero_lt_succ _⟩ i‖ ^ 2 = 0 := by
              have hx0 : xB ⟨0, Nat.zero_lt_succ _⟩ i = 0 := hxB0' i
              have hp0 : prevAction xB 0 ⟨0, Nat.zero_lt_succ _⟩ i = 0 := by
                simp [prevAction_def]
              rw [hx0, hp0, sub_self, norm_zero, sq, mul_zero, mul_zero]
            rw [h0term, add_zero, Finset.mul_sum]
            refine Finset.sum_le_sum fun t ht ↦ ?_
            have ht1 : t < n + 1 := Finset.mem_range.1 ht
            have hlt1 : t + 1 < n + 2 := by omega
            have hlt0 : t < n + 2 := by omega
            simp only [hlt1, ↓reduceDIte]
            have hp_eq : prevAction xB 0 ⟨t + 1, hlt1⟩ i = xB ⟨t, hlt0⟩ i := by
              simp [prevAction_def]
            rw [hp_eq]
            have hy_s : y (t + 1) = ‖xB ⟨t + 1, hlt1⟩ i‖ / rLast := by simp [y, u, hlt1]
            have hy_t : y t = ‖xB ⟨t, hlt0⟩ i‖ / rLast := by
              by_cases ht0 : t = 0
              · subst ht0; simp [y, u]
              · simp [y, u, hlt0]
            rw [hy_s, hy_t, ← sub_div, div_pow, show rLast ^ 2 *
              ((1 / 2 : ℝ) * ((‖xB ⟨t + 1, hlt1⟩ i‖ - ‖xB ⟨t, hlt0⟩ i‖) ^ 2 / rLast ^ 2)) =
              (1 / 2 : ℝ) * (‖xB ⟨t + 1, hlt1⟩ i‖ - ‖xB ⟨t, hlt0⟩ i‖) ^ 2 by
                field_simp [hrpos']]
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            have htri := abs_norm_sub_norm_le (xB ⟨t + 1, hlt1⟩ i) (xB ⟨t, hlt0⟩ i)
            simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) htri 2
          have hglw_mul' : lb * rLast ^ 2 ≤
              rLast ^ 2 * ∑ t ∈ Finset.range n, (μ / 2) * (y (t + 1)) ^ 2 +
              rLast ^ 2 * ∑ t ∈ Finset.range (n + 1), (1 / 2 : ℝ) * (y (t + 1) - y t) ^ 2 := by
            rw [mul_comm lb, ← mul_add, ← glwSeqCost_def]; exact hglw_mul
          linarith
      have hquad_min :
          lb * (μ / 2) / (lb + μ / 2) ≤ lb * rLast ^ 2 + (μ / 2) * (1 - rLast) ^ 2 := by
        have hden : (lb + μ / 2) ≠ 0 := by positivity
        have hdiff : lb * rLast ^ 2 + (μ / 2) * (1 - rLast) ^ 2 - lb * (μ / 2) / (lb + μ / 2) =
            ((lb + μ / 2) * rLast - μ / 2) ^ 2 / (lb + μ / 2) := by
          field_simp [hden]; ring
        have hnn : 0 ≤ ((lb + μ / 2) * rLast - μ / 2) ^ 2 / (lb + μ / 2) := by positivity
        linarith
      rw [hfB_split]; linarith
    have hsumN : (N : ℝ) * (lb * (μ / 2) / (lb + μ / 2)) ≤
        ∑ t : Fin (n + 2), (∑ i : Fin N, (fB t i (xB t i) +
          (1 / 2 : ℝ) * ‖xB t i - prevAction xB 0 t i‖ ^ 2)) := by
      rw [Finset.sum_comm]
      have hsum_add : ∀ i : Fin N, (∑ t : Fin (n + 2), (fB t i (xB t i) +
            (1 / 2 : ℝ) * ‖xB t i - prevAction xB 0 t i‖ ^ 2)) =
          (∑ t : Fin (n + 2), fB t i (xB t i)) +
            ∑ t : Fin (n + 2), (1 / 2 : ℝ) * ‖xB t i - prevAction xB 0 t i‖ ^ 2 :=
        fun _ ↦ Finset.sum_add_distrib
      simp_rw [hsum_add]
      simpa [Finset.sum_const, nsmul_eq_mul] using
        Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hagent_ge i
    exact hsumN.trans hsum_drop
  let z₀ : ℝ := (μ / 2) / (ub + μ / 2)
  let xStar : Fin (n + 2) → Fin N → EuclideanSpace ℝ (Fin d) :=
    fun t _ ↦ (z₀ * optKktSeq μ kStar (t.val + 1)) • e₀
  obtain ⟨hkkt0, hkkt1, hkkt_cost⟩ := glwSeqCost_optKktSeq hμ kStar
  have hxStar_cost :
      totalCost fB (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) β 0 xStar =
        (N : ℝ) * (ub * (μ / 2) / (ub + μ / 2)) := by
    rw [totalCost_def]
    have hround : ∀ t : Fin (n + 2),
        roundHittingPlusDissim (fB t) A src tgt β (xStar t) +
          roundSwitchingCost (prevAction xStar 0 t) (xStar t) =
        ∑ i : Fin N, (fB t i (xStar t i) +
          (1 / 2 : ℝ) * ‖xStar t i - prevAction xStar 0 t i‖ ^ 2) := fun t ↦ by
      rw [roundHittingPlusDissim_def, roundDissimCost_const, add_zero, roundSwitchingCost_def,
        Finset.sum_add_distrib]
    simp_rw [hround]; rw [Finset.sum_comm]
    have hagent : ∀ i : Fin N,
        (∑ t : Fin (n + 2), (fB t i (xStar t i) +
          (1 / 2 : ℝ) * ‖xStar t i - prevAction xStar 0 t i‖ ^ 2)) =
          ub * (μ / 2) / (ub + μ / 2) := fun i ↦ by
      have hhit_i : ∀ t : Fin (n + 2), fB t i (xStar t i) =
          if t.val = n + 1 then (μ / 2) * (1 - z₀) ^ 2
          else z₀ ^ 2 * ((μ / 2) * (optKktSeq μ kStar (t.val + 1)) ^ 2) := fun t ↦ by
        by_cases htl : t.val = n + 1
        · have htk : optKktSeq μ kStar (n + 1 + 1) = 1 := by
            rw [show n + 1 + 1 = kStar + 1 by omega]; exact hkkt1
          dsimp only [fB, xStar]
          simp only [htl, ↓reduceIte, htk, mul_one]
          rw [show z₀ • e₀ - e₀ = (z₀ - 1) • e₀ by module, norm_smul, he0_norm, mul_one,
            Real.norm_eq_abs, sq_abs, show (z₀ - 1) ^ 2 = (1 - z₀) ^ 2 by ring]
        · have hnorm_sq : ‖(z₀ * optKktSeq μ kStar (t.val + 1)) • e₀‖ ^ 2 =
              z₀ ^ 2 * (optKktSeq μ kStar (t.val + 1)) ^ 2 := by
            rw [norm_smul, he0_norm, mul_one, Real.norm_eq_abs, sq_abs, mul_pow]
          simp only [fB, htl, ↓reduceIte, xStar, hnorm_sq]; ring
      have hsw_i : ∀ t : Fin (n + 2),
          (1 / 2 : ℝ) * ‖xStar t i - prevAction xStar 0 t i‖ ^ 2 = z₀ ^ 2 *
            ((1 / 2 : ℝ) * (optKktSeq μ kStar (t.val + 1) - optKktSeq μ kStar t.val) ^ 2) :=
        fun t ↦ by
          have hp : prevAction xStar 0 t i = (z₀ * optKktSeq μ kStar t.val) • e₀ := by
            by_cases ht0 : t.val = 0
            · simp [prevAction_def, ht0, hkkt0]
            · simp [prevAction_def, ht0, xStar, Nat.sub_add_cancel (Nat.pos_of_ne_zero ht0)]
          rw [hp]; dsimp only [xStar]
          rw [← sub_smul, norm_smul, he0_norm, mul_one, Real.norm_eq_abs, sq_abs]
          ring
      simp_rw [hhit_i, hsw_i, Finset.sum_add_distrib]
      have hhit_sum : ∑ t : Fin (n + 2), (if t.val = n + 1 then (μ / 2) * (1 - z₀) ^ 2 else
            z₀ ^ 2 * ((μ / 2) * (optKktSeq μ kStar (t.val + 1)) ^ 2)) =
          (μ / 2) * (1 - z₀) ^ 2 + z₀ ^ 2 * ∑ k ∈ Finset.range kStar,
            (μ / 2) * (optKktSeq μ kStar (k + 1)) ^ 2 := by
        rw [Fin.sum_univ_castSucc]
        have hlast : (Fin.last (n + 1)).val = n + 1 := Fin.val_last _
        simp only [hlast, ↓reduceIte]
        have hpref : ∑ t : Fin (n + 1), (if t.castSucc.val = n + 1 then (μ / 2) * (1 - z₀) ^ 2
              else z₀ ^ 2 * ((μ / 2) * (optKktSeq μ kStar (t.castSucc.val + 1)) ^ 2)) =
            z₀ ^ 2 * ∑ k ∈ Finset.range kStar, (μ / 2) * (optKktSeq μ kStar (k + 1)) ^ 2 := by
          have hstep1 : ∑ t : Fin (n + 1), (if t.castSucc.val = n + 1 then (μ / 2) * (1 - z₀) ^ 2
                else z₀ ^ 2 * ((μ / 2) * (optKktSeq μ kStar (t.castSucc.val + 1)) ^ 2)) =
              ∑ t : Fin (n + 1),
                z₀ ^ 2 * ((μ / 2) * (optKktSeq μ kStar (t.val + 1)) ^ 2) := by
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            have hne : t.val ≠ n + 1 := Nat.ne_of_lt t.isLt
            simp only [Fin.val_castSucc, hne, ↓reduceIte]
          rw [hstep1, ← Finset.mul_sum, show n + 1 = kStar by omega]
          exact congrArg (z₀ ^ 2 * ·) (Fin.sum_univ_eq_sum_range
            (fun k ↦ (μ / 2) * (optKktSeq μ kStar (k + 1)) ^ 2) kStar)
        rw [hpref]; ring
      have hsw_sum : ∑ t : Fin (n + 2), z₀ ^ 2 * ((1 / 2 : ℝ) *
            (optKktSeq μ kStar (t.val + 1) - optKktSeq μ kStar t.val) ^ 2) =
          z₀ ^ 2 * ∑ k ∈ Finset.range (kStar + 1),
            (1 / 2 : ℝ) * (optKktSeq μ kStar (k + 1) - optKktSeq μ kStar k) ^ 2 := by
        rw [← Finset.mul_sum, show n + 2 = kStar + 1 by omega]
        exact congrArg (z₀ ^ 2 * ·) (Fin.sum_univ_eq_sum_range
          (fun k ↦ (1 / 2 : ℝ) * (optKktSeq μ kStar (k + 1) - optKktSeq μ kStar k) ^ 2)
          (kStar + 1))
      rw [hhit_sum, hsw_sum]
      have htot_ub : z₀ ^ 2 * ∑ k ∈ Finset.range kStar, (μ / 2) * (optKktSeq μ kStar (k + 1)) ^ 2 +
            z₀ ^ 2 * ∑ k ∈ Finset.range (kStar + 1), (1 / 2 : ℝ) *
              (optKktSeq μ kStar (k + 1) - optKktSeq μ kStar k) ^ 2 = z₀ ^ 2 * ub := by
        rw [← mul_add, ← glwSeqCost_def, hkkt_cost]
      rw [add_assoc, htot_ub]
      have hden : ub + μ / 2 ≠ 0 := by positivity
      dsimp only [z₀]; field_simp [hden]; ring
    simp_rw [hagent]; simp [Finset.sum_const, nsmul_eq_mul]
  have hoptB_le : optTotalCost fB (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) β 0 ≤
      (N : ℝ) * (ub * (μ / 2) / (ub + μ / 2)) :=
    hxStar_cost ▸ optTotalCost_le_totalCost (bddBelow_range_totalCost hfB_nn _ _ _ hβ 0) xStar
  have hoptB_pos : 0 < optTotalCost fB (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) β 0 := by
    have hlb_p : 0 < (μ / (2 * (1 + μ * ((n + 2 : ℕ) : ℝ)))) := by positivity
    refine lt_of_lt_of_le hlb_p ?_
    rw [optTotalCost_def]
    refine le_csInf (Set.range_nonempty _) (Set.forall_mem_range.2 fun x ↦ ?_)
    have hsum_i0 : (∑ t : Fin (n + 2), (1 / 2 : ℝ) * ‖x t 0 - prevAction x 0 t 0‖ ^ 2) +
          (μ / 2) * ‖x (Fin.last (n + 1)) 0 - e₀‖ ^ 2 ≤
        totalCost fB (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) β 0 x := by
      rw [totalCost_def]
      have hdrop : ∑ t : Fin (n + 2), (fB t 0 (x t 0) +
            (1 / 2 : ℝ) * ‖x t 0 - prevAction x 0 t 0‖ ^ 2) ≤
          ∑ t : Fin (n + 2), (roundHittingPlusDissim (fB t) A src tgt β (x t) +
            roundSwitchingCost (prevAction x 0 t) (x t)) :=
        Finset.sum_le_sum fun t _ ↦ by
          rw [roundHittingPlusDissim_def, roundSwitchingCost_def]
          have hf_t :=
            Finset.single_le_sum (fun j _ ↦ hfB_nn t j (x t j)) (Finset.mem_univ (0 : Fin N))
          have hs_t := Finset.single_le_sum
            (f := fun j : Fin N ↦ (1 / 2 : ℝ) * ‖x t j - prevAction x 0 t j‖ ^ 2)
            (fun _ _ ↦ mul_nonneg (by norm_num) (sq_nonneg _)) (Finset.mem_univ (0 : Fin N))
          linarith [roundDissimCost_nonneg hβ (x t) (A := A) (src := src) (tgt := tgt)]
      have hf_last : (μ / 2) * ‖x (Fin.last (n + 1)) 0 - e₀‖ ^ 2 ≤
          ∑ t : Fin (n + 2), fB t 0 (x t 0) := by
        simpa [fB] using Finset.single_le_sum (fun t _ ↦ hfB_nn t 0 (x t 0))
          (Finset.mem_univ (Fin.last (n + 1)))
      rw [Finset.sum_add_distrib] at hdrop; linarith
    have hsw_le : (1 / (2 * ((n + 2 : ℕ) : ℝ))) * ‖x (Fin.last (n + 1)) 0‖ ^ 2 ≤
        ∑ t : Fin (n + 2), (1 / 2 : ℝ) * ‖x t 0 - prevAction x 0 t 0‖ ^ 2 := by
      let g : ℕ → EuclideanSpace ℝ (Fin d) := fun k ↦
        if k = 0 then 0 else if hk_m : k - 1 < n + 2 then x ⟨k - 1, hk_m⟩ 0 else 0
      have htel : x (Fin.last (n + 1)) 0 = ∑ t ∈ Finset.range (n + 2), (g (t + 1) - g t) := by
        rw [Finset.sum_range_sub g (n + 2)]; simp [g, Fin.last]
      let df : ℕ → ℝ := fun t ↦
        if ht : t < n + 2 then ‖x ⟨t, ht⟩ 0 - prevAction x 0 ⟨t, ht⟩ 0‖ else 0
      have hstep : ∑ t : Fin (n + 2), ‖x t 0 - prevAction x 0 t 0‖ =
          ∑ t ∈ Finset.range (n + 2), ‖g (t + 1) - g t‖ := by
        rw [(Finset.sum_congr rfl fun t _ ↦ by simp [df, t.isLt]).trans
          (Fin.sum_univ_eq_sum_range df (n + 2))]
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        have htn : t < n + 2 := Finset.mem_range.1 ht
        have hg1 : g (t + 1) = x ⟨t, htn⟩ 0 := by simp [g, htn]
        have hg0 : g t = prevAction x 0 ⟨t, htn⟩ 0 := by
          by_cases ht0 : t = 0
          · subst ht0; simp [g, prevAction_def]
          · simp [g, ht0, show t - 1 < n + 2 by omega, prevAction_def]
        simp only [df, htn, ↓reduceDIte, hg1, hg0]
      have htri : ‖x (Fin.last (n + 1)) 0‖ ≤ ∑ t : Fin (n + 2), ‖x t 0 - prevAction x 0 t 0‖ := by
        rw [htel, hstep]; exact norm_sum_le _ _
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun t : Fin (n + 2) ↦ ‖x t 0 - prevAction x 0 t 0‖) (fun _ ↦ (1 : ℝ))
      simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at hcs
      have hsq : ‖x (Fin.last (n + 1)) 0‖ ^ 2 ≤
          ((n + 2 : ℕ) : ℝ) * ∑ t : Fin (n + 2), ‖x t 0 - prevAction x 0 t 0‖ ^ 2 := by
        linarith [pow_le_pow_left₀ (norm_nonneg _) htri 2]
      rw [← Finset.mul_sum]
      have hn_pos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
      linarith [(div_le_iff₀' hn_pos).2 hsq,
        show (1 / (2 * ((n + 2 : ℕ) : ℝ))) * ‖x (Fin.last (n + 1)) 0‖ ^ 2 =
          (1 / 2 : ℝ) * (‖x (Fin.last (n + 1)) 0‖ ^ 2 / ((n + 2 : ℕ) : ℝ)) by ring]
    have hnorm_ge : (1 : ℝ) ≤ ‖x (Fin.last (n + 1)) 0 - e₀‖ + ‖x (Fin.last (n + 1)) 0‖ := by
      have h := norm_le_norm_sub_add e₀ (x (Fin.last (n + 1)) 0)
      rwa [he0_norm, norm_sub_rev e₀ _] at h
    set A1 := ‖x (Fin.last (n + 1)) 0 - e₀‖; set B1 := ‖x (Fin.last (n + 1)) 0‖
    have hden_p : 0 < 1 + μ * ((n + 2 : ℕ) : ℝ) := by positivity
    have halg : (μ / 2) * A1 ^ 2 + (1 / (2 * ((n + 2 : ℕ) : ℝ))) * B1 ^ 2 -
        (μ / (2 * (1 + μ * ((n + 2 : ℕ) : ℝ)))) * (A1 + B1) ^ 2 =
        (μ * ((n + 2 : ℕ) : ℝ) * A1 - B1) ^ 2 /
          (2 * ((n + 2 : ℕ) : ℝ) * (1 + μ * ((n + 2 : ℕ) : ℝ))) := by
      have hn0 : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hn0, hden_p.ne']; ring
    have hsq_p : (1 : ℝ) ≤ (A1 + B1) ^ 2 := by nlinarith
    have hnonneg : 0 ≤ (μ * ((n + 2 : ℕ) : ℝ) * A1 - B1) ^ 2 /
        (2 * ((n + 2 : ℕ) : ℝ) * (1 + μ * ((n + 2 : ℕ) : ℝ))) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hsq_p
      (by positivity : 0 ≤ μ / (2 * (1 + μ * ((n + 2 : ℕ) : ℝ))))]
  have halg_bound := hc_bound (n + 2) fB hfB_sc hfB_sm hfB_nn
  have hc_nn : 0 ≤ c := by
    by_contra! hc_neg
    have := mul_neg_of_neg_of_pos hc_neg hoptB_pos
    linarith [totalCost_nonneg hfB_nn (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) hβ 0 xB]
  have hcombine : (N : ℝ) * (lb * (μ / 2) / (lb + μ / 2)) ≤
      c * ((N : ℝ) * (ub * (μ / 2) / (ub + μ / 2))) :=
    hcostB_ge.trans (halg_bound.trans (mul_le_mul_of_nonneg_left hoptB_le hc_nn))
  have hcancelN : lb * (μ / 2) / (lb + μ / 2) ≤ c * (ub * (μ / 2) / (ub + μ / 2)) :=
    le_of_mul_le_mul_left (by nlinarith) (Nat.cast_pos.2 (NeZero.pos N) : (0 : ℝ) < N)
  have hden_pos : 0 < ub * (μ / 2) / (ub + μ / 2) := by positivity
  exact (smooth_glw_ratio_ge_one_add hμ kStar hk).trans ((div_le_iff₀ hden_pos).2 hcancelN)

end LpcFormulation

end Papers.arxiv_2411_08355

end
