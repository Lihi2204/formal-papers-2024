module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhiram Gorle, "Stability and
   Synchronization of Kuramoto Oscillators", arXiv:2411.17925, https://arxiv.org/abs/2411.17925.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Sinc
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Filter.Defs
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2411_17925.GraphKuramotoDynamics
public import Papers.arxiv_2411_17925.GraphLaplacianSetup
public import Papers.arxiv_2411_17925.OrderParameter

import PaperLib.Analysis.ODE.BarbalatSplit
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Synchronization of Identical Coupled Oscillators

This module formalizes Section 2.2 ("Synchronization of Identical Coupled Oscillators",
`main.tex`, lines 272–305) of Abhiram Gorle,
*Stability and Synchronization of Kuramoto Oscillators* (`arXiv:2411.17925`):

1. **Impossibility of exact phase synchronization for distinct natural frequencies (Result 1)**:
   `no_phaseSynchronization_of_ne_omega_allToAll`, `no_phaseSynchronization_of_ne_omega_graph`,
   and `no_phaseSynchronization_of_ne_omega_weighted`.
2. **Trigonometric Lyapunov function and global equilibrium convergence (Result 2, Proof 1)**:
   `trigonometricLyapunov` ($U_1(\theta) = 1 - r^2$), its bounds in `[0, 1]`,
   `hasDerivAt_trigonometricLyapunov`, `antitoneOn_trigonometricLyapunov`, and Barbalat convergence
   to equilibrium (`tendsto_graphKuramotoField_zero_atTop`,
   `tendsto_graphKuramotoVectorField_zero_atTop`).
3. **Quadratic Lyapunov function and orthogonal projection onto `1_N^⊥` (Result 2, Proof 2)**:
   `quadraticLyapunov`, `orthOnePerp`, complete-graph Laplacian and $L^2$-norm identities
   (`quadraticLyapunov_eq`, `quadraticLyapunov_eq_card_mul_norm_sq`), and weighted-incidence
   Laplacian time derivatives (`hasDerivAt_quadraticLyapunov`, `hasDerivAt_norm_sq_orthOnePerp`).
4. **Half-pi phase box invariance and local exponential synchronization (Result 2, Proof 2)**:
   `phaseBox_halfPi_positively_invariant`, `exponential_convergence_of_phaseBox_halfPi`, and
   `exponential_convergence_to_synchronized_state` with rate `(2 * K / (π * N)) * λ_2(L)`.

## Source correspondence

Formalizes Section 2.2 (`Synchronization of Identical Coupled Oscillators`, lines 272–305) of
`main.tex` (`arXiv:2411.17925`). (See the note on
a minor `<` vs `>` typo in `main.tex` line 302 in `exponential_convergence_to_synchronized_state`.)
-/

@[expose] public section

open scoped Matrix NNReal Topology

namespace Papers.arxiv_2411_17925

/-! ### 1. Impossibility of Exact Phase Synchronization for Non-Identical Frequencies -/

section NonIdenticalImpossibility

private theorem no_phaseSynchronization_of_eval_sync {V : Type*}
    {F : (V → ℝ) → V → ℝ} {ω : V → ℝ} {i j : V} (hω : ω i ≠ ω j)
    (hF_sync : ∀ φ : V → ℝ, (∀ u v : V, φ u = φ v) → ∀ k : V, F φ k = ω k)
    (θ : ℝ → V → ℝ) (hθ : ∀ t ≥ (0 : ℝ), ∀ k : V, HasDerivAt (fun s ↦ θ s k) (F (θ t) k) t)
    (hsync : ∀ t ≥ (0 : ℝ), ∀ u v : V, θ t u = θ t v) : False := by
  have hev : (fun s ↦ θ s i) =ᶠ[nhds (1 : ℝ)] (fun s ↦ θ s j) := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with s hs using hsync s hs.le i j
  have heq := (hθ 1 zero_le_one i).unique ((hθ 1 zero_le_one j).congr_of_eventuallyEq hev)
  rw [hF_sync (θ 1) (hsync 1 zero_le_one) i, hF_sync (θ 1) (hsync 1 zero_le_one) j] at heq
  exact hω heq

/-- **Result 1 (all-to-all Kuramoto model)**: if `ω i ≠ ω j`, no differentiable solution on `[0, ∞)`
can maintain exact phase synchrony `θ t u = θ t v` for all `t ≥ 0` and all `u, v ∈ V`. -/
theorem no_phaseSynchronization_of_ne_omega_allToAll {V : Type*} [Fintype V]
    (ω : V → ℝ) (K : ℝ) {i j : V} (hω : ω i ≠ ω j) (θ : ℝ → V → ℝ)
    (hθ : ∀ t ≥ (0 : ℝ), ∀ k : V, HasDerivAt (fun s ↦ θ s k) (kuramotoVectorField ω K (θ t) k) t)
    (hsync : ∀ t ≥ (0 : ℝ), ∀ u v : V, θ t u = θ t v) : False :=
  no_phaseSynchronization_of_eval_sync hω
    (fun φ hφ k ↦ by simp [kuramotoVectorField_apply, hφ _ k]) θ hθ hsync

/-- **Result 1 (unweighted graph Kuramoto model)**: if `ω i ≠ ω j`, no differentiable solution on
`[0, ∞)` can maintain exact phase synchrony `θ t u = θ t v` for all `t ≥ 0` and all `u, v ∈ V`. -/
theorem no_phaseSynchronization_of_ne_omega_graph {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ω : V → ℝ) (K : ℝ) {i j : V} (hω : ω i ≠ ω j)
    (θ : ℝ → V → ℝ)
    (hθ : ∀ t ≥ (0 : ℝ), ∀ k : V,
      HasDerivAt (fun s ↦ θ s k) (graphKuramotoVectorField G ω K (θ t) k) t)
    (hsync : ∀ t ≥ (0 : ℝ), ∀ u v : V, θ t u = θ t v) : False :=
  no_phaseSynchronization_of_eval_sync hω
    (fun φ hφ k ↦ by
      simp only [graphKuramotoVectorField_apply]
      rw [Finset.sum_eq_zero fun m _ ↦ by rw [hφ k m, sub_self, Real.sin_zero]]; ring)
    θ hθ hsync

/-- **Result 1 (weighted graph Kuramoto model)**: if `ω i ≠ ω j`, no differentiable solution on
`[0, ∞)` can maintain exact phase synchrony `θ t u = θ t v` for all `t ≥ 0` and all `u, v ∈ V`. -/
theorem no_phaseSynchronization_of_ne_omega_weighted {V : Type*} [Fintype V]
    (A : Matrix V V ℝ) (ω : V → ℝ) {i j : V} (hω : ω i ≠ ω j) (θ : ℝ → V → ℝ)
    (hθ : ∀ t ≥ (0 : ℝ), ∀ k : V,
      HasDerivAt (fun s ↦ θ s k) (weightedGraphVectorField A ω (θ t) k) t)
    (hsync : ∀ t ≥ (0 : ℝ), ∀ u v : V, θ t u = θ t v) : False :=
  no_phaseSynchronization_of_eval_sync hω
    (fun φ hφ k ↦ by
      simp only [weightedGraphVectorField_apply]
      rw [Finset.sum_eq_zero fun m _ ↦ by rw [hφ k m, sub_self, Real.sin_zero, mul_zero]]; ring)
    θ hθ hsync

end NonIdenticalImpossibility

/-! ### 2. Trigonometric Lyapunov Function and Global Convergence to Equilibrium -/

section TrigonometricLyapunov

/-- The trigonometric Lyapunov candidate `U_1(θ) = (4 / N^2) * ∑ e, sin((Bᵀ θ)_e / 2)^2` associated
with an oriented digraph `D`. -/
noncomputable def trigonometricLyapunov {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] (θ : V → ℝ) : ℝ :=
  (4 / (Fintype.card V : ℝ) ^ 2) * ∑ e : V × V, Real.sin (((D.incMatrix ℝ)ᵀ *ᵥ θ) e / 2) ^ 2

theorem trigonometricLyapunov_def {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] (θ : V → ℝ) :
    trigonometricLyapunov D θ =
      (4 / (Fintype.card V : ℝ) ^ 2) * ∑ e : V × V, Real.sin (((D.incMatrix ℝ)ᵀ *ᵥ θ) e / 2) ^ 2 :=
  rfl

/-- `trigonometricLyapunov D θ` is always nonnegative. -/
theorem trigonometricLyapunov_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] (θ : V → ℝ) : 0 ≤ trigonometricLyapunov D θ :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- For any orientation `D` of the complete graph `(⊤ : SimpleGraph V)`, `trigonometricLyapunov D θ`
equals `1 - orderParameter θ ^ 2`. -/
theorem trigonometricLyapunov_eq_one_sub_orderParameter_sq {V : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] {D : Digraph V} [DecidableRel D.Adj]
    (hD : D.IsOrientationOf (⊤ : SimpleGraph V)) (θ : V → ℝ) :
    trigonometricLyapunov D θ = 1 - orderParameter θ ^ 2 :=
  (one_sub_orderParameter_sq_eq_incMatrix hD θ).symm

/-- For any orientation `D` of a simple graph `G` on a nonempty vertex set,
`trigonometricLyapunov D θ ≤ 1`. -/
theorem trigonometricLyapunov_le_one {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {D : Digraph V} {G : SimpleGraph V} [DecidableRel D.Adj]
    (hD : D.IsOrientationOf G) (θ : V → ℝ) : trigonometricLyapunov D θ ≤ 1 := by
  classical
  let D_top : Digraph V := { Adj := fun u v ↦ D.Adj u v ∨ (¬G.Adj u v ∧ WellOrderingRel u v) }
  have hD_top : D_top.IsOrientationOf (⊤ : SimpleGraph V) := by
    refine ⟨fun u v h1 h2 ↦ ?_, ?_⟩
    · rcases h1 with hd1 | ⟨hng1, hw1⟩
      · rcases h2 with hd2 | ⟨hng2, _⟩
        · exact hD.isOriented.not_adj_symm hd1 hd2
        · exact hng2 (hD.adj_of_adj hd1).symm
      · rcases h2 with hd2 | ⟨_, hw2⟩
        · exact hng1 (hD.adj_of_adj hd2).symm
        · exact asymm_of WellOrderingRel hw1 hw2
    · ext u v
      simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, SimpleGraph.top_adj,
        ne_eq]
      refine ⟨fun h ↦ h.1, fun huv ↦ ⟨huv, ?_⟩⟩
      by_cases hg : G.Adj u v
      · rcases hD.adj_or_adj_of_adj hg with h1 | h2
        · exact Or.inl (Or.inl h1)
        · exact Or.inr (Or.inl h2)
      · rcases trichotomous_of WellOrderingRel u v with hlt | rfl | hgt
        · exact Or.inl (Or.inr ⟨hg, hlt⟩)
        · exact False.elim (huv rfl)
        · exact Or.inr (Or.inr ⟨fun hvu ↦ hg hvu.symm, hgt⟩)
  have hsum_le :
      (∑ e : V × V, Real.sin (((D.incMatrix ℝ)ᵀ *ᵥ θ) e / 2) ^ 2) ≤
        ∑ e : V × V, Real.sin (((D_top.incMatrix ℝ)ᵀ *ᵥ θ) e / 2) ^ 2 := by
    refine Finset.sum_le_sum fun e _ ↦ ?_
    rw [D.incMatrix_transpose_mulVec_apply ℝ θ e, D_top.incMatrix_transpose_mulVec_apply ℝ θ e]
    by_cases he : D.Adj e.1 e.2 ∧ e.1 ≠ e.2
    · have he_top : D_top.Adj e.1 e.2 ∧ e.1 ≠ e.2 := ⟨Or.inl he.1, he.2⟩
      simp [he, he_top]
    · simp only [he, ↓reduceIte, zero_div, Real.sin_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow]
      exact sq_nonneg _
  have hle_top : trigonometricLyapunov D θ ≤ trigonometricLyapunov D_top θ :=
    mul_le_mul_of_nonneg_left hsum_le (by positivity)
  rw [trigonometricLyapunov_eq_one_sub_orderParameter_sq hD_top θ] at hle_top
  linarith [sq_nonneg (orderParameter θ)]

private lemma hasDerivAt_incMatrix_transpose_mulVec_apply {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] {x : ℝ → EuclideanSpace ℝ V} {x' : EuclideanSpace ℝ V}
    {t : ℝ} (hx : HasDerivAt x x' t) (e : V × V) :
    HasDerivAt (fun s ↦ ((D.incMatrix ℝ)ᵀ *ᵥ (x s)) e) (((D.incMatrix ℝ)ᵀ *ᵥ x') e) t := by
  have hc1 : HasDerivAt (fun s ↦ x s e.1) (x' e.1) t :=
    (EuclideanSpace.proj e.1 : EuclideanSpace ℝ V →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hx
  have hc2 : HasDerivAt (fun s ↦ x s e.2) (x' e.2) t :=
    (EuclideanSpace.proj e.2 : EuclideanSpace ℝ V →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hx
  have hfn : (fun s ↦ ((D.incMatrix ℝ)ᵀ *ᵥ (x s)) e) =
      fun s ↦ if D.Adj e.1 e.2 ∧ e.1 ≠ e.2 then x s e.2 - x s e.1 else 0 := by
    ext s; exact D.incMatrix_transpose_mulVec_apply ℝ (x s) e
  rw [hfn, D.incMatrix_transpose_mulVec_apply ℝ x' e]
  by_cases he : D.Adj e.1 e.2 ∧ e.1 ≠ e.2
  · split_ifs; exact hc2.sub hc1
  · split_ifs; exact hasDerivAt_const t (0 : ℝ)

/-- Time-derivative identity for `trigonometricLyapunov` along the zero-frequency graph Kuramoto
flow `graphKuramotoFlow G 0 K`:
`d/dt U_1(θ(t)) = -(2 / (K * N)) * ∑ i, (graphKuramotoVectorField G 0 K (θ(t)) i)^2`. -/
theorem hasDerivAt_trigonometricLyapunov {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {G : SimpleGraph V} [DecidableRel D.Adj] [DecidableRel G.Adj]
    (hD : D.IsOrientationOf G) (hN : 2 ≤ Fintype.card V) {K : ℝ} (hK : 0 < K)
    (θ₀ : EuclideanSpace ℝ V) (t : ℝ) :
    HasDerivAt (fun s ↦ trigonometricLyapunov D (graphKuramotoFlow G 0 K s θ₀))
      (-(2 / (K * Fintype.card V)) *
        ∑ i : V, (graphKuramotoVectorField G 0 K (graphKuramotoFlow G 0 K t θ₀) i) ^ 2) t := by
  let x : ℝ → EuclideanSpace ℝ V := fun s ↦ graphKuramotoFlow G 0 K s θ₀
  let x' : EuclideanSpace ℝ V := graphKuramotoField G 0 K (x t)
  have hx : HasDerivAt x x' t := hasDerivAt_graphKuramotoFlow G 0 K θ₀ t
  have heach : ∀ e : V × V,
      HasDerivAt (fun s ↦ Real.sin (((D.incMatrix ℝ)ᵀ *ᵥ (x s)) e / 2) ^ 2)
        ((1 / 2 : ℝ) * Real.sin (((D.incMatrix ℝ)ᵀ *ᵥ (x t)) e) * ((D.incMatrix ℝ)ᵀ *ᵥ x') e) t :=
    fun e ↦ by
      have h1 := (hasDerivAt_incMatrix_transpose_mulVec_apply D hx e).div_const (2 : ℝ)
      have h3 := ((Real.hasDerivAt_sin (((D.incMatrix ℝ)ᵀ *ᵥ (x t)) e / 2)).comp t h1).pow 2
      refine h3.congr_deriv ?_
      have hsin2 : Real.sin (((D.incMatrix ℝ)ᵀ *ᵥ (x t)) e) =
          2 * Real.sin (((D.incMatrix ℝ)ᵀ *ᵥ (x t)) e / 2) *
            Real.cos (((D.incMatrix ℝ)ᵀ *ᵥ (x t)) e / 2) := by rw [← Real.sin_two_mul]; ring_nf
      simp only [Function.comp_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, hsin2]; ring
  have hsum := (HasDerivAt.fun_sum (u := Finset.univ) fun e _ ↦ heach e).const_mul
    (4 / (Fintype.card V : ℝ) ^ 2)
  have hN0 : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hvf : (D.incMatrix ℝ *ᵥ fun e ↦ Real.sin (((D.incMatrix ℝ)ᵀ *ᵥ (x t)) e)) =
      (-(Fintype.card V : ℝ) / K) • ⇑x' := by
    ext i
    have hinci := congr_fun (graphKuramotoVectorField_eq_incMatrix hD 0 K (x t)) i
    simp only [x', graphKuramotoField_apply, graphKuramotoVectorField_apply, Pi.sub_apply,
      Pi.zero_apply, zero_sub, Pi.smul_apply, smul_eq_mul] at hinci ⊢
    rw [hinci]; field_simp [hN0, hK.ne']
  refine hsum.congr_deriv ?_
  have hdot :
      (∑ e : V × V,
          (1 / 2 : ℝ) * Real.sin (((D.incMatrix ℝ)ᵀ *ᵥ (x t)) e) * ((D.incMatrix ℝ)ᵀ *ᵥ x') e) =
        (1 / 2 : ℝ) *
          ((D.incMatrix ℝ *ᵥ fun e ↦ Real.sin (((D.incMatrix ℝ)ᵀ *ᵥ (x t)) e)) ⬝ᵥ ⇑x') := by
    have h1 :
        (∑ e : V × V,
            (1 / 2 : ℝ) * Real.sin (((D.incMatrix ℝ)ᵀ *ᵥ (x t)) e) * ((D.incMatrix ℝ)ᵀ *ᵥ x') e) =
          (1 / 2 : ℝ) * ((fun e ↦ Real.sin (((D.incMatrix ℝ)ᵀ *ᵥ (x t)) e)) ⬝ᵥ
            ((D.incMatrix ℝ)ᵀ *ᵥ x')) := by
      simp only [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ ↦ by ring
    rw [h1, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
  rw [hdot, hvf, smul_dotProduct, smul_eq_mul]
  have hsq : (⇑x' : V → ℝ) ⬝ᵥ (⇑x' : V → ℝ) =
      ∑ i : V, (graphKuramotoVectorField G 0 K (x t) i) ^ 2 := by simp [dotProduct, sq, x']
  rw [hsq]; field_simp [hN0, hK.ne']; ring

/-- `trigonometricLyapunov` is antitone on `[0, ∞)` along any trajectory of
`graphKuramotoFlow G 0 K` when `K > 0` and `2 ≤ Fintype.card V`. -/
theorem antitoneOn_trigonometricLyapunov {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {G : SimpleGraph V} [DecidableRel D.Adj] [DecidableRel G.Adj]
    (hD : D.IsOrientationOf G) (hN : 2 ≤ Fintype.card V) {K : ℝ} (hK : 0 < K)
    (θ₀ : EuclideanSpace ℝ V) :
    AntitoneOn (fun t ↦ trigonometricLyapunov D (graphKuramotoFlow G 0 K t θ₀))
      (Set.Ici (0 : ℝ)) := by
  have hNpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (by omega)
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
    (continuous_iff_continuousAt.2 fun t ↦
      (hasDerivAt_trigonometricLyapunov hD hN hK θ₀ t).continuousAt).continuousOn
    (fun t _ ↦
      (hasDerivAt_trigonometricLyapunov hD hN hK θ₀ t).differentiableAt.differentiableWithinAt)
    fun t _ ↦ ?_
  rw [(hasDerivAt_trigonometricLyapunov hD hN hK θ₀ t).deriv]
  have hnonneg : 0 ≤ (2 / (K * Fintype.card V)) *
      ∑ i : V, (graphKuramotoVectorField G 0 K (graphKuramotoFlow G 0 K t θ₀) i) ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith

/-- **Result 2 (global equilibrium convergence in `EuclideanSpace ℝ V`)**: for any simple graph `G`
with `2 ≤ Fintype.card V`, zero natural frequencies `ω = 0`, and coupling `K > 0`, every trajectory
of `graphKuramotoFlow G 0 K` converges to the equilibrium set (`graphKuramotoField G 0 K (θ t) → 0`)
as `t → ∞`. -/
theorem tendsto_graphKuramotoField_zero_atTop {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hN : 2 ≤ Fintype.card V)
    {K : ℝ} (hK : 0 < K) (θ₀ : EuclideanSpace ℝ V) :
    Filter.Tendsto (fun t ↦ graphKuramotoField G 0 K (graphKuramotoFlow G 0 K t θ₀))
      Filter.atTop (nhds 0) := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨D, hD⟩ := SimpleGraph.exists_isOrientationOf G
  have hNpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (by omega)
  have hN0 : (Fintype.card V : ℝ) ≠ 0 := hNpos.ne'
  let x : ℝ → EuclideanSpace ℝ V := fun t ↦ graphKuramotoFlow G 0 K t θ₀
  let v : ℝ → V → ℝ := fun t ↦ graphKuramotoVectorField G 0 K (x t)
  let g : ℝ → ℝ := fun t ↦ ∑ i : V, (v t i) ^ 2
  have hg_nonneg : ∀ t : ℝ, 0 ≤ g t := fun t ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hv_bound : ∀ t : ℝ, ∀ i : V, |v t i| ≤ K := fun t i ↦ by
    simp only [v, graphKuramotoVectorField_apply, Pi.zero_apply, zero_sub, abs_neg, abs_mul,
      abs_of_pos (div_pos hK hNpos)]
    have hsum_le : |∑ j ∈ G.neighborFinset i, Real.sin (x t i - x t j)| ≤ Fintype.card V :=
      (Finset.abs_sum_le_sum_abs _ _).trans <|
        (Finset.sum_le_sum fun j _ ↦ Real.abs_sin_le_one _).trans <| by
          simpa using (Nat.cast_le.mpr (Finset.card_le_univ (G.neighborFinset i)) :
            ((G.neighborFinset i).card : ℝ) ≤ Fintype.card V)
    calc (K / Fintype.card V) * |∑ j ∈ G.neighborFinset i, Real.sin (x t i - x t j)|
        ≤ (K / Fintype.card V) * Fintype.card V := mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = K := div_mul_cancel₀ K hN0
  let a : ℝ → V → ℝ := fun t i ↦
    -(K / Fintype.card V) * ∑ j ∈ G.neighborFinset i, Real.cos (x t i - x t j) * (v t i - v t j)
  have hv_deriv : ∀ t : ℝ, ∀ i : V, HasDerivAt (fun s ↦ v s i) (a t i) t := fun t i ↦ by
    have hxi : ∀ k : V, HasDerivAt (fun s ↦ x s k) (v t k) t :=
      fun k ↦ hasDerivAt_graphKuramotoFlow_coord G 0 K θ₀ t k
    have hsum : HasDerivAt (fun s ↦ ∑ j ∈ G.neighborFinset i, Real.sin (x s i - x s j))
        (∑ j ∈ G.neighborFinset i, Real.cos (x t i - x t j) * (v t i - v t j)) t :=
      HasDerivAt.fun_sum (u := G.neighborFinset i) fun j _ ↦ by
        convert (Real.hasDerivAt_sin (x t i - x t j)).comp t ((hxi i).sub (hxi j)) using 1; rfl
    convert hsum.const_mul (-(K / Fintype.card V)) using 1
    funext s; simp [v, graphKuramotoVectorField_apply, neg_mul]
  have ha_bound : ∀ t : ℝ, ∀ i : V, |a t i| ≤ 2 * K ^ 2 := fun t i ↦ by
    simp only [a, neg_mul, abs_neg, abs_mul, abs_of_pos (div_pos hK hNpos)]
    have hsum_le : |∑ j ∈ G.neighborFinset i, Real.cos (x t i - x t j) * (v t i - v t j)| ≤
        Fintype.card V * (2 * K) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun _ ↦ 2 * K) fun j _ ↦ ?_).trans ?_
      · rw [abs_mul]
        have hcos := Real.abs_cos_le_one (x t i - x t j)
        have hdiff : |v t i - v t j| ≤ 2 * K :=
          (abs_sub _ _).trans (by linarith [hv_bound t i, hv_bound t j])
        simpa using mul_le_mul hcos hdiff (abs_nonneg _) zero_le_one
      · rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (Finset.card_le_univ _)) (by positivity)
    calc (K / Fintype.card V) *
          |∑ j ∈ G.neighborFinset i, Real.cos (x t i - x t j) * (v t i - v t j)|
        ≤ (K / Fintype.card V) * (Fintype.card V * (2 * K)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 2 * K ^ 2 := by field_simp [hN0]
  let g' : ℝ → ℝ := fun t ↦ 2 * ∑ i : V, v t i * a t i
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (0 + g' t) t := fun t ↦ by
    refine (HasDerivAt.fun_sum fun i _ ↦ (hv_deriv t i).pow 2).congr_deriv ?_
    simp only [g', zero_add, Finset.mul_sum, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hg'_cont : Continuous g' := by
    have hv_cont : ∀ i : V, Continuous (fun t ↦ v t i) :=
      fun i ↦ continuous_iff_continuousAt.2 fun t ↦ (hv_deriv t i).continuousAt
    have hx_cont : ∀ k : V, Continuous (fun t ↦ x t k) :=
      fun k ↦ continuous_iff_continuousAt.2 fun t ↦
        (hasDerivAt_graphKuramotoFlow_coord G 0 K θ₀ t k).continuousAt
    fun_prop
  have hg'_bound : ∀ t ≥ (0 : ℝ), ‖g' t‖ ≤ 4 * (Fintype.card V : ℝ) * K ^ 3 := fun t _ ↦ by
    rw [Real.norm_eq_abs]; simp only [g', abs_mul, Nat.abs_ofNat]
    have hsum_le : |∑ i : V, v t i * a t i| ≤ (Fintype.card V : ℝ) * (K * (2 * K ^ 2)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun _ ↦ K * (2 * K ^ 2)) fun i _ ↦ ?_).trans ?_
      · rw [abs_mul]
        exact mul_le_mul (hv_bound t i) (ha_bound t i) (abs_nonneg _) hK.le
      · simp [Finset.sum_const, nsmul_eq_mul]
    calc 2 * |∑ i : V, v t i * a t i|
        ≤ 2 * ((Fintype.card V : ℝ) * (K * (2 * K ^ 2))) :=
          mul_le_mul_of_nonneg_left hsum_le zero_le_two
      _ = 4 * (Fintype.card V : ℝ) * K ^ 3 := by ring
  have hg_cont : Continuous g := continuous_iff_continuousAt.2 fun t ↦ (hg_deriv t).continuousAt
  have hg_int_Ioi : MeasureTheory.IntegrableOn g (Set.Ioi (0 : ℝ)) MeasureTheory.volume := by
    refine MeasureTheory.integrableOn_Ioi_of_intervalIntegral_norm_bounded
      (I := K * Fintype.card V / 2) (a := 0) (b := fun T : ℝ ↦ T)
      (fun T ↦ hg_cont.integrableOn_Ioc) Filter.tendsto_id ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with T _
    let U : ℝ → ℝ := fun t ↦ trigonometricLyapunov D (x t)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hasDerivAt_trigonometricLyapunov hD hN hK θ₀ t)
      ((hg_cont.const_mul _).intervalIntegrable 0 T)
    rw [intervalIntegral.integral_const_mul] at hftc
    rw [intervalIntegral.integral_congr fun t _ ↦ Real.norm_of_nonneg (hg_nonneg t)]
    have hU0 : U 0 ≤ 1 := trigonometricLyapunov_le_one hD (x 0)
    have hUT : 0 ≤ U T := trigonometricLyapunov_nonneg D (x T)
    have hKN2_pos : 0 < K * Fintype.card V / 2 := by positivity
    have hint_eq : ∫ t in (0 : ℝ)..T, g t = (K * Fintype.card V / 2) * (U 0 - U T) := by
      have h1 : -(2 / (K * Fintype.card V)) * ∫ t in (0 : ℝ)..T, g t = U T - U 0 := hftc
      field_simp [hK.ne', hN0] at h1 ⊢; linarith
    rw [hint_eq]; nlinarith
  have hbarbalat :=
    (ODE.tendsto_zero_of_integrableOn_of_hasDerivAt_add_bound
      (hg_int_Ioi.congr_set_ae MeasureTheory.Ioi_ae_eq_Ici.symm)
      (fun t _ ↦ hg_deriv t) MeasureTheory.integrableOn_zero
      hg'_cont.aestronglyMeasurable hg'_bound).2
  rw [tendsto_zero_iff_norm_tendsto_zero]
  rw [Metric.tendsto_atTop] at hbarbalat ⊢
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := hbarbalat (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨N₀, fun t ht ↦ ?_⟩
  have hgt : g t < ε ^ 2 := by
    have h1 := hN₀ t ht; rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hg_nonneg t)] at h1
  have hsq_t : ‖graphKuramotoField G 0 K (x t)‖ ^ 2 = g t := by
    rw [EuclideanSpace.real_norm_sq_eq]; rfl
  rw [Real.dist_eq, sub_zero, abs_norm]; dsimp [x] at hsq_t
  nlinarith [norm_nonneg (graphKuramotoField G 0 K (graphKuramotoFlow G 0 K t θ₀))]

/-- **Result 2 (coordinatewise equilibrium convergence)**: for every oscillator `i : V`,
`graphKuramotoVectorField G 0 K (graphKuramotoFlow G 0 K t θ₀) i → 0` as `t → ∞`. -/
theorem tendsto_graphKuramotoVectorField_zero_atTop {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hN : 2 ≤ Fintype.card V)
    {K : ℝ} (hK : 0 < K) (θ₀ : EuclideanSpace ℝ V) (i : V) :
    Filter.Tendsto
      (fun t ↦ graphKuramotoVectorField G 0 K (graphKuramotoFlow G 0 K t θ₀) i)
      Filter.atTop (nhds 0) :=
  ((EuclideanSpace.proj i : EuclideanSpace ℝ V →L[ℝ] ℝ).continuous.tendsto 0).comp
    (tendsto_graphKuramotoField_zero_atTop G hN hK θ₀)

end TrigonometricLyapunov

/-! ### 3. Quadratic Lyapunov Function and Orthogonal Projection onto `1_N^⊥` -/

section QuadraticLyapunov

/-- The quadratic Lyapunov candidate `U_2(θ) = (1 / 2) * ∑ i, ∑ j, (θ i - θ j)^2`. -/
noncomputable def quadraticLyapunov {V : Type*} [Fintype V] (θ : V → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, (θ i - θ j) ^ 2

theorem quadraticLyapunov_def {V : Type*} [Fintype V] (θ : V → ℝ) :
    quadraticLyapunov θ = (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, (θ i - θ j) ^ 2 :=
  rfl

/-- `quadraticLyapunov θ` is always nonnegative. -/
theorem quadraticLyapunov_nonneg {V : Type*} [Fintype V] (θ : V → ℝ) : 0 ≤ quadraticLyapunov θ :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- The orthogonal projection `θ_{1^⊥}` of `θ : V → ℝ` onto the mean-zero hyperplane `1_N^⊥`,
defined coordinatewise by `θ i - (∑ j, θ j) / Fintype.card V`. -/
noncomputable def orthOnePerp {V : Type*} [Fintype V] (θ : V → ℝ) (i : V) : ℝ :=
  θ i - (∑ j : V, θ j) / Fintype.card V

theorem orthOnePerp_def {V : Type*} [Fintype V] (θ : V → ℝ) :
    orthOnePerp θ = fun i ↦ θ i - (∑ j : V, θ j) / Fintype.card V :=
  rfl

@[simp, grind =]
theorem orthOnePerp_apply {V : Type*} [Fintype V] (θ : V → ℝ) (i : V) :
    orthOnePerp θ i = θ i - (∑ j : V, θ j) / Fintype.card V :=
  rfl

/-- On any nonempty finite vertex set, `orthOnePerp θ` has zero coordinate sum. -/
theorem sum_orthOnePerp {V : Type*} [Fintype V] [Nonempty V] (θ : V → ℝ) :
    ∑ i : V, orthOnePerp θ i = 0 := by
  have hN0 : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [orthOnePerp_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  field_simp [hN0]; ring

/-- Pairwise differences of `orthOnePerp θ` coincide with those of `θ`. -/
theorem orthOnePerp_sub_orthOnePerp {V : Type*} [Fintype V] (θ : V → ℝ) (i j : V) :
    orthOnePerp θ i - orthOnePerp θ j = θ i - θ j := by
  simp only [orthOnePerp_apply, sub_sub_sub_cancel_right]

/-- Complete-graph Laplacian identity `quadraticLyapunov θ = θ ⬝ᵥ (L_c *ᵥ θ)`. -/
theorem quadraticLyapunov_eq {V : Type*} [Fintype V] [DecidableEq V] (θ : V → ℝ) :
    quadraticLyapunov θ = θ ⬝ᵥ ((⊤ : SimpleGraph V).lapMatrix ℝ *ᵥ θ) := by
  rw [quadraticLyapunov_def, dotProduct_lapMatrix_top_mulVec_eq]
  have hsplit : ∀ i j : V, (θ i - θ j) ^ 2 = θ i ^ 2 - 2 * θ i * θ j + θ j ^ 2 := fun _ _ ↦ by ring
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  have hcomm : (∑ i : V, (Fintype.card V : ℝ) * θ i ^ 2) = (Fintype.card V : ℝ) * (θ ⬝ᵥ θ) := by
    simp [dotProduct, sq, Finset.mul_sum]
  have hcomm2 : ((Fintype.card V : ℝ) * ∑ j : V, θ j ^ 2) = (Fintype.card V : ℝ) * (θ ⬝ᵥ θ) := by
    simp [dotProduct, sq]
  have hcross : (∑ i : V, ∑ j : V, 2 * θ i * θ j) = 2 * (∑ v : V, θ v) ^ 2 := by
    simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, sq]
  rw [hcomm, hcomm2, hcross]; ring

/-- `L²` norm identity `quadraticLyapunov θ = Fintype.card V * ‖WithLp.toLp 2 (orthOnePerp θ)‖ ^ 2`.
-/
theorem quadraticLyapunov_eq_card_mul_norm_sq {V : Type*} [Fintype V] [Nonempty V] (θ : V → ℝ) :
    quadraticLyapunov θ = (Fintype.card V : ℝ) * ‖WithLp.toLp 2 (orthOnePerp θ)‖ ^ 2 := by
  classical
  have hN0 : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [quadraticLyapunov_eq, dotProduct_lapMatrix_top_mulVec_eq, EuclideanSpace.real_norm_sq_eq]
  simp only [orthOnePerp_apply]
  have hexp : ∀ i : V, (θ i - (∑ j : V, θ j) / Fintype.card V) ^ 2 =
      θ i ^ 2 - 2 * θ i * ((∑ j : V, θ j) / Fintype.card V) +
        ((∑ j : V, θ j) / Fintype.card V) ^ 2 := fun _ ↦ by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, sq]
  have hdot : (∑ i : V, θ i * θ i) = θ ⬝ᵥ θ := by simp [dotProduct]
  rw [hdot]; field_simp [hN0]; ring

/-- Pairwise phase differences are controlled by `√2 * ‖WithLp.toLp 2 (orthOnePerp θ)‖`. -/
theorem abs_sub_le_sqrt_two_mul_norm_orthOnePerp {V : Type*} [Fintype V] (θ : V → ℝ) (i j : V) :
    |θ i - θ j| ≤ Real.sqrt 2 * ‖WithLp.toLp 2 (orthOnePerp θ)‖ := by
  classical
  by_cases hij : i = j
  · subst hij; simp only [sub_self, abs_zero]; positivity
  · have hsq : (θ i - θ j) ^ 2 ≤ (Real.sqrt 2 * ‖WithLp.toLp 2 (orthOnePerp θ)‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt zero_le_two, EuclideanSpace.real_norm_sq_eq]
      have hsum2 : orthOnePerp θ i ^ 2 + orthOnePerp θ j ^ 2 ≤
          ∑ k : V, (WithLp.toLp 2 (orthOnePerp θ) k) ^ 2 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
        linarith [Finset.sum_nonneg (s := (Finset.univ.erase i).erase j)
          (fun k _ ↦ sq_nonneg (orthOnePerp θ k))]
      have hpair : (θ i - θ j) ^ 2 ≤ 2 * (orthOnePerp θ i ^ 2 + orthOnePerp θ j ^ 2) := by
        rw [← orthOnePerp_sub_orthOnePerp θ i j]
        nlinarith [sq_nonneg (orthOnePerp θ i + orthOnePerp θ j)]
      linarith
    exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (by positivity))

/-- If all pairwise differences satisfy `|θ i - θ j| ≤ M`, then
`‖WithLp.toLp 2 (orthOnePerp θ)‖ ≤ √(N / 2) * M`. -/
theorem norm_orthOnePerp_le_of_forall_abs_sub_le {V : Type*} [Fintype V] [Nonempty V]
    {θ : V → ℝ} {M : ℝ} (hM : 0 ≤ M) (h : ∀ i j : V, |θ i - θ j| ≤ M) :
    ‖WithLp.toLp 2 (orthOnePerp θ)‖ ≤ Real.sqrt ((Fintype.card V : ℝ) / 2) * M := by
  have hNpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hsq : ‖WithLp.toLp 2 (orthOnePerp θ)‖ ^ 2 ≤
      (Real.sqrt ((Fintype.card V : ℝ) / 2) * M) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hquad : quadraticLyapunov θ ≤ (1 / 2 : ℝ) * (Fintype.card V : ℝ) ^ 2 * M ^ 2 := by
      rw [quadraticLyapunov_def]
      calc (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, (θ i - θ j) ^ 2
          ≤ (1 / 2 : ℝ) * ∑ _i : V, ∑ _j : V, M ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
              sq_le_sq.2 (by rw [abs_of_nonneg hM]; exact h i j)) (by positivity)
        _ = (1 / 2 : ℝ) * (Fintype.card V : ℝ) ^ 2 * M ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
    rw [quadraticLyapunov_eq_card_mul_norm_sq] at hquad
    exact le_of_mul_le_mul_left (by linarith [show (1 / 2 : ℝ) * (Fintype.card V : ℝ) ^ 2 * M ^ 2 =
      (Fintype.card V : ℝ) * (((Fintype.card V : ℝ) / 2) * M ^ 2) by ring]) hNpos
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

private lemma incMatrix_mulVec_sin_eq_weightedIncidenceLaplacian {V : Type*} [Fintype V]
    [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj] (θ : V → ℝ) :
    (D.incMatrix ℝ *ᵥ fun e ↦ Real.sin (((D.incMatrix ℝ)ᵀ *ᵥ θ) e)) =
      weightedIncidenceLaplacian D (fun e ↦ Real.sinc (((D.incMatrix ℝ)ᵀ *ᵥ θ) e)) *ᵥ θ := by
  have hvec : (fun e : V × V ↦ Real.sin (((D.incMatrix ℝ)ᵀ *ᵥ θ) e)) =
      Matrix.diagonal (fun e ↦ Real.sinc (((D.incMatrix ℝ)ᵀ *ᵥ θ) e)) *ᵥ
        ((D.incMatrix ℝ)ᵀ *ᵥ θ) := by
    ext e; simp only [Matrix.mulVec_diagonal]
    set z : ℝ := ((D.incMatrix ℝ)ᵀ *ᵥ θ) e
    by_cases hz : z = 0
    · simp [hz]
    · rw [Real.sinc_of_ne_zero hz, div_mul_cancel₀ _ hz]
  rw [hvec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, weightedIncidenceLaplacian_def]

/-- Time-derivative identity for `quadraticLyapunov` along the zero-frequency graph Kuramoto
flow `graphKuramotoFlow G 0 K`. -/
theorem hasDerivAt_quadraticLyapunov {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {D : Digraph V} {G : SimpleGraph V} [DecidableRel D.Adj] [DecidableRel G.Adj]
    (hD : D.IsOrientationOf G) (K : ℝ) (θ₀ : EuclideanSpace ℝ V) (t : ℝ) :
    HasDerivAt (fun s ↦ quadraticLyapunov (graphKuramotoFlow G 0 K s θ₀))
      (-(2 * K) * ((graphKuramotoFlow G 0 K t θ₀) ⬝ᵥ
        (weightedIncidenceLaplacian D
          (fun e ↦ Real.sinc (((D.incMatrix ℝ)ᵀ *ᵥ (graphKuramotoFlow G 0 K t θ₀)) e)) *ᵥ
            (graphKuramotoFlow G 0 K t θ₀)))) t := by
  let x : ℝ → EuclideanSpace ℝ V := fun s ↦ graphKuramotoFlow G 0 K s θ₀
  let v : V → ℝ := graphKuramotoVectorField G 0 K (x t)
  have hxi : ∀ i : V, HasDerivAt (fun s ↦ x s i) (v i) t :=
    fun i ↦ hasDerivAt_graphKuramotoFlow_coord G 0 K θ₀ t i
  have hsum_v : ∑ i : V, v i = 0 := by simpa [v] using sum_graphKuramotoVectorField G 0 K (x t)
  have heach : ∀ i j : V,
      HasDerivAt (fun s ↦ (x s i - x s j) ^ 2) (2 * (x t i - x t j) * (v i - v j)) t :=
    fun i j ↦ (((hxi i).sub (hxi j)).pow 2).congr_deriv
      (by simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Pi.sub_apply])
  have hderiv := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ heach i j).const_mul (1 / 2 : ℝ)
  have hN0 : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine hderiv.congr_deriv ?_
  have hrhs1 : (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, 2 * (x t i - x t j) * (v i - v j) =
      2 * (Fintype.card V : ℝ) * ((x t : V → ℝ) ⬝ᵥ v) := by
    have hexp : ∀ i j : V, 2 * (x t i - x t j) * (v i - v j) =
        2 * (x t i * v i) - 2 * (x t i * v j) - 2 * (x t j * v i) + 2 * (x t j * v j) :=
      fun _ _ ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    have h1 : (∑ i : V, (Fintype.card V : ℝ) * (2 * (x t i * v i))) =
        2 * (Fintype.card V : ℝ) * ((x t : V → ℝ) ⬝ᵥ v) := by
      simp only [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have h2 : ((Fintype.card V : ℝ) * ∑ j : V, 2 * (x t j * v j)) =
        2 * (Fintype.card V : ℝ) * ((x t : V → ℝ) ⬝ᵥ v) := by
      simp only [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have h3 : (∑ i : V, ∑ j : V, 2 * (x t i * v j)) = 0 := by
      simp_rw [← Finset.mul_sum, hsum_v, mul_zero, Finset.sum_const_zero]; norm_num
    have h4 : (∑ i : V, ∑ j : V, 2 * (x t j * v i)) = 0 := by
      rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, hsum_v, mul_zero, Finset.sum_const_zero]
      norm_num
    rw [h1, h2, h3, h4]; ring
  have hvf : v = -(K / Fintype.card V) •
      (weightedIncidenceLaplacian D
        (fun e ↦ Real.sinc (((D.incMatrix ℝ)ᵀ *ᵥ (x t)) e)) *ᵥ (x t)) := by
    rw [← incMatrix_mulVec_sin_eq_weightedIncidenceLaplacian D (x t)]
    ext i
    have hinc := congr_fun (graphKuramotoVectorField_eq_incMatrix hD 0 K (x t)) i
    simp only [v, Pi.sub_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at hinc ⊢
    rw [hinc]; ring
  rw [hrhs1, hvf, dotProduct_smul, smul_eq_mul]; field_simp [hN0]; ring

/-- Time-derivative identity for `‖WithLp.toLp 2 (orthOnePerp (graphKuramotoFlow G 0 K t θ₀))‖^2`
along the zero-frequency graph Kuramoto flow. -/
theorem hasDerivAt_norm_sq_orthOnePerp {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {D : Digraph V} {G : SimpleGraph V} [DecidableRel D.Adj] [DecidableRel G.Adj]
    (hD : D.IsOrientationOf G) (K : ℝ) (θ₀ : EuclideanSpace ℝ V) (t : ℝ) :
    HasDerivAt (fun s ↦ ‖WithLp.toLp 2 (orthOnePerp (graphKuramotoFlow G 0 K s θ₀))‖ ^ 2)
      (-(2 * K / Fintype.card V) * ((graphKuramotoFlow G 0 K t θ₀) ⬝ᵥ
        (weightedIncidenceLaplacian D
          (fun e ↦ Real.sinc (((D.incMatrix ℝ)ᵀ *ᵥ (graphKuramotoFlow G 0 K t θ₀)) e)) *ᵥ
            (graphKuramotoFlow G 0 K t θ₀)))) t := by
  have hN0 : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hfn : (fun s ↦ ‖WithLp.toLp 2 (orthOnePerp (graphKuramotoFlow G 0 K s θ₀))‖ ^ 2) =
      fun s ↦ (Fintype.card V : ℝ)⁻¹ * quadraticLyapunov (graphKuramotoFlow G 0 K s θ₀) := by
    ext s; rw [quadraticLyapunov_eq_card_mul_norm_sq]; field_simp [hN0]
  rw [hfn]
  refine
    ((hasDerivAt_quadraticLyapunov hD K θ₀ t).const_mul ((Fintype.card V : ℝ)⁻¹)).congr_deriv ?_
  field_simp [hN0]

end QuadraticLyapunov

/-! ### 4. Half-Pi Phase Box Invariance and Local Exponential Synchronization -/

section LocalExponentialSynchronization

private theorem continuous_finset_sup' {α : Type*}
    (s : Finset α) (hs : s.Nonempty) (f : α → ℝ → ℝ) (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous (fun t ↦ s.sup' hs (fun a ↦ f a t)) := by
  classical
  induction s using Finset.induction with
  | empty => exact False.elim (Finset.not_nonempty_empty hs)
  | insert a s' ha ih =>
      by_cases hs' : s'.Nonempty
      · have hcons : (fun t ↦ (insert a s').sup' hs (fun b ↦ f b t)) =
            fun t ↦ f a t ⊔ s'.sup' hs' (fun b ↦ f b t) := by
          ext t; exact Finset.sup'_insert hs' (fun b ↦ f b t)
        rw [hcons]
        exact (hf a (Finset.mem_insert_self a s')).sup'
          (ih hs' fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
      · rw [Finset.not_nonempty_iff_eq_empty] at hs'; subst hs'
        simpa using hf a (Finset.mem_insert_self a ∅)

private lemma Ioo_mem_nhdsWithin_Iio {a : ℝ} (ha : 0 < a) :
    Set.Ioo 0 a ∈ nhdsWithin a (Set.Iio a) :=
  Filter.mem_of_superset (inter_mem_nhdsWithin (Set.Iio a) (Ioi_mem_nhds ha))
    fun _ hr ↦ ⟨hr.2, hr.1⟩

private lemma neBot_nhdsWithin_Iio (a : ℝ) : (nhdsWithin a (Set.Iio a)).NeBot :=
  ⟨fun hbot ↦ Set.not_nonempty_empty
    (Filter.nonempty_of_mem (hbot.symm ▸ (Filter.mem_bot : (∅ : Set ℝ) ∈ (⊥ : Filter ℝ))))⟩

/-- Positive invariance of the closed phase box `{θ | ∀ i j, |θ i - θ j| ≤ π / 2}` along
`graphKuramotoFlow G 0 K` for `K ≥ 0`. -/
theorem phaseBox_halfPi_positively_invariant {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {K : ℝ} (hK : 0 ≤ K)
    (θ₀ : EuclideanSpace ℝ V) (hθ₀ : ∀ i j : V, |θ₀ i - θ₀ j| ≤ Real.pi / 2)
    {t : ℝ} (ht : 0 ≤ t) (i j : V) :
    |graphKuramotoFlow G 0 K t θ₀ i - graphKuramotoFlow G 0 K t θ₀ j| ≤ Real.pi / 2 := by
  classical
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simpa using hθ₀ i j
  let x : ℝ → EuclideanSpace ℝ V := fun s ↦ graphKuramotoFlow G 0 K s θ₀
  have hKN_nonneg : 0 ≤ K / Fintype.card V := div_nonneg hK (Nat.cast_nonneg _)
  suffices hall : ∀ s ≥ (0 : ℝ), ∀ a b : V, x s a - x s b ≤ Real.pi / 2 by
    rw [abs_le]; exact ⟨by linarith [hall t ht j i], hall t ht i j⟩
  intro t₁ ht₁
  rcases eq_or_lt_of_le ht₁ with rfl | ht₁_pos
  · intro a b; simpa [x] using (abs_le.mp (hθ₀ a b)).2
  by_contra hnot; push Not at hnot
  obtain ⟨a₀, b₀, hab₀⟩ := hnot
  let univProd : Finset (V × V) := Finset.univ
  have huniv_ne : univProd.Nonempty := ⟨(a₀, b₀), Finset.mem_univ _⟩
  let m : ℝ → ℝ := fun s ↦ univProd.sup' huniv_ne (fun p : V × V ↦ x s p.1 - x s p.2)
  have hm_cont : Continuous m :=
    continuous_finset_sup' univProd huniv_ne (fun p s ↦ x s p.1 - x s p.2) fun p _ ↦
      (continuous_iff_continuousAt.2 fun s ↦
        (hasDerivAt_graphKuramotoFlow_coord G 0 K θ₀ s p.1).continuousAt).sub
        (continuous_iff_continuousAt.2 fun s ↦
          (hasDerivAt_graphKuramotoFlow_coord G 0 K θ₀ s p.2).continuousAt)
  have hm0 : m 0 ≤ Real.pi / 2 :=
    Finset.sup'_le huniv_ne _ fun p _ ↦ by simpa [x] using (abs_le.mp (hθ₀ p.1 p.2)).2
  have hm1 : Real.pi / 2 < m t₁ := lt_of_lt_of_le hab₀
    (Finset.le_sup' (fun p : V × V ↦ x t₁ p.1 - x t₁ p.2) (Finset.mem_univ (a₀, b₀)))
  set M : ℝ := (Real.pi / 2 + min (m t₁) Real.pi) / 2
  have hpi_half_lt : Real.pi / 2 < Real.pi := half_lt_self Real.pi_pos
  have hM_gt : Real.pi / 2 < M := by dsimp [M]; linarith [lt_min hm1 hpi_half_lt]
  have hM_lt_pi : M < Real.pi := by dsimp [M]; linarith [min_le_right (m t₁) Real.pi, Real.pi_pos]
  have hM_lt_mt1 : M < m t₁ := by
    dsimp [M]; linarith [min_le_left (m t₁) Real.pi, lt_min hm1 hpi_half_lt]
  let S₁ : Set ℝ := {s ∈ Set.Icc 0 t₁ | M ≤ m s}
  have hS₁_ne : S₁.Nonempty := ⟨t₁, ⟨⟨ht₁, le_rfl⟩, hM_lt_mt1.le⟩⟩
  have hS₁_bdd : BddBelow S₁ := ⟨0, fun _ hs ↦ hs.1.1⟩
  have hS₁_closed : IsClosed S₁ := isClosed_Icc.inter (isClosed_le continuous_const hm_cont)
  set t₂ : ℝ := sInf S₁
  have ht₂_mem : t₂ ∈ S₁ := hS₁_closed.csInf_mem hS₁_ne hS₁_bdd
  have ht₂_pos : 0 < t₂ := by
    rcases eq_or_lt_of_le ht₂_mem.1.1 with h0 | hpos
    · have := ht₂_mem.2; rw [← h0] at this; linarith
    · exact hpos
  have hm_le_M : ∀ s ∈ Set.Icc 0 t₂, m s ≤ M := by
    intro s hs
    rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · have := neBot_nhdsWithin_Iio t₂
      refine le_of_tendsto hm_cont.continuousWithinAt
        (Filter.eventually_of_mem (Ioo_mem_nhdsWithin_Iio ht₂_pos) fun r hr ↦ ?_)
      have hr_not : r ∉ S₁ := notMem_of_lt_csInf hr.2 hS₁_bdd
      by_contra hgt; push Not at hgt
      exact hr_not ⟨⟨hr.1.le, hr.2.le.trans ht₂_mem.1.2⟩, hgt.le⟩
    · have hs_not : s ∉ S₁ := notMem_of_lt_csInf hlt hS₁_bdd
      by_contra hgt; push Not at hgt
      exact hs_not ⟨⟨hs.1, hlt.le.trans ht₂_mem.1.2⟩, hgt.le⟩
  let w : ℝ → ℝ := fun s ↦ Real.exp (-s) * (m s - Real.pi / 2)
  have hw_cont : Continuous w := by fun_prop
  have hw0 : w 0 ≤ 0 := by dsimp [w]; rw [neg_zero, Real.exp_zero, one_mul]; linarith
  have hwt₂_pos : 0 < w t₂ := mul_pos (Real.exp_pos _) (by linarith [ht₂_mem.2])
  let S₂ : Set ℝ := {s ∈ Set.Icc 0 t₂ | w t₂ ≤ w s}
  have hS₂_ne : S₂.Nonempty := ⟨t₂, ⟨⟨ht₂_pos.le, le_rfl⟩, le_rfl⟩⟩
  have hS₂_bdd : BddBelow S₂ := ⟨0, fun _ hs ↦ hs.1.1⟩
  have hS₂_closed : IsClosed S₂ := isClosed_Icc.inter (isClosed_le continuous_const hw_cont)
  set tStar : ℝ := sInf S₂
  have htStar_mem : tStar ∈ S₂ := hS₂_closed.csInf_mem hS₂_ne hS₂_bdd
  have htStar_pos : 0 < tStar := by
    rcases eq_or_lt_of_le htStar_mem.1.1 with h0 | hpos
    · have := htStar_mem.2; rw [← h0] at this; linarith
    · exact hpos
  have hm_tStar_gt : Real.pi / 2 < m tStar := by
    have hpos_w : 0 < Real.exp (-tStar) * (m tStar - Real.pi / 2) :=
      lt_of_lt_of_le hwt₂_pos htStar_mem.2
    linarith [(mul_pos_iff_of_pos_left (Real.exp_pos _)).mp hpos_w]
  have hm_tStar_lt_pi : m tStar < Real.pi := lt_of_le_of_lt (hm_le_M tStar htStar_mem.1) hM_lt_pi
  obtain ⟨p, -, hp_eq⟩ :=
    Finset.exists_mem_eq_sup' huniv_ne (fun q : V × V ↦ x tStar q.1 - x tStar q.2)
  set i : V := p.1; set j : V := p.2
  have hij_eq : x tStar i - x tStar j = m tStar := hp_eq.symm
  have hmax_pair : ∀ a b : V, x tStar a - x tStar b ≤ x tStar i - x tStar j := fun a b ↦ by
    rw [hij_eq]
    exact Finset.le_sup' (fun q : V × V ↦ x tStar q.1 - x tStar q.2) (Finset.mem_univ (a, b))
  let f : ℝ → ℝ := fun s ↦ x s i - x s j
  set d : ℝ :=
    graphKuramotoVectorField G 0 K (x tStar) i - graphKuramotoVectorField G 0 K (x tStar) j
  have hf_deriv : HasDerivAt f d tStar :=
    (hasDerivAt_graphKuramotoFlow_coord G 0 K θ₀ tStar i).sub
      (hasDerivAt_graphKuramotoFlow_coord G 0 K θ₀ tStar j)
  have hd_nonpos : d ≤ 0 := by
    have hsi : 0 ≤ ∑ k ∈ G.neighborFinset i, Real.sin (x tStar i - x tStar k) :=
      Finset.sum_nonneg fun k _ ↦ Real.sin_nonneg_of_nonneg_of_le_pi
        (by linarith [hmax_pair k j]) (by linarith [hmax_pair i k, hij_eq, hm_tStar_lt_pi])
    have hsj : ∑ k ∈ G.neighborFinset j, Real.sin (x tStar j - x tStar k) ≤ 0 := by
      refine Finset.sum_nonpos fun k _ ↦ ?_
      rw [show x tStar j - x tStar k = -(x tStar k - x tStar j) by ring, Real.sin_neg]
      have hpos_sin : 0 ≤ Real.sin (x tStar k - x tStar j) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hmax_pair i k])
          (by linarith [hmax_pair k j, hij_eq, hm_tStar_lt_pi])
      linarith
    simp only [d, graphKuramotoVectorField_apply, Pi.zero_apply, zero_sub]; nlinarith
  let g : ℝ → ℝ := fun s ↦ Real.exp (-s) * (f s - Real.pi / 2)
  have hg_deriv : HasDerivAt g (Real.exp (-tStar) * (d - (f tStar - Real.pi / 2))) tStar := by
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-tStar)) tStar :=
      ((Real.hasDerivAt_exp (-tStar)).comp tStar (hasDerivAt_id tStar).neg).congr_deriv (by ring)
    exact (hexp.mul (hf_deriv.sub_const (Real.pi / 2))).congr_deriv (by ring)
  have hg_deriv_nonneg : 0 ≤ Real.exp (-tStar) * (d - (f tStar - Real.pi / 2)) := by
    have := neBot_nhdsWithin_Iio tStar
    have htend : Filter.Tendsto (slope g tStar) (nhdsWithin tStar (Set.Iio tStar))
        (nhds (Real.exp (-tStar) * (d - (f tStar - Real.pi / 2)))) := by
      have h :=
        (hasDerivWithinAt_iff_tendsto_slope (s := Set.Iio tStar)).mp hg_deriv.hasDerivWithinAt
      rwa [Set.sdiff_singleton_eq_self (by simp)] at h
    refine ge_of_tendsto htend
      (Filter.eventually_of_mem (Ioo_mem_nhdsWithin_Iio htStar_pos) fun s hs ↦ ?_)
    rw [slope_def_field]
    have hs_not : s ∉ S₂ := notMem_of_lt_csInf hs.2 hS₂_bdd
    have hws_lt : w s < w tStar := by
      by_contra hge; push Not at hge
      exact hs_not ⟨⟨hs.1.le, hs.2.le.trans htStar_mem.1.2⟩, htStar_mem.2.trans hge⟩
    have hfs_le : f s ≤ m s :=
      Finset.le_sup' (fun q : V × V ↦ x s q.1 - x s q.2) (Finset.mem_univ (i, j))
    have hgs_le : g s ≤ w s :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right hfs_le _) (Real.exp_pos _).le
    have hgtStar : g tStar = w tStar := by dsimp [g, w, f]; rw [hij_eq]
    exact div_nonneg_of_nonpos (sub_nonpos.mpr (by linarith)) (sub_neg.mpr hs.2).le
  have hg_deriv_neg : Real.exp (-tStar) * (d - (f tStar - Real.pi / 2)) < 0 :=
    mul_neg_of_pos_of_neg (Real.exp_pos _) (by dsimp [f]; linarith)
  linarith

/-- **Result 2 (exponential convergence on the `π / 2` phase box)**: if `G` is a connected simple
graph with `2 ≤ Fintype.card V`, `K > 0`, and `∀ i j, |θ₀ i - θ₀ j| ≤ π / 2`, then along
`θ(t) = graphKuramotoFlow G 0 K t θ₀` for all `t ≥ 0` with `α = (2 * K / (π * N)) * λ_2(L)`:
1. `‖WithLp.toLp 2 (orthOnePerp (θ(t)))‖ ≤ exp (-α * t) * ‖WithLp.toLp 2 (orthOnePerp θ₀)‖`, and
2. `|θ_i(t) - θ_j(t)| ≤ √2 * exp (-α * t) * ‖WithLp.toLp 2 (orthOnePerp θ₀)‖`. -/
theorem exponential_convergence_of_phaseBox_halfPi {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (hN : 2 ≤ Fintype.card V)
    {K : ℝ} (hK : 0 < K) (θ₀ : EuclideanSpace ℝ V)
    (hθ₀ : ∀ i j : V, |θ₀ i - θ₀ j| ≤ Real.pi / 2) {t : ℝ} (ht : 0 ≤ t) :
    ‖WithLp.toLp 2 (orthOnePerp (graphKuramotoFlow G 0 K t θ₀))‖ ≤
        Real.exp (-(2 * K / (Real.pi * Fintype.card V) * G.algebraicConnectivity) * t) *
          ‖WithLp.toLp 2 (orthOnePerp θ₀)‖ ∧
      ∀ i j : V, |graphKuramotoFlow G 0 K t θ₀ i - graphKuramotoFlow G 0 K t θ₀ j| ≤
        Real.sqrt 2 *
          (Real.exp (-(2 * K / (Real.pi * Fintype.card V) * G.algebraicConnectivity) * t) *
            ‖WithLp.toLp 2 (orthOnePerp θ₀)‖) := by
  classical
  have : Nonempty V := hG.nonempty
  obtain ⟨D, hD⟩ := SimpleGraph.exists_isOrientationOf G
  have hNpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (by omega)
  let x : ℝ → EuclideanSpace ℝ V := fun s ↦ graphKuramotoFlow G 0 K s θ₀
  let y : ℝ → ℝ := fun s ↦ ‖WithLp.toLp 2 (orthOnePerp (x s))‖ ^ 2
  set α : ℝ := 2 * K / (Real.pi * Fintype.card V) * G.algebraicConnectivity
  have hy_deriv : ∀ s ≥ (0 : ℝ), deriv y s ≤ -(2 * α) * y s := fun s hs ↦ by
    let w : V × V → ℝ := fun e ↦ Real.sinc (((D.incMatrix ℝ)ᵀ *ᵥ (x s)) e)
    rw [(hasDerivAt_norm_sq_orthOnePerp hD K θ₀ s).deriv]
    have hw_lower : ∀ e : V × V, D.Adj e.1 e.2 → 2 / Real.pi ≤ w e := fun e he ↦ by
      have harg : ((D.incMatrix ℝ)ᵀ *ᵥ (x s)) e = x s e.2 - x s e.1 := by
        rw [D.incMatrix_transpose_mulVec_apply ℝ (x s) e]; simp [he, hD.isLoopless.ne_of_adj he]
      have habs : |((D.incMatrix ℝ)ᵀ *ᵥ (x s)) e| ≤ Real.pi / 2 := by
        rw [harg]; exact phaseBox_halfPi_positively_invariant G hK.le θ₀ hθ₀ hs e.2 e.1
      rw [← Real.sinc_pi_div_two]
      exact Real.sinc_le_sinc_of_abs_le (by rwa [abs_of_pos Real.pi_div_two_pos])
        (by rw [abs_of_pos Real.pi_div_two_pos]; linarith [Real.pi_pos])
    have horth_mul : weightedIncidenceLaplacian D w *ᵥ orthOnePerp (x s) =
        weightedIncidenceLaplacian D w *ᵥ (x s) := by
      have hsub : orthOnePerp (x s) =
          (x s : V → ℝ) - fun _ ↦ (∑ j : V, x s j) / Fintype.card V := rfl
      rw [hsub, Matrix.mulVec_sub, weightedIncidenceLaplacian_mulVec_const, sub_zero]
    have horth_quad : orthOnePerp (x s) ⬝ᵥ (weightedIncidenceLaplacian D w *ᵥ orthOnePerp (x s)) =
        (x s : V → ℝ) ⬝ᵥ (weightedIncidenceLaplacian D w *ᵥ (x s)) := by
      rw [horth_mul]
      have hsub : orthOnePerp (x s) =
          (x s : V → ℝ) - fun _ ↦ (∑ j : V, x s j) / Fintype.card V := rfl
      rw [hsub, sub_dotProduct]
      have hconst_dot : (fun _ : V ↦ (∑ j : V, x s j) / Fintype.card V) ⬝ᵥ
          (weightedIncidenceLaplacian D w *ᵥ (x s)) = 0 := by
        simp only [dotProduct, ← Finset.mul_sum, sum_weightedIncidenceLaplacian_mulVec, mul_zero]
      rw [hconst_dot, sub_zero]
    have hray := weightedIncidenceLaplacian_rayleigh_ge_algebraicConnectivity hD
      (by positivity) hw_lower (sum_orthOnePerp (x s))
    rw [horth_quad] at hray
    have hydot : orthOnePerp (x s) ⬝ᵥ orthOnePerp (x s) = y s := by
      dsimp [y]; rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]
    rw [hydot] at hray
    have hmul := mul_le_mul_of_nonneg_left hray (by positivity : 0 ≤ 2 * K / Fintype.card V)
    have halg : (2 * K / Fintype.card V) * ((2 / Real.pi) * G.algebraicConnectivity * y s) =
        2 * α * y s := by dsimp [α]; field_simp [Real.pi_ne_zero, hNpos.ne']
    linarith
  let z : ℝ → ℝ := fun s ↦ Real.exp (2 * α * s) * y s
  have hz_deriv : ∀ s : ℝ, HasDerivAt z (Real.exp (2 * α * s) * (2 * α * y s + deriv y s)) s :=
    fun s ↦ by
      have hexp :
          HasDerivAt (fun r : ℝ ↦ Real.exp (2 * α * r)) (Real.exp (2 * α * s) * (2 * α)) s :=
        ((Real.hasDerivAt_exp (2 * α * s)).comp s ((hasDerivAt_id s).const_mul (2 * α))).congr_deriv
          (by ring)
      have hy_at := (hasDerivAt_norm_sq_orthOnePerp hD K θ₀ s).differentiableAt.hasDerivAt
      exact (hexp.mul hy_at).congr_deriv (by ring)
  have hz_anti : AntitoneOn z (Set.Ici (0 : ℝ)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (continuous_iff_continuousAt.2 fun s ↦ (hz_deriv s).continuousAt).continuousOn
      (fun s _ ↦ (hz_deriv s).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
    rw [interior_Ici] at hs; rw [(hz_deriv s).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [hy_deriv s hs.le])
  have hzt_le : z t ≤ z 0 := hz_anti le_rfl ht ht
  have hy0 : z 0 = ‖WithLp.toLp 2 (orthOnePerp θ₀)‖ ^ 2 := by simp [z, y, x]
  have hyt_sq : ‖WithLp.toLp 2 (orthOnePerp (x t))‖ ^ 2 ≤
      (Real.exp (-α * t) * ‖WithLp.toLp 2 (orthOnePerp θ₀)‖) ^ 2 := by
    have h1 : Real.exp (2 * α * t) * y t ≤ ‖WithLp.toLp 2 (orthOnePerp θ₀)‖ ^ 2 := by
      linarith [hzt_le, hy0]
    have h2 : y t ≤ Real.exp (-(2 * α * t)) * ‖WithLp.toLp 2 (orthOnePerp θ₀)‖ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-(2 * α * t))).le
      rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hmul
    have hexp_sq : Real.exp (-(2 * α * t)) = Real.exp (-α * t) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [hexp_sq, ← mul_pow] at h2; exact h2
  have hnorm_bound : ‖WithLp.toLp 2 (orthOnePerp (x t))‖ ≤
      Real.exp (-α * t) * ‖WithLp.toLp 2 (orthOnePerp θ₀)‖ :=
    (abs_le_of_sq_le_sq' hyt_sq (by positivity)).2
  exact ⟨hnorm_bound, fun i j ↦ (abs_sub_le_sqrt_two_mul_norm_orthOnePerp (x t) i j).trans
    (mul_le_mul_of_nonneg_left hnorm_bound (Real.sqrt_nonneg 2))⟩

/-- **Result 2 (local asymptotic stability and exponential synchronization rate)**: for any
connected simple graph `G` with `2 ≤ Fintype.card V` and coupling `K > 0`, the synchronized state is
locally asymptotically stable: for any initial configuration `θ₀` in the `L²` neighborhood
`‖WithLp.toLp 2 (orthOnePerp θ₀)‖ ≤ π / (2 * √2)`, the exponential rate
`α = (2 * K / (π * N)) * λ_2(L)` is strictly positive and every trajectory satisfies
`‖WithLp.toLp 2 (orthOnePerp (θ(t)))‖ ≤ exp (-α * t) * ‖WithLp.toLp 2 (orthOnePerp θ₀)‖` and
`|θ_i(t) - θ_j(t)| ≤ √2 * exp (-α * t) * ‖WithLp.toLp 2 (orthOnePerp θ₀)‖` for all `t ≥ 0`.

Note: `main.tex` line 302 contains a minor typographical `<` vs `>`
slip (`\lambda_2(B W(\phi) B^T) \le (2/\pi) \lambda_2(B B^T)` instead of `\ge`), whereas line 300
and Result 2's convergence rate `(2K / \pi N)\lambda_2(L)` use the true lower bound
`\lambda_2(B W(\phi) B^T) \ge (2/\pi) \lambda_2(B B^T)`
(`weightedIncidenceLaplacian_rayleigh_ge_algebraicConnectivity`). -/
theorem exponential_convergence_to_synchronized_state {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (hN : 2 ≤ Fintype.card V)
    {K : ℝ} (hK : 0 < K) (θ₀ : EuclideanSpace ℝ V)
    (hθ₀ : ‖WithLp.toLp 2 (orthOnePerp θ₀)‖ ≤ Real.pi / (2 * Real.sqrt 2)) :
    0 < 2 * K / (Real.pi * Fintype.card V) * G.algebraicConnectivity ∧
      ∀ t ≥ (0 : ℝ),
        ‖WithLp.toLp 2 (orthOnePerp (graphKuramotoFlow G 0 K t θ₀))‖ ≤
            Real.exp (-(2 * K / (Real.pi * Fintype.card V) * G.algebraicConnectivity) * t) *
              ‖WithLp.toLp 2 (orthOnePerp θ₀)‖ ∧
          ∀ i j : V, |graphKuramotoFlow G 0 K t θ₀ i - graphKuramotoFlow G 0 K t θ₀ j| ≤
            Real.sqrt 2 *
              (Real.exp (-(2 * K / (Real.pi * Fintype.card V) * G.algebraicConnectivity) * t) *
                ‖WithLp.toLp 2 (orthOnePerp θ₀)‖) := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hNpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (by omega)
  have halg_pos : 0 < G.algebraicConnectivity := by
    rw [← G.ascLapEigenvalue_one_eq_algebraicConnectivity]
    exact hG.ascLapEigenvalue_one_pos
  have hbox : ∀ i j : V, |θ₀ i - θ₀ j| ≤ Real.pi / 2 := fun i j ↦ by
    have h1 := abs_sub_le_sqrt_two_mul_norm_orthOnePerp (θ₀ : V → ℝ) i j
    have h2 : Real.sqrt 2 * ‖WithLp.toLp 2 (orthOnePerp θ₀)‖ ≤
        Real.sqrt 2 * (Real.pi / (2 * Real.sqrt 2)) :=
      mul_le_mul_of_nonneg_left hθ₀ (Real.sqrt_nonneg 2)
    have h3 : Real.sqrt 2 * (Real.pi / (2 * Real.sqrt 2)) = Real.pi / 2 := by
      have hsqrt_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
      field_simp [hsqrt_ne]
    linarith
  exact ⟨by positivity, fun t ht ↦ exponential_convergence_of_phaseBox_halfPi G hG hN hK θ₀ hbox ht⟩

end LocalExponentialSynchronization

end Papers.arxiv_2411_17925
