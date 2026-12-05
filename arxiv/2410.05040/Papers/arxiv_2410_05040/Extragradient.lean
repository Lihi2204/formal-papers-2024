module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel R. Barrenechea, Tristan Pryer, Alex
   Trenam, "A nodally bound-preserving discontinuous Galerkin method for the drift-diffusion
   equation", arXiv:2410.05040v1, https://arxiv.org/abs/2410.05040v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.VariationalInequality

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Section 6: Korpelevich Extragradient Method for Variational Inequalities

This module formalizes the classical Korpelevich extragradient method used in Section 6
(`sec:numerics`, `\eqref{eq:iteration}`) of Barrenechea, Pryer, and Trenam (`arXiv:2410.05040`)
to solve the discrete variational inequality at each time step of the nodally bound-preserving
discontinuous Galerkin scheme.

## Main declarations

- `extragradientPred`, `extragradientStep`, `extragradientSeq`, `extragradientPredSeq`:
  predictor step `v^m = P_K(u^{m-1} - γ G u^{m-1})`, corrector step
  `u^m = P_K(u^{m-1} - γ G v^m)`, and `Nat.rec` iterate sequences over any nonempty complete
  convex subset `K` of a real inner product space `E`, built on `GameTheory.hilbertProjection`.
- `extragradientPred_eq_self_of_isVI`, `extragradientStep_eq_self_of_isVI`,
  `isVariationalInequalitySol_of_extragradientStep_eq_self`, `extragradientStep_eq_self_iff_isVI`:
  fixed-point equivalence with `GameTheory.IsVariationalInequalitySol K G`.
- `norm_extragradientStep_sub_pred_le`, `norm_extragradientStep_sub_le`,
  `korpelevich_fejer_sq`, `korpelevich_fejer_sq_both`, `extragradientSeq_fejer_noninc`,
  `extragradientSeq_summable_pred_sub_sq`, `extragradientSeq_summable_step_sq`,
  `extragradientSeq_step_tendsto_zero`, `extragradientSeq_stopping_rule`:
  Korpelevich Fejér-monotonicity descent estimate, residual summability, and justification of the
  finite-step tolerance stopping rule `‖u^m - u^{m-1}‖ < tol`.
- `tendsto_extragradientSeq_of_finiteDimensional`, `korpelevich_stronglyMonotone_contract`,
  `tendsto_extragradientSeq_of_stronglyMonotone`, `norm_extragradientSeq_sub_le_of_mem`:
  full convergence for monotone Lipschitz operators in finite-dimensional spaces and explicit
  geometric convergence for strongly monotone Lipschitz operators in arbitrary real inner product
  spaces (including infinite-dimensional Hilbert spaces).
- `affineVI_extragradient`, `nodalBoxSet`, `nodalBoxProj`, `nodalBoxProj_eq_hilbertProjection`,
  `nodalNonnegSet`, `nodalNonnegProj`, `nodalNonnegProj_eq_hilbertProjection`:
  instantiation to coercive bounded affine systems `u ↦ A u - L` and identification of the
  nodal clamping projection `𝒫` with `GameTheory.hilbertProjection` onto nodal bound sets in
  `EuclideanSpace ℝ (Fin n)`.

## Source correspondence

Anchored to `BAIL_proceedings_clean.tex`:
- Section 6 (`\label{sec:numerics}`, `\label{eq:iteration}`): predictor-corrector extragradient
  iteration, stopping criterion `‖u^m - u^{m-1}‖ < tol`, affine system `A u - L`, and nodal
  clamping projection `𝒫(z_i) = min(M, max(0, z_i))`.

## Source clarifications

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2410_05040

open Filter
open scoped Topology

section ExtragradientDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- One-step Korpelevich predictor `P_K(u - γ • G u)` onto a nonempty complete convex set `K`. -/
def extragradientPred (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (G : E → E) (γ : ℝ) (u : E) : E :=
  GameTheory.hilbertProjection K hne hcomp hconv (u - γ • G u)

/-- Definitional unfolding of `extragradientPred`. -/
theorem extragradientPred_def (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (G : E → E) (γ : ℝ) (u : E) :
    extragradientPred K hne hcomp hconv G γ u =
      GameTheory.hilbertProjection K hne hcomp hconv (u - γ • G u) :=
  rfl

/-- Every Korpelevich predictor point lies in `K`. -/
theorem extragradientPred_mem (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (G : E → E) (γ : ℝ) (u : E) :
    extragradientPred K hne hcomp hconv G γ u ∈ K :=
  GameTheory.hilbertProjection_mem K hne hcomp hconv _

/-- One-step Korpelevich extragradient update `P_K(u - γ • G (extragradientPred ... u))`. -/
def extragradientStep (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (G : E → E) (γ : ℝ) (u : E) : E :=
  GameTheory.hilbertProjection K hne hcomp hconv
    (u - γ • G (extragradientPred K hne hcomp hconv G γ u))

/-- Definitional unfolding of `extragradientStep`. -/
theorem extragradientStep_def (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (G : E → E) (γ : ℝ) (u : E) :
    extragradientStep K hne hcomp hconv G γ u =
      GameTheory.hilbertProjection K hne hcomp hconv
        (u - γ • G (extragradientPred K hne hcomp hconv G γ u)) :=
  rfl

/-- Every Korpelevich extragradient update lies in `K`. -/
theorem extragradientStep_mem (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (G : E → E) (γ : ℝ) (u : E) :
    extragradientStep K hne hcomp hconv G γ u ∈ K :=
  GameTheory.hilbertProjection_mem K hne hcomp hconv _

/-- The Korpelevich extragradient iterate sequence `(u^m)_{m ≥ 0}` generated by `Nat.rec` from
initial vector `u₀ : E`. -/
def extragradientSeq (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (G : E → E) (γ : ℝ) (u₀ : E) : ℕ → E :=
  Nat.rec u₀ (fun _ u ↦ extragradientStep K hne hcomp hconv G γ u)

/-- Definitional unfolding of `extragradientSeq`. -/
theorem extragradientSeq_def (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (G : E → E) (γ : ℝ) (u₀ : E) :
    extragradientSeq K hne hcomp hconv G γ u₀ =
      Nat.rec u₀ (fun _ u ↦ extragradientStep K hne hcomp hconv G γ u) :=
  rfl

/-- Initial term `u^0 = u₀` of `extragradientSeq`. -/
@[simp]
theorem extragradientSeq_zero (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (G : E → E) (γ : ℝ) (u₀ : E) :
    extragradientSeq K hne hcomp hconv G γ u₀ 0 = u₀ :=
  rfl

/-- Step recurrence `u^{m+1} = extragradientStep ... (u^m)`. -/
theorem extragradientSeq_succ_step (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (G : E → E) (γ : ℝ) (u₀ : E) (m : ℕ) :
    extragradientSeq K hne hcomp hconv G γ u₀ (m + 1) =
      extragradientStep K hne hcomp hconv G γ
        (extragradientSeq K hne hcomp hconv G γ u₀ m) :=
  rfl

/-- Predictor sequence `m ↦ v^{m+1}` computed from `u^m` in the extragradient iteration. -/
def extragradientPredSeq (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (G : E → E) (γ : ℝ) (u₀ : E) (m : ℕ) : E :=
  extragradientPred K hne hcomp hconv G γ (extragradientSeq K hne hcomp hconv G γ u₀ m)

/-- Definitional unfolding of `extragradientPredSeq`. -/
theorem extragradientPredSeq_def (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (G : E → E) (γ : ℝ) (u₀ : E) (m : ℕ) :
    extragradientPredSeq K hne hcomp hconv G γ u₀ m =
      extragradientPred K hne hcomp hconv G γ (extragradientSeq K hne hcomp hconv G γ u₀ m) :=
  rfl

/-- Predictor equation of the extragradient iteration:
`v^{m+1} = P_K(u^m - γ • G u^m)`. -/
theorem extragradientPredSeq_eq (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (G : E → E) (γ : ℝ) (u₀ : E) (m : ℕ) :
    extragradientPredSeq K hne hcomp hconv G γ u₀ m =
      GameTheory.hilbertProjection K hne hcomp hconv
        (extragradientSeq K hne hcomp hconv G γ u₀ m -
          γ • G (extragradientSeq K hne hcomp hconv G γ u₀ m)) :=
  rfl

/-- Corrector equation of the extragradient iteration:
`u^{m+1} = P_K(u^m - γ • G v^{m+1})`. -/
theorem extragradientSeq_succ (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (G : E → E) (γ : ℝ) (u₀ : E) (m : ℕ) :
    extragradientSeq K hne hcomp hconv G γ u₀ (m + 1) =
      GameTheory.hilbertProjection K hne hcomp hconv
        (extragradientSeq K hne hcomp hconv G γ u₀ m -
          γ • G (extragradientPredSeq K hne hcomp hconv G γ u₀ m)) :=
  rfl

/-- Every predictor iterate belongs to `K`. -/
theorem extragradientPredSeq_mem (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (G : E → E) (γ : ℝ) (u₀ : E) (m : ℕ) :
    extragradientPredSeq K hne hcomp hconv G γ u₀ m ∈ K :=
  extragradientPred_mem K hne hcomp hconv G γ _

/-- Even if `u₀ ∉ K`, every positive-index iterate `u^m` (`0 < m`) belongs to `K`. -/
theorem extragradientSeq_mem_of_pos (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (G : E → E) (γ : ℝ) (u₀ : E) {m : ℕ} (hm : 0 < m) :
    extragradientSeq K hne hcomp hconv G γ u₀ m ∈ K := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  exact extragradientStep_mem K hne hcomp hconv G γ _

/-- If `u₀ ∈ K`, every iterate `u^m` (`m : ℕ`) belongs to `K`. -/
theorem extragradientSeq_mem {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (G : E → E) (γ : ℝ) {u₀ : E} (hu₀ : u₀ ∈ K) (m : ℕ) :
    extragradientSeq K hne hcomp hconv G γ u₀ m ∈ K := by
  cases m with
  | zero => exact hu₀
  | succ k => exact extragradientStep_mem K hne hcomp hconv G γ _

/-- Continuity of `extragradientPred` on `K` when `G` is continuous on `K`. -/
theorem continuousOn_extragradientPred {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) {G : E → E} (hG : ContinuousOn G K) (γ : ℝ) :
    ContinuousOn (extragradientPred K hne hcomp hconv G γ) K :=
  (GameTheory.continuous_hilbertProjection K hne hcomp hconv).comp_continuousOn
    (continuousOn_id.sub (continuousOn_const.smul hG))

/-- Continuity of `extragradientStep` on `K` when `G` is continuous on `K`. -/
theorem continuousOn_extragradientStep {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) {G : E → E} (hG : ContinuousOn G K) (γ : ℝ) :
    ContinuousOn (extragradientStep K hne hcomp hconv G γ) K := by
  have hpred : ContinuousOn (extragradientPred K hne hcomp hconv G γ) K :=
    continuousOn_extragradientPred hne hcomp hconv hG γ
  have hmaps : Set.MapsTo (extragradientPred K hne hcomp hconv G γ) K K :=
    fun x _ ↦ extragradientPred_mem K hne hcomp hconv G γ x
  exact (GameTheory.continuous_hilbertProjection K hne hcomp hconv).comp_continuousOn
    (continuousOn_id.sub (continuousOn_const.smul (hG.comp hpred hmaps)))

/-- Global continuity of `extragradientStep` when `G` is continuous everywhere. -/
theorem continuous_extragradientStep {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) {G : E → E} (hG : Continuous G) (γ : ℝ) :
    Continuous (extragradientStep K hne hcomp hconv G γ) :=
  (GameTheory.continuous_hilbertProjection K hne hcomp hconv).comp
    (continuous_id.sub (continuous_const.smul
      (hG.comp ((GameTheory.continuous_hilbertProjection K hne hcomp hconv).comp
        (continuous_id.sub (continuous_const.smul hG))))))

end ExtragradientDefs

section FixedPoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Any solution of `VI(K, G)` is fixed by `extragradientPred` for `0 < γ`. -/
theorem extragradientPred_eq_self_of_isVI {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) {G : E → E} {γ : ℝ} (hγ : 0 < γ) {x : E}
    (hx : GameTheory.IsVariationalInequalitySol K G x) :
    extragradientPred K hne hcomp hconv G γ x = x :=
  (GameTheory.isVariationalInequalitySol_iff_hilbertProjection_eq hne hcomp hconv hγ).mp hx

/-- Any solution of `VI(K, G)` is fixed by `extragradientStep` for `0 < γ`. -/
theorem extragradientStep_eq_self_of_isVI {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) {G : E → E} {γ : ℝ} (hγ : 0 < γ) {x : E}
    (hx : GameTheory.IsVariationalInequalitySol K G x) :
    extragradientStep K hne hcomp hconv G γ x = x := by
  have hp : extragradientPred K hne hcomp hconv G γ x = x :=
    extragradientPred_eq_self_of_isVI hne hcomp hconv hγ hx
  rw [extragradientStep_def, hp]
  exact (GameTheory.isVariationalInequalitySol_iff_hilbertProjection_eq hne hcomp hconv hγ).mp hx

/-- Conversely, if `G` is `L`-Lipschitz on `K`, `0 < γ`, and `γ * L < 1`, then every fixed point
of `extragradientStep` solves `VI(K, G)`. -/
theorem isVariationalInequalitySol_of_extragradientStep_eq_self {K : Set E} (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) {G : E → E} {γ L : ℝ} (hγ : 0 < γ)
    (hlip : ∀ u ∈ K, ∀ w ∈ K, ‖G u - G w‖ ≤ L * ‖u - w‖) (hγL : γ * L < 1) {x : E}
    (hfix : extragradientStep K hne hcomp hconv G γ x = x) :
    GameTheory.IsVariationalInequalitySol K G x := by
  set v := extragradientPred K hne hcomp hconv G γ x
  have hxK : x ∈ K := by
    rw [← hfix]
    exact extragradientStep_mem K hne hcomp hconv G γ x
  have hvK : v ∈ K := extragradientPred_mem K hne hcomp hconv G γ x
  have h1 : ‖x - v‖ ≤ ‖(x - γ • G v) - (x - γ • G x)‖ := by
    have hproj := (GameTheory.lipschitzWith_one_hilbertProjection K hne hcomp hconv).dist_le_mul
      (x - γ • G v) (x - γ • G x)
    simp only [NNReal.coe_one, one_mul, dist_eq_norm] at hproj
    have hstep : GameTheory.hilbertProjection K hne hcomp hconv (x - γ • G v) = x := by
      simpa [extragradientStep_def, v] using hfix
    have hpred : GameTheory.hilbertProjection K hne hcomp hconv (x - γ • G x) = v := rfl
    rwa [hstep, hpred] at hproj
  have hdiff : (x - γ • G v) - (x - γ • G x) = γ • (G x - G v) := by
    rw [smul_sub]
    abel
  have h2 : ‖x - v‖ ≤ γ * L * ‖x - v‖ := by
    calc ‖x - v‖ ≤ ‖γ • (G x - G v)‖ := by rwa [hdiff] at h1
      _ = γ * ‖G x - G v‖ := by rw [norm_smul, Real.norm_of_nonneg hγ.le]
      _ ≤ γ * (L * ‖x - v‖) := mul_le_mul_of_nonneg_left (hlip x hxK v hvK) hγ.le
      _ = γ * L * ‖x - v‖ := by ring
  have hv_eq : v = x := by
    have hmul : (1 - γ * L) * ‖x - v‖ ≤ 0 := by linarith
    have hnonpos : ‖x - v‖ ≤ 0 := nonpos_of_mul_nonpos_right hmul (sub_pos.mpr hγL)
    exact (sub_eq_zero.mp (norm_le_zero_iff.mp hnonpos)).symm
  have hpred_fix : GameTheory.hilbertProjection K hne hcomp hconv (x - γ • G x) = x := by
    change v = x
    exact hv_eq
  exact (GameTheory.isVariationalInequalitySol_iff_hilbertProjection_eq hne hcomp hconv hγ).mpr
    hpred_fix

/-- Fixed-point characterization of `VI(K, G)` via `extragradientStep` when `0 < γ` and
`γ * L < 1`. -/
theorem extragradientStep_eq_self_iff_isVI {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) {G : E → E} {γ L : ℝ} (hγ : 0 < γ)
    (hlip : ∀ u ∈ K, ∀ w ∈ K, ‖G u - G w‖ ≤ L * ‖u - w‖) (hγL : γ * L < 1) {x : E} :
    extragradientStep K hne hcomp hconv G γ x = x ↔ GameTheory.IsVariationalInequalitySol K G x :=
  ⟨isVariationalInequalitySol_of_extragradientStep_eq_self hne hcomp hconv hγ hlip hγL,
    extragradientStep_eq_self_of_isVI hne hcomp hconv hγ⟩

end FixedPoint

section FejerMonotonicity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Distance between corrector and predictor is controlled by `γ * L * ‖v - u‖` for `u ∈ K`. -/
theorem norm_extragradientStep_sub_pred_le {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) {G : E → E} {γ L : ℝ} (hγ : 0 ≤ γ)
    (hlip : ∀ x ∈ K, ∀ y ∈ K, ‖G x - G y‖ ≤ L * ‖x - y‖) {u : E} (hu : u ∈ K) :
    ‖extragradientStep K hne hcomp hconv G γ u - extragradientPred K hne hcomp hconv G γ u‖ ≤
      γ * L * ‖extragradientPred K hne hcomp hconv G γ u - u‖ := by
  set v := extragradientPred K hne hcomp hconv G γ u
  have hvK : v ∈ K := extragradientPred_mem K hne hcomp hconv G γ u
  have h1 := (GameTheory.lipschitzWith_one_hilbertProjection K hne hcomp hconv).dist_le_mul
    (u - γ • G v) (u - γ • G u)
  simp only [NNReal.coe_one, one_mul, dist_eq_norm] at h1
  have hdiff : (u - γ • G v) - (u - γ • G u) = γ • (G u - G v) := by
    rw [smul_sub]
    abel
  rw [hdiff, norm_smul, Real.norm_of_nonneg hγ] at h1
  calc ‖extragradientStep K hne hcomp hconv G γ u - v‖
      ≤ γ * ‖G u - G v‖ := h1
    _ ≤ γ * (L * ‖u - v‖) := mul_le_mul_of_nonneg_left (hlip u hu v hvK) hγ
    _ = γ * L * ‖v - u‖ := by rw [norm_sub_rev]; ring

/-- Step length `‖u' - u‖` is controlled by `(1 + γ * L) * ‖v - u‖` for `u ∈ K`. -/
theorem norm_extragradientStep_sub_le {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) {G : E → E} {γ L : ℝ} (hγ : 0 ≤ γ)
    (hlip : ∀ x ∈ K, ∀ y ∈ K, ‖G x - G y‖ ≤ L * ‖x - y‖) {u : E} (hu : u ∈ K) :
    ‖extragradientStep K hne hcomp hconv G γ u - u‖ ≤
      (1 + γ * L) * ‖extragradientPred K hne hcomp hconv G γ u - u‖ := by
  set v := extragradientPred K hne hcomp hconv G γ u
  set u' := extragradientStep K hne hcomp hconv G γ u
  have htri : ‖u' - u‖ ≤ ‖u' - v‖ + ‖v - u‖ := by
    have hsplit : u' - u = (u' - v) + (v - u) := by abel
    rw [hsplit]
    exact norm_add_le _ _
  have hstep := norm_extragradientStep_sub_pred_le hne hcomp hconv hγ hlip hu
  linarith

private lemma korpelevich_cross_bound {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) {G : E → E} {γ L α : ℝ} (hγ : 0 ≤ γ)
    (hlip : ∀ x ∈ K, ∀ y ∈ K, ‖G x - G y‖ ≤ L * ‖x - y‖) {xStar u : E} (hu : u ∈ K)
    (hxStar : GameTheory.IsVariationalInequalitySol K G xStar)
    (hmono_v : α * ‖extragradientPred K hne hcomp hconv G γ u - xStar‖ ^ 2 ≤
      inner ℝ (G (extragradientPred K hne hcomp hconv G γ u) - G xStar)
        (extragradientPred K hne hcomp hconv G γ u - xStar)) :
    ‖extragradientStep K hne hcomp hconv G γ u - xStar‖ ^ 2 ≤
      ‖u - xStar‖ ^ 2 -
        ‖extragradientStep K hne hcomp hconv G γ u -
          extragradientPred K hne hcomp hconv G γ u‖ ^ 2 -
        ‖extragradientPred K hne hcomp hconv G γ u - u‖ ^ 2 +
        2 * γ * L * ‖extragradientPred K hne hcomp hconv G γ u - u‖ *
          ‖extragradientStep K hne hcomp hconv G γ u -
            extragradientPred K hne hcomp hconv G γ u‖ -
        2 * γ * α * ‖extragradientPred K hne hcomp hconv G γ u - xStar‖ ^ 2 := by
  set v := extragradientPred K hne hcomp hconv G γ u
  set u' := extragradientStep K hne hcomp hconv G γ u
  have hvK : v ∈ K := extragradientPred_mem K hne hcomp hconv G γ u
  have hu'K : u' ∈ K := extragradientStep_mem K hne hcomp hconv G γ u
  have hnorm_split : ‖u - xStar‖ ^ 2 =
      ‖u - u'‖ ^ 2 - 2 * inner ℝ (u - u') (xStar - u') + ‖xStar - u'‖ ^ 2 := by
    have hsub : u - xStar = (u - u') - (xStar - u') := by abel
    rw [hsub, norm_sub_sq_real]
  have hproj_u' : inner ℝ ((u - γ • G v) - u') (xStar - u') ≤ 0 :=
    GameTheory.inner_hilbertProjection_le_zero hne hcomp hconv (u - γ • G v) hxStar.mem
  have hproj_u'_rew : inner ℝ (u - u') (xStar - u') ≤ γ * inner ℝ (G v) (xStar - u') := by
    have hsplit : (u - γ • G v) - u' = (u - u') - γ • G v := by abel
    rw [hsplit, inner_sub_left, real_inner_smul_left] at hproj_u'
    linarith
  have hvi_v : 0 ≤ inner ℝ (G xStar) (v - xStar) := hxStar.inner_nonneg hvK
  have hGv_xStar : α * ‖v - xStar‖ ^ 2 ≤ inner ℝ (G v) (v - xStar) := by
    rw [inner_sub_left] at hmono_v
    linarith
  have hGv_xStar_neg : inner ℝ (G v) (xStar - v) ≤ -(α * ‖v - xStar‖ ^ 2) := by
    have hneg : xStar - v = -(v - xStar) := by abel
    rw [hneg, inner_neg_right]
    linarith
  have hGv_split : inner ℝ (G v) (xStar - u') =
      inner ℝ (G v) (xStar - v) + inner ℝ (G v) (v - u') := by
    have hadd : xStar - u' = (xStar - v) + (v - u') := by abel
    rw [hadd, inner_add_right]
  have hu'u_split : ‖u - u'‖ ^ 2 =
      ‖u' - v‖ ^ 2 + ‖v - u‖ ^ 2 + 2 * inner ℝ (u - v) (v - u') := by
    have h1 : u - u' = (v - u') - (v - u) := by abel
    have h2 : u' - v = -(v - u') := by abel
    have h3 : u - v = -(v - u) := by abel
    rw [h1, norm_sub_sq_real, h2, h3, norm_neg, inner_neg_left, real_inner_comm (v - u') (v - u)]
    ring
  have hproj_v : inner ℝ ((u - γ • G u) - v) (u' - v) ≤ 0 :=
    GameTheory.inner_hilbertProjection_le_zero hne hcomp hconv (u - γ • G u) hu'K
  have hcross_uv : inner ℝ ((u - γ • G v) - v) (u' - v) ≤ γ * inner ℝ (G u - G v) (u' - v) := by
    have hsplit : (u - γ • G v) - v = ((u - γ • G u) - v) + γ • (G u - G v) := by
      rw [smul_sub]
      abel
    rw [hsplit, inner_add_left, real_inner_smul_left]
    linarith
  have hcross_rew : -inner ℝ (u - v) (v - u') + γ * inner ℝ (G v) (v - u') =
      inner ℝ ((u - γ • G v) - v) (u' - v) := by
    have h1 : v - u' = -(u' - v) := by abel
    have h2 : (u - γ • G v) - v = (u - v) - γ • G v := by abel
    rw [h1, h2, inner_neg_right, inner_neg_right]
    simp only [inner_sub_left, real_inner_smul_left]
    ring
  have hcs : inner ℝ (G u - G v) (u' - v) ≤ L * ‖v - u‖ * ‖u' - v‖ := by
    calc inner ℝ (G u - G v) (u' - v)
        ≤ ‖G u - G v‖ * ‖u' - v‖ := real_inner_le_norm _ _
      _ ≤ (L * ‖u - v‖) * ‖u' - v‖ :=
          mul_le_mul_of_nonneg_right (hlip u hu v hvK) (norm_nonneg _)
      _ = L * ‖v - u‖ * ‖u' - v‖ := by rw [norm_sub_rev]
  have hstep1 : ‖u' - xStar‖ ^ 2 ≤
      ‖u - xStar‖ ^ 2 - ‖u - u'‖ ^ 2 + 2 * γ * inner ℝ (G v) (xStar - u') := by
    rw [norm_sub_rev u' xStar]
    nlinarith
  have hstep2 : γ * inner ℝ (G v) (xStar - u') ≤
      -(γ * α * ‖v - xStar‖ ^ 2) + γ * inner ℝ (G v) (v - u') := by
    rw [hGv_split, mul_add]
    linarith [mul_le_mul_of_nonneg_left hGv_xStar_neg hγ]
  have hstep3 : -‖u - u'‖ ^ 2 + 2 * γ * inner ℝ (G v) (v - u') =
      -‖u' - v‖ ^ 2 - ‖v - u‖ ^ 2 + 2 * inner ℝ ((u - γ • G v) - v) (u' - v) := by
    linarith [hu'u_split, hcross_rew]
  have hstep4 : 2 * inner ℝ ((u - γ • G v) - v) (u' - v) ≤ 2 * γ * L * ‖v - u‖ * ‖u' - v‖ := by
    have hmul1 := mul_le_mul_of_nonneg_left hcross_uv (by linarith : (0 : ℝ) ≤ 2)
    have hmul2 := mul_le_mul_of_nonneg_left hcs (by linarith : (0 : ℝ) ≤ 2 * γ)
    linarith
  linarith

/-- **Korpelevich Fejér-monotonicity inequality**: for `G` monotone and `L`-Lipschitz on `K`,
step size `0 < γ`, any solution `xStar` of `VI(K, G)`, and `u ∈ K`,
`‖u' - xStar‖^2 ≤ ‖u - xStar‖^2 - (1 - γ^2 * L^2) * ‖v - u‖^2`. -/
theorem korpelevich_fejer_sq {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) {G : E → E} {γ L : ℝ} (hγ : 0 < γ)
    (hmono : GameTheory.IsMonotoneOperatorOn K G)
    (hlip : ∀ x ∈ K, ∀ y ∈ K, ‖G x - G y‖ ≤ L * ‖x - y‖) {xStar u : E}
    (hxStar : GameTheory.IsVariationalInequalitySol K G xStar) (hu : u ∈ K) :
    ‖extragradientStep K hne hcomp hconv G γ u - xStar‖ ^ 2 ≤
      ‖u - xStar‖ ^ 2 -
        (1 - γ ^ 2 * L ^ 2) * ‖extragradientPred K hne hcomp hconv G γ u - u‖ ^ 2 := by
  set v := extragradientPred K hne hcomp hconv G γ u
  set u' := extragradientStep K hne hcomp hconv G γ u
  have hvK : v ∈ K := extragradientPred_mem K hne hcomp hconv G γ u
  have hmono_v : (0 : ℝ) * ‖v - xStar‖ ^ 2 ≤ inner ℝ (G v - G xStar) (v - xStar) := by
    simpa using hmono v hvK xStar hxStar.mem
  have hbase := korpelevich_cross_bound hne hcomp hconv hγ.le hlip hu hxStar hmono_v
  have hsq : 2 * γ * L * ‖v - u‖ * ‖u' - v‖ ≤ γ ^ 2 * L ^ 2 * ‖v - u‖ ^ 2 + ‖u' - v‖ ^ 2 := by
    have hnonneg : 0 ≤ (γ * L * ‖v - u‖ - ‖u' - v‖) ^ 2 := sq_nonneg _
    nlinarith
  nlinarith

/-- Symmetric Korpelevich descent bound retaining both `‖u' - v‖^2` and `‖v - u‖^2`. -/
theorem korpelevich_fejer_sq_both {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) {G : E → E} {γ L : ℝ} (hγ : 0 < γ) (hL : 0 ≤ L)
    (hmono : GameTheory.IsMonotoneOperatorOn K G)
    (hlip : ∀ x ∈ K, ∀ y ∈ K, ‖G x - G y‖ ≤ L * ‖x - y‖) {xStar u : E}
    (hxStar : GameTheory.IsVariationalInequalitySol K G xStar) (hu : u ∈ K) :
    ‖extragradientStep K hne hcomp hconv G γ u - xStar‖ ^ 2 ≤
      ‖u - xStar‖ ^ 2 -
        (1 - γ * L) *
          (‖extragradientStep K hne hcomp hconv G γ u -
              extragradientPred K hne hcomp hconv G γ u‖ ^ 2 +
            ‖extragradientPred K hne hcomp hconv G γ u - u‖ ^ 2) := by
  set v := extragradientPred K hne hcomp hconv G γ u
  set u' := extragradientStep K hne hcomp hconv G γ u
  have hvK : v ∈ K := extragradientPred_mem K hne hcomp hconv G γ u
  have hmono_v : (0 : ℝ) * ‖v - xStar‖ ^ 2 ≤ inner ℝ (G v - G xStar) (v - xStar) := by
    simpa using hmono v hvK xStar hxStar.mem
  have hbase := korpelevich_cross_bound hne hcomp hconv hγ.le hlip hu hxStar hmono_v
  have ham : 2 * ‖v - u‖ * ‖u' - v‖ ≤ ‖v - u‖ ^ 2 + ‖u' - v‖ ^ 2 := by
    nlinarith [sq_nonneg (‖v - u‖ - ‖u' - v‖)]
  have hγL : 0 ≤ γ * L := mul_nonneg hγ.le hL
  have hmul : 2 * γ * L * ‖v - u‖ * ‖u' - v‖ ≤ γ * L * (‖u' - v‖ ^ 2 + ‖v - u‖ ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_left ham hγL]
  linarith

/-- One-step Fejér non-expansion `‖u' - xStar‖ ≤ ‖u - xStar‖` when `γ * L ≤ 1`. -/
theorem korpelevich_fejer_le {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) {G : E → E} {γ L : ℝ} (hγ : 0 < γ) (hL : 0 ≤ L) (hγL : γ * L ≤ 1)
    (hmono : GameTheory.IsMonotoneOperatorOn K G)
    (hlip : ∀ x ∈ K, ∀ y ∈ K, ‖G x - G y‖ ≤ L * ‖x - y‖) {xStar u : E}
    (hxStar : GameTheory.IsVariationalInequalitySol K G xStar) (hu : u ∈ K) :
    ‖extragradientStep K hne hcomp hconv G γ u - xStar‖ ≤ ‖u - xStar‖ := by
  have hsq := korpelevich_fejer_sq hne hcomp hconv hγ hmono hlip hxStar hu
  have hcoef : 0 ≤ 1 - γ ^ 2 * L ^ 2 := by
    have h1 : (γ * L) ^ 2 ≤ 1 ^ 2 := sq_le_sq' (by linarith [mul_nonneg hγ.le hL]) hγL
    nlinarith
  have hle_sq : ‖extragradientStep K hne hcomp hconv G γ u - xStar‖ ^ 2 ≤ ‖u - xStar‖ ^ 2 := by
    nlinarith [mul_nonneg hcoef (sq_nonneg ‖extragradientPred K hne hcomp hconv G γ u - u‖)]
  nlinarith [norm_nonneg (extragradientStep K hne hcomp hconv G γ u - xStar),
    norm_nonneg (u - xStar)]

/-- Fejér monotonicity along `extragradientSeq`: `‖u^{m+1} - xStar‖ ≤ ‖u^m - xStar‖` for all
`m ≥ 1` (even when `u₀ ∉ K`). -/
theorem extragradientSeq_fejer_noninc {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) {G : E → E} {γ L : ℝ} (hγ : 0 < γ) (hL : 0 ≤ L) (hγL : γ * L ≤ 1)
    (hmono : GameTheory.IsMonotoneOperatorOn K G)
    (hlip : ∀ x ∈ K, ∀ y ∈ K, ‖G x - G y‖ ≤ L * ‖x - y‖) {xStar : E}
    (hxStar : GameTheory.IsVariationalInequalitySol K G xStar) (u₀ : E) {m : ℕ}
    (hm : 1 ≤ m) :
    ‖extragradientSeq K hne hcomp hconv G γ u₀ (m + 1) - xStar‖ ≤
      ‖extragradientSeq K hne hcomp hconv G γ u₀ m - xStar‖ :=
  korpelevich_fejer_le hne hcomp hconv hγ hL hγL hmono hlip hxStar
    (extragradientSeq_mem_of_pos K hne hcomp hconv G γ u₀ hm)

/-- Fejér monotonicity from `m = 0` when `u₀ ∈ K`. -/
theorem extragradientSeq_fejer_noninc_of_mem {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) {G : E → E} {γ L : ℝ} (hγ : 0 < γ) (hL : 0 ≤ L) (hγL : γ * L ≤ 1)
    (hmono : GameTheory.IsMonotoneOperatorOn K G)
    (hlip : ∀ x ∈ K, ∀ y ∈ K, ‖G x - G y‖ ≤ L * ‖x - y‖) {xStar u₀ : E}
    (hxStar : GameTheory.IsVariationalInequalitySol K G xStar) (hu₀ : u₀ ∈ K) (m : ℕ) :
    ‖extragradientSeq K hne hcomp hconv G γ u₀ (m + 1) - xStar‖ ≤
      ‖extragradientSeq K hne hcomp hconv G γ u₀ m - xStar‖ :=
  korpelevich_fejer_le hne hcomp hconv hγ hL hγL hmono hlip hxStar
    (extragradientSeq_mem hne hcomp hconv G γ hu₀ m)

/-- Summability of squared predictor residuals `∑ m, ‖v^{m+1} - u^m‖^2` when `γ * L < 1` and
`VI(K, G)` admits a solution. -/
theorem extragradientSeq_summable_pred_sub_sq {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) {G : E → E} {γ L : ℝ} (hγ : 0 < γ) (hL : 0 ≤ L) (hγL : γ * L < 1)
    (hmono : GameTheory.IsMonotoneOperatorOn K G)
    (hlip : ∀ x ∈ K, ∀ y ∈ K, ‖G x - G y‖ ≤ L * ‖x - y‖)
    (hsol : {xStar : E | GameTheory.IsVariationalInequalitySol K G xStar}.Nonempty) (u₀ : E) :
    Summable (fun m ↦ ‖extragradientPredSeq K hne hcomp hconv G γ u₀ m -
      extragradientSeq K hne hcomp hconv G γ u₀ m‖ ^ 2) := by
  obtain ⟨xStar, hxStar⟩ := hsol
  set u := extragradientSeq K hne hcomp hconv G γ u₀
  set v := extragradientPredSeq K hne hcomp hconv G γ u₀
  have hcoef : 0 < 1 - γ ^ 2 * L ^ 2 := by
    have hγL_nn : 0 ≤ γ * L := mul_nonneg hγ.le hL
    have hsq : γ ^ 2 * L ^ 2 < 1 := by nlinarith
    linarith
  have hterm : ∀ k : ℕ, (1 - γ ^ 2 * L ^ 2) * ‖v (k + 1) - u (k + 1)‖ ^ 2 ≤
      ‖u (k + 1) - xStar‖ ^ 2 - ‖u (k + 2) - xStar‖ ^ 2 := by
    intro k
    have hk : u (k + 1) ∈ K :=
      extragradientSeq_mem_of_pos K hne hcomp hconv G γ u₀ (Nat.succ_pos k)
    have hfejer := korpelevich_fejer_sq hne hcomp hconv hγ hmono hlip hxStar hk
    change ‖u (k + 2) - xStar‖ ^ 2 ≤ ‖u (k + 1) - xStar‖ ^ 2 -
      (1 - γ ^ 2 * L ^ 2) * ‖v (k + 1) - u (k + 1)‖ ^ 2 at hfejer
    linarith
  have hsum_shift : Summable (fun k ↦ (1 - γ ^ 2 * L ^ 2) * ‖v (k + 1) - u (k + 1)‖ ^ 2) := by
    refine summable_of_sum_range_le (c := ‖u 1 - xStar‖ ^ 2)
      (fun k ↦ mul_nonneg hcoef.le (sq_nonneg ‖v (k + 1) - u (k + 1)‖)) fun n ↦ ?_
    calc ∑ k ∈ Finset.range n, (1 - γ ^ 2 * L ^ 2) * ‖v (k + 1) - u (k + 1)‖ ^ 2
        ≤ ∑ k ∈ Finset.range n, (‖u (k + 1) - xStar‖ ^ 2 - ‖u (k + 2) - xStar‖ ^ 2) :=
          Finset.sum_le_sum fun k _ ↦ hterm k
      _ = ‖u 1 - xStar‖ ^ 2 - ‖u (n + 1) - xStar‖ ^ 2 := by
          simpa using Finset.sum_range_sub' (fun k ↦ ‖u (k + 1) - xStar‖ ^ 2) n
      _ ≤ ‖u 1 - xStar‖ ^ 2 := sub_le_self _ (sq_nonneg _)
  have hdiv : Summable (fun k ↦ ‖v (k + 1) - u (k + 1)‖ ^ 2) := by
    have hscaled := hsum_shift.mul_left (1 - γ ^ 2 * L ^ 2)⁻¹
    refine hscaled.congr fun k ↦ ?_
    have hne0 : 1 - γ ^ 2 * L ^ 2 ≠ 0 := hcoef.ne'
    field_simp [hne0]
  exact (summable_nat_add_iff 1).mp hdiv

/-- Summability of squared step differences `∑ m, ‖u^{m+1} - u^m‖^2` when `γ * L < 1` and
`VI(K, G)` admits a solution. -/
theorem extragradientSeq_summable_step_sq {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) {G : E → E} {γ L : ℝ} (hγ : 0 < γ) (hL : 0 ≤ L) (hγL : γ * L < 1)
    (hmono : GameTheory.IsMonotoneOperatorOn K G)
    (hlip : ∀ x ∈ K, ∀ y ∈ K, ‖G x - G y‖ ≤ L * ‖x - y‖)
    (hsol : {xStar : E | GameTheory.IsVariationalInequalitySol K G xStar}.Nonempty) (u₀ : E) :
    Summable (fun m ↦ ‖extragradientSeq K hne hcomp hconv G γ u₀ (m + 1) -
      extragradientSeq K hne hcomp hconv G γ u₀ m‖ ^ 2) := by
  set u := extragradientSeq K hne hcomp hconv G γ u₀
  set v := extragradientPredSeq K hne hcomp hconv G γ u₀
  have hpred_sum := extragradientSeq_summable_pred_sub_sq hne hcomp hconv hγ hL hγL hmono hlip
    hsol u₀
  have hpred_shift : Summable (fun k ↦ ‖v (k + 1) - u (k + 1)‖ ^ 2) :=
    (summable_nat_add_iff 1).mpr hpred_sum
  have hscaled := hpred_shift.mul_left ((1 + γ * L) ^ 2)
  have hdom : Summable (fun k ↦ ‖u (k + 2) - u (k + 1)‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun k ↦ sq_nonneg _) (fun k ↦ ?_) hscaled
    have hk : u (k + 1) ∈ K :=
      extragradientSeq_mem_of_pos K hne hcomp hconv G γ u₀ (Nat.succ_pos k)
    have hstep := norm_extragradientStep_sub_le hne hcomp hconv hγ.le hlip hk
    have hnn1 : 0 ≤ ‖u (k + 2) - u (k + 1)‖ := norm_nonneg _
    have hnn2 : 0 ≤ (1 + γ * L) * ‖v (k + 1) - u (k + 1)‖ :=
      mul_nonneg (by linarith [mul_nonneg hγ.le hL]) (norm_nonneg _)
    have hsq := pow_le_pow_left₀ hnn1 hstep 2
    rw [mul_pow] at hsq
    exact hsq
  exact (summable_nat_add_iff 1).mp hdom

/-- Step differences converge to zero: `‖u^{m+1} - u^m‖ → 0` as `m → ∞`. -/
theorem extragradientSeq_step_tendsto_zero {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) {G : E → E} {γ L : ℝ} (hγ : 0 < γ) (hL : 0 ≤ L) (hγL : γ * L < 1)
    (hmono : GameTheory.IsMonotoneOperatorOn K G)
    (hlip : ∀ x ∈ K, ∀ y ∈ K, ‖G x - G y‖ ≤ L * ‖x - y‖)
    (hsol : {xStar : E | GameTheory.IsVariationalInequalitySol K G xStar}.Nonempty) (u₀ : E) :
    Tendsto (fun m ↦ ‖extragradientSeq K hne hcomp hconv G γ u₀ (m + 1) -
      extragradientSeq K hne hcomp hconv G γ u₀ m‖) atTop (𝓝 0) := by
  have hsq_lim : Tendsto (fun m ↦ ‖extragradientSeq K hne hcomp hconv G γ u₀ (m + 1) -
      extragradientSeq K hne hcomp hconv G γ u₀ m‖ ^ 2) atTop (𝓝 0) :=
    (extragradientSeq_summable_step_sq hne hcomp hconv hγ hL hγL hmono hlip hsol
      u₀).tendsto_atTop_zero
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun m ↦ Real.sqrt_sq (norm_nonneg _)

/-- Finite termination of the Section 6 stopping criterion `‖u^m - u^{m-1}‖ < tol` for every
`tol > 0`. -/
theorem extragradientSeq_stopping_rule {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) {G : E → E} {γ L : ℝ} (hγ : 0 < γ) (hL : 0 ≤ L) (hγL : γ * L < 1)
    (hmono : GameTheory.IsMonotoneOperatorOn K G)
    (hlip : ∀ x ∈ K, ∀ y ∈ K, ‖G x - G y‖ ≤ L * ‖x - y‖)
    (hsol : {xStar : E | GameTheory.IsVariationalInequalitySol K G xStar}.Nonempty) (u₀ : E)
    {tol : ℝ} (htol : 0 < tol) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ m ≥ M,
      ‖extragradientSeq K hne hcomp hconv G γ u₀ m -
        extragradientSeq K hne hcomp hconv G γ u₀ (m - 1)‖ < tol := by
  have hlim := extragradientSeq_step_tendsto_zero hne hcomp hconv hγ hL hγL hmono hlip hsol u₀
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim tol htol
  refine ⟨N + 1, Nat.succ_le_succ (Nat.zero_le N), fun m hm ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hkN : N ≤ k := by omega
  simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hN k hkN

end FejerMonotonicity

section Convergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma extragradientSeq_fejer_le_of_le {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) {G : E → E} {γ L : ℝ} (hγ : 0 < γ) (hL : 0 ≤ L) (hγL : γ * L ≤ 1)
    (hmono : GameTheory.IsMonotoneOperatorOn K G)
    (hlip : ∀ x ∈ K, ∀ y ∈ K, ‖G x - G y‖ ≤ L * ‖x - y‖) {xStar : E}
    (hxStar : GameTheory.IsVariationalInequalitySol K G xStar) (u₀ : E) {a b : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) :
    ‖extragradientSeq K hne hcomp hconv G γ u₀ b - xStar‖ ≤
      ‖extragradientSeq K hne hcomp hconv G γ u₀ a - xStar‖ := by
  induction hab with
  | refl => exact le_rfl
  | @step m hm ih =>
      exact (extragradientSeq_fejer_noninc hne hcomp hconv hγ hL hγL hmono hlip hxStar u₀
        (ha.trans hm)).trans ih

/-- **Korpelevich convergence theorem in finite-dimensional real inner product spaces**: if `G` is
monotone and `L`-Lipschitz on `K`, `0 < γ`, `0 ≤ L`, `γ * L < 1`, and `VI(K, G)` admits at least one
solution, then `extragradientSeq ... u₀` converges to a solution of `VI(K, G)` for any initial
point `u₀ : E`. -/
theorem tendsto_extragradientSeq_of_finiteDimensional [FiniteDimensional ℝ E] {K : Set E}
    (hne : K.Nonempty) (hcomp : IsComplete K) (hconv : Convex ℝ K) {G : E → E} {γ L : ℝ}
    (hγ : 0 < γ) (hL : 0 ≤ L) (hγL : γ * L < 1) (hmono : GameTheory.IsMonotoneOperatorOn K G)
    (hlip : ∀ x ∈ K, ∀ y ∈ K, ‖G x - G y‖ ≤ L * ‖x - y‖)
    (hsol : {xStar : E | GameTheory.IsVariationalInequalitySol K G xStar}.Nonempty) (u₀ : E) :
    ∃ xStar, GameTheory.IsVariationalInequalitySol K G xStar ∧
      Tendsto (extragradientSeq K hne hcomp hconv G γ u₀) atTop (𝓝 xStar) := by
  obtain ⟨x₀, hx₀⟩ := hsol
  set u := extragradientSeq K hne hcomp hconv G γ u₀
  set R := ‖u 1 - x₀‖
  have hmem_S : ∀ k : ℕ, u (k + 1) ∈ K ∩ Metric.closedBall x₀ R := by
    intro k
    refine ⟨extragradientSeq_mem_of_pos K hne hcomp hconv G γ u₀ (Nat.succ_pos k), ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact extragradientSeq_fejer_le_of_le hne hcomp hconv hγ hL hγL.le hmono hlip hx₀ u₀
      le_rfl (Nat.succ_le_succ (Nat.zero_le k))
  have hS_compact : IsCompact (K ∩ Metric.closedBall x₀ R) :=
    (isCompact_closedBall x₀ R).inter_left hcomp.isClosed
  obtain ⟨xStar, hxStar_S, φ, hφ_mono, hφ_lim⟩ := hS_compact.tendsto_subseq hmem_S
  have hxStar_K : xStar ∈ K := hxStar_S.1
  have hG_cont : ContinuousOn G K := by
    let Lnn : NNReal := Real.toNNReal L
    have hLnn : (Lnn : ℝ) = L := Real.coe_toNNReal L hL
    have hL_lip : LipschitzOnWith Lnn G K := by
      rw [lipschitzOnWith_iff_dist_le_mul]
      intro x hx y hy
      simpa [dist_eq_norm, hLnn] using hlip x hx y hy
    exact hL_lip.continuousOn
  have hstep_cont : ContinuousOn (extragradientStep K hne hcomp hconv G γ) K :=
    continuousOn_extragradientStep hne hcomp hconv hG_cont γ
  have hφ_within : Tendsto (fun k ↦ u (φ k + 1)) atTop (𝓝[K] xStar) :=
    tendsto_nhdsWithin_iff.mpr ⟨hφ_lim, Eventually.of_forall fun k ↦ (hmem_S (φ k)).1⟩
  have hstep_lim : Tendsto (fun k ↦ u (φ k + 2)) atTop
      (𝓝 (extragradientStep K hne hcomp hconv G γ xStar)) := by
    have hcomp_lim := (hstep_cont xStar hxStar_K).tendsto.comp hφ_within
    exact hcomp_lim.congr fun k ↦ rfl
  have hdiff_zero : Tendsto (fun k ↦ u (φ k + 2) - u (φ k + 1)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hstep0 := extragradientSeq_step_tendsto_zero hne hcomp hconv hγ hL hγL hmono hlip
      ⟨x₀, hx₀⟩ u₀
    have hidx : Tendsto (fun k ↦ φ k + 1) atTop atTop :=
      Filter.tendsto_atTop_mono (fun k ↦ Nat.le_succ (φ k)) hφ_mono.tendsto_atTop
    exact hstep0.comp hidx
  have hshift_lim : Tendsto (fun k ↦ u (φ k + 2)) atTop (𝓝 xStar) := by
    have hadd := hφ_lim.add hdiff_zero
    rw [add_zero] at hadd
    exact hadd.congr fun k ↦ by
      dsimp
      exact add_sub_cancel _ _
  have hfix : extragradientStep K hne hcomp hconv G γ xStar = xStar :=
    tendsto_nhds_unique hstep_lim hshift_lim
  have hxStar_vi : GameTheory.IsVariationalInequalitySol K G xStar :=
    isVariationalInequalitySol_of_extragradientStep_eq_self hne hcomp hconv hγ hlip hγL hfix
  refine ⟨xStar, hxStar_vi, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp hφ_lim ε hε
  refine ⟨φ k + 1, fun m hm ↦ ?_⟩
  have hfejer := extragradientSeq_fejer_le_of_le hne hcomp hconv hγ hL hγL.le hmono hlip
    hxStar_vi u₀ (Nat.succ_pos (φ k)) hm
  have hk_lt : ‖u (φ k + 1) - xStar‖ < ε := by
    simpa [dist_eq_norm] using hk k le_rfl
  rw [dist_eq_norm]
  exact hfejer.trans_lt hk_lt

/-- **Geometric contraction of the Korpelevich step under strong monotonicity** in an arbitrary
real inner product space `E` (including infinite-dimensional Hilbert spaces). -/
theorem korpelevich_stronglyMonotone_contract {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) {G : E → E} {α L γ : ℝ} (hα : 0 < α) (hL : 0 ≤ L) (hγ : 0 < γ)
    (hγL : γ * L < 1) (hstrong : GameTheory.IsStronglyMonotoneOperatorOn K α G)
    (hlip : ∀ x ∈ K, ∀ y ∈ K, ‖G x - G y‖ ≤ L * ‖x - y‖) {xStar : E}
    (hxStar : GameTheory.IsVariationalInequalitySol K G xStar) :
    0 ≤ Real.sqrt (1 - min (1 - γ ^ 2 * L ^ 2) (2 * γ * α) / 2) ∧
      Real.sqrt (1 - min (1 - γ ^ 2 * L ^ 2) (2 * γ * α) / 2) < 1 ∧
      ∀ u ∈ K, ‖extragradientStep K hne hcomp hconv G γ u - xStar‖ ≤
        Real.sqrt (1 - min (1 - γ ^ 2 * L ^ 2) (2 * γ * α) / 2) * ‖u - xStar‖ := by
  set c := min (1 - γ ^ 2 * L ^ 2) (2 * γ * α)
  set ρ := Real.sqrt (1 - c / 2)
  have hcoef1_pos : 0 < 1 - γ ^ 2 * L ^ 2 := by
    have hγL_nn : 0 ≤ γ * L := mul_nonneg hγ.le hL
    have hsq : γ ^ 2 * L ^ 2 < 1 := by nlinarith
    linarith
  have hc_pos : 0 < c := lt_min hcoef1_pos (by positivity)
  have hc_le_one : c ≤ 1 := (min_le_left _ _).trans (by nlinarith [sq_nonneg (γ * L)])
  have hrad_nn : 0 ≤ 1 - c / 2 := by linarith
  have hρ_lt : ρ < 1 := by
    calc ρ = Real.sqrt (1 - c / 2) := rfl
      _ < Real.sqrt 1 := Real.sqrt_lt_sqrt hrad_nn (by linarith)
      _ = 1 := Real.sqrt_one
  refine ⟨Real.sqrt_nonneg _, hρ_lt, fun u hu ↦ ?_⟩
  set v := extragradientPred K hne hcomp hconv G γ u
  set u' := extragradientStep K hne hcomp hconv G γ u
  have hvK : v ∈ K := extragradientPred_mem K hne hcomp hconv G γ u
  have hbase := korpelevich_cross_bound hne hcomp hconv hγ.le hlip hu hxStar
    (hstrong v hvK xStar hxStar.mem)
  have hsq_comp : 2 * γ * L * ‖v - u‖ * ‖u' - v‖ ≤ γ ^ 2 * L ^ 2 * ‖v - u‖ ^ 2 + ‖u' - v‖ ^ 2 := by
    nlinarith [sq_nonneg (γ * L * ‖v - u‖ - ‖u' - v‖)]
  have hstep_sq : ‖u' - xStar‖ ^ 2 ≤
      ‖u - xStar‖ ^ 2 - (1 - γ ^ 2 * L ^ 2) * ‖v - u‖ ^ 2 - 2 * γ * α * ‖v - xStar‖ ^ 2 := by
    linarith
  have htri_sq : ‖u - xStar‖ ^ 2 ≤ 2 * (‖v - u‖ ^ 2 + ‖v - xStar‖ ^ 2) := by
    have htri : ‖u - xStar‖ ≤ ‖v - u‖ + ‖v - xStar‖ := by
      have hsplit : u - xStar = -(v - u) + (v - xStar) := by abel
      rw [hsplit]
      calc ‖-(v - u) + (v - xStar)‖ ≤ ‖-(v - u)‖ + ‖v - xStar‖ := norm_add_le _ _
        _ = ‖v - u‖ + ‖v - xStar‖ := by rw [norm_neg]
    have hle := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖v - u‖ - ‖v - xStar‖)]
  have hc_bound : c * (‖v - u‖ ^ 2 + ‖v - xStar‖ ^ 2) ≤
      (1 - γ ^ 2 * L ^ 2) * ‖v - u‖ ^ 2 + 2 * γ * α * ‖v - xStar‖ ^ 2 := by
    have h1 : c ≤ 1 - γ ^ 2 * L ^ 2 := min_le_left _ _
    have h2 : c ≤ 2 * γ * α := min_le_right _ _
    nlinarith [sq_nonneg ‖v - u‖, sq_nonneg ‖v - xStar‖]
  have hhalf : (c / 2) * ‖u - xStar‖ ^ 2 ≤ c * (‖v - u‖ ^ 2 + ‖v - xStar‖ ^ 2) := by
    nlinarith [htri_sq, hc_pos]
  have hcontract_sq : ‖u' - xStar‖ ^ 2 ≤ (1 - c / 2) * ‖u - xStar‖ ^ 2 := by
    rw [sub_mul, one_mul]
    linarith [hstep_sq, hc_bound, hhalf]
  have hrhs_sq : (ρ * ‖u - xStar‖) ^ 2 = (1 - c / 2) * ‖u - xStar‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hrad_nn]
  nlinarith [norm_nonneg (u' - xStar), mul_nonneg (Real.sqrt_nonneg (1 - c / 2))
    (norm_nonneg (u - xStar))]

/-- **Global geometric convergence in arbitrary real inner product spaces** for strongly monotone
Lipschitz operators (including infinite-dimensional Hilbert spaces). -/
theorem tendsto_extragradientSeq_of_stronglyMonotone {K : Set E} (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) {G : E → E} {α L γ : ℝ} (hα : 0 < α)
    (hL : 0 ≤ L) (hγ : 0 < γ) (hγL : γ * L < 1)
    (hstrong : GameTheory.IsStronglyMonotoneOperatorOn K α G)
    (hlip : ∀ x ∈ K, ∀ y ∈ K, ‖G x - G y‖ ≤ L * ‖x - y‖) (u₀ : E) :
    ∃! xStar, GameTheory.IsVariationalInequalitySol K G xStar ∧
      (∀ m : ℕ, ‖extragradientSeq K hne hcomp hconv G γ u₀ (m + 1) - xStar‖ ≤
        (Real.sqrt (1 - min (1 - γ ^ 2 * L ^ 2) (2 * γ * α) / 2)) ^ m *
          ‖extragradientSeq K hne hcomp hconv G γ u₀ 1 - xStar‖) ∧
      Tendsto (extragradientSeq K hne hcomp hconv G γ u₀) atTop (𝓝 xStar) := by
  have hL_max : α ≤ max α L := le_max_left α L
  have hlip_max : ∀ x ∈ K, ∀ y ∈ K, ‖G x - G y‖ ≤ max α L * ‖x - y‖ := fun x hx y hy ↦
    (hlip x hx y hy).trans (mul_le_mul_of_nonneg_right (le_max_right α L) (norm_nonneg _))
  obtain ⟨xStar, hxStar_vi, hxStar_uniq⟩ :=
    GameTheory.existsUnique_isVariationalInequalitySol_of_stronglyMonotone hne hcomp hconv hα
      hL_max hstrong hlip_max
  obtain ⟨hρ_nn, hρ_lt, hcontract⟩ :=
    korpelevich_stronglyMonotone_contract hne hcomp hconv hα hL hγ hγL hstrong hlip hxStar_vi
  set ρ := Real.sqrt (1 - min (1 - γ ^ 2 * L ^ 2) (2 * γ * α) / 2)
  set u := extragradientSeq K hne hcomp hconv G γ u₀
  have hgeom : ∀ m : ℕ, ‖u (m + 1) - xStar‖ ≤ ρ ^ m * ‖u 1 - xStar‖ := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
        have hkK : u (k + 1) ∈ K :=
          extragradientSeq_mem_of_pos K hne hcomp hconv G γ u₀ (Nat.succ_pos k)
        calc ‖u (k + 2) - xStar‖
            ≤ ρ * ‖u (k + 1) - xStar‖ := hcontract (u (k + 1)) hkK
          _ ≤ ρ * (ρ ^ k * ‖u 1 - xStar‖) := mul_le_mul_of_nonneg_left ih hρ_nn
          _ = ρ ^ (k + 1) * ‖u 1 - xStar‖ := by ring
  have hlim_shift : Tendsto (fun m ↦ u (m + 1)) atTop (𝓝 xStar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hpow : Tendsto (fun m ↦ ρ ^ m * ‖u 1 - xStar‖) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn hρ_lt).mul_const ‖u 1 - xStar‖
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow
      (Eventually.of_forall fun m ↦ norm_nonneg _) (Eventually.of_forall hgeom)
  have hlim : Tendsto u atTop (𝓝 xStar) := (tendsto_add_atTop_iff_nat 1).mp hlim_shift
  exact ⟨xStar, ⟨hxStar_vi, hgeom, hlim⟩, fun y ⟨hy_vi, _, _⟩ ↦ hxStar_uniq y hy_vi⟩

/-- Explicit geometric rate from `m = 0` when `u₀ ∈ K`. -/
theorem norm_extragradientSeq_sub_le_of_mem {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) {G : E → E} {α L γ : ℝ} (hα : 0 < α) (hL : 0 ≤ L) (hγ : 0 < γ)
    (hγL : γ * L < 1) (hstrong : GameTheory.IsStronglyMonotoneOperatorOn K α G)
    (hlip : ∀ x ∈ K, ∀ y ∈ K, ‖G x - G y‖ ≤ L * ‖x - y‖) {xStar u₀ : E}
    (hxStar : GameTheory.IsVariationalInequalitySol K G xStar) (hu₀ : u₀ ∈ K) (m : ℕ) :
    ‖extragradientSeq K hne hcomp hconv G γ u₀ m - xStar‖ ≤
      (Real.sqrt (1 - min (1 - γ ^ 2 * L ^ 2) (2 * γ * α) / 2)) ^ m * ‖u₀ - xStar‖ := by
  obtain ⟨hρ_nn, -, hcontract⟩ :=
    korpelevich_stronglyMonotone_contract hne hcomp hconv hα hL hγ hγL hstrong hlip hxStar
  set ρ := Real.sqrt (1 - min (1 - γ ^ 2 * L ^ 2) (2 * γ * α) / 2)
  induction m with
  | zero => simp
  | succ k ih =>
      have hkK : extragradientSeq K hne hcomp hconv G γ u₀ k ∈ K :=
        extragradientSeq_mem hne hcomp hconv G γ hu₀ k
      calc ‖extragradientSeq K hne hcomp hconv G γ u₀ (k + 1) - xStar‖
          ≤ ρ * ‖extragradientSeq K hne hcomp hconv G γ u₀ k - xStar‖ := hcontract _ hkK
        _ ≤ ρ * (ρ ^ k * ‖u₀ - xStar‖) := mul_le_mul_of_nonneg_left ih hρ_nn
        _ = ρ ^ (k + 1) * ‖u₀ - xStar‖ := by ring

end Convergence

section AffineAndNodalProjection

/-- A coercive linear operator `A : E →L[ℝ] E` shifted by a load vector `Lvec : E` defines an
`α`-strongly monotone affine operator `x ↦ A x - Lvec` on every subset `K`. -/
theorem isStronglyMonotoneOperatorOn_affine {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (K : Set E) (A : E →L[ℝ] E) (Lvec : E) {α : ℝ}
    (hcoerc : ∀ x : E, α * ‖x‖ ^ 2 ≤ inner ℝ (A x) x) :
    GameTheory.IsStronglyMonotoneOperatorOn K α (fun x ↦ A x - Lvec) := by
  intro x _ y _
  have hsub : (A x - Lvec) - (A y - Lvec) = A (x - y) := by
    rw [map_sub]
    abel
  rw [hsub]
  exact hcoerc (x - y)

/-- **Affine stiffness realization (`\vec A \vec u - \vec L`)**: for any nonempty closed convex
subset `K` of a real Hilbert space `E`, coercive continuous linear operator `A` (`α * ‖x‖^2 ≤
⟪A x, x⟫`, `0 < α`) with `‖A‖ ≤ M`, load vector `Lvec : E`, and `0 < γ` with `γ * M < 1`, the
extragradient iteration for `G x = A x - Lvec` converges geometrically to the unique solution of
`VI(K, G)`. -/
theorem affineVI_extragradient {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {K : Set E} (hne : K.Nonempty) (hclosed : IsClosed K) (hconv : Convex ℝ K)
    (A : E →L[ℝ] E) (Lvec : E) {α M γ : ℝ} (hα : 0 < α)
    (hcoerc : ∀ x : E, α * ‖x‖ ^ 2 ≤ inner ℝ (A x) x) (hbound : ‖A‖ ≤ M) (hγ : 0 < γ)
    (hγM : γ * M < 1) (u₀ : E) :
    ∃! xStar, GameTheory.IsVariationalInequalitySol K (fun x ↦ A x - Lvec) xStar ∧
      (∀ m : ℕ, ‖extragradientSeq K hne hclosed.isComplete hconv (fun x ↦ A x - Lvec) γ u₀
          (m + 1) - xStar‖ ≤
        (Real.sqrt (1 - min (1 - γ ^ 2 * M ^ 2) (2 * γ * α) / 2)) ^ m *
          ‖extragradientSeq K hne hclosed.isComplete hconv (fun x ↦ A x - Lvec) γ u₀ 1 -
            xStar‖) ∧
      Tendsto (extragradientSeq K hne hclosed.isComplete hconv (fun x ↦ A x - Lvec) γ u₀) atTop
        (𝓝 xStar) := by
  have hM : 0 ≤ M := (norm_nonneg A).trans hbound
  have hstrong := isStronglyMonotoneOperatorOn_affine K A Lvec hcoerc
  have hlip : ∀ x ∈ K, ∀ y ∈ K, ‖(A x - Lvec) - (A y - Lvec)‖ ≤ M * ‖x - y‖ := by
    intro x _ y _
    have hsub : (A x - Lvec) - (A y - Lvec) = A (x - y) := by
      rw [map_sub]
      abel
    rw [hsub]
    exact (A.le_opNorm (x - y)).trans (mul_le_mul_of_nonneg_right hbound (norm_nonneg _))
  exact tendsto_extragradientSeq_of_stronglyMonotone hne hclosed.isComplete hconv hα hM hγ hγM
    hstrong hlip u₀

/-- Closed convex nodal box `{w : EuclideanSpace ℝ (Fin n) | ∀ i, a ≤ w i ∧ w i ≤ b}` modeling
the nodal constraint set `𝕍_p^+` in coordinate form. -/
def nodalBoxSet (n : ℕ) (a b : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {w | ∀ i, a ≤ w i ∧ w i ≤ b}

/-- Definitional unfolding of `nodalBoxSet`. -/
theorem nodalBoxSet_def (n : ℕ) (a b : ℝ) :
    nodalBoxSet n a b = {w : EuclideanSpace ℝ (Fin n) | ∀ i, a ≤ w i ∧ w i ≤ b} :=
  rfl

/-- `nodalBoxSet n a b` is nonempty whenever `a ≤ b`. -/
theorem nodalBoxSet_nonempty (n : ℕ) {a b : ℝ} (hab : a ≤ b) : (nodalBoxSet n a b).Nonempty :=
  ⟨WithLp.toLp 2 (fun _ ↦ a), fun _ ↦ ⟨le_rfl, hab⟩⟩

/-- `nodalBoxSet n a b` is closed in `EuclideanSpace ℝ (Fin n)`. -/
theorem isClosed_nodalBoxSet (n : ℕ) (a b : ℝ) : IsClosed (nodalBoxSet n a b) := by
  have hrepr : nodalBoxSet n a b =
      ⋂ i : Fin n, {w : EuclideanSpace ℝ (Fin n) | a ≤ w i ∧ w i ≤ b} := by
    ext w
    simp [nodalBoxSet]
  rw [hrepr]
  refine isClosed_iInter fun i ↦ ?_
  have hcont : Continuous (fun w : EuclideanSpace ℝ (Fin n) ↦ w i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i)
  exact (isClosed_le continuous_const hcont).inter (isClosed_le hcont continuous_const)

/-- `nodalBoxSet n a b` is convex in `EuclideanSpace ℝ (Fin n)`. -/
theorem convex_nodalBoxSet (n : ℕ) (a b : ℝ) : Convex ℝ (nodalBoxSet n a b) := by
  intro w₁ hw₁ w₂ hw₂ s t hs ht hst i
  have h₁ := hw₁ i
  have h₂ := hw₂ i
  have hlo : a ≤ s * w₁ i + t * w₂ i := by
    calc a = s * a + t * a := by rw [← add_mul, hst, one_mul]
      _ ≤ s * w₁ i + t * w₂ i :=
        add_le_add (mul_le_mul_of_nonneg_left h₁.1 hs) (mul_le_mul_of_nonneg_left h₂.1 ht)
  have hhi : s * w₁ i + t * w₂ i ≤ b := by
    calc s * w₁ i + t * w₂ i ≤ s * b + t * b :=
          add_le_add (mul_le_mul_of_nonneg_left h₁.2 hs) (mul_le_mul_of_nonneg_left h₂.2 ht)
      _ = b := by rw [← add_mul, hst, one_mul]
  exact ⟨hlo, hhi⟩

/-- Closed convex nodal nonnegativity cone `{w : EuclideanSpace ℝ (Fin n) | ∀ i, 0 ≤ w i}`. -/
def nodalNonnegSet (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {w | ∀ i, 0 ≤ w i}

/-- Definitional unfolding of `nodalNonnegSet`. -/
theorem nodalNonnegSet_def (n : ℕ) :
    nodalNonnegSet n = {w : EuclideanSpace ℝ (Fin n) | ∀ i, 0 ≤ w i} :=
  rfl

/-- `nodalNonnegSet n` is nonempty (`0` belongs to it). -/
theorem nodalNonnegSet_nonempty (n : ℕ) : (nodalNonnegSet n).Nonempty :=
  ⟨0, fun _ ↦ le_rfl⟩

/-- `nodalNonnegSet n` is closed in `EuclideanSpace ℝ (Fin n)`. -/
theorem isClosed_nodalNonnegSet (n : ℕ) : IsClosed (nodalNonnegSet n) := by
  have hrepr : nodalNonnegSet n =
      ⋂ i : Fin n, {w : EuclideanSpace ℝ (Fin n) | 0 ≤ w i} := by
    ext w
    simp [nodalNonnegSet]
  rw [hrepr]
  refine isClosed_iInter fun i ↦ isClosed_le continuous_const
    (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i)

/-- `nodalNonnegSet n` is convex in `EuclideanSpace ℝ (Fin n)`. -/
theorem convex_nodalNonnegSet (n : ℕ) : Convex ℝ (nodalNonnegSet n) := by
  intro w₁ hw₁ w₂ hw₂ s t hs ht _ i
  change 0 ≤ s * w₁ i + t * w₂ i
  exact add_nonneg (mul_nonneg hs (hw₁ i)) (mul_nonneg ht (hw₂ i))

/-- Coordinatewise nodal clamping projection `𝒫(z)_i = min b (max a (z i))` matching Section 6
(`a = 0`, `b = ‖u₀‖_{L^∞}`). -/
def nodalBoxProj (n : ℕ) (a b : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ min b (max a (z i)))

/-- Definitional unfolding of `nodalBoxProj`. -/
theorem nodalBoxProj_def (n : ℕ) (a b : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    nodalBoxProj n a b z = WithLp.toLp 2 (fun i ↦ min b (max a (z i))) :=
  rfl

/-- Coordinatewise nodal clamping `nodalBoxProj n a b` equals `GameTheory.hilbertProjection` onto
`nodalBoxSet n a b` in `EuclideanSpace ℝ (Fin n)`. -/
theorem nodalBoxProj_eq_hilbertProjection (n : ℕ) {a b : ℝ} (hab : a ≤ b)
    (z : EuclideanSpace ℝ (Fin n)) :
    nodalBoxProj n a b z =
      GameTheory.hilbertProjection (nodalBoxSet n a b) (nodalBoxSet_nonempty n hab)
        (isClosed_nodalBoxSet n a b).isComplete (convex_nodalBoxSet n a b) z := by
  refine (GameTheory.eq_hilbertProjection_iff (nodalBoxSet_nonempty n hab)
    (isClosed_nodalBoxSet n a b).isComplete (convex_nodalBoxSet n a b)).mpr ⟨?_, fun y hy ↦ ?_⟩
  · intro i
    exact ⟨le_min hab (le_max_left a (z i)), min_le_left b _⟩
  · rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, PiLp.sub_apply]
    refine Finset.sum_nonpos fun i _ ↦ ?_
    have hyi := hy i
    change (y i - min b (max a (z i))) * (z i - min b (max a (z i))) ≤ 0
    rcases le_total (z i) a with hza | haz
    · have hmax : max a (z i) = a := max_eq_left hza
      have hmin : min b (max a (z i)) = a := by rw [hmax]; exact min_eq_right hab
      rw [hmin]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hyi.1) (sub_nonpos.mpr hza)
    · have hmax : max a (z i) = z i := max_eq_right haz
      rw [hmax]
      rcases le_total (z i) b with hzb | hbz
      · rw [min_eq_right hzb, sub_self, mul_zero]
      · rw [min_eq_left hbz]
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hyi.2) (sub_nonneg.mpr hbz)

/-- Coordinatewise nonnegativity projection `z_i ↦ max 0 (z_i)`. -/
def nodalNonnegProj (n : ℕ) (z : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ max 0 (z i))

/-- Definitional unfolding of `nodalNonnegProj`. -/
theorem nodalNonnegProj_def (n : ℕ) (z : EuclideanSpace ℝ (Fin n)) :
    nodalNonnegProj n z = WithLp.toLp 2 (fun i ↦ max 0 (z i)) :=
  rfl

/-- Coordinatewise nonnegativity projection `nodalNonnegProj n` equals
`GameTheory.hilbertProjection` onto `nodalNonnegSet n`. -/
theorem nodalNonnegProj_eq_hilbertProjection (n : ℕ) (z : EuclideanSpace ℝ (Fin n)) :
    nodalNonnegProj n z =
      GameTheory.hilbertProjection (nodalNonnegSet n) (nodalNonnegSet_nonempty n)
        (isClosed_nodalNonnegSet n).isComplete (convex_nodalNonnegSet n) z := by
  refine (GameTheory.eq_hilbertProjection_iff (nodalNonnegSet_nonempty n)
    (isClosed_nodalNonnegSet n).isComplete (convex_nodalNonnegSet n)).mpr ⟨?_, fun y hy ↦ ?_⟩
  · intro i
    exact le_max_left 0 (z i)
  · rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, PiLp.sub_apply]
    refine Finset.sum_nonpos fun i _ ↦ ?_
    have hyi := hy i
    change (y i - max 0 (z i)) * (z i - max 0 (z i)) ≤ 0
    rcases le_total (z i) 0 with hz0 | h0z
    · rw [max_eq_left hz0]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hyi) (sub_nonpos.mpr hz0)
    · rw [max_eq_right h0z, sub_self, mul_zero]

end AffineAndNodalProjection

end Papers.arxiv_2410_05040

end
