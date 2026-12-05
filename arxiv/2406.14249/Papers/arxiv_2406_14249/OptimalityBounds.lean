module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monse Guedes-Ayala, Pierre-Louis Poirion,
   Lars Schewe, Akiko Takeda, "Sparse Sub-gaussian Random Projections for Semidefinite
   Programming Relaxations", arXiv:2406.14249v1, https://arxiv.org/abs/2406.14249v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_14249.Defs
public import Papers.arxiv_2406_14249.FeasibilityLifting
public import Papers.arxiv_2406_14249.SparseSubgaussian

import PaperLib.Optimization.Conic.Duality
import PaperLib.Optimization.Conic.SemidefiniteCone
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Papers.arxiv_2406_14249.MatrixConcentration

/-!
# Approximate Feasibility, Regularized Conic Duality, and Optimality Bounds

Section 4 results of `arXiv:2406.14249` on approximate feasibility, regularized conic duality, and
high-probability optimality bounds under sparse sub-Gaussian random projections, formalized in Lean
with standard axioms:

1. **Approximate feasibility**: via spectral convex decomposition of bounded-trace primal feasible
   matrices, Carathéodory's theorem in `ℝ^m`, and quadratic-form concentration, the projected SDP
   is `ε`-feasible with probability at least
   `1 - 8 * (m + 1) * (∑ i, (A_i).rank) * exp (-sparseSubgaussianConst * δ^2 * k * γ^2)`.
2. **Regularized and standard conic duality**: modeling `(P_λ)/(D_λ)` on
   `SymmFrobenius (Fin n) ×_2 (ℝ^m ×_2 ℝ^m)` yields unconditional regularized primal Slater
   feasibility, strong duality `regDualOptVal = regPrimalOptVal`, dual attainment under boundedness,
   and `prop_equivalence_of_primal_of_bounded_dual` via the conic Stiemke alternative on
   `psdCone (Fin n)`.
3. **Optimality bounds and target dimension**: lifting and auxiliary-program duality combine with
   double-SVD Frobenius–nuclear concentration to yield sharp and rank-Frobenius optimality bounds
   for `(P_λ)` and `(P)`, together with a linear target-dimension `k` threshold.
4. **Concrete intended-domain witnesses**: non-degenerate `Fin 3 → Fin 2` compact-dual SDP and
   `Fin 2 → Fin 2` bounded-trace SDP realizations of the main theorems.

## Main declarations

- `lemma_approx_feasibility_sharp`, `lemma_approx_feasibility`.
- `isRegPrimalSlater_self`, `regDualOptVal_eq_regPrimalOptVal`,
  `exists_isRegDualOptimal_of_bot_lt_regPrimalOptVal`, `lemma_bounded_dual`,
  `lemm_strong_duality_of_projected`, `IsRegPrimalSlater.projected_of_surjective`.
- `prop_equivalence_of_primal_of_optimal_dual`, `prop_equivalence_of_primal_of_bounded_dual`.
- `prop_optimal_original_is_better_than_projected`, `exists_isRegDualOptimal_projected`,
  `thm_main_projected_sdp_optimality_sharp`, `thm_main_projected_sdp_optimality`,
  `cor_optimality_bounds_of_original_problem_sharp`, `cor_optimality_bounds_of_original_problem`,
  `target_dim_lower_bound`.
- `witnessCompactDualSdp`, `witnessBoundedTraceSdp`, and witness instantiations.

## Source correspondence

Corresponds to `main.tex`, Section 4
(`\label{sec: feasibility and optimality bound}`, lines 586–908):
- `\label{lemma: approx feasibility}`: `lemma_approx_feasibility_sharp`,
  `lemma_approx_feasibility`.
- `\label{lemma: bounded dual}`: `lemma_bounded_dual`.
- `\label{lemm: strong duality of projected}`: `lemm_strong_duality_of_projected`,
  `IsRegPrimalSlater.projected_of_surjective`.
- `\label{prop: equivalence of primal of bounded dual}`:
  `prop_equivalence_of_primal_of_optimal_dual`, `prop_equivalence_of_primal_of_bounded_dual`.
- `\label{prop: optimal original is better than projected}`:
  `prop_optimal_original_is_better_than_projected`.
- `\label{thm: main projected sdp optimality theorem}`:
  `thm_main_projected_sdp_optimality_sharp`, `thm_main_projected_sdp_optimality`.
- `\label{cor: optimality bounds of original problem}`:
  `cor_optimality_bounds_of_original_problem_sharp`, `cor_optimality_bounds_of_original_problem`.
- Target dimension `k` lower bound (lines 903–907): `target_dim_lower_bound`.

## Formalization notes

See `README.md#formalization-notes` for the `(2 ε + ε²) ‖Q‖_*` / `√(rank)` rank-scaling
refinements, the unconditional Slater status of `(P_λ)`, the `ε` typo in the error bound of
Theorem 11, and the `k^5` exponent correction.
-/

@[expose] public section

namespace Papers.arxiv_2406_14249

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators Matrix NNReal unitInterval

/-! ### 1. Approximate Feasibility via Spectral Decomposition and Carathéodory -/

section ApproximateFeasibility

private lemma frobeniusInner_vecMulVec_right {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) :
    frobeniusInner A (Matrix.vecMulVec x x) = x ⬝ᵥ (A *ᵥ x) := by
  rw [frobeniusInner_eq_sum]
  simp only [Matrix.vecMulVec_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma aemeasurable_entry_of_isSparseSubgaussianProjector {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {k n : ℕ} {γ : ℝ} {P : Ω → Matrix (Fin k) (Fin n) ℝ}
    (hP : IsSparseSubgaussianProjector μ k n γ P) (i : Fin k) (j : Fin n) :
    AEMeasurable (fun ω ↦ P ω i j) μ := by
  obtain ⟨_, _, _, B, G, _, _, hPeq, _, hB, hG⟩ := hP
  have heq : (fun ω ↦ P ω i j) = fun ω ↦ B i j ω * G i j ω := funext (hPeq i j)
  rw [heq]
  exact (hB i j).aemeasurable.mul (hG i j).aemeasurable

private lemma aemeasurable_frobeniusInner_congruenceMap {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {k n : ℕ} {γ : ℝ} {P : Ω → Matrix (Fin k) (Fin n) ℝ}
    (hP : IsSparseSubgaussianProjector μ k n γ P) (A B : Matrix (Fin n) (Fin n) ℝ) :
    AEMeasurable (fun ω ↦ frobeniusInner (congruenceMap (P ω) A) (congruenceMap (P ω) B)) μ := by
  have hcongr (M : Matrix (Fin n) (Fin n) ℝ) (a b : Fin k) :
      AEMeasurable (fun ω ↦ congruenceMap (P ω) M a b) μ := by
    simp only [congruenceMap_apply, Matrix.mul_apply, Matrix.transpose_apply]
    refine Finset.aemeasurable_fun_sum Finset.univ fun c _ ↦ ?_
    refine (Finset.aemeasurable_fun_sum Finset.univ fun d _ ↦ ?_).mul
      (aemeasurable_entry_of_isSparseSubgaussianProjector hP b c)
    exact (aemeasurable_entry_of_isSparseSubgaussianProjector hP a d).mul_const (M d c)
  simp_rw [frobeniusInner_eq_sum]
  refine Finset.aemeasurable_fun_sum Finset.univ fun a _ ↦
    Finset.aemeasurable_fun_sum Finset.univ fun b _ ↦ ?_
  exact (hcongr A a b).mul (hcongr B a b)

private lemma measureReal_compl_le_of_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s : Set Ω} {b : ℝ} (hs : NullMeasurableSet s μ)
    (h : 1 - b ≤ μ.real s) : μ.real sᶜ ≤ b := by
  linarith [probReal_compl_eq_one_sub₀ hs]

private lemma measureReal_compl_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s : Set Ω} {δ : ℝ} (hs : NullMeasurableSet s μ)
    (hcompl : μ.real sᶜ ≤ δ) : 1 - δ ≤ μ.real s := by
  linarith [probReal_compl_eq_one_sub₀ hs]

private lemma exists_spectral_decomp_posSemidef {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.PosSemidef) :
    ∃ (U : Matrix (Fin n) (Fin n) ℝ) (ev : Fin n → ℝ),
      Uᵀ * U = 1 ∧ (∀ j, 0 ≤ ev j) ∧ X = U * Matrix.diagonal ev * Uᵀ ∧
        X.trace = ∑ j, ev j := by
  have hH : X.IsHermitian := hX.isHermitian
  let U : Matrix (Fin n) (Fin n) ℝ := hH.eigenvectorUnitary
  let ev : Fin n → ℝ := hH.eigenvalues
  have hX_eq : X = U * Matrix.diagonal ev * Uᵀ := by
    have hU := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hU
    have hdiag : (RCLike.ofReal ∘ hH.eigenvalues : Fin n → ℝ) = ev := rfl
    have hstar : (star (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) = Uᵀ := rfl
    rw [hdiag] at hU
    exact hU.trans (by simp [U, hstar])
  have hU_orth : Uᵀ * U = 1 := by
    have hm : (Uᵀ * U : Matrix (Fin n) (Fin n) ℝ) = star (U : Matrix (Fin n) (Fin n) ℝ) * U := rfl
    rw [hm]
    exact Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.prop
  have htr : X.trace = ∑ j, ev j := by
    calc X.trace = (U * Matrix.diagonal ev * Uᵀ).trace := by rw [← hX_eq]
      _ = (Uᵀ * (U * Matrix.diagonal ev)).trace := Matrix.trace_mul_comm _ _
      _ = (Uᵀ * U * Matrix.diagonal ev).trace := by simp only [Matrix.mul_assoc]
      _ = ∑ j, ev j := by rw [hU_orth, Matrix.one_mul, Matrix.trace_diagonal]
  exact ⟨U, ev, hU_orth, hX.eigenvalues_nonneg, hX_eq, htr⟩

private lemma eq_zero_of_posSemidef_of_trace_eq_zero {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.PosSemidef) (htr : X.trace = 0) : X = 0 := by
  obtain ⟨U, ev, _, hev_nn, hX_eq, htr_sum⟩ := exists_spectral_decomp_posSemidef hX
  have hsum : ∑ j : Fin n, ev j = 0 := htr_sum.symm.trans htr
  have hev_zero : ∀ j : Fin n, ev j = 0 := fun j ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ hev_nn a).mp hsum j (Finset.mem_univ j)
  rw [hX_eq, show Matrix.diagonal ev = 0 by ext a b; simp [Matrix.diagonal_apply, hev_zero]]
  simp

private lemma posSemidef_sum {p ι : Type*} (s : Finset ι) (f : ι → Matrix p p ℝ)
    (hf : ∀ i ∈ s, (f i).PosSemidef) : (∑ i ∈ s, f i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.PosSemidef.zero]
  | insert a t hat ih =>
    rw [Finset.sum_insert hat]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma mem_convexHull_quadForms_of_posSemidef {n m : ℕ} (S : SdpData n m) {w : ℝ}
    (hw : 0 ≤ w) {X : Matrix (Fin n) (Fin n) ℝ} (hX : X ∈ S.primalFeasibleSet)
    (hX_tr_pos : 0 < X.trace) (hX_tr_le : X.trace ≤ w ^ 2) :
    S.b ∈ convexHull ℝ {v : Fin m → ℝ |
      ∃ x : Fin n → ℝ, ‖WithLp.toLp 2 x‖ ≤ w ∧ v = fun i ↦ x ⬝ᵥ (S.A i *ᵥ x)} := by
  obtain ⟨U, ev, hU_orth, hev_nn, hX_eq, htr_sum⟩ := exists_spectral_decomp_posSemidef hX.1
  let u : Fin n → Fin n → ℝ := fun j i ↦ U i j
  let α : Fin n → ℝ := fun j ↦ ev j / X.trace
  let y : Fin n → Fin n → ℝ := fun j i ↦ √(X.trace) * u j i
  have hα_nonneg : ∀ j : Fin n, 0 ≤ α j := fun j ↦ div_nonneg (hev_nn j) hX_tr_pos.le
  have hα_sum : ∑ j : Fin n, α j = 1 := by
    rw [← Finset.sum_div, ← htr_sum, div_self hX_tr_pos.ne']
  have hy_norm : ∀ j : Fin n, ‖WithLp.toLp 2 (y j)‖ ≤ w := by
    intro j
    have hu_norm : ‖WithLp.toLp 2 (u j)‖ = 1 := by
      have hjj := congrFun (congrFun hU_orth j) j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at hjj
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by
        rw [PiLp.norm_sq_eq_of_L2, one_pow]
        simpa [Real.norm_eq_abs, sq_abs, sq, u] using hjj)
    have hy_eq : WithLp.toLp 2 (y j) = √(X.trace) • WithLp.toLp 2 (u j) := by ext i; rfl
    rw [hy_eq, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), hu_norm, mul_one]
    exact (Real.sqrt_le_sqrt hX_tr_le).trans_eq (Real.sqrt_sq hw)
  have hX_decomp : X = ∑ j : Fin n, α j • Matrix.vecMulVec (y j) (y j) := by
    ext a b
    conv_lhs => rw [hX_eq]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hs : (∑ c : Fin n, U a c * Matrix.diagonal ev c j) = U a j * ev j := by
      simp [Matrix.diagonal_apply]
    rw [hs]
    have htr_sq : √(X.trace) * √(X.trace) = X.trace := Real.mul_self_sqrt hX_tr_pos.le
    dsimp [α, y, u]
    calc U a j * ev j * U b j
        = (ev j / X.trace) * ((√(X.trace) * √(X.trace)) * U a j * U b j) := by
          rw [htr_sq]; field_simp [hX_tr_pos.ne']
      _ = ev j / X.trace * ((√(X.trace) * U a j) * (√(X.trace) * U b j)) := by ring
  have hb_eq : S.b = Finset.univ.centerMass α (fun j i ↦ y j ⬝ᵥ (S.A i *ᵥ y j)) := by
    rw [Finset.centerMass_eq_of_sum_1 _ _ hα_sum]
    ext i
    rw [← hX.2 i, hX_decomp, frobeniusInner_sum_right]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, frobeniusInner_smul_right,
      frobeniusInner_vecMulVec_right]
  rw [hb_eq]
  exact Finset.univ.centerMass_mem_convexHull (fun j _ ↦ hα_nonneg j) (by linarith)
    fun j _ ↦ ⟨y j, hy_norm j, rfl⟩

/-- Sharp approximate feasibility of congruence-projected SDPs via spectral convex decomposition,
Carathéodory's theorem in `ℝ^m`, and quadratic-form concentration: if `(P)` has a feasible
matrix `X` with `X.trace ≤ w^2` (`0 ≤ w`), `0 ≤ δ < 1`, and
`(2 δ + δ^2) w^2 ‖A_i‖_* ≤ ε` for every `i`, then `(RP)` is `ε`-feasible with probability at
least `1 - 8 * (m + 1) * (∑ i, (A_i).rank) * exp (-sparseSubgaussianConst * δ^2 * k * γ^2)`. -/
theorem lemma_approx_feasibility_sharp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {k n m : ℕ} {γ : ℝ} {P : Ω → Matrix (Fin k) (Fin n) ℝ}
    (hP : IsSparseSubgaussianProjector μ k n γ P) (S : SdpData n m) {w δ ε : ℝ}
    (hw : 0 ≤ w) (hX : ∃ X ∈ S.primalFeasibleSet, X.trace ≤ w ^ 2)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hε : ∀ i : Fin m, (2 * δ + δ ^ 2) * w ^ 2 * Matrix.nuclearNorm (S.A i) ≤ ε) :
    1 - 8 * ((m + 1 : ℝ) * ∑ i : Fin m, ((S.A i).rank : ℝ)) *
        Real.exp (-sparseSubgaussianConst * δ ^ 2 * k * γ ^ 2) ≤
      μ.real {ω | (S.project (P ω)).IsEpsFeasible ε} := by
  have := isProbabilityMeasure_of_isSparseSubgaussianProjector hP
  obtain ⟨X, hX_feas, hX_tr_le⟩ := hX
  have htr_nonneg : 0 ≤ X.trace := hX_feas.1.trace_nonneg
  rcases eq_or_lt_of_le htr_nonneg with htr0 | htr_pos
  · have hX0 : X = 0 := eq_zero_of_posSemidef_of_trace_eq_zero hX_feas.1 htr0.symm
    have hsub : Set.univ ⊆ {ω | (S.project (P ω)).IsEpsFeasible ε} := fun ω _ ↦ by
      refine ⟨0, Matrix.PosSemidef.zero, fun i ↦ ?_⟩
      have hε_nonneg : 0 ≤ ε :=
        (mul_nonneg (mul_nonneg (by nlinarith) (sq_nonneg w))
          (Matrix.nuclearNorm_nonneg (S.A i))).trans (hε i)
      have hbi : S.b i = 0 := by rw [← hX_feas.2 i, hX0, frobeniusInner_zero_right]
      rw [SdpData.project_b, hbi, frobeniusInner_zero_right]
      exact ⟨by linarith, by linarith⟩
    have huniv_le : (1 : ℝ) ≤ μ.real {ω | (S.project (P ω)).IsEpsFeasible ε} := by
      calc (1 : ℝ) = μ.real (Set.univ : Set Ω) := by simp [Measure.real]
        _ ≤ μ.real {ω | (S.project (P ω)).IsEpsFeasible ε} := measureReal_mono hsub
    have hsum_nn : 0 ≤ ∑ i : Fin m, ((S.A i).rank : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    have hexp_nonneg : 0 ≤ 8 * ((m + 1 : ℝ) * ∑ i : Fin m, ((S.A i).rank : ℝ)) *
        Real.exp (-sparseSubgaussianConst * δ ^ 2 * k * γ ^ 2) := by positivity
    linarith
  · have hb_hull := mem_convexHull_quadForms_of_posSemidef S hw hX_feas htr_pos hX_tr_le
    obtain ⟨ι, _, z, α, hz_range, hz_indep, hα_pos, hα_sum, hcomb⟩ :=
      eq_pos_convex_span_of_mem_convexHull hb_hull
    have hcard_le : Fintype.card ι ≤ m + 1 := by
      have h1 := hz_indep.card_le_finrank_succ
      have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range z)) ≤ Module.finrank ℝ (Fin m → ℝ) :=
        Submodule.finrank_le _
      have h3 : Module.finrank ℝ (Fin m → ℝ) = m := Module.finrank_fin_fun ℝ
      omega
    have hzx : ∀ l : ι, ∃ x : Fin n → ℝ, ‖WithLp.toLp 2 x‖ ≤ w ∧
        z l = fun i ↦ x ⬝ᵥ (S.A i *ᵥ x) := fun l ↦ hz_range ⟨l, rfl⟩
    choose x_vec hx_norm hx_eq using hzx
    let ev (l : ι) (i : Fin m) : Set Ω := {ω |
      |((P ω *ᵥ x_vec l) ⬝ᵥ ((P ω * S.A i * (P ω)ᵀ) *ᵥ (P ω *ᵥ x_vec l))) -
          (x_vec l ⬝ᵥ (S.A i *ᵥ x_vec l))| ≤
        (2 * δ + δ ^ 2) * ‖WithLp.toLp 2 (x_vec l)‖ * ‖WithLp.toLp 2 (x_vec l)‖ *
          Matrix.nuclearNorm (S.A i)}
    have hm (l : ι) (i : Fin m) : NullMeasurableSet (ev l i) μ := by
      have hcongr_eq (ω : Ω) :
          (P ω *ᵥ x_vec l) ⬝ᵥ ((P ω * S.A i * (P ω)ᵀ) *ᵥ (P ω *ᵥ x_vec l)) =
            frobeniusInner (congruenceMap (P ω) (S.A i))
              (congruenceMap (P ω) (Matrix.vecMulVec (x_vec l) (x_vec l))) := by
        have hvm : congruenceMap (P ω) (Matrix.vecMulVec (x_vec l) (x_vec l)) =
            Matrix.vecMulVec (P ω *ᵥ x_vec l) (P ω *ᵥ x_vec l) := by
          ext a b
          simp only [congruenceMap_apply, Matrix.mul_apply, Matrix.transpose_apply,
            Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct]
          calc ∑ c : Fin n, (∑ d : Fin n, P ω a d * (x_vec l d * x_vec l c)) * P ω b c
              = ∑ c : Fin n, (∑ d : Fin n, P ω a d * x_vec l d) * (P ω b c * x_vec l c) := by
                refine Finset.sum_congr rfl fun c _ ↦ ?_
                simp only [Finset.sum_mul]
                refine Finset.sum_congr rfl fun d _ ↦ by ring
            _ = (∑ d : Fin n, P ω a d * x_vec l d) * (∑ c : Fin n, P ω b c * x_vec l c) := by
                rw [← Finset.mul_sum]
        rw [hvm, frobeniusInner_vecMulVec_right]
        rfl
      have hmeas : AEMeasurable (fun ω ↦
          |(P ω *ᵥ x_vec l) ⬝ᵥ ((P ω * S.A i * (P ω)ᵀ) *ᵥ (P ω *ᵥ x_vec l)) -
            (x_vec l ⬝ᵥ (S.A i *ᵥ x_vec l))|) μ := by
        simp_rw [hcongr_eq]
        exact continuous_abs.measurable.comp_aemeasurable
          ((aemeasurable_frobeniusInner_congruenceMap hP (S.A i)
            (Matrix.vecMulVec (x_vec l) (x_vec l))).sub_const _)
      exact hmeas.nullMeasurable measurableSet_Iic
    let good : Set Ω := ⋂ l : ι, ⋂ i : Fin m, ev l i
    have hgood_meas : NullMeasurableSet good μ :=
      NullMeasurableSet.iInter fun l ↦ NullMeasurableSet.iInter fun i ↦ hm l i
    have hsub : good ⊆ {ω | (S.project (P ω)).IsEpsFeasible ε} := by
      intro ω hω
      simp only [good, Set.mem_iInter, ev, Set.mem_ofPred_eq] at hω
      refine ⟨∑ l : ι, α l • Matrix.vecMulVec (P ω *ᵥ x_vec l) (P ω *ᵥ x_vec l),
        posSemidef_sum Finset.univ _ (fun l _ ↦
          (by simpa only [star_trivial] using
            Matrix.posSemidef_vecMulVec_self_star (P ω *ᵥ x_vec l) :
            (Matrix.vecMulVec (P ω *ᵥ x_vec l) (P ω *ᵥ x_vec l)).PosSemidef).smul
            (hα_pos l).le),
        fun i ↦ ?_⟩
      have hlhs : frobeniusInner ((S.project (P ω)).A i)
            (∑ l : ι, α l • Matrix.vecMulVec (P ω *ᵥ x_vec l) (P ω *ᵥ x_vec l)) =
          ∑ l : ι, α l * ((P ω *ᵥ x_vec l) ⬝ᵥ
            ((P ω * S.A i * (P ω)ᵀ) *ᵥ (P ω *ᵥ x_vec l))) := by
        rw [frobeniusInner_sum_right]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [frobeniusInner_smul_right, SdpData.project_A, congruenceMap_apply,
          frobeniusInner_vecMulVec_right]
      have hbi : (S.project (P ω)).b i = ∑ l : ι, α l * (x_vec l ⬝ᵥ (S.A i *ᵥ x_vec l)) := by
        rw [SdpData.project_b, ← hcomb]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hx_eq]
      have habs : |frobeniusInner ((S.project (P ω)).A i)
            (∑ l : ι, α l • Matrix.vecMulVec (P ω *ᵥ x_vec l) (P ω *ᵥ x_vec l)) -
            (S.project (P ω)).b i| ≤ ε := by
        rw [hlhs, hbi, ← Finset.sum_sub_distrib]
        calc |∑ l : ι, (α l * ((P ω *ᵥ x_vec l) ⬝ᵥ
                ((P ω * S.A i * (P ω)ᵀ) *ᵥ (P ω *ᵥ x_vec l))) -
              α l * (x_vec l ⬝ᵥ (S.A i *ᵥ x_vec l)))|
            ≤ ∑ l : ι, |α l * ((P ω *ᵥ x_vec l) ⬝ᵥ
                ((P ω * S.A i * (P ω)ᵀ) *ᵥ (P ω *ᵥ x_vec l))) -
              α l * (x_vec l ⬝ᵥ (S.A i *ᵥ x_vec l))| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ l : ι, α l * |((P ω *ᵥ x_vec l) ⬝ᵥ
                ((P ω * S.A i * (P ω)ᵀ) *ᵥ (P ω *ᵥ x_vec l))) -
              (x_vec l ⬝ᵥ (S.A i *ᵥ x_vec l))| := by
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              rw [← mul_sub, abs_mul, abs_of_pos (hα_pos l)]
          _ ≤ ∑ l : ι, α l * ((2 * δ + δ ^ 2) * w ^ 2 * Matrix.nuclearNorm (S.A i)) := by
              refine Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left ?_ (hα_pos l).le
              refine (hω l i).trans ?_
              have hsq : ‖WithLp.toLp 2 (x_vec l)‖ * ‖WithLp.toLp 2 (x_vec l)‖ ≤ w ^ 2 := by
                nlinarith [hx_norm l, norm_nonneg (WithLp.toLp 2 (x_vec l))]
              have hnn1 : 0 ≤ 2 * δ + δ ^ 2 := by nlinarith
              have hnn2 : 0 ≤ Matrix.nuclearNorm (S.A i) := Matrix.nuclearNorm_nonneg _
              calc (2 * δ + δ ^ 2) * ‖WithLp.toLp 2 (x_vec l)‖ * ‖WithLp.toLp 2 (x_vec l)‖ *
                    Matrix.nuclearNorm (S.A i)
                  = (2 * δ + δ ^ 2) *
                      (‖WithLp.toLp 2 (x_vec l)‖ * ‖WithLp.toLp 2 (x_vec l)‖) *
                      Matrix.nuclearNorm (S.A i) := by ring
                _ ≤ (2 * δ + δ ^ 2) * w ^ 2 * Matrix.nuclearNorm (S.A i) := by gcongr
          _ = (2 * δ + δ ^ 2) * w ^ 2 * Matrix.nuclearNorm (S.A i) := by
              rw [← Finset.sum_mul, hα_sum, one_mul]
          _ ≤ ε := hε i
      exact ⟨by linarith [(abs_le.mp habs).1], by linarith [(abs_le.mp habs).2]⟩
    have hgood_prob :
        1 - 8 * ((m + 1 : ℝ) * ∑ i : Fin m, ((S.A i).rank : ℝ)) *
          Real.exp (-sparseSubgaussianConst * δ ^ 2 * k * γ ^ 2) ≤ μ.real good := by
      refine measureReal_compl_le hgood_meas ?_
      have hcompl : goodᶜ = ⋃ l ∈ (Finset.univ : Finset ι),
          ⋃ i ∈ (Finset.univ : Finset (Fin m)), (ev l i)ᶜ := by
        ext ω; simp [good]
      rw [hcompl]
      have hev_le (l : ι) (i : Fin m) :
          μ.real (ev l i)ᶜ ≤
            8 * ((S.A i).rank : ℝ) * Real.exp (-sparseSubgaussianConst * δ ^ 2 * k * γ ^ 2) :=
        measureReal_compl_le_of_le (hm l i)
          (lemma_subgaussian_quadratic_form_sharp hP (S.A i) (x_vec l) (x_vec l) hδ0 hδ1)
      have hinner (l : ι) :
          μ.real (⋃ i ∈ (Finset.univ : Finset (Fin m)), (ev l i)ᶜ) ≤
            8 * (∑ i : Fin m, ((S.A i).rank : ℝ)) *
              Real.exp (-sparseSubgaussianConst * δ ^ 2 * k * γ ^ 2) := by
        refine (measureReal_biUnion_finset_le Finset.univ _).trans ?_
        calc ∑ i : Fin m, μ.real (ev l i)ᶜ
            ≤ ∑ i : Fin m, 8 * ((S.A i).rank : ℝ) *
                Real.exp (-sparseSubgaussianConst * δ ^ 2 * k * γ ^ 2) :=
              Finset.sum_le_sum fun i _ ↦ hev_le l i
          _ = 8 * (∑ i : Fin m, ((S.A i).rank : ℝ)) *
                Real.exp (-sparseSubgaussianConst * δ ^ 2 * k * γ ^ 2) := by
              rw [Finset.mul_sum, Finset.sum_mul]
      calc μ.real (⋃ l ∈ (Finset.univ : Finset ι),
              ⋃ i ∈ (Finset.univ : Finset (Fin m)), (ev l i)ᶜ)
          ≤ ∑ l : ι, μ.real (⋃ i ∈ (Finset.univ : Finset (Fin m)), (ev l i)ᶜ) :=
            measureReal_biUnion_finset_le Finset.univ _
        _ ≤ ∑ _l : ι, 8 * (∑ i : Fin m, ((S.A i).rank : ℝ)) *
              Real.exp (-sparseSubgaussianConst * δ ^ 2 * k * γ ^ 2) :=
            Finset.sum_le_sum fun l _ ↦ hinner l
        _ = (Fintype.card ι : ℝ) * (8 * (∑ i : Fin m, ((S.A i).rank : ℝ)) *
              Real.exp (-sparseSubgaussianConst * δ ^ 2 * k * γ ^ 2)) := by
            simp [nsmul_eq_mul]
        _ ≤ (m + 1 : ℝ) * (8 * (∑ i : Fin m, ((S.A i).rank : ℝ)) *
              Real.exp (-sparseSubgaussianConst * δ ^ 2 * k * γ ^ 2)) := by
            have hcard_r : (Fintype.card ι : ℝ) ≤ (m + 1 : ℝ) := by exact_mod_cast hcard_le
            have hsum_nn : 0 ≤ ∑ i : Fin m, ((S.A i).rank : ℝ) :=
              Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
            gcongr
        _ = 8 * ((m + 1 : ℝ) * ∑ i : Fin m, ((S.A i).rank : ℝ)) *
              Real.exp (-sparseSubgaussianConst * δ ^ 2 * k * γ ^ 2) := by ring
    exact hgood_prob.trans (measureReal_mono hsub)

open scoped Matrix.Norms.Frobenius in
/-- Rank-scaled Frobenius version of approximate feasibility under sparse sub-Gaussian projection:
if `(P)` has a feasible `X` with `X.trace ≤ w^2` (`0 ≤ w`), `0 ≤ δ < 1`, and
`3 δ w^2 √((A_i).rank) ‖A_i‖_F ≤ ε` for every `i`, then `(RP)` is `ε`-feasible with probability
at least `1 - 8 * (m + 1) * (∑ i, (A_i).rank) * exp (-sparseSubgaussianConst * δ^2 * k * γ^2)`. -/
theorem lemma_approx_feasibility {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {k n m : ℕ} {γ : ℝ} {P : Ω → Matrix (Fin k) (Fin n) ℝ}
    (hP : IsSparseSubgaussianProjector μ k n γ P) (S : SdpData n m) {w δ ε : ℝ}
    (hw : 0 ≤ w) (hX : ∃ X ∈ S.primalFeasibleSet, X.trace ≤ w ^ 2)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hε : ∀ i : Fin m, 3 * δ * w ^ 2 * √((S.A i).rank : ℝ) * ‖S.A i‖ ≤ ε) :
    1 - 8 * ((m + 1 : ℝ) * ∑ i : Fin m, ((S.A i).rank : ℝ)) *
        Real.exp (-sparseSubgaussianConst * δ ^ 2 * k * γ ^ 2) ≤
      μ.real {ω | (S.project (P ω)).IsEpsFeasible ε} := by
  refine lemma_approx_feasibility_sharp hP S hw hX hδ0 hδ1 fun i ↦ ?_
  have h2d : 2 * δ + δ ^ 2 ≤ 3 * δ := by nlinarith
  have hnuc : Matrix.nuclearNorm (S.A i) ≤ √((S.A i).rank : ℝ) * ‖S.A i‖ :=
    Matrix.nuclearNorm_le_sqrt_rank_mul_frobenius (S.A i)
  calc (2 * δ + δ ^ 2) * w ^ 2 * Matrix.nuclearNorm (S.A i)
      ≤ ((3 * δ) * w ^ 2) * Matrix.nuclearNorm (S.A i) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2d (sq_nonneg w))
          (Matrix.nuclearNorm_nonneg _)
    _ ≤ (3 * δ * w ^ 2) * (√((S.A i).rank : ℝ) * ‖S.A i‖) :=
        mul_le_mul_of_nonneg_left hnuc (by positivity)
    _ = 3 * δ * w ^ 2 * √((S.A i).rank : ℝ) * ‖S.A i‖ := by ring
    _ ≤ ε := hε i

end ApproximateFeasibility

/-! ### 2. Conic Bridge for `(P_λ)/(D_λ)` and Slater / Boundedness Lemmas -/

section RegularizedConicDuality

private lemma frobeniusInner_posSemidef_nonneg {p : Type*} [Fintype p]
    {A B : Matrix p p ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ frobeniusInner A B := by
  rw [frobeniusInner_eq_trace_mul_of_isSymm (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian)]
  exact hA.trace_mul_nonneg hB

/-- Unconditional Slater interior feasibility for the dual-bounded regularized primal `(P_λ)`,
constructed explicitly via `X = I_n` and strictly positive slack variables `λ̄, λ̲ > 0`. -/
theorem isRegPrimalSlater_self {n m : ℕ} (S : SdpData n m) : IsRegPrimalSlater S := by
  refine ⟨⟨1, fun i ↦ max (S.b i - frobeniusInner (S.A i) 1) 0 + 1,
      fun i ↦ max (frobeniusInner (S.A i) 1 - S.b i) 0 + 1⟩,
    ?_, fun i ↦ by positivity, fun i ↦ by positivity, fun i ↦ ?_⟩
  · refine Matrix.PosDef.of_dotProduct_mulVec_pos Matrix.isHermitian_one fun x hx ↦ ?_
    simp only [star_trivial, Matrix.one_mulVec, dotProduct]
    have hex : ∃ i : Fin n, x i ≠ 0 := by by_contra! h0; exact hx (funext h0)
    obtain ⟨i₀, hi₀⟩ := hex
    exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (x i))
      ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
  · dsimp
    rcases le_total (S.b i - frobeniusInner (S.A i) 1) 0 with hle | hge
    · rw [max_eq_right hle, max_eq_left (by linarith)]; ring
    · rw [max_eq_left hge, max_eq_right (by linarith)]; ring

/-- Unconditional interior Slater feasibility for the projected regularized primal `(RP_λ)`. -/
theorem lemm_strong_duality_of_projected {k n m : ℕ} (S : SdpData n m)
    (P : Matrix (Fin k) (Fin n) ℝ) :
    IsRegPrimalSlater (S.project P) :=
  isRegPrimalSlater_self (S.project P)

/-- Preservation of regularized primal Slater feasibility under full-row-rank projection
`Function.Surjective P.mulVec`. -/
theorem IsRegPrimalSlater.projected_of_surjective {k n m : ℕ} {S : SdpData n m}
    {P : Matrix (Fin k) (Fin n) ℝ} (hP : Function.Surjective P.mulVec)
    (hSlater : IsRegPrimalSlater S) :
    IsRegPrimalSlater (S.project P) := by
  obtain ⟨V, hVpd, _, _, heq⟩ := hSlater
  let Yhat : Matrix (Fin k) (Fin k) ℝ := congruenceMap P V.X
  refine ⟨⟨Yhat,
      fun i ↦ max ((frobeniusInner (S.A i) V.X + V.lamUpper i - V.lamLower i) -
        frobeniusInner ((S.project P).A i) Yhat) 0 + 1,
      fun i ↦ max (frobeniusInner ((S.project P).A i) Yhat -
        (frobeniusInner (S.A i) V.X + V.lamUpper i - V.lamLower i)) 0 + 1⟩,
    PosDef.congruenceMap_of_surjective hP hVpd,
    fun i ↦ by positivity, fun i ↦ by positivity, fun i ↦ ?_⟩
  have heq_i := heq i
  simp only [heq_i, SdpData.project_b]
  rcases le_total (S.b i - frobeniusInner ((S.project P).A i) Yhat) 0 with hle | hge
  · rw [max_eq_right hle, max_eq_left (by linarith)]; ring
  · rw [max_eq_left hge, max_eq_right (by linarith)]; ring

private abbrev RegSpace (n m : ℕ) : Type :=
  WithLp 2 (Matrix.SymmFrobenius (Fin n) ×
    WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)))

private noncomputable def regCone (n m : ℕ) : ProperCone ℝ (RegSpace n m) :=
  (ProperCone.psdCone (Fin n)).prodLp
    ((ProperCone.nonnegOrthant (Fin m)).prodLp (ProperCone.nonnegOrthant (Fin m)))

private lemma innerDual_regCone (n m : ℕ) :
    ProperCone.innerDual (regCone n m : Set (RegSpace n m)) = regCone n m := by
  rw [regCone, ProperCone.innerDual_prodLp, ProperCone.innerDual_prodLp,
    ProperCone.innerDual_psdCone, (ProperCone.isSelfDual_nonnegOrthant (Fin m)).innerDual_eq]

private noncomputable def regLinearMap {n m : ℕ} (S : SdpData n m) (hS : S.IsSymmetric) :
    RegSpace n m →ₗ[ℝ] EuclideanSpace ℝ (Fin m) where
  toFun z := WithLp.toLp 2 fun i : Fin m ↦
    inner ℝ (Matrix.SymmFrobenius.ofIsSymm (S.A i) (hS.2 i)) z.fst +
      z.snd.fst.ofLp i - z.snd.snd.ofLp i
  map_add' z₁ z₂ := by
    ext i
    simp only [WithLp.ofLp_add, Pi.add_apply, WithLp.add_fst, WithLp.add_snd, inner_add_right]
    ring
  map_smul' r z := by
    ext i
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      WithLp.smul_fst, WithLp.smul_snd, inner_smul_right]
    ring

private noncomputable def regOp {n m : ℕ} (S : SdpData n m) (hS : S.IsSymmetric) :
    RegSpace n m →L[ℝ] EuclideanSpace ℝ (Fin m) where
  toLinearMap := regLinearMap S hS
  cont := LinearMap.continuous_of_finiteDimensional (regLinearMap S hS)

private noncomputable def regRhs {n m : ℕ} (S : SdpData n m) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 S.b

private noncomputable def regCost {n m : ℕ} (S : SdpData n m) (hS : S.IsSymmetric)
    (B : DualBounds m) : RegSpace n m :=
  WithLp.toLp 2 (Matrix.SymmFrobenius.ofIsSymm S.C hS.1,
    WithLp.toLp 2 (WithLp.toLp 2 B.ub, WithLp.toLp 2 (-B.lb)))

private lemma regOp_adjoint {n m : ℕ} (S : SdpData n m) (hS : S.IsSymmetric)
    (y : EuclideanSpace ℝ (Fin m)) :
    (regOp S hS).adjoint y =
      WithLp.toLp 2 (∑ i : Fin m, y.ofLp i • Matrix.SymmFrobenius.ofIsSymm (S.A i) (hS.2 i),
        WithLp.toLp 2 (y, -y)) := by
  apply ext_inner_left ℝ
  intro z
  rw [ContinuousLinearMap.adjoint_inner_right]
  simp only [regOp, regLinearMap, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
    WithLp.prod_inner_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    inner_sum, inner_smul_right, inner_neg_right]
  rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [WithLp.fst, WithLp.snd]
  rw [real_inner_comm]
  ring

private lemma inner_symm_ofIsSymm_eq_frobeniusInner {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (X : Matrix.SymmFrobenius (Fin n)) :
    inner ℝ (Matrix.SymmFrobenius.ofIsSymm A hA) X = frobeniusInner A X.toMatrix := by
  rw [Matrix.SymmFrobenius.inner_eq_sum, frobeniusInner_eq_sum,
    Matrix.SymmFrobenius.toMatrix_ofIsSymm]

private lemma regPrimal_bridge_mem {n m : ℕ} (S : SdpData n m) (hS : S.IsSymmetric)
    (B : DualBounds m) (V : RegPrimalVar n m) (hV : V ∈ regPrimalFeasibleSet S) :
    let hsymm : V.X.IsSymm := Matrix.isHermitian_iff_isSymm.mp hV.1.isHermitian
    let z : RegSpace n m := WithLp.toLp 2 (Matrix.SymmFrobenius.ofIsSymm V.X hsymm,
      WithLp.toLp 2 (WithLp.toLp 2 V.lamUpper, WithLp.toLp 2 V.lamLower))
    z ∈ (regCone n m).primalFeasible (regOp S hS) (regRhs S) ∧
      inner ℝ (regCost S hS B) z = regPrimalObj S B V := by
  intro hsymm z
  refine ⟨⟨⟨hV.1, hV.2.1, hV.2.2.1⟩, ?_⟩, ?_⟩
  · ext i
    simp only [regOp, regLinearMap, regRhs, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
      AddHom.coe_mk, z, WithLp.ofLp_toLp, WithLp.toLp_fst, WithLp.toLp_snd,
      inner_symm_ofIsSymm_eq_frobeniusInner, Matrix.SymmFrobenius.toMatrix_ofIsSymm]
    exact hV.2.2.2 i
  · simp only [regCost, z, WithLp.prod_inner_apply, inner_symm_ofIsSymm_eq_frobeniusInner,
      Matrix.SymmFrobenius.toMatrix_ofIsSymm, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Pi.neg_apply, regPrimalObj_def]
    simp_rw [mul_neg, Finset.sum_neg_distrib]
    ring

private lemma regPrimal_bridge_unfold {n m : ℕ} (S : SdpData n m) (hS : S.IsSymmetric)
    (B : DualBounds m) (z : RegSpace n m)
    (hz : z ∈ (regCone n m).primalFeasible (regOp S hS) (regRhs S)) :
    let V : RegPrimalVar n m := ⟨z.fst.toMatrix, z.snd.fst.ofLp, z.snd.snd.ofLp⟩
    V ∈ regPrimalFeasibleSet S ∧ regPrimalObj S B V = inner ℝ (regCost S hS B) z := by
  intro V
  refine ⟨⟨hz.1.1, hz.1.2.1, hz.1.2.2, fun i ↦ ?_⟩, ?_⟩
  · have hi := congrFun (congrArg WithLp.ofLp hz.2) i
    simp only [regOp, regLinearMap, regRhs, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
      AddHom.coe_mk, WithLp.ofLp_toLp, inner_symm_ofIsSymm_eq_frobeniusInner] at hi
    exact hi
  · simp only [V, regPrimalObj_def, regCost, WithLp.prod_inner_apply,
      inner_symm_ofIsSymm_eq_frobeniusInner, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Pi.neg_apply]
    dsimp only [WithLp.fst, WithLp.snd]
    simp_rw [mul_neg, Finset.sum_neg_distrib]
    ring

private lemma regPrimalOptVal_eq_conic {n m : ℕ} (S : SdpData n m) (hS : S.IsSymmetric)
    (B : DualBounds m) :
    (regCone n m).primalOptVal (regOp S hS) (regRhs S) (regCost S hS B) = regPrimalOptVal S B := by
  apply le_antisymm
  · rw [le_regPrimalOptVal_iff]
    intro V hV
    obtain ⟨hz, hobj⟩ := regPrimal_bridge_mem S hS B V hV
    rw [← hobj]
    exact ProperCone.primalOptVal_le_of_mem hz
  · rw [ProperCone.le_primalOptVal_iff]
    intro z hz
    obtain ⟨hV, hobj⟩ := regPrimal_bridge_unfold S hS B z hz
    rw [← hobj]
    exact regPrimalOptVal_le_of_mem hV

private lemma regDual_bridge_iff {n m : ℕ} (S : SdpData n m) (hS : S.IsSymmetric)
    (B : DualBounds m) (y : EuclideanSpace ℝ (Fin m)) :
    y ∈ (regCone n m).dualFeasible (regOp S hS) (regCost S hS B) ↔
      y.ofLp ∈ regDualFeasibleSet S B := by
  rw [ProperCone.mem_dualFeasible_iff, innerDual_regCone]
  simp only [regCone, ProperCone.mem_prodLp_iff, ProperCone.mem_psdCone_iff,
    ProperCone.mem_nonnegOrthant_iff]
  rw [regOp_adjoint]
  have hfst : (regCost S hS B - WithLp.toLp 2
        (∑ i : Fin m, y.ofLp i • Matrix.SymmFrobenius.ofIsSymm (S.A i) (hS.2 i),
          WithLp.toLp 2 (y, -y))).fst.toMatrix =
      S.C - ∑ i : Fin m, y.ofLp i • S.A i := by
    simp only [regCost, WithLp.sub_fst, WithLp.toLp_fst, map_sub,
      Matrix.SymmFrobenius.toMatrix_ofIsSymm, map_sum, map_smul]
  have hsnd1 (i : Fin m) :
      ((regCost S hS B - WithLp.toLp 2
        (∑ j : Fin m, y.ofLp j • Matrix.SymmFrobenius.ofIsSymm (S.A j) (hS.2 j),
          WithLp.toLp 2 (y, -y))).snd.fst.ofLp i) = B.ub i - y.ofLp i := by
    simp [regCost]
  have hsnd2 (i : Fin m) :
      ((regCost S hS B - WithLp.toLp 2
        (∑ j : Fin m, y.ofLp j • Matrix.SymmFrobenius.ofIsSymm (S.A j) (hS.2 j),
          WithLp.toLp 2 (y, -y))).snd.snd.ofLp i) = y.ofLp i - B.lb i := by
    simp only [regCost, WithLp.sub_snd, WithLp.toLp_snd, WithLp.ofLp_sub, Pi.sub_apply,
      WithLp.ofLp_neg, Pi.neg_apply]
    ring
  simp only [hfst, hsnd1, hsnd2, mem_regDualFeasibleSet_iff, sub_nonneg]
  exact ⟨fun ⟨hpsd, hub, hlb⟩ ↦ ⟨hpsd, fun i ↦ ⟨hlb i, hub i⟩⟩,
    fun ⟨hpsd, hbox⟩ ↦ ⟨hpsd, fun i ↦ (hbox i).2, fun i ↦ (hbox i).1⟩⟩

private lemma regDual_inner_eq {n m : ℕ} (S : SdpData n m) (y : EuclideanSpace ℝ (Fin m)) :
    inner ℝ (regRhs S) y = S.dualObj y.ofLp := by
  simp only [regRhs, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, SdpData.dualObj_def]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma regDualOptVal_eq_conic {n m : ℕ} (S : SdpData n m) (hS : S.IsSymmetric)
    (B : DualBounds m) :
    (regCone n m).dualOptVal (regOp S hS) (regRhs S) (regCost S hS B) = regDualOptVal S B := by
  apply le_antisymm
  · rw [ProperCone.dualOptVal_le_iff]
    intro y hy
    rw [regDual_inner_eq]
    exact le_regDualOptVal_of_mem ((regDual_bridge_iff S hS B y).mp hy)
  · rw [regDualOptVal_le_iff]
    intro y hy
    have hy' : WithLp.toLp 2 y ∈ (regCone n m).dualFeasible (regOp S hS) (regCost S hS B) :=
      (regDual_bridge_iff S hS B (WithLp.toLp 2 y)).mpr hy
    have heq : S.dualObj y = inner ℝ (regRhs S) (WithLp.toLp 2 y) := by rw [regDual_inner_eq]
    rw [heq]
    exact ProperCone.le_dualOptVal_of_mem hy'

private lemma reg_hasPrimalSlater_conic {n m : ℕ} (S : SdpData n m) (hS : S.IsSymmetric) :
    (regCone n m).HasPrimalSlater (regOp S hS) (regRhs S) := by
  obtain ⟨V, hVpd, hU, hL, heq⟩ := isRegPrimalSlater_self S
  have hsymm : V.X.IsSymm := Matrix.isHermitian_iff_isSymm.mp hVpd.isHermitian
  let z : RegSpace n m := WithLp.toLp 2 (Matrix.SymmFrobenius.ofIsSymm V.X hsymm,
    WithLp.toLp 2 (WithLp.toLp 2 V.lamUpper, WithLp.toLp 2 V.lamLower))
  refine ⟨z, ?_, ?_⟩
  · rw [regCone, ProperCone.mem_interior_prodLp_iff, ProperCone.mem_interior_prodLp_iff,
      ProperCone.mem_interior_psdCone_iff, ProperCone.mem_interior_nonnegOrthant_iff,
      ProperCone.mem_interior_nonnegOrthant_iff]
    exact ⟨hVpd, hU, hL⟩
  · ext i
    simp only [regOp, regLinearMap, regRhs, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
      AddHom.coe_mk, z, WithLp.ofLp_toLp, WithLp.toLp_fst, WithLp.toLp_snd,
      inner_symm_ofIsSymm_eq_frobeniusInner, Matrix.SymmFrobenius.toMatrix_ofIsSymm]
    exact heq i

/-- Strong conic duality for the dual-bounded regularized SDP pair `(P_λ)/(D_λ)` on symmetric
problem data: `regDualOptVal S B = regPrimalOptVal S B`. -/
theorem regDualOptVal_eq_regPrimalOptVal {n m : ℕ} {S : SdpData n m} (hS : S.IsSymmetric)
    (B : DualBounds m) :
    regDualOptVal S B = regPrimalOptVal S B := by
  rw [← regDualOptVal_eq_conic S hS B, ← regPrimalOptVal_eq_conic S hS B]
  exact (reg_hasPrimalSlater_conic S hS).dualOptVal_eq_primalOptVal

/-- Dual attainment for `(P_λ)/(D_λ)` on symmetric problem data: whenever
`⊥ < regPrimalOptVal S B`, there exists a regularized dual optimal vector `y*` attaining
`regPrimalOptVal S B`. -/
theorem exists_isRegDualOptimal_of_bot_lt_regPrimalOptVal {n m : ℕ} {S : SdpData n m}
    (hS : S.IsSymmetric) (B : DualBounds m) (hbdd : ⊥ < regPrimalOptVal S B) :
    ∃ ystar : Fin m → ℝ, IsRegDualOptimal S B ystar ∧
      (S.dualObj ystar : EReal) = regPrimalOptVal S B := by
  rw [← regPrimalOptVal_eq_conic S hS B] at hbdd
  obtain ⟨y, hyOpt, hyEq⟩ :=
    (reg_hasPrimalSlater_conic S hS).exists_isDualOptimal_of_bot_lt_primalOptVal hbdd
  refine ⟨y.ofLp, ?_, ?_⟩
  · rw [isRegDualOptimal_iff_regDualOptVal_eq]
    refine ⟨(regDual_bridge_iff S hS B y).mp hyOpt.1, ?_⟩
    rw [← regDualOptVal_eq_conic S hS B, ← regDual_inner_eq]
    exact (ProperCone.isDualOptimal_iff_dualOptVal_eq.mp hyOpt).2
  · rw [← regDual_inner_eq, ← regPrimalOptVal_eq_conic S hS B]
    exact hyEq

/-- Feasibility and finiteness of the projected regularized primal–dual pair `(RP_λ)/(RD_λ)`
whenever `(P_λ)` is bounded below (`⊥ < regPrimalOptVal S B`), together with existence of a
projected regularized dual optimizer `z*`. -/
theorem lemma_bounded_dual {k n m : ℕ} {S : SdpData n m} (hS : S.IsSymmetric)
    {B : DualBounds m} (hbdd : ⊥ < regPrimalOptVal S B) (P : Matrix (Fin k) (Fin n) ℝ) :
    ⊥ < regPrimalOptVal (S.project P) B ∧
      regPrimalOptVal (S.project P) B < ⊤ ∧
      ⊥ < regDualOptVal (S.project P) B ∧
      regDualOptVal (S.project P) B < ⊤ ∧
      ∃ zstar : Fin m → ℝ, IsRegDualOptimal (S.project P) B zstar := by
  have hbot_p : ⊥ < regPrimalOptVal (S.project P) B :=
    hbdd.trans_le (regPrimalOptVal_le_projected S B P)
  obtain ⟨V, hVpd, hU, hL, heq⟩ := isRegPrimalSlater_self (S.project P)
  have hV_feas : V ∈ regPrimalFeasibleSet (S.project P) :=
    ⟨hVpd.posSemidef, fun i ↦ (hU i).le, fun i ↦ (hL i).le, heq⟩
  have htop_p : regPrimalOptVal (S.project P) B < ⊤ :=
    (regPrimalOptVal_le_of_mem hV_feas).trans_lt (EReal.coe_lt_top _)
  have hbot_d : ⊥ < regDualOptVal (S.project P) B := by
    rw [regDualOptVal_eq_regPrimalOptVal (hS.project P) B]
    exact hbot_p
  have htop_d : regDualOptVal (S.project P) B < ⊤ :=
    (regDualOptVal_le_regPrimalOptVal (S.project P) B).trans_lt htop_p
  obtain ⟨zstar, hzOpt, _⟩ :=
    exists_isRegDualOptimal_of_bot_lt_regPrimalOptVal (hS.project P) B hbot_p
  exact ⟨hbot_p, htop_p, hbot_d, htop_d, zstar, hzOpt⟩

end RegularizedConicDuality

/-! ### 3. Equivalence Between Original and Regularized SDPs -/

section StandardConicBridge

private noncomputable def stdLinearMap {n m : ℕ} (S : SdpData n m) (hS : S.IsSymmetric) :
    Matrix.SymmFrobenius (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) where
  toFun X := WithLp.toLp 2 fun i : Fin m ↦
    inner ℝ (Matrix.SymmFrobenius.ofIsSymm (S.A i) (hS.2 i)) X
  map_add' X₁ X₂ := by ext i; simp only [WithLp.ofLp_add, Pi.add_apply, inner_add_right]
  map_smul' r X := by
    ext i; simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      inner_smul_right]

private noncomputable def stdOp {n m : ℕ} (S : SdpData n m) (hS : S.IsSymmetric) :
    Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) where
  toLinearMap := stdLinearMap S hS
  cont := LinearMap.continuous_of_finiteDimensional (stdLinearMap S hS)

private lemma stdOp_adjoint {n m : ℕ} (S : SdpData n m) (hS : S.IsSymmetric)
    (y : EuclideanSpace ℝ (Fin m)) :
    (stdOp S hS).adjoint y =
      ∑ i : Fin m, y.ofLp i • Matrix.SymmFrobenius.ofIsSymm (S.A i) (hS.2 i) := by
  apply ext_inner_left ℝ
  intro X
  rw [ContinuousLinearMap.adjoint_inner_right]
  simp only [stdOp, stdLinearMap, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, inner_sum, inner_smul_right]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_comm, mul_comm]

private lemma stdPrimalOptVal_eq_conic {n m : ℕ} (S : SdpData n m) (hS : S.IsSymmetric) :
    (ProperCone.psdCone (Fin n)).primalOptVal (stdOp S hS) (WithLp.toLp 2 S.b)
      (Matrix.SymmFrobenius.ofIsSymm S.C hS.1) = S.primalOptVal := by
  apply le_antisymm
  · rw [SdpData.le_primalOptVal_iff]
    intro X hX
    have hsymm : X.IsSymm := Matrix.isHermitian_iff_isSymm.mp hX.1.isHermitian
    let Xs : Matrix.SymmFrobenius (Fin n) := Matrix.SymmFrobenius.ofIsSymm X hsymm
    have hXs : Xs ∈ (ProperCone.psdCone (Fin n)).primalFeasible (stdOp S hS) (WithLp.toLp 2 S.b) :=
      ⟨hX.1, by
        ext i
        simp only [stdOp, stdLinearMap, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
          AddHom.coe_mk, WithLp.ofLp_toLp, inner_symm_ofIsSymm_eq_frobeniusInner,
          Xs, Matrix.SymmFrobenius.toMatrix_ofIsSymm]
        exact hX.2 i⟩
    have hobj : inner ℝ (Matrix.SymmFrobenius.ofIsSymm S.C hS.1) Xs = S.primalObj X := by
      rw [inner_symm_ofIsSymm_eq_frobeniusInner, Matrix.SymmFrobenius.toMatrix_ofIsSymm,
        SdpData.primalObj_def]
    rw [← hobj]
    exact ProperCone.primalOptVal_le_of_mem hXs
  · rw [ProperCone.le_primalOptVal_iff]
    intro X hX
    have hX' : X.toMatrix ∈ S.primalFeasibleSet := ⟨hX.1, fun i ↦ by
      have hi := congrFun (congrArg WithLp.ofLp hX.2) i
      simpa [stdOp, stdLinearMap, inner_symm_ofIsSymm_eq_frobeniusInner] using hi⟩
    have hobj : S.primalObj X.toMatrix = inner ℝ (Matrix.SymmFrobenius.ofIsSymm S.C hS.1) X := by
      rw [inner_symm_ofIsSymm_eq_frobeniusInner, SdpData.primalObj_def]
    rw [← hobj]
    exact SdpData.primalOptVal_le_of_mem hX'

private lemma stdDual_bridge_iff {n m : ℕ} (S : SdpData n m) (hS : S.IsSymmetric)
    (y : EuclideanSpace ℝ (Fin m)) :
    y ∈ (ProperCone.psdCone (Fin n)).dualFeasible (stdOp S hS)
        (Matrix.SymmFrobenius.ofIsSymm S.C hS.1) ↔
      y.ofLp ∈ S.dualFeasibleSet := by
  rw [ProperCone.mem_dualFeasible_iff, ProperCone.innerDual_psdCone, ProperCone.mem_psdCone_iff,
    stdOp_adjoint, map_sub, Matrix.SymmFrobenius.toMatrix_ofIsSymm, map_sum]
  simp only [map_smul, Matrix.SymmFrobenius.toMatrix_ofIsSymm, SdpData.mem_dualFeasibleSet_iff]

private lemma stdDualOptVal_eq_conic {n m : ℕ} (S : SdpData n m) (hS : S.IsSymmetric) :
    (ProperCone.psdCone (Fin n)).dualOptVal (stdOp S hS) (WithLp.toLp 2 S.b)
      (Matrix.SymmFrobenius.ofIsSymm S.C hS.1) = S.dualOptVal := by
  apply le_antisymm
  · rw [ProperCone.dualOptVal_le_iff]
    intro y hy
    rw [show inner ℝ (WithLp.toLp 2 S.b : EuclideanSpace ℝ (Fin m)) y = S.dualObj y.ofLp by
      simp [PiLp.inner_apply, SdpData.dualObj_def, mul_comm]]
    exact SdpData.le_dualOptVal_of_mem ((stdDual_bridge_iff S hS y).mp hy)
  · rw [SdpData.dualOptVal_le_iff]
    intro y hy
    have hy' : WithLp.toLp 2 y ∈ (ProperCone.psdCone (Fin n)).dualFeasible (stdOp S hS)
        (Matrix.SymmFrobenius.ofIsSymm S.C hS.1) :=
      (stdDual_bridge_iff S hS (WithLp.toLp 2 y)).mpr hy
    have heq : S.dualObj y = inner ℝ (WithLp.toLp 2 S.b : EuclideanSpace ℝ (Fin m))
        (WithLp.toLp 2 y) := by
      simp [PiLp.inner_apply, SdpData.dualObj_def, mul_comm]
    rw [heq]
    exact ProperCone.le_dualOptVal_of_mem hy'

/-- Equivalence of `(P)` and `(P_λ)` given zero duality gap `S.primalOptVal = S.dualOptVal` and
existence of a dual optimizer `y*` strictly inside the open dual box `(lb_i, ub_i)`. -/
theorem prop_equivalence_of_primal_of_optimal_dual {n m : ℕ} {S : SdpData n m}
    (hgap : S.primalOptVal = S.dualOptVal) {B : DualBounds m} {ystar : Fin m → ℝ}
    (hyOpt : S.IsDualOptimal ystar)
    (hybox : ∀ i : Fin m, B.lb i < ystar i ∧ ystar i < B.ub i) :
    S.primalOptVal = S.dualOptVal ∧
      S.dualOptVal = regPrimalOptVal S B ∧
      regPrimalOptVal S B = regDualOptVal S B ∧
      ∀ V : RegPrimalVar n m,
        IsRegPrimalOptimal S B V ↔
          V.lamUpper = 0 ∧ V.lamLower = 0 ∧ S.IsPrimalOptimal V.X := by
  have hy_reg : ystar ∈ regDualFeasibleSet S B :=
    ⟨hyOpt.1, fun i ↦ ⟨(hybox i).1.le, (hybox i).2.le⟩⟩
  have hd_eq : S.dualOptVal = (S.dualObj ystar : EReal) :=
    (SdpData.isDualOptimal_iff_dualOptVal_eq.mp hyOpt).2
  have hreg_p_le_p : regPrimalOptVal S B ≤ S.primalOptVal := by
    refine SdpData.le_primalOptVal_iff.mpr fun X hX ↦ ?_
    let V₀ : RegPrimalVar n m := ⟨X, 0, 0⟩
    have hV₀_feas : V₀ ∈ regPrimalFeasibleSet S :=
      ⟨hX.1, fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun i ↦ by simpa [V₀] using hX.2 i⟩
    have hobj : regPrimalObj S B V₀ = S.primalObj X := by
      simp [regPrimalObj_def, SdpData.primalObj_def, V₀]
    rw [← hobj]
    exact regPrimalOptVal_le_of_mem hV₀_feas
  have h_dy_le_rd : S.dualOptVal ≤ regDualOptVal S B := by
    rw [hd_eq]; exact le_regDualOptVal_of_mem hy_reg
  have h_rd_le_rp : regDualOptVal S B ≤ regPrimalOptVal S B :=
    regDualOptVal_le_regPrimalOptVal S B
  have h_rp_eq_d : regPrimalOptVal S B = S.dualOptVal :=
    le_antisymm (hreg_p_le_p.trans_eq hgap) (h_dy_le_rd.trans h_rd_le_rp)
  have h_rd_eq_d : regDualOptVal S B = S.dualOptVal :=
    le_antisymm (h_rd_le_rp.trans_eq h_rp_eq_d) h_dy_le_rd
  refine ⟨hgap, h_rp_eq_d.symm, h_rp_eq_d.trans h_rd_eq_d.symm, fun V ↦ ⟨fun hV ↦ ?_, fun hV ↦ ?_⟩⟩
  · obtain ⟨hV_feas, hV_val⟩ := isRegPrimalOptimal_iff_regPrimalOptVal_eq.mp hV
    have hval_eq : regPrimalObj S B V = S.dualObj ystar :=
      EReal.coe_eq_coe_iff.mp (hV_val.symm.trans (h_rp_eq_d.trans hd_eq))
    have hgap_eq := reg_duality_gap_eq (B := B) hV_feas ystar
    rw [hval_eq, sub_self] at hgap_eq
    have h1_nn : 0 ≤ frobeniusInner (S.C - ∑ i : Fin m, ystar i • S.A i) V.X :=
      frobeniusInner_posSemidef_nonneg hyOpt.1 hV_feas.1
    have h2_nn : 0 ≤ ∑ i : Fin m, V.lamUpper i * (B.ub i - ystar i) :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hV_feas.2.1 i) (sub_nonneg.mpr (hybox i).2.le)
    have h3_nn : 0 ≤ ∑ i : Fin m, V.lamLower i * (ystar i - B.lb i) :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hV_feas.2.2.1 i) (sub_nonneg.mpr (hybox i).1.le)
    have hsum_u : ∑ i : Fin m, V.lamUpper i * (B.ub i - ystar i) = 0 := by linarith
    have hsum_l : ∑ i : Fin m, V.lamLower i * (ystar i - B.lb i) = 0 := by linarith
    have hu : V.lamUpper = 0 := by
      ext i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        mul_nonneg (hV_feas.2.1 j) (sub_nonneg.mpr (hybox j).2.le)).mp hsum_u i (Finset.mem_univ i)
      exact (mul_eq_zero.mp hi).resolve_right (sub_ne_zero.mpr (hybox i).2.ne')
    have hl : V.lamLower = 0 := by
      ext i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        mul_nonneg (hV_feas.2.2.1 j) (sub_nonneg.mpr (hybox j).1.le)).mp hsum_l i
        (Finset.mem_univ i)
      exact (mul_eq_zero.mp hi).resolve_right (sub_ne_zero.mpr (hybox i).1.ne')
    refine ⟨hu, hl, SdpData.isPrimalOptimal_iff_primalOptVal_eq.mpr ⟨⟨hV_feas.1, fun i ↦ ?_⟩, ?_⟩⟩
    · have hc := hV_feas.2.2.2 i; rw [hu, hl] at hc; simpa using hc
    · have hobj : S.primalObj V.X = regPrimalObj S B V := by
        simp [regPrimalObj_def, SdpData.primalObj_def, hu, hl]
      rw [hobj, ← hV_val, h_rp_eq_d, ← hgap]
  · obtain ⟨hu, hl, hVX⟩ := hV
    rw [isRegPrimalOptimal_iff_regPrimalOptVal_eq]
    have hVX_eq := SdpData.isPrimalOptimal_iff_primalOptVal_eq.mp hVX
    refine ⟨⟨hVX.1.1, fun i ↦ by simp [hu], fun i ↦ by simp [hl], fun i ↦ by
        simpa [hu, hl] using hVX.1.2 i⟩, ?_⟩
    have hobj : regPrimalObj S B V = S.primalObj V.X := by
      simp [regPrimalObj_def, SdpData.primalObj_def, hu, hl]
    rw [hobj, ← hVX_eq.2, hgap, h_rp_eq_d]

/-- Equivalence of the original SDP `(P)` and dual-bounded regularized SDP `(P_λ)` when `(P)` and
`(D)` are feasible and every dual feasible vector `y ∈ F_{(D)}` lies strictly inside the open box
`(lb_i, ub_i)`. -/
theorem prop_equivalence_of_primal_of_bounded_dual {n m : ℕ} {S : SdpData n m}
    (hS : S.IsSymmetric) (hP : S.primalFeasibleSet.Nonempty)
    (hD : S.dualFeasibleSet.Nonempty) {B : DualBounds m}
    (hbox : ∀ y ∈ S.dualFeasibleSet, ∀ i : Fin m, B.lb i < y i ∧ y i < B.ub i) :
    S.primalOptVal = S.dualOptVal ∧
      S.dualOptVal = regPrimalOptVal S B ∧
      regPrimalOptVal S B = regDualOptVal S B ∧
      ∀ V : RegPrimalVar n m,
        IsRegPrimalOptimal S B V ↔
          V.lamUpper = 0 ∧ V.lamLower = 0 ∧ S.IsPrimalOptimal V.X := by
  have hno_rec : ¬ ∃ d : EuclideanSpace ℝ (Fin m),
      (stdOp S hS).adjoint d ∈
        ProperCone.innerDual (ProperCone.psdCone (Fin n) : Set (Matrix.SymmFrobenius (Fin n))) ∧
      (stdOp S hS).adjoint d ≠ 0 := by
    rintro ⟨d, hd_cone, hd_ne⟩
    rw [ProperCone.innerDual_psdCone, ProperCone.mem_psdCone_iff, stdOp_adjoint, map_sum] at hd_cone
    simp only [map_smul, Matrix.SymmFrobenius.toMatrix_ofIsSymm] at hd_cone
    have hd_nz : d ≠ 0 := fun h0 ↦ hd_ne (by rw [h0, map_zero])
    have hex : ∃ i₀ : Fin m, d.ofLp i₀ ≠ 0 := by
      by_contra! hall; exact hd_nz (by ext i; exact hall i)
    obtain ⟨i₀, hi₀⟩ := hex
    obtain ⟨y₀, hy₀⟩ := hD
    let t : ℝ := (|y₀ i₀ - B.lb i₀| + |y₀ i₀ - B.ub i₀| + 1) / |d.ofLp i₀|
    have ht_pos : 0 < t := by positivity
    let y₁ : Fin m → ℝ := fun i ↦ y₀ i - t * d.ofLp i
    have hy₁ : y₁ ∈ S.dualFeasibleSet := by
      rw [SdpData.mem_dualFeasibleSet_iff]
      have hdecomp : S.C - ∑ i : Fin m, y₁ i • S.A i =
          (S.C - ∑ i : Fin m, y₀ i • S.A i) + t • ∑ i : Fin m, d.ofLp i • S.A i := by
        simp only [y₁, sub_smul, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul]
        abel
      rw [hdecomp]
      exact hy₀.add (hd_cone.smul ht_pos.le)
    obtain ⟨hlb, hub⟩ := hbox y₁ hy₁ i₀
    have habs_t : |t * d.ofLp i₀| = |y₀ i₀ - B.lb i₀| + |y₀ i₀ - B.ub i₀| + 1 := by
      rw [abs_mul, abs_of_pos ht_pos]
      dsimp [t]
      field_simp [abs_ne_zero.mpr hi₀]
    have hlt_lb : y₀ i₀ - B.lb i₀ ≤ |y₀ i₀ - B.lb i₀| := le_abs_self _
    have hlt_ub : B.ub i₀ - y₀ i₀ ≤ |y₀ i₀ - B.ub i₀| := by rw [abs_sub_comm]; exact le_abs_self _
    rcases abs_cases (t * d.ofLp i₀) with ⟨hpos, _⟩ | ⟨hneg, _⟩
    · have : y₁ i₀ ≤ B.lb i₀ := by
        dsimp [y₁]; linarith [abs_nonneg (y₀ i₀ - B.ub i₀)]
      linarith
    · have : B.ub i₀ ≤ y₁ i₀ := by
        dsimp [y₁]; linarith [abs_nonneg (y₀ i₀ - B.lb i₀)]
      linarith
  obtain ⟨X₀, hX₀_int, hX₀_ker⟩ :=
    ((ProperCone.isSolid_psdCone (Fin n)).exists_mem_interior_apply_eq_zero_iff
      (stdOp S hS)).mpr hno_rec
  obtain ⟨X₁, hX₁⟩ := hP
  have hX₁_symm : X₁.IsSymm := Matrix.isHermitian_iff_isSymm.mp hX₁.1.isHermitian
  let X₁s : Matrix.SymmFrobenius (Fin n) := Matrix.SymmFrobenius.ofIsSymm X₁ hX₁_symm
  let Xbar : Matrix.SymmFrobenius (Fin n) := X₁s + X₀
  have hX₀_pd : X₀.toMatrix.PosDef := ProperCone.mem_interior_psdCone_iff.mp hX₀_int
  have hXbar_pd : Xbar.toMatrix.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos Xbar.isHermitian_toMatrix fun x hx ↦ ?_
    have heq : star x ⬝ᵥ Xbar.toMatrix.mulVec x =
        star x ⬝ᵥ X₁.mulVec x + star x ⬝ᵥ X₀.toMatrix.mulVec x := by
      change star x ⬝ᵥ (X₁ + X₀.toMatrix) *ᵥ x = _; rw [Matrix.add_mulVec, dotProduct_add]
    rw [heq]
    exact add_pos_of_nonneg_of_pos (hX₁.1.dotProduct_mulVec_nonneg x)
      (hX₀_pd.dotProduct_mulVec_pos hx)
  have hSlater : (ProperCone.psdCone (Fin n)).HasPrimalSlater (stdOp S hS) (WithLp.toLp 2 S.b) := by
    refine ⟨Xbar, ProperCone.mem_interior_psdCone_iff.mpr hXbar_pd, ?_⟩
    rw [map_add, hX₀_ker, add_zero]
    ext i
    simp only [stdOp, stdLinearMap, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
      AddHom.coe_mk, WithLp.ofLp_toLp, inner_symm_ofIsSymm_eq_frobeniusInner, X₁s,
      Matrix.SymmFrobenius.toMatrix_ofIsSymm]
    exact hX₁.2 i
  have hgap : S.primalOptVal = S.dualOptVal := by
    rw [← stdPrimalOptVal_eq_conic S hS, ← stdDualOptVal_eq_conic S hS]
    exact hSlater.dualOptVal_eq_primalOptVal.symm
  obtain ⟨y₀, hy₀⟩ := hD
  have hD_conic : ((ProperCone.psdCone (Fin n)).dualFeasible (stdOp S hS)
      (Matrix.SymmFrobenius.ofIsSymm S.C hS.1)).Nonempty :=
    ⟨WithLp.toLp 2 y₀, (stdDual_bridge_iff S hS (WithLp.toLp 2 y₀)).mpr hy₀⟩
  obtain ⟨ystar, hyOpt_conic, _⟩ := hSlater.exists_isDualOptimal_of_dualFeasible_nonempty hD_conic
  have hyOpt : S.IsDualOptimal ystar.ofLp := by
    rw [SdpData.isDualOptimal_iff_dualOptVal_eq]
    refine ⟨(stdDual_bridge_iff S hS ystar).mp hyOpt_conic.1, ?_⟩
    rw [← stdDualOptVal_eq_conic S hS]
    have heq : S.dualObj ystar.ofLp =
        inner ℝ (WithLp.toLp 2 S.b : EuclideanSpace ℝ (Fin m)) ystar := by
      simp [PiLp.inner_apply, SdpData.dualObj_def, mul_comm]
    rw [heq]
    exact (ProperCone.isDualOptimal_iff_dualOptVal_eq.mp hyOpt_conic).2
  exact prop_equivalence_of_primal_of_optimal_dual hgap hyOpt (hbox ystar.ofLp hyOpt.1)

end StandardConicBridge

/-! ### 4. Optimality Bounds for `(P_λ)` and `(P)`, and Target Dimension Bound -/

section OptimalityBounds

/-- Monotonicity of regularized primal optimal values under congruence projection:
`regPrimalOptVal S B ≤ regPrimalOptVal (S.project P) B`. -/
theorem prop_optimal_original_is_better_than_projected {k n m : ℕ} (S : SdpData n m)
    (B : DualBounds m) (P : Matrix (Fin k) (Fin n) ℝ) :
    regPrimalOptVal S B ≤ regPrimalOptVal (S.project P) B :=
  regPrimalOptVal_le_projected S B P

/-- Existence of a regularized dual optimizer `z*` for the projected problem `(RD_λ)` whenever
`(P_λ)` admits an optimal solution `V*` on symmetric data `S`. -/
theorem exists_isRegDualOptimal_projected {k n m : ℕ} {S : SdpData n m} (hS : S.IsSymmetric)
    {B : DualBounds m} {Vstar : RegPrimalVar n m} (hV : IsRegPrimalOptimal S B Vstar)
    (P : Matrix (Fin k) (Fin n) ℝ) :
    ∃ zstar : Fin m → ℝ, IsRegDualOptimal (S.project P) B zstar := by
  have hbdd : ⊥ < regPrimalOptVal S B := by
    rw [(isRegPrimalOptimal_iff_regPrimalOptVal_eq.mp hV).2]
    exact EReal.bot_lt_coe _
  exact (lemma_bounded_dual hS hbdd P).2.2.2.2

open scoped Matrix.Norms.Frobenius in
/-- Sharp main optimality bound for the projected regularized SDP `(RP_λ)`: for symmetric `S`,
optimal `V*` of `(P_λ)`, and `0 ≤ ε < 1`, with probability at least
`1 - 8 * (C.rank * X*.rank + ∑ i, (A_i).rank * X*.rank) * exp (-sparseSubgaussianConst * ε^2 *`
`k * γ^2)`, every optimizer `z*` of `(RD_λ)` gives
`regPrimalOptVal (S.project (P ω)) B - E ≤ regPrimalOptVal S B ≤ regPrimalOptVal (S.project`
`(P ω)) B`, with sharp nuclear–Frobenius error `E`. -/
theorem thm_main_projected_sdp_optimality_sharp
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {k n m : ℕ} {γ : ℝ}
    {P : Ω → Matrix (Fin k) (Fin n) ℝ} (hP : IsSparseSubgaussianProjector μ k n γ P)
    {S : SdpData n m} (hS : S.IsSymmetric) {B : DualBounds m} {Vstar : RegPrimalVar n m}
    (hV : IsRegPrimalOptimal S B Vstar) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    1 - 8 * ((S.C.rank : ℝ) * (Vstar.X.rank : ℝ) +
        ∑ i : Fin m, ((S.A i).rank : ℝ) * (Vstar.X.rank : ℝ)) *
        Real.exp (-sparseSubgaussianConst * ε ^ 2 * k * γ ^ 2) ≤
      μ.real {ω | ∀ zstar : Fin m → ℝ, IsRegDualOptimal (S.project (P ω)) B zstar →
        regPrimalOptVal (S.project (P ω)) B -
          (((2 * ε * ‖S.C‖ + ε ^ 2 * Matrix.nuclearNorm S.C) * Matrix.nuclearNorm Vstar.X +
            ∑ i : Fin m, |zstar i| *
              ((2 * ε * ‖S.A i‖ + ε ^ 2 * Matrix.nuclearNorm (S.A i)) *
                Matrix.nuclearNorm Vstar.X) : ℝ) : EReal) ≤
          regPrimalOptVal S B ∧
        regPrimalOptVal S B ≤ regPrimalOptVal (S.project (P ω)) B} := by
  have := isProbabilityMeasure_of_isSparseSubgaussianProjector hP
  obtain ⟨hV_feas, hV_val⟩ := isRegPrimalOptimal_iff_regPrimalOptVal_eq.mp hV
  let evC : Set Ω := {ω |
    |frobeniusInner (congruenceMap (P ω) S.C) (congruenceMap (P ω) Vstar.X) -
        frobeniusInner S.C Vstar.X| ≤
      (2 * ε * ‖S.C‖ + ε ^ 2 * Matrix.nuclearNorm S.C) * Matrix.nuclearNorm Vstar.X}
  let evA (i : Fin m) : Set Ω := {ω |
    |frobeniusInner (congruenceMap (P ω) (S.A i)) (congruenceMap (P ω) Vstar.X) -
        frobeniusInner (S.A i) Vstar.X| ≤
      (2 * ε * ‖S.A i‖ + ε ^ 2 * Matrix.nuclearNorm (S.A i)) * Matrix.nuclearNorm Vstar.X}
  have hmC : NullMeasurableSet evC μ :=
    (continuous_abs.measurable.comp_aemeasurable
      ((aemeasurable_frobeniusInner_congruenceMap hP S.C Vstar.X).sub_const _)).nullMeasurable
      measurableSet_Iic
  have hmA (i : Fin m) : NullMeasurableSet (evA i) μ :=
    (continuous_abs.measurable.comp_aemeasurable
      ((aemeasurable_frobeniusInner_congruenceMap hP (S.A i) Vstar.X).sub_const _)).nullMeasurable
      measurableSet_Iic
  let good : Set Ω := evC ∩ ⋂ i : Fin m, evA i
  have hgood_meas : NullMeasurableSet good μ :=
    hmC.inter (NullMeasurableSet.iInter hmA)
  have hsub : good ⊆ {ω | ∀ zstar : Fin m → ℝ, IsRegDualOptimal (S.project (P ω)) B zstar →
      regPrimalOptVal (S.project (P ω)) B -
        (((2 * ε * ‖S.C‖ + ε ^ 2 * Matrix.nuclearNorm S.C) * Matrix.nuclearNorm Vstar.X +
          ∑ i : Fin m, |zstar i| *
            ((2 * ε * ‖S.A i‖ + ε ^ 2 * Matrix.nuclearNorm (S.A i)) *
              Matrix.nuclearNorm Vstar.X) : ℝ) : EReal) ≤
        regPrimalOptVal S B ∧
      regPrimalOptVal S B ≤ regPrimalOptVal (S.project (P ω)) B} := by
    intro ω hω zstar hz
    refine ⟨?_, regPrimalOptVal_le_projected S B (P ω)⟩
    obtain ⟨hz_feas, hz_val⟩ := isRegDualOptimal_iff_regDualOptVal_eq.mp hz
    have hproj_eq : regPrimalOptVal (S.project (P ω)) B = (S.dualObj zstar : EReal) := by
      rw [← regDualOptVal_eq_regPrimalOptVal (hS.project (P ω)) B, hz_val,
        SdpData.dualObj_project]
    rw [hproj_eq, hV_val, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    let S' := S.auxProjected (P ω) Vstar.X
    let V' : RegPrimalVar k m :=
      ⟨congruenceMap (P ω) Vstar.X, Vstar.lamUpper, Vstar.lamLower⟩
    have hV'_feas : V' ∈ regPrimalFeasibleSet S' :=
      project_mem_regPrimalFeasibleSet_auxProjected (P ω) hV_feas
    have hz'_feas : zstar ∈ regDualFeasibleSet S' B := by
      rwa [regDualFeasibleSet_auxProjected_eq]
    have hweak : S'.dualObj zstar ≤ regPrimalObj S' B V' :=
      reg_weak_duality_of_mem hV'_feas hz'_feas
    have hC_abs : |frobeniusInner (congruenceMap (P ω) S.C) (congruenceMap (P ω) Vstar.X) -
          frobeniusInner S.C Vstar.X| ≤
        (2 * ε * ‖S.C‖ + ε ^ 2 * Matrix.nuclearNorm S.C) * Matrix.nuclearNorm Vstar.X := hω.1
    have hC_bound : regPrimalObj S' B V' ≤ regPrimalObj S B Vstar +
        (2 * ε * ‖S.C‖ + ε ^ 2 * Matrix.nuclearNorm S.C) * Matrix.nuclearNorm Vstar.X := by
      simp only [regPrimalObj_def, S', SdpData.auxProjected_C, V']
      linarith [(abs_le.mp hC_abs).2]
    have hA_bound : S.dualObj zstar - ∑ i : Fin m, |zstar i| *
          ((2 * ε * ‖S.A i‖ + ε ^ 2 * Matrix.nuclearNorm (S.A i)) *
            Matrix.nuclearNorm Vstar.X) ≤
        S'.dualObj zstar := by
      have hdiff : S.dualObj zstar - S'.dualObj zstar =
          ∑ i : Fin m, zstar i * (frobeniusInner (S.A i) Vstar.X -
            frobeniusInner (congruenceMap (P ω) (S.A i)) (congruenceMap (P ω) Vstar.X)) := by
        simp only [SdpData.dualObj_def, S', SdpData.auxProjected_b, auxRhs_def,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      have hle_sum : S.dualObj zstar - S'.dualObj zstar ≤
          ∑ i : Fin m, |zstar i| *
            ((2 * ε * ‖S.A i‖ + ε ^ 2 * Matrix.nuclearNorm (S.A i)) *
              Matrix.nuclearNorm Vstar.X) := by
        rw [hdiff]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hAi := hω.2
        simp only [Set.mem_iInter, evA, Set.mem_ofPred_eq] at hAi
        have habs_i : |frobeniusInner (S.A i) Vstar.X -
              frobeniusInner (congruenceMap (P ω) (S.A i)) (congruenceMap (P ω) Vstar.X)| ≤
            (2 * ε * ‖S.A i‖ + ε ^ 2 * Matrix.nuclearNorm (S.A i)) *
              Matrix.nuclearNorm Vstar.X := by
          rw [abs_sub_comm]; exact hAi i
        calc zstar i * (frobeniusInner (S.A i) Vstar.X -
              frobeniusInner (congruenceMap (P ω) (S.A i)) (congruenceMap (P ω) Vstar.X))
            ≤ |zstar i * (frobeniusInner (S.A i) Vstar.X -
                frobeniusInner (congruenceMap (P ω) (S.A i)) (congruenceMap (P ω) Vstar.X))| :=
              le_abs_self _
          _ = |zstar i| * |frobeniusInner (S.A i) Vstar.X -
                frobeniusInner (congruenceMap (P ω) (S.A i)) (congruenceMap (P ω) Vstar.X)| :=
              abs_mul _ _
          _ ≤ |zstar i| * ((2 * ε * ‖S.A i‖ + ε ^ 2 * Matrix.nuclearNorm (S.A i)) *
                Matrix.nuclearNorm Vstar.X) :=
              mul_le_mul_of_nonneg_left habs_i (abs_nonneg _)
      linarith
    linarith
  have hgood_prob :
      1 - 8 * ((S.C.rank : ℝ) * (Vstar.X.rank : ℝ) +
          ∑ i : Fin m, ((S.A i).rank : ℝ) * (Vstar.X.rank : ℝ)) *
          Real.exp (-sparseSubgaussianConst * ε ^ 2 * k * γ ^ 2) ≤ μ.real good := by
    refine measureReal_compl_le hgood_meas ?_
    have hcompl : goodᶜ = (evC)ᶜ ∪ ⋃ i ∈ (Finset.univ : Finset (Fin m)), (evA i)ᶜ := by
      ext ω; simp [good]
    rw [hcompl]
    have hC_le : μ.real (evC)ᶜ ≤ 8 * ((S.C.rank : ℝ) * (Vstar.X.rank : ℝ)) *
        Real.exp (-sparseSubgaussianConst * ε ^ 2 * k * γ ^ 2) :=
      measureReal_compl_le_of_le hmC
        (lemma_frobenius_and_nuclear_bound_sharp hP S.C Vstar.X hε0 hε1)
    have hA_le (i : Fin m) : μ.real (evA i)ᶜ ≤
        8 * (((S.A i).rank : ℝ) * (Vstar.X.rank : ℝ)) *
          Real.exp (-sparseSubgaussianConst * ε ^ 2 * k * γ ^ 2) :=
      measureReal_compl_le_of_le (hmA i)
        (lemma_frobenius_and_nuclear_bound_sharp hP (S.A i) Vstar.X hε0 hε1)
    calc μ.real ((evC)ᶜ ∪ ⋃ i ∈ (Finset.univ : Finset (Fin m)), (evA i)ᶜ)
        ≤ μ.real (evC)ᶜ + μ.real (⋃ i ∈ (Finset.univ : Finset (Fin m)), (evA i)ᶜ) :=
          measureReal_union_le _ _
      _ ≤ μ.real (evC)ᶜ + ∑ i : Fin m, μ.real (evA i)ᶜ :=
          add_le_add_right (measureReal_biUnion_finset_le Finset.univ _) _
      _ ≤ 8 * ((S.C.rank : ℝ) * (Vstar.X.rank : ℝ)) *
              Real.exp (-sparseSubgaussianConst * ε ^ 2 * k * γ ^ 2) +
            ∑ i : Fin m, 8 * (((S.A i).rank : ℝ) * (Vstar.X.rank : ℝ)) *
              Real.exp (-sparseSubgaussianConst * ε ^ 2 * k * γ ^ 2) := by
          gcongr; exact hA_le _
      _ = 8 * ((S.C.rank : ℝ) * (Vstar.X.rank : ℝ) +
            ∑ i : Fin m, ((S.A i).rank : ℝ) * (Vstar.X.rank : ℝ)) *
            Real.exp (-sparseSubgaussianConst * ε ^ 2 * k * γ ^ 2) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
  exact hgood_prob.trans (measureReal_mono hsub)

open scoped Matrix.Norms.Frobenius in
private lemma two_mul_frob_add_sq_nuclear_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hεr : ε * √(M.rank : ℝ) ≤ 1) :
    2 * ε * ‖M‖ + ε ^ 2 * Matrix.nuclearNorm M ≤ 3 * ε * ‖M‖ := by
  have hnuc : Matrix.nuclearNorm M ≤ √(M.rank : ℝ) * ‖M‖ :=
    Matrix.nuclearNorm_le_sqrt_rank_mul_frobenius M
  calc 2 * ε * ‖M‖ + ε ^ 2 * Matrix.nuclearNorm M
      ≤ 2 * ε * ‖M‖ + ε ^ 2 * (√(M.rank : ℝ) * ‖M‖) := by gcongr
    _ = 2 * ε * ‖M‖ + ε * (ε * √(M.rank : ℝ)) * ‖M‖ := by ring
    _ ≤ 2 * ε * ‖M‖ + ε * 1 * ‖M‖ := by
        have h1 : ε * (ε * √(M.rank : ℝ)) ≤ ε * 1 := mul_le_mul_of_nonneg_left hεr hε0
        have h2 : ε * (ε * √(M.rank : ℝ)) * ‖M‖ ≤ ε * 1 * ‖M‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg M)
        linarith
    _ = 3 * ε * ‖M‖ := by ring

open scoped Matrix.Norms.Frobenius in
/-- Rank-scaled Frobenius main optimality bound for the projected regularized SDP `(RP_λ)`:
under `ε * √(C.rank) ≤ 1` and `∀ i, ε * √((A_i).rank) ≤ 1`,
`regPrimalOptVal (S.project (P ω)) B - (3 ε ‖C‖_F ‖X*‖_* + ∑ i, |z*_i| 3 ε ‖A_i‖_F ‖X*‖_*) ≤`
`regPrimalOptVal S B ≤ regPrimalOptVal (S.project (P ω)) B`. -/
theorem thm_main_projected_sdp_optimality
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {k n m : ℕ} {γ : ℝ}
    {P : Ω → Matrix (Fin k) (Fin n) ℝ} (hP : IsSparseSubgaussianProjector μ k n γ P)
    {S : SdpData n m} (hS : S.IsSymmetric) {B : DualBounds m} {Vstar : RegPrimalVar n m}
    (hV : IsRegPrimalOptimal S B Vstar) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hεC : ε * √(S.C.rank : ℝ) ≤ 1)
    (hεA : ∀ i : Fin m, ε * √((S.A i).rank : ℝ) ≤ 1) :
    1 - 8 * ((S.C.rank : ℝ) * (Vstar.X.rank : ℝ) +
        ∑ i : Fin m, ((S.A i).rank : ℝ) * (Vstar.X.rank : ℝ)) *
        Real.exp (-sparseSubgaussianConst * ε ^ 2 * k * γ ^ 2) ≤
      μ.real {ω | ∀ zstar : Fin m → ℝ, IsRegDualOptimal (S.project (P ω)) B zstar →
        regPrimalOptVal (S.project (P ω)) B -
          ((3 * ε * ‖S.C‖ * Matrix.nuclearNorm Vstar.X +
            ∑ i : Fin m, |zstar i| * (3 * ε * ‖S.A i‖ * Matrix.nuclearNorm Vstar.X) : ℝ) : EReal) ≤
          regPrimalOptVal S B ∧
        regPrimalOptVal S B ≤ regPrimalOptVal (S.project (P ω)) B} := by
  have := isProbabilityMeasure_of_isSparseSubgaussianProjector hP
  refine (thm_main_projected_sdp_optimality_sharp hP hS hV hε0 hε1).trans (measureReal_mono ?_)
  intro ω hω zstar hz
  obtain ⟨hleft, hright⟩ := hω zstar hz
  refine ⟨?_, hright⟩
  have hE_le :
      (2 * ε * ‖S.C‖ + ε ^ 2 * Matrix.nuclearNorm S.C) * Matrix.nuclearNorm Vstar.X +
        ∑ i : Fin m, |zstar i| *
          ((2 * ε * ‖S.A i‖ + ε ^ 2 * Matrix.nuclearNorm (S.A i)) *
            Matrix.nuclearNorm Vstar.X) ≤
      3 * ε * ‖S.C‖ * Matrix.nuclearNorm Vstar.X +
        ∑ i : Fin m, |zstar i| * (3 * ε * ‖S.A i‖ * Matrix.nuclearNorm Vstar.X) := by
    have hC := two_mul_frob_add_sq_nuclear_le S.C hε0 hεC
    have hA (i : Fin m) := two_mul_frob_add_sq_nuclear_le (S.A i) hε0 (hεA i)
    have hXnn : 0 ≤ Matrix.nuclearNorm Vstar.X := Matrix.nuclearNorm_nonneg _
    refine add_le_add (mul_le_mul_of_nonneg_right hC hXnn)
      (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hA i) hXnn) (abs_nonneg _))
  have hsub_le :
      regPrimalOptVal (S.project (P ω)) B -
        ((3 * ε * ‖S.C‖ * Matrix.nuclearNorm Vstar.X +
          ∑ i : Fin m, |zstar i| *
            (3 * ε * ‖S.A i‖ * Matrix.nuclearNorm Vstar.X) : ℝ) : EReal) ≤
      regPrimalOptVal (S.project (P ω)) B -
        (((2 * ε * ‖S.C‖ + ε ^ 2 * Matrix.nuclearNorm S.C) * Matrix.nuclearNorm Vstar.X +
          ∑ i : Fin m, |zstar i| *
            ((2 * ε * ‖S.A i‖ + ε ^ 2 * Matrix.nuclearNorm (S.A i)) *
              Matrix.nuclearNorm Vstar.X) : ℝ) : EReal) := by
    rw [sub_eq_add_neg, sub_eq_add_neg]
    exact add_le_add_right (EReal.neg_le_neg_iff.mpr (EReal.coe_le_coe_iff.mpr hE_le)) _
  exact hsub_le.trans hleft

open scoped Matrix.Norms.Frobenius in
/-- Sharp optimality bounds for the original SDP `(P)` when `(P)` and `(D)` are feasible and every
dual feasible vector lies strictly inside the box `(lb_i, ub_i)`. -/
theorem cor_optimality_bounds_of_original_problem_sharp
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {k n m : ℕ} {γ : ℝ}
    {P : Ω → Matrix (Fin k) (Fin n) ℝ} (hP : IsSparseSubgaussianProjector μ k n γ P)
    {S : SdpData n m} (hS : S.IsSymmetric) (hP_feas : S.primalFeasibleSet.Nonempty)
    (hD_feas : S.dualFeasibleSet.Nonempty) {B : DualBounds m}
    (hbox : ∀ y ∈ S.dualFeasibleSet, ∀ i : Fin m, B.lb i < y i ∧ y i < B.ub i)
    {Xstar : Matrix (Fin n) (Fin n) ℝ} (hX : S.IsPrimalOptimal Xstar)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    1 - 8 * ((S.C.rank : ℝ) * (Xstar.rank : ℝ) +
        ∑ i : Fin m, ((S.A i).rank : ℝ) * (Xstar.rank : ℝ)) *
        Real.exp (-sparseSubgaussianConst * ε ^ 2 * k * γ ^ 2) ≤
      μ.real {ω | ∀ zstar : Fin m → ℝ, IsRegDualOptimal (S.project (P ω)) B zstar →
        regPrimalOptVal (S.project (P ω)) B -
          (((2 * ε * ‖S.C‖ + ε ^ 2 * Matrix.nuclearNorm S.C) * Matrix.nuclearNorm Xstar +
            ∑ i : Fin m, |zstar i| *
              ((2 * ε * ‖S.A i‖ + ε ^ 2 * Matrix.nuclearNorm (S.A i)) *
                Matrix.nuclearNorm Xstar) : ℝ) : EReal) ≤
          S.primalOptVal ∧
        S.primalOptVal ≤ regPrimalOptVal (S.project (P ω)) B} := by
  obtain ⟨hpd, hdrp, _, heqv⟩ := prop_equivalence_of_primal_of_bounded_dual hS hP_feas hD_feas hbox
  let Vstar : RegPrimalVar n m := ⟨Xstar, 0, 0⟩
  have hVstar : IsRegPrimalOptimal S B Vstar := (heqv Vstar).mpr ⟨rfl, rfl, hX⟩
  have hval : S.primalOptVal = regPrimalOptVal S B := hpd.trans hdrp
  simpa only [hval, Vstar] using thm_main_projected_sdp_optimality_sharp hP hS hVstar hε0 hε1

open scoped Matrix.Norms.Frobenius in
/-- Rank-scaled Frobenius optimality bounds for the original SDP `(P)` under bounded dual variables,
when `ε * √(C.rank) ≤ 1` and `∀ i, ε * √((A_i).rank) ≤ 1`. -/
theorem cor_optimality_bounds_of_original_problem
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {k n m : ℕ} {γ : ℝ}
    {P : Ω → Matrix (Fin k) (Fin n) ℝ} (hP : IsSparseSubgaussianProjector μ k n γ P)
    {S : SdpData n m} (hS : S.IsSymmetric) (hP_feas : S.primalFeasibleSet.Nonempty)
    (hD_feas : S.dualFeasibleSet.Nonempty) {B : DualBounds m}
    (hbox : ∀ y ∈ S.dualFeasibleSet, ∀ i : Fin m, B.lb i < y i ∧ y i < B.ub i)
    {Xstar : Matrix (Fin n) (Fin n) ℝ} (hX : S.IsPrimalOptimal Xstar)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hεC : ε * √(S.C.rank : ℝ) ≤ 1)
    (hεA : ∀ i : Fin m, ε * √((S.A i).rank : ℝ) ≤ 1) :
    1 - 8 * ((S.C.rank : ℝ) * (Xstar.rank : ℝ) +
        ∑ i : Fin m, ((S.A i).rank : ℝ) * (Xstar.rank : ℝ)) *
        Real.exp (-sparseSubgaussianConst * ε ^ 2 * k * γ ^ 2) ≤
      μ.real {ω | ∀ zstar : Fin m → ℝ, IsRegDualOptimal (S.project (P ω)) B zstar →
        regPrimalOptVal (S.project (P ω)) B -
          ((3 * ε * ‖S.C‖ * Matrix.nuclearNorm Xstar +
            ∑ i : Fin m, |zstar i| * (3 * ε * ‖S.A i‖ * Matrix.nuclearNorm Xstar) : ℝ) : EReal) ≤
          S.primalOptVal ∧
        S.primalOptVal ≤ regPrimalOptVal (S.project (P ω)) B} := by
  obtain ⟨hpd, hdrp, _, heqv⟩ := prop_equivalence_of_primal_of_bounded_dual hS hP_feas hD_feas hbox
  let Vstar : RegPrimalVar n m := ⟨Xstar, 0, 0⟩
  have hVstar : IsRegPrimalOptimal S B Vstar := (heqv Vstar).mpr ⟨rfl, rfl, hX⟩
  have hval : S.primalOptVal = regPrimalOptVal S B := hpd.trans hdrp
  simpa only [hval, Vstar] using thm_main_projected_sdp_optimality hP hS hVstar hε0 hε1 hεC hεA

/-- Linear target-dimension threshold: for `0 < δ ≤ R`, `0 < ε`, and `0 < γ`, choosing
`k ≥ log (R / δ) / (sparseSubgaussianConst * ε^2 * γ^2)` makes the threshold nonnegative and
guarantees `1 - δ ≤ 1 - R * exp (-sparseSubgaussianConst * ε^2 * k * γ^2)`. -/
theorem target_dim_lower_bound {k : ℕ} {R δ ε γ : ℝ} (hR : 0 < R) (hδ : 0 < δ) (hδR : δ ≤ R)
    (hε : 0 < ε) (hγ : 0 < γ)
    (hk : Real.log (R / δ) / (sparseSubgaussianConst * ε ^ 2 * γ ^ 2) ≤ (k : ℝ)) :
    0 ≤ Real.log (R / δ) / (sparseSubgaussianConst * ε ^ 2 * γ ^ 2) ∧
      1 - δ ≤ 1 - R * Real.exp (-sparseSubgaussianConst * ε ^ 2 * k * γ ^ 2) := by
  have hc : 0 < sparseSubgaussianConst * ε ^ 2 * γ ^ 2 :=
    mul_pos (mul_pos sparseSubgaussianConst_pos (sq_pos_of_pos hε)) (sq_pos_of_pos hγ)
  refine ⟨div_nonneg (Real.log_nonneg ((one_le_div hδ).mpr hδR)) hc.le, ?_⟩
  have hmul : Real.log (R / δ) ≤ (k : ℝ) * (sparseSubgaussianConst * ε ^ 2 * γ ^ 2) :=
    (div_le_iff₀ hc).mp hk
  have hexp :
      Real.exp (-sparseSubgaussianConst * ε ^ 2 * k * γ ^ 2) ≤ Real.exp (-Real.log (R / δ)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hlog : Real.exp (-Real.log (R / δ)) = δ / R := by
    rw [Real.exp_neg, Real.exp_log (div_pos hR hδ), inv_div]
  rw [hlog] at hexp
  have hR_mul : R * Real.exp (-sparseSubgaussianConst * ε ^ 2 * k * γ ^ 2) ≤ R * (δ / R) :=
    mul_le_mul_of_nonneg_left hexp hR.le
  rw [mul_div_cancel₀ _ hR.ne'] at hR_mul
  linarith

end OptimalityBounds

/-! ### 5. Non-Degenerate Intended-Domain Witnesses -/

section Witnesses

private lemma posSemidef_diagonal_of_nonneg {m : Type*} [Finite m] [DecidableEq m]
    {d : m → ℝ} (hd : ∀ i, 0 ≤ d i) : (Matrix.diagonal d).PosSemidef := by
  have := Fintype.ofFinite m
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_diagonal_of_self_adjoint d (funext fun i ↦ by simp)) fun x ↦ ?_
  simp only [star_trivial, Matrix.mulVec_diagonal, dotProduct]
  exact Finset.sum_nonneg fun i _ ↦ by
    rw [mul_comm (d i) (x i), ← mul_assoc]
    exact mul_nonneg (mul_self_nonneg (x i)) (hd i)

/-- Concrete `3 × 3` symmetric SDP with two equality constraints whose dual feasible set is a
nonempty bounded polygon strictly inside `(-6, 6)^2`. -/
def witnessCompactDualSdp : SdpData 3 2 where
  C := Matrix.diagonal ![2, 3, 2]
  A := ![Matrix.diagonal ![1, -1, 0], Matrix.diagonal ![0, 1, -1]]
  b := ![1, 1]

/-- Strict open-box dual bounds `(-6, 6)^2` for `witnessCompactDualSdp`. -/
def witnessCompactDualBounds : DualBounds 2 where
  lb _ := -6
  ub _ := 6

/-- Primal optimal matrix `diag(2, 1, 0)` for `witnessCompactDualSdp`. -/
def witnessCompactDualX : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![2, 1, 0]

/-- Dual optimal vector `(2, 5)` for `witnessCompactDualSdp`. -/
def witnessCompactDualY : Fin 2 → ℝ := ![2, 5]

/-- Symmetry of `witnessCompactDualSdp`. -/
theorem witnessCompactDualSdp_isSymmetric : witnessCompactDualSdp.IsSymmetric := by
  refine ⟨Matrix.isSymm_diagonal _, fun i ↦ ?_⟩
  fin_cases i <;> exact Matrix.isSymm_diagonal _

/-- Primal optimality of `witnessCompactDualX` and dual optimality of `witnessCompactDualY` for
`witnessCompactDualSdp`, with optimal objective value `7`. -/
theorem witnessCompactDualSdp_optimal_pair :
    witnessCompactDualSdp.IsPrimalOptimal witnessCompactDualX ∧
      witnessCompactDualSdp.IsDualOptimal witnessCompactDualY := by
  have hX_feas : witnessCompactDualX ∈ witnessCompactDualSdp.primalFeasibleSet := by
    refine ⟨posSemidef_diagonal_of_nonneg (fun i ↦ by fin_cases i <;> norm_num), fun i ↦ ?_⟩
    fin_cases i <;>
      simp [witnessCompactDualSdp, witnessCompactDualX, frobeniusInner_eq_sum, Fin.sum_univ_three]
    norm_num
  have hY_feas : witnessCompactDualY ∈ witnessCompactDualSdp.dualFeasibleSet := by
    rw [SdpData.mem_dualFeasibleSet_iff]
    have heq : witnessCompactDualSdp.C -
          ∑ i : Fin 2, witnessCompactDualY i • witnessCompactDualSdp.A i =
        Matrix.diagonal ![0, 0, 7] := by
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [witnessCompactDualSdp, witnessCompactDualY, Fin.sum_univ_two, Matrix.diagonal] <;>
        norm_num
    rw [heq]
    exact posSemidef_diagonal_of_nonneg (fun i ↦ by fin_cases i <;> norm_num)
  have hvalX : witnessCompactDualSdp.primalObj witnessCompactDualX = 7 := by
    simp [SdpData.primalObj_def, witnessCompactDualSdp, witnessCompactDualX,
      frobeniusInner_eq_sum, Fin.sum_univ_three]
    norm_num
  have hvalY : witnessCompactDualSdp.dualObj witnessCompactDualY = 7 := by
    simp [SdpData.dualObj_def, witnessCompactDualSdp, witnessCompactDualY, Fin.sum_univ_two]
    norm_num
  refine ⟨⟨hX_feas, fun X' hX' ↦ ?_⟩, ⟨hY_feas, fun y' hy' ↦ ?_⟩⟩
  · linarith [witnessCompactDualSdp.weak_duality_of_mem hX' hY_feas]
  · linarith [witnessCompactDualSdp.weak_duality_of_mem hX_feas hy']

/-- Every dual feasible vector of `witnessCompactDualSdp` lies strictly inside `(-6, 6)^2`. -/
theorem witnessCompactDualSdp_dual_bounded :
    ∀ y ∈ witnessCompactDualSdp.dualFeasibleSet, ∀ i : Fin 2,
      witnessCompactDualBounds.lb i < y i ∧ y i < witnessCompactDualBounds.ub i := by
  intro y hy i
  rw [SdpData.mem_dualFeasibleSet_iff] at hy
  have h0 := hy.diag_nonneg (i := 0)
  have h1 := hy.diag_nonneg (i := 1)
  have h2 := hy.diag_nonneg (i := 2)
  simp only [witnessCompactDualSdp, Matrix.sub_apply, Matrix.diagonal_apply, Fin.sum_univ_two,
    ↓reduceIte, Fin.isValue] at h0 h1 h2
  norm_num at h0 h1 h2
  fin_cases i <;> dsimp [witnessCompactDualBounds] <;> constructor <;> linarith

/-- Realization of `prop_equivalence_of_primal_of_bounded_dual` and
`exists_isRegDualOptimal_projected` on `witnessCompactDualSdp` and `witnessProj`. -/
theorem witnessCompactDualSdp_equiv_and_projected_dual :
    (witnessCompactDualSdp.primalOptVal = witnessCompactDualSdp.dualOptVal ∧
      witnessCompactDualSdp.dualOptVal =
        regPrimalOptVal witnessCompactDualSdp witnessCompactDualBounds ∧
      regPrimalOptVal witnessCompactDualSdp witnessCompactDualBounds =
        regDualOptVal witnessCompactDualSdp witnessCompactDualBounds ∧
      ∀ V : RegPrimalVar 3 2,
        IsRegPrimalOptimal witnessCompactDualSdp witnessCompactDualBounds V ↔
          V.lamUpper = 0 ∧ V.lamLower = 0 ∧ witnessCompactDualSdp.IsPrimalOptimal V.X) ∧
      ∃ zstar : Fin 2 → ℝ,
        IsRegDualOptimal (witnessCompactDualSdp.project witnessProj)
          witnessCompactDualBounds zstar := by
  have heqv := prop_equivalence_of_primal_of_bounded_dual witnessCompactDualSdp_isSymmetric
    ⟨witnessCompactDualX, witnessCompactDualSdp_optimal_pair.1.1⟩
    ⟨witnessCompactDualY, witnessCompactDualSdp_optimal_pair.2.1⟩
    witnessCompactDualSdp_dual_bounded
  let Vstar : RegPrimalVar 3 2 := ⟨witnessCompactDualX, 0, 0⟩
  have hVstar : IsRegPrimalOptimal witnessCompactDualSdp witnessCompactDualBounds Vstar :=
    (heqv.2.2.2 Vstar).mpr ⟨rfl, rfl, witnessCompactDualSdp_optimal_pair.1⟩
  exact ⟨heqv,
    exists_isRegDualOptimal_projected witnessCompactDualSdp_isSymmetric hVstar witnessProj⟩

open scoped Matrix.Norms.Frobenius in
/-- Instantiation of `cor_optimality_bounds_of_original_problem_sharp` on `witnessCompactDualSdp`
with the canonical `2 × 3` sparse sub-Gaussian random projector (`γ = 1 / 2`, `ε = 1 / 2`). -/
theorem witnessCompactDualSdp_optimality_bounds :
    1 - 8 * ((witnessCompactDualSdp.C.rank : ℝ) * (witnessCompactDualX.rank : ℝ) +
        ∑ i : Fin 2, ((witnessCompactDualSdp.A i).rank : ℝ) * (witnessCompactDualX.rank : ℝ)) *
        Real.exp (-sparseSubgaussianConst * (1 / 2 : ℝ) ^ 2 * 2 * (1 / 2 : ℝ) ^ 2) ≤
      (sparseSubgaussianMeasure 2 3 (1 / 2)).real
        {ω | ∀ zstar : Fin 2 → ℝ,
          IsRegDualOptimal (witnessCompactDualSdp.project (canonicalSparseProjector 2 3 ω))
            witnessCompactDualBounds zstar →
          regPrimalOptVal (witnessCompactDualSdp.project (canonicalSparseProjector 2 3 ω))
              witnessCompactDualBounds -
            (((2 * (1 / 2 : ℝ) * ‖witnessCompactDualSdp.C‖ +
                (1 / 2 : ℝ) ^ 2 * Matrix.nuclearNorm witnessCompactDualSdp.C) *
                Matrix.nuclearNorm witnessCompactDualX +
              ∑ i : Fin 2, |zstar i| *
                ((2 * (1 / 2 : ℝ) * ‖witnessCompactDualSdp.A i‖ +
                  (1 / 2 : ℝ) ^ 2 * Matrix.nuclearNorm (witnessCompactDualSdp.A i)) *
                  Matrix.nuclearNorm witnessCompactDualX) : ℝ) : EReal) ≤
            witnessCompactDualSdp.primalOptVal ∧
          witnessCompactDualSdp.primalOptVal ≤
            regPrimalOptVal (witnessCompactDualSdp.project (canonicalSparseProjector 2 3 ω))
              witnessCompactDualBounds} :=
  cor_optimality_bounds_of_original_problem_sharp
    (isSparseSubgaussianProjector_canonical (k := 2) (n := 3)
      (by norm_num) (by norm_num) (by norm_num))
    witnessCompactDualSdp_isSymmetric
    ⟨witnessCompactDualX, witnessCompactDualSdp_optimal_pair.1.1⟩
    ⟨witnessCompactDualY, witnessCompactDualSdp_optimal_pair.2.1⟩
    witnessCompactDualSdp_dual_bounded
    witnessCompactDualSdp_optimal_pair.1
    (by norm_num) (by norm_num)

/-- Concrete `2 × 2` SDP with identity cost and diagonal constraints `X_{00} = 1`, `X_{11} = 1`,
exhibiting bounded trace `X.trace ≤ (√2)^2`. -/
def witnessBoundedTraceSdp : SdpData 2 2 where
  C := 1
  A := ![diagUnit 2 0, diagUnit 2 1]
  b := ![1, 1]

/-- Feasibility and trace bound `(1 : Matrix (Fin 2) (Fin 2) ℝ).trace = 2 ≤ (√2)^2` for
`witnessBoundedTraceSdp`. -/
theorem witnessBoundedTraceSdp_feasible :
    (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ witnessBoundedTraceSdp.primalFeasibleSet ∧
      (1 : Matrix (Fin 2) (Fin 2) ℝ).trace ≤ (√2) ^ 2 := by
  refine ⟨⟨Matrix.PosSemidef.one, fun i ↦ ?_⟩, ?_⟩
  · fin_cases i
    · change frobeniusInner (diagUnit 2 0) 1 = 1; rw [frobeniusInner_diagUnit_left]; rfl
    · change frobeniusInner (diagUnit 2 1) 1 = 1; rw [frobeniusInner_diagUnit_left]; rfl
  · rw [Real.sq_sqrt (by norm_num), Matrix.trace_one, Fintype.card_fin]; norm_num

/-- Instantiation of `lemma_approx_feasibility_sharp` on `witnessBoundedTraceSdp` with the canonical
`2 × 2` sparse sub-Gaussian random projector (`γ = 1 / 2`, `w = √2`, `δ = 1 / 4`, `ε = 9 / 8`). -/
theorem witnessBoundedTraceSdp_approx_feasible :
    1 - 8 * ((2 + 1 : ℝ) * ∑ i : Fin 2, ((witnessBoundedTraceSdp.A i).rank : ℝ)) *
        Real.exp (-sparseSubgaussianConst * (1 / 4 : ℝ) ^ 2 * 2 * (1 / 2 : ℝ) ^ 2) ≤
      (sparseSubgaussianMeasure 2 2 (1 / 2)).real
        {ω | (witnessBoundedTraceSdp.project (canonicalSparseProjector 2 2 ω)).IsEpsFeasible
          (9 / 8 : ℝ)} := by
  refine lemma_approx_feasibility_sharp
    (isSparseSubgaussianProjector_canonical (k := 2) (n := 2)
      (by norm_num) (by norm_num) (by norm_num))
    witnessBoundedTraceSdp (w := √2) (Real.sqrt_nonneg 2)
    ⟨1, witnessBoundedTraceSdp_feasible⟩ (by norm_num) (by norm_num) fun i ↦ ?_
  have hA : Matrix.nuclearNorm (witnessBoundedTraceSdp.A i) = 1 := by
    fin_cases i <;> simp [witnessBoundedTraceSdp]
  rw [hA, Real.sq_sqrt (by norm_num)]
  norm_num

end Witnesses

end Papers.arxiv_2406_14249
