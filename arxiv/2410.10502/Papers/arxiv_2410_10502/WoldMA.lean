module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martina Cinquini, Isacco Beretta, Salvatore
   Ruggieri, Isabel Valera, "A Practical Approach to Causal Inference over Time",
   arXiv:2410.10502 (v1), https://arxiv.org/abs/2410.10502, DOI:
   https://doi.org/10.1609/aaai.v39i14.33626. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_10502.Defs
public import Papers.arxiv_2410_10502.VARPoly

import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-!
# Wold MA(∞) Representation and L² Uniqueness for Stable VAR(p)

Formalizes the infinite moving-average (Wold) expansion and
`L²`-uniqueness of solutions for stable `VAR(p)` models from `arXiv:2410.10502v1`
(`appendices/B-svar-properties.tex`, Section B.1):

1. Uniform `L²` bound `‖u_t‖₂ = √(tr Σ_u)` for any second-order vector white noise.
2. Stationary mean `VectorAR.woldMean = A(1)⁻¹ ν`, Wold series `VectorAR.woldSeries`, and finite
   truncation `VectorAR.woldTrunc`.
3. Pathwise telescoping remainder identity `VectorAR.IsSolution.eval_sub_woldTrunc`.
4. Almost-sure and `L²(P)` convergence of `woldTrunc` to `woldSeries`, existence
   (`isSolution_woldSeries`), `L²` uniqueness (`eq_woldSeries_of_isSolution`), and stationary
   expectation (`integral_woldSeries_eq_woldMean`).

## Main declarations

- `Papers.arxiv_2410_10502.IsVecWhiteNoise.exists_eLpNorm_le`
- `Papers.arxiv_2410_10502.VectorAR.woldMean`, `Papers.arxiv_2410_10502.VectorAR.woldSeries`,
  `Papers.arxiv_2410_10502.VectorAR.woldTrunc`
- `Papers.arxiv_2410_10502.VectorAR.IsSolution.eval_sub_woldTrunc`
- `Papers.arxiv_2410_10502.VectorAR.IsStable.isSolution_woldSeries`,
  `Papers.arxiv_2410_10502.VectorAR.IsStable.eq_woldSeries_of_isSolution`,
  `Papers.arxiv_2410_10502.VectorAR.IsStable.integral_woldSeries_eq_woldMean`

## Source correspondence

- `appendices/B-svar-properties.tex`: Section B.1.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped BigOperators Matrix Topology ENNReal

namespace Papers.arxiv_2410_10502

private lemma toEuclideanLin_mul_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma toEuclideanLin_one_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : EuclideanSpace ℝ ι) : (1 : Matrix ι ι ℝ).toEuclideanLin x = x := by
  ext i; simp

private lemma hasSum_ite_sub {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] {f : ℕ → E} {s : E} (k : ℕ) (hf : HasSum f s) :
    HasSum (fun l : ℕ ↦ if k + 1 ≤ l + 1 then f (l + 1 - (k + 1)) else 0) s := by
  let g : ℕ → E := fun l ↦ if k ≤ l then f (l - k) else 0
  have h0 : ∑ i ∈ Finset.range k, g i = 0 := Finset.sum_eq_zero fun i hi ↦
    ite_eq_right_iff.mpr fun hik ↦ absurd hik (not_le.mpr (Finset.mem_range.mp hi))
  have hg : HasSum g s := by
    rw [← hasSum_nat_add_iff' k, h0, sub_zero]
    exact hf.congr_fun fun n ↦ by simp [g]
  refine hg.congr_fun fun l ↦ ?_
  by_cases hkl : k ≤ l
  · simp [g, hkl, Nat.succ_le_succ hkl, (show l + 1 - (k + 1) = l - k by omega)]
  · simp [g, hkl, (show ¬ k + 1 ≤ l + 1 by omega)]

/-! ### Wold MA(∞) Representation of Stable VAR(p) -/

section WoldRepresentation

variable {ι : Type*} [Fintype ι]

/-- Any second-order vector white noise has uniformly bounded `L²` norm (`‖u_t‖₂ = √(tr Σ_u)`). -/
theorem IsVecWhiteNoise.exists_eLpNorm_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {u : ℤ → Ω → EuclideanSpace ℝ ι} {covU : Matrix ι ι ℝ}
    (hu : IsVecWhiteNoise u covU P) :
    ∃ C : ℝ, ∀ t : ℤ, eLpNorm (u t) 2 P ≤ ENNReal.ofReal C := by
  classical
  rcases hu with ⟨hmem, hmean, hcov, _⟩
  refine ⟨Real.sqrt covU.trace, fun t ↦ ?_⟩
  have htr := TauCeti.integral_inner_toEuclideanLin_sub_integral_eq_trace_mul_covMatrix_map
    (hmem t) (1 : Matrix ι ι ℝ)
  simp only [hmean t, sub_zero, toEuclideanLin_one_apply, real_inner_self_eq_norm_sq,
    Matrix.one_mul, hcov t] at htr
  have hnorm : lpNorm (u t) 2 P = Real.sqrt covU.trace := by
    rw [lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top
      (hmem t).aestronglyMeasurable]
    norm_num [htr, Real.sqrt_eq_rpow]
  rw [← ofReal_lpNorm (hmem t), hnorm]

variable [DecidableEq ι]

/-- Stationary mean `μ = A(1)⁻¹ ν` of a stable `VAR(p)` process. -/
def VectorAR.woldMean {p : ℕ} (V : VectorAR ι p) : EuclideanSpace ℝ ι :=
  V.lagOne⁻¹.toEuclideanLin V.intercept

lemma VectorAR.woldMean_def {p : ℕ} (V : VectorAR ι p) :
    V.woldMean = V.lagOne⁻¹.toEuclideanLin V.intercept := rfl

/-- Wold `MA(∞)` series `μ + ∑_{l=0}^∞ Φ_l u_{t-l}` (`eq:moving_average`). -/
def VectorAR.woldSeries {p : ℕ} (V : VectorAR ι p) {Ω : Type*}
    (u : ℤ → Ω → EuclideanSpace ℝ ι) (t : ℤ) (ω : Ω) : EuclideanSpace ℝ ι :=
  V.woldMean + ∑' l : ℕ, (V.irf l).toEuclideanLin (u (t - (l : ℤ)) ω)

lemma VectorAR.woldSeries_def {p : ℕ} (V : VectorAR ι p) {Ω : Type*}
    (u : ℤ → Ω → EuclideanSpace ℝ ι) (t : ℤ) (ω : Ω) :
    V.woldSeries u t ω = V.woldMean + ∑' l : ℕ, (V.irf l).toEuclideanLin (u (t - (l : ℤ)) ω) :=
  rfl

/-- Finite `N`-term moving-average truncation `∑_{l < N} Φ_l ν + ∑_{l < N} Φ_l u_{t-l}`. -/
def VectorAR.woldTrunc {p : ℕ} (V : VectorAR ι p) {Ω : Type*}
    (u : ℤ → Ω → EuclideanSpace ℝ ι) (N : ℕ) (t : ℤ) (ω : Ω) : EuclideanSpace ℝ ι :=
  (∑ l ∈ Finset.range N, (V.irf l).toEuclideanLin V.intercept) +
    ∑ l ∈ Finset.range N, (V.irf l).toEuclideanLin (u (t - (l : ℤ)) ω)

lemma VectorAR.woldTrunc_def {p : ℕ} (V : VectorAR ι p) {Ω : Type*}
    (u : ℤ → Ω → EuclideanSpace ℝ ι) (N : ℕ) (t : ℤ) (ω : Ω) :
    V.woldTrunc u N t ω = (∑ l ∈ Finset.range N, (V.irf l).toEuclideanLin V.intercept) +
      ∑ l ∈ Finset.range N, (V.irf l).toEuclideanLin (u (t - (l : ℤ)) ω) := rfl

private lemma pathwise_sub_woldTrunc {p : ℕ} (V : VectorAR ι p) (x u : ℤ → EuclideanSpace ℝ ι)
    (hx : ∀ s : ℤ, x s =
      V.intercept + ∑ k : Fin p, (V.lag k).toEuclideanLin (x (s - ((k : ℕ) + 1 : ℤ))) + u s)
    (N : ℕ) : ∀ t : ℤ,
      x t - ((∑ l ∈ Finset.range (N + 1), (V.irf l).toEuclideanLin V.intercept) +
          ∑ l ∈ Finset.range (N + 1), (V.irf l).toEuclideanLin (u (t - (l : ℤ)))) =
        ∑ l ∈ Finset.range (N + 1), ∑ k : Fin p, if N + 1 ≤ l + (k : ℕ) + 1 then
          (V.irf l * V.lag k).toEuclideanLin (x (t - (l + (k : ℕ) + 1 : ℤ))) else 0 := by
  let T : ℕ → Fin p → ℤ → EuclideanSpace ℝ ι := fun l k s ↦
    (V.irf l * V.lag k).toEuclideanLin (x s)
  induction N with
  | zero =>
    intro t; simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, sub_zero,
      VectorAR.irf_zero, toEuclideanLin_one_apply, Matrix.one_mul, zero_add]
    have h1 : ∀ k : Fin p, 1 ≤ (k : ℕ) + 1 := fun _ ↦ Nat.succ_pos _
    simp only [h1, ↓reduceIte]; rw [hx t]; abel
  | succ N ih =>
    intro t; have hstep := ih t
    change x t - ((∑ l ∈ Finset.range (N + 1), (V.irf l).toEuclideanLin V.intercept) +
          ∑ l ∈ Finset.range (N + 1), (V.irf l).toEuclideanLin (u (t - (l : ℤ)))) =
        ∑ l ∈ Finset.range (N + 1), ∑ k : Fin p, if N + 1 ≤ l + (k : ℕ) + 1 then
          T l k (t - (l + (k : ℕ) + 1 : ℤ)) else 0 at hstep
    have hsplit (l : ℕ) (k : Fin p) :
        (if N + 1 ≤ l + (k : ℕ) + 1 then T l k (t - (l + (k : ℕ) + 1 : ℤ)) else 0) =
          (if l + (k : ℕ) + 1 = N + 1 then T l k (t - (N + 1 : ℤ)) else 0) +
          (if N + 1 + 1 ≤ l + (k : ℕ) + 1 then T l k (t - (l + (k : ℕ) + 1 : ℤ)) else 0) := by
      split_ifs <;> first | omega | (rw [add_zero]; congr 2; omega) | rw [zero_add]
    have hrem : (∑ l ∈ Finset.range (N + 1), ∑ k : Fin p,
          if l + (k : ℕ) + 1 = N + 1 then T l k (t - (N + 1 : ℤ)) else 0) =
        (V.irf (N + 1)).toEuclideanLin (x (t - (N + 1 : ℤ))) := by
      rw [Finset.sum_comm, V.irf_succ N, map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; split_ifs with hk
      · rw [Finset.sum_eq_single (N + 1 - ((k : ℕ) + 1))
          (fun l _ hl ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (by omega))
          (fun hn ↦ absurd (Finset.mem_range.mpr (by omega)) hn)]
        exact ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h
      · rw [map_zero, LinearMap.zero_apply]
        exact Finset.sum_eq_zero fun l _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
    have hexp : (V.irf (N + 1)).toEuclideanLin (x (t - (N + 1 : ℤ))) =
        (V.irf (N + 1)).toEuclideanLin V.intercept +
          (V.irf (N + 1)).toEuclideanLin (u (t - ((N + 1 : ℕ) : ℤ))) +
          ∑ k : Fin p, T (N + 1) k (t - ((N + 1 : ℕ) + (k : ℕ) + 1 : ℤ)) := by
      rw [hx (t - (N + 1 : ℤ)), map_add, map_add, map_sum]
      have hl : (∑ k : Fin p, (V.irf (N + 1)).toEuclideanLin
            ((V.lag k).toEuclideanLin (x (t - (N + 1 : ℤ) - ((k : ℕ) + 1 : ℤ))))) =
          ∑ k : Fin p, T (N + 1) k (t - ((N + 1 : ℕ) + (k : ℕ) + 1 : ℤ)) :=
        Finset.sum_congr rfl fun k _ ↦ by
          dsimp [T]; rw [← toEuclideanLin_mul_apply]; congr 2; omega
      rw [hl]; abel
    simp_rw [hsplit, Finset.sum_add_distrib] at hstep; rw [hrem, hexp] at hstep
    rw [Finset.sum_range_succ _ (N + 1), Finset.sum_range_succ _ (N + 1),
      Finset.sum_range_succ _ (N + 1)]
    have htop : (∑ k : Fin p, if N + 1 + 1 ≤ N + 1 + (k : ℕ) + 1 then
          T (N + 1) k (t - ((N + 1 : ℕ) + (k : ℕ) + 1 : ℤ)) else 0) =
        ∑ k : Fin p, T (N + 1) k (t - ((N + 1 : ℕ) + (k : ℕ) + 1 : ℤ)) :=
      Finset.sum_congr rfl fun k _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h
    rw [htop]
    have hstep' : x t - ((∑ l ∈ Finset.range (N + 1), (V.irf l).toEuclideanLin V.intercept) +
          ∑ l ∈ Finset.range (N + 1), (V.irf l).toEuclideanLin (u (t - (l : ℤ)))) -
        ((V.irf (N + 1)).toEuclideanLin V.intercept +
          (V.irf (N + 1)).toEuclideanLin (u (t - ((N + 1 : ℕ) : ℤ)))) =
        (∑ l ∈ Finset.range (N + 1), ∑ k : Fin p, if N + 1 + 1 ≤ l + (k : ℕ) + 1 then
          T l k (t - (l + (k : ℕ) + 1 : ℤ)) else 0) +
        ∑ k : Fin p, T (N + 1) k (t - ((N + 1 : ℕ) + (k : ℕ) + 1 : ℤ)) := by rw [hstep]; abel
    convert hstep' using 1; abel

/-- Finite telescoping remainder identity for any `VAR(p)` solution `X` and horizon `N ≥ 1`. -/
theorem VectorAR.IsSolution.eval_sub_woldTrunc {p : ℕ} {V : VectorAR ι p}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X u : ℤ → Ω → EuclideanSpace ℝ ι}
    (hX : V.IsSolution P X u) {N : ℕ} (hN : 1 ≤ N) (t : ℤ) :
    ∀ᵐ ω ∂P, X t ω - V.woldTrunc u N t ω =
      ∑ l ∈ Finset.range N, ∑ k : Fin p, if N ≤ l + (k : ℕ) + 1 then
        (V.irf l * V.lag k).toEuclideanLin (X (t - (l + (k : ℕ) + 1 : ℤ)) ω) else 0 := by
  obtain ⟨M, rfl⟩ : ∃ M : ℕ, N = M + 1 := ⟨N - 1, by omega⟩
  filter_upwards [ae_all_iff.mpr hX] with ω hω
  exact pathwise_sub_woldTrunc V (fun s ↦ X s ω) (fun s ↦ u s ω) hω M t

private lemma eLpNorm_clm_comp_le {Ω E F : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E →L[ℝ] F) (f : Ω → E) (hf : AEStronglyMeasurable f P) (p : ℝ≥0∞) :
    eLpNorm (fun ω ↦ T (f ω)) p P ≤ ENNReal.ofReal ‖T‖ * eLpNorm f p P := by
  calc eLpNorm (fun ω ↦ T (f ω)) p P
      ≤ eLpNorm (fun ω ↦ ‖T‖ * ‖f ω‖) p P :=
        eLpNorm_mono_real (T.continuous.comp_aestronglyMeasurable hf) fun ω ↦ T.le_opNorm (f ω)
    _ = ‖‖T‖‖ₑ * eLpNorm (fun ω ↦ ‖f ω‖) p P := by
        simpa [Pi.smul_def, smul_eq_mul] using eLpNorm_const_smul ‖T‖ (fun ω ↦ ‖f ω‖) p P
    _ = ENNReal.ofReal ‖T‖ * eLpNorm f p P := by
        rw [eLpNorm_norm _ hf, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (norm_nonneg T)]

private lemma wold_series_tsum_eLpNorm_bound {p : ℕ} {V : VectorAR ι p} (hV : V.IsStable)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {u : ℤ → Ω → EuclideanSpace ℝ ι}
    {C : ℝ} (hC : ∀ t : ℤ, eLpNorm (u t) 2 P ≤ ENNReal.ofReal C) :
    ∃ (C' ρ : ℝ), 0 ≤ C' ∧ 0 ≤ ρ ∧ ρ < 1 ∧ ∀ (t : ℤ) (l : ℕ),
      eLpNorm (fun ω ↦ (V.irf l).toEuclideanLin (u (t - (l : ℤ)) ω)) 2 P ≤
        ENNReal.ofReal (C' * ρ ^ l) := by
  obtain ⟨K, ρ, hK0, hρ0, hρ1, hbd⟩ := hV.exists_irf_toEuclideanLin_opNorm_bound
  refine ⟨K * max C 0, ρ, mul_nonneg hK0 (le_max_right C 0), hρ0, hρ1, fun t l ↦ ?_⟩
  have hmeas : AEStronglyMeasurable (u (t - (l : ℤ))) P :=
    aestronglyMeasurable_of_eLpNorm_ne_top ((hC _).trans_lt ENNReal.ofReal_lt_top).ne
  have h1 := mul_le_mul' (ENNReal.ofReal_le_ofReal (hbd l))
    ((hC (t - (l : ℤ))).trans (ENNReal.ofReal_le_ofReal (le_max_left C 0)))
  have h2 : ENNReal.ofReal (K * ρ ^ l) * ENNReal.ofReal (max C 0) =
      ENNReal.ofReal (K * max C 0 * ρ ^ l) := by
    rw [← ENNReal.ofReal_mul (mul_nonneg hK0 (pow_nonneg hρ0 l)), mul_right_comm]
  exact (eLpNorm_clm_comp_le ((V.irf l).toEuclideanLin.toContinuousLinearMap) _ hmeas 2).trans
    (h1.trans_eq h2)

/-- Almost-sure convergence of the Wold `MA(∞)` series for any `L²`-bounded input `u`. -/
theorem VectorAR.IsStable.ae_summable_woldSeries {p : ℕ} {V : VectorAR ι p} (hV : V.IsStable)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {u : ℤ → Ω → EuclideanSpace ℝ ι}
    (hbound : ∃ C : ℝ, ∀ t : ℤ, eLpNorm (u t) 2 P ≤ ENNReal.ofReal C) (t : ℤ) :
    ∀ᵐ ω ∂P, Summable fun l : ℕ ↦ (V.irf l).toEuclideanLin (u (t - (l : ℤ)) ω) := by
  obtain ⟨_, hC⟩ := hbound
  obtain ⟨M, ρ, _, hρ0, hρ1, hterm⟩ := wold_series_tsum_eLpNorm_bound hV hC
  have htsum_ne : (∑' l : ℕ, eLpNorm
      (fun ω ↦ (V.irf l).toEuclideanLin (u (t - (l : ℤ)) ω)) 2 P) ≠ ∞ := by
    refine ((tsum_le_tsum (hterm t)).trans_lt ?_).ne
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun l ↦ by positivity)
      ((summable_geometric_of_lt_one hρ0 hρ1).mul_left M)]
    exact ENNReal.ofReal_lt_top
  filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top (by norm_num) htsum_ne] with ω hω
  exact hω.of_norm

/-- Almost-sure convergence of the finite truncations `woldTrunc` to `woldSeries`. -/
theorem VectorAR.IsStable.ae_tendsto_woldTrunc {p : ℕ} {V : VectorAR ι p} (hV : V.IsStable)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {u : ℤ → Ω → EuclideanSpace ℝ ι}
    (hbound : ∃ C : ℝ, ∀ t : ℤ, eLpNorm (u t) 2 P ≤ ENNReal.ofReal C) (t : ℤ) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ V.woldTrunc u N t ω) atTop (𝓝 (V.woldSeries u t ω)) := by
  have hmean : Tendsto (fun N : ℕ ↦ ∑ l ∈ Finset.range N, (V.irf l).toEuclideanLin V.intercept)
      atTop (𝓝 V.woldMean) := by
    rw [VectorAR.woldMean_def, ← hV.tsum_irf_toEuclideanLin_apply V.intercept]
    exact (hV.summable_irf_toEuclideanLin_apply V.intercept).hasSum.tendsto_sum_nat
  filter_upwards [hV.ae_summable_woldSeries hbound t] with ω hω
  exact hmean.add hω.hasSum.tendsto_sum_nat

private lemma aestronglyMeasurable_woldStoch {p : ℕ} {V : VectorAR ι p} (hV : V.IsStable)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {u : ℤ → Ω → EuclideanSpace ℝ ι}
    (hbound : ∃ C : ℝ, ∀ t : ℤ, eLpNorm (u t) 2 P ≤ ENNReal.ofReal C) (t : ℤ) :
    AEStronglyMeasurable (fun ω ↦ ∑' l : ℕ, (V.irf l).toEuclideanLin (u (t - (l : ℤ)) ω)) P := by
  obtain ⟨_, hC⟩ := hbound
  let g : ℕ → Ω → EuclideanSpace ℝ ι := fun l ω ↦ (V.irf l).toEuclideanLin (u (t - (l : ℤ)) ω)
  have hg (l : ℕ) : AEStronglyMeasurable (g l) P :=
    (V.irf l).toEuclideanLin.toContinuousLinearMap.continuous.comp_aestronglyMeasurable
      (aestronglyMeasurable_of_eLpNorm_ne_top
        ((hC (t - (l : ℤ))).trans_lt ENNReal.ofReal_lt_top).ne)
  refine aestronglyMeasurable_of_tendsto_ae (f := fun N ω ↦ ∑ l ∈ Finset.range N, g l ω) atTop
    (fun N ↦ Finset.aestronglyMeasurable_fun_sum _ fun l _ ↦ hg l) ?_
  filter_upwards [hV.ae_summable_woldSeries ⟨_, hC⟩ t] with ω hω
  exact hω.hasSum.tendsto_sum_nat

private lemma eLpNorm_woldStoch_sub_trunc_le {p : ℕ} {V : VectorAR ι p} (hV : V.IsStable)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {u : ℤ → Ω → EuclideanSpace ℝ ι}
    {C : ℝ} (hC : ∀ t : ℤ, eLpNorm (u t) 2 P ≤ ENNReal.ofReal C) :
    ∃ (M ρ : ℝ), 0 ≤ M ∧ 0 ≤ ρ ∧ ρ < 1 ∧ ∀ (t : ℤ) (N : ℕ), eLpNorm (fun ω ↦
      (∑' l : ℕ, (V.irf l).toEuclideanLin (u (t - (l : ℤ)) ω)) -
        ∑ l ∈ Finset.range N, (V.irf l).toEuclideanLin (u (t - (l : ℤ)) ω)) 2 P ≤
      ENNReal.ofReal (M * ρ ^ N) := by
  obtain ⟨K, ρ, hK0, hρ0, hρ1, hterm⟩ := wold_series_tsum_eLpNorm_bound hV hC
  refine ⟨K * (1 - ρ)⁻¹, ρ, mul_nonneg hK0 (inv_pos.mpr (sub_pos.mpr hρ1)).le, hρ0, hρ1,
    fun t N ↦ ?_⟩
  let f : ℕ → Ω → EuclideanSpace ℝ ι := fun l ω ↦ (V.irf l).toEuclideanLin (u (t - (l : ℤ)) ω)
  let tail : ℕ → Ω → EuclideanSpace ℝ ι := fun m ω ↦
    (∑ l ∈ Finset.range (N + m), f l ω) - ∑ l ∈ Finset.range N, f l ω
  have hmeas_f (l : ℕ) : AEStronglyMeasurable (f l) P :=
    aestronglyMeasurable_of_eLpNorm_ne_top ((hterm t l).trans_lt ENNReal.ofReal_lt_top).ne
  have hbd_tail (m : ℕ) : eLpNorm (tail m) 2 P ≤ ENNReal.ofReal (K * (1 - ρ)⁻¹ * ρ ^ N) := by
    have hsub : tail m = ∑ l ∈ Finset.Ico N (N + m), f l := by
      ext ω; simp only [tail, Finset.sum_apply]
      rw [← Finset.sum_range_add_sum_Ico (fun l ↦ f l ω) (Nat.le_add_right N m),
        add_sub_cancel_left]
    rw [hsub]
    calc eLpNorm (∑ l ∈ Finset.Ico N (N + m), f l) 2 P
        ≤ ∑ l ∈ Finset.Ico N (N + m), eLpNorm (f l) 2 P := eLpNorm_sum_le one_le_two
      _ ≤ ∑ l ∈ Finset.Ico N (N + m), ENNReal.ofReal (K * ρ ^ l) :=
          Finset.sum_le_sum fun l _ ↦ hterm t l
      _ = ENNReal.ofReal (∑ l ∈ Finset.Ico N (N + m), K * ρ ^ l) :=
          (ENNReal.ofReal_sum_of_nonneg fun l _ ↦ by positivity).symm
      _ ≤ ENNReal.ofReal (K * (1 - ρ)⁻¹ * ρ ^ N) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hshift : (∑ l ∈ Finset.Ico N (N + m), K * ρ ^ l) =
              K * ρ ^ N * ∑ j ∈ Finset.range m, ρ ^ j := by
            rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_add]; ring
          have hgeom : (∑ j ∈ Finset.range m, ρ ^ j) ≤ (1 - ρ)⁻¹ :=
            ((summable_geometric_of_lt_one hρ0 hρ1).sum_le_tsum (Finset.range m)
              fun j _ ↦ pow_nonneg hρ0 j).trans_eq (tsum_geometric_of_lt_one hρ0 hρ1)
          calc (∑ l ∈ Finset.Ico N (N + m), K * ρ ^ l)
              = K * ρ ^ N * ∑ j ∈ Finset.range m, ρ ^ j := hshift
            _ ≤ K * ρ ^ N * (1 - ρ)⁻¹ := mul_le_mul_of_nonneg_left hgeom (by positivity)
            _ = K * (1 - ρ)⁻¹ * ρ ^ N := by ring
  have hae_lim : ∀ᵐ ω ∂P, Tendsto (fun m ↦ tail m ω) atTop
      (𝓝 ((∑' l : ℕ, f l ω) - ∑ l ∈ Finset.range N, f l ω)) := by
    filter_upwards [hV.ae_summable_woldSeries ⟨C, hC⟩ t] with ω hω
    exact (hω.hasSum.tendsto_sum_nat.comp
      ((tendsto_add_atTop_nat N).congr fun m ↦ Nat.add_comm m N)).sub_const _
  exact Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall hbd_tail)
    (fun m ↦ (Finset.aestronglyMeasurable_fun_sum _ fun l _ ↦ hmeas_f l).sub
      (Finset.aestronglyMeasurable_fun_sum _ fun l _ ↦ hmeas_f l))
    ((aestronglyMeasurable_woldStoch hV ⟨C, hC⟩ t).sub
      (Finset.aestronglyMeasurable_fun_sum _ fun l _ ↦ hmeas_f l)) hae_lim

private lemma tendsto_eLpNorm_woldTrunc_aux {p : ℕ} {V : VectorAR ι p} (hV : V.IsStable)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (hfin : P Set.univ < ∞ ∨ V.intercept = 0)
    {u : ℤ → Ω → EuclideanSpace ℝ ι}
    (hbound : ∃ C : ℝ, ∀ t : ℤ, eLpNorm (u t) 2 P ≤ ENNReal.ofReal C) (t : ℤ) :
    Tendsto (fun N : ℕ ↦ eLpNorm (V.woldSeries u t - V.woldTrunc u N t) 2 P) atTop (𝓝 0) := by
  obtain ⟨_, hC⟩ := hbound
  obtain ⟨M, ρ, _, hρ0, hρ1, hstoch⟩ := eLpNorm_woldStoch_sub_trunc_le hV hC
  let c : ℕ → EuclideanSpace ℝ ι := fun N ↦
    V.woldMean - ∑ l ∈ Finset.range N, (V.irf l).toEuclideanLin V.intercept
  have hc_tendsto : Tendsto c atTop (𝓝 0) := by
    have hmean : Tendsto (fun N : ℕ ↦ ∑ l ∈ Finset.range N, (V.irf l).toEuclideanLin V.intercept)
        atTop (𝓝 V.woldMean) := by
      rw [VectorAR.woldMean_def, ← hV.tsum_irf_toEuclideanLin_apply V.intercept]
      exact (hV.summable_irf_toEuclideanLin_apply V.intercept).hasSum.tendsto_sum_nat
    rw [← sub_self V.woldMean]; exact tendsto_const_nhds.sub hmean
  have hc_eLp : Tendsto (fun N : ℕ ↦ eLpNorm (fun _ : Ω ↦ c N) 2 P) atTop (𝓝 0) := by
    rcases hfin with huniv | hinter
    · have hbd (N : ℕ) :
          eLpNorm (fun _ : Ω ↦ c N) 2 P = ENNReal.ofReal ‖c N‖ * P Set.univ ^ (1 / 2 : ℝ) := by
        rw [eLpNorm_const' (c N) two_ne_zero ENNReal.ofNat_ne_top, ← eNorm_norm (c N),
          Real.eNorm_eq_ofReal_abs, abs_of_nonneg (norm_nonneg _)]; simp
      have hc0 : Tendsto (fun N : ℕ ↦ ENNReal.ofReal ‖c N‖) atTop (𝓝 0) := by
        rw [← ENNReal.ofReal_zero]
        exact ENNReal.tendsto_ofReal (by simpa [norm_zero] using hc_tendsto.norm)
      have h0 := ENNReal.Tendsto.mul_const (b := P Set.univ ^ (1 / 2 : ℝ)) hc0
        (Or.inr (ENNReal.rpow_lt_top_of_nonneg (by positivity) huniv.ne).ne)
      rw [zero_mul] at h0; exact h0.congr fun N ↦ (hbd N).symm
    · simp [c, VectorAR.woldMean_def, hinter]
  have hstoch_t : Tendsto (fun N : ℕ ↦ ENNReal.ofReal (M * ρ ^ N)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal <| by
      simpa [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul M
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa [add_zero] using hc_eLp.add hstoch_t) (fun _ ↦ bot_le) fun N ↦ ?_
  have heq : V.woldSeries u t - V.woldTrunc u N t = (fun _ : Ω ↦ c N) +
      fun ω ↦ (∑' l : ℕ, (V.irf l).toEuclideanLin (u (t - (l : ℤ)) ω)) -
        ∑ l ∈ Finset.range N, (V.irf l).toEuclideanLin (u (t - (l : ℤ)) ω) := by
    ext ω; simp only [Pi.sub_apply, Pi.add_apply, VectorAR.woldSeries_def,
      VectorAR.woldTrunc_def, c]
    exact add_sub_add_comm _ _ _ _
  rw [heq]; exact (eLpNorm_add_le one_le_two).trans (add_le_add le_rfl (hstoch t N))

/-- `L²(P)` convergence of the Wold truncations `woldTrunc` to `woldSeries` on any finite measure
space. -/
theorem VectorAR.IsStable.tendsto_eLpNorm_woldTrunc {p : ℕ} {V : VectorAR ι p} (hV : V.IsStable)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {u : ℤ → Ω → EuclideanSpace ℝ ι}
    (hbound : ∃ C : ℝ, ∀ t : ℤ, eLpNorm (u t) 2 P ≤ ENNReal.ofReal C) (t : ℤ) :
    Tendsto (fun N : ℕ ↦ eLpNorm (V.woldSeries u t - V.woldTrunc u N t) 2 P) atTop (𝓝 0) :=
  tendsto_eLpNorm_woldTrunc_aux hV (Or.inl (measure_lt_top P Set.univ)) hbound t

/-- Square-integrability (`MemLp ... 2 P`) of the Wold `MA(∞)` process. -/
theorem VectorAR.IsStable.memLp_woldSeries {p : ℕ} {V : VectorAR ι p} (hV : V.IsStable)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {u : ℤ → Ω → EuclideanSpace ℝ ι}
    (hbound : ∃ C : ℝ, ∀ t : ℤ, eLpNorm (u t) 2 P ≤ ENNReal.ofReal C) (t : ℤ) :
    MemLp (V.woldSeries u t) 2 P := by
  obtain ⟨_, hC⟩ := hbound; obtain ⟨M, _, _, _, _, hstoch⟩ := eLpNorm_woldStoch_sub_trunc_le hV hC
  have h0 := hstoch t 0
  simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, mul_one] at h0
  exact (memLp_const V.woldMean).add (h0.trans_lt ENNReal.ofReal_lt_top)

/-- Uniform `L²(P)` norm bound across all `t : ℤ` for the Wold `MA(∞)` process. -/
theorem VectorAR.IsStable.exists_eLpNorm_woldSeries_le {p : ℕ} {V : VectorAR ι p}
    (hV : V.IsStable) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {u : ℤ → Ω → EuclideanSpace ℝ ι}
    (hbound : ∃ C : ℝ, ∀ t : ℤ, eLpNorm (u t) 2 P ≤ ENNReal.ofReal C) :
    ∃ M : ℝ, ∀ t : ℤ, eLpNorm (V.woldSeries u t) 2 P ≤ ENNReal.ofReal M := by
  obtain ⟨_, hC⟩ := hbound
  obtain ⟨M, _, hM0, _, _, hstoch⟩ := eLpNorm_woldStoch_sub_trunc_le hV hC
  have hmean : MemLp (fun _ : Ω ↦ V.woldMean) 2 P := memLp_const V.woldMean
  refine ⟨(eLpNorm (fun _ : Ω ↦ V.woldMean) 2 P).toReal + M, fun t ↦ ?_⟩
  have h0 := hstoch t 0
  simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, mul_one] at h0
  have hser : V.woldSeries u t = (fun _ : Ω ↦ V.woldMean) +
      fun ω ↦ ∑' l : ℕ, (V.irf l).toEuclideanLin (u (t - (l : ℤ)) ω) := rfl
  rw [hser, ENNReal.ofReal_add ENNReal.toReal_nonneg hM0,
    ENNReal.ofReal_toReal hmean.eLpNorm_ne_top]
  exact (eLpNorm_add_le one_le_two).trans (add_le_add le_rfl h0)

/-- Existence: the Wold `MA(∞)` process solves `V.IsSolution P (V.woldSeries u) u`. -/
theorem VectorAR.IsStable.isSolution_woldSeries {p : ℕ} {V : VectorAR ι p} (hV : V.IsStable)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {u : ℤ → Ω → EuclideanSpace ℝ ι}
    (hbound : ∃ C : ℝ, ∀ t : ℤ, eLpNorm (u t) 2 P ≤ ENNReal.ofReal C) :
    V.IsSolution P (V.woldSeries u) u := by
  intro t
  have hae_k : ∀ᵐ ω ∂P, ∀ k : Fin p, Summable fun l : ℕ ↦
      (V.irf l).toEuclideanLin (u (t - ((k : ℕ) + 1 : ℤ) - (l : ℤ)) ω) :=
    ae_all_iff.mpr fun k ↦ hV.ae_summable_woldSeries hbound (t - ((k : ℕ) + 1 : ℤ))
  have hmean_eq :
      V.woldMean = V.intercept + ∑ k : Fin p, (V.lag k).toEuclideanLin V.woldMean := by
    have hinv : V.lagOne * V.lagOne⁻¹ = 1 := Matrix.mul_nonsing_inv V.lagOne hV.isUnit_det_lagOne
    have hsplit : V.lagOne⁻¹ = 1 + V.lagSum * V.lagOne⁻¹ := by
      rw [VectorAR.lagOne_def, Matrix.sub_mul, Matrix.one_mul] at hinv; exact eq_add_of_sub_eq hinv
    calc V.woldMean = (1 + V.lagSum * V.lagOne⁻¹).toEuclideanLin V.intercept := by
          rw [VectorAR.woldMean_def]; nth_rw 1 [hsplit]
      _ = V.intercept + (V.lagSum * V.lagOne⁻¹).toEuclideanLin V.intercept := by simp [map_add]
      _ = V.intercept + ∑ k : Fin p, (V.lag k).toEuclideanLin V.woldMean := by
          rw [VectorAR.lagSum_def, Matrix.sum_mul, map_sum, LinearMap.sum_apply]; congr 1
          exact Finset.sum_congr rfl fun k _ ↦ by rw [toEuclideanLin_mul_apply]; rfl
  filter_upwards [hV.ae_summable_woldSeries hbound t, hae_k] with ω hω hωk
  have hshift (k : Fin p) : HasSum (fun l : ℕ ↦ if (k : ℕ) + 1 ≤ l + 1 then
      (V.lag k * V.irf (l + 1 - ((k : ℕ) + 1))).toEuclideanLin (u (t - ((l + 1 : ℕ) : ℤ)) ω)
      else 0) ((V.lag k).toEuclideanLin
        (∑' m : ℕ, (V.irf m).toEuclideanLin (u (t - ((k : ℕ) + 1 : ℤ) - (m : ℤ)) ω))) := by
    refine (hasSum_ite_sub (k : ℕ) ((hωk k).hasSum.map (V.lag k).toEuclideanLin.toAddMonoidHom
      (V.lag k).toEuclideanLin.continuous_of_finiteDimensional)).congr_fun fun l ↦ ?_
    split_ifs with hkl
    · rw [show l + 1 - ((k : ℕ) + 1) = l - (k : ℕ) by omega,
        show t - ((l + 1 : ℕ) : ℤ) = t - ((k : ℕ) + 1 : ℤ) - ((l - (k : ℕ) : ℕ) : ℤ) by omega,
        toEuclideanLin_mul_apply]; rfl
    · rfl
  have hsum_succ : (∑' l : ℕ, (V.irf (l + 1)).toEuclideanLin (u (t - ((l + 1 : ℕ) : ℤ)) ω)) =
      ∑ k : Fin p, (V.lag k).toEuclideanLin
        (∑' m : ℕ, (V.irf m).toEuclideanLin (u (t - ((k : ℕ) + 1 : ℤ) - (m : ℤ)) ω)) := by
    have heq : (fun l : ℕ ↦ (V.irf (l + 1)).toEuclideanLin (u (t - ((l + 1 : ℕ) : ℤ)) ω)) =
        fun l : ℕ ↦ ∑ k : Fin p, if (k : ℕ) + 1 ≤ l + 1 then
          (V.lag k * V.irf (l + 1 - ((k : ℕ) + 1))).toEuclideanLin (u (t - ((l + 1 : ℕ) : ℤ)) ω)
        else 0 := funext fun l ↦ by
      rw [V.irf_eq_sum_left (Nat.succ_pos l), map_sum, LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp
    rw [heq]; exact (hasSum_sum fun k _ ↦ hshift k).tsum_eq
  rw [VectorAR.woldSeries_def, hω.tsum_eq_zero_add, Nat.cast_zero, sub_zero, VectorAR.irf_zero,
    toEuclideanLin_one_apply]
  simp only [Nat.cast_add, Nat.cast_one] at hsum_succ ⊢
  rw [hsum_succ]; nth_rw 1 [hmean_eq]
  simp only [VectorAR.woldSeries_def, map_add, Finset.sum_add_distrib]; abel

/-- Uniqueness of `L²`-bounded solutions of a stable `VAR(p)`: any `L²`-bounded solution
`X` driven by an `L²`-bounded process `u` agrees almost surely with `V.woldSeries u`. -/
theorem VectorAR.IsStable.eq_woldSeries_of_isSolution {p : ℕ} {V : VectorAR ι p} (hV : V.IsStable)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X u : ℤ → Ω → EuclideanSpace ℝ ι}
    (hX : V.IsSolution P X u)
    (hX_bound : ∃ C : ℝ, ∀ t : ℤ, eLpNorm (X t) 2 P ≤ ENNReal.ofReal C)
    (hu_bound : ∃ C : ℝ, ∀ t : ℤ, eLpNorm (u t) 2 P ≤ ENNReal.ofReal C) (t : ℤ) :
    X t =ᵐ[P] V.woldSeries u t := by
  obtain ⟨CX, hCX⟩ := hX_bound
  obtain ⟨Cu, hCu⟩ := hu_bound
  have hfin_or_zero : P Set.univ < ∞ ∨ V.intercept = 0 := by
    by_cases hfin : P Set.univ < ∞
    · exact Or.inl hfin
    · right
      have hmemX (s : ℤ) : MemLp (X s) 2 P := (hCX s).trans_lt ENNReal.ofReal_lt_top
      have hmem_lags : MemLp (fun ω ↦ ∑ k : Fin p,
          (V.lag k).toEuclideanLin (X (t - ((k : ℕ) + 1 : ℤ)) ω)) 2 P :=
        memLp_finsetSum Finset.univ fun k _ ↦
          (V.lag k).toEuclideanLin.toContinuousLinearMap.comp_memLp' (hmemX _)
      have hae : (fun _ : Ω ↦ V.intercept) =ᵐ[P] fun ω ↦
          X t ω - ∑ k : Fin p, (V.lag k).toEuclideanLin (X (t - ((k : ℕ) + 1 : ℤ)) ω) - u t ω := by
        filter_upwards [hX t] with ω hω; rw [hω]; abel
      have hmc := (((hmemX t).sub hmem_lags).sub ((hCu t).trans_lt ENNReal.ofReal_lt_top)).ae_eq
        hae.symm
      rw [memLp_const_iff (by norm_num) ENNReal.ofNat_ne_top] at hmc
      exact hmc.resolve_right hfin
  have htrunc_wold := tendsto_eLpNorm_woldTrunc_aux hV hfin_or_zero ⟨Cu, hCu⟩ t
  obtain ⟨K, ρ, hK0, hρ0, hρ1, hbd⟩ := hV.exists_irf_toEuclideanLin_opNorm_bound
  let CX₀ : ℝ := max CX 0
  have hCX₀ : 0 ≤ CX₀ := le_max_right _ _
  let L_lag : ℝ := ∑ k : Fin p, ‖(V.lag k).toEuclideanLin.toContinuousLinearMap‖
  have hL_lag : 0 ≤ L_lag := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hX_rem_bd (N : ℕ) (hN : 1 ≤ N) : eLpNorm (X t - V.woldTrunc u N t) 2 P ≤
      ENNReal.ofReal ((p : ℝ) * K * L_lag * CX₀ * ρ ^ (N - p)) := by
    let term : ℕ → Fin p → Ω → EuclideanSpace ℝ ι := fun l k ω ↦ if N ≤ l + (k : ℕ) + 1 then
      (V.irf l * V.lag k).toEuclideanLin (X (t - (l + (k : ℕ) + 1 : ℤ)) ω) else 0
    have hrem_ae : X t - V.woldTrunc u N t =ᵐ[P] ∑ l ∈ Finset.range N, ∑ k : Fin p, term l k := by
      filter_upwards [hX.eval_sub_woldTrunc hN t] with ω hω; simpa [term] using hω
    have hterm_le (l : ℕ) (k : Fin p) : eLpNorm (term l k) 2 P ≤
        ENNReal.ofReal (if N ≤ l + p then
          K * ρ ^ (N - p) * ‖(V.lag k).toEuclideanLin.toContinuousLinearMap‖ * CX₀ else 0) := by
      by_cases hcond : N ≤ l + (k : ℕ) + 1
      · have hcondp : N ≤ l + p := by omega
        have hnp : N - p ≤ l := by omega
        simp only [term, hcond, ↓reduceIte, hcondp]
        have hmeas : AEStronglyMeasurable (X (t - (l + (k : ℕ) + 1 : ℤ))) P :=
          aestronglyMeasurable_of_eLpNorm_ne_top ((hCX _).trans_lt ENNReal.ofReal_lt_top).ne
        have hcomp : (fun ω ↦ (V.irf l * V.lag k).toEuclideanLin
              (X (t - (l + (k : ℕ) + 1 : ℤ)) ω)) = fun ω ↦
            ((V.irf l).toEuclideanLin.toContinuousLinearMap.comp
              (V.lag k).toEuclideanLin.toContinuousLinearMap)
              (X (t - (l + (k : ℕ) + 1 : ℤ)) ω) :=
          funext fun ω ↦ toEuclideanLin_mul_apply _ _ _
        rw [hcomp]
        have hop := ContinuousLinearMap.opNorm_comp_le
          (V.irf l).toEuclideanLin.toContinuousLinearMap
          (V.lag k).toEuclideanLin.toContinuousLinearMap
        have hXle := (hCX (t - (l + (k : ℕ) + 1 : ℤ))).trans
          (ENNReal.ofReal_le_ofReal (le_max_left CX 0))
        have h1 := (eLpNorm_clm_comp_le _ _ hmeas 2).trans
          (mul_le_mul' (ENNReal.ofReal_le_ofReal (hop.trans
            (mul_le_mul_of_nonneg_right (hbd l) (norm_nonneg _)))) hXle)
        refine h1.trans ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hpow : ρ ^ l ≤ ρ ^ (N - p) := pow_le_pow_of_le_one hρ0 hρ1.le hnp
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hK0) (norm_nonneg _)) hCX₀
      · simp [term, hcond]
    rw [eLpNorm_congr_ae hrem_ae]
    calc eLpNorm (∑ l ∈ Finset.range N, ∑ k : Fin p, term l k) 2 P
        ≤ ∑ l ∈ Finset.range N, ∑ k : Fin p, eLpNorm (term l k) 2 P :=
          (eLpNorm_sum_le one_le_two).trans (Finset.sum_le_sum fun _ _ ↦ eLpNorm_sum_le one_le_two)
      _ ≤ ∑ l ∈ Finset.range N, ∑ k : Fin p, ENNReal.ofReal (if N ≤ l + p then
            K * ρ ^ (N - p) * ‖(V.lag k).toEuclideanLin.toContinuousLinearMap‖ * CX₀ else 0) :=
          Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun k _ ↦ hterm_le l k
      _ = ENNReal.ofReal (∑ l ∈ Finset.range N, ∑ k : Fin p, if N ≤ l + p then
            K * ρ ^ (N - p) * ‖(V.lag k).toEuclideanLin.toContinuousLinearMap‖ * CX₀ else 0) := by
          rw [Finset.sum_congr rfl fun l _ ↦
            (ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by split_ifs <;> positivity).symm,
            ← ENNReal.ofReal_sum_of_nonneg fun l _ ↦
              Finset.sum_nonneg fun k _ ↦ by split_ifs <;> positivity]
      _ ≤ ENNReal.ofReal ((p : ℝ) * K * L_lag * CX₀ * ρ ^ (N - p)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hsub : {l ∈ Finset.range N | N ≤ l + p} ⊆ Finset.Ico (N - p) N := fun l hl ↦ by
            rw [Finset.mem_filter, Finset.mem_range] at hl; rw [Finset.mem_Ico]; omega
          have hcard : ({l ∈ Finset.range N | N ≤ l + p}).card ≤ p :=
            (Finset.card_le_card hsub).trans (by simp; omega)
          calc (∑ l ∈ Finset.range N, ∑ k : Fin p, if N ≤ l + p then
                  K * ρ ^ (N - p) * ‖(V.lag k).toEuclideanLin.toContinuousLinearMap‖ * CX₀ else 0)
              = ∑ _l ∈ {l ∈ Finset.range N | N ≤ l + p}, (K * ρ ^ (N - p) * L_lag * CX₀) := by
                  rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun l _ ↦ ?_
                  split_ifs <;> simp [L_lag, Finset.mul_sum, Finset.sum_mul]
            _ ≤ (p : ℝ) * (K * ρ ^ (N - p) * L_lag * CX₀) := by
                  rw [Finset.sum_const, nsmul_eq_mul]; gcongr
            _ = (p : ℝ) * K * L_lag * CX₀ * ρ ^ (N - p) := by ring
  have htrunc_X : Tendsto (fun N : ℕ ↦ eLpNorm (X t - V.woldTrunc u N t) 2 P) atTop (𝓝 0) := by
    have hpow : Tendsto (fun N : ℕ ↦ ρ ^ (N - p)) atTop (𝓝 0) :=
      Metric.tendsto_atTop.mpr fun ε hε ↦ by
        obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp
          (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1) ε hε
        exact ⟨N₀ + p, fun n hn ↦ hN₀ (n - p) (by omega)⟩
    have hlim : Tendsto (fun N : ℕ ↦ ENNReal.ofReal ((p : ℝ) * K * L_lag * CX₀ * ρ ^ (N - p)))
        atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal <| by
        simpa [mul_zero] using hpow.const_mul ((p : ℝ) * K * L_lag * CX₀)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ ↦ bot_le) ((eventually_ge_atTop 1).mono hX_rem_bd)
  have hconst_le (N : ℕ) : eLpNorm (X t - V.woldSeries u t) 2 P ≤
      eLpNorm (X t - V.woldTrunc u N t) 2 P +
        eLpNorm (V.woldSeries u t - V.woldTrunc u N t) 2 P := by
    rw [show X t - V.woldSeries u t =
        (X t - V.woldTrunc u N t) + (V.woldTrunc u N t - V.woldSeries u t) by ext ω; simp]
    refine (eLpNorm_add_le one_le_two).trans_eq ?_
    rw [← eLpNorm_neg (V.woldTrunc u N t - V.woldSeries u t), neg_sub]
  have hzero : eLpNorm (X t - V.woldSeries u t) 2 P = 0 := le_antisymm
    (ge_of_tendsto (by simpa [add_zero] using htrunc_X.add htrunc_wold)
      (Eventually.of_forall hconst_le)) bot_le
  filter_upwards [(eLpNorm_eq_zero_iff two_ne_zero).mp hzero] with ω hω
  exact sub_eq_zero.mp hω

/-- Stationary expectation of the Wold `MA(∞)` series under centered white noise equals
`V.woldMean = A(1)⁻¹ ν`. -/
theorem VectorAR.IsStable.integral_woldSeries_eq_woldMean {p : ℕ} {V : VectorAR ι p}
    (hV : V.IsStable) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {u : ℤ → Ω → EuclideanSpace ℝ ι} {covU : Matrix ι ι ℝ} (hu : IsVecWhiteNoise u covU P)
    (t : ℤ) : ∫ ω, V.woldSeries u t ω ∂P = V.woldMean := by
  have hbd := hu.exists_eLpNorm_le
  have hL2 := hV.memLp_woldSeries hbd t
  have hL1 : Integrable (V.woldSeries u t) P := hL2.integrable one_le_two
  have hint_trunc (N : ℕ) :
      ∫ ω, V.woldTrunc u N t ω ∂P = ∑ l ∈ Finset.range N, (V.irf l).toEuclideanLin V.intercept := by
    have hmem_u (l : ℕ) : Integrable (fun ω ↦ (V.irf l).toEuclideanLin (u (t - (l : ℤ)) ω)) P :=
      ((V.irf l).toEuclideanLin.toContinuousLinearMap.comp_memLp'
        (hu.1 (t - (l : ℤ)))).integrable one_le_two
    have hint_sum : Integrable (fun ω ↦ ∑ l ∈ Finset.range N,
        (V.irf l).toEuclideanLin (u (t - (l : ℤ)) ω)) P := integrable_finsetSum _ fun l _ ↦ hmem_u l
    simp only [VectorAR.woldTrunc_def]
    rw [integral_add (integrable_const _) hint_sum, integral_const, probReal_univ, one_smul,
      integral_finsetSum _ fun l _ ↦ hmem_u l]
    have h0 (l : ℕ) : ∫ ω, (V.irf l).toEuclideanLin (u (t - (l : ℤ)) ω) ∂P = 0 := by
      change ∫ ω, (V.irf l).toEuclideanLin.toContinuousLinearMap (u (t - (l : ℤ)) ω) ∂P = 0
      rw [(V.irf l).toEuclideanLin.toContinuousLinearMap.integral_comp_comm
        ((hu.1 (t - (l : ℤ))).integrable one_le_two), hu.2.1 (t - (l : ℤ)), map_zero]
    simp [h0]
  have hmean_lim : Tendsto (fun N : ℕ ↦ ∑ l ∈ Finset.range N,
      (V.irf l).toEuclideanLin V.intercept) atTop (𝓝 V.woldMean) := by
    rw [VectorAR.woldMean_def, ← hV.tsum_irf_toEuclideanLin_apply V.intercept]
    exact (hV.summable_irf_toEuclideanLin_apply V.intercept).hasSum.tendsto_sum_nat
  have hint_lim : Tendsto (fun N : ℕ ↦ ∫ ω, V.woldTrunc u N t ω ∂P) atTop
      (𝓝 (∫ ω, V.woldSeries u t ω ∂P)) := by
    have hdiff_lim : Tendsto (fun N : ℕ ↦ eLpNorm (V.woldSeries u t - V.woldTrunc u N t) 1 P)
        atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (hV.tendsto_eLpNorm_woldTrunc hbd t) (fun _ ↦ bot_le) fun N ↦ ?_
      simpa using eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) (by norm_num)
        (hL2.aestronglyMeasurable.sub (by
          refine aestronglyMeasurable_const.add (Finset.aestronglyMeasurable_fun_sum _ fun l _ ↦ ?_)
          exact (V.irf l).toEuclideanLin.toContinuousLinearMap.continuous.comp_aestronglyMeasurable
            (hu.1 _).aestronglyMeasurable))
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by
        simpa [ENNReal.toReal_zero] using
          ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hdiff_lim))
      (fun _ ↦ norm_nonneg _) fun N ↦ ?_
    have htN : Integrable (V.woldTrunc u N t) P := by
      refine (integrable_const _).add (integrable_finsetSum _ fun l _ ↦ ?_)
      exact ((V.irf l).toEuclideanLin.toContinuousLinearMap.comp_memLp'
        (hu.1 (t - (l : ℤ)))).integrable one_le_two
    rw [norm_sub_rev, ← integral_sub hL1 htN]
    refine (norm_integral_le_integral_norm _).trans ?_
    dsimp only [Function.comp_def]
    rw [← ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
    refine ENNReal.toReal_mono (memLp_one_iff_integrable.mpr (hL1.sub htN)).eLpNorm_ne_top ?_
    change ENNReal.ofReal (∫ x, ‖(V.woldSeries u t - V.woldTrunc u N t) x‖ ∂P) ≤
      eLpNorm (V.woldSeries u t - V.woldTrunc u N t) 1 P
    rw [ofReal_integral_eq_lintegral_ofReal (hL1.sub htN).norm (ae_of_all _ fun _ ↦ norm_nonneg _),
      eLpNorm_one_eq_lintegral_eNorm (hL1.sub htN).aestronglyMeasurable]
    exact le_of_eq (lintegral_congr fun ω ↦ by simp)
  exact tendsto_nhds_unique (hint_lim.congr fun N ↦ hint_trunc N) hmean_lim

end WoldRepresentation

end Papers.arxiv_2410_10502
