module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rebecca M. Crossley, Jan-Frederik
   Pietschmann, Markus Schmidtchen, "Existence of weak solutions for a volume-filling model of
   cell invasion into extracellular matrix", arXiv:2407.11228v3, https://arxiv.org/abs/2407.11228v3,
   DOI: https://doi.org/10.1016/j.jde.2025.02.023. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import Papers.arxiv_2407_11228.TimeInterp
public import Papers.arxiv_2407_11228.WeakSolution
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic

import PaperLib.Analysis.Sobolev.AubinLions
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Papers.arxiv_2407_11228.LinearizedStep
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.LocallyConvex.Mazur
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Analysis.Normed.Operator.Compact.Ehrling
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.UniformConvex
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Parabolic Rothe--Aubin--Lions--Simon Compactness and Weak-Strong Limit Passage

Weak sequential compactness, Rothe--Ehrling--Aubin--Lions--Simon strong `L²(0, T; L²(Ω))`
compactness, Bochner-primitive `EvolutionSpace` / initial-trace identification, and weak-strong
flux / dual-pairing convergence for `arXiv:2407.11228`.

## Main declarations

* `tendsto_toWeakSpace_clm`, `tendsto_apply_of_tendsto_toWeakSpace`,
  `norm_le_of_tendsto_toWeakSpace`, `norm_clm_le_of_tendsto_toWeakSpace`,
  `exists_subseq_tendsto_toWeakSpace_lp`, `exists_subseq_tendsto_toWeakSpace_lp_strongDual`,
  `tendsto_integral_strongDual_apply_of_tendsto_toWeakSpace`;
* `shiftInit`, `shiftInit_zero`, `shiftInit_succ`, `piecewiseConstLp_shiftInit`,
  `norm_piecewiseLinearLp_shiftInit_sq_le`, `tendsto_compLp_piecewiseConstLp_of_isCompactOperator`,
  `denseRange_w1p_valueL`, `injective_w1p_valueL_gelfandDual`,
  `tendsto_compLp_piecewiseConstLp_of_tendsto_toWeakSpace`,
  `tendsto_compLp_piecewiseConstLp_of_uValSeq_bound`,
  `tendsto_compLp_piecewiseConstLp_of_value_diff_bound`;
* `rothe_ae_eq_add_intervalIntegral_and_hasWeakLineDerivOn`,
  `gelfandDual_ae_eq_and_hasWeakLineDerivOn_of_rothe`, `evolutionSpace_toContinuousMap_zero_eq`,
  `exists_evolutionSpace_of_rothe`, `ae_abs_le_of_tendsto_bochner_lp`,
  `ae_inAdmissibleBox_of_tendsto_bochner_lp`,
  `tendsto_integral_inner_smul_of_tendsto_lp_of_tendsto_toWeakSpace`.

## Source correspondence

* `arxiv-update.tex` (`arXiv:2407.11228`), Section 2.3
  (`\label{sec:exist-weak-sol}`, weak/strong compactness, time-derivative and initial-trace
  identification, and weak-strong flux convergence in `\label{thm:main}`).

-/

public section
noncomputable section

open Filter MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2407_11228

section WeakCompactness
/-- Continuous linear maps over `ℝ` preserve convergence in `WeakSpace`. -/
theorem tendsto_toWeakSpace_clm {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (L : X →L[ℝ] Y) {ι : Type*} {l : Filter ι}
    {x : ι → X} {x₀ : X}
    (hlim : Tendsto (fun i ↦ toWeakSpace ℝ X (x i)) l (𝓝 (toWeakSpace ℝ X x₀))) :
    Tendsto (fun i ↦ toWeakSpace ℝ Y (L (x i))) l (𝓝 (toWeakSpace ℝ Y (L x₀))) :=
  ((WeakSpace.map L).continuous.tendsto (toWeakSpace ℝ X x₀)).comp hlim

/-- Continuous linear functionals converge along any weakly convergent family. -/
theorem tendsto_apply_of_tendsto_toWeakSpace {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] {ι : Type*} {l : Filter ι} {x : ι → X} {x₀ : X}
    (hlim : Tendsto (fun i ↦ toWeakSpace ℝ X (x i)) l (𝓝 (toWeakSpace ℝ X x₀)))
    (ℓ : StrongDual ℝ X) : Tendsto (fun i ↦ ℓ (x i)) l (𝓝 (ℓ x₀)) :=
  ((WeakBilin.eval_continuous (topDualPairing ℝ X).flip ℓ).tendsto (toWeakSpace ℝ X x₀)).comp hlim

private lemma eq_of_tendsto_toWeakSpace {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {u : ℕ → X} {y z : X}
    (hy : Tendsto (fun k ↦ toWeakSpace ℝ X (u k)) atTop (𝓝 (toWeakSpace ℝ X y)))
    (hz : Tendsto (fun k ↦ toWeakSpace ℝ X (u k)) atTop (𝓝 (toWeakSpace ℝ X z))) : y = z := by
  obtain ⟨ℓ, -, hℓ⟩ := exists_dual_vector'' ℝ (y - z)
  have h0 : ℓ (y - z) = 0 := map_sub ℓ y z ▸ sub_eq_zero.mpr (tendsto_nhds_unique
    (tendsto_apply_of_tendsto_toWeakSpace hy ℓ) (tendsto_apply_of_tendsto_toWeakSpace hz ℓ))
  exact sub_eq_zero.mp (norm_eq_zero.mp (by simpa using hℓ.symm.trans h0))

/-- Norm closed balls are weakly closed: a uniform norm bound `‖x i‖ ≤ M` passes to weak limits. -/
theorem norm_le_of_tendsto_toWeakSpace {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {ι : Type*} {l : Filter ι} [l.NeBot] {x : ι → X} {x₀ : X} {M : ℝ} (hb : ∀ i, ‖x i‖ ≤ M)
    (hlim : Tendsto (fun i ↦ toWeakSpace ℝ X (x i)) l (𝓝 (toWeakSpace ℝ X x₀))) : ‖x₀‖ ≤ M := by
  simpa using (convex_closedBall (0 : X) M).mem_of_tendsto_weak Metric.isClosed_closedBall
    (fun i ↦ by simpa using hb i) hlim

/-- Weak lower semicontinuity of composed continuous linear operator norms `‖L x₀‖ ≤ M`. -/
theorem norm_clm_le_of_tendsto_toWeakSpace {X Y : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (L : X →L[ℝ] Y) {ι : Type*}
    {l : Filter ι} [l.NeBot] {x : ι → X} {x₀ : X} {M : ℝ} (hb : ∀ i, ‖L (x i)‖ ≤ M)
    (hlim : Tendsto (fun i ↦ toWeakSpace ℝ X (x i)) l (𝓝 (toWeakSpace ℝ X x₀))) : ‖L x₀‖ ≤ M :=
  norm_le_of_tendsto_toWeakSpace hb (tendsto_toWeakSpace_clm L hlim)

/-- Weak sequential compactness of norm-bounded sequences in Bochner `L²(μ; H)` for any real
Hilbert space `H`, together with weak lower semicontinuity of the `L²` norm bound. -/
theorem exists_subseq_tendsto_toWeakSpace_lp {α H : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {f : ℕ → Lp H 2 μ} {M : ℝ}
    (hf : ∀ n, ‖f n‖ ≤ M) : ∃ (f_lim : Lp H 2 μ) (σ : ℕ → ℕ), StrictMono σ ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (Lp H 2 μ) (f (σ k))) atTop
        (𝓝 (toWeakSpace ℝ (Lp H 2 μ) f_lim)) ∧ ‖f_lim‖ ≤ M := by
  have hK := isCompact_closure_toWeakSpace_of_isBounded
    (Lp.surjective_inclusionInDoubleDual (𝕜 := ℝ) (E := H) (μ := μ) ENNReal.one_lt_two
      ENNReal.ofNat_ne_top) (s := Metric.closedBall (0 : Lp H 2 μ) M)
    Metric.isBounded_closedBall
  obtain ⟨f_lim, σ, hσ, hweak⟩ := tendsto_subseq_toWeakSpace_of_isCompact_closure hK (u := f)
    (fun n ↦ by simpa using hf n)
  exact ⟨f_lim, σ, hσ, hweak, norm_le_of_tendsto_toWeakSpace (fun k ↦ hf (σ k)) hweak⟩

/-- Weak sequential compactness of norm-bounded sequences in Bochner `L²(μ; StrongDual ℝ V)` when
`V` is a real Hilbert space, together with preservation of the norm bound. -/
theorem exists_subseq_tendsto_toWeakSpace_lp_strongDual {α V : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {d : ℕ → Lp (StrongDual ℝ V) 2 μ} {M : ℝ} (hd : ∀ n, ‖d n‖ ≤ M) :
    ∃ (χ : Lp (StrongDual ℝ V) 2 μ) (σ : ℕ → ℕ), StrictMono σ ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (Lp (StrongDual ℝ V) 2 μ) (d (σ k))) atTop
        (𝓝 (toWeakSpace ℝ (Lp (StrongDual ℝ V) 2 μ) χ)) ∧ ‖χ‖ ≤ M := by
  let e := InnerProductSpace.toDual ℝ V
  let fwd := e.toLinearIsometry.toContinuousLinearMap.compLpL 2 μ
  let bwd := e.symm.toLinearIsometry.toContinuousLinearMap.compLpL 2 μ
  obtain ⟨v_lim, σ, hσ, hv, -⟩ := exists_subseq_tendsto_toWeakSpace_lp (f := fun n ↦ bwd (d n))
    (M := ‖bwd‖ * M) fun n ↦ (bwd.le_opNorm (d n)).trans (by gcongr; exact hd n)
  have hfb : ∀ g : Lp (StrongDual ℝ V) 2 μ, fwd (bwd g) = g := fun g ↦ Lp.ext <| by
    filter_upwards [e.toLinearIsometry.toContinuousLinearMap.coeFn_compLpL (bwd g),
      e.symm.toLinearIsometry.toContinuousLinearMap.coeFn_compLpL g] with t h1 h2
    rw [show fwd (bwd g) t = e (bwd g t) from h1, show bwd g t = e.symm (g t) from h2,
      e.apply_symm_apply]
  have hweak := tendsto_toWeakSpace_clm fwd hv; simp only [hfb] at hweak
  exact ⟨fwd v_lim, σ, hσ, hweak, norm_le_of_tendsto_toWeakSpace (fun k ↦ hd (σ k)) hweak⟩

/-- Weak convergence in `L²(μ; StrongDual ℝ V)` implies convergence of the integrated dual pairing
against any test function `φ ∈ L²(μ; V)`. -/
theorem tendsto_integral_strongDual_apply_of_tendsto_toWeakSpace {α V : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup V] [NormedSpace ℝ V] {d : ℕ → Lp (StrongDual ℝ V) 2 μ}
    {χ : Lp (StrongDual ℝ V) 2 μ}
    (hd : Tendsto (fun n ↦ toWeakSpace ℝ (Lp (StrongDual ℝ V) 2 μ) (d n)) atTop
      (𝓝 (toWeakSpace ℝ (Lp (StrongDual ℝ V) 2 μ) χ))) (φ : Lp V 2 μ) :
    Tendsto (fun n ↦ ∫ t, d n t (φ t) ∂μ) atTop (𝓝 (∫ t, χ t (φ t) ∂μ)) := by
  let ℓ := ((ContinuousLinearMap.id ℝ (StrongDual ℝ V)).lpPairing μ 2 2).flip φ
  have hℓ : ∀ g : Lp (StrongDual ℝ V) 2 μ, ℓ g = ∫ t, g t (φ t) ∂μ := fun g ↦
    (ContinuousLinearMap.id ℝ (StrongDual ℝ V)).lpPairing_eq_integral g φ
  simpa only [hℓ] using tendsto_apply_of_tendsto_toWeakSpace hd ℓ
end WeakCompactness

section RotheSimon
/-- Shifted discrete sequence taking value `v 1` at `0` and `v (k + 1)` at `k + 1`. -/
def shiftInit {X : Type*} (v : ℕ → X) : ℕ → X | 0 => v 1 | k + 1 => v (k + 1)
@[simp] theorem shiftInit_zero {X : Type*} (v : ℕ → X) : shiftInit v 0 = v 1 := by rfl
@[simp] theorem shiftInit_succ {X : Type*} (v : ℕ → X) (k : ℕ) :
    shiftInit v (k + 1) = v (k + 1) := by rfl

/-- `piecewiseConstLp` ignores index `0` and therefore coincides on `shiftInit v` and `v`. -/
@[simp] theorem piecewiseConstLp_shiftInit {X : Type*} [NormedAddCommGroup X] {T : ℝ} (hT : 0 < T)
    {N : ℕ} (hN : 0 < N) (v : ℕ → X) :
    piecewiseConstLp hT hN (shiftInit v) = piecewiseConstLp hT hN v := by
  simp only [piecewiseConstLp_def, shiftInit_succ]

/-- Uniform `L²(0, T; X)` norm bound `‖piecewiseLinearLp hT hN (shiftInit v)‖² ≤ 2 ‖v_τ‖²`. -/
theorem norm_piecewiseLinearLp_shiftInit_sq_le {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N) (v : ℕ → X) :
    ‖piecewiseLinearLp hT hN (shiftInit v)‖ ^ 2 ≤ 2 * ‖piecewiseConstLp hT hN v‖ ^ 2 := by
  have hv1 := mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun k ↦ ‖v (k + 1)‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_range.mpr hN)) (div_nonneg hT.le (Nat.cast_nonneg N))
  rw [← norm_piecewiseConstLp_sq hT hN v] at hv1
  have hlin := norm_piecewiseLinearLp_sq_le hT hN (shiftInit v)
  rw [shiftInit_zero, piecewiseConstLp_shiftInit] at hlin; linarith

private lemma compLpL_eq_compLp {α X Y : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : X →L[ℝ] Y) (f : Lp X 2 μ) : L.compLpL 2 μ f = L.compLp f :=
  Lp.ext ((L.coeFn_compLpL f).trans (L.coeFn_compLp' f).symm)

private lemma discreteBackwardDiff_comp {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : X →L[ℝ] Y) (T : ℝ) (N : ℕ) (v : ℕ → X) :
    discreteBackwardDiff T N (fun j ↦ L (v j)) = fun k ↦ L (discreteBackwardDiff T N v k) := by
  ext k; simp only [discreteBackwardDiff_def, map_smul, map_sub]

private lemma norm_piecewiseLinearLp_sub_piecewiseConstLp_le {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N) (v : ℕ → X) :
    ‖piecewiseLinearLp hT hN v - piecewiseConstLp hT hN v‖ ≤
      |T / (N : ℝ)| * ‖piecewiseConstLp hT hN (discreteBackwardDiff T N v)‖ :=
  (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (abs_nonneg _) (norm_nonneg _))).mp <| by
    rw [norm_piecewiseLinearLp_sub_piecewiseConstLp_sq hT hN v, mul_pow, sq_abs]
    exact mul_le_mul_of_nonneg_right (div_le_self (sq_nonneg _) (by norm_num)) (sq_nonneg _)

private lemma norm_piecewiseConstLp_ite_one_le {X : Type*} [NormedAddCommGroup X]
    {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N) (f g : ℕ → X) (hfg : ∀ j, f (j + 2) = g (j + 2)) :
    ‖piecewiseConstLp hT hN (fun k ↦ if k = 1 then 0 else f k)‖ ≤ ‖piecewiseConstLp hT hN g‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [norm_piecewiseConstLp_sq hT hN, norm_piecewiseConstLp_sq hT hN]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (by positivity)
    cases k with
    | zero => simp only [Nat.zero_add, ↓reduceIte, norm_zero, zero_pow two_ne_zero, sq_nonneg]
    | succ j => split_ifs with h <;> [omega; rw [hfg j]]

/-- **Abstract Hilbert-pivot Rothe--Aubin--Lions--Simon strong `L²(0, T; H)` convergence.** -/
theorem tendsto_compLp_piecewiseConstLp_of_isCompactOperator {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {ι : V →L[ℝ] H} (hK : IsCompactOperator ι)
    (hdense : DenseRange ι) {T : ℝ} (hT : 0 < T) {N : ℕ → ℕ} (hN : ∀ n, 0 < N n)
    (hτ : Tendsto (fun n ↦ T / (N n : ℝ)) atTop (𝓝 0)) {vSeq : ℕ → ℕ → V}
    {vLim : Lp V 2 (volume.restrict (Ioo 0 T))} {M_V M_dt : ℝ}
    (hV : ∀ n, ‖piecewiseConstLp hT (hN n) (vSeq n)‖ ≤ M_V)
    (hdt : ∀ n, ‖piecewiseConstLp hT (hN n) (fun k ↦ if k = 1 then 0 else
      ι.gelfandDual (ι (discreteBackwardDiff T (N n) (vSeq n) k)))‖ ≤ M_dt)
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ (Lp V 2 (volume.restrict (Ioo 0 T)))
      (piecewiseConstLp hT (hN n) (vSeq n))) atTop
      (𝓝 (toWeakSpace ℝ (Lp V 2 (volume.restrict (Ioo 0 T))) vLim))) :
    Tendsto (fun n ↦ ι.compLp (piecewiseConstLp hT (hN n) (vSeq n))) atTop (𝓝 (ι.compLp vLim)) := by
  let μ_T := volume.restrict (Ioo 0 T); let J : V →L[ℝ] StrongDual ℝ V := ι.gelfandDual.comp ι
  have hMV_nn : 0 ≤ M_V := (norm_nonneg _).trans (hV 0)
  have hdt_sh : ∀ n, ‖piecewiseConstLp hT (hN n)
      (fun k ↦ J (discreteBackwardDiff T (N n) (shiftInit (vSeq n)) k))‖ ≤ M_dt := fun n ↦ by
    convert hdt n using 2; rw [piecewiseConstLp_def, piecewiseConstLp_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 1; cases k <;> simp [discreteBackwardDiff_succ,
      J]
  have hdiff_zero : Tendsto (fun n ↦ ι.compLp (piecewiseLinearLp hT (hN n) (shiftInit (vSeq n))) -
      ι.compLp (piecewiseConstLp hT (hN n) (vSeq n))) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_atTop]; intro ε hε
    have hB : 0 < 3 * M_V + 1 := by positivity
    obtain ⟨C, hC, hehr⟩ := IsCompactOperator.exists_norm_le_mul_norm_add_mul_norm
      (Z := StrongDual ℝ V) (hK : IsCompactOperator ι.toLinearMap) (ι.gelfandDual_injective hdense)
      (show 0 < ε / (2 * (3 * M_V + 1)) by positivity)
    obtain ⟨N₀, hN₀⟩ := ((((hτ.abs.mul_const M_dt).const_mul C).eventually (gt_mem_nhds
      (by simpa only [abs_zero, zero_mul, mul_zero] using half_pos hε)))).exists_forall_of_atTop
    refine ⟨N₀, fun n hn ↦ ?_⟩
    rw [sub_zero, Real.dist_0_eq_abs, abs_of_nonneg (norm_nonneg _), ← compLpL_eq_compLp,
      ← compLpL_eq_compLp, ← map_sub, compLpL_eq_compLp]
    let w := piecewiseLinearLp hT (hN n) (shiftInit (vSeq n)) - piecewiseConstLp hT (hN n) (vSeq n)
    have hw_norm : ‖w‖ ≤ 3 * M_V + 1 := (norm_sub_le _ _).trans <| by
      have := (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 2 * M_V)).mp
        ((norm_piecewiseLinearLp_shiftInit_sq_le hT (hN n) (vSeq n)).trans
          (by nlinarith [pow_le_pow_left₀ (norm_nonneg _) (hV n) 2, sq_nonneg M_V]))
      linarith [hV n]
    have hJw_le : ‖J.compLp w‖ ≤ |T / (N n : ℝ)| * M_dt := by
      rw [show J.compLp w = piecewiseLinearLp hT (hN n) (fun k ↦ J (shiftInit (vSeq n) k)) -
          piecewiseConstLp hT (hN n) (fun k ↦ J (shiftInit (vSeq n) k)) by
        dsimp only [w]; rw [← piecewiseConstLp_shiftInit hT (hN n) (vSeq n), ← compLpL_eq_compLp,
          map_sub, compLpL_eq_compLp, compLpL_eq_compLp, compLp_piecewiseLinearLp,
          compLp_piecewiseConstLp]]
      refine (norm_piecewiseLinearLp_sub_piecewiseConstLp_le hT (hN n) _).trans ?_
      rw [discreteBackwardDiff_comp]; exact mul_le_mul_of_nonneg_left (hdt_sh n) (abs_nonneg _)
    have hLp_ehr : ‖ι.compLp w‖ ≤ (ε / (2 * (3 * M_V + 1))) * ‖w‖ + C * ‖J.compLp w‖ :=
      Lp.norm_le_add_of_ae_norm_le (by positivity) hC <| by
        filter_upwards [ι.coeFn_compLp w, J.coeFn_compLp w] with t h1 h2
        rw [h1, h2]; exact hehr (w t)
    have hmul : (ε / (2 * (3 * M_V + 1))) * (3 * M_V + 1) = ε / 2 := by
      rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hB.ne']
    exact (hLp_ehr.trans (add_le_add (by gcongr) (by gcongr))).trans_lt
      (hmul ▸ (add_lt_add_right (hN₀ n hn) _).trans_eq (add_halves ε))
  have huEvo : ∀ n, ∃ uE : EvolutionSpace ι 0 T,
      EvolutionSpace.value uE = piecewiseLinearLp hT (hN n) (shiftInit (vSeq n)) ∧
      ‖uE‖ ≤ Real.sqrt (2 * M_V ^ 2 + M_dt ^ 2) := fun n ↦ by
    have hd : HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
        (fun t ↦ ι.gelfandDual (ι (piecewiseLinearLp hT (hN n) (shiftInit (vSeq n)) t)))
        (piecewiseConstLp hT (hN n) (fun k ↦ J (discreteBackwardDiff T (N n) (shiftInit
          (vSeq n)) k))) 1 :=
      (HasWeakLineDerivOn.clm_comp (G := StrongDual ℝ V)
        (hasWeakLineDerivOn_piecewiseLinearLp hT (hN n) (shiftInit (vSeq n))) J).congr_ae_deriv
        ((J.coeFn_compLp _).mono fun t ht ↦ by dsimp only; rw [← ht, compLp_piecewiseConstLp])
    refine ⟨EvolutionSpace.mk _ _ hd, EvolutionSpace.value_mk _ _ hd, Real.le_sqrt_of_sq_le ?_⟩
    rw [EvolutionSpace.norm_sq_eq_norm_value_sq_add_norm_timeDeriv_sq,
      EvolutionSpace.value_mk, EvolutionSpace.timeDeriv_mk]
    exact add_le_add ((norm_piecewiseLinearLp_shiftInit_sq_le hT (hN n) (vSeq n)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hV n) 2) zero_le_two))
      (pow_le_pow_left₀ (norm_nonneg _) (hdt_sh n) 2)
  choose uEvo huEvo_val huEvo_bdd using huEvo
  have hweak_piv : Tendsto (fun n ↦ toWeakSpace ℝ (Lp H 2 μ_T)
      (ι.compLp (piecewiseConstLp hT (hN n) (vSeq n)))) atTop
      (𝓝 (toWeakSpace ℝ (Lp H 2 μ_T) (ι.compLp vLim))) := by
    simpa only [compLpL_eq_compLp] using tendsto_toWeakSpace_clm (ι.compLpL 2 μ_T) hweak
  let piv := EvolutionSpace.pivotLpL ι 0 T
  have hK_piv : IsCompactOperator piv := EvolutionSpace.isCompactOperator_pivotLpL hK 0 T
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨y, ms, hms, hy⟩ :=
    hK_piv.exists_subseq_tendsto (u := fun k ↦ uEvo (ns k)) (fun k ↦ huEvo_bdd (ns k))
  have hns_ms := hns.comp hms.tendsto_atTop
  have hy_const : Tendsto (fun k ↦ ι.compLp (piecewiseConstLp hT (hN (ns (ms k)))
      (vSeq (ns (ms k))))) atTop (𝓝 y) := by
    have hy_lin : Tendsto (fun k ↦ ι.compLp (piecewiseLinearLp hT (hN (ns (ms k)))
        (shiftInit (vSeq (ns (ms k)))))) atTop (𝓝 y) := by
      refine hy.congr fun k ↦ ?_
      change piv (uEvo (ns (ms k))) = _
      rw [EvolutionSpace.pivotLpL_apply, huEvo_val]
    simpa only [Function.comp_def, sub_sub_cancel, sub_zero] using hy_lin.sub (hdiff_zero.comp
      hns_ms)
  exact ⟨ms, eq_of_tendsto_toWeakSpace (((toWeakSpaceCLM ℝ (Lp H 2 μ_T)).continuous.tendsto y).comp
    hy_const) (hweak_piv.comp hns_ms) ▸ hy_const⟩

section SobolevSimon
variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

/-- The Sobolev embedding `W^{1,2}(Ω) →L[ℝ] L²(Ω)` has dense range on every open set `Ω`. -/
theorem denseRange_w1p_valueL (Ω : Opens E) :
    DenseRange (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)) :=
  (W1p0.denseRange_valueL_two (mu := volume) (Omega := Ω)).mono <| by
    rintro _ ⟨w, rfl⟩; exact ⟨(w : W1p volume Ω 2), by rw [W1p0.valueL_apply, W1p.valueL_apply]⟩

/-- The Gelfand transpose `L²(Ω) →L[ℝ] StrongDual ℝ (W^{1,2}(Ω))` of `W1p.valueL` is injective. -/
theorem injective_w1p_valueL_gelfandDual (Ω : Opens E) :
    Function.Injective (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).gelfandDual :=
  (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).gelfandDual_injective (denseRange_w1p_valueL Ω)

variable [Nontrivial E] {E₀ : Type*} [MeasurableSpace E₀] [NormedAddCommGroup E₀]
  [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀] [BorelSpace E₀] {Ω : Opens E}

/-- Strong `L²(0, T; L²(Ω))` Rothe compactness on bounded Lipschitz domains `Ω` under uniform
`L²(0, T; H¹(Ω))` and shifted `L²(0, T; (H¹(Ω))')` bounds. -/
theorem tendsto_compLp_piecewiseConstLp_of_tendsto_toWeakSpace
    (hLip : (Ω : Set E).IsLipschitzDomain E₀) (hBounded : Bornology.IsBounded (Ω : Set E))
    {T : ℝ} (hT : 0 < T) {N : ℕ → ℕ} (hN : ∀ n, 0 < N n)
    (hτ : Tendsto (fun n ↦ T / (N n : ℝ)) atTop (𝓝 0)) {vSeq : ℕ → ℕ → W1p volume Ω 2}
    {vLim : Lp (W1p volume Ω 2) 2 (volume.restrict (Ioo 0 T))} {M_H1 M_dt : ℝ}
    (hH1 : ∀ n, ‖piecewiseConstLp hT (hN n) (vSeq n)‖ ≤ M_H1)
    (hdt : ∀ n, ‖piecewiseConstLp hT (hN n) (fun k ↦ if k = 1 then 0 else
      (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).gelfandDual (W1p.valueL (mu := volume)
        (Omega := Ω) (p := 2) (discreteBackwardDiff T (N n) (vSeq n) k)))‖ ≤ M_dt)
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ (Lp (W1p volume Ω 2) 2 (volume.restrict (Ioo 0 T)))
      (piecewiseConstLp hT (hN n) (vSeq n))) atTop
      (𝓝 (toWeakSpace ℝ (Lp (W1p volume Ω 2) 2 (volume.restrict (Ioo 0 T))) vLim))) :
    Tendsto (fun n ↦ (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp
      (piecewiseConstLp hT (hN n) (vSeq n))) atTop
      (𝓝 ((W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp vLim)) :=
  tendsto_compLp_piecewiseConstLp_of_isCompactOperator
    (ι := W1p.valueL (mu := volume) (Omega := Ω) (p := 2))
    (isCompactOperator_w1p_valueL_of_isLipschitzDomain hLip hBounded) (denseRange_w1p_valueL Ω)
    hT hN hτ (M_V := M_H1) (M_dt := M_dt) hH1 hdt hweak

/-- Strong `L²(0, T; L²(Ω))` Rothe convergence under an `L²(0, T; (H¹(Ω))')` bound on `uValSeq`. -/
theorem tendsto_compLp_piecewiseConstLp_of_uValSeq_bound
    (hLip : (Ω : Set E).IsLipschitzDomain E₀) (hBounded : Bornology.IsBounded (Ω : Set E))
    {T : ℝ} (hT : 0 < T) {N : ℕ → ℕ} (hN : ∀ n, 0 < N n)
    (hτ : Tendsto (fun n ↦ T / (N n : ℝ)) atTop (𝓝 0))
    {u₀ : ℕ → Lp ℝ 2 (volume.restrict (Ω : Set E))} {uSeq : ℕ → ℕ → W1p volume Ω 2}
    {uLim : Lp (W1p volume Ω 2) 2 (volume.restrict (Ioo 0 T))} {M_H1 M_dt : ℝ}
    (hH1 : ∀ n, ‖piecewiseConstLp hT (hN n) (uSeq n)‖ ≤ M_H1)
    (hdt : ∀ n, ‖piecewiseConstLp hT (hN n) (fun k ↦ (W1p.valueL (mu := volume) (Omega := Ω)
      (p := 2)).gelfandDual (discreteBackwardDiff T (N n) (uValSeq Ω (u₀ n) (uSeq n)) k))‖ ≤ M_dt)
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ (Lp (W1p volume Ω 2) 2 (volume.restrict (Ioo 0 T)))
      (piecewiseConstLp hT (hN n) (uSeq n))) atTop
      (𝓝 (toWeakSpace ℝ (Lp (W1p volume Ω 2) 2 (volume.restrict (Ioo 0 T))) uLim))) :
    Tendsto (fun n ↦ (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp
      (piecewiseConstLp hT (hN n) (uSeq n))) atTop
      (𝓝 ((W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp uLim)) := by
  refine tendsto_compLp_piecewiseConstLp_of_tendsto_toWeakSpace hLip hBounded hT hN hτ hH1
    (fun n ↦ (norm_piecewiseConstLp_ite_one_le hT (hN n) _ _ fun j ↦ ?_).trans (hdt n)) hweak
  congr 1; simp only [discreteBackwardDiff_succ, map_smul, map_sub, W1p.valueL_apply, uValSeq_succ]

/-- Strong `L²(0, T; L²(Ω))` Rothe convergence under an `L²(0, T; L²(Ω))` difference bound. -/
theorem tendsto_compLp_piecewiseConstLp_of_value_diff_bound
    (hLip : (Ω : Set E).IsLipschitzDomain E₀) (hBounded : Bornology.IsBounded (Ω : Set E))
    {T : ℝ} (hT : 0 < T) {N : ℕ → ℕ} (hN : ∀ n, 0 < N n)
    (hτ : Tendsto (fun n ↦ T / (N n : ℝ)) atTop (𝓝 0)) {mSeq : ℕ → ℕ → W1p volume Ω 2}
    {mLim : Lp (W1p volume Ω 2) 2 (volume.restrict (Ioo 0 T))} {M_H1 M_dt : ℝ}
    (hH1 : ∀ n, ‖piecewiseConstLp hT (hN n) (mSeq n)‖ ≤ M_H1)
    (hdt : ∀ n, ‖piecewiseConstLp hT (hN n)
      (discreteBackwardDiff T (N n) (fun k ↦ W1p.value (mSeq n k)))‖ ≤ M_dt)
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ (Lp (W1p volume Ω 2) 2 (volume.restrict (Ioo 0 T)))
      (piecewiseConstLp hT (hN n) (mSeq n))) atTop
      (𝓝 (toWeakSpace ℝ (Lp (W1p volume Ω 2) 2 (volume.restrict (Ioo 0 T))) mLim))) :
    Tendsto (fun n ↦ (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp
      (piecewiseConstLp hT (hN n) (mSeq n))) atTop
      (𝓝 ((W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp mLim)) := by
  let ι := W1p.valueL (mu := volume) (Omega := Ω) (p := 2)
  refine tendsto_compLp_piecewiseConstLp_of_tendsto_toWeakSpace hLip hBounded hT hN hτ hH1
    (M_dt := ‖ι‖ * max M_dt 0) (fun n ↦ ?_) hweak
  have h1 := norm_piecewiseConstLp_ite_one_le (X := StrongDual ℝ (W1p volume Ω 2)) hT (hN n)
    (fun k ↦ ι.gelfandDual (ι (discreteBackwardDiff T (N n) (mSeq n) k)))
    (fun k ↦ ι.gelfandDual (discreteBackwardDiff T (N n) (fun l ↦ W1p.value (mSeq n l)) k))
    fun j ↦ by dsimp only [ι]; congr 1; simp only [← W1p.valueL_apply, discreteBackwardDiff_comp]
  refine h1.trans ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_)
  rw [norm_piecewiseConstLp_sq hT (hN n), mul_pow]
  have hsum : ∑ k ∈ Finset.range (N n),
      ‖ι.gelfandDual (discreteBackwardDiff T (N n) (fun l ↦ W1p.value (mSeq n l)) (k + 1))‖ ^ 2 ≤
      ‖ι‖ ^ 2 * ∑ k ∈ Finset.range (N n),
        ‖discreteBackwardDiff T (N n) (fun l ↦ W1p.value (mSeq n l)) (k + 1)‖ ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
    have hpt := (ι.gelfandDual.le_opNorm
      (discreteBackwardDiff T (N n) (fun l ↦ W1p.value (mSeq n l)) (k + 1))).trans_eq
      (by rw [ι.norm_gelfandDual])
    exact (pow_le_pow_left₀ (norm_nonneg _) hpt 2).trans_eq (mul_pow _ _ _)
  have hdt_sq := pow_le_pow_left₀ (norm_nonneg _) ((hdt n).trans (le_max_left M_dt 0)) 2
  rw [norm_piecewiseConstLp_sq hT (hN n)] at hdt_sq
  calc (T / (N n : ℝ)) * ∑ k ∈ Finset.range (N n),
        ‖ι.gelfandDual (discreteBackwardDiff T (N n) (fun l ↦ W1p.value (mSeq n l)) (k + 1))‖ ^ 2
      ≤ (T / (N n : ℝ)) * (‖ι‖ ^ 2 * ∑ k ∈ Finset.range (N n),
          ‖discreteBackwardDiff T (N n) (fun l ↦ W1p.value (mSeq n l)) (k + 1)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = ‖ι‖ ^ 2 * ((T / (N n : ℝ)) * ∑ k ∈ Finset.range (N n),
          ‖discreteBackwardDiff T (N n) (fun l ↦ W1p.value (mSeq n l)) (k + 1)‖ ^ 2) := by ring
    _ ≤ ‖ι‖ ^ 2 * (max M_dt 0) ^ 2 := mul_le_mul_of_nonneg_left hdt_sq (sq_nonneg _)
end SobolevSimon
end RotheSimon

section EvolutionTrace
private lemma integrableOn_Ioo_of_lp {F : Type*} [NormedAddCommGroup F] {T : ℝ}
    (d : Lp F 2 (volume.restrict (Ioo 0 T))) : IntegrableOn d (Ioo 0 T) volume :=
  have : IsFiniteMeasure (volume.restrict (Ioo 0 T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  ((Lp.memLp d).integrable one_le_two).integrableOn.mono_measure'
    (by rw [Measure.restrict_restrict measurableSet_Ioo, inter_self])

private lemma memLp_primitive {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {T : ℝ}
    (hT : 0 < T) (d : Lp F 2 (volume.restrict (Ioo 0 T))) :
    MemLp (fun t ↦ ∫ s in (0 : ℝ)..t, d s) 2 (volume.restrict (Ioo 0 T)) :=
  memLp_iff.mpr <| (intervalIntegral.eLpNorm_primitive_le_mul_eLpNorm (p := 2) one_le_two
    (integrableOn_Ioo_of_lp d) (left_mem_Icc.mpr hT.le)).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.eLpNorm_lt_top d))

private def bochnerPrimitiveCLM {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : ℝ} (hT : 0 < T) :
    Lp F 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Lp F 2 (volume.restrict (Ioo 0 T)) :=
  let sub : ∀ {t}, t ∈ Ioo 0 T → uIoc 0 t ⊆ Ioo 0 T := fun ht ↦ by
    rw [uIoc_of_le ht.1.le]; exact fun _ hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
  let ae_int : ∀ {t}, t ∈ Ioo 0 T → ∀ (f g : ℝ → F), f =ᵐ[volume.restrict (Ioo 0 T)] g →
      (∫ s in (0 : ℝ)..t, f s) = ∫ s in (0 : ℝ)..t, g s := fun ht _ _ hfg ↦
    intervalIntegral.integral_congr_ae <| (ae_restrict_iff' measurableSet_uIoc).mp <|
      EventuallyEq.filter_mono hfg (ae_mono (Measure.restrict_mono (sub ht) le_rfl))
  LinearMap.mkContinuous
    { toFun := fun d ↦ (memLp_primitive hT d).toLp (fun t ↦ ∫ s in (0 : ℝ)..t, d s)
      map_add' := fun d₁ d₂ ↦ by
        rw [← (memLp_primitive hT d₁).toLp_add (memLp_primitive hT d₂)]
        refine MemLp.toLp_congr _ _ ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ?_)
        dsimp only; rw [ae_int ht _ _ (Lp.coeFn_add d₁ d₂)]; simp only [Pi.add_apply]
        exact intervalIntegral.integral_add
          (intervalIntegrable_iff.mpr ((integrableOn_Ioo_of_lp d₁).mono_set (sub ht)))
          (intervalIntegrable_iff.mpr ((integrableOn_Ioo_of_lp d₂).mono_set (sub ht)))
      map_smul' := fun c d ↦ by
        simp only [RingHom.id_apply, ← (memLp_primitive hT d).toLp_const_smul c]
        refine MemLp.toLp_congr _ _ ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ?_)
        dsimp only; rw [ae_int ht _ _ (Lp.coeFn_smul c d)]
        simp only [Pi.smul_apply, intervalIntegral.integral_smul] }
    T fun d ↦ by
      have he := intervalIntegral.eLpNorm_primitive_le_mul_eLpNorm (p := 2) one_le_two
        (integrableOn_Ioo_of_lp d) (left_mem_Icc.mpr hT.le)
      have hle := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top d)) (sub_zero T ▸ he)
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hT.le, ← Lp.norm_def] at hle
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp] using hle

private lemma coeFn_constL_add_primitive {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : ℝ} (hT : 0 < T) [IsFiniteMeasure (volume.restrict (Ioo 0 T))]
    (x₀ : F) (d : Lp F 2 (volume.restrict (Ioo 0 T))) :
    ((Lp.constL 2 (volume.restrict (Ioo 0 T)) ℝ x₀ + bochnerPrimitiveCLM hT d :
      Lp F 2 (volume.restrict (Ioo 0 T))) : ℝ → F) =ᵐ[volume.restrict (Ioo 0 T)]
      fun t ↦ x₀ + ∫ s in (0 : ℝ)..t, d s := by
  filter_upwards [Lp.coeFn_add (Lp.constL 2 (volume.restrict (Ioo 0 T)) ℝ x₀)
    (bochnerPrimitiveCLM hT d), Lp.coeFn_const 2 (volume.restrict (Ioo 0 T)) x₀,
    (memLp_primitive hT d).coeFn_toLp] with t hadd hc hp
  rw [hadd, Pi.add_apply, Lp.constL_apply, hc, Function.const_apply]
  exact congrArg (x₀ + ·) hp

/-- **General Banach-space Rothe weak-limit identification.** -/
theorem rothe_ae_eq_add_intervalIntegral_and_hasWeakLineDerivOn {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {T : ℝ} (hT : 0 < T) {N : ℕ → ℕ} (hN : ∀ n, 0 < N n)
    (hτ : Tendsto (fun n ↦ T / (N n : ℝ)) atTop (𝓝 0)) {wSeq : ℕ → ℕ → F} {w₀ : F}
    {wLim dLim : Lp F 2 (volume.restrict (Ioo 0 T))} {M_dt : ℝ}
    (hw₀ : Tendsto (fun n ↦ wSeq n 0) atTop (𝓝 w₀))
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ (Lp F 2 (volume.restrict (Ioo 0 T)))
      (piecewiseConstLp hT (hN n) (wSeq n))) atTop
      (𝓝 (toWeakSpace ℝ (Lp F 2 (volume.restrict (Ioo 0 T))) wLim)))
    (hdt_bdd : ∀ n, ‖piecewiseConstLp hT (hN n) (discreteBackwardDiff T (N n) (wSeq n))‖ ≤ M_dt)
    (hdt : Tendsto (fun n ↦ toWeakSpace ℝ (Lp F 2 (volume.restrict (Ioo 0 T)))
      (piecewiseConstLp hT (hN n) (discreteBackwardDiff T (N n) (wSeq n)))) atTop
      (𝓝 (toWeakSpace ℝ (Lp F 2 (volume.restrict (Ioo 0 T))) dLim))) :
    ((wLim : ℝ → F) =ᵐ[volume.restrict (Ioo 0 T)] fun t ↦ w₀ + ∫ s in (0 : ℝ)..t, dLim s) ∧
    HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ wLim dLim 1 := by
  let μ_T := volume.restrict (Ioo 0 T)
  have : IsFiniteMeasure μ_T := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let W := toWeakSpaceCLM ℝ (Lp F 2 μ_T); let C_L : F →L[ℝ] Lp F 2 μ_T := Lp.constL 2 μ_T ℝ
  have hwLin_diff : Tendsto (fun n ↦ piecewiseLinearLp hT (hN n) (wSeq n) -
      piecewiseConstLp hT (hN n) (wSeq n)) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr <| by
      simp only [sub_zero]
      exact squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ (norm_piecewiseLinearLp_sub_piecewiseConstLp_le hT (hN n) _).trans
          (mul_le_mul_of_nonneg_left (hdt_bdd n) (abs_nonneg _)))
        (by simpa only [abs_zero, zero_mul] using hτ.abs.mul_const M_dt)
  have hwLin_weak1 : Tendsto (fun n ↦ toWeakSpace ℝ (Lp F 2 μ_T)
      (piecewiseLinearLp hT (hN n) (wSeq n))) atTop (𝓝 (toWeakSpace ℝ (Lp F 2 μ_T) wLim)) := by
    have hd : Tendsto (fun n ↦ toWeakSpace ℝ (Lp F 2 μ_T) (piecewiseLinearLp hT (hN n) (wSeq n) -
        piecewiseConstLp hT (hN n) (wSeq n))) atTop (𝓝 0) := by
      simpa only [W, Function.comp_def, toWeakSpaceCLM_eq_toWeakSpace, map_zero] using
        (W.continuous.tendsto 0).comp hwLin_diff
    simpa only [μ_T, map_sub, add_sub_cancel, add_zero] using hw.add hd
  have hwLin_eq : ∀ n, piecewiseLinearLp hT (hN n) (wSeq n) = C_L (wSeq n 0) + bochnerPrimitiveCLM
      hT (piecewiseConstLp hT (hN n) (discreteBackwardDiff T (N n) (wSeq n))) := fun n ↦
    Lp.ext ((piecewiseLinearLp_ae_eq_add_intervalIntegral hT (hN n) (wSeq n)).trans
      (coeFn_constL_add_primitive hT (wSeq n 0) _).symm)
  have hwLin_weak2 : Tendsto (fun n ↦ toWeakSpace ℝ (Lp F 2 μ_T)
      (piecewiseLinearLp hT (hN n) (wSeq n))) atTop
      (𝓝 (toWeakSpace ℝ (Lp F 2 μ_T) (C_L w₀ + bochnerPrimitiveCLM hT dLim))) := by
    have hc := (W.continuous.tendsto (C_L w₀)).comp ((C_L.continuous.tendsto w₀).comp hw₀)
    simpa only [W, Function.comp_def, toWeakSpaceCLM_eq_toWeakSpace, hwLin_eq, map_add] using
      hc.add (tendsto_toWeakSpace_clm (bochnerPrimitiveCLM hT) hdt)
  have hae : (wLim : ℝ → F) =ᵐ[μ_T] fun t ↦ w₀ + ∫ s in (0 : ℝ)..t, dLim s :=
    eq_of_tendsto_toWeakSpace hwLin_weak1 hwLin_weak2 ▸ coeFn_constL_add_primitive hT w₀ dLim
  exact ⟨hae, (((hasWeakLineDerivOn_const (μ := volume) (Ω := ⟨Ioo 0 T, isOpen_Ioo⟩) (v := 1)
    w₀).add (hasWeakLineDerivOn_intervalIntegral_left (integrableOn_Ioo_of_lp dLim))).congr_ae
      hae.symm).congr_ae_deriv (EventuallyEq.of_eq (zero_add _))⟩

private lemma gelfandDual_ae_eq_and_hasWeakLineDerivOn_of_rothe_abstract {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ι : V →L[ℝ] H) (val : V → H) (hval : ∀ v, ι v = val v) {T : ℝ} (hT : 0 < T)
    {N : ℕ → ℕ} (hN : ∀ n, 0 < N n)
    (hτ : Tendsto (fun n ↦ T / (N n : ℝ)) atTop (𝓝 0)) {h₀ : ℕ → H} {h_in : H}
    {uSeq : ℕ → ℕ → V} (hSeq : ℕ → ℕ → H) (hhSeq0 : ∀ n, hSeq n 0 = h₀ n)
    (hhSeq_succ : ∀ n k, hSeq n (k + 1) = ι (uSeq n (k + 1)))
    {uVal : Lp V 2 (volume.restrict (Ioo 0 T))}
    {χ : Lp (StrongDual ℝ V) 2 (volume.restrict (Ioo 0 T))} {M_dt : ℝ}
    (hh₀ : Tendsto h₀ atTop (𝓝 h_in))
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ (Lp V 2 (volume.restrict (Ioo 0 T)))
      (piecewiseConstLp hT (hN n) (uSeq n))) atTop
      (𝓝 (toWeakSpace ℝ (Lp V 2 (volume.restrict (Ioo 0 T))) uVal)))
    (hdu_bdd : ∀ n, ‖piecewiseConstLp hT (hN n) (fun k ↦ ι.gelfandDual
      (discreteBackwardDiff T (N n) (hSeq n) k))‖ ≤ M_dt)
    (hdu : Tendsto (fun n ↦ toWeakSpace ℝ (Lp (StrongDual ℝ V) 2 (volume.restrict (Ioo 0 T)))
      (piecewiseConstLp hT (hN n) (fun k ↦ ι.gelfandDual
        (discreteBackwardDiff T (N n) (hSeq n) k)))) atTop
      (𝓝 (toWeakSpace ℝ (Lp (StrongDual ℝ V) 2 (volume.restrict (Ioo 0 T))) χ))) :
    ((fun t ↦ ι.gelfandDual (val (uVal t))) =ᵐ[volume.restrict (Ioo 0 T)]
      fun t ↦ ι.gelfandDual h_in + ∫ s in (0 : ℝ)..t, χ s) ∧
    HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (fun t ↦ ι.gelfandDual (ι (uVal t))) χ 1 := by
  let μ_T := volume.restrict (Ioo 0 T)
  let JuVal : Lp (StrongDual ℝ V) 2 μ_T := ContinuousLinearMap.evolutionBaseL ι 0 T uVal
  have hw_const : ∀ n, piecewiseConstLp hT (hN n) (fun k ↦ ι.gelfandDual (hSeq n k)) =
      ContinuousLinearMap.evolutionBaseL ι 0 T (piecewiseConstLp hT (hN n) (uSeq n)) := fun n ↦
    Lp.ext <| by
      filter_upwards [coeFn_piecewiseConstLp hT (hN n) (fun k ↦ ι.gelfandDual (hSeq n k)),
        ContinuousLinearMap.evolutionBaseL_apply_ae ι 0 T (piecewiseConstLp hT (hN n) (uSeq n)),
        coeFn_piecewiseConstLp hT (hN n) (uSeq n)] with t h1 h2 h3
      rw [h1, h2, h3, map_sum ι, map_sum ι.gelfandDual]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases htk : t ∈ timeCell T (N n) k
      · rw [Set.indicator_of_mem htk, Set.indicator_of_mem htk, hhSeq_succ]
      · rw [Set.indicator_of_notMem htk, Set.indicator_of_notMem htk, map_zero, map_zero]
  have hw_weak : Tendsto (fun n ↦ toWeakSpace ℝ (Lp (StrongDual ℝ V) 2 μ_T)
      (piecewiseConstLp hT (hN n) (fun k ↦ ι.gelfandDual (hSeq n k)))) atTop
      (𝓝 (toWeakSpace ℝ (Lp (StrongDual ℝ V) 2 μ_T) JuVal)) := by
    simpa only [JuVal, ← hw_const] using
      tendsto_toWeakSpace_clm (ContinuousLinearMap.evolutionBaseL ι 0 T) hu
  have hw₀' : Tendsto (fun n ↦ ι.gelfandDual (hSeq n 0)) atTop (𝓝 (ι.gelfandDual h_in)) := by
    simpa only [Function.comp_def, hhSeq0] using (ι.gelfandDual.continuous.tendsto h_in).comp hh₀
  have hdu_bdd' : ∀ n,
      ‖piecewiseConstLp hT (hN n) (discreteBackwardDiff T (N n)
        (fun k ↦ ι.gelfandDual (hSeq n k)))‖ ≤ M_dt := fun n ↦ by
    simpa only [discreteBackwardDiff_comp] using hdu_bdd n
  have hdu' : Tendsto (fun n ↦ toWeakSpace ℝ (Lp (StrongDual ℝ V) 2 μ_T)
      (piecewiseConstLp hT (hN n) (discreteBackwardDiff T (N n)
        (fun k ↦ ι.gelfandDual (hSeq n k))))) atTop
      (𝓝 (toWeakSpace ℝ (Lp (StrongDual ℝ V) 2 μ_T) χ)) := by
    simpa only [discreteBackwardDiff_comp] using hdu
  obtain ⟨hae, hderiv⟩ := rothe_ae_eq_add_intervalIntegral_and_hasWeakLineDerivOn
    (F := StrongDual ℝ V) hT hN hτ hw₀' hw_weak hdu_bdd' hdu'
  have hJcoe := ContinuousLinearMap.evolutionBaseL_apply_ae ι 0 T uVal
  exact ⟨(EventuallyEq.of_eq (funext fun t ↦ by rw [hval])).symm.trans
    (EventuallyEq.trans (EventuallyEq.symm hJcoe) hae), hderiv.congr_ae hJcoe⟩

private lemma evolutionSpace_toContinuousMap_zero_eq_abstract {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (ι : V →L[ℝ] H) (val : V → H)
    (hval : ∀ v, ι v = val v) (hinj : Function.Injective ι.gelfandDual) {T : ℝ} (hT : 0 < T)
    (uEvo : EvolutionSpace ι 0 T) (u_in : H)
    (hprim : (fun t ↦ ι.gelfandDual (val (EvolutionSpace.value uEvo t))) =ᵐ[volume.restrict
        (Ioo 0 T)]
      fun t ↦ ι.gelfandDual u_in + ∫ s in (0 : ℝ)..t, EvolutionSpace.timeDeriv uEvo s) :
    EvolutionSpace.toContinuousMap hT uEvo ⟨0, left_mem_Icc.mpr hT.le⟩ = u_in := by
  let ξ : ℝ → StrongDual ℝ V :=
    fun t ↦ ι.gelfandDual (EvolutionSpace.toContinuousMap hT uEvo (projIcc 0 T hT.le t))
  have hξ_cont : ContinuousOn ξ (Icc 0 T) := (ι.gelfandDual.lipschitzWith.continuous.comp
    ((EvolutionSpace.toContinuousMap hT uEvo).continuous.comp continuous_projIcc)).continuousOn
  have hξ_ae : (fun t ↦ ι.gelfandDual (ι (EvolutionSpace.value uEvo t))) =ᵐ[volume.restrict
      (Ioo 0 T)] ξ := (EvolutionSpace.value_ae_eq_toContinuousMap hT uEvo).fun_comp ι.gelfandDual
  have : (ae (volume.restrict (Ioo 0 T))).NeBot := ae_restrict_neBot.mpr
    (by rw [Real.volume_Ioo]; exact ne_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr hT)))
  have hprim' : (fun t ↦ ι.gelfandDual (ι (EvolutionSpace.value uEvo t))) =ᵐ[volume.restrict
      (Ioo 0 T)]
      fun t ↦ ι.gelfandDual u_in + ∫ s in (0 : ℝ)..t, EvolutionSpace.timeDeriv uEvo s :=
    (EventuallyEq.of_eq (funext fun t ↦ by rw [hval])).trans hprim
  obtain ⟨t, ht_mem, ht_eq⟩ :=
    ((ae_restrict_mem measurableSet_Ioo).and (hξ_ae.symm.trans hprim')).exists
  have hftc := (EvolutionSpace.hasWeakLineDerivOn uEvo).integral_eq_sub (integrableOn_Ioo_of_lp _)
    hξ_cont hξ_ae (left_mem_Icc.mpr hT.le) (Ioo_subset_Icc_self ht_mem)
  have h0 : ξ 0 = ι.gelfandDual u_in := add_left_cancel (a := ξ t - ξ 0)
    ((sub_add_cancel _ _).trans ((ht_eq.trans (congrArg (ι.gelfandDual u_in + ·) hftc)).trans
      (add_comm _ _)))
  dsimp only [ξ] at h0; rw [projIcc_of_mem hT.le (left_mem_Icc.mpr hT.le)] at h0
  exact hinj h0

private lemma exists_evolutionSpace_of_rothe_abstract {V H : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (ι : V →L[ℝ] H) (val : V → H) (hval : ∀ v, ι v = val v)
    (hinj : Function.Injective ι.gelfandDual)
    {T : ℝ} (hT : 0 < T) {N : ℕ → ℕ} (hN : ∀ n, 0 < N n)
    (hτ : Tendsto (fun n ↦ T / (N n : ℝ)) atTop (𝓝 0)) {h₀ : ℕ → H} {h_in : H}
    {uSeq : ℕ → ℕ → V} (hSeq : ℕ → ℕ → H) (hhSeq0 : ∀ n, hSeq n 0 = h₀ n)
    (hhSeq_succ : ∀ n k, hSeq n (k + 1) = ι (uSeq n (k + 1)))
    {uVal : Lp V 2 (volume.restrict (Ioo 0 T))}
    {χ : Lp (StrongDual ℝ V) 2 (volume.restrict (Ioo 0 T))} {M_dt : ℝ}
    (hh₀ : Tendsto h₀ atTop (𝓝 h_in))
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ (Lp V 2 (volume.restrict (Ioo 0 T)))
      (piecewiseConstLp hT (hN n) (uSeq n))) atTop
      (𝓝 (toWeakSpace ℝ (Lp V 2 (volume.restrict (Ioo 0 T))) uVal)))
    (hdu_bdd : ∀ n, ‖piecewiseConstLp hT (hN n) (fun k ↦ ι.gelfandDual
      (discreteBackwardDiff T (N n) (hSeq n) k))‖ ≤ M_dt)
    (hdu : Tendsto (fun n ↦ toWeakSpace ℝ (Lp (StrongDual ℝ V) 2 (volume.restrict (Ioo 0 T)))
      (piecewiseConstLp hT (hN n) (fun k ↦ ι.gelfandDual
        (discreteBackwardDiff T (N n) (hSeq n) k)))) atTop
      (𝓝 (toWeakSpace ℝ (Lp (StrongDual ℝ V) 2 (volume.restrict (Ioo 0 T))) χ))) :
    ∃ uEvo : EvolutionSpace ι 0 T,
      EvolutionSpace.value uEvo = uVal ∧ EvolutionSpace.timeDeriv uEvo = χ ∧
      EvolutionSpace.toContinuousMap hT uEvo ⟨0, left_mem_Icc.mpr hT.le⟩ = h_in ∧
      ((fun t ↦ ι.gelfandDual (val (uVal t))) =ᵐ[volume.restrict (Ioo 0 T)]
        fun t ↦ ι.gelfandDual h_in + ∫ s in (0 : ℝ)..t, χ s) := by
  obtain ⟨hprim, hderiv⟩ := gelfandDual_ae_eq_and_hasWeakLineDerivOn_of_rothe_abstract
    ι val hval hT hN hτ hSeq hhSeq0 hhSeq_succ hh₀ hu hdu_bdd hdu
  let uEvo := EvolutionSpace.mk uVal χ hderiv
  exact ⟨uEvo, EvolutionSpace.value_mk _ _ _, EvolutionSpace.timeDeriv_mk _ _ _,
    evolutionSpace_toContinuousMap_zero_eq_abstract ι val hval hinj hT uEvo h_in
      (by simpa only [uEvo, EvolutionSpace.value_mk, EvolutionSpace.timeDeriv_mk] using hprim),
    hprim⟩

section SobolevTrace
variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {Ω : Opens E}

/-- Identifies the weak Rothe limit `(uVal, χ)` as a weak time derivative in `(H¹(Ω))'` with
Bochner primitive starting at `u_in`. -/
theorem gelfandDual_ae_eq_and_hasWeakLineDerivOn_of_rothe {T : ℝ} (hT : 0 < T) {N : ℕ → ℕ}
    (hN : ∀ n, 0 < N n) (hτ : Tendsto (fun n ↦ T / (N n : ℝ)) atTop (𝓝 0))
    {u₀ : ℕ → Lp ℝ 2 (volume.restrict (Ω : Set E))} {u_in : Lp ℝ 2 (volume.restrict (Ω : Set E))}
    {uSeq : ℕ → ℕ → W1p volume Ω 2} {uVal : Lp (W1p volume Ω 2) 2 (volume.restrict (Ioo 0 T))}
    {χ : Lp (StrongDual ℝ (W1p volume Ω 2)) 2 (volume.restrict (Ioo 0 T))} {M_dt : ℝ}
    (hu₀ : Tendsto u₀ atTop (𝓝 u_in))
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ (Lp (W1p volume Ω 2) 2 (volume.restrict (Ioo 0 T)))
      (piecewiseConstLp hT (hN n) (uSeq n))) atTop
      (𝓝 (toWeakSpace ℝ (Lp (W1p volume Ω 2) 2 (volume.restrict (Ioo 0 T))) uVal)))
    (hdu_bdd : ∀ n, ‖piecewiseConstLp hT (hN n) (fun k ↦ (W1p.valueL (mu := volume) (Omega := Ω)
      (p := 2)).gelfandDual (discreteBackwardDiff T (N n) (uValSeq Ω (u₀ n) (uSeq n)) k))‖ ≤ M_dt)
    (hdu : Tendsto (fun n ↦ toWeakSpace ℝ (Lp (StrongDual ℝ (W1p volume Ω 2)) 2
      (volume.restrict (Ioo 0 T))) (piecewiseConstLp hT (hN n) (fun k ↦ (W1p.valueL (mu := volume)
        (Omega := Ω) (p := 2)).gelfandDual
          (discreteBackwardDiff T (N n) (uValSeq Ω (u₀ n) (uSeq n)) k)))) atTop
      (𝓝 (toWeakSpace ℝ (Lp (StrongDual ℝ (W1p volume Ω 2)) 2 (volume.restrict (Ioo 0 T))) χ))) :
    ((fun t ↦ (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).gelfandDual
        (W1p.value (uVal t))) =ᵐ[volume.restrict (Ioo 0 T)] fun t ↦ (W1p.valueL (mu := volume)
          (Omega := Ω) (p := 2)).gelfandDual u_in + ∫ s in (0 : ℝ)..t, χ s) ∧
    HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ (fun t ↦ (W1p.valueL (mu := volume)
      (Omega := Ω) (p := 2)).gelfandDual
        (W1p.valueL (mu := volume) (Omega := Ω) (p := 2) (uVal t))) χ 1 :=
  gelfandDual_ae_eq_and_hasWeakLineDerivOn_of_rothe_abstract
    (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)) W1p.value (fun _ ↦ W1p.valueL_apply _)
    hT hN hτ (fun n ↦ uValSeq Ω (u₀ n) (uSeq n)) (fun n ↦ uValSeq_zero Ω _ _)
    (fun n k ↦ by rw [uValSeq_succ, W1p.valueL_apply]) hu₀ hu hdu_bdd hdu

/-- Identifies `EvolutionSpace.toContinuousMap` at `t = 0` from the dual Bochner-primitive identity
in `(H¹(Ω))'`. -/
theorem evolutionSpace_toContinuousMap_zero_eq {T : ℝ} (hT : 0 < T)
    (uEvo : EvolutionSpace (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)) 0 T)
    (u_in : Lp ℝ 2 (volume.restrict (Ω : Set E)))
    (hprim : (fun t ↦ (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).gelfandDual
        (W1p.value (EvolutionSpace.value uEvo t))) =ᵐ[volume.restrict (Ioo 0 T)] fun t ↦
      (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).gelfandDual u_in +
        ∫ s in (0 : ℝ)..t, EvolutionSpace.timeDeriv uEvo s) :
    EvolutionSpace.toContinuousMap hT uEvo ⟨0, left_mem_Icc.mpr hT.le⟩ = u_in :=
  evolutionSpace_toContinuousMap_zero_eq_abstract
    (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)) W1p.value (fun _ ↦ W1p.valueL_apply _)
    (injective_w1p_valueL_gelfandDual Ω) hT uEvo u_in hprim

/-- Packages Rothe weak limits `(uVal, χ)` into `uEvo : EvolutionSpace W1p.valueL 0 T` with initial
trace `toContinuousMap hT uEvo 0 = u_in` and Bochner-primitive identity in `(H¹(Ω))'`. -/
theorem exists_evolutionSpace_of_rothe {T : ℝ} (hT : 0 < T) {N : ℕ → ℕ} (hN : ∀ n, 0 < N n)
    (hτ : Tendsto (fun n ↦ T / (N n : ℝ)) atTop (𝓝 0))
    {u₀ : ℕ → Lp ℝ 2 (volume.restrict (Ω : Set E))} {u_in : Lp ℝ 2 (volume.restrict (Ω : Set E))}
    {uSeq : ℕ → ℕ → W1p volume Ω 2} {uVal : Lp (W1p volume Ω 2) 2 (volume.restrict (Ioo 0 T))}
    {χ : Lp (StrongDual ℝ (W1p volume Ω 2)) 2 (volume.restrict (Ioo 0 T))} {M_dt : ℝ}
    (hu₀ : Tendsto u₀ atTop (𝓝 u_in))
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ (Lp (W1p volume Ω 2) 2 (volume.restrict (Ioo 0 T)))
      (piecewiseConstLp hT (hN n) (uSeq n))) atTop
      (𝓝 (toWeakSpace ℝ (Lp (W1p volume Ω 2) 2 (volume.restrict (Ioo 0 T))) uVal)))
    (hdu_bdd : ∀ n, ‖piecewiseConstLp hT (hN n) (fun k ↦ (W1p.valueL (mu := volume) (Omega := Ω)
      (p := 2)).gelfandDual (discreteBackwardDiff T (N n) (uValSeq Ω (u₀ n) (uSeq n)) k))‖ ≤ M_dt)
    (hdu : Tendsto (fun n ↦ toWeakSpace ℝ (Lp (StrongDual ℝ (W1p volume Ω 2)) 2
      (volume.restrict (Ioo 0 T))) (piecewiseConstLp hT (hN n) (fun k ↦ (W1p.valueL (mu := volume)
        (Omega := Ω) (p := 2)).gelfandDual
          (discreteBackwardDiff T (N n) (uValSeq Ω (u₀ n) (uSeq n)) k)))) atTop
      (𝓝 (toWeakSpace ℝ (Lp (StrongDual ℝ (W1p volume Ω 2)) 2 (volume.restrict (Ioo 0 T))) χ))) :
    ∃ uEvo : EvolutionSpace (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)) 0 T,
      EvolutionSpace.value uEvo = uVal ∧ EvolutionSpace.timeDeriv uEvo = χ ∧
      EvolutionSpace.toContinuousMap hT uEvo ⟨0, left_mem_Icc.mpr hT.le⟩ = u_in ∧
      ((fun t ↦ (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).gelfandDual
          (W1p.value (uVal t))) =ᵐ[volume.restrict (Ioo 0 T)] fun t ↦ (W1p.valueL (mu := volume)
            (Omega := Ω) (p := 2)).gelfandDual u_in + ∫ s in (0 : ℝ)..t, χ s) :=
  exists_evolutionSpace_of_rothe_abstract
    (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)) W1p.value (fun _ ↦ W1p.valueL_apply _)
    (injective_w1p_valueL_gelfandDual Ω) hT hN hτ
    (fun n ↦ uValSeq Ω (u₀ n) (uSeq n)) (fun n ↦ uValSeq_zero Ω _ _)
    (fun n k ↦ by rw [uValSeq_succ, W1p.valueL_apply]) hu₀ hu hdu_bdd hdu
end SobolevTrace
end EvolutionTrace

section WeakStrongFlux
/-- Strong convergence in Bochner `L²(μ_T; L²(μ_Ω))` preserves a.e. bounds `|a n t x| ≤ C`. -/
theorem ae_abs_le_of_tendsto_bochner_lp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ_T : Measure α} {μ_Ω : Measure β} {a : ℕ → Lp (Lp ℝ 2 μ_Ω) 2 μ_T}
    {a₀ : Lp (Lp ℝ 2 μ_Ω) 2 μ_T} {C : ℝ} (hlim : Tendsto a atTop (𝓝 a₀))
    (ha : ∀ n, ∀ᵐ t ∂μ_T, ∀ᵐ x ∂μ_Ω, |a n t x| ≤ C) : ∀ᵐ t ∂μ_T, ∀ᵐ x ∂μ_Ω, |a₀ t x| ≤ C := by
  obtain ⟨φ, _, hφ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  filter_upwards [hφ_ae, ae_all_iff.mpr fun k ↦ ha (φ k)] with t ht htk
  obtain ⟨ψ, _, hψ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  filter_upwards [hψ_ae, ae_all_iff.mpr fun j ↦ htk (ψ j)] with x hx hxj
  exact le_of_tendsto hx.abs (Eventually.of_forall hxj)

/-- Strong convergence in `L²(0, T; L²(Ω))` preserves `InAdmissibleBox Ω` at a.e. `t ∈ (0, T)`. -/
theorem ae_inAdmissibleBox_of_tendsto_bochner_lp {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {Ω : Opens E} {T : ℝ}
    {u m : ℕ → Lp (Lp ℝ 2 (volume.restrict (Ω : Set E))) 2 (volume.restrict (Ioo 0 T))}
    {u₀ m₀ : Lp (Lp ℝ 2 (volume.restrict (Ω : Set E))) 2 (volume.restrict (Ioo 0 T))}
    (hu : Tendsto u atTop (𝓝 u₀)) (hm : Tendsto m atTop (𝓝 m₀))
    (hbox : ∀ n, ∀ᵐ t ∂volume.restrict (Ioo 0 T), InAdmissibleBox Ω (u n t) (m n t)) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), InAdmissibleBox Ω (u₀ t) (m₀ t) := by
  obtain ⟨φ₁, hφ₁_mono, hφ₁_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hu).exists_seq_tendsto_ae
  obtain ⟨φ₂, hφ₂_mono, hφ₂_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hm.comp hφ₁_mono.tendsto_atTop)).exists_seq_tendsto_ae
  filter_upwards [hφ₁_ae, hφ₂_ae, ae_all_iff.mpr fun k ↦ hbox (φ₁ (φ₂ k))] with t htu htm htk
  rw [← mem_admissibleSet_iff Ω (u₀ t, m₀ t)]
  exact (isClosed_admissibleSet Ω).mem_of_tendsto
    ((htu.comp hφ₂_mono.tendsto_atTop).prodMk_nhds htm)
    (Eventually.of_forall fun k ↦ (mem_admissibleSet_iff Ω _).mpr (htk k))

private lemma tendsto_lp_of_tendsto_ae_of_le {α G : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup G] {g : ℕ → Lp G 2 μ} {g₀ : Lp G 2 μ} {B : α → ℝ}
    (hB : Integrable (fun x ↦ B x ^ 2) μ) (hb : ∀ k, ∀ᵐ x ∂μ, ‖g k x - g₀ x‖ ≤ B x)
    (hae : ∀ᵐ x ∂μ, Tendsto (fun k ↦ g k x) atTop (𝓝 (g₀ x))) : Tendsto g atTop (𝓝 g₀) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun k ↦ ‖g k - g₀‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [← Lp.integral_norm_sq_eq_norm_sq]
    refine (integral_zero α ℝ) ▸ tendsto_integral_of_dominated_convergence (fun x ↦ B x ^ 2)
      (fun k ↦ (continuous_pow 2).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable (g k - g₀)).norm) hB
      (fun k ↦ by
        filter_upwards [Lp.coeFn_sub (g k) g₀, hb k] with x hsub hbk
        rw [Real.norm_of_nonneg (sq_nonneg _), hsub, Pi.sub_apply]
        exact pow_le_pow_left₀ (norm_nonneg _) hbk 2)
      (by
        filter_upwards [ae_all_iff.mpr fun k ↦ Lp.coeFn_sub (g k) g₀, hae] with x hsub hx
        simpa only [Function.comp_def, hsub, Pi.sub_apply, sub_self, norm_zero,
          zero_pow two_ne_zero] using (hx.sub_const (g₀ x)).norm.pow 2)
  simpa only [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt

section ClampHelpers
variable {β F : Type*} [MeasurableSpace β] {ν : Measure β} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {C : ℝ}
private def clampTo (C r : ℝ) : ℝ := max (-C) (min r C)
private lemma abs_clampTo_le (hC : 0 ≤ C) (r : ℝ) : |clampTo C r| ≤ C :=
  abs_le.mpr ⟨le_max_left _ _, max_le (neg_le_self hC) (min_le_right _ _)⟩
private lemma memLp_clampTo_smul (hC : 0 ≤ C) (f : Lp ℝ 2 ν) (ψ : Lp F 2 ν) :
    MemLp (fun x ↦ clampTo C (f x) • ψ x) 2 ν :=
  MemLp.of_le_mul (Lp.memLp ψ) (((continuous_const.max (continuous_id.min
    continuous_const)).comp_aestronglyMeasurable (Lp.aestronglyMeasurable f)).smul
      (Lp.aestronglyMeasurable ψ)) (Eventually.of_forall fun x ↦ by
        rw [norm_smul, Real.norm_eq_abs]; gcongr; exact abs_clampTo_le hC _)
private def clampSmulLp (hC : 0 ≤ C) (p : Lp ℝ 2 ν × Lp F 2 ν) : Lp F 2 ν :=
  (memLp_clampTo_smul hC p.1 p.2).toLp (fun x ↦ clampTo C (p.1 x) • p.2 x)
private lemma coeFn_clampSmulLp (hC : 0 ≤ C) (f : Lp ℝ 2 ν) (ψ : Lp F 2 ν) :
    (clampSmulLp hC (f, ψ) : β → F) =ᵐ[ν] fun x ↦ clampTo C (f x) • ψ x :=
  (memLp_clampTo_smul hC f ψ).coeFn_toLp
private lemma norm_clampSmulLp_le (hC : 0 ≤ C) (f : Lp ℝ 2 ν) (ψ : Lp F 2 ν) :
    ‖clampSmulLp hC (f, ψ)‖ ≤ C * ‖ψ‖ := by
  simpa only [zero_mul, zero_add] using Lp.norm_le_add_of_ae_norm_le (g := ψ) (h := ψ) le_rfl hC <|
    (coeFn_clampSmulLp hC f ψ).mono fun x hx ↦ by
      rw [hx, norm_smul, Real.norm_eq_abs, zero_mul, zero_add]; gcongr; exact abs_clampTo_le hC _
private lemma continuous_clampSmulLp_left (hC : 0 ≤ C) (ψ : Lp F 2 ν) :
    Continuous (fun f : Lp ℝ 2 ν ↦ clampSmulLp hC (f, ψ)) := by
  refine SeqContinuous.continuous fun f f₀ hf ↦ tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨ms, _, hae⟩ := (tendstoInMeasure_of_tendsto_Lp (hf.comp hns)).exists_seq_tendsto_ae
  refine ⟨ms, tendsto_lp_of_tendsto_ae_of_le (B := fun x ↦ (2 * C) * ‖ψ x‖)
    (by convert (Lp.memLp ψ).norm.integrable_sq.const_mul ((2 * C) ^ 2) using 2; ring)
    (fun k ↦ ?_) ?_⟩
  · filter_upwards [coeFn_clampSmulLp hC (f (ns (ms k))) ψ, coeFn_clampSmulLp hC f₀ ψ] with x h1 h2
    dsimp only [Function.comp_def]; rw [h1, h2, ← sub_smul, norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ((abs_sub _ _).trans ?_) (norm_nonneg _)
    linarith [abs_clampTo_le hC (f (ns (ms k)) x), abs_clampTo_le hC (f₀ x)]
  · filter_upwards [ae_all_iff.mpr fun k ↦ coeFn_clampSmulLp hC (f (ns (ms k))) ψ,
      coeFn_clampSmulLp hC f₀ ψ, hae] with x h1 h2 hx
    have hc : Continuous (clampTo C) := continuous_const.max (continuous_id.min continuous_const)
    simpa only [Function.comp_def, h1, h2] using ((hc.tendsto (f₀ x)).comp hx).smul_const (ψ x)
private lemma continuous_clampSmulLp (hC : 0 ≤ C) : Continuous (clampSmulLp (ν := ν) (F := F) hC) :=
  SeqContinuous.continuous fun p p₀ hp ↦ tendsto_iff_norm_sub_tendsto_zero.mpr <| by
    have h1 : Tendsto (fun n ↦ C * ‖(p n).2 - p₀.2‖) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_def] using (tendsto_iff_norm_sub_tendsto_zero.mp
        ((continuous_snd.tendsto p₀).comp hp)).const_mul C
    have h2 := tendsto_iff_norm_sub_tendsto_zero.mp
      (((continuous_clampSmulLp_left hC p₀.2).tendsto p₀.1).comp
        ((continuous_fst.tendsto p₀).comp hp))
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (norm_sub_le_norm_sub_add_norm_sub _
      (clampSmulLp hC ((p n).1, p₀.2)) _).trans (add_le_add ?_ le_rfl)) (by simpa using h1.add h2)
    simpa only [zero_mul, zero_add] using Lp.norm_le_add_of_ae_norm_le (g := (p n).2)
      (h := (p n).2 - p₀.2) le_rfl hC <| by
        filter_upwards [Lp.coeFn_sub (clampSmulLp hC (p n)) (clampSmulLp hC ((p n).1, p₀.2)),
          coeFn_clampSmulLp hC (p n).1 (p n).2, coeFn_clampSmulLp hC (p n).1 p₀.2,
          Lp.coeFn_sub (p n).2 p₀.2] with x hsub h1 h2 hsubψ
        dsimp only [Function.comp_def]
        rw [hsub, Pi.sub_apply, h1, h2, ← smul_sub, ← Pi.sub_apply, ← hsubψ, norm_smul,
          Real.norm_eq_abs, zero_mul, zero_add]
        exact mul_le_mul_of_nonneg_right (abs_clampTo_le hC ((p n).1 x)) (norm_nonneg _)
end ClampHelpers

/-- **Weak-strong inner-product convergence for cross-diffusion fluxes.** -/
theorem tendsto_integral_inner_smul_of_tendsto_lp_of_tendsto_toWeakSpace
    {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E] {Ω : Opens E} {T : ℝ}
    {a : ℕ → Lp (Lp ℝ 2 (volume.restrict (Ω : Set E))) 2 (volume.restrict (Ioo 0 T))}
    {a₀ : Lp (Lp ℝ 2 (volume.restrict (Ω : Set E))) 2 (volume.restrict (Ioo 0 T))}
    {G : ℕ → Lp (Lp E 2 (volume.restrict (Ω : Set E))) 2 (volume.restrict (Ioo 0 T))}
    {G₀ : Lp (Lp E 2 (volume.restrict (Ω : Set E))) 2 (volume.restrict (Ioo 0 T))}
    {C M : ℝ} (ha_lim : Tendsto a atTop (𝓝 a₀))
    (ha : ∀ n, ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x ∂volume.restrict (Ω : Set E), |a n t x| ≤ C)
    (hG_bdd : ∀ n, ‖G n‖ ≤ M)
    (hG_weak : Tendsto (fun n ↦ toWeakSpace ℝ
      (Lp (Lp E 2 (volume.restrict (Ω : Set E))) 2 (volume.restrict (Ioo 0 T))) (G n)) atTop
      (𝓝 (toWeakSpace ℝ
        (Lp (Lp E 2 (volume.restrict (Ω : Set E))) 2 (volume.restrict (Ioo 0 T))) G₀)))
    (Ψ : Lp (Lp E 2 (volume.restrict (Ω : Set E))) 2 (volume.restrict (Ioo 0 T))) :
    Tendsto (fun n ↦ ∫ t in Ioo 0 T, ∫ x in (Ω : Set E), ⟪a n t x • G n t x, Ψ t x⟫_ℝ) atTop
      (𝓝 (∫ t in Ioo 0 T, ∫ x in (Ω : Set E), ⟪a₀ t x • G₀ t x, Ψ t x⟫_ℝ)) := by
  let μ_Ω := volume.restrict (Ω : Set E); let μ_T := volume.restrict (Ioo 0 T)
  have hC' : 0 ≤ max C 0 := le_max_right C 0
  have ha' : ∀ n, ∀ᵐ t ∂μ_T, ∀ᵐ x ∂μ_Ω, |a n t x| ≤ max C 0 :=
    fun n ↦ (ha n).mono fun _ ht ↦ ht.mono fun _ hx ↦ hx.trans (le_max_left C 0)
  have ha₀' := ae_abs_le_of_tendsto_bochner_lp ha_lim ha'
  have hmem : ∀ b : Lp (Lp ℝ 2 μ_Ω) 2 μ_T, MemLp (fun t ↦ clampSmulLp hC' (b t, Ψ t)) 2 μ_T :=
    fun b ↦ MemLp.of_le_mul (Lp.memLp Ψ) ((continuous_clampSmulLp hC').comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable b).prodMk (Lp.aestronglyMeasurable Ψ)))
      (Eventually.of_forall fun t ↦ norm_clampSmulLp_le hC' (b t) (Ψ t))
  let Φ₀ := (hmem a₀).toLp (fun t ↦ clampSmulLp hC' (a₀ t, Ψ t))
  have hΦ_lim : Tendsto (fun n ↦ (hmem (a n)).toLp (fun t ↦ clampSmulLp hC' (a n t, Ψ t)))
      atTop (𝓝 Φ₀) := by
    refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
    obtain ⟨ms, _, hae⟩ := (tendstoInMeasure_of_tendsto_Lp (ha_lim.comp hns)).exists_seq_tendsto_ae
    refine ⟨ms, tendsto_lp_of_tendsto_ae_of_le (B := fun t ↦ (2 * max C 0) * ‖Ψ t‖)
      (by convert (Lp.memLp Ψ).norm.integrable_sq.const_mul ((2 * max C 0) ^ 2) using 2; ring)
      (fun k ↦ ?_) ?_⟩
    · filter_upwards [(hmem (a (ns (ms k)))).coeFn_toLp, (hmem a₀).coeFn_toLp] with t h1 h2
      rw [h1, h2]; exact (norm_sub_le _ _).trans ((add_le_add (norm_clampSmulLp_le hC' _ _)
        (norm_clampSmulLp_le hC' _ _)).trans_eq (by ring))
    · filter_upwards [ae_all_iff.mpr fun k ↦ (hmem (a (ns (ms k)))).coeFn_toLp,
        (hmem a₀).coeFn_toLp, hae] with t h1 h2 ht
      simpa only [Φ₀, Function.comp_def, h1, h2] using
        ((continuous_clampSmulLp_left hC' (Ψ t)).tendsto (a₀ t)).comp ht
  have hpair_eq : ∀ (b : Lp (Lp ℝ 2 μ_Ω) 2 μ_T) (H : Lp (Lp E 2 μ_Ω) 2 μ_T),
      (∀ᵐ t ∂μ_T, ∀ᵐ x ∂μ_Ω, |b t x| ≤ max C 0) →
      (∫ t in Ioo 0 T, ∫ x in (Ω : Set E), ⟪b t x • H t x, Ψ t x⟫_ℝ) =
        ⟪H, (hmem b).toLp (fun t ↦ clampSmulLp hC' (b t, Ψ t))⟫_ℝ := fun b H hb ↦ by
    rw [L2.inner_def (𝕜 := ℝ)]; refine integral_congr_ae ?_
    filter_upwards [(hmem b).coeFn_toLp, hb] with t hΦt hbt
    rw [hΦt, L2.inner_def (𝕜 := ℝ)]; refine integral_congr_ae ?_
    filter_upwards [coeFn_clampSmulLp hC' (b t) (Ψ t), hbt] with x hcx hbx
    obtain ⟨h1, h2⟩ := abs_le.mp hbx
    rw [hcx, clampTo, min_eq_left h2, max_eq_right h1, real_inner_smul_left, real_inner_smul_right]
  simp_rw [fun n ↦ hpair_eq (a n) (G n) (ha' n), hpair_eq a₀ G₀ ha₀']
  have h1 : Tendsto (fun n ↦ ⟪G n, (hmem (a n)).toLp (fun t ↦ clampSmulLp hC' (a n t, Ψ t)) -
      Φ₀⟫_ℝ) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]; simp only [sub_zero, Real.norm_eq_abs]
    have hM_nn : 0 ≤ M := (norm_nonneg (G 0)).trans (hG_bdd 0)
    refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun n ↦ (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hG_bdd n) (norm_nonneg _)))
      (by simpa only [mul_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp hΦ_lim).const_mul M)
  have h2 : Tendsto (fun n ↦ ⟪G n, Φ₀⟫_ℝ) atTop (𝓝 ⟪G₀, Φ₀⟫_ℝ) := by
    simpa only [real_inner_comm Φ₀, innerSL_apply_apply] using
      tendsto_apply_of_tendsto_toWeakSpace hG_weak (innerSL ℝ Φ₀)
  simpa only [inner_sub_right, sub_add_cancel, zero_add] using h1.add h2
end WeakStrongFlux

end Papers.arxiv_2407_11228
end
