module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Edith J. Zhang, James Scott, Qiang Du, Mason A. Porter,
"Ginzburg--Landau Functionals in the Large-Graph Limit", arXiv:2408.00422 (v8),
https://arxiv.org/abs/2408.00422. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.CalculusOfVariations.FilterGamma
public import Papers.arxiv_2408_00422.Defs

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Limit (1): Graph Ginzburg–Landau to Graph Total Variation as `ε → 0⁺`

This module formalizes the fixed-graph singular perturbation limit `GL^{W_n}_ε → TV^{W_n}` as
`ε → 0⁺` on a finite weighted graph with `n > 0` nodes and nonnegative edge weights
`A : Fin n → Fin n → ℝ`, corresponding to Section 5.1 of Zhang–Scott–Du–Porter
(`arXiv:2408.00422v8`).

## Main declarations

* `Papers.arxiv_2408_00422.graphGLEreal`: extended-real graph Ginzburg–Landau functional
  `GL^{W_n}_ε` on `Fin n → ℝ` (equal to `(graphGL n A ε u : EReal)`).
* `Papers.arxiv_2408_00422.graphTVScaled`: extended-real graph total variation functional with
  factor `2 / n²` on binary functions `Fin n → {-1, 1}` and `⊤` elsewhere, matching both the
  exact `Γ`-limit of `graphGLEreal` and the step-graphon evaluation of `TV^W`.
* `Papers.arxiv_2408_00422.tendstoGammaFilter_graphGL_to_graphTVScaled`: filter-indexed
  `Γ`-convergence of `graphGLEreal n A ε` to `graphTVScaled n A` along `𝓝[>] (0 : ℝ)`.
* `Papers.arxiv_2408_00422.tendstoGamma_graphGL_to_graphTVScaled`: sequential `Γ`-convergence of
  `graphGLEreal n A (ε k)` to `graphTVScaled n A` for any positive sequence `ε k → 0`.
* `Papers.arxiv_2408_00422.graphGL_gammaLimit_ne_unscaled_graphTV`: concrete counterexample on the
  2-node complete graph showing that the `Γ`-limit value `graphTVScaled` differs by a factor of `2`
  from the unscaled integral formula and by `1 / 2` from the unnormalized discrete sum.
* `Papers.arxiv_2408_00422.exists_subseq_tendsto_of_graphGL_lt`: compactness of bounded-energy
  sequences of `GL^{W_n}_{ε_k}` with binary limit `u_inf : Fin n → {-1, 1}`.
* `Papers.arxiv_2408_00422.equicoercive_graphGL`: equicoercivity (`TauCeti.Equicoercive`) of
  `graphGLEreal n A (ε k)` as `ε k → 0⁺`, yielding existence of minimizers and convergence of
  infima and minimizers to `graphTVScaled n A`.

## Source correspondence

* `GL-reformatted-v8-clean-arXiv.tex`,
  `\label{line_one}` / `\label{eq: graph GL}`: `Papers.arxiv_2408_00422.graphGLEreal`.
* `GL-reformatted-v8-clean-arXiv.tex`,
  `\label{eq: graph TV discrete}` / `\label{eq: graph TV}` / `\label{eq: graphon TV}`:
  `Papers.arxiv_2408_00422.graphTVScaled`,
  `Papers.arxiv_2408_00422.graphGL_gammaLimit_ne_unscaled_graphTV`.
* `GL-reformatted-v8-clean-arXiv.tex`,
  `\label{prop: limit 1 convergence}`:
  `Papers.arxiv_2408_00422.tendstoGammaFilter_graphGL_to_graphTVScaled`,
  `Papers.arxiv_2408_00422.tendstoGamma_graphGL_to_graphTVScaled`.
* `GL-reformatted-v8-clean-arXiv.tex`,
  `\label{prop: compactness limit 1}`:
  `Papers.arxiv_2408_00422.exists_subseq_tendsto_of_graphGL_lt`,
  `Papers.arxiv_2408_00422.equicoercive_graphGL`,
  `Papers.arxiv_2408_00422.tendsto_iInf_graphGL`,
  `Papers.arxiv_2408_00422.exists_isMinOn_graphTVScaled`,
  `Papers.arxiv_2408_00422.isMinOn_graphTVScaled_of_tendsto`.

## Formalization Notes

* For binary graph functions `u : Fin n → {-1, 1}`, `|u i - u j| ∈ {0, 2}`, hence
  `(u i - u j)^2 = 2 * |u i - u j|`. Consequently, the exact `Γ`-limit of `GL^{W_n}_ε` as `ε → 0⁺`
  carries a prefactor `2 / n²` (`graphTVScaled`), matching the factor `2` in
  `\label{eq: graphon TV}`, whereas `\label{eq: graph TV}` omits the factor `2` and
  `\label{eq: graph TV discrete}` additionally omits `1 / n²`. This discrepancy is witnessed by
  `Papers.arxiv_2408_00422.graphGL_gammaLimit_ne_unscaled_graphTV`.
* In `\label{prop: compactness limit 1}`, the symbol `n` is overloaded for both the fixed graph
  size and the sequence index; we separate them as `n : ℕ` (graph size) and `k : ℕ` (sequence
  index).
-/

@[expose] public section

noncomputable section

open Filter Set Topology Finset

namespace Papers.arxiv_2408_00422

namespace TauCeti
export PaperLib.Analysis.CalculusOfVariations (TendstoGammaFilter)
end TauCeti

/-! ### Graph Ginzburg–Landau and scaled graph TV functionals -/

/-- Extended-real graph Ginzburg–Landau functional on `Fin n → ℝ` for edge weight matrix
`A : Fin n → Fin n → ℝ` and interface parameter `ε : ℝ`:
`(1 / n²) ∑_{i, j} A_{ij} (u_i - u_j)² + (1 / (ε n)) ∑_i (u_i² - 1)²`. -/
def graphGLEreal (n : ℕ) (A : Fin n → Fin n → ℝ) (ε : ℝ) (u : Fin n → ℝ) : EReal :=
  (graphGL n A ε u : EReal)

/-- Extended-real scaled graph total variation functional on `Fin n → ℝ`, equal to
`(2 / n²) ∑_{i, j} A_{ij} |u_i - u_j|` on binary functions `u : Fin n → {-1, 1}` and `⊤`
elsewhere. This is the exact `Γ`-limit of `graphGLEreal n A ε` as `ε → 0⁺`. -/
def graphTVScaled (n : ℕ) (A : Fin n → Fin n → ℝ) (u : Fin n → ℝ) : EReal :=
  ((2 : ℝ) : EReal) * graphTV n A u

/-- Definitional formula for `graphGLEreal`. -/
theorem graphGLEreal_def (n : ℕ) (A : Fin n → Fin n → ℝ) (ε : ℝ) (u : Fin n → ℝ) :
    graphGLEreal n A ε u =
      (((1 / (n : ℝ) ^ 2) * ∑ i, ∑ j, A i j * (u i - u j) ^ 2 +
        (1 / (ε * (n : ℝ))) * ∑ i, (u i ^ 2 - 1) ^ 2 : ℝ) : EReal) :=
  rfl

/-- Definitional formula for `graphTVScaled`. -/
theorem graphTVScaled_def (n : ℕ) (A : Fin n → Fin n → ℝ) (u : Fin n → ℝ) :
    graphTVScaled n A u =
      if ∀ i, u i = 1 ∨ u i = -1 then
        (((2 / (n : ℝ) ^ 2) * ∑ i, ∑ j, A i j * |u i - u j| : ℝ) : EReal)
      else ⊤ := by
  by_cases hu : IsBinaryGraphFn u
  · have hu' : ∀ i, u i = 1 ∨ u i = -1 := hu
    rw [graphTVScaled, graphTV_of_isBinary A hu, ite_eq_left_iff.mpr (fun h ↦ absurd hu' h),
      ← EReal.coe_mul]
    congr 1
    ring
  · have hu' : ¬ ∀ i, u i = 1 ∨ u i = -1 := hu
    rw [graphTVScaled, graphTV_of_not_isBinary A hu, ite_eq_right_iff.mpr (fun h ↦ absurd h hu'),
      EReal.coe_mul_top_of_pos (by norm_num)]

/-- For `0 < n` and binary `u`, `graphTVScaled n A u` agrees with `graphonTV (stepGraphonFn n A)`
evaluated at the Dirac Young measure of `stepGraphFunction n u`. -/
theorem graphTVScaled_eq_graphonTV_dirac_stepGraphFunction {n : ℕ} (hn : 0 < n)
    (A : Fin n → Fin n → ℝ) {u : Fin n → ℝ} (hu : IsBinaryGraphFn u) :
    graphTVScaled n A u =
      graphonTV (stepGraphonFn n A)
        (fun x ↦ MeasureTheory.Measure.dirac (stepGraphFunction n u x)) := by
  have hu' : ∀ i, u i = 1 ∨ u i = -1 := hu
  rw [graphTVScaled_def, ite_eq_left_iff.mpr (fun h ↦ absurd hu' h),
    graphonTV_of_isBinary (isBinaryYoungMeasure_dirac_stepGraphFunction hn hu),
    graphonFunctional_dirac, integral_stepGraphonFn_mul_comp hn A u (fun q ↦ |q.1 - q.2|)]
  congr 1
  ring

private lemma sq_sub_eq_two_mul_abs_sub {a b : ℝ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    (a - b) ^ 2 = 2 * |a - b| := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num

private lemma doubleWell_eq_zero_of_binary {n : ℕ} {u : Fin n → ℝ}
    (hu : ∀ i, u i = 1 ∨ u i = -1) :
    ∑ i : Fin n, (u i ^ 2 - 1) ^ 2 = 0 := by
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rcases hu i with h | h <;> rw [h] <;> norm_num

private lemma graphGLEreal_eq_graphTVScaled_of_binary {n : ℕ} (A : Fin n → Fin n → ℝ) (ε : ℝ)
    {u : Fin n → ℝ} (hu : ∀ i, u i = 1 ∨ u i = -1) :
    graphGLEreal n A ε u = graphTVScaled n A u := by
  rw [graphGLEreal_def, graphTVScaled_def, ite_eq_left_iff.mpr (fun h ↦ absurd hu h),
    doubleWell_eq_zero_of_binary hu]
  congr 1
  have hsum :
      ∑ i : Fin n, ∑ j : Fin n, A i j * (u i - u j) ^ 2 =
        2 * ∑ i : Fin n, ∑ j : Fin n, A i j * |u i - u j| := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sq_sub_eq_two_mul_abs_sub (hu i) (hu j)]
    ring
  rw [hsum]
  ring

private lemma dirichlet_nonneg {n : ℕ} {A : Fin n → Fin n → ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (u : Fin n → ℝ) :
    0 ≤ (1 / (n : ℝ) ^ 2) * ∑ i, ∑ j, A i j * (u i - u j) ^ 2 := by
  refine mul_nonneg (by positivity) ?_
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (hA i j) (sq_nonneg _)

private lemma doubleWell_sum_nonneg {n : ℕ} (u : Fin n → ℝ) :
    0 ≤ ∑ i : Fin n, (u i ^ 2 - 1) ^ 2 :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma continuous_graphDirichlet (n : ℕ) (A : Fin n → Fin n → ℝ) :
    Continuous (fun u : Fin n → ℝ ↦ (1 / (n : ℝ) ^ 2) * ∑ i, ∑ j, A i j * (u i - u j) ^ 2) := by
  fun_prop

private lemma continuous_graphDoubleWell (n : ℕ) :
    Continuous (fun u : Fin n → ℝ ↦ ∑ i : Fin n, (u i ^ 2 - 1) ^ 2) := by
  fun_prop

private lemma exists_doubleWell_pos_of_not_binary {n : ℕ} {u : Fin n → ℝ}
    (hu : ¬ ∀ i, u i = 1 ∨ u i = -1) :
    0 < ∑ i : Fin n, (u i ^ 2 - 1) ^ 2 := by
  push Not at hu
  obtain ⟨i₀, hi1, him1⟩ := hu
  have hne : u i₀ ^ 2 - 1 ≠ 0 := by
    intro h0
    have hsq : u i₀ ^ 2 = 1 := sub_eq_zero.1 h0
    rcases sq_eq_one_iff.1 hsq with h | h
    · exact hi1 h
    · exact him1 h
  have hpos : 0 < (u i₀ ^ 2 - 1) ^ 2 := sq_pos_of_ne_zero hne
  exact lt_of_lt_of_le hpos
    (Finset.single_le_sum (fun i _ ↦ sq_nonneg (u i ^ 2 - 1)) (Finset.mem_univ i₀))

private lemma tendsto_graphGL_atTop_of_not_binary {ι : Type*} {l : Filter ι} {n : ℕ} (hn : 0 < n)
    {A : Fin n → Fin n → ℝ} (hA : ∀ i j, 0 ≤ A i j) {ε : ι → ℝ}
    (hε_pos : ∀ᶠ k in l, 0 < ε k) (hε_lim : Tendsto ε l (𝓝 0))
    {u : Fin n → ℝ} (hu : ¬ ∀ i, u i = 1 ∨ u i = -1) {v : ι → Fin n → ℝ}
    (hv : Tendsto v l (𝓝 u)) :
    Tendsto (fun k ↦ graphGLEreal n A (ε k) (v k)) l (𝓝 ⊤) := by
  set W : (Fin n → ℝ) → ℝ := fun w ↦ ∑ i : Fin n, (w i ^ 2 - 1) ^ 2
  have hWu : 0 < W u := exists_doubleWell_pos_of_not_binary hu
  have hW_lim : Tendsto (fun k ↦ W (v k)) l (𝓝 (W u)) :=
    ((continuous_graphDoubleWell n).tendsto u).comp hv
  have hεn_pos : ∀ᶠ k in l, 0 < ε k * (n : ℝ) :=
    hε_pos.mono fun k hk ↦ mul_pos hk (Nat.cast_pos.2 hn)
  have hεn_lim : Tendsto (fun k ↦ ε k * (n : ℝ)) l (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa only [zero_mul] using hε_lim.mul_const (n : ℝ), hεn_pos⟩
  have hinv : Tendsto (fun k ↦ (ε k * (n : ℝ))⁻¹) l atTop :=
    tendsto_inv_nhdsGT_zero.comp hεn_lim
  have hpen : Tendsto (fun k ↦ (1 / (ε k * (n : ℝ))) * W (v k)) l atTop := by
    simpa only [one_div] using hinv.atTop_mul_pos hWu hW_lim
  have hreal :
      Tendsto (fun k ↦ (1 / (n : ℝ) ^ 2) * ∑ i, ∑ j, A i j * (v k i - v k j) ^ 2 +
        (1 / (ε k * (n : ℝ))) * W (v k)) l atTop :=
    tendsto_atTop_mono (fun k ↦ le_add_of_nonneg_left (dirichlet_nonneg hA (v k))) hpen
  exact EReal.tendsto_coe_nhds_top_iff.2 hreal

private lemma le_liminf_graphGL_of_binary {ι : Type*} {l : Filter ι} {n : ℕ} (hn : 0 < n)
    {A : Fin n → Fin n → ℝ} {ε : ι → ℝ} (hε_pos : ∀ᶠ k in l, 0 < ε k)
    {u : Fin n → ℝ} (hu : ∀ i, u i = 1 ∨ u i = -1) {v : ι → Fin n → ℝ}
    (hv : Tendsto v l (𝓝 u)) :
    graphTVScaled n A u ≤ liminf (fun k ↦ graphGLEreal n A (ε k) (v k)) l := by
  set D : (Fin n → ℝ) → ℝ := fun w ↦ (1 / (n : ℝ) ^ 2) * ∑ i, ∑ j, A i j * (w i - w j) ^ 2
  have hDu : (D u : EReal) = graphTVScaled n A u := by
    have h := graphGLEreal_eq_graphTVScaled_of_binary A 1 hu
    rw [graphGLEreal_def, doubleWell_eq_zero_of_binary hu, mul_zero, add_zero] at h
    exact h
  have hD_lim : Tendsto (fun k ↦ (D (v k) : EReal)) l (𝓝 (D u : EReal)) :=
    (continuous_coe_real_ereal.tendsto _).comp (((continuous_graphDirichlet n A).tendsto u).comp hv)
  have hle : ∀ᶠ k in l, (D (v k) : EReal) ≤ graphGLEreal n A (ε k) (v k) := by
    filter_upwards [hε_pos] with k hk
    rw [graphGLEreal_def]
    exact EReal.coe_le_coe_iff.2 <| le_add_of_nonneg_right <|
      mul_nonneg (one_div_nonneg.2 (mul_pos hk (Nat.cast_pos.2 hn)).le) (doubleWell_sum_nonneg _)
  rcases l.eq_or_neBot with rfl | hne
  · simp
  · rw [← hDu, ← hD_lim.liminf_eq]
    exact liminf_le_liminf hle

private lemma tendstoGammaFilter_graphGL_general {ι : Type*} {l : Filter ι} {n : ℕ} (hn : 0 < n)
    {A : Fin n → Fin n → ℝ} (hA : ∀ i j, 0 ≤ A i j) {ε : ι → ℝ}
    (hε_pos : ∀ᶠ k in l, 0 < ε k) (hε_lim : Tendsto ε l (𝓝 0)) :
    TauCeti.TendstoGammaFilter l (fun k ↦ graphGLEreal n A (ε k)) (graphTVScaled n A) := by
  refine ⟨fun u v hv ↦ ?_, fun u ↦ ?_⟩
  · by_cases hu : ∀ i, u i = 1 ∨ u i = -1
    · exact le_liminf_graphGL_of_binary hn hε_pos hu hv
    · rw [graphTVScaled_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hu)]
      have htop := tendsto_graphGL_atTop_of_not_binary hn hA hε_pos hε_lim hu hv
      rcases l.eq_or_neBot with rfl | hne
      · simp
      · rw [htop.liminf_eq]
  · refine ⟨fun _ ↦ u, tendsto_const_nhds, ?_⟩
    by_cases hu : ∀ i, u i = 1 ∨ u i = -1
    · have hconst : ∀ k, graphGLEreal n A (ε k) u = graphTVScaled n A u := fun k ↦
        graphGLEreal_eq_graphTVScaled_of_binary A (ε k) hu
      simp only [hconst]
      exact limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun _ ↦ le_rfl)
    · rw [graphTVScaled_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hu)]
      exact le_top

/-! ### Proposition 5.1: Filter and sequential `Γ`-convergence (`GL^{W_n}_ε → TV^{W_n}`) -/

/-- Filter-indexed `Γ`-convergence of the graph Ginzburg–Landau functional `graphGLEreal n A ε`
to the scaled graph total variation functional `graphTVScaled n A` as `ε → 0⁺` along
`𝓝[>] (0 : ℝ)`, for any `n > 0` and nonnegative edge weight matrix `A : Fin n → Fin n → ℝ`. -/
theorem tendstoGammaFilter_graphGL_to_graphTVScaled {n : ℕ} (hn : 0 < n)
    {A : Fin n → Fin n → ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    TauCeti.TendstoGammaFilter (𝓝[>] (0 : ℝ)) (fun ε ↦ graphGLEreal n A ε) (graphTVScaled n A) :=
  tendstoGammaFilter_graphGL_general hn hA self_mem_nhdsWithin
    (tendsto_id.mono_left nhdsWithin_le_nhds)

/-- Sequential `Γ`-convergence of the graph Ginzburg–Landau functional `graphGLEreal n A (ε k)`
to `graphTVScaled n A` for any positive sequence `ε : ℕ → ℝ` tending to `0`, on a finite weighted
graph with `n > 0` nodes and nonnegative edge weights `A`. -/
theorem tendstoGamma_graphGL_to_graphTVScaled {n : ℕ} (hn : 0 < n)
    {A : Fin n → Fin n → ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {ε : ℕ → ℝ} (hε_pos : ∀ k, 0 < ε k) (hε_lim : Tendsto ε atTop (𝓝 0)) :
    TauCeti.TendstoGamma (fun k ↦ graphGLEreal n A (ε k)) (graphTVScaled n A) :=
  (tendstoGammaFilter_graphGL_general hn hA (Eventually.of_forall hε_pos) hε_lim).tendstoGamma

/-! ### Verified counterexample for the scaling factor `2` in graph TV -/

/-- On the 2-node complete graph (`n = 2`, `A i j = 1` for `i ≠ j` and `0` on the diagonal) at the
binary function `u = ![1, -1]`, the exact `Γ`-limit `graphTVScaled 2 A u` equals `2`, whereas the
unscaled integral formula `(1 / n²) ∑_{i, j} A_{ij} |u_i - u_j|` equals `1` (missing factor `2`)
and the unnormalized discrete sum `∑_{i, j} A_{ij} |u_i - u_j|` equals `4` (missing `1 / n²` and
`2`). In particular, `graphGLEreal 2 A ε` does not `Γ`-converge to either unscaled formula. -/
theorem graphGL_gammaLimit_ne_unscaled_graphTV :
    let A : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then 0 else 1
    let u : Fin 2 → ℝ := ![1, -1]
    let unscaledIntegral : (Fin 2 → ℝ) → EReal := fun v ↦
      if ∀ i, v i = 1 ∨ v i = -1 then
        (((1 / (2 : ℝ) ^ 2) * ∑ i, ∑ j, A i j * |v i - v j| : ℝ) : EReal)
      else ⊤
    let unnormalizedSum : (Fin 2 → ℝ) → EReal := fun v ↦
      if ∀ i, v i = 1 ∨ v i = -1 then
        ((∑ i, ∑ j, A i j * |v i - v j| : ℝ) : EReal)
      else ⊤
    graphTVScaled 2 A u = (2 : EReal) ∧
      unscaledIntegral u = (1 : EReal) ∧
      unnormalizedSum u = (4 : EReal) ∧
      ¬ TauCeti.TendstoGammaFilter (𝓝[>] (0 : ℝ)) (fun ε ↦ graphGLEreal 2 A ε) unscaledIntegral ∧
      ¬ TauCeti.TendstoGammaFilter (𝓝[>] (0 : ℝ)) (fun ε ↦ graphGLEreal 2 A ε)
          unnormalizedSum := by
  intro A u unscaledIntegral unnormalizedSum
  have hA : ∀ i j : Fin 2, 0 ≤ A i j := fun i j ↦ by
    dsimp only [A]
    split_ifs <;> norm_num
  have hu : ∀ i : Fin 2, u i = 1 ∨ u i = -1 := fun i ↦ by
    fin_cases i <;> simp [u]
  have hsum : ∑ i : Fin 2, ∑ j : Fin 2, A i j * |u i - u j| = 4 := by
    simp [Fin.sum_univ_two, A, u]
    norm_num
  have hscaled : graphTVScaled 2 A u = (2 : EReal) := by
    rw [graphTVScaled_def, ite_eq_left_iff.mpr (fun h ↦ absurd hu h), hsum]
    norm_num [← EReal.coe_mul]
    rfl
  have hunscaled : unscaledIntegral u = (1 : EReal) := by
    dsimp only [unscaledIntegral]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hu h), hsum]
    norm_num
  have hunnorm : unnormalizedSum u = (4 : EReal) := by
    dsimp only [unnormalizedSum]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hu h), hsum]
    rfl
  have hgamma := tendstoGammaFilter_graphGL_to_graphTVScaled (n := 2) (by norm_num) hA
  refine ⟨hscaled, hunscaled, hunnorm, ?_, ?_⟩
  · intro h
    have heq := congrFun (hgamma.unique h) u
    rw [hscaled, hunscaled] at heq
    norm_num at heq
  · intro h
    have heq := congrFun (hgamma.unique h) u
    rw [hscaled, hunnorm] at heq
    norm_num at heq

/-! ### Proposition 5.2: Compactness and equicoercivity of `GL^{W_n}_{ε_k}` -/

private lemma sq_sub_one_sq_le_of_graphGL_le {n : ℕ} (hn : 0 < n) {A : Fin n → Fin n → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {ε : ℝ} (hε : 0 < ε) {u : Fin n → ℝ} {C : ℝ}
    (hGL : graphGLEreal n A ε u ≤ C) (i : Fin n) :
    (u i ^ 2 - 1) ^ 2 ≤ C * (ε * (n : ℝ)) := by
  rw [graphGLEreal_def, EReal.coe_le_coe_iff] at hGL
  have hpos : 0 < ε * (n : ℝ) := mul_pos hε (Nat.cast_pos.2 hn)
  have hpen : (1 / (ε * (n : ℝ))) * ∑ j : Fin n, (u j ^ 2 - 1) ^ 2 ≤ C :=
    (le_add_of_nonneg_left (dirichlet_nonneg hA u)).trans hGL
  have hsingle : (u i ^ 2 - 1) ^ 2 ≤ ∑ j : Fin n, (u j ^ 2 - 1) ^ 2 :=
    Finset.single_le_sum (fun j _ ↦ sq_nonneg (u j ^ 2 - 1)) (Finset.mem_univ i)
  have hdiv : (u i ^ 2 - 1) ^ 2 / (ε * (n : ℝ)) ≤ C := by
    calc (u i ^ 2 - 1) ^ 2 / (ε * (n : ℝ))
        = (1 / (ε * (n : ℝ))) * (u i ^ 2 - 1) ^ 2 := by ring
      _ ≤ (1 / (ε * (n : ℝ))) * ∑ j : Fin n, (u j ^ 2 - 1) ^ 2 :=
          mul_le_mul_of_nonneg_left hsingle (one_div_nonneg.2 hpos.le)
      _ ≤ C := hpen
  exact (div_le_iff₀ hpos).1 hdiv

private lemma abs_le_of_sq_sub_one_sq_le {s M : ℝ} (h : (s ^ 2 - 1) ^ 2 ≤ M) :
    |s| ≤ Real.sqrt (1 + Real.sqrt M) := by
  have h1 : s ^ 2 - 1 ≤ Real.sqrt M := by
    have habs : |s ^ 2 - 1| ≤ Real.sqrt M := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt h
    exact (le_abs_self _).trans habs
  have h2 : s ^ 2 ≤ 1 + Real.sqrt M := by linarith
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt h2

private lemma exists_upper_bound_of_tendsto_zero {ε : ℕ → ℝ} (hε_lim : Tendsto ε atTop (𝓝 0)) :
    ∃ B : ℝ, ∀ k, ε k ≤ B := by
  obtain ⟨N, hN⟩ :=
    eventually_atTop.1 (hε_lim.eventually (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one))
  let B := max 1 (∑ k ∈ Finset.range N, |ε k|)
  refine ⟨B, fun k ↦ ?_⟩
  by_cases hk : k < N
  · have hle : |ε k| ≤ ∑ j ∈ Finset.range N, |ε j| :=
      Finset.single_le_sum (fun j _ ↦ abs_nonneg (ε j)) (Finset.mem_range.2 hk)
    exact ((le_abs_self (ε k)).trans hle).trans (le_max_right _ _)
  · have hge : N ≤ k := Nat.le_of_not_lt hk
    have hlt : |ε k| < 1 := by
      simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hN k hge
    exact ((le_abs_self (ε k)).trans hlt.le).trans (le_max_left _ _)

/-- Equicoercivity of the graph Ginzburg–Landau functionals `graphGLEreal n A (ε k)` on
`Fin n → ℝ` for any `n > 0`, nonnegative edge weights `A`, and positive sequence `ε k → 0`. -/
theorem equicoercive_graphGL {n : ℕ} (hn : 0 < n) {A : Fin n → Fin n → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {ε : ℕ → ℝ} (hε_pos : ∀ k, 0 < ε k)
    (hε_lim : Tendsto ε atTop (𝓝 0)) :
    TauCeti.Equicoercive (fun k ↦ graphGLEreal n A (ε k)) := by
  rw [TauCeti.equicoercive_def]
  intro t
  obtain ⟨B, hB⟩ := exists_upper_bound_of_tendsto_zero hε_lim
  let M : ℝ := max t 0 * (B * (n : ℝ))
  let R : ℝ := Real.sqrt (1 + Real.sqrt M)
  refine ⟨Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc (-R) R),
    isCompact_univ_pi fun _ ↦ isCompact_Icc, fun k u hGL i _ ↦ ?_⟩
  have hsq : (u i ^ 2 - 1) ^ 2 ≤ M := by
    have h1 := sq_sub_one_sq_le_of_graphGL_le hn hA (hε_pos k) hGL i
    have hεn : 0 ≤ ε k * (n : ℝ) := mul_nonneg (hε_pos k).le (Nat.cast_nonneg n)
    have htM : t * (ε k * (n : ℝ)) ≤ M := by
      calc t * (ε k * (n : ℝ))
          ≤ max t 0 * (ε k * (n : ℝ)) := mul_le_mul_of_nonneg_right (le_max_left _ _) hεn
        _ ≤ max t 0 * (B * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (hB k) (Nat.cast_nonneg n)) (le_max_right _ _)
    exact h1.trans htM
  exact abs_le.1 (abs_le_of_sq_sub_one_sq_le hsq)

/-- Compactness of sublevel sets for `GL^{W_n}_{ε_k}`: if `n > 0`, `A` has nonnegative entries,
`ε k > 0` tends to `0`, and `graphGLEreal n A (ε k) (u k) < C` for all `k`, then `{u k}` has a
convergent subsequence whose limit `u_inf : Fin n → ℝ` is binary
(`∀ i, u_inf i = 1 ∨ u_inf i = -1`). -/
theorem exists_subseq_tendsto_of_graphGL_lt {n : ℕ} (hn : 0 < n)
    {A : Fin n → Fin n → ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {ε : ℕ → ℝ} (hε_pos : ∀ k, 0 < ε k) (hε_lim : Tendsto ε atTop (𝓝 0))
    {u : ℕ → Fin n → ℝ} {C : ℝ} (hGL : ∀ k, graphGLEreal n A (ε k) (u k) < C) :
    ∃ (φ : ℕ → ℕ) (u_inf : Fin n → ℝ),
      StrictMono φ ∧ (∀ i, u_inf i = 1 ∨ u_inf i = -1) ∧
        Tendsto (u ∘ φ) atTop (𝓝 u_inf) := by
  obtain ⟨K, hK, hmem⟩ :=
    (TauCeti.equicoercive_def.mp (equicoercive_graphGL hn hA hε_pos hε_lim)) C
  obtain ⟨u_inf, -, φ, hφ, hlim⟩ := hK.tendsto_subseq fun k ↦ hmem k (u k) (hGL k).le
  refine ⟨φ, u_inf, hφ, ?_, hlim⟩
  intro i
  have hcoord : Tendsto (fun k ↦ u (φ k) i) atTop (𝓝 (u_inf i)) :=
    ((continuous_apply i).tendsto u_inf).comp hlim
  have hwell_lim : Tendsto (fun k ↦ (u (φ k) i ^ 2 - 1) ^ 2) atTop (𝓝 ((u_inf i ^ 2 - 1) ^ 2)) :=
    ((hcoord.pow 2).sub tendsto_const_nhds).pow 2
  have hupper_lim : Tendsto (fun k ↦ C * (ε (φ k) * (n : ℝ))) atTop (𝓝 0) := by
    have hεφ : Tendsto (fun k ↦ ε (φ k)) atTop (𝓝 0) := hε_lim.comp hφ.tendsto_atTop
    simpa only [zero_mul, mul_zero] using (hεφ.mul_const (n : ℝ)).const_mul C
  have hwell_zero : Tendsto (fun k ↦ (u (φ k) i ^ 2 - 1) ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ sq_nonneg _)
      (fun k ↦ sq_sub_one_sq_le_of_graphGL_le hn hA (hε_pos (φ k)) (hGL (φ k)).le i)
      hupper_lim
  have hsq0 : (u_inf i ^ 2 - 1) ^ 2 = 0 := tendsto_nhds_unique hwell_lim hwell_zero
  exact sq_eq_one_iff.1 (sub_eq_zero.1 (sq_eq_zero_iff.1 hsq0))

/-- Convergence of minimum energies for `GL^{W_n}_{ε_k}`: the global infima of
`graphGLEreal n A (ε k)` converge to the global infimum of `graphTVScaled n A` as `ε k → 0⁺`. -/
theorem tendsto_iInf_graphGL {n : ℕ} (hn : 0 < n) {A : Fin n → Fin n → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {ε : ℕ → ℝ} (hε_pos : ∀ k, 0 < ε k)
    (hε_lim : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun k ↦ ⨅ u, graphGLEreal n A (ε k) u) atTop (𝓝 (⨅ u, graphTVScaled n A u)) :=
  (tendstoGamma_graphGL_to_graphTVScaled hn hA hε_pos hε_lim).tendsto_iInf
    (equicoercive_graphGL hn hA hε_pos hε_lim)

/-- Existence of a global minimizer of `graphTVScaled n A` for `n > 0` and `A ≥ 0`. -/
theorem exists_isMinOn_graphTVScaled {n : ℕ} (hn : 0 < n) {A : Fin n → Fin n → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) :
    ∃ u₀ : Fin n → ℝ, IsMinOn (graphTVScaled n A) univ u₀ :=
  (tendstoGamma_graphGL_to_graphTVScaled hn hA (ε := fun k ↦ 1 / ((k : ℝ) + 1))
    (fun k ↦ by positivity) tendsto_one_div_add_atTop_nhds_zero_nat).exists_isMinOn
    (equicoercive_graphGL hn hA (fun k ↦ by positivity) tendsto_one_div_add_atTop_nhds_zero_nat)

/-- Cluster points of global minimizers of `graphGLEreal n A (ε k)` are global minimizers of
`graphTVScaled n A`. -/
theorem isMinOn_graphTVScaled_of_tendsto {n : ℕ} (hn : 0 < n) {A : Fin n → Fin n → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {ε : ℕ → ℝ} (hε_pos : ∀ k, 0 < ε k)
    (hε_lim : Tendsto ε atTop (𝓝 0)) {u : ℕ → Fin n → ℝ}
    (hmin : ∀ k, IsMinOn (graphGLEreal n A (ε k)) univ (u k))
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {u_inf : Fin n → ℝ}
    (hlim : Tendsto (u ∘ φ) atTop (𝓝 u_inf)) :
    IsMinOn (graphTVScaled n A) univ u_inf :=
  (tendstoGamma_graphGL_to_graphTVScaled hn hA hε_pos hε_lim).isMinOn_of_tendsto hmin hφ hlim

end Papers.arxiv_2408_00422
