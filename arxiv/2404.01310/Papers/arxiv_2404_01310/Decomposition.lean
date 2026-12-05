module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Bate, "Qualitative Lipschitz to
   bi-Lipschitz decomposition", arXiv:2404.01310, https://arxiv.org/abs/2404.01310. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_01310.Defs

import PaperLib.MeasureTheory.Geometric.FiniteFiberCoarea
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import TauCeti.MeasureTheory.Covering.HausdorffDensity

/-!
# Qualitative Lipschitz to Bi-Lipschitz Decomposition

Main theorems and counterexample for David Bate's qualitative Lipschitz-to-bi-Lipschitz
decomposition (`arXiv:2404.01310`), formalized under standard Lean axioms:

1. **David-Condition Lemma (`davidCondition_lemma`, `davidCondition_lemma_of_ball_lt_top`)**:
   quantitative bi-Lipschitz lower bound `(lam - kap) * (dist x y / 4) ≤ dist (f x) (f y)` from
   `DavidCondition s lam kap xi f V S` under the sharp measure finiteness assumption on the
   overlap set (or on the `kap * r`-ball).
2. **Counterexample Without Finiteness (`exists_counterexample_unrepaired_davidCondition_lemma`)**:
   refutation of the unguarded statement without finiteness on `EuclideanSpace ℝ (Fin 2) × ℝ`
   projecting onto `EuclideanSpace ℝ (Fin 2)` at `s = 1`.
3. **Borel Restriction and Positive-Measure Image (`ae_david_hyp_restrict`,
   `hausdorffMeasure_image_pos_of_pos`)**: preservation of the almost-everywhere David density
   hypothesis under restriction to Borel subsets and positivity of `μH[s] (f '' V)`.
4. **Injective Compact-Section Extraction (`exists_measurableSet_injOn_hausdorffMeasure_pos`)**:
   extraction of a positive-measure Borel subset `V₃ ⊆ V₁` on which `f` is injective.
5. **Local Bi-Lipschitz Pieces and Global Decomposition
   (`exists_measurableSet_biLipschitzOn_hausdorffMeasure_pos`,
   `qualitative_lipschitz_bilipschitz_decomposition`,
   `qualitative_lipschitz_bilipschitz_decomposition_witness`)**: extraction of positive-measure
   bi-Lipschitz Borel pieces via closure extension, countable Borel exhaustion of `X`, and an
   intended-domain witness on `Set.Icc (-1 : ℝ) 1`.

## Main declarations

- `Papers.arxiv_2404_01310.davidCondition_lemma`,
  `Papers.arxiv_2404_01310.davidCondition_lemma_of_ball_lt_top`,
  `Papers.arxiv_2404_01310.exists_counterexample_unrepaired_davidCondition_lemma`
- `Papers.arxiv_2404_01310.ae_david_hyp_restrict`,
  `Papers.arxiv_2404_01310.hausdorffMeasure_image_pos_of_pos`,
  `Papers.arxiv_2404_01310.exists_measurableSet_injOn_hausdorffMeasure_pos`,
  `Papers.arxiv_2404_01310.exists_measurableSet_biLipschitzOn_hausdorffMeasure_pos`,
  `Papers.arxiv_2404_01310.qualitative_lipschitz_bilipschitz_decomposition`,
  `Papers.arxiv_2404_01310.qualitative_lipschitz_bilipschitz_decomposition_witness`

## Source correspondence

- David Bate, *Qualitative Lipschitz to bi-Lipschitz decomposition*, `arXiv:2404.01310`
  (`qual-bilip.tex`):
  - Lemma (lines 101–134): `davidCondition_lemma`, `davidCondition_lemma_of_ball_lt_top`,
    `exists_counterexample_unrepaired_davidCondition_lemma`.
  - Proof Step 1 (lines 137–177): `ae_david_hyp_restrict`, `hausdorffMeasure_image_pos_of_pos`.
  - Proof Step 2 (lines 179–194): `exists_measurableSet_injOn_hausdorffMeasure_pos`.
  - Proof Step 3 (lines 195–216): `exists_measurableSet_biLipschitzOn_hausdorffMeasure_pos`.
  - Theorem and Proof Step 4 (lines 71–84, 217):
    `qualitative_lipschitz_bilipschitz_decomposition`.

## Formalization Notes

- In `qual-bilip.tex` (lines 101–134, `arXiv:2404.01310`), the proof of the Lemma subtracts
  $\xi \mathcal{H}^s(B(f(x), \kappa r))$ from $\mathcal{H}^s(B(f(x), \lambda r) \cap
  B(f(y), \lambda r))$ without assuming finiteness, which is indeterminate when
  $\mathcal{H}^s(f(V \cap B(x, r)) \cap f(V \cap B(y, r))) = \infty$ and
  $\mathcal{H}^s(B(f(x), \kappa r)) = \infty$. See `README.md#formalization-notes` and
  `exists_counterexample_unrepaired_davidCondition_lemma` for the counterexample and
  `davidCondition_lemma` for the sharp repaired statement.
-/

@[expose] public section

open Filter Function MeasureTheory Measure Metric Module Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2404_01310

/-! ### The David-Condition Lemma and Counterexample Without Finiteness -/

section DavidLemma

/-- **David-Condition Lemma (Repaired).** If `f : X → Y` satisfies
`DavidCondition s lam kap xi f V S`, `x, y ∈ S`, the `kap * (dist x y / 4)`-ball at `f y` has
`μH[s]`-measure at most that at `f x`, and the overlap
`f '' (V ∩ B(x, dist x y / 4)) ∩ f '' (V ∩ B(y, dist x y / 4))` has finite `μH[s]`-measure at most
`(1 - ENNReal.ofReal xi) * μH[s] (B(f x, kap * (dist x y / 4)))`, then
`(lam - kap) * (dist x y / 4) ≤ dist (f x) (f y)`. -/
theorem davidCondition_lemma {X Y : Type*} [PseudoMetricSpace X] [MetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {s lam kap xi : ℝ}
    {f : X → Y} {V S : Set X} (hD : DavidCondition s lam kap xi f V S)
    {x y : X} (hx : x ∈ S) (hy : y ∈ S)
    (hball : μH[s] (Metric.ball (f y) (kap * (dist x y / 4))) ≤
      μH[s] (Metric.ball (f x) (kap * (dist x y / 4))))
    (hoverlap : μH[s] (f '' (V ∩ Metric.ball x (dist x y / 4)) ∩
      f '' (V ∩ Metric.ball y (dist x y / 4))) ≤
      (1 - ENNReal.ofReal xi) * μH[s] (Metric.ball (f x) (kap * (dist x y / 4))))
    (hfin : μH[s] (f '' (V ∩ Metric.ball x (dist x y / 4)) ∩
      f '' (V ∩ Metric.ball y (dist x y / 4))) < ⊤) :
    (lam - kap) * (dist x y / 4) ≤ dist (f x) (f y) := by
  rw [davidCondition_def] at hD
  obtain ⟨_, hklam, _, _, hxi1, _, hcov⟩ := hD
  rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with hd0 | hdpos
  · rw [← hd0]
    simp
  set r : ℝ := dist x y / 4
  have hr : 0 < r := by positivity
  have hrd : ENNReal.ofReal r < Metric.ediam S := by
    calc ENNReal.ofReal r < ENNReal.ofReal (dist x y) :=
          (ENNReal.ofReal_lt_ofReal_iff hdpos).2 (by dsimp [r]; linarith)
      _ = edist x y := (edist_dist x y).symm
      _ ≤ Metric.ediam S := Metric.edist_le_ediam_of_mem hx hy
  by_contra! hlt
  have hsub1 : Metric.ball (f x) (kap * r) ⊆
      Metric.ball (f x) (lam * r) ∩ Metric.ball (f y) (lam * r) := by
    intro w hw
    rw [Metric.mem_ball] at hw
    refine ⟨Metric.mem_ball.2 (hw.trans (mul_lt_mul_of_pos_right hklam hr)),
      Metric.mem_ball.2 ?_⟩
    calc dist w (f y) ≤ dist w (f x) + dist (f x) (f y) := dist_triangle w (f x) (f y)
      _ < kap * r + (lam - kap) * r := add_lt_add hw hlt
      _ = lam * r := by ring
  set O : Set Y := f '' (V ∩ Metric.ball x r) ∩ f '' (V ∩ Metric.ball y r)
  set D₁ : Set Y := Metric.ball (f x) (lam * r) \ f '' (V ∩ Metric.ball x r)
  set D₂ : Set Y := Metric.ball (f y) (lam * r) \ f '' (V ∩ Metric.ball y r)
  have hsub2 : Metric.ball (f x) (kap * r) ⊆ O ∪ (D₁ ∪ D₂) := by
    intro w hw
    obtain ⟨hwx, hwy⟩ := hsub1 hw
    by_cases hx' : w ∈ f '' (V ∩ Metric.ball x r)
    · by_cases hy' : w ∈ f '' (V ∩ Metric.ball y r)
      · exact Or.inl ⟨hx', hy'⟩
      · exact Or.inr (Or.inr ⟨hwy, hy'⟩)
    · exact Or.inr (Or.inl ⟨hwx, hx'⟩)
  set M : ℝ≥0∞ := μH[s] (Metric.ball (f x) (kap * r))
  have hM_le : M ≤ μH[s] O + (μH[s] D₁ + μH[s] D₂) := by
    refine (measure_mono hsub2).trans ((measure_union_le O (D₁ ∪ D₂)).trans ?_)
    gcongr
    exact measure_union_le D₁ D₂
  have hD₁ : μH[s] D₁ < (1 / 2 : ℝ≥0∞) * ENNReal.ofReal xi * M := hcov x hx r hr hrd
  have hD₂ : μH[s] D₂ < (1 / 2 : ℝ≥0∞) * ENNReal.ofReal xi * M :=
    (hcov y hy r hr hrd).trans_le (by gcongr)
  have hD_sum : μH[s] D₁ + μH[s] D₂ < ENNReal.ofReal xi * M := by
    calc μH[s] D₁ + μH[s] D₂
        < (1 / 2 : ℝ≥0∞) * ENNReal.ofReal xi * M +
            (1 / 2 : ℝ≥0∞) * ENNReal.ofReal xi * M := ENNReal.add_lt_add hD₁ hD₂
      _ = ((1 / 2 : ℝ≥0∞) + 1 / 2) * (ENNReal.ofReal xi * M) := by ring
      _ = ENNReal.ofReal xi * M := by rw [ENNReal.add_halves, one_mul]
  have hsum_lt : μH[s] O + (μH[s] D₁ + μH[s] D₂) <
      (1 - ENNReal.ofReal xi) * M + ENNReal.ofReal xi * M :=
    ENNReal.add_lt_add_of_le_of_lt hfin.ne hoverlap hD_sum
  have hM_eq : (1 - ENNReal.ofReal xi) * M + ENNReal.ofReal xi * M = M := by
    rw [← add_mul, tsub_add_cancel_of_le (ENNReal.ofReal_le_one.2 hxi1.le), one_mul]
  exact (lt_irrefl M) (hM_le.trans_lt (hM_eq ▸ hsum_lt))

/-- **David-Condition Lemma (Ball-Finiteness Form).** Specialization of `davidCondition_lemma` when
the `kap * (dist x y / 4)`-ball at `f x` has finite `μH[s]`-measure. -/
theorem davidCondition_lemma_of_ball_lt_top {X Y : Type*} [PseudoMetricSpace X] [MetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {s lam kap xi : ℝ}
    {f : X → Y} {V S : Set X} (hD : DavidCondition s lam kap xi f V S)
    {x y : X} (hx : x ∈ S) (hy : y ∈ S)
    (hball : μH[s] (Metric.ball (f y) (kap * (dist x y / 4))) ≤
      μH[s] (Metric.ball (f x) (kap * (dist x y / 4))))
    (hoverlap : μH[s] (f '' (V ∩ Metric.ball x (dist x y / 4)) ∩
      f '' (V ∩ Metric.ball y (dist x y / 4))) ≤
      (1 - ENNReal.ofReal xi) * μH[s] (Metric.ball (f x) (kap * (dist x y / 4))))
    (hball_fin : μH[s] (Metric.ball (f x) (kap * (dist x y / 4))) < ⊤) :
    (lam - kap) * (dist x y / 4) ≤ dist (f x) (f y) :=
  davidCondition_lemma hD hx hy hball hoverlap
    (hoverlap.trans_lt (ENNReal.mul_lt_top (tsub_le_self.trans_lt ENNReal.one_lt_top) hball_fin))

private lemma hausdorffMeasure_one_ball_euclidean_fin_two {ρ : ℝ} (hρ : 0 < ρ) :
    μH[(1 : ℝ)] (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ρ) = ⊤ := by
  have hfin : (finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) = 2 := by simp
  have hpos : 0 < μH[(2 : ℝ)] (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ρ) := by
    rw [← hfin]
    exact Metric.measure_ball_pos _ 0 hρ
  rcases hausdorffMeasure_zero_or_top (by norm_num : (1 : ℝ) < 2)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ρ) with h0 | htop
  · exact absurd h0 hpos.ne'
  · exact htop

/-- **Counterexample to the Unguarded David-Condition Lemma.** Without a finiteness hypothesis on
the overlap set or `kap * r`-ball, the conclusion of `davidCondition_lemma` fails on complete Borel
metric spaces, as witnessed by `Prod.fst : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2)`
at `s = 1`. -/
theorem exists_counterexample_unrepaired_davidCondition_lemma :
    ¬ ∀ {X Y : Type} [MetricSpace X] [CompleteSpace X] [MeasurableSpace X] [BorelSpace X]
      [MetricSpace Y] [CompleteSpace Y] [MeasurableSpace Y] [BorelSpace Y]
      {s lam kap xi : ℝ}, 0 < s →
      ∀ {f : X → Y} {V S : Set X}, DavidCondition s lam kap xi f V S →
      ∀ {x y : X}, x ∈ S → y ∈ S →
      μH[s] (Metric.ball (f y) (kap * (dist x y / 4))) ≤
        μH[s] (Metric.ball (f x) (kap * (dist x y / 4))) →
      μH[s] (f '' (V ∩ Metric.ball x (dist x y / 4)) ∩
        f '' (V ∩ Metric.ball y (dist x y / 4))) ≤
        (1 - ENNReal.ofReal xi) * μH[s] (Metric.ball (f x) (kap * (dist x y / 4))) →
      (lam - kap) * (dist x y / 4) ≤ dist (f x) (f y) := by
  intro h
  let Y := EuclideanSpace ℝ (Fin 2)
  let X := EuclideanSpace ℝ (Fin 2) × ℝ
  let f : X → Y := Prod.fst
  let x : X := ((0 : Y), (0 : ℝ))
  let y : X := ((0 : Y), (4 : ℝ))
  let S : Set X := {x, y}
  have hxy_dist : dist x y = 4 := by
    dsimp [x, y]
    rw [Prod.dist_eq, dist_self, Real.dist_eq]
    norm_num
  have hD : DavidCondition (1 : ℝ) (1 / 2) (1 / 4) (1 / 2) f Set.univ S := by
    rw [davidCondition_def]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      Set.subset_univ S, fun z hz r' hr' _ ↦ ?_⟩
    have hz1 : f z = 0 := by
      rcases hz with rfl | rfl <;> rfl
    have hsub : Metric.ball (f z) ((1 / 2 : ℝ) * r') ⊆
        f '' (Set.univ ∩ Metric.ball z r') := by
      intro p hp
      rw [hz1, Metric.mem_ball] at hp
      refine ⟨(p, z.2), ⟨Set.mem_univ _, Metric.mem_ball.2 ?_⟩, rfl⟩
      have hzp : dist z.1 0 = 0 := by rw [← hz1, dist_self]
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      calc dist p z.1 ≤ dist p 0 + dist 0 z.1 := dist_triangle p 0 z.1
        _ = dist p 0 := by rw [dist_comm 0 z.1, hzp, add_zero]
        _ < (1 / 2 : ℝ) * r' := hp
        _ < r' := by linarith
    rw [Set.sdiff_eq_empty.2 hsub, measure_empty, hz1,
      hausdorffMeasure_one_ball_euclidean_fin_two (by positivity)]
    have hpos : (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (1 / 2 : ℝ) ≠ 0 :=
      mul_ne_zero (by norm_num) (by simp)
    rw [ENNReal.mul_top hpos]
    exact ENNReal.zero_lt_top
  have hball : μH[(1 : ℝ)] (Metric.ball (f y) ((1 / 4 : ℝ) * (dist x y / 4))) ≤
      μH[(1 : ℝ)] (Metric.ball (f x) ((1 / 4 : ℝ) * (dist x y / 4))) := le_rfl
  have hoverlap : μH[(1 : ℝ)] (f '' (Set.univ ∩ Metric.ball x (dist x y / 4)) ∩
      f '' (Set.univ ∩ Metric.ball y (dist x y / 4))) ≤
      (1 - ENNReal.ofReal (1 / 2 : ℝ)) *
        μH[(1 : ℝ)] (Metric.ball (f x) ((1 / 4 : ℝ) * (dist x y / 4))) := by
    have hfx : f x = 0 := rfl
    rw [hfx, hxy_dist]
    have hpos_r : (0 : ℝ) < (1 / 4 : ℝ) * (4 / 4) := by norm_num
    rw [hausdorffMeasure_one_ball_euclidean_fin_two hpos_r]
    have hne : (1 : ℝ≥0∞) - ENNReal.ofReal (1 / 2 : ℝ) ≠ 0 := by
      intro h0
      exact (ENNReal.ofReal_lt_one.2 (by norm_num)).not_ge (tsub_eq_zero_iff_le.1 h0)
    rw [ENNReal.mul_top hne]
    exact le_top
  have hle := h (X := X) (Y := Y) zero_lt_one hD (Set.mem_insert x {y})
    (Set.mem_insert_of_mem x rfl) hball hoverlap
  rw [hxy_dist, dist_self] at hle
  norm_num at hle

end DavidLemma

/-! ### Borel Restriction, Finite Fibers, and Local Bi-Lipschitz Extraction -/

section DecompositionSteps

private lemma limsup_add_le_of_tendsto_zero {α : Type*} {F : Filter α}
    (u v : α → ℝ≥0∞) (hv : Tendsto v F (𝓝 0)) :
    limsup (fun a ↦ u a + v a) F ≤ limsup u F := by
  by_contra! hlt_sup
  obtain ⟨b, hb, hb_lt⟩ := exists_between hlt_sup
  obtain ⟨c, huc, hcb⟩ := exists_between hb
  have hu_ev : ∀ᶠ a in F, u a < c := eventually_lt_of_limsup_lt huc
  have hε_pos : 0 < min (1 : ℝ≥0∞) ((b - c) / 2) :=
    lt_min one_pos (ENNReal.half_pos (tsub_pos_of_lt hcb).ne')
  have hv_ev : ∀ᶠ a in F, v a ≤ min (1 : ℝ≥0∞) ((b - c) / 2) :=
    (ENNReal.tendsto_nhds_zero.1 hv) _ hε_pos
  have huv_ev : ∀ᶠ a in F, u a + v a < b := by
    filter_upwards [hu_ev, hv_ev] with a hua hva
    have hva_lt : v a < b - c := by
      rcases eq_or_lt_of_le (le_top : b ≤ ⊤) with rfl | hb_top
      · rw [ENNReal.top_sub hcb.lt_top.ne]
        exact (hva.trans (min_le_left _ _)).trans_lt ENNReal.one_lt_top
      · have hsub_pos : 0 < b - c := tsub_pos_of_lt hcb
        have hsub_top : b - c ≠ ⊤ := (tsub_le_self.trans_lt hb_top).ne
        exact (hva.trans (min_le_right _ _)).trans_lt (ENNReal.half_lt_self hsub_pos.ne' hsub_top)
    have hadd : u a + v a < c + (b - c) :=
      ENNReal.add_lt_add_of_le_of_lt hua.ne_top hua.le hva_lt
    rwa [add_tsub_cancel_of_le hcb.le] at hadd
  have hle_b : limsup (fun a ↦ u a + v a) F ≤ b := by
    rw [limsup_le_iff']
    intro b' hb'
    exact huv_ev.mono fun _ h ↦ (h.trans hb').le
  exact (hb_lt.trans_le hle_b).false

private lemma tendsto_mul_nhdsGT {c : ℝ} (hc : 0 < c) :
    Tendsto (fun r : ℝ ↦ c * r) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_of_mem self_mem_nhdsWithin fun r hr ↦ ?_⟩
  · have hcont : Continuous (fun r : ℝ ↦ c * r) := continuous_const.mul continuous_id
    have h0 : Tendsto (fun r : ℝ ↦ c * r) (𝓝[>] 0) (𝓝 (c * 0)) := hcont.continuousWithinAt
    rwa [mul_zero] at h0
  · exact mul_pos hc hr

private lemma liminf_comp_le {α β : Type*} {F : Filter α} {G : Filter β}
    (g : β → ℝ≥0∞) {φ : α → β} (hφ : Tendsto φ F G) :
    liminf g G ≤ liminf (fun a ↦ g (φ a)) F := by
  rw [le_liminf_iff']
  intro a ha
  exact (hφ.eventually (eventually_lt_of_lt_liminf ha)).mono fun _ h ↦ h.le

/-- **Proof Step 1a: Borel Restriction of the David Hypothesis.** If `f : X → Y` is Lipschitz on a
Borel metric space `X` with `μH[s] Set.univ < ⊤` and satisfies the almost-everywhere David
density condition globally, then for every Borel subset `V ⊆ X`, `f|_V` satisfies the same density
condition at `μH[s]`-almost every `x ∈ V`. -/
theorem ae_david_hyp_restrict {X Y : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [MetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {s : ℝ} (hs : 0 < s) {L : ℝ≥0} {f : X → Y}
    (hf : LipschitzWith L f) (hX : μH[s] (Set.univ : Set X) < ⊤)
    (hdavid : ∀ᵐ x ∂(μH[s] : Measure X), ∃ lam : ℝ, 0 < lam ∧ lam ≤ 1 ∧
      limsup (fun r : ℝ ↦
        μH[s] (Metric.ball (f x) (lam * r) \ f '' Metric.ball x r) /
          ENNReal.ofReal (2 * lam * r) ^ s) (𝓝[>] 0) <
        (1 / 2 : ℝ≥0∞) * lowerHausdorffDensity s Set.univ (f x))
    {V : Set X} (hV : MeasurableSet V) :
    ∀ᵐ x ∂(μH[s] : Measure X), x ∈ V → ∃ lam : ℝ, 0 < lam ∧ lam ≤ 1 ∧
      limsup (fun r : ℝ ↦
        μH[s] (Metric.ball (f x) (lam * r) \ f '' (V ∩ Metric.ball x r)) /
          ENNReal.ofReal (2 * lam * r) ^ s) (𝓝[>] 0) <
        (1 / 2 : ℝ≥0∞) * lowerHausdorffDensity s Set.univ (f x) := by
  have hVc_fin : μH[s] (Vᶜ : Set X) ≠ ∞ :=
    ((measure_mono (Set.subset_univ Vᶜ)).trans_lt hX).ne
  have hzero := TauCeti.ae_tendsto_hausdorffMeasure_inter_closedBall_div hs.le
    hV.compl.nullMeasurableSet hVc_fin
  filter_upwards [hdavid, hzero] with x hx_dav hx_zero hxV
  obtain ⟨lam, hlam0, hlam1, hlt⟩ := hx_dav
  refine ⟨lam, hlam0, hlam1, ?_⟩
  have hupp0 : upperHausdorffDensity s Vᶜ x = 0 :=
    upperHausdorffDensity_eq_zero_of_tendsto_closedBall
      (hx_zero (Set.notMem_compl_iff.2 hxV))
  have htend0 : Tendsto (fun r : ℝ ↦
      μH[s] (Metric.ball x r ∩ Vᶜ) / ENNReal.ofReal (2 * r) ^ s) (𝓝[>] 0) (𝓝 0) := by
    rw [upperHausdorffDensity_def] at hupp0
    exact ENNReal.tendsto_nhds_zero.2 fun ε hε ↦
      (eventually_lt_of_limsup_lt (hupp0 ▸ hε)).mono fun _ h ↦ h.le
  set C : ℝ≥0∞ := (L : ℝ≥0∞) ^ s / ENNReal.ofReal lam ^ s
  have hC_top : C ≠ ⊤ := ENNReal.div_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hs.le ENNReal.coe_ne_top)
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hlam0) ENNReal.ofReal_ne_top).ne'
  let u : ℝ → ℝ≥0∞ := fun r ↦
    μH[s] (Metric.ball (f x) (lam * r) \ f '' Metric.ball x r) /
      ENNReal.ofReal (2 * lam * r) ^ s
  let v : ℝ → ℝ≥0∞ := fun r ↦
    C * (μH[s] (Metric.ball x r ∩ Vᶜ) / ENNReal.ofReal (2 * r) ^ s)
  have htendC : Tendsto v (𝓝[>] 0) (𝓝 0) := by
    simpa [v, mul_zero] using ENNReal.Tendsto.const_mul htend0 (Or.inr hC_top)
  have hle_ev : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      μH[s] (Metric.ball (f x) (lam * r) \ f '' (V ∩ Metric.ball x r)) /
        ENNReal.ofReal (2 * lam * r) ^ s ≤ u r + v r := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    have hset : Metric.ball (f x) (lam * r) \ f '' (V ∩ Metric.ball x r) ⊆
        (Metric.ball (f x) (lam * r) \ f '' Metric.ball x r) ∪
          f '' (Metric.ball x r ∩ Vᶜ) := by
      rintro y ⟨hyb, hyV⟩
      by_cases hy : y ∈ f '' Metric.ball x r
      · obtain ⟨z, hzb, rfl⟩ := hy
        refine Or.inr ⟨z, ⟨hzb, fun hzV ↦ hyV ⟨z, ⟨hzV, hzb⟩, rfl⟩⟩, rfl⟩
      · exact Or.inl ⟨hyb, hy⟩
    have hmeas : μH[s] (Metric.ball (f x) (lam * r) \ f '' (V ∩ Metric.ball x r)) ≤
        μH[s] (Metric.ball (f x) (lam * r) \ f '' Metric.ball x r) +
          (L : ℝ≥0∞) ^ s * μH[s] (Metric.ball x r ∩ Vᶜ) := by
      refine (measure_mono hset).trans ((measure_union_le _ _).trans ?_)
      gcongr
      exact hf.hausdorffMeasure_image_le hs.le _
    have hden : ENNReal.ofReal (2 * lam * r) ^ s =
        ENNReal.ofReal lam ^ s * ENNReal.ofReal (2 * r) ^ s := by
      rw [show 2 * lam * r = lam * (2 * r) by ring, ENNReal.ofReal_mul hlam0.le,
        ENNReal.mul_rpow_of_nonneg _ _ hs.le]
    have hterm2 : (L : ℝ≥0∞) ^ s * μH[s] (Metric.ball x r ∩ Vᶜ) /
        ENNReal.ofReal (2 * lam * r) ^ s = v r := by
      rw [hden]
      dsimp [v, C]
      rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
        ENNReal.mul_inv (Or.inl (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hlam0)
          ENNReal.ofReal_ne_top).ne')
          (Or.inl (ENNReal.rpow_ne_top_of_nonneg hs.le ENNReal.ofReal_ne_top))]
      ac_rfl
    calc μH[s] (Metric.ball (f x) (lam * r) \ f '' (V ∩ Metric.ball x r)) /
          ENNReal.ofReal (2 * lam * r) ^ s
        ≤ (μH[s] (Metric.ball (f x) (lam * r) \ f '' Metric.ball x r) +
            (L : ℝ≥0∞) ^ s * μH[s] (Metric.ball x r ∩ Vᶜ)) /
            ENNReal.ofReal (2 * lam * r) ^ s :=
          ENNReal.div_le_div_right hmeas _
      _ = u r + v r := by rw [ENNReal.add_div, hterm2]
  exact ((limsup_le_limsup hle_ev).trans (limsup_add_le_of_tendsto_zero u v htendC)).trans_lt hlt

/-- **Proof Step 1b: Positive-Measure Image Property.** Under the hypotheses of the decomposition
theorem, if `V ⊆ X` is Borel measurable with `0 < μH[s] V`, then `0 < μH[s] (f '' V)`. -/
theorem hausdorffMeasure_image_pos_of_pos {X Y : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [MetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {s : ℝ} (hs : 0 < s) {L : ℝ≥0} {f : X → Y}
    (hf : LipschitzWith L f) (hX : μH[s] (Set.univ : Set X) < ⊤)
    (hdavid : ∀ᵐ x ∂(μH[s] : Measure X), ∃ lam : ℝ, 0 < lam ∧ lam ≤ 1 ∧
      limsup (fun r : ℝ ↦
        μH[s] (Metric.ball (f x) (lam * r) \ f '' Metric.ball x r) /
          ENNReal.ofReal (2 * lam * r) ^ s) (𝓝[>] 0) <
        (1 / 2 : ℝ≥0∞) * lowerHausdorffDensity s Set.univ (f x))
    {V : Set X} (hV : MeasurableSet V) (hVpos : 0 < μH[s] V) :
    0 < μH[s] (f '' V) := by
  by_contra! him0
  have him_eq : μH[s] (f '' V) = 0 := le_antisymm him0 bot_le
  have hae := ae_david_hyp_restrict hs hf hX hdavid hV
  have hex : ∃ x ∈ V, ∃ lam : ℝ, 0 < lam ∧ lam ≤ 1 ∧
      limsup (fun r : ℝ ↦
        μH[s] (Metric.ball (f x) (lam * r) \ f '' (V ∩ Metric.ball x r)) /
          ENNReal.ofReal (2 * lam * r) ^ s) (𝓝[>] 0) <
        (1 / 2 : ℝ≥0∞) * lowerHausdorffDensity s Set.univ (f x) := by
    by_contra! hno
    have hno' : ∀ x ∈ V, ¬ ∃ lam : ℝ, 0 < lam ∧ lam ≤ 1 ∧
        limsup (fun r : ℝ ↦
          μH[s] (Metric.ball (f x) (lam * r) \ f '' (V ∩ Metric.ball x r)) /
            ENNReal.ofReal (2 * lam * r) ^ s) (𝓝[>] 0) <
          (1 / 2 : ℝ≥0∞) * lowerHausdorffDensity s Set.univ (f x) := by
      push Not
      exact hno
    exact hVpos.ne' (measure_eq_zero_iff_ae_notMem.2
      (hae.mono fun x hx hxV ↦ hno' x hxV (hx hxV)))
  obtain ⟨x, _, lam, hlam0, _, hlt⟩ := hex
  have hle : ∀ r : ℝ, μH[s] (Metric.ball (f x) (lam * r)) / ENNReal.ofReal (2 * lam * r) ^ s ≤
      μH[s] (Metric.ball (f x) (lam * r) \ f '' (V ∩ Metric.ball x r)) /
        ENNReal.ofReal (2 * lam * r) ^ s := by
    intro r
    refine ENNReal.div_le_div_right ?_ _
    have him_sub : μH[s] (f '' (V ∩ Metric.ball x r)) = 0 :=
      le_antisymm
        ((measure_mono (Set.image_mono Set.inter_subset_left)).trans_eq him_eq)
        bot_le
    calc μH[s] (Metric.ball (f x) (lam * r))
        ≤ μH[s] ((Metric.ball (f x) (lam * r) \ f '' (V ∩ Metric.ball x r)) ∪
            f '' (V ∩ Metric.ball x r)) :=
          measure_mono (fun y hy ↦ by
            by_cases hy' : y ∈ f '' (V ∩ Metric.ball x r)
            · exact Or.inr hy'
            · exact Or.inl ⟨hy, hy'⟩)
      _ ≤ μH[s] (Metric.ball (f x) (lam * r) \ f '' (V ∩ Metric.ball x r)) +
            μH[s] (f '' (V ∩ Metric.ball x r)) := measure_union_le _ _
      _ = μH[s] (Metric.ball (f x) (lam * r) \ f '' (V ∩ Metric.ball x r)) := by
          rw [him_sub, add_zero]
  have hθ_le : lowerHausdorffDensity s Set.univ (f x) ≤ limsup (fun r : ℝ ↦
      μH[s] (Metric.ball (f x) (lam * r)) / ENNReal.ofReal (2 * lam * r) ^ s) (𝓝[>] 0) := by
    rw [lowerHausdorffDensity_def]
    simp only [Set.inter_univ]
    have hcomp := liminf_comp_le
      (fun u : ℝ ↦ μH[s] (Metric.ball (f x) u) / ENNReal.ofReal (2 * u) ^ s)
      (tendsto_mul_nhdsGT hlam0)
    simp only [← mul_assoc] at hcomp
    exact hcomp.trans liminf_le_limsup
  have hlt' : lowerHausdorffDensity s Set.univ (f x) <
      (1 / 2 : ℝ≥0∞) * lowerHausdorffDensity s Set.univ (f x) :=
    hθ_le.trans_lt ((limsup_le_limsup (Eventually.of_forall hle)).trans_lt hlt)
  have hle' : (1 / 2 : ℝ≥0∞) * lowerHausdorffDensity s Set.univ (f x) ≤
      lowerHausdorffDensity s Set.univ (f x) := by
    simpa using mul_le_mul_of_nonneg_right (by norm_num : (1 / 2 : ℝ≥0∞) ≤ 1)
      (bot_le : 0 ≤ lowerHausdorffDensity s Set.univ (f x))
  exact (hlt'.trans_le hle').false

/-- **Proof Step 2: Positive-Measure Injective Borel Subset.** Under the hypotheses of the
decomposition theorem, every Borel set `V₁ ⊆ X` with `0 < μH[s] V₁` contains a Borel subset
`V₃ ⊆ V₁` with `0 < μH[s] V₃` on which `f` is injective. -/
theorem exists_measurableSet_injOn_hausdorffMeasure_pos {X Y : Type*} [MetricSpace X]
    [CompleteSpace X] [MeasurableSpace X] [BorelSpace X] [MetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {s : ℝ} (hs : 0 < s) {L : ℝ≥0} {f : X → Y}
    (hf : LipschitzWith L f) (hX : μH[s] (Set.univ : Set X) < ⊤)
    (hdavid : ∀ᵐ x ∂(μH[s] : Measure X), ∃ lam : ℝ, 0 < lam ∧ lam ≤ 1 ∧
      limsup (fun r : ℝ ↦
        μH[s] (Metric.ball (f x) (lam * r) \ f '' Metric.ball x r) /
          ENNReal.ofReal (2 * lam * r) ^ s) (𝓝[>] 0) <
        (1 / 2 : ℝ≥0∞) * lowerHausdorffDensity s Set.univ (f x))
    {V₁ : Set X} (hV₁ : MeasurableSet V₁) (hV₁pos : 0 < μH[s] V₁) :
    ∃ V₃ : Set X, MeasurableSet V₃ ∧ V₃ ⊆ V₁ ∧ V₃.InjOn f ∧ 0 < μH[s] V₃ := by
  have hae_fin : ∀ᵐ y ∂(μH[s] : Measure Y), (f ⁻¹' {y}).Finite :=
    PaperLib.LipschitzWith.ae_finite_fiber_hausdorffMeasure hf hs hX
  obtain ⟨NY, _, hNY_meas, hNY_eq⟩ := exists_measurable_superset (μH[s] : Measure Y)
    {y : Y | ¬ (f ⁻¹' {y}).Finite}
  have hNY0 : μH[s] NY = 0 := hNY_eq.trans (ae_iff.1 hae_fin)
  let V₂' : Set X := V₁ \ f ⁻¹' NY
  have hV₂'_meas : MeasurableSet V₂' :=
    hV₁.diff (hNY_meas.preimage hf.continuous.measurable)
  have hV₂'_sub : V₂' ⊆ V₁ := Set.sdiff_subset
  have hinter0 : μH[s] (V₁ ∩ f ⁻¹' NY) = 0 := by
    by_contra! hne
    have hpos_im := hausdorffMeasure_image_pos_of_pos hs hf hX hdavid
      (hV₁.inter (hNY_meas.preimage hf.continuous.measurable)) (pos_iff_ne_zero.2 hne)
    have him0 : μH[s] (f '' (V₁ ∩ f ⁻¹' NY)) = 0 :=
      le_antisymm ((measure_mono ((Set.image_mono Set.inter_subset_right).trans
        (Set.image_preimage_subset f NY))).trans_eq hNY0) bot_le
    exact hpos_im.ne' him0
  have hV₂'_pos : 0 < μH[s] V₂' := by
    have hle : μH[s] V₁ ≤ μH[s] V₂' + μH[s] (V₁ ∩ f ⁻¹' NY) :=
      (measure_mono (fun x hx ↦ by
        by_cases hfx : x ∈ f ⁻¹' NY
        · exact Or.inr ⟨hx, hfx⟩
        · exact Or.inl ⟨hx, hfx⟩)).trans (measure_union_le _ _)
    rw [hinter0, add_zero] at hle
    exact hV₁pos.trans_le hle
  have : TopologicalSpace.SeparableSpace X :=
    TopologicalSpace.isSeparable_univ_iff.1 (isSeparable_of_hausdorffMeasure_ne_top hX.ne)
  have : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
  have hV₂'_ne_top : μH[s] V₂' ≠ ⊤ :=
    ((measure_mono (Set.subset_univ V₂')).trans_lt hX).ne
  obtain ⟨V₂, hV₂_sub, hV₂_comp, hV₂_pos⟩ :=
    hV₂'_meas.exists_lt_isCompact_of_ne_top hV₂'_ne_top hV₂'_pos
  obtain ⟨V₃, hV₃_meas, hV₃_sub, hV₃_inj, hV₃_im⟩ :=
    PaperLib.IsCompact.exists_measurableSet_injOn_image_eq hV₂_comp hf.continuous.continuousOn
  have hV₃_pos : 0 < μH[s] V₃ := by
    have him_pos : 0 < μH[s] (f '' V₃) := by
      rw [hV₃_im]
      exact hausdorffMeasure_image_pos_of_pos hs hf hX hdavid
        hV₂_comp.isClosed.measurableSet hV₂_pos
    by_contra! hle0
    have hV₃0 : μH[s] V₃ = 0 := le_antisymm hle0 bot_le
    have him0 : μH[s] (f '' V₃) = 0 := by
      have hle := hf.hausdorffMeasure_image_le hs.le V₃
      rw [hV₃0, mul_zero] at hle
      exact le_antisymm hle bot_le
    exact him_pos.ne' him0
  exact ⟨V₃, hV₃_meas, hV₃_sub.trans (hV₂_sub.trans hV₂'_sub), hV₃_inj, hV₃_pos⟩

private lemma exists_nat_mem_sublevel_of_david_hyp {X Y : Type*} [PseudoMetricSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {s : ℝ} (hs : 0 < s) {f : X → Y} {V₃ : Set X} {x : X}
    (hx_dav : ∃ lam : ℝ, 0 < lam ∧ lam ≤ 1 ∧
      limsup (fun r : ℝ ↦
        μH[s] (Metric.ball (f x) (lam * r) \ f '' (V₃ ∩ Metric.ball x r)) /
          ENNReal.ofReal (2 * lam * r) ^ s) (𝓝[>] 0) <
        (1 / 2 : ℝ≥0∞) * lowerHausdorffDensity s Set.univ (f x)) :
    let lam : ℕ → ℝ := fun i ↦ 1 / ((i : ℝ) + 2)
    ∃ i : ℕ, ∃ c : ℝ≥0∞,
      (∀ r : ℝ, 0 < r → r < lam i →
        μH[s] (Metric.ball (f x) (lam i * r) \ f '' (V₃ ∩ Metric.ball x r)) /
          ENNReal.ofReal (2 * lam i * r) ^ s < c) ∧
      (∀ r' : ℝ, 0 < r' → r' < lam i →
        c ≤ (1 / 2 : ℝ≥0∞) * ENNReal.ofReal ((1 - lam i) ^ s) *
          (μH[s] (Metric.ball (f x) r') / ENNReal.ofReal (2 * r') ^ s)) := by
  intro lam
  obtain ⟨lam_x, hlam0, _, hlt⟩ := hx_dav
  obtain ⟨c, hLc, hcR⟩ := exists_between hlt
  have hL_ev : ∀ᶠ r' in 𝓝[>] (0 : ℝ),
      μH[s] (Metric.ball (f x) (lam_x * r') \ f '' (V₃ ∩ Metric.ball x r')) /
        ENNReal.ofReal (2 * lam_x * r') ^ s < c :=
    eventually_lt_of_limsup_lt hLc
  obtain ⟨δ₁, hδ₁, hδ₁_mem⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hL_ev
  have htend_add : Tendsto (fun i : ℕ ↦ (i : ℝ) + 2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have htend_lam : Tendsto lam atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop htend_add
  have htend_pow : Tendsto (fun i : ℕ ↦ ENNReal.ofReal ((1 - lam i) ^ s) *
      ((1 / 2 : ℝ≥0∞) * lowerHausdorffDensity s Set.univ (f x))) atTop
      (𝓝 ((1 / 2 : ℝ≥0∞) * lowerHausdorffDensity s Set.univ (f x))) := by
    rcases eq_or_ne ((1 / 2 : ℝ≥0∞) * lowerHausdorffDensity s Set.univ (f x)) ⊤ with htop | hne
    · rw [htop]
      refine tendsto_const_nhds.congr fun i ↦ ?_
      have hpos_one : 0 < 1 - lam i := by
        have : lam i ≤ 1 / 2 := by
          dsimp [lam]
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith [Nat.cast_nonneg (α := ℝ) i]
        linarith
      have hne0 : ENNReal.ofReal ((1 - lam i) ^ s) ≠ 0 :=
        (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hpos_one s)).ne'
      rw [ENNReal.mul_top hne0]
    · have htend1 : Tendsto (fun i : ℕ ↦ ENNReal.ofReal ((1 - lam i) ^ s)) atTop
          (𝓝 (ENNReal.ofReal ((1 - 0) ^ s))) :=
        ENNReal.continuous_ofReal.tendsto _ |>.comp
          (((tendsto_const_nhds.sub htend_lam).rpow_const
            (Or.inl (by norm_num : (1 : ℝ) - 0 ≠ 0))))
      rw [sub_zero, Real.one_rpow, ENNReal.ofReal_one] at htend1
      simpa using ENNReal.Tendsto.mul_const htend1 (Or.inr hne)
  obtain ⟨i₀, hi₀⟩ := (tendsto_const_nhds.eventually_lt htend_pow hcR).exists
  have hpos_one0 : 0 < 1 - lam i₀ := by
    have : lam i₀ ≤ 1 / 2 := by
      dsimp [lam]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) i₀]
    linarith
  set α₀ : ℝ≥0∞ := (1 / 2 : ℝ≥0∞) * ENNReal.ofReal ((1 - lam i₀) ^ s)
  have hα₀_pos : α₀ ≠ 0 :=
    mul_ne_zero (by norm_num) (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hpos_one0 s)).ne'
  have hα₀_top : α₀ ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top
  have hc_div : c / α₀ < lowerHausdorffDensity s Set.univ (f x) := by
    rw [ENNReal.div_lt_iff (Or.inl hα₀_pos) (Or.inl hα₀_top), mul_comm]
    dsimp [α₀]
    rw [mul_left_comm] at hi₀
    rw [mul_assoc]
    exact hi₀
  rw [lowerHausdorffDensity_def] at hc_div
  obtain ⟨δ₂, hδ₂, hδ₂_mem⟩ :=
    mem_nhdsGT_iff_exists_Ioo_subset.1 (eventually_lt_of_lt_liminf hc_div)
  set m : ℝ := min lam_x (min δ₁ δ₂)
  have hm : 0 < m := lt_min hlam0 (lt_min hδ₁ hδ₂)
  obtain ⟨i₁, hi₁⟩ := (htend_lam.eventually_lt tendsto_const_nhds hm).exists
  refine ⟨max i₀ i₁, c, fun r hr0 hri ↦ ?_, fun r' hr'0 hr'i ↦ ?_⟩
  · have hli_le : lam (max i₀ i₁) ≤ m := by
      refine le_trans ?_ hi₁.le
      dsimp [lam]
      gcongr
      exact le_max_right i₀ i₁
    have hli_pos : 0 < lam (max i₀ i₁) := by dsimp [lam]; positivity
    have hli_lx : lam (max i₀ i₁) ≤ lam_x := hli_le.trans (min_le_left _ _)
    have hli_d1 : lam (max i₀ i₁) ≤ δ₁ :=
      hli_le.trans ((min_le_right _ _).trans (min_le_left _ _))
    let r' : ℝ := (lam (max i₀ i₁) / lam_x) * r
    have hr'0 : 0 < r' := mul_pos (div_pos hli_pos hlam0) hr0
    have hr'r : r' ≤ r :=
      mul_le_of_le_one_left hr0.le ((div_le_one hlam0).2 hli_lx)
    have hr'd1 : r' < δ₁ := (hr'r.trans_lt hri).trans_le hli_d1
    have hball_eq : lam_x * r' = lam (max i₀ i₁) * r := by
      dsimp [r']
      rw [← mul_assoc, mul_div_cancel₀ _ hlam0.ne']
    have hsub_ball : Metric.ball (f x) (lam (max i₀ i₁) * r) \ f '' (V₃ ∩ Metric.ball x r) ⊆
        Metric.ball (f x) (lam_x * r') \ f '' (V₃ ∩ Metric.ball x r') := by
      rw [hball_eq]
      exact Set.sdiff_subset_sdiff_right
        (Set.image_mono (Set.inter_subset_inter_right V₃ (Metric.ball_subset_ball hr'r)))
    have hden_eq : ENNReal.ofReal (2 * lam (max i₀ i₁) * r) ^ s =
        ENNReal.ofReal (2 * lam_x * r') ^ s := by
      rw [show 2 * lam_x * r' = 2 * (lam_x * r') by ring, hball_eq, mul_assoc]
    calc μH[s] (Metric.ball (f x) (lam (max i₀ i₁) * r) \ f '' (V₃ ∩ Metric.ball x r)) /
          ENNReal.ofReal (2 * lam (max i₀ i₁) * r) ^ s
        ≤ μH[s] (Metric.ball (f x) (lam_x * r') \ f '' (V₃ ∩ Metric.ball x r')) /
            ENNReal.ofReal (2 * lam_x * r') ^ s := by
          rw [hden_eq]
          exact ENNReal.div_le_div_right (measure_mono hsub_ball) _
      _ < c := hδ₁_mem ⟨hr'0, hr'd1⟩
  · have hli_le : lam (max i₀ i₁) ≤ m := by
      refine le_trans ?_ hi₁.le
      dsimp [lam]
      gcongr
      exact le_max_right i₀ i₁
    have hli_d2 : lam (max i₀ i₁) ≤ δ₂ :=
      hli_le.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hmem := hδ₂_mem ⟨hr'0, hr'i.trans_le hli_d2⟩
    simp only [Set.inter_univ] at hmem
    have hc_le : c ≤ α₀ * (μH[s] (Metric.ball (f x) r') / ENNReal.ofReal (2 * r') ^ s) := by
      rw [mul_comm]
      exact ((ENNReal.div_lt_iff (Or.inl hα₀_pos) (Or.inl hα₀_top)).1 hmem).le
    have hlam_mono : 1 - lam i₀ ≤ 1 - lam (max i₀ i₁) := by
      have : lam (max i₀ i₁) ≤ lam i₀ := by
        dsimp [lam]
        gcongr
        exact le_max_left i₀ i₁
      linarith
    have hpow_le : ENNReal.ofReal ((1 - lam i₀) ^ s) ≤
        ENNReal.ofReal ((1 - lam (max i₀ i₁)) ^ s) :=
      ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hpos_one0.le hlam_mono hs.le)
    refine hc_le.trans ?_
    dsimp [α₀]
    gcongr

private lemma davidCondition_on_sublevel {X Y : Type*} [PseudoMetricSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {s : ℝ} (hs : 0 < s) {f : X → Y} {V₃ : Set X} {i : ℕ}
    (S' : Set X)
    (hS'_sub : S' ⊆ {x ∈ V₃ | ∃ c : ℝ≥0∞,
      (∀ r : ℝ, 0 < r → r < 1 / ((i : ℝ) + 2) →
        μH[s] (Metric.ball (f x) ((1 / ((i : ℝ) + 2)) * r) \ f '' (V₃ ∩ Metric.ball x r)) /
          ENNReal.ofReal (2 * (1 / ((i : ℝ) + 2)) * r) ^ s < c) ∧
      (∀ r' : ℝ, 0 < r' → r' < 1 / ((i : ℝ) + 2) →
        c ≤ (1 / 2 : ℝ≥0∞) * ENNReal.ofReal ((1 - 1 / ((i : ℝ) + 2)) ^ s) *
          (μH[s] (Metric.ball (f x) r') / ENNReal.ofReal (2 * r') ^ s))})
    (hdiam : Metric.ediam S' ≤ ENNReal.ofReal (1 / ((i : ℝ) + 2))) :
    let lam := 1 / ((i : ℝ) + 2)
    DavidCondition s lam ((1 - lam ^ 2) * lam) ((1 + lam) ^ (-s)) f V₃ S' := by
  intro lam
  have hlam0 : 0 < lam := by dsimp [lam]; positivity
  have hlam_half : lam ≤ 1 / 2 := by
    dsimp [lam]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) i]
  have hlam1 : lam < 1 := hlam_half.trans_lt (by norm_num)
  have h1mlam : 0 < 1 - lam := sub_pos.2 hlam1
  have h1mlam2 : 0 < 1 - lam ^ 2 := by nlinarith
  have h1plam : 0 < 1 + lam := by positivity
  rw [davidCondition_def]
  refine ⟨mul_pos h1mlam2 hlam0, mul_lt_of_lt_one_left hlam0 (by nlinarith), hlam1.le,
    Real.rpow_pos_of_pos h1plam (-s), ?_, fun x hx ↦ (hS'_sub hx).1, fun x hx r hr0 hrd ↦ ?_⟩
  · rw [Real.rpow_neg h1plam.le]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by linarith) hs)
  · have hr_lam : r < lam := by
      have hlt_of : ENNReal.ofReal r < ENNReal.ofReal lam := hrd.trans_le hdiam
      exact (ENNReal.ofReal_lt_ofReal_iff hlam0).1 hlt_of
    obtain ⟨_, c, hc1, hc2⟩ := hS'_sub hx
    let r' : ℝ := (1 - lam ^ 2) * lam * r
    have hr'0 : 0 < r' := mul_pos (mul_pos h1mlam2 hlam0) hr0
    have hr'r : r' < r := mul_lt_of_lt_one_left hr0 (by nlinarith)
    have hA := hc1 r hr0 hr_lam
    have hB := hc2 r' hr'0 (hr'r.trans hr_lam)
    set D₁ : ℝ≥0∞ := ENNReal.ofReal (2 * lam * r) ^ s
    set D₂ : ℝ≥0∞ := ENNReal.ofReal (2 * r') ^ s
    have hD₁_pos : D₁ ≠ 0 :=
      (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 (by positivity)) ENNReal.ofReal_ne_top).ne'
    have hD₁_top : D₁ ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hs.le ENNReal.ofReal_ne_top
    have hD₂_pos : D₂ ≠ 0 :=
      (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 (by positivity)) ENNReal.ofReal_ne_top).ne'
    have hD₂_top : D₂ ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hs.le ENNReal.ofReal_ne_top
    have hA' : μH[s] (Metric.ball (f x) (lam * r) \ f '' (V₃ ∩ Metric.ball x r)) < c * D₁ :=
      (ENNReal.div_lt_iff (Or.inl hD₁_pos) (Or.inl hD₁_top)).1 hA
    have hB' : c * D₁ ≤ (1 / 2 : ℝ≥0∞) * ENNReal.ofReal ((1 - lam) ^ s) *
        (μH[s] (Metric.ball (f x) r') / D₂) * D₁ :=
      mul_le_mul_of_nonneg_right hB bot_le
    have hfac : ENNReal.ofReal ((1 - lam) ^ s) * (D₁ / D₂) =
        ENNReal.ofReal ((1 + lam) ^ (-s)) := by
      have hratio : (2 * lam * r) / (2 * r') = 1 / ((1 - lam) * (1 + lam)) := by
        dsimp [r']
        field_simp
        ring
      have hden_div : D₁ / D₂ = ENNReal.ofReal ((2 * lam * r) / (2 * r')) ^ s := by
        dsimp [D₁, D₂]
        rw [← ENNReal.div_rpow_of_nonneg _ _ hs.le,
          ENNReal.ofReal_div_of_pos (by positivity)]
      rw [hden_div, hratio,
        ← ENNReal.ofReal_rpow_of_nonneg h1mlam.le hs.le,
        ← ENNReal.mul_rpow_of_nonneg _ _ hs.le,
        ← ENNReal.ofReal_mul h1mlam.le]
      have hbase : (1 - lam) * (1 / ((1 - lam) * (1 + lam))) = (1 + lam)⁻¹ := by
        field_simp
      rw [hbase, ENNReal.ofReal_rpow_of_nonneg (by positivity) hs.le,
        Real.inv_rpow h1plam.le, Real.rpow_neg h1plam.le]
    have hrhs_eq : (1 / 2 : ℝ≥0∞) * ENNReal.ofReal ((1 - lam) ^ s) *
        (μH[s] (Metric.ball (f x) r') / D₂) * D₁ =
        (1 / 2 : ℝ≥0∞) * ENNReal.ofReal ((1 + lam) ^ (-s)) *
          μH[s] (Metric.ball (f x) ((1 - lam ^ 2) * lam * r)) := by
      have hcomm : (μH[s] (Metric.ball (f x) r') / D₂) * D₁ =
          (D₁ / D₂) * μH[s] (Metric.ball (f x) r') := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        ac_rfl
      rw [mul_assoc ((1 / 2 : ℝ≥0∞) * ENNReal.ofReal ((1 - lam) ^ s)), hcomm,
        ← mul_assoc ((1 / 2 : ℝ≥0∞) * ENNReal.ofReal ((1 - lam) ^ s)),
        mul_assoc (1 / 2 : ℝ≥0∞), hfac]
    exact (hA'.trans_le hB').trans_eq hrhs_eq

/-- **Proof Step 3: Local Bi-Lipschitz Borel Piece Extraction.** Under the hypotheses of the
decomposition theorem, every Borel set `V₁ ⊆ X` with `0 < μH[s] V₁` contains a Borel subset
`W ⊆ V₁` with `0 < μH[s] W` such that `f` is bi-Lipschitz on `W`. -/
theorem exists_measurableSet_biLipschitzOn_hausdorffMeasure_pos {X Y : Type*} [MetricSpace X]
    [CompleteSpace X] [MeasurableSpace X] [BorelSpace X] [MetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {s : ℝ} (hs : 0 < s) {L : ℝ≥0} {f : X → Y}
    (hf : LipschitzWith L f) (hX : μH[s] (Set.univ : Set X) < ⊤)
    (hdavid : ∀ᵐ x ∂(μH[s] : Measure X), ∃ lam : ℝ, 0 < lam ∧ lam ≤ 1 ∧
      limsup (fun r : ℝ ↦
        μH[s] (Metric.ball (f x) (lam * r) \ f '' Metric.ball x r) /
          ENNReal.ofReal (2 * lam * r) ^ s) (𝓝[>] 0) <
        (1 / 2 : ℝ≥0∞) * lowerHausdorffDensity s Set.univ (f x))
    {V₁ : Set X} (hV₁ : MeasurableSet V₁) (hV₁pos : 0 < μH[s] V₁) :
    ∃ W ⊆ V₁, MeasurableSet W ∧ 0 < μH[s] W ∧ IsBiLipschitzOn f W := by
  obtain ⟨V₃, hV₃_meas, hV₃_sub, hV₃_inj, hV₃_pos⟩ :=
    exists_measurableSet_injOn_hausdorffMeasure_pos hs hf hX hdavid hV₁ hV₁pos
  have hae := ae_david_hyp_restrict hs hf hX hdavid hV₃_meas
  let lam : ℕ → ℝ := fun i ↦ 1 / ((i : ℝ) + 2)
  let S : ℕ → Set X := fun i ↦ {x ∈ V₃ | ∃ c : ℝ≥0∞,
    (∀ r : ℝ, 0 < r → r < lam i →
      μH[s] (Metric.ball (f x) (lam i * r) \ f '' (V₃ ∩ Metric.ball x r)) /
        ENNReal.ofReal (2 * lam i * r) ^ s < c) ∧
    (∀ r' : ℝ, 0 < r' → r' < lam i →
      c ≤ (1 / 2 : ℝ≥0∞) * ENNReal.ofReal ((1 - lam i) ^ s) *
        (μH[s] (Metric.ball (f x) r') / ENNReal.ofReal (2 * r') ^ s))}
  have hV₃_sub_union : μH[s] (V₃ \ ⋃ i, S i) = 0 := by
    refine measure_eq_zero_iff_ae_notMem.2 (hae.mono fun x hx ⟨hxV₃, hnot⟩ ↦ ?_)
    obtain ⟨i, hi⟩ := exists_nat_mem_sublevel_of_david_hyp hs (hx hxV₃)
    exact hnot (Set.mem_iUnion.2 ⟨i, hxV₃, hi⟩)
  have hex_i : ∃ i : ℕ, 0 < μH[s] (S i) := by
    by_contra! hzero
    have hSi0 : ∀ i, μH[s] (S i) = 0 := fun i ↦ le_antisymm (hzero i) bot_le
    have hunion0 : μH[s] (⋃ i, S i) = 0 :=
      le_antisymm ((measure_iUnion_le S).trans (by simp [hSi0])) bot_le
    have hV₃0 : μH[s] V₃ = 0 := by
      have hle : μH[s] V₃ ≤ μH[s] (V₃ \ ⋃ i, S i) + μH[s] (⋃ i, S i) :=
        (measure_mono (fun x hx ↦ by
          by_cases hxU : x ∈ ⋃ i, S i
          · exact Or.inr hxU
          · exact Or.inl ⟨hx, hxU⟩)).trans (measure_union_le _ _)
      rw [hV₃_sub_union, hunion0, add_zero] at hle
      exact le_antisymm hle bot_le
    exact hV₃_pos.ne' hV₃0
  obtain ⟨i, hSi_pos⟩ := hex_i
  have : TopologicalSpace.SeparableSpace X :=
    TopologicalSpace.isSeparable_univ_iff.1 (isSeparable_of_hausdorffMeasure_ne_top hX.ne)
  have hSi_ne : (S i).Nonempty := nonempty_iff_ne_empty.2 fun h0 ↦ by simp [h0] at hSi_pos
  have hX_ne : Nonempty X := ⟨hSi_ne.some⟩
  obtain ⟨q, hq⟩ := TopologicalSpace.exists_dense_seq X
  have hcov_ball : (⋃ k : ℕ, Metric.ball (q k) (lam i / 2)) = Set.univ := by
    refine Set.eq_univ_of_forall fun x ↦ ?_
    obtain ⟨k, hk⟩ := Metric.denseRange_iff.1 hq x (lam i / 2) (by dsimp [lam]; positivity)
    exact Set.mem_iUnion.2 ⟨k, Metric.mem_ball.2 hk⟩
  have hex_k : ∃ k : ℕ, 0 < μH[s] (S i ∩ Metric.ball (q k) (lam i / 2)) := by
    by_contra! hzero
    have hk0 : ∀ k, μH[s] (S i ∩ Metric.ball (q k) (lam i / 2)) = 0 :=
      fun k ↦ le_antisymm (hzero k) bot_le
    have hSi_eq : S i = ⋃ k : ℕ, S i ∩ Metric.ball (q k) (lam i / 2) := by
      rw [← Set.inter_iUnion, hcov_ball, Set.inter_univ]
    have hSi0 : μH[s] (S i) = 0 := by
      rw [hSi_eq]
      exact le_antisymm ((measure_iUnion_le _).trans (by simp [hk0])) bot_le
    exact hSi_pos.ne' hSi0
  obtain ⟨k, hS'_pos⟩ := hex_k
  set S' : Set X := S i ∩ Metric.ball (q k) (lam i / 2)
  have hS'_sub_Si : S' ⊆ S i := Set.inter_subset_left
  have hS'_sub_V₃ : S' ⊆ V₃ := hS'_sub_Si.trans (Set.sep_subset V₃ _)
  have hlam0 : 0 < lam i := by dsimp [lam]; positivity
  have hS'_diam : Metric.ediam S' ≤ ENNReal.ofReal (lam i) := by
    refine Metric.ediam_le_of_forall_dist_le fun a ha b hb ↦ ?_
    have ha' := Metric.mem_ball.1 ha.2
    have hb' := Metric.mem_ball'.1 hb.2
    linarith [dist_triangle a (q k) b]
  have hD := davidCondition_on_sublevel hs S' hS'_sub_Si hS'_diam
  set kap : ℝ := (1 - lam i ^ 2) * lam i
  have hklam : kap < lam i := by
    dsimp [kap]
    rw [sub_mul, one_mul, sub_lt_self_iff]
    positivity
  have hoverlap_empty : ∀ x y : X,
      f '' (V₃ ∩ Metric.ball x (dist x y / 4)) ∩
        f '' (V₃ ∩ Metric.ball y (dist x y / 4)) = ∅ := by
    intro x y
    rw [Set.eq_empty_iff_forall_notMem]
    rintro z ⟨⟨x', ⟨hx'V, hx'b⟩, rfl⟩, ⟨y', ⟨hy'V, hy'b⟩, hy'eq⟩⟩
    have hxy' : x' = y' := hV₃_inj hx'V hy'V hy'eq.symm
    subst hxy'
    rw [Metric.mem_ball] at hx'b
    rw [Metric.mem_ball] at hy'b
    have htri : dist x y ≤ dist x x' + dist x' y := dist_triangle x x' y
    rw [dist_comm x x'] at htri
    linarith [dist_nonneg (x := x) (y := y)]
  have hanti_S' : ∀ x ∈ S', ∀ y ∈ S',
      (lam i - kap) * (dist x y / 4) ≤ dist (f x) (f y) := by
    intro x hx y hy
    dsimp [kap]
    rcases le_total
        (μH[s] (Metric.ball (f y) (((1 - lam i ^ 2) * lam i) * (dist x y / 4))))
        (μH[s] (Metric.ball (f x) (((1 - lam i ^ 2) * lam i) * (dist x y / 4)))) with hball | hball
    · exact davidCondition_lemma hD hx hy hball
        (by rw [hoverlap_empty x y, measure_empty]; exact bot_le)
        (by rw [hoverlap_empty x y, measure_empty]; exact ENNReal.zero_lt_top)
    · rw [dist_comm x y] at hball
      have hle := davidCondition_lemma hD hy hx hball
        (by rw [hoverlap_empty y x, measure_empty]; exact bot_le)
        (by rw [hoverlap_empty y x, measure_empty]; exact ENNReal.zero_lt_top)
      rwa [dist_comm y x, dist_comm (f y) (f x)] at hle
  have hbi_S' : IsBiLipschitzOn f S' := by
    rw [isBiLipschitzOn_iff]
    let c₀ : ℝ := (lam i - kap) / 4
    have hc₀ : 0 < c₀ := div_pos (sub_pos.2 hklam) (by norm_num)
    let K₁ : ℝ≥0 := ⟨c₀⁻¹, inv_nonneg.2 hc₀.le⟩
    refine ⟨K₁, L, fun x hx y hy ↦ ?_, hf.lipschitzOnWith⟩
    rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg K₁)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : c₀ * dist x y ≤ dist (f x) (f y) := by
      simpa [c₀, mul_div_assoc', mul_comm] using hanti_S' x hx y hy
    exact (le_inv_mul_iff₀ hc₀).2 (by simpa [mul_comm] using h1)
  set W : Set X := closure S' ∩ V₁
  have hW_sub : W ⊆ V₁ := Set.inter_subset_right
  have hW_meas : MeasurableSet W := isClosed_closure.measurableSet.inter hV₁
  have hS'_sub_W : S' ⊆ W := Set.subset_inter subset_closure (hS'_sub_V₃.trans hV₃_sub)
  have hW_pos : 0 < μH[s] W := hS'_pos.trans_le (measure_mono hS'_sub_W)
  have hW_bi : IsBiLipschitzOn f W :=
    (hbi_S'.closure hf.continuous.continuousOn).mono Set.inter_subset_left
  exact ⟨W, hW_sub, hW_meas, hW_pos, hW_bi⟩

end DecompositionSteps

/-! ### Main Qualitative Decomposition Theorem and Intended-Domain Witness -/

section MainTheorem

/-- **Qualitative Lipschitz-to-Bi-Lipschitz Decomposition Theorem.** Let `X` be a complete
Borel metric space, `Y` be a Borel metric space, and `s > 0`. If `f : X → Y` is `L`-Lipschitz,
`μH[s] (Set.univ : Set X) < ⊤`, and for `μH[s]`-almost every `x ∈ X` there exists `0 < lam ≤ 1`
such that `limsup_{r → 0⁺} μH[s] (B(f x, lam * r) \ f '' B(x, r)) / (2 * lam * r)^s <
(1/2) * Θ_*^s(Y, f x)`, then `X` decomposes into a `μH[s]`-null Borel set `N` and a pairwise
disjoint sequence of Borel sets `X_ n` such that `f` is bi-Lipschitz on each `X_ n`. -/
theorem qualitative_lipschitz_bilipschitz_decomposition {X Y : Type*} [MetricSpace X]
    [CompleteSpace X] [MeasurableSpace X] [BorelSpace X] [MetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {s : ℝ} (hs : 0 < s) {L : ℝ≥0} {f : X → Y}
    (hf : LipschitzWith L f) (hX : μH[s] (Set.univ : Set X) < ⊤)
    (hdavid : ∀ᵐ x ∂(μH[s] : Measure X), ∃ lam : ℝ, 0 < lam ∧ lam ≤ 1 ∧
      limsup (fun r : ℝ ↦
        μH[s] (Metric.ball (f x) (lam * r) \ f '' Metric.ball x r) /
          ENNReal.ofReal (2 * lam * r) ^ s) (𝓝[>] 0) <
        (1 / 2 : ℝ≥0∞) * lowerHausdorffDensity s Set.univ (f x)) :
    ∃ (N : Set X) (X_ : ℕ → Set X),
      MeasurableSet N ∧ (∀ n, MeasurableSet (X_ n)) ∧ (∀ n, Disjoint N (X_ n)) ∧
        Pairwise (Disjoint on X_) ∧ Set.univ = N ∪ ⋃ n, X_ n ∧
        μH[s] N = 0 ∧ ∀ n, IsBiLipschitzOn f (X_ n) := by
  let P : Set X → Prop := fun W ↦ MeasurableSet W ∧ IsBiLipschitzOn f W
  have hP_empty : P ∅ := ⟨MeasurableSet.empty, ⟨1, 1, by simp⟩⟩
  have hP_meas : ∀ W, P W → MeasurableSet W := fun _ hW ↦ hW.1
  have hP_step : ∀ B : Set X, MeasurableSet B → 0 < μH[s] B →
      ∃ W ⊆ B, P W ∧ 0 < μH[s] W := by
    intro B hBm hBpos
    obtain ⟨W, hWB, hWm, hWpos, hWbi⟩ :=
      exists_measurableSet_biLipschitzOn_hausdorffMeasure_pos hs hf hX hdavid hBm hBpos
    exact ⟨W, hWB, ⟨hWm, hWbi⟩, hWpos⟩
  obtain ⟨N, X_, hNm, hXm, hdisj, hpair, huniv, hN0, hP⟩ :=
    PaperLib.MeasureTheory.exists_countable_pairwiseDisjoint_measurableSet_exhaustion_univ
      (μH[s] : Measure X) hX P hP_empty hP_meas hP_step
  exact ⟨N, X_, hNm, hXm, hdisj, hpair, huniv, hN0, fun n ↦ (hP n).2⟩

private lemma lowerHausdorffDensity_one_univ_real (y : ℝ) :
    lowerHausdorffDensity 1 Set.univ y = 1 := by
  rw [lowerHausdorffDensity_def]
  refine Tendsto.liminf_eq ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  rw [Set.inter_univ, Real.ball_eq_Ioo, hausdorffMeasure_real, Real.volume_Ioo,
    ENNReal.rpow_one, show (y + r) - (y - r) = 2 * r by ring]
  have hne0 : ENNReal.ofReal (2 * r) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  exact (ENNReal.div_self hne0 ENNReal.ofReal_ne_top).symm

/-- **Intended-Domain Witness.** The non-injective `1`-Lipschitz map
`f : Set.Icc (-1 : ℝ) 1 → ℝ`, `f x = |x.1|`, satisfies all hypotheses of
`qualitative_lipschitz_bilipschitz_decomposition` at `s = 1`, yielding a countable Borel
bi-Lipschitz decomposition of `Set.Icc (-1 : ℝ) 1`. -/
theorem qualitative_lipschitz_bilipschitz_decomposition_witness :
    let X := Set.Icc (-1 : ℝ) 1
    let f : X → ℝ := fun x ↦ |x.1|
    ¬ Function.Injective f ∧
      ∃ (N : Set X) (X_ : ℕ → Set X),
        MeasurableSet N ∧ (∀ n, MeasurableSet (X_ n)) ∧ (∀ n, Disjoint N (X_ n)) ∧
          Pairwise (Disjoint on X_) ∧ Set.univ = N ∪ ⋃ n, X_ n ∧
          (μH[(1 : ℝ)] : Measure X) N = 0 ∧ ∀ n, IsBiLipschitzOn f (X_ n) := by
  intro X f
  refine ⟨fun hinj ↦ ?_, ?_⟩
  · have h1 : f ⟨-1, ⟨by norm_num, by norm_num⟩⟩ = f ⟨1, ⟨by norm_num, by norm_num⟩⟩ := by
      simp [f]
    have h2 : (⟨-1, ⟨by norm_num, by norm_num⟩⟩ : X) = ⟨1, ⟨by norm_num, by norm_num⟩⟩ := hinj h1
    have h3 : (-1 : ℝ) = 1 := congrArg Subtype.val h2
    norm_num at h3
  have hf : LipschitzWith 1 f := LipschitzWith.mk_one fun x y ↦ by
    simpa [f, Real.dist_eq, Subtype.dist_eq] using abs_abs_sub_abs_le_abs_sub x.1 y.1
  have hX : μH[(1 : ℝ)] (Set.univ : Set X) < ⊤ := by
    have him : μH[(1 : ℝ)] (Subtype.val '' (Set.univ : Set X)) =
        μH[(1 : ℝ)] (Set.univ : Set X) :=
      isometry_subtype_coe.hausdorffMeasure_image (Or.inl zero_le_one) Set.univ
    rw [← him, Subtype.coe_image_univ, hausdorffMeasure_real, Real.volume_Icc]
    simp
  have hdavid : ∀ᵐ x ∂(μH[(1 : ℝ)] : Measure X), ∃ lam : ℝ, 0 < lam ∧ lam ≤ 1 ∧
      limsup (fun r : ℝ ↦
        μH[(1 : ℝ)] (Metric.ball (f x) (lam * r) \ f '' Metric.ball x r) /
          ENNReal.ofReal (2 * lam * r) ^ (1 : ℝ)) (𝓝[>] 0) <
        (1 / 2 : ℝ≥0∞) * lowerHausdorffDensity 1 Set.univ (f x) := by
    let bad : Set X := {x : X | x.1 = -1 ∨ x.1 = 0 ∨ x.1 = 1}
    have hbad0 : μH[(1 : ℝ)] bad = 0 := by
      have him : μH[(1 : ℝ)] (Subtype.val '' bad) = μH[(1 : ℝ)] bad :=
        isometry_subtype_coe.hausdorffMeasure_image (Or.inl zero_le_one) bad
      have hsub : Subtype.val '' bad ⊆ ({-1, 0, 1} : Set ℝ) := by
        rintro t ⟨x, hx, rfl⟩
        exact hx
      have hfin_bad : ({-1, 0, 1} : Set ℝ).Finite := by simp
      have hvol0 : μH[(1 : ℝ)] ({-1, 0, 1} : Set ℝ) = 0 := by
        rw [hausdorffMeasure_real]
        exact hfin_bad.measure_zero volume
      exact le_antisymm (him ▸ (measure_mono hsub).trans_eq hvol0) bot_le
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hbad0] with x hxbad
    have hx_ne1 : x.1 ≠ -1 := fun h ↦ hxbad (Or.inl h)
    have hx_ne0 : x.1 ≠ 0 := fun h ↦ hxbad (Or.inr (Or.inl h))
    have hx_ne2 : x.1 ≠ 1 := fun h ↦ hxbad (Or.inr (Or.inr h))
    have hx_gt : -1 < x.1 := lt_of_le_of_ne x.2.1 hx_ne1.symm
    have hx_lt : x.1 < 1 := lt_of_le_of_ne x.2.2 hx_ne2
    refine ⟨1, zero_lt_one, le_rfl, ?_⟩
    rw [lowerHausdorffDensity_one_univ_real]
    let δ : ℝ := min (min (x.1 + 1) (1 - x.1)) |x.1|
    have hδ : 0 < δ := lt_min (lt_min (by linarith) (by linarith)) (abs_pos.2 hx_ne0)
    have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ),
        μH[(1 : ℝ)] (Metric.ball (f x) (1 * r) \ f '' Metric.ball x r) /
          ENNReal.ofReal (2 * 1 * r) ^ (1 : ℝ) = 0 := by
      filter_upwards [Ioo_mem_nhdsGT hδ] with r ⟨_, hrδ⟩
      have hsub : Metric.ball (f x) (1 * r) ⊆ f '' Metric.ball x r := by
        intro y hy
        rw [one_mul, Metric.mem_ball, Real.dist_eq] at hy
        have h1 : r < x.1 + 1 := hrδ.trans_le ((min_le_left _ _).trans (min_le_left _ _))
        have h2 : r < 1 - x.1 := hrδ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
        have h3 : r < |x.1| := hrδ.trans_le (min_le_right (min (x.1 + 1) (1 - x.1)) |x.1|)
        rcases lt_or_gt_of_ne hx_ne0 with hxneg | hxpos
        · have hfx : f x = -x.1 := abs_of_neg hxneg
          rw [hfx] at hy
          have hy_pos : 0 < y := by
            have : |x.1| = -x.1 := abs_of_neg hxneg
            linarith [abs_lt.1 hy]
          have hz_mem : -y ∈ Set.Icc (-1 : ℝ) 1 := by
            rcases abs_lt.1 hy with ⟨hyl, hyu⟩
            constructor <;> linarith
          refine ⟨⟨-y, hz_mem⟩, Metric.mem_ball.2 ?_, ?_⟩
          · rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
            rcases abs_lt.1 hy with ⟨hyl, hyu⟩
            constructor <;> linarith
          · dsimp [f]
            rw [abs_neg, abs_of_pos hy_pos]
        · have hfx : f x = x.1 := abs_of_pos hxpos
          rw [hfx] at hy
          have hy_pos : 0 < y := by
            have : |x.1| = x.1 := abs_of_pos hxpos
            linarith [abs_lt.1 hy]
          have hz_mem : y ∈ Set.Icc (-1 : ℝ) 1 := by
            rcases abs_lt.1 hy with ⟨hyl, hyu⟩
            constructor <;> linarith
          refine ⟨⟨y, hz_mem⟩, Metric.mem_ball.2 ?_, ?_⟩
          · rw [Subtype.dist_eq, Real.dist_eq]
            exact hy
          · dsimp [f]
            exact abs_of_pos hy_pos
      rw [Set.sdiff_eq_empty.2 hsub, measure_empty, ENNReal.zero_div]
    have hlim0 : limsup (fun r : ℝ ↦
        μH[(1 : ℝ)] (Metric.ball (f x) (1 * r) \ f '' Metric.ball x r) /
          ENNReal.ofReal (2 * 1 * r) ^ (1 : ℝ)) (𝓝[>] 0) = 0 :=
      (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)).limsup_eq
    rw [hlim0, mul_one]
    norm_num
  exact qualitative_lipschitz_bilipschitz_decomposition zero_lt_one hf hX hdavid

end MainTheorem

end Papers.arxiv_2404_01310

end
