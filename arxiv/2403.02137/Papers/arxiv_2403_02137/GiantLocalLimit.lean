module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Remco van der Hofstad, Manish Pandey, "Are
   giants in random digraphs `almost' local?", arXiv:2403.02137,
   https://arxiv.org/abs/2403.02137, DOI: https://doi.org/10.1214/25-ECP694. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02137.GiantSubsetLimit
public import Papers.arxiv_2403_02137.GiantOutDeg
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Degrees and Internal Edges of the Giant SCC (Theorem 1.3)

This module proves Theorem 1.3 (`thm: given degree vertices in giant`) of `arXiv:2403.02137v1`
(*Are giants in random digraphs `almost' local?* by Remco van der Hofstad and Manish Pandey),
building on `GiantSubsetLimit` (Theorem 1.4 and general giant local limits), `UniformRootUI`, and
`GiantOutDeg`:

1. **Degree-pair counts in `\mathscr{C}_{\max}`**: `giantDegCount`, `degBoxFinset`, `degPairSet`,
   `giantHalfDegSum`, `giantDegCount_prop_tendstoInProb` (`eq: First`).
2. **Repaired Part 2 limits (both half-degree sum and internal arc density)**:
   `giantHalfDegSum_prop_tendstoInProb` and `giantInduceArcCount_prop_tendstoInProb`.

## Main declarations

- `Papers.«arxiv-2403.02137».giantDegCount`, `Papers.«arxiv-2403.02137».degBoxFinset`,
  `Papers.«arxiv-2403.02137».degPairSet`, `Papers.«arxiv-2403.02137».giantHalfDegSum`
- `Papers.«arxiv-2403.02137».giantDegCount_prop_tendstoInProb`,
  `Papers.«arxiv-2403.02137».giantHalfDegSum_prop_tendstoInProb`,
  `Papers.«arxiv-2403.02137».giantInduceArcCount_prop_tendstoInProb`

## Source correspondence

- `arxiv_submission_version.tex` (`arXiv:2403.02137v1`):
  - `thm: given degree vertices in giant` (lines 370-378, 745-785):
    `giantDegCount_prop_tendstoInProb`, `giantHalfDegSum_prop_tendstoInProb`,
    `giantInduceArcCount_prop_tendstoInProb`.
-/

public section

namespace Papers.arxiv_2403_02137

open Filter Finset Function MeasureTheory Topology
open scoped BoundedContinuousFunction ENNReal NNReal

section Theorem1_3_GiantDegreesAndEdges

/-- Number `v_1(l, m)` of vertices `v ∈ maxSCCFinset D` with `D.inDegree v = l` and
`D.outDegree v = m`. -/
noncomputable def giantDegCount {V : Type*} [Fintype V] (D : Digraph V) (l m : ℕ) : ℕ := by
  classical exact #{v ∈ maxSCCFinset D | D.inDegree v = l ∧ D.outDegree v = m}

lemma giantDegCount_def {V : Type*} [Fintype V] (D : Digraph V) (l m : ℕ) :
    giantDegCount D l m = by
      classical exact #{v ∈ maxSCCFinset D | D.inDegree v = l ∧ D.outDegree v = m} := by
  classical rfl

theorem giantDegCount_le_maxSCCSize {V : Type*} [Fintype V] (D : Digraph V) (l m : ℕ) :
    giantDegCount D l m ≤ maxSCCSize D := by
  classical
  rw [giantDegCount_def, ← card_maxSCCFinset D]; exact Finset.card_filter_le _ _

theorem giantDegCount_le_card {V : Type*} [Fintype V] (D : Digraph V) (l m : ℕ) :
    giantDegCount D l m ≤ Fintype.card V :=
  (giantDegCount_le_maxSCCSize D l m).trans (maxSCCSize_le_card D)

theorem giantDegCount_eq_sum_ite {V : Type*} [Fintype V] (D : Digraph V) (l m : ℕ) :
    (giantDegCount D l m : ℝ) = ∑ v ∈ maxSCCFinset D, by
      classical exact if D.inDegree v = l ∧ D.outDegree v = m then (1 : ℝ) else 0 := by
  classical
  rw [giantDegCount_def, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp

/-- Finite set of degree pairs `(l, m)` with `l + m ≤ N`. -/
def degBoxFinset (N : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter fun p ↦ p.1 + p.2 ≤ N

@[simp, grind =] theorem mem_degBoxFinset_iff {N : ℕ} {p : ℕ × ℕ} :
    p ∈ degBoxFinset N ↔ p.1 + p.2 ≤ N := by
  simp only [degBoxFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨⟨by omega, by omega⟩, h⟩⟩

theorem sum_giantDegCount_filter_eq {V : Type*} [Fintype V] (D : Digraph V) (N : ℕ) :
    ∑ p ∈ degBoxFinset N, ((p.1 : ℝ) + (p.2 : ℝ)) * (giantDegCount D p.1 p.2 : ℝ) =
      ∑ v ∈ (maxSCCFinset D).filter (fun v ↦ D.inDegree v + D.outDegree v ≤ N),
        ((D.inDegree v : ℝ) + (D.outDegree v : ℝ)) := by
  classical
  let S := (maxSCCFinset D).filter fun v ↦ D.inDegree v + D.outDegree v ≤ N
  rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := degBoxFinset N)
    (g := fun v ↦ (D.inDegree v, D.outDegree v))
    (fun v hv ↦ mem_degBoxFinset_iff.mpr (Finset.mem_filter.mp hv).2)
    (fun v ↦ ((D.inDegree v : ℝ) + (D.outDegree v : ℝ)))]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp_le := mem_degBoxFinset_iff.mp hp
  have hfilt : S.filter (fun v ↦ (D.inDegree v, D.outDegree v) = p) =
      (maxSCCFinset D).filter (fun v ↦ D.inDegree v = p.1 ∧ D.outDegree v = p.2) := by
    ext v; simp only [S, Finset.mem_filter, Prod.ext_iff]
    exact ⟨fun ⟨⟨hv, _⟩, h1, h2⟩ ↦ ⟨hv, h1, h2⟩, fun ⟨hv, h1, h2⟩ ↦ ⟨⟨hv, by omega⟩, h1, h2⟩⟩
  rw [hfilt, Finset.sum_congr rfl (fun v hv ↦ by
      rcases (Finset.mem_filter.mp hv).2 with ⟨h1, h2⟩; rw [h1, h2]),
    Finset.sum_const, nsmul_eq_mul, mul_comm, giantDegCount_def]

theorem sum_giantDegCount_compl_eq {V : Type*} [Fintype V] (D : Digraph V) (N : ℕ) :
    (∑ v ∈ maxSCCFinset D, ((D.inDegree v : ℝ) + (D.outDegree v : ℝ))) -
      ∑ p ∈ degBoxFinset N, ((p.1 : ℝ) + (p.2 : ℝ)) * (giantDegCount D p.1 p.2 : ℝ) =
      ∑ v ∈ (maxSCCFinset D).filter (fun v ↦ N < D.inDegree v + D.outDegree v),
        ((D.inDegree v : ℝ) + (D.outDegree v : ℝ)) := by
  classical
  rw [sum_giantDegCount_filter_eq]
  have hsplit := Finset.sum_filter_add_sum_filter_not (maxSCCFinset D)
    (fun v ↦ D.inDegree v + D.outDegree v ≤ N) (fun v ↦ ((D.inDegree v : ℝ) + (D.outDegree v : ℝ)))
  rw [show (maxSCCFinset D).filter (fun v ↦ ¬ D.inDegree v + D.outDegree v ≤ N) =
      (maxSCCFinset D).filter (fun v ↦ N < D.inDegree v + D.outDegree v) by ext v; simp [not_le]]
    at hsplit
  linarith

/-- Root degree pair event `{x | inDegreeSpace x = l ∧ outDegreeSpace x = m}`. -/
def degPairSet (l m : ℕ) : Set RootedDigraphSpace :=
  {x : RootedDigraphSpace | inDegreeSpace x = l ∧ outDegreeSpace x = m}

@[simp, grind =] theorem mem_degPairSet_iff {l m : ℕ} {x : RootedDigraphSpace} :
    x ∈ degPairSet l m ↔ inDegreeSpace x = l ∧ outDegreeSpace x = m := by rfl

theorem degPairSet_invariant (l m : ℕ) {x y : RootedDigraphSpace}
    (h : ballClass 2 (by omega) x = ballClass 2 (by omega) y) :
    x ∈ degPairSet l m ↔ y ∈ degPairSet l m := by
  simp [mem_degPairSet_iff, inDegreeSpace_eq_of_ballClass_eq le_rfl h,
    outDegreeSpace_eq_of_ballClass_eq le_rfl h]

theorem measurableSet_degPairSet (l m : ℕ) : MeasurableSet (degPairSet l m) :=
  measurableSet_of_ballClass (r := 2) (by omega) fun _ _ h ↦ degPairSet_invariant l m h

/-- Half-degree sum `(1 / 2) ∑_{v ∈ \mathscr{C}_{\max}} (d_v^- + d_v^+)`. -/
noncomputable def giantHalfDegSum {V : Type*} [Fintype V] (D : Digraph V) : ℝ :=
  (1 / 2 : ℝ) * ∑ v ∈ maxSCCFinset D, ((D.inDegree v : ℝ) + (D.outDegree v : ℝ))

lemma giantHalfDegSum_def {V : Type*} [Fintype V] (D : Digraph V) :
    giantHalfDegSum D =
      (1 / 2 : ℝ) * ∑ v ∈ maxSCCFinset D, ((D.inDegree v : ℝ) + (D.outDegree v : ℝ)) := by rfl

private lemma degTrunc_integral_eq (μ : Measure RootedDigraphSpace) [IsFiniteMeasure μ] (N : ℕ) :
    (1 / 2 : ℝ) * ∑ p ∈ degBoxFinset N,
      ((p.1 : ℝ) + (p.2 : ℝ)) * μ.real (infInOutSet ∩ degPairSet p.1 p.2) =
      (1 / 2 : ℝ) * ∫ x in infInOutSet,
        ({x | inDegreeSpace x + outDegreeSpace x ≤ N} : Set RootedDigraphSpace).indicator
          (fun x ↦ (inDegreeSpace x : ℝ) + (outDegreeSpace x : ℝ)) x ∂μ := by
  congr 1
  have hfun_eq :
      ({x | inDegreeSpace x + outDegreeSpace x ≤ N} : Set RootedDigraphSpace).indicator
        (fun x ↦ (inDegreeSpace x : ℝ) + (outDegreeSpace x : ℝ)) =
      fun x ↦ ∑ p ∈ degBoxFinset N,
        (degPairSet p.1 p.2).indicator (fun _ ↦ (p.1 : ℝ) + (p.2 : ℝ)) x := by
    ext x
    classical
    by_cases hx : inDegreeSpace x + outDegreeSpace x ≤ N
    · rw [Finset.sum_eq_single (inDegreeSpace x, outDegreeSpace x)]
      · simp [Set.indicator_of_mem (show x ∈ {y | inDegreeSpace y + outDegreeSpace y ≤ N} from hx),
          mem_degPairSet_iff]
      · intro p _ hne; simp [show x ∉ degPairSet p.1 p.2 from fun hm ↦
          hne (Prod.ext (mem_degPairSet_iff.mp hm).1.symm (mem_degPairSet_iff.mp hm).2.symm)]
      · exact fun hnot ↦ absurd (mem_degBoxFinset_iff.mpr hx) hnot
    · rw [Set.indicator_of_notMem hx]; symm; refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hp_le := mem_degBoxFinset_iff.mp hp
      simp [show x ∉ degPairSet p.1 p.2 from fun hm ↦ by
        rcases mem_degPairSet_iff.mp hm with ⟨h1, h2⟩; omega]
  rw [hfun_eq, MeasureTheory.integral_finsetSum (degBoxFinset N)
    fun _ _ ↦ (integrable_const _).indicator (measurableSet_degPairSet _ _)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [MeasureTheory.integral_indicator (measurableSet_degPairSet p.1 p.2),
    MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real_def, Measure.real_def,
    Measure.restrict_apply (measurableSet_degPairSet p.1 p.2), Set.inter_comm]; ring

private lemma giantHalfDegSum_sub_trunc_le {n : ℕ} (D : Digraph (Fin n)) (N : ℕ) :
    0 ≤ giantHalfDegSum D / (n : ℝ) - (1 / 2 : ℝ) * ∑ p ∈ degBoxFinset N,
        ((p.1 : ℝ) + (p.2 : ℝ)) * ((giantDegCount D p.1 p.2 : ℝ) / (n : ℝ)) ∧
    giantHalfDegSum D / (n : ℝ) - (1 / 2 : ℝ) * ∑ p ∈ degBoxFinset N,
        ((p.1 : ℝ) + (p.2 : ℝ)) * ((giantDegCount D p.1 p.2 : ℝ) / (n : ℝ)) ≤
      (1 / 2 : ℝ) * ((n : ℝ)⁻¹ * ∑ v : Fin n,
        if (N : ℝ) < (D.inDegree v : ℝ) + (D.outDegree v : ℝ) then
          (D.inDegree v : ℝ) + (D.outDegree v : ℝ) else 0) := by
  classical
  have hS_eq : (1 / 2 : ℝ) * ∑ p ∈ degBoxFinset N, ((p.1 : ℝ) + (p.2 : ℝ)) *
      ((giantDegCount D p.1 p.2 : ℝ) / (n : ℝ)) = (1 / 2 : ℝ) * (n : ℝ)⁻¹ *
      ∑ p ∈ degBoxFinset N, ((p.1 : ℝ) + (p.2 : ℝ)) * (giantDegCount D p.1 p.2 : ℝ) := by
    simp only [div_eq_inv_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hdiff : giantHalfDegSum D / (n : ℝ) - (1 / 2 : ℝ) * ∑ p ∈ degBoxFinset N,
      ((p.1 : ℝ) + (p.2 : ℝ)) * ((giantDegCount D p.1 p.2 : ℝ) / (n : ℝ)) =
      (1 / 2 : ℝ) * (n : ℝ)⁻¹ * ∑ v ∈ (maxSCCFinset D).filter
        (fun v ↦ N < D.inDegree v + D.outDegree v), ((D.inDegree v : ℝ) + (D.outDegree v : ℝ)) := by
    rw [hS_eq, giantHalfDegSum_def, ← sum_giantDegCount_compl_eq D N, div_eq_inv_mul]; ring
  refine ⟨by rw [hdiff]; exact mul_nonneg (mul_nonneg (by norm_num) (inv_nonneg.mpr
    (Nat.cast_nonneg n))) (Finset.sum_nonneg fun _ _ ↦ by positivity), ?_⟩
  rw [hdiff, mul_assoc]; refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((Finset.sum_le_sum fun v hv ↦ by
      have hlt : (N : ℝ) < (D.inDegree v : ℝ) + (D.outDegree v : ℝ) := by
        exact_mod_cast (Finset.mem_filter.mp hv).2
      simp [hlt]).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun _ _ _ ↦ by split_ifs <;> positivity)) (inv_nonneg.mpr (Nat.cast_nonneg n))) (by norm_num)

section Thm13Prob
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : (n : ℕ) → Ω → Digraph (Fin n)}

/-- **Theorem 1.3, Part 1** (`thm: given degree vertices in giant`, `eq: First`):
`v_1(l, m) / n →_{\mathbb{P}} \mu(|\mathscr{C}_o^-| = |\mathscr{C}_o^+| = \infty, D_o = (l, m))`. -/
theorem giantDegCount_prop_tendstoInProb (hGm : ∀ n, IsRandomDigraph (G n))
    {μ : ProbabilityMeasure RootedDigraphSpace} (hconv : TendstoFBLocalInProb P G μ)
    (hcond : AlmostLocalGiantCond P G) (l m : ℕ) :
    TendstoInProb P (fun n ω ↦ (giantDegCount (G n ω) l m : ℝ) / (n : ℝ))
      (fun _ ↦ (μ : Measure RootedDigraphSpace).real (infInOutSet ∩ degPairSet l m)) := by
  refine (giantProp_of_ballClass_tendstoInProb hGm hconv hcond (r := 2) (by omega)
    (degPairSet l m) fun _ _ hxy ↦ degPairSet_invariant l m hxy).congr
    (fun n ↦ Eventually.of_forall fun ω ↦ ?_) EventuallyEq.rfl
  classical
  dsimp only; rw [giantSubsetProp_def, div_eq_inv_mul, giantDegCount_eq_sum_ite, Fintype.card_fin]
  congr 1; exact Finset.sum_congr rfl fun v _ ↦ by
    simp [mem_degPairSet_iff, inDegreeSpace_finToRootedDigraphSpace,
      outDegreeSpace_finToRootedDigraphSpace]

/-- **Theorem 1.3, Part 2 (half-degree sum repair)**: under uniform integrability of `randInDeg`
and `randOutDeg`, `giantHalfDegSum (G n ω) / n →_{\mathbb{P}} (1 / 2) \mathbb{E}_\mu[(D_o^- +
D_o^+) \mathbbm{1}_{\{|\mathscr{C}_o^-| = |\mathscr{C}_o^+| = \infty\}}]`. -/
theorem giantHalfDegSum_prop_tendstoInProb (hGm : ∀ n, IsRandomDigraph (G n))
    {μ : ProbabilityMeasure RootedDigraphSpace} (hconv : TendstoFBLocalInProb P G μ)
    (hcond : AlmostLocalGiantCond P G)
    (hUI_in : UniformIntegrable (randInDeg G) 1 (P.prod rootLaw))
    (hUI_out : UniformIntegrable (randOutDeg G) 1 (P.prod rootLaw)) :
    TendstoInProb P (fun n ω ↦ giantHalfDegSum (G n ω) / (n : ℝ))
      (fun _ ↦ (1 / 2 : ℝ) * ∫ x in infInOutSet,
        ((inDegreeSpace x : ℝ) + (outDegreeSpace x : ℝ)) ∂(μ : Measure RootedDigraphSpace)) := by
  let μm : Measure RootedDigraphSpace := μ
  let L : ℝ := (1 / 2 : ℝ) *
    ∫ x in infInOutSet, ((inDegreeSpace x : ℝ) + (outDegreeSpace x : ℝ)) ∂μm
  let B : ℕ → Set RootedDigraphSpace := fun N ↦ {x | inDegreeSpace x + outDegreeSpace x ≤ N}
  have hBm : ∀ N, MeasurableSet (B N) := fun N ↦ measurableSet_of_ballClass (r := 2) (by omega)
    fun _ _ hxy ↦ by simp [B, inDegreeSpace_eq_of_ballClass_eq le_rfl hxy,
      outDegreeSpace_eq_of_ballClass_eq le_rfl hxy]
  have hIntDeg : Integrable (fun x ↦ (inDegreeSpace x : ℝ) + (outDegreeSpace x : ℝ)) μm :=
    (integrable_inDegreeSpace_of_uniformIntegrable hGm hconv hUI_in).add
      (integrable_outDegreeSpace_of_uniformIntegrable hGm hconv hUI_out)
  have htend_dom : Tendsto (fun N ↦ (1 / 2 : ℝ) * ∫ x in infInOutSet,
      (B N).indicator (fun x ↦ (inDegreeSpace x : ℝ) + (outDegreeSpace x : ℝ)) x ∂μm)
      atTop (𝓝 L) :=
    tendsto_const_nhds.mul (tendsto_integral_of_dominated_convergence
      (fun x ↦ (inDegreeSpace x : ℝ) + (outDegreeSpace x : ℝ))
      (fun N ↦ (hIntDeg.aestronglyMeasurable.indicator (hBm N)).restrict) hIntDeg.integrableOn
      (fun N ↦ Eventually.of_forall fun x ↦ by
        by_cases hx : x ∈ B N
        · simp only [Set.indicator_of_mem hx]; rw [Real.norm_of_nonneg (by positivity)]
        · rw [Set.indicator_of_notMem hx, norm_zero]; positivity)
      (Eventually.of_forall fun x ↦ tendsto_atTop_of_eventually_const
        (i₀ := inDegreeSpace x + outDegreeSpace x) fun N hN ↦ by simp [B, hN]))
  rw [tendstoInProb_iff_measureReal]; intro ε hε; rw [Metric.tendsto_atTop]; intro η hη
  obtain ⟨N₁, hN₁⟩ := exists_sumDeg_tail_prob_le hGm hUI_in hUI_out (2 * ε / 3) (η / 3)
    (by positivity) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp htend_dom (ε / 3) (by positivity)
  let N : ℕ := max N₁ N₂
  let S_N : ℕ → Ω → ℝ := fun n ω ↦ (1 / 2 : ℝ) * ∑ p ∈ degBoxFinset N,
    ((p.1 : ℝ) + (p.2 : ℝ)) * ((giantDegCount (G n ω) p.1 p.2 : ℝ) / (n : ℝ))
  let L_N : ℝ := (1 / 2 : ℝ) * ∑ p ∈ degBoxFinset N,
    ((p.1 : ℝ) + (p.2 : ℝ)) * μm.real (infInOutSet ∩ degPairSet p.1 p.2)
  have hLN : |L_N - L| < ε / 3 := by
    dsimp only [L_N]; rw [degTrunc_integral_eq μm N]
    simpa [Real.dist_eq] using hN₂ N (le_max_right N₁ N₂)
  have hSN := (tendstoInProb_finset_sum (degBoxFinset N)
    (fun p n ω ↦ ((p.1 : ℝ) + (p.2 : ℝ)) * ((giantDegCount (G n ω) p.1 p.2 : ℝ) / (n : ℝ)))
    (fun p _ ↦ ((p.1 : ℝ) + (p.2 : ℝ)) * μm.real (infInOutSet ∩ degPairSet p.1 p.2))
    fun p _ ↦ (giantDegCount_prop_tendstoInProb hGm hconv hcond p.1 p.2).const_mul _).const_mul
    (1 / 2 : ℝ)
  obtain ⟨M₀, hM₀⟩ := eventually_prob_real_sub_lt hSN (ε / 3) (η / 3)
    (by positivity) (by positivity)
  refine ⟨M₀, fun n hn ↦ ?_⟩
  have hsub : {ω | ε ≤ |giantHalfDegSum (G n ω) / (n : ℝ) - L|} ⊆
      {ω | ε / 3 ≤ |S_N n ω - L_N|} ∪ {ω | 2 * ε / 3 ≤ (n : ℝ)⁻¹ * ∑ v : Fin n,
        if (N : ℝ) < ((G n ω).inDegree v : ℝ) + ((G n ω).outDegree v : ℝ) then
          ((G n ω).inDegree v : ℝ) + ((G n ω).outDegree v : ℝ) else 0} := by
    intro ω hω; by_contra hnot
    simp only [Set.mem_ofPred_eq, Set.mem_union, not_or, not_le] at hω hnot
    have hbd := giantHalfDegSum_sub_trunc_le (G n ω) N
    have h1 := abs_add_le (giantHalfDegSum (G n ω) / (n : ℝ) - S_N n ω) (S_N n ω - L_N)
    have h2 := abs_add_le (giantHalfDegSum (G n ω) / (n : ℝ) - L_N) (L_N - L)
    dsimp only [S_N] at h1
    rw [abs_of_nonneg hbd.1, sub_add_sub_cancel] at h1; rw [sub_add_sub_cancel] at h2
    linarith [hnot.1, hnot.2, hbd.2]
  have hle := (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    (add_le_add (hM₀ n hn).le (hN₁ N (le_max_left N₁ N₂) n)))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]; linarith

private lemma giantInduce_arcCount_zero (hGm : ∀ n, IsRandomDigraph (G n))
    {μ : ProbabilityMeasure RootedDigraphSpace} (hconv : TendstoFBLocalInProb P G μ)
    (hUI_out : UniformIntegrable (randOutDeg G) 1 (P.prod rootLaw)) (hζ0 : survivalProb μ = 0) :
    TendstoInProb P
      (fun n ω ↦ (((G n ω).induce (maxSCCFinset (G n ω) : Set (Fin n))).arcCount : ℝ) / (n : ℝ))
      (fun _ ↦ ∫ x in infInOutSet,
        (giantOutDegSpace x : ℝ) ∂(μ : Measure RootedDigraphSpace)) := by
  have hμ0 : (μ : Measure RootedDigraphSpace) infInOutSet = 0 := by
    have hsr : (μ : Measure RootedDigraphSpace).real infInOutSet = 0 := (survivalProb_def μ) ▸ hζ0
    rw [Measure.real_def] at hsr
    by_contra hne; have := ENNReal.toReal_pos hne (measure_ne_top _ _); linarith
  have hI0 :
      ∫ x in infInOutSet, (giantOutDegSpace x : ℝ) ∂(μ : Measure RootedDigraphSpace) = 0 := by
    rw [Measure.restrict_eq_zero.mpr hμ0, integral_zero_measure]
  rw [tendstoInProb_iff_measureReal]; intro ε hε; rw [Metric.tendsto_atTop]; intro η hη
  obtain ⟨M, hM⟩ := exists_outDeg_tail_prob_le hGm hUI_out (ε / 2) (η / 2)
    (half_pos hε) (half_pos hη)
  obtain ⟨N₀, hN₀⟩ := eventually_prob_real_sub_lt
    ((maxSCCSize_prop_tendstoInProb_zero_of_survivalProb_eq_zero hconv hζ0).const_mul (M : ℝ))
    (ε / 2) (η / 3) (half_pos hε) (by positivity)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hsub : {ω | ε ≤ |(((G n ω).induce (maxSCCFinset (G n ω) : Set (Fin n))).arcCount : ℝ) /
        (n : ℝ) - ∫ x in infInOutSet,
          (giantOutDegSpace x : ℝ) ∂(μ : Measure RootedDigraphSpace)|} ⊆
      {ω | ε / 2 ≤ |(M : ℝ) * ((maxSCCSize (G n ω) : ℝ) / (n : ℝ)) - (M : ℝ) * 0|} ∪
      {ω | ε / 2 ≤ (n : ℝ)⁻¹ * ∑ v : Fin n,
        if (M : ℝ) < ((G n ω).outDegree v : ℝ) then ((G n ω).outDegree v : ℝ) else 0} := by
    intro ω hω; by_contra hnot
    simp only [Set.mem_ofPred_eq, Set.mem_union, not_or, not_le, mul_zero, sub_zero, hI0]
      at hω hnot
    have harc_le : (((G n ω).induce (maxSCCFinset (G n ω) : Set (Fin n))).arcCount : ℝ) ≤
        ∑ u ∈ maxSCCFinset (G n ω), ((G n ω).outDegree u : ℝ) :=
      (by exact_mod_cast induce_maxSCCFinset_arcCount_le (G n ω) (Nat.zero_le _) :
        _ ≤ ∑ u ∈ maxSCCFinset (G n ω),
          (giantOutDegApproxSpace 0 (finToRootedDigraphSpace (G n ω) u) : ℝ)).trans
        (Finset.sum_le_sum fun u _ ↦ by
          exact_mod_cast (giantOutDegApproxSpace_le_outDegreeSpace 0 _).trans_eq
            (outDegreeSpace_finToRootedDigraphSpace _ _))
    have hmul := mul_le_mul_of_nonneg_left
      ((harc_le.trans (sum_subset_deg_le (maxSCCFinset (G n ω)) (G n ω).outDegree M)).trans_eq
        (by rw [card_maxSCCFinset]))
      (inv_nonneg.mpr (Nat.cast_nonneg n))
    rw [← div_eq_inv_mul, mul_add, ← mul_assoc, mul_comm (n : ℝ)⁻¹ (M : ℝ), mul_assoc,
      ← div_eq_inv_mul] at hmul
    rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))] at hω
    rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))] at hnot
    linarith [hnot.1, hnot.2]
  have hle := (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    (add_le_add (hN₀ n hn).le (hM M le_rfl n)))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]; linarith

/-- **Theorem 1.3, Part 3 (exact internal arc density repair)**: under uniform integrability of
`randInDeg` and `randOutDeg`, `|E(\mathscr{C}_{\max})| / n →_{\mathbb{P}} \mathbb{E}_\mu[d_{o,
\mathrm{giant}}^+ \mathbbm{1}_{\{|\mathscr{C}_o^-| = |\mathscr{C}_o^+| = \infty\}}]`. -/
theorem giantInduceArcCount_prop_tendstoInProb (hGm : ∀ n, IsRandomDigraph (G n))
    {μ : ProbabilityMeasure RootedDigraphSpace} (hconv : TendstoFBLocalInProb P G μ)
    (hcond : AlmostLocalGiantCond P G)
    (hUI_in : UniformIntegrable (randInDeg G) 1 (P.prod rootLaw))
    (hUI_out : UniformIntegrable (randOutDeg G) 1 (P.prod rootLaw)) :
    TendstoInProb P
      (fun n ω ↦ (((G n ω).induce (maxSCCFinset (G n ω) : Set (Fin n))).arcCount : ℝ) / (n : ℝ))
      (fun _ ↦ ∫ x in infInOutSet,
        (giantOutDegSpace x : ℝ) ∂(μ : Measure RootedDigraphSpace)) := by
  let μm : Measure RootedDigraphSpace := μ
  let I_inf : ℝ := ∫ x in infInOutSet, (giantOutDegSpace x : ℝ) ∂μm
  have hIntOut := integrable_outDegreeSpace_of_uniformIntegrable hGm hconv hUI_out
  rcases eq_or_lt_of_le (survivalProb_nonneg μ) with hζ0 | hζpos
  · exact giantInduce_arcCount_zero hGm hconv hUI_out hζ0.symm
  · rw [tendstoInProb_iff_measureReal]; intro ε hε; rw [Metric.tendsto_atTop]; intro η hη
    obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp (outDeg_trunc_diff_tendsto μm hIntOut)
      (ε / 6) (by positivity)
    obtain ⟨M₂, hM₂⟩ := exists_outDeg_tail_prob_le hGm hUI_out (ε / 6) (η / 6)
      (by positivity) (by positivity)
    obtain ⟨M₃, hM₃⟩ := exists_inDeg_tail_prob_le hGm hUI_in (ε / 6) (η / 6)
      (by positivity) (by positivity)
    let M : ℕ := max M₁ (max M₂ M₃)
    have hM_int : ∫ x, ((outDegreeSpace x : ℝ) - ((min (outDegreeSpace x) M : ℕ) : ℝ)) ∂μm <
        ε / 6 := by
      have h0 : 0 ≤ ∫ x, ((outDegreeSpace x : ℝ) - ((min (outDegreeSpace x) M : ℕ) : ℝ)) ∂μm :=
        integral_nonneg fun x ↦ sub_nonneg.mpr (Nat.cast_le.mpr (min_le_left _ _))
      have h := hM₁ M (le_max_left _ _); rwa [Real.dist_eq, sub_zero, abs_of_nonneg h0] at h
    obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp (giantOutDegApprox_integral_tendsto μm hIntOut)
      (ε / 6) (by positivity)
    obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp
      ((tendsto_truncSurvivalProb μ).sub_const (survivalProb μ) |>.const_mul (M : ℝ))
      (ε / 12) (by positivity)
    let k : ℕ := max 1 (max K₁ K₂)
    have hk_int : |∫ x in infInOutSet, (giantOutDegApproxSpace k x : ℝ) ∂μm - I_inf| < ε / 6 := by
      simpa [Real.dist_eq] using hK₁ k (le_trans (le_max_left _ _) (le_max_right _ _))
    have hk_ζ : (M : ℝ) * (truncSurvivalProb μ k - survivalProb μ) < ε / 12 := by
      have h0 : 0 ≤ (M : ℝ) * (truncSurvivalProb μ k - survivalProb μ) :=
        mul_nonneg (Nat.cast_nonneg M) (sub_nonneg.mpr (survivalProb_le_truncSurvivalProb μ k))
      have h := hK₂ k (le_trans (le_max_right _ _) (le_max_right _ _))
      rwa [Real.dist_eq, sub_self, mul_zero, sub_zero, abs_of_nonneg h0] at h
    let f_kM : RootedDigraphSpace → ℕ := fun x ↦ min (giantOutDegApproxSpace k x) M
    let I_kM : ℝ := ∫ x in infInOutSet, (f_kM x : ℝ) ∂μm
    have hI_kM_diff : |I_kM - I_inf| < ε / 3 := by
      have hI_k := giantOutDegApprox_trunc_integral_sub_le μm hIntOut k M
      have htri := abs_add_le (I_kM - ∫ x in infInOutSet, (giantOutDegApproxSpace k x : ℝ) ∂μm)
        ((∫ x in infInOutSet, (giantOutDegApproxSpace k x : ℝ) ∂μm) - I_inf)
      rw [sub_add_sub_cancel] at htri; linarith
    obtain ⟨N₁, hN₁⟩ := eventually_prob_real_lt
      (prob_maxSCCSize_lt_tendsto_zero hGm hconv hcond hζpos k) (η / 6) (by positivity)
    obtain ⟨N₂, hN₂⟩ := eventually_prob_real_sub_lt (giantTruncNat_of_ballClass_tendstoInProb
      hGm hconv hcond (r := k + 2) (by omega) f_kM
      (fun _ _ hxy ↦ by simp [f_kM, giantOutDegApproxSpace_eq_of_ballClass_eq k hxy])
      fun _ ↦ min_le_right _ _) (ε / 6) (η / 6) (by positivity) (by positivity)
    obtain ⟨N₃, hN₃⟩ := eventually_prob_real_sub_lt (((hconv.largeInOutProp_tendstoInProb k).sub
      (maxSCCSize_prop_tendstoInProb_of_almostLocalGiantCond hGm hconv hcond)).const_mul (M : ℝ))
      (ε / 12) (η / 6) (by positivity) (by positivity)
    refine ⟨max N₁ (max N₂ N₃), fun n hn ↦ ?_⟩
    have hsub : {ω | ε ≤ |(((G n ω).induce (maxSCCFinset (G n ω) : Set (Fin n))).arcCount : ℝ) /
          (n : ℝ) - I_inf|} ⊆
        {ω | maxSCCSize (G n ω) < k} ∪
        ({ω | ε / 6 ≤ |(n : ℝ)⁻¹ * ∑ v ∈ maxSCCFinset (G n ω),
          (f_kM (finToRootedDigraphSpace (G n ω) v) : ℝ) - I_kM|} ∪
        ({ω | ε / 12 ≤ |(M : ℝ) * ((largeInOutCount (G n ω) k : ℝ) / (n : ℝ) -
          (maxSCCSize (G n ω) : ℝ) / (n : ℝ)) -
          (M : ℝ) * (truncSurvivalProb μ k - survivalProb μ)|} ∪
        ({ω | ε / 6 ≤ (n : ℝ)⁻¹ * ∑ v : Fin n,
          if (M : ℝ) < ((G n ω).outDegree v : ℝ) then ((G n ω).outDegree v : ℝ) else 0} ∪
        {ω | ε / 6 ≤ (n : ℝ)⁻¹ * ∑ v : Fin n,
          if (M : ℝ) < ((G n ω).inDegree v : ℝ) then ((G n ω).inDegree v : ℝ) else 0}))) := by
      intro ω hω; by_contra hnot
      simp only [Set.mem_ofPred_eq, Set.mem_union, not_or, not_lt, not_le] at hω hnot
      rcases hnot with ⟨hk_max, hkM_lt, herr_lt, hout_lt, hin_lt⟩
      have hA_sub := giantOutDegApprox_sub_min_le (G n ω) k M
      have hAk_sum := giantOutDegApprox_sum_le_arc_add (G n ω) hk_max M
      have harc_le_Ak : (((G n ω).induce (maxSCCFinset (G n ω) : Set (Fin n))).arcCount : ℝ) /
          (n : ℝ) ≤ (n : ℝ)⁻¹ * ∑ u ∈ maxSCCFinset (G n ω),
            (giantOutDegApproxSpace k (finToRootedDigraphSpace (G n ω) u) : ℝ) := by
        rw [div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left
          (by exact_mod_cast induce_maxSCCFinset_arcCount_le (G n ω) hk_max)
          (inv_nonneg.mpr (Nat.cast_nonneg n))
      have hI_b := abs_lt.mp hI_kM_diff; have hkM_b := abs_lt.mp hkM_lt
      have hM_err_lt := (abs_lt.mp herr_lt).2; dsimp only [f_kM] at hA_sub hkM_b
      exact absurd hω (not_le.mpr (abs_lt.mpr ⟨by linarith, by linarith⟩))
    have hprob_sum : P.real {ω | ε ≤
          |(((G n ω).induce (maxSCCFinset (G n ω) : Set (Fin n))).arcCount : ℝ) /
          (n : ℝ) - I_inf|} ≤ η / 6 + (η / 6 + (η / 6 + (η / 6 + η / 6))) :=
      (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add
        (hN₁ n (le_trans (le_max_left _ _) hn)).le ((measureReal_union_le _ _).trans
          (add_le_add (hN₂ n (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn))).le
            ((measureReal_union_le _ _).trans (add_le_add
              (hN₃ n (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))).le
              ((measureReal_union_le _ _).trans (add_le_add
                (hM₂ M (le_trans (le_max_left _ _) (le_max_right _ _)) n)
                (hM₃ M (le_trans (le_max_right _ _) (le_max_right _ _)) n)))))))))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]; linarith

end Thm13Prob

end Theorem1_3_GiantDegreesAndEdges

end Papers.arxiv_2403_02137
