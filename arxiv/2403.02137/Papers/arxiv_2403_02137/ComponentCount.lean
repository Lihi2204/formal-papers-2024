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

public import Papers.arxiv_2403_02137.StrongGiant
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Continuity

/-!
# Limiting Number of Strongly Connected Components and Locally Tree-Like Digraphs

This module formalizes Section 1.3.3, Section 5, and the Section 1.3 / Section 6 comparison
remarks of `arXiv:2403.02137v1` (*Are giants in random digraphs `almost' local?* by Remco van der
Hofstad and Manish Pandey):

1. **Reciprocal SCC-size observable and lower bound**: `sccRecipSpace`, truncated approximations
   `sccRecipApproxSpace`, dominated convergence `tendsto_integral_sccRecipApproxSpace`, and
   `sccCount_prop_prob_le_sub_tendsto_zero`.
2. **Limiting number of SCCs and upper bounds**: `sccCount_prop_tendstoInProb`
   (`thm: limiting number of scc`, Theorem 1.5), `sccCount_prop_prob_ge_add_tendsto_zero`, and
   `stronglyIsolatedProp_prob_ge_add_tendsto_zero` (`lem: Upper bound strongly isolated vertices`,
   Lemma 5.1).
3. **Locally tree-like digraphs**: `ballBoundaryZeroSet`, `iUnion_ballBoundaryZeroSet`,
   `stronglyIsolatedProp_tendstoInProb_of_isLocallyTreeLike` (Lemma 5.2),
   `sccCount_prop_tendstoInProb_of_isLocallyTreeLike`
   (`thm: Number of scc in locally tree-like graph`, Theorem 1.6), and
   `integral_sccRecipSpace_eq_one_sub_survivalProb_of_isAcyclic`.
4. **Survival and weak-component comparisons**: `sccInfProb_le_survivalProb` ($\zeta' \le \zeta$),
   `outCompMaxSCCCard` ($|\mathscr{C}_{\max}^+|$),
   and `outCompMaxSCC_prop_prob_ge_add_tendsto_zero`.

## Main declarations

- `Papers.«arxiv-2403.02137».sccRecipSpace`, `Papers.«arxiv-2403.02137».sccRecipApproxSpace`,
  `Papers.«arxiv-2403.02137».sccCount_prop_prob_le_sub_tendsto_zero`,
  `Papers.«arxiv-2403.02137».sccCount_prop_tendstoInProb`,
  `Papers.«arxiv-2403.02137».sccCount_prop_prob_ge_add_tendsto_zero`,
  `Papers.«arxiv-2403.02137».stronglyIsolatedProp_prob_ge_add_tendsto_zero`,
  `Papers.«arxiv-2403.02137».stronglyIsolatedProp_tendstoInProb_of_isLocallyTreeLike`,
  `Papers.«arxiv-2403.02137».sccCount_prop_tendstoInProb_of_isLocallyTreeLike`,
  `Papers.«arxiv-2403.02137».sccInfProb_le_survivalProb`,
  `Papers.«arxiv-2403.02137».outCompMaxSCCCard`,
  `Papers.«arxiv-2403.02137».outCompMaxSCC_prop_prob_ge_add_tendsto_zero`

## Source correspondence

- `arxiv_submission_version.tex` (`arXiv:2403.02137v1`):
  - `thm: limiting number of scc` (Theorem 1.5), `thm: Number of scc in locally tree-like graph`
    (Theorem 1.6) and remarks (lines 396-452, 829-910, 1150-1163): `sccCount_prop_tendstoInProb`,
    `sccCount_prop_tendstoInProb_of_isLocallyTreeLike`, `sccCount_prop_prob_ge_add_tendsto_zero`,
    `integral_sccRecipSpace_eq_one_sub_survivalProb_of_isAcyclic`.
  - `lem: Upper bound strongly isolated vertices` (Lemma 5.1, lines 931-940) and
    `lem: number of strongly isolated vertices in locally tree-like graphs` (Lemma 5.2, lines
    1120-1147): `stronglyIsolatedProp_prob_ge_add_tendsto_zero`,
    `stronglyIsolatedProp_tendstoInProb_of_isLocallyTreeLike`.
  - Section 6 comparisons (lines 1170, 1234): `sccInfProb_le_survivalProb`,
    `outCompMaxSCC_prop_prob_ge_add_tendsto_zero`.
-/

public section

open Filter Finset Function MeasureTheory Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace Papers.arxiv_2403_02137

private lemma prob_abs_sub_ge_le_of_two_sides {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (X : Ω → ℝ) (L ε : ℝ) :
    P.real {ω | ε ≤ |X ω - L|} ≤ P.real {ω | X ω ≤ L - ε} + P.real {ω | L + ε ≤ X ω} := by
  have hsub : {ω | ε ≤ |X ω - L|} ⊆ {ω | X ω ≤ L - ε} ∪ {ω | L + ε ≤ X ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    rcases le_abs.mp hω with h1 | h2
    · exact .inr (by linarith)
    · exact .inl (by linarith)
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

section ReciprocalObservableAndGeneralLowerBound

/-- Reciprocal SCC-size observable restricted to vertices with at least one finite directional
component: `|\mathscr{C}_o|⁻¹ 1_{\{|\mathscr{C}^-_o| < \infty\} \cup \{|\mathscr{C}^+_o| <
\infty\}}` (`eq:number sccs almost local`). -/
noncomputable def sccRecipSpace (x : RootedDigraphSpace) : ℝ := by
  classical exact if x ∈ infInOutSet then 0 else ((sccENatCardSpace x).toNat : ℝ)⁻¹

lemma sccRecipSpace_def (x : RootedDigraphSpace) : sccRecipSpace x = by
    classical exact if x ∈ infInOutSet then 0 else ((sccENatCardSpace x).toNat : ℝ)⁻¹ := by rfl

@[simp]
theorem sccRecipSpace_of_mem_infInOutSet {x : RootedDigraphSpace} (hx : x ∈ infInOutSet) :
    sccRecipSpace x = 0 := by
  classical change (if x ∈ infInOutSet then (0 : ℝ) else _) = 0; simp [hx]

@[simp]
theorem sccRecipSpace_of_notMem_infInOutSet {x : RootedDigraphSpace} (hx : x ∉ infInOutSet) :
    sccRecipSpace x = ((sccENatCardSpace x).toNat : ℝ)⁻¹ := by
  classical change (if x ∈ infInOutSet then (0 : ℝ) else _) = _; simp [hx]

theorem sccENatCardSpace_ne_top_of_notMem_infInOutSet {x : RootedDigraphSpace}
    (hx : x ∉ infInOutSet) : sccENatCardSpace x ≠ ⊤ := by
  rw [mem_infInOutSet_iff, not_and_or] at hx
  exact hx.elim (fun h ↦ ne_top_of_le_ne_top h (sccENatCardSpace_le_inCompENatCardSpace x))
    (fun h ↦ ne_top_of_le_ne_top h (sccENatCardSpace_le_outCompENatCardSpace x))

theorem one_le_sccENatCardSpace_toNat_of_notMem_infInOutSet {x : RootedDigraphSpace}
    (hx : x ∉ infInOutSet) : 1 ≤ (sccENatCardSpace x).toNat := by
  have h1 : (1 : ℕ∞) ≤ sccENatCardSpace x := one_le_sccENatCardSpace x
  rw [← ENat.natCast_toNat (sccENatCardSpace_ne_top_of_notMem_infInOutSet hx)] at h1
  exact Nat.cast_le.mp h1

theorem sccRecipSpace_nonneg (x : RootedDigraphSpace) : 0 ≤ sccRecipSpace x := by
  by_cases hx : x ∈ infInOutSet <;> simp [hx]

theorem sccRecipSpace_le_one (x : RootedDigraphSpace) : sccRecipSpace x ≤ 1 := by
  by_cases hx : x ∈ infInOutSet
  · simp [hx]
  · rw [sccRecipSpace_of_notMem_infInOutSet hx]
    exact inv_le_one_of_one_le₀
      (by exact_mod_cast one_le_sccENatCardSpace_toNat_of_notMem_infInOutSet hx)

theorem abs_sccRecipSpace_le_one (x : RootedDigraphSpace) : |sccRecipSpace x| ≤ 1 :=
  (abs_of_nonneg (sccRecipSpace_nonneg x)).symm ▸ sccRecipSpace_le_one x

@[simp]
theorem sccRecipSpace_finToRootedDigraphSpace {V : Type*} [Fintype V] (D : Digraph V) (v : V) :
    sccRecipSpace (finToRootedDigraphSpace D v) = (1 : ℝ) / (sccCard D v : ℝ) := by
  have hnot : finToRootedDigraphSpace D v ∉ infInOutSet := by
    rw [mem_infInOutSet_iff, finToRootedDigraphSpace_def, inCompENatCardSpace_toRootedDigraphSpace,
      ← natCast_inCompCard_eq_inCompENatCard]
    intro h; exact ENat.natCast_ne_top _ h.1
  rw [sccRecipSpace_of_notMem_infInOutSet hnot, finToRootedDigraphSpace_def,
    sccENatCardSpace_toRootedDigraphSpace, ← natCast_sccCard_eq_sccENatCard,
    ENat.toNat_natCast, one_div]

theorem empiricalLocalMean_sccRecipSpace {n : ℕ} (D : Digraph (Fin n)) :
    empiricalLocalMean D sccRecipSpace = (sccCount D : ℝ) / (n : ℝ) := by
  rw [empiricalLocalMean_def, div_eq_inv_mul]
  congr 1; simp_rw [sccRecipSpace_finToRootedDigraphSpace]; exact sum_inv_sccCard_eq_sccCount D

theorem indicator_infInOutSet_compl_eq_one_sub (x : RootedDigraphSpace) :
    infInOutSetᶜ.indicator (fun _ ↦ (1 : ℝ)) x =
      1 - infInOutSet.indicator (fun _ ↦ (1 : ℝ)) x := by
  by_cases hx : x ∈ infInOutSet <;> simp [hx]

/-- Truncated local approximation of `sccRecipSpace`: `|\mathscr{C}_o|⁻¹ 1_{\{|\mathscr{C}^-_o|
< k\} \cup \{|\mathscr{C}^+_o| < k\}}`. -/
noncomputable def sccRecipApproxSpace (k : ℕ) (x : RootedDigraphSpace) : ℝ := by
  classical exact if x ∉ largeInOutSet k then ((sccENatCardSpace x).toNat : ℝ)⁻¹ else 0

lemma sccRecipApproxSpace_def (k : ℕ) (x : RootedDigraphSpace) : sccRecipApproxSpace k x = by
    classical exact if x ∉ largeInOutSet k then ((sccENatCardSpace x).toNat : ℝ)⁻¹ else 0 := by
  rfl

@[simp]
theorem sccRecipApproxSpace_of_mem_largeInOutSet {k : ℕ} {x : RootedDigraphSpace}
    (hx : x ∈ largeInOutSet k) : sccRecipApproxSpace k x = 0 := by
  classical change (if x ∉ largeInOutSet k then _ else (0 : ℝ)) = 0; simp [hx]

@[simp]
theorem sccRecipApproxSpace_of_notMem_largeInOutSet {k : ℕ} {x : RootedDigraphSpace}
    (hx : x ∉ largeInOutSet k) : sccRecipApproxSpace k x = ((sccENatCardSpace x).toNat : ℝ)⁻¹ := by
  classical change (if x ∉ largeInOutSet k then _ else (0 : ℝ)) = _; simp [hx]

theorem sccRecipApproxSpace_zero (x : RootedDigraphSpace) : sccRecipApproxSpace 0 x = 0 := by
  simp [show x ∈ largeInOutSet 0 by simp]

theorem sccRecipApproxSpace_nonneg (k : ℕ) (x : RootedDigraphSpace) :
    0 ≤ sccRecipApproxSpace k x := by
  by_cases hx : x ∈ largeInOutSet k <;> simp [hx]

theorem sccRecipApproxSpace_le_sccRecipSpace (k : ℕ) (x : RootedDigraphSpace) :
    sccRecipApproxSpace k x ≤ sccRecipSpace x := by
  by_cases hx : x ∈ largeInOutSet k
  · simp [hx, sccRecipSpace_nonneg]
  · have hinf : x ∉ infInOutSet := by
      rw [infInOutSet_eq_iInter, Set.mem_iInter]; exact fun h ↦ hx (h k)
    rw [sccRecipApproxSpace_of_notMem_largeInOutSet hx, sccRecipSpace_of_notMem_infInOutSet hinf]

theorem abs_sccRecipApproxSpace_le_one (k : ℕ) (x : RootedDigraphSpace) :
    |sccRecipApproxSpace k x| ≤ 1 :=
  (abs_of_nonneg (sccRecipApproxSpace_nonneg k x)).symm ▸
    (sccRecipApproxSpace_le_sccRecipSpace k x).trans (sccRecipSpace_le_one x)

theorem monotone_sccRecipApproxSpace {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (x : RootedDigraphSpace) :
    sccRecipApproxSpace k₁ x ≤ sccRecipApproxSpace k₂ x := by
  by_cases hx₁ : x ∈ largeInOutSet k₁
  · simp [hx₁, sccRecipApproxSpace_nonneg]
  · have hx₂ : x ∉ largeInOutSet k₂ := fun h ↦ hx₁ (antitone_largeInOutSet hk h)
    rw [sccRecipApproxSpace_of_notMem_largeInOutSet hx₁,
      sccRecipApproxSpace_of_notMem_largeInOutSet hx₂]

theorem sccRecipApproxSpace_eq_of_ballClass_eq {k : ℕ} (hk : 1 ≤ k)
    {x y : RootedDigraphSpace} (h : ballClass k hk x = ballClass k hk y) :
    sccRecipApproxSpace k x = sccRecipApproxSpace k y := by
  have hmem := mem_largeInOutSet_iff_of_ballClass_eq hk le_rfl h
  by_cases hx : x ∈ largeInOutSet k
  · simp [hx, hmem.mp hx]
  · have hy : y ∉ largeInOutSet k := fun h' ↦ hx (hmem.mpr h')
    have hlt : inCompENatCardSpace x < k ∨ outCompENatCardSpace x < k := by
      rw [mem_largeInOutSet_iff, not_and_or, not_le, not_le] at hx; exact hx
    rw [sccRecipApproxSpace_of_notMem_largeInOutSet hx,
      sccRecipApproxSpace_of_notMem_largeInOutSet hy,
      sccENatCardSpace_eq_of_ballClass_eq_of_lt hk h hlt]

theorem continuous_sccRecipApproxSpace (k : ℕ) : Continuous (sccRecipApproxSpace k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [show sccRecipApproxSpace 0 = fun _ ↦ (0 : ℝ) from funext sccRecipApproxSpace_zero]
    exact continuous_const
  · exact localConstContinuous hk (sccRecipApproxSpace k)
      fun _ _ h ↦ sccRecipApproxSpace_eq_of_ballClass_eq hk h

theorem measurable_sccRecipApproxSpace (k : ℕ) : Measurable (sccRecipApproxSpace k) :=
  (continuous_sccRecipApproxSpace k).measurable

theorem tendsto_sccRecipApproxSpace (x : RootedDigraphSpace) :
    Tendsto (fun k ↦ sccRecipApproxSpace k x) atTop (𝓝 (sccRecipSpace x)) := by
  by_cases hx : x ∈ infInOutSet
  · have hxk : ∀ k, x ∈ largeInOutSet k := Set.mem_iInter.mp (infInOutSet_eq_iInter ▸ hx)
    simp [fun k ↦ sccRecipApproxSpace_of_mem_largeInOutSet (hxk k), hx]
  · have hx' := hx
    rw [infInOutSet_eq_iInter, Set.mem_iInter, not_forall] at hx'
    obtain ⟨K, hK⟩ := hx'
    refine tendsto_atTop_of_eventually_const (i₀ := K) fun k hk ↦ ?_
    have hk_not : x ∉ largeInOutSet k := fun h ↦ hK (antitone_largeInOutSet hk h)
    rw [sccRecipApproxSpace_of_notMem_largeInOutSet hk_not, sccRecipSpace_of_notMem_infInOutSet hx]

theorem measurable_sccRecipSpace : Measurable sccRecipSpace :=
  measurable_of_tendsto_metrizable measurable_sccRecipApproxSpace
    (tendsto_pi_nhds.mpr tendsto_sccRecipApproxSpace)

theorem tendsto_integral_sccRecipApproxSpace (μ : ProbabilityMeasure RootedDigraphSpace) :
    Tendsto (fun k ↦ ∫ x, sccRecipApproxSpace k x ∂(μ : Measure RootedDigraphSpace)) atTop
      (𝓝 (∫ x, sccRecipSpace x ∂(μ : Measure RootedDigraphSpace))) := by
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun k ↦ (measurable_sccRecipApproxSpace k).aestronglyMeasurable)
    (integrable_const 1) (fun k ↦ Eventually.of_forall fun x ↦ ?_)
    (Eventually.of_forall tendsto_sccRecipApproxSpace)
  rw [Real.norm_eq_abs]; exact abs_sccRecipApproxSpace_le_one k x

/-- **General lower bound for `K_n / n`** (`sec-number-strong-components`): under forward-backward
local convergence in probability alone,
`K_n / n ≥ \mathbb{E}_\mu[|\mathscr{C}_o|⁻¹ 1_{\{|\mathscr{C}^-_o| < \infty\} \cup
\{|\mathscr{C}^+_o| < \infty\}}] - o_{\mathbb{P}}(1)`. -/
theorem sccCount_prop_prob_le_sub_tendsto_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G : (n : ℕ) → Ω → Digraph (Fin n)}
    {μ : ProbabilityMeasure RootedDigraphSpace} (hconv : TendstoFBLocalInProb P G μ)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P.real {ω | (sccCount (G n ω) : ℝ) / (n : ℝ) ≤
      (∫ x, sccRecipSpace x ∂(μ : Measure RootedDigraphSpace)) - ε}) atTop (𝓝 0) := by
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp (tendsto_integral_sccRecipApproxSpace μ)
    (ε / 2) (half_pos hε)
  let k : ℕ := max K 1
  have hk1 : 1 ≤ k := le_max_right K 1
  have hI : (∫ x, sccRecipSpace x ∂(μ : Measure RootedDigraphSpace)) - ε / 2 <
      ∫ x, sccRecipApproxSpace k x ∂(μ : Measure RootedDigraphSpace) := by
    have hk' := hK k (le_max_left K 1)
    rw [Real.dist_eq, abs_lt] at hk'; linarith [hk'.1]
  have hloc := hconv.tendstoInProb_of_ballClass hk1 (sccRecipApproxSpace k)
    (fun _ _ h ↦ sccRecipApproxSpace_eq_of_ballClass_eq hk1 h) 1 (abs_sccRecipApproxSpace_le_one k)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hloc.prob_sub_le_tendsto_zero (half_pos hε)) (fun _ ↦ measureReal_nonneg) fun n ↦
      measureReal_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hle : empiricalLocalMean (G n ω) (sccRecipApproxSpace k) ≤
      (sccCount (G n ω) : ℝ) / (n : ℝ) := by
    rw [← empiricalLocalMean_sccRecipSpace (G n ω), empiricalLocalMean_def, empiricalLocalMean_def]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun _ _ ↦ sccRecipApproxSpace_le_sccRecipSpace k _)
      (inv_nonneg.mpr (Nat.cast_nonneg n))
  linarith

end ReciprocalObservableAndGeneralLowerBound

section LimitingNumberOfSCCsAndUpperBounds

theorem maxSCCSize_tendsto_top_inProb_of_survivalProb_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : (n : ℕ) → Ω → Digraph (Fin n)}
    (hGm : ∀ n, IsRandomDigraph (G n)) {μ : ProbabilityMeasure RootedDigraphSpace}
    (hconv : TendstoFBLocalInProb P G μ) (hcond : AlmostLocalGiantCond P G)
    (hζ : 0 < survivalProb μ) (M : ℕ) :
    Tendsto (fun n : ℕ ↦ P.real {ω | maxSCCSize (G n ω) < M}) atTop (𝓝 0) := by
  have hprob := (maxSCCSize_prop_tendstoInProb_of_almostLocalGiantCond hGm hconv
    hcond).prob_sub_le_tendsto_zero (half_pos hζ)
  let N : ℕ := Nat.ceil ((M : ℝ) / (survivalProb μ / 2)) + 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hprob
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.succ_pos _) hn)
  have hM_le : (M : ℝ) ≤ (survivalProb μ / 2) * (n : ℝ) :=
    (div_le_iff₀' (half_pos hζ)).mp
      ((Nat.le_ceil _).trans ((Nat.cast_le.mpr (Nat.le_succ _)).trans (Nat.cast_le.mpr hn)))
  refine measureReal_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hdiv : (maxSCCSize (G n ω) : ℝ) / (n : ℝ) ≤ survivalProb μ / 2 :=
    (div_le_iff₀ hn_pos).mpr ((Nat.cast_le.mpr (le_of_lt hω)).trans hM_le)
  linarith

theorem sccCount_prop_le_one_sub_maxSCCSize_add_inv {n : ℕ} (hn : 1 ≤ n) (D : Digraph (Fin n)) :
    (sccCount D : ℝ) / (n : ℝ) ≤ 1 - (maxSCCSize D : ℝ) / (n : ℝ) + (n : ℝ)⁻¹ := by
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnat : sccCount D + maxSCCSize D ≤ n + 1 := by
    have h1 := sccCount_le_card_sub_maxSCCSize_add_one D
    have h2 := maxSCCSize_le_card D
    rw [Fintype.card_fin] at h1 h2; omega
  have hreal : (sccCount D : ℝ) ≤ (n : ℝ) - (maxSCCSize D : ℝ) + 1 := by
    have h : (sccCount D : ℝ) + (maxSCCSize D : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hnat
    linarith
  calc (sccCount D : ℝ) / (n : ℝ) ≤ ((n : ℝ) - (maxSCCSize D : ℝ) + 1) / (n : ℝ) :=
        div_le_div_of_nonneg_right hreal hn_pos.le
    _ = 1 - (maxSCCSize D : ℝ) / (n : ℝ) + (n : ℝ)⁻¹ := by
        rw [add_div, sub_div, div_self hn_pos.ne', one_div]

private lemma sccCount_div_le_empiricalLocalMean_add {n k : ℕ} (hn : 1 ≤ n)
    (D : Digraph (Fin n)) (hkmax : k ≤ maxSCCSize D) :
    (sccCount D : ℝ) / (n : ℝ) ≤ empiricalLocalMean D (sccRecipApproxSpace k) +
      ((largeInOutCount D k : ℝ) / (n : ℝ) - (maxSCCSize D : ℝ) / (n : ℝ)) + (n : ℝ)⁻¹ := by
  classical
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hS := isMaxSCCFinset_maxSCCFinset D
  obtain ⟨C₀, hC₀_eq, _⟩ := (isMaxSCCFinset_def D (maxSCCFinset D)).mp hS
  let P : Fin n → Prop := fun v ↦ k ≤ inCompCard D v ∧ k ≤ outCompCard D v
  have hsplit_v : ∀ v : Fin n, (1 : ℝ) / (sccCard D v : ℝ) =
      sccRecipApproxSpace k (finToRootedDigraphSpace D v) +
        ((if P v then (1 : ℝ) / (sccCard D v : ℝ) else 0) -
          (if v ∈ maxSCCFinset D then (1 : ℝ) / (sccCard D v : ℝ) else 0)) +
        (if v ∈ maxSCCFinset D then (1 : ℝ) / (sccCard D v : ℝ) else 0) := by
    intro v
    have hmem : finToRootedDigraphSpace D v ∈ largeInOutSet k ↔ P v := by
      rw [mem_largeInOutSet_iff, finToRootedDigraphSpace_def,
        inCompENatCardSpace_toRootedDigraphSpace, outCompENatCardSpace_toRootedDigraphSpace,
        ← natCast_inCompCard_eq_inCompENatCard, ← natCast_outCompCard_eq_outCompENatCard,
        Nat.cast_le, Nat.cast_le]
    have hcard_eq : ((sccENatCardSpace (finToRootedDigraphSpace D v)).toNat : ℝ)⁻¹ =
        (1 : ℝ) / (sccCard D v : ℝ) := by
      rw [finToRootedDigraphSpace_def, sccENatCardSpace_toRootedDigraphSpace,
        ← natCast_sccCard_eq_sccENatCard, ENat.toNat_natCast, one_div]
    by_cases hvP : P v
    · simp only [hmem.mpr hvP, sccRecipApproxSpace_of_mem_largeInOutSet, hvP, ↓reduceIte, zero_add]
      ring
    · have hvL : finToRootedDigraphSpace D v ∉ largeInOutSet k := fun h ↦ hvP (hmem.mp h)
      rw [sccRecipApproxSpace_of_notMem_largeInOutSet hvL, hcard_eq]
      simp only [hvP, ↓reduceIte]; ring
  have hsum_all : (sccCount D : ℝ) =
      (∑ v : Fin n, sccRecipApproxSpace k (finToRootedDigraphSpace D v)) +
        (∑ v : Fin n, ((if P v then (1 : ℝ) / (sccCard D v : ℝ) else 0) -
          (if v ∈ maxSCCFinset D then (1 : ℝ) / (sccCard D v : ℝ) else 0))) +
        ∑ v : Fin n, (if v ∈ maxSCCFinset D then (1 : ℝ) / (sccCard D v : ℝ) else 0) := by
    rw [← sum_inv_sccCard_eq_sccCount D, Finset.sum_congr rfl fun v _ ↦ hsplit_v v,
      Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hmid : (∑ v : Fin n, ((if P v then (1 : ℝ) / (sccCard D v : ℝ) else 0) -
      (if v ∈ maxSCCFinset D then (1 : ℝ) / (sccCard D v : ℝ) else 0))) ≤
      (largeInOutCount D k : ℝ) - (maxSCCSize D : ℝ) := by
    have hZ : (largeInOutCount D k : ℝ) = ∑ v : Fin n, if P v then (1 : ℝ) else 0 :=
      largeInOutCount_eq_sum_ite D k
    have hM : (maxSCCSize D : ℝ) = ∑ v : Fin n, if v ∈ maxSCCFinset D then (1 : ℝ) else 0 := by
      rw [← hS.card_eq, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hZ, hM, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    have hscc_le_one : (1 : ℝ) / (sccCard D v : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast sccCard_pos D v) (Nat.cast_nonneg _)
    by_cases hvC : v ∈ maxSCCFinset D
    · have hvP : P v := subset_largeInOut_of_isMaxSCCFinset hS hkmax hvC
      simp [hvP, hvC]
    · by_cases hvP : P v
      · simp only [hvP, hvC, ↓reduceIte, sub_zero]; exact hscc_le_one
      · simp [hvP, hvC]
  have hlast :
      (∑ v : Fin n, if v ∈ maxSCCFinset D then (1 : ℝ) / (sccCard D v : ℝ) else 0) = 1 := by
    have hcongr : ∀ v : Fin n,
        (if v ∈ maxSCCFinset D then (1 : ℝ) / (sccCard D v : ℝ) else 0) =
          if v ∈ C₀.finset then (1 : ℝ) / (C₀.finset.card : ℝ) else 0 := fun v ↦ by
      by_cases hv : v ∈ C₀.finset
      · simp [hv, hC₀_eq ▸ hv, sccCard_def, Digraph.SCC.mem_finset.mp hv]
      · simp [hv, show v ∉ maxSCCFinset D from fun h ↦ hv (hC₀_eq.symm ▸ h)]
    simp_rw [hcongr, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    exact mul_one_div_cancel (Nat.cast_ne_zero.mpr C₀.card_finset_pos.ne')
  calc (sccCount D : ℝ) / (n : ℝ) = (n : ℝ)⁻¹ * (sccCount D : ℝ) := div_eq_inv_mul _ _
    _ ≤ (n : ℝ)⁻¹ * ((∑ v : Fin n, sccRecipApproxSpace k (finToRootedDigraphSpace D v)) +
          ((largeInOutCount D k : ℝ) - (maxSCCSize D : ℝ)) + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr (Nat.cast_nonneg n))
    _ = empiricalLocalMean D (sccRecipApproxSpace k) +
          ((largeInOutCount D k : ℝ) / (n : ℝ) - (maxSCCSize D : ℝ) / (n : ℝ)) + (n : ℝ)⁻¹ := by
        rw [empiricalLocalMean_def]; ring

private lemma sccCount_prop_prob_ge_add_integral_tendsto_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : (n : ℕ) → Ω → Digraph (Fin n)}
    (hGm : ∀ n, IsRandomDigraph (G n)) {μ : ProbabilityMeasure RootedDigraphSpace}
    (hconv : TendstoFBLocalInProb P G μ) (hcond : AlmostLocalGiantCond P G)
    (hdiv0 : survivalProb μ = 0 →
      ∀ M : ℕ, Tendsto (fun n ↦ P.real {ω | maxSCCSize (G n ω) < M}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P.real {ω |
      (∫ x, sccRecipSpace x ∂(μ : Measure RootedDigraphSpace)) + ε ≤
        (sccCount (G n ω) : ℝ) / (n : ℝ)}) atTop (𝓝 0) := by
  have hmax_div : ∀ M : ℕ, Tendsto (fun n ↦ P.real {ω | maxSCCSize (G n ω) < M}) atTop (𝓝 0) := by
    rcases eq_or_lt_of_le (survivalProb_nonneg μ) with hζ0 | hζpos
    · exact hdiv0 hζ0.symm
    · exact maxSCCSize_tendsto_top_inProb_of_survivalProb_pos hGm hconv hcond hζpos
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp (tendsto_truncSurvivalProb μ) (ε / 5) (by positivity)
  let k : ℕ := max K 1
  have hk1 : 1 ≤ k := le_max_right K 1
  have hzk : truncSurvivalProb μ k < survivalProb μ + ε / 5 := by
    have hk' := hK k (le_max_left K 1)
    rw [Real.dist_eq, abs_lt] at hk'; linarith [hk'.2]
  have hI_le : ∫ x, sccRecipApproxSpace k x ∂(μ : Measure RootedDigraphSpace) ≤
      ∫ x, sccRecipSpace x ∂(μ : Measure RootedDigraphSpace) :=
    integral_mono
      (Integrable.of_bound (measurable_sccRecipApproxSpace k).aestronglyMeasurable 1
        (Eventually.of_forall fun x ↦ Real.norm_eq_abs _ ▸ abs_sccRecipApproxSpace_le_one k x))
      (Integrable.of_bound measurable_sccRecipSpace.aestronglyMeasurable 1
        (Eventually.of_forall fun x ↦ Real.norm_eq_abs _ ▸ abs_sccRecipSpace_le_one x))
      (sccRecipApproxSpace_le_sccRecipSpace k)
  have hloc := hconv.tendstoInProb_of_ballClass hk1 (sccRecipApproxSpace k)
    (fun _ _ h ↦ sccRecipApproxSpace_eq_of_ballClass_eq hk1 h) 1 (abs_sccRecipApproxSpace_le_one k)
  have hmax := maxSCCSize_prop_tendstoInProb_of_almostLocalGiantCond hGm hconv hcond
  have hsum : Tendsto (fun n : ℕ ↦
      P.real {ω | maxSCCSize (G n ω) < k} +
      P.real {ω | ε / 5 ≤ empiricalLocalMean (G n ω) (sccRecipApproxSpace k) -
        ∫ x, sccRecipApproxSpace k x ∂(μ : Measure RootedDigraphSpace)} +
      P.real {ω | ε / 5 ≤ (largeInOutCount (G n ω) k : ℝ) / (n : ℝ) - truncSurvivalProb μ k} +
      P.real {ω | (maxSCCSize (G n ω) : ℝ) / (n : ℝ) ≤ survivalProb μ - ε / 5}) atTop (𝓝 0) := by
    simpa using (((hmax_div k).add (hloc.prob_sub_ge_tendsto_zero (by positivity))).add
      ((hconv.largeInOutProp_tendstoInProb k).prob_sub_ge_tendsto_zero (by positivity))).add
      (hmax.prob_sub_le_tendsto_zero (by positivity))
  let N : ℕ := Nat.ceil (5 / ε) + 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
  have hn1 : 1 ≤ n := le_trans (Nat.le_add_left 1 _) hn
  have hinv_lt : (n : ℝ)⁻¹ < ε / 5 := by
    have hlt : 5 / ε < (n : ℝ) := (Nat.le_ceil _).trans_lt
      ((Nat.cast_lt.mpr (Nat.lt_succ_self _)).trans_le (Nat.cast_le.mpr hn))
    simpa using inv_strictAnti₀ (by positivity) hlt
  let E₁ : Set Ω := {ω | maxSCCSize (G n ω) < k}
  let E₂ : Set Ω := {ω | ε / 5 ≤ empiricalLocalMean (G n ω) (sccRecipApproxSpace k) -
    ∫ x, sccRecipApproxSpace k x ∂(μ : Measure RootedDigraphSpace)}
  let E₃ : Set Ω :=
    {ω | ε / 5 ≤ (largeInOutCount (G n ω) k : ℝ) / (n : ℝ) - truncSurvivalProb μ k}
  let E₄ : Set Ω := {ω | (maxSCCSize (G n ω) : ℝ) / (n : ℝ) ≤ survivalProb μ - ε / 5}
  have hsub : {ω | (∫ x, sccRecipSpace x ∂(μ : Measure RootedDigraphSpace)) + ε ≤
      (sccCount (G n ω) : ℝ) / (n : ℝ)} ⊆ E₁ ∪ E₂ ∪ E₃ ∪ E₄ := by
    intro ω hω; by_contra hnot
    simp only [E₁, E₂, E₃, E₄, Set.mem_ofPred_eq, Set.mem_union, not_or, not_lt, not_le] at hω hnot
    have hdet := sccCount_div_le_empiricalLocalMean_add hn1 (G n ω) hnot.1.1.1
    linarith [hnot.1.1.2, hnot.1.2, hnot.2]
  have hmono : P.real {ω | (∫ x, sccRecipSpace x ∂(μ : Measure RootedDigraphSpace)) + ε ≤
      (sccCount (G n ω) : ℝ) / (n : ℝ)} ≤ P.real (E₁ ∪ E₂ ∪ E₃ ∪ E₄) := measureReal_mono hsub
  have u12 : P.real (E₁ ∪ E₂) ≤ P.real E₁ + P.real E₂ := measureReal_union_le E₁ E₂
  have u123 : P.real (E₁ ∪ E₂ ∪ E₃) ≤ P.real (E₁ ∪ E₂) + P.real E₃ :=
    measureReal_union_le (E₁ ∪ E₂) E₃
  have u1234 : P.real (E₁ ∪ E₂ ∪ E₃ ∪ E₄) ≤ P.real (E₁ ∪ E₂ ∪ E₃) + P.real E₄ :=
    measureReal_union_le (E₁ ∪ E₂ ∪ E₃) E₄
  linarith

/-- **Theorem 1.5** (`thm: limiting number of scc`): under forward-backward local convergence in
probability, `AlmostLocalGiantCond P G`, and `|\mathscr{C}_{\max}| \to_{\mathbb{P}} \infty` when
`\zeta = 0`, `K_n / n \to_{\mathbb{P}} \mathbb{E}_\mu[|\mathscr{C}_o|⁻¹
1_{\{|\mathscr{C}^-_o| < \infty\} \cup \{|\mathscr{C}^+_o| < \infty\}}]`. -/
theorem sccCount_prop_tendstoInProb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G : (n : ℕ) → Ω → Digraph (Fin n)}
    (hGm : ∀ n, IsRandomDigraph (G n)) {μ : ProbabilityMeasure RootedDigraphSpace}
    (hconv : TendstoFBLocalInProb P G μ) (hcond : AlmostLocalGiantCond P G)
    (hdiv0 : survivalProb μ = 0 →
      ∀ M : ℕ, Tendsto (fun n ↦ P.real {ω | maxSCCSize (G n ω) < M}) atTop (𝓝 0)) :
    TendstoInProb P (fun n ω ↦ (sccCount (G n ω) : ℝ) / (n : ℝ))
      (fun _ ↦ ∫ x, sccRecipSpace x ∂(μ : Measure RootedDigraphSpace)) := by
  rw [tendstoInProb_iff_measureReal]
  intro ε hε
  let L : ℝ := ∫ x, sccRecipSpace x ∂(μ : Measure RootedDigraphSpace)
  have hsum : Tendsto (fun n : ℕ ↦
      P.real {ω | (sccCount (G n ω) : ℝ) / (n : ℝ) ≤ L - ε} +
      P.real {ω | L + ε ≤ (sccCount (G n ω) : ℝ) / (n : ℝ)}) atTop (𝓝 0) := by
    simpa using (sccCount_prop_prob_le_sub_tendsto_zero hconv hε).add
      (sccCount_prop_prob_ge_add_integral_tendsto_zero hGm hconv hcond hdiv0 hε)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ measureReal_nonneg) fun n ↦
      prob_abs_sub_ge_le_of_two_sides P (fun ω ↦ (sccCount (G n ω) : ℝ) / (n : ℝ)) L ε

/-- **Remark 1.8** (`Upper bound in terms of \zeta`): under forward-backward local convergence in
probability and `AlmostLocalGiantCond P G` (with no acyclicity or divergence assumption),
`\mathbb{P}(K_n / n ≥ 1 - \zeta + \varepsilon) \to 0`. -/
theorem sccCount_prop_prob_ge_add_tendsto_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G : (n : ℕ) → Ω → Digraph (Fin n)}
    (hGm : ∀ n, IsRandomDigraph (G n)) {μ : ProbabilityMeasure RootedDigraphSpace}
    (hconv : TendstoFBLocalInProb P G μ) (hcond : AlmostLocalGiantCond P G)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P.real {ω | 1 - survivalProb μ + ε ≤ (sccCount (G n ω) : ℝ) / (n : ℝ)})
      atTop (𝓝 0) := by
  have hprob := (maxSCCSize_prop_tendstoInProb_of_almostLocalGiantCond hGm hconv
    hcond).prob_sub_le_tendsto_zero (half_pos hε)
  let N : ℕ := Nat.ceil (2 / ε) + 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hprob
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
  have hn1 : 1 ≤ n := le_trans (Nat.le_add_left 1 _) hn
  have hinv_lt : (n : ℝ)⁻¹ < ε / 2 := by
    have hlt : 2 / ε < (n : ℝ) := (Nat.le_ceil _).trans_lt
      ((Nat.cast_lt.mpr (Nat.lt_succ_self _)).trans_le (Nat.cast_le.mpr hn))
    simpa using inv_strictAnti₀ (by positivity) hlt
  refine measureReal_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  linarith [sccCount_prop_le_one_sub_maxSCCSize_add_inv hn1 (G n ω)]

theorem stronglyIsolatedProp_le_sccCount_prop {n : ℕ} (D : Digraph (Fin n)) :
    stronglyIsolatedProp D ≤ (sccCount D : ℝ) / (n : ℝ) := by
  rw [stronglyIsolatedProp_def, Fintype.card_fin]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (stronglyIsolatedCount_le_sccCount D))
    (Nat.cast_nonneg n)

/-- **Lemma 5.1** (`lem: Upper bound strongly isolated vertices`): under forward-backward local
convergence in probability and `AlmostLocalGiantCond P G`,
`\mathbb{P}(\alpha_1(n) ≥ 1 - \zeta + \varepsilon) \to 0`. -/
theorem stronglyIsolatedProp_prob_ge_add_tendsto_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : (n : ℕ) → Ω → Digraph (Fin n)}
    (hGm : ∀ n, IsRandomDigraph (G n)) {μ : ProbabilityMeasure RootedDigraphSpace}
    (hconv : TendstoFBLocalInProb P G μ) (hcond : AlmostLocalGiantCond P G)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P.real {ω | 1 - survivalProb μ + ε ≤ stronglyIsolatedProp (G n ω)})
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (sccCount_prop_prob_ge_add_tendsto_zero hGm hconv hcond hε) (fun _ ↦ measureReal_nonneg)
    fun n ↦ measureReal_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  exact hω.trans (stronglyIsolatedProp_le_sccCount_prop (G n ω))

end LimitingNumberOfSCCsAndUpperBounds

section LocallyTreeLikeGraphs

/-- Event `{x : |\partial B_k^-(o)| = 0 \lor |\partial B_k^+(o)| = 0}` on `RootedDigraphSpace`
(`lem: number of strongly isolated vertices in locally tree-like graphs`). -/
def ballBoundaryZeroSet (k : ℕ) : Set RootedDigraphSpace :=
  {x : RootedDigraphSpace | inBoundaryCardSpace k x = 0 ∨ outBoundaryCardSpace k x = 0}

lemma ballBoundaryZeroSet_def (k : ℕ) : ballBoundaryZeroSet k =
    {x : RootedDigraphSpace | inBoundaryCardSpace k x = 0 ∨ outBoundaryCardSpace k x = 0} := by rfl

@[simp, grind =]
theorem mem_ballBoundaryZeroSet_iff {k : ℕ} {x : RootedDigraphSpace} :
    x ∈ ballBoundaryZeroSet k ↔
      inBoundaryCardSpace k x = 0 ∨ outBoundaryCardSpace k x = 0 := by rfl

theorem mem_ballBoundaryZeroSet_iff_of_ballClass_eq {k r : ℕ} (hr : 1 ≤ r) (hkr : k < r)
    {x y : RootedDigraphSpace} (h : ballClass r hr x = ballClass r hr y) :
    x ∈ ballBoundaryZeroSet k ↔ y ∈ ballBoundaryZeroSet k := by
  simp only [mem_ballBoundaryZeroSet_iff, inBoundaryCardSpace_eq_of_ballClass_eq hr hkr h,
    outBoundaryCardSpace_eq_of_ballClass_eq hr hkr h]

theorem measurableSet_ballBoundaryZeroSet (k : ℕ) : MeasurableSet (ballBoundaryZeroSet k) :=
  measurableSet_of_ballClass (Nat.succ_pos k) fun _ _ h ↦
    mem_ballBoundaryZeroSet_iff_of_ballClass_eq (Nat.succ_pos k) (Nat.lt_succ_self k) h

theorem ballBoundaryZeroSet_zero : ballBoundaryZeroSet 0 = ∅ := by
  ext x; obtain ⟨g, rfl⟩ := exists_toRootedDigraphSpace x
  simp only [mem_ballBoundaryZeroSet_iff, inBoundaryCardSpace_toRootedDigraphSpace,
    outBoundaryCardSpace_toRootedDigraphSpace, Set.mem_empty_iff_false, iff_false, not_or]
  have hin : inBallBoundary g.digraph g.root 0 = {g.root} := by
    ext u; rw [mem_inBallBoundary_iff, Nat.cast_zero, Digraph.edist_eq_zero_iff]; rfl
  have hout : outBallBoundary g.digraph g.root 0 = {g.root} := by
    ext u; rw [mem_outBallBoundary_iff, Nat.cast_zero, Digraph.edist_eq_zero_iff, eq_comm]; rfl
  simp [hin, hout]

private lemma inBallBoundary_empty_of_ncard_eq_zero {V : Type*} {D : Digraph V} {v : V}
    (hfin : IsBallFinite D v) {k : ℕ} (h : (inBallBoundary D v k).ncard = 0) :
    inBallBoundary D v k = ∅ :=
  (Set.ncard_eq_zero ((hfin.finite (k + 1)).subset
    (inBallBoundary_subset_fbBallSet_succ _ _ _))).mp h

private lemma inBallBoundary_empty_of_le {V : Type*} {D : Digraph V} {v : V} {k l : ℕ}
    (hk : 1 ≤ k) (hkl : k ≤ l) (hempty : inBallBoundary D v k = ∅) :
    inBallBoundary D v l = ∅ := by
  have hcomp := inBallBoundary_eq_empty_imp_inCompSet_eq hk hempty
  ext u; simp only [mem_inBallBoundary_iff, Set.mem_empty_iff_false, iff_false]; intro hu
  have hu_in : u ∈ inCompSet D v := mem_inCompSet_iff.mpr (hu ▸ ENat.natCast_lt_top l)
  rw [hcomp, mem_inBallSet_iff, hu, Nat.cast_lt] at hu_in; omega

private lemma exists_inBallBoundary_empty_of_inComp_ne_top {V : Type*} {D : Digraph V} {v : V}
    (h : inCompENatCard D v ≠ ⊤) : ∃ k : ℕ, 1 ≤ k ∧ inBallBoundary D v k = ∅ := by
  refine ⟨(inCompENatCard D v).toNat + 1, Nat.succ_pos _, ?_⟩
  have hsub := inCompSet_subset_inBallSet_of_lt (D := D) (v := v)
    (k := (inCompENatCard D v).toNat + 1)
    (by rw [← ENat.natCast_toNat h, Nat.cast_lt]; exact Nat.lt_succ_self _)
  ext u; simp only [mem_inBallBoundary_iff, Set.mem_empty_iff_false, iff_false]; intro hu
  have hu_ball := mem_inBallSet_iff.mp (hsub (mem_inCompSet_iff.mpr (hu ▸ ENat.natCast_lt_top _)))
  rw [hu] at hu_ball; exact lt_irrefl _ hu_ball

theorem monotone_ballBoundaryZeroSet : Monotone ballBoundaryZeroSet := by
  intro k l hkl x hx
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [ballBoundaryZeroSet_zero] at hx; exact False.elim hx
  · obtain ⟨g, rfl⟩ := exists_toRootedDigraphSpace x
    rw [mem_ballBoundaryZeroSet_iff, inBoundaryCardSpace_toRootedDigraphSpace,
      outBoundaryCardSpace_toRootedDigraphSpace] at hx ⊢
    rcases hx with h | h
    · left
      simp [inBallBoundary_empty_of_le hk hkl (inBallBoundary_empty_of_ncard_eq_zero
        g.root_ballFinite h)]
    · right
      have he := inBallBoundary_empty_of_ncard_eq_zero
        ((isBallFinite_reverse_iff g.digraph g.root).mpr g.root_ballFinite) (by simpa using h)
      have hl : inBallBoundary g.digraph.reverse g.root l = ∅ :=
        inBallBoundary_empty_of_le hk hkl he
      simp [show outBallBoundary g.digraph g.root l = ∅ by simpa using hl]

theorem iUnion_ballBoundaryZeroSet : (⋃ k : ℕ, ballBoundaryZeroSet k) = infInOutSetᶜ := by
  ext x
  obtain ⟨g, rfl⟩ := exists_toRootedDigraphSpace x
  simp only [Set.mem_iUnion, mem_ballBoundaryZeroSet_iff, inBoundaryCardSpace_toRootedDigraphSpace,
    outBoundaryCardSpace_toRootedDigraphSpace, Set.mem_compl_iff, mem_infInOutSet_iff,
    inCompENatCardSpace_toRootedDigraphSpace, outCompENatCardSpace_toRootedDigraphSpace, not_and_or]
  constructor
  · rintro ⟨k, hk⟩
    have hkpos : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 ↦ by
      have hm : toRootedDigraphSpace g.digraph g.root g.root_ballFinite ∈ ballBoundaryZeroSet 0 :=
        mem_ballBoundaryZeroSet_iff.mpr (by subst hk0; simpa using hk)
      rw [ballBoundaryZeroSet_zero] at hm; exact hm
    rcases hk with hk | hk
    · have hcomp := inBallBoundary_eq_empty_imp_inCompSet_eq hkpos
        (inBallBoundary_empty_of_ncard_eq_zero g.root_ballFinite hk)
      left; rw [inCompENatCard_def, hcomp, ← ne_eq, Set.encard_ne_top_iff]
      exact (g.root_ballFinite.finite k).subset (inBallSet_subset_fbBallSet _ _ _)
    · have hfinR := (isBallFinite_reverse_iff g.digraph g.root).mpr g.root_ballFinite
      have hcomp := inBallBoundary_eq_empty_imp_inCompSet_eq hkpos
        (inBallBoundary_empty_of_ncard_eq_zero hfinR (by simpa using hk))
      right; rw [outCompENatCard_def, ← inCompSet_reverse, hcomp, inBallSet_reverse,
        ← ne_eq, Set.encard_ne_top_iff]
      exact (g.root_ballFinite.finite k).subset (outBallSet_subset_fbBallSet _ _ _)
  · rintro (h | h)
    · obtain ⟨k, _, hk⟩ := exists_inBallBoundary_empty_of_inComp_ne_top h
      exact ⟨k, Or.inl (by simp [hk])⟩
    · have h' : inCompENatCard g.digraph.reverse g.root ≠ ⊤ := by
        simpa [inCompENatCard_def, outCompENatCard_def] using h
      obtain ⟨k, _, hk⟩ := exists_inBallBoundary_empty_of_inComp_ne_top h'
      have hk' : outBallBoundary g.digraph g.root k = ∅ := by simpa using hk
      exact ⟨k, Or.inr (by simp [hk'])⟩

theorem tendsto_measureReal_ballBoundaryZeroSet (μ : ProbabilityMeasure RootedDigraphSpace) :
    Tendsto (fun k : ℕ ↦ (μ : Measure RootedDigraphSpace).real (ballBoundaryZeroSet k)) atTop
      (𝓝 (1 - survivalProb μ)) := by
  rw [← survivalProb_compl μ, ← iUnion_ballBoundaryZeroSet]
  have hmeas := MeasureTheory.tendsto_measure_iUnion_atTop (μ := (μ : Measure RootedDigraphSpace))
    monotone_ballBoundaryZeroSet
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hmeas

/-- Local certificate `{x : |B_k^-(o) \cap B_k^+(o)| = 1} \cap ballBoundaryZeroSet k` for
strong isolation of the root. -/
def treeIsoApproxSet (k : ℕ) : Set RootedDigraphSpace :=
  {x : RootedDigraphSpace | inOutInterCardSpace k x = 1} ∩ ballBoundaryZeroSet k

lemma treeIsoApproxSet_def (k : ℕ) : treeIsoApproxSet k =
    {x : RootedDigraphSpace | inOutInterCardSpace k x = 1} ∩ ballBoundaryZeroSet k := by rfl

@[simp, grind =]
theorem mem_treeIsoApproxSet_iff {k : ℕ} {x : RootedDigraphSpace} :
    x ∈ treeIsoApproxSet k ↔ inOutInterCardSpace k x = 1 ∧ x ∈ ballBoundaryZeroSet k := by rfl

theorem mem_treeIsoApproxSet_iff_of_ballClass_eq {k : ℕ} {x y : RootedDigraphSpace}
    (h : ballClass (k + 1) (Nat.succ_pos k) x = ballClass (k + 1) (Nat.succ_pos k) y) :
    x ∈ treeIsoApproxSet k ↔ y ∈ treeIsoApproxSet k := by
  simp only [mem_treeIsoApproxSet_iff,
    inOutInterCardSpace_eq_of_ballClass_eq (Nat.succ_pos k) (Nat.le_succ k) h,
    mem_ballBoundaryZeroSet_iff_of_ballClass_eq (Nat.succ_pos k) (Nat.lt_succ_self k) h]

theorem empiricalLocalMean_treeIsoApproxSet_le_stronglyIsolatedProp {n k : ℕ} (hk : 1 ≤ k)
    (D : Digraph (Fin n)) :
    empiricalLocalMean D ((treeIsoApproxSet k).indicator (fun _ ↦ (1 : ℝ))) ≤
      stronglyIsolatedProp D := by
  classical
  rw [empiricalLocalMean_def, stronglyIsolatedProp_def, Fintype.card_fin, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg n))
  rw [stronglyIsolatedCount_def, Set.ncard_eq_toFinset_card']
  have hsum : (∑ v : Fin n,
      (treeIsoApproxSet k).indicator (fun _ ↦ (1 : ℝ)) (finToRootedDigraphSpace D v)) ≤
      ∑ v : Fin n, if v ∈ (stronglyIsolatedSet D).toFinset then (1 : ℝ) else 0 := by
    refine Finset.sum_le_sum fun v _ ↦ ?_
    by_cases hv : finToRootedDigraphSpace D v ∈ treeIsoApproxSet k
    · rw [Set.indicator_of_mem hv]
      have hv' := mem_treeIsoApproxSet_iff.mp hv
      rw [inOutInterCardSpace_finToRootedDigraphSpace] at hv'
      have hinter_eq : inBallSet D v k ∩ outBallSet D v k = {v} := by
        obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp hv'.1
        have hva : v ∈ ({a} : Set (Fin n)) := ha ▸ ⟨self_mem_inBallSet hk, self_mem_outBallSet hk⟩
        exact ha.trans (congrArg singleton (Set.mem_singleton_iff.mp hva).symm)
      have hbdy : inBallBoundary D v k = ∅ ∨ outBallBoundary D v k = ∅ := by
        have hb := hv'.2
        rw [mem_ballBoundaryZeroSet_iff, inBoundaryCardSpace_finToRootedDigraphSpace,
          outBoundaryCardSpace_finToRootedDigraphSpace] at hb
        exact hb.elim (fun h1 ↦ .inl ((Set.ncard_eq_zero (Set.toFinite _)).mp h1))
          (fun h2 ↦ .inr ((Set.ncard_eq_zero (Set.toFinite _)).mp h2))
      have hiso : v ∈ (stronglyIsolatedSet D).toFinset := by
        rw [Set.mem_toFinset, mem_stronglyIsolatedSet_iff]
        exact stronglyIsolated_of_ball_boundary_empty hk hinter_eq hbdy
      simp [hiso]
    · rw [Set.indicator_of_notMem hv]; split_ifs <;> norm_num
  refine hsum.trans_eq ?_
  rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- Unconditional lower bound on `\alpha_1(n)` for locally tree-like digraphs (`IsLocallyTreeLike
P G \mu` alone, without `AlmostLocalGiantCond P G`). -/
theorem stronglyIsolatedProp_prob_le_sub_tendsto_zero_of_isLocallyTreeLike {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : (n : ℕ) → Ω → Digraph (Fin n)} {μ : ProbabilityMeasure RootedDigraphSpace}
    (hltl : IsLocallyTreeLike P G μ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P.real {ω | stronglyIsolatedProp (G n ω) ≤ 1 - survivalProb μ - ε})
      atTop (𝓝 0) := by
  have hconv : TendstoFBLocalInProb P G μ := ((isLocallyTreeLike_def P G μ).mp hltl).1
  have hae : ∀ᵐ x ∂(μ : Measure RootedDigraphSpace), IsAcyclicSpace x :=
    (isLocallyTreeLike_iff_ae.mp hltl).2
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp (tendsto_measureReal_ballBoundaryZeroSet μ)
    (ε / 2) (half_pos hε)
  let k : ℕ := max K 1
  have hk1 : 1 ≤ k := le_max_right K 1
  have hbk : 1 - survivalProb μ - ε / 2 <
      (μ : Measure RootedDigraphSpace).real (ballBoundaryZeroSet k) := by
    have hk' := hK k (le_max_left K 1)
    rw [Real.dist_eq, abs_lt] at hk'; linarith [hk'.1]
  have hmeas_eq : (μ : Measure RootedDigraphSpace).real (treeIsoApproxSet k) =
      (μ : Measure RootedDigraphSpace).real (ballBoundaryZeroSet k) := by
    have hae_set :
        treeIsoApproxSet k =ᵐ[(μ : Measure RootedDigraphSpace)] ballBoundaryZeroSet k := by
      refine ae_iff.mpr (measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp hae))
      intro hacyc; exact hx (by simp [hacyc.inOutInterCardSpace_eq_one hk1])
    simp only [Measure.real, measure_congr hae_set]
  have hloc := hconv.tendstoInProb_indicator_of_ballClass (Nat.succ_pos k) (treeIsoApproxSet k)
    fun _ _ h ↦ mem_treeIsoApproxSet_iff_of_ballClass_eq h
  have hprob := hloc.prob_sub_le_tendsto_zero (half_pos hε)
  rw [hmeas_eq] at hprob
  have hle_b : 1 - survivalProb μ - ε ≤
      (μ : Measure RootedDigraphSpace).real (ballBoundaryZeroSet k) - ε / 2 := by linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hprob
    (fun _ ↦ measureReal_nonneg) fun n ↦ measureReal_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  exact (empiricalLocalMean_treeIsoApproxSet_le_stronglyIsolatedProp hk1 (G n ω)).trans
    (hω.trans hle_b)

/-- **Lemma 5.2** (`lem: number of strongly isolated vertices in locally tree-like graphs`):
under `IsLocallyTreeLike P G \mu` and `AlmostLocalGiantCond P G`, `\alpha_1(n) \to_{\mathbb{P}}
1 - \zeta`. -/
theorem stronglyIsolatedProp_tendstoInProb_of_isLocallyTreeLike {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : (n : ℕ) → Ω → Digraph (Fin n)}
    (hGm : ∀ n, IsRandomDigraph (G n)) {μ : ProbabilityMeasure RootedDigraphSpace}
    (hltl : IsLocallyTreeLike P G μ) (hcond : AlmostLocalGiantCond P G) :
    TendstoInProb P (fun n ω ↦ stronglyIsolatedProp (G n ω)) (fun _ ↦ 1 - survivalProb μ) := by
  have hconv : TendstoFBLocalInProb P G μ := ((isLocallyTreeLike_def P G μ).mp hltl).1
  rw [tendstoInProb_iff_measureReal]
  intro ε hε
  have hsum : Tendsto (fun n : ℕ ↦
      P.real {ω | stronglyIsolatedProp (G n ω) ≤ 1 - survivalProb μ - ε} +
      P.real {ω | 1 - survivalProb μ + ε ≤ stronglyIsolatedProp (G n ω)}) atTop (𝓝 0) := by
    simpa using (stronglyIsolatedProp_prob_le_sub_tendsto_zero_of_isLocallyTreeLike hltl hε).add
      (stronglyIsolatedProp_prob_ge_add_tendsto_zero hGm hconv hcond hε)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ measureReal_nonneg) fun n ↦
      prob_abs_sub_ge_le_of_two_sides P (fun ω ↦ stronglyIsolatedProp (G n ω))
        (1 - survivalProb μ) ε

/-- **Theorem 1.6** (`thm: Number of scc in locally tree-like graph`): for a locally tree-like
random digraph sequence satisfying `AlmostLocalGiantCond P G`, `K_n / n \to_{\mathbb{P}} 1 -
\zeta`. -/
theorem sccCount_prop_tendstoInProb_of_isLocallyTreeLike {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : (n : ℕ) → Ω → Digraph (Fin n)}
    (hGm : ∀ n, IsRandomDigraph (G n)) {μ : ProbabilityMeasure RootedDigraphSpace}
    (hltl : IsLocallyTreeLike P G μ) (hcond : AlmostLocalGiantCond P G) :
    TendstoInProb P (fun n ω ↦ (sccCount (G n ω) : ℝ) / (n : ℝ))
      (fun _ ↦ 1 - survivalProb μ) := by
  have hconv : TendstoFBLocalInProb P G μ := ((isLocallyTreeLike_def P G μ).mp hltl).1
  have hA := stronglyIsolatedProp_tendstoInProb_of_isLocallyTreeLike hGm hltl hcond
  have hmax := maxSCCSize_prop_tendstoInProb_of_almostLocalGiantCond hGm hconv hcond
  have hinv : TendstoInProb P (fun n _ ↦ (n : ℝ)⁻¹) (fun _ ↦ 0) :=
    tendstoInProb_of_tendsto_const P (by
      simpa [one_div] using
        (tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  have hB : TendstoInProb P
      (fun n ω ↦ 1 - (maxSCCSize (G n ω) : ℝ) / (n : ℝ) + (n : ℝ)⁻¹)
      (fun _ ↦ 1 - survivalProb μ) := by
    simpa using ((tendstoInProb_const P 1).sub hmax).add hinv
  refine TendstoInProb.squeeze
    (Eventually.of_forall fun n ω ↦ stronglyIsolatedProp_le_sccCount_prop (G n ω))
    (eventually_atTop.mpr ⟨1, fun n hn ω ↦ sccCount_prop_le_one_sub_maxSCCSize_add_inv hn (G n ω)⟩)
    hA hB

theorem sccRecipSpace_eq_indicator_of_isAcyclicSpace {x : RootedDigraphSpace}
    (hx : IsAcyclicSpace x) : sccRecipSpace x = infInOutSetᶜ.indicator (fun _ ↦ (1 : ℝ)) x := by
  by_cases hinf : x ∈ infInOutSet <;> simp [hinf, hx.sccENatCardSpace_eq_one]

/-- **Remark 1.7** (`Locally tree-like digraphs are special`): when `\mu` is supported on acyclic
rooted digraphs, the limit formula of Theorem 1.5 coincides with `1 - \zeta`. -/
theorem integral_sccRecipSpace_eq_one_sub_survivalProb_of_isAcyclic
    {μ : ProbabilityMeasure RootedDigraphSpace}
    (hμ : (μ : Measure RootedDigraphSpace) {x : RootedDigraphSpace | IsAcyclicSpace x} = 1) :
    ∫ x, sccRecipSpace x ∂(μ : Measure RootedDigraphSpace) = 1 - survivalProb μ := by
  have hae : ∀ᵐ x ∂(μ : Measure RootedDigraphSpace), IsAcyclicSpace x :=
    ae_iff.mpr ((MeasureTheory.prob_compl_eq_zero_iff measurableSet_isAcyclicSpace).mpr hμ)
  have hcongr :
      sccRecipSpace =ᵐ[(μ : Measure RootedDigraphSpace)] infInOutSetᶜ.indicator (fun _ ↦ (1 : ℝ)) :=
    hae.mono fun _ hx ↦ sccRecipSpace_eq_indicator_of_isAcyclicSpace hx
  rw [integral_congr_ae hcongr, integral_indicator measurableSet_infInOutSet.compl,
    setIntegral_const, smul_eq_mul, mul_one, survivalProb_compl]

end LocallyTreeLikeGraphs

section SurvivalAndWeakCompComparisons

/-- Event `{x : |\mathscr{C}_o| = \infty}` of an infinite strongly connected component. -/
def sccInfSet : Set RootedDigraphSpace := {x : RootedDigraphSpace | sccENatCardSpace x = ⊤}

lemma sccInfSet_def : sccInfSet = {x : RootedDigraphSpace | sccENatCardSpace x = ⊤} := by rfl

@[simp, grind =]
theorem mem_sccInfSet_iff {x : RootedDigraphSpace} :
    x ∈ sccInfSet ↔ sccENatCardSpace x = ⊤ := by rfl

/-- Infinite-SCC survival probability `\zeta' = \mu(|\mathscr{C}_o| = \infty)` (`Section 6.1`).
-/
noncomputable def sccInfProb (μ : ProbabilityMeasure RootedDigraphSpace) : ℝ :=
  (μ : Measure RootedDigraphSpace).real sccInfSet

lemma sccInfProb_def (μ : ProbabilityMeasure RootedDigraphSpace) :
    sccInfProb μ = (μ : Measure RootedDigraphSpace).real sccInfSet := by rfl

theorem sccInfSet_subset_infInOutSet : sccInfSet ⊆ infInOutSet := fun x hx ↦ by
  rw [mem_sccInfSet_iff] at hx; rw [mem_infInOutSet_iff]
  exact ⟨eq_top_iff.mpr (hx ▸ sccENatCardSpace_le_inCompENatCardSpace x),
    eq_top_iff.mpr (hx ▸ sccENatCardSpace_le_outCompENatCardSpace x)⟩

/-- Comparison `\zeta' \le \zeta` (Remark `rem-limiting-giant` & Section 6.1). -/
theorem sccInfProb_le_survivalProb (μ : ProbabilityMeasure RootedDigraphSpace) :
    sccInfProb μ ≤ survivalProb μ := by
  rw [sccInfProb_def, survivalProb_def]; exact measureReal_mono sccInfSet_subset_infInOutSet

theorem sccInfProb_eq_zero_of_isAcyclic {μ : ProbabilityMeasure RootedDigraphSpace}
    (hμ : (μ : Measure RootedDigraphSpace) {x : RootedDigraphSpace | IsAcyclicSpace x} = 1) :
    sccInfProb μ = 0 := by
  have hsub : sccInfSet ⊆ {x : RootedDigraphSpace | IsAcyclicSpace x}ᶜ := fun x hx hacyc ↦
    absurd (mem_sccInfSet_iff.mp hx ▸ hacyc.sccENatCardSpace_eq_one) (by decide)
  rw [sccInfProb_def, Measure.real,
    measure_mono_null hsub ((prob_compl_eq_zero_iff measurableSet_isAcyclicSpace).mpr hμ),
    ENNReal.toReal_zero]

/-- Set `{x : |\mathscr{C}^-_o| \ge k}` on `RootedDigraphSpace`. -/
def largeInSet (k : ℕ) : Set RootedDigraphSpace :=
  {x : RootedDigraphSpace | (k : ℕ∞) ≤ inCompENatCardSpace x}

lemma largeInSet_def (k : ℕ) :
    largeInSet k = {x : RootedDigraphSpace | (k : ℕ∞) ≤ inCompENatCardSpace x} := by rfl

@[simp, grind =]
theorem mem_largeInSet_iff {k : ℕ} {x : RootedDigraphSpace} :
    x ∈ largeInSet k ↔ (k : ℕ∞) ≤ inCompENatCardSpace x := by rfl

/-- Set `{x : |\mathscr{C}^-_o| = \infty}` on `RootedDigraphSpace`. -/
def infInSet : Set RootedDigraphSpace := {x : RootedDigraphSpace | inCompENatCardSpace x = ⊤}

lemma infInSet_def : infInSet = {x : RootedDigraphSpace | inCompENatCardSpace x = ⊤} := by rfl

@[simp, grind =]
theorem mem_infInSet_iff {x : RootedDigraphSpace} :
    x ∈ infInSet ↔ inCompENatCardSpace x = ⊤ := by rfl

theorem antitone_largeInSet : Antitone largeInSet := fun _ _ h _ hx ↦ by
  rw [mem_largeInSet_iff] at hx ⊢; exact (Nat.cast_le.mpr h).trans hx

theorem infInSet_eq_iInter : infInSet = ⋂ k : ℕ, largeInSet k := by
  ext x; simp [ENat.eq_top_iff_forall_ge]

theorem measurableSet_largeInSet (k : ℕ) : MeasurableSet (largeInSet k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [show largeInSet 0 = Set.univ from by ext x; simp]; exact MeasurableSet.univ
  · exact measurableSet_of_ballClass hk fun _ _ h ↦
      inCompENatCard_ge_iff_of_ballClass_eq hk le_rfl h

theorem tendsto_measureReal_largeInSet (μ : ProbabilityMeasure RootedDigraphSpace) :
    Tendsto (fun k : ℕ ↦ (μ : Measure RootedDigraphSpace).real (largeInSet k)) atTop
      (𝓝 ((μ : Measure RootedDigraphSpace).real infInSet)) := by
  rw [infInSet_eq_iInter]
  have hmeas := MeasureTheory.tendsto_measure_iInter_atTop
    (fun k ↦ (measurableSet_largeInSet k).nullMeasurableSet)
    antitone_largeInSet ⟨0, measure_ne_top (μ : Measure RootedDigraphSpace) _⟩
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hmeas

/-- Vertex set `\mathscr{C}_{\max}^+` of the out-component of `maxSCCFinset D`. -/
def outCompMaxSCCSet {V : Type*} [Fintype V] (D : Digraph V) : Set V :=
  ⋃ v ∈ maxSCCFinset D, outCompSet D v

lemma outCompMaxSCCSet_def {V : Type*} [Fintype V] (D : Digraph V) :
    outCompMaxSCCSet D = ⋃ v ∈ maxSCCFinset D, outCompSet D v := by rfl

/-- Cardinality `|\mathscr{C}_{\max}^+|` of the out-component of `maxSCCFinset D`. -/
noncomputable def outCompMaxSCCCard {V : Type*} [Fintype V] (D : Digraph V) : ℕ :=
  (outCompMaxSCCSet D).ncard

lemma outCompMaxSCCCard_def {V : Type*} [Fintype V] (D : Digraph V) :
    outCompMaxSCCCard D = (outCompMaxSCCSet D).ncard := by rfl

theorem outCompMaxSCCSet_eq_outCompSet_of_mem {V : Type*} [Fintype V] {D : Digraph V} {v : V}
    (hv : v ∈ maxSCCFinset D) : outCompMaxSCCSet D = outCompSet D v := by
  have _ : Nonempty V := ⟨v⟩
  obtain ⟨C, hC_eq, _⟩ := (isMaxSCCFinset_def D (maxSCCFinset D)).mp (isMaxSCCFinset_maxSCCFinset D)
  have hvC : D.toSCC v = C := Digraph.SCC.mem_finset.mp (hC_eq.symm ▸ hv)
  ext x; simp only [outCompMaxSCCSet_def, Set.mem_iUnion, exists_prop]
  refine ⟨?_, fun hx ↦ ⟨v, hv, hx⟩⟩
  rintro ⟨u, hu, hx⟩
  have huC : D.toSCC u = C := Digraph.SCC.mem_finset.mp (hC_eq.symm ▸ hu)
  rwa [← outCompSet_eq_of_toSCC_eq (huC.trans hvC.symm)]

theorem outCompMaxSCCCard_eq_outCompCard_of_mem {V : Type*} [Fintype V] {D : Digraph V} {v : V}
    (hv : v ∈ maxSCCFinset D) : outCompMaxSCCCard D = outCompCard D v := by
  rw [outCompMaxSCCCard_def, outCompCard_def, outCompMaxSCCSet_eq_outCompSet_of_mem hv]

theorem maxSCCSize_le_inCompCard_of_mem_outCompMaxSCCSet {V : Type*} [Fintype V] {D : Digraph V}
    {x : V} (hx : x ∈ outCompMaxSCCSet D) : maxSCCSize D ≤ inCompCard D x := by
  simp only [outCompMaxSCCSet_def, Set.mem_iUnion, exists_prop] at hx
  obtain ⟨v, hv_mem, hxv⟩ := hx
  have _ : Nonempty V := ⟨v⟩
  obtain ⟨C, hC_eq, hC_card⟩ :=
    (isMaxSCCFinset_def D (maxSCCFinset D)).mp (isMaxSCCFinset_maxSCCFinset D)
  have hvC : D.toSCC v = C := Digraph.SCC.mem_finset.mp (hC_eq.symm ▸ hv_mem)
  have hsub : (maxSCCFinset D : Set V) ⊆ inCompSet D x := by
    intro u hu
    have huC : D.toSCC u = C := Digraph.SCC.mem_finset.mp (hC_eq.symm ▸ hu)
    have huv : D.edist u v < ⊤ := by
      rw [lt_top_iff_ne_top, Digraph.edist_ne_top_iff_reflTransGen]
      exact (Digraph.toSCC_eq_iff.mp (huC.trans hvC.symm)).1
    exact mem_inCompSet_iff.mpr (lt_of_le_of_lt (D.edist_triangle u v x)
      (WithTop.add_lt_top.mpr ⟨huv, mem_outCompSet_iff.mp hxv⟩))
  rw [← hC_card, hC_eq, ← Set.ncard_coe_finset, inCompCard_def]
  exact Set.ncard_le_ncard hsub (Set.toFinite _)

theorem outCompMaxSCCCard_le_card_filter_inCompCard {n k : ℕ} {D : Digraph (Fin n)}
    (hk : k ≤ maxSCCSize D) : outCompMaxSCCCard D ≤ #{x : Fin n | k ≤ inCompCard D x} := by
  classical
  rw [outCompMaxSCCCard_def, ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard (fun x hx ↦ ?_) (Set.toFinite _)
  simpa using hk.trans (maxSCCSize_le_inCompCard_of_mem_outCompMaxSCCSet hx)

/-- **Section 6.2 bound** (`sec-large-weak-components`): under forward-backward local convergence
in probability and `|\mathscr{C}_{\max}| \to_{\mathbb{P}} \infty`,
`|\mathscr{C}_{\max}^+| / n \le \mu(|\mathscr{C}^-_o| = \infty) + o_{\mathbb{P}}(1)`. -/
theorem outCompMaxSCC_prop_prob_ge_add_tendsto_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : (n : ℕ) → Ω → Digraph (Fin n)}
    {μ : ProbabilityMeasure RootedDigraphSpace} (hconv : TendstoFBLocalInProb P G μ)
    (hmax_div : ∀ M : ℕ, Tendsto (fun n ↦ P.real {ω | maxSCCSize (G n ω) < M}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P.real {ω | (μ : Measure RootedDigraphSpace).real infInSet + ε ≤
      (outCompMaxSCCCard (G n ω) : ℝ) / (n : ℝ)}) atTop (𝓝 0) := by
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp (tendsto_measureReal_largeInSet μ) (ε / 2) (half_pos hε)
  let k : ℕ := max K 1
  have hk1 : 1 ≤ k := le_max_right K 1
  have hlk : (μ : Measure RootedDigraphSpace).real (largeInSet k) <
      (μ : Measure RootedDigraphSpace).real infInSet + ε / 2 := by
    have hk' := hK k (le_max_left K 1); rw [Real.dist_eq, abs_lt] at hk'; linarith [hk'.2]
  have hloc := hconv.tendstoInProb_indicator_of_ballClass hk1 (largeInSet k)
    fun _ _ h ↦ inCompENatCard_ge_iff_of_ballClass_eq hk1 le_rfl h
  have hsum : Tendsto (fun n : ℕ ↦
      P.real {ω | maxSCCSize (G n ω) < k} +
      P.real {ω | ε / 2 ≤ empiricalLocalMean (G n ω) ((largeInSet k).indicator (fun _ ↦ (1 : ℝ))) -
        (μ : Measure RootedDigraphSpace).real (largeInSet k)}) atTop (𝓝 0) := by
    simpa using (hmax_div k).add (hloc.prob_sub_ge_tendsto_zero (half_pos hε))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ measureReal_nonneg) fun n ↦ (measureReal_mono ?_).trans (measureReal_union_le _ _)
  classical intro ω hω; by_contra hnot
  simp only [Set.mem_ofPred_eq, Set.mem_union, not_or, not_lt, not_le] at hω hnot
  have heq_mean : empiricalLocalMean (G n ω) ((largeInSet k).indicator (fun _ ↦ (1 : ℝ))) =
      ((#{x : Fin n | k ≤ inCompCard (G n ω) x} : ℕ) : ℝ) / (n : ℝ) := by
    rw [empiricalLocalMean_def, div_eq_inv_mul]; congr 1; rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hmem : finToRootedDigraphSpace (G n ω) v ∈ largeInSet k ↔ k ≤ inCompCard (G n ω) v := by
      rw [finToRootedDigraphSpace_def, mem_largeInSet_iff,
        inCompENatCardSpace_toRootedDigraphSpace, ← natCast_inCompCard_eq_inCompENatCard,
        Nat.cast_le]
    by_cases hv : k ≤ inCompCard (G n ω) v
    · simp [Set.indicator_of_mem (hmem.mpr hv), hv]
    · simp [Set.indicator_of_notMem (fun h ↦ hv (hmem.mp h)), hv]
  have hcard_le : (outCompMaxSCCCard (G n ω) : ℝ) / (n : ℝ) ≤
      empiricalLocalMean (G n ω) ((largeInSet k).indicator (fun _ ↦ (1 : ℝ))) :=
    heq_mean ▸ div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (outCompMaxSCCCard_le_card_filter_inCompCard hnot.1)) (Nat.cast_nonneg n)
  linarith [hnot.2]

end SurvivalAndWeakCompComparisons

end Papers.arxiv_2403_02137
