module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabine Jansen, Jan Philipp Neumann,
   "Hierarchical Cubes: Gibbs Measures and Decay of Correlations", arXiv:2406.06249,
   https://arxiv.org/abs/2406.06249v1, DOI: https://doi.org/10.1007/s10955-024-03375-9. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.UnitInterval
public import Papers.arxiv_2406_06249.GibbsDefinition
public import Papers.arxiv_2406_06249.HierarchicalMetric

import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# The Top-Down Equations and Ancestor Summability on Hierarchical Cubes

This module introduces the top-down equations `IsTopDownMeasure rho P` on `Set (HierCube d)` with
parameters `rho : HierCube d → unitInterval` and establishes non-overlap support, marginal bounds,
infinite-product formulas for ancestor void probabilities over `blocksAbove B` and
`blocksAboveSet ↑ℬ`, and summability of `rho` along ancestor rays.

## Main declarations

* `Papers.arxiv_2406_06249.IsTopDownMeasure`,
  `Papers.arxiv_2406_06249.isTopDownMeasure_def`,
  `Papers.arxiv_2406_06249.IsTopDownMeasure.isProbabilityMeasure`,
  `Papers.arxiv_2406_06249.IsTopDownMeasure.topDown`: the top-down equations on cube
  configurations.
* `Papers.arxiv_2406_06249.IsTopDownMeasure.ae_isNonOverlap`,
  `Papers.arxiv_2406_06249.IsTopDownMeasure.measure_mem_le`: non-overlap support and single-cube
  marginal upper bound.
* `Papers.arxiv_2406_06249.IsTopDownMeasure.measure_disjoint_blocksAbove`,
  `Papers.arxiv_2406_06249.IsTopDownMeasure.summable_blocksAbove`,
  `Papers.arxiv_2406_06249.IsTopDownMeasure.measure_disjoint_blocksAboveSet`,
  `Papers.arxiv_2406_06249.IsTopDownMeasure.summable_blocksAboveSet`: ancestor void probability
  product formulas and ancestor summability.

## Source correspondence

Formalizes Sabine Jansen and Jan Philipp Neumann, *Hierarchical cubes: Gibbs measures and decay
of correlations* (`arXiv:2406.06249`), Section 3.1 (`\eqref{eq:topdown}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_06249

open MeasureTheory ProbabilityTheory Set unitInterval
open scoped ENNReal NNReal Topology

section TopDown

private lemma unitInterval_toNNReal_ennreal_le_one (x : unitInterval) :
    (toNNReal x : ℝ≥0∞) ≤ 1 := ENNReal.coe_le_coe.2 (NNReal.coe_le_coe.1 x.2.2)

private lemma prod_one_sub_bound {ι : Type*} (s : Finset ι) {a : ι → ℝ}
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) :
    (1 + ∑ i ∈ s, a i) * ∏ i ∈ s, (1 - a i) ≤ 1 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    have ha0' : ∀ j ∈ s, 0 ≤ a j := fun j hj ↦ ha0 j (Finset.mem_insert_of_mem hj)
    have ha1' : ∀ j ∈ s, a j ≤ 1 := fun j hj ↦ ha1 j (Finset.mem_insert_of_mem hj)
    have hai0 : 0 ≤ a i := ha0 i (Finset.mem_insert_self i s)
    rw [Finset.sum_insert hi, Finset.prod_insert hi, ← mul_assoc]
    calc ((1 + (a i + ∑ j ∈ s, a j)) * (1 - a i)) * ∏ j ∈ s, (1 - a j)
        ≤ (1 + ∑ j ∈ s, a j) * ∏ j ∈ s, (1 - a j) := mul_le_mul_of_nonneg_right
          (by nlinarith [mul_nonneg hai0 (add_nonneg (Finset.sum_nonneg ha0') hai0)])
          (Finset.prod_nonneg fun j hj ↦ sub_nonneg.2 (ha1' j hj))
      _ ≤ 1 := ih ha0' ha1'

variable {d : ℕ} [NeZero d]

/-- A probability measure `P` on `Set (HierCube d)` satisfies the top-down equations with
parameters `rho : HierCube d → unitInterval` if for every cube `B` and measurable event `A`,
$$P(\omega \ni B, \, \omega \setminus \mathbb{B}_B \in A) = \widehat\rho(B) \,
  P(\omega \cap \mathbb{A}_B^* = \varnothing, \, \omega \setminus \mathbb{B}_B \in A).$$ -/
def IsTopDownMeasure (rho : HierCube d → unitInterval) (P : Measure (Set (HierCube d))) : Prop :=
  IsProbabilityMeasure P ∧
    ∀ (B : HierCube d) {A : Set (Set (HierCube d))}, MeasurableSet A →
      P {ω | B ∈ ω ∧ ω \ blocksBelow B ∈ A} = (toNNReal (rho B) : ℝ≥0∞) *
        P {ω | Disjoint ω (blocksStrictAbove B) ∧ ω \ blocksBelow B ∈ A}

/-- Definitional expansion of `IsTopDownMeasure`. -/
theorem isTopDownMeasure_def (rho : HierCube d → unitInterval) (P : Measure (Set (HierCube d))) :
    IsTopDownMeasure rho P ↔ IsProbabilityMeasure P ∧
      ∀ (B : HierCube d) {A : Set (Set (HierCube d))}, MeasurableSet A →
        P {ω | B ∈ ω ∧ ω \ blocksBelow B ∈ A} = (toNNReal (rho B) : ℝ≥0∞) *
          P {ω | Disjoint ω (blocksStrictAbove B) ∧ ω \ blocksBelow B ∈ A} := Iff.rfl

variable {rho : HierCube d → unitInterval} {P : Measure (Set (HierCube d))}

/-- A measure satisfying the top-down equations is a probability measure. -/
theorem IsTopDownMeasure.isProbabilityMeasure (hP : IsTopDownMeasure rho P) :
    IsProbabilityMeasure P := hP.1

/-- The top-down equation for a cube `B` and measurable event `A`. -/
theorem IsTopDownMeasure.topDown (hP : IsTopDownMeasure rho P) (B : HierCube d)
    {A : Set (Set (HierCube d))} (hA : MeasurableSet A) :
    P {ω | B ∈ ω ∧ ω \ blocksBelow B ∈ A} = (toNNReal (rho B) : ℝ≥0∞) *
      P {ω | Disjoint ω (blocksStrictAbove B) ∧ ω \ blocksBelow B ∈ A} := hP.2 B hA

/-- Every solution to the top-down equations is supported on non-overlapping configurations. -/
theorem IsTopDownMeasure.ae_isNonOverlap (hP : IsTopDownMeasure rho P) :
    P {ω | IsNonOverlap ω} = 1 := by
  have := hP.isProbabilityMeasure
  let bad : HierCube d → Set (Set (HierCube d)) :=
    fun B ↦ {ω | B ∈ ω ∧ ¬Disjoint (ω \ blocksBelow B) (blocksStrictAbove B)}
  refine (prob_compl_eq_zero_iff (measurableSet_isNonOverlap d)).1
    (measure_mono_null (t := ⋃ B, bad B) (fun ω hω ↦ ?_) (measure_iUnion_null fun B ↦ ?_))
  · rw [Set.mem_compl_iff, Set.mem_ofPred_eq,
      isNonOverlap_iff_disjoint_blocksStrictAboveSet, Set.disjoint_left] at hω
    push Not at hω; obtain ⟨B', hB'ω, hB'A⟩ := hω
    obtain ⟨B, hBω, hlt⟩ := mem_blocksStrictAboveSet.1 hB'A
    exact Set.mem_iUnion.2 ⟨B, hBω, Set.disjoint_left.not.2 fun h ↦
      h ⟨hB'ω, fun hmem ↦ not_le_of_gt hlt (mem_blocksBelow.1 hmem)⟩ (mem_blocksStrictAbove.2 hlt)⟩
  · have heq := hP.topDown B (measurableSet_disjoint_blocksStrictAbove B).compl
    rw [show {ω : Set (HierCube d) | Disjoint ω (blocksStrictAbove B) ∧
        ω \ blocksBelow B ∈ ({S : Set (HierCube d) | Disjoint S (blocksStrictAbove B)}ᶜ)} = ∅ by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false,
        not_and, not_not]; exact fun hd ↦ hd.mono_left Set.sdiff_subset,
      measure_empty, mul_zero] at heq; exact heq

/-- For a top-down solution, the marginal probability of `B ∈ ω` is at most `rho B`. -/
theorem IsTopDownMeasure.measure_mem_le (hP : IsTopDownMeasure rho P) (B : HierCube d) :
    P {ω | B ∈ ω} ≤ (toNNReal (rho B) : ℝ≥0∞) := by
  have := hP.isProbabilityMeasure; have htd := hP.topDown B MeasurableSet.univ
  rw [show {ω : Set (HierCube d) | B ∈ ω ∧ ω \ blocksBelow B ∈ (Set.univ : Set _)} =
    {ω | B ∈ ω} by ext; simp] at htd
  exact htd.le.trans (mul_le_of_le_one_right zero_le prob_le_one)

private lemma measure_disjoint_peel_min (hP : IsTopDownMeasure rho P) {T : Set (HierCube d)}
    (hup : ∀ ⦃C C' : HierCube d⦄, C ∈ T → C ≤ C' → C' ∈ T) {B : HierCube d}
    (hBT : B ∈ T) (hmin : T ∩ blocksBelow B = {B}) :
    P {ω | Disjoint ω T} = (toNNReal (σ (rho B)) : ℝ≥0∞) * P {ω | Disjoint ω (T \ {B})} := by
  have := hP.isProbabilityMeasure
  have hsub_sa : blocksStrictAbove B ⊆ T \ {B} := fun C hC ↦
    ⟨hup hBT (mem_blocksStrictAbove.1 hC).le, (mem_blocksStrictAbove.1 hC).ne'⟩
  have hdisj_tb : Disjoint (T \ {B}) (blocksBelow B) := Set.disjoint_left.2 fun C hCT hCBb ↦ by
    have hmem : C ∈ T ∩ blocksBelow B := ⟨hCT.1, hCBb⟩
    rw [hmin, Set.mem_singleton_iff] at hmem; exact hCT.2 hmem
  have hpart : {ω : Set (HierCube d) | Disjoint ω (T \ {B})} =
      {ω | B ∈ ω ∧ Disjoint (ω \ blocksBelow B) (T \ {B})} ∪ {ω | Disjoint ω T} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.disjoint_left, mem_sdiff,
      mem_singleton_iff]; constructor
    · intro hd; by_cases hBω : B ∈ ω
      · exact Or.inl ⟨hBω, fun C hCdiff hCT ↦ hd hCdiff.1 hCT⟩
      · exact Or.inr fun C hCω hCT ↦ if hCB : C = B then hBω (hCB ▸ hCω) else hd hCω ⟨hCT, hCB⟩
    · rintro (⟨_, hd⟩ | hd) C hCω ⟨hCT, hCB⟩
      · exact hd ⟨hCω, fun hCb ↦ Set.disjoint_left.1 hdisj_tb ⟨hCT, hCB⟩ hCb⟩ ⟨hCT, hCB⟩
      · exact hd hCω hCT
  have htd := hP.topDown B (measurableSet_disjoint_of_countable (T \ {B}) (Set.to_countable _))
  dsimp only [Set.mem_ofPred_eq] at htd
  rw [show {ω : Set (HierCube d) | Disjoint ω (blocksStrictAbove B) ∧
      Disjoint (ω \ blocksBelow B) (T \ {B})} = {ω | Disjoint ω (T \ {B})} by
    ext ω; simp only [Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, hd⟩ ↦ Set.disjoint_left.2 fun C hCω hCT ↦
        Set.disjoint_left.1 hd ⟨hCω, fun hCb ↦ Set.disjoint_left.1 hdisj_tb hCT hCb⟩ hCT,
      fun hd ↦ ⟨hd.mono_right hsub_sa, hd.mono_left Set.sdiff_subset⟩⟩] at htd
  have hd_part : Disjoint
      {ω : Set (HierCube d) | B ∈ ω ∧ Disjoint (ω \ blocksBelow B) (T \ {B})}
      {ω | Disjoint ω T} :=
    Set.disjoint_left.2 fun _ h1 h2 ↦ Set.disjoint_left.1 h2 h1.1 hBT
  have hsplit : (toNNReal (rho B) : ℝ≥0∞) * P {ω | Disjoint ω (T \ {B})} +
      (toNNReal (σ (rho B)) : ℝ≥0∞) * P {ω | Disjoint ω (T \ {B})} =
      (toNNReal (rho B) : ℝ≥0∞) * P {ω | Disjoint ω (T \ {B})} + P {ω | Disjoint ω T} := by
    conv_lhs => rw [← add_mul, ← ENNReal.coe_add, unitInterval.toNNReal_add_toNNReal_symm,
      ENNReal.coe_one, one_mul, hpart]
    rw [measure_union hd_part (measurableSet_disjoint_of_countable T (Set.to_countable T)), htd]
  exact (ENNReal.add_right_inj (ENNReal.mul_ne_top (by simp) (measure_ne_top P _))).1 hsplit.symm

private lemma measure_disjoint_blocksAbove_iterParent (hP : IsTopDownMeasure rho P)
    (B : HierCube d) (n : ℕ) :
    P {ω | Disjoint ω (blocksAbove B)} =
      (∏ k ∈ Finset.range n, (toNNReal (σ (rho (B.iterParent k))) : ℝ≥0∞)) *
        P {ω | Disjoint ω (blocksAbove (B.iterParent n))} := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmin : blocksAbove (B.iterParent n) ∩ blocksBelow (B.iterParent n) =
        {B.iterParent n} := by
      ext C; simp only [mem_inter_iff, mem_blocksAbove, mem_blocksBelow, mem_singleton_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, by rintro rfl; exact ⟨le_rfl, le_rfl⟩⟩
    have hsdiff : blocksAbove (B.iterParent n) \ {B.iterParent n} =
        blocksAbove (B.iterParent (n + 1)) := by
      rw [← blocksStrictAbove_eq_sdiff, blocksStrictAbove_eq_blocksAbove_parent,
        ← HierCube.iterParent_one, ← HierCube.iterParent_add]
    have hstep := measure_disjoint_peel_min hP
      (fun _ _ hC hCC' ↦ mem_blocksAbove.2 (le_trans (mem_blocksAbove.1 hC) hCC'))
      (mem_blocksAbove.2 le_rfl) hmin
    rw [hsdiff] at hstep; rw [ih, hstep, Finset.prod_range_succ, mul_assoc]

private lemma tendsto_measure_disjoint_blocksAbove_iterParent (hP : IsTopDownMeasure rho P)
    (B : HierCube d) :
    Filter.Tendsto (fun n : ℕ ↦ P {ω | Disjoint ω (blocksAbove (B.iterParent n))})
      Filter.atTop (𝓝 1) := by
  have := hP.isProbabilityMeasure
  let s : ℕ → Set (Set (HierCube d)) := fun n ↦ {ω | Disjoint ω (blocksAbove (B.iterParent n))}
  have hmono : Monotone s := fun m n hmn ω hω ↦ hω.mono_right fun C hC ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    exact mem_blocksAbove.2 (((B.iterParent m).le_iterParent k).trans
      (by rw [← HierCube.iterParent_add]; exact mem_blocksAbove.1 hC))
  have hunion : P (⋃ n : ℕ, s n) = 1 := by
    refine le_antisymm prob_le_one ?_; rw [← hP.ae_isNonOverlap]; refine measure_mono fun ω hω ↦ ?_
    by_cases hdisj : Disjoint ω (blocksAbove B)
    · exact Set.mem_iUnion.2 ⟨0, by simpa [s] using hdisj⟩
    · rw [Set.disjoint_left] at hdisj; push Not at hdisj
      obtain ⟨C, hCω, hCB⟩ := hdisj; let k := (C.scale - B.scale).toNat
      refine Set.mem_iUnion.2 ⟨k + 1, Set.disjoint_left.2 fun C' hC'ω hC'A ↦ ?_⟩
      have hCC' : C < C' :=
        lt_of_le_of_lt (HierCube.iterParent_eq_of_le (mem_blocksAbove.1 hCB)).symm.le
          (lt_of_lt_of_le (by rw [HierCube.iterParent_add, HierCube.iterParent_one]
                              exact HierCube.lt_parent _) (mem_blocksAbove.1 hC'A))
      exact C.toSet_nonempty.ne_empty
        ((isNonOverlap_iff.1 hω C hCω C' hC'ω hCC'.ne).eq_bot_of_le (le_iff_toSet_subset.1 hCC'.le))
  have ht := tendsto_measure_iUnion_atTop (μ := P) hmono; dsimp only [s] at ht; rwa [hunion] at ht

/-- Explicit product formula for `P {ω | Disjoint ω (blocksAbove B)}` under a top-down solution. -/
theorem IsTopDownMeasure.measure_disjoint_blocksAbove (hP : IsTopDownMeasure rho P)
    (B : HierCube d) :
    P {ω | Disjoint ω (blocksAbove B)} =
      ∏' B' : blocksAbove B, (toNNReal (σ (rho B'.1)) : ℝ≥0∞) := by
  let g : ℕ → ℝ≥0 := fun k ↦ toNNReal (σ (rho (B.iterParent k)))
  have hg1 : ∀ k, g k ≤ 1 := fun k ↦ NNReal.coe_le_coe.1 (σ (rho (B.iterParent k))).2.2
  have hcoe_prod : ∀ n : ℕ, ((∏ k ∈ Finset.range n, g k : ℝ≥0) : ℝ≥0∞) =
      ∏ k ∈ Finset.range n, (g k : ℝ≥0∞) := fun n ↦ by
    induction n with | zero => simp | succ n ih => simp [Finset.prod_range_succ, ih]
  have ht_enn : Filter.Tendsto (fun n : ℕ ↦ ∏ k ∈ Finset.range n, (g k : ℝ≥0∞))
      Filter.atTop (𝓝 ((∏' k : ℕ, g k : ℝ≥0) : ℝ≥0∞)) := by
    simpa [Function.comp_def, hcoe_prod] using (ENNReal.continuous_coe.tendsto _).comp
      (nnreal_multipliable_of_le_one hg1).hasProd.tendsto_prod_nat
  have heq := tendsto_nhds_unique tendsto_const_nhds ((ENNReal.Tendsto.mul ht_enn (Or.inr (by simp))
    (tendsto_measure_disjoint_blocksAbove_iterParent hP B) (Or.inl (by simp))).congr fun n ↦
      (measure_disjoint_blocksAbove_iterParent hP B n).symm)
  rw [mul_one, ennreal_coe_tprod_of_le_one hg1] at heq; rw [heq]
  simpa only [g, Function.comp_def, blocksAboveEquivNat_symm_apply] using
    (blocksAboveEquivNat B).symm.tprod_eq
      (fun B' : blocksAbove B ↦ (toNNReal (σ (rho B'.1)) : ℝ≥0∞))

/-- For any solution to the top-down equations, `rho` is summable along `blocksAbove B`. -/
theorem IsTopDownMeasure.summable_blocksAbove (hP : IsTopDownMeasure rho P) (B : HierCube d) :
    Summable (fun B' : blocksAbove B ↦ (rho B'.1 : ℝ)) := by
  have hev : ∀ᶠ n in Filter.atTop,
      ((1 / 2 : ℝ≥0) : ℝ≥0∞) ≤ P {ω | Disjoint ω (blocksAbove (B.iterParent n))} :=
    (tendsto_measure_disjoint_blocksAbove_iterParent hP B).eventually (Ici_mem_nhds (by norm_num))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hev
  let B₀ := B.iterParent N; let a : ℕ → ℝ := fun k ↦ (rho (B₀.iterParent k) : ℝ)
  have hsum_range : ∀ m : ℕ, ∑ k ∈ Finset.range m, a k ≤ 1 := fun m ↦ by
    have hprob : P {ω | Disjoint ω (blocksAbove (B₀.iterParent m))} ≤ 1 := by
      have := hP.isProbabilityMeasure; exact prob_le_one
    have hm_enn : ((1 / 2 : ℝ≥0) : ℝ≥0∞) ≤
        ∏ k ∈ Finset.range m, (toNNReal (σ (rho (B₀.iterParent k))) : ℝ≥0∞) :=
      (hN N le_rfl).trans <| (measure_disjoint_blocksAbove_iterParent hP B₀ m).le.trans <|
        mul_le_of_le_one_right zero_le hprob
    have hm_real : (1 / 2 : ℝ) ≤ ∏ k ∈ Finset.range m, (1 - a k) := by
      have hto := ENNReal.toReal_mono (ENNReal.prod_ne_top fun _ _ ↦ ENNReal.coe_ne_top) hm_enn
      rw [ENNReal.toReal_prod] at hto; simpa [a, unitInterval.coe_symm_eq] using hto
    have hsum0 : 0 ≤ 1 + ∑ k ∈ Finset.range m, a k := by
      linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.range m) ↦
        unitInterval.nonneg (rho (B₀.iterParent k))]
    have hhalf : (1 + ∑ k ∈ Finset.range m, a k) * (1 / 2 : ℝ) ≤ 1 :=
      (mul_le_mul_of_nonneg_left hm_real hsum0).trans (prod_one_sub_bound (Finset.range m) (a := a)
        (fun k _ ↦ unitInterval.nonneg _) (fun k _ ↦ unitInterval.le_one _))
    linarith
  have ha_summable : Summable a :=
    summable_of_sum_range_le (fun k ↦ unitInterval.nonneg _) hsum_range
  have hshift : Summable (fun k : ℕ ↦ (rho (B.iterParent k) : ℝ)) := by
    rw [← summable_nat_add_iff N]
    simpa [a, B₀, ← HierCube.iterParent_add, add_comm N] using ha_summable
  exact (blocksAboveEquivNat B).symm.summable_iff.1
    (by simpa only [Function.comp_def, blocksAboveEquivNat_symm_apply] using hshift)

private lemma blocksAboveSet_sdiff_finite (ℬ : Finset (HierCube d)) (B₀ : HierCube d) :
    (blocksAboveSet (ℬ : Set (HierCube d)) \ blocksAbove B₀).Finite := by
  rw [show blocksAboveSet (ℬ : Set (HierCube d)) \ blocksAbove B₀ =
      ⋃ B ∈ ℬ, (blocksAbove B \ blocksAbove B₀) by
    ext C; simp only [mem_sdiff, mem_blocksAboveSet, Finset.mem_coe, mem_iUnion, exists_prop]
    exact ⟨fun ⟨⟨B, hB, hBC⟩, hnot⟩ ↦ ⟨B, hB, mem_blocksAbove.2 hBC, hnot⟩,
      fun ⟨B, hB, hBC, hnot⟩ ↦ ⟨⟨B, hB, mem_blocksAbove.1 hBC⟩, hnot⟩⟩]
  exact ℬ.finite_toSet.biUnion fun B _ ↦ blocksAbove_symmDiff_finite B B₀

/-- Explicit product formula for `P {ω | Disjoint ω (blocksAboveSet ↑ℬ)}` for any finite `ℬ`. -/
theorem IsTopDownMeasure.measure_disjoint_blocksAboveSet (hP : IsTopDownMeasure rho P)
    (ℬ : Finset (HierCube d)) :
    P {ω | Disjoint ω (blocksAboveSet (ℬ : Set (HierCube d)))} =
      ∏' B' : blocksAboveSet (ℬ : Set (HierCube d)), (toNNReal (σ (rho B'.1)) : ℝ≥0∞) := by
  classical
  have := hP.isProbabilityMeasure
  rcases ℬ.eq_empty_or_nonempty with rfl | ⟨B₀, hB₀⟩
  · simp [blocksAboveSet_def]
  · have haux : ∀ (n : ℕ) (s : Finset (HierCube d)) (T : Set (HierCube d)),
        s.card = n → (∀ ⦃C C' : HierCube d⦄, C ∈ T → C ≤ C' → C' ∈ T) →
        blocksAbove B₀ ⊆ T → T \ blocksAbove B₀ = (s : Set (HierCube d)) →
        P {ω | Disjoint ω T} =
          (∏ M ∈ s, (toNNReal (σ (rho M)) : ℝ≥0∞)) * P {ω | Disjoint ω (blocksAbove B₀)} := by
      intro n; induction n with
      | zero =>
        intro s T hcard _ hsub hsdiff; rw [Finset.card_eq_zero] at hcard; subst hcard
        rw [show T = blocksAbove B₀ from Subset.antisymm (fun C hCT ↦ by
          by_contra hCnot; have hmem : C ∈ T \ blocksAbove B₀ := ⟨hCT, hCnot⟩
          rw [hsdiff, Finset.coe_empty] at hmem; exact hmem) hsub, Finset.prod_empty, one_mul]
      | succ n ih =>
        intro s T hcard hup hsub hsdiff
        obtain ⟨M, hMs, hMmin⟩ :=
          Finset.exists_min_image s HierCube.scale (Finset.card_pos.1 (by omega))
        have hMdiff : M ∈ T \ blocksAbove B₀ := by rw [hsdiff]; exact Finset.mem_coe.2 hMs
        have hmin : T ∩ blocksBelow M = {M} := by
          ext C; simp only [mem_inter_iff, mem_blocksBelow, mem_singleton_iff]
          refine ⟨fun ⟨hCT, hCM⟩ ↦ ?_, by rintro rfl; exact ⟨hMdiff.1, le_rfl⟩⟩
          have hCs : C ∈ s := by
            have hmem : C ∈ T \ blocksAbove B₀ :=
              ⟨hCT, fun hCB₀ ↦ hMdiff.2 (mem_blocksAbove.2 ((mem_blocksAbove.1 hCB₀).trans hCM))⟩
            rw [hsdiff] at hmem; exact Finset.mem_coe.1 hmem
          exact eq_of_le_of_scale_eq hCM (le_antisymm (scale_le_of_le hCM) (hMmin C hCs))
        have hup' : ∀ ⦃C C' : HierCube d⦄, C ∈ T \ {M} → C ≤ C' → C' ∈ T \ {M} := fun C C' h hCC' ↦
          ⟨hup h.1 hCC', fun heq ↦ h.2 (by
            have hmem : C ∈ T ∩ blocksBelow M := ⟨h.1, mem_blocksBelow.2 (heq ▸ hCC')⟩
            rw [hmin, Set.mem_singleton_iff] at hmem; exact hmem)⟩
        rw [measure_disjoint_peel_min hP hup hMdiff.1 hmin,
          ih (s.erase M) (T \ {M}) (by rw [Finset.card_erase_of_mem hMs, hcard]; omega)
            hup' (fun C hC ↦ ⟨hsub hC, fun hCM ↦ hMdiff.2 (hCM ▸ hC)⟩)
            (by rw [show (T \ {M}) \ blocksAbove B₀ = (T \ blocksAbove B₀) \ {M} by
                  ext x; simp; tauto, hsdiff, Finset.coe_erase]), ← mul_assoc]
        congr 1; exact Finset.mul_prod_erase s (fun M ↦ (toNNReal (σ (rho M)) : ℝ≥0∞)) hMs
    let T := blocksAboveSet (ℬ : Set (HierCube d))
    let s := (blocksAboveSet_sdiff_finite ℬ B₀).toFinset
    have hsub : blocksAbove B₀ ⊆ T := fun C hC ↦
      mem_blocksAboveSet.2 ⟨B₀, hB₀, mem_blocksAbove.1 hC⟩
    have hsdiff : T \ blocksAbove B₀ = (s : Set (HierCube d)) := by ext C; simp [s, T]
    have hup : ∀ ⦃C C' : HierCube d⦄, C ∈ T → C ≤ C' → C' ∈ T := fun C C' hCT hCC' ↦ by
      obtain ⟨B, hB, hBC⟩ := mem_blocksAboveSet.1 hCT
      exact mem_blocksAboveSet.2 ⟨B, hB, hBC.trans hCC'⟩
    have hunion := ennreal_tprod_union_of_disjoint
      (φ := fun B ↦ (toNNReal (σ (rho B)) : ℝ≥0∞))
      (fun B ↦ unitInterval_toNNReal_ennreal_le_one _)
      (by rw [← hsdiff]; exact disjoint_sdiff_self_left : Disjoint (s : Set _) (blocksAbove B₀))
    rw [haux s.card s T rfl hup hsub hsdiff, hP.measure_disjoint_blocksAbove B₀,
      show (∏ M ∈ s, (toNNReal (σ (rho M)) : ℝ≥0∞)) =
        ∏' B' : (s : Set (HierCube d)), (toNNReal (σ (rho B'.1)) : ℝ≥0∞) by
          simpa using (Finset.tprod_subtype' s (fun B ↦ (toNNReal (σ (rho B)) : ℝ≥0∞))).symm,
      ← hunion]
    exact tprod_congr_set_coe (fun B ↦ (toNNReal (σ (rho B)) : ℝ≥0∞))
      (by rw [← hsdiff, Set.sdiff_union_of_subset hsub])

/-- For any solution to the top-down equations and any finite set `ℬ`, `rho` is summable on
`blocksAboveSet ↑ℬ`. -/
theorem IsTopDownMeasure.summable_blocksAboveSet (hP : IsTopDownMeasure rho P)
    (ℬ : Finset (HierCube d)) :
    Summable (fun B' : blocksAboveSet (ℬ : Set (HierCube d)) ↦ (rho B'.1 : ℝ)) := by
  classical
  rcases ℬ.eq_empty_or_nonempty with rfl | ⟨B₀, hB₀⟩
  · have : IsEmpty (blocksAboveSet ((∅ : Finset (HierCube d)) : Set (HierCube d))) :=
      ⟨fun ⟨_, h⟩ ↦ by simp at h⟩
    exact summable_empty
  · have hsub : blocksAboveSet (ℬ : Set (HierCube d)) =
        (blocksAboveSet (ℬ : Set (HierCube d)) \ blocksAbove B₀) ∪ blocksAbove B₀ :=
      (Set.sdiff_union_of_subset fun C hC ↦
        mem_blocksAboveSet.2 ⟨B₀, hB₀, mem_blocksAbove.1 hC⟩).symm
    change Summable ((fun B : HierCube d ↦ (rho B : ℝ)) ∘ Subtype.val)
    rw [summable_subtype_iff_indicator, hsub,
      Set.indicator_union_of_disjoint disjoint_sdiff_self_left]
    exact (summable_subtype_iff_indicator.1 ((blocksAboveSet_sdiff_finite ℬ B₀).summable
      (fun B : HierCube d ↦ (rho B : ℝ)))).add
      (summable_subtype_iff_indicator.1 (hP.summable_blocksAbove B₀))

end TopDown

end Papers.arxiv_2406_06249
