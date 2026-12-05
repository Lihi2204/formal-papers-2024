module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lenka Kopfová, Josef Tkadlec, "Colonization
   times in Moran process on graphs", arXiv:2410.09476 (v1), https://arxiv.org/abs/2410.09476.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.CoveringHittingTimes.MeanHitting
public import Papers.arxiv_2410_09476.Defs
public import TauCeti.Probability.Kernel.PMF

/-!
# Moran Transition Kernels, Colonization Times, and Real Time

This module constructs the discrete-time Markov transition kernels `continuousKernel` and
`classicMoranKernel` on `Set V` for the continuous (modified) and classic Moran processes at
`r → ∞`, proves their one-step Lebesgue integration formulas in terms of the stage expansion
probabilities from `Defs.lean`, and defines the expected colonization times `T(G, v)`, `T(G)`,
`T_L(G, v)`, `T_L(G)` and expected real duration `R(G, v)` under `markovChainLaw`.

## Main declarations

* `Papers.arxiv_2410_09476.continuousKernel`, `classicMoranKernel`: Markov transition kernels on
  `Set V` for the continuous (modified) and classic Moran processes at `r → ∞`.
* `Papers.arxiv_2410_09476.lintegral_continuousKernel`, `lintegral_classicMoranKernel`:
  explicit one-step expectation formulas over `{M}` and `{insert w M | w ∉ M}`.
* `Papers.arxiv_2410_09476.colonizationTime`, `maxColonizationTime`,
  `classicColonizationTime`, `maxClassicColonizationTime`, `realTime`: expected colonization and
  real-time durations.

## Source correspondence

* Classic Moran process at `r → ∞` — `arxiv.tex`, lines 554–561.
* Continuous (modified) Moran process at `r → ∞` — `arxiv.tex`, lines 244–250 and 565–574.
* Colonization times `T(G, v)`, `T(G)`, `T_L(G, v)`, `T_L(G)` — `arxiv.tex`, lines 252–256 and
  590–591.
* Real time `R(G, v)` — `arxiv.tex`, lines 623–626.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_09476

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal

section Helpers

variable {V : Type*}

private lemma insert_injOn_compl (M : Set V) :
    Set.InjOn (fun w : V ↦ insert w M) {w : V | w ∉ M} := by
  intro w₁ hw₁ w₂ hw₂ heq
  dsimp only at heq
  have h1 : w₁ ∈ insert w₂ M := heq ▸ Set.mem_insert w₁ M
  rcases Set.mem_insert_iff.mp h1 with rfl | h1M
  · rfl
  · exact False.elim (hw₁ h1M)

end Helpers

section MoranKernels

variable {V : Type*} [Fintype V]

/-- Reproduction outcome distribution when mutant `u` is selected to reproduce in state `(D, M)`:
picks a uniformly random out-neighbor `w` of `u` and transitions to `insert w M`, or stays at `M`
if `u` has out-degree zero. -/
noncomputable def reproducePMF (D : Digraph V) (M : Set V) (u : V) : PMF (Set V) :=
  if h : 0 < D.outDegree u then
    (PMF.ofFintype
      (fun w : V ↦ {x : V | D.Adj u x}.indicator (fun _ ↦ (D.outDegree u : ℝ≥0∞)⁻¹) w)
      (by
        classical
        have hcard : (Finset.univ.filter (D.Adj u)).card = D.outDegree u :=
          (Digraph.outDegree_eq_card_filter D u).symm
        have hne : (D.outDegree u : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr h.ne'
        calc ∑ w : V, {x : V | D.Adj u x}.indicator (fun _ ↦ (D.outDegree u : ℝ≥0∞)⁻¹) w
            = ∑ w ∈ Finset.univ.filter (D.Adj u), (D.outDegree u : ℝ≥0∞)⁻¹ := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun w _ ↦ ?_
              by_cases hw : D.Adj u w <;> simp [hw]
          _ = ((Finset.univ.filter (D.Adj u)).card : ℝ≥0∞) * (D.outDegree u : ℝ≥0∞)⁻¹ := by simp
          _ = (D.outDegree u : ℝ≥0∞) * (D.outDegree u : ℝ≥0∞)⁻¹ := by rw [hcard]
          _ = 1 := ENNReal.mul_inv_cancel hne (ENNReal.natCast_ne_top _))).map (fun w ↦ insert w M)
  else
    PMF.pure M

/-- One-step PMF of the continuous process -- modified Moran process at `r → ∞`
(Definition 3, `arxiv.tex:L565-574`): pick `u : V` uniformly at random; if `u ∈ M`, reproduce along
a uniform out-edge of `u`, else stay at `M`. -/
noncomputable def continuousStepPMF (D : Digraph V) (M : Set V) : PMF (Set V) :=
  if hV : 0 < Fintype.card V then
    (PMF.ofFintype (fun _ : V ↦ (Fintype.card V : ℝ≥0∞)⁻¹)
      (by
        have hne : (Fintype.card V : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hV.ne'
        simp [ENNReal.mul_inv_cancel hne (ENNReal.natCast_ne_top _)])).bind
      (fun u ↦ @ite _ (u ∈ M) (Classical.propDecidable _) (reproducePMF D M u) (PMF.pure M))
  else
    PMF.pure M

/-- One-step Markov transition kernel of the continuous process -- modified Moran process at
`r → ∞` (Definition 3, `arxiv.tex:L565-574`). -/
noncomputable def continuousKernel (D : Digraph V) : Kernel (Set V) (Set V) :=
  Kernel.ofPMF (continuousStepPMF D)

lemma continuousKernel_def (D : Digraph V) :
    continuousKernel D = Kernel.ofPMF (continuousStepPMF D) := by
  unfold continuousKernel; rfl

/-- Markov kernel instance for the continuous Moran transition kernel. -/
instance instIsMarkovKernelContinuousKernel (D : Digraph V) :
    IsMarkovKernel (continuousKernel D) := by
  rw [continuousKernel_def]
  infer_instance

/-- One-step PMF of the classic Moran process at `r → ∞` (Definition 2, `arxiv.tex:L554-561`): pick
a mutant `u ∈ M` uniformly at random and reproduce along a uniform out-edge of `u` (staying at `M`
if `M = ∅`). -/
noncomputable def classicMoranStepPMF (D : Digraph V) (M : Set V) : PMF (Set V) :=
  if hM : 0 < M.ncard then
    (PMF.ofFintype (fun u : V ↦ M.indicator (fun _ ↦ (M.ncard : ℝ≥0∞)⁻¹) u)
      (by
        classical
        have hcard : (Finset.univ.filter (· ∈ M)).card = M.ncard := by
          rw [← Set.ncard_coe_finset]
          congr 1
          ext u
          simp
        have hne : (M.ncard : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
        calc ∑ u : V, M.indicator (fun _ ↦ (M.ncard : ℝ≥0∞)⁻¹) u
            = ∑ u ∈ Finset.univ.filter (· ∈ M), (M.ncard : ℝ≥0∞)⁻¹ := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun u _ ↦ ?_
              by_cases hu : u ∈ M <;> simp [hu]
          _ = ((Finset.univ.filter (· ∈ M)).card : ℝ≥0∞) * (M.ncard : ℝ≥0∞)⁻¹ := by simp
          _ = (M.ncard : ℝ≥0∞) * (M.ncard : ℝ≥0∞)⁻¹ := by rw [hcard]
          _ = 1 := ENNReal.mul_inv_cancel hne (ENNReal.natCast_ne_top _))).bind
      (fun u ↦ reproducePMF D M u)
  else
    PMF.pure M

/-- One-step Markov transition kernel of the classic Moran process at `r → ∞`
(Definition 2, `arxiv.tex:L554-561`). -/
noncomputable def classicMoranKernel (D : Digraph V) : Kernel (Set V) (Set V) :=
  Kernel.ofPMF (classicMoranStepPMF D)

lemma classicMoranKernel_def (D : Digraph V) :
    classicMoranKernel D = Kernel.ofPMF (classicMoranStepPMF D) := by
  unfold classicMoranKernel; rfl

/-- Markov kernel instance for the classic Moran transition kernel. -/
instance instIsMarkovKernelClassicMoranKernel (D : Digraph V) :
    IsMarkovKernel (classicMoranKernel D) := by
  rw [classicMoranKernel_def]
  infer_instance

/-- Exact single-mutant reproduction probability of transitioning from `M` to `insert w M`
for `w ∉ M`. -/
theorem reproducePMF_apply_insert_of_notMem {D : Digraph V} {M : Set V} {u w : V}
    (hw : w ∉ M) :
    reproducePMF D M u (insert w M) =
      {x : V | D.Adj u x}.indicator (fun _ ↦ (D.outDegree u : ℝ≥0∞)⁻¹) w := by
  classical
  unfold reproducePMF
  split_ifs with hd
  · rw [PMF.map_apply, tsum_fintype]
    have hinj : ∀ x : V, insert w M = insert x M ↔ x = w := by
      intro x
      constructor
      · intro heq
        have hx : x ∈ insert w M := heq ▸ Set.mem_insert x M
        rcases Set.mem_insert_iff.mp hx with rfl | hxM
        · rfl
        · exfalso
          have hw' : w ∈ insert x M := heq ▸ Set.mem_insert w M
          rcases Set.mem_insert_iff.mp hw' with rfl | hwM
          · exact hw hxM
          · exact hw hwM
      · rintro rfl; rfl
    simp_rw [hinj, PMF.ofFintype_apply]
    simp
  · rw [PMF.pure_apply]
    have hnad : ¬ D.Adj u w := fun hadj ↦ hd (Digraph.outDegree_pos_iff.mpr ⟨w, hadj⟩)
    have hne : insert w M ≠ M := fun heq ↦ hw (heq ▸ Set.mem_insert w M)
    simp [hnad, hne]

/-- Single-mutant reproduction assigns zero probability to any target `Y` outside
`{M} ∪ {insert w M | w ∉ M}`. -/
theorem reproducePMF_apply_eq_zero_of_other {D : Digraph V} {M Y : Set V} {u : V}
    (hYM : Y ≠ M) (hnot : ∀ w ∉ M, Y ≠ insert w M) :
    reproducePMF D M u Y = 0 := by
  classical
  unfold reproducePMF
  split_ifs with hd
  · rw [PMF.map_apply, tsum_fintype]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hx : x ∈ M
    · have hins : insert x M = M := Set.insert_eq_of_mem hx
      simp [hins, hYM]
    · simp [hnot x hx]
  · rw [PMF.pure_apply]
    simp [hYM]

/-- Exact continuous Moran one-step probability of transitioning from `M` to `insert w M` for
`w ∉ M`. -/
theorem continuousKernel_apply_insert_of_notMem (D : Digraph V) (M : Set V) {w : V}
    (hw : w ∉ M) :
    continuousKernel D M {insert w M} = ENNReal.ofReal (continuousExpandProb D M w) := by
  classical
  rw [continuousKernel_def, Kernel.ofPMF_apply_singleton]
  unfold continuousStepPMF
  split_ifs with hV
  · rw [PMF.bind_apply, tsum_fintype]
    have hne : insert w M ≠ M := fun heq ↦ hw (heq ▸ Set.mem_insert w M)
    simp only [PMF.ofFintype_apply]
    have hlhs : ∑ u : V, (Fintype.card V : ℝ≥0∞)⁻¹ *
          (@ite _ (u ∈ M) (Classical.propDecidable _) (reproducePMF D M u) (PMF.pure M))
            (insert w M) =
        (Fintype.card V : ℝ≥0∞)⁻¹ *
          ∑ u : V, {u : V | u ∈ M ∧ D.Adj u w}.indicator
            (fun u ↦ (D.outDegree u : ℝ≥0∞)⁻¹) u := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      by_cases hu : u ∈ M
      · have hite : (@ite _ (u ∈ M) (Classical.propDecidable _)
            (reproducePMF D M u) (PMF.pure M)) = reproducePMF D M u := by simp [hu]
        rw [hite, reproducePMF_apply_insert_of_notMem hw]
        by_cases hadj : D.Adj u w <;> simp [hu, hadj]
      · have hite : (@ite _ (u ∈ M) (Classical.propDecidable _)
            (reproducePMF D M u) (PMF.pure M)) = PMF.pure M := by simp [hu]
        rw [hite, PMF.pure_apply]
        simp [hu, hne]
    rw [hlhs, continuousExpandProb_of_notMem hw,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by exact_mod_cast hV),
      ENNReal.ofReal_natCast, inMutantWeight_def,
      ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) _)]
    congr 1
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases h : u ∈ M ∧ D.Adj u w
    · have hd : 0 < D.outDegree u := Digraph.outDegree_pos_iff.mpr ⟨w, h.2⟩
      rw [Set.indicator_of_mem h, Set.indicator_of_mem h,
        ENNReal.ofReal_inv_of_pos (by exact_mod_cast hd), ENNReal.ofReal_natCast]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, ENNReal.ofReal_zero]
  · have h0 : Fintype.card V = 0 := Nat.eq_zero_of_not_pos hV
    have : IsEmpty V := Fintype.card_eq_zero_iff.mp h0
    exact False.elim (IsEmpty.false w)

/-- Exact classic Moran one-step probability of transitioning from `M` to `insert w M` for
`w ∉ M`. -/
theorem classicMoranKernel_apply_insert_of_notMem (D : Digraph V) (M : Set V) {w : V}
    (hw : w ∉ M) :
    classicMoranKernel D M {insert w M} = ENNReal.ofReal (classicExpandProb D M w) := by
  classical
  rw [classicMoranKernel_def, Kernel.ofPMF_apply_singleton]
  unfold classicMoranStepPMF
  split_ifs with hM
  · rw [PMF.bind_apply, tsum_fintype]
    simp only [PMF.ofFintype_apply, reproducePMF_apply_insert_of_notMem hw]
    have hlhs : ∑ u : V, M.indicator (fun _ ↦ (M.ncard : ℝ≥0∞)⁻¹) u *
          {x : V | D.Adj u x}.indicator (fun _ ↦ (D.outDegree u : ℝ≥0∞)⁻¹) w =
        (M.ncard : ℝ≥0∞)⁻¹ *
          ∑ u : V, {u : V | u ∈ M ∧ D.Adj u w}.indicator
            (fun u ↦ (D.outDegree u : ℝ≥0∞)⁻¹) u := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      by_cases hu : u ∈ M <;> by_cases hadj : D.Adj u w <;> simp [hu, hadj]
    rw [hlhs, classicExpandProb_of_notMem hw,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by exact_mod_cast hM),
      ENNReal.ofReal_natCast, inMutantWeight_def,
      ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) _)]
    congr 1
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases h : u ∈ M ∧ D.Adj u w
    · have hd : 0 < D.outDegree u := Digraph.outDegree_pos_iff.mpr ⟨w, h.2⟩
      rw [Set.indicator_of_mem h, Set.indicator_of_mem h,
        ENNReal.ofReal_inv_of_pos (by exact_mod_cast hd), ENNReal.ofReal_natCast]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, ENNReal.ofReal_zero]
  · have h0 : M.ncard = 0 := Nat.eq_zero_of_not_pos hM
    have hempty : M = ∅ := (Set.ncard_eq_zero (s := M) (Set.toFinite M)).mp h0
    subst hempty
    rw [PMF.pure_apply]
    simp [classicExpandProb_def, inMutantWeight_def]

private lemma continuousKernel_apply_other_eq_zero {D : Digraph V} {M Y : Set V}
    (hYM : Y ≠ M) (hnot : ∀ w ∉ M, Y ≠ insert w M) :
    continuousKernel D M {Y} = 0 := by
  classical
  rw [continuousKernel_def, Kernel.ofPMF_apply_singleton]
  unfold continuousStepPMF
  split_ifs with hV
  · rw [PMF.bind_apply, tsum_fintype]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    by_cases hu : u ∈ M
    · have hite : (@ite _ (u ∈ M) (Classical.propDecidable _)
          (reproducePMF D M u) (PMF.pure M)) = reproducePMF D M u := by simp [hu]
      rw [hite, reproducePMF_apply_eq_zero_of_other hYM hnot, mul_zero]
    · have hite : (@ite _ (u ∈ M) (Classical.propDecidable _)
          (reproducePMF D M u) (PMF.pure M)) = PMF.pure M := by simp [hu]
      rw [hite, PMF.pure_apply]
      simp [hYM]
  · rw [PMF.pure_apply]
    simp [hYM]

private lemma classicMoranKernel_apply_other_eq_zero {D : Digraph V} {M Y : Set V}
    (hYM : Y ≠ M) (hnot : ∀ w ∉ M, Y ≠ insert w M) :
    classicMoranKernel D M {Y} = 0 := by
  classical
  rw [classicMoranKernel_def, Kernel.ofPMF_apply_singleton]
  unfold classicMoranStepPMF
  split_ifs with hM
  · rw [PMF.bind_apply, tsum_fintype]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    rw [reproducePMF_apply_eq_zero_of_other hYM hnot, mul_zero]
  · rw [PMF.pure_apply]
    simp [hYM]

private lemma sum_set_eq_self_add_sum_compl (M : Set V) (g : Set V → ℝ≥0∞)
    (hother : ∀ Y : Set V, Y ≠ M → (∀ w ∉ M, Y ≠ insert w M) → g Y = 0) :
    (by classical exact ∑ Y : Set V, g Y) =
      g M + (by classical exact ∑ w ∈ Finset.univ.filter (· ∉ M), g (insert w M)) := by
  classical
  let ins : Finset (Set V) := (Finset.univ.filter (· ∉ M)).image (fun w ↦ insert w M)
  have hdisj : M ∉ ins := by
    simp only [ins, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
      not_and]
    intro w hw heq
    exact hw (heq ▸ Set.mem_insert w M)
  have hsplit : ∑ Y : Set V, g Y = g M + ∑ Y ∈ ins, g Y := by
    rw [← Finset.sum_insert (f := g) hdisj]
    refine (Finset.sum_subset (Finset.subset_univ _) fun Y _ hY ↦ ?_).symm
    simp only [Finset.mem_insert, ins, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and, not_or, not_exists, not_and] at hY
    exact hother Y hY.1 (fun w hw heq ↦ hY.2 w hw heq.symm)
  rw [hsplit, Finset.sum_image (fun w₁ hw₁ w₂ hw₂ heq ↦
    insert_injOn_compl M (by simpa using hw₁) (by simpa using hw₂) heq)]

/-- Probability that one continuous Moran step leaves state `M` unchanged. -/
theorem continuousKernel_apply_self (D : Digraph V) (M : Set V) :
    continuousKernel D M {M} = ENNReal.ofReal (1 - continuousGainProb D M) := by
  classical
  have hprob : ∑ Y : Set V, continuousKernel D M {Y} = 1 := by
    simpa [continuousKernel_def, Kernel.ofPMF_apply_singleton, tsum_fintype] using
      (continuousStepPMF D M).tsum_coe
  have hsplit := sum_set_eq_self_add_sum_compl M (fun Y ↦ continuousKernel D M {Y})
    (fun _ hYM hnot ↦ continuousKernel_apply_other_eq_zero hYM hnot)
  have hins_sum : ∑ w ∈ Finset.univ.filter (· ∉ M), continuousKernel D M {insert w M} =
      ENNReal.ofReal (continuousGainProb D M) := by
    calc ∑ w ∈ Finset.univ.filter (· ∉ M), continuousKernel D M {insert w M}
        = ∑ w ∈ Finset.univ.filter (· ∉ M), ENNReal.ofReal (continuousExpandProb D M w) := by
          refine Finset.sum_congr rfl fun w hw ↦ ?_
          exact continuousKernel_apply_insert_of_notMem D M (Finset.mem_filter.mp hw).2
      _ = ∑ w : V, ENNReal.ofReal (continuousExpandProb D M w) := by
          refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hw
          simp [continuousExpandProb_of_mem hw]
      _ = ENNReal.ofReal (continuousGainProb D M) := by
          rw [continuousGainProb_def,
            ENNReal.ofReal_sum_of_nonneg (fun w _ ↦ continuousExpandProb_nonneg D M w)]
  have hprob' : continuousKernel D M {M} + ENNReal.ofReal (continuousGainProb D M) = 1 := by
    simpa [hins_sum] using hsplit.symm.trans hprob
  have hle : continuousGainProb D M ≤ 1 := continuousGainProb_le_one D M
  have hnn : 0 ≤ continuousGainProb D M := by
    rw [continuousGainProb_def]
    exact Finset.sum_nonneg fun w _ ↦ continuousExpandProb_nonneg D M w
  have h1 : ENNReal.ofReal (1 - continuousGainProb D M) +
      ENNReal.ofReal (continuousGainProb D M) = 1 := by
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hle) hnn, sub_add_cancel, ENNReal.ofReal_one]
  exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).mp (hprob'.trans h1.symm)

/-- Probability that one classic Moran step leaves state `M` unchanged. -/
theorem classicMoranKernel_apply_self (D : Digraph V) (M : Set V) :
    classicMoranKernel D M {M} = ENNReal.ofReal (1 - classicGainProb D M) := by
  classical
  have hprob : ∑ Y : Set V, classicMoranKernel D M {Y} = 1 := by
    simpa [classicMoranKernel_def, Kernel.ofPMF_apply_singleton, tsum_fintype] using
      (classicMoranStepPMF D M).tsum_coe
  have hsplit := sum_set_eq_self_add_sum_compl M (fun Y ↦ classicMoranKernel D M {Y})
    (fun _ hYM hnot ↦ classicMoranKernel_apply_other_eq_zero hYM hnot)
  have hins_sum : ∑ w ∈ Finset.univ.filter (· ∉ M), classicMoranKernel D M {insert w M} =
      ENNReal.ofReal (classicGainProb D M) := by
    calc ∑ w ∈ Finset.univ.filter (· ∉ M), classicMoranKernel D M {insert w M}
        = ∑ w ∈ Finset.univ.filter (· ∉ M), ENNReal.ofReal (classicExpandProb D M w) := by
          refine Finset.sum_congr rfl fun w hw ↦ ?_
          exact classicMoranKernel_apply_insert_of_notMem D M (Finset.mem_filter.mp hw).2
      _ = ∑ w : V, ENNReal.ofReal (classicExpandProb D M w) := by
          refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hw
          simp [classicExpandProb_of_mem hw]
      _ = ENNReal.ofReal (classicGainProb D M) := by
          rw [classicGainProb_def,
            ENNReal.ofReal_sum_of_nonneg (fun w _ ↦ classicExpandProb_nonneg D M w)]
  have hprob' : classicMoranKernel D M {M} + ENNReal.ofReal (classicGainProb D M) = 1 := by
    simpa [hins_sum] using hsplit.symm.trans hprob
  have hle : classicGainProb D M ≤ 1 := classicGainProb_le_one D M
  have hnn : 0 ≤ classicGainProb D M := by
    rw [classicGainProb_def]
    exact Finset.sum_nonneg fun w _ ↦ classicExpandProb_nonneg D M w
  have h1 : ENNReal.ofReal (1 - classicGainProb D M) +
      ENNReal.ofReal (classicGainProb D M) = 1 := by
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hle) hnn, sub_add_cancel, ENNReal.ofReal_one]
  exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).mp (hprob'.trans h1.symm)

/-- One-step Lebesgue integral formula for the continuous Moran transition kernel. -/
theorem lintegral_continuousKernel (D : Digraph V) (M : Set V) (f : Set V → ℝ≥0∞) :
    ∫⁻ Y, f Y ∂(continuousKernel D M) =
      ENNReal.ofReal (1 - continuousGainProb D M) * f M +
        ∑ w : V, ENNReal.ofReal (continuousExpandProb D M w) * f (insert w M) := by
  classical
  rw [lintegral_fintype]
  have hsplit : ∑ Y : Set V, f Y * continuousKernel D M {Y} =
      f M * continuousKernel D M {M} +
        ∑ w ∈ Finset.univ.filter (· ∉ M), f (insert w M) * continuousKernel D M {insert w M} := by
    simpa using sum_set_eq_self_add_sum_compl M (fun Y ↦ f Y * continuousKernel D M {Y})
      (fun Y hYM hnot ↦ by rw [continuousKernel_apply_other_eq_zero hYM hnot, mul_zero])
  rw [hsplit, continuousKernel_apply_self, mul_comm (f M)]
  congr 1
  calc ∑ w ∈ Finset.univ.filter (· ∉ M), f (insert w M) * continuousKernel D M {insert w M}
      = ∑ w ∈ Finset.univ.filter (· ∉ M),
          ENNReal.ofReal (continuousExpandProb D M w) * f (insert w M) := by
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        rw [continuousKernel_apply_insert_of_notMem D M (Finset.mem_filter.mp hw).2, mul_comm]
    _ = ∑ w : V, ENNReal.ofReal (continuousExpandProb D M w) * f (insert w M) := by
        refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hw
        simp [continuousExpandProb_of_mem hw]

/-- One-step Lebesgue integral formula for the classic Moran transition kernel. -/
theorem lintegral_classicMoranKernel (D : Digraph V) (M : Set V) (f : Set V → ℝ≥0∞) :
    ∫⁻ Y, f Y ∂(classicMoranKernel D M) =
      ENNReal.ofReal (1 - classicGainProb D M) * f M +
        ∑ w : V, ENNReal.ofReal (classicExpandProb D M w) * f (insert w M) := by
  classical
  rw [lintegral_fintype]
  have hsplit : ∑ Y : Set V, f Y * classicMoranKernel D M {Y} =
      f M * classicMoranKernel D M {M} +
        ∑ w ∈ Finset.univ.filter (· ∉ M),
          f (insert w M) * classicMoranKernel D M {insert w M} := by
    simpa using sum_set_eq_self_add_sum_compl M (fun Y ↦ f Y * classicMoranKernel D M {Y})
      (fun Y hYM hnot ↦ by rw [classicMoranKernel_apply_other_eq_zero hYM hnot, mul_zero])
  rw [hsplit, classicMoranKernel_apply_self, mul_comm (f M)]
  congr 1
  calc ∑ w ∈ Finset.univ.filter (· ∉ M), f (insert w M) * classicMoranKernel D M {insert w M}
      = ∑ w ∈ Finset.univ.filter (· ∉ M),
          ENNReal.ofReal (classicExpandProb D M w) * f (insert w M) := by
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        rw [classicMoranKernel_apply_insert_of_notMem D M (Finset.mem_filter.mp hw).2, mul_comm]
    _ = ∑ w : V, ENNReal.ofReal (classicExpandProb D M w) * f (insert w M) := by
        refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hw
        simp [classicExpandProb_of_mem hw]

end MoranKernels

section ColonizationAndRealTime

variable {V : Type*} [Fintype V]

/-- Extended-real expected hitting time of `{Set.univ}` under the continuous Moran process from
initial mutant set `M`. -/
noncomputable def colonizationTimeENNReal (D : Digraph V) (M : Set V) : ℝ≥0∞ :=
  (continuousKernel D).meanSetHittingTime {Set.univ} M

lemma colonizationTimeENNReal_def (D : Digraph V) (M : Set V) :
    colonizationTimeENNReal D M = (continuousKernel D).meanSetHittingTime {Set.univ} M := by
  unfold colonizationTimeENNReal; rfl

/-- Real-valued expected colonization time under the continuous Moran process from initial mutant
set `M` (`T(G, M)`). -/
noncomputable def colonizationTimeFrom (D : Digraph V) (M : Set V) : ℝ :=
  (colonizationTimeENNReal D M).toReal

lemma colonizationTimeFrom_def (D : Digraph V) (M : Set V) :
    colonizationTimeFrom D M = (colonizationTimeENNReal D M).toReal := by
  unfold colonizationTimeFrom; rfl

/-- Expected colonization time `T(G, v)` under the continuous Moran process starting from a single
mutant at `v`. -/
noncomputable def colonizationTime (D : Digraph V) (v : V) : ℝ :=
  colonizationTimeFrom D {v}

lemma colonizationTime_def (D : Digraph V) (v : V) :
    colonizationTime D v = colonizationTimeFrom D {v} := by
  unfold colonizationTime; rfl

/-- Worst-case expected colonization time `T(G) = max_v T(G, v)` over all starting vertices `v`. -/
noncomputable def maxColonizationTime (D : Digraph V) : ℝ :=
  sSup (colonizationTime D '' {v : V | IsStartingState D {v}})

lemma maxColonizationTime_def (D : Digraph V) :
    maxColonizationTime D = sSup (colonizationTime D '' {v : V | IsStartingState D {v}}) := by
  unfold maxColonizationTime; rfl

/-- Extended-real expected hitting time of `{Set.univ}` under the classic Moran process from
initial mutant set `M`. -/
noncomputable def classicColonizationTimeENNReal (D : Digraph V) (M : Set V) : ℝ≥0∞ :=
  (classicMoranKernel D).meanSetHittingTime {Set.univ} M

lemma classicColonizationTimeENNReal_def (D : Digraph V) (M : Set V) :
    classicColonizationTimeENNReal D M =
      (classicMoranKernel D).meanSetHittingTime {Set.univ} M := by
  unfold classicColonizationTimeENNReal; rfl

/-- Real-valued expected colonization time `T_L(G, M)` under the classic Moran process from initial
mutant set `M`. -/
noncomputable def classicColonizationTimeFrom (D : Digraph V) (M : Set V) : ℝ :=
  (classicColonizationTimeENNReal D M).toReal

lemma classicColonizationTimeFrom_def (D : Digraph V) (M : Set V) :
    classicColonizationTimeFrom D M = (classicColonizationTimeENNReal D M).toReal := by
  unfold classicColonizationTimeFrom; rfl

/-- Expected colonization time `T_L(G, v)` under the classic Moran process starting from a single
mutant at `v`. -/
noncomputable def classicColonizationTime (D : Digraph V) (v : V) : ℝ :=
  classicColonizationTimeFrom D {v}

lemma classicColonizationTime_def (D : Digraph V) (v : V) :
    classicColonizationTime D v = classicColonizationTimeFrom D {v} := by
  unfold classicColonizationTime; rfl

/-- Worst-case expected colonization time `T_L(G) = max_v T_L(G, v)` over all starting vertices
`v` under the classic Moran process. -/
noncomputable def maxClassicColonizationTime (D : Digraph V) : ℝ :=
  sSup (classicColonizationTime D '' {v : V | IsStartingState D {v}})

lemma maxClassicColonizationTime_def (D : Digraph V) :
    maxClassicColonizationTime D =
      sSup (classicColonizationTime D '' {v : V | IsStartingState D {v}}) := by
  unfold maxClassicColonizationTime; rfl

/-- Extended-real expected *real time* until fixation under the classic Moran process starting from
`M` (Definition 7, `arxiv.tex:L623-626`), summing `1 / |ω_t|` over all steps prior to hitting
`Set.univ`. -/
noncomputable def realTimeENNReal (D : Digraph V) (M : Set V) : ℝ≥0∞ :=
  ∫⁻ ω, ∑' t : ℕ, realStepCost (ω t) ∂markovChainLaw (Measure.dirac M) (classicMoranKernel D)

lemma realTimeENNReal_def (D : Digraph V) (M : Set V) :
    realTimeENNReal D M =
      ∫⁻ ω, ∑' t : ℕ, realStepCost (ω t) ∂markovChainLaw (Measure.dirac M) (classicMoranKernel D) :=
  by unfold realTimeENNReal; rfl

/-- Real-valued expected real time until fixation from state `(D, M)` (Definition 7,
`arxiv.tex:L623-626`). -/
noncomputable def realTimeFrom (D : Digraph V) (M : Set V) : ℝ :=
  (realTimeENNReal D M).toReal

lemma realTimeFrom_def (D : Digraph V) (M : Set V) :
    realTimeFrom D M = (realTimeENNReal D M).toReal := by
  unfold realTimeFrom; rfl

/-- Expected real time `R(G, v)` until fixation starting from a single mutant at `v`
(Definition 7, `arxiv.tex:L623-626`). -/
noncomputable def realTime (D : Digraph V) (v : V) : ℝ :=
  realTimeFrom D {v}

lemma realTime_def (D : Digraph V) (v : V) : realTime D v = realTimeFrom D {v} := by
  unfold realTime; rfl

/-- Continuous colonization time from the full mutant set `Set.univ` is zero in `ℝ≥0∞`. -/
@[simp]
theorem colonizationTimeENNReal_univ (D : Digraph V) :
    colonizationTimeENNReal D Set.univ = 0 := by
  rw [colonizationTimeENNReal_def]
  exact (continuousKernel D).meanSetHittingTime_eq_zero_of_mem (measurableSet_singleton _) rfl

/-- Real-valued continuous colonization time from `Set.univ` is zero. -/
@[simp]
theorem colonizationTimeFrom_univ (D : Digraph V) :
    colonizationTimeFrom D Set.univ = 0 := by
  simp [colonizationTimeFrom_def]

/-- Classic Moran colonization time from the full mutant set `Set.univ` is zero in `ℝ≥0∞`. -/
@[simp]
theorem classicColonizationTimeENNReal_univ (D : Digraph V) :
    classicColonizationTimeENNReal D Set.univ = 0 := by
  rw [classicColonizationTimeENNReal_def]
  exact (classicMoranKernel D).meanSetHittingTime_eq_zero_of_mem (measurableSet_singleton _) rfl

/-- Real-valued classic Moran colonization time from `Set.univ` is zero. -/
@[simp]
theorem classicColonizationTimeFrom_univ (D : Digraph V) :
    classicColonizationTimeFrom D Set.univ = 0 := by
  simp [classicColonizationTimeFrom_def]

end ColonizationAndRealTime

end Papers.arxiv_2410_09476
