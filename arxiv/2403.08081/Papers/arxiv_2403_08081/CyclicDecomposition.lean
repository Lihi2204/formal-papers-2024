module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingcong Li, Yixiao Huang, M. Emrullah
   Ildiz, Ankit Singh Rawat, Samet Oymak, "Mechanics of Next Token Prediction with
   Self-Attention", arXiv:2403.08081 (v1), https://arxiv.org/abs/2403.08081. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2403_08081.Setup

/-!
# Cyclic Subdataset, Soft-Composition Component, and Asymptotic Risk Decomposition
Cyclic subdataset construction, cyclic empirical risk over strongly connected components,
orthogonality to `graphSVMSol`, subspace projection invariance, asymptotic risk decomposition, and
strict convexity of `cyclicLogErmRisk` on `cyclicSubspace` (`arXiv:2403.08081v1`, Appendix A,
`supp/support.tex`), proved under standard Lean axioms.
## Main declarations
- `labelPosSet`, `nonLabelPosSet`, `sccPosSet`, `strictPosSet`, `cyclicSampleSet`,
  `nonCyclicSampleSet`, `mem_sccPosSet_iff`, `mem_strictPosSet_iff_strictPriority`,
  `exists_strictPosSet_nonempty_iff`
- `CyclicSubSample`, `cyclicSubSample`, `cyclicAttnProb`, `cyclicAttnOut`, `cyclicSampleScore`,
  `cyclicAttnOut_eq_sum_cyclicSubSample`, `cyclicErmRisk`, `cyclicLogErmRisk`, `cyclicSolSet`,
  `asympErmRisk`
- `inner_graphSVMSol_eq_zero_of_mem_cyclicSubspace`, `inner_eq_zero_of_mem_cyclicSolSet`,
  `cyclicSampleScore_add_orthogonal`, `cyclicErmRisk_add_orthogonal`,
  `cyclicErmRisk_eq_starProjection`
- `sampleScore_le_cyclicSampleScore`, `ermRisk_ge_cyclicErmRisk`,
  `ermRisk_gt_cyclicErmRisk_of_exists_strictPriority`, `tendsto_sampleScore_add_smul_graphSVMSol`,
  `tendsto_ermRisk_add_smul_graphSVMSol`, `csInf_ermRisk_orthogonal_add`, `csInf_ermRisk_eq`,
  `csInf_logErmRisk_eq`
- `tendsto_logErmRisk_add_smul_graphSVMSol`, `asympLogErmRisk_eq_cyclicLogErmRisk`,
  `logErmRisk_ge_cyclicLogErmRisk`, `convexOn_cyclicLogErmRisk`,
  `strictConvexOn_cyclicSubspace_cyclicLogErmRisk`, `subsingleton_cyclicSolSet_logLoss`
## Source correspondence
- `arXiv:2403.08081v1`, App. A.1–A.2 (`supp/support.tex`):
  `labelPosSet` through `asympErmRisk`.
- `arXiv:2403.08081v1`, App. A.1, A.3 & A.4 (`supp/support.tex`):
  `inner_graphSVMSol_eq_zero_of_mem_cyclicSubspace` through
  `cyclicErmRisk_eq_starProjection`.
- `arXiv:2403.08081v1`, App. A.1 & A.5 (`supp/support.tex`): `sampleScore_le_cyclicSampleScore`
  through
  `logErmRisk_ge_cyclicLogErmRisk`, plus `convexOn_cyclicLogErmRisk` and
  `strictConvexOn_cyclicSubspace_cyclicLogErmRisk`.
## Formalization Notes
In `arXiv:2403.08081v1`, App. A.5, Lemma 7: (1) the strict risk
inequality `\eqref{loss vs cyc loss}` requires at least one strict-priority relation
(`∃ k a b, StrictPriority D k a b`, equivalently some sample has nonempty `strictPosSet D i`);
(2) in `\eqref{eq cyc 1}`–`\eqref{eq cyc 2}`, `\min` over `\mathcal{S}_{\mathrm{fin}}^\perp` and
over `\mathbb{R}^{d \times d}` is formalized via the infimum `sInf`
(`csInf_ermRisk_orthogonal_add`, `csInf_ermRisk_eq`, `csInf_asympErmRisk_eq`), as
`\eqref{loss vs cyc loss}` precludes finite attainment when a strict-priority edge exists and `\ell`
is strictly decreasing, and passing the limit inside `\ell` uses `ContinuousOn ℓ (Set.Ioc 0 1)`.
-/
@[expose] public section
namespace Papers.arxiv_2403_08081
open Filter Finset Function Matrix Metric Relation Set Topology WithLp
open scoped BigOperators InnerProductSpace Matrix.Norms.Frobenius NNReal

private lemma continuous_sum_finset {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert a u ha ih => simp_rw [Finset.sum_insert ha]; exact
    (hf a (mem_insert_self a u)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma tendsto_sum_finset {α ι : Type*} {l : Filter α} (s : Finset ι) (f : ι → α → ℝ)
    (g : ι → ℝ) (hf : ∀ i ∈ s, Tendsto (f i) l (nhds (g i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, g i)) := by
  classical induction s using Finset.induction with
  | empty => simpa using tendsto_const_nhds
  | insert a u ha ih => simp_rw [Finset.sum_insert ha]; exact
    (hf a (mem_insert_self a u)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

/-! ### 1. Token and sample index sets -/
section IndexSets
variable {n K : ℕ}
/-- Token positions `t` in sample `s` satisfying `s.tokens t = s.label`. -/
def labelPosSet (s : Sample K) : Finset (Fin s.len) :=
  Finset.univ.filter fun t ↦ s.tokens t = s.label
lemma labelPosSet_def (s : Sample K) :
    labelPosSet s = Finset.univ.filter fun t ↦ s.tokens t = s.label := rfl
/-- Token positions `t` in sample `s` satisfying `s.tokens t ≠ s.label`. -/
def nonLabelPosSet (s : Sample K) : Finset (Fin s.len) :=
  Finset.univ.filter fun t ↦ s.tokens t ≠ s.label
lemma nonLabelPosSet_def (s : Sample K) :
    nonLabelPosSet s = Finset.univ.filter fun t ↦ s.tokens t ≠ s.label := rfl
/-- Token positions `t` in `D i` belonging to the same SCC as `(D i).label` in
`tpg D (D i).lastToken`. -/
noncomputable def sccPosSet (D : Dataset n K) (i : Fin n) : Finset (Fin (D i).len) := by
  classical exact Finset.univ.filter fun t ↦
    (tpg D (D i).lastToken).toSCC ((D i).tokens t) = (tpg D (D i).lastToken).toSCC (D i).label
lemma sccPosSet_def (D : Dataset n K) (i : Fin n) : sccPosSet D i = by
    classical exact Finset.univ.filter fun t ↦ (tpg D (D i).lastToken).toSCC ((D i).tokens t) =
      (tpg D (D i).lastToken).toSCC (D i).label := rfl
/-- Token positions `t` in `D i` outside the SCC of `(D i).label` in `tpg D (D i).lastToken`. -/
noncomputable def strictPosSet (D : Dataset n K) (i : Fin n) : Finset (Fin (D i).len) := by
  classical exact Finset.univ.filter fun t ↦
    (tpg D (D i).lastToken).toSCC ((D i).tokens t) ≠ (tpg D (D i).lastToken).toSCC (D i).label
lemma strictPosSet_def (D : Dataset n K) (i : Fin n) : strictPosSet D i = by
    classical exact Finset.univ.filter fun t ↦ (tpg D (D i).lastToken).toSCC ((D i).tokens t) ≠
      (tpg D (D i).lastToken).toSCC (D i).label := rfl
/-- Sample indices `i` containing at least one token distinct from `(D i).label` in the same SCC
as `(D i).label`. -/
noncomputable def cyclicSampleSet (D : Dataset n K) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ (sccPosSet D i \ labelPosSet (D i)).Nonempty
lemma cyclicSampleSet_def (D : Dataset n K) : cyclicSampleSet D =
    Finset.univ.filter fun i ↦ (sccPosSet D i \ labelPosSet (D i)).Nonempty := rfl
/-- Sample indices `i` containing no token distinct from `(D i).label` in the same SCC as
`(D i).label`. -/
noncomputable def nonCyclicSampleSet (D : Dataset n K) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ ¬ (sccPosSet D i \ labelPosSet (D i)).Nonempty
lemma nonCyclicSampleSet_def (D : Dataset n K) : nonCyclicSampleSet D =
    Finset.univ.filter fun i ↦ ¬ (sccPosSet D i \ labelPosSet (D i)).Nonempty := rfl

@[simp, grind =] lemma mem_labelPosSet {s : Sample K} {t : Fin s.len} :
    t ∈ labelPosSet s ↔ s.tokens t = s.label := by simp [labelPosSet_def]
@[simp, grind =] lemma mem_nonLabelPosSet {s : Sample K} {t : Fin s.len} :
    t ∈ nonLabelPosSet s ↔ s.tokens t ≠ s.label := by simp [nonLabelPosSet_def]
@[simp, grind =] lemma mem_sccPosSet {D : Dataset n K} {i : Fin n} {t : Fin (D i).len} :
    t ∈ sccPosSet D i ↔ (tpg D (D i).lastToken).toSCC ((D i).tokens t) =
      (tpg D (D i).lastToken).toSCC (D i).label := by classical simp [sccPosSet_def]
@[simp, grind =] lemma mem_strictPosSet {D : Dataset n K} {i : Fin n} {t : Fin (D i).len} :
    t ∈ strictPosSet D i ↔ (tpg D (D i).lastToken).toSCC ((D i).tokens t) ≠
      (tpg D (D i).lastToken).toSCC (D i).label := by classical simp [strictPosSet_def]
@[simp, grind =] lemma mem_cyclicSampleSet {D : Dataset n K} {i : Fin n} :
    i ∈ cyclicSampleSet D ↔ (sccPosSet D i \ labelPosSet (D i)).Nonempty := by
  simp [cyclicSampleSet_def]
@[simp, grind =] lemma mem_nonCyclicSampleSet {D : Dataset n K} {i : Fin n} :
    i ∈ nonCyclicSampleSet D ↔ ¬ (sccPosSet D i \ labelPosSet (D i)).Nonempty := by
  simp [nonCyclicSampleSet_def]

/-- `labelPosSet s` and `nonLabelPosSet s` are disjoint. -/
theorem disjoint_labelPosSet_nonLabelPosSet (s : Sample K) :
    Disjoint (labelPosSet s) (nonLabelPosSet s) :=
  Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ (mem_nonLabelPosSet.mp h₂) (mem_labelPosSet.mp h₁)
/-- `labelPosSet s` and `nonLabelPosSet s` partition `Finset.univ`. -/
theorem labelPosSet_union_nonLabelPosSet (s : Sample K) :
    labelPosSet s ∪ nonLabelPosSet s = Finset.univ := by
  ext t; by_cases h : s.tokens t = s.label <;> simp [h]
/-- `sccPosSet D i` and `strictPosSet D i` are disjoint. -/
theorem disjoint_sccPosSet_strictPosSet (D : Dataset n K) (i : Fin n) :
    Disjoint (sccPosSet D i) (strictPosSet D i) :=
  Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ (mem_strictPosSet.mp h₂) (mem_sccPosSet.mp h₁)
/-- `sccPosSet D i` and `strictPosSet D i` partition `Finset.univ`. -/
theorem sccPosSet_union_strictPosSet (D : Dataset n K) (i : Fin n) :
    sccPosSet D i ∪ strictPosSet D i = Finset.univ := by
  ext t; by_cases h : (tpg D (D i).lastToken).toSCC ((D i).tokens t) =
    (tpg D (D i).lastToken).toSCC (D i).label <;> simp [h]
/-- Every label token position lies in the same SCC as the sample label. -/
theorem labelPosSet_subset_sccPosSet (D : Dataset n K) (i : Fin n) :
    labelPosSet (D i) ⊆ sccPosSet D i := fun _ ht ↦
  mem_sccPosSet.mpr (congrArg _ (mem_labelPosSet.mp ht))
/-- `cyclicSampleSet D` and `nonCyclicSampleSet D` are disjoint. -/
theorem disjoint_cyclicSampleSet_nonCyclicSampleSet (D : Dataset n K) :
    Disjoint (cyclicSampleSet D) (nonCyclicSampleSet D) :=
  Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
    (mem_nonCyclicSampleSet.mp h₂) (mem_cyclicSampleSet.mp h₁)
/-- `cyclicSampleSet D` and `nonCyclicSampleSet D` partition `Finset.univ`. -/
theorem cyclicSampleSet_union_nonCyclicSampleSet (D : Dataset n K) :
    cyclicSampleSet D ∪ nonCyclicSampleSet D = Finset.univ := by
  ext i; by_cases h : (sccPosSet D i \ labelPosSet (D i)).Nonempty <;> simp [h]
/-- The cardinalities of `cyclicSampleSet D` and `nonCyclicSampleSet D` sum to `n`. -/
theorem card_cyclicSampleSet_add_card_nonCyclicSampleSet (D : Dataset n K) :
    (cyclicSampleSet D).card + (nonCyclicSampleSet D).card = n := by
  rw [← Finset.card_union_of_disjoint (disjoint_cyclicSampleSet_nonCyclicSampleSet D),
    cyclicSampleSet_union_nonCyclicSampleSet, Finset.card_univ, Fintype.card_fin]
/-- Decomposition of `sccPosSet D i` into label positions and `SameSCC` positions. -/
theorem mem_sccPosSet_iff {D : Dataset n K} {i : Fin n} {t : Fin (D i).len} :
    t ∈ sccPosSet D i ↔
      (D i).tokens t = (D i).label ∨ SameSCC D (D i).lastToken ((D i).tokens t) (D i).label := by
  rw [mem_sccPosSet, toSCC_tpg_eq_iff]
lemma mem_sccPosSet_sdiff_labelPosSet {D : Dataset n K} {i : Fin n} {t : Fin (D i).len} :
    t ∈ sccPosSet D i \ labelPosSet (D i) ↔
      SameSCC D (D i).lastToken ((D i).tokens t) (D i).label := by
  rw [Finset.mem_sdiff, mem_sccPosSet_iff, mem_labelPosSet, sameSCC_iff]; tauto
/-- A token position lies in `strictPosSet D i` iff `(D i).label` has strict priority over
`(D i).tokens t` in `tpg D (D i).lastToken`. -/
theorem mem_strictPosSet_iff_strictPriority {D : Dataset n K} {i : Fin n} {t : Fin (D i).len} :
    t ∈ strictPosSet D i ↔ StrictPriority D (D i).lastToken (D i).label ((D i).tokens t) := by
  rw [mem_strictPosSet]; refine ⟨fun hne ↦ ?_, fun hsp ↦ hsp.toSCC_lt.ne'⟩
  have htok : (D i).label ≠ (D i).tokens t := fun heq ↦ hne (congrArg _ heq.symm)
  exact (sameSCC_or_strictPriority_of_adj ⟨htok, i, rfl, rfl, t, rfl⟩).resolve_left
    fun hscc ↦ hne hscc.2.symm
/-- Some sample has a nonempty `strictPosSet` iff some token-priority graph contains a
`StrictPriority` edge. -/
theorem exists_strictPosSet_nonempty_iff {D : Dataset n K} :
    (∃ i : Fin n, (strictPosSet D i).Nonempty) ↔ ∃ k a b : Fin K, StrictPriority D k a b := by
  refine ⟨fun ⟨i, t, ht⟩ ↦ ⟨(D i).lastToken, (D i).label, (D i).tokens t,
    mem_strictPosSet_iff_strictPriority.mp ht⟩, ?_⟩
  rintro ⟨_, _, _, ⟨⟨_, i, rfl, rfl, t, rfl⟩, hback⟩⟩
  exact ⟨i, t, mem_strictPosSet_iff_strictPriority.mpr ⟨⟨‹_›, i, rfl, rfl, t, rfl⟩, hback⟩⟩
/-- Under `IsRealizable D`, every sample has at least one ground-truth label position. -/
theorem IsRealizable.labelPosSet_nonempty {D : Dataset n K} (hD : IsRealizable D) (i : Fin n) :
    (labelPosSet (D i)).Nonempty := let ⟨t, ht⟩ := hD i; ⟨t, mem_labelPosSet.mpr ht⟩
/-- Under `IsRealizable D`, every sample has at least one token in its label SCC. -/
theorem IsRealizable.sccPosSet_nonempty {D : Dataset n K} (hD : IsRealizable D) (i : Fin n) :
    (sccPosSet D i).Nonempty :=
  (hD.labelPosSet_nonempty i).mono (labelPosSet_subset_sccPosSet D i)
/-- For `i ∈ nonCyclicSampleSet D`, `sccPosSet D i` coincides with `labelPosSet (D i)`. -/
theorem sccPosSet_eq_labelPosSet_of_mem_nonCyclicSampleSet {D : Dataset n K} {i : Fin n}
    (hi : i ∈ nonCyclicSampleSet D) : sccPosSet D i = labelPosSet (D i) :=
  Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp
    (Finset.not_nonempty_iff_eq_empty.mp (mem_nonCyclicSampleSet.mp hi)))
    (labelPosSet_subset_sccPosSet D i)
end IndexSets

/-! ### 2. Cyclic subdataset & cyclic risk -/
section CyclicSubdataset
variable {n K d : ℕ}
/-- Reduced sample $(\bar{X}_i, y_i)$ in the cyclic subdataset, retaining only SCC-matching tokens
together with the query token and target label. -/
@[ext] structure CyclicSubSample (K : ℕ) where
  /-- Length of the reduced token sequence $\bar{X}_i$. -/
  len : ℕ
  /-- Reduced token sequence $\bar{X}_i$ over vocabulary size `K`. -/
  tokens : Fin len → Fin K
  /-- Query token $\bar{x}_i \in [K]$ from the final position of $X_i$. -/
  queryToken : Fin K
  /-- Target next-token label $y_i \in [K]$. -/
  label : Fin K

/-- Cyclic subsample $(\bar{X}_i, y_i)$ obtained from `D i` by removing all `(y_i \Rightarrow x)`
positions and keeping `sccPosSet D i` in increasing positional order. -/
noncomputable def cyclicSubSample (D : Dataset n K) (i : Fin n) : CyclicSubSample K where
  len := (sccPosSet D i).card
  tokens j := (D i).tokens ((sccPosSet D i).orderEmbOfFin rfl j)
  queryToken := (D i).lastToken
  label := (D i).label
@[simp] lemma cyclicSubSample_len (D : Dataset n K) (i : Fin n) :
    (cyclicSubSample D i).len = (sccPosSet D i).card := rfl
@[simp] lemma cyclicSubSample_tokens (D : Dataset n K) (i : Fin n)
    (j : Fin (cyclicSubSample D i).len) :
    (cyclicSubSample D i).tokens j = (D i).tokens ((sccPosSet D i).orderEmbOfFin rfl j) := rfl
@[simp] lemma cyclicSubSample_queryToken (D : Dataset n K) (i : Fin n) :
    (cyclicSubSample D i).queryToken = (D i).lastToken := rfl
@[simp] lemma cyclicSubSample_label (D : Dataset n K) (i : Fin n) :
    (cyclicSubSample D i).label = (D i).label := rfl
lemma IsRealizable.cyclicSubSample_len_pos {D : Dataset n K} (hD : IsRealizable D) (i : Fin n) :
    0 < (cyclicSubSample D i).len := (hD.sccPosSet_nonempty i).card_pos

/-- Softmax attention weights restricted to `sccPosSet D i` on sample `D i`. -/
noncomputable def cyclicAttnProb (E : Matrix (Fin K) (Fin d) ℝ) (D : Dataset n K)
    (W : Matrix (Fin d) (Fin d) ℝ) (i : Fin n) : Fin (D i).len → ℝ :=
  (sccPosSet D i).softmax (attnLogits E W (D i))
lemma cyclicAttnProb_def (E : Matrix (Fin K) (Fin d) ℝ) (D : Dataset n K)
    (W : Matrix (Fin d) (Fin d) ℝ) (i : Fin n) :
    cyclicAttnProb E D W i = (sccPosSet D i).softmax (attnLogits E W (D i)) := rfl
lemma cyclicAttnProb_apply (E : Matrix (Fin K) (Fin d) ℝ) (D : Dataset n K)
    (W : Matrix (Fin d) (Fin d) ℝ) (i : Fin n) (t : Fin (D i).len) :
    cyclicAttnProb E D W i t = Real.exp (attnLogits E W (D i) t) /
      ∑ t' ∈ sccPosSet D i, Real.exp (attnLogits E W (D i) t') := rfl
/-- Self-attention output $\bar{X}_i^\top \mathbb{S}(\bar{X}_i W \bar{x}_i)$ over `sccPosSet`. -/
noncomputable def cyclicAttnOut (E : Matrix (Fin K) (Fin d) ℝ) (D : Dataset n K)
    (W : Matrix (Fin d) (Fin d) ℝ) (i : Fin n) : Fin d → ℝ :=
  ∑ t ∈ sccPosSet D i, cyclicAttnProb E D W i t • E ((D i).tokens t)
lemma cyclicAttnOut_def (E : Matrix (Fin K) (Fin d) ℝ) (D : Dataset n K)
    (W : Matrix (Fin d) (Fin d) ℝ) (i : Fin n) :
    cyclicAttnOut E D W i = ∑ t ∈ sccPosSet D i, cyclicAttnProb E D W i t • E ((D i).tokens t) :=
  rfl
/-- Linear-head score $c_{y_i}^\top \bar{X}_i^\top \mathbb{S}(\bar{X}_i W \bar{x}_i)$ on the
cyclic subsample of `D i`. -/
noncomputable def cyclicSampleScore (E : Matrix (Fin K) (Fin d) ℝ) (c : Fin K → Fin d → ℝ)
    (D : Dataset n K) (W : Matrix (Fin d) (Fin d) ℝ) (i : Fin n) : ℝ :=
  dotProduct (c (D i).label) (cyclicAttnOut E D W i)
lemma cyclicSampleScore_def (E : Matrix (Fin K) (Fin d) ℝ) (c : Fin K → Fin d → ℝ)
    (D : Dataset n K) (W : Matrix (Fin d) (Fin d) ℝ) (i : Fin n) :
    cyclicSampleScore E c D W i = dotProduct (c (D i).label) (cyclicAttnOut E D W i) := rfl
/-- Equivalence between `cyclicAttnOut` summed over `sccPosSet D i` and softmax self-attention
evaluated directly on the ordered reduced sequence `(cyclicSubSample D i).tokens`. -/
theorem cyclicAttnOut_eq_sum_cyclicSubSample (E : Matrix (Fin K) (Fin d) ℝ) (D : Dataset n K)
    (W : Matrix (Fin d) (Fin d) ℝ) (i : Fin n) :
    cyclicAttnOut E D W i =
      ∑ j : Fin (cyclicSubSample D i).len,
        (Finset.univ : Finset (Fin (cyclicSubSample D i).len)).softmax
          (fun j' ↦ dotProduct (E ((cyclicSubSample D i).tokens j'))
            (W.mulVec (E (cyclicSubSample D i).queryToken))) j •
          E ((cyclicSubSample D i).tokens j) := by
  let e : Fin (cyclicSubSample D i).len ≃ sccPosSet D i :=
    ((sccPosSet D i).orderIsoOfFin rfl).toEquiv
  have hden : (∑ j' : Fin (cyclicSubSample D i).len,
        Real.exp (dotProduct (E ((cyclicSubSample D i).tokens j'))
          (W.mulVec (E (cyclicSubSample D i).queryToken)))) =
      ∑ t' ∈ sccPosSet D i, Real.exp (attnLogits E W (D i) t') := by
    rw [← Finset.sum_coe_sort (sccPosSet D i) (fun t' ↦ Real.exp (attnLogits E W (D i) t')),
      ← e.sum_comp]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl
  rw [cyclicAttnOut_def, ← Finset.sum_coe_sort (sccPosSet D i)
    (fun t ↦ cyclicAttnProb E D W i t • E ((D i).tokens t)), ← e.sum_comp]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.softmax_apply, hden]; rfl
/-- Cyclic empirical risk $\bar{\mathcal{L}}(W)$ over the cyclic subdataset. -/
noncomputable def cyclicErmRisk (E : Matrix (Fin K) (Fin d) ℝ) (c : Fin K → Fin d → ℝ)
    (ℓ : ℝ → ℝ) (D : Dataset n K) (W : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ cyclicSampleSet D, ℓ (cyclicSampleScore E c D W i)
lemma cyclicErmRisk_def (E : Matrix (Fin K) (Fin d) ℝ) (c : Fin K → Fin d → ℝ) (ℓ : ℝ → ℝ)
    (D : Dataset n K) (W : Matrix (Fin d) (Fin d) ℝ) : cyclicErmRisk E c ℓ D W =
      (n : ℝ)⁻¹ * ∑ i ∈ cyclicSampleSet D, ℓ (cyclicSampleScore E c D W i) := rfl
/-- Cyclic empirical risk specialized to `logLoss`. -/
noncomputable abbrev cyclicLogErmRisk (E : Matrix (Fin K) (Fin d) ℝ) (c : Fin K → Fin d → ℝ)
    (D : Dataset n K) : Matrix (Fin d) (Fin d) ℝ → ℝ := cyclicErmRisk E c logLoss D
/-- Solution set $\bar{\mathcal{W}}_{\mathrm{fin}} = \arg\min_{W \in \mathcal{S}_{\mathrm{fin}}}
\bar{\mathcal{L}}(W)$ of the cyclic ERM subproblem. -/
def cyclicSolSet (E : Matrix (Fin K) (Fin d) ℝ) (c : Fin K → Fin d → ℝ) (ℓ : ℝ → ℝ)
    (D : Dataset n K) : Set (Matrix (Fin d) (Fin d) ℝ) :=
  {W | W ∈ cyclicSubspace E D ∧
    ∀ W' ∈ cyclicSubspace E D, cyclicErmRisk E c ℓ D W ≤ cyclicErmRisk E c ℓ D W'}
@[simp, grind =] lemma mem_cyclicSolSet {E : Matrix (Fin K) (Fin d) ℝ} {c : Fin K → Fin d → ℝ}
    {ℓ : ℝ → ℝ} {D : Dataset n K} {W : Matrix (Fin d) (Fin d) ℝ} :
    W ∈ cyclicSolSet E c ℓ D ↔ W ∈ cyclicSubspace E D ∧
      ∀ W' ∈ cyclicSubspace E D, cyclicErmRisk E c ℓ D W ≤ cyclicErmRisk E c ℓ D W' := Iff.rfl
/-- Asymptotic empirical risk $\tilde{\mathcal{L}}(W) = \lim_{R \to \infty}
\mathcal{L}(W + R W^{\mathrm{mm}})$. -/
noncomputable def asympErmRisk (E : Matrix (Fin K) (Fin d) ℝ) (c : Fin K → Fin d → ℝ)
    (ℓ : ℝ → ℝ) (D : Dataset n K) (W : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  limUnder Filter.atTop (fun R : ℝ ↦ ermRisk E c ℓ D (W + R • graphSVMSol E D))
lemma asympErmRisk_def (E : Matrix (Fin K) (Fin d) ℝ) (c : Fin K → Fin d → ℝ) (ℓ : ℝ → ℝ)
    (D : Dataset n K) (W : Matrix (Fin d) (Fin d) ℝ) : asympErmRisk E c ℓ D W =
      limUnder Filter.atTop (fun R : ℝ ↦ ermRisk E c ℓ D (W + R • graphSVMSol E D)) := rfl
/-- Continuity of `cyclicSampleScore` with respect to the attention weight matrix `W`. -/
theorem continuous_cyclicSampleScore (E : Matrix (Fin K) (Fin d) ℝ) (c : Fin K → Fin d → ℝ)
    (D : Dataset n K) (i : Fin n) :
    Continuous (fun W : Matrix (Fin d) (Fin d) ℝ ↦ cyclicSampleScore E c D W i) := by
  by_cases hs : (sccPosSet D i).Nonempty
  · have hlog (t : Fin (D i).len) :
        Continuous (fun W : Matrix (Fin d) (Fin d) ℝ ↦ attnLogits E W (D i) t) := by
      simp_rw [attnLogits_def, ← inner_vecMulVec_left]; exact continuous_const.inner continuous_id
    have hprob (t : Fin (D i).len) :
        Continuous (fun W : Matrix (Fin d) (Fin d) ℝ ↦ cyclicAttnProb E D W i t) :=
      Continuous.div (Real.continuous_exp.comp (hlog t))
        (continuous_sum_finset (sccPosSet D i) _ fun t' _ ↦ Real.continuous_exp.comp (hlog t'))
        (fun _ ↦ (Finset.sum_exp_pos hs _).ne')
    have hexp (W : Matrix (Fin d) (Fin d) ℝ) : cyclicSampleScore E c D W i = ∑ t ∈ sccPosSet D i,
        cyclicAttnProb E D W i t * dotProduct (c (D i).label) (E ((D i).tokens t)) := by
      simp only [cyclicSampleScore_def, cyclicAttnOut_def, dotProduct_sum, dotProduct_smul,
        smul_eq_mul]
    simp_rw [hexp]; exact continuous_sum_finset (sccPosSet D i) _ fun t _ ↦
      (hprob t).mul continuous_const
  · rw [Finset.not_nonempty_iff_eq_empty] at hs
    have hzero : (fun W : Matrix (Fin d) (Fin d) ℝ ↦ cyclicSampleScore E c D W i) =
        fun _ ↦ 0 := by ext W; simp [cyclicSampleScore_def, cyclicAttnOut_def, hs]
    rw [hzero]; exact continuous_const
/-- Continuity of `cyclicErmRisk` whenever the scalar loss `ℓ` is continuous. -/
theorem continuous_cyclicErmRisk (E : Matrix (Fin K) (Fin d) ℝ) (c : Fin K → Fin d → ℝ)
    {ℓ : ℝ → ℝ} (hℓ : Continuous ℓ) (D : Dataset n K) : Continuous (cyclicErmRisk E c ℓ D) :=
  continuous_const.mul <| continuous_sum_finset (cyclicSampleSet D) _ fun i _ ↦
    hℓ.comp (continuous_cyclicSampleScore E c D i)

variable {E : Matrix (Fin K) (Fin d) ℝ} {c : Fin K → Fin d → ℝ} {D : Dataset n K}
/-- Under `IsAlignedHead E c`, `sampleScore` equals the ratio of exponential sums over
`labelPosSet s` and `Finset.univ`. -/
theorem IsAlignedHead.sampleScore_eq_div_sum_exp (hc : IsAlignedHead E c)
    (W : Matrix (Fin d) (Fin d) ℝ) (s : Sample K) : sampleScore E c W s =
      (∑ t ∈ labelPosSet s, Real.exp (attnLogits E W s t)) /
        ∑ t : Fin s.len, Real.exp (attnLogits E W s t) := by
  rw [hc.sampleScore_eq_sum_filter, ← labelPosSet_def]
  simp only [attnProb_apply, ← Finset.sum_div]
lemma IsAlignedHead.cyclicSampleScore_eq_sum_labelPosSet (hc : IsAlignedHead E c)
    (D : Dataset n K) (W : Matrix (Fin d) (Fin d) ℝ) (i : Fin n) :
    cyclicSampleScore E c D W i = ∑ t ∈ labelPosSet (D i), cyclicAttnProb E D W i t := by
  simp only [cyclicSampleScore_def, cyclicAttnOut_def, dotProduct_sum, dotProduct_smul,
    smul_eq_mul, hc (D i).label, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext t; simp only [Finset.mem_filter, mem_labelPosSet]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨labelPosSet_subset_sccPosSet D i (mem_labelPosSet.mpr h), h⟩⟩
/-- Under `IsAlignedHead E c`, `cyclicSampleScore` equals the ratio of exponential sums over
`labelPosSet (D i)` and `sccPosSet D i`. -/
theorem IsAlignedHead.cyclicSampleScore_eq_div_sum_exp (hc : IsAlignedHead E c)
    (D : Dataset n K) (W : Matrix (Fin d) (Fin d) ℝ) (i : Fin n) : cyclicSampleScore E c D W i =
      (∑ t ∈ labelPosSet (D i), Real.exp (attnLogits E W (D i) t)) /
        ∑ t ∈ sccPosSet D i, Real.exp (attnLogits E W (D i) t) := by
  rw [hc.cyclicSampleScore_eq_sum_labelPosSet]; simp only [cyclicAttnProb_apply, ← Finset.sum_div]
lemma cyclicSampleScore_pos (hc : IsAlignedHead E c) (hD : IsRealizable D)
    (W : Matrix (Fin d) (Fin d) ℝ) (i : Fin n) : 0 < cyclicSampleScore E c D W i := by
  rw [hc.cyclicSampleScore_eq_div_sum_exp]
  exact div_pos (Finset.sum_exp_pos (hD.labelPosSet_nonempty i) _)
    (Finset.sum_exp_pos (hD.sccPosSet_nonempty i) _)
lemma cyclicSampleScore_le_one (hc : IsAlignedHead E c) (hD : IsRealizable D)
    (W : Matrix (Fin d) (Fin d) ℝ) (i : Fin n) : cyclicSampleScore E c D W i ≤ 1 := by
  rw [hc.cyclicSampleScore_eq_div_sum_exp]
  exact (div_le_one (Finset.sum_exp_pos (hD.sccPosSet_nonempty i) _)).mpr
    (Finset.sum_le_sum_of_subset_of_nonneg (labelPosSet_subset_sccPosSet D i)
      fun _ _ _ ↦ (Real.exp_pos _).le)
lemma cyclicSampleScore_mem_Ioc (hc : IsAlignedHead E c) (hD : IsRealizable D)
    (W : Matrix (Fin d) (Fin d) ℝ) (i : Fin n) : cyclicSampleScore E c D W i ∈ Set.Ioc 0 1 :=
  ⟨cyclicSampleScore_pos hc hD W i, cyclicSampleScore_le_one hc hD W i⟩
lemma cyclicSampleScore_eq_one_of_mem_nonCyclicSampleSet (hc : IsAlignedHead E c)
    (hD : IsRealizable D) (W : Matrix (Fin d) (Fin d) ℝ) {i : Fin n}
    (hi : i ∈ nonCyclicSampleSet D) : cyclicSampleScore E c D W i = 1 := by
  rw [hc.cyclicSampleScore_eq_div_sum_exp, sccPosSet_eq_labelPosSet_of_mem_nonCyclicSampleSet hi]
  exact div_self (Finset.sum_exp_pos (hD.labelPosSet_nonempty i) _).ne'
/-- Nonnegativity of `cyclicLogErmRisk` under aligned heads and realizable datasets. -/
theorem cyclicLogErmRisk_nonneg (hc : IsAlignedHead E c) (hD : IsRealizable D)
    (W : Matrix (Fin d) (Fin d) ℝ) : 0 ≤ cyclicLogErmRisk E c D W := by
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_)
  rw [logLoss_def, neg_nonneg]
  exact Real.log_nonpos (cyclicSampleScore_pos hc hD W i).le (cyclicSampleScore_le_one hc hD W i)
end CyclicSubdataset

/-! ### 3. Orthogonality & subspace invariance -/
section OrthogonalityAndInvariance
variable {n K d : ℕ} {E : Matrix (Fin K) (Fin d) ℝ} {c : Fin K → Fin d → ℝ}
/-- Every matrix in `cyclicSubspace E D` is Frobenius-orthogonal to `graphSVMSol E D`. -/
theorem inner_graphSVMSol_eq_zero_of_mem_cyclicSubspace {D : Dataset n K}
    {W : Matrix (Fin d) (Fin d) ℝ} (hW : W ∈ cyclicSubspace E D) : ⟪W, graphSVMSol E D⟫_ℝ = 0 :=
  (Submodule.mem_orthogonal _ _).mp (graphSVMSol_mem_orthogonal_cyclicSubspace E D) W hW
/-- Every cyclic ERM minimizer in `cyclicSolSet E c ℓ D` is orthogonal to `graphSVMSol E D`. -/
theorem inner_eq_zero_of_mem_cyclicSolSet {ℓ : ℝ → ℝ} {D : Dataset n K}
    {Wfin : Matrix (Fin d) (Fin d) ℝ} (hWfin : Wfin ∈ cyclicSolSet E c ℓ D) :
    ⟪Wfin, graphSVMSol E D⟫_ℝ = 0 :=
  inner_graphSVMSol_eq_zero_of_mem_cyclicSubspace hWfin.1
lemma cyclicAttnProb_add_orthogonal_of_mem {D : Dataset n K} (W : Matrix (Fin d) (Fin d) ℝ)
    {Wperp : Matrix (Fin d) (Fin d) ℝ} (hWperp : Wperp ∈ (cyclicSubspace E D)ᗮ)
    {i : Fin n} {t : Fin (D i).len} (ht : t ∈ sccPosSet D i) :
    cyclicAttnProb E D (W + Wperp) i t = cyclicAttnProb E D W i t := by
  set a : ℝ := dotProduct (E (D i).label) (Wperp.mulVec (E (D i).lastToken))
  have hshift {t' : Fin (D i).len} (ht' : t' ∈ sccPosSet D i) :
      attnLogits E (W + Wperp) (D i) t' = attnLogits E W (D i) t' + a := by
    have heq := (mem_orthogonal_cyclicSubspace_iff_toSCC_eq.mp hWperp)
      (D i).lastToken ((D i).tokens t') (D i).label (mem_sccPosSet.mp ht')
    simp only [attnLogits_def, Matrix.add_mulVec, dotProduct_add, heq, a]
  have hnum : Real.exp (attnLogits E (W + Wperp) (D i) t) =
      Real.exp (attnLogits E W (D i) t) * Real.exp a := by rw [hshift ht, Real.exp_add]
  have hden : (∑ t' ∈ sccPosSet D i, Real.exp (attnLogits E (W + Wperp) (D i) t')) =
      (∑ t' ∈ sccPosSet D i, Real.exp (attnLogits E W (D i) t')) * Real.exp a := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun t' ht' ↦ by rw [hshift ht', Real.exp_add]
  rw [cyclicAttnProb_apply, cyclicAttnProb_apply, hnum, hden,
    mul_div_mul_right _ _ (Real.exp_pos a).ne']
lemma cyclicAttnOut_add_orthogonal {D : Dataset n K} (W : Matrix (Fin d) (Fin d) ℝ)
    {Wperp : Matrix (Fin d) (Fin d) ℝ} (hWperp : Wperp ∈ (cyclicSubspace E D)ᗮ) (i : Fin n) :
    cyclicAttnOut E D (W + Wperp) i = cyclicAttnOut E D W i :=
  Finset.sum_congr rfl fun _ ht ↦ by rw [cyclicAttnProb_add_orthogonal_of_mem W hWperp ht]
/-- Invariance of `cyclicSampleScore` under perturbations in `(cyclicSubspace E D)ᗮ`. -/
theorem cyclicSampleScore_add_orthogonal {D : Dataset n K} (W : Matrix (Fin d) (Fin d) ℝ)
    {Wperp : Matrix (Fin d) (Fin d) ℝ} (hWperp : Wperp ∈ (cyclicSubspace E D)ᗮ) (i : Fin n) :
    cyclicSampleScore E c D (W + Wperp) i = cyclicSampleScore E c D W i := by
  rw [cyclicSampleScore_def, cyclicAttnOut_add_orthogonal W hWperp, ← cyclicSampleScore_def]
/-- Invariance of `cyclicErmRisk` under perturbations in `(cyclicSubspace E D)ᗮ`. -/
theorem cyclicErmRisk_add_orthogonal (ℓ : ℝ → ℝ) {D : Dataset n K} (W : Matrix (Fin d) (Fin d) ℝ)
    {Wperp : Matrix (Fin d) (Fin d) ℝ} (hWperp : Wperp ∈ (cyclicSubspace E D)ᗮ) :
    cyclicErmRisk E c ℓ D (W + Wperp) = cyclicErmRisk E c ℓ D W := by
  simp only [cyclicErmRisk_def]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [cyclicSampleScore_add_orthogonal W hWperp i]
lemma cyclicSampleScore_eq_starProjection (E : Matrix (Fin K) (Fin d) ℝ) (c : Fin K → Fin d → ℝ)
    (D : Dataset n K) (W : Matrix (Fin d) (Fin d) ℝ) (i : Fin n) :
    cyclicSampleScore E c D W i =
      cyclicSampleScore E c D ((cyclicSubspace E D).starProjection W) i := by
  conv_lhs => rw [show W = ((cyclicSubspace E D).starProjection W : Matrix (Fin d) (Fin d) ℝ) +
    (W - (cyclicSubspace E D).starProjection W) by abel]
  exact cyclicSampleScore_add_orthogonal _ (Submodule.sub_starProjection_mem_orthogonal W) i
/-- Orthogonal projection onto `cyclicSubspace E D` preserves `cyclicErmRisk` unconditionally. -/
theorem cyclicErmRisk_eq_starProjection (E : Matrix (Fin K) (Fin d) ℝ) (c : Fin K → Fin d → ℝ)
    (ℓ : ℝ → ℝ) (D : Dataset n K) (W : Matrix (Fin d) (Fin d) ℝ) :
    cyclicErmRisk E c ℓ D W = cyclicErmRisk E c ℓ D ((cyclicSubspace E D).starProjection W) := by
  conv_lhs => rw [show W = ((cyclicSubspace E D).starProjection W : Matrix (Fin d) (Fin d) ℝ) +
    (W - (cyclicSubspace E D).starProjection W) by abel]
  exact cyclicErmRisk_add_orthogonal ℓ _ (Submodule.sub_starProjection_mem_orthogonal W)
/-- The global range of `cyclicErmRisk` coincides with its image on `cyclicSubspace E D`. -/
theorem range_cyclicErmRisk_eq_image_cyclicSubspace (E : Matrix (Fin K) (Fin d) ℝ)
    (c : Fin K → Fin d → ℝ) (ℓ : ℝ → ℝ) (D : Dataset n K) :
    Set.range (cyclicErmRisk E c ℓ D) =
      cyclicErmRisk E c ℓ D '' (cyclicSubspace E D : Set (Matrix (Fin d) (Fin d) ℝ)) := by
  refine Set.Subset.antisymm ?_ (Set.image_subset_range _ _)
  rintro _ ⟨W, rfl⟩; exact ⟨(cyclicSubspace E D).starProjection W,
    Submodule.starProjection_apply_mem _ W, (cyclicErmRisk_eq_starProjection E c ℓ D W).symm⟩
end OrthogonalityAndInvariance

/-! ### 4. Risk decomposition -/
section RiskDecomposition
private lemma antitoneOn_Ioc_logLoss : AntitoneOn logLoss (Set.Ioc 0 1) := by
  intro x hx y _ hxy; rw [logLoss_def, logLoss_def, neg_le_neg_iff]
  exact Real.log_le_log hx.1 hxy
private lemma continuousOn_Ioc_logLoss : ContinuousOn logLoss (Set.Ioc 0 1) := by
  rw [funext logLoss_def]; exact (Real.continuousOn_log.mono fun u hu ↦
    Set.mem_compl_singleton_iff.mpr (Set.mem_Ioc.mp hu).1.ne').neg

variable {n K d : ℕ} {E : Matrix (Fin K) (Fin d) ℝ} {c : Fin K → Fin d → ℝ} {D : Dataset n K}
/-- Under aligned heads and realizable datasets, `sampleScore` is strictly positive. -/
theorem sampleScore_pos (hc : IsAlignedHead E c) (hD : IsRealizable D)
    (W : Matrix (Fin d) (Fin d) ℝ) (i : Fin n) : 0 < sampleScore E c W (D i) := by
  rw [hc.sampleScore_eq_sum_filter, ← labelPosSet_def]
  exact Finset.sum_pos (fun t _ ↦ attnProb_pos E W (D i) t) (hD.labelPosSet_nonempty i)
/-- Per-sample score comparison `sampleScore E c W (D i) ≤ cyclicSampleScore E c D W i ≤ 1`. -/
theorem sampleScore_le_cyclicSampleScore (hc : IsAlignedHead E c) (hD : IsRealizable D)
    (W : Matrix (Fin d) (Fin d) ℝ) (i : Fin n) :
    sampleScore E c W (D i) ≤ cyclicSampleScore E c D W i := by
  rw [hc.sampleScore_eq_div_sum_exp, hc.cyclicSampleScore_eq_div_sum_exp]
  refine div_le_div_of_nonneg_left (Finset.sum_exp_pos (hD.labelPosSet_nonempty i) _).le
    (Finset.sum_exp_pos (hD.sccPosSet_nonempty i) _) (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) fun _ _ _ ↦ (Real.exp_pos _).le)
lemma sampleScore_le_one (hc : IsAlignedHead E c) (hD : IsRealizable D)
    (W : Matrix (Fin d) (Fin d) ℝ) (i : Fin n) : sampleScore E c W (D i) ≤ 1 :=
  (sampleScore_le_cyclicSampleScore hc hD W i).trans (cyclicSampleScore_le_one hc hD W i)
lemma sampleScore_mem_Ioc (hc : IsAlignedHead E c) (hD : IsRealizable D)
    (W : Matrix (Fin d) (Fin d) ℝ) (i : Fin n) : sampleScore E c W (D i) ∈ Set.Ioc 0 1 :=
  ⟨sampleScore_pos hc hD W i, sampleScore_le_one hc hD W i⟩
/-- Strict per-sample score gap `sampleScore E c W (D i) < cyclicSampleScore E c D W i` holds iff
`strictPosSet D i` is nonempty. -/
theorem sampleScore_lt_cyclicSampleScore_iff (hc : IsAlignedHead E c) (hD : IsRealizable D)
    (W : Matrix (Fin d) (Fin d) ℝ) (i : Fin n) :
    sampleScore E c W (D i) < cyclicSampleScore E c D W i ↔ (strictPosSet D i).Nonempty := by
  rw [hc.sampleScore_eq_div_sum_exp, hc.cyclicSampleScore_eq_div_sum_exp,
    ← sccPosSet_union_strictPosSet D i, Finset.sum_union (disjoint_sccPosSet_strictPosSet D i)]
  have hnum := Finset.sum_exp_pos (hD.labelPosSet_nonempty i) (attnLogits E W (D i))
  have hscc := Finset.sum_exp_pos (hD.sccPosSet_nonempty i) (attnLogits E W (D i))
  refine ⟨fun hlt ↦ by by_contra hemp; simp [Finset.not_nonempty_iff_eq_empty.mp hemp] at hlt,
    fun hne ↦ div_lt_div_of_pos_left hnum hscc (lt_add_of_pos_right _ (Finset.sum_exp_pos hne _))⟩
lemma inv_mul_sum_cyclicSampleScore_eq (hc : IsAlignedHead E c) (hD : IsRealizable D)
    (ℓ : ℝ → ℝ) (W : Matrix (Fin d) (Fin d) ℝ) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ (cyclicSampleScore E c D W i) =
      (n : ℝ)⁻¹ * ((nonCyclicSampleSet D).card : ℝ) * ℓ 1 + cyclicErmRisk E c ℓ D W := by
  rw [← cyclicSampleSet_union_nonCyclicSampleSet D,
    Finset.sum_union (disjoint_cyclicSampleSet_nonCyclicSampleSet D)]
  have hnon : (∑ i ∈ nonCyclicSampleSet D, ℓ (cyclicSampleScore E c D W i)) =
      ((nonCyclicSampleSet D).card : ℝ) * ℓ 1 := by
    rw [Finset.sum_congr rfl fun i hi ↦ by
      rw [cyclicSampleScore_eq_one_of_mem_nonCyclicSampleSet hc hD W hi]]
    simp [nsmul_eq_mul]
  rw [hnon, cyclicErmRisk_def]; ring
/-- Empirical risk lower bound in terms of `cyclicErmRisk` for `AntitoneOn ℓ (Set.Ioc 0 1)`. -/
theorem ermRisk_ge_cyclicErmRisk_of_antitoneOn (hc : IsAlignedHead E c) (hD : IsRealizable D)
    {ℓ : ℝ → ℝ} (hℓ : AntitoneOn ℓ (Set.Ioc 0 1)) (W : Matrix (Fin d) (Fin d) ℝ) :
    (n : ℝ)⁻¹ * ((nonCyclicSampleSet D).card : ℝ) * ℓ 1 + cyclicErmRisk E c ℓ D W ≤
      ermRisk E c ℓ D W := by
  rw [← inv_mul_sum_cyclicSampleScore_eq hc hD ℓ W, ermRisk_def]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hℓ (sampleScore_mem_Ioc hc hD W i)
    (cyclicSampleScore_mem_Ioc hc hD W i) (sampleScore_le_cyclicSampleScore hc hD W i))
    (by positivity)
/-- Weak empirical risk lower bound in terms of `cyclicErmRisk` for `Antitone ℓ`. -/
theorem ermRisk_ge_cyclicErmRisk (hc : IsAlignedHead E c) (hD : IsRealizable D)
    {ℓ : ℝ → ℝ} (hℓ : Antitone ℓ) (W : Matrix (Fin d) (Fin d) ℝ) :
    ((nonCyclicSampleSet D).card : ℝ) / n * ℓ 1 + cyclicErmRisk E c ℓ D W ≤
      ermRisk E c ℓ D W := by
  rw [div_eq_inv_mul]; exact ermRisk_ge_cyclicErmRisk_of_antitoneOn hc hD (hℓ.antitoneOn _) W
/-- Strict empirical risk gap for strictly decreasing losses whenever a strict-priority edge
exists. -/
theorem ermRisk_gt_cyclicErmRisk_of_exists_strictPriority (hc : IsAlignedHead E c)
    (hD : IsRealizable D) {ℓ : ℝ → ℝ} (hℓ : StrictAnti ℓ)
    (hsp : ∃ k a b : Fin K, StrictPriority D k a b) (W : Matrix (Fin d) (Fin d) ℝ) :
    ((nonCyclicSampleSet D).card : ℝ) / n * ℓ 1 + cyclicErmRisk E c ℓ D W <
      ermRisk E c ℓ D W := by
  obtain ⟨i₀, hi₀⟩ := exists_strictPosSet_nonempty_iff.mpr hsp
  rw [div_eq_inv_mul, ← inv_mul_sum_cyclicSampleScore_eq hc hD ℓ W, ermRisk_def]
  exact mul_lt_mul_of_pos_left (Finset.sum_lt_sum (fun i _ ↦ hℓ.antitone
    (sampleScore_le_cyclicSampleScore hc hD W i)) ⟨i₀, Finset.mem_univ i₀,
    hℓ ((sampleScore_lt_cyclicSampleScore_iff hc hD W i₀).mpr hi₀)⟩)
    (inv_pos.mpr (Nat.cast_pos.mpr i₀.pos))
/-- Along rays `W + R • graphSVMSol E D`, `sampleScore` converges to `cyclicSampleScore` as
`R → ∞`. -/
theorem tendsto_sampleScore_add_smul_graphSVMSol (hc : IsAlignedHead E c) (hD : IsRealizable D)
    (W : Matrix (Fin d) (Fin d) ℝ) (i : Fin n) :
    Tendsto (fun R : ℝ ↦ sampleScore E c (W + R • graphSVMSol E D) (D i)) Filter.atTop
      (nhds (cyclicSampleScore E c D W i)) := by
  have hfeas := isGraphSVMFeasible_graphSVMSol (hc.exists_isGraphSVMFeasible D)
  set Wmm : Matrix (Fin d) (Fin d) ℝ := graphSVMSol E D
  set cbar : ℝ := dotProduct (E (D i).label) (Wmm.mulVec (E (D i).lastToken))
  have hscc_eq {t : Fin (D i).len} (ht : t ∈ sccPosSet D i) : attnLogits E Wmm (D i) t = cbar :=
    (mem_orthogonal_cyclicSubspace_iff_toSCC_eq.mp hfeas.mem_orthogonal_cyclicSubspace)
      (D i).lastToken ((D i).tokens t) (D i).label (mem_sccPosSet.mp ht)
  have hlogit (R : ℝ) (t : Fin (D i).len) : attnLogits E (W + R • Wmm) (D i) t =
      attnLogits E W (D i) t + R * attnLogits E Wmm (D i) t := by
    simp [attnLogits_def, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul]
  have hrewrite (R : ℝ) : sampleScore E c (W + R • Wmm) (D i) =
      (∑ t ∈ labelPosSet (D i), Real.exp (attnLogits E W (D i) t)) /
        ((∑ t ∈ sccPosSet D i, Real.exp (attnLogits E W (D i) t)) + ∑ t ∈ strictPosSet D i,
          Real.exp (attnLogits E W (D i) t + R * (attnLogits E Wmm (D i) t - cbar))) := by
    rw [hc.sampleScore_eq_div_sum_exp, ← mul_div_mul_right _ _ (Real.exp_pos (-(R * cbar))).ne']
    have hnum : (∑ t ∈ labelPosSet (D i), Real.exp (attnLogits E (W + R • Wmm) (D i) t)) *
        Real.exp (-(R * cbar)) = ∑ t ∈ labelPosSet (D i), Real.exp (attnLogits E W (D i) t) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [← Real.exp_add, hlogit R t, hscc_eq (labelPosSet_subset_sccPosSet D i ht)]; ring_nf
    have hden : (∑ t : Fin (D i).len, Real.exp (attnLogits E (W + R • Wmm) (D i) t)) *
        Real.exp (-(R * cbar)) = (∑ t ∈ sccPosSet D i, Real.exp (attnLogits E W (D i) t)) +
          ∑ t ∈ strictPosSet D i,
            Real.exp (attnLogits E W (D i) t + R * (attnLogits E Wmm (D i) t - cbar)) := by
      rw [← sccPosSet_union_strictPosSet D i,
        Finset.sum_union (disjoint_sccPosSet_strictPosSet D i), add_mul, Finset.sum_mul,
        Finset.sum_mul]
      congr 1
      · refine Finset.sum_congr rfl fun t ht ↦ ?_
        rw [← Real.exp_add, hlogit R t, hscc_eq ht]; ring_nf
      · refine Finset.sum_congr rfl fun t _ ↦ ?_; rw [← Real.exp_add, hlogit R t]; ring_nf
    rw [hnum, hden]
  simp_rw [hrewrite, hc.cyclicSampleScore_eq_div_sum_exp]
  have hstrict : Tendsto (fun R : ℝ ↦ ∑ t ∈ strictPosSet D i,
      Real.exp (attnLogits E W (D i) t + R * (attnLogits E Wmm (D i) t - cbar)))
      Filter.atTop (nhds 0) := by
    simpa using tendsto_sum_finset (strictPosSet D i) _ (fun _ ↦ 0) fun t ht ↦ by
      have hsp := mem_strictPosSet_iff_strictPriority.mp ht
      have hmargin : 1 ≤ cbar - attnLogits E Wmm (D i) t := by
        simpa [cbar, attnLogits_def, sub_dotProduct] using hfeas.2 _ _ _ hsp
      exact Real.tendsto_exp_atBot.comp
        (tendsto_const_nhds.add_atBot (tendsto_id.atTop_mul_const_of_neg (by linarith)))
  have hscc_pos := Finset.sum_exp_pos (hD.sccPosSet_nonempty i) (attnLogits E W (D i))
  have hdiv := Tendsto.div (f := fun _ : ℝ ↦
      ∑ t ∈ labelPosSet (D i), Real.exp (attnLogits E W (D i) t))
    tendsto_const_nhds (tendsto_const_nhds.add hstrict) (by simpa using hscc_pos.ne')
  rwa [add_zero] at hdiv
/-- Along rays `W + R • graphSVMSol E D`, `ermRisk` converges to
`(|Ī| / n) * ℓ 1 + cyclicErmRisk E c ℓ D W` for any `ℓ` continuous on `(0, 1]`. -/
theorem tendsto_ermRisk_add_smul_graphSVMSol (hc : IsAlignedHead E c) (hD : IsRealizable D)
    {ℓ : ℝ → ℝ} (hℓ : ContinuousOn ℓ (Set.Ioc 0 1)) (W : Matrix (Fin d) (Fin d) ℝ) :
    Tendsto (fun R : ℝ ↦ ermRisk E c ℓ D (W + R • graphSVMSol E D)) Filter.atTop
      (nhds ((n : ℝ)⁻¹ * ((nonCyclicSampleSet D).card : ℝ) * ℓ 1 + cyclicErmRisk E c ℓ D W)) := by
  rw [← inv_mul_sum_cyclicSampleScore_eq hc hD ℓ W]
  refine tendsto_const_nhds.mul (tendsto_sum_finset Finset.univ _ _ fun i _ ↦ ?_)
  exact (hℓ _ (cyclicSampleScore_mem_Ioc hc hD W i)).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_sampleScore_add_smul_graphSVMSol hc hD W i)
      (Filter.Eventually.of_forall fun _ ↦ sampleScore_mem_Ioc hc hD _ i))
/-- Corollary of `tendsto_ermRisk_add_smul_graphSVMSol` for globally continuous `ℓ : ℝ → ℝ`. -/
theorem tendsto_ermRisk_add_smul_graphSVMSol_of_continuous (hc : IsAlignedHead E c)
    (hD : IsRealizable D) {ℓ : ℝ → ℝ} (hℓ : Continuous ℓ) (W : Matrix (Fin d) (Fin d) ℝ) :
    Tendsto (fun R : ℝ ↦ ermRisk E c ℓ D (W + R • graphSVMSol E D)) Filter.atTop
      (nhds ((n : ℝ)⁻¹ * ((nonCyclicSampleSet D).card : ℝ) * ℓ 1 + cyclicErmRisk E c ℓ D W)) :=
  tendsto_ermRisk_add_smul_graphSVMSol hc hD hℓ.continuousOn W
/-- Formula for `asympErmRisk` in terms of `cyclicErmRisk` for `ContinuousOn ℓ (Set.Ioc 0 1)`. -/
theorem asympErmRisk_eq (hc : IsAlignedHead E c) (hD : IsRealizable D)
    {ℓ : ℝ → ℝ} (hℓ : ContinuousOn ℓ (Set.Ioc 0 1)) (W : Matrix (Fin d) (Fin d) ℝ) :
    asympErmRisk E c ℓ D W =
      (n : ℝ)⁻¹ * ((nonCyclicSampleSet D).card : ℝ) * ℓ 1 + cyclicErmRisk E c ℓ D W :=
  (tendsto_ermRisk_add_smul_graphSVMSol hc hD hℓ W).limUnder_eq
lemma bddBelow_ermRisk_orthogonal_add (hc : IsAlignedHead E c) (hD : IsRealizable D)
    {ℓ : ℝ → ℝ} (hanti : AntitoneOn ℓ (Set.Ioc 0 1)) (W : Matrix (Fin d) (Fin d) ℝ) :
    BddBelow ((fun W' : Matrix (Fin d) (Fin d) ℝ ↦ ermRisk E c ℓ D (W' + W)) ''
      ((cyclicSubspace E D)ᗮ : Set (Matrix (Fin d) (Fin d) ℝ))) := by
  refine ⟨(n : ℝ)⁻¹ * ((nonCyclicSampleSet D).card : ℝ) * ℓ 1 + cyclicErmRisk E c ℓ D W, ?_⟩
  rintro _ ⟨W', hW', rfl⟩; dsimp only; rw [add_comm W' W, ← cyclicErmRisk_add_orthogonal ℓ W hW']
  exact ermRisk_ge_cyclicErmRisk_of_antitoneOn hc hD hanti (W + W')
/-- Infimum of `ermRisk E c ℓ D (W' + W)` over `W' ∈ (cyclicSubspace E D)ᗮ` equals
`(|Ī| / n) * ℓ 1 + cyclicErmRisk E c ℓ D W`. -/
theorem csInf_ermRisk_orthogonal_add (hc : IsAlignedHead E c) (hD : IsRealizable D) {ℓ : ℝ → ℝ}
    (hanti : AntitoneOn ℓ (Set.Ioc 0 1)) (hcont : ContinuousOn ℓ (Set.Ioc 0 1))
    (W : Matrix (Fin d) (Fin d) ℝ) :
    sInf ((fun W' : Matrix (Fin d) (Fin d) ℝ ↦ ermRisk E c ℓ D (W' + W)) ''
      ((cyclicSubspace E D)ᗮ : Set (Matrix (Fin d) (Fin d) ℝ))) =
        (n : ℝ)⁻¹ * ((nonCyclicSampleSet D).card : ℝ) * ℓ 1 + cyclicErmRisk E c ℓ D W := by
  set S : Set ℝ := (fun W' : Matrix (Fin d) (Fin d) ℝ ↦ ermRisk E c ℓ D (W' + W)) ''
    ((cyclicSubspace E D)ᗮ : Set (Matrix (Fin d) (Fin d) ℝ))
  set L₀ : ℝ := (n : ℝ)⁻¹ * ((nonCyclicSampleSet D).card : ℝ) * ℓ 1 + cyclicErmRisk E c ℓ D W
  have hne : S.Nonempty := ⟨ermRisk E c ℓ D (0 + W), 0, Submodule.zero_mem _, rfl⟩
  have hbdd := bddBelow_ermRisk_orthogonal_add hc hD hanti W
  refine le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦ ?_) (le_csInf hne ?_)
  · obtain ⟨R, hR⟩ := (Metric.tendsto_atTop.mp
      (tendsto_ermRisk_add_smul_graphSVMSol hc hD hcont W)) ε hε
    have habs := Real.dist_eq (ermRisk E c ℓ D (W + R • graphSVMSol E D)) L₀ ▸ hR R le_rfl
    have hmem : ermRisk E c ℓ D (W + R • graphSVMSol E D) ∈ S := ⟨R • graphSVMSol E D,
      Submodule.smul_mem _ R (graphSVMSol_mem_orthogonal_cyclicSubspace E D), by rw [add_comm]⟩
    exact (csInf_le hbdd hmem).trans_lt (by linarith [(abs_lt.mp habs).2])
  · rintro _ ⟨W', hW', rfl⟩; dsimp only [L₀]
    rw [add_comm W' W, ← cyclicErmRisk_add_orthogonal ℓ W hW']
    exact ermRisk_ge_cyclicErmRisk_of_antitoneOn hc hD hanti (W + W')
lemma bddBelow_range_cyclicErmRisk (hc : IsAlignedHead E c) (hD : IsRealizable D) {ℓ : ℝ → ℝ}
    (hanti : AntitoneOn ℓ (Set.Ioc 0 1)) : BddBelow (Set.range (cyclicErmRisk E c ℓ D)) := by
  refine ⟨(n : ℝ)⁻¹ * ∑ _i ∈ cyclicSampleSet D, ℓ 1, ?_⟩
  rintro _ ⟨W, rfl⟩; rw [cyclicErmRisk_def]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hanti
    (cyclicSampleScore_mem_Ioc hc hD W i) ⟨zero_lt_one, le_rfl⟩
    (cyclicSampleScore_le_one hc hD W i)) (inv_nonneg.mpr (Nat.cast_nonneg n))
lemma bddBelow_range_ermRisk (hc : IsAlignedHead E c) (hD : IsRealizable D) {ℓ : ℝ → ℝ}
    (hanti : AntitoneOn ℓ (Set.Ioc 0 1)) : BddBelow (Set.range (ermRisk E c ℓ D)) := by
  obtain ⟨m, hm⟩ := bddBelow_range_cyclicErmRisk hc hD hanti
  refine ⟨(n : ℝ)⁻¹ * ((nonCyclicSampleSet D).card : ℝ) * ℓ 1 + m, ?_⟩
  rintro _ ⟨W, rfl⟩; linarith [hm ⟨W, rfl⟩, ermRisk_ge_cyclicErmRisk_of_antitoneOn hc hD hanti W]
/-- Global infimum decomposition `sInf (range (ermRisk E c ℓ D)) = (|Ī| / n) * ℓ 1 +
sInf (range (cyclicErmRisk E c ℓ D))`. -/
theorem csInf_ermRisk_eq (hc : IsAlignedHead E c) (hD : IsRealizable D) {ℓ : ℝ → ℝ}
    (hanti : AntitoneOn ℓ (Set.Ioc 0 1)) (hcont : ContinuousOn ℓ (Set.Ioc 0 1)) :
    sInf (Set.range (ermRisk E c ℓ D)) = (n : ℝ)⁻¹ * ((nonCyclicSampleSet D).card : ℝ) * ℓ 1 +
      sInf (Set.range (cyclicErmRisk E c ℓ D)) := by
  have hbdd := bddBelow_range_cyclicErmRisk hc hD hanti
  have hbddE := bddBelow_range_ermRisk hc hD hanti
  refine le_antisymm ?_ (le_csInf ⟨ermRisk E c ℓ D 0, 0, rfl⟩ ?_)
  · rw [← sub_le_iff_le_add']; refine le_csInf ⟨cyclicErmRisk E c ℓ D 0, 0, rfl⟩ ?_
    rintro _ ⟨W, rfl⟩; rw [sub_le_iff_le_add', ← csInf_ermRisk_orthogonal_add hc hD hanti hcont W]
    exact csInf_le_csInf hbddE ⟨ermRisk E c ℓ D (0 + W), 0, Submodule.zero_mem _, rfl⟩
      (by rintro _ ⟨W', _, rfl⟩; exact ⟨W' + W, rfl⟩)
  · rintro _ ⟨W, rfl⟩
    linarith [csInf_le hbdd ⟨W, rfl⟩, ermRisk_ge_cyclicErmRisk_of_antitoneOn hc hD hanti W]
/-- Global infimum of `asympErmRisk` equals `(|Ī| / n) * ℓ 1 +
sInf (range (cyclicErmRisk E c ℓ D))`. -/
theorem csInf_asympErmRisk_eq (hc : IsAlignedHead E c) (hD : IsRealizable D) {ℓ : ℝ → ℝ}
    (hanti : AntitoneOn ℓ (Set.Ioc 0 1)) (hcont : ContinuousOn ℓ (Set.Ioc 0 1)) :
    sInf (Set.range (asympErmRisk E c ℓ D)) =
      (n : ℝ)⁻¹ * ((nonCyclicSampleSet D).card : ℝ) * ℓ 1 +
        sInf (Set.range (cyclicErmRisk E c ℓ D)) := by
  have hbdd := bddBelow_range_cyclicErmRisk hc hD hanti
  obtain ⟨m, hm⟩ := id hbdd
  have hbddA : BddBelow (Set.range (asympErmRisk E c ℓ D)) :=
    ⟨(n : ℝ)⁻¹ * ((nonCyclicSampleSet D).card : ℝ) * ℓ 1 + m,
      by rintro _ ⟨W, rfl⟩; rw [asympErmRisk_eq hc hD hcont W]; linarith [hm ⟨W, rfl⟩]⟩
  refine le_antisymm ?_ (le_csInf ⟨asympErmRisk E c ℓ D 0, 0, rfl⟩ ?_)
  · rw [← sub_le_iff_le_add']; refine le_csInf ⟨cyclicErmRisk E c ℓ D 0, 0, rfl⟩ ?_
    rintro _ ⟨W, rfl⟩; rw [sub_le_iff_le_add', ← asympErmRisk_eq hc hD hcont W]
    exact csInf_le hbddA ⟨W, rfl⟩
  · rintro _ ⟨W, rfl⟩; rw [asympErmRisk_eq hc hD hcont W]; linarith [csInf_le hbdd ⟨W, rfl⟩]
/-- Along rays `W + R • graphSVMSol E D`, `logErmRisk` converges to `cyclicLogErmRisk E c D W`. -/
theorem tendsto_logErmRisk_add_smul_graphSVMSol (hc : IsAlignedHead E c) (hD : IsRealizable D)
    (W : Matrix (Fin d) (Fin d) ℝ) :
    Tendsto (fun R : ℝ ↦ logErmRisk E c D (W + R • graphSVMSol E D)) Filter.atTop
      (nhds (cyclicLogErmRisk E c D W)) := by
  simpa using tendsto_ermRisk_add_smul_graphSVMSol hc hD continuousOn_Ioc_logLoss W
/-- Equality of asymptotic log-loss empirical risk and cyclic log-loss empirical risk. -/
theorem asympLogErmRisk_eq_cyclicLogErmRisk (hc : IsAlignedHead E c) (hD : IsRealizable D)
    (W : Matrix (Fin d) (Fin d) ℝ) : asympErmRisk E c logLoss D W = cyclicLogErmRisk E c D W :=
  (tendsto_logErmRisk_add_smul_graphSVMSol hc hD W).limUnder_eq
/-- Under aligned heads and realizability, `cyclicLogErmRisk E c D W ≤ logErmRisk E c D W`. -/
theorem logErmRisk_ge_cyclicLogErmRisk (hc : IsAlignedHead E c) (hD : IsRealizable D)
    (W : Matrix (Fin d) (Fin d) ℝ) : cyclicLogErmRisk E c D W ≤ logErmRisk E c D W := by
  simpa using ermRisk_ge_cyclicErmRisk_of_antitoneOn hc hD antitoneOn_Ioc_logLoss W
/-- Projecting `W` onto `cyclicSubspace E D` gives a `cyclicLogErmRisk` bounded by
`logErmRisk E c D W`. -/
theorem logErmRisk_ge_cyclicLogErmRisk_starProjection (hc : IsAlignedHead E c)
    (hD : IsRealizable D) (W : Matrix (Fin d) (Fin d) ℝ) :
    cyclicLogErmRisk E c D ((cyclicSubspace E D).starProjection W) ≤ logErmRisk E c D W := by
  change cyclicErmRisk E c logLoss D ((cyclicSubspace E D).starProjection W) ≤ logErmRisk E c D W
  rw [← cyclicErmRisk_eq_starProjection E c logLoss D W]
  exact logErmRisk_ge_cyclicLogErmRisk hc hD W
/-- Global infimum equality `sInf (range (logErmRisk E c D)) =
sInf (range (cyclicLogErmRisk E c D))`. -/
theorem csInf_logErmRisk_eq (hc : IsAlignedHead E c) (hD : IsRealizable D) :
    sInf (Set.range (logErmRisk E c D)) = sInf (Set.range (cyclicLogErmRisk E c D)) := by
  simpa using csInf_ermRisk_eq hc hD antitoneOn_Ioc_logLoss continuousOn_Ioc_logLoss
end RiskDecomposition

/-! ### 5. Convexity and strict convexity of `cyclicLogErmRisk` on `cyclicSubspace` -/
section CyclicConvexity
private lemma logSumExp_affine_le_and_eq_iff {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (f g : ι → ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    s.logSumExp (a • f + b • g) ≤ a * s.logSumExp f + b * s.logSumExp g ∧
      (s.logSumExp (a • f + b • g) = a * s.logSumExp f + b * s.logSumExp g →
        ∀ i ∈ s, ∀ j ∈ s, f i - g i = f j - g j) := by
  refine ⟨(Finset.convexOn_univ_logSumExp hs).2 trivial trivial ha.le hb.le hab, fun heq ↦ ?_⟩
  set h : ι → ℝ := a • f + b • g; set p : ι → ℝ := s.softmax h
  have hp : s.IsSimplexWeightOn p := Finset.isSimplexWeightOn_softmax hs h
  have hle_f := Finset.sum_mul_sub_sum_mul_log_le_logSumExp hp f
  have hle_g := Finset.sum_mul_sub_sum_mul_log_le_logSumExp hp g
  have hself : ∑ k ∈ s, p k * h k - ∑ k ∈ s, p k * Real.log (p k) = s.logSumExp h :=
    (Finset.sum_mul_sub_sum_mul_log_eq_logSumExp_iff hp h).mpr fun _ _ ↦ rfl
  have hlin : a * (∑ k ∈ s, p k * f k - ∑ k ∈ s, p k * Real.log (p k)) +
      b * (∑ k ∈ s, p k * g k - ∑ k ∈ s, p k * Real.log (p k)) =
        ∑ k ∈ s, p k * h k - ∑ k ∈ s, p k * Real.log (p k) := by
    have hsum : a * ∑ k ∈ s, p k * f k + b * ∑ k ∈ s, p k * g k = ∑ k ∈ s, p k * h k := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      simp only [h, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hent : (a + b) * ∑ k ∈ s, p k * Real.log (p k) = ∑ k ∈ s, p k * Real.log (p k) := by
      rw [hab, one_mul]
    linarith
  have heq_f : ∑ k ∈ s, p k * f k - ∑ k ∈ s, p k * Real.log (p k) = s.logSumExp f := by
    nlinarith [mul_le_mul_of_nonneg_left hle_f ha.le, mul_le_mul_of_nonneg_left hle_g hb.le]
  have heq_g : ∑ k ∈ s, p k * g k - ∑ k ∈ s, p k * Real.log (p k) = s.logSumExp g := by
    nlinarith [mul_le_mul_of_nonneg_left hle_f ha.le, mul_le_mul_of_nonneg_left hle_g hb.le]
  have hsf := (Finset.sum_mul_sub_sum_mul_log_eq_logSumExp_iff hp f).mp heq_f
  have hsg := (Finset.sum_mul_sub_sum_mul_log_eq_logSumExp_iff hp g).mp heq_g
  intro i hi j hj
  have hli := Finset.log_softmax hs f i ▸ Finset.log_softmax hs g i ▸
    congrArg Real.log ((hsf i hi).symm.trans (hsg i hi))
  have hlj := Finset.log_softmax hs f j ▸ Finset.log_softmax hs g j ▸
    congrArg Real.log ((hsf j hj).symm.trans (hsg j hj))
  linarith
private lemma attnLogits_smul_add {K d : ℕ} (E : Matrix (Fin K) (Fin d) ℝ)
    (W₁ W₂ : Matrix (Fin d) (Fin d) ℝ) (a b : ℝ) (s : Sample K) :
    attnLogits E (a • W₁ + b • W₂) s = a • attnLogits E W₁ s + b • attnLogits E W₂ s := by
  ext t; simp [attnLogits_def, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_smul]

variable {n K d : ℕ} {E : Matrix (Fin K) (Fin d) ℝ} {c : Fin K → Fin d → ℝ} {D : Dataset n K}
/-- Log-sum-exp identity for per-sample cyclic log-loss under aligned heads and realizability. -/
theorem IsAlignedHead.logLoss_cyclicSampleScore_eq_logSumExp (hc : IsAlignedHead E c)
    (hD : IsRealizable D) (W : Matrix (Fin d) (Fin d) ℝ) (i : Fin n) :
    logLoss (cyclicSampleScore E c D W i) =
      (sccPosSet D i).logSumExp (attnLogits E W (D i)) - Real.log ((labelPosSet (D i)).card : ℝ) -
        dotProduct (E (D i).label) (W.mulVec (E (D i).lastToken)) := by
  have hcard : 0 < ((labelPosSet (D i)).card : ℝ) :=
    Nat.cast_pos.mpr (hD.labelPosSet_nonempty i).card_pos
  have hnum : (∑ t ∈ labelPosSet (D i), Real.exp (attnLogits E W (D i) t)) =
      ((labelPosSet (D i)).card : ℝ) *
        Real.exp (dotProduct (E (D i).label) (W.mulVec (E (D i).lastToken))) := by
    rw [Finset.sum_congr rfl fun t ht ↦ by rw [attnLogits_def, mem_labelPosSet.mp ht]]
    simp [nsmul_eq_mul]
  rw [logLoss_def, hc.cyclicSampleScore_eq_div_sum_exp, hnum,
    Real.log_div (mul_pos hcard (Real.exp_pos _)).ne'
      (Finset.sum_exp_pos (hD.sccPosSet_nonempty i) _).ne',
    Real.log_mul hcard.ne' (Real.exp_pos _).ne', Real.log_exp, ← Finset.logSumExp_def]; ring
private lemma logLoss_cyclicSampleScore_convex_step (hc : IsAlignedHead E c) (hD : IsRealizable D)
    (W₁ W₂ : Matrix (Fin d) (Fin d) ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (i : Fin n) : logLoss (cyclicSampleScore E c D (a • W₁ + b • W₂) i) ≤
      a * logLoss (cyclicSampleScore E c D W₁ i) +
        b * logLoss (cyclicSampleScore E c D W₂ i) := by
  simp only [hc.logLoss_cyclicSampleScore_eq_logSumExp hD, attnLogits_smul_add]
  have hdot_lin : dotProduct (E (D i).label) ((a • W₁ + b • W₂).mulVec (E (D i).lastToken)) =
      a * dotProduct (E (D i).label) (W₁.mulVec (E (D i).lastToken)) +
        b * dotProduct (E (D i).label) (W₂.mulVec (E (D i).lastToken)) := by
    simp [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul]
  have hlse := (Finset.convexOn_univ_logSumExp (hD.sccPosSet_nonempty i)).2 trivial trivial ha hb
    hab (x := attnLogits E W₁ (D i)) (y := attnLogits E W₂ (D i))
  simp only [smul_eq_mul] at hlse
  have hconst : (a + b) * Real.log ((labelPosSet (D i)).card : ℝ) =
      Real.log ((labelPosSet (D i)).card : ℝ) := by rw [hab, one_mul]
  rw [hdot_lin]; linarith
/-- Global convexity of `cyclicLogErmRisk` under aligned heads and realizable datasets. -/
theorem convexOn_cyclicLogErmRisk (hc : IsAlignedHead E c) (hD : IsRealizable D) :
    ConvexOn ℝ Set.univ (cyclicLogErmRisk E c D) := by
  refine ⟨convex_univ, fun W₁ _ W₂ _ a b ha hb hab ↦ ?_⟩
  simp only [cyclicLogErmRisk, cyclicErmRisk_def, smul_eq_mul]
  have hrhs : a * ((n : ℝ)⁻¹ * ∑ i ∈ cyclicSampleSet D, logLoss (cyclicSampleScore E c D W₁ i)) +
      b * ((n : ℝ)⁻¹ * ∑ i ∈ cyclicSampleSet D, logLoss (cyclicSampleScore E c D W₂ i)) =
        (n : ℝ)⁻¹ * ∑ i ∈ cyclicSampleSet D, (a * logLoss (cyclicSampleScore E c D W₁ i) +
          b * logLoss (cyclicSampleScore E c D W₂ i)) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
  rw [hrhs]; exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ ↦ logLoss_cyclicSampleScore_convex_step hc hD W₁ W₂ ha hb hab i)
    (by positivity)
/-- Strict convexity of `cyclicLogErmRisk` restricted to `cyclicSubspace E D`. -/
theorem strictConvexOn_cyclicSubspace_cyclicLogErmRisk (hc : IsAlignedHead E c)
    (hD : IsRealizable D) : StrictConvexOn ℝ
      (cyclicSubspace E D : Set (Matrix (Fin d) (Fin d) ℝ)) (cyclicLogErmRisk E c D) := by
  refine ⟨(cyclicSubspace E D).convex, fun W₁ hW₁ W₂ hW₂ hne a b ha hb hab ↦ ?_⟩
  have hle := (convexOn_cyclicLogErmRisk hc hD).2 trivial trivial ha.le hb.le hab (x := W₁)
    (y := W₂)
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hnot_orth : W₁ - W₂ ∉ (cyclicSubspace E D)ᗮ := fun horth ↦ hne <| sub_eq_zero.mp <|
    (Submodule.mem_bot ℝ).mp <| by
      rw [← Submodule.inf_orthogonal_eq_bot (cyclicSubspace E D)]
      exact ⟨(cyclicSubspace E D).sub_mem hW₁ hW₂, horth⟩
  rw [mem_orthogonal_cyclicSubspace_iff] at hnot_orth; push Not at hnot_orth
  obtain ⟨k, y, x, hscc, hpair_ne⟩ := hnot_orth
  obtain ⟨z, ⟨_, i_pos, _, _, _, _⟩, _⟩ := (Relation.ReflTransGen.cases_head_iff.mp
    (Digraph.toSCC_eq_iff.mp hscc.2).1).resolve_left hscc.1
  have hn_pos : 0 < (n : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr i_pos.pos)
  have hsum_eq : ∑ i ∈ cyclicSampleSet D,
      logLoss (cyclicSampleScore E c D (a • W₁ + b • W₂) i) =
        ∑ i ∈ cyclicSampleSet D, (a * logLoss (cyclicSampleScore E c D W₁ i) +
          b * logLoss (cyclicSampleScore E c D W₂ i)) := by
    simp only [cyclicLogErmRisk, cyclicErmRisk_def, smul_eq_mul] at heq
    refine mul_left_cancel₀ hn_pos.ne' ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; linarith
  have hall := (Finset.sum_eq_sum_iff_of_le fun i _ ↦
    logLoss_cyclicSampleScore_convex_step hc hD W₁ W₂ ha.le hb.le hab i).mp hsum_eq
  have hsample_zero {i : Fin n} (hi : i ∈ cyclicSampleSet D) {t₁ t₂ : Fin (D i).len}
      (ht₁ : t₁ ∈ sccPosSet D i) (ht₂ : t₂ ∈ sccPosSet D i) :
      dotProduct (E ((D i).tokens t₁) - E ((D i).tokens t₂))
        ((W₁ - W₂).mulVec (E (D i).lastToken)) = 0 := by
    have hi_eq := hall i hi
    simp only [hc.logLoss_cyclicSampleScore_eq_logSumExp hD, attnLogits_smul_add] at hi_eq
    have hdot_lin : dotProduct (E (D i).label) ((a • W₁ + b • W₂).mulVec (E (D i).lastToken)) =
        a * dotProduct (E (D i).label) (W₁.mulVec (E (D i).lastToken)) +
          b * dotProduct (E (D i).label) (W₂.mulVec (E (D i).lastToken)) := by
      simp [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul]
    have hconst : (a + b) * Real.log ((labelPosSet (D i)).card : ℝ) =
        Real.log ((labelPosSet (D i)).card : ℝ) := by rw [hab, one_mul]
    rw [hdot_lin] at hi_eq
    have hlse_eq : (sccPosSet D i).logSumExp (a • attnLogits E W₁ (D i) +
        b • attnLogits E W₂ (D i)) = a * (sccPosSet D i).logSumExp (attnLogits E W₁ (D i)) +
          b * (sccPosSet D i).logSumExp (attnLogits E W₂ (D i)) := by linarith
    have hdiff := (logSumExp_affine_le_and_eq_iff (hD.sccPosSet_nonempty i)
      (attnLogits E W₁ (D i)) (attnLogits E W₂ (D i)) ha hb hab).2 hlse_eq t₁ ht₁ t₂ ht₂
    have hcalc : dotProduct (E ((D i).tokens t₁) - E ((D i).tokens t₂))
        ((W₁ - W₂).mulVec (E (D i).lastToken)) =
          (attnLogits E W₁ (D i) t₁ - attnLogits E W₂ (D i) t₁) -
            (attnLogits E W₁ (D i) t₂ - attnLogits E W₂ (D i) t₂) := by
      simp only [attnLogits_def, sub_dotProduct, Matrix.sub_mulVec, dotProduct_sub]; ring
    rw [hcalc, hdiff, sub_self]
  let C : (tpg D k).SCC := (tpg D k).toSCC y
  have hyC : y ∈ C.carrier := rfl; have hxC : x ∈ C.carrier := hscc.2.symm
  have hedge {u v : C.carrier} (huv : ((tpg D k).induce C.carrier).Adj u v) :
      ⟪tokenPairMat E u.1 v.1 k, W₁ - W₂⟫_ℝ = 0 := by
    obtain ⟨huv_ne, i, hlast, hlbl, t₂, ht₂_tok⟩ := Digraph.induce_adj.mp huv
    obtain ⟨t₁, ht₁_tok⟩ := hD i
    have ht₁_scc := labelPosSet_subset_sccPosSet D i (mem_labelPosSet.mpr ht₁_tok)
    have ht₂_scc : t₂ ∈ sccPosSet D i := by
      rw [mem_sccPosSet, hlast, ht₂_tok, hlbl]; exact v.2.trans u.2.symm
    have ht₂_nonlbl : t₂ ∉ labelPosSet (D i) := by
      rw [mem_labelPosSet, ht₂_tok, hlbl]; exact huv_ne.symm
    have hi_cyc : i ∈ cyclicSampleSet D :=
      mem_cyclicSampleSet.mpr ⟨t₂, Finset.mem_sdiff.mpr ⟨ht₂_scc, ht₂_nonlbl⟩⟩
    have hz := hsample_zero hi_cyc ht₁_scc ht₂_scc
    rwa [ht₁_tok, hlbl, ht₂_tok, hlast, ← inner_tokenPairMat_left] at hz
  have hwalk : ∀ {w : C.carrier}, ReflTransGen ((tpg D k).induce C.carrier).Adj ⟨y, hyC⟩ w →
      ⟪tokenPairMat E y w.1 k, W₁ - W₂⟫_ℝ = 0 := by
    intro w hpath; induction hpath with
    | refl => simp
    | @tail u v _ huv ih =>
      rw [← tokenPairMat_add_tokenPairMat E y u.1 v.1 k, inner_add_left, ih, hedge huv, add_zero]
  have hzero := hwalk (Digraph.isStronglyConnected_induce_scc C ⟨y, hyC⟩ ⟨x, hxC⟩)
  rw [inner_tokenPairMat_left] at hzero; exact hpair_ne hzero
/-- Under aligned heads and realizable datasets, `cyclicSolSet E c logLoss D` contains at most one
minimizer. -/
theorem subsingleton_cyclicSolSet_logLoss (hc : IsAlignedHead E c) (hD : IsRealizable D) :
    (cyclicSolSet E c logLoss D).Subsingleton := by
  intro W₁ hW₁ W₂ hW₂; by_contra hne
  have hmid_mem : (2 : ℝ)⁻¹ • W₁ + (2 : ℝ)⁻¹ • W₂ ∈ cyclicSubspace E D :=
    (cyclicSubspace E D).add_mem ((cyclicSubspace E D).smul_mem _ hW₁.1)
      ((cyclicSubspace E D).smul_mem _ hW₂.1)
  have hstrict := (strictConvexOn_cyclicSubspace_cyclicLogErmRisk hc hD).2 hW₁.1 hW₂.1 hne
    (by positivity : (0 : ℝ) < 2⁻¹) (by positivity : (0 : ℝ) < 2⁻¹) (by norm_num)
  simp only [smul_eq_mul] at hstrict; linarith [hW₁.2 _ hmid_mem, hW₂.2 _ hW₁.1]
end CyclicConvexity
end Papers.arxiv_2403_08081
