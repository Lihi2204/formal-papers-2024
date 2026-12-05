module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Pascal Gollin, Kevin Hendrey, Hao Huang,
   Tony Huynh, Bojan Mohar, Sang-il Oum, Ningyuan Yang, Wei-Hsuan Yu, Xuding Zhu, "Sharing tea
   on a graph", arXiv:2405.15353, https://arxiv.org/abs/2405.15353v2. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: J. Pascal Gollin, Kevin Hendrey, Hao Huang,
Tony Huynh, Bojan Mohar, Sang-il Oum, Ningyuan Yang, Wei-Hsuan Yu, and Xuding Zhu,
"Sharing tea on a graph", arXiv:2405.15353 (v2), https://arxiv.org/abs/2405.15353v2.
Original paper copyright (c) 2025 the authors, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2405_15353/README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Topology.Instances.ENNReal.Lemmas

import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Weight Distributions, Sharing Moves, and Edge-Sharing Approximation

Foundational definitions and approximation theory for tea-sharing (and edge-sharing) dynamics on
arbitrary simple graphs `G : SimpleGraph V` (finite or infinite), formalizing the framework of
J. P. Gollin, K. Hendrey, H. Huang, T. Huynh, B. Mohar, S. Oum, N. Yang, W.-H. Yu, and X. Zhu,
*Sharing tea on a graph* (`arXiv:2405.15353v2`).

All declarations live in `namespace Papers.arxiv_2405_15353

open SimpleGraph`.

## Main declarations

- **Weight distributions, indicators, and weight sums**:
  - `setIndicatorWeight`: indicator weight distribution
    $\mathds{1}_S : V \to \mathbb{R}_{\ge 0}$ of a vertex subset $S \subseteq V$.
  - `unitWeight`: unit weight distribution
    $\mathds{1}_{\{r\}} : V \to \mathbb{R}_{\ge 0}$ supported at a single vertex $r \in V$.
  - `finsetWeight`: finite-subset weight sum
    $w(S) = \sum_{x \in S} w(x) \in \mathbb{R}_{\ge 0}$.
  - `setWeightENNReal`, `totalWeightENNReal`: extended nonnegative weight
    sums $w(S), w(G) \in [0, \infty]$ valid unconditionally on finite and infinite graphs.
  - `setWeightReal`: real-valued finite-support subset weight sum
    $\sum_{x \in S} w(x) \in \mathbb{R}$, with `continuous_setWeightReal`.
- **Sharing sets and sharing moves**:
  - `IsSharingSet`, `SharingMove`: finite nonempty vertex subsets inducing
    a connected subgraph of `G`.
  - `shareOn`, `shareOnReal`: the averaging operator replacing values on a
    finite nonempty subset `T` by their arithmetic mean and leaving values outside `T` unchanged,
    together with idempotence, subset idempotence, fixed-point characterization, total-weight
    conservation, linearity, and sup-norm nonexpansiveness.
- **Move sequences, reachability, and edge-reachability**:
  - `applyMoves`, `applyMovesReal`: sequential application of a finite list
    of sharing moves.
  - `IsSharingStep`, `IsShareReachable`, `shareReachableSet`:
    reachability via finite sequences of sharing moves.
  - `IsEdgeSharingStep`, `IsEdgeShareReachable`, `edgeShareReachableSet`:
    reachability via finite sequences of edge-sharing moves.

## Source correspondence

- `arXivVersion2.tex`:
  - §1 Introduction (`lines 277–292`, `lines 307–308`): weight distributions, $\mathds{1}_S$,
    $\mathds{1}_{\{r\}}$, sharing moves, edge-sharing moves, reachability, and edge-sharing
    approximation of sharing moves.
  - §3 The multiple source approach (`\label{eq:wstarreach}`, `lines 420–435`):
    `Papers.arxiv_2405_15353.maxEdgeWeight`, `Papers.arxiv_2405_15353.maxWeight`,
    `Papers.arxiv_2405_15353.maxEdgeWeightENNReal_eq_maxWeightENNReal`,
    `Papers.arxiv_2405_15353.maxEdgeWeight_eq_maxWeight`.
  - §4 Optimal sequences (`line 867`): `Papers.arxiv_2405_15353.IsOptimalSeq`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped NNReal ENNReal

namespace Papers.arxiv_2405_15353

open SimpleGraph

/-! ### 1. Weight Distributions, Indicators, and Sums -/

section Weights

variable {V : Type*}

/-- The indicator weight distribution $\mathds{1}_S : V \to \mathbb{R}_{\ge 0}$ assigning weight `1`
to vertices in `S` and `0` outside `S`. -/
noncomputable def setIndicatorWeight (S : Set V) : V → ℝ≥0 := S.indicator 1

lemma setIndicatorWeight_def (S : Set V) : setIndicatorWeight S = S.indicator 1 := rfl

@[simp, grind =]
lemma setIndicatorWeight_apply_of_mem {S : Set V} {v : V} (hv : v ∈ S) :
    setIndicatorWeight S v = 1 := Set.indicator_of_mem hv 1

@[simp, grind =]
lemma setIndicatorWeight_apply_of_notMem {S : Set V} {v : V} (hv : v ∉ S) :
    setIndicatorWeight S v = 0 := Set.indicator_of_notMem hv 1

@[simp]
lemma setIndicatorWeight_empty : setIndicatorWeight (∅ : Set V) = 0 := by
  ext x; simp [setIndicatorWeight]

@[simp]
lemma setIndicatorWeight_univ : setIndicatorWeight (Set.univ : Set V) = 1 := by
  ext x; simp [setIndicatorWeight]

lemma coe_setIndicatorWeight_apply (S : Set V) (v : V) :
    ((setIndicatorWeight S v : ℝ≥0) : ℝ) = S.indicator (1 : V → ℝ) v := by
  by_cases hv : v ∈ S <;> simp [hv]

lemma setIndicatorWeight_le_one (S : Set V) (v : V) : setIndicatorWeight S v ≤ 1 := by
  by_cases hv : v ∈ S <;> simp [hv]

/-- The unit weight distribution $\mathds{1}_{\{r\}} : V \to \mathbb{R}_{\ge 0}$ placing one unit
of weight at `r` and `0` at every other vertex. -/
noncomputable def unitWeight (r : V) : V → ℝ≥0 := setIndicatorWeight {r}

lemma unitWeight_def (r : V) : unitWeight r = setIndicatorWeight {r} := rfl
lemma unitWeight_eq_setIndicatorWeight (r : V) : unitWeight r = setIndicatorWeight {r} := rfl
@[simp, grind =] lemma unitWeight_self (r : V) : unitWeight r r = 1 := by simp [unitWeight]
@[simp, grind =] lemma unitWeight_of_ne {r v : V} (h : v ≠ r) : unitWeight r v = 0 := by
  simp [unitWeight, h]
lemma unitWeight_of_ne' {r v : V} (h : r ≠ v) : unitWeight r v = 0 := unitWeight_of_ne h.symm
lemma coe_unitWeight_apply (r v : V) :
    ((unitWeight r v : ℝ≥0) : ℝ) = ({r} : Set V).indicator (1 : V → ℝ) v :=
  coe_setIndicatorWeight_apply {r} v
lemma unitWeight_le_one (r v : V) : unitWeight r v ≤ 1 := setIndicatorWeight_le_one {r} v

/-- The total weight $w(S) = \sum_{x \in S} w(x) \in \mathbb{R}_{\ge 0}$ on a finite vertex subset
`S : Finset V`. -/
def finsetWeight (w : V → ℝ≥0) (S : Finset V) : ℝ≥0 := ∑ x ∈ S, w x

lemma finsetWeight_def (w : V → ℝ≥0) (S : Finset V) : finsetWeight w S = ∑ x ∈ S, w x := rfl
@[simp, grind =] lemma finsetWeight_empty (w : V → ℝ≥0) : finsetWeight w ∅ = 0 := Finset.sum_empty
@[simp, grind =] lemma finsetWeight_singleton (w : V → ℝ≥0) (x : V) : finsetWeight w {x} = w x :=
  Finset.sum_singleton w x
@[simp] lemma finsetWeight_cons (w : V → ℝ≥0) (x : V) (S : Finset V) (hx : x ∉ S) :
    finsetWeight w (S.cons x hx) = w x + finsetWeight w S := Finset.sum_cons hx
@[simp] lemma finsetWeight_insert [DecidableEq V] {w : V → ℝ≥0} {x : V} {S : Finset V}
    (hx : x ∉ S) : finsetWeight w (insert x S) = w x + finsetWeight w S := Finset.sum_insert hx
lemma finsetWeight_union_inter [DecidableEq V] (w : V → ℝ≥0) (S₁ S₂ : Finset V) :
    finsetWeight w (S₁ ∪ S₂) + finsetWeight w (S₁ ∩ S₂) =
      finsetWeight w S₁ + finsetWeight w S₂ := Finset.sum_union_inter
lemma finsetWeight_union_disjoint [DecidableEq V] {w : V → ℝ≥0} {S₁ S₂ : Finset V}
    (h : Disjoint S₁ S₂) :
    finsetWeight w (S₁ ∪ S₂) = finsetWeight w S₁ + finsetWeight w S₂ := Finset.sum_union h

lemma finsetWeight_sdiff_add_finsetWeight_inter [DecidableEq V] (w : V → ℝ≥0) (S T : Finset V) :
    finsetWeight w (S \ T) + finsetWeight w (S ∩ T) = finsetWeight w S := by
  rw [finsetWeight, finsetWeight, finsetWeight,
    ← Finset.sum_union (Finset.disjoint_sdiff_inter S T), Finset.sdiff_union_inter]

@[simp, norm_cast] lemma coe_finsetWeight (w : V → ℝ≥0) (S : Finset V) :
    ((finsetWeight w S : ℝ≥0) : ℝ) = ∑ x ∈ S, (w x : ℝ) := by simp [finsetWeight]
@[simp, norm_cast] lemma ennreal_coe_finsetWeight (w : V → ℝ≥0) (S : Finset V) :
    ((finsetWeight w S : ℝ≥0) : ℝ≥0∞) = ∑ x ∈ S, (w x : ℝ≥0∞) := by simp [finsetWeight]
@[simp] lemma finsetWeight_zero (S : Finset V) : finsetWeight (0 : V → ℝ≥0) S = 0 := by
  simp [finsetWeight]
lemma finsetWeight_add (w₁ w₂ : V → ℝ≥0) (S : Finset V) :
    finsetWeight (w₁ + w₂) S = finsetWeight w₁ S + finsetWeight w₂ S := Finset.sum_add_distrib
lemma finsetWeight_smul (c : ℝ≥0) (w : V → ℝ≥0) (S : Finset V) :
    finsetWeight (c • w) S = c * finsetWeight w S := by simp [finsetWeight, Finset.mul_sum]
lemma finsetWeight_mono {w₁ w₂ : V → ℝ≥0} (h : ∀ x, w₁ x ≤ w₂ x) (S : Finset V) :
    finsetWeight w₁ S ≤ finsetWeight w₂ S := Finset.sum_le_sum fun x _ ↦ h x
lemma finsetWeight_subset {w : V → ℝ≥0} {S₁ S₂ : Finset V} (h : S₁ ⊆ S₂) :
    finsetWeight w S₁ ≤ finsetWeight w S₂ := Finset.sum_le_sum_of_subset h
lemma le_finsetWeight_of_mem (w : V → ℝ≥0) {S : Finset V} {x : V} (hx : x ∈ S) :
    w x ≤ finsetWeight w S := Finset.single_le_sum (fun _ _ ↦ zero_le) hx

@[simp]
lemma finsetWeight_unitWeight_of_mem {r : V} {S : Finset V} (hr : r ∈ S) :
    finsetWeight (unitWeight r) S = 1 := by
  classical
  rw [finsetWeight, Finset.sum_eq_single r]
  · simp
  · exact fun x _ hxr ↦ unitWeight_of_ne hxr
  · exact fun hr' ↦ False.elim (hr' hr)

@[simp]
lemma finsetWeight_unitWeight_of_notMem {r : V} {S : Finset V} (hr : r ∉ S) :
    finsetWeight (unitWeight r) S = 0 := by
  rw [finsetWeight]
  exact Finset.sum_eq_zero fun x hx ↦ unitWeight_of_ne fun hxr ↦ hr (hxr ▸ hx)

lemma finsetWeight_unitWeight [DecidableEq V] (r : V) (S : Finset V) :
    finsetWeight (unitWeight r) S = if r ∈ S then 1 else 0 := by
  split_ifs with hr
  · exact finsetWeight_unitWeight_of_mem hr
  · exact finsetWeight_unitWeight_of_notMem hr

@[simp]
lemma finsetWeight_setIndicatorWeight_self (S : Finset V) :
    finsetWeight (setIndicatorWeight (S : Set V)) S = S.card := by
  rw [finsetWeight, Finset.sum_congr rfl fun x hx ↦
    setIndicatorWeight_apply_of_mem (Finset.mem_coe.mpr hx)]
  simp

/-- Extended nonnegative weight sum $\sum_{x \in S} w(x) \in [0, \infty]$ over an arbitrary subset
`S : Set V`. -/
noncomputable def setWeightENNReal (w : V → ℝ≥0) (S : Set V) : ℝ≥0∞ := ∑' x : S, (w x : ℝ≥0∞)

lemma setWeightENNReal_def (w : V → ℝ≥0) (S : Set V) :
    setWeightENNReal w S = ∑' x : S, (w x : ℝ≥0∞) := rfl

/-- Total graph weight $w(G) = \sum_{x \in V} w(x) \in [0, \infty]$, well-defined on both finite
and infinite graphs without summability side-conditions. -/
noncomputable def totalWeightENNReal (w : V → ℝ≥0) : ℝ≥0∞ := ∑' x : V, (w x : ℝ≥0∞)

lemma totalWeightENNReal_def (w : V → ℝ≥0) : totalWeightENNReal w = ∑' x : V, (w x : ℝ≥0∞) := rfl

@[simp]
lemma setWeightENNReal_empty (w : V → ℝ≥0) : setWeightENNReal w ∅ = 0 := by simp [setWeightENNReal]

@[simp]
lemma setWeightENNReal_univ (w : V → ℝ≥0) :
    setWeightENNReal w Set.univ = totalWeightENNReal w :=
  (Equiv.Set.univ V).tsum_eq fun x ↦ (w x : ℝ≥0∞)

@[simp]
lemma setWeightENNReal_coe_finset (w : V → ℝ≥0) (S : Finset V) :
    setWeightENNReal w (S : Set V) = (finsetWeight w S : ℝ≥0∞) := by
  rw [setWeightENNReal, tsum_subtype (S : Set V) fun x ↦ (w x : ℝ≥0∞), tsum_eq_sum (s := S),
    ennreal_coe_finsetWeight]
  · exact Finset.sum_congr rfl fun _ hx ↦ Set.indicator_of_mem (Finset.mem_coe.mpr hx) _
  · exact fun _ hx ↦ Set.indicator_of_notMem (Finset.mem_coe.not.mpr hx) _

lemma totalWeightENNReal_fintype [Fintype V] (w : V → ℝ≥0) :
    totalWeightENNReal w = (finsetWeight w Finset.univ : ℝ≥0∞) := by
  rw [totalWeightENNReal, tsum_fintype, ennreal_coe_finsetWeight]

lemma totalWeightENNReal_ne_top_of_finite [Finite V] (w : V → ℝ≥0) :
    totalWeightENNReal w ≠ ⊤ := by
  let _ := Fintype.ofFinite V
  rw [totalWeightENNReal_fintype]
  exact ENNReal.coe_ne_top

@[simp] lemma totalWeightENNReal_zero : totalWeightENNReal (0 : V → ℝ≥0) = 0 := by
  simp [totalWeightENNReal]
@[simp] lemma totalWeightENNReal_eq_zero_iff {w : V → ℝ≥0} : totalWeightENNReal w = 0 ↔ w = 0 := by
  rw [totalWeightENNReal, tsum_eq_zero_iff, funext_iff]; simp
@[simp] lemma totalWeightENNReal_smul (c : ℝ≥0) (w : V → ℝ≥0) :
    totalWeightENNReal (c • w) = (c : ℝ≥0∞) * totalWeightENNReal w := by
  simp [totalWeightENNReal, ENNReal.tsum_mul_left]
@[simp] lemma totalWeightENNReal_add (w₁ w₂ : V → ℝ≥0) :
    totalWeightENNReal (w₁ + w₂) = totalWeightENNReal w₁ + totalWeightENNReal w₂ := by
  simp [totalWeightENNReal, tsum_add]

@[simp]
lemma totalWeightENNReal_unitWeight (r : V) : totalWeightENNReal (unitWeight r) = 1 := by
  rw [totalWeightENNReal, tsum_eq_single r]
  · simp
  · intro x hxr; simp [unitWeight_of_ne hxr]

@[simp]
lemma totalWeightENNReal_setIndicatorWeight_finset (S : Finset V) :
    totalWeightENNReal (setIndicatorWeight (S : Set V)) = S.card := by
  rw [totalWeightENNReal, tsum_eq_sum (s := S)]
  · have h1 : ∀ x ∈ S, ((setIndicatorWeight (S : Set V) x : ℝ≥0) : ℝ≥0∞) = 1 :=
      fun x hx ↦ by simp [setIndicatorWeight_apply_of_mem (Finset.mem_coe.mpr hx)]
    rw [Finset.sum_congr rfl h1]; simp
  · intro x hx
    simp [setIndicatorWeight_apply_of_notMem (Finset.mem_coe.not.mpr hx)]

lemma setWeightENNReal_eq_tsum_indicator (w : V → ℝ≥0) (S : Set V) :
    setWeightENNReal w S = ∑' x : V, S.indicator (fun y ↦ (w y : ℝ≥0∞)) x :=
  tsum_subtype S fun y ↦ (w y : ℝ≥0∞)

lemma setWeightENNReal_le_totalWeightENNReal (w : V → ℝ≥0) (S : Set V) :
    setWeightENNReal w S ≤ totalWeightENNReal w := by
  rw [setWeightENNReal_eq_tsum_indicator, totalWeightENNReal]
  refine tsum_le_tsum fun x ↦ ?_
  by_cases hx : x ∈ S <;> simp [hx]

lemma finsetWeight_le_totalWeightENNReal (w : V → ℝ≥0) (S : Finset V) :
    (finsetWeight w S : ℝ≥0∞) ≤ totalWeightENNReal w := by
  rw [← setWeightENNReal_coe_finset]
  exact setWeightENNReal_le_totalWeightENNReal w S

lemma le_totalWeightENNReal (w : V → ℝ≥0) (v : V) : (w v : ℝ≥0∞) ≤ totalWeightENNReal w := by
  simpa using finsetWeight_le_totalWeightENNReal w {v}

/-- Real-valued subset weight sum $\sum_{x \in S} w(x) \in \mathbb{R}$ defined via `finsum`, equal
to the exact finite sum whenever `S` or the support of `w` in `S` is finite. -/
noncomputable def setWeightReal (w : V → ℝ≥0) (S : Set V) : ℝ := ∑ᶠ x ∈ S, (w x : ℝ)

lemma setWeightReal_def (w : V → ℝ≥0) (S : Set V) : setWeightReal w S = ∑ᶠ x ∈ S, (w x : ℝ) := rfl
@[simp] lemma setWeightReal_empty (w : V → ℝ≥0) : setWeightReal w ∅ = 0 := by simp [setWeightReal]
@[simp] lemma setWeightReal_coe_finset (w : V → ℝ≥0) (S : Finset V) :
    setWeightReal w (S : Set V) = (finsetWeight w S : ℝ) := by
  rw [setWeightReal, finsum_mem_coe_finset, coe_finsetWeight]
lemma setWeightReal_of_finite {S : Set V} (hS : S.Finite) (w : V → ℝ≥0) :
    setWeightReal w S = (finsetWeight w hS.toFinset : ℝ) := by
  rw [setWeightReal, finsum_mem_eq_finite_toFinset_sum _ hS, coe_finsetWeight]

lemma setWeightReal_fintype [Fintype V] (w : V → ℝ≥0) (S : Set V) :
    setWeightReal w S = ∑ x : V, S.indicator (fun y ↦ (w y : ℝ)) x := by
  classical
  rw [setWeightReal_of_finite S.toFinite, coe_finsetWeight, ← Finset.sum_indicator_subset _
    (Finset.subset_univ S.toFinite.toFinset)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x ∈ S <;> simp [hx]

lemma setWeightReal_nonneg (w : V → ℝ≥0) (S : Set V) : 0 ≤ setWeightReal w S := by
  rw [setWeightReal, finsum_mem_def]
  by_cases h : (Function.support (S.indicator fun x ↦ (w x : ℝ))).Finite
  · rw [finsum_eq_sum _ h]
    refine Finset.sum_nonneg fun x _ ↦ ?_
    by_cases hx : x ∈ S <;> simp [hx]
  · rw [finsum_of_infinite_support h]

private lemma continuous_finset_sum_real {ι X : Type*} [TopologicalSpace X]
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x : X ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a t ha ih =>
    have heq : (fun x : X ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- On a finite vertex type `V`, the subset weight functional `w ↦ setWeightReal w S` is continuous
with respect to the product topology on `V → ℝ≥0`. -/
theorem continuous_setWeightReal [Finite V] (S : Set V) :
    Continuous (fun w : V → ℝ≥0 ↦ setWeightReal w S) := by
  let _ := Fintype.ofFinite V
  have hfun : (fun w : V → ℝ≥0 ↦ setWeightReal w S) =
      fun w ↦ ∑ x : V, S.indicator (fun y ↦ (w y : ℝ)) x :=
    funext fun w ↦ setWeightReal_fintype w S
  rw [hfun]
  refine continuous_finset_sum_real Finset.univ fun x _ ↦ ?_
  by_cases hx : x ∈ S
  · simp_rw [Set.indicator_of_mem hx]
    exact Continuous.comp NNReal.continuous_coe (continuous_apply x)
  · simp_rw [Set.indicator_of_notMem hx]
    exact continuous_const

end Weights

/-! ### 2. Sharing Sets and Sharing Moves -/

section SharingMoves

variable {V : Type*}

/-- A subset `T : Set V` is a sharing set in `G` if `T` is finite, nonempty, and induces a
connected subgraph of `G`. -/
def IsSharingSet (G : SimpleGraph V) (T : Set V) : Prop :=
  T.Finite ∧ T.Nonempty ∧ Connected (G.induce T)

@[grind =]
lemma isSharingSet_iff {G : SimpleGraph V} {T : Set V} :
    IsSharingSet G T ↔ T.Finite ∧ T.Nonempty ∧ Connected (G.induce T) := Iff.rfl

lemma isSharingSet_def (G : SimpleGraph V) (T : Set V) :
    IsSharingSet G T ↔ T.Finite ∧ T.Nonempty ∧ Connected (G.induce T) := Iff.rfl

lemma IsSharingSet.finite {G : SimpleGraph V} {T : Set V} (h : IsSharingSet G T) : T.Finite := h.1
lemma IsSharingSet.nonempty {G : SimpleGraph V} {T : Set V} (h : IsSharingSet G T) :
    T.Nonempty := h.2.1
lemma IsSharingSet.connected {G : SimpleGraph V} {T : Set V} (h : IsSharingSet G T) :
    Connected (G.induce T) := h.2.2
lemma IsSharingSet.ncard_pos {G : SimpleGraph V} {T : Set V} (h : IsSharingSet G T) :
    0 < T.ncard := Set.ncard_pos h.finite |>.mpr h.nonempty
@[simp] lemma not_isSharingSet_empty (G : SimpleGraph V) : ¬ IsSharingSet G ∅ := by
  simp [IsSharingSet]

@[simp]
lemma isSharingSet_singleton (G : SimpleGraph V) (x : V) : IsSharingSet G {x} := by
  refine ⟨Set.finite_singleton x, Set.singleton_nonempty x, ?_⟩
  exact (connected_iff_exists_forall_reachable (G := G.induce {x})).mpr
    ⟨⟨x, rfl⟩, fun ⟨y, hy⟩ ↦ by cases hy; exact Reachable.refl _⟩

@[simp]
lemma isSharingSet_coe_finset (G : SimpleGraph V) (T : Finset V) :
    IsSharingSet G (T : Set V) ↔ T.Nonempty ∧ Connected (G.induce (T : Set V)) := by
  simp [IsSharingSet, T.finite_toSet]

/-- The two endpoints `{x, y}` of an edge `G.Adj x y` form a sharing set of `G`. -/
theorem isSharingSet_pair {G : SimpleGraph V} {x y : V} (h : G.Adj x y) :
    IsSharingSet G {x, y} := by
  refine ⟨(Set.finite_singleton y).insert x, ⟨x, by simp⟩, ?_⟩
  refine (connected_iff_exists_forall_reachable (G := G.induce {x, y})).mpr ⟨⟨x, by simp⟩, ?_⟩
  rintro ⟨z, hz⟩
  rcases Set.mem_insert_iff.mp hz with rfl | hz'
  · exact Reachable.refl _
  · rw [Set.mem_singleton_iff] at hz'
    subst hz'
    exact Adj.reachable (by simpa [induce_adj] using h)

/-- The vertex support of any walk `p : G.Walk u v` forms a sharing set of `G`. -/
theorem isSharingSet_support {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    IsSharingSet G {x | x ∈ p.support} := by
  classical
  have hfin : ({x | x ∈ p.support} : Set V).Finite := by
    convert p.support.toFinset.finite_toSet using 1
    ext x; simp
  refine ⟨hfin, ⟨u, p.start_mem_support⟩, ?_⟩
  refine (connected_iff_exists_forall_reachable (G := G.induce {x | x ∈ p.support})).mpr
    ⟨⟨u, p.start_mem_support⟩, ?_⟩
  rintro ⟨z, hz⟩
  exact ((p.takeUntil z hz).induce {x | x ∈ p.support}
    fun y hy ↦ p.support_takeUntil_subset_support hz hy).reachable

/-- A sharing move on a simple graph `G` is a finite nonempty subset `T : Set V` inducing a
connected subgraph of `G`. -/
def SharingMove (G : SimpleGraph V) : Type _ := { T : Set V // IsSharingSet G T }

/-- Two sharing moves are equal when their underlying vertex subsets coincide. -/
@[ext] theorem SharingMove.ext {G : SimpleGraph V} {T₁ T₂ : SharingMove G} (h : T₁.1 = T₂.1) :
    T₁ = T₂ := Subtype.ext h
lemma SharingMove.isSharingSet {G : SimpleGraph V} (T : SharingMove G) : IsSharingSet G T.1 := T.2
lemma SharingMove.finite {G : SimpleGraph V} (T : SharingMove G) : T.1.Finite := T.2.finite
lemma SharingMove.nonempty {G : SimpleGraph V} (T : SharingMove G) : T.1.Nonempty := T.2.nonempty
lemma SharingMove.connected {G : SimpleGraph V} (T : SharingMove G) :
    Connected (G.induce T.1) := T.2.connected
lemma SharingMove.ncard_pos {G : SimpleGraph V} (T : SharingMove G) : 0 < T.1.ncard := T.2.ncard_pos

/-- On a finite vertex type `V`, a graph `G` has only finitely many sharing moves. -/
instance SharingMove.instFinite [Finite V] (G : SimpleGraph V) : Finite (SharingMove G) :=
  Subtype.finite

/-- On a countable vertex type `V`, a graph `G` has only countably many sharing moves. -/
instance SharingMove.instCountable [Countable V] (G : SimpleGraph V) :
    Countable (SharingMove G) := by
  classical
  refine Function.Injective.countable (f := fun T : SharingMove G ↦ T.finite.toFinset)
    fun T₁ T₂ h ↦
      SharingMove.ext (T₁.finite.coe_toFinset.symm.trans
        ((congr_arg (fun S : Finset V ↦ (S : Set V)) h).trans T₂.finite.coe_toFinset))

/-- Real-valued averaging operator on a subset `T : Set V`: when `T` is finite and nonempty,
replaces values on `T` by `(∑ᶠ x ∈ T, c x) / T.ncard` and leaves values outside `T` unchanged;
otherwise returns `c` unchanged. -/
noncomputable def shareOnReal (T : Set V) (c : V → ℝ) : V → ℝ := by
  classical
  exact if T.Finite ∧ T.Nonempty then
    fun v ↦ if v ∈ T then (∑ᶠ x ∈ T, c x) / (T.ncard : ℝ) else c v
  else c

lemma shareOnReal_def (T : Set V) (c : V → ℝ) [Decidable (T.Finite ∧ T.Nonempty)]
    [∀ v, Decidable (v ∈ T)] :
    shareOnReal T c = if T.Finite ∧ T.Nonempty then
      fun v ↦ if v ∈ T then (∑ᶠ x ∈ T, c x) / (T.ncard : ℝ) else c v
    else c := by unfold shareOnReal; congr!

/-- Weight-sharing operator on a subset `T : Set V`: when `T` is finite and nonempty, replaces
weights on `T` by `(∑ᶠ x ∈ T, w x) / T.ncard` and leaves weights outside `T` unchanged; otherwise
returns `w` unchanged. -/
noncomputable def shareOn (T : Set V) (w : V → ℝ≥0) : V → ℝ≥0 := by
  classical
  exact if T.Finite ∧ T.Nonempty then
    fun v ↦ if v ∈ T then (∑ᶠ x ∈ T, w x) / (T.ncard : ℝ≥0) else w v
  else w

lemma shareOn_def (T : Set V) (w : V → ℝ≥0) [Decidable (T.Finite ∧ T.Nonempty)]
    [∀ v, Decidable (v ∈ T)] :
    shareOn T w = if T.Finite ∧ T.Nonempty then
      fun v ↦ if v ∈ T then (∑ᶠ x ∈ T, w x) / (T.ncard : ℝ≥0) else w v
    else w := by unfold shareOn; congr!

private lemma shareOnReal_of_not_finite {T : Set V} (hT : ¬ T.Finite) (c : V → ℝ) :
    shareOnReal T c = c := by
  unfold shareOnReal; split_ifs with h; exacts [False.elim (hT h.1), rfl]

private lemma shareOn_of_not_finite {T : Set V} (hT : ¬ T.Finite) (w : V → ℝ≥0) :
    shareOn T w = w := by
  unfold shareOn; split_ifs with h; exacts [False.elim (hT h.1), rfl]

@[simp]
lemma shareOnReal_apply_of_notMem {T : Set V} (c : V → ℝ) {v : V} (hv : v ∉ T) :
    shareOnReal T c v = c v := by
  unfold shareOnReal; split_ifs <;> simp_all

@[simp]
lemma shareOn_apply_of_notMem {T : Set V} (w : V → ℝ≥0) {v : V} (hv : v ∉ T) :
    shareOn T w v = w v := by
  unfold shareOn; split_ifs <;> simp_all

lemma shareOnReal_apply_of_mem {T : Set V} (hT : T.Finite) (c : V → ℝ) {v : V} (hv : v ∈ T) :
    shareOnReal T c v = (∑ x ∈ hT.toFinset, c x) / (hT.toFinset.card : ℝ) := by
  have hne : T.Nonempty := ⟨v, hv⟩
  unfold shareOnReal
  split_ifs with h
  · simp [hv, finsum_mem_eq_finite_toFinset_sum _ hT, Set.ncard_eq_toFinset_card T hT]
  · exact False.elim (h ⟨hT, hne⟩)

lemma shareOn_apply_of_mem {T : Set V} (hT : T.Finite) (w : V → ℝ≥0) {v : V} (hv : v ∈ T) :
    shareOn T w v = (∑ x ∈ hT.toFinset, w x) / (hT.toFinset.card : ℝ≥0) := by
  have hne : T.Nonempty := ⟨v, hv⟩
  unfold shareOn
  split_ifs with h
  · simp [hv, finsum_mem_eq_finite_toFinset_sum _ hT, Set.ncard_eq_toFinset_card T hT]
  · exact False.elim (h ⟨hT, hne⟩)

@[simp, norm_cast]
lemma coe_shareOn_apply (T : Set V) (w : V → ℝ≥0) (v : V) :
    ((shareOn T w v : ℝ≥0) : ℝ) = shareOnReal T (fun x ↦ (w x : ℝ)) v := by
  by_cases hT : T.Finite
  · by_cases hv : v ∈ T
    · rw [shareOn_apply_of_mem hT w hv, shareOnReal_apply_of_mem hT _ hv]
      push_cast; rfl
    · simp [hv]
  · rw [shareOn_of_not_finite hT, shareOnReal_of_not_finite hT]

@[simp] lemma shareOnReal_coe_finset_apply_of_mem {T : Finset V} (c : V → ℝ) {v : V} (hv : v ∈ T) :
    shareOnReal (T : Set V) c v = (∑ x ∈ T, c x) / (T.card : ℝ) := by
  rw [shareOnReal_apply_of_mem T.finite_toSet c (Finset.mem_coe.mpr hv)]; simp
lemma shareOnReal_coe_finset_apply_of_notMem {T : Finset V} (c : V → ℝ) {v : V}
    (hv : v ∉ T) : shareOnReal (T : Set V) c v = c v :=
  shareOnReal_apply_of_notMem c (Finset.mem_coe.not.mpr hv)
@[simp] lemma shareOn_coe_finset_apply_of_mem {T : Finset V} (w : V → ℝ≥0) {v : V} (hv : v ∈ T) :
    shareOn (T : Set V) w v = finsetWeight w T / (T.card : ℝ≥0) := by
  rw [shareOn_apply_of_mem T.finite_toSet w (Finset.mem_coe.mpr hv), finsetWeight]; simp
lemma shareOn_coe_finset_apply_of_notMem {T : Finset V} (w : V → ℝ≥0) {v : V}
    (hv : v ∉ T) : shareOn (T : Set V) w v = w v :=
  shareOn_apply_of_notMem w (Finset.mem_coe.not.mpr hv)

@[simp] lemma shareOnReal_empty (c : V → ℝ) : shareOnReal ∅ c = c := by ext v; simp
@[simp] lemma shareOn_empty (w : V → ℝ≥0) : shareOn ∅ w = w := by ext v; simp

@[simp]
lemma shareOnReal_singleton (x : V) (c : V → ℝ) : shareOnReal {x} c = c := by
  ext v; rw [← Finset.coe_singleton]
  by_cases hv : v ∈ ({x} : Finset V)
  · rw [shareOnReal_coe_finset_apply_of_mem c hv]; rw [Finset.mem_singleton] at hv; subst hv; simp
  · exact shareOnReal_coe_finset_apply_of_notMem c hv

@[simp] lemma shareOn_singleton (x : V) (w : V → ℝ≥0) : shareOn {x} w = w := by ext v; simp

lemma shareOnReal_pair_comm (x y : V) (c : V → ℝ) :
    shareOnReal {x, y} c = shareOnReal {y, x} c := by rw [Set.pair_comm]
lemma shareOn_pair_comm (x y : V) (w : V → ℝ≥0) :
    shareOn {x, y} w = shareOn {y, x} w := by rw [Set.pair_comm]

lemma shareOnReal_pair_left {x y : V} (hxy : x ≠ y) (c : V → ℝ) :
    shareOnReal {x, y} c x = (c x + c y) / 2 := by
  classical
  have hcoe : ({x, y} : Set V) = (({x, y} : Finset V) : Set V) := by simp
  rw [hcoe, shareOnReal_coe_finset_apply_of_mem c (by simp), Finset.sum_pair hxy,
    Finset.card_pair hxy]
  norm_num
lemma shareOnReal_pair_right {x y : V} (hxy : x ≠ y) (c : V → ℝ) :
    shareOnReal {x, y} c y = (c x + c y) / 2 := by
  rw [shareOnReal_pair_comm, shareOnReal_pair_left hxy.symm, add_comm]
lemma shareOnReal_pair_of_ne {x y z : V} (hzx : z ≠ x) (hzy : z ≠ y) (c : V → ℝ) :
    shareOnReal {x, y} c z = c z := shareOnReal_apply_of_notMem c (by simp [hzx, hzy])

lemma shareOn_pair_left {x y : V} (hxy : x ≠ y) (w : V → ℝ≥0) :
    shareOn {x, y} w x = (w x + w y) / 2 := NNReal.eq (by simp [shareOnReal_pair_left hxy])
lemma shareOn_pair_right {x y : V} (hxy : x ≠ y) (w : V → ℝ≥0) :
    shareOn {x, y} w y = (w x + w y) / 2 := NNReal.eq (by simp [shareOnReal_pair_right hxy])
lemma shareOn_pair_of_ne {x y z : V} (hzx : z ≠ x) (hzy : z ≠ y) (w : V → ℝ≥0) :
    shareOn {x, y} w z = w z := shareOn_apply_of_notMem w (by simp [hzx, hzy])

lemma shareOnReal_subset_self {T' T : Set V} (hT : T.Finite) (hsub : T' ⊆ T) (c : V → ℝ) :
    shareOnReal T' (shareOnReal T c) = shareOnReal T c := by
  have hT' : T'.Finite := hT.subset hsub
  ext v
  by_cases hv : v ∈ T'
  · have hvT : v ∈ T := hsub hv
    rw [shareOnReal_apply_of_mem hT' _ hv]
    have hconst : ∀ x ∈ hT'.toFinset, shareOnReal T c x = shareOnReal T c v := fun x hx ↦ by
      rw [shareOnReal_apply_of_mem hT c (hsub (hT'.mem_toFinset.mp hx)),
        shareOnReal_apply_of_mem hT c hvT]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hcard : (hT'.toFinset.card : ℝ) ≠ 0 := by
      exact_mod_cast (Finset.card_pos.mpr ⟨v, hT'.mem_toFinset.mpr hv⟩).ne'
    exact mul_div_cancel_left₀ _ hcard
  · exact shareOnReal_apply_of_notMem _ hv

/-- Subset idempotence: sharing on a subset `T' ⊆ T` immediately after sharing on a finite set `T`
leaves the distribution unchanged. -/
theorem shareOn_subset_self {T' T : Set V} (hT : T.Finite) (hsub : T' ⊆ T) (w : V → ℝ≥0) :
    shareOn T' (shareOn T w) = shareOn T w := by
  ext v
  have hcoe : (fun x ↦ (shareOn T w x : ℝ)) = shareOnReal T (fun x ↦ (w x : ℝ)) :=
    funext fun x ↦ coe_shareOn_apply T w x
  rw [coe_shareOn_apply, hcoe, shareOnReal_subset_self hT hsub, coe_shareOn_apply]

@[simp]
lemma shareOnReal_idem (T : Set V) (c : V → ℝ) :
    shareOnReal T (shareOnReal T c) = shareOnReal T c := by
  by_cases hT : T.Finite
  · exact shareOnReal_subset_self hT Set.Subset.rfl c
  · rw [shareOnReal_of_not_finite hT, shareOnReal_of_not_finite hT]

@[simp]
lemma shareOn_idem (T : Set V) (w : V → ℝ≥0) : shareOn T (shareOn T w) = shareOn T w := by
  ext v
  have hcoe : (fun x ↦ (shareOn T w x : ℝ)) = shareOnReal T (fun x ↦ (w x : ℝ)) :=
    funext fun x ↦ coe_shareOn_apply T w x
  rw [coe_shareOn_apply, hcoe, shareOnReal_idem, coe_shareOn_apply]

/-- Fixed-point characterization of `shareOnReal` on a finite set `T`: `shareOnReal T c = c` holds
if and only if `c` is constant on `T`. -/
theorem shareOnReal_eq_self_iff {T : Set V} (hT : T.Finite) (c : V → ℝ) :
    shareOnReal T c = c ↔ ∀ x ∈ T, ∀ y ∈ T, c x = c y := by
  constructor
  · intro h x hx y hy
    rw [← congr_fun h x, ← congr_fun h y,
      shareOnReal_apply_of_mem hT c hx, shareOnReal_apply_of_mem hT c hy]
  · intro h
    ext v
    by_cases hv : v ∈ T
    · rw [shareOnReal_apply_of_mem hT c hv]
      have hconst : ∀ x ∈ hT.toFinset, c x = c v := fun x hx ↦ h x (hT.mem_toFinset.mp hx) v hv
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      have hcard : (hT.toFinset.card : ℝ) ≠ 0 := by
        exact_mod_cast (Finset.card_pos.mpr ⟨v, hT.mem_toFinset.mpr hv⟩).ne'
      exact mul_div_cancel_left₀ _ hcard
    · exact shareOnReal_apply_of_notMem c hv

/-- Fixed-point characterization of `shareOn` on a finite set `T`: `shareOn T w = w` holds if and
only if `w` is constant on `T`. -/
theorem shareOn_eq_self_iff {T : Set V} (hT : T.Finite) (w : V → ℝ≥0) :
    shareOn T w = w ↔ ∀ x ∈ T, ∀ y ∈ T, w x = w y := by
  have h1 : shareOn T w = w ↔ shareOnReal T (fun x ↦ (w x : ℝ)) = fun x ↦ (w x : ℝ) := by
    simp [funext_iff, ← NNReal.coe_inj]
  rw [h1, shareOnReal_eq_self_iff hT]
  simp [NNReal.coe_inj]

lemma shareOnReal_add (T : Set V) (c₁ c₂ : V → ℝ) :
    shareOnReal T (c₁ + c₂) = shareOnReal T c₁ + shareOnReal T c₂ := by
  by_cases hT : T.Finite
  · ext v
    by_cases hv : v ∈ T
    · simp only [Pi.add_apply, shareOnReal_apply_of_mem hT _ hv, Finset.sum_add_distrib, add_div]
    · simp [hv]
  · rw [shareOnReal_of_not_finite hT, shareOnReal_of_not_finite hT, shareOnReal_of_not_finite hT]

lemma shareOnReal_smul (T : Set V) (a : ℝ) (c : V → ℝ) :
    shareOnReal T (a • c) = a • shareOnReal T c := by
  by_cases hT : T.Finite
  · ext v
    by_cases hv : v ∈ T
    · simp only [Pi.smul_apply, smul_eq_mul, shareOnReal_apply_of_mem hT _ hv,
        ← Finset.mul_sum, mul_div_assoc]
    · simp [hv]
  · rw [shareOnReal_of_not_finite hT, shareOnReal_of_not_finite hT]

@[simp]
lemma shareOnReal_const (T : Set V) (a : ℝ) : shareOnReal T (fun _ ↦ a) = fun _ ↦ a := by
  by_cases hT : T.Finite
  · exact (shareOnReal_eq_self_iff hT (fun _ ↦ a)).mpr fun _ _ _ _ ↦ rfl
  · exact shareOnReal_of_not_finite hT _

lemma shareOn_add (T : Set V) (w₁ w₂ : V → ℝ≥0) :
    shareOn T (w₁ + w₂) = shareOn T w₁ + shareOn T w₂ := by
  ext v
  simp only [Pi.add_apply, NNReal.coe_add, coe_shareOn_apply]
  exact congr_fun (shareOnReal_add T (fun x ↦ (w₁ x : ℝ)) (fun x ↦ (w₂ x : ℝ))) v

lemma shareOn_smul (T : Set V) (a : ℝ≥0) (w : V → ℝ≥0) :
    shareOn T (a • w) = a • shareOn T w := by
  ext v
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, coe_shareOn_apply]
  exact congr_fun (shareOnReal_smul T (a : ℝ) (fun x ↦ (w x : ℝ))) v

@[simp]
lemma shareOn_const (T : Set V) (a : ℝ≥0) : shareOn T (fun _ ↦ a) = fun _ ↦ a := by
  ext v; simp

/-- Sup-norm nonexpansiveness of `shareOnReal`: if `|c₁ x - c₂ x| ≤ M` for all `x`, then
`|shareOnReal T c₁ v - shareOnReal T c₂ v| ≤ M` for all `v`. -/
theorem abs_shareOnReal_sub_le {T : Set V} {c₁ c₂ : V → ℝ} {M : ℝ}
    (h : ∀ x : V, |c₁ x - c₂ x| ≤ M) (v : V) :
    |shareOnReal T c₁ v - shareOnReal T c₂ v| ≤ M := by
  by_cases hT : T.Finite
  · by_cases hv : v ∈ T
    · rw [shareOnReal_apply_of_mem hT c₁ hv, shareOnReal_apply_of_mem hT c₂ hv, ← sub_div,
        ← Finset.sum_sub_distrib]
      have hpos : (0 : ℝ) < (hT.toFinset.card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr ⟨v, hT.mem_toFinset.mpr hv⟩
      rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
      calc |∑ x ∈ hT.toFinset, (c₁ x - c₂ x)|
          ≤ ∑ x ∈ hT.toFinset, |c₁ x - c₂ x| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _x ∈ hT.toFinset, M := Finset.sum_le_sum fun x _ ↦ h x
        _ = M * (hT.toFinset.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    · simpa [hv] using h v
  · rw [shareOnReal_of_not_finite hT, shareOnReal_of_not_finite hT]
    exact h v

lemma shareOn_le_of_forall_le {T : Set V} {w : V → ℝ≥0} {B : ℝ≥0} (h : ∀ x : V, w x ≤ B) (v : V) :
    shareOn T w v ≤ B := by
  by_cases hT : T.Finite
  · by_cases hv : v ∈ T
    · rw [shareOn_apply_of_mem hT w hv]
      have hpos : (0 : ℝ≥0) < (hT.toFinset.card : ℝ≥0) := by
        exact_mod_cast Finset.card_pos.mpr ⟨v, hT.mem_toFinset.mpr hv⟩
      rw [div_le_iff₀ hpos]
      calc ∑ x ∈ hT.toFinset, w x
          ≤ ∑ _x ∈ hT.toFinset, B := Finset.sum_le_sum fun x _ ↦ h x
        _ = B * (hT.toFinset.card : ℝ≥0) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    · simpa [hv] using h v
  · rw [shareOn_of_not_finite hT]
    exact h v

@[simp]
lemma finsetWeight_shareOn_self (T : Finset V) (w : V → ℝ≥0) :
    finsetWeight (shareOn (T : Set V) w) T = finsetWeight w T := by
  rcases T.eq_empty_or_nonempty with rfl | hne
  · simp
  · rw [finsetWeight, Finset.sum_congr rfl fun _ hx ↦ shareOn_coe_finset_apply_of_mem w hx,
      Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hcard : (T.card : ℝ≥0) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hne).ne'
    exact div_mul_cancel₀ _ hcard

lemma finsetWeight_shareOn_subset {T S : Finset V} (hsub : (T : Set V) ⊆ (S : Set V))
    (w : V → ℝ≥0) :
    finsetWeight (shareOn (T : Set V) w) S = finsetWeight w S := by
  classical
  have hTS : S ∩ T = T := Finset.inter_eq_right.mpr (Finset.coe_subset.mp hsub)
  rw [← finsetWeight_sdiff_add_finsetWeight_inter _ S T,
    ← finsetWeight_sdiff_add_finsetWeight_inter w S T, hTS, finsetWeight_shareOn_self]
  congr 1
  exact Finset.sum_congr rfl fun _ hx ↦
    shareOn_coe_finset_apply_of_notMem w (Finset.mem_sdiff.mp hx).2

lemma finsetWeight_shareOn_disjoint {T S : Finset V} (hdisj : Disjoint T S) (w : V → ℝ≥0) :
    finsetWeight (shareOn (T : Set V) w) S = finsetWeight w S :=
  Finset.sum_congr rfl fun _ hx ↦
    shareOn_coe_finset_apply_of_notMem w (Finset.disjoint_right.mp hdisj hx)

/-- Conservation of total graph weight under `shareOn` on any subset `T : Set V`. -/
@[simp]
theorem totalWeightENNReal_shareOn (T : Set V) (w : V → ℝ≥0) :
    totalWeightENNReal (shareOn T w) = totalWeightENNReal w := by
  classical
  by_cases hT : T.Finite
  · let F : Finset V := hT.toFinset
    have hsplit : ∀ u : V → ℝ≥0, totalWeightENNReal u =
        (finsetWeight u F : ℝ≥0∞) + ∑' x : V, (F : Set V)ᶜ.indicator (fun y ↦ (u y : ℝ≥0∞)) x := by
      intro u
      have hpt : ∀ x : V, (u x : ℝ≥0∞) =
          (F : Set V).indicator (fun y ↦ (u y : ℝ≥0∞)) x +
            (F : Set V)ᶜ.indicator (fun y ↦ (u y : ℝ≥0∞)) x :=
        fun x ↦ (congr_fun (Set.indicator_self_add_compl (F : Set V) fun y ↦ (u y : ℝ≥0∞)) x).symm
      rw [totalWeightENNReal, tsum_congr hpt, tsum_add]
      congr 1
      rw [tsum_eq_sum (s := F), ennreal_coe_finsetWeight]
      · exact Finset.sum_congr rfl fun _ hx ↦ Set.indicator_of_mem (Finset.mem_coe.mpr hx) _
      · exact fun _ hx ↦ Set.indicator_of_notMem (Finset.mem_coe.not.mpr hx) _
    have hFT : (F : Set V) = T := hT.coe_toFinset
    rw [hsplit (shareOn T w), hsplit w, ← hFT, finsetWeight_shareOn_self]
    congr 1
    refine tsum_congr fun x ↦ ?_
    by_cases hx : x ∈ (F : Set V)
    · have hxc : x ∉ (F : Set V)ᶜ := by simp [hx]
      rw [Set.indicator_of_notMem hxc, Set.indicator_of_notMem hxc]
    · have hxc : x ∈ (F : Set V)ᶜ := hx
      rw [Set.indicator_of_mem hxc, Set.indicator_of_mem hxc, shareOn_apply_of_notMem w hx]
  · rw [shareOn_of_not_finite hT]

end SharingMoves

/-! ### 3. Move Sequences, Reachability, and Edge-Reachability -/

section Reachability

variable {V : Type*}

/-- Sequential application of a finite list `ms` of sharing moves of `G` to a weight distribution
`w : V → ℝ≥0`, applied left-to-right. -/
noncomputable def applyMoves (G : SimpleGraph V) (ms : List (SharingMove G)) (w : V → ℝ≥0) :
    V → ℝ≥0 := ms.foldl (fun u T ↦ shareOn T.1 u) w

lemma applyMoves_def (G : SimpleGraph V) (ms : List (SharingMove G)) (w : V → ℝ≥0) :
    applyMoves G ms w = ms.foldl (fun u T ↦ shareOn T.1 u) w := rfl

/-- Sequential application of a finite list `ms` of sharing moves of `G` to a real-valued function
`c : V → ℝ`, applied left-to-right. -/
noncomputable def applyMovesReal (G : SimpleGraph V) (ms : List (SharingMove G)) (c : V → ℝ) :
    V → ℝ := ms.foldl (fun u T ↦ shareOnReal T.1 u) c

lemma applyMovesReal_def (G : SimpleGraph V) (ms : List (SharingMove G)) (c : V → ℝ) :
    applyMovesReal G ms c = ms.foldl (fun u T ↦ shareOnReal T.1 u) c := rfl

@[simp] lemma applyMoves_nil (G : SimpleGraph V) (w : V → ℝ≥0) : applyMoves G [] w = w := rfl
@[simp] lemma applyMoves_cons (G : SimpleGraph V) (T : SharingMove G) (ms : List (SharingMove G))
    (w : V → ℝ≥0) : applyMoves G (T :: ms) w = applyMoves G ms (shareOn T.1 w) := rfl
@[simp] lemma applyMoves_append (G : SimpleGraph V) (ms₁ ms₂ : List (SharingMove G)) (w : V → ℝ≥0) :
    applyMoves G (ms₁ ++ ms₂) w = applyMoves G ms₂ (applyMoves G ms₁ w) := List.foldl_append

@[simp] lemma applyMovesReal_nil (G : SimpleGraph V) (c : V → ℝ) : applyMovesReal G [] c = c := rfl
@[simp] lemma applyMovesReal_cons (G : SimpleGraph V) (T : SharingMove G)
    (ms : List (SharingMove G)) (c : V → ℝ) :
    applyMovesReal G (T :: ms) c = applyMovesReal G ms (shareOnReal T.1 c) := rfl
@[simp] lemma applyMovesReal_append (G : SimpleGraph V) (ms₁ ms₂ : List (SharingMove G))
    (c : V → ℝ) : applyMovesReal G (ms₁ ++ ms₂) c = applyMovesReal G ms₂ (applyMovesReal G ms₁ c) :=
  List.foldl_append

@[simp, norm_cast]
lemma coe_applyMoves_apply (G : SimpleGraph V) (ms : List (SharingMove G)) (w : V → ℝ≥0) (v : V) :
    ((applyMoves G ms w v : ℝ≥0) : ℝ) = applyMovesReal G ms (fun x ↦ (w x : ℝ)) v := by
  induction ms generalizing w with
  | nil => rfl
  | cons T ms ih =>
    rw [applyMoves_cons, applyMovesReal_cons, ih]; congr 1; ext x; exact coe_shareOn_apply T.1 w x

@[simp]
lemma totalWeightENNReal_applyMoves (G : SimpleGraph V) (ms : List (SharingMove G)) (w : V → ℝ≥0) :
    totalWeightENNReal (applyMoves G ms w) = totalWeightENNReal w := by
  induction ms generalizing w with
  | nil => rfl
  | cons T ms ih => rw [applyMoves_cons, ih, totalWeightENNReal_shareOn]

lemma applyMoves_smul (G : SimpleGraph V) (ms : List (SharingMove G)) (a : ℝ≥0) (w : V → ℝ≥0) :
    applyMoves G ms (a • w) = a • applyMoves G ms w := by
  induction ms generalizing w with
  | nil => rfl
  | cons T ms ih => rw [applyMoves_cons, shareOn_smul, ih, applyMoves_cons]
lemma applyMoves_add (G : SimpleGraph V) (ms : List (SharingMove G)) (w₁ w₂ : V → ℝ≥0) :
    applyMoves G ms (w₁ + w₂) = applyMoves G ms w₁ + applyMoves G ms w₂ := by
  induction ms generalizing w₁ w₂ with
  | nil => rfl
  | cons T ms ih => rw [applyMoves_cons, shareOn_add, ih, applyMoves_cons, applyMoves_cons]
@[simp] lemma applyMoves_const (G : SimpleGraph V) (ms : List (SharingMove G)) (a : ℝ≥0) :
    applyMoves G ms (fun _ ↦ a) = fun _ ↦ a := by
  induction ms with
  | nil => rfl
  | cons T ms ih => rw [applyMoves_cons, shareOn_const, ih]

lemma applyMovesReal_smul (G : SimpleGraph V) (ms : List (SharingMove G)) (a : ℝ) (c : V → ℝ) :
    applyMovesReal G ms (a • c) = a • applyMovesReal G ms c := by
  induction ms generalizing c with
  | nil => rfl
  | cons T ms ih => rw [applyMovesReal_cons, shareOnReal_smul, ih, applyMovesReal_cons]
lemma applyMovesReal_add (G : SimpleGraph V) (ms : List (SharingMove G)) (c₁ c₂ : V → ℝ) :
    applyMovesReal G ms (c₁ + c₂) = applyMovesReal G ms c₁ + applyMovesReal G ms c₂ := by
  induction ms generalizing c₁ c₂ with
  | nil => rfl
  | cons T ms ih =>
    rw [applyMovesReal_cons, shareOnReal_add, ih, applyMovesReal_cons, applyMovesReal_cons]
@[simp] lemma applyMovesReal_const (G : SimpleGraph V) (ms : List (SharingMove G)) (a : ℝ) :
    applyMovesReal G ms (fun _ ↦ a) = fun _ ↦ a := by
  induction ms with
  | nil => rfl
  | cons T ms ih => rw [applyMovesReal_cons, shareOnReal_const, ih]

lemma applyMoves_apply_of_forall_notMem {G : SimpleGraph V} {ms : List (SharingMove G)}
    (w : V → ℝ≥0) {v : V} (hv : ∀ T ∈ ms, v ∉ T.1) : applyMoves G ms w v = w v := by
  induction ms generalizing w with
  | nil => rfl
  | cons T ms ih =>
    rw [applyMoves_cons, ih (shareOn T.1 w) fun T' hT' ↦ hv T' (List.mem_cons_of_mem T hT')]
    exact shareOn_apply_of_notMem w (hv T List.mem_cons_self)

lemma applyMoves_le_of_forall_le {G : SimpleGraph V} (ms : List (SharingMove G)) {w : V → ℝ≥0}
    {B : ℝ≥0} (h : ∀ x : V, w x ≤ B) (v : V) : applyMoves G ms w v ≤ B := by
  induction ms generalizing w with
  | nil => exact h v
  | cons T ms ih => exact ih (fun x ↦ shareOn_le_of_forall_le h x)

/-- Single sharing step relation: `w'` is obtained from `w` by a single sharing move on `G`. -/
def IsSharingStep (G : SimpleGraph V) (w w' : V → ℝ≥0) : Prop :=
  ∃ T : SharingMove G, shareOn T.1 w = w'

lemma isSharingStep_def (G : SimpleGraph V) (w w' : V → ℝ≥0) :
    IsSharingStep G w w' ↔ ∃ T : SharingMove G, shareOn T.1 w = w' := Iff.rfl

/-- Share-reachability: `w'` is reachable from `w` via a finite sequence of sharing moves on `G`. -/
def IsShareReachable (G : SimpleGraph V) (w w' : V → ℝ≥0) : Prop :=
  ∃ ms : List (SharingMove G), applyMoves G ms w = w'

lemma isShareReachable_def (G : SimpleGraph V) (w w' : V → ℝ≥0) :
    IsShareReachable G w w' ↔ ∃ ms : List (SharingMove G), applyMoves G ms w = w' := Iff.rfl

@[refl]
lemma IsShareReachable.refl {G : SimpleGraph V} (w : V → ℝ≥0) : IsShareReachable G w w := ⟨[], rfl⟩
@[simp] lemma IsShareReachable.rfl {G : SimpleGraph V} {w : V → ℝ≥0} : IsShareReachable G w w :=
  IsShareReachable.refl w

lemma IsShareReachable.trans {G : SimpleGraph V} {w₁ w₂ w₃ : V → ℝ≥0}
    (h₁ : IsShareReachable G w₁ w₂) (h₂ : IsShareReachable G w₂ w₃) : IsShareReachable G w₁ w₃ := by
  rcases h₁ with ⟨ms₁, rfl⟩; rcases h₂ with ⟨ms₂, rfl⟩
  exact ⟨ms₁ ++ ms₂, applyMoves_append G ms₁ ms₂ w₁⟩

lemma IsSharingStep.isShareReachable {G : SimpleGraph V} {w w' : V → ℝ≥0}
    (h : IsSharingStep G w w') : IsShareReachable G w w' := by
  rcases h with ⟨T, rfl⟩; exact ⟨[T], rfl⟩

/-- `IsShareReachable G` coincides with the reflexive-transitive closure of `IsSharingStep G`. -/
theorem isShareReachable_iff_reflTransGen {G : SimpleGraph V} {w w' : V → ℝ≥0} :
    IsShareReachable G w w' ↔ Relation.ReflTransGen (IsSharingStep G) w w' := by
  constructor
  · rintro ⟨ms, rfl⟩
    induction ms generalizing w with
    | nil => exact Relation.ReflTransGen.refl
    | cons T ms ih => exact Relation.ReflTransGen.head ⟨T, rfl⟩ ih
  · intro h
    induction h with
    | refl => exact IsShareReachable.refl w
    | tail _ hstep ih => exact ih.trans hstep.isShareReachable

lemma IsShareReachable.totalWeightENNReal_eq {G : SimpleGraph V} {w w' : V → ℝ≥0}
    (h : IsShareReachable G w w') : totalWeightENNReal w' = totalWeightENNReal w := by
  rcases h with ⟨ms, rfl⟩; exact totalWeightENNReal_applyMoves G ms w

/-- The set $\mathcal{R}(w)$ of all weight distributions reachable from `w` on `G` by finite
sequences of sharing moves. -/
def shareReachableSet (G : SimpleGraph V) (w : V → ℝ≥0) : Set (V → ℝ≥0) :=
  { w' | IsShareReachable G w w' }

lemma shareReachableSet_def (G : SimpleGraph V) (w : V → ℝ≥0) :
    shareReachableSet G w = { w' | IsShareReachable G w w' } := rfl
@[simp, grind =] lemma mem_shareReachableSet_iff {G : SimpleGraph V} {w w' : V → ℝ≥0} :
    w' ∈ shareReachableSet G w ↔ IsShareReachable G w w' := Iff.rfl
lemma self_mem_shareReachableSet (G : SimpleGraph V) (w : V → ℝ≥0) :
    w ∈ shareReachableSet G w := IsShareReachable.refl w
lemma shareReachableSet_nonempty (G : SimpleGraph V) (w : V → ℝ≥0) :
    (shareReachableSet G w).Nonempty := ⟨w, self_mem_shareReachableSet G w⟩
lemma IsShareReachable.shareReachableSet_subset {G : SimpleGraph V} {w₁ w₂ : V → ℝ≥0}
    (h : IsShareReachable G w₁ w₂) : shareReachableSet G w₂ ⊆ shareReachableSet G w₁ :=
  fun _ hw ↦ h.trans hw

/-- Single edge-sharing step relation: `w'` is obtained from `w` by sharing across an edge
`G.Adj x y`. -/
def IsEdgeSharingStep (G : SimpleGraph V) (w w' : V → ℝ≥0) : Prop :=
  ∃ x y : V, G.Adj x y ∧ shareOn {x, y} w = w'

lemma isEdgeSharingStep_def (G : SimpleGraph V) (w w' : V → ℝ≥0) :
    IsEdgeSharingStep G w w' ↔ ∃ x y : V, G.Adj x y ∧ shareOn {x, y} w = w' := Iff.rfl

/-- Edge-share reachability: `w'` is reachable from `w` via a finite sequence of edge-sharing
moves on `G`. -/
def IsEdgeShareReachable (G : SimpleGraph V) (w w' : V → ℝ≥0) : Prop :=
  Relation.ReflTransGen (IsEdgeSharingStep G) w w'

lemma isEdgeShareReachable_def (G : SimpleGraph V) (w w' : V → ℝ≥0) :
    IsEdgeShareReachable G w w' ↔ Relation.ReflTransGen (IsEdgeSharingStep G) w w' := Iff.rfl
@[refl] lemma IsEdgeShareReachable.refl {G : SimpleGraph V} (w : V → ℝ≥0) :
    IsEdgeShareReachable G w w := Relation.ReflTransGen.refl
@[simp] lemma IsEdgeShareReachable.rfl {G : SimpleGraph V} {w : V → ℝ≥0} :
    IsEdgeShareReachable G w w := Relation.ReflTransGen.refl
lemma IsEdgeShareReachable.trans {G : SimpleGraph V} {w₁ w₂ w₃ : V → ℝ≥0}
    (h₁ : IsEdgeShareReachable G w₁ w₂) (h₂ : IsEdgeShareReachable G w₂ w₃) :
    IsEdgeShareReachable G w₁ w₃ := Relation.ReflTransGen.trans h₁ h₂
lemma IsEdgeSharingStep.isEdgeShareReachable {G : SimpleGraph V} {w w' : V → ℝ≥0}
    (h : IsEdgeSharingStep G w w') : IsEdgeShareReachable G w w' :=
  Relation.ReflTransGen.single h
lemma IsEdgeSharingStep.isSharingStep {G : SimpleGraph V} {w w' : V → ℝ≥0}
    (h : IsEdgeSharingStep G w w') : IsSharingStep G w w' := by
  rcases h with ⟨x, y, hadj, rfl⟩; exact ⟨⟨{x, y}, isSharingSet_pair hadj⟩, rfl⟩
lemma IsEdgeShareReachable.isShareReachable {G : SimpleGraph V} {w w' : V → ℝ≥0}
    (h : IsEdgeShareReachable G w w') : IsShareReachable G w w' := by
  induction h with
  | refl => exact IsShareReachable.refl w
  | tail _ hs ih => exact ih.trans hs.isSharingStep.isShareReachable
lemma IsEdgeShareReachable.totalWeightENNReal_eq {G : SimpleGraph V} {w w' : V → ℝ≥0}
    (h : IsEdgeShareReachable G w w') : totalWeightENNReal w' = totalWeightENNReal w :=
  h.isShareReachable.totalWeightENNReal_eq

/-- The set of all weight distributions reachable from `w` on `G` by finite sequences of
edge-sharing moves. -/
def edgeShareReachableSet (G : SimpleGraph V) (w : V → ℝ≥0) : Set (V → ℝ≥0) :=
  { w' | IsEdgeShareReachable G w w' }

lemma edgeShareReachableSet_def (G : SimpleGraph V) (w : V → ℝ≥0) :
    edgeShareReachableSet G w = { w' | IsEdgeShareReachable G w w' } := rfl
@[simp, grind =] lemma mem_edgeShareReachableSet_iff {G : SimpleGraph V} {w w' : V → ℝ≥0} :
    w' ∈ edgeShareReachableSet G w ↔ IsEdgeShareReachable G w w' := Iff.rfl
lemma self_mem_edgeShareReachableSet (G : SimpleGraph V) (w : V → ℝ≥0) :
    w ∈ edgeShareReachableSet G w := IsEdgeShareReachable.refl w
lemma edgeShareReachableSet_nonempty (G : SimpleGraph V) (w : V → ℝ≥0) :
    (edgeShareReachableSet G w).Nonempty := ⟨w, self_mem_edgeShareReachableSet G w⟩
lemma edgeShareReachableSet_subset_shareReachableSet (G : SimpleGraph V) (w : V → ℝ≥0) :
    edgeShareReachableSet G w ⊆ shareReachableSet G w := fun _ h ↦ h.isShareReachable
lemma IsEdgeShareReachable.edgeShareReachableSet_subset {G : SimpleGraph V} {w₁ w₂ : V → ℝ≥0}
    (h : IsEdgeShareReachable G w₁ w₂) :
    edgeShareReachableSet G w₂ ⊆ edgeShareReachableSet G w₁ := fun _ hw ↦ h.trans hw

end Reachability


end Papers.arxiv_2405_15353
