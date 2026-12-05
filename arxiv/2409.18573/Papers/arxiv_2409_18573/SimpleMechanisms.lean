module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind Rameshwar, Anshoo Tandon, Abhay
   Sharma, "Optimal Tree-Based Mechanisms for Differentially Private Approximate CDFs",
   arXiv:2409.18573, https://arxiv.org/abs/2409.18573, DOI:
   https://doi.org/10.1109/tit.2026.3704677. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_18573.Defs

import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simple Differentially Private Mechanisms for Approximate CDFs

This module formalizes Section III (`simple-mech.tex`) of Rameshwar,
Tandon, and Sharma (`arXiv:2409.18573`) under standard Lean axioms, analyzing two baseline
$\varepsilon$-differentially private mechanisms for estimating the binned approximate cumulative
distribution function $\mathbf{F}(\mathcal{D})$:

1. **DP CDFs via range queries**: the mechanism
   $M_{\overline{\mathbf{c}}}^{\mathrm{Lap}}(\mathcal{D})$ perturbs the first $K - 1$ cumulative
   counts $\overline{c}_j(\mathcal{D})$ with independent $\mathrm{Lap}((K - 1)/\varepsilon)$ noise
   and fixes the $K$-th coordinate to $N$, yielding the unbiased estimator
   $\mathbf{F}^{\mathrm{ind}}(\mathcal{D}) = \frac{1}{N} M_{\overline{\mathbf{c}}}^{\mathrm{Lap}}
   (\mathcal{D})$ with $\varepsilon$-differential privacy and expected squared $\ell_2$-error
   $$E_2(\mathbf{F}^{\mathrm{ind}}; \mathcal{D}) = \frac{2(K - 1)^3}{N^2 \varepsilon^2}.$$
2. **DP CDFs via histogram queries (`\eqref{eq:mchihist}`)**: the mechanism
   $M_{\mathbf{c}}^{\mathrm{Lap}}(\mathcal{D})$ perturbs the first $K - 1$ bin counts
   $c_i(\mathcal{D})$ with independent $\mathrm{Lap}(2/\varepsilon)$ noise; taking prefix sums
   $\overline{M}_{\mathbf{c}}^{\mathrm{Lap}}(\mathcal{D})$ with $K$-th coordinate $N$ and
   normalizing by $1/N$ yields the unbiased estimator $\mathbf{F}^{\mathrm{hist}}(\mathcal{D})$
   with $\varepsilon$-differential privacy and expected squared $\ell_2$-error
   $$E_2(\mathbf{F}^{\mathrm{hist}}; \mathcal{D}) = \frac{4K(K - 1)}{N^2 \varepsilon^2}.$$
3. **Error comparison**: for $K \ge 4$, $N \ge 1$, $\varepsilon > 0$, and datasets in $[a, b)$,
   $E_2(\mathbf{F}^{\mathrm{hist}}; \mathcal{D}) < E_2(\mathbf{F}^{\mathrm{ind}}; \mathcal{D})$.

## Main declarations

- `Papers.arxiv_2409_18573.appendLast`: extends a vector in $\mathbb{R}^{K - 1}$ to
  $\mathbb{R}^K$ by appending a deterministic final coordinate.
- `Papers.arxiv_2409_18573.rangeQueryLaplaceMechanism`,
  `Papers.arxiv_2409_18573.rangeCDFMechanism`: the range-query Laplace mechanism
  $M_{\overline{\mathbf{c}}}^{\mathrm{Lap}}$ and normalized CDF estimator
  $\mathbf{F}^{\mathrm{ind}}$.
- `Papers.arxiv_2409_18573.integral_eval_rangeCDFMechanism`,
  `Papers.arxiv_2409_18573.rangeCDFMechanism_isDifferentiallyPrivate`,
  `Papers.arxiv_2409_18573.sqL2Error_rangeCDFMechanism`: unbiasedness, $\varepsilon$-differential
  privacy, and exact expected squared $\ell_2$-error of $\mathbf{F}^{\mathrm{ind}}$ (Lemma III.1).
- `Papers.arxiv_2409_18573.histLaplaceMechanism`,
  `Papers.arxiv_2409_18573.histCumLaplaceMechanism`,
  `Papers.arxiv_2409_18573.histCDFMechanism`: the histogram Laplace mechanism
  $M_{\mathbf{c}}^{\mathrm{Lap}}$, prefix-sum mechanism
  $\overline{M}_{\mathbf{c}}^{\mathrm{Lap}}$, and normalized CDF estimator
  $\mathbf{F}^{\mathrm{hist}}$.
- `Papers.arxiv_2409_18573.integral_eval_histCDFMechanism`,
  `Papers.arxiv_2409_18573.histCDFMechanism_isDifferentiallyPrivate`,
  `Papers.arxiv_2409_18573.sqL2Error_histCDFMechanism`: unbiasedness, $\varepsilon$-differential
  privacy, and exact expected squared $\ell_2$-error of $\mathbf{F}^{\mathrm{hist}}$ (Lemma III.2).
- `Papers.arxiv_2409_18573.sqL2Error_histCDFMechanism_lt_rangeCDFMechanism`: strict dominance of
  $\mathbf{F}^{\mathrm{hist}}$ over $\mathbf{F}^{\mathrm{ind}}$ for $K \ge 4$.

## Source correspondence

From `simple-mech.tex` (Section III):

- Subsection III-A: `rangeQueryLaplaceMechanism`, `rangeCDFMechanism`,
  `integral_eval_rangeCDFMechanism`, and Lemma `\label{lem:ind}`
  (`rangeCDFMechanism_isDifferentiallyPrivate`, `sqL2Error_rangeCDFMechanism`).
- Subsection III-B: Equation `\eqref{eq:mchihist}`
  (`histLaplaceMechanism`), `histCumLaplaceMechanism`, `histCDFMechanism`,
  `integral_eval_histCDFMechanism`, and Lemma `\label{lem:varhist}`
  (`histCDFMechanism_isDifferentiallyPrivate`, `sqL2Error_histCDFMechanism`).
- Comparison (`simple-mech.tex:59`): `sqL2Error_histCDFMechanism_lt_rangeCDFMechanism`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators ENNReal

namespace Papers.arxiv_2409_18573

/-! ### Extending $(K - 1)$-Vectors to $K$-Vectors -/

section AppendLast

/-- Any index in `Fin K` other than `K - 1` has value strictly less than `K - 1`. -/
lemma lt_pred_of_ne_last {K : ℕ} (hK : 0 < K) (j : Fin K)
    (hj : j ≠ ⟨K - 1, Nat.sub_lt hK zero_lt_one⟩) : j.1 < K - 1 := by
  have hne : j.1 ≠ K - 1 := fun h ↦ hj (Fin.ext h)
  have hlt : j.1 < K := j.2
  omega

/-- Append a deterministic value `v` at index `K - 1` to extend a vector in `ℝ^(K - 1)` to
`ℝ^K` when `0 < K`. -/
@[expose] def appendLast {K : ℕ} (hK : 0 < K) (z : Fin (K - 1) → ℝ) (v : ℝ) : Fin K → ℝ :=
  fun j ↦
    if hj : j = ⟨K - 1, Nat.sub_lt hK zero_lt_one⟩ then v
    else z ⟨j.1, lt_pred_of_ne_last hK j hj⟩

/-- Unfolding formula for `appendLast`. -/
lemma appendLast_def {K : ℕ} (hK : 0 < K) (z : Fin (K - 1) → ℝ) (v : ℝ) :
    appendLast hK z v =
      fun j ↦
        if hj : j = ⟨K - 1, Nat.sub_lt hK zero_lt_one⟩ then v
        else z ⟨j.1, lt_pred_of_ne_last hK j hj⟩ := rfl

/-- Coordinate evaluation of `appendLast`. -/
@[simp]
lemma appendLast_apply {K : ℕ} (hK : 0 < K) (z : Fin (K - 1) → ℝ) (v : ℝ) (j : Fin K) :
    appendLast hK z v j =
      if hj : j = ⟨K - 1, Nat.sub_lt hK zero_lt_one⟩ then v
      else z ⟨j.1, lt_pred_of_ne_last hK j hj⟩ := rfl

private lemma appendLast_castPred {K : ℕ} (hK : 0 < K) (z : Fin (K - 1) → ℝ) (v : ℝ)
    (r : Fin (K - 1)) :
    appendLast hK z v ⟨r.1, Nat.lt_of_lt_of_le r.2 (Nat.sub_le K 1)⟩ = z r := by
  have hne : (⟨r.1, Nat.lt_of_lt_of_le r.2 (Nat.sub_le K 1)⟩ : Fin K) ≠
      ⟨K - 1, Nat.sub_lt hK zero_lt_one⟩ := by
    intro h
    have hval := congr_arg Fin.val h
    dsimp at hval
    let rval := r.1
    have hr : rval < K - 1 := r.2
    change rval = K - 1 at hval
    omega
  rw [appendLast_apply, dite_eq_right]
  intro h
  exact False.elim (hne h)

private lemma appendLast_last {K : ℕ} (hK : 0 < K) (z : Fin (K - 1) → ℝ) (v : ℝ) :
    appendLast hK z v ⟨K - 1, Nat.sub_lt hK zero_lt_one⟩ = v := by
  rw [appendLast_apply, dite_eq_left]
  rfl

private lemma measurable_appendLast {K : ℕ} (hK : 0 < K) (v : ℝ) :
    Measurable (fun z : Fin (K - 1) → ℝ ↦ appendLast hK z v) := by
  refine Measurable.of_eval fun j ↦ ?_
  by_cases hj : j = ⟨K - 1, Nat.sub_lt hK zero_lt_one⟩
  · subst hj
    simp only [appendLast_last]
    exact measurable_const
  · have heq : (fun z : Fin (K - 1) → ℝ ↦ appendLast hK z v j) =
        fun z ↦ z ⟨j.1, lt_pred_of_ne_last hK j hj⟩ := by
      ext z
      rw [appendLast_apply, dite_eq_right]
      intro h
      exact False.elim (hj h)
    rw [heq]
    exact measurable_pi_apply _

private lemma measurable_div_const_pi {K : ℕ} (c : ℝ) :
    Measurable (fun y : Fin K → ℝ ↦ fun j ↦ y j / c) :=
  Measurable.of_eval fun j ↦
    Measurable.div_const (f := fun y : Fin K → ℝ ↦ y j) (measurable_pi_apply j) c

private lemma sum_fin_erase_last {K : ℕ} (hK : 0 < K) (f : Fin K → ℝ) :
    ∑ j : Fin K, f j =
      f ⟨K - 1, Nat.sub_lt hK zero_lt_one⟩ +
        ∑ r : Fin (K - 1), f ⟨r.1, Nat.lt_of_lt_of_le r.2 (Nat.sub_le K 1)⟩ := by
  let jLast : Fin K := ⟨K - 1, Nat.sub_lt hK zero_lt_one⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ jLast)]
  congr 1
  symm
  refine Finset.sum_nbij (fun r : Fin (K - 1) ↦
    (⟨r.1, Nat.lt_of_lt_of_le r.2 (Nat.sub_le K 1)⟩ : Fin K)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro r _
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ _⟩
    intro h
    have hval := congr_arg Fin.val h
    dsimp at hval
    let rval := r.1
    have hr : rval < K - 1 := r.2
    change rval = K - 1 at hval
    omega
  · intro r₁ _ r₂ _ h
    exact Fin.ext (Fin.mk.inj h)
  · intro j hj
    rw [Finset.coe_univ, Set.mem_image]
    rw [Finset.mem_coe, Finset.mem_erase] at hj
    exact ⟨⟨j.1, lt_pred_of_ne_last hK j hj.1⟩, Set.mem_univ _, Fin.ext rfl⟩

private lemma cumCount_pred_diff_le_one {N : ℕ} (a b : ℝ) (K : ℕ) {x x' : Fin N → ℝ}
    (hAdj : AdjacentDatasets x x') (j : Fin K) :
    |cumCount a b K x j - cumCount a b K x' j| ≤ 1 := by
  classical
  rw [adjacentDatasets_iff] at hAdj
  rcases hAdj with ⟨i₀, hEq⟩
  have hcard_sum : ∀ (p : Fin N → Prop) [DecidablePred p],
      ((Finset.univ.filter p).card : ℝ) = ∑ i : Fin N, if p i then (1 : ℝ) else 0 := fun p _ ↦ by
    simp [Finset.sum_boole]
  have hsum_eq : ∀ z : Fin N → ℝ,
      cumCount a b K z j =
        ∑ i : Fin N, (if z i ∈ ⋃ r ∈ Finset.univ.filter (fun r : Fin K ↦ r ≤ j),
          binInterval a b K r then (1 : ℝ) else 0) := by
    intro z
    simp only [cumCount_def, binCount_def, hcard_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hab : a < b
    · by_cases hi : ∃ r : Fin K, r ≤ j ∧ z i ∈ binInterval a b K r
      · rcases hi with ⟨r₀, hr₀, hmem₀⟩
        have hcard : (Finset.univ.filter (fun r : Fin K ↦ r ≤ j)).filter
            (fun r ↦ z i ∈ binInterval a b K r) = {r₀} := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          refine ⟨fun ⟨_, hmem⟩ ↦ ?_, fun h ↦ h ▸ ⟨hr₀, hmem₀⟩⟩
          by_contra hne
          exact Set.disjoint_left.mp (pairwise_disjoint_binInterval hab K hne) hmem hmem₀
        have hunion : z i ∈ ⋃ r ∈ Finset.univ.filter (fun r : Fin K ↦ r ≤ j),
            binInterval a b K r :=
          Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr₀⟩) hmem₀
        have hsum_filt :
            (∑ r ∈ Finset.univ.filter (fun r : Fin K ↦ r ≤ j),
              if z i ∈ binInterval a b K r then (1 : ℝ) else 0) =
            (((Finset.univ.filter (fun r : Fin K ↦ r ≤ j)).filter
              (fun r ↦ z i ∈ binInterval a b K r)).card : ℝ) := by
          simp [Finset.sum_boole]
        rw [hsum_filt, hcard, Finset.card_singleton, Nat.cast_one]
        split_ifs
        rfl
      · have hcard : (Finset.univ.filter (fun r : Fin K ↦ r ≤ j)).filter
            (fun r ↦ z i ∈ binInterval a b K r) = ∅ := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          intro ⟨hr, hmem⟩
          exact hi ⟨r, hr, hmem⟩
        have hunion : z i ∉ ⋃ r ∈ Finset.univ.filter (fun r : Fin K ↦ r ≤ j),
            binInterval a b K r := by
          simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop]
          exact hi
        have hsum_filt :
            (∑ r ∈ Finset.univ.filter (fun r : Fin K ↦ r ≤ j),
              if z i ∈ binInterval a b K r then (1 : ℝ) else 0) =
            (((Finset.univ.filter (fun r : Fin K ↦ r ≤ j)).filter
              (fun r ↦ z i ∈ binInterval a b K r)).card : ℝ) := by
          simp [Finset.sum_boole]
        rw [hsum_filt, hcard, Finset.card_empty, Nat.cast_zero]
        split_ifs
        rfl
    · have hemp : ∀ r : Fin K, binInterval a b K r = ∅ := by
        intro r
        ext y
        simp only [binInterval_def, Set.mem_Ico, Set.mem_empty_iff_false, iff_false,
          not_and, not_lt]
        intro hy
        have hKr : (0 : ℝ) < K := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) r.2)
        have hba : b - a ≤ 0 := sub_nonpos.mpr (not_lt.mp hab)
        have h1 : ((r.1 + 1 : ℕ) : ℝ) * (b - a) / (K : ℝ) ≤ (r.1 : ℝ) * (b - a) / (K : ℝ) := by
          rw [div_le_div_iff_of_pos_right hKr]
          have : (r.1 : ℝ) ≤ ((r.1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ r.1
          nlinarith
        linarith
      simp [hemp]
  rw [hsum_eq x, hsum_eq x', ← Finset.sum_sub_distrib, Finset.sum_eq_single i₀]
  · split_ifs <;> norm_num
  · intro i _ hi
    rw [hEq i hi, sub_self]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ i₀))

end AppendLast

/-! ### DP CDFs via Range Queries (Subsection III-A, Lemma III.1) -/

section RangeQueryMechanism

/-- The range-query Laplace mechanism $M_{\overline{\mathbf{c}}}^{\mathrm{Lap}}(\mathcal{D})$:
for $j < K - 1$, it releases $\overline{c}_j(\mathcal{D}) + Z_j$ with
$Z_j \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{Lap}((K - 1) / \varepsilon)$, and at $j = K - 1$ it
releases $N$ deterministically. -/
@[expose] noncomputable def rangeQueryLaplaceMechanism {N : ℕ} (a b : ℝ) (K : ℕ) (hK : 0 < K)
    (ε : ℝ) (x : Fin N → ℝ) : Measure (Fin K → ℝ) :=
  (laplacePiMeasure
    (fun j : Fin (K - 1) ↦ cumCount a b K x ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le K 1)⟩)
    (((K - 1 : ℕ) : ℝ) / ε)).map
    (fun z ↦ appendLast hK z (N : ℝ))

/-- Unfolding formula for `rangeQueryLaplaceMechanism`. -/
lemma rangeQueryLaplaceMechanism_def {N : ℕ} (a b : ℝ) (K : ℕ) (hK : 0 < K) (ε : ℝ)
    (x : Fin N → ℝ) :
    rangeQueryLaplaceMechanism a b K hK ε x =
      (laplacePiMeasure
        (fun j : Fin (K - 1) ↦ cumCount a b K x ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le K 1)⟩)
        (((K - 1 : ℕ) : ℝ) / ε)).map
        (fun z ↦ appendLast hK z (N : ℝ)) := rfl

/-- Evaluation formula for `rangeQueryLaplaceMechanism`. -/
@[simp]
lemma rangeQueryLaplaceMechanism_apply {N : ℕ} (a b : ℝ) (K : ℕ) (hK : 0 < K) (ε : ℝ)
    (x : Fin N → ℝ) :
    rangeQueryLaplaceMechanism a b K hK ε x =
      (laplacePiMeasure
        (fun j : Fin (K - 1) ↦ cumCount a b K x ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le K 1)⟩)
        (((K - 1 : ℕ) : ℝ) / ε)).map
        (fun z ↦ appendLast hK z (N : ℝ)) := rfl

/-- The range-query approximate CDF mechanism
$\mathbf{F}^{\mathrm{ind}}(\mathcal{D}) = \frac{1}{N} M_{\overline{\mathbf{c}}}^{\mathrm{Lap}}
(\mathcal{D})$. -/
@[expose] noncomputable def rangeCDFMechanism {N : ℕ} (a b : ℝ) (K : ℕ) (hK : 0 < K) (ε : ℝ)
    (x : Fin N → ℝ) : Measure (Fin K → ℝ) :=
  (rangeQueryLaplaceMechanism a b K hK ε x).map (fun y j ↦ y j / (N : ℝ))

/-- Unfolding formula for `rangeCDFMechanism`. -/
lemma rangeCDFMechanism_def {N : ℕ} (a b : ℝ) (K : ℕ) (hK : 0 < K) (ε : ℝ) (x : Fin N → ℝ) :
    rangeCDFMechanism a b K hK ε x =
      (rangeQueryLaplaceMechanism a b K hK ε x).map (fun y j ↦ y j / (N : ℝ)) := rfl

/-- Evaluation formula for `rangeCDFMechanism`. -/
@[simp]
lemma rangeCDFMechanism_apply {N : ℕ} (a b : ℝ) (K : ℕ) (hK : 0 < K) (ε : ℝ) (x : Fin N → ℝ) :
    rangeCDFMechanism a b K hK ε x =
      (rangeQueryLaplaceMechanism a b K hK ε x).map (fun y j ↦ y j / (N : ℝ)) := rfl

private lemma rangeCDFMechanism_eq_map {N : ℕ} (a b : ℝ) (K : ℕ) (hK : 0 < K) (ε : ℝ)
    (x : Fin N → ℝ) :
    rangeCDFMechanism a b K hK ε x =
      (laplacePiMeasure
        (fun j : Fin (K - 1) ↦ cumCount a b K x ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le K 1)⟩)
        (((K - 1 : ℕ) : ℝ) / ε)).map
        (fun z j ↦ appendLast hK z (N : ℝ) j / (N : ℝ)) := by
  rw [rangeCDFMechanism_def, rangeQueryLaplaceMechanism_def,
    Measure.map_map (measurable_div_const_pi (N : ℝ)) (measurable_appendLast hK (N : ℝ))]
  rfl

private lemma integral_eval_laplacePiMeasure {ι : Type*} [Fintype ι] {b : ℝ} (hb : 0 < b)
    (μ : ι → ℝ) (i : ι) :
    ∫ x, x i ∂(laplacePiMeasure μ b) = μ i := by
  have _ : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure (μ i) b) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb (μ i)
  rw [← TauCeti.Probability.integral_id_laplaceMeasure hb (μ i),
    ← laplacePiMeasure_map_eval hb μ i]
  symm
  exact integral_map (measurable_pi_apply i).aemeasurable aestronglyMeasurable_id

/-- Unbiasedness of $\mathbf{F}^{\mathrm{ind}}(\mathcal{D})$: for $N \ge 1$, $a < b$, $K \ge 2$,
$\varepsilon > 0$, and samples in $[a, b)$, each coordinate of $\mathbf{F}^{\mathrm{ind}}(x)$ has
expectation $\mathbf{F}_j(x)$. -/
theorem integral_eval_rangeCDFMechanism {N : ℕ} (hN : 0 < N) {a b : ℝ} (hab : a < b)
    {K : ℕ} (hK : 2 ≤ K) {ε : ℝ} (hε : 0 < ε) {x : Fin N → ℝ} (hx : InInterval a b x)
    (j : Fin K) :
    ∫ y, y j ∂(rangeCDFMechanism a b K (lt_of_lt_of_le (by decide) hK) ε x) =
      approxCDF a b K x j := by
  have hKpos : 0 < K := lt_of_lt_of_le (by decide) hK
  have hb : 0 < ((K - 1 : ℕ) : ℝ) / ε := by
    have : 0 < K - 1 := Nat.sub_pos_of_lt hK
    positivity
  let μ : Fin (K - 1) → ℝ :=
    fun r ↦ cumCount a b K x ⟨r.1, Nat.lt_of_lt_of_le r.2 (Nat.sub_le K 1)⟩
  have hProb : IsProbabilityMeasure (laplacePiMeasure μ (((K - 1 : ℕ) : ℝ) / ε)) :=
    isProbabilityMeasure_laplacePiMeasure hb μ
  have hmeas : Measurable (fun z : Fin (K - 1) → ℝ ↦ fun i : Fin K ↦
      appendLast hKpos z (N : ℝ) i / (N : ℝ)) :=
    (measurable_div_const_pi (N : ℝ)).comp (measurable_appendLast hKpos (N : ℝ))
  rw [rangeCDFMechanism_eq_map,
    integral_map hmeas.aemeasurable (measurable_pi_apply j).aestronglyMeasurable]
  by_cases hj : j = ⟨K - 1, Nat.sub_lt hKpos zero_lt_one⟩
  · subst hj
    simp only [appendLast_last, integral_const, probReal_univ, one_smul]
    rw [div_self (Nat.cast_ne_zero.mpr hN.ne'), approxCDF_last_eq_one hN hab hKpos hx]
  · let r : Fin (K - 1) := ⟨j.1, lt_pred_of_ne_last hKpos j hj⟩
    have hj_eq : j = ⟨r.1, Nat.lt_of_lt_of_le r.2 (Nat.sub_le K 1)⟩ := Fin.ext rfl
    have hev : ∀ z : Fin (K - 1) → ℝ,
        appendLast hKpos z (N : ℝ) j / (N : ℝ) = z r / (N : ℝ) := fun z ↦ by
      rw [hj_eq, appendLast_castPred]
    simp_rw [hev]
    rw [integral_div, integral_eval_laplacePiMeasure hb μ r]
    dsimp [μ, r]
    rw [approxCDF_def]

/-- Privacy of $M_{\overline{\mathbf{c}}}^{\mathrm{Lap}}$: for $K \ge 2$ and $\varepsilon > 0$,
$M_{\overline{\mathbf{c}}}^{\mathrm{Lap}}$ is $(\varepsilon, 0)$-differentially private. -/
theorem rangeQueryLaplaceMechanism_isDifferentiallyPrivate {N : ℕ} (a b : ℝ) {K : ℕ} (hK : 2 ≤ K)
    {ε : ℝ} (hε : 0 < ε) :
    IsDifferentiallyPrivate
      (rangeQueryLaplaceMechanism (N := N) a b K (lt_of_lt_of_le (by decide) hK) ε) ε 0 := by
  have hKpos : 0 < K := lt_of_lt_of_le (by decide) hK
  have hΔ : 0 < ((K - 1 : ℕ) : ℝ) := by
    have : 0 < K - 1 := Nat.sub_pos_of_lt hK
    positivity
  have hbase : IsDifferentiallyPrivate
      (fun x : Fin N → ℝ ↦
        laplacePiMeasure
          (fun j : Fin (K - 1) ↦ cumCount a b K x ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le K 1)⟩)
          (((K - 1 : ℕ) : ℝ) / ε)) ε 0 := by
    refine isDifferentiallyPrivate_laplaceMechanism hΔ hε fun x x' hAdj ↦ ?_
    calc
      ∑ j : Fin (K - 1),
          |cumCount a b K x ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le K 1)⟩ -
            cumCount a b K x' ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le K 1)⟩|
          ≤ ∑ _j : Fin (K - 1), (1 : ℝ) :=
        Finset.sum_le_sum fun j _ ↦ cumCount_pred_diff_le_one a b K hAdj _
      _ = ((K - 1 : ℕ) : ℝ) := by simp
  exact hbase.map (measurable_appendLast hKpos (N : ℝ))

/-- For $K \ge 2$ and $\varepsilon > 0$, the range-query CDF mechanism
$\mathbf{F}^{\mathrm{ind}}$ is $(\varepsilon, 0)$-differentially private. -/
theorem rangeCDFMechanism_isDifferentiallyPrivate {N : ℕ} (a b : ℝ) {K : ℕ} (hK : 2 ≤ K)
    {ε : ℝ} (hε : 0 < ε) :
    IsDifferentiallyPrivate
      (rangeCDFMechanism (N := N) a b K (lt_of_lt_of_le (by decide) hK) ε) ε 0 :=
  (rangeQueryLaplaceMechanism_isDifferentiallyPrivate (N := N) a b hK hε).map
    (measurable_div_const_pi (N : ℝ))

/-- Restriction of `rangeCDFMechanism_isDifferentiallyPrivate` to datasets in $[a, b)^N$. -/
theorem rangeCDFMechanism_isDifferentiallyPrivate_ico {N : ℕ} (a b : ℝ) {K : ℕ} (hK : 2 ≤ K)
    {ε : ℝ} (hε : 0 < ε) :
    IsDifferentiallyPrivate
      (fun x : Fin N → Set.Ico a b ↦
        rangeCDFMechanism a b K (lt_of_lt_of_le (by decide) hK) ε (fun i ↦ (x i).1)) ε 0 := by
  have hDP := rangeCDFMechanism_isDifferentiallyPrivate (N := N) a b hK hε
  rw [isDifferentiallyPrivate_iff] at hDP ⊢
  intro x x' hAdj
  rw [adjacentDatasets_iff] at hAdj
  rcases hAdj with ⟨i₀, hEq⟩
  exact hDP _ _ ((adjacentDatasets_iff _ _).mpr ⟨i₀, fun i hi ↦ congr_arg Subtype.val (hEq i hi)⟩)

/-- Clamped variant of `rangeCDFMechanism_isDifferentiallyPrivate` on $\mathbb{R}^N$. -/
theorem rangeCDFMechanism_clamp_isDifferentiallyPrivate {N : ℕ} (a b : ℝ) {K : ℕ} (hK : 2 ≤ K)
    {ε : ℝ} (hε : 0 < ε) :
    IsDifferentiallyPrivate
      (fun x : Fin N → ℝ ↦
        rangeCDFMechanism a b K (lt_of_lt_of_le (by decide) hK) ε (clampToInterval a b x))
      ε 0 := by
  have hDP := rangeCDFMechanism_isDifferentiallyPrivate (N := N) a b hK hε
  rw [isDifferentiallyPrivate_iff] at hDP ⊢
  intro x x' hAdj
  exact hDP _ _ (adjacentDatasets_clampToInterval a b hAdj)

/-- Exact expected squared $\ell_2$-error of $\mathbf{F}^{\mathrm{ind}}$: for
$N \ge 1$, $a < b$, $K \ge 2$, $\varepsilon > 0$, and samples in $[a, b)$,
$$E_2(\mathbf{F}^{\mathrm{ind}}; \mathcal{D}) = \frac{2(K - 1)^3}{N^2 \varepsilon^2}.$$ -/
theorem sqL2Error_rangeCDFMechanism {N : ℕ} (hN : 0 < N) {a b : ℝ} (hab : a < b)
    {K : ℕ} (hK : 2 ≤ K) {ε : ℝ} (hε : 0 < ε) {x : Fin N → ℝ} (hx : InInterval a b x) :
    sqL2Error (rangeCDFMechanism a b K (lt_of_lt_of_le (by decide) hK) ε) (approxCDF a b K) x =
      2 * ((K - 1 : ℕ) : ℝ) ^ 3 / ((N : ℝ) ^ 2 * ε ^ 2) := by
  have hKpos : 0 < K := lt_of_lt_of_le (by decide) hK
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hεne : ε ≠ 0 := hε.ne'
  have hb : 0 < ((K - 1 : ℕ) : ℝ) / ε := by
    have : 0 < K - 1 := Nat.sub_pos_of_lt hK
    positivity
  let μ : Fin (K - 1) → ℝ :=
    fun r ↦ cumCount a b K x ⟨r.1, Nat.lt_of_lt_of_le r.2 (Nat.sub_le K 1)⟩
  have hmeas : Measurable (fun z : Fin (K - 1) → ℝ ↦ fun i : Fin K ↦
      appendLast hKpos z (N : ℝ) i / (N : ℝ)) :=
    (measurable_div_const_pi (N : ℝ)).comp (measurable_appendLast hKpos (N : ℝ))
  have hmeas_sq : Measurable (fun y : Fin K → ℝ ↦ ∑ i : Fin K, (y i - approxCDF a b K x i) ^ 2) :=
    Finset.measurable_fun_sum _ fun i _ ↦ ((measurable_pi_apply i).sub measurable_const).pow_const 2
  rw [sqL2Error_def, rangeCDFMechanism_eq_map,
    integral_map hmeas.aemeasurable hmeas_sq.aestronglyMeasurable]
  have hint_eq : ∀ z : Fin (K - 1) → ℝ,
      ∑ j : Fin K, (appendLast hKpos z (N : ℝ) j / (N : ℝ) - approxCDF a b K x j) ^ 2 =
        (∑ r : Fin (K - 1), (z r - μ r) ^ 2) / (N : ℝ) ^ 2 := by
    intro z
    rw [sum_fin_erase_last hKpos, appendLast_last, div_self hNne,
      approxCDF_last_eq_one hN hab hKpos hx, sub_self, sq, mul_zero, zero_add, Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [appendLast_castPred, approxCDF_def]
    dsimp [μ]
    ring
  simp_rw [hint_eq]
  rw [integral_div, integral_sum_sq_sub_laplacePiMeasure hb μ, Fintype.card_fin]
  field_simp [hNne, hεne]

end RangeQueryMechanism

/-! ### DP CDFs via Histogram Queries (Subsection III-B, Lemma III.2) -/

section HistogramMechanism

/-- The histogram Laplace mechanism $M_{\mathbf{c}}^{\mathrm{Lap}}(\mathcal{D})$
(`\eqref{eq:mchihist}`): perturbs the first $K - 1$ bin counts $c_i(\mathcal{D})$ with
independent $\mathrm{Lap}(2 / \varepsilon)$ noise. -/
@[expose] noncomputable def histLaplaceMechanism {N : ℕ} (a b : ℝ) (K : ℕ) (ε : ℝ)
    (x : Fin N → ℝ) : Measure (Fin (K - 1) → ℝ) :=
  laplacePiMeasure
    (fun j : Fin (K - 1) ↦ binCount a b K x ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le K 1)⟩)
    (2 / ε)

/-- Unfolding formula for `histLaplaceMechanism`. -/
lemma histLaplaceMechanism_def {N : ℕ} (a b : ℝ) (K : ℕ) (ε : ℝ) (x : Fin N → ℝ) :
    histLaplaceMechanism a b K ε x =
      laplacePiMeasure
        (fun j : Fin (K - 1) ↦ binCount a b K x ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le K 1)⟩)
        (2 / ε) := rfl

/-- Evaluation formula for `histLaplaceMechanism`. -/
@[simp]
lemma histLaplaceMechanism_apply {N : ℕ} (a b : ℝ) (K : ℕ) (ε : ℝ) (x : Fin N → ℝ) :
    histLaplaceMechanism a b K ε x =
      laplacePiMeasure
        (fun j : Fin (K - 1) ↦ binCount a b K x ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le K 1)⟩)
        (2 / ε) := rfl

/-- Prefix sums of a $(K - 1)$-vector extended with deterministic value `v` at index `K - 1`. -/
@[expose] def prefixSumAppend {K : ℕ} (hK : 0 < K) (v : ℝ) (z : Fin (K - 1) → ℝ) : Fin K → ℝ :=
  appendLast hK
    (fun r : Fin (K - 1) ↦ ∑ s ∈ Finset.univ.filter (fun s : Fin (K - 1) ↦ s ≤ r), z s) v

private lemma measurable_prefixSumAppend {K : ℕ} (hK : 0 < K) (v : ℝ) :
    Measurable (prefixSumAppend hK v) := by
  refine (measurable_appendLast hK v).comp ?_
  refine Measurable.of_eval fun r ↦ ?_
  exact Finset.measurable_fun_sum _ fun s _ ↦ measurable_pi_apply s

/-- The cumulative histogram Laplace mechanism
$\overline{M}_{\mathbf{c}}^{\mathrm{Lap}}(\mathcal{D})$: takes prefix sums of
$M_{\mathbf{c}}^{\mathrm{Lap}}(\mathcal{D})$ for indices $i < K - 1$ and sets the $K$-th
coordinate to $N$. -/
@[expose] noncomputable def histCumLaplaceMechanism {N : ℕ} (a b : ℝ) (K : ℕ) (hK : 0 < K)
    (ε : ℝ) (x : Fin N → ℝ) : Measure (Fin K → ℝ) :=
  (histLaplaceMechanism a b K ε x).map
    (fun z ↦ appendLast hK
      (fun r : Fin (K - 1) ↦ ∑ s ∈ Finset.univ.filter (fun s : Fin (K - 1) ↦ s ≤ r), z s)
      (N : ℝ))

/-- Unfolding formula for `histCumLaplaceMechanism`. -/
lemma histCumLaplaceMechanism_def {N : ℕ} (a b : ℝ) (K : ℕ) (hK : 0 < K) (ε : ℝ)
    (x : Fin N → ℝ) :
    histCumLaplaceMechanism a b K hK ε x =
      (histLaplaceMechanism a b K ε x).map
        (fun z ↦ appendLast hK
          (fun r : Fin (K - 1) ↦ ∑ s ∈ Finset.univ.filter (fun s : Fin (K - 1) ↦ s ≤ r), z s)
          (N : ℝ)) := rfl

/-- Evaluation formula for `histCumLaplaceMechanism`. -/
@[simp]
lemma histCumLaplaceMechanism_apply {N : ℕ} (a b : ℝ) (K : ℕ) (hK : 0 < K) (ε : ℝ)
    (x : Fin N → ℝ) :
    histCumLaplaceMechanism a b K hK ε x =
      (histLaplaceMechanism a b K ε x).map
        (fun z ↦ appendLast hK
          (fun r : Fin (K - 1) ↦ ∑ s ∈ Finset.univ.filter (fun s : Fin (K - 1) ↦ s ≤ r), z s)
          (N : ℝ)) := rfl

private lemma histCumLaplaceMechanism_eq_prefixSum {N : ℕ} (a b : ℝ) (K : ℕ) (hK : 0 < K)
    (ε : ℝ) (x : Fin N → ℝ) :
    histCumLaplaceMechanism a b K hK ε x =
      (histLaplaceMechanism a b K ε x).map (prefixSumAppend hK (N : ℝ)) := rfl

/-- The histogram-based approximate CDF mechanism
$\mathbf{F}^{\mathrm{hist}}(\mathcal{D}) = \frac{1}{N} \overline{M}_{\mathbf{c}}^{\mathrm{Lap}}
(\mathcal{D})$. -/
@[expose] noncomputable def histCDFMechanism {N : ℕ} (a b : ℝ) (K : ℕ) (hK : 0 < K) (ε : ℝ)
    (x : Fin N → ℝ) : Measure (Fin K → ℝ) :=
  (histCumLaplaceMechanism a b K hK ε x).map (fun y j ↦ y j / (N : ℝ))

/-- Unfolding formula for `histCDFMechanism`. -/
lemma histCDFMechanism_def {N : ℕ} (a b : ℝ) (K : ℕ) (hK : 0 < K) (ε : ℝ) (x : Fin N → ℝ) :
    histCDFMechanism a b K hK ε x =
      (histCumLaplaceMechanism a b K hK ε x).map (fun y j ↦ y j / (N : ℝ)) := rfl

/-- Evaluation formula for `histCDFMechanism`. -/
@[simp]
lemma histCDFMechanism_apply {N : ℕ} (a b : ℝ) (K : ℕ) (hK : 0 < K) (ε : ℝ) (x : Fin N → ℝ) :
    histCDFMechanism a b K hK ε x =
      (histCumLaplaceMechanism a b K hK ε x).map (fun y j ↦ y j / (N : ℝ)) := rfl

private lemma histCDFMechanism_eq_map {N : ℕ} (a b : ℝ) (K : ℕ) (hK : 0 < K) (ε : ℝ)
    (x : Fin N → ℝ) :
    histCDFMechanism a b K hK ε x =
      (laplacePiMeasure
        (fun j : Fin (K - 1) ↦ binCount a b K x ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le K 1)⟩)
        (2 / ε)).map
        (fun z j ↦ prefixSumAppend hK (N : ℝ) z j / (N : ℝ)) := by
  rw [histCDFMechanism_def, histCumLaplaceMechanism_eq_prefixSum, histLaplaceMechanism_def,
    Measure.map_map (measurable_div_const_pi (N : ℝ)) (measurable_prefixSumAppend hK (N : ℝ))]
  rfl

private lemma cumCount_castPred_eq_sum {N : ℕ} (a b : ℝ) (K : ℕ) (x : Fin N → ℝ)
    (r : Fin (K - 1)) :
    cumCount a b K x ⟨r.1, Nat.lt_of_lt_of_le r.2 (Nat.sub_le K 1)⟩ =
      ∑ s ∈ Finset.univ.filter (fun s : Fin (K - 1) ↦ s ≤ r),
        binCount a b K x ⟨s.1, Nat.lt_of_lt_of_le s.2 (Nat.sub_le K 1)⟩ := by
  rw [cumCount_def]
  symm
  refine Finset.sum_nbij (fun s : Fin (K - 1) ↦
    (⟨s.1, Nat.lt_of_lt_of_le s.2 (Nat.sub_le K 1)⟩ : Fin K)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at hs ⊢
    exact hs
  · intro s₁ _ s₂ _ h
    exact Fin.ext (Fin.mk.inj h)
  · intro j hj
    rw [Finset.mem_coe, Finset.mem_filter] at hj
    rw [Finset.coe_filter, Set.mem_image]
    have hlt : j.1 < K - 1 := Nat.lt_of_le_of_lt hj.2 r.2
    refine ⟨⟨j.1, hlt⟩, ?_, Fin.ext rfl⟩
    simp only [Set.mem_ofPred_eq, Fin.le_def]
    exact ⟨Finset.mem_univ _, hj.2⟩

/-- Unbiasedness of $\mathbf{F}^{\mathrm{hist}}(\mathcal{D})$: for $N \ge 1$, $a < b$, $K \ge 1$,
$\varepsilon > 0$, and samples in $[a, b)$, each coordinate of $\mathbf{F}^{\mathrm{hist}}(x)$ has
expectation $\mathbf{F}_j(x)$. -/
theorem integral_eval_histCDFMechanism {N : ℕ} (hN : 0 < N) {a b : ℝ} (hab : a < b)
    {K : ℕ} (hK : 0 < K) {ε : ℝ} (hε : 0 < ε) {x : Fin N → ℝ} (hx : InInterval a b x)
    (j : Fin K) :
    ∫ y, y j ∂(histCDFMechanism a b K hK ε x) = approxCDF a b K x j := by
  have hb : 0 < 2 / ε := div_pos (by norm_num) hε
  let μ : Fin (K - 1) → ℝ :=
    fun r ↦ binCount a b K x ⟨r.1, Nat.lt_of_lt_of_le r.2 (Nat.sub_le K 1)⟩
  have hProb : IsProbabilityMeasure (laplacePiMeasure μ (2 / ε)) :=
    isProbabilityMeasure_laplacePiMeasure hb μ
  have hmeas : Measurable (fun z : Fin (K - 1) → ℝ ↦ fun i : Fin K ↦
      prefixSumAppend hK (N : ℝ) z i / (N : ℝ)) :=
    (measurable_div_const_pi (N : ℝ)).comp (measurable_prefixSumAppend hK (N : ℝ))
  rw [histCDFMechanism_eq_map,
    integral_map hmeas.aemeasurable (measurable_pi_apply j).aestronglyMeasurable]
  by_cases hj : j = ⟨K - 1, Nat.sub_lt hK zero_lt_one⟩
  · subst hj
    simp only [prefixSumAppend, appendLast_last, integral_const, probReal_univ, one_smul]
    rw [div_self (Nat.cast_ne_zero.mpr hN.ne'), approxCDF_last_eq_one hN hab hK hx]
  · let r : Fin (K - 1) := ⟨j.1, lt_pred_of_ne_last hK j hj⟩
    have hj_eq : j = ⟨r.1, Nat.lt_of_lt_of_le r.2 (Nat.sub_le K 1)⟩ := Fin.ext rfl
    have hev : ∀ z : Fin (K - 1) → ℝ,
        prefixSumAppend hK (N : ℝ) z j / (N : ℝ) =
          (∑ s ∈ Finset.univ.filter (fun s : Fin (K - 1) ↦ s ≤ r), z s) / (N : ℝ) := fun z ↦ by
      simp only [prefixSumAppend, hj_eq, appendLast_castPred]
    simp_rw [hev]
    have hint : ∀ s : Fin (K - 1), Integrable (fun z : Fin (K - 1) → ℝ ↦ z s)
        (laplacePiMeasure μ (2 / ε)) := fun s ↦ by
      have h1 := TauCeti.Probability.integrable_id_laplaceMeasure (b := 2 / ε) (μ s)
      rw [← laplacePiMeasure_map_eval hb μ s] at h1
      exact (integrable_map_measure h1.aestronglyMeasurable
        (measurable_pi_apply s).aemeasurable).mp h1
    rw [integral_div, integral_finsetSum _ fun s _ ↦ hint s]
    have hsum_eq :
        ∑ s ∈ Finset.univ.filter (fun s : Fin (K - 1) ↦ s ≤ r),
          (∫ z, z s ∂laplacePiMeasure μ (2 / ε)) =
        cumCount a b K x j := by
      rw [hj_eq, cumCount_castPred_eq_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      exact integral_eval_laplacePiMeasure hb μ s
    rw [hsum_eq, approxCDF_def]

/-- Privacy of $M_{\mathbf{c}}^{\mathrm{Lap}}$: for $K \ge 1$ and $\varepsilon > 0$,
$M_{\mathbf{c}}^{\mathrm{Lap}}$ is $(\varepsilon, 0)$-differentially private. -/
theorem histLaplaceMechanism_isDifferentiallyPrivate {N : ℕ} (a b : ℝ) {K : ℕ} (hK : 0 < K)
    {ε : ℝ} (hε : 0 < ε) :
    IsDifferentiallyPrivate (histLaplaceMechanism (N := N) a b K ε) ε 0 := by
  refine isDifferentiallyPrivate_laplaceMechanism (by norm_num : (0 : ℝ) < 2) hε fun x x' hAdj ↦ ?_
  have hle :
      ∑ r : Fin (K - 1),
          |binCount a b K x ⟨r.1, Nat.lt_of_lt_of_le r.2 (Nat.sub_le K 1)⟩ -
            binCount a b K x' ⟨r.1, Nat.lt_of_lt_of_le r.2 (Nat.sub_le K 1)⟩| ≤
        ∑ j : Fin K, |binCount a b K x j - binCount a b K x' j| := by
    rw [sum_fin_erase_last hK]
    exact le_add_of_nonneg_left (abs_nonneg _)
  calc
    ∑ r : Fin (K - 1),
        |binCount a b K x ⟨r.1, Nat.lt_of_lt_of_le r.2 (Nat.sub_le K 1)⟩ -
          binCount a b K x' ⟨r.1, Nat.lt_of_lt_of_le r.2 (Nat.sub_le K 1)⟩|
        ≤ ∑ j : Fin K, |binCount a b K x j - binCount a b K x' j| := hle
    _ = ∑ j : Fin K, |histogram a b K x j - histogram a b K x' j| := by
      simp_rw [← histogram_def]
    _ ≤ 2 := histogram_l1_dist_le_two a b K hAdj

/-- Privacy of $\overline{M}_{\mathbf{c}}^{\mathrm{Lap}}$: for $K \ge 1$ and $\varepsilon > 0$,
$\overline{M}_{\mathbf{c}}^{\mathrm{Lap}}$ is $(\varepsilon, 0)$-differentially private. -/
theorem histCumLaplaceMechanism_isDifferentiallyPrivate {N : ℕ} (a b : ℝ) {K : ℕ} (hK : 0 < K)
    {ε : ℝ} (hε : 0 < ε) :
    IsDifferentiallyPrivate (histCumLaplaceMechanism (N := N) a b K hK ε) ε 0 :=
  (histLaplaceMechanism_isDifferentiallyPrivate (N := N) a b hK hε).map
    (measurable_prefixSumAppend hK (N : ℝ))

/-- For $K \ge 1$ and $\varepsilon > 0$, the histogram-based CDF mechanism
$\mathbf{F}^{\mathrm{hist}}$ is $(\varepsilon, 0)$-differentially private. -/
theorem histCDFMechanism_isDifferentiallyPrivate {N : ℕ} (a b : ℝ) {K : ℕ} (hK : 0 < K)
    {ε : ℝ} (hε : 0 < ε) :
    IsDifferentiallyPrivate (histCDFMechanism (N := N) a b K hK ε) ε 0 :=
  (histCumLaplaceMechanism_isDifferentiallyPrivate (N := N) a b hK hε).map
    (measurable_div_const_pi (N : ℝ))

private lemma integrable_sq_eval_laplacePiMeasure {ι : Type*} [Fintype ι] {b : ℝ} (hb : 0 < b)
    (μ : ι → ℝ) (i : ι) :
    Integrable (fun w : ι → ℝ ↦ (w i - μ i) ^ 2) (laplacePiMeasure μ b) := by
  have _ : ∀ j, IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure (μ j) b) :=
    fun j ↦ TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb (μ j)
  have h2 := TauCeti.Probability.integrable_pow_abs_sub_laplaceMeasure (b := b) (μ i) 2
  have h2' : Integrable (fun y : ℝ ↦ (y - μ i) ^ 2)
      (TauCeti.Probability.laplaceMeasure (μ i) b) := by
    simpa [sq_abs] using h2
  rw [← laplacePiMeasure_map_eval hb μ i] at h2'
  exact (integrable_map_measure h2'.aestronglyMeasurable
    (measurable_pi_apply i).aemeasurable).mp h2'

private lemma integral_mul_laplacePiMeasure_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {b : ℝ} (hb : 0 < b) (s t : ι) :
    ∫ w : ι → ℝ, w s * w t ∂(laplacePiMeasure (0 : ι → ℝ) b) =
      if s = t then 2 * b ^ 2 else 0 := by
  have _ : ∀ j, IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure ((0 : ι → ℝ) j) b) :=
    fun j ↦ TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb _
  split_ifs with hst
  · subst hst
    have hsq : ∀ w : ι → ℝ, w s * w s = (w s - (0 : ι → ℝ) s) ^ 2 := fun w ↦ by simp [sq]
    simp_rw [hsq]
    exact integral_sq_sub_laplacePiMeasure hb (0 : ι → ℝ) s
  · have hindep : (fun w : ι → ℝ ↦ w s) ⟂ᵢ[laplacePiMeasure (0 : ι → ℝ) b] (fun w ↦ w t) := by
      rw [laplacePiMeasure_def]
      exact (iIndepFun_pi fun _ ↦ measurable_id.aemeasurable).indepFun hst
    rw [hindep.integral_fun_mul_eq_mul_integral
      (measurable_pi_apply s).aestronglyMeasurable (measurable_pi_apply t).aestronglyMeasurable]
    rw [integral_eval_laplacePiMeasure hb (0 : ι → ℝ) s,
      integral_eval_laplacePiMeasure hb (0 : ι → ℝ) t]
    simp

private lemma integral_sum_sq_laplacePiMeasure_zero {ι : Type*} [Fintype ι]
    {b : ℝ} (hb : 0 < b) (S : Finset ι) :
    ∫ w : ι → ℝ, (∑ s ∈ S, w s) ^ 2 ∂(laplacePiMeasure (0 : ι → ℝ) b) =
      (S.card : ℝ) * (2 * b ^ 2) := by
  classical
  have hint_sq : ∀ i : ι, Integrable (fun w : ι → ℝ ↦ w i ^ 2) (laplacePiMeasure (0 : ι → ℝ) b) :=
    fun i ↦ by simpa using integrable_sq_eval_laplacePiMeasure hb (0 : ι → ℝ) i
  have hint_mul : ∀ s t : ι,
      Integrable (fun w : ι → ℝ ↦ w s * w t) (laplacePiMeasure (0 : ι → ℝ) b) := fun s t ↦ by
    refine Integrable.mono' (Integrable.div_const (Integrable.add (hint_sq s) (hint_sq t)) 2)
      ((measurable_pi_apply s).mul (measurable_pi_apply t)).aestronglyMeasurable ?_
    filter_upwards with w
    rw [Real.norm_eq_abs]
    simp only [Pi.add_apply]
    have hsq : 0 ≤ (|w s| - |w t|) ^ 2 := sq_nonneg _
    have habs : |w s * w t| = |w s| * |w t| := abs_mul _ _
    have hws : |w s| ^ 2 = w s ^ 2 := sq_abs _
    have hwt : |w t| ^ 2 = w t ^ 2 := sq_abs _
    linarith
  have hexpand : ∀ w : ι → ℝ, (∑ s ∈ S, w s) ^ 2 = ∑ s ∈ S, ∑ t ∈ S, w s * w t := fun w ↦ by
    rw [sq, Finset.sum_mul_sum]
  simp_rw [hexpand]
  rw [integral_finsetSum _ fun s _ ↦ integrable_finsetSum _ fun t _ ↦ hint_mul s t]
  simp_rw [integral_finsetSum _ fun t _ ↦ hint_mul _ t, integral_mul_laplacePiMeasure_zero hb]
  simp

private lemma card_filter_le_fin (m : ℕ) (r : Fin m) :
    (Finset.univ.filter (fun s : Fin m ↦ s ≤ r)).card = r.1 + 1 := by
  have himg : (Finset.univ.filter (fun s : Fin m ↦ s ≤ r)).image Fin.val =
      Finset.range (r.1 + 1) := by
    ext k
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def,
      Finset.mem_range]
    constructor
    · rintro ⟨s, hsr, rfl⟩
      omega
    · intro hk
      exact ⟨⟨k, by omega⟩, by dsimp; omega, rfl⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]

private lemma sum_fin_val_add_one (m : ℕ) :
    2 * ∑ r : Fin m, ((r.1 + 1 : ℕ) : ℝ) = (m : ℝ) * ((m + 1 : ℕ) : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_one] at ih ⊢
    linarith

/-- Exact expected squared $\ell_2$-error of $\mathbf{F}^{\mathrm{hist}}$:
for $N \ge 1$, $a < b$, $K \ge 1$, $\varepsilon > 0$, and samples in $[a, b)$,
$$E_2(\mathbf{F}^{\mathrm{hist}}; \mathcal{D}) = \frac{4K(K - 1)}{N^2 \varepsilon^2}.$$ -/
theorem sqL2Error_histCDFMechanism {N : ℕ} (hN : 0 < N) {a b : ℝ} (hab : a < b)
    {K : ℕ} (hK : 0 < K) {ε : ℝ} (hε : 0 < ε) {x : Fin N → ℝ} (hx : InInterval a b x) :
    sqL2Error (histCDFMechanism a b K hK ε) (approxCDF a b K) x =
      4 * (K : ℝ) * ((K - 1 : ℕ) : ℝ) / ((N : ℝ) ^ 2 * ε ^ 2) := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hεne : ε ≠ 0 := hε.ne'
  have hb : 0 < 2 / ε := div_pos (by norm_num) hε
  let μ : Fin (K - 1) → ℝ :=
    fun r ↦ binCount a b K x ⟨r.1, Nat.lt_of_lt_of_le r.2 (Nat.sub_le K 1)⟩
  have hshift : laplacePiMeasure μ (2 / ε) =
      (laplacePiMeasure (0 : Fin (K - 1) → ℝ) (2 / ε)).map (· + μ) := by
    rw [laplacePiMeasure_map_add_const, zero_add]
  have hmeas : Measurable (fun z : Fin (K - 1) → ℝ ↦ fun i : Fin K ↦
      prefixSumAppend hK (N : ℝ) z i / (N : ℝ)) :=
    (measurable_div_const_pi (N : ℝ)).comp (measurable_prefixSumAppend hK (N : ℝ))
  have hmeas_sq : Measurable (fun y : Fin K → ℝ ↦ ∑ i : Fin K, (y i - approxCDF a b K x i) ^ 2) :=
    Finset.measurable_fun_sum _ fun i _ ↦ ((measurable_pi_apply i).sub measurable_const).pow_const 2
  rw [sqL2Error_def, histCDFMechanism_eq_map, hshift,
    Measure.map_map hmeas (measurable_add_const μ),
    integral_map (hmeas.comp (measurable_add_const μ)).aemeasurable hmeas_sq.aestronglyMeasurable]
  have hint_eq : ∀ w : Fin (K - 1) → ℝ,
      ∑ j : Fin K,
          (prefixSumAppend hK (N : ℝ) (w + μ) j / (N : ℝ) - approxCDF a b K x j) ^ 2 =
        (∑ r : Fin (K - 1),
          (∑ s ∈ Finset.univ.filter (fun s : Fin (K - 1) ↦ s ≤ r), w s) ^ 2) / (N : ℝ) ^ 2 := by
    intro w
    rw [sum_fin_erase_last hK]
    simp only [prefixSumAppend, appendLast_last]
    rw [div_self hNne, approxCDF_last_eq_one hN hab hK hx, sub_self, sq, mul_zero, zero_add,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [appendLast_castPred, approxCDF_def, cumCount_castPred_eq_sum]
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    dsimp [μ]
    ring
  simp only [Function.comp_apply]
  simp_rw [hint_eq]
  have hint_sq : ∀ i : Fin (K - 1),
      Integrable (fun w : Fin (K - 1) → ℝ ↦ w i ^ 2)
        (laplacePiMeasure (0 : Fin (K - 1) → ℝ) (2 / ε)) := fun i ↦ by
    simpa using integrable_sq_eval_laplacePiMeasure hb (0 : Fin (K - 1) → ℝ) i
  have hint_mul : ∀ s t : Fin (K - 1),
      Integrable (fun w : Fin (K - 1) → ℝ ↦ w s * w t)
        (laplacePiMeasure (0 : Fin (K - 1) → ℝ) (2 / ε)) := fun s t ↦ by
    refine Integrable.mono' (Integrable.div_const (Integrable.add (hint_sq s) (hint_sq t)) 2)
      ((measurable_pi_apply s).mul (measurable_pi_apply t)).aestronglyMeasurable ?_
    filter_upwards with w
    rw [Real.norm_eq_abs]
    simp only [Pi.add_apply]
    have hsq : 0 ≤ (|w s| - |w t|) ^ 2 := sq_nonneg _
    have habs : |w s * w t| = |w s| * |w t| := abs_mul _ _
    have hws : |w s| ^ 2 = w s ^ 2 := sq_abs _
    have hwt : |w t| ^ 2 = w t ^ 2 := sq_abs _
    linarith
  have hint_outer : ∀ r : Fin (K - 1),
      Integrable
        (fun w : Fin (K - 1) → ℝ ↦
          (∑ s ∈ Finset.univ.filter (fun s : Fin (K - 1) ↦ s ≤ r), w s) ^ 2)
        (laplacePiMeasure (0 : Fin (K - 1) → ℝ) (2 / ε)) := by
    intro r
    have hexp :
        (fun w : Fin (K - 1) → ℝ ↦
          (∑ s ∈ Finset.univ.filter (fun s : Fin (K - 1) ↦ s ≤ r), w s) ^ 2) =
        fun w ↦
          ∑ s ∈ Finset.univ.filter (fun s : Fin (K - 1) ↦ s ≤ r),
            ∑ t ∈ Finset.univ.filter (fun s : Fin (K - 1) ↦ s ≤ r), w s * w t := by
      ext w
      rw [sq, Finset.sum_mul_sum]
    rw [hexp]
    exact integrable_finsetSum _ fun s _ ↦ integrable_finsetSum _ fun t _ ↦ hint_mul s t
  rw [integral_div, integral_finsetSum _ fun r _ ↦ hint_outer r]
  have hsum_var :
      (∑ r : Fin (K - 1),
        ∫ w : Fin (K - 1) → ℝ,
          (∑ s ∈ Finset.univ.filter (fun s : Fin (K - 1) ↦ s ≤ r), w s) ^ 2
            ∂laplacePiMeasure (0 : Fin (K - 1) → ℝ) (2 / ε)) =
      ∑ r : Fin (K - 1), ((r.1 + 1 : ℕ) : ℝ) * (2 * (2 / ε) ^ 2) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [integral_sum_sq_laplacePiMeasure_zero hb, card_filter_le_fin]
  rw [hsum_var, ← Finset.sum_mul]
  have hsum_id : ∑ r : Fin (K - 1), ((r.1 + 1 : ℕ) : ℝ) =
      ((K - 1 : ℕ) : ℝ) * (K : ℝ) / 2 := by
    have h2 := sum_fin_val_add_one (K - 1)
    have hK1 : ((K - 1 + 1 : ℕ) : ℝ) = (K : ℝ) := by
      congr 1
      exact Nat.sub_add_cancel hK
    rw [hK1] at h2
    linarith
  rw [hsum_id]
  field_simp [hNne, hεne]
  ring

/-! ### Comparison of Squared $\ell_2$-Errors -/

/-- Comparison of simple mechanisms (`simple-mech.tex:59`): for $K \ge 4$, $N \ge 1$, $a < b$,
$\varepsilon > 0$, and samples in $[a, b)$, the squared $\ell_2$-error of
$\mathbf{F}^{\mathrm{hist}}$ is strictly smaller than that of $\mathbf{F}^{\mathrm{ind}}$. -/
theorem sqL2Error_histCDFMechanism_lt_rangeCDFMechanism {N : ℕ} (hN : 0 < N) {a b : ℝ}
    (hab : a < b) {K : ℕ} (hK : 4 ≤ K) {ε : ℝ} (hε : 0 < ε) {x : Fin N → ℝ}
    (hx : InInterval a b x) :
    sqL2Error (histCDFMechanism a b K (lt_of_lt_of_le (by decide) hK) ε) (approxCDF a b K) x <
      sqL2Error (rangeCDFMechanism a b K (lt_of_lt_of_le (by decide) hK) ε)
        (approxCDF a b K) x := by
  have hK1 : 0 < K := lt_of_lt_of_le (by decide) hK
  have hK2 : 2 ≤ K := le_trans (by decide) hK
  rw [sqL2Error_histCDFMechanism hN hab hK1 hε hx, sqL2Error_rangeCDFMechanism hN hab hK2 hε hx]
  have hdenom : 0 < (N : ℝ) ^ 2 * ε ^ 2 := by positivity
  rw [div_lt_div_iff_of_pos_right hdenom]
  have hm3 : (3 : ℝ) ≤ ((K - 1 : ℕ) : ℝ) := by
    have : 3 ≤ K - 1 := by omega
    exact_mod_cast this
  have hKm : (K : ℝ) = ((K - 1 : ℕ) : ℝ) + 1 := by
    have : K = (K - 1) + 1 := by omega
    exact_mod_cast this
  have hsub_nonneg : 0 ≤ ((K - 1 : ℕ) : ℝ) - 3 := by linarith
  have hpos : 0 < 2 * ((K - 1 : ℕ) : ℝ) *
      ((((K - 1 : ℕ) : ℝ) - 3) * (((K - 1 : ℕ) : ℝ) + 1) + 1) := by positivity
  have hid : 2 * ((K - 1 : ℕ) : ℝ) ^ 3 - 4 * (K : ℝ) * ((K - 1 : ℕ) : ℝ) =
      2 * ((K - 1 : ℕ) : ℝ) * ((((K - 1 : ℕ) : ℝ) - 3) * (((K - 1 : ℕ) : ℝ) + 1) + 1) := by
    rw [hKm]
    ring
  linarith

end HistogramMechanism

end Papers.arxiv_2409_18573
