module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Oesterling, Claudio Mayrink Verdun,
   Carol Xuan Long, Alexander Glynn, Lucas Monteiro Paes, Sajani Vithana, Martina Cardone,
   Flavio P. Calmon, "Multi-Group Proportional Representation in Retrieval", arXiv:2407.08571
   (NeurIPS 2024 camera-ready), https://arxiv.org/abs/2407.08571. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.EmpiricalProcess.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Normed.Group.Basic

/-!
# Multi-Group Proportional Representation (MPR) Metric and Retrieval Setting

Formalizes Section 2 (`3.problem_setting.tex`) of Alex Oesterling, Claudio Mayrink Verdun,
Carol Xuan Long, Alexander Glynn, Lucas Monteiro Paes, Sajani Vithana, Martina Cardone, and
Flavio P. Calmon, *Multi-Group Proportional Representation in Retrieval* (`arXiv:2407.08571`,
NeurIPS 2024 camera-ready):

- Cosine similarity (`cosineSim`) and top-$k$ vector-database retrieval (`IsTopKRetrieval`,
  `exists_isTopKRetrieval`) over embeddings `EuclideanSpace ℝ (Fin d)` paired with labels `G`.
- Multi-Group Proportional Representation (`mpr`, via `ProbabilityTheory.empiricalSupDiscrepancy`),
  $(\mathcal{C}, \rho)$-proportional representativeness (`IsMultiGroupProportionalRep`), and its
  integral probability metric formulation (`ipm`, `mpr_eq_ipm`, `mpr_eq_ipm_empiricalFiniteMeasure`)
  using `TauCeti.Probability.empiricalMeasureOfFintype`.
- Empirical MPR relative to a finite curated dataset (`empiricalMpr`,
  `empiricalMpr_eq_mpr_empiricalMeasure`, `empiricalMpr_eq_ipm`).
- An explicit intended-domain non-vacuity witness on `EuclideanSpace ℝ (Fin 2) × Bool`.

## Source correspondence

Corresponds to `camera_ready/draft/3.problem_setting.tex`:
- Preliminaries (vector database & top-$k$ retrieval): `cosineSim`, `IsTopKRetrieval`,
  `exists_isTopKRetrieval`.
- Definition 1 (Equation (1)): `mpr`, `IsMultiGroupProportionalRep`.
- Remark 1 (IPM / MMD equivalence): `ipm`, `mpr_eq_ipm`, `mpr_eq_ipm_empiricalFiniteMeasure`.
- Definition 2 (`3.problem_setting.tex:37`): `empiricalMpr`,
  `empiricalMpr_eq_mpr_empiricalMeasure`, `empiricalMpr_eq_ipm`.

## Formalization notes

None in Section 2.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace

namespace Papers.arxiv_2407_08571

/-! ### 1. Cosine Similarity and Top-$k$ Vector Retrieval -/

section Retrieval

/-- Cosine similarity `⟪u, v⟫_ℝ / (‖u‖ * ‖v‖)` between $d$-dimensional real embeddings
(evaluating to `0` by totalized division if either vector is zero). -/
def cosineSim {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪u, v⟫_ℝ / (‖u‖ * ‖v‖)

/-- Definitional unfolding of `cosineSim`. -/
lemma cosineSim_def {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    cosineSim u v = ⟪u, v⟫_ℝ / (‖u‖ * ‖v‖) := rfl

/-- Cosine similarity is symmetric in its two vector arguments. -/
theorem cosineSim_symm {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    cosineSim u v = cosineSim v u := by
  rw [cosineSim_def, cosineSim_def, real_inner_comm, mul_comm]

/-- Self-similarity of any nonzero embedding vector equals `1`. -/
@[simp]
theorem cosineSim_self {d : ℕ} {u : EuclideanSpace ℝ (Fin d)} (hu : u ≠ 0) :
    cosineSim u u = 1 := by
  rw [cosineSim_def, real_inner_self_eq_norm_sq, sq]
  have hnorm : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  exact div_self (mul_ne_zero hnorm hnorm)

/-- By Cauchy–Schwarz, cosine similarity has absolute value at most `1`. -/
theorem abs_cosineSim_le_one {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    |cosineSim u v| ≤ 1 := by
  rw [cosineSim_def, abs_div, abs_of_nonneg (mul_nonneg (norm_nonneg u) (norm_nonneg v))]
  rcases eq_or_lt_of_le (mul_nonneg (norm_nonneg u) (norm_nonneg v)) with h0 | hpos
  · rw [← h0, div_zero]
    exact zero_le_one
  · exact (div_le_one hpos).mpr (abs_real_inner_le_norm u v)

/-- Predicate asserting that `R : Finset ι` is a top-$k$ retrieved index subset for query `q`
from retrieval database `D_R : ι → EuclideanSpace ℝ (Fin d) × G`: `R` has cardinality `k`, and
every item in `R` has cosine similarity at least that of every item outside `R`. -/
def IsTopKRetrieval {d : ℕ} {G ι : Type*} (q : EuclideanSpace ℝ (Fin d))
    (D_R : ι → EuclideanSpace ℝ (Fin d) × G) (R : Finset ι) (k : ℕ) : Prop :=
  R.card = k ∧ ∀ i ∈ R, ∀ j ∉ R, cosineSim q (D_R j).1 ≤ cosineSim q (D_R i).1

/-- Definitional unfolding of `IsTopKRetrieval`. -/
lemma isTopKRetrieval_def {d : ℕ} {G ι : Type*} (q : EuclideanSpace ℝ (Fin d))
    (D_R : ι → EuclideanSpace ℝ (Fin d) × G) (R : Finset ι) (k : ℕ) :
    IsTopKRetrieval q D_R R k =
      (R.card = k ∧ ∀ i ∈ R, ∀ j ∉ R, cosineSim q (D_R j).1 ≤ cosineSim q (D_R i).1) := rfl

/-- Characterization of `IsTopKRetrieval`. -/
@[simp]
theorem isTopKRetrieval_iff {d : ℕ} {G ι : Type*} {q : EuclideanSpace ℝ (Fin d)}
    {D_R : ι → EuclideanSpace ℝ (Fin d) × G} {R : Finset ι} {k : ℕ} :
    IsTopKRetrieval q D_R R k ↔
      R.card = k ∧ ∀ i ∈ R, ∀ j ∉ R, cosineSim q (D_R j).1 ≤ cosineSim q (D_R i).1 :=
  Iff.rfl

/-- For every query `q` and retrieval budget `k ≤ Fintype.card ι`, a top-$k$ retrieved subset
exists in `D_R`. -/
theorem exists_isTopKRetrieval {d : ℕ} {G ι : Type*} [Fintype ι]
    (q : EuclideanSpace ℝ (Fin d)) (D_R : ι → EuclideanSpace ℝ (Fin d) × G) {k : ℕ}
    (hk : k ≤ Fintype.card ι) :
    ∃ R : Finset ι, IsTopKRetrieval q D_R R k := by
  classical
  induction k with
  | zero => exact ⟨∅, Finset.card_empty, fun _ hi ↦ False.elim (Finset.notMem_empty _ hi)⟩
  | succ m ih =>
    obtain ⟨R, hRcard, hRtop⟩ := ih (Nat.le_of_succ_le hk)
    have hrem : (Finset.univ \ R).Nonempty := by
      rw [← Finset.card_pos]
      have hsub := Finset.card_sdiff_add_card_inter Finset.univ R
      rw [Finset.univ_inter, Finset.card_univ, hRcard] at hsub
      omega
    obtain ⟨iStar, hiStar_mem, hiStar_max⟩ :=
      Finset.exists_max_image (Finset.univ \ R) (fun i ↦ cosineSim q (D_R i).1) hrem
    have hiStar_notMem : iStar ∉ R := (Finset.mem_sdiff.mp hiStar_mem).2
    refine ⟨insert iStar R, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hiStar_notMem, hRcard]
    · intro i hi j hj
      have hj_rem : j ∈ Finset.univ \ R :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, fun hjR ↦ hj (Finset.mem_insert_of_mem hjR)⟩
      rcases Finset.mem_insert.mp hi with rfl | hiR
      · exact hiStar_max j hj_rem
      · exact hRtop i hiR j fun hjR ↦ hj (Finset.mem_insert_of_mem hjR)

end Retrieval

/-! ### 2. Multi-Group Proportional Representation (MPR), IPM Equivalence, and Curated MPR -/

section Metrics

variable {α ιR ιC : Type*}

/-- **Multi-Group Proportional Representation (MPR)** metric relative to reference distribution
`Q`, statistic class `C`, and retrieved sample `xR : ιR → α` (Definition 1, Equation (1)):
`sup_{c ∈ C} |(|ιR|⁻¹ ∑ i, c (xR i)) - ∫ a, c a ∂Q|`, expressed canonically via
`ProbabilityTheory.empiricalSupDiscrepancy`. -/
def mpr [MeasurableSpace α] [Fintype ιR] (C : Set (α → ℝ)) (xR : ιR → α) (Q : Measure α) : ℝ :=
  ProbabilityTheory.empiricalSupDiscrepancy Q C xR

/-- Definitional expansion of `mpr` into `ProbabilityTheory.empiricalSupDiscrepancy`. -/
lemma mpr_def [MeasurableSpace α] [Fintype ιR] (C : Set (α → ℝ)) (xR : ιR → α) (Q : Measure α) :
    mpr C xR Q = ProbabilityTheory.empiricalSupDiscrepancy Q C xR := rfl

/-- Explicit supremum expansion of `mpr` in terms of `empiricalExpectation` and `∫`. -/
lemma mpr_eq_sSup [MeasurableSpace α] [Fintype ιR] (C : Set (α → ℝ)) (xR : ιR → α)
    (Q : Measure α) :
    mpr C xR Q = sSup ((fun c ↦ |empiricalExpectation xR c - ∫ a, c a ∂Q|) '' C) := rfl

/-- `mpr` is unconditionally nonnegative. -/
theorem mpr_nonneg [MeasurableSpace α] [Fintype ιR] (C : Set (α → ℝ)) (xR : ιR → α)
    (Q : Measure α) : 0 ≤ mpr C xR Q :=
  ProbabilityTheory.empiricalSupDiscrepancy_nonneg Q C xR

/-- The MPR metric over an empty statistic class is `0`. -/
@[simp]
theorem mpr_empty [MeasurableSpace α] [Fintype ιR] (xR : ιR → α) (Q : Measure α) :
    mpr (∅ : Set (α → ℝ)) xR Q = 0 :=
  ProbabilityTheory.empiricalSupDiscrepancy_empty Q xR

/-- The MPR metric over a singleton statistic class `{c}` equals the single centered discrepancy. -/
@[simp]
theorem mpr_singleton [MeasurableSpace α] [Fintype ιR] (c : α → ℝ) (xR : ιR → α)
    (Q : Measure α) :
    mpr ({c} : Set (α → ℝ)) xR Q = |empiricalExpectation xR c - ∫ a, c a ∂Q| :=
  ProbabilityTheory.empiricalSupDiscrepancy_singleton Q c xR

/-- Least-upper-bound characterization of `mpr C xR Q ≤ B` for `0 ≤ B` under `BddAbove`. -/
theorem mpr_le_iff [MeasurableSpace α] [Fintype ιR] {C : Set (α → ℝ)} {xR : ιR → α}
    {Q : Measure α} {B : ℝ} (hB : 0 ≤ B)
    (hbdd : BddAbove ((fun c ↦ |empiricalExpectation xR c - ∫ a, c a ∂Q|) '' C)) :
    mpr C xR Q ≤ B ↔ ∀ c ∈ C, |empiricalExpectation xR c - ∫ a, c a ∂Q| ≤ B :=
  ProbabilityTheory.empiricalSupDiscrepancy_le_iff hB hbdd

/-- A retrieved sample `xR` is `(C, ρ)`-multi-group proportional representative of `Q` if
`mpr C xR Q ≤ ρ` (Definition 1). -/
def IsMultiGroupProportionalRep [MeasurableSpace α] [Fintype ιR] (C : Set (α → ℝ))
    (xR : ιR → α) (Q : Measure α) (ρ : ℝ) : Prop :=
  mpr C xR Q ≤ ρ

/-- Definitional unfolding of `IsMultiGroupProportionalRep`. -/
lemma isMultiGroupProportionalRep_def [MeasurableSpace α] [Fintype ιR] (C : Set (α → ℝ))
    (xR : ιR → α) (Q : Measure α) (ρ : ℝ) :
    IsMultiGroupProportionalRep C xR Q ρ = (mpr C xR Q ≤ ρ) := rfl

/-- Characterization of `IsMultiGroupProportionalRep`. -/
@[simp]
theorem isMultiGroupProportionalRep_iff [MeasurableSpace α] [Fintype ιR] {C : Set (α → ℝ)}
    {xR : ιR → α} {Q : Measure α} {ρ : ℝ} :
    IsMultiGroupProportionalRep C xR Q ρ ↔ mpr C xR Q ≤ ρ := Iff.rfl

/-- Integral Probability Metric (IPM) over class `C` between two measures `P` and `Q`:
`sup_{c ∈ C} |∫ c dP - ∫ c dQ|`. -/
def ipm [MeasurableSpace α] (C : Set (α → ℝ)) (P Q : Measure α) : ℝ :=
  sSup ((fun c ↦ |∫ a, c a ∂P - ∫ a, c a ∂Q|) '' C)

/-- Definitional unfolding of `ipm`. -/
lemma ipm_def [MeasurableSpace α] (C : Set (α → ℝ)) (P Q : Measure α) :
    ipm C P Q = sSup ((fun c ↦ |∫ a, c a ∂P - ∫ a, c a ∂Q|) '' C) := rfl

/-- `ipm` is unconditionally nonnegative. -/
theorem ipm_nonneg [MeasurableSpace α] (C : Set (α → ℝ)) (P Q : Measure α) : 0 ≤ ipm C P Q :=
  Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ abs_nonneg _

/-- Remark 1 (empty-or-nonempty finite index): `mpr C xR Q` coincides with the IPM between
`TauCeti.Probability.empiricalFiniteMeasure xR` and `Q` when every `c ∈ C` is strongly
measurable. -/
theorem mpr_eq_ipm_empiricalFiniteMeasure [MeasurableSpace α] [Fintype ιR] {C : Set (α → ℝ)}
    (hmeas : ∀ c ∈ C, StronglyMeasurable c) (xR : ιR → α) (Q : Measure α) :
    mpr C xR Q = ipm C (TauCeti.Probability.empiricalFiniteMeasure xR : Measure α) Q := by
  rw [mpr_eq_sSup, ipm_def]
  congr 1
  ext y
  refine exists_congr fun c ↦ and_congr_right fun hc ↦ ?_
  dsimp only
  rw [integral_empiricalFiniteMeasure_eq_empiricalExpectation (hmeas c hc)]

/-- Remark 1: for nonempty retrieved index type `ιR`, `mpr C xR Q` coincides with the IPM
between the empirical probability measure `TauCeti.Probability.empiricalMeasureOfFintype xR` and
`Q` when every `c ∈ C` is strongly measurable. -/
theorem mpr_eq_ipm [MeasurableSpace α] [Fintype ιR] [Nonempty ιR] {C : Set (α → ℝ)}
    (hmeas : ∀ c ∈ C, StronglyMeasurable c) (xR : ιR → α) (Q : Measure α) :
    mpr C xR Q = ipm C (TauCeti.Probability.empiricalMeasureOfFintype xR : Measure α) Q := by
  rw [mpr_eq_sSup, ipm_def]
  congr 1
  ext y
  refine exists_congr fun c ↦ and_congr_right fun hc ↦ ?_
  dsimp only
  rw [integral_empiricalMeasureOfFintype_eq_empiricalExpectation (hmeas c hc)]

/-- Empirical MPR relative to a finite curated dataset `xC : ιC → α` (Definition 2,
`3.problem_setting.tex:37`):
`sup_{c ∈ C} |empiricalExpectation xR c - empiricalExpectation xC c|`. -/
def empiricalMpr [Fintype ιR] [Fintype ιC] (C : Set (α → ℝ)) (xR : ιR → α) (xC : ιC → α) : ℝ :=
  sSup ((fun c ↦ |empiricalExpectation xR c - empiricalExpectation xC c|) '' C)

/-- Definitional unfolding of `empiricalMpr`. -/
lemma empiricalMpr_def [Fintype ιR] [Fintype ιC] (C : Set (α → ℝ)) (xR : ιR → α) (xC : ιC → α) :
    empiricalMpr C xR xC =
      sSup ((fun c ↦ |empiricalExpectation xR c - empiricalExpectation xC c|) '' C) := rfl

/-- `empiricalMpr` is unconditionally nonnegative. -/
theorem empiricalMpr_nonneg [Fintype ιR] [Fintype ιC] (C : Set (α → ℝ)) (xR : ιR → α)
    (xC : ιC → α) : 0 ≤ empiricalMpr C xR xC :=
  Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ abs_nonneg _

/-- The empirical MPR over an empty statistic class is `0`. -/
@[simp]
theorem empiricalMpr_empty [Fintype ιR] [Fintype ιC] (xR : ιR → α) (xC : ιC → α) :
    empiricalMpr (∅ : Set (α → ℝ)) xR xC = 0 := by
  simp [empiricalMpr_def]

/-- The empirical MPR over a singleton statistic class `{c}` equals the absolute difference of
empirical expectations. -/
@[simp]
theorem empiricalMpr_singleton [Fintype ιR] [Fintype ιC] (c : α → ℝ) (xR : ιR → α)
    (xC : ιC → α) :
    empiricalMpr ({c} : Set (α → ℝ)) xR xC =
      |empiricalExpectation xR c - empiricalExpectation xC c| := by
  simp [empiricalMpr_def]

private lemma abs_empiricalExpectation_le_of_bdd {α ι : Type*} [Fintype ι] {c : α → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hc : ∀ a, |c a| ≤ B) (x : ι → α) :
    |empiricalExpectation x c| ≤ B := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simpa using hB
  · rw [empiricalExpectation_def, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    have hpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    calc
      ((Fintype.card ι : ℕ) : ℝ)⁻¹ * |∑ i, c (x i)|
          ≤ ((Fintype.card ι : ℕ) : ℝ)⁻¹ * ∑ i : ι, |c (x i)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hpos.le)
      _ ≤ ((Fintype.card ι : ℕ) : ℝ)⁻¹ * ∑ _i : ι, B :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hc (x i))
              (inv_nonneg.mpr hpos.le)
      _ = B := by simp [hpos.ne']

/-- If every `c ∈ C` satisfies `|c a| ≤ B` with `0 ≤ B`, then `empiricalMpr C xR xC ≤ 2 * B`. -/
theorem empiricalMpr_le_of_bdd [Fintype ιR] [Fintype ιC] {C : Set (α → ℝ)} {B : ℝ} (hB : 0 ≤ B)
    (hbdd : ∀ c ∈ C, ∀ a, |c a| ≤ B) (xR : ιR → α) (xC : ιC → α) :
    empiricalMpr C xR xC ≤ 2 * B := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · simp [hB]
  rw [empiricalMpr_def]
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨c, hc, rfl⟩
  have hR := abs_empiricalExpectation_le_of_bdd hB (hbdd c hc) xR
  have hC := abs_empiricalExpectation_le_of_bdd hB (hbdd c hc) xC
  exact (abs_sub _ _).trans (by linarith)

/-- Least-upper-bound characterization of `empiricalMpr C xR xC ≤ B` for `0 ≤ B` under
`BddAbove`. -/
theorem empiricalMpr_le_iff [Fintype ιR] [Fintype ιC] {C : Set (α → ℝ)} {xR : ιR → α}
    {xC : ιC → α} {B : ℝ} (hB : 0 ≤ B)
    (hbdd : BddAbove ((fun c ↦ |empiricalExpectation xR c - empiricalExpectation xC c|) '' C)) :
    empiricalMpr C xR xC ≤ B ↔
      ∀ c ∈ C, |empiricalExpectation xR c - empiricalExpectation xC c| ≤ B := by
  refine ⟨fun h c hc ↦ (le_csSup hbdd ⟨c, hc, rfl⟩).trans h, fun h ↦ ?_⟩
  rcases C.eq_empty_or_nonempty with rfl | hne
  · simp [hB]
  · exact csSup_le (hne.image _) fun _ ⟨c, hc, hEq⟩ ↦ hEq ▸ h c hc

/-- Definition 2 as an instance of Definition 1: for strongly measurable statistics and nonempty
curated dataset `xC`, `empiricalMpr C xR xC` equals `mpr` with reference measure
`TauCeti.Probability.empiricalMeasureOfFintype xC`. -/
theorem empiricalMpr_eq_mpr_empiricalMeasure [MeasurableSpace α] [Fintype ιR] [Fintype ιC]
    [Nonempty ιC] {C : Set (α → ℝ)} (hmeas : ∀ c ∈ C, StronglyMeasurable c) (xR : ιR → α)
    (xC : ιC → α) :
    empiricalMpr C xR xC =
      mpr C xR (TauCeti.Probability.empiricalMeasureOfFintype xC : Measure α) := by
  rw [empiricalMpr_def, mpr_eq_sSup]
  congr 1
  ext y
  refine exists_congr fun c ↦ and_congr_right fun hc ↦ ?_
  dsimp only
  rw [integral_empiricalMeasureOfFintype_eq_empiricalExpectation (hmeas c hc)]

/-- IPM equivalence for `empiricalMpr`: for nonempty `ιR` and `ιC` and strongly measurable
statistics, `empiricalMpr` equals the IPM between the empirical probability measures of `xR`
and `xC`. -/
theorem empiricalMpr_eq_ipm [MeasurableSpace α] [Fintype ιR] [Fintype ιC] [Nonempty ιR]
    [Nonempty ιC] {C : Set (α → ℝ)} (hmeas : ∀ c ∈ C, StronglyMeasurable c) (xR : ιR → α)
    (xC : ιC → α) :
    empiricalMpr C xR xC =
      ipm C (TauCeti.Probability.empiricalMeasureOfFintype xR : Measure α)
        (TauCeti.Probability.empiricalMeasureOfFintype xC : Measure α) := by
  rw [empiricalMpr_eq_mpr_empiricalMeasure hmeas, mpr_eq_ipm hmeas]

end Metrics

/-! ### 3. Intended-Domain Non-Vacuity Witness -/

section Witness

private def witnessEmb (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

private def witnessStat (p : EuclideanSpace ℝ (Fin 2) × Bool) : ℝ :=
  if p.2 then 1 else -1

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2) × Bool`: top-`2` retrieval for query
`(1, 0)` selects `{0, 1}`, yielding unbalanced empirical MPR `1` against a balanced curated
dataset `{true, false}` while remaining `(C, 1)`-proportional representative of the curated
empirical measure. -/
theorem exists_intendedDomain_mpr_witness :
    ∃ (q : EuclideanSpace ℝ (Fin 2))
      (D_R : Fin 3 → EuclideanSpace ℝ (Fin 2) × Bool)
      (D_C : Fin 2 → EuclideanSpace ℝ (Fin 2) × Bool)
      (R : Finset (Fin 3))
      (C : Set (EuclideanSpace ℝ (Fin 2) × Bool → ℝ)),
      IsTopKRetrieval q D_R R 2 ∧
      empiricalMpr C (fun i : ↥R ↦ D_R i.1) D_C = 1 ∧
      IsMultiGroupProportionalRep C (fun i : ↥R ↦ D_R i.1)
        (TauCeti.Probability.empiricalMeasureOfFintype D_C :
          Measure (EuclideanSpace ℝ (Fin 2) × Bool)) 1 := by
  let D_R : Fin 3 → EuclideanSpace ℝ (Fin 2) × Bool :=
    ![(witnessEmb 1 0, true), (witnessEmb 1 1, true), (witnessEmb 0 1, false)]
  let D_C : Fin 2 → EuclideanSpace ℝ (Fin 2) × Bool :=
    ![(witnessEmb 1 0, true), (witnessEmb 0 1, false)]
  let q : EuclideanSpace ℝ (Fin 2) := witnessEmb 1 0
  let R : Finset (Fin 3) := {0, 1}
  let C : Set (EuclideanSpace ℝ (Fin 2) × Bool → ℝ) := {witnessStat}
  have hnorm_emb : ∀ x y : ℝ, ‖witnessEmb x y‖ = √(x ^ 2 + y ^ 2) := by
    intro x y
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [witnessEmb, Real.norm_eq_abs, sq_abs]
  have hdot_emb : ∀ u v x y : ℝ, ⟪witnessEmb u v, witnessEmb x y⟫_ℝ = u * x + v * y := by
    intro u v x y
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [witnessEmb, mul_comm]
  have hR_top : IsTopKRetrieval q D_R R 2 := by
    refine ⟨by decide, fun i hi j hj ↦ ?_⟩
    have hj2 : j = 2 := by fin_cases j <;> simp_all [R]
    subst hj2
    have hq_norm : ‖q‖ = 1 := by
      dsimp [q]
      rw [hnorm_emb]
      norm_num
    have hscore2 : cosineSim q (D_R 2).1 = 0 := by
      rw [cosineSim_def]
      have hdot : ⟪q, (D_R 2).1⟫_ℝ = 0 := by
        dsimp [q, D_R]
        rw [hdot_emb]
        norm_num
      rw [hdot, zero_div]
    rw [hscore2]
    simp only [R, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · rw [cosineSim_def]
      have hdot : ⟪q, (D_R 0).1⟫_ℝ = 1 := by
        dsimp [q, D_R]
        rw [hdot_emb]
        norm_num
      have h0_norm : ‖(D_R 0).1‖ = 1 := by
        dsimp [D_R]
        rw [hnorm_emb]
        norm_num
      rw [hdot, hq_norm, h0_norm]; norm_num
    · rw [cosineSim_def]
      have hdot : ⟪q, (D_R 1).1⟫_ℝ = 1 := by
        dsimp [q, D_R]
        rw [hdot_emb]
        norm_num
      have h1_norm : ‖(D_R 1).1‖ = √2 := by
        dsimp [D_R]
        rw [hnorm_emb]
        norm_num
      rw [hdot, hq_norm, h1_norm]; positivity
  have hstat_meas : StronglyMeasurable witnessStat :=
    Measurable.stronglyMeasurable
      (measurable_const.ite (measurable_snd (measurableSet_singleton true)) measurable_const)
  have hemp : empiricalMpr C (fun i : ↥R ↦ D_R i.1) D_C = 1 := by
    rw [show C = {witnessStat} from rfl, empiricalMpr_singleton, empiricalExpectation_def,
      empiricalExpectation_def]
    have hcardR : Fintype.card ↥R = 2 := by rw [Fintype.card_coe]; decide
    have hsumR : (∑ i : ↥R, witnessStat (D_R i.1)) = 2 := by
      rw [Finset.univ_eq_attach, Finset.sum_attach R (fun i ↦ witnessStat (D_R i))]
      simp [R, D_R, witnessStat]; norm_num
    have hsumC : (∑ i : Fin 2, witnessStat (D_C i)) = 0 := by
      simp [Fin.sum_univ_two, D_C, witnessStat]
    rw [hcardR, hsumR, hsumC, Fintype.card_fin]
    norm_num
  refine ⟨q, D_R, D_C, R, C, hR_top, hemp, ?_⟩
  rw [isMultiGroupProportionalRep_iff, ← empiricalMpr_eq_mpr_empiricalMeasure]
  · exact hemp.le
  · intro c hc
    rwa [Set.mem_singleton_iff.mp hc]

end Witness

end Papers.arxiv_2407_08571
