module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asier Estevan, Juan-José Minãna, Oscar
   Valero, "On fixed point theory in partially ordered sets and an application to asymptotic
   complexity of algorithms", arXiv:2401.13400 (v1), https://arxiv.org/abs/2401.13400, DOI:
   https://doi.org/10.1007/s13398-019-00691-8. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_13400.ComplexityMethod
public import Papers.arxiv_2401_13400.QuasiMetricFixedPoint

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Divide-and-Conquer Recurrences and Mergesort Erratum (Section 3)

Formalization of the divide-and-conquer recurrence, the Mergesort recurrence, their unification
under `compTech` and `compTech2` (`schT_from_compTech`),
and the Mergesort optimality and candidate discrepancies from Section 3 of Estevan, Miñana, and
Valero, *"On fixed point theory in partially ordered sets and an application to asymptotic
complexity of algorithms"*, `arXiv:2401.13400v1`, under standard Lean axioms.

## Main declarations

- **Shared complexity-subspace helpers**:
  `Papers.arxiv_2401_13400.tsum_inv_ne_top_of_inv_le_add`,
  `Papers.arxiv_2401_13400.inv_sum_add_sub_inv_sum_add_le'`,
  `Papers.arxiv_2401_13400.tsum_sum_ennreal`,
  `Papers.arxiv_2401_13400.isQuasiContraction_restrict_of_tsum_le`,
  `Papers.arxiv_2401_13400.existsUnique_fixedPoint_of_contraction_subspace`,
  `Papers.arxiv_2401_13400.isBigOmega_of_contraction_le_apply`,
  `Papers.arxiv_2401_13400.isBigO_of_contraction_apply_le`,
  `Papers.arxiv_2401_13400.from_compTech_of_contraction`.
- **Divide-and-conquer recurrence**:
  `Papers.arxiv_2401_13400.dcBase`,
  `Papers.arxiv_2401_13400.dcTop`,
  `Papers.arxiv_2401_13400.dcOp`,
  `Papers.arxiv_2401_13400.mem_fixedPoints_dcOp_iff`,
  `Papers.arxiv_2401_13400.schT_leftSmythComplete`,
  `Papers.arxiv_2401_13400.dcOp_isQuasiContractionWith`,
  `Papers.arxiv_2401_13400.schT_existsUnique_fixedPoint`,
  `Papers.arxiv_2401_13400.schT_isBigOmega`,
  `Papers.arxiv_2401_13400.schT_isBigO`,
  `Papers.arxiv_2401_13400.schT`,
  `Papers.arxiv_2401_13400.schT_from_compTech`.
- **Mergesort recurrence and candidate discrepancy**:
  `Papers.arxiv_2401_13400.one_lt_two_pnat`,
  `Papers.arxiv_2401_13400.halfNLog2`,
  `Papers.arxiv_2401_13400.nLog2`,
  `Papers.arxiv_2401_13400.mergesortCost`,
  `Papers.arxiv_2401_13400.mergesortOp`,
  `Papers.arxiv_2401_13400.mergesortCandidate`,
  `Papers.arxiv_2401_13400.mergesortCandidate_prefixed`,
  `Papers.arxiv_2401_13400.erratum_mergesortCandidate_not_postfixed`,
  `Papers.arxiv_2401_13400.erratum_mergesortCandidate_not_fixedPoint`,
  `Papers.arxiv_2401_13400.erratum_mergesort_iff_false`,
  `Papers.arxiv_2401_13400.mergesortExact`,
  `Papers.arxiv_2401_13400.mergesortExact_mem_fixedPoints`,
  `Papers.arxiv_2401_13400.mergesortExact_unique_fixedPoint`,
  `Papers.arxiv_2401_13400.mergesortLog2`,
  `Papers.arxiv_2401_13400.mergesortGlobalLog2`,
  `Papers.arxiv_2401_13400.mergesortExact_asymptotics`,
  `Papers.arxiv_2401_13400.erratum_mergesortExact_not_isBigO_globalLog2`.

## Source correspondence

- `main.tex` (Section 3, lines 702–762 & 924–927):
  - `\label{DCR}` (lines 704–709) and `\label{funct1}` (lines 714–722):
    `dcBase`, `dcTop`, `dcOp`, `mem_fixedPoints_dcOp_iff`.
  - `\label{SchT}` (lines 726–731): `schT_leftSmythComplete`, `dcOp_isQuasiContractionWith`,
    `schT_existsUnique_fixedPoint`, `schT_isBigOmega`, `schT_isBigO`, `schT`,
    `schT_from_compTech`.
  - `\label{DCRMerge}`, `\label{funct1M2}` (lines 702, 736–761):
    `mergesortCost`, `mergesortOp`, `mergesortCandidate`, `mergesortCandidate_prefixed`,
    `erratum_mergesortCandidate_not_postfixed`, `erratum_mergesortCandidate_not_fixedPoint`,
    `erratum_mergesort_iff_false`, `mergesortExact`, `mergesortExact_mem_fixedPoints`,
    `mergesortExact_unique_fixedPoint`, `mergesortLog2`, `mergesortGlobalLog2`,
    `mergesortExact_asymptotics`, `erratum_mergesortExact_not_isBigO_globalLog2`.

## Formalization Notes

- **Mergesort global logarithmic upper bound (`arXiv:2401.13400v1`, line 702)**:
  Line 702 states $f_M \in \mathcal{O}(f_{\log}) \cap \Omega(f_{\log})$ for the globally finite
  function $f_{\log}(1) = c$, $f_{\log}(n) = n \log_2(n)$ ($n > 1$). However, for the
  divide-and-conquer solution $f_{T_M} \in \mathcal{C}_{2, c}$ (which equals $\infty$ outside
  $\{1\} \cup \mathbb{N}_2$), only $f_{T_M} \in \Omega(f_{\log})$ holds
  (`mergesortExact_asymptotics`), whereas $f_{T_M} \notin \mathcal{O}(f_{\log})$ for every
  $c > 0$ (`erratum_mergesortExact_not_isBigO_globalLog2`, witnessed by $n = 2^{n_0} + 1$).
  On $\mathcal{C}_{2, c}$, comparing against the $\mathcal{C}_{2, c}$-restricted reference
  `mergesortLog2` restores $f_{T_M} \in \Omega(f_{\log, 2, c}) \cap \mathcal{O}(f_{\log, 2, c})$.
- **Mergesort candidate formula `\label{funct1M2}` (`arXiv:2401.13400v1`, lines 751–761)**:
  For the Mergesort recurrence $T_M(1) = c$, $T_M(n) = 2 T_M(n/2) + n/2$ ($n \in \mathbb{N}_2$,
  $c > 0$), the paper states that $g_1 \preceq_{d_{\mathcal{C}}} \Phi_{T_M}(g_1)$ and
  $\Phi_{T_M}(g_2) \preceq_{d_{\mathcal{C}}} g_2$ hold if and only if $g_1 = g_2 = g$, where
  $g(1) = c$, $g(n) = \frac{1}{2} n \log_2(n)$ on $\mathbb{N}_2$, and $g(n) = \infty$ otherwise.
  1. For every $c > 0$, this candidate $g$ satisfies $g \preceq_{d_{\mathcal{C}}} \Phi_{T_M}(g)$
     (`mergesortCandidate_prefixed`), yet fails $\Phi_{T_M}(g) \preceq_{d_{\mathcal{C}}} g$
     (`erratum_mergesortCandidate_not_postfixed`) and is not a fixed point of $\Phi_{T_M}$
     (`erratum_mergesortCandidate_not_fixedPoint`), because at $n = 2$ one has
     $g(2) = 1 < 2c + 1 = \Phi_{T_M}(g)(2)$. Moreover, pre- and post-fixed inequalities do not force
     $g_1 = g_2$ (`erratum_mergesort_iff_false`).
  2. **Repair**: The unique fixed point of $\Phi_{T_M}$ in $\mathcal{C}_{2, c}$ is
     $f_{T_M}(1) = c$, $f_{T_M}(n) = c n + \frac{1}{2} n \log_2(n)$ on $\mathbb{N}_2$, and
     $f_{T_M}(n) = \infty$ otherwise (`mergesortExact`, `mergesortExact_unique_fixedPoint`), which
     satisfies $f_{T_M} \in \Omega(g) \cap \mathcal{O}(g)$ and
     $f_{T_M} \in \Omega(f_{\log, 2, c}) \cap \mathcal{O}(f_{\log, 2, c})$
     (`mergesortExact_asymptotics`).
-/

@[expose] public section

open Filter Function Set PaperLib
open scoped ENNReal Topology

namespace Papers.arxiv_2401_13400

/-! ### Common `Metric.ComplexitySpace` and `ENNReal` Helpers -/

section Helpers

/-- Summability of $2^{-n} u(n)^{-1}$ from pointwise dominance by two `Metric.ComplexitySpace`
functions. -/
lemma tsum_inv_ne_top_of_inv_le_add (u : ℕ+ → ℝ≥0∞)
    (g₁ g₂ : Metric.ComplexitySpace) (hle : ∀ n : ℕ+, (u n)⁻¹ ≤ (g₁ n)⁻¹ + (g₂ n)⁻¹) :
    (∑' n : ℕ+, (2 : ℝ≥0∞)⁻¹ ^ (n : ℕ) * (u n)⁻¹) ≠ ⊤ := by
  have hsum_le :
      (∑' n : ℕ+, (2 : ℝ≥0∞)⁻¹ ^ (n : ℕ) * (u n)⁻¹) ≤
        (∑' n : ℕ+, (2 : ℝ≥0∞)⁻¹ ^ (n : ℕ) * (g₁ n)⁻¹) +
          (∑' n : ℕ+, (2 : ℝ≥0∞)⁻¹ ^ (n : ℕ) * (g₂ n)⁻¹) := by
    rw [← tsum_add]
    refine tsum_le_tsum fun n ↦ ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hle n) (by positivity)
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨g₁.tsum_inv_ne_top, g₂.tsum_inv_ne_top⟩)
    hsum_le

private lemma inv_add_sub_inv_add_le {a y z B : ℝ≥0∞}
    (ha_pos : a ≠ 0) (ha_top : a ≠ ⊤) (hy_pos : y ≠ 0) (hyz : y ≤ z) :
    (a * y + B)⁻¹ - (a * z + B)⁻¹ ≤ a⁻¹ * (y⁻¹ - z⁻¹) := by
  by_cases hB : B = ⊤
  · simp [hB]
  by_cases hz : z = ⊤
  · subst hz
    rw [ENNReal.mul_top ha_pos, top_add, ENNReal.inv_top, tsub_zero, tsub_zero]
    calc (a * y + B)⁻¹
        ≤ (a * y)⁻¹ := ENNReal.inv_le_inv' le_self_add
      _ = a⁻¹ * y⁻¹ := by rw [ENNReal.mul_inv (Or.inl ha_pos) (Or.inl ha_top), mul_comm]
  have hy_top : y ≠ ⊤ := ne_top_of_le_ne_top hz hyz
  have hz_pos : z ≠ 0 := (lt_of_lt_of_le (pos_iff_ne_zero.mpr hy_pos) hyz).ne'
  have hle1 : (a * z + B)⁻¹ ≤ (a * y + B)⁻¹ :=
    ENNReal.inv_le_inv' (add_le_add_left (mul_le_mul_right hyz a) B)
  have hle2 : z⁻¹ ≤ y⁻¹ := ENNReal.inv_le_inv' hyz
  have hfin1 : (a * y + B)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by positivity)
  have hfin2 : a⁻¹ * (y⁻¹ - z⁻¹) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr ha_pos)
      (ENNReal.sub_ne_top (ENNReal.inv_ne_top.mpr hy_pos))
  rw [← ENNReal.toReal_le_toReal (ENNReal.sub_ne_top hfin1) hfin2,
    ENNReal.toReal_sub_of_le hle1 hfin1, ENNReal.toReal_mul,
    ENNReal.toReal_sub_of_le hle2 (ENNReal.inv_ne_top.mpr hy_pos)]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_add (ENNReal.mul_ne_top ha_top hy_top) hB,
    ENNReal.toReal_add (ENNReal.mul_ne_top ha_top hz) hB,
    ENNReal.toReal_mul]
  have ha' : 0 < a.toReal := ENNReal.toReal_pos ha_pos ha_top
  have hy' : 0 < y.toReal := ENNReal.toReal_pos hy_pos hy_top
  have hz' : 0 < z.toReal := ENNReal.toReal_pos hz_pos hz
  have hyz' : y.toReal ≤ z.toReal := ENNReal.toReal_mono hz hyz
  have hB' : 0 ≤ B.toReal := ENNReal.toReal_nonneg
  have hyB : a.toReal * y.toReal + B.toReal ≠ 0 := by positivity
  have hzB : a.toReal * z.toReal + B.toReal ≠ 0 := by positivity
  have hlhs : (a.toReal * y.toReal + B.toReal)⁻¹ - (a.toReal * z.toReal + B.toReal)⁻¹ =
      a.toReal * (z.toReal - y.toReal) /
        ((a.toReal * y.toReal + B.toReal) * (a.toReal * z.toReal + B.toReal)) := by
    field_simp
    ring
  have hrhs : a.toReal⁻¹ * (y.toReal⁻¹ - z.toReal⁻¹) =
      a.toReal * (z.toReal - y.toReal) / ((a.toReal * y.toReal) * (a.toReal * z.toReal)) := by
    field_simp
  rw [hlhs, hrhs]
  refine div_le_div_of_nonneg_left (mul_nonneg ha'.le (sub_nonneg.mpr hyz')) (by positivity) ?_
  exact mul_le_mul (le_add_of_nonneg_right hB') (le_add_of_nonneg_right hB')
    (by positivity) (by positivity)

private lemma inv_sum_add_sub_inv_sum_add_le {ι : Type*} (s : Finset ι)
    (a y z : ι → ℝ≥0∞) (B M : ℝ≥0∞)
    (ha_pos : ∀ i ∈ s, a i ≠ 0) (ha_top : ∀ i ∈ s, a i ≠ ⊤)
    (hy_pos : ∀ i ∈ s, y i ≠ 0) (hyz : ∀ i ∈ s, y i ≤ z i)
    (haM : ∀ i ∈ s, (a i)⁻¹ ≤ M) :
    (∑ i ∈ s, a i * y i + B)⁻¹ - (∑ i ∈ s, a i * z i + B)⁻¹ ≤
      M * ∑ i ∈ s, ((y i)⁻¹ - (z i)⁻¹) := by
  classical
  induction s using Finset.induction_on generalizing B with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, Finset.sum_insert hj, mul_add]
    set Y := ∑ i ∈ s, a i * y i
    set Z := ∑ i ∈ s, a i * z i
    have hj_mem : j ∈ insert j s := Finset.mem_insert_self j s
    have h1 : (a j * y j + (Y + B))⁻¹ - (a j * z j + (Y + B))⁻¹ ≤
        M * ((y j)⁻¹ - (z j)⁻¹) := by
      refine (inv_add_sub_inv_add_le (ha_pos j hj_mem) (ha_top j hj_mem)
        (hy_pos j hj_mem) (hyz j hj_mem)).trans ?_
      exact mul_le_mul_of_nonneg_right (haM j hj_mem) (by positivity)
    have h2 : (Y + (a j * z j + B))⁻¹ - (Z + (a j * z j + B))⁻¹ ≤
        M * ∑ i ∈ s, ((y i)⁻¹ - (z i)⁻¹) :=
      ih (a j * z j + B)
        (fun i hi ↦ ha_pos i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ ha_top i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hy_pos i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hyz i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ haM i (Finset.mem_insert_of_mem hi))
    have heq1 : a j * y j + Y + B = a j * y j + (Y + B) := add_assoc _ _ _
    have heq2 : a j * z j + Y + B = a j * z j + (Y + B) := add_assoc _ _ _
    have heq3 : a j * z j + Y + B = Y + (a j * z j + B) := by ac_rfl
    have heq4 : a j * z j + Z + B = Z + (a j * z j + B) := by ac_rfl
    have htri : (a j * y j + Y + B)⁻¹ - (a j * z j + Z + B)⁻¹ ≤
        ((a j * y j + (Y + B))⁻¹ - (a j * z j + (Y + B))⁻¹) +
          ((Y + (a j * z j + B))⁻¹ - (Z + (a j * z j + B))⁻¹) := by
      rw [← heq1, ← heq2, ← heq3, ← heq4]
      exact tsub_le_tsub_add_tsub
    exact htri.trans (add_le_add h1 h2)

private lemma inv_sub_inv_max_eq (u v : ℝ≥0∞) :
    v⁻¹ - (max u v)⁻¹ = v⁻¹ - u⁻¹ := by
  rcases le_total u v with huv | hvu
  · rw [max_eq_right huv, tsub_self, tsub_eq_zero_of_le (ENNReal.inv_le_inv' huv)]
  · rw [max_eq_left hvu]

/-- Rescaled difference bound for reciprocals of weighted finite sums in `ℝ≥0∞`. -/
lemma inv_sum_add_sub_inv_sum_add_le' {ι : Type*} (s : Finset ι)
    (a x y : ι → ℝ≥0∞) (B M : ℝ≥0∞)
    (ha_pos : ∀ i ∈ s, a i ≠ 0) (ha_top : ∀ i ∈ s, a i ≠ ⊤)
    (hy_pos : ∀ i ∈ s, y i ≠ 0) (haM : ∀ i ∈ s, (a i)⁻¹ ≤ M) :
    (∑ i ∈ s, a i * y i + B)⁻¹ - (∑ i ∈ s, a i * x i + B)⁻¹ ≤
      M * ∑ i ∈ s, ((y i)⁻¹ - (x i)⁻¹) := by
  classical
  let z : ι → ℝ≥0∞ := fun i ↦ max (x i) (y i)
  have hsum_le : ∑ i ∈ s, a i * x i ≤ ∑ i ∈ s, a i * z i :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_right (le_max_left (x i) (y i)) (a i)
  have hinv1 : (∑ i ∈ s, a i * y i + B)⁻¹ - (∑ i ∈ s, a i * x i + B)⁻¹ ≤
      (∑ i ∈ s, a i * y i + B)⁻¹ - (∑ i ∈ s, a i * z i + B)⁻¹ :=
    tsub_le_tsub_left (ENNReal.inv_le_inv' (add_le_add_left hsum_le B)) _
  have hinv2 : (∑ i ∈ s, a i * y i + B)⁻¹ - (∑ i ∈ s, a i * z i + B)⁻¹ ≤
      M * ∑ i ∈ s, ((y i)⁻¹ - (z i)⁻¹) :=
    inv_sum_add_sub_inv_sum_add_le s a y z B M ha_pos ha_top hy_pos
      (fun i _ ↦ le_max_right (x i) (y i)) haM
  have hinv3 : ∑ i ∈ s, ((y i)⁻¹ - (z i)⁻¹) = ∑ i ∈ s, ((y i)⁻¹ - (x i)⁻¹) :=
    Finset.sum_congr rfl fun i _ ↦ inv_sub_inv_max_eq (x i) (y i)
  exact hinv1.trans (hinv2.trans_eq (congrArg (M * ·) hinv3))

/-- Interchange of `tsum` and finite `Finset.sum` in `ℝ≥0∞`. -/
lemma tsum_sum_ennreal {ι α : Type*} (s : Finset ι) (f : α → ι → ℝ≥0∞) :
    (∑' x : α, ∑ i ∈ s, f x i) = ∑ i ∈ s, ∑' x : α, f x i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    rw [tsum_add, ih]

private lemma dist_restrict_eq {R : Set Metric.ComplexitySpace} (f g : R) :
    Metric.restrictQuasiMetric Metric.ComplexitySpace.dist R f g =
      Metric.ComplexitySpace.dist (f : Metric.ComplexitySpace) (g : Metric.ComplexitySpace) := rfl

/-- Criterion for `Metric.IsQuasiContractionWith` on a complexity subspace via weighted
series. -/
lemma isQuasiContraction_restrict_of_tsum_le {R : Set Metric.ComplexitySpace}
    {Φ : R → R} {r : ℝ} (hr₀ : 0 ≤ r)
    (htsum : ∀ f g : R,
      (∑' n : ℕ+, (2 : ℝ≥0∞)⁻¹ ^ (n : ℕ) *
        (((Φ g : Metric.ComplexitySpace) n)⁻¹ - ((Φ f : Metric.ComplexitySpace) n)⁻¹)) ≤
      ENNReal.ofReal r *
        (∑' n : ℕ+, (2 : ℝ≥0∞)⁻¹ ^ (n : ℕ) *
          (((g : Metric.ComplexitySpace) n)⁻¹ - ((f : Metric.ComplexitySpace) n)⁻¹))) :
    Metric.IsQuasiContractionWith
      (Metric.restrictQuasiMetric Metric.ComplexitySpace.dist R) r Φ := by
  intro f g
  rw [dist_restrict_eq, dist_restrict_eq, Metric.ComplexitySpace.dist_def,
    Metric.ComplexitySpace.dist_def]
  have hsub_ne :
      (∑' n : ℕ+, (2 : ℝ≥0∞)⁻¹ ^ (n : ℕ) *
        (((g : Metric.ComplexitySpace) n)⁻¹ - ((f : Metric.ComplexitySpace) n)⁻¹)) ≠ ⊤ :=
    ne_top_of_le_ne_top (g : Metric.ComplexitySpace).tsum_inv_ne_top
      (tsum_le_tsum fun _ ↦ mul_le_mul_of_nonneg_left tsub_le_self (by positivity))
  have hprod_ne :
      ENNReal.ofReal r *
        (∑' n : ℕ+, (2 : ℝ≥0∞)⁻¹ ^ (n : ℕ) *
          (((g : Metric.ComplexitySpace) n)⁻¹ - ((f : Metric.ComplexitySpace) n)⁻¹)) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hsub_ne
  have hreal := ENNReal.toReal_mono hprod_ne (htsum f g)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hr₀] at hreal

/-- Unique fixed point of a strict quasi-contraction on a closed complexity subspace. -/
lemma existsUnique_fixedPoint_of_contraction_subspace {R : Set Metric.ComplexitySpace}
    (hR_closed : @IsClosed Metric.ComplexitySpace
      (Metric.weakMetricTopology (Metric.symmetrizeDist Metric.ComplexitySpace.dist)) R)
    {Φ : R → R} {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (hcon : Metric.IsQuasiContractionWith
      (Metric.restrictQuasiMetric Metric.ComplexitySpace.dist R) r Φ)
    {g₀ : R} (hg₀ : g₀ ≤ Φ g₀) :
    ∃! fStar : R, fStar ∈ Function.fixedPoints Φ := by
  have _ : Metric.IsSpecChainComplete
      (Metric.restrictQuasiMetric Metric.ComplexitySpace.dist R) :=
    Metric.ComplexitySpace.isSpecChainComplete_restrict_of_isClosed hR_closed
  let dR := Metric.restrictQuasiMetric Metric.ComplexitySpace.dist R
  have hg₀' : Metric.toForwardZeroDist dR g₀ ≤ Metric.toForwardZeroDist dR (Φ g₀) :=
    (Metric.ComplexitySpace.forwardZeroDistRestrictOrderIso R).symm.monotone hg₀
  obtain ⟨fStar, ⟨hfStar, _, _, _⟩, _⟩ :=
    hcon.existsUnique_fixedPoint_of_le_apply hr₀ hr₁ hg₀'
  refine ⟨fStar, hfStar, fun y hy ↦ ?_⟩
  have h1 : Metric.toForwardZeroDist dR y ≤ Metric.toForwardZeroDist dR fStar :=
    prop_cont2_prefixed_le hr₁ hcon (by rw [hy]) (by rw [hfStar])
  have h2 : Metric.toForwardZeroDist dR fStar ≤ Metric.toForwardZeroDist dR y :=
    prop_cont2_prefixed_le hr₁ hcon (by rw [hfStar]) (by rw [hy])
  exact (Metric.toForwardZeroDist dR).injective (le_antisymm h1 h2)

/-- Asymptotic lower bound $f^\star \in \Omega(g)$ for a fixed point of a strict
quasi-contraction from $g \preceq_{d_{\mathcal{C}}} \Phi(g)$. -/
lemma isBigOmega_of_contraction_le_apply {R : Set Metric.ComplexitySpace}
    {Φ : R → R} {r : ℝ} (hr₁ : r < 1)
    (hcon : Metric.IsQuasiContractionWith
      (Metric.restrictQuasiMetric Metric.ComplexitySpace.dist R) r Φ)
    {fStar g : R} (hfStar : fStar ∈ Function.fixedPoints Φ) (hg : g ≤ Φ g) :
    Metric.ComplexitySpace.IsBigOmega
      (fStar : Metric.ComplexitySpace) (g : Metric.ComplexitySpace) := by
  let dR := Metric.restrictQuasiMetric Metric.ComplexitySpace.dist R
  have hg' : Metric.toForwardZeroDist dR g ≤ Metric.toForwardZeroDist dR (Φ g) :=
    (Metric.ComplexitySpace.forwardZeroDistRestrictOrderIso R).symm.monotone hg
  have hf' : Metric.toForwardZeroDist dR (Φ fStar) ≤ Metric.toForwardZeroDist dR fStar := by
    rw [hfStar]
  exact Metric.ComplexitySpace.IsBigOmega.of_le
    ((Metric.ComplexitySpace.forwardZeroDistRestrictOrderIso R).symm.le_iff_le.mp
      (prop_cont2_prefixed_le hr₁ hcon hg' hf'))

/-- Asymptotic upper bound $f^\star \in \mathcal{O}(g)$ for a fixed point of a strict
quasi-contraction from $\Phi(g) \preceq_{d_{\mathcal{C}}} g$. -/
lemma isBigO_of_contraction_apply_le {R : Set Metric.ComplexitySpace}
    {Φ : R → R} {r : ℝ} (hr₁ : r < 1)
    (hcon : Metric.IsQuasiContractionWith
      (Metric.restrictQuasiMetric Metric.ComplexitySpace.dist R) r Φ)
    {fStar g : R} (hfStar : fStar ∈ Function.fixedPoints Φ) (hg : Φ g ≤ g) :
    Metric.ComplexitySpace.IsBigO
      (fStar : Metric.ComplexitySpace) (g : Metric.ComplexitySpace) := by
  let dR := Metric.restrictQuasiMetric Metric.ComplexitySpace.dist R
  have hf' : Metric.toForwardZeroDist dR fStar ≤ Metric.toForwardZeroDist dR (Φ fStar) := by
    rw [hfStar]
  have hg' : Metric.toForwardZeroDist dR (Φ g) ≤ Metric.toForwardZeroDist dR g :=
    (Metric.ComplexitySpace.forwardZeroDistRestrictOrderIso R).symm.monotone hg
  exact Metric.ComplexitySpace.IsBigO.of_le
    ((Metric.ComplexitySpace.forwardZeroDistRestrictOrderIso R).symm.le_iff_le.mp
      (prop_cont2_prefixed_le hr₁ hcon hf' hg'))

/-- Derivation of a sandwiched fixed point $f^\star \in \Omega(g) \cap \mathcal{O}(f)$ for
a strict quasi-contraction on a closed complexity subspace via `compTech2`. -/
lemma from_compTech_of_contraction {R : Set Metric.ComplexitySpace}
    (hR_closed : @IsClosed Metric.ComplexitySpace
      (Metric.weakMetricTopology (Metric.symmetrizeDist Metric.ComplexitySpace.dist)) R)
    {Φ : R → R} {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (hcon : Metric.IsQuasiContractionWith
      (Metric.restrictQuasiMetric Metric.ComplexitySpace.dist R) r Φ)
    {f g : R} (hg : g ≤ Φ g) (hf : Φ f ≤ f) :
    ∃ fStar ∈ Function.fixedPoints Φ,
      Metric.ComplexitySpace.IsBigOmega
          (fStar : Metric.ComplexitySpace) (g : Metric.ComplexitySpace) ∧
        Metric.ComplexitySpace.IsBigO
          (fStar : Metric.ComplexitySpace) (f : Metric.ComplexitySpace) := by
  let dR := Metric.restrictQuasiMetric Metric.ComplexitySpace.dist R
  have _ : Metric.IsSpecChainComplete dR :=
    Metric.ComplexitySpace.isSpecChainComplete_restrict_of_isClosed hR_closed
  obtain ⟨hmono_fwd, hcont⟩ := prop_cont2_mono_cont hr₀ hcon
  have hmono : Monotone Φ := fun x y hxy ↦
    (Metric.ComplexitySpace.forwardZeroDistRestrictOrderIso R).symm.le_iff_le.mp
      (hmono_fwd
        ((Metric.ComplexitySpace.forwardZeroDistRestrictOrderIso R).symm.monotone hxy))
  have hmono_orbit : Monotone fun n : ℕ ↦ Metric.toForwardZeroDist dR (Φ^[n] g) :=
    (Metric.ComplexitySpace.forwardZeroDistRestrictOrderIso R).symm.monotone.comp
      (hmono.monotone_iterate_of_le_map hg)
  have horb_fwd := prop_cont hcont hmono_orbit
  have horb : IsOrbitallyOrderContinuousAt Φ g := by
    intro u hu
    have hiter : ∀ m : ℕ,
        (fun p : Metric.ForwardZeroDist dR ↦
          Metric.toForwardZeroDist dR (Φ (Metric.ofForwardZeroDist dR p)))^[m]
          (Metric.toForwardZeroDist dR g) =
        Metric.toForwardZeroDist dR (Φ^[m] g) := by
      intro m
      induction m with
      | zero => rfl
      | succ k ih =>
        simp only [Function.iterate_succ_apply', ih, Metric.ofForwardZeroDist_toForwardZeroDist]
    have hu_fwd : IsLUB
        (Set.range fun n : ℕ ↦
          (fun p : Metric.ForwardZeroDist dR ↦
            Metric.toForwardZeroDist dR (Φ (Metric.ofForwardZeroDist dR p)))^[n]
            (Metric.toForwardZeroDist dR g))
        ((Metric.ComplexitySpace.forwardZeroDistRestrictOrderIso R).symm u) := by
      simp_rw [hiter]
      change IsLUB
        (Set.range
          ((Metric.ComplexitySpace.forwardZeroDistRestrictOrderIso R).symm ∘
            fun n : ℕ ↦ Φ^[n] g))
        ((Metric.ComplexitySpace.forwardZeroDistRestrictOrderIso R).symm u)
      rw [Set.range_comp]
      exact (Metric.ComplexitySpace.forwardZeroDistRestrictOrderIso R).symm.isLUB_image.mpr hu
    have hshifted :=
      horb_fwd ((Metric.ComplexitySpace.forwardZeroDistRestrictOrderIso R).symm u) hu_fwd
    have hfun2 :
        (fun n : ℕ ↦
          (fun p : Metric.ForwardZeroDist dR ↦
            Metric.toForwardZeroDist dR (Φ (Metric.ofForwardZeroDist dR p)))^[n + 1]
            (Metric.toForwardZeroDist dR g)) =
          fun n : ℕ ↦ Metric.toForwardZeroDist dR (Φ^[n + 1] g) :=
      funext fun n ↦ hiter (n + 1)
    rw [hfun2] at hshifted
    change IsLUB
      (Set.range fun n : ℕ ↦ Metric.toForwardZeroDist dR (Φ^[n + 1] g))
      (Metric.toForwardZeroDist dR
        (Φ (Metric.ofForwardZeroDist dR (Metric.toForwardZeroDist dR u))))
      at hshifted
    rw [Metric.ofForwardZeroDist_toForwardZeroDist] at hshifted
    change IsLUB
      (Set.range
        ((Metric.ComplexitySpace.forwardZeroDistRestrictOrderIso R).symm ∘
          fun n : ℕ ↦ Φ^[n + 1] g))
      ((Metric.ComplexitySpace.forwardZeroDistRestrictOrderIso R).symm (Φ u)) at hshifted
    rw [Set.range_comp] at hshifted
    exact (Metric.ComplexitySpace.forwardZeroDistRestrictOrderIso R).symm.isLUB_image.mp hshifted
  have hgf : g ≤ f :=
    (Metric.ComplexitySpace.forwardZeroDistRestrictOrderIso R).symm.le_iff_le.mp
      (prop_cont2_prefixed_le hr₁ hcon
        ((Metric.ComplexitySpace.forwardZeroDistRestrictOrderIso R).symm.monotone hg)
        ((Metric.ComplexitySpace.forwardZeroDistRestrictOrderIso R).symm.monotone hf))
  exact compTech2 hR_closed hmono hg horb hgf hf

end Helpers

/-! ### Divide-and-Conquer Recurrences and Theorem `SchT` -/

section DivideAndConquer

private lemma pnat_le_of_eq_pow {b n : ℕ+} (hpow : ∃ k : ℕ+, n = b ^ (k : ℕ)) :
    (b : ℕ) ≤ (n : ℕ) := by
  obtain ⟨k, rfl⟩ := hpow
  rw [PNat.pow_coe]
  exact Nat.le_self_pow k.ne_zero (b : ℕ)

private lemma dcTop_summable {c : ℝ} (hc : 0 < c) :
    (∑' n : ℕ+, (2 : ℝ≥0∞)⁻¹ ^ (n : ℕ) *
      (if n = 1 then ENNReal.ofReal c else ⊤)⁻¹) ≠ ⊤ := by
  have hsingle :
      (∑' n : ℕ+, (2 : ℝ≥0∞)⁻¹ ^ (n : ℕ) *
        (if n = 1 then ENNReal.ofReal c else ⊤)⁻¹) =
        (2 : ℝ≥0∞)⁻¹ ^ (1 : ℕ) * (ENNReal.ofReal c)⁻¹ := by
    refine tsum_eq_single 1 fun n hn ↦ ?_
    simp [hn]
  rw [hsingle]
  exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr two_ne_zero))
    (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hc).ne')

/-- Top element of `Metric.ComplexitySpace.dcSubspace b c`, equal to `c` at `1` and `⊤` on
all `n > 1`. -/
def dcTop (b : ℕ+) (c : ℝ) (hc : 0 < c) :
    Metric.ComplexitySpace.dcSubspace b c :=
  ⟨{ toFun := fun n ↦ if n = 1 then ENNReal.ofReal c else ⊤
     pos' := fun n ↦ by
       split_ifs
       · exact ENNReal.ofReal_pos.mpr hc
       · exact ENNReal.zero_lt_top
     summable' := by exact dcTop_summable hc },
   ⟨by simp, fun n hn _ ↦ by simp [hn.ne']⟩⟩

@[simp]
theorem dcTop_apply_one (b : ℕ+) (c : ℝ) (hc : 0 < c) :
    (dcTop b c hc : Metric.ComplexitySpace) 1 = ENNReal.ofReal c := by
  simp [dcTop]

@[simp]
theorem dcTop_apply_of_one_lt (b : ℕ+) (c : ℝ) (hc : 0 < c)
    {n : ℕ+} (hn : 1 < n) :
    (dcTop b c hc : Metric.ComplexitySpace) n = ⊤ := by
  simp [dcTop, hn.ne']

/-- Canonical base element $g_h \in \mathcal{C}_{b, c}$ equal to $c$ at $1$, $h(n)$ on
$\mathbb{N}_b$, and $\infty$ otherwise. -/
noncomputable def dcBase (b : ℕ+) (c : ℝ) (hc : 0 < c) (h : Metric.ComplexitySpace) :
    Metric.ComplexitySpace.dcSubspace b c := by
  classical
  refine ⟨{ toFun := fun n ↦
              if n = 1 then ENNReal.ofReal c
              else if ∃ k : ℕ+, n = b ^ (k : ℕ) then h n else ⊤
            pos' := fun n ↦ by
              split_ifs
              · exact ENNReal.ofReal_pos.mpr hc
              · exact h.pos n
              · exact ENNReal.zero_lt_top
            summable' := by
              exact tsum_inv_ne_top_of_inv_le_add _
                (dcTop b c hc : Metric.ComplexitySpace) h fun n ↦ by
                  split_ifs with h1 hpow
                  · simp [h1]
                  · exact le_add_of_nonneg_left (by positivity)
                  · simp },
    ⟨by simp, fun n hn hnot ↦ by simp [hn.ne', hnot]⟩⟩

@[simp]
theorem dcBase_apply_one (b : ℕ+) (c : ℝ) (hc : 0 < c) (h : Metric.ComplexitySpace) :
    (dcBase b c hc h : Metric.ComplexitySpace) 1 = ENNReal.ofReal c := by
  classical
  simp [dcBase]

@[simp]
theorem dcBase_apply_pow (b : ℕ+) (hb : 1 < b) (c : ℝ) (hc : 0 < c)
    (h : Metric.ComplexitySpace) (k : ℕ+) :
    (dcBase b c hc h : Metric.ComplexitySpace) (b ^ (k : ℕ)) = h (b ^ (k : ℕ)) := by
  classical
  have hgt : (1 : ℕ+) < b ^ (k : ℕ) := by
    rw [← PNat.coe_lt_coe, PNat.pow_coe, PNat.val_ofNat]
    exact one_lt_pow₀ hb k.ne_zero
  dsimp only [dcBase, Metric.ComplexitySpace.coe_mk]
  rw [ite_eq_right hgt.ne', ite_eq_left ⟨k, rfl⟩]

/-- Divide-and-conquer recurrence operator $\Phi_T : \mathcal{C}_{b, c} \to \mathcal{C}_{b, c}$
defined by $\Phi_T(f)(1) = c$, $\Phi_T(f)(n) = a f(n/b) + h(n)$ for $n \in \mathbb{N}_b$, and
$\Phi_T(f)(n) = \infty$ otherwise. -/
noncomputable def dcOp (a b : ℕ+) (c : ℝ) (hc : 0 < c) (h : Metric.ComplexitySpace)
    (f : Metric.ComplexitySpace.dcSubspace b c) : Metric.ComplexitySpace.dcSubspace b c := by
  classical
  refine ⟨{ toFun := fun n ↦
              if n = 1 then ENNReal.ofReal c
              else if hpow : ∃ k : ℕ+, n = b ^ (k : ℕ) then
                (a : ℝ≥0∞) * (f : Metric.ComplexitySpace)
                  ⟨(n : ℕ) / (b : ℕ), by exact Nat.div_pos (pnat_le_of_eq_pow hpow) b.pos⟩ + h n
              else ⊤
            pos' := fun n ↦ by
              split_ifs
              · exact ENNReal.ofReal_pos.mpr hc
              · exact lt_of_lt_of_le (h.pos n) le_add_self
              · exact ENNReal.zero_lt_top
            summable' := by
              exact tsum_inv_ne_top_of_inv_le_add _
                (dcTop b c hc : Metric.ComplexitySpace) h fun n ↦ by
                  split_ifs with h1 hpow
                  · simp [h1]
                  · exact (ENNReal.inv_le_inv' le_add_self).trans
                      (le_add_of_nonneg_left (by positivity))
                  · simp },
    ⟨by simp, fun n hn hnot ↦ by simp [hn.ne', hnot]⟩⟩

@[simp]
theorem dcOp_apply_one (a b : ℕ+) (c : ℝ) (hc : 0 < c) (h : Metric.ComplexitySpace)
    (f : Metric.ComplexitySpace.dcSubspace b c) :
    (dcOp a b c hc h f : Metric.ComplexitySpace) 1 = ENNReal.ofReal c := by
  classical
  simp [dcOp]

@[simp]
theorem dcOp_apply_pow (a b : ℕ+) (hb : 1 < b) (c : ℝ) (hc : 0 < c) (h : Metric.ComplexitySpace)
    (f : Metric.ComplexitySpace.dcSubspace b c) (k : ℕ+) :
    (dcOp a b c hc h f : Metric.ComplexitySpace) (b ^ (k : ℕ)) =
      (a : ℝ≥0∞) * (f : Metric.ComplexitySpace)
          ⟨(b : ℕ) ^ ((k : ℕ) - 1), pow_pos b.pos _⟩ +
        h (b ^ (k : ℕ)) := by
  classical
  have hgt : (1 : ℕ+) < b ^ (k : ℕ) := by
    rw [← PNat.coe_lt_coe, PNat.pow_coe, PNat.val_ofNat]
    exact one_lt_pow₀ hb k.ne_zero
  dsimp only [dcOp, Metric.ComplexitySpace.coe_mk]
  rw [ite_eq_right hgt.ne', dite_eq_left ⟨k, rfl⟩]
  have harg : (⟨((b ^ (k : ℕ) : ℕ+) : ℕ) / (b : ℕ),
      Nat.div_pos (Nat.le_of_dvd (pow_pos b.pos _) ⟨(b : ℕ) ^ ((k : ℕ) - 1), by
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero k.ne_zero
        rw [PNat.pow_coe, hm, Nat.succ_sub_one, pow_succ, mul_comm]⟩) b.pos⟩ : ℕ+) =
      ⟨(b : ℕ) ^ ((k : ℕ) - 1), pow_pos b.pos _⟩ := by
    apply PNat.eq
    rw [PNat.mk_coe, PNat.mk_coe, PNat.pow_coe]
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero k.ne_zero
    rw [hm, Nat.succ_sub_one, pow_succ, Nat.mul_div_cancel _ b.pos]
  rw [harg]

@[simp]
theorem dcOp_apply_of_not_pow (a b : ℕ+) (c : ℝ) (hc : 0 < c) (h : Metric.ComplexitySpace)
    (f : Metric.ComplexitySpace.dcSubspace b c) {n : ℕ+} (hn : 1 < n)
    (hnot : ¬ ∃ k : ℕ+, n = b ^ (k : ℕ)) :
    (dcOp a b c hc h f : Metric.ComplexitySpace) n = ⊤ := by
  classical
  dsimp only [dcOp, Metric.ComplexitySpace.coe_mk]
  rw [ite_eq_right hn.ne', dite_eq_right hnot]

/-- Fixed-point characterization for `dcOp`: $f \in \mathcal{C}_{b, c}$ is a fixed point of
`dcOp a b c hc h` if and only if $f$ satisfies the divide-and-conquer recurrence
$f(b^k) = a f(b^{k-1}) + h(b^k)$ for all $k \in \mathbb{N}^+$ (alongside $f(1) = c$). -/
theorem mem_fixedPoints_dcOp_iff (a b : ℕ+) (hb : 1 < b) (c : ℝ) (hc : 0 < c)
    (h : Metric.ComplexitySpace) (f : Metric.ComplexitySpace.dcSubspace b c) :
    f ∈ Function.fixedPoints (dcOp a b c hc h) ↔
      ∀ k : ℕ+, (f : Metric.ComplexitySpace) (b ^ (k : ℕ)) =
        (a : ℝ≥0∞) * (f : Metric.ComplexitySpace)
            ⟨(b : ℕ) ^ ((k : ℕ) - 1), pow_pos b.pos _⟩ +
          h (b ^ (k : ℕ)) := by
  rw [Function.mem_fixedPoints_iff, Subtype.ext_iff, DFunLike.ext_iff]
  constructor
  · intro hfix k
    simpa only [dcOp_apply_pow a b hb c hc h f k] using (hfix (b ^ (k : ℕ))).symm
  · intro hrec n
    rcases eq_or_lt_of_le (one_le : 1 ≤ n) with rfl | hn
    · rw [dcOp_apply_one, f.2.1]
    · by_cases hpow : ∃ k : ℕ+, n = b ^ (k : ℕ)
      · obtain ⟨k, rfl⟩ := hpow
        rw [dcOp_apply_pow a b hb c hc h f k, hrec k]
      · rw [dcOp_apply_of_not_pow a b c hc h f hn hpow, f.2.2 n hn hpow]

private lemma dcBase_le_dcOp (a b : ℕ+) (hb : 1 < b) (c : ℝ) (hc : 0 < c)
    (h : Metric.ComplexitySpace) (f : Metric.ComplexitySpace.dcSubspace b c) :
    dcBase b c hc h ≤ dcOp a b c hc h f := by
  intro n
  rcases eq_or_lt_of_le (one_le : 1 ≤ n) with rfl | hn
  · simp
  · by_cases hpow : ∃ k : ℕ+, n = b ^ (k : ℕ)
    · obtain ⟨k, rfl⟩ := hpow
      rw [dcBase_apply_pow b hb c hc h k, dcOp_apply_pow a b hb c hc h f k]
      exact le_add_self
    · classical
      have h1 : (dcBase b c hc h : Metric.ComplexitySpace) n = ⊤ :=
        (dcBase b c hc h).2.2 n hn hpow
      rw [h1, dcOp_apply_of_not_pow a b c hc h f hn hpow]

/-- Part 1 of Theorem `SchT`: $(\mathcal{C}_{b, c}, d_{\mathcal{C}})$ is left Smyth complete. -/
theorem schT_leftSmythComplete (b : ℕ+) (c : ℝ) :
    Metric.IsLeftSmythComplete
      (Metric.restrictQuasiMetric Metric.ComplexitySpace.dist
        (Metric.ComplexitySpace.dcSubspace b c)) :=
  Metric.ComplexitySpace.isLeftSmythComplete_restrict_of_isClosed
    (Metric.ComplexitySpace.isClosed_dcSubspace b c)

private lemma pnat_pow_pred_add_one_le {b : ℕ+} (hb : 1 < b) (k : ℕ+) :
    (b : ℕ) ^ ((k : ℕ) - 1) + 1 ≤ (b : ℕ) ^ (k : ℕ) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero k.ne_zero
  rw [hm, Nat.succ_sub_one, pow_succ]
  have hb2 : 2 ≤ (b : ℕ) := hb
  have hpos : 1 ≤ (b : ℕ) ^ m := Nat.one_le_pow m (b : ℕ) b.pos
  nlinarith

/-- Part 2 of Theorem `SchT`: `dcOp` is a $\frac{1}{2}$-quasi-contraction on
$(\mathcal{C}_{b, c}, d_{\mathcal{C}})$. -/
theorem dcOp_isQuasiContractionWith (a b : ℕ+) (ha : 1 < a) (hb : 1 < b)
    (c : ℝ) (hc : 0 < c) (h : Metric.ComplexitySpace) :
    Metric.IsQuasiContractionWith
      (Metric.restrictQuasiMetric Metric.ComplexitySpace.dist
        (Metric.ComplexitySpace.dcSubspace b c))
      (1 / 2) (dcOp a b c hc h) := by
  refine isQuasiContraction_restrict_of_tsum_le (by norm_num) fun f g ↦ ?_
  let φ : ℕ+ → ℕ+ := fun k ↦ ⟨(b : ℕ) ^ ((k : ℕ) - 1), pow_pos b.pos _⟩
  have hφ_inj : Function.Injective φ := by
    intro k₁ k₂ hk
    have hpow : (b : ℕ) ^ ((k₁ : ℕ) - 1) = (b : ℕ) ^ ((k₂ : ℕ) - 1) :=
      congrArg PNat.val hk
    have hsub : (k₁ : ℕ) - 1 = (k₂ : ℕ) - 1 := Nat.pow_right_injective hb hpow
    have hk₁ := k₁.pos
    have hk₂ := k₂.pos
    apply PNat.eq
    omega
  have ha_pos : (a : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr a.ne_zero
  have ha_top : (a : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top a
  have ha_inv_le : (a : ℝ≥0∞)⁻¹ ≤ 1 := by
    rw [ENNReal.inv_le_one]
    exact_mod_cast ha.le
  have hterm_pow : ∀ k : ℕ+,
      (2 : ℝ≥0∞)⁻¹ ^ ((b ^ (k : ℕ) : ℕ+) : ℕ) *
          (((dcOp a b c hc h g : Metric.ComplexitySpace) (b ^ (k : ℕ)))⁻¹ -
            ((dcOp a b c hc h f : Metric.ComplexitySpace) (b ^ (k : ℕ)))⁻¹) ≤
        ENNReal.ofReal (1 / 2) *
          ((2 : ℝ≥0∞)⁻¹ ^ (φ k : ℕ) *
            (((g : Metric.ComplexitySpace) (φ k))⁻¹ -
              ((f : Metric.ComplexitySpace) (φ k))⁻¹)) := fun k ↦ by
    rw [dcOp_apply_pow a b hb c hc h g k, dcOp_apply_pow a b hb c hc h f k]
    set x := (f : Metric.ComplexitySpace) (φ k)
    set y := (g : Metric.ComplexitySpace) (φ k)
    set z := max x y
    have hy_pos : y ≠ 0 := (g : Metric.ComplexitySpace).ne_zero (φ k)
    have hinv1 : ((a : ℝ≥0∞) * y + h (b ^ (k : ℕ)))⁻¹ -
        ((a : ℝ≥0∞) * x + h (b ^ (k : ℕ)))⁻¹ ≤
        ((a : ℝ≥0∞) * y + h (b ^ (k : ℕ)))⁻¹ -
          ((a : ℝ≥0∞) * z + h (b ^ (k : ℕ)))⁻¹ :=
      tsub_le_tsub_left
        (ENNReal.inv_le_inv' (add_le_add_left (mul_le_mul_right (le_max_left x y) _) _)) _
    have hinv2 : ((a : ℝ≥0∞) * y + h (b ^ (k : ℕ)))⁻¹ -
        ((a : ℝ≥0∞) * z + h (b ^ (k : ℕ)))⁻¹ ≤ (a : ℝ≥0∞)⁻¹ * (y⁻¹ - z⁻¹) :=
      inv_add_sub_inv_add_le ha_pos ha_top hy_pos (le_max_right x y)
    have hinv3 : (a : ℝ≥0∞)⁻¹ * (y⁻¹ - z⁻¹) ≤ y⁻¹ - x⁻¹ := by
      rw [inv_sub_inv_max_eq x y]
      simpa using mul_le_mul_of_nonneg_right ha_inv_le (by positivity)
    have hpow_le : (2 : ℝ≥0∞)⁻¹ ^ ((b ^ (k : ℕ) : ℕ+) : ℕ) ≤
        ENNReal.ofReal (1 / 2) * (2 : ℝ≥0∞)⁻¹ ^ (φ k : ℕ) := by
      have hhalf : ENNReal.ofReal (1 / 2) = (2 : ℝ≥0∞)⁻¹ := by
        rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
      rw [hhalf, ← pow_succ', PNat.pow_coe]
      exact pow_le_pow_of_le_one (by positivity) (by norm_num) (pnat_pow_pred_add_one_le hb k)
    calc (2 : ℝ≥0∞)⁻¹ ^ ((b ^ (k : ℕ) : ℕ+) : ℕ) *
            (((a : ℝ≥0∞) * y + h (b ^ (k : ℕ)))⁻¹ -
              ((a : ℝ≥0∞) * x + h (b ^ (k : ℕ)))⁻¹)
        ≤ (2 : ℝ≥0∞)⁻¹ ^ ((b ^ (k : ℕ) : ℕ+) : ℕ) * (y⁻¹ - x⁻¹) :=
          mul_le_mul_of_nonneg_left (hinv1.trans (hinv2.trans hinv3)) (by positivity)
      _ ≤ (ENNReal.ofReal (1 / 2) * (2 : ℝ≥0∞)⁻¹ ^ (φ k : ℕ)) * (y⁻¹ - x⁻¹) :=
          mul_le_mul_of_nonneg_right hpow_le (by positivity)
      _ = ENNReal.ofReal (1 / 2) * ((2 : ℝ≥0∞)⁻¹ ^ (φ k : ℕ) * (y⁻¹ - x⁻¹)) := by ring
  let ψ : ℕ+ → ℕ+ := fun k ↦ b ^ (k : ℕ)
  have hψ_inj : Function.Injective ψ := by
    intro k₁ k₂ hk
    exact PNat.eq (Nat.pow_right_injective hb (congrArg PNat.val hk))
  have hsupp : ∀ n : ℕ+, n ∉ Set.range ψ →
      (2 : ℝ≥0∞)⁻¹ ^ (n : ℕ) *
        (((dcOp a b c hc h g : Metric.ComplexitySpace) n)⁻¹ -
          ((dcOp a b c hc h f : Metric.ComplexitySpace) n)⁻¹) = 0 := by
    intro n hn
    rcases eq_or_lt_of_le (one_le : 1 ≤ n) with rfl | hn1
    · simp
    · have hnot : ¬ ∃ k : ℕ+, n = b ^ (k : ℕ) := fun ⟨k, hk⟩ ↦ hn ⟨k, hk.symm⟩
      simp [dcOp_apply_of_not_pow a b c hc h g hn1 hnot,
        dcOp_apply_of_not_pow a b c hc h f hn1 hnot]
  calc (∑' n : ℕ+, (2 : ℝ≥0∞)⁻¹ ^ (n : ℕ) *
          (((dcOp a b c hc h g : Metric.ComplexitySpace) n)⁻¹ -
            ((dcOp a b c hc h f : Metric.ComplexitySpace) n)⁻¹))
      = ∑' k : ℕ+, (2 : ℝ≥0∞)⁻¹ ^ (ψ k : ℕ) *
          (((dcOp a b c hc h g : Metric.ComplexitySpace) (ψ k))⁻¹ -
            ((dcOp a b c hc h f : Metric.ComplexitySpace) (ψ k))⁻¹) := by
        symm
        refine (tsum_range (fun n : ℕ+ ↦ (2 : ℝ≥0∞)⁻¹ ^ (n : ℕ) *
            (((dcOp a b c hc h g : Metric.ComplexitySpace) n)⁻¹ -
              ((dcOp a b c hc h f : Metric.ComplexitySpace) n)⁻¹)) hψ_inj).symm.trans ?_
        exact tsum_subtype_eq_of_support_subset (s := Set.range ψ)
          fun n hn ↦ by by_contra hnot; exact hn (hsupp n hnot)
    _ ≤ ∑' k : ℕ+, ENNReal.ofReal (1 / 2) *
          ((2 : ℝ≥0∞)⁻¹ ^ (φ k : ℕ) *
            (((g : Metric.ComplexitySpace) (φ k))⁻¹ -
              ((f : Metric.ComplexitySpace) (φ k))⁻¹)) :=
        tsum_le_tsum hterm_pow
    _ = ENNReal.ofReal (1 / 2) *
          ∑' k : ℕ+, (2 : ℝ≥0∞)⁻¹ ^ (φ k : ℕ) *
            (((g : Metric.ComplexitySpace) (φ k))⁻¹ -
              ((f : Metric.ComplexitySpace) (φ k))⁻¹) :=
        ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal (1 / 2) *
          ∑' n : ℕ+, (2 : ℝ≥0∞)⁻¹ ^ (n : ℕ) *
            (((g : Metric.ComplexitySpace) n)⁻¹ - ((f : Metric.ComplexitySpace) n)⁻¹) :=
        mul_le_mul_of_nonneg_left
          (tsum_comp_le_tsum_of_injective hφ_inj fun n ↦
            (2 : ℝ≥0∞)⁻¹ ^ (n : ℕ) *
              (((g : Metric.ComplexitySpace) n)⁻¹ - ((f : Metric.ComplexitySpace) n)⁻¹))
          (by positivity)

private lemma dcOp_fixedPoint_ne_top (a b : ℕ+) (hb : 1 < b) (c : ℝ) (hc : 0 < c)
    (h : Metric.ComplexitySpace) (hh : ∀ n : ℕ+, h n ≠ ⊤)
    {fStar : Metric.ComplexitySpace.dcSubspace b c}
    (hfStar : fStar ∈ Function.fixedPoints (dcOp a b c hc h)) :
    ∀ k : ℕ+, (fStar : Metric.ComplexitySpace) (b ^ (k : ℕ)) ≠ ⊤ := by
  have hrec := (mem_fixedPoints_dcOp_iff a b hb c hc h fStar).mp hfStar
  suffices hnat : ∀ m : ℕ, 0 < m → (fStar : Metric.ComplexitySpace) (b ^ m) ≠ ⊤ from
    fun k ↦ hnat k.1 k.2
  intro m
  induction m with
  | zero => intro hm; exact False.elim (lt_irrefl 0 hm)
  | succ j ih =>
    intro _
    let k : ℕ+ := ⟨j + 1, Nat.succ_pos j⟩
    have hk_rec := hrec k
    have hk_pow : (b ^ (j + 1) : ℕ+) = b ^ (k : ℕ) := rfl
    rw [hk_pow, hk_rec]
    refine ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top a) ?_, hh _⟩
    rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj
    · have h1 : (⟨(b : ℕ) ^ ((k : ℕ) - 1), pow_pos b.pos _⟩ : ℕ+) = (1 : ℕ+) :=
        PNat.eq (by simp [k])
      rw [h1, fStar.2.1]
      exact ENNReal.ofReal_ne_top
    · have hpow_eq : (⟨(b : ℕ) ^ ((k : ℕ) - 1), pow_pos b.pos _⟩ : ℕ+) = b ^ j :=
        PNat.eq (by simp [k])
      rw [hpow_eq]
      exact ih hj

/-- Part 3 of Theorem `SchT`: `dcOp` admits a unique fixed point $f_T \in \mathcal{C}_{b, c}$,
which solves the divide-and-conquer recurrence `\label{DCR}` and takes finite values on all
powers $b^k$. -/
theorem schT_existsUnique_fixedPoint (a b : ℕ+) (ha : 1 < a) (hb : 1 < b)
    (c : ℝ) (hc : 0 < c) (h : Metric.ComplexitySpace) (hh : ∀ n : ℕ+, h n ≠ ⊤) :
    ∃! fT : Metric.ComplexitySpace.dcSubspace b c,
      fT ∈ Function.fixedPoints (dcOp a b c hc h) ∧
        ∀ k : ℕ+, (fT : Metric.ComplexitySpace) (b ^ (k : ℕ)) ≠ ⊤ := by
  obtain ⟨fT, hfT, huniq⟩ := existsUnique_fixedPoint_of_contraction_subspace
    (Metric.ComplexitySpace.isClosed_dcSubspace b c) (by norm_num) (by norm_num)
    (dcOp_isQuasiContractionWith a b ha hb c hc h) (dcBase_le_dcOp a b hb c hc h _)
  exact ⟨fT, ⟨hfT, dcOp_fixedPoint_ne_top a b hb c hc h hh hfT⟩, fun y hy ↦ huniq y hy.1⟩

/-- Part 4 of Theorem `SchT`: if $g \in \mathcal{C}_{b, c}$ satisfies
$g \preceq_{d_{\mathcal{C}}} \Phi_T(g)$, then the unique fixed point $f_T$ satisfies
$f_T \in \Omega(g)$. -/
theorem schT_isBigOmega (a b : ℕ+) (ha : 1 < a) (hb : 1 < b)
    (c : ℝ) (hc : 0 < c) (h : Metric.ComplexitySpace)
    {fT g : Metric.ComplexitySpace.dcSubspace b c}
    (hfT : fT ∈ Function.fixedPoints (dcOp a b c hc h))
    (hg : g ≤ dcOp a b c hc h g) :
    Metric.ComplexitySpace.IsBigOmega
      (fT : Metric.ComplexitySpace) (g : Metric.ComplexitySpace) :=
  isBigOmega_of_contraction_le_apply (by norm_num)
    (dcOp_isQuasiContractionWith a b ha hb c hc h) hfT hg

/-- Part 5 of Theorem `SchT`: if $g \in \mathcal{C}_{b, c}$ satisfies
$\Phi_T(g) \preceq_{d_{\mathcal{C}}} g$, then the unique fixed point $f_T$ satisfies
$f_T \in \mathcal{O}(g)$. -/
theorem schT_isBigO (a b : ℕ+) (ha : 1 < a) (hb : 1 < b)
    (c : ℝ) (hc : 0 < c) (h : Metric.ComplexitySpace)
    {fT g : Metric.ComplexitySpace.dcSubspace b c}
    (hfT : fT ∈ Function.fixedPoints (dcOp a b c hc h))
    (hg : dcOp a b c hc h g ≤ g) :
    Metric.ComplexitySpace.IsBigO
      (fT : Metric.ComplexitySpace) (g : Metric.ComplexitySpace) :=
  isBigO_of_contraction_apply_le (by norm_num)
    (dcOp_isQuasiContractionWith a b ha hb c hc h) hfT hg

/-- Combined statement of Theorem `SchT`: left Smyth completeness of
$\mathcal{C}_{b, c}$, $\frac{1}{2}$-quasi-contractivity of $\Phi_T$, unique solution $f_T$,
and $\Omega(g)$ / $\mathcal{O}(g)$ bounds from pre- and post-fixed points. -/
theorem schT (a b : ℕ+) (ha : 1 < a) (hb : 1 < b)
    (c : ℝ) (hc : 0 < c) (h : Metric.ComplexitySpace) (hh : ∀ n : ℕ+, h n ≠ ⊤) :
    Metric.IsLeftSmythComplete
        (Metric.restrictQuasiMetric Metric.ComplexitySpace.dist
          (Metric.ComplexitySpace.dcSubspace b c)) ∧
      Metric.IsQuasiContractionWith
        (Metric.restrictQuasiMetric Metric.ComplexitySpace.dist
          (Metric.ComplexitySpace.dcSubspace b c))
        (1 / 2) (dcOp a b c hc h) ∧
      ∃! fT : Metric.ComplexitySpace.dcSubspace b c,
        fT ∈ Function.fixedPoints (dcOp a b c hc h) ∧
          (∀ k : ℕ+, (fT : Metric.ComplexitySpace) (b ^ (k : ℕ)) ≠ ⊤) ∧
          (∀ g : Metric.ComplexitySpace.dcSubspace b c,
            g ≤ dcOp a b c hc h g →
            Metric.ComplexitySpace.IsBigOmega
              (fT : Metric.ComplexitySpace) (g : Metric.ComplexitySpace)) ∧
          (∀ g : Metric.ComplexitySpace.dcSubspace b c,
            dcOp a b c hc h g ≤ g →
            Metric.ComplexitySpace.IsBigO
              (fT : Metric.ComplexitySpace) (g : Metric.ComplexitySpace)) := by
  refine ⟨schT_leftSmythComplete b c, dcOp_isQuasiContractionWith a b ha hb c hc h, ?_⟩
  obtain ⟨fT, ⟨hfT, hfin⟩, huniq⟩ := schT_existsUnique_fixedPoint a b ha hb c hc h hh
  refine ⟨fT, ⟨hfT, hfin, fun g hg ↦ schT_isBigOmega a b ha hb c hc h hfT hg,
    fun g hg ↦ schT_isBigO a b ha hb c hc h hfT hg⟩, fun y hy ↦ huniq y ⟨hy.1, hy.2.1⟩⟩

/-- Unification of Theorem `SchT` under `compTech` and `compTech2` (lines 924–927): given
$g, f \in \mathcal{C}_{b, c}$ with $g \preceq_{d_{\mathcal{C}}} \Phi_T(g)$ and
$\Phi_T(f) \preceq_{d_{\mathcal{C}}} f$, `compTech2` produces a fixed point
$f^\star \in \mathcal{C}_{b, c}$ with $f^\star \in \Omega(g) \cap \mathcal{O}(f)$. -/
theorem schT_from_compTech (a b : ℕ+) (ha : 1 < a) (hb : 1 < b)
    (c : ℝ) (hc : 0 < c) (h : Metric.ComplexitySpace)
    {f g : Metric.ComplexitySpace.dcSubspace b c}
    (hg : g ≤ dcOp a b c hc h g) (hf : dcOp a b c hc h f ≤ f) :
    ∃ fStar ∈ Function.fixedPoints (dcOp a b c hc h),
      Metric.ComplexitySpace.IsBigOmega
          (fStar : Metric.ComplexitySpace) (g : Metric.ComplexitySpace) ∧
        Metric.ComplexitySpace.IsBigO
          (fStar : Metric.ComplexitySpace) (f : Metric.ComplexitySpace) :=
  from_compTech_of_contraction (Metric.ComplexitySpace.isClosed_dcSubspace b c)
    (by norm_num) (by norm_num) (dcOp_isQuasiContractionWith a b ha hb c hc h) hg hf

end DivideAndConquer

/-! ### Mergesort Recurrence and Candidate Formula Discrepancy -/

section Mergesort

/-- Auxiliary real function $\frac{1}{2} n \log_2(n)$. -/
noncomputable def halfNLog2 (n : ℕ+) : ℝ :=
  (n : ℝ) * (Real.log (n : ℝ) / Real.log 2) / 2

/-- Auxiliary real function $n \log_2(n)$. -/
noncomputable def nLog2 (n : ℕ+) : ℝ :=
  (n : ℝ) * (Real.log (n : ℝ) / Real.log 2)

private lemma one_le_log2_of_one_lt {n : ℕ+} (hn : 1 < n) :
    1 ≤ Real.log (n : ℝ) / Real.log 2 := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [one_le_div hlog2]
  exact Real.log_le_log zero_lt_two hn2

private lemma halfNLog2_two_pow (k : ℕ+) :
    halfNLog2 ⟨2 ^ (k : ℕ), pow_pos zero_lt_two _⟩ = (k : ℝ) * (2 : ℝ) ^ ((k : ℕ) - 1) := by
  simp only [halfNLog2, PNat.mk_coe, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [mul_div_cancel_right₀ _ hlog2]
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero k.ne_zero
  rw [hm]
  simp only [Nat.succ_sub_one, Nat.cast_succ, pow_succ]
  ring

private lemma one_le_halfNLog2_of_one_lt {n : ℕ+} (hn : 1 < n) : 1 ≤ halfNLog2 n := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog := one_le_log2_of_one_lt hn
  dsimp only [halfNLog2]
  nlinarith

private lemma two_le_nLog2_of_one_lt {n : ℕ+} (hn : 1 < n) : 2 ≤ nLog2 n := by
  have h1 := one_le_halfNLog2_of_one_lt hn
  have heq : nLog2 n = 2 * halfNLog2 n := by dsimp only [nLog2, halfNLog2]; ring
  linarith

theorem one_lt_two_pnat : (1 : ℕ+) < 2 := by decide

/-- Inhomogeneous cost function $h_M(n) = n / 2$ for the Mergesort recurrence `\label{DCRMerge}`. -/
noncomputable def mergesortCost : Metric.ComplexitySpace :=
  Metric.ComplexitySpace.ofLowerBound (fun n : ℕ+ ↦ ENNReal.ofReal ((n : ℝ) / 2)) (1 / 2)
    (by norm_num) fun n ↦ ENNReal.ofReal_le_ofReal (by
      have hn : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (one_le : 1 ≤ n)
      linarith)

@[simp]
theorem mergesortCost_apply (n : ℕ+) :
    mergesortCost n = ENNReal.ofReal ((n : ℝ) / 2) := rfl

/-- Mergesort recurrence operator $\Phi_{T_M} : \mathcal{C}_{2, c} \to \mathcal{C}_{2, c}$. -/
noncomputable def mergesortOp (c : ℝ) (hc : 0 < c) :
    Metric.ComplexitySpace.dcSubspace 2 c →
      Metric.ComplexitySpace.dcSubspace 2 c :=
  dcOp 2 2 c hc mergesortCost

/-- Candidate function $g \in \mathcal{C}_{2, c}$ from equation `\label{funct1M2}` of the source
preprint, assigning $g(1) = c$, $g(n) = \frac{1}{2} n \log_2(n)$ on $\mathbb{N}_2$, and
$\infty$ otherwise. -/
noncomputable def mergesortCandidate (c : ℝ) (hc : 0 < c) :
    Metric.ComplexitySpace.dcSubspace 2 c := by
  classical
  refine ⟨{ toFun := fun n ↦
              if n = 1 then ENNReal.ofReal c
              else if ∃ k : ℕ+, n = (2 : ℕ+) ^ (k : ℕ) then ENNReal.ofReal (halfNLog2 n) else ⊤
            pos' := fun n ↦ by
              split_ifs with h1 hpow
              · exact ENNReal.ofReal_pos.mpr hc
              · have hn1 : 1 < n := lt_of_le_of_ne one_le (Ne.symm h1)
                exact ENNReal.ofReal_pos.mpr (by linarith [one_le_halfNLog2_of_one_lt hn1])
              · exact ENNReal.zero_lt_top
            summable' := by
              exact tsum_inv_ne_top_of_inv_le_add _
                (dcTop 2 c hc : Metric.ComplexitySpace) mergesortCost fun n ↦ by
                  split_ifs with h1 hpow
                  · simp [h1]
                  · have hn1 : 1 < n := lt_of_le_of_ne one_le (Ne.symm h1)
                    have hlog := one_le_log2_of_one_lt hn1
                    have hle_cost : mergesortCost n ≤ ENNReal.ofReal (halfNLog2 n) := by
                      rw [mergesortCost_apply]
                      refine ENNReal.ofReal_le_ofReal ?_
                      dsimp only [halfNLog2]
                      have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
                      nlinarith
                    exact (ENNReal.inv_le_inv' hle_cost).trans
                      (le_add_of_nonneg_left (by positivity))
                  · simp },
    ⟨by simp, fun n hn hnot ↦ by simp [hn.ne', hnot]⟩⟩

@[simp]
theorem mergesortCandidate_apply_one (c : ℝ) (hc : 0 < c) :
    (mergesortCandidate c hc : Metric.ComplexitySpace) 1 = ENNReal.ofReal c := by
  classical
  simp [mergesortCandidate]

@[simp]
theorem mergesortCandidate_apply_two_pow (c : ℝ) (hc : 0 < c) (k : ℕ+) :
    (mergesortCandidate c hc : Metric.ComplexitySpace) ((2 : ℕ+) ^ (k : ℕ)) =
      ENNReal.ofReal ((k : ℝ) * (2 : ℝ) ^ ((k : ℕ) - 1)) := by
  classical
  have hgt : (1 : ℕ+) < (2 : ℕ+) ^ (k : ℕ) := by
    rw [← PNat.coe_lt_coe, PNat.pow_coe, PNat.val_ofNat]
    exact one_lt_pow₀ one_lt_two_pnat k.ne_zero
  have hpow_eq : ((2 : ℕ+) ^ (k : ℕ)) = ⟨2 ^ (k : ℕ), pow_pos zero_lt_two _⟩ :=
    PNat.eq (by rw [PNat.pow_coe, PNat.mk_coe, PNat.val_ofNat])
  dsimp only [mergesortCandidate, Metric.ComplexitySpace.coe_mk]
  rw [ite_eq_right hgt.ne', ite_eq_left ⟨k, rfl⟩, hpow_eq, halfNLog2_two_pow]

/-- The candidate $g$ from `\label{funct1M2}` satisfies $g \preceq_{d_{\mathcal{C}}} \Phi_{T_M}(g)$.
-/
theorem mergesortCandidate_prefixed (c : ℝ) (hc : 0 < c) :
    mergesortCandidate c hc ≤ mergesortOp c hc (mergesortCandidate c hc) := by
  intro n
  rcases eq_or_lt_of_le (one_le : 1 ≤ n) with rfl | hn
  · simp [mergesortOp]
  · by_cases hpow : ∃ k : ℕ+, n = (2 : ℕ+) ^ (k : ℕ)
    · obtain ⟨k, rfl⟩ := hpow
      rw [mergesortCandidate_apply_two_pow, mergesortOp,
        dcOp_apply_pow 2 2 one_lt_two_pnat c hc mergesortCost (mergesortCandidate c hc) k,
        mergesortCost_apply]
      rcases eq_or_lt_of_le (one_le : 1 ≤ k) with rfl | hk1
      · have h1 :
            (⟨((2 : ℕ+) : ℕ) ^ (((1 : ℕ+) : ℕ) - 1), pow_pos (2 : ℕ+).pos _⟩ : ℕ+) =
              (1 : ℕ+) := rfl
        rw [h1, mergesortCandidate_apply_one]
        have htwo : ((2 : ℕ+) : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
        rw [htwo, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        simp only [PNat.val_ofNat, Nat.cast_one, Nat.sub_self, pow_zero, mul_one, pow_one]
        linarith
      · let km : ℕ+ := ⟨(k : ℕ) - 1, Nat.sub_pos_of_lt hk1⟩
        have hsub_eq :
            (⟨((2 : ℕ+) : ℕ) ^ ((k : ℕ) - 1), pow_pos (2 : ℕ+).pos _⟩ : ℕ+) =
              (2 : ℕ+) ^ (km : ℕ) :=
          PNat.eq (by simp [km, PNat.val_ofNat])
        rw [hsub_eq, mergesortCandidate_apply_two_pow]
        have htwo : ((2 : ℕ+) : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
        rw [htwo, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hk1_nat : 1 < (k : ℕ) := hk1
        have hpow_coe : ((((2 : ℕ+) ^ (k : ℕ) : ℕ+) : ℕ) : ℝ) = (2 : ℝ) ^ (k : ℕ) := by
          rw [PNat.pow_coe, PNat.val_ofNat, Nat.cast_pow, Nat.cast_ofNat]
        rw [hpow_coe]
        obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (k : ℕ) - 2 + 1 ≠ 0)
        have hk_eq : (k : ℕ) = j + 2 := by omega
        have hkm_eq : (km : ℕ) = j + 1 := by simp [km]; omega
        rw [hk_eq, hkm_eq]
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
          show j + 2 = (j + 1) + 1 from rfl, pow_succ]
        exact le_of_eq (by ring)
    · have h1 : (mergesortCandidate c hc : Metric.ComplexitySpace) n = ⊤ :=
        (mergesortCandidate c hc).2.2 n hn hpow
      rw [h1, mergesortOp, dcOp_apply_of_not_pow _ _ _ _ _ _ hn hpow]

/-- Erratum counterexample (`\label{funct1M2}`, lines 751–761): for every $c > 0$, the candidate
$g$ defined in equation `\label{funct1M2}` fails $\Phi_{T_M}(g) \preceq_{d_{\mathcal{C}}} g$,
because at $n = 2$ one has $g(2) = 1 < 2c + 1 = \Phi_{T_M}(g)(2)$. -/
theorem erratum_mergesortCandidate_not_postfixed (c : ℝ) (hc : 0 < c) :
    ¬ (mergesortOp c hc (mergesortCandidate c hc) ≤ mergesortCandidate c hc) := by
  intro hle
  have h2 := hle 2
  have h1 :
      (⟨((2 : ℕ+) : ℕ) ^ (((1 : ℕ+) : ℕ) - 1), pow_pos (2 : ℕ+).pos _⟩ : ℕ+) = (1 : ℕ+) := rfl
  have hlhs : (mergesortOp c hc (mergesortCandidate c hc) : Metric.ComplexitySpace) 2 =
      ENNReal.ofReal (2 * c + 1) := by
    change (mergesortOp c hc (mergesortCandidate c hc) : Metric.ComplexitySpace)
        ((2 : ℕ+) ^ ((1 : ℕ+) : ℕ)) = ENNReal.ofReal (2 * c + 1)
    rw [mergesortOp,
      dcOp_apply_pow 2 2 one_lt_two_pnat c hc mergesortCost (mergesortCandidate c hc) 1,
      mergesortCost_apply, h1, mergesortCandidate_apply_one]
    have htwo : ((2 : ℕ+) : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    rw [htwo, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    simp
  have hrhs : (mergesortCandidate c hc : Metric.ComplexitySpace) 2 = ENNReal.ofReal 1 := by
    change (mergesortCandidate c hc : Metric.ComplexitySpace) ((2 : ℕ+) ^ ((1 : ℕ+) : ℕ)) =
      ENNReal.ofReal 1
    rw [mergesortCandidate_apply_two_pow]
    simp
  rw [hlhs, hrhs, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  linarith

/-- Erratum counterexample (`\label{funct1M2}`, lines 751–761): for every $c > 0$, the candidate
$g$ in equation `\label{funct1M2}` is not a fixed point of $\Phi_{T_M}$. -/
theorem erratum_mergesortCandidate_not_fixedPoint (c : ℝ) (hc : 0 < c) :
    mergesortCandidate c hc ∉ Function.fixedPoints (mergesortOp c hc) := by
  intro hfix
  have hle : mergesortOp c hc (mergesortCandidate c hc) ≤ mergesortCandidate c hc := by
    rw [hfix]
  exact erratum_mergesortCandidate_not_postfixed c hc hle

/-- Erratum refutation of the biconditional claim at lines 751–761: for every $c > 0$, the
pair $(g_1, g_2) = (g, \top_{\mathcal{C}_{2, c}})$ satisfies
$g_1 \preceq_{d_{\mathcal{C}}} \Phi_{T_M}(g_1)$ and
$\Phi_{T_M}(g_2) \preceq_{d_{\mathcal{C}}} g_2$ with $g_1 \ne g_2$, while $(g, g)$ fails the
biconditional's right-hand side. -/
theorem erratum_mergesort_iff_false (c : ℝ) (hc : 0 < c) :
    ¬ (∀ g₁ g₂ : Metric.ComplexitySpace.dcSubspace 2 c,
      (g₁ ≤ mergesortOp c hc g₁ ∧ mergesortOp c hc g₂ ≤ g₂) ↔
        (g₁ = g₂ ∧ g₁ = mergesortCandidate c hc)) := by
  intro hiff
  have hpost := (hiff (mergesortCandidate c hc) (mergesortCandidate c hc)).mpr ⟨rfl, rfl⟩
  exact erratum_mergesortCandidate_not_postfixed c hc hpost.2

/-- Repaired exact solution $f_{T_M} \in \mathcal{C}_{2, c}$ to the Mergesort recurrence
`\label{DCRMerge}`, given by $f_{T_M}(1) = c$, $f_{T_M}(n) = c n + \frac{1}{2} n \log_2(n)$
for $n \in \mathbb{N}_2$, and $f_{T_M}(n) = \infty$ otherwise. -/
noncomputable def mergesortExact (c : ℝ) (hc : 0 < c) :
    Metric.ComplexitySpace.dcSubspace 2 c := by
  classical
  refine ⟨{ toFun := fun n ↦
              if n = 1 then ENNReal.ofReal c
              else if ∃ k : ℕ+, n = (2 : ℕ+) ^ (k : ℕ) then
                ENNReal.ofReal (c * (n : ℝ) + halfNLog2 n)
              else ⊤
            pos' := fun n ↦ by
              split_ifs with h1 hpow
              · exact ENNReal.ofReal_pos.mpr hc
              · have hn1 : 1 < n := lt_of_le_of_ne one_le (Ne.symm h1)
                have hhalf := one_le_halfNLog2_of_one_lt hn1
                have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
                exact ENNReal.ofReal_pos.mpr (by nlinarith)
              · exact ENNReal.zero_lt_top
            summable' := by
              exact tsum_inv_ne_top_of_inv_le_add _
                (dcTop 2 c hc : Metric.ComplexitySpace) mergesortCost fun n ↦ by
                  split_ifs with h1 hpow
                  · simp [h1]
                  · have hn1 : 1 < n := lt_of_le_of_ne one_le (Ne.symm h1)
                    have hlog := one_le_log2_of_one_lt hn1
                    have hle_cost :
                        mergesortCost n ≤ ENNReal.ofReal (c * (n : ℝ) + halfNLog2 n) := by
                      rw [mergesortCost_apply]
                      refine ENNReal.ofReal_le_ofReal ?_
                      dsimp only [halfNLog2]
                      have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
                      nlinarith
                    exact (ENNReal.inv_le_inv' hle_cost).trans
                      (le_add_of_nonneg_left (by positivity))
                  · simp },
    ⟨by simp, fun n hn hnot ↦ by simp [hn.ne', hnot]⟩⟩

@[simp]
theorem mergesortExact_apply_one (c : ℝ) (hc : 0 < c) :
    (mergesortExact c hc : Metric.ComplexitySpace) 1 = ENNReal.ofReal c := by
  classical
  simp [mergesortExact]

@[simp]
theorem mergesortExact_apply_two_pow (c : ℝ) (hc : 0 < c) (k : ℕ+) :
    (mergesortExact c hc : Metric.ComplexitySpace) ((2 : ℕ+) ^ (k : ℕ)) =
      ENNReal.ofReal (c * (2 : ℝ) ^ (k : ℕ) + (k : ℝ) * (2 : ℝ) ^ ((k : ℕ) - 1)) := by
  classical
  have hgt : (1 : ℕ+) < (2 : ℕ+) ^ (k : ℕ) := by
    rw [← PNat.coe_lt_coe, PNat.pow_coe, PNat.val_ofNat]
    exact one_lt_pow₀ one_lt_two_pnat k.ne_zero
  have hpow_eq : ((2 : ℕ+) ^ (k : ℕ)) = ⟨2 ^ (k : ℕ), pow_pos zero_lt_two _⟩ :=
    PNat.eq (by rw [PNat.pow_coe, PNat.mk_coe, PNat.val_ofNat])
  dsimp only [mergesortExact, Metric.ComplexitySpace.coe_mk]
  rw [ite_eq_right hgt.ne', ite_eq_left ⟨k, rfl⟩, hpow_eq, halfNLog2_two_pow]
  simp

/-- `mergesortExact c hc` is a fixed point of `mergesortOp c hc` in $\mathcal{C}_{2, c}$ (and
hence solves the Mergesort recurrence `\label{DCRMerge}`). -/
theorem mergesortExact_mem_fixedPoints (c : ℝ) (hc : 0 < c) :
    mergesortExact c hc ∈ Function.fixedPoints (mergesortOp c hc) := by
  rw [mergesortOp, mem_fixedPoints_dcOp_iff 2 2 one_lt_two_pnat c hc mergesortCost]
  intro k
  rw [mergesortExact_apply_two_pow, mergesortCost_apply]
  rcases eq_or_lt_of_le (one_le : 1 ≤ k) with rfl | hk1
  · have h1 :
        (⟨((2 : ℕ+) : ℕ) ^ (((1 : ℕ+) : ℕ) - 1), pow_pos (2 : ℕ+).pos _⟩ : ℕ+) =
          (1 : ℕ+) := rfl
    rw [h1, mergesortExact_apply_one]
    have htwo : ((2 : ℕ+) : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    rw [htwo, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    simp only [PNat.val_ofNat, pow_one, Nat.cast_one, Nat.sub_self, pow_zero, mul_one]
    ring
  · let km : ℕ+ := ⟨(k : ℕ) - 1, Nat.sub_pos_of_lt hk1⟩
    have hsub_eq :
        (⟨((2 : ℕ+) : ℕ) ^ ((k : ℕ) - 1), pow_pos (2 : ℕ+).pos _⟩ : ℕ+) =
          (2 : ℕ+) ^ (km : ℕ) :=
      PNat.eq (by simp [km, PNat.val_ofNat])
    rw [hsub_eq, mergesortExact_apply_two_pow]
    have htwo : ((2 : ℕ+) : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    rw [htwo, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    have hk1_nat : 1 < (k : ℕ) := hk1
    have hpow_coe : ((((2 : ℕ+) ^ (k : ℕ) : ℕ+) : ℕ) : ℝ) = (2 : ℝ) ^ (k : ℕ) := by
      rw [PNat.pow_coe, PNat.val_ofNat, Nat.cast_pow, Nat.cast_ofNat]
    rw [hpow_coe]
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (k : ℕ) - 2 + 1 ≠ 0)
    have hk_eq : (k : ℕ) = j + 2 := by omega
    have hkm_eq : (km : ℕ) = j + 1 := by simp [km]; omega
    rw [hk_eq, hkm_eq]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
      show j + 2 = (j + 1) + 1 from rfl, pow_succ]
    ring

/-- `mergesortExact c hc` is the unique fixed point of `mergesortOp c hc` in
$\mathcal{C}_{2, c}$. -/
theorem mergesortExact_unique_fixedPoint (c : ℝ) (hc : 0 < c) :
    Function.fixedPoints (mergesortOp c hc) = {mergesortExact c hc} := by
  obtain ⟨fT, ⟨hfT, _⟩, huniq⟩ := schT_existsUnique_fixedPoint
    2 2 one_lt_two_pnat one_lt_two_pnat c hc mergesortCost (fun _ ↦ ENNReal.ofReal_ne_top)
  have heq : mergesortExact c hc = fT :=
    huniq (mergesortExact c hc) ⟨mergesortExact_mem_fixedPoints c hc, fun k ↦ by
      rw [mergesortExact_apply_two_pow]; exact ENNReal.ofReal_ne_top⟩
  rw [heq]
  ext y
  rw [Set.mem_singleton_iff]
  exact ⟨fun hy ↦ huniq y ⟨hy, dcOp_fixedPoint_ne_top
    2 2 one_lt_two_pnat c hc mergesortCost (fun _ ↦ ENNReal.ofReal_ne_top) hy⟩,
    fun hy ↦ hy ▸ hfT⟩

/-- Logarithmic reference function in $\mathcal{C}_{2, c}$ equal to $c$ at $1$, $n \log_2(n)$
on $\mathbb{N}_2$, and $\infty$ otherwise. -/
noncomputable def mergesortLog2 (c : ℝ) (hc : 0 < c) :
    Metric.ComplexitySpace.dcSubspace 2 c := by
  classical
  refine ⟨{ toFun := fun n ↦
              if n = 1 then ENNReal.ofReal c
              else if ∃ k : ℕ+, n = (2 : ℕ+) ^ (k : ℕ) then ENNReal.ofReal (nLog2 n) else ⊤
            pos' := fun n ↦ by
              split_ifs with h1 hpow
              · exact ENNReal.ofReal_pos.mpr hc
              · exact ENNReal.ofReal_pos.mpr
                  (by linarith [two_le_nLog2_of_one_lt (lt_of_le_of_ne one_le (Ne.symm h1))])
              · exact ENNReal.zero_lt_top
            summable' := by
              exact tsum_inv_ne_top_of_inv_le_add _
                (dcTop 2 c hc : Metric.ComplexitySpace) mergesortCost fun n ↦ by
                  split_ifs with h1 hpow
                  · simp [h1]
                  · have hn1 : 1 < n := lt_of_le_of_ne one_le (Ne.symm h1)
                    have hlog := one_le_log2_of_one_lt hn1
                    have hle_cost : mergesortCost n ≤ ENNReal.ofReal (nLog2 n) := by
                      rw [mergesortCost_apply]
                      refine ENNReal.ofReal_le_ofReal ?_
                      dsimp only [nLog2]
                      have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
                      nlinarith
                    exact (ENNReal.inv_le_inv' hle_cost).trans
                      (le_add_of_nonneg_left (by positivity))
                  · simp },
    ⟨by simp, fun n hn hnot ↦ by simp [hn.ne', hnot]⟩⟩

/-- Global logarithmic reference function $f_{\log} \in \mathcal{C}$ (line 702) equal to $c$ at
$1$ and $n \log_2(n)$ for all $n > 1$. -/
noncomputable def mergesortGlobalLog2 (c : ℝ) (hc : 0 < c) : Metric.ComplexitySpace :=
  Metric.ComplexitySpace.ofLowerBound
    (fun n : ℕ+ ↦ if n = 1 then ENNReal.ofReal c else ENNReal.ofReal (nLog2 n))
    (min c 2) (lt_min hc zero_lt_two) fun n ↦ by
      split_ifs with h1
      · exact ENNReal.ofReal_le_ofReal (min_le_left c 2)
      · exact ENNReal.ofReal_le_ofReal
          ((min_le_right c 2).trans
            (two_le_nLog2_of_one_lt (lt_of_le_of_ne one_le (Ne.symm h1))))

/-- Asymptotic optimality of the Mergesort solution `mergesortExact c hc`: for every $c > 0$,
$f_{T_M} \in \Omega(g) \cap \mathcal{O}(g)$ (where $g$ is `\label{funct1M2}`),
$f_{T_M} \in \Omega(f_{\log, 2, c}) \cap \mathcal{O}(f_{\log, 2, c})$, and
$f_{T_M} \in \Omega(f_{\log})$. -/
theorem mergesortExact_asymptotics (c : ℝ) (hc : 0 < c) :
    Metric.ComplexitySpace.IsBigOmega
        (mergesortExact c hc : Metric.ComplexitySpace)
        (mergesortCandidate c hc : Metric.ComplexitySpace) ∧
      Metric.ComplexitySpace.IsBigO
        (mergesortExact c hc : Metric.ComplexitySpace)
        (mergesortCandidate c hc : Metric.ComplexitySpace) ∧
      Metric.ComplexitySpace.IsBigOmega
        (mergesortExact c hc : Metric.ComplexitySpace)
        (mergesortLog2 c hc : Metric.ComplexitySpace) ∧
      Metric.ComplexitySpace.IsBigO
        (mergesortExact c hc : Metric.ComplexitySpace)
        (mergesortLog2 c hc : Metric.ComplexitySpace) ∧
      Metric.ComplexitySpace.IsBigOmega
        (mergesortExact c hc : Metric.ComplexitySpace) (mergesortGlobalLog2 c hc) := by
  classical
  have hcand_le : mergesortCandidate c hc ≤ mergesortExact c hc := by
    intro n
    rcases eq_or_lt_of_le (one_le : 1 ≤ n) with rfl | hn
    · simp
    · by_cases hpow : ∃ k : ℕ+, n = (2 : ℕ+) ^ (k : ℕ)
      · obtain ⟨k, rfl⟩ := hpow
        rw [mergesortCandidate_apply_two_pow, mergesortExact_apply_two_pow]
        exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (by positivity))
      · rw [(mergesortCandidate c hc).2.2 n hn hpow, (mergesortExact c hc).2.2 n hn hpow]
  have hcand_O : Metric.ComplexitySpace.IsBigO
      (mergesortExact c hc : Metric.ComplexitySpace)
      (mergesortCandidate c hc : Metric.ComplexitySpace) := by
    refine ⟨2 * c + 1, by linarith, 1, fun n _ ↦ ?_⟩
    rcases eq_or_lt_of_le (one_le : 1 ≤ n) with rfl | hn
    · rw [mergesortExact_apply_one, mergesortCandidate_apply_one,
        ← ENNReal.ofReal_mul (by linarith)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith)
    · by_cases hpow : ∃ k : ℕ+, n = (2 : ℕ+) ^ (k : ℕ)
      · obtain ⟨k, rfl⟩ := hpow
        rw [mergesortExact_apply_two_pow, mergesortCandidate_apply_two_pow,
          ← ENNReal.ofReal_mul (by linarith)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (one_le : 1 ≤ k)
        have h2pow : (2 : ℝ) ^ (k : ℕ) = 2 * (2 : ℝ) ^ ((k : ℕ) - 1) := by
          obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero k.ne_zero
          rw [hm, Nat.succ_sub_one, pow_succ]
          ring
        rw [h2pow]
        have hnonneg : 0 ≤ c * (2 : ℝ) ^ ((k : ℕ) - 1) := by positivity
        nlinarith
      · rw [(mergesortExact c hc).2.2 n hn hpow, (mergesortCandidate c hc).2.2 n hn hpow,
          ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by linarith)).ne']
  have hlog_Omega : Metric.ComplexitySpace.IsBigOmega
      (mergesortExact c hc : Metric.ComplexitySpace)
      (mergesortLog2 c hc : Metric.ComplexitySpace) := by
    refine ⟨1 / 2, by norm_num, 2, fun n hn ↦ ?_⟩
    have hn1 : (1 : ℕ+) < n := lt_of_lt_of_le one_lt_two_pnat hn
    by_cases hpow : ∃ k : ℕ+, n = (2 : ℕ+) ^ (k : ℕ)
    · dsimp only [mergesortExact, mergesortLog2, Metric.ComplexitySpace.coe_mk]
      rw [ite_eq_right hn1.ne', ite_eq_left hpow,
        ite_eq_right hn1.ne', ite_eq_left hpow,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      refine ENNReal.ofReal_le_ofReal ?_
      dsimp only [nLog2, halfNLog2]
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
      linarith [mul_nonneg hc.le hn0]
    · rw [(mergesortLog2 c hc).2.2 n hn1 hpow, (mergesortExact c hc).2.2 n hn1 hpow,
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by norm_num)).ne']
  have hlog_O : Metric.ComplexitySpace.IsBigO
      (mergesortExact c hc : Metric.ComplexitySpace)
      (mergesortLog2 c hc : Metric.ComplexitySpace) := by
    refine ⟨c + 1 / 2, by linarith, 2, fun n hn ↦ ?_⟩
    have hn1 : (1 : ℕ+) < n := lt_of_lt_of_le one_lt_two_pnat hn
    by_cases hpow : ∃ k : ℕ+, n = (2 : ℕ+) ^ (k : ℕ)
    · dsimp only [mergesortExact, mergesortLog2, Metric.ComplexitySpace.coe_mk]
      rw [ite_eq_right hn1.ne', ite_eq_left hpow,
        ite_eq_right hn1.ne', ite_eq_left hpow,
        ← ENNReal.ofReal_mul (by linarith : (0 : ℝ) ≤ c + 1 / 2)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hlog := one_le_log2_of_one_lt hn1
      dsimp only [nLog2, halfNLog2]
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
      have hcn : c * (n : ℝ) ≤ c * (n : ℝ) * (Real.log (n : ℝ) / Real.log 2) := by
        simpa using mul_le_mul_of_nonneg_left hlog (mul_nonneg hc.le hn0)
      linarith
    · rw [(mergesortExact c hc).2.2 n hn1 hpow, (mergesortLog2 c hc).2.2 n hn1 hpow,
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by linarith)).ne']
  have hglobal_Omega : Metric.ComplexitySpace.IsBigOmega
      (mergesortExact c hc : Metric.ComplexitySpace) (mergesortGlobalLog2 c hc) := by
    refine ⟨1 / 2, by norm_num, 2, fun n hn ↦ ?_⟩
    have hn1 : (1 : ℕ+) < n := lt_of_lt_of_le one_lt_two_pnat hn
    simp only [mergesortGlobalLog2, Metric.ComplexitySpace.ofLowerBound_apply,
      ite_eq_right hn1.ne']
    by_cases hpow : ∃ k : ℕ+, n = (2 : ℕ+) ^ (k : ℕ)
    · dsimp only [mergesortExact, Metric.ComplexitySpace.coe_mk]
      rw [ite_eq_right hn1.ne', ite_eq_left hpow,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      refine ENNReal.ofReal_le_ofReal ?_
      dsimp only [nLog2, halfNLog2]
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
      linarith [mul_nonneg hc.le hn0]
    · rw [(mergesortExact c hc).2.2 n hn1 hpow]
      exact le_top
  exact ⟨Metric.ComplexitySpace.IsBigOmega.of_le hcand_le, hcand_O, hlog_Omega, hlog_O,
    hglobal_Omega⟩

/-- Erratum counterexample (line 702): for every $c > 0$, because `mergesortExact c hc` lives in
$\mathcal{C}_{2, c}$ (taking $\infty$ outside $\{1\} \cup \mathbb{N}_2$) whereas
`mergesortGlobalLog2 c hc` is finite everywhere, `mergesortExact c hc` is not
$\mathcal{O}(f_{\log})$. -/
theorem erratum_mergesortExact_not_isBigO_globalLog2 (c : ℝ) (hc : 0 < c) :
    ¬ Metric.ComplexitySpace.IsBigO
      (mergesortExact c hc : Metric.ComplexitySpace) (mergesortGlobalLog2 c hc) := by
  rintro ⟨M, _, n₀, hM⟩
  let n : ℕ+ := ⟨2 ^ (n₀ : ℕ) + 1, Nat.succ_pos _⟩
  have hn_ge : n₀ ≤ n := by
    change (n₀ : ℕ) ≤ 2 ^ (n₀ : ℕ) + 1
    have hlt : (n₀ : ℕ) < 2 ^ (n₀ : ℕ) := Nat.lt_pow_self (by decide : 1 < 2)
    omega
  have hn_gt : (1 : ℕ+) < n := by
    change 1 < 2 ^ (n₀ : ℕ) + 1
    have hpos : 0 < 2 ^ (n₀ : ℕ) := pow_pos zero_lt_two _
    omega
  have hn_not_pow : ¬ ∃ k : ℕ+, n = (2 : ℕ+) ^ (k : ℕ) := by
    rintro ⟨k, hk⟩
    have hval : 2 ^ (n₀ : ℕ) + 1 = 2 ^ (k : ℕ) := by
      simpa [n, PNat.pow_coe] using congrArg PNat.val hk
    obtain ⟨a, ha⟩ := dvd_pow_self 2 n₀.ne_zero
    obtain ⟨b, hb⟩ := dvd_pow_self 2 k.ne_zero
    omega
  have hle := hM n hn_ge
  have hlhs : (mergesortExact c hc : Metric.ComplexitySpace) n = ⊤ :=
    (mergesortExact c hc).2.2 n hn_gt hn_not_pow
  have hrhs : mergesortGlobalLog2 c hc n = ENNReal.ofReal (nLog2 n) := by
    simp [mergesortGlobalLog2, hn_gt.ne']
  rw [hlhs, hrhs, top_le_iff] at hle
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top hle

end Mergesort

end Papers.arxiv_2401_13400
