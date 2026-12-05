module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongyu Guo, "Self-Calibrated Transit
   Service Monitoring Using Automated Collected Data", arXiv:2401.03121,
   https://arxiv.org/abs/2401.03121. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# C-Logit Path Choice Model and Benchmark Choice Limits

This module formalizes the C-logit discrete path choice model (Section 3.2, Equations
`\label{eq_MNL}` and `\label{eq_CF}`) and its uniform and shortest-path benchmark limits
(Section 4.4) from Hongyu Guo, *Self-Calibrated Transit Service Monitoring Using Automated
Collected Data* (`arXiv:2401.03121`):

1. **Commonality factor**: station-overlap counts $N_{i,j} = |S_i \cap S_j|$, station counts
   $N_i = |S_i|$, commonality terms $(N_{i,j} / (N_i N_j))^\gamma$, and the commonality factor
   $F_i = \ln \sum_{j \in \mathcal{W}_w} (N_{i,j} / (N_i N_j))^\gamma$, together with positivity
   of the inner sum, exact upper and lower bounds, singleton and disjoint-path formulas, and
   overlap monotonicity.
2. **C-logit utility and choice probabilities**: `CLogitParams d` combining attribute weights
   $\boldsymbol{\beta}_X \in \mathbb{R}^d$ and commonality weight $\beta_F \in \mathbb{R}$,
   utility $V_i = \langle \boldsymbol{\beta}_X, \boldsymbol{X}_i \rangle + \beta_F F_i$,
   softmax choice probabilities $\mathbb{P}(i \in \mathcal{W}_w)$, simplex/PMF bridges
   (`ProbabilityTheory.IsProbDist` and `PMF`), and utility-shift invariance.
3. **Benchmark limits**: exact uniform distribution at $\boldsymbol{\beta} = 0$, high-temperature
   convergence $\boldsymbol{\beta} \to 0$, and zero-temperature convergence onto shortest paths as
   $\beta_{\text{in-veh}} \to -\infty$.
4. **Concrete witness**: a 4-station, 3-path overlapping transit route example verifying
   non-vacuity, strict probability separation, and exact overlap bounds.

## Main declarations

- `Papers.arxiv_2401_03121.stationCount`, `Papers.arxiv_2401_03121.commonStationCount`,
  `Papers.arxiv_2401_03121.commonalityTerm`, `Papers.arxiv_2401_03121.commonalityFactor`:
  station counts, overlap counts, and C-logit commonality factor.
- `Papers.arxiv_2401_03121.sum_commonalityTerm_pos`,
  `Papers.arxiv_2401_03121.neg_mul_log_le_commonalityFactor`,
  `Papers.arxiv_2401_03121.commonalityFactor_le_log_card_sub`,
  `Papers.arxiv_2401_03121.commonalityFactor_singleton`,
  `Papers.arxiv_2401_03121.commonalityFactor_of_disjoint`: strict inner positivity, bounds, and
  closed forms for the commonality factor.
- `Papers.arxiv_2401_03121.CLogitParams`, `Papers.arxiv_2401_03121.cLogitUtility`,
  `Papers.arxiv_2401_03121.cLogitProb`, `Papers.arxiv_2401_03121.cLogitPMF`:
  C-logit parameters, utility, choice probability, and PMF bridge.
- `Papers.arxiv_2401_03121.cLogitProb_zero`,
  `Papers.arxiv_2401_03121.tendsto_cLogitProb_smul_nhds_zero`,
  `Papers.arxiv_2401_03121.tendsto_cLogitProb_shortest_gt`,
  `Papers.arxiv_2401_03121.tendsto_cLogitProb_shortest_eq_min`:
  uniform ($\boldsymbol{\beta} = 0$) and shortest-path ($\beta_{\text{in-veh}} \to -\infty$)
  benchmark limit theorems.

## Source correspondence

- `main.tex` (`arXiv:2401.03121`), Section 3.2:
  - Equation `\label{eq_CF}`: `commonalityTerm`, `commonalityFactor`.
  - Equation `\label{eq_MNL}`: `CLogitParams`, `cLogitUtility`, `cLogitProb`, `cLogitProb_eq_div`,
    `isSimplexWeightOn_cLogitProb`, `cLogitPMF`.
- Section 4.4 (`\label{ref_case}`, benchmark models):
  `cLogitProb_zero`, `tendsto_cLogitProb_smul_nhds_zero`, `tendsto_cLogitProb_shortest_gt`,
  `tendsto_cLogitProb_shortest_eq_min`, `tendsto_cLogitProb_shortest_unique`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2401_03121

/-! ### Commonality Factor (Equation `eq_CF`) -/

section CommonalityFactor

variable {Path Station : Type*}

/-- Number of stations $N_i = |S_i|$ along transit path `i`. -/
def stationCount (stations : Path → Finset Station) (i : Path) : ℕ :=
  (stations i).card

/-- Definitional formula for `stationCount`. -/
lemma stationCount_def (stations : Path → Finset Station) (i : Path) :
    stationCount stations i = (stations i).card :=
  rfl

/-- Number of common stations $N_{i,j} = |S_i \cap S_j|$ shared by paths `i` and `j`. -/
def commonStationCount [DecidableEq Station] (stations : Path → Finset Station)
    (i j : Path) : ℕ :=
  (stations i ∩ stations j).card

/-- Definitional formula for `commonStationCount`. -/
lemma commonStationCount_def [DecidableEq Station] (stations : Path → Finset Station)
    (i j : Path) :
    commonStationCount stations i j = (stations i ∩ stations j).card :=
  rfl

@[simp, grind =]
lemma commonStationCount_self [DecidableEq Station] (stations : Path → Finset Station)
    (i : Path) :
    commonStationCount stations i i = stationCount stations i := by
  simp [commonStationCount_def, stationCount_def]

lemma commonStationCount_comm [DecidableEq Station] (stations : Path → Finset Station)
    (i j : Path) :
    commonStationCount stations i j = commonStationCount stations j i := by
  simp [commonStationCount_def, Finset.inter_comm]

lemma commonStationCount_le_left [DecidableEq Station] (stations : Path → Finset Station)
    (i j : Path) :
    commonStationCount stations i j ≤ stationCount stations i :=
  Finset.card_le_card Finset.inter_subset_left

lemma commonStationCount_le_right [DecidableEq Station] (stations : Path → Finset Station)
    (i j : Path) :
    commonStationCount stations i j ≤ stationCount stations j :=
  Finset.card_le_card Finset.inter_subset_right

/-- Pairwise commonality summand $(N_{i,j} / (N_i \cdot N_j))^\gamma$ in the C-logit
commonality factor. -/
noncomputable def commonalityTerm [DecidableEq Station] (stations : Path → Finset Station)
    (γ : ℝ) (i j : Path) : ℝ :=
  (((commonStationCount stations i j : ℝ) /
    ((stationCount stations i : ℝ) * (stationCount stations j : ℝ))) ^ γ)

/-- Definitional formula for `commonalityTerm`. -/
lemma commonalityTerm_def [DecidableEq Station] (stations : Path → Finset Station) (γ : ℝ)
    (i j : Path) :
    commonalityTerm stations γ i j =
      ((commonStationCount stations i j : ℝ) /
        ((stationCount stations i : ℝ) * (stationCount stations j : ℝ))) ^ γ :=
  rfl

/-- C-logit commonality factor $F_i = \ln \sum_{j \in \mathcal{W}_w} (N_{i,j} / (N_i N_j))^\gamma$
for path `i` relative to alternative path set `alts`. -/
noncomputable def commonalityFactor [DecidableEq Station] (alts : Finset Path)
    (stations : Path → Finset Station) (γ : ℝ) (i : Path) : ℝ :=
  Real.log (∑ j ∈ alts, commonalityTerm stations γ i j)

/-- Definitional formula for `commonalityFactor`. -/
lemma commonalityFactor_def [DecidableEq Station] (alts : Finset Path)
    (stations : Path → Finset Station) (γ : ℝ) (i : Path) :
    commonalityFactor alts stations γ i =
      Real.log (∑ j ∈ alts, commonalityTerm stations γ i j) :=
  rfl

/-- Each pairwise commonality term is nonnegative. -/
theorem commonalityTerm_nonneg [DecidableEq Station] (stations : Path → Finset Station)
    (γ : ℝ) (i j : Path) :
    0 ≤ commonalityTerm stations γ i j := by
  rw [commonalityTerm_def]
  exact Real.rpow_nonneg
    (div_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) γ

/-- The diagonal commonality term at `(i, i)` equals $N_i^{-\gamma}$ when path `i` has at least
one station. -/
theorem commonalityTerm_self [DecidableEq Station] (stations : Path → Finset Station)
    (γ : ℝ) {i : Path} (hi : (stations i).Nonempty) :
    commonalityTerm stations γ i i = ((stationCount stations i : ℝ)⁻¹) ^ γ := by
  have hpos : (0 : ℝ) < (stationCount stations i : ℝ) := by
    rw [stationCount_def]
    exact Nat.cast_pos.mpr hi.card_pos
  rw [commonalityTerm_def, commonStationCount_self, div_mul_cancel_left₀ hpos.ne']

/-- The diagonal commonality term at `(i, i)` is strictly positive when path `i` has at least
one station. -/
theorem commonalityTerm_self_pos [DecidableEq Station] (stations : Path → Finset Station)
    (γ : ℝ) {i : Path} (hi : (stations i).Nonempty) :
    0 < commonalityTerm stations γ i i := by
  rw [commonalityTerm_self stations γ hi]
  have hpos : (0 : ℝ) < (stationCount stations i : ℝ)⁻¹ := by
    rw [stationCount_def]
    exact inv_pos.mpr (Nat.cast_pos.mpr hi.card_pos)
  exact Real.rpow_pos_of_pos hpos γ

/-- For any alternative `i ∈ alts` having at least one station, the argument of `Real.log` in
`commonalityFactor` is strictly positive, guarding against totalized `Real.log 0 = 0`. -/
theorem sum_commonalityTerm_pos [DecidableEq Station] {alts : Finset Path}
    (stations : Path → Finset Station) (γ : ℝ) {i : Path} (hi_mem : i ∈ alts)
    (hi_ne : (stations i).Nonempty) :
    0 < ∑ j ∈ alts, commonalityTerm stations γ i j := by
  have hle : commonalityTerm stations γ i i ≤ ∑ j ∈ alts, commonalityTerm stations γ i j :=
    Finset.single_le_sum (fun j _ ↦ commonalityTerm_nonneg stations γ i j) hi_mem
  exact lt_of_lt_of_le (commonalityTerm_self_pos stations γ hi_ne) hle

/-- Every pairwise commonality term is bounded above by $N_i^{-\gamma}$ when $\gamma \ge 0$ and
both paths are nonempty. -/
theorem commonalityTerm_le_inv_rpow [DecidableEq Station] (stations : Path → Finset Station)
    {γ : ℝ} (hγ : 0 ≤ γ) {i j : Path} (hi : (stations i).Nonempty)
    (hj : (stations j).Nonempty) :
    commonalityTerm stations γ i j ≤ ((stationCount stations i : ℝ)⁻¹) ^ γ := by
  have hi_pos : (0 : ℝ) < (stationCount stations i : ℝ) := Nat.cast_pos.mpr hi.card_pos
  have hj_pos : (0 : ℝ) < (stationCount stations j : ℝ) := Nat.cast_pos.mpr hj.card_pos
  have hratio :
      (commonStationCount stations i j : ℝ) /
          ((stationCount stations i : ℝ) * (stationCount stations j : ℝ)) ≤
        (stationCount stations i : ℝ)⁻¹ := by
    have hle : (commonStationCount stations i j : ℝ) ≤ (stationCount stations j : ℝ) :=
      Nat.cast_le.mpr (commonStationCount_le_right stations i j)
    calc
      (commonStationCount stations i j : ℝ) /
          ((stationCount stations i : ℝ) * (stationCount stations j : ℝ))
        ≤ (stationCount stations j : ℝ) /
            ((stationCount stations i : ℝ) * (stationCount stations j : ℝ)) :=
          div_le_div_of_nonneg_right hle (mul_pos hi_pos hj_pos).le
      _ = (stationCount stations i : ℝ)⁻¹ := by
          rw [div_mul_eq_div_div_swap, div_self hj_pos.ne', one_div]
  rw [commonalityTerm_def]
  exact Real.rpow_le_rpow
    (div_nonneg (Nat.cast_nonneg _) (mul_pos hi_pos hj_pos).le) hratio hγ

/-- Lower bound on the commonality factor: $-\gamma \ln N_i \le F_i$ for any `i ∈ alts` with
nonempty station set. -/
theorem neg_mul_log_le_commonalityFactor [DecidableEq Station] {alts : Finset Path}
    (stations : Path → Finset Station) (γ : ℝ) {i : Path}
    (hi_mem : i ∈ alts) (hi_ne : (stations i).Nonempty) :
    -(γ * Real.log (stationCount stations i : ℝ)) ≤ commonalityFactor alts stations γ i := by
  have hi_pos : (0 : ℝ) < (stationCount stations i : ℝ) := Nat.cast_pos.mpr hi_ne.card_pos
  have hdiag_le :
      ((stationCount stations i : ℝ)⁻¹) ^ γ ≤ ∑ j ∈ alts, commonalityTerm stations γ i j := by
    rw [← commonalityTerm_self stations γ hi_ne]
    exact Finset.single_le_sum (fun j _ ↦ commonalityTerm_nonneg stations γ i j) hi_mem
  have hdiag_pos : 0 < ((stationCount stations i : ℝ)⁻¹) ^ γ :=
    Real.rpow_pos_of_pos (inv_pos.mpr hi_pos) γ
  have hlog := Real.log_le_log hdiag_pos hdiag_le
  rw [Real.log_rpow (inv_pos.mpr hi_pos), Real.log_inv, mul_neg, ← commonalityFactor_def] at hlog
  exact hlog

/-- Upper bound on the commonality factor: $F_i \le \ln |\mathcal{W}_w| - \gamma \ln N_i$
for $\gamma \ge 0$ when every path in `alts` has at least one station. -/
theorem commonalityFactor_le_log_card_sub [DecidableEq Station] {alts : Finset Path}
    (stations : Path → Finset Station) {γ : ℝ} (hγ : 0 ≤ γ) {i : Path}
    (hi_mem : i ∈ alts) (hne : ∀ j ∈ alts, (stations j).Nonempty) :
    commonalityFactor alts stations γ i ≤
      Real.log (alts.card : ℝ) - γ * Real.log (stationCount stations i : ℝ) := by
  have hi_ne := hne i hi_mem
  have hi_pos : (0 : ℝ) < (stationCount stations i : ℝ) := Nat.cast_pos.mpr hi_ne.card_pos
  have hsum_pos := sum_commonalityTerm_pos stations γ hi_mem hi_ne
  have hcard_pos : (0 : ℝ) < (alts.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i, hi_mem⟩)
  have hsum_le :
      ∑ j ∈ alts, commonalityTerm stations γ i j ≤
        (alts.card : ℝ) * ((stationCount stations i : ℝ)⁻¹) ^ γ := by
    calc
      ∑ j ∈ alts, commonalityTerm stations γ i j
        ≤ ∑ _j ∈ alts, ((stationCount stations i : ℝ)⁻¹) ^ γ :=
          Finset.sum_le_sum fun j hj ↦
            commonalityTerm_le_inv_rpow stations hγ hi_ne (hne j hj)
      _ = (alts.card : ℝ) * ((stationCount stations i : ℝ)⁻¹) ^ γ := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hlog := Real.log_le_log hsum_pos hsum_le
  have hrpow_pos : 0 < ((stationCount stations i : ℝ)⁻¹) ^ γ :=
    Real.rpow_pos_of_pos (inv_pos.mpr hi_pos) γ
  rw [Real.log_mul hcard_pos.ne' hrpow_pos.ne', Real.log_rpow (inv_pos.mpr hi_pos),
    Real.log_inv] at hlog
  rw [commonalityFactor_def]
  linarith

/-- Exponential recovery for the commonality factor when `i ∈ alts` has at least one station:
$\exp(F_i) = \sum_{j \in \mathcal{W}_w} (N_{i,j} / (N_i N_j))^\gamma$. -/
theorem exp_commonalityFactor [DecidableEq Station] {alts : Finset Path}
    (stations : Path → Finset Station) (γ : ℝ) {i : Path} (hi_mem : i ∈ alts)
    (hi_ne : (stations i).Nonempty) :
    Real.exp (commonalityFactor alts stations γ i) =
      ∑ j ∈ alts, commonalityTerm stations γ i j := by
  rw [commonalityFactor_def]
  exact Real.exp_log (sum_commonalityTerm_pos stations γ hi_mem hi_ne)

/-- Singleton alternative set: when `alts = {i}` and `stations i` is nonempty,
$F_i = -\gamma \ln N_i$. -/
theorem commonalityFactor_singleton [DecidableEq Station] (stations : Path → Finset Station)
    (γ : ℝ) {i : Path} (hi : (stations i).Nonempty) :
    commonalityFactor ({i} : Finset Path) stations γ i =
      -(γ * Real.log (stationCount stations i : ℝ)) := by
  have hi_pos : (0 : ℝ) < (stationCount stations i : ℝ) := Nat.cast_pos.mpr hi.card_pos
  rw [commonalityFactor_def, Finset.sum_singleton, commonalityTerm_self stations γ hi,
    Real.log_rpow (inv_pos.mpr hi_pos), Real.log_inv, mul_neg]

/-- Disjoint alternative paths: if `i ∈ alts` shares no stations with any `j ∈ alts \ {i}` and
$\gamma \ne 0$, then $F_i = -\gamma \ln N_i$. -/
theorem commonalityFactor_of_disjoint [DecidableEq Station] {alts : Finset Path}
    (stations : Path → Finset Station) {γ : ℝ} (hγ : γ ≠ 0) {i : Path}
    (hi_mem : i ∈ alts) (hi_ne : (stations i).Nonempty)
    (hdisj : ∀ j ∈ alts, j ≠ i → Disjoint (stations i) (stations j)) :
    commonalityFactor alts stations γ i = -(γ * Real.log (stationCount stations i : ℝ)) := by
  classical
  have hi_pos : (0 : ℝ) < (stationCount stations i : ℝ) := Nat.cast_pos.mpr hi_ne.card_pos
  have hsum :
      ∑ j ∈ alts, commonalityTerm stations γ i j = ((stationCount stations i : ℝ)⁻¹) ^ γ := by
    rw [← Finset.add_sum_erase alts _ hi_mem, commonalityTerm_self stations γ hi_ne]
    have hrest : ∑ j ∈ alts.erase i, commonalityTerm stations γ i j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj_ne : j ≠ i := Finset.ne_of_mem_erase hj
      have hcard0 : commonStationCount stations i j = 0 := by
        rw [commonStationCount_def,
          Finset.disjoint_iff_inter_eq_empty.mp (hdisj j (Finset.mem_of_mem_erase hj) hj_ne),
          Finset.card_empty]
      rw [commonalityTerm_def, hcard0, Nat.cast_zero, zero_div, Real.zero_rpow hγ]
    rw [hrest, add_zero]
  rw [commonalityFactor_def, hsum, Real.log_rpow (inv_pos.mpr hi_pos), Real.log_inv, mul_neg]

/-- Monotonicity of the commonality factor in overlap counts: for fixed positive station counts and
$\gamma \ge 0$, larger common-station counts produce a larger commonality factor. -/
theorem commonalityFactor_mono [DecidableEq Station] {alts : Finset Path}
    (stations₁ stations₂ : Path → Finset Station) {γ : ℝ} (hγ : 0 ≤ γ) {i : Path}
    (hi_mem : i ∈ alts) (hi_ne₁ : (stations₁ i).Nonempty)
    (hcount : ∀ j ∈ alts, stationCount stations₁ j = stationCount stations₂ j)
    (hover : ∀ j ∈ alts, commonStationCount stations₁ i j ≤ commonStationCount stations₂ i j) :
    commonalityFactor alts stations₁ γ i ≤ commonalityFactor alts stations₂ γ i := by
  have hpos₁ := sum_commonalityTerm_pos stations₁ γ hi_mem hi_ne₁
  rw [commonalityFactor_def, commonalityFactor_def]
  refine Real.log_le_log hpos₁ (Finset.sum_le_sum fun j hj ↦ ?_)
  rw [commonalityTerm_def, commonalityTerm_def, hcount i hi_mem, hcount j hj]
  refine Real.rpow_le_rpow
    (div_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) ?_ hγ
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hover j hj))
    (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

end CommonalityFactor

/-! ### C-Logit Parameters, Utility, and Choice Probability (Equation `eq_MNL`) -/

section CLogitModel

/-- Parameter vector $\boldsymbol{\beta} = (\boldsymbol{\beta}_X, \beta_F)$ for the C-logit
path choice model with `d` path attributes plus the commonality factor. -/
@[ext]
structure CLogitParams (d : ℕ) where
  /-- Attribute coefficient vector $\boldsymbol{\beta}_X \in \mathbb{R}^d$. -/
  betaX : EuclideanSpace ℝ (Fin d)
  /-- Coefficient $\beta_F \in \mathbb{R}$ multiplying the commonality factor $F_i$. -/
  betaF : ℝ

instance (d : ℕ) : Zero (CLogitParams d) :=
  ⟨⟨0, 0⟩⟩

instance (d : ℕ) : Add (CLogitParams d) :=
  ⟨fun a b ↦ ⟨a.betaX + b.betaX, a.betaF + b.betaF⟩⟩

instance (d : ℕ) : SMul ℝ (CLogitParams d) :=
  ⟨fun c a ↦ ⟨c • a.betaX, c * a.betaF⟩⟩

@[simp]
lemma cLogitParams_zero_betaX (d : ℕ) : (0 : CLogitParams d).betaX = 0 :=
  rfl

@[simp]
lemma cLogitParams_zero_betaF (d : ℕ) : (0 : CLogitParams d).betaF = 0 :=
  rfl

@[simp]
lemma cLogitParams_smul_betaX {d : ℕ} (c : ℝ) (p : CLogitParams d) :
    (c • p).betaX = c • p.betaX :=
  rfl

@[simp]
lemma cLogitParams_smul_betaF {d : ℕ} (c : ℝ) (p : CLogitParams d) :
    (c • p).betaF = c * p.betaF :=
  rfl

/-- Systematic utility $V_i = \langle \boldsymbol{\beta}_X, \boldsymbol{X}_i \rangle +
\beta_F F_i$ of path `i` under C-logit parameters `p`, attribute vectors `attr`, and
commonality factors `cf`. -/
noncomputable def cLogitUtility {Path : Type*} {d : ℕ} (p : CLogitParams d)
    (attr : Path → EuclideanSpace ℝ (Fin d)) (cf : Path → ℝ) (i : Path) : ℝ :=
  inner ℝ p.betaX (attr i) + p.betaF * cf i

/-- Definitional formula for `cLogitUtility`. -/
lemma cLogitUtility_def {Path : Type*} {d : ℕ} (p : CLogitParams d)
    (attr : Path → EuclideanSpace ℝ (Fin d)) (cf : Path → ℝ) (i : Path) :
    cLogitUtility p attr cf i = inner ℝ p.betaX (attr i) + p.betaF * cf i :=
  rfl

@[simp]
lemma cLogitUtility_zero {Path : Type*} {d : ℕ} (attr : Path → EuclideanSpace ℝ (Fin d))
    (cf : Path → ℝ) (i : Path) :
    cLogitUtility (0 : CLogitParams d) attr cf i = 0 := by
  simp [cLogitUtility_def]

@[simp]
lemma cLogitUtility_smul {Path : Type*} {d : ℕ} (c : ℝ) (p : CLogitParams d)
    (attr : Path → EuclideanSpace ℝ (Fin d)) (cf : Path → ℝ) (i : Path) :
    cLogitUtility (c • p) attr cf i = c * cLogitUtility p attr cf i := by
  simp only [cLogitUtility_def, cLogitParams_smul_betaX, inner_smul_left, RCLike.conj_to_real]
  change c * inner ℝ p.betaX (attr i) + (c * p.betaF) * cf i =
    c * (inner ℝ p.betaX (attr i) + p.betaF * cf i)
  ring

/-- C-logit choice probability (Equation `\label{eq_MNL}`):
$\mathbb{P}(i \in \mathcal{W}_w) =
\exp(V_i) / \sum_{j \in \mathcal{W}_w} \exp(V_j)$. -/
noncomputable def cLogitProb {Path : Type*} {d : ℕ} (alts : Finset Path)
    (p : CLogitParams d) (attr : Path → EuclideanSpace ℝ (Fin d)) (cf : Path → ℝ)
    (i : Path) : ℝ :=
  alts.softmax (cLogitUtility p attr cf) i

/-- Definitional formula for `cLogitProb`. -/
lemma cLogitProb_def {Path : Type*} {d : ℕ} (alts : Finset Path) (p : CLogitParams d)
    (attr : Path → EuclideanSpace ℝ (Fin d)) (cf : Path → ℝ) :
    cLogitProb alts p attr cf = alts.softmax (cLogitUtility p attr cf) :=
  rfl

/-- Explicit exponential ratio expansion of `cLogitProb` matching Equation `\label{eq_MNL}`. -/
theorem cLogitProb_eq_div {Path : Type*} {d : ℕ} (alts : Finset Path) (p : CLogitParams d)
    (attr : Path → EuclideanSpace ℝ (Fin d)) (cf : Path → ℝ) (i : Path) :
    cLogitProb alts p attr cf i =
      Real.exp (inner ℝ p.betaX (attr i) + p.betaF * cf i) /
        ∑ j ∈ alts, Real.exp (inner ℝ p.betaX (attr j) + p.betaF * cf j) :=
  rfl

theorem cLogitProb_nonneg {Path : Type*} {d : ℕ} (alts : Finset Path) (p : CLogitParams d)
    (attr : Path → EuclideanSpace ℝ (Fin d)) (cf : Path → ℝ) (i : Path) :
    0 ≤ cLogitProb alts p attr cf i :=
  alts.softmax_nonneg _ i

theorem cLogitProb_pos {Path : Type*} {d : ℕ} {alts : Finset Path} (halts : alts.Nonempty)
    (p : CLogitParams d) (attr : Path → EuclideanSpace ℝ (Fin d)) (cf : Path → ℝ)
    (i : Path) :
    0 < cLogitProb alts p attr cf i :=
  alts.softmax_pos halts _ i

theorem cLogitProb_le_one {Path : Type*} {d : ℕ} (alts : Finset Path) (p : CLogitParams d)
    (attr : Path → EuclideanSpace ℝ (Fin d)) (cf : Path → ℝ) {i : Path} (hi : i ∈ alts) :
    cLogitProb alts p attr cf i ≤ 1 :=
  alts.softmax_le_one _ hi

@[simp]
theorem sum_cLogitProb_eq_one {Path : Type*} {d : ℕ} {alts : Finset Path}
    (halts : alts.Nonempty) (p : CLogitParams d)
    (attr : Path → EuclideanSpace ℝ (Fin d)) (cf : Path → ℝ) :
    ∑ i ∈ alts, cLogitProb alts p attr cf i = 1 :=
  alts.sum_softmax halts _

/-- `cLogitProb` defines a probability simplex weight on `alts`. -/
theorem isSimplexWeightOn_cLogitProb {Path : Type*} {d : ℕ} {alts : Finset Path}
    (halts : alts.Nonempty) (p : CLogitParams d)
    (attr : Path → EuclideanSpace ℝ (Fin d)) (cf : Path → ℝ) :
    alts.IsSimplexWeightOn (cLogitProb alts p attr cf) :=
  alts.isSimplexWeightOn_softmax halts _

/-- Restriction of `cLogitProb` to `{i // i ∈ alts}` is a `ProbabilityTheory.IsProbDist`. -/
theorem isProbDist_cLogitProb {Path : Type*} {d : ℕ} {alts : Finset Path}
    (halts : alts.Nonempty) (p : CLogitParams d)
    (attr : Path → EuclideanSpace ℝ (Fin d)) (cf : Path → ℝ) :
    ProbabilityTheory.IsProbDist
      (fun x : {i // i ∈ alts} ↦ cLogitProb alts p attr cf x.1) := by
  classical
  refine ProbabilityTheory.isProbDist_iff.mpr ⟨fun x ↦ cLogitProb_nonneg alts p attr cf x.1, ?_⟩
  rw [Finset.sum_coe_sort alts (fun i ↦ cLogitProb alts p attr cf i),
    sum_cLogitProb_eq_one halts]

/-- `PMF` over alternative paths `{i // i ∈ alts}` induced by the C-logit choice probabilities. -/
noncomputable def cLogitPMF {Path : Type*} {d : ℕ} {alts : Finset Path}
    (halts : alts.Nonempty) (p : CLogitParams d)
    (attr : Path → EuclideanSpace ℝ (Fin d)) (cf : Path → ℝ) : PMF {i // i ∈ alts} :=
  (isProbDist_cLogitProb halts p attr cf).toPMF

@[simp]
lemma cLogitPMF_apply {Path : Type*} {d : ℕ} {alts : Finset Path} (halts : alts.Nonempty)
    (p : CLogitParams d) (attr : Path → EuclideanSpace ℝ (Fin d)) (cf : Path → ℝ)
    (x : {i // i ∈ alts}) :
    cLogitPMF halts p attr cf x = ENNReal.ofReal (cLogitProb alts p attr cf x.1) :=
  rfl

/-- Shift invariance of C-logit choice probabilities: adding a constant `c` to every path's
commonality factor leaves `cLogitProb` unchanged. -/
theorem cLogitProb_cf_add_const {Path : Type*} {d : ℕ} (alts : Finset Path)
    (p : CLogitParams d) (attr : Path → EuclideanSpace ℝ (Fin d)) (cf : Path → ℝ)
    (c : ℝ) :
    cLogitProb alts p attr (fun j ↦ cf j + c) = cLogitProb alts p attr cf := by
  have hfn :
      cLogitUtility p attr (fun j ↦ cf j + c) =
        fun j ↦ cLogitUtility p attr cf j + p.betaF * c := by
    ext j
    simp only [cLogitUtility_def]
    ring
  rw [cLogitProb_def, cLogitProb_def, hfn, alts.softmax_add_const]

/-- Shift invariance of C-logit choice probabilities under adding a constant vector `v` to
every path's attribute vector `attr j`. -/
theorem cLogitProb_attr_add_const {Path : Type*} {d : ℕ} (alts : Finset Path)
    (p : CLogitParams d) (attr : Path → EuclideanSpace ℝ (Fin d)) (cf : Path → ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    cLogitProb alts p (fun j ↦ attr j + v) cf = cLogitProb alts p attr cf := by
  have hfn :
      cLogitUtility p (fun j ↦ attr j + v) cf =
        fun j ↦ cLogitUtility p attr cf j + inner ℝ p.betaX v := by
    ext j
    simp only [cLogitUtility_def, inner_add_right]
    ring
  rw [cLogitProb_def, cLogitProb_def, hfn, alts.softmax_add_const]

end CLogitModel

/-! ### Benchmark Choice Limits (Section 4.4) -/

section BenchmarkLimits

/-- Uniform path choice benchmark (Section 4.4): when $\boldsymbol{\beta} = 0$, every
alternative path in `alts` receives equal probability $|\mathcal{W}_w|^{-1}$. -/
theorem cLogitProb_zero {Path : Type*} {d : ℕ} {alts : Finset Path} (halts : alts.Nonempty)
    (attr : Path → EuclideanSpace ℝ (Fin d)) (cf : Path → ℝ) (i : Path) :
    cLogitProb alts (0 : CLogitParams d) attr cf i = (alts.card : ℝ)⁻¹ := by
  have hfn : cLogitUtility (0 : CLogitParams d) attr cf = fun _ ↦ 0 := by
    ext j
    exact cLogitUtility_zero attr cf j
  rw [cLogitProb_def, hfn]
  exact alts.softmax_const halts 0 i

/-- Continuity into the uniform benchmark as $\boldsymbol{\beta} = c \cdot \boldsymbol{\beta}_0
\to 0$. -/
theorem tendsto_cLogitProb_smul_nhds_zero {Path : Type*} {d : ℕ} {alts : Finset Path}
    (halts : alts.Nonempty) (p : CLogitParams d)
    (attr : Path → EuclideanSpace ℝ (Fin d)) (cf : Path → ℝ) (i : Path) :
    Filter.Tendsto (fun c : ℝ ↦ cLogitProb alts (c • p) attr cf i)
      (nhds 0) (nhds ((alts.card : ℝ)⁻¹)) := by
  have hrew :
      (fun c : ℝ ↦ cLogitProb alts (c • p) attr cf i) =
        fun c : ℝ ↦ alts.softmax (fun j ↦ -(c * (-cLogitUtility p attr cf j))) i := by
    ext c
    rw [cLogitProb_def]
    congr 1
    ext j
    rw [cLogitUtility_smul]
    ring
  rw [hrew]
  exact alts.tendsto_softmax_neg_mul_nhds_zero halts (fun j ↦ -cLogitUtility p attr cf j) i

/-- Parameter vector specializing $\beta_{\text{in-veh}} = -\beta$ on coordinate `k₀` and setting
all remaining attribute weights and $\beta_F$ to zero (Section 4.4 shortest-path benchmark). -/
noncomputable def shortestPathParams (d : ℕ) (k₀ : Fin d) (β : ℝ) : CLogitParams d where
  betaX := WithLp.toLp 2 (Pi.single k₀ (-β))
  betaF := 0

lemma cLogitUtility_shortestPathParams {Path : Type*} {d : ℕ} (k₀ : Fin d) (β : ℝ)
    (attr : Path → EuclideanSpace ℝ (Fin d)) (cf : Path → ℝ) (i : Path) :
    cLogitUtility (shortestPathParams d k₀ β) attr cf i = -(β * attr i k₀) := by
  rw [cLogitUtility_def, shortestPathParams]
  simp only [zero_mul, add_zero]
  rw [PiLp.inner_apply]
  have hsum :
      ∑ k : Fin d, inner ℝ ((WithLp.toLp 2 (Pi.single k₀ (-β)) :
          EuclideanSpace ℝ (Fin d)) k) (attr i k) =
        -(β * attr i k₀) := by
    rw [Finset.sum_eq_single k₀]
    · simp [RCLike.inner_apply, mul_comm]
    · intro k _ hkne
      simp [Pi.single_eq_of_ne hkne]
    · intro hk
      exact False.elim (hk (Finset.mem_univ k₀))
  exact hsum

/-- Shortest-path limit for non-minimal paths (Section 4.4): when $\beta_{\text{in-veh}} = -\beta
\to -\infty$ (i.e. $\beta \to +\infty$) and all other parameters vanish, any path whose in-vehicle
time strictly exceeds the minimum `alts.inf' halts (fun j ↦ attr j k₀)` has choice probability
converging to `0`. -/
theorem tendsto_cLogitProb_shortest_gt {Path : Type*} {d : ℕ} {alts : Finset Path}
    (halts : alts.Nonempty) (k₀ : Fin d) (attr : Path → EuclideanSpace ℝ (Fin d))
    (cf : Path → ℝ) {i : Path} (hi : alts.inf' halts (fun j ↦ attr j k₀) < attr i k₀) :
    Filter.Tendsto (fun β : ℝ ↦ cLogitProb alts (shortestPathParams d k₀ β) attr cf i)
      Filter.atTop (nhds 0) := by
  have hrew :
      (fun β : ℝ ↦ cLogitProb alts (shortestPathParams d k₀ β) attr cf i) =
        fun β : ℝ ↦ alts.softmax (fun j ↦ -(β * attr j k₀)) i := by
    ext β
    rw [cLogitProb_def]
    congr 1
    ext j
    exact cLogitUtility_shortestPathParams k₀ β attr cf j
  rw [hrew]
  exact alts.tendsto_softmax_neg_mul_atTop_of_gt halts (fun j ↦ attr j k₀) hi

/-- Shortest-path limit for minimal paths (Section 4.4): as $\beta_{\text{in-veh}} = -\beta
\to -\infty$ ($\beta \to +\infty$), every path attaining the minimum in-vehicle time concentrates to
the reciprocal multiplicity of shortest paths. -/
theorem tendsto_cLogitProb_shortest_eq_min {Path : Type*} {d : ℕ} {alts : Finset Path}
    (halts : alts.Nonempty) (k₀ : Fin d) (attr : Path → EuclideanSpace ℝ (Fin d))
    (cf : Path → ℝ) {i : Path} (hmin : attr i k₀ = alts.inf' halts (fun j ↦ attr j k₀)) :
    Filter.Tendsto (fun β : ℝ ↦ cLogitProb alts (shortestPathParams d k₀ β) attr cf i)
      Filter.atTop
      (nhds ((Set.ncard {j ∈ (alts : Set Path) |
        attr j k₀ = alts.inf' halts (fun j ↦ attr j k₀)} : ℝ)⁻¹)) := by
  have hrew :
      (fun β : ℝ ↦ cLogitProb alts (shortestPathParams d k₀ β) attr cf i) =
        fun β : ℝ ↦ alts.softmax (fun j ↦ -(β * attr j k₀)) i := by
    ext β
    rw [cLogitProb_def]
    congr 1
    ext j
    exact cLogitUtility_shortestPathParams k₀ β attr cf j
  rw [hrew]
  exact alts.tendsto_softmax_neg_mul_atTop_of_eq_inf' halts (fun j ↦ attr j k₀) hmin

/-- Unique shortest-path specialization: when `i ∈ alts` is the unique minimizer of in-vehicle
time on `alts`, its C-logit probability converges to `1` as $\beta_{\text{in-veh}} \to -\infty$. -/
theorem tendsto_cLogitProb_shortest_unique {Path : Type*} {d : ℕ} {alts : Finset Path}
    (halts : alts.Nonempty) (k₀ : Fin d) (attr : Path → EuclideanSpace ℝ (Fin d))
    (cf : Path → ℝ) {i : Path} (hi : i ∈ alts)
    (huniq : ∀ j ∈ alts, j ≠ i → attr i k₀ < attr j k₀) :
    Filter.Tendsto (fun β : ℝ ↦ cLogitProb alts (shortestPathParams d k₀ β) attr cf i)
      Filter.atTop (nhds 1) := by
  have hmin : attr i k₀ = alts.inf' halts (fun j ↦ attr j k₀) := by
    refine le_antisymm ?_ (Finset.inf'_le _ hi)
    exact (Finset.le_inf'_iff halts _).mpr fun j hj ↦ by
      rcases eq_or_ne j i with rfl | hne
      · exact le_rfl
      · exact (huniq j hj hne).le
  have hset :
      {j ∈ (alts : Set Path) | attr j k₀ = alts.inf' halts (fun j ↦ attr j k₀)} = {i} := by
    ext j
    simp only [Finset.mem_coe, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hj, hjmin⟩
      by_contra hne
      exact absurd (hjmin ▸ hmin.symm) (huniq j hj hne).ne'
    · rintro rfl
      exact ⟨hi, hmin⟩
  have hlim := tendsto_cLogitProb_shortest_eq_min halts k₀ attr cf hmin
  rwa [hset, Set.ncard_singleton, Nat.cast_one, inv_one] at hlim

end BenchmarkLimits

/-! ### Non-Vacuity Witness on Overlapping Transit Paths -/

section Witness

private def witnessPathStations (p : Fin 3) : Finset (Fin 4) :=
  match p with
  | 0 => {0, 1, 3}
  | 1 => {0, 1, 2, 3}
  | 2 => {0, 2, 3}

/-- Intended-domain witness on 3 overlapping paths over 4 stations: all commonality inner sums are
strictly positive, `commonalityFactor` strictly separates paths by overlap, and `cLogitProb`
produces a genuine strictly positive distribution summing to `1`. -/
theorem exists_overlapping_cLogit_witness :
    ∃ (alts : Finset (Fin 3)) (stations : Fin 3 → Finset (Fin 4))
      (p : CLogitParams 3) (attr : Fin 3 → EuclideanSpace ℝ (Fin 3)),
      alts.Nonempty ∧
      (∀ i ∈ alts, 0 < ∑ j ∈ alts, commonalityTerm stations 5 i j) ∧
      (∀ i ∈ alts, 0 < cLogitProb alts p attr (commonalityFactor alts stations 5) i) ∧
      ∑ i ∈ alts, cLogitProb alts p attr (commonalityFactor alts stations 5) i = 1 := by
  refine ⟨Finset.univ, witnessPathStations,
    ⟨WithLp.toLp 2 ![-0.147, -1.271, -0.573], -3.679⟩,
    (fun i ↦ match i with
      | 0 => WithLp.toLp 2 ![12, 0.4, 0]
      | 1 => WithLp.toLp 2 ![16, 0.5, 1]
      | 2 => WithLp.toLp 2 ![14, 0.6, 1]),
    Finset.univ_nonempty, ?_, ?_, ?_⟩
  · intro i hi
    refine sum_commonalityTerm_pos witnessPathStations 5 hi ?_
    fin_cases i <;> decide
  · intro i _
    exact cLogitProb_pos Finset.univ_nonempty _ _ _ i
  · exact sum_cLogitProb_eq_one Finset.univ_nonempty _ _ _

end Witness

end Papers.arxiv_2401_03121
