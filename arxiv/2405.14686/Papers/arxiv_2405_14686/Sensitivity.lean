module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Harary, "Efficient algorithms for the
   sensitivities of the Pearson correlation coefficient and its statistical significance to
   online data", arXiv:2405.14686 (v1), https://arxiv.org/abs/2405.14686. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_14686.CalculusExtrema
public import Papers.arxiv_2405_14686.StudentTPValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Primary and k-ary Sensitivities, Stationary Boundary Points, and 8-Point P-Value Reduction

Formalizes the primary and `k`-ary sensitivities of the Pearson correlation coefficient (PCC) and
its Student's t p-value over a rectangular feasible box, boundary zero-attainment via topological
connectedness of `\partial \mathcal{F}`, p-value extremum correspondence, and exact finite
8-candidate reduction formulas underlying Algorithm 1 under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2405.14686».primarySensitivityR`,
  `Papers.«arxiv-2405.14686».primarySensitivityP`,
  `Papers.«arxiv-2405.14686».karySensitivityR`,
  `Papers.«arxiv-2405.14686».karySensitivityP`: primary and `k`-ary correlation and p-value
  sensitivities over `F`.
* `Papers.«arxiv-2405.14686».rNext_affine_invariant`,
  `Papers.«arxiv-2405.14686».isPreconnected_frontier_feasibleRegion`,
  `Papers.«arxiv-2405.14686».exists_mem_frontier_rNext_eq_zero`,
  `Papers.«arxiv-2405.14686».exists_mem_feasibleRegion_rNext_eq_zero`: positive-affine invariance,
  boundary preconnectedness, and zero-crossing attainment.
* `Papers.«arxiv-2405.14686».argmax_pNext_eq_argmin_rNext_of_nonneg`,
  `Papers.«arxiv-2405.14686».argmin_pNext_eq_argmax_rNext_of_nonneg`,
  `Papers.«arxiv-2405.14686».argmax_pNext_eq_argmax_rNext_of_nonpos`,
  `Papers.«arxiv-2405.14686».argmin_pNext_eq_argmin_rNext_of_nonpos`: extremum correspondence
  between `pNext` and `rNext`.
* `Papers.«arxiv-2405.14686».feasibleCandidates`,
  `Papers.«arxiv-2405.14686».maxPNext_eq_one_of_straddle`,
  `Papers.«arxiv-2405.14686».exists_isMaxOn_candidates_pNext_of_not_straddle`,
  `Papers.«arxiv-2405.14686».exists_isMinOn_candidates_pNext`,
  `Papers.«arxiv-2405.14686».primarySensitivityR_eq_sup'_feasibleCandidates`,
  `Papers.«arxiv-2405.14686».primarySensitivityP_eq_feasibleCandidates`: 8-point p-value reduction
  and finite-candidate sensitivity formulas.

## Source correspondence

From `main.tex` (`arXiv:2405.14686v1`):
* `\label{def:primary}`, `\label{def:kary}`: `primarySensitivityR`, `primarySensitivityP`,
  `karySensitivityR`, `karySensitivityP`.
* `\label{prop:station}` (and Footnote 3): `rNext_affine_invariant`,
  `isPreconnected_frontier_feasibleRegion`, `exists_mem_frontier_rNext_eq_zero`,
  `exists_mem_feasibleRegion_rNext_eq_zero`.
* `\label{prop:pextr}`: `argmax_pNext_eq_argmin_rNext_of_nonneg`,
  `argmin_pNext_eq_argmax_rNext_of_nonneg`, `argmax_pNext_eq_argmax_rNext_of_nonpos`,
  `argmin_pNext_eq_argmin_rNext_of_nonpos`.
* `\label{lem:8pointp}`: `feasibleIntersections`, `feasibleCandidates`,
  `maxPNext_eq_one_of_straddle`, `exists_isMaxOn_candidates_pNext_of_not_straddle`,
  `isMaxOn_pNext_mem_candidates_of_not_straddle`, `exists_isMinOn_candidates_pNext`,
  `isMinOn_pNext_mem_candidates_of_abs_lt_one`, `primarySensitivityR_eq_sup'_feasibleCandidates`,
  `primarySensitivityP_eq_feasibleCandidates`.
-/

public section
noncomputable section
open MeasureTheory ProbabilityTheory TauCeti Set Topology

namespace Papers.arxiv_2405_14686

section ExtremaAndContinuity
variable {ι : Type*} [Fintype ι]

/-- Supremum `\max_{\mathcal{F}} r_n` of the updated Pearson correlation over `F`. -/
def maxRNext (x y : ι → ℝ) (F : Set (ℝ × ℝ)) : ℝ := sSup (rNext x y '' F)
/-- Infimum `\min_{\mathcal{F}} r_n` of the updated Pearson correlation over `F`. -/
def minRNext (x y : ι → ℝ) (F : Set (ℝ × ℝ)) : ℝ := sInf (rNext x y '' F)
/-- Supremum `\max_{\mathcal{F}} p_n` of the updated p-value over `F`. -/
def maxPNext (x y : ι → ℝ) (F : Set (ℝ × ℝ)) : ℝ := sSup (pNext x y '' F)
/-- Infimum `\min_{\mathcal{F}} p_n` of the updated p-value over `F`. -/
def minPNext (x y : ι → ℝ) (F : Set (ℝ × ℝ)) : ℝ := sInf (pNext x y '' F)

lemma maxRNext_def (x y : ι → ℝ) (F : Set (ℝ × ℝ)) :
    maxRNext x y F = sSup (rNext x y '' F) := by rfl
lemma minRNext_def (x y : ι → ℝ) (F : Set (ℝ × ℝ)) :
    minRNext x y F = sInf (rNext x y '' F) := by rfl
lemma maxPNext_def (x y : ι → ℝ) (F : Set (ℝ × ℝ)) :
    maxPNext x y F = sSup (pNext x y '' F) := by rfl
lemma minPNext_def (x y : ι → ℝ) (F : Set (ℝ × ℝ)) :
    minPNext x y F = sInf (pNext x y '' F) := by rfl

private lemma bddAbove_img {α : Type*} {f : α → ℝ} (C : ℝ) (hC : ∀ a, f a ≤ C) (F : Set α) :
    BddAbove (f '' F) := ⟨C, fun _ ⟨a, _, ha⟩ ↦ ha ▸ hC a⟩
private lemma bddBelow_img {α : Type*} {f : α → ℝ} (c : ℝ) (hc : ∀ a, c ≤ f a) (F : Set α) :
    BddBelow (f '' F) := ⟨c, fun _ ⟨a, _, ha⟩ ↦ ha ▸ hc a⟩

private lemma isMaxOn_iff_eq_sSup_img {α : Type*} {f : α → ℝ} {F : Set α} (hb : BddAbove (f '' F))
    {q : α} (hq : q ∈ F) : IsMaxOn f F q ↔ f q = sSup (f '' F) :=
  isMaxOn_iff.trans ⟨fun h ↦ le_antisymm (le_csSup hb ⟨q, hq, rfl⟩)
    (csSup_le ⟨f q, q, hq, rfl⟩ fun _ ⟨p, hp, r⟩ ↦ r ▸ h p hp),
    fun heq p hp ↦ heq ▸ le_csSup hb ⟨p, hp, rfl⟩⟩
private lemma isMinOn_iff_eq_sInf_img {α : Type*} {f : α → ℝ} {F : Set α} (hb : BddBelow (f '' F))
    {q : α} (hq : q ∈ F) : IsMinOn f F q ↔ f q = sInf (f '' F) :=
  isMinOn_iff.trans ⟨fun h ↦ le_antisymm
    (le_csInf ⟨f q, q, hq, rfl⟩ fun _ ⟨p, hp, r⟩ ↦ r ▸ h p hp)
    (csInf_le hb ⟨q, hq, rfl⟩), fun heq p hp ↦ heq ▸ csInf_le hb ⟨p, hp, rfl⟩⟩

/-- Continuity of `pNext x y` on `ℝ × ℝ` when `2 ≤ |D|` and both variances are positive. -/
theorem continuous_pNext (hcard : 2 ≤ Fintype.card ι) {x y : ι → ℝ}
    (hx : 0 < sampleVariance x) (hy : 0 < sampleVariance y) : Continuous (pNext x y) := by
  have hν : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by
    linarith [show (2 : ℝ) ≤ Fintype.card ι by exact_mod_cast hcard]
  exact (funext (pNext_def x y)) ▸
    continuous_corrPValue_comp hν (continuous_rNext hx hy) (rNext_mem_Icc x y)

/-- Pointwise bound `minRNext x y F ≤ rNext x y q` for `q ∈ F`. -/
theorem minRNext_le_rNext {x y : ι → ℝ} {F : Set (ℝ × ℝ)} {q : ℝ × ℝ} (hq : q ∈ F) :
    minRNext x y F ≤ rNext x y q := minRNext_def x y F ▸
  csInf_le (bddBelow_img (-1) (fun p ↦ (rNext_mem_Icc x y p).1) F) ⟨q, hq, rfl⟩
/-- Pointwise bound `rNext x y q ≤ maxRNext x y F` for `q ∈ F`. -/
theorem rNext_le_maxRNext {x y : ι → ℝ} {F : Set (ℝ × ℝ)} {q : ℝ × ℝ} (hq : q ∈ F) :
    rNext x y q ≤ maxRNext x y F := maxRNext_def x y F ▸
  le_csSup (bddAbove_img 1 (fun p ↦ (rNext_mem_Icc x y p).2) F) ⟨q, hq, rfl⟩
/-- On any nonempty set `F`, `minRNext x y F ≤ maxRNext x y F`. -/
theorem minRNext_le_maxRNext (x y : ι → ℝ) {F : Set (ℝ × ℝ)} (hF : F.Nonempty) :
    minRNext x y F ≤ maxRNext x y F :=
  let ⟨_, hq⟩ := hF; (minRNext_le_rNext hq).trans (rNext_le_maxRNext hq)
/-- For `q ∈ F`, `IsMaxOn (rNext x y) F q ↔ rNext x y q = maxRNext x y F`. -/
theorem isMaxOn_rNext_iff_eq_maxRNext {x y : ι → ℝ} {F : Set (ℝ × ℝ)} {q : ℝ × ℝ} (hq : q ∈ F) :
    IsMaxOn (rNext x y) F q ↔ rNext x y q = maxRNext x y F := maxRNext_def x y F ▸
  isMaxOn_iff_eq_sSup_img (bddAbove_img 1 (fun p ↦ (rNext_mem_Icc x y p).2) F) hq
/-- For `q ∈ F`, `IsMinOn (rNext x y) F q ↔ rNext x y q = minRNext x y F`. -/
theorem isMinOn_rNext_iff_eq_minRNext {x y : ι → ℝ} {F : Set (ℝ × ℝ)} {q : ℝ × ℝ} (hq : q ∈ F) :
    IsMinOn (rNext x y) F q ↔ rNext x y q = minRNext x y F := minRNext_def x y F ▸
  isMinOn_iff_eq_sInf_img (bddBelow_img (-1) (fun p ↦ (rNext_mem_Icc x y p).1) F) hq

/-- Pointwise bound `minPNext x y F ≤ pNext x y q` for `q ∈ F` when `2 ≤ |D|`. -/
theorem minPNext_le_pNext (hcard : 2 ≤ Fintype.card ι) {x y : ι → ℝ} {F : Set (ℝ × ℝ)}
    {q : ℝ × ℝ} (hq : q ∈ F) : minPNext x y F ≤ pNext x y q := minPNext_def x y F ▸
  csInf_le (bddBelow_img 0 (fun p ↦ (pNext_mem_Icc hcard x y p).1) F) ⟨q, hq, rfl⟩
/-- Pointwise bound `pNext x y q ≤ maxPNext x y F` for `q ∈ F` when `2 ≤ |D|`. -/
theorem pNext_le_maxPNext (hcard : 2 ≤ Fintype.card ι) {x y : ι → ℝ} {F : Set (ℝ × ℝ)}
    {q : ℝ × ℝ} (hq : q ∈ F) : pNext x y q ≤ maxPNext x y F := maxPNext_def x y F ▸
  le_csSup (bddAbove_img 1 (fun p ↦ (pNext_mem_Icc hcard x y p).2) F) ⟨q, hq, rfl⟩
/-- On any nonempty set `F` with `2 ≤ |D|`, `minPNext x y F ≤ maxPNext x y F`. -/
theorem minPNext_le_maxPNext (hcard : 2 ≤ Fintype.card ι) (x y : ι → ℝ) {F : Set (ℝ × ℝ)}
    (hF : F.Nonempty) : minPNext x y F ≤ maxPNext x y F :=
  let ⟨_, hq⟩ := hF; (minPNext_le_pNext hcard hq).trans (pNext_le_maxPNext hcard hq)
/-- For `q ∈ F` and `2 ≤ |D|`, `IsMaxOn (pNext x y) F q ↔ pNext x y q = maxPNext x y F`. -/
theorem isMaxOn_pNext_iff_eq_maxPNext (hcard : 2 ≤ Fintype.card ι) {x y : ι → ℝ}
    {F : Set (ℝ × ℝ)} {q : ℝ × ℝ} (hq : q ∈ F) :
    IsMaxOn (pNext x y) F q ↔ pNext x y q = maxPNext x y F := maxPNext_def x y F ▸
  isMaxOn_iff_eq_sSup_img (bddAbove_img 1 (fun p ↦ (pNext_mem_Icc hcard x y p).2) F) hq
/-- For `q ∈ F` and `2 ≤ |D|`, `IsMinOn (pNext x y) F q ↔ pNext x y q = minPNext x y F`. -/
theorem isMinOn_pNext_iff_eq_minPNext (hcard : 2 ≤ Fintype.card ι) {x y : ι → ℝ}
    {F : Set (ℝ × ℝ)} {q : ℝ × ℝ} (hq : q ∈ F) :
    IsMinOn (pNext x y) F q ↔ pNext x y q = minPNext x y F := minPNext_def x y F ▸
  isMinOn_iff_eq_sInf_img (bddBelow_img 0 (fun p ↦ (pNext_mem_Icc hcard x y p).1) F) hq

/-- Attainment of `maxRNext` and `minRNext` on any compact nonempty `F`. -/
theorem exists_eq_maxRNext_and_minRNext {x y : ι → ℝ} (hx : 0 < sampleVariance x)
    (hy : 0 < sampleVariance y) {F : Set (ℝ × ℝ)} (hK : IsCompact F) (hF : F.Nonempty) :
    (∃ q ∈ F, rNext x y q = maxRNext x y F) ∧ (∃ q ∈ F, rNext x y q = minRNext x y F) :=
  let ⟨q1, hq1, h1⟩ := hK.exists_isMaxOn hF (continuous_rNext hx hy).continuousOn
  let ⟨q2, hq2, h2⟩ := hK.exists_isMinOn hF (continuous_rNext hx hy).continuousOn
  ⟨⟨q1, hq1, (isMaxOn_rNext_iff_eq_maxRNext hq1).mp h1⟩,
    ⟨q2, hq2, (isMinOn_rNext_iff_eq_minRNext hq2).mp h2⟩⟩

/-- Attainment of `maxPNext` and `minPNext` on any compact nonempty `F` when `2 ≤ |D|`. -/
theorem exists_eq_maxPNext_and_minPNext (hcard : 2 ≤ Fintype.card ι) {x y : ι → ℝ}
    (hx : 0 < sampleVariance x) (hy : 0 < sampleVariance y)
    {F : Set (ℝ × ℝ)} (hK : IsCompact F) (hF : F.Nonempty) :
    (∃ q ∈ F, pNext x y q = maxPNext x y F) ∧ (∃ q ∈ F, pNext x y q = minPNext x y F) :=
  let ⟨q1, hq1, h1⟩ := hK.exists_isMaxOn hF (continuous_pNext hcard hx hy).continuousOn
  let ⟨q2, hq2, h2⟩ := hK.exists_isMinOn hF (continuous_pNext hcard hx hy).continuousOn
  ⟨⟨q1, hq1, (isMaxOn_pNext_iff_eq_maxPNext hcard hq1).mp h1⟩,
    ⟨q2, hq2, (isMinOn_pNext_iff_eq_minPNext hcard hq2).mp h2⟩⟩

end ExtremaAndContinuity

section Sensitivities
variable {ι : Type*} [Fintype ι]

/-- Primary PCC sensitivity `\Delta_1 r(D, \mathcal{F})` over a feasible set `F`. -/
def primarySensitivityR (x y : ι → ℝ) (F : Set (ℝ × ℝ)) : ℝ :=
  sSup ((fun q ↦ |empiricalCorrelation x y - rNext x y q|) '' F)
/-- Primary p-value sensitivity `\Delta_1 p(D, \mathcal{F})` over a feasible set `F`. -/
def primarySensitivityP (x y : ι → ℝ) (F : Set (ℝ × ℝ)) : ℝ :=
  sSup ((fun q ↦ |datasetPValue x y - pNext x y q|) '' F)
/-- `k`-ary PCC sensitivity `\Delta_k r(D, \mathcal{F})` over `k`-tuples in `F`. -/
def karySensitivityR (k : ℕ) (x y : ι → ℝ) (F : Set (ℝ × ℝ)) : ℝ :=
  sSup ((fun D' : Fin k → ℝ × ℝ ↦ |empiricalCorrelation x y - rNextK k x y D'|) ''
    Set.pi Set.univ (fun _ ↦ F))
/-- `k`-ary p-value sensitivity `\Delta_k p(D, \mathcal{F})` over `k`-tuples in `F`. -/
def karySensitivityP (k : ℕ) (x y : ι → ℝ) (F : Set (ℝ × ℝ)) : ℝ :=
  sSup ((fun D' : Fin k → ℝ × ℝ ↦ |datasetPValue x y - pNextK k x y D'|) ''
    Set.pi Set.univ (fun _ ↦ F))

lemma primarySensitivityR_def (x y : ι → ℝ) (F : Set (ℝ × ℝ)) :
    primarySensitivityR x y F =
      sSup ((fun q ↦ |empiricalCorrelation x y - rNext x y q|) '' F) := by rfl
lemma primarySensitivityP_def (x y : ι → ℝ) (F : Set (ℝ × ℝ)) :
    primarySensitivityP x y F = sSup ((fun q ↦ |datasetPValue x y - pNext x y q|) '' F) := by rfl
lemma karySensitivityR_def (k : ℕ) (x y : ι → ℝ) (F : Set (ℝ × ℝ)) :
    karySensitivityR k x y F =
      sSup ((fun D' : Fin k → ℝ × ℝ ↦ |empiricalCorrelation x y - rNextK k x y D'|) ''
        Set.pi Set.univ (fun _ ↦ F)) := by rfl
lemma karySensitivityP_def (k : ℕ) (x y : ι → ℝ) (F : Set (ℝ × ℝ)) :
    karySensitivityP k x y F =
      sSup ((fun D' : Fin k → ℝ × ℝ ↦ |datasetPValue x y - pNextK k x y D'|) ''
        Set.pi Set.univ (fun _ ↦ F)) := by rfl

private lemma bddAbove_primaryR (x y : ι → ℝ) (F : Set (ℝ × ℝ)) :
    BddAbove ((fun q ↦ |empiricalCorrelation x y - rNext x y q|) '' F) :=
  bddAbove_img 2 (fun q ↦ (abs_sub _ _).trans
    (by linarith [abs_empiricalCorrelation_le_one x y, abs_rNext_le_one x y q])) F
private lemma bddAbove_primaryP (hcard : 3 ≤ Fintype.card ι) (x y : ι → ℝ) (F : Set (ℝ × ℝ)) :
    BddAbove ((fun q ↦ |datasetPValue x y - pNext x y q|) '' F) :=
  bddAbove_img 1 (fun p ↦ abs_le.mpr
    ⟨by linarith [(datasetPValue_mem_Icc hcard x y).1, (pNext_mem_Icc (by omega) x y p).2],
      by linarith [(datasetPValue_mem_Icc hcard x y).2, (pNext_mem_Icc (by omega) x y p).1]⟩) F
private lemma bddAbove_karyR (k : ℕ) (x y : ι → ℝ) (F : Set (ℝ × ℝ)) :
    BddAbove ((fun D' : Fin k → ℝ × ℝ ↦ |empiricalCorrelation x y - rNextK k x y D'|) ''
      Set.pi Set.univ (fun _ ↦ F)) :=
  bddAbove_img 2 (fun D' ↦ (abs_sub _ _).trans
    (by have h2 : |rNextK k x y D'| ≤ 1 := rNextK_def k x y D' ▸ abs_empiricalCorrelation_le_one _ _
        linarith [abs_empiricalCorrelation_le_one x y])) _
private lemma sSup_img_nonneg {α : Type*} {g : α → ℝ} {S : Set α} (hb : BddAbove (g '' S))
    (h0 : ∀ a ∈ S, 0 ≤ g a) : 0 ≤ sSup (g '' S) :=
  S.eq_empty_or_nonempty.elim (fun h ↦ by simp [h]) fun ⟨a, ha⟩ ↦
    (h0 a ha).trans (le_csSup hb ⟨a, ha, rfl⟩)

/-- Nonnegativity of `primarySensitivityR`. -/
theorem primarySensitivityR_nonneg (x y : ι → ℝ) (F : Set (ℝ × ℝ)) :
    0 ≤ primarySensitivityR x y F :=
  primarySensitivityR_def x y F ▸ sSup_img_nonneg (bddAbove_primaryR x y F) fun _ _ ↦ abs_nonneg _
/-- Nonnegativity of `primarySensitivityP` when `3 ≤ |D|`. -/
theorem primarySensitivityP_nonneg (hcard : 3 ≤ Fintype.card ι) (x y : ι → ℝ) (F : Set (ℝ × ℝ)) :
    0 ≤ primarySensitivityP x y F :=
  primarySensitivityP_def x y F ▸ sSup_img_nonneg (bddAbove_primaryP hcard x y F)
    fun _ _ ↦ abs_nonneg _
/-- Nonnegativity of `karySensitivityR`. -/
theorem karySensitivityR_nonneg (k : ℕ) (x y : ι → ℝ) (F : Set (ℝ × ℝ)) :
    0 ≤ karySensitivityR k x y F :=
  karySensitivityR_def k x y F ▸ sSup_img_nonneg (bddAbove_karyR k x y F) fun _ _ ↦ abs_nonneg _
/-- Nonnegativity of `karySensitivityP` when `3 ≤ |D|` and `3 ≤ |D| + k`. -/
theorem karySensitivityP_nonneg (hcard : 3 ≤ Fintype.card ι) {k : ℕ}
    (hk : 3 ≤ Fintype.card ι + k) (x y : ι → ℝ) (F : Set (ℝ × ℝ)) :
    0 ≤ karySensitivityP k x y F := by
  have hν : (0 : ℝ) < (Fintype.card ι : ℝ) + (k : ℝ) - 2 := by
    linarith [show (3 : ℝ) ≤ (Fintype.card ι : ℝ) + (k : ℝ) by exact_mod_cast hk]
  exact karySensitivityP_def k x y F ▸ sSup_img_nonneg (bddAbove_img 1 (fun D' ↦ by
    have h1 := datasetPValue_mem_Icc hcard x y
    have h2 : pNextK k x y D' ∈ Set.Icc 0 1 := pNextK_def k x y D' ▸ corrPValue_mem_Icc hν _
    exact abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩) _) fun _ _ ↦ abs_nonneg _

/-- Reindexing invariance of `primarySensitivityR`. -/
theorem primarySensitivityR_comp_equiv {ι' : Type*} [Fintype ι'] (e : ι' ≃ ι)
    (x y : ι → ℝ) (F : Set (ℝ × ℝ)) :
    primarySensitivityR (x ∘ e) (y ∘ e) F = primarySensitivityR x y F := by
  rw [primarySensitivityR_def, primarySensitivityR_def, empiricalCorrelation_comp_equiv]
  simp_rw [rNext_comp_equiv e]
/-- Reindexing invariance of `primarySensitivityP`. -/
theorem primarySensitivityP_comp_equiv {ι' : Type*} [Fintype ι'] (e : ι' ≃ ι)
    (x y : ι → ℝ) (F : Set (ℝ × ℝ)) :
    primarySensitivityP (x ∘ e) (y ∘ e) F = primarySensitivityP x y F := by
  rw [primarySensitivityP_def, primarySensitivityP_def, datasetPValue_def, datasetPValue_def,
    Fintype.card_congr e, empiricalCorrelation_comp_equiv]
  simp_rw [pNext_comp_equiv e]

private lemma image_univ_pi_fin_one {g : (Fin 1 → ℝ × ℝ) → ℝ} {h : ℝ × ℝ → ℝ}
    (hgh : ∀ q, g (fun _ ↦ q) = h q) (F : Set (ℝ × ℝ)) :
    g '' Set.pi Set.univ (fun _ : Fin 1 ↦ F) = h '' F := by
  ext v; simp only [mem_image, mem_univ_pi]
  refine ⟨fun ⟨D', hD', hv⟩ ↦ ?_, fun ⟨q, hq, hv⟩ ↦ ⟨fun _ ↦ q, fun _ ↦ hq, by rwa [hgh]⟩⟩
  have hfun : D' = fun _ : Fin 1 ↦ D' 0 := funext fun j ↦ congrArg D' (Subsingleton.elim j 0)
  exact ⟨D' 0, hD' 0, hv ▸ by rw [hfun, hgh]⟩

/-- At `k = 1`, `karySensitivityR 1` coincides with `primarySensitivityR`. -/
theorem karySensitivityR_one_eq_primarySensitivityR (x y : ι → ℝ) (F : Set (ℝ × ℝ)) :
    karySensitivityR 1 x y F = primarySensitivityR x y F :=
  karySensitivityR_def 1 x y F ▸ primarySensitivityR_def x y F ▸
    congrArg sSup (image_univ_pi_fin_one (fun q ↦ by rw [rNextK_one_eq_rNext]) F)
/-- At `k = 1`, `karySensitivityP 1` coincides with `primarySensitivityP`. -/
theorem karySensitivityP_one_eq_primarySensitivityP (x y : ι → ℝ) (F : Set (ℝ × ℝ)) :
    karySensitivityP 1 x y F = primarySensitivityP x y F :=
  karySensitivityP_def 1 x y F ▸ primarySensitivityP_def x y F ▸
    congrArg sSup (image_univ_pi_fin_one (fun q ↦ by rw [pNextK_one_eq_pNext]) F)

/-- Appending any `k` observations to a positive-variance sample keeps `sampleVariance` positive. -/
theorem sampleVariance_appendMany_pos {x : ι → ℝ} (hx : 0 < sampleVariance x) {k : ℕ}
    (xNew : Fin k → ℝ) : 0 < sampleVariance (appendMany x xNew) :=
  let ⟨i, j, hij⟩ := (sampleVariance_pos_iff x).mp hx
  (sampleVariance_pos_iff (appendMany x xNew)).mpr ⟨Sum.inl i, Sum.inl j, by simpa using hij⟩

private lemma continuous_sampleMean_fin {α : Type*} [Fintype α] :
    Continuous (fun z : α → ℝ ↦ sampleMean z) := by rw [funext sampleMean_apply]; fun_prop
private lemma continuous_sampleVariance_fin {α : Type*} [Fintype α] :
    Continuous (fun z : α → ℝ ↦ sampleVariance z) := by
  have heq : (fun z : α → ℝ ↦ sampleVariance z) =
      fun z : α → ℝ ↦ (∑ a : α, (z a - sampleMean z) ^ 2) / (Fintype.card α : ℝ) := by
    ext z; rw [sampleVariance_def, sampleCentralMoment_def]
  rw [heq]; have := continuous_sampleMean_fin (α := α); fun_prop
private lemma continuous_sampleCovariance_fin {α : Type*} [Fintype α] :
    Continuous (fun p : (α → ℝ) × (α → ℝ) ↦ sampleCovariance p.1 p.2) := by
  rw [funext fun p : (α → ℝ) × (α → ℝ) ↦ sampleCovariance_def p.1 p.2]
  have := continuous_sampleMean_fin (α := α); fun_prop

/-- Continuity of `rNextK k x y` on `Fin k → ℝ × ℝ` under positive variances of `x` and `y`. -/
theorem continuous_rNextK (k : ℕ) {x y : ι → ℝ} (hx : 0 < sampleVariance x)
    (hy : 0 < sampleVariance y) : Continuous (rNextK k x y) := by
  set fx : (Fin k → ℝ × ℝ) → ι ⊕ Fin k → ℝ := fun D' ↦ appendMany x (fun j ↦ (D' j).1)
  set fy : (Fin k → ℝ × ℝ) → ι ⊕ Fin k → ℝ := fun D' ↦ appendMany y (fun j ↦ (D' j).2)
  have hfx : Continuous fx := continuous_pi_iff.mpr fun s ↦ s.rec
    (fun _ ↦ by simp only [fx, appendMany_inl]; exact continuous_const)
    (fun j ↦ by simp only [fx, appendMany_inr]; exact continuous_fst.comp (continuous_apply j))
  have hfy : Continuous fy := continuous_pi_iff.mpr fun s ↦ s.rec
    (fun _ ↦ by simp only [fy, appendMany_inl]; exact continuous_const)
    (fun j ↦ by simp only [fy, appendMany_inr]; exact continuous_snd.comp (continuous_apply j))
  have heq : rNextK k x y = fun D' ↦ sampleCovariance (fx D') (fy D') /
      (Real.sqrt (sampleVariance (fx D')) * Real.sqrt (sampleVariance (fy D'))) := by
    ext D'; rw [rNextK_def, empiricalCorrelation_def, sampleStdDev_def, sampleStdDev_def]
  exact heq ▸ (continuous_sampleCovariance_fin.comp (hfx.prodMk hfy)).div
    ((Real.continuous_sqrt.comp (continuous_sampleVariance_fin.comp hfx)).mul
      (Real.continuous_sqrt.comp (continuous_sampleVariance_fin.comp hfy)))
    fun _ ↦ mul_ne_zero (Real.sqrt_ne_zero'.mpr (sampleVariance_appendMany_pos hx _))
      (Real.sqrt_ne_zero'.mpr (sampleVariance_appendMany_pos hy _))

/-- Continuity of `pNextK k x y` on `Fin k → ℝ × ℝ` when `3 ≤ |D| + k` and variances are
positive. -/
theorem continuous_pNextK {k : ℕ} (hk : 3 ≤ Fintype.card ι + k) {x y : ι → ℝ}
    (hx : 0 < sampleVariance x) (hy : 0 < sampleVariance y) : Continuous (pNextK k x y) := by
  have hν : (0 : ℝ) < (Fintype.card ι : ℝ) + (k : ℝ) - 2 := by
    linarith [show (3 : ℝ) ≤ (Fintype.card ι : ℝ) + (k : ℝ) by exact_mod_cast hk]
  exact (funext (pNextK_def k x y)) ▸ continuous_corrPValue_comp hν (continuous_rNextK k hx hy)
    fun D' ↦ rNextK_def k x y D' ▸ abs_le.mp (abs_empiricalCorrelation_le_one _ _)

private lemma exists_eq_sSup_on_compact {α : Type*} [TopologicalSpace α] {S : Set α}
    (hK : IsCompact S) (hS : S.Nonempty) {g : α → ℝ} (hg : Continuous g) :
    ∃ a ∈ S, g a = sSup (g '' S) :=
  let ⟨a, ha, hmax⟩ := hK.exists_isMaxOn hS hg.continuousOn
  ⟨a, ha, (isMaxOn_iff_eq_sSup_img (hK.image_of_continuousOn hg.continuousOn).bddAbove ha).mp hmax⟩

/-- Attainment of `primarySensitivityR` on a nonempty feasible box `feasibleRegion lx ux ly uy`. -/
theorem exists_eq_primarySensitivityR {x y : ι → ℝ} {lx ux ly uy : ℝ}
    (hlx : lx ≤ ux) (hly : ly ≤ uy) (hx : 0 < sampleVariance x) (hy : 0 < sampleVariance y) :
    ∃ q ∈ feasibleRegion lx ux ly uy,
      |empiricalCorrelation x y - rNext x y q| =
        primarySensitivityR x y (feasibleRegion lx ux ly uy) :=
  primarySensitivityR_def x y _ ▸ exists_eq_sSup_on_compact (isCompact_feasibleRegion lx ux ly uy)
    ((nonempty_feasibleRegion_iff lx ux ly uy).mpr ⟨hlx, hly⟩)
    (continuous_abs.comp (continuous_const.sub (continuous_rNext hx hy)))
/-- Attainment of `primarySensitivityP` on a nonempty feasible box when `2 ≤ |D|`. -/
theorem exists_eq_primarySensitivityP (hcard : 2 ≤ Fintype.card ι) {x y : ι → ℝ} {lx ux ly uy : ℝ}
    (hlx : lx ≤ ux) (hly : ly ≤ uy) (hx : 0 < sampleVariance x) (hy : 0 < sampleVariance y) :
    ∃ q ∈ feasibleRegion lx ux ly uy,
      |datasetPValue x y - pNext x y q| =
        primarySensitivityP x y (feasibleRegion lx ux ly uy) :=
  primarySensitivityP_def x y _ ▸ exists_eq_sSup_on_compact (isCompact_feasibleRegion lx ux ly uy)
    ((nonempty_feasibleRegion_iff lx ux ly uy).mpr ⟨hlx, hly⟩)
    (continuous_abs.comp (continuous_const.sub (continuous_pNext hcard hx hy)))
/-- Attainment of `karySensitivityR` on `F^k` for a nonempty feasible box `F`. -/
theorem exists_eq_karySensitivityR (k : ℕ) {x y : ι → ℝ} {lx ux ly uy : ℝ}
    (hlx : lx ≤ ux) (hly : ly ≤ uy) (hx : 0 < sampleVariance x) (hy : 0 < sampleVariance y) :
    ∃ D' ∈ Set.pi Set.univ (fun _ : Fin k ↦ feasibleRegion lx ux ly uy),
      |empiricalCorrelation x y - rNextK k x y D'| =
        karySensitivityR k x y (feasibleRegion lx ux ly uy) :=
  let ⟨p₀, hp₀⟩ := (nonempty_feasibleRegion_iff lx ux ly uy).mpr ⟨hlx, hly⟩
  karySensitivityR_def k x y _ ▸ exists_eq_sSup_on_compact
    (isCompact_univ_pi fun _ ↦ isCompact_feasibleRegion lx ux ly uy) ⟨fun _ ↦ p₀, fun _ _ ↦ hp₀⟩
    (continuous_abs.comp (continuous_const.sub (continuous_rNextK k hx hy)))
/-- Attainment of `karySensitivityP` on `F^k` when `3 ≤ |D| + k`. -/
theorem exists_eq_karySensitivityP {k : ℕ} (hk : 3 ≤ Fintype.card ι + k) {x y : ι → ℝ}
    {lx ux ly uy : ℝ} (hlx : lx ≤ ux) (hly : ly ≤ uy)
    (hx : 0 < sampleVariance x) (hy : 0 < sampleVariance y) :
    ∃ D' ∈ Set.pi Set.univ (fun _ : Fin k ↦ feasibleRegion lx ux ly uy),
      |datasetPValue x y - pNextK k x y D'| =
        karySensitivityP k x y (feasibleRegion lx ux ly uy) :=
  let ⟨p₀, hp₀⟩ := (nonempty_feasibleRegion_iff lx ux ly uy).mpr ⟨hlx, hly⟩
  karySensitivityP_def k x y _ ▸ exists_eq_sSup_on_compact
    (isCompact_univ_pi fun _ ↦ isCompact_feasibleRegion lx ux ly uy) ⟨fun _ ↦ p₀, fun _ _ ↦ hp₀⟩
    (continuous_abs.comp (continuous_const.sub (continuous_pNextK hk hx hy)))

end Sensitivities

section StationaryPoint
variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
private lemma bounds_of_dataset {x y : ι → ℝ} {lx ux ly uy : ℝ} [Nonempty ι]
    (hD : ∀ i : ι, (x i, y i) ∈ feasibleRegion lx ux ly uy) : lx ≤ ux ∧ ly ≤ uy :=
  let ⟨i₀⟩ := ‹Nonempty ι›; let hi := mem_feasibleRegion.mp (hD i₀)
  ⟨hi.1.1.trans hi.1.2, hi.2.1.trans hi.2.2⟩

/-- Positive-scaling and translation invariance of `rNext`. -/
theorem rNext_affine_invariant {ax ay : ℝ} (hax : 0 < ax) (hay : 0 < ay) (bx by_ : ℝ)
    (x y : ι → ℝ) (q : ℝ × ℝ) :
    rNext (fun i ↦ ax * x i + bx) (fun i ↦ ay * y i + by_) (ax * q.1 + bx, ay * q.2 + by_) =
      rNext x y q := by
  rw [rNext_def, rNext_def]
  have hx' : appendOne (fun i ↦ ax * x i + bx) (ax * q.1 + bx) =
      fun o ↦ ax * appendOne x q.1 o + bx := by ext o; cases o <;> simp
  have hy' : appendOne (fun i ↦ ay * y i + by_) (ay * q.2 + by_) =
      fun o ↦ ay * appendOne y q.2 o + by_ := by ext o; cases o <;> simp
  rw [hx', hy', empiricalCorrelation_add_const_left, empiricalCorrelation_add_const_right,
    empiricalCorrelation_const_mul_pos_left hax, empiricalCorrelation_const_mul_pos_right hay]

/-- Topological frontier `\partial \mathcal{F}` of a nonempty feasible rectangle is preconnected. -/
theorem isPreconnected_frontier_feasibleRegion {lx ux ly uy : ℝ} (hx : lx ≤ ux) (hy : ly ≤ uy) :
    IsPreconnected (frontier (feasibleRegion lx ux ly uy)) := by
  rw [frontier_feasibleRegion_eq_union_edges hx hy]
  have h1 := IsPreconnected.union (ux, uy) (by simp [upperYEdge_def, hx])
    (by simp [upperXEdge_def, hy])
    (upperYEdge_def lx ux uy ▸ isPreconnected_Icc.prod isPreconnected_singleton)
    (upperXEdge_def ux ly uy ▸ isPreconnected_singleton.prod isPreconnected_Icc)
  have h2 := IsPreconnected.union (ux, ly) (Or.inr (by simp [upperXEdge_def, hy]))
    (by simp [lowerYEdge_def, hx]) h1
    (lowerYEdge_def lx ux ly ▸ isPreconnected_Icc.prod isPreconnected_singleton)
  have h3 := IsPreconnected.union (lx, ly) (Or.inr (by simp [lowerYEdge_def, hx]))
    (by simp [lowerXEdge_def, hy]) h2
    (lowerXEdge_def lx ly uy ▸ isPreconnected_singleton.prod isPreconnected_Icc)
  have heq : upperYEdge lx ux uy ∪ lowerYEdge lx ux ly ∪ upperXEdge ux ly uy ∪ lowerXEdge lx ly uy =
      ((upperYEdge lx ux uy ∪ upperXEdge ux ly uy) ∪ lowerYEdge lx ux ly) ∪
        lowerXEdge lx ly uy := by ext p; simp only [mem_union]; tauto
  rwa [heq]

/-- Boundary zero-attainment: if `minRNext ≤ 0 ≤ maxRNext` on `F`, then `rNext x y` vanishes at
some boundary point `q ∈ frontier F`. -/
theorem exists_mem_frontier_rNext_eq_zero {x y : ι → ℝ} {lx ux ly uy : ℝ}
    (hD : ∀ i : ι, (x i, y i) ∈ feasibleRegion lx ux ly uy)
    (hx : 0 < sampleVariance x) (hy : 0 < sampleVariance y)
    (hmin : minRNext x y (feasibleRegion lx ux ly uy) ≤ 0)
    (hmax : 0 ≤ maxRNext x y (feasibleRegion lx ux ly uy)) :
    ∃ q ∈ frontier (feasibleRegion lx ux ly uy), rNext x y q = 0 := by
  have : Nonempty ι := nonempty_of_sampleVariance_pos hx
  obtain ⟨hlx, hly⟩ := bounds_of_dataset hD
  obtain ⟨qMin, hqMinFr, hMin⟩ := exists_isMinOn_frontier_rNext hD hx hy
  obtain ⟨qMax, hqMaxFr, hMax⟩ := exists_isMaxOn_frontier_rNext hD hx hy
  have h0 : (0 : ℝ) ∈ Set.Icc (rNext x y qMin) (rNext x y qMax) := by
    rw [(isMinOn_rNext_iff_eq_minRNext (frontier_feasibleRegion_subset hqMinFr)).mp hMin,
      (isMaxOn_rNext_iff_eq_maxRNext (frontier_feasibleRegion_subset hqMaxFr)).mp hMax]
    exact ⟨hmin, hmax⟩
  exact (isPreconnected_frontier_feasibleRegion hlx hly).intermediate_value
    hqMinFr hqMaxFr (continuous_rNext hx hy).continuousOn h0

/-- Feasible-box zero-attainment: if `minRNext ≤ 0 ≤ maxRNext` on `F`, then there exists
`q ∈ feasibleRegion lx ux ly uy` such that `rNext x y q = 0`. -/
theorem exists_mem_feasibleRegion_rNext_eq_zero {x y : ι → ℝ} {lx ux ly uy : ℝ}
    (hD : ∀ i : ι, (x i, y i) ∈ feasibleRegion lx ux ly uy)
    (hx : 0 < sampleVariance x) (hy : 0 < sampleVariance y)
    (hmin : minRNext x y (feasibleRegion lx ux ly uy) ≤ 0)
    (hmax : 0 ≤ maxRNext x y (feasibleRegion lx ux ly uy)) :
    ∃ q ∈ feasibleRegion lx ux ly uy, rNext x y q = 0 :=
  let ⟨q, hqFr, hq0⟩ := exists_mem_frontier_rNext_eq_zero hD hx hy hmin hmax
  ⟨q, frontier_feasibleRegion_subset hqFr, hq0⟩

end StationaryPoint

section PValueExtremaCorrespondence
variable {ι : Type*} [Fintype ι]

/-- When `rNext ≥ 0` on `F`, `pNext` is maximized on `F` at `q` iff `rNext` is minimized on `F`
at `q`. -/
theorem isMaxOn_pNext_iff_isMinOn_rNext_of_forall_nonneg (hcard : 2 ≤ Fintype.card ι)
    {x y : ι → ℝ} {F : Set (ℝ × ℝ)} (hnn : ∀ p ∈ F, 0 ≤ rNext x y p) {q : ℝ × ℝ} (hq : q ∈ F) :
    IsMaxOn (pNext x y) F q ↔ IsMinOn (rNext x y) F q :=
  isMaxOn_iff.trans <| (forall₂_congr fun p hp ↦ by
    rw [pNext_le_iff_abs_ge hcard, abs_of_nonneg (hnn q hq), abs_of_nonneg (hnn p hp)]).trans
    isMinOn_iff.symm
/-- When `rNext ≥ 0` on `F`, `pNext` is minimized on `F` at `q` iff `rNext` is maximized on `F`
at `q`. -/
theorem isMinOn_pNext_iff_isMaxOn_rNext_of_forall_nonneg (hcard : 2 ≤ Fintype.card ι)
    {x y : ι → ℝ} {F : Set (ℝ × ℝ)} (hnn : ∀ p ∈ F, 0 ≤ rNext x y p) {q : ℝ × ℝ} (hq : q ∈ F) :
    IsMinOn (pNext x y) F q ↔ IsMaxOn (rNext x y) F q :=
  isMinOn_iff.trans <| (forall₂_congr fun p hp ↦ by
    rw [pNext_le_iff_abs_ge hcard, abs_of_nonneg (hnn p hp), abs_of_nonneg (hnn q hq)]).trans
    isMaxOn_iff.symm
/-- When `rNext ≤ 0` on `F`, `pNext` is maximized on `F` at `q` iff `rNext` is maximized on `F`
at `q`. -/
theorem isMaxOn_pNext_iff_isMaxOn_rNext_of_forall_nonpos (hcard : 2 ≤ Fintype.card ι)
    {x y : ι → ℝ} {F : Set (ℝ × ℝ)} (hnp : ∀ p ∈ F, rNext x y p ≤ 0) {q : ℝ × ℝ} (hq : q ∈ F) :
    IsMaxOn (pNext x y) F q ↔ IsMaxOn (rNext x y) F q :=
  isMaxOn_iff.trans <| (forall₂_congr fun p hp ↦ by
    rw [pNext_le_iff_abs_ge hcard, abs_of_nonpos (hnp q hq), abs_of_nonpos (hnp p hp),
      neg_le_neg_iff]).trans isMaxOn_iff.symm
/-- When `rNext ≤ 0` on `F`, `pNext` is minimized on `F` at `q` iff `rNext` is minimized on `F`
at `q`. -/
theorem isMinOn_pNext_iff_isMinOn_rNext_of_forall_nonpos (hcard : 2 ≤ Fintype.card ι)
    {x y : ι → ℝ} {F : Set (ℝ × ℝ)} (hnp : ∀ p ∈ F, rNext x y p ≤ 0) {q : ℝ × ℝ} (hq : q ∈ F) :
    IsMinOn (pNext x y) F q ↔ IsMinOn (rNext x y) F q :=
  isMinOn_iff.trans <| (forall₂_congr fun p hp ↦ by
    rw [pNext_le_iff_abs_ge hcard, abs_of_nonpos (hnp p hp), abs_of_nonpos (hnp q hq),
      neg_le_neg_iff]).trans isMinOn_iff.symm

/-- Set equality `\argmax_F p_n = \argmin_F r_n` under `0 ≤ minRNext x y F`. -/
theorem argmax_pNext_eq_argmin_rNext_of_nonneg (hcard : 2 ≤ Fintype.card ι)
    {x y : ι → ℝ} {F : Set (ℝ × ℝ)} (hmin : 0 ≤ minRNext x y F) :
    {q ∈ F | IsMaxOn (pNext x y) F q} = {q ∈ F | IsMinOn (rNext x y) F q} :=
  Set.ext fun _ ↦ and_congr_right (isMaxOn_pNext_iff_isMinOn_rNext_of_forall_nonneg hcard
    fun _ hp ↦ hmin.trans (minRNext_le_rNext hp))
/-- Set equality `\argmin_F p_n = \argmax_F r_n` under `0 ≤ minRNext x y F`. -/
theorem argmin_pNext_eq_argmax_rNext_of_nonneg (hcard : 2 ≤ Fintype.card ι)
    {x y : ι → ℝ} {F : Set (ℝ × ℝ)} (hmin : 0 ≤ minRNext x y F) :
    {q ∈ F | IsMinOn (pNext x y) F q} = {q ∈ F | IsMaxOn (rNext x y) F q} :=
  Set.ext fun _ ↦ and_congr_right (isMinOn_pNext_iff_isMaxOn_rNext_of_forall_nonneg hcard
    fun _ hp ↦ hmin.trans (minRNext_le_rNext hp))
/-- Set equality `\argmax_F p_n = \argmax_F r_n` under `maxRNext x y F ≤ 0`. -/
theorem argmax_pNext_eq_argmax_rNext_of_nonpos (hcard : 2 ≤ Fintype.card ι)
    {x y : ι → ℝ} {F : Set (ℝ × ℝ)} (hmax : maxRNext x y F ≤ 0) :
    {q ∈ F | IsMaxOn (pNext x y) F q} = {q ∈ F | IsMaxOn (rNext x y) F q} :=
  Set.ext fun _ ↦ and_congr_right (isMaxOn_pNext_iff_isMaxOn_rNext_of_forall_nonpos hcard
    fun _ hp ↦ (rNext_le_maxRNext hp).trans hmax)
/-- Set equality `\argmin_F p_n = \argmin_F r_n` under `maxRNext x y F ≤ 0`. -/
theorem argmin_pNext_eq_argmin_rNext_of_nonpos (hcard : 2 ≤ Fintype.card ι)
    {x y : ι → ℝ} {F : Set (ℝ × ℝ)} (hmax : maxRNext x y F ≤ 0) :
    {q ∈ F | IsMinOn (pNext x y) F q} = {q ∈ F | IsMinOn (rNext x y) F q} :=
  Set.ext fun _ ↦ and_congr_right (isMinOn_pNext_iff_isMinOn_rNext_of_forall_nonpos hcard
    fun _ hp ↦ (rNext_le_maxRNext hp).trans hmax)

end PValueExtremaCorrespondence

section EightPointPValueAndFormulas
variable {ι : Type*} [Fintype ι]

/-- Intersection candidates filtered to those lying inside `[\ell_x, u_x] × [\ell_y, u_y]`. -/
def feasibleIntersections (x y : ι → ℝ) (lx ux ly uy : ℝ) : Finset (ℝ × ℝ) :=
  (intersectionPoints x y lx ux ly uy).filter fun q ↦
    (lx ≤ q.1 ∧ q.1 ≤ ux) ∧ (ly ≤ q.2 ∧ q.2 ≤ uy)
/-- Filtered feasible candidate set `\mathcal{C} \cup (\mathcal{I}_{n-1} \cap \mathcal{F})`. -/
def feasibleCandidates (x y : ι → ℝ) (lx ux ly uy : ℝ) : Finset (ℝ × ℝ) :=
  cornerPoints lx ux ly uy ∪ feasibleIntersections x y lx ux ly uy

lemma feasibleIntersections_def (x y : ι → ℝ) (lx ux ly uy : ℝ) :
    feasibleIntersections x y lx ux ly uy = (intersectionPoints x y lx ux ly uy).filter fun q ↦
      (lx ≤ q.1 ∧ q.1 ≤ ux) ∧ (ly ≤ q.2 ∧ q.2 ≤ uy) := by rfl
lemma feasibleCandidates_def (x y : ι → ℝ) (lx ux ly uy : ℝ) :
    feasibleCandidates x y lx ux ly uy =
      cornerPoints lx ux ly uy ∪ feasibleIntersections x y lx ux ly uy := by rfl

/-- `feasibleCandidates` is always nonempty (containing `(lx, ly)`). -/
theorem feasibleCandidates_nonempty (x y : ι → ℝ) (lx ux ly uy : ℝ) :
    (feasibleCandidates x y lx ux ly uy).Nonempty :=
  ⟨(lx, ly), by rw [feasibleCandidates_def, Finset.mem_union, cornerPoints_def]; simp⟩
/-- `feasibleCandidates` contains at most 8 points. -/
theorem card_feasibleCandidates_le (x y : ι → ℝ) (lx ux ly uy : ℝ) :
    (feasibleCandidates x y lx ux ly uy).card ≤ 8 := by
  refine (Finset.card_le_card ?_).trans (card_corner_union_intersection_le x y lx ux ly uy)
  rw [feasibleCandidates_def, feasibleIntersections_def]
  exact Finset.union_subset_union Finset.Subset.rfl (Finset.filter_subset _ _)
/-- When `lx ≤ ux` and `ly ≤ uy`, every point in `feasibleCandidates` lies in `feasibleRegion`. -/
theorem feasibleCandidates_subset_feasibleRegion {x y : ι → ℝ} {lx ux ly uy : ℝ}
    (hx : lx ≤ ux) (hy : ly ≤ uy) :
    (feasibleCandidates x y lx ux ly uy : Set (ℝ × ℝ)) ⊆ feasibleRegion lx ux ly uy := fun _ hq ↦ by
  rw [Finset.mem_coe, feasibleCandidates_def, Finset.mem_union] at hq
  refine hq.elim (fun hc ↦ cornerPoints_subset_feasibleRegion hx hy (Finset.mem_coe.mpr hc))
    fun hi ↦ mem_feasibleRegion.mpr ?_
  rw [feasibleIntersections_def, Finset.mem_filter] at hi; exact hi.2

private lemma mem_feasibleCandidates_of_raw {x y : ι → ℝ} {lx ux ly uy : ℝ}
    {q : ℝ × ℝ} (hraw : q ∈ cornerPoints lx ux ly uy ∪ intersectionPoints x y lx ux ly uy)
    (hqF : q ∈ feasibleRegion lx ux ly uy) : q ∈ feasibleCandidates x y lx ux ly uy := by
  rw [feasibleCandidates_def, Finset.mem_union, feasibleIntersections_def]
  exact (Finset.mem_union.mp hraw).imp id fun hi ↦
    Finset.mem_filter.mpr ⟨hi, mem_feasibleRegion.mp hqF⟩

/-- `rNext` attains its global maximum on `F` at a member of `feasibleCandidates`. -/
theorem exists_isMaxOn_feasibleCandidates_rNext {x y : ι → ℝ} {lx ux ly uy : ℝ}
    (hD : ∀ i : ι, (x i, y i) ∈ feasibleRegion lx ux ly uy)
    (hx : 0 < sampleVariance x) (hy : 0 < sampleVariance y) :
    ∃ q ∈ feasibleCandidates x y lx ux ly uy,
      IsMaxOn (rNext x y) (feasibleRegion lx ux ly uy) q :=
  let ⟨q, ⟨hqRaw, hqF⟩, hmax⟩ := exists_isMaxOn_candidates_rNext hD hx hy
  ⟨q, mem_feasibleCandidates_of_raw (Finset.mem_coe.mp hqRaw) hqF, hmax⟩
/-- `rNext` attains its global minimum on `F` at a member of `feasibleCandidates`. -/
theorem exists_isMinOn_feasibleCandidates_rNext {x y : ι → ℝ} {lx ux ly uy : ℝ}
    (hD : ∀ i : ι, (x i, y i) ∈ feasibleRegion lx ux ly uy)
    (hx : 0 < sampleVariance x) (hy : 0 < sampleVariance y) :
    ∃ q ∈ feasibleCandidates x y lx ux ly uy,
      IsMinOn (rNext x y) (feasibleRegion lx ux ly uy) q :=
  let ⟨q, ⟨hqRaw, hqF⟩, hmin⟩ := exists_isMinOn_candidates_rNext hD hx hy
  ⟨q, mem_feasibleCandidates_of_raw (Finset.mem_coe.mp hqRaw) hqF, hmin⟩

/-- When `minRNext ≤ 0 ≤ maxRNext`, there exists `q ∈ frontier F` maximizing `pNext x y` on `F`
with `pNext x y q = 1`. -/
theorem exists_mem_frontier_isMaxOn_pNext_eq_one_of_straddle (hcard : 2 ≤ Fintype.card ι)
    {x y : ι → ℝ} {lx ux ly uy : ℝ} (hD : ∀ i : ι, (x i, y i) ∈ feasibleRegion lx ux ly uy)
    (hx : 0 < sampleVariance x) (hy : 0 < sampleVariance y)
    (hmin : minRNext x y (feasibleRegion lx ux ly uy) ≤ 0)
    (hmax : 0 ≤ maxRNext x y (feasibleRegion lx ux ly uy)) :
    ∃ q ∈ frontier (feasibleRegion lx ux ly uy),
      IsMaxOn (pNext x y) (feasibleRegion lx ux ly uy) q ∧ pNext x y q = 1 :=
  let ⟨q, hqFr, hr0⟩ := exists_mem_frontier_rNext_eq_zero hD hx hy hmin hmax
  let hp1 : pNext x y q = 1 := (pNext_eq_one_iff hcard).mpr hr0
  ⟨q, hqFr, isMaxOn_iff.mpr fun p _ ↦ hp1 ▸ (pNext_mem_Icc hcard x y p).2, hp1⟩

/-- When `minRNext ≤ 0 ≤ maxRNext` on `F`, `maxPNext x y F = 1`. -/
theorem maxPNext_eq_one_of_straddle (hcard : 2 ≤ Fintype.card ι) {x y : ι → ℝ} {lx ux ly uy : ℝ}
    (hD : ∀ i : ι, (x i, y i) ∈ feasibleRegion lx ux ly uy)
    (hx : 0 < sampleVariance x) (hy : 0 < sampleVariance y)
    (hmin : minRNext x y (feasibleRegion lx ux ly uy) ≤ 0)
    (hmax : 0 ≤ maxRNext x y (feasibleRegion lx ux ly uy)) :
    maxPNext x y (feasibleRegion lx ux ly uy) = 1 :=
  let ⟨_, hqFr, hMax, hp1⟩ :=
    exists_mem_frontier_isMaxOn_pNext_eq_one_of_straddle hcard hD hx hy hmin hmax
  ((isMaxOn_pNext_iff_eq_maxPNext hcard (frontier_feasibleRegion_subset hqFr)).mp hMax).symm.trans
    hp1

/-- When `rNext` does not straddle `0` on `F`, `pNext` attains its global maximum on `F` at a
member of `feasibleCandidates`. -/
theorem exists_isMaxOn_candidates_pNext_of_not_straddle (hcard : 2 ≤ Fintype.card ι)
    {x y : ι → ℝ} {lx ux ly uy : ℝ} (hD : ∀ i : ι, (x i, y i) ∈ feasibleRegion lx ux ly uy)
    (hx : 0 < sampleVariance x) (hy : 0 < sampleVariance y)
    (hnot : ¬ (minRNext x y (feasibleRegion lx ux ly uy) ≤ 0 ∧
      0 ≤ maxRNext x y (feasibleRegion lx ux ly uy))) :
    ∃ q ∈ feasibleCandidates x y lx ux ly uy,
      IsMaxOn (pNext x y) (feasibleRegion lx ux ly uy) q := by
  have : Nonempty ι := nonempty_of_sampleVariance_pos hx
  obtain ⟨hlx, hly⟩ := bounds_of_dataset hD
  exact (not_and_or.mp hnot).elim
    (fun hpos ↦ let ⟨q, hqC, hMinR⟩ := exists_isMinOn_feasibleCandidates_rNext hD hx hy
      ⟨q, hqC, (isMaxOn_pNext_iff_isMinOn_rNext_of_forall_nonneg hcard
        (fun _ hp ↦ (not_le.mp hpos).le.trans (minRNext_le_rNext hp))
        (feasibleCandidates_subset_feasibleRegion hlx hly (Finset.mem_coe.mpr hqC))).mpr hMinR⟩)
    (fun hneg ↦ let ⟨q, hqC, hMaxR⟩ := exists_isMaxOn_feasibleCandidates_rNext hD hx hy
      ⟨q, hqC, (isMaxOn_pNext_iff_isMaxOn_rNext_of_forall_nonpos hcard
        (fun _ hp ↦ (rNext_le_maxRNext hp).trans (not_le.mp hneg).le)
        (feasibleCandidates_subset_feasibleRegion hlx hly (Finset.mem_coe.mpr hqC))).mpr hMaxR⟩)

/-- When `|r(D)| < 1` and `rNext` does not straddle `0`, every global maximizer of `pNext` on `F`
belongs to `cornerPoints ∪ intersectionPoints`. -/
theorem isMaxOn_pNext_mem_candidates_of_not_straddle (hcard : 2 ≤ Fintype.card ι)
    {x y : ι → ℝ} {lx ux ly uy : ℝ} (hD : ∀ i : ι, (x i, y i) ∈ feasibleRegion lx ux ly uy)
    (hx : 0 < sampleVariance x) (hy : 0 < sampleVariance y) (hr : |empiricalCorrelation x y| < 1)
    (hnot : ¬ (minRNext x y (feasibleRegion lx ux ly uy) ≤ 0 ∧
      0 ≤ maxRNext x y (feasibleRegion lx ux ly uy)))
    {q : ℝ × ℝ} (hqF : q ∈ feasibleRegion lx ux ly uy)
    (hmax : IsMaxOn (pNext x y) (feasibleRegion lx ux ly uy) q) :
    q ∈ cornerPoints lx ux ly uy ∪ intersectionPoints x y lx ux ly uy :=
  (not_and_or.mp hnot).elim
    (fun hpos ↦ isMinOn_rNext_mem_candidates_of_abs_lt_one hD hx hy hr hqF
      ((isMaxOn_pNext_iff_isMinOn_rNext_of_forall_nonneg hcard
        (fun _ hp ↦ (not_le.mp hpos).le.trans (minRNext_le_rNext hp)) hqF).mp hmax))
    (fun hneg ↦ isMaxOn_rNext_mem_candidates_of_abs_lt_one hD hx hy hr hqF
      ((isMaxOn_pNext_iff_isMaxOn_rNext_of_forall_nonpos hcard
        (fun _ hp ↦ (rNext_le_maxRNext hp).trans (not_le.mp hneg).le) hqF).mp hmax))

private lemma abs_sub_le_max_of_Icc {c lo hi v : ℝ} (hlo : lo ≤ v) (hhi : v ≤ hi) :
    |c - v| ≤ max |c - lo| |c - hi| :=
  (abs_cases (c - v)).elim
    (fun ⟨h, _⟩ ↦ h.trans_le (((by linarith : c - v ≤ c - lo).trans (le_abs_self _)).trans
      (le_max_left _ _)))
    (fun ⟨h, _⟩ ↦ h.trans_le (((by linarith : -(c - v) ≤ -(c - hi)).trans (neg_le_abs _)).trans
      (le_max_right _ _)))

/-- `pNext` always attains its global minimum on `F` at a member of `feasibleCandidates`. -/
theorem exists_isMinOn_candidates_pNext (hcard : 2 ≤ Fintype.card ι)
    {x y : ι → ℝ} {lx ux ly uy : ℝ} (hD : ∀ i : ι, (x i, y i) ∈ feasibleRegion lx ux ly uy)
    (hx : 0 < sampleVariance x) (hy : 0 < sampleVariance y) :
    ∃ q ∈ feasibleCandidates x y lx ux ly uy,
      IsMinOn (pNext x y) (feasibleRegion lx ux ly uy) q := by
  obtain ⟨qMax, hqMaxC, hMaxR⟩ := exists_isMaxOn_feasibleCandidates_rNext hD hx hy
  obtain ⟨qMin, hqMinC, hMinR⟩ := exists_isMinOn_feasibleCandidates_rNext hD hx hy
  have hbd : ∀ p ∈ feasibleRegion lx ux ly uy,
      |rNext x y p| ≤ max |rNext x y qMin| |rNext x y qMax| := fun p hp ↦ by
    simpa using abs_sub_le_max_of_Icc (c := 0) (hMinR hp) (hMaxR hp)
  exact (le_total |rNext x y qMin| |rNext x y qMax|).elim
    (fun hle ↦ ⟨qMax, hqMaxC, isMinOn_iff.mpr fun p hp ↦
      (pNext_le_iff_abs_ge hcard).mpr (max_eq_right hle ▸ hbd p hp)⟩)
    (fun hle ↦ ⟨qMin, hqMinC, isMinOn_iff.mpr fun p hp ↦
      (pNext_le_iff_abs_ge hcard).mpr (max_eq_left hle ▸ hbd p hp)⟩)

/-- When `|r(D)| < 1`, every global minimizer of `pNext` on `F` belongs to
`cornerPoints ∪ intersectionPoints`. -/
theorem isMinOn_pNext_mem_candidates_of_abs_lt_one (hcard : 2 ≤ Fintype.card ι)
    {x y : ι → ℝ} {lx ux ly uy : ℝ} (hD : ∀ i : ι, (x i, y i) ∈ feasibleRegion lx ux ly uy)
    (hx : 0 < sampleVariance x) (hy : 0 < sampleVariance y) (hr : |empiricalCorrelation x y| < 1)
    {q : ℝ × ℝ} (hqF : q ∈ feasibleRegion lx ux ly uy)
    (hmin : IsMinOn (pNext x y) (feasibleRegion lx ux ly uy) q) :
    q ∈ cornerPoints lx ux ly uy ∪ intersectionPoints x y lx ux ly uy := by
  have habs : ∀ p ∈ feasibleRegion lx ux ly uy, |rNext x y p| ≤ |rNext x y q| := fun _ hp ↦
    (pNext_le_iff_abs_ge hcard).mp (hmin hp)
  exact (le_or_gt 0 (rNext x y q)).elim
    (fun hq0 ↦ isMaxOn_rNext_mem_candidates_of_abs_lt_one hD hx hy hr hqF
      (isMaxOn_iff.mpr fun p hp ↦ (le_abs_self _).trans ((abs_of_nonneg hq0) ▸ habs p hp)))
    (fun hq0 ↦ isMinOn_rNext_mem_candidates_of_abs_lt_one hD hx hy hr hqF
      (isMinOn_iff.mpr fun p hp ↦ by
        have h := habs p hp; rw [abs_of_neg hq0] at h; linarith [neg_abs_le (rNext x y p)]))

/-- Finite candidate formula for `maxRNext` on `feasibleRegion`. -/
theorem maxRNext_eq_sup'_feasibleCandidates {x y : ι → ℝ} {lx ux ly uy : ℝ}
    (hD : ∀ i : ι, (x i, y i) ∈ feasibleRegion lx ux ly uy)
    (hx : 0 < sampleVariance x) (hy : 0 < sampleVariance y) :
    (feasibleCandidates x y lx ux ly uy).sup'
      (feasibleCandidates_nonempty x y lx ux ly uy) (rNext x y) =
      maxRNext x y (feasibleRegion lx ux ly uy) := by
  have : Nonempty ι := nonempty_of_sampleVariance_pos hx
  obtain ⟨hlx, hly⟩ := bounds_of_dataset hD
  obtain ⟨q, hqC, hMax⟩ := exists_isMaxOn_feasibleCandidates_rNext hD hx hy
  have hqF := feasibleCandidates_subset_feasibleRegion hlx hly (Finset.mem_coe.mpr hqC)
  exact le_antisymm (Finset.sup'_le_iff _ _ |>.mpr fun _ hpC ↦
    rNext_le_maxRNext (feasibleCandidates_subset_feasibleRegion hlx hly (Finset.mem_coe.mpr hpC)))
    ((isMaxOn_rNext_iff_eq_maxRNext hqF).mp hMax ▸ Finset.le_sup' (rNext x y) hqC)

/-- Finite candidate formula for `minRNext` on `feasibleRegion`. -/
theorem minRNext_eq_inf'_feasibleCandidates {x y : ι → ℝ} {lx ux ly uy : ℝ}
    (hD : ∀ i : ι, (x i, y i) ∈ feasibleRegion lx ux ly uy)
    (hx : 0 < sampleVariance x) (hy : 0 < sampleVariance y) :
    (feasibleCandidates x y lx ux ly uy).inf'
      (feasibleCandidates_nonempty x y lx ux ly uy) (rNext x y) =
      minRNext x y (feasibleRegion lx ux ly uy) := by
  have : Nonempty ι := nonempty_of_sampleVariance_pos hx
  obtain ⟨hlx, hly⟩ := bounds_of_dataset hD
  obtain ⟨q, hqC, hMin⟩ := exists_isMinOn_feasibleCandidates_rNext hD hx hy
  have hqF := feasibleCandidates_subset_feasibleRegion hlx hly (Finset.mem_coe.mpr hqC)
  exact le_antisymm ((isMinOn_rNext_iff_eq_minRNext hqF).mp hMin ▸ Finset.inf'_le (rNext x y) hqC)
    (Finset.le_inf'_iff _ _ |>.mpr fun _ hpC ↦
      minRNext_le_rNext (feasibleCandidates_subset_feasibleRegion hlx hly (Finset.mem_coe.mpr hpC)))

/-- Exact 8-point closed-form reduction for `primarySensitivityR` over `feasibleCandidates`. -/
theorem primarySensitivityR_eq_sup'_feasibleCandidates {x y : ι → ℝ} {lx ux ly uy : ℝ}
    (hD : ∀ i : ι, (x i, y i) ∈ feasibleRegion lx ux ly uy)
    (hx : 0 < sampleVariance x) (hy : 0 < sampleVariance y) :
    primarySensitivityR x y (feasibleRegion lx ux ly uy) =
      (feasibleCandidates x y lx ux ly uy).sup' (feasibleCandidates_nonempty x y lx ux ly uy)
        (fun q ↦ |empiricalCorrelation x y - rNext x y q|) := by
  have : Nonempty ι := nonempty_of_sampleVariance_pos hx
  obtain ⟨hlx, hly⟩ := bounds_of_dataset hD
  set F := feasibleRegion lx ux ly uy
  obtain ⟨qMax, hqMaxC, hMaxR⟩ := exists_isMaxOn_feasibleCandidates_rNext hD hx hy
  obtain ⟨qMin, hqMinC, hMinR⟩ := exists_isMinOn_feasibleCandidates_rNext hD hx hy
  refine le_antisymm ?_ (Finset.sup'_le_iff _ _ |>.mpr fun p hpC ↦ primarySensitivityR_def x y F ▸
    le_csSup (bddAbove_primaryR x y F)
      ⟨p, feasibleCandidates_subset_feasibleRegion hlx hly (Finset.mem_coe.mpr hpC), rfl⟩)
  rw [primarySensitivityR_def]
  exact csSup_le ⟨_, qMax,
    feasibleCandidates_subset_feasibleRegion hlx hly (Finset.mem_coe.mpr hqMaxC), rfl⟩
    fun _ ⟨p, hpF, hp⟩ ↦ hp ▸ (abs_sub_le_max_of_Icc (hMinR hpF) (hMaxR hpF)).trans
      (max_le (Finset.le_sup' (f := fun q ↦ |empiricalCorrelation x y - rNext x y q|) hqMinC)
        (Finset.le_sup' (f := fun q ↦ |empiricalCorrelation x y - rNext x y q|) hqMaxC))

/-- Exact 8-point closed-form reduction for `primarySensitivityP` over `feasibleCandidates`. -/
theorem primarySensitivityP_eq_feasibleCandidates (hcard : 3 ≤ Fintype.card ι)
    {x y : ι → ℝ} {lx ux ly uy : ℝ} (hD : ∀ i : ι, (x i, y i) ∈ feasibleRegion lx ux ly uy)
    (hx : 0 < sampleVariance x) (hy : 0 < sampleVariance y) :
    let hne := feasibleCandidates_nonempty x y lx ux ly uy
    let cands := feasibleCandidates x y lx ux ly uy
    let rawP := cands.sup' hne (fun q ↦ |datasetPValue x y - pNext x y q|)
    let minR := cands.inf' hne (rNext x y)
    let maxR := cands.sup' hne (rNext x y)
    primarySensitivityP x y (feasibleRegion lx ux ly uy) =
      if minR ≤ 0 ∧ 0 ≤ maxR then max rawP (1 - datasetPValue x y) else rawP := by
  dsimp only; have : Nonempty ι := nonempty_of_sampleVariance_pos hx
  obtain ⟨hlx, hly⟩ := bounds_of_dataset hD
  set F := feasibleRegion lx ux ly uy
  set rawP := (feasibleCandidates x y lx ux ly uy).sup'
    (feasibleCandidates_nonempty x y lx ux ly uy) (fun q ↦ |datasetPValue x y - pNext x y q|)
  have hc2 : 2 ≤ Fintype.card ι := by omega
  have hraw : rawP ≤ primarySensitivityP x y F := Finset.sup'_le_iff _ _ |>.mpr fun p hpC ↦
    primarySensitivityP_def x y F ▸ le_csSup (bddAbove_primaryP hcard x y F)
      ⟨p, feasibleCandidates_subset_feasibleRegion hlx hly (Finset.mem_coe.mpr hpC), rfl⟩
  obtain ⟨qMinP, hqMinPC, hMinP⟩ := exists_isMinOn_candidates_pNext hc2 hD hx hy
  have h1 := Finset.le_sup' (f := fun q ↦ |datasetPValue x y - pNext x y q|) hqMinPC
  split_ifs with hs <;> rw [minRNext_eq_inf'_feasibleCandidates hD hx hy,
    maxRNext_eq_sup'_feasibleCandidates hD hx hy] at hs
  · obtain ⟨q0, hq0Fr, _, hp1⟩ :=
      exists_mem_frontier_isMaxOn_pNext_eq_one_of_straddle hc2 hD hx hy hs.1 hs.2
    have heq1 : |datasetPValue x y - 1| = 1 - datasetPValue x y := by
      rw [abs_sub_comm, abs_of_nonneg (by linarith [(datasetPValue_mem_Icc hcard x y).2])]
    refine le_antisymm ?_ (max_le hraw (heq1 ▸ hp1 ▸ primarySensitivityP_def x y F ▸
      le_csSup (bddAbove_primaryP hcard x y F) ⟨q0, frontier_feasibleRegion_subset hq0Fr, rfl⟩))
    rw [primarySensitivityP_def]
    exact csSup_le ⟨_, q0, frontier_feasibleRegion_subset hq0Fr, rfl⟩ fun _ ⟨p, hpF, hp⟩ ↦
      hp ▸ (abs_sub_le_max_of_Icc (hMinP hpF) (pNext_mem_Icc hc2 x y p).2).trans
        (max_le_max h1 heq1.le)
  · obtain ⟨qM, hqMC, hMaxP⟩ := exists_isMaxOn_candidates_pNext_of_not_straddle hc2 hD hx hy hs
    have h2 := Finset.le_sup' (f := fun q ↦ |datasetPValue x y - pNext x y q|) hqMC
    rw [primarySensitivityP_def] at hraw ⊢
    exact le_antisymm (csSup_le
      ⟨_, qM, feasibleCandidates_subset_feasibleRegion hlx hly (Finset.mem_coe.mpr hqMC), rfl⟩
      fun _ ⟨p, hpF, hp⟩ ↦ hp ▸ (abs_sub_le_max_of_Icc (hMinP hpF) (hMaxP hpF)).trans
        (max_le h1 h2)) hraw

end EightPointPValueAndFormulas
end Papers.arxiv_2405_14686
