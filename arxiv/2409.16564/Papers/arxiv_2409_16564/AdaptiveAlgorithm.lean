module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Wang, Alexandre H Thiery, "Normalizing
   flow regularization for photoacoustic tomography", arXiv:2409.16564,
   https://arxiv.org/abs/2409.16564, DOI: https://doi.org/10.1088/1361-6420/ad7d30. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_16564.SelectionAndMetricDefs
import Papers.arxiv_2409_16564.WaveAndFlow

/-!
# Empirical Prior Reference and Adaptive Closed-Interval Algorithm for PAT

Formalizes the empirical prior reference identities and the adaptive closed-interval
regularization parameter update from Section 4.1 of Chao Wang and Alexandre H. Thiery's
*Normalizing flow regularization for photoacoustic tomography* (`arXiv:2409.16564`, compiled
source `glow_3rd_clean.tex`):

* Training-set log-density decomposition and nonnegativity for `priorRef`.
* Bracket ordering, endpoint monotonicity, width non-expansion, and evaluation-bracket
  preservation invariants for `closedIntervalStep` and `closedIntervalRun`.
* The interior ratio-point invariant `IsRatioPoint`, step-0 trichotomy under lower-endpoint
  initialization, exponential interval-width contraction at rate `max β (1 - β)`, and finite-step
  tolerance termination.

## Main declarations

* `Papers.arxiv_2409_16564.priorRef_pushforwardDensity_stdGaussian`,
  `Papers.arxiv_2409_16564.priorRef_nonneg`: log-density identity and nonnegativity for the
  empirical prior reference `C_{𝒟, θ⋆}`.
* `Papers.arxiv_2409_16564.closedIntervalStep_bracket`,
  `Papers.arxiv_2409_16564.closedIntervalStep_preserves_eval_bracket`,
  `Papers.arxiv_2409_16564.closedIntervalRun_preserves_eval_bracket`,
  `Papers.arxiv_2409_16564.closedIntervalRun_bracket`,
  `Papers.arxiv_2409_16564.closedIntervalRun_width_antitone`: bracket invariants and
  monotonicity.
* `Papers.arxiv_2409_16564.IsRatioPoint`,
  `Papers.arxiv_2409_16564.isRatioPoint_def`,
  `Papers.arxiv_2409_16564.isRatioPoint_iff`,
  `Papers.arxiv_2409_16564.closedIntervalRun_one_trichotomy`,
  `Papers.arxiv_2409_16564.closedIntervalStep_width_contraction`,
  `Papers.arxiv_2409_16564.closedIntervalRun_width_le_pow_of_ratio`,
  `Papers.arxiv_2409_16564.closedIntervalRun_width_succ_le_of_lam_eq_lower`,
  `Papers.arxiv_2409_16564.closedIntervalRun_width_le_pow_of_lam_eq_lower`,
  `Papers.arxiv_2409_16564.closedIntervalRun_tolerance_of_ratio`,
  `Papers.arxiv_2409_16564.closedIntervalRun_tolerance_of_lam_eq_lower`,
  `Papers.arxiv_2409_16564.closedIntervalRun_stop_tolerance`: ratio invariants, contraction,
  and finite-step tolerance termination.

## Source correspondence

* `sec:4`, `sec:4.1`, `eq:prior-ref`, `alg:1`: empirical prior reference and adaptive
  closed-interval regularization parameter update.

## Formalization notes

Statements for the `alg:1` contraction remark reflect the step-0 bracket-width behavior
documented in `Papers/arxiv_2409_16564/README.md` (`## Formalization Notes`): for lower-endpoint
initialization `st₀.lam = st₀.lower`, geometric contraction at rate `max β (1 - β)` holds for all
`n ≥ 1` (`closedIntervalRun_width_succ_le_of_lam_eq_lower`,
`closedIntervalRun_width_le_pow_of_lam_eq_lower`), and for all `n ≥ 0` under interior ratio
initialization (`closedIntervalRun_width_le_pow_of_ratio`).
-/

public section

namespace Papers.arxiv_2409_16564

open Filter Set TauCeti
open scoped Real Topology

/-! ### 1. Empirical Prior Reference -/

section PriorReference

/-- Empirical reference value identity on a nonempty training dataset: `priorRef` of the flow
pushforward density splits into the Gaussian log-normalization constant plus the average negative
log-likelihood `N.gaussianNegLogLik dataset / |dataset|`. -/
theorem priorRef_pushforwardDensity_stdGaussian {Dx : ℕ} (N : NormalizingFlow Dx)
    {dataset : Finset (EuclideanSpace ℝ (Fin Dx))} (hD : dataset.Nonempty) :
    priorRef (N.pushforwardDensity (stdGaussianDensity Dx)) dataset =
      ((Dx : ℝ) / 2) * Real.log (2 * Real.pi) +
        (dataset.card : ℝ)⁻¹ * N.gaussianNegLogLik dataset := by
  rw [priorRef_def, NormalizingFlow.gaussianNegLogLik_def]
  simp_rw [N.neg_log_pushforwardDensity_stdGaussian, Finset.sum_add_distrib, Finset.sum_const,
    nsmul_eq_mul]
  have hcard : (dataset.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.card_pos.ne'
  rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hcard, one_mul, add_comm]

/-- If every density value on `dataset` lies in `(0, 1]`, then `priorRef` is nonnegative. -/
theorem priorRef_nonneg {Dx : ℕ} (piTheta : EuclideanSpace ℝ (Fin Dx) → ℝ)
    (dataset : Finset (EuclideanSpace ℝ (Fin Dx)))
    (hpos : ∀ x ∈ dataset, 0 < piTheta x) (hle : ∀ x ∈ dataset, piTheta x ≤ 1) :
    0 ≤ priorRef piTheta dataset := by
  rw [priorRef_def]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun x hx ↦ ?_)
  exact neg_nonneg.mpr (Real.log_nonpos (hpos x hx).le (hle x hx))

end PriorReference

/-! ### 2. Adaptive Closed-Interval Algorithm -/

section ClosedIntervalAlgorithm

/-- If the evaluated regularization matches `C`, `closedIntervalStep` fixes the state. -/
theorem closedIntervalStep_of_eq (st : ClosedIntervalState) {rVal C : ℝ} (beta : ℝ)
    (h : rVal = C) :
    closedIntervalStep st rVal C beta = st := by
  rw [closedIntervalStep_def]
  split_ifs <;> first | exact rfl | linarith

/-- `closedIntervalStep` preserves `lower ≤ lam`. -/
theorem closedIntervalStep_lower_le_lam {st : ClosedIntervalState} (rVal C : ℝ) {beta : ℝ}
    (hl : st.lower ≤ st.lam) (hu : st.lam ≤ st.upper) (hb0 : 0 ≤ beta) (hb1 : beta ≤ 1) :
    (closedIntervalStep st rVal C beta).lower ≤ (closedIntervalStep st rVal C beta).lam := by
  rw [closedIntervalStep_def]
  split_ifs with hlt hgt
  · dsimp only
    rw [abs_of_nonneg (sub_nonneg.mpr hl)]
    nlinarith
  · dsimp only
    rw [abs_of_nonneg (sub_nonneg.mpr hu)]
    nlinarith
  · exact hl

/-- `closedIntervalStep` preserves `lam ≤ upper`. -/
theorem closedIntervalStep_lam_le_upper {st : ClosedIntervalState} (rVal C : ℝ) {beta : ℝ}
    (hl : st.lower ≤ st.lam) (hu : st.lam ≤ st.upper) (hb0 : 0 ≤ beta) (hb1 : beta ≤ 1) :
    (closedIntervalStep st rVal C beta).lam ≤ (closedIntervalStep st rVal C beta).upper := by
  rw [closedIntervalStep_def]
  split_ifs with hlt hgt
  · dsimp only
    rw [abs_of_nonneg (sub_nonneg.mpr hl)]
    nlinarith
  · dsimp only
    rw [abs_of_nonneg (sub_nonneg.mpr hu)]
    nlinarith
  · exact hu

/-- `closedIntervalStep` never decreases the lower bracket. -/
theorem closedIntervalStep_lower_mono {st : ClosedIntervalState} (rVal C beta : ℝ)
    (hl : st.lower ≤ st.lam) :
    st.lower ≤ (closedIntervalStep st rVal C beta).lower := by
  rw [closedIntervalStep_def]
  split_ifs <;> linarith

/-- `closedIntervalStep` never increases the upper bracket. -/
theorem closedIntervalStep_upper_anti {st : ClosedIntervalState} (rVal C beta : ℝ)
    (hu : st.lam ≤ st.upper) :
    (closedIntervalStep st rVal C beta).upper ≤ st.upper := by
  rw [closedIntervalStep_def]
  split_ifs <;> linarith

/-- The updated interval width after `closedIntervalStep` is nonnegative. -/
theorem closedIntervalStep_width_nonneg {st : ClosedIntervalState} (rVal C beta : ℝ)
    (hl : st.lower ≤ st.lam) (hu : st.lam ≤ st.upper) :
    0 ≤ (closedIntervalStep st rVal C beta).upper -
      (closedIntervalStep st rVal C beta).lower := by
  rw [closedIntervalStep_def]
  split_ifs <;> linarith

/-- `closedIntervalStep` does not expand the bracket interval width. -/
theorem closedIntervalStep_width_le {st : ClosedIntervalState} (rVal C beta : ℝ)
    (hl : st.lower ≤ st.lam) (hu : st.lam ≤ st.upper) :
    (closedIntervalStep st rVal C beta).upper - (closedIntervalStep st rVal C beta).lower ≤
      st.upper - st.lower := by
  rw [closedIntervalStep_def]
  split_ifs <;> linarith

/-- Combined bracket invariant for a single `closedIntervalStep`: ordering `lower ≤ lam ≤ upper`,
endpoint monotonicity, and interval non-expansion. -/
theorem closedIntervalStep_bracket {st : ClosedIntervalState} (rVal C : ℝ) {beta : ℝ}
    (hl : st.lower ≤ st.lam) (hu : st.lam ≤ st.upper) (hb0 : 0 ≤ beta) (hb1 : beta ≤ 1) :
    let st' := closedIntervalStep st rVal C beta
    st'.lower ≤ st'.lam ∧ st'.lam ≤ st'.upper ∧
      st.lower ≤ st'.lower ∧ st'.upper ≤ st.upper ∧
      0 ≤ st'.upper - st'.lower ∧ st'.upper - st'.lower ≤ st.upper - st.lower :=
  ⟨closedIntervalStep_lower_le_lam rVal C hl hu hb0 hb1,
   closedIntervalStep_lam_le_upper rVal C hl hu hb0 hb1,
   closedIntervalStep_lower_mono rVal C beta hl,
   closedIntervalStep_upper_anti rVal C beta hu,
   closedIntervalStep_width_nonneg rVal C beta hl hu,
   closedIntervalStep_width_le rVal C beta hl hu⟩

/-- Bracket-value preservation: if `xReg st.lower ≥ C ≥ xReg st.upper` and the step uses
`rVal = xReg st.lam`, then `closedIntervalStep` preserves `xReg st'.lower ≥ C ≥ xReg st'.upper`.
-/
theorem closedIntervalStep_preserves_eval_bracket (xReg : ℝ → ℝ) (st : ClosedIntervalState)
    (C beta : ℝ) (hl : C ≤ xReg st.lower) (hu : xReg st.upper ≤ C) :
    C ≤ xReg (closedIntervalStep st (xReg st.lam) C beta).lower ∧
      xReg (closedIntervalStep st (xReg st.lam) C beta).upper ≤ C := by
  rw [closedIntervalStep_def]
  split_ifs with hlt hgt
  · exact ⟨hl, hlt.le⟩
  · exact ⟨hgt.le, hu⟩
  · exact ⟨hl, hu⟩

/-- Iterated bracket-value preservation: if `rSeq k = xReg (run k).lam` for all `k < n`, then
every iterate preserves `C ≤ xReg (run n).lower` and `xReg (run n).upper ≤ C`. -/
theorem closedIntervalRun_preserves_eval_bracket (xReg : ℝ → ℝ) (st₀ : ClosedIntervalState)
    (rSeq : ℕ → ℝ) (C beta : ℝ) (hl : C ≤ xReg st₀.lower) (hu : xReg st₀.upper ≤ C)
    (n : ℕ) (hseq : ∀ k < n, rSeq k = xReg (closedIntervalRun st₀ rSeq C beta k).lam) :
    C ≤ xReg (closedIntervalRun st₀ rSeq C beta n).lower ∧
      xReg (closedIntervalRun st₀ rSeq C beta n).upper ≤ C := by
  induction n with
  | zero =>
    rw [closedIntervalRun_zero]
    exact ⟨hl, hu⟩
  | succ k ih =>
    have hk := ih fun j hj ↦ hseq j (Nat.lt_succ_of_lt hj)
    rw [closedIntervalRun_succ, hseq k (Nat.lt_succ_self k)]
    exact closedIntervalStep_preserves_eval_bracket xReg _ C beta hk.1 hk.2

/-- Every iterate of `closedIntervalRun` preserves `lower ≤ lam ≤ upper`. -/
theorem closedIntervalRun_bracket {st₀ : ClosedIntervalState} (rSeq : ℕ → ℝ) (C : ℝ) {beta : ℝ}
    (hl : st₀.lower ≤ st₀.lam) (hu : st₀.lam ≤ st₀.upper) (hb0 : 0 ≤ beta) (hb1 : beta ≤ 1)
    (n : ℕ) :
    (closedIntervalRun st₀ rSeq C beta n).lower ≤ (closedIntervalRun st₀ rSeq C beta n).lam ∧
      (closedIntervalRun st₀ rSeq C beta n).lam ≤
        (closedIntervalRun st₀ rSeq C beta n).upper := by
  induction n with
  | zero =>
    rw [closedIntervalRun_zero]
    exact ⟨hl, hu⟩
  | succ k ih =>
    rw [closedIntervalRun_succ]
    exact ⟨closedIntervalStep_lower_le_lam _ _ ih.1 ih.2 hb0 hb1,
      closedIntervalStep_lam_le_upper _ _ ih.1 ih.2 hb0 hb1⟩

/-- Every iterate of `closedIntervalRun` has `lower ≤ upper`. -/
theorem closedIntervalRun_lower_le_upper {st₀ : ClosedIntervalState} (rSeq : ℕ → ℝ) (C : ℝ)
    {beta : ℝ} (hl : st₀.lower ≤ st₀.lam) (hu : st₀.lam ≤ st₀.upper)
    (hb0 : 0 ≤ beta) (hb1 : beta ≤ 1) (n : ℕ) :
    (closedIntervalRun st₀ rSeq C beta n).lower ≤ (closedIntervalRun st₀ rSeq C beta n).upper :=
  let h := closedIntervalRun_bracket rSeq C hl hu hb0 hb1 n
  h.1.trans h.2

/-- Every iterate of `closedIntervalRun` has nonnegative interval width. -/
theorem closedIntervalRun_width_nonneg {st₀ : ClosedIntervalState} (rSeq : ℕ → ℝ) (C : ℝ)
    {beta : ℝ} (hl : st₀.lower ≤ st₀.lam) (hu : st₀.lam ≤ st₀.upper)
    (hb0 : 0 ≤ beta) (hb1 : beta ≤ 1) (n : ℕ) :
    0 ≤ (closedIntervalRun st₀ rSeq C beta n).upper -
      (closedIntervalRun st₀ rSeq C beta n).lower :=
  sub_nonneg.mpr (closedIntervalRun_lower_le_upper rSeq C hl hu hb0 hb1 n)

/-- The lower brackets of `closedIntervalRun` are monotone nondecreasing. -/
theorem closedIntervalRun_lower_mono {st₀ : ClosedIntervalState} (rSeq : ℕ → ℝ) (C : ℝ)
    {beta : ℝ} (hl : st₀.lower ≤ st₀.lam) (hu : st₀.lam ≤ st₀.upper)
    (hb0 : 0 ≤ beta) (hb1 : beta ≤ 1) {m n : ℕ} (hmn : m ≤ n) :
    (closedIntervalRun st₀ rSeq C beta m).lower ≤
      (closedIntervalRun st₀ rSeq C beta n).lower := by
  induction hmn with
  | refl => exact le_rfl
  | @step k _ ih =>
    rw [closedIntervalRun_succ]
    have hbr := closedIntervalRun_bracket rSeq C hl hu hb0 hb1 k
    exact ih.trans (closedIntervalStep_lower_mono _ _ _ hbr.1)

/-- The upper brackets of `closedIntervalRun` are antitone (monotone nonincreasing). -/
theorem closedIntervalRun_upper_anti {st₀ : ClosedIntervalState} (rSeq : ℕ → ℝ) (C : ℝ)
    {beta : ℝ} (hl : st₀.lower ≤ st₀.lam) (hu : st₀.lam ≤ st₀.upper)
    (hb0 : 0 ≤ beta) (hb1 : beta ≤ 1) {m n : ℕ} (hmn : m ≤ n) :
    (closedIntervalRun st₀ rSeq C beta n).upper ≤
      (closedIntervalRun st₀ rSeq C beta m).upper := by
  induction hmn with
  | refl => exact le_rfl
  | @step k _ ih =>
    rw [closedIntervalRun_succ]
    have hbr := closedIntervalRun_bracket rSeq C hl hu hb0 hb1 k
    exact (closedIntervalStep_upper_anti _ _ _ hbr.2).trans ih

/-- The bracket widths of `closedIntervalRun` are monotone nonincreasing. -/
theorem closedIntervalRun_width_antitone {st₀ : ClosedIntervalState} (rSeq : ℕ → ℝ) (C : ℝ)
    {beta : ℝ} (hl : st₀.lower ≤ st₀.lam) (hu : st₀.lam ≤ st₀.upper)
    (hb0 : 0 ≤ beta) (hb1 : beta ≤ 1) {m n : ℕ} (hmn : m ≤ n) :
    (closedIntervalRun st₀ rSeq C beta n).upper - (closedIntervalRun st₀ rSeq C beta n).lower ≤
      (closedIntervalRun st₀ rSeq C beta m).upper -
        (closedIntervalRun st₀ rSeq C beta m).lower :=
  sub_le_sub (closedIntervalRun_upper_anti rSeq C hl hu hb0 hb1 hmn)
    (closedIntervalRun_lower_mono rSeq C hl hu hb0 hb1 hmn)

/-- Ratio-point invariant: `st.lam` sits at fraction `c` along `[st.lower, st.upper]`, i.e.,
`st.lam = st.lower + c * (st.upper - st.lower)`. -/
def IsRatioPoint (st : ClosedIntervalState) (c : ℝ) : Prop :=
  st.lam = st.lower + c * (st.upper - st.lower)

theorem isRatioPoint_def (st : ClosedIntervalState) (c : ℝ) :
    IsRatioPoint st c = (st.lam = st.lower + c * (st.upper - st.lower)) := by rfl

@[simp, grind =]
theorem isRatioPoint_iff (st : ClosedIntervalState) (c : ℝ) :
    IsRatioPoint st c ↔ st.lam = st.lower + c * (st.upper - st.lower) := by exact Iff.rfl

/-- An `IsRatioPoint` with `0 ≤ c ≤ 1` and `st.lower ≤ st.upper` satisfies `st.lower ≤ st.lam`.
-/
theorem isRatioPoint_lower_le_lam {st : ClosedIntervalState} {c : ℝ}
    (hr : IsRatioPoint st c) (hle : st.lower ≤ st.upper) (hc0 : 0 ≤ c) :
    st.lower ≤ st.lam := by
  rw [isRatioPoint_iff] at hr
  rw [hr]
  nlinarith

/-- An `IsRatioPoint` with `0 ≤ c ≤ 1` and `st.lower ≤ st.upper` satisfies `st.lam ≤ st.upper`.
-/
theorem isRatioPoint_lam_le_upper {st : ClosedIntervalState} {c : ℝ}
    (hr : IsRatioPoint st c) (hle : st.lower ≤ st.upper) (hc1 : c ≤ 1) :
    st.lam ≤ st.upper := by
  rw [isRatioPoint_iff] at hr
  rw [hr]
  nlinarith

/-- After step 0 from `st₀.lam = st₀.lower`, if `rSeq 0 = C` then state 1 equals `st₀`. -/
theorem closedIntervalRun_one_of_eq {st₀ : ClosedIntervalState} (rSeq : ℕ → ℝ) {C : ℝ}
    (beta : ℝ) (h : rSeq 0 = C) :
    closedIntervalRun st₀ rSeq C beta 1 = st₀ := by
  rw [closedIntervalRun_succ, closedIntervalRun_zero, closedIntervalStep_of_eq st₀ beta h]

/-- After step 0 from `st₀.lam = st₀.lower`, if `rSeq 0 < C`, the bracket collapses to width `0`
and trivially satisfies `IsRatioPoint _ beta`. -/
theorem closedIntervalRun_one_of_lt {st₀ : ClosedIntervalState} (rSeq : ℕ → ℝ) {C : ℝ}
    (beta : ℝ) (hlt : rSeq 0 < C) (hlam : st₀.lam = st₀.lower) :
    (closedIntervalRun st₀ rSeq C beta 1).upper -
        (closedIntervalRun st₀ rSeq C beta 1).lower = 0 ∧
      IsRatioPoint (closedIntervalRun st₀ rSeq C beta 1) beta := by
  rw [closedIntervalRun_succ, closedIntervalRun_zero, closedIntervalStep_def]
  split_ifs
  · refine ⟨by linarith, ?_⟩
    rw [isRatioPoint_iff, hlam]
    simp

/-- After step 0 from `st₀.lam = st₀.lower` and `st₀.lower ≤ st₀.upper`, if `C < rSeq 0`, the
width is preserved and `run 1` becomes a `beta`-ratio point. -/
theorem closedIntervalRun_one_of_gt {st₀ : ClosedIntervalState} (rSeq : ℕ → ℝ) {C : ℝ}
    (beta : ℝ) (hgt : C < rSeq 0) (hle : st₀.lower ≤ st₀.upper) (hlam : st₀.lam = st₀.lower) :
    (closedIntervalRun st₀ rSeq C beta 1).upper -
        (closedIntervalRun st₀ rSeq C beta 1).lower = st₀.upper - st₀.lower ∧
      IsRatioPoint (closedIntervalRun st₀ rSeq C beta 1) beta := by
  rw [closedIntervalRun_succ, closedIntervalRun_zero, closedIntervalStep_def]
  split_ifs with hlt
  · exfalso; linarith
  · have habs : |st₀.upper - st₀.lam| = st₀.upper - st₀.lower := by
      rw [hlam, abs_of_nonneg (sub_nonneg.mpr hle)]
    refine ⟨by rw [hlam], ?_⟩
    rw [isRatioPoint_iff]
    dsimp only
    rw [habs, hlam]

/-- Complete step-0 trichotomy under lower-endpoint initialization (`st₀.lower ≤ st₀.upper` and
`st₀.lam = st₀.lower`). -/
theorem closedIntervalRun_one_trichotomy {st₀ : ClosedIntervalState} (rSeq : ℕ → ℝ) (C beta : ℝ)
    (hle : st₀.lower ≤ st₀.upper) (hlam : st₀.lam = st₀.lower) :
    (rSeq 0 = C ∧ closedIntervalRun st₀ rSeq C beta 1 = st₀) ∨
      (rSeq 0 < C ∧
        (closedIntervalRun st₀ rSeq C beta 1).upper -
          (closedIntervalRun st₀ rSeq C beta 1).lower = 0 ∧
        IsRatioPoint (closedIntervalRun st₀ rSeq C beta 1) beta) ∨
      (C < rSeq 0 ∧
        (closedIntervalRun st₀ rSeq C beta 1).upper -
          (closedIntervalRun st₀ rSeq C beta 1).lower = st₀.upper - st₀.lower ∧
        IsRatioPoint (closedIntervalRun st₀ rSeq C beta 1) beta) := by
  rcases lt_trichotomy (rSeq 0) C with hlt | heq | hgt
  · exact Or.inr (Or.inl ⟨hlt, closedIntervalRun_one_of_lt rSeq beta hlt hlam⟩)
  · exact Or.inl ⟨heq, closedIntervalRun_one_of_eq rSeq beta heq⟩
  · exact Or.inr (Or.inr ⟨hgt, closedIntervalRun_one_of_gt rSeq beta hgt hle hlam⟩)

/-- `closedIntervalStep` preserves the `beta` / `1 - beta` ratio-point invariant. -/
theorem closedIntervalStep_isRatioPoint {st : ClosedIntervalState} {c beta : ℝ}
    (rVal C : ℝ) (hr : IsRatioPoint st c) (hc : c = beta ∨ c = 1 - beta)
    (hle : st.lower ≤ st.upper) (hb0 : 0 ≤ beta) (hb1 : beta ≤ 1) :
    IsRatioPoint (closedIntervalStep st rVal C beta) beta ∨
      IsRatioPoint (closedIntervalStep st rVal C beta) (1 - beta) := by
  have hc0 : 0 ≤ c := by rcases hc with rfl | rfl <;> linarith
  have hc1 : c ≤ 1 := by rcases hc with rfl | rfl <;> linarith
  have hll : st.lower ≤ st.lam := isRatioPoint_lower_le_lam hr hle hc0
  have hlu : st.lam ≤ st.upper := isRatioPoint_lam_le_upper hr hle hc1
  rw [closedIntervalStep_def]
  split_ifs with hlt hgt
  · refine Or.inr ?_
    rw [isRatioPoint_iff]
    dsimp only
    rw [abs_of_nonneg (sub_nonneg.mpr hll)]
    ring
  · refine Or.inl ?_
    rw [isRatioPoint_iff]
    dsimp only
    rw [abs_of_nonneg (sub_nonneg.mpr hlu)]
  · rcases hc with rfl | rfl
    · exact Or.inl hr
    · exact Or.inr hr

/-- Contraction case split at a ratio point (`c = beta` or `c = 1 - beta`) when `rVal ≠ C`:
the updated interval width is bounded by either `beta` or `1 - beta` times the current width. -/
theorem closedIntervalStep_width_contraction_cases {st : ClosedIntervalState} {c beta : ℝ}
    (rVal C : ℝ) (hr : IsRatioPoint st c) (hc : c = beta ∨ c = 1 - beta)
    (hne : rVal ≠ C) :
    (closedIntervalStep st rVal C beta).upper - (closedIntervalStep st rVal C beta).lower ≤
        beta * (st.upper - st.lower) ∨
      (closedIntervalStep st rVal C beta).upper - (closedIntervalStep st rVal C beta).lower ≤
        (1 - beta) * (st.upper - st.lower) := by
  rw [isRatioPoint_iff] at hr
  rw [closedIntervalStep_def]
  split_ifs with h1 h2
  · dsimp only
    rw [hr]
    rcases hc with rfl | rfl
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · dsimp only
    rw [hr]
    rcases hc with rfl | rfl
    · exact Or.inr (le_of_eq (by ring))
    · exact Or.inl (le_of_eq (by ring))
  · exact absurd (le_antisymm (not_lt.mp h2) (not_lt.mp h1)) hne

/-- Contraction bound at a ratio point (`c = beta` or `c = 1 - beta`) when `rVal ≠ C`:
the updated interval width contracts by at least `max beta (1 - beta)`. -/
theorem closedIntervalStep_width_contraction {st : ClosedIntervalState} {c beta : ℝ}
    (rVal C : ℝ) (hr : IsRatioPoint st c) (hc : c = beta ∨ c = 1 - beta)
    (hle : st.lower ≤ st.upper) (hne : rVal ≠ C) :
    (closedIntervalStep st rVal C beta).upper - (closedIntervalStep st rVal C beta).lower ≤
      max beta (1 - beta) * (st.upper - st.lower) := by
  have hw0 : 0 ≤ st.upper - st.lower := sub_nonneg.mpr hle
  rcases closedIntervalStep_width_contraction_cases rVal C hr hc hne with h1 | h2
  · exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hw0)
  · exact h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hw0)

/-- Under an interior ratio initialization `IsRatioPoint st₀ c` (`c = beta` or `c = 1 - beta`),
every iterate of `closedIntervalRun` maintains the `beta` / `1 - beta` ratio-point invariant. -/
theorem closedIntervalRun_isRatioPoint_of_ratio {st₀ : ClosedIntervalState} (rSeq : ℕ → ℝ)
    (C : ℝ) {c beta : ℝ} (hr : IsRatioPoint st₀ c) (hc : c = beta ∨ c = 1 - beta)
    (hle : st₀.lower ≤ st₀.upper) (hb0 : 0 ≤ beta) (hb1 : beta ≤ 1) (n : ℕ) :
    IsRatioPoint (closedIntervalRun st₀ rSeq C beta n) beta ∨
      IsRatioPoint (closedIntervalRun st₀ rSeq C beta n) (1 - beta) := by
  have hc0 : 0 ≤ c := by rcases hc with rfl | rfl <;> linarith
  have hc1 : c ≤ 1 := by rcases hc with rfl | rfl <;> linarith
  have hl := isRatioPoint_lower_le_lam hr hle hc0
  have hu := isRatioPoint_lam_le_upper hr hle hc1
  induction n with
  | zero =>
    rw [closedIntervalRun_zero]
    rcases hc with rfl | rfl
    · exact Or.inl hr
    · exact Or.inr hr
  | succ k ih =>
    rw [closedIntervalRun_succ]
    have hle_k := closedIntervalRun_lower_le_upper rSeq C hl hu hb0 hb1 k
    rcases ih with hkb | hkc
    · exact closedIntervalStep_isRatioPoint (rSeq k) C hkb (Or.inl rfl) hle_k hb0 hb1
    · exact closedIntervalStep_isRatioPoint (rSeq k) C hkc (Or.inr rfl) hle_k hb0 hb1

/-- Under an interior ratio initialization `IsRatioPoint st₀ c` (`c = beta` or `c = 1 - beta`),
if `rSeq k ≠ C` for all `k < n`, then the bracket width at step `n` is bounded by
`(max beta (1 - beta)) ^ n * (st₀.upper - st₀.lower)`. -/
theorem closedIntervalRun_width_le_pow_of_ratio {st₀ : ClosedIntervalState} (rSeq : ℕ → ℝ)
    (C : ℝ) {c beta : ℝ} (hr : IsRatioPoint st₀ c) (hc : c = beta ∨ c = 1 - beta)
    (hle : st₀.lower ≤ st₀.upper) (hb0 : 0 ≤ beta) (hb1 : beta ≤ 1) (n : ℕ)
    (hneq : ∀ k < n, rSeq k ≠ C) :
    (closedIntervalRun st₀ rSeq C beta n).upper - (closedIntervalRun st₀ rSeq C beta n).lower ≤
      (max beta (1 - beta)) ^ n * (st₀.upper - st₀.lower) := by
  have hc0 : 0 ≤ c := by rcases hc with rfl | rfl <;> linarith
  have hc1 : c ≤ 1 := by rcases hc with rfl | rfl <;> linarith
  have hl := isRatioPoint_lower_le_lam hr hle hc0
  have hu := isRatioPoint_lam_le_upper hr hle hc1
  have hrho : 0 ≤ max beta (1 - beta) := le_max_of_le_left hb0
  induction n with
  | zero =>
    rw [closedIntervalRun_zero, pow_zero, one_mul]
  | succ k ih =>
    have hk := ih fun j hj ↦ hneq j (Nat.lt_succ_of_lt hj)
    have hrat := closedIntervalRun_isRatioPoint_of_ratio rSeq C hr hc hle hb0 hb1 k
    have hlek := closedIntervalRun_lower_le_upper rSeq C hl hu hb0 hb1 k
    have hstep : (closedIntervalRun st₀ rSeq C beta (k + 1)).upper -
        (closedIntervalRun st₀ rSeq C beta (k + 1)).lower ≤
        max beta (1 - beta) * ((closedIntervalRun st₀ rSeq C beta k).upper -
          (closedIntervalRun st₀ rSeq C beta k).lower) := by
      rw [closedIntervalRun_succ]
      rcases hrat with hkb | hkc
      · exact closedIntervalStep_width_contraction (rSeq k) C hkb (Or.inl rfl) hlek
          (hneq k (Nat.lt_succ_self k))
      · exact closedIntervalStep_width_contraction (rSeq k) C hkc (Or.inr rfl) hlek
          (hneq k (Nat.lt_succ_self k))
    calc
      (closedIntervalRun st₀ rSeq C beta (k + 1)).upper -
          (closedIntervalRun st₀ rSeq C beta (k + 1)).lower
        ≤ max beta (1 - beta) * ((closedIntervalRun st₀ rSeq C beta k).upper -
            (closedIntervalRun st₀ rSeq C beta k).lower) := hstep
      _ ≤ max beta (1 - beta) * ((max beta (1 - beta)) ^ k * (st₀.upper - st₀.lower)) :=
          mul_le_mul_of_nonneg_left hk hrho
      _ = (max beta (1 - beta)) ^ (k + 1) * (st₀.upper - st₀.lower) := by
          rw [pow_succ', mul_assoc]

private lemma closedIntervalRun_add_one (st₀ : ClosedIntervalState) (rSeq : ℕ → ℝ)
    (C beta : ℝ) (m : ℕ) :
    closedIntervalRun st₀ rSeq C beta (m + 1) =
      closedIntervalRun (closedIntervalRun st₀ rSeq C beta 1)
        (fun k ↦ rSeq (k + 1)) C beta m := by
  induction m with
  | zero => rw [closedIntervalRun_zero]
  | succ j ih =>
    rw [closedIntervalRun_succ, ih, ← closedIntervalRun_succ]

/-- Under lower-endpoint initialization (`st₀.lam = st₀.lower`, `st₀.lower ≤ st₀.upper`), once
step 0 has `rSeq 0 ≠ C`, every iterate `n ≥ 1` is a `beta` or `1 - beta` ratio point. -/
theorem closedIntervalRun_isRatioPoint_of_lam_eq_lower {st₀ : ClosedIntervalState}
    (rSeq : ℕ → ℝ) (C beta : ℝ) (hle : st₀.lower ≤ st₀.upper) (hlam : st₀.lam = st₀.lower)
    (hb0 : 0 ≤ beta) (hb1 : beta ≤ 1) (h0 : rSeq 0 ≠ C) {n : ℕ} (hn : 1 ≤ n) :
    IsRatioPoint (closedIntervalRun st₀ rSeq C beta n) beta ∨
      IsRatioPoint (closedIntervalRun st₀ rSeq C beta n) (1 - beta) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h1 : IsRatioPoint (closedIntervalRun st₀ rSeq C beta 1) beta := by
    rcases h0.lt_or_gt with hlt | hgt
    · exact (closedIntervalRun_one_of_lt rSeq beta hlt hlam).2
    · exact (closedIntervalRun_one_of_gt rSeq beta hgt hle hlam).2
  have hle1 : (closedIntervalRun st₀ rSeq C beta 1).lower ≤
      (closedIntervalRun st₀ rSeq C beta 1).upper :=
    closedIntervalRun_lower_le_upper rSeq C (le_of_eq hlam.symm) (hlam ▸ hle) hb0 hb1 1
  rw [closedIntervalRun_add_one]
  exact closedIntervalRun_isRatioPoint_of_ratio (fun k ↦ rSeq (k + 1)) C h1 (Or.inl rfl)
    hle1 hb0 hb1 m

/-- One-step contraction for `closedIntervalRun` at any `n ≥ 1` under lower-endpoint
initialization (`st₀.lam = st₀.lower`) when `rSeq 0 ≠ C` and `rSeq n ≠ C`. -/
theorem closedIntervalRun_width_succ_le_of_lam_eq_lower {st₀ : ClosedIntervalState}
    (rSeq : ℕ → ℝ) (C beta : ℝ) (hle : st₀.lower ≤ st₀.upper) (hlam : st₀.lam = st₀.lower)
    (hb0 : 0 ≤ beta) (hb1 : beta ≤ 1) (h0 : rSeq 0 ≠ C) {n : ℕ} (hn : 1 ≤ n)
    (hn_neq : rSeq n ≠ C) :
    (closedIntervalRun st₀ rSeq C beta (n + 1)).upper -
        (closedIntervalRun st₀ rSeq C beta (n + 1)).lower ≤
      max beta (1 - beta) * ((closedIntervalRun st₀ rSeq C beta n).upper -
        (closedIntervalRun st₀ rSeq C beta n).lower) := by
  have hrat := closedIntervalRun_isRatioPoint_of_lam_eq_lower rSeq C beta hle hlam hb0 hb1 h0 hn
  have hlen := closedIntervalRun_lower_le_upper rSeq C (le_of_eq hlam.symm) (hlam ▸ hle) hb0 hb1 n
  rw [closedIntervalRun_succ]
  rcases hrat with hnb | hnc
  · exact closedIntervalStep_width_contraction (rSeq n) C hnb (Or.inl rfl) hlen hn_neq
  · exact closedIntervalStep_width_contraction (rSeq n) C hnc (Or.inr rfl) hlen hn_neq

/-- Iterated exponential width bound `(max beta (1 - beta)) ^ (n - 1) * (st₀.upper - st₀.lower)`
for all `n ≥ 1` under lower-endpoint initialization (`st₀.lam = st₀.lower`) when `rSeq k ≠ C` for
all `k < n`. -/
theorem closedIntervalRun_width_le_pow_of_lam_eq_lower {st₀ : ClosedIntervalState}
    (rSeq : ℕ → ℝ) (C beta : ℝ) (hle : st₀.lower ≤ st₀.upper) (hlam : st₀.lam = st₀.lower)
    (hb0 : 0 ≤ beta) (hb1 : beta ≤ 1) {n : ℕ} (hn : 1 ≤ n) (hneq : ∀ k < n, rSeq k ≠ C) :
    (closedIntervalRun st₀ rSeq C beta n).upper - (closedIntervalRun st₀ rSeq C beta n).lower ≤
      (max beta (1 - beta)) ^ (n - 1) * (st₀.upper - st₀.lower) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h0 : rSeq 0 ≠ C := hneq 0 (by omega)
  have hw1 : (closedIntervalRun st₀ rSeq C beta 1).upper -
      (closedIntervalRun st₀ rSeq C beta 1).lower ≤ st₀.upper - st₀.lower := by
    rcases h0.lt_or_gt with hlt | hgt
    · rw [(closedIntervalRun_one_of_lt rSeq beta hlt hlam).1]
      exact sub_nonneg.mpr hle
    · exact le_of_eq (closedIntervalRun_one_of_gt rSeq beta hgt hle hlam).1
  have h1 : IsRatioPoint (closedIntervalRun st₀ rSeq C beta 1) beta := by
    rcases h0.lt_or_gt with hlt | hgt
    · exact (closedIntervalRun_one_of_lt rSeq beta hlt hlam).2
    · exact (closedIntervalRun_one_of_gt rSeq beta hgt hle hlam).2
  have hle1 : (closedIntervalRun st₀ rSeq C beta 1).lower ≤
      (closedIntervalRun st₀ rSeq C beta 1).upper :=
    closedIntervalRun_lower_le_upper rSeq C (le_of_eq hlam.symm) (hlam ▸ hle) hb0 hb1 1
  rw [closedIntervalRun_add_one, Nat.add_sub_cancel]
  have hpow := closedIntervalRun_width_le_pow_of_ratio (fun k ↦ rSeq (k + 1)) C h1 (Or.inl rfl)
    hle1 hb0 hb1 m fun k hk ↦ hneq (k + 1) (by omega)
  have hpow_nonneg : 0 ≤ (max beta (1 - beta)) ^ m := pow_nonneg (le_max_of_le_left hb0) m
  exact hpow.trans (mul_le_mul_of_nonneg_left hw1 hpow_nonneg)

/-- Finite-step tolerance termination under interior ratio initialization `IsRatioPoint st₀ c`
(`c = beta` or `c = 1 - beta`) when `rSeq k ≠ C` for all `k`. -/
theorem closedIntervalRun_tolerance_of_ratio {st₀ : ClosedIntervalState} (rSeq : ℕ → ℝ) (C : ℝ)
    {c beta : ℝ} (hr : IsRatioPoint st₀ c) (hc : c = beta ∨ c = 1 - beta)
    (hle : st₀.lower ≤ st₀.upper) (hb0 : 0 < beta) (hb1 : beta < 1)
    (hneq : ∀ k, rSeq k ≠ C) {ε₂ : ℝ} (hε : 0 < ε₂) :
    ∃ N : ℕ, ∀ n ≥ N,
      |(closedIntervalRun st₀ rSeq C beta n).upper -
        (closedIntervalRun st₀ rSeq C beta n).lower| ≤ ε₂ := by
  have hc0 : 0 ≤ c := by rcases hc with rfl | rfl <;> linarith
  have hc1 : c ≤ 1 := by rcases hc with rfl | rfl <;> linarith
  have hl := isRatioPoint_lower_le_lam hr hle hc0
  have hu := isRatioPoint_lam_le_upper hr hle hc1
  let ρ := max beta (1 - beta)
  have hρ0 : 0 ≤ ρ := le_max_of_le_left hb0.le
  have hρ1 : ρ < 1 := max_lt hb1 (by linarith)
  have htend : Tendsto (fun n : ℕ ↦ ρ ^ n * (st₀.upper - st₀.lower)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const (st₀.upper - st₀.lower)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 htend).2 ε₂ hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hw0 := closedIntervalRun_width_nonneg rSeq C hl hu hb0.le hb1.le n
  rw [abs_of_nonneg hw0]
  exact (closedIntervalRun_width_le_pow_of_ratio rSeq C hr hc hle hb0.le hb1.le n
    fun k _ ↦ hneq k).trans (hN n hn).le

/-- Finite-step tolerance termination under lower-endpoint initialization (`st₀.lam = st₀.lower`)
when `rSeq k ≠ C` for all `k`. -/
theorem closedIntervalRun_tolerance_of_lam_eq_lower {st₀ : ClosedIntervalState} (rSeq : ℕ → ℝ)
    (C beta : ℝ) (hle : st₀.lower ≤ st₀.upper) (hlam : st₀.lam = st₀.lower)
    (hb0 : 0 < beta) (hb1 : beta < 1) (hneq : ∀ k, rSeq k ≠ C)
    {ε₂ : ℝ} (hε : 0 < ε₂) :
    ∃ N : ℕ, ∀ n ≥ N,
      |(closedIntervalRun st₀ rSeq C beta n).upper -
        (closedIntervalRun st₀ rSeq C beta n).lower| ≤ ε₂ := by
  let ρ := max beta (1 - beta)
  have hρ0 : 0 ≤ ρ := le_max_of_le_left hb0.le
  have hρ1 : ρ < 1 := max_lt hb1 (by linarith)
  have htend : Tendsto (fun n : ℕ ↦ ρ ^ n * (st₀.upper - st₀.lower)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const (st₀.upper - st₀.lower)
  obtain ⟨M, hM⟩ := eventually_atTop.1 ((tendsto_order.1 htend).2 ε₂ hε)
  refine ⟨M + 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hw0 := closedIntervalRun_width_nonneg rSeq C (le_of_eq hlam.symm) (hlam ▸ hle)
    hb0.le hb1.le n
  rw [abs_of_nonneg hw0]
  refine (closedIntervalRun_width_le_pow_of_lam_eq_lower rSeq C beta hle hlam hb0.le hb1.le
    hn1 fun k _ ↦ hneq k).trans ?_
  exact (hM (n - 1) (by omega)).le

/-- Finite-step adaptive closed-interval stopping criterion: for any sequence `rSeq` starting
from `st₀.lam = st₀.lower` or a `beta` / `1 - beta` ratio point, in finitely many steps either
`|rSeq N - C| ≤ ε₁` or the bracket width satisfies `|u_N - l_N| ≤ ε₂`. -/
theorem closedIntervalRun_stop_tolerance {st₀ : ClosedIntervalState} (rSeq : ℕ → ℝ)
    (C beta ε₁ ε₂ : ℝ) (hle : st₀.lower ≤ st₀.upper)
    (hinit : st₀.lam = st₀.lower ∨ IsRatioPoint st₀ beta ∨ IsRatioPoint st₀ (1 - beta))
    (hb0 : 0 < beta) (hb1 : beta < 1) (hε₁ : 0 ≤ ε₁) (hε₂ : 0 < ε₂) :
    ∃ N : ℕ, |rSeq N - C| ≤ ε₁ ∨
      |(closedIntervalRun st₀ rSeq C beta N).upper -
        (closedIntervalRun st₀ rSeq C beta N).lower| ≤ ε₂ := by
  by_cases hhit : ∃ k : ℕ, |rSeq k - C| ≤ ε₁
  · obtain ⟨k, hk⟩ := hhit
    exact ⟨k, Or.inl hk⟩
  · push Not at hhit
    have hneq : ∀ k : ℕ, rSeq k ≠ C := fun k heq ↦ by
      have hk := hhit k
      rw [heq, sub_self, abs_zero] at hk
      linarith
    rcases hinit with hlam | hrat
    · obtain ⟨N, hN⟩ := closedIntervalRun_tolerance_of_lam_eq_lower rSeq C beta hle hlam
        hb0 hb1 hneq hε₂
      exact ⟨N, Or.inr (hN N le_rfl)⟩
    · rcases hrat with hrb | hrc
      · obtain ⟨N, hN⟩ := closedIntervalRun_tolerance_of_ratio rSeq C hrb (Or.inl rfl) hle
          hb0 hb1 hneq hε₂
        exact ⟨N, Or.inr (hN N le_rfl)⟩
      · obtain ⟨N, hN⟩ := closedIntervalRun_tolerance_of_ratio rSeq C hrc (Or.inr rfl) hle
          hb0 hb1 hneq hε₂
        exact ⟨N, Or.inr (hN N le_rfl)⟩

end ClosedIntervalAlgorithm

end Papers.arxiv_2409_16564
