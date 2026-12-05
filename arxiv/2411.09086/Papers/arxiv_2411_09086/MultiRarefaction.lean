module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manas Bhatnagar, Robin Young, "A Convergent
   Front Tracking Scheme", arXiv:2411.09086, https://arxiv.org/abs/2411.09086. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_09086.JumpResidual

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Multi-Rarefaction Splitting and Residual Estimates

Symmetric $(2m + 1)$-piece multi-rarefaction splitting, modified wavespeed assignment guaranteeing
trajectory meeting at $t^\#$, strict speed monotonicity, and superlinear $O(\zeta_{\mathrm{tot}}
m^2 \eta^2)$ residual bounds from Section 4.6 of Manas Bhatnagar and Robin Young, *Weak\*
solutions III: A convergent front tracking scheme* (`arXiv:2411.09086`), formalized on
`EuclideanSpace ℝ (Fin N)` under standard Lean axioms.

## Main declarations

* `mrPieceStrength`, `mrLeftParam`, `mrRightParam`, `mrMidParam`, `mrMidOffset`.
* `multiRarefactionSpeed`, `multiRarefactionSpeed_ratio`, `multiRarefaction_trajectory_meet`,
  `strictMono_multiRarefactionSpeed`.
* `multiRarefactionResidual`, `multiRarefaction_residual_bound`,
  `multiRarefaction_residual_bound_simplified`.

## Source correspondence

* Multi-rarefaction parameterization, modified speeds, trajectory meeting, and residual estimates
  (`\label{lem:mr}`, `\eqref{txc!}`, `\eqref{u(i)}`, `\eqref{s(i)}`, `\eqref{ratio}`,
  `\eqref{mr}`, `\eqref{mrRes1}`, `\eqref{mrRes}`): `mrPieceStrength`, `mrLeftParam`,
  `mrRightParam`, `mrMidParam`, `mrMidOffset`, `multiRarefactionSpeed`,
  `multiRarefactionSpeed_ratio`, `multiRarefaction_trajectory_meet`,
  `strictMono_multiRarefactionSpeed`, `multiRarefactionResidual`,
  `multiRarefaction_residual_bound`, `multiRarefaction_residual_bound_simplified`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_09086

open Set MeasureTheory
open scoped ENNReal NNReal

section MultiRarefactions

variable {N : ℕ}

/-- Symmetric piece strength $\zeta^{(i)}$ for $i \in \mathrm{Fin}(2m + 1)$ (representing
$-m, \dots, m$) determined by half-profile $\zeta : \mathrm{Fin}(m + 1) \to \mathbb{R}$. -/
def mrPieceStrength {m : ℕ} (ζ : Fin (m + 1) → ℝ) (i : Fin (2 * m + 1)) : ℝ :=
  ζ ⟨Int.natAbs ((i.val : ℤ) - m), by omega⟩

theorem mrPieceStrength_def {m : ℕ} (ζ : Fin (m + 1) → ℝ) (i : Fin (2 * m + 1)) :
    mrPieceStrength ζ i = ζ ⟨Int.natAbs ((i.val : ℤ) - m), by omega⟩ := by rfl

/-- Cumulative left parameter $\sum_{j < i} \zeta^{(j)}$ of the $i$-th multi-rarefaction piece. -/
def mrLeftParam {m : ℕ} (ζ : Fin (m + 1) → ℝ) (i : Fin (2 * m + 1)) : ℝ :=
  ∑ j : Fin (2 * m + 1), if j.val < i.val then mrPieceStrength ζ j else 0

theorem mrLeftParam_def {m : ℕ} (ζ : Fin (m + 1) → ℝ) (i : Fin (2 * m + 1)) :
    mrLeftParam ζ i = ∑ j : Fin (2 * m + 1), if j.val < i.val then mrPieceStrength ζ j else 0 :=
  by rfl

/-- Cumulative right parameter $\sum_{j \le i} \zeta^{(j)}$ of the $i$-th multi-rarefaction
piece. -/
def mrRightParam {m : ℕ} (ζ : Fin (m + 1) → ℝ) (i : Fin (2 * m + 1)) : ℝ :=
  mrLeftParam ζ i + mrPieceStrength ζ i

theorem mrRightParam_def {m : ℕ} (ζ : Fin (m + 1) → ℝ) (i : Fin (2 * m + 1)) :
    mrRightParam ζ i = mrLeftParam ζ i + mrPieceStrength ζ i := by rfl

/-- Midpoint parameter of the $i$-th multi-rarefaction piece. -/
noncomputable def mrMidParam {m : ℕ} (ζ : Fin (m + 1) → ℝ) (i : Fin (2 * m + 1)) : ℝ :=
  mrLeftParam ζ i + mrPieceStrength ζ i / 2

theorem mrMidParam_def {m : ℕ} (ζ : Fin (m + 1) → ℝ) (i : Fin (2 * m + 1)) :
    mrMidParam ζ i = mrLeftParam ζ i + mrPieceStrength ζ i / 2 := by rfl

/-- Distance from the center midpoint $\bar{u}^{(0)}$ to the $r$-th outer midpoint ($r \ge 1$):
$\zeta^{(0)} / 2 + \sum_{j=1}^{r-1} \zeta^{(j)} + \zeta^{(r)} / 2$ (and $0$ at $r = 0$). -/
noncomputable def mrMidOffset {m : ℕ} (ζ : Fin (m + 1) → ℝ) (r : Fin (m + 1)) : ℝ :=
  if r.val = 0 then 0
  else ζ 0 / 2 + (∑ j : Fin m, if j.val + 1 < r.val then ζ j.succ else 0) + ζ r / 2

theorem mrMidOffset_def {m : ℕ} (ζ : Fin (m + 1) → ℝ) (r : Fin (m + 1)) :
    mrMidOffset ζ r =
      if r.val = 0 then 0
      else ζ 0 / 2 + (∑ j : Fin m, if j.val + 1 < r.val then ζ j.succ else 0) + ζ r / 2 := by
  rfl

private lemma mrPieceStrength_rev {m : ℕ} (ζ : Fin (m + 1) → ℝ) (i : Fin (2 * m + 1)) :
    mrPieceStrength ζ (Fin.rev i) = mrPieceStrength ζ i := by
  dsimp only [mrPieceStrength]
  congr 1; apply Fin.ext; dsimp only
  rw [Fin.val_rev]; have hi := i.isLt; omega

private lemma mrLeftParam_add_mrRightParam_rev {m : ℕ} (ζ : Fin (m + 1) → ℝ)
    (i : Fin (2 * m + 1)) :
    mrLeftParam ζ i + mrRightParam ζ (Fin.rev i) = ∑ j : Fin (2 * m + 1), mrPieceStrength ζ j := by
  have hrev_sum : ∀ f : Fin (2 * m + 1) → ℝ,
      ∑ j : Fin (2 * m + 1), f (Fin.rev j) = ∑ j : Fin (2 * m + 1), f j :=
    fun f ↦ Fintype.sum_equiv (Equiv.ofBijective Fin.rev ⟨Fin.rev_injective, Fin.rev_surjective⟩)
      _ _ fun _ ↦ rfl
  have hr : mrRightParam ζ (Fin.rev i) =
      ∑ j : Fin (2 * m + 1), if i.val ≤ j.val then mrPieceStrength ζ j else 0 := by
    have hsingle : mrPieceStrength ζ (Fin.rev i) =
        ∑ j : Fin (2 * m + 1), if j = Fin.rev i then mrPieceStrength ζ j else 0 := by simp
    dsimp only [mrRightParam, mrLeftParam]
    rw [hsingle, ← Finset.sum_add_distrib, ← hrev_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mrPieceStrength_rev]
    have hj := j.isLt; have hi := i.isLt
    have hlt : (Fin.rev j).val < (Fin.rev i).val ↔ i.val < j.val := by
      rw [Fin.val_rev, Fin.val_rev]; omega
    have heq : Fin.rev j = Fin.rev i ↔ j.val = i.val := by
      rw [Fin.rev_inj, Fin.ext_iff]
    by_cases h1 : i.val < j.val
    · have hne : ¬j.val = i.val := by omega
      simp only [hlt.mpr h1, heq.not.mpr hne, h1.le, ↓reduceIte, add_zero]
    · by_cases h2 : j.val = i.val
      · simp only [eq_false (hlt.not.mpr h1), eq_true (heq.mpr h2), eq_true h2.symm.le,
          ↓reduceIte, zero_add]
      · have hnot : ¬i.val ≤ j.val := by omega
        simp only [hlt.not.mpr h1, heq.not.mpr h2, hnot, ↓reduceIte, add_zero]
  rw [hr]; dsimp only [mrLeftParam]; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h : j.val < i.val
  · simp only [h, not_le.mpr h, ↓reduceIte, add_zero]
  · simp only [h, not_lt.mp h, ↓reduceIte, zero_add]

private lemma mrMidParam_sub_half_total {m : ℕ} {ζ : Fin (m + 1) → ℝ} (hζ : ∀ r, 0 ≤ ζ r)
    (i : Fin (2 * m + 1)) :
    |mrMidParam ζ i - (∑ j : Fin (2 * m + 1), mrPieceStrength ζ j) / 2| =
      mrMidOffset ζ ⟨Int.natAbs ((i.val : ℤ) - m), by omega⟩ := by
  let S := ∑ j : Fin (2 * m + 1), mrPieceStrength ζ j
  have hmid_rev : ∀ j : Fin (2 * m + 1), mrMidParam ζ j + mrMidParam ζ (Fin.rev j) = S := fun j ↦ by
    have h := mrLeftParam_add_mrRightParam_rev ζ j
    have hr := mrPieceStrength_rev ζ j
    dsimp only [mrMidParam, mrRightParam, S] at h ⊢; linarith
  have hcenter : mrMidParam ζ ⟨m, by omega⟩ = S / 2 := by
    have hrev_m : Fin.rev (⟨m, by omega⟩ : Fin (2 * m + 1)) = ⟨m, by omega⟩ := by
      apply Fin.ext; rw [Fin.val_rev]; dsimp only; omega
    have h := hmid_rev ⟨m, by omega⟩; rw [hrev_m] at h; linarith
  have hgt_case : ∀ (j : Fin (2 * m + 1)), m < j.val →
      |mrMidParam ζ j - S / 2| = mrMidOffset ζ ⟨Int.natAbs ((j.val : ℤ) - m), by omega⟩ := by
    intro j hj
    let r : ℕ := j.val - m
    have hr_pos : 0 < r := by omega
    have hr_le : r ≤ m := by have := j.isLt; omega
    have habs : Int.natAbs ((j.val : ℤ) - m) = r := by omega
    have hdiff : mrLeftParam ζ j - mrLeftParam ζ ⟨m, by omega⟩ =
        ζ 0 + ∑ k : Fin m, if k.val + 1 < r then ζ k.succ else 0 := by
      dsimp only [mrLeftParam]; rw [← Finset.sum_sub_distrib]
      have hsplit : (∑ p : Fin (2 * m + 1),
          ((if p.val < j.val then mrPieceStrength ζ p else 0) -
           (if p.val < m then mrPieceStrength ζ p else 0))) =
          mrPieceStrength ζ ⟨m, by omega⟩ +
            ∑ p : Fin (2 * m + 1),
              if m < p.val ∧ p.val < j.val then mrPieceStrength ζ p else 0 := by
        have hs : mrPieceStrength ζ ⟨m, by omega⟩ =
            ∑ p : Fin (2 * m + 1), if p = ⟨m, by omega⟩ then mrPieceStrength ζ p else 0 := by simp
        rw [hs, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rcases lt_trichotomy p.val m with h1 | h1 | h1
        · have hpne : p ≠ ⟨m, by omega⟩ := fun h ↦ h1.ne (congrArg Fin.val h)
          simp [h1, h1.trans hj, hpne, not_lt.mpr h1.le]
        · have hpeq : p = ⟨m, by omega⟩ := Fin.ext h1
          rw [hpeq]; simp [hj]
        · have hpne : p ≠ ⟨m, by omega⟩ := fun h ↦ h1.ne' (congrArg Fin.val h)
          by_cases h2 : p.val < j.val <;> simp [h1, h2, hpne, not_lt.mpr h1.le]
      rw [hsplit, show mrPieceStrength ζ ⟨m, by omega⟩ = ζ 0 by simp [mrPieceStrength]]; congr 1
      rw [← Finset.sum_filter (fun p : Fin (2 * m + 1) ↦ m < p.val ∧ p.val < j.val)
            (fun p ↦ mrPieceStrength ζ p),
          ← Finset.sum_filter (fun k : Fin m ↦ k.val + 1 < r) (fun k ↦ ζ k.succ)]
      refine Finset.sum_bij (fun p hp ↦ ⟨p.val - m - 1, by
          have := (Finset.mem_filter.mp hp).2; have := p.isLt; omega⟩) ?_ ?_ ?_ ?_
      · intro p hp; have h := (Finset.mem_filter.mp hp).2
        have hr_eq : r = j.val - m := rfl
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩
      · intro p₁ hp₁ p₂ hp₂ h; have h1 := (Finset.mem_filter.mp hp₁).2
        have h2 := (Finset.mem_filter.mp hp₂).2
        exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
      · intro k hk; have h := (Finset.mem_filter.mp hk).2
        have hk_lt := k.isLt; have hr_eq : r = j.val - m := rfl
        refine ⟨⟨m + k.val + 1, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
          Fin.ext (by dsimp only; omega)⟩
      · intro p hp; have h := (Finset.mem_filter.mp hp).2
        dsimp only [mrPieceStrength]; congr 1; apply Fin.ext; dsimp only [Fin.val_succ]; omega
    have hsub_val : mrMidParam ζ j - S / 2 =
        ζ 0 / 2 + (∑ k : Fin m, if k.val + 1 < r then ζ k.succ else 0) +
          mrPieceStrength ζ j / 2 := by
      have hm0 : mrPieceStrength ζ ⟨m, by omega⟩ = ζ 0 := by simp [mrPieceStrength]
      rw [← hcenter]; dsimp only [mrMidParam]; rw [hm0]; linarith
    have hnn : 0 ≤ ζ 0 / 2 + (∑ k : Fin m, if k.val + 1 < r then ζ k.succ else 0) +
        mrPieceStrength ζ j / 2 := by
      have h1 : 0 ≤ ζ 0 / 2 := by linarith [hζ 0]
      have h2 : 0 ≤ ∑ k : Fin m, if k.val + 1 < r then ζ k.succ else 0 :=
        Finset.sum_nonneg fun k _ ↦ by split_ifs <;> [exact hζ k.succ; exact le_rfl]
      have h3 : 0 ≤ mrPieceStrength ζ j / 2 := by
        dsimp only [mrPieceStrength]; linarith [hζ ⟨Int.natAbs ((j.val : ℤ) - m), by omega⟩]
      linarith
    rw [hsub_val, abs_of_nonneg hnn]
    have hidx : (⟨Int.natAbs ((j.val : ℤ) - m), by omega⟩ : Fin (m + 1)) = ⟨r, by omega⟩ :=
      Fin.ext habs
    have hr_ne : (⟨r, by omega⟩ : Fin (m + 1)).val ≠ 0 := hr_pos.ne'
    simp only [hidx, mrMidOffset_def, eq_false hr_ne, ↓reduceIte, mrPieceStrength_def]
  rcases lt_trichotomy i.val m with hlt | heq | hgt
  · have hrev_gt : m < (Fin.rev i).val := by rw [Fin.val_rev]; omega
    have habs_eq : Int.natAbs (((Fin.rev i).val : ℤ) - m) = Int.natAbs ((i.val : ℤ) - m) := by
      rw [Fin.val_rev]; have := i.isLt; omega
    have hneg : mrMidParam ζ i - S / 2 = -(mrMidParam ζ (Fin.rev i) - S / 2) := by
      linarith [hmid_rev i]
    rw [hneg, abs_neg, hgt_case (Fin.rev i) hrev_gt]
    congr 1; exact Fin.ext habs_eq
  · have hieq : i = ⟨m, by omega⟩ := Fin.ext heq
    rw [hieq, hcenter, sub_self, abs_zero]
    simp [mrMidOffset]
  · exact hgt_case i hgt

/-- Temporary modified wavespeeds $\tilde{s}^{(i)} = s^{(i)} + \frac{t^! - t^c}{t^\# - t^!}
(s^{(i)} - \lambda_k(\bar{u}))$ of a multi-rarefaction. -/
noncomputable def multiRarefactionSpeed {m : ℕ} (s : Fin (2 * m + 1) → ℝ)
    (lamBar tc tInt tSharp : ℝ) (i : Fin (2 * m + 1)) : ℝ :=
  s i + ((tInt - tc) / (tSharp - tInt)) * (s i - lamBar)

theorem multiRarefactionSpeed_def {m : ℕ} (s : Fin (2 * m + 1) → ℝ)
    (lamBar tc tInt tSharp : ℝ) (i : Fin (2 * m + 1)) :
    multiRarefactionSpeed s lamBar tc tInt tSharp i =
      s i + ((tInt - tc) / (tSharp - tInt)) * (s i - lamBar) := by rfl

/-- Exact speed-ratio identity $(\tilde{s}^{(i)} - s^{(i)})(t^\# - t^!) =
(s^{(i)} - \lambda_k(\bar{u}))(t^! - t^c)$ when $t^! \ne t^\#$. -/
theorem multiRarefactionSpeed_ratio {m : ℕ} (s : Fin (2 * m + 1) → ℝ)
    (lamBar tc tInt tSharp : ℝ) (hne : tInt ≠ tSharp) (i : Fin (2 * m + 1)) :
    (multiRarefactionSpeed s lamBar tc tInt tSharp i - s i) * (tSharp - tInt) =
      (s i - lamBar) * (tInt - tc) := by
  have hsub : tSharp - tInt ≠ 0 := sub_ne_zero.mpr hne.symm
  rw [multiRarefactionSpeed_def]; field_simp [hsub]; ring

/-- Trajectory meeting identity $\tilde{x}^{(i)}(t^\#) = x^{(i)}(t^\#)$ when
$x^c = x^! - \lambda_k(\bar{u})(t^! - t^c)$ and $t^! \ne t^\#$. -/
theorem multiRarefaction_trajectory_meet {m : ℕ} (s : Fin (2 * m + 1) → ℝ)
    (lamBar xInt tc tInt tSharp : ℝ) (hne : tInt ≠ tSharp) (i : Fin (2 * m + 1)) :
    let xc := xInt - lamBar * (tInt - tc)
    xInt + multiRarefactionSpeed s lamBar tc tInt tSharp i * (tSharp - tInt) =
      xc + s i * (tSharp - tc) := by
  intro xc
  have hsub : tSharp - tInt ≠ 0 := sub_ne_zero.mpr hne.symm
  dsimp only [xc]; rw [multiRarefactionSpeed_def]; field_simp [hsub]; ring

/-- Strict monotonicity of `multiRarefactionSpeed` whenever $s$ is strictly increasing,
$t^c \le t^!$, and $t^! < t^\#$. -/
theorem strictMono_multiRarefactionSpeed {m : ℕ} {s : Fin (2 * m + 1) → ℝ} (hs : StrictMono s)
    (lamBar tc tInt tSharp : ℝ) (hct : tc ≤ tInt) (ht : tInt < tSharp) :
    StrictMono (multiRarefactionSpeed s lamBar tc tInt tSharp) := by
  intro i j hij
  have hα : 0 ≤ (tInt - tc) / (tSharp - tInt) := div_nonneg (sub_nonneg.mpr hct) (sub_pos.mpr ht).le
  have h1 : 0 < 1 + (tInt - tc) / (tSharp - tInt) := by linarith
  have hlt : s i < s j := hs hij
  rw [multiRarefactionSpeed_def, multiRarefactionSpeed_def]
  nlinarith

/-- Preconditioned Dirac-sum residual measure $\mathcal{R}(u_M)$ of a multi-rarefaction at time
$t$. -/
noncomputable def multiRarefactionResidual {L : ConservationLaw N} (W : WaveCurveFamily L)
    (k : Fin N) (uL : EuclideanSpace ℝ (Fin N)) {m : ℕ} (ζ : Fin (m + 1) → ℝ)
    (sTilde : Fin (2 * m + 1) → ℝ)
    (A : Fin (2 * m + 1) → EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (xInt tInt t : ℝ) : VectorMeasure ℝ (EuclideanSpace ℝ (Fin N)) :=
  ∑ i : Fin (2 * m + 1),
    VectorMeasure.dirac (xInt + sTilde i * (t - tInt))
      (A i (jumpResidualVec L.conserved L.flux
        (W.simpleCurve k uL (mrLeftParam ζ i))
        (W.simpleCurve k uL (mrRightParam ζ i)) (sTilde i)))

theorem multiRarefactionResidual_def {L : ConservationLaw N} (W : WaveCurveFamily L)
    (k : Fin N) (uL : EuclideanSpace ℝ (Fin N)) {m : ℕ} (ζ : Fin (m + 1) → ℝ)
    (sTilde : Fin (2 * m + 1) → ℝ)
    (A : Fin (2 * m + 1) → EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (xInt tInt t : ℝ) :
    multiRarefactionResidual W k uL ζ sTilde A xInt tInt t =
      ∑ i : Fin (2 * m + 1),
        VectorMeasure.dirac (xInt + sTilde i * (t - tInt))
          (A i (jumpResidualVec L.conserved L.flux
            (W.simpleCurve k uL (mrLeftParam ζ i))
            (W.simpleCurve k uL (mrRightParam ζ i)) (sTilde i))) := by rfl

private lemma sum_mr_split {m : ℕ} (g : Fin (m + 1) → ℝ) :
    ∑ i : Fin (2 * m + 1), g ⟨Int.natAbs ((i.val : ℤ) - m), by omega⟩ =
      g 0 + 2 * ∑ r : Fin m, g r.succ := by
  have hpart : ∑ i : Fin (2 * m + 1), g ⟨Int.natAbs ((i.val : ℤ) - m), by omega⟩ =
      (∑ i : Fin (2 * m + 1), if i.val < m then g ⟨Int.natAbs ((i.val : ℤ) - m), by omega⟩ else 0) +
      (∑ i : Fin (2 * m + 1), if i.val = m then g ⟨Int.natAbs ((i.val : ℤ) - m), by omega⟩ else 0) +
      (∑ i : Fin (2 * m + 1),
        if m < i.val then g ⟨Int.natAbs ((i.val : ℤ) - m), by omega⟩ else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases lt_trichotomy i.val m with h | h | h
    · simp [h, h.ne, not_lt.mpr h.le]
    · simp [h]
    · simp [h, h.ne', not_lt.mpr h.le]
  have hmid : (∑ i : Fin (2 * m + 1),
      if i.val = m then g ⟨Int.natAbs ((i.val : ℤ) - m), by omega⟩ else 0) = g 0 := by
    rw [Finset.sum_eq_single ⟨m, by omega⟩]
    · simp
    · intro i _ hne; simp [show i.val ≠ m from fun h ↦ hne (Fin.ext h)]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hgt : (∑ i : Fin (2 * m + 1),
      if m < i.val then g ⟨Int.natAbs ((i.val : ℤ) - m), by omega⟩ else 0) =
      ∑ r : Fin m, g r.succ := by
    rw [← Finset.sum_filter (fun i : Fin (2 * m + 1) ↦ m < i.val)
          (fun i ↦ g ⟨Int.natAbs ((i.val : ℤ) - m), by omega⟩)]
    refine Finset.sum_bij (fun i hi ↦ ⟨i.val - m - 1, by
        have := (Finset.mem_filter.mp hi).2; have := i.isLt; omega⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro i₁ hi₁ i₂ hi₂ h; have h1 := (Finset.mem_filter.mp hi₁).2
      have h2 := (Finset.mem_filter.mp hi₂).2
      exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
    · intro r _; have hr := r.isLt; refine ⟨⟨m + r.val + 1, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
        Fin.ext (by dsimp only; omega)⟩
    · intro i hi; have h := (Finset.mem_filter.mp hi).2
      congr 1; apply Fin.ext; dsimp only [Fin.val_succ]; omega
  have hlt : (∑ i : Fin (2 * m + 1),
      if i.val < m then g ⟨Int.natAbs ((i.val : ℤ) - m), by omega⟩ else 0) =
      ∑ r : Fin m, g r.succ := by
    rw [← Finset.sum_filter (fun i : Fin (2 * m + 1) ↦ i.val < m)
          (fun i ↦ g ⟨Int.natAbs ((i.val : ℤ) - m), by omega⟩)]
    refine Finset.sum_bij (fun i hi ↦ ⟨m - i.val - 1, by
        have := (Finset.mem_filter.mp hi).2; omega⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro i₁ hi₁ i₂ hi₂ h; have h1 := (Finset.mem_filter.mp hi₁).2
      have h2 := (Finset.mem_filter.mp hi₂).2
      exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
    · intro r _; have hr := r.isLt; refine ⟨⟨m - (r.val + 1), by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
        Fin.ext (by dsimp only; omega)⟩
    · intro i hi; have h := (Finset.mem_filter.mp hi).2
      congr 1; apply Fin.ext; dsimp only [Fin.val_succ]; omega
  rw [hpart, hlt, hmid, hgt]; ring

private lemma norm_sub_le_of_hasDerivAt_uIcc_mr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {g g' : ℝ → E} {a b C : ℝ} (hd : ∀ τ ∈ uIcc a b, HasDerivAt g (g' τ) τ)
    (hc : ContinuousOn g' (uIcc a b)) (hb : ∀ τ ∈ uIcc a b, ‖g' τ‖ ≤ C) :
    ‖g b - g a‖ ≤ C * |b - a| := by
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ hb τ (uIoc_subset_uIcc hτ)

/-- **Multi-rarefaction residual estimate**: bounds $\lVert \mathcal{R}(u_M) \rVert_M$ in terms of
the ratio $\alpha = (t^! - t^c) / (t^\# - t^!)$ times the weighted symmetric offset sum plus the
cubic sub-step residual sum. -/
theorem multiRarefaction_residual_bound {L : ConservationLaw N} (W : WaveCurveFamily L)
    {k : Fin N} {uL : EuclideanSpace ℝ (Fin N)} (huL : uL ∈ L.domain) {m : ℕ}
    {ζ : Fin (m + 1) → ℝ} (hζ_pos : ∀ r : Fin (m + 1), 0 ≤ ζ r)
    (htot_dom : (∑ i : Fin (2 * m + 1), mrPieceStrength ζ i) ∈ W.simpleDomain k uL)
    (hstep_dom : ∀ i : Fin (2 * m + 1),
      mrPieceStrength ζ i ∈ W.simpleDomain k (W.simpleCurve k uL (mrLeftParam ζ i)))
    {S : Set (EuclideanSpace ℝ (Fin N))}
    (hS : ∀ τ ∈ uIcc 0 (∑ i : Fin (2 * m + 1), mrPieceStrength ζ i), W.simpleCurve k uL τ ∈ S)
    {Mr Mq Mnl Lnl Lq Cs KA : ℝ} (hMr0 : 0 ≤ Mr) (hMq0 : 0 ≤ Mq) (hMnl0 : 0 ≤ Mnl)
    (hLnl0 : 0 ≤ Lnl) (hLq0 : 0 ≤ Lq) (hCs0 : 0 ≤ Cs) (hKA0 : 0 ≤ KA)
    (hMr : ∀ u ∈ S, ‖L.eigenvec k u‖ ≤ Mr)
    (hMq : ∀ u ∈ S, ‖fderiv ℝ L.conserved u (L.eigenvec k u)‖ ≤ Mq)
    (hMnl : ∀ u ∈ S, |L.charNonlinearity k u| ≤ Mnl)
    (hLnl : ∀ u ∈ S, ∀ v ∈ S, |L.charNonlinearity k u - L.charNonlinearity k v| ≤ Lnl * ‖u - v‖)
    (hLq : ∀ u ∈ S, ∀ v ∈ S,
      ‖fderiv ℝ L.conserved u (L.eigenvec k u) - fderiv ℝ L.conserved v (L.eigenvec k v)‖ ≤
        Lq * ‖u - v‖)
    {s : Fin (2 * m + 1) → ℝ}
    (hs : ∀ i : Fin (2 * m + 1),
      |s i - L.eigenval k (W.simpleCurve k uL (mrMidParam ζ i))| ≤ Cs * (mrPieceStrength ζ i) ^ 2)
    (A : Fin (2 * m + 1) → EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (hA : ∀ i : Fin (2 * m + 1), ‖A i‖ ≤ KA)
    {xInt tc tInt tSharp : ℝ} (hct : tc ≤ tInt) (ht : tInt < tSharp) (t : ℝ) :
    let ζTot := ∑ i : Fin (2 * m + 1), mrPieceStrength ζ i
    let lamBar := L.eigenval k (W.simpleCurve k uL (ζTot / 2))
    let α := (tInt - tc) / (tSharp - tInt)
    let sTilde := multiRarefactionSpeed s lamBar tc tInt tSharp
    let C3 := Mr * (Lnl * Mq + Mnl * Lq) / 4
    (multiRarefactionResidual W k uL ζ sTilde A xInt tInt t).variation.real Set.univ ≤
      (2 * KA * Mnl * Mq) * α * (∑ r : Fin m, ζ r.succ * mrMidOffset ζ r.succ) +
        KA * (C3 + (1 + α) * Cs * Mq) * ∑ i : Fin (2 * m + 1), (mrPieceStrength ζ i) ^ 3 := by
  intro ζTot lamBar α sTilde C3
  have hα0 : 0 ≤ α := div_nonneg (sub_nonneg.mpr hct) (sub_pos.mpr ht).le
  have hζi_nn : ∀ i : Fin (2 * m + 1), 0 ≤ mrPieceStrength ζ i :=
    fun i ↦ hζ_pos ⟨Int.natAbs ((i.val : ℤ) - m), by omega⟩
  have htot_nn : 0 ≤ ζTot := Finset.sum_nonneg fun i _ ↦ hζi_nn i
  have hsub_dom : uIcc 0 ζTot ⊆ W.simpleDomain k uL :=
    (W.ordConnected_simpleDomain k uL huL).uIcc_subset (W.zero_mem_simpleDomain k uL huL) htot_dom
  have hvar : (multiRarefactionResidual W k uL ζ sTilde A xInt tInt t).variation.real Set.univ ≤
      ∑ i : Fin (2 * m + 1),
        ‖A i (jumpResidualVec L.conserved L.flux
          (W.simpleCurve k uL (mrLeftParam ζ i))
          (W.simpleCurve k uL (mrRightParam ζ i)) (sTilde i))‖ := by
    have hle := variation_sum_dirac_le (fun i : Fin (2 * m + 1) ↦ xInt + sTilde i * (t - tInt))
      fun i ↦ A i (jumpResidualVec L.conserved L.flux
        (W.simpleCurve k uL (mrLeftParam ζ i))
        (W.simpleCurve k uL (mrRightParam ζ i)) (sTilde i))
    have hfin : (∑ i : Fin (2 * m + 1),
        ‖A i (jumpResidualVec L.conserved L.flux
          (W.simpleCurve k uL (mrLeftParam ζ i))
          (W.simpleCurve k uL (mrRightParam ζ i)) (sTilde i))‖ₑ) ≠ ⊤ :=
      (ENNReal.sum_lt_top.mpr fun _ _ ↦ eNorm_lt_top).ne
    rw [Measure.real_def, multiRarefactionResidual_def]
    exact (ENNReal.toReal_mono hfin hle).trans_eq
      ((ENNReal.toReal_sum fun _ _ ↦ eNorm_ne_top).trans
        (Finset.sum_congr rfl fun _ _ ↦ toReal_eNorm _))
  have hleft_le : ∀ i : Fin (2 * m + 1), 0 ≤ mrLeftParam ζ i ∧ mrRightParam ζ i ≤ ζTot := by
    intro i
    refine ⟨Finset.sum_nonneg fun j _ ↦ by split_ifs <;> [exact hζi_nn j; exact le_rfl], ?_⟩
    have hsingle : mrPieceStrength ζ i =
        ∑ j : Fin (2 * m + 1), if j = i then mrPieceStrength ζ j else 0 := by simp
    dsimp only [mrRightParam, mrLeftParam, ζTot]
    rw [hsingle, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rcases lt_trichotomy j.val i.val with h | h | h
    · simp [h, show j ≠ i from fun e ↦ h.ne (congrArg Fin.val e)]
    · simp [show j = i from Fin.ext h]
    · simp [not_lt.mpr h.le, show j ≠ i from fun e ↦ h.ne' (congrArg Fin.val e), hζi_nn j]
  have hterm : ∀ i : Fin (2 * m + 1),
      ‖A i (jumpResidualVec L.conserved L.flux
        (W.simpleCurve k uL (mrLeftParam ζ i))
        (W.simpleCurve k uL (mrRightParam ζ i)) (sTilde i))‖ ≤
      KA * Mnl * Mq * α * mrPieceStrength ζ i *
        mrMidOffset ζ ⟨Int.natAbs ((i.val : ℤ) - m), by omega⟩ +
      KA * (C3 + (1 + α) * Cs * Mq) * (mrPieceStrength ζ i) ^ 3 := by
    intro i
    let zL := mrLeftParam ζ i
    let zI := mrPieceStrength ζ i
    let zR := mrRightParam ζ i
    let zM := mrMidParam ζ i
    let u_i := W.simpleCurve k uL zL
    have hzR_eq : zR = zL + zI := rfl
    have hzM_eq : zM = zL + zI / 2 := rfl
    have hzL_mem : zL ∈ uIcc 0 ζTot := by
      rw [uIcc_of_le htot_nn]
      exact ⟨(hleft_le i).1, by linarith [(hleft_le i).2, hζi_nn i, hzR_eq]⟩
    have hzR_mem : zR ∈ uIcc 0 ζTot := by
      rw [uIcc_of_le htot_nn]
      exact ⟨by linarith [(hleft_le i).1, hζi_nn i, hzR_eq], (hleft_le i).2⟩
    have hu_i_dom : u_i ∈ L.domain := W.simpleCurve_mem_domain k uL huL zL (hsub_dom hzL_mem)
    have hadd : ∀ τ ∈ uIcc 0 zI, W.simpleCurve k u_i τ = W.simpleCurve k uL (zL + τ) := by
      intro τ hτ
      rw [uIcc_of_le (hζi_nn i)] at hτ
      have hτ_dom : τ ∈ W.simpleDomain k u_i :=
        (W.ordConnected_simpleDomain k u_i hu_i_dom).out
          (W.zero_mem_simpleDomain k u_i hu_i_dom) (hstep_dom i) hτ
      have hsum_mem : zL + τ ∈ uIcc 0 ζTot := by
        rw [uIcc_of_le htot_nn]; exact ⟨by linarith [(hleft_le i).1, hτ.1],
          by linarith [(hleft_le i).2, hτ.2, hzR_eq]⟩
      exact (W.simpleCurve_add k uL huL zL (hsub_dom hzL_mem) τ hτ_dom (hsub_dom hsum_mem)).symm
    have hR_eq : W.simpleCurve k uL zR = W.simpleCurve k u_i zI :=
      (hadd zI right_mem_uIcc).symm
    have hM_eq : W.simpleCurve k uL zM = W.simpleCurve k u_i (zI / 2) :=
      (hadd (zI / 2) (by rw [uIcc_of_le (hζi_nn i)]; constructor <;> linarith [hζi_nn i])).symm
    have hSi : ∀ τ ∈ uIcc (-zI / 2) (zI / 2), W.simpleCurve k u_i (zI / 2 + τ) ∈ S := by
      intro τ hτ
      rw [uIcc_of_le (by linarith [hζi_nn i])] at hτ
      have harg : zI / 2 + τ ∈ uIcc 0 zI := by
        rw [uIcc_of_le (hζi_nn i)]; constructor <;> linarith [hτ.1, hτ.2]
      rw [hadd _ harg]
      refine hS _ ?_
      rw [uIcc_of_le htot_nn]
      exact ⟨by linarith [(hleft_le i).1, hτ.1], by linarith [(hleft_le i).2, hτ.2, hzR_eq]⟩
    have hmid_bd := simpleWave_midpoint_jumpResidual_bound W hu_i_dom (hstep_dom i) hSi
      hMr0 hMq0 hMnl0 hLnl0 hLq0 hMr hMq hMnl hLnl hLq
    have hq_bd : ‖L.conserved (W.simpleCurve k uL zR) - L.conserved u_i‖ ≤ Mq * zI := by
      have hdq : ∀ τ ∈ uIcc zL zR, HasDerivAt (fun x ↦ L.conserved (W.simpleCurve k uL x))
          (fderiv ℝ L.conserved (W.simpleCurve k uL τ)
            (L.eigenvec k (W.simpleCurve k uL τ))) τ := fun τ hτ ↦ by
        have hτI : τ ∈ uIcc 0 ζTot := ordConnected_uIcc.uIcc_subset hzL_mem hzR_mem hτ
        exact (L.differentiableAt_conserved
          (W.simpleCurve_mem_domain k uL huL τ (hsub_dom hτI))).hasFDerivAt.comp_hasDerivAt τ
          (W.hasDerivAt_simpleCurve k uL huL τ (hsub_dom hτI))
      have hcW : ContinuousOn (W.simpleCurve k uL) (uIcc zL zR) := fun τ hτ ↦
        (W.hasDerivAt_simpleCurve k uL huL τ
          (hsub_dom (ordConnected_uIcc.uIcc_subset hzL_mem hzR_mem hτ))
          ).continuousAt.continuousWithinAt
      have hdomW : ∀ τ ∈ uIcc zL zR, W.simpleCurve k uL τ ∈ L.domain := fun τ hτ ↦
        W.simpleCurve_mem_domain k uL huL τ
          (hsub_dom (ordConnected_uIcc.uIcc_subset hzL_mem hzR_mem hτ))
      have hcV : ContinuousOn (fun τ ↦ fderiv ℝ L.conserved (W.simpleCurve k uL τ)
          (L.eigenvec k (W.simpleCurve k uL τ))) (uIcc zL zR) :=
        ((L.contDiffOn_conserved.continuousOn_fderiv_of_isOpen L.isOpen_domain (by norm_num)).comp
          hcW hdomW).clm_apply ((L.contDiffOn_eigenvec k).continuousOn.comp hcW hdomW)
      have h := norm_sub_le_of_hasDerivAt_uIcc_mr hdq hcV fun τ hτ ↦
        hMq _ (hS τ (ordConnected_uIcc.uIcc_subset hzL_mem hzR_mem hτ))
      have hlen : |zR - zL| = zI := by
        rw [show zR - zL = zI by linarith [hzR_eq], abs_of_nonneg (hζi_nn i)]
      rwa [hlen] at h
    have hlam_diff : |L.eigenval k (W.simpleCurve k uL zM) - lamBar| ≤
        Mnl * mrMidOffset ζ ⟨Int.natAbs ((i.val : ℤ) - m), by omega⟩ := by
      have hzM_mem : zM ∈ uIcc 0 ζTot := by
        rw [uIcc_of_le htot_nn]
        exact ⟨by linarith [(hleft_le i).1, hζi_nn i, hzM_eq],
          by linarith [(hleft_le i).2, hζi_nn i, hzR_eq, hzM_eq]⟩
      have hhalf_mem : ζTot / 2 ∈ uIcc 0 ζTot := by
        rw [uIcc_of_le htot_nn]; constructor <;> linarith
      have hd_lam : ∀ τ ∈ uIcc (ζTot / 2) zM,
          HasDerivAt (fun x ↦ L.eigenval k (W.simpleCurve k uL x))
            (L.charNonlinearity k (W.simpleCurve k uL τ)) τ := fun τ hτ ↦
        W.hasDerivAt_eigenval_simpleCurve k huL
          (hsub_dom (ordConnected_uIcc.uIcc_subset hhalf_mem hzM_mem hτ))
      have hcW : ContinuousOn (W.simpleCurve k uL) (uIcc (ζTot / 2) zM) := fun τ hτ ↦
        (W.hasDerivAt_simpleCurve k uL huL τ
          (hsub_dom (ordConnected_uIcc.uIcc_subset hhalf_mem hzM_mem hτ))
          ).continuousAt.continuousWithinAt
      have hdomW : ∀ τ ∈ uIcc (ζTot / 2) zM, W.simpleCurve k uL τ ∈ L.domain := fun τ hτ ↦
        W.simpleCurve_mem_domain k uL huL τ
          (hsub_dom (ordConnected_uIcc.uIcc_subset hhalf_mem hzM_mem hτ))
      have hc_nl : ContinuousOn (fun τ ↦ L.charNonlinearity k (W.simpleCurve k uL τ))
          (uIcc (ζTot / 2) zM) :=
        ((((L.contDiffOn_eigenval k).continuousOn_fderiv_of_isOpen L.isOpen_domain le_rfl).comp
          hcW hdomW).clm_apply ((L.contDiffOn_eigenvec k).continuousOn.comp hcW hdomW)).congr
          fun τ _ ↦ L.charNonlinearity_def k _
      have h := norm_sub_le_of_hasDerivAt_uIcc_mr hd_lam hc_nl fun τ hτ ↦ by
        rw [Real.norm_eq_abs]
        exact hMnl _ (hS τ (ordConnected_uIcc.uIcc_subset hhalf_mem hzM_mem hτ))
      rw [Real.norm_eq_abs, mrMidParam_sub_half_total hζ_pos i] at h
      exact h
    have hspd_diff : |L.eigenval k (W.simpleCurve k uL zM) - sTilde i| ≤
        (1 + α) * Cs * zI ^ 2 +
          α * Mnl * mrMidOffset ζ ⟨Int.natAbs ((i.val : ℤ) - m), by omega⟩ := by
      have hdecomp : L.eigenval k (W.simpleCurve k uL zM) - sTilde i =
          (1 + α) * (L.eigenval k (W.simpleCurve k uL zM) - s i) -
            α * (L.eigenval k (W.simpleCurve k uL zM) - lamBar) := by
        dsimp only [sTilde, α]; rw [multiRarefactionSpeed_def]; ring
      rw [hdecomp]
      calc |(1 + α) * (L.eigenval k (W.simpleCurve k uL zM) - s i) -
              α * (L.eigenval k (W.simpleCurve k uL zM) - lamBar)|
          ≤ |(1 + α) * (L.eigenval k (W.simpleCurve k uL zM) - s i)| +
              |α * (L.eigenval k (W.simpleCurve k uL zM) - lamBar)| := abs_sub _ _
        _ = (1 + α) * |s i - L.eigenval k (W.simpleCurve k uL zM)| +
              α * |L.eigenval k (W.simpleCurve k uL zM) - lamBar| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hα0, abs_sub_comm]
        _ ≤ (1 + α) * (Cs * zI ^ 2) +
              α * (Mnl * mrMidOffset ζ ⟨Int.natAbs ((i.val : ℤ) - m), by omega⟩) :=
            add_le_add (mul_le_mul_of_nonneg_left (hs i) (by linarith))
              (mul_le_mul_of_nonneg_left hlam_diff hα0)
        _ = _ := by ring
    have hsplit_res : jumpResidualVec L.conserved L.flux u_i (W.simpleCurve k uL zR) (sTilde i) =
        jumpResidualVec L.conserved L.flux u_i (W.simpleCurve k u_i zI)
          (L.eigenval k (W.simpleCurve k u_i (zI / 2))) +
        (L.eigenval k (W.simpleCurve k uL zM) - sTilde i) •
          (L.conserved (W.simpleCurve k uL zR) - L.conserved u_i) := by
      rw [← hR_eq, ← hM_eq, jumpResidualVec_def, jumpResidualVec_def]; module
    have hraw : ‖jumpResidualVec L.conserved L.flux u_i (W.simpleCurve k uL zR) (sTilde i)‖ ≤
        Mnl * Mq * α * zI * mrMidOffset ζ ⟨Int.natAbs ((i.val : ℤ) - m), by omega⟩ +
        (C3 + (1 + α) * Cs * Mq) * zI ^ 3 := by
      rw [hsplit_res]
      have h1 : ‖jumpResidualVec L.conserved L.flux u_i (W.simpleCurve k u_i zI)
          (L.eigenval k (W.simpleCurve k u_i (zI / 2)))‖ ≤ C3 * zI ^ 3 := by
        simpa only [abs_of_nonneg (hζi_nn i)] using hmid_bd.1
      have h2 : ‖(L.eigenval k (W.simpleCurve k uL zM) - sTilde i) •
          (L.conserved (W.simpleCurve k uL zR) - L.conserved u_i)‖ ≤
          ((1 + α) * Cs * zI ^ 2 +
            α * Mnl * mrMidOffset ζ ⟨Int.natAbs ((i.val : ℤ) - m), by omega⟩) * (Mq * zI) := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul hspd_diff hq_bd (norm_nonneg _) (by
          have : 0 ≤ mrMidOffset ζ ⟨Int.natAbs ((i.val : ℤ) - m), by omega⟩ := by
            rw [← mrMidParam_sub_half_total hζ_pos i]; exact abs_nonneg _
          positivity)
      exact ((norm_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by ring)
    exact ((A i).le_opNorm _).trans
      ((mul_le_mul (hA i) hraw (norm_nonneg _) hKA0).trans_eq (by ring))
  refine hvar.trans ((Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  have hsum_off : ∑ i : Fin (2 * m + 1),
      KA * Mnl * Mq * α * mrPieceStrength ζ i *
        mrMidOffset ζ ⟨Int.natAbs ((i.val : ℤ) - m), by omega⟩ =
      KA * Mnl * Mq * α *
        ∑ i : Fin (2 * m + 1),
          (fun r : Fin (m + 1) ↦ ζ r * mrMidOffset ζ r)
            ⟨Int.natAbs ((i.val : ℤ) - m), by omega⟩ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by dsimp only [mrPieceStrength]; ring
  rw [hsum_off, sum_mr_split (fun r : Fin (m + 1) ↦ ζ r * mrMidOffset ζ r)]
  have h0 : mrMidOffset ζ 0 = 0 := by simp [mrMidOffset]
  rw [h0, mul_zero, zero_add]; ring

/-- **Simplified multi-rarefaction residual estimate**: when $m \ge 1$,
$0 \le \zeta^{(r)} \le \eta \le \eta_0$, and $(t^! - t^c) / (t^\# - t^!) \le C_\alpha m \eta$,
the residual satisfies
$\lVert \mathcal{R}(u_M) \rVert_M \le (\sum_{i=-m}^m \zeta^{(i)}) K_{mr} m^2 \eta^2$. -/
theorem multiRarefaction_residual_bound_simplified {L : ConservationLaw N} (W : WaveCurveFamily L)
    {k : Fin N} {uL : EuclideanSpace ℝ (Fin N)} (huL : uL ∈ L.domain) {m : ℕ} (hm : 1 ≤ m)
    {ζ : Fin (m + 1) → ℝ} {η η₀ Cα : ℝ} (hη0 : 0 ≤ η) (hη_le : η ≤ η₀) (hCα0 : 0 ≤ Cα)
    (hζ_pos : ∀ r : Fin (m + 1), 0 ≤ ζ r) (hζ_le : ∀ r : Fin (m + 1), ζ r ≤ η)
    (htot_dom : (∑ i : Fin (2 * m + 1), mrPieceStrength ζ i) ∈ W.simpleDomain k uL)
    (hstep_dom : ∀ i : Fin (2 * m + 1),
      mrPieceStrength ζ i ∈ W.simpleDomain k (W.simpleCurve k uL (mrLeftParam ζ i)))
    {S : Set (EuclideanSpace ℝ (Fin N))}
    (hS : ∀ τ ∈ uIcc 0 (∑ i : Fin (2 * m + 1), mrPieceStrength ζ i), W.simpleCurve k uL τ ∈ S)
    {Mr Mq Mnl Lnl Lq Cs KA : ℝ} (hMr0 : 0 ≤ Mr) (hMq0 : 0 ≤ Mq) (hMnl0 : 0 ≤ Mnl)
    (hLnl0 : 0 ≤ Lnl) (hLq0 : 0 ≤ Lq) (hCs0 : 0 ≤ Cs) (hKA0 : 0 ≤ KA)
    (hMr : ∀ u ∈ S, ‖L.eigenvec k u‖ ≤ Mr)
    (hMq : ∀ u ∈ S, ‖fderiv ℝ L.conserved u (L.eigenvec k u)‖ ≤ Mq)
    (hMnl : ∀ u ∈ S, |L.charNonlinearity k u| ≤ Mnl)
    (hLnl : ∀ u ∈ S, ∀ v ∈ S, |L.charNonlinearity k u - L.charNonlinearity k v| ≤ Lnl * ‖u - v‖)
    (hLq : ∀ u ∈ S, ∀ v ∈ S,
      ‖fderiv ℝ L.conserved u (L.eigenvec k u) - fderiv ℝ L.conserved v (L.eigenvec k v)‖ ≤
        Lq * ‖u - v‖)
    {s : Fin (2 * m + 1) → ℝ}
    (hs : ∀ i : Fin (2 * m + 1),
      |s i - L.eigenval k (W.simpleCurve k uL (mrMidParam ζ i))| ≤ Cs * (mrPieceStrength ζ i) ^ 2)
    (A : Fin (2 * m + 1) → EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (hA : ∀ i : Fin (2 * m + 1), ‖A i‖ ≤ KA)
    {xInt tc tInt tSharp : ℝ} (hct : tc ≤ tInt) (ht : tInt < tSharp)
    (hα_le : (tInt - tc) / (tSharp - tInt) ≤ Cα * (m : ℝ) * η) (t : ℝ) :
    let ζTot := ∑ i : Fin (2 * m + 1), mrPieceStrength ζ i
    let lamBar := L.eigenval k (W.simpleCurve k uL (ζTot / 2))
    let sTilde := multiRarefactionSpeed s lamBar tc tInt tSharp
    let Kmr := KA * (Mnl * Mq * Cα + Mr * (Lnl * Mq + Mnl * Lq) / 4 +
      (1 + Cα * η₀) * Cs * Mq)
    (multiRarefactionResidual W k uL ζ sTilde A xInt tInt t).variation.real Set.univ ≤
      ζTot * Kmr * (m : ℝ) ^ 2 * η ^ 2 := by
  intro ζTot lamBar sTilde Kmr
  let α := (tInt - tc) / (tSharp - tInt)
  let C3 := Mr * (Lnl * Mq + Mnl * Lq) / 4
  have hmain := multiRarefaction_residual_bound W huL hζ_pos htot_dom hstep_dom hS
    hMr0 hMq0 hMnl0 hLnl0 hLq0 hCs0 hKA0 hMr hMq hMnl hLnl hLq hs A hA
    (xInt := xInt) hct ht t
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm2 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  have hm_le_sq : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  have hα0 : 0 ≤ α := div_nonneg (sub_nonneg.mpr hct) (sub_pos.mpr ht).le
  have hC30 : 0 ≤ C3 := by dsimp only [C3]; positivity
  have hoff_le : ∀ r : Fin m, mrMidOffset ζ r.succ ≤ (m : ℝ) * η := fun r ↦ by
    dsimp only [mrMidOffset]
    have hne : r.succ.val ≠ 0 := Nat.succ_ne_zero r.val
    simp only [hne, ↓reduceIte]
    have hsum_le : (∑ j : Fin m, if j.val + 1 < r.succ.val then ζ j.succ else 0) ≤
        ((m : ℝ) - 1) * η := by
      have hcard : (Finset.univ.filter fun j : Fin m ↦ j.val + 1 < r.succ.val).card ≤ m - 1 := by
        have hsub : (Finset.univ.filter fun j : Fin m ↦ j.val + 1 < r.succ.val) ⊆
            Finset.univ.erase ⟨m - 1, by omega⟩ := fun j hj ↦ by
          refine Finset.mem_erase.mpr ⟨fun heq ↦ ?_, Finset.mem_univ j⟩
          have h1 := (Finset.mem_filter.mp hj).2
          have h2 : j.val = m - 1 := congrArg Fin.val heq
          have hr := r.isLt; omega
        exact (Finset.card_le_card hsub).trans (by simp [Finset.card_erase_of_mem])
      calc (∑ j : Fin m, if j.val + 1 < r.succ.val then ζ j.succ else 0)
          = ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.val + 1 < r.succ.val), ζ j.succ :=
            (Finset.sum_filter _ _).symm
        _ ≤ ∑ _ ∈ Finset.univ.filter (fun j : Fin m ↦ j.val + 1 < r.succ.val), η :=
            Finset.sum_le_sum fun j _ ↦ hζ_le j.succ
        _ = ((Finset.univ.filter fun j : Fin m ↦ j.val + 1 < r.succ.val).card : ℝ) * η := by
            simp
        _ ≤ ((m - 1 : ℕ) : ℝ) * η := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hη0
        _ = ((m : ℝ) - 1) * η := by rw [Nat.cast_sub hm, Nat.cast_one]
    linarith [hζ_le 0, hζ_le r.succ]
  have hsum_half : 2 * ∑ r : Fin m, ζ r.succ ≤ ζTot := by
    have heq : ζTot = ζ 0 + 2 * ∑ r : Fin m, ζ r.succ := sum_mr_split ζ
    linarith [hζ_pos 0]
  have hterm1 : (2 * KA * Mnl * Mq) * α * (∑ r : Fin m, ζ r.succ * mrMidOffset ζ r.succ) ≤
      ζTot * (KA * Mnl * Mq * Cα) * (m : ℝ) ^ 2 * η ^ 2 := by
    have h1 : ∑ r : Fin m, ζ r.succ * mrMidOffset ζ r.succ ≤
        (∑ r : Fin m, ζ r.succ) * ((m : ℝ) * η) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (hoff_le r) (hζ_pos r.succ)
    have h2 : (2 * KA * Mnl * Mq) * α * (∑ r : Fin m, ζ r.succ * mrMidOffset ζ r.succ) ≤
        (KA * Mnl * Mq) * α * ((2 * ∑ r : Fin m, ζ r.succ) * ((m : ℝ) * η)) := by
      have hfac := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (2 * KA * Mnl * Mq) * α)
      linarith
    have h3 : (KA * Mnl * Mq) * α * ((2 * ∑ r : Fin m, ζ r.succ) * ((m : ℝ) * η)) ≤
        (KA * Mnl * Mq) * (Cα * (m : ℝ) * η) * (ζTot * ((m : ℝ) * η)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hα_le (by positivity))
        (mul_le_mul_of_nonneg_right hsum_half (by positivity))
        (mul_nonneg (mul_nonneg zero_le_two (Finset.sum_nonneg fun r _ ↦ hζ_pos r.succ))
          (by positivity))
        (by positivity)
    exact (h2.trans h3).trans_eq (by ring)
  have hterm2 : KA * (C3 + (1 + α) * Cs * Mq) * ∑ i : Fin (2 * m + 1), (mrPieceStrength ζ i) ^ 3 ≤
      ζTot * (KA * (C3 + (1 + Cα * η₀) * Cs * Mq)) * (m : ℝ) ^ 2 * η ^ 2 := by
    have hcube : ∑ i : Fin (2 * m + 1), (mrPieceStrength ζ i) ^ 3 ≤ ζTot * η ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hnn := hζ_pos ⟨Int.natAbs ((i.val : ℤ) - m), by omega⟩
      have hle := hζ_le ⟨Int.natAbs ((i.val : ℤ) - m), by omega⟩
      calc (mrPieceStrength ζ i) ^ 3 = mrPieceStrength ζ i * (mrPieceStrength ζ i) ^ 2 := by ring
        _ ≤ mrPieceStrength ζ i * η ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn hle 2) hnn
    have h1 : KA * (C3 + (1 + α) * Cs * Mq) * ∑ i : Fin (2 * m + 1), (mrPieceStrength ζ i) ^ 3 ≤
        ζTot * (KA * (C3 + Cs * Mq)) * η ^ 2 + ζTot * (KA * Cs * Mq) * (α * η ^ 2) := by
      have hm := mul_le_mul_of_nonneg_left hcube (by positivity : 0 ≤ KA * (C3 + (1 + α) * Cs * Mq))
      linarith
    have hζTot0 : 0 ≤ ζTot := Finset.sum_nonneg fun i _ ↦ hζ_pos _
    have h2a : ζTot * (KA * (C3 + Cs * Mq)) * η ^ 2 ≤
        ζTot * (KA * (C3 + Cs * Mq)) * (m : ℝ) ^ 2 * η ^ 2 := by
      have := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hm2 (by positivity : 0 ≤ ζTot * (KA * (C3 + Cs * Mq))))
        (sq_nonneg η)
      linarith
    have h2b : α * η ^ 2 ≤ Cα * η₀ * (m : ℝ) ^ 2 * η ^ 2 := by
      calc α * η ^ 2 ≤ (Cα * (m : ℝ) * η) * η ^ 2 := mul_le_mul_of_nonneg_right hα_le (sq_nonneg η)
        _ = Cα * η * (m : ℝ) * η ^ 2 := by ring
        _ ≤ Cα * η₀ * (m : ℝ) ^ 2 * η ^ 2 := by
            have h1' : Cα * η * (m : ℝ) ≤ Cα * η₀ * (m : ℝ) ^ 2 := by
              calc Cα * η * (m : ℝ) ≤ Cα * η₀ * (m : ℝ) :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη_le hCα0) (by linarith)
                _ ≤ Cα * η₀ * (m : ℝ) ^ 2 :=
                    mul_le_mul_of_nonneg_left hm_le_sq (mul_nonneg hCα0 (hη0.trans hη_le))
            exact mul_le_mul_of_nonneg_right h1' (sq_nonneg η)
    have h2b' : ζTot * (KA * Cs * Mq) * (α * η ^ 2) ≤
        ζTot * (KA * Cs * Mq) * (Cα * η₀ * (m : ℝ) ^ 2 * η ^ 2) :=
      mul_le_mul_of_nonneg_left h2b (by positivity)
    linarith
  exact hmain.trans ((add_le_add hterm1 hterm2).trans_eq (by dsimp only [Kmr, C3]; ring))

end MultiRarefactions

end Papers.arxiv_2411_09086
