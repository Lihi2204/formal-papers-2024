module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanqiu Mo, He Wang, "The distributed
   biased min-consensus protocol revisited: pre-specified finite time control strategies and
   small-gain based analysis", arXiv:2405.08599 (v1), https://arxiv.org/abs/2405.08599. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Analysis.ODE.NonautonomousFlow
public import Papers.arxiv_2405_08599.ParentLayers

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith

/-!
# Overestimated Initial States, Time Base Generator Gain, Solution Uniqueness, and Scalar TBG Decay

This module formalizes the standing overestimate initialization hypothesis, the time base generator
(TBG) axioms and polynomial witness, the periodic TBG gain, global existence and uniqueness of the
practical pre-specified finite-time (PPT) DBMC trajectory, and the exact scalar TBG decay identity
and shifted comparison inequality from Section III and Section III.A of Yuanqiu Mo and He Wang,
*"The distributed biased min-consensus protocol
revisited: pre-specified finite time control strategies and small-gain based analysis"*
(`arXiv:2405.08599v1`).

## Main declarations

- `Papers.arxiv_2405_08599.IsTBG`: axiomatic specification of a time base generator $\varepsilon$
  with settling time $T_s > 0$.
- `Papers.arxiv_2405_08599.tbgPoly`, `Papers.arxiv_2405_08599.tbgPoly4`,
  `Papers.arxiv_2405_08599.isTBG_tbgPoly`, `Papers.arxiv_2405_08599.isTBG_tbgPoly4`:
  explicit sextic polynomial TBG witness Eq. (7).
- `Papers.arxiv_2405_08599.tbgGain`, `Papers.arxiv_2405_08599.tbgGain_periodic`,
  `Papers.arxiv_2405_08599.tbgGain_nonneg`, `Papers.arxiv_2405_08599.continuous_tbgGain`,
  `Papers.arxiv_2405_08599.exists_bound_tbgGain`: periodic TBG feedback gain $\eta(t)$ of
  Eq. (6) and its continuity, nonnegativity, and boundedness (Remark 3).
- `Papers.arxiv_2405_08599.pptSol`, `Papers.arxiv_2405_08599.hasDerivAt_pptSol`,
  `Papers.arxiv_2405_08599.eq_pptSol_of_hasDerivAt`,
  `Papers.arxiv_2405_08599.eq_pptSol_of_hasDerivWithinAt_Ici`: global solution of the PPT DBMC
  protocol Eq. (5) and uniqueness on $\mathbb{R}$ and $[0, +\infty)$
  (Theorem 1).
- `Papers.arxiv_2405_08599.tbg_linear_ode_eq_on_Icc`,
  `Papers.arxiv_2405_08599.tbg_linear_ode_at_ts`,
  `Papers.arxiv_2405_08599.tbg_shifted_comparison_on_Icc`,
  `Papers.arxiv_2405_08599.tbg_shifted_comparison_at_succ`: exact closed-form solution on
  $[0, T_s]$ and shifted comparison decay on $[k T_s, (k + 1) T_s]$ (Lemma 1, Eq. (8)).

## Source correspondence

Corresponds to `manuscript.tex`:
- Practical pre-specified finite-time (PPT) DBMC protocol Eq. (5):
  lines 449–455.
- Periodic TBG gain Eq. (6) and TBG properties: lines 456–466.
- Polynomial TBG witness Eq. (7): lines 467–473.
- Remark 3: lines 474–476.
- Theorem 1 and appendix proof: lines 478–480, 926–936.
- Lemma 1, Eq. (8), and appendix proof:
  lines 484–490, 938–943.
-/

public section

namespace Papers.arxiv_2405_08599

open Filter Set Topology

section TimeBaseGenerator

/-- Time base generator (TBG) specification: `ε : ℝ → ℝ` with settling time
`T_s > 0` is `C¹` on `[0, +∞)`, `C²` on `(0, +∞)`, non-decreasing on `[0, +∞)` from `ε 0 = 0` to
`ε T_s = 1`, has zero derivatives at `0` (from the right) and `T_s`, and equals `1` on
`(T_s, +∞)`. -/
def IsTBG (ε : ℝ → ℝ) (T_s : ℝ) : Prop :=
  0 < T_s ∧ ContDiffOn ℝ 1 ε (Ici 0) ∧ ContDiffOn ℝ 2 ε (Ioi 0) ∧
    MonotoneOn ε (Ici 0) ∧ ε 0 = 0 ∧ ε T_s = 1 ∧
    HasDerivWithinAt ε 0 (Ici 0) 0 ∧ HasDerivAt ε 0 T_s ∧ ∀ t > T_s, ε t = 1

lemma isTBG_def (ε : ℝ → ℝ) (T_s : ℝ) :
    IsTBG ε T_s =
      (0 < T_s ∧ ContDiffOn ℝ 1 ε (Ici 0) ∧ ContDiffOn ℝ 2 ε (Ioi 0) ∧
        MonotoneOn ε (Ici 0) ∧ ε 0 = 0 ∧ ε T_s = 1 ∧
        HasDerivWithinAt ε 0 (Ici 0) 0 ∧ HasDerivAt ε 0 T_s ∧ ∀ t > T_s, ε t = 1) := by rfl

@[grind =]
lemma isTBG_iff (ε : ℝ → ℝ) (T_s : ℝ) :
    IsTBG ε T_s ↔
      0 < T_s ∧ ContDiffOn ℝ 1 ε (Ici 0) ∧ ContDiffOn ℝ 2 ε (Ioi 0) ∧
        MonotoneOn ε (Ici 0) ∧ ε 0 = 0 ∧ ε T_s = 1 ∧
        HasDerivWithinAt ε 0 (Ici 0) 0 ∧ HasDerivAt ε 0 T_s ∧ ∀ t > T_s, ε t = 1 := by
  exact Iff.rfl

lemma IsTBG.ts_pos {ε : ℝ → ℝ} {T_s : ℝ} (hε : IsTBG ε T_s) : 0 < T_s := hε.1

lemma IsTBG.contDiffOn_one {ε : ℝ → ℝ} {T_s : ℝ} (hε : IsTBG ε T_s) :
    ContDiffOn ℝ 1 ε (Ici 0) := hε.2.1

lemma IsTBG.contDiffOn_two {ε : ℝ → ℝ} {T_s : ℝ} (hε : IsTBG ε T_s) :
    ContDiffOn ℝ 2 ε (Ioi 0) := hε.2.2.1

lemma IsTBG.monotoneOn {ε : ℝ → ℝ} {T_s : ℝ} (hε : IsTBG ε T_s) :
    MonotoneOn ε (Ici 0) := hε.2.2.2.1

lemma IsTBG.zero {ε : ℝ → ℝ} {T_s : ℝ} (hε : IsTBG ε T_s) : ε 0 = 0 := hε.2.2.2.2.1

lemma IsTBG.at_ts {ε : ℝ → ℝ} {T_s : ℝ} (hε : IsTBG ε T_s) : ε T_s = 1 := hε.2.2.2.2.2.1

lemma IsTBG.hasDerivWithinAt_zero {ε : ℝ → ℝ} {T_s : ℝ} (hε : IsTBG ε T_s) :
    HasDerivWithinAt ε 0 (Ici 0) 0 := hε.2.2.2.2.2.2.1

lemma IsTBG.hasDerivAt_ts {ε : ℝ → ℝ} {T_s : ℝ} (hε : IsTBG ε T_s) :
    HasDerivAt ε 0 T_s := hε.2.2.2.2.2.2.2.1

lemma IsTBG.eq_one_of_gt {ε : ℝ → ℝ} {T_s : ℝ} (hε : IsTBG ε T_s) {t : ℝ} (ht : T_s < t) :
    ε t = 1 := hε.2.2.2.2.2.2.2.2 t ht

/-- A TBG `ε` is continuous on `[0, +∞)`. -/
theorem IsTBG.continuousOn {ε : ℝ → ℝ} {T_s : ℝ} (hε : IsTBG ε T_s) :
    ContinuousOn ε (Ici 0) :=
  hε.contDiffOn_one.continuousOn

/-- A TBG `ε` equals `1` for every `t ≥ T_s`. -/
theorem IsTBG.eq_one_of_ge {ε : ℝ → ℝ} {T_s : ℝ} (hε : IsTBG ε T_s) {t : ℝ} (ht : T_s ≤ t) :
    ε t = 1 := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · exact hε.at_ts
  · exact hε.eq_one_of_gt hlt

/-- A TBG `ε` is nonnegative on `[0, +∞)`. -/
theorem IsTBG.nonneg_of_mem_Ici {ε : ℝ → ℝ} {T_s : ℝ} (hε : IsTBG ε T_s) {t : ℝ} (ht : t ∈ Ici 0) :
    0 ≤ ε t := by
  rw [← hε.zero]
  exact hε.monotoneOn self_mem_Ici ht ht

/-- A TBG `ε` is bounded above by `1` on `[0, +∞)`. -/
theorem IsTBG.le_one_of_mem_Ici {ε : ℝ → ℝ} {T_s : ℝ} (hε : IsTBG ε T_s) {t : ℝ} (ht : t ∈ Ici 0) :
    ε t ≤ 1 := by
  rcases le_total t T_s with hle | hge
  · rw [← hε.at_ts]
    exact hε.monotoneOn ht hε.ts_pos.le hle
  · exact (hε.eq_one_of_ge hge).le

/-- The right-hand derivative `derivWithin ε (Ici 0) 0` vanishes for any TBG `ε`. -/
theorem IsTBG.derivWithin_zero {ε : ℝ → ℝ} {T_s : ℝ} (hε : IsTBG ε T_s) :
    derivWithin ε (Ici 0) 0 = 0 :=
  hε.hasDerivWithinAt_zero.derivWithin (uniqueDiffWithinAt_Ici 0)

/-- The within-`[0, +∞)` derivative `derivWithin ε (Ici 0) T_s` vanishes at `T_s`. -/
theorem IsTBG.derivWithin_ts {ε : ℝ → ℝ} {T_s : ℝ} (hε : IsTBG ε T_s) :
    derivWithin ε (Ici 0) T_s = 0 := by
  rw [derivWithin_of_mem_nhds (Ici_mem_nhds hε.ts_pos)]
  exact hε.hasDerivAt_ts.deriv

/-- The within-`[0, +∞)` derivative `derivWithin ε (Ici 0)` is continuous on `[0, +∞)`. -/
theorem IsTBG.continuousOn_derivWithin {ε : ℝ → ℝ} {T_s : ℝ} (hε : IsTBG ε T_s) :
    ContinuousOn (derivWithin ε (Ici 0)) (Ici 0) :=
  hε.contDiffOn_one.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl

/-- Since `ε` is monotone on `[0, +∞)`, its derivative `derivWithin ε (Ici 0)` is nonnegative on
`[0, +∞)`. -/
theorem IsTBG.derivWithin_nonneg {ε : ℝ → ℝ} {T_s : ℝ} (hε : IsTBG ε T_s) {t : ℝ} (ht : t ∈ Ici 0) :
    0 ≤ derivWithin ε (Ici 0) t := by
  have hd : HasDerivWithinAt ε (derivWithin ε (Ici 0) t) (Ici 0) t :=
    (hε.contDiffOn_one.differentiableOn (by simp) t ht).hasDerivWithinAt
  have hslope : Tendsto (slope ε t) (𝓝[>] t) (𝓝 (derivWithin ε (Ici 0) t)) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono t fun s (hs : t < s) ↦ ⟨ht.trans hs.le, hs.ne'⟩)
  exact ge_of_tendsto hslope <| eventually_nhdsWithin_of_forall fun s (hs : t < s) ↦ by
    rw [slope_def_field]
    exact div_nonneg (sub_nonneg.mpr (hε.monotoneOn ht (ht.trans hs.le) hs.le))
      (sub_nonneg.mpr hs.le)

/-- The within-`[0, +∞)` derivative of a TBG `ε` is bounded on `[0, T_s]`. -/
theorem IsTBG.bounded_derivWithin {ε : ℝ → ℝ} {T_s : ℝ} (hε : IsTBG ε T_s) :
    ∃ M ≥ 0, ∀ τ ∈ Icc 0 T_s, derivWithin ε (Ici 0) τ ≤ M := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hε.continuousOn_derivWithin.mono Icc_subset_Ici_self)
  refine ⟨max C 0, le_max_right C 0, fun τ hτ ↦ ?_⟩
  have hle : derivWithin ε (Ici 0) τ ≤ C := by
    simpa [Real.norm_eq_abs] using (le_abs_self _).trans (hC τ hτ)
  exact hle.trans (le_max_left C 0)

/-- Sextic polynomial time base generator witness with settling time `T_s`, generalizing Eq. (7). -/
noncomputable def tbgPoly (T_s t : ℝ) : ℝ :=
  if t ≤ 0 then 0
  else if t ≤ T_s then
    10 * (t / T_s) ^ 6 - 24 * (t / T_s) ^ 5 + 15 * (t / T_s) ^ 4
  else 1

lemma tbgPoly_def (T_s t : ℝ) :
    tbgPoly T_s t =
      if t ≤ 0 then 0
      else if t ≤ T_s then
        10 * (t / T_s) ^ 6 - 24 * (t / T_s) ^ 5 + 15 * (t / T_s) ^ 4
      else 1 := by rfl

lemma tbgPoly_of_le_zero (T_s : ℝ) {t : ℝ} (ht : t ≤ 0) : tbgPoly T_s t = 0 := by
  simp [tbgPoly, ht]

lemma tbgPoly_of_mem_Icc {T_s t : ℝ} (ht : t ∈ Icc 0 T_s) :
    tbgPoly T_s t = 10 * (t / T_s) ^ 6 - 24 * (t / T_s) ^ 5 + 15 * (t / T_s) ^ 4 := by
  rcases eq_or_lt_of_le ht.1 with rfl | hpos
  · simp [tbgPoly]
  · simp [tbgPoly, not_le_of_gt hpos, ht.2]

lemma tbgPoly_of_ge {T_s t : ℝ} (hT : 0 < T_s) (ht : T_s ≤ t) : tbgPoly T_s t = 1 := by
  rcases eq_or_lt_of_le ht with rfl | hgt
  · rw [tbgPoly_of_mem_Icc ⟨hT.le, le_rfl⟩, div_self hT.ne']
    norm_num
  · have hpos : ¬ (t ≤ 0) := by linarith
    have hnot : ¬ (t ≤ T_s) := not_le_of_gt hgt
    simp [tbgPoly, hpos, hnot]

private noncomputable def tbgPolyDeriv (T_s t : ℝ) : ℝ :=
  if t ≤ 0 then 0
  else if t ≤ T_s then
    (60 * (t / T_s) ^ 5 - 120 * (t / T_s) ^ 4 + 60 * (t / T_s) ^ 3) / T_s
  else 0

private noncomputable def tbgPolySecondDeriv (T_s t : ℝ) : ℝ :=
  if t ≤ 0 then 0
  else if t ≤ T_s then
    (300 * (t / T_s) ^ 4 - 480 * (t / T_s) ^ 3 + 180 * (t / T_s) ^ 2) / T_s ^ 2
  else 0

private lemma hasDerivAt_tbgPoly_inner {T_s : ℝ} (hT : 0 < T_s) (t : ℝ) :
    HasDerivAt (fun s ↦ 10 * (s / T_s) ^ 6 - 24 * (s / T_s) ^ 5 + 15 * (s / T_s) ^ 4)
      ((60 * (t / T_s) ^ 5 - 120 * (t / T_s) ^ 4 + 60 * (t / T_s) ^ 3) / T_s) t := by
  have hd : HasDerivAt (fun s : ℝ ↦ s / T_s) (1 / T_s) t :=
    (hasDerivAt_id t).div_const T_s
  have h6 : HasDerivAt (fun s ↦ 10 * (s / T_s) ^ 6)
      (10 * (6 * (t / T_s) ^ 5 * (1 / T_s))) t :=
    ((hd.pow 6).const_mul 10).congr_deriv (by ring)
  have h5 : HasDerivAt (fun s ↦ 24 * (s / T_s) ^ 5)
      (24 * (5 * (t / T_s) ^ 4 * (1 / T_s))) t :=
    ((hd.pow 5).const_mul 24).congr_deriv (by ring)
  have h4 : HasDerivAt (fun s ↦ 15 * (s / T_s) ^ 4)
      (15 * (4 * (t / T_s) ^ 3 * (1 / T_s))) t :=
    ((hd.pow 4).const_mul 15).congr_deriv (by ring)
  exact ((h6.sub h5).add h4).congr_deriv (by field_simp [hT.ne']; ring)

private lemma hasDerivAt_tbgPolyDeriv_inner {T_s : ℝ} (hT : 0 < T_s) (t : ℝ) :
    HasDerivAt (fun s ↦ (60 * (s / T_s) ^ 5 - 120 * (s / T_s) ^ 4 + 60 * (s / T_s) ^ 3) / T_s)
      ((300 * (t / T_s) ^ 4 - 480 * (t / T_s) ^ 3 + 180 * (t / T_s) ^ 2) / T_s ^ 2) t := by
  have hd : HasDerivAt (fun s : ℝ ↦ s / T_s) (1 / T_s) t :=
    (hasDerivAt_id t).div_const T_s
  have h5 : HasDerivAt (fun s ↦ 60 * (s / T_s) ^ 5)
      (60 * (5 * (t / T_s) ^ 4 * (1 / T_s))) t :=
    ((hd.pow 5).const_mul 60).congr_deriv (by ring)
  have h4 : HasDerivAt (fun s ↦ 120 * (s / T_s) ^ 4)
      (120 * (4 * (t / T_s) ^ 3 * (1 / T_s))) t :=
    ((hd.pow 4).const_mul 120).congr_deriv (by ring)
  have h3 : HasDerivAt (fun s ↦ 60 * (s / T_s) ^ 3)
      (60 * (3 * (t / T_s) ^ 2 * (1 / T_s))) t :=
    ((hd.pow 3).const_mul 60).congr_deriv (by ring)
  exact (((h5.sub h4).add h3).div_const T_s).congr_deriv (by field_simp [hT.ne']; ring)

private lemma hasDerivAt_piecewise_two_knots {f f₀ f₁ f₂ f' f'₀ f'₁ f'₂ : ℝ → ℝ} {a b : ℝ}
    (hab : a < b)
    (hf₀ : ∀ t ≤ a, f t = f₀ t) (hf₁ : ∀ t ∈ Icc a b, f t = f₁ t)
    (hf₂ : ∀ t ≥ b, f t = f₂ t)
    (hf'₀ : ∀ t ≤ a, f' t = f'₀ t) (hf'₁ : ∀ t ∈ Icc a b, f' t = f'₁ t)
    (hf'₂ : ∀ t ≥ b, f' t = f'₂ t)
    (hd₀ : ∀ t, HasDerivAt f₀ (f'₀ t) t) (hd₁ : ∀ t, HasDerivAt f₁ (f'₁ t) t)
    (hd₂ : ∀ t, HasDerivAt f₂ (f'₂ t) t)
    (hfa : f₀ a = f₁ a) (hfb : f₁ b = f₂ b)
    (hf'a : f'₀ a = f'₁ a) (hf'b : f'₁ b = f'₂ b) (t : ℝ) :
    HasDerivAt f (f' t) t := by
  rcases lt_trichotomy t a with hta | rfl | hat
  · rw [hf'₀ t hta.le]
    exact (hd₀ t).congr_of_eventuallyEq <|
      Filter.mem_of_superset (Iio_mem_nhds hta) fun s hs ↦ hf₀ s (le_of_lt hs)
  · rw [hf'₀ t le_rfl, ← hasDerivWithinAt_univ, ← Iic_union_Ici (a := t)]
    refine HasDerivWithinAt.union ?_ ?_
    · exact (hd₀ t).hasDerivWithinAt.congr (fun s hs ↦ hf₀ s hs) (hf₀ t le_rfl)
    · rw [hf'a]
      exact (hd₁ t).hasDerivWithinAt.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (Icc_mem_nhdsGE hab) fun s hs ↦ hf₁ s hs)
        ((hf₀ t le_rfl).trans hfa)
  · rcases lt_trichotomy t b with htb | rfl | hbt
    · rw [hf'₁ t ⟨hat.le, htb.le⟩]
      exact (hd₁ t).congr_of_eventuallyEq <|
        Filter.mem_of_superset (Ioo_mem_nhds hat htb) fun s hs ↦ hf₁ s ⟨hs.1.le, hs.2.le⟩
    · rw [hf'₂ t le_rfl, ← hasDerivWithinAt_univ, ← Iic_union_Ici (a := t)]
      refine HasDerivWithinAt.union ?_ ?_
      · rw [← hf'b]
        exact (hd₁ t).hasDerivWithinAt.congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (Icc_mem_nhdsLE hab) fun s hs ↦ hf₁ s hs)
          ((hf₂ t le_rfl).trans hfb.symm)
      · exact (hd₂ t).hasDerivWithinAt.congr (fun s hs ↦ hf₂ s hs) (hf₂ t le_rfl)
    · rw [hf'₂ t hbt.le]
      exact (hd₂ t).congr_of_eventuallyEq <|
        Filter.mem_of_superset (Ioi_mem_nhds hbt) fun s hs ↦ hf₂ s (le_of_lt hs)

private lemma hasDerivAt_tbgPoly {T_s : ℝ} (hT : 0 < T_s) (t : ℝ) :
    HasDerivAt (tbgPoly T_s) (tbgPolyDeriv T_s t) t := by
  refine hasDerivAt_piecewise_two_knots hT
    (fun s hs ↦ tbgPoly_of_le_zero T_s hs) (fun s hs ↦ tbgPoly_of_mem_Icc hs)
    (fun s hs ↦ tbgPoly_of_ge hT hs)
    (fun s hs ↦ by simp [tbgPolyDeriv, hs])
    (fun s hs ↦ by
      rcases eq_or_lt_of_le hs.1 with rfl | hpos
      · simp [tbgPolyDeriv]
      · simp [tbgPolyDeriv, not_le_of_gt hpos, hs.2])
    (fun s hs ↦ by
      rcases eq_or_lt_of_le hs with rfl | hgt
      · simp only [tbgPolyDeriv, not_le_of_gt hT, le_rfl, ↓reduceIte, div_self hT.ne']
        norm_num
      · have hpos : ¬ (s ≤ 0) := by linarith
        have hnot : ¬ (s ≤ T_s) := not_le_of_gt hgt
        simp [tbgPolyDeriv, hpos, hnot])
    (fun s ↦ hasDerivAt_const s 0) (hasDerivAt_tbgPoly_inner hT) (fun s ↦ hasDerivAt_const s 1)
    (by simp) (by rw [div_self hT.ne']; norm_num)
    (by simp) (by rw [div_self hT.ne']; norm_num) t

private lemma hasDerivAt_tbgPolyDeriv {T_s : ℝ} (hT : 0 < T_s) (t : ℝ) :
    HasDerivAt (tbgPolyDeriv T_s) (tbgPolySecondDeriv T_s t) t := by
  refine hasDerivAt_piecewise_two_knots hT
    (fun s hs ↦ by simp [tbgPolyDeriv, hs])
    (fun s hs ↦ by
      rcases eq_or_lt_of_le hs.1 with rfl | hpos
      · simp [tbgPolyDeriv]
      · simp [tbgPolyDeriv, not_le_of_gt hpos, hs.2])
    (fun s hs ↦ by
      rcases eq_or_lt_of_le hs with rfl | hgt
      · simp only [tbgPolyDeriv, not_le_of_gt hT, le_rfl, ↓reduceIte, div_self hT.ne']
        norm_num
      · have hpos : ¬ (s ≤ 0) := by linarith
        have hnot : ¬ (s ≤ T_s) := not_le_of_gt hgt
        simp [tbgPolyDeriv, hpos, hnot])
    (fun s hs ↦ by simp [tbgPolySecondDeriv, hs])
    (fun s hs ↦ by
      rcases eq_or_lt_of_le hs.1 with rfl | hpos
      · simp [tbgPolySecondDeriv]
      · simp [tbgPolySecondDeriv, not_le_of_gt hpos, hs.2])
    (fun s hs ↦ by
      rcases eq_or_lt_of_le hs with rfl | hgt
      · simp only [tbgPolySecondDeriv, not_le_of_gt hT, le_rfl, ↓reduceIte, div_self hT.ne']
        norm_num
      · have hpos : ¬ (s ≤ 0) := by linarith
        have hnot : ¬ (s ≤ T_s) := not_le_of_gt hgt
        simp [tbgPolySecondDeriv, hpos, hnot])
    (fun s ↦ hasDerivAt_const s 0) (hasDerivAt_tbgPolyDeriv_inner hT) (fun s ↦ hasDerivAt_const s 0)
    (by simp) (by rw [div_self hT.ne']; norm_num)
    (by simp) (by rw [div_self hT.ne']; norm_num) t

private lemma continuous_tbgPolySecondDeriv {T_s : ℝ} (hT : 0 < T_s) :
    Continuous (tbgPolySecondDeriv T_s) := by
  unfold tbgPolySecondDeriv
  refine Continuous.if_le continuous_const
    (Continuous.if_le (by fun_prop) continuous_const continuous_id continuous_const ?_)
    continuous_id continuous_const ?_
  · intro t ht
    rw [ht, div_self hT.ne']
    norm_num
  · intro t ht
    rw [ht]
    simp [hT.le]

/-- The polynomial witness `tbgPoly T_s` is a valid time base generator for every `T_s > 0`
(Eq. (7)). -/
theorem isTBG_tbgPoly {T_s : ℝ} (hT : 0 < T_s) : IsTBG (tbgPoly T_s) T_s := by
  have hd1 : ∀ t, HasDerivAt (tbgPoly T_s) (tbgPolyDeriv T_s t) t := hasDerivAt_tbgPoly hT
  have hd2 : ∀ t, HasDerivAt (tbgPolyDeriv T_s) (tbgPolySecondDeriv T_s t) t :=
    hasDerivAt_tbgPolyDeriv hT
  have hderiv1 : deriv (tbgPoly T_s) = tbgPolyDeriv T_s := funext fun t ↦ (hd1 t).deriv
  have hderiv2 : deriv (tbgPolyDeriv T_s) = tbgPolySecondDeriv T_s :=
    funext fun t ↦ (hd2 t).deriv
  have hc1' : ContDiff ℝ 1 (tbgPolyDeriv T_s) := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 by rfl, contDiff_succ_iff_deriv]
    exact ⟨fun t ↦ (hd2 t).differentiableAt, fun h ↦ by simp at h,
      by rw [hderiv2]; exact contDiff_zero.mpr (continuous_tbgPolySecondDeriv hT)⟩
  have hc2 : ContDiff ℝ 2 (tbgPoly T_s) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by rfl, contDiff_succ_iff_deriv]
    exact ⟨fun t ↦ (hd1 t).differentiableAt, fun h ↦ by simp at h, by rw [hderiv1]; exact hc1'⟩
  have hmono : Monotone (tbgPoly T_s) := by
    refine monotone_of_deriv_nonneg (fun t ↦ (hd1 t).differentiableAt) fun t ↦ ?_
    rw [(hd1 t).deriv]
    unfold tbgPolyDeriv
    split_ifs with h1 h2
    · exact le_rfl
    · have ht0 : 0 ≤ t := le_of_not_ge h1
      have hfac : 60 * (t / T_s) ^ 5 - 120 * (t / T_s) ^ 4 + 60 * (t / T_s) ^ 3 =
          60 * (t / T_s) ^ 3 * (t / T_s - 1) ^ 2 := by ring
      rw [hfac]
      exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (div_nonneg ht0 hT.le) 3))
        (sq_nonneg _)) hT.le
    · exact le_rfl
  refine ⟨hT, (hc2.of_le (by norm_num)).contDiffOn, hc2.contDiffOn, hmono.monotoneOn _,
    tbgPoly_of_le_zero T_s le_rfl, tbgPoly_of_ge hT le_rfl,
    (hd1 0).hasDerivWithinAt.congr_deriv (by simp [tbgPolyDeriv]),
    (hd1 T_s).congr_deriv (by
      simp only [tbgPolyDeriv, not_le_of_gt hT, le_rfl, ↓reduceIte, div_self hT.ne']
      norm_num),
    fun t ht ↦ tbgPoly_of_ge hT ht.le⟩

/-- Concrete polynomial TBG witness with settling time `T_s = 4` matching Eq. (7). -/
noncomputable def tbgPoly4 (t : ℝ) : ℝ := tbgPoly 4 t

lemma tbgPoly4_def (t : ℝ) : tbgPoly4 t = tbgPoly 4 t := by rfl

lemma tbgPoly4_eq_of_mem_Icc {t : ℝ} (ht : t ∈ Icc 0 4) :
    tbgPoly4 t = 10 / 4 ^ 6 * t ^ 6 - 24 / 4 ^ 5 * t ^ 5 + 15 / 4 ^ 4 * t ^ 4 := by
  rw [tbgPoly4_def, tbgPoly_of_mem_Icc ht]
  ring

theorem isTBG_tbgPoly4 : IsTBG tbgPoly4 4 :=
  isTBG_tbgPoly (by norm_num)

end TimeBaseGenerator

section TBGGain

/-- Periodic time base generator (TBG) feedback gain $\eta(t)$ defined in Eq. (6): on each
period $[k T_s, (k + 1) T_s)$ ($k \in \mathbb{N}$),
$\eta(t) = \dot{\varepsilon}(t - k T_s) / (1 - \varepsilon(t - k T_s) + \delta)$ (and `0` for
`t < 0`). -/
noncomputable def tbgGain (ε : ℝ → ℝ) (T_s δ t : ℝ) : ℝ :=
  if t < 0 then 0
  else
    let k := Nat.floor (t / T_s)
    derivWithin ε (Ici 0) (t - (k : ℝ) * T_s) / (1 - ε (t - (k : ℝ) * T_s) + δ)

lemma tbgGain_def (ε : ℝ → ℝ) (T_s δ t : ℝ) :
    tbgGain ε T_s δ t =
      if t < 0 then 0
      else
        let k := Nat.floor (t / T_s)
        derivWithin ε (Ici 0) (t - (k : ℝ) * T_s) / (1 - ε (t - (k : ℝ) * T_s) + δ) := by rfl

lemma tbgGain_of_lt_zero (ε : ℝ → ℝ) (T_s δ : ℝ) {t : ℝ} (ht : t < 0) :
    tbgGain ε T_s δ t = 0 := by
  simp [tbgGain, ht]

/-- Formula for `tbgGain` on the `k`-th half-open period `[k * T_s, (k + 1) * T_s)` (Eq. (6)). -/
theorem tbgGain_eq_of_mem_Ico (ε : ℝ → ℝ) {T_s : ℝ} (hT : 0 < T_s) (δ : ℝ) (k : ℕ) {t : ℝ}
    (ht : t ∈ Ico ((k : ℝ) * T_s) (((k : ℝ) + 1) * T_s)) :
    tbgGain ε T_s δ t =
      derivWithin ε (Ici 0) (t - (k : ℝ) * T_s) / (1 - ε (t - (k : ℝ) * T_s) + δ) := by
  have ht0 : 0 ≤ t := (mul_nonneg (Nat.cast_nonneg k) hT.le).trans ht.1
  have hk_floor : Nat.floor (t / T_s) = k :=
    (Nat.floor_eq_iff (div_nonneg ht0 hT.le)).mpr
      ⟨(le_div_iff₀ hT).mpr ht.1, (div_lt_iff₀ hT).mpr ht.2⟩
  simp [tbgGain, not_lt_of_ge ht0, hk_floor]

/-- At every period boundary `t = k * T_s` (`k : ℕ`), `tbgGain` vanishes. -/
theorem tbgGain_at_mul {ε : ℝ → ℝ} {T_s : ℝ} (hε : IsTBG ε T_s) (δ : ℝ) (k : ℕ) :
    tbgGain ε T_s δ ((k : ℝ) * T_s) = 0 := by
  have hmem : (k : ℝ) * T_s ∈ Ico ((k : ℝ) * T_s) (((k : ℝ) + 1) * T_s) :=
    ⟨le_rfl, by nlinarith [hε.ts_pos]⟩
  rw [tbgGain_eq_of_mem_Ico ε hε.ts_pos δ k hmem, sub_self, hε.derivWithin_zero, zero_div]

/-- `tbgGain` agrees with the `k`-th period expression across the closed interval
`[k * T_s, (k + 1) * T_s]`. -/
theorem tbgGain_eq_on_Icc {ε : ℝ → ℝ} {T_s : ℝ} (hε : IsTBG ε T_s) (δ : ℝ) (k : ℕ) :
    EqOn (tbgGain ε T_s δ)
      (fun t ↦ derivWithin ε (Ici 0) (t - (k : ℝ) * T_s) / (1 - ε (t - (k : ℝ) * T_s) + δ))
      (Icc ((k : ℝ) * T_s) (((k : ℝ) + 1) * T_s)) := by
  intro t ht
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · have hcast : (((k : ℝ) + 1) * T_s) = ((k + 1 : ℕ) : ℝ) * T_s := by push_cast; ring
    have hdiff : ((k : ℝ) + 1) * T_s - (k : ℝ) * T_s = T_s := by ring
    dsimp only
    rw [hcast, tbgGain_at_mul hε δ (k + 1), ← hcast, hdiff, hε.derivWithin_ts, zero_div]
  · exact tbgGain_eq_of_mem_Ico ε hε.ts_pos δ k ⟨ht.1, hlt⟩

/-- `T_s`-periodicity of `tbgGain` on `[0, +∞)`. -/
theorem tbgGain_periodic (ε : ℝ → ℝ) {T_s : ℝ} (hT : 0 < T_s) (δ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    tbgGain ε T_s δ (t + T_s) = tbgGain ε T_s δ t := by
  set k : ℕ := Nat.floor (t / T_s)
  have hk_le : (k : ℝ) * T_s ≤ t := (le_div_iff₀ hT).mp (Nat.floor_le (div_nonneg ht hT.le))
  have hk_lt : t < ((k : ℝ) + 1) * T_s := (div_lt_iff₀ hT).mp (Nat.lt_floor_add_one (t / T_s))
  have ht1 : t ∈ Ico ((k : ℝ) * T_s) (((k : ℝ) + 1) * T_s) := ⟨hk_le, hk_lt⟩
  have ht2 : t + T_s ∈ Ico (((k + 1 : ℕ) : ℝ) * T_s) ((((k + 1 : ℕ) : ℝ) + 1) * T_s) := by
    push_cast
    exact ⟨by linarith, by linarith⟩
  rw [tbgGain_eq_of_mem_Ico ε hT δ (k + 1) ht2, tbgGain_eq_of_mem_Ico ε hT δ k ht1]
  have hdiff : t + T_s - ((k + 1 : ℕ) : ℝ) * T_s = t - (k : ℝ) * T_s := by push_cast; ring
  rw [hdiff]

/-- Nonnegativity of `tbgGain` on `ℝ` for any TBG `ε` and `δ > 0` (Remark 3). -/
theorem tbgGain_nonneg {ε : ℝ → ℝ} {T_s δ : ℝ} (hε : IsTBG ε T_s) (hδ : 0 < δ) (t : ℝ) :
    0 ≤ tbgGain ε T_s δ t := by
  rcases lt_or_ge t 0 with hlt | hge
  · rw [tbgGain_of_lt_zero ε T_s δ hlt]
  · set k : ℕ := Nat.floor (t / T_s)
    have hτ : 0 ≤ t - (k : ℝ) * T_s :=
      sub_nonneg.mpr ((le_div_iff₀ hε.ts_pos).mp (Nat.floor_le (div_nonneg hge hε.ts_pos.le)))
    have hnum : 0 ≤ derivWithin ε (Ici 0) (t - (k : ℝ) * T_s) := hε.derivWithin_nonneg hτ
    have hden : 0 < 1 - ε (t - (k : ℝ) * T_s) + δ := by
      linarith [hε.le_one_of_mem_Ici hτ]
    simp only [tbgGain, not_lt_of_ge hge]
    exact div_nonneg hnum hden.le

private lemma continuousOn_tbgGain_Icc {ε : ℝ → ℝ} {T_s δ : ℝ} (hε : IsTBG ε T_s) (hδ : 0 < δ)
    (k : ℕ) :
    ContinuousOn (tbgGain ε T_s δ) (Icc ((k : ℝ) * T_s) (((k : ℝ) + 1) * T_s)) := by
  refine ContinuousOn.congr ?_ (tbgGain_eq_on_Icc hε δ k)
  have hshift : MapsTo (fun t ↦ t - (k : ℝ) * T_s)
      (Icc ((k : ℝ) * T_s) (((k : ℝ) + 1) * T_s)) (Ici 0) :=
    fun t ht ↦ sub_nonneg.mpr ht.1
  have hnum : ContinuousOn (fun t ↦ derivWithin ε (Ici 0) (t - (k : ℝ) * T_s))
      (Icc ((k : ℝ) * T_s) (((k : ℝ) + 1) * T_s)) :=
    hε.continuousOn_derivWithin.comp (continuousOn_id.sub continuousOn_const) hshift
  have hden : ContinuousOn (fun t ↦ 1 - ε (t - (k : ℝ) * T_s) + δ)
      (Icc ((k : ℝ) * T_s) (((k : ℝ) + 1) * T_s)) :=
    (continuousOn_const.sub
      (hε.continuousOn.comp (continuousOn_id.sub continuousOn_const) hshift)).add
      continuousOn_const
  refine hnum.div hden fun t ht ↦ ?_
  have hle : ε (t - (k : ℝ) * T_s) ≤ 1 := hε.le_one_of_mem_Ici (hshift ht)
  linarith

/-- Continuity of `tbgGain ε T_s δ` on `ℝ` for any TBG `ε` and `δ > 0` (Remark 3). -/
theorem continuous_tbgGain {ε : ℝ → ℝ} {T_s δ : ℝ} (hε : IsTBG ε T_s) (hδ : 0 < δ) :
    Continuous (tbgGain ε T_s δ) := by
  rw [continuous_iff_continuousAt]
  intro t
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · exact continuousAt_const.congr <|
      Filter.mem_of_superset (Iio_mem_nhds hlt) fun s hs ↦ (tbgGain_of_lt_zero ε T_s δ hs).symm
  · refine continuousAt_iff_continuous_left'_right'.mpr ⟨?_, ?_⟩
    · have heq0 : tbgGain ε T_s δ 0 = 0 := by simpa using tbgGain_at_mul hε δ 0
      rw [ContinuousWithinAt, heq0]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : s < 0)
      exact (tbgGain_of_lt_zero ε T_s δ hs).symm
    · have hc0 := continuousOn_tbgGain_Icc hε hδ 0
      rw [Nat.cast_zero, zero_mul, zero_add, one_mul] at hc0
      exact (hc0 0 ⟨le_rfl, hε.ts_pos.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT hε.ts_pos)
  · set k : ℕ := Nat.floor (t / T_s)
    have hk_le : (k : ℝ) * T_s ≤ t :=
      (le_div_iff₀ hε.ts_pos).mp (Nat.floor_le (div_nonneg hgt.le hε.ts_pos.le))
    have hk_lt : t < ((k : ℝ) + 1) * T_s :=
      (div_lt_iff₀ hε.ts_pos).mp (Nat.lt_floor_add_one (t / T_s))
    rcases eq_or_lt_of_le hk_le with hbd | hint
    · cases hk_eq : k with
      | zero =>
        rw [hk_eq, Nat.cast_zero, zero_mul] at hbd
        linarith
      | succ m =>
        have htm : t = ((m : ℝ) + 1) * T_s := by
          rw [hk_eq] at hbd
          rw [← hbd]
          push_cast
          ring
        have hlt_left : (m : ℝ) * T_s < t := by rw [htm]; nlinarith [hε.ts_pos]
        have hlt_right : t < (((m + 1 : ℕ) : ℝ) + 1) * T_s := by
          rw [htm]; push_cast; nlinarith [hε.ts_pos]
        refine continuousAt_iff_continuous_left'_right'.mpr ⟨?_, ?_⟩
        · have hleft := continuousOn_tbgGain_Icc hε hδ m t ⟨hlt_left.le, htm.le⟩
          exact hleft.mono_of_mem_nhdsWithin (htm ▸ Icc_mem_nhdsLT hlt_left)
        · have hright := continuousOn_tbgGain_Icc hε hδ (m + 1) t
            ⟨by push_cast; exact htm.ge, hlt_right.le⟩
          have hmem : Icc (((m + 1 : ℕ) : ℝ) * T_s) ((((m + 1 : ℕ) : ℝ) + 1) * T_s) ∈ 𝓝[>] t := by
            have heq : ((m + 1 : ℕ) : ℝ) * T_s = t := by push_cast; exact htm.symm
            rw [heq]
            exact Icc_mem_nhdsGT hlt_right
          exact hright.mono_of_mem_nhdsWithin hmem
    · exact (continuousOn_tbgGain_Icc hε hδ k t ⟨hint.le, hk_lt.le⟩).continuousAt
        (Icc_mem_nhds hint hk_lt)

/-- Global upper bound `tbgGain ε T_s δ t ≤ L` on `ℝ` for some `L > 0` (Remark 3). -/
theorem exists_bound_tbgGain {ε : ℝ → ℝ} {T_s δ : ℝ} (hε : IsTBG ε T_s) (hδ : 0 < δ) :
    ∃ L > 0, ∀ t : ℝ, tbgGain ε T_s δ t ≤ L := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuous_tbgGain hε hδ).continuousOn (s := Icc 0 T_s))
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right C 1), fun t ↦ ?_⟩
  rcases lt_or_ge t 0 with hlt | hge
  · rw [tbgGain_of_lt_zero ε T_s δ hlt]
    exact le_trans zero_le_one (le_max_right C 1)
  · set k : ℕ := Nat.floor (t / T_s)
    have hk_le : (k : ℝ) * T_s ≤ t :=
      (le_div_iff₀ hε.ts_pos).mp (Nat.floor_le (div_nonneg hge hε.ts_pos.le))
    have hk_lt : t < ((k : ℝ) + 1) * T_s :=
      (div_lt_iff₀ hε.ts_pos).mp (Nat.lt_floor_add_one (t / T_s))
    set τ : ℝ := t - (k : ℝ) * T_s
    have hτ : τ ∈ Icc 0 T_s := ⟨sub_nonneg.mpr hk_le, by linarith⟩
    have hper : tbgGain ε T_s δ t = tbgGain ε T_s δ τ := by
      have h1 := tbgGain_eq_on_Icc hε δ k ⟨hk_le, hk_lt.le⟩
      have h2 := tbgGain_eq_on_Icc hε δ 0
        (by simpa [Nat.cast_zero, zero_mul, zero_add, one_mul] using hτ)
      simp only [Nat.cast_zero, zero_mul, sub_zero] at h2
      exact h1.trans h2.symm
    rw [hper]
    have hbd : tbgGain ε T_s δ τ ≤ C := by
      simpa [Real.norm_eq_abs] using (le_abs_self _).trans (hC τ hτ)
    exact hbd.trans (le_max_left C 1)

end TBGGain

section PPTExistenceUniqueness

variable {V : Type*}

/-- Canonical global-in-time solution of the practical pre-specified finite-time (PPT) DBMC
protocol Eq. (5) starting at `x₀` at time `0`, constructed via
`ODE.nonautFlowGlobal`. -/
noncomputable def pptSol [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → V → ℝ) (S : Set V) [DecidablePred (· ∈ S)]
    (ε : ℝ → ℝ) (T_s δ : ℝ) (x₀ : V → ℝ) (t : ℝ) : V → ℝ :=
  ODE.nonautFlowGlobal (fun s x ↦ dbmcVecField G w S (tbgGain ε T_s δ s) x) 0 x₀ t

lemma pptSol_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → V → ℝ) (S : Set V) [DecidablePred (· ∈ S)]
    (ε : ℝ → ℝ) (T_s δ : ℝ) (x₀ : V → ℝ) (t : ℝ) :
    pptSol G w S ε T_s δ x₀ t =
      ODE.nonautFlowGlobal (fun s x ↦ dbmcVecField G w S (tbgGain ε T_s δ s) x) 0 x₀ t := by
  rfl

@[simp, grind =]
theorem pptSol_init [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → V → ℝ) (S : Set V) [DecidablePred (· ∈ S)]
    (ε : ℝ → ℝ) (T_s δ : ℝ) (x₀ : V → ℝ) :
    pptSol G w S ε T_s δ x₀ 0 = x₀ :=
  ODE.nonautFlowGlobal_init _ 0 x₀

private lemma continuous_pptVecField [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S)
    {ε : ℝ → ℝ} {T_s δ : ℝ} (hε : IsTBG ε T_s) (hδ : 0 < δ) :
    Continuous (Function.uncurry fun s (x : V → ℝ) ↦
      dbmcVecField G w S (tbgGain ε T_s δ s) x) :=
  (continuous_dbmcVecField hG).comp
    (((continuous_tbgGain hε hδ).comp continuous_fst).prodMk continuous_snd)

private lemma exists_lip_pptVecField [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S)
    {ε : ℝ → ℝ} {T_s δ : ℝ} (hε : IsTBG ε T_s) (hδ : 0 < δ) :
    ∃ K : ℝ, ∀ (τ : ℝ) (x y : V → ℝ),
      ‖dbmcVecField G w S (tbgGain ε T_s δ τ) x - dbmcVecField G w S (tbgGain ε T_s δ τ) y‖ ≤
        K * ‖x - y‖ := by
  obtain ⟨L, _, hL⟩ := exists_bound_tbgGain hε hδ
  refine ⟨2 * L, fun τ x y ↦ ?_⟩
  have habs : |tbgGain ε T_s δ τ| ≤ L := by
    rw [abs_of_nonneg (tbgGain_nonneg hε hδ τ)]
    exact hL τ
  exact (norm_dbmcVecField_sub_le hG (tbgGain ε T_s δ τ) x y).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left habs two_pos.le) (norm_nonneg _))

/-- Global differentiability of `pptSol G w S ε T_s δ x₀` on `ℝ`, solving Eq. (5) at every `t :
ℝ` (Theorem 1). -/
theorem hasDerivAt_pptSol [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S)
    {ε : ℝ → ℝ} {T_s δ : ℝ} (hε : IsTBG ε T_s) (hδ : 0 < δ) (x₀ : V → ℝ) (t : ℝ) :
    HasDerivAt (pptSol G w S ε T_s δ x₀)
      (dbmcVecField G w S (tbgGain ε T_s δ t) (pptSol G w S ε T_s δ x₀ t)) t := by
  obtain ⟨K, hK⟩ := exists_lip_pptVecField hG hε hδ
  exact ODE.hasDerivAt_nonautFlowGlobal (continuous_pptVecField hG hε hδ) hK 0 x₀ t

/-- Coordinatewise derivative of `pptSol G w S ε T_s δ x₀` at node `i` for every `t : ℝ`. -/
theorem hasDerivAt_pptSol_apply [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S)
    {ε : ℝ → ℝ} {T_s δ : ℝ} (hε : IsTBG ε T_s) (hδ : 0 < δ) (x₀ : V → ℝ) (t : ℝ) (i : V) :
    HasDerivAt (fun s ↦ pptSol G w S ε T_s δ x₀ s i)
      (dbmcVecField G w S (tbgGain ε T_s δ t) (pptSol G w S ε T_s δ x₀ t) i) t :=
  (hasDerivAt_pi.mp (hasDerivAt_pptSol hG hε hδ x₀ t)) i

/-- Global uniqueness on `ℝ` for solutions of the PPT DBMC protocol Eq. (5)
(`\label{eq:protocol}`, Theorem 1). -/
theorem eq_pptSol_of_hasDerivAt [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S)
    {ε : ℝ → ℝ} {T_s δ : ℝ} (hε : IsTBG ε T_s) (hδ : 0 < δ) {x₀ : V → ℝ} {x : ℝ → V → ℝ}
    (hx₀ : x 0 = x₀)
    (hxd : ∀ t : ℝ, HasDerivAt x (dbmcVecField G w S (tbgGain ε T_s δ t) (x t)) t) (t : ℝ) :
    x t = pptSol G w S ε T_s δ x₀ t := by
  obtain ⟨K, hK⟩ := exists_lip_pptVecField hG hε hδ
  exact ODE.eq_nonautFlowGlobal_of_hasDerivAt (continuous_pptVecField hG hε hδ) hK hx₀ hxd t

/-- Uniqueness on `[0, +∞)` for any solution of the PPT DBMC protocol Eq. (5) with within-`[0,
+∞)` derivatives (Theorem 1). -/
theorem eq_pptSol_of_hasDerivWithinAt_Ici [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S)
    {ε : ℝ → ℝ} {T_s δ : ℝ} (hε : IsTBG ε T_s) (hδ : 0 < δ) {x₀ : V → ℝ} {x : ℝ → V → ℝ}
    (hx₀ : x 0 = x₀)
    (hxd : ∀ t ≥ 0, HasDerivWithinAt x (dbmcVecField G w S (tbgGain ε T_s δ t) (x t)) (Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) :
    x t = pptSol G w S ε T_s δ x₀ t := by
  obtain ⟨K, hK⟩ := exists_lip_pptVecField hG hε hδ
  have hcont : ContinuousOn x (Icc 0 t) :=
    fun s hs ↦ (hxd s hs.1).continuousWithinAt.mono Icc_subset_Ici_self
  have hderiv : ∀ s ∈ Icc 0 t,
      HasDerivWithinAt x (dbmcVecField G w S (tbgGain ε T_s δ s) (x s)) (Icc 0 t) s :=
    fun s hs ↦ (hxd s hs.1).mono Icc_subset_Ici_self
  have heq := ODE.eq_nonautFlow_of_hasDerivWithinAt (a := 0) (b := t) (K := K)
    ⟨le_rfl, ht⟩ (continuous_pptVecField hG hε hδ).continuousOn (fun τ _ ↦ hK τ)
    hcont hx₀ hderiv ⟨ht, le_rfl⟩
  rw [pptSol_def, ODE.nonautFlowGlobal_eq_nonautFlow ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩
    (continuous_pptVecField hG hε hδ).continuousOn (fun τ _ ↦ hK τ) x₀]
  exact heq

end PPTExistenceUniqueness

section ScalarTBGComparison

/-- Shifted differential inequality comparison on the `k`-th period `[k * T_s, (k + 1) * T_s]`:
if `y` is continuous on `[k * T_s, (k + 1) * T_s]` and its right-hand derivative satisfies
`y'(t) ≤ -tbgGain ε T_s δ t * (y(t) - c)` on `[k * T_s, (k + 1) * T_s)`, then
`y(t) - c ≤ (y(k * T_s) - c) * (1 - ε(t - k * T_s) / (1 + δ))` across the whole period. -/
theorem tbg_shifted_comparison_on_Icc {ε : ℝ → ℝ} {T_s δ : ℝ} (hε : IsTBG ε T_s) (hδ : 0 < δ)
    (k : ℕ) (c : ℝ) {y y' : ℝ → ℝ}
    (hy_cont : ContinuousOn y (Icc ((k : ℝ) * T_s) (((k : ℝ) + 1) * T_s)))
    (hy_deriv : ∀ t ∈ Ico ((k : ℝ) * T_s) (((k : ℝ) + 1) * T_s),
      HasDerivWithinAt y (y' t) (Ici t) t)
    (hy_le : ∀ t ∈ Ico ((k : ℝ) * T_s) (((k : ℝ) + 1) * T_s),
      y' t ≤ -tbgGain ε T_s δ t * (y t - c))
    {t : ℝ} (ht : t ∈ Icc ((k : ℝ) * T_s) (((k : ℝ) + 1) * T_s)) :
    y t - c ≤ (y ((k : ℝ) * T_s) - c) * (1 - ε (t - (k : ℝ) * T_s) / (1 + δ)) := by
  let a : ℝ := (k : ℝ) * T_s
  let b : ℝ := ((k : ℝ) + 1) * T_s
  let D : ℝ → ℝ := fun s ↦ 1 + δ - ε (s - a)
  have hshift : MapsTo (fun s ↦ s - a) (Icc a b) (Ici 0) := fun s hs ↦ sub_nonneg.mpr hs.1
  have hD_pos : ∀ s ∈ Icc a b, 0 < D s := fun s hs ↦ by
    have hle : ε (s - a) ≤ 1 := hε.le_one_of_mem_Ici (hshift hs)
    dsimp [D]
    linarith
  have hD_cont : ContinuousOn D (Icc a b) :=
    continuousOn_const.sub (hε.continuousOn.comp (continuousOn_id.sub continuousOn_const) hshift)
  have hD_deriv : ∀ s ∈ Ico a b, HasDerivWithinAt D (-derivWithin ε (Ici 0) (s - a)) (Ici s) s := by
    intro s hs
    have hεd : HasDerivWithinAt ε (derivWithin ε (Ici 0) (s - a)) (Ici 0) (s - a) :=
      (hε.contDiffOn_one.differentiableOn (by simp) (s - a)
        (hshift (Ico_subset_Icc_self hs))).hasDerivWithinAt
    have hsub : HasDerivWithinAt (fun r ↦ r - a) 1 (Ici s) s :=
      (hasDerivWithinAt_id s (Ici s)).sub_const a
    have hcomp :
        HasDerivWithinAt (fun r ↦ ε (r - a)) (derivWithin ε (Ici 0) (s - a)) (Ici s) s := by
      simpa only [Function.comp_def, mul_one] using
        hεd.comp s hsub (fun r (hr : s ≤ r) ↦ show 0 ≤ r - a by linarith [hs.1])
    exact (hasDerivWithinAt_const s (Ici s) (1 + δ)).sub hcomp |>.congr_deriv (by ring)
  let q : ℝ → ℝ := fun s ↦ (y s - c) / D s
  let q' : ℝ → ℝ := fun s ↦
    (y' s * D s - (y s - c) * (-derivWithin ε (Ici 0) (s - a))) / (D s) ^ 2
  have hq_cont : ContinuousOn q (Icc a b) :=
    (hy_cont.sub continuousOn_const).div hD_cont fun s hs ↦ (hD_pos s hs).ne'
  have hq_deriv : ∀ s ∈ Ico a b, HasDerivWithinAt q (q' s) (Ici s) s := fun s hs ↦
    ((hy_deriv s hs).sub_const c).div (hD_deriv s hs) (hD_pos s (Ico_subset_Icc_self hs)).ne'
  have hq_le : ∀ s ∈ Ico a b, q' s ≤ -(0 : ℝ) * q s := by
    intro s hs
    have hDs : 0 < D s := hD_pos s (Ico_subset_Icc_self hs)
    have hgain : tbgGain ε T_s δ s = derivWithin ε (Ici 0) (s - a) / D s := by
      rw [tbgGain_eq_of_mem_Ico ε hε.ts_pos δ k hs]
      dsimp [D, a]
      ring_nf
    have hmul : y' s * D s ≤ -derivWithin ε (Ici 0) (s - a) * (y s - c) := by
      have h1 : y' s ≤ -(derivWithin ε (Ici 0) (s - a) / D s) * (y s - c) := by
        simpa [hgain] using hy_le s hs
      calc y' s * D s
          ≤ (-(derivWithin ε (Ici 0) (s - a) / D s) * (y s - c)) * D s :=
            mul_le_mul_of_nonneg_right h1 hDs.le
        _ = -derivWithin ε (Ici 0) (s - a) * (y s - c) := by field_simp [hDs.ne']
    have hnum : y' s * D s - (y s - c) * (-derivWithin ε (Ici 0) (s - a)) ≤ 0 := by linarith
    rw [neg_zero, zero_mul]
    exact div_nonpos_of_nonpos_of_nonneg hnum (sq_nonneg _)
  have hq_bound := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hq_cont hq_deriv hq_le ht
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hq_bound
  have hDa : D a = 1 + δ := by simp [D, hε.zero]
  have hDt : 0 < D t := hD_pos t ht
  have h1 : y t - c ≤ ((y a - c) / (1 + δ)) * D t := by
    have hmul := mul_le_mul_of_nonneg_right hq_bound hDt.le
    dsimp [q] at hmul
    rw [div_mul_cancel₀ _ hDt.ne', hDa] at hmul
    exact hmul
  have h1δ : (1 + δ : ℝ) ≠ 0 := by positivity
  calc y t - c
      ≤ ((y a - c) / (1 + δ)) * (1 + δ - ε (t - a)) := h1
    _ = (y ((k : ℝ) * T_s) - c) * (1 - ε (t - (k : ℝ) * T_s) / (1 + δ)) := by
        dsimp [a]; field_simp [h1δ]

/-- Endpoint contraction bound across the `k`-th period `[k * T_s, (k + 1) * T_s]`:
`y((k + 1) * T_s) - c ≤ (δ / (1 + δ)) * (y(k * T_s) - c)`. -/
theorem tbg_shifted_comparison_at_succ {ε : ℝ → ℝ} {T_s δ : ℝ} (hε : IsTBG ε T_s) (hδ : 0 < δ)
    (k : ℕ) (c : ℝ) {y y' : ℝ → ℝ}
    (hy_cont : ContinuousOn y (Icc ((k : ℝ) * T_s) (((k : ℝ) + 1) * T_s)))
    (hy_deriv : ∀ t ∈ Ico ((k : ℝ) * T_s) (((k : ℝ) + 1) * T_s),
      HasDerivWithinAt y (y' t) (Ici t) t)
    (hy_le : ∀ t ∈ Ico ((k : ℝ) * T_s) (((k : ℝ) + 1) * T_s),
      y' t ≤ -tbgGain ε T_s δ t * (y t - c)) :
    y (((k : ℝ) + 1) * T_s) - c ≤ (δ / (1 + δ)) * (y ((k : ℝ) * T_s) - c) := by
  have hb : ((k : ℝ) + 1) * T_s ∈ Icc ((k : ℝ) * T_s) (((k : ℝ) + 1) * T_s) :=
    ⟨by nlinarith [hε.ts_pos], le_rfl⟩
  have h := tbg_shifted_comparison_on_Icc hε hδ k c hy_cont hy_deriv hy_le hb
  have hdiff : ((k : ℝ) + 1) * T_s - (k : ℝ) * T_s = T_s := by ring
  rw [hdiff, hε.at_ts] at h
  have h1δ : (1 + δ : ℝ) ≠ 0 := by positivity
  calc y (((k : ℝ) + 1) * T_s) - c
      ≤ (y ((k : ℝ) * T_s) - c) * (1 - 1 / (1 + δ)) := h
    _ = (δ / (1 + δ)) * (y ((k : ℝ) * T_s) - c) := by field_simp [h1δ]; ring

/-- Exact shifted closed form on `[k * T_s, (k + 1) * T_s]` when equality holds in the scalar TBG
differential equation `y'(t) = -tbgGain ε T_s δ t * (y(t) - c)`. -/
theorem tbg_shifted_eq_on_Icc {ε : ℝ → ℝ} {T_s δ : ℝ} (hε : IsTBG ε T_s) (hδ : 0 < δ)
    (k : ℕ) (c : ℝ) {y y' : ℝ → ℝ}
    (hy_cont : ContinuousOn y (Icc ((k : ℝ) * T_s) (((k : ℝ) + 1) * T_s)))
    (hy_deriv : ∀ t ∈ Ico ((k : ℝ) * T_s) (((k : ℝ) + 1) * T_s),
      HasDerivWithinAt y (y' t) (Ici t) t)
    (hy_eq : ∀ t ∈ Ico ((k : ℝ) * T_s) (((k : ℝ) + 1) * T_s),
      y' t = -tbgGain ε T_s δ t * (y t - c))
    {t : ℝ} (ht : t ∈ Icc ((k : ℝ) * T_s) (((k : ℝ) + 1) * T_s)) :
    y t - c = (y ((k : ℝ) * T_s) - c) * (1 - ε (t - (k : ℝ) * T_s) / (1 + δ)) := by
  have hub := tbg_shifted_comparison_on_Icc hε hδ k c hy_cont hy_deriv
    (fun s hs ↦ (hy_eq s hs).le) ht
  have hlb := tbg_shifted_comparison_on_Icc hε hδ k (-c) hy_cont.neg
    (fun s hs ↦ (hy_deriv s hs).neg)
    (fun s hs ↦ by
      have heq : -y' s = -tbgGain ε T_s δ s * (-y s - -c) := by
        rw [hy_eq s hs]
        ring
      exact heq.le) ht
  simp only [Pi.neg_apply] at hlb
  linarith

/-- Exact closed-form solution of the scalar TBG linear differential equation
$\dot{y}(t) = -\eta(t) y(t)$, $y(0) = y_0$ on $[0, T_s]$ (Lemma 1, Eq. (8)): $y(t) = y_0 (1 -
\varepsilon(t) / (1 + \delta))$. -/
theorem tbg_linear_ode_eq_on_Icc {ε : ℝ → ℝ} {T_s δ : ℝ} (hε : IsTBG ε T_s) (hδ : 0 < δ)
    {y : ℝ → ℝ} {y₀ : ℝ}
    (hy_cont : ContinuousOn y (Icc 0 T_s)) (hy₀ : y 0 = y₀)
    (hy_deriv : ∀ t ∈ Ico 0 T_s, HasDerivWithinAt y (-tbgGain ε T_s δ t * y t) (Ici t) t)
    {t : ℝ} (ht : t ∈ Icc 0 T_s) :
    y t = y₀ * (1 - ε t / (1 + δ)) := by
  have h0 : Icc (((0 : ℕ) : ℝ) * T_s) ((((0 : ℕ) : ℝ) + 1) * T_s) = Icc 0 T_s := by
    simp
  have h0_ico : Ico (((0 : ℕ) : ℝ) * T_s) ((((0 : ℕ) : ℝ) + 1) * T_s) = Ico 0 T_s := by
    simp
  have heq := tbg_shifted_eq_on_Icc hε hδ 0 0
    (h0.symm ▸ hy_cont) (fun s hs ↦ hy_deriv s (h0_ico ▸ hs))
    (fun _ _ ↦ by ring) (h0.symm ▸ ht)
  simpa [hy₀] using heq

/-- Terminal value identity at $t = T_s$ for the scalar TBG linear ODE Eq. (8):
$y(T_s) = \frac{\delta}{1 + \delta} y_0$ (Lemma 1). -/
theorem tbg_linear_ode_at_ts {ε : ℝ → ℝ} {T_s δ : ℝ} (hε : IsTBG ε T_s) (hδ : 0 < δ)
    {y : ℝ → ℝ} {y₀ : ℝ}
    (hy_cont : ContinuousOn y (Icc 0 T_s)) (hy₀ : y 0 = y₀)
    (hy_deriv : ∀ t ∈ Ico 0 T_s, HasDerivWithinAt y (-tbgGain ε T_s δ t * y t) (Ici t) t) :
    y T_s = (δ / (1 + δ)) * y₀ := by
  rw [tbg_linear_ode_eq_on_Icc hε hδ hy_cont hy₀ hy_deriv ⟨hε.ts_pos.le, le_rfl⟩, hε.at_ts]
  have h1δ : (1 + δ : ℝ) ≠ 0 := by positivity
  field_simp [h1δ]
  ring

end ScalarTBGComparison

end Papers.arxiv_2405_08599
