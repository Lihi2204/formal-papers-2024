

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuki Haruyama, Hiroyuki Takamura, "Blow-up
   of classical solutions of quasilinear wave equations in one space dimension",
   arXiv:2404.06274v2, https://arxiv.org/abs/2404.06274v2, DOI:
   https://doi.org/10.1016/j.nonrwa.2024.104212. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.ENNReal.Real
public import Papers.arxiv_2404_06274.WavePrelims

import Papers.arxiv_2404_06274.SpaceDerivBlowup
import Papers.arxiv_2404_06274.TimeDerivBlowup

/-!
# Closed-Interval Time-Derivative Blow-Up, Lifespan Bounds, and Non-Vacuity Witnesses

This module closes Section 2 of Yuki Haruyama and Hiroyuki Takamura, *Blow-up of classical
solutions of quasilinear wave equations in one space dimension*
(`main.tex`, `arXiv:2404.06274`), by establishing:

1. **Closed-Interval Time-Derivative Blow-Up (`\label{thm:t-derivative}`)**:
   `not_exists_timeDerivWaveSolOnIcc_of_blowup` transfers `not_exists_timeDerivWaveSolOn_of_blowup`
   from `[0, T)` to `[0, T]`.
2. **Extended-Real Lifespans and Upper Bounds (`lines 271–276`)**:
   `spaceDerivLifespan`, `spaceDerivLifespanIcc`, `timeDerivLifespan`, and `timeDerivLifespanIcc`
   define the maximal existence times in `ℝ≥0∞` (avoiding `ℝ`-valued `sSup` truncation), and
   `spaceDerivLifespan_le`, `spaceDerivLifespanIcc_le`, `timeDerivLifespan_le`, and
   `timeDerivLifespanIcc_le` formalize the lifespan bound `T(ε) ≤ C ε^{-(p - 1)}` for
   `0 < ε ≤ ε₀` (together with `< ⊤` corollaries).
3. **Global Benchmark and Joint Intended-Domain Non-Vacuity Witnesses**:
   `spaceDerivLifespan_benchmark` and `timeDerivLifespan_benchmark` verify that both lifespans
   take the value `⊤` on the explicit global `p = 2` benchmarks, while
   `spaceDerivBlowup_unitBump_left`, `spaceDerivBlowup_unitBump_right`,
   `timeDerivBlowup_unitBump_left`, and `timeDerivBlowup_unitBump_right` verify joint
   satisfiability of all main-theorem hypotheses on `(unitBumpData, 0)` and `(0, unitBumpData)`.

## Main declarations

* `Papers.arxiv_2404_06274.not_exists_timeDerivWaveSolOnIcc_of_blowup`
* `Papers.arxiv_2404_06274.spaceDerivLifespan`, `Papers.arxiv_2404_06274.spaceDerivLifespan_def`,
  `Papers.arxiv_2404_06274.spaceDerivLifespanIcc`,
  `Papers.arxiv_2404_06274.spaceDerivLifespanIcc_def`,
  `Papers.arxiv_2404_06274.timeDerivLifespan`, `Papers.arxiv_2404_06274.timeDerivLifespan_def`,
  `Papers.arxiv_2404_06274.timeDerivLifespanIcc`, `Papers.arxiv_2404_06274.timeDerivLifespanIcc_def`
* `Papers.arxiv_2404_06274.spaceDerivLifespan_le`,
  `Papers.arxiv_2404_06274.spaceDerivLifespanIcc_le`,
  `Papers.arxiv_2404_06274.timeDerivLifespan_le`, `Papers.arxiv_2404_06274.timeDerivLifespanIcc_le`,
  `Papers.arxiv_2404_06274.spaceDerivLifespan_lt_top`,
  `Papers.arxiv_2404_06274.timeDerivLifespan_lt_top`
* `Papers.arxiv_2404_06274.spaceDerivLifespan_benchmark`,
  `Papers.arxiv_2404_06274.spaceDerivLifespanIcc_benchmark`,
  `Papers.arxiv_2404_06274.timeDerivLifespan_benchmark`,
  `Papers.arxiv_2404_06274.timeDerivLifespanIcc_benchmark`,
  `Papers.arxiv_2404_06274.unitBumpData_ne_zero`,
  `Papers.arxiv_2404_06274.spaceDerivBlowup_unitBump_left`,
  `Papers.arxiv_2404_06274.spaceDerivBlowup_unitBump_right`,
  `Papers.arxiv_2404_06274.timeDerivBlowup_unitBump_left`,
  `Papers.arxiv_2404_06274.timeDerivBlowup_unitBump_right`

## Source correspondence

* `main.tex` (`arXiv:2404.06274`):
  - `\label{thm:t-derivative}` (`[0, T]` statement, lines 265–269):
    `not_exists_timeDerivWaveSolOnIcc_of_blowup`
  - Maximal existence time `T(ε)` (`line 100`) and lifespan upper bounds (`lines 271–276`):
    `spaceDerivLifespan`, `spaceDerivLifespanIcc`, `timeDerivLifespan`, `timeDerivLifespanIcc`,
    `spaceDerivLifespan_le`, `spaceDerivLifespanIcc_le`, `timeDerivLifespan_le`,
    `timeDerivLifespanIcc_le`
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2404_06274

open Filter Set
open scoped ContDiff ENNReal

/-! ### 1. Closed-Interval Time-Derivative Blow-Up -/

section ClosedIntervalTimeDeriv

/-- **Main blow-up theorem for the time-derivative quasilinear wave equation on `[0, T]`**
(`\label{thm:t-derivative}`): for any `p > 1`, `A > 0`, `σ ≥ 1`, and nonnegative compactly
supported `(f, g) ∈ C_0^2 × C_0^1` with `f ≠ 0 ∨ g ≠ 0`, there exist `ε₀ > 0` and `C > 0`
such that for all `0 < ε ≤ ε₀` and `T > C ε^{-(p - 1)}`, no classical solution
`IsTimeDerivWaveSolOnIcc p A T v (ε f) (ε g)` exists. -/
theorem not_exists_timeDerivWaveSolOnIcc_of_blowup
    {p A σ : ℝ} (hp : 1 < p) (hA : 0 < A) (hσ : 1 ≤ σ)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (hf_supp : tsupport f ⊆ Metric.closedBall 0 σ)
    (hg_supp : tsupport g ⊆ Metric.closedBall 0 σ)
    (hf_nn : ∀ x : ℝ, 0 ≤ f x) (hg_nn : ∀ x : ℝ, 0 ≤ g x)
    (hpos : f ≠ 0 ∨ g ≠ 0) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ ε ∈ Set.Ioc 0 ε₀, ∀ T : ℝ, C * ε ^ (-(p - 1)) < T →
      ¬ ∃ v : ℝ → ℝ → ℝ, IsTimeDerivWaveSolOnIcc p A T v (fun x ↦ ε * f x) (fun x ↦ ε * g x) := by
  obtain ⟨ε₀, hε₀, C, hC, hblow⟩ :=
    not_exists_timeDerivWaveSolOn_of_blowup hp hA hσ hf hg hf_supp hg_supp hf_nn hg_nn hpos
  exact ⟨ε₀, hε₀, C, hC, fun ε hε T hT ⟨v, hv⟩ ↦ hblow ε hε T hT ⟨v, hv.to_Ico⟩⟩

end ClosedIntervalTimeDeriv

/-! ### 2. Extended-Real Lifespans and Upper Bounds -/

section LifespanBounds

/-- Maximal existence time (lifespan) in `ℝ≥0∞` of classical `[0, T)` solutions to the
space-derivative quasilinear wave equation with Cauchy data `(f₀, g₀)`. -/
def spaceDerivLifespan (p A : ℝ) (f₀ g₀ : ℝ → ℝ) : ℝ≥0∞ :=
  ⨆ (T : ℝ) (_ : 0 < T) (_ : ∃ v : ℝ → ℝ → ℝ, IsSpaceDerivWaveSolOn p A T v f₀ g₀),
    ENNReal.ofReal T

/-- Definitional unfolding of `spaceDerivLifespan`. -/
theorem spaceDerivLifespan_def (p A : ℝ) (f₀ g₀ : ℝ → ℝ) :
    spaceDerivLifespan p A f₀ g₀ =
      ⨆ (T : ℝ) (_ : 0 < T) (_ : ∃ v : ℝ → ℝ → ℝ, IsSpaceDerivWaveSolOn p A T v f₀ g₀),
        ENNReal.ofReal T := rfl

/-- Maximal existence time (lifespan) in `ℝ≥0∞` of classical `[0, T]` solutions to the
space-derivative quasilinear wave equation with Cauchy data `(f₀, g₀)`. -/
def spaceDerivLifespanIcc (p A : ℝ) (f₀ g₀ : ℝ → ℝ) : ℝ≥0∞ :=
  ⨆ (T : ℝ) (_ : 0 < T) (_ : ∃ v : ℝ → ℝ → ℝ, IsSpaceDerivWaveSolOnIcc p A T v f₀ g₀),
    ENNReal.ofReal T

/-- Definitional unfolding of `spaceDerivLifespanIcc`. -/
theorem spaceDerivLifespanIcc_def (p A : ℝ) (f₀ g₀ : ℝ → ℝ) :
    spaceDerivLifespanIcc p A f₀ g₀ =
      ⨆ (T : ℝ) (_ : 0 < T) (_ : ∃ v : ℝ → ℝ → ℝ, IsSpaceDerivWaveSolOnIcc p A T v f₀ g₀),
        ENNReal.ofReal T := rfl

/-- Maximal existence time (lifespan) in `ℝ≥0∞` of classical `[0, T)` solutions to the
time-derivative quasilinear wave equation with Cauchy data `(f₀, g₀)`. -/
def timeDerivLifespan (p A : ℝ) (f₀ g₀ : ℝ → ℝ) : ℝ≥0∞ :=
  ⨆ (T : ℝ) (_ : 0 < T) (_ : ∃ v : ℝ → ℝ → ℝ, IsTimeDerivWaveSolOn p A T v f₀ g₀),
    ENNReal.ofReal T

/-- Definitional unfolding of `timeDerivLifespan`. -/
theorem timeDerivLifespan_def (p A : ℝ) (f₀ g₀ : ℝ → ℝ) :
    timeDerivLifespan p A f₀ g₀ =
      ⨆ (T : ℝ) (_ : 0 < T) (_ : ∃ v : ℝ → ℝ → ℝ, IsTimeDerivWaveSolOn p A T v f₀ g₀),
        ENNReal.ofReal T := rfl

/-- Maximal existence time (lifespan) in `ℝ≥0∞` of classical `[0, T]` solutions to the
time-derivative quasilinear wave equation with Cauchy data `(f₀, g₀)`. -/
def timeDerivLifespanIcc (p A : ℝ) (f₀ g₀ : ℝ → ℝ) : ℝ≥0∞ :=
  ⨆ (T : ℝ) (_ : 0 < T) (_ : ∃ v : ℝ → ℝ → ℝ, IsTimeDerivWaveSolOnIcc p A T v f₀ g₀),
    ENNReal.ofReal T

/-- Definitional unfolding of `timeDerivLifespanIcc`. -/
theorem timeDerivLifespanIcc_def (p A : ℝ) (f₀ g₀ : ℝ → ℝ) :
    timeDerivLifespanIcc p A f₀ g₀ =
      ⨆ (T : ℝ) (_ : 0 < T) (_ : ∃ v : ℝ → ℝ → ℝ, IsTimeDerivWaveSolOnIcc p A T v f₀ g₀),
        ENNReal.ofReal T := rfl

/-- Lower bound on `spaceDerivLifespan` from any classical `[0, T)` solution. -/
theorem ofReal_le_spaceDerivLifespan {p A T : ℝ} {v : ℝ → ℝ → ℝ} {f₀ g₀ : ℝ → ℝ}
    (hT : 0 < T) (hv : IsSpaceDerivWaveSolOn p A T v f₀ g₀) :
    ENNReal.ofReal T ≤ spaceDerivLifespan p A f₀ g₀ := by
  rw [spaceDerivLifespan_def]
  exact le_iSup_of_le T (le_iSup_of_le hT (le_iSup_of_le ⟨v, hv⟩ le_rfl))

/-- Lower bound on `spaceDerivLifespanIcc` from any classical `[0, T]` solution. -/
theorem ofReal_le_spaceDerivLifespanIcc {p A T : ℝ} {v : ℝ → ℝ → ℝ} {f₀ g₀ : ℝ → ℝ}
    (hT : 0 < T) (hv : IsSpaceDerivWaveSolOnIcc p A T v f₀ g₀) :
    ENNReal.ofReal T ≤ spaceDerivLifespanIcc p A f₀ g₀ := by
  rw [spaceDerivLifespanIcc_def]
  exact le_iSup_of_le T (le_iSup_of_le hT (le_iSup_of_le ⟨v, hv⟩ le_rfl))

/-- Lower bound on `timeDerivLifespan` from any classical `[0, T)` solution. -/
theorem ofReal_le_timeDerivLifespan {p A T : ℝ} {v : ℝ → ℝ → ℝ} {f₀ g₀ : ℝ → ℝ}
    (hT : 0 < T) (hv : IsTimeDerivWaveSolOn p A T v f₀ g₀) :
    ENNReal.ofReal T ≤ timeDerivLifespan p A f₀ g₀ := by
  rw [timeDerivLifespan_def]
  exact le_iSup_of_le T (le_iSup_of_le hT (le_iSup_of_le ⟨v, hv⟩ le_rfl))

/-- Lower bound on `timeDerivLifespanIcc` from any classical `[0, T]` solution. -/
theorem ofReal_le_timeDerivLifespanIcc {p A T : ℝ} {v : ℝ → ℝ → ℝ} {f₀ g₀ : ℝ → ℝ}
    (hT : 0 < T) (hv : IsTimeDerivWaveSolOnIcc p A T v f₀ g₀) :
    ENNReal.ofReal T ≤ timeDerivLifespanIcc p A f₀ g₀ := by
  rw [timeDerivLifespanIcc_def]
  exact le_iSup_of_le T (le_iSup_of_le hT (le_iSup_of_le ⟨v, hv⟩ le_rfl))

/-- Monotonicity `spaceDerivLifespanIcc ≤ spaceDerivLifespan`. -/
theorem spaceDerivLifespanIcc_le_spaceDerivLifespan (p A : ℝ) (f₀ g₀ : ℝ → ℝ) :
    spaceDerivLifespanIcc p A f₀ g₀ ≤ spaceDerivLifespan p A f₀ g₀ := by
  rw [spaceDerivLifespanIcc_def]
  refine iSup_le fun T ↦ iSup_le fun hT ↦ iSup_le fun ⟨v, hv⟩ ↦ ?_
  exact ofReal_le_spaceDerivLifespan hT hv.to_Ico

/-- Monotonicity `timeDerivLifespanIcc ≤ timeDerivLifespan`. -/
theorem timeDerivLifespanIcc_le_timeDerivLifespan (p A : ℝ) (f₀ g₀ : ℝ → ℝ) :
    timeDerivLifespanIcc p A f₀ g₀ ≤ timeDerivLifespan p A f₀ g₀ := by
  rw [timeDerivLifespanIcc_def]
  refine iSup_le fun T ↦ iSup_le fun hT ↦ iSup_le fun ⟨v, hv⟩ ↦ ?_
  exact ofReal_le_timeDerivLifespan hT hv.to_Ico

/-- **Space-derivative lifespan upper bound (`[0, T)`)**: under the hypotheses of
`\label{thm:main}`, `spaceDerivLifespan p A (ε f) (ε g) ≤ ENNReal.ofReal (C ε^{-(p - 1)})` for
all `0 < ε ≤ ε₀`. -/
theorem spaceDerivLifespan_le
    {p A σ : ℝ} (hp : 1 < p) (hA : 0 < A) (hσ : 1 ≤ σ)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (hf_supp : tsupport f ⊆ Metric.closedBall 0 σ)
    (hg_supp : tsupport g ⊆ Metric.closedBall 0 σ)
    (hf_nn : ∀ x : ℝ, 0 ≤ f x) (hg_nn : ∀ x : ℝ, 0 ≤ g x)
    (hpos : f ≠ 0 ∨ g ≠ 0) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ ε ∈ Set.Ioc 0 ε₀,
      spaceDerivLifespan p A (fun x ↦ ε * f x) (fun x ↦ ε * g x) ≤
        ENNReal.ofReal (C * ε ^ (-(p - 1))) := by
  obtain ⟨ε₀, hε₀, C, hC, hblow⟩ :=
    not_exists_spaceDerivWaveSolOn_of_blowup hp hA hσ hf hg hf_supp hg_supp hf_nn hg_nn hpos
  refine ⟨ε₀, hε₀, C, hC, fun ε hε ↦ ?_⟩
  rw [spaceDerivLifespan_def]
  refine iSup_le fun T ↦ iSup_le fun _ ↦ iSup_le fun hex ↦ ?_
  exact ENNReal.ofReal_le_ofReal (not_lt.mp fun hlt ↦ hblow ε hε T hlt hex)

/-- **Space-derivative lifespan upper bound (`[0, T]`)**: under the hypotheses of
`\label{thm:main}`, `spaceDerivLifespanIcc p A (ε f) (ε g) ≤ ENNReal.ofReal (C ε^{-(p - 1)})`
for all `0 < ε ≤ ε₀`. -/
theorem spaceDerivLifespanIcc_le
    {p A σ : ℝ} (hp : 1 < p) (hA : 0 < A) (hσ : 1 ≤ σ)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (hf_supp : tsupport f ⊆ Metric.closedBall 0 σ)
    (hg_supp : tsupport g ⊆ Metric.closedBall 0 σ)
    (hf_nn : ∀ x : ℝ, 0 ≤ f x) (hg_nn : ∀ x : ℝ, 0 ≤ g x)
    (hpos : f ≠ 0 ∨ g ≠ 0) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ ε ∈ Set.Ioc 0 ε₀,
      spaceDerivLifespanIcc p A (fun x ↦ ε * f x) (fun x ↦ ε * g x) ≤
        ENNReal.ofReal (C * ε ^ (-(p - 1))) := by
  obtain ⟨ε₀, hε₀, C, hC, hle⟩ :=
    spaceDerivLifespan_le hp hA hσ hf hg hf_supp hg_supp hf_nn hg_nn hpos
  exact ⟨ε₀, hε₀, C, hC, fun ε hε ↦
    (spaceDerivLifespanIcc_le_spaceDerivLifespan p A _ _).trans (hle ε hε)⟩

/-- Finiteness of `spaceDerivLifespan` for `0 < ε ≤ ε₀` under the hypotheses of
`\label{thm:main}`. -/
theorem spaceDerivLifespan_lt_top
    {p A σ : ℝ} (hp : 1 < p) (hA : 0 < A) (hσ : 1 ≤ σ)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (hf_supp : tsupport f ⊆ Metric.closedBall 0 σ)
    (hg_supp : tsupport g ⊆ Metric.closedBall 0 σ)
    (hf_nn : ∀ x : ℝ, 0 ≤ f x) (hg_nn : ∀ x : ℝ, 0 ≤ g x)
    (hpos : f ≠ 0 ∨ g ≠ 0) :
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioc 0 ε₀,
      spaceDerivLifespan p A (fun x ↦ ε * f x) (fun x ↦ ε * g x) < ⊤ := by
  obtain ⟨ε₀, hε₀, _, _, hle⟩ :=
    spaceDerivLifespan_le hp hA hσ hf hg hf_supp hg_supp hf_nn hg_nn hpos
  exact ⟨ε₀, hε₀, fun ε hε ↦ (hle ε hε).trans_lt ENNReal.ofReal_lt_top⟩

/-- **Time-derivative lifespan upper bound (`[0, T)`)**: under the hypotheses of
`\label{thm:t-derivative}`, `timeDerivLifespan p A (ε f) (ε g) ≤ ENNReal.ofReal (C ε^{-(p - 1)})`
for all `0 < ε ≤ ε₀`. -/
theorem timeDerivLifespan_le
    {p A σ : ℝ} (hp : 1 < p) (hA : 0 < A) (hσ : 1 ≤ σ)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (hf_supp : tsupport f ⊆ Metric.closedBall 0 σ)
    (hg_supp : tsupport g ⊆ Metric.closedBall 0 σ)
    (hf_nn : ∀ x : ℝ, 0 ≤ f x) (hg_nn : ∀ x : ℝ, 0 ≤ g x)
    (hpos : f ≠ 0 ∨ g ≠ 0) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ ε ∈ Set.Ioc 0 ε₀,
      timeDerivLifespan p A (fun x ↦ ε * f x) (fun x ↦ ε * g x) ≤
        ENNReal.ofReal (C * ε ^ (-(p - 1))) := by
  obtain ⟨ε₀, hε₀, C, hC, hblow⟩ :=
    not_exists_timeDerivWaveSolOn_of_blowup hp hA hσ hf hg hf_supp hg_supp hf_nn hg_nn hpos
  refine ⟨ε₀, hε₀, C, hC, fun ε hε ↦ ?_⟩
  rw [timeDerivLifespan_def]
  refine iSup_le fun T ↦ iSup_le fun _ ↦ iSup_le fun hex ↦ ?_
  exact ENNReal.ofReal_le_ofReal (not_lt.mp fun hlt ↦ hblow ε hε T hlt hex)

/-- **Time-derivative lifespan upper bound (`[0, T]`)**: under the hypotheses of
`\label{thm:t-derivative}`,
`timeDerivLifespanIcc p A (ε f) (ε g) ≤ ENNReal.ofReal (C ε^{-(p - 1)})` for all
`0 < ε ≤ ε₀`. -/
theorem timeDerivLifespanIcc_le
    {p A σ : ℝ} (hp : 1 < p) (hA : 0 < A) (hσ : 1 ≤ σ)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (hf_supp : tsupport f ⊆ Metric.closedBall 0 σ)
    (hg_supp : tsupport g ⊆ Metric.closedBall 0 σ)
    (hf_nn : ∀ x : ℝ, 0 ≤ f x) (hg_nn : ∀ x : ℝ, 0 ≤ g x)
    (hpos : f ≠ 0 ∨ g ≠ 0) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ ε ∈ Set.Ioc 0 ε₀,
      timeDerivLifespanIcc p A (fun x ↦ ε * f x) (fun x ↦ ε * g x) ≤
        ENNReal.ofReal (C * ε ^ (-(p - 1))) := by
  obtain ⟨ε₀, hε₀, C, hC, hle⟩ :=
    timeDerivLifespan_le hp hA hσ hf hg hf_supp hg_supp hf_nn hg_nn hpos
  exact ⟨ε₀, hε₀, C, hC, fun ε hε ↦
    (timeDerivLifespanIcc_le_timeDerivLifespan p A _ _).trans (hle ε hε)⟩

/-- Finiteness of `timeDerivLifespan` for `0 < ε ≤ ε₀` under the hypotheses of
`\label{thm:t-derivative}`. -/
theorem timeDerivLifespan_lt_top
    {p A σ : ℝ} (hp : 1 < p) (hA : 0 < A) (hσ : 1 ≤ σ)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (hf_supp : tsupport f ⊆ Metric.closedBall 0 σ)
    (hg_supp : tsupport g ⊆ Metric.closedBall 0 σ)
    (hf_nn : ∀ x : ℝ, 0 ≤ f x) (hg_nn : ∀ x : ℝ, 0 ≤ g x)
    (hpos : f ≠ 0 ∨ g ≠ 0) :
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioc 0 ε₀,
      timeDerivLifespan p A (fun x ↦ ε * f x) (fun x ↦ ε * g x) < ⊤ := by
  obtain ⟨ε₀, hε₀, _, _, hle⟩ :=
    timeDerivLifespan_le hp hA hσ hf hg hf_supp hg_supp hf_nn hg_nn hpos
  exact ⟨ε₀, hε₀, fun ε hε ↦ (hle ε hε).trans_lt ENNReal.ofReal_lt_top⟩

end LifespanBounds

/-! ### 3. Global Benchmarks and Joint Intended-Domain Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- The explicit polynomial benchmark `spaceDerivWaveBenchmark A` gives `spaceDerivLifespan = ⊤`
for every `A : ℝ`, confirming that `spaceDerivLifespan` is not trivially bounded. -/
theorem spaceDerivLifespan_benchmark (A : ℝ) :
    spaceDerivLifespan 2 A (fun x ↦ x ^ 2 / 2) (fun _ ↦ 0) = ⊤ := by
  rw [spaceDerivLifespan_def, iSup_eq_top]
  intro b hb
  have hT_pos : 0 < b.toReal + 1 := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one
  have hb_lt : b < ENNReal.ofReal (b.toReal + 1) := by
    calc b = ENNReal.ofReal b.toReal := (ENNReal.ofReal_toReal hb.ne).symm
      _ < ENNReal.ofReal (b.toReal + 1) :=
        (ENNReal.ofReal_lt_ofReal_iff hT_pos).mpr (lt_add_one b.toReal)
  refine ⟨b.toReal + 1, lt_iSup_iff.mpr ⟨hT_pos, lt_iSup_iff.mpr
    ⟨⟨spaceDerivWaveBenchmark A, isSpaceDerivWaveSolOn_benchmark A (b.toReal + 1)⟩, hb_lt⟩⟩⟩

/-- The explicit polynomial benchmark `timeDerivWaveBenchmark A` gives `timeDerivLifespan = ⊤`
for every `A : ℝ`, confirming that `timeDerivLifespan` is not trivially bounded. -/
theorem timeDerivLifespan_benchmark (A : ℝ) :
    timeDerivLifespan 2 A (fun x ↦ x ^ 2 / 2 + (A ^ 2 / 24) * x ^ 4)
      (fun x ↦ -(A / 2) * x ^ 2) = ⊤ := by
  rw [timeDerivLifespan_def, iSup_eq_top]
  intro b hb
  have hT_pos : 0 < b.toReal + 1 := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one
  have hb_lt : b < ENNReal.ofReal (b.toReal + 1) := by
    calc b = ENNReal.ofReal b.toReal := (ENNReal.ofReal_toReal hb.ne).symm
      _ < ENNReal.ofReal (b.toReal + 1) :=
        (ENNReal.ofReal_lt_ofReal_iff hT_pos).mpr (lt_add_one b.toReal)
  refine ⟨b.toReal + 1, lt_iSup_iff.mpr ⟨hT_pos, lt_iSup_iff.mpr
    ⟨⟨timeDerivWaveBenchmark A, isTimeDerivWaveSolOn_benchmark A (b.toReal + 1)⟩, hb_lt⟩⟩⟩

/-- The explicit polynomial benchmark `spaceDerivWaveBenchmark A` also gives
`spaceDerivLifespanIcc = ⊤` for every `A : ℝ`. -/
theorem spaceDerivLifespanIcc_benchmark (A : ℝ) :
    spaceDerivLifespanIcc 2 A (fun x ↦ x ^ 2 / 2) (fun _ ↦ 0) = ⊤ := by
  rw [spaceDerivLifespanIcc_def, iSup_eq_top]
  intro b hb
  let T : ℝ := b.toReal + 1
  have hT_pos : 0 < T := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one
  have hb_lt : b < ENNReal.ofReal T := by
    calc b = ENNReal.ofReal b.toReal := (ENNReal.ofReal_toReal hb.ne).symm
      _ < ENNReal.ofReal T := (ENNReal.ofReal_lt_ofReal_iff hT_pos).mpr (lt_add_one b.toReal)
  have hv := isSpaceDerivWaveSolOn_benchmark A (T + 1)
  have hvIcc : IsSpaceDerivWaveSolOnIcc 2 A T (spaceDerivWaveBenchmark A)
      (fun x ↦ x ^ 2 / 2) (fun _ ↦ 0) :=
    ⟨hv.1.mono (Set.prod_mono le_rfl fun _ hs ↦ ⟨hs.1, hs.2.trans_lt (lt_add_one T)⟩),
      fun t ht x ↦ hv.2.1 t ⟨ht.1, ht.2.trans (lt_add_one T)⟩ x, hv.2.2⟩
  refine ⟨T, lt_iSup_iff.mpr ⟨hT_pos, lt_iSup_iff.mpr
    ⟨⟨spaceDerivWaveBenchmark A, hvIcc⟩, hb_lt⟩⟩⟩

/-- The explicit polynomial benchmark `timeDerivWaveBenchmark A` also gives
`timeDerivLifespanIcc = ⊤` for every `A : ℝ`. -/
theorem timeDerivLifespanIcc_benchmark (A : ℝ) :
    timeDerivLifespanIcc 2 A (fun x ↦ x ^ 2 / 2 + (A ^ 2 / 24) * x ^ 4)
      (fun x ↦ -(A / 2) * x ^ 2) = ⊤ := by
  rw [timeDerivLifespanIcc_def, iSup_eq_top]
  intro b hb
  let T : ℝ := b.toReal + 1
  have hT_pos : 0 < T := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one
  have hb_lt : b < ENNReal.ofReal T := by
    calc b = ENNReal.ofReal b.toReal := (ENNReal.ofReal_toReal hb.ne).symm
      _ < ENNReal.ofReal T := (ENNReal.ofReal_lt_ofReal_iff hT_pos).mpr (lt_add_one b.toReal)
  have hv := isTimeDerivWaveSolOn_benchmark A (T + 1)
  have hvIcc : IsTimeDerivWaveSolOnIcc 2 A T (timeDerivWaveBenchmark A)
      (fun x ↦ x ^ 2 / 2 + (A ^ 2 / 24) * x ^ 4) (fun x ↦ -(A / 2) * x ^ 2) :=
    ⟨hv.1.mono (Set.prod_mono le_rfl fun _ hs ↦ ⟨hs.1, hs.2.trans_lt (lt_add_one T)⟩),
      fun t ht x ↦ hv.2.1 t ⟨ht.1, ht.2.trans (lt_add_one T)⟩ x, hv.2.2⟩
  refine ⟨T, lt_iSup_iff.mpr ⟨hT_pos, lt_iSup_iff.mpr
    ⟨⟨timeDerivWaveBenchmark A, hvIcc⟩, hb_lt⟩⟩⟩

/-- Non-triviality witness `unitBumpData ≠ 0`. -/
theorem unitBumpData_ne_zero : unitBumpData ≠ (0 : ℝ → ℝ) :=
  fun h ↦ unitBumpData_zero_ne_zero (congrFun h 0)

/-- Joint intended-domain non-vacuity witness for `\label{thm:main}` and its lifespan upper bound
under the first positivity regime (`f ≠ 0`, `g = 0`), instantiated on `(unitBumpData, 0)` at
`σ = 1`. -/
theorem spaceDerivBlowup_unitBump_left {p A : ℝ} (hp : 1 < p) (hA : 0 < A) :
    (∃ ε₀ > 0, ∃ C > 0, ∀ ε ∈ Set.Ioc 0 ε₀, ∀ T : ℝ, C * ε ^ (-(p - 1)) < T →
        ¬ ∃ v : ℝ → ℝ → ℝ,
          IsSpaceDerivWaveSolOnIcc p A T v (fun x ↦ ε * unitBumpData x) (fun _ ↦ 0)) ∧
      (∃ ε₀ > 0, ∃ C > 0, ∀ ε ∈ Set.Ioc 0 ε₀,
        spaceDerivLifespanIcc p A (fun x ↦ ε * unitBumpData x) (fun _ ↦ 0) ≤
          ENNReal.ofReal (C * ε ^ (-(p - 1)))) := by
  have hsupp0 : tsupport (fun _ : ℝ ↦ (0 : ℝ)) ⊆ Metric.closedBall 0 1 :=
    (tsupport_subset_closedBall_iff _ _).mpr fun _ _ ↦ rfl
  refine ⟨?_, ?_⟩
  · simpa only [mul_zero] using not_exists_spaceDerivWaveSolOnIcc_of_blowup hp hA le_rfl
      contDiff_two_unitBumpData contDiff_const (tsupport_unitBumpData_subset_closedBall le_rfl)
      hsupp0 unitBumpData_nonneg (fun _ ↦ le_rfl) (Or.inl unitBumpData_ne_zero)
  · simpa only [mul_zero] using spaceDerivLifespanIcc_le hp hA le_rfl
      contDiff_two_unitBumpData contDiff_const (tsupport_unitBumpData_subset_closedBall le_rfl)
      hsupp0 unitBumpData_nonneg (fun _ ↦ le_rfl) (Or.inl unitBumpData_ne_zero)

/-- Joint intended-domain non-vacuity witness for `\label{thm:main}` and its lifespan upper bound
under the second positivity regime (`f = 0`, `g ≠ 0`), instantiated on `(0, unitBumpData)` at
`σ = 1`. -/
theorem spaceDerivBlowup_unitBump_right {p A : ℝ} (hp : 1 < p) (hA : 0 < A) :
    (∃ ε₀ > 0, ∃ C > 0, ∀ ε ∈ Set.Ioc 0 ε₀, ∀ T : ℝ, C * ε ^ (-(p - 1)) < T →
        ¬ ∃ v : ℝ → ℝ → ℝ,
          IsSpaceDerivWaveSolOnIcc p A T v (fun _ ↦ 0) (fun x ↦ ε * unitBumpData x)) ∧
      (∃ ε₀ > 0, ∃ C > 0, ∀ ε ∈ Set.Ioc 0 ε₀,
        spaceDerivLifespanIcc p A (fun _ ↦ 0) (fun x ↦ ε * unitBumpData x) ≤
          ENNReal.ofReal (C * ε ^ (-(p - 1)))) := by
  have hsupp0 : tsupport (fun _ : ℝ ↦ (0 : ℝ)) ⊆ Metric.closedBall 0 1 :=
    (tsupport_subset_closedBall_iff _ _).mpr fun _ _ ↦ rfl
  refine ⟨?_, ?_⟩
  · simpa only [mul_zero] using not_exists_spaceDerivWaveSolOnIcc_of_blowup hp hA le_rfl
      contDiff_const contDiff_one_unitBumpData hsupp0
      (tsupport_unitBumpData_subset_closedBall le_rfl) (fun _ ↦ le_rfl) unitBumpData_nonneg
      (Or.inr unitBumpData_ne_zero)
  · simpa only [mul_zero] using spaceDerivLifespanIcc_le hp hA le_rfl
      contDiff_const contDiff_one_unitBumpData hsupp0
      (tsupport_unitBumpData_subset_closedBall le_rfl) (fun _ ↦ le_rfl) unitBumpData_nonneg
      (Or.inr unitBumpData_ne_zero)

/-- Joint intended-domain non-vacuity witness for `\label{thm:t-derivative}` and its lifespan
upper bound under the first positivity regime (`f ≠ 0`, `g = 0`), instantiated on
`(unitBumpData, 0)` at `σ = 1`. -/
theorem timeDerivBlowup_unitBump_left {p A : ℝ} (hp : 1 < p) (hA : 0 < A) :
    (∃ ε₀ > 0, ∃ C > 0, ∀ ε ∈ Set.Ioc 0 ε₀, ∀ T : ℝ, C * ε ^ (-(p - 1)) < T →
        ¬ ∃ v : ℝ → ℝ → ℝ,
          IsTimeDerivWaveSolOnIcc p A T v (fun x ↦ ε * unitBumpData x) (fun _ ↦ 0)) ∧
      (∃ ε₀ > 0, ∃ C > 0, ∀ ε ∈ Set.Ioc 0 ε₀,
        timeDerivLifespanIcc p A (fun x ↦ ε * unitBumpData x) (fun _ ↦ 0) ≤
          ENNReal.ofReal (C * ε ^ (-(p - 1)))) := by
  have hsupp0 : tsupport (fun _ : ℝ ↦ (0 : ℝ)) ⊆ Metric.closedBall 0 1 :=
    (tsupport_subset_closedBall_iff _ _).mpr fun _ _ ↦ rfl
  refine ⟨?_, ?_⟩
  · simpa only [mul_zero] using not_exists_timeDerivWaveSolOnIcc_of_blowup hp hA le_rfl
      contDiff_two_unitBumpData contDiff_const (tsupport_unitBumpData_subset_closedBall le_rfl)
      hsupp0 unitBumpData_nonneg (fun _ ↦ le_rfl) (Or.inl unitBumpData_ne_zero)
  · simpa only [mul_zero] using timeDerivLifespanIcc_le hp hA le_rfl
      contDiff_two_unitBumpData contDiff_const (tsupport_unitBumpData_subset_closedBall le_rfl)
      hsupp0 unitBumpData_nonneg (fun _ ↦ le_rfl) (Or.inl unitBumpData_ne_zero)

/-- Joint intended-domain non-vacuity witness for `\label{thm:t-derivative}` and its lifespan
upper bound under the second positivity regime (`f = 0`, `g ≠ 0`), instantiated on
`(0, unitBumpData)` at `σ = 1`. -/
theorem timeDerivBlowup_unitBump_right {p A : ℝ} (hp : 1 < p) (hA : 0 < A) :
    (∃ ε₀ > 0, ∃ C > 0, ∀ ε ∈ Set.Ioc 0 ε₀, ∀ T : ℝ, C * ε ^ (-(p - 1)) < T →
        ¬ ∃ v : ℝ → ℝ → ℝ,
          IsTimeDerivWaveSolOnIcc p A T v (fun _ ↦ 0) (fun x ↦ ε * unitBumpData x)) ∧
      (∃ ε₀ > 0, ∃ C > 0, ∀ ε ∈ Set.Ioc 0 ε₀,
        timeDerivLifespanIcc p A (fun _ ↦ 0) (fun x ↦ ε * unitBumpData x) ≤
          ENNReal.ofReal (C * ε ^ (-(p - 1)))) := by
  have hsupp0 : tsupport (fun _ : ℝ ↦ (0 : ℝ)) ⊆ Metric.closedBall 0 1 :=
    (tsupport_subset_closedBall_iff _ _).mpr fun _ _ ↦ rfl
  refine ⟨?_, ?_⟩
  · simpa only [mul_zero] using not_exists_timeDerivWaveSolOnIcc_of_blowup hp hA le_rfl
      contDiff_const contDiff_one_unitBumpData hsupp0
      (tsupport_unitBumpData_subset_closedBall le_rfl) (fun _ ↦ le_rfl) unitBumpData_nonneg
      (Or.inr unitBumpData_ne_zero)
  · simpa only [mul_zero] using timeDerivLifespanIcc_le hp hA le_rfl
      contDiff_const contDiff_one_unitBumpData hsupp0
      (tsupport_unitBumpData_subset_closedBall le_rfl) (fun _ ↦ le_rfl) unitBumpData_nonneg
      (Or.inr unitBumpData_ne_zero)

end NonVacuityWitnesses

end Papers.arxiv_2404_06274
