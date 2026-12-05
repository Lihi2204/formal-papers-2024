module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamás Erdélyi, "The number of real zeros of
   polynomials with constrained coefficients", arXiv:2409.09553,
   https://arxiv.org/abs/2409.09553. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2409_09553.Defs

import PaperLib.Analysis.Complex.DiskGrowth.RadialLowerBound

/-!
# Radial Interval Lower Bounds from Disk Growth

This module formalizes the Borwein--Erdélyi--Kós radial interval lower bounds (Lemmas 4.2 and 4.3)
from Section 4 of Tamás Erdélyi, *The number of real zeros of polynomials with constrained
coefficients* (`arXiv:2409.09553`), completely under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2409_09553.lemma_4_2`, `Papers.arxiv_2409_09553.lemma_4_3`:
  Borwein--Erdélyi--Kós radial interval lower bounds on `[1 - b, 1]` for `𝒮_1` and on
  `[1 - 5 * a / 4, 1 - a]` for constrained polynomials.

## Source correspondence

* `main.tex`:
  - Section 4 lines 144–164: `lemma_4_2`, `lemma_4_3`.
  - Benign normalization (`lemma_4_2`): see `Papers/arxiv_2409_09553/README.md`
    (`## Formalization Notes`).
-/

public section

open Metric Set Polynomial

namespace Papers.arxiv_2409_09553

/-- Borwein--Erdélyi--Kós radial interval lower bound on `[1 - b, 1]` for functions in `𝒮_1`
continuous on `[1 - b, 1]` (making explicit the Section 2 continuity assumption from
`main.tex` line 69 so `Real.sSup` on `[1 - b, 1]` is bounded above). -/
theorem lemma_4_2 :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ {f : ℂ → ℂ}, Complex.IsDiskGrowth 1 f →
      ∀ {b : ℝ}, b ∈ Set.Ioc 0 1 → ContinuousOn (fun x : ℝ ↦ f x) (Set.Icc (1 - b) 1) →
      ‖f 0‖ ^ (c₁ / b) ≤
        Real.exp (c₂ / b) * sSup ((fun x : ℝ ↦ ‖f x‖) '' Set.Icc (1 - b) 1) := by
  obtain ⟨c₁, hc₁, c₂, hc₂, h⟩ := Complex.IsDiskGrowth.rpow_norm_zero_le_exp_mul_sSup_Icc
  refine ⟨c₁, hc₁, c₂, hc₂, fun {f} hf {b} hb hcont ↦ ?_⟩
  have hbdd : BddAbove ((fun x : ℝ ↦ ‖f x‖) '' Set.Icc (1 - b) 1) :=
    (isCompact_Icc.image_of_continuousOn (continuous_norm.comp_continuousOn hcont)).bddAbove
  exact h hf hb hbdd

/-- Rescaled radial interval lower bound on `I_a = [1 - 5 * a / 4, 1 - a]` for constrained
polynomials `P` of the form (1.1). -/
theorem lemma_4_3 :
    ∃ c₃ > 0, ∀ {n : ℕ} {M : ℝ} {P : ℂ[X]}, IsConstrainedPoly n M P →
      ∀ {a : ℝ}, a ∈ Set.Ioc 0 (4 / 5) →
      (Real.exp 1 * M) ^ (-c₃ / a) ≤
        sSup ((fun x : ℝ ↦ ‖P.eval (x : ℂ)‖) '' Set.Icc (1 - 5 * a / 4) (1 - a)) := by
  obtain ⟨c₃, hc₃, h⟩ := Complex.IsDiskGrowth.exp_neg_div_le_sSup_Icc_sub_five_fourths
  exact ⟨c₃, hc₃, fun {n} {M} {P} hP {a} ha ↦
    h hP.one_le_bound hP.isDiskGrowth hP.norm_eval_zero ha⟩

end Papers.arxiv_2409_09553
