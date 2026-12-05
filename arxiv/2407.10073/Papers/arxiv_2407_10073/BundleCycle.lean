module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Guigues, Jiaming Liang, Renato D.
   C. Monteiro, "Universal subgradient and proximal bundle methods for convex and strongly
   convex hybrid composite optimization", arXiv:2407.10073 (v4),
   https://arxiv.org/abs/2407.10073. Original paper copyright (c) 2024-2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_10073.BundleUpdate

import PaperLib.Geometry.Convex.Jung
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# U-PB Inner-Cycle Index Bounds, Initial-Gap Estimates, and Serious-Cycle Guarantee

Logarithmic inner-iteration bounds, initial-gap estimates, and the serious-cycle stepsize guarantee
for the universal proximal bundle method (`U-PB`) on top of
`Papers.arxiv_2407_10073.BundleUpdate`:

1. **Logarithmic null-step index bound**: `cast_lt_one_add_upbUlam_mul_log_of_lt_tGap` and its
   global-index shifted form `cast_sub_lt_one_add_upbUlam_mul_log`, bounding the offset of any
   iterate with gap strictly above $(1 - \chi)\bar{\varepsilon} / 2$.
2. **Initial-gap bounds**: quadratic bound `tGap_zero_le_quad`, small-stepsize bound
   `tGap_zero_le_of_two_mul_lam_mul_le` (with guarded-division corollary
   `tGap_zero_le_of_lam_le_div`), and bounded-diameter bound `tGap_zero_le_of_hasDomDiameter`.
3. **Serious-cycle threshold guarantee**: `not_forall_lt_tGap_of_isUPBCycle_of_lam_le`,
   `exists_tGap_le_of_isUPBCycle_of_lam_le`, and the concrete Case-b proof-step counterexample
   `exists_hco_case_b_condtilupp_counterexample`.

## Main declarations

* `cast_lt_one_add_upbUlam_mul_log_of_lt_tGap`, `cast_sub_lt_one_add_upbUlam_mul_log`.
* `tGap_zero_le_quad`, `tGap_zero_le_of_two_mul_lam_mul_le`, `tGap_zero_le_of_lam_le_div`,
  `tGap_zero_le_of_hasDomDiameter`.
* `not_forall_lt_tGap_of_isUPBCycle_of_lam_le`, `exists_tGap_le_of_isUPBCycle_of_lam_le`,
  `exists_hco_case_b_condtilupp_counterexample`.

## Source correspondence

Read against `version4-JOTA_revision.tex` (`arXiv:2407.10073v4`):

* `\label{sec:proofupb}` & `\label{appendixupb}` (lines 2280–2455, 2935–3027):
  `\label{lem:tj}` (`cast_lt_one_add_upbUlam_mul_log_of_lt_tGap`,
  `cast_sub_lt_one_add_upbUlam_mul_log`), `\label{lem:tj2}` & `\label{ineqcrucialfirst}`
  (`tGap_zero_le_quad`, `tGap_zero_le_of_two_mul_lam_mul_le`, `tGap_zero_le_of_lam_le_div`,
  `tGap_zero_le_of_hasDomDiameter`), `\label{lemserious}` & `\label{condlambda}`
  (`not_forall_lt_tGap_of_isUPBCycle_of_lam_le`, `exists_tGap_le_of_isUPBCycle_of_lam_le`,
  `exists_hco_case_b_condtilupp_counterexample`).

## Formalization Notes

* In `arXiv:2407.10073v4`, Subsection 4.2, the proof of `\label{lemserious}` (lines 2438–2440)
  bounds $\frac{(M_f^2 + L_f^2 D^2 / 16)\overline{N}}{M_f^2 + \varepsilon L_f}$ by
  $1 + \frac{L_f^2 D^2 \overline{N}}{16 M_f^2}$ in Case b ($8\overline{N} > B$), which
  does not hold when $\overline{N} \ge 2$ and $L_f D / M_f$ is small (for example at $M_f = 1$,
  $L_f = 0$, $D = 1$, $\overline{N} = 9$, where $B = 8 < 72 = 8\overline{N}$ and the left-hand
  side is $9 > 1$; see `exists_hco_case_b_condtilupp_counterexample`). The statement of
  `\label{lemserious}` itself holds with the exact constant $B$ of `\eqref{defa}` for all
  $M_f > 0$, $L_f \ge 0$, $D \ge 0$, $\chi \in [0, 1)$, $\bar{\varepsilon} > 0$, and
  $\overline{N} \ge 1$;
  `exists_tGap_le_of_isUPBCycle_of_lam_le` establishes it via three cases: $8\overline{N} \le B$,
  $B < 8\overline{N}$ with $L_f D > \frac{7}{5} M_f$ (retaining $B$ in the logarithmic bound), and
  $B < 8\overline{N}$ with $L_f D \le \frac{7}{5} M_f$ (via Jung's enclosing-ball theorem and
  weighted Abel summation).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2407_10073

open Filter PaperLib.Optimization Set Topology
open scoped NNReal InnerProductSpace RealInnerProductSpace

/-! ### Logarithmic null-step index bound and initial-gap estimates -/

section CycleGapBounds

variable {n : ℕ}

/-- **Logarithmic upper bound on null-iteration indices.** If step `k ≤ m` of an `IsUPBCycle`
satisfies `(1 - χ) * εBar / 2 < tGap k`, then
`(k : ℝ) < (1 + upbUlam χ εBar Mf Lf lam) * Real.log (4 * tGap 0 / ((1 - χ) * εBar))`. -/
theorem cast_lt_one_add_upbUlam_mul_log_of_lt_tGap {f h : EuclideanSpace ℝ (Fin n) → EReal}
    {f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {Mf Lf : ℝ}
    (horacle : IsSubgradOracleOn f h f') (hhyb : IsHybridOracleOn h f' Mf Lf)
    {xc : EuclideanSpace ℝ (Fin n)} {lam χ εBar : ℝ} {m : ℕ}
    {fModel : ℕ → EuclideanSpace ℝ (Fin n) → EReal}
    {xIter : ℕ → EuclideanSpace ℝ (Fin n)}
    (hcyc : IsUPBCycle f h f' xc lam χ εBar m fModel xIter) {k : ℕ} (hk : k ≤ m)
    (ht : (1 - χ) * εBar / 2 < tGap f h xc lam χ fModel xIter k) :
    (k : ℝ) < (1 + upbUlam χ εBar Mf Lf lam) *
      Real.log (4 * tGap f h xc lam χ fModel xIter 0 / ((1 - χ) * εBar)) := by
  have h1χ : 0 < 1 - χ := sub_pos.mpr hcyc.chi_lt_one
  have hεBar : 0 < εBar := hcyc.epsBar_pos
  have hden : 0 < (1 - χ) * εBar := mul_pos h1χ hεBar
  have hu_nonneg : 0 ≤ upbUlam χ εBar Mf Lf lam :=
    upbUlam_nonneg hcyc.chi_lt_one hεBar hhyb.2.1 hcyc.lam_pos.le
  have h1u_pos : 0 < 1 + upbUlam χ εBar Mf Lf lam := by linarith
  cases k with
  | zero =>
    simp only [Nat.cast_zero]
    exact mul_pos h1u_pos (Real.log_pos ((one_lt_div hden).mpr (by linarith)))
  | succ l =>
    let τ : ℝ := upbTau χ εBar Mf Lf lam
    have hτ0 : 0 ≤ τ := upbTau_nonneg hu_nonneg
    have hgeom := tGap_sub_le_upbTau_pow_mul horacle hhyb hcyc hk
    have hpow_mul_gt : (1 - χ) * εBar / 4 <
        τ ^ (l + 1) * tGap f h xc lam χ fModel xIter 0 := by
      have hdrop := mul_le_mul_of_nonneg_left
        (show tGap f h xc lam χ fModel xIter 0 - (1 - χ) * εBar / 4 ≤
          tGap f h xc lam χ fModel xIter 0 by linarith [show 0 < (1 - χ) * εBar / 4 by positivity])
        (pow_nonneg hτ0 (l + 1))
      dsimp only [τ] at hdrop ⊢; linarith
    have hτ_pos : 0 < τ := by
      rcases eq_or_lt_of_le hτ0 with h0 | hpos
      · exfalso; rw [← h0, zero_pow (Nat.succ_ne_zero l), zero_mul] at hpow_mul_gt
        linarith [show 0 < (1 - χ) * εBar / 4 by positivity]
      · exact hpos
    have ht0_pos : 0 < tGap f h xc lam χ fModel xIter 0 := by
      by_contra hle; push Not at hle
      linarith [mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hτ0 (l + 1)) hle,
        show 0 < (1 - χ) * εBar / 4 by positivity]
    have hlog_pos := Real.log_pos ((one_lt_div hden).mpr (show (1 - χ) * εBar <
      4 * τ ^ (l + 1) * tGap f h xc lam χ fModel xIter 0 by linarith))
    have hsplit_arg :
        4 * τ ^ (l + 1) * tGap f h xc lam χ fModel xIter 0 / ((1 - χ) * εBar) =
          (4 * tGap f h xc lam χ fModel xIter 0 / ((1 - χ) * εBar)) * τ ^ (l + 1) := by ring
    rw [hsplit_arg, Real.log_mul (div_pos (by positivity) hden).ne' (pow_pos hτ_pos (l + 1)).ne',
      Real.log_pow] at hlog_pos
    have hlog_tau : Real.log τ ≤ -(1 / (1 + upbUlam χ εBar Mf Lf lam)) := by
      have hle := Real.log_le_sub_one_of_pos hτ_pos
      have hsub := one_sub_upbTau hu_nonneg
      dsimp only [τ] at hle; linarith
    have hmul_k := mul_le_mul_of_nonneg_left hlog_tau (Nat.cast_nonneg (l + 1))
    have hdiv_lt : ((l + 1 : ℕ) : ℝ) / (1 + upbUlam χ εBar Mf Lf lam) <
        Real.log (4 * tGap f h xc lam χ fModel xIter 0 / ((1 - χ) * εBar)) := by
      have hneg : ((l + 1 : ℕ) : ℝ) * -(1 / (1 + upbUlam χ εBar Mf Lf lam)) =
          -(((l + 1 : ℕ) : ℝ) / (1 + upbUlam χ εBar Mf Lf lam)) := by ring
      linarith
    rwa [div_lt_iff₀ h1u_pos, mul_comm] at hdiv_lt

/-- **Shifted global-index form of `cast_lt_one_add_upbUlam_mul_log_of_lt_tGap`** for a cycle
starting at global iteration index `i` and evaluated at `j ≥ i` (`j - i ≤ m`). -/
theorem cast_sub_lt_one_add_upbUlam_mul_log {f h : EuclideanSpace ℝ (Fin n) → EReal}
    {f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {Mf Lf : ℝ}
    (horacle : IsSubgradOracleOn f h f') (hhyb : IsHybridOracleOn h f' Mf Lf)
    {xc : EuclideanSpace ℝ (Fin n)} {lam χ εBar : ℝ} {i j m : ℕ} (hjm : j - i ≤ m)
    {fSeq : ℕ → EuclideanSpace ℝ (Fin n) → EReal}
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    (hcyc : IsUPBCycle f h f' xc lam χ εBar m (fun k ↦ fSeq (i + k)) (fun k ↦ xSeq (i + k)))
    (ht : (1 - χ) * εBar / 2 <
      tGap f h xc lam χ (fun k ↦ fSeq (i + k)) (fun k ↦ xSeq (i + k)) (j - i)) :
    ((j - i : ℕ) : ℝ) < (1 + upbUlam χ εBar Mf Lf lam) *
      Real.log (4 * tGap f h xc lam χ (fun k ↦ fSeq (i + k)) (fun k ↦ xSeq (i + k)) 0 /
        ((1 - χ) * εBar)) :=
  cast_lt_one_add_upbUlam_mul_log_of_lt_tGap horacle hhyb hcyc hjm ht

/-- **Initial-gap quadratic upper bound** at the start (`k = 0`) of any `IsUPBCycle`:
`tGap 0 ≤ 2 * Mf * ‖xIter 0 - xc‖ + (Lf / 2) * ‖xIter 0 - xc‖^2 -
((1 - χ) / (2 * lam)) * ‖xIter 0 - xc‖^2`. -/
theorem tGap_zero_le_quad {f h : EuclideanSpace ℝ (Fin n) → EReal}
    {f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {Mf Lf : ℝ}
    (horacle : IsSubgradOracleOn f h f') (hhyb : IsHybridOracleOn h f' Mf Lf)
    {xc : EuclideanSpace ℝ (Fin n)} {lam χ εBar : ℝ} {m : ℕ}
    {fModel : ℕ → EuclideanSpace ℝ (Fin n) → EReal}
    {xIter : ℕ → EuclideanSpace ℝ (Fin n)}
    (hcyc : IsUPBCycle f h f' xc lam χ εBar m fModel xIter) :
    tGap f h xc lam χ fModel xIter 0 ≤
      2 * Mf * ‖xIter 0 - xc‖ + (Lf / 2) * ‖xIter 0 - xc‖ ^ 2 -
        ((1 - χ) / (2 * lam)) * ‖xIter 0 - xc‖ ^ 2 := by
  have hx0 : h (xIter 0) ≠ ⊤ := hcyc.xIter_ne_top horacle (Nat.zero_le m)
  have hfx0 : f (xIter 0) ≠ ⊤ := horacle.2.2.1 hx0
  obtain ⟨hmf0_cpc, hmf0_le⟩ := hcyc.isClosedProperConvex_and_le (Nat.zero_le m)
  have hmfx0 : fModel 0 (xIter 0) ≠ ⊤ := ne_top_of_le_ne_top hfx0 (hmf0_le (xIter 0))
  have hlin_le : linearization f (f' xc) xc (xIter 0) ≤ (fModel 0 (xIter 0)).toReal := by
    have h1 := hcyc.linearization_le_zero (xIter 0)
    rwa [← EReal.coe_toReal hmfx0 (hmf0_cpc.ne_bot _), EReal.coe_le_coe_iff] at h1
  have hhyb0 := toReal_sub_linearization_le_of_isHybridOracleOn horacle hhyb hx0 hcyc.xc_ne_top
  rw [tGap_apply, phiBar_zero, mVal_apply]; simp only [Pi.add_apply]
  rw [EReal.toReal_add hfx0 (horacle.1.ne_bot _) hx0 (horacle.2.1.ne_bot _),
    EReal.toReal_add hmfx0 (hmf0_cpc.ne_bot _) hx0 (horacle.2.1.ne_bot _)]
  have hquad_sub : χ / (2 * lam) * ‖xIter 0 - xc‖ ^ 2 - ‖xIter 0 - xc‖ ^ 2 / (2 * lam) =
      -((1 - χ) / (2 * lam)) * ‖xIter 0 - xc‖ ^ 2 := by ring
  linarith

/-- **Initial-gap bound for small stepsize (`2 * lam * Lf ≤ 1 - χ`).** At the start of an
`IsUPBCycle`, if `2 * lam * Lf ≤ 1 - χ`, then `tGap 0 ≤ 4 * lam * Mf^2 / (1 - χ)`. -/
theorem tGap_zero_le_of_two_mul_lam_mul_le {f h : EuclideanSpace ℝ (Fin n) → EReal}
    {f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {Mf Lf : ℝ}
    (horacle : IsSubgradOracleOn f h f') (hhyb : IsHybridOracleOn h f' Mf Lf)
    {xc : EuclideanSpace ℝ (Fin n)} {lam χ εBar : ℝ} {m : ℕ}
    {fModel : ℕ → EuclideanSpace ℝ (Fin n) → EReal}
    {xIter : ℕ → EuclideanSpace ℝ (Fin n)}
    (hcyc : IsUPBCycle f h f' xc lam χ εBar m fModel xIter)
    (hlam_le : 2 * lam * Lf ≤ 1 - χ) :
    tGap f h xc lam χ fModel xIter 0 ≤ 4 * lam * Mf ^ 2 / (1 - χ) := by
  have hq := tGap_zero_le_quad horacle hhyb hcyc
  have hlam : 0 < lam := hcyc.lam_pos
  have h1χ : 0 < 1 - χ := sub_pos.mpr hcyc.chi_lt_one
  let d : ℝ := ‖xIter 0 - xc‖
  have hcoeff : Lf / 2 - (1 - χ) / (2 * lam) ≤ -((1 - χ) / (4 * lam)) := by
    have hdiv := (le_div_iff₀' (by positivity : 0 < 2 * lam)).mpr
      (by linarith : 2 * lam * Lf ≤ 1 - χ)
    have hsplit : (1 - χ) / (2 * lam) = 2 * ((1 - χ) / (4 * lam)) := by
      field_simp [hlam.ne']; ring
    linarith
  have hd_step := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg d)
  have hmax : 2 * Mf * d - ((1 - χ) / (4 * lam)) * d ^ 2 ≤ 4 * lam * Mf ^ 2 / (1 - χ) := by
    have hdiff : 4 * lam * Mf ^ 2 / (1 - χ) - (2 * Mf * d - ((1 - χ) / (4 * lam)) * d ^ 2) =
        ((1 - χ) * d - 4 * lam * Mf) ^ 2 / (4 * lam * (1 - χ)) := by
      field_simp [hlam.ne', h1χ.ne']; ring
    linarith [show 0 ≤ ((1 - χ) * d - 4 * lam * Mf) ^ 2 / (4 * lam * (1 - χ)) by positivity]
  dsimp only [d] at hd_step hmax; linarith

/-- Guarded-division specialization of `tGap_zero_le_of_two_mul_lam_mul_le` when `0 < Lf` and
`lam ≤ (1 - χ) / (2 * Lf)`. -/
theorem tGap_zero_le_of_lam_le_div {f h : EuclideanSpace ℝ (Fin n) → EReal}
    {f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {Mf Lf : ℝ}
    (horacle : IsSubgradOracleOn f h f') (hhyb : IsHybridOracleOn h f' Mf Lf)
    {xc : EuclideanSpace ℝ (Fin n)} {lam χ εBar : ℝ} {m : ℕ}
    {fModel : ℕ → EuclideanSpace ℝ (Fin n) → EReal}
    {xIter : ℕ → EuclideanSpace ℝ (Fin n)}
    (hcyc : IsUPBCycle f h f' xc lam χ εBar m fModel xIter)
    (hLf : 0 < Lf) (hlam_le : lam ≤ (1 - χ) / (2 * Lf)) :
    tGap f h xc lam χ fModel xIter 0 ≤ 4 * lam * Mf ^ 2 / (1 - χ) :=
  tGap_zero_le_of_two_mul_lam_mul_le horacle hhyb hcyc
    (by linarith [(le_div_iff₀ (by positivity : 0 < 2 * Lf)).mp hlam_le])

/-- **Initial-gap bound under bounded effective-domain diameter `HasDomDiameter h D`** for any
`0 < lam`: `tGap 0 ≤ lam * (16 * Mf^2 + Lf^2 * D^2) / (4 * (1 - χ))` and
`tGap 0 ≤ 2 * Mf * D + (Lf / 2) * D^2`. -/
theorem tGap_zero_le_of_hasDomDiameter {f h : EuclideanSpace ℝ (Fin n) → EReal}
    {f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {Mf Lf D : ℝ}
    (horacle : IsSubgradOracleOn f h f') (hhyb : IsHybridOracleOn h f' Mf Lf)
    (hdom : HasDomDiameter h D)
    {xc : EuclideanSpace ℝ (Fin n)} {lam χ εBar : ℝ} {m : ℕ}
    {fModel : ℕ → EuclideanSpace ℝ (Fin n) → EReal}
    {xIter : ℕ → EuclideanSpace ℝ (Fin n)}
    (hcyc : IsUPBCycle f h f' xc lam χ εBar m fModel xIter) :
    tGap f h xc lam χ fModel xIter 0 ≤
        lam * (16 * Mf ^ 2 + Lf ^ 2 * D ^ 2) / (4 * (1 - χ)) ∧
      tGap f h xc lam χ fModel xIter 0 ≤ 2 * Mf * D + (Lf / 2) * D ^ 2 := by
  have hq := tGap_zero_le_quad horacle hhyb hcyc
  have hd_le_D := hdom.2 (xIter 0) xc (hcyc.xIter_ne_top horacle (Nat.zero_le m)) hcyc.xc_ne_top
  let d : ℝ := ‖xIter 0 - xc‖
  have hd_nonneg : 0 ≤ d := norm_nonneg _
  have hLf_nonneg : 0 ≤ Lf := hhyb.2.1
  have hlam : 0 < lam := hcyc.lam_pos
  have h1χ : 0 < 1 - χ := sub_pos.mpr hcyc.chi_lt_one
  have hLf_d : (Lf / 2) * d ^ 2 ≤ (Lf * D / 2) * d := by
    have hmul := mul_le_mul_of_nonneg_left hd_le_D
      (mul_nonneg (by positivity : (0 : ℝ) ≤ Lf / 2) hd_nonneg)
    linarith [show (Lf / 2) * d * d = (Lf / 2) * d ^ 2 by ring,
      show (Lf / 2) * d * D = (Lf * D / 2) * d by ring]
  constructor
  · let b0 : ℝ := 2 * Mf + Lf * D / 2
    have hpeak : b0 * d - ((1 - χ) / (2 * lam)) * d ^ 2 ≤ b0 ^ 2 * lam / (2 * (1 - χ)) := by
      have hdiff : b0 ^ 2 * lam / (2 * (1 - χ)) - (b0 * d - ((1 - χ) / (2 * lam)) * d ^ 2) =
          ((1 - χ) * d - lam * b0) ^ 2 / (2 * lam * (1 - χ)) := by
        field_simp [hlam.ne', h1χ.ne']; ring
      linarith [show 0 ≤ ((1 - χ) * d - lam * b0) ^ 2 / (2 * lam * (1 - χ)) by positivity]
    have hsq_split : b0 ^ 2 ≤ (16 * Mf ^ 2 + Lf ^ 2 * D ^ 2) / 2 := by
      dsimp only [b0]; nlinarith [sq_nonneg (4 * Mf - Lf * D)]
    have hbound : b0 ^ 2 * lam / (2 * (1 - χ)) ≤
        lam * (16 * Mf ^ 2 + Lf ^ 2 * D ^ 2) / (4 * (1 - χ)) := by
      have hmul := mul_le_mul_of_nonneg_right hsq_split (by positivity : 0 ≤ lam / (2 * (1 - χ)))
      have heq1 : b0 ^ 2 * (lam / (2 * (1 - χ))) = b0 ^ 2 * lam / (2 * (1 - χ)) := by ring
      have heq2 : ((16 * Mf ^ 2 + Lf ^ 2 * D ^ 2) / 2) * (lam / (2 * (1 - χ))) =
          lam * (16 * Mf ^ 2 + Lf ^ 2 * D ^ 2) / (4 * (1 - χ)) := by field_simp [h1χ.ne']; ring
      linarith
    dsimp only [b0, d] at hpeak hLf_d; linarith
  · have h1 := mul_le_mul_of_nonneg_left hd_le_D (show 0 ≤ 2 * Mf by linarith [hhyb.1])
    have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd_nonneg hd_le_D 2)
      (show 0 ≤ Lf / 2 by positivity)
    have h3 : 0 ≤ ((1 - χ) / (2 * lam)) * d ^ 2 := by positivity
    dsimp only [d] at h1 h2 h3; linarith

end CycleGapBounds

/-! ### Serious-cycle stepsize guarantee -/

section SeriousCycleGuarantee

private lemma log_le_div_add_sub_two {q a : ℝ} (hq : 0 < q) (ha : 0 < a) :
    Real.log q ≤ q / a + a - 2 := by
  have h1 := Real.log_le_sub_one_of_pos (div_pos hq ha)
  have h2 := Real.log_le_sub_one_of_pos ha
  rw [Real.log_div hq.ne' ha.ne'] at h1; linarith

private lemma log_ge_two_sub_sub_inv {z b : ℝ} (hz : 0 < z) (hb : 0 < b) :
    2 - b - 1 / (b * z) ≤ Real.log z := by
  have h := log_le_div_add_sub_two (inv_pos.mpr hz) hb
  rw [Real.log_inv] at h
  have hinv : z⁻¹ / b = 1 / (b * z) := by field_simp [hz.ne', hb.ne']
  linarith

private lemma inv_convex_comb_le {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : 0 < x) (hy : 0 < y) :
    1 / (a * x + b * y) ≤ a * (1 / x) + b * (1 / y) := by
  have hm : 0 < min x y := lt_min hx hy
  have hden : 0 < a * x + b * y := by nlinarith [min_le_left x y, min_le_right x y]
  have hdiff : a * (1 / x) + b * (1 / y) - 1 / (a * x + b * y) =
      a * b * (x - y) ^ 2 / (x * y * (a * x + b * y)) := by
    field_simp [hx.ne', hy.ne', hden.ne']
    nlinarith [show a ^ 2 * (x * y) + b ^ 2 * (x * y) + 2 * a * b * (x * y) = x * y by
      calc a ^ 2 * (x * y) + b ^ 2 * (x * y) + 2 * a * b * (x * y)
          = (a + b) ^ 2 * (x * y) := by ring
        _ = x * y := by rw [hab, one_pow, one_mul]]
  linarith [show 0 ≤ a * b * (x - y) ^ 2 / (x * y * (a * x + b * y)) by positivity]

private lemma case2_z2_poly_nonneg {ds du : ℝ} (hds : 0 ≤ ds) (hdu : 0 ≤ du) :
    let s : ℝ := ds + 2; let u : ℝ := du + 49 / 400
    let Y : ℝ := 1 + u * s; let W : ℝ := 8 + 20 * u * s
    0 ≤ 60 * Y * W ^ 2 * (s - 1 - (1 + 4 * s * (Y / W)) *
      (1 / (12 * (Y / W)) - 22 / 15 + (20 / 3) * s * (1 + u) / W)) := by
  dsimp only
  have hY : 0 < 1 + (du + 49 / 400) * (ds + 2) := by positivity
  have hW : 0 < 8 + 20 * (du + 49 / 400) * (ds + 2) := by positivity
  have hident : 60 * (1 + (du + 49 / 400) * (ds + 2)) * (8 + 20 * (du + 49 / 400) * (ds + 2)) ^ 2 *
      (ds + 2 - 1 - (1 + 4 * (ds + 2) * ((1 + (du + 49 / 400) * (ds + 2)) /
        (8 + 20 * (du + 49 / 400) * (ds + 2)))) *
        (1 / (12 * ((1 + (du + 49 / 400) * (ds + 2)) / (8 + 20 * (du + 49 / 400) * (ds + 2)))) -
          22 / 15 + (20 / 3) * (ds + 2) * (1 + (du + 49 / 400)) /
            (8 + 20 * (du + 49 / 400) * (ds + 2)))) =
      ((4026051 / 25000 : ℝ) + (32919519 / 50000) * ds + (39777851 / 100000) * ds ^ 2 +
        (36245349 / 200000) * ds ^ 3 + (3080483 / 200000) * ds ^ 4) +
      du * ((4662834 / 125 : ℝ) + (9062653 / 125) * ds + (10248257 / 250) * ds ^ 2 +
        (4090223 / 500) * ds ^ 3 + (286601 / 500) * ds ^ 4) +
      du ^ 2 * ((560416 / 5 : ℝ) + (1482192 / 5) * ds + (1187464 / 5) * ds ^ 2 +
        (356028 / 5) * ds ^ 3 + (31396 / 5) * ds ^ 4) +
      du ^ 3 * ((48640 : ℝ) + 244480 * ds + 293760 * ds ^ 2 + 134720 * ds ^ 3 +
        21440 * ds ^ 4) := by
    field_simp [hY.ne', hW.ne']; ring
  rw [hident]; positivity

private lemma case2_log_bound {s u B : ℝ} (hs : 2 ≤ s) (hu : (49 / 400 : ℝ) ≤ u)
    (hB_eq : B = 8 + 12 * Real.log (1 + u * s)) (hB_lt : B < 8 * s) :
    (1 + 4 * s / B) * Real.log ((8 * s / B) * (1 + u)) ≤ s - 1 := by
  have hs_pos : 0 < s := by linarith
  have hu_pos : 0 < u := by linarith
  let Y : ℝ := 1 + u * s
  have hY_pos : 0 < Y := by dsimp only [Y]; positivity
  have hW_pos : 0 < 8 + 20 * u * s := by positivity
  have hB_ge_lb : (8 + 20 * u * s) / Y ≤ B := by
    have hlog := Real.one_sub_inv_le_log_of_pos hY_pos
    have hident : 8 + 12 * (1 - Y⁻¹) = (8 + 20 * u * s) / Y := by
      dsimp only [Y]; field_simp [hY_pos.ne']; ring
    linarith
  have hB_pos : 0 < B := lt_of_lt_of_le (by positivity) hB_ge_lb
  let Z : ℝ := B⁻¹
  let Z1 : ℝ := 1 / (8 * s)
  let Z2 : ℝ := Y / (8 + 20 * u * s)
  have hZ_pos : 0 < Z := inv_pos.mpr hB_pos
  have hZ1_pos : 0 < Z1 := by dsimp only [Z1]; positivity
  have hZ2_pos : 0 < Z2 := div_pos hY_pos hW_pos
  have hZ1 : Z1 ≤ Z := by dsimp only [Z, Z1]; rw [one_div]; exact inv_anti₀ hB_pos hB_lt.le
  have hZ2 : Z ≤ Z2 := by
    dsimp only [Z, Z2]; have h := inv_anti₀ (div_pos hW_pos hY_pos) hB_ge_lb; rwa [inv_div] at h
  let G : ℝ → ℝ := fun z ↦
    (1 + 4 * s * z) * (1 / (12 * z) - 22 / 15 + (20 / 3) * s * (1 + u) / Y * z)
  have hlog_le : Real.log ((8 * s / B) * (1 + u)) ≤
      1 / (12 * Z) - 22 / 15 + (20 / 3) * s * (1 + u) / Y * Z := by
    let q : ℝ := (8 * s / B) * (1 + u) / Y
    have hq_pos : 0 < q := by dsimp only [q]; positivity
    have hsplit : Real.log ((8 * s / B) * (1 + u)) = Real.log Y + Real.log q := by
      rw [← Real.log_mul hY_pos.ne' hq_pos.ne']; congr 1; dsimp only [q]; field_simp [hY_pos.ne']
    have hlog_Y : Real.log Y = (B - 8) / 12 := by dsimp only [Y]; linarith
    have hlog_q := log_le_div_add_sub_two hq_pos (show (0 : ℝ) < 6 / 5 by norm_num)
    have hcalc : (B - 8) / 12 + (q / (6 / 5) + 6 / 5 - 2) =
        1 / (12 * Z) - 22 / 15 + (20 / 3) * s * (1 + u) / Y * Z := by
      dsimp only [q, Z]; field_simp [hB_pos.ne', hY_pos.ne']; ring
    linarith
  have hmul_le : (1 + 4 * s / B) * Real.log ((8 * s / B) * (1 + u)) ≤ G Z := by
    rw [show 1 + 4 * s / B = 1 + 4 * s * Z by dsimp only [Z]; ring]
    exact mul_le_mul_of_nonneg_left hlog_le (by positivity)
  suffices hGZ : G Z ≤ s - 1 by linarith
  have hconv_G : G Z ≤ max (G Z1) (G Z2) := by
    by_cases hZeq : Z1 = Z2
    · rw [le_antisymm (hZeq ▸ hZ2) hZ1]; exact le_max_left _ _
    · have hZ12 : Z1 < Z2 := lt_of_le_of_ne (hZ1.trans hZ2) hZeq
      let α : ℝ := (Z2 - Z) / (Z2 - Z1); let β : ℝ := (Z - Z1) / (Z2 - Z1)
      have hα0 : 0 ≤ α := div_nonneg (sub_nonneg.mpr hZ2) (sub_pos.mpr hZ12).le
      have hβ0 : 0 ≤ β := div_nonneg (sub_nonneg.mpr hZ1) (sub_pos.mpr hZ12).le
      have hαβ : α + β = 1 := by dsimp only [α, β]; field_simp [(sub_pos.mpr hZ12).ne']; ring
      have hZ_comb : Z = α * Z1 + β * Z2 := by
        dsimp only [α, β]; field_simp [(sub_pos.mpr hZ12).ne']; ring
      have hinv_conv : 1 / Z ≤ α * (1 / Z1) + β * (1 / Z2) :=
        hZ_comb ▸ inv_convex_comb_le hα0 hβ0 hαβ hZ1_pos hZ2_pos
      have hsq_conv : Z ^ 2 ≤ α * Z1 ^ 2 + β * Z2 ^ 2 := by
        rw [hZ_comb]
        have hdiff : α * Z1 ^ 2 + β * Z2 ^ 2 - (α * Z1 + β * Z2) ^ 2 =
            α * β * (Z1 - Z2) ^ 2 := by linear_combination (α * Z1 ^ 2 + β * Z2 ^ 2) * hαβ.symm
        linarith [show 0 ≤ α * β * (Z1 - Z2) ^ 2 by positivity]
      have hG_exp : ∀ z, z ≠ 0 → G z = (1 / 12) * (1 / z) + (s / 3 - 22 / 15) +
            ((20 / 3) * s * (1 + u) / Y - 88 * s / 15) * z +
            ((80 / 3) * s ^ 2 * (1 + u) / Y) * z ^ 2 := fun z hz ↦ by
        dsimp only [G]; field_simp [hz, hY_pos.ne']; ring
      have hG_comb : G Z ≤ α * G Z1 + β * G Z2 := by
        rw [hG_exp Z hZ_pos.ne', hG_exp Z1 hZ1_pos.ne', hG_exp Z2 hZ2_pos.ne']
        have h1 := mul_le_mul_of_nonneg_left hinv_conv (show (0 : ℝ) ≤ 1 / 12 by norm_num)
        have h2 := mul_le_mul_of_nonneg_left hsq_conv
          (show 0 ≤ (80 / 3) * s ^ 2 * (1 + u) / Y by positivity)
        have hlin : (s / 3 - 22 / 15) = α * (s / 3 - 22 / 15) + β * (s / 3 - 22 / 15) := by
          linear_combination (s / 3 - 22 / 15) * hαβ.symm
        have hlin2 : ((20 / 3) * s * (1 + u) / Y - 88 * s / 15) * Z =
            α * (((20 / 3) * s * (1 + u) / Y - 88 * s / 15) * Z1) +
            β * (((20 / 3) * s * (1 + u) / Y - 88 * s / 15) * Z2) := by rw [hZ_comb]; ring
        linarith
      have hsum : α * max (G Z1) (G Z2) + β * max (G Z1) (G Z2) = max (G Z1) (G Z2) := by
        linear_combination max (G Z1) (G Z2) * hαβ
      nlinarith [le_max_left (G Z1) (G Z2), le_max_right (G Z1) (G Z2)]
  refine hconv_G.trans (max_le ?_ ?_)
  · have hident1 : 20 * Y * (s - 1 - G Z1) = u * (24 * s - 25) - 1 := by
      dsimp only [G, Z1, Y]; field_simp [hs_pos.ne', hY_pos.ne']; ring
    linarith [nonneg_of_mul_nonneg_right
      (show 0 ≤ 20 * Y * (s - 1 - G Z1) by rw [hident1]; nlinarith) (show 0 < 20 * Y by positivity)]
  · have hp := case2_z2_poly_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hu)
    dsimp only at hp; rw [sub_add_cancel, sub_add_cancel] at hp
    have hGZ2 : G Z2 = (1 + 4 * s * (Y / (8 + 20 * u * s))) *
        (1 / (12 * (Y / (8 + 20 * u * s))) - 22 / 15 +
          (20 / 3) * s * (1 + u) / (8 + 20 * u * s)) := by
      dsimp only [G, Z2, Y]; field_simp [hY_pos.ne', hW_pos.ne']
    rw [← hGZ2] at hp
    linarith [nonneg_of_mul_nonneg_right hp (show 0 < 60 * Y * (8 + 20 * u * s) ^ 2 by positivity)]

private lemma abel_step_poly_bound {l : ℕ} (hl : 1 ≤ l) :
    (8 * (l : ℝ) + 45) ^ 2 / ((4 * (l : ℝ) + 5) * ((l : ℝ) + 9)) +
      64 / (8 * ((l - 1 : ℕ) : ℝ) + 45) ≤
      19 + 177 * (1 / ((l : ℝ) + 2) - 1 / ((l : ℝ) + 3)) := by
  let dl : ℝ := (l : ℝ) - 1
  have hdl : 0 ≤ dl := sub_nonneg.mpr (by exact_mod_cast hl)
  rw [Nat.cast_sub hl, Nat.cast_one]
  have hD1 : 0 < (4 * (l : ℝ) + 5) * ((l : ℝ) + 9) := by positivity
  have hD2 : 0 < 8 * ((l : ℝ) - 1) + 45 := by linarith [show (1 : ℝ) ≤ (l : ℝ) by exact_mod_cast hl]
  have hden : 0 < ((4 * (l : ℝ) + 5) * ((l : ℝ) + 9)) * (8 * ((l : ℝ) - 1) + 45) *
      (((l : ℝ) + 2) * ((l : ℝ) + 3)) := by positivity
  have hdiff : ((4 * (l : ℝ) + 5) * ((l : ℝ) + 9)) * (8 * ((l : ℝ) - 1) + 45) *
      (((l : ℝ) + 2) * ((l : ℝ) + 3)) *
      ((19 + 177 * (1 / ((l : ℝ) + 2) - 1 / ((l : ℝ) + 3))) -
        ((8 * (l : ℝ) + 45) ^ 2 / ((4 * (l : ℝ) + 5) * ((l : ℝ) + 9)) +
          64 / (8 * ((l : ℝ) - 1) + 45))) =
      54270 + 32904 * dl + 54 * dl ^ 2 + 5259 * dl ^ 3 + 1620 * dl ^ 4 + 96 * dl ^ 5 := by
    have hl_eq : (l : ℝ) = dl + 1 := by dsimp only [dl]; ring
    field_simp [hD1.ne', hD2.ne', (show (l : ℝ) + 2 ≠ 0 by positivity),
      (show (l : ℝ) + 3 ≠ 0 by positivity)]
    rw [hl_eq]; ring
  have hnn : 0 ≤ ((4 * (l : ℝ) + 5) * ((l : ℝ) + 9)) * (8 * ((l : ℝ) - 1) + 45) *
      (((l : ℝ) + 2) * ((l : ℝ) + 3)) *
      ((19 + 177 * (1 / ((l : ℝ) + 2) - 1 / ((l : ℝ) + 3))) -
        ((8 * (l : ℝ) + 45) ^ 2 / ((4 * (l : ℝ) + 5) * ((l : ℝ) + 9)) +
          64 / (8 * ((l : ℝ) - 1) + 45))) := by rw [hdiff]; positivity
  linarith [nonneg_of_mul_nonneg_right hnn hden]

private lemma case3_poly_nonneg {ds ux vx : ℝ} (hds : 0 ≤ ds) (hux : 0 ≤ ux) (hvx : 0 ≤ vx)
    (huv : ux + vx = 1) :
    let s : ℝ := ds + 2; let x : ℝ := (7 / 5) * ux
    0 ≤ 16 * (608 + 119 * x ^ 2 * s) * (4 * s + 1) * (s + 8) * (s + 1) -
      21 * (2 + x) ^ 2 * s * (27 * s ^ 2 + 167 * s - 37) * (16 + x ^ 2 * s) := by
  dsimp only
  have hdecomp : 16 * (608 + 119 * ((7 / 5 : ℝ) * ux) ^ 2 * (ds + 2)) * (4 * (ds + 2) + 1) *
      (ds + 2 + 8) * (ds + 2 + 1) -
      21 * (2 + (7 / 5 : ℝ) * ux) ^ 2 * (ds + 2) *
        (27 * (ds + 2) ^ 2 + 167 * (ds + 2) - 37) *
        (16 + ((7 / 5 : ℝ) * ux) ^ 2 * (ds + 2)) =
      2080 * (ds ^ 2 - 18) ^ 2 * ux ^ 4 + 6000 * ds * (ds - 7 / 2) ^ 2 * ux ^ 4 +
      10000 * ds ^ 2 * (ds * ux - 3 * vx) ^ 2 * vx ^ 2 +
      1000 * ds * (ds * ux - 10 * vx) ^ 2 * vx ^ 2 +
      25000 * ds * ux ^ 2 * vx ^ 2 * (ds - 2) ^ 2 +
      vx ^ 4 * (1537920 + 922016 * ds + 61232 * ds ^ 2 + 2624 * ds ^ 3) +
      ux * vx ^ 3 * (4627584 + 2291136 * ds + (29408 / 5) * ds ^ 2 + (98464 / 5) * ds ^ 3) +
      ux ^ 2 * vx ^ 2 * ((29351376 / 5) + (58526384 / 25) * ds + (38764 / 5) * ds ^ 2 +
        (349828 / 25) * ds ^ 3 + (12052 / 25) * ds ^ 4) +
      ux ^ 3 * vx * ((90901872 / 25) + (7349088 / 5) * ds + (11374844 / 125) * ds ^ 2 +
        (15390484 / 125) * ds ^ 3 + (1842596 / 125) * ds ^ 4) +
      ux ^ 4 * ((6356556 / 125) + (618756 / 125) * ds + (2905647 / 625) * ds ^ 2 +
        (2063477 / 625) * ds ^ 3 + (313 / 625) * ds ^ 4) := by
    rw [show vx = 1 - ux by linarith]; ring
  rw [hdecomp]; positivity

private lemma case3_final_ratio_le {s x B : ℝ} (hs : 2 ≤ s) (hx0 : 0 ≤ x) (hx1 : x ≤ 7 / 5)
    (hB_eq : B = 8 + 12 * Real.log (1 + x ^ 2 * s / 16)) :
    (1 + x / 2) ^ 2 * (s / B) * ((27 * s ^ 2 + 167 * s - 37) / ((4 * s + 1) * (s + 8) * (s + 1)))
      ≤ 1 := by
  let y : ℝ := x ^ 2 * s / 16
  have hy0 : 0 ≤ y := by dsimp only [y]; positivity
  have h1y : 0 < 1 + y := by linarith
  have hB_ge : 4 * (38 + 119 * y) / (21 * (1 + y)) ≤ B := by
    have hlog := log_ge_two_sub_sub_inv h1y (show (0 : ℝ) < 7 / 9 by norm_num)
    have hident : 8 + 12 * (2 - 7 / 9 - 1 / ((7 / 9) * (1 + y))) =
        4 * (38 + 119 * y) / (21 * (1 + y)) := by field_simp [h1y.ne']; ring
    linarith
  have hB_pos : 0 < B := lt_of_lt_of_le (by positivity) hB_ge
  have hpoly : 0 ≤ 16 * (608 + 119 * x ^ 2 * s) * (4 * s + 1) * (s + 8) * (s + 1) -
      21 * (2 + x) ^ 2 * s * (27 * s ^ 2 + 167 * s - 37) * (16 + x ^ 2 * s) := by
    have hp := case3_poly_nonneg (sub_nonneg.mpr hs)
      (show 0 ≤ (5 / 7 : ℝ) * x by positivity)
      (show 0 ≤ (5 / 7 : ℝ) * (7 / 5 - x) by linarith) (by ring)
    dsimp only at hp
    rwa [sub_add_cancel, show (7 / 5 : ℝ) * ((5 / 7 : ℝ) * x) = x by ring] at hp
  have hB_mul : (1 + x / 2) ^ 2 * s * (27 * s ^ 2 + 167 * s - 37) ≤
      B * ((4 * s + 1) * (s + 8) * (s + 1)) := by
    have hstep1 : (1 + x / 2) ^ 2 * s * (27 * s ^ 2 + 167 * s - 37) ≤
        (4 * (38 + 119 * y) / (21 * (1 + y))) * ((4 * s + 1) * (s + 8) * (s + 1)) := by
      have heq : 1344 * (1 + y) *
          ((4 * (38 + 119 * y) / (21 * (1 + y))) * ((4 * s + 1) * (s + 8) * (s + 1)) -
            (1 + x / 2) ^ 2 * s * (27 * s ^ 2 + 167 * s - 37)) =
          16 * (608 + 119 * x ^ 2 * s) * (4 * s + 1) * (s + 8) * (s + 1) -
            21 * (2 + x) ^ 2 * s * (27 * s ^ 2 + 167 * s - 37) * (16 + x ^ 2 * s) := by
        dsimp only [y]; field_simp [h1y.ne']; ring
      have hnn : 0 ≤ 1344 * (1 + y) *
          ((4 * (38 + 119 * y) / (21 * (1 + y))) * ((4 * s + 1) * (s + 8) * (s + 1)) -
            (1 + x / 2) ^ 2 * s * (27 * s ^ 2 + 167 * s - 37)) := by rw [heq]; exact hpoly
      linarith [nonneg_of_mul_nonneg_right hnn (show 0 < 1344 * (1 + y) by positivity)]
    linarith [mul_le_mul_of_nonneg_right hB_ge
      (show 0 ≤ (4 * s + 1) * (s + 8) * (s + 1) by positivity)]
  have hden_all : 0 < B * ((4 * s + 1) * (s + 8) * (s + 1)) := by positivity
  have hdiv := (div_le_one hden_all).mpr hB_mul
  have hlhs_eq : (1 + x / 2) ^ 2 * (s / B) *
      ((27 * s ^ 2 + 167 * s - 37) / ((4 * s + 1) * (s + 8) * (s + 1))) =
      ((1 + x / 2) ^ 2 * s * (27 * s ^ 2 + 167 * s - 37)) /
        (B * ((4 * s + 1) * (s + 8) * (s + 1))) := by
    field_simp [hB_pos.ne', (show (4 * s + 1) * (s + 8) * (s + 1) ≠ 0 by positivity)]
  linarith

private lemma abel_sum_by_parts (v : ℕ → ℝ) (p : ℕ) :
    ∑ l ∈ Finset.range (p + 1), (8 * (l : ℝ) + 45) * (v (l + 1) - v l) =
      (8 * (p : ℝ) + 45) * v (p + 1) - 45 * v 0 - ∑ k ∈ Finset.Ico 1 (p + 1), 8 * v k := by
  induction p with
  | zero => simp; ring
  | succ q ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_Ico_succ_top (Nat.succ_le_succ (Nat.zero_le q))]
    push_cast; ring

private lemma case3_jung_center {n : ℕ}
    {h : EuclideanSpace ℝ (Fin n) → EReal}
    {f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {Mf Lf D : ℝ}
    (hhyb : IsHybridOracleOn h f' Mf Lf) (hMf : 0 < Mf) (hdom : HasDomDiameter h D)
    {xc : EuclideanSpace ℝ (Fin n)} (NBar : ℕ) (xIter : ℕ → EuclideanSpace ℝ (Fin n))
    (hxc : h xc ≠ ⊤) (hxk : ∀ k < NBar, h (xIter k) ≠ ⊤) :
    ∃ c : EuclideanSpace ℝ (Fin n),
      ‖f' xc - c‖ ≤ Real.sqrt 2 * (Mf + (1 / 2 : ℝ) * Lf * D) ∧
      ∀ k < NBar, ‖f' (xIter k) - c‖ ≤ Real.sqrt 2 * (Mf + (1 / 2 : ℝ) * Lf * D) := by
  classical
  let M : ℝ := Mf + (1 / 2 : ℝ) * Lf * D
  have hM : 0 < M := by dsimp only [M]; have := hhyb.2.1; have := hdom.1; positivity
  let Afin : Finset (EuclideanSpace ℝ (Fin n)) :=
    insert (f' xc) ((Finset.range NBar).image (fun k ↦ f' (xIter k)))
  have hA_ne : (Afin : Set (EuclideanSpace ℝ (Fin n))).Nonempty :=
    ⟨f' xc, Finset.mem_coe.mpr (Finset.mem_insert_self _ _)⟩
  have hA_bdd : Bornology.IsBounded (Afin : Set (EuclideanSpace ℝ (Fin n))) :=
    Afin.finite_toSet.isBounded
  have hdiam_le : Metric.diam (Afin : Set (EuclideanSpace ℝ (Fin n))) ≤ 2 * M := by
    refine Metric.diam_le_of_forall_dist_le (by positivity) fun g₁ hg₁ g₂ hg₂ ↦ ?_
    have hex : ∀ g ∈ (Afin : Set (EuclideanSpace ℝ (Fin n))), ∃ z, h z ≠ ⊤ ∧ g = f' z := by
      intro g hg; rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_image] at hg
      rcases hg with rfl | ⟨k, hk, rfl⟩
      · exact ⟨xc, hxc, rfl⟩
      · exact ⟨xIter k, hxk k (Finset.mem_range.mp hk), rfl⟩
    obtain ⟨z₁, hz₁, rfl⟩ := hex g₁ hg₁; obtain ⟨z₂, hz₂, rfl⟩ := hex g₂ hg₂
    rw [dist_eq_norm]
    have h1 := hhyb.2.2 z₁ z₂ hz₁ hz₂
    have h2 := mul_le_mul_of_nonneg_left (hdom.2 z₁ z₂ hz₁ hz₂) hhyb.2.1
    dsimp only [M]; linarith
  have hrad : ∀ g ∈ Afin, ‖g - Metric.circumcenter hA_ne hA_bdd‖ ≤ Real.sqrt 2 * M := by
    intro g hg
    have hmem := Metric.subset_closedBall_circumcenter_jung hA_ne hA_bdd (Finset.mem_coe.mpr hg)
    rw [Metric.mem_closedBall, dist_eq_norm] at hmem
    have hsqrt_le : Real.sqrt ((Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) /
        (2 * ((Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) + 1))) ≤ Real.sqrt (1 / 2) := by
      refine Real.sqrt_le_sqrt ?_
      have hd : (0 : ℝ) ≤ (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) := Nat.cast_nonneg _
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hprod := hmem.trans (mul_le_mul hsqrt_le hdiam_le Metric.diam_nonneg (Real.sqrt_nonneg _))
    have heq_s2 : Real.sqrt (1 / 2) * (2 * M) = Real.sqrt 2 * M := by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
      have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      field_simp [hs2]; linarith
    linarith
  exact ⟨Metric.circumcenter hA_ne hA_bdd, hrad _ (Finset.mem_insert_self _ _),
    fun k hk ↦ hrad _ (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩))⟩

private lemma sqrt_two_quad_bound {M lam χ a r : ℝ} (hlam : 0 < lam) (h1χ : 0 < 1 - χ)
    (ha : 0 < a) :
    Real.sqrt 2 * M * r - a * ((1 - χ) / (2 * lam)) * r ^ 2 ≤
      (1 / a) * (lam * M ^ 2 / (1 - χ)) := by
  have hdiff : (1 / a) * (lam * M ^ 2 / (1 - χ)) -
      (Real.sqrt 2 * M * r - a * ((1 - χ) / (2 * lam)) * r ^ 2) =
      (a * (1 - χ) * r - Real.sqrt 2 * lam * M) ^ 2 / (2 * a * lam * (1 - χ)) := by
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp [ha.ne', hlam.ne', h1χ.ne']
    ring_nf
    rw [hs2]
  linarith [show 0 ≤ (a * (1 - χ) * r - Real.sqrt 2 * lam * M) ^ 2 /
    (2 * a * lam * (1 - χ)) by positivity]

private lemma case3_jung_abel_contradiction {n : ℕ}
    {f h : EuclideanSpace ℝ (Fin n) → EReal}
    {f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {Mf Lf D : ℝ}
    (horacle : IsSubgradOracleOn f h f') (hhyb : IsHybridOracleOn h f' Mf Lf)
    (hMf : 0 < Mf) (hdom : HasDomDiameter h D)
    {xc : EuclideanSpace ℝ (Fin n)} {lam χ εBar : ℝ} {NBar : ℕ} (hN2 : 2 ≤ NBar)
    {fModel : ℕ → EuclideanSpace ℝ (Fin n) → EReal}
    {xIter : ℕ → EuclideanSpace ℝ (Fin n)}
    (hcyc : IsUPBCycle f h f' xc lam χ εBar (NBar - 1) fModel xIter)
    (hlam_cond : lam ≤ (1 - χ) ^ 2 * (NBar : ℝ) * εBar /
      (2 * (Mf ^ 2 + εBar * Lf) * upbB Mf Lf D NBar))
    (hx_le : Lf * D ≤ (7 / 5 : ℝ) * Mf)
    (hall : ∀ k < NBar, (1 - χ) * εBar / 2 < tGap f h xc lam χ fModel xIter k) :
    False := by
  have hlam : 0 < lam := hcyc.lam_pos
  have h1χ : 0 < 1 - χ := sub_pos.mpr hcyc.chi_lt_one
  have hεBar : 0 < εBar := hcyc.epsBar_pos
  let ε : ℝ := (1 - χ) * εBar / 2
  have hε : 0 < ε := by dsimp only [ε]; positivity
  let M : ℝ := Mf + (1 / 2 : ℝ) * Lf * D
  have hM : 0 < M := by dsimp only [M]; have := hhyb.2.1; have := hdom.1; positivity
  obtain ⟨c, hc_xc, hc_k⟩ := case3_jung_center hhyb hMf hdom NBar xIter hcyc.xc_ne_top
    (fun k hk ↦ hcyc.xIter_ne_top horacle (by omega))
  change ‖f' xc - c‖ ≤ Real.sqrt 2 * M at hc_xc
  change ∀ k < NBar, ‖f' (xIter k) - c‖ ≤ Real.sqrt 2 * M at hc_k
  let v : ℕ → ℝ := fun k ↦ (f (xIter k)).toReal - (f xc).toReal - ⟪c, xIter k - xc⟫_ℝ
  let d : ℕ → ℝ := fun k ↦ ‖xIter k - xc‖
  have hv_abs : ∀ k < NBar, |v k| ≤ Real.sqrt 2 * M * d k := fun k hk ↦ by
    have hxk_dom : h (xIter k) ≠ ⊤ := hcyc.xIter_ne_top horacle (by omega)
    have hlb := horacle.linearization_le_toReal (horacle.2.2.1 hxk_dom) hcyc.xc_ne_top
    have hub := horacle.linearization_le_toReal (horacle.2.2.1 hcyc.xc_ne_top) hxk_dom
    simp only [linearization_apply] at hlb hub
    have hcs1 : -(Real.sqrt 2 * M * d k) ≤ ⟪f' xc - c, xIter k - xc⟫_ℝ := by
      have h1 := real_inner_le_norm (-(f' xc - c)) (xIter k - xc)
      rw [inner_neg_left, norm_neg] at h1
      have h2 := mul_le_mul_of_nonneg_right hc_xc (norm_nonneg (xIter k - xc))
      dsimp only [d]; linarith
    have hcs2 : ⟪f' (xIter k) - c, xIter k - xc⟫_ℝ ≤ Real.sqrt 2 * M * d k := by
      have h1 := real_inner_le_norm (f' (xIter k) - c) (xIter k - xc)
      have h2 := mul_le_mul_of_nonneg_right (hc_k k hk) (norm_nonneg (xIter k - xc))
      dsimp only [d]; linarith
    have hsub1 : ⟪f' xc - c, xIter k - xc⟫_ℝ =
        ⟪f' xc, xIter k - xc⟫_ℝ - ⟪c, xIter k - xc⟫_ℝ := inner_sub_left _ _ _
    have hsub2 : ⟪f' (xIter k) - c, xIter k - xc⟫_ℝ =
        ⟪f' (xIter k), xIter k - xc⟫_ℝ - ⟪c, xIter k - xc⟫_ℝ := inner_sub_left _ _ _
    have hneg_in : ⟪f' (xIter k), xc - xIter k⟫_ℝ = -⟪f' (xIter k), xIter k - xc⟫_ℝ := by
      rw [← neg_sub (xIter k) xc, inner_neg_right]
    rw [abs_le]; dsimp only [v]; constructor <;> linarith
  have ht0_sub_v0 : tGap f h xc lam χ fModel xIter 0 - v 0 ≤ lam * M ^ 2 / (1 - χ) := by
    have hx0_dom : h (xIter 0) ≠ ⊤ := hcyc.xIter_ne_top horacle (Nat.zero_le _)
    have hfx0 : f (xIter 0) ≠ ⊤ := horacle.2.2.1 hx0_dom
    obtain ⟨hmf0_cpc, hmf0_le⟩ := hcyc.isClosedProperConvex_and_le (Nat.zero_le _)
    have hmfx0 : fModel 0 (xIter 0) ≠ ⊤ := ne_top_of_le_ne_top hfx0 (hmf0_le (xIter 0))
    have hlin_le : linearization f (f' xc) xc (xIter 0) ≤ (fModel 0 (xIter 0)).toReal := by
      have h1 := hcyc.linearization_le_zero (xIter 0)
      rwa [← EReal.coe_toReal hmfx0 (hmf0_cpc.ne_bot _), EReal.coe_le_coe_iff] at h1
    have hcs : -⟪f' xc - c, xIter 0 - xc⟫_ℝ ≤ Real.sqrt 2 * M * d 0 := by
      have h1 := real_inner_le_norm (-(f' xc - c)) (xIter 0 - xc)
      rw [inner_neg_left, norm_neg] at h1
      have h2 := mul_le_mul_of_nonneg_right hc_xc (norm_nonneg (xIter 0 - xc))
      dsimp only [d]; linarith
    have hsub : ⟪f' xc - c, xIter 0 - xc⟫_ℝ =
        ⟪f' xc, xIter 0 - xc⟫_ℝ - ⟪c, xIter 0 - xc⟫_ℝ := inner_sub_left _ _ _
    have ht0_le : tGap f h xc lam χ fModel xIter 0 - v 0 ≤
        Real.sqrt 2 * M * d 0 - ((1 - χ) / (2 * lam)) * (d 0) ^ 2 := by
      rw [tGap_apply, phiBar_zero, mVal_apply]; simp only [Pi.add_apply]
      rw [EReal.toReal_add hfx0 (horacle.1.ne_bot _) hx0_dom (horacle.2.1.ne_bot _),
        EReal.toReal_add hmfx0 (hmf0_cpc.ne_bot _) hx0_dom (horacle.2.1.ne_bot _)]
      simp only [linearization_apply] at hlin_le
      have hq : χ / (2 * lam) * (d 0) ^ 2 - (d 0) ^ 2 / (2 * lam) =
          -((1 - χ) / (2 * lam)) * (d 0) ^ 2 := by ring
      dsimp only [v, d] at hq ⊢; linarith
    have hmax1 := sqrt_two_quad_bound (M := M) (r := d 0) hlam h1χ zero_lt_one
    simp only [one_div, inv_one, one_mul] at hmax1; linarith
  let W : ℕ → ℝ := fun j ↦ (4 * (j : ℝ) + 5) * ((j : ℝ) + 9)
  let α : ℕ → ℝ := fun j ↦ 8 * (j : ℝ) + 45
  have hW_pos : ∀ j, 0 < W j := fun j ↦ by dsimp only [W]; positivity
  have hα_pos : ∀ j, 0 < α j := fun j ↦ by dsimp only [α]; positivity
  have hstep_l : ∀ l ∈ Finset.range (NBar - 1),
      W (l + 1) * tGap f h xc lam χ fModel xIter (l + 1) -
        W l * tGap f h xc lam χ fModel xIter l ≤
      α l * (v (l + 1) - v l) - α l * ((1 - χ) / (2 * lam)) * (d (l + 1)) ^ 2 +
        ((α l) ^ 2 / W l) * (lam * M ^ 2) := fun l hl ↦ by
    have hl_lt : l < NBar - 1 := Finset.mem_range.mp hl
    have hstep_t := tGap_succ_le_sub_norm_sq horacle hcyc hl_lt
    obtain ⟨hmf1_cpc, hmf1_le⟩ := hcyc.isClosedProperConvex_and_le (Nat.succ_le_of_lt hl_lt)
    have hxl1_dom := hcyc.xIter_ne_top horacle (Nat.succ_le_of_lt hl_lt)
    have hfxl1 : f (xIter (l + 1)) ≠ ⊤ := horacle.2.2.1 hxl1_dom
    have hmfxl1 : fModel (l + 1) (xIter (l + 1)) ≠ ⊤ :=
      ne_top_of_le_ne_top hfxl1 (hmf1_le (xIter (l + 1)))
    have hlin_le : linearization f (f' (xIter l)) (xIter l) (xIter (l + 1)) ≤
        (fModel (l + 1) (xIter (l + 1))).toReal := by
      have h1 := (hcyc.null_isBundleUpdate hl_lt).linearization_le (xIter (l + 1))
      rwa [← EReal.coe_toReal hmfxl1 (hmf1_cpc.ne_bot _), EReal.coe_le_coe_iff] at h1
    let Δ : ℝ := ‖xIter (l + 1) - xIter l‖
    have hcs_l : -⟪f' (xIter l) - c, xIter (l + 1) - xIter l⟫_ℝ ≤ Real.sqrt 2 * M * Δ := by
      have h1 := real_inner_le_norm (-(f' (xIter l) - c)) (xIter (l + 1) - xIter l)
      rw [inner_neg_left, norm_neg] at h1
      have h2 := mul_le_mul_of_nonneg_right (hc_k l (by omega))
        (norm_nonneg (xIter (l + 1) - xIter l))
      dsimp only [Δ]; linarith
    have hsub_c : ⟪c, xIter (l + 1) - xc⟫_ℝ - ⟪c, xIter l - xc⟫_ℝ =
        ⟪c, xIter (l + 1) - xIter l⟫_ℝ := by rw [← inner_sub_right]; congr 1; abel
    have hsub_in : ⟪f' (xIter l) - c, xIter (l + 1) - xIter l⟫_ℝ =
        ⟪f' (xIter l), xIter (l + 1) - xIter l⟫_ℝ - ⟪c, xIter (l + 1) - xIter l⟫_ℝ :=
      inner_sub_left _ _ _
    have htl1 : tGap f h xc lam χ fModel xIter (l + 1) ≤
        (v (l + 1) - v l) + Real.sqrt 2 * M * Δ - ((1 - χ) / (2 * lam)) * (d (l + 1)) ^ 2 := by
      have hphi_le : phiBar f h xc lam χ xIter (l + 1) ≤
          ((f + h) (xIter (l + 1))).toReal + χ / (2 * lam) * (d (l + 1)) ^ 2 := min_le_right _ _
      rw [tGap_apply, mVal_apply]; simp only [Pi.add_apply] at hphi_le ⊢
      rw [EReal.toReal_add hfxl1 (horacle.1.ne_bot _) hxl1_dom (horacle.2.1.ne_bot _)] at hphi_le
      rw [EReal.toReal_add hmfxl1 (hmf1_cpc.ne_bot _) hxl1_dom (horacle.2.1.ne_bot _)]
      simp only [linearization_apply] at hlin_le
      have hq : χ / (2 * lam) * (d (l + 1)) ^ 2 - (d (l + 1)) ^ 2 / (2 * lam) =
          -((1 - χ) / (2 * lam)) * (d (l + 1)) ^ 2 := by ring
      dsimp only [v, d] at hphi_le hq ⊢; linarith
    have hyoung : α l * (Real.sqrt 2 * M * Δ) ≤
        W l * (Δ ^ 2 / (2 * lam)) + ((α l) ^ 2 / W l) * (lam * M ^ 2) := by
      have hdiff : W l * (Δ ^ 2 / (2 * lam)) + ((α l) ^ 2 / W l) * (lam * M ^ 2) -
          α l * (Real.sqrt 2 * M * Δ) =
          (W l * Δ - Real.sqrt 2 * α l * lam * M) ^ 2 / (2 * lam * W l) := by
        have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        field_simp [hlam.ne', (hW_pos l).ne']
        ring_nf
        rw [hs2]
      linarith [show 0 ≤ (W l * Δ - Real.sqrt 2 * α l * lam * M) ^ 2 / (2 * lam * W l) by
        have := hW_pos l; positivity]
    have hmul_tl1 := mul_le_mul_of_nonneg_left htl1 (hα_pos l).le
    have hmul_st := mul_le_mul_of_nonneg_left hstep_t (hW_pos l).le
    have hWl1 : W (l + 1) = W l + α l := by dsimp only [W, α]; push_cast; ring
    dsimp only [Δ] at hyoung hmul_tl1; rw [hWl1]; linarith
  have hsum := Finset.sum_le_sum hstep_l
  rw [Finset.sum_range_sub (fun j ↦ W j * tGap f h xc lam χ fModel xIter j)] at hsum
  have habel_v : ∑ l ∈ Finset.range (NBar - 1), α l * (v (l + 1) - v l) =
      α (NBar - 2) * v (NBar - 1) - 45 * v 0 - ∑ k ∈ Finset.Ico 1 (NBar - 1), 8 * v k := by
    have h1 := abel_sum_by_parts v (NBar - 2)
    rwa [show NBar - 2 + 1 = NBar - 1 by omega] at h1
  have hsplit_d : ∑ l ∈ Finset.range (NBar - 1), α l * ((1 - χ) / (2 * lam)) * (d (l + 1)) ^ 2 =
      α (NBar - 2) * ((1 - χ) / (2 * lam)) * (d (NBar - 1)) ^ 2 +
        ∑ k ∈ Finset.Ico 1 (NBar - 1), α (k - 1) * ((1 - χ) / (2 * lam)) * (d k) ^ 2 := by
    conv_lhs => rw [show NBar - 1 = (NBar - 2) + 1 by omega, Finset.sum_range_succ]
    rw [show NBar - 2 + 1 = NBar - 1 by omega, add_comm]; congr 1
    exact Finset.sum_bij (fun l _ ↦ l + 1)
      (fun l hl ↦ Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hl; omega⟩)
      (fun _ _ _ _ heq ↦ by omega)
      (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hk; omega),
        by have := Finset.mem_Ico.mp hk; omega⟩) (fun _ _ ↦ by simp)
  have hmid_bound : ∑ k ∈ Finset.Ico 1 (NBar - 1),
      (-8 * v k - α (k - 1) * ((1 - χ) / (2 * lam)) * (d k) ^ 2) ≤
      (∑ k ∈ Finset.Ico 1 (NBar - 1), 64 / α (k - 1)) * (lam * M ^ 2 / (1 - χ)) := by
    rw [Finset.sum_mul]; refine Finset.sum_le_sum fun k hk ↦ ?_
    have hvk : -v k ≤ Real.sqrt 2 * M * d k := by
      have hk_lt : k < NBar := by have := (Finset.mem_Ico.mp hk).2; omega
      linarith [(abs_le.mp (hv_abs k hk_lt)).1]
    have hmul8 := mul_le_mul_of_nonneg_left
      (sqrt_two_quad_bound (M := M) (a := α (k - 1) / 8) (r := d k) hlam h1χ
        (div_pos (hα_pos (k - 1)) (by norm_num)))
      (show (0 : ℝ) ≤ 8 by norm_num)
    have hsimp1 : 8 * (1 / (α (k - 1) / 8) * (lam * M ^ 2 / (1 - χ))) =
        64 / α (k - 1) * (lam * M ^ 2 / (1 - χ)) := by field_simp [(hα_pos (k - 1)).ne']; ring
    have hsimp2 : 8 * (Real.sqrt 2 * M * d k - α (k - 1) / 8 * ((1 - χ) / (2 * lam)) * d k ^ 2) =
        8 * (Real.sqrt 2 * M * d k) - α (k - 1) * ((1 - χ) / (2 * lam)) * d k ^ 2 := by ring
    linarith
  have hlast_bound : α (NBar - 2) * v (NBar - 1) -
      α (NBar - 2) * ((1 - χ) / (2 * lam)) * (d (NBar - 1)) ^ 2 ≤
      α (NBar - 2) * (lam * M ^ 2 / (1 - χ)) := by
    have hv_last := (abs_le.mp (hv_abs (NBar - 1) (by omega))).2
    have hq1 := sqrt_two_quad_bound (M := M) (r := d (NBar - 1)) hlam h1χ zero_lt_one
    simp only [one_div, inv_one, one_mul] at hq1
    linarith [mul_le_mul_of_nonneg_left
      (show v (NBar - 1) - ((1 - χ) / (2 * lam)) * (d (NBar - 1)) ^ 2 ≤
        lam * M ^ 2 / (1 - χ) by linarith) (hα_pos (NBar - 2)).le]
  have hyoung_sum : ∑ l ∈ Finset.range (NBar - 1), ((α l) ^ 2 / W l) * (lam * M ^ 2) ≤
      (45 + ∑ l ∈ Finset.Ico 1 (NBar - 1), (α l) ^ 2 / W l) * (lam * M ^ 2 / (1 - χ)) := by
    rw [← Finset.sum_mul]
    have hsplit_young : ∑ l ∈ Finset.range (NBar - 1), (α l) ^ 2 / W l =
        45 + ∑ l ∈ Finset.Ico 1 (NBar - 1), (α l) ^ 2 / W l := by
      have h0 : Finset.range (NBar - 1) = insert 0 (Finset.Ico 1 (NBar - 1)) := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [h0, Finset.sum_insert (by simp)]; congr 1; dsimp only [α, W]; norm_num
    rw [← hsplit_young]
    have hfrac : lam * M ^ 2 ≤ lam * M ^ 2 / (1 - χ) :=
      (le_div_iff₀ h1χ).mpr (mul_le_of_le_one_right (by positivity) (by linarith [hcyc.chi_nonneg]))
    exact mul_le_mul_of_nonneg_left hfrac
      (Finset.sum_nonneg fun l _ ↦ div_nonneg (sq_nonneg _) (hW_pos l).le)
  have htel_sum : ∑ l ∈ Finset.Ico 1 (NBar - 1), ((α l) ^ 2 / W l + 64 / α (l - 1)) ≤
      19 * ((NBar : ℝ) - 2) + 177 * (1 / 3 - 1 / ((NBar : ℝ) + 1)) := by
    have hle : ∑ l ∈ Finset.Ico 1 (NBar - 1), ((α l) ^ 2 / W l + 64 / α (l - 1)) ≤
        ∑ l ∈ Finset.Ico 1 (NBar - 1),
          (19 + 177 * (1 / ((l : ℝ) + 2) - 1 / ((l : ℝ) + 3))) :=
      Finset.sum_le_sum fun _ hl ↦ abel_step_poly_bound (Finset.mem_Ico.mp hl).1
    have hrhs : ∑ l ∈ Finset.Ico 1 (NBar - 1),
        (19 + 177 * (1 / ((l : ℝ) + 2) - 1 / ((l : ℝ) + 3))) =
        19 * ((NBar : ℝ) - 2) + 177 * (1 / 3 - 1 / ((NBar : ℝ) + 1)) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, ← Finset.mul_sum]
      have hcard : (((NBar - 1 - 1 : ℕ) : ℝ) * 19) = 19 * ((NBar : ℝ) - 2) := by
        rw [show NBar - 1 - 1 = NBar - 2 by omega, Nat.cast_sub hN2]; push_cast; ring
      have htel : ∑ l ∈ Finset.Ico 1 (NBar - 1), (1 / ((l : ℝ) + 2) - 1 / ((l : ℝ) + 3)) =
          1 / 3 - 1 / ((NBar : ℝ) + 1) := by
        have hsub : ∀ p : ℕ, ∑ l ∈ Finset.Ico 1 (p + 1),
            (1 / ((l : ℝ) + 2) - 1 / ((l : ℝ) + 3)) = 1 / 3 - 1 / ((p : ℝ) + 3) := fun p ↦ by
          induction p with
          | zero => simp
          | succ q ih =>
            rw [Finset.sum_Ico_succ_top (Nat.succ_le_succ (Nat.zero_le q)), ih]; push_cast; ring
        have hp := hsub (NBar - 2)
        rw [show NBar - 2 + 1 = NBar - 1 by omega, Nat.cast_sub hN2] at hp
        push_cast at hp
        rwa [show ((NBar : ℝ) - 2 + 3) = (NBar : ℝ) + 1 by ring] at hp
      rw [hcard, htel]
    linarith
  have hcomb_sum : W (NBar - 1) * tGap f h xc lam χ fModel xIter (NBar - 1) ≤
      (45 + α (NBar - 2) + 45 + 19 * ((NBar : ℝ) - 2) + 177 * (1 / 3 - 1 / ((NBar : ℝ) + 1))) *
        (lam * M ^ 2 / (1 - χ)) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum
    rw [habel_v, hsplit_d] at hsum
    have hmid_neg : -∑ k ∈ Finset.Ico 1 (NBar - 1), 8 * v k -
        ∑ k ∈ Finset.Ico 1 (NBar - 1), α (k - 1) * ((1 - χ) / (2 * lam)) * (d k) ^ 2 =
        ∑ k ∈ Finset.Ico 1 (NBar - 1),
          (-8 * v k - α (k - 1) * ((1 - χ) / (2 * lam)) * (d k) ^ 2) := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hinit : W 0 * tGap f h xc lam χ fModel xIter 0 - 45 * v 0 ≤
        45 * (lam * M ^ 2 / (1 - χ)) := by
      rw [show W 0 = 45 by dsimp only [W]; norm_num]; linarith
    have hsum_pair : (∑ l ∈ Finset.Ico 1 (NBar - 1), (α l) ^ 2 / W l) +
        (∑ k ∈ Finset.Ico 1 (NBar - 1), 64 / α (k - 1)) =
        ∑ l ∈ Finset.Ico 1 (NBar - 1), ((α l) ^ 2 / W l + 64 / α (l - 1)) :=
      (Finset.sum_add_distrib).symm
    have hcmul := mul_le_mul_of_nonneg_right htel_sum (by positivity : 0 ≤ lam * M ^ 2 / (1 - χ))
    have hstep_sum : W (NBar - 1) * tGap f h xc lam χ fModel xIter (NBar - 1) ≤
        (45 + α (NBar - 2) + 45 +
          ((∑ l ∈ Finset.Ico 1 (NBar - 1), (α l) ^ 2 / W l) +
            ∑ k ∈ Finset.Ico 1 (NBar - 1), 64 / α (k - 1))) * (lam * M ^ 2 / (1 - χ)) := by
      linarith
    rw [hsum_pair] at hstep_sum
    have hadd_eq : (45 + α (NBar - 2) + 45 +
          ∑ l ∈ Finset.Ico 1 (NBar - 1), ((α l) ^ 2 / W l + 64 / α (l - 1))) *
          (lam * M ^ 2 / (1 - χ)) -
        (45 + α (NBar - 2) + 45 + 19 * ((NBar : ℝ) - 2) + 177 * (1 / 3 - 1 / ((NBar : ℝ) + 1))) *
          (lam * M ^ 2 / (1 - χ)) =
        ((∑ l ∈ Finset.Ico 1 (NBar - 1), ((α l) ^ 2 / W l + 64 / α (l - 1))) -
          (19 * ((NBar : ℝ) - 2) + 177 * (1 / 3 - 1 / ((NBar : ℝ) + 1)))) *
          (lam * M ^ 2 / (1 - χ)) := by ring
    linarith
  let s : ℝ := (NBar : ℝ)
  have hs2 : 2 ≤ s := by dsimp only [s]; exact_mod_cast hN2
  have hnum_eq : 45 + α (NBar - 2) + 45 + 19 * (s - 2) + 177 * (1 / 3 - 1 / (s + 1)) =
      (27 * s ^ 2 + 167 * s - 37) / (s + 1) := by
    dsimp only [α, s]; rw [Nat.cast_sub hN2]; push_cast
    field_simp [(show (NBar : ℝ) + 1 ≠ 0 by positivity)]; ring
  have hWend_eq : W (NBar - 1) = (4 * s + 1) * (s + 8) := by
    dsimp only [W, s]; rw [Nat.cast_sub (show 1 ≤ NBar by omega)]; push_cast; ring
  have hB_pos := upbB_pos Mf Lf D NBar
  have hlam_ratio : lam / (1 - χ) ≤ ε * (s / (Mf ^ 2 * upbB Mf Lf D NBar)) := by
    have hden_pos : 0 < Mf ^ 2 + εBar * Lf := by have := hhyb.2.1; positivity
    have h1 : lam ≤ ((1 - χ) * ε) * s / ((Mf ^ 2 + εBar * Lf) * upbB Mf Lf D NBar) := by
      refine hlam_cond.trans_eq ?_; dsimp only [ε, s]; field_simp [hden_pos.ne', hB_pos.ne']
    have h2 := h1.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right (show Mf ^ 2 ≤ Mf ^ 2 + εBar * Lf by
        linarith [mul_nonneg hεBar.le hhyb.2.1]) hB_pos.le))
    rw [div_le_iff₀ h1χ]
    linarith [show ε * (s / (Mf ^ 2 * upbB Mf Lf D NBar)) * (1 - χ) =
      ((1 - χ) * ε) * s / (Mf ^ 2 * upbB Mf Lf D NBar) by ring]
  let x : ℝ := Lf * D / Mf
  have hx0 : 0 ≤ x := by dsimp only [x]; have := hhyb.2.1; have := hdom.1; positivity
  have hx1 : x ≤ 7 / 5 := (div_le_iff₀ hMf).mpr hx_le
  have hM_eq : M = Mf * (1 + x / 2) := by dsimp only [M, x]; field_simp [hMf.ne']
  have hB_eq : upbB Mf Lf D NBar = 8 + 12 * Real.log (1 + x ^ 2 * s / 16) := by
    rw [upbB_def]; congr 2; dsimp only [x, s]; field_simp [hMf.ne']
  have hratio_le := case3_final_ratio_le hs2 hx0 hx1 hB_eq
  have hW_end_pos : 0 < (4 * s + 1) * (s + 8) := by positivity
  rw [hnum_eq, hWend_eq] at hcomb_sum
  have hdiv_W : tGap f h xc lam χ fModel xIter (NBar - 1) ≤
      ((27 * s ^ 2 + 167 * s - 37) / ((4 * s + 1) * (s + 8) * (s + 1))) *
        (lam * M ^ 2 / (1 - χ)) := by
    rw [← le_div_iff₀' hW_end_pos] at hcomb_sum
    refine hcomb_sum.trans_eq ?_
    field_simp [hW_end_pos.ne', (show s + 1 ≠ 0 by positivity)]
  have hlamM : lam * M ^ 2 / (1 - χ) ≤ ε * ((1 + x / 2) ^ 2 * (s / upbB Mf Lf D NBar)) := by
    have hmul := mul_le_mul_of_nonneg_right hlam_ratio (sq_nonneg M)
    have hl : lam / (1 - χ) * M ^ 2 = lam * M ^ 2 / (1 - χ) := by ring
    have hr : ε * (s / (Mf ^ 2 * upbB Mf Lf D NBar)) * M ^ 2 =
        ε * ((1 + x / 2) ^ 2 * (s / upbB Mf Lf D NBar)) := by
      rw [hM_eq]; field_simp [hMf.ne', hB_pos.ne']
    linarith
  have hnum_pos : 0 ≤ (27 * s ^ 2 + 167 * s - 37) / ((4 * s + 1) * (s + 8) * (s + 1)) := by
    have hpoly_nn : 0 ≤ 27 * s ^ 2 + 167 * s - 37 := by
      have hds : 0 ≤ s - 2 := sub_nonneg.mpr hs2
      have heq : 27 * s ^ 2 + 167 * s - 37 = 27 * (s - 2) ^ 2 + 275 * (s - 2) + 405 := by ring
      rw [heq]; positivity
    positivity
  have hstep := hdiv_W.trans (mul_le_mul_of_nonneg_left hlamM hnum_pos)
  have hmul_e := mul_le_mul_of_nonneg_left hratio_le hε.le
  have hrearr : (27 * s ^ 2 + 167 * s - 37) / ((4 * s + 1) * (s + 8) * (s + 1)) *
      (ε * ((1 + x / 2) ^ 2 * (s / upbB Mf Lf D NBar))) =
      ε * ((1 + x / 2) ^ 2 * (s / upbB Mf Lf D NBar) *
        ((27 * s ^ 2 + 167 * s - 37) / ((4 * s + 1) * (s + 8) * (s + 1)))) := by ring
  have hgt := hall (NBar - 1) (by omega)
  dsimp only [ε] at hstep hmul_e hrearr; linarith

/-- **No reset cycle below the U-PB stepsize threshold.** Under `IsSubgradOracleOn f h f'`,
`IsHybridOracleOn h f' Mf Lf` with `0 < Mf`, and `HasDomDiameter h D`, if an `IsUPBCycle` of
length `NBar - 1` (`1 ≤ NBar`) has prox stepsize satisfying
`lam ≤ (1 - χ)^2 * NBar * εBar / (2 * (Mf^2 + εBar * Lf) * upbB Mf Lf D NBar)`, then it cannot
hold that `(1 - χ) * εBar / 2 < tGap k` for every `k < NBar`. -/
theorem not_forall_lt_tGap_of_isUPBCycle_of_lam_le {n : ℕ}
    {f h : EuclideanSpace ℝ (Fin n) → EReal}
    {f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {Mf Lf D : ℝ}
    (horacle : IsSubgradOracleOn f h f') (hhyb : IsHybridOracleOn h f' Mf Lf)
    (hMf : 0 < Mf) (hdom : HasDomDiameter h D)
    {xc : EuclideanSpace ℝ (Fin n)} {lam χ εBar : ℝ} {NBar : ℕ} (hN : 1 ≤ NBar)
    {fModel : ℕ → EuclideanSpace ℝ (Fin n) → EReal}
    {xIter : ℕ → EuclideanSpace ℝ (Fin n)}
    (hcyc : IsUPBCycle f h f' xc lam χ εBar (NBar - 1) fModel xIter)
    (hlam_cond : lam ≤ (1 - χ) ^ 2 * (NBar : ℝ) * εBar /
      (2 * (Mf ^ 2 + εBar * Lf) * upbB Mf Lf D NBar)) :
    ¬ ∀ k < NBar, (1 - χ) * εBar / 2 < tGap f h xc lam χ fModel xIter k := by
  intro hall
  have hlam : 0 < lam := hcyc.lam_pos
  have h1χ : 0 < 1 - χ := sub_pos.mpr hcyc.chi_lt_one
  have hεBar : 0 < εBar := hcyc.epsBar_pos
  let ε : ℝ := (1 - χ) * εBar / 2
  have hε : 0 < ε := by dsimp only [ε]; positivity
  let B : ℝ := upbB Mf Lf D NBar
  have hB8 : 8 ≤ B := eight_le_upbB Mf Lf D NBar
  have hB_pos : 0 < B := upbB_pos Mf Lf D NBar
  let s : ℝ := (NBar : ℝ)
  have hs1 : 1 ≤ s := by dsimp only [s]; exact_mod_cast hN
  have hden_pos : 0 < Mf ^ 2 + ε * Lf := by have := hhyb.2.1; positivity
  have hdenBar_pos : 0 < Mf ^ 2 + εBar * Lf := by have := hhyb.2.1; positivity
  have hden_le : Mf ^ 2 + ε * Lf ≤ Mf ^ 2 + εBar * Lf := by
    linarith [mul_le_mul_of_nonneg_right
      (show ε ≤ εBar by dsimp only [ε]; nlinarith [hcyc.chi_nonneg]) hhyb.2.1]
  have hlam_eps : lam ≤ (1 - χ) * s * ε / ((Mf ^ 2 + ε * Lf) * B) := by
    have h1 : lam ≤ (1 - χ) * s * ε / ((Mf ^ 2 + εBar * Lf) * B) := by
      refine hlam_cond.trans_eq ?_
      dsimp only [ε, s, B]; field_simp [hdenBar_pos.ne', hB_pos.ne']
    exact h1.trans (div_le_div_of_nonneg_left (by positivity) (mul_pos hden_pos hB_pos)
      (mul_le_mul_of_nonneg_right hden_le hB_pos.le))
  by_cases hcase1 : 8 * s ≤ B
  · have h2lamLf : 2 * lam * Lf ≤ 1 - χ := by
      have hratio : s / B ≤ 1 / 8 := by rw [div_le_div_iff₀ hB_pos (by norm_num)]; linarith
      have hlam_s : lam ≤ (1 - χ) * ε / (8 * (Mf ^ 2 + ε * Lf)) := by
        calc lam ≤ (1 - χ) * s * ε / ((Mf ^ 2 + ε * Lf) * B) := hlam_eps
          _ = ((1 - χ) * ε / (Mf ^ 2 + ε * Lf)) * (s / B) := by
              field_simp [hden_pos.ne', hB_pos.ne']
          _ ≤ ((1 - χ) * ε / (Mf ^ 2 + ε * Lf)) * (1 / 8) :=
              mul_le_mul_of_nonneg_left hratio (by positivity)
          _ = (1 - χ) * ε / (8 * (Mf ^ 2 + ε * Lf)) := by
              field_simp [hden_pos.ne']
      have hmul := mul_le_mul_of_nonneg_left hlam_s (show 0 ≤ 2 * Lf by linarith [hhyb.2.1])
      have hbound : 2 * Lf * ((1 - χ) * ε / (8 * (Mf ^ 2 + ε * Lf))) ≤ 1 - χ := by
        rw [show 2 * Lf * ((1 - χ) * ε / (8 * (Mf ^ 2 + ε * Lf))) =
          (2 * Lf * ε * (1 - χ)) / (8 * (Mf ^ 2 + ε * Lf)) by ring,
          div_le_iff₀ (show 0 < 8 * (Mf ^ 2 + ε * Lf) by positivity)]
        nlinarith [sq_nonneg Mf, mul_nonneg hε.le hhyb.2.1]
      linarith
    have ht0 := tGap_zero_le_of_two_mul_lam_mul_le horacle hhyb hcyc h2lamLf
    have hmul := mul_le_mul_of_nonneg_left hlam_eps (show 0 ≤ 4 * Mf ^ 2 / (1 - χ) by positivity)
    have h1 : 4 * lam * Mf ^ 2 / (1 - χ) ≤ 4 * Mf ^ 2 * s * ε / ((Mf ^ 2 + ε * Lf) * B) := by
      calc 4 * lam * Mf ^ 2 / (1 - χ) = 4 * Mf ^ 2 / (1 - χ) * lam := by ring
        _ ≤ 4 * Mf ^ 2 / (1 - χ) * ((1 - χ) * s * ε / ((Mf ^ 2 + ε * Lf) * B)) := hmul
        _ = 4 * Mf ^ 2 * s * ε / ((Mf ^ 2 + ε * Lf) * B) := by field_simp [h1χ.ne']
    have h2 : 4 * Mf ^ 2 * s * ε / ((Mf ^ 2 + ε * Lf) * B) ≤ ε := by
      rw [div_le_iff₀ (mul_pos hden_pos hB_pos)]
      have hMf_le : 4 * Mf ^ 2 * s ≤ (Mf ^ 2 + ε * Lf) * B := by
        have := mul_nonneg hε.le hhyb.2.1; nlinarith [sq_nonneg Mf]
      nlinarith
    have hgt0 := hall 0 (by omega)
    dsimp only [ε] at h1 h2; linarith
  · push Not at hcase1
    have hN2 : 2 ≤ NBar := by
      by_contra hlt; push Not at hlt
      have hN1 : NBar = 1 := by omega
      have hs_eq : s = 1 := by dsimp only [s]; rw [hN1]; norm_num
      linarith
    by_cases hcase3 : Lf * D ≤ (7 / 5 : ℝ) * Mf
    · exact case3_jung_abel_contradiction horacle hhyb hMf hdom hN2 hcyc hlam_cond hcase3 hall
    · push Not at hcase3
      have hlog_gt := cast_lt_one_add_upbUlam_mul_log_of_lt_tGap horacle hhyb hcyc le_rfl
        (hall (NBar - 1) (by omega))
      have hulam_le : 1 + upbUlam χ εBar Mf Lf lam ≤ 1 + 4 * s / B := by
        rw [upbUlam_def]
        have h1 : 4 * lam * (2 * Mf ^ 2 + (1 - χ) * εBar * Lf) / ((1 - χ) * εBar) =
            4 * lam * (Mf ^ 2 + ε * Lf) / ε := by
          dsimp only [ε]; field_simp [h1χ.ne', hεBar.ne']
        rw [h1]
        have hmul := mul_le_mul_of_nonneg_right hlam_eps
          (show 0 ≤ 4 * (Mf ^ 2 + ε * Lf) / ε by positivity)
        have hsimp : (1 - χ) * s * ε / ((Mf ^ 2 + ε * Lf) * B) *
            (4 * (Mf ^ 2 + ε * Lf) / ε) = 4 * (1 - χ) * s / B := by
          field_simp [hε.ne', hden_pos.ne', hB_pos.ne']
        have h1χ_le : 4 * (1 - χ) * s / B ≤ 4 * s / B :=
          div_le_div_of_nonneg_right (by nlinarith [hcyc.chi_nonneg]) hB_pos.le
        have hlhs : 4 * lam * (Mf ^ 2 + ε * Lf) / ε = lam * (4 * (Mf ^ 2 + ε * Lf) / ε) := by ring
        linarith
      let u : ℝ := Lf ^ 2 * D ^ 2 / (16 * Mf ^ 2)
      have hu_ge : (49 / 400 : ℝ) ≤ u := by
        dsimp only [u]; rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        have hsq := pow_le_pow_left₀ (by positivity) hcase3.le 2; nlinarith
      have ht0_diam := (tGap_zero_le_of_hasDomDiameter horacle hhyb hdom hcyc).1
      have harg_le : 4 * tGap f h xc lam χ fModel xIter 0 / ((1 - χ) * εBar) ≤
          (8 * s / B) * (1 + u) := by
        have hrew : 4 * tGap f h xc lam χ fModel xIter 0 / ((1 - χ) * εBar) =
            2 * tGap f h xc lam χ fModel xIter 0 / ε := by
          dsimp only [ε]; field_simp [h1χ.ne', hεBar.ne']; ring
        rw [hrew]
        have h1 : 2 * tGap f h xc lam χ fModel xIter 0 / ε ≤
            lam * (16 * Mf ^ 2 + Lf ^ 2 * D ^ 2) / (2 * (1 - χ) * ε) := by
          have hmul := mul_le_mul_of_nonneg_left ht0_diam (show 0 ≤ 2 / ε by positivity)
          have hl : 2 / ε * tGap f h xc lam χ fModel xIter 0 =
              2 * tGap f h xc lam χ fModel xIter 0 / ε := by ring
          have hr : 2 / ε * (lam * (16 * Mf ^ 2 + Lf ^ 2 * D ^ 2) / (4 * (1 - χ))) =
              lam * (16 * Mf ^ 2 + Lf ^ 2 * D ^ 2) / (2 * (1 - χ) * ε) := by
            field_simp [hε.ne', h1χ.ne']; ring
          linarith
        have h2 : lam * (16 * Mf ^ 2 + Lf ^ 2 * D ^ 2) / (2 * (1 - χ) * ε) ≤
            (8 * s / B) * (1 + u) := by
          have hmul := mul_le_mul_of_nonneg_right hlam_eps
            (show 0 ≤ (16 * Mf ^ 2 + Lf ^ 2 * D ^ 2) / (2 * (1 - χ) * ε) by positivity)
          have hsimp : (1 - χ) * s * ε / ((Mf ^ 2 + ε * Lf) * B) *
              ((16 * Mf ^ 2 + Lf ^ 2 * D ^ 2) / (2 * (1 - χ) * ε)) =
              (s * (16 * Mf ^ 2 + Lf ^ 2 * D ^ 2)) / (2 * (Mf ^ 2 + ε * Lf) * B) := by
            field_simp [h1χ.ne', hε.ne', hden_pos.ne', hB_pos.ne']
          have hdrop : (s * (16 * Mf ^ 2 + Lf ^ 2 * D ^ 2)) / (2 * (Mf ^ 2 + ε * Lf) * B) ≤
              (s * (16 * Mf ^ 2 + Lf ^ 2 * D ^ 2)) / (2 * Mf ^ 2 * B) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (by have := mul_nonneg hε.le hhyb.2.1; nlinarith [hB_pos])
          have hrhs : (s * (16 * Mf ^ 2 + Lf ^ 2 * D ^ 2)) / (2 * Mf ^ 2 * B) =
              (8 * s / B) * (1 + u) := by dsimp only [u]; field_simp [hMf.ne', hB_pos.ne']; ring
          have hlhs : lam * (16 * Mf ^ 2 + Lf ^ 2 * D ^ 2) / (2 * (1 - χ) * ε) =
              lam * ((16 * Mf ^ 2 + Lf ^ 2 * D ^ 2) / (2 * (1 - χ) * ε)) := by ring
          linarith
        linarith
      have harg_pos : 0 < 4 * tGap f h xc lam χ fModel xIter 0 / ((1 - χ) * εBar) := by
        have hgt0 := hall 0 (by omega)
        have hnum : 0 < 4 * tGap f h xc lam χ fModel xIter 0 := by
          dsimp only [ε] at hε; linarith
        exact div_pos hnum (mul_pos h1χ hεBar)
      have hlog_mono := Real.log_le_log harg_pos harg_le
      have hlog_rhs_nonneg : 0 ≤ Real.log ((8 * s / B) * (1 + u)) :=
        Real.log_nonneg (by nlinarith [(one_lt_div hB_pos).mpr hcase1])
      have h1u_nn : 0 ≤ 1 + upbUlam χ εBar Mf Lf lam := by
        have hu_nn : 0 ≤ upbUlam χ εBar Mf Lf lam :=
          upbUlam_nonneg hcyc.chi_lt_one hεBar hhyb.2.1 hlam.le
        linarith
      have hprod_le : (1 + upbUlam χ εBar Mf Lf lam) *
          Real.log (4 * tGap f h xc lam χ fModel xIter 0 / ((1 - χ) * εBar)) ≤
          (1 + 4 * s / B) * Real.log ((8 * s / B) * (1 + u)) :=
        (mul_le_mul_of_nonneg_left hlog_mono h1u_nn).trans
          (mul_le_mul_of_nonneg_right hulam_le hlog_rhs_nonneg)
      have hB_eq : B = 8 + 12 * Real.log (1 + u * s) := by
        dsimp only [B, u, s]; rw [upbB_def]; congr 2; field_simp [hMf.ne']
      have hc2 := case2_log_bound (by dsimp only [s]; exact_mod_cast hN2) hu_ge hB_eq hcase1
      have hcast : ((NBar - 1 : ℕ) : ℝ) = s - 1 := by
        dsimp only [s]; rw [Nat.cast_sub hN, Nat.cast_one]
      linarith

/-- **Serious-cycle guarantee below the U-PB stepsize threshold.** Under `IsSubgradOracleOn f h f'`,
`IsHybridOracleOn h f' Mf Lf` with `0 < Mf`, and `HasDomDiameter h D`, any `IsUPBCycle` of
length `NBar - 1` (`1 ≤ NBar`) with stepsize
`lam ≤ (1 - χ)^2 * NBar * εBar / (2 * (Mf^2 + εBar * Lf) * upbB Mf Lf D NBar)` attains the
serious-step criterion `tGap k ≤ (1 - χ) * εBar / 2` at some inner iteration `k < NBar`. -/
theorem exists_tGap_le_of_isUPBCycle_of_lam_le {n : ℕ}
    {f h : EuclideanSpace ℝ (Fin n) → EReal}
    {f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {Mf Lf D : ℝ}
    (horacle : IsSubgradOracleOn f h f') (hhyb : IsHybridOracleOn h f' Mf Lf)
    (hMf : 0 < Mf) (hdom : HasDomDiameter h D)
    {xc : EuclideanSpace ℝ (Fin n)} {lam χ εBar : ℝ} {NBar : ℕ} (hN : 1 ≤ NBar)
    {fModel : ℕ → EuclideanSpace ℝ (Fin n) → EReal}
    {xIter : ℕ → EuclideanSpace ℝ (Fin n)}
    (hcyc : IsUPBCycle f h f' xc lam χ εBar (NBar - 1) fModel xIter)
    (hlam_cond : lam ≤ (1 - χ) ^ 2 * (NBar : ℝ) * εBar /
      (2 * (Mf ^ 2 + εBar * Lf) * upbB Mf Lf D NBar)) :
    ∃ k < NBar, tGap f h xc lam χ fModel xIter k ≤ (1 - χ) * εBar / 2 := by
  by_contra hnot
  push Not at hnot
  exact not_forall_lt_tGap_of_isUPBCycle_of_lam_le horacle hhyb hMf hdom hN hcyc hlam_cond hnot

/-- **Concrete HCO instance refuting the naive Case-b ratio inequality when `Lf = 0` and
`9 ≤ NBar`.** On `EuclideanSpace ℝ (Fin 1)`, the linear objective `f x = x 0` with constant
subgradient `f' x = ![1]` and closed-ball indicator `h` on `Metric.closedBall 0 (1 / 2)` satisfy
all standing assumptions `IsSubgradOracleOn f h f'`, `IsHybridOracleOn h f' Mf Lf`,
`(optSolutionSet (f + h)).Nonempty`, and `HasDomDiameter h D` with `Mf = 1 > 0`, `Lf = 0`,
`D = 1 > 0`, together with `1 ≤ NBar`, `upbB Mf Lf D NBar < 8 * NBar`, and the serious-cycle
stepsize bound at `(NBar, χ, εBar) = (9, 0, 1)`, while
`((Mf^2 + Lf^2 * D^2 / 16) * NBar) / (Mf^2 + ((1 - χ) * εBar / 2) * Lf) ≤
1 + Lf^2 * D^2 * NBar / (16 * Mf^2)` evaluates to `9 ≤ 1` and is false. -/
theorem exists_hco_case_b_condtilupp_counterexample :
    ∃ (f h : EuclideanSpace ℝ (Fin 1) → EReal)
      (f' : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (Mf Lf D lam χ εBar : ℝ) (NBar : ℕ),
      IsSubgradOracleOn f h f' ∧ IsHybridOracleOn h f' Mf Lf ∧
      (optSolutionSet (f + h)).Nonempty ∧ HasDomDiameter h D ∧
      0 < Mf ∧ 0 < D ∧ 0 < lam ∧ 0 ≤ χ ∧ χ < 1 ∧ 0 < εBar ∧ 1 ≤ NBar ∧
      upbB Mf Lf D NBar < 8 * (NBar : ℝ) ∧
      lam ≤ (1 - χ) ^ 2 * (NBar : ℝ) * εBar /
        (2 * (Mf ^ 2 + εBar * Lf) * upbB Mf Lf D NBar) ∧
      ¬ ((Mf ^ 2 + Lf ^ 2 * D ^ 2 / 16) * (NBar : ℝ) / (Mf ^ 2 + (1 - χ) * εBar / 2 * Lf) ≤
        1 + Lf ^ 2 * D ^ 2 * (NBar : ℝ) / (16 * Mf ^ 2)) := by
  classical
  let Ω : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 (1 / 2)
  let f : EuclideanSpace ℝ (Fin 1) → EReal := fun x ↦ ((x 0 : ℝ) : EReal)
  let h : EuclideanSpace ℝ (Fin 1) → EReal := fun x ↦ if x ∈ Ω then ((0 : ℝ) : EReal) else ⊤
  let g : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let f' : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ g
  have hf_cpc : IsClosedProperConvex f := by
    rw [← isClosedProperStronglyConvex_zero_iff, isClosedProperStronglyConvex_iff]
    let proj : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ x 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
      PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0
    exact ⟨TauCeti.isProper_coe _, (continuous_coe_real_ereal.comp hcont).lowerSemicontinuous,
      TauCeti.isStrongConvexEReal_coe
        (strongConvexOn_zero.mpr ((convexOn_id convex_univ).comp_linearMap proj))⟩
  have hh_lsc : LowerSemicontinuous h := by
    have hΩ : IsClosed Ω := Metric.isClosed_closedBall
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro a
    by_cases ha_top : a = ⊤
    · subst ha_top; convert isClosed_univ; ext x; simp
    · by_cases ha0 : (0 : EReal) ≤ a
      · convert hΩ
        ext x; simp only [Set.mem_preimage, Set.mem_Iic, h, EReal.coe_zero]; split_ifs with hx
        · exact iff_of_true ha0 hx
        · exact iff_of_false (by rwa [top_le_iff]) hx
      · convert isClosed_empty
        ext x
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, h,
          EReal.coe_zero]
        split_ifs with hx
        · exact ha0
        · rwa [top_le_iff]
  have hh_cpc : IsClosedProperConvex h :=
    ⟨TauCeti.isProper_iff.mpr ⟨TauCeti.ite_ne_bot, 0, by simp [h, Ω]⟩, hh_lsc,
      TauCeti.convexOn_iff_convex_epigraph_ite.mp
        (convexOn_const (0 : ℝ) (convex_closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2)))⟩
  have horacle : IsSubgradOracleOn f h f' := by
    refine ⟨hf_cpc, hh_cpc, fun x _ ↦ EReal.coe_ne_top _, fun x _ ↦ ?_⟩
    rw [TauCeti.mem_subdifferential_coe_iff]
    intro u
    have hinner : innerₗ (EuclideanSpace ℝ (Fin 1)) (u - x) g = u 0 - x 0 := by
      rw [innerₗ_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_one]
      simp [g]
    linarith
  have hhyb : IsHybridOracleOn h f' 1 0 :=
    ⟨zero_le_one, le_rfl, fun x y _ _ ↦ by dsimp only [f']; simp⟩
  let xStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-1 / 2]
  have hxStar_mem : xStar ∈ Ω := by
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simp [xStar]
  have hopt : (optSolutionSet (f + h)).Nonempty := by
    refine ⟨xStar, ?_, fun u ↦ ?_⟩
    · simp only [Pi.add_apply, f, h, hxStar_mem, ↓reduceIte]
      exact EReal.add_ne_top (EReal.coe_ne_top _) (EReal.coe_ne_top _)
    · by_cases hu : u ∈ Ω
      · simp only [Pi.add_apply, f, h, hxStar_mem, hu, ↓reduceIte, ← EReal.coe_add,
          EReal.coe_le_coe_iff, add_zero]
        have hnorm : ‖u‖ ≤ 1 / 2 := by simpa [Ω, Metric.mem_closedBall, dist_zero_right] using hu
        have habs : |u 0| ≤ 1 / 2 := by
          have h1 : ‖u 0‖ ≤ ‖u‖ := PiLp.norm_apply_le u 0
          rw [Real.norm_eq_abs] at h1
          exact h1.trans hnorm
        have hx0 : xStar 0 = -1 / 2 := rfl
        rw [hx0]; linarith [(abs_le.mp habs).1]
      · simp only [Pi.add_apply, h, hu, ↓reduceIte, f, EReal.coe_add_top, le_top]
  have hdom : HasDomDiameter h 1 := by
    refine ⟨zero_le_one, fun x y hx hy ↦ ?_⟩
    have hxΩ : x ∈ Ω := by by_contra hnx; exact hx (by simp [h, hnx])
    have hyΩ : y ∈ Ω := by by_contra hny; exact hy (by simp [h, hny])
    have hnx : ‖x‖ ≤ 1 / 2 := by simpa [Ω, Metric.mem_closedBall, dist_zero_right] using hxΩ
    have hny : ‖y‖ ≤ 1 / 2 := by simpa [Ω, Metric.mem_closedBall, dist_zero_right] using hyΩ
    calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
      _ ≤ 1 / 2 + 1 / 2 := add_le_add hnx hny
      _ = 1 := by norm_num
  have hB : upbB 1 0 1 9 = 8 := by simp [upbB_def]
  refine ⟨f, h, f', 1, 0, 1, 9 / 16, 0, 1, 9, horacle, hhyb, hopt, hdom,
    zero_lt_one, zero_lt_one, by norm_num, le_rfl, zero_lt_one, zero_lt_one, by omega,
    by rw [hB]; norm_num, by rw [hB]; norm_num, by norm_num⟩

end SeriousCycleGuarantee

end Papers.arxiv_2407_10073

end

end

