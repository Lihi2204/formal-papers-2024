module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Václav Kryštof, "Functions on a convex set which are both ω-semiconvex and ω-semiconcave II",
arXiv:2403.14901 (v1), https://arxiv.org/abs/2403.14901v1. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.PNat.Basic
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2403_14901.Defs
public import Papers.arxiv_2403_14901.ModulusEta

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Condition `(*)` for Moduli

Definition, examples, non-examples, and analytic consequences of the growth condition `(*)` on a
modulus `ω : ℝ → ℝ`:

1. **Condition `(*)`**: `HasConditionStar`, requiring `ω` to be eventually positive
   at `+∞` and `inf_{n ∈ ℕ+} liminf_{h → ∞} ω(h) / (n * ω(h / n)) = 0` in `EReal`, together with
   its unfolding, extraction, and verification lemmas.
2. **Examples and non-examples**:
   - Power moduli `h ↦ h ^ α` for `α ∈ (0, 1)` satisfy `(*)`
     (`Papers.arxiv_2403_14901.hasConditionStar_rpow`).
   - Concave moduli agreeing with `h ^ α * (log h) ^ β + C` for `h ≥ h₀` (`α ∈ [0, 1)`, `β > 0`)
     satisfy `(*)` (`exists_concave_modulus_rpow_mul_log_rpow_hasConditionStar`).
   - The identity modulus `h ↦ h` does not satisfy `(*)`
     (`Papers.arxiv_2403_14901.not_hasConditionStar_id`).
   - Concave moduli agreeing with `h / (log h) ^ β + C` for `h ≥ h₀` (`β > 0`) fail `(*)`
     (`Papers.arxiv_2403_14901.exists_concave_modulus_div_log_rpow_not_hasConditionStar`).
3. **Consequences for concave moduli**: for a concave modulus `ω` satisfying `(*)`, we establish
   strict positivity on `(0, ∞)` and positive right-hand `liminf` of `ω(h) / h` at `0`,
   `lim_{h → ∞} ω(h) / h = 0`, and `liminf_{h → ∞} ω(h) / ω_η(h) = 0` for every positive
   nondecreasing `η` with `η(h) / h → 0`.

## Main declarations

* `Papers.arxiv_2403_14901.HasConditionStar`, `Papers.arxiv_2403_14901.hasConditionStar_def`,
  `hasConditionStar_iff`, `HasConditionStar.eventually_pos`,
  `HasConditionStar.exists_liminf_lt`, `hasConditionStar_of_forall_pos`.
* `Papers.arxiv_2403_14901.hasConditionStar_rpow`,
  `Papers.arxiv_2403_14901.exists_concave_modulus_rpow_mul_log_rpow_hasConditionStar`,
  `Papers.arxiv_2403_14901.not_hasConditionStar_id`,
  `Papers.arxiv_2403_14901.exists_concave_modulus_div_log_rpow_not_hasConditionStar`.
* `pos_of_hasConditionStar`, `liminf_div_pos_of_hasConditionStar`,
  `Papers.arxiv_2403_14901.tendsto_div_atTop_zero_of_hasConditionStar`,
  `Papers.arxiv_2403_14901.liminf_div_omegaEta_eq_zero_of_hasConditionStar`,
  `Papers.arxiv_2403_14901.frequently_div_omegaEta_lt_of_hasConditionStar`,
  `Papers.arxiv_2403_14901.liminf_real_div_omegaEta_eq_zero_of_hasConditionStar`.

## Source correspondence

Read against `main.tex` (`arXiv:2403.14901v1`), Section 5:
* `\label{de_condition}`: `Papers.arxiv_2403_14901.HasConditionStar`.
* `\label{eq_condition}`: `Papers.arxiv_2403_14901.hasConditionStar_rpow`.
* `\label{re_condition}` (i)–(iii):
  `Papers.arxiv_2403_14901.exists_concave_modulus_rpow_mul_log_rpow_hasConditionStar`,
  `Papers.arxiv_2403_14901.not_hasConditionStar_id`,
  `Papers.arxiv_2403_14901.exists_concave_modulus_div_log_rpow_not_hasConditionStar`.
* `\label{le_condition}` (i)–(iii) and `\label{eq_liminf}`:
  `pos_of_hasConditionStar`, `liminf_div_pos_of_hasConditionStar`,
  `Papers.arxiv_2403_14901.tendsto_div_atTop_zero_of_hasConditionStar`,
  `Papers.arxiv_2403_14901.liminf_div_omegaEta_eq_zero_of_hasConditionStar`,
  `Papers.arxiv_2403_14901.frequently_div_omegaEta_lt_of_hasConditionStar`,
  `Papers.arxiv_2403_14901.liminf_real_div_omegaEta_eq_zero_of_hasConditionStar`.
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2403_14901

/-! ### Condition `(*)` -/

section ConditionStar

/-- A function `ω : ℝ → ℝ` satisfies condition `(*)` if it is eventually positive as `h → ∞` and
`inf_{n ∈ ℕ+} liminf_{h → ∞} ω(h) / (n * ω(h / n)) = 0` in `EReal`. -/
def HasConditionStar (ω : ℝ → ℝ) : Prop :=
  (∀ᶠ h : ℝ in Filter.atTop, 0 < ω h) ∧
    ⨅ n : ℕ+, Filter.liminf
      (fun h : ℝ ↦ ((ω h / ((n : ℝ) * ω (h / (n : ℝ))) : ℝ) : EReal)) Filter.atTop = 0

/-- Definitional unfolding of `HasConditionStar`. -/
theorem hasConditionStar_def (ω : ℝ → ℝ) :
    HasConditionStar ω ↔
      (∀ᶠ h : ℝ in Filter.atTop, 0 < ω h) ∧
        ⨅ n : ℕ+, Filter.liminf
          (fun h : ℝ ↦ ((ω h / ((n : ℝ) * ω (h / (n : ℝ))) : ℝ) : EReal)) Filter.atTop = 0 :=
  Iff.rfl

@[simp, grind =]
theorem hasConditionStar_iff (ω : ℝ → ℝ) :
    HasConditionStar ω ↔
      (∀ᶠ h : ℝ in Filter.atTop, 0 < ω h) ∧
        ⨅ n : ℕ+, Filter.liminf
          (fun h : ℝ ↦ ((ω h / ((n : ℝ) * ω (h / (n : ℝ))) : ℝ) : EReal)) Filter.atTop = 0 :=
  Iff.rfl

/-- A function satisfying condition `(*)` is eventually positive at `+∞`. -/
theorem HasConditionStar.eventually_pos {ω : ℝ → ℝ} (hω : HasConditionStar ω) :
    ∀ᶠ h : ℝ in Filter.atTop, 0 < ω h :=
  hω.1

/-- If `ω` satisfies condition `(*)`, then for every `ε > 0` there exists `n : ℕ+` such that
`liminf_{h → ∞} ω(h) / (n * ω(h / n)) < ε` in `EReal`. -/
theorem HasConditionStar.exists_liminf_lt {ω : ℝ → ℝ} (hω : HasConditionStar ω)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ+, Filter.liminf
      (fun h : ℝ ↦ ((ω h / ((n : ℝ) * ω (h / (n : ℝ))) : ℝ) : EReal)) Filter.atTop <
      (ε : EReal) := by
  have hlt :
      ⨅ n : ℕ+, Filter.liminf
        (fun h : ℝ ↦ ((ω h / ((n : ℝ) * ω (h / (n : ℝ))) : ℝ) : EReal)) Filter.atTop <
        (ε : EReal) := by
    rw [hω.2]
    exact EReal.coe_pos.mpr hε
  exact iInf_lt_iff.mp hlt

private lemma ereal_le_zero_of_forall_pos {x : EReal}
    (hx : ∀ ε : ℝ, 0 < ε → x ≤ (ε : EReal)) : x ≤ 0 := by
  induction x using EReal.rec with
  | bot => exact bot_le
  | coe r =>
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
    by_contra h
    push Not at h
    have hle := EReal.coe_le_coe_iff.mp (hx (r / 2) (half_pos h))
    linarith
  | top => exact absurd (hx 1 zero_lt_one) (not_le_of_gt (EReal.coe_lt_top 1))

private lemma tendsto_div_pnat_atTop (n : ℕ+) :
    Filter.Tendsto (fun h : ℝ ↦ h / (n : ℝ)) Filter.atTop Filter.atTop := by
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
  refine Filter.tendsto_atTop.mpr fun b ↦ ?_
  filter_upwards [Filter.eventually_ge_atTop (b * (n : ℝ))] with h hh
  exact (le_div_iff₀ hn).mpr hh

private lemma zero_le_liminf_ratio_of_eventually_pos {ω : ℝ → ℝ}
    (hpos : ∀ᶠ h : ℝ in Filter.atTop, 0 < ω h) (n : ℕ+) :
    (0 : EReal) ≤ Filter.liminf
      (fun h : ℝ ↦ ((ω h / ((n : ℝ) * ω (h / (n : ℝ))) : ℝ) : EReal)) Filter.atTop := by
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
  refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [hpos, (tendsto_div_pnat_atTop n).eventually hpos] with h hh hhdiv
  exact EReal.coe_nonneg.mpr (div_nonneg hh.le (mul_nonneg hn.le hhdiv.le))

/-- Constructor for `HasConditionStar`: if `ω` is eventually positive at `+∞` and for every
`ε > 0` some `n : ℕ+` has `liminf_{h → ∞} ω(h) / (n * ω(h / n)) ≤ ε`, then `ω` satisfies `(*)`. -/
theorem hasConditionStar_of_forall_pos {ω : ℝ → ℝ}
    (hpos : ∀ᶠ h : ℝ in Filter.atTop, 0 < ω h)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ n : ℕ+, Filter.liminf
      (fun h : ℝ ↦ ((ω h / ((n : ℝ) * ω (h / (n : ℝ))) : ℝ) : EReal)) Filter.atTop ≤
      (ε : EReal)) :
    HasConditionStar ω := by
  refine ⟨hpos, le_antisymm ?_ ?_⟩
  · refine ereal_le_zero_of_forall_pos fun ε hε ↦ ?_
    obtain ⟨n, hn⟩ := hsmall ε hε
    exact (iInf_le _ n).trans hn
  · exact le_iInf fun n ↦ zero_le_liminf_ratio_of_eventually_pos hpos n

end ConditionStar

/-! ### Examples and Non-Examples -/

section Examples

private lemma tendsto_ereal_liminf_eq {u : ℝ → ℝ} {l : ℝ}
    (hu : Filter.Tendsto u Filter.atTop (nhds l)) :
    Filter.liminf (fun h : ℝ ↦ ((u h : ℝ) : EReal)) Filter.atTop = (l : EReal) :=
  ((continuous_coe_real_ereal.tendsto l).comp hu).liminf_eq

private lemma not_hasConditionStar_of_liminf_eq_one {ω : ℝ → ℝ}
    (hlim : ∀ n : ℕ+, Filter.liminf
      (fun h : ℝ ↦ ((ω h / ((n : ℝ) * ω (h / (n : ℝ))) : ℝ) : EReal)) Filter.atTop = 1) :
    ¬ HasConditionStar ω := by
  intro hstar
  have h0 := hstar.2
  simp only [hlim, ciInf_const] at h0
  exact one_ne_zero h0

private lemma exists_pnat_inv_rpow_le {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε) :
    ∃ n : ℕ+, 1 / (n : ℝ) ^ γ ≤ ε := by
  have hev : ∀ᶠ x : ℝ in Filter.atTop, x ^ (-γ) < ε :=
    (tendsto_rpow_neg_atTop hγ) (Iio_mem_nhds hε)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hev
  let m : ℕ := max 1 (Nat.ceil M)
  let n : ℕ+ := ⟨m, lt_of_lt_of_le zero_lt_one (le_max_left _ _)⟩
  have hM_le : M ≤ (n : ℝ) :=
    (Nat.le_ceil M).trans (by exact_mod_cast le_max_right 1 (Nat.ceil M))
  refine ⟨n, ?_⟩
  rw [one_div, ← Real.rpow_neg (Nat.cast_nonneg _)]
  exact (hM (n : ℝ) hM_le).le

/-- Every power modulus `h ↦ h ^ α` with `α ∈ (0, 1)` satisfies condition `(*)`. -/
theorem hasConditionStar_rpow {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    HasConditionStar (fun h : ℝ ↦ h ^ α) := by
  have hpos : ∀ᶠ h : ℝ in Filter.atTop, 0 < h ^ α := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with h hh
    exact Real.rpow_pos_of_pos hh α
  refine hasConditionStar_of_forall_pos hpos fun ε hε ↦ ?_
  obtain ⟨n, hn_le⟩ := exists_pnat_inv_rpow_le (sub_pos.mpr hα.2) hε
  refine ⟨n, ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
  have heq : ∀ᶠ h : ℝ in Filter.atTop,
      (((h ^ α / ((n : ℝ) * (h / (n : ℝ)) ^ α) : ℝ) : EReal)) =
        ((1 / (n : ℝ) ^ (1 - α) : ℝ) : EReal) := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with h hh
    congr 1
    rw [Real.div_rpow hh.le hn_pos.le, Real.rpow_sub hn_pos, Real.rpow_one]
    have hhα : h ^ α ≠ 0 := (Real.rpow_pos_of_pos hh α).ne'
    have hnα : (n : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos hn_pos α).ne'
    field_simp [hhα, hnα, hn_pos.ne']
  rw [Filter.liminf_congr heq, Filter.liminf_const, EReal.coe_le_coe_iff]
  exact hn_le

/-- The identity modulus `h ↦ h` does not satisfy condition `(*)`. -/
theorem not_hasConditionStar_id : ¬ HasConditionStar (fun h : ℝ ↦ h) := by
  refine not_hasConditionStar_of_liminf_eq_one fun n ↦ ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
  have heq : ∀ᶠ h : ℝ in Filter.atTop,
      ((h / ((n : ℝ) * (h / (n : ℝ))) : ℝ) : EReal) = 1 := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with h hh
    rw [mul_div_cancel₀ h hn_pos.ne', div_self hh.ne', EReal.coe_one]
  rw [Filter.liminf_congr heq, Filter.liminf_const]

/-- Piecewise-linear extension of a `C²` nonnegative concave function on `[h₀, ∞)` (`h₀ > 1`) to a
concave modulus on `[0, ∞)` agreeing with `f + C` on `[h₀, ∞)`. -/
private lemma exists_concave_modulus_extension {f f' f'' : ℝ → ℝ} {h₀ : ℝ}
    (hh₀ : 1 < h₀)
    (hf_nonneg : ∀ x ≥ h₀, 0 ≤ f x)
    (hf_deriv : ∀ x ≥ h₀, HasDerivAt f (f' x) x)
    (hf'_deriv : ∀ x ≥ h₀, HasDerivAt f' (f'' x) x)
    (hf''_nonpos : ∀ x ≥ h₀, f'' x ≤ 0) :
    ∃ (C : ℝ) (ω : ℝ → ℝ),
      0 ≤ C ∧ IsModulus ω ∧ ConcaveOn ℝ (Set.Ici 0) ω ∧ ∀ h ≥ h₀, ω h = f h + C := by
  have hh₀_pos : 0 < h₀ := lt_trans zero_lt_one hh₀
  have hcont_f : ContinuousOn f (Set.Ici h₀) :=
    fun x hx ↦ (hf_deriv x hx).continuousAt.continuousWithinAt
  have hcont_f' : ContinuousOn f' (Set.Ici h₀) :=
    fun x hx ↦ (hf'_deriv x hx).continuousAt.continuousWithinAt
  have hconc_f : ConcaveOn ℝ (Set.Ici h₀) f :=
    concaveOn_of_hasDerivWithinAt2_nonpos (f' := f') (f'' := f'') (convex_Ici h₀) hcont_f
      (fun x hx ↦ (hf_deriv x (by rwa [interior_Ici] at hx : h₀ < x).le).hasDerivWithinAt)
      (fun x hx ↦ (hf'_deriv x (by rwa [interior_Ici] at hx : h₀ < x).le).hasDerivWithinAt)
      (fun x hx ↦ hf''_nonpos x (by rwa [interior_Ici] at hx : h₀ < x).le)
  have hf'_anti : AntitoneOn f' (Set.Ici h₀) :=
    antitoneOn_of_deriv_nonpos (convex_Ici h₀) hcont_f'
      (fun x hx ↦ by
        have hlt : h₀ < x := by rwa [interior_Ici] at hx
        exact (hf'_deriv x hlt.le).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        have hlt : h₀ < x := by rwa [interior_Ici] at hx
        rw [(hf'_deriv x hlt.le).deriv]
        exact hf''_nonpos x hlt.le)
  let C : ℝ := max 0 (h₀ * f' h₀ - f h₀)
  have hC_nonneg : 0 ≤ C := le_max_left 0 _
  let m : ℝ := (f h₀ + C) / h₀
  have hm_nonneg : 0 ≤ m := div_nonneg (add_nonneg (hf_nonneg h₀ le_rfl) hC_nonneg) hh₀_pos.le
  have hm0 : m * h₀ = f h₀ + C := div_mul_cancel₀ (f h₀ + C) hh₀_pos.ne'
  have hf'_le_m : f' h₀ ≤ m := by
    rw [le_div_iff₀ hh₀_pos]
    linarith [le_max_right (0 : ℝ) (h₀ * f' h₀ - f h₀)]
  have hbelow_line : ∀ y ≥ h₀, f y + C ≤ m * y := by
    intro y hy
    rcases eq_or_lt_of_le hy with rfl | hlt
    · linarith
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt
        (hcont_f.mono Icc_subset_Ici_self) (fun x hx ↦ hf_deriv x hx.1.le)
      have hsec : f y - f h₀ ≤ f' h₀ * (y - h₀) :=
        (div_le_iff₀ (sub_pos.mpr hlt)).mp (hslope ▸ hf'_anti le_rfl hc.1.le hc.1.le)
      have hmul : f' h₀ * (y - h₀) ≤ m * (y - h₀) :=
        mul_le_mul_of_nonneg_right hf'_le_m (sub_nonneg.mpr hy)
      linarith
  let ω : ℝ → ℝ := fun h ↦ if h ≤ h₀ then m * h else f h + C
  have hω_eq : ∀ h ≥ h₀, ω h = f h + C := by
    intro h hh
    dsimp only [ω]
    rcases eq_or_lt_of_le hh with rfl | hlt
    · simp only [le_refl, ↓reduceIte]; exact hm0
    · simp only [not_le.mpr hlt, ↓reduceIte]
  have hω_nonneg : ∀ t ≥ 0, 0 ≤ ω t := by
    intro t ht
    dsimp only [ω]
    split_ifs with hle
    · exact mul_nonneg hm_nonneg ht
    · exact add_nonneg (hf_nonneg t (le_of_not_ge hle)) hC_nonneg
  have hω_conc : ConcaveOn ℝ (Set.Ici 0) ω := by
    refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
    wlog hxy : x ≤ y generalizing x y a b
    · simpa only [add_comm] using this y hy x hx b a hb ha (by linarith) (le_of_not_ge hxy)
    simp only [smul_eq_mul]
    set z : ℝ := a * x + b * y
    by_cases hy_le : y ≤ h₀
    · have hx_le : x ≤ h₀ := hxy.trans hy_le
      have hz_le : z ≤ h₀ := by nlinarith
      simp only [ω, hx_le, hy_le, hz_le, ↓reduceIte]
      linarith
    · push Not at hy_le
      by_cases hx_ge : h₀ ≤ x
      · have hz_ge : h₀ ≤ z := by nlinarith
        rw [hω_eq x hx_ge, hω_eq y hy_le.le, hω_eq z hz_ge]
        have hcf := hconc_f.2 hx_ge hy_le.le ha hb hab
        simp only [smul_eq_mul] at hcf
        nlinarith
      · push Not at hx_ge
        have hωx : ω x = m * x := by simp only [ω, hx_ge.le, ↓reduceIte]
        have hωy : ω y = f y + C := hω_eq y hy_le.le
        have hωy_le : ω y ≤ m * y := hωy ▸ hbelow_line y hy_le.le
        by_cases hz_le : z ≤ h₀
        · have hωz : ω z = m * z := by simp only [ω, hz_le, ↓reduceIte]
          rw [hωx, hωz]
          nlinarith
        · push Not at hz_le
          have hωz : ω z = f z + C := hω_eq z hz_le.le
          have hyh₀_pos : 0 < y - h₀ := sub_pos.mpr hy_le
          let l₁ : ℝ := (y - z) / (y - h₀)
          let l₂ : ℝ := (z - h₀) / (y - h₀)
          have hl₁_nonneg : 0 ≤ l₁ := div_nonneg (by nlinarith) hyh₀_pos.le
          have hl₂_nonneg : 0 ≤ l₂ := div_nonneg (sub_nonneg.mpr hz_le.le) hyh₀_pos.le
          have hl_sum : l₁ + l₂ = 1 := by dsimp only [l₁, l₂]; field_simp [hyh₀_pos.ne']; ring
          have hl_comb : l₁ * h₀ + l₂ * y = z := by
            dsimp only [l₁, l₂]; field_simp [hyh₀_pos.ne']; ring
          have hcf := hconc_f.2 le_rfl hy_le.le hl₁_nonneg hl₂_nonneg hl_sum
          simp only [smul_eq_mul] at hcf
          rw [hl_comb] at hcf
          have hbl₂_nonneg : 0 ≤ b - l₂ := by
            dsimp only [l₂]; rw [sub_nonneg, div_le_iff₀ hyh₀_pos]; nlinarith
          have hmul : (b - l₂) * ω y ≤ (b - l₂) * (m * y) :=
            mul_le_mul_of_nonneg_left hωy_le hbl₂_nonneg
          have hlin_id : a * (m * x) + (b - l₂) * (m * y) = l₁ * (m * h₀) := by
            have h1 : a * x + (b - l₂) * y = l₁ * h₀ := by linarith
            calc
              a * (m * x) + (b - l₂) * (m * y) = m * (a * x + (b - l₂) * y) := by ring
              _ = m * (l₁ * h₀) := by rw [h1]
              _ = l₁ * (m * h₀) := by ring
          have h1 : l₁ * (m * h₀) + l₂ * ω y ≤ ω z := by
            rw [hm0, hωy, hωz]
            nlinarith [hl_sum, hcf]
          rw [hωx]
          linarith
  have hω_mono : MonotoneOn ω (Set.Ici 0) := concaveOn_Ici_monotoneOn hω_conc hω_nonneg
  have hω_tendsto : Filter.Tendsto ω (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hev : ω =ᶠ[nhdsWithin 0 (Set.Ioi 0)] fun h ↦ m * h := by
      filter_upwards [Ioo_mem_nhdsGT hh₀_pos] with h hh
      simp only [ω, hh.2.le, ↓reduceIte]
    refine Filter.Tendsto.congr' hev.symm ?_
    have ht : Filter.Tendsto (fun h : ℝ ↦ m * h) (nhds 0) (nhds 0) := by
      simpa only [mul_zero] using (continuous_const_mul m).tendsto 0
    exact ht.mono_left nhdsWithin_le_nhds
  exact ⟨C, ω, hC_nonneg, (isModulus_iff ω).mpr ⟨hω_nonneg, hω_mono, hω_tendsto⟩, hω_conc, hω_eq⟩

private lemma tendsto_log_div_atTop_one (n : ℕ+) :
    Filter.Tendsto (fun h : ℝ ↦ Real.log (h / (n : ℝ)) / Real.log h) Filter.atTop (nhds 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
  have hsub : Filter.Tendsto (fun h : ℝ ↦ 1 - Real.log (n : ℝ) / Real.log h)
      Filter.atTop (nhds 1) := by
    simpa only [sub_zero] using
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)
  refine hsub.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with h hh
  rw [Real.log_div (lt_trans zero_lt_one hh).ne' hn_pos.ne', sub_div,
    div_self (Real.log_pos hh).ne']

private lemma tendsto_rpow_mul_log_rpow_atTop {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) :
    Filter.Tendsto (fun h : ℝ ↦ h ^ α * (Real.log h) ^ β) Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_
    ((tendsto_rpow_atTop hβ).comp Real.tendsto_log_atTop)
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with h hh
  have h1 : 1 ≤ h ^ α := Real.one_le_rpow hh hα
  have h2 : 0 ≤ (Real.log h) ^ β := Real.rpow_nonneg (Real.log_nonneg hh) β
  dsimp only [Function.comp_def]
  nlinarith

private lemma hasDerivAt_rpow_mul_log_rpow {α β x : ℝ} (hx : 1 < x) :
    HasDerivAt (fun h : ℝ ↦ h ^ α * (Real.log h) ^ β)
      (α * x ^ (α - 1) * (Real.log x) ^ β + β * x ^ (α - 1) * (Real.log x) ^ (β - 1)) x ∧
    HasDerivAt (fun h : ℝ ↦
        α * h ^ (α - 1) * (Real.log h) ^ β + β * h ^ (α - 1) * (Real.log h) ^ (β - 1))
      (x ^ (α - 2) * (Real.log x) ^ (β - 2) *
        (α * (α - 1) * (Real.log x) ^ 2 + β * (2 * α - 1) * Real.log x + β * (β - 1))) x := by
  have hx_pos : 0 < x := lt_trans zero_lt_one hx
  have hlog_pos : 0 < Real.log x := Real.log_pos hx
  have hl1 : HasDerivAt (fun t : ℝ ↦ (Real.log t) ^ β)
      (x⁻¹ * β * (Real.log x) ^ (β - 1)) x :=
    (Real.hasDerivAt_log hx_pos.ne').rpow_const (Or.inl hlog_pos.ne')
  constructor
  · refine ((Real.hasDerivAt_rpow_const (Or.inl hx_pos.ne')).mul hl1).congr_deriv ?_
    have hpow : x ^ α * x⁻¹ = x ^ (α - 1) := by
      rw [Real.rpow_sub hx_pos, Real.rpow_one, div_eq_mul_inv]
    calc
      α * x ^ (α - 1) * (Real.log x) ^ β + x ^ α * (x⁻¹ * β * (Real.log x) ^ (β - 1))
          = α * x ^ (α - 1) * (Real.log x) ^ β +
              β * (x ^ α * x⁻¹) * (Real.log x) ^ (β - 1) := by ring
      _ = α * x ^ (α - 1) * (Real.log x) ^ β +
            β * x ^ (α - 1) * (Real.log x) ^ (β - 1) := by rw [hpow]
  · have hx1 : HasDerivAt (fun t : ℝ ↦ t ^ (α - 1)) ((α - 1) * x ^ (α - 1 - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx_pos.ne')
    have hl2 : HasDerivAt (fun t : ℝ ↦ (Real.log t) ^ (β - 1))
        (x⁻¹ * (β - 1) * (Real.log x) ^ (β - 1 - 1)) x :=
      (Real.hasDerivAt_log hx_pos.ne').rpow_const (Or.inl hlog_pos.ne')
    refine (((hx1.const_mul α).mul hl1).add ((hx1.const_mul β).mul hl2)).congr_deriv ?_
    have hx_inv : x ^ (α - 1) * x⁻¹ = x ^ (α - 2) := by
      rw [← Real.rpow_neg_one x, ← Real.rpow_add hx_pos]
      congr 1; ring
    have hl_pow1 : (Real.log x) ^ (β - 1) = (Real.log x) ^ (β - 2) * Real.log x := by
      rw [show β - 1 = (β - 2) + 1 by ring, Real.rpow_add hlog_pos, Real.rpow_one]
    have hl_pow0 : (Real.log x) ^ β = (Real.log x) ^ (β - 2) * (Real.log x) ^ 2 := by
      rw [← Real.rpow_natCast (Real.log x) 2, ← Real.rpow_add hlog_pos]
      congr 1; norm_num
    rw [show α - 1 - 1 = α - 2 by ring, show β - 1 - 1 = β - 2 by ring]
    calc
      α * ((α - 1) * x ^ (α - 2)) * (Real.log x) ^ β +
          α * x ^ (α - 1) * (x⁻¹ * β * (Real.log x) ^ (β - 1)) +
        (β * ((α - 1) * x ^ (α - 2)) * (Real.log x) ^ (β - 1) +
          β * x ^ (α - 1) * (x⁻¹ * (β - 1) * (Real.log x) ^ (β - 2)))
          = α * (α - 1) * x ^ (α - 2) * (Real.log x) ^ β +
              α * β * (x ^ (α - 1) * x⁻¹) * (Real.log x) ^ (β - 1) +
              β * (α - 1) * x ^ (α - 2) * (Real.log x) ^ (β - 1) +
              β * (β - 1) * (x ^ (α - 1) * x⁻¹) * (Real.log x) ^ (β - 2) := by ring
      _ = α * (α - 1) * x ^ (α - 2) * ((Real.log x) ^ (β - 2) * (Real.log x) ^ 2) +
            α * β * x ^ (α - 2) * ((Real.log x) ^ (β - 2) * Real.log x) +
            β * (α - 1) * x ^ (α - 2) * ((Real.log x) ^ (β - 2) * Real.log x) +
            β * (β - 1) * x ^ (α - 2) * (Real.log x) ^ (β - 2) := by
          rw [hx_inv, hl_pow0, hl_pow1]
      _ = x ^ (α - 2) * (Real.log x) ^ (β - 2) *
            (α * (α - 1) * (Real.log x) ^ 2 + β * (2 * α - 1) * Real.log x + β * (β - 1)) := by
          ring

/-- For `α ∈ [0, 1)` and `β > 0`, there exist `C ≥ 0`, `h₀ > 1`, and a concave modulus `ω`
agreeing with `h ^ α * (log h) ^ β + C` on `[h₀, ∞)` that satisfies condition `(*)`. -/
theorem exists_concave_modulus_rpow_mul_log_rpow_hasConditionStar {α β : ℝ}
    (hα : α ∈ Set.Ico (0 : ℝ) 1) (hβ : 0 < β) :
    ∃ (C h₀ : ℝ) (ω : ℝ → ℝ),
      0 ≤ C ∧ 1 < h₀ ∧ IsModulus ω ∧ ConcaveOn ℝ (Set.Ici 0) ω ∧
        (∀ h ≥ h₀, ω h = h ^ α * (Real.log h) ^ β + C) ∧ HasConditionStar ω := by
  let L₀ : ℝ := if α = 0 then max 1 β else max 1 ((β + β ^ 2) / (α * (1 - α)))
  have hL₀_ge_one : 1 ≤ L₀ := by dsimp only [L₀]; split_ifs <;> exact le_max_left 1 _
  have hL₀_pos : 0 < L₀ := lt_of_lt_of_le zero_lt_one hL₀_ge_one
  let h₀ : ℝ := Real.exp L₀
  have hh₀ : 1 < h₀ := Real.one_lt_exp_iff.mpr hL₀_pos
  have hh₀_pos : 0 < h₀ := lt_trans zero_lt_one hh₀
  have hlog_ge : ∀ x ≥ h₀, L₀ ≤ Real.log x := fun x hx ↦ by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos L₀) hx
  have hf''_nonpos : ∀ x ≥ h₀,
      x ^ (α - 2) * (Real.log x) ^ (β - 2) *
        (α * (α - 1) * (Real.log x) ^ 2 + β * (2 * α - 1) * Real.log x + β * (β - 1)) ≤ 0 := by
    intro x hx
    have hL : L₀ ≤ Real.log x := hlog_ge x hx
    have hlog_ge_one : 1 ≤ Real.log x := hL₀_ge_one.trans hL
    have hpref : 0 ≤ x ^ (α - 2) * (Real.log x) ^ (β - 2) :=
      mul_nonneg (Real.rpow_nonneg (lt_of_lt_of_le hh₀_pos hx).le _)
        (Real.rpow_nonneg (lt_of_lt_of_le zero_lt_one hlog_ge_one).le _)
    refine mul_nonpos_of_nonneg_of_nonpos hpref ?_
    by_cases hα0 : α = 0
    · subst hα0
      have hβ_le : β ≤ Real.log x :=
        (by simp only [L₀, ↓reduceIte]; exact le_max_right 1 β : β ≤ L₀).trans hL
      nlinarith
    · have hden_pos : 0 < α * (1 - α) :=
        mul_pos (lt_of_le_of_ne hα.1 (Ne.symm hα0)) (sub_pos.mpr hα.2)
      have hbound : (β + β ^ 2) / (α * (1 - α)) ≤ Real.log x :=
        (by simp only [L₀, hα0, ↓reduceIte]; exact le_max_right 1 _ : _ ≤ L₀).trans hL
      have hmul : β + β ^ 2 ≤ Real.log x * (α * (1 - α)) := (div_le_iff₀ hden_pos).mp hbound
      have hα2 : 2 * α - 1 ≤ 1 := by linarith [hα.2]
      have h1 : β * (2 * α - 1) * Real.log x ≤ β * Real.log x := by
        have hpos : 0 ≤ β * Real.log x := mul_nonneg hβ.le (le_trans zero_le_one hlog_ge_one)
        nlinarith [mul_le_mul_of_nonneg_right hα2 hpos]
      have h2 : β * (β - 1) ≤ β ^ 2 * Real.log x := by nlinarith [hβ, hlog_ge_one]
      nlinarith [hlog_ge_one, hmul, h1, h2]
  have hf_nonneg : ∀ x ≥ h₀, 0 ≤ x ^ α * (Real.log x) ^ β := fun x hx ↦
    mul_nonneg (Real.rpow_nonneg (lt_of_lt_of_le hh₀_pos hx).le α)
      (Real.rpow_nonneg (lt_of_lt_of_le hL₀_pos (hlog_ge x hx)).le β)
  obtain ⟨C, ω, hC_nonneg, hω_mod, hω_conc, hω_eq⟩ := exists_concave_modulus_extension hh₀
    hf_nonneg (fun x hx ↦ (hasDerivAt_rpow_mul_log_rpow (lt_of_lt_of_le hh₀ hx)).1)
    (fun x hx ↦ (hasDerivAt_rpow_mul_log_rpow (lt_of_lt_of_le hh₀ hx)).2) hf''_nonpos
  have hstar : HasConditionStar ω := by
    have hpos : ∀ᶠ h : ℝ in Filter.atTop, 0 < ω h := by
      filter_upwards [Filter.eventually_ge_atTop h₀] with h hh
      rw [hω_eq h hh]
      have hf_pos : 0 < h ^ α * (Real.log h) ^ β :=
        mul_pos (Real.rpow_pos_of_pos (lt_of_lt_of_le hh₀_pos hh) α)
          (Real.rpow_pos_of_pos (lt_of_lt_of_le hL₀_pos (hlog_ge h hh)) β)
      linarith
    refine hasConditionStar_of_forall_pos hpos fun ε hε ↦ ?_
    obtain ⟨n, hn_le⟩ := exists_pnat_inv_rpow_le (sub_pos.mpr hα.2) hε
    refine ⟨n, ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
    have hCdiv : Filter.Tendsto (fun h : ℝ ↦ C / (h ^ α * (Real.log h) ^ β))
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_rpow_mul_log_rpow_atTop hα.1 hβ)
    have hnum : Filter.Tendsto (fun h : ℝ ↦ 1 + C / (h ^ α * (Real.log h) ^ β))
        Filter.atTop (nhds 1) := by
      simpa only [add_zero] using tendsto_const_nhds.add hCdiv
    have hlog_rpow : Filter.Tendsto (fun h : ℝ ↦ (Real.log (h / (n : ℝ)) / Real.log h) ^ β)
        Filter.atTop (nhds 1) := by
      have hcont : ContinuousAt (fun t : ℝ ↦ t ^ β) 1 :=
        Real.continuousAt_rpow_const 1 β (Or.inl one_ne_zero)
      simpa only [Function.comp_def, Real.one_rpow] using
        hcont.tendsto.comp (tendsto_log_div_atTop_one n)
    have hden : Filter.Tendsto
        (fun h : ℝ ↦ (n : ℝ) ^ (1 - α) * (Real.log (h / (n : ℝ)) / Real.log h) ^ β +
          (n : ℝ) * (C / (h ^ α * (Real.log h) ^ β)))
        Filter.atTop (nhds ((n : ℝ) ^ (1 - α))) := by
      simpa only [mul_one, mul_zero, add_zero] using
        (hlog_rpow.const_mul ((n : ℝ) ^ (1 - α))).add (hCdiv.const_mul (n : ℝ))
    have hratio : Filter.Tendsto (fun h : ℝ ↦ ω h / ((n : ℝ) * ω (h / (n : ℝ))))
        Filter.atTop (nhds (1 / (n : ℝ) ^ (1 - α))) := by
      refine (hnum.div hden (Real.rpow_pos_of_pos hn_pos (1 - α)).ne').congr' ?_
      filter_upwards [Filter.eventually_ge_atTop ((n : ℝ) * h₀)] with h hh
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast n.pos
      have hh_ge : h₀ ≤ h := by nlinarith
      have hdiv_ge : h₀ ≤ h / (n : ℝ) := (le_div_iff₀ hn_pos).mpr (by linarith)
      rw [hω_eq h hh_ge, hω_eq (h / (n : ℝ)) hdiv_ge]
      have hh_pos : 0 < h := lt_of_lt_of_le hh₀_pos hh_ge
      have hlog_pos : 0 < Real.log h := lt_of_lt_of_le hL₀_pos (hlog_ge h hh_ge)
      have hlogdiv_pos : 0 < Real.log (h / (n : ℝ)) :=
        lt_of_lt_of_le hL₀_pos (hlog_ge (h / (n : ℝ)) hdiv_ge)
      have hf_ne : h ^ α * (Real.log h) ^ β ≠ 0 :=
        (mul_pos (Real.rpow_pos_of_pos hh_pos α) (Real.rpow_pos_of_pos hlog_pos β)).ne'
      have hnα_ne : (n : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos hn_pos α).ne'
      have hlogβ_ne : (Real.log h) ^ β ≠ 0 := (Real.rpow_pos_of_pos hlog_pos β).ne'
      dsimp only [Pi.div_apply]
      rw [Real.div_rpow hh_pos.le hn_pos.le, Real.div_rpow hlogdiv_pos.le hlog_pos.le,
        Real.rpow_sub hn_pos, Real.rpow_one]
      field_simp [hf_ne, hnα_ne, hlogβ_ne, hn_pos.ne']
    rw [tendsto_ereal_liminf_eq hratio, EReal.coe_le_coe_iff]
    exact hn_le
  exact ⟨C, h₀, ω, hC_nonneg, hh₀, hω_mod, hω_conc, hω_eq, hstar⟩

private lemma tendsto_log_rpow_div_self_zero {β : ℝ} (hβ : 0 < β) :
    Filter.Tendsto (fun h : ℝ ↦ (Real.log h) ^ β / h) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun h : ℝ ↦ Real.log h / h ^ (1 / (2 * β))) Filter.atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop (by positivity : (0 : ℝ) < 1 / (2 * β))).tendsto_div_nhds_zero
  have h2 : Filter.Tendsto (fun h : ℝ ↦ (Real.log h / h ^ (1 / (2 * β))) ^ β)
      Filter.atTop (nhds 0) := by
    have hcont : ContinuousAt (fun t : ℝ ↦ t ^ β) 0 :=
      Real.continuousAt_rpow_const 0 β (Or.inr hβ.le)
    simpa only [Function.comp_def, Real.zero_rpow hβ.ne'] using hcont.tendsto.comp h1
  have hprod : Filter.Tendsto
      (fun h : ℝ ↦ (Real.log h / h ^ (1 / (2 * β))) ^ β * h ^ (-(1 / 2 : ℝ)))
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using h2.mul (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2))
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with h hh
  have hh_pos : 0 < h := lt_trans zero_lt_one hh
  rw [Real.div_rpow (Real.log_pos hh).le (Real.rpow_nonneg hh_pos.le _), ← Real.rpow_mul hh_pos.le,
    show 1 / (2 * β) * β = (1 / 2 : ℝ) by field_simp [hβ.ne'], Real.rpow_neg hh_pos.le,
    ← div_eq_mul_inv, div_div, ← Real.rpow_add hh_pos]
  norm_num

private lemma hasDerivAt_div_log_rpow {β x : ℝ} (hx : 1 < x) :
    HasDerivAt (fun h : ℝ ↦ h / (Real.log h) ^ β)
      ((Real.log x) ^ (-β) - β * (Real.log x) ^ (-β - 1)) x ∧
    HasDerivAt (fun h : ℝ ↦ (Real.log h) ^ (-β) - β * (Real.log h) ^ (-β - 1))
      (-β * x⁻¹ * (Real.log x) ^ (-β - 2) * (Real.log x - (β + 1))) x := by
  have hx_pos : 0 < x := lt_trans zero_lt_one hx
  have hlog_pos : 0 < Real.log x := Real.log_pos hx
  have h1 : HasDerivAt (fun t : ℝ ↦ (Real.log t) ^ (-β))
      (x⁻¹ * (-β) * (Real.log x) ^ (-β - 1)) x :=
    (Real.hasDerivAt_log hx_pos.ne').rpow_const (Or.inl hlog_pos.ne')
  constructor
  · have hfun : (fun t : ℝ ↦ t * (Real.log t) ^ (-β)) =ᶠ[nhds x]
        fun h : ℝ ↦ h / (Real.log h) ^ β := by
      filter_upwards [Ioi_mem_nhds hx] with t ht
      rw [Real.rpow_neg (Real.log_nonneg ht.le), div_eq_mul_inv]
    refine (((hasDerivAt_id x).mul h1).congr_of_eventuallyEq hfun.symm).congr_deriv ?_
    have hxx : x * x⁻¹ = 1 := mul_inv_cancel₀ hx_pos.ne'
    calc
      1 * (Real.log x) ^ (-β) + x * (x⁻¹ * (-β) * (Real.log x) ^ (-β - 1))
          = (Real.log x) ^ (-β) - β * (x * x⁻¹) * (Real.log x) ^ (-β - 1) := by ring
      _ = (Real.log x) ^ (-β) - β * (Real.log x) ^ (-β - 1) := by rw [hxx, mul_one]
  · have h2 : HasDerivAt (fun t : ℝ ↦ (Real.log t) ^ (-β - 1))
        (x⁻¹ * (-β - 1) * (Real.log x) ^ (-β - 1 - 1)) x :=
      (Real.hasDerivAt_log hx_pos.ne').rpow_const (Or.inl hlog_pos.ne')
    refine (h1.sub (h2.const_mul β)).congr_deriv ?_
    have hpow : (Real.log x) ^ (-β - 1) = (Real.log x) ^ (-β - 2) * Real.log x := by
      rw [show -β - 1 = (-β - 2) + 1 by ring, Real.rpow_add hlog_pos, Real.rpow_one]
    rw [show -β - 1 - 1 = -β - 2 by ring, hpow]
    ring

/-- For `β > 0`, there exist `C ≥ 0`, `h₀ > 1`, and a concave modulus `ω` agreeing with
`h / (log h) ^ β + C` on `[h₀, ∞)` that does not satisfy condition `(*)`. -/
theorem exists_concave_modulus_div_log_rpow_not_hasConditionStar {β : ℝ} (hβ : 0 < β) :
    ∃ (C h₀ : ℝ) (ω : ℝ → ℝ),
      0 ≤ C ∧ 1 < h₀ ∧ IsModulus ω ∧ ConcaveOn ℝ (Set.Ici 0) ω ∧
        (∀ h ≥ h₀, ω h = h / (Real.log h) ^ β + C) ∧ ¬ HasConditionStar ω := by
  let L₀ : ℝ := β + 1
  have hL₀_pos : 0 < L₀ := by dsimp only [L₀]; linarith
  let h₀ : ℝ := Real.exp L₀
  have hh₀ : 1 < h₀ := Real.one_lt_exp_iff.mpr hL₀_pos
  have hh₀_pos : 0 < h₀ := lt_trans zero_lt_one hh₀
  have hlog_ge : ∀ x ≥ h₀, L₀ ≤ Real.log x := fun x hx ↦ by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos L₀) hx
  have hf''_nonpos : ∀ x ≥ h₀,
      -β * x⁻¹ * (Real.log x) ^ (-β - 2) * (Real.log x - (β + 1)) ≤ 0 := by
    intro x hx
    have h1 : 0 ≤ β * x⁻¹ * (Real.log x) ^ (-β - 2) :=
      mul_nonneg (mul_nonneg hβ.le (inv_nonneg.mpr (lt_of_lt_of_le hh₀_pos hx).le))
        (Real.rpow_nonneg (lt_of_lt_of_le hL₀_pos (hlog_ge x hx)).le _)
    have h2 : 0 ≤ Real.log x - (β + 1) := sub_nonneg.mpr (hlog_ge x hx)
    nlinarith
  have hf_nonneg : ∀ x ≥ h₀, 0 ≤ x / (Real.log x) ^ β := fun x hx ↦
    div_nonneg (lt_of_lt_of_le hh₀_pos hx).le
      (Real.rpow_nonneg (lt_of_lt_of_le hL₀_pos (hlog_ge x hx)).le β)
  obtain ⟨C, ω, hC_nonneg, hω_mod, hω_conc, hω_eq⟩ := exists_concave_modulus_extension hh₀
    hf_nonneg (fun x hx ↦ (hasDerivAt_div_log_rpow (lt_of_lt_of_le hh₀ hx)).1)
    (fun x hx ↦ (hasDerivAt_div_log_rpow (lt_of_lt_of_le hh₀ hx)).2) hf''_nonpos
  have hnot_star : ¬ HasConditionStar ω := by
    refine not_hasConditionStar_of_liminf_eq_one fun n ↦ ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
    have hCdiv : Filter.Tendsto (fun h : ℝ ↦ C * ((Real.log h) ^ β / h))
        Filter.atTop (nhds 0) := by
      simpa only [mul_zero] using (tendsto_log_rpow_div_self_zero hβ).const_mul C
    have hnum : Filter.Tendsto (fun h : ℝ ↦ 1 + C * ((Real.log h) ^ β / h))
        Filter.atTop (nhds 1) := by
      simpa only [add_zero] using tendsto_const_nhds.add hCdiv
    have hlog_inv : Filter.Tendsto (fun h : ℝ ↦ (Real.log (h / (n : ℝ)) / Real.log h) ^ (-β))
        Filter.atTop (nhds 1) := by
      have hcont : ContinuousAt (fun t : ℝ ↦ t ^ (-β)) 1 :=
        Real.continuousAt_rpow_const 1 (-β) (Or.inl one_ne_zero)
      simpa only [Function.comp_def, Real.one_rpow] using
        hcont.tendsto.comp (tendsto_log_div_atTop_one n)
    have hden : Filter.Tendsto
        (fun h : ℝ ↦ (Real.log (h / (n : ℝ)) / Real.log h) ^ (-β) +
          (n : ℝ) * (C * ((Real.log h) ^ β / h)))
        Filter.atTop (nhds 1) := by
      simpa only [mul_zero, add_zero] using hlog_inv.add (hCdiv.const_mul (n : ℝ))
    have hratio : Filter.Tendsto
        (fun h : ℝ ↦ ω h / ((n : ℝ) * ω (h / (n : ℝ)))) Filter.atTop (nhds 1) := by
      have hquot : Filter.Tendsto
          ((fun h : ℝ ↦ 1 + C * ((Real.log h) ^ β / h)) /
            fun h : ℝ ↦ (Real.log (h / (n : ℝ)) / Real.log h) ^ (-β) +
              (n : ℝ) * (C * ((Real.log h) ^ β / h)))
          Filter.atTop (nhds 1) := by
        simpa only [div_one] using hnum.div hden one_ne_zero
      refine hquot.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop ((n : ℝ) * h₀)] with h hh
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast n.pos
      have hh_ge : h₀ ≤ h := by nlinarith
      have hdiv_ge : h₀ ≤ h / (n : ℝ) := (le_div_iff₀ hn_pos).mpr (by linarith)
      rw [hω_eq h hh_ge, hω_eq (h / (n : ℝ)) hdiv_ge]
      have hh_pos : 0 < h := lt_of_lt_of_le hh₀_pos hh_ge
      have hlog_pos : 0 < Real.log h := lt_of_lt_of_le hL₀_pos (hlog_ge h hh_ge)
      have hlogdiv_pos : 0 < Real.log (h / (n : ℝ)) :=
        lt_of_lt_of_le hL₀_pos (hlog_ge (h / (n : ℝ)) hdiv_ge)
      have hlogβ_ne : (Real.log h) ^ β ≠ 0 := (Real.rpow_pos_of_pos hlog_pos β).ne'
      have hlogdivβ_ne : (Real.log (h / (n : ℝ))) ^ β ≠ 0 :=
        (Real.rpow_pos_of_pos hlogdiv_pos β).ne'
      dsimp only [Pi.div_apply]
      rw [Real.rpow_neg (div_nonneg hlogdiv_pos.le hlog_pos.le),
        Real.div_rpow hlogdiv_pos.le hlog_pos.le, inv_div]
      field_simp [hh_pos.ne', hn_pos.ne', hlogβ_ne, hlogdivβ_ne]
    simpa only [EReal.coe_one] using tendsto_ereal_liminf_eq hratio
  exact ⟨C, h₀, ω, hC_nonneg, hh₀, hω_mod, hω_conc, hω_eq, hnot_star⟩

end Examples

/-! ### Consequences for Concave Moduli -/

section Consequences

/-- Every concave modulus satisfying condition `(*)` is strictly positive on `(0, ∞)`. -/
theorem pos_of_hasConditionStar {ω : ℝ → ℝ} (hω : IsModulus ω)
    (hconc : ConcaveOn ℝ (Set.Ici 0) ω) (hstar : HasConditionStar ω)
    {h : ℝ} (hh : 0 < h) : 0 < ω h := by
  obtain ⟨M, hM_gt, hωM_pos⟩ :=
    ((Filter.eventually_gt_atTop h).and hstar.eventually_pos).exists
  have hM_pos : 0 < M := lt_trans hh hM_gt
  have hanti : AntitoneOn (fun t ↦ ω t / t) (Set.Ioi 0) :=
    concaveOn_Ici_div_antitoneOn hconc (fun t ht ↦ hω.nonneg ht)
  exact (div_pos_iff_of_pos_right hh).mp
    (lt_of_lt_of_le (div_pos hωM_pos hM_pos) (hanti hh hM_pos hM_gt.le))

/-- For a concave modulus `ω` satisfying condition `(*)`, the right-hand lower limit
`liminf_{h → 0+} ω(h) / h` is strictly positive in `EReal`. -/
theorem liminf_div_pos_of_hasConditionStar {ω : ℝ → ℝ} (hω : IsModulus ω)
    (hconc : ConcaveOn ℝ (Set.Ici 0) ω) (hstar : HasConditionStar ω) :
    0 < Filter.liminf (fun h : ℝ ↦ ((ω h / h : ℝ) : EReal)) (nhdsWithin 0 (Set.Ioi 0)) := by
  have hω1_pos : 0 < ω 1 := pos_of_hasConditionStar hω hconc hstar zero_lt_one
  have hanti : AntitoneOn (fun t ↦ ω t / t) (Set.Ioi 0) :=
    concaveOn_Ici_div_antitoneOn hconc (fun t ht ↦ hω.nonneg ht)
  have hle : ((ω 1 : ℝ) : EReal) ≤
      Filter.liminf (fun h : ℝ ↦ ((ω h / h : ℝ) : EReal)) (nhdsWithin 0 (Set.Ioi 0)) := by
    refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with h hh
    have h1 : ω 1 / 1 ≤ ω h / h := hanti hh.1 zero_lt_one hh.2.le
    rw [div_one] at h1
    exact EReal.coe_le_coe_iff.mpr h1
  exact lt_of_lt_of_le (EReal.coe_pos.mpr hω1_pos) hle

/-- For a concave modulus `ω` satisfying condition `(*)`, `ω(h) / h → 0` as `h → ∞`. -/
theorem tendsto_div_atTop_zero_of_hasConditionStar {ω : ℝ → ℝ} (hω : IsModulus ω)
    (hconc : ConcaveOn ℝ (Set.Ici 0) ω) (hstar : HasConditionStar ω) :
    Filter.Tendsto (fun h : ℝ ↦ ω h / h) Filter.atTop (nhds 0) := by
  have hω1_pos : 0 < ω 1 := pos_of_hasConditionStar hω hconc hstar zero_lt_one
  have hanti : AntitoneOn (fun t ↦ ω t / t) (Set.Ioi 0) :=
    concaveOn_Ici_div_antitoneOn hconc (fun t ht ↦ hω.nonneg ht)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨n, hn_lt⟩ := hstar.exists_liminf_lt (div_pos hε hω1_pos)
  have hfreq := Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hn_lt
  obtain ⟨h₀, hh₀_ge, hh₀_lt⟩ := Filter.frequently_atTop.mp hfreq (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
  have hh₀_pos : 0 < h₀ := lt_of_lt_of_le hn_pos hh₀_ge
  have hdiv_ge_one : 1 ≤ h₀ / (n : ℝ) := (one_le_div hn_pos).mpr hh₀_ge
  have hdiv_pos : 0 < h₀ / (n : ℝ) := lt_of_lt_of_le zero_lt_one hdiv_ge_one
  have hω_div_le : ω (h₀ / (n : ℝ)) ≤ (h₀ / (n : ℝ)) * ω 1 := by
    have h1 : ω (h₀ / (n : ℝ)) / (h₀ / (n : ℝ)) ≤ ω 1 / 1 := hanti zero_lt_one hdiv_pos hdiv_ge_one
    rw [div_one, div_le_iff₀ hdiv_pos] at h1
    linarith
  have hmul_le : (n : ℝ) * ω (h₀ / (n : ℝ)) ≤ h₀ * ω 1 := by
    have h1 := mul_le_mul_of_nonneg_left hω_div_le hn_pos.le
    have h2 : (n : ℝ) * ((h₀ / (n : ℝ)) * ω 1) = h₀ * ω 1 := by field_simp [hn_pos.ne']
    linarith
  have hden_pos : 0 < (n : ℝ) * ω (h₀ / (n : ℝ)) :=
    mul_pos hn_pos (pos_of_hasConditionStar hω hconc hstar hdiv_pos)
  have hωh₀_div_lt : ω h₀ / h₀ < ε := by
    have h1 : ω h₀ / (h₀ * ω 1) < ε / ω 1 :=
      lt_of_le_of_lt (div_le_div_of_nonneg_left (hω.nonneg hh₀_pos.le) hden_pos hmul_le)
        (EReal.coe_lt_coe_iff.mp hh₀_lt)
    have h2 := mul_lt_mul_of_pos_right h1 hω1_pos
    have hL : ω h₀ / (h₀ * ω 1) * ω 1 = ω h₀ / h₀ := by field_simp [hh₀_pos.ne', hω1_pos.ne']
    have hR : ε / ω 1 * ω 1 = ε := div_mul_cancel₀ ε hω1_pos.ne'
    linarith
  refine ⟨h₀, fun h hh ↦ ?_⟩
  have hh_pos : 0 < h := lt_of_lt_of_le hh₀_pos hh
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (hω.nonneg hh_pos.le) hh_pos.le)]
  exact lt_of_le_of_lt (hanti hh₀_pos hh_pos hh) hωh₀_div_lt

private lemma eventually_div_omegaEta_le_ratio {ω η : ℝ → ℝ} (hω : IsModulus ω)
    (hconc : ConcaveOn ℝ (Set.Ici 0) ω) (hstar : HasConditionStar ω)
    (hη : ∀ t > 0, 0 < η t) (hη_mono : MonotoneOn η (Set.Ioi 0))
    (hη_zero : Filter.Tendsto (fun h : ℝ ↦ η h / h) Filter.atTop (nhds 0)) (n : ℕ+) :
    ∀ᶠ h : ℝ in Filter.atTop,
      0 ≤ ω h / omegaEta η ω h ∧
        ω h / omegaEta η ω h ≤ ω h / ((n : ℝ) * ω (h / (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
  have hanti : AntitoneOn (fun t ↦ ω t / t) (Set.Ioi 0) :=
    concaveOn_Ici_div_antitoneOn hconc (fun t ht ↦ hω.nonneg ht)
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ),
    hη_zero (Iio_mem_nhds (one_div_pos.mpr hn_pos))] with h hh hsmall
  have hηh_pos : 0 < η h := hη h hh
  have hη_le : η h ≤ h / (n : ℝ) := by
    have h1 := (div_lt_iff₀ hh).mp hsmall
    rw [one_div_mul_eq_div] at h1
    exact h1.le
  have hdiv_pos : 0 < h / (n : ℝ) := div_pos hh hn_pos
  have h2 : (n : ℝ) * ω (h / (n : ℝ)) ≤ h * ω (η h) / η h := by
    have h1 : ω (h / (n : ℝ)) / (h / (n : ℝ)) ≤ ω (η h) / η h := hanti hηh_pos hdiv_pos hη_le
    have hmul := mul_le_mul_of_nonneg_left h1 hh.le
    have hL : h * (ω (h / (n : ℝ)) / (h / (n : ℝ))) = (n : ℝ) * ω (h / (n : ℝ)) := by
      field_simp [hh.ne', hn_pos.ne']
    have hR : h * (ω (η h) / η h) = h * ω (η h) / η h := by ring
    linarith
  have hden_pos : 0 < (n : ℝ) * ω (h / (n : ℝ)) :=
    mul_pos hn_pos (pos_of_hasConditionStar hω hconc hstar hdiv_pos)
  refine ⟨div_nonneg (hω.nonneg hh.le) (omegaEta_nonneg η hω h),
    div_le_div_of_nonneg_left (hω.nonneg hh.le) hden_pos
      (h2.trans (mul_div_le_omegaEta hη hη_mono hω hconc hh))⟩

/-- If `ω` is a concave modulus satisfying `(*)` and `η : (0, ∞) → (0, ∞)` is nondecreasing with
`η(h) / h → 0` as `h → ∞`, then `liminf_{h → ∞} ω(h) / ω_η(h) = 0` in `EReal`. -/
theorem liminf_div_omegaEta_eq_zero_of_hasConditionStar {ω η : ℝ → ℝ} (hω : IsModulus ω)
    (hconc : ConcaveOn ℝ (Set.Ici 0) ω) (hstar : HasConditionStar ω)
    (hη : ∀ t > 0, 0 < η t) (hη_mono : MonotoneOn η (Set.Ioi 0))
    (hη_zero : Filter.Tendsto (fun h : ℝ ↦ η h / h) Filter.atTop (nhds 0)) :
    Filter.liminf (fun h : ℝ ↦ ((ω h / omegaEta η ω h : ℝ) : EReal)) Filter.atTop = 0 := by
  refine le_antisymm ?_ ?_
  · rw [← hstar.2]
    refine le_iInf fun n ↦ Filter.liminf_le_liminf ?_ (by isBoundedDefault) (by isBoundedDefault)
    filter_upwards [eventually_div_omegaEta_le_ratio hω hconc hstar hη hη_mono hη_zero n]
      with h hh
    exact EReal.coe_le_coe_iff.mpr hh.2
  · refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [eventually_div_omegaEta_le_ratio hω hconc hstar hη hη_mono hη_zero 1]
      with h hh
    exact EReal.coe_nonneg.mpr hh.1

/-- Under the hypotheses of `liminf_div_omegaEta_eq_zero_of_hasConditionStar`, for every
`ε > 0` the ratio `ω(h) / ω_η(h)` is frequently less than `ε` as `h → ∞`. -/
theorem frequently_div_omegaEta_lt_of_hasConditionStar {ω η : ℝ → ℝ} (hω : IsModulus ω)
    (hconc : ConcaveOn ℝ (Set.Ici 0) ω) (hstar : HasConditionStar ω)
    (hη : ∀ t > 0, 0 < η t) (hη_mono : MonotoneOn η (Set.Ioi 0))
    (hη_zero : Filter.Tendsto (fun h : ℝ ↦ η h / h) Filter.atTop (nhds 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ h : ℝ in Filter.atTop, ω h / omegaEta η ω h < ε := by
  have hlt :
      Filter.liminf (fun h : ℝ ↦ ((ω h / omegaEta η ω h : ℝ) : EReal)) Filter.atTop <
        (ε : EReal) := by
    rw [liminf_div_omegaEta_eq_zero_of_hasConditionStar hω hconc hstar hη hη_mono hη_zero]
    exact EReal.coe_pos.mpr hε
  exact (Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hlt).mono fun _ hh ↦
    EReal.coe_lt_coe_iff.mp hh

/-- Real-valued version of `liminf_div_omegaEta_eq_zero_of_hasConditionStar`:
`liminf_{h → ∞} ω(h) / ω_η(h) = 0` in `ℝ`. -/
theorem liminf_real_div_omegaEta_eq_zero_of_hasConditionStar {ω η : ℝ → ℝ} (hω : IsModulus ω)
    (hconc : ConcaveOn ℝ (Set.Ici 0) ω) (hstar : HasConditionStar ω)
    (hη : ∀ t > 0, 0 < η t) (hη_mono : MonotoneOn η (Set.Ioi 0))
    (hη_zero : Filter.Tendsto (fun h : ℝ ↦ η h / h) Filter.atTop (nhds 0)) :
    Filter.liminf (fun h : ℝ ↦ ω h / omegaEta η ω h) Filter.atTop = 0 := by
  have hbounds : ∀ᶠ h : ℝ in Filter.atTop,
      0 ≤ ω h / omegaEta η ω h ∧ ω h / omegaEta η ω h ≤ 1 := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ),
      eventually_div_omegaEta_le_ratio hω hconc hstar hη hη_mono hη_zero 1] with h hh h1
    refine ⟨h1.1, ?_⟩
    have hωh_pos : 0 < ω h := pos_of_hasConditionStar hω hconc hstar hh
    have hrhs : ω h / ((1 : ℕ+) * ω (h / (1 : ℕ+))) = 1 := by
      simp only [PNat.val_ofNat, Nat.cast_one, one_mul, div_one]
      exact div_self hωh_pos.ne'
    exact h1.2.trans hrhs.le
  have hbdd : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (fun h : ℝ ↦ ω h / omegaEta η ω h) :=
    ⟨0, hbounds.mono fun _ h ↦ h.1⟩
  have hcobdd : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop (fun h : ℝ ↦ ω h / omegaEta η ω h) :=
    Filter.isCoboundedUnder_ge_of_eventually_le Filter.atTop (hbounds.mono fun _ h ↦ h.2)
  refine le_antisymm ?_ (Filter.le_liminf_of_le hcobdd (hbounds.mono fun _ h ↦ h.1))
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  have hfreq :=
    frequently_div_omegaEta_lt_of_hasConditionStar hω hconc hstar hη hη_mono hη_zero hε
  exact Filter.liminf_le_of_frequently_le (hfreq.mono fun _ h ↦ h.le) hbdd

end Consequences

end Papers.arxiv_2403_14901
