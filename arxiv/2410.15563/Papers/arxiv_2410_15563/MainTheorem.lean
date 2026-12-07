module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Titov, "Variants of Solovay
   reducibility", arXiv:2410.15563, https://arxiv.org/abs/2410.15563v3. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_15563.MainConstructionStep3
public import Papers.arxiv_2410_15563.Monotonization
public import Papers.arxiv_2410_15563.PiecewiseLinear
public import Papers.arxiv_2410_15563.RandomnessClosure
public import Papers.arxiv_2410_15563.RealTranslation

import PaperLib.Computability.ComputableAnalysis.CauchyReal
import Mathlib.Computability.PartrecCode
import TauCeti.Computability.SingleOracle.Primrec

/-!
# Section 3 Step 4 (`h`), Main Theorem, and Separation Results

This module formalizes Step 4 of Section 3 (`h` and Claim 4 `\label{fourth-claim}`), Theorem
`\label{main-result}`, and the concluding separation proposition and strictness results of Ivan
Titov's preprint *Variants of Solovay reducibility* (`arXiv:2410.15563v3`)
under standard Lean axioms:

- **Step 4 real function `step4H` and Claim 4**: `clampToMaxDom`, `step4DyadicApprox`, `step4H`,
  `step4H_tendsto_of_eventually_domainDb`, `step4H_clamped_effectiveApprox_converges`,
  `step4H_effectiveApprox_converges_on_Ioo`, `step4H_lipschitz`, `step4H_nonneg`, `step4H_le_alpha`,
  `step4H_apply_beta`, `step4H_tendsto_Iio`, `step4H_tendsto_Ico_maxDomThreshold`,
  `step4H_computableOn_Icc`, `step4H_computableOn_Ico`, `step4H_computableOn_Ioo`,
  `step4H_computableOn_Ico_beta`, and `step4H_isWeakRTranslationFun`.
- **Compact supremum computability and strict bound $h(x) < \alpha$**:
  `isComputableReal_sSup_Icc_of_lipschitzOnWith`, `isComputableReal_sSup_Icc`,
  `step4H_lt_alpha_of_not_isComputableReal`, and `step4H_isRTranslationFun`.
- **Main theorem**: `solovayReducible_to_computablyLipschitzOpen`,
  `totalSolovayReducible_to_computablyLipschitzLocal`, `solovayReducible_to_realSolovayReducible`,
  and `main_result`.
- **Separation, strictness, and intended-domain non-vacuity**:
  `exists_computable_solovayReducible_not_realSolovayReducible`,
  `computablyLipschitzOpen_strictly_weaker_than_solovay`,
  `computablyLipschitzLocal_strictly_weaker_than_totalSolovay`, and
  `exists_intended_witness_main_result`.

## Main declarations

- `Papers.arxiv_2410_15563.step4H`,
  `Papers.arxiv_2410_15563.step4H_lipschitz`,
  `Papers.arxiv_2410_15563.step4H_computableOn_Icc`,
  `Papers.arxiv_2410_15563.step4H_isWeakRTranslationFun`,
  `Papers.arxiv_2410_15563.step4H_isRTranslationFun`.
- `Papers.arxiv_2410_15563.isComputableReal_sSup_Icc`,
  `Papers.arxiv_2410_15563.solovayReducible_to_computablyLipschitzOpen`,
  `Papers.arxiv_2410_15563.totalSolovayReducible_to_computablyLipschitzLocal`,
  `Papers.arxiv_2410_15563.solovayReducible_to_realSolovayReducible`,
  `Papers.arxiv_2410_15563.main_result`.
- `Papers.arxiv_2410_15563.exists_computable_solovayReducible_not_realSolovayReducible`,
  `Papers.arxiv_2410_15563.computablyLipschitzOpen_strictly_weaker_than_solovay`,
  `Papers.arxiv_2410_15563.computablyLipschitzLocal_strictly_weaker_than_totalSolovay`,
  `Papers.arxiv_2410_15563.exists_intended_witness_main_result`.

## Source correspondence

- `Artikel.tex` (`arXiv:2410.15563v3`, Section 3, L574--779):
  - Theorem `\label{main-result}` (`(18)`--`(19)`, L574--583):
    `solovayReducible_to_computablyLipschitzOpen`,
    `totalSolovayReducible_to_computablyLipschitzLocal`,
    `solovayReducible_to_realSolovayReducible`, `main_result`.
  - Step-4 function $h$ (L721--724): `step4H`.
  - Claim `\label{fourth-claim}` (`(39)`--`(43)`, L726--744):
    `\eqref{eq:h-is-well-defined}` (`(39)`: `step4H_tendsto_of_eventually_domainDb`,
    `step4H_clamped_effectiveApprox_converges`, `step4H_effectiveApprox_converges_on_Ioo`),
    `\eqref{eq:h-L}` (`(40)`: `step4H_lipschitz`),
    `\eqref{eq:h-left-to-left}` (`(41)`: `step4H_le_alpha`),
    `\eqref{eq:h-cofinal}` (`(42)`: `step4H_tendsto_Ico_maxDomThreshold`), and
    `\eqref{eq:Type-2-computablility}` (`(43)`: `step4H_computableOn_Ioo`).
  - Compact supremum computability and $h < \alpha$ on $[0, \beta)$ (L753--762):
    `isComputableReal_sSup_Icc`, `step4H_lt_alpha_of_not_isComputableReal`,
    `step4H_isRTranslationFun`.
  - Separation proposition and strictness remarks (L766--779):
    `exists_computable_solovayReducible_not_realSolovayReducible`,
    `computablyLipschitzOpen_strictly_weaker_than_solovay`,
    `computablyLipschitzLocal_strictly_weaker_than_totalSolovay`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Topology

namespace Papers.arxiv_2410_15563

open TauCeti.Oracle.Single Computability

section Step4PrivateHelpers
private lemma tendsto_two_zpow_neg_shift (s : ℤ) :
    Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (-((n : ℤ) - s))) Filter.atTop (𝓝 0) := by
  have h : (fun n : ℕ ↦ (2 : ℝ) ^ (-((n : ℤ) - s))) =
      fun n : ℕ ↦ (2 : ℝ) ^ s * (2 : ℝ) ^ (-(n : ℤ)) := funext fun n ↦ by
    rw [← zpow_add₀ (by norm_num)]; congr 1; omega
  rw [h, ← mul_zero ((2 : ℝ) ^ s)]; exact tendsto_two_zpow_neg.const_mul ((2 : ℝ) ^ s)

private lemma computable_ratMax_main : Computable₂ (Max.max : ℚ → ℚ → ℚ) :=
  Computable₂.mk <| (Computable.cond
    (computable_ratLe_bool.comp Computable.fst Computable.snd)
    Computable.snd Computable.fst).of_eq fun p ↦ by
      by_cases h : p.1 ≤ p.2 <;> simp [h, le_of_not_ge]

private lemma computable_ratMin_main : Computable₂ (Min.min : ℚ → ℚ → ℚ) :=
  Computable₂.mk <| (Computable.cond
    (computable_ratLe_bool.comp Computable.fst Computable.snd)
    Computable.fst Computable.snd).of_eq fun p ↦ by
      by_cases h : p.1 ≤ p.2 <;> simp [min_def, h]

private lemma eval_comp_eq_some_main {O : ℕ →. ℕ} {cf cg : Code} {x y z : ℕ}
    (hg : Code.eval O cg x = Part.some y) (hf : Code.eval O cf y = Part.some z) :
    Code.eval O (Code.comp cf cg) x = Part.some z := by
  rw [Code.eval_comp]; exact Part.bind_eq_some_iff.mpr ⟨y, hg, hf⟩

private lemma eval_pair_eq_some_main {O : ℕ →. ℕ} {cf cg : Code} {x y z : ℕ}
    (hf : Code.eval O cf x = Part.some y) (hg : Code.eval O cg x = Part.some z) :
    Code.eval O (Code.pair cf cg) x = Part.some (Nat.pair y z) :=
  Part.eq_some_iff.mpr (Code.mem_eval_pair.mpr ⟨y, Part.eq_some_iff.mp hf, z,
    Part.eq_some_iff.mp hg, rfl⟩)

private lemma effectiveApprox_and_tendsto_of_dist_lt {y : ℝ} {r : ℕ → ℚ}
    (hdist : ∀ k : ℕ, |y - (r k : ℝ)| < (2 : ℝ) ^ (-((k : ℤ) + 1))) :
    IsEffectiveApprox r ∧ Filter.Tendsto (fun k ↦ (r k : ℝ)) Filter.atTop (𝓝 y) := by
  refine ⟨isEffectiveApprox_iff.mpr fun k ↦ ?_, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  · have h1 := hdist k
    have h2 : |y - (r (k + 1) : ℝ)| < (2 : ℝ) ^ (-((k : ℤ) + 2)) := by
      have h := hdist (k + 1)
      rwa [show -(((k + 1 : ℕ) : ℤ) + 1) = -((k : ℤ) + 2) by omega] at h
    have htri := abs_sub_le (r k : ℝ) y (r (k + 1) : ℝ)
    rw [abs_sub_comm (r k : ℝ) y] at htri
    have hp2 : (2 : ℝ) ^ (-((k : ℤ) + 2)) < (2 : ℝ) ^ (-((k : ℤ) + 1)) :=
      zpow_lt_zpow_right₀ (by norm_num) (by omega)
    have hpow : (2 : ℝ) ^ (-(k : ℤ)) =
        (2 : ℝ) ^ (-((k : ℤ) + 1)) + (2 : ℝ) ^ (-((k : ℤ) + 1)) := by
      rw [show -(k : ℤ) = -((k : ℤ) + 1) + 1 by omega, zpow_add₀ (by norm_num), zpow_one]; ring
    linarith
  · obtain ⟨N, hN⟩ := (tendsto_two_zpow_neg.eventually (gt_mem_nhds hε)).exists
    refine ⟨N, fun k hk ↦ ?_⟩; rw [Real.dist_eq, abs_sub_comm]
    exact (hdist k).trans ((zpow_le_zpow_right₀ (by norm_num) (by omega)).trans_lt hN)

private lemma isComputableReal_of_dist_lt_main {α : ℝ} {r : ℕ → ℚ} (hr : Computable r)
    (hdist : ∀ k : ℕ, |α - (r k : ℝ)| < (2 : ℝ) ^ (-((k : ℤ) + 1))) : IsComputableReal α :=
  let ⟨heff, htend⟩ := effectiveApprox_and_tendsto_of_dist_lt hdist
  isComputableReal_iff.mpr ⟨r, hr, heff, htend⟩
end Step4PrivateHelpers

section Step4Definition
/-- Clamps a real argument `x` to `[0, maxDomThreshold g]`. -/
noncomputable def clampToMaxDom (g : ℚ →. ℚ) (x : ℝ) : ℝ :=
  Max.max 0 (Min.min x (maxDomThreshold g))

/-- Definitional equality for `clampToMaxDom`. -/
theorem clampToMaxDom_def (g : ℚ →. ℚ) (x : ℝ) :
    clampToMaxDom g x = Max.max 0 (Min.min x (maxDomThreshold g)) := rfl

/-- When `0 ≤ maxDomThreshold g`, `clampToMaxDom g x` lies in `[0, maxDomThreshold g]`. -/
theorem clampToMaxDom_mem_Icc {g : ℚ →. ℚ} (hb : 0 ≤ maxDomThreshold g) (x : ℝ) :
    clampToMaxDom g x ∈ Set.Icc 0 (maxDomThreshold g) :=
  ⟨le_max_left _ _, max_le hb (min_le_right _ _)⟩

/-- `clampToMaxDom g` acts as the identity on `[0, maxDomThreshold g]`. -/
theorem clampToMaxDom_eq_of_mem_Icc {g : ℚ →. ℚ} {x : ℝ}
    (hx : x ∈ Set.Icc 0 (maxDomThreshold g)) : clampToMaxDom g x = x := by
  simp only [clampToMaxDom, min_eq_left hx.2, max_eq_right hx.1]

/-- `clampToMaxDom g` is 1-Lipschitz on `ℝ`. -/
theorem abs_clampToMaxDom_sub_le (g : ℚ →. ℚ) (x y : ℝ) :
    |clampToMaxDom g x - clampToMaxDom g y| ≤ |x - y| := by
  dsimp only [clampToMaxDom]
  rw [max_comm 0 (Min.min x (maxDomThreshold g)), max_comm 0 (Min.min y (maxDomThreshold g))]
  refine (abs_max_sub_max_le_abs _ _ 0).trans ?_
  rcases le_total x (maxDomThreshold g) with hx | hx <;>
    rcases le_total y (maxDomThreshold g) with hy | hy
  · simp [min_eq_left hx, min_eq_left hy]
  · rw [min_eq_left hx, min_eq_right hy, abs_le]
    exact ⟨by linarith [neg_abs_le (x - y), abs_nonneg (x - y)],
      by linarith [le_abs_self (x - y), abs_nonneg (x - y)]⟩
  · rw [min_eq_right hx, min_eq_left hy, abs_le]
    exact ⟨by linarith [neg_abs_le (x - y), abs_nonneg (x - y)],
      by linarith [le_abs_self (x - y), abs_nonneg (x - y)]⟩
  · simp [min_eq_right hx, min_eq_right hy]

/-- Dyadic lower rational approximation $\max(0, \lfloor y \cdot 2^{n+1}\rfloor \cdot 2^{-(n+1)})$
to a real $y$. -/
noncomputable def step4DyadicApprox (y : ℝ) (n : ℕ) : ℚ :=
  Max.max 0 ((⌊y * (2 : ℝ) ^ (n + 1)⌋ : ℚ) * (2 : ℚ) ^ (-((n + 1 : ℕ) : ℤ)))

/-- Definitional equality for `step4DyadicApprox`. -/
theorem step4DyadicApprox_def (y : ℝ) (n : ℕ) :
    step4DyadicApprox y n =
      Max.max 0 ((⌊y * (2 : ℝ) ^ (n + 1)⌋ : ℚ) * (2 : ℚ) ^ (-((n + 1 : ℕ) : ℤ))) := rfl

/-- `step4DyadicApprox y n` is always nonnegative. -/
theorem step4DyadicApprox_nonneg (y : ℝ) (n : ℕ) : 0 ≤ step4DyadicApprox y n := le_max_left _ _

/-- For `0 ≤ y`, `step4DyadicApprox y n` lies in `[0, y]` within `2^{-(n+1)}` of `y`. -/
theorem step4DyadicApprox_bounds {y : ℝ} (hy : 0 ≤ y) (n : ℕ) :
    (step4DyadicApprox y n : ℝ) ≤ y ∧
      |y - (step4DyadicApprox y n : ℝ)| < (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) := by
  have hfl_nn : (0 : ℚ) ≤ (⌊y * (2 : ℝ) ^ (n + 1)⌋ : ℚ) :=
    by exact_mod_cast Int.floor_nonneg.mpr (by positivity)
  have hcast : (step4DyadicApprox y n : ℝ) =
      (⌊y * (2 : ℝ) ^ (n + 1)⌋ : ℝ) * (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) := by
    rw [step4DyadicApprox, max_eq_right (mul_nonneg hfl_nn (by positivity))]; push_cast; rfl
  have hpow_inv : ((2 : ℝ) ^ (n + 1)) * (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) = 1 := by
    rw [← zpow_natCast (2 : ℝ) (n + 1), ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero]
  have hz_pos : (0 : ℝ) < (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) := by positivity
  have hprod : (y * (2 : ℝ) ^ (n + 1)) * (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) = y := by
    rw [mul_assoc, hpow_inv, mul_one]
  have hle : (step4DyadicApprox y n : ℝ) ≤ y := by
    rw [hcast]
    exact (mul_le_mul_of_nonneg_right (Int.floor_le (y * (2 : ℝ) ^ (n + 1))) hz_pos.le).trans_eq
      hprod
  have hgt : y - (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) < (step4DyadicApprox y n : ℝ) := by
    rw [hcast]
    linarith [mul_lt_mul_of_pos_right (Int.lt_floor_add_one (y * (2 : ℝ) ^ (n + 1))) hz_pos]
  exact ⟨hle, by rw [abs_of_nonneg (sub_nonneg.mpr hle)]; linarith⟩

/-- For `0 ≤ y`, `step4DyadicApprox y n` converges to `y` as `n → ∞`. -/
theorem step4DyadicApprox_tendsto {y : ℝ} (hy : 0 ≤ y) :
    Filter.Tendsto (fun n : ℕ ↦ (step4DyadicApprox y n : ℝ)) Filter.atTop (𝓝 y) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := (tendsto_two_zpow_neg.eventually (gt_mem_nhds hε)).exists
  refine ⟨N, fun n hn ↦ ?_⟩; rw [Real.dist_eq, abs_sub_comm]
  exact ((step4DyadicApprox_bounds hy n).2).trans
    ((zpow_le_zpow_right₀ (by norm_num) (by omega)).trans_lt hN)

/-- Step-4 real function $h : \mathbb{R} \to \mathbb{R}$, defined as
$\lim_{n \to \infty} \tilde{f}(r_n, n)$ along canonical dyadic approximations to the clamped point
$\max(0, \min(x, b)) \in [0, b]$. -/
noncomputable def step4H (g : ℚ →. ℚ) (q : ℕ → ℚ) (K : ℕ) (x : ℝ) : ℝ :=
  Filter.limUnder Filter.atTop fun n : ℕ ↦
    (evalOrZero (step3FTilde g q K (step4DyadicApprox (clampToMaxDom g x) n) n) : ℝ)

/-- Definitional equality for `step4H`. -/
theorem step4H_def (g : ℚ →. ℚ) (q : ℕ → ℚ) (K : ℕ) (x : ℝ) :
    step4H g q K x = Filter.limUnder Filter.atTop fun n : ℕ ↦
      (evalOrZero (step3FTilde g q K (step4DyadicApprox (clampToMaxDom g x) n) n) : ℝ) := rfl

/-- When `0 ≤ maxDomThreshold g`, `step4H g q K` factors through `clampToMaxDom g`. -/
theorem step4H_clampToMaxDom {g : ℚ →. ℚ} (hb : 0 ≤ maxDomThreshold g)
    (q : ℕ → ℚ) (K : ℕ) (x : ℝ) :
    step4H g q K (clampToMaxDom g x) = step4H g q K x := by
  rw [step4H_def, step4H_def, clampToMaxDom_eq_of_mem_Icc (clampToMaxDom_mem_Icc hb x)]
end Step4Definition

section Claim4
private lemma nonneg_maxDomThreshold {g : ℚ →. ℚ} {α β : ℝ}
    (hβ : 0 < β) (hg : IsQTranslationFun g β α) : 0 ≤ maxDomThreshold g :=
  (hβ.trans_le (le_maxDomThreshold_of_isQTranslationFun hg)).le

private lemma step4DyadicApprox_mem_domainDb {g : ℚ →. ℚ} {α β : ℝ}
    (hβ : 0 < β) (hg : IsQTranslationFun g β α) (x : ℝ) (n : ℕ) :
    (step4DyadicApprox (clampToMaxDom g x) n, n) ∈ domainDb g := by
  have hmem := clampToMaxDom_mem_Icc (nonneg_maxDomThreshold hβ hg) x
  exact ⟨step4DyadicApprox_nonneg _ n,
    ((step4DyadicApprox_bounds hmem.1 n).1.trans hmem.2).trans_lt
      (lt_add_of_pos_right _ (by positivity))⟩

private lemma step4DyadicApprox_eval_mem {g : ℚ →. ℚ} {α β : ℝ}
    (hβ : 0 < β) (hg : IsQTranslationFun g β α) {q : ℕ → ℚ} (hq : IsSolovayDomEnum g q)
    (K : ℕ) (x : ℝ) (n : ℕ) :
    evalOrZero (step3FTilde g q K (step4DyadicApprox (clampToMaxDom g x) n) n) ∈
      step3FTilde g q K (step4DyadicApprox (clampToMaxDom g x) n) n := by
  have hdom := step3FTilde_dom_of_mem_domainDb hβ hg hq K
    (step4DyadicApprox_mem_domainDb hβ hg x n)
  rw [evalOrZero_of_mem (Part.get_mem hdom)]; exact Part.get_mem hdom

/-- Canonical dyadic evaluations $\tilde{f}(r_n, n)$ converge to `step4H g q K x` for all `x`. -/
theorem step4H_tendsto_dyadic {g : ℚ →. ℚ} {α β : ℝ}
    (hβ : 0 < β) (hg : IsQTranslationFun g β α) {q : ℕ → ℚ} (hq : IsSolovayDomEnum g q)
    (K : ℕ) (x : ℝ) :
    Filter.Tendsto
      (fun n : ℕ ↦
        (evalOrZero (step3FTilde g q K (step4DyadicApprox (clampToMaxDom g x) n) n) : ℝ))
      Filter.atTop (𝓝 (step4H g q K x)) := by
  let y := clampToMaxDom g x
  have hy0 : 0 ≤ y := (clampToMaxDom_mem_Icc (nonneg_maxDomThreshold hβ hg) x).1
  let u : ℕ → ℝ := fun n ↦ (evalOrZero (step3FTilde g q K (step4DyadicApprox y n) n) : ℝ)
  have hbound : ∀ {m n : ℕ}, m ≤ n →
      |u n - u m| < (2 : ℝ) ^ (-((m : ℤ) - (K : ℤ) - 2)) := fun {m n} hmn ↦ by
    have hstep := step3FTilde_abs_sub_lt hq hmn
      (step4DyadicApprox_eval_mem hβ hg hq K x m) (step4DyadicApprox_eval_mem hβ hg hq K x n)
    have hr_diff : |(step4DyadicApprox y n : ℝ) - (step4DyadicApprox y m : ℝ)| <
        (2 : ℝ) ^ (-(m : ℤ)) := by
      have hm_bd := (step4DyadicApprox_bounds hy0 m).2
      have hn_bd := (step4DyadicApprox_bounds hy0 n).2
      have htri := abs_sub_le (step4DyadicApprox y n : ℝ) y (step4DyadicApprox y m : ℝ)
      rw [abs_sub_comm (step4DyadicApprox y n : ℝ) y] at htri
      have hle_n : (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) ≤ (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      have hpow : (2 : ℝ) ^ (-(m : ℤ)) =
          (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) + (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) := by
        rw [show -(m : ℤ) = -((m + 1 : ℕ) : ℤ) + 1 by omega, zpow_add₀ (by norm_num), zpow_one]
        ring
      linarith
    have hmul : (2 : ℝ) ^ K * |(step4DyadicApprox y n : ℝ) - (step4DyadicApprox y m : ℝ)| <
        (2 : ℝ) ^ (-((m : ℤ) - (K : ℤ) - 1)) := by
      calc (2 : ℝ) ^ K * |(step4DyadicApprox y n : ℝ) - (step4DyadicApprox y m : ℝ)|
          < (2 : ℝ) ^ K * (2 : ℝ) ^ (-(m : ℤ)) := mul_lt_mul_of_pos_left hr_diff (by positivity)
        _ = (2 : ℝ) ^ (-((m : ℤ) - (K : ℤ))) := by
          rw [← zpow_natCast (2 : ℝ) K, ← zpow_add₀ (by norm_num)]; congr 1; omega
        _ < (2 : ℝ) ^ (-((m : ℤ) - (K : ℤ) - 1)) := zpow_lt_zpow_right₀ (by norm_num) (by omega)
    have hpow2 : (2 : ℝ) ^ (-((m : ℤ) - (K : ℤ) - 1)) + (2 : ℝ) ^ (-((m : ℤ) - (K : ℤ) - 1)) =
        (2 : ℝ) ^ (-((m : ℤ) - (K : ℤ) - 2)) := by
      rw [show -((m : ℤ) - (K : ℤ) - 2) = -((m : ℤ) - (K : ℤ) - 1) + 1 by omega,
        zpow_add₀ (by norm_num), zpow_one]; ring
    linarith
  have hcau : CauchySeq u := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      ((tendsto_two_zpow_neg_shift ((K : ℤ) + 2)).eventually (gt_mem_nhds hε))
    refine ⟨N, fun m hm n hn ↦ ?_⟩; rw [Real.dist_eq]
    rcases le_total m n with hmn | hnm
    · rw [abs_sub_comm]; exact (hbound hmn).trans (by simpa [sub_sub] using hN m hm)
    · exact (hbound hnm).trans (by simpa [sub_sub] using hN n hn)
  rw [step4H_def]; exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hcau)

/-- General $D_b$ convergence: for any $x \in [0, b]$ and any rational sequence $r_n \to x$ with
$(r_n, n) \in D_b$ eventually, $\tilde{f}(r_n, n)$ halts eventually and converges to
`step4H g q K x`. -/
theorem step4H_tendsto_of_eventually_domainDb {g : ℚ →. ℚ} {α β : ℝ}
    (hβ : 0 < β) (hg : IsQTranslationFun g β α) {q : ℕ → ℚ} (hq : IsSolovayDomEnum g q)
    (K : ℕ) {x : ℝ} (hx : x ∈ Set.Icc 0 (maxDomThreshold g)) {r : ℕ → ℚ}
    (hr_db : ∀ᶠ n in Filter.atTop, (r n, n) ∈ domainDb g)
    (hr_tend : Filter.Tendsto (fun n ↦ (r n : ℝ)) Filter.atTop (𝓝 x)) :
    (∀ᶠ n in Filter.atTop, (step3FTilde g q K (r n) n).Dom) ∧
      Filter.Tendsto (fun n ↦ (evalOrZero (step3FTilde g q K (r n) n) : ℝ))
        Filter.atTop (𝓝 (step4H g q K x)) := by
  have hdom_ev : ∀ᶠ n in Filter.atTop, (step3FTilde g q K (r n) n).Dom :=
    hr_db.mono fun n hn ↦ step3FTilde_dom_of_mem_domainDb hβ hg hq K hn
  refine ⟨hdom_ev, ?_⟩
  have hclamp : clampToMaxDom g x = x := clampToMaxDom_eq_of_mem_Icc hx
  have hv_tend := step4H_tendsto_dyadic hβ hg hq K x
  rw [hclamp] at hv_tend
  let u : ℕ → ℝ := fun n ↦ (evalOrZero (step3FTilde g q K (r n) n) : ℝ)
  let v : ℕ → ℝ := fun n ↦ (evalOrZero (step3FTilde g q K (step4DyadicApprox x n) n) : ℝ)
  have herr_tend : Filter.Tendsto
      (fun n : ℕ ↦ (2 : ℝ) ^ (-((n : ℤ) - (K : ℤ))) +
        (2 : ℝ) ^ K * |(r n : ℝ) - (step4DyadicApprox x n : ℝ)|) Filter.atTop (𝓝 0) := by
    have hdiff : Filter.Tendsto (fun n ↦ |(r n : ℝ) - (step4DyadicApprox x n : ℝ)|)
        Filter.atTop (𝓝 0) := by
      simpa using (hr_tend.sub (step4DyadicApprox_tendsto hx.1)).abs
    simpa using (tendsto_two_zpow_neg_shift (K : ℤ)).add (hdiff.const_mul ((2 : ℝ) ^ K))
  have hnorm_zero : Filter.Tendsto (fun n : ℕ ↦ ‖u n - v n‖) Filter.atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds herr_tend
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (hdom_ev.mono fun n hdom_rn ↦ by
        have hmem_rn : evalOrZero (step3FTilde g q K (r n) n) ∈ step3FTilde g q K (r n) n := by
          rw [evalOrZero_of_mem (Part.get_mem hdom_rn)]; exact Part.get_mem hdom_rn
        have hmem_yn := step4DyadicApprox_eval_mem hβ hg hq K x n
        rw [hclamp] at hmem_yn
        simpa only [Real.norm_eq_abs] using step3FTilde_first_arg_abs_sub_le hq hmem_yn hmem_rn)
  have hsum := (tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_zero).add hv_tend
  rw [zero_add] at hsum
  exact hsum.congr fun n ↦ sub_add_cancel (u n) (v n)

/-- Clamped effective approximations on $[0, b]$: for every $x \in [0, b]$ and effective
approximation $p \to x$, setting $q_n = \max(0, p_{n+2})$ yields $(q_n, n) \in D_b$, halting of
$\tilde{f}(q_n, n)$, quantitative rate $|h(x) - \tilde{f}(q_n, n)| < 2^{-(n - K - 2)}$, and
convergence $\tilde{f}(q_n, n) \to h(x)$. -/
theorem step4H_clamped_effectiveApprox_converges {g : ℚ →. ℚ} {α β : ℝ}
    (hβ : 0 < β) (hg : IsQTranslationFun g β α) {q : ℕ → ℚ} (hq : IsSolovayDomEnum g q)
    (K : ℕ) {x : ℝ} (hx : x ∈ Set.Icc 0 (maxDomThreshold g)) {p : ℕ → ℚ}
    (hp_eff : IsEffectiveApprox p)
    (hp_tend : Filter.Tendsto (fun n ↦ (p n : ℝ)) Filter.atTop (𝓝 x)) :
    (∀ n : ℕ, (Max.max 0 (p (n + 2)), n) ∈ domainDb g) ∧
      (∀ n : ℕ, (step3FTilde g q K (Max.max 0 (p (n + 2))) n).Dom) ∧
      (∀ n : ℕ, |step4H g q K x -
          (evalOrZero (step3FTilde g q K (Max.max 0 (p (n + 2))) n) : ℝ)| <
        (2 : ℝ) ^ (-((n : ℤ) - (K : ℤ) - 2))) ∧
      Filter.Tendsto
        (fun n ↦ (evalOrZero (step3FTilde g q K (Max.max 0 (p (n + 2))) n) : ℝ))
        Filter.atTop (𝓝 (step4H g q K x)) := by
  let r : ℕ → ℚ := fun n ↦ Max.max 0 (p (n + 2))
  have hr_dist : ∀ n : ℕ, |x - (r n : ℝ)| < (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) := fun n ↦ by
    have hcast : (r n : ℝ) = Max.max 0 (p (n + 2) : ℝ) := by dsimp only [r]; push_cast; rfl
    rw [hcast, ← max_eq_right hx.1, max_comm 0 x, max_comm 0 (p (n + 2) : ℝ)]
    exact (abs_max_sub_max_le_abs x (p (n + 2) : ℝ) 0).trans_lt
      (hp_eff.abs_sub_succ_lt hp_tend (n + 1))
  have hr_db : ∀ n : ℕ, (r n, n) ∈ domainDb g := fun n ↦ ⟨le_max_left 0 (p (n + 2)),
    by linarith [(abs_lt.mp (hr_dist n)).1, hx.2,
      show (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) < (2 : ℝ) ^ (-(n : ℤ)) from
        zpow_lt_zpow_right₀ (by norm_num) (by omega)]⟩
  have hr_dom : ∀ n : ℕ, (step3FTilde g q K (r n) n).Dom :=
    fun n ↦ step3FTilde_dom_of_mem_domainDb hβ hg hq K (hr_db n)
  have hr_tend : Filter.Tendsto (fun n ↦ (r n : ℝ)) Filter.atTop (𝓝 x) :=
    (effectiveApprox_and_tendsto_of_dist_lt fun n ↦ by
      simpa only [Nat.cast_add, Nat.cast_one] using hr_dist n).2
  have hquant : ∀ n : ℕ,
      |step4H g q K x - (evalOrZero (step3FTilde g q K (r n) n) : ℝ)| <
        (2 : ℝ) ^ (-((n : ℤ) - (K : ℤ) - 2)) := fun n ↦ by
    have hclamp : clampToMaxDom g x = x := clampToMaxDom_eq_of_mem_Icc hx
    have hv_tend := step4H_tendsto_dyadic hβ hg hq K x
    rw [hclamp] at hv_tend
    have hmem_rn : evalOrZero (step3FTilde g q K (r n) n) ∈ step3FTilde g q K (r n) n := by
      rw [evalOrZero_of_mem (Part.get_mem (hr_dom n))]; exact Part.get_mem (hr_dom n)
    have hle := le_of_tendsto_of_tendsto ((hv_tend.sub tendsto_const_nhds).abs)
      (tendsto_const_nhds.add
        ((((step4DyadicApprox_tendsto hx.1).sub tendsto_const_nhds).abs).const_mul ((2 : ℝ) ^ K)))
      ((Filter.eventually_ge_atTop n).mono fun m hnm ↦ by
        have hmem_ym := step4DyadicApprox_eval_mem hβ hg hq K x m
        rw [hclamp] at hmem_ym
        exact (step3FTilde_abs_sub_lt hq hnm hmem_rn hmem_ym).le)
    have hmul : (2 : ℝ) ^ K * |x - (r n : ℝ)| < (2 : ℝ) ^ (-((n : ℤ) - (K : ℤ) - 1)) := by
      calc (2 : ℝ) ^ K * |x - (r n : ℝ)|
          < (2 : ℝ) ^ K * (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) :=
            mul_lt_mul_of_pos_left (hr_dist n) (by positivity)
        _ = (2 : ℝ) ^ (-((n : ℤ) - (K : ℤ) + 1)) := by
          rw [← zpow_natCast (2 : ℝ) K, ← zpow_add₀ (by norm_num)]; congr 1; omega
        _ < (2 : ℝ) ^ (-((n : ℤ) - (K : ℤ) - 1)) := zpow_lt_zpow_right₀ (by norm_num) (by omega)
    have hpow2 : (2 : ℝ) ^ (-((n : ℤ) - (K : ℤ) - 1)) + (2 : ℝ) ^ (-((n : ℤ) - (K : ℤ) - 1)) =
        (2 : ℝ) ^ (-((n : ℤ) - (K : ℤ) - 2)) := by
      rw [show -((n : ℤ) - (K : ℤ) - 2) = -((n : ℤ) - (K : ℤ) - 1) + 1 by omega,
        zpow_add₀ (by norm_num), zpow_one]; ring
    linarith
  exact ⟨hr_db, hr_dom, hquant,
    (step4H_tendsto_of_eventually_domainDb hβ hg hq K hx (Filter.Eventually.of_forall hr_db)
      hr_tend).2⟩

/-- Unclamped rational approximations on $(0, b)$: for every $x \in (0, b)$ and rational sequence
$p \to x$, $\tilde{f}(p_n, n)$ halts eventually and converges to `step4H g q K x`. -/
theorem step4H_effectiveApprox_converges_on_Ioo {g : ℚ →. ℚ} {α β : ℝ}
    (hβ : 0 < β) (hg : IsQTranslationFun g β α) {q : ℕ → ℚ} (hq : IsSolovayDomEnum g q)
    (K : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo 0 (maxDomThreshold g)) {p : ℕ → ℚ}
    (hp_tend : Filter.Tendsto (fun n ↦ (p n : ℝ)) Filter.atTop (𝓝 x)) :
    (∀ᶠ n in Filter.atTop, (step3FTilde g q K (p n) n).Dom) ∧
      Filter.Tendsto (fun n ↦ (evalOrZero (step3FTilde g q K (p n) n) : ℝ))
        Filter.atTop (𝓝 (step4H g q K x)) := by
  have hp_db : ∀ᶠ n in Filter.atTop, (p n, n) ∈ domainDb g := by
    filter_upwards [hp_tend.eventually (lt_mem_nhds hx.1),
      hp_tend.eventually (gt_mem_nhds hx.2)] with n hpos hlt
    exact ⟨Rat.cast_nonneg.mp hpos.le, hlt.trans (lt_add_of_pos_right _ (by positivity))⟩
  exact step4H_tendsto_of_eventually_domainDb hβ hg hq K ⟨hx.1.le, hx.2.le⟩ hp_db hp_tend

/-- Global $2^K$-Lipschitz continuity of `step4H g q K` on $\mathbb{R}$. -/
theorem step4H_lipschitz {g : ℚ →. ℚ} {α β : ℝ}
    (hβ : 0 < β) (hg : IsQTranslationFun g β α) {q : ℕ → ℚ} (hq : IsSolovayDomEnum g q)
    (K : ℕ) : LipschitzWith ((2 : NNReal) ^ K) (step4H g q K) := by
  have hb0 := nonneg_maxDomThreshold hβ hg
  rw [lipschitzWith_iff_dist_le_mul]; intro x₁ x₂; rw [Real.dist_eq, Real.dist_eq]
  have hy₁ : 0 ≤ clampToMaxDom g x₁ := (clampToMaxDom_mem_Icc hb0 x₁).1
  have hy₂ : 0 ≤ clampToMaxDom g x₂ := (clampToMaxDom_mem_Icc hb0 x₂).1
  have hle := le_of_tendsto_of_tendsto
    (((step4H_tendsto_dyadic hβ hg hq K x₁).sub (step4H_tendsto_dyadic hβ hg hq K x₂)).abs)
    ((tendsto_two_zpow_neg_shift (K : ℤ)).add
      ((((step4DyadicApprox_tendsto hy₁).sub (step4DyadicApprox_tendsto hy₂)).abs).const_mul
        ((2 : ℝ) ^ K)))
    (Filter.Eventually.of_forall fun n ↦ step3FTilde_first_arg_abs_sub_le hq
      (step4DyadicApprox_eval_mem hβ hg hq K x₂ n) (step4DyadicApprox_eval_mem hβ hg hq K x₁ n))
  rw [zero_add] at hle; push_cast
  exact hle.trans (mul_le_mul_of_nonneg_left (abs_clampToMaxDom_sub_le g x₁ x₂) (by positivity))

/-- Nonnegativity of `step4H`: $0 \le h(x)$ for every $x \in \mathbb{R}$. -/
theorem step4H_nonneg {g : ℚ →. ℚ} {α β : ℝ}
    (hβ : 0 < β) (hg : IsQTranslationFun g β α) {q : ℕ → ℚ} (hq : IsSolovayDomEnum g q)
    (K : ℕ) (x : ℝ) : 0 ≤ step4H g q K x :=
  ge_of_tendsto (step4H_tendsto_dyadic hβ hg hq K x) (Filter.Eventually.of_forall fun n ↦
    Rat.cast_nonneg.mpr (step3FTilde_nonneg hg hq _ (step4DyadicApprox_eval_mem hβ hg hq K x n)))

/-- Upper bound $h(x) \le \alpha$ for all $x \le \beta$. -/
theorem step4H_le_alpha_of_le {g : ℚ →. ℚ} {α β : ℝ}
    (hβ : 0 < β) (hg : IsQTranslationFun g β α) {q : ℕ → ℚ} (hq : IsSolovayDomEnum g q)
    (K : ℕ) {x : ℝ} (hx : x ≤ β) : step4H g q K x ≤ α := by
  have hy_le : clampToMaxDom g x ≤ β :=
    max_le hβ.le ((min_le_left x (maxDomThreshold g)).trans hx)
  have hy0 : 0 ≤ clampToMaxDom g x := (clampToMaxDom_mem_Icc (nonneg_maxDomThreshold hβ hg) x).1
  have hr_tend : Filter.Tendsto
      (fun n : ℕ ↦ α + (2 : ℝ) ^ (-((n : ℤ) - (K : ℤ) - 1))) Filter.atTop (𝓝 α) := by
    simpa [sub_sub] using tendsto_const_nhds.add (tendsto_two_zpow_neg_shift ((K : ℤ) + 1))
  refine le_of_tendsto_of_tendsto (step4H_tendsto_dyadic hβ hg hq K x) hr_tend
    (Filter.Eventually.of_forall fun n ↦ ?_)
  have hdb : (step4DyadicApprox (clampToMaxDom g x) n, n) ∈ domainDBeta β :=
    ⟨step4DyadicApprox_nonneg _ n,
      ((step4DyadicApprox_bounds hy0 n).1.trans hy_le).trans_lt
        (lt_add_of_pos_right _ (by positivity))⟩
  exact ((step3FTilde_lt_alpha_add_of_mem_domainDBeta hβ hg hq K hdb).2 _
    (step4DyadicApprox_eval_mem hβ hg hq K x n)).le

/-- Strict-cut upper bound $h(x) \le \alpha$ for every $x < \beta$. -/
theorem step4H_le_alpha {g : ℚ →. ℚ} {α β : ℝ}
    (hβ : 0 < β) (hg : IsQTranslationFun g β α) {q : ℕ → ℚ} (hq : IsSolovayDomEnum g q)
    (K : ℕ) {x : ℝ} (hx : x < β) : step4H g q K x ≤ α :=
  step4H_le_alpha_of_le hβ hg hq K hx.le

/-- Rational Solovay lower bound on `leftCut β`: $\alpha - c(\beta - r) \le h(r)$. -/
theorem step4H_solovay_rat_bound {g : ℚ →. ℚ} {α β c : ℝ}
    (hg : IsQTranslationFun g β α)
    (hc : ∀ p ∈ leftCut β, ∀ s ∈ g p, α - (s : ℝ) < c * (β - (p : ℝ)))
    {q : ℕ → ℚ} (hq : IsSolovayDomEnum g q) {K : ℕ} (hd : c < (2 : ℝ) ^ K)
    {r : ℚ} (hr : r ∈ leftCut β) : α - c * (β - (r : ℝ)) ≤ step4H g q K (r : ℝ) := by
  have hβ : 0 < β := (Rat.cast_nonneg.mpr hr.1).trans_lt hr.2
  have hr_icc : (r : ℝ) ∈ Set.Icc 0 (maxDomThreshold g) :=
    ⟨Rat.cast_nonneg.mpr hr.1, hr.2.le.trans (le_maxDomThreshold_of_isQTranslationFun hg)⟩
  have htend := (step4H_tendsto_of_eventually_domainDb hβ hg hq K hr_icc
    (Filter.Eventually.of_forall fun n ↦
      ⟨hr.1, hr_icc.2.trans_lt (lt_add_of_pos_right _ (by positivity))⟩) tendsto_const_nhds).2
  refine ge_of_tendsto htend (Filter.Eventually.of_forall fun n ↦ ?_)
  obtain ⟨hdom, hsol⟩ := step3FTilde_solovay_bound hg hc hq hd hr n
  have hmem : evalOrZero (step3FTilde g q K r n) ∈ step3FTilde g q K r n := by
    rw [evalOrZero_of_mem (Part.get_mem hdom)]; exact Part.get_mem hdom
  linarith [hsol _ hmem]

/-- Exact evaluation $h(\beta) = \alpha$ at $\beta$. -/
theorem step4H_apply_beta {g : ℚ →. ℚ} {α β c : ℝ}
    (hβ : 0 < β) (hg : IsQTranslationFun g β α)
    (hc : ∀ p ∈ leftCut β, ∀ s ∈ g p, α - (s : ℝ) < c * (β - (p : ℝ)))
    {q : ℕ → ℚ} (hq : IsSolovayDomEnum g q) {K : ℕ} (hd : c < (2 : ℝ) ^ K) :
    step4H g q K β = α := by
  have hle : step4H g q K β ≤ α := step4H_le_alpha_of_le hβ hg hq K le_rfl
  by_contra hne
  let ε : ℝ := α - step4H g q K β
  have hε : 0 < ε := sub_pos.mpr (lt_of_le_of_ne hle hne)
  let M : ℝ := Max.max (|c| + 1) ((2 : ℝ) ^ K)
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity : 0 < |c| + 1) (le_max_left _ _)
  obtain ⟨r, hr_lo, hr_hi⟩ := exists_rat_btwn
    (sub_lt_self β (lt_min hβ (by positivity : 0 < ε / (3 * M))))
  have hr0 : 0 ≤ r := Rat.cast_nonneg.mp (by linarith [min_le_left β (ε / (3 * M))] : (0 : ℝ) ≤ r)
  have hsol := step4H_solovay_rat_bound hg hc hq hd ⟨hr0, hr_hi⟩
  have hlip := (lipschitzWith_iff_dist_le_mul.mp (step4H_lipschitz hβ hg hq K)) β (r : ℝ)
  rw [Real.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr hr_hi)] at hlip; push_cast at hlip
  have hgap : β - (r : ℝ) < ε / (3 * M) := by linarith [min_le_right β (ε / (3 * M))]
  have hc_le : c ≤ M := (le_abs_self c).trans ((lt_add_one |c|).le.trans (le_max_left _ _))
  have h1 := mul_le_mul_of_nonneg_right hc_le (sub_nonneg.mpr hr_hi.le)
  have h2 := mul_le_mul_of_nonneg_right (le_max_right (|c| + 1) ((2 : ℝ) ^ K))
    (sub_nonneg.mpr hr_hi.le)
  have h3 : M * (β - (r : ℝ)) < ε / 3 := by
    have := mul_lt_mul_of_pos_left hgap hM_pos
    field_simp [hM_pos.ne'] at this ⊢; linarith
  have hdiff : step4H g q K (r : ℝ) - step4H g q K β ≤ (2 : ℝ) ^ K * (β - (r : ℝ)) := by
    linarith [neg_abs_le (step4H g q K β - step4H g q K (r : ℝ))]
  dsimp only [ε] at h3; linarith

/-- Left-hand limit $\lim_{x \nearrow \beta} h(x) = \alpha$. -/
theorem step4H_tendsto_Iio {g : ℚ →. ℚ} {α β c : ℝ}
    (hβ : 0 < β) (hg : IsQTranslationFun g β α)
    (hc : ∀ p ∈ leftCut β, ∀ s ∈ g p, α - (s : ℝ) < c * (β - (p : ℝ)))
    {q : ℕ → ℚ} (hq : IsSolovayDomEnum g q) {K : ℕ} (hd : c < (2 : ℝ) ^ K) :
    Filter.Tendsto (step4H g q K) (𝓝[<] β) (𝓝 α) := by
  rw [← step4H_apply_beta hβ hg hc hq hd]
  exact Filter.Tendsto.mono_left (step4H_lipschitz hβ hg hq K).continuous.continuousAt
    nhdsWithin_le_nhds

/-- Cofinal limit $\lim_{x \to \beta,\; x \in [0, b)} h(x) = \alpha$. -/
theorem step4H_tendsto_Ico_maxDomThreshold {g : ℚ →. ℚ} {α β c : ℝ}
    (hβ : 0 < β) (hg : IsQTranslationFun g β α)
    (hc : ∀ p ∈ leftCut β, ∀ s ∈ g p, α - (s : ℝ) < c * (β - (p : ℝ)))
    {q : ℕ → ℚ} (hq : IsSolovayDomEnum g q) {K : ℕ} (hd : c < (2 : ℝ) ^ K) :
    Filter.Tendsto (step4H g q K) (nhdsWithin β (Set.Ico 0 (maxDomThreshold g))) (𝓝 α) := by
  rw [← step4H_apply_beta hβ hg hc hq hd]
  exact Filter.Tendsto.mono_left (step4H_lipschitz hβ hg hq K).continuous.continuousAt
    nhdsWithin_le_nhds

/-- Type-2 computability of `step4H g q K` on the closed interval $[0, b]$. -/
theorem step4H_computableOn_Icc {g : ℚ →. ℚ} {α β : ℝ}
    (hβ : 0 < β) (hg : IsQTranslationFun g β α) {q : ℕ → ℚ} (hq : IsSolovayDomEnum g q)
    (K : ℕ) : IsType2ComputableOn (step4H g q K) (Set.Icc 0 (maxDomThreshold g)) := by
  let postNat : ℕ →. ℕ := fun z ↦
    (step3FTilde g q K (Max.max 0 (decodeRatStd z.unpair.2)) (z.unpair.1 + K + 4)).map
      Encodable.encode
  have hpost_part : Partrec postNat :=
    ((partrec_step3FTilde hg.1 hq K).comp
      (computable_ratMax_main.comp (Computable.const 0)
        (computable_decodeRatStd.comp (Computable.snd.comp Computable.unpair)))
      (Primrec.nat_add.to_comp.comp
        (Primrec.nat_add.to_comp.comp (Computable.fst.comp Computable.unpair)
          (Computable.const K)) (Computable.const 4))).map
      (computable_encodeRat_std.comp Computable.snd).to₂
  obtain ⟨cPost, hcPost⟩ := Code.exists_forall_eval_eq_of_partrec (Partrec.nat_iff.mp hpost_part)
  have hidx_comp : Computable fun m : ℕ ↦ m + K + 6 :=
    Primrec.nat_add.to_comp.comp
      (Primrec.nat_add.to_comp.comp Computable.id (Computable.const K)) (Computable.const 6)
  obtain ⟨cIdx, hcIdx⟩ :=
    Code.exists_forall_eval_eq_of_partrec (Partrec.nat_iff.mp hidx_comp.partrec)
  let idCode : Code := Code.pair Code.left Code.right
  let M : Code := Code.comp cPost (Code.pair idCode (Code.comp Code.oracle cIdx))
  refine isType2ComputableOn_iff.mpr ⟨M, type2ComputesOn_iff.mpr fun x hx p hp_eff hp_tend ↦ ?_⟩
  obtain ⟨_, hr_dom, hquant, _⟩ :=
    step4H_clamped_effectiveApprox_converges hβ hg hq K hx hp_eff hp_tend
  let qOut : ℕ → ℚ := fun m ↦
    evalOrZero (step3FTilde g q K (Max.max 0 (p (m + K + 6))) (m + K + 4))
  have hqOut_dist : ∀ m : ℕ, |step4H g q K x - (qOut m : ℝ)| < (2 : ℝ) ^ (-((m : ℤ) + 1)) :=
    fun m ↦ by
      have h := hquant (m + K + 4)
      rw [show m + K + 4 + 2 = m + K + 6 by omega,
        show -(((m + K + 4 : ℕ) : ℤ) - (K : ℤ) - 2) = -((m : ℤ) + 2) by omega] at h
      exact h.trans (zpow_lt_zpow_right₀ (by norm_num) (by omega))
  obtain ⟨heff, htend⟩ := effectiveApprox_and_tendsto_of_dist_lt hqOut_dist
  refine ⟨qOut, heff, htend, fun m ↦ ?_⟩
  let O : ℕ →. ℕ := Computability.encodeRatOracle p
  have hid : Code.eval O idCode m = Part.some m := by
    simpa only [Nat.pair_unpair] using
      eval_pair_eq_some_main (Code.eval_left (O := O) m) (Code.eval_right m)
  have horc : Code.eval O (Code.comp Code.oracle cIdx) m =
      Part.some (Encodable.encode (p (m + K + 6))) :=
    eval_comp_eq_some_main (by rw [hcIdx O]; rfl) (by simp [O])
  have hdom_m : (step3FTilde g q K (Max.max 0 (p (m + K + 6))) (m + K + 4)).Dom := by
    simpa only [show m + K + 4 + 2 = m + K + 6 by omega] using hr_dom (m + K + 4)
  have hmem_m : qOut m ∈ step3FTilde g q K (Max.max 0 (p (m + K + 6))) (m + K + 4) := by
    dsimp only [qOut]; rw [evalOrZero_of_mem (Part.get_mem hdom_m)]; exact Part.get_mem hdom_m
  have hpost_m : Code.eval O cPost (Nat.pair m (Encodable.encode (p (m + K + 6)))) =
      Part.some (Encodable.encode (qOut m)) := by
    rw [hcPost O]; dsimp only [postNat]; simp only [Nat.unpair_pair, decodeRatStd_encode]
    exact Part.eq_some_iff.mpr (Part.mem_map _ hmem_m)
  exact Part.eq_some_iff.mp (eval_comp_eq_some_main (eval_pair_eq_some_main hid horc) hpost_m)

/-- Type-2 computability of `step4H g q K` on $[0, b)$. -/
theorem step4H_computableOn_Ico {g : ℚ →. ℚ} {α β : ℝ}
    (hβ : 0 < β) (hg : IsQTranslationFun g β α) {q : ℕ → ℚ} (hq : IsSolovayDomEnum g q)
    (K : ℕ) : IsType2ComputableOn (step4H g q K) (Set.Ico 0 (maxDomThreshold g)) :=
  (step4H_computableOn_Icc hβ hg hq K).mono Set.Ico_subset_Icc_self

/-- Type-2 computability of `step4H g q K` on $(0, b)$. -/
theorem step4H_computableOn_Ioo {g : ℚ →. ℚ} {α β : ℝ}
    (hβ : 0 < β) (hg : IsQTranslationFun g β α) {q : ℕ → ℚ} (hq : IsSolovayDomEnum g q)
    (K : ℕ) : IsType2ComputableOn (step4H g q K) (Set.Ioo 0 (maxDomThreshold g)) :=
  (step4H_computableOn_Icc hβ hg hq K).mono Set.Ioo_subset_Icc_self

/-- Type-2 computability of `step4H g q K` on $[0, \beta)$. -/
theorem step4H_computableOn_Ico_beta {g : ℚ →. ℚ} {α β : ℝ}
    (hβ : 0 < β) (hg : IsQTranslationFun g β α) {q : ℕ → ℚ} (hq : IsSolovayDomEnum g q)
    (K : ℕ) : IsType2ComputableOn (step4H g q K) (Set.Ico 0 β) :=
  (step4H_computableOn_Icc hβ hg hq K).mono
    (Set.Ico_subset_Icc_self.trans
      (Set.Icc_subset_Icc_right (le_maxDomThreshold_of_isQTranslationFun hg)))

/-- `step4H g q K` is a weakly $\mathbb{R}$-translation function from $\beta$ to $\alpha$. -/
theorem step4H_isWeakRTranslationFun {g : ℚ →. ℚ} {α β c : ℝ}
    (hβ : 0 < β) (hg : IsQTranslationFun g β α)
    (hc : ∀ p ∈ leftCut β, ∀ s ∈ g p, α - (s : ℝ) < c * (β - (p : ℝ)))
    {q : ℕ → ℚ} (hq : IsSolovayDomEnum g q) {K : ℕ} (hd : c < (2 : ℝ) ^ K) :
    IsWeakRTranslationFun (step4H g q K) β α :=
  isWeakRTranslationFun_iff.mpr
    ⟨step4H_computableOn_Ico_beta hβ hg hq K, step4H_tendsto_Iio hβ hg hc hq hd⟩
end Claim4

section CompactSupAndStrictBound
private def gridSupIter (evalGrid : ℕ × ℕ → ℚ) (k : ℕ) : ℕ → ℚ
  | 0 => evalGrid (k, 0)
  | j + 1 => Max.max (gridSupIter evalGrid k j) (evalGrid (k, j + 1))

private lemma gridSupIter_spec (evalGrid : ℕ × ℕ → ℚ) (k M : ℕ) :
    (∀ j ≤ M, evalGrid (k, j) ≤ gridSupIter evalGrid k M) ∧
      ∃ j ≤ M, gridSupIter evalGrid k M = evalGrid (k, j) := by
  induction M with
  | zero => exact ⟨fun j hj ↦ by rw [Nat.le_zero.mp hj]; rfl, 0, le_rfl, rfl⟩
  | succ m ih =>
    obtain ⟨hle, j₀, hj₀, heq⟩ := ih
    refine ⟨fun j hj ↦ ?_, ?_⟩
    · rcases eq_or_lt_of_le hj with rfl | hlt
      · exact le_max_right _ _
      · exact (hle j (Nat.lt_succ_iff.mp hlt)).trans (le_max_left _ _)
    · rcases le_total (gridSupIter evalGrid k m) (evalGrid (k, m + 1)) with h | h
      · exact ⟨m + 1, le_rfl, max_eq_right h⟩
      · exact ⟨j₀, hj₀.trans (Nat.le_succ m), (max_eq_left h).trans heq⟩

/-- If $a \le b$ are rationals and $f : \mathbb{R} \to \mathbb{R}$ is Lipschitz on $[a, b]$ and
Type-2 computable on $[a, b]$, then $\sup_{y \in [a, b]} f(y)$ is a computable real. -/
theorem isComputableReal_sSup_Icc_of_lipschitzOnWith {a b : ℚ} (hab : a ≤ b)
    {f : ℝ → ℝ} {L : NNReal} (hlip : LipschitzOnWith L f (Set.Icc (a : ℝ) (b : ℝ)))
    (hf : IsType2ComputableOn f (Set.Icc (a : ℝ) (b : ℝ))) :
    IsComputableReal (sSup (f '' Set.Icc (a : ℝ) (b : ℝ))) := by
  obtain ⟨M, hM⟩ := isType2ComputableOn_iff.mp hf
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (L : ℝ) one_lt_two
  obtain ⟨W, hW⟩ := exists_nat_gt ((b - a : ℚ) : ℝ)
  have hexp_comp : Computable fun k : ℕ ↦ k + m + 3 :=
    Primrec.nat_add.to_comp.comp
      (Primrec.nat_add.to_comp.comp Computable.id (Computable.const m)) (Computable.const 3)
  have hpow2 : Computable fun e : ℕ ↦ 2 ^ e :=
    (Computable.nat_rec Computable.id (Computable.const 1)
      (Primrec.nat_mul.to_comp.comp (Computable.const 2)
        (Computable.snd.comp Computable.snd)).to₂).of_eq fun e ↦ by
      induction e with
      | zero => rfl
      | succ e ih => rw [Nat.pow_succ, mul_comm]; exact congrArg _ ih
  let N : ℕ → ℕ := fun k ↦ W * 2 ^ (k + m + 3)
  have hN_comp : Computable N :=
    Primrec.nat_mul.to_comp.comp (Computable.const W) (hpow2.comp hexp_comp)
  let step : ℕ → ℚ := fun k ↦ (2 : ℚ) ^ (-((k + m + 3 : ℕ) : ℤ))
  have hstep_comp : Computable step := computable_rat_pow2_neg_nat.comp hexp_comp
  let gridPt : ℕ × ℕ → ℚ := fun kj ↦ Min.min b (a + (kj.2 : ℚ) * step kj.1)
  have hgrid_comp : Computable gridPt := computable_ratMin_main.comp (Computable.const b)
    (computable_rat_add.comp (Computable.const a)
      (computable_rat_mul.comp (computable_rat_ofNat.comp Computable.snd)
        (hstep_comp.comp Computable.fst)))
  have hgrid_mem : ∀ kj : ℕ × ℕ, (gridPt kj : ℝ) ∈ Set.Icc (a : ℝ) (b : ℝ) := fun kj ↦
    ⟨Rat.cast_le.mpr (le_min hab (le_add_of_nonneg_right (by dsimp only [step]; positivity))),
      Rat.cast_le.mpr (min_le_left _ _)⟩
  let tol : ℕ × ℕ → ℕ := fun kj ↦ kj.1 + 3
  have htol_comp : Computable tol :=
    Primrec.nat_add.to_comp.comp Computable.fst (Computable.const 3)
  choose evalGrid heval_mem heval_lt using
    fun kj : ℕ × ℕ ↦ type2TolApprox_dom_of_mem hM (hgrid_mem kj) (tol kj)
  have heval_comp : Computable evalGrid :=
    (Partrec.comp (partrec_type2TolApprox M) (hgrid_comp.pair htol_comp)).of_eq_tot heval_mem
  let approxSup : ℕ → ℚ := fun k ↦ gridSupIter evalGrid k (N k)
  have happrox_comp : Computable approxSup := by
    refine (Computable.nat_rec (α := ℕ) (σ := ℚ) hN_comp
      (heval_comp.comp (Computable.id.pair (Computable.const 0)))
      (computable_ratMax_main.comp (Computable.snd.comp Computable.snd)
        (heval_comp.comp (Computable.fst.pair
          (Computable.succ.comp (Computable.fst.comp Computable.snd))))).to₂).of_eq fun k ↦ ?_
    suffices ∀ j : ℕ,
        Nat.rec (evalGrid (k, 0)) (fun i acc ↦ Max.max acc (evalGrid (k, i + 1))) j =
          gridSupIter evalGrid k j from this (N k)
    intro j; induction j with | zero => rfl | succ j ih => exact congrArg (Max.max · _) ih
  obtain ⟨yStar, hyStar_mem, hsup_eq, hyStar_max⟩ :=
    isCompact_Icc.exists_sSup_image_eq_and_ge (Set.nonempty_Icc.mpr (Rat.cast_le.mpr hab))
      hf.continuousOn
  refine isComputableReal_of_dist_lt_main happrox_comp fun k ↦ ?_
  rw [hsup_eq]
  obtain ⟨hle_sup, j₀, _, hj₀_eq⟩ := gridSupIter_spec evalGrid k (N k)
  have hupper : (approxSup k : ℝ) - f yStar < (2 : ℝ) ^ (-((k : ℤ) + 3)) := by
    have hev := (abs_lt.mp (heval_lt (k, j₀))).1
    rw [show -(tol (k, j₀) : ℤ) = -((k : ℤ) + 3) by dsimp only [tol]; omega] at hev
    have hcast_eq : (approxSup k : ℝ) = (evalGrid (k, j₀) : ℝ) := by
      dsimp only [approxSup]; rw [hj₀_eq]
    linarith [hyStar_max _ (hgrid_mem (k, j₀))]
  have hlower : f yStar - (approxSup k : ℝ) < (2 : ℝ) ^ (-((k : ℤ) + 2)) := by
    let e : ℕ := k + m + 3
    let t : ℝ := (yStar - (a : ℝ)) * (2 : ℝ) ^ e
    have ht0 : 0 ≤ t := mul_nonneg (sub_nonneg.mpr hyStar_mem.1) (by positivity)
    have htN : t ≤ (N k : ℝ) := by
      have hw : yStar - (a : ℝ) ≤ (W : ℝ) := by
        have hba : ((b - a : ℚ) : ℝ) = (b : ℝ) - (a : ℝ) := by push_cast; ring
        linarith [hyStar_mem.2, hW.le]
      dsimp only [t, N]; push_cast
      exact mul_le_mul_of_nonneg_right hw (by positivity)
    let j₁ : ℕ := (⌊t⌋).toNat
    have hj₁_cast : (j₁ : ℝ) = (⌊t⌋ : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr ht0)
    have hj₁_le : j₁ ≤ N k := by exact_mod_cast hj₁_cast.trans_le ((Int.floor_le t).trans htN)
    have hpow_inv : (2 : ℝ) ^ e * (2 : ℝ) ^ (-(e : ℤ)) = 1 := by
      rw [← zpow_natCast (2 : ℝ) e, ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero]
    have hstep_cast : (step k : ℝ) = (2 : ℝ) ^ (-(e : ℤ)) := by
      dsimp only [step, e]; push_cast; rfl
    have hy_decomp : yStar = (a : ℝ) + t * (step k : ℝ) := by
      rw [hstep_cast]; dsimp only [t]; rw [mul_assoc, hpow_inv, mul_one]; ring
    have hpt_le_y : (a : ℝ) + (j₁ : ℝ) * (step k : ℝ) ≤ yStar := by
      rw [hy_decomp, hstep_cast, hj₁_cast]
      exact add_le_add_right (mul_le_mul_of_nonneg_right (Int.floor_le t) (by positivity)) _
    have hpt_le_b : a + (j₁ : ℚ) * step k ≤ b :=
      Rat.cast_le (K := ℝ).mp (by push_cast; exact hpt_le_y.trans hyStar_mem.2)
    have hgrid_eq : (gridPt (k, j₁) : ℝ) = (a : ℝ) + (j₁ : ℝ) * (step k : ℝ) := by
      dsimp only [gridPt]; rw [min_eq_right hpt_le_b]; push_cast; rfl
    have hj₁_dist : |yStar - (gridPt (k, j₁) : ℝ)| ≤ (2 : ℝ) ^ (-(e : ℤ)) := by
      have ht1 : t - (⌊t⌋ : ℝ) ≤ 1 := by linarith [Int.lt_floor_add_one t]
      rw [abs_of_nonneg (sub_nonneg.mpr (hgrid_eq.trans_le hpt_le_y)), hy_decomp, hgrid_eq,
        hstep_cast, hj₁_cast,
        show (a : ℝ) + t * (2 : ℝ) ^ (-(e : ℤ)) - ((a : ℝ) + (⌊t⌋ : ℝ) * (2 : ℝ) ^ (-(e : ℤ))) =
          (t - (⌊t⌋ : ℝ)) * (2 : ℝ) ^ (-(e : ℤ)) by ring]
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right ht1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-(e : ℤ)))
    have hfl_lip := hlip.dist_le_mul yStar hyStar_mem (gridPt (k, j₁) : ℝ) (hgrid_mem (k, j₁))
    rw [Real.dist_eq, Real.dist_eq] at hfl_lip
    have hfl_bd : |f yStar - f (gridPt (k, j₁) : ℝ)| ≤ (2 : ℝ) ^ (-((k : ℤ) + 3)) := by
      calc |f yStar - f (gridPt (k, j₁) : ℝ)|
          ≤ (L : ℝ) * |yStar - (gridPt (k, j₁) : ℝ)| := hfl_lip
        _ ≤ (2 : ℝ) ^ m * (2 : ℝ) ^ (-(e : ℤ)) :=
          (mul_le_mul_of_nonneg_right hm.le (abs_nonneg _)).trans
            (mul_le_mul_of_nonneg_left hj₁_dist (by positivity))
        _ = (2 : ℝ) ^ (-((k : ℤ) + 3)) := by
          dsimp only [e]; rw [← zpow_natCast (2 : ℝ) m, ← zpow_add₀ (by norm_num)]; congr 1; omega
    have hev := (abs_lt.mp (heval_lt (k, j₁))).2
    rw [show -(tol (k, j₁) : ℤ) = -((k : ℤ) + 3) by dsimp only [tol]; omega] at hev
    have hj₁_sup : (evalGrid (k, j₁) : ℝ) ≤ (approxSup k : ℝ) :=
      Rat.cast_le.mpr (hle_sup j₁ hj₁_le)
    have hpow2 : (2 : ℝ) ^ (-((k : ℤ) + 3)) + (2 : ℝ) ^ (-((k : ℤ) + 3)) =
        (2 : ℝ) ^ (-((k : ℤ) + 2)) := by
      rw [show -((k : ℤ) + 2) = -((k : ℤ) + 3) + 1 by omega, zpow_add₀ (by norm_num), zpow_one]
      ring
    linarith [le_abs_self (f yStar - f (gridPt (k, j₁) : ℝ))]
  rw [abs_lt]
  exact ⟨by linarith [show (2 : ℝ) ^ (-((k : ℤ) + 3)) < (2 : ℝ) ^ (-((k : ℤ) + 1)) from
      zpow_lt_zpow_right₀ (by norm_num) (by omega)],
    by linarith [show (2 : ℝ) ^ (-((k : ℤ) + 2)) < (2 : ℝ) ^ (-((k : ℤ) + 1)) from
      zpow_lt_zpow_right₀ (by norm_num) (by omega)]⟩

/-- Global-Lipschitz form of `isComputableReal_sSup_Icc_of_lipschitzOnWith`. -/
theorem isComputableReal_sSup_Icc {a b : ℚ} (hab : a ≤ b)
    {f : ℝ → ℝ} {L : NNReal} (hlip : LipschitzWith L f)
    (hf : IsType2ComputableOn f (Set.Icc (a : ℝ) (b : ℝ))) :
    IsComputableReal (sSup (f '' Set.Icc (a : ℝ) (b : ℝ))) :=
  isComputableReal_sSup_Icc_of_lipschitzOnWith hab hlip.lipschitzOnWith hf

/-- When $\alpha$ is not computable, $h(x) < \alpha$ strictly for every $x \in [0, \beta)$. -/
theorem step4H_lt_alpha_of_not_isComputableReal {g : ℚ →. ℚ} {α β : ℝ}
    (hα : ¬ IsComputableReal α) (hβ : 0 < β) (hg : IsQTranslationFun g β α)
    {q : ℕ → ℚ} (hq : IsSolovayDomEnum g q) (K : ℕ) {x : ℝ} (hx : x ∈ Set.Ico 0 β) :
    step4H g q K x < α := by
  refine lt_of_le_of_ne (step4H_le_alpha hβ hg hq K hx.2) fun heq ↦ hα ?_
  obtain ⟨p, hxp, hpβ⟩ := exists_rat_btwn hx.2
  have hp0 : (0 : ℚ) ≤ p := Rat.cast_nonneg.mp (hx.1.trans hxp.le)
  have hsub : Set.Icc ((0 : ℚ) : ℝ) (p : ℝ) ⊆ Set.Icc 0 (maxDomThreshold g) := by
    rw [Rat.cast_zero]
    exact Set.Icc_subset_Icc_right (hpβ.le.trans (le_maxDomThreshold_of_isQTranslationFun hg))
  have hcomp_sup := isComputableReal_sSup_Icc hp0 (step4H_lipschitz hβ hg hq K)
    ((step4H_computableOn_Icc hβ hg hq K).mono hsub)
  rw [Rat.cast_zero] at hcomp_sup
  have hsup_eq : sSup (step4H g q K '' Set.Icc 0 (p : ℝ)) = α := by
    refine le_antisymm
      (csSup_le ⟨step4H g q K x, x, ⟨hx.1, hxp.le⟩, rfl⟩ ?_)
      (le_csSup ⟨α, ?_⟩ ⟨x, ⟨hx.1, hxp.le⟩, heq⟩) <;>
      (rintro _ ⟨y, hy, rfl⟩; exact step4H_le_alpha hβ hg hq K (hy.2.trans_lt hpβ))
  rwa [← hsup_eq]

/-- When $\alpha$ is not computable, `step4H g q K` is a genuine $\mathbb{R}$-translation
function from $\beta$ to $\alpha$. -/
theorem step4H_isRTranslationFun {g : ℚ →. ℚ} {α β c : ℝ}
    (hα : ¬ IsComputableReal α) (hβ : 0 < β) (hg : IsQTranslationFun g β α)
    (hc : ∀ p ∈ leftCut β, ∀ s ∈ g p, α - (s : ℝ) < c * (β - (p : ℝ)))
    {q : ℕ → ℚ} (hq : IsSolovayDomEnum g q) {K : ℕ} (hd : c < (2 : ℝ) ^ K) :
    IsRTranslationFun (step4H g q K) β α :=
  isRTranslationFun_iff.mpr ⟨step4H_computableOn_Ico_beta hβ hg hq K,
    fun _ hx ↦ ⟨step4H_nonneg hβ hg hq K _,
      step4H_lt_alpha_of_not_isComputableReal hα hβ hg hq K hx⟩,
    step4H_tendsto_Iio hβ hg hc hq hd⟩
end CompactSupAndStrictBound

section MainResult
private lemma neBot_comap_ratCast_Iio (β : ℝ) :
    Filter.NeBot (Filter.comap (Rat.cast : ℚ → ℝ) (𝓝[<] β)) := by
  rw [Filter.comap_neBot_iff]; intro s hs
  obtain ⟨t, ht_nhds, hts⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hs
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp ht_nhds
  obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn (sub_lt_self β hδ)
  exact ⟨q, hts ⟨hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith,
    by linarith⟩), hq_hi⟩⟩

private lemma eq_zero_of_isQTranslationFun_nonpos {g : ℚ →. ℚ} {α β : ℝ}
    (hg : IsQTranslationFun g β α) (hβ : β ≤ 0) : α = 0 := by
  have := neBot_comap_ratCast_Iio β
  have hzero : Filter.Tendsto (fun q : ℚ ↦ (evalOrZero (g q) : ℝ))
      (Filter.comap (Rat.cast : ℚ → ℝ) (𝓝[<] β)) (𝓝 0) := by
    refine tendsto_const_nhds.congr' (Filter.eventually_comap.mpr ?_)
    filter_upwards [self_mem_nhdsWithin] with x hx q rfl
    have hq_neg : q < 0 := Rat.cast_lt (K := ℝ).mp (by simpa using hx.trans_le hβ)
    have hnone : g q = Part.none :=
      Part.eq_none_iff.mpr fun r hr ↦ not_le_of_gt hq_neg (hg.dom_bounds hr).1
    simp [hnone]
  exact tendsto_nhds_unique hg.2.2.2 hzero

private lemma isComputableReal_of_solovayReducibleVia_one {g : ℚ →. ℚ} {α : ℝ}
    (hS : SolovayReducibleVia g α 1) : IsComputableReal α := by
  obtain ⟨hg, c, hc⟩ := hS
  obtain ⟨m, hm⟩ := exists_nat_gt c
  let qSeq : ℕ → ℚ := fun k ↦ 1 - (2 : ℚ) ^ (-((k + m + 2 : ℕ) : ℤ))
  have hqSeq_comp : Computable qSeq := computable_rat_sub.comp (Computable.const 1)
    (computable_rat_pow2_neg_nat.comp (Primrec.nat_add.to_comp.comp
      (Primrec.nat_add.to_comp.comp Computable.id (Computable.const m)) (Computable.const 2)))
  have hqSeq_cut : ∀ k : ℕ, qSeq k ∈ leftCut 1 := fun k ↦ by
    have hpos : (0 : ℚ) < (2 : ℚ) ^ (-((k + m + 2 : ℕ) : ℤ)) := by positivity
    have hle1 : (2 : ℚ) ^ (-((k + m + 2 : ℕ) : ℤ)) ≤ 1 :=
      zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
    exact ⟨by dsimp only [qSeq]; linarith,
      by exact_mod_cast (show qSeq k < 1 by dsimp only [qSeq]; linarith)⟩
  have hdom : ∀ k : ℕ, (g (qSeq k)).Dom :=
    fun k ↦ (hg.exists_mem_lt (hqSeq_cut k)).choose_spec.1.fst
  let rSeq : ℕ → ℚ := fun k ↦ evalOrZero (g (qSeq k))
  have hr_mem : ∀ k : ℕ, rSeq k ∈ g (qSeq k) := fun k ↦ by
    dsimp only [rSeq]; rw [evalOrZero_of_mem (Part.get_mem (hdom k))]; exact Part.get_mem (hdom k)
  refine isComputableReal_of_dist_lt_main (Partrec.of_eq_tot (hg.1.comp hqSeq_comp) hr_mem)
    fun k ↦ ?_
  have hlt_α : (rSeq k : ℝ) < α := hg.lt_of_mem (hqSeq_cut k) (hr_mem k)
  have hsol := hc (qSeq k) (hqSeq_cut k) (rSeq k) (hr_mem k)
  rw [show 1 - (qSeq k : ℝ) = (2 : ℝ) ^ (-((k + m + 2 : ℕ) : ℤ)) by
    dsimp only [qSeq]; push_cast; ring] at hsol
  have hm_pow : c < (2 : ℝ) ^ m := hm.trans (by exact_mod_cast Nat.lt_two_pow_self (n := m))
  have hmul : c * (2 : ℝ) ^ (-((k + m + 2 : ℕ) : ℤ)) < (2 : ℝ) ^ (-((k : ℤ) + 1)) := by
    calc c * (2 : ℝ) ^ (-((k + m + 2 : ℕ) : ℤ))
        < (2 : ℝ) ^ m * (2 : ℝ) ^ (-((k + m + 2 : ℕ) : ℤ)) :=
          mul_lt_mul_of_pos_right hm_pow (by positivity)
      _ = (2 : ℝ) ^ (-((k : ℤ) + 2)) := by
        rw [← zpow_natCast (2 : ℝ) m, ← zpow_add₀ (by norm_num)]; congr 1; omega
      _ < (2 : ℝ) ^ (-((k : ℤ) + 1)) := zpow_lt_zpow_right₀ (by norm_num) (by omega)
  rw [abs_of_pos (sub_pos.mpr hlt_α)]; exact hsol.trans hmul

private lemma exists_domEnum_and_exp {g : ℚ →. ℚ} {α β : ℝ} (hβ : 0 < β)
    (hg : IsQTranslationFun g β α) (c : ℝ) :
    ∃ (q : ℕ → ℚ) (K : ℕ), IsSolovayDomEnum g q ∧ c < (2 : ℝ) ^ K := by
  obtain ⟨q, hq⟩ := exists_isSolovayDomEnum hβ hg
  obtain ⟨k, hk⟩ := exists_nat_gt c
  exact ⟨q, k + 2, hq, hk.trans (by exact_mod_cast (Nat.lt_of_lt_of_le (Nat.lt_succ_self k)
    (by omega : k + 1 ≤ k + 2)).trans (Nat.lt_two_pow_self (n := k + 2)))⟩

/-- For arbitrary reals $\alpha$ and $\beta$, Solovay reducibility $\alpha \le_{\mathrm{S}} \beta$
implies $\alpha \le_{\mathrm{cL}}^{\mathrm{open}} \beta$. -/
theorem solovayReducible_to_computablyLipschitzOpen {α β : ℝ}
    (h : SolovayReducible α β) : ComputablyLipschitzOpen α β := by
  obtain ⟨g, hg, c, hc⟩ := h
  rcases le_or_gt β 0 with hβ0 | hβ0
  · exact (eq_zero_of_isQTranslationFun_nonpos hg hβ0) ▸
      isComputableReal_zero.computablyLipschitzOpen β
  · rcases eq_or_lt_of_le
      ((le_maxDomThreshold_of_isQTranslationFun hg).trans (maxDomThreshold_le_one hg))
      with rfl | _
    · exact (isComputableReal_of_solovayReducibleVia_one ⟨hg, c, hc⟩).computablyLipschitzOpen 1
    · obtain ⟨q, K, hq, hd⟩ := exists_domEnum_and_exp hβ0 hg c
      exact computablyLipschitzOpen_iff.mpr
        ⟨step4H g q K, ⟨(2 : NNReal) ^ K, step4H_lipschitz hβ0 hg hq K⟩,
          step4H_isWeakRTranslationFun hβ0 hg hc hq hd⟩

/-- For arbitrary reals $\alpha$ and $\beta$, total Solovay reducibility
$\alpha \le_{\mathrm{S}}^{\mathrm{tot}} \beta$ implies local computable Lipschitz reducibility
$\alpha \le_{\mathrm{cL}}^{\mathrm{loc}} \beta$. -/
theorem totalSolovayReducible_to_computablyLipschitzLocal {α β : ℝ}
    (h : TotalSolovayReducible α β) : ComputablyLipschitzLocal α β := by
  obtain ⟨g, ⟨hg, c, hc⟩, htot⟩ := h
  rcases le_or_gt β 0 with hβ0 | hβ0
  · exact (eq_zero_of_isQTranslationFun_nonpos hg hβ0) ▸
      isComputableReal_zero.computablyLipschitzLocal β
  · rcases eq_or_lt_of_le
      ((le_maxDomThreshold_of_isQTranslationFun hg).trans (maxDomThreshold_le_one hg))
      with rfl | hβ1
    · exact (isComputableReal_of_solovayReducibleVia_one ⟨hg, c, hc⟩).computablyLipschitzLocal 1
    · obtain ⟨q, K, hq, hd⟩ := exists_domEnum_and_exp hβ0 hg c
      have hb_eq : maxDomThreshold g = 1 := maxDomThreshold_eq_one_of_total htot
      exact computablyLipschitzLocal_iff.mpr
        ⟨1, hβ1, step4H g q K, ⟨(2 : NNReal) ^ K, step4H_lipschitz hβ0 hg hq K⟩,
          hb_eq ▸ step4H_computableOn_Icc hβ0 hg hq K, step4H_apply_beta hβ0 hg hc hq hd⟩

/-- For arbitrary reals $\alpha$ and $\beta$, if $\alpha$ is not computable, then Solovay
reducibility $\alpha \le_{\mathrm{S}} \beta$ implies real Solovay reducibility
$\alpha \le_{\mathrm{S}}^{\mathbb{R}} \beta$. -/
theorem solovayReducible_to_realSolovayReducible {α β : ℝ}
    (hα : ¬ IsComputableReal α) (h : SolovayReducible α β) : RealSolovayReducible α β := by
  obtain ⟨g, hg, c, hc⟩ := h
  rcases le_or_gt β 0 with hβ0 | hβ0
  · exact False.elim (hα ((eq_zero_of_isQTranslationFun_nonpos hg hβ0) ▸ isComputableReal_zero))
  · rcases eq_or_lt_of_le
      ((le_maxDomThreshold_of_isQTranslationFun hg).trans (maxDomThreshold_le_one hg))
      with rfl | _
    · exact False.elim (hα (isComputableReal_of_solovayReducibleVia_one ⟨hg, c, hc⟩))
    · obtain ⟨q, K, hq, hd⟩ := exists_domEnum_and_exp hβ0 hg c
      exact realSolovayReducible_iff.mpr
        ⟨step4H g q K, ⟨(2 : NNReal) ^ K, step4H_lipschitz hβ0 hg hq K⟩,
          step4H_isRTranslationFun hα hβ0 hg hc hq hd⟩

/-- Combined main implications relating Solovay, total Solovay, computable Lipschitz, and real
Solovay reducibilities. -/
theorem main_result {α β : ℝ} :
    (SolovayReducible α β → ComputablyLipschitzOpen α β) ∧
      (TotalSolovayReducible α β → ComputablyLipschitzLocal α β) ∧
      (¬ IsComputableReal α → SolovayReducible α β → RealSolovayReducible α β) :=
  ⟨solovayReducible_to_computablyLipschitzOpen,
    totalSolovayReducible_to_computablyLipschitzLocal,
    solovayReducible_to_realSolovayReducible⟩
end MainResult

section SeparationAndStrictness
/-- Separation of Solovay reducibility from real Solovay reducibility: there exists a computable
real $\alpha$ and a non-left-c.e. real $\beta$ such that $\alpha \le_{\mathrm{S}} \beta$ and
$\alpha \nleq_{\mathrm{S}}^{\mathbb{R}} \beta$. -/
theorem exists_computable_solovayReducible_not_realSolovayReducible :
    ∃ α β : ℝ, IsComputableReal α ∧ ¬ IsLeftComputableReal β ∧
      SolovayReducible α β ∧ ¬ RealSolovayReducible α β := by
  obtain ⟨β, hβ_Ioo, hβ_not_lce, hS⟩ := one_solovay_reducible_to_nonleftce
  refine ⟨1, β, isComputableReal_one, hβ_not_lce, hS, fun hR ↦ hβ_not_lce ?_⟩
  exact leftce_upward_closed_real hβ_Ioo.1.le (by simpa using isLeftComputableReal_ratCast 1) hR

private noncomputable def evalCodeRat (c : Nat.Partrec.Code) (q : ℚ) : Part ℚ :=
  (c.eval (Encodable.encode q)).map decodeRatStd

private lemma mem_evalCodeRat_of_partrec {g : ℚ →. ℚ} (hg : Partrec g) :
    ∃ c : Nat.Partrec.Code, ∀ {q r : ℚ}, r ∈ g q → r ∈ evalCodeRat c q := by
  have hgNat : Partrec fun n : ℕ ↦ (g (decodeRatStd n)).map Encodable.encode :=
    (hg.comp computable_decodeRatStd).map (computable_encodeRat_std.comp Computable.snd).to₂
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hgNat)
  refine ⟨c, fun {q r} hr ↦ ?_⟩
  have hmem : Encodable.encode r ∈ c.eval (Encodable.encode q) := by
    rw [congrFun hc (Encodable.encode q), decodeRatStd_encode]; exact Part.mem_map _ hr
  exact decodeRatStd_encode r ▸ Part.mem_map decodeRatStd hmem

private noncomputable def solovayDiagStep (e : ℕ) (ab : ℚ × ℚ) : ℚ × ℚ := by
  classical
  let ck := Denumerable.ofNat (Nat.Partrec.Code × ℕ) e
  let m : ℚ := (ab.1 + ab.2) / 2
  exact if h : ∃ r ∈ evalCodeRat ck.1 m, r < 1 / 2 then
    let δ : ℚ := Min.min ((ab.2 - m) / 2) ((1 / 2 - Classical.choose h) / (2 * ((ck.2 : ℚ) + 1)))
    (m + δ / 2, m + δ)
  else ((m + ab.2) / 2, ab.2)

private lemma solovayDiagStep_bounds (e : ℕ) {ab : ℚ × ℚ} (hab : ab.1 < ab.2) :
    let next := solovayDiagStep e ab
    ab.1 < (ab.1 + ab.2) / 2 ∧ (ab.1 + ab.2) / 2 < next.1 ∧
      next.1 < next.2 ∧ next.2 ≤ ab.2 := by
  classical
  dsimp only [solovayDiagStep]
  have hm_lo : ab.1 < (ab.1 + ab.2) / 2 := by linarith
  have hm_hi : (ab.1 + ab.2) / 2 < ab.2 := by linarith
  split_ifs with h
  · have hr_lt : Classical.choose h < 1 / 2 := (Classical.choose_spec h).2
    let ck := Denumerable.ofNat (Nat.Partrec.Code × ℕ) e
    let δ : ℚ := Min.min ((ab.2 - (ab.1 + ab.2) / 2) / 2)
      ((1 / 2 - Classical.choose h) / (2 * ((ck.2 : ℚ) + 1)))
    have hδ_pos : 0 < δ := lt_min (by linarith) (div_pos (by linarith) (by positivity))
    have hδ_le : δ ≤ (ab.2 - (ab.1 + ab.2) / 2) / 2 := min_le_left _ _
    exact ⟨hm_lo, by linarith, by linarith, by linarith⟩
  · exact ⟨hm_lo, by linarith, by linarith, le_rfl⟩

private lemma solovayDiagStep_snd_le (e : ℕ) (ab : ℚ × ℚ) {s : ℚ}
    (hs : s ∈ evalCodeRat (Denumerable.ofNat (Nat.Partrec.Code × ℕ) e).1 ((ab.1 + ab.2) / 2))
    (hs_lt : s < 1 / 2) :
    (solovayDiagStep e ab).2 ≤ (ab.1 + ab.2) / 2 +
      (1 / 2 - s) / (2 * (((Denumerable.ofNat (Nat.Partrec.Code × ℕ) e).2 : ℚ) + 1)) := by
  classical
  have hex : ∃ r ∈ evalCodeRat (Denumerable.ofNat (Nat.Partrec.Code × ℕ) e).1
      ((ab.1 + ab.2) / 2), r < 1 / 2 := ⟨s, hs, hs_lt⟩
  dsimp only [solovayDiagStep]; rw [dite_eq_left hex]
  rw [Part.mem_unique (Classical.choose_spec hex).1 hs]
  linarith [min_le_right ((ab.2 - (ab.1 + ab.2) / 2) / 2)
    ((1 / 2 - s) / (2 * (((Denumerable.ofNat (Nat.Partrec.Code × ℕ) e).2 : ℚ) + 1)))]

private lemma exists_mem_Ioo_not_solovayReducible_half :
    ∃ β ∈ Set.Ioo (0 : ℝ) 1, ¬ SolovayReducible (1 / 2 : ℝ) β := by
  classical
  let ivl : ℕ → ℚ × ℚ := Nat.rec (1 / 4, 3 / 4) solovayDiagStep
  have hivl_lt : ∀ e : ℕ, (ivl e).1 < (ivl e).2 := fun e ↦ by
    induction e with
    | zero => norm_num [ivl]
    | succ e ih => exact (solovayDiagStep_bounds e ih).2.2.1
  have ha_mono : StrictMono fun e : ℕ ↦ (ivl e).1 := strictMono_nat_of_lt_succ fun e ↦
    (solovayDiagStep_bounds e (hivl_lt e)).1.trans (solovayDiagStep_bounds e (hivl_lt e)).2.1
  have hb_anti : Antitone fun e : ℕ ↦ (ivl e).2 := antitone_nat_of_succ_le fun e ↦
    (solovayDiagStep_bounds e (hivl_lt e)).2.2.2
  have ha_bdd : BddAbove (Set.range fun i : ℕ ↦ ((ivl i).1 : ℝ)) := ⟨((ivl 0).2 : ℝ), by
    rintro _ ⟨i, rfl⟩; exact Rat.cast_le.mpr ((hivl_lt i).le.trans (hb_anti (Nat.zero_le i)))⟩
  let β : ℝ := ⨆ i : ℕ, ((ivl i).1 : ℝ)
  have hβ_mem_ivl : ∀ e : ℕ, ((ivl e).1 : ℝ) ≤ β ∧ β ≤ ((ivl e).2 : ℝ) := fun e ↦ by
    refine ⟨le_ciSup ha_bdd e, ciSup_le fun i ↦ ?_⟩
    rcases le_total i e with hie | hei
    · exact Rat.cast_le.mpr ((ha_mono.monotone hie).trans (hivl_lt e).le)
    · exact Rat.cast_le.mpr ((hivl_lt i).le.trans (hb_anti hei))
  have hβ_Ioo : β ∈ Set.Ioo (0 : ℝ) 1 := by
    have h0 := hβ_mem_ivl 0
    have ha0 : ((ivl 0).1 : ℝ) = 1 / 4 := by norm_num [ivl]
    have hb0 : ((ivl 0).2 : ℝ) = 3 / 4 := by norm_num [ivl]
    exact ⟨by linarith, by linarith⟩
  refine ⟨β, hβ_Ioo, fun ⟨g, hg, c, hc⟩ ↦ ?_⟩
  obtain ⟨cCode, hcCode⟩ := mem_evalCodeRat_of_partrec hg.1
  obtain ⟨k, hk⟩ := exists_nat_gt c
  let e : ℕ := @Encodable.encode (Nat.Partrec.Code × ℕ) Primcodable.toEncodable (cCode, k)
  have hck : Denumerable.ofNat (Nat.Partrec.Code × ℕ) e = (cCode, k) :=
    Denumerable.ofNat_encode (cCode, k)
  let m : ℚ := ((ivl e).1 + (ivl e).2) / 2
  have hm0 : 0 ≤ m := by
    have h14 : (1 / 4 : ℚ) ≤ (ivl e).1 := ha_mono.monotone (Nat.zero_le e)
    have hlt := (solovayDiagStep_bounds e (hivl_lt e)).1
    dsimp only [m]; linarith
  have hm_lt_β : (m : ℝ) < β :=
    (Rat.cast_lt.mpr (solovayDiagStep_bounds e (hivl_lt e)).2.1).trans_le (hβ_mem_ivl (e + 1)).1
  obtain ⟨s, hs_mem, hs_lt⟩ := hg.exists_mem_lt ⟨hm0, hm_lt_β⟩
  have hs_code : s ∈ evalCodeRat (Denumerable.ofNat (Nat.Partrec.Code × ℕ) e).1 m := by
    rw [hck]; exact hcCode hs_mem
  have hs_lt_rat : s < 1 / 2 := Rat.cast_lt (K := ℝ).mp (by push_cast; exact hs_lt)
  have hsnd_le := solovayDiagStep_snd_le e (ivl e) hs_code hs_lt_rat
  rw [hck] at hsnd_le
  have hβ_sub : β - (m : ℝ) ≤ (1 / 2 - (s : ℝ)) / (2 * ((k : ℝ) + 1)) := by
    have hcast := Rat.cast_le (K := ℝ).mpr hsnd_le
    change ((ivl (e + 1)).2 : ℝ) ≤ _ at hcast
    change _ ≤ ((m + (1 / 2 - s) / (2 * ((k : ℚ) + 1)) : ℚ) : ℝ) at hcast
    push_cast at hcast; linarith [(hβ_mem_ivl (e + 1)).2]
  have hsol := hc m ⟨hm0, hm_lt_β⟩ s hs_mem
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hmul1 : c * (β - (m : ℝ)) < ((k : ℝ) + 1) * (β - (m : ℝ)) :=
    mul_lt_mul_of_pos_right (hk.trans (by linarith)) (sub_pos.mpr hm_lt_β)
  have hmul2 : ((k : ℝ) + 1) * (β - (m : ℝ)) ≤ (1 / 2 - (s : ℝ)) / 2 := by
    calc ((k : ℝ) + 1) * (β - (m : ℝ))
        ≤ ((k : ℝ) + 1) * ((1 / 2 - (s : ℝ)) / (2 * ((k : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left hβ_sub hk_pos.le
      _ = (1 / 2 - (s : ℝ)) / 2 := by field_simp [hk_pos.ne']
  linarith

/-- Strictness of $\le_{\mathrm{S}} \implies \le_{\mathrm{cL}}^{\mathrm{open}}$ on $(0, 1)$. -/
theorem computablyLipschitzOpen_strictly_weaker_than_solovay :
    ∃ α β : ℝ, α ∈ Set.Ioo (0 : ℝ) 1 ∧ β ∈ Set.Ioo (0 : ℝ) 1 ∧
      ComputablyLipschitzOpen α β ∧ ¬ SolovayReducible α β := by
  obtain ⟨β, hβ, hnotS⟩ := exists_mem_Ioo_not_solovayReducible_half
  have hhalf_comp : IsComputableReal (1 / 2 : ℝ) := by simpa using isComputableReal_rat (1 / 2)
  exact ⟨1 / 2, β, ⟨by norm_num, by norm_num⟩, hβ, hhalf_comp.computablyLipschitzOpen β, hnotS⟩

/-- Strictness of $\le_{\mathrm{S}}^{\mathrm{tot}} \implies \le_{\mathrm{cL}}^{\mathrm{loc}}$ on
$(0, 1)$. -/
theorem computablyLipschitzLocal_strictly_weaker_than_totalSolovay :
    ∃ α β : ℝ, α ∈ Set.Ioo (0 : ℝ) 1 ∧ β ∈ Set.Ioo (0 : ℝ) 1 ∧
      ComputablyLipschitzLocal α β ∧ ¬ TotalSolovayReducible α β := by
  obtain ⟨β, hβ, hnotS⟩ := exists_mem_Ioo_not_solovayReducible_half
  have hhalf_comp : IsComputableReal (1 / 2 : ℝ) := by simpa using isComputableReal_rat (1 / 2)
  exact ⟨1 / 2, β, ⟨by norm_num, by norm_num⟩, hβ, hhalf_comp.computablyLipschitzLocal β,
    fun htot ↦ hnotS htot.solovayReducible⟩

/-- Joint intended-domain non-vacuity witness for `main_result`: distinct noncomputable reals
$\alpha \ne \beta$ in $(0, 1)$ with $\beta$ non-left-c.e. simultaneously inhabiting
`TotalSolovayReducible`, `SolovayReducible`, `ComputablyLipschitzLocal`,
`ComputablyLipschitzOpen`, and `RealSolovayReducible`. -/
theorem exists_intended_witness_main_result :
    ∃ α β : ℝ, α ∈ Set.Ioo (0 : ℝ) 1 ∧ β ∈ Set.Ioo (0 : ℝ) 1 ∧ α ≠ β ∧
      ¬ IsComputableReal α ∧ ¬ IsLeftComputableReal β ∧
      TotalSolovayReducible α β ∧ SolovayReducible α β ∧
      ComputablyLipschitzLocal α β ∧ ComputablyLipschitzOpen α β ∧
      RealSolovayReducible α β := by
  obtain ⟨β, hβ_Ioo, hβ_not_lce, _⟩ := one_solovay_reducible_to_nonleftce
  let α : ℝ := β / 2
  have hα_Ioo : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [α]; linarith [hβ_Ioo.1],
    by dsimp [α]; linarith [hβ_Ioo.2]⟩
  have hα_ne_β : α ≠ β := by dsimp [α]; linarith [hβ_Ioo.1]
  let gHalf : ℚ →. ℚ := fun r ↦ if 0 ≤ r ∧ r < 1 then Part.some (r / 2) else Part.none
  have hg_mem : ∀ {r v : ℚ}, v ∈ gHalf r ↔ (0 ≤ r ∧ r < 1) ∧ v = r / 2 := by
    intro r v; dsimp only [gHalf]; by_cases h : 0 ≤ r ∧ r < 1
    · rw [ite_eq_left h, Part.mem_some_iff]; exact ⟨fun hv ↦ ⟨h, hv⟩, fun ⟨_, hv⟩ ↦ hv⟩
    · rw [ite_eq_right h]; simp [h]
  have hg_part : Partrec gHalf := by
    let optG : ℚ → Option ℚ := fun r ↦
      bif decide (0 ≤ r) && decide (r < 1) then some (r / 2) else none
    have hopt_comp : Computable optG := Computable.cond
      (Primrec.and.to_comp.comp
        (computable_ratLe_bool.comp (Computable.const 0) Computable.id)
        (computable_ratLt_bool.comp Computable.id (Computable.const 1)))
      (Primrec.option_some.to_comp.comp
        (computable_rat_div.comp Computable.id (Computable.const 2))) (Computable.const none)
    refine (Computable.ofOption hopt_comp).of_eq fun r ↦ ?_
    ext v; rw [hg_mem, Part.mem_coe]
    by_cases h : 0 ≤ r ∧ r < 1
    · rw [show optG r = some (r / 2) by simp [optG, h], Option.mem_def, Option.some.injEq]
      exact ⟨fun hv ↦ ⟨h, hv.symm⟩, fun ⟨_, hv⟩ ↦ hv.symm⟩
    · rw [show optG r = none by simp [optG, h]]; simp [h]
  have hg_trans : IsQTranslationFun gHalf β α := by
    refine ⟨hg_part, ?_, ?_, ?_⟩
    · intro r v hv; rw [hg_mem] at hv; rcases hv with ⟨⟨hr0, hr1⟩, rfl⟩
      exact ⟨hr0, hr1, by linarith, by linarith⟩
    · intro r hr
      have hr1 : r < 1 := Rat.cast_lt.mp (by simpa using hr.2.trans hβ_Ioo.2)
      exact ⟨r / 2, hg_mem.mpr ⟨⟨hr.1, hr1⟩, rfl⟩, by push_cast; dsimp [α]; linarith [hr.2]⟩
    · have hcont : Filter.Tendsto (fun r : ℚ ↦ (r : ℝ) / 2)
          (Filter.comap (Rat.cast : ℚ → ℝ) (𝓝[<] β)) (𝓝 α) := by
        dsimp only [α]
        exact ((continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds).comp
          Filter.tendsto_comap).div_const 2
      refine hcont.congr' (Filter.eventually_comap.mpr ?_)
      have hioo : Set.Ioo (0 : ℝ) β ∈ 𝓝[<] β := by
        rw [show Set.Ioo (0 : ℝ) β = Set.Iio β ∩ Set.Ioi 0 by ext; exact and_comm]
        exact inter_mem_nhdsWithin _ (Ioi_mem_nhds hβ_Ioo.1)
      filter_upwards [hioo] with x ⟨hx0, hxβ⟩ r rfl
      have hr0 : 0 ≤ r := Rat.cast_nonneg.mp hx0.le
      have hr1 : r < 1 := Rat.cast_lt.mp (by simpa using hxβ.trans hβ_Ioo.2)
      change (r : ℝ) / 2 = (evalOrZero (gHalf r) : ℝ)
      rw [evalOrZero_of_mem (hg_mem.mpr ⟨⟨hr0, hr1⟩, rfl⟩)]; push_cast; rfl
  have hvia : SolovayReducibleVia gHalf α β :=
    ⟨hg_trans, 1, fun r hr v hv ↦ by
      rw [hg_mem] at hv; rcases hv with ⟨_, rfl⟩; push_cast; dsimp [α]; linarith [hr.2]⟩
  have htot : TotalSolovayReducible α β :=
    ⟨gHalf, hvia, fun r hr0 hr1 ↦ Part.dom_iff_mem.mpr ⟨r / 2, hg_mem.mpr ⟨⟨hr0, hr1⟩, rfl⟩⟩⟩
  have hS : SolovayReducible α β := htot.solovayReducible
  have hα_not_comp : ¬ IsComputableReal α := fun hcomp ↦ hβ_not_lce <| by
    have hα_lce : IsLeftComputableReal α :=
      isLeftComputableReal_of_isComputablePoint
        (isOracleComputableReal_iff_isComputablePoint_cauchyRepReal.mp
          (isComputableReal_iff_isOracleComputableReal.mp hcomp))
    have hg_mono : MonotoneSolovayReducible α β :=
      ⟨gHalf, hvia, fun p q hpq rp hrp rq hrq ↦ by
        rw [(hg_mem.mp hrp).2, (hg_mem.mp hrq).2]; linarith⟩
    exact leftce_upward_closed_monotone hβ_Ioo.1.le hα_lce hg_mono
  exact ⟨α, β, hα_Ioo, hβ_Ioo, hα_ne_β, hα_not_comp, hβ_not_lce, htot, hS,
    totalSolovayReducible_to_computablyLipschitzLocal htot,
    solovayReducible_to_computablyLipschitzOpen hS,
    solovayReducible_to_realSolovayReducible hα_not_comp hS⟩
end SeparationAndStrictness

end Papers.arxiv_2410_15563
