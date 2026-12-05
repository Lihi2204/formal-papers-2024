module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ivan Titov, "Extending the Limit Theorem of Barmpalias and Lewis-Pye to all reals",
arXiv:2407.14445 (2024), https://arxiv.org/abs/2407.14445. Original paper copyright (c) 2024
the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2407_14445.Defs
public import PaperLib.Computability.AlgorithmicRandomness.RealRandomness
public import PaperLib.Computability.ComputableAnalysis.LeftComputableReal
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz

import PaperLib.Computability.ComputableAnalysis.CauchyReal
import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
import PaperLib.Computability.ComputableAnalysis.RepresentedSpace
import Mathlib.Computability.Reduce
import TauCeti.Computability.RE

/-!
# S2a-Reducibility, the Kumabe–Miyabe–Suzuki Theorem, and the S2a Limit Conjecture

This module formalizes Section 3 ("Conclusion and further extensions") and the accompanying
S2a-reducibility results from Section 1 of Ivan Titov, "Extending the Limit Theorem of
Barmpalias and Lewis-Pye to all reals" (`arXiv:2407.14445`), proved under standard Lean axioms
on top of the canonical carriers `Computability.IsComputablyApproximableReal` and
`Computability.IsS2aReducible` (`PaperLib.Computability.ComputableAnalysis.SolovayReducibility`):

- Uniformly right-computable real functions (`IsRightComputableOn`), defined by negation duality
  from `Computability.IsLeftComputableOn`, together with upper semicontinuity
  (`IsRightComputableOn.upperSemicontinuousOn`).
- Positive-constant and strict-inequality characterizations of `Computability.IsS2aReducible`
  (`isS2aReducible_iff_exists_pos`, `isS2aReducible_iff_strict`), and the implication from
  unit-interval Solovay reducibility on left-c.e. reals (`solovayRedWithConst_imp_isS2aReducible`,
  `solovayRed_imp_isS2aReducible`).
- The Kumabe–Miyabe–Suzuki characterization (`isS2aReducible_iff_exists_lipschitz`): for any two
  computably approximable reals $\alpha, \beta$, $\alpha \le_{\mathrm{S}}^{\mathrm{2a}} \beta$
  if and only if there exist a lower semi-computable Lipschitz function $f : \mathbb{R} \to
  \mathbb{R}$ and an upper semi-computable Lipschitz function $h : \mathbb{R} \to \mathbb{R}$
  such that $f(x) \le h(x)$ for all $x \in \mathbb{R}$ and $f(\beta) = h(\beta) = \alpha$.
- Titov's open conjecture generalizing the Barmpalias–Lewis-Pye Limit Theorem to S2a-reducibility
  on computably approximable reals (`S2aLimitConjecture`), together with unconditional slope
  uniqueness for touching Lipschitz envelopes (`hasDerivAt_eq_of_le_of_eq_at`) and the
  unit-slope specialization at $\alpha = \beta$ (`s2aLimitConjecture_self_slope`).

## Main declarations

- `IsRightComputableOn`, `isRightComputableOn_def`, `isRightComputableOn_iff`,
  `IsRightComputableOn.upperSemicontinuousOn`.
- `isS2aReducible_iff_exists_pos`, `isS2aReducible_iff_strict`,
  `solovayRedWithConst_imp_isS2aReducible`, `solovayRed_imp_isS2aReducible`.
- `IsS2aLipschitzWitness`, `isS2aLipschitzWitness_def`, `isS2aLipschitzWitness_iff`,
  `isS2aReducible_iff_exists_lipschitz`.
- `S2aLimitConjecture`, `s2aLimitConjecture_def`, `s2aLimitConjecture_iff`,
  `hasDerivAt_eq_of_le_of_eq_at`, `isS2aLipschitzWitness_id`, `s2aLimitConjecture_self_slope`.

## Source correspondence

- `main.tex` (`arXiv:2407.14445`):
  - Section 1, Remark after Proposition `\ref{Solovay-reducibility:index:exist}` (Zheng & Rettinger
    2004, Def. 3.1(2) & Thm. 3.2(2)): `Computability.IsS2aReducible`,
    `solovayRed_imp_isS2aReducible`.
  - Section 3, Theorem `\ref{Kumabe-characteristic}` (Kumabe, Miyabe, Suzuki 2023, Thm. 3.7):
    `IsRightComputableOn`, `IsS2aLipschitzWitness`, `isS2aReducible_iff_exists_lipschitz`.
  - Section 3, Conjecture `\ref{eq:BLP-RZ}`: `S2aLimitConjecture`,
    `hasDerivAt_eq_of_le_of_eq_at`, `s2aLimitConjecture_self_slope`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_14445

open scoped Topology
open Computability Weihrauch

/-! ### Uniformly right-computable functions and S2a-reducibility -/

section S2aDefinitions

/-- A real function $h : \mathbb{R} \to \mathbb{R}$ is uniformly right-computable (upper
semi-computable) on $S \subseteq \mathbb{R}$ if $-h$ is uniformly left-computable on $S$. -/
def IsRightComputableOn (h : ℝ → ℝ) (S : Set ℝ) : Prop :=
  IsLeftComputableOn (fun x ↦ -h x) S

/-- Definitional equality for `IsRightComputableOn`. -/
theorem isRightComputableOn_def (h : ℝ → ℝ) (S : Set ℝ) :
    IsRightComputableOn h S = IsLeftComputableOn (fun x ↦ -h x) S := by rfl

/-- Unfolding equivalence for `IsRightComputableOn`. -/
@[simp, grind =]
theorem isRightComputableOn_iff {h : ℝ → ℝ} {S : Set ℝ} :
    IsRightComputableOn h S ↔ IsLeftComputableOn (fun x ↦ -h x) S := Iff.rfl

/-- Every function uniformly right-computable on $S \subseteq \mathbb{R}$ is upper semicontinuous
on $S$. -/
theorem IsRightComputableOn.upperSemicontinuousOn {h : ℝ → ℝ} {S : Set ℝ}
    (hh : IsRightComputableOn h S) : UpperSemicontinuousOn h S := by
  intro x hxS y hxy
  have hlsc := (isRightComputableOn_iff.mp hh).lowerSemicontinuousOn x hxS (-y) (by linarith)
  exact hlsc.mono fun x' hx' ↦ by linarith

/-- Characterization of `Computability.IsS2aReducible` with a positive real constant $c > 0$ and
inverse-power error term $2^{-n}$. -/
theorem isS2aReducible_iff_exists_pos {α β : ℝ} :
    IsS2aReducible α β ↔
      ∃ (a b : ℕ → ℚ) (c : ℝ),
        IsComputableApprox a α ∧ IsComputableApprox b β ∧ 0 < c ∧
        ∀ n : ℕ, |α - (a n : ℝ)| ≤ c * (|β - (b n : ℝ)| + (2 : ℝ)⁻¹ ^ n) := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := isS2aReducible_iff.mp h
    obtain ⟨a, b, ha_comp, hb_comp, ha_tend, hb_tend, hbound⟩ :=
      isS2aReducibleWith_iff.mp (hc.mono_const (le_max_left c 1))
    refine ⟨a, b, max c 1, isComputableApprox_iff.mpr ⟨ha_comp, ha_tend⟩,
      isComputableApprox_iff.mpr ⟨hb_comp, hb_tend⟩,
      lt_of_lt_of_le zero_lt_one (le_max_right c 1), fun n ↦ ?_⟩
    simpa [zpow_neg, zpow_natCast, inv_pow] using hbound n
  · rintro ⟨a, b, c, ha, hb, _, hbound⟩
    obtain ⟨ha_comp, ha_tend⟩ := isComputableApprox_iff.mp ha
    obtain ⟨hb_comp, hb_tend⟩ := isComputableApprox_iff.mp hb
    refine isS2aReducible_iff.mpr ⟨c, isS2aReducibleWith_iff.mpr
      ⟨a, b, ha_comp, hb_comp, ha_tend, hb_tend, fun n ↦ ?_⟩⟩
    simpa [zpow_neg, zpow_natCast, inv_pow] using hbound n

/-- Equivalent strict-inequality formulation of `Computability.IsS2aReducible`. -/
theorem isS2aReducible_iff_strict {α β : ℝ} :
    IsS2aReducible α β ↔
      ∃ (a b : ℕ → ℚ) (c : ℝ),
        IsComputableApprox a α ∧ IsComputableApprox b β ∧ 0 < c ∧
        ∀ n : ℕ, |α - (a n : ℝ)| < c * (|β - (b n : ℝ)| + (2 : ℝ)⁻¹ ^ n) := by
  rw [isS2aReducible_iff_exists_pos]
  refine ⟨?_, fun ⟨a, b, c, ha, hb, hc, hlt⟩ ↦ ⟨a, b, c, ha, hb, hc, fun n ↦ (hlt n).le⟩⟩
  rintro ⟨a, b, c, ha, hb, hc, hle⟩
  refine ⟨a, b, c + 1, ha, hb, by linarith, fun n ↦ ?_⟩
  have hpos : 0 < |β - (b n : ℝ)| + (2 : ℝ)⁻¹ ^ n := by
    linarith [abs_nonneg (β - (b n : ℝ)), pow_pos (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹) n]
  calc |α - (a n : ℝ)| ≤ c * (|β - (b n : ℝ)| + (2 : ℝ)⁻¹ ^ n) := hle n
    _ < (c + 1) * (|β - (b n : ℝ)| + (2 : ℝ)⁻¹ ^ n) := by nlinarith

private lemma tendsto_of_s2a_bound {a b : ℕ → ℚ} {α β C : ℝ}
    (hb : Filter.Tendsto (fun n ↦ (b n : ℝ)) Filter.atTop (nhds β))
    (hbound : ∀ n : ℕ, |α - (a n : ℝ)| ≤ C * (|β - (b n : ℝ)| + (2 : ℝ)⁻¹ ^ n)) :
    Filter.Tendsto (fun n ↦ (a n : ℝ)) Filter.atTop (nhds α) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Filter.Tendsto (fun n : ℕ ↦ |β - (b n : ℝ)|) Filter.atTop (nhds 0) := by
    simpa [Real.norm_eq_abs, abs_sub_comm] using tendsto_iff_norm_sub_tendsto_zero.mp hb
  have h2 : Filter.Tendsto (fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (by simpa using (h1.add h2).const_mul C)
  simpa [Real.norm_eq_abs, abs_sub_comm] using hbound n

/-- Solovay reducibility implies S2a-reducibility for left-computable reals. -/
theorem solovayRedWithConst_imp_isS2aReducible {α β c : ℝ}
    (hβ : IsLeftComputableReal β) (hred : SolovayRedWithConst α β c) :
    IsS2aReducible α β := by
  obtain ⟨g, hvia⟩ := solovayRedWithConst_iff.mp hred
  obtain ⟨htrans, hsol⟩ := solovayRedVia_iff.mp hvia
  obtain ⟨hβpos, hg_part, _, _, _⟩ := isTranslationFn_iff.mp htrans
  obtain ⟨b₀, hb₀_comp, hb₀_strict, hb₀_tend⟩ := isLeftComputableReal_iff_strictMono.mp hβ
  have hb₀_lt : ∀ n : ℕ, (b₀ n : ℝ) < β := fun n ↦ by
    have hle : (b₀ (n + 1) : ℝ) ≤ β := ge_of_tendsto hb₀_tend
      ((Filter.eventually_ge_atTop (n + 1)).mono fun m hm ↦ by
        exact_mod_cast hb₀_strict.monotone hm)
    exact lt_of_lt_of_le (Rat.cast_lt.mpr (hb₀_strict (Nat.lt_succ_self n))) hle
  obtain ⟨N, hN⟩ := (hb₀_tend.eventually (lt_mem_nhds hβpos)).exists
  let b : ℕ → ℚ := fun n ↦ b₀ (n + N)
  have hb_comp : Computable b :=
    hb₀_comp.comp (Primrec.nat_add.to_comp.comp Computable.id (Computable.const N))
  have hb_nonneg : ∀ n : ℕ, 0 ≤ b n := fun n ↦
    (Rat.cast_nonneg.mp hN.le).trans (hb₀_strict.monotone (Nat.le_add_left N n))
  have hb_lt : ∀ n : ℕ, (b n : ℝ) < β := fun n ↦ hb₀_lt (n + N)
  have hb_tend : Filter.Tendsto (fun n ↦ (b n : ℝ)) Filter.atTop (nhds β) :=
    hb₀_tend.comp (Filter.tendsto_add_atTop_nat N)
  let a : ℕ → ℚ := fun n ↦ partRatVal g (b n)
  have ha_comp : Computable a :=
    computable_partRatVal_comp hg_part hb_comp fun n ↦ (hsol (b n) (hb_nonneg n) (hb_lt n)).1
  let C : ℝ := max c 1
  have hbound : ∀ n : ℕ, |α - (a n : ℝ)| ≤ C * (|β - (b n : ℝ)| + (2 : ℝ)⁻¹ ^ n) := by
    intro n
    obtain ⟨h, hpos, hlt⟩ := hsol (b n) (hb_nonneg n) (hb_lt n)
    have ha_eq : a n = (g (b n)).get h := partRatVal_eq_get h
    rw [ha_eq, abs_of_pos hpos, abs_of_pos (sub_pos.mpr (hb_lt n))]
    have hpow : 0 ≤ (2 : ℝ)⁻¹ ^ n := by positivity
    have hβ_sub : 0 ≤ β - (b n : ℝ) := by linarith [hb_lt n]
    have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right c 1)
    calc α - ((g (b n)).get h : ℝ) ≤ c * (β - (b n : ℝ)) := hlt.le
      _ ≤ C * (β - (b n : ℝ)) := mul_le_mul_of_nonneg_right (le_max_left c 1) hβ_sub
      _ ≤ C * ((β - (b n : ℝ)) + (2 : ℝ)⁻¹ ^ n) :=
          mul_le_mul_of_nonneg_left (by linarith) hC_pos.le
  exact isS2aReducible_iff_exists_pos.mpr ⟨a, b, C,
    isComputableApprox_iff.mpr ⟨ha_comp, tendsto_of_s2a_bound hb_tend hbound⟩,
    isComputableApprox_iff.mpr ⟨hb_comp, hb_tend⟩,
    lt_of_lt_of_le zero_lt_one (le_max_right c 1), hbound⟩

/-- Solovay reducibility implies S2a-reducibility for left-computable reals. -/
theorem solovayRed_imp_isS2aReducible {α β : ℝ}
    (hβ : IsLeftComputableReal β) (hred : SolovayRed α β) :
    IsS2aReducible α β :=
  let ⟨_, hc⟩ := solovayRed_iff.mp hred
  solovayRedWithConst_imp_isS2aReducible hβ hc

end S2aDefinitions

/-! ### Kumabe–Miyabe–Suzuki characterization of S2a-reducibility -/

section KumabeMiyabeSuzuki

/-- A pair $(f, h)$ of real functions witnesses $\alpha \le_{\mathrm{S}}^{\mathrm{2a}} \beta$ in
the sense of Kumabe, Miyabe, and Suzuki if $f$ and $h$ are Lipschitz, $f$ is uniformly
left-computable on $\mathbb{R}$, $h$ is uniformly right-computable on $\mathbb{R}$,
$f(x) \le h(x)$ for all $x \in \mathbb{R}$, and $f(\beta) = h(\beta) = \alpha$. -/
def IsS2aLipschitzWitness (α β : ℝ) (f h : ℝ → ℝ) : Prop :=
  (∃ K : NNReal, LipschitzWith K f) ∧
  (∃ K : NNReal, LipschitzWith K h) ∧
  IsLeftComputableOn f Set.univ ∧
  IsRightComputableOn h Set.univ ∧
  (∀ x : ℝ, f x ≤ h x) ∧
  f β = α ∧
  h β = α

/-- Definitional equality for `IsS2aLipschitzWitness`. -/
theorem isS2aLipschitzWitness_def (α β : ℝ) (f h : ℝ → ℝ) :
    IsS2aLipschitzWitness α β f h =
      ((∃ K : NNReal, LipschitzWith K f) ∧
        (∃ K : NNReal, LipschitzWith K h) ∧
        IsLeftComputableOn f Set.univ ∧
        IsRightComputableOn h Set.univ ∧
        (∀ x : ℝ, f x ≤ h x) ∧
        f β = α ∧
        h β = α) := by rfl

/-- Unfolding equivalence for `IsS2aLipschitzWitness`. -/
@[simp, grind =]
theorem isS2aLipschitzWitness_iff {α β : ℝ} {f h : ℝ → ℝ} :
    IsS2aLipschitzWitness α β f h ↔
      (∃ K : NNReal, LipschitzWith K f) ∧
      (∃ K : NNReal, LipschitzWith K h) ∧
      IsLeftComputableOn f Set.univ ∧
      IsRightComputableOn h Set.univ ∧
      (∀ x : ℝ, f x ≤ h x) ∧
      f β = α ∧
      h β = α := Iff.rfl

private def encodeRatQ (q : ℚ) : ℕ := @Encodable.encode ℚ Primcodable.toEncodable q

private lemma ofNat_encodeRatQ (q : ℚ) : Denumerable.ofNat ℚ (encodeRatQ q) = q :=
  Denumerable.ofNat_encode q

private lemma computable_ratMax : Computable₂ (Max.max : ℚ → ℚ → ℚ) := by
  classical
  exact Computable₂.mk <| (Computable.cond computablePred_rat_le.decide
    Computable.snd Computable.fst).of_eq fun p ↦ by
    by_cases h : p.1 ≤ p.2 <;> simp [h, le_of_not_ge]

private lemma computable_ratMin : Computable₂ (Min.min : ℚ → ℚ → ℚ) := by
  classical
  exact Computable₂.mk <| (Computable.cond computablePred_rat_le.decide
    Computable.fst Computable.snd).of_eq fun p ↦ by
    by_cases h : p.1 ≤ p.2 <;> simp [h, le_of_not_ge]

private def coneRadiusRat (b : ℕ → ℚ) (C : ℚ) (n : ℕ) (q : ℚ) : ℚ :=
  C * (|q - b n| + (2 : ℚ)⁻¹ ^ n)

private noncomputable def coneRadius (b : ℕ → ℚ) (C : ℚ) (n : ℕ) (x : ℝ) : ℝ :=
  (C : ℝ) * (|x - (b n : ℝ)| + (2 : ℝ)⁻¹ ^ n)

private lemma coneRadiusRat_cast (b : ℕ → ℚ) (C : ℚ) (n : ℕ) (q : ℚ) :
    (coneRadiusRat b C n q : ℝ) = coneRadius b C n (q : ℝ) := by
  simp [coneRadiusRat, coneRadius]

private lemma computable_coneRadiusRat {b : ℕ → ℚ} (hb : Computable b) (C : ℚ) :
    Computable₂ (coneRadiusRat b C) :=
  (computable_rat_mul.comp (Computable.const C)
    (computable_rat_add.comp
      (computable_rat_abs.comp (computable_rat_sub.comp Computable.snd (hb.comp Computable.fst)))
      (computable_rat_pow.comp (Computable.const (2⁻¹ : ℚ)) Computable.fst))).to₂

private lemma lipschitzWith_coneRadius (b : ℕ → ℚ) {C : ℚ} (hC : 0 ≤ (C : ℝ)) (n : ℕ) :
    LipschitzWith ⟨(C : ℝ), hC⟩ (coneRadius b C n) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [coneRadius, Real.dist_eq]
  have habs : |(|x - (b n : ℝ)| - |y - (b n : ℝ)|)| ≤ |x - y| :=
    abs_sub_le_iff.mpr
      ⟨by simpa [sub_sub_sub_cancel_right] using
          abs_sub_abs_le_abs_sub (x - (b n : ℝ)) (y - (b n : ℝ)),
       by simpa [sub_sub_sub_cancel_right, abs_sub_comm] using
          abs_sub_abs_le_abs_sub (y - (b n : ℝ)) (x - (b n : ℝ))⟩
  have hdiff : (C : ℝ) * (|x - (b n : ℝ)| + (2 : ℝ)⁻¹ ^ n) -
      (C : ℝ) * (|y - (b n : ℝ)| + (2 : ℝ)⁻¹ ^ n) =
      (C : ℝ) * (|x - (b n : ℝ)| - |y - (b n : ℝ)|) := by ring
  rw [hdiff, abs_mul, abs_of_nonneg hC]
  exact mul_le_mul_of_nonneg_left habs hC

private def envStepRat (a b : ℕ → ℚ) (C : ℚ) : ℕ → ℚ → ℚ × ℚ
  | 0, q =>
    (a 0 - coneRadiusRat b C 0 q,
      Max.max (a 0 - coneRadiusRat b C 0 q) (a 0 + coneRadiusRat b C 0 q))
  | n + 1, q =>
    let prev := envStepRat a b C n q
    let fNext := Min.min prev.2 (Max.max prev.1 (a (n + 1) - coneRadiusRat b C (n + 1) q))
    let hNext := Max.max fNext (Min.min prev.2 (a (n + 1) + coneRadiusRat b C (n + 1) q))
    (fNext, hNext)

private noncomputable def envStep (a b : ℕ → ℚ) (C : ℚ) : ℕ → ℝ → ℝ × ℝ
  | 0, x =>
    ((a 0 : ℝ) - coneRadius b C 0 x,
      Max.max ((a 0 : ℝ) - coneRadius b C 0 x) ((a 0 : ℝ) + coneRadius b C 0 x))
  | n + 1, x =>
    let prev := envStep a b C n x
    let fNext := Min.min prev.2 (Max.max prev.1 ((a (n + 1) : ℝ) - coneRadius b C (n + 1) x))
    let hNext := Max.max fNext (Min.min prev.2 ((a (n + 1) : ℝ) + coneRadius b C (n + 1) x))
    (fNext, hNext)

private lemma envStepRat_cast (a b : ℕ → ℚ) (C : ℚ) (n : ℕ) (q : ℚ) :
    ((envStepRat a b C n q).1 : ℝ) = (envStep a b C n (q : ℝ)).1 ∧
      ((envStepRat a b C n q).2 : ℝ) = (envStep a b C n (q : ℝ)).2 := by
  induction n with
  | zero => simp [envStepRat, envStep, coneRadiusRat_cast]
  | succ n ih =>
    simp only [envStepRat, envStep, Rat.cast_min, Rat.cast_max, Rat.cast_sub, Rat.cast_add,
      ih.1, ih.2, coneRadiusRat_cast, and_self]

private def envStepCode (a b : ℕ → ℚ) (C : ℚ) : ℕ → ℚ → ℕ
  | 0, q => Nat.pair (encodeRatQ (a 0 - coneRadiusRat b C 0 q))
      (encodeRatQ (Max.max (a 0 - coneRadiusRat b C 0 q) (a 0 + coneRadiusRat b C 0 q)))
  | n + 1, q =>
    let prev1 := Denumerable.ofNat ℚ (envStepCode a b C n q).unpair.1
    let prev2 := Denumerable.ofNat ℚ (envStepCode a b C n q).unpair.2
    let fNext := Min.min prev2 (Max.max prev1 (a (n + 1) - coneRadiusRat b C (n + 1) q))
    let hNext := Max.max fNext (Min.min prev2 (a (n + 1) + coneRadiusRat b C (n + 1) q))
    Nat.pair (encodeRatQ fNext) (encodeRatQ hNext)

private def envStepCodeAux (a b : ℕ → ℚ) (C : ℚ) (p : (ℕ × ℚ) × (ℕ × ℕ)) : ℕ :=
  let prev1 := Denumerable.ofNat ℚ p.2.2.unpair.1
  let prev2 := Denumerable.ofNat ℚ p.2.2.unpair.2
  let fNext := Min.min prev2 (Max.max prev1 (a (p.2.1 + 1) - coneRadiusRat b C (p.2.1 + 1) p.1.2))
  let hNext := Max.max fNext (Min.min prev2 (a (p.2.1 + 1) + coneRadiusRat b C (p.2.1 + 1) p.1.2))
  Nat.pair (encodeRatQ fNext) (encodeRatQ hNext)

private lemma envStepCode_eq (a b : ℕ → ℚ) (C : ℚ) (n : ℕ) (q : ℚ) :
    envStepCode a b C n q =
      Nat.pair (encodeRatQ (envStepRat a b C n q).1) (encodeRatQ (envStepRat a b C n q).2) :=
  by
  induction n with
  | zero => rfl
  | succ n ih => simp only [envStepCode, ih, Nat.unpair_pair, ofNat_encodeRatQ, envStepRat]

private lemma computable_envStepRat {a b : ℕ → ℚ} (ha : Computable a) (hb : Computable b)
    (C : ℚ) : Computable₂ (envStepRat a b C) := by
  have hrad := computable_coneRadiusRat hb C
  have hlow := (computable_rat_sub.comp (ha.comp Computable.fst) hrad).to₂
  have hhigh := (computable_rat_add.comp (ha.comp Computable.fst) hrad).to₂
  have hbase : Computable fun q : ℚ ↦ envStepCode a b C 0 q :=
    Primrec₂.natPair.to_comp.comp
      (Computable.encode.comp (hlow.comp (Computable.const 0) Computable.id))
      (Computable.encode.comp (computable_ratMax.comp
        (hlow.comp (Computable.const 0) Computable.id)
        (hhigh.comp (Computable.const 0) Computable.id)))
  have hstep : Computable (envStepCodeAux a b C) := by
    have hq : Computable fun p : (ℕ × ℚ) × (ℕ × ℕ) ↦ p.1.2 :=
      Computable.snd.comp Computable.fst
    have hn1 : Computable fun p : (ℕ × ℚ) × (ℕ × ℕ) ↦ p.2.1 + 1 :=
      Computable.succ.comp (Computable.fst.comp Computable.snd)
    have hp1 : Computable fun p : (ℕ × ℚ) × (ℕ × ℕ) ↦ Denumerable.ofNat ℚ p.2.2.unpair.1 :=
      (Computable.ofNat ℚ).comp
        (Computable.fst.comp (Computable.unpair.comp (Computable.snd.comp Computable.snd)))
    have hp2 : Computable fun p : (ℕ × ℚ) × (ℕ × ℕ) ↦ Denumerable.ofNat ℚ p.2.2.unpair.2 :=
      (Computable.ofNat ℚ).comp
        (Computable.snd.comp (Computable.unpair.comp (Computable.snd.comp Computable.snd)))
    have hfNext := computable_ratMin.comp hp2 (computable_ratMax.comp hp1 (hlow.comp hn1 hq))
    have hhNext := computable_ratMax.comp hfNext (computable_ratMin.comp hp2 (hhigh.comp hn1 hq))
    exact Primrec₂.natPair.to_comp.comp
      (Computable.encode.comp hfNext) (Computable.encode.comp hhNext)
  have hcode : Computable fun p : ℕ × ℚ ↦ envStepCode a b C p.1 p.2 :=
    (Computable.nat_rec Computable.fst (hbase.comp Computable.snd) hstep.to₂).of_eq fun ⟨n, q⟩ ↦ by
      induction n with
      | zero => rfl
      | succ n ih => exact congrArg (fun prev ↦ envStepCodeAux a b C ((n + 1, q), (n, prev))) ih
  exact Computable₂.mk <|
    (((Computable.ofNat ℚ).comp (Computable.fst.comp (Computable.unpair.comp hcode))).pair
      ((Computable.ofNat ℚ).comp (Computable.snd.comp (Computable.unpair.comp hcode)))).of_eq
      fun p ↦ by rw [envStepCode_eq, Nat.unpair_pair, ofNat_encodeRatQ, ofNat_encodeRatQ]

private lemma envStep_fst_le_snd (a b : ℕ → ℚ) (C : ℚ) (n : ℕ) (x : ℝ) :
    (envStep a b C n x).1 ≤ (envStep a b C n x).2 := by
  cases n <;> exact le_max_left _ _

private lemma envStep_fst_mono (a b : ℕ → ℚ) (C : ℚ) (x : ℝ) :
    Monotone fun n ↦ (envStep a b C n x).1 :=
  monotone_nat_of_le_succ fun n ↦ le_min (envStep_fst_le_snd a b C n x) (le_max_left _ _)

private lemma envStep_snd_anti (a b : ℕ → ℚ) (C : ℚ) (x : ℝ) :
    Antitone fun n ↦ (envStep a b C n x).2 :=
  antitone_nat_of_succ_le fun _ ↦ max_le (min_le_left _ _) (min_le_left _ _)

private lemma envStep_at_target (a b : ℕ → ℚ) (C : ℚ) {α β : ℝ}
    (hcone : ∀ n : ℕ, (a n : ℝ) - coneRadius b C n β ≤ α ∧ α ≤ (a n : ℝ) + coneRadius b C n β)
    (n : ℕ) :
    (a n : ℝ) - coneRadius b C n β ≤ (envStep a b C n β).1 ∧
      (envStep a b C n β).1 ≤ α ∧
      α ≤ (envStep a b C n β).2 ∧
      (envStep a b C n β).2 ≤ (a n : ℝ) + coneRadius b C n β := by
  induction n with
  | zero =>
    obtain ⟨hL, hH⟩ := hcone 0
    exact ⟨le_rfl, hL, le_max_of_le_right hH, max_le (hL.trans hH) le_rfl⟩
  | succ n ih =>
    obtain ⟨_, ih_f_le, ih_le_h, _⟩ := ih
    obtain ⟨hL, hH⟩ := hcone (n + 1)
    dsimp only [envStep]
    have hf_ge := le_min (hL.trans ih_le_h) (le_max_right (envStep a b C n β).1 _)
    have hf_le := (min_le_right (envStep a b C n β).2 _).trans (max_le ih_f_le hL)
    exact ⟨hf_ge, hf_le, le_max_of_le_right (le_min ih_le_h hH),
      max_le (hf_le.trans hH) (min_le_right _ _)⟩

private lemma lipschitzWith_envStep (a b : ℕ → ℚ) {C : ℚ} (hC : 0 ≤ (C : ℝ)) (n : ℕ) :
    LipschitzWith ⟨(C : ℝ), hC⟩ (fun x ↦ (envStep a b C n x).1) ∧
      LipschitzWith ⟨(C : ℝ), hC⟩ (fun x ↦ (envStep a b C n x).2) := by
  have hlow : ∀ k, LipschitzWith ⟨(C : ℝ), hC⟩ (fun x ↦ (a k : ℝ) - coneRadius b C k x) :=
    fun k ↦ ((LipschitzWith.const ((a k : ℝ))).sub (lipschitzWith_coneRadius b hC k)).weaken
      (zero_add _).le
  have hhigh : ∀ k, LipschitzWith ⟨(C : ℝ), hC⟩ (fun x ↦ (a k : ℝ) + coneRadius b C k x) :=
    fun k ↦ ((LipschitzWith.const ((a k : ℝ))).add (lipschitzWith_coneRadius b hC k)).weaken
      (zero_add _).le
  induction n with
  | zero =>
    exact ⟨hlow 0, ((hlow 0).max (hhigh 0)).weaken (max_self _).le⟩
  | succ n ih =>
    have hf := (ih.2.min (ih.1.max (hlow (n + 1)))).weaken (max_le le_rfl (max_le le_rfl le_rfl))
    have hh := (hf.max (ih.2.min (hhigh (n + 1)))).weaken (max_le le_rfl (max_le le_rfl le_rfl))
    exact ⟨hf, hh⟩

private def ratRunningMaxWord (gRat : ℕ → ℚ → ℚ) (C : ℚ) (w : List ℕ) : ℕ → ℚ
  | 0 => gRat 0 (Denumerable.ofNat ℚ (w.getD 0 0)) - C
  | n + 1 =>
    Max.max (ratRunningMaxWord gRat C w n)
      (gRat (n + 1) (Denumerable.ofNat ℚ (w.getD (n + 1) 0)) - C * (2 : ℚ)⁻¹ ^ (n + 1))

private lemma computable_ratRunningMaxWord {gRat : ℕ → ℚ → ℚ} (hg : Computable₂ gRat)
    (C : ℚ) : Computable₂ (ratRunningMaxWord gRat C) := by
  have hterm : Computable₂ fun (w : List ℕ) (k : ℕ) ↦
      gRat k (Denumerable.ofNat ℚ (w.getD k 0)) - C * (2 : ℚ)⁻¹ ^ k :=
    (computable_rat_sub.comp
      (hg.comp Computable.snd ((Computable.ofNat ℚ).comp
        ((Primrec.list_getD (0 : ℕ)).to_comp.comp Computable.fst Computable.snd)))
      (computable_rat_mul.comp (Computable.const C)
        (computable_rat_pow.comp (Computable.const (2⁻¹ : ℚ)) Computable.snd))).to₂
  have hbase : Computable fun w : List ℕ ↦ ratRunningMaxWord gRat C w 0 :=
    computable_rat_sub.comp
      (hg.comp (Computable.const 0) ((Computable.ofNat ℚ).comp
        ((Primrec.list_getD (0 : ℕ)).to_comp.comp Computable.id (Computable.const 0))))
      (Computable.const C)
  have hstep : Computable fun p : (List ℕ × ℕ) × (ℕ × ℚ) ↦
      Max.max p.2.2 (gRat (p.2.1 + 1) (Denumerable.ofNat ℚ (p.1.1.getD (p.2.1 + 1) 0)) -
        C * (2 : ℚ)⁻¹ ^ (p.2.1 + 1)) :=
    computable_ratMax.comp (Computable.snd.comp Computable.snd)
      (hterm.comp (Computable.fst.comp Computable.fst)
        (Computable.succ.comp (Computable.fst.comp Computable.snd)))
  exact Computable₂.mk <|
    (Computable.nat_rec Computable.snd (hbase.comp Computable.fst) hstep.to₂).of_eq fun ⟨w, n⟩ ↦ by
      induction n with
      | zero => rfl
      | succ n ih => exact congrArg (Max.max · _) ih

private lemma ratRunningMaxWord_prefix_eq {gRat : ℕ → ℚ → ℚ} {C : ℚ}
    {u v : List ℕ} {n : ℕ} (huv : u <+: v) (hle : n + 1 ≤ u.length) :
    ratRunningMaxWord gRat C v n = ratRunningMaxWord gRat C u n := by
  have hvlen := huv.length_le
  induction n with
  | zero =>
    have hv0 : 0 < v.length := by omega
    have hu0 : 0 < u.length := by omega
    simp only [ratRunningMaxWord, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hv0, List.getElem?_eq_getElem hu0, Option.getD_some,
      huv.getElem hu0]
  | succ n ih =>
    have hvn : n + 1 < v.length := by omega
    have hun : n + 1 < u.length := by omega
    simp only [ratRunningMaxWord, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hvn, List.getElem?_eq_getElem hun, Option.getD_some,
      huv.getElem hun, ih (by omega)]

private def ratRunningMaxStream (gRat : ℕ → ℚ → ℚ) (C : ℚ) (p : ℕ → ℕ) : ℕ → ℚ
  | 0 => gRat 0 (Denumerable.ofNat ℚ (p 0)) - C
  | n + 1 =>
    Max.max (ratRunningMaxStream gRat C p n)
      (gRat (n + 1) (Denumerable.ofNat ℚ (p (n + 1))) - C * (2 : ℚ)⁻¹ ^ (n + 1))

private lemma ratRunningMaxWord_prefixWord (gRat : ℕ → ℚ → ℚ) (C : ℚ)
    (p : ℕ → ℕ) (n : ℕ) :
    ratRunningMaxWord gRat C (prefixWord p (n + 1)) n = ratRunningMaxStream gRat C p n := by
  induction n with
  | zero =>
    simp only [ratRunningMaxWord, ratRunningMaxStream]
    rw [getD_prefixWord p Nat.zero_lt_one 0]
  | succ n ih =>
    have hpref : prefixWord p (n + 1) <+: prefixWord p (n + 2) :=
      prefixWord_isPrefix_iff.mpr (Nat.le_succ _)
    simp only [ratRunningMaxWord, ratRunningMaxStream]
    rw [ratRunningMaxWord_prefix_eq hpref (by simp), ih,
      getD_prefixWord p (Nat.lt_succ_self (n + 1)) 0]

private lemma isLeftComputableOn_iSup_of_lipschitz_rat
    {gSeq : ℕ → ℝ → ℝ} {gRat : ℕ → ℚ → ℚ} {C : ℚ} (hC : 0 ≤ (C : ℝ))
    (hg_comp : Computable₂ gRat)
    (hg_cast : ∀ n q, (gRat n q : ℝ) = gSeq n (q : ℝ))
    (hg_mono : ∀ x, Monotone fun n ↦ gSeq n x)
    (hg_bdd : ∀ x, BddAbove (Set.range fun n ↦ gSeq n x))
    (hg_lip : ∀ n, LipschitzWith ⟨(C : ℝ), hC⟩ (gSeq n)) :
    IsLeftComputableOn (fun x ↦ ⨆ n : ℕ, gSeq n x) Set.univ := by
  rw [isLeftComputableOn_iff_isComputableMap]
  let Φ : (ℕ → ℕ) → (ℕ → ℕ) := fun p n ↦ encodeRatQ (ratRunningMaxStream gRat C p n)
  have hF : IsType2Computable (fun p : ℕ → ℕ ↦ Part.some (Φ p)) :=
    IsType2Computable.of_req_out (req := fun _ n ↦ n + 1)
      (out := fun w n ↦ encodeRatQ (ratRunningMaxWord gRat C w n))
      (Computable.succ.comp Computable.snd).to₂
      (Computable.encode.comp (computable_ratRunningMaxWord hg_comp C)).to₂
      (fun _ _ _ _ _ ↦ rfl)
      (fun _ _ _ huv hle ↦ congrArg encodeRatQ (ratRunningMaxWord_prefix_eq huv hle))
      (fun p n ↦ ⟨n + 1, le_rfl, congrArg encodeRatQ (ratRunningMaxWord_prefixWord gRat C p n)⟩)
  refine isComputableMap_iff.mpr ⟨fun p ↦ Part.some (Φ p), hF,
    isRealizer_lift_iff.mpr fun p x hxp ↦ ?_⟩
  have hxp' : x.1 ∈ cauchyRepReal p := Representation.mem_subtype_iff.mp hxp
  refine ⟨Φ p, Part.mem_some _, mem_ascendingRealRep_iff.mpr ?_⟩
  simp only [Φ, ofNat_encodeRatQ]
  have hraw_bounds : ∀ k : ℕ,
      gSeq k x.1 - 2 * (C : ℝ) * (2 : ℝ)⁻¹ ^ k ≤
        (gRat k (Denumerable.ofNat ℚ (p k)) : ℝ) - (C : ℝ) * (2 : ℝ)⁻¹ ^ k ∧
      (gRat k (Denumerable.ofNat ℚ (p k)) : ℝ) - (C : ℝ) * (2 : ℝ)⁻¹ ^ k ≤
        ⨆ n : ℕ, gSeq n x.1 := by
    intro k
    have hdist : |(Denumerable.ofNat ℚ (p k) : ℝ) - x.1| ≤ (2 : ℝ)⁻¹ ^ k := by
      have h1 := abs_sub_ofNat_le_of_mem_cauchyRepReal hxp' k
      rwa [abs_sub_comm, zpow_neg, zpow_natCast, ← inv_pow] at h1
    have hlip : |gSeq k (Denumerable.ofNat ℚ (p k)) - gSeq k x.1| ≤ (C : ℝ) * (2 : ℝ)⁻¹ ^ k := by
      have h2 := (hg_lip k).dist_le_mul (Denumerable.ofNat ℚ (p k) : ℝ) x.1
      rw [Real.dist_eq, Real.dist_eq] at h2
      change |gSeq k (Denumerable.ofNat ℚ (p k)) - gSeq k x.1| ≤
        (C : ℝ) * |(Denumerable.ofNat ℚ (p k) : ℝ) - x.1| at h2
      exact h2.trans (mul_le_mul_of_nonneg_left hdist hC)
    have hdiff := abs_le.mp hlip
    rw [hg_cast k (Denumerable.ofNat ℚ (p k))]
    exact ⟨by linarith, (by linarith : gSeq k (Denumerable.ofNat ℚ (p k)) -
      (C : ℝ) * (2 : ℝ)⁻¹ ^ k ≤ gSeq k x.1).trans (le_ciSup (hg_bdd x.1) k)⟩
  have hstream_le : ∀ n : ℕ, (ratRunningMaxStream gRat C p n : ℝ) ≤ ⨆ k : ℕ, gSeq k x.1 := by
    intro n; induction n with
    | zero => simpa [ratRunningMaxStream] using (hraw_bounds 0).2
    | succ n ih =>
      simp only [ratRunningMaxStream, Rat.cast_max, Rat.cast_sub, Rat.cast_mul,
        Rat.cast_pow, Rat.cast_inv, Rat.cast_ofNat]
      exact max_le ih (hraw_bounds (n + 1)).2
  have hraw_le_stream : ∀ n : ℕ,
      (gRat n (Denumerable.ofNat ℚ (p n)) : ℝ) - (C : ℝ) * (2 : ℝ)⁻¹ ^ n ≤
        (ratRunningMaxStream gRat C p n : ℝ) := by
    intro n; cases n with
    | zero => simp [ratRunningMaxStream]
    | succ n =>
      simp only [ratRunningMaxStream, Rat.cast_max, Rat.cast_sub, Rat.cast_mul,
        Rat.cast_pow, Rat.cast_inv, Rat.cast_ofNat]
      exact le_max_right _ _
  have hlow_tend : Filter.Tendsto
      (fun n : ℕ ↦ gSeq n x.1 - 2 * (C : ℝ) * (2 : ℝ)⁻¹ ^ n)
      Filter.atTop (nhds (⨆ k : ℕ, gSeq k x.1)) := by
    have hsup := tendsto_atTop_ciSup (hg_mono x.1) (hg_bdd x.1)
    have hpow : Filter.Tendsto (fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
    simpa using hsup.sub (hpow.const_mul (2 * (C : ℝ)))
  exact ⟨monotone_nat_of_le_succ fun _ ↦ le_max_left _ _,
    tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_tend tendsto_const_nhds
      (fun n ↦ (hraw_bounds n).1.trans (hraw_le_stream n)) hstream_le⟩

private lemma exists_lipschitz_of_isS2aReducible {α β : ℝ} (hred : IsS2aReducible α β) :
    ∃ f h : ℝ → ℝ, IsS2aLipschitzWitness α β f h := by
  obtain ⟨a, b, c, ha, hb, hc_pos, hbound⟩ := isS2aReducible_iff_exists_pos.mp hred
  obtain ⟨ha_comp, ha_tend⟩ := isComputableApprox_iff.mp ha
  obtain ⟨hb_comp, hb_tend⟩ := isComputableApprox_iff.mp hb
  let C : ℚ := (Nat.ceil c : ℚ)
  have hC_ge_one : (1 : ℝ) ≤ (C : ℝ) := by
    simp only [C, Rat.cast_natCast]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hc_pos).ne'
  have hC_pos : 0 < (C : ℝ) := lt_of_lt_of_le zero_lt_one hC_ge_one
  have hc_le_C : c ≤ (C : ℝ) := Nat.le_ceil c
  have hcone : ∀ n : ℕ,
      (a n : ℝ) - coneRadius b C n β ≤ α ∧ α ≤ (a n : ℝ) + coneRadius b C n β := by
    intro n
    have hnonneg : 0 ≤ |β - (b n : ℝ)| + (2 : ℝ)⁻¹ ^ n := by
      linarith [abs_nonneg (β - (b n : ℝ)), pow_pos (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹) n]
    obtain ⟨h1, h2⟩ := abs_le.mp ((hbound n).trans (mul_le_mul_of_nonneg_right hc_le_C hnonneg))
    exact ⟨by dsimp only [coneRadius]; linarith, by dsimp only [coneRadius]; linarith⟩
  let f : ℝ → ℝ := fun x ↦ ⨆ n : ℕ, (envStep a b C n x).1
  let h : ℝ → ℝ := fun x ↦ ⨅ n : ℕ, (envStep a b C n x).2
  have hf_bdd : ∀ x : ℝ, BddAbove (Set.range fun n ↦ (envStep a b C n x).1) := fun x ↦
    ⟨(envStep a b C 0 x).2, by
      rintro _ ⟨n, rfl⟩
      exact (envStep_fst_le_snd a b C n x).trans (envStep_snd_anti a b C x (Nat.zero_le n))⟩
  have hh_bdd : ∀ x : ℝ, BddBelow (Set.range fun n ↦ (envStep a b C n x).2) := fun x ↦
    ⟨(envStep a b C 0 x).1, by
      rintro _ ⟨n, rfl⟩
      exact (envStep_fst_mono a b C x (Nat.zero_le n)).trans (envStep_fst_le_snd a b C n x)⟩
  let K : NNReal := ⟨(C : ℝ), hC_pos.le⟩
  have hf_lip : LipschitzWith K f := LipschitzWith.of_dist_le_mul fun x y ↦
    le_of_tendsto ((tendsto_atTop_ciSup (envStep_fst_mono a b C x) (hf_bdd x)).dist
      (tendsto_atTop_ciSup (envStep_fst_mono a b C y) (hf_bdd y)))
      (Filter.Eventually.of_forall fun n ↦
        (lipschitzWith_envStep a b hC_pos.le n).1.dist_le_mul x y)
  have hh_lip : LipschitzWith K h := LipschitzWith.of_dist_le_mul fun x y ↦
    le_of_tendsto ((tendsto_atTop_ciInf (envStep_snd_anti a b C x) (hh_bdd x)).dist
      (tendsto_atTop_ciInf (envStep_snd_anti a b C y) (hh_bdd y)))
      (Filter.Eventually.of_forall fun n ↦
        (lipschitzWith_envStep a b hC_pos.le n).2.dist_le_mul x y)
  have hf_lc : IsLeftComputableOn f Set.univ :=
    isLeftComputableOn_iSup_of_lipschitz_rat hC_pos.le
      (Computable.fst.comp
        ((computable_envStepRat ha_comp hb_comp C).comp Computable.fst Computable.snd)).to₂
      (fun n q ↦ (envStepRat_cast a b C n q).1)
      (envStep_fst_mono a b C) hf_bdd (fun n ↦ (lipschitzWith_envStep a b hC_pos.le n).1)
  have hh_neg_bdd : ∀ x : ℝ, BddAbove (Set.range fun n ↦ -(envStep a b C n x).2) := fun x ↦
    ⟨-(envStep a b C 0 x).1, by
      rintro _ ⟨n, rfl⟩
      exact neg_le_neg ((envStep_fst_mono a b C x (Nat.zero_le n)).trans
        (envStep_fst_le_snd a b C n x))⟩
  have hh_neg_eq : (fun x ↦ -h x) = fun x ↦ ⨆ n : ℕ, -(envStep a b C n x).2 := by
    funext x
    refine le_antisymm ?_ (ciSup_le fun n ↦ neg_le_neg (ciInf_le (hh_bdd x) n))
    rw [neg_le]; refine le_ciInf fun n ↦ ?_; rw [neg_le]; exact le_ciSup (hh_neg_bdd x) n
  have hh_rc : IsRightComputableOn h Set.univ := by
    rw [isRightComputableOn_iff, hh_neg_eq]
    exact isLeftComputableOn_iSup_of_lipschitz_rat hC_pos.le
      (computable_rat_neg.comp (Computable.snd.comp
        ((computable_envStepRat ha_comp hb_comp C).comp Computable.fst Computable.snd))).to₂
      (fun n q ↦ by simp [(envStepRat_cast a b C n q).2])
      (fun x _ _ hmn ↦ neg_le_neg (envStep_snd_anti a b C x hmn))
      hh_neg_bdd (fun n ↦ (lipschitzWith_envStep a b hC_pos.le n).2.neg)
  have hrad_tend : Filter.Tendsto (fun n : ℕ ↦ coneRadius b C n β) Filter.atTop (nhds 0) := by
    have hdiff : Filter.Tendsto (fun n : ℕ ↦ |β - (b n : ℝ)|) Filter.atTop (nhds 0) := by
      simpa [Real.norm_eq_abs, abs_sub_comm] using tendsto_iff_norm_sub_tendsto_zero.mp hb_tend
    have hpow : Filter.Tendsto (fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
    simpa [coneRadius] using (hdiff.add hpow).const_mul (C : ℝ)
  exact ⟨f, h, ⟨K, hf_lip⟩, ⟨K, hh_lip⟩, hf_lc, hh_rc,
    fun x ↦ le_of_tendsto_of_tendsto
      (tendsto_atTop_ciSup (envStep_fst_mono a b C x) (hf_bdd x))
      (tendsto_atTop_ciInf (envStep_snd_anti a b C x) (hh_bdd x))
      (Filter.Eventually.of_forall fun n ↦ envStep_fst_le_snd a b C n x),
    tendsto_nhds_unique (tendsto_atTop_ciSup (envStep_fst_mono a b C β) (hf_bdd β))
      (tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa using ha_tend.sub hrad_tend) tendsto_const_nhds
        (fun n ↦ (envStep_at_target a b C hcone n).1)
        (fun n ↦ (envStep_at_target a b C hcone n).2.1)),
    tendsto_nhds_unique (tendsto_atTop_ciInf (envStep_snd_anti a b C β) (hh_bdd β))
      (tendsto_of_tendsto_of_tendsto_of_le_of_le
        tendsto_const_nhds (by simpa using ha_tend.add hrad_tend)
        (fun n ↦ (envStep_at_target a b C hcone n).2.2.1)
        (fun n ↦ (envStep_at_target a b C hcone n).2.2.2))⟩

private lemma exists_computable_monotone_approx_along {g : ℝ → ℝ} {b₀ : ℕ → ℚ}
    (hg : IsLeftComputableOn g Set.univ) (hb₀ : Computable b₀) :
    ∃ u : ℕ → ℕ → ℚ, Computable₂ u ∧
      (∀ s m : ℕ, (u s m : ℝ) ≤ g (b₀ s)) ∧
      (∀ s : ℕ, Filter.Tendsto (fun m ↦ (u s m : ℝ)) Filter.atTop (nhds (g (b₀ s)))) := by
  have hb₀_map : IsComputableMap Representation.natRep (cauchyRepReal.subtype (· ∈ Set.univ))
      ((fun s : ℕ ↦ (⟨(b₀ s : ℝ), trivial⟩ : (Set.univ : Set ℝ))) :
        ℕ →. (Set.univ : Set ℝ)) := by
    have hb₀_real : IsComputableMap Representation.natRep cauchyRepReal
        ((fun s : ℕ ↦ (b₀ s : ℝ)) : ℕ →. ℝ) :=
      (isComputableMap_nat_cauchyRepReal_iff (seq := fun s : ℕ ↦ (b₀ s : ℝ))).mpr
        ⟨fun s _ ↦ b₀ s, (hb₀.comp Computable.fst).to₂, fun _ _ ↦ by simp⟩
    obtain ⟨ψ₀, hψ₀, hmem₀⟩ := (isComputableMap_natRep_iff (δY := cauchyRepReal)).mp hb₀_real
    exact (isComputableMap_natRep_iff (δY := cauchyRepReal.subtype (· ∈ Set.univ))).mpr
      ⟨ψ₀, hψ₀, fun s ↦ Representation.mem_subtype_iff.mpr (hmem₀ s)⟩
  obtain ⟨ψ, hψ, hmem⟩ := (isComputableMap_natRep_iff (δY := ascendingRealRep)).mp
    ((isLeftComputableOn_iff_isComputableMap.mp hg).comp_total hb₀_map)
  refine ⟨fun s m ↦ Denumerable.ofNat ℚ (ψ s m), ((Computable.ofNat ℚ).comp hψ).to₂,
    fun s m ↦ (Monotone.comp (g := (Rat.cast : ℚ → ℝ)) (fun _ _ h ↦ Rat.cast_le.mpr h)
      (mem_ascendingRealRep_iff.mp (hmem s)).1).ge_of_tendsto
      (mem_ascendingRealRep_iff.mp (hmem s)).2 m,
    fun s ↦ (mem_ascendingRealRep_iff.mp (hmem s)).2⟩

private lemma isS2aReducible_of_exists_lipschitz {α β : ℝ}
    (hβ : IsComputablyApproximableReal β) {f h : ℝ → ℝ}
    (hw : IsS2aLipschitzWitness α β f h) : IsS2aReducible α β := by
  obtain ⟨⟨Kf, hKf⟩, ⟨Kh, hKh⟩, hf_lc, hh_rc, hf_le_h, hfβ, hhβ⟩ :=
    isS2aLipschitzWitness_iff.mp hw
  obtain ⟨b₀, hb₀⟩ := isComputablyApproximableReal_iff_exists_isComputableApprox.mp hβ
  obtain ⟨hb₀_comp, hb₀_tend⟩ := isComputableApprox_iff.mp hb₀
  let L : ℚ := (Nat.ceil (Max.max (1 : ℝ) (Max.max (Kf : ℝ) (Kh : ℝ))) : ℚ)
  have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by
    simp only [L, Rat.cast_natCast]
    exact_mod_cast (le_max_left (1 : ℝ) _).trans (Nat.le_ceil _)
  have hL_pos : 0 < (L : ℝ) := lt_of_lt_of_le zero_lt_one hL_ge1
  have hKf_le : (Kf : ℝ) ≤ (L : ℝ) := by
    simp only [L, Rat.cast_natCast]
    exact ((le_max_left _ _).trans (le_max_right (1 : ℝ) _)).trans (Nat.le_ceil _)
  have hKh_le : (Kh : ℝ) ≤ (L : ℝ) := by
    simp only [L, Rat.cast_natCast]
    exact ((le_max_right _ _).trans (le_max_right (1 : ℝ) _)).trans (Nat.le_ceil _)
  have hf_lip : ∀ x y : ℝ, |f x - f y| ≤ (L : ℝ) * |x - y| := fun x y ↦ by
    have h1 := hKf.dist_le_mul x y; rw [Real.dist_eq, Real.dist_eq] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hKf_le (abs_nonneg _))
  have hh_lip : ∀ x y : ℝ, |h x - h y| ≤ (L : ℝ) * |x - y| := fun x y ↦ by
    have h1 := hKh.dist_le_mul x y; rw [Real.dist_eq, Real.dist_eq] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hKh_le (abs_nonneg _))
  obtain ⟨u, hu_comp, hu_le, hu_tend⟩ := exists_computable_monotone_approx_along hf_lc hb₀_comp
  obtain ⟨v₀, hv₀_comp, hv₀_le, hv₀_tend⟩ :=
    exists_computable_monotone_approx_along (isRightComputableOn_iff.mp hh_rc) hb₀_comp
  let v : ℕ → ℕ → ℚ := fun s m ↦ -v₀ s m
  have hv_comp : Computable₂ v :=
    (computable_rat_neg.comp (hv₀_comp.comp Computable.fst Computable.snd)).to₂
  have hv_ge : ∀ s m : ℕ, h (b₀ s) ≤ (v s m : ℝ) := fun s m ↦ by
    have h1 := hv₀_le s m
    simp only [v, Rat.cast_neg]; linarith
  have huv_tend : ∀ s : ℕ, Filter.Tendsto (fun m ↦ ((v s m - u s m : ℚ) : ℝ)) Filter.atTop
      (nhds (h (b₀ s) - f (b₀ s))) := fun s ↦ by
    have hv_t : Filter.Tendsto (fun m ↦ (v s m : ℝ)) Filter.atTop (nhds (h (b₀ s))) := by
      simpa [v] using (hv₀_tend s).neg
    simpa only [Rat.cast_sub] using hv_t.sub (hu_tend s)
  let P : ℕ → ℕ → Prop := fun n sm ↦
    n ≤ sm.unpair.1 ∧ v sm.unpair.1 sm.unpair.2 - u sm.unpair.1 sm.unpair.2 < (2 : ℚ)⁻¹ ^ n
  have hP_comp : ComputablePred fun p : ℕ × ℕ ↦ P p.1 p.2 :=
    (ComputablePred.computable_iff.mpr ⟨_, Primrec.nat_le.decide.to_comp.comp Computable.fst
      (Computable.fst.comp (Computable.unpair.comp Computable.snd)),
      funext fun _ ↦ propext decide_eq_true_iff.symm⟩).and
    (ComputablePred.computable_of_manyOneReducible
      ⟨_, (computable_rat_sub.comp
        (hv_comp.comp (Computable.fst.comp (Computable.unpair.comp Computable.snd))
          (Computable.snd.comp (Computable.unpair.comp Computable.snd)))
        (hu_comp.comp (Computable.fst.comp (Computable.unpair.comp Computable.snd))
          (Computable.snd.comp (Computable.unpair.comp Computable.snd)))).pair
        (computable_rat_pow.comp (Computable.const (2⁻¹ : ℚ)) Computable.fst),
        fun _ ↦ Iff.rfl⟩ computablePred_rat_lt)
  have hex : ∀ n : ℕ, ∃ sm : ℕ, P n sm := by
    intro n
    have hpow_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n := by positivity
    have hε : 0 < ((2 : ℝ)⁻¹ ^ n) / (4 * (L : ℝ)) := by positivity
    obtain ⟨s, hs_ball, hns⟩ :=
      ((Metric.tendsto_nhds.mp hb₀_tend _ hε).and (Filter.eventually_ge_atTop n)).exists
    rw [Real.dist_eq] at hs_ball
    have hhf : h (b₀ s) - f (b₀ s) < ((2 : ℝ)⁻¹ ^ n) := by
      have h1 : h (b₀ s) - h β ≤ (L : ℝ) * |(b₀ s : ℝ) - β| :=
        (le_abs_self _).trans (hh_lip (b₀ s) β)
      have h2 : f β - f (b₀ s) ≤ (L : ℝ) * |(b₀ s : ℝ) - β| := by
        rw [abs_sub_comm]; exact (le_abs_self _).trans (hf_lip β (b₀ s))
      have h3 : (L : ℝ) * |(b₀ s : ℝ) - β| < ((2 : ℝ)⁻¹ ^ n) / 4 := by
        calc (L : ℝ) * |(b₀ s : ℝ) - β| < (L : ℝ) * (((2 : ℝ)⁻¹ ^ n) / (4 * (L : ℝ))) :=
              mul_lt_mul_of_pos_left hs_ball hL_pos
          _ = ((2 : ℝ)⁻¹ ^ n) / 4 := by field_simp
      linarith [hfβ, hhβ]
    obtain ⟨m, hm⟩ := ((huv_tend s).eventually (gt_mem_nhds hhf)).exists
    refine ⟨Nat.pair s m, ?_⟩
    simp only [P, Nat.unpair_pair]
    refine ⟨hns, Rat.cast_lt (K := ℝ).mp ?_⟩
    push_cast; simpa only [Rat.cast_sub] using hm
  let idx : ℕ → ℕ := fun n ↦ Nat.find (hex n)
  have hidx_comp : Computable idx := Computable.find hP_comp hex
  let b : ℕ → ℚ := fun n ↦ b₀ (idx n).unpair.1
  let a : ℕ → ℚ := fun n ↦ u (idx n).unpair.1 (idx n).unpair.2
  have hb_comp : Computable b :=
    hb₀_comp.comp (Computable.fst.comp (Computable.unpair.comp hidx_comp))
  have ha_comp : Computable a :=
    hu_comp.comp (Computable.fst.comp (Computable.unpair.comp hidx_comp))
      (Computable.snd.comp (Computable.unpair.comp hidx_comp))
  have hb_tend : Filter.Tendsto (fun n ↦ (b n : ℝ)) Filter.atTop (nhds β) :=
    hb₀_tend.comp (Filter.tendsto_atTop_mono (fun n ↦ (Nat.find_spec (hex n)).1) Filter.tendsto_id)
  have hbound : ∀ n : ℕ, |α - (a n : ℝ)| ≤ (L : ℝ) * (|β - (b n : ℝ)| + (2 : ℝ)⁻¹ ^ n) := by
    intro n; set s := (idx n).unpair.1; set m := (idx n).unpair.2
    have hgap : (v s m : ℝ) - (u s m : ℝ) ≤ (2 : ℝ)⁻¹ ^ n := by
      have h1 : ((v s m - u s m : ℚ) : ℝ) < (((2 : ℚ)⁻¹ ^ n : ℚ) : ℝ) :=
        Rat.cast_lt.mpr (Nat.find_spec (hex n)).2
      simpa using h1.le
    have ha_eq : (a n : ℝ) = (u s m : ℝ) := rfl
    have ha_le : (u s m : ℝ) ≤ f (b n) := hu_le s m
    have ha_ge : f (b n) - (2 : ℝ)⁻¹ ^ n ≤ (u s m : ℝ) := by
      have h1 := hf_le_h (b n); have h2 := hv_ge s m; linarith
    have hfa : |f (b n) - (a n : ℝ)| ≤ (2 : ℝ)⁻¹ ^ n := by
      rw [ha_eq]; exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hαf : |α - f (b n)| ≤ (L : ℝ) * |β - (b n : ℝ)| := by simpa [hfβ] using hf_lip β (b n)
    have htri : |α - (a n : ℝ)| ≤ |α - f (b n)| + |f (b n) - (a n : ℝ)| := by
      simpa [sub_add_sub_cancel] using abs_add_le (α - f (b n)) (f (b n) - (a n : ℝ))
    have hpow_nonneg : 0 ≤ (2 : ℝ)⁻¹ ^ n := by positivity
    nlinarith
  exact isS2aReducible_iff_exists_pos.mpr ⟨a, b, L,
    isComputableApprox_iff.mpr ⟨ha_comp, tendsto_of_s2a_bound hb_tend hbound⟩,
    isComputableApprox_iff.mpr ⟨hb_comp, hb_tend⟩, hL_pos, hbound⟩

/-- **Kumabe–Miyabe–Suzuki Theorem**: for any real $\alpha$ and any computably approximable
real $\beta \in \mathbb{R}$, $\alpha \le_{\mathrm{S}}^{\mathrm{2a}} \beta$ if and only if there
exist a uniformly left-computable Lipschitz function $f : \mathbb{R} \to \mathbb{R}$ and a
uniformly right-computable Lipschitz function $h : \mathbb{R} \to \mathbb{R}$ such that
$f(x) \le h(x)$ for all $x \in \mathbb{R}$ and $f(\beta) = h(\beta) = \alpha$ (which in turn
forces $\alpha$ to be computably approximable). -/
theorem isS2aReducible_iff_exists_lipschitz {α β : ℝ} (hβ : IsComputablyApproximableReal β) :
    IsS2aReducible α β ↔ ∃ f h : ℝ → ℝ, IsS2aLipschitzWitness α β f h :=
  ⟨exists_lipschitz_of_isS2aReducible,
    fun ⟨_, _, hw⟩ ↦ isS2aReducible_of_exists_lipschitz hβ hw⟩

end KumabeMiyabeSuzuki

/-! ### Conjecture generalizing the Barmpalias–Lewis-Pye Limit Theorem to S2a-reducibility -/

section S2aConjecture

/-- **S2a Limit Conjecture**: for every computably approximable real $\alpha$ and every Martin-Löf
random computably approximable real $\beta$ satisfying $\alpha \le_{\mathrm{S}}^{\mathrm{2a}}
\beta$, there exists a constant $d \in \mathbb{R}$ such that every pair $(f, h)$ of lower and
upper semi-computable Lipschitz functions witnessing $\alpha \le_{\mathrm{S}}^{\mathrm{2a}} \beta$
is differentiable at $\beta$ with $f'(\beta) = h'(\beta) = d$, and $d = 0$ if and only if $\alpha$
is not Martin-Löf random. -/
def S2aLimitConjecture : Prop :=
  ∀ α β : ℝ, IsComputablyApproximableReal α → IsComputablyApproximableReal β →
    IsRealMartinLofRandom β → IsS2aReducible α β →
    ∃ d : ℝ,
      (∀ f h : ℝ → ℝ, IsS2aLipschitzWitness α β f h →
        HasDerivAt f d β ∧ HasDerivAt h d β) ∧
      (d = 0 ↔ ¬ IsRealMartinLofRandom α)

/-- Definitional equality for `S2aLimitConjecture`. -/
theorem s2aLimitConjecture_def :
    S2aLimitConjecture =
      (∀ α β : ℝ, IsComputablyApproximableReal α → IsComputablyApproximableReal β →
        IsRealMartinLofRandom β → IsS2aReducible α β →
        ∃ d : ℝ,
          (∀ f h : ℝ → ℝ, IsS2aLipschitzWitness α β f h →
            HasDerivAt f d β ∧ HasDerivAt h d β) ∧
          (d = 0 ↔ ¬ IsRealMartinLofRandom α)) := by rfl

/-- Unfolding equivalence for `S2aLimitConjecture`. -/
@[simp, grind =]
theorem s2aLimitConjecture_iff :
    S2aLimitConjecture ↔
      ∀ α β : ℝ, IsComputablyApproximableReal α → IsComputablyApproximableReal β →
        IsRealMartinLofRandom β → IsS2aReducible α β →
        ∃ d : ℝ,
          (∀ f h : ℝ → ℝ, IsS2aLipschitzWitness α β f h →
            HasDerivAt f d β ∧ HasDerivAt h d β) ∧
          (d = 0 ↔ ¬ IsRealMartinLofRandom α) := Iff.rfl

private lemma hasDerivAt_near_bound {g : ℝ → ℝ} {β d η : ℝ}
    (hdg : HasDerivAt g d β) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ → |g (β + t) - g β - t * d| ≤ |t| * η := by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
    (Metric.tendsto_nhds.mp (hasDerivAt_iff_tendsto.mp hdg) η hη)
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  rcases eq_or_ne t 0 with rfl | ht0
  · simp
  · have hb := hball (y := β + t) (by simpa [Real.dist_eq] using ht)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), add_sub_cancel_left,
      Real.norm_eq_abs, smul_eq_mul] at hb
    have hmul := mul_lt_mul_of_pos_left hb (abs_pos.mpr ht0)
    rw [← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr ht0), one_mul] at hmul
    exact hmul.le

/-- Unconditional slope equality: whenever $f \le h$ everywhere on $\mathbb{R}$,
$f(\beta) = h(\beta) = \alpha$, and both $f$ and $h$ are differentiable at $\beta$, their
derivatives at $\beta$ coincide. -/
theorem hasDerivAt_eq_of_le_of_eq_at {f h : ℝ → ℝ} {α β d₁ d₂ : ℝ}
    (hle : ∀ x : ℝ, f x ≤ h x) (hfβ : f β = α) (hhβ : h β = α)
    (hdf : HasDerivAt f d₁ β) (hdh : HasDerivAt h d₂ β) :
    d₁ = d₂ := by
  have hbound : ∀ ε : ℝ, 0 < ε → |d₁ - d₂| < ε := by
    intro ε hε
    obtain ⟨δ₁, hδ₁, hb₁⟩ := hasDerivAt_near_bound hdf (show 0 < ε / 3 by positivity)
    obtain ⟨δ₂, hδ₂, hb₂⟩ := hasDerivAt_near_bound hdh (show 0 < ε / 3 by positivity)
    let δ : ℝ := min δ₁ δ₂ / 2
    have hδ : 0 < δ := half_pos (lt_min hδ₁ hδ₂)
    have hδ_lt₁ : |δ| < δ₁ := by
      rw [abs_of_pos hδ]; exact (half_lt_self (lt_min hδ₁ hδ₂)).trans_le (min_le_left _ _)
    have hδ_lt₂ : |δ| < δ₂ := by
      rw [abs_of_pos hδ]; exact (half_lt_self (lt_min hδ₁ hδ₂)).trans_le (min_le_right _ _)
    have hp1 := (abs_le.mp (hb₁ δ hδ_lt₁)).1
    have hp2 := (abs_le.mp (hb₂ δ hδ_lt₂)).2
    have hn1 := (abs_le.mp (hb₁ (-δ) (by rwa [abs_neg]))).1
    have hn2 := (abs_le.mp (hb₂ (-δ) (by rwa [abs_neg]))).2
    rw [abs_of_pos hδ, hfβ] at hp1
    rw [abs_of_pos hδ, hhβ] at hp2
    rw [abs_neg, abs_of_pos hδ, hfβ, neg_mul, sub_neg_eq_add] at hn1
    rw [abs_neg, abs_of_pos hδ, hhβ, neg_mul, sub_neg_eq_add] at hn2
    have hle_pos : f (β + δ) ≤ h (β + δ) := hle (β + δ)
    have hle_neg : f (β + -δ) ≤ h (β + -δ) := hle (β + -δ)
    have h1 : d₁ - d₂ ≤ 2 * (ε / 3) := by
      have : δ * (d₁ - d₂) ≤ δ * (2 * (ε / 3)) := by
        have : δ * (d₁ - d₂) = δ * d₁ - δ * d₂ := by ring
        have : δ * (2 * (ε / 3)) = δ * (ε / 3) + δ * (ε / 3) := by ring
        linarith
      exact (mul_le_mul_iff_of_pos_left hδ).mp this
    have h2 : d₂ - d₁ ≤ 2 * (ε / 3) := by
      have : δ * (d₂ - d₁) ≤ δ * (2 * (ε / 3)) := by
        have : δ * (d₂ - d₁) = δ * d₂ - δ * d₁ := by ring
        have : δ * (2 * (ε / 3)) = δ * (ε / 3) + δ * (ε / 3) := by ring
        linarith
      exact (mul_le_mul_iff_of_pos_left hδ).mp this
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  by_contra hne
  exact lt_irrefl _ (hbound _ (abs_pos.mpr (sub_ne_zero.mpr hne)))

/-- The identity pair `(id, id)` is a valid S2a Lipschitz witness for $\beta \le \beta$. -/
theorem isS2aLipschitzWitness_id (β : ℝ) : IsS2aLipschitzWitness β β id id := by
  have h1_nonneg : (0 : ℝ) ≤ ((1 : ℚ) : ℝ) := by norm_num
  have hlip_id : LipschitzWith ⟨((1 : ℚ) : ℝ), h1_nonneg⟩ (fun x : ℝ ↦ x) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.dist_eq]; change |x - y| ≤ ((1 : ℚ) : ℝ) * |x - y|; norm_num
  have hlip_neg : LipschitzWith ⟨((1 : ℚ) : ℝ), h1_nonneg⟩ (fun x : ℝ ↦ -x) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.dist_eq, Real.dist_eq]; change |-x - -y| ≤ ((1 : ℚ) : ℝ) * |x - y|
      rw [neg_sub_neg, abs_sub_comm]; norm_num
  have hid_lc : IsLeftComputableOn id Set.univ := by
    simpa [ciSup_const] using isLeftComputableOn_iSup_of_lipschitz_rat
      (gSeq := fun _ x ↦ x) (gRat := fun _ q ↦ q) (C := 1) h1_nonneg
      Computable.snd.to₂ (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ le_rfl)
      (fun x ↦ ⟨x, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩) (fun _ ↦ hlip_id)
  have hid_rc : IsRightComputableOn id Set.univ := by
    rw [isRightComputableOn_iff]
    simpa [ciSup_const] using isLeftComputableOn_iSup_of_lipschitz_rat
      (gSeq := fun _ x ↦ -x) (gRat := fun _ q ↦ -q) (C := 1) h1_nonneg
      (computable_rat_neg.comp Computable.snd).to₂ (fun _ _ ↦ by simp)
      (fun _ _ _ _ ↦ le_rfl) (fun x ↦ ⟨-x, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩)
      (fun _ ↦ hlip_neg)
  exact ⟨⟨1, LipschitzWith.id⟩, ⟨1, LipschitzWith.id⟩, hid_lc, hid_rc, fun _ ↦ le_rfl, rfl, rfl⟩

/-- Under `S2aLimitConjecture`, every S2a Lipschitz witness `(f, h)` for $\beta \le \beta$ at a
Martin-Löf random c.a. real $\beta$ has slope $f'(\beta) = h'(\beta) = 1$. -/
theorem s2aLimitConjecture_self_slope (hconj : S2aLimitConjecture) {β : ℝ}
    (hβ : IsComputablyApproximableReal β) (hmlr : IsRealMartinLofRandom β) :
    ∀ f h : ℝ → ℝ, IsS2aLipschitzWitness β β f h →
      HasDerivAt f 1 β ∧ HasDerivAt h 1 β := by
  obtain ⟨d, hd_all, _⟩ :=
    s2aLimitConjecture_iff.mp hconj β β hβ hβ hmlr (isS2aReducible_refl hβ)
  have hd_one : d = 1 :=
    (hd_all id id (isS2aLipschitzWitness_id β)).1.unique (hasDerivAt_id β)
  exact fun f h hw ↦ hd_one ▸ hd_all f h hw

end S2aConjecture

end Papers.arxiv_2407_14445
