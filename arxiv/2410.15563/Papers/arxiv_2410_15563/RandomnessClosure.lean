module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Titov, "Variants of Solovay
   reducibility", arXiv:2410.15563, https://arxiv.org/abs/2410.15563v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_15563.RandomnessHelpers
public import Papers.arxiv_2410_15563.Type2Helpers

import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
import TauCeti.Computability.RE

/-!
# Least Computable Lipschitz Degree and Randomness Upward Closure

This module formalizes Section 2 of Ivan Titov's paper *Variants of Solovay reducibility*
(`arXiv:2410.15563v1`) under standard Lean axioms:

- **Type-2 rational evaluation**: `type2TolApprox` formalizes $g(q, m)$ with partial recursiveness
  `partrec_type2TolApprox`, domain/accuracy `type2TolApprox_dom_of_mem`, and Solovay distance
  inequality `type2TolApprox_solovay_dist`.
- **Least degree of computable reals**: upward reductions via constant maps
  (`IsComputableReal.computablyLipschitzLocal`, `IsComputableReal.computablyLipschitzOpen`),
  downward computability closure on $\beta > 0$ and $\beta \ge 0$, and the least-degree
  characterizations `computablyLipschitzOpen_least_degree` and
  `computablyLipschitzLocal_least_degree` (plus `_univ` variants on `ℝ`).
- **Upward closure of randomness**: `martinLofRandom_upward_closed_computablyLipschitzOpen` on
  $(0, 1]$ and `schnorrRandom_upward_closed_computablyLipschitzLocal` on $[0, 1]$, with intended
  domain witnesses and boundary sharpness counterexamples.

## Main declarations

- `Papers.arxiv_2410_15563.type2TolApprox`,
  `Papers.arxiv_2410_15563.type2TolApprox_solovay_dist`.
- `Papers.arxiv_2410_15563.ComputablyLipschitzOpen.isComputableReal_of_isComputableReal`,
  `Papers.arxiv_2410_15563.ComputablyLipschitzLocal.isComputableReal_of_isComputableReal`,
  `Papers.arxiv_2410_15563.computablyLipschitzOpen_least_degree_univ`,
  `Papers.arxiv_2410_15563.computablyLipschitzLocal_least_degree_univ`.
- `Papers.arxiv_2410_15563.martinLofRandom_upward_closed_computablyLipschitzOpen`,
  `Papers.arxiv_2410_15563.schnorrRandom_upward_closed_computablyLipschitzLocal`,
  `Papers.arxiv_2410_15563.exists_nonidentity_mlRandom_computablyLipschitzLocal`.

## Source correspondence

- `Artikel.tex` (`arXiv:2410.15563v1`), Section 2:
  `\label{computable-form-least-degree}` (L486–493),
  `\label{eq:g-fulfills-Solovay-distance-property}` (L512–524), and the randomness upward-closure
  proposition parts (a) and (b) (L500–558).

## Formalization Notes

- Because Section 1.4 of `arXiv:2410.15563v1` fixes `0` as the left endpoint of `[0, β)` and
  `[0, b]`, at `β = 0 ∈ [0, 1)` we have `[0, 0) = ∅`: pointwise downward computability closure and
  Martin-Löf randomness upward closure under `ComputablyLipschitzOpen` therefore require `0 < β`
  (`counterexample_computablyLipschitzOpen_at_nonpos`,
  `counterexample_mlRandom_computablyLipschitzOpen_at_zero`), and downward computability closure
  on `ℝ` under `ComputablyLipschitzLocal` requires `0 ≤ β`
  (`counterexample_computablyLipschitzLocal_at_neg`), while the least-degree characterizations on
  `ℝ` hold unconditionally (`computablyLipschitzOpen_least_degree_univ`,
  `computablyLipschitzLocal_least_degree_univ`). Outside `[0, 1]`, the range bounds in
  `counterexample_mlRandom_computablyLipschitzOpen_gt_one`,
  `counterexample_schnorrRandom_computablyLipschitzLocal_lt_zero`, and
  `counterexample_schnorrRandom_computablyLipschitzLocal_gt_one` reflect the `[0, 1]` unit-interval
  convention of `MeasureTheory.realToCantor` rather than discrepancies in the source.
-/

@[expose] public section

open scoped Topology ENNReal

namespace Papers.arxiv_2410_15563

open Computability MeasureTheory

/-! ### Partial recursive Type-2 rational evaluation `type2TolApprox` -/

section Type2TolApprox

/-- Partial rational evaluation $g(q, m)$ of Type-2 oracle machine `M` on the constant rational
oracle $(q, q, \dots)$ with tolerance $2^{-m}$, defined via `Nat.rfindOpt` on `approxAtFuel`. -/
def type2TolApprox (M : TauCeti.Oracle.Single.Code) (q : ℚ) (m : ℕ) : Part ℚ :=
  Nat.rfindOpt (approxAtFuel M q m)

/-- Definitional formula for `type2TolApprox`. -/
theorem type2TolApprox_def (M : TauCeti.Oracle.Single.Code) (q : ℚ) (m : ℕ) :
    type2TolApprox M q m = Nat.rfindOpt (approxAtFuel M q m) := rfl

/-- `r ∈ type2TolApprox M q m` holds iff `approxAtFuel M q m s = some r` at some stage `s`. -/
@[simp, grind =]
theorem mem_type2TolApprox_iff {M : TauCeti.Oracle.Single.Code} {q : ℚ} {m : ℕ} {r : ℚ} :
    r ∈ type2TolApprox M q m ↔ ∃ s : ℕ, approxAtFuel M q m s = some r := by
  refine ⟨fun h ↦ Nat.rfindOpt_spec h, fun ⟨s, hs⟩ ↦ ?_⟩
  have hdom : (type2TolApprox M q m).Dom := Nat.rfindOpt_dom.mpr ⟨s, r, hs⟩
  obtain ⟨s', hs'⟩ := Nat.rfindOpt_spec (Part.get_mem hdom)
  have h1 : approxAtFuel M q m s' = some ((type2TolApprox M q m).get hdom) := hs'
  rw [(approxAtFuel_halts hs).unique (approxAtFuel_halts h1)]; exact Part.get_mem hdom

/-- For every single-oracle code `M`, `type2TolApprox M` is partial recursive in `(q, m)`. -/
theorem partrec_type2TolApprox (M : TauCeti.Oracle.Single.Code) :
    Partrec₂ (type2TolApprox M) := Partrec.rfindOpt (computable_approxAtFuel M).to₂

/-- Every output `r ∈ type2TolApprox M q m` witnesses `Type2HaltsWithTol M (fun _ ↦ q) m r`. -/
theorem type2HaltsWithTol_of_mem_type2TolApprox {M : TauCeti.Oracle.Single.Code} {q : ℚ}
    {m : ℕ} {r : ℚ} (hr : r ∈ type2TolApprox M q m) : Type2HaltsWithTol M (fun _ ↦ q) m r := by
  obtain ⟨s, hs⟩ := mem_type2TolApprox_iff.mp hr; exact approxAtFuel_halts hs

/-- If `Type2ComputesOn M f X` and `(q : ℝ) ∈ X`, then `type2TolApprox M q m` halts with a
rational `r` within $2^{-m}$ of `f q`. -/
theorem type2TolApprox_dom_of_mem {M : TauCeti.Oracle.Single.Code} {f : ℝ → ℝ} {X : Set ℝ}
    (hM : Type2ComputesOn M f X) {q : ℚ} (hq : (q : ℝ) ∈ X) (m : ℕ) :
    ∃ r ∈ type2TolApprox M q m, |f (q : ℝ) - (r : ℝ)| < (2 : ℝ) ^ (-(m : ℤ)) := by
  obtain ⟨s, r, hs⟩ := exists_approxAtFuel hM hq m
  exact ⟨r, mem_type2TolApprox_iff.mpr ⟨s, hs⟩,
    (approxAtFuel_halts hs).dist_lt hM hq tendsto_const_nhds⟩

/-- Lipschitz distance bound $|\alpha - f(x)| \le K (\beta - x)$ for a $K$-Lipschitz map $f$ with
$f(\beta) = \alpha$ at any $x \le \beta$. -/
theorem lipschitz_solovay_dist {f : ℝ → ℝ} {K : NNReal} {α β x : ℝ}
    (hlip : LipschitzWith K f) (hfβ : f β = α) (hxβ : x ≤ β) :
    |α - f x| ≤ (K : ℝ) * (β - x) := by
  rw [← hfβ]; have h := (lipschitzWith_iff_dist_le_mul.mp hlip) β x
  rwa [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxβ)] at h

/-- Solovay distance property for `type2TolApprox`: if `f` is `K`-Lipschitz with `f β = α` and
`Type2ComputesOn M f X`, then for every `q : ℚ` with `(q : ℝ) ∈ X` and `(q : ℝ) ≤ β` and every
`m : ℕ`, `type2TolApprox M q m` halts with `r` satisfying `|α - r| ≤ K * (β - q) + 2 ^ (-m)`. -/
theorem type2TolApprox_solovay_dist {M : TauCeti.Oracle.Single.Code} {f : ℝ → ℝ} {X : Set ℝ}
    {K : NNReal} {α β : ℝ} (hlip : LipschitzWith K f) (hfβ : f β = α)
    (hM : Type2ComputesOn M f X) {q : ℚ} (hq : (q : ℝ) ∈ X) (hqβ : (q : ℝ) ≤ β) (m : ℕ) :
    ∃ r ∈ type2TolApprox M q m,
      |α - (r : ℝ)| ≤ (K : ℝ) * (β - (q : ℝ)) + (2 : ℝ) ^ (-(m : ℤ)) := by
  obtain ⟨r, hr_mem, hr_lt⟩ := type2TolApprox_dom_of_mem hM hq m
  have h1 := lipschitz_solovay_dist hlip hfβ hqβ
  have htri := abs_sub_le α (f (q : ℝ)) (r : ℝ)
  exact ⟨r, hr_mem, by linarith⟩

end Type2TolApprox

/-! ### Private computability and real-approximation utilities -/

private lemma computable_rat_min : Computable₂ (min : ℚ → ℚ → ℚ) := by
  have hcond : Computable fun p : ℚ × ℚ ↦ decide (p.1 ≤ p.2) :=
    computable_ratLe_bool.comp Computable.fst Computable.snd
  refine Computable₂.mk <| (Computable.cond hcond Computable.fst Computable.snd).of_eq fun p ↦ ?_
  by_cases h : p.1 ≤ p.2 <;> simp [min_def, h]

private lemma isComputableReal_of_computable_dist_lt {α : ℝ} {r : ℕ → ℚ} (hr : Computable r)
    (hdist : ∀ k : ℕ, |α - (r k : ℝ)| < (2 : ℝ) ^ (-((k : ℤ) + 1))) : IsComputableReal α := by
  refine isComputableReal_iff.mpr
    ⟨r, hr, isEffectiveApprox_iff.mpr fun k ↦ ?_, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  · have h1 := hdist k
    have h2 : |α - (r (k + 1) : ℝ)| < (2 : ℝ) ^ (-((k : ℤ) + 2)) := by
      simpa only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using hdist (k + 1)
    have htri := abs_sub_le (r k : ℝ) α (r (k + 1) : ℝ); rw [abs_sub_comm (r k : ℝ) α] at htri
    have hp2 : (2 : ℝ) ^ (-((k : ℤ) + 2)) < (2 : ℝ) ^ (-((k : ℤ) + 1)) :=
      zpow_lt_zpow_right₀ (by norm_num) (by omega)
    have hpow : (2 : ℝ) ^ (-(k : ℤ)) =
        (2 : ℝ) ^ (-((k : ℤ) + 1)) + (2 : ℝ) ^ (-((k : ℤ) + 1)) := by
      rw [show -(k : ℤ) = -((k : ℤ) + 1) + 1 by omega, zpow_add₀ (by norm_num), zpow_one]; ring
    linarith
  · obtain ⟨N, hN⟩ := (tendsto_two_zpow_neg.eventually (gt_mem_nhds hε)).exists
    refine ⟨N, fun k hk ↦ ?_⟩; rw [Real.dist_eq, abs_sub_comm]
    exact (hdist k).trans ((zpow_le_zpow_right₀ (by norm_num) (by omega)).trans_lt hN)

private lemma exists_computable_eval_rat_of_type2ComputesOn {α : Type*} [Primcodable α]
    {M : TauCeti.Oracle.Single.Code} {f : ℝ → ℝ} {X : Set ℝ} (hM : Type2ComputesOn M f X)
    {q : α → ℚ} {tol : α → ℕ} (hq_comp : Computable q) (htol_comp : Computable tol)
    (hq_mem : ∀ a : α, (q a : ℝ) ∈ X) :
    ∃ eval : α → ℚ, Computable eval ∧
      ∀ a : α, |f (q a : ℝ) - (eval a : ℝ)| < (2 : ℝ) ^ (-(tol a : ℤ)) := by
  choose eval heval_mem heval_lt using fun a : α ↦ type2TolApprox_dom_of_mem hM (hq_mem a) (tol a)
  exact ⟨eval,
    (Partrec.comp (partrec_type2TolApprox M) (hq_comp.pair htol_comp)).of_eq_tot heval_mem,
    heval_lt⟩

/-! ### Least degree of computable reals and boundary counterexamples -/

section LeastDegree

/-- If `f` is Lipschitz on `ℝ` and tends to `α` along `𝓝[<] β`, then `f β = α`. -/
theorem lipschitzWith_apply_eq_of_tendsto_nhdsWithin_Iio {f : ℝ → ℝ} {K : NNReal} {α β : ℝ}
    (hlip : LipschitzWith K f) (htend : Filter.Tendsto f (𝓝[<] β) (𝓝 α)) : f β = α :=
  tendsto_nhds_unique
    (Filter.Tendsto.mono_left hlip.continuous.continuousAt nhdsWithin_le_nhds) htend

/-- Every computable real `α` is locally computably Lipschitz reducible to every real `β`. -/
theorem IsComputableReal.computablyLipschitzLocal {α : ℝ} (hα : IsComputableReal α) (β : ℝ) :
    ComputablyLipschitzLocal α β :=
  computablyLipschitzLocal_iff.mpr ⟨β + 1, lt_add_one β, fun _ ↦ α, ⟨0, LipschitzWith.const α⟩,
    isType2ComputableOn_const_of_isComputableReal hα _, rfl⟩

/-- Every computable real `α` is computably Lipschitz reducible on `[0, β)` to every real `β`. -/
theorem IsComputableReal.computablyLipschitzOpen {α : ℝ} (hα : IsComputableReal α) (β : ℝ) :
    ComputablyLipschitzOpen α β := (hα.computablyLipschitzLocal β).to_computablyLipschitzOpen

/-- Downward closure of computable reals under `ComputablyLipschitzOpen` for `0 < β`. -/
theorem ComputablyLipschitzOpen.isComputableReal_of_isComputableReal {α β : ℝ} (hβ0 : 0 < β)
    (hred : ComputablyLipschitzOpen α β) (hβ : IsComputableReal β) : IsComputableReal α := by
  obtain ⟨f, ⟨K, hlip⟩, hweak⟩ := computablyLipschitzOpen_iff.mp hred
  obtain ⟨hfcomp, hftend⟩ := isWeakRTranslationFun_iff.mp hweak
  obtain ⟨M, hM⟩ := isType2ComputableOn_iff.mp hfcomp
  have hfβ := lipschitzWith_apply_eq_of_tendsto_nhdsWithin_Iio hlip hftend
  obtain ⟨bSeq, hb_comp, hb_eff, hb_tend⟩ := isComputableReal_iff.mp hβ
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (K : ℝ) one_lt_two
  obtain ⟨N₀, hN₀⟩ :=
    (tendsto_two_zpow_neg.eventually (gt_mem_nhds (by linarith : 0 < β / 3))).exists
  let idx (k : ℕ) : ℕ := k + m + N₀ + 4
  let p (k : ℕ) : ℚ := bSeq (idx k + 1) - 2 * (2 : ℚ) ^ (-(idx k : ℤ))
  have hidx_comp : Computable idx := Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp
    (Primrec.nat_add.to_comp.comp Computable.id (Computable.const m)) (Computable.const N₀))
    (Computable.const 4)
  have hp_comp : Computable p := computable_rat_sub.comp
    (hb_comp.comp (Primrec.succ.to_comp.comp hidx_comp))
    (computable_rat_mul.comp (Computable.const 2) (computable_rat_pow2_neg_nat.comp hidx_comp))
  have hp_bounds (k : ℕ) : (p k : ℝ) ∈ Set.Ico 0 β ∧
      β - (p k : ℝ) < (2 : ℝ) ^ (-((idx k : ℤ) - 2)) := by
    have hb_lt := abs_lt.mp (hb_eff.abs_sub_succ_lt hb_tend (idx k))
    have hz_le : (2 : ℝ) ^ (-(idx k : ℤ)) ≤ (2 : ℝ) ^ (-(N₀ : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num) (by dsimp only [idx]; omega)
    have hp_cast : (p k : ℝ) = (bSeq (idx k + 1) : ℝ) - 2 * (2 : ℝ) ^ (-(idx k : ℤ)) := by
      dsimp only [p]; push_cast; rfl
    have hz_pos : (0 : ℝ) < (2 : ℝ) ^ (-(idx k : ℤ)) := by positivity
    have hpow4 : 4 * (2 : ℝ) ^ (-(idx k : ℤ)) = (2 : ℝ) ^ (-((idx k : ℤ) - 2)) := by
      rw [show -((idx k : ℤ) - 2) = -(idx k : ℤ) + 2 by omega, zpow_add₀ (by norm_num)]
      norm_num; ring
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  obtain ⟨r, hr_comp, hr_dist⟩ := exists_computable_eval_rat_of_type2ComputesOn hM hp_comp
    (Primrec.succ.to_comp.comp Primrec.succ.to_comp) (fun k ↦ (hp_bounds k).1)
  refine isComputableReal_of_computable_dist_lt hr_comp fun k ↦ ?_
  have h1 : |α - f (p k : ℝ)| ≤ (2 : ℝ) ^ (-((k : ℤ) + 2)) := by
    have hlip_k := lipschitz_solovay_dist hlip hfβ (hp_bounds k).1.2.le
    have hmul1 : (K : ℝ) * (β - (p k : ℝ)) ≤ (2 : ℝ) ^ m * (2 : ℝ) ^ (-((idx k : ℤ) - 2)) :=
      (mul_le_mul_of_nonneg_right hm.le (sub_nonneg.mpr (hp_bounds k).1.2.le)).trans
        (mul_le_mul_of_nonneg_left (hp_bounds k).2.le (by positivity))
    have hmul2 : (2 : ℝ) ^ m * (2 : ℝ) ^ (-((idx k : ℤ) - 2)) ≤ (2 : ℝ) ^ (-((k : ℤ) + 2)) := by
      rw [← zpow_natCast (2 : ℝ) m, ← zpow_add₀ (by norm_num)]
      exact zpow_le_zpow_right₀ (by norm_num) (by dsimp only [idx]; omega)
    exact hlip_k.trans (hmul1.trans hmul2)
  have h2 : |f (p k : ℝ) - (r k : ℝ)| < (2 : ℝ) ^ (-((k : ℤ) + 2)) := by
    simpa only [Function.comp_apply, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, add_assoc,
      one_add_one_eq_two, Nat.cast_ofNat] using hr_dist k
  have htri := abs_sub_le α (f (p k : ℝ)) (r k : ℝ)
  have hpow : (2 : ℝ) ^ (-((k : ℤ) + 1)) =
      (2 : ℝ) ^ (-((k : ℤ) + 2)) + (2 : ℝ) ^ (-((k : ℤ) + 2)) := by
    rw [show -((k : ℤ) + 1) = -((k : ℤ) + 2) + 1 by omega, zpow_add₀ (by norm_num), zpow_one]
    ring
  linarith

/-- Downward closure of computable reals under `ComputablyLipschitzLocal` for `0 ≤ β`. -/
theorem ComputablyLipschitzLocal.isComputableReal_of_isComputableReal {α β : ℝ} (hβ0 : 0 ≤ β)
    (hred : ComputablyLipschitzLocal α β) (hβ : IsComputableReal β) : IsComputableReal α := by
  rcases eq_or_lt_of_le hβ0 with rfl | hpos
  · obtain ⟨b, hb0, f, _, hfcomp, hf0⟩ := computablyLipschitzLocal_iff.mp hred
    obtain ⟨M, hM⟩ := isType2ComputableOn_iff.mp hfcomp
    have h0_mem : ((0 : ℚ) : ℝ) ∈ Set.Icc (0 : ℝ) b := by simp [hb0.le]
    obtain ⟨r, hr_comp, hr_dist⟩ := exists_computable_eval_rat_of_type2ComputesOn hM
      (Computable.const (0 : ℚ)) Primrec.succ.to_comp (fun _ ↦ h0_mem)
    refine isComputableReal_of_computable_dist_lt hr_comp fun k ↦ ?_
    simpa only [Nat.succ_eq_add_one, Rat.cast_zero, hf0, Nat.cast_add, Nat.cast_one]
      using hr_dist k
  · exact hred.to_computablyLipschitzOpen.isComputableReal_of_isComputableReal hpos hβ

/-- Computable reals form the least `ComputablyLipschitzOpen`-degree over `0 < β`. -/
theorem computablyLipschitzOpen_least_degree {α : ℝ} :
    IsComputableReal α ↔ ∀ β : ℝ, 0 < β → ComputablyLipschitzOpen α β :=
  ⟨fun hα β _ ↦ hα.computablyLipschitzOpen β, fun h ↦
    (h 1 zero_lt_one).isComputableReal_of_isComputableReal zero_lt_one isComputableReal_one⟩

/-- Computable reals form the least `ComputablyLipschitzOpen`-degree on all of `ℝ`. -/
theorem computablyLipschitzOpen_least_degree_univ {α : ℝ} :
    IsComputableReal α ↔ ∀ β : ℝ, ComputablyLipschitzOpen α β :=
  ⟨fun hα β ↦ hα.computablyLipschitzOpen β,
    fun h ↦ (h 1).isComputableReal_of_isComputableReal zero_lt_one isComputableReal_one⟩

/-- Computable reals form the least `ComputablyLipschitzLocal`-degree over `0 ≤ β`. -/
theorem computablyLipschitzLocal_least_degree {α : ℝ} :
    IsComputableReal α ↔ ∀ β : ℝ, 0 ≤ β → ComputablyLipschitzLocal α β :=
  ⟨fun hα β _ ↦ hα.computablyLipschitzLocal β, fun h ↦
    (h 1 zero_le_one).isComputableReal_of_isComputableReal zero_le_one isComputableReal_one⟩

/-- Computable reals form the least `ComputablyLipschitzLocal`-degree on all of `ℝ`. -/
theorem computablyLipschitzLocal_least_degree_univ {α : ℝ} :
    IsComputableReal α ↔ ∀ β : ℝ, ComputablyLipschitzLocal α β :=
  ⟨fun hα β ↦ hα.computablyLipschitzLocal β,
    fun h ↦ (h 1).isComputableReal_of_isComputableReal zero_le_one isComputableReal_one⟩

private lemma isType2ComputableOn_empty (f : ℝ → ℝ) : IsType2ComputableOn f ∅ :=
  isType2ComputableOn_iff.mpr
    ⟨TauCeti.Oracle.Single.Code.zero, type2ComputesOn_iff.mpr fun _ hx ↦ False.elim hx⟩

private lemma computablyLipschitzOpen_of_nonpos (α : ℝ) {β : ℝ} (hβ : β ≤ 0) :
    ComputablyLipschitzOpen α β := by
  refine computablyLipschitzOpen_iff.mpr ⟨fun _ ↦ α, ⟨0, LipschitzWith.const α⟩,
    isWeakRTranslationFun_iff.mpr ⟨?_, tendsto_const_nhds⟩⟩
  rw [Set.Ico_eq_empty (not_lt.mpr hβ)]; exact isType2ComputableOn_empty _

private lemma computablyLipschitzLocal_of_neg (α : ℝ) {β : ℝ} (hβ : β < 0) :
    ComputablyLipschitzLocal α β := by
  refine computablyLipschitzLocal_iff.mpr
    ⟨β / 2, by linarith, fun _ ↦ α, ⟨0, LipschitzWith.const α⟩, ?_, rfl⟩
  rw [Set.Icc_eq_empty (not_le.mpr (by linarith))]; exact isType2ComputableOn_empty _

/-- Boundary counterexample at `β ≤ 0`: any non-computable real `α` satisfies
`ComputablyLipschitzOpen α β` for every `β ≤ 0`, since `Set.Ico 0 β = ∅`. -/
theorem counterexample_computablyLipschitzOpen_at_nonpos :
    ∃ α : ℝ, ¬ IsComputableReal α ∧ ∀ β ≤ 0, ComputablyLipschitzOpen α β :=
  let ⟨α, hα⟩ := exists_not_isOracleComputableReal
  ⟨α, fun hc ↦ hα (isComputableReal_iff_isOracleComputableReal.mp hc),
    fun _ hβ ↦ computablyLipschitzOpen_of_nonpos α hβ⟩

/-- Boundary counterexample at `β < 0`: any non-computable real `α` satisfies
`ComputablyLipschitzLocal α β` for every `β < 0`, since `Set.Icc 0 (β / 2) = ∅`. -/
theorem counterexample_computablyLipschitzLocal_at_neg :
    ∃ α : ℝ, ¬ IsComputableReal α ∧ ∀ β < 0, ComputablyLipschitzLocal α β :=
  let ⟨α, hα⟩ := exists_not_isOracleComputableReal
  ⟨α, fun hc ↦ hα (isComputableReal_iff_isOracleComputableReal.mp hc),
    fun _ hβ ↦ computablyLipschitzLocal_of_neg α hβ⟩

end LeastDegree

/-! ### Martin-Löf randomness upward closure under `ComputablyLipschitzOpen` -/

section MartinLofUpwardClosure

private lemma isUniformCEOpenSeq_iUnion_cylinderListSet {W : ℕ → ℕ → List (List Bool)}
    (hW : Computable₂ W) : IsUniformCEOpenSeq (fun p ↦ ⋃ s : ℕ, cylinderListSet (W p s)) := by
  have hmem : ComputablePred fun x : (ℕ × List Bool) × ℕ ↦ x.1.2 ∈ W x.1.1 x.2 :=
    Computable.computablePred <| ((PrimrecRel.exists_mem_list Primrec.eq).decide.to_comp.comp
      (hW.comp (Computable.fst.comp Computable.fst) Computable.snd)
      (Computable.snd.comp Computable.fst)).of_eq fun _ ↦ by simp
  refine isUniformCEOpenSeq_iff.mpr
    ⟨fun a ↦ ∃ s : ℕ, a.2 ∈ W a.1 s, hmem.rePred_exists, fun p ↦ ?_⟩
  ext X; simp only [Set.mem_iUnion, mem_cylinderListSet_iff]
  exact ⟨fun ⟨s, σ, hσ, hX⟩ ↦ ⟨σ, ⟨s, hσ⟩, hX⟩, fun ⟨σ, ⟨s, hσ⟩, hX⟩ ↦ ⟨s, σ, hσ, hX⟩⟩

private lemma sum_range_getElem?_eq_sum_toFinset {α : Type*} [DecidableEq α] (g : α → ℝ) :
    ∀ {xs : List α}, xs.Nodup →
      (∑ j ∈ Finset.range xs.length, (xs[j]?).elim (0 : ℝ) g) = ∑ x ∈ xs.toFinset, g x
  | [], _ => by simp
  | x :: ys, hnd => by
    obtain ⟨hx_not_mem, hnd_ys⟩ := List.nodup_cons.mp hnd
    rw [List.length_cons, Finset.sum_range_succ', List.toFinset_cons,
      Finset.sum_insert (List.mem_toFinset.not.mpr hx_not_mem)]
    have hsucc : (∑ k ∈ Finset.range ys.length, ((x :: ys)[k + 1]?).elim (0 : ℝ) g) =
        ∑ k ∈ Finset.range ys.length, (ys[k]?).elim (0 : ℝ) g :=
      Finset.sum_congr rfl fun _ _ ↦ rfl
    rw [hsucc, sum_range_getElem?_eq_sum_toFinset g hnd_ys]; exact add_comm _ _

private lemma tsum_fairCoinMeasure_ne_top_of_summable_toReal {T : ℕ → Set (ℕ → Bool)}
    (hsum : Summable fun p : ℕ ↦ (fairCoinMeasure (T p)).toReal) :
    (∑' p : ℕ, fairCoinMeasure (T p)) ≠ ⊤ := by
  have hle : (∑' p : ℕ, fairCoinMeasure (T p)) ≤
      ENNReal.ofReal (∑' p : ℕ, (fairCoinMeasure (T p)).toReal) := by
    rw [ENNReal.tsum_eq_iSup_nat]; refine iSup_le fun N ↦ ?_
    have hsum_eq : (∑ p ∈ Finset.range N, fairCoinMeasure (T p)) =
        ENNReal.ofReal (∑ p ∈ Finset.range N, (fairCoinMeasure (T p)).toReal) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg]
      exact Finset.sum_congr rfl fun p _ ↦ (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    rw [hsum_eq]; exact ENNReal.ofReal_le_ofReal
      (hsum.sum_le_tsum (Finset.range N) fun _ _ ↦ ENNReal.toReal_nonneg)
  exact ne_of_lt (hle.trans_lt ENNReal.ofReal_lt_top)

/-- Upward closure of Martin-Löf randomness under `ComputablyLipschitzOpen`: if `β ∈ (0, 1]`,
`ComputablyLipschitzOpen α β`, and `MeasureTheory.realToCantor α` is Martin-Löf random, then
`MeasureTheory.realToCantor β` is Martin-Löf random. -/
theorem martinLofRandom_upward_closed_computablyLipschitzOpen {α β : ℝ}
    (hβ : β ∈ Set.Ioc (0 : ℝ) 1) (hred : ComputablyLipschitzOpen α β)
    (hMLα : Computability.IsMartinLofRandom (MeasureTheory.realToCantor α)) :
    Computability.IsMartinLofRandom (MeasureTheory.realToCantor β) := by
  classical
  have hα_mem := mem_Ioo_zero_one_of_isMartinLofRandom_realToCantor hMLα
  have hα_ncomp := not_isComputableReal_of_isMartinLofRandom_realToCantor hMLα
  have hβ_ncomp : ¬ IsComputableReal β :=
    fun hβc ↦ hα_ncomp (hred.isComputableReal_of_isComputableReal hβ.1 hβc)
  have hβ_irr : ∀ q : ℚ, (q : ℝ) ≠ β := fun q hq ↦ hβ_ncomp (hq ▸ isComputableReal_rat q)
  have hβ_oo : β ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨hβ.1, lt_of_le_of_ne hβ.2 fun h1 ↦ hβ_ncomp (h1 ▸ isComputableReal_one)⟩
  obtain ⟨f, ⟨K, hlip⟩, hweak⟩ := computablyLipschitzOpen_iff.mp hred
  obtain ⟨hfcomp, hftend⟩ := isWeakRTranslationFun_iff.mp hweak
  obtain ⟨M, hM⟩ := isType2ComputableOn_iff.mp hfcomp
  have hfβ := lipschitzWith_apply_eq_of_tendsto_nhdsWithin_Iio hlip hftend
  obtain ⟨cRat, hcRat⟩ := exists_rat_gt (K : ℝ)
  have hcRat_pos : 0 < cRat := Rat.cast_pos (K := ℝ).mp (lt_of_le_of_lt K.coe_nonneg hcRat)
  by_contra hnotMLβ
  obtain ⟨S, hS, hcapβ⟩ := by
    simpa only [isMartinLofRandom_iff_forall_solovay, not_forall, not_not] using hnotMLβ
  obtain ⟨cR, hSEq⟩ := exists_code_of_isUniformCEOpenSeq hS.isUniformCEOpenSeq
  let L (n : ℕ) : List (List Bool) := rawStageDiffList cR n.unpair.1 n.unpair.2
  have hL_comp : Computable L := computable_rawStageDiffList_code cR
  have hL_sum : Summable fun n : ℕ ↦ ∑ τ ∈ (L n).toFinset, (2 : ℝ) ^ (-(τ.length : ℤ)) :=
    (summable_and_tsum_rawStageDiffList hSEq hS.tsum_measure_ne_top).1
  have hL_cap : CapturesTotalSolovay L (realToCantor β) :=
    capturesTotalSolovay_rawStageDiffList_of_capturesSolovay hSEq hcapβ
  let radOf (p : ℕ) (τ : List Bool) : ℚ :=
    cRat * (2 : ℚ) ^ (-(τ.length : ℤ)) + (2 : ℚ) ^ (-(p : ℤ))
  have hradOf_pos (p : ℕ) (τ : List Bool) : 0 < radOf p τ := by dsimp only [radOf]; positivity
  have hradOf_comp : Computable₂ radOf := Computable₂.mk <| computable_rat_add.comp
    (computable_rat_mul.comp (Computable.const cRat)
      (computable_rat_pow2_neg_nat.comp (Primrec.list_length.to_comp.comp
        (Computable.snd : Computable (Prod.snd : ℕ × List Bool → List Bool)))))
    (computable_rat_pow2_neg_nat.comp
      (Computable.fst : Computable (Prod.fst : ℕ × List Bool → ℕ)))
  let stepW (ps : ℕ × ℕ) (τ : List Bool) : List (List Bool) :=
    Option.casesOn (approxAtFuel M (wordLeftRat τ) ps.1 ps.2) [] fun y ↦
      coverIntervalWords y (radOf ps.1 τ)
  have hstepW_comp : Computable₂ stepW := by
    have hps : Computable (Prod.fst : (ℕ × ℕ) × List Bool → ℕ × ℕ) := Computable.fst
    have hτ : Computable (Prod.snd : (ℕ × ℕ) × List Bool → List Bool) := Computable.snd
    have hapx := (computable_approxAtFuel M).comp
      (((computable_wordLeftRat.comp hτ).pair (Computable.fst.comp hps)).pair
        (Computable.snd.comp hps))
    have hfstQ : Computable (Prod.fst : ((ℕ × ℕ) × List Bool) × ℚ → (ℕ × ℕ) × List Bool) :=
      Computable.fst
    have hsndQ : Computable (Prod.snd : ((ℕ × ℕ) × List Bool) × ℚ → ℚ) := Computable.snd
    exact Computable₂.mk <| Computable.option_casesOn hapx (Computable.const [])
      (computable_coverIntervalWords.comp hsndQ
        (hradOf_comp.comp (Computable.fst.comp (hps.comp hfstQ)) (hτ.comp hfstQ))).to₂
  let W (p s : ℕ) : List (List Bool) :=
    Option.casesOn (L p.unpair.1)[p.unpair.2]? [] (stepW (p, s))
  have hW_comp : Computable₂ W := by
    have hp : Computable (Prod.fst : ℕ × ℕ → ℕ) := Computable.fst
    have hget := Computable.list_getElem?.comp
      (hL_comp.comp (Computable.fst.comp (Computable.unpair.comp hp)))
      (Computable.snd.comp (Computable.unpair.comp hp))
    exact Computable₂.mk <| Computable.option_casesOn hget (Computable.const []) hstepW_comp
  let T (p : ℕ) : Set (ℕ → Bool) := ⋃ s : ℕ, cylinderListSet (W p s)
  let rowTerm (n j : ℕ) : ℝ := ((L n)[j]?).elim (0 : ℝ) fun τ ↦ (2 : ℝ) ^ (-(τ.length : ℤ))
  have hrow_nn (n j : ℕ) : 0 ≤ rowTerm n j := by
    dsimp only [rowTerm]; cases (L n)[j]? with
    | none => exact le_rfl | some τ => dsimp only [Option.elim]; positivity
  have hrow_hasSum (n : ℕ) :
      HasSum (rowTerm n) (∑ τ ∈ (L n).toFinset, (2 : ℝ) ^ (-(τ.length : ℤ))) := by
    rw [← sum_range_getElem?_eq_sum_toFinset _ (nodup_rawStageDiffList cR n.unpair.1 n.unpair.2)]
    refine hasSum_sum_of_ne_finset_zero fun j hj ↦ ?_
    dsimp only [rowTerm]; rw [List.getElem?_eq_none (not_lt.mp (mt Finset.mem_range.mpr hj))]; rfl
  have hrow_unpair_sum : Summable fun p : ℕ ↦ rowTerm p.unpair.1 p.unpair.2 :=
    (Equiv.summable_iff Nat.pairEquiv.symm).mpr <|
      (summable_prod_of_nonneg fun q ↦ hrow_nn q.1 q.2).mpr
        ⟨fun n ↦ (hrow_hasSum n).summable,
          by simpa only [fun n ↦ (hrow_hasSum n).tsum_eq] using hL_sum⟩
  have hT_bound (p : ℕ) : (fairCoinMeasure (T p)).toReal ≤
      4 * (cRat : ℝ) * rowTerm p.unpair.1 p.unpair.2 + 4 * (2 : ℝ) ^ (-(p : ℤ)) := by
    dsimp only [T, W, rowTerm]; cases hget : (L p.unpair.1)[p.unpair.2]? with
    | none =>
      simp only [cylinderListSet_nil, Set.iUnion_empty, measure_empty, ENNReal.toReal_zero,
        Option.elim, mul_zero, zero_add]; positivity
    | some τ =>
      by_cases hex : ∃ s₀ : ℕ, ∃ y₀ : ℚ, approxAtFuel M (wordLeftRat τ) p s₀ = some y₀
      · obtain ⟨s₀, y₀, hs₀⟩ := hex
        have hTeq : (⋃ s : ℕ, cylinderListSet (stepW (p, s) τ)) =
            cylinderListSet (coverIntervalWords y₀ (radOf p τ)) := by
          refine Set.Subset.antisymm (Set.iUnion_subset fun s ↦ ?_) ?_
          · dsimp only [stepW]; cases hs : approxAtFuel M (wordLeftRat τ) p s with
            | none => simp
            | some y => rw [(approxAtFuel_halts hs).unique (approxAtFuel_halts hs₀)]
          · refine Set.subset_iUnion_of_subset s₀ ?_; simp only [stepW, hs₀]; exact Set.Subset.rfl
        rw [hTeq]; refine (fairCoinMeasure_coverIntervalWords_le (hradOf_pos p τ)).trans_eq ?_
        dsimp only [radOf, Option.elim]; push_cast; ring
      · push Not at hex
        have hempty : (⋃ s : ℕ, cylinderListSet (stepW (p, s) τ)) = ∅ := Set.iUnion_eq_empty.mpr
          fun s ↦ by simp [stepW, Option.eq_none_iff_forall_not_mem.mpr fun y hy ↦ hex s y hy]
        rw [hempty, measure_empty, ENNReal.toReal_zero]; dsimp only [Option.elim]; positivity
  have hgeom_sum : Summable fun p : ℕ ↦ 4 * (2 : ℝ) ^ (-(p : ℤ)) := by
    simpa only [zpow_neg, zpow_natCast, inv_pow] using
      (summable_geometric_of_lt_one (r := (2 : ℝ)⁻¹) (by positivity) (by norm_num)).mul_left 4
  have hT_sum : Summable fun p : ℕ ↦ (fairCoinMeasure (T p)).toReal :=
    Summable.of_nonneg_of_le (fun _ ↦ ENNReal.toReal_nonneg) hT_bound
      ((hrow_unpair_sum.mul_left (4 * (cRat : ℝ))).add hgeom_sum)
  have hT_sol : IsSolovayTest T := isSolovayTest_iff.mpr
    ⟨isUniformCEOpenSeq_iUnion_cylinderListSet hW_comp,
      tsum_fairCoinMeasure_ne_top_of_summable_toReal hT_sum⟩
  have hT_cap : CapturesSolovay T (realToCantor α) := by
    rw [capturesSolovay_iff_forall_exists_ge]; intro N₀
    obtain ⟨n, hn, hβ_mem⟩ := capturesTotalSolovay_iff_forall_exists_ge.mp hL_cap N₀
    obtain ⟨τ, hτ_mem, hβ_cyl⟩ := mem_cylinderListSet_iff.mp hβ_mem
    obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hτ_mem
    let p := Nat.pair n j
    obtain ⟨hwl_le, hwl_gt⟩ := realToCantor_mem_wordLeftRat_bounds ⟨hβ_oo.1.le, hβ_oo.2⟩ hβ_cyl
    have hwl_lt : (wordLeftRat τ : ℝ) < β := lt_of_le_of_ne hwl_le (hβ_irr (wordLeftRat τ))
    have hwl_Ico : (wordLeftRat τ : ℝ) ∈ Set.Ico 0 β :=
      ⟨Rat.cast_nonneg.mpr (wordLeftRat_nonneg τ), hwl_lt⟩
    obtain ⟨y, hy_mem, hy_dist⟩ := type2TolApprox_solovay_dist hlip hfβ hM hwl_Ico hwl_lt.le p
    obtain ⟨s, hs⟩ := mem_type2TolApprox_iff.mp hy_mem
    have hdist_rad : |α - (y : ℝ)| < (radOf p τ : ℝ) := by
      have h1 : (K : ℝ) * (β - (wordLeftRat τ : ℝ)) < (cRat : ℝ) * (2 : ℝ) ^ (-(τ.length : ℤ)) :=
        lt_trans (mul_lt_mul_of_pos_right hcRat (sub_pos.mpr hwl_lt))
          (mul_lt_mul_of_pos_left (by linarith) (Rat.cast_pos.mpr hcRat_pos))
      dsimp only [radOf]; push_cast; linarith
    refine ⟨p, hn.trans (Nat.left_le_pair n j), Set.mem_iUnion.mpr ⟨s, ?_⟩⟩
    have hget : (L p.unpair.1)[p.unpair.2]? = some τ := by
      simp only [p, Nat.unpair_pair, List.getElem?_eq_getElem hj_lt, hj_eq]
    simp only [W, stepW, hget, hs]
    exact realToCantor_mem_coverIntervalWords hα_mem (hradOf_pos p τ) hdist_rad
  exact isMartinLofRandom_iff_forall_solovay.mp hMLα T hT_sol hT_cap

/-- Upward closure of Martin-Löf randomness under `ComputablyLipschitzLocal` on `[0, 1]`. -/
theorem martinLofRandom_upward_closed_computablyLipschitzLocal {α β : ℝ}
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) (hred : ComputablyLipschitzLocal α β)
    (hMLα : Computability.IsMartinLofRandom (MeasureTheory.realToCantor α)) :
    Computability.IsMartinLofRandom (MeasureTheory.realToCantor β) := by
  have hβ_ne0 : β ≠ 0 := fun h0 ↦ not_isComputableReal_of_isMartinLofRandom_realToCantor hMLα
    (hred.isComputableReal_of_isComputableReal hβ.1 (h0 ▸ isComputableReal_zero))
  exact martinLofRandom_upward_closed_computablyLipschitzOpen
    ⟨lt_of_le_of_ne hβ.1 hβ_ne0.symm, hβ.2⟩ hred.to_computablyLipschitzOpen hMLα

/-- Upward closure of Martin-Löf randomness under `RealSolovayReducible` on `(0, 1]`. -/
theorem martinLofRandom_upward_closed_realSolovayReducible {α β : ℝ}
    (hβ : β ∈ Set.Ioc (0 : ℝ) 1) (hred : RealSolovayReducible α β)
    (hMLα : Computability.IsMartinLofRandom (MeasureTheory.realToCantor α)) :
    Computability.IsMartinLofRandom (MeasureTheory.realToCantor β) :=
  martinLofRandom_upward_closed_computablyLipschitzOpen hβ hred.to_computablyLipschitzOpen hMLα

end MartinLofUpwardClosure

/-! ### Schnorr randomness upward closure under `ComputablyLipschitzLocal` and witnesses -/

section SchnorrUpwardClosure

private def concatWordLists : List (List (List Bool)) → List (List Bool)
  | [] => []
  | L :: Ls => L ++ concatWordLists Ls

private lemma computable_concatWordLists : Computable concatWordLists := by
  refine (Primrec.list_rec Primrec.id (Primrec.const ([] : List (List Bool)))
    (Primrec.list_append.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).to₂).to_comp.of_eq fun Ls ↦ ?_
  induction Ls with | nil => rfl | cons L Ls ih => rw [concatWordLists, ← ih]; rfl

private lemma subset_cylinderListSet_concatWordLists {L : List (List Bool)} :
    ∀ {Ls : List (List (List Bool))}, L ∈ Ls →
      cylinderListSet L ⊆ cylinderListSet (concatWordLists Ls)
  | [], h => by simp at h
  | M :: Ms, h => by
    rw [concatWordLists, cylinderListSet_append]
    exact (List.mem_cons.mp h).elim (fun hM ↦ hM ▸ Set.subset_union_left)
      fun hmem ↦ (subset_cylinderListSet_concatWordLists hmem).trans Set.subset_union_right

private lemma fairCoinMeasure_cylinderListSet_concatWordLists_le {B : ℝ} (hB : 0 ≤ B) :
    ∀ {Ls : List (List (List Bool))},
      (∀ L ∈ Ls, (fairCoinMeasure (cylinderListSet L)).toReal ≤ B) →
      (fairCoinMeasure (cylinderListSet (concatWordLists Ls))).toReal ≤ (Ls.length : ℝ) * B
  | [], _ => by simp [concatWordLists]
  | L :: Ls, hle => by
    rw [concatWordLists, cylinderListSet_append, List.length_cons, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul]
    have hunion := measure_union_le (μ := fairCoinMeasure)
      (cylinderListSet L) (cylinderListSet (concatWordLists Ls))
    have hfin := ENNReal.add_ne_top.mpr ⟨fairCoinMeasure_cylinderListSet_ne_top L,
      fairCoinMeasure_cylinderListSet_ne_top (concatWordLists Ls)⟩
    have htoReal := (ENNReal.toReal_mono hfin hunion).trans_eq
      (ENNReal.toReal_add (fairCoinMeasure_cylinderListSet_ne_top L)
        (fairCoinMeasure_cylinderListSet_ne_top (concatWordLists Ls)))
    have hhead := hle L List.mem_cons_self
    have htail := fairCoinMeasure_cylinderListSet_concatWordLists_le hB
      fun M hM ↦ hle M (List.mem_cons_of_mem L hM)
    linarith

private lemma length_coveredWordsOfLength_le_two_pow (L : List (List Bool)) (N : ℕ) :
    (coveredWordsOfLength L N).length ≤ 2 ^ N := by
  rw [coveredWordsOfLength_def]; refine (List.length_filter_le _ _).trans ?_
  rw [← List.toFinset_card_of_nodup (nodup_wordsOfLength N), toFinset_wordsOfLength,
    card_stringsOfLength]

/-- Upward closure of Schnorr randomness under `ComputablyLipschitzLocal`: if `β ∈ [0, 1]`,
`ComputablyLipschitzLocal α β`, and `MeasureTheory.realToCantor α` is Schnorr random, then
`MeasureTheory.realToCantor β` is Schnorr random. -/
theorem schnorrRandom_upward_closed_computablyLipschitzLocal {α β : ℝ}
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) (hred : ComputablyLipschitzLocal α β)
    (hSchα : Computability.IsSchnorrRandom (MeasureTheory.realToCantor α)) :
    Computability.IsSchnorrRandom (MeasureTheory.realToCantor β) := by
  have hα_mem := mem_Ioo_zero_one_of_isSchnorrRandom_realToCantor hSchα
  have hα_ncomp := not_isComputableReal_of_isSchnorrRandom_realToCantor hSchα
  have hβ_ncomp : ¬ IsComputableReal β :=
    fun hβc ↦ hα_ncomp (hred.isComputableReal_of_isComputableReal hβ.1 hβc)
  have hβ_oo : β ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hβ.1 fun h0 ↦ hβ_ncomp (h0 ▸ isComputableReal_zero),
      lt_of_le_of_ne hβ.2 fun h1 ↦ hβ_ncomp (h1 ▸ isComputableReal_one)⟩
  obtain ⟨b, hbβ, f, ⟨K, hlip⟩, hfcomp, hfβ⟩ := computablyLipschitzLocal_iff.mp hred
  obtain ⟨M, hM⟩ := isType2ComputableOn_iff.mp hfcomp
  obtain ⟨ρ, hβρ, hρ_lt⟩ := exists_rat_btwn (lt_min hbβ hβ_oo.2)
  have hρ_pos : 0 ≤ ρ := Rat.cast_nonneg (K := ℝ).mp (hβ_oo.1.trans hβρ).le
  have hρ_le_b : (ρ : ℝ) ≤ b := hρ_lt.le.trans (min_le_left b 1)
  obtain ⟨cRat, hcRat⟩ := exists_rat_gt (K : ℝ)
  have hcRat_pos : 0 < cRat := Rat.cast_pos (K := ℝ).mp (lt_of_le_of_lt K.coe_nonneg hcRat)
  by_contra hnotSchβ
  obtain ⟨S, hS, hcapβ⟩ := not_isSchnorrRandom_iff_exists_totalSolovay.mp hnotSchβ
  let N (n : ℕ) : ℕ := maxLenList (S n)
  let C (n : ℕ) : List (List Bool) := coveredWordsOfLength (S n) (N n)
  let tol (n : ℕ) : ℕ := n + N n + 1
  have hN_comp : Computable N := primrec_maxLenList.to_comp.comp hS.computable
  have hC_comp : Computable C := primrec_coveredWordsOfLength.to_comp.comp hS.computable hN_comp
  have htol_comp : Computable tol :=
    Primrec.succ.to_comp.comp (Primrec.nat_add.to_comp.comp Computable.id hN_comp)
  let qClamp (τ : List Bool) : ℚ := min (wordLeftRat τ) ρ
  have hqClamp_comp : Computable qClamp :=
    computable_rat_min.comp computable_wordLeftRat (Computable.const ρ)
  have hqClamp_mem (τ : List Bool) : (qClamp τ : ℝ) ∈ Set.Icc 0 b :=
    ⟨Rat.cast_nonneg.mpr (le_min (wordLeftRat_nonneg τ) hρ_pos),
      (Rat.cast_le.mpr (min_le_right _ _)).trans hρ_le_b⟩
  obtain ⟨evalClamped, heval_comp, heval_dist⟩ := exists_computable_eval_rat_of_type2ComputesOn
    (α := ℕ × List Bool) hM
    (hqClamp_comp.comp (Computable.snd : Computable (Prod.snd : ℕ × List Bool → List Bool)))
    (htol_comp.comp (Computable.fst : Computable (Prod.fst : ℕ × List Bool → ℕ)))
    (fun p ↦ hqClamp_mem p.2)
  let rad (n : ℕ) : ℚ := cRat * (2 : ℚ) ^ (-(N n : ℤ)) + (2 : ℚ) ^ (-(tol n : ℤ))
  have hrad_pos (n : ℕ) : 0 < rad n := by dsimp only [rad]; positivity
  have hrad_comp : Computable rad := computable_rat_add.comp
    (computable_rat_mul.comp (Computable.const cRat) (computable_rat_pow2_neg_nat.comp hN_comp))
    (computable_rat_pow2_neg_nat.comp htol_comp)
  let T (n : ℕ) : List (List Bool) :=
    concatWordLists ((C n).map fun τ ↦ coverIntervalWords (evalClamped (n, τ)) (rad n))
  have hT_comp : Computable T := computable_concatWordLists.comp
    (Computable.list_map hC_comp (Computable₂.mk <| computable_coverIntervalWords.comp heval_comp
      (hrad_comp.comp (Computable.fst : Computable (Prod.fst : ℕ × List Bool → ℕ)))))
  let aSeq (n : ℕ) : ℚ := cylinderListMeasureRat (T n)
  let bMaj (n : ℕ) : ℚ := 4 * cRat * cylinderListMeasureRat (S n) + 2 * (2 : ℚ) ^ (-(n : ℤ))
  have ha_comp : Computable aSeq := computable_cylinderListMeasureRat.comp hT_comp
  have hb_comp : Computable bMaj := computable_rat_add.comp
    (computable_rat_mul.comp (Computable.const (4 * cRat))
      (computable_cylinderListMeasureRat.comp hS.computable))
    (computable_rat_mul.comp (Computable.const 2) computable_rat_pow2_neg_nat)
  have ha0 (n : ℕ) : 0 ≤ aSeq n := Rat.cast_nonneg (K := ℝ).mp
    (by rw [coe_cylinderListMeasureRat]; exact ENNReal.toReal_nonneg)
  have hab (n : ℕ) : aSeq n ≤ bMaj n := by
    refine Rat.cast_le (K := ℝ).mp ?_; rw [coe_cylinderListMeasureRat]
    have hrad_nn : (0 : ℝ) ≤ 4 * (rad n : ℝ) := by have := hrad_pos n; positivity
    have hmap_le := fairCoinMeasure_cylinderListSet_concatWordLists_le
      (Ls := (C n).map fun τ ↦ coverIntervalWords (evalClamped (n, τ)) (rad n)) hrad_nn fun L hL ↦
      let ⟨_, _, hEq⟩ := List.mem_map.mp hL
      hEq ▸ fairCoinMeasure_coverIntervalWords_le (hrad_pos n)
    rw [List.length_map] at hmap_le
    have hC_meas : ((C n).length : ℝ) * (2 : ℝ) ^ (-(N n : ℤ)) =
        (cylinderListMeasureRat (S n) : ℝ) := by
      rw [cylinderListMeasureRat_def]; dsimp only [C, N]; push_cast; rw [zpow_neg, zpow_natCast,
        inv_pow]
    have hC_len : ((C n).length : ℝ) ≤ (2 : ℝ) ^ (N n) := by
      exact_mod_cast length_coveredWordsOfLength_le_two_pow (S n) (N n)
    have htail : 4 * (((C n).length : ℝ) * (2 : ℝ) ^ (-(tol n : ℤ))) ≤ 2 * (2 : ℝ) ^ (-(n : ℤ)) :=
      (by gcongr : _ ≤ 4 * ((2 : ℝ) ^ (N n) * (2 : ℝ) ^ (-(tol n : ℤ)))).trans_eq <| by
        rw [← zpow_natCast (2 : ℝ) (N n), ← zpow_add₀ (by norm_num),
          show (N n : ℤ) + -(tol n : ℤ) = -(n : ℤ) - 1 by dsimp only [tol]; omega,
          zpow_sub₀ (by norm_num), zpow_one]; ring
    have hexpand : ((C n).length : ℝ) * (4 * (rad n : ℝ)) =
        4 * (cRat : ℝ) * (cylinderListMeasureRat (S n) : ℝ) +
          4 * (((C n).length : ℝ) * (2 : ℝ) ^ (-(tol n : ℤ))) := by
      rw [← hC_meas]; dsimp only [rad]; push_cast; ring
    have hb_cast : (bMaj n : ℝ) =
        4 * (cRat : ℝ) * (cylinderListMeasureRat (S n) : ℝ) + 2 * (2 : ℝ) ^ (-(n : ℤ)) := by
      dsimp only [bMaj]; push_cast; rfl
    dsimp only [T]; linarith
  have hb_hasSum : HasSum (fun n : ℕ ↦ (bMaj n : ℝ)) (((4 * cRat : ℚ) : ℝ) *
      (∑' n : ℕ, (fairCoinMeasure (cylinderListSet (S n))).toReal) + ((4 : ℚ) : ℝ)) := by
    have h1 := hS.summable_measure.hasSum.mul_left ((4 * cRat : ℚ) : ℝ)
    have h2 : HasSum (fun n : ℕ ↦ 2 * (2 : ℝ) ^ (-(n : ℤ))) ((4 : ℚ) : ℝ) := by
      simpa only [zpow_neg, zpow_natCast, inv_pow,
        show (2 : ℝ) * (1 - 2⁻¹)⁻¹ = ((4 : ℚ) : ℝ) by norm_num] using
        (hasSum_geometric_of_lt_one (r := (2 : ℝ)⁻¹) (by positivity) (by norm_num)).mul_left 2
    refine (h1.add h2).congr_fun fun n ↦ ?_
    rw [← coe_cylinderListMeasureRat]; dsimp only [bMaj]; push_cast; ring
  have hb_pt : cauchyRepReal.IsComputablePoint (∑' n : ℕ, (bMaj n : ℝ)) := by
    rw [hb_hasSum.tsum_eq, ← mem_computableRealSubring_iff]
    exact computableRealSubring.add_mem (computableRealSubring.mul_mem
      (mem_computableRealSubring_iff.mpr (isComputablePoint_cauchyRepReal_rat (4 * cRat)))
      (mem_computableRealSubring_iff.mpr hS.isComputablePoint_tsum))
      (mem_computableRealSubring_iff.mpr (isComputablePoint_cauchyRepReal_rat 4))
  obtain ⟨ha_sum, ha_pt⟩ :=
    isComputablePoint_cauchyRepReal_tsum_of_le ha_comp hb_comp ha0 hab hb_hasSum.summable hb_pt
  have ha_eq : (fun n : ℕ ↦ (aSeq n : ℝ)) =
      fun n : ℕ ↦ (fairCoinMeasure (cylinderListSet (T n))).toReal :=
    funext fun n ↦ coe_cylinderListMeasureRat (T n)
  rw [ha_eq] at ha_sum ha_pt
  have hT_test : IsTotalSolovayTest T := isTotalSolovayTest_iff.mpr ⟨hT_comp, ha_sum, ha_pt⟩
  have hT_cap : CapturesTotalSolovay T (realToCantor α) := by
    rw [capturesTotalSolovay_iff_forall_exists_ge]; intro M₀
    obtain ⟨n, hn, hβ_mem⟩ := capturesTotalSolovay_iff_forall_exists_ge.mp hcapβ M₀
    have hC_eq : cylinderListSet (S n) = cylinderListSet (C n) := by
      rw [cylinderListSet_def, cylinderListSet_def]
      exact biUnion_wordCylinder_eq_coveredWordsOfLength_maxLenList (S n)
    rw [hC_eq] at hβ_mem
    obtain ⟨τ, hτ_mem, hβ_cyl⟩ := mem_cylinderListSet_iff.mp hβ_mem
    have hτ_len := length_mem_coveredWordsOfLength hτ_mem
    obtain ⟨hwl_le, hwl_gt⟩ := realToCantor_mem_wordLeftRat_bounds ⟨hβ_oo.1.le, hβ_oo.2⟩ hβ_cyl
    have hq_eq : qClamp τ = wordLeftRat τ :=
      min_eq_left (Rat.cast_le (K := ℝ).mp (hwl_le.trans hβρ.le))
    have hdist_rad : |α - (evalClamped (n, τ) : ℝ)| < (rad n : ℝ) := by
      have h1 := lipschitz_solovay_dist hlip hfβ hwl_le
      have h2 : |f (wordLeftRat τ : ℝ) - (evalClamped (n, τ) : ℝ)| <
          (2 : ℝ) ^ (-(tol n : ℤ)) := by simpa only [hq_eq] using heval_dist (n, τ)
      have hsub_lt : β - (wordLeftRat τ : ℝ) < (2 : ℝ) ^ (-(N n : ℤ)) := by
        rw [← hτ_len]; linarith
      have hmul : (K : ℝ) * (β - (wordLeftRat τ : ℝ)) < (cRat : ℝ) * (2 : ℝ) ^ (-(N n : ℤ)) :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_right hcRat.le (sub_nonneg.mpr hwl_le))
          (mul_lt_mul_of_pos_left hsub_lt (Rat.cast_pos.mpr hcRat_pos))
      have htri := abs_sub_le α (f (wordLeftRat τ : ℝ)) (evalClamped (n, τ) : ℝ)
      dsimp only [rad]; push_cast; linarith
    refine ⟨n, hn, subset_cylinderListSet_concatWordLists (List.mem_map_of_mem hτ_mem) ?_⟩
    exact realToCantor_mem_coverIntervalWords hα_mem (hrad_pos n) hdist_rad
  exact isSchnorrRandom_iff_forall_totalSolovay.mp hSchα T hT_test hT_cap

/-- Intended-domain existence witness: there exists a real `α ∈ (0, 1)` whose binary expansion
`MeasureTheory.realToCantor α` is Martin-Löf random. -/
theorem exists_isMartinLofRandom_realToCantor :
    ∃ α : ℝ, Computability.IsMartinLofRandom (MeasureTheory.realToCantor α) := by
  let A : Set (ℕ → Bool) := {X | IsMartinLofRandom X}
  let B : Set (ℕ → Bool) := (realToCantor '' Set.Icc (0 : ℝ) 1)ᶜ
  have hB_zero : fairCoinMeasure B = 0 := by
    rw [show B = ⋃ X ∈ B, ({X} : Set (ℕ → Bool)) from (Set.biUnion_of_singleton B).symm]
    exact (measure_biUnion_null_iff countable_compl_image_realToCantor_Icc).mpr
      fun X _ ↦ fairCoinMeasure_singleton X
  have hne : (A ∩ Bᶜ).Nonempty := by
    by_contra hemp
    have hsub : A ⊆ B := fun X hXA ↦ by
      by_contra hXB; exact (Set.not_nonempty_iff_eq_empty.mp hemp).subset ⟨hXA, hXB⟩
    have hle := measure_mono (μ := fairCoinMeasure) hsub
    rw [fairCoinMeasure_isMartinLofRandom, hB_zero] at hle
    exact one_ne_zero (nonpos_iff_eq_zero.mp hle)
  obtain ⟨X, hX_ML, hX_img⟩ := hne; obtain ⟨α, -, rfl⟩ := not_not.mp hX_img; exact ⟨α, hX_ML⟩

/-- Intended-domain existence witness: there exists a real `α ∈ (0, 1)` whose binary expansion
`MeasureTheory.realToCantor α` is Schnorr random. -/
theorem exists_isSchnorrRandom_realToCantor :
    ∃ α : ℝ, Computability.IsSchnorrRandom (MeasureTheory.realToCantor α) :=
  let ⟨α, hα⟩ := exists_isMartinLofRandom_realToCantor; ⟨α, hα.isSchnorrRandom⟩

/-- Intended-domain non-vacuity witness: there exist distinct reals `α ≠ β` in `(0, 1)` with
`ComputablyLipschitzLocal α β` such that both `MeasureTheory.realToCantor α` and
`MeasureTheory.realToCantor β` are Martin-Löf random (and hence Schnorr random). -/
theorem exists_nonidentity_mlRandom_computablyLipschitzLocal :
    ∃ α β : ℝ, α ≠ β ∧ β ∈ Set.Ioo (0 : ℝ) 1 ∧ ComputablyLipschitzLocal α β ∧
      Computability.IsMartinLofRandom (MeasureTheory.realToCantor α) ∧
      Computability.IsMartinLofRandom (MeasureTheory.realToCantor β) := by
  obtain ⟨α, hMLα⟩ := exists_isMartinLofRandom_realToCantor
  have hα := mem_Ioo_zero_one_of_isMartinLofRandom_realToCantor hMLα
  let β : ℝ := (α + 1) / 2
  have hβ : β ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by dsimp only [β]; linarith [hα.1], by dsimp only [β]; linarith [hα.2]⟩
  let f (x : ℝ) : ℝ := 2 * x - 1
  have hlip : LipschitzWith 2 f := lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ by
    simp only [f, Real.dist_eq, NNReal.coe_ofNat]
    rw [show 2 * x - 1 - (2 * y - 1) = 2 * (x - y) by ring, abs_mul, abs_of_pos two_pos]
  have hf_comp : IsType2ComputableOn f (Set.Icc 0 2) :=
    ((isType2ComputableOn_rat 2 (Set.Icc 0 2)).mul (isType2ComputableOn_id (Set.Icc 0 2))).sub
      (isType2ComputableOn_rat 1 (Set.Icc 0 2)) |>.congr fun x _ ↦ by dsimp only [f, id]; norm_num
  have hred : ComputablyLipschitzLocal α β := computablyLipschitzLocal_iff.mpr
    ⟨2, by linarith [hβ.2], f, ⟨2, hlip⟩, hf_comp, by dsimp only [f, β]; ring⟩
  exact ⟨α, β, by dsimp only [β]; linarith [hα.2], hβ, hred, hMLα,
    martinLofRandom_upward_closed_computablyLipschitzLocal ⟨hβ.1.le, hβ.2.le⟩ hred hMLα⟩

private lemma computablyLipschitzLocal_add_one (α : ℝ) : ComputablyLipschitzLocal α (α + 1) := by
  have hlip : LipschitzWith 1 (fun x : ℝ ↦ x - 1) :=
    lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ by simp [Real.dist_eq]
  have hf : IsType2ComputableOn (fun x : ℝ ↦ x - 1) (Set.Icc 0 (α + 2)) :=
    ((isType2ComputableOn_id _).sub (isType2ComputableOn_rat 1 _)).congr fun _ _ ↦ by simp
  exact computablyLipschitzLocal_iff.mpr ⟨α + 2, by linarith, _, ⟨1, hlip⟩, hf, by ring⟩

/-- Boundary sharpness at `β = 0` for `martinLofRandom_upward_closed_computablyLipschitzOpen`. -/
theorem counterexample_mlRandom_computablyLipschitzOpen_at_zero :
    ∃ α : ℝ, Computability.IsMartinLofRandom (MeasureTheory.realToCantor α) ∧
      ComputablyLipschitzOpen α 0 ∧
      ¬ Computability.IsMartinLofRandom (MeasureTheory.realToCantor 0) :=
  let ⟨α, hMLα⟩ := exists_isMartinLofRandom_realToCantor
  ⟨α, hMLα, computablyLipschitzOpen_of_nonpos α le_rfl,
    not_isMartinLofRandom_of_isComputableReal isComputableReal_zero⟩

/-- Boundary sharpness at `β > 1` for `martinLofRandom_upward_closed_computablyLipschitzOpen`. -/
theorem counterexample_mlRandom_computablyLipschitzOpen_gt_one :
    ∃ α β : ℝ, 1 < β ∧ Computability.IsMartinLofRandom (MeasureTheory.realToCantor α) ∧
      ComputablyLipschitzOpen α β ∧
      ¬ Computability.IsMartinLofRandom (MeasureTheory.realToCantor β) := by
  obtain ⟨α, hMLα⟩ := exists_isMartinLofRandom_realToCantor
  have hα := mem_Ioo_zero_one_of_isMartinLofRandom_realToCantor hMLα
  exact ⟨α, α + 1, by linarith [hα.1], hMLα,
    (computablyLipschitzLocal_add_one α).to_computablyLipschitzOpen,
    not_isMartinLofRandom_of_computable ((Computable.const true).of_eq fun n ↦
      (realToCantor_of_one_le (by linarith [hα.1]) n).symm)⟩

/-- Boundary sharpness at `β < 0` for `schnorrRandom_upward_closed_computablyLipschitzLocal`. -/
theorem counterexample_schnorrRandom_computablyLipschitzLocal_lt_zero :
    ∃ α β : ℝ, β < 0 ∧ Computability.IsSchnorrRandom (MeasureTheory.realToCantor α) ∧
      ComputablyLipschitzLocal α β ∧
      ¬ Computability.IsSchnorrRandom (MeasureTheory.realToCantor β) :=
  let ⟨α, hSchα⟩ := exists_isSchnorrRandom_realToCantor
  ⟨α, -1, by norm_num, hSchα, computablyLipschitzLocal_of_neg α (by norm_num),
    not_isSchnorrRandom_of_isComputableReal (by simpa using isComputableReal_rat (-1))⟩

/-- Boundary sharpness at `β > 1` for `schnorrRandom_upward_closed_computablyLipschitzLocal`. -/
theorem counterexample_schnorrRandom_computablyLipschitzLocal_gt_one :
    ∃ α β : ℝ, 1 < β ∧ Computability.IsSchnorrRandom (MeasureTheory.realToCantor α) ∧
      ComputablyLipschitzLocal α β ∧
      ¬ Computability.IsSchnorrRandom (MeasureTheory.realToCantor β) := by
  obtain ⟨α, hSchα⟩ := exists_isSchnorrRandom_realToCantor
  have hα := mem_Ioo_zero_one_of_isSchnorrRandom_realToCantor hSchα
  exact ⟨α, α + 1, by linarith [hα.1], hSchα, computablyLipschitzLocal_add_one α,
    not_isSchnorrRandom_of_computable ((Computable.const true).of_eq fun n ↦
      (realToCantor_of_one_le (by linarith [hα.1]) n).symm)⟩

end SchnorrUpwardClosure

end Papers.arxiv_2410_15563
