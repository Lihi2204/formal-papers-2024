module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomer Adar, Eldar Fischer, Amit Levi,
   "Improved Bounds for High-Dimensional Equivalence and Product Testing using Subcube Queries",
   arXiv:2408.02347, https://arxiv.org/abs/2408.02347. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_02347.Defs

import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Filter
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-Bit Divergences, Chain Rules, and KL-to-Chi-Square Bounds

This module proves the single-bit divergence properties, Observation 4.1, the slice-wise TV bound,
the KL-divergence chain rules, the folklore KL bounds, and Lemma 4.5 from Section 4 and
Subsection 4.1 of `arXiv:2408.02347`:

- `singleBitTVDiv`, `singleBitChiSqDiv`: `SingleBitDivergence` instances (`main.tex:349`).
- `slicewiseChiSq_self`: Observation `obs:closeness-linearithmic-fd-completeness` (`main.tex:365`).
- `tvDist_le_slicewiseTV`: slice-wise TV upper bound `d_TV(τ, μ) ≤ Δ_TV(τ, μ)` (`main.tex:358`).
- `klDivNat_chain_rule`, `klDiv_chain_rule`: repaired basic chain rule (`main.tex:426`), paired
  with `basic_chain_rule_literal_counterexample` refuting the literal `x ~ X(τ)` typo at
  `main.tex:427`.
- `klDivNat_eq_slicewiseKLNat`, `klDiv_eq_slicewiseKL`: repeated chain rule
  (`lemma:chain-rule-dkl-01n`, `main.tex:430`).
- `singleBitKLNat_le_sq_div`, `singleBitKLNat_mul_le`: folklore KL upper bounds (`main.tex:440`,
  `lemma:KL-bound-aq-q`, `main.tex:443`), paired with `singleBitKL_base2_literal_counterexample`.
- `singleBitChiSq_ge_klNat_div_log`, `singleBitChiSq_ge_kl_div_logb`:
  `lemma:chi-square-pseudolinear-with-dkl` (`main.tex:450`).
-/

public section

namespace Papers.arxiv_2408_02347

open Cslib
open scoped ENNReal

/-! ### Single-bit divergence instances (`main.tex:342-350`) -/

/-- `singleBitTV` is a `SingleBitDivergence`. -/
def singleBitTVDiv : SingleBitDivergence where
  toFun := singleBitTV
  nonneg _ _ _ _ := by rw [singleBitTV_eq_abs]; exact abs_nonneg _
  eq_zero_iff p q _ _ := by rw [singleBitTV_eq_abs, abs_eq_zero, sub_eq_zero]
  mono_le p' p q q' _ _ hp hpq hq := by
    rw [singleBitTV_eq_abs, singleBitTV_eq_abs, abs_of_nonpos (sub_nonpos.mpr hpq),
      abs_of_nonpos (sub_nonpos.mpr (le_trans hp (le_trans hpq hq)))]
    linarith
  mono_ge p' p q q' _ _ hp hpq hq := by
    rw [singleBitTV_eq_abs, singleBitTV_eq_abs, abs_of_nonneg (sub_nonneg.mpr hpq),
      abs_of_nonneg (sub_nonneg.mpr (le_trans hp (le_trans hpq hq)))]
    linarith

/-- Symmetric `singleBitChiSq` is symmetric. -/
theorem singleBitChiSq_symm (p q : ℝ) : singleBitChiSq p q = singleBitChiSq q p := by
  rw [singleBitChiSq_eq_div, singleBitChiSq_eq_div]
  have h1 : (p - q) ^ 2 = (q - p) ^ 2 := by ring
  have h2 : p + q = q + p := add_comm p q
  rw [h1, h2]

/-- Symmetric `singleBitChiSq` is invariant under `p ↦ 1 - p`. -/
theorem singleBitChiSq_one_sub (p q : ℝ) :
    singleBitChiSq (1 - p) (1 - q) = singleBitChiSq p q := by
  rw [singleBitChiSq_eq_div, singleBitChiSq_eq_div]
  have h1 : (1 - p - (1 - q)) ^ 2 = (p - q) ^ 2 := by ring
  have h2 : (1 - p + (1 - q)) * (2 - (1 - p + (1 - q))) = (p + q) * (2 - (p + q)) := by ring
  rw [h1, h2]

/-- `singleBitChiSq p p = 0`. -/
@[simp] theorem singleBitChiSq_self (p : ℝ) : singleBitChiSq p p = 0 := by
  rw [singleBitChiSq_eq_div]
  simp

/-- On `[0, 1]²`, `0 ≤ singleBitChiSq p q`. -/
theorem singleBitChiSq_nonneg {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ singleBitChiSq p q := by
  rw [singleBitChiSq_eq_div]
  have h1 : 0 ≤ p + q := by linarith [hp.1, hq.1]
  have h2 : 0 ≤ 2 - (p + q) := by linarith [hp.2, hq.2]
  positivity

/-- On `[0, 1]²`, `singleBitChiSq p q ≤ 1`. -/
theorem singleBitChiSq_le_one {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) : singleBitChiSq p q ≤ 1 := by
  rw [singleBitChiSq_eq_div]
  by_cases hpq : p = q
  · subst hpq; simp
  · have hpos : 0 < (p + q) * (2 - (p + q)) := by
      have h1 : 0 < p + q := by
        rcases eq_or_lt_of_le hp.1 with rfl | hpl
        · rcases eq_or_lt_of_le hq.1 with rfl | hql
          · exact absurd rfl hpq
          · linarith
        · linarith [hq.1]
      have h2 : 0 < 2 - (p + q) := by
        rcases eq_or_lt_of_le hp.2 with hpe | hpl
        · rcases eq_or_lt_of_le hq.2 with hqe | hql
          · exact absurd (hpe.trans hqe.symm) hpq
          · linarith
        · linarith [hq.2]
      exact mul_pos h1 h2
    rw [div_le_one hpos]
    nlinarith [hp.1, hp.2, hq.1, hq.2]

/-- On `[0, 1]²`, `singleBitChiSq p q = 0 ↔ p = q`. -/
theorem singleBitChiSq_eq_zero_iff {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) : singleBitChiSq p q = 0 ↔ p = q := by
  constructor
  · intro h
    by_contra hpq
    have hpos : 0 < (p + q) * (2 - (p + q)) := by
      have h1 : 0 < p + q := by
        rcases eq_or_lt_of_le hp.1 with rfl | hpl
        · rcases eq_or_lt_of_le hq.1 with rfl | hql
          · exact absurd rfl hpq
          · linarith
        · linarith [hq.1]
      have h2 : 0 < 2 - (p + q) := by
        rcases eq_or_lt_of_le hp.2 with hpe | hpl
        · rcases eq_or_lt_of_le hq.2 with hqe | hql
          · exact absurd (hpe.trans hqe.symm) hpq
          · linarith
        · linarith [hq.2]
      exact mul_pos h1 h2
    rw [singleBitChiSq_eq_div] at h
    have hnum : (p - q) ^ 2 = 0 := (div_eq_zero_iff.mp h).resolve_right (ne_of_gt hpos)
    exact hpq (sub_eq_zero.mp (sq_eq_zero_iff.mp hnum))
  · rintro rfl; exact singleBitChiSq_self p

private theorem singleBitChiSq_mono_right {p q₁ q₂ : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq₂ : q₂ ≤ 1) (hpq₁ : p ≤ q₁) (hq₁₂ : q₁ ≤ q₂) :
    singleBitChiSq p q₁ ≤ singleBitChiSq p q₂ := by
  by_cases h1 : p = q₁
  · subst h1
    rw [singleBitChiSq_self]
    exact singleBitChiSq_nonneg hp ⟨le_trans hp.1 hq₁₂, hq₂⟩
  · have hq₁_gt : p < q₁ := lt_of_le_of_ne hpq₁ h1
    have hq₂_gt : p < q₂ := lt_of_lt_of_le hq₁_gt hq₁₂
    have hd1 : 0 < (p + q₁) * (2 - (p + q₁)) :=
      mul_pos (by linarith [hp.1]) (by linarith [hp.2])
    have hd2 : 0 < (p + q₂) * (2 - (p + q₂)) :=
      mul_pos (by linarith [hp.1]) (by linarith [hp.2])
    rw [singleBitChiSq_eq_div, singleBitChiSq_eq_div, div_le_div_iff₀ hd1 hd2]
    have hident :
        (p - q₂) ^ 2 * ((p + q₁) * (2 - (p + q₁))) -
          (p - q₁) ^ 2 * ((p + q₂) * (2 - (p + q₂))) =
          (q₂ - q₁) * (2 * p * (q₂ - p) * (2 - p - q₁) +
            (2 - 2 * p) * (q₁ - p) * (p + q₂)) := by ring
    have hnonneg :
        0 ≤ (q₂ - q₁) * (2 * p * (q₂ - p) * (2 - p - q₁) +
          (2 - 2 * p) * (q₁ - p) * (p + q₂)) := by
      have h0 : 0 ≤ q₂ - q₁ := sub_nonneg.mpr hq₁₂
      have ha : 0 ≤ 2 * p := by linarith [hp.1]
      have hb : 0 ≤ 2 - 2 * p := by linarith [hp.2]
      have hc : 0 ≤ q₂ - p := by linarith
      have hd : 0 ≤ 2 - p - q₁ := by linarith [hp.2]
      have he : 0 ≤ q₁ - p := by linarith
      have hf : 0 ≤ p + q₂ := by linarith [hp.1]
      positivity
    linarith

/-- `singleBitChiSq` is a `SingleBitDivergence` (`main.tex:349`). -/
noncomputable def singleBitChiSqDiv : SingleBitDivergence where
  toFun := singleBitChiSq
  nonneg _ _ hp hq := singleBitChiSq_nonneg hp hq
  eq_zero_iff _ _ hp hq := singleBitChiSq_eq_zero_iff hp hq
  mono_le p' p q q' hp' hq' hp hpq hq := by
    have hpI : p ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans hp'.1 hp, le_trans (le_trans hpq hq) hq'.2⟩
    have hqI : q ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans hpI.1 hpq, le_trans hq hq'.2⟩
    have step1 : singleBitChiSq p q ≤ singleBitChiSq p' q := by
      rw [← singleBitChiSq_one_sub p q, ← singleBitChiSq_one_sub p' q,
        singleBitChiSq_symm (1 - p) (1 - q), singleBitChiSq_symm (1 - p') (1 - q)]
      exact singleBitChiSq_mono_right (p := 1 - q) (q₁ := 1 - p) (q₂ := 1 - p')
        ⟨by linarith [hqI.2], by linarith [hqI.1]⟩ (by linarith [hp'.1])
        (by linarith) (by linarith)
    exact le_trans step1 (singleBitChiSq_mono_right hp' hq'.2 (le_trans hp hpq) hq)
  mono_ge p' p q q' hp' hq' hp hpq hq := by
    rw [singleBitChiSq_symm q p, singleBitChiSq_symm q' p']
    have hpI : p ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans hp'.1 hp, le_trans (le_trans hpq hq) hq'.2⟩
    have hqI : q ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans hpI.1 hpq, le_trans hq hq'.2⟩
    have step1 : singleBitChiSq p q ≤ singleBitChiSq p' q := by
      rw [← singleBitChiSq_one_sub p q, ← singleBitChiSq_one_sub p' q,
        singleBitChiSq_symm (1 - p) (1 - q), singleBitChiSq_symm (1 - p') (1 - q)]
      exact singleBitChiSq_mono_right (p := 1 - q) (q₁ := 1 - p) (q₂ := 1 - p')
        ⟨by linarith [hqI.2], by linarith [hqI.1]⟩ (by linarith [hp'.1])
        (by linarith) (by linarith)
    exact le_trans step1 (singleBitChiSq_mono_right hp' hq'.2 (le_trans hp hpq) hq)

/-- Underlying function of `singleBitChiSqDiv` is `singleBitChiSq`. -/
@[simp] theorem singleBitChiSqDiv_toFun (p q : ℝ) :
    singleBitChiSqDiv.toFun p q = singleBitChiSq p q := by rfl

/-! ### Observation 4.1 (`obs:closeness-linearithmic-fd-completeness`, `main.tex:365`) -/

/-- For any single-bit divergence `d`, `Δ_d(τ, τ) = 0`. -/
theorem slicewiseDiv_self (d : SingleBitDivergence) {n : ℕ} (τ : PMF (Fin n → Bool)) :
    slicewiseDiv d.toFun τ τ = 0 := by
  rw [slicewiseDiv_eq_sum]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun w _ => ?_
  have hmem := prefixCondBitProb_mem_Icc τ i w
  rw [(d.eq_zero_iff _ _ hmem hmem).mpr rfl, mul_zero]

/-- **Observation 4.1** (`obs:closeness-linearithmic-fd-completeness`, `main.tex:365`):
If `τ = μ`, then `Δ_{χ²}(τ, μ) = 0`. -/
theorem slicewiseChiSq_self {n : ℕ} {τ μ : PMF (Fin n → Bool)} (h : τ = μ) :
    slicewiseDiv singleBitChiSq τ μ = 0 := by
  subst h
  exact slicewiseDiv_self singleBitChiSqDiv τ

/-! ### Prefix-factorization helpers for `{0, 1}^n` -/

/-- Two distributions on `Fin 0 → Bool` are equal. -/
theorem pmf_fin_zero_eq (τ μ : PMF (Fin 0 → Bool)) : τ = μ := by
  ext x
  have hval : ∀ p : PMF (Fin 0 → Bool), p x = 1 := by
    intro p
    have h1 := p.tsum_coe
    rw [tsum_fintype, Fintype.sum_eq_single x (fun y hy => absurd (Subsingleton.elim y x) hy)] at h1
    exact h1
  rw [hval τ, hval μ]

private theorem condDist_congr_set {α : Type*} (μ : PMF α) {B B' : Set α} (hBB' : B = B')
    (hB : ∃ x ∈ B, x ∈ μ.support) (hB' : ∃ x ∈ B', x ∈ μ.support) :
    condDist μ B hB = condDist μ B' hB' := by
  subst hBB'
  rfl

/-- Prefix event at `j.castSucc` pulls back along `Fin.init`. -/
theorem prefixEvent_castSucc {n : ℕ} (j : Fin n) (w : Fin (n + 1) → Bool) :
    prefixEvent j.castSucc.val w =
      Fin.init ⁻¹' prefixEvent j.val (Fin.init w) := by
  ext x
  simp only [Set.mem_preimage, mem_prefixEvent_iff, Fin.val_castSucc, Fin.init]
  constructor
  · intro h k hk
    exact h k.castSucc (by simpa using hk)
  · intro h k hk
    exact h ⟨k.val, lt_trans hk j.isLt⟩ hk

/-- Prefix event at `Fin.last n` fixes `Fin.init`. -/
theorem prefixEvent_last {n : ℕ} (w : Fin (n + 1) → Bool) :
    prefixEvent (Fin.last n).val w = {x | Fin.init x = Fin.init w} := by
  ext x
  simp only [mem_prefixEvent_iff, Fin.val_last, Set.mem_ofPred_eq, funext_iff, Fin.init]
  constructor
  · intro h j
    exact h j.castSucc j.isLt
  · intro h k hk
    exact h ⟨k.val, hk⟩

/-- Conditional bit probability at `j.castSucc` agrees with that of `μ.map Fin.init`. -/
theorem prefixCondBitProb_castSucc {n : ℕ} (μ : PMF (Fin (n + 1) → Bool))
    (j : Fin n) (w : Fin (n + 1) → Bool) :
    prefixCondBitProb μ j.castSucc w =
      prefixCondBitProb (μ.map Fin.init) j (Fin.init w) := by
  classical
  have hev := prefixEvent_castSucc j w
  by_cases h1 : ∃ x ∈ prefixEvent j.castSucc.val w, x ∈ μ.support
  · have h2 : ∃ u ∈ prefixEvent j.val (Fin.init w), u ∈ (μ.map Fin.init).support := by
      rcases h1 with ⟨x, hx, hxs⟩
      refine ⟨Fin.init x, ?_, by rw [PMF.mem_support_map_iff]; exact ⟨x, hxs, rfl⟩⟩
      rwa [hev] at hx
    rw [prefixCondBitProb_of_some (prefixCondBit_of_exists μ j.castSucc w h1),
      prefixCondBitProb_of_some (prefixCondBit_of_exists (μ.map Fin.init) j (Fin.init w) h2)]
    rw [condDist_eq_filter, condDist_eq_filter]
    have h1' : ∃ x ∈ Fin.init ⁻¹' prefixEvent j.val (Fin.init w), x ∈ μ.support := by
      rcases h1 with ⟨x, hx, hxs⟩
      exact ⟨x, by rwa [← hev], hxs⟩
    have hfilt :
        (μ.map Fin.init).filter (prefixEvent j.val (Fin.init w)) h2 =
          (μ.filter (prefixEvent j.castSucc.val w) h1).map Fin.init := by
      rw [Cslib.Probability.PMF.filter_map μ Fin.init _ h2 h1']
      congr 1
      have hcongr := condDist_congr_set μ hev h1 h1'
      rw [condDist_eq_filter, condDist_eq_filter] at hcongr
      exact hcongr.symm
    rw [hfilt, PMF.map_comp]
    rfl
  · have h2 : ¬∃ u ∈ prefixEvent j.val (Fin.init w), u ∈ (μ.map Fin.init).support := by
      rintro ⟨u, hu, hus⟩
      rw [PMF.mem_support_map_iff] at hus
      rcases hus with ⟨x, hxs, rfl⟩
      exact h1 ⟨x, by rwa [hev], hxs⟩
    rw [prefixCondBitProb_of_none (prefixCondBit_of_not_exists μ j.castSucc w h1),
      prefixCondBitProb_of_none (prefixCondBit_of_not_exists (μ.map Fin.init) j (Fin.init w) h2)]

/-- `prefixCondBitProb` depends only on the strict prefix `j < i`. -/
theorem prefixCondBitProb_congr_prefix {n : ℕ} (μ : PMF (Fin n → Bool))
    (i : Fin n) {x y : Fin n → Bool}
    (hxy : ∀ j : Fin n, j.val < i.val → x j = y j) :
    prefixCondBitProb μ i x = prefixCondBitProb μ i y := by
  have hev : prefixEvent i.val x = prefixEvent i.val y := by
    ext z
    simp only [mem_prefixEvent_iff]
    exact ⟨fun h j hj => (h j hj).trans (hxy j hj),
      fun h j hj => (h j hj).trans (hxy j hj).symm⟩
  by_cases h : ∃ z ∈ prefixEvent i.val x, z ∈ μ.support
  · have hy : ∃ z ∈ prefixEvent i.val y, z ∈ μ.support := by rwa [← hev]
    rw [prefixCondBitProb_of_some (prefixCondBit_of_exists μ i x h),
      prefixCondBitProb_of_some (prefixCondBit_of_exists μ i y hy),
      condDist_congr_set μ hev h hy]
  · have hy : ¬∃ z ∈ prefixEvent i.val y, z ∈ μ.support := by rwa [← hev]
    rw [prefixCondBitProb_of_none (prefixCondBit_of_not_exists μ i x h),
      prefixCondBitProb_of_none (prefixCondBit_of_not_exists μ i y hy)]

private theorem map_init_apply_eq_outerMeasure_prefixEvent_last {n : ℕ}
    (μ : PMF (Fin (n + 1) → Bool)) (w : Fin (n + 1) → Bool) :
    (μ.map Fin.init) (Fin.init w) = μ.toOuterMeasure (prefixEvent (Fin.last n).val w) := by
  classical
  rw [PMF.map_apply, PMF.toOuterMeasure_apply]
  refine tsum_congr fun x => ?_
  rw [prefixEvent_last]
  by_cases h : Fin.init x = Fin.init w
  · simp [h]
  · simp [h, Ne.symm h]

/-- Conditional probability of the last bit equals the joint mass divided by the prefix mass. -/
theorem prefixCondBitProb_last_eq_div {n : ℕ} (μ : PMF (Fin (n + 1) → Bool))
    (u : Fin n → Bool) (b : Bool) (hu : u ∈ (μ.map Fin.init).support) :
    prefixCondBitProb μ (Fin.last n) (Fin.snoc u b) =
      (μ (Fin.snoc u true)).toReal / ((μ.map Fin.init) u).toReal := by
  classical
  have hinit : Fin.init (Fin.snoc u b : Fin (n + 1) → Bool) = u := by
    ext j; simp [Fin.init]
  have hex : ∃ x ∈ prefixEvent (Fin.last n).val (Fin.snoc u b), x ∈ μ.support := by
    rw [PMF.mem_support_map_iff] at hu
    rcases hu with ⟨x, hxs, hxu⟩
    exact ⟨x, by rw [prefixEvent_last, hinit]; exact hxu, hxs⟩
  rw [prefixCondBitProb_of_some (prefixCondBit_of_exists μ (Fin.last n) (Fin.snoc u b) hex)]
  rw [PMF.map_apply, tsum_eq_single (Fin.snoc u true : Fin (n + 1) → Bool)]
  · have hmem : (Fin.snoc u true : Fin (n + 1) → Bool) ∈
        prefixEvent (Fin.last n).val (Fin.snoc u b) := by
      rw [mem_prefixEvent_iff]
      intro j hj
      have hjeq : j = Fin.castSucc ⟨j.val, hj⟩ := Fin.ext rfl
      rw [hjeq, Fin.snoc_castSucc, Fin.snoc_castSucc]
    rw [ite_eq_left (by simp [Fin.snoc_last]),
      condDist_apply_toReal_of_mem _ _ hex hmem,
      ← map_init_apply_eq_outerMeasure_prefixEvent_last, hinit]
  · intro x hx
    by_cases hlast : true = x (Fin.last n)
    · rw [ite_eq_left hlast]
      have hnot : x ∉ prefixEvent (Fin.last n).val (Fin.snoc u b) := by
        rw [prefixEvent_last, hinit]
        intro hinitx
        apply hx
        have hsn := Fin.snoc_init_self x
        rw [hinitx, ← hlast] at hsn
        exact hsn.symm
      rw [PMF.apply_eq_zero_iff]
      intro hmem
      exact hnot ((mem_support_condDist_iff _ _ _).mp hmem).1
    · rw [ite_eq_right hlast]

/-- Conditional probability of the last bit is `0` when the prefix has zero mass. -/
theorem prefixCondBitProb_last_eq_zero_of_notMem {n : ℕ} (μ : PMF (Fin (n + 1) → Bool))
    (u : Fin n → Bool) (b : Bool) (hu : u ∉ (μ.map Fin.init).support) :
    prefixCondBitProb μ (Fin.last n) (Fin.snoc u b) = 0 := by
  classical
  have hinit : Fin.init (Fin.snoc u b : Fin (n + 1) → Bool) = u := by
    ext j; simp [Fin.init]
  have hnot : ¬∃ x ∈ prefixEvent (Fin.last n).val (Fin.snoc u b), x ∈ μ.support := by
    rintro ⟨x, hx, hxs⟩
    rw [prefixEvent_last, hinit] at hx
    exact hu (by rw [PMF.mem_support_map_iff]; exact ⟨x, hxs, hx⟩)
  exact prefixCondBitProb_of_none (prefixCondBit_of_not_exists μ (Fin.last n) (Fin.snoc u b) hnot)

/-- Reindex a sum over `Fin (n + 1) → Bool` by prefix `u : Fin n → Bool` and last bit `b : Bool`. -/
theorem sum_fin_succ_bool {n : ℕ} {M : Type*} [AddCommMonoid M]
    (f : (Fin (n + 1) → Bool) → M) :
    ∑ x : Fin (n + 1) → Bool, f x =
      ∑ u : Fin n → Bool, (f (Fin.snoc u true) + f (Fin.snoc u false)) := by
  have heq :
      ∑ x : Fin (n + 1) → Bool, f x =
        ∑ p : Bool × (Fin n → Bool), f (Fin.snoc p.2 p.1) := by
    refine Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (n + 1) => Bool)).symm _ _ fun x => ?_
    simp [Fin.snocEquiv]
  rw [heq, Fintype.sum_prod_type_right]
  exact Finset.sum_congr rfl fun u _ => Fintype.sum_bool _

/-- Marginal probability of a prefix `u` equals the sum of its two one-bit extensions. -/
theorem map_init_apply_toReal_eq_add {n : ℕ} (μ : PMF (Fin (n + 1) → Bool))
    (u : Fin n → Bool) :
    ((μ.map Fin.init) u).toReal = (μ (Fin.snoc u true)).toReal + (μ (Fin.snoc u false)).toReal := by
  classical
  have h : (μ.map Fin.init) u = μ (Fin.snoc u true) + μ (Fin.snoc u false) := by
    rw [PMF.map_apply, tsum_fintype, sum_fin_succ_bool]
    simp only [Fin.init_snoc]
    rw [Finset.sum_eq_single u]
    · simp
    · intro v _ hv
      simp [Ne.symm hv]
    · intro hu; exact absurd (Finset.mem_univ u) hu
  rw [h, ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]

/-- Recursive splitting of `slicewiseDiv` into the first `n` bits and the last bit. -/
theorem slicewiseDiv_succ (d : ℝ → ℝ → ℝ) {n : ℕ}
    (τ μ : PMF (Fin (n + 1) → Bool)) :
    slicewiseDiv d τ μ =
      slicewiseDiv d (τ.map Fin.init) (μ.map Fin.init) +
        ∑ u : Fin n → Bool,
          ((τ.map Fin.init) u).toReal *
            d (prefixCondBitProb τ (Fin.last n) (Fin.snoc u true))
              (prefixCondBitProb μ (Fin.last n) (Fin.snoc u true)) := by
  rw [slicewiseDiv_eq_sum, slicewiseDiv_eq_sum, Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    have h1 :
        ∑ w : Fin (n + 1) → Bool,
            (τ w).toReal * d (prefixCondBitProb τ j.castSucc w) (prefixCondBitProb μ j.castSucc w) =
          ∑ w : Fin (n + 1) → Bool,
            (τ w).toReal *
              d (prefixCondBitProb (τ.map Fin.init) j (Fin.init w))
                (prefixCondBitProb (μ.map Fin.init) j (Fin.init w)) := by
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [prefixCondBitProb_castSucc, prefixCondBitProb_castSucc]
    rw [h1]
    exact (Cslib.Probability.PMF.sum_map_mul τ Fin.init (fun u =>
      d (prefixCondBitProb (τ.map Fin.init) j u) (prefixCondBitProb (μ.map Fin.init) j u))).symm
  · rw [sum_fin_succ_bool]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hdep : ∀ (ν : PMF (Fin (n + 1) → Bool)),
        prefixCondBitProb ν (Fin.last n) (Fin.snoc u false) =
          prefixCondBitProb ν (Fin.last n) (Fin.snoc u true) := by
      intro ν
      by_cases hu : u ∈ (ν.map Fin.init).support
      · rw [prefixCondBitProb_last_eq_div ν u false hu, prefixCondBitProb_last_eq_div ν u true hu]
      · rw [prefixCondBitProb_last_eq_zero_of_notMem ν u false hu,
          prefixCondBitProb_last_eq_zero_of_notMem ν u true hu]
    rw [hdep τ, hdep μ, ← add_mul, map_init_apply_toReal_eq_add]

/-! ### Slice-wise TV upper bound (`main.tex:358`) -/

/-- Total-variation distance is upper-bounded by slice-wise TV divergence:
`d_TV(τ, μ) ≤ Δ_TV(τ, μ)` (`main.tex:358`). -/
theorem tvDist_le_slicewiseTV {n : ℕ} (τ μ : PMF (Fin n → Bool)) :
    tvDist τ μ ≤ slicewiseDiv singleBitTV τ μ := by
  induction n with
  | zero =>
    rw [pmf_fin_zero_eq τ μ, tvDist_eq_zero_iff.mpr rfl]
    have h0 := slicewiseDiv_self singleBitTVDiv μ
    exact le_of_eq h0.symm
  | succ n ih =>
    rw [slicewiseDiv_succ]
    have hih := ih (τ.map Fin.init) (μ.map Fin.init)
    have hstep :
        tvDist τ μ ≤
          tvDist (τ.map Fin.init) (μ.map Fin.init) +
            ∑ u : Fin n → Bool,
              ((τ.map Fin.init) u).toReal *
                singleBitTV (prefixCondBitProb τ (Fin.last n) (Fin.snoc u true))
                  (prefixCondBitProb μ (Fin.last n) (Fin.snoc u true)) := by
      rw [tvDist_eq_sum, tvDist_eq_sum, sum_fin_succ_bool]
      have hterm : ∀ u : Fin n → Bool,
          |(τ (Fin.snoc u true)).toReal - (μ (Fin.snoc u true)).toReal| +
            |(τ (Fin.snoc u false)).toReal - (μ (Fin.snoc u false)).toReal| ≤
            |((τ.map Fin.init) u).toReal - ((μ.map Fin.init) u).toReal| +
              2 * (((τ.map Fin.init) u).toReal *
                singleBitTV (prefixCondBitProb τ (Fin.last n) (Fin.snoc u true))
                  (prefixCondBitProb μ (Fin.last n) (Fin.snoc u true))) := by
        intro u
        set pτ := ((τ.map Fin.init) u).toReal
        set pμ := ((μ.map Fin.init) u).toReal
        set a := prefixCondBitProb τ (Fin.last n) (Fin.snoc u true)
        set b := prefixCondBitProb μ (Fin.last n) (Fin.snoc u true)
        have hτsum := map_init_apply_toReal_eq_add τ u
        have hμsum := map_init_apply_toReal_eq_add μ u
        have hτ0 : 0 ≤ pτ := ENNReal.toReal_nonneg
        have hbI := prefixCondBitProb_mem_Icc μ (Fin.last n) (Fin.snoc u true)
        have hτt : (τ (Fin.snoc u true)).toReal = pτ * a := by
          by_cases hu : u ∈ (τ.map Fin.init).support
          · have hpos : pτ ≠ 0 := ne_of_gt (ENNReal.toReal_pos hu (PMF.apply_ne_top _ _))
            rw [show a = (τ (Fin.snoc u true)).toReal / pτ from
              prefixCondBitProb_last_eq_div τ u true hu]
            field_simp [hpos]
          · have hz : pτ = 0 := by
              have h0 : (τ.map Fin.init) u = 0 := by rwa [PMF.apply_eq_zero_iff]
              simp [pτ, h0]
            have h1 : 0 ≤ (τ (Fin.snoc u true)).toReal := ENNReal.toReal_nonneg
            have h2 : 0 ≤ (τ (Fin.snoc u false)).toReal := ENNReal.toReal_nonneg
            have hz' : ((τ.map Fin.init) u).toReal = 0 := hz
            rw [hz'] at hτsum
            rw [hz]
            linarith
        have hτf : (τ (Fin.snoc u false)).toReal = pτ * (1 - a) := by linarith
        have hμt : (μ (Fin.snoc u true)).toReal = pμ * b := by
          by_cases hu : u ∈ (μ.map Fin.init).support
          · have hpos : pμ ≠ 0 := ne_of_gt (ENNReal.toReal_pos hu (PMF.apply_ne_top _ _))
            rw [show b = (μ (Fin.snoc u true)).toReal / pμ from
              prefixCondBitProb_last_eq_div μ u true hu]
            field_simp [hpos]
          · have hz : pμ = 0 := by
              have h0 : (μ.map Fin.init) u = 0 := by rwa [PMF.apply_eq_zero_iff]
              simp [pμ, h0]
            have h1 : 0 ≤ (μ (Fin.snoc u true)).toReal := ENNReal.toReal_nonneg
            have h2 : 0 ≤ (μ (Fin.snoc u false)).toReal := ENNReal.toReal_nonneg
            have hz' : ((μ.map Fin.init) u).toReal = 0 := hz
            rw [hz'] at hμsum
            rw [hz]
            linarith
        have hμf : (μ (Fin.snoc u false)).toReal = pμ * (1 - b) := by linarith
        rw [hτt, hτf, hμt, hμf]
        have htri1 : |pτ * a - pμ * b| ≤ |pτ - pμ| * b + pτ * |a - b| := by
          calc |pτ * a - pμ * b|
              = |(pτ - pμ) * b + pτ * (a - b)| := by ring_nf
            _ ≤ |(pτ - pμ) * b| + |pτ * (a - b)| := abs_add_le _ _
            _ = |pτ - pμ| * |b| + |pτ| * |a - b| := by rw [abs_mul, abs_mul]
            _ = |pτ - pμ| * b + pτ * |a - b| := by
                rw [abs_of_nonneg hbI.1, abs_of_nonneg hτ0]
        have htri2 : |pτ * (1 - a) - pμ * (1 - b)| ≤ |pτ - pμ| * (1 - b) + pτ * |a - b| := by
          calc |pτ * (1 - a) - pμ * (1 - b)|
              = |(pτ - pμ) * (1 - b) - pτ * (a - b)| := by ring_nf
            _ ≤ |(pτ - pμ) * (1 - b)| + |pτ * (a - b)| := abs_sub _ _
            _ = |pτ - pμ| * |1 - b| + |pτ| * |a - b| := by rw [abs_mul, abs_mul]
            _ = |pτ - pμ| * (1 - b) + pτ * |a - b| := by
                rw [abs_of_nonneg (sub_nonneg.mpr hbI.2), abs_of_nonneg hτ0]
        rw [singleBitTV_eq_abs]
        linarith
      have hsum :
          ∑ u : Fin n → Bool,
              (|(τ (Fin.snoc u true)).toReal - (μ (Fin.snoc u true)).toReal| +
                |(τ (Fin.snoc u false)).toReal - (μ (Fin.snoc u false)).toReal|) ≤
            (∑ u : Fin n → Bool, |((τ.map Fin.init) u).toReal - ((μ.map Fin.init) u).toReal|) +
              2 * ∑ u : Fin n → Bool,
                ((τ.map Fin.init) u).toReal *
                  singleBitTV (prefixCondBitProb τ (Fin.last n) (Fin.snoc u true))
                    (prefixCondBitProb μ (Fin.last n) (Fin.snoc u true)) := by
        calc _ ≤ ∑ u : Fin n → Bool,
                (|((τ.map Fin.init) u).toReal - ((μ.map Fin.init) u).toReal| +
                  2 * (((τ.map Fin.init) u).toReal *
                    singleBitTV (prefixCondBitProb τ (Fin.last n) (Fin.snoc u true))
                      (prefixCondBitProb μ (Fin.last n) (Fin.snoc u true)))) :=
              Finset.sum_le_sum fun u _ => hterm u
          _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      linarith
    linarith

/-! ### Basic and repeated chain rules for KL-divergence (`main.tex:426-436`) -/

/-- Conditional natural-log KL-divergence on the fiber `X = r` (returning `0` when the fiber has
zero `μ`-probability). -/
noncomputable def condFiberKLNat {Ω R : Type*} [Fintype Ω]
    (μ τ : PMF Ω) (hsupp : μ.support ⊆ τ.support) (X : Ω → R) (r : R) : ℝ := by
  classical
  exact if h : ∃ ω ∈ X ⁻¹' {r}, ω ∈ μ.support then
    klDivNat (condDist μ (X ⁻¹' {r}) h)
      (condDist τ (X ⁻¹' {r}) (let ⟨ω, hω, hμ⟩ := h; ⟨ω, hω, hsupp hμ⟩))
  else 0

/-- Conditional base-2 KL-divergence on the fiber `X = r`. -/
noncomputable def condFiberKL {Ω R : Type*} [Fintype Ω]
    (μ τ : PMF Ω) (hsupp : μ.support ⊆ τ.support) (X : Ω → R) (r : R) : ℝ :=
  condFiberKLNat μ τ hsupp X r / Real.log 2

/-- `condFiberKLNat` on a supported fiber equals `klDivNat` of the conditioned distributions. -/
theorem condFiberKLNat_of_exists {Ω R : Type*} [Fintype Ω]
    (μ τ : PMF Ω) (hsupp : μ.support ⊆ τ.support) (X : Ω → R) (r : R)
    (h : ∃ ω ∈ X ⁻¹' {r}, ω ∈ μ.support) :
    condFiberKLNat μ τ hsupp X r =
      klDivNat (condDist μ (X ⁻¹' {r}) h)
        (condDist τ (X ⁻¹' {r}) (let ⟨ω, hω, hμ⟩ := h; ⟨ω, hω, hsupp hμ⟩)) := by
  classical
  simp only [condFiberKLNat, h, ↓reduceDIte]

/-- `condFiberKL` on a supported fiber equals `klDiv` of the conditioned distributions. -/
theorem condFiberKL_of_exists {Ω R : Type*} [Fintype Ω]
    (μ τ : PMF Ω) (hsupp : μ.support ⊆ τ.support) (X : Ω → R) (r : R)
    (h : ∃ ω ∈ X ⁻¹' {r}, ω ∈ μ.support) :
    condFiberKL μ τ hsupp X r =
      klDiv (condDist μ (X ⁻¹' {r}) h)
        (condDist τ (X ⁻¹' {r}) (let ⟨ω, hω, hμ⟩ := h; ⟨ω, hω, hsupp hμ⟩)) := by
  rw [condFiberKL, condFiberKLNat_of_exists μ τ hsupp X r h, klDiv_eq_klDivNat_div_log_two]

/-- Basic chain rule for natural-logarithm KL-divergence (repaired from `main.tex:427` by taking
the conditional expectation over `x ~ X(μ)` rather than `x ~ X(τ)`). -/
theorem klDivNat_chain_rule {Ω R : Type*} [Fintype Ω] [Fintype R]
    (μ τ : PMF Ω) (hsupp : μ.support ⊆ τ.support) (X : Ω → R) :
    klDivNat μ τ =
      klDivNat (μ.map X) (τ.map X) +
        ∑ r : R, ((μ.map X) r).toReal * condFiberKLNat μ τ hsupp X r := by
  classical
  have hfiber_measure : ∀ (p : PMF Ω) (r : R),
      (p.map X) r = p.toOuterMeasure (X ⁻¹' {r}) := by
    intro p r
    rw [PMF.map_apply, PMF.toOuterMeasure_apply]
    refine tsum_congr fun ω => ?_
    by_cases h : X ω = r
    · simp [h]
    · simp [h, Ne.symm h]
  have hpart : ∀ (f : Ω → ℝ),
      ∑ ω : Ω, f ω = ∑ r : R, ∑ ω ∈ Finset.univ.filter (fun ω => X ω = r), f ω := by
    intro f
    rw [← Finset.sum_fiberwise_of_maps_to (g := X) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
  have hcond_term : ∀ r : R,
      ∑ ω ∈ Finset.univ.filter (fun ω => X ω = r),
          (μ ω).toReal * Real.log ((μ ω).toReal / (τ ω).toReal) =
        ((μ.map X) r).toReal * Real.log (((μ.map X) r).toReal / ((τ.map X) r).toReal) +
          ((μ.map X) r).toReal * condFiberKLNat μ τ hsupp X r := by
    intro r
    by_cases h : ∃ ω ∈ X ⁻¹' {r}, ω ∈ μ.support
    · have hτ : ∃ ω ∈ X ⁻¹' {r}, ω ∈ τ.support :=
        let ⟨ω, hω, hμ⟩ := h; ⟨ω, hω, hsupp hμ⟩
      rw [condFiberKLNat_of_exists μ τ hsupp X r h]
      have hμr_pos : 0 < ((μ.map X) r).toReal := by
        rw [hfiber_measure]
        exact (Cslib.Probability.PMF.toOuterMeasure_toReal_pos_iff μ _).mpr h
      have hτr_pos : 0 < ((τ.map X) r).toReal := by
        rw [hfiber_measure]
        exact (Cslib.Probability.PMF.toOuterMeasure_toReal_pos_iff τ _).mpr hτ
      have hsum_μr :
          ∑ ω ∈ Finset.univ.filter (fun ω => X ω = r), (μ ω).toReal = ((μ.map X) r).toReal := by
        rw [hfiber_measure, Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Finset.sum_filter]
        refine Finset.sum_congr rfl fun ω _ => ?_
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
      have hkl_cond :
          ((μ.map X) r).toReal * klDivNat (condDist μ (X ⁻¹' {r}) h) (condDist τ (X ⁻¹' {r}) hτ) =
            ∑ ω ∈ Finset.univ.filter (fun ω => X ω = r),
              (μ ω).toReal *
                Real.log (((μ ω).toReal / ((μ.map X) r).toReal) /
                  ((τ ω).toReal / ((τ.map X) r).toReal)) := by
        rw [klDivNat_eq_sum, Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun ω _ => ?_
        by_cases hω : X ω = r
        · have hmem : ω ∈ X ⁻¹' {r} := hω
          rw [ite_eq_left hω, condDist_apply_toReal_of_mem μ _ h hmem,
            condDist_apply_toReal_of_mem τ _ hτ hmem, ← hfiber_measure, ← hfiber_measure]
          have hne : ((μ.map X) r).toReal ≠ 0 := ne_of_gt hμr_pos
          field_simp [hne]
        · have hnot : ω ∉ X ⁻¹' {r} := hω
          rw [ite_eq_right hω, condDist_apply_toReal_of_notMem μ _ h hnot]
          ring
      have hfirst :
          ((μ.map X) r).toReal * Real.log (((μ.map X) r).toReal / ((τ.map X) r).toReal) =
            ∑ ω ∈ Finset.univ.filter (fun ω => X ω = r),
              (μ ω).toReal * Real.log (((μ.map X) r).toReal / ((τ.map X) r).toReal) := by
        rw [← Finset.sum_mul, hsum_μr]
      rw [hkl_cond, hfirst, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases hμω : ω ∈ μ.support
      · have hμω_pos : 0 < (μ ω).toReal := ENNReal.toReal_pos hμω (PMF.apply_ne_top _ _)
        have hτω_pos : 0 < (τ ω).toReal := ENNReal.toReal_pos (hsupp hμω) (PMF.apply_ne_top _ _)
        have hr1 : ((μ.map X) r).toReal / ((τ.map X) r).toReal ≠ 0 :=
          div_ne_zero (ne_of_gt hμr_pos) (ne_of_gt hτr_pos)
        have hr2 :
            ((μ ω).toReal / ((μ.map X) r).toReal) / ((τ ω).toReal / ((τ.map X) r).toReal) ≠ 0 :=
          div_ne_zero (div_ne_zero (ne_of_gt hμω_pos) (ne_of_gt hμr_pos))
            (div_ne_zero (ne_of_gt hτω_pos) (ne_of_gt hτr_pos))
        have hmul :
            (μ ω).toReal / (τ ω).toReal =
              (((μ.map X) r).toReal / ((τ.map X) r).toReal) *
                (((μ ω).toReal / ((μ.map X) r).toReal) /
                  ((τ ω).toReal / ((τ.map X) r).toReal)) := by
          field_simp [ne_of_gt hμr_pos, ne_of_gt hτr_pos, ne_of_gt hτω_pos]
        rw [hmul, Real.log_mul hr1 hr2, mul_add]
      · have hz : (μ ω).toReal = 0 := by
          have h0 : μ ω = 0 := by rwa [PMF.apply_eq_zero_iff]
          simp [h0]
        simp [hz]
    · have hμr0 : ((μ.map X) r).toReal = 0 := by
        rw [hfiber_measure]
        have hle := ENNReal.toReal_nonneg (a := μ.toOuterMeasure (X ⁻¹' {r}))
        have hnotpos : ¬0 < (μ.toOuterMeasure (X ⁻¹' {r})).toReal := by
          rw [Cslib.Probability.PMF.toOuterMeasure_toReal_pos_iff]
          exact h
        linarith
      rw [hμr0, zero_mul, zero_mul, add_zero]
      refine Finset.sum_eq_zero fun ω hω => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
      have hnot : ω ∉ μ.support := fun hμ => h ⟨ω, hω, hμ⟩
      have h0 : μ ω = 0 := by rwa [PMF.apply_eq_zero_iff]
      simp [h0]
  rw [klDivNat_eq_sum, hpart]
  simp_rw [hcond_term]
  rw [Finset.sum_add_distrib, ← klDivNat_eq_sum]

/-- Base-2 basic chain rule for KL-divergence (repaired from `main.tex:427` with `x ~ X(μ)`). -/
theorem klDiv_chain_rule {Ω R : Type*} [Fintype Ω] [Fintype R]
    (μ τ : PMF Ω) (hsupp : μ.support ⊆ τ.support) (X : Ω → R) :
    klDiv μ τ =
      klDiv (μ.map X) (τ.map X) +
        ∑ r : R, ((μ.map X) r).toReal * condFiberKL μ τ hsupp X r := by
  have h := congrArg (· / Real.log 2) (klDivNat_chain_rule μ τ hsupp X)
  simp only [add_div, Finset.sum_div] at h
  rw [klDiv_eq_klDivNat_div_log_two, klDiv_eq_klDivNat_div_log_two, h]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [condFiberKL, mul_div_assoc]

/-- Counterexample showing that the literal `x ~ X(τ)` expectation in `main.tex:427` fails on
full-support distributions over `Bool × Bool` (documented in `README.md` under
`## Formalization Notes`). -/
theorem basic_chain_rule_literal_counterexample :
    ∃ (μ τ : PMF (Bool × Bool)) (hμ : μ.support = Set.univ) (hτ : τ.support = Set.univ),
      klDiv μ τ ≠
        klDiv (μ.map Prod.fst) (τ.map Prod.fst) +
          ∑ r : Bool, ((τ.map Prod.fst) r).toReal *
            klDiv (condDist μ (Prod.fst ⁻¹' {r}) ⟨(r, false), rfl, by rw [hμ]; trivial⟩)
              (condDist τ (Prod.fst ⁻¹' {r}) ⟨(r, false), rfl, by rw [hτ]; trivial⟩) := by
  let μ : PMF (Bool × Bool) :=
    (bernoulliPMF (1 / 4) (by norm_num)).bind fun a =>
      (if a then bernoulliPMF (1 / 2) (by norm_num) else bernoulliPMF (1 / 4) (by norm_num)).map
        (a, ·)
  let τ : PMF (Bool × Bool) :=
    (bernoulliPMF (3 / 4) (by norm_num)).bind fun a =>
      (if a then bernoulliPMF (1 / 2) (by norm_num) else bernoulliPMF (3 / 4) (by norm_num)).map
        (a, ·)
  have hμsupp : μ.support = Set.univ := by
    ext ⟨a, b⟩
    simp only [Set.mem_univ, iff_true, PMF.mem_support_iff]
    cases a <;> cases b <;>
      simp [μ, bernoulliPMF_eq_coin, Cslib.Probability.PMF.coin_apply, ENNReal.ofReal_eq_zero] <;>
      norm_num
  have hτsupp : τ.support = Set.univ := by
    ext ⟨a, b⟩
    simp only [Set.mem_univ, iff_true, PMF.mem_support_iff]
    cases a <;> cases b <;>
      simp [τ, bernoulliPMF_eq_coin, Cslib.Probability.PMF.coin_apply, ENNReal.ofReal_eq_zero] <;>
      norm_num
  refine ⟨μ, τ, hμsupp, hτsupp, ?_⟩
  have hsupp : μ.support ⊆ τ.support := by rw [hμsupp, hτsupp]
  have hchain := klDiv_chain_rule μ τ hsupp Prod.fst
  rw [hchain]
  intro heq
  have hsub := add_left_cancel heq
  have h1 : ∀ r : Bool, ∃ ω ∈ Prod.fst ⁻¹' {r}, ω ∈ μ.support := fun r =>
    ⟨(r, false), Set.mem_singleton r, by rw [hμsupp]; trivial⟩
  have hμfst : μ.map Prod.fst = bernoulliPMF (1 / 4) (by norm_num) := by
    simp only [μ, PMF.map_bind, PMF.map_comp, Function.comp_def]
    have hconst : (fun a : Bool =>
        PMF.map (fun _ : Bool => a)
          (if a = true then bernoulliPMF (1 / 2) (by norm_num)
            else bernoulliPMF (1 / 4) (by norm_num))) = PMF.pure := by
      funext a; exact PMF.map_const _ a
    rw [hconst, PMF.bind_pure]
  have hτfst : τ.map Prod.fst = bernoulliPMF (3 / 4) (by norm_num) := by
    simp only [τ, PMF.map_bind, PMF.map_comp, Function.comp_def]
    have hconst : (fun a : Bool =>
        PMF.map (fun _ : Bool => a)
          (if a = true then bernoulliPMF (1 / 2) (by norm_num)
            else bernoulliPMF (3 / 4) (by norm_num))) = PMF.pure := by
      funext a; exact PMF.map_const _ a
    rw [hconst, PMF.bind_pure]
  simp only [Fintype.sum_bool, condFiberKL_of_exists μ τ hsupp Prod.fst true (h1 true),
    condFiberKL_of_exists μ τ hsupp Prod.fst false (h1 false), hμfst, hτfst,
    bernoulliPMF_true_toReal, bernoulliPMF_false_toReal] at hsub
  have hkl_true :
      klDiv (condDist μ (Prod.fst ⁻¹' {true}) (h1 true))
        (condDist τ (Prod.fst ⁻¹' {true}) ⟨(true, false), rfl, by rw [hτsupp]; trivial⟩) = 0 := by
    have heqCond :
        condDist μ (Prod.fst ⁻¹' {true}) (h1 true) =
          condDist τ (Prod.fst ⁻¹' {true}) ⟨(true, false), rfl, by rw [hτsupp]; trivial⟩ := by
      ext ⟨a, b⟩
      rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
      cases a
      · rw [condDist_apply_toReal_of_notMem _ _ _ (by simp),
          condDist_apply_toReal_of_notMem _ _ _ (by simp)]
      · rw [condDist_apply_toReal_of_mem _ _ _ (by simp),
          condDist_apply_toReal_of_mem _ _ _ (by simp)]
        have hmμ : (μ.toOuterMeasure (Prod.fst ⁻¹' {true})).toReal = 1 / 4 := by
          have : μ.toOuterMeasure (Prod.fst ⁻¹' {true}) = (μ.map Prod.fst) true := by
            rw [PMF.map_apply, PMF.toOuterMeasure_apply]
            refine tsum_congr fun ⟨x, y⟩ => by cases x <;> simp
          rw [this, hμfst, bernoulliPMF_true_toReal]
        have hmτ : (τ.toOuterMeasure (Prod.fst ⁻¹' {true})).toReal = 3 / 4 := by
          have : τ.toOuterMeasure (Prod.fst ⁻¹' {true}) = (τ.map Prod.fst) true := by
            rw [PMF.map_apply, PMF.toOuterMeasure_apply]
            refine tsum_congr fun ⟨x, y⟩ => by cases x <;> simp
          rw [this, hτfst, bernoulliPMF_true_toReal]
        rw [hmμ, hmτ]
        cases b <;>
          simp [μ, τ, bernoulliPMF_eq_coin, Cslib.Probability.PMF.coin_apply] <;>
          norm_num
    rw [heqCond, klDiv_eq_sum]
    refine Finset.sum_eq_zero fun x _ => ?_
    set q := condDist τ (Prod.fst ⁻¹' {true})
      ⟨(true, false), Set.mem_singleton true, by rw [hτsupp]; trivial⟩
    by_cases hx : (q x).toReal = 0
    · simp [hx]
    · rw [div_self hx, Real.logb_one, mul_zero]
  rw [hkl_true, mul_zero, mul_zero, zero_add, zero_add] at hsub
  have hkl_false_pos :
      0 < klDiv (condDist μ (Prod.fst ⁻¹' {false}) (h1 false))
        (condDist τ (Prod.fst ⁻¹' {false}) ⟨(false, false), rfl, by rw [hτsupp]; trivial⟩) := by
    rw [klDiv_eq_klDivNat_div_log_two]
    refine div_pos ?_ (Real.log_pos one_lt_two)
    have hsupp' :
        (condDist μ (Prod.fst ⁻¹' {false}) (h1 false)).support ⊆
          (condDist τ (Prod.fst ⁻¹' {false})
            ⟨(false, false), rfl, by rw [hτsupp]; trivial⟩).support := by
      intro x hx
      rw [mem_support_condDist_iff] at hx ⊢
      exact ⟨hx.1, by rw [hτsupp]; trivial⟩
    have hge := Cslib.Probability.PMF.sum_mul_log_div_nonneg hsupp'
    rw [← klDivNat_eq_sum] at hge
    have hne :
        condDist μ (Prod.fst ⁻¹' {false}) (h1 false) ≠
          condDist τ (Prod.fst ⁻¹' {false}) ⟨(false, false), rfl, by rw [hτsupp]; trivial⟩ := by
      intro heqC
      have hval := congrArg (fun p : PMF (Bool × Bool) => (p (false, true)).toReal) heqC
      rw [condDist_apply_toReal_of_mem _ _ _ (by simp),
        condDist_apply_toReal_of_mem _ _ _ (by simp)] at hval
      have hmμ : (μ.toOuterMeasure (Prod.fst ⁻¹' {false})).toReal = 3 / 4 := by
        have : μ.toOuterMeasure (Prod.fst ⁻¹' {false}) = (μ.map Prod.fst) false := by
          rw [PMF.map_apply, PMF.toOuterMeasure_apply]
          refine tsum_congr fun ⟨x, y⟩ => by cases x <;> simp
        rw [this, hμfst, bernoulliPMF_false_toReal]; norm_num
      have hmτ : (τ.toOuterMeasure (Prod.fst ⁻¹' {false})).toReal = 1 / 4 := by
        have : τ.toOuterMeasure (Prod.fst ⁻¹' {false}) = (τ.map Prod.fst) false := by
          rw [PMF.map_apply, PMF.toOuterMeasure_apply]
          refine tsum_congr fun ⟨x, y⟩ => by cases x <;> simp
        rw [this, hτfst, bernoulliPMF_false_toReal]; norm_num
      rw [hmμ, hmτ] at hval
      simp [μ, τ, bernoulliPMF_eq_coin, Cslib.Probability.PMF.coin_apply] at hval
      norm_num at hval
    have hnz :
        klDivNat (condDist μ (Prod.fst ⁻¹' {false}) (h1 false))
          (condDist τ (Prod.fst ⁻¹' {false})
            ⟨(false, false), rfl, by rw [hτsupp]; trivial⟩) ≠ 0 := by
      rw [klDivNat_eq_sum]
      intro hz
      exact hne ((Cslib.Probability.PMF.sum_mul_log_div_eq_zero_iff hsupp').mp hz)
    exact lt_of_le_of_ne hge (Ne.symm hnz)
  linarith

/-- **Lemma 4.2 (repeated form)** (`lemma:chain-rule-dkl-01n`, `main.tex:430`), natural-log form:
`D_KL(μ, τ) = Δ_KL(μ, τ)` for distributions over `{0, 1}^n` with `supp(μ) ⊆ supp(τ)`. -/
theorem klDivNat_eq_slicewiseKLNat {n : ℕ} (μ τ : PMF (Fin n → Bool))
    (hsupp : μ.support ⊆ τ.support) :
    klDivNat μ τ = slicewiseDiv singleBitKLNat μ τ := by
  induction n with
  | zero =>
    rw [pmf_fin_zero_eq μ τ, klDivNat_eq_sum, slicewiseDiv_eq_sum]
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hx : (τ x).toReal = 0
    · simp [hx]
    · rw [div_self hx, Real.log_one, mul_zero]
  | succ n ih =>
    rw [klDivNat_chain_rule μ τ hsupp Fin.init, slicewiseDiv_succ]
    have hsupp_init : (μ.map Fin.init).support ⊆ (τ.map Fin.init).support := by
      intro u hu
      rw [PMF.mem_support_map_iff] at hu ⊢
      rcases hu with ⟨x, hx, rfl⟩
      exact ⟨x, hsupp hx, rfl⟩
    rw [ih (μ.map Fin.init) (τ.map Fin.init) hsupp_init]
    congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : u ∈ (μ.map Fin.init).support
    · have hex : ∃ ω ∈ (Fin.init : (Fin (n + 1) → Bool) → Fin n → Bool) ⁻¹' {u},
          ω ∈ μ.support := by
        rw [PMF.mem_support_map_iff] at hu
        rcases hu with ⟨x, hxs, hxu⟩
        exact ⟨x, hxu, hxs⟩
      have hexτ : ∃ ω ∈ (Fin.init : (Fin (n + 1) → Bool) → Fin n → Bool) ⁻¹' {u},
          ω ∈ τ.support :=
        let ⟨ω, hω, hμ⟩ := hex; ⟨ω, hω, hsupp hμ⟩
      rw [condFiberKLNat_of_exists μ τ hsupp Fin.init u hex]
      congr 1
      rw [klDivNat_eq_sum, singleBitKLNat_eq_add, sum_fin_succ_bool]
      rw [Finset.sum_eq_single u]
      · have hfm : ∀ (ν : PMF (Fin (n + 1) → Bool)),
            ν.toOuterMeasure ((Fin.init : (Fin (n + 1) → Bool) → Fin n → Bool) ⁻¹' {u}) =
              (ν.map Fin.init) u := by
          intro ν
          rw [PMF.map_apply, PMF.toOuterMeasure_apply]
          refine tsum_congr fun x => ?_
          by_cases h : Fin.init x = u
          · simp [h]
          · simp [h, Ne.symm h]
        have hμt : (condDist μ _ hex (Fin.snoc u true)).toReal =
            prefixCondBitProb μ (Fin.last n) (Fin.snoc u true) := by
          rw [condDist_apply_toReal_of_mem _ _ _ (by simp [Fin.init_snoc]), hfm,
            prefixCondBitProb_last_eq_div μ u true hu]
        have hτt : (condDist τ _ hexτ (Fin.snoc u true)).toReal =
            prefixCondBitProb τ (Fin.last n) (Fin.snoc u true) := by
          rw [condDist_apply_toReal_of_mem _ _ _ (by simp [Fin.init_snoc]), hfm,
            prefixCondBitProb_last_eq_div τ u true (hsupp_init hu)]
        have hμf : (condDist μ _ hex (Fin.snoc u false)).toReal =
            1 - prefixCondBitProb μ (Fin.last n) (Fin.snoc u true) := by
          rw [condDist_apply_toReal_of_mem _ _ _ (by simp [Fin.init_snoc]), hfm,
            prefixCondBitProb_last_eq_div μ u true hu]
          have hpos : ((μ.map Fin.init) u).toReal ≠ 0 :=
            ne_of_gt (ENNReal.toReal_pos hu (PMF.apply_ne_top _ _))
          have hadd := map_init_apply_toReal_eq_add μ u
          field_simp [hpos]
          linarith
        have hτf : (condDist τ _ hexτ (Fin.snoc u false)).toReal =
            1 - prefixCondBitProb τ (Fin.last n) (Fin.snoc u true) := by
          rw [condDist_apply_toReal_of_mem _ _ _ (by simp [Fin.init_snoc]), hfm,
            prefixCondBitProb_last_eq_div τ u true (hsupp_init hu)]
          have hpos : ((τ.map Fin.init) u).toReal ≠ 0 :=
            ne_of_gt (ENNReal.toReal_pos (hsupp_init hu) (PMF.apply_ne_top _ _))
          have hadd := map_init_apply_toReal_eq_add τ u
          field_simp [hpos]
          linarith
        rw [hμt, hτt, hμf, hτf]
      · intro v _ hv
        rw [condDist_apply_toReal_of_notMem μ _ hex (by simp [Fin.init_snoc, hv]), zero_mul,
          condDist_apply_toReal_of_notMem μ _ hex (by simp [Fin.init_snoc, hv]), zero_mul, add_zero]
      · intro hnot; exact absurd (Finset.mem_univ u) hnot
    · have h0 : (μ.map Fin.init) u = 0 := by rwa [PMF.apply_eq_zero_iff]
      simp [h0]

/-- **Lemma 4.2 (repeated form)** (`lemma:chain-rule-dkl-01n`, `main.tex:430`), base-2 form:
`D_KL(μ, τ) = Δ_KL(μ, τ)`. -/
theorem klDiv_eq_slicewiseKL {n : ℕ} (μ τ : PMF (Fin n → Bool))
    (hsupp : μ.support ⊆ τ.support) :
    klDiv μ τ = slicewiseDiv singleBitKL μ τ := by
  rw [klDiv_eq_klDivNat_div_log_two, klDivNat_eq_slicewiseKLNat μ τ hsupp,
    slicewiseDiv_eq_sum, slicewiseDiv_eq_sum]
  simp only [singleBitKL_eq_add, singleBitKLNat_eq_add, Real.logb, Finset.sum_div, mul_div_assoc,
    add_div, mul_add]

/-! ### Folklore KL bounds (`main.tex:440-446`) and base-2 counterexample -/

/-- Natural-logarithm folklore bound (`main.tex:440`):
for `p ∈ [0, 1]` and `q ∈ (0, 1)`, `kl_ln(p, q) ≤ (p - q)² / (q (1 - q))`. -/
theorem singleBitKLNat_le_sq_div {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    singleBitKLNat p q ≤ (p - q) ^ 2 / (q * (1 - q)) := by
  rw [singleBitKLNat_eq_add]
  have h1 : p * Real.log (p / q) ≤ p * (p / q - 1) := by
    rcases eq_or_lt_of_le hp.1 with rfl | hp_pos
    · simp
    · exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hp_pos hq.1)) hp.1
  have h2 : (1 - p) * Real.log ((1 - p) / (1 - q)) ≤ (1 - p) * ((1 - p) / (1 - q) - 1) := by
    rcases eq_or_lt_of_le hp.2 with rfl | hp_lt
    · simp
    · have hpos : 0 < (1 - p) / (1 - q) := div_pos (by linarith) (by linarith [hq.2])
      exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hpos) (by linarith)
  have hq0 : q ≠ 0 := ne_of_gt hq.1
  have hq1 : 1 - q ≠ 0 := ne_of_gt (by linarith [hq.2])
  have hsum : p * (p / q - 1) + (1 - p) * ((1 - p) / (1 - q) - 1) =
      (p - q) ^ 2 / (q * (1 - q)) := by
    field_simp [hq0, hq1]
    ring
  linarith

/-- Base-2 scaled folklore bound:
`kl(p, q) ≤ (p - q)² / (q (1 - q) ln 2)`. -/
theorem singleBitKL_le_sq_div_div_log_two {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    singleBitKL p q ≤ (p - q) ^ 2 / (q * (1 - q)) / Real.log 2 := by
  have h : singleBitKL p q = singleBitKLNat p q / Real.log 2 := by
    simp only [singleBitKL_eq_add, singleBitKLNat_eq_add, Real.logb, add_div, mul_div_assoc]
  rw [h]
  exact div_le_div_of_nonneg_right (singleBitKLNat_le_sq_div hp hq)
    (le_of_lt (Real.log_pos one_lt_two))

/-- **Lemma 4.4** (`lemma:KL-bound-aq-q`, `main.tex:443`), natural-logarithm form:
if `p = a * q ∈ [0, 1]` and `q ∈ (0, 1)`, then `kl_ln(a * q, q) ≤ ((a - 1)² / (1 - q)) * q`. -/
theorem singleBitKLNat_mul_le {a q : ℝ} (hp : a * q ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    singleBitKLNat (a * q) q ≤ (a - 1) ^ 2 / (1 - q) * q := by
  have h := singleBitKLNat_le_sq_div hp hq
  have hq0 : q ≠ 0 := ne_of_gt hq.1
  have hq1 : 1 - q ≠ 0 := ne_of_gt (by linarith [hq.2])
  have heq : (a * q - q) ^ 2 / (q * (1 - q)) = (a - 1) ^ 2 / (1 - q) * q := by
    field_simp [hq0, hq1]
  rwa [heq] at h

/-- Counterexample showing that with base-2 `log₂` (as defined at `main.tex:349`), the unscaled
upper bounds of `main.tex:440` and `lemma:KL-bound-aq-q` (`main.tex:443`) fail on `(0, 1) × (0, 1)`
at `p = 1/1000, q = 1/4` (`a = 1/250`) (documented in `README.md` under
`## Formalization Notes`). -/
theorem singleBitKL_base2_literal_counterexample :
    ∃ p q : ℝ, p ∈ Set.Ioo (0 : ℝ) 1 ∧ q ∈ Set.Ioo (0 : ℝ) 1 ∧
      (p - q) ^ 2 / (q * (1 - q)) < singleBitKL p q ∧
      ((p / q - 1) ^ 2 / (1 - q)) * q < singleBitKL ((p / q) * q) q := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_lt : Real.log 2 < 7 / 10 := by linarith [Real.log_two_lt_d9]
  have hterm1 : -(8 * Real.log 2) ≤ Real.log ((1 / 1000 : ℝ) / (1 / 4)) := by
    have h1 : (1 / 1000 : ℝ) / (1 / 4) = (250 : ℝ)⁻¹ := by norm_num
    rw [h1, Real.log_inv]
    have hlog : Real.log 250 ≤ 8 * Real.log 2 := by
      calc Real.log 250 ≤ Real.log ((2 : ℝ) ^ (8 : ℕ)) :=
            Real.log_le_log (by norm_num) (by norm_num)
        _ = 8 * Real.log 2 := by rw [Real.log_pow]; norm_num
    linarith
  have hterm2 : (83 : ℝ) / 333 ≤ Real.log ((1 - 1 / 1000 : ℝ) / (1 - 1 / 4)) := by
    have h1 : (1 - 1 / 1000 : ℝ) / (1 - 1 / 4) = 333 / 250 := by norm_num
    rw [h1]
    have hle := Real.one_sub_inv_le_log_of_pos (x := (333 / 250 : ℝ)) (by norm_num)
    linarith
  have hnat : (243 : ℝ) / 1000 < singleBitKLNat (1 / 1000) (1 / 4) := by
    rw [singleBitKLNat_eq_add]
    nlinarith
  have hconv : singleBitKL (1 / 1000) (1 / 4) =
      singleBitKLNat (1 / 1000) (1 / 4) / Real.log 2 := by
    simp only [singleBitKL_eq_add, singleBitKLNat_eq_add, Real.logb, add_div, mul_div_assoc]
  have hgt : ((1 / 1000 : ℝ) - 1 / 4) ^ 2 / ((1 / 4) * (1 - 1 / 4)) <
      singleBitKL (1 / 1000) (1 / 4) := by
    rw [hconv, lt_div_iff₀ hlog2_pos]
    nlinarith
  refine ⟨1 / 1000, 1 / 4, by norm_num, by norm_num, hgt, ?_⟩
  have h1 : ((1 / 1000 : ℝ) / (1 / 4)) * (1 / 4) = 1 / 1000 := by norm_num
  have h2 : (((1 / 1000 : ℝ) / (1 / 4) - 1) ^ 2 / (1 - 1 / 4)) * (1 / 4) =
      ((1 / 1000 : ℝ) - 1 / 4) ^ 2 / ((1 / 4) * (1 - 1 / 4)) := by norm_num
  rw [h1, h2]
  exact hgt

/-! ### Lemma 4.5 (`lemma:chi-square-pseudolinear-with-dkl`, `main.tex:450`) -/

private theorem singleBitKLNat_one_sub (p q : ℝ) :
    singleBitKLNat (1 - p) (1 - q) = singleBitKLNat p q := by
  rw [singleBitKLNat_eq_add, singleBitKLNat_eq_add]
  have h1 : 1 - (1 - p) = p := by ring
  have h2 : 1 - (1 - q) = q := by ring
  rw [h1, h2, add_comm]

private theorem chiSq_mul_log_ge_klNat_of_le_half {p q : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq0 : 0 < q) (hqhalf : q ≤ 1 / 2) :
    singleBitKLNat p q ≤ 12 * Real.log (1 / q) * singleBitChiSq p q := by
  have hqI : q ∈ Set.Ioo (0 : ℝ) 1 := ⟨hq0, by linarith⟩
  have hlog2 : (69 : ℝ) / 100 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog_ge : Real.log 2 ≤ Real.log (1 / q) :=
    Real.log_le_log two_pos (by rw [le_div_iff₀ hq0]; linarith)
  by_cases hq4 : 1 / 4 ≤ q
  · have hdenom_le : (p + q) * (2 - (p + q)) ≤ 1 := by
      have hid : (p + q) * (2 - (p + q)) = 1 - (p + q - 1) ^ 2 := by ring
      nlinarith [sq_nonneg (p + q - 1)]
    have hchi_ge : (p - q) ^ 2 ≤ singleBitChiSq p q := by
      by_cases hpq : p = q
      · subst hpq; simp
      · have hpos : 0 < (p + q) * (2 - (p + q)) :=
          mul_pos (by linarith [hp.1]) (by linarith [hp.2])
        rw [singleBitChiSq_eq_div, le_div_iff₀ hpos]
        nlinarith [sq_nonneg (p - q)]
    have hqprod : (3 : ℝ) / 16 ≤ q * (1 - q) := by nlinarith
    have hkl := singleBitKLNat_le_sq_div hp hqI
    have hkl2 : (p - q) ^ 2 / (q * (1 - q)) ≤ (16 / 3 : ℝ) * (p - q) ^ 2 := by
      rw [div_le_iff₀ (by positivity : 0 < q * (1 - q))]
      nlinarith [sq_nonneg (p - q)]
    have h12 : (16 / 3 : ℝ) ≤ 12 * Real.log (1 / q) := by linarith
    calc singleBitKLNat p q
        ≤ (p - q) ^ 2 / (q * (1 - q)) := hkl
      _ ≤ (16 / 3 : ℝ) * (p - q) ^ 2 := hkl2
      _ ≤ 12 * Real.log (1 / q) * (p - q) ^ 2 :=
          mul_le_mul_of_nonneg_right h12 (sq_nonneg _)
      _ ≤ 12 * Real.log (1 / q) * singleBitChiSq p q :=
          mul_le_mul_of_nonneg_left hchi_ge (by linarith)
  · push Not at hq4
    have hlog_gt_one : 1 ≤ Real.log (1 / q) := by
      have h4 : (4 : ℝ) ≤ 1 / q := by rw [le_div_iff₀ hq0]; linarith
      have hlog4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
      have hle := Real.log_le_log (by norm_num) h4
      linarith
    set a := p / q
    have ha0 : 0 ≤ a := div_nonneg hp.1 (le_of_lt hq0)
    have hp_eq : p = a * q := (div_mul_cancel₀ p (ne_of_gt hq0)).symm
    have hchi_lb : (a - 1) ^ 2 / (2 * (a + 1)) * q ≤ singleBitChiSq p q := by
      rw [singleBitChiSq_eq_div, hp_eq]
      have hden_pos : 0 < (a * q + q) * (2 - (a * q + q)) :=
        mul_pos (by nlinarith) (by linarith [hp.2, hp_eq])
      have h2a_pos : 0 < 2 * (a + 1) := by linarith
      rw [div_mul_eq_mul_div, div_le_div_iff₀ h2a_pos hden_pos]
      have hfactor :
          (a * q - q) ^ 2 * (2 * (a + 1)) -
            (a - 1) ^ 2 * q * ((a * q + q) * (2 - (a * q + q))) =
            (a - 1) ^ 2 * (a + 1) * q ^ 2 * (a * q + q) := by ring
      have hnn : 0 ≤ (a - 1) ^ 2 * (a + 1) * q ^ 2 * (a * q + q) := by
        have h1 : 0 ≤ a * q + q := by nlinarith
        positivity
      linarith
    have ha1_ne : a + 1 ≠ 0 := by linarith
    by_cases ha2 : 2 ≤ a
    · have hp_gt_q : q < p := by nlinarith [hp_eq]
      have hterm2_nonpos : (1 - p) * Real.log ((1 - p) / (1 - q)) ≤ 0 := by
        rcases eq_or_lt_of_le hp.2 with rfl | hplt
        · simp
        · have hdiv_le : (1 - p) / (1 - q) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
          exact mul_nonpos_of_nonneg_of_nonpos (by linarith)
            (Real.log_nonpos (div_nonneg (by linarith) (by linarith)) hdiv_le)
      have hkl_ub : singleBitKLNat p q ≤ a * q * Real.log (1 / q) := by
        rw [singleBitKLNat_eq_add]
        have hlog_le : Real.log (p / q) ≤ Real.log (1 / q) :=
          Real.log_le_log (div_pos (by linarith) hq0)
            (div_le_div_of_nonneg_right hp.2 (le_of_lt hq0))
        have hterm1 : p * Real.log (p / q) ≤ p * Real.log (1 / q) :=
          mul_le_mul_of_nonneg_left hlog_le hp.1
        rw [← hp_eq]
        linarith
      have hpoly : a ≤ 6 * (a - 1) ^ 2 / (a + 1) := by
        rw [le_div_iff₀ (by linarith)]; nlinarith
      calc singleBitKLNat p q
          ≤ a * q * Real.log (1 / q) := hkl_ub
        _ ≤ (6 * (a - 1) ^ 2 / (a + 1)) * q * Real.log (1 / q) := by gcongr
        _ = 12 * Real.log (1 / q) * ((a - 1) ^ 2 / (2 * (a + 1)) * q) := by
            field_simp [ha1_ne]; ring
        _ ≤ 12 * Real.log (1 / q) * singleBitChiSq p q := by gcongr
    · push Not at ha2
      have hkl := singleBitKLNat_mul_le (hp_eq ▸ hp) hqI
      rw [← hp_eq] at hkl
      have hcoef : (a - 1) ^ 2 / (1 - q) * q ≤ 12 * ((a - 1) ^ 2 / (2 * (a + 1)) * q) := by
        have h1 : 1 / (1 - q) ≤ 6 / (a + 1) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
        have h2 : (a - 1) ^ 2 / (1 - q) * q = (a - 1) ^ 2 * q * (1 / (1 - q)) := by ring
        have h3 : 12 * ((a - 1) ^ 2 / (2 * (a + 1)) * q) =
            (a - 1) ^ 2 * q * (6 / (a + 1)) := by
          field_simp [ha1_ne]; ring
        rw [h2, h3]
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
      calc singleBitKLNat p q
          ≤ (a - 1) ^ 2 / (1 - q) * q := hkl
        _ ≤ 12 * ((a - 1) ^ 2 / (2 * (a + 1)) * q) := hcoef
        _ ≤ 12 * Real.log (1 / q) * ((a - 1) ^ 2 / (2 * (a + 1)) * q) := by
            have hnn : 0 ≤ (a - 1) ^ 2 / (2 * (a + 1)) * q := by positivity
            nlinarith
        _ ≤ 12 * Real.log (1 / q) * singleBitChiSq p q := by gcongr

/-- **Lemma 4.5** (`lemma:chi-square-pseudolinear-with-dkl`, `main.tex:450`), natural-log form:
`χ²(p, q) ≥ (1 / 12) * kl_ln(p, q) / ln(max(1/q, 1/(1-q)))`. -/
theorem singleBitChiSq_ge_klNat_div_log {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    (1 / 12 : ℝ) * singleBitKLNat p q / Real.log (max (1 / q) (1 / (1 - q))) ≤
      singleBitChiSq p q := by
  have hmax_ge_two : (2 : ℝ) ≤ max (1 / q) (1 / (1 - q)) := by
    by_cases hle : q ≤ 1 / 2
    · exact le_trans (by rw [le_div_iff₀ hq.1]; linarith) (le_max_left _ _)
    · exact le_trans (by rw [le_div_iff₀ (by linarith [hq.2])]; linarith) (le_max_right _ _)
  have hlog_pos : 0 < Real.log (max (1 / q) (1 / (1 - q))) := Real.log_pos (by linarith)
  rw [div_le_iff₀ hlog_pos]
  by_cases hle : q ≤ 1 / 2
  · have hmax : max (1 / q) (1 / (1 - q)) = 1 / q :=
      max_eq_left (one_div_le_one_div_of_le hq.1 (by linarith))
    rw [hmax]
    have h := chiSq_mul_log_ge_klNat_of_le_half (p := p) (q := q) hp hq.1 hle
    linarith
  · have hmax : max (1 / q) (1 / (1 - q)) = 1 / (1 - q) :=
      max_eq_right (one_div_le_one_div_of_le (by linarith [hq.2]) (by linarith))
    rw [hmax, ← singleBitKLNat_one_sub p q, ← singleBitChiSq_one_sub p q]
    have h := chiSq_mul_log_ge_klNat_of_le_half (p := 1 - p) (q := 1 - q)
      ⟨by linarith [hp.2], by linarith [hp.1]⟩ (by linarith [hq.2]) (by linarith)
    linarith

/-- **Lemma 4.5** (`lemma:chi-square-pseudolinear-with-dkl`, `main.tex:450`), base-2 form:
`χ²(p, q) ≥ (1 / 12) * kl(p, q) / log₂(max(1/q, 1/(1-q)))`. -/
theorem singleBitChiSq_ge_kl_div_logb {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    (1 / 12 : ℝ) * singleBitKL p q / Real.logb 2 (max (1 / q) (1 / (1 - q))) ≤
      singleBitChiSq p q := by
  have h1 : singleBitKL p q = singleBitKLNat p q / Real.log 2 := by
    simp only [singleBitKL_eq_add, singleBitKLNat_eq_add, Real.logb, add_div, mul_div_assoc]
  have h2 : Real.logb 2 (max (1 / q) (1 / (1 - q))) =
      Real.log (max (1 / q) (1 / (1 - q))) / Real.log 2 := rfl
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos one_lt_two)
  rw [h1, h2]
  have hcancel :
      (1 / 12 : ℝ) * (singleBitKLNat p q / Real.log 2) /
          (Real.log (max (1 / q) (1 / (1 - q))) / Real.log 2) =
        (1 / 12 : ℝ) * singleBitKLNat p q / Real.log (max (1 / q) (1 / (1 - q))) := by
    field_simp [hlog2]
  rw [hcancel]
  exact singleBitChiSq_ge_klNat_div_log hp hq

end Papers.arxiv_2408_02347
