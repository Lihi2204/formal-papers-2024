module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maik Gröger, Sascha Troscheit, "On
   continuum real trees of circle maps and their graphs", arXiv:2401.08479,
   https://arxiv.org/abs/2401.08479. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08479.DyadicZigZag
public import Papers.arxiv_2401_08479.PicardTheorem
public import Papers.arxiv_2401_08479.TreeVariationEquiv

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Section 6 Example 6.1 and Joint Non-Vacuity Witnesses

Formalizes Section 6 Example 6.1 (`zigZagReal`, `zigZagCircle`) of Gröger and Troscheit
(*On continuum real trees of circle maps and their graphs*, `arXiv:2401.08479`) under standard
Lean axioms, proving $0 < \overline{V}^p(f_p) = \frac{2^{1+p}}{2^p - 2} < V^p(f_p) = \infty$ and
$I(f_p) = p$ for $p > 1$, together with the joint non-vacuity witness `witness_zigZagTwo_joint`
(`zigZagCircle 2`).

## Source correspondence

- `ContinuumTreeDuals.tex` (`arXiv:2401.08479`, Section 6):
  - Example 6.1 (lines 1548–1579): `zigZagBlockPeakCount`, `zigZagReal`, `zigZagCircle`,
    `upperVariationContentOn_zigZagReal`, `upperVariationContent_zigZagCircle`,
    `circlePVariation_zigZagCircle_eq_top`, `variationIndex_zigZagCircle`,
    `discretisedPVariationOn_zpow_zigZagReal`,
    `discretisedPVariationOn_zpow_zigZagReal_of_isNat_rpow`,
    `discretisedPVariation_half_zigZagCircle_two`.

## Formalization Notes

- In `ContinuumTreeDuals.tex` line 1570 (intermediate display in Example 6.1), the paper writes
  $V_{2^{-k}}^p(f) = \frac{2^{1+p}}{2^p - 1}$ with $K_n = 2^{pn}$, omitting the finite-sum factor
  $(1 - 2^{-(p-1)k})$ and writing $2^p - 1$ for $2^p - 2$ (compare lines 1563 and 1573). For
  $K_n = \lfloor 2^{pn} \rfloor$ (`zigZagBlockPeakCount`), `discretisedPVariationOn_zpow_zigZagReal`
  evaluates $V_{2^{-k}}^p(g_p)$ for every $p > 1, k \ge 1$ (agreeing with
  $\frac{2^{1+p}}{2^p - 2}(1 - 2^{-(p-1)k})$ whenever $2^p \in \mathbb{N}$, e.g. $p = 2$,
  `discretisedPVariationOn_zpow_zigZagReal_of_isNat_rpow`). At $p = 2, k = 1$ ($r = 1/2$),
  `discretisedPVariation_half_zigZagCircle_two` gives exact circle-map value $V_{1/2}^2(f_2) = 2$,
  which is recorded in `erratum_example61_fixed_scale_eq_false` (see also
  `README.md#formalization-notes`).
-/

public section

open Filter Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2401_08479

/-! ### 1. Example 6.1: Dyadic Zig-Zag Family -/

/-- Peak count $K_n = \lfloor 2^{pn} \rfloor$ in the dyadic block $[2^{-n}, 2^{-(n-1)}]$ of
Example 6.1 (`ContinuumTreeDuals.tex`, lines 1548–1579). -/
noncomputable def zigZagBlockPeakCount (p : ℝ) (n : ℕ) : ℕ := Nat.floor ((2 : ℝ) ^ (p * n))

private lemma zigZagBlockPeakCount_pos {p : ℝ} (hp : 0 ≤ p) (n : ℕ) :
    1 ≤ zigZagBlockPeakCount p n :=
  Nat.le_floor (by simpa using Real.one_le_rpow (by norm_num) (mul_nonneg hp (Nat.cast_nonneg n)))

private lemma zigZagBlockPeakCount_two (n : ℕ) : zigZagBlockPeakCount 2 n = 4 ^ n := by
  have h : (2 : ℝ) ^ ((2 : ℝ) * (n : ℝ)) = ((4 ^ n : ℕ) : ℝ) := by
    rw [Real.rpow_mul (by norm_num), show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num, Real.rpow_natCast,
      Nat.cast_pow, Nat.cast_ofNat]
  rw [zigZagBlockPeakCount, h, Nat.floor_natCast]

/-- Real-line dyadic zig-zag excursion of Example 6.1 (`ContinuumTreeDuals.tex`,
lines 1548–1579). -/
noncomputable def zigZagReal (p : ℝ) (t : ℝ) : ℝ :=
  dyadicZigZag (zigZagBlockPeakCount p) (fun n ↦ (2 : ℝ) ^ (-(n : ℤ))) t

/-- For any `p : ℝ`, `zigZagReal p` is an excursion on `[0, 1]`. -/
theorem isExcursion_zigZagReal {p : ℝ} : IsExcursion (zigZagReal p) :=
  isExcursion_dyadicZigZag (fun _ _ ↦ by positivity) tendsto_zpow_two_neg

/-- Circle lift of `zigZagReal p` to `C(UnitAddCircle, ℝ)`. -/
noncomputable def zigZagCircle (p : ℝ) : C(UnitAddCircle, ℝ) :=
  liftIccToCircle (zigZagReal p) isExcursion_zigZagReal.continuousOn
    (isExcursion_zigZagReal.zero_eq.trans isExcursion_zigZagReal.one_eq.symm)

/-- For `1 < p`, `zigZagCircle p` is non-constant on `UnitAddCircle`. -/
theorem zigZagCircle_nontrivial {p : ℝ} (hp : 1 < p) :
    ∃ x y : UnitAddCircle, zigZagCircle p x ≠ zigZagCircle p y := by
  have hK := zigZagBlockPeakCount_pos (by linarith : 0 ≤ p) 1
  have hK1 : (1 : ℝ) ≤ zigZagBlockPeakCount p 1 := by exact_mod_cast hK
  let t₁ : ℝ := (2 : ℝ) ^ (-(1 : ℤ)) +
    (1 / (2 * (zigZagBlockPeakCount p 1 : ℝ))) * (2 : ℝ) ^ (-(1 : ℤ))
  have ht₁ : t₁ ∈ Ico (0 : ℝ) 1 := ⟨by dsimp [t₁]; positivity, by
    have : 1 / (2 * (zigZagBlockPeakCount p 1 : ℝ)) ≤ 1 / 2 :=
      div_le_div_of_nonneg_left zero_le_one zero_lt_two (by linarith)
    dsimp [t₁]; norm_num at this ⊢; linarith⟩
  have hpeak : zigZagReal p t₁ = (2 : ℝ) ^ (-(1 : ℤ)) := by
    have h := dyadicZigZag_peak (zigZagBlockPeakCount p)
      (fun n ↦ (2 : ℝ) ^ (-(n : ℤ))) (n := 1) (j := 0) le_rfl hK
    simpa [zigZagReal, t₁] using h
  refine ⟨0, (t₁ : UnitAddCircle), ?_⟩; dsimp only [zigZagCircle]
  rw [← AddCircle.coe_zero (p := (1 : ℝ)), liftIccToCircle_coe_Ico _ _ _
      (left_mem_Ico.mpr zero_lt_one), liftIccToCircle_coe_Ico _ _ _ ht₁,
    isExcursion_zigZagReal.zero_eq, hpeak]
  norm_num

private lemma ePVariationOn_zigZagReal_Icc_zero_zpow_eq_top {p : ℝ} (hp : 1 < p) (N : ℕ) :
    ePVariationOn p (zigZagReal p) (Icc 0 ((2 : ℝ) ^ (-(N : ℤ)))) = ⊤ := by
  have hp0 : 0 ≤ p := by linarith
  have hblock : ∀ n : ℕ, 1 ≤ n → 1 ≤ ePVariationOn p (zigZagReal p)
      (Icc ((2 : ℝ) ^ (-(n : ℤ))) ((2 : ℝ) ^ (-((n - 1 : ℕ) : ℤ)))) := fun n hn ↦ by
    obtain ⟨M, x, hM, hx_m, hx_0, hx_l, hx_s⟩ := exists_strictMono_step_chain_dyadicZigZag
      (K := zigZagBlockPeakCount p) (h := fun m ↦ (2 : ℝ) ^ (-(m : ℤ))) (r := (2 : ℝ) ^ (-(n : ℤ)))
      (by positivity) (fun _ ↦ 1) hn le_rfl (fun m _ ↦ zigZagBlockPeakCount_pos hp0 m)
      (fun _ _ ↦ le_rfl) (fun m hm ↦ by rw [Finset.mem_Icc] at hm; rw [show m = n by omega]; simp)
    have hM_eq : M = 2 * zigZagBlockPeakCount p n := by simpa using hM
    have hsum_le := mul_le_ePVariationOn_of_step_chain (p := p) (f := zigZagReal p)
      (s := Icc ((2 : ℝ) ^ (-(n : ℤ))) ((2 : ℝ) ^ (-((n - 1 : ℕ) : ℤ)))) hx_m
      (fun i ↦ ⟨hx_0 ▸ hx_m.monotone (Fin.zero_le i), hx_l ▸ hx_m.monotone (Fin.le_last i)⟩)
      (C := ENNReal.ofReal ((2 : ℝ) ^ (-p * (n : ℝ)))) fun i ↦ by
        rw [edist_dist, Real.dist_eq]; simp_rw [zigZagReal]
        rw [hx_s i, ENNReal.ofReal_rpow_of_pos (by positivity)]
        refine le_of_eq ?_; congr 1
        rw [← Real.rpow_intCast, ← Real.rpow_mul zero_lt_two.le]; congr 1; simp [mul_comm]
    have h2pn : (2 : ℝ) ≤ (2 : ℝ) ^ (p * (n : ℝ)) := (Real.rpow_one 2).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (one_le_mul_of_one_le_of_one_le hp.le (by exact_mod_cast hn)))
    have hK_ge : (2 : ℝ) ^ (p * (n : ℝ)) ≤ 2 * (zigZagBlockPeakCount p n : ℝ) := by
      have := Nat.sub_one_lt_floor ((2 : ℝ) ^ (p * (n : ℝ))); rw [zigZagBlockPeakCount]; linarith
    have hge1 : (1 : ℝ) ≤ (2 * (zigZagBlockPeakCount p n : ℝ)) * (2 : ℝ) ^ (-p * (n : ℝ)) :=
      (by rw [← Real.rpow_add zero_lt_two]; simp :
        (1 : ℝ) = (2 : ℝ) ^ (p * (n : ℝ)) * (2 : ℝ) ^ (-p * (n : ℝ))).trans_le
        (mul_le_mul_of_nonneg_right hK_ge (by positivity))
    calc (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((2 * (zigZagBlockPeakCount p n : ℝ)) *
            (2 : ℝ) ^ (-p * (n : ℝ))) := by simpa using ENNReal.ofReal_le_ofReal hge1
      _ = (M : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) ^ (-p * (n : ℝ))) := by
          rw [hM_eq, ENNReal.ofReal_mul (by positivity), show 2 * (zigZagBlockPeakCount p n : ℝ) =
            ((2 * zigZagBlockPeakCount p n : ℕ) : ℝ) by push_cast; ring, ENNReal.ofReal_natCast]
      _ ≤ _ := hsum_le
  have hlower : ∀ k : ℕ, (k : ℝ≥0∞) ≤
      ePVariationOn p (zigZagReal p) (Icc 0 ((2 : ℝ) ^ (-(N : ℤ)))) := fun k ↦ by
    have hk_le : (k : ℝ≥0∞) ≤ ePVariationOn p (zigZagReal p)
        (Icc ((2 : ℝ) ^ (-((N + k : ℕ) : ℤ))) ((2 : ℝ) ^ (-(N : ℤ)))) := by
      induction k with
      | zero => simp
      | succ k ih =>
        have hle1 : -((N + (k + 1) : ℕ) : ℤ) ≤ -(N + k : ℤ) := by omega
        have hle2 : -((N + k : ℕ) : ℤ) ≤ -(N : ℤ) := by omega
        have hadd := ePVariationOn_Icc_add_Icc_le (zigZagReal p) (p := p)
          (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hle1)
          (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hle2)
        have hbl := hblock (N + (k + 1)) (by omega)
        rw [show N + (k + 1) - 1 = N + k by omega] at hbl
        push_cast; exact (add_le_add ih hbl).trans (by rw [add_comm]; exact hadd)
    exact hk_le.trans (ePVariationOn.mono _ (Icc_subset_Icc (by positivity) le_rfl))
  by_contra! hne
  let v := (ePVariationOn p (zigZagReal p) (Icc 0 ((2 : ℝ) ^ (-(N : ℤ))))).toReal
  obtain ⟨k, hk⟩ := exists_nat_gt v
  exact (hlower k).not_gt <| by
    rw [← ENNReal.ofReal_toReal hne, ← ENNReal.ofReal_natCast]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ENNReal.toReal_nonneg hk)).mpr hk

/-- On `[0, 1]`, the `p`-variation of `zigZagReal p` diverges for `1 < p`. -/
theorem ePVariationOn_zigZagReal_eq_top {p : ℝ} (hp : 1 < p) :
    ePVariationOn p (zigZagReal p) (Icc 0 1) = ⊤ := by
  simpa using ePVariationOn_zigZagReal_Icc_zero_zpow_eq_top hp 0

/-- For `1 < p`, `circlePVariation p (zigZagCircle p) = ⊤` regardless of `circleMinPoint`. -/
theorem circlePVariation_zigZagCircle_eq_top {p : ℝ} (hp : 1 < p) :
    circlePVariation p (zigZagCircle p) = ⊤ := by
  rw [circlePVariation_def]
  obtain ⟨s₀, hs₀, _, hshift⟩ :=
    circleExcursion_liftIccToCircle_eq (isExcursion_zigZagReal (p := p))
  rcases eq_or_lt_of_le hs₀.1 with rfl | hs₀_pos
  · rw [ePVariationOn.congr (g := zigZagReal p) fun t ht ↦ by
      dsimp only [zigZagCircle]
      rw [hshift t ht, sub_zero, zero_add, ite_eq_left_iff.mpr fun h ↦ absurd ht.2 h]]
    exact ePVariationOn_zigZagReal_eq_top hp
  · obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt s₀⁻¹ (by norm_num : (1 : ℝ) < 2)
    have hm_le : (2 : ℝ) ^ (-(m : ℤ)) ≤ s₀ := by
      rw [zpow_neg, zpow_natCast, inv_le_comm₀ (by positivity) hs₀_pos]; exact hm.le
    let s : Set ℝ := Icc (1 - s₀) (1 - s₀ + (2 : ℝ) ^ (-(m : ℤ)))
    have hs_sub : s ⊆ Icc 0 1 := fun t ht ↦
      ⟨le_trans (sub_nonneg.mpr hs₀.2.le) ht.1, by linarith [ht.2]⟩
    let φ : ℝ → ℝ := fun t ↦ t - (1 - s₀)
    have hcongr : EqOn (circleExcursion (zigZagCircle p)) (zigZagReal p ∘ φ) s := fun t ht ↦ by
      dsimp only [zigZagCircle, φ]; rw [hshift t (hs_sub ht)]
      rcases eq_or_lt_of_le ht.1 with rfl | hgt
      · simp [isExcursion_zigZagReal.one_eq, isExcursion_zigZagReal.zero_eq]
      · rw [ite_eq_right_iff.mpr (fun hle ↦ absurd hle hgt.not_ge)]; congr 1; ring
    have htop : ePVariationOn p (zigZagReal p ∘ φ) s = ⊤ := by
      have himg : φ '' s = Icc 0 ((2 : ℝ) ^ (-(m : ℤ))) := Subset.antisymm
        (image_subset_iff.mpr fun t ht ↦
          ⟨by dsimp [φ]; linarith [ht.1], by dsimp [φ]; linarith [ht.2]⟩)
        fun u hu ↦ ⟨u + (1 - s₀), ⟨by linarith [hu.1], by linarith [hu.2]⟩, by dsimp [φ]; ring⟩
      rw [ePVariationOn.comp_eq_of_monotoneOn _ _ (fun _ _ _ _ huv ↦ sub_le_sub_right huv _), himg]
      exact ePVariationOn_zigZagReal_Icc_zero_zpow_eq_top hp m
    rw [← ePVariationOn.congr hcongr] at htop; exact top_unique (htop ▸ ePVariationOn.mono _ hs_sub)

/-- For `1 < p`, `zigZagCircle p` also has infinite `1`-variation. -/
theorem circlePVariation_one_zigZagCircle_eq_top {p : ℝ} (hp : 1 < p) :
    circlePVariation 1 (zigZagCircle p) = ⊤ := by
  have hle1 : ∀ t ∈ Icc (0 : ℝ) 1, zigZagReal p t ≤ 1 := fun t ht ↦
    dyadicZigZag_le_of_le_zpow (k := 0) (fun _ _ ↦ by positivity) zero_le_one
      (fun n hn ↦ zpow_le_one_of_nonpos₀ (by norm_num) (by omega)) (by simpa using ht)
  obtain ⟨s₀, hs₀, _, hshift⟩ :=
    circleExcursion_liftIccToCircle_eq (isExcursion_zigZagReal (p := p))
  have hbd : ∀ z ∈ Icc (0 : ℝ) 1, circleExcursion (zigZagCircle p) z ≤ 1 := fun z hz ↦ by
    dsimp only [zigZagCircle]; rw [hshift z hz]; split_ifs <;>
      exact hle1 _ ⟨by linarith [hs₀.1, hz.1], by linarith [hs₀.2, hz.2]⟩
  have hcmp := ePVariationOn_le_mul_of_edist_le zero_le_one hp.le
    (f := circleExcursion (zigZagCircle p)) (s := Icc 0 1) fun x hx y hy ↦ by
      have hex := isExcursion_circleExcursion (zigZagCircle p)
      rw [edist_dist, Real.dist_eq]
      exact ENNReal.ofReal_le_one.mpr (abs_sub_le_iff.mpr
        ⟨by linarith [hbd x hx, hex.nonneg hy], by linarith [hbd y hy, hex.nonneg hx]⟩)
  rw [ENNReal.one_rpow, one_mul, ← circlePVariation_def, ← circlePVariation_def,
    circlePVariation_zigZagCircle_eq_top hp] at hcmp
  exact top_unique hcmp

private lemma geom_sum_Icc_one {q : ℝ} (hq : q ≠ 1) (m : ℕ) :
    ∑ n ∈ Finset.Icc 1 m, q ^ n = q * (q ^ m - 1) / (q - 1) := by
  have hsub : q - 1 ≠ 0 := sub_ne_zero.mpr hq
  induction m with
  | zero => simp
  | succ m ih =>
    rw [finset_Icc_insert_succ (by omega), Finset.sum_insert (by simp), ih]
    field_simp [hsub]; ring

private lemma upperVariationContentOn_zigZag_shift {p : ℝ} (hp : 1 < p) {s₀ : ℝ}
    (hs₀ : s₀ ∈ Ico (0 : ℝ) 1) {g₀ : ℝ → ℝ} (hcont : ContinuousOn g₀ (Icc 0 1))
    (hg₀ : EqOn g₀ (fun t ↦ if t ≤ 1 - s₀ then zigZagReal p (s₀ + t)
      else zigZagReal p (s₀ + t - 1)) (Icc 0 1)) :
    upperVariationContentOn p g₀ = ENNReal.ofReal (2 ^ (1 + p) / (2 ^ p - 2)) := by
  have hp0 : 0 ≤ p := by linarith
  let q : ℝ := (2 : ℝ) ^ (p - 1)
  have hq1 : 1 < q := (Real.rpow_zero 2).symm.trans_lt
    (Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith))
  have hq_pos : 0 < q := by positivity
  have hq_sub_pos : 0 < q - 1 := by linarith
  let L : ℝ := 2 ^ (1 + p) / (2 ^ p - 2)
  have hL_eq : L = 2 * q / (q - 1) := by
    have h2q : 2 * q = (2 : ℝ) ^ p := by
      dsimp [q]; nth_rw 1 [← Real.rpow_one 2]; rw [← Real.rpow_add zero_lt_two]; ring_nf
    dsimp [L]; rw [Real.rpow_add zero_lt_two, Real.rpow_one, ← h2q]; field_simp [hq_sub_pos.ne']
  have hL_pos : 0 < L := by rw [hL_eq]; positivity
  have hpow_q : ∀ m : ℕ, (2 : ℝ) ^ (p * (m : ℝ)) * (2 : ℝ) ^ (-(m : ℤ)) = q ^ m := fun m ↦ by
    dsimp [q]; rw [← Real.rpow_intCast, ← Real.rpow_add zero_lt_two, ← Real.rpow_natCast,
      ← Real.rpow_mul zero_lt_two.le]; congr 1; simp; ring
  have hupper : upperVariationContentOn p g₀ ≤ ENNReal.ofReal L := by
    rw [upperVariationContentOn_def]; refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with r ⟨hr0, hr_half⟩
    refine ENNReal.ofReal_le_ofReal ?_; classical
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt r⁻¹ (by norm_num : (1 : ℝ) < 2)
    have hex : ∃ k : ℕ, (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) < r := ⟨m, by
      rw [zpow_neg, zpow_natCast, inv_lt_comm₀ (by positivity) hr0]
      exact hm.trans_le (pow_le_pow_right₀ (by norm_num) (Nat.le_succ m))⟩
    let k : ℕ := Nat.find hex
    have hk_spec : (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) < r := Nat.find_spec hex
    rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
    · exfalso; rw [hk0] at hk_spec; simp at hk_spec; linarith
    have hk_le : r ≤ (2 : ℝ) ^ (-(k : ℤ)) := not_lt.mp <| by
      have := Nat.find_min hex (by omega : k - 1 < k); rwa [Nat.sub_add_cancel hk_pos] at this
    have hstep_r := discretisedStepCount_dyadicZigZag_shift_le (K := zigZagBlockPeakCount p)
      (h := fun n ↦ (2 : ℝ) ^ (-(n : ℤ))) (fun _ _ ↦ by positivity) hs₀ hcont
      (fun t ht ↦ by simpa [zigZagReal] using hg₀ ht) hk_pos hr0 fun t ht ↦
      (dyadicZigZag_le_of_le_zpow (k := k) (fun _ _ ↦ by positivity) (by positivity)
        (fun n hn ↦ zpow_le_zpow_right₀ (by norm_num) (by omega)) ht).trans_lt hk_spec
    have hvar_0 := ePVariationOn_one_dyadicZigZag_Icc_le
      (K := zigZagBlockPeakCount p) (h := fun n ↦ (2 : ℝ) ^ (-(n : ℤ)))
      (fun _ _ ↦ by positivity) k
    rw [ePVariationOn_one] at hvar_0
    have hvar_le :
        (eVariationOn (dyadicZigZag (zigZagBlockPeakCount p) (fun n ↦ (2 : ℝ) ^ (-(n : ℤ))))
          (Icc ((2 : ℝ) ^ (-(k : ℤ))) 1)).toReal ≤
        ∑ n ∈ Finset.Icc 1 k, 2 * (zigZagBlockPeakCount p n : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hvar_0).trans_eq
        (ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ by positivity))
    have hsum_q : ∑ n ∈ Finset.Icc 1 k, 2 * (zigZagBlockPeakCount p n : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) ≤
        2 * (q * (q ^ k - 1) / (q - 1)) := by
      rw [← geom_sum_Icc_one hq1.ne' k, Finset.mul_sum]; refine Finset.sum_le_sum fun n _ ↦ ?_
      rw [← hpow_q n, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (Nat.floor_le (Real.rpow_nonneg (by norm_num) _)) (by positivity)) zero_le_two
    have hrp : r ^ (p - 1) ≤ (q ^ k)⁻¹ :=
      (Real.rpow_le_rpow hr0.le hk_le (by linarith)).trans_eq (by
        dsimp [q]; rw [← Real.rpow_intCast, ← Real.rpow_mul zero_lt_two.le, ← Real.rpow_natCast,
          ← Real.rpow_mul zero_lt_two.le, ← Real.rpow_neg zero_lt_two.le]; congr 1; simp; ring)
    have hgeom_le : 2 * (q * (q ^ k - 1) / (q - 1)) ≤ 2 * q * q ^ k / (q - 1) := by
      rw [mul_div_assoc', div_le_div_iff_of_pos_right hq_sub_pos]; nlinarith
    have hprod_le : (discretisedStepCount r g₀ : ℝ) * r ≤ 2 * q * q ^ k / (q - 1) :=
      hstep_r.trans ((hvar_le.trans hsum_q).trans hgeom_le)
    calc discretisedPVariationOn p r g₀
        = ((discretisedStepCount r g₀ : ℝ) * r) * r ^ (p - 1) := by
          rw [discretisedPVariationOn_def, show r ^ p = r * r ^ (p - 1) by
            nth_rw 2 [← Real.rpow_one r]; rw [← Real.rpow_add hr0]; ring_nf]; ring
      _ ≤ (2 * q * q ^ k / (q - 1)) * (q ^ k)⁻¹ :=
          mul_le_mul hprod_le hrp (by positivity) (by positivity)
      _ = L := by rw [hL_eq]; field_simp [(pow_pos hq_pos k).ne', hq_sub_pos.ne']
  have hlower : ENNReal.ofReal L ≤ upperVariationContentOn p g₀ := by
    have hex_shift : ∃ N₀ : ℕ, ∃ c : ℝ, ∀ u ∈ Ioc (0 : ℝ) ((2 : ℝ) ^ (-(N₀ : ℤ))),
        u + c ∈ Icc (0 : ℝ) 1 ∧ g₀ (u + c) = zigZagReal p u := by
      rcases eq_or_lt_of_le hs₀.1 with rfl | hs₀_pos
      · refine ⟨0, 0, fun u hu ↦ ?_⟩
        have hu2 : u ≤ 1 := by simpa using hu.2
        rw [add_zero]; exact ⟨⟨hu.1.le, hu2⟩, by rw [hg₀ ⟨hu.1.le, hu2⟩]; simp [hu2]⟩
      · obtain ⟨N₀, hN₀⟩ := pow_unbounded_of_one_lt s₀⁻¹ (by norm_num : (1 : ℝ) < 2)
        have hN₀_le : (2 : ℝ) ^ (-(N₀ : ℤ)) ≤ s₀ := by
          rw [zpow_neg, zpow_natCast, inv_le_comm₀ (by positivity) hs₀_pos]; exact hN₀.le
        refine ⟨N₀, 1 - s₀, fun u hu ↦ ?_⟩
        have hu1 : u + (1 - s₀) ∈ Icc (0 : ℝ) 1 :=
          ⟨by linarith [hu.1, hs₀.2], by linarith [hu.2, hN₀_le]⟩
        refine ⟨hu1, ?_⟩; rw [hg₀ hu1]; dsimp only
        rw [ite_eq_right_iff.mpr (fun hle ↦ by linarith [hu.1])]; congr 1; ring
    obtain ⟨N₀, c, hc_shift⟩ := hex_shift
    have hN₀ : ∀ k ≥ N₀ + 1,
        ∑ n ∈ Finset.Icc (N₀ + 1) k, 2 * zigZagBlockPeakCount p n * 2 ^ (k - n) ≤
        discretisedStepCount ((2 : ℝ) ^ (-(k : ℤ))) g₀ := fun k hk ↦ by
      obtain ⟨M, u, hM, hu_mono, hu_0, hu_last, hu_step⟩ :=
        exists_strictMono_step_chain_dyadicZigZag (K := zigZagBlockPeakCount p)
          (h := fun n ↦ (2 : ℝ) ^ (-(n : ℤ))) (r := (2 : ℝ) ^ (-(k : ℤ))) (by positivity)
          (fun n ↦ 2 ^ (k - n)) (by omega) hk (fun n _ ↦ zigZagBlockPeakCount_pos hp0 n)
          (fun _ _ ↦ Nat.one_le_pow _ _ (by norm_num)) fun n hn ↦ by
            have := (Finset.mem_Icc.mp hn).2
            rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
            congr 1; omega
      have hu_mem : ∀ i, u i ∈ Ioc (0 : ℝ) ((2 : ℝ) ^ (-(N₀ : ℤ))) := fun i ↦
        ⟨lt_of_lt_of_le (by rw [hu_0]; positivity) (hu_mono.monotone (Fin.zero_le i)),
          le_trans (hu_last ▸ hu_mono.monotone (Fin.le_last i))
            (by rw [show N₀ + 1 - 1 = N₀ by omega])⟩
      rw [← hM]
      refine HasDiscretisedStepPartition.le_discretisedStepCount (by positivity) hcont
        (hasDiscretisedStepPartition_iff.mpr ⟨fun i ↦ ⟨u i + c, (hc_shift _ (hu_mem i)).1⟩,
          fun _ _ hab ↦ by change u _ + c < u _ + c; linarith [hu_mono hab], fun i ↦ by
            rw [(hc_shift _ (hu_mem i.succ)).2, (hc_shift _ (hu_mem i.castSucc)).2, zigZagReal]
            exact hu_step i⟩)
    let C : ℝ := L + 2 * (∑ n ∈ Finset.Icc 1 N₀, q ^ n) + 2
    have hstep_low : ∀ k ≥ N₀ + 1,
        L - C * (q ^ k)⁻¹ ≤ discretisedPVariationOn p ((2 : ℝ) ^ (-(k : ℤ))) g₀ := fun k hk ↦ by
      have hM : (∑ n ∈ Finset.Icc (N₀ + 1) k,
          2 * (zigZagBlockPeakCount p n : ℝ) * (2 : ℝ) ^ (k - n : ℕ)) ≤
          (discretisedStepCount ((2 : ℝ) ^ (-(k : ℤ))) g₀ : ℝ) := by
        have := Nat.cast_le (α := ℝ).mpr (hN₀ k hk); push_cast at this; exact this
      have hmul_k : ∀ n ≤ k, (2 : ℝ) ^ (k - n : ℕ) * ((2 : ℝ) ^ (-(k : ℤ))) ^ p =
          (2 : ℝ) ^ (-(n : ℤ)) * (q ^ k)⁻¹ := fun n hnk ↦ by
        rw [show ((2 : ℝ) ^ (-(k : ℤ))) ^ p = (2 : ℝ) ^ (-p * (k : ℝ)) by
            rw [← Real.rpow_intCast, ← Real.rpow_mul zero_lt_two.le]; simp [mul_comm],
          ← Real.rpow_natCast, Nat.cast_sub hnk, ← Real.rpow_add zero_lt_two]
        dsimp [q]; rw [← Real.rpow_intCast, ← Real.rpow_natCast, ← Real.rpow_mul zero_lt_two.le,
          ← Real.rpow_neg zero_lt_two.le, ← Real.rpow_add zero_lt_two]; congr 1; simp; ring
      have hsum1 : ∑ n ∈ Finset.Icc (N₀ + 1) k, q ^ n =
          (∑ n ∈ Finset.Icc 1 k, q ^ n) - ∑ n ∈ Finset.Icc 1 N₀, q ^ n := by
        have hdisj : Disjoint (Finset.Icc 1 N₀) (Finset.Icc (N₀ + 1) k) :=
          Finset.disjoint_left.mpr fun _ h1 h2 ↦ by rw [Finset.mem_Icc] at h1 h2; omega
        rw [show Finset.Icc 1 k = Finset.Icc 1 N₀ ∪ Finset.Icc (N₀ + 1) k from by
          ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega, Finset.sum_union hdisj]; ring
      have hsum2 : ∑ n ∈ Finset.Icc (N₀ + 1) k, (2 : ℝ) ^ (-(n : ℤ)) ≤ 1 := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left (Nat.succ_pos N₀))
          fun _ _ _ ↦ by positivity).trans ?_
        have hsum_half : ∑ n ∈ Finset.Icc 1 k, (2 : ℝ) ^ (-(n : ℤ)) =
            ∑ n ∈ Finset.Icc 1 k, (1 / 2 : ℝ) ^ n :=
          Finset.sum_congr rfl fun n _ ↦ by rw [zpow_neg, zpow_natCast, one_div, inv_pow]
        rw [hsum_half, geom_sum_Icc_one (by norm_num)]
        have h2 : (1 / 2 : ℝ) * ((1 / 2) ^ k - 1) / (1 / 2 - 1) = 1 - (1 / 2) ^ k := by ring
        linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k by positivity]
      calc L - C * (q ^ k)⁻¹
          = (2 * (q * (q ^ k - 1) / (q - 1) - ∑ n ∈ Finset.Icc 1 N₀, q ^ n) - 2 * 1) *
              (q ^ k)⁻¹ := by
            dsimp [C]; rw [hL_eq]; field_simp [(pow_pos hq_pos k).ne', hq_sub_pos.ne']; ring
        _ ≤ (∑ n ∈ Finset.Icc (N₀ + 1) k, (2 * q ^ n - 2 * (2 : ℝ) ^ (-(n : ℤ)))) * (q ^ k)⁻¹ :=
          mul_le_mul_of_nonneg_right (by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum1,
              geom_sum_Icc_one hq1.ne' k]; linarith) (by positivity)
        _ = ∑ n ∈ Finset.Icc (N₀ + 1) k, (2 * q ^ n - 2 * (2 : ℝ) ^ (-(n : ℤ))) * (q ^ k)⁻¹ :=
            Finset.sum_mul _ _ _
        _ ≤ ∑ n ∈ Finset.Icc (N₀ + 1) k,
              2 * (zigZagBlockPeakCount p n : ℝ) * (2 : ℝ) ^ (k - n : ℕ) *
                ((2 : ℝ) ^ (-(k : ℤ))) ^ p := Finset.sum_le_sum fun n hn ↦ by
            rw [mul_assoc (2 * (zigZagBlockPeakCount p n : ℝ)), hmul_k n (Finset.mem_Icc.mp hn).2,
              ← mul_assoc]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [← hpow_q n]; dsimp [zigZagBlockPeakCount]
            nlinarith [Nat.sub_one_lt_floor ((2 : ℝ) ^ (p * (n : ℝ))),
              show (0 : ℝ) < (2 : ℝ) ^ (-(n : ℤ)) by positivity]
        _ ≤ discretisedPVariationOn p ((2 : ℝ) ^ (-(k : ℤ))) g₀ := by
            rw [← Finset.sum_mul, discretisedPVariationOn_def]
            exact mul_le_mul_of_nonneg_right hM (by positivity)
    rw [upperVariationContentOn_def]; refine le_of_not_gt fun hlt ↦ ?_
    set S := limsup (fun r : ℝ ↦ ENNReal.ofReal (discretisedPVariationOn p r g₀)) (𝓝[>] 0)
    have hS_ne : S ≠ ⊤ := hlt.ne_top
    have hS_lt : S.toReal < L := by
      simpa [ENNReal.toReal_ofReal hL_pos.le] using
        (ENNReal.toReal_lt_toReal hS_ne ENNReal.ofReal_ne_top).mpr hlt
    let b : ℝ := (S.toReal + L) / 2
    have hb_gt : S < ENNReal.ofReal b := by
      rw [← ENNReal.ofReal_toReal hS_ne]
      exact (ENNReal.ofReal_lt_ofReal_iff (by
        dsimp [b]; linarith [ENNReal.toReal_nonneg (a := S), hL_pos])).mpr (by dsimp [b]; linarith)
    have htend_inv : Tendsto (fun k : ℕ ↦ C * (q ^ k)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt hq1)).const_mul C
    have hev_k : ∀ᶠ k : ℕ in atTop,
        ENNReal.ofReal b ≤
          ENNReal.ofReal (discretisedPVariationOn p ((2 : ℝ) ^ (-(k : ℤ))) g₀) := by
      filter_upwards [eventually_ge_atTop (N₀ + 1),
        htend_inv.eventually (gt_mem_nhds (by dsimp [b]; linarith : 0 < L - b))] with k hk hck
      exact ENNReal.ofReal_le_ofReal (by dsimp [b] at hck ⊢; linarith [hstep_low k hk])
    exact hb_gt.not_ge (le_limsup_of_frequently_le' ((tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_zpow_two_neg, Eventually.of_forall fun k ↦ zpow_pos zero_lt_two _⟩).frequently
        hev_k.frequently))
  exact le_antisymm hupper hlower

/-- Example 6.1: exact upper `p`-variation content on `[0, 1]` of `zigZagReal p`. -/
theorem upperVariationContentOn_zigZagReal {p : ℝ} (hp : 1 < p) :
    upperVariationContentOn p (zigZagReal p) = ENNReal.ofReal (2 ^ (1 + p) / (2 ^ p - 2)) :=
  upperVariationContentOn_zigZag_shift hp (left_mem_Ico.mpr zero_lt_one)
    isExcursion_zigZagReal.continuousOn fun _ ht ↦ by
      simp only [zero_add, sub_zero, ht.2, ↓reduceIte]

/-- Example 6.1: exact upper `p`-variation content of `zigZagCircle p` regardless of
`circleMinPoint`. -/
theorem upperVariationContent_zigZagCircle {p : ℝ} (hp : 1 < p) :
    upperVariationContent p (zigZagCircle p) = ENNReal.ofReal (2 ^ (1 + p) / (2 ^ p - 2)) := by
  obtain ⟨s₀, hs₀, _, hshift⟩ :=
    circleExcursion_liftIccToCircle_eq (isExcursion_zigZagReal (p := p))
  rw [upperVariationContent_def]
  simp_rw [discretisedPVariation_def]
  rw [← upperVariationContentOn_def]
  exact upperVariationContentOn_zigZag_shift hp hs₀
    (isExcursion_circleExcursion (zigZagCircle p)).continuousOn hshift

/-- Specialization of Example 6.1 at `p = 2`: `upperVariationContent 2 (zigZagCircle 2) = 4`. -/
theorem upperVariationContent_zigZagCircle_two :
    upperVariationContent 2 (zigZagCircle 2) = ENNReal.ofReal 4 := by
  rw [upperVariationContent_zigZagCircle (p := 2) one_lt_two]; norm_num

/-- Specialization of Example 6.1 at `p = 2`: `circlePVariation 2 (zigZagCircle 2) = ⊤`. -/
theorem circlePVariation_two_zigZagCircle_eq_top :
    circlePVariation 2 (zigZagCircle 2) = ⊤ :=
  circlePVariation_zigZagCircle_eq_top (p := 2) one_lt_two

private lemma step_count_ge_eight_of_alt {g₀ : ℝ → ℝ} (hcont : ContinuousOn g₀ (Icc 0 1))
    (x : Fin 9 → Icc (0 : ℝ) 1) (hx_mono : StrictMono x)
    (hval : ∀ j : Fin 9, g₀ (x j).1 = if Even j.1 then 0 else 1 / 2) :
    8 ≤ discretisedStepCount (1 / 2) g₀ :=
  HasDiscretisedStepPartition.le_discretisedStepCount (by norm_num) hcont
    (hasDiscretisedStepPartition_iff.mpr ⟨x, hx_mono, fun i ↦ by
      rw [hval i.succ, hval i.castSucc]; simp only [Fin.val_castSucc, Fin.val_succ]
      rcases Nat.even_or_odd i.1 with hev | hodd
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.not_even_iff_odd.mpr hev.add_one)),
          ite_eq_left_iff.mpr (fun h ↦ absurd hev h)]; norm_num
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hodd.add_one h),
          ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.not_even_iff_odd.mpr hodd))]; norm_num⟩)

/-- Exact discretised `2`-variation of `zigZagCircle 2` at scale `r = 1 / 2`. -/
theorem discretisedPVariation_half_zigZagCircle_two :
    discretisedPVariation 2 (1 / 2) (zigZagCircle 2) = 2 := by
  let g₀ := circleExcursion (zigZagCircle 2)
  have hcont := (isExcursion_circleExcursion (zigZagCircle 2)).continuousOn
  obtain ⟨s₀, hs₀, hzs₀, hshift⟩ :=
    circleExcursion_liftIccToCircle_eq (isExcursion_zigZagReal (p := 2))
  have hup : discretisedStepCount (1 / 2) g₀ ≤ 8 := by
    have hlow : ∀ t ∈ Icc (0 : ℝ) ((2 : ℝ) ^ (-(1 : ℤ))),
        dyadicZigZag (zigZagBlockPeakCount 2) (fun n ↦ (2 : ℝ) ^ (-(n : ℤ))) t < 1 / 2 := by
      intro t ht
      refine (dyadicZigZag_le_of_le_zpow (k := 1) (B := (1 / 4 : ℝ)) (fun _ _ ↦ by positivity)
        (by norm_num) (fun n hn ↦ ?_) ht).trans_lt (by norm_num)
      have hle : -(n : ℤ) ≤ -(2 : ℤ) := by omega
      exact (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hle).trans_eq (by norm_num)
    have hle := discretisedStepCount_dyadicZigZag_shift_le (K := zigZagBlockPeakCount 2)
      (h := fun n ↦ (2 : ℝ) ^ (-(n : ℤ))) (fun _ _ ↦ by positivity) hs₀ (g₀ := g₀) hcont
      (fun t ht ↦ by dsimp only [g₀, zigZagCircle]; simpa [zigZagReal] using hshift t ht)
      (k := 1) le_rfl (r := 1 / 2) (by norm_num) hlow
    have hvar_0 := ePVariationOn_one_dyadicZigZag_Icc_le
      (K := zigZagBlockPeakCount 2) (h := fun n ↦ (2 : ℝ) ^ (-(n : ℤ)))
      (fun _ _ ↦ by positivity) 1
    rw [ePVariationOn_one] at hvar_0
    have hvar : (eVariationOn (dyadicZigZag (zigZagBlockPeakCount 2)
        (fun n ↦ (2 : ℝ) ^ (-(n : ℤ)))) (Icc ((2 : ℝ) ^ (-(1 : ℤ))) 1)).toReal ≤ 4 :=
      ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hvar_0).trans_eq (ENNReal.toReal_ofReal
        (Finset.sum_nonneg fun _ _ ↦ by positivity))).trans_eq (by
          rw [Finset.Icc_self 1, Finset.sum_singleton, zigZagBlockPeakCount_two]; norm_num)
    simp only [zpow_neg, zpow_natCast] at hle hvar; norm_num at hle hvar
    exact_mod_cast (show (discretisedStepCount (1 / 2) g₀ : ℝ) ≤ 8 by linarith)
  have hgrid : ∀ j : ℕ, j ≤ 8 →
      zigZagReal 2 (1 / 2 + (j : ℝ) / 16) = if Even j then 0 else 1 / 2 := fun j hj ↦ by
    rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [← two_mul, ite_eq_left_iff.mpr (fun h ↦ absurd (even_two_mul m) h), zigZagReal,
        show 1 / 2 + ((2 * m : ℕ) : ℝ) / 16 = (2 : ℝ) ^ (-(1 : ℤ)) +
          ((m : ℝ) / (zigZagBlockPeakCount 2 1 : ℝ)) * (2 : ℝ) ^ (-(1 : ℤ)) by
            rw [zigZagBlockPeakCount_two]; push_cast; norm_num; ring]
      exact dyadicZigZag_valley _ _ le_rfl (by rw [zigZagBlockPeakCount_two]; omega)
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.not_even_iff_odd.mpr ⟨m, rfl⟩)), zigZagReal,
        show 1 / 2 + ((2 * m + 1 : ℕ) : ℝ) / 16 = (2 : ℝ) ^ (-(1 : ℤ)) +
          ((2 * (m : ℝ) + 1) / (2 * (zigZagBlockPeakCount 2 1 : ℝ))) * (2 : ℝ) ^ (-(1 : ℤ)) by
            rw [zigZagBlockPeakCount_two]; push_cast; norm_num; ring]
      simpa using dyadicZigZag_peak (zigZagBlockPeakCount 2) (fun n ↦ (2 : ℝ) ^ (-(n : ℤ)))
        le_rfl (by rw [zigZagBlockPeakCount_two]; omega)
  have hlo : 8 ≤ discretisedStepCount (1 / 2) g₀ := by
    rcases le_or_gt s₀ (1 / 2) with hs_le | hs_gt
    · let x : Fin 9 → Icc (0 : ℝ) 1 := fun i ↦
        ⟨1 / 2 + (i.1 : ℝ) / 16 - s₀, by linarith [hs_le, Nat.cast_nonneg (α := ℝ) i.1], by
          have : (i.1 : ℝ) ≤ 8 := by exact_mod_cast Nat.le_of_lt_succ i.2
          linarith [hs₀.1]⟩
      refine step_count_ge_eight_of_alt hcont x (fun a b hab ↦ by
        change (x a).1 < (x b).1; dsimp [x]; gcongr; exact_mod_cast hab) fun j ↦ ?_
      have hle1 : (x j).1 ≤ 1 - s₀ := by
        have : (j.1 : ℝ) ≤ 8 := by exact_mod_cast Nat.le_of_lt_succ j.2
        dsimp [x]; linarith
      dsimp only [g₀, zigZagCircle]
      rw [hshift (x j).1 (x j).2, ite_eq_left_iff.mpr (fun h ↦ absurd hle1 h),
        show s₀ + (x j).1 = 1 / 2 + (j.1 : ℝ) / 16 by dsimp [x]; ring]
      exact hgrid j.1 (Nat.le_of_lt_succ j.2)
    · have hs₀_mem : s₀ ∈ Icc ((2 : ℝ) ^ (-(1 : ℤ))) ((2 : ℝ) ^ (-((1 - 1 : ℕ) : ℤ))) :=
        ⟨by norm_num; exact hs_gt.le, by norm_num; exact hs₀.2.le⟩
      let u : ℝ := (s₀ - 1 / 2) * 2
      have hu : u ∈ Ioo (0 : ℝ) 1 := ⟨by dsimp [u]; linarith, by dsimp [u]; linarith [hs₀.2]⟩
      let m : ℕ := Nat.floor (4 * u)
      have hm_lt : m < 4 := (Nat.floor_lt (by linarith [hu.1])).mpr (by norm_num; linarith [hu.2])
      have hut : unitTent (4 * u - m) = 0 := by
        have hmt : multiTent 4 u = 0 := by
          have hz := hzs₀; rw [zigZagReal, dyadicZigZag_eq_on_block _ _ le_rfl hs₀_mem,
            zigZagBlockPeakCount_two] at hz; norm_num at hz; linarith
        simpa [u, show (4 : ℝ) * u - m = (4 : ℕ) * u - m by norm_num] using
          (multiTent_on_subinterval hm_lt ⟨(div_le_iff₀' (by norm_num)).mpr
            (Nat.floor_le (by linarith [hu.1])), (le_div_iff₀' (by norm_num)).mpr
            (by push_cast; exact (Nat.lt_floor_add_one (4 * u)).le)⟩).symm.trans hmt
      have hs₀_eq : s₀ = 1 / 2 + (m : ℝ) / 8 := by
        have := Nat.floor_le (by linarith [hu.1] : 0 ≤ 4 * u); have := Nat.lt_floor_add_one (4 * u)
        rcases unitTent_eq_zero_iff.mp hut with h | h <;> { dsimp [u] at *; linarith }
      rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
      · exfalso; rw [hm0] at hs₀_eq; simp at hs₀_eq; linarith
      let x : Fin 9 → Icc (0 : ℝ) 1 := fun i ↦
        ⟨if i.1 ≤ 2 * (4 - m) then (i.1 : ℝ) / 16 else 1 / 2 + (i.1 : ℝ) / 16,
          by split_ifs <;> positivity,
          by have : (i.1 : ℝ) ≤ 8 := by exact_mod_cast Nat.le_of_lt_succ i.2
             split_ifs <;> linarith⟩
      refine step_count_ge_eight_of_alt hcont x (fun a b hab ↦ by
        change (x a).1 < (x b).1; dsimp [x]; have : (a.1 : ℝ) < b.1 := by exact_mod_cast hab
        split_ifs <;> first | omega | linarith) fun j ↦ ?_
      dsimp only [g₀, zigZagCircle]; rw [hshift (x j).1 (x j).2]
      by_cases hj : j.1 ≤ 2 * (4 - m)
      · have hxj : (x j).1 = (j.1 : ℝ) / 16 := by
          dsimp [x]; exact ite_eq_left_iff.mpr fun h ↦ absurd hj h
        have hle1 : (x j).1 ≤ 1 - s₀ := by
          have : (j.1 : ℝ) ≤ 2 * ((4 : ℝ) - m) := by
            rw [show (4 : ℝ) - m = ((4 - m : ℕ) : ℝ) by rw [Nat.cast_sub (by omega)]; norm_num]
            exact_mod_cast hj
          rw [hxj, hs₀_eq]; linarith
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle1 h), hxj, show s₀ + (j.1 : ℝ) / 16 =
            1 / 2 + ((2 * m + j.1 : ℕ) : ℝ) / 16 by rw [hs₀_eq]; push_cast; ring,
          hgrid (2 * m + j.1) (by omega)]; simp [Nat.even_add]
      · have hxj : (x j).1 = 1 / 2 + (j.1 : ℝ) / 16 := by
          dsimp [x]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hj
        have hnot1 : ¬ (x j).1 ≤ 1 - s₀ := by
          have hm0' : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          have hj0' : (0 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_nonneg j.1
          rw [hxj, hs₀_eq]; linarith
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot1), hxj,
          show s₀ + (1 / 2 + (j.1 : ℝ) / 16) - 1 =
              1 / 2 + ((j.1 - 2 * (4 - m) : ℕ) : ℝ) / 16 by
            rw [hs₀_eq, Nat.cast_sub (by omega : 2 * (4 - m) ≤ j.1), Nat.cast_mul,
              Nat.cast_sub (by omega : m ≤ 4)]; push_cast; ring,
          hgrid (j.1 - 2 * (4 - m)) (by omega)]
        have hev : Even (j.1 - 2 * (4 - m)) ↔ Even j.1 := by
          conv_rhs => rw [show j.1 = (j.1 - 2 * (4 - m)) + 2 * (4 - m) by omega]
          simp [Nat.even_add]
        simp [hev]
  rw [discretisedPVariation_def, discretisedPVariationOn_def]
  change (discretisedStepCount (1 / 2) g₀ : ℝ) * (1 / 2 : ℝ) ^ (2 : ℝ) = 2
  rw [le_antisymm hup hlo]; norm_num

/-- Exact finite-scale $(p, 2^{-k})$-variation of `zigZagReal p` for all `p > 1` and `k ≥ 1`,
in terms of the integer block peak counts $K_n = \lfloor 2^{pn} \rfloor$. -/
theorem discretisedPVariationOn_zpow_zigZagReal {p : ℝ} (hp : 1 < p) {k : ℕ} (hk : 1 ≤ k) :
    discretisedPVariationOn p ((2 : ℝ) ^ (-(k : ℤ))) (zigZagReal p) =
      (∑ n ∈ Finset.Icc 1 k, 2 * (zigZagBlockPeakCount p n : ℝ) * (2 : ℝ) ^ (k - n : ℕ)) *
        (2 : ℝ) ^ (-p * (k : ℝ)) := by
  have hp0 : 0 ≤ p := by linarith
  let r : ℝ := (2 : ℝ) ^ (-(k : ℤ))
  have hr : 0 < r := by positivity
  have hup : discretisedStepCount r (zigZagReal p) ≤
      ∑ n ∈ Finset.Icc 1 k, 2 * zigZagBlockPeakCount p n * 2 ^ (k - n) := by
    have hlow : ∀ t ∈ Icc (0 : ℝ) r,
        dyadicZigZag (zigZagBlockPeakCount p) (fun n ↦ (2 : ℝ) ^ (-(n : ℤ))) t < r := by
      intro t ht
      refine (dyadicZigZag_le_of_le_zpow (k := k) (B := (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)))
        (fun _ _ ↦ by positivity) (by positivity) (fun n hn ↦ ?_) ht).trans_lt ?_
      · exact zpow_le_zpow_right₀ (by norm_num) (by omega)
      · exact zpow_lt_zpow_right₀ (by norm_num) (by omega)
    have hle := discretisedStepCount_dyadicZigZag_shift_le (K := zigZagBlockPeakCount p)
      (h := fun n ↦ (2 : ℝ) ^ (-(n : ℤ))) (fun _ _ ↦ by positivity)
      (left_mem_Ico.mpr zero_lt_one) isExcursion_zigZagReal.continuousOn
      (fun t ht ↦ by simp only [zero_add, sub_zero, ht.2, ↓reduceIte]; rfl) hk hr hlow
    have hvar0 := ePVariationOn_one_dyadicZigZag_Icc_le
      (K := zigZagBlockPeakCount p) (h := fun n ↦ (2 : ℝ) ^ (-(n : ℤ)))
      (fun _ _ ↦ by positivity) k
    rw [ePVariationOn_one] at hvar0
    have hvar : (eVariationOn (dyadicZigZag (zigZagBlockPeakCount p)
        (fun n ↦ (2 : ℝ) ^ (-(n : ℤ)))) (Icc r 1)).toReal ≤
        ∑ n ∈ Finset.Icc 1 k, 2 * (zigZagBlockPeakCount p n : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hvar0).trans_eq
        (ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ by positivity))
    have hmul := mul_le_mul_of_nonneg_right (hle.trans hvar)
      (by positivity : 0 ≤ (2 : ℝ) ^ (k : ℤ))
    have hleft : (discretisedStepCount r (zigZagReal p) : ℝ) * r * (2 : ℝ) ^ (k : ℤ) =
        (discretisedStepCount r (zigZagReal p) : ℝ) := by
      dsimp [r]; rw [mul_assoc, ← zpow_add₀ (by norm_num)]; simp
    have hright : (∑ n ∈ Finset.Icc 1 k, 2 * (zigZagBlockPeakCount p n : ℝ) *
          (2 : ℝ) ^ (-(n : ℤ))) * (2 : ℝ) ^ (k : ℤ) =
        ((∑ n ∈ Finset.Icc 1 k, 2 * zigZagBlockPeakCount p n * 2 ^ (k - n) : ℕ) : ℝ) := by
      rw [Finset.sum_mul]
      push_cast
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hnk : n ≤ k := (Finset.mem_Icc.mp hn).2
      rw [mul_assoc, ← zpow_add₀ (by norm_num), show -(n : ℤ) + (k : ℤ) = ((k - n : ℕ) : ℤ) by
        omega, zpow_natCast]
    rw [hleft, hright] at hmul
    exact_mod_cast hmul
  have hlo : ∑ n ∈ Finset.Icc 1 k, 2 * zigZagBlockPeakCount p n * 2 ^ (k - n) ≤
      discretisedStepCount r (zigZagReal p) := by
    obtain ⟨M, u, hM, hu_m, hu_0, hu_l, hu_s⟩ :=
      exists_strictMono_step_chain_dyadicZigZag (K := zigZagBlockPeakCount p)
        (h := fun n ↦ (2 : ℝ) ^ (-(n : ℤ))) (r := r) hr (fun n ↦ 2 ^ (k - n)) le_rfl hk
        (fun n _ ↦ zigZagBlockPeakCount_pos hp0 n) (fun _ _ ↦ Nat.one_le_pow _ _ (by norm_num))
        fun n hn ↦ by
          have hnk := (Finset.mem_Icc.mp hn).2
          rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
          congr 1; omega
    have hu_mem : ∀ i, u i ∈ Icc (0 : ℝ) 1 := fun i ↦
      ⟨le_trans (by positivity) (hu_0 ▸ hu_m.monotone (Fin.zero_le i)),
       le_trans (hu_l ▸ hu_m.monotone (Fin.le_last i)) (by simp)⟩
    rw [← hM]
    exact HasDiscretisedStepPartition.le_discretisedStepCount hr
      isExcursion_zigZagReal.continuousOn (hasDiscretisedStepPartition_iff.mpr
        ⟨fun i ↦ ⟨u i, hu_mem i⟩, fun _ _ hab ↦ Subtype.mk_lt_mk.mpr (hu_m hab), hu_s⟩)
  have hstep_eq : discretisedStepCount r (zigZagReal p) =
      ∑ n ∈ Finset.Icc 1 k, 2 * zigZagBlockPeakCount p n * 2 ^ (k - n) :=
    le_antisymm hup hlo
  have hrp : r ^ p = (2 : ℝ) ^ (-p * (k : ℝ)) := by
    dsimp [r]; rw [← Real.rpow_intCast, ← Real.rpow_mul zero_lt_two.le]; simp [mul_comm]
  rw [discretisedPVariationOn_def, hstep_eq, hrp]
  push_cast
  rfl

/-- When $2^p \in \mathbb{N}$ (so $K_n = 2^{pn}$ exactly without floor rounding), the finite-$k$
formula evaluates cleanly to
$V_{2^{-k}}^p(g_p) = \frac{2^{1+p}}{2^p - 2} (1 - 2^{-(p-1)k})$ for all $k \ge 1$. -/
theorem discretisedPVariationOn_zpow_zigZagReal_of_isNat_rpow {p : ℝ} (hp : 1 < p)
    {m : ℕ} (hm : (2 : ℝ) ^ p = m) {k : ℕ} (hk : 1 ≤ k) :
    discretisedPVariationOn p ((2 : ℝ) ^ (-(k : ℤ))) (zigZagReal p) =
      2 ^ (1 + p) / (2 ^ p - 2) * (1 - (2 : ℝ) ^ (-(p - 1) * (k : ℝ))) := by
  rw [discretisedPVariationOn_zpow_zigZagReal hp hk]
  let q : ℝ := (2 : ℝ) ^ (p - 1)
  have hq1 : 1 < q := (Real.rpow_zero 2).symm.trans_lt
    (Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith))
  have hq_pos : 0 < q := by positivity
  have hq_sub_pos : 0 < q - 1 := by linarith
  have h2q : 2 * q = (2 : ℝ) ^ p := by
    dsimp [q]; nth_rw 1 [← Real.rpow_one 2]; rw [← Real.rpow_add zero_lt_two]; ring_nf
  have hK : ∀ n : ℕ, (zigZagBlockPeakCount p n : ℝ) = (2 : ℝ) ^ (p * (n : ℝ)) := fun n ↦ by
    have hpow : (2 : ℝ) ^ (p * (n : ℝ)) = ((m ^ n : ℕ) : ℝ) := by
      rw [Real.rpow_mul zero_lt_two.le, hm, Real.rpow_natCast, Nat.cast_pow]
    rw [zigZagBlockPeakCount, hpow, Nat.floor_natCast]
  have hterm : ∀ n ∈ Finset.Icc 1 k,
      2 * (zigZagBlockPeakCount p n : ℝ) * (2 : ℝ) ^ (k - n : ℕ) * (2 : ℝ) ^ (-p * (k : ℝ)) =
        2 * q ^ n * (q ^ k)⁻¹ := fun n hn ↦ by
    have hnk : n ≤ k := (Finset.mem_Icc.mp hn).2
    rw [hK n]
    have h1 : (2 : ℝ) ^ (k - n : ℕ) * (2 : ℝ) ^ (-p * (k : ℝ)) =
        (2 : ℝ) ^ (-(n : ℤ)) * (q ^ k)⁻¹ := by
      rw [← Real.rpow_natCast, Nat.cast_sub hnk, ← Real.rpow_add zero_lt_two]
      dsimp [q]; rw [← Real.rpow_intCast, ← Real.rpow_natCast, ← Real.rpow_mul zero_lt_two.le,
        ← Real.rpow_neg zero_lt_two.le, ← Real.rpow_add zero_lt_two]; congr 1; simp; ring
    have h2 : (2 : ℝ) ^ (p * (n : ℝ)) * (2 : ℝ) ^ (-(n : ℤ)) = q ^ n := by
      dsimp [q]; rw [← Real.rpow_intCast, ← Real.rpow_add zero_lt_two, ← Real.rpow_natCast,
        ← Real.rpow_mul zero_lt_two.le]; congr 1; simp; ring
    calc 2 * (2 : ℝ) ^ (p * (n : ℝ)) * (2 : ℝ) ^ (k - n : ℕ) * (2 : ℝ) ^ (-p * (k : ℝ))
        = 2 * (2 : ℝ) ^ (p * (n : ℝ)) * ((2 : ℝ) ^ (k - n : ℕ) * (2 : ℝ) ^ (-p * (k : ℝ))) := by
          ring
      _ = 2 * ((2 : ℝ) ^ (p * (n : ℝ)) * (2 : ℝ) ^ (-(n : ℤ))) * (q ^ k)⁻¹ := by
          rw [h1]; ring
      _ = 2 * q ^ n * (q ^ k)⁻¹ := by rw [h2]
  rw [Finset.sum_mul, Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Finset.mul_sum,
    geom_sum_Icc_one hq1.ne' k]
  have hqk_eq : (q ^ k)⁻¹ = (2 : ℝ) ^ (-(p - 1) * (k : ℝ)) := by
    dsimp [q]; rw [← Real.rpow_natCast, ← Real.rpow_mul zero_lt_two.le,
      ← Real.rpow_neg zero_lt_two.le]; congr 1; ring
  have hpref : 2 ^ (1 + p) / (2 ^ p - 2) = 2 * q / (q - 1) := by
    rw [Real.rpow_add zero_lt_two, Real.rpow_one, ← h2q]; field_simp [hq_sub_pos.ne']
  rw [← hqk_eq, hpref]
  field_simp [(pow_pos hq_pos k).ne', hq_sub_pos.ne']

/-- Specialization of the finite-$k$ Example 6.1 formula at `p = 2`:
$V_{2^{-k}}^2(g_2) = 4 (1 - 2^{-k})$ for all `k ≥ 1`. -/
theorem discretisedPVariationOn_zpow_zigZagReal_two {k : ℕ} (hk : 1 ≤ k) :
    discretisedPVariationOn 2 ((2 : ℝ) ^ (-(k : ℤ))) (zigZagReal 2) =
      4 * (1 - (2 : ℝ) ^ (-(k : ℝ))) := by
  have h := discretisedPVariationOn_zpow_zigZagReal_of_isNat_rpow one_lt_two
    (m := 4) (by norm_num) hk
  norm_num at h ⊢
  exact h

/-- Erratum witness for Example 6.1 intermediate equality (`ContinuumTreeDuals.tex`, line 1570):
at `p = 2, k = 1` ($r = 1/2$), $V_{1/2}^2(f_2) = 2 \ne \frac{2^{1+2}}{2^2 - 1} = \frac{8}{3}$ and
$V_{1/2}^2(f_2) \ne \frac{2^{1+2}}{2^2 - 2} = 4$ (when $K_n = 2^{pn}$ holds without floor
rounding, the finite-$k$ equality is
$V_{2^{-k}}^p(g_p) = \frac{2^{1+p}}{2^p - 2}(1 - 2^{-(p-1)k})$, as proved in
`discretisedPVariationOn_zpow_zigZagReal_of_isNat_rpow`). -/
theorem erratum_example61_fixed_scale_eq_false :
    discretisedPVariation 2 ((2 : ℝ) ^ (-(1 : ℤ))) (zigZagCircle 2) ≠
      (2 : ℝ) ^ (1 + (2 : ℝ)) / ((2 : ℝ) ^ (2 : ℝ) - 1) ∧
    discretisedPVariation 2 ((2 : ℝ) ^ (-(1 : ℤ))) (zigZagCircle 2) ≠
      (2 : ℝ) ^ (1 + (2 : ℝ)) / ((2 : ℝ) ^ (2 : ℝ) - 2) := by
  have h2 : (2 : ℝ) ^ (-(1 : ℤ)) = 1 / 2 := by norm_num
  rw [h2, discretisedPVariation_half_zigZagCircle_two]
  constructor <;> norm_num

/-- Exact variation index of `zigZagCircle p` for `1 < p`: $I(f_p) = p$. -/
theorem variationIndex_zigZagCircle {p : ℝ} (hp : 1 < p) :
    variationIndex (zigZagCircle p) = ENNReal.ofReal p := by
  have hp0 : 0 ≤ p := by linarith
  refine le_antisymm ?_ ?_
  · rw [← upperVariationIndex_eq_variationIndex]; by_contra! hlt
    have htop := upperVariationContent_eq_top_of_lt_index (ENNReal.one_le_ofReal.mpr hp.le) hlt
    rw [ENNReal.toReal_ofReal hp0, upperVariationContent_zigZagCircle hp] at htop
    exact ENNReal.ofReal_ne_top htop
  · rw [variationIndex_def]
    refine le_sSup ⟨ENNReal.one_le_ofReal.mpr hp.le, ENNReal.ofReal_ne_top, ?_⟩
    rw [ENNReal.toReal_ofReal hp0]; exact circlePVariation_zigZagCircle_eq_top hp

/-! ### 2. Joint Non-Vacuity Witness for `zigZagCircle 2` -/

/-- Joint non-vacuity witness `f := zigZagCircle 2` satisfying all standing hypotheses of
Theorems 3.1, 4.4, and 4.5 (`1 < I(f) < ⊤`, `V^1(f) = ⊤`, `overline V^1(f) = ⊤`,
`overline dim_B T(f) = 2`). -/
theorem witness_zigZagTwo_joint :
    ∃ f : C(UnitAddCircle, ℝ),
      (∃ x y : UnitAddCircle, f x ≠ f y) ∧
      circlePVariation 1 f = ⊤ ∧
      upperVariationContent 1 f = ⊤ ∧
      variationIndex f = 2 ∧
      1 < variationIndex f ∧
      variationIndex f < ⊤ ∧
      Metric.upperBoxDim (univ : Set (CircleTree f)) = 2 := by
  refine ⟨zigZagCircle 2, zigZagCircle_nontrivial one_lt_two,
    circlePVariation_one_zigZagCircle_eq_top one_lt_two, ?_⟩
  have hidx : variationIndex (zigZagCircle 2) = 2 := by
    rw [variationIndex_zigZagCircle one_lt_two]; norm_num
  have hV1 : upperVariationContent 1 (zigZagCircle 2) = ⊤ := by
    simpa using upperVariationContent_eq_top_of_lt_index le_rfl
      (by rw [upperVariationIndex_eq_variationIndex, hidx]; norm_num)
  have hdim : Metric.upperBoxDim (univ : Set (CircleTree (zigZagCircle 2))) = 2 := by
    rw [picard_upperBoxDim_eq_variationIndex (zigZagCircle_nontrivial one_lt_two)
      (circlePVariation_one_zigZagCircle_eq_top one_lt_two), hidx]
  exact ⟨hV1, hidx, by rw [hidx]; norm_num, by rw [hidx]; norm_num, hdim⟩

end Papers.arxiv_2401_08479
