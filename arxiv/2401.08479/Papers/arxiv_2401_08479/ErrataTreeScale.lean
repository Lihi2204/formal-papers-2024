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
public import Papers.arxiv_2401_08479.TreeVariationEquiv

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Proposition 4.6(1) Missing-$4^p$ Scale-Erratum Counterexample

Provides an explicit non-constant circle map `scaleErratumCircle : C(UnitAddCircle, ℝ)`
constructed from `dyadicZigZag` with $K_n = 256^n$ and $h_n = \frac{5}{4} 16^{-n}$, witnessing that
the unscaled inequality $N_r(\mathcal{T}(f)) r^p \le V_{r/4}^p(f) + \varepsilon$ stated in
Proposition 4.6(1) (`ContinuumTreeDuals.tex`, line 1031, omitting the factor $4^p$ from
$(r/4)^p$ on line 1119) fails at $p = 2$ for all four equivalent counting functions
$N_r, N_r^{(1)}, N_r^{(2)}, N_r^{(3)}$ simultaneously.

## Main declarations

- `Papers.arxiv_2401_08479.scaleErratumExcursion`,
  `Papers.arxiv_2401_08479.scaleErratumCircle`: excursion and circle map with
  $V_{16^{-n}/4}^2(f) \le 2/3$ and $256^n$ pairwise $((5/2) 16^{-n})$-separated tree points.
- `Papers.arxiv_2401_08479.erratum_comparable_missing_four_rpow_false`: standard-Lean-axioms
  disproof of Proposition 4.6(1) without the $4^p$ factor (`ContinuumTreeDuals.tex`, line 1031)
  for `separatedCardNumber`, `disjointClosedBallNumber`, `openBallCoveringNumber`, and
  `Metric.diamCoveringNumber`.
-/

public section

open Filter Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2401_08479

private lemma tendsto_sixteen_zpow_neg :
    Tendsto (fun n : ℕ ↦ (5 / 4 : ℝ) * (16 : ℝ) ^ (-(n : ℤ))) atTop (𝓝 0) := by
  have h : (fun n : ℕ ↦ (5 / 4 : ℝ) * (16 : ℝ) ^ (-(n : ℤ))) =
      fun n : ℕ ↦ (5 / 4 : ℝ) * (1 / 16 : ℝ) ^ n := by
    ext n; rw [zpow_neg, zpow_natCast, one_div, inv_pow]
  rw [h]
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 16 : ℝ))
    (by norm_num) (by norm_num)).const_mul (5 / 4 : ℝ)

/-- Real-line dyadic zig-zag excursion with $K_n = 256^n$ peaks of height
$h_n = \frac{5}{4} 16^{-n}$ on $[2^{-n}, 2^{-(n-1)}]$. -/
noncomputable def scaleErratumExcursion (t : ℝ) : ℝ :=
  dyadicZigZag (fun n ↦ 256 ^ n) (fun n ↦ (5 / 4 : ℝ) * (16 : ℝ) ^ (-(n : ℤ))) t

/-- `scaleErratumExcursion` is an excursion function on `[0, 1]`. -/
theorem isExcursion_scaleErratumExcursion : IsExcursion scaleErratumExcursion :=
  isExcursion_dyadicZigZag (fun _ _ ↦ by positivity) tendsto_sixteen_zpow_neg

/-- Circle lift of `scaleErratumExcursion` to `C(UnitAddCircle, ℝ)`. -/
noncomputable def scaleErratumCircle : C(UnitAddCircle, ℝ) :=
  liftIccToCircle scaleErratumExcursion isExcursion_scaleErratumExcursion.continuousOn
    (isExcursion_scaleErratumExcursion.zero_eq.trans
      isExcursion_scaleErratumExcursion.one_eq.symm)

/-- `scaleErratumCircle` is non-constant on `UnitAddCircle`. -/
theorem scaleErratumCircle_nontrivial :
    ∃ x y : UnitAddCircle, scaleErratumCircle x ≠ scaleErratumCircle y := by
  let t₁ : ℝ := (2 : ℝ) ^ (-(1 : ℤ)) + (1 / (2 * ((256 ^ 1 : ℕ) : ℝ))) * (2 : ℝ) ^ (-(1 : ℤ))
  have ht₁ : t₁ ∈ Ico (0 : ℝ) 1 := by
    dsimp [t₁]; norm_num
  have hpeak : scaleErratumExcursion t₁ = (5 / 4 : ℝ) * (16 : ℝ) ^ (-(1 : ℤ)) := by
    have h := dyadicZigZag_peak (fun n ↦ 256 ^ n)
      (fun n ↦ (5 / 4 : ℝ) * (16 : ℝ) ^ (-(n : ℤ))) (n := 1) (j := 0) le_rfl (by norm_num)
    simpa [scaleErratumExcursion, t₁] using h
  refine ⟨0, (t₁ : UnitAddCircle), ?_⟩
  dsimp only [scaleErratumCircle]
  rw [← AddCircle.coe_zero (p := (1 : ℝ)), liftIccToCircle_coe_Ico _ _ _
      (left_mem_Ico.mpr zero_lt_one), liftIccToCircle_coe_Ico _ _ _ ht₁,
    isExcursion_scaleErratumExcursion.zero_eq, hpeak]
  norm_num

private lemma geom_sum_Icc_sixteen (n : ℕ) :
    ∑ m ∈ Finset.Icc 1 n, (16 : ℝ) ^ m ≤ (16 / 15 : ℝ) * (16 : ℝ) ^ n := by
  have hind : ∀ k : ℕ, ∑ m ∈ Finset.Icc 1 k, (16 : ℝ) ^ m =
      16 * ((16 : ℝ) ^ k - 1) / 15 := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [finset_Icc_insert_succ (by omega), Finset.sum_insert (by simp), ih]
      ring
  rw [hind n]
  have hpow : 1 ≤ (16 : ℝ) ^ n := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 16)
  linarith

private lemma discretisedPVariation_scaleErratumCircle_le {n : ℕ} (hn : 1 ≤ n) :
    discretisedPVariation 2 ((16 : ℝ) ^ (-(n : ℤ)) / 4) scaleErratumCircle ≤ 2 / 3 := by
  let g₀ := circleExcursion scaleErratumCircle
  have hcont := (isExcursion_circleExcursion scaleErratumCircle).continuousOn
  obtain ⟨s₀, hs₀, _, hshift⟩ :=
    circleExcursion_liftIccToCircle_eq isExcursion_scaleErratumExcursion
  let r : ℝ := (16 : ℝ) ^ (-(n : ℤ))
  have hr_pos : 0 < r := zpow_pos (by norm_num) _
  have hlow : ∀ t ∈ Icc (0 : ℝ) ((2 : ℝ) ^ (-(n : ℤ))),
      dyadicZigZag (fun m ↦ 256 ^ m) (fun m ↦ (5 / 4 : ℝ) * (16 : ℝ) ^ (-(m : ℤ))) t <
        r / 4 := by
    intro t ht
    have hbd := dyadicZigZag_le_of_le_zpow
      (K := fun m ↦ 256 ^ m) (h := fun m ↦ (5 / 4 : ℝ) * (16 : ℝ) ^ (-(m : ℤ)))
      (k := n) (B := (5 / 4 : ℝ) * (16 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)))
      (fun _ _ ↦ by positivity) (by positivity) (fun m hm ↦ by
        refine mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 16) ?_)
          (by norm_num)
        omega) ht
    have hstep : (5 / 4 : ℝ) * (16 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) = (5 / 64 : ℝ) * r := by
      have hexp : -((n + 1 : ℕ) : ℤ) = -(n : ℤ) + (-1 : ℤ) := by omega
      rw [hexp, zpow_add₀ (by norm_num : (16 : ℝ) ≠ 0)]
      dsimp [r]; norm_num; ring
    linarith
  have hstep_le := discretisedStepCount_dyadicZigZag_shift_le
    (K := fun m ↦ 256 ^ m) (h := fun m ↦ (5 / 4 : ℝ) * (16 : ℝ) ^ (-(m : ℤ)))
    (fun _ _ ↦ by positivity) hs₀ (g₀ := g₀) hcont
    (fun t ht ↦ by
      dsimp only [g₀, scaleErratumCircle]; simpa [scaleErratumExcursion] using hshift t ht)
    (k := n) hn (r := r / 4) (by positivity) hlow
  have hvar_0 := ePVariationOn_one_dyadicZigZag_Icc_le
    (K := fun m ↦ 256 ^ m) (h := fun m ↦ (5 / 4 : ℝ) * (16 : ℝ) ^ (-(m : ℤ)))
    (fun _ _ ↦ by positivity) n
  rw [ePVariationOn_one] at hvar_0
  have hvar_le :
      (eVariationOn (dyadicZigZag (fun m ↦ 256 ^ m)
        (fun m ↦ (5 / 4 : ℝ) * (16 : ℝ) ^ (-(m : ℤ)))) (Icc ((2 : ℝ) ^ (-(n : ℤ))) 1)).toReal ≤
      ∑ m ∈ Finset.Icc 1 n, (5 / 2 : ℝ) * (16 : ℝ) ^ m := by
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hvar_0).trans ?_
    rw [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ by positivity)]
    refine Finset.sum_le_sum fun m _ ↦ le_of_eq ?_
    have h256 : ((256 ^ m : ℕ) : ℝ) * (16 : ℝ) ^ (-(m : ℤ)) = (16 : ℝ) ^ m := by
      have h1 : ((256 ^ m : ℕ) : ℝ) = (16 : ℝ) ^ (2 * (m : ℤ)) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast,
          show (256 : ℝ) = (16 : ℝ) ^ (2 : ℤ) by norm_num, ← zpow_mul]
      rw [h1, ← zpow_add₀ (by norm_num : (16 : ℝ) ≠ 0),
        show 2 * (m : ℤ) + -(m : ℤ) = (m : ℤ) by ring, zpow_natCast]
    calc 2 * ((256 ^ m : ℕ) : ℝ) * ((5 / 4 : ℝ) * (16 : ℝ) ^ (-(m : ℤ)))
        = (5 / 2 : ℝ) * (((256 ^ m : ℕ) : ℝ) * (16 : ℝ) ^ (-(m : ℤ))) := by ring
      _ = (5 / 2 : ℝ) * (16 : ℝ) ^ m := by rw [h256]
  have hsum_le : ∑ m ∈ Finset.Icc 1 n, (5 / 2 : ℝ) * (16 : ℝ) ^ m ≤ (8 / 3 : ℝ) * (16 : ℝ) ^ n := by
    rw [← Finset.mul_sum]
    calc (5 / 2 : ℝ) * ∑ m ∈ Finset.Icc 1 n, (16 : ℝ) ^ m
        ≤ (5 / 2 : ℝ) * ((16 / 15 : ℝ) * (16 : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_left (geom_sum_Icc_sixteen n) (by norm_num)
      _ = (8 / 3 : ℝ) * (16 : ℝ) ^ n := by ring
  have hprod_le : (discretisedStepCount (r / 4) g₀ : ℝ) * (r / 4) ≤ (8 / 3 : ℝ) * (16 : ℝ) ^ n :=
    hstep_le.trans (hvar_le.trans hsum_le)
  have hcancel : (16 : ℝ) ^ n * (16 : ℝ) ^ (-(n : ℤ)) = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (16 : ℝ) ≠ 0), add_neg_cancel, zpow_zero]
  rw [discretisedPVariation_def, discretisedPVariationOn_def, Real.rpow_two]
  calc (discretisedStepCount (r / 4) g₀ : ℝ) * (r / 4) ^ 2
      = ((discretisedStepCount (r / 4) g₀ : ℝ) * (r / 4)) * (r / 4) := by ring
    _ ≤ ((8 / 3 : ℝ) * (16 : ℝ) ^ n) * (r / 4) :=
        mul_le_mul_of_nonneg_right hprod_le (by positivity)
    _ = (2 / 3 : ℝ) * ((16 : ℝ) ^ n * (16 : ℝ) ^ (-(n : ℤ))) := by dsimp [r]; ring
    _ = 2 / 3 := by rw [hcancel, mul_one]

private lemma exists_separated_peaks_scaleErratum {n : ℕ} (hn : 1 ≤ n) :
    ∃ pt : Fin (256 ^ n) → CircleTree scaleErratumCircle,
      ∀ i j : Fin (256 ^ n), i ≠ j →
        dist (pt i) (pt j) = (5 / 2 : ℝ) * (16 : ℝ) ^ (-(n : ℤ)) := by
  let K : ℕ := 256 ^ n
  let r : ℝ := (16 : ℝ) ^ (-(n : ℤ))
  have hK_pos : 0 < K := pow_pos (by norm_num) n
  have hr_pos : 0 < r := zpow_pos (by norm_num) _
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℤ)) := by positivity
  have h2n_half : 2 * (2 : ℝ) ^ (-(n : ℤ)) ≤ 1 := by
    have h := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : -((n - 1 : ℕ) : ℤ) ≤ 0)
    have hsplit : -((n - 1 : ℕ) : ℤ) = (1 : ℤ) + -(n : ℤ) := by omega
    rw [hsplit, zpow_add₀ (by norm_num), zpow_one, zpow_zero] at h
    exact h
  let pVal (j : Fin K) : ℝ :=
    (2 : ℝ) ^ (-(n : ℤ)) + ((2 * (j.1 : ℝ) + 1) / (2 * (K : ℝ))) * (2 : ℝ) ^ (-(n : ℤ))
  have hpVal_mem : ∀ j : Fin K, pVal j ∈ Icc (0 : ℝ) 1 := fun j ↦ by
    have hj_lt : (2 * (j.1 : ℝ) + 1) / (2 * (K : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (j.1 : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast j.2
      linarith
    refine ⟨by dsimp [pVal]; positivity, ?_⟩
    dsimp [pVal]
    nlinarith
  let peakPt (j : Fin K) : Icc (0 : ℝ) 1 := ⟨pVal j, hpVal_mem j⟩
  let e := circleTree_liftIccToCircle_isometry isExcursion_scaleErratumExcursion
  let hcont := isExcursion_scaleErratumExcursion.continuousOn
  let pt : Fin K → CircleTree scaleErratumCircle :=
    fun j ↦ e.symm (Metric.contourTreeMk hcont (peakPt j))
  refine ⟨pt, fun i j hij ↦ ?_⟩
  wlog hlt : i < j generalizing i j
  · rw [dist_comm]
    exact this j i hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
  have hpeak_val : ∀ k : Fin K, scaleErratumExcursion (peakPt k).1 = (5 / 4 : ℝ) * r := fun k ↦ by
    exact dyadicZigZag_peak (fun m ↦ 256 ^ m)
      (fun m ↦ (5 / 4 : ℝ) * (16 : ℝ) ^ (-(m : ℤ))) hn k.2
  let v : ℝ := (2 : ℝ) ^ (-(n : ℤ)) + (((i.1 + 1 : ℕ) : ℝ) / (K : ℝ)) * (2 : ℝ) ^ (-(n : ℤ))
  have hiv : (peakPt i).1 ≤ v := by
    dsimp [peakPt, pVal, v]
    have hfrac : (2 * (i.1 : ℝ) + 1) / (2 * (K : ℝ)) ≤ ((i.1 + 1 : ℕ) : ℝ) / (K : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast; nlinarith
    nlinarith
  have hvj : v ≤ (peakPt j).1 := by
    dsimp [peakPt, pVal, v]
    have hij_le : i.1 + 1 ≤ j.1 := hlt
    have hfrac : ((i.1 + 1 : ℕ) : ℝ) / (K : ℝ) ≤ (2 * (j.1 : ℝ) + 1) / (2 * (K : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast hij_le
      push_cast; nlinarith
    nlinarith
  have hv_eq0 : scaleErratumExcursion v = 0 :=
    dyadicZigZag_valley (fun m ↦ 256 ^ m) (fun m ↦ (5 / 4 : ℝ) * (16 : ℝ) ^ (-(m : ℤ)))
      hn (Nat.succ_le_of_lt i.isLt)
  have hinf0 : Metric.contourInf scaleErratumExcursion (peakPt i).1 (peakPt j).1 = 0 := by
    refine le_antisymm ?_ ?_
    · have hv_mem : v ∈ Icc (min (peakPt i).1 (peakPt j).1) (max (peakPt i).1 (peakPt j).1) := by
        rw [min_eq_left (hiv.trans hvj), max_eq_right (hiv.trans hvj)]
        exact ⟨hiv, hvj⟩
      simpa [hv_eq0] using Metric.contourInf_le_of_mem_Icc hcont (peakPt i).2 (peakPt j).2 hv_mem
    · refine Metric.le_contourInf fun z _ ↦ ?_
      exact dyadicZigZag_nonneg (fun _ _ ↦ by positivity) z
  have hdist_tree : dist (Metric.contourTreeMk hcont (peakPt i))
      (Metric.contourTreeMk hcont (peakPt j)) = (5 / 2 : ℝ) * r := by
    rw [Metric.dist_contourTreeMk, Metric.contourDist_def, hpeak_val i, hpeak_val j, hinf0]
    ring
  change dist (e.symm (Metric.contourTreeMk hcont (peakPt i)))
      (e.symm (Metric.contourTreeMk hcont (peakPt j))) = (5 / 2 : ℝ) * r
  rw [e.symm.dist_eq, hdist_tree]

private lemma bddAbove_separatedCard {X : Type*} [MetricSpace X]
    {S : Set X} (hS : TotallyBounded S) {r : ℝ} (hr : 0 < r) :
    BddAbove {n : ℕ | ∃ A : Finset X, (A : Set X) ⊆ S ∧
      IsStrictSeparated r (A : Set X) ∧ A.card = n} := by
  obtain ⟨U, hU_cov, hU_diam⟩ :=
    Metric.hasDiamCover_diamCoveringNumber_of_totallyBounded hS (half_pos hr)
  refine ⟨Metric.diamCoveringNumber (r / 2) S, ?_⟩
  rintro _ ⟨A, hAS, hAsep, rfl⟩
  choose φ hφ using fun a : A ↦ mem_iUnion.mp (hU_cov (hAS a.2))
  have hinj : Function.Injective φ := fun a b hab ↦ by
    by_contra hne
    have hlt := hAsep a.1 a.2 b.1 b.2 (Subtype.coe_ne_coe.mpr hne)
    have hle :=
      (Metric.dist_le_diam_of_mem (hU_diam (φ a)).1 (hφ a) (hab ▸ hφ b)).trans (hU_diam (φ a)).2
    linarith
  simpa using Fintype.card_le_of_injective φ hinj

private lemma card_counting_ge_of_separated_peaks {n : ℕ} (hn : 1 ≤ n) :
    256 ^ n ≤
      separatedCardNumber ((16 : ℝ) ^ (-(n : ℤ))) (univ : Set (CircleTree scaleErratumCircle)) ∧
    256 ^ n ≤
      disjointClosedBallNumber ((16 : ℝ) ^ (-(n : ℤ)))
        (univ : Set (CircleTree scaleErratumCircle)) ∧
    256 ^ n ≤
      openBallCoveringNumber ((16 : ℝ) ^ (-(n : ℤ)))
        (univ : Set (CircleTree scaleErratumCircle)) ∧
    256 ^ n ≤
      Metric.diamCoveringNumber ((16 : ℝ) ^ (-(n : ℤ)))
        (univ : Set (CircleTree scaleErratumCircle)) := by
  classical
  let K : ℕ := 256 ^ n
  let r : ℝ := (16 : ℝ) ^ (-(n : ℤ))
  have hr_pos : 0 < r := zpow_pos (by norm_num) _
  obtain ⟨pt, hpt⟩ := exists_separated_peaks_scaleErratum hn
  have hpt_inj : Function.Injective pt := fun i j heq ↦ by
    by_contra hne
    have h1 := hpt i j hne
    rw [heq, dist_self] at h1
    linarith
  let A : Finset (CircleTree scaleErratumCircle) := Finset.univ.image pt
  have hA_card : A.card = K := by
    rw [Finset.card_image_of_injOn (fun i _ j _ h ↦ hpt_inj h), Finset.card_univ, Fintype.card_fin]
  have htb : TotallyBounded (univ : Set (CircleTree scaleErratumCircle)) :=
    (Metric.compactSpace_contourTree
      (hf := (isExcursion_circleExcursion
        scaleErratumCircle).continuousOn)).isCompact_univ.totallyBounded
  have hA_dist : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → dist x y = (5 / 2 : ℝ) * r := by
    rintro _ hx _ hy hxy
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
    exact hpt i j fun h ↦ hxy (h ▸ rfl)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show (256 ^ n : ℕ) = A.card from hA_card.symm, separatedCardNumber_def]
    refine le_csSup (bddAbove_separatedCard htb hr_pos)
      ⟨A, subset_univ _, fun x hx y hy hxy ↦ ?_, rfl⟩
    rw [hA_dist x hx y hy hxy]; linarith
  · have hbdd : BddAbove {m : ℕ | ∃ C : Finset (CircleTree scaleErratumCircle),
        (C : Set (CircleTree scaleErratumCircle)) ⊆ univ ∧
        IsDisjointClosedBallFamily r (C : Set (CircleTree scaleErratumCircle)) ∧ C.card = m} := by
      refine ⟨separatedCardNumber r (univ : Set (CircleTree scaleErratumCircle)), ?_⟩
      rintro _ ⟨C, hCS, hCdisj, rfl⟩
      rw [separatedCardNumber_def]
      refine le_csSup (bddAbove_separatedCard htb hr_pos) ⟨C, hCS, fun x hx y hy hxy ↦ ?_, rfl⟩
      by_contra! hle
      exact Set.disjoint_left.mp (hCdisj x hx y hy hxy)
        (Metric.mem_closedBall.mpr (by rwa [dist_comm]))
        (Metric.mem_closedBall_self hr_pos.le)
    rw [show (256 ^ n : ℕ) = A.card from hA_card.symm, disjointClosedBallNumber_def]
    refine le_csSup hbdd ⟨A, subset_univ _, fun x hx y hy hxy ↦ ?_, rfl⟩
    rw [Set.disjoint_left]
    intro z hzx hzy
    rw [Metric.mem_closedBall] at hzx hzy
    have htri : dist x y ≤ 2 * r := by
      calc dist x y ≤ dist x z + dist z y := dist_triangle x z y
        _ = dist z x + dist z y := by rw [dist_comm x z]
        _ ≤ r + r := add_le_add hzx hzy
        _ = 2 * r := by ring
    rw [hA_dist x hx y hy hxy] at htri
    linarith
  · have hex :
        {m : ℕ | HasOpenBallCover r (univ : Set (CircleTree scaleErratumCircle)) m}.Nonempty := by
      obtain ⟨t, ht_fin, ht_cov⟩ := Metric.totallyBounded_iff.mp htb r hr_pos
      let m := ht_fin.toFinset
      let e := m.equivFin
      refine ⟨m.card, fun k ↦ (e.symm k).1, fun _ ↦ mem_univ _, fun x hx ↦ ?_⟩
      rcases mem_iUnion₂.mp (ht_cov hx) with ⟨c, hcm, hxc⟩
      exact mem_iUnion.mpr ⟨e ⟨c, ht_fin.mem_toFinset.mpr hcm⟩, by simpa using hxc⟩
    rw [openBallCoveringNumber_def]
    refine le_csInf hex ?_
    rintro m ⟨c, _, hcov⟩
    have hex_i : ∀ i : Fin K, ∃ k : Fin m, pt i ∈ Metric.ball (c k) r := fun i ↦
      mem_iUnion.mp (hcov (mem_univ (pt i)))
    choose φ hφ using hex_i
    have hφ_inj : Function.Injective φ := fun i j heq ↦ by
      by_contra hne
      have h1 : dist (pt i) (c (φ i)) < r := Metric.mem_ball.mp (hφ i)
      have h2 : dist (c (φ i)) (pt j) < r := by
        rw [dist_comm, heq]; exact Metric.mem_ball.mp (hφ j)
      have htri : dist (pt i) (pt j) < 2 * r := (dist_triangle (pt i) (c (φ i)) (pt j)).trans_lt
        (by linarith)
      rw [hpt i j hne] at htri
      linarith
    exact (by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective φ hφ_inj : K ≤ m)
  · obtain ⟨U, hU_cov, hU_diam⟩ :=
      Metric.hasDiamCover_diamCoveringNumber_of_totallyBounded htb hr_pos
    let m := Metric.diamCoveringNumber r (univ : Set (CircleTree scaleErratumCircle))
    have hex_i : ∀ i : Fin K, ∃ k : Fin m, pt i ∈ U k := fun i ↦
      mem_iUnion.mp (hU_cov (mem_univ (pt i)))
    choose φ hφ using hex_i
    have hφ_inj : Function.Injective φ := fun i j heq ↦ by
      by_contra hne
      have hle : dist (pt i) (pt j) ≤ r :=
        (Metric.dist_le_diam_of_mem (hU_diam (φ i)).1 (hφ i) (heq ▸ hφ j)).trans (hU_diam (φ i)).2
      rw [hpt i j hne] at hle
      linarith
    exact (by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective φ hφ_inj : K ≤ m)

private lemma exists_erratum_scale_gap {N : ℝ → ℕ}
    (hN : ∀ n : ℕ, 1 ≤ n → 256 ^ n ≤ N ((16 : ℝ) ^ (-(n : ℤ)))) :
    ¬ (∀ ε > 0, ∃ r₀ > 0, ∀ r ∈ Ioo (0 : ℝ) r₀,
      (N r : ℝ) * r ^ (2 : ℝ) ≤ discretisedPVariation 2 (r / 4) scaleErratumCircle + ε) := by
  intro hclaim
  obtain ⟨r₀, hr₀_pos, hbound⟩ := hclaim (1 / 6) (by norm_num)
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt r₀⁻¹ (by norm_num : (1 : ℝ) < 16)
  let n : ℕ := m + 1
  have hn1 : 1 ≤ n := Nat.succ_le_succ (Nat.zero_le m)
  let r : ℝ := (16 : ℝ) ^ (-(n : ℤ))
  have hr_pos : 0 < r := zpow_pos (by norm_num) _
  have hr_lt : r < r₀ := by
    have hm' : r₀⁻¹ < (16 : ℝ) ^ n := hm.trans_le (pow_le_pow_right₀ (by norm_num) (Nat.le_succ m))
    rw [show r = ((16 : ℝ) ^ n)⁻¹ by dsimp [r]; rw [zpow_neg, zpow_natCast]]
    exact (inv_lt_comm₀ hr₀_pos (pow_pos (by norm_num) n)).mp hm'
  have h1 := hbound r ⟨hr_pos, hr_lt⟩
  have h2 := discretisedPVariation_scaleErratumCircle_le hn1
  have hN_ge : (256 ^ n : ℝ) ≤ (N r : ℝ) := by exact_mod_cast hN n hn1
  have hprod : (256 ^ n : ℝ) * r ^ (2 : ℝ) = 1 := by
    rw [Real.rpow_two]
    have h256 : (256 : ℝ) ^ n = (16 : ℝ) ^ (2 * (n : ℤ)) := by
      rw [← zpow_natCast, show (256 : ℝ) = (16 : ℝ) ^ (2 : ℤ) by norm_num, ← zpow_mul]
    have hr2 : r ^ (2 : ℕ) = (16 : ℝ) ^ (-2 * (n : ℤ)) := by
      dsimp [r]; rw [← zpow_natCast, ← zpow_mul]; congr 1; push_cast; ring
    rw [h256, hr2, ← zpow_add₀ (by norm_num : (16 : ℝ) ≠ 0), show 2 * (n : ℤ) + -2 * (n : ℤ) = 0
      by ring, zpow_zero]
  have hN_mul : 1 ≤ (N r : ℝ) * r ^ (2 : ℝ) := by
    calc (1 : ℝ) = (256 ^ n : ℝ) * r ^ (2 : ℝ) := hprod.symm
      _ ≤ (N r : ℝ) * r ^ (2 : ℝ) := mul_le_mul_of_nonneg_right hN_ge (by positivity)
  dsimp [r] at h1 h2 hN_mul
  linarith

/-- Erratum witness for Proposition 4.6(1) (`ContinuumTreeDuals.tex`, line 1031): omitting the
factor $4^p$ from $N_r(\mathcal{T}(f)) r^p \le 4^p V_{r/4}^p(f) + \varepsilon$ yields a false
inequality at $p = 2$ for the non-constant circle map `scaleErratumCircle`, simultaneously for
all four equivalent counting numbers `separatedCardNumber`, `disjointClosedBallNumber`,
`openBallCoveringNumber`, and `Metric.diamCoveringNumber`. -/
theorem erratum_comparable_missing_four_rpow_false :
    (∃ x y : UnitAddCircle, scaleErratumCircle x ≠ scaleErratumCircle y) ∧
    ¬ (∀ ε > 0, ∃ r₀ > 0, ∀ r ∈ Ioo (0 : ℝ) r₀,
      (separatedCardNumber r (univ : Set (CircleTree scaleErratumCircle)) : ℝ) * r ^ (2 : ℝ) ≤
        discretisedPVariation 2 (r / 4) scaleErratumCircle + ε) ∧
    ¬ (∀ ε > 0, ∃ r₀ > 0, ∀ r ∈ Ioo (0 : ℝ) r₀,
      (disjointClosedBallNumber r (univ : Set (CircleTree scaleErratumCircle)) : ℝ) *
        r ^ (2 : ℝ) ≤ discretisedPVariation 2 (r / 4) scaleErratumCircle + ε) ∧
    ¬ (∀ ε > 0, ∃ r₀ > 0, ∀ r ∈ Ioo (0 : ℝ) r₀,
      (openBallCoveringNumber r (univ : Set (CircleTree scaleErratumCircle)) : ℝ) *
        r ^ (2 : ℝ) ≤ discretisedPVariation 2 (r / 4) scaleErratumCircle + ε) ∧
    ¬ (∀ ε > 0, ∃ r₀ > 0, ∀ r ∈ Ioo (0 : ℝ) r₀,
      (Metric.diamCoveringNumber r (univ : Set (CircleTree scaleErratumCircle)) : ℝ) *
        r ^ (2 : ℝ) ≤ discretisedPVariation 2 (r / 4) scaleErratumCircle + ε) :=
  ⟨scaleErratumCircle_nontrivial,
    exists_erratum_scale_gap fun _ hn ↦ (card_counting_ge_of_separated_peaks hn).1,
    exists_erratum_scale_gap fun _ hn ↦ (card_counting_ge_of_separated_peaks hn).2.1,
    exists_erratum_scale_gap fun _ hn ↦ (card_counting_ge_of_separated_peaks hn).2.2.1,
    exists_erratum_scale_gap fun _ hn ↦ (card_counting_ge_of_separated_peaks hn).2.2.2⟩

end Papers.arxiv_2401_08479
