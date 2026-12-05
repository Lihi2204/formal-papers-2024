module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Junyoung Kim and Kyungsik Lee, "Non-convex relaxation and 1/2-approximation algorithm for the
chance-constrained binary knapsack problem", arXiv:2403.06686, https://arxiv.org/abs/2403.06686.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2403_06686.Defs

import Mathlib.Analysis.MeanInequalities
import TauCeti.Probability.Distributions.Gaussian.Quantile

/-!
# Comparison of Continuous Relaxations for the Chance-Constrained Binary Knapsack Problem

This module compares the non-convex, polyhedral, and convex continuous relaxations of the
chance-constrained binary knapsack problem (CKP) and analyzes their integrality gaps. We prove
that every optimal solution of the non-convex relaxation binds the capacity constraint, that there
always exists an optimal solution with at most one fractional coordinate, that this implies the
chain of optimal-value inequalities `z_NC ≤ z_P ≤ z_C`, that the polyhedral and convex relaxations
have `Ω(√n)` integrality gap on the Goyal–Ravi family of instances, and that the non-convex
relaxation satisfies `z_NC < 2 * z_OPT` (and hence has integrality gap strictly less than `1`).

## Main declarations

* `Papers.«arxiv-2403.06686».CKPInstance.g_eq_b_of_isMaxOn_feasibleNC`: every optimal solution
  of the non-convex relaxation binds `P.g x = P.b`.
* `Papers.«arxiv-2403.06686».HasAtMostOneFractional`,
  `Papers.«arxiv-2403.06686».CKPInstance.exists_single_coord_of_hasAtMostOneFractional`,
  `Papers.«arxiv-2403.06686».CKPInstance.exists_isMaxOn_feasibleNC_hasAtMostOneFractional`:
  existence of an optimal non-convex relaxation solution with at most one fractional coordinate.
* `Papers.«arxiv-2403.06686».CKPInstance.mem_feasibleP_of_mem_feasibleNC_hasAtMostOneFractional`,
  `Papers.«arxiv-2403.06686».CKPInstance.zNC_le_zP`: every non-convex feasible point with at most
  one fractional coordinate lies in the polyhedral relaxation, giving `z_NC ≤ z_P`.
* `Papers.«arxiv-2403.06686».CKPInstance.ellipsoidalSet`,
  `Papers.«arxiv-2403.06686».CKPInstance.ellipsoidalSet_subset_polymatroidPi`,
  `Papers.«arxiv-2403.06686».CKPInstance.feasibleP_subset_feasibleC`,
  `Papers.«arxiv-2403.06686».CKPInstance.zP_le_zC`,
  `Papers.«arxiv-2403.06686».CKPInstance.zNC_le_zP_and_zP_le_zC`: ellipsoidal uncertainty set
  inclusion in the extended polymatroid, unconditional inclusion `P.feasibleP ⊆ P.feasibleC`, and
  the relaxation ordering `z_NC ≤ z_P ≤ z_C`.
* `Papers.«arxiv-2403.06686».exam1Instance`, `Papers.«arxiv-2403.06686».exam1Instance_phi`,
  `Papers.«arxiv-2403.06686».exam1Instance_zOPT`,
  `Papers.«arxiv-2403.06686».invSqrtVec_mem_exam1Instance_feasibleP`,
  `Papers.«arxiv-2403.06686».sqrt_le_exam1Instance_zP`,
  `Papers.«arxiv-2403.06686».sqrt_le_exam1Instance_zC`,
  `Papers.«arxiv-2403.06686».exam1Instance_polyhedral_integralityGap_ge`,
  `Papers.«arxiv-2403.06686».exists_polyhedral_integralityGap_omega_sqrt`: Goyal–Ravi family of
  instances (`n ≥ 56`) showing `z_OPT = 3` and `Ω(√n)` integrality gap for the polyhedral and
  convex relaxations.
* `Papers.«arxiv-2403.06686».floorVec`,
  `Papers.«arxiv-2403.06686».CKPInstance.floorVec_mem_feasibleISP_of_mem_feasibleNC`,
  `Papers.«arxiv-2403.06686».CKPInstance.zNC_lt_two_mul_zOPT`,
  `Papers.«arxiv-2403.06686».CKPInstance.zNC_le_two_mul_zOPT`,
  `Papers.«arxiv-2403.06686».CKPInstance.integralityGap_zNC_lt_one`,
  `Papers.«arxiv-2403.06686».CKPInstance.integralityGap_zNC_le_one`,
  `Papers.«arxiv-2403.06686».exam1Instance_zNC_le_six`: rounding bound `z_NC < 2 * z_OPT`,
  constant integrality gap `< 1` for the non-convex relaxation, and `z_NC ≤ 6` on `exam1Instance`.

## Source correspondence

Formalizes Section 2 (`\label{chap4:sec:compare}`) of Junyoung Kim and Kyungsik Lee,
arXiv:2403.06686:

* `\label{chap4:prop:pack}`: `CKPInstance.g_eq_b_of_isMaxOn_feasibleNC`.
* `\label{chap4:prop:extreme}`: `HasAtMostOneFractional`,
  `CKPInstance.exists_single_coord_of_hasAtMostOneFractional`,
  `CKPInstance.exists_isMaxOn_feasibleNC_hasAtMostOneFractional`.
* `\label{chap4:prop:NCvsP}`: `CKPInstance.mem_feasibleP_of_mem_feasibleNC_hasAtMostOneFractional`,
  `CKPInstance.zNC_le_zP`.
* `\label{chap4:prop:PvsC}` and the ensuing relaxation-ordering theorem:
  `CKPInstance.ellipsoidalSet`, `CKPInstance.ellipsoidalSet_subset_polymatroidPi`,
  `CKPInstance.feasibleP_subset_feasibleC`, `CKPInstance.zP_le_zC`,
  `CKPInstance.zNC_le_zP_and_zP_le_zC`.
* `\label{exam1}` and `\label{chap4:prop:polygap}`: `exam1Instance`, `exam1Instance_phi`,
  `exam1Instance_zOPT`, `invSqrtVec_mem_exam1Instance_feasibleP`, `sqrt_le_exam1Instance_zP`,
  `sqrt_le_exam1Instance_zC`, `exam1Instance_polyhedral_integralityGap_ge`,
  `exists_polyhedral_integralityGap_omega_sqrt`.
* `\label{chap4:prop:intgap}` and its corollary on `exam1`: `floorVec`,
  `CKPInstance.floorVec_mem_feasibleISP_of_mem_feasibleNC`, `CKPInstance.zNC_lt_two_mul_zOPT`,
  `CKPInstance.zNC_le_two_mul_zOPT`, `CKPInstance.integralityGap_zNC_lt_one`,
  `CKPInstance.integralityGap_zNC_le_one`, `exam1Instance_zNC_le_six`.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2403_06686

/-! ### Optimality properties of the non-convex relaxation -/

namespace CKPInstance

/-- Every optimal solution `x` of the non-convex relaxation binds the capacity constraint:
`P.g x = P.b`. -/
theorem g_eq_b_of_isMaxOn_feasibleNC {n : ℕ} (P : CKPInstance n) {x : Fin n → ℝ}
    (hx : x ∈ P.feasibleNC) (hopt : IsMaxOn P.obj P.feasibleNC x) : P.g x = P.b := by
  by_contra hne
  have hlt : P.g x < P.b := lt_of_le_of_ne hx.2 hne
  have hex_lt : ∃ k : Fin n, x k < 1 := by
    by_contra hall
    push Not at hall
    have hx1 : x = 1 := funext fun j ↦ le_antisymm (mem_unitBox_iff.mp hx.1 j).2 (hall j)
    linarith [hx1 ▸ P.g_one_gt_b]
  obtain ⟨k, hxk⟩ := hex_lt
  let f : ℝ → Fin n → ℝ := fun δ ↦ Function.update x k (x k + δ)
  have hf0 : f 0 = x := by
    ext j
    by_cases hjk : j = k
    · subst hjk; simp [f]
    · simp [f, hjk]
  have hcont_f : Continuous f := by
    refine continuous_pi fun j ↦ ?_
    by_cases hjk : j = k
    · subst hjk
      simp only [f, Function.update_self]
      fun_prop
    · simp only [f, Function.update_of_ne hjk]
      fun_prop
  have hcont_gf : Continuous (P.g ∘ f) := P.continuous_g.comp hcont_f
  have hmem : (P.g ∘ f) ⁻¹' Set.Iio P.b ∈ nhds (0 : ℝ) :=
    hcont_gf.continuousAt.preimage_mem_nhds (isOpen_Iio.mem_nhds (by simpa [hf0] using hlt))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hmem
  let δ : ℝ := min (ε / 2) (1 - x k)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (sub_pos.mpr hxk)
  have hδ_ball : δ ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have hgf_lt : P.g (f δ) < P.b := hball hδ_ball
  have hf_box : f δ ∈ unitBox n := by
    rw [mem_unitBox_iff]
    intro j
    by_cases hjk : j = k
    · subst hjk
      have hx0 : 0 ≤ x j := (mem_unitBox_iff.mp hx.1 j).1
      have hle1 : x j + δ ≤ 1 := by linarith [min_le_right (ε / 2) (1 - x j)]
      simpa [f] using ⟨by linarith, hle1⟩
    · simpa [f, hjk] using mem_unitBox_iff.mp hx.1 j
  have hf_feas : f δ ∈ P.feasibleNC := ⟨hf_box, hgf_lt.le⟩
  have hobj_diff : P.obj (f δ) - P.obj x = P.c k * δ := by
    rw [P.obj_def, P.obj_def, ← Finset.sum_sub_distrib]
    have hterm : ∀ j : Fin n, P.c j * f δ j - P.c j * x j = if j = k then P.c k * δ else 0 := by
      intro j
      by_cases hjk : j = k
      · subst hjk; simp [f]; ring
      · simp [f, hjk]
    simp_rw [hterm]
    simp
  have hobj_lt : P.obj x < P.obj (f δ) := by
    linarith [mul_pos (P.c_pos k) hδ_pos]
  exact not_lt_of_ge (hopt hf_feas) hobj_lt

end CKPInstance

/-! ### Fractionality predicate and near-integral non-convex optima -/

/-- Predicate asserting that a vector `x : Fin n → ℝ` has at most one strictly fractional
coordinate in `(0, 1)`. -/
def HasAtMostOneFractional {n : ℕ} (x : Fin n → ℝ) : Prop :=
  ∀ ⦃k l : Fin n⦄, 0 < x k → x k < 1 → 0 < x l → x l < 1 → k = l

/-- Definitional formula for `HasAtMostOneFractional`. -/
theorem hasAtMostOneFractional_def {n : ℕ} (x : Fin n → ℝ) :
    HasAtMostOneFractional x =
      (∀ ⦃k l : Fin n⦄, 0 < x k → x k < 1 → 0 < x l → x l < 1 → k = l) := rfl

/-- Characterization of `HasAtMostOneFractional x`. -/
@[simp, grind =] theorem hasAtMostOneFractional_iff {n : ℕ} {x : Fin n → ℝ} :
    HasAtMostOneFractional x ↔
      ∀ ⦃k l : Fin n⦄, 0 < x k → x k < 1 → 0 < x l → x l < 1 → k = l := Iff.rfl

namespace CKPInstance

/-- If `x ∈ [0, 1]^n` has at most one strictly fractional coordinate, then there exists a single
index `t : Fin n` such that every other coordinate `x j` (`j ≠ t`) is binary (`0` or `1`). -/
theorem exists_single_coord_of_hasAtMostOneFractional {n : ℕ} (P : CKPInstance n)
    {x : Fin n → ℝ} (hx : x ∈ unitBox n) (hfrac : HasAtMostOneFractional x) :
    ∃ t : Fin n, ∀ j ≠ t, x j = 0 ∨ x j = 1 := by
  by_cases hex : ∃ t : Fin n, 0 < x t ∧ x t < 1
  · obtain ⟨t, ht0, ht1⟩ := hex
    refine ⟨t, fun j hjt ↦ ?_⟩
    have hbox := mem_unitBox_iff.mp hx j
    by_contra hnot
    push Not at hnot
    have hj0 : 0 < x j := lt_of_le_of_ne hbox.1 (Ne.symm hnot.1)
    have hj1 : x j < 1 := lt_of_le_of_ne hbox.2 hnot.2
    exact hjt (hfrac hj0 hj1 ht0 ht1)
  · push Not at hex
    obtain ⟨t⟩ := P.nonempty_fin
    refine ⟨t, fun j _ ↦ ?_⟩
    have hbox := mem_unitBox_iff.mp hx j
    rcases eq_or_lt_of_le hbox.1 with h0 | h0
    · exact Or.inl h0.symm
    · exact Or.inr (le_antisymm hbox.2 (hex j h0))

/-- Number of strictly fractional coordinates of `x : Fin n → ℝ` in `(0, 1)`. -/
private noncomputable def fracCount {n : ℕ} (x : Fin n → ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun j : Fin n ↦ 0 < x j ∧ x j < 1)).card

/-- Helper perturbation step for reducing the number of fractional coordinates of an optimal
solution of the non-convex relaxation while preserving feasibility and objective value. -/
private lemma exists_smaller_fracCard_of_not_hasAtMostOneFractional {n : ℕ} (P : CKPInstance n)
    {x : Fin n → ℝ} (hx : x ∈ P.feasibleNC) (hopt : IsMaxOn P.obj P.feasibleNC x)
    (hnot : ¬ HasAtMostOneFractional x) :
    ∃ z ∈ P.feasibleNC, IsMaxOn P.obj P.feasibleNC z ∧ fracCount z < fracCount x := by
  classical
  rw [hasAtMostOneFractional_iff] at hnot
  push Not at hnot
  obtain ⟨k, l, hxk0, hxk1, hxl0, hxl1, hkl⟩ := hnot
  have hck : 0 < P.c k := P.c_pos k
  have hcl : 0 < P.c l := P.c_pos l
  let y : ℝ → Fin n → ℝ := fun t j ↦
    if j = k then x k + t * P.c l else if j = l then x l - t * P.c k else x j
  let tMin : ℝ := max (-x k / P.c l) ((x l - 1) / P.c k)
  let tMax : ℝ := min ((1 - x k) / P.c l) (x l / P.c k)
  have htMin_neg : tMin < 0 := max_lt
    (div_neg_of_neg_of_pos (neg_lt_zero.mpr hxk0) hcl)
    (div_neg_of_neg_of_pos (sub_neg.mpr hxl1) hck)
  have htMax_pos : 0 < tMax := lt_min
    (div_pos (sub_pos.mpr hxk1) hcl)
    (div_pos hxl0 hck)
  have hobj_eq : ∀ t : ℝ, P.obj (y t) = P.obj x := by
    intro t
    have hdiff : P.obj (y t) - P.obj x = 0 := by
      rw [P.obj_def, P.obj_def, ← Finset.sum_sub_distrib]
      have hterm : ∀ j : Fin n, P.c j * y t j - P.c j * x j =
          (if j = k then P.c k * (t * P.c l) else 0) +
            (if j = l then P.c l * (-t * P.c k) else 0) := by
        intro j
        by_cases hjk : j = k
        · subst hjk; simp [y, hkl]; ring
        · by_cases hjl : j = l
          · subst hjl; simp [y, hjk]; ring
          · simp [y, hjk, hjl]
      simp_rw [hterm, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    linarith
  have hy_box : ∀ t : ℝ, tMin ≤ t → t ≤ tMax → y t ∈ unitBox n := by
    intro t ht1 ht2
    rw [mem_unitBox_iff]
    intro j
    by_cases hjk : j = k
    · subst hjk
      have hlo : -x j / P.c l ≤ t := (le_max_left _ _).trans ht1
      have hhi : t ≤ (1 - x j) / P.c l := ht2.trans (min_le_left _ _)
      have h1 : -x j ≤ t * P.c l := (div_le_iff₀ hcl).mp hlo
      have h2 : t * P.c l ≤ 1 - x j := (le_div_iff₀ hcl).mp hhi
      simpa [y] using ⟨by linarith, by linarith⟩
    · by_cases hjl : j = l
      · subst hjl
        have hlo : (x j - 1) / P.c k ≤ t := (le_max_right _ _).trans ht1
        have hhi : t ≤ x j / P.c k := ht2.trans (min_le_right _ _)
        have h1 : x j - 1 ≤ t * P.c k := (div_le_iff₀ hck).mp hlo
        have h2 : t * P.c k ≤ x j := (le_div_iff₀ hck).mp hhi
        simpa [y, hjk] using ⟨by linarith, by linarith⟩
      · simpa [y, hjk, hjl] using mem_unitBox_iff.mp hx.1 j
  have hbox_min : y tMin ∈ unitBox n := hy_box tMin le_rfl (htMin_neg.le.trans htMax_pos.le)
  have hbox_max : y tMax ∈ unitBox n := hy_box tMax (htMin_neg.le.trans htMax_pos.le) le_rfl
  have hden_pos : 0 < tMax - tMin := by linarith
  let lam : ℝ := tMax / (tMax - tMin)
  let mu : ℝ := -tMin / (tMax - tMin)
  have hlam_pos : 0 < lam := div_pos htMax_pos hden_pos
  have hmu_pos : 0 < mu := div_pos (neg_pos.mpr htMin_neg) hden_pos
  have hlam_mu : lam + mu = 1 := by
    dsimp [lam, mu]
    rw [← add_div, ← sub_eq_add_neg, div_self hden_pos.ne']
  have hlin_zero : lam * tMin + mu * tMax = 0 := by
    dsimp [lam, mu]
    field_simp [hden_pos.ne']
    ring
  have hcomb : lam • y tMin + mu • y tMax = x := by
    ext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hjk : j = k
    · subst hjk
      simp only [y, ↓reduceIte]
      calc
        lam * (x j + tMin * P.c l) + mu * (x j + tMax * P.c l)
            = (lam + mu) * x j + (lam * tMin + mu * tMax) * P.c l := by ring
        _ = x j := by rw [hlam_mu, hlin_zero]; ring
    · by_cases hjl : j = l
      · subst hjl
        simp only [y, hjk, ↓reduceIte]
        calc
          lam * (x j - tMin * P.c k) + mu * (x j - tMax * P.c k)
              = (lam + mu) * x j - (lam * tMin + mu * tMax) * P.c k := by ring
          _ = x j := by rw [hlam_mu, hlin_zero]; ring
      · simp only [y, hjk, hjl, ↓reduceIte]
        calc
          lam * x j + mu * x j = (lam + mu) * x j := by ring
          _ = x j := by rw [hlam_mu, one_mul]
  have hconc := P.concaveOn_g.2
    (fun j _ ↦ (mem_unitBox_iff.mp hbox_min j).1)
    (fun j _ ↦ (mem_unitBox_iff.mp hbox_max j).1)
    hlam_pos.le hmu_pos.le hlam_mu
  rw [hcomb] at hconc
  simp only [smul_eq_mul] at hconc
  have hle_b : P.g (y tMin) ≤ P.b ∨ P.g (y tMax) ≤ P.b := by
    by_contra hboth
    push Not at hboth
    have hgt : P.b < lam * P.g (y tMin) + mu * P.g (y tMax) := by
      have h1 : lam * P.b < lam * P.g (y tMin) := mul_lt_mul_of_pos_left hboth.1 hlam_pos
      have h2 : mu * P.b < mu * P.g (y tMax) := mul_lt_mul_of_pos_left hboth.2 hmu_pos
      have h3 : lam * P.b + mu * P.b = P.b := by rw [← add_mul, hlam_mu, one_mul]
      linarith
    linarith [hx.2]
  have hsub : ∀ t : ℝ,
      Finset.univ.filter (fun j : Fin n ↦ 0 < y t j ∧ y t j < 1) ⊆
        Finset.univ.filter (fun j : Fin n ↦ 0 < x j ∧ x j < 1) := by
    intro t j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    by_cases hjk : j = k
    · subst hjk; exact ⟨hxk0, hxk1⟩
    · by_cases hjl : j = l
      · subst hjl; exact ⟨hxl0, hxl1⟩
      · simpa [y, hjk, hjl] using hj
  have hcard_min :
      (Finset.univ.filter (fun j : Fin n ↦ 0 < y tMin j ∧ y tMin j < 1)).card <
        (Finset.univ.filter (fun j : Fin n ↦ 0 < x j ∧ x j < 1)).card := by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset (hsub tMin)]
    rcases max_choice (-x k / P.c l) ((x l - 1) / P.c k) with hmin | hmin
    · refine ⟨k, by simp [hxk0, hxk1], ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, y, ↓reduceIte]
      have hval : x k + tMin * P.c l = 0 := by
        dsimp [tMin]
        rw [hmin, div_mul_cancel₀ _ hcl.ne']; ring
      rw [hval]; simp
    · refine ⟨l, by simp [hxl0, hxl1], ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, y, Ne.symm hkl, ↓reduceIte]
      have hval : x l - tMin * P.c k = 1 := by
        dsimp [tMin]
        rw [hmin, div_mul_cancel₀ _ hck.ne']; ring
      rw [hval]; simp
  have hcard_max :
      (Finset.univ.filter (fun j : Fin n ↦ 0 < y tMax j ∧ y tMax j < 1)).card <
        (Finset.univ.filter (fun j : Fin n ↦ 0 < x j ∧ x j < 1)).card := by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset (hsub tMax)]
    rcases min_choice ((1 - x k) / P.c l) (x l / P.c k) with hmax | hmax
    · refine ⟨k, by simp [hxk0, hxk1], ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, y, ↓reduceIte]
      have hval : x k + tMax * P.c l = 1 := by
        dsimp [tMax]
        rw [hmax, div_mul_cancel₀ _ hcl.ne']; ring
      rw [hval]; simp
    · refine ⟨l, by simp [hxl0, hxl1], ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, y, Ne.symm hkl, ↓reduceIte]
      have hval : x l - tMax * P.c k = 0 := by
        dsimp [tMax]
        rw [hmax, div_mul_cancel₀ _ hck.ne']; ring
      rw [hval]; simp
  have hfc : ∀ w : Fin n → ℝ,
      fracCount w = (Finset.univ.filter (fun j : Fin n ↦ 0 < w j ∧ w j < 1)).card := by
    intro w
    unfold fracCount
    congr 1
  rcases hle_b with hgb | hgb
  · refine ⟨y tMin, ⟨hbox_min, hgb⟩, fun w hw ↦ ?_, by rw [hfc, hfc]; exact hcard_min⟩
    simpa [hobj_eq tMin] using hopt hw
  · refine ⟨y tMax, ⟨hbox_max, hgb⟩, fun w hw ↦ ?_, by rw [hfc, hfc]; exact hcard_max⟩
    simpa [hobj_eq tMax] using hopt hw

/-- There exists an optimal solution of the non-convex relaxation with at most one strictly
fractional coordinate. -/
theorem exists_isMaxOn_feasibleNC_hasAtMostOneFractional {n : ℕ} (P : CKPInstance n) :
    ∃ x ∈ P.feasibleNC, IsMaxOn P.obj P.feasibleNC x ∧ HasAtMostOneFractional x := by
  have hind : ∀ m : ℕ, ∀ x ∈ P.feasibleNC, IsMaxOn P.obj P.feasibleNC x →
      fracCount x ≤ m →
      ∃ z ∈ P.feasibleNC, IsMaxOn P.obj P.feasibleNC z ∧ HasAtMostOneFractional z := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro x hx hopt hcard
      by_cases hfrac : HasAtMostOneFractional x
      · exact ⟨x, hx, hopt, hfrac⟩
      · obtain ⟨z, hz, hzopt, hlt⟩ :=
          P.exists_smaller_fracCard_of_not_hasAtMostOneFractional hx hopt hfrac
        exact ih _ (lt_of_lt_of_le hlt hcard) z hz hzopt le_rfl
  obtain ⟨x₀, hx₀, hopt₀⟩ := P.exists_isMaxOn_feasibleNC
  exact hind _ x₀ hx₀ hopt₀ le_rfl

/-! ### Comparison of the non-convex, polyhedral, and convex relaxations -/

/-- Every non-convex feasible solution with at most one fractional coordinate lies in the
polyhedral relaxation `P.feasibleP`. -/
theorem mem_feasibleP_of_mem_feasibleNC_hasAtMostOneFractional {n : ℕ} (P : CKPInstance n)
    {x : Fin n → ℝ} (hx : x ∈ P.feasibleNC) (hfrac : HasAtMostOneFractional x) :
    x ∈ P.feasibleP := by
  classical
  obtain ⟨t, ht⟩ := P.exists_single_coord_of_hasAtMostOneFractional hx.1 hfrac
  let T : Finset (Fin n) := Finset.univ.filter (fun j ↦ j ≠ t ∧ x j = 1)
  have htT : t ∉ T := by simp [T]
  let α : ℝ := x t
  have hα0 : 0 ≤ α := (mem_unitBox_iff.mp hx.1 t).1
  have hα1 : α ≤ 1 := (mem_unitBox_iff.mp hx.1 t).2
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  have hsum_coef : (1 - α) + α = 1 := by ring
  have hx_eq : (1 - α) • indicatorVec T + α • indicatorVec (insert t T) = x := by
    ext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, indicatorVec_apply]
    by_cases hjt : j = t
    · subst hjt
      simp [htT, α]
    · rcases ht j hjt with hj0 | hj1
      · have hjT : j ∉ T := by simp [T, hj0]
        simp [hjT, hjt, hj0]
      · have hjT : j ∈ T := by simp [T, hjt, hj1]
        simp [hjT, hj1]
  rw [P.feasibleP_eq_feasiblePAll, P.mem_feasiblePAll_iff]
  refine ⟨hx.1, fun π hπ ↦ ?_⟩
  have hdot : ∑ j : Fin n, π j * x j =
      (1 - α) * ∑ j ∈ T, π j + α * ∑ j ∈ insert t T, π j := by
    have hrew : ∀ j : Fin n, π j * x j =
        (1 - α) * (if j ∈ T then π j else 0) + α * (if j ∈ insert t T then π j else 0) := by
      intro j
      have hxj := congrFun hx_eq j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, indicatorVec_apply] at hxj
      rw [← hxj]
      split_ifs <;> ring
    simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter]
  have hπT : ∑ j ∈ T, π j ≤ P.F T := (P.mem_polymatroidPi_iff.mp hπ) T
  have hπtT : ∑ j ∈ insert t T, π j ≤ P.F (insert t T) :=
    (P.mem_polymatroidPi_iff.mp hπ) (insert t T)
  have hnonneg_ind : ∀ S : Finset (Fin n),
      indicatorVec S ∈ Set.pi Set.univ fun _ : Fin n ↦ Set.Ici (0 : ℝ) := fun S j _ ↦ by
    by_cases hj : j ∈ S <;> simp [indicatorVec_apply, hj]
  have hconc := P.concaveOn_g.2 (hnonneg_ind T) (hnonneg_ind (insert t T)) h1α hα0 hsum_coef
  rw [hx_eq, P.g_indicatorVec, P.g_indicatorVec] at hconc
  simp only [smul_eq_mul] at hconc
  calc
    ∑ j : Fin n, π j * x j
        = (1 - α) * ∑ j ∈ T, π j + α * ∑ j ∈ insert t T, π j := hdot
    _ ≤ (1 - α) * P.F T + α * P.F (insert t T) := by
          gcongr
    _ ≤ P.g x := hconc
    _ ≤ P.b := hx.2

/-- The non-convex relaxation optimal value is at most the polyhedral relaxation optimal value:
`P.zNC ≤ P.zP`. -/
theorem zNC_le_zP {n : ℕ} (P : CKPInstance n) : P.zNC ≤ P.zP := by
  obtain ⟨x, hx, hopt, hfrac⟩ := P.exists_isMaxOn_feasibleNC_hasAtMostOneFractional
  rw [← (P.isMaxOn_feasibleNC_iff_obj_eq_zNC hx).mp hopt]
  exact P.obj_le_zP (P.mem_feasibleP_of_mem_feasibleNC_hasAtMostOneFractional hx hfrac)

/-- The ellipsoidal uncertainty set
`U = {u ∈ ℝ_+^n | ∑ j, ((u_j - a_j) / σ_j)^2 ≤ Φ⁻¹(ρ)^2}` associated with a CKP instance. -/
noncomputable def ellipsoidalSet {n : ℕ} (P : CKPInstance n) : Set (Fin n → ℝ) :=
  {u : Fin n → ℝ | (∀ j, 0 ≤ u j) ∧ ∑ j, ((u j - P.a j) / P.σ j) ^ 2 ≤ P.phi ^ 2}

/-- Definitional formula for `CKPInstance.ellipsoidalSet`. -/
theorem ellipsoidalSet_def {n : ℕ} (P : CKPInstance n) :
    P.ellipsoidalSet =
      {u : Fin n → ℝ | (∀ j, 0 ≤ u j) ∧ ∑ j, ((u j - P.a j) / P.σ j) ^ 2 ≤ P.phi ^ 2} := rfl

/-- Membership characterization for `CKPInstance.ellipsoidalSet`. -/
@[simp, grind =] theorem mem_ellipsoidalSet_iff {n : ℕ} (P : CKPInstance n) {u : Fin n → ℝ} :
    u ∈ P.ellipsoidalSet ↔
      (∀ j, 0 ≤ u j) ∧ ∑ j, ((u j - P.a j) / P.σ j) ^ 2 ≤ P.phi ^ 2 := Iff.rfl

/-- When all standard deviations `P.σ j` are strictly positive, the ellipsoidal uncertainty set is
contained in the extended polymatroid `P.polymatroidPi`. -/
theorem ellipsoidalSet_subset_polymatroidPi {n : ℕ} (P : CKPInstance n)
    (hσ : ∀ j, 0 < P.σ j) : P.ellipsoidalSet ⊆ P.polymatroidPi := by
  intro u hu S
  rw [P.F_def]
  have hdiff : ∑ j ∈ S, u j - ∑ j ∈ S, P.a j =
      ∑ j ∈ S, P.σ j * ((u j - P.a j) / P.σ j) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_div_cancel₀ _ (hσ j).ne']
  have hcs : ∑ j ∈ S, P.σ j * ((u j - P.a j) / P.σ j) ≤
      Real.sqrt (∑ j ∈ S, (P.σ j) ^ 2) *
        Real.sqrt (∑ j ∈ S, ((u j - P.a j) / P.σ j) ^ 2) :=
    Real.sum_mul_le_sqrt_mul_sqrt S (fun j ↦ P.σ j) (fun j ↦ (u j - P.a j) / P.σ j)
  have hsub : ∑ j ∈ S, ((u j - P.a j) / P.σ j) ^ 2 ≤ P.phi ^ 2 :=
    (Finset.sum_le_univ_sum_of_nonneg fun j ↦ sq_nonneg _).trans hu.2
  have hsqrt_le : Real.sqrt (∑ j ∈ S, ((u j - P.a j) / P.σ j) ^ 2) ≤ P.phi :=
    (Real.sqrt_le_sqrt hsub).trans_eq (Real.sqrt_sq P.phi_nonneg)
  have hmul : Real.sqrt (∑ j ∈ S, (P.σ j) ^ 2) *
      Real.sqrt (∑ j ∈ S, ((u j - P.a j) / P.σ j) ^ 2) ≤
      P.phi * Real.sqrt (∑ j ∈ S, (P.σ j) ^ 2) := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hsqrt_le (Real.sqrt_nonneg _)
  linarith

/-- Unconditionally (without requiring `P.σ j > 0`), the polyhedral relaxation feasible set is
contained in the convex relaxation feasible set: `P.feasibleP ⊆ P.feasibleC`. -/
theorem feasibleP_subset_feasibleC {n : ℕ} (P : CKPInstance n) :
    P.feasibleP ⊆ P.feasibleC := by
  intro x hx
  rw [P.feasibleP_eq_feasiblePAll, P.mem_feasiblePAll_iff] at hx
  refine ⟨hx.1, ?_⟩
  rcases eq_or_lt_of_le (P.varSumSq_nonneg x) with hvar0 | hvarpos
  · have ha_mem : P.a ∈ P.polymatroidPi := by
      intro S
      rw [P.F_def]
      linarith [mul_nonneg P.phi_nonneg (Real.sqrt_nonneg (∑ j ∈ S, (P.σ j) ^ 2))]
    rw [P.gConvex_def, ← hvar0, Real.sqrt_zero, mul_zero, add_zero]
    exact hx.2 P.a ha_mem
  · let s : ℝ := Real.sqrt (P.varSumSq x)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hvarpos
    let π : Fin n → ℝ := fun j ↦ P.a j + P.phi * ((P.σ j) ^ 2 * x j / s)
    have hπ_mem : π ∈ P.polymatroidPi := by
      intro S
      rw [P.F_def]
      have hsum_pi : ∑ j ∈ S, π j =
          ∑ j ∈ S, P.a j + (P.phi / s) * ∑ j ∈ S, P.σ j * (P.σ j * x j) := by
        simp only [π, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      have hcs : ∑ j ∈ S, P.σ j * (P.σ j * x j) ≤
          Real.sqrt (∑ j ∈ S, (P.σ j) ^ 2) *
            Real.sqrt (∑ j ∈ S, (P.σ j * x j) ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt S (fun j ↦ P.σ j) (fun j ↦ P.σ j * x j)
      have hsub : ∑ j ∈ S, (P.σ j * x j) ^ 2 ≤ P.varSumSq x := by
        rw [P.varSumSq_def]
        have hsq : ∑ j ∈ S, (P.σ j * x j) ^ 2 = ∑ j ∈ S, (P.σ j) ^ 2 * (x j) ^ 2 :=
          Finset.sum_congr rfl fun j _ ↦ mul_pow (P.σ j) (x j) 2
        rw [hsq]
        exact Finset.sum_le_univ_sum_of_nonneg fun j ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
      have hsqrt_le : Real.sqrt (∑ j ∈ S, (P.σ j * x j) ^ 2) ≤ s :=
        Real.sqrt_le_sqrt hsub
      have hprod : ∑ j ∈ S, P.σ j * (P.σ j * x j) ≤
          Real.sqrt (∑ j ∈ S, (P.σ j) ^ 2) * s :=
        hcs.trans (mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg _))
      have hmul : (P.phi / s) * ∑ j ∈ S, P.σ j * (P.σ j * x j) ≤
          P.phi * Real.sqrt (∑ j ∈ S, (P.σ j) ^ 2) := by
        calc
          (P.phi / s) * ∑ j ∈ S, P.σ j * (P.σ j * x j)
              ≤ (P.phi / s) * (Real.sqrt (∑ j ∈ S, (P.σ j) ^ 2) * s) :=
                mul_le_mul_of_nonneg_left hprod (div_nonneg P.phi_nonneg hs_pos.le)
          _ = P.phi * Real.sqrt (∑ j ∈ S, (P.σ j) ^ 2) := by
                field_simp [hs_pos.ne']
      linarith
    have hdot : ∑ j : Fin n, π j * x j = P.gConvex x := by
      have hsplit : ∑ j : Fin n, π j * x j =
          ∑ j : Fin n, P.a j * x j + (P.phi / s) * P.varSumSq x := by
        rw [P.varSumSq_def, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp [π]
        ring
      calc
        ∑ j : Fin n, π j * x j
            = ∑ j : Fin n, P.a j * x j + (P.phi / s) * P.varSumSq x := hsplit
        _ = ∑ j : Fin n, P.a j * x j + (P.phi / s) * (s * s) := by
              rw [← Real.mul_self_sqrt hvarpos.le]
        _ = ∑ j : Fin n, P.a j * x j + P.phi * s := by
              field_simp [hs_pos.ne']
        _ = P.gConvex x := (P.gConvex_def x).symm
    rw [← hdot]
    exact hx.2 π hπ_mem

/-- The polyhedral relaxation optimal value is at most the convex relaxation optimal value:
`P.zP ≤ P.zC`. -/
theorem zP_le_zC {n : ℕ} (P : CKPInstance n) : P.zP ≤ P.zC :=
  P.zP_le_of_forall fun _ hx ↦ P.obj_le_zC (P.feasibleP_subset_feasibleC hx)

/-- The three continuous relaxations are ordered as `P.zNC ≤ P.zP ≤ P.zC`. -/
theorem zNC_le_zP_and_zP_le_zC {n : ℕ} (P : CKPInstance n) : P.zNC ≤ P.zP ∧ P.zP ≤ P.zC :=
  ⟨P.zNC_le_zP, P.zP_le_zC⟩

end CKPInstance

/-! ### Goyal–Ravi family and `Ω(√n)` integrality gap of the polyhedral relaxation -/

/-- Concrete CKP instance family on `n ≥ 56` items with `c_j = σ_j = 1`, `a_j = 1 / √n`,
capacity `b = 3`, and probability threshold `ρ = Φ(3 / 2)` (so `Φ⁻¹(ρ) = 3 / 2`). -/
noncomputable def exam1Instance (n : ℕ) (hn : 56 ≤ n) : CKPInstance n where
  c := fun _ ↦ 1
  a := fun _ ↦ 1 / Real.sqrt n
  σ := fun _ ↦ 1
  b := 3
  ρ := ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (3 / 2)
  c_pos := fun _ ↦ zero_lt_one
  a_pos := fun _ ↦ by
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    exact one_div_pos.mpr (Real.sqrt_pos.mpr hn_pos)
  σ_nonneg := fun _ ↦ zero_le_one
  b_pos := by norm_num
  ρ_ge_half := by
    rw [← TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
    exact (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero (by norm_num)).le
  ρ_lt_one := TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero (3 / 2)
  sum_gt_b := by
    rw [ProbabilityTheory.stdNormalQuantile_cdf_gaussianReal]
    have hn_ge : (56 : ℝ) ≤ n := by exact_mod_cast hn
    have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by linarith)
    have hsum_a : ∑ _j : Fin n, (1 / Real.sqrt n) = Real.sqrt n := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [mul_one_div, Real.div_sqrt]
    have hsum_σ : ∑ _j : Fin n, (1 : ℝ) ^ 2 = n := by
      simp
    rw [hsum_a, hsum_σ]
    have hgt2 : (2 : ℝ) < Real.sqrt n := by
      rw [Real.lt_sqrt (by norm_num)]
      linarith
    linarith
  single_le_b := fun _ ↦ by
    rw [ProbabilityTheory.stdNormalQuantile_cdf_gaussianReal]
    have hn_ge : (56 : ℝ) ≤ n := by exact_mod_cast hn
    have hgt1 : (1 : ℝ) ≤ Real.sqrt n := by
      rw [Real.le_sqrt (by norm_num) (by linarith)]
      linarith
    have hinv : 1 / Real.sqrt n ≤ 1 := div_le_one_of_le₀ hgt1 (by linarith)
    linarith

/-- The standard normal quantile of `exam1Instance n hn` is `3 / 2`. -/
theorem exam1Instance_phi (n : ℕ) (hn : 56 ≤ n) : (exam1Instance n hn).phi = 3 / 2 :=
  ProbabilityTheory.stdNormalQuantile_cdf_gaussianReal (3 / 2)

/-- For every `n ≥ 56`, the optimal integer value of `exam1Instance n hn` is `3`. -/
theorem exam1Instance_zOPT (n : ℕ) (hn : 56 ≤ n) : (exam1Instance n hn).zOPT = 3 := by
  classical
  have hn_ge : (56 : ℝ) ≤ n := by exact_mod_cast hn
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by linarith)
  apply le_antisymm
  · refine (exam1Instance n hn).zOPT_le_of_forall fun x hx ↦ ?_
    let S : Finset (Fin n) := Finset.univ.filter (fun j ↦ x j = 1)
    have hx_ind : x = indicatorVec S := by
      ext j
      rcases hx.1 j with h0 | h1
      · simp [S, indicatorVec_apply, h0]
      · simp [S, indicatorVec_apply, h1]
    have hF_le : (exam1Instance n hn).F S ≤ 3 := by
      have hg := hx.2
      rw [hx_ind, (exam1Instance n hn).gConvex_indicatorVec] at hg
      exact hg
    have hF_eq : (exam1Instance n hn).F S =
        (S.card : ℝ) / Real.sqrt n + (3 / 2) * Real.sqrt (S.card : ℝ) := by
      rw [(exam1Instance n hn).F_def, exam1Instance_phi]
      simp [exam1Instance, div_eq_mul_inv]
    have hcard_le : S.card ≤ 3 := by
      by_contra hgt
      have hge4 : (4 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast (show 4 ≤ S.card by omega)
      have hsqrt2 : (2 : ℝ) ≤ Real.sqrt (S.card : ℝ) := by
        rw [Real.le_sqrt (by norm_num) (by linarith)]
        linarith
      have hpos : 0 < (S.card : ℝ) / Real.sqrt n := div_pos (by linarith) hsqrt_pos
      linarith
    have hobj : (exam1Instance n hn).obj x = (S.card : ℝ) := by
      rw [hx_ind, (exam1Instance n hn).obj_indicatorVec]
      simp [exam1Instance]
    rw [hobj]
    exact_mod_cast hcard_le
  · let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    let i2 : Fin n := ⟨2, by omega⟩
    let S : Finset (Fin n) := {i0, i1, i2}
    have h01 : i0 ≠ i1 := by simp [i0, i1]
    have h02 : i0 ≠ i2 := by simp [i0, i2]
    have h12 : i1 ≠ i2 := by simp [i1, i2]
    have hcard : S.card = 3 := by
      simp [S, h01, h02, h12]
    have hsqrt56_pos : 0 < Real.sqrt 56 := Real.sqrt_pos.mpr (by norm_num)
    have hsqrt_ge : Real.sqrt 56 ≤ Real.sqrt n := Real.sqrt_le_sqrt hn_ge
    have hsqrt3_lt : Real.sqrt 3 < 97 / 56 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have hdiv56_lt : 3 / Real.sqrt 56 < 45 / 112 := by
      have h2div : 2 / Real.sqrt 56 < 15 / 56 := by
        rw [div_lt_div_iff₀ hsqrt56_pos (by norm_num)]
        have h112 : (112 : ℝ) < 15 * Real.sqrt 56 := by
          have hlt : (112 / 15 : ℝ) < Real.sqrt 56 := by
            rw [Real.lt_sqrt (by norm_num)]
            norm_num
          linarith
        linarith
      have hscale : 3 / Real.sqrt 56 = (3 / 2) * (2 / Real.sqrt 56) := by ring
      linarith
    have hdivn_le : 3 / Real.sqrt n ≤ 3 / Real.sqrt 56 :=
      div_le_div_of_nonneg_left (by norm_num) hsqrt56_pos hsqrt_ge
    have hfeas : indicatorVec S ∈ (exam1Instance n hn).feasibleISP := by
      refine ⟨indicatorVec_mem_binarySet S, ?_⟩
      rw [(exam1Instance n hn).gConvex_indicatorVec, (exam1Instance n hn).F_def, exam1Instance_phi]
      have hsum_a : ∑ _j ∈ S, (1 / Real.sqrt n) = 3 / Real.sqrt n := by
        simp [hcard, div_eq_mul_inv]
      have hsum_σ : ∑ _j ∈ S, (1 : ℝ) ^ 2 = 3 := by
        simp [hcard]
      change ∑ _j ∈ S, (1 / Real.sqrt n) + (3 / 2) * Real.sqrt (∑ _j ∈ S, (1 : ℝ) ^ 2) ≤ 3
      rw [hsum_a, hsum_σ]
      linarith
    have hobj : (exam1Instance n hn).obj (indicatorVec S) = 3 := by
      rw [(exam1Instance n hn).obj_indicatorVec]
      simp [exam1Instance, hcard]
    exact hobj ▸ (exam1Instance n hn).obj_le_zOPT hfeas

/-- The uniform fractional vector `fun _ ↦ 1 / √n` belongs to the polyhedral relaxation feasible
set of `exam1Instance n hn`. -/
theorem invSqrtVec_mem_exam1Instance_feasibleP (n : ℕ) (hn : 56 ≤ n) :
    (fun _ : Fin n ↦ 1 / Real.sqrt n) ∈ (exam1Instance n hn).feasibleP := by
  have hn_ge : (56 : ℝ) ≤ n := by exact_mod_cast hn
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by linarith)
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    linarith
  have hxbox : (fun _ : Fin n ↦ 1 / Real.sqrt n) ∈ unitBox n := by
    rw [mem_unitBox_iff]
    intro _
    exact ⟨one_div_nonneg.mpr hsqrt_pos.le, div_le_one_of_le₀ hsqrt_ge1 hsqrt_pos.le⟩
  have hanti : Antitone ((fun _ : Fin n ↦ 1 / Real.sqrt n) ∘ Equiv.refl (Fin n)) :=
    fun _ _ _ ↦ le_rfl
  rw [(exam1Instance n hn).mem_feasibleP_iff_greedyVec hxbox hanti]
  rw [← Finset.sum_mul, sum_greedyVec_univ_of_map_empty (exam1Instance n hn).F_empty]
  rw [(exam1Instance n hn).F_def, exam1Instance_phi]
  have hsum_a : ∑ _j : Fin n, (1 / Real.sqrt n) = Real.sqrt n := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_one_div, Real.div_sqrt]
  have hsum_σ : ∑ _j : Fin n, (1 : ℝ) ^ 2 = n := by
    simp
  change (∑ _j : Fin n, (1 / Real.sqrt n) + (3 / 2) * Real.sqrt (∑ _j : Fin n, (1 : ℝ) ^ 2)) *
      (1 / Real.sqrt n) ≤ 3
  rw [hsum_a, hsum_σ]
  have hval : (Real.sqrt n + (3 / 2) * Real.sqrt n) * (1 / Real.sqrt n) = 5 / 2 := by
    field_simp [hsqrt_pos.ne']
    ring
  linarith

/-- On `exam1Instance n hn`, the polyhedral relaxation optimal value satisfies `√n ≤ z_P`. -/
theorem sqrt_le_exam1Instance_zP (n : ℕ) (hn : 56 ≤ n) :
    Real.sqrt n ≤ (exam1Instance n hn).zP := by
  have hobj : (exam1Instance n hn).obj (fun _ : Fin n ↦ 1 / Real.sqrt n) = Real.sqrt n := by
    rw [(exam1Instance n hn).obj_def]
    simp only [exam1Instance, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [mul_one_div, Real.div_sqrt]
  exact hobj ▸ (exam1Instance n hn).obj_le_zP (invSqrtVec_mem_exam1Instance_feasibleP n hn)

/-- On `exam1Instance n hn`, the convex relaxation optimal value satisfies `√n ≤ z_C`. -/
theorem sqrt_le_exam1Instance_zC (n : ℕ) (hn : 56 ≤ n) :
    Real.sqrt n ≤ (exam1Instance n hn).zC :=
  (sqrt_le_exam1Instance_zP n hn).trans (exam1Instance n hn).zP_le_zC

/-- On `exam1Instance n hn`, the integrality gap of the polyhedral relaxation is at least
`(√n - 3) / 3`. -/
theorem exam1Instance_polyhedral_integralityGap_ge (n : ℕ) (hn : 56 ≤ n) :
    (Real.sqrt n - 3) / 3 ≤ integralityGap (exam1Instance n hn).zP (exam1Instance n hn).zOPT := by
  rw [integralityGap_def, exam1Instance_zOPT n hn]
  gcongr
  exact sqrt_le_exam1Instance_zP n hn

/-- There exist CKP instances on `n` items (for all `n ≥ 56`) whose polyhedral relaxation
integrality gap grows as `Ω(√n)`. -/
theorem exists_polyhedral_integralityGap_omega_sqrt :
    ∃ C > (0 : ℝ), ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∃ P : CKPInstance n, C * Real.sqrt n ≤ integralityGap P.zP P.zOPT := by
  refine ⟨1 / 6, by norm_num, 56, fun n hn ↦ ⟨exam1Instance n hn, ?_⟩⟩
  have hn_ge : (56 : ℝ) ≤ n := by exact_mod_cast hn
  have hsqrt6 : (6 : ℝ) ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    linarith
  have hlin : (1 / 6 : ℝ) * Real.sqrt n ≤ (Real.sqrt n - 3) / 3 := by linarith
  exact hlin.trans (exam1Instance_polyhedral_integralityGap_ge n hn)

/-! ### Coordinatewise rounding and constant integrality gap of the non-convex relaxation -/

/-- Coordinatewise floor vector `x ↦ (⌊x_j⌋)_j` in `Fin n → ℝ`. -/
noncomputable def floorVec {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ := fun j ↦ (⌊x j⌋ : ℝ)

/-- Definitional formula for `floorVec`. -/
theorem floorVec_def {n : ℕ} (x : Fin n → ℝ) : floorVec x = fun j ↦ (⌊x j⌋ : ℝ) := rfl

/-- Pointwise evaluation of `floorVec`. -/
@[simp, grind =] theorem floorVec_apply {n : ℕ} (x : Fin n → ℝ) (j : Fin n) :
    floorVec x j = (⌊x j⌋ : ℝ) := rfl

namespace CKPInstance

/-- Rounding down every coordinate of a non-convex feasible solution produces an ISP feasible
binary solution. -/
theorem floorVec_mem_feasibleISP_of_mem_feasibleNC {n : ℕ} (P : CKPInstance n) {x : Fin n → ℝ}
    (hx : x ∈ P.feasibleNC) : floorVec x ∈ P.feasibleISP := by
  have hbin : floorVec x ∈ binarySet n := by
    intro j
    have hbox := mem_unitBox_iff.mp hx.1 j
    rcases lt_or_eq_of_le hbox.2 with hlt | heq
    · left
      rw [floorVec_apply, Int.floor_eq_zero_iff.mpr ⟨hbox.1, hlt⟩, Int.cast_zero]
    · right
      rw [floorVec_apply, heq, Int.floor_one, Int.cast_one]
  refine ⟨hbin, ?_⟩
  rw [P.gConvex_eq_g_of_binary hbin]
  have hnonneg : ∀ j, 0 ≤ floorVec x j := fun j ↦
    (hbin j).elim (fun h ↦ by rw [h]) (fun h ↦ by rw [h]; exact zero_le_one)
  have hle : ∀ j, floorVec x j ≤ x j := fun j ↦ Int.floor_le (x j)
  exact (P.g_mono hnonneg hle).trans hx.2

/-- The non-convex relaxation optimal value is strictly less than twice the integer optimum:
`P.zNC < 2 * P.zOPT`. -/
theorem zNC_lt_two_mul_zOPT {n : ℕ} (P : CKPInstance n) : P.zNC < 2 * P.zOPT := by
  obtain ⟨x, hx, hopt, hfrac⟩ := P.exists_isMaxOn_feasibleNC_hasAtMostOneFractional
  have hz : P.obj x = P.zNC := (P.isMaxOn_feasibleNC_iff_obj_eq_zNC hx).mp hopt
  obtain ⟨t, ht⟩ := P.exists_single_coord_of_hasAtMostOneFractional hx.1 hfrac
  by_cases hxt : x t < 1
  · have hxD_feas : floorVec x ∈ P.feasibleISP := P.floorVec_mem_feasibleISP_of_mem_feasibleNC hx
    have hfloor_t : floorVec x t = 0 := by
      rw [floorVec_apply, Int.floor_eq_zero_iff.mpr ⟨(mem_unitBox_iff.mp hx.1 t).1, hxt⟩,
        Int.cast_zero]
    have hfloor_ne : ∀ j ≠ t, floorVec x j = x j := by
      intro j hjt
      rcases ht j hjt with h0 | h1
      · simp [floorVec_apply, h0]
      · simp [floorVec_apply, h1]
    have hobj_split : P.obj x = P.obj (floorVec x) + P.c t * x t := by
      have hdiff : P.obj x - P.obj (floorVec x) = P.c t * x t := by
        rw [P.obj_def, P.obj_def, ← Finset.sum_sub_distrib]
        have hterm : ∀ j : Fin n, P.c j * x j - P.c j * floorVec x j =
            if j = t then P.c t * x t else 0 := by
          intro j
          by_cases hjt : j = t
          · subst hjt; rw [hfloor_t]; simp
          · rw [hfloor_ne j hjt]; simp [hjt]
        simp_rw [hterm]
        simp
      linarith
    have hct_lt : P.c t * x t < P.obj (Pi.single t 1) := by
      rw [P.obj_single_one]
      nlinarith [P.c_pos t]
    have hD_le : P.obj (floorVec x) ≤ P.zOPT := P.obj_le_zOPT hxD_feas
    have hU_le : P.obj (Pi.single t 1) ≤ P.zOPT := P.obj_le_zOPT (P.single_one_mem_feasibleISP t)
    linarith
  · have hxt1 : x t = 1 := le_antisymm (mem_unitBox_iff.mp hx.1 t).2 (not_lt.mp hxt)
    have hbin : x ∈ binarySet n := fun j ↦ by
      by_cases hjt : j = t
      · subst hjt; exact Or.inr hxt1
      · exact ht j hjt
    have hxISP : x ∈ P.feasibleISP := ⟨hbin, (P.gConvex_eq_g_of_binary hbin) ▸ hx.2⟩
    have hle : P.zNC ≤ P.zOPT := hz ▸ P.obj_le_zOPT hxISP
    linarith [P.zOPT_pos]

/-- The non-convex relaxation optimal value is at most twice the integer optimum:
`P.zNC ≤ 2 * P.zOPT`. -/
theorem zNC_le_two_mul_zOPT {n : ℕ} (P : CKPInstance n) : P.zNC ≤ 2 * P.zOPT :=
  P.zNC_lt_two_mul_zOPT.le

/-- The integrality gap of the non-convex relaxation is strictly less than `1`. -/
theorem integralityGap_zNC_lt_one {n : ℕ} (P : CKPInstance n) :
    integralityGap P.zNC P.zOPT < 1 := by
  rw [integralityGap_def, div_lt_one P.zOPT_pos]
  linarith [P.zNC_lt_two_mul_zOPT]

/-- The integrality gap of the non-convex relaxation is at most `1`. -/
theorem integralityGap_zNC_le_one {n : ℕ} (P : CKPInstance n) :
    integralityGap P.zNC P.zOPT ≤ 1 :=
  P.integralityGap_zNC_lt_one.le

end CKPInstance

/-- On `exam1Instance n hn`, the non-convex relaxation optimal value is bounded above by `6`
independently of `n`. -/
theorem exam1Instance_zNC_le_six (n : ℕ) (hn : 56 ≤ n) :
    (exam1Instance n hn).zNC ≤ 6 := by
  linarith [(exam1Instance n hn).zNC_le_two_mul_zOPT, exam1Instance_zOPT n hn]

end Papers.arxiv_2403_06686
