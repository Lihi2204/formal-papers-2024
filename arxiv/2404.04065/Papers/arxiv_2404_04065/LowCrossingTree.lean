module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Aronov, Tsuri Farhana, Matthew J.
   Katz, Indu Ramesh, "Discrete Fréchet Distance Oracles", arXiv:2404.04065v1,
   https://arxiv.org/abs/2404.04065v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_04065.Defs
public import Papers.arxiv_2404_04065.DiskShatter
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Low-Crossing Linear Ordering for Planar Disks

Constructs a Chazelle–Welzl low-crossing spanning path (`ord : Fin n ≃ Fin n`) for any finite
planar point set `pts : Fin n → Point2` such that every closed Euclidean disk crosses at most
`O(√n log n)` consecutive pairs along `ord`, strictly under standard Lean axioms.

## Main results

* `exists_lowCrossing_ordering`: produces `ord : Fin n ≃ Fin n` with at most
  `30 * √n * log(n + 2) + 8` adjacent transitions for every closed Euclidean disk.
-/

public section

namespace Papers.arxiv_2404_04065

/-! ### Section 1: Welzl's Short-Edge Lemma via Random Sampling -/

/-- Weighted Short-Edge Lemma: for any `k ≥ 2` planar points and any non-negatively weighted
family `ℱ` of closed-disk subsets of `Fin k`, there exist distinct `i ≠ j` whose crossing weight
is at most `(8 * log k / √k) * W`. -/
private lemma exists_lowCrossing_pair {k : ℕ} (hk : 2 ≤ k) (pts : Fin k → Point2)
    (ℱ : Finset (Finset (Fin k)))
    (hℱ : ∀ R ∈ ℱ, ∃ (c : Point2) (r : ℝ), ∀ i : Fin k, i ∈ R ↔ dist (pts i) c ≤ r)
    (w : Finset (Fin k) → ℝ) (hw : ∀ R ∈ ℱ, 0 ≤ w R) (hW : 0 < ∑ R ∈ ℱ, w R) :
    ∃ i j : Fin k, i ≠ j ∧
      ∑ R ∈ ℱ.filter (fun R ↦ (i ∈ R) ≠ (j ∈ R)), w R ≤
        (8 * Real.log (k : ℝ) / Real.sqrt (k : ℝ)) * (∑ R ∈ ℱ, w R) := by
  classical
  set W := ∑ R ∈ ℱ, w R
  let cross (i j : Fin k) : ℝ := ∑ R ∈ ℱ.filter (fun R ↦ (i ∈ R) ≠ (j ∈ R)), w R
  have hcross_le_W : ∀ i j, cross i j ≤ W := fun i j ↦
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ ℱ) (fun R hR _ ↦ hw R hR)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hsqrt_pos : (0 : ℝ) < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  by_cases hsmall : k < 18
  · have hge1 : 1 ≤ 8 * Real.log (k : ℝ) / Real.sqrt (k : ℝ) := by
      rw [one_le_div hsqrt_pos]
      have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
      have hlogk : Real.log 2 ≤ Real.log (k : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hk)
      have hsqrt_le : Real.sqrt (k : ℝ) ≤ 5 := by
        rw [Real.sqrt_le_iff]; constructor <;> [norm_num; exact_mod_cast (by omega : k ≤ 25)]
      linarith
    refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp, ?_⟩
    exact (hcross_le_W _ _).trans (le_mul_of_one_le_left hW.le hge1)
  push Not at hsmall
  let m : ℕ := Nat.sqrt ((k - 2) / 4)
  have hm_ge2 : 2 ≤ m := by
    have h1 : 4 ≤ (k - 2) / 4 := by omega
    exact Nat.le_sqrt.mpr (by simpa using h1)
  have hm_pos : 1 ≤ m := by omega
  have h4m_lt : 4 * m ^ 2 + 1 < k := by
    have hsq : m ^ 2 ≤ (k - 2) / 4 := by rw [sq]; exact Nat.sqrt_le _
    have hdiv : 4 * ((k - 2) / 4) ≤ k - 2 := Nat.mul_div_le (k - 2) 4
    omega
  have hm_ge_sqrt : Real.sqrt (k : ℝ) / 4 ≤ (m : ℝ) := by
    have hgt : (k - 2) / 4 < (m + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt _
    have hk_le_nat : k ≤ 4 * (m + 1) ^ 2 + 1 := by omega
    have hk_le : (k : ℝ) ≤ (4 * (m : ℝ)) ^ 2 := by
      have : k ≤ (4 * m) ^ 2 := by nlinarith
      exact_mod_cast this
    have hsqrt_le : Real.sqrt (k : ℝ) ≤ 4 * (m : ℝ) := by
      rw [Real.sqrt_le_iff]; exact ⟨by positivity, hk_le⟩
    linarith
  let δ : ℝ := 2 * Real.log (k : ℝ) / (m : ℝ)
  have hm_rpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hδ_le : δ ≤ 8 * Real.log (k : ℝ) / Real.sqrt (k : ℝ) := by
    dsimp only [δ]
    rw [div_le_div_iff₀ hm_rpos hsqrt_pos]
    have hlog_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
    nlinarith
  by_cases hδ1 : 1 ≤ δ
  · refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp, ?_⟩
    exact (hcross_le_W _ _).trans (le_mul_of_one_le_left hW.le (hδ1.trans hδ_le))
  push Not at hδ1
  by_contra hall; push Not at hall
  have hq_gt : ∀ i j : Fin k, i ≠ j → δ < cross i j / W := by
    intro i j hij
    have hlt := hall i j hij
    have h1 : δ * W < cross i j := lt_of_le_of_lt (mul_le_mul_of_nonneg_right hδ_le hW.le) hlt
    exact (lt_div_iff₀ hW).mpr h1
  let p : { R // R ∈ ℱ } → ℝ := fun R ↦ w R.1 / W
  have hp_nn : ∀ R, 0 ≤ p R := fun R ↦ div_nonneg (hw R.1 R.2) hW.le
  have hp_sum : ∑ R : { R // R ∈ ℱ }, p R = 1 := by
    dsimp only [p]
    rw [← Finset.sum_div, Finset.sum_coe_sort ℱ w, div_self hW.ne']
  let prob (σ : Fin m → { R // R ∈ ℱ }) : ℝ := ∏ t : Fin m, p (σ t)
  have hprob_nn : ∀ σ, 0 ≤ prob σ := fun σ ↦ Finset.prod_nonneg fun t _ ↦ hp_nn (σ t)
  have hprob_sum : ∑ σ : Fin m → { R // R ∈ ℱ }, prob σ = 1 := by
    have h := (Fintype.prod_sum (fun (_ : Fin m) (R : { R // R ∈ ℱ }) ↦ p R)).symm
    change ∑ σ : Fin m → { R // R ∈ ℱ }, prob σ = ∏ _t : Fin m, ∑ R : { R // R ∈ ℱ }, p R at h
    rw [h, Finset.prod_const, Finset.card_fin, hp_sum, one_pow]
  let pairs : Finset (Fin k × Fin k) := Finset.univ.filter (fun ij ↦ ij.1 < ij.2)
  have hcov : ∀ σ : Fin m → { R // R ∈ ℱ },
      ∃ ij ∈ pairs, ∀ t : Fin m, (ij.1 ∈ (σ t).1) ↔ (ij.2 ∈ (σ t).1) := by
    intro σ
    let disks : Fin m → Point2 × ℝ := fun t ↦
      let h := hℱ (σ t).1 (σ t).2
      (Classical.choose h, Classical.choose (Classical.choose_spec h))
    have hdisks : ∀ t (i : Fin k), i ∈ (σ t).1 ↔ dist (pts i) (disks t).1 ≤ (disks t).2 := fun t ↦
      Classical.choose_spec (Classical.choose_spec (hℱ (σ t).1 (σ t).2))
    let Pset : Finset Point2 := Finset.univ.image pts
    by_cases hpinj : Function.Injective pts
    · let f : Fin k → (Fin m → Bool) := fun i t ↦ decide (dist (pts i) (disks t).1 ≤ (disks t).2)
      let im := Pset.image (fun x t ↦ decide (dist x (disks t).1 ≤ (disks t).2))
      have him_le : im.card ≤ 4 * m ^ 2 + 1 := card_diskIncidenceVectors_le disks Pset
      have hlt : im.card < (Finset.univ : Finset (Fin k)).card := by
        rw [Finset.card_fin]; omega
      have hmaps : ∀ i ∈ (Finset.univ : Finset (Fin k)), f i ∈ im := fun i _ ↦
        Finset.mem_image.mpr ⟨pts i, Finset.mem_image_of_mem pts (Finset.mem_univ i), rfl⟩
      obtain ⟨i, -, j, -, hij, hfeq⟩ :=
        Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt hmaps
      have hiff : ∀ t, (i ∈ (σ t).1) ↔ (j ∈ (σ t).1) := fun t ↦ by
        have ht : decide (dist (pts i) (disks t).1 ≤ (disks t).2) =
            decide (dist (pts j) (disks t).1 ≤ (disks t).2) := congrFun hfeq t
        rw [hdisks t i, hdisks t j, ← decide_eq_true_iff (p :=
          dist (pts i) (disks t).1 ≤ (disks t).2),
          ← decide_eq_true_iff (p := dist (pts j) (disks t).1 ≤ (disks t).2), ht]
      rcases lt_or_gt_of_ne hij with hlt' | hgt'
      · exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt'⟩, hiff⟩
      · exact ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt'⟩, fun t ↦ (hiff t).symm⟩
    · unfold Function.Injective at hpinj; push Not at hpinj
      obtain ⟨i, j, hpteq, hij⟩ := hpinj
      have hiff : ∀ t, (i ∈ (σ t).1) ↔ (j ∈ (σ t).1) := fun t ↦ by
        rw [hdisks t i, hdisks t j, hpteq]
      rcases lt_or_gt_of_ne hij with hlt' | hgt'
      · exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt'⟩, hiff⟩
      · exact ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt'⟩, fun t ↦ (hiff t).symm⟩
  have hunion : (1 : ℝ) ≤ ∑ ij ∈ pairs,
      ∑ σ ∈ Finset.univ.filter (fun σ : Fin m → { R // R ∈ ℱ } ↦
          ∀ t, (ij.1 ∈ (σ t).1) ↔ (ij.2 ∈ (σ t).1)), prob σ := by
    rw [← hprob_sum]
    calc ∑ σ : Fin m → { R // R ∈ ℱ }, prob σ
        ≤ ∑ σ : Fin m → { R // R ∈ ℱ }, ∑ ij ∈ pairs,
            if (∀ t, (ij.1 ∈ (σ t).1) ↔ (ij.2 ∈ (σ t).1)) then prob σ else 0 := by
          refine Finset.sum_le_sum fun σ _ ↦ ?_
          obtain ⟨ij, hijp, hij⟩ := hcov σ
          have h1 : (if (∀ t, (ij.1 ∈ (σ t).1) ↔
            (ij.2 ∈ (σ t).1)) then prob σ else 0) = prob σ := by
            simp [hij]
          calc prob σ
              = if (∀ t, (ij.1 ∈ (σ t).1) ↔ (ij.2 ∈ (σ t).1)) then prob σ else 0 := h1.symm
            _ ≤ ∑ ij' ∈ pairs,
                  if (∀ t, (ij'.1 ∈ (σ t).1) ↔ (ij'.2 ∈ (σ t).1)) then prob σ else 0 :=
                Finset.single_le_sum (f := fun ij' ↦
                  if (∀ t, (ij'.1 ∈ (σ t).1) ↔ (ij'.2 ∈ (σ t).1)) then prob σ else 0)
                  (fun _ _ ↦ by split_ifs <;> [exact hprob_nn σ; exact le_rfl]) hijp
      _ = ∑ ij ∈ pairs, ∑ σ : Fin m → { R // R ∈ ℱ },
            if (∀ t, (ij.1 ∈ (σ t).1) ↔ (ij.2 ∈ (σ t).1)) then prob σ else 0 := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun ij _ ↦ by rw [Finset.sum_filter]
  have hpair_lt : ∀ ij ∈ pairs,
      ∑ σ ∈ Finset.univ.filter (fun σ : Fin m → { R // R ∈ ℱ } ↦
          ∀ t, (ij.1 ∈ (σ t).1) ↔ (ij.2 ∈ (σ t).1)), prob σ < 1 / (k : ℝ) ^ 2 := by
    intro ij hij
    have hij_ne : ij.1 ≠ ij.2 := (Finset.mem_filter.mp hij).2.ne
    let good : Finset { R // R ∈ ℱ } :=
      Finset.univ.filter (fun R ↦ (ij.1 ∈ R.1) ↔ (ij.2 ∈ R.1))
    have hprod_eq :
        ∑ σ ∈ Finset.univ.filter (fun σ : Fin m → { R // R ∈ ℱ } ↦
            ∀ t, (ij.1 ∈ (σ t).1) ↔ (ij.2 ∈ (σ t).1)), prob σ =
        (∑ R ∈ good, p R) ^ m := by
      have h1 := (Fintype.prod_sum (fun (_ : Fin m) (R : { R // R ∈ ℱ }) ↦
        if (ij.1 ∈ R.1) ↔ (ij.2 ∈ R.1) then p R else 0)).symm
      have h2 : ∑ σ : Fin m → { R // R ∈ ℱ },
          ∏ t : Fin m, (if (ij.1 ∈ (σ t).1) ↔ (ij.2 ∈ (σ t).1) then p (σ t) else 0) =
          ∑ σ ∈ Finset.univ.filter (fun σ : Fin m → { R // R ∈ ℱ } ↦
            ∀ t, (ij.1 ∈ (σ t).1) ↔ (ij.2 ∈ (σ t).1)), prob σ := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        by_cases hgood : ∀ t, (ij.1 ∈ (σ t).1) ↔ (ij.2 ∈ (σ t).1)
        · have hrhs : (if ∀ t, (ij.1 ∈ (σ t).1) ↔ (ij.2 ∈ (σ t).1) then prob σ else 0) = prob σ :=
            by simp [hgood]
          rw [hrhs]
          exact Finset.prod_congr rfl fun t _ ↦ by simp [hgood t]
        · have hrhs : (if ∀ t, (ij.1 ∈ (σ t).1) ↔ (ij.2 ∈ (σ t).1) then prob σ else 0) = 0 :=
            by simp [hgood]
          rw [hrhs]
          push Not at hgood
          obtain ⟨t₀, ht₀⟩ := hgood
          have hnot : ¬ ((ij.1 ∈ (σ t₀).1) ↔ (ij.2 ∈ (σ t₀).1)) := fun h ↦ by
            rcases ht₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact h2 (h.mp h1)
            · exact h1 (h.mpr h2)
          have hz : (if (ij.1 ∈ (σ t₀).1) ↔ (ij.2 ∈ (σ t₀).1) then p (σ t₀) else 0) = 0 := by
            simp [hnot]
          exact Finset.prod_eq_zero (Finset.mem_univ t₀) hz
      rw [← h2, h1, Finset.prod_const, Finset.card_fin]
      congr 1; rw [← Finset.sum_filter]
    have hgood_eq : ∑ R ∈ good, p R = 1 - cross ij.1 ij.2 / W := by
      have hpart := Finset.sum_filter_add_sum_filter_not ℱ
        (fun R ↦ (ij.1 ∈ R) ≠ (ij.2 ∈ R)) w
      have hsame : ∑ R ∈ ℱ.filter (fun R ↦ ¬ ((ij.1 ∈ R) ≠ (ij.2 ∈ R))), w R =
          ∑ R ∈ good, w R.1 := by
        rw [Finset.sum_filter, Finset.sum_filter]
        rw [← Finset.sum_coe_sort ℱ]
        refine Finset.sum_congr rfl fun R _ ↦ by simp
      dsimp only [p]
      rw [← Finset.sum_div, ← hsame]
      have hW_eq : cross ij.1 ij.2 +
          ∑ R ∈ ℱ.filter (fun R ↦ ¬ ((ij.1 ∈ R) ≠ (ij.2 ∈ R))), w R = W := hpart
      have : ∑ R ∈ ℱ.filter (fun R ↦ ¬ ((ij.1 ∈ R) ≠ (ij.2 ∈ R))), w R = W - cross ij.1 ij.2 := by
        linarith
      rw [this, sub_div, div_self hW.ne']
    have hgood_nn : 0 ≤ ∑ R ∈ good, p R := Finset.sum_nonneg fun R _ ↦ hp_nn R
    have hgood_lt : ∑ R ∈ good, p R < 1 - δ := by
      rw [hgood_eq]; linarith [hq_gt ij.1 ij.2 hij_ne]
    have h1mδ_le : 1 - δ ≤ Real.exp (-δ) := by linarith [Real.add_one_le_exp (-δ)]
    have hpow_lt : (∑ R ∈ good, p R) ^ m < (Real.exp (-δ)) ^ m := by
      calc (∑ R ∈ good, p R) ^ m
          < (1 - δ) ^ m := pow_lt_pow_left₀ hgood_lt hgood_nn (by omega)
        _ ≤ (Real.exp (-δ)) ^ m := pow_le_pow_left₀ (by linarith) h1mδ_le m
    have hexp_eq : (Real.exp (-δ)) ^ m = 1 / (k : ℝ) ^ 2 := by
      rw [← Real.exp_nat_mul]
      have hm_eq : (m : ℝ) * (-δ) = -(Real.log (k : ℝ) * 2) := by
        dsimp only [δ]; field_simp [hm_rpos.ne']
      rw [hm_eq, Real.exp_neg, Real.exp_mul, Real.exp_log hk_pos]
      norm_cast; rw [one_div]
    rw [hprod_eq, ← hexp_eq]; exact hpow_lt
  have hpairs_ne : pairs.Nonempty :=
    ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
  have hpairs_card : pairs.card < k ^ 2 := by
    have hlt : pairs.card < (Finset.univ : Finset (Fin k × Fin k)).card := by
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩)
      intro heq
      have h00 : ((⟨0, by omega⟩ : Fin k), (⟨0, by omega⟩ : Fin k)) ∈ pairs :=
        heq ▸ Finset.mem_univ _
      exact (lt_irrefl _ (Finset.mem_filter.mp h00).2)
    simpa [sq] using hlt
  have hsum_lt : ∑ ij ∈ pairs,
      ∑ σ ∈ Finset.univ.filter (fun σ : Fin m → { R // R ∈ ℱ } ↦
          ∀ t, (ij.1 ∈ (σ t).1) ↔ (ij.2 ∈ (σ t).1)), prob σ <
      (pairs.card : ℝ) * (1 / (k : ℝ) ^ 2) := by
    calc _ < ∑ _ij ∈ pairs, (1 / (k : ℝ) ^ 2) :=
          Finset.sum_lt_sum_of_nonempty hpairs_ne hpair_lt
      _ = (pairs.card : ℝ) * (1 / (k : ℝ) ^ 2) := by simp
  have hle1 : (pairs.card : ℝ) * (1 / (k : ℝ) ^ 2) ≤ 1 := by
    rw [mul_one_div, div_le_one (by positivity)]
    exact_mod_cast hpairs_card.le
  linarith

/-! ### Section 2: Chazelle–Welzl Spanning-Path Linear Ordering -/

/-- Number of consecutive transitions of subset `R` along a list `L` of indices. -/
private def listCross {n : ℕ} (R : Finset (Fin n)) : List (Fin n) → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => (if (a ∈ R) ≠ (b ∈ R) then 1 else 0) + listCross R (b :: rest)

private lemma listCross_append {n : ℕ} (R : Finset (Fin n)) :
    ∀ (L₁ L₂ : List (Fin n)) (h₁ : L₁ ≠ []) (h₂ : L₂ ≠ []),
      listCross R (L₁ ++ L₂) =
        listCross R L₁ + listCross R L₂ +
          if (L₁.getLast h₁ ∈ R) ≠ (L₂.head h₂ ∈ R) then 1 else 0
  | [], _, h₁, _ => absurd rfl h₁
  | [a], b :: rest, _, _ => by simp [listCross]; omega
  | a :: b :: t, L₂, _, h₂ => by
    have hne : b :: t ≠ [] := List.cons_ne_nil _ _
    have ih := listCross_append R (b :: t) L₂ hne h₂
    have hcons : (a :: b :: t) ++ L₂ = a :: b :: (t ++ L₂) := rfl
    have hbt : (b :: t) ++ L₂ = b :: (t ++ L₂) := rfl
    rw [hcons, listCross, ← hbt, ih]
    have hlast : (a :: b :: t).getLast (List.cons_ne_nil _ _) = (b :: t).getLast hne := by simp
    rw [hlast]; simp only [listCross]; omega

private lemma listCross_reverse {n : ℕ} (R : Finset (Fin n)) :
    ∀ L : List (Fin n), listCross R L.reverse = listCross R L
  | [] => rfl
  | [a] => rfl
  | a :: b :: t => by
    have hrev_ne : (b :: t).reverse ≠ [] := by simp
    have h1 : (a :: b :: t).reverse = (b :: t).reverse ++ [a] := by simp
    rw [h1, listCross_append R (b :: t).reverse [a] hrev_ne (List.cons_ne_nil _ _)]
    rw [listCross_reverse R (b :: t)]
    have hlast : (b :: t).reverse.getLast hrev_ne = b := by simp
    rw [hlast]
    have hsym : ((b ∈ R) ≠ (a ∈ R)) ↔ ((a ∈ R) ≠ (b ∈ R)) := ne_comm
    simp only [listCross, List.head_cons, hsym]; omega

private lemma listCross_eq_count {n : ℕ} (R : Finset (Fin n)) (L : List (Fin n)) :
    listCross R L =
      ((Finset.range (L.length - 1)).filter fun i ↦
        if h : i + 1 < L.length then (L[i]'(by omega) ∈ R) ≠ (L[i + 1]'h ∈ R) else False).card := by
  induction L with
  | nil => simp [listCross]
  | cons a rest ih =>
    cases rest with
    | nil => simp [listCross]
    | cons b t =>
      simp only [listCross, List.length_cons, Nat.add_sub_cancel] at ih ⊢
      rw [ih]
      have hsplit : Finset.range (t.length + 1) =
          insert 0 ((Finset.range t.length).map ⟨Nat.succ, Nat.succ_injective⟩) := by
        ext i; simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_range,
          Function.Embedding.coeFn_mk]
        cases i <;> simp
      rw [hsplit, Finset.filter_insert]
      have h0not : (0 : ℕ) ∉ (Finset.range t.length).map ⟨Nat.succ, Nat.succ_injective⟩ := by
        simp
      have hmap : (((Finset.range t.length).map ⟨Nat.succ, Nat.succ_injective⟩).filter fun i ↦
          if h : i + 1 < t.length + 1 + 1 then
            ((a :: b :: t)[i]'(by simp; omega) ∈ R) ≠ ((a :: b :: t)[i + 1]'h ∈ R)
          else False).card =
          ((Finset.range t.length).filter fun i ↦
            if h : i + 1 < t.length + 1 then
              ((b :: t)[i]'(by simp; omega) ∈ R) ≠ ((b :: t)[i + 1]'h ∈ R)
            else False).card := by
        rw [Finset.filter_map, Finset.card_map]
        congr 1; ext i; simp only [Function.comp_apply, Function.Embedding.coeFn_mk]
        simp
      by_cases hab : (a ∈ R) ≠ (b ∈ R)
      · have h0 : (if h : 0 + 1 < t.length + 1 + 1 then
            ((a :: b :: t)[0]'(by simp) ∈ R) ≠ ((a :: b :: t)[0 + 1]'h ∈ R) else False) := by
          simp [hab]
        rw [ite_eq_left_of_eq_true _ _ (eq_true hab), ite_eq_left_of_eq_true _ _ (eq_true h0)]
        rw [Finset.card_insert_of_notMem (fun h ↦ h0not (Finset.mem_filter.mp h).1), hmap]; omega
      · have h0 : ¬ (if h : 0 + 1 < t.length + 1 + 1 then
            ((a :: b :: t)[0]'(by simp) ∈ R) ≠ ((a :: b :: t)[0 + 1]'h ∈ R) else False) := by
          simp [hab]
        rw [ite_eq_right_of_eq_false _ _ (eq_false hab), ite_eq_right_of_eq_false _ _ (eq_false h0),
          hmap]; omega

private lemma flatten_map_singleton {α : Type*} : ∀ L : List α, (L.map fun x ↦ [x]).flatten = L
  | [] => rfl
  | x :: xs => by simp [flatten_map_singleton xs]

/-- Elementary telescoping bound `∑_{j=2}^n 1 / √j ≤ 2 √n`. -/
private lemma sum_inv_sqrt_le (n : ℕ) :
    ∑ j ∈ Finset.Icc 2 n, (1 : ℝ) / Real.sqrt (j : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
  induction n with
  | zero => simp
  | succ m ih =>
    by_cases hm : m < 1
    · have : m = 0 := by omega
      subst this; simp
    · push Not at hm
      have hsplit : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hstep : (1 : ℝ) / Real.sqrt ((m + 1 : ℕ) : ℝ) ≤
          2 * (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ)) := by
        have h1pos : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
        have hdiff : (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ)) *
            (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) = 1 := by
          have hs1 := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ))
          have hs0 := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (m : ℝ))
          push_cast at hs1 ⊢; nlinarith
        have hle : Real.sqrt (m : ℝ) ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ m)
        rw [div_le_iff₀ h1pos]
        nlinarith
      linarith

/-- Chazelle–Welzl low-crossing linear ordering: for any `n ≥ 1` planar points `pts`, there exists
a permutation `ord : Fin n ≃ Fin n` such that every closed Euclidean disk crosses at most
`30 * √n * log(n + 2) + 8` consecutive pairs along `ord`. -/
theorem exists_lowCrossing_ordering {n : ℕ} (hn : 1 ≤ n) (pts : Fin n → Point2) :
    ∃ ord : Fin n ≃ Fin n, ∀ (c : Point2) (r : ℝ),
      (((Finset.range (n - 1)).filter fun i ↦
          if h : i + 1 < n then
            (dist (pts (ord ⟨i, by omega⟩)) c ≤ r) ≠ (dist (pts (ord ⟨i + 1, h⟩)) c ≤ r)
          else False).card : ℝ) ≤
        30 * Real.sqrt (n : ℝ) * Real.log ((n : ℝ) + 2) + 8 := by
  classical
  let ℱ := diskSubsets pts
  have hmerge : ∀ t : ℕ, t ≤ n - 1 →
      ∃ (Ls : Fin (n - t) → List (Fin n)),
        (∀ r, Ls r ≠ []) ∧
        (List.ofFn Ls).flatten.Perm (List.finRange n) ∧
        ∑ R ∈ ℱ, (2 : ℝ) ^ (∑ r : Fin (n - t), listCross R (Ls r)) ≤
          (ℱ.card : ℝ) * Real.exp
            (8 * Real.log (n : ℝ) *
              ∑ j ∈ Finset.Icc (n - t + 1) n, (1 : ℝ) / Real.sqrt (j : ℝ)) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨fun i ↦ [⟨i.val, by omega⟩], fun _ ↦ List.cons_ne_nil _ _, ?_, ?_⟩
      · have h1 : List.ofFn (fun i : Fin (n - 0) ↦ ([⟨i.val, by omega⟩] : List (Fin n))) =
            (List.finRange n).map fun x ↦ [x] := by
          apply List.ext_getElem <;> simp
        rw [h1, flatten_map_singleton]
      · have hzero : ∀ R ∈ ℱ, ∑ r : Fin (n - 0), listCross R [⟨r.val, by omega⟩] = 0 := by
          intro R _; simp [listCross]
        have hIcc : Finset.Icc (n - 0 + 1) n = ∅ := by ext j; simp
        rw [hIcc, Finset.sum_empty, mul_zero, Real.exp_zero, mul_one]
        have hsum : ∑ R ∈ ℱ, (2 : ℝ) ^ (∑ r : Fin (n - 0), listCross R [⟨r.val, by omega⟩]) =
            ∑ _R ∈ ℱ, (1 : ℝ) := Finset.sum_congr rfl fun R hR ↦ by rw [hzero R hR, pow_zero]
        rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one]
    | succ t ih =>
      intro ht
      obtain ⟨Ls, hne, hperm, hWle⟩ := ih (by omega)
      have hk2 : 2 ≤ n - t := by omega
      let rep : Fin (n - t) → Fin n := fun r ↦ (Ls r).head (hne r)
      let W : ℝ := ∑ R ∈ ℱ, (2 : ℝ) ^ (∑ r : Fin (n - t), listCross R (Ls r))
      have hF_ne : ℱ.Nonempty := ⟨∅, (mem_diskSubsets_iff pts ∅).mpr
        ⟨0, -1, fun i ↦ by
          simp only [Finset.notMem_empty, false_iff, not_le]
          linarith [dist_nonneg (x := pts i) (y := 0)]⟩⟩
      have hW_pos : 0 < W := Finset.sum_pos (fun _ _ ↦ by positivity) hF_ne
      let restr (R : Finset (Fin n)) : Finset (Fin (n - t)) :=
        Finset.univ.filter (fun r ↦ rep r ∈ R)
      let ℱ' : Finset (Finset (Fin (n - t))) := ℱ.image restr
      let w' (S : Finset (Fin (n - t))) : ℝ :=
        ∑ R ∈ ℱ.filter (fun R ↦ restr R = S), (2 : ℝ) ^ (∑ r : Fin (n - t), listCross R (Ls r))
      have hℱ' : ∀ S ∈ ℱ', ∃ (c : Point2) (r : ℝ),
          ∀ i : Fin (n - t), i ∈ S ↔ dist (pts (rep i)) c ≤ r := by
        intro S hS
        obtain ⟨R, hRF, rfl⟩ := Finset.mem_image.mp hS
        obtain ⟨c, r, hRc⟩ := (mem_diskSubsets_iff pts R).mp hRF
        exact ⟨c, r, fun i ↦ by simp [restr, hRc]⟩
      have hw'_nn : ∀ S ∈ ℱ', 0 ≤ w' S := fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
      have hW'_eq : ∑ S ∈ ℱ', w' S = W :=
        Finset.sum_fiberwise_of_maps_to (fun R hR ↦ Finset.mem_image_of_mem restr hR) _
      obtain ⟨a, b, hab, hpair_le⟩ := exists_lowCrossing_pair hk2 (fun r ↦ pts (rep r)) ℱ' hℱ' w'
        hw'_nn (hW'_eq.symm ▸ hW_pos)
      have hcross_eq : ∑ S ∈ ℱ'.filter (fun S ↦ (a ∈ S) ≠ (b ∈ S)), w' S =
          ∑ R ∈ ℱ.filter (fun R ↦ (rep a ∈ R) ≠ (rep b ∈ R)),
            (2 : ℝ) ^ (∑ r : Fin (n - t), listCross R (Ls r)) := by
        dsimp only [w']
        rw [← Finset.sum_biUnion]
        · congr 1; ext R
          rw [Finset.mem_biUnion, Finset.mem_filter]
          constructor
          · rintro ⟨S, hSflt, hRflt⟩
            obtain ⟨_, hSab⟩ := Finset.mem_filter.mp hSflt
            obtain ⟨hRF, hReq⟩ := Finset.mem_filter.mp hRflt
            refine ⟨hRF, ?_⟩
            have haS : (a ∈ restr R) ↔ (rep a ∈ R) := by simp [restr]
            have hbS : (b ∈ restr R) ↔ (rep b ∈ R) := by simp [restr]
            rw [← haS, ← hbS, hReq]; exact hSab
          · rintro ⟨hRF, hRab⟩
            refine ⟨restr R, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem restr hRF, ?_⟩,
              Finset.mem_filter.mpr ⟨hRF, rfl⟩⟩
            simpa [restr] using hRab
        · intro S₁ _ S₂ _ hneS
          exact Finset.disjoint_left.mpr fun R h1 h2 ↦
            hneS ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      let rem : Finset (Fin (n - t)) := (Finset.univ.erase a).erase b
      have hrem_card : rem.card = n - t - 2 := by
        have hb_mem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
        rw [Finset.card_erase_of_mem hb_mem, Finset.card_erase_of_mem (Finset.mem_univ a),
          Finset.card_fin]
        omega
      let eRem : Fin (n - t - 2) ≃ { r // r ∈ rem } :=
        (Fintype.equivFinOfCardEq (by simp [hrem_card])).symm
      let Ls' : Fin (n - (t + 1)) → List (Fin n) := fun i ↦
        if h0 : i.val = 0 then (Ls a).reverse ++ Ls b
        else Ls (eRem ⟨i.val - 1, by omega⟩).1
      have hne' : ∀ i, Ls' i ≠ [] := by
        intro i; dsimp only [Ls']
        split_ifs with h0
        · simp [hne a]
        · exact hne _
      have hperm' : (List.ofFn Ls').flatten.Perm (List.finRange n) := by
        have hfl_eq : ∀ (f : Fin (n - t) → List (Fin n)),
            (List.ofFn f).flatten.Perm ((Finset.univ : Finset (Fin (n -
              t))).toList.map f).flatten := by
          intro f
          apply List.Perm.flatten
          have h1 : (List.ofFn f) = (List.finRange (n - t)).map f := by
            apply List.ext_getElem <;> simp
          rw [h1]
          refine List.Perm.map f ?_
          rw [List.perm_ext_iff_of_nodup (List.nodup_finRange (n - t)) (Finset.nodup_toList _)]
          intro x; simp
        have hfl_eq' : (List.ofFn Ls').flatten.Perm
            (((Ls a).reverse ++ Ls b) :: (rem.toList.map Ls)).flatten := by
          apply List.Perm.flatten
          have hhead : List.ofFn Ls' =
              ((Ls a).reverse ++ Ls b) ::
                List.ofFn (fun j : Fin (n - t - 2) ↦ Ls (eRem j).1) := by
            apply List.ext_getElem
            · simp; omega
            · intro i hi1 hi2
              cases i with
              | zero => simp [Ls']
              | succ j => simp [Ls']
          rw [hhead]
          apply List.Perm.cons
          have h1 : List.ofFn (fun j : Fin (n - t - 2) ↦ Ls (eRem j).1) =
              ((List.finRange (n - t - 2)).map (fun j ↦ (eRem j).1)).map Ls := by
            apply List.ext_getElem <;> simp
          rw [h1]
          refine List.Perm.map Ls ?_
          rw [List.perm_ext_iff_of_nodup _ (Finset.nodup_toList _)]
          · intro x
            simp only [List.mem_map, List.mem_finRange, true_and, Finset.mem_toList]
            exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (eRem j).2, fun hx ↦ ⟨eRem.symm ⟨x, hx⟩, by simp⟩⟩
          · exact (List.nodup_finRange _).map fun j₁ j₂ heq ↦ eRem.injective (Subtype.ext heq)
        have hperm_univ : (Finset.univ : Finset (Fin (n -
          t))).toList.Perm (a :: b :: rem.toList) := by
          rw [List.perm_ext_iff_of_nodup (Finset.nodup_toList _)]
          · intro x; simp only [Finset.mem_toList, Finset.mem_univ, List.mem_cons, rem,
              Finset.mem_erase, and_true, true_iff]; tauto
          · simp [rem, hab, Finset.nodup_toList]
        have hstep1 : (((Ls a).reverse ++ Ls b) :: (rem.toList.map Ls)).flatten.Perm
            ((Ls a :: Ls b :: rem.toList.map Ls).flatten) := by
          simp only [List.flatten_cons, List.append_assoc]
          exact (List.reverse_perm (Ls a)).append_right _
        have hstep2 : (Ls a :: Ls b :: rem.toList.map Ls).flatten.Perm
            ((Finset.univ : Finset (Fin (n - t))).toList.map Ls).flatten := by
          have : (Ls a :: Ls b :: rem.toList.map Ls) = (a :: b :: rem.toList).map Ls := rfl
          rw [this]
          exact (hperm_univ.symm.map Ls).flatten
        exact hfl_eq'.trans (hstep1.trans (hstep2.trans ((hfl_eq Ls).symm.trans hperm)))
      have hsum_cross : ∀ R : Finset (Fin n),
          ∑ i : Fin (n - (t + 1)), listCross R (Ls' i) =
          (∑ r : Fin (n - t), listCross R (Ls r)) +
            if (rep a ∈ R) ≠ (rep b ∈ R) then 1 else 0 := by
        intro R
        have hsplit' : ∑ i : Fin (n - (t + 1)), listCross R (Ls' i) =
            listCross R ((Ls a).reverse ++ Ls b) +
              ∑ j : Fin (n - t - 2), listCross R (Ls (eRem j).1) := by
          have h0_mem : (⟨0, by omega⟩ : Fin (n - (t + 1))) ∈ Finset.univ := Finset.mem_univ _
          rw [← Finset.add_sum_erase _ _ h0_mem]
          have h0 : Ls' ⟨0, by omega⟩ = (Ls a).reverse ++ Ls b := by simp [Ls']
          rw [h0]; congr 1
          refine Finset.sum_bij (fun i hi ↦ (⟨i.val - 1, by
              have h1 : i.val ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
              omega⟩ : Fin (n - t - 2)))
            (fun _ _ ↦ Finset.mem_univ _)
            (fun i₁ hi₁ i₂ hi₂ heq ↦ by
              have h1 : i₁.val ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi₁).1 (Fin.ext h)
              have h2 : i₂.val ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi₂).1 (Fin.ext h)
              have hv := congrArg Fin.val heq; dsimp only at hv
              exact Fin.ext (by omega))
            (fun j _ ↦ ⟨⟨j.val + 1, by omega⟩,
              Finset.mem_erase.mpr ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega,
                Finset.mem_univ _⟩, Fin.ext (by simp)⟩)
            (fun i hi ↦ by
              have h1 : i.val ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
              simp [Ls', h1])
        have hrem_sum : ∑ j : Fin (n - t - 2), listCross R (Ls (eRem j).1) =
            ∑ r ∈ rem, listCross R (Ls r) := by
          rw [← Finset.sum_coe_sort rem (fun r ↦ listCross R (Ls r))]
          exact Fintype.sum_equiv eRem (fun j ↦ listCross R (Ls (eRem j).1))
            (fun r ↦ listCross R (Ls r.1)) (fun _ ↦ rfl)
        have huniv_sum : ∑ r : Fin (n - t), listCross R (Ls r) =
            listCross R (Ls a) + listCross R (Ls b) + ∑ r ∈ rem, listCross R (Ls r) := by
          have h1 := Finset.add_sum_erase Finset.univ (fun r ↦ listCross R (Ls r))
            (Finset.mem_univ a)
          have hb_mem : b ∈ Finset.univ.erase a :=
            Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
          have h2 := Finset.add_sum_erase (Finset.univ.erase a) (fun r ↦ listCross R (Ls r)) hb_mem
          dsimp only [rem]; omega
        have hrev_app := listCross_append R (Ls a).reverse (Ls b) (by simp [hne a]) (hne b)
        have hlast_rev : (Ls a).reverse.getLast (by simp [hne a]) = rep a := by
          simp [rep, List.getLast_reverse]
        rw [hsplit', hrem_sum, hrev_app, listCross_reverse, hlast_rev, huniv_sum]
        dsimp only [rep]; omega
      have hW'_le : ∑ R ∈ ℱ, (2 : ℝ) ^ (∑ i : Fin (n - (t + 1)), listCross R (Ls' i)) ≤
          (ℱ.card : ℝ) * Real.exp
            (8 * Real.log (n : ℝ) *
              ∑ j ∈ Finset.Icc (n - (t + 1) + 1) n, (1 : ℝ) / Real.sqrt (j : ℝ)) := by
        have hW_step : ∑ R ∈ ℱ, (2 : ℝ) ^ (∑ i : Fin (n - (t + 1)), listCross R (Ls' i)) =
            W + ∑ R ∈ ℱ.filter (fun R ↦ (rep a ∈ R) ≠ (rep b ∈ R)),
              (2 : ℝ) ^ (∑ r : Fin (n - t), listCross R (Ls r)) := by
          have h1 : ∑ R ∈ ℱ, (2 : ℝ) ^ (∑ i : Fin (n - (t + 1)), listCross R (Ls' i)) =
              ∑ R ∈ ℱ, ((2 : ℝ) ^ (∑ r : Fin (n - t), listCross R (Ls r)) +
                if (rep a ∈ R) ≠ (rep b ∈ R) then
                  (2 : ℝ) ^ (∑ r : Fin (n - t), listCross R (Ls r))
                else 0) := by
            refine Finset.sum_congr rfl fun R _ ↦ ?_
            rw [hsum_cross R]
            split_ifs <;> [rw [pow_succ]; rw [add_zero]] <;> ring
          rw [h1, Finset.sum_add_distrib, ← Finset.sum_filter]
        have hlog_le : Real.log ((n - t : ℕ) : ℝ) ≤ Real.log (n : ℝ) :=
          Real.log_le_log (by positivity) (by exact_mod_cast (by omega : n - t ≤ n))
        have hfac_le : 1 + 8 * Real.log ((n - t : ℕ) : ℝ) / Real.sqrt ((n - t : ℕ) : ℝ) ≤
            Real.exp (8 * Real.log (n : ℝ) * ((1 : ℝ) / Real.sqrt ((n - t : ℕ) : ℝ))) := by
          calc 1 + 8 * Real.log ((n - t : ℕ) : ℝ) / Real.sqrt ((n - t : ℕ) : ℝ)
              ≤ 1 + 8 * Real.log (n : ℝ) * ((1 : ℝ) / Real.sqrt ((n - t : ℕ) : ℝ)) := by
                rw [mul_one_div]; gcongr
            _ ≤ Real.exp (8 * Real.log (n : ℝ) * ((1 : ℝ) / Real.sqrt ((n - t : ℕ) : ℝ))) := by
                linarith [Real.add_one_le_exp
                  (8 * Real.log (n : ℝ) * ((1 : ℝ) / Real.sqrt ((n - t : ℕ) : ℝ)))]
        have hIcc : Finset.Icc (n - (t + 1) + 1) n = insert (n - t) (Finset.Icc (n - t + 1) n) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hk_not : n - t ∉ Finset.Icc (n - t + 1) n := by simp
        calc ∑ R ∈ ℱ, (2 : ℝ) ^ (∑ i : Fin (n - (t + 1)), listCross R (Ls' i))
            = W + ∑ S ∈ ℱ'.filter (fun S ↦ (a ∈ S) ≠ (b ∈ S)), w' S := by rw [hW_step, hcross_eq]
          _ ≤ W + (8 * Real.log ((n - t : ℕ) : ℝ) / Real.sqrt ((n - t : ℕ) : ℝ)) * W := by
              rw [hW'_eq] at hpair_le; linarith
          _ = (1 + 8 * Real.log ((n - t : ℕ) : ℝ) / Real.sqrt ((n - t : ℕ) : ℝ)) * W := by ring
          _ ≤ Real.exp (8 * Real.log (n : ℝ) * ((1 : ℝ) / Real.sqrt ((n - t : ℕ) : ℝ))) * W :=
              mul_le_mul_of_nonneg_right hfac_le hW_pos.le
          _ ≤ Real.exp (8 * Real.log (n : ℝ) * ((1 : ℝ) / Real.sqrt ((n - t : ℕ) : ℝ))) *
                ((ℱ.card : ℝ) * Real.exp (8 * Real.log (n : ℝ) *
                  ∑ j ∈ Finset.Icc (n - t + 1) n, (1 : ℝ) / Real.sqrt (j : ℝ))) :=
              mul_le_mul_of_nonneg_left hWle (Real.exp_pos _).le
          _ = (ℱ.card : ℝ) * Real.exp (8 * Real.log (n : ℝ) *
                ∑ j ∈ Finset.Icc (n - (t + 1) + 1) n, (1 : ℝ) / Real.sqrt (j : ℝ)) := by
              rw [hIcc, Finset.sum_insert hk_not, mul_add, Real.exp_add]; ring
      exact ⟨Ls', hne', hperm', hW'_le⟩
  obtain ⟨Ls, _, hperm, hW_final⟩ := hmerge (n - 1) le_rfl
  let L : List (Fin n) := Ls ⟨0, by omega⟩
  have hL_perm : L.Perm (List.finRange n) := by
    have h1 : (List.ofFn Ls).flatten = L := by
      have hlen : n - (n - 1) = 1 := by omega
      have hof : List.ofFn Ls = [L] := by
        apply List.ext_getElem
        · simp [hlen]
        · intro i hi1 hi2
          have hi0 : i = 0 := by
            simp only [List.length_singleton, Nat.lt_one_iff] at hi2
            exact hi2
          subst hi0; simp [L]
      rw [hof]; simp
    exact h1 ▸ hperm
  have hL_len : L.length = n := by simpa using hL_perm.length_eq
  have hL_nodup : L.Nodup := hL_perm.nodup_iff.mpr (List.nodup_finRange n)
  let f_ord : Fin n → Fin n := fun i ↦ L[i.val]'(by omega)
  have hf_inj : Function.Injective f_ord := by
    intro i j heq
    exact Fin.ext ((List.Nodup.getElem_inj_iff hL_nodup).mp heq)
  let ord : Fin n ≃ Fin n := Equiv.ofBijective f_ord (Finite.injective_iff_bijective.mp hf_inj)
  refine ⟨ord, fun c r ↦ ?_⟩
  let R : Finset (Fin n) := Finset.univ.filter (fun i ↦ dist (pts i) c ≤ r)
  have hR_mem : R ∈ ℱ := (mem_diskSubsets_iff pts R).mpr ⟨c, r, fun i ↦ by simp [R]⟩
  have hcnt_eq : ((Finset.range (n - 1)).filter fun i ↦
      if h : i + 1 < n then
        (dist (pts (ord ⟨i, by omega⟩)) c ≤ r) ≠ (dist (pts (ord ⟨i + 1, h⟩)) c ≤ r)
      else False).card = listCross R L := by
    rw [listCross_eq_count R L]
    congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hi, hcond⟩
      have hi1 : i + 1 < n := by omega
      have hiL : i + 1 < L.length := by omega
      refine ⟨by omega, ?_⟩
      simp only [hi1, ↓reduceDIte, ord, Equiv.ofBijective_apply, f_ord] at hcond
      simp only [hiL, ↓reduceDIte, R, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hcond
    · rintro ⟨hi, hcond⟩
      have hi1 : i + 1 < n := by omega
      have hiL : i + 1 < L.length := by omega
      refine ⟨by omega, ?_⟩
      simp only [hiL, ↓reduceDIte, R, Finset.mem_filter, Finset.mem_univ, true_and] at hcond
      simp only [hi1, ↓reduceDIte, ord, Equiv.ofBijective_apply, f_ord]
      exact hcond
  rw [hcnt_eq]
  have hsum_single : ∑ r' : Fin (n - (n - 1)), listCross R (Ls r') = listCross R L := by
    have hfin : (Finset.univ : Finset (Fin (n - (n - 1)))) = {⟨0, by omega⟩} := by
      ext x; simp [Fin.ext_iff]; omega
    rw [hfin, Finset.sum_singleton]
  have hpow_le : (2 : ℝ) ^ (listCross R L) ≤
      ((n + 1 : ℝ) ^ 4) * Real.exp (16 * Real.sqrt (n : ℝ) * Real.log (n : ℝ)) := by
    have h1 : (2 : ℝ) ^ (listCross R L) ≤
        ∑ R' ∈ ℱ, (2 : ℝ) ^ (∑ r' : Fin (n - (n - 1)), listCross R' (Ls r')) := by
      rw [← hsum_single]
      exact Finset.single_le_sum
        (f := fun R' ↦ (2 : ℝ) ^ (∑ r' : Fin (n - (n - 1)), listCross R' (Ls r')))
        (fun _ _ ↦ by positivity) hR_mem
    have hF_le : (ℱ.card : ℝ) ≤ (n + 1 : ℝ) ^ 4 := by
      have := card_diskSubsets_le pts
      exact_mod_cast this
    have hIcc_eq : Finset.Icc (n - (n - 1) + 1) n = Finset.Icc 2 n := by congr 1; omega
    have hsum_sqrt := sum_inv_sqrt_le n
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    have hexp_le : Real.exp (8 * Real.log (n : ℝ) *
        ∑ j ∈ Finset.Icc (n - (n - 1) + 1) n, (1 : ℝ) / Real.sqrt (j : ℝ)) ≤
        Real.exp (16 * Real.sqrt (n : ℝ) * Real.log (n : ℝ)) := by
      rw [hIcc_eq]
      apply Real.exp_le_exp.mpr
      nlinarith
    exact h1.trans (hW_final.trans (mul_le_mul hF_le hexp_le (Real.exp_pos _).le (by positivity)))
  have hlog_le : (listCross R L : ℝ) * Real.log 2 ≤
      4 * Real.log ((n : ℝ) + 1) + 16 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) := by
    have hpos1 : 0 < (2 : ℝ) ^ (listCross R L) := by positivity
    have h := Real.log_le_log hpos1 hpow_le
    rw [Real.log_pow, Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_pow, Real.log_exp] at h
    exact h
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog_n : Real.log (n : ℝ) ≤ Real.log ((n : ℝ) + 2) :=
    Real.log_le_log (by positivity) (by linarith)
  have hlog_n1 : Real.log ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) + 2) :=
    Real.log_le_log (by positivity) (by linarith)
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.one_le_sqrt]; exact_mod_cast hn
  have hlog_n2_nn : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith)
  have hrhs : 4 * Real.log ((n : ℝ) + 1) + 16 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) ≤
      (30 * Real.sqrt (n : ℝ) * Real.log ((n : ℝ) + 2) + 8) * Real.log 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hlog_n (by positivity : (0 : ℝ) ≤ Real.sqrt (n : ℝ)),
      mul_le_mul_of_nonneg_right hsqrt_ge1 hlog_n2_nn]
  nlinarith

end Papers.arxiv_2404_04065
