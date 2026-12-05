module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Chow, Han Yu, "Simultaneous and
   multiplicative Diophantine approximation on missing-digit fractals", arXiv:2412.12070,
   https://arxiv.org/abs/2412.12070. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_12070.Defs
public import Papers.arxiv_2412_12070.MomentTransference
public import Papers.arxiv_2412_12070.OverlapLemmas

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log

/-!
# Lebesgue Second Moment for Admissible Set Systems (§2.5–§2.6)

This module formalizes the general Lebesgue quasi-independence estimate of Section 2.5–2.6 of
Chow–Yu, *Simultaneous and multiplicative Diophantine approximation on missing-digit fractals*
(`arXiv:2412.12070`), proved completely under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

- **Admissible set systems and dyadic boxes**: `dyadicBlockOf`, `admissibleSet`,
  `measurableSet_admissibleSet`, `dyadicBoxSide`, `prod_dyadicBoxSide`, and the asymmetric
  multiplicative box overlap sum `sum_prod_min_dyadic_rpow_le`.
- **Lebesgue quasi-independence (`\eqref{LebesgueQIA}` / Theorem 2.8 `\label{LebesgueEstimate}`)**:
  the unified second-moment bound `lebesgue_secondMoment_admissible` for general admissible set
  systems (covering both simultaneous and multiplicative systems).

## Main declarations

- `Papers.arxiv_2412_12070.dyadicBlockOf`, `Papers.arxiv_2412_12070.admissibleSet`,
  `Papers.arxiv_2412_12070.measurableSet_admissibleSet`.
- `Papers.arxiv_2412_12070.dyadicBoxSide`, `Papers.arxiv_2412_12070.prod_dyadicBoxSide`,
  `Papers.arxiv_2412_12070.sum_prod_min_dyadic_rpow_le`.
- `Papers.arxiv_2412_12070.lebesgue_secondMoment_admissible`.

## Source correspondence

Corresponds to `GallagherOnFractals.tex` (`arXiv:2412.12070`), lines 1188–1297 (§2.5 admissible
set/function systems and §2.6 Theorem 2.8 `\label{LebesgueEstimate}`).
-/

public section

open Filter Function MeasureTheory Measure Metric Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2412_12070

open DiophantineApproximation

/-! ### Admissible set systems, dyadic boxes, and geometric sums -/

/-- Dyadic block index $r = \lfloor \log_2 n \rfloor + 1$ so that $n \in [2^{r-1}, 2^r)$ for all
$n \ge 1$. -/
@[expose] def dyadicBlockOf (n : ℕ) : ℕ := Nat.log 2 n + 1

/-- Definitional equation for `dyadicBlockOf`. -/
theorem dyadicBlockOf_def (n : ℕ) : dyadicBlockOf n = Nat.log 2 n + 1 := rfl

private lemma mem_Ico_two_pow_dyadicBlockOf {n : ℕ} (hn : 1 ≤ n) :
    n ∈ Finset.Ico (2 ^ (dyadicBlockOf n - 1)) (2 ^ dyadicBlockOf n) := by
  simp only [dyadicBlockOf, Nat.add_sub_cancel, Finset.mem_Ico]
  exact ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by omega) n⟩

private lemma dyadicBlockOf_eq_of_mem_Ico {r n : ℕ} (hr : 1 ≤ r)
    (hn : n ∈ Finset.Ico (2 ^ (r - 1)) (2 ^ r)) : dyadicBlockOf n = r := by
  simp only [Finset.mem_Ico] at hn
  have h0 : n ≠ 0 := by have := Nat.one_le_two_pow (n := r - 1); omega
  have h1 := (Nat.le_log_iff_pow_le (by omega) h0).mpr hn.1
  have h2 := (Nat.log_lt_iff_lt_pow (by omega) h0).mpr hn.2
  dsimp only [dyadicBlockOf]; omega

/-- Admissible set system $A_n = \bigsqcup_{i \in I_r} A_n^\circ(\mathbf{d}_{r,i})$ for
$n \in D_r = [2^{r-1}, 2^r)$ when $r \in M$, and $\emptyset$ otherwise. -/
@[expose] noncomputable def admissibleSet {k : ℕ} {ι : Type*} (y : Fin k → ℝ) (M : Set ℕ)
    (I : ℕ → Finset ι) (d : ℕ → ι → Fin k → ℝ) (n : ℕ) : Set (Fin k → ℝ) := by
  classical
  exact if 1 ≤ n ∧ dyadicBlockOf n ∈ M then
    ⋃ i ∈ I (dyadicBlockOf n), approxAnnulus y n (d (dyadicBlockOf n) i)
  else ∅

/-- Evaluation of `admissibleSet` on an active index. -/
theorem admissibleSet_of_mem {k : ℕ} {ι : Type*} (y : Fin k → ℝ) (M : Set ℕ)
    (I : ℕ → Finset ι) (d : ℕ → ι → Fin k → ℝ) {n : ℕ}
    (hn : 1 ≤ n) (hM : dyadicBlockOf n ∈ M) :
    admissibleSet y M I d n =
      ⋃ i ∈ I (dyadicBlockOf n), approxAnnulus y n (d (dyadicBlockOf n) i) := by
  classical
  dsimp only [admissibleSet]
  exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hn, hM⟩ h

/-- Evaluation of `admissibleSet` on an inactive index. -/
theorem admissibleSet_of_not_mem {k : ℕ} {ι : Type*} (y : Fin k → ℝ) (M : Set ℕ)
    (I : ℕ → Finset ι) (d : ℕ → ι → Fin k → ℝ) {n : ℕ}
    (h : ¬(1 ≤ n ∧ dyadicBlockOf n ∈ M)) :
    admissibleSet y M I d n = ∅ := by
  classical
  dsimp only [admissibleSet]
  exact ite_eq_right_iff.mpr fun hc ↦ absurd hc h

/-- Borel measurability of `admissibleSet`. -/
theorem measurableSet_admissibleSet {k : ℕ} {ι : Type*} (y : Fin k → ℝ) (M : Set ℕ)
    (I : ℕ → Finset ι) (d : ℕ → ι → Fin k → ℝ) (n : ℕ) :
    MeasurableSet (admissibleSet y M I d n) := by
  classical
  dsimp only [admissibleSet]; split_ifs
  · exact MeasurableSet.biUnion (Finset.countable_toSet _) fun i _ ↦
      measurableSet_approxAnnulus y n (d (dyadicBlockOf n) i)
  · exact MeasurableSet.empty

private lemma rpow_poly_mul_two_rpow_neg_le (k : ℕ) {c : ℝ} (hc : 0 < c) (r : ℕ) :
    (r + 1 : ℝ) ^ k * (2 : ℝ) ^ (-c * (r : ℝ)) ≤
      (2 : ℝ) ^ c * (((k + 1 : ℝ) / (c * Real.log 2)) ^ (k + 1)) := by
  have hcL : 0 < c * Real.log 2 := mul_pos hc (Real.log_pos (by norm_num))
  have hk1 : (0 : ℝ) < (k + 1 : ℝ) := by positivity
  let x : ℝ := c * Real.log 2 * (r + 1 : ℝ)
  have hexp_ge : (x / (k + 1 : ℝ)) ^ (k + 1) ≤ Real.exp x := by
    have hx_nn : 0 ≤ x / (k + 1 : ℝ) := div_nonneg (by dsimp [x]; positivity) hk1.le
    have h2 := pow_le_pow_left₀ hx_nn
      (show x / (k + 1 : ℝ) ≤ Real.exp (x / (k + 1 : ℝ)) by
        linarith [Real.add_one_le_exp (x / (k + 1 : ℝ))]) (k + 1)
    rw [← Real.exp_nat_mul] at h2; push_cast at h2; rwa [mul_div_cancel₀ _ hk1.ne'] at h2
  have h2_eq : (2 : ℝ) ^ (-c * (r : ℝ)) = (2 : ℝ) ^ c * (Real.exp x)⁻¹ := by
    rw [Real.rpow_def_of_pos two_pos, Real.rpow_def_of_pos two_pos, ← Real.exp_neg, ← Real.exp_add]
    congr 1; dsimp only [x]; ring
  have hinv_le : (Real.exp x)⁻¹ ≤ ((k + 1 : ℝ) / (c * Real.log 2)) ^ (k + 1) *
      ((r + 1 : ℝ) ^ (k + 1))⁻¹ := by
    refine (inv_anti₀ (pow_pos (div_pos (by dsimp [x]; positivity) hk1) _) hexp_ge).trans_eq ?_
    dsimp only [x]; rw [← inv_pow, ← inv_pow, ← mul_pow]; congr 1
    field_simp [hcL.ne', hk1.ne', (by positivity : (r + 1 : ℝ) ≠ 0)]
  rw [h2_eq]
  calc (r + 1 : ℝ) ^ k * ((2 : ℝ) ^ c * (Real.exp x)⁻¹)
      ≤ (r + 1 : ℝ) ^ k * ((2 : ℝ) ^ c *
          (((k + 1 : ℝ) / (c * Real.log 2)) ^ (k + 1) * ((r + 1 : ℝ) ^ (k + 1))⁻¹)) := by gcongr
    _ = (2 : ℝ) ^ c * (((k + 1 : ℝ) / (c * Real.log 2)) ^ (k + 1)) * (r + 1 : ℝ)⁻¹ := by
        rw [pow_succ]; field_simp [(by positivity : (r + 1 : ℝ) ≠ 0)]; ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity)
        (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) r]))

/-- Side lengths of a multiplicative dyadic box of volume $V$ indexed by
$\mathbf{i} \in \mathbb{Z}^{k-1}$: $d_l = 2^{-i_l}$ for $l < k - 1$ and
$d_{k-1} = V \prod_{l < k-1} 2^{i_l}$. -/
@[expose] noncomputable def dyadicBoxSide (k : ℕ) (V : ℝ) (i : Fin (k - 1) → ℤ) (j : Fin k) : ℝ :=
  if h : j.1 < k - 1 then (2 : ℝ) ^ (-i ⟨j.1, h⟩) else V * ∏ l : Fin (k - 1), (2 : ℝ) ^ (i l)

/-- Coordinate formula for `dyadicBoxSide` on the first $k - 1$ coordinates. -/
theorem dyadicBoxSide_of_lt {k : ℕ} (V : ℝ) (i : Fin (k - 1) → ℤ) {j : Fin k} (hj : j.1 < k - 1) :
    dyadicBoxSide k V i j = (2 : ℝ) ^ (-i ⟨j.1, hj⟩) := by
  simp [dyadicBoxSide, hj]

/-- Coordinate formula for `dyadicBoxSide` on the final coordinate. -/
theorem dyadicBoxSide_of_not_lt {k : ℕ} (V : ℝ) (i : Fin (k - 1) → ℤ) {j : Fin k}
    (hj : ¬j.1 < k - 1) :
    dyadicBoxSide k V i j = V * ∏ l : Fin (k - 1), (2 : ℝ) ^ (i l) := by
  simp [dyadicBoxSide, hj]

/-- The product of the side lengths `dyadicBoxSide k V i j` equals $V$ for all $k \ge 2$. -/
theorem prod_dyadicBoxSide {k : ℕ} (hk : 2 ≤ k) (V : ℝ) (i : Fin (k - 1) → ℤ) :
    ∏ j : Fin k, dyadicBoxSide k V i j = V := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  let i₀ : Fin m → ℤ := i
  change ∏ j : Fin (m + 1), dyadicBoxSide (m + 1) V i₀ j = V
  have hcs : ∀ l ∈ (Finset.univ : Finset (Fin m)),
      dyadicBoxSide (m + 1) V i₀ l.castSucc = (2 : ℝ) ^ (-i₀ l) := fun l _ ↦ by
    simp [dyadicBoxSide, l.isLt]
  have hlast : dyadicBoxSide (m + 1) V i₀ (Fin.last m) = V * ∏ l : Fin m, (2 : ℝ) ^ (i₀ l) := by
    simp [dyadicBoxSide, Fin.last]
  rw [Fin.prod_univ_castSucc, Finset.prod_congr rfl hcs, hlast, ← mul_assoc, mul_comm _ V,
    mul_assoc, ← Finset.prod_mul_distrib, Finset.prod_eq_one fun l _ ↦ by
      rw [zpow_neg, inv_mul_cancel₀ (zpow_ne_zero _ two_ne_zero)], mul_one]

private lemma min_le_rpow_quarter_three_quarters {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min a b ≤ a ^ (1 / 4 : ℝ) * b ^ (3 / 4 : ℝ) := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [Real.zero_rpow (by norm_num), zero_mul, min_eq_left hb]
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · rw [Real.zero_rpow (by norm_num), mul_zero, min_eq_right ha]
    · rcases le_total a b with h | h
      · rw [min_eq_left h]
        calc a = a ^ ((1 / 4 : ℝ) + (3 / 4 : ℝ)) := by norm_num
          _ = a ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ) := Real.rpow_add ha_pos _ _
          _ ≤ a ^ (1 / 4 : ℝ) * b ^ (3 / 4 : ℝ) := by gcongr
      · rw [min_eq_right h]
        calc b = b ^ ((1 / 4 : ℝ) + (3 / 4 : ℝ)) := by norm_num
          _ = b ^ (1 / 4 : ℝ) * b ^ (3 / 4 : ℝ) := Real.rpow_add hb_pos _ _
          _ ≤ a ^ (1 / 4 : ℝ) * b ^ (3 / 4 : ℝ) := by gcongr

private lemma sum_Icc_geom_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (M : ℕ) :
    ∑ m ∈ Finset.Icc (1 : ℕ) M, r ^ m ≤ r / (1 - r) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hexact : ∑ m ∈ Finset.Icc (1 : ℕ) M, r ^ m = (r - r ^ (M + 1)) / (1 - r) := by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos M), ih]; field_simp [h1r.ne']; rw [pow_succ']; ring
  rw [hexact, div_le_div_iff_of_pos_right h1r]; linarith [pow_nonneg hr0 (M + 1)]

private lemma sum_Ioc_sub_rpow_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (r R : ℕ) :
    ∑ s ∈ Finset.Ioc r R, q ^ (s - r) ≤ q / (1 - q) := by
  have hbij : ∑ s ∈ Finset.Ioc r R, q ^ (s - r) = ∑ m ∈ Finset.Icc (1 : ℕ) (R - r), q ^ m :=
    Finset.sum_bij (fun s _ ↦ s - r)
      (fun _ hs ↦ Finset.mem_Icc.mpr (by simp only [Finset.mem_Ioc] at hs; omega))
      (fun _ h₁ _ h₂ _ ↦ by simp only [Finset.mem_Ioc] at h₁ h₂; omega)
      (fun m hm ↦ ⟨m + r, Finset.mem_Ioc.mpr (by simp only [Finset.mem_Icc] at hm; omega),
        by omega⟩) (fun _ _ ↦ rfl)
  exact hbij.trans_le (sum_Icc_geom_le hq0 hq1 (R - r))

/-- **Asymmetric multiplicative box overlap sum (`V₁^(1/4) V₂^(3/4)` bound)**: for $k \ge 2$,
$V_1, V_2 \ge 0$, any finite index set $I_2 \subset \mathbb{Z}^{k-1}$, and any
$\mathbf{i} \in \mathbb{Z}^{k-1}$,
$\sum_{\mathbf{i}' \in I_2} \prod_{j=0}^{k-1} \min(d_j(V_1, \mathbf{i}), d_j(V_2, \mathbf{i}'))
\le 13^{k-1} V_1^{1/4} V_2^{3/4}$. -/
theorem sum_prod_min_dyadic_rpow_le {k : ℕ} (hk : 2 ≤ k) {V₁ V₂ : ℝ}
    (hV₁ : 0 ≤ V₁) (hV₂ : 0 ≤ V₂)
    (I₂ : Finset (Fin (k - 1) → ℤ)) (i : Fin (k - 1) → ℤ) :
    ∑ i' ∈ I₂, ∏ j : Fin k, min (dyadicBoxSide k V₁ i j) (dyadicBoxSide k V₂ i' j) ≤
      (13 : ℝ) ^ (k - 1) * V₁ ^ (1 / 4 : ℝ) * V₂ ^ (3 / 4 : ℝ) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  change ∑ i' ∈ (I₂ : Finset (Fin m → ℤ)),
      ∏ j : Fin (m + 1), min (dyadicBoxSide (m + 1) V₁ i j) (dyadicBoxSide (m + 1) V₂ i' j) ≤
    (13 : ℝ) ^ m * V₁ ^ (1 / 4 : ℝ) * V₂ ^ (3 / 4 : ℝ)
  let I₂' : Finset (Fin m → ℤ) := I₂; let i₀ : Fin m → ℤ := i
  let w : ℤ → ℝ := fun z ↦ (2 : ℝ) ^ (-((|z| : ℤ) : ℝ) / 4)
  have hw_nn : ∀ z : ℤ, 0 ≤ w z := fun _ ↦ Real.rpow_nonneg two_pos.le _
  have hprod_rpow : ∀ (n : ℕ) (f : Fin n → ℝ) (c : ℝ),
      (∀ l, 0 ≤ f l) → (∏ l : Fin n, f l) ^ c = ∏ l : Fin n, (f l) ^ c := fun n ↦ by
    induction n with
    | zero => intro _ _ _; simp
    | succ n ih =>
      intro f c hf; rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc,
        Real.mul_rpow (Finset.prod_nonneg fun l _ ↦ hf _) (hf _), ih _ c fun l ↦ hf _]
  have hterm : ∀ i' : Fin m → ℤ,
      ∏ j : Fin (m + 1), min (dyadicBoxSide (m + 1) V₁ i₀ j) (dyadicBoxSide (m + 1) V₂ i' j) ≤
        V₁ ^ (1 / 4 : ℝ) * V₂ ^ (3 / 4 : ℝ) * ∏ l : Fin m, w (i' l - i₀ l) := fun i' ↦ by
    rw [Fin.prod_univ_castSucc]
    have hlast_le : min (dyadicBoxSide (m + 1) V₁ i₀ (Fin.last m))
          (dyadicBoxSide (m + 1) V₂ i' (Fin.last m)) ≤
        V₁ ^ (1 / 4 : ℝ) * V₂ ^ (3 / 4 : ℝ) *
          ∏ l : Fin m, (2 : ℝ) ^ ((1 / 4 : ℝ) * (i₀ l : ℝ) + (3 / 4 : ℝ) * (i' l : ℝ)) := by
      simp only [dyadicBoxSide, Fin.last, lt_self_iff_false, ↓reduceDIte, Nat.add_sub_cancel]
      have hp1 : 0 ≤ ∏ l : Fin m, (2 : ℝ) ^ (i₀ l) := Finset.prod_nonneg fun _ _ ↦ by positivity
      have hp2 : 0 ≤ ∏ l : Fin m, (2 : ℝ) ^ (i' l) := Finset.prod_nonneg fun _ _ ↦ by positivity
      have hmin := min_le_rpow_quarter_three_quarters (mul_nonneg hV₁ hp1) (mul_nonneg hV₂ hp2)
      rw [Real.mul_rpow hV₁ hp1, Real.mul_rpow hV₂ hp2,
        hprod_rpow m _ _ (fun _ ↦ by positivity), hprod_rpow m _ _ (fun _ ↦ by positivity)] at hmin
      refine hmin.trans_eq ?_
      have hpeq : (∏ l : Fin m, ((2 : ℝ) ^ (i₀ l)) ^ (1 / 4 : ℝ)) *
            (∏ l : Fin m, ((2 : ℝ) ^ (i' l)) ^ (3 / 4 : ℝ)) =
          ∏ l : Fin m, (2 : ℝ) ^ ((1 / 4 : ℝ) * (i₀ l : ℝ) + (3 / 4 : ℝ) * (i' l : ℝ)) := by
        rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun l _ ↦ ?_
        rw [← Real.rpow_intCast, ← Real.rpow_intCast, ← Real.rpow_mul two_pos.le,
          ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos]; congr 1; ring
      rw [← hpeq]; ring
    have hcs_eq : ∀ l : Fin m,
        min (dyadicBoxSide (m + 1) V₁ i₀ l.castSucc) (dyadicBoxSide (m + 1) V₂ i' l.castSucc) =
          (2 : ℝ) ^ (-max (i₀ l : ℝ) (i' l : ℝ)) := fun l ↦ by
      simp only [dyadicBoxSide, Fin.val_castSucc, Nat.add_sub_cancel, l.isLt, ↓reduceDIte, Fin.eta]
      rcases le_total (i₀ l) (i' l) with h | h
      · rw [min_eq_right (zpow_le_zpow_right₀ (one_le_two : (1 : ℝ) ≤ 2) (neg_le_neg h)),
          max_eq_right (Int.cast_le.mpr h), ← Real.rpow_intCast]; simp
      · rw [min_eq_left (zpow_le_zpow_right₀ (one_le_two : (1 : ℝ) ≤ 2) (neg_le_neg h)),
          max_eq_left (Int.cast_le.mpr h), ← Real.rpow_intCast]; simp
    rw [Finset.prod_congr rfl fun l _ ↦ hcs_eq l]
    calc _ ≤ (∏ l : Fin m, (2 : ℝ) ^ (-max (i₀ l : ℝ) (i' l : ℝ))) *
            (V₁ ^ (1 / 4 : ℝ) * V₂ ^ (3 / 4 : ℝ) *
              ∏ l : Fin m, (2 : ℝ) ^ ((1 / 4 : ℝ) * (i₀ l : ℝ) + (3 / 4 : ℝ) * (i' l : ℝ))) :=
          mul_le_mul_of_nonneg_left hlast_le (Finset.prod_nonneg fun _ _ ↦ by positivity)
      _ = V₁ ^ (1 / 4 : ℝ) * V₂ ^ (3 / 4 : ℝ) * ∏ l : Fin m, (2 : ℝ) ^
            (-max (i₀ l : ℝ) (i' l : ℝ) +
              (1 / 4 : ℝ) * (i₀ l : ℝ) + (3 / 4 : ℝ) * (i' l : ℝ)) := by
          rw [mul_comm _ (V₁ ^ _ * _ * _), mul_assoc, ← Finset.prod_mul_distrib]
          congr 1; exact Finset.prod_congr rfl fun _ _ ↦ by
            rw [← Real.rpow_add two_pos]; congr 1; ring
      _ ≤ V₁ ^ (1 / 4 : ℝ) * V₂ ^ (3 / 4 : ℝ) * ∏ l : Fin m, w (i' l - i₀ l) := by
          refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
            (fun _ _ ↦ Real.rpow_nonneg two_pos.le _)
            fun l _ ↦ Real.rpow_le_rpow_of_exponent_le one_le_two ?_) (by positivity)
          rw [Int.cast_abs, Int.cast_sub]
          rcases le_total (i₀ l : ℝ) (i' l : ℝ) with h | h
          · rw [max_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; linarith
          · rw [max_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; linarith
  let M : ℕ := I₂'.sup (fun i' ↦ Finset.univ.sup (fun l : Fin m ↦ (i' l - i₀ l).natAbs))
  let box := Fintype.piFinset (fun _ : Fin m ↦ Finset.Icc (-(M : ℤ)) (M : ℤ))
  have hsum_box : ∑ i' ∈ I₂', (∏ l : Fin m, w (i' l - i₀ l)) ≤
      ∑ Δ ∈ box, (∏ l : Fin m, w (Δ l)) := by
    let φ : (Fin m → ℤ) → (Fin m → ℤ) := fun i' l ↦ i' l - i₀ l
    rw [← Finset.sum_image (s := I₂') (f := fun Δ ↦ ∏ l : Fin m, w (Δ l)) (g := φ)
      (fun _ _ _ _ h ↦ funext fun l ↦ sub_left_inj.mp (congrFun h l))]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_
      (fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ hw_nn _)
    intro Δ hΔ; obtain ⟨i', hi', rfl⟩ := Finset.mem_image.mp hΔ
    rw [Fintype.mem_piFinset]; intro l; rw [Finset.mem_Icc]
    have : (i' l - i₀ l).natAbs ≤ M :=
      (Finset.le_sup (f := fun l' : Fin m ↦ (i' l' - i₀ l').natAbs) (Finset.mem_univ l)).trans
        (Finset.le_sup (f := fun i'' ↦ Finset.univ.sup (fun l' : Fin m ↦ (i'' l' - i₀ l').natAbs))
          hi')
    dsimp only [φ]; omega
  have hw_1d : ∑ z ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), w z ≤ 13 := by
    let posS := (Finset.Icc (1 : ℕ) M).image (fun a : ℕ ↦ (a : ℤ))
    let negS := (Finset.Icc (1 : ℕ) M).image (fun a : ℕ ↦ -(a : ℤ))
    have hsub : Finset.Icc (-(M : ℤ)) (M : ℤ) ⊆ {0} ∪ (posS ∪ negS) := fun z hz ↦ by
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton, posS, negS,
        Finset.mem_image] at hz ⊢
      rcases lt_trichotomy z 0 with _ | rfl | _
      · exact Or.inr (Or.inr ⟨z.natAbs, ⟨by omega, by omega⟩, by omega⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨z.natAbs, ⟨by omega, by omega⟩, by omega⟩)
    let r : ℝ := (2 : ℝ) ^ (-(1 / 4 : ℝ))
    have hr_le : r ≤ 17 / 20 := by
      have h1 := Real.rpow_le_rpow (by positivity)
        (by norm_num : (2 : ℝ) ^ (-1 : ℝ) ≤ (17 / 20 : ℝ) ^ 4) (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_mul two_pos.le, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h1
      norm_num at h1; exact h1
    have hgeom : ∑ a ∈ Finset.Icc (1 : ℕ) M, r ^ a ≤ 17 / 3 :=
      (sum_Icc_geom_le (Real.rpow_nonneg two_pos.le _) (hr_le.trans_lt (by norm_num)) M).trans
        (by rw [div_le_iff₀ (by linarith)]; linarith)
    have hpos : ∑ a ∈ Finset.Icc (1 : ℕ) M, w (a : ℤ) ≤ 17 / 3 :=
      (Finset.sum_congr rfl fun a _ ↦ by
        dsimp only [w, r]; rw [abs_of_nonneg (Nat.cast_nonneg a), Int.cast_natCast,
          ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; congr 1; ring).trans_le hgeom
    have hneg : ∑ a ∈ Finset.Icc (1 : ℕ) M, w (-(a : ℤ)) ≤ 17 / 3 :=
      (Finset.sum_congr rfl fun a _ ↦ by
        dsimp only [w, r]; rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg a), Int.cast_natCast,
          ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; congr 1; ring).trans_le hgeom
    have hsum_union_le : ∀ s t : Finset ℤ,
        ∑ z ∈ s ∪ t, w z ≤ (∑ z ∈ s, w z) + ∑ z ∈ t, w z := fun s t ↦ by
      linarith [Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := w),
        Finset.sum_nonneg (s := s ∩ t) (f := w) fun z _ ↦ hw_nn z]
    have hu1 := (Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ ↦ hw_nn z).trans
      ((hsum_union_le {0} (posS ∪ negS)).trans (add_le_add le_rfl (hsum_union_le posS negS)))
    have hw0 : ∑ z ∈ ({0} : Finset ℤ), w z = 1 := by simp [w]
    have hp : ∑ z ∈ posS, w z ≤ 17 / 3 :=
      (Finset.sum_image_le_of_nonneg (g := fun a : ℕ ↦ (a : ℤ)) fun a _ ↦ hw_nn _).trans hpos
    have hn : ∑ z ∈ negS, w z ≤ 17 / 3 :=
      (Finset.sum_image_le_of_nonneg (g := fun a : ℕ ↦ -(a : ℤ)) fun a _ ↦ hw_nn _).trans hneg
    linarith
  calc ∑ i' ∈ I₂', ∏ j : Fin (m + 1),
        min (dyadicBoxSide (m + 1) V₁ i₀ j) (dyadicBoxSide (m + 1) V₂ i' j)
      ≤ V₁ ^ (1 / 4 : ℝ) * V₂ ^ (3 / 4 : ℝ) * ∑ i' ∈ I₂', ∏ l : Fin m, w (i' l - i₀ l) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i' _ ↦ hterm i'
    _ ≤ V₁ ^ (1 / 4 : ℝ) * V₂ ^ (3 / 4 : ℝ) *
          (∑ z ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), w z) ^ m := by
        rw [Finset.sum_pow']; exact mul_le_mul_of_nonneg_left hsum_box (by positivity)
    _ ≤ V₁ ^ (1 / 4 : ℝ) * V₂ ^ (3 / 4 : ℝ) * (13 : ℝ) ^ m :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ hw_nn _) hw_1d m)
          (by positivity)
    _ = (13 : ℝ) ^ m * V₁ ^ (1 / 4 : ℝ) * V₂ ^ (3 / 4 : ℝ) := by ring

private lemma sum_offdiag_Icc_symm (R : ℕ) (Φ : ℕ → ℕ → ℝ) (hsymm : ∀ r s, Φ s r = Φ r s) :
    ∑ r ∈ Finset.Icc (1 : ℕ) R, ∑ s ∈ (Finset.Icc (1 : ℕ) R).erase r, Φ r s =
      2 * ∑ r ∈ Finset.Icc (1 : ℕ) R, ∑ s ∈ Finset.Ioc r R, Φ r s := by
  have hswap : (∑ r ∈ Finset.Icc (1 : ℕ) R, ∑ s ∈ Finset.Ico (1 : ℕ) r, Φ r s) =
      ∑ r ∈ Finset.Icc (1 : ℕ) R, ∑ s ∈ Finset.Ioc r R, Φ r s := by
    simp_rw [Finset.sum_sigma']
    exact Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩)
      (fun ⟨_, _⟩ hp ↦ by simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ico,
        Finset.mem_Ioc] at hp ⊢; omega)
      (fun _ _ _ _ h ↦ Sigma.ext (congrArg Sigma.snd h) (heq_of_eq (congrArg Sigma.fst h)))
      (fun ⟨b, a⟩ hq ↦ by
        rcases Finset.mem_sigma.mp hq with ⟨h1, h2⟩
        simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2
        refine ⟨⟨a, b⟩, ?_, rfl⟩
        simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ico]; omega)
      (fun p _ ↦ (hsymm p.1 p.2).symm)
  calc ∑ r ∈ Finset.Icc (1 : ℕ) R, ∑ s ∈ (Finset.Icc (1 : ℕ) R).erase r, Φ r s
      = ∑ r ∈ Finset.Icc (1 : ℕ) R,
          ((∑ s ∈ Finset.Ico (1 : ℕ) r, Φ r s) + ∑ s ∈ Finset.Ioc r R, Φ r s) :=
        Finset.sum_congr rfl fun r hr ↦ by
          rw [show (Finset.Icc (1 : ℕ) R).erase r = Finset.Ico (1 : ℕ) r ∪ Finset.Ioc r R by
              ext s; simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_union,
                Finset.mem_Ico, Finset.mem_Ioc] at hr ⊢; omega,
            Finset.sum_union (Finset.disjoint_left.mpr fun s h1 h2 ↦ by
              simp only [Finset.mem_Ico, Finset.mem_Ioc] at h1 h2; omega)]
    _ = 2 * ∑ r ∈ Finset.Icc (1 : ℕ) R, ∑ s ∈ Finset.Ioc r R, Φ r s := by
        rw [Finset.sum_add_distrib, hswap]; ring

/-! ### Lebesgue quasi-independence (Theorem 2.8) -/

private structure AdmissibleSys (k : ℕ) (ι : Type*) where
  y : Fin k → ℝ
  τ : ℝ
  c₀ : ℝ
  hc₀ : 0 < c₀
  p : ℕ → ℝ
  M : Set ℕ
  hM : ∀ r ∈ M, 1 ≤ r ∧ 0 < p r
  I : ℕ → Finset ι
  d : ℕ → ι → Fin k → ℝ
  hd_bounds : ∀ r ∈ M, ∀ i ∈ I r, ∀ j : Fin k,
    c₀ * (2 : ℝ) ^ (-(1 + (1 + τ) / (k : ℝ)) * (r : ℝ)) ≤ d r i j ∧
      d r i j ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(r : ℤ))
  hd_prod : ∀ r ∈ M, ∀ i ∈ I r, ∏ j : Fin k, d r i j = p r / (2 : ℝ) ^ (k * r)
  hd_disj : ∀ r ∈ M, ∀ n ∈ Finset.Ico (2 ^ (r - 1) : ℕ) (2 ^ r),
    (I r : Set ι).PairwiseDisjoint (fun i ↦ approxAnnulus y n (d r i))

private noncomputable def sysBlockMass {k : ℕ} {ι : Type*} (S : AdmissibleSys k ι) (r : ℕ) : ℝ := by
  classical exact if r ∈ S.M then ((S.I r).card : ℝ) * (S.p r / (2 : ℝ) ^ (k * r)) else 0

private lemma sysBlockMass_nonneg {k : ℕ} {ι : Type*} (S : AdmissibleSys k ι) (r : ℕ) :
    0 ≤ sysBlockMass S r := by
  classical
  dsimp only [sysBlockMass]; split_ifs with hr
  · have := (S.hM r hr).2; positivity
  · exact le_rfl

private noncomputable def sysUnivSum {k : ℕ} {ι : Type*} (S : AdmissibleSys k ι)
    (r s m n : ℕ) : ℝ := by
  classical
  exact if r ∈ S.M ∧ s ∈ S.M then
    ∑ i ∈ S.I r, ∑ i' ∈ S.I s,
      ∏ j ∈ Finset.univ, 2 * (Nat.gcd m n : ℝ) * min (S.d r i j) (S.d s i' j)
  else 0

private noncomputable def sysMidSum {k : ℕ} {ι : Type*} (S : AdmissibleSys k ι)
    (r s m n : ℕ) : ℝ := by
  classical
  exact if r ∈ S.M ∧ s ∈ S.M then
    ∑ T ∈ (Finset.univ.erase (∅ : Finset (Fin k))).erase Finset.univ,
      ∑ i ∈ S.I r, ∑ i' ∈ S.I s,
        (∏ j ∈ T, 2 * (Nat.gcd m n : ℝ) * min (S.d r i j) (S.d s i' j)) *
          (∏ j ∈ Finset.univ \ T, ((m : ℝ) * S.d r i j) * ((n : ℝ) * S.d s i' j))
  else 0

private lemma sys_hd_pos {k : ℕ} {ι : Type*} (S : AdmissibleSys k ι) {r : ℕ} (hr : r ∈ S.M)
    {i : ι} (hi : i ∈ S.I r) (j : Fin k) : 0 < S.d r i j :=
  lt_of_lt_of_le (by have := S.hc₀; positivity) (S.hd_bounds r hr i hi j).1

private lemma sys_hd_half {k : ℕ} {ι : Type*} (S : AdmissibleSys k ι) {r : ℕ} (hr : r ∈ S.M)
    {i : ι} (hi : i ∈ S.I r) {q : ℕ} (hq : q ∈ Finset.Ico (2 ^ (r - 1) : ℕ) (2 ^ r)) (j : Fin k) :
    (q : ℝ) * S.d r i j ≤ 1 / 2 := by
  have hq_le : (q : ℝ) ≤ (2 : ℝ) ^ r := by exact_mod_cast (Finset.mem_Ico.mp hq).2.le
  exact (mul_le_mul hq_le (S.hd_bounds r hr i hi j).2
    (sys_hd_pos S hr hi j).le (by positivity)).trans_eq
    (by rw [zpow_neg, zpow_natCast]; field_simp [(by positivity : (2 : ℝ) ^ r ≠ 0)])

private lemma sys_measure_eq {k : ℕ} {ι : Type*} (S : AdmissibleSys k ι) {r n : ℕ} (hr : 1 ≤ r)
    (hn : n ∈ Finset.Ico (2 ^ (r - 1) : ℕ) (2 ^ r)) :
    (unitCubeLebesgue k).real (admissibleSet S.y S.M S.I S.d n) =
      (n : ℝ) ^ k * sysBlockMass S r := by
  classical
  have hn1 : 1 ≤ n := le_trans Nat.one_le_two_pow (Finset.mem_Ico.mp hn).1
  dsimp only [admissibleSet, sysBlockMass]; rw [dyadicBlockOf_eq_of_mem_Ico hr hn]
  by_cases hrM : r ∈ S.M
  · simp only [hn1, hrM, and_self, ↓reduceIte]
    have hterm : ∀ i ∈ S.I r, unitCubeLebesgue k (approxAnnulus S.y n (S.d r i)) =
        ENNReal.ofReal ((n : ℝ) ^ k * (S.p r / (2 : ℝ) ^ (k * r))) := fun i hi ↦ by
      rw [unitCubeLebesgue_approxAnnulus S.y hn1 (sys_hd_pos S hrM hi) (sys_hd_half S hrM hi hn)]
      congr 1
      simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [S.hd_prod r hrM i hi]
    rw [Measure.real, measure_biUnion_finset (S.hd_disj r hrM n hn)
        (fun i _ ↦ measurableSet_approxAnnulus S.y n (S.d r i)),
      Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.toReal_ofReal (by have := (S.hM r hrM).2; positivity)]; ring
  · simp [hrM]

private lemma sys_prod_sum_eq {k : ℕ} {ι : Type*} (S : AdmissibleSys k ι) {r s m n : ℕ}
    (hr : 1 ≤ r) (hs : 1 ≤ s) (hm : m ∈ Finset.Ico (2 ^ (r - 1) : ℕ) (2 ^ r))
    (hn : n ∈ Finset.Ico (2 ^ (s - 1) : ℕ) (2 ^ s)) (hrM : r ∈ S.M) (hsM : s ∈ S.M) :
    (∑ i ∈ S.I r, ∑ i' ∈ S.I s, ∏ j : Fin k, ((m : ℝ) * S.d r i j) * ((n : ℝ) * S.d s i' j)) =
      (unitCubeLebesgue k).real (admissibleSet S.y S.M S.I S.d m) *
        (unitCubeLebesgue k).real (admissibleSet S.y S.M S.I S.d n) := by
  classical
  rw [sys_measure_eq S hr hm, sys_measure_eq S hs hn]
  dsimp only [sysBlockMass]; simp only [hrM, hsM, ↓reduceIte]
  rw [Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun i' hi' ↦ by
    simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [S.hd_prod r hrM i hi, S.hd_prod s hsM i' hi']]
  simp only [Finset.sum_const, nsmul_eq_mul]; ring

private lemma sys_inter_measure_le {k : ℕ} {ι : Type*} (S : AdmissibleSys k ι) (hk : 1 ≤ k)
    {r s m n : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hm : m ∈ Finset.Ico (2 ^ (r - 1) : ℕ) (2 ^ r))
    (hn : n ∈ Finset.Ico (2 ^ (s - 1) : ℕ) (2 ^ s)) :
    (unitCubeLebesgue k).real (admissibleSet S.y S.M S.I S.d m ∩ admissibleSet S.y S.M S.I S.d n) ≤
      (unitCubeLebesgue k).real (admissibleSet S.y S.M S.I S.d m) *
        (unitCubeLebesgue k).real (admissibleSet S.y S.M S.I S.d n) +
        (sysUnivSum S r s m n + sysMidSum S r s m n) := by
  classical
  let μ := unitCubeLebesgue k
  have hm1 : 1 ≤ m := le_trans Nat.one_le_two_pow (Finset.mem_Ico.mp hm).1
  have hn1 : 1 ≤ n := le_trans Nat.one_le_two_pow (Finset.mem_Ico.mp hn).1
  dsimp only [sysUnivSum, sysMidSum]
  by_cases hM_rs : r ∈ S.M ∧ s ∈ S.M
  · simp only [hM_rs, and_self, ↓reduceIte]
    have hAm : admissibleSet S.y S.M S.I S.d m = ⋃ i ∈ S.I r, approxAnnulus S.y m (S.d r i) := by
      dsimp only [admissibleSet]
      simp only [dyadicBlockOf_eq_of_mem_Ico hr hm, hm1, hM_rs.1, and_self, ↓reduceIte]
    have hAn : admissibleSet S.y S.M S.I S.d n = ⋃ i' ∈ S.I s, approxAnnulus S.y n (S.d s i') := by
      dsimp only [admissibleSet]
      simp only [dyadicBlockOf_eq_of_mem_Ico hs hn, hn1, hM_rs.2, and_self, ↓reduceIte]
    have hsub_add : μ.real (admissibleSet S.y S.M S.I S.d m ∩ admissibleSet S.y S.M S.I S.d n) ≤
        ∑ i ∈ S.I r, ∑ i' ∈ S.I s,
          μ.real (approxAnnulus S.y m (S.d r i) ∩ approxAnnulus S.y n (S.d s i')) := by
      have hinter_eq : admissibleSet S.y S.M S.I S.d m ∩ admissibleSet S.y S.M S.I S.d n =
          ⋃ i ∈ S.I r, ⋃ i' ∈ S.I s,
            (approxAnnulus S.y m (S.d r i) ∩ approxAnnulus S.y n (S.d s i')) := by
        rw [hAm, hAn]; ext x; simp only [Set.mem_inter_iff, Set.mem_iUnion, exists_prop]
        exact ⟨fun ⟨⟨i, hi, h1⟩, ⟨i', hi', h2⟩⟩ ↦ ⟨i, hi, i', hi', h1, h2⟩,
          fun ⟨i, hi, i', hi', h1, h2⟩ ↦ ⟨⟨i, hi, h1⟩, ⟨i', hi', h2⟩⟩⟩
      rw [hinter_eq, Measure.real]
      refine (ENNReal.toReal_mono
        (ENNReal.sum_ne_top.mpr fun _ _ ↦ ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top μ _)
        ((measure_biUnion_finset_le (μ := μ) (S.I r) _).trans
          (Finset.sum_le_sum fun i _ ↦ measure_biUnion_finset_le (μ := μ) (S.I s) _))).trans_eq ?_
      rw [ENNReal.toReal_sum fun _ _ ↦ ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top μ _]
      exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_sum fun _ _ ↦ measure_ne_top μ _
    have hpair_le : ∀ i ∈ S.I r, ∀ i' ∈ S.I s,
        μ.real (approxAnnulus S.y m (S.d r i) ∩ approxAnnulus S.y n (S.d s i')) ≤
          (∏ j : Fin k, ((m : ℝ) * S.d r i j) * ((n : ℝ) * S.d s i' j)) +
            ∑ T ∈ Finset.univ.erase (∅ : Finset (Fin k)),
              (∏ j ∈ T, 2 * (Nat.gcd m n : ℝ) * min (S.d r i j) (S.d s i' j)) *
                (∏ j ∈ Finset.univ \ T, ((m : ℝ) * S.d r i j) * ((n : ℝ) * S.d s i' j)) :=
      fun i hi i' hi' ↦ by
      rw [Measure.real]
      have htoR : (μ (approxAnnulus S.y m (S.d r i) ∩ approxAnnulus S.y n (S.d s i'))).toReal ≤
          ∏ j : Fin k, (2 * (Nat.gcd m n : ℝ) * min (S.d r i j) (S.d s i' j) +
            ((m : ℝ) * S.d r i j) * ((n : ℝ) * S.d s i' j)) :=
        (ENNReal.toReal_mono ENNReal.ofReal_ne_top (unitCubeLebesgue_approxAnnulus_inter_le S.y hm1
          hn1 (sys_hd_pos S hM_rs.1 hi) (sys_hd_half S hM_rs.1 hi hm) (sys_hd_pos S hM_rs.2 hi')
          (sys_hd_half S hM_rs.2 hi' hn))).trans_eq
          (by simp_rw [add_comm (((m : ℝ) * S.d r i _) * ((n : ℝ) * S.d s i' _))]
              exact ENNReal.toReal_ofReal (Finset.prod_nonneg fun j _ ↦ by
                have := sys_hd_pos S hM_rs.1 hi j; have := sys_hd_pos S hM_rs.2 hi' j; positivity))
      rw [Finset.prod_add] at htoR
      simpa using htoR.trans_eq (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ∅)).symm
    have hmem : (Finset.univ : Finset (Fin k)) ∈ Finset.univ.erase (∅ : Finset (Fin k)) :=
      Finset.mem_erase.mpr ⟨Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩ |>.ne_empty, Finset.mem_univ _⟩
    calc μ.real (admissibleSet S.y S.M S.I S.d m ∩ admissibleSet S.y S.M S.I S.d n)
        ≤ ∑ i ∈ S.I r, ∑ i' ∈ S.I s,
            ((∏ j : Fin k, ((m : ℝ) * S.d r i j) * ((n : ℝ) * S.d s i' j)) +
              ∑ T ∈ Finset.univ.erase (∅ : Finset (Fin k)),
                (∏ j ∈ T, 2 * (Nat.gcd m n : ℝ) * min (S.d r i j) (S.d s i' j)) *
                  (∏ j ∈ Finset.univ \ T, ((m : ℝ) * S.d r i j) * ((n : ℝ) * S.d s i' j))) :=
          hsub_add.trans
            (Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun i' hi' ↦ hpair_le i hi i' hi')
      _ = μ.real (admissibleSet S.y S.M S.I S.d m) * μ.real (admissibleSet S.y S.M S.I S.d n) +
            ∑ T ∈ Finset.univ.erase (∅ : Finset (Fin k)),
              ∑ i ∈ S.I r, ∑ i' ∈ S.I s,
                (∏ j ∈ T, 2 * (Nat.gcd m n : ℝ) * min (S.d r i j) (S.d s i' j)) *
                  (∏ j ∈ Finset.univ \ T, ((m : ℝ) * S.d r i j) * ((n : ℝ) * S.d s i' j)) := by
          simp_rw [Finset.sum_add_distrib]; rw [sys_prod_sum_eq S hr hs hm hn hM_rs.1 hM_rs.2]
          congr 1; simp_rw [Finset.sum_comm (s := S.I s)]
          exact Finset.sum_comm (s := S.I r)
      _ = _ := by
          rw [← Finset.add_sum_erase _ _ hmem]
          simp only [Finset.sdiff_self, Finset.prod_empty, mul_one]; rfl
  · simp only [hM_rs, ↓reduceIte]
    by_cases hrM : r ∈ S.M
    · have hsM : s ∉ S.M := fun h ↦ hM_rs ⟨hrM, h⟩
      simp [admissibleSet, dyadicBlockOf_eq_of_mem_Ico hs hn, hsM]
    · simp [admissibleSet, dyadicBlockOf_eq_of_mem_Ico hr hm, hrM]

private lemma sys_block_energy_ge_part {k : ℕ} {ι : Type*} (S : AdmissibleSys k ι)
    {r : ℕ} (hr1 : 1 ≤ r) (N : ℕ) :
    let B := Finset.Ico (2 ^ (r - 1) : ℕ) (2 ^ r) ∩ Finset.Icc (1 : ℕ) N
    (B.card : ℝ) * ((2 : ℝ) ^ (k * r) * sysBlockMass S r) ≤
      (2 : ℝ) ^ k * ∑ m ∈ B, (unitCubeLebesgue k).real (admissibleSet S.y S.M S.I S.d m) := by
  intro B; have hbm_nn := sysBlockMass_nonneg S r
  have hsum_ge : (B.card : ℝ) * ((2 : ℝ) ^ (k * (r - 1)) * sysBlockMass S r) ≤
      ∑ m ∈ B, (unitCubeLebesgue k).real (admissibleSet S.y S.M S.I S.d m) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun m hm ↦ by
      have hmD := (Finset.mem_inter.mp hm).1
      rw [sys_measure_eq S hr1 hmD, mul_comm k (r - 1), pow_mul]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (Finset.mem_Ico.mp hmD).1) k) hbm_nn
  have h2pow : (2 : ℝ) ^ (k * r) = (2 : ℝ) ^ k * (2 : ℝ) ^ (k * (r - 1)) := by
    rw [← pow_add]; congr 1; have : k * r = k * (r - 1 + 1) := by congr 1; omega
    rw [this, mul_add, mul_one]; omega
  calc (B.card : ℝ) * ((2 : ℝ) ^ (k * r) * sysBlockMass S r)
      = (2 : ℝ) ^ k * ((B.card : ℝ) * ((2 : ℝ) ^ (k * (r - 1)) * sysBlockMass S r)) := by
        rw [h2pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum_ge (by positivity)

private lemma sys_block_energy_ge_full {k : ℕ} {ι : Type*} (S : AdmissibleSys k ι)
    {r : ℕ} (hr1 : 1 ≤ r) (N : ℕ) (hrR : r < dyadicBlockOf N) (hN0 : N ≠ 0) :
    (2 : ℝ) ^ r * ((2 : ℝ) ^ (k * r) * sysBlockMass S r) ≤
      (2 : ℝ) ^ (k + 1) *
        ∑ m ∈ Finset.Ico (2 ^ (r - 1) : ℕ) (2 ^ r) ∩ Finset.Icc (1 : ℕ) N,
          (unitCubeLebesgue k).real (admissibleSet S.y S.M S.I S.d m) := by
  let B := Finset.Ico (2 ^ (r - 1) : ℕ) (2 ^ r) ∩ Finset.Icc (1 : ℕ) N
  have hB_eq : B = Finset.Ico (2 ^ (r - 1) : ℕ) (2 ^ r) := by
    ext m; simp only [B, Finset.mem_inter, Finset.mem_Ico, Finset.mem_Icc, and_iff_left_iff_imp]
    rintro ⟨hm0, _⟩
    have h2R : 2 ^ r ≤ N := (Nat.le_log_iff_pow_le (by omega) hN0).mp
      (by dsimp [dyadicBlockOf] at hrR; omega)
    exact ⟨le_trans Nat.one_le_two_pow hm0, by omega⟩
  have hcard : (B.card : ℝ) = (2 : ℝ) ^ (r - 1) := by
    rw [hB_eq, Nat.card_Ico]; exact_mod_cast (show 2 ^ r - 2 ^ (r - 1) = 2 ^ (r - 1) by
      have : 2 ^ r = 2 ^ (r - 1) * 2 := by rw [← pow_succ, show r - 1 + 1 = r by omega]
      omega)
  have hpart := sys_block_energy_ge_part S hr1 N; dsimp only at hpart; rw [hcard] at hpart
  have h2r : (2 : ℝ) ^ r = 2 * (2 : ℝ) ^ (r - 1) := by
    rw [← pow_succ', show r - 1 + 1 = r by omega]
  calc (2 : ℝ) ^ r * ((2 : ℝ) ^ (k * r) * sysBlockMass S r)
      = 2 * ((2 : ℝ) ^ (r - 1) * ((2 : ℝ) ^ (k * r) * sysBlockMass S r)) := by rw [h2r]; ring
    _ ≤ 2 * ((2 : ℝ) ^ k * ∑ m ∈ B, (unitCubeLebesgue k).real (admissibleSet S.y S.M S.I S.d m)) :=
        mul_le_mul_of_nonneg_left hpart two_pos.le
    _ = _ := by rw [pow_succ']; ring

private lemma sysUnivSum_le {k : ℕ} {ι : Type*} (S : AdmissibleSys k ι) {C_ov : ℝ}
    (hCov : ∀ r ∈ S.M, ∀ s ∈ S.M, r ≤ s → ∀ i ∈ S.I r,
      ∑ i' ∈ S.I s, ∏ j : Fin k, min (S.d r i j) (S.d s i' j) ≤
        C_ov * (S.p r / (2 : ℝ) ^ (k * r)) ^ (1 / 4 : ℝ) *
          (S.p s / (2 : ℝ) ^ (k * s)) ^ (3 / 4 : ℝ))
    {r s : ℕ} (hrM : r ∈ S.M) (hsM : s ∈ S.M) (hrs : r ≤ s) (m n : ℕ) :
    sysUnivSum S r s m n ≤
      (2 : ℝ) ^ k * C_ov * ((S.I r).card : ℝ) *
        (S.p r / (2 : ℝ) ^ (k * r)) ^ (1 / 4 : ℝ) *
        (S.p s / (2 : ℝ) ^ (k * s)) ^ (3 / 4 : ℝ) * (Nat.gcd m n : ℝ) ^ k := by
  classical
  dsimp only [sysUnivSum]; simp only [hrM, hsM, and_self, ↓reduceIte]
  simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp only [← Finset.mul_sum]
  have hov := (Finset.sum_le_sum fun i hi ↦ hCov r hrM s hsM hrs i hi).trans_eq
    (by rw [Finset.sum_const, nsmul_eq_mul])
  exact (mul_le_mul_of_nonneg_left hov (by positivity)).trans_eq (by ring)

private lemma sys_univ_off_block_le {k : ℕ} {ι : Type*} (S : AdmissibleSys k ι) (hk : 2 ≤ k)
    {C_ov : ℝ} (hCov0 : 0 < C_ov) (hp_anti : AntitoneOn S.p (Set.Ici 1))
    (hCov : ∀ r ∈ S.M, ∀ s ∈ S.M, r ≤ s → ∀ i ∈ S.I r,
      ∑ i' ∈ S.I s, ∏ j : Fin k, min (S.d r i j) (S.d s i' j) ≤
        C_ov * (S.p r / (2 : ℝ) ^ (k * r)) ^ (1 / 4 : ℝ) *
          (S.p s / (2 : ℝ) ^ (k * s)) ^ (3 / 4 : ℝ))
    {r s : ℕ} (hr1 : 1 ≤ r) (hs_gt : r < s) (N : ℕ) (hrR : r < dyadicBlockOf N) (hN0 : N ≠ 0) :
    let B := fun q : ℕ ↦ Finset.Ico (2 ^ (q - 1) : ℕ) (2 ^ q) ∩ Finset.Icc (1 : ℕ) N
    (∑ m ∈ B r, ∑ n ∈ B s, sysUnivSum S r s m n) ≤
      (2 : ℝ) ^ k * C_ov * (2 : ℝ) ^ (k + 1) * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (s - r) *
        ∑ m ∈ B r, (unitCubeLebesgue k).real (admissibleSet S.y S.M S.I S.d m) := by
  classical
  intro B
  by_cases hM_rs : r ∈ S.M ∧ s ∈ S.M
  · have hpr_pos := (S.hM r hM_rs.1).2; have hps_pos := (S.hM s hM_rs.2).2
    have hgcd : (∑ m ∈ B r, ∑ n ∈ B s, (Nat.gcd m n : ℝ) ^ k) ≤ (2 : ℝ) ^ (k * r + s) :=
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left fun _ _ _ ↦ by
        positivity).trans ((Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
          Finset.inter_subset_left fun _ _ _ ↦ by positivity).trans
          (dyadic_gcd_pow_sum_le hk hr1 hs_gt.le))
    have hp_rpow : S.p r ^ (1 / 4 : ℝ) * S.p s ^ (3 / 4 : ℝ) ≤ S.p r :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hps_pos.le (hp_anti hr1
        (show (1 : ℕ) ≤ s by omega) hs_gt.le) (by norm_num)) (by positivity)).trans_eq
        (by rw [← Real.rpow_add hpr_pos]; norm_num)
    have h2_rpow : ((2 : ℝ) ^ (k * r))⁻¹ ^ (1 / 4 : ℝ) * ((2 : ℝ) ^ (k * s))⁻¹ ^ (3 / 4 : ℝ) *
        (2 : ℝ) ^ (k * r + s) ≤ (2 : ℝ) ^ r * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (s - r) := by
      rw [← Real.rpow_natCast (2 : ℝ) (k * r), ← Real.rpow_neg two_pos.le,
        ← Real.rpow_mul two_pos.le, ← Real.rpow_natCast (2 : ℝ) (k * s),
        ← Real.rpow_neg two_pos.le, ← Real.rpow_mul two_pos.le,
        ← Real.rpow_natCast (2 : ℝ) (k * r + s), ← Real.rpow_natCast (2 : ℝ) r,
        ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 2 : ℝ))) (s - r), ← Real.rpow_mul two_pos.le,
        ← Real.rpow_add two_pos, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_; push_cast [Nat.cast_sub hs_gt.le]
      have hprod_nn : 0 ≤ ((k : ℝ) - 2) * ((s : ℝ) - (r : ℝ)) :=
        mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hk))
          (sub_nonneg.mpr (by exact_mod_cast hs_gt.le))
      linarith
    have hEr := sys_block_energy_ge_full S hr1 N hrR hN0
    dsimp only [sysBlockMass] at hEr; simp only [hM_rs.1, ↓reduceIte] at hEr
    rw [show (2 : ℝ) ^ (k * r) * (((S.I r).card : ℝ) * (S.p r / (2 : ℝ) ^ (k * r))) =
        ((S.I r).card : ℝ) * S.p r by field_simp [(by positivity : (2 : ℝ) ^ (k * r) ≠ 0)]] at hEr
    let C_u := (2 : ℝ) ^ k * C_ov * ((S.I r).card : ℝ) *
      (S.p r / (2 : ℝ) ^ (k * r)) ^ (1 / 4 : ℝ) * (S.p s / (2 : ℝ) ^ (k * s)) ^ (3 / 4 : ℝ)
    calc ∑ m ∈ B r, ∑ n ∈ B s, sysUnivSum S r s m n
        ≤ C_u * ∑ m ∈ B r, ∑ n ∈ B s, (Nat.gcd m n : ℝ) ^ k := by
          simp_rw [Finset.mul_sum]; exact Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun n _ ↦
            sysUnivSum_le S hCov hM_rs.1 hM_rs.2 hs_gt.le m n
      _ ≤ C_u * (2 : ℝ) ^ (k * r + s) := mul_le_mul_of_nonneg_left hgcd (by positivity)
      _ = (2 : ℝ) ^ k * C_ov * ((S.I r).card : ℝ) * (S.p r ^ (1 / 4 : ℝ) * S.p s ^ (3 / 4 : ℝ)) *
            (((2 : ℝ) ^ (k * r))⁻¹ ^ (1 / 4 : ℝ) * ((2 : ℝ) ^ (k * s))⁻¹ ^ (3 / 4 : ℝ) *
              (2 : ℝ) ^ (k * r + s)) := by
          dsimp only [C_u]
          rw [div_eq_mul_inv (S.p r), Real.mul_rpow hpr_pos.le (by positivity),
            div_eq_mul_inv (S.p s), Real.mul_rpow hps_pos.le (by positivity)]; ring
      _ ≤ (2 : ℝ) ^ k * C_ov * ((S.I r).card : ℝ) * S.p r *
            ((2 : ℝ) ^ r * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (s - r)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hp_rpow (by positivity)) h2_rpow
            (by positivity) (by positivity)
      _ = (2 : ℝ) ^ k * C_ov * ((2 : ℝ) ^ r * (((S.I r).card : ℝ) * S.p r)) *
            ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (s - r) := by ring
      _ ≤ (2 : ℝ) ^ k * C_ov * ((2 : ℝ) ^ (k + 1) *
            ∑ m ∈ B r, (unitCubeLebesgue k).real (admissibleSet S.y S.M S.I S.d m)) *
            ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (s - r) := by gcongr
      _ = _ := by ring
  · dsimp only [sysUnivSum]; simp only [hM_rs, ↓reduceIte, Finset.sum_const_zero]
    have : 0 ≤ ∑ m ∈ B r, (unitCubeLebesgue k).real (admissibleSet S.y S.M S.I S.d m) :=
      Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
    positivity

private lemma sys_univ_diag_block_le {k : ℕ} {ι : Type*} (S : AdmissibleSys k ι) (hk : 2 ≤ k)
    {C_ov : ℝ} (hCov0 : 0 < C_ov)
    (hCov : ∀ r ∈ S.M, ∀ s ∈ S.M, r ≤ s → ∀ i ∈ S.I r,
      ∑ i' ∈ S.I s, ∏ j : Fin k, min (S.d r i j) (S.d s i' j) ≤
        C_ov * (S.p r / (2 : ℝ) ^ (k * r)) ^ (1 / 4 : ℝ) *
          (S.p s / (2 : ℝ) ^ (k * s)) ^ (3 / 4 : ℝ))
    {r : ℕ} (hr1 : 1 ≤ r) (N : ℕ) :
    let B := Finset.Ico (2 ^ (r - 1) : ℕ) (2 ^ r) ∩ Finset.Icc (1 : ℕ) N
    (∑ m ∈ B, ∑ n ∈ B.erase m, sysUnivSum S r r m n) ≤
      ((2 : ℝ) ^ k * C_ov * 4 * (2 : ℝ) ^ k) *
        ∑ m ∈ B, (unitCubeLebesgue k).real (admissibleSet S.y S.M S.I S.d m) := by
  classical
  intro B
  by_cases hM_r : r ∈ S.M
  · have hpr_pos := (S.hM r hM_r).2
    have hB_eq : B = Finset.Icc (2 ^ (r - 1)) (min (2 ^ r - 1) N) := by
      ext m; simp only [B, Finset.mem_inter, Finset.mem_Ico, Finset.mem_Icc]
      have := Nat.one_le_two_pow (n := r - 1); omega
    have hcard_le : (B.card : ℝ) ≤ (2 : ℝ) ^ r := by
      exact_mod_cast ((Finset.card_le_card Finset.inter_subset_left).trans
        (by rw [Nat.card_Ico]; exact Nat.sub_le (2 ^ r) (2 ^ (r - 1))))
    have hgcd : (∑ m ∈ B, ∑ n ∈ B.erase m, (Nat.gcd m n : ℝ) ^ k) ≤
        4 * (B.card : ℝ) * (2 : ℝ) ^ (k * r) := calc
      _ ≤ 4 * (B.card : ℝ) ^ (k + 1) := by
            rw [hB_eq]; exact offdiag_interval_gcd_pow_sum_le hk Nat.one_le_two_pow
      _ = 4 * (B.card : ℝ) * (B.card : ℝ) ^ k := by rw [pow_succ]; ring
      _ ≤ 4 * (B.card : ℝ) * ((2 : ℝ) ^ r) ^ k := by gcongr
      _ = 4 * (B.card : ℝ) * (2 : ℝ) ^ (k * r) := by rw [← pow_mul, mul_comm r k]
    have hEr := sys_block_energy_ge_part S hr1 N
    dsimp only [sysBlockMass] at hEr; simp only [hM_r, ↓reduceIte] at hEr
    have hrpow : (S.p r / (2 : ℝ) ^ (k * r)) ^ (1 / 4 : ℝ) *
        (S.p r / (2 : ℝ) ^ (k * r)) ^ (3 / 4 : ℝ) = S.p r / (2 : ℝ) ^ (k * r) := by
      rw [← Real.rpow_add (by positivity)]; norm_num
    let C_d := (2 : ℝ) ^ k * C_ov * ((S.I r).card : ℝ) * (S.p r / (2 : ℝ) ^ (k * r))
    calc ∑ m ∈ B, ∑ n ∈ B.erase m, sysUnivSum S r r m n
        ≤ C_d * ∑ m ∈ B, ∑ n ∈ B.erase m, (Nat.gcd m n : ℝ) ^ k := by
          simp_rw [Finset.mul_sum]; exact Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun n _ ↦
            (sysUnivSum_le S hCov hM_r hM_r le_rfl m n).trans_eq
              (by dsimp only [C_d]
                  linear_combination
                    ((2 : ℝ) ^ k * C_ov * ((S.I r).card : ℝ) * (Nat.gcd m n : ℝ) ^ k) * hrpow)
      _ ≤ C_d * (4 * (B.card : ℝ) * (2 : ℝ) ^ (k * r)) :=
          mul_le_mul_of_nonneg_left hgcd (by positivity)
      _ = (2 : ℝ) ^ k * C_ov * 4 * ((B.card : ℝ) *
            ((2 : ℝ) ^ (k * r) * (((S.I r).card : ℝ) * (S.p r / (2 : ℝ) ^ (k * r))))) := by
          dsimp only [C_d]; ring
      _ ≤ _ := by
          rw [mul_assoc _ ((2 : ℝ) ^ k)]; exact mul_le_mul_of_nonneg_left hEr (by positivity)
  · dsimp only [sysUnivSum]; simp only [hM_r, and_self, ↓reduceIte, Finset.sum_const_zero]
    have : 0 ≤ ∑ m ∈ B, (unitCubeLebesgue k).real (admissibleSet S.y S.M S.I S.d m) :=
      Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
    positivity

private lemma mid_factor_ratio_le {k t : ℕ} (hk : 2 ≤ k) {τ : ℝ} (hτ0 : 0 < τ)
    (hτ1 : τ < 1 / (2 * (k : ℝ))) (htk : t ≤ k - 1) :
    (t : ℝ) * ((1 + τ) / (k : ℝ)) ≤ 1 - 1 / (2 * (k : ℝ)) := by
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have htkR : (t : ℝ) ≤ (k : ℝ) - 1 := by
    linarith [(by exact_mod_cast (show t + 1 ≤ k by omega) : (t : ℝ) + 1 ≤ k)]
  rw [← mul_div_assoc, div_le_iff₀ hkR]
  have h1 := mul_le_mul_of_nonneg_right htkR (by linarith : 0 ≤ 1 + τ)
  have h2 : (k : ℝ) * τ < 1 / 2 := by
    rw [lt_div_iff₀' (by positivity : (0 : ℝ) < 2 * k)] at hτ1; linarith
  have h3 : (1 - 1 / (2 * (k : ℝ))) * (k : ℝ) = (k : ℝ) - 1 / 2 := by field_simp [hkR.ne']
  nlinarith

private lemma mid_term_exp_bound {k : ℕ} (hk : 2 ≤ k) {τ : ℝ} (hτ0 : 0 < τ)
    (hτ1 : τ < 1 / (2 * (k : ℝ))) {r s t : ℕ} (hrs : r ≤ s) (ht1 : 1 ≤ t) (htk : t ≤ k - 1) :
    let c_dec : ℝ := 1 / (2 * (k : ℝ))
    (t : ℝ) * ((1 + τ) / (k : ℝ)) * (r : ℝ) - (s : ℝ) +
        (if t = 1 then (0 : ℝ) else ((t : ℝ) - 1) * ((r : ℝ) - (s : ℝ))) ≤
      -(c_dec / 2) * (s : ℝ) - (c_dec / 2) * ((s : ℝ) - (r : ℝ)) := by
  intro c_dec
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hr_nn : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hrsR : (r : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr hrs
  have ht_ratio := mid_factor_ratio_le hk hτ0 hτ1 htk
  have hc_le4 : c_dec ≤ 1 / 4 := by
    dsimp only [c_dec]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  split_ifs with ht_eq
  · subst ht_eq; simp only [Nat.cast_one, one_mul, add_zero] at ht_ratio ⊢; nlinarith
  · have ht2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (show 2 ≤ t by omega)
    nlinarith

private lemma sys_mid_term_le {k : ℕ} {ι : Type*} (S : AdmissibleSys k ι) {r s m n : ℕ}
    (hr1 : 1 ≤ r) (hs1 : 1 ≤ s) (hmD : m ∈ Finset.Ico (2 ^ (r - 1) : ℕ) (2 ^ r))
    (hnD : n ∈ Finset.Ico (2 ^ (s - 1) : ℕ) (2 ^ s)) :
    sysMidSum S r s m n ≤
      ∑ T ∈ (Finset.univ.erase (∅ : Finset (Fin k))).erase Finset.univ,
        max (4 * S.c₀⁻¹) 1 ^ k * (2 : ℝ) ^ ((T.card : ℝ) * ((1 + S.τ) / (k : ℝ)) * (r : ℝ)) *
          ((Nat.gcd m n : ℝ) / (n : ℝ)) ^ T.card *
          ((unitCubeLebesgue k).real (admissibleSet S.y S.M S.I S.d m) *
            (unitCubeLebesgue k).real (admissibleSet S.y S.M S.I S.d n)) := by
  classical
  have hc₀ := S.hc₀; dsimp only [sysMidSum]
  by_cases hM_rs : r ∈ S.M ∧ s ∈ S.M
  · simp only [hM_rs, and_self, ↓reduceIte]; refine Finset.sum_le_sum fun T _ ↦ ?_
    have hm_ge : (2 : ℝ) ^ (r - 1) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hmD).1
    have hn_ge : (2 : ℝ) ^ (s - 1) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hnD).1
    have hm_pos : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm_ge
    have hn_pos : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hn_ge
    have hm_inv : (m : ℝ)⁻¹ ≤ 2 * (2 : ℝ) ^ (-(r : ℝ)) := by
      have h2r : (2 : ℝ) ^ (r : ℝ) = 2 * (2 : ℝ) ^ (r - 1) := by
        rw [Real.rpow_natCast, ← pow_succ', show r - 1 + 1 = r by omega]
      rw [Real.rpow_neg two_pos.le, h2r]
      exact (inv_anti₀ (by positivity) hm_ge).trans_eq
        (by field_simp [(by positivity : (2 : ℝ) ^ (r - 1) ≠ 0)])
    have hexp_eq : (2 : ℝ) ^ ((1 + (1 + S.τ) / (k : ℝ)) * (r : ℝ)) * (2 : ℝ) ^ (-(r : ℝ)) =
        (2 : ℝ) ^ (((1 + S.τ) / (k : ℝ)) * (r : ℝ)) := by
      rw [← Real.rpow_add two_pos]; congr 1; ring
    have h1d : ∀ i ∈ S.I r, ∀ i' ∈ S.I s, ∀ j : Fin k,
        2 * (Nat.gcd m n : ℝ) * min (S.d r i j) (S.d s i' j) ≤
          (max (4 * S.c₀⁻¹) 1 * (2 : ℝ) ^ (((1 + S.τ) / (k : ℝ)) * (r : ℝ)) *
            ((Nat.gcd m n : ℝ) / (n : ℝ))) *
            (((m : ℝ) * S.d r i j) * ((n : ℝ) * S.d s i' j)) := fun i hi i' hi' j ↦ by
      have := sys_hd_pos S hM_rs.1 hi j; have := sys_hd_pos S hM_rs.2 hi' j
      have h1_le : 1 ≤ S.d r i j * (S.c₀⁻¹ * (2 : ℝ) ^ ((1 + (1 + S.τ) / (k : ℝ)) * (r : ℝ))) := by
        have hneg : ((2 : ℝ) ^ (-(1 + (1 + S.τ) / (k : ℝ)) * (r : ℝ)))⁻¹ =
            (2 : ℝ) ^ ((1 + (1 + S.τ) / (k : ℝ)) * (r : ℝ)) := by
          rw [← Real.rpow_neg two_pos.le]; congr 1; ring
        have hmul := mul_le_mul_of_nonneg_right (S.hd_bounds r hM_rs.1 i hi j).1
          (by positivity : 0 ≤ S.c₀⁻¹ * (2 : ℝ) ^ ((1 + (1 + S.τ) / (k : ℝ)) * (r : ℝ)))
        have hcancel : S.c₀ * (2 : ℝ) ^ (-(1 + (1 + S.τ) / (k : ℝ)) * (r : ℝ)) *
            (S.c₀⁻¹ * (2 : ℝ) ^ ((1 + (1 + S.τ) / (k : ℝ)) * (r : ℝ))) = 1 := by
          rw [← hneg]; field_simp [hc₀.ne', (Real.rpow_pos_of_pos two_pos _).ne']
        linarith
      calc 2 * (Nat.gcd m n : ℝ) * min (S.d r i j) (S.d s i' j)
          ≤ (2 * (Nat.gcd m n : ℝ) * S.d s i' j) * 1 := by
            have := min_le_right (S.d r i j) (S.d s i' j)
            nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.gcd m n)]
        _ ≤ (2 * (Nat.gcd m n : ℝ) * S.d s i' j) *
              (S.d r i j * (S.c₀⁻¹ * (2 : ℝ) ^ ((1 + (1 + S.τ) / (k : ℝ)) * (r : ℝ)))) :=
            mul_le_mul_of_nonneg_left h1_le (by positivity)
        _ = (2 * S.c₀⁻¹ * (2 : ℝ) ^ ((1 + (1 + S.τ) / (k : ℝ)) * (r : ℝ)) * (m : ℝ)⁻¹ *
              ((Nat.gcd m n : ℝ) / (n : ℝ))) *
                (((m : ℝ) * S.d r i j) * ((n : ℝ) * S.d s i' j)) := by
            field_simp [hm_pos.ne', hn_pos.ne']
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hc_le : 4 * S.c₀⁻¹ ≤ max (4 * S.c₀⁻¹) 1 := le_max_left _ _
            calc 2 * S.c₀⁻¹ * (2 : ℝ) ^ ((1 + (1 + S.τ) / (k : ℝ)) * (r : ℝ)) * (m : ℝ)⁻¹ *
                  ((Nat.gcd m n : ℝ) / (n : ℝ))
                ≤ 2 * S.c₀⁻¹ * (2 : ℝ) ^ ((1 + (1 + S.τ) / (k : ℝ)) * (r : ℝ)) *
                    (2 * (2 : ℝ) ^ (-(r : ℝ))) * ((Nat.gcd m n : ℝ) / (n : ℝ)) := by gcongr
              _ = 4 * S.c₀⁻¹ * (2 : ℝ) ^ (((1 + S.τ) / (k : ℝ)) * (r : ℝ)) *
                    ((Nat.gcd m n : ℝ) / (n : ℝ)) := by rw [← hexp_eq]; ring
              _ ≤ _ := by gcongr
    have hmax_pow : max (4 * S.c₀⁻¹) 1 ^ T.card ≤ max (4 * S.c₀⁻¹) 1 ^ k :=
      pow_le_pow_right₀ (le_max_right _ _) ((Finset.card_le_univ T).trans_eq (Fintype.card_fin k))
    have h2_pow : ((2 : ℝ) ^ (((1 + S.τ) / (k : ℝ)) * (r : ℝ))) ^ T.card =
        (2 : ℝ) ^ ((T.card : ℝ) * ((1 + S.τ) / (k : ℝ)) * (r : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; congr 1; ring
    let C_T := max (4 * S.c₀⁻¹) 1 ^ k *
      (2 : ℝ) ^ ((T.card : ℝ) * ((1 + S.τ) / (k : ℝ)) * (r : ℝ)) *
      ((Nat.gcd m n : ℝ) / (n : ℝ)) ^ T.card
    calc ∑ i ∈ S.I r, ∑ i' ∈ S.I s,
          (∏ j ∈ T, 2 * (Nat.gcd m n : ℝ) * min (S.d r i j) (S.d s i' j)) *
            (∏ j ∈ Finset.univ \ T, ((m : ℝ) * S.d r i j) * ((n : ℝ) * S.d s i' j))
        ≤ ∑ i ∈ S.I r, ∑ i' ∈ S.I s,
            C_T * ∏ j : Fin k, ((m : ℝ) * S.d r i j) * ((n : ℝ) * S.d s i' j) := by
          refine Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun i' hi' ↦ ?_
          have hp_nn : ∀ j : Fin k, 0 ≤ ((m : ℝ) * S.d r i j) * ((n : ℝ) * S.d s i' j) := fun j ↦ by
            have := sys_hd_pos S hM_rs.1 hi j; have := sys_hd_pos S hM_rs.2 hi' j; positivity
          have hT_prod := (Finset.prod_le_prod₀ (s := T) (fun j _ ↦ by
              have := sys_hd_pos S hM_rs.1 hi j; have := sys_hd_pos S hM_rs.2 hi' j; positivity)
            (fun j _ ↦ h1d i hi i' hi' j)).trans_eq
            (by rw [Finset.prod_mul_distrib, Finset.prod_const])
          calc _ ≤ ((max (4 * S.c₀⁻¹) 1 * (2 : ℝ) ^ (((1 + S.τ) / (k : ℝ)) * (r : ℝ)) *
                  ((Nat.gcd m n : ℝ) / (n : ℝ))) ^ T.card *
                  ∏ j ∈ T, ((m : ℝ) * S.d r i j) * ((n : ℝ) * S.d s i' j)) *
                  (∏ j ∈ Finset.univ \ T, ((m : ℝ) * S.d r i j) * ((n : ℝ) * S.d s i' j)) :=
                mul_le_mul_of_nonneg_right hT_prod (Finset.prod_nonneg fun j _ ↦ hp_nn j)
            _ = max (4 * S.c₀⁻¹) 1 ^ T.card *
                  ((2 : ℝ) ^ (((1 + S.τ) / (k : ℝ)) * (r : ℝ))) ^ T.card *
                  ((Nat.gcd m n : ℝ) / (n : ℝ)) ^ T.card *
                  ∏ j : Fin k, ((m : ℝ) * S.d r i j) * ((n : ℝ) * S.d s i' j) := by
                rw [mul_assoc, mul_comm (∏ j ∈ T, _), Finset.prod_sdiff (Finset.subset_univ T),
                  mul_pow, mul_pow]
            _ ≤ C_T * ∏ j : Fin k, ((m : ℝ) * S.d r i j) * ((n : ℝ) * S.d s i' j) := by
                have := Finset.prod_nonneg fun j (_ : j ∈ Finset.univ) ↦ hp_nn j
                dsimp only [C_T]; rw [h2_pow]; gcongr
      _ = _ := by simp_rw [← Finset.mul_sum]; rw [sys_prod_sum_eq S hr1 hs1 hmD hnD hM_rs.1 hM_rs.2]
  · simp only [hM_rs, ↓reduceIte]; exact Finset.sum_nonneg fun _ _ ↦ by positivity

private lemma sys_measure_le_mass {k : ℕ} {ι : Type*} (S : AdmissibleSys k ι) {r m : ℕ}
    (hr1 : 1 ≤ r) (hmD : m ∈ Finset.Ico (2 ^ (r - 1) : ℕ) (2 ^ r)) :
    (unitCubeLebesgue k).real (admissibleSet S.y S.M S.I S.d m) ≤
      (2 : ℝ) ^ (k * r) * sysBlockMass S r := by
  rw [sys_measure_eq S hr1 hmD, mul_comm k r, pow_mul]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg m) (by exact_mod_cast (Finset.mem_Ico.mp hmD).2.le) k)
    (sysBlockMass_nonneg S r)

private lemma sys_measure_le_card {k : ℕ} {ι : Type*} (S : AdmissibleSys k ι) {C_I : ℝ}
    (hCI : 0 < C_I) (hp_bounds : ∀ r, 1 ≤ r → 0 ≤ S.p r ∧ S.p r ≤ (2 : ℝ) ^ (-(r : ℤ)))
    (hI_card : ∀ r ∈ S.M, ((S.I r).card : ℝ) ≤ C_I * (r + 1 : ℝ) ^ (k - 1))
    {r n : ℕ} (hr1 : 1 ≤ r) (hnD : n ∈ Finset.Ico (2 ^ (r - 1) : ℕ) (2 ^ r)) :
    (unitCubeLebesgue k).real (admissibleSet S.y S.M S.I S.d n) ≤
      C_I * (r + 1 : ℝ) ^ (k - 1) * (2 : ℝ) ^ (-(r : ℝ)) := by
  classical
  refine (sys_measure_le_mass S hr1 hnD).trans ?_; dsimp only [sysBlockMass]; split_ifs with hrM
  · have hpr := (hp_bounds r hr1).2
    rw [zpow_neg, zpow_natCast] at hpr; rw [Real.rpow_neg two_pos.le, Real.rpow_natCast]
    calc (2 : ℝ) ^ (k * r) * (((S.I r).card : ℝ) * (S.p r / (2 : ℝ) ^ (k * r)))
        = ((S.I r).card : ℝ) * S.p r := by field_simp [(by positivity : (2 : ℝ) ^ (k * r) ≠ 0)]
      _ ≤ _ := mul_le_mul (hI_card r hrM) hpr (hp_bounds r hr1).1 (by positivity)
  · rw [mul_zero]; positivity

private lemma sys_mid_double_sum_le {k : ℕ} {ι : Type*} (S : AdmissibleSys k ι) {C_I : ℝ}
    (hCI : 0 < C_I) (hp_bounds : ∀ r, 1 ≤ r → 0 ≤ S.p r ∧ S.p r ≤ (2 : ℝ) ^ (-(r : ℤ)))
    (hI_card : ∀ r ∈ S.M, ((S.I r).card : ℝ) ≤ C_I * (r + 1 : ℝ) ^ (k - 1))
    {r s : ℕ} (hr1 : 1 ≤ r) (hs1 : 1 ≤ s) (B₁ : Finset ℕ) (B₂ : ℕ → Finset ℕ)
    (hB₁ : ∀ m ∈ B₁, m ∈ Finset.Ico (2 ^ (r - 1) : ℕ) (2 ^ r))
    (hB₂ : ∀ m ∈ B₁, ∀ n ∈ B₂ m, n ∈ Finset.Ico (2 ^ (s - 1) : ℕ) (2 ^ s))
    {K : ℝ} (hK_nn : 0 ≤ K)
    (hT_bound : ∀ t : ℕ, 1 ≤ t → t ≤ k - 1 →
      (2 : ℝ) ^ ((t : ℝ) * ((1 + S.τ) / (k : ℝ)) * (r : ℝ)) *
        (∑ m ∈ B₁, ∑ n ∈ B₂ m, ((Nat.gcd m n : ℝ) / (n : ℝ)) ^ t) *
        (s + 1 : ℝ) ^ (k - 1) * (2 : ℝ) ^ (-(s : ℝ)) ≤ K) :
    (∑ m ∈ B₁, ∑ n ∈ B₂ m, sysMidSum S r s m n) ≤
      (2 ^ k : ℝ) *
        (max (4 * S.c₀⁻¹) 1 ^ k * C_I * ((2 : ℝ) ^ (k * r) * sysBlockMass S r) * K) := by
  classical
  have hc₀ := S.hc₀; have hbm_nn := sysBlockMass_nonneg S r
  let Sset := (Finset.univ.erase (∅ : Finset (Fin k))).erase Finset.univ
  have hSset_card : (Sset.card : ℝ) ≤ (2 ^ k : ℝ) := by
    have hle := Finset.card_le_univ Sset; rw [Fintype.card_finset, Fintype.card_fin] at hle
    exact_mod_cast hle
  have hS_term : ∀ T ∈ Sset,
      (∑ m ∈ B₁, ∑ n ∈ B₂ m,
        max (4 * S.c₀⁻¹) 1 ^ k * (2 : ℝ) ^ ((T.card : ℝ) * ((1 + S.τ) / (k : ℝ)) * (r : ℝ)) *
          ((Nat.gcd m n : ℝ) / (n : ℝ)) ^ T.card *
          ((unitCubeLebesgue k).real (admissibleSet S.y S.M S.I S.d m) *
            (unitCubeLebesgue k).real (admissibleSet S.y S.M S.I S.d n))) ≤
      max (4 * S.c₀⁻¹) 1 ^ k * C_I * ((2 : ℝ) ^ (k * r) * sysBlockMass S r) * K := fun T hT ↦ by
    have ht1 : 1 ≤ T.card := Finset.card_pos.mpr
      (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp (Finset.mem_erase.mp hT).2).1)
    have htk : T.card ≤ k - 1 := by
      have hlt := Finset.card_lt_card ⟨Finset.subset_univ T, fun h ↦
        (Finset.mem_erase.mp hT).1 (Finset.Subset.antisymm (Finset.subset_univ T) h)⟩
      rw [Finset.card_univ, Fintype.card_fin] at hlt; omega
    calc _ ≤ ∑ m ∈ B₁, ∑ n ∈ B₂ m,
            max (4 * S.c₀⁻¹) 1 ^ k * (2 : ℝ) ^ ((T.card : ℝ) * ((1 + S.τ) / (k : ℝ)) * (r : ℝ)) *
              ((Nat.gcd m n : ℝ) / (n : ℝ)) ^ T.card *
              (((2 : ℝ) ^ (k * r) * sysBlockMass S r) *
                (C_I * (s + 1 : ℝ) ^ (k - 1) * (2 : ℝ) ^ (-(s : ℝ)))) :=
          Finset.sum_le_sum fun m hm ↦ Finset.sum_le_sum fun n hn ↦
            mul_le_mul_of_nonneg_left (mul_le_mul (sys_measure_le_mass S hr1 (hB₁ m hm))
              (sys_measure_le_card S hCI hp_bounds hI_card hs1 (hB₂ m hm n hn))
              ENNReal.toReal_nonneg (by positivity)) (by positivity)
      _ = max (4 * S.c₀⁻¹) 1 ^ k * C_I * ((2 : ℝ) ^ (k * r) * sysBlockMass S r) *
            ((2 : ℝ) ^ ((T.card : ℝ) * ((1 + S.τ) / (k : ℝ)) * (r : ℝ)) *
              (∑ m ∈ B₁, ∑ n ∈ B₂ m, ((Nat.gcd m n : ℝ) / (n : ℝ)) ^ T.card) *
              (s + 1 : ℝ) ^ (k - 1) * (2 : ℝ) ^ (-(s : ℝ))) := by
          simp_rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hT_bound T.card ht1 htk) (by positivity)
  calc ∑ m ∈ B₁, ∑ n ∈ B₂ m, sysMidSum S r s m n
      ≤ ∑ T ∈ Sset, ∑ m ∈ B₁, ∑ n ∈ B₂ m,
          max (4 * S.c₀⁻¹) 1 ^ k * (2 : ℝ) ^ ((T.card : ℝ) * ((1 + S.τ) / (k : ℝ)) * (r : ℝ)) *
            ((Nat.gcd m n : ℝ) / (n : ℝ)) ^ T.card *
            ((unitCubeLebesgue k).real (admissibleSet S.y S.M S.I S.d m) *
              (unitCubeLebesgue k).real (admissibleSet S.y S.M S.I S.d n)) :=
        (Finset.sum_le_sum fun m hm ↦ Finset.sum_le_sum fun n hn ↦
          sys_mid_term_le S hr1 hs1 (hB₁ m hm) (hB₂ m hm n hn)).trans_eq
          (by rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm])
    _ ≤ (Sset.card : ℝ) *
          (max (4 * S.c₀⁻¹) 1 ^ k * C_I * ((2 : ℝ) ^ (k * r) * sysBlockMass S r) * K) :=
        (Finset.sum_le_sum hS_term).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    _ ≤ _ := mul_le_mul_of_nonneg_right hSset_card (by positivity)

private lemma sys_mid_off_block_le {k : ℕ} {ι : Type*} (S : AdmissibleSys k ι) (hk : 2 ≤ k)
    {C_I : ℝ} (hτ0 : 0 < S.τ) (hτ1 : S.τ < 1 / (2 * (k : ℝ))) (hCI : 0 < C_I)
    (hp_bounds : ∀ r, 1 ≤ r → 0 ≤ S.p r ∧ S.p r ≤ (2 : ℝ) ^ (-(r : ℤ)))
    (hI_card : ∀ r ∈ S.M, ((S.I r).card : ℝ) ≤ C_I * (r + 1 : ℝ) ^ (k - 1))
    {r s : ℕ} (hr1 : 1 ≤ r) (hs_gt : r < s) (N : ℕ) (hrR : r < dyadicBlockOf N) (hN0 : N ≠ 0) :
    let c_dec : ℝ := 1 / (2 * (k : ℝ))
    let C_poly2 : ℝ :=
      (2 : ℝ) ^ (c_dec / 2) * (((k + 1 : ℝ) / ((c_dec / 2) * Real.log 2)) ^ (k + 1))
    let C_mid_factor_off : ℝ := max (4 * S.c₀⁻¹) 1 ^ k * C_I * C_poly2
    let r_mid : ℝ := (2 : ℝ) ^ (-c_dec / 2)
    let B := fun q : ℕ ↦ Finset.Ico (2 ^ (q - 1) : ℕ) (2 ^ q) ∩ Finset.Icc (1 : ℕ) N
    (∑ m ∈ B r, ∑ n ∈ B s, sysMidSum S r s m n) ≤
      (2 ^ k : ℝ) * (8 * (2 : ℝ) ^ k * 2 ^ (k + 1) * C_mid_factor_off) * r_mid ^ (s - r) *
        ∑ m ∈ B r, (unitCubeLebesgue k).real (admissibleSet S.y S.M S.I S.d m) := by
  classical
  intro c_dec C_poly2 C_mid_factor_off r_mid B
  have hc₀ := S.hc₀; have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc_pos : 0 < c_dec := by positivity
  have hpoly : (s + 1 : ℝ) ^ k * (2 : ℝ) ^ (-(c_dec / 2) * (s : ℝ)) ≤ C_poly2 :=
    rpow_poly_mul_two_rpow_neg_le k (by positivity : 0 < c_dec / 2) s
  have hr_mid_pow : r_mid ^ (s - r) = (2 : ℝ) ^ (-(c_dec / 2) * ((s : ℝ) - (r : ℝ))) := by
    dsimp only [r_mid]; rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le,
      Nat.cast_sub hs_gt.le]; congr 1; ring
  have hrs1 : (r + 1 : ℝ) * (s + 1 : ℝ) ^ (k - 1) ≤ (s + 1 : ℝ) ^ k :=
    (mul_le_mul_of_nonneg_right
      (show (r + 1 : ℝ) ≤ (s + 1 : ℝ) by exact_mod_cast (show r + 1 ≤ s + 1 by omega))
      (by positivity)).trans_eq (by rw [← pow_succ', show k - 1 + 1 = k by omega])
  have hdbl := sys_mid_double_sum_le S hCI hp_bounds hI_card hr1 (by omega) (B r) (fun _ ↦ B s)
    (fun _ hm ↦ (Finset.mem_inter.mp hm).1) (fun _ _ _ hn ↦ (Finset.mem_inter.mp hn).1)
    (show 0 ≤ 8 * (2 : ℝ) ^ k * C_poly2 * r_mid ^ (s - r) * (2 : ℝ) ^ r by
      dsimp only [C_poly2, r_mid]; positivity)
    fun t ht1 htk ↦ by
      have hgcd : (∑ m ∈ B r, ∑ n ∈ B s, ((Nat.gcd m n : ℝ) / (n : ℝ)) ^ t) ≤
          if t = 1 then 4 * (r + 1 : ℝ) * (2 : ℝ) ^ r
          else (2 : ℝ) ^ t * ((2 : ℝ) ^ (t * r + s) / (2 : ℝ) ^ (t * s)) :=
        (Finset.sum_le_sum_of_subset_of_nonneg (f := fun m ↦ ∑ n ∈ B s,
          ((Nat.gcd m n : ℝ) / (n : ℝ)) ^ t) Finset.inter_subset_left fun _ _ _ ↦ by
          positivity).trans ((Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
          Finset.inter_subset_left fun _ _ _ ↦ by positivity).trans
          (dyadic_gcd_div_pow_sum_le ht1 hr1 hs_gt.le))
      have hexp := mid_term_exp_bound hk hτ0 hτ1 hs_gt.le ht1 htk
      dsimp only at hexp
      have hring : (8 * (2 : ℝ) ^ k * (s + 1 : ℝ) ^ k) *
            ((2 : ℝ) ^ (-(c_dec / 2) * (s : ℝ)) * r_mid ^ (s - r) * (2 : ℝ) ^ r) =
          8 * (2 : ℝ) ^ k * ((s + 1 : ℝ) ^ k * (2 : ℝ) ^ (-(c_dec / 2) * (s : ℝ))) *
            r_mid ^ (s - r) * (2 : ℝ) ^ r := by ring
      split_ifs at hexp hgcd with ht_eq
      · have h2c : (2 : ℝ) ^ ((t : ℝ) * ((1 + S.τ) / (k : ℝ)) * (r : ℝ)) *
              (2 : ℝ) ^ r * (2 : ℝ) ^ (-(s : ℝ)) ≤
            (2 : ℝ) ^ (-(c_dec / 2) * (s : ℝ)) * r_mid ^ (s - r) * (2 : ℝ) ^ r := by
          rw [hr_mid_pow, ← Real.rpow_natCast (2 : ℝ) r, ← Real.rpow_add two_pos,
            ← Real.rpow_add two_pos, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
          exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
        have h4 : (4 : ℝ) ≤ 8 * (2 : ℝ) ^ k := by
          linarith [one_le_pow₀ (one_le_two : (1 : ℝ) ≤ 2) (n := k)]
        have hstep := mul_le_mul (mul_le_mul h4 hrs1 (by positivity) (by positivity))
          h2c (by positivity) (by positivity)
        calc _ ≤ (2 : ℝ) ^ ((t : ℝ) * ((1 + S.τ) / (k : ℝ)) * (r : ℝ)) *
                (4 * (r + 1 : ℝ) * (2 : ℝ) ^ r) * (s + 1 : ℝ) ^ (k - 1) * (2 : ℝ) ^ (-(s : ℝ)) := by
              gcongr
          _ = (4 * ((r + 1 : ℝ) * (s + 1 : ℝ) ^ (k - 1))) *
                ((2 : ℝ) ^ ((t : ℝ) * ((1 + S.τ) / (k : ℝ)) * (r : ℝ)) *
                  (2 : ℝ) ^ r * (2 : ℝ) ^ (-(s : ℝ))) := by ring
          _ ≤ 8 * (2 : ℝ) ^ k * ((s + 1 : ℝ) ^ k * (2 : ℝ) ^ (-(c_dec / 2) * (s : ℝ))) *
                r_mid ^ (s - r) * (2 : ℝ) ^ r := by linarith
          _ ≤ _ := by dsimp only [r_mid]; gcongr
      · have h2c : (2 : ℝ) ^ ((t : ℝ) * ((1 + S.τ) / (k : ℝ)) * (r : ℝ)) *
              ((2 : ℝ) ^ (t * r + s) / (2 : ℝ) ^ (t * s)) * (2 : ℝ) ^ (-(s : ℝ)) ≤
            (2 : ℝ) ^ (-(c_dec / 2) * (s : ℝ)) * r_mid ^ (s - r) * (2 : ℝ) ^ r := by
          rw [hr_mid_pow, ← Real.rpow_natCast (2 : ℝ) (t * r + s),
            ← Real.rpow_natCast (2 : ℝ) (t * s), ← Real.rpow_sub two_pos,
            ← Real.rpow_natCast (2 : ℝ) r, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos,
            ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
          refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_; push_cast; linarith
        have h2T8 : (2 : ℝ) ^ t ≤ 8 * (2 : ℝ) ^ k :=
          (pow_le_pow_right₀ one_le_two (by omega : t ≤ k)).trans
            (by linarith [one_le_pow₀ (one_le_two : (1 : ℝ) ≤ 2) (n := k)])
        have hs1_le : (s + 1 : ℝ) ^ (k - 1) ≤ (s + 1 : ℝ) ^ k :=
          (one_mul _).symm.trans_le ((mul_le_mul_of_nonneg_right
            (by linarith [Nat.cast_nonneg (α := ℝ) r]) (by positivity)).trans hrs1)
        have hstep := mul_le_mul (mul_le_mul h2T8 hs1_le (by positivity) (by positivity))
          h2c (by positivity) (by positivity)
        calc _ ≤ (2 : ℝ) ^ ((t : ℝ) * ((1 + S.τ) / (k : ℝ)) * (r : ℝ)) *
                ((2 : ℝ) ^ t * ((2 : ℝ) ^ (t * r + s) / (2 : ℝ) ^ (t * s))) *
                (s + 1 : ℝ) ^ (k - 1) * (2 : ℝ) ^ (-(s : ℝ)) := by gcongr
          _ = ((2 : ℝ) ^ t * (s + 1 : ℝ) ^ (k - 1)) *
                ((2 : ℝ) ^ ((t : ℝ) * ((1 + S.τ) / (k : ℝ)) * (r : ℝ)) *
                  ((2 : ℝ) ^ (t * r + s) / (2 : ℝ) ^ (t * s)) *
                  (2 : ℝ) ^ (-(s : ℝ))) := by ring
          _ ≤ 8 * (2 : ℝ) ^ k * ((s + 1 : ℝ) ^ k * (2 : ℝ) ^ (-(c_dec / 2) * (s : ℝ))) *
                r_mid ^ (s - r) * (2 : ℝ) ^ r := by linarith
          _ ≤ _ := by dsimp only [r_mid]; gcongr
  refine hdbl.trans ?_
  calc (2 ^ k : ℝ) * (max (4 * S.c₀⁻¹) 1 ^ k * C_I * ((2 : ℝ) ^ (k * r) * sysBlockMass S r) *
          (8 * (2 : ℝ) ^ k * C_poly2 * r_mid ^ (s - r) * (2 : ℝ) ^ r))
      = (2 ^ k : ℝ) * (8 * (2 : ℝ) ^ k * C_mid_factor_off * r_mid ^ (s - r)) *
          ((2 : ℝ) ^ r * ((2 : ℝ) ^ (k * r) * sysBlockMass S r)) := by
        dsimp only [C_mid_factor_off]; ring
    _ ≤ (2 ^ k : ℝ) * (8 * (2 : ℝ) ^ k * C_mid_factor_off * r_mid ^ (s - r)) *
          ((2 : ℝ) ^ (k + 1) *
            ∑ m ∈ B r, (unitCubeLebesgue k).real (admissibleSet S.y S.M S.I S.d m)) :=
        mul_le_mul_of_nonneg_left (sys_block_energy_ge_full S hr1 N hrR hN0)
          (by dsimp only [C_mid_factor_off, C_poly2, r_mid]; positivity)
    _ = _ := by ring

private lemma sys_mid_diag_block_le {k : ℕ} {ι : Type*} (S : AdmissibleSys k ι) (hk : 2 ≤ k)
    {C_I : ℝ} (hτ0 : 0 < S.τ) (hτ1 : S.τ < 1 / (2 * (k : ℝ))) (hCI : 0 < C_I)
    (hp_bounds : ∀ r, 1 ≤ r → 0 ≤ S.p r ∧ S.p r ≤ (2 : ℝ) ^ (-(r : ℤ)))
    (hI_card : ∀ r ∈ S.M, ((S.I r).card : ℝ) ≤ C_I * (r + 1 : ℝ) ^ (k - 1))
    {r : ℕ} (hr1 : 1 ≤ r) (N : ℕ) :
    let c_dec : ℝ := 1 / (2 * (k : ℝ))
    let C_poly : ℝ := (2 : ℝ) ^ c_dec * (((k + 1 : ℝ) / (c_dec * Real.log 2)) ^ (k + 1))
    let C_mid_factor_diag : ℝ := max (4 * S.c₀⁻¹) 1 ^ k * C_I * C_poly
    let B := Finset.Ico (2 ^ (r - 1) : ℕ) (2 ^ r) ∩ Finset.Icc (1 : ℕ) N
    (∑ m ∈ B, ∑ n ∈ B.erase m, sysMidSum S r r m n) ≤
      ((2 ^ k : ℝ) * (8 * (2 : ℝ) ^ k * 2 ^ k * C_mid_factor_diag)) *
        ∑ m ∈ B, (unitCubeLebesgue k).real (admissibleSet S.y S.M S.I S.d m) := by
  classical
  intro c_dec C_poly C_mid_factor_diag B
  have hc₀ := S.hc₀; have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc_pos : 0 < c_dec := by positivity
  have hB_eq : B = Finset.Icc (2 ^ (r - 1)) (min (2 ^ r - 1) N) := by
    ext m; simp only [B, Finset.mem_inter, Finset.mem_Ico, Finset.mem_Icc]
    have := Nat.one_le_two_pow (n := r - 1); omega
  have hcard_sq : (B.card : ℝ) ^ 2 * (2 : ℝ) ^ (-(r : ℤ)) ≤ (B.card : ℝ) := by
    have hcard_le : (B.card : ℝ) ≤ (2 : ℝ) ^ r := by
      exact_mod_cast ((Finset.card_le_card Finset.inter_subset_left).trans
        (by rw [Nat.card_Ico]; exact Nat.sub_le (2 ^ r) (2 ^ (r - 1))))
    rw [sq, zpow_neg, zpow_natCast]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard_le (Nat.cast_nonneg _))
      (by positivity)).trans_eq (mul_inv_cancel_right₀ (by positivity) _)
  have hdbl := sys_mid_double_sum_le S hCI hp_bounds hI_card hr1 hr1 B (fun m ↦ B.erase m)
    (fun _ hm ↦ (Finset.mem_inter.mp hm).1)
    (fun _ _ _ hn ↦ (Finset.mem_inter.mp (Finset.mem_of_mem_erase hn)).1)
    (show 0 ≤ 8 * (2 : ℝ) ^ k * C_poly * (B.card : ℝ) by dsimp only [C_poly]; positivity)
    fun t ht1 htk ↦ by
      have hgcd_diag : (∑ m ∈ B, ∑ n ∈ B.erase m, ((Nat.gcd m n : ℝ) / (n : ℝ)) ^ t) ≤
          8 * (2 : ℝ) ^ t * (r + 1 : ℝ) * (B.card : ℝ) ^ 2 * (2 : ℝ) ^ (-(r : ℤ)) := by
        rw [hB_eq]; exact offdiag_interval_gcd_div_pow_sum_le ht1 hr1
          (by rw [← hB_eq]; exact Finset.inter_subset_left)
      have h2_rpow : (2 : ℝ) ^ ((t : ℝ) * ((1 + S.τ) / (k : ℝ)) * (r : ℝ)) *
            (2 : ℝ) ^ (-(r : ℝ)) ≤ (2 : ℝ) ^ (-c_dec * (r : ℝ)) := by
        rw [← Real.rpow_add two_pos]
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        have := mid_factor_ratio_le hk hτ0 hτ1 htk; nlinarith [Nat.cast_nonneg (α := ℝ) r]
      have hmid_factors : ((r + 1 : ℝ) * (r + 1 : ℝ) ^ (k - 1)) *
            ((2 : ℝ) ^ ((t : ℝ) * ((1 + S.τ) / (k : ℝ)) * (r : ℝ)) * (2 : ℝ) ^ (-(r : ℝ))) ≤
          C_poly := by
        rw [← pow_succ', show k - 1 + 1 = k by omega]
        exact (mul_le_mul_of_nonneg_left h2_rpow (by positivity)).trans
          (rpow_poly_mul_two_rpow_neg_le k hc_pos r)
      have h2T : 8 * (2 : ℝ) ^ t ≤ 8 * (2 : ℝ) ^ k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two (by omega : t ≤ k)) (by norm_num)
      calc _ ≤ (2 : ℝ) ^ ((t : ℝ) * ((1 + S.τ) / (k : ℝ)) * (r : ℝ)) *
              (8 * (2 : ℝ) ^ t * (r + 1 : ℝ) * (B.card : ℝ) ^ 2 * (2 : ℝ) ^ (-(r : ℤ))) *
              (r + 1 : ℝ) ^ (k - 1) * (2 : ℝ) ^ (-(r : ℝ)) := by gcongr
        _ = (8 * (2 : ℝ) ^ t) * (((r + 1 : ℝ) * (r + 1 : ℝ) ^ (k - 1)) *
              ((2 : ℝ) ^ ((t : ℝ) * ((1 + S.τ) / (k : ℝ)) * (r : ℝ)) * (2 : ℝ) ^ (-(r : ℝ)))) *
              ((B.card : ℝ) ^ 2 * (2 : ℝ) ^ (-(r : ℤ))) := by ring
        _ ≤ (8 * (2 : ℝ) ^ k * C_poly) * (B.card : ℝ) :=
            mul_le_mul (mul_le_mul h2T hmid_factors (by positivity) (by positivity))
              hcard_sq (by positivity) (by dsimp [C_poly]; positivity)
        _ = _ := by ring
  refine hdbl.trans ?_
  calc (2 ^ k : ℝ) * (max (4 * S.c₀⁻¹) 1 ^ k * C_I * ((2 : ℝ) ^ (k * r) * sysBlockMass S r) *
          (8 * (2 : ℝ) ^ k * C_poly * (B.card : ℝ)))
      = (2 ^ k : ℝ) * (8 * (2 : ℝ) ^ k * C_mid_factor_diag) *
          ((B.card : ℝ) * ((2 : ℝ) ^ (k * r) * sysBlockMass S r)) := by
        dsimp only [C_mid_factor_diag]; ring
    _ ≤ (2 ^ k : ℝ) * (8 * (2 : ℝ) ^ k * C_mid_factor_diag) *
          ((2 : ℝ) ^ k * ∑ m ∈ B, (unitCubeLebesgue k).real (admissibleSet S.y S.M S.I S.d m)) :=
        mul_le_mul_of_nonneg_left (sys_block_energy_ge_part S hr1 N)
          (by dsimp only [C_mid_factor_diag, C_poly]; positivity)
    _ = _ := by ring

/-- **Lebesgue quasi-independence (`\eqref{LebesgueQIA}`, Theorem 2.8 `\label{LebesgueEstimate}`)**:
for every admissible set system $A_n = \bigsqcup_{i \in I_r} A_n^\circ(\mathbf{d}_{r,i})$
($n \in D_r$) in dimension $k \ge 2$ satisfying the scale bounds, volume law, intra-level
disjointness, and asymmetric overlap bound, there exists $C > 0$ such that
$M_N(\lambda_k) \le E_N(\lambda_k)^2 + C E_N(\lambda_k)$ for all $N \ge 1$. -/
theorem lebesgue_secondMoment_admissible {k : ℕ} (hk : 2 ≤ k) (y : Fin k → ℝ)
    {τ c₀ C_I : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1 / (2 * (k : ℝ)))
    (hc₀ : 0 < c₀) (hCI : 0 < C_I)
    (p : ℕ → ℝ) (hp_anti : AntitoneOn p (Set.Ici 1))
    (hp_bounds : ∀ r, 1 ≤ r → 0 ≤ p r ∧ p r ≤ (2 : ℝ) ^ (-(r : ℤ)))
    {ι : Type*} (M : Set ℕ) (hM : ∀ r ∈ M, 1 ≤ r ∧ 0 < p r)
    (I : ℕ → Finset ι)
    (hI_card : ∀ r ∈ M, ((I r).card : ℝ) ≤ C_I * (r + 1 : ℝ) ^ (k - 1))
    (d : ℕ → ι → Fin k → ℝ)
    (hd_bounds : ∀ r ∈ M, ∀ i ∈ I r, ∀ j : Fin k,
      c₀ * (2 : ℝ) ^ (-(1 + (1 + τ) / (k : ℝ)) * (r : ℝ)) ≤ d r i j ∧
        d r i j ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(r : ℤ)))
    (hd_prod : ∀ r ∈ M, ∀ i ∈ I r, ∏ j : Fin k, d r i j = p r / (2 : ℝ) ^ (k * r))
    (hd_disj : ∀ r ∈ M, ∀ n ∈ Finset.Ico (2 ^ (r - 1) : ℕ) (2 ^ r),
      (I r : Set ι).PairwiseDisjoint (fun i ↦ approxAnnulus y n (d r i)))
    (hd_ov : ∃ C_ov > 0, ∀ r ∈ M, ∀ s ∈ M, r ≤ s → ∀ i ∈ I r,
      ∑ i' ∈ I s, ∏ j : Fin k, min (d r i j) (d s i' j) ≤
        C_ov * (p r / (2 : ℝ) ^ (k * r)) ^ (1 / 4 : ℝ) *
          (p s / (2 : ℝ) ^ (k * s)) ^ (3 / 4 : ℝ)) :
    let A := admissibleSet y M I d
    let f : ℕ → (Fin k → ℝ) → ℝ := fun n x ↦ (A n).indicator 1 x
    ∃ C_err > 0, ∀ N : ℕ,
      secondMomentMN (unitCubeLebesgue k) f N ≤
        momentEN (unitCubeLebesgue k) f N ^ 2 + C_err * momentEN (unitCubeLebesgue k) f N := by
  classical
  intro A f; obtain ⟨C_ov, hCov0, hCov⟩ := hd_ov
  let S : AdmissibleSys k ι :=
    { y := y, τ := τ, c₀ := c₀, hc₀ := hc₀, p := p, M := M, hM := hM,
      I := I, d := d, hd_bounds := hd_bounds, hd_prod := hd_prod, hd_disj := hd_disj }
  let μ := unitCubeLebesgue k
  have hA_meas : ∀ n, MeasurableSet (A n) := fun n ↦ measurableSet_admissibleSet y M I d n
  have hf_memLp : ∀ n, MemLp (f n) 2 μ := fun n ↦
    (memLp_const (1 : ℝ)).indicator (hA_meas n).nullMeasurableSet
  have hf_int_eq : ∀ n, cubeIntegral μ (f n) = μ.real (A n) := fun n ↦ by
    rw [cubeIntegral_eq_integral (unitCubeLebesgue_compl_Icc k), integral_indicator_one (hA_meas n)]
  have hf_mul_int_eq : ∀ m n, cubeIntegral μ (fun x ↦ f m x * f n x) = μ.real (A m ∩ A n) :=
    fun m n ↦ by
    rw [cubeIntegral_eq_integral (unitCubeLebesgue_compl_Icc k),
      show (fun x ↦ f m x * f n x) = (A m ∩ A n).indicator 1 by
        ext x; by_cases hm : x ∈ A m <;> by_cases hn : x ∈ A n <;> simp [f, hm, hn],
      integral_indicator_one ((hA_meas m).inter (hA_meas n))]
  let c_dec : ℝ := 1 / (2 * (k : ℝ))
  have hc_dec : 0 < c_dec := by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C_poly : ℝ := (2 : ℝ) ^ c_dec * (((k + 1 : ℝ) / (c_dec * Real.log 2)) ^ (k + 1))
  let C_poly2 : ℝ :=
    (2 : ℝ) ^ (c_dec / 2) * (((k + 1 : ℝ) / ((c_dec / 2) * Real.log 2)) ^ (k + 1))
  let r_mid : ℝ := (2 : ℝ) ^ (-c_dec / 2)
  have hr_mid_pos : 0 < r_mid := Real.rpow_pos_of_pos two_pos _
  have hr_mid_lt1 : r_mid < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  let C_geom_mid : ℝ := r_mid / (1 - r_mid)
  let C_univ_off : ℝ := 2 * (2 : ℝ) ^ k * C_ov * (2 : ℝ) ^ (k + 1) * 4
  let C_univ_diag : ℝ := (2 : ℝ) ^ k * C_ov * 4 * (2 : ℝ) ^ k
  let C_mid_factor_off : ℝ := max (4 * c₀⁻¹) 1 ^ k * C_I * C_poly2
  let C_mid_factor_diag : ℝ := max (4 * c₀⁻¹) 1 ^ k * C_I * C_poly
  let C_mid_off : ℝ :=
    2 * (2 ^ k : ℝ) * (8 * (2 : ℝ) ^ k * 2 ^ (k + 1) * C_mid_factor_off * C_geom_mid)
  let C_mid_diag : ℝ := (2 ^ k : ℝ) * (8 * (2 : ℝ) ^ k * 2 ^ k * C_mid_factor_diag)
  have : 0 < C_geom_mid := div_pos hr_mid_pos (sub_pos.mpr hr_mid_lt1)
  refine ⟨1 + C_univ_off + C_univ_diag + C_mid_off + C_mid_diag, by positivity, fun N ↦ ?_⟩
  by_cases hN0 : N = 0
  · subst hN0; simp [secondMomentMN_def, momentEN_def, cubeIntegral_def]
  · let R : ℕ := dyadicBlockOf N
    let B : ℕ → Finset ℕ := fun r ↦ Finset.Ico (2 ^ (r - 1) : ℕ) (2 ^ r) ∩ Finset.Icc (1 : ℕ) N
    let E : ℕ → ℝ := fun r ↦ ∑ m ∈ B r, μ.real (A m)
    have hE_nn : ∀ r, 0 ≤ E r := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
    have hIcc_part : Finset.Icc (1 : ℕ) N = (Finset.Icc (1 : ℕ) R).biUnion B := by
      ext m; simp only [B, Finset.mem_Icc, Finset.mem_biUnion, Finset.mem_inter]
      exact ⟨fun ⟨hm1, hmN⟩ ↦ ⟨dyadicBlockOf m, ⟨by dsimp [dyadicBlockOf]; omega,
        Nat.add_le_add_right (Nat.log_mono_right hmN) 1⟩,
        mem_Ico_two_pow_dyadicBlockOf hm1, hm1, hmN⟩, fun ⟨_, _, _, hm1, hmN⟩ ↦ ⟨hm1, hmN⟩⟩
    have hB_disj : (Finset.Icc (1 : ℕ) R : Set ℕ).PairwiseDisjoint B :=
      fun _ hr₁ _ hr₂ hne ↦ Finset.disjoint_left.mpr fun _ hm1 hm2 ↦ hne <|
        (dyadicBlockOf_eq_of_mem_Ico (Finset.mem_Icc.mp hr₁).1
          (Finset.mem_inter.mp hm1).1).symm.trans
          (dyadicBlockOf_eq_of_mem_Ico (Finset.mem_Icc.mp hr₂).1 (Finset.mem_inter.mp hm2).1)
    have hEN_eq : momentEN μ f N = ∑ r ∈ Finset.Icc (1 : ℕ) R, E r := by
      rw [momentEN_def, Finset.sum_congr rfl fun n _ ↦ hf_int_eq n, hIcc_part,
        Finset.sum_biUnion hB_disj]
    let Φ_inter : ℕ → ℕ → ℝ := fun r s ↦ ∑ m ∈ B r, ∑ n ∈ B s, μ.real (A m ∩ A n)
    let Φ_prod : ℕ → ℕ → ℝ := fun r s ↦ ∑ m ∈ B r, ∑ n ∈ B s, μ.real (A m) * μ.real (A n)
    have hMN_eq : secondMomentMN μ f N = (∑ r ∈ Finset.Icc (1 : ℕ) R, Φ_inter r r) +
        2 * ∑ r ∈ Finset.Icc (1 : ℕ) R, ∑ s ∈ Finset.Ioc r R, Φ_inter r s := by
      rw [secondMomentMN_eq_double_sum (unitCubeLebesgue_compl_Icc k) hf_memLp,
        Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ hf_mul_int_eq m n,
        hIcc_part, Finset.sum_biUnion hB_disj]; simp_rw [Finset.sum_biUnion hB_disj]
      refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans ?_
      rw [← sum_offdiag_Icc_symm R Φ_inter fun r s ↦ Finset.sum_comm.trans
        (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [Set.inter_comm]),
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r hr ↦ by rw [← Finset.add_sum_erase _ _ hr, add_comm]
    have hEN_sq : momentEN μ f N ^ 2 = (∑ r ∈ Finset.Icc (1 : ℕ) R, Φ_prod r r) +
        2 * ∑ r ∈ Finset.Icc (1 : ℕ) R, ∑ s ∈ Finset.Ioc r R, Φ_prod r s := by
      have hprod_eq : momentEN μ f N ^ 2 =
          ∑ r ∈ Finset.Icc (1 : ℕ) R, ∑ s ∈ Finset.Icc (1 : ℕ) R, Φ_prod r s := by
        rw [sq, hEN_eq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
        dsimp only [E, Φ_prod]; rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
      rw [hprod_eq, ← sum_offdiag_Icc_symm R Φ_prod fun r s ↦ Finset.sum_comm.trans
        (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _),
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r hr ↦ by rw [← Finset.add_sum_erase _ _ hr, add_comm]
    have hdiag_tot : (∑ r ∈ Finset.Icc (1 : ℕ) R, Φ_inter r r) ≤
        (∑ r ∈ Finset.Icc (1 : ℕ) R, Φ_prod r r) +
          (1 + C_univ_diag + C_mid_diag) * momentEN μ f N := by
      rw [hEN_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun r hr ↦ ?_; have hr1 := (Finset.mem_Icc.mp hr).1
      dsimp only [Φ_inter, Φ_prod]
      have h1 : (∑ m ∈ B r, ∑ n ∈ B r, μ.real (A m ∩ A n)) =
          E r + ∑ m ∈ B r, ∑ n ∈ (B r).erase m, μ.real (A m ∩ A n) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun m hm ↦ by
          rw [← Finset.add_sum_erase _ _ hm, Set.inter_self, add_comm]
      have h2 := Finset.sum_le_sum (s := B r) fun m _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun n ↦ μ.real (A m) * μ.real (A n)) (Finset.erase_subset m (B r))
        fun _ _ _ ↦ by positivity
      have h3 : (∑ m ∈ B r, ∑ n ∈ (B r).erase m, μ.real (A m ∩ A n)) ≤
          (∑ m ∈ B r, ∑ n ∈ (B r).erase m, μ.real (A m) * μ.real (A n)) +
            (C_univ_diag + C_mid_diag) * E r := by
        have hstep := Finset.sum_le_sum (s := B r) fun m hm ↦
          Finset.sum_le_sum (s := (B r).erase m) fun n hn ↦
            sys_inter_measure_le S (by omega) hr1 hr1 (Finset.mem_inter.mp hm).1
              (Finset.mem_inter.mp (Finset.mem_of_mem_erase hn)).1
        simp_rw [Finset.sum_add_distrib] at hstep
        linarith [sys_univ_diag_block_le S hk hCov0 hCov hr1 N,
          sys_mid_diag_block_le S hk hτ0 hτ1 hCI hp_bounds hI_card hr1 N]
      linarith
    have hoff_tot : 2 * (∑ r ∈ Finset.Icc (1 : ℕ) R, ∑ s ∈ Finset.Ioc r R, Φ_inter r s) ≤
        2 * (∑ r ∈ Finset.Icc (1 : ℕ) R, ∑ s ∈ Finset.Ioc r R, Φ_prod r s) +
          (C_univ_off + C_mid_off) * momentEN μ f N := by
      have hgeom_half : ((2 : ℝ) ^ (-(1 / 2 : ℝ))) / (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))) ≤ 4 := by
        have h1 := Real.rpow_le_rpow (by positivity)
          (by norm_num : (2 : ℝ) ^ (-1 : ℝ) ≤ (4 / 5 : ℝ) ^ 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rw [← Real.rpow_mul two_pos.le, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h1
        norm_num at h1; rw [div_le_iff₀ (by linarith)]; linarith
      rw [hEN_eq, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun r hr ↦ ?_; have hr1 := (Finset.mem_Icc.mp hr).1
      have hsum_s : ∑ s ∈ Finset.Ioc r R, Φ_inter r s ≤ (∑ s ∈ Finset.Ioc r R, Φ_prod r s) +
          ((2 : ℝ) ^ k * C_ov * (2 : ℝ) ^ (k + 1) * 4 +
            (2 ^ k : ℝ) * (8 * (2 : ℝ) ^ k * 2 ^ (k + 1) * C_mid_factor_off * C_geom_mid)) *
              E r := calc
        _ ≤ ∑ s ∈ Finset.Ioc r R, (Φ_prod r s +
              ((2 : ℝ) ^ k * C_ov * (2 : ℝ) ^ (k + 1) * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (s - r) +
                (2 ^ k : ℝ) * (8 * (2 : ℝ) ^ k * 2 ^ (k + 1) * C_mid_factor_off) *
                  r_mid ^ (s - r)) * E r) := Finset.sum_le_sum fun s hs ↦ by
            have hs_gt := (Finset.mem_Ioc.mp hs).1
            have hrR := lt_of_lt_of_le hs_gt (Finset.mem_Ioc.mp hs).2
            have hstep := Finset.sum_le_sum (s := B r) fun m hm ↦
              Finset.sum_le_sum (s := B s) fun n hn ↦
                sys_inter_measure_le S (by omega) hr1 (by omega)
                  (Finset.mem_inter.mp hm).1 (Finset.mem_inter.mp hn).1
            simp_rw [Finset.sum_add_distrib] at hstep
            linarith [sys_univ_off_block_le S hk hCov0 hp_anti hCov hr1 hs_gt N hrR hN0,
              sys_mid_off_block_le S hk hτ0 hτ1 hCI hp_bounds hI_card hr1 hs_gt N hrR hN0]
        _ = (∑ s ∈ Finset.Ioc r R, Φ_prod r s) +
              ((2 : ℝ) ^ k * C_ov * (2 : ℝ) ^ (k + 1) *
                ∑ s ∈ Finset.Ioc r R, ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (s - r)) * E r +
              ((2 ^ k : ℝ) * (8 * (2 : ℝ) ^ k * 2 ^ (k + 1) * C_mid_factor_off) *
                ∑ s ∈ Finset.Ioc r R, r_mid ^ (s - r)) * E r := by
            simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]; ring
        _ ≤ (∑ s ∈ Finset.Ioc r R, Φ_prod r s) +
              ((2 : ℝ) ^ k * C_ov * (2 : ℝ) ^ (k + 1) * 4) * E r +
              ((2 ^ k : ℝ) * (8 * (2 : ℝ) ^ k * 2 ^ (k + 1) * C_mid_factor_off) * C_geom_mid) *
                E r := by
            have := hE_nn r
            have hg1 := (sum_Ioc_sub_rpow_le (Real.rpow_nonneg two_pos.le _)
              (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)) r R).trans hgeom_half
            have hg2 := sum_Ioc_sub_rpow_le hr_mid_pos.le hr_mid_lt1 r R; gcongr
        _ = _ := by ring
      have : 2 * ((2 : ℝ) ^ k * C_ov * (2 : ℝ) ^ (k + 1) * 4 +
            (2 ^ k : ℝ) * (8 * (2 : ℝ) ^ k * 2 ^ (k + 1) * C_mid_factor_off * C_geom_mid)) =
          C_univ_off + C_mid_off := by dsimp only [C_univ_off, C_mid_off]; ring
      linarith
    rw [hMN_eq, hEN_sq]; linarith

end Papers.arxiv_2412_12070
