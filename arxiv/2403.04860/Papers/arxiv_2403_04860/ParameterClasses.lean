module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hedy Attouch, Jalal Fadili, and Vyacheslav
   Kungurtsev, "The stochastic Ravine accelerated gradient method with general extrapolation
   coefficients", arXiv:2403.04860 (v1), https://arxiv.org/abs/2403.04860. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Papers.arxiv_2403_04860.ExtrapolationDefs

import PaperLib.Analysis.SpecificLimits.StolzCesaro
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Special Extrapolation Parameter Classes and Asymptotics (`arxiv-2403.04860`)

Deterministic parameter-class inequalities, asymptotic equivalences, and weight formulas for
Section 5 (plus automatic divergence of `∑_k t_{k+1} / t_k^2` under `(K_1)`) of Hedy Attouch,
Jalal Fadili, and Vyacheslav Kungurtsev, *"The stochastic Ravine accelerated gradient method with
general extrapolation coefficients"* (`arXiv:2403.04860v1`), under standard Lean axioms.

## Source correspondence (`main.tex`, `arXiv:2403.04860v1`)
- Divergence `∑_k t_{k+1} / t_k^2 = +∞` (lines 865, 1658): `not_summable_extrapWeight_succ_div_sq`.
- Special class (`\label{eq.special_class}`, `\label{pr.special_class_ineq}`,
  `\label{pr.special_class_equiv}`, lines 1615–1641): `SatisfiesSpecialClass`,
  `SatisfiesSpecialClass.extrapWeight_succ_le`, `extrapWeight_succ_isEquivalent_of_tendsto`.
- Regimes 1–3 (lines 1646–1729): `extrapWeight_one_sub_div_succ`, `extrapWeight_div_add_succ`,
  `extrapWeight_isEquivalent_one_sub_div_rpow`, `extrapWeight_const_of_one_le`.
-/

public section
noncomputable section

open Asymptotics Filter Finset Set Topology

namespace Papers.arxiv_2403_04860

/-! ### 1. Automatic divergence of `∑_k t_{k+1} / t_k^2` under `(K_1)` -/

private lemma log_sub_log_le_div_sq {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hba : b ≤ a + 1) :
    Real.log b - Real.log a ≤ b / a ^ 2 := by
  have ha0 : 0 < a := zero_lt_one.trans_le ha; have hb0 : 0 < b := zero_lt_one.trans_le hb
  rcases le_or_gt b a with hle | hlt
  · linarith [Real.log_le_log hb0 hle, div_nonneg hb0.le (sq_nonneg a)]
  · rw [← Real.log_div hb0.ne' ha0.ne']
    have h2 : b / a - 1 ≤ 1 / a := by
      rw [show b / a - 1 = (b - a) / a by field_simp]
      exact div_le_div_of_nonneg_right (by linarith) ha0.le
    have h3 : 1 / a ≤ b / a ^ 2 := by
      rw [show 1 / a = a / a ^ 2 by field_simp]
      exact div_le_div_of_nonneg_right hlt.le (sq_nonneg a)
    linarith [Real.log_le_sub_one_of_pos (div_pos hb0 ha0)]

/-- Whenever `1 ≤ t_k` and `(K_1)` hold from `K₀`, `∑_k t_{k+1} / t_k^2` diverges. -/
theorem not_summable_extrapWeight_succ_div_sq_of_from {K₀ : ℕ} {α : ℕ → ℝ}
    (ht : ∀ k ≥ K₀, 1 ≤ extrapWeight α k) (hk1 : SatisfiesK1From K₀ α) :
    ¬ Summable fun k : ℕ ↦ extrapWeight α (k + 1) / extrapWeight α k ^ 2 := by
  have hk1' := satisfiesK1From_iff.mp hk1; intro hsum
  let g : ℕ → ℝ := fun n ↦ extrapWeight α (K₀ + n + 1) / extrapWeight α (K₀ + n) ^ 2
  have hg_sum : Summable g := by
    simpa [g, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
      (summable_nat_add_iff K₀).mpr hsum
  have hg_nn : ∀ n : ℕ, 0 ≤ g n := fun n ↦
    div_nonneg (zero_le_one.trans (ht (K₀ + n + 1) (by omega))) (sq_nonneg _)
  have hstep : ∀ n : ℕ,
      Real.log (extrapWeight α (K₀ + (n + 1))) - Real.log (extrapWeight α (K₀ + n)) ≤ g n := by
    intro n; have ha := ht (K₀ + n) (by omega); rw [show K₀ + (n + 1) = K₀ + n + 1 by omega]
    exact log_sub_log_le_div_sq ha (ht (K₀ + n + 1) (by omega))
      (extrapWeight_succ_le_add_one (zero_le_one.trans ha) (hk1' (K₀ + n) (by omega)))
  let M : ℝ := Real.exp (Real.log (extrapWeight α K₀) + ∑' n : ℕ, g n)
  have ht_le : ∀ m : ℕ, extrapWeight α (K₀ + m) ≤ M := fun m ↦ by
    have htel := (Finset.sum_range_sub (fun n ↦ Real.log (extrapWeight α (K₀ + n))) m).symm
    rw [Nat.add_zero] at htel
    have hsum_le := (Finset.sum_le_sum fun n _ ↦ hstep n).trans
      (hg_sum.sum_le_tsum (Finset.range m) fun n _ ↦ hg_nn n)
    rw [← Real.exp_log (zero_lt_one.trans_le (ht (K₀ + m) (by omega)))]
    exact Real.exp_le_exp.mpr (by linarith)
  have hg_ge : ∀ n : ℕ, 1 / M ^ 2 ≤ g n := fun n ↦ by
    have ha0 : 0 < extrapWeight α (K₀ + n) := zero_lt_one.trans_le (ht (K₀ + n) (by omega))
    exact (one_div_le_one_div_of_le (pow_pos ha0 2) (pow_le_pow_left₀ ha0.le (ht_le n) 2)).trans
      (div_le_div_of_nonneg_right (ht (K₀ + n + 1) (by omega)) (sq_nonneg _))
  have hle0 := ge_of_tendsto hg_sum.tendsto_atTop_zero (Filter.Eventually.of_forall hg_ge)
  linarith [one_div_pos.mpr (pow_pos (Real.exp_pos (Real.log (extrapWeight α K₀) + ∑' n, g n)) 2)]

/-- Whenever `α_k ≥ 0` for `k ≥ 1` and `(K_1)` holds, `∑_k t_{k+1} / t_k^2` diverges. -/
theorem not_summable_extrapWeight_succ_div_sq {α : ℕ → ℝ}
    (hα : ∀ k ≥ 1, 0 ≤ α k) (hk1 : SatisfiesK1 α) :
    ¬ Summable fun k : ℕ ↦ extrapWeight α (k + 1) / extrapWeight α k ^ 2 :=
  not_summable_extrapWeight_succ_div_sq_of_from
    (fun _ hk ↦ one_le_extrapWeight_of_nonneg fun j hj ↦ hα j (hk.trans hj))
    (satisfiesK1From_iff.mpr (satisfiesK1_iff.mp hk1))

/-! ### 2. Special parameter class and deterministic weight bounds -/

/-- Thresholded special parameter-class condition from index `K₀`. -/
def SatisfiesSpecialClassFrom (K₀ : ℕ) (c : ℝ) (α : ℕ → ℝ) : Prop :=
  c ∈ Set.Ico 0 1 ∧ (∀ k ≥ K₀, α k ∈ Set.Ico 0 1) ∧
    ∀ k ≥ K₀, 1 / (1 - α (k + 1)) - 1 / (1 - α k) ≤ c

theorem satisfiesSpecialClassFrom_def (K₀ : ℕ) (c : ℝ) (α : ℕ → ℝ) :
    SatisfiesSpecialClassFrom K₀ c α = (c ∈ Set.Ico 0 1 ∧ (∀ k ≥ K₀, α k ∈ Set.Ico 0 1) ∧
      ∀ k ≥ K₀, 1 / (1 - α (k + 1)) - 1 / (1 - α k) ≤ c) := by rfl

@[simp, grind =] theorem satisfiesSpecialClassFrom_iff {K₀ : ℕ} {c : ℝ} {α : ℕ → ℝ} :
    SatisfiesSpecialClassFrom K₀ c α ↔ c ∈ Set.Ico 0 1 ∧ (∀ k ≥ K₀, α k ∈ Set.Ico 0 1) ∧
      ∀ k ≥ K₀, 1 / (1 - α (k + 1)) - 1 / (1 - α k) ≤ c := by rfl

/-- Special parameter-class condition (`K₀ = 1`). -/
def SatisfiesSpecialClass (c : ℝ) (α : ℕ → ℝ) : Prop := SatisfiesSpecialClassFrom 1 c α

theorem satisfiesSpecialClass_def (c : ℝ) (α : ℕ → ℝ) :
    SatisfiesSpecialClass c α = (c ∈ Set.Ico 0 1 ∧ (∀ k ≥ 1, α k ∈ Set.Ico 0 1) ∧
      ∀ k ≥ 1, 1 / (1 - α (k + 1)) - 1 / (1 - α k) ≤ c) := by rfl

@[simp, grind =] theorem satisfiesSpecialClass_iff {c : ℝ} {α : ℕ → ℝ} :
    SatisfiesSpecialClass c α ↔ c ∈ Set.Ico 0 1 ∧ (∀ k ≥ 1, α k ∈ Set.Ico 0 1) ∧
      ∀ k ≥ 1, 1 / (1 - α (k + 1)) - 1 / (1 - α k) ≤ c := by rfl

private lemma prod_Icc_succ_step_local (α : ℕ → ℝ) (k n : ℕ) :
    (∏ j ∈ Finset.Icc (k + 1) (k + 1 + (n + 1)), α j) =
      α (k + 1) * ∏ j ∈ Finset.Icc (k + 2) (k + 2 + n), α j := by
  have hset : Finset.Icc (k + 1) (k + 1 + (n + 1)) =
      insert (k + 1) (Finset.Icc (k + 2) (k + 2 + n)) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hset, Finset.prod_insert (by simp)]

private lemma specialClassFrom_partialSum_le {K₀ : ℕ} {c : ℝ} {α : ℕ → ℝ}
    (h : SatisfiesSpecialClassFrom K₀ c α) : ∀ (N : ℕ) {k : ℕ}, K₀ ≤ k →
      1 + ∑ m ∈ Finset.range N, (∏ j ∈ Finset.Icc (k + 1) (k + 1 + m), α j) ≤
        1 / ((1 - c) * (1 - α k)) := by
  rcases h with ⟨⟨hc0, hc1⟩, hα, hstep⟩; have h1c : 0 < 1 - c := sub_pos.mpr hc1
  intro N; induction N with
  | zero =>
    intro k hk; simp only [Finset.range_zero, Finset.sum_empty, add_zero]
    exact (one_le_div (mul_pos h1c (sub_pos.mpr (hα k hk).2))).mpr (by nlinarith [(hα k hk).1])
  | succ n ih =>
    intro k hk; have hαk1 := hα (k + 1) (by omega)
    have hsum_rec : 1 + ∑ m ∈ Finset.range (n + 1), (∏ j ∈ Finset.Icc (k + 1) (k + 1 + m), α j) =
        1 + α (k + 1) * (1 + ∑ m ∈ Finset.range n, ∏ j ∈ Finset.Icc (k + 2) (k + 2 + m), α j) := by
      rw [Finset.sum_range_succ']
      have h0 : (∏ j ∈ Finset.Icc (k + 1) (k + 1 + 0), α j) = α (k + 1) := by simp
      simp_rw [prod_Icc_succ_step_local α k, h0, ← Finset.mul_sum]; ring
    have hmul := mul_le_mul_of_nonneg_left (ih (by omega : K₀ ≤ k + 1)) hαk1.1
    have hne1 : 1 - c ≠ 0 := h1c.ne'; have hne2 : 1 - α (k + 1) ≠ 0 := (sub_pos.mpr hαk1.2).ne'
    have hid : 1 + α (k + 1) * (1 / ((1 - c) * (1 - α (k + 1)))) =
        (1 / (1 - α (k + 1)) - c) / (1 - c) := by field_simp; ring
    have hle := div_le_div_of_nonneg_right
      (by linarith [hstep k hk] : 1 / (1 - α (k + 1)) - c ≤ 1 / (1 - α k)) h1c.le
    rw [div_div, mul_comm (1 - α k) (1 - c)] at hle; linarith

/-- Thresholded `(K_0)` follows from `SatisfiesSpecialClassFrom`. -/
theorem SatisfiesSpecialClassFrom.satisfiesK0From {K₀ : ℕ} {c : ℝ} {α : ℕ → ℝ}
    (h : SatisfiesSpecialClassFrom K₀ c α) : SatisfiesK0From K₀ α :=
  satisfiesK0From_iff.mpr fun k hk ↦ summable_prod_Icc_of_succ <|
    summable_of_sum_range_le (c := 1 / ((1 - c) * (1 - α k)) - 1)
      (fun _ ↦ Finset.prod_nonneg fun j hj ↦
        (h.2.1 j (hk.trans ((Nat.le_succ k).trans (Finset.mem_Icc.mp hj).1))).1)
      fun N ↦ by linarith [specialClassFrom_partialSum_le h N hk]

/-- Condition `(K_0)` follows from `SatisfiesSpecialClassFrom` at any threshold `K₀`. -/
theorem SatisfiesSpecialClassFrom.satisfiesK0 {K₀ : ℕ} {c : ℝ} {α : ℕ → ℝ}
    (h : SatisfiesSpecialClassFrom K₀ c α) : SatisfiesK0 α := h.satisfiesK0From.satisfiesK0

/-- Condition `(K_0)` follows from `SatisfiesSpecialClass`. -/
theorem SatisfiesSpecialClass.satisfiesK0 {c : ℝ} {α : ℕ → ℝ}
    (h : SatisfiesSpecialClass c α) : SatisfiesK0 α := SatisfiesSpecialClassFrom.satisfiesK0 h

/-- Explicit upper bound `t_{k+1} ≤ 1 / ((1 - c)(1 - α_k))` for `k ≥ K₀`. -/
theorem SatisfiesSpecialClassFrom.extrapWeight_succ_le {K₀ : ℕ} {c : ℝ} {α : ℕ → ℝ}
    (h : SatisfiesSpecialClassFrom K₀ c α) :
    ∀ k ≥ K₀, extrapWeight α (k + 1) ≤ 1 / ((1 - c) * (1 - α k)) := fun k hk ↦ by
  rw [extrapWeight_succ]; exact add_le_of_le_sub_left <| Real.tsum_le_of_sum_range_le
    (fun _ ↦ Finset.prod_nonneg fun j hj ↦
      (h.2.1 j (hk.trans ((Nat.le_succ k).trans (Finset.mem_Icc.mp hj).1))).1)
    fun N ↦ by linarith [specialClassFrom_partialSum_le h N hk]

/-- Explicit upper bound `t_{k+1} ≤ 1 / ((1 - c)(1 - α_k))` for `k ≥ 1`. -/
theorem SatisfiesSpecialClass.extrapWeight_succ_le {c : ℝ} {α : ℕ → ℝ}
    (h : SatisfiesSpecialClass c α) : ∀ k ≥ 1, extrapWeight α (k + 1) ≤ 1 / ((1 - c) * (1 - α k)) :=
  SatisfiesSpecialClassFrom.extrapWeight_succ_le h

private lemma extrapWeight_succ_sq_sub_sq_le_of_specialClassFrom {K₀ : ℕ} {c : ℝ} {α : ℕ → ℝ}
    (hK₀ : 1 ≤ K₀) (h : SatisfiesSpecialClassFrom K₀ c α) :
    ∀ k ≥ K₀, extrapWeight α (k + 1) ^ 2 - extrapWeight α k ^ 2 ≤
      (2 * c / (1 - c)) * extrapWeight α (k + 1) := by
  have hk0 := satisfiesK0From_iff.mp h.satisfiesK0From; have hub := h.extrapWeight_succ_le
  rcases h with ⟨⟨hc0, hc1⟩, hα, _⟩; have h1c : 0 < 1 - c := sub_pos.mpr hc1; intro k hk
  have hrec := extrapWeight_eq_one_add_mul (hK₀.trans hk) (hk0 (k + 1) (by omega))
  have h1α : 0 < 1 - α k := sub_pos.mpr (hα k hk).2
  have ht_succ_ge := one_le_extrapWeight_of_nonneg (α := α) (k := k + 1) fun j hj ↦
    (hα j (by omega)).1
  have ht_ge := one_le_extrapWeight_of_nonneg (α := α) (k := k) fun j hj ↦ (hα j (hk.trans hj)).1
  have hdiff_le : extrapWeight α (k + 1) - extrapWeight α k ≤ c / (1 - c) := by
    have hmul := (mul_le_mul_of_nonneg_left (hub k hk) h1α.le).trans_eq
      (by have := h1α.ne'; field_simp : (1 - α k) * (1 / ((1 - c) * (1 - α k))) = 1 / (1 - c))
    have hc_eq : 1 / (1 - c) - 1 = c / (1 - c) := by have := h1c.ne'; field_simp; ring
    linarith
  rcases le_or_gt (extrapWeight α (k + 1)) (extrapWeight α k) with hle | hgt
  · linarith [pow_le_pow_left₀ (zero_le_one.trans ht_succ_ge) hle 2,
      mul_nonneg (div_nonneg (by linarith : 0 ≤ 2 * c) h1c.le) (zero_le_one.trans ht_succ_ge)]
  · have hprod := mul_le_mul hdiff_le
      (by linarith : extrapWeight α (k + 1) + extrapWeight α k ≤ 2 * extrapWeight α (k + 1))
      (by linarith) (div_nonneg hc0 h1c.le)
    linarith [show extrapWeight α (k + 1) ^ 2 - extrapWeight α k ^ 2 =
        (extrapWeight α (k + 1) - extrapWeight α k) *
          (extrapWeight α (k + 1) + extrapWeight α k) by ring,
      show (c / (1 - c)) * (2 * extrapWeight α (k + 1)) =
        (2 * c / (1 - c)) * extrapWeight α (k + 1) by ring]

/-- If `1 ≤ K₀`, `SatisfiesSpecialClassFrom K₀ c α`, and `c ≤ 1/3`, then `SatisfiesK1From K₀ α`. -/
theorem SatisfiesSpecialClassFrom.satisfiesK1From {K₀ : ℕ} {c : ℝ} {α : ℕ → ℝ}
    (hK₀ : 1 ≤ K₀) (h : SatisfiesSpecialClassFrom K₀ c α) (hc : c ≤ 1 / 3) :
    SatisfiesK1From K₀ α :=
  satisfiesK1From_iff.mpr fun k hk ↦
    (extrapWeight_succ_sq_sub_sq_le_of_specialClassFrom hK₀ h k hk).trans
      (mul_le_of_le_one_left
        (zero_le_one.trans (one_le_extrapWeight_of_nonneg fun j hj ↦ (h.2.1 j (by omega)).1))
        ((div_le_one (sub_pos.mpr h.1.2)).mpr (by linarith)))

/-- Under `SatisfiesSpecialClass c α` with `c ≤ 1/3`, condition `(K_1)` holds. -/
theorem SatisfiesSpecialClass.satisfiesK1 {c : ℝ} {α : ℕ → ℝ}
    (h : SatisfiesSpecialClass c α) (hc : c ≤ 1 / 3) : SatisfiesK1 α :=
  satisfiesK1_iff.mpr (satisfiesK1From_iff.mp (h.satisfiesK1From le_rfl hc))

/-- If `1 ≤ K₀`, `SatisfiesSpecialClassFrom K₀ c α`, and `c < 1/3`, `(K_1^+)` holds from `K₀`. -/
theorem SatisfiesSpecialClassFrom.satisfiesK1PlusFrom {K₀ : ℕ} {c : ℝ} {α : ℕ → ℝ}
    (hK₀ : 1 ≤ K₀) (h : SatisfiesSpecialClassFrom K₀ c α) (hc : c < 1 / 3) :
    SatisfiesK1PlusFrom K₀ (2 * c / (1 - c)) α :=
  satisfiesK1PlusFrom_iff.mpr ⟨⟨div_nonneg (by linarith [h.1.1]) (sub_pos.mpr h.1.2).le,
    (div_lt_one (sub_pos.mpr h.1.2)).mpr (by linarith)⟩,
    extrapWeight_succ_sq_sub_sq_le_of_specialClassFrom hK₀ h⟩

/-- Under `SatisfiesSpecialClass c α` with `c < 1/3`, `(K_1^+)` holds with `2 * c / (1 - c)`. -/
theorem SatisfiesSpecialClass.satisfiesK1Plus {c : ℝ} {α : ℕ → ℝ}
    (h : SatisfiesSpecialClass c α) (hc : c < 1 / 3) : SatisfiesK1Plus (2 * c / (1 - c)) α :=
  satisfiesK1Plus_iff.mpr (satisfiesK1PlusFrom_iff.mp (h.satisfiesK1PlusFrom le_rfl hc))

/-! ### 3. Asymptotic equivalence of `t_{k+1}` -/

private lemma tendsto_zero_of_le_mul_sub_succ {p : ℕ → ℝ}
    (hp_nn : ∀ m : ℕ, 0 ≤ p m) (hp_anti : ∀ m : ℕ, p (m + 1) ≤ p m) {C : ℝ} (hC : 0 < C) (N₀ : ℕ)
    (hbound : ∀ m : ℕ, p m ≤ C * ((N₀ + m : ℕ) : ℝ) * (p m - p (m + 1))) :
    Tendsto p atTop (𝓝 0) := by
  have hbdd : BddBelow (Set.range p) := ⟨0, by rintro _ ⟨m, rfl⟩; exact hp_nn m⟩
  have htend := tendsto_atTop_ciInf (antitone_nat_of_succ_le hp_anti) hbdd
  set μ : ℝ := ⨅ m : ℕ, p m; suffices hμ_eq : μ = 0 by simpa [hμ_eq] using htend
  by_contra hne; have hμ_pos : 0 < μ := lt_of_le_of_ne (le_ciInf hp_nn) (Ne.symm hne)
  let g : ℕ → ℝ := fun m ↦ p m - p (m + 1)
  have hg_sum : Summable g := summable_of_sum_range_le (c := p 0)
    (fun m ↦ sub_nonneg.mpr (hp_anti m)) fun M ↦ by linarith [Finset.sum_range_sub' p M, hp_nn M]
  have hinv_le : ∀ m : ℕ, (μ / C) * ((N₀ + (m + 1) : ℕ) : ℝ)⁻¹ ≤ g (m + 1) := fun m ↦ by
    have hpos : 0 < C * ((N₀ + (m + 1) : ℕ) : ℝ) := mul_pos hC (by exact_mod_cast Nat.succ_pos _)
    rw [← div_eq_mul_inv, div_div, div_le_iff₀ hpos]
    linarith [ciInf_le hbdd (m + 1), hbound (m + 1)]
  have hsum_scaled := Summable.of_nonneg_of_le
    (fun _ ↦ mul_nonneg (div_nonneg hμ_pos.le hC.le) (by positivity)) hinv_le
    ((summable_nat_add_iff 1).mpr hg_sum)
  have hconst_ne : μ / C ≠ 0 := div_ne_zero hμ_pos.ne' hC.ne'
  have hsum_inv_shift : Summable fun m : ℕ ↦ ((N₀ + 1 + m : ℕ) : ℝ)⁻¹ :=
    (hsum_scaled.mul_left (μ / C)⁻¹).congr fun m ↦ by
      rw [show N₀ + (m + 1) = N₀ + 1 + m by omega, ← mul_assoc, inv_mul_cancel₀ hconst_ne, one_mul]
  exact Real.not_summable_natCast_inv
    ((summable_nat_add_iff (N₀ + 1)).mp (by simpa [Nat.add_comm] using hsum_inv_shift))

private lemma extrapWeight_succ_ge_of_diff_bounds {K₁ : ℕ} {d c₁ : ℝ} {α : ℕ → ℝ}
    (hd1 : d < 1) (hc₁ : c₁ ∈ Set.Ico 0 1) (hα : ∀ j ≥ K₁, α j ∈ Set.Ico 0 1)
    (hlo : ∀ j ≥ K₁, d ≤ 1 / (1 - α (j + 1)) - 1 / (1 - α j))
    (hhi : ∀ j ≥ K₁, 1 / (1 - α (j + 1)) - 1 / (1 - α j) ≤ c₁) :
    ∀ k ≥ K₁, 1 / ((1 - d) * (1 - α k)) ≤ extrapWeight α (k + 1) := by
  have hk0 := satisfiesK0From_iff.mp (SatisfiesSpecialClassFrom.satisfiesK0From ⟨hc₁, hα, hhi⟩)
  have h1d : 0 < 1 - d := sub_pos.mpr hd1; have h1c₁ : 0 < 1 - c₁ := sub_pos.mpr hc₁.2
  let u : ℕ → ℝ := fun j ↦ 1 / (1 - α j); let L : ℕ → ℝ := fun j ↦ u j / (1 - d)
  have hu_pos : ∀ j ≥ K₁, 1 ≤ u j := fun j hj ↦
    (one_le_div (sub_pos.mpr (hα j hj).2)).mpr (by linarith [(hα j hj).1])
  have hL_step : ∀ j ≥ K₁, L j ≤ 1 + α (j + 1) * L (j + 1) := fun j hj ↦ by
    have hne1 : 1 - d ≠ 0 := h1d.ne'
    have hne2 : 1 - α (j + 1) ≠ 0 := (sub_pos.mpr (hα (j + 1) (by omega)).2).ne'
    have hid : 1 + α (j + 1) * L (j + 1) = (u (j + 1) - d) / (1 - d) := by
      dsimp [L, u]; field_simp; ring
    rw [hid]; exact div_le_div_of_nonneg_right (by linarith [hlo j hj]) h1d.le
  intro k hk; let δ : ℕ → ℝ := fun j ↦ L j - extrapWeight α (j + 1)
  have hδ_step : ∀ j ≥ K₁, δ j ≤ α (j + 1) * δ (j + 1) := fun j hj ↦ by
    have := extrapWeight_eq_one_add_mul (Nat.le_add_left 1 j) (hk0 (j + 2) (by omega))
    dsimp [δ]; linarith [hL_step j hj]
  let P : ℕ → ℝ := fun m ↦ ∏ i ∈ Finset.range m, α (k + 1 + i)
  have hP_nn : ∀ m : ℕ, 0 ≤ P m := fun m ↦
    Finset.prod_nonneg fun i _ ↦ (hα (k + 1 + i) (by omega)).1
  have hδ_iter : ∀ m : ℕ, δ k ≤ P m * δ (k + m) := by
    intro m; induction m with
    | zero => simp [P]
    | succ m ih =>
      rw [show P (m + 1) = P m * α (k + 1 + m) from Finset.prod_range_succ _ m,
        show k + 1 + m = k + m + 1 by omega, show k + (m + 1) = k + m + 1 by omega, mul_assoc]
      exact ih.trans (mul_le_mul_of_nonneg_left (hδ_step (k + m) (by omega)) (hP_nn m))
  let p : ℕ → ℝ := fun m ↦ P m * u (k + m)
  have hδ_le_p : ∀ m : ℕ, δ k ≤ p m / (1 - d) := fun m ↦ by
    have ht_nn : 0 ≤ extrapWeight α (k + m + 1) :=
      zero_le_one.trans (one_le_extrapWeight_of_nonneg fun j hj ↦ (hα j (by omega)).1)
    exact (hδ_iter m).trans ((mul_le_mul_of_nonneg_left
      (by dsimp [δ]; linarith : δ (k + m) ≤ L (k + m)) (hP_nn m)).trans_eq (by dsimp [p, L]; ring))
  have hp_diff : ∀ m : ℕ, p m - p (m + 1) = P m * (1 - (u (k + m + 1) - u (k + m))) := fun m ↦ by
    have hne : 1 - α (k + m + 1) ≠ 0 := (sub_pos.mpr (hα (k + m + 1) (by omega)).2).ne'
    have hαu : α (k + m + 1) * u (k + m + 1) = u (k + m + 1) - 1 := by dsimp [u]; field_simp; ring
    dsimp [p]
    rw [show P (m + 1) = P m * α (k + 1 + m) from Finset.prod_range_succ _ m,
      show k + 1 + m = k + m + 1 by omega, show k + (m + 1) = k + m + 1 by omega, mul_assoc, hαu]
    ring
  have hu_growth : ∀ m : ℕ, u (k + m) ≤ u k + (m : ℝ) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      push_cast; rw [show k + (m + 1) = k + m + 1 by omega]; linarith [hhi (k + m) (by omega)]
  let N₀ : ℕ := Nat.ceil (u k) + 1
  have hp_nn : ∀ m : ℕ, 0 ≤ p m := fun m ↦
    mul_nonneg (hP_nn m) (zero_le_one.trans (hu_pos (k + m) (by omega)))
  have hp_anti : ∀ m : ℕ, p (m + 1) ≤ p m := fun m ↦ by
    linarith [hp_diff m, mul_nonneg (hP_nn m)
      (by linarith [hhi (k + m) (by omega), hc₁.2] : 0 ≤ 1 - (u (k + m + 1) - u (k + m)))]
  have hp_bound : ∀ m : ℕ, p m ≤ (1 / (1 - c₁)) * ((N₀ + m : ℕ) : ℝ) * (p m - p (m + 1)) := by
    intro m; have hdiff_ge : P m * (1 - c₁) ≤ p m - p (m + 1) :=
      (hp_diff m).symm ▸ mul_le_mul_of_nonneg_left (by linarith [hhi (k + m) (by omega)]) (hP_nn m)
    have hu_le_nat : u (k + m) ≤ ((N₀ + m : ℕ) : ℝ) := by
      push_cast [N₀]; linarith [Nat.le_ceil (u k), hu_growth m]
    exact (mul_le_mul_of_nonneg_left hu_le_nat (hP_nn m)).trans
      ((by have := h1c₁.ne'; field_simp :
        P m * ((N₀ + m : ℕ) : ℝ) = (1 / (1 - c₁)) * ((N₀ + m : ℕ) : ℝ) * (P m * (1 - c₁))).trans_le
        (mul_le_mul_of_nonneg_left hdiff_ge (by positivity)))
  have hp_div_zero : Tendsto (fun m : ℕ ↦ p m / (1 - d)) atTop (𝓝 0) := by
    simpa using (tendsto_zero_of_le_mul_sub_succ hp_nn hp_anti (one_div_pos.mpr h1c₁) N₀
      hp_bound).div_const (1 - d)
  have hδ_nonpos : δ k ≤ 0 := ge_of_tendsto hp_div_zero (Filter.Eventually.of_forall hδ_le_p)
  have hLk_eq : L k = 1 / ((1 - d) * (1 - α k)) := by
    dsimp [L, u]; rw [div_div, mul_comm (1 - α k) (1 - d)]
  dsimp [δ] at hδ_nonpos; linarith

private lemma extrapWeight_succ_eq_of_diff_eq {K₁ : ℕ} {c : ℝ} {α : ℕ → ℝ}
    (hc : c ∈ Set.Ico 0 1) (hα : ∀ j ≥ K₁, α j ∈ Set.Ico 0 1)
    (heq : ∀ j ≥ K₁, 1 / (1 - α (j + 1)) - 1 / (1 - α j) = c) :
    ∀ k ≥ K₁, extrapWeight α (k + 1) = 1 / ((1 - c) * (1 - α k)) := fun k hk ↦
  le_antisymm
    ((SatisfiesSpecialClassFrom.extrapWeight_succ_le ⟨hc, hα, fun j hj ↦ (heq j hj).le⟩) k hk)
    (extrapWeight_succ_ge_of_diff_bounds hc.2 hc hα (fun j hj ↦ (heq j hj).ge)
      (fun j hj ↦ (heq j hj).le) k hk)

private lemma inv_mul_div_inv_mul {x y z : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    (1 / (x * z)) / (1 / (y * z)) = y / x := by field_simp

/-- Thresholded asymptotic equivalence `t_{k+1} ~ 1 / ((1 - c)(1 - α_k))` as `k → ∞`. -/
theorem extrapWeight_succ_isEquivalent_of_tendsto_from {K₀ : ℕ} {c : ℝ} {α : ℕ → ℝ}
    (hc : c ∈ Set.Ico 0 1) (hα : ∀ k ≥ K₀, α k ∈ Set.Ico 0 1)
    (htend : Tendsto (fun k : ℕ ↦ 1 / (1 - α (k + 1)) - 1 / (1 - α k)) atTop (𝓝 c)) :
    (fun k : ℕ ↦ extrapWeight α (k + 1)) ~[atTop] (fun k : ℕ ↦ 1 / ((1 - c) * (1 - α k))) := by
  let v : ℕ → ℝ := fun k ↦ 1 / ((1 - c) * (1 - α k)); have h1c : 0 < 1 - c := sub_pos.mpr hc.2
  have hv_pos : ∀ k ≥ K₀, 0 < v k := fun k hk ↦
    one_div_pos.mpr (mul_pos h1c (sub_pos.mpr (hα k hk).2))
  refine isEquivalent_of_tendsto_one (tendsto_order.mpr ⟨?_, ?_⟩)
  · intro a ha; rcases le_or_gt a 0 with ha0 | ha_pos
    · filter_upwards [eventually_ge_atTop K₀] with k hk
      exact ha0.trans_lt (div_pos
        (zero_lt_one.trans_le (one_le_extrapWeight_of_nonneg fun j hj ↦ (hα j (by omega)).1))
        (hv_pos k hk))
    · let ε : ℝ := (1 - a) * (1 - c) / 2; let d : ℝ := c - ε
      have hd1 : d < 1 := by
        dsimp [d, ε]; linarith [hc.2, div_pos (mul_pos (sub_pos.mpr ha) h1c) zero_lt_two]
      have h1d : 0 < 1 - d := sub_pos.mpr hd1; let c₁ : ℝ := (c + 1) / 2
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
        (((tendsto_order.mp htend).1 d
          (by dsimp [d, ε]; linarith [div_pos (mul_pos (sub_pos.mpr ha) h1c) zero_lt_two])).and
          ((tendsto_order.mp htend).2 c₁ (by dsimp [c₁]; linarith [hc.2])))
      have hlb := extrapWeight_succ_ge_of_diff_bounds (K₁ := max K₀ N₁) hd1
        ⟨by dsimp [c₁]; linarith [hc.1], by dsimp [c₁]; linarith [hc.2]⟩
        (fun j hj ↦ hα j ((le_max_left K₀ N₁).trans hj))
        (fun j hj ↦ (hN₁ j ((le_max_right K₀ N₁).trans hj)).1.le)
        (fun j hj ↦ (hN₁ j ((le_max_right K₀ N₁).trans hj)).2.le)
      filter_upwards [eventually_ge_atTop (max K₀ N₁)] with k hk
      have hk0 : K₀ ≤ k := (le_max_left K₀ N₁).trans hk
      have hratio_eq := inv_mul_div_inv_mul h1d.ne' h1c.ne' (sub_pos.mpr (hα k hk0).2).ne'
      have ha_lt : a < (1 - c) / (1 - d) := by
        rw [lt_div_iff₀ h1d]; dsimp [d, ε]; nlinarith [mul_pos (sub_pos.mpr ha) h1c]
      exact ha_lt.trans_le (hratio_eq ▸ div_le_div_of_nonneg_right (hlb k hk) (hv_pos k hk0).le)
  · intro b hb; have hb_pos : 0 < b := zero_lt_one.trans hb
    let ε : ℝ := (b - 1) * (1 - c) / (2 * b)
    have hε : 0 < ε := div_pos (mul_pos (sub_pos.mpr hb) h1c) (by positivity)
    have hcε_lt1 : c + ε < 1 := by
      linarith [(div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * b)).mpr
        (by nlinarith : (b - 1) * (1 - c) < (1 - c) * (2 * b))]
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((tendsto_order.mp htend).2 (c + ε) (by linarith))
    have hub := SatisfiesSpecialClassFrom.extrapWeight_succ_le (K₀ := max K₀ N₁) (c := c + ε)
      ⟨⟨by linarith [hc.1], hcε_lt1⟩, fun j hj ↦ hα j ((le_max_left K₀ N₁).trans hj),
        fun j hj ↦ (hN₁ j ((le_max_right K₀ N₁).trans hj)).le⟩
    filter_upwards [eventually_ge_atTop (max K₀ N₁)] with k hk
    have hk0 : K₀ ≤ k := (le_max_left K₀ N₁).trans hk
    have h1cε : 0 < 1 - (c + ε) := sub_pos.mpr hcε_lt1
    have hratio_eq := inv_mul_div_inv_mul h1cε.ne' h1c.ne' (sub_pos.mpr (hα k hk0).2).ne'
    have hratio_lt : (1 - c) / (1 - (c + ε)) < b := by
      rw [div_lt_iff₀ h1cε]; dsimp [ε]; have hb_ne : b ≠ 0 := hb_pos.ne'
      rw [show b * (1 - (c + (b - 1) * (1 - c) / (2 * b))) = ((b + 1) / 2) * (1 - c) by
        field_simp; ring]
      nlinarith
    exact (hratio_eq ▸ div_le_div_of_nonneg_right (hub k hk) (hv_pos k hk0).le).trans_lt hratio_lt

/-- Asymptotic equivalence `t_{k+1} ~ 1 / ((1 - c)(1 - α_k))` as `k → ∞` (`K₀ = 1`). -/
theorem extrapWeight_succ_isEquivalent_of_tendsto {c : ℝ} {α : ℕ → ℝ}
    (hc : c ∈ Set.Ico 0 1) (hα : ∀ k ≥ 1, α k ∈ Set.Ico 0 1)
    (htend : Tendsto (fun k : ℕ ↦ 1 / (1 - α (k + 1)) - 1 / (1 - α k)) atTop (𝓝 c)) :
    (fun k : ℕ ↦ extrapWeight α (k + 1)) ~[atTop] (fun k : ℕ ↦ 1 / ((1 - c) * (1 - α k))) :=
  extrapWeight_succ_isEquivalent_of_tendsto_from hc hα htend

/-! ### 4. Particular parameter regimes -/

private lemma diff_eq_one_sub_div {α : ℝ} (hα : α ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    1 / (1 - (1 - α / ((k + 1 : ℕ) : ℝ))) - 1 / (1 - (1 - α / (k : ℝ))) = 1 / α := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  rw [sub_sub_cancel, sub_sub_cancel, one_div_div, one_div_div]; push_cast; field_simp; ring

private lemma mem_Ico_one_sub_div {α : ℝ} (hα : 1 < α) {k : ℕ} (hk : Nat.ceil α + 1 ≤ k) :
    1 - α / (k : ℝ) ∈ Set.Ico 0 1 := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hk_gt : α < (k : ℝ) := by
    have : (Nat.ceil α : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk
    linarith [Nat.le_ceil α]
  exact ⟨by linarith [(div_le_one (hα0.trans hk_gt)).mpr hk_gt.le],
    by linarith [div_pos hα0 (hα0.trans hk_gt)]⟩

/-- Condition `(K_0)` holds for `α_k = 1 - α / k` whenever `α > 1`. -/
theorem satisfiesK0_one_sub_div {α : ℝ} (hα : 1 < α) :
    SatisfiesK0 (fun k : ℕ ↦ 1 - α / (k : ℝ)) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  exact SatisfiesSpecialClassFrom.satisfiesK0 (K₀ := Nat.ceil α + 1) (c := 1 / α)
    ⟨⟨by positivity, (div_lt_one hα0).mpr hα⟩, fun _ hk ↦ mem_Ico_one_sub_div hα hk,
      fun _ hk ↦ (diff_eq_one_sub_div hα0.ne' (by omega)).le⟩

/-- Closed-form weight formula `t_{k+1} = k / (α - 1)` for `α_k = 1 - α / k` with `α > 1`. -/
theorem extrapWeight_one_sub_div_succ {α : ℝ} (hα : 1 < α) (k : ℕ) :
    extrapWeight (fun j : ℕ ↦ 1 - α / (j : ℝ)) (k + 1) = (k : ℝ) / (α - 1) := by
  let a : ℕ → ℝ := fun j ↦ 1 - α / (j : ℝ); have hα0 : 0 < α := zero_lt_one.trans hα
  have hα1 : α - 1 ≠ 0 := (sub_pos.mpr hα).ne'
  have hk0 := satisfiesK0_iff.mp (satisfiesK0_one_sub_div hα)
  have hlarge : ∀ n ≥ Nat.ceil α + 1, extrapWeight a (n + 1) = (n : ℝ) / (α - 1) := fun n hn ↦ by
    rw [extrapWeight_succ_eq_of_diff_eq ⟨by positivity, (div_lt_one hα0).mpr hα⟩
      (fun j hj ↦ mem_Ico_one_sub_div hα hj) (fun j hj ↦ diff_eq_one_sub_div hα0.ne' (by omega))
      n hn]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); have hα_ne : α ≠ 0 := hα0.ne'
    rw [show (1 : ℝ) - 1 / α = (α - 1) / α by field_simp, sub_sub_cancel]; field_simp
  have hback : ∀ d m : ℕ, m + d = Nat.ceil α + 1 → extrapWeight a (m + 1) = (m : ℝ) / (α - 1) := by
    intro d; induction d with
    | zero => intro m _; exact hlarge m (by omega)
    | succ d ih =>
      intro m hm; rw [extrapWeight_eq_one_add_mul (Nat.le_add_left 1 m) (hk0 (m + 2) (by omega)),
        ih (m + 1) (by omega)]
      have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      change 1 + (1 - α / ((m + 1 : ℕ) : ℝ)) * (((m + 1 : ℕ) : ℝ) / (α - 1)) = (m : ℝ) / (α - 1)
      field_simp; push_cast; ring
  rcases le_or_gt (Nat.ceil α + 1) k with hge | hlt
  · exact hlarge k hge
  · exact hback (Nat.ceil α + 1 - k) k (Nat.add_sub_of_le hlt.le)

private lemma sq_sub_sq_one_sub_div {α : ℝ} (hα : 1 < α) {k : ℕ} (hk : 1 ≤ k) :
    extrapWeight (fun j : ℕ ↦ 1 - α / (j : ℝ)) (k + 1) ^ 2 -
        extrapWeight (fun j : ℕ ↦ 1 - α / (j : ℝ)) k ^ 2 ≤
      (2 / (α - 1)) * extrapWeight (fun j : ℕ ↦ 1 - α / (j : ℝ)) (k + 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [extrapWeight_one_sub_div_succ hα (n + 1), extrapWeight_one_sub_div_succ hα n]
  have hne : α - 1 ≠ 0 := (sub_pos.mpr hα).ne'
  rw [show (((n + 1 : ℕ) : ℝ) / (α - 1)) ^ 2 - ((n : ℝ) / (α - 1)) ^ 2 =
      (2 * ((n + 1 : ℕ) : ℝ) - 1) / (α - 1) ^ 2 by field_simp; push_cast; ring,
    show (2 / (α - 1)) * (((n + 1 : ℕ) : ℝ) / (α - 1)) =
      (2 * ((n + 1 : ℕ) : ℝ)) / (α - 1) ^ 2 by rw [div_mul_div_comm, ← sq]]
  exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)

/-- Strengthened condition `(K_1^+)` with `m = 2 / (α - 1)` for `α_k = 1 - α / k` (`α > 3`). -/
theorem satisfiesK1Plus_one_sub_div {α : ℝ} (hα : 3 < α) :
    SatisfiesK1Plus (2 / (α - 1)) (fun k : ℕ ↦ 1 - α / (k : ℝ)) :=
  satisfiesK1Plus_iff.mpr ⟨⟨div_nonneg zero_le_two (by linarith),
    (div_lt_one (by linarith)).mpr (by linarith)⟩,
    fun _ hk ↦ sq_sub_sq_one_sub_div (by linarith) hk⟩

/-- Condition `(K_1)` holds for `α_k = 1 - α / k` whenever `α ≥ 3`. -/
theorem satisfiesK1_one_sub_div {α : ℝ} (hα : 3 ≤ α) :
    SatisfiesK1 (fun k : ℕ ↦ 1 - α / (k : ℝ)) := by
  have hα1 : 1 < α := by linarith
  refine satisfiesK1_iff.mpr fun k hk ↦ (sq_sub_sq_one_sub_div hα1 hk).trans ?_
  rw [extrapWeight_one_sub_div_succ hα1 k]
  exact mul_le_of_le_one_left (div_nonneg (Nat.cast_nonneg k) (sub_pos.mpr hα1).le)
    ((div_le_one (sub_pos.mpr hα1)).mpr (by linarith))

private lemma diff_eq_div_add {α : ℝ} (hα : 0 < α) (k : ℕ) :
    1 / (1 - ((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) + α)) -
      1 / (1 - (k : ℝ) / ((k : ℝ) + α)) = 1 / α := by
  have hden1 : (k : ℝ) + α ≠ 0 := (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) hα).ne'
  have hden2 : ((k + 1 : ℕ) : ℝ) + α ≠ 0 :=
    (add_pos_of_nonneg_of_pos (Nat.cast_nonneg (k + 1)) hα).ne'
  have hα_ne : α ≠ 0 := hα.ne'
  rw [show 1 - ((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) + α) = α / (((k + 1 : ℕ) : ℝ) + α) by
      field_simp; ring,
    show 1 - (k : ℝ) / ((k : ℝ) + α) = α / ((k : ℝ) + α) by field_simp; ring,
    one_div_div, one_div_div]
  push_cast; field_simp; ring

private lemma satisfiesSpecialClass_div_add {α : ℝ} (hα : 1 < α) :
    SatisfiesSpecialClass (1 / α) (fun k : ℕ ↦ (k : ℝ) / ((k : ℝ) + α)) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  refine ⟨⟨by positivity, (div_lt_one hα0).mpr hα⟩, fun k _ ↦ ?_,
    fun k _ ↦ (diff_eq_div_add hα0 k).le⟩
  have hden : 0 < (k : ℝ) + α := add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) hα0
  exact ⟨div_nonneg (Nat.cast_nonneg k) hden.le, (div_lt_one hden).mpr (by linarith)⟩

/-- Condition `(K_0)` holds for `α_k = k / (k + α)` whenever `α > 1`. -/
theorem satisfiesK0_div_add {α : ℝ} (hα : 1 < α) :
    SatisfiesK0 (fun k : ℕ ↦ (k : ℝ) / ((k : ℝ) + α)) :=
  (satisfiesSpecialClass_div_add hα).satisfiesK0

/-- Closed-form weight formula `t_{k+1} = (k + α) / (α - 1)` for `α_k = k / (k + α)` (`α > 1`). -/
theorem extrapWeight_div_add_succ {α : ℝ} (hα : 1 < α) (k : ℕ) :
    extrapWeight (fun j : ℕ ↦ (j : ℝ) / ((j : ℝ) + α)) (k + 1) = ((k : ℝ) + α) / (α - 1) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hmem : ∀ j : ℕ, (j : ℝ) / ((j : ℝ) + α) ∈ Set.Ico 0 1 := fun j ↦ by
    have hden : 0 < (j : ℝ) + α := add_pos_of_nonneg_of_pos (Nat.cast_nonneg j) hα0
    exact ⟨div_nonneg (Nat.cast_nonneg j) hden.le, (div_lt_one hden).mpr (by linarith)⟩
  rw [extrapWeight_succ_eq_of_diff_eq (K₁ := 0) ⟨by positivity, (div_lt_one hα0).mpr hα⟩
    (fun j _ ↦ hmem j) (fun j _ ↦ diff_eq_div_add hα0 j) k (Nat.zero_le k)]
  have hden : (k : ℝ) + α ≠ 0 := (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) hα0).ne'
  have hα_ne : α ≠ 0 := hα0.ne'; have hα1_ne : α - 1 ≠ 0 := (sub_pos.mpr hα).ne'
  rw [show (1 : ℝ) - 1 / α = (α - 1) / α by field_simp,
    show 1 - (k : ℝ) / ((k : ℝ) + α) = α / ((k : ℝ) + α) by field_simp; ring]
  field_simp

/-- Strengthened condition `(K_1^+)` with `m = 2 / (α - 1)` for `α_k = k / (k + α)` (`α > 3`). -/
theorem satisfiesK1Plus_div_add {α : ℝ} (hα : 3 < α) :
    SatisfiesK1Plus (2 / (α - 1)) (fun k : ℕ ↦ (k : ℝ) / ((k : ℝ) + α)) := by
  have h1 : α ≠ 0 := by linarith
  have h2 : α - 1 ≠ 0 := by linarith
  have hm_eq : 2 * (1 / α) / (1 - 1 / α) = 2 / (α - 1) := by field_simp
  exact hm_eq ▸ (satisfiesSpecialClass_div_add (by linarith)).satisfiesK1Plus
    (one_div_lt_one_div_of_lt zero_lt_three hα)

/-- Condition `(K_1)` holds for `α_k = k / (k + α)` whenever `α ≥ 3`. -/
theorem satisfiesK1_div_add {α : ℝ} (hα : 3 ≤ α) :
    SatisfiesK1 (fun k : ℕ ↦ (k : ℝ) / ((k : ℝ) + α)) :=
  (satisfiesSpecialClass_div_add (by linarith)).satisfiesK1
    ((one_div_le_one_div (by linarith) zero_lt_three).mpr hα)

private lemma isEquivalent_rpow_succ_sub {p : ℝ} (hp : p ≠ 0) :
    (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ p - (k : ℝ) ^ p) ~[atTop]
      (fun k : ℕ ↦ p * (k : ℝ) ^ (p - 1)) := by
  have hderiv1 : HasDerivAt (fun y : ℝ ↦ y ^ p) p (1 + 0) := by
    have h := Real.hasDerivAt_rpow_const (x := 1) (p := p) (Or.inl one_ne_zero)
    rwa [Real.one_rpow, mul_one, ← add_zero (1 : ℝ)] at h
  have hderiv0 : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ p) p 0 := by
    have hc := HasDerivAt.comp (0 : ℝ) hderiv1 ((hasDerivAt_id' (0 : ℝ)).const_add 1)
    rwa [mul_one] at hc
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * ((1 + t) ^ p - 1)) (𝓝[≠] 0) (𝓝 p) := by
    simpa [smul_eq_mul] using hasDerivAt_iff_tendsto_slope_zero.mp hderiv0
  have hinv_nhds : Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      (by filter_upwards [eventually_ge_atTop 1] with k hk
          exact inv_ne_zero (Nat.cast_ne_zero.mpr (by omega)))
  have hseq_one :
      Tendsto (fun k : ℕ ↦ (((k : ℝ)⁻¹)⁻¹ * ((1 + (k : ℝ)⁻¹) ^ p - 1)) / p) atTop (𝓝 1) := by
    simpa [div_self hp] using (hslope.comp hinv_nhds).div_const p
  refine isEquivalent_of_tendsto_one (hseq_one.congr' ?_)
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr hk; have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  have hrpow_ne : (k : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos hk_pos p).ne'
  have hrpow_sub : (k : ℝ) ^ (p - 1) = (k : ℝ) ^ p / (k : ℝ) := by
    refine eq_div_of_mul_eq hk_ne ?_; conv_rhs => rw [show p = (p - 1) + 1 by ring]
    rw [Real.rpow_add hk_pos, Real.rpow_one]
  rw [Pi.div_apply, show ((k + 1 : ℕ) : ℝ) ^ p = (k : ℝ) ^ p * (1 + (k : ℝ)⁻¹) ^ p by
      rw [show ((k + 1 : ℕ) : ℝ) = (k : ℝ) * (1 + (k : ℝ)⁻¹) by push_cast; field_simp,
        Real.mul_rpow hk_pos.le (by positivity)], hrpow_sub, inv_inv]
  field_simp

/-- Asymptotic equivalence `1 / (1 - α_{k+1}) - 1 / (1 - α_k) ~ (r / α) * k^{r - 1}` for
`α_k = 1 - α / k^r` (`α > 0`, `r ∈ (0, 1)`). -/
theorem inv_one_sub_rpow_diff_isEquivalent {α r : ℝ} (hα : 0 < α) (hr : r ∈ Set.Ioo 0 1) :
    (fun k : ℕ ↦ 1 / (1 - (1 - α / ((k + 1 : ℕ) : ℝ) ^ r)) -
      1 / (1 - (1 - α / (k : ℝ) ^ r))) ~[atTop] (fun k : ℕ ↦ (r / α) * (k : ℝ) ^ (r - 1)) := by
  have hne : ∀ᶠ k : ℕ in atTop, r * (k : ℝ) ^ (r - 1) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    exact mul_ne_zero hr.1.ne' (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hk) (r - 1)).ne'
  refine isEquivalent_of_tendsto_one
    (((isEquivalent_iff_tendsto_one hne).mp (isEquivalent_rpow_succ_sub hr.1.ne')).congr' ?_)
  filter_upwards [eventually_ge_atTop 1] with k _
  have hα_ne : α ≠ 0 := hα.ne'
  rw [Pi.div_apply, Pi.div_apply, sub_sub_cancel, sub_sub_cancel, one_div_div, one_div_div]
  field_simp

/-- Difference limit `1 / (1 - α_{k+1}) - 1 / (1 - α_k) → 0` for `α_k = 1 - α / k^r`. -/
theorem tendsto_inv_one_sub_rpow_diff {α r : ℝ} (hα : 0 < α) (hr : r ∈ Set.Ioo 0 1) :
    Tendsto (fun k : ℕ ↦ 1 / (1 - (1 - α / ((k + 1 : ℕ) : ℝ) ^ r)) -
      1 / (1 - (1 - α / (k : ℝ) ^ r))) atTop (𝓝 0) := by
  have hrpow0 : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (r - 1)) atTop (𝓝 0) := by
    rw [show r - 1 = -(1 - r) by ring]
    exact (tendsto_rpow_neg_atTop (sub_pos.mpr hr.2)).comp tendsto_natCast_atTop_atTop
  exact (inv_one_sub_rpow_diff_isEquivalent hα hr).symm.tendsto_nhds
    (by simpa using hrpow0.const_mul (r / α))

private lemma exists_specialClassFrom_one_sub_div_rpow {α r c : ℝ}
    (hα : 0 < α) (hr : r ∈ Set.Ioo 0 1) (hc : c ∈ Set.Ioo 0 1) :
    ∃ K₀ : ℕ, 1 ≤ K₀ ∧ SatisfiesSpecialClassFrom K₀ c (fun k : ℕ ↦ 1 - α / (k : ℝ) ^ r) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((((tendsto_rpow_atTop hr.1).comp tendsto_natCast_atTop_atTop).eventually_gt_atTop α).and
      ((tendsto_order.mp (tendsto_inv_one_sub_rpow_diff hα hr)).2 c hc.1))
  refine ⟨max N 1, le_max_right N 1, ⟨hc.1.le, hc.2⟩, fun k hk ↦ ?_,
    fun k hk ↦ (hN k ((le_max_left N 1).trans hk)).2.le⟩
  have hlt : α < (k : ℝ) ^ r := (hN k ((le_max_left N 1).trans hk)).1
  exact ⟨by linarith [(div_le_one (hα.trans hlt)).mpr hlt.le],
    by linarith [div_pos hα (hα.trans hlt)]⟩

/-- Threshold `K₀ ≥ 1` above which `α_k = 1 - α / k^r` satisfies `(K_0)` and `(K_1^+)`. -/
theorem exists_satisfiesK1PlusFrom_one_sub_div_rpow {α r : ℝ}
    (hα : 0 < α) (hr : r ∈ Set.Ioo 0 1) :
    ∃ K₀ : ℕ, 1 ≤ K₀ ∧ (∀ k ≥ K₀, (1 - α / (k : ℝ) ^ r) ∈ Set.Ico 0 1) ∧
      SatisfiesK0From K₀ (fun k : ℕ ↦ 1 - α / (k : ℝ) ^ r) ∧
      SatisfiesK1PlusFrom K₀ (1 / 2) (fun k : ℕ ↦ 1 - α / (k : ℝ) ^ r) := by
  obtain ⟨K₀, hK₀, hsc⟩ :=
    exists_specialClassFrom_one_sub_div_rpow hα hr (c := 1 / 5) ⟨by norm_num, by norm_num⟩
  exact ⟨K₀, hK₀, hsc.2.1, hsc.satisfiesK0From,
    (by norm_num : 2 * (1 / 5 : ℝ) / (1 - 1 / 5) = 1 / 2) ▸
      hsc.satisfiesK1PlusFrom hK₀ (by norm_num)⟩

/-- Asymptotic equivalence `t_{k+1} ~ k^r / α` for `α_k = 1 - α / k^r` (`α > 0`, `r ∈ (0, 1)`). -/
theorem extrapWeight_succ_isEquivalent_one_sub_div_rpow {α r : ℝ}
    (hα : 0 < α) (hr : r ∈ Set.Ioo 0 1) :
    (fun k : ℕ ↦ extrapWeight (fun j : ℕ ↦ 1 - α / (j : ℝ) ^ r) (k + 1)) ~[atTop]
      (fun k : ℕ ↦ (k : ℝ) ^ r / α) := by
  obtain ⟨K₀, _, hsc⟩ :=
    exists_specialClassFrom_one_sub_div_rpow hα hr (c := 1 / 5) ⟨by norm_num, by norm_num⟩
  refine (extrapWeight_succ_isEquivalent_of_tendsto_from (K₀ := K₀) (c := 0)
    ⟨le_rfl, zero_lt_one⟩ hsc.2.1 (tendsto_inv_one_sub_rpow_diff hα hr)).trans_eventuallyEq ?_
  filter_upwards [eventually_ge_atTop 1] with k _
  rw [sub_zero, one_mul, sub_sub_cancel, one_div_div]

/-- Asymptotic equivalence `t_k ~ k^r / α` for `α_k = 1 - α / k^r` (`α > 0`, `r ∈ (0, 1)`). -/
theorem extrapWeight_isEquivalent_one_sub_div_rpow {α r : ℝ}
    (hα : 0 < α) (hr : r ∈ Set.Ioo 0 1) :
    (fun k : ℕ ↦ extrapWeight (fun j : ℕ ↦ 1 - α / (j : ℝ) ^ r) k) ~[atTop]
      (fun k : ℕ ↦ (k : ℝ) ^ r / α) := by
  have hsucc_rpow : (fun n : ℕ ↦ (n : ℝ) ^ r / α) ~[atTop]
      (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ r / α) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 + (n : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    have hrpow1 : Tendsto (fun n : ℕ ↦ ((1 + (n : ℝ)⁻¹)⁻¹) ^ r) atTop (𝓝 1) := by
      have hc := (Real.continuousAt_rpow_const 1 r (Or.inl one_ne_zero)).tendsto.comp
        (by simpa using h1.inv₀ one_ne_zero : Tendsto (fun n : ℕ ↦ (1 + (n : ℝ)⁻¹)⁻¹) atTop (𝓝 1))
      rwa [Real.one_rpow] at hc
    refine isEquivalent_of_tendsto_one (hrpow1.congr' ?_)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'; have hα_ne : α ≠ 0 := hα.ne'
    have hr_ne : (n : ℝ) ^ r ≠ 0 := (Real.rpow_pos_of_pos hn_pos r).ne'
    rw [Pi.div_apply, Real.inv_rpow (by positivity),
      show ((n + 1 : ℕ) : ℝ) ^ r = (n : ℝ) ^ r * (1 + (n : ℝ)⁻¹) ^ r by
        rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) * (1 + (n : ℝ)⁻¹) by push_cast; field_simp,
          Real.mul_rpow hn_pos.le (by positivity)]]
    field_simp
  have hcomp := ((extrapWeight_succ_isEquivalent_one_sub_div_rpow hα hr).trans
    hsucc_rpow).comp_tendsto (tendsto_sub_atTop_nat 1)
  refine (Filter.EventuallyEq.trans_isEquivalent ?_ hcomp).trans_eventuallyEq ?_
  · filter_upwards [eventually_ge_atTop 1] with k hk
    simp only [Function.comp_apply, Nat.sub_add_cancel hk]
  · filter_upwards [eventually_ge_atTop 1] with k hk
    simp only [Function.comp_apply, Nat.sub_add_cancel hk]

/-- Partial-sum asymptotic equivalence `∑_{i=1}^k t_i ~ k^{1+r} / (α (1 + r))` for
`α_k = 1 - α / k^r` (`α > 0`, `r ∈ (0, 1)`). -/
theorem sum_Icc_extrapWeight_isEquivalent_one_sub_div_rpow {α r : ℝ} (hα : 0 < α)
    (hr : r ∈ Set.Ioo 0 1) : (fun k : ℕ ↦
      ∑ i ∈ Finset.Icc 1 k, extrapWeight (fun j : ℕ ↦ 1 - α / (j : ℝ) ^ r) i) ~[atTop]
      (fun k : ℕ ↦ (k : ℝ) ^ (1 + r) / (α * (1 + r))) := by
  let t : ℕ → ℝ := extrapWeight (fun j : ℕ ↦ 1 - α / (j : ℝ) ^ r)
  have h1r : 0 < 1 + r := add_pos zero_lt_one hr.1
  have hden_pos : 0 < α * (1 + r) := mul_pos hα h1r
  let a' : ℕ → ℝ := fun n ↦ ∑ i ∈ Finset.Icc 1 (n + 1), t i
  let b' : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ) ^ (1 + r) / (α * (1 + r))
  have hb_mono : StrictMono b' := fun m n hmn ↦ div_lt_div_of_pos_right
    (Real.rpow_lt_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.add_lt_add_right hmn 1) h1r)
    hden_pos
  have hb_top : Tendsto b' atTop atTop :=
    (((tendsto_rpow_atTop h1r).comp tendsto_natCast_atTop_atTop).atTop_div_const hden_pos).comp
      (tendsto_add_atTop_nat 1)
  have ha_diff : (fun n : ℕ ↦ a' (n + 1) - a' n) =ᶠ[atTop] fun n : ℕ ↦ t (n + 2) :=
    Filter.Eventually.of_forall fun n ↦ by
      have hset : Finset.Icc 1 (n + 2) = insert (n + 2) (Finset.Icc 1 (n + 1)) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      dsimp [a']; rw [hset, Finset.sum_insert (by simp)]; ring
  have hb_diff :
      (fun n : ℕ ↦ b' (n + 1) - b' n) ~[atTop] fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ r / α := by
    have hpow := (isEquivalent_rpow_succ_sub h1r.ne').comp_tendsto (tendsto_add_atTop_nat 1)
    have hleft : (fun n : ℕ ↦ b' (n + 1) - b' n) =ᶠ[atTop] fun n : ℕ ↦
        (1 / (α * (1 + r))) * ((((n + 1) + 1 : ℕ) : ℝ) ^ (1 + r) - ((n + 1 : ℕ) : ℝ) ^ (1 + r)) :=
      Filter.Eventually.of_forall fun n ↦ by simp only [b']; ring
    refine hleft.trans_isEquivalent ((IsEquivalent.refl.mul hpow).congr_right
      (Filter.Eventually.of_forall fun n ↦ ?_))
    have h1 : 1 + r ≠ 0 := h1r.ne'; have h2 : α ≠ 0 := hα.ne'
    dsimp; rw [show (1 + r) - 1 = r by ring]; field_simp
  have ht_shift : (fun n : ℕ ↦ t (n + 2)) ~[atTop] fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ r / α :=
    (extrapWeight_succ_isEquivalent_one_sub_div_rpow hα hr).comp_tendsto (tendsto_add_atTop_nat 1)
  have hb_diff_ne : ∀ᶠ n : ℕ in atTop, b' (n + 1) - b' n ≠ 0 :=
    Filter.Eventually.of_forall fun n ↦ (sub_pos.mpr (hb_mono (Nat.lt_succ_self n))).ne'
  have hstep_tend : Tendsto (fun n : ℕ ↦ (b' (n + 1) - b' n)⁻¹ • (a' (n + 1) - a' n))
      atTop (𝓝 1) :=
    ((isEquivalent_iff_tendsto_one hb_diff_ne).mp
      ((ha_diff.trans_isEquivalent ht_shift).trans hb_diff.symm)).congr fun _ ↦ by
        simp [Pi.div_apply, smul_eq_mul, div_eq_inv_mul]
  have ha'_equiv_b' : a' ~[atTop] b' := isEquivalent_of_tendsto_one
    ((Filter.tendsto_stolz_cesaro_atTop hb_mono hb_top hstep_tend).congr fun _ ↦ by
      simp [Pi.div_apply, smul_eq_mul, div_eq_inv_mul])
  have hcomp := ha'_equiv_b'.comp_tendsto (tendsto_sub_atTop_nat 1)
  refine (Filter.EventuallyEq.trans_isEquivalent ?_ hcomp).trans_eventuallyEq ?_
  · filter_upwards [eventually_ge_atTop 1] with k hk
    simp only [Function.comp_apply, a', Nat.sub_add_cancel hk]; rfl
  · filter_upwards [eventually_ge_atTop 1] with k hk
    simp only [Function.comp_apply, b', Nat.sub_add_cancel hk]

/-- Condition `(K_0)` holds for constant `α_k = α` with `α ∈ [0, 1)`. -/
theorem satisfiesK0_const {α : ℝ} (hα : α ∈ Set.Ico 0 1) : SatisfiesK0 (fun _ : ℕ ↦ α) :=
  SatisfiesSpecialClass.satisfiesK0 (c := 0)
    ⟨⟨le_rfl, zero_lt_one⟩, fun _ _ ↦ hα, fun _ _ ↦ by simp⟩

/-- Exact constant weight `t_k = 1 / (1 - α)` for `k ≥ 1` when `α_k = α ∈ [0, 1)`. -/
theorem extrapWeight_const_of_one_le {α : ℝ} (hα : α ∈ Set.Ico 0 1) {k : ℕ} (hk : 1 ≤ k) :
    extrapWeight (fun _ : ℕ ↦ α) k = 1 / (1 - α) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simpa using extrapWeight_succ_eq_of_diff_eq (K₁ := 0) (c := 0) ⟨le_rfl, zero_lt_one⟩
    (fun _ _ ↦ hα) (fun _ _ ↦ by simp) n (Nat.zero_le n)

/-- Strengthened condition `(K_1^+)` holds with `m = 0` for constant `α_k = α ∈ [0, 1)`. -/
theorem satisfiesK1Plus_const {α : ℝ} (hα : α ∈ Set.Ico 0 1) :
    SatisfiesK1Plus 0 (fun _ : ℕ ↦ α) := by
  refine satisfiesK1Plus_iff.mpr ⟨⟨le_rfl, zero_lt_one⟩, fun k hk ↦ ?_⟩
  rw [extrapWeight_const_of_one_le hα (Nat.le_add_left 1 k), extrapWeight_const_of_one_le hα hk]
  simp

end Papers.arxiv_2403_04860
