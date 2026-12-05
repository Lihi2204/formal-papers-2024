module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Grigorescu, Young-San Lin, Maoyuan
   Song, "A Simple Learning-Augmented Algorithm for Online Packing with Concave Objectives",
   arXiv:2406.03574 (v1), https://arxiv.org/abs/2406.03574. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_03574.PackingLP
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-Constraint Packing LP Lower Bound and Corollary 5

This module formalizes the single-constraint impossibility lower bound
(`arXiv_applications.tex:23`), the matching `m = 1` upper bound of `bnPackingSol` (confirming
`Ω(log κ / B)` tightness and refuting literal strict `ω(log(m κ) / B)` at `m = 1`), Corollary 5
(`cor:packing-lp`, `arXiv_applications.tex:25–29`), causal dynamic `κ` switching, and the
time-varying re-entry witness (`arXiv_applications.tex:30–31`) from Grigorescu, Lin, and Song
(`arXiv:2406.03574v1`) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2406.03574».geomPackingMatrix`, `Papers.«arxiv-2406.03574».unitCap`:
  adversarial `1 × n` geometric single-constraint packing LP instance family with `κ = 2^(n - 1)`.
* `Papers.«arxiv-2406.03574».singleConstraint_online_lower_bound`: every horizon-causal online
  algorithm that is `B`-competitive (`B > 0`) on every prefix `1 ≤ r ≤ n` incurs constraint
  violation at least `(Real.log (matrixKappa (geomPackingMatrix n)) / Real.log 2 + 2) / (2 * B)`.
* `Papers.«arxiv-2406.03574».singleConstraint_bnPackingSol_upper_bound`: `bnPackingSol` achieves
  causal `B`-competitiveness and `O(log κ / B)` violation on single-constraint instances (including
  `geomPackingMatrix n`), refuting literal strict `ω(log(m κ) / B)` when `m = 1`.
* `Papers.«arxiv-2406.03574».bnViolationFactor`,
  `Papers.«arxiv-2406.03574».bnPrefixViolationFactor`,
  `Papers.«arxiv-2406.03574».bnLearningAugmentedSol`, `Papers.«arxiv-2406.03574».cor_packing_lp`,
  `Papers.«arxiv-2406.03574».bnDynamicLearningAugmentedSol`,
  `Papers.«arxiv-2406.03574».dynamicSwitching_reentry_witness`: Corollary 5 and time-varying
  `κ` dynamic switching.
-/

public section

namespace Papers.arxiv_2406_03574

open Matrix Finset

variable {m n : ℕ}

/-! ### Single-Constraint Online Impossibility Lower Bound (`arXiv_applications.tex:23`) -/

/-- Adversarial `1 × n` geometric packing constraint matrix `A_{0, j} = (1 / 2)^j`. -/
noncomputable def geomPackingMatrix (n : ℕ) : Matrix (Fin 1) (Fin n) ℝ :=
  fun _ j => (1 / 2 : ℝ) ^ j.val

/-- Unit capacity vector `[1]` on `Fin 1`. -/
def unitCap : Fin 1 → ℝ :=
  fun _ => 1

theorem geomPackingMatrix_nonneg (n : ℕ) (i : Fin 1) (j : Fin n) :
    0 ≤ geomPackingMatrix n i j := by
  dsimp [geomPackingMatrix]
  positivity

theorem geomPackingMatrix_pos (n : ℕ) (i : Fin 1) (j : Fin n) :
    0 < geomPackingMatrix n i j := by
  dsimp [geomPackingMatrix]
  positivity

theorem hasPositiveColEntry_geomPackingMatrix (n : ℕ) :
    HasPositiveColEntry (geomPackingMatrix n) := by
  rw [hasPositiveColEntry_def]
  intro j
  exact ⟨0, geomPackingMatrix_pos n 0 j⟩

theorem unitCap_pos (i : Fin 1) : 0 < unitCap i := by
  dsimp [unitCap]
  exact zero_lt_one

theorem matrixPrefixEq_geomPackingMatrix (n₁ n₂ k : ℕ) :
    MatrixPrefixEq (geomPackingMatrix n₁) (geomPackingMatrix n₂) k := by
  rw [matrixPrefixEq_iff]
  intro _ _ _ _ _
  rfl

/-- Exact condition number `κ = 2 ^ (n - 1)` of the `1 × n` geometric matrix (`n ≥ 1`). -/
theorem matrixKappa_geomPackingMatrix {n : ℕ} (hn : 0 < n) :
    matrixKappa (geomPackingMatrix n) = (2 : ℝ) ^ (n - 1) := by
  have hmax : rowMax (geomPackingMatrix n) 0 = 1 := by
    refine le_antisymm ?_ ?_
    · refine rowMax_le_of_forall_le zero_le_one fun j _ => ?_
      dsimp only [geomPackingMatrix]
      exact pow_le_one₀ (by norm_num) (by norm_num)
    · have h := le_rowMax_of_pos (geomPackingMatrix_pos n 0 ⟨0, hn⟩)
      simpa [geomPackingMatrix] using h
  have hn_lt : n - 1 < n := Nat.sub_lt hn zero_lt_one
  have hmin : rowMinPos (geomPackingMatrix n) 0 = (1 / 2 : ℝ) ^ (n - 1) := by
    refine le_antisymm (rowMinPos_le_of_pos (geomPackingMatrix_pos n 0 ⟨n - 1, hn_lt⟩)) ?_
    refine le_rowMinPos_of_forall_pos ⟨⟨0, hn⟩, geomPackingMatrix_pos n 0 ⟨0, hn⟩⟩ fun j _ => ?_
    have hj : j.val ≤ n - 1 := Nat.le_pred_of_lt j.isLt
    have hpow2 : (2 : ℝ) ^ j.val ≤ (2 : ℝ) ^ (n - 1) := pow_le_pow_right₀ (by norm_num) hj
    have hinv := inv_anti₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ j.val) hpow2
    simpa only [geomPackingMatrix, one_div, inv_pow] using hinv
  have hrow0 : rowKappa (geomPackingMatrix n) 0 = (2 : ℝ) ^ (n - 1) := by
    rw [rowKappa_eq_div_of_pos (geomPackingMatrix_pos n 0 ⟨0, hn⟩), hmax, hmin]
    simp only [one_div, inv_pow, inv_inv]
  refine le_antisymm ?_ (hrow0 ▸ rowKappa_le_matrixKappa (geomPackingMatrix n) 0)
  refine matrixKappa_le_of_forall_le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) fun i => ?_
  fin_cases i
  exact le_of_eq hrow0

/-- Offline optimum of the `1 × r` geometric prefix instance is at least `2 ^ (r - 1)`. -/
theorem geomPackingLP_opt_ge {r : ℕ} (hr : 0 < r) :
    (2 : ℝ) ^ (r - 1) ≤
      (packingLPProblem (geomPackingMatrix r) unitCap
        (geomPackingMatrix_nonneg r) unitCap_pos).opt := by
  let last : Fin r := ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩
  let xStar : Fin r → ℝ := fun j => if j.val = r - 1 then (2 : ℝ) ^ (r - 1) else 0
  have hxStar_feas :
      (packingLPProblem (geomPackingMatrix r) unitCap
        (geomPackingMatrix_nonneg r) unitCap_pos).IsFeasible xStar := by
    refine PackingProblem.IsFeasible.mk' (fun j => by dsimp [xStar]; split_ifs <;> positivity) ?_
    intro i
    rw [packingLPProblem_A, packingLPProblem_b]
    fin_cases i
    change (∑ j : Fin r, (1 / 2 : ℝ) ^ j.val *
      (if j.val = r - 1 then (2 : ℝ) ^ (r - 1) else 0)) ≤ 1
    rw [Finset.sum_eq_single last]
    · simp only [last, ↓reduceIte]
      have hprod : (1 / 2 : ℝ) ^ (r - 1) * (2 : ℝ) ^ (r - 1) = 1 := by
        rw [← mul_pow]; norm_num
      exact le_of_eq hprod
    · intro j _ hj
      have hjne : j.val ≠ r - 1 := fun h => hj (Fin.ext h)
      simp [hjne]
    · intro hmem
      exact False.elim (hmem (mem_univ last))
  have hobj : linearPackingObj r xStar = (2 : ℝ) ^ (r - 1) := by
    rw [linearPackingObj_apply, Finset.sum_eq_single last]
    · simp [last, xStar]
    · intro j _ hj
      have hjne : j.val ≠ r - 1 := fun h => hj (Fin.ext h)
      simp [xStar, hjne]
    · intro hmem
      exact False.elim (hmem (mem_univ last))
  have hposcol :
      HasPositiveColEntry (packingLPProblem (geomPackingMatrix r) unitCap
        (geomPackingMatrix_nonneg r) unitCap_pos).A := by
    simpa using hasPositiveColEntry_geomPackingMatrix r
  have hbdd :=
    (packingLPProblem (geomPackingMatrix r) unitCap
      (geomPackingMatrix_nonneg r) unitCap_pos).bddAbove_image_feasibleSet_of_hasPositiveColEntry
      hposcol
  have hle :=
    (packingLPProblem (geomPackingMatrix r) unitCap
      (geomPackingMatrix_nonneg r) unitCap_pos).le_opt_of_isFeasible hbdd hxStar_feas
  simpa [packingLPProblem_f_apply, hobj] using hle

private theorem geom_sum_by_parts (x : ℕ → ℝ) (k : ℕ) :
    (∑ j ∈ range (k + 1), (1 / 2 : ℝ) ^ j * x j) =
      (∑ r ∈ range k, (1 / 2 : ℝ) ^ (r + 1) * (∑ j ∈ range (r + 1), x j)) +
        (1 / 2 : ℝ) ^ k * (∑ j ∈ range (k + 1), x j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ (fun j => (1 / 2 : ℝ) ^ j * x j) (k + 1), ih,
      sum_range_succ (fun r => (1 / 2 : ℝ) ^ (r + 1) * ∑ j ∈ range (r + 1), x j) k,
      sum_range_succ x (k + 1)]
    ring

private theorem singleConstraint_prefixCompetitive_load_ge_aux {n : ℕ} (hn : 0 < n) (B : ℝ)
    {x : Fin n → ℝ}
    (hcomp : ∀ k : Fin n, (2 : ℝ) ^ k.val / B ≤ ∑ j ∈ univ.filter (· ≤ k), x j) :
    ((n : ℝ) + 1) / (2 * B) ≤ ∑ j : Fin n, (1 / 2 : ℝ) ^ j.val * x j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  let xNat : ℕ → ℝ := fun j => if hj : j < k + 1 then x ⟨j, hj⟩ else 0
  have hsum_fin_eq : (∑ j : Fin (k + 1), (1 / 2 : ℝ) ^ j.val * x j) =
      ∑ j ∈ range (k + 1), (1 / 2 : ℝ) ^ j * xNat j := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => (1 / 2 : ℝ) ^ j * xNat j) (k + 1)]
    refine sum_congr rfl fun j _ => ?_
    dsimp only [xNat]
    split_ifs with h
    · rfl
    · exact False.elim (h j.isLt)
  have hpref_eq : ∀ r (hr : r < k + 1),
      (∑ j ∈ range (r + 1), xNat j) =
        ∑ j ∈ univ.filter (· ≤ (⟨r, hr⟩ : Fin (k + 1))), x j := by
    intro r hr
    refine sum_bij (fun j hj => (⟨j, Nat.lt_of_lt_of_le (mem_range.mp hj) hr⟩ : Fin (k + 1)))
      ?_ ?_ ?_ ?_
    · intro j hj
      simp only [mem_filter, mem_univ, true_and, Fin.le_def]
      exact Nat.le_of_lt_succ (mem_range.mp hj)
    · intro _ _ _ _ h
      exact Fin.mk.inj h
    · intro j hj
      exact ⟨j.val, mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hj).2), Fin.eta j j.isLt⟩
    · intro j hj
      have hjlt : j < k + 1 := Nat.lt_of_lt_of_le (mem_range.mp hj) hr
      dsimp only [xNat]
      split_ifs
      rfl
  rw [hsum_fin_eq, geom_sum_by_parts xNat k]
  have hinner : ((k : ℝ) / (2 * B)) ≤
      ∑ r ∈ range k, (1 / 2 : ℝ) ^ (r + 1) * (∑ j ∈ range (r + 1), xNat j) := by
    have hconst : (k : ℝ) / (2 * B) = ∑ _r ∈ range k, (1 / (2 * B)) := by
      rw [sum_const, card_range, nsmul_eq_mul]
      ring
    rw [hconst]
    refine sum_le_sum fun r hr => ?_
    have hrk : r < k + 1 := Nat.lt_trans (mem_range.mp hr) (Nat.lt_succ_self k)
    rw [hpref_eq r hrk]
    have hpow : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (r + 1) := by positivity
    have hmul := mul_le_mul_of_nonneg_left (hcomp ⟨r, hrk⟩) hpow
    have hcancel : (1 / 2 : ℝ) ^ (r + 1) * ((2 : ℝ) ^ r / B) = 1 / (2 * B) := by
      have h12 : (1 / 2 : ℝ) ^ r * (2 : ℝ) ^ r = 1 := by rw [← mul_pow]; norm_num
      rw [pow_succ]
      calc
        (1 / 2 : ℝ) ^ r * (1 / 2) * ((2 : ℝ) ^ r / B) =
            ((1 / 2 : ℝ) ^ r * (2 : ℝ) ^ r) / (2 * B) := by ring
        _ = 1 / (2 * B) := by rw [h12]
    linarith
  have hlast : 1 / B ≤ (1 / 2 : ℝ) ^ k * (∑ j ∈ range (k + 1), xNat j) := by
    have hkk : k < k + 1 := Nat.lt_succ_self k
    rw [hpref_eq k hkk]
    have hpow : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
    have hmul := mul_le_mul_of_nonneg_left (hcomp ⟨k, hkk⟩) hpow
    have hcancel : (1 / 2 : ℝ) ^ k * ((2 : ℝ) ^ k / B) = 1 / B := by
      have h12 : (1 / 2 : ℝ) ^ k * (2 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
      calc
        (1 / 2 : ℝ) ^ k * ((2 : ℝ) ^ k / B) = ((1 / 2 : ℝ) ^ k * (2 : ℝ) ^ k) / B := by ring
        _ = 1 / B := by rw [h12]
    linarith
  have hsum_lhs : (((k + 1 : ℕ) : ℝ) + 1) / (2 * B) = (k : ℝ) / (2 * B) + 1 / B := by
    push_cast; ring
  linarith

/-- Single-constraint online impossibility lower bound (`arXiv_applications.tex:23`): for `n ≥ 1`
and `B > 0`, any horizon-causal online algorithm `alg` that is `B`-competitive on every `1 × r`
geometric prefix instance (`1 ≤ r ≤ n`) incurs constraint violation `Ω(log κ / B)`, specifically
at least `(Real.log (matrixKappa (geomPackingMatrix n)) / Real.log 2 + 2) / (2 * B)` (and any
competitiveness feasibility parameter `V` on `geomPackingMatrix n` must be at least this bound). -/
theorem singleConstraint_online_lower_bound {n : ℕ} (hn : 0 < n) {B : ℝ} (hB : 0 < B)
    (alg : ∀ {r : ℕ}, Matrix (Fin 1) (Fin r) ℝ → (Fin 1 → ℝ) → (Fin r → ℝ))
    (hcausal : IsHorizonCausalOnlineAlg 1 alg)
    (hcomp : ∀ r : ℕ, 0 < r → r ≤ n → ∃ V : ℝ,
      (packingLPProblem (geomPackingMatrix r) unitCap
        (geomPackingMatrix_nonneg r) unitCap_pos).IsCompetitiveFeasible
          B V (alg (geomPackingMatrix r) unitCap)) :
    let x := alg (geomPackingMatrix n) unitCap
    ((Real.log (matrixKappa (geomPackingMatrix n)) / Real.log 2 + 2) / (2 * B) ≤
        (geomPackingMatrix n *ᵥ x) 0 / unitCap 0) ∧
      ∀ V : ℝ,
        (packingLPProblem (geomPackingMatrix n) unitCap
          (geomPackingMatrix_nonneg n) unitCap_pos).IsCompetitiveFeasible B V x →
        (Real.log (matrixKappa (geomPackingMatrix n)) / Real.log 2 + 2) / (2 * B) ≤ V := by
  dsimp only
  set x := alg (geomPackingMatrix n) unitCap
  have hx_pref : ∀ k : Fin n, (2 : ℝ) ^ k.val / B ≤ ∑ j ∈ univ.filter (· ≤ k), x j := by
    intro k
    let r := k.val + 1
    have hr_pos : 0 < r := Nat.succ_pos k.val
    have hr_le : r ≤ n := k.isLt
    obtain ⟨V, hVr⟩ := hcomp r hr_pos hr_le
    have hopt := geomPackingLP_opt_ge hr_pos
    have hopt_div : (2 : ℝ) ^ k.val / B ≤
        (packingLPProblem (geomPackingMatrix r) unitCap
          (geomPackingMatrix_nonneg r) unitCap_pos).opt / B := by
      have hk_sub : r - 1 = k.val := Nat.add_sub_cancel k.val 1
      rw [← hk_sub]
      exact div_le_div_of_nonneg_right hopt (le_of_lt hB)
    have hcomp_r : (packingLPProblem (geomPackingMatrix r) unitCap
        (geomPackingMatrix_nonneg r) unitCap_pos).opt / B ≤
          linearPackingObj r (alg (geomPackingMatrix r) unitCap) := by
      simpa [packingLPProblem_f_apply] using hVr.opt_div_le
    have hsum_eq : linearPackingObj r (alg (geomPackingMatrix r) unitCap) =
        ∑ j ∈ univ.filter (· ≤ k), x j := by
      rw [linearPackingObj_apply]
      refine sum_bij (fun j _ => ⟨j.val, Nat.lt_of_lt_of_le j.isLt hr_le⟩) ?_ ?_ ?_ ?_
      · intro j _
        simp only [mem_filter, mem_univ, true_and, Fin.le_def]
        exact Nat.le_of_lt_succ j.isLt
      · intro _ _ _ _ h
        exact Fin.ext (Fin.mk.inj h)
      · intro j hj
        have hjlt : j.val < r := Nat.lt_succ_of_le (mem_filter.mp hj).2
        exact ⟨⟨j.val, hjlt⟩, mem_univ _, Fin.eta j j.isLt⟩
      · intro j _
        exact (isHorizonCausalOnlineAlg_iff 1 @alg).mp hcausal
          (geomPackingMatrix r) (geomPackingMatrix n) unitCap j.val j.isLt
          (Nat.lt_of_lt_of_le j.isLt hr_le) (matrixPrefixEq_geomPackingMatrix r n j.val)
    exact hopt_div.trans (hcomp_r.trans (le_of_eq hsum_eq))
  have hload : ((n : ℝ) + 1) / (2 * B) ≤ (geomPackingMatrix n *ᵥ x) 0 / unitCap 0 := by
    have haux := singleConstraint_prefixCompetitive_load_ge_aux hn B hx_pref
    have hmul : (geomPackingMatrix n *ᵥ x) 0 = ∑ j : Fin n, (1 / 2 : ℝ) ^ j.val * x j := rfl
    simpa [hmul, unitCap] using haux
  have hlog_eq : Real.log (matrixKappa (geomPackingMatrix n)) / Real.log 2 + 2 = (n : ℝ) + 1 := by
    rw [matrixKappa_geomPackingMatrix hn, Real.log_pow]
    have hl2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    rw [mul_div_cancel_right₀ _ hl2, Nat.cast_sub hn, Nat.cast_one]
    ring
  have hbound : (Real.log (matrixKappa (geomPackingMatrix n)) / Real.log 2 + 2) / (2 * B) ≤
      (geomPackingMatrix n *ᵥ x) 0 / unitCap 0 := by
    rw [hlog_eq]
    exact hload
  refine ⟨hbound, fun V hxV => ?_⟩
  have hV : (geomPackingMatrix n *ᵥ x) 0 / unitCap 0 ≤ V := by
    have hm := hxV.isVFeasible.mulVec_apply_le 0
    simpa [packingLPProblem_A_apply, packingLPProblem_b_apply, unitCap] using hm
  exact hbound.trans hV

/-- Matching `m = 1` upper bound (`arXiv_applications.tex:20,23`): `bnPackingSol` is a causal
online algorithm achieving `B`-competitiveness and constraint violation at most
`2 ln(1 + κ) / B` for every `1 × n` packing LP, and at most `2 (ln 2 + ln κ) / B` on
`geomPackingMatrix n` (`n ≥ 1`), refuting strict `ω(log(m κ) / B)` when `m = 1` and confirming
tight `Θ(log κ / B)` dependence. -/
theorem singleConstraint_bnPackingSol_upper_bound {B : ℝ} (hB : 0 < B) :
    IsHorizonCausalOnlineAlg 1 (fun A b => bnPackingSol A b B) ∧
      (∀ {n : ℕ} (A : Matrix (Fin 1) (Fin n) ℝ) (b : Fin 1 → ℝ)
        (hA : ∀ i j, 0 ≤ A i j) (hb : ∀ i, 0 < b i), HasPositiveColEntry A →
        (packingLPProblem A b hA hb).IsCompetitiveFeasible
          B (2 * Real.log (1 + matrixKappa A) / B) (bnPackingSol A b B) ∧
        (A *ᵥ bnPackingSol A b B) 0 / b 0 ≤ 2 * Real.log (1 + matrixKappa A) / B) ∧
      (∀ n : ℕ,
        (geomPackingMatrix n *ᵥ bnPackingSol (geomPackingMatrix n) unitCap B) 0 / unitCap 0 ≤
          2 * (Real.log 2 + Real.log (matrixKappa (geomPackingMatrix n))) / B) := by
  refine ⟨bnPackingSol_isHorizonCausalOnlineAlg 1 B, ?_, ?_⟩
  · intro n A b hA hb hcol
    have hcomp := bnPackingSol_competitive hA hb hcol hB
    have hcomp' : (packingLPProblem A b hA hb).IsCompetitiveFeasible
        B (2 * Real.log (1 + matrixKappa A) / B) (bnPackingSol A b B) := by
      simpa using hcomp
    have hload := bnPackingSol_row_load_le hA hb hB (i := 0)
    simp only [Nat.cast_one, one_mul] at hload
    have hrow_le : 2 * Real.log (1 + rowKappa A 0) / B ≤
        2 * Real.log (1 + matrixKappa A) / B := by
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hB)
      refine mul_le_mul_of_nonneg_left ?_ zero_le_two
      have hpos : 0 < 1 + rowKappa A 0 := by linarith [one_le_rowKappa A 0]
      exact Real.log_le_log hpos (by linarith [rowKappa_le_matrixKappa A 0])
    have hdiv : (A *ᵥ bnPackingSol A b B) 0 / b 0 ≤ 2 * Real.log (1 + matrixKappa A) / B :=
      ((div_le_iff₀ (hb 0)).mpr (by rw [mul_comm]; exact hload)).trans hrow_le
    exact ⟨hcomp', hdiv⟩
  · intro n
    have hload := bnPackingSol_row_load_le (geomPackingMatrix_nonneg n) unitCap_pos hB (i := 0)
    simp only [Nat.cast_one, one_mul, unitCap] at hload
    have hκ : 1 ≤ matrixKappa (geomPackingMatrix n) := one_le_matrixKappa _
    have hpos1 : 0 < 1 + rowKappa (geomPackingMatrix n) 0 := by
      linarith [one_le_rowKappa (geomPackingMatrix n) 0]
    have hlog_le : Real.log (1 + rowKappa (geomPackingMatrix n) 0) ≤
        Real.log 2 + Real.log (matrixKappa (geomPackingMatrix n)) := by
      have hle2 : 1 + rowKappa (geomPackingMatrix n) 0 ≤
          2 * matrixKappa (geomPackingMatrix n) := by
        linarith [rowKappa_le_matrixKappa (geomPackingMatrix n) 0]
      have hlog1 := Real.log_le_log hpos1 hle2
      rwa [Real.log_mul (by norm_num) (by linarith)] at hlog1
    have hdiv_le : 2 * Real.log (1 + rowKappa (geomPackingMatrix n) 0) / B ≤
        2 * (Real.log 2 + Real.log (matrixKappa (geomPackingMatrix n))) / B :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_le zero_le_two) (le_of_lt hB)
    have hrow : (geomPackingMatrix n *ᵥ bnPackingSol (geomPackingMatrix n) unitCap B) 0 /
        unitCap 0 ≤ 2 * Real.log (1 + rowKappa (geomPackingMatrix n) 0) / B := by
      simpa [unitCap] using hload
    exact hrow.trans hdiv_le

/-! ### Corollary 5 and Dynamic Condition-Number Switching (`arXiv_applications.tex:25–31`) -/

/-- Global violation factor `β = 2 ln(1 + m κ) / B` of the Buchbinder–Naor subroutine. -/
noncomputable def bnViolationFactor (A : Matrix (Fin m) (Fin n) ℝ) (B : ℝ) : ℝ :=
  2 * Real.log (1 + (m : ℝ) * matrixKappa A) / B

theorem bnViolationFactor_nonneg (A : Matrix (Fin m) (Fin n) ℝ) {B : ℝ} (hB : 0 < B) :
    0 ≤ bnViolationFactor A B := by
  unfold bnViolationFactor
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  have hlog : 0 ≤ Real.log (1 + (m : ℝ) * matrixKappa A) :=
    Real.log_nonneg (by nlinarith [one_le_matrixKappa A])
  positivity

/-- Prefix violation factor `β_r = 2 ln(1 + m κ^{(r)}) / B` revealed up to round `r`. -/
noncomputable def bnPrefixViolationFactor (A : Matrix (Fin m) (Fin n) ℝ) (B : ℝ) (r : ℕ) : ℝ :=
  2 * Real.log (1 + (m : ℝ) * prefixMatrixKappa A r) / B

theorem bnPrefixViolationFactor_nonneg (A : Matrix (Fin m) (Fin n) ℝ) {B : ℝ} (hB : 0 < B)
    (r : ℕ) : 0 ≤ bnPrefixViolationFactor A B r := by
  unfold bnPrefixViolationFactor
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  have hlog : 0 ≤ Real.log (1 + (m : ℝ) * prefixMatrixKappa A r) :=
    Real.log_nonneg (by nlinarith [one_le_prefixMatrixKappa A r])
  positivity

theorem bnPrefixViolationFactor_mono (A : Matrix (Fin m) (Fin n) ℝ) {B : ℝ} (hB : 0 < B) :
    Monotone (bnPrefixViolationFactor A B) := by
  intro r₁ r₂ hr
  unfold bnPrefixViolationFactor
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  have hpos : 0 < 1 + (m : ℝ) * prefixMatrixKappa A r₁ := by
    nlinarith [one_le_prefixMatrixKappa A r₁]
  refine div_le_div_of_nonneg_right ?_ (le_of_lt hB)
  refine mul_le_mul_of_nonneg_left (Real.log_le_log hpos ?_) zero_le_two
  linarith [mul_le_mul_of_nonneg_left (prefixMatrixKappa_mono A hr) hm]

theorem bnPrefixViolationFactor_le_bnViolationFactor (A : Matrix (Fin m) (Fin n) ℝ) {B : ℝ}
    (hB : 0 < B) (r : ℕ) : bnPrefixViolationFactor A B r ≤ bnViolationFactor A B := by
  unfold bnPrefixViolationFactor bnViolationFactor
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  have hpos : 0 < 1 + (m : ℝ) * prefixMatrixKappa A r := by
    nlinarith [one_le_prefixMatrixKappa A r]
  refine div_le_div_of_nonneg_right ?_ (le_of_lt hB)
  refine mul_le_mul_of_nonneg_left (Real.log_le_log hpos ?_) zero_le_two
  linarith [mul_le_mul_of_nonneg_left (prefixMatrixKappa_le_matrixKappa A r) hm]

/-- Learning-augmented online packing LP solution using fixed global threshold `β`. -/
noncomputable def bnLearningAugmentedSol (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (hb : ∀ i, 0 < b i) (B : ℝ) (x' : Fin n → ℝ) : Fin n → ℝ :=
  (packingLPProblem A b hA hb).switchingSol (bnViolationFactor A B) (bnPackingSol A b B) x'

/-- Corollary 5 (`arXiv_applications.tex:27–29`): `(2, β)`-consistent, `2B`-robust, and
`(3β/2)`-feasible with `β = 2 ln(1 + m κ) / B`. -/
theorem cor_packing_lp {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hb : ∀ i, 0 < b i) (hcol : HasPositiveColEntry A)
    {B : ℝ} (hB : 0 < B) {x' : Fin n → ℝ} (hx' : 0 ≤ x') :
    (packingLPProblem A b hA hb).IsConsistentRobustFeasible
      2 (bnViolationFactor A B) (2 * B) (3 * bnViolationFactor A B / 2)
      x' (bnLearningAugmentedSol A b hA hb B x') :=
  (packingLPProblem A b hA hb).switchingSol_isConsistentRobustFeasible
    (bnPackingSol_competitive hA hb hcol hB) hx'

/-- Fully causal learning-augmented online packing LP solution using the time-varying prefix
violation factor `bnPrefixViolationFactor A B j.val` and causal subroutine `bnPackingSol`. -/
noncomputable def bnDynamicLearningAugmentedSol (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (hb : ∀ i, 0 < b i) (B : ℝ) (x' : Fin n → ℝ) : Fin n → ℝ :=
  (packingLPProblem A b hA hb).dynamicSwitchingSol
    (fun j => bnPrefixViolationFactor A B j.val) (bnPackingSol A b B) x'

/-- Horizon-agnostic online causality of `bnDynamicLearningAugmentedSol`. -/
theorem bnDynamicLearningAugmentedSol_horizon_eq_of_prefix_eq {n₁ n₂ : ℕ}
    {A₁ : Matrix (Fin m) (Fin n₁) ℝ} {A₂ : Matrix (Fin m) (Fin n₂) ℝ}
    {b : Fin m → ℝ} (hA₁ : ∀ i j, 0 ≤ A₁ i j) (hA₂ : ∀ i j, 0 ≤ A₂ i j)
    (hb : ∀ i, 0 < b i) {B : ℝ} {x'₁ : Fin n₁ → ℝ} {x'₂ : Fin n₂ → ℝ}
    {k : ℕ} (hk₁ : k < n₁) (hk₂ : k < n₂)
    (hA : MatrixPrefixEq A₁ A₂ k) (hx' : VectorPrefixEq x'₁ x'₂ k) :
    bnDynamicLearningAugmentedSol A₁ b hA₁ hb B x'₁ ⟨k, hk₁⟩ =
      bnDynamicLearningAugmentedSol A₂ b hA₂ hb B x'₂ ⟨k, hk₂⟩ := by
  dsimp only [bnDynamicLearningAugmentedSol]
  have hb_eq : (packingLPProblem A₁ b hA₁ hb).b = (packingLPProblem A₂ b hA₂ hb).b := by simp
  have hA_eq : MatrixPrefixEq (packingLPProblem A₁ b hA₁ hb).A
      (packingLPProblem A₂ b hA₂ hb).A k := by
    simpa [matrixPrefixEq_iff] using hA
  refine PackingProblem.dynamicSwitchingSol_horizon_eq_of_prefix_eq hk₁ hk₂ hb_eq ?_ ?_ hA_eq hx'
  · simp [bnPrefixViolationFactor, prefixMatrixKappa_horizon_eq_of_prefix_eq hk₁ hk₂ hA]
  · exact (isHorizonCausalOnlineAlg_iff _ _).mp
      (bnPackingSol_isHorizonCausalOnlineAlg m B) A₁ A₂ b k hk₁ hk₂ hA

/-- Performance guarantee of the fully causal `bnDynamicLearningAugmentedSol`. -/
theorem bnDynamicLearningAugmentedSol_isConsistentRobustFeasible {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} (hA : ∀ i j, 0 ≤ A i j) (hb : ∀ i, 0 < b i) (hcol : HasPositiveColEntry A)
    {B : ℝ} (hB : 0 < B) {x' : Fin n → ℝ} (hx' : 0 ≤ x') :
    (packingLPProblem A b hA hb).IsConsistentRobustFeasible
      2 (bnPrefixViolationFactor A B 0) (2 * B) (3 * bnViolationFactor A B / 2)
      x' (bnDynamicLearningAugmentedSol A b hA hb B x') :=
  (packingLPProblem A b hA hb).dynamicSwitchingSol_isConsistentRobustFeasible
    (bnPrefixViolationFactor_nonneg A hB 0)
    (fun j => bnPrefixViolationFactor_mono A hB (Nat.zero_le j.val))
    (fun j => bnPrefixViolationFactor_le_bnViolationFactor A hB j.val)
    (bnPackingSol_competitive hA hb hcol hB) hx'

private def dynamicReentryMat : Matrix (Fin 1) (Fin 2) ℝ :=
  fun _ j => if j = 0 then 1 else 4

private def dynamicReentryCap : Fin 1 → ℝ :=
  fun _ => 1

private theorem dynamicReentryMat_nonneg (i : Fin 1) (j : Fin 2) : 0 ≤ dynamicReentryMat i j := by
  dsimp [dynamicReentryMat]; split_ifs <;> norm_num

private theorem dynamicReentryCap_pos (i : Fin 1) : 0 < dynamicReentryCap i := by
  dsimp [dynamicReentryCap]; norm_num

/-- Concrete `1 × 2` dynamic re-entry LP witness (`arXiv_applications.tex:30–31`). -/
def dynamicReentryLP : PackingProblem 1 2 :=
  packingLPProblem dynamicReentryMat dynamicReentryCap
    dynamicReentryMat_nonneg dynamicReentryCap_pos

/-- Non-decreasing threshold schedule $\beta = (1, 4)$ illustrating advice re-entry. -/
def dynamicReentryBeta : Fin 2 → ℝ :=
  fun j => if j = 0 then 1 else 4

/-- Advice vector $x' = (2, 1/4)$ exceeding threshold $\beta_0 = 1$ at round $0$ but becoming
prefix-feasible under $\beta_1 = 4$ at round $1$. -/
noncomputable def dynamicReentryAdvice : Fin 2 → ℝ :=
  fun j => if j = 0 then 2 else 1 / 4

/-- Witness for the dynamic threshold re-entry remark (`arXiv_applications.tex:30–31`). -/
theorem dynamicSwitching_reentry_witness (xO : Fin 2 → ℝ) :
    Monotone dynamicReentryBeta ∧
      dynamicReentryBeta 0 < dynamicReentryBeta 1 ∧
      ¬ dynamicReentryLP.IsPrefixFeasible (dynamicReentryBeta 0) dynamicReentryAdvice 0 ∧
      dynamicReentryLP.IsPrefixFeasible (dynamicReentryBeta 1) dynamicReentryAdvice 1 ∧
      dynamicReentryLP.dynamicSwitchingSol dynamicReentryBeta xO dynamicReentryAdvice 0 = xO 0 ∧
      dynamicReentryLP.dynamicSwitchingSol dynamicReentryBeta xO dynamicReentryAdvice 1 =
        (xO 1 + dynamicReentryAdvice 1) / 2 := by
  have hmono : Monotone dynamicReentryBeta := by
    intro j₁ j₂ hj
    fin_cases j₁ <;> fin_cases j₂
    · exact le_refl _
    · norm_num [dynamicReentryBeta]
    · exact False.elim (by revert hj; decide)
    · exact le_refl _
  have hlt : dynamicReentryBeta 0 < dynamicReentryBeta 1 := by norm_num [dynamicReentryBeta]
  have hnpref0 :
      ¬ dynamicReentryLP.IsPrefixFeasible (dynamicReentryBeta 0) dynamicReentryAdvice 0 := by
    intro h
    have h0 := (PackingProblem.isPrefixFeasible_iff _ _ _ _).mp h 0
    have hfilter : (univ.filter (· ≤ (0 : Fin 2))) = {0} := by decide
    simp only [prefixLoad_apply, dynamicReentryLP, packingLPProblem_A_apply,
      packingLPProblem_b_apply, hfilter, sum_singleton] at h0
    norm_num [dynamicReentryMat, dynamicReentryCap, dynamicReentryAdvice, dynamicReentryBeta] at h0
  have hpref1 :
      dynamicReentryLP.IsPrefixFeasible (dynamicReentryBeta 1) dynamicReentryAdvice 1 := by
    rw [PackingProblem.isPrefixFeasible_iff]
    intro i
    fin_cases i
    have hfilter : (univ.filter (· ≤ (1 : Fin 2))) = {0, 1} := by decide
    simp only [prefixLoad_apply, dynamicReentryLP, packingLPProblem_A_apply,
      packingLPProblem_b_apply, hfilter, sum_pair (by decide : (0 : Fin 2) ≠ 1)]
    norm_num [dynamicReentryMat, dynamicReentryCap, dynamicReentryAdvice, dynamicReentryBeta]
  have hsol0 :
      dynamicReentryLP.dynamicSwitchingSol dynamicReentryBeta xO dynamicReentryAdvice 0 = xO 0 := by
    classical
    simp only [PackingProblem.dynamicSwitchingSol_apply, hnpref0, ↓reduceIte]
  have hsol1 :
      dynamicReentryLP.dynamicSwitchingSol dynamicReentryBeta xO dynamicReentryAdvice 1 =
        (xO 1 + dynamicReentryAdvice 1) / 2 := by
    classical
    simp only [PackingProblem.dynamicSwitchingSol_apply, hpref1, ↓reduceIte]
  exact ⟨hmono, hlt, hnpref0, hpref1, hsol0, hsol1⟩

end Papers.arxiv_2406_03574
