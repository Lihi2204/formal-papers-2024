module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Walzer, Marvin Williams, "A Simple
   yet Exact Analysis of the MultiQueue", arXiv:2410.08714, https://arxiv.org/abs/2410.08714.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2410_08714.CMultiQueue
public import Papers.arxiv_2410_08714.EJP
import CslibFrontier.Foundations.NumberTheory.Harmonic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2410_08714.CanKicking
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Necessity of `(☆)` and Logistic Limit of the Exponential-Jump Process (Sections 5.3–5.4)

This module formalizes Sections 5.3 and 5.4 of `arXiv:2410.08714` (`main.tex`, lines 750–806):

## Main definitions

* `ejpTrajMeasure`: i.i.d. trajectory law `⨂_{s : ℕ} (σ × Exp(1))` of choices and jump sizes.
* `ejpPosSeq`: token-position trajectory `(t₁^{(s)}, …, tₙ^{(s)})` of `(EJP)` from `t₀`.
* `ejpRelPos`: expected stationary relative position `g_n(x) = 𝔼[t_{⌈x n⌉} - t_{⌈n/2⌉}]` in the
  `2`-MultiQueue `(EJP)`.
* `ejpRelPosInv`: quantile inverse `g_n^{-1}(t) = inf {x ∈ (0, 1) | g_n(x) ≥ t}`.

## Main results

* `lem_non_convergence` (`lem:non-convergence`, `main.tex`, line 753): whenever `σ` violates `(☆)`,
  `𝔼[t_n^{(s)} - t_1^{(s)}] → ∞` as `s → ∞`.
* `cor_logistic` (`cor:logistic`, `main.tex`, line 786): for every `x ∈ (0, 1)`,
  `ejpRelPos n x → log (x / (1 - x))` as `n → ∞`.
* `cor_logistic_inv` (`main.tex`, line 789): for every `t : ℝ`,
  `ejpRelPosInv n t → exp t / (exp t + 1)` as `n → ∞`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

namespace Papers.arxiv_2410_08714

/-! ### Section 5.3: Necessity of `(☆)` (`lem:non-convergence`) -/

/-- I.i.d. trajectory probability space `⨂_{s : ℕ} (σ × Exp(1))` driving `(EJP)`. -/
def ejpTrajMeasure {n : ℕ} (σ : PMF (Fin n)) : Measure (ℕ → Fin n × ℝ) :=
  Measure.infinitePi fun _ => σ.toMeasure.prod (expMeasure 1)

/-- `ejpTrajMeasure σ` is a probability measure. -/
instance isProbabilityMeasure_ejpTrajMeasure {n : ℕ} (σ : PMF (Fin n)) :
    IsProbabilityMeasure (ejpTrajMeasure σ) := by
  unfold ejpTrajMeasure
  have : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  infer_instance

/-- Token-position trajectory `(t₁^{(s)}, …, tₙ^{(s)})` of `(EJP)` starting from `t₀`. -/
def ejpPosSeq {n : ℕ} (t₀ : Fin n → ℝ) (ω : ℕ → Fin n × ℝ) : ℕ → Fin n → ℝ
  | 0 => t₀
  | s + 1 => ejpStepPositions (ejpPosSeq t₀ ω s) (ω s).1 (ω s).2

/-- Finite-prefix version of `ejpPosSeq` depending only on the first `s` steps. -/
private def ejpPosFin {n : ℕ} (t₀ : Fin n → ℝ) :
    (s : ℕ) → (Fin s → Fin n × ℝ) → Fin n → ℝ
  | 0, _ => t₀
  | s + 1, u =>
    ejpStepPositions (ejpPosFin t₀ s (fun r => u r.castSucc))
      (u (Fin.last s)).1 (u (Fin.last s)).2

/-- `ejpPosSeq t₀ ω s` depends only on the first `s` coordinates of `ω`. -/
private theorem ejpPosSeq_eq_ejpPosFin {n : ℕ} (t₀ : Fin n → ℝ) (ω : ℕ → Fin n × ℝ) :
    ∀ s : ℕ, ejpPosSeq t₀ ω s = ejpPosFin t₀ s (fun r : Fin s => ω r.1)
  | 0 => rfl
  | s + 1 => by
    simp only [ejpPosSeq, ejpPosFin, Fin.val_last]
    rw [ejpPosSeq_eq_ejpPosFin t₀ ω s]
    rfl

/-- `ejpStepPositions t k x` is monotone for every `t, k, x`. -/
private theorem monotone_ejpStepPositions {n : ℕ} (t : Fin n → ℝ) (k : Fin n) (x : ℝ) :
    Monotone (ejpStepPositions t k x) := by
  rw [ejpStepPositions_eq]
  exact Tuple.monotone_sort (Function.update t k (t k + x))

/-- Along `ejpPosFin`, monotonicity of `t₀` is preserved at every step. -/
private theorem monotone_ejpPosFin {n : ℕ} {t₀ : Fin n → ℝ} (ht₀ : Monotone t₀) :
    ∀ (s : ℕ) (u : Fin s → Fin n × ℝ), Monotone (ejpPosFin t₀ s u)
  | 0, _ => ht₀
  | _ + 1, _ => monotone_ejpStepPositions _ _ _

/-- Sorting minimizes the sum of the first `i + 1` coordinates. -/
private theorem sum_sort_le_sum {n : ℕ} (u : Fin n → ℝ) (i : Fin n) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 ≤ i.1), (u ∘ Tuple.sort u) j) ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 ≤ i.1), u j := by
  let π := Tuple.sort u
  have hmono : Monotone (u ∘ π) := Tuple.monotone_sort u
  let A : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => j.1 ≤ i.1)
  let B : Finset (Fin n) := A.image π
  have hsumB : ∑ j ∈ A, (u ∘ π) j = ∑ k ∈ B, u k := by
    dsimp only [B, Function.comp_apply]
    rw [Finset.sum_image (fun a _ b _ h => π.injective h)]
  rw [hsumB]
  let M : ℝ := u (π i)
  have hcard : (B \ A).card = (A \ B).card := by
    have hBA : B.card = A.card := Finset.card_image_of_injective A π.injective
    have h1 := Finset.card_sdiff_add_card_inter B A
    have h2 := Finset.card_sdiff_add_card_inter A B
    rw [Finset.inter_comm] at h2
    omega
  have hleM : ∑ k ∈ B \ A, u k ≤ ((B \ A).card : ℝ) * M := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun k hk => ?_
    obtain ⟨r, hrA, rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hk).1
    have hri : r ≤ i := (Finset.mem_filter.mp hrA).2
    exact hmono hri
  have hgeM : ((A \ B).card : ℝ) * M ≤ ∑ j ∈ A \ B, u j := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun j hj => ?_
    have hjnotB : j ∉ B := (Finset.mem_sdiff.mp hj).2
    have hnotA : π.symm j ∉ A := fun h =>
      hjnotB (Finset.mem_image.mpr ⟨π.symm j, h, π.apply_symm_apply j⟩)
    have hilt : i ≤ π.symm j := by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnotA
      exact le_of_lt hnotA
    have := hmono hilt
    simpa [Function.comp_apply, π] using this
  have hsplitB : ∑ k ∈ B, u k = (∑ k ∈ B \ A, u k) + ∑ k ∈ B ∩ A, u k := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter B A), Finset.sdiff_union_inter]
  have hsplitA : ∑ j ∈ A, u j = (∑ j ∈ A \ B, u j) + ∑ j ∈ A ∩ B, u j := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter A B), Finset.sdiff_union_inter]
  rw [hsplitB, hsplitA, Finset.inter_comm A B]
  rw [hcard] at hleM
  linarith

/-- Total sum of token positions increases by exactly `x` in one `(EJP)` step. -/
private theorem sum_ejpStepPositions {n : ℕ} (t : Fin n → ℝ) (k : Fin n) (x : ℝ) :
    ∑ j : Fin n, ejpStepPositions t k x j = (∑ j : Fin n, t j) + x := by
  rw [ejpStepPositions_eq]
  have hperm : ∑ j : Fin n, (Function.update t k (t k + x) ∘ Tuple.sort _) j =
      ∑ j : Fin n, Function.update t k (t k + x) j :=
    Equiv.sum_comp (Tuple.sort (Function.update t k (t k + x))) (Function.update t k (t k + x))
  rw [hperm]
  have hupd : ∑ j : Fin n, Function.update t k (t k + x) j =
      (∑ j : Fin n, t j) + (t k + x - t k) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
      ← Finset.add_sum_erase _ t (Finset.mem_univ k), Function.update_self]
    have her : ∑ j ∈ Finset.univ.erase k, Function.update t k (t k + x) j =
        ∑ j ∈ Finset.univ.erase k, t j :=
      Finset.sum_congr rfl fun j hj => Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
    rw [her]; ring
  rw [hupd]; ring

/-- Mean gap `D_i(t) = (1/n) ∑_{j} t_j - (1/(i+1)) ∑_{j ≤ i} t_j` (`m_n - m_i` in `main.tex`). -/
private def meanGap {n : ℕ} (i : Fin (n - 1)) (t : Fin n → ℝ) : ℝ :=
  (∑ j : Fin n, t j) / (n : ℝ) -
    (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 ≤ i.1), t j) / ((i.1 + 1 : ℕ) : ℝ)

/-- For any monotone `t`, `0 ≤ meanGap i t ≤ t (n - 1) - t 0`. -/
private theorem meanGap_bounds {n : ℕ} (i : Fin (n - 1)) {t : Fin n → ℝ} (ht : Monotone t) :
    0 ≤ meanGap i t ∧
      meanGap i t ≤ t ⟨n - 1, by have := i.2; omega⟩ - t ⟨0, by have := i.2; omega⟩ := by
  have hi2 := i.2
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hi_pos : (0 : ℝ) < ((i.1 + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  let A : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => j.1 ≤ i.1)
  have hAcard : A.card = i.1 + 1 := by
    have hbij : A.image Fin.val = Finset.range (i.1 + 1) := by
      ext a
      simp only [Finset.mem_image, A, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range]
      constructor
      · rintro ⟨j, hj, rfl⟩; omega
      · intro ha; exact ⟨⟨a, by omega⟩, by dsimp only; omega, rfl⟩
    rw [← Finset.card_image_of_injective A Fin.val_injective, hbij, Finset.card_range]
  have hAc_card : (Finset.univ.filter (fun j : Fin n => ¬ j.1 ≤ i.1)).card = n - (i.1 + 1) := by
    have hsum := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun j : Fin n => j.1 ≤ i.1) (f := fun _ => (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at hsum
    change A.card + _ = n at hsum
    omega
  constructor
  · -- Show `0 ≤ meanGap i t`
    unfold meanGap
    rw [sub_nonneg, div_le_div_iff₀ hi_pos hn_pos]
    have hsplit : ∑ j : Fin n, t j =
        (∑ j ∈ A, t j) + ∑ j ∈ Finset.univ.filter (fun j : Fin n => ¬ j.1 ≤ i.1), t j :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hle_i : ∑ j ∈ A, t j ≤ ((i.1 + 1 : ℕ) : ℝ) * t ⟨i.1, by omega⟩ := by
      have : ∑ j ∈ A, t j ≤ ∑ _j ∈ A, t ⟨i.1, by omega⟩ :=
        Finset.sum_le_sum fun j hj => ht (Fin.le_iff_val_le_val.mpr (Finset.mem_filter.mp hj).2)
      rwa [Finset.sum_const, hAcard, nsmul_eq_mul] at this
    have hge_i : ((n - (i.1 + 1) : ℕ) : ℝ) * t ⟨i.1, by omega⟩ ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => ¬ j.1 ≤ i.1), t j := by
      have : ∑ _j ∈ Finset.univ.filter (fun j : Fin n => ¬ j.1 ≤ i.1), t ⟨i.1, by omega⟩ ≤
          ∑ j ∈ Finset.univ.filter (fun j : Fin n => ¬ j.1 ≤ i.1), t j :=
        Finset.sum_le_sum fun j hj => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hj
          exact ht (Fin.le_iff_val_le_val.mpr (by dsimp only; omega))
      rwa [Finset.sum_const, hAc_card, nsmul_eq_mul] at this
    have hn_split : (n : ℝ) = ((i.1 + 1 : ℕ) : ℝ) + ((n - (i.1 + 1) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : n = (i.1 + 1) + (n - (i.1 + 1)))
    have hrem_nn : (0 : ℝ) ≤ ((n - (i.1 + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
    change (∑ j ∈ A, t j) * (n : ℝ) ≤ (∑ j : Fin n, t j) * ((i.1 + 1 : ℕ) : ℝ)
    rw [hsplit, hn_split]
    have h1 := mul_le_mul_of_nonneg_right hle_i hrem_nn
    have h2 := mul_le_mul_of_nonneg_left hge_i hi_pos.le
    linarith
  · -- Show `meanGap i t ≤ t (n - 1) - t 0`
    unfold meanGap
    have hmax : (∑ j : Fin n, t j) / (n : ℝ) ≤ t ⟨n - 1, by omega⟩ := by
      rw [div_le_iff₀ hn_pos]
      calc ∑ j : Fin n, t j
          ≤ ∑ _j : Fin n, t ⟨n - 1, by omega⟩ :=
            Finset.sum_le_sum fun j _ =>
              ht (Fin.le_iff_val_le_val.mpr (by dsimp only; have := j.2; omega))
        _ = (n : ℝ) * t ⟨n - 1, by omega⟩ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = t ⟨n - 1, by omega⟩ * (n : ℝ) := mul_comm _ _
    have hmin : t ⟨0, by omega⟩ ≤ (∑ j ∈ A, t j) / ((i.1 + 1 : ℕ) : ℝ) := by
      rw [le_div_iff₀ hi_pos]
      calc t ⟨0, by omega⟩ * ((i.1 + 1 : ℕ) : ℝ)
          = ((i.1 + 1 : ℕ) : ℝ) * t ⟨0, by omega⟩ := mul_comm _ _
        _ = ∑ _j ∈ A, t ⟨0, by omega⟩ := by rw [Finset.sum_const, hAcard, nsmul_eq_mul]
        _ ≤ ∑ j ∈ A, t j :=
          Finset.sum_le_sum fun j _ => ht (Fin.le_iff_val_le_val.mpr (Nat.zero_le _))
    linarith

/-- One-step weight `a_i(k) = 1/n - 1_{k ≤ i}/(i+1)`. -/
private def stepCoeff {n : ℕ} (i : Fin (n - 1)) (k : Fin n) : ℝ :=
  (n : ℝ)⁻¹ - if k.1 ≤ i.1 then (((i.1 + 1 : ℕ) : ℝ))⁻¹ else 0

/-- One-step drift: `meanGap i (ejpStepPositions t k x) ≥ meanGap i t + stepCoeff i k * x`. -/
private theorem meanGap_step_ge {n : ℕ} (i : Fin (n - 1)) (t : Fin n → ℝ) (k : Fin n) (x : ℝ) :
    meanGap i t + stepCoeff i k * x ≤ meanGap i (ejpStepPositions t k x) := by
  have hi_pos : (0 : ℝ) < ((i.1 + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  unfold meanGap stepCoeff
  rw [sum_ejpStepPositions]
  have hle : (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 ≤ i.1), ejpStepPositions t k x j) ≤
      (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 ≤ i.1), t j) +
        if k.1 ≤ i.1 then x else 0 := by
    calc ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 ≤ i.1), ejpStepPositions t k x j
        ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 ≤ i.1),
            Function.update t k (t k + x) j := by
          rw [ejpStepPositions_eq]
          exact sum_sort_le_sum (Function.update t k (t k + x)) ⟨i.1, by omega⟩
      _ = (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 ≤ i.1), t j) +
            if k.1 ≤ i.1 then x else 0 := by
          by_cases hk : k.1 ≤ i.1
          · have hmem : k ∈ Finset.univ.filter (fun j : Fin n => j.1 ≤ i.1) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
            simp only [hk, ↓reduceIte]
            rw [← Finset.add_sum_erase _ _ hmem,
              ← Finset.add_sum_erase _ t hmem, Function.update_self]
            have her : ∑ j ∈ (Finset.univ.filter fun j : Fin n => j.1 ≤ i.1).erase k,
                Function.update t k (t k + x) j =
                ∑ j ∈ (Finset.univ.filter fun j : Fin n => j.1 ≤ i.1).erase k, t j :=
              Finset.sum_congr rfl fun j hj =>
                Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
            rw [her]; ring
          · simp only [hk, ↓reduceIte, add_zero]
            refine Finset.sum_congr rfl fun j hj => ?_
            have hne : j ≠ k := fun h => hk (h ▸ (Finset.mem_filter.mp hj).2)
            exact Function.update_of_ne hne _ _
  have hdiv := div_le_div_of_nonneg_right hle hi_pos.le
  rw [add_div] at hdiv
  rw [add_div]
  by_cases hk : k.1 ≤ i.1
  · simp only [hk, ↓reduceIte, div_eq_mul_inv] at hdiv ⊢
    linarith
  · simp only [hk, ↓reduceIte, sub_zero, div_eq_mul_inv] at hdiv ⊢
    linarith

/-- Finite-prefix random walk `S_s(u) = ∑_{r : Fin s} stepCoeff i (u r).1 * (u r).2`. -/
private def walkSumFin {n : ℕ} (i : Fin (n - 1)) (s : ℕ) (u : Fin s → Fin n × ℝ) : ℝ :=
  ∑ r : Fin s, stepCoeff i (u r).1 * (u r).2

/-- Inductively, `meanGap i (ejpPosFin t₀ s u) ≥ meanGap i t₀ + walkSumFin i s u`. -/
private theorem meanGap_ejpPosFin_ge {n : ℕ} (i : Fin (n - 1)) (t₀ : Fin n → ℝ) :
    ∀ (s : ℕ) (u : Fin s → Fin n × ℝ),
      meanGap i t₀ + walkSumFin i s u ≤ meanGap i (ejpPosFin t₀ s u)
  | 0, _ => by simp [ejpPosFin, walkSumFin]
  | s + 1, u => by
    have ih := meanGap_ejpPosFin_ge i t₀ s (fun r => u r.castSucc)
    have hstep := meanGap_step_ge i (ejpPosFin t₀ s (fun r => u r.castSucc))
      (u (Fin.last s)).1 (u (Fin.last s)).2
    have hwalk : walkSumFin i (s + 1) u =
        walkSumFin i s (fun r => u r.castSucc) +
          stepCoeff i (u (Fin.last s)).1 * (u (Fin.last s)).2 := by
      unfold walkSumFin
      exact Fin.sum_univ_castSucc _
    rw [hwalk]
    dsimp only [ejpPosFin]
    linarith

/-- One-step spread bound: `|t'_{n-1} - t'_0| ≤ |t_{n-1} - t_0| + 2 * |x|` for monotone `t`. -/
private theorem spread_ejpStepPositions_le {n : ℕ} (hn : 0 < n) {t : Fin n → ℝ} (ht : Monotone t)
    (k : Fin n) (x : ℝ) :
    ejpStepPositions t k x ⟨n - 1, by omega⟩ - ejpStepPositions t k x ⟨0, hn⟩ ≤
      (t ⟨n - 1, by omega⟩ - t ⟨0, hn⟩) + 2 * |x| := by
  let u := Function.update t k (t k + x)
  have hmax : ejpStepPositions t k x ⟨n - 1, by omega⟩ ≤ t ⟨n - 1, by omega⟩ + |x| := by
    rw [ejpStepPositions_eq]
    dsimp only [Function.comp_apply]
    let j := Tuple.sort u ⟨n - 1, by omega⟩
    change u j ≤ t ⟨n - 1, by omega⟩ + |x|
    dsimp only [u]
    by_cases hjk : j = k
    · rw [hjk, Function.update_self]
      have h1 : t k ≤ t ⟨n - 1, by omega⟩ :=
        ht (Fin.le_iff_val_le_val.mpr (by dsimp only; have := k.2; omega))
      linarith [le_abs_self x]
    · rw [Function.update_of_ne hjk]
      have h1 : t j ≤ t ⟨n - 1, by omega⟩ :=
        ht (Fin.le_iff_val_le_val.mpr (by dsimp only; have := j.2; omega))
      linarith [abs_nonneg x]
  have hmin : t ⟨0, hn⟩ - |x| ≤ ejpStepPositions t k x ⟨0, hn⟩ := by
    rw [ejpStepPositions_eq]
    dsimp only [Function.comp_apply]
    let j := Tuple.sort u ⟨0, hn⟩
    change t ⟨0, hn⟩ - |x| ≤ u j
    dsimp only [u]
    by_cases hjk : j = k
    · rw [hjk, Function.update_self]
      have h1 : t ⟨0, hn⟩ ≤ t k := ht (Fin.le_iff_val_le_val.mpr (Nat.zero_le _))
      linarith [neg_abs_le x]
    · rw [Function.update_of_ne hjk]
      have h1 : t ⟨0, hn⟩ ≤ t j := ht (Fin.le_iff_val_le_val.mpr (Nat.zero_le _))
      linarith [abs_nonneg x]
  linarith

/-- Spread after `s` steps is bounded by initial spread plus `2 ∑_{r < s} |x_r|`. -/
private theorem spread_ejpPosFin_le {n : ℕ} (hn : 0 < n) {t₀ : Fin n → ℝ} (ht₀ : Monotone t₀) :
    ∀ (s : ℕ) (u : Fin s → Fin n × ℝ),
      0 ≤ ejpPosFin t₀ s u ⟨n - 1, by omega⟩ - ejpPosFin t₀ s u ⟨0, hn⟩ ∧
        ejpPosFin t₀ s u ⟨n - 1, by omega⟩ - ejpPosFin t₀ s u ⟨0, hn⟩ ≤
          (t₀ ⟨n - 1, by omega⟩ - t₀ ⟨0, hn⟩) + 2 * ∑ r : Fin s, |(u r).2|
  | 0, _ => by
    simp only [ejpPosFin, Finset.univ_eq_empty, Finset.sum_empty, mul_zero, add_zero]
    exact ⟨sub_nonneg.mpr (ht₀ (Fin.le_iff_val_le_val.mpr (Nat.zero_le _))), le_rfl⟩
  | s + 1, u => by
    have ih := spread_ejpPosFin_le hn ht₀ s (fun r => u r.castSucc)
    have hstep := spread_ejpStepPositions_le hn (monotone_ejpPosFin ht₀ s (fun r => u r.castSucc))
      (u (Fin.last s)).1 (u (Fin.last s)).2
    have hnn : 0 ≤ ejpPosFin t₀ (s + 1) u ⟨n - 1, by omega⟩ - ejpPosFin t₀ (s + 1) u ⟨0, hn⟩ :=
      sub_nonneg.mpr (monotone_ejpPosFin ht₀ (s + 1) u (Fin.le_iff_val_le_val.mpr (Nat.zero_le _)))
    have hsum : ∑ r : Fin (s + 1), |(u r).2| =
        (∑ r : Fin s, |(u r.castSucc).2|) + |(u (Fin.last s)).2| :=
      Fin.sum_univ_castSucc _
    exact ⟨hnn, by rw [hsum]; dsimp only [ejpPosFin]; linarith⟩

/-- Measurability of `ejpPosFin t₀ s`. -/
private theorem measurable_ejpPosFin {n : ℕ} (t₀ : Fin n → ℝ) :
    ∀ s : ℕ, Measurable (ejpPosFin t₀ s)
  | 0 => measurable_const
  | s + 1 => by
    have ih := measurable_ejpPosFin t₀ s
    have hprev : Measurable (fun u : Fin (s + 1) → Fin n × ℝ =>
        ejpPosFin t₀ s (fun r => u r.castSucc)) :=
      ih.comp (measurable_pi_iff.mpr fun r => measurable_pi_apply r.castSucc)
    have hupd : Measurable (fun u : Fin (s + 1) → Fin n × ℝ =>
        Function.update (ejpPosFin t₀ s (fun r => u r.castSucc)) (u (Fin.last s)).1
          (ejpPosFin t₀ s (fun r => u r.castSucc) (u (Fin.last s)).1 + (u (Fin.last s)).2)) := by
      refine measurable_pi_iff.mpr fun k => ?_
      have hfun : (fun u : Fin (s + 1) → Fin n × ℝ =>
          Function.update (ejpPosFin t₀ s (fun r => u r.castSucc)) (u (Fin.last s)).1
            (ejpPosFin t₀ s (fun r => u r.castSucc) (u (Fin.last s)).1 + (u (Fin.last s)).2) k) =
          fun u => if k = (u (Fin.last s)).1 then
            ejpPosFin t₀ s (fun r => u r.castSucc) k + (u (Fin.last s)).2
          else ejpPosFin t₀ s (fun r => u r.castSucc) k := by
        funext u
        by_cases hk : k = (u (Fin.last s)).1
        · subst hk; simp
        · simp [hk]
      rw [hfun]
      exact Measurable.ite
        (measurableSet_eq_fun measurable_const (measurable_fst.comp (measurable_pi_apply _)))
        (((measurable_pi_apply k).comp hprev).add (measurable_snd.comp (measurable_pi_apply _)))
        ((measurable_pi_apply k).comp hprev)
    let gUpd : (Fin (s + 1) → Fin n × ℝ) → Fin n → ℝ := fun u =>
      Function.update (ejpPosFin t₀ s (fun r => u r.castSucc)) (u (Fin.last s)).1
        (ejpPosFin t₀ s (fun r => u r.castSucc) (u (Fin.last s)).1 + (u (Fin.last s)).2)
    have heq : ejpPosFin t₀ (s + 1) = fun u => gUpd u ∘ Tuple.sort (gUpd u) := by
      funext u; dsimp only [ejpPosFin, gUpd]; rw [ejpStepPositions_eq]
    rw [heq]
    exact (measurable_comp_sort n).comp hupd

/-- Finite-prefix product measure `μFin σ s = ⨂_{r : Fin s} (σ × Exp(1))`. -/
private def ejpFinMeasure {n : ℕ} (σ : PMF (Fin n)) (s : ℕ) : Measure (Fin s → Fin n × ℝ) :=
  Measure.pi fun _ : Fin s => σ.toMeasure.prod (expMeasure 1)

/-- `ejpFinMeasure σ s` is a probability measure. -/
private theorem isProbabilityMeasure_ejpFinMeasure {n : ℕ} (σ : PMF (Fin n)) (s : ℕ) :
    IsProbabilityMeasure (ejpFinMeasure σ s) := by
  unfold ejpFinMeasure
  have : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  infer_instance

/-- Change-of-variables for Bochner integrals under any `MeasurePreserving` map. -/
private theorem integral_comp_measurePreserving {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {f : α → β}
    (hf : MeasurePreserving f μ ν) {g : β → ℝ} (hg : AEStronglyMeasurable g ν) :
    ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  rw [← hf.map_eq]
  exact (integral_map hf.measurable.aemeasurable (by rwa [hf.map_eq])).symm

/-- Integrability pullback under any `MeasurePreserving` map. -/
private theorem integrable_comp_measurePreserving {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {f : α → β}
    (hf : MeasurePreserving f μ ν) {g : β → ℝ} (hg : Integrable g ν) :
    Integrable (fun x => g (f x)) μ :=
  (integrable_map_measure (by rw [hf.map_eq]; exact hg.aestronglyMeasurable)
    hf.measurable.aemeasurable).mp (by rwa [hf.map_eq])

/-- Projection onto the first `s` steps is measure-preserving from `ejpTrajMeasure σ` to
`ejpFinMeasure σ s`. -/
private theorem measurePreserving_prefixProj {n : ℕ} (σ : PMF (Fin n)) (s : ℕ) :
    MeasurePreserving (fun (ω : ℕ → Fin n × ℝ) (r : Fin s) => ω r.1)
      (ejpTrajMeasure σ) (ejpFinMeasure σ s) := by
  have : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  let I : Finset ℕ := Finset.range s
  let eR : Fin s ≃ I :=
    { toFun := fun r => ⟨r.1, Finset.mem_range.mpr r.2⟩
      invFun := fun x => ⟨x.1, Finset.mem_range.mp x.2⟩
      left_inv := fun _ => Fin.ext rfl
      right_inv := fun _ => Subtype.ext rfl }
  have h1 : MeasurePreserving (I.restrict (π := fun _ : ℕ => Fin n × ℝ))
      (ejpTrajMeasure σ) (Measure.pi fun _ : I => σ.toMeasure.prod (expMeasure 1)) :=
    ⟨Finset.measurable_restrict I,
      Measure.infinitePi_map_restrict (μ := fun _ : ℕ => σ.toMeasure.prod (expMeasure 1))⟩
  let ePi := MeasurableEquiv.piCongrLeft (fun _ : Fin s => Fin n × ℝ) eR.symm
  have h2 : MeasurePreserving ePi
      (Measure.pi fun _ : I => σ.toMeasure.prod (expMeasure 1)) (ejpFinMeasure σ s) :=
    ⟨ePi.measurable,
      Measure.pi_map_piCongrLeft eR.symm (fun _ => σ.toMeasure.prod (expMeasure 1))⟩
  have hcomp : (fun (ω : ℕ → Fin n × ℝ) (r : Fin s) => ω r.1) = ePi ∘ I.restrict := by
    funext ω r
    simp [ePi, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, eR, I]
  rw [hcomp]
  exact h2.comp h1

/-- Integrability of any power `|stepCoeff i p.1 * p.2| ^ m` under `σ × Exp(1)`. -/
private theorem integrable_step_pow {n : ℕ} (σ : PMF (Fin n)) (i : Fin (n - 1)) (m : ℕ) :
    Integrable (fun p : Fin n × ℝ => (stepCoeff i p.1 * p.2) ^ m)
      (σ.toMeasure.prod (expMeasure 1)) := by
  have : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  have heq : (fun p : Fin n × ℝ => (stepCoeff i p.1 * p.2) ^ m) =
      fun p => (stepCoeff i p.1 ^ m) * (p.2 ^ m) := by funext p; ring
  rw [heq]
  exact (Integrable.of_finite (f := fun k : Fin n => stepCoeff i k ^ m)
    (μ := σ.toMeasure)).mul_prod
    (TauCeti.Probability.integrable_pow_expMeasure zero_lt_one m)

/-- `|stepCoeff i k| ≤ 1` for every `i : Fin (n - 1)` and `k : Fin n`. -/
private theorem abs_stepCoeff_le_one {n : ℕ} (i : Fin (n - 1)) (k : Fin n) :
    |stepCoeff i k| ≤ 1 := by
  unfold stepCoeff
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by have := i.2; omega : 1 ≤ n)
  have hi1 : (1 : ℝ) ≤ ((i.1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos i.1
  have hn_inv : 0 < (n : ℝ)⁻¹ ∧ (n : ℝ)⁻¹ ≤ 1 :=
    ⟨inv_pos.mpr (by linarith), inv_le_one_of_one_le₀ hn1⟩
  have hi_inv : 0 < (((i.1 + 1 : ℕ) : ℝ))⁻¹ ∧ (((i.1 + 1 : ℕ) : ℝ))⁻¹ ≤ 1 :=
    ⟨inv_pos.mpr (by linarith), inv_le_one_of_one_le₀ hi1⟩
  split_ifs
  · rw [abs_le]; constructor <;> linarith
  · rw [sub_zero, abs_of_pos hn_inv.1]; exact hn_inv.2

/-- Exact first moment of `stepCoeff i k` under `σ`: `(1/n) - cdf σ i / (i + 1)`. -/
private theorem integral_stepCoeff {n : ℕ} (σ : PMF (Fin n)) (i : Fin (n - 1)) :
    ∫ k, stepCoeff i k ∂σ.toMeasure =
      (n : ℝ)⁻¹ - cdf σ ⟨i.1, by omega⟩ * (((i.1 + 1 : ℕ) : ℝ))⁻¹ := by
  rw [integral_fintype Integrable.of_finite]
  have hsmul : ∀ k : Fin n, σ.toMeasure.real {k} • stepCoeff i k = (σ k).toReal * stepCoeff i k :=
    fun k => by
      rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton k), smul_eq_mul]
  simp_rw [hsmul]
  unfold stepCoeff
  have hsum1 : ∑ k : Fin n, (σ k).toReal = 1 := sum_pmf_toReal_eq_one σ
  have hsub : ∑ k : Fin n, (σ k).toReal * ((n : ℝ)⁻¹ - if k.1 ≤ i.1 then (((i.1 + 1 : ℕ) : ℝ))⁻¹
      else 0) =
      (∑ k : Fin n, (σ k).toReal) * (n : ℝ)⁻¹ -
        (∑ k ∈ Finset.univ.filter (fun k : Fin n => k.1 ≤ i.1), (σ k).toReal) *
          (((i.1 + 1 : ℕ) : ℝ))⁻¹ := by
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> ring
  have hcdf_eq : cdf σ ⟨i.1, by omega⟩ =
      ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.1 ≤ i.1), (σ k).toReal :=
    cdf_eq_sum σ ⟨i.1, by omega⟩
  rw [hsub, hsum1, one_mul, hcdf_eq]

/-- Exact second moment of `stepCoeff i k` under `σ` when `cdf σ i = (i + 1) / n`. -/
private theorem integral_stepCoeff_sq_eq {n : ℕ} (σ : PMF (Fin n)) (i : Fin (n - 1))
    (hEq : cdf σ ⟨i.1, by omega⟩ = ((i.1 + 1 : ℕ) : ℝ) / (n : ℝ)) :
    ∫ k, stepCoeff i k ^ 2 ∂σ.toMeasure =
      ((n - (i.1 + 1) : ℕ) : ℝ) / ((n : ℝ) ^ 2 * ((i.1 + 1 : ℕ) : ℝ)) := by
  rw [integral_fintype Integrable.of_finite]
  have hsmul : ∀ k : Fin n, σ.toMeasure.real {k} • stepCoeff i k ^ 2 =
      (σ k).toReal * stepCoeff i k ^ 2 := fun k => by
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton k), smul_eq_mul]
  simp_rw [hsmul]
  have hsplit := (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin n)))
    (p := fun k : Fin n => k.1 ≤ i.1) (f := fun k => (σ k).toReal * stepCoeff i k ^ 2)).symm
  rw [hsplit]
  have hA : ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.1 ≤ i.1),
      (σ k).toReal * stepCoeff i k ^ 2 =
      cdf σ ⟨i.1, by omega⟩ * ((n : ℝ)⁻¹ - (((i.1 + 1 : ℕ) : ℝ))⁻¹) ^ 2 := by
    rw [cdf_eq_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hki : k.1 ≤ i.1 := (Finset.mem_filter.mp hk).2
    simp [stepCoeff, hki]
  have hB : ∑ k ∈ Finset.univ.filter (fun k : Fin n => ¬ k.1 ≤ i.1),
      (σ k).toReal * stepCoeff i k ^ 2 =
      (1 - cdf σ ⟨i.1, by omega⟩) * ((n : ℝ)⁻¹) ^ 2 := by
    have hcomp : ∑ k ∈ Finset.univ.filter (fun k : Fin n => ¬ k.1 ≤ i.1), (σ k).toReal =
        1 - cdf σ ⟨i.1, by omega⟩ := by
      have htot := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin n)))
        (p := fun k : Fin n => k.1 ≤ i.1) (f := fun k => (σ k).toReal)
      have hcdf_eq : cdf σ ⟨i.1, by omega⟩ =
          ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.1 ≤ i.1), (σ k).toReal :=
        cdf_eq_sum σ ⟨i.1, by omega⟩
      rw [sum_pmf_toReal_eq_one σ, ← hcdf_eq] at htot
      linarith
    rw [← hcomp, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hki : ¬ k.1 ≤ i.1 := (Finset.mem_filter.mp hk).2
    simp [stepCoeff, hki]
  rw [hA, hB, hEq]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by have := i.2; omega)
  have hi_pos : (0 : ℝ) < ((i.1 + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  rw [Nat.cast_sub (by have := i.2; omega : i.1 + 1 ≤ n)]
  field_simp [hn_pos.ne', hi_pos.ne']
  ring

/-- Splitting `ejpFinMeasure σ (s + 1)` into `(last step, prefix of length s)` is
measure-preserving. -/
private theorem measurePreserving_ejpFin_split {n : ℕ} (σ : PMF (Fin n)) (s : ℕ) :
    MeasurePreserving
      (fun u : Fin (s + 1) → Fin n × ℝ => (u (Fin.last s), fun r : Fin s => u r.castSucc))
      (ejpFinMeasure σ (s + 1)) ((σ.toMeasure.prod (expMeasure 1)).prod (ejpFinMeasure σ s)) := by
  have : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  have h := measurePreserving_piFinSuccAbove
    (fun _ : Fin (s + 1) => σ.toMeasure.prod (expMeasure 1)) (Fin.last s)
  have hfun : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (s + 1) => Fin n × ℝ) (Fin.last s) :
      (Fin (s + 1) → Fin n × ℝ) → (Fin n × ℝ) × (Fin s → Fin n × ℝ)) =
      fun u => (u (Fin.last s), fun r : Fin s => u r.castSucc) := by
    funext u
    apply Prod.ext
    · rfl
    · funext r
      simp [MeasurableEquiv.piFinSuccAbove_apply, Fin.init]
  rw [hfun] at h
  exact h

/-- Moments of `walkSumFin i s` when `cdf σ i = (i + 1) / n` (mean `0`, variance `2 v s`,
fourth moment `≤ 36 s^2`). -/
private theorem walkSumFin_moments_zero_drift {n : ℕ} (σ : PMF (Fin n)) (i : Fin (n - 1))
    (hEq : cdf σ ⟨i.1, by omega⟩ = ((i.1 + 1 : ℕ) : ℝ) / (n : ℝ)) :
    let v : ℝ := ((n - (i.1 + 1) : ℕ) : ℝ) / ((n : ℝ) ^ 2 * ((i.1 + 1 : ℕ) : ℝ))
    ∀ s : ℕ,
      (∀ m ≤ 4, Integrable (fun u => walkSumFin i s u ^ m) (ejpFinMeasure σ s)) ∧
      (∫ u, walkSumFin i s u ∂(ejpFinMeasure σ s) = 0) ∧
      (∫ u, walkSumFin i s u ^ 2 ∂(ejpFinMeasure σ s) = 2 * v * (s : ℝ)) ∧
      (∫ u, walkSumFin i s u ^ 4 ∂(ejpFinMeasure σ s) ≤ 36 * (s : ℝ) ^ 2) := by
  intro v
  have : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  let μ₁ := σ.toMeasure.prod (expMeasure 1)
  have : IsProbabilityMeasure μ₁ := by unfold μ₁; infer_instance
  have hv_le1 : v ≤ 1 := by
    have hle : ∫ k, stepCoeff i k ^ 2 ∂σ.toMeasure ≤ ∫ _k : Fin n, (1 : ℝ) ∂σ.toMeasure :=
      integral_mono Integrable.of_finite (integrable_const 1) fun k => by
        have habs := abs_stepCoeff_le_one i k
        rw [abs_le] at habs; nlinarith
    rw [integral_stepCoeff_sq_eq σ i hEq, integral_const, Measure.real, measure_univ,
      ENNReal.toReal_one, one_smul] at hle
    exact hle
  have hΔ1 : ∫ p, (stepCoeff i p.1 * p.2) ∂μ₁ = 0 := by
    dsimp only [μ₁]
    rw [integral_prod_mul (f := fun k => stepCoeff i k) (g := fun x => x),
      integral_stepCoeff, hEq]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by have := i.2; omega)
    have hi_pos : (0 : ℝ) < ((i.1 + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    have h0 : (n : ℝ)⁻¹ - ((i.1 + 1 : ℕ) : ℝ) / (n : ℝ) * (((i.1 + 1 : ℕ) : ℝ))⁻¹ = 0 := by
      field_simp [hn_pos.ne', hi_pos.ne']; ring
    rw [h0, zero_mul]
  have hΔ2 : ∫ p, (stepCoeff i p.1 * p.2) ^ 2 ∂μ₁ = 2 * v := by
    have hrew : (fun p : Fin n × ℝ => (stepCoeff i p.1 * p.2) ^ 2) =
        fun p => (stepCoeff i p.1 ^ 2) * (p.2 ^ 2) := by funext p; ring
    dsimp only [μ₁]
    rw [hrew, integral_prod_mul (f := fun k => stepCoeff i k ^ 2) (g := fun x => x ^ 2),
      integral_stepCoeff_sq_eq σ i hEq,
      TauCeti.Probability.integral_sq_expMeasure zero_lt_one]
    dsimp only [v]
    norm_num; ring
  have hΔ4 : ∫ p, (stepCoeff i p.1 * p.2) ^ 4 ∂μ₁ ≤ 24 := by
    have hrew : (fun p : Fin n × ℝ => (stepCoeff i p.1 * p.2) ^ 4) =
        fun p => (stepCoeff i p.1 ^ 4) * (p.2 ^ 4) := by funext p; ring
    dsimp only [μ₁]
    rw [hrew, integral_prod_mul (f := fun k => stepCoeff i k ^ 4) (g := fun x => x ^ 4),
      TauCeti.Probability.integral_pow_expMeasure zero_lt_one 4]
    have hfac : (Nat.factorial 4 : ℝ) / (1 : ℝ) ^ 4 = 24 := by norm_num [Nat.factorial]
    rw [hfac]
    have hle1 : ∫ k, stepCoeff i k ^ 4 ∂σ.toMeasure ≤ 1 := by
      have h := integral_mono (μ := σ.toMeasure)
        (Integrable.of_finite (f := fun k : Fin n => stepCoeff i k ^ 4))
        (integrable_const (1 : ℝ)) fun k => by
          have habs := abs_stepCoeff_le_one i k
          rw [abs_le] at habs
          have hsq : stepCoeff i k ^ 2 ≤ 1 := by nlinarith
          nlinarith [sq_nonneg (stepCoeff i k)]
      simpa [Measure.real, measure_univ] using h
    linarith
  intro s
  induction s with
  | zero =>
    have : IsProbabilityMeasure (ejpFinMeasure σ 0) := isProbabilityMeasure_ejpFinMeasure σ 0
    have h0 : ∀ u : Fin 0 → Fin n × ℝ, walkSumFin i 0 u = 0 := fun u => by simp [walkSumFin]
    refine ⟨fun m _ => ?_, ?_, ?_, ?_⟩
    · simp_rw [h0]; exact integrable_const _
    · simp_rw [h0]; exact integral_zero _ _
    · simp_rw [h0]; norm_num
    · simp_rw [h0]; norm_num
  | succ s ih =>
    have : IsProbabilityMeasure (ejpFinMeasure σ s) := isProbabilityMeasure_ejpFinMeasure σ s
    have : IsProbabilityMeasure (ejpFinMeasure σ (s + 1)) :=
      isProbabilityMeasure_ejpFinMeasure σ (s + 1)
    obtain ⟨ih_int, ih1, ih2, ih4⟩ := ih
    have hmp := measurePreserving_ejpFin_split σ s
    have hwalk : ∀ u : Fin (s + 1) → Fin n × ℝ,
        walkSumFin i (s + 1) u =
          walkSumFin i s (fun r => u r.castSucc) +
            stepCoeff i (u (Fin.last s)).1 * (u (Fin.last s)).2 := fun u => by
      unfold walkSumFin; exact Fin.sum_univ_castSucc _
    -- Integrability on `μ₁ × ejpFinMeasure σ s` of `(Δ ^ a) * (S ^ b)` for `a + b ≤ 4`
    have hint_prod : ∀ a b : ℕ, b ≤ 4 →
        Integrable (fun q : (Fin n × ℝ) × (Fin s → Fin n × ℝ) =>
          (stepCoeff i q.1.1 * q.1.2) ^ a * walkSumFin i s q.2 ^ b)
          (μ₁.prod (ejpFinMeasure σ s)) := fun a b hb =>
      (integrable_step_pow σ i a).mul_prod (ih_int b hb)
    have hprod_int : ∀ a b : ℕ, b ≤ 4 →
        ∫ q : (Fin n × ℝ) × (Fin s → Fin n × ℝ),
          (stepCoeff i q.1.1 * q.1.2) ^ a * walkSumFin i s q.2 ^ b
          ∂(μ₁.prod (ejpFinMeasure σ s)) =
        (∫ p, (stepCoeff i p.1 * p.2) ^ a ∂μ₁) *
          (∫ w, walkSumFin i s w ^ b ∂(ejpFinMeasure σ s)) := fun a b _ =>
      integral_prod_mul (f := fun p : Fin n × ℝ => (stepCoeff i p.1 * p.2) ^ a)
        (g := fun w => walkSumFin i s w ^ b)
    have hstep_int_poly : ∀ m ≤ 4,
        Integrable (fun q : (Fin n × ℝ) × (Fin s → Fin n × ℝ) =>
          (walkSumFin i s q.2 + stepCoeff i q.1.1 * q.1.2) ^ m)
          (μ₁.prod (ejpFinMeasure σ s)) := by
      intro m hm
      have hbin : ∀ q : (Fin n × ℝ) × (Fin s → Fin n × ℝ),
          (walkSumFin i s q.2 + stepCoeff i q.1.1 * q.1.2) ^ m =
            ∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ℝ) *
              ((stepCoeff i q.1.1 * q.1.2) ^ (m - k) * walkSumFin i s q.2 ^ k) := fun q => by
        rw [add_pow]
        refine Finset.sum_congr rfl fun k _ => by ring
      simp_rw [hbin]
      refine integrable_finsetSum _ fun k hk => ?_
      have hkm : k ≤ 4 := by have := Finset.mem_range.mp hk; omega
      exact (hint_prod (m - k) k hkm).const_mul _
    have hint_succ : ∀ m ≤ 4,
        Integrable (fun u => walkSumFin i (s + 1) u ^ m) (ejpFinMeasure σ (s + 1)) := by
      intro m hm
      simp_rw [hwalk]
      exact integrable_comp_measurePreserving hmp (hstep_int_poly m hm)
    refine ⟨hint_succ, ?_, ?_, ?_⟩
    · -- First moment = 0
      simp_rw [hwalk]
      have h1a : AEStronglyMeasurable
          (fun q : (Fin n × ℝ) × (Fin s → Fin n × ℝ) =>
            walkSumFin i s q.2 + stepCoeff i q.1.1 * q.1.2)
          (μ₁.prod (ejpFinMeasure σ s)) := by
        simpa [pow_one] using (hstep_int_poly 1 (by omega)).aestronglyMeasurable
      have htr := integral_comp_measurePreserving hmp h1a
      change ∫ u, (fun q : (Fin n × ℝ) × (Fin s → Fin n × ℝ) =>
          walkSumFin i s q.2 + stepCoeff i q.1.1 * q.1.2)
        (u (Fin.last s), fun r => u r.castSucc) ∂(ejpFinMeasure σ (s + 1)) = 0
      rw [htr]
      have ha : Integrable (fun q : (Fin n × ℝ) × (Fin s → Fin n × ℝ) => walkSumFin i s q.2)
          (μ₁.prod (ejpFinMeasure σ s)) := by
        simpa using hint_prod 0 1 (by omega)
      have hb : Integrable (fun q : (Fin n × ℝ) × (Fin s → Fin n × ℝ) =>
          stepCoeff i q.1.1 * q.1.2) (μ₁.prod (ejpFinMeasure σ s)) := by
        simpa using hint_prod 1 0 (by omega)
      rw [integral_add ha hb]
      have h1 : ∫ q : (Fin n × ℝ) × (Fin s → Fin n × ℝ), walkSumFin i s q.2
          ∂(μ₁.prod (ejpFinMeasure σ s)) = 0 := by
        have := hprod_int 0 1 (by omega)
        simp only [pow_zero, pow_one, one_mul, ih1, mul_zero] at this
        exact this
      have h2 : ∫ q : (Fin n × ℝ) × (Fin s → Fin n × ℝ), stepCoeff i q.1.1 * q.1.2
          ∂(μ₁.prod (ejpFinMeasure σ s)) = 0 := by
        have := hprod_int 1 0 (by omega)
        simp only [pow_zero, pow_one, mul_one, hΔ1, zero_mul] at this
        exact this
      rw [h1, h2, add_zero]
    · -- Second moment = 2 * v * (s + 1)
      simp_rw [hwalk]
      have htr := integral_comp_measurePreserving hmp
        (hstep_int_poly 2 (by omega)).aestronglyMeasurable
      change ∫ u, (fun q : (Fin n × ℝ) × (Fin s → Fin n × ℝ) =>
          (walkSumFin i s q.2 + stepCoeff i q.1.1 * q.1.2) ^ 2)
        (u (Fin.last s), fun r => u r.castSucc) ∂(ejpFinMeasure σ (s + 1)) = _
      rw [htr]
      have hexp : ∀ q : (Fin n × ℝ) × (Fin s → Fin n × ℝ),
          (walkSumFin i s q.2 + stepCoeff i q.1.1 * q.1.2) ^ 2 =
            (stepCoeff i q.1.1 * q.1.2) ^ 0 * walkSumFin i s q.2 ^ 2 +
            2 * ((stepCoeff i q.1.1 * q.1.2) ^ 1 * walkSumFin i s q.2 ^ 1) +
            (stepCoeff i q.1.1 * q.1.2) ^ 2 * walkSumFin i s q.2 ^ 0 := fun q => by ring
      simp_rw [hexp]
      have i02 := hint_prod 0 2 (by omega)
      have i11 := (hint_prod 1 1 (by omega)).const_mul 2
      have i20 := hint_prod 2 0 (by omega)
      have i02_11 : Integrable (fun q : (Fin n × ℝ) × (Fin s → Fin n × ℝ) =>
          (stepCoeff i q.1.1 * q.1.2) ^ 0 * walkSumFin i s q.2 ^ 2 +
          2 * ((stepCoeff i q.1.1 * q.1.2) ^ 1 * walkSumFin i s q.2 ^ 1))
          (μ₁.prod (ejpFinMeasure σ s)) := i02.add i11
      change ∫ y, _ ∂(μ₁.prod (ejpFinMeasure σ s)) = _
      rw [integral_add i02_11 i20, integral_add i02 i11,
        integral_const_mul, hprod_int 0 2 (by omega), hprod_int 1 1 (by omega),
        hprod_int 2 0 (by omega)]
      simp only [pow_zero, pow_one, integral_const, Measure.real, measure_univ, ENNReal.toReal_one,
        one_smul, ih1, ih2, hΔ1, hΔ2]
      push_cast; ring
    · -- Fourth moment ≤ 36 * (s + 1)^2
      simp_rw [hwalk]
      have htr := integral_comp_measurePreserving hmp
        (hstep_int_poly 4 (by omega)).aestronglyMeasurable
      change ∫ u, (fun q : (Fin n × ℝ) × (Fin s → Fin n × ℝ) =>
          (walkSumFin i s q.2 + stepCoeff i q.1.1 * q.1.2) ^ 4)
        (u (Fin.last s), fun r => u r.castSucc) ∂(ejpFinMeasure σ (s + 1)) ≤ _
      rw [htr]
      have hexp : ∀ q : (Fin n × ℝ) × (Fin s → Fin n × ℝ),
          (walkSumFin i s q.2 + stepCoeff i q.1.1 * q.1.2) ^ 4 =
            (stepCoeff i q.1.1 * q.1.2) ^ 0 * walkSumFin i s q.2 ^ 4 +
            4 * ((stepCoeff i q.1.1 * q.1.2) ^ 1 * walkSumFin i s q.2 ^ 3) +
            6 * ((stepCoeff i q.1.1 * q.1.2) ^ 2 * walkSumFin i s q.2 ^ 2) +
            4 * ((stepCoeff i q.1.1 * q.1.2) ^ 3 * walkSumFin i s q.2 ^ 1) +
            (stepCoeff i q.1.1 * q.1.2) ^ 4 * walkSumFin i s q.2 ^ 0 := fun q => by ring
      simp_rw [hexp]
      have i04 := hint_prod 0 4 (by omega)
      have i13 := (hint_prod 1 3 (by omega)).const_mul 4
      have i22 := (hint_prod 2 2 (by omega)).const_mul 6
      have i31 := (hint_prod 3 1 (by omega)).const_mul 4
      have i40 := hint_prod 4 0 (by omega)
      have s1 : Integrable (fun q : (Fin n × ℝ) × (Fin s → Fin n × ℝ) =>
          (stepCoeff i q.1.1 * q.1.2) ^ 0 * walkSumFin i s q.2 ^ 4 +
          4 * ((stepCoeff i q.1.1 * q.1.2) ^ 1 * walkSumFin i s q.2 ^ 3))
          (μ₁.prod (ejpFinMeasure σ s)) := i04.add i13
      have s2 : Integrable (fun q : (Fin n × ℝ) × (Fin s → Fin n × ℝ) =>
          (stepCoeff i q.1.1 * q.1.2) ^ 0 * walkSumFin i s q.2 ^ 4 +
          4 * ((stepCoeff i q.1.1 * q.1.2) ^ 1 * walkSumFin i s q.2 ^ 3) +
          6 * ((stepCoeff i q.1.1 * q.1.2) ^ 2 * walkSumFin i s q.2 ^ 2))
          (μ₁.prod (ejpFinMeasure σ s)) := s1.add i22
      have s3 : Integrable (fun q : (Fin n × ℝ) × (Fin s → Fin n × ℝ) =>
          (stepCoeff i q.1.1 * q.1.2) ^ 0 * walkSumFin i s q.2 ^ 4 +
          4 * ((stepCoeff i q.1.1 * q.1.2) ^ 1 * walkSumFin i s q.2 ^ 3) +
          6 * ((stepCoeff i q.1.1 * q.1.2) ^ 2 * walkSumFin i s q.2 ^ 2) +
          4 * ((stepCoeff i q.1.1 * q.1.2) ^ 3 * walkSumFin i s q.2 ^ 1))
          (μ₁.prod (ejpFinMeasure σ s)) := s2.add i31
      change ∫ y, _ ∂(μ₁.prod (ejpFinMeasure σ s)) ≤ _
      rw [integral_add s3 i40, integral_add s2 i31, integral_add s1 i22, integral_add i04 i13,
        integral_const_mul, integral_const_mul, integral_const_mul,
        hprod_int 0 4 (by omega), hprod_int 1 3 (by omega), hprod_int 2 2 (by omega),
        hprod_int 3 1 (by omega), hprod_int 4 0 (by omega)]
      simp only [pow_zero, pow_one, integral_const, Measure.real, measure_univ, ENNReal.toReal_one,
        one_smul, ih1, ih2, hΔ1, hΔ2, zero_mul, mul_zero, add_zero, one_mul, mul_one]
      have hv_nn : 0 ≤ v := by dsimp only [v]; positivity
      have hv_sq : v ^ 2 ≤ 1 := by nlinarith
      have hs_nn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
      push_cast
      nlinarith

/-- **Lemma `lem:non-convergence`** (`main.tex`, lines 752–771):
If `σ` violates `(☆)`, then for any monotone initial configuration `t₀ : Fin n → ℝ`,
the expected spread `𝔼[t_n^{(s)} - t_1^{(s)}]` of the Exponential-Jump Process diverges to `+∞`
as `s → ∞`. -/
theorem lem_non_convergence {n : ℕ} (σ : PMF (Fin n)) (hviol : ¬ SatisfiesStar σ)
    (t₀ : Fin n → ℝ) (ht₀ : Monotone t₀) :
    Tendsto
      (fun s : ℕ =>
        ∫ ω, (ejpPosSeq t₀ ω s ⟨n - 1, Nat.sub_lt (pos_of_pmf_fin σ) Nat.zero_lt_one⟩ -
            ejpPosSeq t₀ ω s ⟨0, pos_of_pmf_fin σ⟩)
          ∂(ejpTrajMeasure σ))
      atTop atTop := by
  have hn : 0 < n := pos_of_pmf_fin σ
  have : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  -- Extract an index `i : Fin (n - 1)` violating `(☆)`
  rw [satisfiesStar_iff] at hviol
  push Not at hviol
  obtain ⟨i, hi_le⟩ := hviol
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hi_pos : (0 : ℝ) < ((i.1 + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  -- Rewrite each step's integral over the finite prefix `ejpFinMeasure σ s`
  have hmeas_spread : ∀ s : ℕ,
      Measurable (fun u => ejpPosFin t₀ s u ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ -
        ejpPosFin t₀ s u ⟨0, hn⟩) := fun s =>
    ((measurable_pi_apply _).comp (measurable_ejpPosFin t₀ s)).sub
      ((measurable_pi_apply _).comp (measurable_ejpPosFin t₀ s))
  have hrew : ∀ s : ℕ,
      (∫ ω, (ejpPosSeq t₀ ω s ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ -
          ejpPosSeq t₀ ω s ⟨0, hn⟩) ∂(ejpTrajMeasure σ)) =
        ∫ u, (ejpPosFin t₀ s u ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ -
          ejpPosFin t₀ s u ⟨0, hn⟩) ∂(ejpFinMeasure σ s) := fun s => by
    have hmp := measurePreserving_prefixProj σ s
    simp_rw [ejpPosSeq_eq_ejpPosFin t₀ _ s]
    exact integral_comp_measurePreserving hmp (hmeas_spread s).aestronglyMeasurable
  simp_rw [hrew]
  -- Integrability of the spread under `ejpFinMeasure σ s`
  have hint_spread : ∀ s : ℕ,
      Integrable (fun u => ejpPosFin t₀ s u ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ -
        ejpPosFin t₀ s u ⟨0, hn⟩) (ejpFinMeasure σ s) := by
    intro s
    have : IsProbabilityMeasure (ejpFinMeasure σ s) := isProbabilityMeasure_ejpFinMeasure σ s
    have hdom_int : Integrable (fun u : Fin s → Fin n × ℝ =>
        (t₀ ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ - t₀ ⟨0, hn⟩) +
          2 * ∑ r : Fin s, |(u r).2|) (ejpFinMeasure σ s) := by
      refine (integrable_const _).add ((integrable_finsetSum _ fun r _ => ?_).const_mul 2)
      have heval : MeasurePreserving (Function.eval r) (ejpFinMeasure σ s)
          (σ.toMeasure.prod (expMeasure 1)) := measurePreserving_eval _ r
      have habs : Integrable (fun p : Fin n × ℝ => |p.2|) (σ.toMeasure.prod (expMeasure 1)) := by
        have h1 : Integrable (fun x : ℝ => |x|) (expMeasure 1) :=
          (TauCeti.Probability.integrable_pow_expMeasure zero_lt_one 1).norm.congr
            (ae_of_all _ fun x => by simp)
        simpa using (integrable_const (1 : ℝ) (μ := σ.toMeasure)).mul_prod h1
      exact integrable_comp_measurePreserving heval habs
    refine hdom_int.mono' (hmeas_spread s).aestronglyMeasurable (ae_of_all _ fun u => ?_)
    have hb := spread_ejpPosFin_le hn ht₀ s u
    rw [Real.norm_of_nonneg hb.1]
    exact hb.2
  -- Integrability of `walkSumFin i s` under `ejpFinMeasure σ s`
  have hint_step1 : Integrable (fun p : Fin n × ℝ => stepCoeff i p.1 * p.2)
      (σ.toMeasure.prod (expMeasure 1)) := by
    simpa [pow_one] using integrable_step_pow σ i 1
  have hint_walk : ∀ s : ℕ, Integrable (walkSumFin i s) (ejpFinMeasure σ s) := fun s => by
    unfold walkSumFin
    refine integrable_finsetSum _ fun r _ => ?_
    have heval : MeasurePreserving (Function.eval r) (ejpFinMeasure σ s)
        (σ.toMeasure.prod (expMeasure 1)) := measurePreserving_eval _ r
    exact integrable_comp_measurePreserving heval hint_step1
  -- Split into strict violation `cdf < (i+1)/n` vs equality `cdf = (i+1)/n`
  rcases lt_or_eq_of_le hi_le with hlt | heq
  · -- Case 1: strict positive drift `δ = 1/n - cdf / (i + 1) > 0`
    let δ : ℝ := (n : ℝ)⁻¹ - cdf σ ⟨i.1, by omega⟩ * (((i.1 + 1 : ℕ) : ℝ))⁻¹
    have hδ_pos : 0 < δ := by
      dsimp only [δ]
      have h1 : cdf σ ⟨i.1, by omega⟩ * (((i.1 + 1 : ℕ) : ℝ))⁻¹ < (n : ℝ)⁻¹ := by
        rw [← div_eq_mul_inv, div_lt_iff₀ hi_pos]
        rw [lt_div_iff₀ hn_pos] at hlt
        calc cdf σ ⟨i.1, by omega⟩ < ((i.1 + 1 : ℕ) : ℝ) / (n : ℝ) := by
                rw [lt_div_iff₀ hn_pos]; linarith
          _ = (n : ℝ)⁻¹ * ((i.1 + 1 : ℕ) : ℝ) := by rw [div_eq_mul_inv, mul_comm]
      linarith
    have hwalk_mean : ∀ s : ℕ, ∫ u, walkSumFin i s u ∂(ejpFinMeasure σ s) = (s : ℝ) * δ := by
      intro s
      unfold walkSumFin
      have hterm : ∀ r : Fin s,
          Integrable (fun u : Fin s → Fin n × ℝ => stepCoeff i (u r).1 * (u r).2)
            (ejpFinMeasure σ s) := fun r => by
        have heval : MeasurePreserving (Function.eval r) (ejpFinMeasure σ s)
            (σ.toMeasure.prod (expMeasure 1)) := measurePreserving_eval _ r
        exact integrable_comp_measurePreserving heval hint_step1
      rw [integral_finsetSum _ fun r _ => hterm r]
      have hcoord : ∀ r : Fin s,
          ∫ u, stepCoeff i (u r).1 * (u r).2 ∂(ejpFinMeasure σ s) = δ := fun r => by
        have heval : MeasurePreserving (Function.eval r) (ejpFinMeasure σ s)
            (σ.toMeasure.prod (expMeasure 1)) := measurePreserving_eval _ r
        rw [integral_comp_measurePreserving heval hint_step1.aestronglyMeasurable,
          integral_prod_mul (f := fun k => stepCoeff i k) (g := fun x => x), integral_stepCoeff,
          TauCeti.Probability.integral_id_expMeasure zero_lt_one, inv_one, mul_one]
      simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hlow : ∀ s : ℕ, meanGap i t₀ + (s : ℝ) * δ ≤
        ∫ u, (ejpPosFin t₀ s u ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ -
          ejpPosFin t₀ s u ⟨0, hn⟩) ∂(ejpFinMeasure σ s) := by
      intro s
      have : IsProbabilityMeasure (ejpFinMeasure σ s) := isProbabilityMeasure_ejpFinMeasure σ s
      have hpt : ∀ u : Fin s → Fin n × ℝ,
          meanGap i t₀ + walkSumFin i s u ≤
            ejpPosFin t₀ s u ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ -
              ejpPosFin t₀ s u ⟨0, hn⟩ := fun u =>
        (meanGap_ejpPosFin_ge i t₀ s u).trans
          (meanGap_bounds i (monotone_ejpPosFin ht₀ s u)).2
      have hint := integral_mono ((integrable_const _).add (hint_walk s)) (hint_spread s) hpt
      simp only [Pi.add_apply] at hint
      rw [integral_add (integrable_const _) (hint_walk s), integral_const, Measure.real,
        measure_univ, ENNReal.toReal_one, one_smul, hwalk_mean s] at hint
      exact hint
    have htend : Tendsto (fun s : ℕ => meanGap i t₀ + (s : ℝ) * δ) atTop atTop :=
      tendsto_atTop_add_const_left atTop (meanGap i t₀)
        (tendsto_natCast_atTop_atTop.atTop_mul_const hδ_pos)
    exact tendsto_atTop_mono hlow htend
  · -- Case 2: zero drift `cdf σ i = (i + 1) / n`, reflected-walk `Ω(√s)` lower bound
    let v : ℝ := ((n - (i.1 + 1) : ℕ) : ℝ) / ((n : ℝ) ^ 2 * ((i.1 + 1 : ℕ) : ℝ))
    have hv_pos : 0 < v := by
      dsimp only [v]
      have hsub_pos : (0 : ℝ) < ((n - (i.1 + 1) : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      positivity
    have hmom := walkSumFin_moments_zero_drift σ i heq
    -- Lower bound `𝔼[spread_s] ≥ (3/4) * v * √(v / 12) * √s` for every `s ≥ 1`
    let C : ℝ := (3 / 4 : ℝ) * v * Real.sqrt (v / 12)
    have hC_pos : 0 < C := by dsimp only [C]; positivity
    have hlow : ∀ s : ℕ, 1 ≤ s → C * Real.sqrt (s : ℝ) ≤
        ∫ u, (ejpPosFin t₀ s u ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ -
          ejpPosFin t₀ s u ⟨0, hn⟩) ∂(ejpFinMeasure σ s) := by
      intro s hs1
      obtain ⟨hint_m, h1, h2, h4⟩ := hmom s
      have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs1
      have hD0_nn : 0 ≤ meanGap i t₀ := (meanGap_bounds i ht₀).1
      -- Step A: pointwise `max 0 (walkSumFin i s u) ≤ spread_s(u)`
      have hpt_max : ∀ u : Fin s → Fin n × ℝ,
          max 0 (walkSumFin i s u) ≤
            ejpPosFin t₀ s u ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ -
              ejpPosFin t₀ s u ⟨0, hn⟩ := fun u => by
        have hbd := meanGap_bounds i (monotone_ejpPosFin ht₀ s u)
        have hge := meanGap_ejpPosFin_ge i t₀ s u
        exact max_le (hbd.1.trans hbd.2) (by linarith)
      have hint_abs : Integrable (fun u => |walkSumFin i s u|) (ejpFinMeasure σ s) :=
        (hint_walk s).norm.congr (ae_of_all _ fun _ => rfl)
      have hint_max : Integrable (fun u => max 0 (walkSumFin i s u)) (ejpFinMeasure σ s) := by
        have hrew_max : (fun u => max 0 (walkSumFin i s u)) =
            fun u => (1 / 2 : ℝ) * (|walkSumFin i s u| + walkSumFin i s u) := by
          funext u
          rcases le_total 0 (walkSumFin i s u) with h | h
          · rw [max_eq_right h, abs_of_nonneg h]; ring
          · rw [max_eq_left h, abs_of_nonpos h]; ring
        rw [hrew_max]
        exact (hint_abs.add (hint_walk s)).const_mul _
      have hmax_eq : ∫ u, max 0 (walkSumFin i s u) ∂(ejpFinMeasure σ s) =
          (1 / 2 : ℝ) * ∫ u, |walkSumFin i s u| ∂(ejpFinMeasure σ s) := by
        have hrew_max : (fun u => max 0 (walkSumFin i s u)) =
            fun u => (1 / 2 : ℝ) * (|walkSumFin i s u| + walkSumFin i s u) := by
          funext u
          rcases le_total 0 (walkSumFin i s u) with h | h
          · rw [max_eq_right h, abs_of_nonneg h]; ring
          · rw [max_eq_left h, abs_of_nonpos h]; ring
        rw [hrew_max, integral_const_mul, integral_add hint_abs (hint_walk s), h1, add_zero]
      -- Step B: polynomial inequality `3 c^2 y^2 - y^4 ≤ 2 c^3 y` for `y = |S_s| ≥ 0`
      let c : ℝ := Real.sqrt (12 * (s : ℝ) / v)
      have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
      have hc_sq : c ^ 2 = 12 * (s : ℝ) / v := Real.sq_sqrt (by positivity)
      have hpoly : ∀ u : Fin s → Fin n × ℝ,
          3 * c ^ 2 * walkSumFin i s u ^ 2 - walkSumFin i s u ^ 4 ≤
            2 * c ^ 3 * |walkSumFin i s u| := fun u => by
        set y := |walkSumFin i s u|
        have hy_nn : 0 ≤ y := abs_nonneg _
        have hy2 : walkSumFin i s u ^ 2 = y ^ 2 := (sq_abs _).symm
        have hy4 : walkSumFin i s u ^ 4 = y ^ 4 := by
          calc walkSumFin i s u ^ 4 = (walkSumFin i s u ^ 2) ^ 2 := by ring
            _ = (y ^ 2) ^ 2 := by rw [hy2]
            _ = y ^ 4 := by ring
        rw [hy2, hy4]
        have hfac : 0 ≤ (y - c) ^ 2 * (y ^ 2 + 2 * c * y) :=
          mul_nonneg (sq_nonneg _) (by nlinarith)
        nlinarith
      have hpoly_int := integral_mono
        (((hint_m 2 (by omega)).const_mul (3 * c ^ 2)).sub (hint_m 4 (by omega)))
        (hint_abs.const_mul (2 * c ^ 3)) hpoly
      simp only [Pi.sub_apply] at hpoly_int
      rw [integral_sub ((hint_m 2 (by omega)).const_mul _) (hint_m 4 (by omega)),
        integral_const_mul, integral_const_mul, h2] at hpoly_int
      have hnum : 36 * (s : ℝ) ^ 2 ≤ 2 * c ^ 3 * ∫ u, |walkSumFin i s u| ∂(ejpFinMeasure σ s) := by
        have h3c2 : 3 * c ^ 2 * (2 * v * (s : ℝ)) = 72 * (s : ℝ) ^ 2 := by
          rw [hc_sq]; field_simp [hv_pos.ne']; ring
        linarith
      have habs_ge : 2 * C * Real.sqrt (s : ℝ) ≤
          ∫ u, |walkSumFin i s u| ∂(ejpFinMeasure σ s) := by
        have hc3_pos : 0 < 2 * c ^ 3 := by positivity
        rw [← mul_le_mul_iff_right₀ hc3_pos]
        have heq_lhs : 2 * C * Real.sqrt (s : ℝ) * (2 * c ^ 3) = 36 * (s : ℝ) ^ 2 := by
          have hc3 : c ^ 3 = (12 * (s : ℝ) / v) * c := by
            calc c ^ 3 = c ^ 2 * c := by ring
              _ = (12 * (s : ℝ) / v) * c := by rw [hc_sq]
          have hsq_prod : Real.sqrt (v / 12) * Real.sqrt (s : ℝ) * c = (s : ℝ) := by
            dsimp only [c]
            rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
            have hinner : v / 12 * (s : ℝ) * (12 * (s : ℝ) / v) = (s : ℝ) ^ 2 := by
              field_simp [hv_pos.ne']
            rw [hinner, Real.sqrt_sq hs_pos.le]
          dsimp only [C]
          rw [hc3]
          calc 2 * (3 / 4 * v * Real.sqrt (v / 12)) * Real.sqrt (s : ℝ) *
                (2 * (12 * (s : ℝ) / v * c))
              = 36 * (s : ℝ) * (Real.sqrt (v / 12) * Real.sqrt (s : ℝ) * c) := by
                field_simp [hv_pos.ne']; ring
            _ = 36 * (s : ℝ) * (s : ℝ) := by rw [hsq_prod]
            _ = 36 * (s : ℝ) ^ 2 := by ring
        linarith [heq_lhs]
      have hmono_int := integral_mono hint_max (hint_spread s) hpt_max
      rw [hmax_eq] at hmono_int
      linarith
    have hsqrt_tend : Tendsto (fun s : ℕ => C * Real.sqrt (s : ℝ)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop hC_pos
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    exact tendsto_atTop_mono' atTop (Filter.eventually_atTop.mpr ⟨1, hlow⟩) hsqrt_tend

/-! ### Section 5.4: Logistic Limit of the 2-MultiQueue EJP (`cor:logistic`) -/

/-- Expected stationary position of ball `⌈x * n⌉₊` relative to the middle ball `⌈n / 2⌉₊` in
the `2`-MultiQueue `(EJP)` (`main.tex`, lines 778–781). -/
def ejpRelPos (n : ℕ) (x : ℝ) : ℝ :=
  if h : 0 < n ∧ 0 < x ∧ x < 1 then
    have : NeZero n := ⟨by omega⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr h.1
    have hx1 : 1 ≤ ⌈x * (n : ℝ)⌉₊ := Nat.one_le_iff_ne_zero.mpr
      (Nat.ceil_pos.mpr (mul_pos h.2.1 hn_pos)).ne'
    have hxn : ⌈x * (n : ℝ)⌉₊ ≤ n := Nat.ceil_le.mpr (by nlinarith)
    have hm1 : 1 ≤ ⌈(n : ℝ) / 2⌉₊ := Nat.one_le_iff_ne_zero.mpr
      (Nat.ceil_pos.mpr (div_pos hn_pos two_pos)).ne'
    have hmn : ⌈(n : ℝ) / 2⌉₊ ≤ n := Nat.ceil_le.mpr (by linarith)
    ∫ d, (ejpPositionsOfGaps d ⟨⌈x * (n : ℝ)⌉₊ - 1, by omega⟩ -
      ejpPositionsOfGaps d ⟨⌈(n : ℝ) / 2⌉₊ - 1, by omega⟩)
      ∂(ejpStationaryMeasure (bestOfCPMF n 2 (by norm_num)))
  else 0

/-- Quantile inverse `g_n^{-1}(t) = inf {x ∈ (0, 1) | g_n(x) ≥ t}` (`main.tex`, lines 779–789). -/
def ejpRelPosInv (n : ℕ) (t : ℝ) : ℝ :=
  sInf {x : ℝ | x ∈ Set.Ioo (0 : ℝ) 1 ∧ t ≤ ejpRelPos n x}

/-- Exact closed form for `ejpRate` in the `2`-MultiQueue:
`λ_j = (j + 1) * (n - (j + 1)) / n`. -/
private theorem ejpRate_two_eq (n : ℕ) [NeZero n] (j : Fin (n - 1)) :
    ejpRate (bestOfCPMF n 2 (by norm_num)) j =
      (((j.1 + 1 : ℕ) : ℝ) * ((n - (j.1 + 1) : ℕ) : ℝ)) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hcdf := (lem_best_of_c_satisfies_star n 2 (by norm_num)).1 ⟨j.1, by omega⟩
  have hfl : ⌊(2 : ℝ)⌋₊ = 2 := by norm_num
  rw [ejpRate_eq, hcdf, hfl, Nat.cast_ofNat, Nat.cast_sub (by omega : j.1 + 1 ≤ n)]
  dsimp only
  field_simp [hn_pos.ne']
  ring

/-- Harmonic closed form for `ejpRelPos n x` (`n ≥ 1`, `x ∈ (0, 1)`). -/
private theorem ejpRelPos_eq_harmonic {n : ℕ} (hn : 0 < n) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    ejpRelPos n x =
      ((harmonic (⌈x * (n : ℝ)⌉₊ - 1) : ℝ) - (harmonic (n - ⌈x * (n : ℝ)⌉₊) : ℝ)) -
      ((harmonic (⌈(n : ℝ) / 2⌉₊ - 1) : ℝ) - (harmonic (n - ⌈(n : ℝ) / 2⌉₊) : ℝ)) := by
  have : NeZero n := ⟨by omega⟩
  have hcond : 0 < n ∧ 0 < x ∧ x < 1 := ⟨hn, hx0, hx1⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hkx1 : 1 ≤ ⌈x * (n : ℝ)⌉₊ := Nat.one_le_iff_ne_zero.mpr
    (Nat.ceil_pos.mpr (mul_pos hx0 hn_pos)).ne'
  have hkxn : ⌈x * (n : ℝ)⌉₊ ≤ n := Nat.ceil_le.mpr (by nlinarith)
  have hkm1 : 1 ≤ ⌈(n : ℝ) / 2⌉₊ := Nat.one_le_iff_ne_zero.mpr
    (Nat.ceil_pos.mpr (div_pos hn_pos two_pos)).ne'
  have hkmn : ⌈(n : ℝ) / 2⌉₊ ≤ n := Nat.ceil_le.mpr (by linarith)
  let σ := bestOfCPMF n 2 (by norm_num)
  have hstar : SatisfiesStar σ := (lem_best_of_c_satisfies_star n 2 (by norm_num)).2
  have : ∀ j : Fin (n - 1), IsProbabilityMeasure (expMeasure (ejpRate σ j)) := fun j =>
    isProbabilityMeasure_expMeasure (ejpRate_pos hstar j)
  -- Expected value of each gap `d_j` is `(ejpRate σ j)⁻¹`
  have hint_gap : ∀ j : Fin (n - 1),
      Integrable (fun d : EJPState n => d j) (ejpStationaryMeasure σ) ∧
      ∫ d, d j ∂(ejpStationaryMeasure σ) = (ejpRate σ j)⁻¹ := by
    intro j
    have heval : MeasurePreserving (Function.eval j) (ejpStationaryMeasure σ)
        (expMeasure (ejpRate σ j)) := by
      rw [ejpStationaryMeasure_eq]
      exact measurePreserving_eval _ j
    have hid_int : Integrable (fun y : ℝ => y) (expMeasure (ejpRate σ j)) := by
      simpa using TauCeti.Probability.integrable_pow_expMeasure (ejpRate_pos hstar j) 1
    exact ⟨integrable_comp_measurePreserving heval hid_int, by
      rw [integral_comp_measurePreserving heval hid_int.aestronglyMeasurable,
        TauCeti.Probability.integral_id_expMeasure (ejpRate_pos hstar j)]⟩
  -- Expected position of ball `k` (`1 ≤ k ≤ n`)
  have hpos_exp : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n),
      Integrable (fun d : EJPState n => ejpPositionsOfGaps d ⟨k - 1, by omega⟩)
        (ejpStationaryMeasure σ) ∧
      ∫ d, ejpPositionsOfGaps d ⟨k - 1, by omega⟩ ∂(ejpStationaryMeasure σ) =
        (harmonic (k - 1) : ℝ) + (harmonic (n - 1) : ℝ) - (harmonic (n - k) : ℝ) := by
    intro k hk1 hkn
    have hrew : (fun d : EJPState n => ejpPositionsOfGaps d ⟨k - 1, by omega⟩) =
        fun d => ∑ j ∈ Finset.univ.filter (fun j : Fin (n - 1) => j.1 < k - 1), d j := by
      funext d; rw [ejpPositionsOfGaps_eq]
    rw [hrew]
    refine ⟨integrable_finsetSum _ fun j _ => (hint_gap j).1, ?_⟩
    rw [integral_finsetSum _ fun j _ => (hint_gap j).1]
    simp_rw [(hint_gap _).2]
    have hinv_split : ∀ j : Fin (n - 1),
        (ejpRate σ j)⁻¹ =
          (((j.1 + 1 : ℕ) : ℝ))⁻¹ + (((n - (j.1 + 1) : ℕ) : ℝ))⁻¹ := fun j => by
      rw [ejpRate_two_eq n j, inv_div]
      have ha : (0 : ℝ) < ((j.1 + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
      have hb : (0 : ℝ) < ((n - (j.1 + 1) : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsub_ne : (n : ℝ) - ((j.1 + 1 : ℕ) : ℝ) ≠ 0 := by
        rw [← Nat.cast_sub (by omega : j.1 + 1 ≤ n)]; exact hb.ne'
      rw [Nat.cast_sub (by omega : j.1 + 1 ≤ n)]
      field_simp [ha.ne', hsub_ne]
      ring
    simp_rw [hinv_split, Finset.sum_add_distrib]
    -- First sum = `harmonic (k - 1)`
    have hS1 : ∑ j ∈ Finset.univ.filter (fun j : Fin (n - 1) => j.1 < k - 1),
        (((j.1 + 1 : ℕ) : ℝ))⁻¹ = (harmonic (k - 1) : ℝ) := by
      rw [harmonic_eq_sum_Icc, Rat.cast_sum]
      simp only [Rat.cast_inv, Rat.cast_natCast]
      refine Finset.sum_bij (fun j _ => j.1 + 1) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact Finset.mem_Icc.mpr ⟨Nat.succ_pos _, by omega⟩
      · intro a _ b _ hab; exact Fin.ext (Nat.succ.inj hab)
      · intro m hm
        obtain ⟨hm1, hmk⟩ := Finset.mem_Icc.mp hm
        exact ⟨⟨m - 1, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, by dsimp only; omega⟩
      · intro j _; rfl
    -- Second sum = `harmonic (n - 1) - harmonic (n - k)`
    have hS2 : ∑ j ∈ Finset.univ.filter (fun j : Fin (n - 1) => j.1 < k - 1),
        (((n - (j.1 + 1) : ℕ) : ℝ))⁻¹ =
        (harmonic (n - 1) : ℝ) - (harmonic (n - k) : ℝ) := by
      rw [harmonic_eq_sum_Icc, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_sum]
      simp only [Rat.cast_inv, Rat.cast_natCast]
      have hIcc_split : Finset.Icc 1 (n - 1) =
          Finset.Icc 1 (n - k) ∪ Finset.Icc (n - k + 1) (n - 1) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 (n - k)) (Finset.Icc (n - k + 1) (n - 1)) := by
        rw [Finset.disjoint_left]
        intro m h1 h2
        simp only [Finset.mem_Icc] at h1 h2; omega
      rw [hIcc_split, Finset.sum_union hdisj, add_sub_cancel_left]
      refine Finset.sum_bij (fun j _ => n - (j.1 + 1)) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro a _ b _ hab
        have := a.2; have := b.2
        exact Fin.ext (by omega)
      · intro m hm
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hm
        exact ⟨⟨n - 1 - m, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, by dsimp only; omega⟩
      · intro j _; rfl
    rw [hS1, hS2]; ring
  unfold ejpRelPos
  rw [dite_eq_left_of_eq_true (eq_true hcond)]
  have hx := hpos_exp ⌈x * (n : ℝ)⌉₊ hkx1 hkxn
  have hm := hpos_exp ⌈(n : ℝ) / 2⌉₊ hkm1 hkmn
  change ∫ d, (ejpPositionsOfGaps d ⟨⌈x * (n : ℝ)⌉₊ - 1, by omega⟩ -
      ejpPositionsOfGaps d ⟨⌈(n : ℝ) / 2⌉₊ - 1, by omega⟩) ∂(ejpStationaryMeasure σ) = _
  rw [integral_sub hx.1 hm.1, hx.2, hm.2]
  ring

/-- Limit of `harmonic (⌈y * n⌉₊ - 1) - harmonic (n - ⌈y * n⌉₊)` as `n → ∞` for `y ∈ (0, 1)`. -/
private theorem tendsto_harmonic_diff_ceil {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    Tendsto
      (fun n : ℕ => (harmonic (⌈y * (n : ℝ)⌉₊ - 1) : ℝ) - (harmonic (n - ⌈y * (n : ℝ)⌉₊) : ℝ))
      atTop (nhds (Real.log (y / (1 - y)))) := by
  let a : ℕ → ℕ := fun n => ⌈y * (n : ℝ)⌉₊ - 1
  let b : ℕ → ℕ := fun n => n - ⌈y * (n : ℝ)⌉₊
  have ha_tend : Tendsto a atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    refine ⟨⌈((M + 2 : ℕ) : ℝ) / y⌉₊, fun n hn => ?_⟩
    have hyn : ((M + 2 : ℕ) : ℝ) ≤ y * (n : ℝ) := by
      have h1 : ((M + 2 : ℕ) : ℝ) / y ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hn)
      rwa [div_le_iff₀ hy0, mul_comm] at h1
    have hceil : M + 2 ≤ ⌈y * (n : ℝ)⌉₊ := by
      rw [← Nat.ceil_natCast (R := ℝ) (M + 2)]
      exact Nat.ceil_mono hyn
    dsimp only [a]; omega
  have hb_tend : Tendsto b atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    refine ⟨⌈((M + 2 : ℕ) : ℝ) / (1 - y)⌉₊, fun n hn => ?_⟩
    have h1y : 0 < 1 - y := by linarith
    have h1yn : ((M + 2 : ℕ) : ℝ) ≤ (1 - y) * (n : ℝ) := by
      have h1 : ((M + 2 : ℕ) : ℝ) / (1 - y) ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hn)
      rwa [div_le_iff₀ h1y, mul_comm] at h1
    have hceil_lt : (⌈y * (n : ℝ)⌉₊ : ℝ) < y * (n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hle_real : (⌈y * (n : ℝ)⌉₊ : ℝ) + (M : ℝ) ≤ (n : ℝ) := by push_cast at h1yn; linarith
    have hle_nat : ⌈y * (n : ℝ)⌉₊ + M ≤ n := by exact_mod_cast hle_real
    dsimp only [b]; omega
  have ha_ratio : Tendsto (fun n : ℕ => (a n : ℝ) / (n : ℝ)) atTop (nhds y) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun n : ℕ => y - 1 / (n : ℝ)) (h := fun n : ℕ => y) ?_ tendsto_const_nhds ?_ ?_
    · simpa using tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have h1 : 1 ≤ ⌈y * (n : ℝ)⌉₊ := Nat.one_le_iff_ne_zero.mpr
        (Nat.ceil_pos.mpr (mul_pos hy0 hn_pos)).ne'
      have h2 : y * (n : ℝ) ≤ (⌈y * (n : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
      dsimp only [a]
      rw [Nat.cast_sub h1, Nat.cast_one, sub_div, le_sub_iff_add_le, sub_add_cancel]
      exact (le_div_iff₀ hn_pos).mpr h2
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have h1 : 1 ≤ ⌈y * (n : ℝ)⌉₊ := Nat.one_le_iff_ne_zero.mpr
        (Nat.ceil_pos.mpr (mul_pos hy0 hn_pos)).ne'
      have h2 : (⌈y * (n : ℝ)⌉₊ : ℝ) < y * (n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
      dsimp only [a]
      rw [Nat.cast_sub h1, Nat.cast_one, div_le_iff₀ hn_pos]
      linarith
  have hb_ratio : Tendsto (fun n : ℕ => (b n : ℝ) / (n : ℝ)) atTop (nhds (1 - y)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun n : ℕ => 1 - y - 1 / (n : ℝ)) (h := fun n : ℕ => 1 - y) ?_ tendsto_const_nhds ?_ ?_
    · simpa using tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hle : ⌈y * (n : ℝ)⌉₊ ≤ n := Nat.ceil_le.mpr (by nlinarith)
      have h2 : (⌈y * (n : ℝ)⌉₊ : ℝ) < y * (n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
      dsimp only [b]
      rw [Nat.cast_sub hle, sub_div, div_self hn_pos.ne']
      have : (⌈y * (n : ℝ)⌉₊ : ℝ) / (n : ℝ) ≤ y + 1 / (n : ℝ) := by
        rw [div_le_iff₀ hn_pos]; field_simp [hn_pos.ne']; linarith
      linarith
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hle : ⌈y * (n : ℝ)⌉₊ ≤ n := Nat.ceil_le.mpr (by nlinarith)
      have h2 : y * (n : ℝ) ≤ (⌈y * (n : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
      dsimp only [b]
      rw [Nat.cast_sub hle, div_le_iff₀ hn_pos]
      linarith
  have hlog_ratio : Tendsto (fun n : ℕ => Real.log (a n : ℝ) - Real.log (b n : ℝ))
      atTop (nhds (Real.log (y / (1 - y)))) := by
    have hdiv : Tendsto (fun n : ℕ => ((a n : ℝ) / (n : ℝ)) / ((b n : ℝ) / (n : ℝ)))
        atTop (nhds (y / (1 - y))) :=
      ha_ratio.div hb_ratio (by linarith)
    have hlog := (Real.continuousAt_log (div_pos hy0 (by linarith)).ne').tendsto.comp hdiv
    refine hlog.congr' ?_
    filter_upwards [ha_tend.eventually_ge_atTop 1, hb_tend.eventually_ge_atTop 1,
      Filter.eventually_ge_atTop 1] with n ha1 hb1 hn1
    have han : (0 : ℝ) < (a n : ℝ) := Nat.cast_pos.mpr ha1
    have hbn : (0 : ℝ) < (b n : ℝ) := Nat.cast_pos.mpr hb1
    have hnn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    dsimp only [Function.comp_apply]
    rw [div_div_div_cancel_right₀ hnn.ne', Real.log_div han.ne' hbn.ne']
  have hA := Real.tendsto_harmonic_sub_log.comp ha_tend
  have hB := Real.tendsto_harmonic_sub_log.comp hb_tend
  have hcomb := (hA.sub hB).add hlog_ratio
  simp only [sub_self, zero_add] at hcomb
  refine hcomb.congr fun n => ?_
  dsimp only [Function.comp_apply, a, b]
  ring

/-- **Corollary `cor:logistic`** (`main.tex`, lines 785–806):
In the `2`-MultiQueue `(EJP)`, for every `x ∈ (0, 1)`, the expected stationary relative position
`ejpRelPos n x = 𝔼[t_{⌈x n⌉} - t_{⌈n/2⌉}]` converges pointwise to `log (x / (1 - x))` as `n → ∞`. -/
theorem cor_logistic {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Tendsto (fun n : ℕ => ejpRelPos n x) atTop (nhds (Real.log (x / (1 - x)))) := by
  have hx := tendsto_harmonic_diff_ceil hx0 hx1
  have hm := tendsto_harmonic_diff_ceil (y := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have hhalf_log : Real.log ((1 / 2 : ℝ) / (1 - 1 / 2)) = 0 := by norm_num
  rw [hhalf_log] at hm
  have hsub := hx.sub hm
  rw [sub_zero] at hsub
  refine hsub.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  rw [ejpRelPos_eq_harmonic hn hx0 hx1]
  have hhalf : (1 / 2 : ℝ) * (n : ℝ) = (n : ℝ) / 2 := by ring
  rw [hhalf]

/-- Monotonicity of `ejpRelPos n` on `(0, 1)`. -/
private theorem monotoneOn_ejpRelPos (n : ℕ) :
    MonotoneOn (ejpRelPos n) (Set.Ioo 0 1) := by
  intro x hx y hy hxy
  by_cases hn : n = 0
  · subst hn; simp [ejpRelPos]
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    rw [ejpRelPos_eq_harmonic hn_pos hx.1 hx.2, ejpRelPos_eq_harmonic hn_pos hy.1 hy.2]
    have hceil : ⌈x * (n : ℝ)⌉₊ ≤ ⌈y * (n : ℝ)⌉₊ :=
      Nat.ceil_mono (mul_le_mul_of_nonneg_right hxy (Nat.cast_nonneg n))
    have hharm_mono : Monotone (fun k : ℕ => (harmonic k : ℝ)) := by
      intro a b hab
      dsimp only
      exact_mod_cast harmonic_mono hab
    have h1 := hharm_mono (Nat.sub_le_sub_right hceil 1)
    have h2 := hharm_mono (Nat.sub_le_sub_left hceil n)
    linarith

/-- **Logistic limit of the inverse profile** (`main.tex`, line 789):
For every `t : ℝ`, the quantile inverse `ejpRelPosInv n t` converges pointwise to the logistic
function `exp t / (exp t + 1)` as `n → ∞`. -/
theorem cor_logistic_inv (t : ℝ) :
    Tendsto (fun n : ℕ => ejpRelPosInv n t) atTop
      (nhds (Real.exp t / (Real.exp t + 1))) := by
  let xStar : ℝ := Real.exp t / (Real.exp t + 1)
  have hxStar_pos : 0 < xStar := by dsimp only [xStar]; positivity
  have hxStar_lt1 : xStar < 1 := by
    dsimp only [xStar]
    rw [div_lt_one (by positivity)]
    linarith [Real.exp_pos t]
  have hlog_eq : Real.log (xStar / (1 - xStar)) = t := by
    have hratio : xStar / (1 - xStar) = Real.exp t := by
      dsimp only [xStar]
      have hden : Real.exp t + 1 ≠ 0 := by positivity
      field_simp [hden]
      ring
    rw [hratio, Real.log_exp]
  rw [Metric.tendsto_atTop]
  intro ε hε
  let x₁ : ℝ := max (xStar - ε / 2) (xStar / 2)
  let x₂ : ℝ := min (xStar + ε / 2) ((xStar + 1) / 2)
  have hx1_pos : 0 < x₁ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hx1_lt : x₁ < xStar := max_lt (by linarith) (by linarith)
  have hx1_lt1 : x₁ < 1 := hx1_lt.trans hxStar_lt1
  have hx2_gt : xStar < x₂ := lt_min (by linarith) (by linarith)
  have hx2_pos : 0 < x₂ := hxStar_pos.trans hx2_gt
  have hx2_lt1 : x₂ < 1 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hlog1_lt : Real.log (x₁ / (1 - x₁)) < t := by
    rw [← hlog_eq]
    refine Real.log_lt_log (div_pos hx1_pos (by linarith)) ?_
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hlog2_gt : t < Real.log (x₂ / (1 - x₂)) := by
    rw [← hlog_eq]
    refine Real.log_lt_log (div_pos hxStar_pos (by linarith)) ?_
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hev1 : ∀ᶠ n in atTop, ejpRelPos n x₁ < t :=
    (cor_logistic hx1_pos hx1_lt1).eventually (Iio_mem_nhds hlog1_lt)
  have hev2 : ∀ᶠ n in atTop, t < ejpRelPos n x₂ :=
    (cor_logistic hx2_pos hx2_lt1).eventually (Ioi_mem_nhds hlog2_gt)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hev1.and hev2)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨h1, h2⟩ := hN n hn
  let S := {x : ℝ | x ∈ Set.Ioo (0 : ℝ) 1 ∧ t ≤ ejpRelPos n x}
  have hS_ne : S.Nonempty := ⟨x₂, ⟨hx2_pos, hx2_lt1⟩, h2.le⟩
  have hS_bdd : BddBelow S := ⟨0, fun x hx => hx.1.1.le⟩
  have hle_x2 : ejpRelPosInv n t ≤ x₂ := csInf_le hS_bdd ⟨⟨hx2_pos, hx2_lt1⟩, h2.le⟩
  have hx1_le : x₁ ≤ ejpRelPosInv n t := by
    refine le_csInf hS_ne fun x hx => ?_
    by_contra hlt
    push Not at hlt
    have hmono := monotoneOn_ejpRelPos n hx.1 ⟨hx1_pos, hx1_lt1⟩ hlt.le
    linarith [hx.2]
  have hge_low : xStar - ε / 2 ≤ ejpRelPosInv n t := (le_max_left _ _).trans hx1_le
  have hle_hi : ejpRelPosInv n t ≤ xStar + ε / 2 := hle_x2.trans (min_le_left _ _)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end Papers.arxiv_2410_08714
