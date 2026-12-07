module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janani Sundaresan, "Optimal Communication
   Complexity of Chained Index", arXiv:2404.07026, https://arxiv.org/abs/2404.07026. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.RandomizedCost
public import Mathlib.GroupTheory.Perm.Basic
public import Papers.arxiv_2404_07026.Model
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2404_07026.Prelims

/-!
# Folklore Protocol for `Index_n` (Appendix A)

This module formalizes Appendix A (`index-ub.tex`) of Janani Sundaresan,
*Optimal Communication Complexity of Chained Index* (`arXiv:2404.07026`), giving the folklore
one-way public-coin protocol `π_δ` for `Index_n` (= `chain_{n, 1}`) communicating `m = n δ²` bits
and succeeding with probability at least `1 / 2 + Ω(δ)`.

## Main definitions

* `Papers.arxiv_2404_07026.popcount`: Hamming weight `|B|_1` of a string `B : Fin t → Bool`.
* `Papers.arxiv_2404_07026.majorityBit`: majority bit of a Boolean block `B : Fin t → Bool`.
* `Papers.arxiv_2404_07026.indexDetProtocol`: deterministic protocol parameterized by shared
  random string `A` and shared permutation `P` on `n = m * t` coordinates.
* `Papers.arxiv_2404_07026.indexPubProtocol`: public-coin protocol `π_δ` sampling `(A, P)`
  uniformly at random.

## Main results

* `Papers.arxiv_2404_07026.indexTransform_uniform`: **Observation A.1**
  (`obs:dist-ind-uniform`), showing `(Y, P(σ))` is uniformly distributed on `{0,1}^n × [n]`.
* `Papers.arxiv_2404_07026.binomial_anti_concentration`: **Claim A.2** (`clm:anti-conc-bin`),
  showing `Pr[| |B|_1 - t/2 | < c √t] ≤ 2 c` for `c ≥ 0` and `t` large (`c = 0 ∨ 4 ≤ c² t`).
* `Papers.arxiv_2404_07026.indexPubProtocol_solves_antiConc` and
  `Papers.arxiv_2404_07026.indexPubProtocol_solves`: **Lemma A.3** (`lem:proof-index-ub`),
  establishing both the paper's `1/2 + c(1 - 2c)/√t` bound via `clm:anti-conc-bin` and an
  unconditional `1/2 + 1/(4 √t)` bound valid for all block sizes `t ≥ 1`.
-/

public section

namespace Papers.arxiv_2404_07026

open Cslib Cslib.Probability.PMF
open scoped ENNReal

/-! ### Hamming weight and majority bit -/

/-- Number of `true` entries `|B|_1` in a Boolean string `B : Fin t → Bool`. -/
def popcount {t : ℕ} (B : Fin t → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin t => B i = true).card

/-- Majority bit of a block `B : Fin t → Bool` (ties broken to `true`). -/
def majorityBit {t : ℕ} (B : Fin t → Bool) : Bool :=
  decide (t ≤ 2 * popcount B)

/-- Number of entries of `B` matching `majorityBit B` equals `max(|B|_1, t - |B|_1)`. -/
theorem card_eq_majorityBit {t : ℕ} (B : Fin t → Bool) :
    (Finset.univ.filter fun i : Fin t => B i = majorityBit B).card =
      max (popcount B) (t - popcount B) := by
  have hle : popcount B ≤ t := by
    calc
      popcount B ≤ (Finset.univ : Finset (Fin t)).card := Finset.card_filter_le _ _
      _ = t := Fintype.card_fin t
  have hfalse : (Finset.univ.filter fun i : Fin t => B i = false).card = t - popcount B := by
    have hcomp : (Finset.univ.filter fun i : Fin t => B i = false) =
        (Finset.univ.filter fun i : Fin t => B i = true)ᶜ := by
      ext i; cases h : B i <;> simp [h]
    rw [hcomp, Finset.card_compl, Fintype.card_fin]
    rfl
  unfold majorityBit
  by_cases h : t ≤ 2 * popcount B
  · simp only [h, decide_true]
    change popcount B = max (popcount B) (t - popcount B)
    omega
  · simp only [h, decide_false]
    rw [hfalse]
    omega

/-- Real-valued identity `2 * max(|B|_1, t - |B|_1) = t + |2 |B|_1 - t|`. -/
theorem two_mul_max_popcount {t : ℕ} (B : Fin t → Bool) :
    2 * (max (popcount B) (t - popcount B) : ℝ) =
      (t : ℝ) + |2 * (popcount B : ℝ) - (t : ℝ)| := by
  by_cases h : t ≤ 2 * popcount B
  · have hnonneg : (0 : ℝ) ≤ 2 * (popcount B : ℝ) - (t : ℝ) := by
      have : (t : ℝ) ≤ 2 * (popcount B : ℝ) := by exact_mod_cast h
      linarith
    have hmax : max (popcount B : ℝ) ((t : ℝ) - (popcount B : ℝ)) = (popcount B : ℝ) :=
      max_eq_left (by linarith)
    rw [hmax, abs_of_nonneg hnonneg]
    ring
  · have hneg : 2 * (popcount B : ℝ) - (t : ℝ) ≤ 0 := by
      have : 2 * (popcount B : ℝ) ≤ (t : ℝ) := by
        exact_mod_cast (show 2 * popcount B ≤ t by omega)
      linarith
    have hmax : max (popcount B : ℝ) ((t : ℝ) - (popcount B : ℝ)) =
        (t : ℝ) - (popcount B : ℝ) :=
      max_eq_right (by linarith)
    rw [hmax, abs_of_nonpos hneg]
    ring

/-! ### Observation A.1: Uniformity of the random XOR + permutation transform -/

/-- The transformed string `Y` defined by `Y(P(i)) = X(i) ⊕ A(i)` (`eq:change-index`). -/
def indexTransformString {n : ℕ} (X A : Fin n → Bool) (P : Equiv.Perm (Fin n)) :
    Fin n → Bool :=
  fun j => xor (X (P.symm j)) (A (P.symm j))

@[simp] theorem indexTransformString_apply {n : ℕ} (X A : Fin n → Bool)
    (P : Equiv.Perm (Fin n)) (i : Fin n) :
    indexTransformString X A P (P i) = xor (X i) (A i) := by
  simp [indexTransformString]

/-- **Observation A.1** (`obs:dist-ind-uniform`, `index-ub.tex:25-30`): for any fixed input
`X : Fin n → Bool` and `σ : Fin n`, when `(A, P)` is drawn uniformly from
`{0, 1}^n × S_n`, the pair `(Y, P(σ))` is uniformly distributed over `{0, 1}^n × [n]`.
In particular, `Y` is uniform on `{0, 1}^n` and `P(σ)` is uniform on `[n]` (and independent). -/
theorem indexTransform_uniform {n : ℕ} [NeZero n] (X : Fin n → Bool) (σ : Fin n) :
    (uniformOfFintype ((Fin n → Bool) × Equiv.Perm (Fin n))).map
      (fun ap => (indexTransformString X ap.1 ap.2, ap.2 σ)) =
      uniformOfFintype ((Fin n → Bool) × Fin n) := by
  classical
  ext ⟨y, j⟩
  rw [PMF.map_apply, tsum_fintype, uniformOfFintype_apply]
  have hsum :
      ∑ ap : (Fin n → Bool) × Equiv.Perm (Fin n),
        (if (y, j) = (indexTransformString X ap.1 ap.2, ap.2 σ) then
          uniformOfFintype ((Fin n → Bool) × Equiv.Perm (Fin n)) ap else 0) =
      ((Finset.univ.filter fun P : Equiv.Perm (Fin n) => P σ = j).card : ℝ≥0∞) *
        (Fintype.card ((Fin n → Bool) × Equiv.Perm (Fin n)) : ℝ≥0∞)⁻¹ := by
    rw [Fintype.sum_prod_type_right]
    have hinner (P : Equiv.Perm (Fin n)) :
        ∑ A : Fin n → Bool,
          (if (y, j) = (indexTransformString X A P, P σ) then
            uniformOfFintype ((Fin n → Bool) × Equiv.Perm (Fin n)) (A, P) else 0) =
        if P σ = j then
          (Fintype.card ((Fin n → Bool) × Equiv.Perm (Fin n)) : ℝ≥0∞)⁻¹ else 0 := by
      by_cases hP : P σ = j
      · simp only [hP, ↓reduceIte, Prod.mk.injEq, and_true]
        let A₀ : Fin n → Bool := fun i => xor (X i) (y (P i))
        rw [Finset.sum_eq_single A₀]
        · have hy : y = indexTransformString X A₀ P := by
            funext k
            simp only [indexTransformString, A₀, Equiv.apply_symm_apply]
            cases X (P.symm k) <;> cases y k <;> rfl
          simp [hy, uniformOfFintype_apply]
        · intro A _ hne
          have hy : y ≠ indexTransformString X A P := by
            intro h
            apply hne
            funext i
            have hi := congrFun h (P i)
            simp only [indexTransformString_apply] at hi
            simp only [A₀]
            cases h1 : X i <;> cases h2 : A i <;> cases h3 : y (P i) <;> simp_all
          simp [hy]
        · intro h; exact (h (Finset.mem_univ A₀)).elim
      · simp only [hP, ↓reduceIte]
        exact Finset.sum_eq_zero fun A _ => by
          simp [show (y, j) ≠ (indexTransformString X A P, P σ) from fun h =>
            hP (Prod.mk.inj h).2.symm]
    simp_rw [hinner]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  refine Eq.trans (Eq.trans ?_ hsum) ?_
  · refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> rfl
  -- Every fiber `{P : Equiv.Perm (Fin n) | P σ = j}` has the same size `|S_n| / n`.
  have hfiber (j₁ j₂ : Fin n) :
      (Finset.univ.filter fun P : Equiv.Perm (Fin n) => P σ = j₁).card =
        (Finset.univ.filter fun P : Equiv.Perm (Fin n) => P σ = j₂).card := by
    refine Finset.card_bij (fun P _ => Equiv.swap j₁ j₂ * P) ?_ ?_ ?_
    · intro P hP
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢
      simp [Equiv.Perm.mul_apply, hP]
    · intro P₁ _ P₂ _ h
      exact mul_left_cancel h
    · intro Q hQ
      refine ⟨Equiv.swap j₁ j₂ * Q, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hQ ⊢
        simp [Equiv.Perm.mul_apply, hQ]
      · simp [← mul_assoc]
  have hcard_mul :
      Fintype.card (Fin n) * (Finset.univ.filter fun P : Equiv.Perm (Fin n) => P σ = j).card =
        Fintype.card (Equiv.Perm (Fin n)) := by
    have hpart := Finset.card_eq_sum_card_fiberwise
      (f := fun P : Equiv.Perm (Fin n) => P σ)
      (s := (Finset.univ : Finset (Equiv.Perm (Fin n))))
      (t := (Finset.univ : Finset (Fin n))) (fun _ _ => Finset.mem_univ _)
    simp only [Finset.card_univ] at hpart
    rw [hpart]
    have hconst : ∑ k : Fin n, (Finset.univ.filter fun P : Equiv.Perm (Fin n) => P σ = k).card =
        ∑ _k : Fin n, (Finset.univ.filter fun P : Equiv.Perm (Fin n) => P σ = j).card :=
      Finset.sum_congr rfl fun k _ => hfiber k j
    rw [hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hperm_pos : (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hbool_pos : (Fintype.card (Fin n → Bool) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hn_pos : (Fintype.card (Fin n) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hcard_enn :
      (Fintype.card (Fin n) : ℝ≥0∞) *
          ((Finset.univ.filter fun P : Equiv.Perm (Fin n) => P σ = j).card : ℝ≥0∞) =
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞) := by
    exact_mod_cast hcard_mul
  rw [Fintype.card_prod, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul,
    ENNReal.mul_inv (Or.inl hbool_pos) (Or.inl (ENNReal.natCast_ne_top _)),
    ENNReal.mul_inv (Or.inl hbool_pos) (Or.inl (ENNReal.natCast_ne_top _))]
  rw [← hcard_enn, ENNReal.mul_inv (Or.inl hn_pos) (Or.inl (ENNReal.natCast_ne_top _))]
  have hfib_ne0 : ((Finset.univ.filter fun P : Equiv.Perm (Fin n) => P σ = j).card : ℝ≥0∞) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hcard_enn
    exact hperm_pos hcard_enn.symm
  calc
    ((Finset.univ.filter fun P : Equiv.Perm (Fin n) => P σ = j).card : ℝ≥0∞) *
        ((Fintype.card (Fin n → Bool) : ℝ≥0∞)⁻¹ *
          ((Fintype.card (Fin n) : ℝ≥0∞)⁻¹ *
            ((Finset.univ.filter fun P : Equiv.Perm (Fin n) => P σ = j).card : ℝ≥0∞)⁻¹))
      = ((Finset.univ.filter fun P : Equiv.Perm (Fin n) => P σ = j).card : ℝ≥0∞) *
          ((Finset.univ.filter fun P : Equiv.Perm (Fin n) => P σ = j).card : ℝ≥0∞)⁻¹ *
          ((Fintype.card (Fin n → Bool) : ℝ≥0∞)⁻¹ * (Fintype.card (Fin n) : ℝ≥0∞)⁻¹) := by
            ring
    _ = (Fintype.card (Fin n → Bool) : ℝ≥0∞)⁻¹ * (Fintype.card (Fin n) : ℝ≥0∞)⁻¹ := by
          rw [ENNReal.mul_inv_cancel hfib_ne0 (ENNReal.natCast_ne_top _), one_mul]

/-- Marginal corollaries of Observation A.1: `Y` is uniform on `{0, 1}^n`. -/
theorem indexTransform_fst_uniform {n : ℕ} [NeZero n] (X : Fin n → Bool) (σ : Fin n) :
    (uniformOfFintype ((Fin n → Bool) × Equiv.Perm (Fin n))).map
      (fun ap => indexTransformString X ap.1 ap.2) =
      uniformOfFintype (Fin n → Bool) := by
  have h := congrArg (PMF.map Prod.fst) (indexTransform_uniform X σ)
  simp only [PMF.map_comp, Function.comp_def] at h
  rw [h]
  ext y
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, uniformOfFintype_apply]
  rw [Finset.sum_eq_single y]
  · simp only [uniformOfFintype_apply, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul]
    rw [ENNReal.mul_inv (Or.inl (by exact_mod_cast Fintype.card_ne_zero))
      (Or.inl (ENNReal.natCast_ne_top _))]
    rw [← mul_assoc, mul_comm (Fintype.card (Fin n) : ℝ≥0∞), mul_assoc,
      ENNReal.mul_inv_cancel (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _),
      mul_one]
  · intro y' _ hy'
    exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hy']
  · intro hy; exact (hy (Finset.mem_univ y)).elim

/-! ### Claim A.2: Binomial anti-concentration -/

/-- Number of Boolean strings in `{0, 1}^t` with Hamming weight `k` equals `t.choose k`. -/
theorem card_popcount_eq (t k : ℕ) :
    (Finset.univ.filter fun B : Fin t → Bool => popcount B = k).card = t.choose k := by
  classical
  have hbij :
      (Finset.univ.filter fun B : Fin t → Bool => popcount B = k).card =
        ((Finset.univ : Finset (Fin t)).powersetCard k).card := by
    refine Finset.card_bij (fun B _ => Finset.univ.filter fun i : Fin t => B i = true) ?_ ?_ ?_
    · intro B hB
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hB⟩
    · intro B₁ _ B₂ _ h
      funext i
      have hi : i ∈ Finset.univ.filter (fun j : Fin t => B₁ j = true) ↔
          i ∈ Finset.univ.filter (fun j : Fin t => B₂ j = true) := by rw [h]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      cases h1 : B₁ i <;> cases h2 : B₂ i <;> simp_all
    · intro S hS
      refine ⟨fun i => decide (i ∈ S), ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        dsimp only [popcount]
        have hEq : (Finset.univ.filter fun i : Fin t => decide (i ∈ S) = true) = S := by
          ext i; simp
        rw [hEq]
        exact (Finset.mem_powersetCard.mp hS).2
      · ext i; simp
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Every binomial coefficient is bounded by the central one: `t.choose k ≤ t.choose (t / 2)`. -/
private theorem choose_le_choose_middle (t k : ℕ) : t.choose k ≤ t.choose (t / 2) :=
  Nat.choose_le_middle k t

/-- **Claim A.2** (`clm:anti-conc-bin`, `index-ub.tex:34-38`): for any constant `c ≥ 0` and
sufficiently large `t` (`c = 0 ∨ 4 ≤ c² * t`, i.e. `c √t ≥ 2`), a uniformly random string
`B ∈ {0, 1}^t` satisfies `Pr[| |B|_1 - t / 2 | < c √t] ≤ 2 c`. -/
theorem binomial_anti_concentration {t : ℕ} {c : ℝ} (hc0 : 0 ≤ c)
    (ht : c = 0 ∨ 4 ≤ c ^ 2 * (t : ℝ)) :
    ((uniformOfFintype (Fin t → Bool)).toOuterMeasure
      { B : Fin t → Bool | |((popcount B : ℝ) - (t : ℝ) / 2)| < c * Real.sqrt t }).toReal ≤
      2 * c := by
  classical
  rcases ht with rfl | hct
  · have hemp : { B : Fin t → Bool | |((popcount B : ℝ) - (t : ℝ) / 2)| < 0 * Real.sqrt t } =
        ∅ := by
      ext B; simp only [zero_mul, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact abs_nonneg _
    rw [hemp]
    simp
  by_cases hc_big : 1 ≤ 2 * c
  · exact le_trans (by
      have hle : (uniformOfFintype (Fin t → Bool)).toOuterMeasure
          { B : Fin t → Bool | |((popcount B : ℝ) - (t : ℝ) / 2)| < c * Real.sqrt t } ≤ 1 := by
        calc
          _ ≤ (uniformOfFintype (Fin t → Bool)).toOuterMeasure Set.univ :=
            (uniformOfFintype (Fin t → Bool)).toOuterMeasure.mono (Set.subset_univ _)
          _ = 1 := by
            rw [PMF.toOuterMeasure_apply]
            simpa using (uniformOfFintype (Fin t → Bool)).tsum_coe
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)) hc_big
  push Not at hc_big
  have hc_pos : 0 < c := by
    by_contra hle
    have hc_eq : c = 0 := le_antisymm (not_lt.mp hle) hc0
    rw [hc_eq] at hct
    norm_num at hct
  have ht_gt : (16 : ℝ) < t := by
    have hc2 : c ^ 2 < 1 / 4 := by nlinarith
    have ht_nonneg : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    nlinarith
  have ht2 : 2 ≤ t := by
    have : (16 : ℕ) < t := by exact_mod_cast ht_gt
    omega
  have ht_pos : (0 : ℝ) < t := by positivity
  have hsqrt_t_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
  have hc_sqrt_ge : 2 ≤ c * Real.sqrt t := by
    have hsq : (2 : ℝ) ^ 2 ≤ (c * Real.sqrt t) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt ht_pos.le]
      linarith
    nlinarith [mul_nonneg hc0 hsqrt_t_pos.le]
  let I : Finset ℕ := (Finset.range (t + 1)).filter fun k =>
    |((k : ℝ) - (t : ℝ) / 2)| < c * Real.sqrt t
  -- Bound the probability by `(I.card : ℝ) * C(t, t/2) / 2^t`.
  have hprob :
      ((uniformOfFintype (Fin t → Bool)).toOuterMeasure
        { B : Fin t → Bool | |((popcount B : ℝ) - (t : ℝ) / 2)| < c * Real.sqrt t }).toReal =
        (∑ k ∈ I, (t.choose k : ℝ)) / (2 : ℝ) ^ t := by
    rw [toOuterMeasure_uniformOfFintype, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, ← div_eq_mul_inv]
    congr 1
    have hcard :
        (Finset.univ.filter fun B : Fin t → Bool =>
            |((popcount B : ℝ) - (t : ℝ) / 2)| < c * Real.sqrt t).card =
          ∑ k ∈ I, t.choose k := by
      have hpart := Finset.card_eq_sum_card_fiberwise
        (f := fun B : Fin t → Bool => popcount B)
        (s := Finset.univ.filter fun B : Fin t → Bool =>
          |((popcount B : ℝ) - (t : ℝ) / 2)| < c * Real.sqrt t)
        (t := I)
        (fun B hB => by
          have hB' := (Finset.mem_filter.mp hB).2
          have hle : popcount B ≤ t := by
            calc
              popcount B ≤ (Finset.univ : Finset (Fin t)).card := Finset.card_filter_le _ _
              _ = t := Fintype.card_fin t
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle), hB'⟩)
      rw [hpart]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := (Finset.mem_filter.mp hk).2
      have hfilt : (Finset.univ.filter fun B : Fin t → Bool =>
            |((popcount B : ℝ) - (t : ℝ) / 2)| < c * Real.sqrt t).filter
            (fun B => popcount B = k) =
          Finset.univ.filter fun B : Fin t → Bool => popcount B = k := by
        ext B
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ hk', h⟩⟩
      rw [hfilt, card_popcount_eq]
    exact_mod_cast hcard
  rw [hprob]
  -- Bound `|I| ≤ 2 c √t + 1`.
  have hI_card : (I.card : ℝ) ≤ 2 * c * Real.sqrt t + 1 := by
    by_cases hne : I.Nonempty
    · let lo := I.min' hne
      let hi := I.max' hne
      have hsub : I ⊆ Finset.Icc lo hi := fun k hk =>
        Finset.mem_Icc.mpr ⟨Finset.min'_le I k hk, Finset.le_max' I k hk⟩
      have hlo_le_hi : lo ≤ hi := Finset.min'_le I hi (Finset.max'_mem I hne)
      have hle_card : I.card ≤ hi - lo + 1 := by
        have h1 : I.card ≤ hi + 1 - lo := by simpa [Nat.card_Icc] using Finset.card_le_card hsub
        omega
      have hlo_mem := (Finset.mem_filter.mp (Finset.min'_mem I hne)).2
      have hhi_mem := (Finset.mem_filter.mp (Finset.max'_mem I hne)).2
      rw [abs_lt] at hlo_mem hhi_mem
      have hcast : (I.card : ℝ) ≤ (hi : ℝ) - (lo : ℝ) + 1 := by
        have h1 : (I.card : ℝ) ≤ ((hi - lo + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hle_card
        rw [Nat.cast_add, Nat.cast_sub hlo_le_hi, Nat.cast_one] at h1
        exact h1
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp only [Finset.card_empty, Nat.cast_zero]
      positivity
  have hsum_le : ∑ k ∈ I, (t.choose k : ℝ) ≤ (I.card : ℝ) * (t.choose (t / 2) : ℝ) := by
    calc
      ∑ k ∈ I, (t.choose k : ℝ) ≤ ∑ _k ∈ I, (t.choose (t / 2) : ℝ) :=
        Finset.sum_le_sum fun k _ => Nat.cast_le.mpr (choose_le_choose_middle t k)
      _ = (I.card : ℝ) * (t.choose (t / 2) : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
  have hmid := choose_middle_le_sqrt_two_div_pi ht2
  have hsqrt_2pi : Real.sqrt (2 / Real.pi) ≤ 4 / 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 5)]
    apply Real.sqrt_le_sqrt
    have hpi : (3.14 : ℝ) < Real.pi := lt_trans (by norm_num) Real.pi_gt_d4
    rw [div_le_iff₀ Real.pi_pos]
    linarith
  have hsplit : Real.sqrt (2 / (Real.pi * (t : ℝ))) =
      Real.sqrt (2 / Real.pi) / Real.sqrt t := by
    rw [← div_div, Real.sqrt_div (by positivity)]
  calc
    (∑ k ∈ I, (t.choose k : ℝ)) / (2 : ℝ) ^ t
      ≤ (I.card : ℝ) * (t.choose (t / 2) : ℝ) / (2 : ℝ) ^ t := by gcongr
    _ ≤ (I.card : ℝ) * ((2 : ℝ) ^ t * Real.sqrt (2 / (Real.pi * (t : ℝ)))) / (2 : ℝ) ^ t := by
          gcongr
    _ = (I.card : ℝ) * Real.sqrt (2 / (Real.pi * (t : ℝ))) := by
          have h2 : (2 : ℝ) ^ t ≠ 0 := by positivity
          field_simp
    _ ≤ (2 * c * Real.sqrt t + 1) * (Real.sqrt (2 / Real.pi) / Real.sqrt t) := by
          rw [hsplit]
          exact mul_le_mul_of_nonneg_right hI_card (by positivity)
    _ = (2 * c + 1 / Real.sqrt t) * Real.sqrt (2 / Real.pi) := by
          field_simp
    _ ≤ (2 * c + c / 2) * (4 / 5) := by
          have hinv : 1 / Real.sqrt t ≤ c / 2 := by
            rw [div_le_div_iff₀ hsqrt_t_pos two_pos]
            linarith
          exact mul_le_mul (by linarith) hsqrt_2pi (Real.sqrt_nonneg _) (by positivity)
    _ = 2 * c := by ring

/-- Small-`t` counterexample to the unrestricted form of Claim A.2 (`index-ub.tex:34-38`):
for `t = 2` and `c = 1 / 5`, the open interval `|k - 1| < (1 / 5) * √2` still contains the
center `k = 1`, which has probability `1 / 2 > 2 / 5 = 2 * c`. -/
theorem binomial_anti_concentration_small_t_counterexample :
    2 * ((1 : ℝ) / 5) <
      ((uniformOfFintype (Fin 2 → Bool)).toOuterMeasure
        { B : Fin 2 → Bool | |((popcount B : ℝ) - (2 : ℝ) / 2)| <
          ((1 : ℝ) / 5) * Real.sqrt (2 : ℕ) }).toReal := by
  classical
  have hsub : { B : Fin 2 → Bool | popcount B = 1 } ⊆
      { B : Fin 2 → Bool | |((popcount B : ℝ) - (2 : ℝ) / 2)| <
        ((1 : ℝ) / 5) * Real.sqrt (2 : ℕ) } := by
    intro B hB
    simp only [Set.mem_ofPred_eq] at hB ⊢
    rw [hB]
    simp
  have hmono :
      ((uniformOfFintype (Fin 2 → Bool)).toOuterMeasure
        { B : Fin 2 → Bool | popcount B = 1 }).toReal ≤
      ((uniformOfFintype (Fin 2 → Bool)).toOuterMeasure
        { B : Fin 2 → Bool | |((popcount B : ℝ) - (2 : ℝ) / 2)| <
          ((1 : ℝ) / 5) * Real.sqrt (2 : ℕ) }).toReal :=
    ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
      ((uniformOfFintype (Fin 2 → Bool)).toOuterMeasure.mono hsub)
  have heq :
      ((uniformOfFintype (Fin 2 → Bool)).toOuterMeasure
        { B : Fin 2 → Bool | popcount B = 1 }).toReal = 1 / 2 := by
    rw [toOuterMeasure_uniformOfFintype, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_inv, ENNReal.toReal_natCast]
    have hcard1 : (Finset.univ.filter fun B : Fin 2 → Bool => popcount B = 1).card = 2 := by
      simpa using card_popcount_eq 2 1
    have hcard2 : Fintype.card (Fin 2 → Bool) = 4 := by simp
    simp only [Set.mem_ofPred_eq, hcard1, hcard2]
    norm_num
  linarith

/-! ### Exact binomial mean absolute deviation (MAD) identity -/

private theorem sum_abs_two_mul_sub_choose (t : ℕ) (ht : 1 ≤ t) :
    ∑ k ∈ Finset.range (t + 1), |(2 * (k : ℝ) - (t : ℝ))| * (t.choose k : ℝ) =
      2 * (t : ℝ) * ((t - 1).choose ((t - 1) / 2) : ℝ) := by
  -- Split into `k ≤ t / 2` and `k > t / 2`; by symmetry `k ↔ t - k`, the two halves are equal.
  set m := (t - 1) / 2
  have hm_lt : m + 1 ≤ t := by omega
  -- Prove the telescoping sum `∑_{k = 0}^m (t - 2 k) C(t, k) = t * C(t - 1, m)`.
  have hhalf : ∀ r : ℕ, r < t →
      ∑ k ∈ Finset.range (r + 1), ((t : ℝ) - 2 * (k : ℝ)) * (t.choose k : ℝ) =
        (t : ℝ) * ((t - 1).choose r : ℝ) := by
    intro r
    induction r with
    | zero =>
      intro _
      simp
    | succ r ih =>
      intro hr
      rw [Finset.sum_range_succ, ih (by omega)]
      -- Key binomial identity: `(t - 2(r + 1)) C(t, r + 1) = t C(t - 1, r + 1) - t C(t - 1, r)`
      have hpascal : (t : ℕ).choose (r + 1) = (t - 1).choose r + (t - 1).choose (r + 1) := by
        cases t with
        | zero => omega
        | succ t' => exact Nat.choose_succ_succ t' r
      have habsorb : (r + 1) * t.choose (r + 1) = t * (t - 1).choose r := by
        cases t with
        | zero => omega
        | succ t' =>
          have h := Nat.add_one_mul_choose_eq t' r
          simpa [mul_comm] using h.symm
      have hp_r : (t.choose (r + 1) : ℝ) =
          ((t - 1).choose r : ℝ) + ((t - 1).choose (r + 1) : ℝ) := by exact_mod_cast hpascal
      have ha_r : ((r + 1 : ℕ) : ℝ) * (t.choose (r + 1) : ℝ) =
          (t : ℝ) * ((t - 1).choose r : ℝ) := by exact_mod_cast habsorb
      push_cast at ha_r ⊢
      nlinarith [hp_r, ha_r]
  have hsum_split :
      ∑ k ∈ Finset.range (t + 1), |(2 * (k : ℝ) - (t : ℝ))| * (t.choose k : ℝ) =
        ∑ k ∈ Finset.range (m + 1), ((t : ℝ) - 2 * (k : ℝ)) * (t.choose k : ℝ) +
        ∑ k ∈ Finset.range (m + 1), ((t : ℝ) - 2 * (k : ℝ)) * (t.choose k : ℝ) := by
    -- Split `range (t + 1)` at `m + 1`; if `t` is even, the middle term `k = t / 2` vanishes.
    rcases Nat.even_or_odd' t with ⟨q, rfl | rfl⟩
    · have hq : 1 ≤ q := by omega
      have hm_eq : m = q - 1 := by omega
      have h1 : Finset.range (2 * q + 1) =
          Finset.range q ∪ ({q} ∪ Finset.Ico (q + 1) (2 * q + 1)) := by
        ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]
        omega
      rw [h1,
        Finset.sum_union (by rw [Finset.disjoint_left]; intro k hk1 hk2; simp at hk1 hk2; omega),
        Finset.sum_union (by rw [Finset.disjoint_left]; intro k hk1 hk2; simp at hk1 hk2; omega),
        Finset.sum_singleton]
      have hmid0 : |(2 * (q : ℝ) - ((2 * q : ℕ) : ℝ))| * ((2 * q).choose q : ℝ) = 0 := by
        push_cast; simp
      rw [hmid0, zero_add]
      have hleft :
          ∑ k ∈ Finset.range q, |(2 * (k : ℝ) - ((2 * q : ℕ) : ℝ))| * ((2 * q).choose k : ℝ) =
          ∑ k ∈ Finset.range (m + 1),
            (((2 * q : ℕ) : ℝ) - 2 * (k : ℝ)) * ((2 * q).choose k : ℝ) := by
        rw [show m + 1 = q by omega]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hklt : k < q := Finset.mem_range.mp hk
        have hneg : 2 * (k : ℝ) - ((2 * q : ℕ) : ℝ) ≤ 0 := by
          have : (2 * (k : ℝ)) ≤ ((2 * q : ℕ) : ℝ) := by
            exact_mod_cast (show 2 * k ≤ 2 * q by omega)
          linarith
        rw [abs_of_nonpos hneg]
        ring
      have hright :
          ∑ k ∈ Finset.Ico (q + 1) (2 * q + 1),
            |(2 * (k : ℝ) - ((2 * q : ℕ) : ℝ))| * ((2 * q).choose k : ℝ) =
          ∑ k ∈ Finset.range (m + 1),
            (((2 * q : ℕ) : ℝ) - 2 * (k : ℝ)) * ((2 * q).choose k : ℝ) := by
        rw [show m + 1 = q by omega]
        refine Finset.sum_bij (fun k _ => 2 * q - k) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_Ico] at hk; exact Finset.mem_range.mpr (by omega)
        · intro k₁ hk₁ k₂ hk₂ h; simp only [Finset.mem_Ico] at hk₁ hk₂; omega
        · intro j hj
          have hj' : j < q := Finset.mem_range.mp hj
          exact ⟨2 * q - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k hk
          simp only [Finset.mem_Ico] at hk
          have hpos : (0 : ℝ) ≤ 2 * (k : ℝ) - ((2 * q : ℕ) : ℝ) := by
            have : ((2 * q : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
              exact_mod_cast (show 2 * q ≤ 2 * k by omega)
            linarith
          rw [abs_of_nonneg hpos, Nat.choose_symm (by omega : k ≤ 2 * q),
            Nat.cast_sub (by omega : k ≤ 2 * q)]
          push_cast; ring
      rw [hleft, hright]
    · have hm_eq : m = q := by omega
      have h1 : Finset.range (2 * q + 1 + 1) =
          Finset.range (q + 1) ∪ Finset.Ico (q + 1) (2 * q + 2) := by
        ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      rw [h1,
        Finset.sum_union (by rw [Finset.disjoint_left]; intro k hk1 hk2; simp at hk1 hk2; omega)]
      have hleft :
          ∑ k ∈ Finset.range (q + 1),
            |(2 * (k : ℝ) - ((2 * q + 1 : ℕ) : ℝ))| * ((2 * q + 1).choose k : ℝ) =
          ∑ k ∈ Finset.range (m + 1),
            (((2 * q + 1 : ℕ) : ℝ) - 2 * (k : ℝ)) * ((2 * q + 1).choose k : ℝ) := by
        rw [hm_eq]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hklt : k < q + 1 := Finset.mem_range.mp hk
        have hneg : 2 * (k : ℝ) - ((2 * q + 1 : ℕ) : ℝ) ≤ 0 := by
          have : (2 * (k : ℝ)) ≤ ((2 * q + 1 : ℕ) : ℝ) := by
            exact_mod_cast (show 2 * k ≤ 2 * q + 1 by omega)
          linarith
        rw [abs_of_nonpos hneg]
        ring
      have hright :
          ∑ k ∈ Finset.Ico (q + 1) (2 * q + 2),
            |(2 * (k : ℝ) - ((2 * q + 1 : ℕ) : ℝ))| * ((2 * q + 1).choose k : ℝ) =
          ∑ k ∈ Finset.range (m + 1),
            (((2 * q + 1 : ℕ) : ℝ) - 2 * (k : ℝ)) * ((2 * q + 1).choose k : ℝ) := by
        rw [hm_eq]
        refine Finset.sum_bij (fun k _ => 2 * q + 1 - k) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_Ico] at hk; exact Finset.mem_range.mpr (by omega)
        · intro k₁ hk₁ k₂ hk₂ h; simp only [Finset.mem_Ico] at hk₁ hk₂; omega
        · intro j hj
          have hj' : j < q + 1 := Finset.mem_range.mp hj
          exact ⟨2 * q + 1 - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k hk
          simp only [Finset.mem_Ico] at hk
          have hpos : (0 : ℝ) ≤ 2 * (k : ℝ) - ((2 * q + 1 : ℕ) : ℝ) := by
            have : ((2 * q + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
              exact_mod_cast (show 2 * q + 1 ≤ 2 * k by omega)
            linarith
          rw [abs_of_nonneg hpos, Nat.choose_symm (by omega : k ≤ 2 * q + 1),
            Nat.cast_sub (by omega : k ≤ 2 * q + 1)]
          push_cast; ring
      rw [hleft, hright]
  rw [hsum_split, hhalf m (by omega)]
  ring

/-- Lower bound on the binomial mean absolute deviation: for every `t ≥ 1`,
`((t - 1).choose ((t - 1) / 2) : ℝ) / 2 ^ t ≥ 1 / (4 * √t)`. -/
theorem choose_pred_middle_div_two_pow_ge {t : ℕ} (ht : 1 ≤ t) :
    1 / (4 * Real.sqrt t) ≤ (((t - 1).choose ((t - 1) / 2) : ℝ) / (2 : ℝ) ^ t) := by
  by_cases ht1 : t = 1
  · subst ht1; norm_num
  by_cases ht2 : t = 2
  · subst ht2
    norm_num
    have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    exact inv_le_one_of_one_le₀ h1
  have ht3 : 3 ≤ t := by omega
  set p := t - 1
  set q := p / 2
  have hp2 : 2 ≤ p := by omega
  have hq1 : 1 ≤ q := by omega
  have hqp : q ≤ p - 1 := by omega
  have hst := (choose_bounds_stirling_sharp hq1 hqp).1
  -- Even `p = 2m` gives `H₂(q/p) = 1`; odd `p = 2m + 1` uses `C(2m+1, m) = C(2m+2, m+1) / 2`.
  rcases Nat.even_or_odd' p with ⟨m, hpeq | hpeq⟩
  · have hm : 1 ≤ m := by omega
    have hq_eq : q = m := by omega
    have hsub : p - q = m := by omega
    have hH : binEntropyBits ((q : ℝ) / (p : ℝ)) = 1 := by
      have : (q : ℝ) / (p : ℝ) = 1 / 2 := by
        rw [hq_eq, hpeq]; push_cast; field_simp
      rw [this, binEntropyBits_half]
    rw [hH, mul_one, Real.rpow_natCast, hsub, hq_eq, hpeq] at hst
    have ht_eq : t = 2 * m + 1 := by omega
    have hsq : Real.sqrt (((2 * m : ℕ) : ℝ) / (8 * (m : ℝ) * (m : ℝ))) =
        1 / (2 * Real.sqrt m) := by
      have hm_pos : (0 : ℝ) < m := by positivity
      have h1 : ((2 * m : ℕ) : ℝ) / (8 * (m : ℝ) * (m : ℝ)) = 1 / (4 * (m : ℝ)) := by
        push_cast; field_simp; ring
      rw [h1, Real.sqrt_div (by norm_num), Real.sqrt_one, Real.sqrt_mul (by norm_num),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsq] at hst
    have hpow : (2 : ℝ) ^ t = 2 * (2 : ℝ) ^ (2 * m) := by rw [ht_eq, pow_succ']
    rw [hpeq, hq_eq] at *
    calc
      1 / (4 * Real.sqrt t)
        ≤ 1 / (4 * Real.sqrt m) := by
          gcongr
          exact_mod_cast (by omega : m ≤ t)
      _ = (2 : ℝ) ^ (2 * m) * (1 / (2 * Real.sqrt m)) / (2 : ℝ) ^ t := by
          rw [hpow]; field_simp; ring
      _ ≤ ((2 * m).choose m : ℝ) / (2 : ℝ) ^ t := by
          have : 0 ≤ (2 : ℝ) ^ t := by positivity
          gcongr
  · have hm : 1 ≤ m := by omega
    have hq_eq : q = m := by omega
    have ht_eq : t = 2 * m + 2 := by omega
    have hmid : (2 * m + 1).choose m * 2 = (2 * m + 2).choose (m + 1) := by
      have h1 := Nat.choose_succ_succ (2 * m + 1) m
      have h2 : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
        rw [← Nat.choose_symm (by omega : m ≤ 2 * m + 1)]
        congr 1; omega
      linarith
    have hst' := (choose_bounds_stirling_sharp (p := 2 * m + 2) (q := m + 1)
      (by omega) (by omega)).1
    have hH' : binEntropyBits (((m + 1 : ℕ) : ℝ) / ((2 * m + 2 : ℕ) : ℝ)) = 1 := by
      have : ((m + 1 : ℕ) : ℝ) / ((2 * m + 2 : ℕ) : ℝ) = 1 / 2 := by
        push_cast; field_simp
      rw [this, binEntropyBits_half]
    have hsub' : 2 * m + 2 - (m + 1) = m + 1 := by omega
    rw [hH', mul_one, Real.rpow_natCast, hsub'] at hst'
    have hsq' : Real.sqrt (((2 * m + 2 : ℕ) : ℝ) /
        (8 * ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ))) =
        1 / (2 * Real.sqrt ((m + 1 : ℕ) : ℝ)) := by
      have hm1_pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
      have h1 : ((2 * m + 2 : ℕ) : ℝ) / (8 * ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) =
          1 / (4 * ((m + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp; ring
      rw [h1, Real.sqrt_div (by norm_num), Real.sqrt_one, Real.sqrt_mul (by norm_num),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsq'] at hst'
    have hcast : ((2 * m + 1).choose m : ℝ) = ((2 * m + 2).choose (m + 1) : ℝ) / 2 := by
      have : ((2 * m + 1).choose m : ℝ) * 2 = ((2 * m + 2).choose (m + 1) : ℝ) := by
        exact_mod_cast hmid
      linarith
    rw [hpeq, hq_eq, hcast]
    calc
      1 / (4 * Real.sqrt t)
        ≤ 1 / (4 * Real.sqrt ((m + 1 : ℕ) : ℝ)) := by
          gcongr
          exact_mod_cast (by omega : m + 1 ≤ t)
      _ = (2 : ℝ) ^ (2 * m + 2) * (1 / (2 * Real.sqrt ((m + 1 : ℕ) : ℝ))) / 2 / (2 : ℝ) ^ t := by
          rw [ht_eq]; field_simp; ring
      _ ≤ ((2 * m + 2).choose (m + 1) : ℝ) / 2 / (2 : ℝ) ^ t := by
          gcongr

/-! ### The folklore protocol `π_δ` for `Index_n` (`lem:proof-index-ub`) -/

/-- Deterministic one-way protocol for `Index_{m * t}` (= `chain_{m * t, 1}`) parameterized by
public randomness `(A, P)`: Alice transforms `X` into `Y(P(i)) = X(i) ⊕ A(i)`, sends the `m`
block majority bits `Z ∈ {0, 1}^m`, and Bob outputs `Z(P(σ) / t) ⊕ A(σ)`. -/
def indexDetProtocol (m t : ℕ) (ht : 0 < t)
    (A : Fin (m * t) → Bool) (P : Equiv.Perm (Fin (m * t))) :
    BlackboardProtocol 1 (fun _ => Fin (m * t) → Bool) (fun _ => Fin (m * t)) :=
  BlackboardProtocol.round (MsgTree.sendBits m
    (fun X j =>
      let Y := indexTransformString X A P
      majorityBit (fun r : Fin t => Y ⟨j.1 * t + r.1, by
        have hj := j.2; have hr := r.2
        have hmul : j.1 * t + t ≤ m * t := by
          have : (j.1 + 1) * t ≤ m * t := Nat.mul_le_mul_right t hj
          linarith
        omega⟩))
    (fun Z σ =>
      let j : Fin m := ⟨(P σ).1 / t, (Nat.div_lt_iff_lt_mul ht).mpr (P σ).2⟩
      BlackboardProtocol.finish (xor (Z j) (A σ))))

theorem indexDetProtocol_worstCaseCost (m t : ℕ) (ht : 0 < t)
    (A : Fin (m * t) → Bool) (P : Equiv.Perm (Fin (m * t))) :
    (indexDetProtocol m t ht A P).worstCaseCost = m := by
  have hle : (indexDetProtocol m t ht A P).worstCaseCost ≤ m := by
    rw [BlackboardProtocol.worstCaseCost_le_iff]
    intro x r
    simp [indexDetProtocol, MsgTree.transcript_length_sendBits, MsgTree.run_sendBits]
  have hge : m ≤ (indexDetProtocol m t ht A P).worstCaseCost := by
    let x0 : Fin 1 → Fin (m * t) → Bool := fun _ _ => false
    by_cases hmt : 0 < m * t
    · let r0 : Fin 1 → Fin (m * t) := fun _ => ⟨0, hmt⟩
      have hc := (indexDetProtocol m t ht A P).commAt_le_worstCaseCost x0 r0
      simpa [indexDetProtocol, MsgTree.transcript_length_sendBits, MsgTree.run_sendBits] using hc
    · have hm0 : m = 0 := by
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · rfl
        · exact (hmt (Nat.mul_pos hm ht)).elim
      omega
  exact le_antisymm hle hge

theorem indexDetProtocol_eval_eq_iff (m t : ℕ) (ht : 0 < t)
    (A : Fin (m * t) → Bool) (P : Equiv.Perm (Fin (m * t)))
    (X : Fin (m * t) → Bool) (σ : Fin (m * t)) :
    (indexDetProtocol m t ht A P).eval (fun _ => X) (fun _ => σ) = X σ ↔
      let Y := indexTransformString X A P
      let j : Fin m := ⟨(P σ).1 / t, (Nat.div_lt_iff_lt_mul ht).mpr (P σ).2⟩
      let block : Fin t → Bool := fun r => Y ⟨j.1 * t + r.1, by
        have hj := j.2; have hr := r.2
        have hmul : j.1 * t + t ≤ m * t := by
          have : (j.1 + 1) * t ≤ m * t := Nat.mul_le_mul_right t hj
          linarith
        omega⟩
      majorityBit block = Y (P σ) := by
  simp only [indexDetProtocol, BlackboardProtocol.eval_round, BlackboardProtocol.eval_finish,
    MsgTree.run_sendBits]
  have hY : indexTransformString X A P (P σ) = xor (X σ) (A σ) :=
    indexTransformString_apply X A P σ
  rw [hY]
  generalize majorityBit _ = b
  cases b <;> cases X σ <;> cases A σ <;> simp

/-- Public-coin folklore protocol `π_δ` for `Index_{m * t}` sampling `(A, P)` uniformly. -/
noncomputable def indexPubProtocol (m t : ℕ) (ht : 0 < t) :
    PMF (BlackboardProtocol 1 (fun _ => Fin (m * t) → Bool) (fun _ => Fin (m * t))) :=
  (uniformOfFintype ((Fin (m * t) → Bool) × Equiv.Perm (Fin (m * t)))).map
    fun ap => indexDetProtocol m t ht ap.1 ap.2

theorem indexPubProtocol_maxCost_le (m t : ℕ) (ht : 0 < t) :
    maxCost (blackboardRandomizedCost 1
      (fun _ => Fin (m * t) → Bool) (fun _ => Fin (m * t))).cost
      (indexPubProtocol m t ht) ≤ m := by
  refine maxCost_le_iff.mpr fun π hπ => ?_
  obtain ⟨ap, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hπ
  simp [indexDetProtocol_worstCaseCost]

private theorem blk_idx_lt {m t a b : ℕ} (ha : a < m) (hb : b < t) : a * t + b < m * t := by
  have := Nat.mul_le_mul_right t ha
  rw [Nat.succ_mul] at this
  omega

/-- Exact error probability formula for `indexPubProtocol`: on EVERY input `(X, σ)`,
`errorProb = 1 / 2 - (1 / (2 * t)) * E_{B ~ Unif({0, 1}^t)}[|2 * |B|_1 - t|]`. -/
theorem indexPubProtocol_errorProb_eq (m t : ℕ) (hm : 0 < m) (ht : 0 < t)
    (p : ChainInput (m * t) 1) :
    (blackboardRandomizedCost 1 (fun _ => Fin (m * t) → Bool) (fun _ => Fin (m * t))).errorProb
        (indexPubProtocol m t ht) (ChainRel (m * t) 1) p =
      1 / 2 - (1 / (2 * (t : ℝ))) *
        ∑ B : Fin t → Bool,
          (uniformOfFintype (Fin t → Bool) B).toReal *
            |2 * (popcount B : ℝ) - (t : ℝ)| := by
  classical
  have : NeZero (m * t) := ⟨(Nat.mul_pos hm ht).ne'⟩
  have hsucc :
      1 - (blackboardRandomizedCost 1 (fun _ => Fin (m * t) → Bool)
          (fun _ => Fin (m * t))).errorProb
        (indexPubProtocol m t ht) (ChainRel (m * t) 1) p =
      ((uniformOfFintype ((Fin (m * t) → Bool) × Fin (m * t))).toOuterMeasure
        { yk |
          let j : Fin m := ⟨yk.2.1 / t, (Nat.div_lt_iff_lt_mul ht).mpr yk.2.2⟩
          let block : Fin t → Bool := fun r => yk.1 ⟨j.1 * t + r.1, blk_idx_lt j.2 r.2⟩
          majorityBit block = yk.1 yk.2 }).toReal := by
    set C := blackboardRandomizedCost 1 (fun _ => Fin (m * t) → Bool) (fun _ => Fin (m * t))
    have hcomp := toOuterMeasure_toReal_add_compl (indexPubProtocol m t ht)
      { π | ChainRel (m * t) 1 p (C.eval π p) }
    have herr : C.errorProb (indexPubProtocol m t ht) (ChainRel (m * t) 1) p =
        ((indexPubProtocol m t ht).toOuterMeasure
          { π | ¬ChainRel (m * t) 1 p (C.eval π p) }).toReal := rfl
    have h1 : 1 - C.errorProb (indexPubProtocol m t ht) (ChainRel (m * t) 1) p =
        ((indexPubProtocol m t ht).toOuterMeasure
          { π | ChainRel (m * t) 1 p (C.eval π p) }).toReal := by
      rw [herr]
      have : { π | ¬ChainRel (m * t) 1 p (C.eval π p) } =
          { π | ChainRel (m * t) 1 p (C.eval π p) }ᶜ := rfl
      rw [this]; linarith
    rw [h1, indexPubProtocol, PMF.toOuterMeasure_map_apply]
    have hpre :
        (fun ap : (Fin (m * t) → Bool) × Equiv.Perm (Fin (m * t)) =>
            indexDetProtocol m t ht ap.1 ap.2) ⁻¹'
          { π | ChainRel (m * t) 1 p (C.eval π p) } =
        (fun ap : (Fin (m * t) → Bool) × Equiv.Perm (Fin (m * t)) =>
            (indexTransformString (p.1 0) ap.1 ap.2, ap.2 (p.2 0))) ⁻¹'
          { yk |
            let j : Fin m := ⟨yk.2.1 / t, (Nat.div_lt_iff_lt_mul ht).mpr yk.2.2⟩
            let block : Fin t → Bool := fun r => yk.1 ⟨j.1 * t + r.1, blk_idx_lt j.2 r.2⟩
            majorityBit block = yk.1 yk.2 } := by
      ext ⟨A, P⟩
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, C, blackboardRandomizedCost_eval]
      rw [chainRel_iff]
      have hfin1 : (∀ i : Fin 1, p.1 i (p.2 i) = (indexDetProtocol m t ht A P).eval p.1 p.2) ↔
          (indexDetProtocol m t ht A P).eval (fun _ => p.1 0) (fun _ => p.2 0) = p.1 0 (p.2 0) := by
        have hp1 : p.1 = fun _ => p.1 0 := funext fun i => by rw [Fin.eq_zero i]
        have hp2 : p.2 = fun _ => p.2 0 := funext fun i => by rw [Fin.eq_zero i]
        rw [← hp1, ← hp2]
        constructor
        · intro h; exact (h 0).symm
        · intro h i; rw [Fin.eq_zero i]; exact h.symm
      rw [hfin1, indexDetProtocol_eval_eq_iff]
    rw [hpre, ← PMF.toOuterMeasure_map_apply, indexTransform_uniform (p.1 0) (p.2 0)]
  -- Evaluate the uniform probability over `(Y, k) ∈ {0, 1}^{m*t} × Fin (m*t)` via `Fin m × Fin t`.
  have heval :
      ((uniformOfFintype ((Fin (m * t) → Bool) × Fin (m * t))).toOuterMeasure
        { yk |
          let j : Fin m := ⟨yk.2.1 / t, (Nat.div_lt_iff_lt_mul ht).mpr yk.2.2⟩
          let block : Fin t → Bool := fun r => yk.1 ⟨j.1 * t + r.1, blk_idx_lt j.2 r.2⟩
          majorityBit block = yk.1 yk.2 }).toReal =
      1 / 2 + (1 / (2 * (t : ℝ))) *
        ∑ B : Fin t → Bool,
          (uniformOfFintype (Fin t → Bool) B).toReal *
            |2 * (popcount B : ℝ) - (t : ℝ)| := by
    -- Reindex `Fin (m * t)` via `finProdFinEquiv : Fin m × Fin t ≃ Fin (m * t)`.
    let eIdx : Fin m × Fin t ≃ Fin (m * t) := finProdFinEquiv
    let splitY : (Fin (m * t) → Bool) ≃ (Fin m → Fin t → Bool) :=
      (Equiv.arrowCongr eIdx (Equiv.refl Bool)).symm.trans (Equiv.curry (Fin m) (Fin t) Bool)
    have hsplit_apply (Y : Fin (m * t) → Bool) (j : Fin m) (r : Fin t) :
        splitY Y j r = Y ⟨j.1 * t + r.1, blk_idx_lt j.2 r.2⟩ := by
      change Y (eIdx (j, r)) = _
      congr 1; ext
      simp only [eIdx, finProdFinEquiv]
      dsimp only [Equiv.coe_fn_mk]
      ring
    rw [toOuterMeasure_uniformOfFintype, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, ← div_eq_mul_inv]
    -- Count good `(Y, k)` by bijecting with `(blocks, j, r)` where `blocks j r = maj (blocks j)`.
    have hcard :
        ((Finset.univ.filter fun yk : (Fin (m * t) → Bool) × Fin (m * t) =>
            let j : Fin m := ⟨yk.2.1 / t, (Nat.div_lt_iff_lt_mul ht).mpr yk.2.2⟩
            let block : Fin t → Bool := fun r => yk.1 ⟨j.1 * t + r.1, blk_idx_lt j.2 r.2⟩
            majorityBit block = yk.1 yk.2).card : ℝ) =
        (m : ℝ) * (2 : ℝ) ^ ((m - 1) * t) *
          ∑ B : Fin t → Bool, (max (popcount B) (t - popcount B) : ℝ) := by
      have hcard_nat :
          (Finset.univ.filter fun yk : (Fin (m * t) → Bool) × Fin (m * t) =>
              let j : Fin m := ⟨yk.2.1 / t, (Nat.div_lt_iff_lt_mul ht).mpr yk.2.2⟩
              let block : Fin t → Bool := fun r => yk.1 ⟨j.1 * t + r.1, blk_idx_lt j.2 r.2⟩
              majorityBit block = yk.1 yk.2).card =
          ∑ j : Fin m, ∑ B : Fin t → Bool,
            2 ^ ((m - 1) * t) * max (popcount B) (t - popcount B) := by
        -- First biject with `((Fin m → Fin t → Bool) × (Fin m × Fin t))`
        have h1 :
            (Finset.univ.filter fun yk : (Fin (m * t) → Bool) × Fin (m * t) =>
                let j : Fin m := ⟨yk.2.1 / t, (Nat.div_lt_iff_lt_mul ht).mpr yk.2.2⟩
                let block : Fin t → Bool := fun r => yk.1 ⟨j.1 * t + r.1, blk_idx_lt j.2 r.2⟩
                majorityBit block = yk.1 yk.2).card =
            (Finset.univ.filter fun p : (Fin m → Fin t → Bool) × (Fin m × Fin t) =>
                p.1 p.2.1 p.2.2 = majorityBit (p.1 p.2.1)).card := by
          refine Finset.card_bij (fun yk _ => (splitY yk.1, eIdx.symm yk.2)) ?_ ?_ ?_
          · intro ⟨Y, k⟩ hk
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
            have he1 : (eIdx.symm k).1.1 = k.1 / t := rfl
            have he2 : (eIdx.symm k).2.1 = k.1 % t := rfl
            have hidx : (⟨(eIdx.symm k).1.1 * t + (eIdx.symm k).2.1, by
                rw [he1, he2, mul_comm, Nat.div_add_mod]; exact k.2⟩ : Fin (m * t)) = k := by
              apply Fin.ext
              change (eIdx.symm k).1.1 * t + (eIdx.symm k).2.1 = k.1
              rw [he1, he2, mul_comm, Nat.div_add_mod]
            have hblk : (splitY Y (eIdx.symm k).1) = (fun r : Fin t =>
                Y ⟨(k.1 / t) * t + r.1, blk_idx_lt ((Nat.div_lt_iff_lt_mul ht).mpr k.2) r.2⟩) := by
              funext r; rw [hsplit_apply]
              exact congrArg Y (Fin.ext (by change (eIdx.symm k).1.1 * t + r.1 = _; rw [he1]))
            rw [hsplit_apply, hidx, hblk]
            exact hk.symm
          · intro a _ b _ h
            exact Prod.ext (splitY.injective (Prod.mk.inj h).1)
              (eIdx.symm.injective (Prod.mk.inj h).2)
          · intro ⟨bs, ⟨j, r⟩⟩ hp
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
            refine ⟨(splitY.symm bs, eIdx (j, r)), ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              have hval : (eIdx (j, r)).1 = j.1 * t + r.1 := by
                simp only [eIdx, finProdFinEquiv]; dsimp only [Equiv.coe_fn_mk]; ring
              have hdiv : (eIdx (j, r)).1 / t = j.1 := by
                rw [hval, mul_comm, Nat.mul_add_div ht, Nat.div_eq_of_lt r.2, add_zero]
              have hfin : eIdx (j, r) = ⟨j.1 * t + r.1, blk_idx_lt j.2 r.2⟩ := Fin.ext hval
              have hev : splitY.symm bs (eIdx (j, r)) = bs j r := by
                have h1 := congrFun (congrFun (splitY.apply_symm_apply bs) j) r
                rw [hfin]
                exact (hsplit_apply (splitY.symm bs) j r).symm.trans h1
              have hblk : (fun r' : Fin t =>
                  splitY.symm bs ⟨((eIdx (j, r)).1 / t) * t + r'.1,
                    blk_idx_lt (by rw [hdiv]; exact j.2) r'.2⟩) = bs j := by
                funext r'
                have h1 := congrFun (congrFun (splitY.apply_symm_apply bs) j) r'
                simpa [hsplit_apply, hdiv] using h1
              rw [hev, hblk]
              exact hp.symm
            · simp
        rw [h1]
        -- Partition by `(j, B = bs j)`
        rw [Finset.card_filter, Fintype.sum_prod_type_right, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun j _ => ?_
        -- Group outer sum over `bs` by `bs j = B`
        have hswap :
            ∑ r : Fin t, ∑ bs : Fin m → Fin t → Bool,
              (if bs j r = majorityBit (bs j) then 1 else 0) =
            ∑ B : Fin t → Bool,
              ∑ bs ∈ Finset.univ.filter (fun bs : Fin m → Fin t → Bool => bs j = B),
              ∑ r : Fin t, (if bs j r = majorityBit (bs j) then 1 else 0) := by
          rw [Finset.sum_comm]
          have hpart := Finset.sum_fiberwise_of_maps_to
            (s := (Finset.univ : Finset (Fin m → Fin t → Bool)))
            (t := (Finset.univ : Finset (Fin t → Bool)))
            (g := fun bs => bs j) (fun _ _ => Finset.mem_univ _)
            (fun bs => ∑ r : Fin t, if bs j r = majorityBit (bs j) then 1 else 0)
          exact hpart.symm
        rw [hswap]
        refine Finset.sum_congr rfl fun B _ => ?_
        have hinner :
            ∑ bs ∈ Finset.univ.filter (fun bs : Fin m → Fin t → Bool => bs j = B),
              ∑ r : Fin t, (if bs j r = majorityBit (bs j) then 1 else 0) =
            (Finset.univ.filter (fun bs : Fin m → Fin t → Bool => bs j = B)).card *
              max (popcount B) (t - popcount B) := by
          have hconst : ∀ bs ∈ Finset.univ.filter (fun bs : Fin m → Fin t → Bool => bs j = B),
              ∑ r : Fin t, (if bs j r = majorityBit (bs j) then 1 else 0) =
                max (popcount B) (t - popcount B) := by
            intro bs hbs
            have hEq : bs j = B := (Finset.mem_filter.mp hbs).2
            rw [hEq, ← Finset.card_filter, card_eq_majorityBit]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
        rw [hinner]
        -- Cardinality of `{bs : Fin m → Fin t → Bool | bs j = B}` is `2 ^ ((m - 1) * t)`
        have hfib : (Finset.univ.filter (fun bs : Fin m → Fin t → Bool => bs j = B)).card =
            2 ^ ((m - 1) * t) := by
          let e : { bs : Fin m → Fin t → Bool // bs j = B } ≃
              ({ i : Fin m // i ≠ j } → Fin t → Bool) :=
            { toFun := fun bs i => bs.1 i.1
              invFun := fun f => ⟨fun i => if hi : i = j then B else f ⟨i, hi⟩, by simp⟩
              left_inv := fun ⟨bs, hbs⟩ => by
                ext i r; by_cases hi : i = j <;> simp [hi, hbs]
              right_inv := fun f => by ext ⟨i, hi⟩ r; simp [hi] }
          rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun,
            Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
            Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq,
            ← pow_mul, mul_comm]
        rw [hfib]
      have hcast :
          ((∑ j : Fin m, ∑ B : Fin t → Bool,
              2 ^ ((m - 1) * t) * max (popcount B) (t - popcount B) : ℕ) : ℝ) =
          (m : ℝ) * (2 : ℝ) ^ ((m - 1) * t) *
            ∑ B : Fin t → Bool, (max (popcount B) (t - popcount B) : ℝ) := by
        have hmax_cast (B : Fin t → Bool) :
            ((max (popcount B) (t - popcount B) : ℕ) : ℝ) =
              max (popcount B : ℝ) ((t : ℝ) - (popcount B : ℝ)) := by
          have hle : popcount B ≤ t := by
            calc
              popcount B ≤ (Finset.univ : Finset (Fin t)).card := Finset.card_filter_le _ _
              _ = t := Fintype.card_fin t
          rw [Nat.cast_max, Nat.cast_sub hle]
        push_cast
        simp_rw [← Nat.cast_max, hmax_cast]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        simp_rw [← Finset.mul_sum]
        ring
      rw [hcard_nat, hcast]
    have hfilt_eq :
        (Finset.univ.filter fun x : (Fin (m * t) → Bool) × Fin (m * t) =>
          x ∈ { yk |
            let j : Fin m := ⟨yk.2.1 / t, (Nat.div_lt_iff_lt_mul ht).mpr yk.2.2⟩
            let block : Fin t → Bool := fun r => yk.1 ⟨j.1 * t + r.1, blk_idx_lt j.2 r.2⟩
            majorityBit block = yk.1 yk.2 }) =
        Finset.univ.filter fun yk : (Fin (m * t) → Bool) × Fin (m * t) =>
          let j : Fin m := ⟨yk.2.1 / t, (Nat.div_lt_iff_lt_mul ht).mpr yk.2.2⟩
          let block : Fin t → Bool := fun r => yk.1 ⟨j.1 * t + r.1, blk_idx_lt j.2 r.2⟩
          majorityBit block = yk.1 yk.2 := by
      ext yk; simp
    rw [hfilt_eq, hcard, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul]
    have hpow_split : (2 : ℝ) ^ (m * t) = (2 : ℝ) ^ ((m - 1) * t) * (2 : ℝ) ^ t := by
      rw [← pow_add]
      congr 1
      have h1 : (m - 1) * t + t = (m - 1 + 1) * t := by ring
      rw [h1, Nat.sub_add_cancel hm]
    have hsum_mad :
        ∑ B : Fin t → Bool, (max (popcount B) (t - popcount B) : ℝ) =
          (t : ℝ) / 2 * (2 : ℝ) ^ t +
          (1 / 2) * ∑ B : Fin t → Bool, |2 * (popcount B : ℝ) - (t : ℝ)| := by
      have h2 : 2 * ∑ B : Fin t → Bool, (max (popcount B) (t - popcount B) : ℝ) =
          (t : ℝ) * (2 : ℝ) ^ t +
            ∑ B : Fin t → Bool, |2 * (popcount B : ℝ) - (t : ℝ)| := by
        rw [Finset.mul_sum]
        simp_rw [two_mul_max_popcount]
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        ring
      linarith
    have hunif_B :
        ∑ B : Fin t → Bool,
          (uniformOfFintype (Fin t → Bool) B).toReal * |2 * (popcount B : ℝ) - (t : ℝ)| =
        (∑ B : Fin t → Bool, |2 * (popcount B : ℝ) - (t : ℝ)|) / (2 : ℝ) ^ t := by
      simp_rw [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
        ← Finset.mul_sum, div_eq_mul_inv, mul_comm]
    rw [hpow_split, hsum_mad, hunif_B]
    have hm_ne : (m : ℝ) ≠ 0 := by positivity
    have ht_ne : (t : ℝ) ≠ 0 := by positivity
    have h2t_ne : (2 : ℝ) ^ t ≠ 0 := by positivity
    have h2mt_ne : (2 : ℝ) ^ ((m - 1) * t) ≠ 0 := by positivity
    field_simp
  linarith

/-- **Lemma A.3** (`lem:proof-index-ub`, anti-concentration version following `index-ub.tex:88-92`):
for any `m, t ≥ 1` and `c ≥ 0` with `c = 0 ∨ 4 ≤ c² * t`, `indexPubProtocol m t` communicates
`m` bits and solves `Index_{m * t}` with success probability at least `1/2 + c (1 - 2 c) / √t`
(i.e. error probability at most `1/2 - c (1 - 2 c) / √t`). -/
theorem indexPubProtocol_solves_antiConc (m t : ℕ) (hm : 0 < m) (ht : 0 < t)
    {c : ℝ} (hc0 : 0 ≤ c) (hct : c = 0 ∨ 4 ≤ c ^ 2 * (t : ℝ)) :
    (blackboardRandomizedCost 1 (fun _ => Fin (m * t) → Bool) (fun _ => Fin (m * t))).Solves
      (indexPubProtocol m t ht) (1 / 2 - c * (1 - 2 * c) / Real.sqrt t)
      (ChainRel (m * t) 1) (ChainPromise (m * t) 1) := by
  classical
  intro p _
  rw [indexPubProtocol_errorProb_eq m t hm ht p]
  have hanti := binomial_anti_concentration (t := t) hc0 hct
  let E : Set (Fin t → Bool) :=
    { B | c * Real.sqrt t ≤ |(popcount B : ℝ) - (t : ℝ) / 2| }
  have hE_ge : 1 - 2 * c ≤ ((uniformOfFintype (Fin t → Bool)).toOuterMeasure E).toReal := by
    have hcomp := toOuterMeasure_toReal_add_compl (uniformOfFintype (Fin t → Bool)) E
    have hEc : Eᶜ = { B | |(popcount B : ℝ) - (t : ℝ) / 2| < c * Real.sqrt t } := by
      ext B; simp [E]
    rw [hEc] at hcomp
    linarith
  have hsum_ge :
      2 * c * Real.sqrt t * (1 - 2 * c) ≤
        ∑ B : Fin t → Bool,
          (uniformOfFintype (Fin t → Bool) B).toReal *
            |2 * (popcount B : ℝ) - (t : ℝ)| := by
    have hterm (B : Fin t → Bool) :
        (if B ∈ E then 2 * c * Real.sqrt t else 0) ≤ |2 * (popcount B : ℝ) - (t : ℝ)| := by
      split_ifs with hB
      · have h2 : |2 * (popcount B : ℝ) - (t : ℝ)| =
            2 * |(popcount B : ℝ) - (t : ℝ) / 2| := by
          rw [show (2 * (popcount B : ℝ) - (t : ℝ)) = 2 * ((popcount B : ℝ) - (t : ℝ) / 2) by ring,
            abs_mul, abs_of_pos two_pos]
        rw [h2]
        have hB' : c * Real.sqrt t ≤ |(popcount B : ℝ) - (t : ℝ) / 2| := hB
        linarith
      · exact abs_nonneg _
    have hsum1 :
        ∑ B : Fin t → Bool,
          (uniformOfFintype (Fin t → Bool) B).toReal *
            (if B ∈ E then 2 * c * Real.sqrt t else 0) ≤
        ∑ B : Fin t → Bool,
          (uniformOfFintype (Fin t → Bool) B).toReal *
            |2 * (popcount B : ℝ) - (t : ℝ)| :=
      Finset.sum_le_sum fun B _ => mul_le_mul_of_nonneg_left (hterm B) ENNReal.toReal_nonneg
    have hsumE :
        ∑ B : Fin t → Bool,
          (uniformOfFintype (Fin t → Bool) B).toReal *
            (if B ∈ E then 2 * c * Real.sqrt t else 0) =
        2 * c * Real.sqrt t * ((uniformOfFintype (Fin t → Bool)).toOuterMeasure E).toReal := by
      have h1 : ∀ B : Fin t → Bool,
          (uniformOfFintype (Fin t → Bool) B).toReal *
            (if B ∈ E then 2 * c * Real.sqrt t else 0) =
          (2 * c * Real.sqrt t) *
            (if B ∈ E then (uniformOfFintype (Fin t → Bool) B).toReal else 0) := by
        intro B; split_ifs <;> ring
      simp_rw [h1, ← Finset.mul_sum]
      congr 1
      rw [toOuterMeasure_uniformOfFintype, ENNReal.toReal_mul, ENNReal.toReal_natCast,
        ENNReal.toReal_inv, ENNReal.toReal_natCast]
      simp_rw [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    rw [hsumE] at hsum1
    have hmul : 2 * c * Real.sqrt t * (1 - 2 * c) ≤
        2 * c * Real.sqrt t * ((uniformOfFintype (Fin t → Bool)).toOuterMeasure E).toReal :=
      mul_le_mul_of_nonneg_left hE_ge (by positivity)
    exact hmul.trans hsum1
  have hdiv : c * (1 - 2 * c) / Real.sqrt t ≤
      (1 / (2 * (t : ℝ))) *
        ∑ B : Fin t → Bool,
          (uniformOfFintype (Fin t → Bool) B).toReal *
            |2 * (popcount B : ℝ) - (t : ℝ)| := by
    have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht
    have hsq : Real.sqrt t * Real.sqrt t = (t : ℝ) := Real.mul_self_sqrt ht_pos.le
    calc
      c * (1 - 2 * c) / Real.sqrt t
        = (1 / (2 * (t : ℝ))) * (2 * c * Real.sqrt t * (1 - 2 * c)) := by
          have hs_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht_pos).ne'
          field_simp
          rw [Real.sq_sqrt ht_pos.le]
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum_ge (by positivity)
  linarith

/-- **Lemma A.3** (`lem:proof-index-ub`, unconditional all-`t` version): for EVERY `m, t ≥ 1`,
`indexPubProtocol m t` communicates `m` bits and solves `Index_{m * t}` with success probability
at least `1 / 2 + 1 / (4 * √t)` (error probability at most `1 / 2 - 1 / (4 * √t)`). -/
theorem indexPubProtocol_solves (m t : ℕ) (hm : 0 < m) (ht : 0 < t) :
    (blackboardRandomizedCost 1 (fun _ => Fin (m * t) → Bool) (fun _ => Fin (m * t))).Solves
      (indexPubProtocol m t ht) (1 / 2 - 1 / (4 * Real.sqrt t))
      (ChainRel (m * t) 1) (ChainPromise (m * t) 1) := by
  classical
  intro p _
  rw [indexPubProtocol_errorProb_eq m t hm ht p]
  have hmad :
      ∑ B : Fin t → Bool,
        (uniformOfFintype (Fin t → Bool) B).toReal *
          |2 * (popcount B : ℝ) - (t : ℝ)| =
      2 * (t : ℝ) * (((t - 1).choose ((t - 1) / 2) : ℝ) / (2 : ℝ) ^ t) := by
    have hunif :
        ∑ B : Fin t → Bool,
          (uniformOfFintype (Fin t → Bool) B).toReal *
            |2 * (popcount B : ℝ) - (t : ℝ)| =
        (∑ B : Fin t → Bool, |2 * (popcount B : ℝ) - (t : ℝ)|) / (2 : ℝ) ^ t := by
      simp_rw [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
        ← Finset.mul_sum, div_eq_mul_inv, mul_comm]
    rw [hunif]
    have hgroup :
        ∑ B : Fin t → Bool, |2 * (popcount B : ℝ) - (t : ℝ)| =
          ∑ k ∈ Finset.range (t + 1), |2 * (k : ℝ) - (t : ℝ)| * (t.choose k : ℝ) := by
      have hpart := Finset.sum_fiberwise_of_maps_to
        (s := (Finset.univ : Finset (Fin t → Bool)))
        (t := Finset.range (t + 1))
        (g := fun B : Fin t → Bool => popcount B)
        (fun B _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by
          calc
            popcount B ≤ (Finset.univ : Finset (Fin t)).card := Finset.card_filter_le _ _
            _ = t := Fintype.card_fin t)))
        (fun B => |2 * (popcount B : ℝ) - (t : ℝ)|)
      rw [← hpart]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hconst : ∀ B ∈ Finset.univ.filter (fun B : Fin t → Bool => popcount B = k),
          |2 * (popcount B : ℝ) - (t : ℝ)| = |2 * (k : ℝ) - (t : ℝ)| := fun B hB => by
        rw [(Finset.mem_filter.mp hB).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, card_popcount_eq, mul_comm]
    rw [hgroup, sum_abs_two_mul_sub_choose t ht]
    ring
  rw [hmad]
  have hge := choose_pred_middle_div_two_pow_ge ht
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht
  have hcancel :
      (1 / (2 * (t : ℝ))) * (2 * (t : ℝ) * (((t - 1).choose ((t - 1) / 2) : ℝ) / (2 : ℝ) ^ t)) =
      ((t - 1).choose ((t - 1) / 2) : ℝ) / (2 : ℝ) ^ t := by
    field_simp
  rw [hcancel]
  linarith

/-- Complexity-bound statement of **Lemma A.3** (`lem:proof-index-ub`): for `n = m * t` with
`m, t ≥ 1` and `δ = 1 / √t`, `chainRandCC n 1 (1/2 - δ/4) ≤ m` (`= n δ²`). -/
theorem index_randCC_upper_bound (m t : ℕ) (hm : 0 < m) (ht : 0 < t) :
    chainRandCC (m * t) 1 (1 / 2 - 1 / (4 * Real.sqrt t)) ≤ m := by
  rw [chainRandCC_eq]
  exact (RandomizedCost.ecomplexity_le_maxCost
    (indexPubProtocol_solves m t hm ht)).trans (indexPubProtocol_maxCost_le m t ht)

private def padIndexDet {m t n : ℕ} (hmt : m * t ≤ n) (P : Equiv.Perm (Fin n)) (c : Bool)
    (π : BlackboardProtocol 1 (fun _ => Fin (m * t) → Bool) (fun _ => Fin (m * t))) :
    BlackboardProtocol 1 (fun _ => Fin n → Bool) (fun _ => Fin n) :=
  BlackboardProtocol.round (MsgTree.map
    (fun X j => X (P.symm ⟨j.1, j.2.trans_le hmt⟩))
    (fun next σ => BlackboardProtocol.finish
      (if h : (P σ).1 < m * t then (next ⟨(P σ).1, h⟩).eval Fin.elim0 Fin.elim0 else c))
    π)

private theorem padIndexDet_worstCaseCost_le {m t n : ℕ} (hm : 0 < m) (ht : 0 < t)
    (hmt : m * t ≤ n) (P : Equiv.Perm (Fin n)) (c : Bool)
    (π : BlackboardProtocol 1 (fun _ => Fin (m * t) → Bool) (fun _ => Fin (m * t))) :
    (padIndexDet hmt P c π).worstCaseCost ≤ π.worstCaseCost := by
  rw [BlackboardProtocol.worstCaseCost_le_iff]; intro x r
  dsimp only [padIndexDet]
  erw [BlackboardProtocol.commAt_round, MsgTree.transcript_map, MsgTree.run_map,
    BlackboardProtocol.commAt_finish]
  rw [add_zero]
  have hmsg := π.messagesAt_length_le_commAt (fun _ j => x 0 (P.symm ⟨j.1, j.2.trans_le hmt⟩))
    (fun _ => ⟨0, Nat.mul_pos hm ht⟩) 0
  erw [BlackboardProtocol.messagesAt_zero] at hmsg
  exact hmsg.trans (π.commAt_le_worstCaseCost _ _)

private theorem padIndexDet_eval {m t n : ℕ} (hmt : m * t ≤ n) (P : Equiv.Perm (Fin n)) (c : Bool)
    (π : BlackboardProtocol 1 (fun _ => Fin (m * t) → Bool) (fun _ => Fin (m * t)))
    (x : Fin 1 → Fin n → Bool) (r : Fin 1 → Fin n) :
    (padIndexDet hmt P c π).eval x r =
      if h : (P (r 0)).1 < m * t then
        π.eval (fun _ j => x 0 (P.symm ⟨j.1, j.2.trans_le hmt⟩)) (fun _ => ⟨(P (r 0)).1, h⟩)
      else c := by
  dsimp only [padIndexDet]
  erw [BlackboardProtocol.eval_round, MsgTree.run_map, BlackboardProtocol.eval_finish]
  split_ifs with h
  · let tπ : MsgTree (Fin (m * t) → Bool)
        (Fin (m * t) → BlackboardProtocol 0 (fun _ => Fin (m * t) → Bool) (fun _ => Fin (m * t))) :=
      π
    let b := (tπ.run fun j => x 0 (P.symm ⟨j.1, j.2.trans_le hmt⟩)) ⟨(P (r 0)).1, h⟩
    have hb : b = BlackboardProtocol.finish b.down := by cases b; rfl
    have hev := BlackboardProtocol.eval_round
      (X := fun _ : Fin 1 => Fin (m * t) → Bool) (Rev := fun _ : Fin 1 => Fin (m * t))
      tπ (fun _ j => x 0 (P.symm ⟨j.1, j.2.trans_le hmt⟩)) (fun _ => ⟨(P (r 0)).1, h⟩)
    change b.eval Fin.elim0 Fin.elim0 =
      (BlackboardProtocol.round (X := fun _ : Fin 1 => Fin (m * t) → Bool)
        (Rev := fun _ : Fin 1 => Fin (m * t)) tπ).eval _ _
    rw [hev]
    change b.eval Fin.elim0 Fin.elim0 = b.eval _ _
    rw [hb, BlackboardProtocol.eval_finish, BlackboardProtocol.eval_finish]
  · rfl

private noncomputable def padIndexPub (m t n : ℕ) (ht : 0 < t) (hmt : m * t ≤ n) :
    PMF (BlackboardProtocol 1 (fun _ => Fin n → Bool) (fun _ => Fin n)) :=
  (uniformOfFintype (Equiv.Perm (Fin n))).bind fun P =>
    (uniformOfFintype Bool).bind fun c =>
      (indexPubProtocol m t ht).map (padIndexDet hmt P c)

private theorem padIndexPub_maxCost_le {m t n : ℕ} (hm : 0 < m) (ht : 0 < t) (hmt : m * t ≤ n) :
    maxCost (blackboardRandomizedCost 1 (fun _ => Fin n → Bool) (fun _ => Fin n)).cost
      (padIndexPub m t n ht hmt) ≤ m := by
  refine maxCost_le_iff.mpr fun π hπ => ?_
  simp only [padIndexPub, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hπ
  rcases hπ with ⟨P, _, c, _, π₀, hπ₀, rfl⟩
  rw [blackboardRandomizedCost_cost]
  have hle : ((blackboardRandomizedCost 1 (fun _ => Fin (m * t) → Bool)
      (fun _ => Fin (m * t))).cost π₀ : ℕ∞) ≤
      maxCost (blackboardRandomizedCost 1 (fun _ => Fin (m * t) → Bool)
        (fun _ => Fin (m * t))).cost (indexPubProtocol m t ht) := le_maxCost hπ₀
  rw [blackboardRandomizedCost_cost] at hle
  exact (Nat.cast_le.mpr (padIndexDet_worstCaseCost_le hm ht hmt P c π₀)).trans
    (hle.trans (indexPubProtocol_maxCost_le m t ht))

private theorem uniform_perm_eval_lt_prob {n : ℕ} (hn : 0 < n) (k : ℕ) (hk : k ≤ n) (σ : Fin n) :
    ((uniformOfFintype (Equiv.Perm (Fin n))).toOuterMeasure
      { P : Equiv.Perm (Fin n) | (P σ).1 < k }).toReal = (k : ℝ) / (n : ℝ) := by
  classical
  have hfiber (j₁ j₂ : Fin n) :
      (Finset.univ.filter fun P : Equiv.Perm (Fin n) => P σ = j₁).card =
        (Finset.univ.filter fun P : Equiv.Perm (Fin n) => P σ = j₂).card := by
    refine Finset.card_bij (fun P _ => Equiv.swap j₁ j₂ * P)
      (fun P hP => by simp_all [Equiv.Perm.mul_apply]) (fun _ _ _ _ h => mul_left_cancel h)
      (fun Q hQ => ⟨Equiv.swap j₁ j₂ * Q, by simp_all [Equiv.Perm.mul_apply],
        by simp [← mul_assoc]⟩)
  let c0 := (Finset.univ.filter fun P : Equiv.Perm (Fin n) => P σ = ⟨0, hn⟩).card
  have hsum_filt (S : Finset (Fin n)) :
      (Finset.univ.filter fun P : Equiv.Perm (Fin n) => P σ ∈ S).card = S.card * c0 := by
    have hpart := Finset.card_eq_sum_card_fiberwise (f := fun P : Equiv.Perm (Fin n) => P σ)
      (s := Finset.univ.filter fun P : Equiv.Perm (Fin n) => P σ ∈ S)
      (t := S) (fun _ hP => (Finset.mem_filter.mp hP).2)
    have hsub : ∀ j ∈ S, ((Finset.univ.filter fun P : Equiv.Perm (Fin n) => P σ ∈ S).filter
        fun P => P σ = j).card = c0 := fun j hj => by
      dsimp only [c0]
      rw [← hfiber j ⟨0, hn⟩]; congr 1; ext P
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hj, h⟩⟩
    rw [hpart, Finset.sum_congr rfl hsub, Finset.sum_const, smul_eq_mul]
  have hcard_mul : Fintype.card (Equiv.Perm (Fin n)) = n * c0 := by
    simpa [Fintype.card_fin] using hsum_filt Finset.univ
  have hjk : (Finset.univ.filter fun j : Fin n => j.1 < k).card = k := by
    have hbij : (Finset.univ.filter fun j : Fin n => j.1 < k).card = (Finset.range k).card :=
      Finset.card_bij (fun j _ => j.1) (fun j hj => by simpa using (Finset.mem_filter.mp hj).2)
        (fun _ _ _ _ h => Fin.ext h)
        (fun r hr => ⟨⟨r, (Finset.mem_range.mp hr).trans_le hk⟩,
          by simp [Finset.mem_range.mp hr], rfl⟩)
    rw [hbij, Finset.card_range]
  have hfilt_card : (Finset.univ.filter fun P : Equiv.Perm (Fin n) => (P σ).1 < k).card =
      k * c0 := by
    simpa [hjk] using hsum_filt (Finset.univ.filter fun j : Fin n => j.1 < k)
  rw [toOuterMeasure_uniformOfFintype, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, ← div_eq_mul_inv]
  change ((Finset.univ.filter fun P : Equiv.Perm (Fin n) => (P σ).1 < k).card : ℝ) /
    (Fintype.card (Equiv.Perm (Fin n)) : ℝ) = (k : ℝ) / (n : ℝ)
  rw [hfilt_card, hcard_mul]
  have hc0_pos : 0 < c0 := by
    by_contra h0; have : c0 = 0 := by omega
    rw [this, mul_zero] at hcard_mul; exact Fintype.card_ne_zero hcard_mul
  push_cast; have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hc0_ne : (c0 : ℝ) ≠ 0 := by positivity
  field_simp

private theorem padIndexPub_solves {m t n : ℕ} (hm : 0 < m) (ht : 0 < t) (hmt : m * t ≤ n) :
    (blackboardRandomizedCost 1 (fun _ => Fin n → Bool) (fun _ => Fin n)).Solves
      (padIndexPub m t n ht hmt) (1 / 2 - ((m * t : ℝ) / n) / (4 * Real.sqrt t))
      (ChainRel n 1) (ChainPromise n 1) := by
  classical
  intro p _
  have hn_pos : 0 < n := lt_of_lt_of_le (Nat.mul_pos hm ht) hmt
  let X := p.1 0; let σ := p.2 0
  let Bad : Set (BlackboardProtocol 1 (fun _ => Fin n → Bool) (fun _ => Fin n)) :=
    { π | ¬ChainRel n 1 p (π.eval p.1 p.2) }
  have herr_expand :
      (blackboardRandomizedCost 1 (fun _ => Fin n → Bool) (fun _ => Fin n)).errorProb
        (padIndexPub m t n ht hmt) (ChainRel n 1) p =
      ∑ P : Equiv.Perm (Fin n), (uniformOfFintype (Equiv.Perm (Fin n)) P).toReal *
        ∑ c : Bool, (uniformOfFintype Bool c).toReal *
          (((indexPubProtocol m t ht).map (padIndexDet hmt P c)).toOuterMeasure Bad).toReal := by
    simp only [RandomizedCost.errorProb, Cslib.Probability.PMF.errorProb,
      blackboardRandomizedCost_eval]
    change ((padIndexPub m t n ht hmt).toOuterMeasure Bad).toReal = _
    rw [padIndexPub, toOuterMeasure_bind_toReal]
    exact Finset.sum_congr rfl fun P _ => by rw [toOuterMeasure_bind_toReal]
  have hP_bound (P : Equiv.Perm (Fin n)) :
      ∑ c : Bool, (uniformOfFintype Bool c).toReal *
        (((indexPubProtocol m t ht).map (padIndexDet hmt P c)).toOuterMeasure Bad).toReal ≤
      if (P σ).1 < m * t then 1 / 2 - 1 / (4 * Real.sqrt t) else 1 / 2 := by
    split_ifs with hlt
    · have hc_bound (c : Bool) :
          (((indexPubProtocol m t ht).map (padIndexDet hmt P c)).toOuterMeasure Bad).toReal ≤
            1 / 2 - 1 / (4 * Real.sqrt t) := by
        rw [PMF.toOuterMeasure_map_apply]
        let X' : Fin (m * t) → Bool := fun j => X (P.symm ⟨j.1, j.2.trans_le hmt⟩)
        let σ' : Fin (m * t) := ⟨(P σ).1, hlt⟩
        let p' : ChainInput (m * t) 1 := (fun _ => X', fun _ => σ')
        have hsol := indexPubProtocol_solves m t hm ht p'
          (mem_chainPromise_iff.mpr ⟨X' σ', fun _ => rfl⟩)
        simp only [RandomizedCost.errorProb, Cslib.Probability.PMF.errorProb,
          blackboardRandomizedCost_eval] at hsol
        have hpre : padIndexDet hmt P c ⁻¹' Bad =
            { π | ¬ChainRel (m * t) 1 p' (π.eval p'.1 p'.2) } := by
          ext π
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, Bad, chainRel_iff,
            padIndexDet_eval hmt P c π p.1 p.2, Fin.forall_fin_one]
          change ¬(X σ = if h : (P σ).1 < m * t then
            π.eval (fun _ j => X (P.symm ⟨j.1, j.2.trans_le hmt⟩)) (fun _ => ⟨(P σ).1, h⟩)
            else c) ↔ ¬(X' σ' = π.eval p'.1 p'.2)
          simp only [hlt, ↓reduceDIte]
          have hX' : X' σ' = X σ := by
            dsimp only [X', σ']
            rw [show (⟨(P σ).1, hlt.trans_le hmt⟩ : Fin n) = P σ from Fin.ext rfl,
              Equiv.symm_apply_apply]
          rw [hX']
        rwa [hpre]
      calc ∑ c : Bool, (uniformOfFintype Bool c).toReal *
            (((indexPubProtocol m t ht).map (padIndexDet hmt P c)).toOuterMeasure Bad).toReal
          ≤ ∑ c : Bool, (uniformOfFintype Bool c).toReal * (1 / 2 - 1 / (4 * Real.sqrt t)) :=
            Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hc_bound c) (by positivity)
        _ = 1 / 2 - 1 / (4 * Real.sqrt t) := by rw [← Finset.sum_mul]; simp [uniformOfFintype_apply]
    · have hc_eq (c : Bool) :
          (((indexPubProtocol m t ht).map (padIndexDet hmt P c)).toOuterMeasure Bad).toReal =
            if c ≠ X σ then 1 else 0 := by
        rw [PMF.toOuterMeasure_map_apply]
        have hpre : padIndexDet hmt P c ⁻¹' Bad = if c ≠ X σ then Set.univ else ∅ := by
          ext π
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, Bad, chainRel_iff,
            padIndexDet_eval hmt P c π p.1 p.2, Fin.forall_fin_one]
          change ¬(X σ = if h : (P σ).1 < m * t then _ else c) ↔ _
          simp only [hlt, ↓reduceDIte]
          by_cases hc : c ≠ X σ <;> simp [hc, eq_comm]
        rw [hpre]; split_ifs
        · have hcompl := toOuterMeasure_toReal_add_compl (indexPubProtocol m t ht) Set.univ
          have hemp : ((indexPubProtocol m t ht).toOuterMeasure Set.univᶜ).toReal = 0 := by simp
          linarith
        · simp
      simp_rw [hc_eq]; rw [Fintype.sum_bool]
      cases X σ <;> simp [uniformOfFintype_apply]
  rw [herr_expand]
  calc _ ≤ ∑ P : Equiv.Perm (Fin n), (uniformOfFintype (Equiv.Perm (Fin n)) P).toReal *
          (if (P σ).1 < m * t then 1 / 2 - 1 / (4 * Real.sqrt t) else 1 / 2) :=
      Finset.sum_le_sum fun P _ => mul_le_mul_of_nonneg_left (hP_bound P) ENNReal.toReal_nonneg
    _ = 1 / 2 - ((uniformOfFintype (Equiv.Perm (Fin n))).toOuterMeasure
          { P : Equiv.Perm (Fin n) | (P σ).1 < m * t }).toReal / (4 * Real.sqrt t) := by
      have hrew (P : Equiv.Perm (Fin n)) : (uniformOfFintype (Equiv.Perm (Fin n)) P).toReal *
            (if (P σ).1 < m * t then 1 / 2 - 1 / (4 * Real.sqrt t) else 1 / 2) =
          (uniformOfFintype (Equiv.Perm (Fin n)) P).toReal * (1 / 2) -
            ((uniformOfFintype (Equiv.Perm (Fin n)) P).toReal *
              if P ∈ { P : Equiv.Perm (Fin n) | (P σ).1 < m * t } then 1 else 0) /
              (4 * Real.sqrt t) := by
        simp only [Set.mem_ofPred_eq]; split_ifs <;> ring
      simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div]
      rw [sum_toReal (uniformOfFintype (Equiv.Perm (Fin n))), one_mul,
        ← toOuterMeasure_toReal_eq_sum_ite]
    _ = 1 / 2 - ((m * t : ℝ) / n) / (4 * Real.sqrt t) := by
      rw [uniform_perm_eval_lt_prob hn_pos (m * t) hmt σ]; push_cast; rfl

/-- **Lemma A.3** (`lem:proof-index-ub`, `index-ub.tex:57-59`, general `n ≥ 1`, `δ ∈ [0, 1 / 2]`):
for any `n ≥ 1` and `δ ∈ [0, 1 / 2]` with `δ = 0 ∨ 1 ≤ n δ²`, there is a protocol for `Index_n`
communicating at most `⌊n δ²⌋ ≤ n δ²` bits with advantage at least `δ / 12` (`= Ω(δ)`). -/
theorem index_randCC_upper_bound_general (n : ℕ) (hn : 1 ≤ n) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) (hreg : δ = 0 ∨ 1 ≤ (n : ℝ) * δ ^ 2) :
    chainRandCC n 1 (1 / 2 - δ / 12) ≤ Nat.floor ((n : ℝ) * δ ^ 2) := by
  classical
  rw [chainRandCC_eq]
  rcases hreg with rfl | hreg
  · let μ0 : PMF (BlackboardProtocol 1 (fun _ => Fin n → Bool) (fun _ => Fin n)) :=
      (uniformOfFintype Bool).map fun c => BlackboardProtocol.const c
    have hsol0 : (blackboardRandomizedCost 1 (fun _ => Fin n → Bool) (fun _ => Fin n)).Solves
        μ0 (1 / 2 - 0 / 12) (ChainRel n 1) (ChainPromise n 1) := fun p _ => by
      simp only [RandomizedCost.errorProb, Cslib.Probability.PMF.errorProb,
        blackboardRandomizedCost_eval, sub_zero, zero_div, μ0, PMF.toOuterMeasure_map_apply]
      rw [show (fun c : Bool => (BlackboardProtocol.const c :
            BlackboardProtocol 1 (fun _ => Fin n → Bool) (fun _ => Fin n))) ⁻¹'
          { π | ¬ChainRel n 1 p (π.eval p.1 p.2) } = {!(p.1 0 (p.2 0))} from by
            ext c; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff,
              chainRel_iff, BlackboardProtocol.eval_const, Fin.forall_fin_one]
            cases p.1 0 (p.2 0) <;> cases c <;> simp,
        PMF.toOuterMeasure_apply_singleton, uniformOfFintype_apply, ENNReal.toReal_inv,
        ENNReal.toReal_natCast]
      norm_num
    have hcost0 : maxCost (blackboardRandomizedCost 1 (fun _ => Fin n → Bool)
        (fun _ => Fin n)).cost μ0 ≤ (Nat.floor ((n : ℝ) * (0 : ℝ) ^ 2) : ℕ∞) := by
      refine maxCost_le_iff.mpr fun π hπ => ?_
      obtain ⟨c, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hπ
      rw [blackboardRandomizedCost_cost, BlackboardProtocol.worstCaseCost_const]
      simp
    exact (RandomizedCost.ecomplexity_le_maxCost hsol0).trans hcost0
  · have hδ_pos : 0 < δ := lt_of_le_of_ne hδ0 fun h => by subst h; norm_num at hreg
    set t : ℕ := Nat.ceil (1 / δ ^ 2)
    have ht_pos : 0 < t := Nat.ceil_pos.mpr (by positivity)
    set m : ℕ := n / t
    have hm_pos : 0 < m :=
      Nat.div_pos (Nat.ceil_le.mpr ((div_le_iff₀ (sq_pos_of_pos hδ_pos)).mpr hreg)) ht_pos
    have hmt : m * t ≤ n := Nat.div_mul_le_self n t
    have hfrac_ge : (1 : ℝ) / 2 ≤ (m * t : ℝ) / (n : ℝ) := by
      have h1 : n < m * t + t := Nat.lt_div_mul_add (a := n) ht_pos
      have h2 : m * t + t ≤ 2 * (m * t) := by
        have hm1 : 1 ≤ m := hm_pos
        nlinarith [ht_pos]
      have h3r : (n : ℝ) ≤ 2 * ((m * t : ℝ)) := by exact_mod_cast (h1.trans_le h2).le
      exact (le_div_iff₀ (by positivity : (0 : ℝ) < n)).mpr (by linarith)
    have hadv_ge : δ / 12 ≤ ((m * t : ℝ) / (n : ℝ)) / (4 * Real.sqrt t) := by
      have hceil : (t : ℝ) < 1 / δ ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
      have hinv : (1 / δ ^ 2) * δ ^ 2 = 1 := one_div_mul_cancel (sq_pos_of_pos hδ_pos).ne'
      have htd1 : (t : ℝ) * δ ^ 2 < (1 / δ ^ 2 + 1) * δ ^ 2 :=
        mul_lt_mul_of_pos_right hceil (sq_pos_of_pos hδ_pos)
      have htd : (t : ℝ) * δ ^ 2 < 5 / 4 := by
        have : δ ^ 2 ≤ 1 / 4 := by nlinarith
        nlinarith [hinv]
      have hsq_le : (4 * Real.sqrt t * δ) ^ 2 ≤ 6 ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg t)]; nlinarith
      have h4sq : 4 * Real.sqrt t * δ ≤ 6 := by nlinarith [Real.sqrt_nonneg t]
      exact (le_div_iff₀ (by positivity)).mpr
        (by nlinarith [Real.sqrt_pos.mpr (by exact_mod_cast ht_pos : (0 : ℝ) < t)])
    have hsol : (blackboardRandomizedCost 1 (fun _ => Fin n → Bool) (fun _ => Fin n)).Solves
        (padIndexPub m t n ht_pos hmt) (1 / 2 - δ / 12) (ChainRel n 1) (ChainPromise n 1) :=
      (padIndexPub_solves hm_pos ht_pos hmt).mono (by linarith) subset_rfl
    have hm_le_floor : m ≤ Nat.floor ((n : ℝ) * δ ^ 2) := by
      apply Nat.le_floor
      have h1 : (m : ℝ) * (1 / δ ^ 2) ≤ (m : ℝ) * (t : ℝ) :=
        mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg m)
      have h2 : (m : ℝ) * (t : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmt
      have h3 : (m : ℝ) / δ ^ 2 ≤ (n : ℝ) := by simpa [div_eq_mul_inv] using h1.trans h2
      exact (div_le_iff₀ (sq_pos_of_pos hδ_pos)).mp h3
    exact (RandomizedCost.ecomplexity_le_maxCost hsol).trans
      ((padIndexPub_maxCost_le hm_pos ht_pos hmt).trans (Nat.cast_le.mpr hm_le_floor))

end Papers.arxiv_2404_07026
