module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Ao Chen, Gilad Gour, Xin Wang, Lei
   Zhang, Chenghong Zhu, "Physical Implementability for Reversible Magic State Manipulation",
   arXiv:2405.17356, https://arxiv.org/abs/2405.17356. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_17356.StochasticFormalism

import CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reversibility of Magic State Manipulation under `PWPq` Operations (Theorems 2 and 3)

Formalization of Section 4 (`thm:magic transfer`, `main.tex:705-839`, and `thm:reversible`,
`main.tex:590, 844-857`) of Yu-Ao Chen, Gilad Gour, Xin Wang, Lei Zhang, and Chenghong Zhu,
*Physical Implementability for Reversible Magic State Manipulation* (`arXiv:2405.17356`).

## Main definitions

* `IsAchievablePWPqRate`: achievability of an asymptotic exact conversion rate `r ≥ 0` from `ρ` to
  `σ` under `PWPq` operations (`main.tex:590`): `∃ n₀, ∀ n ≥ n₀, ∃ Λ_n ∈ PWPq, Λ_n(ρ^{⊗ n}) =
  σ^{⊗ ⌊r n⌋₊}`.
* `asymptoticPWPqRate`: the asymptotic exact magic transformation rate
  `R_{PWPq}(ρ → σ) = sup {r ≥ 0 | IsAchievablePWPqRate dA dB ρ σ r}`.

## Main results

* `exists_realColStochastic_mulVec_eq_iff`: column-stochastic transfer characterization for
  sum-one real vectors (`(∃ W, IsRealColStochastic W ∧ W *ᵥ p = q) ↔ ∑ |q| ≤ ∑ |p|`), proved via
  Farkas' lemma (`Matrix.exists_nonneg_mulVec_eq_iff`, `main.tex:713-769`).
* `exists_realColStochastic_mulVec_eq_constructive`: explicit block-matrix construction of the
  column-stochastic transfer matrix (`main.tex:772-839`).
* **Theorem 2 (`thm:magic transfer`, `main.tex:705-711`)**:
  - `exists_pwpq_map_iff_magicMana_le` (single odd-dimensional qudits),
  - `exists_pwpq_map_of_magicMana_le_constructive` (explicit construction),
  - `exists_tensor_pwpq_map_iff_magicMana_le` (composite odd-dimensional systems `⨂_i ℋ_{d_i}`).
* **Theorem 3 (`thm:reversible`, `main.tex:844-853`)**:
  - `asymptoticPWPqRate_eq`: for non-free magic states (`0 < ℳ(ρ)` and `0 < ℳ(σ)`),
    `R_{PWPq}(ρ → σ) = ℳ(ρ) / ℳ(σ)` (repaired from the inverted fraction `ℳ(σ) / ℳ(ρ)` printed
    at `main.tex:847`; see `asymptoticPWPqRate_ne_inverted_ratio` and
    `QutritMagicStates.counterexample_thm_reversible_inverted_ratio`).
  - `asymptoticPWPqRate_mul_symm`: reversibility `R_{PWPq}(ρ → σ) * R_{PWPq}(σ → ρ) = 1`.
  - `asymptoticPWPqRate_eq_zero_of_free_input` and `achievablePWPqRate_of_free_output`: boundary
    cases when one state has zero mana.
-/

public section

namespace Papers.arxiv_2405_17356

open Matrix Complex Cslib.Quantum
open scoped ComplexOrder

/-! ### Positive/negative part sums and real column-stochastic transfer -/

/-- Sum of positive parts `∑ u, max (p u) 0` of a real vector. -/
private def posPartSum {ι : Type*} [Fintype ι] (p : ι → ℝ) : ℝ :=
  ∑ u : ι, max (p u) 0

/-- Sum of negative parts `∑ u, max (-p u) 0` of a real vector. -/
private def negPartSum {ι : Type*} [Fintype ι] (p : ι → ℝ) : ℝ :=
  ∑ u : ι, max (-p u) 0

private theorem posPartSum_sub_negPartSum {ι : Type*} [Fintype ι] (p : ι → ℝ) :
    posPartSum p - negPartSum p = ∑ u : ι, p u := by
  simp only [posPartSum, negPartSum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rcases le_total 0 (p u) with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]

private theorem posPartSum_add_negPartSum {ι : Type*} [Fintype ι] (p : ι → ℝ) :
    posPartSum p + negPartSum p = ∑ u : ι, |p u| := by
  simp only [posPartSum, negPartSum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rcases le_total 0 (p u) with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), abs_of_nonneg h, add_zero]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), abs_of_nonpos h, zero_add]

private theorem negPartSum_nonneg {ι : Type*} [Fintype ι] (p : ι → ℝ) :
    0 ≤ negPartSum p :=
  Finset.sum_nonneg fun _ _ => le_max_right _ _

private theorem one_le_posPartSum {ι : Type*} [Fintype ι] {p : ι → ℝ} (hp : ∑ u, p u = 1) :
    1 ≤ posPartSum p := by
  linarith [posPartSum_sub_negPartSum p, negPartSum_nonneg p]

private theorem l1_le_iff_posPartSum_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    {p : ι → ℝ} {q : κ → ℝ} (hp : ∑ u, p u = 1) (hq : ∑ v, q v = 1) :
    ∑ v, |q v| ≤ ∑ u, |p u| ↔ posPartSum q ≤ posPartSum p := by
  have hp1 := posPartSum_sub_negPartSum p
  have hp2 := posPartSum_add_negPartSum p
  have hq1 := posPartSum_sub_negPartSum q
  have hq2 := posPartSum_add_negPartSum q
  constructor <;> intro h <;> linarith

private theorem l1_le_iff_negPartSum_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    {p : ι → ℝ} {q : κ → ℝ} (hp : ∑ u, p u = 1) (hq : ∑ v, q v = 1) :
    ∑ v, |q v| ≤ ∑ u, |p u| ↔ negPartSum q ≤ negPartSum p := by
  have hp1 := posPartSum_sub_negPartSum p
  have hp2 := posPartSum_add_negPartSum p
  have hq1 := posPartSum_sub_negPartSum q
  have hq2 := posPartSum_add_negPartSum q
  constructor <;> intro h <;> linarith

/-- **Column-stochastic transfer characterization (Proof 1 via Farkas' lemma, `main.tex:713-769`)**:
for real vectors `p` and `q` summing to `1`, there exists a real column-stochastic matrix `W` with
`W *ᵥ p = q` if and only if `∑ v, |q v| ≤ ∑ u, |p u|`. -/
theorem exists_realColStochastic_mulVec_eq_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    {p : ι → ℝ} {q : κ → ℝ} (hp : ∑ u, p u = 1) (hq : ∑ v, q v = 1) :
    (∃ W : Matrix κ ι ℝ, IsRealColStochastic W ∧ W *ᵥ p = q) ↔
      ∑ v, |q v| ≤ ∑ u, |p u| := by
  classical
  let A : Matrix (κ ⊕ ι) (κ × ι) ℝ := Matrix.of fun row col =>
    match row with
    | Sum.inl v => if v = col.1 then p col.2 else 0
    | Sum.inr u => if u = col.2 then 1 else 0
  let b : κ ⊕ ι → ℝ := Sum.elim q (fun _ => 1)
  have hsys : (∃ W : Matrix κ ι ℝ, IsRealColStochastic W ∧ W *ᵥ p = q) ↔
      (∃ x : κ × ι → ℝ, 0 ≤ x ∧ A *ᵥ x = b) := by
    constructor
    · rintro ⟨W, hW, hWp⟩
      refine ⟨fun c => W c.1 c.2, fun c => hW.nonneg c.1 c.2, ?_⟩
      ext row
      cases row with
      | inl v =>
        simp only [A, b, mulVec, dotProduct, Matrix.of_apply, Sum.elim_inl, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single v (fun v' _ hv' => Finset.sum_eq_zero fun u _ => by
          rw [ite_eq_right (Ne.symm hv'), zero_mul]) (by simp)]
        have hv : (∑ u : ι, W v u * p u) = q v := by
          have := congrFun hWp v
          simpa only [mulVec, dotProduct] using this
        rw [← hv]
        refine Finset.sum_congr rfl fun u _ => by rw [ite_eq_left rfl, mul_comm]
      | inr u =>
        simp only [A, b, mulVec, dotProduct, Matrix.of_apply, Sum.elim_inr, Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        rw [Finset.sum_eq_single u (fun u' _ hu' => Finset.sum_eq_zero fun v _ => by
          rw [ite_eq_right (Ne.symm hu'), zero_mul]) (by simp)]
        simpa only [ite_true, one_mul] using hW.colSum u
    · rintro ⟨x, hx, hAx⟩
      let W : Matrix κ ι ℝ := Matrix.of fun v u => x (v, u)
      refine ⟨W, ⟨fun v u => hx (v, u), fun u => ?_⟩, ?_⟩
      · have hu := congrFun hAx (Sum.inr u)
        simp only [A, b, mulVec, dotProduct, Matrix.of_apply, Sum.elim_inr,
          Fintype.sum_prod_type] at hu
        rw [Finset.sum_comm] at hu
        rw [Finset.sum_eq_single u (fun u' _ hu' => Finset.sum_eq_zero fun v _ => by
          rw [ite_eq_right (Ne.symm hu'), zero_mul]) (by simp)] at hu
        simpa only [W, Matrix.of_apply, ite_true, one_mul] using hu
      · ext v
        have hv := congrFun hAx (Sum.inl v)
        simp only [A, b, mulVec, dotProduct, Matrix.of_apply, Sum.elim_inl,
          Fintype.sum_prod_type] at hv
        rw [Finset.sum_eq_single v (fun v' _ hv' => Finset.sum_eq_zero fun u _ => by
          rw [ite_eq_right (Ne.symm hv'), zero_mul]) (by simp)] at hv
        simp only [W, mulVec, dotProduct, Matrix.of_apply]
        rw [← hv]
        refine Finset.sum_congr rfl fun u _ => by rw [ite_eq_left rfl, mul_comm]
  rw [hsys, Matrix.exists_nonneg_mulVec_eq_iff A b]
  have hvecMul (y : κ ⊕ ι → ℝ) (v : κ) (u : ι) :
      (y ᵥ* A) (v, u) = y (Sum.inl v) * p u + y (Sum.inr u) := by
    simp only [vecMul, dotProduct, A, Matrix.of_apply, Fintype.sum_sum_type]
    rw [Finset.sum_eq_single v (fun v' _ hv' => by rw [ite_eq_right hv', mul_zero]) (by simp)]
    rw [Finset.sum_eq_single u (fun u' _ hu' => by rw [ite_eq_right hu', mul_zero]) (by simp)]
    simp
  have hdot (y : κ ⊕ ι → ℝ) :
      y ⬝ᵥ b = (∑ v : κ, y (Sum.inl v) * q v) + ∑ u : ι, y (Sum.inr u) := by
    simp only [dotProduct, b, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_one]
  constructor
  · intro hfarkas
    let y : κ ⊕ ι → ℝ :=
      Sum.elim (fun v => if 0 ≤ q v then 0 else 1) (fun u => if 0 ≤ p u then 0 else -p u)
    have hyA : 0 ≤ y ᵥ* A := by
      intro ⟨v, u⟩
      rw [Pi.zero_apply, hvecMul]
      dsimp only [y, Sum.elim_inl, Sum.elim_inr]
      split_ifs with hq_v hp_u hp_u <;> linarith
    have hyb := hfarkas y hyA
    rw [hdot] at hyb
    have hq_term : (∑ v : κ, y (Sum.inl v) * q v) = -negPartSum q := by
      simp only [y, Sum.elim_inl, negPartSum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      split_ifs with h
      · rw [zero_mul, max_eq_right (neg_nonpos.mpr h), neg_zero]
      · rw [one_mul, max_eq_left (neg_nonneg.mpr (le_of_not_ge h)), neg_neg]
    have hp_term : (∑ u : ι, y (Sum.inr u)) = negPartSum p := by
      simp only [y, Sum.elim_inr, negPartSum]
      refine Finset.sum_congr rfl fun u _ => ?_
      split_ifs with h
      · rw [max_eq_right (neg_nonpos.mpr h)]
      · rw [max_eq_left (neg_nonneg.mpr (le_of_not_ge h))]
    rw [hq_term, hp_term] at hyb
    exact (l1_le_iff_negPartSum_le hp hq).mpr (by linarith)
  · intro hl1 y hyA
    have hκ_ne : (Finset.univ : Finset κ).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      rw [h, Finset.sum_empty] at hq
      norm_num at hq
    let r : κ → ℝ := fun v => y (Sum.inl v)
    let t : ι → ℝ := fun u => -y (Sum.inr u)
    have hrt : ∀ v u, t u ≤ r v * p u := fun v u => by
      have h := hyA (v, u)
      rw [Pi.zero_apply, hvecMul] at h
      dsimp only [r, t]
      linarith
    obtain ⟨v_min, _, hv_min⟩ := Finset.exists_min_image Finset.univ r hκ_ne
    obtain ⟨v_max, _, hv_max⟩ := Finset.exists_max_image Finset.univ r hκ_ne
    let r_min : ℝ := r v_min
    let r_max : ℝ := r v_max
    have hrm_le : r_min ≤ r_max := hv_min v_max (Finset.mem_univ _)
    have ht_le : ∑ u : ι, t u ≤ r_min * posPartSum p - r_max * negPartSum p := by
      simp only [posPartSum, negPartSum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun u _ => ?_
      rcases le_total 0 (p u) with h | h
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), mul_zero, sub_zero]
        exact hrt v_min u
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), mul_zero, zero_sub, mul_neg, neg_neg]
        exact hrt v_max u
    have hq_ge : r_min * posPartSum q - r_max * negPartSum q ≤ ∑ v : κ, r v * q v := by
      simp only [posPartSum, negPartSum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun v _ => ?_
      rcases le_total 0 (q v) with h | h
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), mul_zero, sub_zero]
        exact mul_le_mul_of_nonneg_right (hv_min v (Finset.mem_univ _)) h
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), mul_zero, zero_sub, mul_neg, neg_neg]
        exact mul_le_mul_of_nonpos_right (hv_max v (Finset.mem_univ _)) h
    have hpos_le : posPartSum q ≤ posPartSum p := (l1_le_iff_posPartSum_le hp hq).mp hl1
    have hdiff :
        (r_min * posPartSum q - r_max * negPartSum q) -
          (r_min * posPartSum p - r_max * negPartSum p) =
        (r_max - r_min) * (posPartSum p - posPartSum q) := by
      have hp1 : negPartSum p = posPartSum p - 1 := by linarith [posPartSum_sub_negPartSum p]
      have hq1 : negPartSum q = posPartSum q - 1 := by linarith [posPartSum_sub_negPartSum q]
      rw [hp1, hq1]
      ring
    have hdiff_nn : 0 ≤ (r_max - r_min) * (posPartSum p - posPartSum q) :=
      mul_nonneg (sub_nonneg.mpr hrm_le) (sub_nonneg.mpr hpos_le)
    rw [hdot]
    have htsum : (∑ u : ι, y (Sum.inr u)) = -∑ u : ι, t u := by
      simp only [t, Finset.sum_neg_distrib, neg_neg]
    rw [htsum]
    change 0 ≤ (∑ v : κ, r v * q v) + -∑ u : ι, t u
    linarith

/-- **Column-stochastic transfer (Proof 2 via explicit block-matrix construction,
`main.tex:772-839`)**: constructs an explicit column-stochastic matrix `W` with `W *ᵥ p = q`
whenever `∑ u, p u = 1`, `∑ v, q v = 1`, and `∑ v, |q v| ≤ ∑ u, |p u|`. -/
theorem exists_realColStochastic_mulVec_eq_constructive {ι κ : Type*} [Fintype ι] [Fintype κ]
    {p : ι → ℝ} {q : κ → ℝ} (hp : ∑ u, p u = 1) (hq : ∑ v, q v = 1)
    (hl1 : ∑ v, |q v| ≤ ∑ u, |p u|) :
    ∃ W : Matrix κ ι ℝ, IsRealColStochastic W ∧ W *ᵥ p = q := by
  classical
  by_cases hq_nn : ∀ v : κ, 0 ≤ q v
  · -- Case `l = 0` (`main.tex:836`): `q` has no negative entries; take `W_{v, u} = q_v`.
    refine ⟨Matrix.of fun v _ => q v, ⟨fun v _ => hq_nn v, fun _ => by simpa using hq⟩, ?_⟩
    ext v
    simp only [mulVec, dotProduct, Matrix.of_apply, ← Finset.mul_sum, hp, mul_one]
  · -- Case `l ≥ 1` (`main.tex:796-838`): pick a designated negative index `v₀` of `q`.
    push Not at hq_nn
    obtain ⟨v₀, hv₀⟩ := hq_nn
    set P : ℝ := posPartSum p
    set M : ℝ := negPartSum p
    set Q : ℝ := posPartSum q
    set N : ℝ := negPartSum q
    have hP_pos : 0 < P := lt_of_lt_of_le zero_lt_one (one_le_posPartSum hp)
    have hP_sub_M : P - M = 1 := by simpa [P, M, hp] using posPartSum_sub_negPartSum p
    have hQ_sub_N : Q - N = 1 := by simpa [Q, N, hq] using posPartSum_sub_negPartSum q
    have hQ_le_P : Q ≤ P := (l1_le_iff_posPartSum_le hp hq).mp hl1
    have hN_le_M : N ≤ M := (l1_le_iff_negPartSum_le hp hq).mp hl1
    have hN_ge_v₀ : -q v₀ ≤ N := by
      calc -q v₀ = max (-q v₀) 0 := (max_eq_left (by linarith)).symm
        _ ≤ ∑ v : κ, max (-q v) 0 :=
            Finset.single_le_sum (fun v _ => le_max_right (-q v) 0) (Finset.mem_univ v₀)
    have hN_pos : 0 < N := lt_of_lt_of_le (by linarith) hN_ge_v₀
    have hM_pos : 0 < M := lt_of_lt_of_le hN_pos hN_le_M
    -- Explicit matrix `W` matching `main.tex:804-814` and `main.tex:837`.
    let W : Matrix κ ι ℝ := Matrix.of fun v u =>
      if 0 ≤ p u then
        if 0 ≤ q v then q v / P
        else if v = v₀ then 1 - Q / P
        else 0
      else
        if 0 ≤ q v then 0
        else if v = v₀ then 1 - (N + q v₀) / M
        else (-q v) / M
    have hNhat_sum :
        (∑ v : κ, if 0 ≤ q v then 0 else if v = v₀ then 0 else (-q v)) = N + q v₀ := by
      have hdecomp : N = (∑ v : κ, if 0 ≤ q v then 0 else if v = v₀ then 0 else (-q v)) +
          (-q v₀) := by
        simp only [N, negPartSum]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v₀)]
        rw [add_comm]
        congr 1
        · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v₀)]
          have h0 : (if 0 ≤ q v₀ then (0 : ℝ) else if v₀ = v₀ then 0 else -q v₀) = 0 := by
            rw [ite_eq_right (not_le.mpr hv₀), ite_eq_left rfl]
          rw [h0, zero_add]
          refine Finset.sum_congr rfl fun v hv => ?_
          have hne : v ≠ v₀ := Finset.ne_of_mem_erase hv
          split_ifs with hq_v
          · exact max_eq_right (neg_nonpos.mpr hq_v)
          · exact max_eq_left (neg_nonneg.mpr (le_of_not_ge hq_v))
        · exact max_eq_left (by linarith)
      linarith
    have hNhat_nn : 0 ≤ N + q v₀ := by
      rw [← hNhat_sum]
      refine Finset.sum_nonneg fun v _ => ?_
      split_ifs with hq_v _
      · exact le_rfl
      · exact le_rfl
      · linarith
    have hNhat_le_M : N + q v₀ ≤ M := by linarith
    have hQ_sum : (∑ v : κ, if 0 ≤ q v then q v else 0) = Q := by
      simp only [Q, posPartSum]
      refine Finset.sum_congr rfl fun v _ => ?_
      split_ifs with h
      · exact (max_eq_left h).symm
      · exact (max_eq_right (le_of_not_ge h)).symm
    have hP_sum : (∑ u : ι, if 0 ≤ p u then p u else 0) = P := by
      simp only [P, posPartSum]
      refine Finset.sum_congr rfl fun u _ => ?_
      split_ifs with h
      · exact (max_eq_left h).symm
      · exact (max_eq_right (le_of_not_ge h)).symm
    have hM_sum : (∑ u : ι, if 0 ≤ p u then 0 else p u) = -M := by
      simp only [M, negPartSum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      split_ifs with h
      · rw [max_eq_right (neg_nonpos.mpr h), neg_zero]
      · rw [max_eq_left (neg_nonneg.mpr (le_of_not_ge h)), neg_neg]
    refine ⟨W, ⟨fun v u => ?_, fun u => ?_⟩, ?_⟩
    · -- Non-negativity of `W v u`
      dsimp only [W, Matrix.of_apply]
      split_ifs with hp_u hq_v hv hq_v hv
      · exact div_nonneg hq_v (le_of_lt hP_pos)
      · rw [sub_nonneg, div_le_one hP_pos]; exact hQ_le_P
      · exact le_rfl
      · exact le_rfl
      · rw [sub_nonneg, div_le_one hM_pos]; exact hNhat_le_M
      · exact div_nonneg (by linarith) (le_of_lt hM_pos)
    · -- Column sum `∑ v, W v u = 1`
      dsimp only [W, Matrix.of_apply]
      by_cases hp_u : 0 ≤ p u
      · simp_rw [ite_eq_left hp_u]
        have hsplit :
            (∑ v : κ, if 0 ≤ q v then q v / P else if v = v₀ then 1 - Q / P else 0) =
              (∑ v : κ, (if 0 ≤ q v then q v else 0) / P) + (1 - Q / P) := by
          have hstep :
              (∑ v : κ, if 0 ≤ q v then q v / P else if v = v₀ then 1 - Q / P else 0) =
                (∑ v : κ, (if 0 ≤ q v then q v else 0) / P) +
                  ∑ v : κ, if v = v₀ then 1 - Q / P else 0 := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun v _ => ?_
            by_cases hqv : 0 ≤ q v
            · have hne : v ≠ v₀ := fun heq => by subst heq; linarith
              simp [hqv, hne]
            · simp [hqv]
          rw [hstep, Finset.sum_ite_eq' Finset.univ v₀, ite_eq_left (Finset.mem_univ _)]
        rw [hsplit, ← Finset.sum_div, hQ_sum]
        ring
      · simp_rw [ite_eq_right hp_u]
        have hsplit :
            (∑ v : κ, if 0 ≤ q v then (0 : ℝ) else
              if v = v₀ then 1 - (N + q v₀) / M else (-q v) / M) =
            (∑ v : κ, (if 0 ≤ q v then (0 : ℝ) else if v = v₀ then 0 else -q v) / M) +
              (1 - (N + q v₀) / M) := by
          have hstep :
              (∑ v : κ, if 0 ≤ q v then (0 : ℝ) else
                if v = v₀ then 1 - (N + q v₀) / M else (-q v) / M) =
              (∑ v : κ, (if 0 ≤ q v then (0 : ℝ) else if v = v₀ then 0 else -q v) / M) +
                ∑ v : κ, if v = v₀ then 1 - (N + q v₀) / M else 0 := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun v _ => ?_
            by_cases hqv : 0 ≤ q v
            · have hne : v ≠ v₀ := fun heq => by subst heq; linarith
              simp [hqv, hne]
            · by_cases hv : v = v₀
              · subst hv; simp [hqv]
              · simp [hqv, hv]
          rw [hstep, Finset.sum_ite_eq' Finset.univ v₀, ite_eq_left (Finset.mem_univ _)]
        rw [hsplit, ← Finset.sum_div, hNhat_sum]
        ring
    · -- Matrix-vector equation `(W *ᵥ p) v = q v`
      ext v
      simp only [mulVec, dotProduct, W, Matrix.of_apply]
      by_cases hqv : 0 ≤ q v
      · have hterm (u : ι) :
            (if 0 ≤ p u then if 0 ≤ q v then q v / P else if v = v₀ then 1 - Q / P else 0
             else if 0 ≤ q v then 0 else if v = v₀ then 1 - (N + q v₀) / M else (-q v) / M) *
              p u = (q v / P) * (if 0 ≤ p u then p u else 0) := by
          by_cases hp_u : 0 ≤ p u <;> simp [hp_u, hqv]
        simp_rw [hterm, ← Finset.mul_sum, hP_sum]
        field_simp [ne_of_gt hP_pos]
      · by_cases hv : v = v₀
        · subst hv
          have hsum_eq :
              (∑ u : ι,
                (if 0 ≤ p u then if 0 ≤ q v then q v / P else if v = v then 1 - Q / P else 0
                 else if 0 ≤ q v then 0 else if v = v then 1 - (N + q v) / M else (-q v) / M) *
                  p u) =
              ∑ u : ι,
                ((1 - Q / P) * (if 0 ≤ p u then p u else 0) +
                  (1 - (N + q v) / M) * (if 0 ≤ p u then 0 else p u)) := by
            refine Finset.sum_congr rfl fun u _ => ?_
            by_cases hp_u : 0 ≤ p u
            · rw [ite_eq_left hp_u, ite_eq_right hqv, ite_eq_left rfl, ite_eq_left hp_u,
                ite_eq_left hp_u, mul_zero, add_zero]
            · rw [ite_eq_right hp_u, ite_eq_right hqv, ite_eq_left rfl, ite_eq_right hp_u,
                ite_eq_right hp_u, mul_zero, zero_add]
          rw [hsum_eq, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hP_sum, hM_sum]
          have h1 : (1 - Q / P) * P = P - Q := by field_simp [ne_of_gt hP_pos]
          have h2 : (1 - (N + q v) / M) * -M = -(M - (N + q v)) := by
            field_simp [ne_of_gt hM_pos]
          rw [h1, h2]
          linarith
        · have hterm (u : ι) :
              (if 0 ≤ p u then if 0 ≤ q v then q v / P else if v = v₀ then 1 - Q / P else 0
               else if 0 ≤ q v then 0 else if v = v₀ then 1 - (N + q v₀) / M else (-q v) / M) *
                p u = ((-q v) / M) * (if 0 ≤ p u then 0 else p u) := by
            by_cases hp_u : 0 ≤ p u <;> simp [hp_u, hqv, hv]
          simp_rw [hterm, ← Finset.mul_sum, hM_sum]
          field_simp [ne_of_gt hM_pos]

/-! ### Helper bridges between real and complex stochastic Wigner representations -/

/-- Lift a real column-stochastic matrix `W` to a complex column-stochastic matrix. -/
private theorem isColStochastic_map_ofReal {ι κ : Type*} [Fintype κ]
    {W : Matrix κ ι ℝ} (hW : IsRealColStochastic W) :
    IsColStochastic (W.map Complex.ofReal) := by
  refine ⟨fun v u => ?_, fun u => ?_⟩
  · simpa only [Matrix.map_apply] using Complex.zero_le_real.mpr (hW.nonneg v u)
  · simp only [Matrix.map_apply, ← Complex.ofReal_sum, hW.colSum u, Complex.ofReal_one]

/-- Extract a real column-stochastic matrix from a complex column-stochastic matrix via `re`. -/
private theorem isRealColStochastic_map_re {ι κ : Type*} [Fintype κ]
    {W : Matrix κ ι ℂ} (hW : IsColStochastic W) :
    IsRealColStochastic (W.map Complex.re) := by
  refine ⟨fun v u => ?_, fun u => ?_⟩
  · exact (Complex.le_def.mp (hW.nonneg v u)).1
  · have hsum := congrArg Complex.re (hW.colSum u)
    simpa only [Matrix.map_apply, Complex.re_sum, Complex.one_re] using hsum

/-! ### Theorem 2 (`thm:magic transfer`, `main.tex:705-711`) -/

/-- **Theorem 2 (`thm:magic transfer`, `main.tex:705-711`)**: for two odd-dimensional quantum states
`ρ` and `σ`, there exists a `PWPq` operation `𝒩` such that `𝒩(ρ) = σ` if and only if
`ℳ(σ) ≤ ℳ(ρ)`. -/
theorem exists_pwpq_map_iff_magicMana_le {dA dB : ℕ} [NeZero dA] [NeZero dB]
    (hdA : Odd dA) (hdB : Odd dB)
    {ρ : Matrix (ZMod dA) (ZMod dA) ℂ} {σ : Matrix (ZMod dB) (ZMod dB) ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    (∃ N : Matrix (ZMod dA) (ZMod dA) ℂ →ₗ[ℂ] Matrix (ZMod dB) (ZMod dB) ℂ,
        IsPWPq dA dB N ∧ N ρ = σ) ↔
      magicMana dB σ ≤ magicMana dA ρ := by
  let p : ZMod dA × ZMod dA → ℝ := fun u => (wignerFunc dA ρ u).re
  let q : ZMod dB × ZMod dB → ℝ := fun v => (wignerFunc dB σ v).re
  have hp_im : ∀ u, (wignerFunc dA ρ u).im = 0 := fun u => by
    rw [← stochasticWignerVec_apply]
    exact (stochasticWignerVec_real_iff_isHermitian hdA ρ).mpr hρ.posSemidef.isHermitian u
  have hq_im : ∀ v, (wignerFunc dB σ v).im = 0 := fun v => by
    rw [← stochasticWignerVec_apply]
    exact (stochasticWignerVec_real_iff_isHermitian hdB σ).mpr hσ.posSemidef.isHermitian v
  have hp_ofReal (u : ZMod dA × ZMod dA) : (p u : ℂ) = wignerFunc dA ρ u :=
    Complex.ext rfl (by simp [hp_im u])
  have hq_ofReal (v : ZMod dB × ZMod dB) : (q v : ℂ) = wignerFunc dB σ v :=
    Complex.ext rfl (by simp [hq_im v])
  have hp_sum : ∑ u, p u = 1 := by
    have h := congrArg Complex.re (sum_wignerFunc hdA ρ)
    rw [Complex.re_sum, hρ.trace_eq_one, Complex.one_re] at h
    exact h
  have hq_sum : ∑ v, q v = 1 := by
    have h := congrArg Complex.re (sum_wignerFunc hdB σ)
    rw [Complex.re_sum, hσ.trace_eq_one, Complex.one_re] at h
    exact h
  have hp_l1 : ∑ u, |p u| = wignerL1Norm dA ρ := by
    rw [wignerL1Norm_eq_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← hp_ofReal u, Complex.norm_real, Real.norm_eq_abs]
  have hq_l1 : ∑ v, |q v| = wignerL1Norm dB σ := by
    rw [wignerL1Norm_eq_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← hq_ofReal v, Complex.norm_real, Real.norm_eq_abs]
  have hl1_pos_ρ : 0 < wignerL1Norm dA ρ :=
    lt_of_lt_of_le zero_lt_one (one_le_wignerL1Norm hdA hρ.trace_eq_one)
  have hl1_pos_σ : 0 < wignerL1Norm dB σ :=
    lt_of_lt_of_le zero_lt_one (one_le_wignerL1Norm hdB hσ.trace_eq_one)
  have hmana_iff : magicMana dB σ ≤ magicMana dA ρ ↔ ∑ v, |q v| ≤ ∑ u, |p u| := by
    rw [magicMana_eq_logb, magicMana_eq_logb, hp_l1, hq_l1]
    exact Real.logb_le_logb (by norm_num) hl1_pos_σ hl1_pos_ρ
  rw [hmana_iff, ← exists_realColStochastic_mulVec_eq_iff hp_sum hq_sum]
  constructor
  · rintro ⟨N, hN, hNρ⟩
    have hW := (isPWPq_iff_colStochastic hdA hdB N).mp hN
    refine ⟨(stochasticWignerMatrix dA dB N).map Complex.re, isRealColStochastic_map_re hW, ?_⟩
    ext v
    have hv := congrFun (stochasticWignerMatrix_mulVec hdA N ρ) v
    rw [hNρ] at hv
    have hre := congrArg Complex.re hv
    simp only [mulVec, dotProduct, Matrix.map_apply, Complex.re_sum, Complex.mul_re,
      stochasticWignerVec_apply] at hre ⊢
    change ∑ i, (stochasticWignerMatrix dA dB N v i).re * (wignerFunc dA ρ i).re =
      (wignerFunc dB σ v).re
    rw [← hre]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [hp_im u, mul_zero, sub_zero]
  · rintro ⟨W, hW, hWp⟩
    let Wc : Matrix (ZMod dB × ZMod dB) (ZMod dA × ZMod dA) ℂ := W.map Complex.ofReal
    let N := ofStochasticWignerMatrix dA dB Wc
    have hWN : stochasticWignerMatrix dA dB N = Wc :=
      stochasticWignerMatrix_ofStochasticWignerMatrix hdA hdB Wc
    refine ⟨N, (isPWPq_iff_colStochastic hdA hdB N).mpr
      (by rw [hWN]; exact isColStochastic_map_ofReal hW), ?_⟩
    rw [eq_sum_wignerFunc_smul_phaseSpacePoint hdB (N ρ),
      eq_sum_wignerFunc_smul_phaseSpacePoint hdB σ]
    refine Finset.sum_congr rfl fun v _ => ?_
    congr 1
    have hv := congrFun (stochasticWignerMatrix_mulVec hdA N ρ) v
    rw [hWN] at hv
    rw [← stochasticWignerVec_apply dB (N ρ) v, ← hv]
    simp only [Wc, mulVec, dotProduct, Matrix.map_apply, stochasticWignerVec_apply]
    have hWv : (∑ u, W v u * p u) = q v := by
      have := congrFun hWp v
      simpa only [mulVec, dotProduct] using this
    rw [← hq_ofReal v, ← hWv, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun u _ => by rw [Complex.ofReal_mul, hp_ofReal u]

/-- Explicit constructive version of **Theorem 2 (`main.tex:772-839`)**, building the `PWPq`
operation directly from the block-matrix transfer construction without Farkas' lemma. -/
theorem exists_pwpq_map_of_magicMana_le_constructive {dA dB : ℕ} [NeZero dA] [NeZero dB]
    (hdA : Odd dA) (hdB : Odd dB)
    {ρ : Matrix (ZMod dA) (ZMod dA) ℂ} {σ : Matrix (ZMod dB) (ZMod dB) ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ)
    (hmana : magicMana dB σ ≤ magicMana dA ρ) :
    ∃ N : Matrix (ZMod dA) (ZMod dA) ℂ →ₗ[ℂ] Matrix (ZMod dB) (ZMod dB) ℂ,
      IsPWPq dA dB N ∧ N ρ = σ := by
  let p : ZMod dA × ZMod dA → ℝ := fun u => (wignerFunc dA ρ u).re
  let q : ZMod dB × ZMod dB → ℝ := fun v => (wignerFunc dB σ v).re
  have hp_im : ∀ u, (wignerFunc dA ρ u).im = 0 := fun u => by
    rw [← stochasticWignerVec_apply]
    exact (stochasticWignerVec_real_iff_isHermitian hdA ρ).mpr hρ.posSemidef.isHermitian u
  have hq_im : ∀ v, (wignerFunc dB σ v).im = 0 := fun v => by
    rw [← stochasticWignerVec_apply]
    exact (stochasticWignerVec_real_iff_isHermitian hdB σ).mpr hσ.posSemidef.isHermitian v
  have hp_ofReal (u : ZMod dA × ZMod dA) : (p u : ℂ) = wignerFunc dA ρ u :=
    Complex.ext rfl (by simp [hp_im u])
  have hq_ofReal (v : ZMod dB × ZMod dB) : (q v : ℂ) = wignerFunc dB σ v :=
    Complex.ext rfl (by simp [hq_im v])
  have hp_sum : ∑ u, p u = 1 := by
    have h := congrArg Complex.re (sum_wignerFunc hdA ρ)
    rw [Complex.re_sum, hρ.trace_eq_one, Complex.one_re] at h; exact h
  have hq_sum : ∑ v, q v = 1 := by
    have h := congrArg Complex.re (sum_wignerFunc hdB σ)
    rw [Complex.re_sum, hσ.trace_eq_one, Complex.one_re] at h; exact h
  have hl1 : ∑ v, |q v| ≤ ∑ u, |p u| := by
    have hp_l1 : ∑ u, |p u| = wignerL1Norm dA ρ := by
      rw [wignerL1Norm_eq_sum]
      exact Finset.sum_congr rfl fun u _ => by
        rw [← hp_ofReal u, Complex.norm_real, Real.norm_eq_abs]
    have hq_l1 : ∑ v, |q v| = wignerL1Norm dB σ := by
      rw [wignerL1Norm_eq_sum]
      exact Finset.sum_congr rfl fun v _ => by
        rw [← hq_ofReal v, Complex.norm_real, Real.norm_eq_abs]
    rw [hp_l1, hq_l1]
    rw [magicMana_eq_logb, magicMana_eq_logb] at hmana
    exact (Real.logb_le_logb (by norm_num)
      (lt_of_lt_of_le zero_lt_one (one_le_wignerL1Norm hdB hσ.trace_eq_one))
      (lt_of_lt_of_le zero_lt_one (one_le_wignerL1Norm hdA hρ.trace_eq_one))).mp hmana
  obtain ⟨W, hW, hWp⟩ := exists_realColStochastic_mulVec_eq_constructive hp_sum hq_sum hl1
  let Wc : Matrix (ZMod dB × ZMod dB) (ZMod dA × ZMod dA) ℂ := W.map Complex.ofReal
  let N := ofStochasticWignerMatrix dA dB Wc
  have hWN : stochasticWignerMatrix dA dB N = Wc :=
    stochasticWignerMatrix_ofStochasticWignerMatrix hdA hdB Wc
  refine ⟨N, (isPWPq_iff_colStochastic hdA hdB N).mpr
    (by rw [hWN]; exact isColStochastic_map_ofReal hW), ?_⟩
  rw [eq_sum_wignerFunc_smul_phaseSpacePoint hdB (N ρ),
    eq_sum_wignerFunc_smul_phaseSpacePoint hdB σ]
  refine Finset.sum_congr rfl fun v _ => ?_
  congr 1
  have hv := congrFun (stochasticWignerMatrix_mulVec hdA N ρ) v
  rw [hWN] at hv
  rw [← stochasticWignerVec_apply dB (N ρ) v, ← hv]
  simp only [Wc, mulVec, dotProduct, Matrix.map_apply, stochasticWignerVec_apply]
  have hWv : (∑ u, W v u * p u) = q v := by
    have := congrFun hWp v; simpa only [mulVec, dotProduct] using this
  rw [← hq_ofReal v, ← hWv, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun u _ => by rw [Complex.ofReal_mul, hp_ofReal u]

/-- **Theorem 2 (`thm:magic transfer`, `main.tex:705-711`)** for composite odd-dimensional systems
`⨂_{i : Fin k_A} ℋ_{d_A(i)} → ⨂_{j : Fin k_B} ℋ_{d_B(j)}`: there exists a composite `PWPq`
operation `𝒩` mapping `ρ` to `σ` iff `ℳ(σ) ≤ ℳ(ρ)`. -/
theorem exists_tensor_pwpq_map_iff_magicMana_le {kA kB : ℕ}
    {dsA : Fin kA → ℕ} {dsB : Fin kB → ℕ} [∀ i, NeZero (dsA i)] [∀ i, NeZero (dsB i)]
    (hdsA : ∀ i, Odd (dsA i)) (hdsB : ∀ i, Odd (dsB i))
    {ρ : Matrix (OddBasis dsA) (OddBasis dsA) ℂ} {σ : Matrix (OddBasis dsB) (OddBasis dsB) ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    (∃ N : Matrix (OddBasis dsA) (OddBasis dsA) ℂ →ₗ[ℂ]
          Matrix (OddBasis dsB) (OddBasis dsB) ℂ,
        TensorIsPWPq dsA dsB N ∧ N ρ = σ) ↔
      tensorMagicMana dsB σ ≤ tensorMagicMana dsA ρ := by
  let p : OddPhase dsA → ℝ := fun u => (tensorWignerFunc dsA ρ u).re
  let q : OddPhase dsB → ℝ := fun v => (tensorWignerFunc dsB σ v).re
  have hp_im : ∀ u, (tensorWignerFunc dsA ρ u).im = 0 := fun u => by
    rw [← tensorStochasticWignerVec_apply]
    exact (tensorStochasticWignerVec_real_iff_isHermitian hdsA ρ).mpr hρ.posSemidef.isHermitian u
  have hq_im : ∀ v, (tensorWignerFunc dsB σ v).im = 0 := fun v => by
    rw [← tensorStochasticWignerVec_apply]
    exact (tensorStochasticWignerVec_real_iff_isHermitian hdsB σ).mpr hσ.posSemidef.isHermitian v
  have hp_ofReal (u : OddPhase dsA) : (p u : ℂ) = tensorWignerFunc dsA ρ u :=
    Complex.ext rfl (by simp [hp_im u])
  have hq_ofReal (v : OddPhase dsB) : (q v : ℂ) = tensorWignerFunc dsB σ v :=
    Complex.ext rfl (by simp [hq_im v])
  have hp_sum : ∑ u, p u = 1 := by
    have h := congrArg Complex.re (sum_tensorWignerFunc hdsA ρ)
    rw [Complex.re_sum, hρ.trace_eq_one, Complex.one_re] at h; exact h
  have hq_sum : ∑ v, q v = 1 := by
    have h := congrArg Complex.re (sum_tensorWignerFunc hdsB σ)
    rw [Complex.re_sum, hσ.trace_eq_one, Complex.one_re] at h; exact h
  have hp_l1 : ∑ u, |p u| = tensorWignerL1Norm dsA ρ := by
    rw [tensorWignerL1Norm_eq_sum]
    exact Finset.sum_congr rfl fun u _ => by rw [← hp_ofReal u, Complex.norm_real, Real.norm_eq_abs]
  have hq_l1 : ∑ v, |q v| = tensorWignerL1Norm dsB σ := by
    rw [tensorWignerL1Norm_eq_sum]
    exact Finset.sum_congr rfl fun v _ => by rw [← hq_ofReal v, Complex.norm_real, Real.norm_eq_abs]
  have hl1_pos_ρ : 0 < tensorWignerL1Norm dsA ρ :=
    lt_of_lt_of_le zero_lt_one (one_le_tensorWignerL1Norm hdsA hρ.trace_eq_one)
  have hl1_pos_σ : 0 < tensorWignerL1Norm dsB σ :=
    lt_of_lt_of_le zero_lt_one (one_le_tensorWignerL1Norm hdsB hσ.trace_eq_one)
  have hmana_iff : tensorMagicMana dsB σ ≤ tensorMagicMana dsA ρ ↔ ∑ v, |q v| ≤ ∑ u, |p u| := by
    rw [tensorMagicMana_eq_logb, tensorMagicMana_eq_logb, hp_l1, hq_l1]
    exact Real.logb_le_logb (by norm_num) hl1_pos_σ hl1_pos_ρ
  rw [hmana_iff, ← exists_realColStochastic_mulVec_eq_iff hp_sum hq_sum]
  constructor
  · rintro ⟨N, hN, hNρ⟩
    have hW := (tensorIsPWPq_iff_colStochastic hdsA hdsB N).mp hN
    refine ⟨(tensorStochasticWignerMatrix dsA dsB N).map Complex.re,
      isRealColStochastic_map_re hW, ?_⟩
    ext v
    have hv := congrFun (tensorStochasticWignerMatrix_mulVec hdsA N ρ) v
    rw [hNρ] at hv
    have hre := congrArg Complex.re hv
    simp only [mulVec, dotProduct, Matrix.map_apply, Complex.re_sum, Complex.mul_re,
      tensorStochasticWignerVec_apply] at hre ⊢
    change ∑ i, (tensorStochasticWignerMatrix dsA dsB N v i).re * (tensorWignerFunc dsA ρ i).re =
      (tensorWignerFunc dsB σ v).re
    rw [← hre]
    exact Finset.sum_congr rfl fun u _ => by rw [hp_im u, mul_zero, sub_zero]
  · rintro ⟨W, hW, hWp⟩
    let Wc : Matrix (OddPhase dsB) (OddPhase dsA) ℂ := W.map Complex.ofReal
    let N := ofTensorStochasticWignerMatrix dsA dsB Wc
    have hWN : tensorStochasticWignerMatrix dsA dsB N = Wc :=
      tensorStochasticWignerMatrix_ofTensorStochasticWignerMatrix hdsA hdsB Wc
    refine ⟨N, (tensorIsPWPq_iff_colStochastic hdsA hdsB N).mpr
      (by rw [hWN]; exact isColStochastic_map_ofReal hW), ?_⟩
    rw [eq_sum_tensorWignerFunc_smul_tensorPhaseSpacePoint hdsB (N ρ),
      eq_sum_tensorWignerFunc_smul_tensorPhaseSpacePoint hdsB σ]
    refine Finset.sum_congr rfl fun v _ => ?_
    congr 1
    have hv := congrFun (tensorStochasticWignerMatrix_mulVec hdsA N ρ) v
    rw [hWN] at hv
    rw [← tensorStochasticWignerVec_apply dsB (N ρ) v, ← hv]
    simp only [Wc, mulVec, dotProduct, Matrix.map_apply, tensorStochasticWignerVec_apply]
    have hWv : (∑ u, W v u * p u) = q v := by
      have := congrFun hWp v; simpa only [mulVec, dotProduct] using this
    rw [← hq_ofReal v, ← hWv, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun u _ => by rw [Complex.ofReal_mul, hp_ofReal u]

/-! ### Asymptotic exact magic transformation rate and Theorem 3 (`thm:reversible`) -/

/-- Achievability of an asymptotic exact conversion rate `r ≥ 0` from `ρ` to `σ` under `PWPq`
operations (`main.tex:590`): there exists `n₀` such that for all `n ≥ n₀`, there is a `PWPq`
operation mapping `ρ^{⊗ n}` exactly to `σ^{⊗ ⌊r n⌋₊}`. -/
def IsAchievablePWPqRate (dA dB : ℕ) [NeZero dA] [NeZero dB]
    (ρ : Matrix (ZMod dA) (ZMod dA) ℂ) (σ : Matrix (ZMod dB) (ZMod dB) ℂ) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∃ Λ : Matrix (OddBasis (fun _ : Fin n => dA)) (OddBasis (fun _ : Fin n => dA)) ℂ →ₗ[ℂ]
        Matrix (OddBasis (fun _ : Fin ⌊r * n⌋₊ => dB))
          (OddBasis (fun _ : Fin ⌊r * n⌋₊ => dB)) ℂ,
      TensorIsPWPq (fun _ : Fin n => dA) (fun _ : Fin ⌊r * n⌋₊ => dB) Λ ∧
        Λ (tensorPow n ρ) = tensorPow ⌊r * n⌋₊ σ

/-- Semantic unfolding of `IsAchievablePWPqRate`. -/
theorem isAchievablePWPqRate_iff (dA dB : ℕ) [NeZero dA] [NeZero dB]
    (ρ : Matrix (ZMod dA) (ZMod dA) ℂ) (σ : Matrix (ZMod dB) (ZMod dB) ℂ) (r : ℝ) :
    IsAchievablePWPqRate dA dB ρ σ r ↔
      0 ≤ r ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
        ∃ Λ : Matrix (OddBasis (fun _ : Fin n => dA)) (OddBasis (fun _ : Fin n => dA)) ℂ →ₗ[ℂ]
            Matrix (OddBasis (fun _ : Fin ⌊r * n⌋₊ => dB))
              (OddBasis (fun _ : Fin ⌊r * n⌋₊ => dB)) ℂ,
          TensorIsPWPq (fun _ : Fin n => dA) (fun _ : Fin ⌊r * n⌋₊ => dB) Λ ∧
            Λ (tensorPow n ρ) = tensorPow ⌊r * n⌋₊ σ :=
  Iff.rfl

/-- The asymptotic exact magic transformation rate `R_{PWPq}(ρ → σ)` (`main.tex:590`). -/
noncomputable def asymptoticPWPqRate (dA dB : ℕ) [NeZero dA] [NeZero dB]
    (ρ : Matrix (ZMod dA) (ZMod dA) ℂ) (σ : Matrix (ZMod dB) (ZMod dB) ℂ) : ℝ :=
  sSup {r : ℝ | IsAchievablePWPqRate dA dB ρ σ r}

/-- Exact characterization of achievable asymptotic rates for two non-free odd-dimensional states:
`r` is achievable iff `0 ≤ r ≤ ℳ(ρ) / ℳ(σ)`. -/
theorem isAchievablePWPqRate_iff_le_ratio {dA dB : ℕ} [NeZero dA] [NeZero dB]
    (hdA : Odd dA) (hdB : Odd dB)
    {ρ : Matrix (ZMod dA) (ZMod dA) ℂ} {σ : Matrix (ZMod dB) (ZMod dB) ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ)
    (hσ_pos : 0 < magicMana dB σ) (r : ℝ) :
    IsAchievablePWPqRate dA dB ρ σ r ↔ 0 ≤ r ∧ r ≤ magicMana dA ρ / magicMana dB σ := by
  have hcopy (n m : ℕ) :
      (∃ Λ : Matrix (OddBasis (fun _ : Fin n => dA)) (OddBasis (fun _ : Fin n => dA)) ℂ →ₗ[ℂ]
            Matrix (OddBasis (fun _ : Fin m => dB)) (OddBasis (fun _ : Fin m => dB)) ℂ,
          TensorIsPWPq (fun _ : Fin n => dA) (fun _ : Fin m => dB) Λ ∧
            Λ (tensorPow n ρ) = tensorPow m σ) ↔
        (m : ℝ) * magicMana dB σ ≤ (n : ℝ) * magicMana dA ρ := by
    rw [exists_tensor_pwpq_map_iff_magicMana_le (fun _ => hdA) (fun _ => hdB)
      (isDensityMatrix_tensorPow n hρ) (isDensityMatrix_tensorPow m hσ),
      tensorMagicMana_tensorPow n hdA hρ, tensorMagicMana_tensorPow m hdB hσ]
  constructor
  · rintro ⟨hr0, n₀, hn₀⟩
    refine ⟨hr0, ?_⟩
    by_contra hlt
    push Not at hlt
    set δ : ℝ := r - magicMana dA ρ / magicMana dB σ
    have hδ : 0 < δ := sub_pos.mpr hlt
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / δ)
    let n : ℕ := max n₀ k
    have hn_n₀ : n₀ ≤ n := le_max_left n₀ k
    have hn_gt : 1 / δ < (n : ℝ) := lt_of_lt_of_le hk (Nat.cast_le.mpr (le_max_right n₀ k))
    have h1_lt : 1 < (n : ℝ) * δ := (div_lt_iff₀ hδ).mp hn_gt
    have hfloor_gt : (magicMana dA ρ / magicMana dB σ) * (n : ℝ) < (⌊r * (n : ℝ)⌋₊ : ℝ) := by
      have hfl : r * (n : ℝ) < (⌊r * (n : ℝ)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (r * (n : ℝ))
      have hsub : (magicMana dA ρ / magicMana dB σ) * (n : ℝ) + 1 < r * (n : ℝ) := by
        dsimp only [δ] at h1_lt; linarith
      linarith
    have hle := (hcopy n ⌊r * (n : ℝ)⌋₊).mp (hn₀ n hn_n₀)
    have hgt : (n : ℝ) * magicMana dA ρ < (⌊r * (n : ℝ)⌋₊ : ℝ) * magicMana dB σ := by
      calc (n : ℝ) * magicMana dA ρ
          = (magicMana dA ρ / magicMana dB σ) * (n : ℝ) * magicMana dB σ := by
              field_simp [ne_of_gt hσ_pos]
        _ < (⌊r * (n : ℝ)⌋₊ : ℝ) * magicMana dB σ := mul_lt_mul_of_pos_right hfloor_gt hσ_pos
    linarith
  · rintro ⟨hr0, hrle⟩
    refine ⟨hr0, 0, fun n _ => (hcopy n ⌊r * (n : ℝ)⌋₊).mpr ?_⟩
    have hfl : (⌊r * (n : ℝ)⌋₊ : ℝ) ≤ r * (n : ℝ) :=
      Nat.floor_le (mul_nonneg hr0 (Nat.cast_nonneg n))
    have h1 : (⌊r * (n : ℝ)⌋₊ : ℝ) * magicMana dB σ ≤ (r * (n : ℝ)) * magicMana dB σ :=
      mul_le_mul_of_nonneg_right hfl (le_of_lt hσ_pos)
    have h2 : r * magicMana dB σ ≤ magicMana dA ρ := (le_div_iff₀ hσ_pos).mp hrle
    have h3 : (r * (n : ℝ)) * magicMana dB σ ≤ (n : ℝ) * magicMana dA ρ := by
      calc (r * (n : ℝ)) * magicMana dB σ = (n : ℝ) * (r * magicMana dB σ) := by ring
        _ ≤ (n : ℝ) * magicMana dA ρ := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg n)
    exact le_trans h1 h3

/-- **Theorem 3 (Repaired, `thm:reversible`, `main.tex:844-853`)**: for two odd-dimensional magic
states `ρ` and `σ` with `0 < ℳ(ρ)` and `0 < ℳ(σ)`, the asymptotic exact conversion rate under
`PWPq` operations equals `ℳ(ρ) / ℳ(σ)`.

Note: `main.tex:847` prints the inverted fraction `ℳ(σ) / ℳ(ρ)`, whereas the paper's
definition (`main.tex:590`) and Theorem 2 yield `ℳ(ρ) / ℳ(σ)` (see `README.md`,
`## Formalization Notes`). -/
theorem asymptoticPWPqRate_eq {dA dB : ℕ} [NeZero dA] [NeZero dB]
    (hdA : Odd dA) (hdB : Odd dB)
    {ρ : Matrix (ZMod dA) (ZMod dA) ℂ} {σ : Matrix (ZMod dB) (ZMod dB) ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ)
    (hρ_pos : 0 < magicMana dA ρ) (hσ_pos : 0 < magicMana dB σ) :
    asymptoticPWPqRate dA dB ρ σ = magicMana dA ρ / magicMana dB σ := by
  have hset : {r : ℝ | IsAchievablePWPqRate dA dB ρ σ r} =
      Set.Icc 0 (magicMana dA ρ / magicMana dB σ) := by
    ext r
    exact isAchievablePWPqRate_iff_le_ratio hdA hdB hρ hσ hσ_pos r
  rw [asymptoticPWPqRate, hset]
  exact csSup_Icc (div_nonneg (le_of_lt hρ_pos) (le_of_lt hσ_pos))

/-- **Theorem 3, Reversibility (`thm:reversible`, `main.tex:851`)**: for any two odd-dimensional
magic states `ρ` and `σ` with strictly positive magic mana,
`R_{PWPq}(ρ → σ) * R_{PWPq}(σ → ρ) = 1`. -/
theorem asymptoticPWPqRate_mul_symm {dA dB : ℕ} [NeZero dA] [NeZero dB]
    (hdA : Odd dA) (hdB : Odd dB)
    {ρ : Matrix (ZMod dA) (ZMod dA) ℂ} {σ : Matrix (ZMod dB) (ZMod dB) ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ)
    (hρ_pos : 0 < magicMana dA ρ) (hσ_pos : 0 < magicMana dB σ) :
    asymptoticPWPqRate dA dB ρ σ * asymptoticPWPqRate dB dA σ ρ = 1 := by
  rw [asymptoticPWPqRate_eq hdA hdB hρ hσ hρ_pos hσ_pos,
    asymptoticPWPqRate_eq hdB hdA hσ hρ hσ_pos hρ_pos]
  field_simp [ne_of_gt hρ_pos, ne_of_gt hσ_pos]

/-- Discrepancy witness for literal `main.tex:847`: whenever `0 < ℳ(ρ)`, `0 < ℳ(σ)`, and
`ℳ(ρ) ≠ ℳ(σ)`, the asymptotic rate `R_{PWPq}(ρ → σ) = ℳ(ρ) / ℳ(σ)` is strictly different from the
inverted fraction `ℳ(σ) / ℳ(ρ)`. -/
theorem asymptoticPWPqRate_ne_inverted_ratio {dA dB : ℕ} [NeZero dA] [NeZero dB]
    (hdA : Odd dA) (hdB : Odd dB)
    {ρ : Matrix (ZMod dA) (ZMod dA) ℂ} {σ : Matrix (ZMod dB) (ZMod dB) ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ)
    (hρ_pos : 0 < magicMana dA ρ) (hσ_pos : 0 < magicMana dB σ)
    (hne : magicMana dA ρ ≠ magicMana dB σ) :
    asymptoticPWPqRate dA dB ρ σ ≠ magicMana dB σ / magicMana dA ρ := by
  rw [asymptoticPWPqRate_eq hdA hdB hρ hσ hρ_pos hσ_pos]
  intro heq
  have hsq : magicMana dA ρ ^ 2 = magicMana dB σ ^ 2 := by
    have h1 := (div_eq_div_iff (ne_of_gt hσ_pos) (ne_of_gt hρ_pos)).mp heq
    nlinarith
  have hsum_pos : 0 < magicMana dA ρ + magicMana dB σ := add_pos hρ_pos hσ_pos
  have hprod : (magicMana dA ρ - magicMana dB σ) * (magicMana dA ρ + magicMana dB σ) = 0 := by
    linarith
  rcases mul_eq_zero.mp hprod with hsub | hsum
  · exact hne (sub_eq_zero.mp hsub)
  · linarith

/-- Boundary case of Theorem 3: if the input state is free (`ℳ(ρ) = 0`) and the target state is
resourceful (`0 < ℳ(σ)`), then `R_{PWPq}(ρ → σ) = 0`. -/
theorem asymptoticPWPqRate_eq_zero_of_free_input {dA dB : ℕ} [NeZero dA] [NeZero dB]
    (hdA : Odd dA) (hdB : Odd dB)
    {ρ : Matrix (ZMod dA) (ZMod dA) ℂ} {σ : Matrix (ZMod dB) (ZMod dB) ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ)
    (hρ_zero : magicMana dA ρ = 0) (hσ_pos : 0 < magicMana dB σ) :
    asymptoticPWPqRate dA dB ρ σ = 0 := by
  have hset : {r : ℝ | IsAchievablePWPqRate dA dB ρ σ r} = Set.Icc 0 0 := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_Icc,
      isAchievablePWPqRate_iff_le_ratio hdA hdB hρ hσ hσ_pos, hρ_zero, zero_div]
  rw [asymptoticPWPqRate, hset]
  exact csSup_Icc le_rfl

/-- Boundary case of Theorem 3: if the target state is free (`ℳ(σ) = 0`), then every nonnegative
rate `r ≥ 0` is achievable. -/
theorem achievablePWPqRate_of_free_output {dA dB : ℕ} [NeZero dA] [NeZero dB]
    (hdA : Odd dA) (hdB : Odd dB)
    {ρ : Matrix (ZMod dA) (ZMod dA) ℂ} {σ : Matrix (ZMod dB) (ZMod dB) ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ)
    (hσ_zero : magicMana dB σ = 0) {r : ℝ} (hr : 0 ≤ r) :
    IsAchievablePWPqRate dA dB ρ σ r := by
  refine ⟨hr, 0, fun n _ => ?_⟩
  rw [exists_tensor_pwpq_map_iff_magicMana_le (fun _ => hdA) (fun _ => hdB)
    (isDensityMatrix_tensorPow n hρ) (isDensityMatrix_tensorPow ⌊r * n⌋₊ hσ),
    tensorMagicMana_tensorPow n hdA hρ, tensorMagicMana_tensorPow ⌊r * n⌋₊ hdB hσ,
    hσ_zero, mul_zero]
  exact mul_nonneg (Nat.cast_nonneg n) (magicMana_nonneg hdA hρ.trace_eq_one)

end Papers.arxiv_2405_17356
