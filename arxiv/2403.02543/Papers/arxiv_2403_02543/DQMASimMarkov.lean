module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Aaronson, Sabee Grewal, Vishnu Iyer,
   Simon C. Marshall, Ronak Ramachandran, "PDQMA = DQMA = NEXP: QMA With Hidden Variables and
   Non-collapsing Measurements", arXiv:2403.02543, https://arxiv.org/abs/2403.02543. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02543.Defs
public import Papers.arxiv_2403_02543.DQMASimCore
public import Papers.arxiv_2403_02543.FlowTheoryCore

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2403_02543.FlowTheory

/-!
# Support-Simplified KKT Certificates and Markov History `L¹` Telescoping

This module proves `γ`-free KKT completeness and soundness for `DQPGate` unitaries under
Aaronson's Flow hidden-variable theory `T_flow`, together with the zero-threshold Markov-chain
`L¹` history perturbation bound used in the `DQMA ⊆ NEXP` simulation.

## Main results

* `Papers.arxiv_2403_02543.exists_bounded_dqp_kkt_dual`,
  `Papers.arxiv_2403_02543.flowJoint_norm_sq_sub_le_of_dqp_kkt`: `γ`-free KKT completeness and
  soundness for `DQPGate` unitaries.
* `Papers.arxiv_2403_02543.row_normalized_l1_sub_le`: zero-threshold single-step `L¹`
  row-normalization perturbation bound.
* `Papers.arxiv_2403_02543.markov_history_l1_sub_le`: `L¹` total-variation telescoping bound
  for length-`(T + 1)` hidden-variable histories.
-/

public section

namespace Papers.arxiv_2403_02543

open Cslib Cslib.Quantum Cslib.BitString Matrix Finset Real
open scoped BigOperators

/-! ### Part 3: Support-Simplified (`γ`-Free) KKT Completeness and Soundness for `DQPGate` -/

/-- Completeness of `γ`-free KKT duals for `flowJoint ρ (g.unitary m)`: because every support
capacity satisfies `3 ‖U_{j, i}‖ ≥ 3 / √2 > 1 ≥ P_{i, j}`, complementary slackness forces `γ = 0`
on the support while `c = 0` off the support. -/
theorem exists_bounded_dqp_kkt_dual {m : ℕ} {ρ : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ}
    (hρ : IsDensityMatrix ρ) {g : DQPGate} (hg : g.WellFormed m) :
    let U := g.unitary m
    let P := flowJoint ρ U
    let p : Fin (2 ^ m) → ℝ := fun i => (ρ i i).re
    let q : Fin (2 ^ m) → ℝ := fun j =>
      (((U : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) * ρ *
        (U : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ)ᴴ) j j).re
    ∃ α β : Fin (2 ^ m) → ℝ,
      (∀ i, |α i| ≤ 2 * (2 ^ m : ℝ)) ∧
      (∀ j, |β j| ≤ 2 * (2 ^ m : ℝ)) ∧
      (∀ i j, dqpGateSupp g i.val j.val = false → P.ofLp (i, j) = 0) ∧
      (∀ i j, dqpGateSupp g i.val j.val = true → 0 ≤ P.ofLp (i, j) + α i + β j) ∧
      (∑ i : Fin (2 ^ m), ∑ j : Fin (2 ^ m), P.ofLp (i, j) ^ 2) +
        (∑ i : Fin (2 ^ m), α i * p i) + (∑ j : Fin (2 ^ m), β j * q j) = 0 := by
  dsimp only
  set U := g.unitary m
  set P := flowJoint ρ U
  have hP_mem := flowJoint_mem hρ U
  obtain ⟨α, β, γ, hαb, hβb, hγb, hfeas, hgap⟩ := exists_bounded_kkt_dual hρ U
  have hP_le1 (i j : Fin (2 ^ m)) : P.ofLp (i, j) ≤ 1 := by
    have hrow : P.ofLp (i, j) ≤ ∑ j' : Fin (2 ^ m), P.ofLp (i, j') :=
      Finset.single_le_sum (fun j' _ => (hP_mem.1 i j').1) (Finset.mem_univ j)
    rw [hP_mem.2.1 i] at hrow
    have hp_le1 : (ρ i i).re ≤ ∑ i' : Fin (2 ^ m), (ρ i' i').re :=
      Finset.single_le_sum (fun i' _ => density_diag_nonneg hρ i') (Finset.mem_univ i)
    rw [density_sum_diag hρ] at hp_le1
    exact hrow.trans hp_le1
  have hcs (i j : Fin (2 ^ m)) :
      γ i j * (3 * ‖(U : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) j i‖ - P.ofLp (i, j)) = 0 := by
    let term (a b : Fin (2 ^ m)) : ℝ :=
      (P.ofLp (a, b) + α a + β b + γ a b) * P.ofLp (a, b) +
        γ a b * (3 * ‖(U : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) b a‖ - P.ofLp (a, b))
    have hterm_nn (a b : Fin (2 ^ m)) : 0 ≤ term a b :=
      add_nonneg (mul_nonneg (hfeas a b) (hP_mem.1 a b).1)
        (mul_nonneg (hγb a b).1 (sub_nonneg.mpr (hP_mem.1 a b).2))
    have hsum_zero : (∑ a : Fin (2 ^ m), ∑ b : Fin (2 ^ m), term a b) = 0 := by
      have hexp (a b : Fin (2 ^ m)) :
          term a b = P.ofLp (a, b) ^ 2 + α a * P.ofLp (a, b) + β b * P.ofLp (a, b) +
            γ a b * (3 * ‖(U : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) b a‖) := by
        dsimp only [term]; ring
      simp_rw [hexp, Finset.sum_add_distrib]
      have hα_sum : (∑ a : Fin (2 ^ m), ∑ b : Fin (2 ^ m), α a * P.ofLp (a, b)) =
          ∑ a : Fin (2 ^ m), α a * (ρ a a).re :=
        Finset.sum_congr rfl fun a _ => by rw [← Finset.mul_sum, hP_mem.2.1 a]
      have hβ_sum : (∑ a : Fin (2 ^ m), ∑ b : Fin (2 ^ m), β b * P.ofLp (a, b)) =
          ∑ b : Fin (2 ^ m), β b *
            (((U : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) * ρ *
              (U : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ)ᴴ) b b).re := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ => by rw [← Finset.mul_sum, hP_mem.2.2 b]
      rw [hα_sum, hβ_sum]; exact hgap
    have hrow0 : (∑ b : Fin (2 ^ m), term i b) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
        Finset.sum_nonneg fun b _ => hterm_nn a b).mp hsum_zero i (Finset.mem_univ i)
    have hcell0 : term i j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun b _ => hterm_nn i b).mp hrow0 j (Finset.mem_univ j)
    have h1 : 0 ≤ (P.ofLp (i, j) + α i + β j + γ i j) * P.ofLp (i, j) :=
      mul_nonneg (hfeas i j) (hP_mem.1 i j).1
    have h2 : 0 ≤ γ i j * (3 * ‖(U : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) j i‖ - P.ofLp (i, j)) :=
      mul_nonneg (hγb i j).1 (sub_nonneg.mpr (hP_mem.1 i j).2)
    dsimp only [term] at hcell0; linarith
  have hγ_on (i j : Fin (2 ^ m)) (hon : dqpGateSupp g i.val j.val = true) : γ i j = 0 := by
    have hc_gt : P.ofLp (i, j) < 3 * ‖(U : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) j i‖ := by
      calc P.ofLp (i, j) ≤ 1 := hP_le1 i j
        _ < 3 * (Real.sqrt 2)⁻¹ := one_lt_three_inv_sqrt2
        _ ≤ 3 * ‖(U : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) j i‖ :=
            mul_le_mul_of_nonneg_left (dqpGate_unitary_norm_ge_on_supp hg i j hon) (by norm_num)
    have hcs_ij := hcs i j
    have hne : 3 * ‖(U : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) j i‖ - P.ofLp (i, j) ≠ 0 := by
      linarith
    exact (mul_eq_zero.mp hcs_ij).resolve_right hne
  have hγc_zero (i j : Fin (2 ^ m)) :
      γ i j * (3 * ‖(U : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) j i‖) = 0 := by
    cases h : dqpGateSupp g i.val j.val
    · rw [dqpGate_unitary_off_supp hg i j h, norm_zero, mul_zero, mul_zero]
    · rw [hγ_on i j h, zero_mul]
  have hsum_γc : (∑ i : Fin (2 ^ m), ∑ j : Fin (2 ^ m),
      γ i j * (3 * ‖(U : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) j i‖)) = 0 :=
    Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => hγc_zero i j
  have h2m_nn : (0 : ℝ) ≤ 2 * (2 ^ m : ℝ) := by positivity
  refine ⟨α, β, fun i => abs_le.mpr ⟨by have := (hαb i).1; push_cast at this; linarith,
      by have := (hαb i).2; linarith⟩,
    fun j => abs_le.mpr ⟨by have := (hβb j).1; linarith,
      by have := (hβb j).2; push_cast at this; linarith⟩,
    fun i j hoff => ?_, fun i j hon => ?_, ?_⟩
  · have h1 := (hP_mem.1 i j).1
    have h2 := (hP_mem.1 i j).2
    dsimp only [U] at h2
    rw [dqpGate_unitary_off_supp hg i j hoff, norm_zero, mul_zero] at h2
    linarith
  · have := hfeas i j; rw [hγ_on i j hon, add_zero] at this; exact this
  · rw [hsum_γc, add_zero] at hgap; exact hgap

/-- Soundness of `γ`-free KKT certificates for `flowJoint ρ (g.unitary m)`. -/
theorem flowJoint_norm_sq_sub_le_of_dqp_kkt {m : ℕ}
    {ρ : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ} (hρ : IsDensityMatrix ρ)
    {g : DQPGate} (hg : g.WellFormed m) (Phat : FlowVec (2 ^ m))
    (hPhat_nn : ∀ i j, 0 ≤ Phat.ofLp (i, j))
    (hPhat_le1 : ∀ i j, Phat.ofLp (i, j) ≤ 1)
    (hPhat_supp : ∀ i j, dqpGateSupp g i.val j.val = false → Phat.ofLp (i, j) = 0)
    {δ_marg ε_feas ε_gap : ℝ} (hε_feas : 0 ≤ ε_feas)
    (hmarg : (∑ i : Fin (2 ^ m), |(∑ j, Phat.ofLp (i, j)) - (ρ i i).re|) +
      (∑ j : Fin (2 ^ m), |(∑ i, Phat.ofLp (i, j)) -
        (((g.unitary m : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) * ρ *
          (g.unitary m : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ)ᴴ) j j).re|) ≤ δ_marg)
    (α β : Fin (2 ^ m) → ℝ)
    (hfeas : ∀ i j, dqpGateSupp g i.val j.val = true → -ε_feas ≤ Phat.ofLp (i, j) + α i + β j)
    (hgap : (∑ i : Fin (2 ^ m), ∑ j : Fin (2 ^ m), Phat.ofLp (i, j) ^ 2) +
      (∑ i : Fin (2 ^ m), α i * (ρ i i).re) +
      (∑ j : Fin (2 ^ m), β j *
        (((g.unitary m : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) * ρ *
          (g.unitary m : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ)ᴴ) j j).re) ≤ ε_gap) :
    ‖Phat - flowJoint ρ (g.unitary m)‖ ^ 2 ≤
      (4 * (2 ^ m : ℕ) + 1 : ℝ) * δ_marg + ε_gap + ε_feas := by
  let γ : Fin (2 ^ m) → Fin (2 ^ m) → ℝ := fun i j =>
    if dqpGateSupp g i.val j.val then 0 else max 0 (-α i - β j)
  have hPhat_cap (i j : Fin (2 ^ m)) :
      Phat.ofLp (i, j) ≤ 3 * ‖(g.unitary m : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) j i‖ := by
    cases h : dqpGateSupp g i.val j.val
    · rw [hPhat_supp i j h, dqpGate_unitary_off_supp hg i j h, norm_zero, mul_zero]
    · calc Phat.ofLp (i, j) ≤ 1 := hPhat_le1 i j
        _ ≤ 3 * (Real.sqrt 2)⁻¹ := one_lt_three_inv_sqrt2.le
        _ ≤ 3 * ‖(g.unitary m : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) j i‖ :=
            mul_le_mul_of_nonneg_left (dqpGate_unitary_norm_ge_on_supp hg i j h) (by norm_num)
  have hγ_nn (i j : Fin (2 ^ m)) : 0 ≤ γ i j := by
    dsimp only [γ]; split_ifs
    · exact le_rfl
    · exact le_max_left _ _
  have hfeas_all (i j : Fin (2 ^ m)) : -ε_feas ≤ Phat.ofLp (i, j) + α i + β j + γ i j := by
    dsimp only [γ]
    cases h : dqpGateSupp g i.val j.val
    · simp only [Bool.false_eq_true, ↓reduceIte, hPhat_supp i j h, zero_add]
      have : -α i - β j ≤ max 0 (-α i - β j) := le_max_right _ _
      linarith
    · simp only [↓reduceIte, add_zero]
      exact hfeas i j h
  have hsum_γc : (∑ i : Fin (2 ^ m), ∑ j : Fin (2 ^ m),
      γ i j * (3 * ‖(g.unitary m : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) j i‖)) = 0 := by
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    dsimp only [γ]
    cases h : dqpGateSupp g i.val j.val
    · rw [dqpGate_unitary_off_supp hg i j h, norm_zero, mul_zero, mul_zero]
    · simp
  exact flowJoint_norm_sq_sub_le_of_kkt hρ (g.unitary m) Phat hPhat_nn hPhat_cap hmarg α β γ
    hγ_nn hfeas_all (by rw [hsum_γc, add_zero]; exact hgap)

/-! ### Part 4: Zero-Threshold Markov-Chain `L¹` History Telescoping Bound -/

/-- Exact marginal of the true Markov chain at step `k` equals `p_k`. -/
private theorem markov_prefix_marginal {d : ℕ} (T : ℕ)
    (p : Fin (T + 1) → Fin d → ℝ)
    (S : Fin T → Matrix (Fin d) (Fin d) ℝ)
    (hmarg : ∀ (t : Fin T) (j : Fin d), ∑ i : Fin d, p ⟨t.val, by omega⟩ i * S t i j =
      p ⟨t.val + 1, by omega⟩ j) :
    ∀ (k : ℕ) (hk : k ≤ T) (x : Fin d),
      (∑ h : Fin k → Fin d,
        p 0 (if hk0 : k = 0 then x else h ⟨0, by omega⟩) *
          ∏ t : Fin k, S ⟨t.val, by omega⟩ (h t)
            (if ht : t.val + 1 < k then h ⟨t.val + 1, ht⟩ else x)) = p ⟨k, by omega⟩ x := by
  intro k
  induction k with
  | zero =>
    intro _ x
    simp
  | succ k ih =>
    intro hk x
    have hk' : k ≤ T := by omega
    rw [← Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (k + 1) => Fin d))
      (fun q : Fin d × (Fin k → Fin d) =>
        p 0 (if hk0 : k + 1 = 0 then x else Fin.snoc (α := fun _ => Fin d) q.2 q.1 ⟨0, by omega⟩) *
          ∏ t : Fin (k + 1), S ⟨t.val, by omega⟩ (Fin.snoc (α := fun _ => Fin d) q.2 q.1 t)
            (if ht : t.val + 1 < k + 1 then
              Fin.snoc (α := fun _ => Fin d) q.2 q.1 ⟨t.val + 1, ht⟩ else x))
      _ fun _ => rfl, Fintype.sum_prod_type]
    have hrew (i : Fin d) :
        (∑ h : Fin k → Fin d,
          p 0 (if hk0 : k + 1 = 0 then x else Fin.snoc (α := fun _ => Fin d) h i ⟨0, by omega⟩) *
            ∏ t : Fin (k + 1), S ⟨t.val, by omega⟩ (Fin.snoc (α := fun _ => Fin d) h i t)
              (if ht : t.val + 1 < k + 1 then
                Fin.snoc (α := fun _ => Fin d) h i ⟨t.val + 1, ht⟩ else x)) =
        (∑ h : Fin k → Fin d,
          p 0 (if hk0 : k = 0 then i else h ⟨0, by omega⟩) *
            ∏ t : Fin k, S ⟨t.val, by omega⟩ (h t)
              (if ht : t.val + 1 < k then h ⟨t.val + 1, ht⟩ else i)) *
          S ⟨k, by omega⟩ i x := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [Fin.prod_univ_castSucc, mul_assoc]
      have h0 : (if hk0 : k + 1 = 0 then x else
            Fin.snoc (α := fun _ => Fin d) h i ⟨0, by omega⟩) =
          (if hk0 : k = 0 then i else h ⟨0, by omega⟩) := by
        cases k with
        | zero => simp [Fin.snoc]
        | succ k' =>
          have hcs : (⟨0, by omega⟩ : Fin (k' + 2)) = Fin.castSucc ⟨0, by omega⟩ := rfl
          simp [hcs]
      have hlast : S ⟨(Fin.last k).val, by omega⟩ (Fin.snoc (α := fun _ => Fin d) h i (Fin.last k))
          (if ht : (Fin.last k).val + 1 < k + 1 then
            Fin.snoc (α := fun _ => Fin d) h i ⟨(Fin.last k).val + 1, ht⟩
            else x) = S ⟨k, by omega⟩ i x := by
        simp [Fin.snoc_last]
      rw [h0, hlast]
      congr 2
      refine Finset.prod_congr rfl fun t _ => ?_
      have hsn1 : Fin.snoc (α := fun _ => Fin d) h i t.castSucc = h t := by simp
      rw [hsn1]
      have hlt1 : t.val + 1 < k + 1 := by omega
      simp only [Fin.val_castSucc, hlt1, ↓reduceDIte]
      by_cases hlt : t.val + 1 < k
      · simp only [hlt, ↓reduceDIte]
        have hcs : (⟨t.val + 1, hlt1⟩ : Fin (k + 1)) = Fin.castSucc ⟨t.val + 1, hlt⟩ := rfl
        rw [hcs, Fin.snoc_castSucc]
      · simp only [hlt, ↓reduceDIte]
        have heq : (⟨t.val + 1, hlt1⟩ : Fin (k + 1)) = Fin.last k := Fin.ext (by dsimp; omega)
        rw [heq, Fin.snoc_last]
    simp_rw [hrew, ih hk']
    exact hmarg ⟨k, by omega⟩ x

/-- Suffix sum of any sub-stochastic Markov kernel is at most `1`. -/
private theorem substochastic_suffix_sum_le_one_aux {d : ℕ} (T : ℕ)
    (Shat : Fin T → Matrix (Fin d) (Fin d) ℝ)
    (hnn : ∀ t i j, 0 ≤ Shat t i j)
    (hrow : ∀ t i, ∑ j : Fin d, Shat t i j ≤ 1) :
    ∀ (m k : ℕ) (hm : k + m = T) (x : Fin d),
      (∑ h : Fin m → Fin d,
        ∏ t : Fin m, Shat ⟨k + t.val, by omega⟩
          (if _ht : t.val = 0 then x else h ⟨t.val - 1, by omega⟩) (h t)) ≤ 1 := by
  intro m
  induction m with
  | zero =>
    intro _ _ _
    simp
  | succ m ih =>
    intro k hm x
    rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (m + 1) => Fin d))
      (fun p : Fin d × (Fin m → Fin d) =>
        ∏ t : Fin (m + 1), Shat ⟨k + t.val, by omega⟩
          (if _ht : t.val = 0 then x else
            Fin.cons (α := fun _ => Fin d) p.1 p.2 ⟨t.val - 1, by omega⟩)
          (Fin.cons (α := fun _ => Fin d) p.1 p.2 t))
      _ fun _ => rfl, Fintype.sum_prod_type]
    have hrew (y : Fin d) :
        (∑ r : Fin m → Fin d,
          ∏ t : Fin (m + 1), Shat ⟨k + t.val, by omega⟩
            (if ht : t.val = 0 then x else
              Fin.cons (α := fun _ => Fin d) y r ⟨t.val - 1, by omega⟩)
            (Fin.cons (α := fun _ => Fin d) y r t)) =
        Shat ⟨k, by omega⟩ x y *
          (∑ r : Fin m → Fin d,
            ∏ t : Fin m, Shat ⟨(k + 1) + t.val, by omega⟩
              (if ht : t.val = 0 then y else r ⟨t.val - 1, by omega⟩) (r t)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Fin.prod_univ_succ]
      congr 1
      refine Finset.prod_congr rfl fun t _ => ?_
      have hidx : (⟨k + t.succ.val, by omega⟩ : Fin T) = ⟨(k + 1) + t.val, by omega⟩ :=
        Fin.ext (by simp; omega)
      rw [hidx, Fin.cons_succ]
      have hne0 : t.succ.val ≠ 0 := Nat.succ_ne_zero _
      simp only [hne0, ↓reduceDIte]
      by_cases ht0 : t.val = 0
      · simp only [ht0, ↓reduceDIte]
        have h0 : (⟨t.succ.val - 1, by omega⟩ : Fin (m + 1)) = 0 := Fin.ext (by simp; omega)
        rw [h0, Fin.cons_zero]
      · simp only [ht0, ↓reduceDIte]
        have hs : (⟨t.succ.val - 1, by omega⟩ : Fin (m + 1)) =
            Fin.succ ⟨t.val - 1, by omega⟩ := Fin.ext (by simp; omega)
        rw [hs, Fin.cons_succ]
    simp_rw [hrew]
    calc ∑ y : Fin d, Shat ⟨k, by omega⟩ x y *
            (∑ r : Fin m → Fin d,
              ∏ t : Fin m, Shat ⟨(k + 1) + t.val, by omega⟩
                (if ht : t.val = 0 then y else r ⟨t.val - 1, by omega⟩) (r t))
        ≤ ∑ y : Fin d, Shat ⟨k, by omega⟩ x y * 1 :=
          Finset.sum_le_sum fun y _ =>
            mul_le_mul_of_nonneg_left (ih (k + 1) (by omega) y) (hnn _ _ _)
      _ = ∑ y : Fin d, Shat ⟨k, by omega⟩ x y := by simp
      _ ≤ 1 := hrow ⟨k, by omega⟩ x

private theorem substochastic_suffix_sum_le_one {d : ℕ} (T : ℕ)
    (Shat : Fin T → Matrix (Fin d) (Fin d) ℝ)
    (hnn : ∀ t i j, 0 ≤ Shat t i j)
    (hrow : ∀ t i, ∑ j : Fin d, Shat t i j ≤ 1)
    (k : ℕ) (hk : k ≤ T) (x : Fin d) :
    (∑ h : Fin (T - k) → Fin d,
      ∏ t : Fin (T - k), Shat ⟨k + t.val, by omega⟩
        (if _ht : t.val = 0 then x else h ⟨t.val - 1, by omega⟩) (h t)) ≤ 1 :=
  substochastic_suffix_sum_le_one_aux T Shat hnn hrow (T - k) k (by omega) x

/-- Zero-threshold single-step `L¹` transition perturbation bound: setting
`Shat(i, j) = Phat(i, j) / (∑_j' Phat(i, j'))` when the row sum is positive and `0` otherwise yields
`∑_{i, j} p(i) |S(i, j) - Shat(i, j)| ≤ 2 ∑_{i, j} |P(i, j) - Phat(i, j)|`. -/
theorem row_normalized_l1_sub_le {d : ℕ} (p : Fin d → ℝ) (hp_nn : ∀ i, 0 ≤ p i)
    (S : Matrix (Fin d) (Fin d) ℝ) (hS_nn : ∀ i j, 0 ≤ S i j)
    (hS_row : ∀ i, ∑ j : Fin d, S i j = 1)
    (Phat : Matrix (Fin d) (Fin d) ℝ) (hPhat_nn : ∀ i j, 0 ≤ Phat i j) :
    let Shat : Matrix (Fin d) (Fin d) ℝ := fun i j =>
      if ∑ j' : Fin d, Phat i j' = 0 then 0 else Phat i j / ∑ j' : Fin d, Phat i j'
    (∑ i : Fin d, ∑ j : Fin d, p i * |S i j - Shat i j|) ≤
      2 * ∑ i : Fin d, ∑ j : Fin d, |p i * S i j - Phat i j| := by
  intro Shat
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  set r := ∑ j' : Fin d, Phat i j'
  have hr_nn : 0 ≤ r := Finset.sum_nonneg fun j' _ => hPhat_nn i j'
  have hrow_diff : |p i - r| ≤ ∑ j : Fin d, |p i * S i j - Phat i j| := by
    have hpi : p i = ∑ j : Fin d, p i * S i j := by rw [← Finset.mul_sum, hS_row i, mul_one]
    conv_lhs =>
      rw [hpi, show (∑ j : Fin d, p i * S i j) - r = ∑ j : Fin d, (p i * S i j - Phat i j) by
        rw [Finset.sum_sub_distrib]]
    exact Finset.abs_sum_le_sum_abs (f := fun j : Fin d => p i * S i j - Phat i j) Finset.univ
  by_cases hr0 : r = 0
  · have hshat0 (j : Fin d) : Shat i j = 0 := by
      dsimp only [Shat]; rw [ite_eq_left_of_eq_true _ _ (eq_true hr0)]
    simp_rw [hshat0, sub_zero, abs_of_nonneg (hS_nn i _)]
    rw [← Finset.mul_sum, hS_row i, mul_one]
    have h1 : p i = |p i - r| := by rw [hr0, sub_zero, abs_of_nonneg (hp_nn i)]
    have hnn : 0 ≤ ∑ j : Fin d, |p i * S i j - Phat i j| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  · have hr_pos : 0 < r := lt_of_le_of_ne hr_nn (Ne.symm hr0)
    have hpt (j : Fin d) : p i * |S i j - Shat i j| ≤
        |p i * S i j - Phat i j| + |1 - p i / r| * Phat i j := by
      have hsh : Shat i j = Phat i j / r := by
        dsimp only [Shat]; exact ite_eq_right_of_eq_false _ _ (eq_false hr0)
      conv_lhs => rw [hsh, ← abs_of_nonneg (hp_nn i), ← abs_mul, mul_sub]
      have hsplit : p i * S i j - p i * (Phat i j / r) =
          (p i * S i j - Phat i j) + (1 - p i / r) * Phat i j := by ring
      rw [hsplit]
      calc |(p i * S i j - Phat i j) + (1 - p i / r) * Phat i j|
          ≤ |p i * S i j - Phat i j| + |(1 - p i / r) * Phat i j| := abs_add_le _ _
        _ = |p i * S i j - Phat i j| + |1 - p i / r| * Phat i j := by
            rw [abs_mul, abs_of_nonneg (hPhat_nn i j)]
    have hmul_r : |1 - p i / r| * r = |p i - r| := by
      calc |1 - p i / r| * r = |1 - p i / r| * |r| := by rw [abs_of_pos hr_pos]
        _ = |(1 - p i / r) * r| := (abs_mul _ _).symm
        _ = |p i - r| := by rw [sub_mul, one_mul, div_mul_cancel₀ _ hr_pos.ne', abs_sub_comm]
    calc ∑ j : Fin d, p i * |S i j - Shat i j|
        ≤ ∑ j : Fin d, (|p i * S i j - Phat i j| + |1 - p i / r| * Phat i j) :=
          Finset.sum_le_sum fun j _ => hpt j
      _ = (∑ j : Fin d, |p i * S i j - Phat i j|) + |1 - p i / r| * r := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = (∑ j : Fin d, |p i * S i j - Phat i j|) + |p i - r| := by rw [hmul_r]
      _ ≤ 2 * ∑ j : Fin d, |p i * S i j - Phat i j| := by linarith

/-- **Markov-chain `L¹` history telescoping bound**: if `S_t` is row-stochastic with exact
marginals `p_t`, and `Shat_t` is sub-stochastic (`Shat_t ≥ 0`, row sums `≤ 1`), then the `L¹`
distance between the length-`(T + 1)` history distributions is bounded by
`∑ |p_0 - p0hat| + ∑_{t < T} ∑_{i, j} p_t(i) |S_t(i, j) - Shat_t(i, j)|`. -/
theorem markov_history_l1_sub_le {d : ℕ} (T : ℕ)
    (p : Fin (T + 1) → Fin d → ℝ) (hp_nn : ∀ t i, 0 ≤ p t i)
    (p0hat : Fin d → ℝ)
    (S : Fin T → Matrix (Fin d) (Fin d) ℝ) (hS_nn : ∀ t i j, 0 ≤ S t i j)
    (hmarg : ∀ (t : Fin T) (j : Fin d), ∑ i : Fin d, p ⟨t.val, by omega⟩ i * S t i j =
      p ⟨t.val + 1, by omega⟩ j)
    (Shat : Fin T → Matrix (Fin d) (Fin d) ℝ) (hShat_nn : ∀ t i j, 0 ≤ Shat t i j)
    (hShat_row : ∀ t i, ∑ j : Fin d, Shat t i j ≤ 1) :
    (∑ h : Fin (T + 1) → Fin d,
      |p 0 (h 0) * (∏ t : Fin T, S t (h ⟨t.val, by omega⟩) (h ⟨t.val + 1, by omega⟩)) -
        p0hat (h 0) * (∏ t : Fin T, Shat t (h ⟨t.val, by omega⟩) (h ⟨t.val + 1, by omega⟩))|) ≤
      (∑ i : Fin d, |p 0 i - p0hat i|) +
        ∑ t : Fin T, ∑ i : Fin d, ∑ j : Fin d, p ⟨t.val, by omega⟩ i * |S t i j - Shat t i j| := by
  let ν (k : ℕ) (h : Fin (T + 1) → Fin d) : ℝ :=
    p 0 (h 0) *
      ∏ t : Fin T,
        (if t.val < k then S t (h ⟨t.val, by omega⟩) (h ⟨t.val + 1, by omega⟩)
         else Shat t (h ⟨t.val, by omega⟩) (h ⟨t.val + 1, by omega⟩))
  have hνT (h : Fin (T + 1) → Fin d) :
      ν T h = p 0 (h 0) * ∏ t : Fin T, S t (h ⟨t.val, by omega⟩) (h ⟨t.val + 1, by omega⟩) := by
    dsimp only [ν]; congr 1
    refine Finset.prod_congr rfl fun t _ => ite_eq_left_of_eq_true _ _ (eq_true t.isLt)
  have hν0 (h : Fin (T + 1) → Fin d) :
      ν 0 h = p 0 (h 0) * ∏ t : Fin T, Shat t (h ⟨t.val, by omega⟩) (h ⟨t.val + 1, by omega⟩) := by
    dsimp only [ν]; simp
  have hstep0 :
      (∑ h : Fin (T + 1) → Fin d,
        |ν 0 h - p0hat (h 0) * ∏ t : Fin T, Shat t (h ⟨t.val, by omega⟩) (h ⟨t.val +
          1, by omega⟩)|) ≤
        ∑ i : Fin d, |p 0 i - p0hat i| := by
    rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (T + 1) => Fin d))
      (fun p : Fin d × (Fin T → Fin d) =>
        |ν 0 (Fin.cons (α := fun _ => Fin d) p.1 p.2) -
          p0hat (Fin.cons (α := fun _ => Fin d) p.1 p.2 0) *
          ∏ t : Fin T, Shat t (Fin.cons (α := fun _ => Fin d) p.1 p.2 ⟨t.val, by omega⟩)
            (Fin.cons (α := fun _ => Fin d) p.1 p.2 ⟨t.val + 1, by omega⟩)|)
      _ fun _ => rfl, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun x _ => ?_
    have hrew (r : Fin T → Fin d) :
        |ν 0 (Fin.cons (α := fun _ => Fin d) x r) -
          p0hat (Fin.cons (α := fun _ => Fin d) x r 0) *
          ∏ t : Fin T, Shat t (Fin.cons (α := fun _ => Fin d) x r ⟨t.val, by omega⟩)
            (Fin.cons (α := fun _ => Fin d) x r ⟨t.val + 1, by omega⟩)| =
        |p 0 x - p0hat x| *
          ∏ t : Fin T, Shat ⟨0 + t.val, by omega⟩
            (if ht : t.val = 0 then x else r ⟨t.val - 1, by omega⟩) (r t) := by
      rw [hν0, Fin.cons_zero, ← sub_mul, abs_mul,
        abs_of_nonneg (Finset.prod_nonneg fun t _ => hShat_nn _ _ _)]
      congr 1
      refine Finset.prod_congr rfl fun t _ => ?_
      have hidx : (⟨0 + t.val, by omega⟩ : Fin T) = t := Fin.ext (by simp)
      have hsuc : Fin.cons (α := fun _ => Fin d) x r ⟨t.val + 1, by omega⟩ = r t := by
        have : (⟨t.val + 1, by omega⟩ : Fin (T + 1)) = t.succ := rfl
        rw [this, Fin.cons_succ]
      rw [hidx, hsuc]
      congr 1
      by_cases ht0 : t.val = 0
      · simp only [ht0, ↓reduceDIte]
        exact Fin.cons_zero (α := fun _ => Fin d) x r
      · simp only [ht0, ↓reduceDIte]
        have : (⟨t.val, by omega⟩ : Fin (T + 1)) = Fin.succ ⟨t.val - 1, by omega⟩ :=
          Fin.ext (by simp; omega)
        rw [this, Fin.cons_succ]
    simp_rw [hrew, ← Finset.mul_sum]
    have hss := substochastic_suffix_sum_le_one T Shat hShat_nn hShat_row 0 (Nat.zero_le T) x
    have hss' : (∑ r : Fin T → Fin d,
        ∏ t : Fin T, Shat ⟨0 + t.val, by omega⟩
          (if ht : t.val = 0 then x else r ⟨t.val - 1, by omega⟩) (r t)) ≤ 1 := by
      simpa only [Nat.sub_zero] using hss
    calc |p 0 x - p0hat x| * _ ≤ |p 0 x - p0hat x| * 1 :=
          mul_le_mul_of_nonneg_left hss' (abs_nonneg _)
      _ = |p 0 x - p0hat x| := mul_one _
  have hstepk (k : Fin T) :
      (∑ h : Fin (T + 1) → Fin d, |ν (k.val + 1) h - ν k.val h|) ≤
        ∑ i : Fin d, ∑ j : Fin d, p ⟨k.val, by omega⟩ i * |S k i j - Shat k i j| := by
    let split3 : (Fin (T + 1) → Fin d) ≃
        ((Fin k.val → Fin d) × Fin d × Fin d × (Fin (T - (k.val + 1)) → Fin d)) :=
      { toFun := fun h =>
          (fun a => h ⟨a.val, by omega⟩, h ⟨k.val, by omega⟩, h ⟨k.val + 1, by omega⟩,
            fun b => h ⟨k.val + 2 + b.val, by omega⟩)
        invFun := fun ⟨pre, i, j, suf⟩ idx =>
          if h1 : idx.val < k.val then pre ⟨idx.val, h1⟩
          else if h2 : idx.val = k.val then i
          else if h3 : idx.val = k.val + 1 then j
          else suf ⟨idx.val - (k.val + 2), by omega⟩
        left_inv := fun h => by
          funext idx; dsimp only
          by_cases h1 : idx.val < k.val
          · rw [dite_eq_left h1]
          · by_cases h2 : idx.val = k.val
            · rw [dite_eq_right h1, dite_eq_left h2]; exact congrArg h (Fin.ext h2.symm)
            · by_cases h3 : idx.val = k.val + 1
              · rw [dite_eq_right h1, dite_eq_right h2, dite_eq_left h3]
                exact congrArg h (Fin.ext h3.symm)
              · rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3]
                exact congrArg h (Fin.ext (by dsimp only; omega))
        right_inv := fun ⟨pre, i, j, suf⟩ => by
          refine Prod.ext (funext fun a => by simp [a.isLt]) (Prod.ext ?_ (Prod.ext ?_ ?_))
          · simp
          · have h1 : ¬ k.val + 1 < k.val := by omega
            simp [h1]
          · funext b
            have h1 : ¬ k.val + 2 + b.val < k.val := by omega
            have h2 : k.val + 2 + b.val ≠ k.val := by omega
            have h3 : k.val + 2 + b.val ≠ k.val + 1 := by omega
            simp only [h1, h2, h3, ↓reduceDIte]
            congr 1; apply Fin.ext; dsimp only; omega }
    rw [← Fintype.sum_equiv split3.symm _ _ fun _ => rfl]
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ => ?_
    have hfac (pre : Fin k.val → Fin d) (suf : Fin (T - (k.val + 1)) → Fin d) :
        |ν (k.val + 1) (split3.symm (pre, i, j, suf)) - ν k.val (split3.symm (pre, i, j, suf))| =
          (p 0 (if hk0 : k.val = 0 then i else pre ⟨0, by omega⟩) *
            ∏ t : Fin k.val, S ⟨t.val, by omega⟩ (pre t)
              (if ht : t.val + 1 < k.val then pre ⟨t.val + 1, ht⟩ else i)) *
          |S k i j - Shat k i j| *
          (∏ t : Fin (T - (k.val + 1)), Shat ⟨(k.val + 1) + t.val, by omega⟩
            (if ht : t.val = 0 then j else suf ⟨t.val - 1, by omega⟩) (suf t)) := by
      set h := split3.symm (pre, i, j, suf)
      have hh_lt (a : ℕ) (ha : a < k.val) : h ⟨a, by omega⟩ = pre ⟨a, ha⟩ := by
        simp [h, split3, ha]
      have hh_k : h ⟨k.val, by omega⟩ = i := by simp [h, split3]
      have hh_k1 : h ⟨k.val + 1, by omega⟩ = j := by
        have h1 : ¬ k.val + 1 < k.val := by omega
        simp [h, split3, h1]
      have hh_gt (b : ℕ) (hb : b < T - (k.val + 1)) : h ⟨k.val + 2 + b, by omega⟩ =
        suf ⟨b, hb⟩ := by
        have h1 : ¬ k.val + 2 + b < k.val := by omega
        have h2 : k.val + 2 + b ≠ k.val := by omega
        have h3 : k.val + 2 + b ≠ k.val + 1 := by omega
        dsimp only [h, split3, Equiv.coe_fn_symm_mk]
        simp only [h1, h2, h3, ↓reduceDIte]
        congr 1; apply Fin.ext; dsimp only; omega
      have h0_eq : h 0 = if hk0 : k.val = 0 then i else pre ⟨0, by omega⟩ := by
        by_cases hk0 : k.val = 0
        · simp only [hk0, ↓reduceDIte]
          have : (0 : Fin (T + 1)) = ⟨k.val, by omega⟩ := Fin.ext (by simp [hk0])
          rw [this, hh_k]
        · simp only [hk0, ↓reduceDIte]; exact hh_lt 0 (by omega)
      have hprod_split (m_cut : ℕ) (hm1 : k.val ≤ m_cut) (hm2 : m_cut ≤ k.val + 1) :
          (∏ t : Fin T, if t.val < m_cut then S t (h ⟨t.val, by omega⟩) (h ⟨t.val + 1, by omega⟩)
            else Shat t (h ⟨t.val, by omega⟩) (h ⟨t.val + 1, by omega⟩)) =
          (∏ t : Fin k.val, S ⟨t.val, by omega⟩ (pre t)
            (if ht : t.val + 1 < k.val then pre ⟨t.val + 1, ht⟩ else i)) *
          (if k.val < m_cut then S k i j else Shat k i j) *
          (∏ t : Fin (T - (k.val + 1)), Shat ⟨(k.val + 1) + t.val, by omega⟩
            (if ht : t.val = 0 then j else suf ⟨t.val - 1, by omega⟩) (suf t)) := by
        have hpart : (Finset.univ : Finset (Fin T)) =
            (Finset.univ.filter fun t : Fin T => t.val < k.val) ∪
            ({k} ∪ (Finset.univ.filter fun t : Fin T => k.val < t.val)) := by
          ext t; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
            Finset.mem_singleton, true_and, true_iff]
          rcases lt_trichotomy t.val k.val with hlt | heq | hgt
          · exact Or.inl hlt
          · exact Or.inr (Or.inl (Fin.ext heq))
          · exact Or.inr (Or.inr hgt)
        have hd1 : Disjoint (Finset.univ.filter fun t : Fin T => t.val < k.val)
            ({k} ∪ (Finset.univ.filter fun t : Fin T => k.val < t.val)) := by
          rw [Finset.disjoint_left]; intro t ht h2
          have hlt := (Finset.mem_filter.mp ht).2
          rcases Finset.mem_union.mp h2 with hk' | hgt
          · rw [Finset.mem_singleton.mp hk'] at hlt; exact lt_irrefl _ hlt
          · exact lt_asymm hlt (Finset.mem_filter.mp hgt).2
        have hd2 : Disjoint ({k} : Finset (Fin T))
            (Finset.univ.filter fun t : Fin T => k.val < t.val) := by
          rw [Finset.disjoint_singleton_left]; simp
        conv_lhs => rw [hpart, Finset.prod_union hd1, Finset.prod_union hd2, Finset.prod_singleton]
        rw [← mul_assoc]
        congr 1
        · congr 1
          · refine Finset.prod_bij (fun t ht => ⟨t.val, (Finset.mem_filter.mp ht).2⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun a _ b _ hab => Fin.ext (by simpa using congrArg Fin.val hab))
              (fun a _ => ⟨⟨a.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isLt⟩,
                Fin.ext rfl⟩)
              fun t ht => ?_
            have hlt : t.val < k.val := (Finset.mem_filter.mp ht).2
            rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega : t.val < m_cut)), hh_lt t.val hlt]
            congr 1
            by_cases ht1 : t.val + 1 < k.val
            · simp only [ht1, ↓reduceDIte]; exact hh_lt (t.val + 1) ht1
            · simp only [ht1, ↓reduceDIte]
              have heq : (⟨t.val + 1, by omega⟩ : Fin (T + 1)) = ⟨k.val, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              rw [heq, hh_k]
          · rw [hh_k, hh_k1]
        · refine Finset.prod_bij (fun t ht => ⟨t.val - (k.val + 1), by
              have := (Finset.mem_filter.mp ht).2; omega⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun a ha b hb hab => Fin.ext (by
              have h1 := (Finset.mem_filter.mp ha).2
              have h2 := (Finset.mem_filter.mp hb).2
              have hv := congrArg Fin.val hab; dsimp at hv; omega))
            (fun b _ => ⟨⟨(k.val + 1) + b.val, by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
              Fin.ext (by dsimp; omega)⟩)
            fun t ht => ?_
          have hgt : k.val < t.val := (Finset.mem_filter.mp ht).2
          rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega : ¬ t.val < m_cut))]
          have hidx : t = ⟨(k.val + 1) + (t.val - (k.val + 1)), by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have h1 : h ⟨t.val, by omega⟩ =
              if ht0 : t.val - (k.val + 1) = 0 then j
              else suf ⟨t.val - (k.val + 1) - 1, by omega⟩ := by
            by_cases ht0 : t.val - (k.val + 1) = 0
            · simp only [ht0, ↓reduceDIte]
              have : (⟨t.val, by omega⟩ : Fin (T + 1)) = ⟨k.val + 1, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              rw [this, hh_k1]
            · simp only [ht0, ↓reduceDIte]
              have : (⟨t.val, by omega⟩ : Fin (T + 1)) =
                  ⟨k.val + 2 + (t.val - (k.val + 1) - 1), by omega⟩ := Fin.ext (by dsimp; omega)
              rw [this, hh_gt _ (by omega)]
          have h2 : h ⟨t.val + 1, by omega⟩ = suf ⟨t.val - (k.val + 1), by omega⟩ := by
            have : (⟨t.val + 1, by omega⟩ : Fin (T + 1)) =
                ⟨k.val + 2 + (t.val - (k.val + 1)), by omega⟩ := Fin.ext (by dsimp; omega)
            rw [this, hh_gt _ (by omega)]
          rw [h1, h2]
          exact congrFun (congrFun (congrArg Shat hidx) _) _
      dsimp only [ν]
      rw [h0_eq, hprod_split (k.val + 1) (by omega) le_rfl, hprod_split k.val le_rfl (by omega)]
      simp only [Nat.lt_succ_self, lt_irrefl, ↓reduceIte]
      have hsub :
          p 0 (if hk0 : k.val = 0 then i else pre ⟨0, by omega⟩) *
            ((∏ t : Fin k.val, S ⟨t.val, by omega⟩ (pre t)
              (if ht : t.val + 1 < k.val then pre ⟨t.val + 1, ht⟩ else i)) *
              S k i j *
              (∏ t : Fin (T - (k.val + 1)), Shat ⟨(k.val + 1) + t.val, by omega⟩
                (if ht : t.val = 0 then j else suf ⟨t.val - 1, by omega⟩) (suf t))) -
          p 0 (if hk0 : k.val = 0 then i else pre ⟨0, by omega⟩) *
            ((∏ t : Fin k.val, S ⟨t.val, by omega⟩ (pre t)
              (if ht : t.val + 1 < k.val then pre ⟨t.val + 1, ht⟩ else i)) *
              Shat k i j *
              (∏ t : Fin (T - (k.val + 1)), Shat ⟨(k.val + 1) + t.val, by omega⟩
                (if ht : t.val = 0 then j else suf ⟨t.val - 1, by omega⟩) (suf t))) =
          (p 0 (if hk0 : k.val = 0 then i else pre ⟨0, by omega⟩) *
            ∏ t : Fin k.val, S ⟨t.val, by omega⟩ (pre t)
              (if ht : t.val + 1 < k.val then pre ⟨t.val + 1, ht⟩ else i)) *
          (S k i j - Shat k i j) *
          (∏ t : Fin (T - (k.val + 1)), Shat ⟨(k.val + 1) + t.val, by omega⟩
            (if ht : t.val = 0 then j else suf ⟨t.val - 1, by omega⟩) (suf t)) := by ring
      rw [hsub, abs_mul, abs_mul,
        abs_of_nonneg (mul_nonneg (hp_nn 0 _) (Finset.prod_nonneg fun _ _ => hS_nn _ _ _)),
        abs_of_nonneg (Finset.prod_nonneg fun _ _ => hShat_nn _ _ _)]
    simp_rw [hfac, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [markov_prefix_marginal T p S hmarg k.val (by omega) i]
    have hss := substochastic_suffix_sum_le_one T Shat hShat_nn hShat_row (k.val + 1) (by omega) j
    calc p ⟨k.val, by omega⟩ i * |S k i j - Shat k i j| * _
        ≤ p ⟨k.val, by omega⟩ i * |S k i j - Shat k i j| * 1 :=
          mul_le_mul_of_nonneg_left hss (mul_nonneg (hp_nn _ _) (abs_nonneg _))
      _ = p ⟨k.val, by omega⟩ i * |S k i j - Shat k i j| := mul_one _
  have htel (h : Fin (T + 1) → Fin d) :
      |ν T h - ν 0 h| ≤ ∑ k : Fin T, |ν (k.val + 1) h - ν k.val h| := by
    have hsum : ν T h - ν 0 h = ∑ k : Fin T, (ν (k.val + 1) h - ν k.val h) := by
      rw [Fin.sum_univ_eq_sum_range (fun k => ν (k + 1) h - ν k h) T,
        Finset.sum_range_sub (fun k => ν k h) T]
    rw [hsum]; exact Finset.abs_sum_le_sum_abs _ _
  calc ∑ h : Fin (T + 1) → Fin d,
        |p 0 (h 0) * (∏ t : Fin T, S t (h ⟨t.val, by omega⟩) (h ⟨t.val + 1, by omega⟩)) -
          p0hat (h 0) * (∏ t : Fin T, Shat t (h ⟨t.val, by omega⟩) (h ⟨t.val + 1, by omega⟩))|
      = ∑ h : Fin (T + 1) → Fin d,
          |ν T h - p0hat (h 0) * ∏ t : Fin T, Shat t (h ⟨t.val, by omega⟩) (h ⟨t.val +
            1, by omega⟩)| :=
        Finset.sum_congr rfl fun h _ => by rw [hνT h]
    _ ≤ ∑ h : Fin (T + 1) → Fin d,
          (|ν 0 h - p0hat (h 0) * ∏ t : Fin T, Shat t (h ⟨t.val, by omega⟩) (h ⟨t.val +
            1, by omega⟩)| +
            |ν T h - ν 0 h|) :=
        Finset.sum_le_sum fun h _ => by
          have : ν T h - p0hat (h 0) * ∏ t : Fin T, Shat t (h ⟨t.val, by omega⟩) (h ⟨t.val +
            1, by omega⟩) =
              (ν 0 h - p0hat (h 0) * ∏ t : Fin T, Shat t (h ⟨t.val, by omega⟩) (h ⟨t.val +
                1, by omega⟩)) +
              (ν T h - ν 0 h) := by ring
          rw [this]; exact abs_add_le _ _
    _ ≤ (∑ h : Fin (T + 1) → Fin d,
          |ν 0 h - p0hat (h 0) * ∏ t : Fin T, Shat t (h ⟨t.val, by omega⟩) (h ⟨t.val +
            1, by omega⟩)|) +
        ∑ h : Fin (T + 1) → Fin d, ∑ k : Fin T, |ν (k.val + 1) h - ν k.val h| := by
        rw [Finset.sum_add_distrib]
        exact add_le_add le_rfl (Finset.sum_le_sum fun h _ => htel h)
    _ = (∑ h : Fin (T + 1) → Fin d,
          |ν 0 h - p0hat (h 0) * ∏ t : Fin T, Shat t (h ⟨t.val, by omega⟩) (h ⟨t.val +
            1, by omega⟩)|) +
        ∑ k : Fin T, ∑ h : Fin (T + 1) → Fin d, |ν (k.val + 1) h - ν k.val h| := by
        rw [Finset.sum_comm]
    _ ≤ (∑ i : Fin d, |p 0 i - p0hat i|) +
        ∑ k : Fin T, ∑ i : Fin d, ∑ j : Fin d, p ⟨k.val, by omega⟩ i * |S k i j - Shat k i j| :=
        add_le_add hstep0 (Finset.sum_le_sum fun k _ => hstepk k)

end Papers.arxiv_2403_02543
