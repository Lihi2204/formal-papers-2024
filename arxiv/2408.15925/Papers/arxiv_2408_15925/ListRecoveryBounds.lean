module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yeyuan Chen, Zihan Zhang, "Explicit Folded
   Reed-Solomon and Multiplicity Codes Achieve Relaxed Generalized Singleton Bounds",
   arXiv:2408.15925 (v3), https://arxiv.org/abs/2408.15925v3. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.FoldedReedSolomon
public import PaperLib.InformationTheory.Coding.ListRecovery
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic

import Papers.arxiv_2408_15925.AffineHypergraph
import Papers.arxiv_2408_15925.FoldedRSListDecoding
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# List-Recovery Lower and Upper Bounds for Folded Reed-Solomon Codes

This module formalizes Section 3.1 of Chen and Zhang (`arXiv:2408.15925v3`), establishing:
1. The cyclic-interval balanced family and linear-independence construction (`cl:distinct`) proving
   non-list-recoverability at `⌈(L + 1 - ℓ)(n - p) / (L + 1)⌉ / n`
   (`not_isListRecoverable_ceil_frs`) and the sharp repaired forms of `thm:listrec`
   (`thm_listrec_lt`).
2. The verbatim clean upper bound `thm_bound_clean` / `cor_bound_clean_app` (`+ 5 / n`) and the
   exponential list-size lower bound `cor_rewrite_bound` / `cor_FRSnot`.

(See `PaperLib.InformationTheory.Coding.ListRecoveryConjectures` for
`InformationTheory.TightListRecoveryConjecture` and `ListRecoverySpecial` for `thm_special`.)
-/

namespace Papers.arxiv_2408_15925

public section

open InformationTheory Polynomial

/-! ### Cyclic-interval balanced subsets (`T_{p+1}, ..., T_n`) -/

section BalancedSubsets

private lemma mod_add_inj_of_lt {M ℓ : ℕ} (hℓM : ℓ < M) (a : ℕ) :
    ∀ u₁ u₂ : ℕ, u₁ < ℓ → u₂ < ℓ → (a + u₁) % M = (a + u₂) % M → u₁ = u₂ := by
  intro u₁ u₂ hu₁ hu₂ hmod
  wlog hle : u₁ ≤ u₂ generalizing u₁ u₂
  · exact (this u₂ u₁ hu₂ hu₁ hmod.symm (Nat.le_of_not_ge hle)).symm
  have hdiv1 := Nat.div_add_mod (a + u₁) M
  have hdiv2 := Nat.div_add_mod (a + u₂) M
  have hdiff : M * ((a + u₂) / M - (a + u₁) / M) = u₂ - u₁ := by
    have hmul_le : M * ((a + u₁) / M) ≤ M * ((a + u₂) / M) := by omega
    rw [Nat.mul_sub_left_distrib]
    omega
  by_cases hq : (a + u₂) / M - (a + u₁) / M = 0
  · rw [hq, mul_zero] at hdiff
    omega
  · have hge : M ≤ M * ((a + u₂) / M - (a + u₁) / M) :=
      Nat.le_mul_of_pos_right M (Nat.pos_of_ne_zero hq)
    omega

private def cyclicIntervalFinset (ℓ L : ℕ) (r : ℕ) : Finset (Fin (L + 1)) :=
  Finset.univ.image fun u : Fin ℓ ↦
    (⟨(r * ℓ + (u : ℕ)) % (L + 1), Nat.mod_lt _ (Nat.succ_pos L)⟩ : Fin (L + 1))

private lemma card_cyclicIntervalFinset {ℓ L : ℕ} (hℓL : ℓ ≤ L) (r : ℕ) :
    (cyclicIntervalFinset ℓ L r).card = ℓ := by
  rw [cyclicIntervalFinset, Finset.card_image_of_injective]
  · simp
  · intro u₁ u₂ heq
    have hmod : (r * ℓ + (u₁ : ℕ)) % (L + 1) = (r * ℓ + (u₂ : ℕ)) % (L + 1) :=
      congrArg Fin.val heq
    exact Fin.ext (mod_add_inj_of_lt (by omega) (r * ℓ) u₁.1 u₂.1 u₁.isLt u₂.isLt hmod)

private lemma div_mul_add_mod_lt {m ℓ L : ℕ} (hℓpos : 0 < ℓ) (hℓL : ℓ ≤ L) (v : Fin (L + 1)) :
    ℓ * m / (L + 1) ≤ (Finset.univ.filter fun r : Fin m ↦ v ∈ cyclicIntervalFinset ℓ L r).card := by
  let A : Finset (Fin m) := Finset.univ.filter fun r : Fin m ↦ v ∈ cyclicIntervalFinset ℓ L r
  let B : Finset (Fin (ℓ * m)) := Finset.univ.filter fun t : Fin (ℓ * m) ↦ t.1 % (L + 1) = v.1
  let Q : Fin (ℓ * m / (L + 1)) → B := fun q ↦
    ⟨⟨q.1 * (L + 1) + v.1, by
      have h1 : q.1 ≤ ℓ * m / (L + 1) - 1 := Nat.le_pred_of_lt q.isLt
      have h2 : (ℓ * m / (L + 1)) * (L + 1) ≤ ℓ * m := Nat.div_mul_le_self (ℓ * m) (L + 1)
      have h3 : q.1 * (L + 1) + (L + 1) ≤ (ℓ * m / (L + 1)) * (L + 1) := by
        calc
          q.1 * (L + 1) + (L + 1) = (q.1 + 1) * (L + 1) := by ring
          _ ≤ (ℓ * m / (L + 1)) * (L + 1) := Nat.mul_le_mul_right (L + 1) (by omega)
      have hv : v.1 < L + 1 := v.isLt
      omega⟩,
      by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        change (q.1 * (L + 1) + v.1) % (L + 1) = v.1
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt v.isLt]⟩
  have hQ_inj : Function.Injective Q := by
    intro q₁ q₂ h
    have heq : q₁.1 * (L + 1) + v.1 = q₂.1 * (L + 1) + v.1 :=
      congrArg (fun z : B ↦ z.1.1) h
    have hmul : q₁.1 * (L + 1) = q₂.1 * (L + 1) := by omega
    exact Fin.ext (Nat.mul_right_cancel (Nat.succ_pos L) hmul)
  have hQB : ℓ * m / (L + 1) ≤ B.card := by
    calc
      ℓ * m / (L + 1) = Fintype.card (Fin (ℓ * m / (L + 1))) := (Fintype.card_fin _).symm
      _ ≤ Fintype.card B := Fintype.card_le_of_injective Q hQ_inj
      _ = B.card := Fintype.card_coe B
  let φ : B → A := fun t ↦
    ⟨⟨t.1.1 / ℓ, Nat.div_lt_of_lt_mul t.1.isLt⟩, by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [cyclicIntervalFinset, Finset.mem_image]
      refine ⟨⟨t.1.1 % ℓ, Nat.mod_lt _ hℓpos⟩, Finset.mem_univ _, Fin.ext ?_⟩
      have hdiv : (t.1.1 / ℓ) * ℓ + t.1.1 % ℓ = t.1.1 := by
        rw [mul_comm]
        exact Nat.div_add_mod t.1.1 ℓ
      change (t.1.1 / ℓ * ℓ + t.1.1 % ℓ) % (L + 1) = v.1
      rw [hdiv]
      exact (Finset.mem_filter.mp t.2).2⟩
  have hφ_inj : Function.Injective φ := by
    intro t₁ t₂ h
    have hq : t₁.1.1 / ℓ = t₂.1.1 / ℓ := congrArg (fun z : A ↦ z.1.1) h
    have hdiv1 : (t₁.1.1 / ℓ) * ℓ + t₁.1.1 % ℓ = t₁.1.1 := by
      rw [mul_comm]; exact Nat.div_add_mod t₁.1.1 ℓ
    have hdiv2 : (t₂.1.1 / ℓ) * ℓ + t₂.1.1 % ℓ = t₂.1.1 := by
      rw [mul_comm]; exact Nat.div_add_mod t₂.1.1 ℓ
    have hm1 : t₁.1.1 % (L + 1) = v.1 := (Finset.mem_filter.mp t₁.2).2
    have hm2 : t₂.1.1 % (L + 1) = v.1 := (Finset.mem_filter.mp t₂.2).2
    have hmod : ((t₁.1.1 / ℓ) * ℓ + t₁.1.1 % ℓ) % (L + 1) =
        ((t₁.1.1 / ℓ) * ℓ + t₂.1.1 % ℓ) % (L + 1) := by
      rw [hdiv1, hq, hdiv2, hm1, hm2]
    have hrem := mod_add_inj_of_lt (by omega) (t₁.1.1 / ℓ * ℓ) (t₁.1.1 % ℓ) (t₂.1.1 % ℓ)
      (Nat.mod_lt _ hℓpos) (Nat.mod_lt _ hℓpos) hmod
    have ht : t₁.1.1 = t₂.1.1 := by
      rw [← hdiv1, ← hdiv2, hq, hrem]
    exact Subtype.ext (Fin.ext ht)
  have hBA : B.card ≤ A.card := by
    calc
      B.card = Fintype.card B := (Fintype.card_coe B).symm
      _ ≤ Fintype.card A := Fintype.card_le_of_injective φ hφ_inj
      _ = A.card := Fintype.card_coe A
  exact hQB.trans hBA

end BalancedSubsets

/-! ### Block-vanishing polynomial construction (`cl:distinct`) and `not_isListRecoverable_ceil_frs`
-/

section LowerBoundConstruction

private lemma logb_gt_one_and_pow_le {ℓ L : ℕ} (hℓ2 : 2 ≤ ℓ) (hℓL : ℓ ≤ L) :
    let m : ℕ := Nat.ceil (Real.logb (ℓ : ℝ) ((L : ℝ) + 1))
    2 ≤ m ∧ L + 1 ≤ ℓ ^ m := by
  dsimp only
  set m : ℕ := Nat.ceil (Real.logb (ℓ : ℝ) ((L : ℝ) + 1))
  have hℓ1R : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 1 < ℓ)
  have hlogℓ : 0 < Real.log (ℓ : ℝ) := Real.log_pos hℓ1R
  have hlog_lt : Real.log (ℓ : ℝ) < Real.log ((L : ℝ) + 1) :=
    Real.log_lt_log (by positivity) (by exact_mod_cast (by omega : ℓ < L + 1))
  have hlogb_gt1 : 1 < Real.logb (ℓ : ℝ) ((L : ℝ) + 1) := by
    dsimp only [Real.logb]
    rw [one_lt_div hlogℓ]
    exact hlog_lt
  have hm2 : 2 ≤ m := by
    by_contra hlt
    have hm1 : m ≤ 1 := by omega
    have hle : Real.logb (ℓ : ℝ) ((L : ℝ) + 1) ≤ (m : ℝ) := Nat.le_ceil _
    have hm1R : (m : ℝ) ≤ 1 := by exact_mod_cast hm1
    linarith
  have hle_ceil : Real.logb (ℓ : ℝ) ((L : ℝ) + 1) ≤ (m : ℝ) := Nat.le_ceil _
  have hlog_le : Real.log ((L : ℝ) + 1) ≤ Real.log (((ℓ ^ m : ℕ) : ℝ)) := by
    dsimp only [Real.logb] at hle_ceil
    rw [div_le_iff₀ hlogℓ] at hle_ceil
    rw [Nat.cast_pow, Real.log_pow]
    exact hle_ceil
  have hpowR : (L : ℝ) + 1 ≤ ((ℓ ^ m : ℕ) : ℝ) :=
    (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog_le
  have hpow : L + 1 ≤ ℓ ^ m := by exact_mod_cast hpowR
  exact ⟨hm2, hpow⟩

private lemma p_floor_eq_div {m k s : ℕ} (hm2 : 2 ≤ m) (hk1 : 1 ≤ k) :
    let q : ℕ := (k - 1) / s
    Nat.floor (((m : ℝ) / ((m : ℝ) - 1)) * (Nat.floor (((k : ℝ) - 1) / (s : ℝ)) : ℝ)) =
      (m * q) / (m - 1) := by
  dsimp only
  have hq : Nat.floor (((k : ℝ) - 1) / (s : ℝ)) = (k - 1) / s := by
    have hk_eq : ((k : ℝ) - 1) / (s : ℝ) = (((k - 1 : ℕ) : ℝ) / (s : ℝ)) := by
      rw [Nat.cast_sub hk1, Nat.cast_one]
    rw [hk_eq, Nat.floor_div_eq_div]
  rw [hq]
  have hm1_eq : (m : ℝ) - 1 = ((m - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  have hfrac :
      ((m : ℝ) / ((m : ℝ) - 1)) * (((k - 1) / s : ℕ) : ℝ) =
        (((m * ((k - 1) / s) : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ)) := by
    rw [hm1_eq, Nat.cast_mul]
    ring
  rw [hfrac, Nat.floor_div_eq_div]

private lemma p_sub_div_eq_q {m q : ℕ} (hm2 : 2 ≤ m) :
    let p : ℕ := (m * q) / (m - 1)
    p - p / m = q := by
  dsimp only
  let a : ℕ := q / (m - 1)
  let r : ℕ := q % (m - 1)
  have hm1_pos : 0 < m - 1 := by omega
  have hr_lt : r < m - 1 := Nat.mod_lt q hm1_pos
  have hq_eq : q = a * (m - 1) + r := by
    dsimp only [a, r]
    rw [mul_comm]
    exact (Nat.div_add_mod q (m - 1)).symm
  have hmq : m * q = r + (m * a + r) * (m - 1) := by
    rw [hq_eq]
    zify [show 1 ≤ m by omega]
    ring
  have hp_eq : (m * q) / (m - 1) = m * a + r := by
    rw [hmq, Nat.add_mul_div_right _ _ hm1_pos, Nat.div_eq_of_lt hr_lt, zero_add]
  have hp_div : (m * q) / (m - 1) / m = a := by
    rw [hp_eq, add_comm, mul_comm m a, Nat.add_mul_div_right _ _ (by omega),
      Nat.div_eq_of_lt (by omega : r < m), zero_add]
  have ha_le : a ≤ m * a + r :=
    Nat.le_trans (Nat.le_mul_of_pos_left a (by omega)) (Nat.le_add_right _ r)
  have hsub : m * a + r - a = a * (m - 1) + r := by
    zify [show 1 ≤ m by omega, ha_le]
    ring
  rw [hp_div, hp_eq, hsub, ← hq_eq]

private lemma count_mod_ne_le {p m : ℕ} (hm : 0 < m) (t : Fin m) :
    (Finset.univ.filter fun i : Fin p ↦ i.1 % m ≠ t.1).card ≤ p - p / m := by
  let S_eq : Finset (Fin p) := Finset.univ.filter fun i : Fin p ↦ i.1 % m = t.1
  let f : Fin (p / m) → S_eq := fun u ↦
    ⟨⟨u.1 * m + t.1, by
      have h1 : u.1 ≤ p / m - 1 := Nat.le_pred_of_lt u.isLt
      have h2 : (p / m) * m ≤ p := Nat.div_mul_le_self p m
      have h3 : u.1 * m + m ≤ (p / m) * m := by
        calc
          u.1 * m + m = (u.1 + 1) * m := by ring
          _ ≤ (p / m) * m := Nat.mul_le_mul_right m (by omega)
      have ht : t.1 < m := t.isLt
      omega⟩,
      by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        change (u.1 * m + t.1) % m = t.1
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt t.isLt]⟩
  have hf_inj : Function.Injective f := by
    intro u₁ u₂ h
    have heq : u₁.1 * m + t.1 = u₂.1 * m + t.1 := congrArg (fun z : S_eq ↦ z.1.1) h
    have hmul : u₁.1 * m = u₂.1 * m := by omega
    exact Fin.ext (Nat.mul_right_cancel hm hmul)
  have hle : p / m ≤ S_eq.card := by
    calc
      p / m = Fintype.card (Fin (p / m)) := (Fintype.card_fin _).symm
      _ ≤ Fintype.card S_eq := Fintype.card_le_of_injective f hf_inj
      _ = S_eq.card := Fintype.card_coe S_eq
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin p)))
    (fun i : Fin p ↦ i.1 % m = t.1)
  rw [Finset.card_univ, Fintype.card_fin] at hpart
  change S_eq.card + (Finset.univ.filter fun i : Fin p ↦ i.1 % m ≠ t.1).card = p at hpart
  omega

/-- **Claim (`cl:distinct`)**: The `m` block-vanishing polynomials `f_0, ..., f_{m-1}` of degree
`< k` are `F`-linearly independent over `F`. -/
theorem cl_distinct {F : Type*} [Field F] {s n k m p : ℕ} {γ : F} {α : Fin n → F}
    (hs : 1 ≤ s) (hα : IsAppropriateEvalPoints s γ α) (hm : 1 ≤ m) (hmp : m ≤ p) (hpn : p ≤ n)
    (hqs : s * (p - p / m) < k) :
    let Q : Fin n → F[X] := fun i ↦ ∏ j : Fin s, (X - C (γ ^ (j : ℕ) * α i))
    let f : Fin m → F[X] := fun t ↦
      ∏ i : Fin p, if (i : ℕ) % m ≠ (t : ℕ) then Q ⟨i.1, i.2.trans_le hpn⟩ else 1
    (∀ t : Fin m, f t ∈ Polynomial.degreeLT F k) ∧ LinearIndependent F f := by
  dsimp only
  let Q : Fin n → F[X] := fun i ↦ ∏ j : Fin s, (X - C (γ ^ (j : ℕ) * α i))
  let f : Fin m → F[X] := fun t ↦
    ∏ i : Fin p, if (i : ℕ) % m ≠ (t : ℕ) then Q ⟨i.1, i.2.trans_le hpn⟩ else 1
  have hQ_monic : ∀ i : Fin n, (Q i).Monic := fun i ↦
    monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
  have hQ_deg : ∀ i : Fin n, (Q i).natDegree = s := fun i ↦ by
    rw [natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _]
    rw [Finset.sum_congr rfl fun j _ ↦ natDegree_X_sub_C _]
    simp
  have hf_mem : ∀ t : Fin m, f t ∈ Polynomial.degreeLT F k := by
    intro t
    have hmon : (f t).Monic := monic_prod_of_monic _ _ fun i _ ↦ by
      split_ifs
      · exact hQ_monic _
      · exact monic_one
    have hne : f t ≠ 0 := hmon.ne_zero
    rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree hne]
    refine Nat.cast_lt.mpr ?_
    have hdeg_eq :
        (f t).natDegree =
          ∑ i : Fin p, (if (i : ℕ) % m ≠ (t : ℕ) then Q ⟨i.1, i.2.trans_le hpn⟩ else 1).natDegree :=
      natDegree_prod_of_monic _ _ fun i _ ↦ by
        split_ifs
        · exact hQ_monic _
        · exact monic_one
    have hterm :
        ∀ i : Fin p,
          (if (i : ℕ) % m ≠ (t : ℕ) then Q ⟨i.1, i.2.trans_le hpn⟩ else 1).natDegree =
            if (i : ℕ) % m ≠ (t : ℕ) then s else 0 := by
      intro i
      split_ifs
      · exact hQ_deg _
      · simp
    rw [hdeg_eq]
    simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
      mul_comm _ s]
    have hle := count_mod_ne_le (p := p) hm t
    exact (Nat.mul_le_mul_left s hle).trans_lt hqs
  have hli : LinearIndependent F f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc t₀
    have ht₀_n : (t₀ : ℕ) < n := t₀.isLt.trans_le (hmp.trans hpn)
    let i₀ : Fin n := ⟨t₀.1, ht₀_n⟩
    have heval0 : (∑ t : Fin m, c t • f t).eval (α i₀) = 0 := by
      rw [hc, eval_zero]
    rw [← Polynomial.coe_evalRingHom, map_sum] at heval0
    simp_rw [Polynomial.coe_evalRingHom] at heval0
    have hvanish : ∀ t : Fin m, t ≠ t₀ → (f t).eval (α i₀) = 0 := by
      intro t htt₀
      let j₀ : Fin p := ⟨t₀.1, t₀.isLt.trans_le hmp⟩
      have hne_mod : (j₀ : ℕ) % m ≠ (t : ℕ) := by
        dsimp only [j₀]
        rw [Nat.mod_eq_of_lt t₀.isLt]
        exact Fin.val_ne_of_ne htt₀.symm
      have hQ_eval : (Q i₀).eval (α i₀) = 0 := by
        dsimp only [Q]
        rw [eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, hs⟩ : Fin s)) (by simp)
      dsimp only [f]
      rw [eval_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hne_mod h]
      exact hQ_eval
    have hnonvanish : (f t₀).eval (α i₀) ≠ 0 := by
      dsimp only [f]
      rw [eval_prod, Finset.prod_ne_zero_iff]
      intro i _
      split_ifs with hmod
      · dsimp only [Q]
        rw [eval_prod, Finset.prod_ne_zero_iff]
        intro j _
        simp only [eval_sub, eval_X, eval_C]
        intro heq
        have hj₀ : (⟨0, hs⟩ : Fin s) = j ∧ i₀ = ⟨i.1, i.2.trans_le hpn⟩ := by
          have hpair := (isAppropriateEvalPoints_iff.mp hα) i₀ ⟨i.1, i.2.trans_le hpn⟩
            ⟨0, hs⟩ j (by simpa using sub_eq_zero.mp heq)
          exact ⟨hpair.2, hpair.1⟩
        have hieq : (i : ℕ) = (t₀ : ℕ) := (congrArg Fin.val hj₀.2).symm
        apply hmod
        rw [hieq, Nat.mod_eq_of_lt t₀.isLt]
      · simp
    have hsingle : ∑ t : Fin m, (c t • f t).eval (α i₀) = c t₀ * (f t₀).eval (α i₀) := by
      rw [Finset.sum_eq_single t₀]
      · simp [smul_eq_C_mul]
      · intro t _ htt₀
        simp [smul_eq_C_mul, hvanish t htt₀]
      · intro hmem
        exact absurd (Finset.mem_univ t₀) hmem
    rw [hsingle] at heval0
    exact (mul_eq_zero.mp heval0).resolve_right hnonvanish
  exact ⟨hf_mem, hli⟩

private lemma p_le_n_of_R_le {s n k m : ℕ} (hs : 1 ≤ s) (hn : 1 ≤ n) (hm2 : 2 ≤ m)
    (hk1 : 1 ≤ k) (hR_le : ((k : ℝ) - 1) / ((s * n : ℕ) : ℝ) ≤ ((m : ℝ) - 1) / (m : ℝ)) :
    let q : ℕ := (k - 1) / s
    (m * q) / (m - 1) ≤ n := by
  dsimp only
  let q : ℕ := (k - 1) / s
  have hsn_pos : (0 : ℝ) < ((s * n : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hs hn)
  have hq_leR : (q : ℝ) ≤ ((k : ℝ) - 1) / (s : ℝ) := by
    have h1 : q * s ≤ k - 1 := Nat.div_mul_le_self (k - 1) s
    have h1R : (q : ℝ) * (s : ℝ) ≤ (k : ℝ) - 1 := by
      have hsub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk1, Nat.cast_one]
      rw [← hsub]
      exact_mod_cast h1
    exact (le_div_iff₀ (Nat.cast_pos.mpr hs)).mpr h1R
  have hk_leR : (k : ℝ) - 1 ≤ ((m : ℝ) - 1) / (m : ℝ) * ((s : ℝ) * (n : ℝ)) := by
    have h := (div_le_iff₀ hsn_pos).mp hR_le
    simpa [Nat.cast_mul, mul_assoc] using h
  have hm1R : (m : ℝ) - 1 = ((m - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  have hmq_le : ((m * q : ℕ) : ℝ) ≤ ((m - 1 : ℕ) : ℝ) * (n : ℝ) := by
    rw [Nat.cast_mul, ← hm1R]
    calc
      (m : ℝ) * (q : ℝ) ≤ (m : ℝ) * (((k : ℝ) - 1) / (s : ℝ)) :=
        mul_le_mul_of_nonneg_left hq_leR (by positivity)
      _ ≤ (m : ℝ) * ((((m : ℝ) - 1) / (m : ℝ) * ((s : ℝ) * (n : ℝ))) / (s : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact div_le_div_of_nonneg_right hk_leR (by positivity)
      _ = ((m : ℝ) - 1) * (n : ℝ) := by
        have hsR : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp
  have hnat : m * q ≤ (m - 1) * n := by exact_mod_cast hmq_le
  exact Nat.div_le_of_le_mul hnat

private lemma not_isListRecoverable_ceil_frs_fin {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {s n k ℓ L : ℕ} {γ : F} {α : Fin n → F}
    (hs : 1 ≤ s) (hn : 1 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓL : ℓ ≤ L) (hℓF : ℓ ≤ Fintype.card F)
    (hR_le : ((k : ℝ) - 1) / ((s * n : ℕ) : ℝ) ≤
      (Nat.ceil (Real.logb (ℓ : ℝ) ((L : ℝ) + 1)) - 1 : ℝ) /
        (Nat.ceil (Real.logb (ℓ : ℝ) ((L : ℝ) + 1)) : ℝ))
    (hk_lb : (1 : ℝ) ≤ ((k : ℝ) - 1) /
      (((Nat.ceil (Real.logb (ℓ : ℝ) ((L : ℝ) + 1)) - 1 : ℕ) * s : ℕ) : ℝ))
    (hα : IsAppropriateEvalPoints s γ α) :
    let m : ℕ := Nat.ceil (Real.logb (ℓ : ℝ) ((L : ℝ) + 1))
    let p : ℕ := Nat.floor (((m : ℝ) / ((m : ℝ) - 1)) * (Nat.floor (((k : ℝ) - 1) / (s : ℝ)) : ℝ))
    let d : ℕ := Nat.ceil (((L + 1 - ℓ : ℝ) * ((n : ℝ) - (p : ℝ))) / ((L : ℝ) + 1))
    ¬ IsListRecoverable (foldedReedSolomonCode s γ α k : Set (Fin n → Fin s → F))
      ((d : ℝ) / (n : ℝ)) ℓ L := by
  dsimp only
  set m : ℕ := Nat.ceil (Real.logb (ℓ : ℝ) ((L : ℝ) + 1))
  have ⟨hm2, hpow⟩ := logb_gt_one_and_pow_le hℓ2 hℓL
  have hms_pos : (0 : ℝ) < (((m - 1) * s : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (by omega) hs)
  have hms_le : (m - 1) * s ≤ k - 1 := by
    have hmul : (((m - 1) * s : ℕ) : ℝ) ≤ (k : ℝ) - 1 := (one_le_div hms_pos).mp hk_lb
    have hk2 : 2 ≤ k := by
      have h1 : (1 : ℝ) ≤ (((m - 1) * s : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_pos (by omega : 0 < m - 1) hs
      have hkR : (2 : ℝ) ≤ (k : ℝ) := by linarith
      exact_mod_cast hkR
    have hsub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    rw [← hsub] at hmul
    exact_mod_cast hmul
  have hk1 : 1 ≤ k := by
    have : 1 ≤ (m - 1) * s := Nat.mul_pos (by omega) hs
    omega
  let q : ℕ := (k - 1) / s
  have hq_ge : m - 1 ≤ q := (Nat.le_div_iff_mul_le hs).mpr hms_le
  set p : ℕ := Nat.floor (((m : ℝ) / ((m : ℝ) - 1)) * (Nat.floor (((k : ℝ) - 1) / (s : ℝ)) : ℝ))
  have hp_eq : p = (m * q) / (m - 1) := p_floor_eq_div hm2 hk1
  have hmp : m ≤ p := by
    rw [hp_eq]
    refine Nat.le_div_iff_mul_le (by omega) |>.mpr ?_
    exact Nat.mul_le_mul_left m hq_ge
  have hpn : p ≤ n := by
    rw [hp_eq]
    exact p_le_n_of_R_le hs hn hm2 hk1 hR_le
  have hqs : s * (p - p / m) < k := by
    have hsub : p - p / m = q := by
      rw [hp_eq]
      exact p_sub_div_eq_q hm2
    rw [hsub]
    have h1 : s * q ≤ k - 1 := by
      rw [mul_comm]
      exact Nat.div_mul_le_self (k - 1) s
    omega
  have hksn : k ≤ s * n := by
    have hpm : 1 ≤ p / m := Nat.div_pos hmp (by omega)
    have hqn_lt : q < n := by
      have hsub : p - p / m = q := by rw [hp_eq]; exact p_sub_div_eq_q hm2
      omega
    have hqs_lt : k - 1 < s * q + s := by
      have hdiv := Nat.div_add_mod (k - 1) s
      have hmod := Nat.mod_lt (k - 1) hs
      change s * q + (k - 1) % s = k - 1 at hdiv
      omega
    have hmul_le : s * q + s ≤ s * n := by
      calc
        s * q + s = s * (q + 1) := by ring
        _ ≤ s * n := Nat.mul_le_mul_left s hqn_lt
    omega
  have hcl := cl_distinct (γ := γ) hs hα (by omega : 1 ≤ m) hmp hpn hqs
  dsimp only at hcl
  let Q : Fin n → F[X] := fun i ↦ ∏ j : Fin s, (X - C (γ ^ (j : ℕ) * α i))
  let fPoly : Fin m → F[X] := fun t ↦
    ∏ i : Fin p, if (i : ℕ) % m ≠ (t : ℕ) then Q ⟨i.1, i.2.trans_le hpn⟩ else 1
  let f : Fin m → Polynomial.degreeLT F k := fun t ↦ ⟨fPoly t, hcl.1 t⟩
  have hli_f : LinearIndependent F f := by
    refine LinearIndependent.of_comp (Polynomial.degreeLT F k).subtype ?_
    exact hcl.2
  have hF_emb : ∃ β : Fin ℓ ↪ F, True := by
    have hle : Fintype.card (Fin ℓ) ≤ Fintype.card F := by simpa using hℓF
    obtain ⟨β⟩ := Function.Embedding.nonempty_of_card_le hle
    exact ⟨β, trivial⟩
  obtain ⟨β, _⟩ := hF_emb
  let G : (Fin m → Fin ℓ) → Polynomial.degreeLT F k := fun u ↦ ∑ t : Fin m, β (u t) • f t
  have hG_inj : Function.Injective G := by
    intro u₁ u₂ heq
    have hsum0 : ∑ t : Fin m, (β (u₁ t) - β (u₂ t)) • f t = 0 := by
      rw [← sub_eq_zero.mpr heq]
      simp_rw [G, ← Finset.sum_sub_distrib, sub_smul]
    have hc0 := (Fintype.linearIndependent_iff.mp hli_f) (fun t ↦ β (u₁ t) - β (u₂ t)) hsum0
    funext t
    exact β.injective (sub_eq_zero.mp (hc0 t))
  have hG_card : (Finset.univ.image G).card = ℓ ^ m := by
    rw [Finset.card_image_of_injective _ hG_inj, Finset.card_univ, Fintype.card_pi]
    simp
  obtain ⟨U, hUG, hUcard⟩ := Finset.exists_subset_card_eq (hG_card ▸ hpow)
  let eU : Fin (L + 1) ≃ U :=
    (Fintype.equivFinOfCardEq (by simpa [Fintype.card_coe] using hUcard)).symm
  let g : Fin (L + 1) → Polynomial.degreeLT F k := fun v ↦ (eU v : Polynomial.degreeLT F k)
  have hg_inj : Function.Injective g := fun v₁ v₂ h ↦ eU.injective (Subtype.ext h)
  have hg_mem : ∀ v : Fin (L + 1), ∃ u : Fin m → Fin ℓ, g v = G u := by
    intro v
    obtain ⟨u, _, hu⟩ := Finset.mem_image.mp (hUG (eU v).2)
    exact ⟨u, hu.symm⟩
  let T : Fin (n - p) → Finset (Fin (L + 1)) := fun r ↦ cyclicIntervalFinset ℓ L r.1
  let S : Fin n → Finset (Fin s → F) := fun i ↦
    if hi : (i : ℕ) < p then
      let t_i : Fin m := ⟨i.1 % m, Nat.mod_lt _ (by omega)⟩
      Finset.univ.image fun a : Fin ℓ ↦ β a • frsEvalLinearMap s γ α k (f t_i) i
    else
      let r : Fin (n - p) := ⟨i.1 - p, by omega⟩
      (T r).image fun v ↦ frsEvalLinearMap s γ α k (g v) i
  have hS_card : ∀ i : Fin n, (S i).card ≤ ℓ := by
    intro i
    dsimp only [S]
    split_ifs with hi
    · exact Finset.card_image_le.trans (by simp)
    · exact Finset.card_image_le.trans (card_cyclicIntervalFinset hℓL _).le
  have h_early : ∀ (v : Fin (L + 1)) (i : Fin n), (i : ℕ) < p →
      frsEvalLinearMap s γ α k (g v) i ∈ S i := by
    intro v i hi
    obtain ⟨u, hgu⟩ := hg_mem v
    let t_i : Fin m := ⟨i.1 % m, Nat.mod_lt _ (by omega)⟩
    have hvan : ∀ t : Fin m, t ≠ t_i → frsEvalLinearMap s γ α k (f t) i = 0 := by
      intro t htti
      ext j
      rw [frsEvalLinearMap_apply, Pi.zero_apply]
      let i' : Fin p := ⟨i.1, hi⟩
      have hne_mod : (i' : ℕ) % m ≠ (t : ℕ) := by
        intro heq
        apply htti
        exact Fin.ext heq.symm
      dsimp only [f, fPoly]
      rw [eval_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ i') ?_
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hne_mod h]
      dsimp only [Q]
      rw [eval_prod]
      have hii' : (⟨i'.1, i'.2.trans_le hpn⟩ : Fin n) = i := Fin.ext rfl
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hii'])
    have heval : frsEvalLinearMap s γ α k (g v) i =
        β (u t_i) • frsEvalLinearMap s γ α k (f t_i) i := by
      rw [hgu]
      dsimp only [G]
      rw [map_sum, Finset.sum_apply]
      rw [Finset.sum_eq_single t_i]
      · simp
      · intro t _ htti
        simp [hvan t htti]
      · intro hmem
        exact absurd (Finset.mem_univ t_i) hmem
    dsimp only [S]
    split_ifs
    rw [heval]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have h_late : ∀ (v : Fin (L + 1)) (r : Fin (n - p)), v ∈ T r →
      frsEvalLinearMap s γ α k (g v) ⟨p + r.1, by omega⟩ ∈ S ⟨p + r.1, by omega⟩ := by
    intro v r hvr
    dsimp only [S]
    split_ifs with hlt
    · exfalso
      change p + r.1 < p at hlt
      omega
    · have hr_eq : (⟨(p + r.1) - p, by rw [Nat.add_sub_cancel_left]; exact r.isLt⟩ :
          Fin (n - p)) = r := Fin.ext (Nat.add_sub_cancel_left p r.1)
      rw [hr_eq]
      exact Finset.mem_image_of_mem _ hvr
  let d : ℕ := Nat.ceil (((L + 1 - ℓ : ℝ) * ((n : ℝ) - (p : ℝ))) / ((L : ℝ) + 1))
  have h_in_ball : ∀ v : Fin (L + 1),
      frsEvalLinearMap s γ α k (g v) ∈ listRecoveryBall ((d : ℝ) / (n : ℝ)) S := by
    intro v
    rw [mem_listRecoveryBall]
    let e_early : Fin p ↪ Fin n :=
      ⟨fun i ↦ ⟨i.1, i.2.trans_le hpn⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
    let A_r : Finset (Fin (n - p)) := Finset.univ.filter fun r : Fin (n - p) ↦ v ∈ T r
    let e_late : A_r ↪ Fin n :=
      ⟨fun r ↦ ⟨p + r.1.1, by omega⟩, fun a b h ↦ Subtype.ext (Fin.ext (by
        have heq := congrArg Fin.val h
        change p + a.1.1 = p + b.1.1 at heq
        omega))⟩
    have hdisj_img : Disjoint (Finset.univ.map e_early) (Finset.univ.map e_late) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hi1
      obtain ⟨b, _, hb⟩ := Finset.mem_map.mp hi2
      have heq := congrArg Fin.val hb
      change p + b.1.1 = a.1 at heq
      have ha : a.1 < p := a.isLt
      omega
    have hsub_agr :
        (Finset.univ.map e_early) ∪ (Finset.univ.map e_late) ⊆
          agreementFinset (frsEvalLinearMap s γ α k (g v)) S := by
      intro i hi
      rw [mem_agreementFinset]
      rcases Finset.mem_union.mp hi with hi1 | hi2
      · obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hi1
        exact h_early v _ a.isLt
      · obtain ⟨r, _, rfl⟩ := Finset.mem_map.mp hi2
        exact h_late v r.1 (Finset.mem_filter.mp r.2).2
    have hfreq : ℓ * (n - p) / (L + 1) ≤ A_r.card :=
      div_mul_add_mod_lt (by omega : 0 < ℓ) hℓL v
    have hcard_ge : p + ℓ * (n - p) / (L + 1) ≤
        (agreementFinset (frsEvalLinearMap s γ α k (g v)) S).card := by
      calc
        p + ℓ * (n - p) / (L + 1) ≤ p + A_r.card := Nat.add_le_add_left hfreq p
        _ = (Finset.univ.map e_early).card + (Finset.univ.map e_late).card := by simp
        _ = ((Finset.univ.map e_early) ∪ (Finset.univ.map e_late)).card :=
            (Finset.card_union_of_disjoint hdisj_img).symm
        _ ≤ (agreementFinset (frsEvalLinearMap s γ α k (g v)) S).card :=
            Finset.card_le_card hsub_agr
    have hbound_nat : n - p - ℓ * (n - p) / (L + 1) ≤ d := by
      set q₀ : ℕ := ℓ * (n - p) / (L + 1)
      have hdiv_lt : ℓ * (n - p) < (q₀ + 1) * (L + 1) := by
        have hdiv := Nat.div_add_mod (ℓ * (n - p)) (L + 1)
        have hmod := Nat.mod_lt (ℓ * (n - p)) (by omega : 0 < L + 1)
        have hq_mul : q₀ * (L + 1) + ℓ * (n - p) % (L + 1) = ℓ * (n - p) := by
          dsimp only [q₀]
          rw [mul_comm]
          exact hdiv
        have hqs_add : (q₀ + 1) * (L + 1) = q₀ * (L + 1) + (L + 1) := by ring
        omega
      have hdiv_ltR : ((ℓ : ℝ) * ((n - p : ℕ) : ℝ)) / ((L : ℝ) + 1) < (q₀ : ℝ) + 1 := by
        rw [div_lt_iff₀ (by positivity)]
        have : ((ℓ * (n - p) : ℕ) : ℝ) < (((q₀ + 1) * (L + 1) : ℕ) : ℝ) := by exact_mod_cast hdiv_lt
        push_cast at this
        exact this
      have hsub_eq : (n : ℝ) - (p : ℝ) = ((n - p : ℕ) : ℝ) := by
        rw [Nat.cast_sub hpn]
      have hceil_ge : ((L + 1 - ℓ : ℝ) * ((n : ℝ) - (p : ℝ))) / ((L : ℝ) + 1) ≤ (d : ℝ) :=
        Nat.le_ceil _
      have hid :
          ((L + 1 - ℓ : ℝ) * ((n : ℝ) - (p : ℝ))) / ((L : ℝ) + 1) =
            ((n - p : ℕ) : ℝ) - ((ℓ : ℝ) * ((n - p : ℕ) : ℝ)) / ((L : ℝ) + 1) := by
        rw [hsub_eq]
        field_simp
      have hq₀le : q₀ ≤ n - p :=
        Nat.div_le_of_le_mul (Nat.mul_le_mul_right (n - p) (by omega : ℓ ≤ L + 1))
      have hsub_cast : ((n - p - q₀ : ℕ) : ℝ) = ((n - p : ℕ) : ℝ) - (q₀ : ℝ) := by
        rw [Nat.cast_sub hq₀le]
      have hlt_real : ((n - p - q₀ : ℕ) : ℝ) - 1 < (d : ℝ) := by
        linarith
      by_contra hnot
      have hge1 : d + 1 ≤ n - p - q₀ := by omega
      have hge1R : (d : ℝ) + 1 ≤ ((n - p - q₀ : ℕ) : ℝ) := by exact_mod_cast hge1
      linarith
    have hmul_le : (1 - (d : ℝ) / (n : ℝ)) * (n : ℝ) ≤
        ((agreementFinset (frsEvalLinearMap s γ α k (g v)) S).card : ℝ) := by
      have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have h1 : (1 - (d : ℝ) / (n : ℝ)) * (n : ℝ) = (n : ℝ) - (d : ℝ) := by
        field_simp
      rw [h1]
      have hnat_ineq : n ≤ p + ℓ * (n - p) / (L + 1) + d := by
        have hq₀le : ℓ * (n - p) / (L + 1) ≤ n - p :=
          Nat.div_le_of_le_mul (Nat.mul_le_mul_right (n - p) (by omega : ℓ ≤ L + 1))
        omega
      have hreal_ineq : (n : ℝ) ≤ (p + ℓ * (n - p) / (L + 1) : ℕ) + (d : ℝ) := by
        exact_mod_cast hnat_ineq
      have hcard_geR : ((p + ℓ * (n - p) / (L + 1) : ℕ) : ℝ) ≤
          ((agreementFinset (frsEvalLinearMap s γ α k (g v)) S).card : ℝ) := by
        exact_mod_cast hcard_ge
      linarith
    simpa [Fintype.card_fin] using hmul_le
  have hℓ_alpha : ℓ ≤ Fintype.card (Fin s → F) := by
    have hFpos : 1 ≤ Fintype.card F := by omega
    have hpowF : Fintype.card F ≤ Fintype.card F ^ s :=
      Nat.le_self_pow (by omega : s ≠ 0) (Fintype.card F)
    have hcard_pi : Fintype.card (Fin s → F) = Fintype.card F ^ s := by simp
    omega
  intro hLR
  rw [isListRecoverable_iff_card_le hℓ_alpha] at hLR
  have hencard := hLR S hS_card
  have hncard : ((foldedReedSolomonCode s γ α k : Set (Fin n → Fin s → F)) ∩
      listRecoveryBall ((d : ℝ) / (n : ℝ)) S).ncard ≤ L := by
    rw [← (Set.toFinite _).cast_ncard_eq] at hencard
    exact Nat.cast_le.mp hencard
  let code : Fin (L + 1) → Fin n → Fin s → F := fun v ↦ frsEvalLinearMap s γ α k (g v)
  have hcode_inj : Function.Injective code :=
    (injective_frsEvalLinearMap hα (by simpa using hksn)).comp hg_inj
  have hsub_ball :
      (Finset.univ.image code : Set (Fin n → Fin s → F)) ⊆
        (foldedReedSolomonCode s γ α k : Set (Fin n → Fin s → F)) ∩
          listRecoveryBall ((d : ℝ) / (n : ℝ)) S := by
    intro x hx
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    refine ⟨mem_foldedReedSolomonCode.mpr ⟨(g v : F[X]), (g v).2, fun i j ↦ ?_⟩, h_in_ball v⟩
    simp [code, frsEvalLinearMap_apply]
  have hle_ncard :
      (Finset.univ.image code : Set (Fin n → Fin s → F)).ncard ≤
        ((foldedReedSolomonCode s γ α k : Set (Fin n → Fin s → F)) ∩
          listRecoveryBall ((d : ℝ) / (n : ℝ)) S).ncard :=
    Set.ncard_le_ncard hsub_ball (Set.toFinite _)
  have himg_card : (Finset.univ.image code : Set (Fin n → Fin s → F)).ncard = L + 1 := by
    rw [Set.ncard_coe_finset, Finset.card_image_of_injective _ hcode_inj, Finset.card_univ,
      Fintype.card_fin]
  omega

private lemma isListRecoverable_frs_comp_equiv {ι κ F : Type*} [Field F] [Fintype ι] [Fintype κ]
    [DecidableEq F] (e : κ ≃ ι) {s k : ℕ} {γ : F} {α : ι → F} {ρ : ℝ} {ℓ L : ℕ} :
    IsListRecoverable (foldedReedSolomonCode s γ (α ∘ e) k : Set (κ → Fin s → F)) ρ ℓ L ↔
      IsListRecoverable (foldedReedSolomonCode s γ α k : Set (ι → Fin s → F)) ρ ℓ L := by
  let g : (ι → Fin s → F) ≃ (κ → Fin s → F) :=
    ⟨fun x ↦ x ∘ e, fun y ↦ y ∘ e.symm, fun x ↦ by funext i; simp, fun y ↦ by funext j; simp⟩
  have hg_apply : ∀ x : ι → Fin s → F, g x = x ∘ e := fun _ ↦ rfl
  have hcode_img : (foldedReedSolomonCode s γ (α ∘ e) k : Set (κ → Fin s → F)) =
      g '' (foldedReedSolomonCode s γ α k : Set (ι → Fin s → F)) := by
    ext y
    simp only [SetLike.mem_coe, mem_foldedReedSolomonCode, Set.mem_image]
    constructor
    · rintro ⟨f, hf, hfy⟩
      refine ⟨fun i j ↦ f.eval (γ ^ (j : ℕ) * α i), ⟨f, hf, fun _ _ ↦ rfl⟩, ?_⟩
      funext a b
      rw [hg_apply]
      exact hfy a b
    · rintro ⟨x, ⟨f, hf, hfx⟩, rfl⟩
      exact ⟨f, hf, fun a b ↦ by rw [hg_apply]; exact hfx (e a) b⟩
  simp only [isListRecoverable_iff]
  constructor
  · intro h S hS
    have himg : (foldedReedSolomonCode s γ (α ∘ e) k : Set (κ → Fin s → F)) ∩
        listRecoveryBall ρ (S ∘ e) =
        g '' ((foldedReedSolomonCode s γ α k : Set (ι → Fin s → F)) ∩ listRecoveryBall ρ S) := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_image]
      constructor
      · rintro ⟨hyC, hyB⟩
        rw [hcode_img] at hyC
        obtain ⟨x, hxC, rfl⟩ := hyC
        refine ⟨x, ⟨hxC, ?_⟩, rfl⟩
        rw [hg_apply, mem_listRecoveryBall_comp_equiv e] at hyB
        have hcomp : (S ∘ e) ∘ e.symm = S := by
          funext i; simp
        rwa [hcomp] at hyB
      · rintro ⟨x, ⟨hxC, hxB⟩, rfl⟩
        refine ⟨hcode_img ▸ ⟨x, hxC, rfl⟩, ?_⟩
        rw [hg_apply, mem_listRecoveryBall_comp_equiv e]
        have hcomp : (S ∘ e) ∘ e.symm = S := by
          funext i; simp
        rwa [hcomp]
    have hcard := h (S ∘ e) fun i ↦ hS (e i)
    rw [himg, g.injective.encard_image] at hcard
    exact hcard
  · intro h S hS
    have himg : (foldedReedSolomonCode s γ (α ∘ e) k : Set (κ → Fin s → F)) ∩
        listRecoveryBall ρ S =
        g '' ((foldedReedSolomonCode s γ α k : Set (ι → Fin s → F)) ∩
          listRecoveryBall ρ (S ∘ e.symm)) := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_image]
      constructor
      · rintro ⟨hyC, hyB⟩
        rw [hcode_img] at hyC
        obtain ⟨x, hxC, rfl⟩ := hyC
        refine ⟨x, ⟨hxC, ?_⟩, rfl⟩
        rwa [← mem_listRecoveryBall_comp_equiv e]
      · rintro ⟨x, ⟨hxC, hxB⟩, rfl⟩
        refine ⟨hcode_img ▸ ⟨x, hxC, rfl⟩, ?_⟩
        rwa [hg_apply, mem_listRecoveryBall_comp_equiv e]
    rw [himg, g.injective.encard_image]
    exact h (S ∘ e.symm) fun i ↦ hS (e.symm i)

/-- **Non-list-recoverability at the ceiling radius** (first step of `thm:listrec`,
`main.tex:1128`): under the standing parameters, the folded Reed-Solomon code is not
`(⌈(L + 1 - ℓ)(n - p) / (L + 1)⌉ / n, ℓ, L)`-list-recoverable. -/
theorem not_isListRecoverable_ceil_frs {ι F : Type*}
    [Field F] [Fintype F] [Fintype ι] [Nonempty ι] [DecidableEq F]
    {s k ℓ L : ℕ} {γ : F} {α : ι → F}
    (hs : 1 ≤ s) (hℓ2 : 2 ≤ ℓ) (hℓL : ℓ ≤ L) (hℓF : ℓ ≤ Fintype.card F)
    (hR_le : ((k : ℝ) - 1) / ((s * Fintype.card ι : ℕ) : ℝ) ≤
      (Nat.ceil (Real.logb (ℓ : ℝ) ((L : ℝ) + 1)) - 1 : ℝ) /
        (Nat.ceil (Real.logb (ℓ : ℝ) ((L : ℝ) + 1)) : ℝ))
    (hk_lb : (1 : ℝ) ≤ ((k : ℝ) - 1) /
      (((Nat.ceil (Real.logb (ℓ : ℝ) ((L : ℝ) + 1)) - 1 : ℕ) * s : ℕ) : ℝ))
    (hα : IsAppropriateEvalPoints s γ α) :
    let n : ℕ := Fintype.card ι
    let m : ℕ := Nat.ceil (Real.logb (ℓ : ℝ) ((L : ℝ) + 1))
    let p : ℕ := Nat.floor (((m : ℝ) / ((m : ℝ) - 1)) * (Nat.floor (((k : ℝ) - 1) / (s : ℝ)) : ℝ))
    let d : ℕ := Nat.ceil (((L + 1 - ℓ : ℝ) * ((n : ℝ) - (p : ℝ))) / ((L : ℝ) + 1))
    ¬ IsListRecoverable (foldedReedSolomonCode s γ α k : Set (ι → Fin s → F))
      ((d : ℝ) / (n : ℝ)) ℓ L := by
  dsimp only
  set n : ℕ := Fintype.card ι
  let e : Fin n ≃ ι := (Fintype.equivFin ι).symm
  have hα' : IsAppropriateEvalPoints s γ (α ∘ e) := by
    rw [isAppropriateEvalPoints_iff]
    intro i₁ i₂ j₁ j₂ heq
    have h := (isAppropriateEvalPoints_iff.mp hα) (e i₁) (e i₂) j₁ j₂ heq
    exact ⟨e.injective h.1, h.2⟩
  have hfin := not_isListRecoverable_ceil_frs_fin hs Fintype.card_pos hℓ2 hℓL hℓF
    hR_le hk_lb hα'
  dsimp only at hfin
  rwa [isListRecoverable_frs_comp_equiv e] at hfin

end LowerBoundConstruction

/-! ### Repaired `thm:listrec`, clean bound `thm:bound_clean`, and `cor:FRSnot` -/

section ListRecoveryUpperBounds

/-- **Repaired `thm:listrec` (strict ceiling, floor, and `+ 1 / n` forms)**: if the folded
Reed-Solomon code is `(ρ, ℓ, L)`-list-recoverable, then `ρ < d / n`,
`⌊ρ * n⌋ / n ≤ ((L + 1 - ℓ) / (L + 1)) * (1 - p / n)`, and
`ρ < ((L + 1 - ℓ) / (L + 1)) * (1 - p / n) + 1 / n`. -/
theorem thm_listrec_lt {ι F : Type*}
    [Field F] [Fintype F] [Fintype ι] [Nonempty ι] [DecidableEq F]
    {ρ : ℝ} {s k ℓ L : ℕ} {γ : F} {α : ι → F}
    (hs : 1 ≤ s) (hℓ2 : 2 ≤ ℓ) (hℓL : ℓ ≤ L) (hℓF : ℓ ≤ Fintype.card F)
    (hR_le : ((k : ℝ) - 1) / ((s * Fintype.card ι : ℕ) : ℝ) ≤
      (Nat.ceil (Real.logb (ℓ : ℝ) ((L : ℝ) + 1)) - 1 : ℝ) /
        (Nat.ceil (Real.logb (ℓ : ℝ) ((L : ℝ) + 1)) : ℝ))
    (hk_lb : (1 : ℝ) ≤ ((k : ℝ) - 1) /
      (((Nat.ceil (Real.logb (ℓ : ℝ) ((L : ℝ) + 1)) - 1 : ℕ) * s : ℕ) : ℝ))
    (hα : IsAppropriateEvalPoints s γ α)
    (hLR : IsListRecoverable (foldedReedSolomonCode s γ α k : Set (ι → Fin s → F)) ρ ℓ L) :
    let n : ℕ := Fintype.card ι
    let m : ℕ := Nat.ceil (Real.logb (ℓ : ℝ) ((L : ℝ) + 1))
    let p : ℕ := Nat.floor (((m : ℝ) / ((m : ℝ) - 1)) * (Nat.floor (((k : ℝ) - 1) / (s : ℝ)) : ℝ))
    let d : ℕ := Nat.ceil (((L + 1 - ℓ : ℝ) * ((n : ℝ) - (p : ℝ))) / ((L : ℝ) + 1))
    let rhs : ℝ := ((L + 1 - ℓ : ℝ) / ((L : ℝ) + 1)) * (1 - (p : ℝ) / (n : ℝ))
    ρ < (d : ℝ) / (n : ℝ) ∧
      (Nat.floor (ρ * (n : ℝ)) : ℝ) / (n : ℝ) ≤ rhs ∧
      ρ < rhs + 1 / (n : ℝ) := by
  dsimp only
  set n : ℕ := Fintype.card ι
  set m : ℕ := Nat.ceil (Real.logb (ℓ : ℝ) ((L : ℝ) + 1))
  set p : ℕ := Nat.floor (((m : ℝ) / ((m : ℝ) - 1)) * (Nat.floor (((k : ℝ) - 1) / (s : ℝ)) : ℝ))
  set d : ℕ := Nat.ceil (((L + 1 - ℓ : ℝ) * ((n : ℝ) - (p : ℝ))) / ((L : ℝ) + 1))
  set rhs : ℝ := ((L + 1 - ℓ : ℝ) / ((L : ℝ) + 1)) * (1 - (p : ℝ) / (n : ℝ))
  have hnot := not_isListRecoverable_ceil_frs hs hℓ2 hℓL hℓF hR_le hk_lb hα
  dsimp only at hnot
  have hlt : ρ < (d : ℝ) / (n : ℝ) := by
    by_contra hle
    push Not at hle
    exact hnot (hLR.mono_radius hle)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h_ceil_rel :
      rhs * (n : ℝ) = ((L + 1 - ℓ : ℝ) * ((n : ℝ) - (p : ℝ))) / ((L : ℝ) + 1) := by
    dsimp only [rhs]
    field_simp
  have hfloor_le : (Nat.floor (ρ * (n : ℝ)) : ℝ) / (n : ℝ) ≤ rhs := by
    by_cases hρ0 : ρ < 0
    · have hfl0 : Nat.floor (ρ * (n : ℝ)) = 0 :=
        Nat.floor_eq_zero.mpr ((mul_neg_of_neg_of_pos hρ0 hn_pos).trans zero_lt_one)
      rw [hfl0, Nat.cast_zero, zero_div]
      rw [← mul_div_cancel_right₀ rhs hn_pos.ne', h_ceil_rel]
      have hsub_nonneg : 0 ≤ (n : ℝ) - (p : ℝ) := by
        have hpn : p ≤ n := by
          have ⟨hm2, _⟩ := logb_gt_one_and_pow_le hℓ2 hℓL
          have hms_pos : (0 : ℝ) < (((m - 1) * s : ℕ) : ℝ) :=
            Nat.cast_pos.mpr (Nat.mul_pos (by omega) hs)
          have hk1 : 1 ≤ k := by
            have h := (one_le_div hms_pos).mp hk_lb
            have h1' : (1 : ℝ) ≤ (((m - 1) * s : ℕ) : ℝ) := by
              exact_mod_cast Nat.mul_pos (by omega : 0 < m - 1) hs
            have hkR : (2 : ℝ) ≤ (k : ℝ) := by linarith
            exact_mod_cast (by linarith : (1 : ℝ) ≤ (k : ℝ))
          dsimp only [p]
          rw [p_floor_eq_div hm2 hk1]
          exact p_le_n_of_R_le hs Fintype.card_pos hm2 hk1 hR_le
        have hpnR : (p : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hpn
        linarith
      have hnum_nonneg : 0 ≤ (L + 1 - ℓ : ℝ) := by
        have hℓLR : (ℓ : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hℓL
        linarith
      exact div_nonneg (div_nonneg (mul_nonneg hnum_nonneg hsub_nonneg) (by positivity))
        hn_pos.le
    · push Not at hρ0
      have hmul_lt : ρ * (n : ℝ) < (d : ℝ) := (lt_div_iff₀ hn_pos).mp hlt
      have hfl_lt : Nat.floor (ρ * (n : ℝ)) < d :=
        Nat.floor_lt (mul_nonneg hρ0 hn_pos.le) |>.mpr hmul_lt
      have hd_pos : 1 ≤ d := by omega
      have hd_lt : (d : ℝ) - 1 < ((L + 1 - ℓ : ℝ) * ((n : ℝ) - (p : ℝ))) / ((L : ℝ) + 1) := by
        have := Nat.lt_ceil.mp (Nat.sub_lt hd_pos one_pos)
        rwa [Nat.cast_sub hd_pos, Nat.cast_one] at this
      have hfl_le : (Nat.floor (ρ * (n : ℝ)) : ℝ) ≤ (d : ℝ) - 1 := by
        have hnat : Nat.floor (ρ * (n : ℝ)) ≤ d - 1 := by omega
        have hcast : ((Nat.floor (ρ * (n : ℝ)) : ℕ) : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by
          exact_mod_cast hnat
        rwa [Nat.cast_sub hd_pos, Nat.cast_one] at hcast
      have hmul_le_rhs : (Nat.floor (ρ * (n : ℝ)) : ℝ) ≤ rhs * (n : ℝ) := by
        linarith [h_ceil_rel]
      exact (div_le_iff₀ hn_pos).mpr hmul_le_rhs
  have hlt_plus : ρ < rhs + 1 / (n : ℝ) := by
    have h1 : ρ * (n : ℝ) < (Nat.floor (ρ * (n : ℝ)) : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : ρ < (Nat.floor (ρ * (n : ℝ)) : ℝ) / (n : ℝ) + 1 / (n : ℝ) := by
      rw [← add_div, lt_div_iff₀ hn_pos]
      exact h1
    linarith
  exact ⟨hlt, hfloor_le, hlt_plus⟩

/-- **Theorem 1.7 / Corollary 3.2 (`thm:bound_clean`, `cor:bound_clean_app`)**: Under
`R ≤ (m - 1) / m` and `(k - 1) / s ≥ m`, if the folded Reed-Solomon code is
`(ρ, ℓ, L)`-list-recoverable, then `ρ ≤ ((L + 1 - ℓ) / (L + 1)) * (1 - m * R / (m - 1)) + 5 / n`.
-/
theorem cor_bound_clean_app {ι F : Type*}
    [Field F] [Fintype F] [Fintype ι] [Nonempty ι] [DecidableEq F]
    {ρ : ℝ} {s k ℓ L : ℕ} {γ : F} {α : ι → F}
    (hs : 1 ≤ s) (hℓ2 : 2 ≤ ℓ) (hℓL : ℓ ≤ L) (hℓF : ℓ ≤ Fintype.card F)
    (hR_le : ((k : ℝ) / ((s * Fintype.card ι : ℕ) : ℝ)) ≤
      (Nat.ceil (Real.logb (ℓ : ℝ) ((L : ℝ) + 1)) - 1 : ℝ) /
        (Nat.ceil (Real.logb (ℓ : ℝ) ((L : ℝ) + 1)) : ℝ))
    (hk_ge : (Nat.ceil (Real.logb (ℓ : ℝ) ((L : ℝ) + 1)) : ℝ) ≤ ((k : ℝ) - 1) / (s : ℝ))
    (hα : IsAppropriateEvalPoints s γ α)
    (hLR : IsListRecoverable (foldedReedSolomonCode s γ α k : Set (ι → Fin s → F)) ρ ℓ L) :
    let n : ℕ := Fintype.card ι
    let m : ℕ := Nat.ceil (Real.logb (ℓ : ℝ) ((L : ℝ) + 1))
    let R : ℝ := (k : ℝ) / ((s * n : ℕ) : ℝ)
    ρ ≤ ((L + 1 - ℓ : ℝ) / ((L : ℝ) + 1)) * (1 - (m : ℝ) * R / ((m : ℝ) - 1)) + 5 / (n : ℝ) := by
  dsimp only
  set n : ℕ := Fintype.card ι
  set m : ℕ := Nat.ceil (Real.logb (ℓ : ℝ) ((L : ℝ) + 1))
  set R : ℝ := (k : ℝ) / ((s * n : ℕ) : ℝ)
  have ⟨hm2, _⟩ := logb_gt_one_and_pow_le hℓ2 hℓL
  have hm2R : (2 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm2
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hsn_pos : (0 : ℝ) < ((s * n : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hs Fintype.card_pos)
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hR1 : ((k : ℝ) - 1) / ((s * n : ℕ) : ℝ) ≤ ((m : ℝ) - 1) / (m : ℝ) := by
    have hlt : ((k : ℝ) - 1) / ((s * n : ℕ) : ℝ) ≤ R :=
      div_le_div_of_nonneg_right (by linarith) hsn_pos.le
    exact hlt.trans hR_le
  have hk_lb : (1 : ℝ) ≤ ((k : ℝ) - 1) / (((m - 1 : ℕ) * s : ℕ) : ℝ) := by
    have hm1R : (m : ℝ) - 1 = ((m - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    have hdiv : ((k : ℝ) - 1) / (((m - 1 : ℕ) * s : ℕ) : ℝ) =
        (((k : ℝ) - 1) / (s : ℝ)) / ((m : ℝ) - 1) := by
      rw [Nat.cast_mul, ← hm1R]
      field_simp
    rw [hdiv, one_le_div hm1_pos]
    linarith
  have hthm := thm_listrec_lt hs hℓ2 hℓL hℓF hR1 hk_lb hα hLR
  dsimp only at hthm
  set p : ℕ := Nat.floor (((m : ℝ) / ((m : ℝ) - 1)) * (Nat.floor (((k : ℝ) - 1) / (s : ℝ)) : ℝ))
  have hk1 : 1 ≤ k := by
    have h1 : (2 : ℝ) * (s : ℝ) ≤ (k : ℝ) - 1 := by
      have h2 := (le_div_iff₀ hs_pos).mp hk_ge
      nlinarith
    have hs1R : (1 : ℝ) ≤ (s : ℝ) := by simpa using (Nat.cast_le (α := ℝ)).mpr hs
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by nlinarith
    exact_mod_cast (by linarith : (1 : ℝ) ≤ (k : ℝ))
  let q : ℕ := (k - 1) / s
  have hp_eq : p = (m * q) / (m - 1) := p_floor_eq_div hm2 hk1
  have hkq_lt : (k : ℝ) / (s : ℝ) ≤ (q : ℝ) + 1 := by
    rw [div_le_iff₀ hs_pos]
    have hmod := Nat.div_add_mod (k - 1) s
    have hlt := Nat.mod_lt (k - 1) hs
    have hq_mul : q * s + (k - 1) % s = k - 1 := by
      dsimp only [q]
      rw [mul_comm]
      exact hmod
    have hqs_add : (q + 1) * s = q * s + s := by ring
    have hnat : k ≤ (q + 1) * s := by omega
    have hcast : (k : ℝ) ≤ (((q + 1) * s : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    push_cast at hcast
    exact hcast
  have hm_ratio : (m : ℝ) / ((m : ℝ) - 1) ≤ 2 := by
    rw [div_le_iff₀ hm1_pos]
    linarith
  have hp_gt : (m : ℝ) / ((m : ℝ) - 1) * (q : ℝ) - 1 < (p : ℝ) := by
    have hq_floor : Nat.floor (((k : ℝ) - 1) / (s : ℝ)) = q := by
      have hk_eq : ((k : ℝ) - 1) / (s : ℝ) = (((k - 1 : ℕ) : ℝ) / (s : ℝ)) := by
        rw [Nat.cast_sub hk1, Nat.cast_one]
      rw [hk_eq, Nat.floor_div_eq_div]
    have hceil := Nat.lt_floor_add_one (((m : ℝ) / ((m : ℝ) - 1)) * (q : ℝ))
    have hfl : Nat.floor (((m : ℝ) / ((m : ℝ) - 1)) * (q : ℝ)) = p := by
      change _ = Nat.floor (((m : ℝ) / ((m : ℝ) - 1)) * (Nat.floor (((k : ℝ) - 1) / (s : ℝ)) : ℝ))
      rw [hq_floor]
    rw [hfl] at hceil
    linarith
  have hmk_diff : (m : ℝ) * (k : ℝ) / (((m : ℝ) - 1) * (s : ℝ)) - (p : ℝ) < 3 := by
    have h1 : (m : ℝ) * (k : ℝ) / (((m : ℝ) - 1) * (s : ℝ)) =
        ((m : ℝ) / ((m : ℝ) - 1)) * ((k : ℝ) / (s : ℝ)) := by
      field_simp
    have h2 : ((m : ℝ) / ((m : ℝ) - 1)) * ((k : ℝ) / (s : ℝ)) ≤
        ((m : ℝ) / ((m : ℝ) - 1)) * ((q : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left hkq_lt (by positivity)
    linarith
  have hR_eq : (m : ℝ) * R / ((m : ℝ) - 1) =
      ((m : ℝ) * (k : ℝ) / (((m : ℝ) - 1) * (s : ℝ))) / (n : ℝ) := by
    dsimp only [R]
    rw [Nat.cast_mul]
    field_simp
  set α_coef : ℝ := (L + 1 - ℓ : ℝ) / ((L : ℝ) + 1)
  have hα_nonneg : 0 ≤ α_coef := by
    have hℓLR : (ℓ : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hℓL
    exact div_nonneg (by linarith) (by positivity)
  have hα_le1 : α_coef ≤ 1 := by
    rw [div_le_one (by positivity)]
    have hℓ2R : (2 : ℝ) ≤ (ℓ : ℝ) := Nat.cast_le.mpr hℓ2
    linarith
  have hp_div_lt : (m : ℝ) * R / ((m : ℝ) - 1) - (p : ℝ) / (n : ℝ) < 3 / (n : ℝ) := by
    rw [hR_eq, ← sub_div]
    exact div_lt_div_of_pos_right hmk_diff hn_pos
  have hstep : α_coef * (1 - (p : ℝ) / (n : ℝ)) <
      α_coef * (1 - (m : ℝ) * R / ((m : ℝ) - 1)) + 3 / (n : ℝ) := by
    have h1 : (1 - (p : ℝ) / (n : ℝ)) - (1 - (m : ℝ) * R / ((m : ℝ) - 1)) < 3 / (n : ℝ) := by
      linarith
    have hlt_strict : α_coef * ((1 - (p : ℝ) / (n : ℝ)) - (1 - (m : ℝ) * R / ((m : ℝ) - 1))) <
        3 / (n : ℝ) := by
      by_cases hα0 : α_coef = 0
      · rw [hα0, zero_mul]
        positivity
      · have hα_pos : 0 < α_coef := lt_of_le_of_ne hα_nonneg (Ne.symm hα0)
        have h3 : α_coef * ((1 - (p : ℝ) / (n : ℝ)) - (1 - (m : ℝ) * R / ((m : ℝ) - 1))) <
            α_coef * (3 / (n : ℝ)) := mul_lt_mul_of_pos_left h1 hα_pos
        have h4 : α_coef * (3 / (n : ℝ)) ≤ 1 * (3 / (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hα_le1 (by positivity)
        linarith
    linarith
  have h45 : 4 / (n : ℝ) ≤ 5 / (n : ℝ) :=
    div_le_div_of_nonneg_right (by norm_num) hn_pos.le
  have hplus1 : 3 / (n : ℝ) + 1 / (n : ℝ) = 4 / (n : ℝ) := by ring
  linarith [hthm.2.2]

/-- Alias for `cor_bound_clean_app` matching `thm:bound_clean` (`main.tex:625-628`). -/
theorem thm_bound_clean {ι F : Type*}
    [Field F] [Fintype F] [Fintype ι] [Nonempty ι] [DecidableEq F]
    {ρ : ℝ} {s k ℓ L : ℕ} {γ : F} {α : ι → F}
    (hs : 1 ≤ s) (hℓ2 : 2 ≤ ℓ) (hℓL : ℓ ≤ L) (hℓF : ℓ ≤ Fintype.card F)
    (hR_le : ((k : ℝ) / ((s * Fintype.card ι : ℕ) : ℝ)) ≤
      (Nat.ceil (Real.logb (ℓ : ℝ) ((L : ℝ) + 1)) - 1 : ℝ) /
        (Nat.ceil (Real.logb (ℓ : ℝ) ((L : ℝ) + 1)) : ℝ))
    (hk_ge : (Nat.ceil (Real.logb (ℓ : ℝ) ((L : ℝ) + 1)) : ℝ) ≤ ((k : ℝ) - 1) / (s : ℝ))
    (hα : IsAppropriateEvalPoints s γ α)
    (hLR : IsListRecoverable (foldedReedSolomonCode s γ α k : Set (ι → Fin s → F)) ρ ℓ L) :
    let n : ℕ := Fintype.card ι
    let m : ℕ := Nat.ceil (Real.logb (ℓ : ℝ) ((L : ℝ) + 1))
    let R : ℝ := (k : ℝ) / ((s * n : ℕ) : ℝ)
    ρ ≤ ((L + 1 - ℓ : ℝ) / ((L : ℝ) + 1)) * (1 - (m : ℝ) * R / ((m : ℝ) - 1)) + 5 / (n : ℝ) :=
  cor_bound_clean_app hs hℓ2 hℓL hℓF hR_le hk_ge hα hLR

/-- **Corollary 1.9 / Corollary 3.3 (`cor:rewrite_bound`, `cor:FRSnot`)**: For `0 < R < 1`,
`2 ≤ ℓ`, `0 < ε < R * (1 - R) / 4`, and `1 ≤ s`, if `k` and `n` are sufficiently large, then any
rate `R = k / (s * n)` folded Reed-Solomon code with `ℓ ≤ |F|` and appropriate evaluation points
cannot be `(1 - R - ε, ℓ, L)`-list-recoverable for any `L ≤ ℓ ^ (R / (2 * ε) - 1) - 1` (in
particular `L = ⌊ℓ ^ (R / (2 * ε) - 1) - 1⌋`). -/
theorem cor_FRSnot {R ε : ℝ} {ℓ s : ℕ}
    (hR0 : 0 < R) (hR1 : R < 1) (hℓ2 : 2 ≤ ℓ) (hε0 : 0 < ε)
    (hε_lt : ε < R * (1 - R) / 4) (hs : 1 ≤ s) :
    ∃ K₀ N₀ : ℕ, ∀ {ι F : Type*} [Field F] [Fintype F] [Fintype ι] [DecidableEq F]
      {k L : ℕ} {γ : F} {α : ι → F},
      K₀ ≤ k → N₀ ≤ Fintype.card ι → ℓ ≤ Fintype.card F →
      (k : ℝ) / ((s * Fintype.card ι : ℕ) : ℝ) = R →
      (L : ℝ) ≤ (ℓ : ℝ) ^ (R / (2 * ε) - 1) - 1 →
      IsAppropriateEvalPoints s γ α →
      ¬ IsListRecoverable (foldedReedSolomonCode s γ α k : Set (ι → Fin s → F))
        (1 - R - ε) ℓ L := by
  let t : ℕ := Nat.ceil (R / (2 * ε)) - 1
  have h4ε : 4 * ε < R := by
    have h1 : R * (1 - R) < R := by nlinarith
    linarith
  have hgt2 : 2 < R / (2 * ε) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have hceil_ge3 : 3 ≤ Nat.ceil (R / (2 * ε)) := by
    by_contra hlt
    have hle2 : Nat.ceil (R / (2 * ε)) ≤ 2 := by omega
    have h1 : R / (2 * ε) ≤ (Nat.ceil (R / (2 * ε)) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (R / (2 * ε)) : ℝ) ≤ 2 := by exact_mod_cast hle2
    linarith
  have ht2 : 2 ≤ t := by omega
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht1_pos : (0 : ℝ) < (t : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
    linarith
  have ht_ge : R / (2 * ε) - 1 ≤ (t : ℝ) := by
    have h1 : R / (2 * ε) ≤ (Nat.ceil (R / (2 * ε)) : ℝ) := Nat.le_ceil _
    have h2 : (t : ℝ) = (Nat.ceil (R / (2 * ε)) : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ Nat.ceil (R / (2 * ε))), Nat.cast_one]
    linarith
  have ht_lt : (t : ℝ) < R / (2 * ε) := by
    have h1 : (Nat.ceil (R / (2 * ε)) : ℝ) < R / (2 * ε) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h2 : (t : ℝ) = (Nat.ceil (R / (2 * ε)) : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ Nat.ceil (R / (2 * ε))), Nat.cast_one]
    linarith
  have hR_le_t : R ≤ ((t : ℝ) - 1) / (t : ℝ) := by
    have hdiff : R - 2 * ε > R / 2 := by linarith
    have h_inv : 1 / (t : ℝ) ≤ (2 * ε) / (R - 2 * ε) := by
      have hden : 0 < R / (2 * ε) - 1 := by linarith
      have h1 : 1 / (t : ℝ) ≤ 1 / (R / (2 * ε) - 1) :=
        div_le_div_of_nonneg_left zero_le_one hden ht_ge
      have h2 : 1 / (R / (2 * ε) - 1) = (2 * ε) / (R - 2 * ε) := by
        field_simp
      linarith
    have h_bnd : (2 * ε) / (R - 2 * ε) < (4 * ε) / R := by
      rw [div_lt_div_iff₀ (by linarith) hR0]
      nlinarith
    have h_bnd2 : (4 * ε) / R < 1 - R := by
      rw [div_lt_iff₀ hR0]
      linarith
    have hid : ((t : ℝ) - 1) / (t : ℝ) = 1 - 1 / (t : ℝ) := by
      field_simp
    rw [hid]
    linarith
  have ht_rad : 1 - (t : ℝ) * R / ((t : ℝ) - 1) < 1 - R - 2 * ε := by
    have h1 : (t : ℝ) - 1 < R / (2 * ε) := by linarith
    have h2 : 2 * ε < R / ((t : ℝ) - 1) := by
      rw [lt_div_iff₀ ht1_pos]
      have := (lt_div_iff₀ (by positivity : 0 < 2 * ε)).mp h1
      linarith
    have hid : 1 - (t : ℝ) * R / ((t : ℝ) - 1) = 1 - R - R / ((t : ℝ) - 1) := by
      field_simp
      ring
    linarith
  refine ⟨s * t + 1, Nat.ceil (5 / ε) + 1, ?_⟩
  intro ι F _ _ _ _ k L γ α hk_ge hn_ge hℓF hR_eq hL_le hα hLR
  have _ : Nonempty ι := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
  set n : ℕ := Fintype.card ι
  let L₀ : ℕ := ℓ ^ t - 1
  have hpow4 : 4 ≤ ℓ ^ t := by
    calc
      4 = 2 ^ 2 := by norm_num
      _ ≤ ℓ ^ 2 := Nat.pow_le_pow_left hℓ2 2
      _ ≤ ℓ ^ t := Nat.pow_le_pow_right (by omega) ht2
  have hℓL₀ : ℓ ≤ L₀ := by
    have h1 : ℓ ^ 1 < ℓ ^ t := Nat.pow_lt_pow_right (by omega) (by omega : 1 < t)
    simpa [L₀] using Nat.le_sub_one_of_lt h1
  have hL_le_L₀ : L ≤ L₀ := by
    have hpow_le : (ℓ : ℝ) ^ (R / (2 * ε) - 1) ≤ (ℓ : ℝ) ^ (t : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ ℓ)) ht_ge
    rw [Real.rpow_natCast] at hpow_le
    have hLR' : (L : ℝ) ≤ ((ℓ ^ t - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ ℓ ^ t), Nat.cast_one, Nat.cast_pow]
      linarith
    exact_mod_cast hLR'
  have hLR₀ : IsListRecoverable
      (foldedReedSolomonCode s γ α k : Set (ι → Fin s → F)) (1 - R - ε) ℓ L₀ :=
    hLR.mono_listSize hL_le_L₀
  have hm_eq : Nat.ceil (Real.logb (ℓ : ℝ) ((L₀ : ℝ) + 1)) = t := by
    have hL₀1 : (L₀ : ℝ) + 1 = (ℓ : ℝ) ^ t := by
      have hnat : L₀ + 1 = ℓ ^ t := by omega
      have hcast : ((L₀ + 1 : ℕ) : ℝ) = ((ℓ ^ t : ℕ) : ℝ) := congrArg (Nat.cast (R := ℝ)) hnat
      push_cast at hcast
      exact hcast
    have hlogb : Real.logb (ℓ : ℝ) ((L₀ : ℝ) + 1) = (t : ℝ) := by
      rw [hL₀1, Real.logb_pow, Real.logb_self_eq_one (by exact_mod_cast (by omega : 1 < ℓ)),
        mul_one]
    rw [hlogb, Nat.ceil_natCast]
  have hR_le' : (k : ℝ) / ((s * n : ℕ) : ℝ) ≤
      (Nat.ceil (Real.logb (ℓ : ℝ) ((L₀ : ℝ) + 1)) - 1 : ℝ) /
        (Nat.ceil (Real.logb (ℓ : ℝ) ((L₀ : ℝ) + 1)) : ℝ) := by
    rw [hm_eq, hR_eq]
    exact hR_le_t
  have hk_ge' : (Nat.ceil (Real.logb (ℓ : ℝ) ((L₀ : ℝ) + 1)) : ℝ) ≤ ((k : ℝ) - 1) / (s : ℝ) := by
    rw [hm_eq, le_div_iff₀ (Nat.cast_pos.mpr hs)]
    have hnat : t * s ≤ k - 1 := by
      rw [mul_comm]
      omega
    have h1 : ((t * s : ℕ) : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    have hk1 : 1 ≤ k := by
      have : 1 ≤ s * t := Nat.mul_pos hs (by omega)
      omega
    rw [Nat.cast_mul, Nat.cast_sub hk1, Nat.cast_one] at h1
    exact h1
  have hbound := cor_bound_clean_app hs hℓ2 hℓL₀ hℓF hR_le' hk_ge' hα hLR₀
  dsimp only at hbound
  rw [hm_eq, hR_eq] at hbound
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h5n : 5 / (n : ℝ) < ε := by
    rw [div_lt_iff₀ hn_pos]
    have h1 : 5 / ε ≤ (Nat.ceil (5 / ε) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (5 / ε) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn_ge
    have h3 : 5 / ε < (n : ℝ) := by linarith
    have h4 := (div_lt_iff₀ hε0).mp h3
    linarith
  have hα_le1 : (L₀ + 1 - ℓ : ℝ) / ((L₀ : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have hℓ2R : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ2
    linarith
  have h_nonneg : 0 ≤ 1 - (t : ℝ) * R / ((t : ℝ) - 1) := by
    have hmul : (t : ℝ) * R ≤ (t : ℝ) - 1 := by
      have h1 := (le_div_iff₀ ht_pos).mp hR_le_t
      linarith
    have hdiv : (t : ℝ) * R / ((t : ℝ) - 1) ≤ 1 := (div_le_one ht1_pos).mpr hmul
    linarith
  have hprod_le :
      (L₀ + 1 - ℓ : ℝ) / ((L₀ : ℝ) + 1) * (1 - (t : ℝ) * R / ((t : ℝ) - 1)) ≤
        1 - (t : ℝ) * R / ((t : ℝ) - 1) := by
    calc
      (L₀ + 1 - ℓ : ℝ) / ((L₀ : ℝ) + 1) * (1 - (t : ℝ) * R / ((t : ℝ) - 1))
          ≤ 1 * (1 - (t : ℝ) * R / ((t : ℝ) - 1)) := mul_le_mul_of_nonneg_right hα_le1 h_nonneg
      _ = 1 - (t : ℝ) * R / ((t : ℝ) - 1) := one_mul _
  linarith

/-- Alias for `cor_FRSnot` matching `cor:rewrite_bound` (`main.tex:636-638`). -/
theorem cor_rewrite_bound {R ε : ℝ} {ℓ s : ℕ}
    (hR0 : 0 < R) (hR1 : R < 1) (hℓ2 : 2 ≤ ℓ) (hε0 : 0 < ε)
    (hε_lt : ε < R * (1 - R) / 4) (hs : 1 ≤ s) :
    ∃ K₀ N₀ : ℕ, ∀ {ι F : Type*} [Field F] [Fintype F] [Fintype ι] [DecidableEq F]
      {k L : ℕ} {γ : F} {α : ι → F},
      K₀ ≤ k → N₀ ≤ Fintype.card ι → ℓ ≤ Fintype.card F →
      (k : ℝ) / ((s * Fintype.card ι : ℕ) : ℝ) = R →
      (L : ℝ) ≤ (ℓ : ℝ) ^ (R / (2 * ε) - 1) - 1 →
      IsAppropriateEvalPoints s γ α →
      ¬ IsListRecoverable (foldedReedSolomonCode s γ α k : Set (ι → Fin s → F))
        (1 - R - ε) ℓ L :=
  cor_FRSnot hR0 hR1 hℓ2 hε0 hε_lt hs

end ListRecoveryUpperBounds

end

end Papers.arxiv_2408_15925
