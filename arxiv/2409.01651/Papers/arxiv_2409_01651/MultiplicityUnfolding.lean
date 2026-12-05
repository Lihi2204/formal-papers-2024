module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boulos El Hilany, Sébastien Tavenas,
   "Improved fewnomial upper bounds from Wronskians and dessins d'enfant", arXiv:2409.01651,
   https://arxiv.org/abs/2409.01651v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_01651.AnalyticPerturbation

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Analysis.Analytic.Order

/-!
# Multiplicity Unfolding for Two-Term Equations on $]0, 1[$

Formalizes the multiplicity-unfolding reduction on $I = ]0, 1[$ from `arXiv:2409.01651v1`
(Theorem 1.2 `\label{Main.Th}`, Section 2 line 274, and Section 4 lines 464–467) under standard
Lean axioms:

* `exists_distinct_roots_of_multiplicitySum_gt`: if a non-identically-zero two-term function
  $x^\alpha (1 - x)^\beta P(x) - Q(x)$ has analytic vanishing orders in $]0, 1[$ summing to
  strictly more than $\deg P + \deg Q + 2$, then polynomial-elimination jet unfolding produces
  nonzero real polynomials $P', Q'$ with $\deg P' \le \deg P$, $\deg Q' \le \deg Q$, and at least
  $\deg P' + \deg Q' + 3$ distinct roots in $]0, 1[$.
-/

public section

open Filter Set Topology
open scoped Polynomial

namespace Papers.arxiv_2409_01651

private lemma analyticOrderAt_eval_eq {R : Polynomial ℝ} (hR : R ≠ 0) (x₀ : ℝ) :
    analyticOrderAt (fun y : ℝ ↦ R.eval y) x₀ = R.rootMultiplicity x₀ := by
  obtain ⟨Q, hRQ, hndvd⟩ := R.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hR x₀
  rw [(analyticAt_eval R x₀).analyticOrderAt_eq_natCast]
  exact ⟨fun y ↦ Q.eval y, analyticAt_eval Q x₀, fun h0 ↦ hndvd (Polynomial.dvd_iff_isRoot.mpr h0),
    .of_forall fun y ↦ by
      simp only [smul_eq_mul]; conv_lhs => rw [hRQ]
      simp⟩

private lemma sum_analyticOrderNatAt_eval_le {R : Polynomial ℝ} (hR : R ≠ 0) (S : Finset ℝ) :
    ∑ x ∈ S, analyticOrderNatAt (fun y : ℝ ↦ R.eval y) x ≤ R.natDegree := by
  classical
  simp_rw [show ∀ x, analyticOrderNatAt (fun y : ℝ ↦ R.eval y) x = R.roots.count x from fun x ↦ by
    rw [analyticOrderNatAt, analyticOrderAt_eval_eq hR x, ENat.toNat_natCast,
      Polynomial.count_roots]]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_union_left (s₂ := R.roots.toFinset))
    fun _ _ _ ↦ Nat.zero_le _).trans ?_
  rw [← Finset.sum_subset Finset.subset_union_right fun x _ hx ↦
    Multiset.count_eq_zero.mpr (Multiset.mem_toFinset.not.mp hx), Multiset.toFinset_sum_count_eq]
  exact Polynomial.card_roots' R

private lemma poly_eq_zero_of_eval_eqOn_Ioo {R : Polynomial ℝ}
    (h : ∀ x ∈ Set.Ioo (0 : ℝ) 1, R.eval x = 0) : R = 0 := by_contra fun hR ↦ by
  have htop : analyticOrderAt (fun y : ℝ ↦ R.eval y) (1 / 2) = ⊤ :=
    analyticOrderAt_eq_top.mpr (Filter.eventually_of_mem
      (isOpen_Ioo.mem_nhds ⟨by norm_num, by norm_num⟩) h)
  rw [analyticOrderAt_eval_eq hR] at htop; simp at htop

private lemma analyticOrderAt_twoTermFun_ne_top {P Q : Polynomial ℝ} {α β : ℝ}
    (hNe : ∃ x ∈ Set.Ioo (0 : ℝ) 1, twoTermFun P Q α β x ≠ 0) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) : analyticOrderAt (twoTermFun P Q α β) x ≠ ⊤ := by
  obtain ⟨w₀, hw₀, hGw₀⟩ := hNe
  exact (analyticOnNhd_twoTermFun P Q α β).analyticOrderAt_ne_top_of_isPreconnected
    isPreconnected_Ioo hw₀ hx
    (by simp [(analyticOnNhd_twoTermFun P Q α β w₀ hw₀).analyticOrderAt_eq_zero.mpr hGw₀])

private lemma one_le_analyticOrderNatAt_twoTermFun {P Q : Polynomial ℝ} {α β : ℝ}
    (hNe : ∃ w ∈ Set.Ioo (0 : ℝ) 1, twoTermFun P Q α β w ≠ 0) {z : ℝ}
    (hz : z ∈ Set.Ioo (0 : ℝ) 1) (h0 : twoTermFun P Q α β z = 0) :
    1 ≤ analyticOrderNatAt (twoTermFun P Q α β) z :=
  Nat.pos_of_ne_zero fun hz0 ↦
    ((analyticOnNhd_twoTermFun P Q α β z hz).analyticOrderAt_ne_zero.mpr h0)
      (by rw [← Nat.cast_analyticOrderNatAt (analyticOrderAt_twoTermFun_ne_top hNe hz), hz0,
        Nat.cast_zero])

private lemma finsum_twoTermFun_eq_sum {P Q : Polynomial ℝ} {α β : ℝ}
    (hNe : ∃ x ∈ Set.Ioo (0 : ℝ) 1, twoTermFun P Q α β x ≠ 0) :
    (∑ᶠ x ∈ Set.Ioo (0 : ℝ) 1, analyticOrderNatAt (twoTermFun P Q α β) x) =
      ∑ x ∈ (finite_twoTermFun_zero_set hNe).toFinset,
        analyticOrderNatAt (twoTermFun P Q α β) x :=
  finsum_mem_eq_sum_of_subset _
    (fun _ hx ↦ (finite_twoTermFun_zero_set hNe).mem_toFinset.mpr
      ⟨hx.1, apply_eq_zero_of_analyticOrderNatAt_ne_zero (Function.mem_support.mp hx.2)⟩)
    fun _ hx ↦ ((finite_twoTermFun_zero_set hNe).mem_toFinset.mp hx).1

private lemma sum_le_finsum_twoTermFun {P Q : Polynomial ℝ} {α β : ℝ}
    (hNe : ∃ x ∈ Set.Ioo (0 : ℝ) 1, twoTermFun P Q α β x ≠ 0) {T : Finset ℝ}
    (hT : (T : Set ℝ) ⊆ Set.Ioo (0 : ℝ) 1) :
    ∑ x ∈ T, analyticOrderNatAt (twoTermFun P Q α β) x ≤
      ∑ᶠ x ∈ Set.Ioo (0 : ℝ) 1, analyticOrderNatAt (twoTermFun P Q α β) x := by
  classical
  rw [finsum_twoTermFun_eq_sum hNe]; set S := (finite_twoTermFun_zero_set hNe).toFinset
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_union_left (s₂ := S))
    fun _ _ _ ↦ Nat.zero_le _).trans ?_
  rw [← Finset.sum_subset Finset.subset_union_right fun x hxU hxS ↦ by_contra fun hne0 ↦
    (Finset.mem_union.mp hxU).elim (fun hxT ↦ hxS ((finite_twoTermFun_zero_set hNe).mem_toFinset.mpr
      ⟨hT hxT, apply_eq_zero_of_analyticOrderNatAt_ne_zero hne0⟩)) hxS]

private lemma ne_zero_and_ne_zero_of_multiplicitySum_gt {P Q : Polynomial ℝ} {α β : ℝ}
    (hNe : ∃ x ∈ Set.Ioo (0 : ℝ) 1, twoTermFun P Q α β x ≠ 0)
    (hMult : P.natDegree + Q.natDegree + 2 <
      ∑ᶠ x ∈ Set.Ioo (0 : ℝ) 1, analyticOrderNatAt (twoTermFun P Q α β) x) :
    P ≠ 0 ∧ Q ≠ 0 := by
  rw [finsum_twoTermFun_eq_sum hNe] at hMult; set S := (finite_twoTermFun_zero_set hNe).toFinset
  refine ⟨fun hP0 ↦ ?_, fun hQ0 ↦ ?_⟩
  · subst hP0
    have hQ : Q ≠ 0 := by rintro rfl; obtain ⟨_, _, hx⟩ := hNe; simp [twoTermFun_def] at hx
    have hle := sum_analyticOrderNatAt_eval_le hQ S
    simp_rw [show ∀ x, analyticOrderNatAt (fun y ↦ Q.eval y) x =
      analyticOrderNatAt (twoTermFun 0 Q α β) x from fun x ↦ by
        simp [analyticOrderNatAt, show twoTermFun 0 Q α β = -(fun y ↦ Q.eval y) from
          funext fun _ ↦ by simp [twoTermFun_def], analyticOrderAt_neg]] at hle
    simp only [Polynomial.natDegree_zero, zero_add] at hMult; omega
  · subst hQ0
    have hP : P ≠ 0 := by rintro rfl; obtain ⟨_, _, hx⟩ := hNe; simp [twoTermFun_def] at hx
    have hsum_eq : (∑ x ∈ S, analyticOrderNatAt (twoTermFun P 0 α β) x) =
        ∑ x ∈ S, analyticOrderNatAt (fun y ↦ P.eval y) x := Finset.sum_congr rfl fun x hx ↦ by
      have hxI := ((finite_twoTermFun_zero_set hNe).mem_toFinset.mp hx).1
      have hw0 : analyticOrderAt (fun y : ℝ ↦ y ^ α * (1 - y) ^ β) x = 0 :=
        (analyticAt_weight hxI).analyticOrderAt_eq_zero.mpr (mul_ne_zero
          (Real.rpow_pos_of_pos hxI.1 α).ne' (Real.rpow_pos_of_pos (sub_pos.mpr hxI.2) β).ne')
      simp [analyticOrderNatAt, show twoTermFun P 0 α β = (fun y ↦ y ^ α * (1 - y) ^ β) *
        (fun y ↦ P.eval y) from funext fun _ ↦ by simp [twoTermFun_def],
        analyticOrderAt_mul (analyticAt_weight hxI) (analyticAt_eval P x), hw0]
    have := sum_analyticOrderNatAt_eval_le hP S
    simp only [Polynomial.natDegree_zero, add_zero, hsum_eq] at hMult; omega

private lemma gcd_reduce_twoTermFun {P Q : Polynomial ℝ} {α β : ℝ}
    (hNe : ∃ x ∈ Set.Ioo (0 : ℝ) 1, twoTermFun P Q α β x ≠ 0)
    (hMult : P.natDegree + Q.natDegree + 2 <
      ∑ᶠ x ∈ Set.Ioo (0 : ℝ) 1, analyticOrderNatAt (twoTermFun P Q α β) x) :
    ∃ D₀ P₁ Q₁ : Polynomial ℝ, D₀ ≠ 0 ∧ P₁ ≠ 0 ∧ Q₁ ≠ 0 ∧ IsCoprime P₁ Q₁ ∧
      P.natDegree = D₀.natDegree + P₁.natDegree ∧ Q.natDegree = D₀.natDegree + Q₁.natDegree ∧
      (D₀.natDegree = 0 → IsCoprime P Q) ∧
      (∃ x ∈ Set.Ioo (0 : ℝ) 1, twoTermFun P₁ Q₁ α β x ≠ 0) ∧
      P₁.natDegree + Q₁.natDegree + 2 <
        ∑ᶠ x ∈ Set.Ioo (0 : ℝ) 1, analyticOrderNatAt (twoTermFun P₁ Q₁ α β) x := by
  obtain ⟨hP, hQ⟩ := ne_zero_and_ne_zero_of_multiplicitySum_gt hNe hMult
  let A₀ := EuclideanDomain.gcdA P Q; let B₀ := EuclideanDomain.gcdB P Q
  set D₀ := EuclideanDomain.gcd P Q with hD₀_def
  obtain ⟨P₁, hPP₁⟩ := EuclideanDomain.gcd_dvd_left P Q
  obtain ⟨Q₁, hQQ₁⟩ := EuclideanDomain.gcd_dvd_right P Q
  have hbez : D₀ = P * A₀ + Q * B₀ := EuclideanDomain.gcd_eq_gcd_ab P Q
  rw [← hD₀_def] at hPP₁ hQQ₁
  have hD₀ : D₀ ≠ 0 := fun h0 ↦ hP (hPP₁.trans (by rw [h0, zero_mul]))
  have hP₁ : P₁ ≠ 0 := fun h0 ↦ hP (hPP₁.trans (by rw [h0, mul_zero]))
  have hQ₁ : Q₁ ≠ 0 := fun h0 ↦ hQ (hQQ₁.trans (by rw [h0, mul_zero]))
  have hfn : twoTermFun P Q α β = (fun y ↦ D₀.eval y) * twoTermFun P₁ Q₁ α β := funext fun y ↦ by
    simp only [Pi.mul_apply, twoTermFun_def]; conv_lhs => rw [hPP₁, hQQ₁]
    simp only [Polynomial.eval_mul]; ring
  obtain ⟨w₀, hw₀, hGw₀⟩ := id hNe
  have hNe₁ : ∃ x ∈ Set.Ioo (0 : ℝ) 1, twoTermFun P₁ Q₁ α β x ≠ 0 :=
    ⟨w₀, hw₀, fun h0 ↦ hGw₀ (by simp [hfn, h0])⟩
  set S := (finite_twoTermFun_zero_set hNe).toFinset with hS_def
  have hS_sub : (S : Set ℝ) ⊆ Set.Ioo (0 : ℝ) 1 := fun x hx ↦
    ((finite_twoTermFun_zero_set hNe).mem_toFinset.mp hx).1
  have hsum_split : (∑ x ∈ S, analyticOrderNatAt (twoTermFun P Q α β) x) =
      (∑ x ∈ S, analyticOrderNatAt (fun y ↦ D₀.eval y) x) +
        (∑ x ∈ S, analyticOrderNatAt (twoTermFun P₁ Q₁ α β) x) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hxI := hS_sub hx; rw [hfn]
    exact analyticOrderNatAt_mul (analyticAt_eval D₀ x) (analyticOnNhd_twoTermFun P₁ Q₁ α β x hxI)
      (by simp [analyticOrderAt_eval_eq hD₀ x]) (analyticOrderAt_twoTermFun_ne_top hNe₁ hxI)
  have hdegP : P.natDegree = D₀.natDegree + P₁.natDegree := hPP₁ ▸ Polynomial.natDegree_mul hD₀ hP₁
  have hdegQ : Q.natDegree = D₀.natDegree + Q₁.natDegree := hQQ₁ ▸ Polynomial.natDegree_mul hD₀ hQ₁
  rw [finsum_twoTermFun_eq_sum hNe, ← hS_def, hsum_split] at hMult
  have := sum_analyticOrderNatAt_eval_le hD₀ S; have := sum_le_finsum_twoTermFun hNe₁ hS_sub
  refine ⟨D₀, P₁, Q₁, hD₀, hP₁, hQ₁, ⟨A₀, B₀, mul_left_cancel₀ hD₀ (by
      rw [mul_one]; conv_rhs => rw [hbez, hPP₁, hQQ₁]
      ring)⟩,
    hdegP, hdegQ, fun hdeg0 ↦ ?_, hNe₁, by omega⟩
  have hC := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
  have hc0 : D₀.coeff 0 ≠ 0 := fun h0 ↦ hD₀ (by rw [hC, h0, Polynomial.C_0])
  refine ⟨Polynomial.C (D₀.coeff 0)⁻¹ * A₀, Polynomial.C (D₀.coeff 0)⁻¹ * B₀, ?_⟩
  rw [show Polynomial.C (D₀.coeff 0)⁻¹ * A₀ * P + Polynomial.C (D₀.coeff 0)⁻¹ * B₀ * Q =
    Polynomial.C (D₀.coeff 0)⁻¹ * (P * A₀ + Q * B₀) by ring, ← hbez]
  conv_lhs => arg 2; rw [hC]
  rw [← Polynomial.C_mul, inv_mul_cancel₀ hc0, Polynomial.C_1]

private lemma eq_zero_of_twoTermFun_eqOn_zero {P Q P₀ Q₀ : Polynomial ℝ} {α β : ℝ}
    (hNe : ∃ x ∈ Set.Ioo (0 : ℝ) 1, twoTermFun P Q α β x ≠ 0)
    (hMult : P.natDegree + Q.natDegree + 2 <
      ∑ᶠ x ∈ Set.Ioo (0 : ℝ) 1, analyticOrderNatAt (twoTermFun P Q α β) x)
    (hP₀_deg : P₀.natDegree ≤ P.natDegree) (hQ₀_deg : Q₀.natDegree ≤ Q.natDegree)
    (h0 : ∀ x ∈ Set.Ioo (0 : ℝ) 1, twoTermFun P₀ Q₀ α β x = 0) : P₀ = 0 ∧ Q₀ = 0 := by
  have hP₀ : P₀ = 0 := by_contra fun hP₀_ne ↦ by
    let R₀ := Q₀ * P - P₀ * Q
    have hR₀_eq : ∀ y ∈ Set.Ioo (0 : ℝ) 1, P₀.eval y * twoTermFun P Q α β y = R₀.eval y :=
      fun y hy ↦ by
        simp only [R₀, twoTermFun_def, Polynomial.eval_sub, Polynomial.eval_mul]
        have h0y := (twoTermFun_def P₀ Q₀ α β y).symm.trans (h0 y hy)
        rw [show P₀.eval y * (y ^ α * (1 - y) ^ β * P.eval y - Q.eval y) =
          (y ^ α * (1 - y) ^ β * P₀.eval y) * P.eval y - P₀.eval y * Q.eval y by ring,
          sub_eq_zero.mp h0y]
    have hR₀_ne : R₀ ≠ 0 := fun hR₀0 ↦ by
      obtain ⟨w₀, hw₀, hGw₀⟩ := hNe
      have htop := analyticOrderAt_eq_top.mpr (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hw₀)
        fun y hy ↦ by simpa [hR₀0] using hR₀_eq y hy :
          ((fun y ↦ P₀.eval y) * twoTermFun P Q α β) =ᶠ[𝓝 w₀] 0)
      rw [analyticOrderAt_mul (analyticAt_eval P₀ w₀) (analyticOnNhd_twoTermFun P Q α β w₀ hw₀),
        analyticOrderAt_eval_eq hP₀_ne w₀,
        (analyticOnNhd_twoTermFun P Q α β w₀ hw₀).analyticOrderAt_eq_zero.mpr hGw₀] at htop
      simp at htop
    have hR₀_deg : R₀.natDegree ≤ P.natDegree + Q.natDegree :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le (Polynomial.natDegree_mul_le.trans (by omega))
        (Polynomial.natDegree_mul_le.trans (by omega)))
    set S := (finite_twoTermFun_zero_set hNe).toFinset with hS_def
    have hle_pt : ∀ x ∈ S, analyticOrderNatAt (twoTermFun P Q α β) x ≤
        analyticOrderNatAt (fun y ↦ R₀.eval y) x := fun x hx ↦ by
      have hxI := ((finite_twoTermFun_zero_set hNe).mem_toFinset.mp hx).1
      rw [← TauCeti.analyticOrderNatAt_congr
        (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hxI) (hR₀_eq · ·)),
        show (fun y ↦ P₀.eval y * twoTermFun P Q α β y) =
          (fun y ↦ P₀.eval y) * twoTermFun P Q α β from rfl,
        analyticOrderNatAt_mul (analyticAt_eval P₀ x) (analyticOnNhd_twoTermFun P Q α β x hxI)
          (by simp [analyticOrderAt_eval_eq hP₀_ne x]) (analyticOrderAt_twoTermFun_ne_top hNe hxI)]
      omega
    rw [finsum_twoTermFun_eq_sum hNe, ← hS_def] at hMult
    have := (Finset.sum_le_sum hle_pt).trans
      ((sum_analyticOrderNatAt_eval_le hR₀_ne S).trans hR₀_deg); omega
  refine ⟨hP₀, poly_eq_zero_of_eval_eqOn_Ioo fun x hx ↦ ?_⟩
  have := h0 x hx; simp [twoTermFun_def, hP₀] at this; linarith

private lemma sum_pred_order_le_of_isCoprime {P Q : Polynomial ℝ} {α β : ℝ}
    (hP : P ≠ 0) (hQ : Q ≠ 0) (hCop : IsCoprime P Q)
    (hNe : ∃ x ∈ Set.Ioo (0 : ℝ) 1, twoTermFun P Q α β x ≠ 0)
    (hMult : P.natDegree + Q.natDegree + 2 <
      ∑ᶠ x ∈ Set.Ioo (0 : ℝ) 1, analyticOrderNatAt (twoTermFun P Q α β) x) :
    ∑ x ∈ (finite_twoTermFun_zero_set hNe).toFinset,
      (analyticOrderNatAt (twoTermFun P Q α β) x - 1) ≤ P.natDegree + Q.natDegree + 1 := by
  let G := twoTermFun P Q α β; have hana := analyticOnNhd_twoTermFun P Q α β
  let K := Q * weightDerivPoly α β P - Polynomial.X * (1 - Polynomial.X) * Q.derivative * P
  have hK_deg : K.natDegree ≤ P.natDegree + Q.natDegree + 1 :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le
      (Polynomial.natDegree_mul_le.trans (by have := natDegree_weightDerivPoly_le α β P; omega))
      (Polynomial.natDegree_mul_le.trans
        (by have := natDegree_X_mul_one_sub_X_mul_deriv_le Q; omega)))
  have hK_id : ∀ y ∈ Set.Ioo (0 : ℝ) 1, Q.eval y * deriv G y - Q.derivative.eval y * G y =
      y ^ (α - 1) * (1 - y) ^ (β - 1) * K.eval y := fun y hy ↦ by
    have hdG : deriv G y = y ^ (α - 1) * (1 - y) ^ (β - 1) * (weightDerivPoly α β P).eval y -
        Q.derivative.eval y := by
      rw [show G = fun i ↦ i ^ α * (1 - i) ^ β * P.eval i - Q.eval i from
        funext (twoTermFun_def P Q α β)]
      exact ((hasDerivAt_weighted_poly α β P hy).fun_sub (Q.hasDerivAt y)).deriv
    have hp1 : y ^ α = y ^ (α - 1) * y := by
      conv_lhs => rw [show α = α - 1 + 1 by ring]; rw [Real.rpow_add hy.1, Real.rpow_one]
    have hp2 : (1 - y) ^ β = (1 - y) ^ (β - 1) * (1 - y) := by
      conv_lhs => rw [show β = β - 1 + 1 by ring]
      rw [Real.rpow_add (sub_pos.mpr hy.2), Real.rpow_one]
    rw [hdG]; simp only [G, twoTermFun_def, K, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_one, Polynomial.eval_X]; rw [hp1, hp2]; ring
  have hord_Q : ∀ {f : ℝ → ℝ} {x : ℝ}, AnalyticAt ℝ f x → Q.eval x ≠ 0 → f x = 0 →
      analyticOrderAt f x ≠ ⊤ →
      analyticOrderAt ((fun y ↦ Q.eval y) * deriv f + -((fun y ↦ Q.derivative.eval y) * f)) x =
        ((analyticOrderNatAt f x - 1 : ℕ) : ℕ∞) := fun {f x} hf hQx hfx0 hntop ↦ by
    have hm1 : 1 ≤ analyticOrderNatAt f x := Nat.pos_of_ne_zero fun hz ↦
      (hf.analyticOrderAt_ne_zero.mpr hfx0)
        (by rw [← Nat.cast_analyticOrderNatAt hntop, hz, Nat.cast_zero])
    let n := analyticOrderNatAt f x - 1
    have hof : analyticOrderAt f x = (n + 1 : ℕ) := by
      rw [← Nat.cast_analyticOrderNatAt hntop]; congr 1; omega
    have ho1 : analyticOrderAt ((fun y ↦ Q.eval y) * deriv f) x = n := by
      rw [analyticOrderAt_mul (analyticAt_eval Q x) hf.deriv,
        (analyticAt_eval Q x).analyticOrderAt_eq_zero.mpr hQx, zero_add,
        analyticOrderAt_deriv_of_pos hf (by exact_mod_cast hof)]
    have ho2 : (n : ℕ∞) < analyticOrderAt (-((fun y ↦ Q.derivative.eval y) * f)) x := by
      rw [analyticOrderAt_neg, analyticOrderAt_mul (analyticAt_eval Q.derivative x) hf, hof]
      exact lt_of_lt_of_le (by norm_cast; omega : (n : ℕ∞) < ((n + 1 : ℕ) : ℕ∞)) le_add_self
    rw [analyticOrderAt_add_eq_left_of_lt (ho1.symm ▸ ho2), ho1]
  have hK_ne : K ≠ 0 := fun hK0 ↦ by
    obtain ⟨y₀, hy₀, hQy₀⟩ : ∃ y₀ ∈ Set.Ioo (0 : ℝ) 1, Q.eval y₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hQ (poly_eq_zero_of_eval_eqOn_Ioo hall)
    let c₀ := G y₀ / Q.eval y₀; set G₁ := twoTermFun P (Polynomial.C (1 + c₀) * Q) α β
    have hana₁ : AnalyticOnNhd ℝ G₁ (Set.Ioo (0 : ℝ) 1) :=
      analyticOnNhd_twoTermFun P (Polynomial.C (1 + c₀) * Q) α β
    have hG₁_eq : G₁ = fun y ↦ G y - c₀ * Q.eval y := funext fun y ↦ by
      simp only [G₁, G, twoTermFun_def, Polynomial.eval_mul, Polynomial.eval_C]; ring
    have hG₁_top : analyticOrderAt G₁ y₀ = ⊤ := by_contra fun hntop ↦ by
      have ho := hord_Q (hana₁ y₀ hy₀) hQy₀
        (by rw [congr_fun hG₁_eq y₀]; simp [c₀, div_mul_cancel₀ _ hQy₀]) hntop
      have hzero : ((fun y ↦ Q.eval y) * deriv G₁ + -((fun y ↦ Q.derivative.eval y) * G₁)) =ᶠ[𝓝 y₀]
          0 := Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hy₀) fun y hy ↦ by
        simp only [Pi.add_apply, Pi.neg_apply, Pi.mul_apply, Pi.zero_apply]
        have hd₁ : deriv G₁ y = deriv G y - c₀ * Q.derivative.eval y := by
          rw [hG₁_eq]; exact (((hana y hy).differentiableAt.hasDerivAt).fun_sub
            ((Q.hasDerivAt y).const_mul c₀)).deriv
        have hk0 := hK_id y hy; simp only [hK0, Polynomial.eval_zero, mul_zero] at hk0
        rw [hd₁, show G₁ y = G y - c₀ * Q.eval y from congr_fun hG₁_eq y]; linarith
      rw [analyticOrderAt_eq_top.mpr hzero] at ho; exact ENat.top_ne_natCast _ ho
    exact hP (eq_zero_of_twoTermFun_eqOn_zero hNe hMult le_rfl
      (Polynomial.natDegree_C_mul_le (1 + c₀) Q)
      (hana₁.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ioo hy₀
        (analyticOrderAt_eq_top.mp hG₁_top))).1
  set S := (finite_twoTermFun_zero_set hNe).toFinset
  refine (le_of_eq (Finset.sum_congr rfl fun x hx ↦ ?_)).trans
    ((sum_analyticOrderNatAt_eval_le hK_ne S).trans hK_deg)
  rcases (finite_twoTermFun_zero_set hNe).mem_toFinset.mp hx with ⟨hxI, hGx0⟩
  have hQx := eval_ne_zero_of_isCoprime_of_twoTermFun_eq_zero hCop hxI hGx0
  have ho_diff := hord_Q (hana x hxI) hQx hGx0 (analyticOrderAt_twoTermFun_ne_top hNe hxI)
  have hw0 : analyticOrderAt (fun y : ℝ ↦ y ^ (α - 1) * (1 - y) ^ (β - 1)) x = 0 :=
    (analyticAt_weight hxI).analyticOrderAt_eq_zero.mpr (mul_ne_zero
      (Real.rpow_pos_of_pos hxI.1 _).ne' (Real.rpow_pos_of_pos (sub_pos.mpr hxI.2) _).ne')
  rw [analyticOrderAt_congr (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hxI) fun y hy ↦ by
      simpa [sub_eq_add_neg] using hK_id y hy :
      ((fun y ↦ Q.eval y) * deriv G + -((fun y ↦ Q.derivative.eval y) * G)) =ᶠ[𝓝 x]
        (fun y ↦ y ^ (α - 1) * (1 - y) ^ (β - 1)) * (fun y ↦ K.eval y)),
    analyticOrderAt_mul (analyticAt_weight hxI) (analyticAt_eval K x), hw0, zero_add] at ho_diff
  conv_rhs => rw [analyticOrderNatAt, ho_diff, ENat.toNat_natCast]

private lemma exists_unfolding_direction {P Q : Polynomial ℝ} {α β : ℝ}
    (hP : P ≠ 0) (hQ : Q ≠ 0) (hCop : IsCoprime P Q)
    (hNe : ∃ x ∈ Set.Ioo (0 : ℝ) 1, twoTermFun P Q α β x ≠ 0)
    (hMult : P.natDegree + Q.natDegree + 2 <
      ∑ᶠ x ∈ Set.Ioo (0 : ℝ) 1, analyticOrderNatAt (twoTermFun P Q α β) x)
    (hCard : (finite_twoTermFun_zero_set hNe).toFinset.card ≤ P.natDegree + Q.natDegree + 2) :
    let S := (finite_twoTermFun_zero_set hNe).toFinset
    let m := analyticOrderNatAt (twoTermFun P Q α β)
    ∃ (x₁ : ℝ) (c : ℝ → ℕ) (P_H Q_H : Polynomial ℝ),
      x₁ ∈ S ∧ 2 ≤ m x₁ ∧ c x₁ = m x₁ - 2 ∧
      (∀ x ∈ S, x ≠ x₁ → c x = m x - 1 ∨ c x = m x) ∧
      P_H.natDegree ≤ P.natDegree ∧ Q_H.natDegree ≤ Q.natDegree ∧
      (∃ z ∈ Set.Ioo (0 : ℝ) 1, twoTermFun P_H Q_H α β z ≠ 0) ∧
      ∀ x ∈ S, min (m x) (analyticOrderNatAt (twoTermFun P_H Q_H α β) x) = c x := by
  classical
  let r := P.natDegree; let s := Q.natDegree; let G := twoTermFun P Q α β
  set S := (finite_twoTermFun_zero_set hNe).toFinset with hS_def; let m := analyticOrderNatAt G
  have hS_mem : ∀ x ∈ S, x ∈ Set.Ioo (0 : ℝ) 1 ∧ G x = 0 := fun x hx ↦
    (finite_twoTermFun_zero_set hNe).mem_toFinset.mp hx
  have hm1 : ∀ x ∈ S, 1 ≤ m x := fun x hx ↦
    one_le_analyticOrderNatAt_twoTermFun hNe (hS_mem x hx).1 (hS_mem x hx).2
  have hMult_sum : r + s + 2 < ∑ x ∈ S, m x := by rwa [finsum_twoTermFun_eq_sum hNe] at hMult
  obtain ⟨x₁, hx₁S, hm₁⟩ : ∃ x₁ ∈ S, 2 ≤ m x₁ := by_contra fun hall ↦ by
    push Not at hall
    have hle := Finset.sum_le_sum fun x hx ↦ show m x ≤ 1 by have := hall x hx; omega
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hle; omega
  have hpred : ∑ x ∈ S, (m x - 1) ≤ r + s + 1 := by
    simpa only [← hS_def] using sum_pred_order_le_of_isCoprime hP hQ hCop hNe hMult
  have hsum_diff : (∑ x ∈ S.erase x₁, m x) = (∑ x ∈ S.erase x₁, (m x - 1)) + (S.erase x₁).card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x hx ↦ by have := hm1 x (Finset.mem_of_mem_erase hx); omega
  have hlow_hi : (m x₁ - 2) + ∑ x ∈ S.erase x₁, (m x - 1) ≤ r + s ∧
      r + s ≤ (m x₁ - 2) + ∑ x ∈ S.erase x₁, m x := by
    have := Finset.add_sum_erase S (fun x ↦ m x - 1) hx₁S; have := Finset.add_sum_erase S m hx₁S
    omega
  obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq (s := S.erase x₁)
    (n := r + s - ((m x₁ - 2) + ∑ x ∈ S.erase x₁, (m x - 1))) (by omega)
  let c : ℝ → ℕ := fun x ↦ if x = x₁ then m x₁ - 2 else if x ∈ T then m x else m x - 1
  have hc_sum : ∑ x ∈ S, c x = r + s := by
    rw [← Finset.add_sum_erase S c hx₁S]
    have her : (∑ x ∈ S.erase x₁, c x) = (∑ x ∈ S.erase x₁, (m x - 1)) + T.card := by
      have hite : ∑ x ∈ S.erase x₁, c x = ∑ x ∈ S.erase x₁, ((m x - 1) + if x ∈ T then 1 else 0) :=
        Finset.sum_congr rfl fun x hx ↦ by
          have hne := Finset.ne_of_mem_erase hx; have h1 := hm1 x (Finset.mem_of_mem_erase hx)
          by_cases hxT : x ∈ T <;> simp [c, hne, hxT]; omega
      rw [hite, Finset.sum_add_distrib, Finset.sum_boole, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr hT_sub, Nat.cast_id]
    have hcx₁ : c x₁ = m x₁ - 2 := by simp [c]
    rw [hcx₁, her, hT_card]; omega
  let V := (Fin (r + 1) → ℝ) × (Fin (s + 1) → ℝ); let W := (Σ x : ↥S, Fin (c x.1)) → ℝ
  let twoV : V → ℝ → ℝ := fun u ↦ twoTermFun (polyFromCoeffs u.1) (polyFromCoeffs u.2) α β
  let JetMap : V →ₗ[ℝ] W :=
    { toFun := fun u idx ↦ iteratedDeriv idx.2.1 (twoV u) idx.1.1
      map_add' := fun u v ↦ funext fun idx ↦ by
        rw [Pi.add_apply, show twoV (u + v) = fun y ↦ twoV u y + twoV v y from funext fun y ↦ by
          change twoTermFun (polyFromCoeffs (u.1 + v.1)) (polyFromCoeffs (u.2 + v.2)) α β y = _
          simp only [twoV, twoTermFun_def, polyFromCoeffs_add, Polynomial.eval_add]; ring]
        exact iteratedDeriv_fun_add
          ((analyticOnNhd_twoTermFun _ _ α β idx.1.1 (hS_mem _ idx.1.2).1).contDiffAt)
          ((analyticOnNhd_twoTermFun _ _ α β idx.1.1 (hS_mem _ idx.1.2).1).contDiffAt)
      map_smul' := fun t u ↦ funext fun idx ↦ by
        simp only [RingHom.id_apply, show twoV (t • u) = fun y ↦ t * twoV u y from funext fun y ↦ by
          change twoTermFun (polyFromCoeffs (t • u.1)) (polyFromCoeffs (t • u.2)) α β y = _
          simp only [twoV, twoTermFun_def, polyFromCoeffs_smul, Polynomial.eval_smul, smul_eq_mul]
          ring]
        exact iteratedDeriv_fun_const_smul_field t _ }
  have hker2 : 2 ≤ Module.finrank ℝ (LinearMap.ker JetMap) := by
    have hdimV : Module.finrank ℝ V = r + s + 2 := by
      simp only [V, Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
      omega
    have hdimW : Module.finrank ℝ W = r + s := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sigma]
      simp only [Fintype.card_fin, Finset.univ_eq_attach, Finset.sum_attach S c, hc_sum]
    have := LinearMap.finrank_range_add_finrank_ker JetMap
    have := Submodule.finrank_le (LinearMap.range JetMap); omega
  obtain ⟨a₀, ha₀⟩ := exists_polyFromCoeffs_eq_of_natDegree_le (d := r) le_rfl
  obtain ⟨b₀, hb₀⟩ := exists_polyFromCoeffs_eq_of_natDegree_le (d := s) le_rfl
  let u₀ : V := (a₀, b₀)
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ hP (by
    rw [← ha₀, show a₀ = 0 from congr_arg Prod.fst h0, polyFromCoeffs_zero])
  obtain ⟨u_H, hu_H_ker, hu_H_not⟩ : ∃ u_H ∈ LinearMap.ker JetMap, u_H ∉ Submodule.span ℝ {u₀} := by
    by_contra hall; push Not at hall
    have h1 := Submodule.finrank_mono (show LinearMap.ker JetMap ≤ Submodule.span ℝ {u₀} from hall)
    rw [finrank_span_singleton hu₀_ne] at h1; omega
  let P_H := polyFromCoeffs u_H.1; let Q_H := polyFromCoeffs u_H.2; let H := twoTermFun P_H Q_H α β
  have hPH_deg : P_H.natDegree ≤ r := natDegree_polyFromCoeffs_le u_H.1
  have hQH_deg : Q_H.natDegree ≤ s := natDegree_polyFromCoeffs_le u_H.2
  have hu_H_zero : P_H = 0 → Q_H = 0 → False := fun hP0 hQ0 ↦ hu_H_not (by
    rw [show u_H = 0 from Prod.ext ((polyFromCoeffs_eq_zero_iff u_H.1).mp hP0)
      ((polyFromCoeffs_eq_zero_iff u_H.2).mp hQ0)]; exact Submodule.zero_mem _)
  have hH_ne : ∃ z ∈ Set.Ioo (0 : ℝ) 1, H z ≠ 0 := by_contra fun h0 ↦ by
    push Not at h0
    obtain ⟨hP0, hQ0⟩ := eq_zero_of_twoTermFun_eqOn_zero hNe hMult hPH_deg hQH_deg h0
    exact hu_H_zero hP0 hQ0
  let R := P * Q_H - P_H * Q
  have hR_ne : R ≠ 0 := fun hR0 ↦ by
    have heq : P * Q_H = P_H * Q := sub_eq_zero.mp hR0
    obtain ⟨L, hL⟩ := hCop.dvd_of_dvd_mul_right (⟨Q_H, heq.symm⟩ : P ∣ P_H * Q)
    have hL_ne : L ≠ 0 := fun h0 ↦ by
      have hPH0 : P_H = 0 := by simpa [h0] using hL
      exact hu_H_zero hPH0 ((mul_eq_zero.mp (by simpa [hPH0] using heq)).resolve_left hP)
    have hL_deg : L.natDegree = 0 := by
      have := congr_arg Polynomial.natDegree hL; rw [Polynomial.natDegree_mul hP hL_ne] at this
      omega
    have hPH_t : P_H = L.coeff 0 • P := by
      rw [hL]; conv_lhs => arg 2; rw [Polynomial.eq_C_of_natDegree_eq_zero hL_deg]
      rw [mul_comm, Polynomial.C_mul']
    have hQH_t : Q_H = L.coeff 0 • Q :=
      mul_left_cancel₀ hP (by rw [heq, hPH_t, smul_mul_assoc, ← mul_smul_comm])
    exact hu_H_not (Submodule.mem_span_singleton.mpr ⟨L.coeff 0, Prod.ext
      (polyFromCoeffs_injective (by
        change polyFromCoeffs (L.coeff 0 • a₀) = P_H; rw [polyFromCoeffs_smul, ha₀, hPH_t]))
      (polyFromCoeffs_injective (by
        change polyFromCoeffs (L.coeff 0 • b₀) = Q_H; rw [polyFromCoeffs_smul, hb₀, hQH_t]))⟩)
  have hc_le_min : ∀ x ∈ S, c x ≤ min (m x) (analyticOrderNatAt H x) := fun x hxS ↦ by
    refine le_min (by by_cases h1 : x = x₁ <;> by_cases h2 : x ∈ T <;> simp [c, h1, h2]) ?_
    have hle_e : (c x : ℕ∞) ≤ analyticOrderAt H x :=
      (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero
        (analyticOnNhd_twoTermFun P_H Q_H α β x (hS_mem x hxS).1)).mpr fun k hk ↦
          congr_fun (LinearMap.mem_ker.mp hu_H_ker) ⟨⟨x, hxS⟩, ⟨k, hk⟩⟩
    rw [← Nat.cast_analyticOrderNatAt (analyticOrderAt_twoTermFun_ne_top hH_ne (hS_mem x hxS).1)]
      at hle_e
    exact_mod_cast hle_e
  have hmin_le_R : ∀ x ∈ S, min (m x) (analyticOrderNatAt H x) ≤
      analyticOrderNatAt (fun y ↦ R.eval y) x := fun x hxS ↦ by
    have hxI := (hS_mem x hxS).1
    have hmul : ∀ {F : Polynomial ℝ} {f : ℝ → ℝ}, AnalyticAt ℝ f x → analyticOrderAt f x ≠ ⊤ →
        min (m x) (analyticOrderNatAt H x) ≤ analyticOrderNatAt f x →
        (min (m x) (analyticOrderNatAt H x) : ℕ∞) ≤
          analyticOrderAt ((fun y ↦ F.eval y) * f) x := fun {F f} hf hnt hle ↦ by
      rw [analyticOrderAt_mul (analyticAt_eval F x) hf, ← Nat.cast_analyticOrderNatAt hnt]
      exact (Nat.cast_le.mpr hle).trans le_add_self
    have hleR := (le_min
      (hmul (F := P_H) (analyticOnNhd_twoTermFun P Q α β x hxI)
        (analyticOrderAt_twoTermFun_ne_top hNe hxI) (min_le_left _ _))
      (hmul (F := P) (analyticOnNhd_twoTermFun P_H Q_H α β x hxI)
        (analyticOrderAt_twoTermFun_ne_top hH_ne hxI) (min_le_right _ _))).trans
      (le_analyticOrderAt_sub (f := (fun y ↦ P_H.eval y) * G)
        (g := (fun y ↦ P.eval y) * H) (z₀ := x))
    rw [show ((fun y ↦ P_H.eval y) * G - (fun y ↦ P.eval y) * H) = fun y ↦ R.eval y from
        funext fun y ↦ by
          simp only [Pi.sub_apply, Pi.mul_apply, R, G, H, twoTermFun_def, Polynomial.eval_sub,
            Polynomial.eval_mul]; ring,
      analyticOrderAt_eval_eq hR_ne x] at hleR
    rw [show analyticOrderNatAt (fun y ↦ R.eval y) x = R.rootMultiplicity x by
      rw [analyticOrderNatAt, analyticOrderAt_eval_eq hR_ne x, ENat.toNat_natCast]]
    exact Nat.cast_le.mp hleR
  have hsum_le : ∑ x ∈ S, min (m x) (analyticOrderNatAt H x) ≤ ∑ x ∈ S, c x := by
    rw [hc_sum]; exact (Finset.sum_le_sum hmin_le_R).trans
      ((sum_analyticOrderNatAt_eval_le hR_ne S).trans ((Polynomial.natDegree_sub_le _ _).trans
        (max_le (Polynomial.natDegree_mul_le.trans (by omega))
          (Polynomial.natDegree_mul_le.trans (by omega)))))
  refine ⟨x₁, c, P_H, Q_H, hx₁S, hm₁, by simp only [c, ↓reduceIte]; rfl,
    fun x _ hne ↦ by by_cases hxT : x ∈ T <;> simp [c, hne, hxT, m, G],
    hPH_deg, hQH_deg, hH_ne, fun x hxS ↦ by_contra fun hne ↦ ?_⟩
  have hsum_lt : ∑ y ∈ S, c y < ∑ y ∈ S, min (m y) (analyticOrderNatAt H y) := by
    rw [← Finset.add_sum_erase S c hxS, ← Finset.add_sum_erase S _ hxS]
    exact Nat.add_lt_add_of_lt_of_le (lt_of_le_of_ne (hc_le_min x hxS) (Ne.symm hne))
      (Finset.sum_le_sum fun y hy ↦ hc_le_min y (Finset.mem_of_mem_erase hy))
  omega

private lemma coprime_unfold_step {P Q : Polynomial ℝ} {α β : ℝ}
    (hP : P ≠ 0) (hQ : Q ≠ 0) (hCop : IsCoprime P Q)
    (hNe : ∃ x ∈ Set.Ioo (0 : ℝ) 1, twoTermFun P Q α β x ≠ 0)
    (hMult : P.natDegree + Q.natDegree + 2 <
      ∑ᶠ x ∈ Set.Ioo (0 : ℝ) 1, analyticOrderNatAt (twoTermFun P Q α β) x)
    (hCard : {x ∈ Set.Ioo (0 : ℝ) 1 | twoTermFun P Q α β x = 0}.ncard ≤
      P.natDegree + Q.natDegree + 2) :
    ∃ (P_new Q_new : Polynomial ℝ), P_new.natDegree ≤ P.natDegree ∧ Q_new.natDegree ≤ Q.natDegree ∧
      (∃ x ∈ Set.Ioo (0 : ℝ) 1, twoTermFun P_new Q_new α β x ≠ 0) ∧
      {x ∈ Set.Ioo (0 : ℝ) 1 | twoTermFun P Q α β x = 0}.ncard + 1 ≤
        {x ∈ Set.Ioo (0 : ℝ) 1 | twoTermFun P_new Q_new α β x = 0}.ncard ∧
      P.natDegree + Q.natDegree + 2 <
        ∑ᶠ x ∈ Set.Ioo (0 : ℝ) 1, analyticOrderNatAt (twoTermFun P_new Q_new α β) x := by
  classical
  let G := twoTermFun P Q α β; have hfin := finite_twoTermFun_zero_set hNe
  set S := hfin.toFinset with hS_def
  have hS_card : S.card = {x ∈ Set.Ioo (0 : ℝ) 1 | G x = 0}.ncard :=
    (Set.ncard_eq_toFinset_card _ hfin).symm
  have hS_mem : ∀ x ∈ S, x ∈ Set.Ioo (0 : ℝ) 1 ∧ G x = 0 := fun x hx ↦ hfin.mem_toFinset.mp hx
  obtain ⟨x₁, c, P_H, Q_H, hx₁S, hm₁, hcx₁, hc_other, hPH_deg, hQH_deg, hH_ne, hmin_eq⟩ :=
    exists_unfolding_direction hP hQ hCop hNe hMult (by rwa [hS_card])
  let H := twoTermFun P_H Q_H α β; let m := analyticOrderNatAt G; let e := analyticOrderNatAt H
  have hanaG := analyticOnNhd_twoTermFun P Q α β; have hanaH := analyticOnNhd_twoTermFun P_H Q_H α β
  obtain ⟨sep, hsep_pos, hsep⟩ := exists_min_sep S
  choose gF hF δS hsp using fun x : ℝ ↦ (by
    by_cases hx : x ∈ S
    · have hxI := (hS_mem x hx).1
      obtain ⟨g, hga, hgx, hGev⟩ :=
        exists_local_factor_nhds (hanaG x hxI) (analyticOrderAt_twoTermFun_ne_top hNe hxI)
      obtain ⟨h, hha, hhx, hHev⟩ :=
        exists_local_factor_nhds (hanaH x hxI) (analyticOrderAt_twoTermFun_ne_top hH_ne hxI)
      obtain ⟨δ, hd0, hds, hdI, hprop⟩ := exists_Icc_of_eventually_nhds hxI hsep_pos
        (hGev.and (hHev.and (hga.eventually_continuousAt.and hha.eventually_continuousAt)))
      exact ⟨g, h, δ, fun _ ↦ ⟨hga, hha, hgx, hhx, hd0, hds, hdI, hprop⟩⟩
    · exact ⟨0, 0, 1, fun h ↦ (hx h).elim⟩ :
      ∃ (g h : ℝ → ℝ) (δ : ℝ), x ∈ S → AnalyticAt ℝ g x ∧ AnalyticAt ℝ h x ∧
        g x ≠ 0 ∧ h x ≠ 0 ∧ 0 < δ ∧ δ ≤ sep ∧ Set.Icc (x - δ) (x + δ) ⊆ Set.Ioo (0 : ℝ) 1 ∧
        ∀ y ∈ Set.Icc (x - δ) (x + δ), (G y = (y - x) ^ m x * g y ∧ 0 < g y * g x) ∧
          (H y = (y - x) ^ e x * h y ∧ 0 < h y * h x) ∧ ContinuousAt g y ∧ ContinuousAt h y)
  have hdisj := sep_intervals_disjoint hsep (fun x hx ↦ (hsp x hx).2.2.2.2.1)
    (fun x hx ↦ (hsp x hx).2.2.2.2.2.1)
  obtain ⟨w₀, hw₀, hGw₀⟩ := id hNe
  let σ : ℝ := if 0 < gF x₁ x₁ * hF x₁ x₁ then -1 else 1
  have hσ_sgn : σ * (gF x₁ x₁ * hF x₁ x₁) < 0 := by
    have hne := mul_ne_zero (hsp x₁ hx₁S).2.2.1 (hsp x₁ hx₁S).2.2.2.1
    by_cases hpos : 0 < gF x₁ x₁ * hF x₁ x₁
    · simp only [σ, hpos, ↓reduceIte]; linarith
    · simp only [σ, hpos, ↓reduceIte, one_mul]; exact lt_of_le_of_ne (not_lt.mp hpos) hne
  let A : ℝ → ℝ → ℝ := fun x y ↦ (y - x) ^ (m x - c x) * gF x y
  let B : ℝ → ℝ → ℝ := fun x y ↦ (y - x) ^ (e x - c x) * hF x y
  let ratio : ℝ → ℝ → ℝ := fun x y ↦ |A x y| / (|B x y| + 1) / 2
  let vals : Finset ℝ := insert (|G w₀| / (|H w₀| + 1) / 2)
    (S.image fun x ↦ min (ratio x (x - δS x)) (ratio x (x + δS x)))
  have hvals_ne : vals.Nonempty := ⟨_, Finset.mem_insert_self _ _⟩
  let ε : ℝ := vals.min' hvals_ne
  have hε_pos : 0 < ε := by
    have hrat : ∀ x ∈ S, ∀ y ∈ Set.Icc (x - δS x) (x + δS x), y ≠ x → 0 < ratio x y :=
      fun x hx y hy hyx ↦ half_pos (div_pos (abs_pos.mpr (mul_ne_zero
        (pow_ne_zero _ (sub_ne_zero.mpr hyx)) fun h0 ↦ by
          have := ((hsp x hx).2.2.2.2.2.2.2 y hy).1.2; simp [h0] at this)) (by positivity))
    rcases Finset.mem_insert.mp (Finset.min'_mem vals hvals_ne) with h0 | hm
    · rw [show ε = _ from h0]; exact half_pos (div_pos (abs_pos.mpr hGw₀) (by positivity))
    · rcases Finset.mem_image.mp hm with ⟨x, hx, heq⟩
      have hd := (hsp x hx).2.2.2.2.1; rw [show ε = _ from heq.symm]
      exact lt_min (hrat x hx _ ⟨le_rfl, by linarith⟩ (by linarith))
        (hrat x hx _ ⟨by linarith, le_rfl⟩ (by linarith))
  let t : ℝ := σ * ε
  have ht_abs : |t| = ε := by
    rw [abs_mul, show |σ| = 1 by by_cases hpos : 0 < gF x₁ x₁ * hF x₁ x₁ <;> simp [σ, hpos],
      one_mul, abs_of_pos hε_pos]
  let P_new := P + Polynomial.C t * P_H; let Q_new := Q + Polynomial.C t * Q_H
  let G_new := twoTermFun P_new Q_new α β
  have hGnew_eq : ∀ y : ℝ, G_new y = G y + t * H y := fun y ↦ by
    simp only [G_new, G, H, P_new, Q_new, twoTermFun_def, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C]; ring
  have hdom_aux : ∀ {a b : ℝ}, a ≠ 0 → ε ≤ |a| / (|b| + 1) / 2 → |t * b| < |a| :=
    fun {a b} ha hle ↦ by
      rw [abs_mul, ht_abs]
      have h1 : ε * (|b| + 1) ≤ |a| / 2 := (le_div_iff₀ (by positivity : 0 < |b| + 1)).mp
        (by rw [div_right_comm] at hle; exact hle)
      nlinarith [abs_pos.mpr ha]
  have hNe_new : ∃ z ∈ Set.Ioo (0 : ℝ) 1, G_new z ≠ 0 := ⟨w₀, hw₀, fun h0 ↦ by
    have hmul : |t * H w₀| < |G w₀| :=
      hdom_aux hGw₀ (Finset.min'_le vals _ (Finset.mem_insert_self _ _))
    rw [show G w₀ = -(t * H w₀) by linarith [hGnew_eq w₀], abs_neg] at hmul; linarith⟩
  have hfac : ∀ x ∈ S, ∀ y ∈ Set.Icc (x - δS x) (x + δS x),
      G_new y = (y - x) ^ c x * (A x y + t * B x y) := fun x hx y hy ↦ by
    have hcm : c x ≤ m x := (hmin_eq x hx) ▸ min_le_left _ _
    have hce : c x ≤ e x := (hmin_eq x hx) ▸ min_le_right _ _
    rw [hGnew_eq y, ((hsp x hx).2.2.2.2.2.2.2 y hy).1.1, ((hsp x hx).2.2.2.2.2.2.2 y hy).2.1.1]
    dsimp only [A, B]
    rw [show (y - x) ^ c x * ((y - x) ^ (m x - c x) * gF x y +
        t * ((y - x) ^ (e x - c x) * hF x y)) =
      ((y - x) ^ c x * (y - x) ^ (m x - c x)) * gF x y +
        t * (((y - x) ^ c x * (y - x) ^ (e x - c x)) * hF x y) by ring,
      ← pow_add, ← pow_add, Nat.add_sub_of_le hcm, Nat.add_sub_of_le hce]
  have hdom_end : ∀ x ∈ S, ∀ y ∈ ({x - δS x, x + δS x} : Set ℝ),
      |t * B x y| < |A x y| := fun x hx y hy ↦ by
    have hε_le := Finset.min'_le vals _
      (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨x, hx, rfl⟩))
    have hd := (hsp x hx).2.2.2.2.1
    have hyI : y ∈ Set.Icc (x - δS x) (x + δS x) := by
      rcases hy with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
    refine hdom_aux (mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr
      (by rcases hy with rfl | rfl <;> linarith))) fun h0 ↦ by
      have := ((hsp x hx).2.2.2.2.2.2.2 y hyI).1.2; simp [h0] at this) ?_
    rcases hy with rfl | rfl
    exacts [hε_le.trans (min_le_left _ _), hε_le.trans (min_le_right _ _)]
  have hcont_AB : ∀ x ∈ S, ContinuousOn (fun y ↦ A x y + t * B x y)
      (Set.Icc (x - δS x) (x + δS x)) := fun x hx y hy ↦
    ((((continuousAt_id.sub continuousAt_const).pow _).mul
      ((hsp x hx).2.2.2.2.2.2.2 y hy).2.2.1).add (continuousAt_const.mul
        (((continuousAt_id.sub continuousAt_const).pow _).mul
          ((hsp x hx).2.2.2.2.2.2.2 y hy).2.2.2))).continuousWithinAt
  have hord_x_ge : ∀ x ∈ S, c x ≤ analyticOrderNatAt G_new x := fun x hx ↦ by
    have hxI := (hS_mem x hx).1; have hd := (hsp x hx).2.2.2.2.1
    have hle : (c x : ℕ∞) ≤ analyticOrderAt G_new x :=
      (natCast_le_analyticOrderAt (analyticOnNhd_twoTermFun P_new Q_new α β x hxI)).mpr
        ⟨fun y ↦ A x y + t * B x y,
          (((analyticAt_id.sub analyticAt_const).pow _).mul (hsp x hx).1).add (analyticAt_const.mul
            (((analyticAt_id.sub analyticAt_const).pow _).mul (hsp x hx).2.1)),
          (Filter.eventually_of_mem (Icc_mem_nhds (by linarith : x - δS x < x)
            (by linarith : x < x + δS x)) (hfac x hx)).mono fun _ hy ↦
            by simpa [smul_eq_mul] using hy⟩
    rw [← Nat.cast_analyticOrderNatAt (analyticOrderAt_twoTermFun_ne_top hNe_new hxI)] at hle
    exact_mod_cast hle
  have hscal : ∀ {g u v : ℝ}, (g * u) * (g * v) < 0 → u * v < 0 := fun {g u v} h ↦
    neg_of_mul_neg_right (by convert h using 1; ring : g ^ 2 * (u * v) < 0) (sq_nonneg g)
  have hdom_sgn : ∀ {s a b : ℝ}, s ≠ 0 → 0 < s * a → |b| < |a| → 0 < s * (a + b) :=
    fun {s a b} hs ha hdom ↦ by
      have h : |s * b| < s * a := by
        rw [← abs_of_pos ha, abs_mul, abs_mul]; exact mul_lt_mul_of_pos_left hdom (abs_pos.mpr hs)
      linarith [(abs_lt.mp h).1]
  have hadd_x : ∀ {x : ℝ} (hx : x ∈ S) {U : Finset ℝ},
      (U : Set ℝ) ⊆ Set.Icc (x - δS x) (x + δS x) →
      (∀ z ∈ U, G_new z = 0) → x ∉ U → m x ≤ c x + U.card →
      ∃ T_x : Finset ℝ, (T_x : Set ℝ) ⊆ Set.Icc (x - δS x) (x + δS x) ∧
        (∀ z ∈ T_x, G_new z = 0) ∧ U.card ≤ T_x.card ∧
        m x ≤ ∑ z ∈ T_x, analyticOrderNatAt G_new z := fun {x} hx {U} hUI hU0 hxU hle ↦ by
    have hU_ord : U.card ≤ ∑ z ∈ U, analyticOrderNatAt G_new z := by
      rw [Finset.card_eq_sum_ones]; exact Finset.sum_le_sum fun z hz ↦
        one_le_analyticOrderNatAt_twoTermFun hNe_new ((hsp x hx).2.2.2.2.2.2.1 (hUI hz)) (hU0 z hz)
    by_cases hc0 : c x = 0
    · exact ⟨U, hUI, hU0, le_rfl, by omega⟩
    · have hd := (hsp x hx).2.2.2.2.1
      have hxI : x ∈ Set.Icc (x - δS x) (x + δS x) := ⟨by linarith, by linarith⟩
      have hGx0 : G_new x = 0 := by rw [hfac x hx x hxI, sub_self, zero_pow hc0, zero_mul]
      have := hord_x_ge x hx
      refine ⟨insert x U, by rw [Finset.coe_insert]; exact Set.insert_subset hxI hUI,
        fun z hz ↦ (Finset.mem_insert.mp hz).elim (fun h ↦ h ▸ hGx0) (hU0 z),
        by rw [Finset.card_insert_of_notMem hxU]; omega,
        by rw [Finset.sum_insert hxU]; omega⟩
  have hT_ex : ∀ x : ℝ, ∃ T_x : Finset ℝ, x ∈ S → (T_x : Set ℝ) ⊆ Set.Icc (x - δS x) (x + δS x) ∧
      (∀ z ∈ T_x, G_new z = 0) ∧ (if x = x₁ then 2 else 1) ≤ T_x.card ∧
      m x ≤ ∑ z ∈ T_x, analyticOrderNatAt G_new z := by
    intro x; by_cases hx : x ∈ S
    · have hd := (hsp x hx).2.2.2.2.1; have hgx := (hsp x hx).2.2.1; have hhx := (hsp x hx).2.2.2.1
      have hm_pos : 1 ≤ m x :=
        one_le_analyticOrderNatAt_twoTermFun hNe (hS_mem x hx).1 (hS_mem x hx).2
      have hmin_x : min (m x) (e x) = c x := hmin_eq x hx
      by_cases hx1 : x = x₁
      · subst x; have hm₁' : 2 ≤ m x₁ := hm₁; have hcx₁' : c x₁ = m x₁ - 2 := hcx₁
        have he_eq : e x₁ = c x₁ := by rcases min_cases (m x₁) (e x₁) with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
        have hmc : m x₁ - c x₁ = 2 := by omega
        have hec : e x₁ - c x₁ = 0 := by omega
        have hmid : gF x₁ x₁ * (A x₁ x₁ + t * B x₁ x₁) < 0 := by
          simp only [A, B, hmc, hec, sub_self, zero_pow (by norm_num : 2 ≠ 0), pow_zero, zero_mul,
            one_mul, zero_add]
          rw [show gF x₁ x₁ * (t * hF x₁ x₁) = ε * (σ * (gF x₁ x₁ * hF x₁ x₁)) by dsimp [t]; ring]
          exact mul_neg_of_pos_of_neg hε_pos hσ_sgn
        have hEnd : ∀ y ∈ ({x₁ - δS x₁, x₁ + δS x₁} : Set ℝ),
            0 < gF x₁ x₁ * (A x₁ y + t * B x₁ y) := fun y hy ↦ by
          have hyI : y ∈ Set.Icc (x₁ - δS x₁) (x₁ + δS x₁) := by
            rcases hy with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
          refine hdom_sgn hgx ?_ (hdom_end x₁ hx y hy)
          simp only [A, hmc]
          rw [show gF x₁ x₁ * ((y - x₁) ^ 2 * gF x₁ y) = (y - x₁) ^ 2 * (gF x₁ y * gF x₁ x₁) by
            ring]
          exact mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr
            (by rcases hy with rfl | rfl <;> linarith))) ((hsp x₁ hx).2.2.2.2.2.2.2 y hyI).1.2
        obtain ⟨yL, hyL_I, hyL0⟩ := exists_root_in_Icc_of_mul_neg (by linarith : x₁ - δS x₁ < x₁)
          ((hcont_AB x₁ hx).mono fun y hy ↦ ⟨hy.1, by linarith [hy.2]⟩)
          (hscal (mul_neg_of_pos_of_neg (hEnd _ (Or.inl rfl)) hmid))
        obtain ⟨yR, hyR_I, hyR0⟩ := exists_root_in_Icc_of_mul_neg (by linarith : x₁ < x₁ + δS x₁)
          ((hcont_AB x₁ hx).mono fun y hy ↦ ⟨by linarith [hy.1], hy.2⟩)
          (hscal (mul_neg_of_neg_of_pos hmid (hEnd _ (Or.inr rfl))))
        have hyL_ne : yL ≠ x₁ := fun h0 ↦ by subst yL; simp [hyL0] at hmid
        have hyR_ne : yR ≠ x₁ := fun h0 ↦ by subst yR; simp [hyR0] at hmid
        have hyLR_ne : yL ≠ yR := fun h0 ↦ hyL_ne (le_antisymm hyL_I.2 (h0 ▸ hyR_I.1))
        obtain ⟨Tx, h1, h2, h3, h4⟩ := hadd_x hx (U := {yL, yR})
          (by simp only [Finset.coe_insert, Finset.coe_singleton, Set.insert_subset_iff,
                Set.singleton_subset_iff]
              exact ⟨⟨hyL_I.1, by linarith [hyL_I.2]⟩, ⟨by linarith [hyR_I.1], hyR_I.2⟩⟩)
          (fun z hz ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with h | h
            · rw [h, hfac x₁ hx yL ⟨hyL_I.1, by linarith [hyL_I.2]⟩, hyL0, mul_zero]
            · rw [h, hfac x₁ hx yR ⟨by linarith [hyR_I.1], hyR_I.2⟩, hyR0, mul_zero])
          (by simp [hyL_ne.symm, hyR_ne.symm]) (by rw [Finset.card_pair hyLR_ne]; omega)
        exact ⟨Tx, fun _ ↦ ⟨h1, h2, by rw [Finset.card_pair hyLR_ne] at h3; simpa using h3, h4⟩⟩
      · rcases hc_other x hx hx1 with hcm1 | hcm0
        · change c x = m x - 1 at hcm1
          have he_eq : e x = c x := by rcases min_cases (m x) (e x) with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
          have hmc : m x - c x = 1 := by omega
          have hec : e x - c x = 0 := by omega
          have hL_neg : gF x x * (A x (x - δS x) + t * B x (x - δS x)) < 0 := by
            have := hdom_sgn (neg_ne_zero.mpr hgx) (by
              simp only [A, hmc, pow_one]
              rw [show -gF x x * ((x - δS x - x) * gF x (x - δS x)) =
                δS x * (gF x (x - δS x) * gF x x) by ring]
              exact mul_pos hd ((hsp x hx).2.2.2.2.2.2.2 _ ⟨le_rfl, by linarith⟩).1.2)
              (hdom_end x hx (x - δS x) (Or.inl rfl))
            linarith
          have hR_pos : 0 < gF x x * (A x (x + δS x) + t * B x (x + δS x)) :=
            hdom_sgn hgx (by
              simp only [A, hmc, pow_one]
              rw [show gF x x * ((x + δS x - x) * gF x (x + δS x)) =
                δS x * (gF x (x + δS x) * gF x x) by ring]
              exact mul_pos hd ((hsp x hx).2.2.2.2.2.2.2 _ ⟨by linarith, le_rfl⟩).1.2)
              (hdom_end x hx (x + δS x) (Or.inr rfl))
          obtain ⟨y₀, hy₀_I, hy₀0⟩ := exists_root_in_Icc_of_mul_neg
            (by linarith : x - δS x < x + δS x) (hcont_AB x hx)
            (hscal (mul_neg_of_neg_of_pos hL_neg hR_pos))
          have hy₀_ne : y₀ ≠ x := fun h0 ↦ by
            subst y₀
            simp only [A, B, hmc, hec, pow_one, pow_zero, sub_self, zero_mul, one_mul, zero_add]
              at hy₀0
            exact mul_ne_zero (abs_pos.mp (ht_abs.symm ▸ hε_pos)) hhx hy₀0
          obtain ⟨Tx, h1, h2, h3, h4⟩ := hadd_x hx (U := {y₀}) (by simp [hy₀_I])
            (fun z hz ↦ by rw [Finset.mem_singleton.mp hz, hfac x hx y₀ hy₀_I, hy₀0, mul_zero])
            (by simp [hy₀_ne.symm]) (by simp; omega)
          exact ⟨Tx, fun _ ↦ ⟨h1, h2, by simpa [hx1] using h3, h4⟩⟩
        · change c x = m x at hcm0
          have hxI : x ∈ Set.Icc (x - δS x) (x + δS x) := ⟨by linarith, by linarith⟩
          have hGx0 : G_new x = 0 := by
            rw [hfac x hx x hxI, sub_self, zero_pow (by omega : c x ≠ 0), zero_mul]
          have := hord_x_ge x hx
          exact ⟨{x}, fun _ ↦ ⟨by simp [hxI], by simp [hGx0], by simp [hx1], by simp; omega⟩⟩
    · exact ⟨∅, fun h ↦ (hx h).elim⟩
  choose T hT_sp using hT_ex
  have hT_disj : (S : Set ℝ).PairwiseDisjoint T := fun x hx y hy hxy ↦
    Finset.disjoint_left.mpr fun z hzx hzy ↦
      Set.disjoint_left.mp (hdisj x hx y hy hxy) ((hT_sp x hx).1 hzx) ((hT_sp y hy).1 hzy)
  let AllT := S.biUnion T
  have hAllT_zero : (AllT : Set ℝ) ⊆ {z ∈ Set.Ioo (0 : ℝ) 1 | G_new z = 0} := fun z hz ↦ by
    rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hz) with ⟨x, hx, hzx⟩
    exact ⟨(hsp x hx).2.2.2.2.2.2.1 ((hT_sp x hx).1 hzx), (hT_sp x hx).2.1 z hzx⟩
  have hcard_AllT : S.card + 1 ≤ AllT.card := by
    have h1 := (hT_sp x₁ hx₁S).2.2.1; simp only [↓reduceIte] at h1
    have hrest : (S.erase x₁).card ≤ ∑ x ∈ S.erase x₁, (T x).card := by
      rw [Finset.card_eq_sum_ones]; exact Finset.sum_le_sum fun x hx ↦ by
        have := (hT_sp x (Finset.mem_of_mem_erase hx)).2.2.1
        simp only [Finset.ne_of_mem_erase hx, ↓reduceIte] at this; exact this
    have hbi : AllT.card = (T x₁).card + ∑ x ∈ S.erase x₁, (T x).card := by
      rw [Finset.card_biUnion hT_disj, Finset.add_sum_erase S (fun x ↦ (T x).card) hx₁S]
    have her : (S.erase x₁).card + 1 = S.card := Finset.card_erase_add_one hx₁S; omega
  refine ⟨P_new, Q_new, (Polynomial.natDegree_add_le _ _).trans (max_le le_rfl
      ((Polynomial.natDegree_C_mul_le t P_H).trans hPH_deg)),
    (Polynomial.natDegree_add_le _ _).trans (max_le le_rfl
      ((Polynomial.natDegree_C_mul_le t Q_H).trans hQH_deg)),
    hNe_new, ?_, ?_⟩
  · change {x ∈ Set.Ioo (0 : ℝ) 1 | G x = 0}.ncard + 1 ≤
      {x ∈ Set.Ioo (0 : ℝ) 1 | G_new x = 0}.ncard
    rw [← hS_card]
    have hle := Set.ncard_le_ncard hAllT_zero (finite_twoTermFun_zero_set hNe_new)
    rw [Set.ncard_coe_finset] at hle; omega
  · rw [finsum_twoTermFun_eq_sum hNe, ← hS_def] at hMult
    have hsum_le : ∑ x ∈ S, m x ≤ ∑ z ∈ AllT, analyticOrderNatAt G_new z := by
      rw [Finset.sum_biUnion hT_disj]; exact Finset.sum_le_sum fun x hx ↦ (hT_sp x hx).2.2.2
    exact lt_of_lt_of_le hMult
      (hsum_le.trans (sum_le_finsum_twoTermFun hNe_new fun z hz ↦ (hAllT_zero hz).1))

/-- **Standalone multiplicity unfolding on $]0, 1[$**: if a non-identically-zero two-term function
$x^\alpha (1 - x)^\beta P(x) - Q(x)$ has analytic vanishing orders in $]0, 1[$ summing to strictly
more than $\deg P + \deg Q + 2$, then there exist nonzero real polynomials $P', Q'$ with
$\deg P' \le \deg P$ and $\deg Q' \le \deg Q$ whose two-term function is non-identically-zero and
has at least $\deg P' + \deg Q' + 3$ distinct roots in $]0, 1[$. -/
theorem exists_distinct_roots_of_multiplicitySum_gt (P Q : Polynomial ℝ) (α β : ℝ)
    (hNeZero : ∃ x ∈ Set.Ioo (0 : ℝ) 1, twoTermFun P Q α β x ≠ 0)
    (hMult : P.natDegree + Q.natDegree + 2 <
      ∑ᶠ x ∈ Set.Ioo (0 : ℝ) 1, analyticOrderNatAt (twoTermFun P Q α β) x) :
    ∃ (P' Q' : Polynomial ℝ), P' ≠ 0 ∧ Q' ≠ 0 ∧
      P'.natDegree ≤ P.natDegree ∧ Q'.natDegree ≤ Q.natDegree ∧
      (∃ x ∈ Set.Ioo (0 : ℝ) 1, twoTermFun P' Q' α β x ≠ 0) ∧
      P'.natDegree + Q'.natDegree + 3 ≤
        {x ∈ Set.Ioo (0 : ℝ) 1 | twoTermFun P' Q' α β x = 0}.ncard := by
  let Goal (P Q : Polynomial ℝ) : Prop :=
    ∃ (P' Q' : Polynomial ℝ), P' ≠ 0 ∧ Q' ≠ 0 ∧
      P'.natDegree ≤ P.natDegree ∧ Q'.natDegree ≤ Q.natDegree ∧
      (∃ x ∈ Set.Ioo (0 : ℝ) 1, twoTermFun P' Q' α β x ≠ 0) ∧
      P'.natDegree + Q'.natDegree + 3 ≤
        {x ∈ Set.Ioo (0 : ℝ) 1 | twoTermFun P' Q' α β x = 0}.ncard
  have hmono : ∀ {P₁ Q₁ P₂ Q₂ : Polynomial ℝ}, P₁.natDegree ≤ P₂.natDegree →
      Q₁.natDegree ≤ Q₂.natDegree → Goal P₁ Q₁ → Goal P₂ Q₂ := fun h1 h2 ⟨P', Q', h⟩ ↦
    ⟨P', Q', h.1, h.2.1, h.2.2.1.trans h1, h.2.2.2.1.trans h2, h.2.2.2.2⟩
  suffices hmain : ∀ N : ℕ, ∀ (P Q : Polynomial ℝ), P.natDegree + Q.natDegree = N →
      (∃ x ∈ Set.Ioo (0 : ℝ) 1, twoTermFun P Q α β x ≠ 0) →
      P.natDegree + Q.natDegree + 2 <
        ∑ᶠ x ∈ Set.Ioo (0 : ℝ) 1, analyticOrderNatAt (twoTermFun P Q α β) x → Goal P Q from
    hmain (P.natDegree + Q.natDegree) P Q rfl hNeZero hMult
  intro N; induction N using Nat.strong_induction_on with
  | ind N ihN =>
    have hcop_ind : ∀ rem : ℕ, ∀ (P Q : Polynomial ℝ), P.natDegree + Q.natDegree = N →
        P ≠ 0 → Q ≠ 0 → IsCoprime P Q →
        (∃ x ∈ Set.Ioo (0 : ℝ) 1, twoTermFun P Q α β x ≠ 0) →
        P.natDegree + Q.natDegree + 2 <
          ∑ᶠ x ∈ Set.Ioo (0 : ℝ) 1, analyticOrderNatAt (twoTermFun P Q α β) x →
        N + 3 - {x ∈ Set.Ioo (0 : ℝ) 1 | twoTermFun P Q α β x = 0}.ncard ≤ rem → Goal P Q := by
      intro rem; induction rem with
      | zero =>
        intro P Q hN hP hQ _ hNe _ hrem; exact ⟨P, Q, hP, hQ, le_rfl, le_rfl, hNe, by omega⟩
      | succ rem ih_rem =>
        intro P Q hN hP hQ hCop hNe hMult hrem
        by_cases hdone : P.natDegree + Q.natDegree + 3 ≤
            {x ∈ Set.Ioo (0 : ℝ) 1 | twoTermFun P Q α β x = 0}.ncard
        · exact ⟨P, Q, hP, hQ, le_rfl, le_rfl, hNe, hdone⟩
        · obtain ⟨P_new, Q_new, hPn, hQn, hNe_new, hnc_new, hMult_new⟩ :=
            coprime_unfold_step hP hQ hCop hNe hMult (by omega)
          have hMult_new' : P_new.natDegree + Q_new.natDegree + 2 <
              ∑ᶠ x ∈ Set.Ioo (0 : ℝ) 1, analyticOrderNatAt (twoTermFun P_new Q_new α β) x := by
            omega
          by_cases hdrop : P_new.natDegree + Q_new.natDegree < N
          · exact hmono hPn hQn (ihN _ hdrop P_new Q_new rfl hNe_new hMult_new')
          · obtain ⟨D₀, P₁, Q₁, _, _, _, _, hdegP, hdegQ, hCop0, hNe₁, hMult₁⟩ :=
              gcd_reduce_twoTermFun hNe_new hMult_new'
            by_cases hD0 : D₀.natDegree = 0
            · obtain ⟨hP_new, hQ_new⟩ :=
                ne_zero_and_ne_zero_of_multiplicitySum_gt hNe_new hMult_new'
              exact hmono hPn hQn (ih_rem P_new Q_new (by omega) hP_new hQ_new (hCop0 hD0)
                hNe_new hMult_new' (by omega))
            · exact hmono (by omega) (by omega)
                (ihN _ (by omega : P₁.natDegree + Q₁.natDegree < N) P₁ Q₁ rfl hNe₁ hMult₁)
    intro P Q hN hNe hMult
    obtain ⟨hP, hQ⟩ := ne_zero_and_ne_zero_of_multiplicitySum_gt hNe hMult
    obtain ⟨D₀, P₁, Q₁, _, _, _, _, hdegP, hdegQ, hCop0, hNe₁, hMult₁⟩ :=
      gcd_reduce_twoTermFun hNe hMult
    by_cases hD0 : D₀.natDegree = 0
    · exact hcop_ind (N + 3) P Q hN hP hQ (hCop0 hD0) hNe hMult (by omega)
    · exact hmono (by omega) (by omega)
        (ihN _ (by omega : P₁.natDegree + Q₁.natDegree < N) P₁ Q₁ rfl hNe₁ hMult₁)

end Papers.arxiv_2409_01651
