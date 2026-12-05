module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Alves, "On a version of the Problem B
   of Mahler involving derivatives", arXiv:2401.01907, https://arxiv.org/abs/2401.01907, DOI:
   https://doi.org/10.46298/cm.12784. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_01907.AnalyticTools
public import Papers.arxiv_2401_01907.PolyAlgebra
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Rat.Cast.CharZero
import TauCeti.Analysis.Analytic.IsolatedZeros

/-!
# Inductive Construction of Approximating Polynomials

This module formalizes Section 2 of Diego Alves, *"On a version of the problem B of Mahler
involving derivatives"* (`arXiv:2401.01907`): given a linear coefficient `c₁ : ℚ` and a binary
choice sequence `s : ℕ → Bool`, we inductively construct sequences of polynomials `f_n`,
multipliers `P_n`, radii `r_n ∈ (n, n + 1)`, and perturbations `ε_n` satisfying conditions
`(i)`–`(v)` together with Rouché preimage preservation on `Metric.ball 0 r_{n+1}`, stabilized
surjectivity preimages over `algebraicComplex`, and prefix branching at distinct `s, s' : ℕ → Bool`.

Taking `c₁ = 0` yields Alves's starting polynomial `f₁(z) = z²`, while taking `c₁ = -1` yields
Stäckel's starting polynomial `f₁(z) = -z + z²` with nonvanishing derivative at the origin.

## Main declarations

* `Papers.arxiv_2401_01907.seqPoly`: the `n`-th approximating polynomial `f_n ∈ 𝔸[X]`.
* `Papers.arxiv_2401_01907.seqMultPoly`: the `n`-th multiplier polynomial `P_n ∈ 𝔸[X]`.
* `Papers.arxiv_2401_01907.seqRadius`: the `n`-th avoidance radius `r_n ∈ (n, n + 1)`.
* `Papers.arxiv_2401_01907.seqEps`: the `n`-th perturbation scalar `ε_n ∈ 𝔸`.
* `Papers.arxiv_2401_01907.seqTerm`: the `n`-th series summand `ε_n z^{n+1} P_n(z)`.
* `Papers.arxiv_2401_01907.seqPoly_preimage_ball_succ_eq`: Rouché preimage invariance on
  `Metric.ball 0 (seqRadius c₁ s (n + 1))`.
* `Papers.arxiv_2401_01907.seqPoly_preimage_ball_eq_of_le`: stabilized preimages on
  `Metric.ball 0 (seqRadius c₁ s t)` for `n ≥ max t (max i j)`.
* `Papers.arxiv_2401_01907.exists_root_seqPoly_stabilized`: algebraic preimage for every
  `algEnum i` and derivative order `j` stabilizing across all later `seqPoly`.
* `Papers.arxiv_2401_01907.exists_seqPoly_coeff_ne_of_ne`: distinct binary sequences produce
  distinct Taylor coefficients at their first index of disagreement.
-/

public section

namespace Papers.arxiv_2401_01907

open Complex Metric Polynomial Set

/-! ### Formal Derivative Linearity and Root Multiplicity Helpers -/

private lemma derivative_iterate_add {R : Type*} [CommRing R] (P Q : R[X]) (j : ℕ) :
    derivative^[j] (P + Q) = derivative^[j] P + derivative^[j] Q := by
  induction j with
  | zero => simp
  | succ j ih => simp only [Function.iterate_succ_apply', ih, derivative_add]

private lemma derivative_iterate_C_mul {R : Type*} [CommRing R] (a : R) (P : R[X]) (j : ℕ) :
    derivative^[j] (C a * P) = C a * derivative^[j] P := by
  induction j with
  | zero => simp
  | succ j ih => simp only [Function.iterate_succ_apply', ih, derivative_C_mul]

private lemma rootMultiplicity_le_of_coeff_ne_zero {P : ℂ[X]} {k : ℕ}
    (hk : P.coeff k ≠ 0) : P.rootMultiplicity 0 ≤ k := by
  by_contra hlt
  push Not at hlt
  have hdvd : (X - C (0 : ℂ)) ^ (k + 1) ∣ P :=
    (pow_dvd_pow _ (Nat.succ_le_of_lt hlt)).trans (Polynomial.pow_rootMultiplicity_dvd P 0)
  rw [map_zero, sub_zero] at hdvd
  exact hk ((Polynomial.X_pow_dvd_iff.mp hdvd) k (Nat.lt_succ_self k))

private lemma deriv_iterate_eval_zero {P : ℂ[X]} (j : ℕ) :
    (derivative^[j] P).eval 0 = (j.factorial : ℂ) * P.coeff j := by
  have h := Polynomial.iteratedDeriv_eval_zero P j
  rw [Polynomial.iteratedDeriv] at h
  exact h

private lemma seqPoly_sub_C_natDegree_le {f : ℂ[X]} {j : ℕ} (hdeg : j < f.natDegree) (a : ℂ) :
    (derivative^[j] f - C a).natDegree ≤ f.natDegree := by
  have h1 : 1 ≤ (derivative^[j] f).natDegree := by
    rw [natDegree_derivative_iterate_eq]
    omega
  rw [Polynomial.natDegree_sub_C, natDegree_derivative_iterate_eq]
  omega

private lemma pow_dvd_nextMultiplierPoly_of_algEnum_dvd {f P : ℂ[X]} {n i e : ℕ}
    (hdvd : (X - C (algEnum i)) ^ e ∣ P) (hi : i ∈ Finset.Icc 2 (3 * n + 1)) :
    (X - C (algEnum i)) ^ (e + 1) ∣ nextMultiplierPoly f P n := by
  rw [nextMultiplierPoly_eq, pow_succ]
  exact dvd_mul_of_dvd_left (mul_dvd_mul hdvd (Finset.dvd_prod_of_mem _ hi)) _

/-! ### Private Inductive Step Record and Parameters -/

private structure StepRecord (c₁ : ℚ) (n : ℕ) where
  f : ℂ[X]
  P : ℂ[X]
  r : ℝ
  eps : ℂ
  f_realAlg : IsRealAlgPoly f
  P_realAlg : IsRealAlgPoly P
  P_eval_zero : P.eval 0 ≠ 0
  deg_ge : n + 1 ≤ f.natDegree
  coeff_zero : f.coeff 0 = 0
  coeff_one : f.coeff 1 = (c₁ : ℂ)
  coeffs_rat_nz : ∀ k ∈ Finset.Icc 2 (n + 1),
    f.coeff k ∈ Set.range ((↑) : ℚ → ℂ) ∧ f.coeff k ≠ 0
  eps_realAlg : eps ∈ realAlgebraic
  eps_bound : 2 ≤ n → 0 < ‖eps‖ ∧ ‖eps‖ < 1 / (P.l1Norm * (n : ℝ) ^ (n + 1 + P.natDegree))
  r_gt : 2 ≤ n → (n : ℝ) < r
  r_lt : 2 ≤ n → r < (n + 1 : ℝ)

private noncomputable def initRecord (c₁ : ℚ) : StepRecord c₁ 1 where
  f := C (c₁ : ℂ) * X + X ^ 2
  P := 1
  r := 3 / 2
  eps := 0
  f_realAlg := isRealAlgPoly_add
    (isRealAlgPoly_mul (isRealAlgPoly_C_of_mem (ratCast_mem_realAlgebraic c₁)) isRealAlgPoly_X)
    (isRealAlgPoly_pow isRealAlgPoly_X 2)
  P_realAlg := isRealAlgPoly_one
  P_eval_zero := by simp
  deg_ge := by
    refine Polynomial.le_natDegree_of_ne_zero ?_
    simp [coeff_X_pow]
  coeff_zero := by simp [coeff_X_pow]
  coeff_one := by simp [coeff_X_pow]
  coeffs_rat_nz := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hk2 : k = 2 := by omega
    subst hk2
    refine ⟨⟨1, by simp [coeff_X_pow]⟩, ?_⟩
    simp [coeff_X_pow]
  eps_realAlg := zero_mem_realAlgebraic
  eps_bound := fun h ↦ absurd h (by omega)
  r_gt := fun h ↦ absurd h (by omega)
  r_lt := fun h ↦ absurd h (by omega)

private structure NextChoice (c₁ : ℚ) (n : ℕ) (st : StepRecord c₁ n) where
  P' : ℂ[X]
  r' : ℝ
  m : ℕ → ℕ → ℝ
  M : ℕ → ℝ
  qFalse : ℚ
  qTrue : ℚ
  P'_realAlg : IsRealAlgPoly P'
  P'_eval0 : P'.eval 0 ≠ 0
  P'_ne0 : P' ≠ 0
  P'_eq : P' = nextMultiplierPoly st.f st.P n
  r'_gt : (n + 1 : ℝ) < r'
  r'_lt : r' < (n + 2 : ℝ)
  r'_avoid : ∀ y ∈ preimageFinset st.f n, y ∉ sphere (0 : ℂ) r'
  m_pos : ∀ j ∈ Finset.Icc 0 n, ∀ i ∈ Finset.Icc 1 (3 * n + 1), 0 < m j i
  m_le : ∀ j ∈ Finset.Icc 0 n, ∀ i ∈ Finset.Icc 1 (3 * n + 1),
    ∀ z ∈ sphere (0 : ℂ) r', m j i ≤ ‖(derivative^[j] st.f - C (algEnum i)).eval z‖
  M_pos : ∀ k ∈ Finset.Icc 0 n, 0 < M k
  M_ge : ∀ k ∈ Finset.Icc 0 n,
    ∀ z ∈ sphere (0 : ℂ) r', ‖(derivative^[k] (X ^ (n + 2) * P')).eval z‖ ≤ M k
  qFalse_ne : qFalse ≠ 0
  qTrue_ne : qTrue ≠ 0
  q_ne : qFalse ≠ qTrue
  qFalse_pos : 0 < |(st.f.coeff (n + 2)).re - (qFalse : ℝ)|
  qFalse_lt_gamma : |(st.f.coeff (n + 2)).re - (qFalse : ℝ)| / ‖P'.eval 0‖ <
    1 / (P'.l1Norm * ((n + 1 : ℕ) : ℝ) ^ (n + 2 + P'.natDegree))
  qFalse_lt_lambda : ∀ j ∈ Finset.Icc 0 n, ∀ i ∈ Finset.Icc 1 (3 * n + 1),
    |(st.f.coeff (n + 2)).re - (qFalse : ℝ)| / ‖P'.eval 0‖ < m j i / M j
  qTrue_pos : 0 < |(st.f.coeff (n + 2)).re - (qTrue : ℝ)|
  qTrue_lt_gamma : |(st.f.coeff (n + 2)).re - (qTrue : ℝ)| / ‖P'.eval 0‖ <
    1 / (P'.l1Norm * ((n + 1 : ℕ) : ℝ) ^ (n + 2 + P'.natDegree))
  qTrue_lt_lambda : ∀ j ∈ Finset.Icc 0 n, ∀ i ∈ Finset.Icc 1 (3 * n + 1),
    |(st.f.coeff (n + 2)).re - (qTrue : ℝ)| / ‖P'.eval 0‖ < m j i / M j

private noncomputable def chooseNext {c₁ : ℚ} {n : ℕ} (hn : 1 ≤ n)
    (st : StepRecord c₁ n) : NextChoice c₁ n st := by
  classical
  let P' : ℂ[X] := nextMultiplierPoly st.f st.P n
  have hn_deg : n < st.f.natDegree := lt_of_lt_of_le (Nat.lt_succ_self n) st.deg_ge
  have hP'_realAlg : IsRealAlgPoly P' :=
    nextMultiplierPoly_isRealAlgPoly hn hn_deg st.f_realAlg st.P_realAlg
  have hP'_eval0 : P'.eval 0 ≠ 0 := nextMultiplierPoly_eval_zero_ne_zero st.f n st.P_eval_zero
  have hP'_ne0 : P' ≠ 0 := nextMultiplierPoly_ne_zero st.f n st.P_eval_zero
  have hr_ex := exists_radius_avoiding_finset (preimageFinset st.f n) n
  let r' : ℝ := hr_ex.choose
  have hr'_spec := hr_ex.choose_spec
  have hr'_gt : (n + 1 : ℝ) < r' := hr'_spec.1
  have hr'_lt : r' < (n + 2 : ℝ) := hr'_spec.2.1
  have hr'_avoid : ∀ y ∈ preimageFinset st.f n, y ∉ sphere (0 : ℂ) r' := hr'_spec.2.2
  have hm_ex : ∀ j ∈ Finset.Icc 0 n, ∀ i ∈ Finset.Icc 1 (3 * n + 1),
      ∃ m > (0 : ℝ), ∀ z ∈ sphere (0 : ℂ) r',
        m ≤ ‖(derivative^[j] st.f - C (algEnum i)).eval z‖ := by
    intro j hj i hi
    refine exists_pos_min_sphere_of_poly_ne_zero r' fun z hz h0 ↦ ?_
    rw [eval_sub, eval_C, sub_eq_zero] at h0
    have hy : z ∈ preimageFinset st.f n :=
      (mem_preimageFinset_iff hn_deg).mpr ⟨j, hj, i, hi, h0⟩
    exact hr'_avoid z hy hz
  let m : ℕ → ℕ → ℝ := fun j i ↦
    if h : j ∈ Finset.Icc 0 n ∧ i ∈ Finset.Icc 1 (3 * n + 1) then
      (hm_ex j h.1 i h.2).choose
    else 1
  have hm_pos : ∀ j ∈ Finset.Icc 0 n, ∀ i ∈ Finset.Icc 1 (3 * n + 1), 0 < m j i := by
    intro j hj i hi
    dsimp only [m]
    split_ifs with h
    · exact (hm_ex j hj i hi).choose_spec.1
    · exact absurd ⟨hj, hi⟩ h
  have hm_le : ∀ j ∈ Finset.Icc 0 n, ∀ i ∈ Finset.Icc 1 (3 * n + 1),
      ∀ z ∈ sphere (0 : ℂ) r', m j i ≤ ‖(derivative^[j] st.f - C (algEnum i)).eval z‖ := by
    intro j hj i hi
    dsimp only [m]
    split_ifs with h
    · exact (hm_ex j hj i hi).choose_spec.2
    · exact absurd ⟨hj, hi⟩ h
  let M : ℕ → ℝ := fun k ↦
    (exists_pos_bound_sphere_poly (derivative^[k] (X ^ (n + 2) * P')) r').choose
  have hM_pos : ∀ k : ℕ, 0 < M k := fun k ↦
    (exists_pos_bound_sphere_poly (derivative^[k] (X ^ (n + 2) * P')) r').choose_spec.1
  have hM_ge : ∀ k : ℕ, ∀ z ∈ sphere (0 : ℂ) r',
      ‖(derivative^[k] (X ^ (n + 2) * P')).eval z‖ ≤ M k := fun k ↦
    (exists_pos_bound_sphere_poly (derivative^[k] (X ^ (n + 2) * P')) r').choose_spec.2
  let γ : ℝ := 1 / (P'.l1Norm * ((n + 1 : ℕ) : ℝ) ^ (n + 2 + P'.natDegree))
  have hγ_pos : 0 < γ := by
    have hl1 : 0 < P'.l1Norm := l1Norm_pos_of_ne_zero hP'_ne0
    have hpow : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ (n + 2 + P'.natDegree) := by positivity
    exact one_div_pos.mpr (mul_pos hl1 hpow)
  let S : Finset (ℕ × ℕ) := Finset.Icc 0 n ×ˢ Finset.Icc 1 (3 * n + 1)
  have hS_ne : S.Nonempty := ⟨(0, 1), Finset.mem_product.mpr
    ⟨Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le n⟩,
      Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩⟩
  let lamMin : ℝ := S.inf' hS_ne fun p ↦ m p.1 p.2 / M p.1
  have hlam_pos : 0 < lamMin := by
    rw [Finset.lt_inf'_iff]
    intro p hp
    rw [Finset.mem_product] at hp
    exact div_pos (hm_pos p.1 hp.1 p.2 hp.2) (hM_pos p.1)
  let δ : ℝ := ‖P'.eval 0‖ * min γ lamMin
  have hP'_norm_pos : 0 < ‖P'.eval 0‖ := norm_pos_iff.mpr hP'_eval0
  have hδ_pos : 0 < δ := mul_pos hP'_norm_pos (lt_min hγ_pos hlam_pos)
  have hq := exists_two_rat_ne_zero_abs_sub_lt (st.f.coeff (n + 2)).re hδ_pos
  let qF : ℚ := hq.choose
  let qT : ℚ := hq.choose_spec.choose
  have hq_spec := hq.choose_spec.choose_spec
  have hlt_bound : ∀ q : ℚ, |(st.f.coeff (n + 2)).re - (q : ℝ)| < δ →
      |(st.f.coeff (n + 2)).re - (q : ℝ)| / ‖P'.eval 0‖ < γ ∧
      ∀ j ∈ Finset.Icc 0 n, ∀ i ∈ Finset.Icc 1 (3 * n + 1),
        |(st.f.coeff (n + 2)).re - (q : ℝ)| / ‖P'.eval 0‖ < m j i / M j := by
    intro q hqlt
    have hdiv : |(st.f.coeff (n + 2)).re - (q : ℝ)| / ‖P'.eval 0‖ < min γ lamMin := by
      rw [div_lt_iff₀ hP'_norm_pos, mul_comm]
      exact hqlt
    refine ⟨lt_of_lt_of_le hdiv (min_le_left _ _), fun j hj i hi ↦ ?_⟩
    have hle_inf : lamMin ≤ m j i / M j :=
      Finset.inf'_le (fun p : ℕ × ℕ ↦ m p.1 p.2 / M p.1)
        (show (j, i) ∈ S from Finset.mem_product.mpr ⟨hj, hi⟩)
    exact lt_of_lt_of_le (lt_of_lt_of_le hdiv (min_le_right _ _)) hle_inf
  have hqF_b := hlt_bound qF hq_spec.2.2.2.2.1
  have hqT_b := hlt_bound qT hq_spec.2.2.2.2.2.2
  exact {
    P' := P'
    r' := r'
    m := m
    M := M
    qFalse := qF
    qTrue := qT
    P'_realAlg := hP'_realAlg
    P'_eval0 := hP'_eval0
    P'_ne0 := hP'_ne0
    P'_eq := rfl
    r'_gt := hr'_gt
    r'_lt := hr'_lt
    r'_avoid := hr'_avoid
    m_pos := hm_pos
    m_le := hm_le
    M_pos := fun k _ ↦ hM_pos k
    M_ge := fun k _ ↦ hM_ge k
    qFalse_ne := hq_spec.1
    qTrue_ne := hq_spec.2.1
    q_ne := hq_spec.2.2.1
    qFalse_pos := hq_spec.2.2.2.1
    qFalse_lt_gamma := hqF_b.1
    qFalse_lt_lambda := hqF_b.2
    qTrue_pos := hq_spec.2.2.2.2.2.1
    qTrue_lt_gamma := hqT_b.1
    qTrue_lt_lambda := hqT_b.2
  }

private noncomputable def stepChoiceEps {c₁ : ℚ} {n : ℕ} {st : StepRecord c₁ n}
    (ch : NextChoice c₁ n st) (b : Bool) : ℂ :=
  (((if b then ch.qTrue else ch.qFalse : ℚ) : ℂ) - st.f.coeff (n + 2)) / ch.P'.eval 0

private lemma norm_stepChoiceEps_lt_lambda {c₁ : ℚ} {n : ℕ} {st : StepRecord c₁ n}
    (ch : NextChoice c₁ n st) (b : Bool) {j : ℕ} (hj : j ∈ Finset.Icc 0 n)
    {i : ℕ} (hi : i ∈ Finset.Icc 1 (3 * n + 1)) :
    ‖stepChoiceEps ch b‖ < ch.m j i / ch.M j := by
  let q : ℚ := if b then ch.qTrue else ch.qFalse
  have hc_real : st.f.coeff (n + 2) ∈ realAlgebraic :=
    isRealAlgPoly_coeff_mem_realAlgebraic st.f_realAlg (n + 2)
  have hc_im : (st.f.coeff (n + 2)).im = 0 := (mem_realAlgebraic_iff.mp hc_real).2
  have hc_eq : st.f.coeff (n + 2) = ((st.f.coeff (n + 2)).re : ℂ) :=
    Complex.ext rfl (by simp [hc_im])
  have hnorm_diff : ‖(q : ℂ) - st.f.coeff (n + 2)‖ = |(st.f.coeff (n + 2)).re - (q : ℝ)| := by
    nth_rw 1 [hc_eq]
    rw [← Complex.ofReal_ratCast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_sub_comm]
  rw [stepChoiceEps, norm_div]
  change ‖(q : ℂ) - st.f.coeff (n + 2)‖ / ‖ch.P'.eval 0‖ < ch.m j i / ch.M j
  rw [hnorm_diff]
  cases b
  · exact ch.qFalse_lt_lambda j hj i hi
  · exact ch.qTrue_lt_lambda j hj i hi

private noncomputable def nextRecord {c₁ : ℚ} {n : ℕ} (hn : 1 ≤ n) (st : StepRecord c₁ n)
    (b : Bool) : StepRecord c₁ (n + 1) :=
  let ch := chooseNext hn st
  let q : ℚ := if b then ch.qTrue else ch.qFalse
  let eps' : ℂ := stepChoiceEps ch b
  have hq_ne : q ≠ 0 := by
    cases b
    · exact ch.qFalse_ne
    · exact ch.qTrue_ne
  have hdiff_pos : 0 < |(st.f.coeff (n + 2)).re - (q : ℝ)| := by
    cases b
    · exact ch.qFalse_pos
    · exact ch.qTrue_pos
  have hdiff_gamma : |(st.f.coeff (n + 2)).re - (q : ℝ)| / ‖ch.P'.eval 0‖ <
      1 / (ch.P'.l1Norm * ((n + 1 : ℕ) : ℝ) ^ (n + 2 + ch.P'.natDegree)) := by
    cases b
    · exact ch.qFalse_lt_gamma
    · exact ch.qTrue_lt_gamma
  have hc_real : st.f.coeff (n + 2) ∈ realAlgebraic :=
    isRealAlgPoly_coeff_mem_realAlgebraic st.f_realAlg (n + 2)
  have hc_im : (st.f.coeff (n + 2)).im = 0 := (mem_realAlgebraic_iff.mp hc_real).2
  have hc_eq : st.f.coeff (n + 2) = ((st.f.coeff (n + 2)).re : ℂ) :=
    Complex.ext rfl (by simp [hc_im])
  have hnorm_diff : ‖(q : ℂ) - st.f.coeff (n + 2)‖ = |(st.f.coeff (n + 2)).re - (q : ℝ)| := by
    nth_rw 1 [hc_eq]
    rw [← Complex.ofReal_ratCast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_sub_comm]
  have hP'_norm_pos : 0 < ‖ch.P'.eval 0‖ := norm_pos_iff.mpr ch.P'_eval0
  have heps_norm : ‖eps'‖ = |(st.f.coeff (n + 2)).re - (q : ℝ)| / ‖ch.P'.eval 0‖ := by
    dsimp only [eps', stepChoiceEps, q]
    rw [norm_div, hnorm_diff]
  have heps_realAlg : eps' ∈ realAlgebraic := by
    refine div_mem_realAlgebraic (sub_mem_realAlgebraic (ratCast_mem_realAlgebraic q) hc_real) ?_
    simpa [Polynomial.coeff_zero_eq_eval_zero] using
      isRealAlgPoly_coeff_mem_realAlgebraic ch.P'_realAlg 0
  let f' : ℂ[X] := st.f + C eps' * (X ^ (n + 2) * ch.P')
  have hpert_lt : ∀ k < n + 2, (C eps' * (X ^ (n + 2) * ch.P')).coeff k = 0 := by
    intro k hk
    rw [Polynomial.coeff_C_mul]
    have hdvd : X ^ (n + 2) ∣ X ^ (n + 2) * ch.P' := dvd_mul_right _ _
    rw [(Polynomial.X_pow_dvd_iff.mp hdvd) k hk, mul_zero]
  have hpert_eq : (C eps' * (X ^ (n + 2) * ch.P')).coeff (n + 2) =
      (q : ℂ) - st.f.coeff (n + 2) := by
    rw [Polynomial.coeff_C_mul]
    have hcoeff0 : (X ^ (n + 2) * ch.P').coeff (n + 2) = ch.P'.coeff 0 := by
      simpa only [zero_add] using Polynomial.coeff_X_pow_mul ch.P' (n + 2) 0
    rw [hcoeff0, Polynomial.coeff_zero_eq_eval_zero]
    dsimp only [eps', stepChoiceEps, q]
    exact div_mul_cancel₀ _ ch.P'_eval0
  have hf'_coeff_n2 : f'.coeff (n + 2) = (q : ℂ) := by
    dsimp only [f']
    rw [Polynomial.coeff_add, hpert_eq, add_sub_cancel]
  {
    f := f'
    P := ch.P'
    r := ch.r'
    eps := eps'
    f_realAlg := isRealAlgPoly_add st.f_realAlg
      (isRealAlgPoly_mul (isRealAlgPoly_C_of_mem heps_realAlg)
        (isRealAlgPoly_mul (isRealAlgPoly_pow isRealAlgPoly_X (n + 2)) ch.P'_realAlg))
    P_realAlg := ch.P'_realAlg
    P_eval_zero := ch.P'_eval0
    deg_ge := by
      refine Polynomial.le_natDegree_of_ne_zero ?_
      rw [hf'_coeff_n2]
      exact Rat.cast_ne_zero.mpr hq_ne
    coeff_zero := by
      dsimp only [f']
      rw [Polynomial.coeff_add, st.coeff_zero, hpert_lt 0 (by omega), add_zero]
    coeff_one := by
      dsimp only [f']
      rw [Polynomial.coeff_add, st.coeff_one, hpert_lt 1 (by omega), add_zero]
    coeffs_rat_nz := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      rcases lt_or_eq_of_le hk.2 with hk_lt | hk_eq
      · have hk_prev : k ∈ Finset.Icc 2 (n + 1) := Finset.mem_Icc.mpr ⟨hk.1, by omega⟩
        dsimp only [f']
        rw [Polynomial.coeff_add, hpert_lt k (by omega), add_zero]
        exact st.coeffs_rat_nz k hk_prev
      · rw [hk_eq, hf'_coeff_n2]
        exact ⟨⟨q, rfl⟩, Rat.cast_ne_zero.mpr hq_ne⟩
    eps_realAlg := heps_realAlg
    eps_bound := fun _ ↦ by
      rw [heps_norm]
      refine ⟨div_pos hdiff_pos hP'_norm_pos, ?_⟩
      simpa only [Nat.cast_add, Nat.cast_one] using hdiff_gamma
    r_gt := fun _ ↦ by push_cast; linarith [ch.r'_gt]
    r_lt := fun _ ↦ by push_cast; linarith [ch.r'_lt]
  }

private noncomputable def buildRecord (c₁ : ℚ) (s : ℕ → Bool) : (n : ℕ) → StepRecord c₁ (max 1 n)
  | 0 => initRecord c₁
  | 1 => initRecord c₁
  | n + 2 =>
    have hrec := buildRecord c₁ s (n + 1)
    have hmax : max 1 (n + 1) = n + 1 := by omega
    have hrec' : StepRecord c₁ (n + 1) := hmax ▸ hrec
    nextRecord (by omega) hrec' (s n)

private lemma buildRecord_succ (c₁ : ℚ) (s : ℕ → Bool) {n : ℕ} (hn : 1 ≤ n) :
    buildRecord c₁ s (n + 1) =
      nextRecord hn (Nat.max_eq_right hn ▸ buildRecord c₁ s n) (s (n - 1)) := by
  rcases n with _ | m
  · omega
  · simp only [buildRecord, Nat.add_sub_cancel]
    rfl

private lemma buildRecord_congr_of_lt {c₁ : ℚ} {s s' : ℕ → Bool} {k : ℕ}
    (hagree : ∀ j < k, s j = s' j) :
    ∀ n ≤ k + 1, buildRecord c₁ s n = buildRecord c₁ s' n := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · rfl
    · rfl
    · have hm_lt : m < k := by omega
      have hrec : buildRecord c₁ s (m + 1) = buildRecord c₁ s' (m + 1) :=
        ih (m + 1) (by omega) (by omega)
      simp only [buildRecord]
      rw [hagree m hm_lt, hrec]

/-! ### Public Sequence Accessors and Properties -/

/-- The `n`-th approximating polynomial `f_n` in the inductive construction (starting at
`f_1(z) = c₁ z + z²`). -/
noncomputable def seqPoly (c₁ : ℚ) (s : ℕ → Bool) (n : ℕ) : ℂ[X] :=
  (buildRecord c₁ s n).f

/-- The `n`-th multiplier polynomial `P_n` (`P_1 = 1`). -/
noncomputable def seqMultPoly (c₁ : ℚ) (s : ℕ → Bool) (n : ℕ) : ℂ[X] :=
  (buildRecord c₁ s n).P

/-- The `n`-th avoidance radius `r_n ∈ (n, n + 1)` (`n ≥ 2`). -/
noncomputable def seqRadius (c₁ : ℚ) (s : ℕ → Bool) (n : ℕ) : ℝ :=
  (buildRecord c₁ s n).r

/-- The `n`-th perturbation scalar `ε_n ∈ 𝔸`. -/
noncomputable def seqEps (c₁ : ℚ) (s : ℕ → Bool) (n : ℕ) : ℂ :=
  (buildRecord c₁ s n).eps

/-- The `n`-th series term whose partial sums `∑ k ∈ range (n + 1), seqTerm c₁ s k z` equal
`(seqPoly c₁ s n).eval z` for all `n ≥ 1`. -/
noncomputable def seqTerm (c₁ : ℚ) (s : ℕ → Bool) (n : ℕ) (z : ℂ) : ℂ :=
  if n = 0 then 0
  else if n = 1 then (seqPoly c₁ s 1).eval z
  else seqEps c₁ s n * z ^ (n + 1) * (seqMultPoly c₁ s n).eval z

/-- Definitional formula for `seqTerm`. -/
theorem seqTerm_def (c₁ : ℚ) (s : ℕ → Bool) (n : ℕ) (z : ℂ) :
    seqTerm c₁ s n z =
      if n = 0 then 0
      else if n = 1 then (seqPoly c₁ s 1).eval z
      else seqEps c₁ s n * z ^ (n + 1) * (seqMultPoly c₁ s n).eval z := by
  rfl

@[simp]
theorem seqTerm_zero (c₁ : ℚ) (s : ℕ → Bool) (z : ℂ) : seqTerm c₁ s 0 z = 0 := by
  simp [seqTerm]

@[simp]
theorem seqTerm_one (c₁ : ℚ) (s : ℕ → Bool) (z : ℂ) :
    seqTerm c₁ s 1 z = (seqPoly c₁ s 1).eval z := by
  simp [seqTerm]

theorem seqTerm_of_two_le (c₁ : ℚ) (s : ℕ → Bool) {n : ℕ} (hn : 2 ≤ n) (z : ℂ) :
    seqTerm c₁ s n z = seqEps c₁ s n * z ^ (n + 1) * (seqMultPoly c₁ s n).eval z := by
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ 1 := by omega
  simp [seqTerm, h0, h1]

@[simp]
theorem seqTerm_add_two (c₁ : ℚ) (s : ℕ → Bool) (n : ℕ) (z : ℂ) :
    seqTerm c₁ s (n + 2) z =
      seqEps c₁ s (n + 2) * z ^ (n + 3) * (seqMultPoly c₁ s (n + 2)).eval z :=
  seqTerm_of_two_le c₁ s (by omega) z

theorem seqPoly_one (c₁ : ℚ) (s : ℕ → Bool) :
    seqPoly c₁ s 1 = C (c₁ : ℂ) * X + X ^ 2 := by
  simp [seqPoly, buildRecord, initRecord]

theorem seqMultPoly_one (c₁ : ℚ) (s : ℕ → Bool) :
    seqMultPoly c₁ s 1 = 1 := by
  simp [seqMultPoly, buildRecord, initRecord]

theorem seqPoly_isRealAlgPoly (c₁ : ℚ) (s : ℕ → Bool) (n : ℕ) :
    IsRealAlgPoly (seqPoly c₁ s n) :=
  (buildRecord c₁ s n).f_realAlg

theorem seqMultPoly_isRealAlgPoly (c₁ : ℚ) (s : ℕ → Bool) (n : ℕ) :
    IsRealAlgPoly (seqMultPoly c₁ s n) :=
  (buildRecord c₁ s n).P_realAlg

theorem seqMultPoly_eval_zero_ne_zero (c₁ : ℚ) (s : ℕ → Bool) (n : ℕ) :
    (seqMultPoly c₁ s n).eval 0 ≠ 0 :=
  (buildRecord c₁ s n).P_eval_zero

theorem seqMultPoly_ne_zero (c₁ : ℚ) (s : ℕ → Bool) (n : ℕ) :
    seqMultPoly c₁ s n ≠ 0 := fun h0 ↦
  seqMultPoly_eval_zero_ne_zero c₁ s n (by simp [h0])

theorem seqPoly_natDegree_ge (c₁ : ℚ) (s : ℕ → Bool) {n : ℕ} (hn : 1 ≤ n) :
    n + 1 ≤ (seqPoly c₁ s n).natDegree := by
  have hmax : max 1 n = n := Nat.max_eq_right hn
  simpa only [seqPoly, hmax] using (buildRecord c₁ s n).deg_ge

theorem seqPoly_coeff_zero (c₁ : ℚ) (s : ℕ → Bool) (n : ℕ) :
    (seqPoly c₁ s n).coeff 0 = 0 :=
  (buildRecord c₁ s n).coeff_zero

theorem seqPoly_coeff_one (c₁ : ℚ) (s : ℕ → Bool) (n : ℕ) :
    (seqPoly c₁ s n).coeff 1 = (c₁ : ℂ) :=
  (buildRecord c₁ s n).coeff_one

theorem seqPoly_coeff_rat_ne_zero (c₁ : ℚ) (s : ℕ → Bool) {n k : ℕ} (hn : 1 ≤ n)
    (hk2 : 2 ≤ k) (hkn : k ≤ n + 1) :
    (seqPoly c₁ s n).coeff k ∈ Set.range ((↑) : ℚ → ℂ) ∧ (seqPoly c₁ s n).coeff k ≠ 0 := by
  have hmax : max 1 n = n := Nat.max_eq_right hn
  have hk_mem : k ∈ Finset.Icc 2 (max 1 n + 1) := by
    rw [hmax]
    exact Finset.mem_Icc.mpr ⟨hk2, hkn⟩
  simpa only [seqPoly, hmax] using (buildRecord c₁ s n).coeffs_rat_nz k hk_mem

theorem seqEps_mem_realAlgebraic (c₁ : ℚ) (s : ℕ → Bool) (n : ℕ) :
    seqEps c₁ s n ∈ realAlgebraic :=
  (buildRecord c₁ s n).eps_realAlg

theorem seqEps_norm_bound (c₁ : ℚ) (s : ℕ → Bool) {n : ℕ} (hn : 2 ≤ n) :
    0 < ‖seqEps c₁ s n‖ ∧
      ‖seqEps c₁ s n‖ <
        1 / ((seqMultPoly c₁ s n).l1Norm *
          (n : ℝ) ^ (n + 1 + (seqMultPoly c₁ s n).natDegree)) := by
  have hmax : max 1 n = n := by omega
  have h := (buildRecord c₁ s n).eps_bound (by omega)
  simpa only [seqEps, seqMultPoly, hmax] using h

theorem seqRadius_gt (c₁ : ℚ) (s : ℕ → Bool) {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) < seqRadius c₁ s n := by
  have hmax : max 1 n = n := by omega
  have h := (buildRecord c₁ s n).r_gt (by omega)
  simpa only [seqRadius, hmax] using h

theorem seqRadius_lt (c₁ : ℚ) (s : ℕ → Bool) {n : ℕ} (hn : 2 ≤ n) :
    seqRadius c₁ s n < (n + 1 : ℝ) := by
  have hmax : max 1 n = n := by omega
  have h := (buildRecord c₁ s n).r_lt (by omega)
  simpa only [seqRadius, hmax] using h

theorem seqRadius_mono (c₁ : ℚ) (s : ℕ → Bool) {t m : ℕ} (ht : 2 ≤ t) (htm : t ≤ m) :
    seqRadius c₁ s t ≤ seqRadius c₁ s m := by
  rcases eq_or_lt_of_le htm with rfl | hlt
  · exact le_rfl
  · have h1 : seqRadius c₁ s t < (t + 1 : ℝ) := seqRadius_lt c₁ s ht
    have h2 : (m : ℝ) < seqRadius c₁ s m := seqRadius_gt c₁ s (by omega)
    have htm' : (t + 1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hlt
    linarith

private lemma seqPoly_succ_eq_aux (c₁ : ℚ) (s : ℕ → Bool) {n : ℕ} (hn : 1 ≤ n) :
    let st : StepRecord c₁ n := Nat.max_eq_right hn ▸ buildRecord c₁ s n
    let ch := chooseNext hn st
    seqPoly c₁ s (n + 1) = st.f + C (stepChoiceEps ch (s (n - 1))) * (X ^ (n + 2) * ch.P') ∧
      seqEps c₁ s (n + 1) = stepChoiceEps ch (s (n - 1)) ∧
      seqMultPoly c₁ s (n + 1) = ch.P' ∧
      seqRadius c₁ s (n + 1) = ch.r' := by
  rcases n with _ | m
  · omega
  · simp only [seqPoly, seqEps, seqMultPoly, seqRadius]
    rw [buildRecord_succ c₁ s hn]
    refine ⟨rfl, rfl, rfl, rfl⟩

theorem seqPoly_succ_eq (c₁ : ℚ) (s : ℕ → Bool) {n : ℕ} (hn : 1 ≤ n) :
    seqPoly c₁ s (n + 1) =
      seqPoly c₁ s n + C (seqEps c₁ s (n + 1)) * (X ^ (n + 2) * seqMultPoly c₁ s (n + 1)) := by
  obtain ⟨hf, heps, hP, -⟩ := seqPoly_succ_eq_aux c₁ s hn
  have hst : (Nat.max_eq_right hn ▸ buildRecord c₁ s n).f = seqPoly c₁ s n := by
    rcases n with _ | m
    · omega
    · rfl
  rw [hf, heps, hP, hst]

theorem seqMultPoly_succ_eq (c₁ : ℚ) (s : ℕ → Bool) {n : ℕ} (hn : 1 ≤ n) :
    seqMultPoly c₁ s (n + 1) =
      nextMultiplierPoly (seqPoly c₁ s n) (seqMultPoly c₁ s n) n := by
  obtain ⟨-, -, hP, -⟩ := seqPoly_succ_eq_aux c₁ s hn
  rw [hP]
  rcases n with _ | m
  · omega
  · exact (chooseNext hn _).P'_eq

theorem dvd_seqMultPoly_succ (c₁ : ℚ) (s : ℕ → Bool) {n : ℕ} (hn : 1 ≤ n) :
    seqMultPoly c₁ s n ∣ seqMultPoly c₁ s (n + 1) := by
  rw [seqMultPoly_succ_eq c₁ s hn]
  exact dvd_nextMultiplierPoly _ _ n

theorem seqPoly_coeff_eq_of_le (c₁ : ℚ) (s : ℕ → Bool) {n m k : ℕ} (hn : 1 ≤ n)
    (hnm : n ≤ m) (hkn : k ≤ n + 1) :
    (seqPoly c₁ s m).coeff k = (seqPoly c₁ s n).coeff k := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    have hm1 : 1 ≤ m := le_trans hn hm
    rw [seqPoly_succ_eq c₁ s hm1, Polynomial.coeff_add, Polynomial.coeff_C_mul]
    have hlt : k < m + 2 := by omega
    have hdvd : X ^ (m + 2) ∣ X ^ (m + 2) * seqMultPoly c₁ s (m + 1) := dvd_mul_right _ _
    rw [(Polynomial.X_pow_dvd_iff.mp hdvd) k hlt, mul_zero, add_zero]
    exact ih

theorem seqTerm_sum_eq_seqPoly (c₁ : ℚ) (s : ℕ → Bool) {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    (∑ k ∈ Finset.range (n + 1), seqTerm c₁ s k z) = (seqPoly c₁ s n).eval z := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp [Finset.sum_range_succ, seqTerm]
  | succ n hn ih =>
    rw [Finset.sum_range_succ, ih, seqPoly_succ_eq c₁ s hn]
    have hterm : seqTerm c₁ s (n + 1) z =
        seqEps c₁ s (n + 1) * (z ^ (n + 2) * (seqMultPoly c₁ s (n + 1)).eval z) := by
      have h0 : n + 1 ≠ 0 := by omega
      have h1 : n + 1 ≠ 1 := by omega
      simp only [seqTerm, h0, h1, ↓reduceIte]
      ring
    rw [hterm]
    simp [eval_add, eval_mul, eval_C, eval_pow, eval_X]

/-! ### Algebraic Evaluation Stabilization and Rouché Preimage Invariance -/

private lemma pow_dvd_seqMultPoly_of_le (c₁ : ℚ) (s : ℕ → Bool) {i n : ℕ} (hi2 : 2 ≤ i)
    (hin : max i 1 ≤ n) :
    (X - C (algEnum i)) ^ (n - max i 1) ∣ seqMultPoly c₁ s n := by
  induction n, hin using Nat.le_induction with
  | base =>
    simp
  | succ n hn ih =>
    have hn1 : 1 ≤ n := by omega
    have hsub : n + 1 - max i 1 = (n - max i 1) + 1 := by omega
    rw [hsub, seqMultPoly_succ_eq c₁ s hn1]
    exact pow_dvd_nextMultiplierPoly_of_algEnum_dvd ih (Finset.mem_Icc.mpr ⟨hi2, by omega⟩)

/-- For any algebraic point `algEnum i` (`i ≥ 1`) and derivative order `j`, the value
`(derivative^[j] (seqPoly c₁ s n)).eval (algEnum i)` stabilizes once `n ≥ max i 1 + j + 1`. -/
theorem seqPoly_derivative_iterate_eval_algEnum_eq_of_le (c₁ : ℚ) (s : ℕ → Bool)
    {j i n : ℕ} (hi : 1 ≤ i) (hm : max i 1 + j + 1 ≤ n) :
    (derivative^[j] (seqPoly c₁ s n)).eval (algEnum i) =
      (derivative^[j] (seqPoly c₁ s (max i 1 + j + 1))).eval (algEnum i) := by
  induction n, hm using Nat.le_induction with
  | base => rfl
  | succ n hm ih =>
    have hn1 : 1 ≤ n := by omega
    rw [seqPoly_succ_eq c₁ s hn1, derivative_iterate_add, eval_add, ih]
    suffices h0 : (derivative^[j] (C (seqEps c₁ s (n + 1)) *
        (X ^ (n + 2) * seqMultPoly c₁ s (n + 1)))).eval (algEnum i) = 0 by
      rw [h0, add_zero]
    rw [derivative_iterate_C_mul, eval_mul]
    have hpow0 : (derivative^[j] (X ^ (n + 2) * seqMultPoly c₁ s (n + 1))).eval (algEnum i) =
        0 := by
      refine derivative_iterate_eval_eq_zero_of_pow_dvd ?_
      rcases eq_or_lt_of_le hi with rfl | hi2
      · rw [algEnum_one, map_zero, sub_zero]
        exact dvd_mul_of_dvd_left (pow_dvd_pow X (by omega)) _
      · have hdvd1 := pow_dvd_seqMultPoly_of_le c₁ s hi2 (n := n + 1) (by omega)
        have hj_le : j + 1 ≤ n + 1 - max i 1 := by omega
        exact dvd_mul_of_dvd_right ((pow_dvd_pow _ hj_le).trans hdvd1) _
    rw [hpow0, mul_zero]

/-- By Rouché's theorem and root-multiplicity preservation, `derivative^[j] (seqPoly c₁ s n)` and
`derivative^[j] (seqPoly c₁ s (n + 1))` have the exact same `algEnum i`-preimage inside
`Metric.ball 0 (seqRadius c₁ s (n + 1))` for all `j ≤ n` and `1 ≤ i ≤ 3 * n + 1`. -/
theorem seqPoly_preimage_ball_succ_eq (c₁ : ℚ) (s : ℕ → Bool) {n j i : ℕ}
    (hn : 1 ≤ n) (hj : j ≤ n) (hi1 : 1 ≤ i) (hi3 : i ≤ 3 * n + 1) :
    {z ∈ ball (0 : ℂ) (seqRadius c₁ s (n + 1)) |
        (derivative^[j] (seqPoly c₁ s n)).eval z = algEnum i} =
      {z ∈ ball (0 : ℂ) (seqRadius c₁ s (n + 1)) |
        (derivative^[j] (seqPoly c₁ s (n + 1))).eval z = algEnum i} := by
  obtain ⟨hf_eq, heps_eq, hP_eq, hr_eq⟩ := seqPoly_succ_eq_aux c₁ s hn
  let st : StepRecord c₁ n := Nat.max_eq_right hn ▸ buildRecord c₁ s n
  let ch := chooseNext hn st
  have hst_f : st.f = seqPoly c₁ s n := by
    rcases n with _ | m
    · omega
    · rfl
  have hst_P : st.P = seqMultPoly c₁ s n := by
    rcases n with _ | m
    · omega
    · rfl
  have hj_mem : j ∈ Finset.Icc 0 n := Finset.mem_Icc.mpr ⟨Nat.zero_le j, hj⟩
  have hi_mem : i ∈ Finset.Icc 1 (3 * n + 1) := Finset.mem_Icc.mpr ⟨hi1, hi3⟩
  let P₀ : ℂ[X] := derivative^[j] (seqPoly c₁ s n) - C (algEnum i)
  let Q₀ : ℂ[X] := derivative^[j] (C (seqEps c₁ s (n + 1)) *
    (X ^ (n + 2) * seqMultPoly c₁ s (n + 1)))
  have hfn_deg : n + 1 ≤ (seqPoly c₁ s n).natDegree := seqPoly_natDegree_ge c₁ s hn
  have hj_deg : j < (seqPoly c₁ s n).natDegree := lt_of_le_of_lt hj hfn_deg
  have hP₀_ne : P₀ ≠ 0 := derivative_iterate_sub_C_ne_zero hj_deg (algEnum i)
  have hPQ_eq : derivative^[j] (seqPoly c₁ s (n + 1)) - C (algEnum i) = P₀ + Q₀ := by
    rw [seqPoly_succ_eq c₁ s hn, derivative_iterate_add]
    dsimp only [P₀, Q₀]
    ring
  have hQ₀_ne : P₀ + Q₀ ≠ 0 := by
    rw [← hPQ_eq]
    have hdeg1 := seqPoly_natDegree_ge c₁ s (n := n + 1) (by omega)
    exact derivative_iterate_sub_C_ne_zero (by omega) (algEnum i)
  have hrouche_sph : ∀ z ∈ sphere (0 : ℂ) (seqRadius c₁ s (n + 1)),
      ‖P₀.eval z - (P₀ + Q₀).eval z‖ < ‖P₀.eval z‖ := by
    intro z hz
    have hz_ch : z ∈ sphere (0 : ℂ) ch.r' := by rwa [← hr_eq]
    have hdiff_eq : P₀.eval z - (P₀ + Q₀).eval z = -Q₀.eval z := by
      simp only [eval_add]
      ring
    rw [hdiff_eq, norm_neg]
    have hQ_eval : Q₀.eval z =
        seqEps c₁ s (n + 1) * (derivative^[j] (X ^ (n + 2) * ch.P')).eval z := by
      dsimp only [Q₀]
      rw [hP_eq, derivative_iterate_C_mul, eval_mul, eval_C]
    rw [hQ_eval, norm_mul, heps_eq]
    have hlt_lam := norm_stepChoiceEps_lt_lambda ch (s (n - 1)) hj_mem hi_mem
    have hM_pos : 0 < ch.M j := ch.M_pos j hj_mem
    have hM_ge := ch.M_ge j hj_mem z hz_ch
    have hm_le := ch.m_le j hj_mem i hi_mem z hz_ch
    rw [hst_f] at hm_le
    calc
      ‖stepChoiceEps ch (s (n - 1))‖ * ‖(derivative^[j] (X ^ (n + 2) * ch.P')).eval z‖
          ≤ ‖stepChoiceEps ch (s (n - 1))‖ * ch.M j :=
        mul_le_mul_of_nonneg_left hM_ge (norm_nonneg _)
      _ < (ch.m j i / ch.M j) * ch.M j :=
        mul_lt_mul_of_pos_right hlt_lam hM_pos
      _ = ch.m j i := div_mul_cancel₀ _ hM_pos.ne'
      _ ≤ ‖P₀.eval z‖ := hm_le
  have hrouche := rouche_ball
    ((AnalyticOnNhd.eval_polynomial P₀).mono (subset_univ _))
    ((AnalyticOnNhd.eval_polynomial (P₀ + Q₀)).mono (subset_univ _)) hrouche_sph
  have hle_order : ∀ z ∈ ball (0 : ℂ) (seqRadius c₁ s (n + 1)),
      analyticOrderNatAt (fun w ↦ P₀.eval w) z ≤
        analyticOrderNatAt (fun w ↦ (P₀ + Q₀).eval w) z := by
    intro z _
    by_cases hz0 : P₀.eval z = 0
    · have hdvd_z : (X - C z) ^ (P₀.rootMultiplicity z + 1) ∣ Q₀ := by
        dsimp only [Q₀]
        rw [derivative_iterate_C_mul]
        refine dvd_mul_of_dvd_right ?_ _
        by_cases hz_eq0 : z = 0
        · subst hz_eq0
          have hmult_le : P₀.rootMultiplicity 0 + 1 ≤ n + 2 - j := by
            rcases Nat.eq_zero_or_pos j with rfl | hj_pos
            · have hc2 : P₀.coeff 2 ≠ 0 := by
                have h2 : (seqPoly c₁ s n).coeff 2 ≠ 0 :=
                  (seqPoly_coeff_rat_ne_zero c₁ s hn le_rfl (by omega)).2
                dsimp only [P₀]
                simpa [Function.iterate_zero_apply, coeff_sub, coeff_C] using h2
              have hm2 := rootMultiplicity_le_of_coeff_ne_zero hc2
              omega
            · have hc1 : P₀.coeff 1 ≠ 0 := by
                have hc1_eq : P₀.coeff 1 = (derivative^[j + 1] (seqPoly c₁ s n)).eval 0 := by
                  have hder : P₀.derivative = derivative^[j + 1] (seqPoly c₁ s n) := by
                    dsimp only [P₀]
                    rw [derivative_sub, derivative_C, sub_zero, Function.iterate_succ_apply']
                  rw [← hder, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
                  simp
                rw [hc1_eq, deriv_iterate_eval_zero]
                have hfac : ((j + 1).factorial : ℂ) ≠ 0 :=
                  Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
                have hcoeff := (seqPoly_coeff_rat_ne_zero c₁ s hn (k := j + 1) (by omega)
                  (by omega)).2
                exact mul_ne_zero hfac hcoeff
              have hm1 := rootMultiplicity_le_of_coeff_ne_zero hc1
              omega
          refine (pow_dvd_pow _ hmult_le).trans (pow_dvd_derivative_iterate_of_pow_dvd ?_)
          rw [map_zero, sub_zero]
          exact dvd_mul_of_dvd_left dvd_rfl _
        · have hy_mem : z ∈ preimageFinset (seqPoly c₁ s n) n := by
            rw [mem_preimageFinset_iff (n := n) (lt_of_lt_of_le (Nat.lt_succ_self n) hfn_deg)]
            refine ⟨j, hj_mem, i, hi_mem, ?_⟩
            dsimp only [P₀] at hz0
            rw [eval_sub, eval_C, sub_eq_zero] at hz0
            exact hz0
          have hdvd_P : (X - C z) ^ ((seqPoly c₁ s n).natDegree + n + 1) ∣
              seqMultPoly c₁ s (n + 1) := by
            rw [seqMultPoly_succ_eq c₁ s hn]
            exact pow_dvd_nextMultiplierPoly_of_mem_preimageFinset _ _ n hy_mem hz_eq0
          have hmult_le : P₀.rootMultiplicity z ≤ (seqPoly c₁ s n).natDegree := by
            have hle_deg : P₀.rootMultiplicity z ≤ P₀.natDegree := by
              have hd := Polynomial.natDegree_le_of_dvd
                (Polynomial.pow_rootMultiplicity_dvd P₀ z) hP₀_ne
              rwa [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one] at hd
            exact hle_deg.trans (seqPoly_sub_C_natDegree_le hj_deg (algEnum i))
          have hle_exp : P₀.rootMultiplicity z + 1 ≤ (seqPoly c₁ s n).natDegree + n + 1 - j := by
            omega
          refine (pow_dvd_pow _ hle_exp).trans (pow_dvd_derivative_iterate_of_pow_dvd ?_)
          exact dvd_mul_of_dvd_right hdvd_P _
      rw [analyticOrderNatAt_add_eq_of_pow_dvd hP₀_ne z hdvd_z]
    · have h0 : analyticOrderNatAt (fun w ↦ P₀.eval w) z = 0 := by
        simp [analyticOrderNatAt,
          ((AnalyticOnNhd.eval_polynomial P₀ z (mem_univ z)).analyticOrderAt_eq_zero.2 hz0)]
      rw [h0]
      exact Nat.zero_le _
  have hr_pos : 0 < seqRadius c₁ s (n + 1) :=
    lt_trans (by positivity) (seqRadius_gt c₁ s (by omega))
  let w₀ : ℂ := (seqRadius c₁ s (n + 1) : ℂ)
  have hw₀ : w₀ ∈ sphere (0 : ℂ) (seqRadius c₁ s (n + 1)) := by
    simp [w₀, hr_pos.le]
  have hsupp_P₀ : (ball (0 : ℂ) (seqRadius c₁ s (n + 1)) ∩
      Function.support (fun z ↦ analyticOrderNatAt (fun w ↦ P₀.eval w) z)).Finite := by
    have hw₀_ne : P₀.eval w₀ ≠ 0 := by
      intro h0
      have := hrouche_sph w₀ hw₀
      rw [h0, norm_zero] at this
      exact (norm_nonneg _).not_gt this
    refine ((AnalyticOnNhd.eval_polynomial P₀).finite_setOf_mem_and_eq_zero_of_isCompact
      isPreconnected_univ (mem_univ w₀) hw₀_ne
      (isCompact_closedBall (0 : ℂ) (seqRadius c₁ s (n + 1))) (subset_univ _)).subset ?_
    rintro z ⟨hzb, hzs⟩
    refine ⟨ball_subset_closedBall hzb, ?_⟩
    by_contra hne
    have hord0 : analyticOrderAt (fun w ↦ P₀.eval w) z = 0 :=
      (AnalyticOnNhd.eval_polynomial P₀ z (mem_univ z)).analyticOrderAt_eq_zero.2 hne
    exact hzs (by simp only [analyticOrderNatAt, hord0, ENat.toNat_zero])
  have hsupp_PQ : (ball (0 : ℂ) (seqRadius c₁ s (n + 1)) ∩
      Function.support (fun z ↦ analyticOrderNatAt (fun w ↦ (P₀ + Q₀).eval w) z)).Finite := by
    have hw₀_ne : (P₀ + Q₀).eval w₀ ≠ 0 := by
      intro h0
      have := hrouche_sph w₀ hw₀
      rw [h0, sub_zero] at this
      exact lt_irrefl _ this
    refine ((AnalyticOnNhd.eval_polynomial (P₀ + Q₀)).finite_setOf_mem_and_eq_zero_of_isCompact
      isPreconnected_univ (mem_univ w₀) hw₀_ne
      (isCompact_closedBall (0 : ℂ) (seqRadius c₁ s (n + 1))) (subset_univ _)).subset ?_
    rintro z ⟨hzb, hzs⟩
    refine ⟨ball_subset_closedBall hzb, ?_⟩
    by_contra hne
    have hord0 : analyticOrderAt (fun w ↦ (P₀ + Q₀).eval w) z = 0 :=
      (AnalyticOnNhd.eval_polynomial (P₀ + Q₀) z (mem_univ z)).analyticOrderAt_eq_zero.2 hne
    exact hzs (by simp only [analyticOrderNatAt, hord0, ENat.toNat_zero])
  have heq_ord := finsum_ball_le_eq_imp_eq hsupp_P₀ hsupp_PQ hle_order hrouche
  ext z
  simp only [Set.mem_ofPred_eq]
  refine and_congr_right fun hzb ↦ ?_
  have hpos_iff : P₀.eval z = 0 ↔ (P₀ + Q₀).eval z = 0 := by
    rw [← analyticOrderNatAt_eval_pos_iff hP₀_ne z,
      ← analyticOrderNatAt_eval_pos_iff hQ₀_ne z, heq_ord z hzb]
  have h1 : (derivative^[j] (seqPoly c₁ s n)).eval z = algEnum i ↔ P₀.eval z = 0 := by
    dsimp only [P₀]
    rw [eval_sub, eval_C, sub_eq_zero]
  have h2 : (derivative^[j] (seqPoly c₁ s (n + 1))).eval z = algEnum i ↔ (P₀ + Q₀).eval z = 0 := by
    rw [← sub_eq_zero, ← eval_C (a := algEnum i) (x := z), ← eval_sub, hPQ_eq]
  rw [h1, h2, hpos_iff]

/-- Inductively from `seqPoly_preimage_ball_succ_eq`, the `algEnum i`-preimage of
`derivative^[j] (seqPoly c₁ s n)` inside `Metric.ball 0 (seqRadius c₁ s t)` stabilizes for all
`n ≥ max t (max i j)` (when `2 ≤ t` and `1 ≤ i`). -/
theorem seqPoly_preimage_ball_eq_of_le (c₁ : ℚ) (s : ℕ → Bool) {t i j n : ℕ}
    (ht : 2 ≤ t) (hi : 1 ≤ i) (hn : max t (max i j) ≤ n) :
    {z ∈ ball (0 : ℂ) (seqRadius c₁ s t) |
        (derivative^[j] (seqPoly c₁ s n)).eval z = algEnum i} =
      {z ∈ ball (0 : ℂ) (seqRadius c₁ s t) |
        (derivative^[j] (seqPoly c₁ s (max t (max i j)))).eval z = algEnum i} := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have hn1 : 1 ≤ n := by omega
    have hball_sub : ball (0 : ℂ) (seqRadius c₁ s t) ⊆ ball (0 : ℂ) (seqRadius c₁ s (n + 1)) :=
      Metric.ball_subset_ball (seqRadius_mono c₁ s ht (by omega))
    have hstep := seqPoly_preimage_ball_succ_eq c₁ s hn1 (by omega : j ≤ n) hi (by omega)
    ext z
    constructor
    · rintro ⟨hzb, hev⟩
      have h1 : z ∈ {w ∈ ball (0 : ℂ) (seqRadius c₁ s (n + 1)) |
          (derivative^[j] (seqPoly c₁ s (n + 1))).eval w = algEnum i} := ⟨hball_sub hzb, hev⟩
      rw [← hstep] at h1
      exact (Set.ext_iff.mp ih z).mp ⟨hzb, h1.2⟩
    · intro hz
      obtain ⟨hzb, hev⟩ := (Set.ext_iff.mp ih z).mpr hz
      have h1 : z ∈ {w ∈ ball (0 : ℂ) (seqRadius c₁ s (n + 1)) |
          (derivative^[j] (seqPoly c₁ s n)).eval w = algEnum i} := ⟨hball_sub hzb, hev⟩
      rw [hstep] at h1
      exact ⟨hzb, h1.2⟩

/-- For every `i ≥ 1` and `j : ℕ`, there exists an algebraic point `y ∈ algebraicComplex` that
is an `algEnum i`-preimage of `derivative^[j] (seqPoly c₁ s n)` for all
`n ≥ max i (max j 1)`. -/
theorem exists_root_seqPoly_stabilized (c₁ : ℚ) (s : ℕ → Bool) (i j : ℕ) (hi : 1 ≤ i) :
    ∃ y ∈ algebraicComplex, ∀ n ≥ max i (max j 1),
      (derivative^[j] (seqPoly c₁ s n)).eval y = algEnum i := by
  set m := max i (max j 1)
  have hm1 : 1 ≤ m := by omega
  have hm_deg : m + 1 ≤ (seqPoly c₁ s m).natDegree := seqPoly_natDegree_ge c₁ s hm1
  have hdeg_pos : 0 < (derivative^[j] (seqPoly c₁ s m) - C (algEnum i)).natDegree := by
    have hj_lt : j < (seqPoly c₁ s m).natDegree := by omega
    have h1 : 1 ≤ (derivative^[j] (seqPoly c₁ s m)).natDegree := by
      rw [natDegree_derivative_iterate_eq]
      omega
    rw [Polynomial.natDegree_sub_C]
    exact h1
  have hp_ne : derivative^[j] (seqPoly c₁ s m) - C (algEnum i) ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hdeg_pos
    exact lt_irrefl 0 hdeg_pos
  have hp_deg : (derivative^[j] (seqPoly c₁ s m) - C (algEnum i)).degree ≠ 0 := by
    intro h0
    have h1 := Polynomial.degree_eq_natDegree hp_ne
    rw [h0] at h1
    exact hdeg_pos.ne' (WithBot.coe_injective (by simpa using h1.symm))
  obtain ⟨y, hy_root⟩ :=
    IsAlgClosed.exists_root (derivative^[j] (seqPoly c₁ s m) - C (algEnum i)) hp_deg
  rw [IsRoot.def, eval_sub, eval_C, sub_eq_zero] at hy_root
  have hy_pre : y ∈ preimageFinset (seqPoly c₁ s m) m := by
    rw [mem_preimageFinset_iff (by omega : m < (seqPoly c₁ s m).natDegree)]
    exact ⟨j, Finset.mem_Icc.mpr ⟨Nat.zero_le j, by omega⟩,
      i, Finset.mem_Icc.mpr ⟨hi, by omega⟩, hy_root⟩
  have hy_alg : y ∈ algebraicComplex :=
    preimageFinset_subset_algebraicComplex (seqPoly_isRealAlgPoly c₁ s m) (by omega) hy_pre
  refine ⟨y, hy_alg, fun n hn ↦ ?_⟩
  suffices hboth : (derivative^[j] (seqPoly c₁ s n)).eval y = algEnum i ∧
      y ∈ preimageFinset (seqPoly c₁ s n) n from hboth.1
  induction n, hn using Nat.le_induction with
  | base => exact ⟨hy_root, hy_pre⟩
  | succ n hn ih =>
    have hn1 : 1 ≤ n := by omega
    have hfn_deg : n < (seqPoly c₁ s n).natDegree := by
      have := seqPoly_natDegree_ge c₁ s hn1
      omega
    have hfn1_deg : n + 1 < (seqPoly c₁ s (n + 1)).natDegree := by
      have := seqPoly_natDegree_ge c₁ s (n := n + 1) (by omega)
      omega
    have hev_eq : (derivative^[j] (seqPoly c₁ s (n + 1))).eval y = algEnum i := by
      rw [seqPoly_succ_eq c₁ s hn1, derivative_iterate_add, eval_add, ih.1]
      suffices h0 : (derivative^[j] (C (seqEps c₁ s (n + 1)) *
          (X ^ (n + 2) * seqMultPoly c₁ s (n + 1)))).eval y = 0 by
        rw [h0, add_zero]
      rw [derivative_iterate_C_mul, eval_mul]
      have hpow0 : (derivative^[j] (X ^ (n + 2) * seqMultPoly c₁ s (n + 1))).eval y = 0 := by
        refine derivative_iterate_eval_eq_zero_of_pow_dvd ?_
        by_cases hy0 : y = 0
        · subst hy0
          rw [map_zero, sub_zero]
          exact dvd_mul_of_dvd_left (pow_dvd_pow X (by omega)) _
        · have hdvd_P : (X - C y) ^ ((seqPoly c₁ s n).natDegree + n + 1) ∣
              seqMultPoly c₁ s (n + 1) := by
            rw [seqMultPoly_succ_eq c₁ s hn1]
            exact pow_dvd_nextMultiplierPoly_of_mem_preimageFinset _ _ n ih.2 hy0
          have hle : j + 1 ≤ (seqPoly c₁ s n).natDegree + n + 1 := by omega
          exact dvd_mul_of_dvd_right ((pow_dvd_pow _ hle).trans hdvd_P) _
      rw [hpow0, mul_zero]
    refine ⟨hev_eq, ?_⟩
    rw [mem_preimageFinset_iff hfn1_deg]
    exact ⟨j, Finset.mem_Icc.mpr ⟨Nat.zero_le j, by omega⟩,
      i, Finset.mem_Icc.mpr ⟨hi, by omega⟩, hev_eq⟩

/-- Distinct binary choice sequences `s ≠ s'` produce distinct Taylor coefficients at index
`k + 3`, where `k` is the first index at which `s k ≠ s' k`. -/
theorem exists_seqPoly_coeff_ne_of_ne (c₁ : ℚ) {s s' : ℕ → Bool} (hne : s ≠ s') :
    ∃ k : ℕ, (seqPoly c₁ s (k + 2)).coeff (k + 3) ≠ (seqPoly c₁ s' (k + 2)).coeff (k + 3) := by
  classical
  have hex : ∃ k : ℕ, s k ≠ s' k := Function.ne_iff.mp hne
  set k := Nat.find hex
  have hk_ne : s k ≠ s' k := Nat.find_spec hex
  have hagree : ∀ j < k, s j = s' j := fun j hj ↦ by
    by_contra h
    exact Nat.find_min hex hj h
  have hrec_eq : buildRecord c₁ s (k + 1) = buildRecord c₁ s' (k + 1) :=
    buildRecord_congr_of_lt hagree (k + 1) le_rfl
  refine ⟨k, ?_⟩
  have hn : 1 ≤ k + 1 := by omega
  let st : StepRecord c₁ (k + 1) := Nat.max_eq_right hn ▸ buildRecord c₁ s (k + 1)
  let st' : StepRecord c₁ (k + 1) := Nat.max_eq_right hn ▸ buildRecord c₁ s' (k + 1)
  have hst_eq : st = st' := by
    dsimp only [st, st']
    rw [hrec_eq]
  have hcoeff_s : (seqPoly c₁ s (k + 2)).coeff (k + 3) =
      ((if s k then (chooseNext hn st).qTrue else (chooseNext hn st).qFalse : ℚ) : ℂ) := by
    have hsucc : seqPoly c₁ s (k + 1 + 1) =
        (nextRecord hn st (s ((k + 1) - 1))).f := by
      simp only [seqPoly, st]
      rw [buildRecord_succ c₁ s hn]
    rw [show k + 2 = k + 1 + 1 by rfl, hsucc, Nat.add_sub_cancel]
    dsimp only [nextRecord, stepChoiceEps]
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul]
    have hcoeff0 : (X ^ (k + 1 + 2) * (chooseNext hn st).P').coeff (k + 3) =
        (chooseNext hn st).P'.coeff 0 := by
      simpa only [zero_add, show k + 1 + 2 = k + 3 by rfl] using
        Polynomial.coeff_X_pow_mul (chooseNext hn st).P' (k + 1 + 2) 0
    rw [hcoeff0, Polynomial.coeff_zero_eq_eval_zero,
      div_mul_cancel₀ _ (chooseNext hn st).P'_eval0, add_sub_cancel]
  have hcoeff_s' : (seqPoly c₁ s' (k + 2)).coeff (k + 3) =
      ((if s' k then (chooseNext hn st').qTrue else (chooseNext hn st').qFalse : ℚ) : ℂ) := by
    have hsucc : seqPoly c₁ s' (k + 1 + 1) =
        (nextRecord hn st' (s' ((k + 1) - 1))).f := by
      simp only [seqPoly, st']
      rw [buildRecord_succ c₁ s' hn]
    rw [show k + 2 = k + 1 + 1 by rfl, hsucc, Nat.add_sub_cancel]
    dsimp only [nextRecord, stepChoiceEps]
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul]
    have hcoeff0 : (X ^ (k + 1 + 2) * (chooseNext hn st').P').coeff (k + 3) =
        (chooseNext hn st').P'.coeff 0 := by
      simpa only [zero_add, show k + 1 + 2 = k + 3 by rfl] using
        Polynomial.coeff_X_pow_mul (chooseNext hn st').P' (k + 1 + 2) 0
    rw [hcoeff0, Polynomial.coeff_zero_eq_eval_zero,
      div_mul_cancel₀ _ (chooseNext hn st').P'_eval0, add_sub_cancel]
  rw [hcoeff_s, hcoeff_s', ← hst_eq]
  intro heq
  have hq_eq := Rat.cast_injective (α := ℂ) heq
  cases hsk : s k <;> cases hsk' : s' k
  · exact hk_ne (hsk.trans hsk'.symm)
  · simp only [hsk, hsk', Bool.false_eq_true, ↓reduceIte] at hq_eq
    exact (chooseNext hn st).q_ne hq_eq
  · simp only [hsk, hsk', ↓reduceIte, Bool.false_eq_true] at hq_eq
    exact (chooseNext hn st).q_ne hq_eq.symm
  · exact hk_ne (hsk.trans hsk'.symm)

end Papers.arxiv_2401_01907
