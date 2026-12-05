module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Jawecki, "On the restriction to
   unitarity for rational approximations to the exponential function", arXiv:2410.06903v1,
   https://arxiv.org/abs/2410.06903v1. Original paper copyright (c) 2024 Tobias Jawecki, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_06903.UnitaryPhase

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Topology.Algebra.Polynomial

/-!
# Unitary Equioscillation, Uniqueness, and Non-Optimality in $\mathcal{R}_n$

Full equioscillation and interpolation characterization of unitary best approximants, uniqueness
of the unitary best approximant for $\omega \in (0, (n + 1)\pi)$, Ruttan's local Kolmogorov
criterion for local Chebyshev rational approximants on $\mathrm{i}[-1, 1]$, and strict
suboptimality $r^u \notin \text{local best in } \mathcal{R}_n$ ($E_{n,\omega}^c < E_{n,\omega}^u$),
formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_06903.exists_equioscillation_of_isUnitaryBestApproximant`: exact degree $n$,
  $2n + 2$ equioscillation nodes $-1 = \eta_0 < \dots < \eta_{2n+1} = 1$ with phase error
  $(-1)^j \alpha$, strict monotonicity on each subinterval, $2n + 1$ unique interpolation nodes
  $x_j \in (\eta_j, \eta_{j+1})$, and piecewise error maxima.
* `Papers.arxiv_2410_06903.eq_of_isUnitaryBestApproximant_of_lt` and
  `Papers.arxiv_2410_06903.existsUnique_isUnitaryBestApproximant_of_lt`: uniqueness and unique
  existence of the unitary best approximant for $\omega \in (0, (n + 1)\pi)$.
* `Papers.arxiv_2410_06903.IsLocalChebyshevApproximant` and
  `Papers.arxiv_2410_06903.local_kolmogorov_criterion`: local Chebyshev rational approximants on
  $\mathrm{i}[-1, 1]$ and Ruttan's local Kolmogorov necessary condition.
* `Papers.arxiv_2410_06903.not_isLocalChebyshevApproximant_of_isUnitaryBestApproximant`,
  `Papers.arxiv_2410_06903.not_isChebyshevApproximant_of_isUnitaryBestApproximant`, and
  `Papers.arxiv_2410_06903.chebyshevError_lt_unitaryError_of_lt`: unitary best approximants are
  not local Chebyshev approximants in $\mathcal{R}_n$ for $\omega \in (0, (n + 1)\pi)$, yielding
  $E_{n,\omega}^c < E_{n,\omega}^u$.

## Source correspondence

`unitarityrestriction.tex`:
* Section 3 (`\label{eq:equialpha}`, `\label{eq:etamaxerr}`, `\label{eq:xjinterpolate}`,
  `\label{eq:nonuniforminterpsetting}`): `exists_equioscillation_of_isUnitaryBestApproximant`,
  `eq_of_isUnitaryBestApproximant_of_lt`, `existsUnique_isUnitaryBestApproximant_of_lt`.
* Section 3, Proposition (`\label{prop:ruisnotrc}`, `\label{eq:Regamgle0}`):
  `IsLocalChebyshevApproximant`, `local_kolmogorov_criterion`,
  `not_isLocalChebyshevApproximant_of_isUnitaryBestApproximant`,
  `not_isChebyshevApproximant_of_isUnitaryBestApproximant`, `chebyshevError_lt_unitaryError_of_lt`.
-/

public section

open scoped Polynomial Topology

namespace Papers.arxiv_2410_06903

/-! ### Phase chord-length helpers and interior critical points -/

private lemma norm_exp_I_sub_eq_two_sin {θ₁ θ₂ : ℝ} (h : |θ₁ - θ₂| ≤ Real.pi) :
    ‖Complex.exp (Complex.I * (θ₁ : ℂ)) - Complex.exp (Complex.I * (θ₂ : ℂ))‖ =
      2 * Real.sin (|θ₁ - θ₂| / 2) := by
  set s : ℝ := (θ₁ + θ₂) / 2
  set d : ℝ := (θ₁ - θ₂) / 2
  rw [show Complex.I * (θ₁ : ℂ) = (s : ℂ) * Complex.I + (d : ℂ) * Complex.I by
      dsimp [s, d]; push_cast; ring,
    show Complex.I * (θ₂ : ℂ) = (s : ℂ) * Complex.I + ((-d : ℝ) : ℂ) * Complex.I by
      dsimp [s, d]; push_cast; ring,
    Complex.exp_add, Complex.exp_add, ← mul_sub, norm_mul, Complex.norm_exp_ofReal_mul_I,
    one_mul, Complex.exp_mul_I, Complex.exp_mul_I]
  simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]
  rw [show ((Real.cos d : ℂ) + (Real.sin d : ℂ) * Complex.I) -
      ((Real.cos d : ℂ) + -(Real.sin d : ℂ) * Complex.I) =
      (2 : ℂ) * (Real.sin d : ℂ) * Complex.I by ring,
    norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
    mul_one]
  have hnn : 0 ≤ Real.sin (|θ₁ - θ₂| / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
  rcases le_total 0 (θ₁ - θ₂) with h0 | h0
  · dsimp [d]; rw [abs_of_nonneg h0, abs_of_nonneg (by rwa [abs_of_nonneg h0] at hnn)]
  · dsimp [d]
    rw [abs_of_nonpos h0, show (θ₁ - θ₂) / 2 = -(-(θ₁ - θ₂) / 2) by ring, Real.sin_neg, abs_neg,
      abs_of_nonneg (by rwa [abs_of_nonpos h0] at hnn)]

private lemma two_sin_half_strictMonoOn :
    StrictMonoOn (fun t : ℝ ↦ 2 * Real.sin (t / 2)) (Set.Icc 0 Real.pi) := by
  intro a ha b hb hab
  have hlt : Real.sin (a / 2) < Real.sin (b / 2) :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [ha.1, Real.pi_pos])
      (by linarith [hb.2]) (by linarith)
  linarith

private lemma deriv_eq_omega_at_interior_extremum {ω α : ℝ} {g : ℝ → ℝ}
    (hg : ContDiff ℝ ⊤ g)
    (hbound : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |g t - ω * t| ≤ α)
    {y : ℝ} (hy : y ∈ Set.Ioo (-1 : ℝ) 1) (hy_eq : |g y - ω * y| = α) :
    deriv g y = ω := by
  set e : ℝ → ℝ := fun t ↦ g t - ω * t
  have hderiv_e : deriv e y = deriv g y - ω := by
    have hd : HasDerivAt e (deriv g y - ω * 1) y :=
      ((hg.differentiable (by decide)).differentiableAt (x := y)).hasDerivAt.sub
        ((hasDerivAt_id y).const_mul ω)
    simpa [mul_one] using hd.deriv
  have hnhds : Set.Icc (-1 : ℝ) 1 ∈ 𝓝 y :=
    Filter.mem_of_superset (Ioo_mem_nhds hy.1 hy.2) Set.Ioo_subset_Icc_self
  have he0 : deriv e y = 0 := by
    rcases le_total 0 (e y) with hpos | hneg
    · have hey : e y = α := by rwa [abs_of_nonneg hpos] at hy_eq
      have hmax : IsLocalMax e y := Filter.Eventually.mono hnhds fun t ht ↦ by
        rw [hey]; exact (le_abs_self (e t)).trans (hbound t ht)
      exact hmax.deriv_eq_zero
    · have hey : e y = -α := by rw [abs_of_nonpos hneg] at hy_eq; linarith
      have hmin : IsLocalMin e y := Filter.Eventually.mono hnhds fun t ht ↦ by
        rw [hey]; linarith [(abs_le.mp (hbound t ht)).1]
      exact hmin.deriv_eq_zero
  linarith

private lemma deriv_phase_poly_identity {m : ℕ} {a b : Fin m → ℝ} (ha : ∀ k, a k ≠ 0)
    {ω : ℝ} (hω0 : 0 < ω) {g : ℝ → ℝ}
    (hg_deriv : ∀ x : ℝ, deriv g x = ∑ k : Fin m, 2 * a k / (a k ^ 2 + (x - b k) ^ 2)) :
    ∃ Q P : ℝ[X],
      Q.Monic ∧ Q.natDegree = 2 * m ∧ (∀ x : ℝ, 0 < Q.eval x) ∧
      P ≠ 0 ∧ P.natDegree = 2 * m ∧ P.leadingCoeff = ω ∧
      (∀ x : ℝ, P.eval x = (ω - deriv g x) * Q.eval x) := by
  set fk : Fin m → ℝ[X] := fun k ↦
    Polynomial.C (a k ^ 2) + (Polynomial.X - Polynomial.C (b k)) ^ 2
  have hfk_eq : ∀ k : Fin m, fk k = Polynomial.X ^ 2 +
      (Polynomial.C (-(2 * b k)) * Polynomial.X + Polynomial.C (a k ^ 2 + b k ^ 2)) :=
    fun k ↦ by dsimp [fk]; simp only [map_add, map_neg, map_mul, map_ofNat, map_pow]; ring
  have hfk_rem_lt : ∀ k : Fin m,
      (Polynomial.C (-(2 * b k)) * Polynomial.X +
        Polynomial.C (a k ^ 2 + b k ^ 2)).degree < (2 : WithBot ℕ) := fun k ↦ by
    refine (Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · exact (Polynomial.degree_C_mul_X_le _).trans_lt (by norm_cast)
    · exact Polynomial.degree_C_le.trans_lt (by norm_cast)
  have hfk_monic : ∀ k : Fin m, (fk k).Monic := fun k ↦ by
    rw [hfk_eq k]; exact Polynomial.monic_X_pow_add (hfk_rem_lt k)
  have hfk_deg : ∀ k : Fin m, (fk k).natDegree = 2 := fun k ↦ by
    rw [hfk_eq k, Polynomial.natDegree_add_eq_left_of_degree_lt]
    · exact Polynomial.natDegree_X_pow 2
    · rw [Polynomial.degree_X_pow]; exact hfk_rem_lt k
  set Q : ℝ[X] := ∏ k : Fin m, fk k
  have hQ_monic : Q.Monic := Polynomial.monic_prod_of_monic _ _ fun k _ ↦ hfk_monic k
  have hQ_deg : Q.natDegree = 2 * m := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun k _ ↦ hfk_monic k]
    simp only [hfk_deg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
  have hQ_pos : ∀ x : ℝ, 0 < Q.eval x := fun x ↦ by
    rw [Polynomial.eval_prod]
    refine Finset.prod_pos fun k _ ↦ ?_
    simp only [fk, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_C, Polynomial.eval_X]
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (ha k)) (sq_nonneg _)
  set N_poly : ℝ[X] := ∑ k : Fin m,
    Polynomial.C (2 * a k) * ∏ j ∈ Finset.univ.erase k, fk j
  set P : ℝ[X] := Polynomial.C ω * Q - N_poly
  have hP_eval : ∀ x : ℝ, P.eval x = (ω - deriv g x) * Q.eval x := fun x ↦ by
    have hN_eval : N_poly.eval x = deriv g x * Q.eval x := by
      simp only [N_poly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_prod, hg_deriv x, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hQ_split : Q.eval x = (fk k).eval x * ∏ j ∈ Finset.univ.erase k, (fk j).eval x := by
        rw [Polynomial.eval_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
      have hfk_x : (fk k).eval x = a k ^ 2 + (x - b k) ^ 2 := by simp [fk]
      have hfk_ne : a k ^ 2 + (x - b k) ^ 2 ≠ 0 :=
        (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (ha k)) (sq_nonneg _)).ne'
      rw [hQ_split, hfk_x]; field_simp [hfk_ne]
    simp only [P, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, hN_eval]; ring
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have hQ1 : Q = 1 := by simp [Q]
    have hN0 : N_poly = 0 := by simp [N_poly]
    have hP_eq : P = Polynomial.C ω := by simp [P, hQ1, hN0]
    exact ⟨Q, P, hQ_monic, hQ_deg, hQ_pos, by rw [hP_eq]; exact Polynomial.C_ne_zero.mpr hω0.ne',
      by simp [hP_eq], by simp [hP_eq], hP_eval⟩
  · have hN_deg_lt : N_poly.natDegree < 2 * m := by
      refine (Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ ↦ ?_).trans_lt
        (show 2 * (m - 1) < 2 * m by omega)
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ ↦ hfk_monic j]
      simp only [hfk_deg, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k),
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      omega
    have hCωQ_deg : (Polynomial.C ω * Q).natDegree = 2 * m := by
      rw [Polynomial.natDegree_C_mul hω0.ne', hQ_deg]
    have hP_nat : P.natDegree = 2 * m := by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (hCωQ_deg ▸ hN_deg_lt), hCωQ_deg]
    have hP0 : P ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hP_nat; omega
    have hP_lead : P.leadingCoeff = ω := by
      rw [← Polynomial.coeff_natDegree, hP_nat, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
        ← hQ_deg, Polynomial.coeff_natDegree, hQ_monic.leadingCoeff, mul_one, hQ_deg,
        Polynomial.coeff_eq_zero_of_natDegree_lt hN_deg_lt, sub_zero]
    exact ⟨Q, P, hQ_monic, hQ_deg, hQ_pos, hP0, hP_nat, hP_lead, hP_eval⟩

private lemma card_roots_deriv_eq_le {P Q : ℝ[X]} (hP0 : P ≠ 0) {ω : ℝ} {g : ℝ → ℝ}
    (hP_eval : ∀ x : ℝ, P.eval x = (ω - deriv g x) * Q.eval x)
    (S : Finset ℝ) (hS : ∀ x ∈ S, deriv g x = ω) :
    S.card ≤ P.natDegree := by
  have hsub : S ⊆ P.roots.toFinset := fun x hx ↦ by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def, hP_eval x,
      hS x hx, sub_self, zero_mul]
  exact (Finset.card_le_card hsub).trans
    ((Multiset.toFinset_card_le P.roots).trans (Polynomial.card_roots' P))

/-! ### Full equioscillation and interpolation theorem -/

private lemma mem_subinterval_of_mem_Icc {N : ℕ} {η : Fin (N + 2) → ℝ}
    (hmono : StrictMono η) {t : ℝ} (ht : t ∈ Set.Icc (η 0) (η (Fin.last (N + 1)))) :
    ∃ j : Fin (N + 1), t ∈ Set.Icc (η j.castSucc) (η j.succ) := by
  induction N with
  | zero => exact ⟨0, ht⟩
  | succ N ih =>
    by_cases hle : t ≤ η (Fin.last (N + 1)).castSucc
    · obtain ⟨j, hj⟩ := ih (η := fun k ↦ η k.castSucc)
        (fun a b hab ↦ hmono (Fin.castSucc_lt_castSucc_iff.mpr hab)) ⟨ht.1, hle⟩
      exact ⟨j.castSucc, by simpa [Fin.castSucc_succ] using hj⟩
    · push Not at hle
      exact ⟨Fin.last (N + 1), ⟨hle.le, by simpa using ht.2⟩⟩

/-- Full equioscillation, strict monotonicity, and interpolation characterization of any unitary
best approximant $r \in \mathcal{U}_n$ on $\mathrm{i}[-1, 1]$ for $\omega \in (0, (n + 1)\pi)$. -/
theorem exists_equioscillation_of_isUnitaryBestApproximant (n : ℕ) {ω : ℝ}
    (hω0 : 0 < ω) (hω : ω < ((n : ℝ) + 1) * Real.pi) {r : RatFunc ℂ}
    (hr : IsUnitaryBestApproximant n ω r) :
    ∃ (p : ℂ[X]) (g : ℝ → ℝ) (α : ℝ) (η : Fin (2 * n + 2) → ℝ) (x : Fin (2 * n + 1) → ℝ),
      p.natDegree = n ∧ p ≠ 0 ∧ (∀ t : ℝ, p.eval (Complex.I * (t : ℂ)) ≠ 0) ∧
      IsCoprime (paraConj p) p ∧
      r = algebraMap ℂ[X] (RatFunc ℂ) (paraConj p) / algebraMap ℂ[X] (RatFunc ℂ) p ∧
      ContDiff ℝ ⊤ g ∧
      (∀ t : ℝ, ratEval r (Complex.I * (t : ℂ)) = Complex.exp (Complex.I * (g t : ℂ))) ∧
      α = sSup ((fun t : ℝ ↦ |g t - ω * t|) '' Set.Icc (-1 : ℝ) 1) ∧
      α ∈ Set.Ioo 0 Real.pi ∧
      unitaryError n ω = 2 * Real.sin (α / 2) ∧
      StrictMono η ∧ η 0 = -1 ∧ η (Fin.last (2 * n + 1)) = 1 ∧
      (∀ j : Fin (2 * n + 2), g (η j) - ω * η j = (-1 : ℝ) ^ (j : ℕ) * α) ∧
      (∀ j : Fin (2 * n + 2),
        ‖ratEval r (Complex.I * (η j : ℂ)) - expScaled ω (Complex.I * (η j : ℂ))‖ =
          unitaryError n ω) ∧
      (∀ t ∈ Set.Icc (-1 : ℝ) 1,
        ‖ratEval r (Complex.I * (t : ℂ)) - expScaled ω (Complex.I * (t : ℂ))‖ =
          unitaryError n ω ↔ t ∈ Set.range η) ∧
      (∀ j : Fin (2 * n + 1),
        (Even (j : ℕ) → StrictAntiOn (fun t ↦ g t - ω * t) (Set.Icc (η j.castSucc) (η j.succ))) ∧
        (Odd (j : ℕ) → StrictMonoOn (fun t ↦ g t - ω * t) (Set.Icc (η j.castSucc) (η j.succ)))) ∧
      (∀ j : Fin (2 * n + 1), x j ∈ Set.Ioo (η j.castSucc) (η j.succ)) ∧
      (∀ j : Fin (2 * n + 1), g (x j) = ω * x j) ∧
      (∀ j : Fin (2 * n + 1),
        ratEval r (Complex.I * (x j : ℂ)) = expScaled ω (Complex.I * (x j : ℂ))) ∧
      (∀ j : Fin (2 * n + 1), ∀ t ∈ Set.Icc (η j.castSucc) (η j.succ), g t = ω * t → t = x j) ∧
      (∀ t ∈ Set.Ico (-1 : ℝ) (x 0),
        ‖ratEval r (Complex.I * (t : ℂ)) - expScaled ω (Complex.I * (t : ℂ))‖ ≤
          ‖ratEval r (Complex.I * (η 0 : ℂ)) - expScaled ω (Complex.I * (η 0 : ℂ))‖) ∧
      (∀ j : Fin (2 * n), ∀ t ∈ Set.Ioo (x j.castSucc) (x j.succ),
        ‖ratEval r (Complex.I * (t : ℂ)) - expScaled ω (Complex.I * (t : ℂ))‖ ≤
          ‖ratEval r (Complex.I * (η j.succ.castSucc : ℂ)) -
            expScaled ω (Complex.I * (η j.succ.castSucc : ℂ))‖) ∧
      (∀ t ∈ Set.Ioc (x (Fin.last (2 * n))) 1,
        ‖ratEval r (Complex.I * (t : ℂ)) - expScaled ω (Complex.I * (t : ℂ))‖ ≤
          ‖ratEval r (Complex.I * (η (Fin.last (2 * n + 1)) : ℂ)) -
            expScaled ω (Complex.I * (η (Fin.last (2 * n + 1)) : ℂ))‖) := by
  obtain ⟨p, g, a, b, hp_deg, hp0, hp_imag, hcop, hr_eq, hg_smooth, ha_ne, hrat_g, _,
    hg_deriv, hα_mem, hu_sin, halt_base, halt_ext⟩ :=
    exists_smooth_phase_and_alternation_of_isUnitaryBestApproximant n hω0 hω hr
  set α := sSup ((fun t : ℝ ↦ |g t - ω * t|) '' Set.Icc (-1 : ℝ) 1)
  have hcont_abs : ContinuousOn (fun t : ℝ ↦ |g t - ω * t|) (Set.Icc (-1 : ℝ) 1) :=
    (hg_smooth.continuous.sub (continuous_const.mul continuous_id)).abs.continuousOn
  have hbound_α : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |g t - ω * t| ≤ α := fun t ht ↦
    le_csSup (isCompact_Icc.bddAbove_image hcont_abs) ⟨t, ht, rfl⟩
  obtain ⟨Q, P, _, _, hQ_pos, hP0, hP_deg, hP_lead, hP_eval⟩ :=
    deriv_phase_poly_identity ha_ne hω0 hg_deriv
  have hp_eq_n : p.natDegree = n := by
    by_contra hne_n
    obtain ⟨η_e, σ_e, hmono_e, hmem_e, hσ_e, halt_e⟩ :=
      halt_ext (lt_of_le_of_ne hp_deg hne_n)
    let emb : Fin (2 * p.natDegree + 1) ↪ ℝ :=
      ⟨fun k ↦ η_e ⟨(k : ℕ) + 1, by omega⟩, fun a b hab ↦
        Fin.ext (by have := Fin.mk.inj (hmono_e.injective hab); omega)⟩
    let S : Finset ℝ := Finset.univ.map emb
    have hS_deriv : ∀ t ∈ S, deriv g t = ω := by
      rw [Finset.forall_mem_map]
      intro k _
      set idx : Fin (2 * p.natDegree + 3) := ⟨(k : ℕ) + 1, by omega⟩
      have hk_ioo : η_e idx ∈ Set.Ioo (-1 : ℝ) 1 :=
        ⟨lt_of_le_of_lt (hmem_e 0).1 (hmono_e (by simp [idx, Fin.lt_def])),
          lt_of_lt_of_le (hmono_e (by simp [idx, Fin.lt_def]; omega :
            idx < Fin.last (2 * p.natDegree + 2))) (hmem_e _).2⟩
      have hk_abs : |g (η_e idx) - ω * η_e idx| = α := by
        rw [halt_e idx, abs_mul, abs_mul,
          show |σ_e| = 1 by rcases hσ_e with rfl | rfl <;> simp,
          abs_pow, abs_neg, abs_one, one_pow, one_mul, one_mul, abs_of_pos hα_mem.1]
      exact deriv_eq_omega_at_interior_extremum hg_smooth hbound_α hk_ioo hk_abs
    have hle := card_roots_deriv_eq_le hP0 hP_eval S hS_deriv
    have hS_card : S.card = 2 * p.natDegree + 1 := by simp [S]
    omega
  rw [hp_eq_n] at hP_deg halt_base
  obtain ⟨η, σ, hη_mono, hη_mem, hσ, halt⟩ := halt_base
  have hη_abs : ∀ j : Fin (2 * n + 2), |g (η j) - ω * η j| = α := fun j ↦ by
    rw [halt j, abs_mul, abs_mul, show |σ| = 1 by rcases hσ with rfl | rfl <;> simp,
      abs_pow, abs_neg, abs_one, one_pow, one_mul, one_mul, abs_of_pos hα_mem.1]
  have hη0 : η 0 = -1 := by
    by_contra hne0
    have hgt : -1 < η 0 := lt_of_le_of_ne (hη_mem 0).1 (Ne.symm hne0)
    let S : Finset ℝ := Finset.univ.map
      ⟨fun k : Fin (2 * n + 1) ↦ η k.castSucc, hη_mono.injective.comp (Fin.castSucc_injective _)⟩
    have hS_deriv : ∀ t ∈ S, deriv g t = ω := by
      rw [Finset.forall_mem_map]; intro k _
      exact deriv_eq_omega_at_interior_extremum hg_smooth hbound_α
        ⟨lt_of_lt_of_le hgt (hη_mono.monotone (Fin.zero_le _)),
          lt_of_lt_of_le (hη_mono (Fin.castSucc_lt_last k)) (hη_mem _).2⟩
        (hη_abs k.castSucc)
    have hle := card_roots_deriv_eq_le hP0 hP_eval S hS_deriv
    have hS_card : S.card = 2 * n + 1 := by simp [S]
    omega
  have hη_last : η (Fin.last (2 * n + 1)) = 1 := by
    by_contra hnel
    have hlt : η (Fin.last (2 * n + 1)) < 1 := lt_of_le_of_ne (hη_mem _).2 hnel
    let S : Finset ℝ := Finset.univ.map
      ⟨fun k : Fin (2 * n + 1) ↦ η k.succ, hη_mono.injective.comp (Fin.succ_injective _)⟩
    have hS_deriv : ∀ t ∈ S, deriv g t = ω := by
      rw [Finset.forall_mem_map]; intro k _
      exact deriv_eq_omega_at_interior_extremum hg_smooth hbound_α
        ⟨lt_of_le_of_lt (hη_mem 0).1 (hη_mono (Fin.succ_pos k)),
          lt_of_le_of_lt (hη_mono.monotone (Fin.le_last _)) hlt⟩
        (hη_abs k.succ)
    have hle := card_roots_deriv_eq_le hP0 hP_eval S hS_deriv
    have hS_card : S.card = 2 * n + 1 := by simp [S]
    omega
  -- Factorization P(x) = ω * ∏_{i < 2n} (x - η_{i+1})
  let r_int : Fin (2 * n) → ℝ := fun i ↦ η ⟨i.1 + 1, by omega⟩
  have hr_int_mono : StrictMono r_int := fun i₁ i₂ hlt ↦
    hη_mono (Fin.mk_lt_mk.mpr (Nat.add_lt_add_right hlt 1))
  have hr_int_deriv : ∀ i : Fin (2 * n), deriv g (r_int i) = ω := fun i ↦ by
    have hi_ioo : r_int i ∈ Set.Ioo (-1 : ℝ) 1 :=
      ⟨by rw [← hη0]; exact hη_mono (Fin.mk_lt_mk.mpr (Nat.succ_pos _)),
        by rw [← hη_last]; exact hη_mono (Fin.mk_lt_mk.mpr (by omega))⟩
    exact deriv_eq_omega_at_interior_extremum hg_smooth hbound_α hi_ioo (hη_abs _)
  set R_poly : ℝ[X] := Polynomial.C ω * ∏ i : Fin (2 * n), (Polynomial.X - Polynomial.C (r_int i))
  have hP_eq_R : P = R_poly := by
    have hprod_mon : (∏ i : Fin (2 * n), (Polynomial.X - Polynomial.C (r_int i))).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
    have hprod_deg :
        (∏ i : Fin (2 * n), (Polynomial.X - Polynomial.C (r_int i))).natDegree = 2 * n := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]; simp
    have hR_deg : R_poly.natDegree = 2 * n := by
      rw [Polynomial.natDegree_C_mul hω0.ne', hprod_deg]
    have hR_lead : R_poly.leadingCoeff = ω := by
      rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hprod_mon.leadingCoeff, mul_one]
    by_contra hPR_ne
    have hD_ne : P - R_poly ≠ 0 := sub_ne_zero.mpr hPR_ne
    have hD_deg_lt : (P - R_poly).natDegree < 2 * n := by
      by_contra hge; push Not at hge
      have hcoeff0 : (P - R_poly).coeff (P - R_poly).natDegree = 0 := by
        rw [Polynomial.coeff_sub]
        rcases eq_or_lt_of_le hge with heq | hgt
        · rw [← heq, ← hP_deg, Polynomial.coeff_natDegree, hP_lead, hP_deg, ← hR_deg,
            Polynomial.coeff_natDegree, hR_lead, sub_self]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hP_deg ▸ hgt),
            Polynomial.coeff_eq_zero_of_natDegree_lt (hR_deg ▸ hgt), sub_self]
      exact Polynomial.leadingCoeff_ne_zero.mpr hD_ne hcoeff0
    let S_r : Finset ℝ := Finset.univ.map ⟨r_int, hr_int_mono.injective⟩
    have hsub_r : S_r ⊆ (P - R_poly).roots.toFinset := by
      rw [Finset.subset_iff, Finset.forall_mem_map]
      intro i _
      rw [Function.Embedding.coeFn_mk, Multiset.mem_toFinset, Polynomial.mem_roots hD_ne,
        Polynomial.IsRoot.def, Polynomial.eval_sub, hP_eval (r_int i), hr_int_deriv i, sub_self,
        zero_mul, zero_sub, neg_eq_zero]
      simp only [R_poly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
      exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) (by simp))
    have hcard_le : S_r.card ≤ (P - R_poly).natDegree :=
      (Finset.card_le_card hsub_r).trans
        ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _))
    have hSr_card : S_r.card = 2 * n := by simp [S_r]
    omega
  set e : ℝ → ℝ := fun t ↦ g t - ω * t
  have he_cont : Continuous e := hg_smooth.continuous.sub (continuous_const.mul continuous_id)
  have he_deriv_sign : ∀ (j : Fin (2 * n + 1)) (t : ℝ),
      t ∈ Set.Ioo (η j.castSucc) (η j.succ) → (-1 : ℝ) ^ (j : ℕ) * deriv e t < 0 := by
    intro j t ht
    have hderiv_t : deriv e t = deriv g t - ω := by
      have hd : HasDerivAt e (deriv g t - ω * 1) t :=
        ((hg_smooth.differentiable (by decide)).differentiableAt (x := t)).hasDerivAt.sub
          ((hasDerivAt_id t).const_mul ω)
      simpa [mul_one] using hd.deriv
    have hP_sign : 0 < (-1 : ℝ) ^ (j : ℕ) * P.eval t := by
      rw [hP_eq_R]
      simp only [R_poly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
        Polynomial.eval_sub, Polynomial.eval_X]
      have hfac_sign : ∀ i : Fin (2 * n),
          t - r_int i = (if (i : ℕ) < (j : ℕ) then (1 : ℝ) else -1) * |t - r_int i| ∧
            0 < |t - r_int i| := fun i ↦ by
        by_cases hij : (i : ℕ) < (j : ℕ)
        · have hlt_t : r_int i < t :=
            lt_of_le_of_lt (hη_mono.monotone (by simp [Fin.le_iff_val_le_val]; omega)) ht.1
          rw [ite_eq_left hij, one_mul, abs_of_pos (sub_pos.mpr hlt_t)]
          exact ⟨rfl, sub_pos.mpr hlt_t⟩
        · have hgt_t : t < r_int i :=
            lt_of_lt_of_le ht.2 (hη_mono.monotone (by simp [Fin.le_iff_val_le_val]; omega))
          rw [ite_eq_right hij, abs_of_neg (sub_neg.mpr hgt_t)]
          exact ⟨by ring, neg_pos.mpr (sub_neg.mpr hgt_t)⟩
      have hprod_split : (∏ i : Fin (2 * n), (t - r_int i)) =
          (∏ i : Fin (2 * n), if (i : ℕ) < (j : ℕ) then (1 : ℝ) else -1) *
            ∏ i : Fin (2 * n), |t - r_int i| := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ ↦ (hfac_sign i).1
      have hsign_prod :
          (-1 : ℝ) ^ (j : ℕ) * (∏ i : Fin (2 * n), if (i : ℕ) < (j : ℕ) then (1 : ℝ) else -1) =
            1 := by
        have hcard_ge : (Finset.univ.filter fun i : Fin (2 * n) ↦ ¬ (i : ℕ) < (j : ℕ)).card =
            2 * n - (j : ℕ) := by
          have hlt_card : (Finset.univ.filter fun i : Fin (2 * n) ↦ (i : ℕ) < (j : ℕ)).card =
              (j : ℕ) := by
            have hj_le : (j : ℕ) ≤ 2 * n := Nat.lt_succ_iff.mp j.isLt
            have heq : (Finset.univ.filter fun i : Fin (2 * n) ↦ (i : ℕ) < (j : ℕ)) =
                Finset.univ.map (Fin.castLEEmb hj_le) := by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
                Fin.castLEEmb_apply]
              exact ⟨fun h ↦ ⟨⟨i.1, h⟩, rfl⟩, by rintro ⟨k, rfl⟩; exact k.2⟩
            rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
          have htot := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin (2 * n)))) (fun i : Fin (2 * n) ↦ (i : ℕ) < (j : ℕ))
          rw [Finset.card_univ, Fintype.card_fin, hlt_card] at htot; omega
        rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const, hcard_ge, ← pow_add,
          Nat.add_sub_of_le (Nat.lt_succ_iff.mp j.isLt), pow_mul, neg_one_sq, one_pow]
      rw [hprod_split, show (-1 : ℝ) ^ (j : ℕ) *
        (ω * ((∏ i : Fin (2 * n), if (i : ℕ) < (j : ℕ) then (1 : ℝ) else -1) *
          ∏ i : Fin (2 * n), |t - r_int i|)) =
        ω * ((-1 : ℝ) ^ (j : ℕ) *
          (∏ i : Fin (2 * n), if (i : ℕ) < (j : ℕ) then (1 : ℝ) else -1)) *
          ∏ i : Fin (2 * n), |t - r_int i| by ring, hsign_prod, mul_one]
      exact mul_pos hω0 (Finset.prod_pos fun i _ ↦ (hfac_sign i).2)
    rw [hP_eval t] at hP_sign
    have hneg_prod : (-1 : ℝ) ^ (j : ℕ) * deriv e t * Q.eval t < 0 := by
      rw [hderiv_t]; linarith
    exact neg_of_mul_neg_left hneg_prod (hQ_pos t).le
  have hmono_sub : ∀ j : Fin (2 * n + 1),
      (Even (j : ℕ) → StrictAntiOn e (Set.Icc (η j.castSucc) (η j.succ))) ∧
      (Odd (j : ℕ) → StrictMonoOn e (Set.Icc (η j.castSucc) (η j.succ))) := fun j ↦ by
    constructor
    · intro hj_even
      refine strictAntiOn_of_deriv_neg (convex_Icc _ _) he_cont.continuousOn fun t ht ↦ ?_
      rw [interior_Icc] at ht
      have h := he_deriv_sign j t ht
      rwa [hj_even.neg_one_pow, one_mul] at h
    · intro hj_odd
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) he_cont.continuousOn fun t ht ↦ ?_
      rw [interior_Icc] at ht
      have h := he_deriv_sign j t ht
      rw [hj_odd.neg_one_pow] at h; linarith
  have hσ_one : σ = 1 := by
    let j0 : Fin (2 * n + 1) := 0
    have hanti0 := (hmono_sub j0).1 ⟨0, rfl⟩
    have hlt01 : e (η j0.succ) < e (η j0.castSucc) :=
      hanti0 (Set.left_mem_Icc.mpr (hη_mono j0.castSucc_lt_succ).le)
        (Set.right_mem_Icc.mpr (hη_mono j0.castSucc_lt_succ).le) (hη_mono j0.castSucc_lt_succ)
    change g (η j0.succ) - ω * η j0.succ < g (η j0.castSucc) - ω * η j0.castSucc at hlt01
    rw [halt j0.succ, halt j0.castSucc, Fin.val_succ, Fin.val_castSucc,
      show (j0 : ℕ) = 0 from rfl] at hlt01
    norm_num at hlt01
    rcases hσ with rfl | rfl
    · rfl
    · exfalso; linarith [hα_mem.1]
  have halt_clean : ∀ j : Fin (2 * n + 2), g (η j) - ω * η j = (-1 : ℝ) ^ (j : ℕ) * α := fun j ↦ by
    rw [halt j, hσ_one, one_mul]
  have hnorm_eq_sin : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      ‖ratEval r (Complex.I * (t : ℂ)) - expScaled ω (Complex.I * (t : ℂ))‖ =
        2 * Real.sin (|g t - ω * t| / 2) := fun t ht ↦ by
    rw [hrat_g t, show expScaled ω (Complex.I * (t : ℂ)) =
      Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ)) by rw [expScaled_imag]; push_cast; ring_nf,
      norm_exp_I_sub_eq_two_sin ((hbound_α t ht).trans hα_mem.2.le)]
  have hnorm_le_err : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      ‖ratEval r (Complex.I * (t : ℂ)) - expScaled ω (Complex.I * (t : ℂ))‖ ≤
        unitaryError n ω := fun t ht ↦ by
    rw [hnorm_eq_sin t ht, hu_sin]
    exact two_sin_half_strictMonoOn.monotoneOn
      ⟨abs_nonneg _, (hbound_α t ht).trans hα_mem.2.le⟩ ⟨hα_mem.1.le, hα_mem.2.le⟩ (hbound_α t ht)
  have hnorm_at_η : ∀ j : Fin (2 * n + 2),
      ‖ratEval r (Complex.I * (η j : ℂ)) - expScaled ω (Complex.I * (η j : ℂ))‖ =
        unitaryError n ω := fun j ↦ by
    rw [hnorm_eq_sin (η j) (hη_mem j), hη_abs j, hu_sin]
  have hextr_iff : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      ‖ratEval r (Complex.I * (t : ℂ)) - expScaled ω (Complex.I * (t : ℂ))‖ =
        unitaryError n ω ↔ t ∈ Set.range η := fun t ht ↦ by
    refine ⟨fun heq ↦ ?_, by rintro ⟨j, rfl⟩; exact hnorm_at_η j⟩
    rw [hnorm_eq_sin t ht, hu_sin] at heq
    have habs_eq : |e t| = α :=
      two_sin_half_strictMonoOn.injOn ⟨abs_nonneg _, (hbound_α t ht).trans hα_mem.2.le⟩
        ⟨hα_mem.1.le, hα_mem.2.le⟩ heq
    have ht_η : t ∈ Set.Icc (η 0) (η (Fin.last (2 * n + 1))) := by rwa [hη0, hη_last]
    obtain ⟨j, hj_mem⟩ := mem_subinterval_of_mem_Icc hη_mono ht_η
    rcases eq_or_lt_of_le hj_mem.1 with rfl | hlt_l
    · exact ⟨j.castSucc, rfl⟩
    · rcases eq_or_lt_of_le hj_mem.2 with rfl | hlt_r
      · exact ⟨j.succ, rfl⟩
      · exfalso
        have hl_mem : η j.castSucc ∈ Set.Icc (η j.castSucc) (η j.succ) :=
          Set.left_mem_Icc.mpr (hlt_l.trans hlt_r).le
        have hr_mem : η j.succ ∈ Set.Icc (η j.castSucc) (η j.succ) :=
          Set.right_mem_Icc.mpr (hlt_l.trans hlt_r).le
        rcases Nat.even_or_odd (j : ℕ) with hj_ev | hj_od
        · have hanti := (hmono_sub j).1 hj_ev
          have h1 : e t < α := by
            have := hanti hl_mem hj_mem hlt_l
            rwa [show e (η j.castSucc) = α by
              dsimp [e]; rw [halt_clean, Fin.val_castSucc, hj_ev.neg_one_pow, one_mul]] at this
          have h2 : -α < e t := by
            have := hanti hj_mem hr_mem hlt_r
            rwa [show e (η j.succ) = -α by
              dsimp [e]; rw [halt_clean, Fin.val_succ, pow_succ, hj_ev.neg_one_pow]; ring] at this
          linarith [abs_lt.mpr ⟨h2, h1⟩]
        · have hmon := (hmono_sub j).2 hj_od
          have h1 : -α < e t := by
            have := hmon hl_mem hj_mem hlt_l
            rwa [show e (η j.castSucc) = -α by
              dsimp [e]; rw [halt_clean, Fin.val_castSucc, hj_od.neg_one_pow]; ring] at this
          have h2 : e t < α := by
            have := hmon hj_mem hr_mem hlt_r
            rwa [show e (η j.succ) = α by
              dsimp [e]; rw [halt_clean, Fin.val_succ, pow_succ, hj_od.neg_one_pow]; ring] at this
          linarith [abs_lt.mpr ⟨h1, h2⟩]
  -- Unique interpolation nodes x_j ∈ (η_j, η_{j+1})
  have hex_x : ∀ j : Fin (2 * n + 1),
      ∃ xj ∈ Set.Ioo (η j.castSucc) (η j.succ), e xj = 0 := fun j ↦ by
    have hle_j : η j.castSucc ≤ η j.succ := (hη_mono j.castSucc_lt_succ).le
    rcases Nat.even_or_odd (j : ℕ) with hj_ev | hj_od
    · refine intermediate_value_Ioo' hle_j he_cont.continuousOn ⟨?_, ?_⟩
      · dsimp [e]; rw [halt_clean, Fin.val_succ, pow_succ, hj_ev.neg_one_pow]; linarith [hα_mem.1]
      · dsimp [e]; rw [halt_clean, Fin.val_castSucc, hj_ev.neg_one_pow]; linarith [hα_mem.1]
    · refine intermediate_value_Ioo hle_j he_cont.continuousOn ⟨?_, ?_⟩
      · dsimp [e]; rw [halt_clean, Fin.val_castSucc, hj_od.neg_one_pow]; linarith [hα_mem.1]
      · dsimp [e]; rw [halt_clean, Fin.val_succ, pow_succ, hj_od.neg_one_pow]; linarith [hα_mem.1]
  choose x hx_ioo hx_zero using hex_x
  have hx_eq_ωx : ∀ j : Fin (2 * n + 1), g (x j) = ω * x j := fun j ↦ sub_eq_zero.mp (hx_zero j)
  have hx_interp : ∀ j : Fin (2 * n + 1),
      ratEval r (Complex.I * (x j : ℂ)) = expScaled ω (Complex.I * (x j : ℂ)) := fun j ↦ by
    rw [hrat_g (x j), hx_eq_ωx j, expScaled_imag]; push_cast; ring_nf
  have hx_uniq : ∀ (j : Fin (2 * n + 1)) (t : ℝ),
      t ∈ Set.Icc (η j.castSucc) (η j.succ) → g t = ω * t → t = x j := by
    intro j t ht hgt
    have het : e t = e (x j) := by rw [hx_zero j]; exact sub_eq_zero.mpr hgt
    have hxj_icc : x j ∈ Set.Icc (η j.castSucc) (η j.succ) := Set.Ioo_subset_Icc_self (hx_ioo j)
    rcases Nat.even_or_odd (j : ℕ) with hj_ev | hj_od
    · exact ((hmono_sub j).1 hj_ev).injOn ht hxj_icc het
    · exact ((hmono_sub j).2 hj_od).injOn ht hxj_icc het
  refine ⟨p, g, α, η, x, hp_eq_n, hp0, hp_imag, hcop, hr_eq, hg_smooth, hrat_g, rfl, hα_mem,
    hu_sin, hη_mono, hη0, hη_last, halt_clean, hnorm_at_η, hextr_iff, hmono_sub, hx_ioo,
    hx_eq_ωx, hx_interp, hx_uniq, fun t ht ↦ ?_, fun j t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [hnorm_at_η 0]
    exact hnorm_le_err t ⟨ht.1, ht.2.le.trans ((hx_ioo 0).2.le.trans (hη_mem _).2)⟩
  · rw [hnorm_at_η j.succ.castSucc]
    exact hnorm_le_err t
      ⟨(hη_mem _).1.trans ((hx_ioo j.castSucc).1.le.trans ht.1.le),
        ht.2.le.trans ((hx_ioo j.succ).2.le.trans (hη_mem _).2)⟩
  · rw [hnorm_at_η (Fin.last (2 * n + 1))]
    exact hnorm_le_err t ⟨(hη_mem _).1.trans ((hx_ioo _).1.le.trans ht.1.le), ht.2⟩

/-! ### Uniqueness of the unitary best approximant for $\omega \in (0, (n + 1)\pi)$ -/

private lemma sq_X_sub_C_dvd_of_eval_and_deriv_eq_zero {F : ℂ[X]} {z₀ : ℂ}
    (h0 : F.eval z₀ = 0) (hd0 : (Polynomial.derivative F).eval z₀ = 0) :
    (Polynomial.X - Polynomial.C z₀) ^ 2 ∣ F := by
  obtain ⟨Q₁, hQ₁⟩ := Polynomial.dvd_iff_isRoot.mpr h0
  have hd_eq : Polynomial.derivative F =
      Q₁ + (Polynomial.X - Polynomial.C z₀) * Polynomial.derivative Q₁ := by
    rw [hQ₁, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, one_mul]
  have hQ₁_0 : Q₁.eval z₀ = 0 := by
    have := congrArg (Polynomial.eval z₀) hd_eq
    simp only [hd0, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero] at this
    exact this.symm
  obtain ⟨Q₂, hQ₂⟩ := Polynomial.dvd_iff_isRoot.mpr hQ₁_0
  exact ⟨Q₂, by rw [hQ₁, hQ₂, sq, mul_assoc]⟩

private lemma hasDerivAt_poly_imag (P : ℂ[X]) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ P.eval (Complex.I * (s : ℂ)))
      (Complex.I * (Polynomial.derivative P).eval (Complex.I * (t : ℂ))) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ)) Complex.I t := by
    simpa [mul_one] using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I
  simpa [Function.comp_def, smul_eq_mul] using (P.hasDerivAt (Complex.I * (t : ℂ))).scomp t hlin

/-- Uniqueness of the unitary best approximant in $\mathcal{U}_n$ for every frequency
$\omega \in (0, (n + 1)\pi)$. -/
theorem eq_of_isUnitaryBestApproximant_of_lt {n : ℕ} {ω : ℝ}
    (hω0 : 0 < ω) (hω : ω < ((n : ℝ) + 1) * Real.pi) {r₁ r₂ : RatFunc ℂ}
    (hr₁ : IsUnitaryBestApproximant n ω r₁) (hr₂ : IsUnitaryBestApproximant n ω r₂) :
    r₁ = r₂ := by
  obtain ⟨p₁, g₁, α₁, η, _, hp₁_deg, hp₁_0, hp₁_imag, _, hr₁_eq, hg₁_smooth, hrat₁, hα₁_def,
    hα₁_mem, hu_sin₁, hη_mono, hη0, hη_last, halt₁, -, -, -, -, -, -, -, -, -, -⟩ :=
    exists_equioscillation_of_isUnitaryBestApproximant n hω0 hω hr₁
  obtain ⟨p₂, g₂, α₂, _, _, hp₂_deg, hp₂_0, hp₂_imag, _, hr₂_eq, hg₂_smooth, hrat₂, hα₂_def,
    hα₂_mem, hu_sin₂, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ :=
    exists_equioscillation_of_isUnitaryBestApproximant n hω0 hω hr₂
  have hα_eq : α₁ = α₂ :=
    two_sin_half_strictMonoOn.injOn ⟨hα₁_mem.1.le, hα₁_mem.2.le⟩ ⟨hα₂_mem.1.le, hα₂_mem.2.le⟩
      (hu_sin₁.symm.trans hu_sin₂)
  subst hα_eq
  have hcont₂ : ContinuousOn (fun t : ℝ ↦ |g₂ t - ω * t|) (Set.Icc (-1 : ℝ) 1) :=
    (hg₂_smooth.continuous.sub (continuous_const.mul continuous_id)).abs.continuousOn
  have hbound₂ : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |g₂ t - ω * t| ≤ α₁ := fun t ht ↦ by
    rw [hα₂_def]; exact le_csSup (isCompact_Icc.bddAbove_image hcont₂) ⟨t, ht, rfl⟩
  have hbound₁ : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |g₁ t - ω * t| ≤ α₁ := fun t ht ↦ by
    rw [hα₁_def]
    exact le_csSup (isCompact_Icc.bddAbove_image
      (hg₁_smooth.continuous.sub (continuous_const.mul continuous_id)).abs.continuousOn)
      ⟨t, ht, rfl⟩
  have hη_mem : ∀ j : Fin (2 * n + 2), η j ∈ Set.Icc (-1 : ℝ) 1 := fun j ↦
    ⟨by rw [← hη0]; exact hη_mono.monotone (Fin.zero_le j),
      by rw [← hη_last]; exact hη_mono.monotone (Fin.le_last j)⟩
  set d : ℝ → ℝ := fun t ↦ g₁ t - g₂ t
  have hd_cont : Continuous d := hg₁_smooth.continuous.sub hg₂_smooth.continuous
  have hd_alt : ∀ j : Fin (2 * n + 2), 0 ≤ (-1 : ℝ) ^ (j : ℕ) * d (η j) := fun j ↦ by
    have hsq1 : ((-1 : ℝ) ^ (j : ℕ)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    have h1 : (-1 : ℝ) ^ (j : ℕ) * (g₁ (η j) - ω * η j) = α₁ := by
      rw [halt₁ j, ← mul_assoc, ← sq, hsq1, one_mul]
    have h2 : (-1 : ℝ) ^ (j : ℕ) * (g₂ (η j) - ω * η j) ≤ α₁ :=
      (le_abs_self _).trans (by
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        exact hbound₂ (η j) (hη_mem j))
    have hsplit : (-1 : ℝ) ^ (j : ℕ) * d (η j) =
        (-1 : ℝ) ^ (j : ℕ) * (g₁ (η j) - ω * η j) -
          (-1 : ℝ) ^ (j : ℕ) * (g₂ (η j) - ω * η j) := by dsimp [d]; ring
    linarith
  set F : ℂ[X] := p₁ * paraConj p₂ - paraConj p₁ * p₂
  have hF_deg : F.natDegree ≤ 2 * n := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact Polynomial.natDegree_mul_le.trans (by rw [natDegree_paraConj, hp₁_deg, hp₂_deg]; omega)
    · exact Polynomial.natDegree_mul_le.trans (by rw [natDegree_paraConj, hp₁_deg, hp₂_deg]; omega)
  have hF_imag : ∀ t : ℝ, F.eval (Complex.I * (t : ℂ)) =
      (p₁.eval (Complex.I * (t : ℂ)) * p₂.eval (Complex.I * (t : ℂ))) *
        (Complex.exp (Complex.I * (g₂ t : ℂ)) - Complex.exp (Complex.I * (g₁ t : ℂ))) := fun t ↦ by
    have hr₁_t := hrat₁ t
    rw [hr₁_eq, ratEval_div_algebraMap_of_eval_ne_zero (hp₁_imag t)] at hr₁_t
    have hr₂_t := hrat₂ t
    rw [hr₂_eq, ratEval_div_algebraMap_of_eval_ne_zero (hp₂_imag t)] at hr₂_t
    rw [← hr₁_t, ← hr₂_t]
    simp only [F, Polynomial.eval_sub, Polynomial.eval_mul]
    have h1 := hp₁_imag t; have h2 := hp₂_imag t
    field_simp [h1, h2]
  have hF_root_of_d : ∀ t : ℝ, d t = 0 → F.eval (Complex.I * (t : ℂ)) = 0 := fun t hdt ↦ by
    rw [hF_imag t, sub_eq_zero.mp hdt, sub_self, mul_zero]
  have hF_double_of_int : ∀ k : Fin (2 * n + 2),
      k ≠ 0 → k ≠ Fin.last (2 * n + 1) → d (η k) = 0 →
      (Polynomial.X - Polynomial.C (Complex.I * (η k : ℂ))) ^ 2 ∣ F := by
    intro k hk0 hkl hdk
    refine sq_X_sub_C_dvd_of_eval_and_deriv_eq_zero (hF_root_of_d (η k) hdk) ?_
    have hk_ioo : η k ∈ Set.Ioo (-1 : ℝ) 1 :=
      ⟨by rw [← hη0]; exact hη_mono (Fin.pos_of_ne_zero hk0),
        by rw [← hη_last]; exact hη_mono (Fin.lt_last_iff_ne_last.mpr hkl)⟩
    have hg1_eq : g₁ (η k) = g₂ (η k) := sub_eq_zero.mp hdk
    have habs1 : |g₁ (η k) - ω * η k| = α₁ := by
      rw [halt₁ k, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hα₁_mem.1]
    have habs2 : |g₂ (η k) - ω * η k| = α₁ := by rwa [← hg1_eq]
    have hd1 : deriv g₁ (η k) = ω :=
      deriv_eq_omega_at_interior_extremum hg₁_smooth hbound₁ hk_ioo habs1
    have hd2 : deriv g₂ (η k) = ω :=
      deriv_eq_omega_at_interior_extremum hg₂_smooth hbound₂ hk_ioo habs2
    have hexp_d : ∀ (g : ℝ → ℝ), ContDiff ℝ ⊤ g →
        HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (g s : ℂ)))
          (Complex.exp (Complex.I * (g (η k) : ℂ)) *
            (Complex.I * ((deriv g (η k) : ℝ) : ℂ))) (η k) := fun g hg ↦ by
      have hg_c : HasDerivAt (fun s : ℝ ↦ (g s : ℂ)) ((deriv g (η k) : ℝ) : ℂ) (η k) :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (η k)
          (hg.differentiable (by decide)).differentiableAt.hasDerivAt
      exact (Complex.hasDerivAt_exp _).comp (η k) (hg_c.const_mul Complex.I)
    have hB_deriv : HasDerivAt
        (fun s : ℝ ↦ Complex.exp (Complex.I * (g₂ s : ℂ)) - Complex.exp (Complex.I * (g₁ s : ℂ)))
        0 (η k) := by
      have hsub := (hexp_d g₂ hg₂_smooth).sub (hexp_d g₁ hg₁_smooth)
      rwa [hg1_eq, hd1, hd2, sub_self] at hsub
    have hprod_d :=
      ((hasDerivAt_poly_imag p₁ (η k)).mul (hasDerivAt_poly_imag p₂ (η k))).mul hB_deriv
    have hF_d0 : HasDerivAt (fun s : ℝ ↦ F.eval (Complex.I * (s : ℂ))) 0 (η k) := by
      simpa [Pi.mul_def, hg1_eq, sub_self, ← funext hF_imag] using hprod_d
    have heq0 := (hasDerivAt_poly_imag F (η k)).unique hF_d0
    exact (mul_eq_zero.mp heq0).resolve_left Complex.I_ne_zero
  -- If F = 0, then r₁ = r₂ immediately; otherwise count roots with multiplicity ≥ 2n + 1 > 2n.
  have hF_zero : F = 0 := by
    by_contra hF_ne
    classical
    let Z_node : Finset (Fin (2 * n + 2)) := Finset.univ.filter fun k ↦ d (η k) = 0
    let I_open : Finset (Fin (2 * n + 1)) :=
      Finset.univ.filter fun j ↦ d (η j.castSucc) ≠ 0 ∧ d (η j.succ) ≠ 0
    have hex_open : ∀ j : Fin (2 * n + 1), j ∈ I_open →
        ∃ y ∈ Set.Ioo (η j.castSucc) (η j.succ), d y = 0 := by
      intro j hj
      obtain ⟨hne1, hne2⟩ := (Finset.mem_filter.mp hj).2
      have hpos1 : 0 < (-1 : ℝ) ^ (j : ℕ) * d (η j.castSucc) :=
        lt_of_le_of_ne (hd_alt j.castSucc)
          (by intro h0; exact hne1 ((mul_eq_zero.mp h0.symm).resolve_left (by positivity)))
      have hpos2 : 0 < (-1 : ℝ) ^ ((j : ℕ) + 1) * d (η j.succ) :=
        lt_of_le_of_ne (by simpa [Fin.val_succ] using hd_alt j.succ)
          (by intro h0; exact hne2 ((mul_eq_zero.mp h0.symm).resolve_left (by positivity)))
      have hmul_neg : d (η j.castSucc) * d (η j.succ) < 0 := by
        have hp := mul_pos hpos1 hpos2
        have hsq1 : ((-1 : ℝ) ^ (j : ℕ)) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
        have hrew : ((-1 : ℝ) ^ (j : ℕ) * d (η j.castSucc)) *
            ((-1 : ℝ) ^ ((j : ℕ) + 1) * d (η j.succ)) =
            -(d (η j.castSucc) * d (η j.succ)) := by
          rw [pow_succ]
          calc ((-1 : ℝ) ^ (j : ℕ) * d (η j.castSucc)) *
                ((-1 : ℝ) ^ (j : ℕ) * -1 * d (η j.succ))
              = -(((-1 : ℝ) ^ (j : ℕ)) ^ 2 * (d (η j.castSucc) * d (η j.succ))) := by ring
            _ = -(d (η j.castSucc) * d (η j.succ)) := by rw [hsq1, one_mul]
        linarith
      have hle_j : η j.castSucc ≤ η j.succ := (hη_mono j.castSucc_lt_succ).le
      rcases lt_or_gt_of_ne hne1 with hlt | hgt
      · exact intermediate_value_Ioo hle_j hd_cont.continuousOn
          ⟨hlt, pos_of_mul_neg_right hmul_neg hlt.le⟩
      · exact intermediate_value_Ioo' hle_j hd_cont.continuousOn
          ⟨neg_of_mul_neg_right hmul_neg hgt.le, hgt⟩
    let y_open : Fin (2 * n + 1) → ℝ := fun j ↦
      if hj : j ∈ I_open then (hex_open j hj).choose else 0
    have hy_mem : ∀ j ∈ I_open, y_open j ∈ Set.Ioo (η j.castSucc) (η j.succ) := fun j hj ↦ by
      dsimp only [y_open]; split_ifs; exact (hex_open j hj).choose_spec.1
    have hy_zero : ∀ j ∈ I_open, d (y_open j) = 0 := fun j hj ↦ by
      dsimp only [y_open]; split_ifs; exact (hex_open j hj).choose_spec.2
    have him_eq : ∀ {a b : ℝ}, Complex.I * (a : ℂ) = Complex.I * (b : ℂ) → a = b := fun hab ↦
      Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero hab)
    let mw : Fin (2 * n + 2) → ℕ := fun k ↦ if k = 0 ∨ k = Fin.last (2 * n + 1) then 1 else 2
    set P_open : ℂ[X] :=
      ∏ j ∈ I_open, (Polynomial.X - Polynomial.C (Complex.I * (y_open j : ℂ)))
    set P_node : ℂ[X] :=
      ∏ k ∈ Z_node, (Polynomial.X - Polynomial.C (Complex.I * (η k : ℂ))) ^ mw k
    have hopen_dvd : P_open ∣ F := by
      refine Finset.prod_dvd_of_coprime (fun j₁ hj₁ j₂ hj₂ hne ↦ ?_) fun j hj ↦
        Polynomial.dvd_iff_isRoot.mpr (hF_root_of_d _ (hy_zero j hj))
      have hne_z : Complex.I * (y_open j₁ : ℂ) ≠ Complex.I * (y_open j₂ : ℂ) := fun heq ↦ by
        have hy_eq : y_open j₁ = y_open j₂ := him_eq heq
        rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
        · linarith [(hy_mem j₁ hj₁).2, (hy_mem j₂ hj₂).1,
            hη_mono.monotone (Fin.succ_le_castSucc_iff.mpr hlt)]
        · exact hne rfl
        · linarith [(hy_mem j₂ hj₂).2, (hy_mem j₁ hj₁).1,
            hη_mono.monotone (Fin.succ_le_castSucc_iff.mpr hgt)]
      exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hne_z).isUnit
    have hnode_dvd : P_node ∣ F := by
      refine Finset.prod_dvd_of_coprime (fun k₁ _ k₂ _ hne ↦ ?_) fun k hk ↦ ?_
      · have hne_z : Complex.I * (η k₁ : ℂ) ≠ Complex.I * (η k₂ : ℂ) :=
          fun heq ↦ hne (hη_mono.injective (him_eq heq))
        exact ((Polynomial.isCoprime_X_sub_C_of_isUnit_sub
          (sub_ne_zero.mpr hne_z).isUnit).pow_left).pow_right
      · have hdk : d (η k) = 0 := (Finset.mem_filter.mp hk).2
        dsimp [mw]; split_ifs with h_end
        · rw [pow_one]; exact Polynomial.dvd_iff_isRoot.mpr (hF_root_of_d _ hdk)
        · push Not at h_end; exact hF_double_of_int k h_end.1 h_end.2 hdk
    have hcop_on : IsCoprime P_open P_node := by
      refine IsCoprime.prod_left fun j hj ↦ IsCoprime.prod_right fun k _ ↦ ?_
      have hne_z : Complex.I * (y_open j : ℂ) ≠ Complex.I * (η k : ℂ) := fun heq ↦ by
        obtain ⟨hl, hr⟩ := hy_mem j hj
        rw [him_eq heq] at hl hr
        have hk_gt : j.castSucc < k := hη_mono.lt_iff_lt.mp hl
        have hk_lt : k < j.succ := hη_mono.lt_iff_lt.mp hr
        simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hk_gt hk_lt; omega
      exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hne_z).isUnit).pow_right
    have hprod_dvd : P_open * P_node ∣ F := hcop_on.mul_dvd hopen_dvd hnode_dvd
    have hPopen_mon : P_open.Monic :=
      Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
    have hPnode_mon : P_node.Monic :=
      Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ (Polynomial.monic_X_sub_C _).pow _
    have hprod_deg : (P_open * P_node).natDegree = I_open.card + ∑ k ∈ Z_node, mw k := by
      rw [Polynomial.natDegree_mul hPopen_mon.ne_zero hPnode_mon.ne_zero,
        Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _,
        Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ (Polynomial.monic_X_sub_C _).pow _]
      simp only [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one,
        Finset.sum_const, smul_eq_mul]
    have hsum_le_2n : I_open.card + (∑ k ∈ Z_node, mw k) ≤ 2 * n := by
      rw [← hprod_deg]; exact (Polynomial.natDegree_le_of_dvd hprod_dvd hF_ne).trans hF_deg
    let I_bad : Finset (Fin (2 * n + 1)) := Finset.univ \ I_open
    have hbad_card : I_bad.card + I_open.card = 2 * n + 1 := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I_open)
      rwa [Finset.card_univ, Fintype.card_fin] at this
    have hbad_le_sum : I_bad.card ≤ ∑ k ∈ Z_node, mw k := by
      have hsub_bad : I_bad ⊆ Z_node.biUnion
          (fun k ↦ Finset.univ.filter fun j : Fin (2 * n + 1) ↦ j.castSucc = k ∨ j.succ = k) := by
        intro j hj
        rw [Finset.mem_sdiff] at hj
        have hnot : ¬ (d (η j.castSucc) ≠ 0 ∧ d (η j.succ) ≠ 0) :=
          fun h ↦ hj.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
        rw [not_and_or, not_not, not_not] at hnot
        rw [Finset.mem_biUnion]
        rcases hnot with h1 | h2
        · exact ⟨j.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩⟩
        · exact ⟨j.succ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl⟩⟩
      refine (Finset.card_le_card hsub_bad).trans ((Finset.card_biUnion_le).trans ?_)
      refine Finset.sum_le_sum fun k _ ↦ ?_
      dsimp [mw]; split_ifs with hend
      · rcases hend with rfl | rfl
        · refine Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ ↦ ?_
          rcases (Finset.mem_filter.mp hj₁).2 with h1 | h1
          · rcases (Finset.mem_filter.mp hj₂).2 with h2 | h2
            · exact Fin.castSucc_injective _ (h1.trans h2.symm)
            · exact absurd h2 (Fin.succ_ne_zero j₂)
          · exact absurd h1 (Fin.succ_ne_zero j₁)
        · refine Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ ↦ ?_
          rcases (Finset.mem_filter.mp hj₁).2 with h1 | h1
          · exact absurd h1 (Fin.castSucc_lt_last j₁).ne
          · rcases (Finset.mem_filter.mp hj₂).2 with h2 | h2
            · exact absurd h2 (Fin.castSucc_lt_last j₂).ne
            · exact Fin.succ_injective _ (h1.trans h2.symm)
      · push Not at hend
        have hk_pos : 0 < (k : ℕ) := Fin.pos_of_ne_zero hend.1
        have hk_lt : (k : ℕ) < 2 * n + 1 := Fin.lt_last_iff_ne_last.mpr hend.2
        let j_prev : Fin (2 * n + 1) := ⟨(k : ℕ) - 1, by omega⟩
        let j_curr : Fin (2 * n + 1) := ⟨(k : ℕ), hk_lt⟩
        have hsub2 : (Finset.univ.filter fun j : Fin (2 * n + 1) ↦ j.castSucc = k ∨ j.succ = k) ⊆
            {j_curr, j_prev} := fun j hj ↦ by
          rw [Finset.mem_insert, Finset.mem_singleton]
          rcases (Finset.mem_filter.mp hj).2 with h1 | h2
          · left; apply Fin.ext; simpa using congrArg Fin.val h1
          · right; apply Fin.ext
            have hk_val : (j.succ : ℕ) = (k : ℕ) := congrArg Fin.val h2
            simp only [Fin.val_succ] at hk_val; dsimp [j_prev]; omega
        exact (Finset.card_le_card hsub2).trans Finset.card_le_two
    omega
  have hpoly_eq : paraConj p₁ * p₂ = p₁ * paraConj p₂ := (sub_eq_zero.mp hF_zero).symm
  rw [hr₁_eq, hr₂_eq, div_eq_div_iff (RatFunc.algebraMap_ne_zero hp₁_0)
    (RatFunc.algebraMap_ne_zero hp₂_0), ← map_mul, ← map_mul, hpoly_eq, mul_comm]

/-- Unique existence of the unitary best approximant in $\mathcal{U}_n$ for every frequency
$\omega \in (0, (n + 1)\pi)$. -/
theorem existsUnique_isUnitaryBestApproximant_of_lt (n : ℕ) {ω : ℝ}
    (hω0 : 0 < ω) (hω : ω < ((n : ℝ) + 1) * Real.pi) :
    ∃! r : RatFunc ℂ, IsUnitaryBestApproximant n ω r := by
  obtain ⟨r, hr⟩ := exists_isUnitaryBestApproximant n ω
  exact ⟨r, hr, fun r' hr' ↦ eq_of_isUnitaryBestApproximant_of_lt hω0 hω hr' hr⟩

/-! ### Local Chebyshev approximants and Ruttan's local Kolmogorov criterion -/

/-- Predicate stating that `r` is a local Chebyshev best rational approximant of degree at most `n`
to `f : ℂ → ℂ` on $\mathrm{i}[-1, 1]$: $r \in \mathcal{R}_n$ is pole-free on $\mathrm{i}[-1, 1]$ and
minimizes $\|r - f\|_{\mathrm{i}[-1,1]}$ among all pole-free $\tilde{r} \in \mathcal{R}_n$ in an
open uniform neighborhood of `r` on $\mathrm{i}[-1, 1]$. -/
def IsLocalChebyshevApproximant (n : ℕ) (f : ℂ → ℂ) (r : RatFunc ℂ) : Prop :=
  r ∈ ratApproxClass n ∧ IsPoleFreeOn r imagUnitIcc ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ r' ∈ ratApproxClass n, IsPoleFreeOn r' imagUnitIcc →
      imagUniformNorm (fun z ↦ ratEval r' z - ratEval r z) < δ →
      imagUniformNorm (fun z ↦ ratEval r z - f z) ≤
        imagUniformNorm (fun z ↦ ratEval r' z - f z)

/-- Unfolding equation for `IsLocalChebyshevApproximant`. -/
theorem isLocalChebyshevApproximant_def (n : ℕ) (f : ℂ → ℂ) (r : RatFunc ℂ) :
    IsLocalChebyshevApproximant n f r =
      (r ∈ ratApproxClass n ∧ IsPoleFreeOn r imagUnitIcc ∧
        ∃ δ : ℝ, 0 < δ ∧ ∀ r' ∈ ratApproxClass n, IsPoleFreeOn r' imagUnitIcc →
          imagUniformNorm (fun z ↦ ratEval r' z - ratEval r z) < δ →
          imagUniformNorm (fun z ↦ ratEval r z - f z) ≤
            imagUniformNorm (fun z ↦ ratEval r' z - f z)) := by rfl

/-- Characterization of `IsLocalChebyshevApproximant`. -/
@[simp, grind =]
theorem isLocalChebyshevApproximant_iff {n : ℕ} {f : ℂ → ℂ} {r : RatFunc ℂ} :
    IsLocalChebyshevApproximant n f r ↔
      r ∈ ratApproxClass n ∧ IsPoleFreeOn r imagUnitIcc ∧
        ∃ δ : ℝ, 0 < δ ∧ ∀ r' ∈ ratApproxClass n, IsPoleFreeOn r' imagUnitIcc →
          imagUniformNorm (fun z ↦ ratEval r' z - ratEval r z) < δ →
          imagUniformNorm (fun z ↦ ratEval r z - f z) ≤
            imagUniformNorm (fun z ↦ ratEval r' z - f z) := Iff.rfl

/-- Every global Chebyshev best approximant to $\mathrm{e}^{\omega z}$ in $\mathcal{R}_n$ is a
local Chebyshev best approximant. -/
theorem IsChebyshevApproximant.isLocalChebyshevApproximant {n : ℕ} {ω : ℝ} {r : RatFunc ℂ}
    (hr : IsChebyshevApproximant n ω r) :
    IsLocalChebyshevApproximant n (expScaled ω) r := by
  obtain ⟨hr_mem, hpf, hopt⟩ := isChebyshevApproximant_iff.mp hr
  exact ⟨hr_mem, hpf, 1, zero_lt_one, fun r' hr' hpf' _ ↦ by
    rw [hopt]; exact chebyshevError_le_of_isPoleFreeOn hr' hpf'⟩

private noncomputable def coeffEquivDegreeLEC (k : ℕ) :
    Polynomial.degreeLE ℂ k ≃ₗ[ℂ] (Fin (k + 1) → ℂ) where
  toFun p i := p.1.coeff i
  invFun v := ⟨∑ i : Fin (k + 1), Polynomial.C (v i) * Polynomial.X ^ (i : ℕ),
    Polynomial.mem_degreeLE.mpr ((Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun i _ ↦
      (Polynomial.degree_C_mul_X_pow_le (i : ℕ) (v i)).trans
        (Nat.cast_le.mpr (Nat.lt_succ_iff.mp i.isLt))))⟩
  map_add' p q := by ext i; simp
  map_smul' c p := by ext i; simp
  left_inv p := Subtype.ext (by
    ext m
    by_cases hm : m < k + 1
    · rw [Polynomial.finsetSum_coeff]; simp_rw [Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single (⟨m, hm⟩ : Fin (k + 1))]
      · simp
      · intro j _ hj; exact ite_eq_right fun h ↦ hj (Fin.ext h.symm)
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Polynomial.finsetSum_coeff]; simp_rw [Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_zero fun j _ ↦ ite_eq_right (by have := j.isLt; omega)]
      exact (Polynomial.coeff_eq_zero_of_degree_lt
        ((Polynomial.mem_degreeLE.mp p.2).trans_lt (by exact_mod_cast (show k < m by omega)))).symm)
  right_inv v := funext fun i ↦ by
    dsimp only
    rw [Polynomial.finsetSum_coeff]; simp_rw [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; exact ite_eq_right fun h ↦ hj (Fin.ext h.symm)
    · intro h; exact absurd (Finset.mem_univ _) h

private instance finite_degreeLE_C (k : ℕ) : Module.Finite ℂ (Polynomial.degreeLE ℂ k) :=
  Module.Finite.equiv (coeffEquivDegreeLEC k).symm

private lemma finrank_degreeLE_C (k : ℕ) : Module.finrank ℂ (Polynomial.degreeLE ℂ k) = k + 1 := by
  rw [(coeffEquivDegreeLEC k).finrank_eq, Module.finrank_pi, Fintype.card_fin]

private lemma exists_bezout_degreeLE {n : ℕ} {p₀ q₀ : ℂ[X]}
    (hp_deg : p₀.natDegree ≤ n) (hq_deg : q₀.natDegree ≤ n) (hq0 : q₀ ≠ 0)
    (hcop : IsCoprime p₀ q₀) (h : ℂ[X])
    (hh_deg : h.natDegree ≤ n + max p₀.natDegree q₀.natDegree) :
    ∃ u w : ℂ[X], u.natDegree ≤ n ∧ w.natDegree ≤ n ∧ u * q₀ - p₀ * w = h := by
  set m₀ := max p₀.natDegree q₀.natDegree
  have hm₀_le : m₀ ≤ n := max_le hp_deg hq_deg
  let Ψ : (Polynomial.degreeLE ℂ n × Polynomial.degreeLE ℂ n) →ₗ[ℂ]
      Polynomial.degreeLE ℂ ((n + m₀ : ℕ)) :=
    { toFun uw := ⟨uw.1.1 * q₀ - p₀ * uw.2.1, by
        rw [Polynomial.mem_degreeLE]
        refine (Polynomial.degree_sub_le _ _).trans (max_le ?_ ?_)
        · exact (Polynomial.degree_mul_le _ _).trans
            ((add_le_add (Polynomial.mem_degreeLE.mp uw.1.2) Polynomial.degree_le_natDegree).trans
              (by exact_mod_cast Nat.add_le_add_left (le_max_right _ _) n))
        · exact (Polynomial.degree_mul_le _ _).trans
            ((add_le_add Polynomial.degree_le_natDegree (Polynomial.mem_degreeLE.mp uw.2.2)).trans
              (by exact_mod_cast (show p₀.natDegree + n ≤ n + m₀ by omega)))⟩
      map_add' a b := by apply Subtype.ext; simp; ring
      map_smul' c a := by
        apply Subtype.ext; simp [Polynomial.smul_eq_C_mul]; ring }
  let ι : Polynomial.degreeLE ℂ ((n - m₀ : ℕ)) →ₗ[ℂ]
      (Polynomial.degreeLE ℂ n × Polynomial.degreeLE ℂ n) :=
    { toFun c := (⟨c.1 * p₀, by
          rw [Polynomial.mem_degreeLE]
          exact (Polynomial.degree_mul_le _ _).trans
            ((add_le_add (Polynomial.mem_degreeLE.mp c.2) Polynomial.degree_le_natDegree).trans
              (by exact_mod_cast (show (n - m₀) + p₀.natDegree ≤ n by omega)))⟩,
        ⟨c.1 * q₀, by
          rw [Polynomial.mem_degreeLE]
          exact (Polynomial.degree_mul_le _ _).trans
            ((add_le_add (Polynomial.mem_degreeLE.mp c.2) Polynomial.degree_le_natDegree).trans
              (by exact_mod_cast (show (n - m₀) + q₀.natDegree ≤ n by omega)))⟩)
      map_add' a b := by ext <;> simp [add_mul]
      map_smul' c a := by ext <;> simp [Polynomial.smul_eq_C_mul, mul_assoc] }
  have hι_inj : Function.Injective ι := fun c₁ c₂ heq ↦ Subtype.ext
    (mul_right_cancel₀ hq0 (congrArg (fun x ↦ x.2.1) heq))
  have hrange_eq_ker : LinearMap.range ι = LinearMap.ker Ψ := by
    ext ⟨u, w⟩
    simp only [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨c, hcw⟩; rw [← hcw]; apply Subtype.ext; dsimp [Ψ, ι]; ring
    · intro h0
      have huw : u.1 * q₀ = p₀ * w.1 := sub_eq_zero.mp (congrArg Subtype.val h0)
      obtain ⟨c, hc_w⟩ := hcop.symm.dvd_of_dvd_mul_left ⟨u.1, by rw [← huw, mul_comm]⟩
      have hc_u : u.1 = c * p₀ := mul_right_cancel₀ hq0 (by rw [huw, hc_w]; ring)
      have hc_deg : c ∈ Polynomial.degreeLE ℂ ((n - m₀ : ℕ)) := by
        by_cases hc0 : c = 0
        · subst hc0; exact zero_mem _
        · rw [Polynomial.mem_degreeLE]
          have hw_deg : (q₀ * c).natDegree ≤ n :=
            hc_w ▸ Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp w.2)
          rw [Polynomial.natDegree_mul hq0 hc0] at hw_deg
          have hc_le : c.natDegree ≤ n - m₀ := by
            by_cases hp0 : p₀ = 0
            · have hm0_q : m₀ = q₀.natDegree := by simp [m₀, hp0]
              omega
            · have hu_deg : (c * p₀).natDegree ≤ n :=
                hc_u ▸ Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp u.2)
              rw [Polynomial.natDegree_mul hc0 hp0] at hu_deg
              omega
          exact Polynomial.degree_le_natDegree.trans (Nat.cast_le.mpr hc_le)
      exact ⟨⟨c, hc_deg⟩,
        Prod.ext (Subtype.ext hc_u.symm) (Subtype.ext (by dsimp [ι]; rw [hc_w, mul_comm]))⟩
  have hker_dim : Module.finrank ℂ (LinearMap.ker Ψ) = (n - m₀) + 1 := by
    rw [← hrange_eq_ker, LinearMap.finrank_range_of_inj hι_inj, finrank_degreeLE_C]
  have hdim := LinearMap.finrank_range_add_finrank_ker Ψ
  rw [Module.finrank_prod, finrank_degreeLE_C n, hker_dim] at hdim
  have hsurj : Function.Surjective Ψ := by
    rw [← LinearMap.range_eq_top]
    exact Submodule.eq_top_of_finrank_eq (by rw [finrank_degreeLE_C (n + m₀)]; omega)
  obtain ⟨⟨u, w⟩, huw⟩ := hsurj ⟨h, Polynomial.mem_degreeLE.mpr
    (Polynomial.degree_le_natDegree.trans (Nat.cast_le.mpr hh_deg))⟩
  exact ⟨u.1, w.1, Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp u.2),
    Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp w.2),
    congrArg Subtype.val huw⟩

/-- **Ruttan's local Kolmogorov criterion** (coprime fraction form): if $r = p_0 / q_0 \in
\mathcal{R}_n$ with coprime $p_0, q_0 \in \mathbb{C}[X]$ of degree at most $n$ and $q_0 \ne 0$ on
$\mathrm{i}[-1, 1]$ is a local Chebyshev best approximant to continuous $f$ on $\mathrm{i}[-1, 1]$,
then for every polynomial $\hat{q} \in \mathbb{C}[X]$ of degree at most
$n + \max(\deg p_0, \deg q_0)$, there exists an extreme point $x \in [-1, 1]$ of $|r - f|$ with
$\mathrm{Re}(\overline{\gamma(x)} \hat{q}(x)) \ge 0$, where
$\gamma(x) = (f(\mathrm{i}x) - r(\mathrm{i}x)) q_0(\mathrm{i}x) / \overline{q_0(\mathrm{i}x)}$. -/
theorem local_kolmogorov_criterion_of_coprime_div {n : ℕ} {f : ℂ → ℂ}
    (hf : ContinuousOn f imagUnitIcc) {r : RatFunc ℂ}
    (hloc : IsLocalChebyshevApproximant n f r) {p₀ q₀ : ℂ[X]}
    (hp_deg : p₀.natDegree ≤ n) (hq_deg : q₀.natDegree ≤ n) (hcop : IsCoprime p₀ q₀)
    (hq_imag : ∀ x ∈ Set.Icc (-1 : ℝ) 1, q₀.eval (Complex.I * (x : ℂ)) ≠ 0)
    (hr_eq : r = algebraMap ℂ[X] (RatFunc ℂ) p₀ / algebraMap ℂ[X] (RatFunc ℂ) q₀)
    (q_hat : ℂ[X]) (hq_hat : q_hat.natDegree ≤ n + max p₀.natDegree q₀.natDegree) :
    ∃ x ∈ Set.Icc (-1 : ℝ) 1,
      ‖ratEval r (Complex.I * (x : ℂ)) - f (Complex.I * (x : ℂ))‖ =
        imagUniformNorm (fun z ↦ ratEval r z - f z) ∧
      0 ≤ (star ((f (Complex.I * (x : ℂ)) - ratEval r (Complex.I * (x : ℂ))) *
            q₀.eval (Complex.I * (x : ℂ)) / star (q₀.eval (Complex.I * (x : ℂ)))) *
          q_hat.eval (x : ℂ)).re := by
  obtain ⟨_, hpf, δ, hδ_pos, hmin_loc⟩ := isLocalChebyshevApproximant_iff.mp hloc
  set E := imagUniformNorm (fun z ↦ ratEval r z - f z)
  have hIcc_ne : (Set.Icc (-1 : ℝ) 1).Nonempty := Set.nonempty_Icc.mpr (by norm_num)
  have herr_cont : ContinuousOn
      (fun x : ℝ ↦ ratEval r (Complex.I * (x : ℂ)) - f (Complex.I * (x : ℂ)))
      (Set.Icc (-1 : ℝ) 1) :=
    (hpf.continuousOn_ratEval.sub hf).comp
      (continuous_const.mul Complex.continuous_ofReal).continuousOn
      fun x hx ↦ mem_imagUnitIcc_iff.mpr ⟨x, hx, rfl⟩
  have hE_ge : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      ‖ratEval r (Complex.I * (x : ℂ)) - f (Complex.I * (x : ℂ))‖ ≤ E := fun x hx ↦
    norm_le_imagUniformNorm (g := fun z ↦ ratEval r z - f z) herr_cont hx
  have hE_nn : 0 ≤ E := imagUniformNorm_nonneg _
  by_contra! hall_neg
  have hE_pos : 0 < E := by
    rcases eq_or_lt_of_le hE_nn with h0 | hpos
    · exfalso
      have h0_mem : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      have he0 : ‖ratEval r (Complex.I * ((0 : ℝ) : ℂ)) - f (Complex.I * ((0 : ℝ) : ℂ))‖ = E :=
        le_antisymm (hE_ge 0 h0_mem) (by rw [← h0]; exact norm_nonneg _)
      have hlt0 := hall_neg 0 h0_mem he0
      have hsub0 : f (Complex.I * ((0 : ℝ) : ℂ)) - ratEval r (Complex.I * ((0 : ℝ) : ℂ)) = 0 :=
        norm_eq_zero.mp (by rw [norm_sub_rev, he0, ← h0])
      rw [hsub0] at hlt0; simp at hlt0
    · exact hpos
  -- Replace q_hat by -q_hat and compose with -i*X so h(i*x) = -q_hat(x)
  set h : ℂ[X] := (-q_hat).comp (Polynomial.C (-Complex.I) * Polynomial.X)
  have hh_deg : h.natDegree ≤ n + max p₀.natDegree q₀.natDegree := by
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_neg]
    have hlin : (Polynomial.C (-Complex.I) * Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_C_mul_le _ _).trans (by rw [Polynomial.natDegree_X])
    exact (Nat.mul_le_mul_left _ hlin).trans (by rw [mul_one]; exact hq_hat)
  have hh_eval : ∀ x : ℝ, h.eval (Complex.I * (x : ℂ)) = -q_hat.eval (x : ℂ) := fun x ↦ by
    simp only [h, Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    congr 2; linear_combination -(x : ℂ) * Complex.I_sq
  have hq0_ne : q₀ ≠ 0 := fun h0 ↦ hq_imag 0 ⟨by norm_num, by norm_num⟩ (by simp [h0])
  obtain ⟨u, w, hu_deg, hw_deg, hbez⟩ :=
    exists_bezout_degreeLE hp_deg hq_deg hq0_ne hcop h hh_deg
  set ψ_raw : ℝ → ℝ := fun x ↦
    -(star ((f (Complex.I * (x : ℂ)) - ratEval r (Complex.I * (x : ℂ))) *
          q₀.eval (Complex.I * (x : ℂ)) / star (q₀.eval (Complex.I * (x : ℂ)))) *
        q_hat.eval (x : ℂ)).re
  set ψ : ℝ → ℝ := fun x ↦
    (star (f (Complex.I * (x : ℂ)) - ratEval r (Complex.I * (x : ℂ))) *
      (h.eval (Complex.I * (x : ℂ)) / q₀.eval (Complex.I * (x : ℂ)) ^ 2)).re
  have hψ_eq : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      ψ x = ψ_raw x / ‖q₀.eval (Complex.I * (x : ℂ))‖ ^ 2 := fun x hx ↦ by
    dsimp only [ψ, ψ_raw]; rw [hh_eval x]
    set A := f (Complex.I * (x : ℂ)) - ratEval r (Complex.I * (x : ℂ))
    set Qx := q₀.eval (Complex.I * (x : ℂ))
    have hqn : Qx ≠ 0 := hq_imag x hx
    have hnorm_sq : ((‖Qx‖ ^ 2 : ℝ) : ℂ) = Qx * star Qx := by
      rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hcomplex_eq : star A * (-q_hat.eval (x : ℂ) / Qx ^ 2) =
        (-(star (A * Qx / star Qx) * q_hat.eval (x : ℂ))) * (((‖Qx‖ ^ 2)⁻¹ : ℝ) : ℂ) := by
      rw [Complex.ofReal_inv, hnorm_sq, star_div₀, star_mul', star_star]
      have hsn : star Qx ≠ 0 := star_ne_zero.mpr hqn
      field_simp [hqn, hsn]
    rw [hcomplex_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.neg_re, ← div_eq_mul_inv]
  have hψ_cont : ContinuousOn ψ (Set.Icc (-1 : ℝ) 1) := by
    have hA_cont : ContinuousOn
        (fun x : ℝ ↦ star (f (Complex.I * (x : ℂ)) - ratEval r (Complex.I * (x : ℂ))))
        (Set.Icc (-1 : ℝ) 1) :=
      continuous_star.continuousOn.comp
        ((hf.sub hpf.continuousOn_ratEval).comp
          (continuous_const.mul Complex.continuous_ofReal).continuousOn
          fun x hx ↦ mem_imagUnitIcc_iff.mpr ⟨x, hx, rfl⟩)
        (Set.mapsTo_univ _ _)
    have hv_cont : ContinuousOn
        (fun x : ℝ ↦ h.eval (Complex.I * (x : ℂ)) / q₀.eval (Complex.I * (x : ℂ)) ^ 2)
        (Set.Icc (-1 : ℝ) 1) :=
      (h.continuous.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn.div
        ((q₀.continuous.comp (continuous_const.mul Complex.continuous_ofReal)).pow 2).continuousOn
        fun x hx ↦ pow_ne_zero 2 (hq_imag x hx)
    exact Complex.continuous_re.continuousOn.comp (hA_cont.mul hv_cont) (Set.mapsTo_univ _ _)
  set Φ : ℝ → ℝ := fun x ↦
    (E - ‖ratEval r (Complex.I * (x : ℂ)) - f (Complex.I * (x : ℂ))‖) + max 0 (ψ x)
  have hΦ_cont : ContinuousOn Φ (Set.Icc (-1 : ℝ) 1) :=
    (continuousOn_const.sub herr_cont.norm).add
      ((continuous_const.max continuous_id).continuousOn.comp hψ_cont (Set.mapsTo_univ _ _))
  obtain ⟨x_min, hx_min_mem, hx_min⟩ := isCompact_Icc.exists_isMinOn hIcc_ne hΦ_cont
  set μ : ℝ := Φ x_min
  have hμ_pos : 0 < μ := by
    have hnn1 : 0 ≤ E - ‖ratEval r (Complex.I * (x_min : ℂ)) - f (Complex.I * (x_min : ℂ))‖ :=
      sub_nonneg.mpr (hE_ge x_min hx_min_mem)
    have hnn2 : 0 ≤ max 0 (ψ x_min) := le_max_left 0 _
    rcases eq_or_lt_of_le (add_nonneg hnn1 hnn2) with h0 | hpos
    · exfalso
      have he_eq : ‖ratEval r (Complex.I * (x_min : ℂ)) - f (Complex.I * (x_min : ℂ))‖ = E := by
        linarith
      have hψ_le : ψ x_min ≤ 0 := by
        have hm0 : max 0 (ψ x_min) = 0 := by linarith
        exact (le_max_right 0 (ψ x_min)).trans_eq hm0
      have hψ_raw_pos : 0 < ψ_raw x_min := by
        dsimp only [ψ_raw]; linarith [hall_neg x_min hx_min_mem he_eq]
      have hψ_pos : 0 < ψ x_min := by
        rw [hψ_eq x_min hx_min_mem]
        exact div_pos hψ_raw_pos (pow_pos (norm_pos_iff.mpr (hq_imag x_min hx_min_mem)) 2)
      linarith
    · exact hpos
  obtain ⟨xq, hxq_mem, hxq_min⟩ := isCompact_Icc.exists_isMinOn hIcc_ne
    (f := fun x : ℝ ↦ ‖q₀.eval (Complex.I * (x : ℂ))‖)
    (q₀.continuous.comp (continuous_const.mul Complex.continuous_ofReal)).norm.continuousOn
  set q_min : ℝ := ‖q₀.eval (Complex.I * (xq : ℂ))‖
  have hq_min_pos : 0 < q_min := norm_pos_iff.mpr (hq_imag xq hxq_mem)
  obtain ⟨xw, _, hxw_max⟩ := isCompact_Icc.exists_isMaxOn hIcc_ne
    (f := fun x : ℝ ↦ ‖w.eval (Complex.I * (x : ℂ))‖)
    (w.continuous.comp (continuous_const.mul Complex.continuous_ofReal)).norm.continuousOn
  set M_w : ℝ := ‖w.eval (Complex.I * (xw : ℂ))‖
  have hMw_nn : 0 ≤ M_w := norm_nonneg _
  obtain ⟨xh, _, hxh_max⟩ := isCompact_Icc.exists_isMaxOn hIcc_ne
    (f := fun x : ℝ ↦ ‖h.eval (Complex.I * (x : ℂ))‖)
    (h.continuous.comp (continuous_const.mul Complex.continuous_ofReal)).norm.continuousOn
  set M_h : ℝ := ‖h.eval (Complex.I * (xh : ℂ))‖
  have hMh_nn : 0 ≤ M_h := norm_nonneg _
  set C₁ : ℝ := 2 * M_h / q_min ^ 2
  set C₂ : ℝ := 2 * M_h * M_w / q_min ^ 3
  set K_quad : ℝ := 2 * E * C₂ + C₁ ^ 2 + 1
  have hC₁_nn : 0 ≤ C₁ := by positivity
  have hC₂_nn : 0 ≤ C₂ := by positivity
  have hK_pos : 0 < K_quad := by positivity
  set t : ℝ := min (min (q_min / (2 * (M_w + 1))) (δ / (2 * (C₁ + 1))))
    (min (μ / (4 * (C₁ + 1))) (min (μ / (2 * K_quad)) (E ^ 2 / μ)))
  have ht_pos : 0 < t := lt_min (lt_min (by positivity) (by positivity))
    (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have ht_Mw : t * M_w ≤ q_min / 2 := by
    have h1 : t ≤ q_min / (2 * (M_w + 1)) := (min_le_left _ _).trans (min_le_left _ _)
    have h2 := mul_le_mul_of_nonneg_right h1 hMw_nn
    have h3 : q_min / (2 * (M_w + 1)) * M_w ≤ q_min / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  have hC₁t_δ : C₁ * t < δ := by
    have h1 : t ≤ δ / (2 * (C₁ + 1)) := (min_le_left _ _).trans (min_le_right _ _)
    have h2 := mul_le_mul_of_nonneg_left h1 hC₁_nn
    have h3 : C₁ * (δ / (2 * (C₁ + 1))) ≤ δ / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  have hC₁t_μ : C₁ * t ≤ μ / 4 := by
    have h1 : t ≤ μ / (4 * (C₁ + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 := mul_le_mul_of_nonneg_left h1 hC₁_nn
    have h3 : C₁ * (μ / (4 * (C₁ + 1))) ≤ μ / 4 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  have hKt_le : K_quad * t ≤ μ / 2 := by
    have h1 : t ≤ μ / (2 * K_quad) :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
    have h2 := mul_le_mul_of_nonneg_left h1 hK_pos.le
    have h3 : K_quad * (μ / (2 * K_quad)) = μ / 2 := by field_simp [hK_pos.ne']
    linarith
  have hμt_E2 : μ * t ≤ E ^ 2 := by
    have h1 : t ≤ E ^ 2 / μ :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
    have h2 := mul_le_mul_of_nonneg_left h1 hμ_pos.le
    rwa [mul_div_cancel₀ _ hμ_pos.ne'] at h2
  set p_t : ℂ[X] := p₀ + Polynomial.C (t : ℂ) * u
  set q_t : ℂ[X] := q₀ + Polynomial.C (t : ℂ) * w
  have hqt_norm : ∀ x ∈ Set.Icc (-1 : ℝ) 1, q_min / 2 ≤ ‖q_t.eval (Complex.I * (x : ℂ))‖ := by
    intro x hx
    have hq_ge : q_min ≤ ‖q₀.eval (Complex.I * (x : ℂ))‖ := hxq_min hx
    have hw_le : ‖(Polynomial.C (t : ℂ) * w).eval (Complex.I * (x : ℂ))‖ ≤ q_min / 2 := by
      rw [Polynomial.eval_mul, Polynomial.eval_C, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ht_pos.le]
      exact (mul_le_mul_of_nonneg_left (hxw_max hx) ht_pos.le).trans ht_Mw
    have htri := norm_sub_norm_le (q₀.eval (Complex.I * (x : ℂ)))
      (-(Polynomial.C (t : ℂ) * w).eval (Complex.I * (x : ℂ)))
    rw [sub_neg_eq_add, norm_neg, ← Polynomial.eval_add] at htri
    linarith
  have hqt_ne_imag : ∀ x ∈ Set.Icc (-1 : ℝ) 1, q_t.eval (Complex.I * (x : ℂ)) ≠ 0 :=
    fun x hx h0 ↦ by have := hqt_norm x hx; rw [h0, norm_zero] at this; linarith
  have hqt_ne0 : q_t ≠ 0 := fun h0 ↦ hqt_ne_imag 0 ⟨by norm_num, by norm_num⟩ (by simp [h0])
  set r_t : RatFunc ℂ := algebraMap ℂ[X] (RatFunc ℂ) p_t / algebraMap ℂ[X] (RatFunc ℂ) q_t
  have hpt_deg : p_t.natDegree ≤ n := (Polynomial.natDegree_add_le _ _).trans
    (max_le hp_deg ((Polynomial.natDegree_C_mul_le _ _).trans hu_deg))
  have hqt_deg : q_t.natDegree ≤ n := (Polynomial.natDegree_add_le _ _).trans
    (max_le hq_deg ((Polynomial.natDegree_C_mul_le _ _).trans hw_deg))
  have hrt_mem : r_t ∈ ratApproxClass n := by
    rw [ratApproxClass_def]; exact ⟨p_t, q_t, hpt_deg, hqt_deg, hqt_ne0, rfl⟩
  have hrt_pf : IsPoleFreeOn r_t imagUnitIcc := by
    rw [isPoleFreeOn_iff]; intro z hz h0
    obtain ⟨x, hx, rfl⟩ := mem_imagUnitIcc_iff.mp hz
    obtain ⟨c_d, hc_d⟩ := RatFunc.denom_div_dvd p_t q_t
    exact hqt_ne_imag x hx (by rw [hc_d, Polynomial.eval_mul, h0, zero_mul])
  have hdiff_eval : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      ratEval r_t (Complex.I * (x : ℂ)) - ratEval r (Complex.I * (x : ℂ)) =
        (t : ℂ) * h.eval (Complex.I * (x : ℂ)) /
          (q_t.eval (Complex.I * (x : ℂ)) * q₀.eval (Complex.I * (x : ℂ))) := fun x hx ↦ by
    rw [ratEval_div_algebraMap_of_eval_ne_zero (hqt_ne_imag x hx), hr_eq,
      ratEval_div_algebraMap_of_eval_ne_zero (hq_imag x hx)]
    have h1 := hqt_ne_imag x hx; have h2 := hq_imag x hx
    rw [div_sub_div _ _ h1 h2]
    congr 1
    have hpoly_id : p_t * q₀ - q_t * p₀ = Polynomial.C (t : ℂ) * h := by
      rw [← hbez]; dsimp [p_t, q_t]; ring
    simpa [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C] using
      congrArg (Polynomial.eval (Complex.I * (x : ℂ))) hpoly_id
  have hdiff_norm : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      ‖ratEval r_t (Complex.I * (x : ℂ)) - ratEval r (Complex.I * (x : ℂ))‖ ≤ C₁ * t := by
    intro x hx
    rw [hdiff_eval x hx, norm_div, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg ht_pos.le]
    have hnum_le : t * ‖h.eval (Complex.I * (x : ℂ))‖ ≤ t * M_h :=
      mul_le_mul_of_nonneg_left (hxh_max hx) ht_pos.le
    have hden_ge : q_min ^ 2 / 2 ≤
        ‖q_t.eval (Complex.I * (x : ℂ))‖ * ‖q₀.eval (Complex.I * (x : ℂ))‖ := by
      have hqx_ge : q_min ≤ ‖q₀.eval (Complex.I * (x : ℂ))‖ := hxq_min hx
      have := mul_le_mul (hqt_norm x hx) hqx_ge hq_min_pos.le (norm_nonneg _)
      linarith [show q_min / 2 * q_min = q_min ^ 2 / 2 by ring]
    have hden_pos : 0 < ‖q_t.eval (Complex.I * (x : ℂ))‖ * ‖q₀.eval (Complex.I * (x : ℂ))‖ :=
      lt_of_lt_of_le (by positivity) hden_ge
    refine (div_le_div_of_nonneg_right hnum_le hden_pos.le).trans ?_
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge).trans_eq ?_
    dsimp [C₁]; field_simp [hq_min_pos.ne']
  have hdist_lt_δ : imagUniformNorm (fun z ↦ ratEval r_t z - ratEval r z) < δ := by
    have hcont_d : ContinuousOn
        (fun x : ℝ ↦ ratEval r_t (Complex.I * (x : ℂ)) - ratEval r (Complex.I * (x : ℂ)))
        (Set.Icc (-1 : ℝ) 1) :=
      (hrt_pf.continuousOn_ratEval.sub hpf.continuousOn_ratEval).comp
        (continuous_const.mul Complex.continuous_ofReal).continuousOn
        fun x hx ↦ mem_imagUnitIcc_iff.mpr ⟨x, hx, rfl⟩
    exact lt_of_le_of_lt ((imagUniformNorm_le_iff hcont_d).mpr hdiff_norm) hC₁t_δ
  set B_err : ℝ := max (E - μ / 4) (Real.sqrt (E ^ 2 - μ / 2 * t))
  have hB_lt_E : B_err < E := by
    refine max_lt (by linarith) ?_
    have hμ_half : μ / 2 * t = μ * t / 2 := by ring
    exact (Real.sqrt_lt_sqrt (by linarith [mul_pos hμ_pos ht_pos])
      (by linarith [mul_pos hμ_pos ht_pos])).trans_eq (Real.sqrt_sq hE_pos.le)
  have hrt_err_le_B : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      ‖ratEval r_t (Complex.I * (x : ℂ)) - f (Complex.I * (x : ℂ))‖ ≤ B_err := by
    intro x hx
    have hΦ_ge : μ ≤ Φ x := hx_min hx
    by_cases hgap : μ / 2 ≤ E - ‖ratEval r (Complex.I * (x : ℂ)) - f (Complex.I * (x : ℂ))‖
    · have htri : ‖ratEval r_t (Complex.I * (x : ℂ)) - f (Complex.I * (x : ℂ))‖ ≤
          ‖ratEval r_t (Complex.I * (x : ℂ)) - ratEval r (Complex.I * (x : ℂ))‖ +
            ‖ratEval r (Complex.I * (x : ℂ)) - f (Complex.I * (x : ℂ))‖ := by
        rw [show ratEval r_t (Complex.I * (x : ℂ)) - f (Complex.I * (x : ℂ)) =
          (ratEval r_t (Complex.I * (x : ℂ)) - ratEval r (Complex.I * (x : ℂ))) +
            (ratEval r (Complex.I * (x : ℂ)) - f (Complex.I * (x : ℂ))) by ring]
        exact norm_add_le _ _
      exact (by linarith [hdiff_norm x hx] :
        ‖ratEval r_t (Complex.I * (x : ℂ)) - f (Complex.I * (x : ℂ))‖ ≤ E - μ / 4).trans
        (le_max_left _ _)
    · push Not at hgap
      have hψ_ge : μ / 2 ≤ ψ x := by
        have hmax_ge : μ / 2 ≤ max 0 (ψ x) := by dsimp only [Φ] at hΦ_ge; linarith
        rcases le_max_iff.mp hmax_ge with h0 | h1
        · linarith
        · exact h1
      set A := f (Complex.I * (x : ℂ)) - ratEval r (Complex.I * (x : ℂ))
      set Δ := ratEval r_t (Complex.I * (x : ℂ)) - ratEval r (Complex.I * (x : ℂ))
      set v := h.eval (Complex.I * (x : ℂ)) / q₀.eval (Complex.I * (x : ℂ)) ^ 2
      set R_rem := Δ - (t : ℂ) * v
      have hR_eq : R_rem = -((t : ℂ) ^ 2 * (h.eval (Complex.I * (x : ℂ)) *
          w.eval (Complex.I * (x : ℂ))) /
          (q_t.eval (Complex.I * (x : ℂ)) * q₀.eval (Complex.I * (x : ℂ)) ^ 2)) := by
        dsimp [R_rem, Δ, v]
        rw [hdiff_eval x hx]
        have h1 := hqt_ne_imag x hx; have h2 := hq_imag x hx
        have hqt_exp : q_t.eval (Complex.I * (x : ℂ)) =
            q₀.eval (Complex.I * (x : ℂ)) + (t : ℂ) * w.eval (Complex.I * (x : ℂ)) := by
          simp [q_t]
        field_simp [h1, h2]
        rw [hqt_exp]; ring
      have hR_norm : ‖R_rem‖ ≤ C₂ * t ^ 2 := by
        rw [hR_eq, norm_neg, norm_div, norm_mul, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg ht_pos.le, norm_mul, norm_mul, norm_pow]
        have hnum_le : t ^ 2 * (‖h.eval (Complex.I * (x : ℂ))‖ *
            ‖w.eval (Complex.I * (x : ℂ))‖) ≤ t ^ 2 * (M_h * M_w) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (hxh_max hx) (hxw_max hx) (norm_nonneg _) hMh_nn) (sq_nonneg t)
        have hq2_ge : q_min ^ 2 ≤ ‖q₀.eval (Complex.I * (x : ℂ))‖ ^ 2 :=
          pow_le_pow_left₀ hq_min_pos.le (hxq_min hx) 2
        have hden_ge : q_min ^ 3 / 2 ≤
            ‖q_t.eval (Complex.I * (x : ℂ))‖ * ‖q₀.eval (Complex.I * (x : ℂ))‖ ^ 2 := by
          have := mul_le_mul (hqt_norm x hx) hq2_ge (by positivity) (norm_nonneg _)
          linarith [show q_min / 2 * q_min ^ 2 = q_min ^ 3 / 2 by ring]
        have hden_pos : 0 < ‖q_t.eval (Complex.I * (x : ℂ))‖ *
            ‖q₀.eval (Complex.I * (x : ℂ))‖ ^ 2 := lt_of_lt_of_le (by positivity) hden_ge
        refine (div_le_div_of_nonneg_right hnum_le hden_pos.le).trans ?_
        refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge).trans_eq ?_
        dsimp [C₂]; field_simp [hq_min_pos.ne']
      have hnorm_sq_id : ‖ratEval r_t (Complex.I * (x : ℂ)) - f (Complex.I * (x : ℂ))‖ ^ 2 =
          ‖A‖ ^ 2 - 2 * (star A * Δ).re + ‖Δ‖ ^ 2 := by
        have hsub_eq : ratEval r_t (Complex.I * (x : ℂ)) - f (Complex.I * (x : ℂ)) = -(A - Δ) := by
          dsimp [A, Δ]; ring
        rw [hsub_eq, norm_neg, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm,
          Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
        simp [RCLike.star_def]; ring
      have hre_split : (star A * Δ).re = t * ψ x + (star A * R_rem).re := by
        have hΔ_eq : Δ = (t : ℂ) * v + R_rem := by dsimp [R_rem]; ring
        rw [hΔ_eq, mul_add, Complex.add_re,
          show star A * ((t : ℂ) * v) = (t : ℂ) * (star A * v) by ring,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have hA_le : ‖A‖ ≤ E := by rw [norm_sub_rev]; exact hE_ge x hx
      have hrem_re : -(E * C₂ * t ^ 2) ≤ (star A * R_rem).re := by
        have habs : |(star A * R_rem).re| ≤ E * C₂ * t ^ 2 := by
          refine (Complex.abs_re_le_norm _).trans ?_
          rw [norm_mul, norm_star]
          exact (mul_le_mul hA_le hR_norm (norm_nonneg _) hE_pos.le).trans_eq (by ring)
        exact (abs_le.mp habs).1
      have hΔ_sq : ‖Δ‖ ^ 2 ≤ C₁ ^ 2 * t ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg Δ) (hdiff_norm x hx) 2
        rwa [mul_pow] at this
      have hA_sq : ‖A‖ ^ 2 ≤ E ^ 2 := pow_le_pow_left₀ (norm_nonneg A) hA_le 2
      have hquad_le : (2 * E * C₂ + C₁ ^ 2) * t ^ 2 ≤ μ / 2 * t := by
        have h1 : (2 * E * C₂ + C₁ ^ 2) * t ≤ K_quad * t :=
          mul_le_mul_of_nonneg_right (by dsimp [K_quad]; linarith) ht_pos.le
        have h2 := mul_le_mul_of_nonneg_right (h1.trans hKt_le) ht_pos.le
        rwa [mul_assoc, ← sq] at h2
      have hsq_bound : ‖ratEval r_t (Complex.I * (x : ℂ)) - f (Complex.I * (x : ℂ))‖ ^ 2 ≤
          E ^ 2 - μ / 2 * t := by
        rw [hnorm_sq_id, hre_split]
        have := mul_le_mul_of_nonneg_left hψ_ge ht_pos.le
        linarith
      refine (Real.le_sqrt_of_sq_le hsq_bound).trans (le_max_right _ _)
  have herr_rt_le : imagUniformNorm (fun z ↦ ratEval r_t z - f z) ≤ B_err := by
    have hcont_rt : ContinuousOn
        (fun x : ℝ ↦ ratEval r_t (Complex.I * (x : ℂ)) - f (Complex.I * (x : ℂ)))
        (Set.Icc (-1 : ℝ) 1) :=
      (hrt_pf.continuousOn_ratEval.sub hf).comp
        (continuous_const.mul Complex.continuous_ofReal).continuousOn
        fun x hx ↦ mem_imagUnitIcc_iff.mpr ⟨x, hx, rfl⟩
    exact (imagUniformNorm_le_iff hcont_rt).mpr hrt_err_le_B
  have hge_E : E ≤ imagUniformNorm (fun z ↦ ratEval r_t z - f z) :=
    hmin_loc r_t hrt_mem hrt_pf hdist_lt_δ
  linarith

/-- **Ruttan's local Kolmogorov criterion**: if $r \in \mathcal{R}_n$ is a local Chebyshev best
approximant to continuous $f$ on $\mathrm{i}[-1, 1]$, then for every polynomial $\hat{q} \in
\mathbb{C}[X]$ of degree at most $n + \max(\deg r.\mathrm{num}, \deg r.\mathrm{denom})$, some
extreme point $x \in [-1, 1]$ of $|r - f|$ satisfies
$\mathrm{Re}(\overline{\gamma(x)} \hat{q}(x)) \ge 0$ with
$\gamma(x) = (f(\mathrm{i}x) - r(\mathrm{i}x)) r.\mathrm{denom}(\mathrm{i}x) /
\overline{r.\mathrm{denom}(\mathrm{i}x)}$. -/
theorem local_kolmogorov_criterion {n : ℕ} {f : ℂ → ℂ}
    (hf : ContinuousOn f imagUnitIcc) {r : RatFunc ℂ}
    (hloc : IsLocalChebyshevApproximant n f r)
    (q_hat : ℂ[X]) (hq_hat : q_hat.natDegree ≤ n + max r.num.natDegree r.denom.natDegree) :
    ∃ x ∈ Set.Icc (-1 : ℝ) 1,
      ‖ratEval r (Complex.I * (x : ℂ)) - f (Complex.I * (x : ℂ))‖ =
        imagUniformNorm (fun z ↦ ratEval r z - f z) ∧
      0 ≤ (star ((f (Complex.I * (x : ℂ)) - ratEval r (Complex.I * (x : ℂ))) *
            r.denom.eval (Complex.I * (x : ℂ)) / star (r.denom.eval (Complex.I * (x : ℂ)))) *
          q_hat.eval (x : ℂ)).re := by
  obtain ⟨hr_mem, hpf, -⟩ := isLocalChebyshevApproximant_iff.mp hloc
  obtain ⟨hnum_deg, hden_deg⟩ := mem_ratApproxClass_iff.mp hr_mem
  exact local_kolmogorov_criterion_of_coprime_div hf hloc hnum_deg hden_deg
    (RatFunc.isCoprime_num_denom r)
    (fun x hx ↦ isPoleFreeOn_iff.mp hpf _ (mem_imagUnitIcc_iff.mpr ⟨x, hx, rfl⟩))
    (RatFunc.num_div_denom r).symm q_hat hq_hat

/-! ### Unitary best approximants are not Chebyshev approximants in $\mathcal{R}_n$ -/

/-- For every $\omega \in (0, (n + 1)\pi)$, no unitary best approximant $r \in \mathcal{U}_n$ is a
local Chebyshev best approximant to $\mathrm{e}^{\omega z}$ in $\mathcal{R}_n$. -/
theorem not_isLocalChebyshevApproximant_of_isUnitaryBestApproximant {n : ℕ} {ω : ℝ}
    (hω0 : 0 < ω) (hω : ω < ((n : ℝ) + 1) * Real.pi) {r : RatFunc ℂ}
    (hr : IsUnitaryBestApproximant n ω r) :
    ¬ IsLocalChebyshevApproximant n (expScaled ω) r := by
  intro hloc
  obtain ⟨p, g, α, η, _, hp_deg, _, hp_imag, hcop, hr_eq, _, hrat_g, _, hα_mem, _,
    _, _, _, halt, _, hextr_iff, -, -, -, -, -, -, -, -⟩ :=
    exists_equioscillation_of_isUnitaryBestApproximant n hω0 hω hr
  have hf_cont : ContinuousOn (expScaled ω) imagUnitIcc := by
    rw [show expScaled ω = fun z : ℂ ↦ Complex.exp ((ω : ℂ) * z) from funext (expScaled_apply ω)]
    exact (Complex.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hp_dag_deg : (paraConj p).natDegree ≤ n := by rw [natDegree_paraConj, hp_deg]
  obtain ⟨x, hx_mem, hx_extr, hx_re⟩ :=
    local_kolmogorov_criterion_of_coprime_div hf_cont hloc hp_dag_deg hp_deg.le hcop
      (fun t _ ↦ hp_imag t) hr_eq 1 (by simp)
  rw [(isUnitaryBestApproximant_iff.mp hr).2] at hx_extr
  obtain ⟨j, rfl⟩ := (hextr_iff x hx_mem).mp hx_extr
  simp only [Polynomial.eval_one, mul_one] at hx_re
  have hre_star : (star ((expScaled ω (Complex.I * (η j : ℂ)) -
        ratEval r (Complex.I * (η j : ℂ))) *
      p.eval (Complex.I * (η j : ℂ)) / star (p.eval (Complex.I * (η j : ℂ))))).re =
      ((expScaled ω (Complex.I * (η j : ℂ)) - ratEval r (Complex.I * (η j : ℂ))) *
        p.eval (Complex.I * (η j : ℂ)) / star (p.eval (Complex.I * (η j : ℂ)))).re := by
    rw [RCLike.star_def, Complex.conj_re]
  rw [hre_star] at hx_re
  have hp_ratio : p.eval (Complex.I * (η j : ℂ)) / star (p.eval (Complex.I * (η j : ℂ))) =
      Complex.exp (Complex.I * ((-g (η j) : ℝ) : ℂ)) := by
    have hrg := hrat_g (η j)
    rw [hr_eq, ratEval_div_algebraMap_of_eval_ne_zero (hp_imag (η j)), eval_paraConj_imag] at hrg
    have hp_ne := hp_imag (η j)
    have hsp_ne : star (p.eval (Complex.I * (η j : ℂ))) ≠ 0 := star_ne_zero.mpr hp_ne
    rw [div_eq_iff hsp_ne, show Complex.exp (Complex.I * ((-g (η j) : ℝ) : ℂ)) =
      (Complex.exp (Complex.I * (g (η j) : ℂ)))⁻¹ by
      rw [← Complex.exp_neg]; congr 1; push_cast; ring, ← hrg, inv_div,
      div_mul_cancel₀ _ hsp_ne]
  have hγ_eq : (expScaled ω (Complex.I * (η j : ℂ)) - ratEval r (Complex.I * (η j : ℂ))) *
      p.eval (Complex.I * (η j : ℂ)) / star (p.eval (Complex.I * (η j : ℂ))) =
      Complex.exp (Complex.I * ((ω * η j - g (η j) : ℝ) : ℂ)) - 1 := by
    rw [mul_div_assoc, hp_ratio, hrat_g (η j),
      show expScaled ω (Complex.I * (η j : ℂ)) =
        Complex.exp (Complex.I * ((ω * η j : ℝ) : ℂ)) by rw [expScaled_imag]; push_cast; ring_nf,
      sub_mul, ← Complex.exp_add, ← Complex.exp_add]
    have h1 : Complex.I * ((ω * η j : ℝ) : ℂ) + Complex.I * ((-g (η j) : ℝ) : ℂ) =
        Complex.I * ((ω * η j - g (η j) : ℝ) : ℂ) := by push_cast; ring
    have h2 : Complex.I * (g (η j) : ℂ) + Complex.I * ((-g (η j) : ℝ) : ℂ) = 0 := by
      push_cast; ring
    rw [h1, h2, Complex.exp_zero]
  rw [hγ_eq] at hx_re
  have hre_cos : (Complex.exp (Complex.I * ((ω * η j - g (η j) : ℝ) : ℂ)) - 1).re =
      Real.cos α - 1 := by
    have hphase : ω * η j - g (η j) = -((-1 : ℝ) ^ (j : ℕ) * α) := by
      have := halt j; linarith
    rw [Complex.sub_re, Complex.one_re, mul_comm Complex.I, Complex.exp_mul_I]
    simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero,
      add_zero]
    rw [hphase, Real.cos_neg]
    rcases Nat.even_or_odd (j : ℕ) with hj_ev | hj_od
    · rw [hj_ev.neg_one_pow, one_mul]
    · rw [hj_od.neg_one_pow, neg_one_mul, Real.cos_neg]
  rw [hre_cos] at hx_re
  have hcos_lt : Real.cos α < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hα_mem.1.le, hα_mem.2.le⟩ hα_mem.1
  linarith

/-- For every $\omega \in (0, (n + 1)\pi)$, no unitary best approximant $r \in \mathcal{U}_n$ is a
Chebyshev best approximant to $\mathrm{e}^{\omega z}$ in $\mathcal{R}_n$. -/
theorem not_isChebyshevApproximant_of_isUnitaryBestApproximant {n : ℕ} {ω : ℝ}
    (hω0 : 0 < ω) (hω : ω < ((n : ℝ) + 1) * Real.pi) {r : RatFunc ℂ}
    (hr : IsUnitaryBestApproximant n ω r) :
    ¬ IsChebyshevApproximant n ω r :=
  fun hc ↦ not_isLocalChebyshevApproximant_of_isUnitaryBestApproximant hω0 hω hr
    hc.isLocalChebyshevApproximant

/-- Strict error gap $E_{n,\omega}^c < E_{n,\omega}^u$ for every $\omega \in (0, (n + 1)\pi)$. -/
theorem chebyshevError_lt_unitaryError_of_lt (n : ℕ) {ω : ℝ}
    (hω0 : 0 < ω) (hω : ω < ((n : ℝ) + 1) * Real.pi) :
    chebyshevError n ω < unitaryError n ω := by
  obtain ⟨r, hr⟩ := exists_isUnitaryBestApproximant n ω
  obtain ⟨hr_mem, hr_opt⟩ := isUnitaryBestApproximant_iff.mp hr
  have hr_rat : r ∈ ratApproxClass n := unitaryApproxClass_subset_ratApproxClass n hr_mem
  have hr_pf : IsPoleFreeOn r imagUnitIcc :=
    isPoleFreeOn_imagUnitIcc_of_mem_unitaryApproxClass hr_mem
  have hle : chebyshevError n ω ≤ unitaryError n ω := by
    rw [← hr_opt]; exact chebyshevError_le_of_isPoleFreeOn hr_rat hr_pf
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  exact not_isChebyshevApproximant_of_isUnitaryBestApproximant hω0 hω hr
    (isChebyshevApproximant_iff.mpr ⟨hr_rat, hr_pf, hr_opt.trans heq.symm⟩)

end Papers.arxiv_2410_06903
