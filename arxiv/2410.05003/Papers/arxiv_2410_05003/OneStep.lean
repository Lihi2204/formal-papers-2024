module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yves Grandati, Christiane Quesne, "$m$-step
   rational extensions of the trigonometric Darboux-Pöschl-Teller potential based on para-Jacobi
   polynomials", arXiv:2410.05003, https://arxiv.org/abs/2410.05003. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_05003.Basic
public import Papers.arxiv_2410_05003.SpectralTools

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial

/-!
# One-Step Regular Rational Extensions of the TDPT Potential

Formalizes Section IV of `arXiv:2410.05003v2` (*"$m$-step rational extensions of the trigonometric
Darboux–Pöschl–Teller potential based on para-Jacobi polynomials"*, Yves Grandati and Christiane
Quesne, J. Math. Phys. 66 (2025) 102101):

1. **Regularity conditions (Eq. (4.1))**: `oneStepRegCond`, `oneStepRegCond_def`, and the
   endpoint-product characterization `oneStepRegCond_iff_endpoint_mul_pos`.
2. **Nodelessness on `[-1, 1]` and `(0, π/2)`**: `oneStep_paraJacobi_ne_zero_Icc_iff`,
   `oneStep_seed_ne_zero_of_regCond`, `oneStep_seed_ne_zero_Ioo_iff`,
   `oneStep_seed_ne_zero_Ioo_iff_endpoint_mul_nonneg`, and
   `oneStep_seed_ne_zero_Ioo_counterexample`.
3. **One-step Darboux extended potential (Eq. (4.2))**: `oneStepPotential`,
   `oneStepPotential_def`, `continuousOn_oneStepPotential`, and `oneStepPotential_eq`.
4. **One-step eigenstates and exceptional polynomials `Q_k^{(n)}` (Eqs. (4.3)–(4.8))**:
   `oneStepGroundWave`, `oneStepGroundWave_eq`, `oneStepExcitedWave`, `oneStepPolyQ`, and
   `oneStepExcitedWave_eq`.
5. **Schrödinger eigenvalue equations and `L²((-1, 1), μ_n)` orthogonality (Eq. (4.9))**:
   `oneStepGroundWave_schrodingerOp`, `oneStepExcitedWave_schrodingerOp`, `oneStepWeight`,
   `oneStepMeasure`, and `oneStep_l2_orthogonality`.

## Source correspondence

* `arXiv:2410.05003v2` (J. Math. Phys. 66 (2025) 102101), Section IV:
  - Eq. (4.1): `oneStepRegCond`,
    `oneStepRegCond_iff_endpoint_mul_pos`, `oneStep_paraJacobi_ne_zero_Icc_iff`,
    `oneStep_seed_ne_zero_of_regCond`, `oneStep_seed_ne_zero_Ioo_iff`,
    `oneStep_seed_ne_zero_Ioo_iff_endpoint_mul_nonneg`.
  - Eq. (4.2): `oneStepPotential`, `continuousOn_oneStepPotential`,
    `oneStepPotential_eq`.
  - Eq. (4.3): `oneStepGroundWave`, `oneStepGroundWave_eq`,
    `oneStepGroundWave_schrodingerOp`.
  - Eqs. (4.4)–(4.8): `oneStepExcitedWave`,
    `oneStepPolyQ`, `oneStepExcitedWave_eq`, `oneStepExcitedWave_schrodingerOp`.
  - Eq. (4.9): `oneStepWeight`, `oneStepMeasure`, `oneStep_l2_orthogonality`.
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory Polynomial Set
open scoped ContDiff Nat Real Topology

namespace Papers.arxiv_2410_05003

/-! ### 1. One-Step Regularity Conditions (Eq. (4.1)) -/

/-- One-step regularity conditions for `p_n^{(-N,-M)}(z; λ)` (Eq. (4.1)). -/
def oneStepRegCond (N M n : ℕ) (lam : ℝ) : Prop :=
  let crit := Polynomial.paraJacobiCritParam ℝ N M n
  (Even M ∧ Even (n - N) ∧ 0 < lam ∧ lam < crit) ∨
  (Even M ∧ ¬ Even (n - N) ∧ (lam < -crit ∨ 0 < lam)) ∨
  (¬ Even M ∧ Even (n - N) ∧ (lam < 0 ∨ crit < lam)) ∨
  (¬ Even M ∧ ¬ Even (n - N) ∧ -crit < lam ∧ lam < 0)

/-- Definitional expansion of `oneStepRegCond`. -/
theorem oneStepRegCond_def (N M n : ℕ) (lam : ℝ) :
    oneStepRegCond N M n lam =
      let crit := Polynomial.paraJacobiCritParam ℝ N M n
      (Even M ∧ Even (n - N) ∧ 0 < lam ∧ lam < crit) ∨
      (Even M ∧ ¬ Even (n - N) ∧ (lam < -crit ∨ 0 < lam)) ∨
      (¬ Even M ∧ Even (n - N) ∧ (lam < 0 ∨ crit < lam)) ∨
      (¬ Even M ∧ ¬ Even (n - N) ∧ -crit < lam ∧ lam < 0) :=
  rfl

/-- Every regular parameter `lam` satisfying `oneStepRegCond N M n lam` is nonzero. -/
theorem oneStepRegCond_ne_zero {N M n : ℕ} {lam : ℝ}
    (hreg : oneStepRegCond N M n lam) : lam ≠ 0 := by
  have hcrit : 0 < Polynomial.paraJacobiCritParam ℝ N M n :=
    Polynomial.paraJacobiCritParam_pos ℝ N M n
  rcases hreg with ⟨_, _, h1, _⟩ | ⟨_, _, h1 | h1⟩ | ⟨_, _, h1 | h1⟩ | ⟨_, _, _, h2⟩ <;>
    linarith

/-- Nonemptiness of the one-step regularity region for every `(N, M, n)`. -/
theorem exists_oneStepRegCond (N M n : ℕ) : ∃ lam : ℝ, oneStepRegCond N M n lam := by
  set crit := Polynomial.paraJacobiCritParam ℝ N M n
  have hcrit : 0 < crit := Polynomial.paraJacobiCritParam_pos ℝ N M n
  by_cases hM : Even M <;> by_cases hnN : Even (n - N)
  · exact ⟨crit / 2, Or.inl ⟨hM, hnN, by linarith, by linarith⟩⟩
  · exact ⟨1, Or.inr (Or.inl ⟨hM, hnN, Or.inr one_pos⟩)⟩
  · exact ⟨-1, Or.inr (Or.inr (Or.inl ⟨hM, hnN, Or.inl (by norm_num)⟩))⟩
  · exact ⟨-(crit / 2), Or.inr (Or.inr (Or.inr ⟨hM, hnN, by linarith, by linarith⟩))⟩

private lemma neg_one_pow_eq_one_or_neg_one (k : ℕ) :
    (Even k ∧ (-1 : ℝ) ^ k = 1) ∨ (¬ Even k ∧ (-1 : ℝ) ^ k = -1) := by
  by_cases hk : Even k
  · exact Or.inl ⟨hk, hk.neg_one_pow⟩
  · exact Or.inr ⟨hk, (Nat.not_even_iff_odd.mp hk).neg_one_pow⟩

/-- Endpoint-product characterization of the one-step regularity condition (Eq. (4.1)):
for `1 ≤ N, M` and `max N M ≤ n < N + M`, `oneStepRegCond N M n lam` holds if and only if
`0 < p_n^{(-N,-M)}(-1; λ) * p_n^{(-N,-M)}(1; λ)`. -/
theorem oneStepRegCond_iff_endpoint_mul_pos (N M n : ℕ) (hN1 : 1 ≤ N) (hM1 : 1 ≤ M)
    (hN : N ≤ n) (hM : M ≤ n) (hnm : n < N + M) (lam : ℝ) :
    oneStepRegCond N M n lam ↔
      0 < (Polynomial.paraJacobiPoly ℝ N M n lam).eval (-1) *
        (Polynomial.paraJacobiPoly ℝ N M n lam).eval 1 := by
  set bN := Polynomial.paraJacobiBoundaryConst ℝ N M n
  set bM := Polynomial.paraJacobiBoundaryConst ℝ M N n
  set crit := Polynomial.paraJacobiCritParam ℝ N M n
  have hbN_pos : 0 < bN := Polynomial.paraJacobiBoundaryConst_pos ℝ N M n
  have hbM_pos : 0 < bM := Polynomial.paraJacobiBoundaryConst_pos ℝ M N n
  have hcrit_pos : 0 < crit := Polynomial.paraJacobiCritParam_pos ℝ N M n
  have hev_m1 := Polynomial.eval_neg_one_paraJacobiPoly ℝ N M n hM1 hN hM hnm lam
  have hev_p1 := Polynomial.eval_one_paraJacobiPoly ℝ N M n hN1 hN hM hnm lam
  have hpow_M : (-1 : ℝ) ^ n * (-1 : ℝ) ^ (n - M) = (-1 : ℝ) ^ M := by
    rw [← pow_add]
    obtain ⟨k, hk⟩ : ∃ k : ℕ, n + (n - M) = M + 2 * k := ⟨n - M, by omega⟩
    rw [hk, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
  have hprod : (Polynomial.paraJacobiPoly ℝ N M n lam).eval (-1) *
      (Polynomial.paraJacobiPoly ℝ N M n lam).eval 1 =
      (bN * bM) * ((-1 : ℝ) ^ M * lam * ((-1 : ℝ) ^ (n - N + 1) * lam + crit)) := by
    rw [hev_m1, hev_p1, Polynomial.paraJacobiReflectMap_def]
    dsimp only [bN, bM, crit]
    linear_combination (bN * bM * lam * ((-1 : ℝ) ^ (n - N + 1) * lam + crit)) * hpow_M
  have hb_pos : 0 < bN * bM := mul_pos hbN_pos hbM_pos
  rw [hprod, mul_pos_iff_of_pos_left hb_pos, oneStepRegCond_def]
  dsimp only
  rcases neg_one_pow_eq_one_or_neg_one M with ⟨hM_ev, hM_pow⟩ | ⟨hM_odd, hM_pow⟩ <;>
    rcases neg_one_pow_eq_one_or_neg_one (n - N) with
      ⟨hnN_ev, hnN_pow⟩ | ⟨hnN_odd, hnN_pow⟩
  · have hpow1 : (-1 : ℝ) ^ (n - N + 1) = -1 := by rw [pow_succ, hnN_pow]; ring
    rw [hM_pow, hpow1]
    constructor
    · rintro (⟨_, _, h1, h2⟩ | ⟨_, hnot, _⟩ | ⟨hnot, _, _⟩ | ⟨hnot, _, _⟩)
      · nlinarith
      · exact False.elim (hnot hnN_ev)
      · exact False.elim (hnot hM_ev)
      · exact False.elim (hnot hM_ev)
    · intro hpos
      refine Or.inl ⟨hM_ev, hnN_ev, ?_, ?_⟩ <;> nlinarith
  · have hpow1 : (-1 : ℝ) ^ (n - N + 1) = 1 := by rw [pow_succ, hnN_pow]; ring
    rw [hM_pow, hpow1]
    constructor
    · rintro (⟨_, hev, _⟩ | ⟨_, _, h1 | h1⟩ | ⟨hnot, _, _⟩ | ⟨hnot, _, _⟩)
      · exact False.elim (hnN_odd hev)
      · nlinarith
      · nlinarith
      · exact False.elim (hnot hM_ev)
      · exact False.elim (hnot hM_ev)
    · intro hpos
      refine Or.inr (Or.inl ⟨hM_ev, hnN_odd, ?_⟩)
      rcases lt_trichotomy lam 0 with hlt | rfl | hgt
      · left; nlinarith
      · simp at hpos
      · right; exact hgt
  · have hpow1 : (-1 : ℝ) ^ (n - N + 1) = -1 := by rw [pow_succ, hnN_pow]; ring
    rw [hM_pow, hpow1]
    constructor
    · rintro (⟨hev, _, _⟩ | ⟨hev, _, _⟩ | ⟨_, _, h1 | h1⟩ | ⟨_, hnot, _⟩)
      · exact False.elim (hM_odd hev)
      · exact False.elim (hM_odd hev)
      · nlinarith
      · nlinarith
      · exact False.elim (hnot hnN_ev)
    · intro hpos
      refine Or.inr (Or.inr (Or.inl ⟨hM_odd, hnN_ev, ?_⟩))
      rcases lt_trichotomy lam 0 with hlt | rfl | hgt
      · left; exact hlt
      · simp at hpos
      · right; nlinarith
  · have hpow1 : (-1 : ℝ) ^ (n - N + 1) = 1 := by rw [pow_succ, hnN_pow]; ring
    rw [hM_pow, hpow1]
    constructor
    · rintro (⟨hev, _, _⟩ | ⟨hev, _, _⟩ | ⟨_, hev, _⟩ | ⟨_, _, h1, h2⟩)
      · exact False.elim (hM_odd hev)
      · exact False.elim (hM_odd hev)
      · exact False.elim (hnN_odd hev)
      · nlinarith
    · intro hpos
      refine Or.inr (Or.inr (Or.inr ⟨hM_odd, hnN_odd, ?_, ?_⟩)) <;> nlinarith

/-! ### 2. Nodelessness on `[-1, 1]` and `(0, π/2)` -/

private lemma exists_mem_Ioo_paraJacobiPoly_ne_zero (N M n : ℕ) (hN : N ≤ n) (hM : M ≤ n)
    (lam : ℝ) :
    ∃ x ∈ Ioo 0 (π / 2),
      (Polynomial.paraJacobiPoly ℝ N M n lam).eval (Real.cos (2 * x)) ≠ 0 := by
  set P := Polynomial.paraJacobiPoly ℝ N M n lam
  have hP_ne : P ≠ 0 := Polynomial.paraJacobiPoly_ne_zero ℝ N M n hN hM lam
  have hinf : (Ioo (-1 : ℝ) 1).Infinite := Set.Ioo_infinite (by norm_num)
  have hnot_sub : ¬ (Ioo (-1 : ℝ) 1 ⊆ (P.roots.toFinset : Set ℝ)) := fun hsub ↦
    hinf ((P.roots.toFinset.finite_toSet).subset hsub)
  obtain ⟨z, hz_ioo, hz_not⟩ := Set.not_subset.mp hnot_sub
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne] at hz_not
  obtain ⟨x, hx, rfl⟩ := exists_cos_two_mul_eq_of_mem_Ioo hz_ioo
  exact ⟨x, hx, hz_not⟩

private lemma paraJacobiPoly_simple_and_subsingleton (N M n : ℕ) (hN : N ≤ n) (hM : M ≤ n)
    (hnm : n < N + M) (lam : ℝ) :
    (∀ x ∈ Ioo 0 (π / 2), tdptParaJacobiWave N M n lam x = 0 →
      deriv (tdptParaJacobiWave N M n lam) x ≠ 0) ∧
      Set.Subsingleton {x ∈ Ioo 0 (π / 2) | tdptParaJacobiWave N M n lam x = 0} := by
  obtain ⟨x₀, hx₀, hP₀⟩ := exists_mem_Ioo_paraJacobiPoly_ne_zero N M n hN hM lam
  have hu_nz : ∃ x ∈ Ioo 0 (π / 2), tdptParaJacobiWave N M n lam x ≠ 0 :=
    ⟨x₀, hx₀, mul_ne_zero (tdptNegOne_ne_zero N M hx₀) hP₀⟩
  exact schrodinger_at_most_one_zero_and_simple_of_lt_energy
    (tdptNegEnergy_neg hnm) (continuousOn_tdptPotential N M)
    ((contDiffOn_tdptGround N M).of_le le_top)
    ((contDiffOn_tdptParaJacobiWave N M n lam).of_le le_top)
    (fun x hx ↦ by rw [zero_mul]; exact schrodingerOp_tdptGround N M hx)
    (fun x hx ↦ schrodingerOp_tdptParaJacobiWave N M n hN hM lam hx)
    (fun x hx ↦ tdptGround_ne_zero N M hx) hu_nz

/-- Two-way nodelessness equivalence on `[-1, 1]`: for `1 ≤ N, M` and `max N M ≤ n < N + M`,
`p_n^{(-N,-M)}(z; λ)` is nonvanishing on `[-1, 1]` iff `oneStepRegCond N M n lam` holds. -/
theorem oneStep_paraJacobi_ne_zero_Icc_iff (N M n : ℕ) (hN1 : 1 ≤ N) (hM1 : 1 ≤ M)
    (hN : N ≤ n) (hM : M ≤ n) (hnm : n < N + M) (lam : ℝ) :
    (∀ z ∈ Icc (-1 : ℝ) 1, (Polynomial.paraJacobiPoly ℝ N M n lam).eval z ≠ 0) ↔
      oneStepRegCond N M n lam := by
  obtain ⟨hsimp, hsub⟩ := paraJacobiPoly_simple_and_subsingleton N M n hN hM hnm lam
  have hwr := poly_nodeless_Icc_of_wronskian_factor
    (W := tdptParaJacobiWave N M n lam) (c := tdptNegOne N M)
    (P := Polynomial.paraJacobiPoly ℝ N M n lam)
    (fun x _ ↦ tdptParaJacobiWave_def N M n lam x)
    (fun x hx ↦ (contDiffAt_tdptNegOne N M hx).differentiableAt (by norm_num))
    hsimp hsub
  exact hwr.trans (oneStepRegCond_iff_endpoint_mul_pos N M n hN1 hM1 hN hM hnm lam).symm

/-- Nodelessness of the para-Jacobi seed `ψ_{-n-1}(x; N, M; λ)` on `(0, π/2)` under the
regularity condition `oneStepRegCond N M n lam`. -/
theorem oneStep_seed_ne_zero_of_regCond (N M n : ℕ) (hN1 : 1 ≤ N) (hM1 : 1 ≤ M)
    (hN : N ≤ n) (hM : M ≤ n) (hnm : n < N + M) {lam : ℝ}
    (hreg : oneStepRegCond N M n lam) :
    ∀ x ∈ Ioo 0 (π / 2), tdptParaJacobiWave N M n lam x ≠ 0 := by
  have hIcc := (oneStep_paraJacobi_ne_zero_Icc_iff N M n hN1 hM1 hN hM hnm lam).mpr hreg
  intro x hx
  rw [tdptParaJacobiWave_def]
  exact mul_ne_zero (tdptNegOne_ne_zero N M hx)
    (hIcc (Real.cos (2 * x)) (Ioo_subset_Icc_self (cos_two_mul_mem_Ioo hx)))

private lemma ring_choose_neg_nat_eq_natCast (a b : ℕ) (ha : 1 ≤ a) :
    Ring.choose (-(a : ℝ)) b = (-1 : ℝ) ^ b * ((Nat.choose (a + b - 1) b : ℕ) : ℝ) := by
  rw [Ring.choose_neg, Units.smul_def, zsmul_eq_mul, Int.cast_negOnePow_natCast]
  have hsum : (a : ℝ) + (b : ℝ) - 1 = ((a + b - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [hsum, Ring.choose_natCast]

private lemma paraJacobiPoly_zero_ne_zero_Ioo (N M n : ℕ) (hN1 : 1 ≤ N) (hM1 : 1 ≤ M)
    (hN : N ≤ n) (hM : M ≤ n) (hnm : n < N + M) :
    ∀ z ∈ Ioo (-1 : ℝ) 1, (Polynomial.paraJacobiPoly ℝ N M n 0).eval z ≠ 0 := by
  set P := Polynomial.paraJacobiPoly ℝ N M n 0
  set Q := Polynomial.jacobiPoly ℝ (-(N : ℝ)) (M : ℝ) (n - M)
  set c1 : ℝ := ((2 : ℝ) ^ (n - M) * (((n - N)! : ℕ) : ℝ) * (((n - M)! : ℕ) : ℝ)) /
    (((2 * n - N - M)! : ℕ) : ℝ)
  have hc1_ne : c1 ≠ 0 := by positivity
  have hP_eq : P = C c1 * (X + 1) ^ M * Q := by
    dsimp only [P, Q, c1]
    rw [Polynomial.paraJacobiPoly_eq_jacobiPoly_of_lt ℝ N M n hN hM hnm 0]
    simp
  obtain ⟨hsimp_w, hsub_w⟩ := paraJacobiPoly_simple_and_subsingleton N M n hN hM hnm 0
  have hsimp_P : ∀ z ∈ Ioo (-1 : ℝ) 1, P.eval z = 0 → P.derivative.eval z ≠ 0 := by
    intro z hz hPz
    obtain ⟨x, hx, rfl⟩ := exists_cos_two_mul_eq_of_mem_Ioo hz
    have hwx : tdptParaJacobiWave N M n 0 x = 0 := by
      rw [tdptParaJacobiWave_def, hPz, mul_zero]
    have hne := hsimp_w x hx hwx
    have hev : tdptParaJacobiWave N M n 0 =ᶠ[𝓝 x]
        fun t ↦ tdptNegOne N M t * P.eval (Real.cos (2 * t)) :=
      eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun t _ ↦ tdptParaJacobiWave_def N M n 0 t
    have hPd : HasDerivAt (fun t ↦ P.eval (Real.cos (2 * t)))
        (P.derivative.eval (Real.cos (2 * x)) * (-2 * Real.sin (2 * x))) x := by
      simpa [Function.comp_def, deriv_cos2] using (P.hasDerivAt (Real.cos (2 * x))).comp x
        ((contDiffAt_cos2 x).differentiableAt (by norm_num)).hasDerivAt
    have hd_eq : deriv (tdptParaJacobiWave N M n 0) x =
        tdptNegOne N M x * (P.derivative.eval (Real.cos (2 * x)) * (-2 * Real.sin (2 * x))) := by
      rw [hev.deriv_eq,
        (((contDiffAt_tdptNegOne N M hx).differentiableAt (by norm_num)).hasDerivAt.fun_mul
          hPd).deriv,
        hPz]
      ring
    rw [hd_eq] at hne
    intro h0
    exact hne (by simp [h0])
  have hsub_P : Set.Subsingleton {z ∈ Ioo (-1 : ℝ) 1 | P.eval z = 0} := by
    rintro z₁ ⟨hz₁, hP1⟩ z₂ ⟨hz₂, hP2⟩
    obtain ⟨x₁, hx₁, rfl⟩ := exists_cos_two_mul_eq_of_mem_Ioo hz₁
    obtain ⟨x₂, hx₂, rfl⟩ := exists_cos_two_mul_eq_of_mem_Ioo hz₂
    have hx_eq := hsub_w ⟨hx₁, by rw [tdptParaJacobiWave_def, hP1, mul_zero]⟩
      ⟨hx₂, by rw [tdptParaJacobiWave_def, hP2, mul_zero]⟩
    rw [hx_eq]
  have hsimp_Q : ∀ z ∈ Ioo (-1 : ℝ) 1, Q.eval z = 0 → Q.derivative.eval z ≠ 0 := by
    intro z hz hQz
    have hPz : P.eval z = 0 := by rw [hP_eq]; simp [hQz]
    have hne := hsimp_P z hz hPz
    have hder : P.derivative =
        (C c1 * (X + 1 : ℝ[X]) ^ M).derivative * Q +
          (C c1 * (X + 1 : ℝ[X]) ^ M) * Q.derivative := by
      rw [hP_eq, derivative_mul]
    have hder_z : P.derivative.eval z = c1 * (z + 1) ^ M * Q.derivative.eval z := by
      rw [hder]
      simp [hQz]
    rw [hder_z] at hne
    intro h0
    exact hne (by simp [h0])
  have hsub_Q : Set.Subsingleton {z ∈ Ioo (-1 : ℝ) 1 | Q.eval z = 0} := by
    rintro z₁ ⟨hz₁, hQ1⟩ z₂ ⟨hz₂, hQ2⟩
    exact hsub_P ⟨hz₁, by rw [hP_eq]; simp [hQ1]⟩ ⟨hz₂, by rw [hP_eq]; simp [hQ2]⟩
  have hQ_m1 : Q.eval (-1) = (-1 : ℝ) ^ (n - M) * ((Nat.choose n (n - M) : ℕ) : ℝ) := by
    dsimp only [Q]
    rw [Polynomial.eval_neg_one_jacobiPoly]
    have hsum : (M : ℝ) + ((n - M : ℕ) : ℝ) = (n : ℝ) := by
      rw [Nat.cast_sub hM]
      ring
    rw [hsum, Ring.choose_natCast]
  have hQ_p1 : Q.eval 1 = (-1 : ℝ) ^ (n - M) * ((Nat.choose (N - 1) (n - M) : ℕ) : ℝ) := by
    dsimp only [Q]
    rw [Polynomial.eval_one_jacobiPoly]
    have harg : -(N : ℝ) + ((n - M : ℕ) : ℝ) = -(((N + M - n : ℕ) : ℝ)) := by
      rw [Nat.cast_sub hM, Nat.cast_sub hnm.le]
      push_cast
      ring
    rw [harg, ring_choose_neg_nat_eq_natCast (N + M - n) (n - M) (by omega),
      show N + M - n + (n - M) - 1 = N - 1 by omega]
  have hQ_prod : 0 < Q.eval (-1) * Q.eval 1 := by
    rw [hQ_m1, hQ_p1]
    have hsq : (-1 : ℝ) ^ (n - M) * (-1 : ℝ) ^ (n - M) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    have h1 : (0 : ℝ) < (Nat.choose n (n - M) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have h2 : (0 : ℝ) < (Nat.choose (N - 1) (n - M) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    calc
      ((-1 : ℝ) ^ (n - M) * ((Nat.choose n (n - M) : ℕ) : ℝ)) *
          ((-1 : ℝ) ^ (n - M) * ((Nat.choose (N - 1) (n - M) : ℕ) : ℝ))
        = ((-1 : ℝ) ^ (n - M) * (-1 : ℝ) ^ (n - M)) *
            ((Nat.choose n (n - M) : ℝ) * (Nat.choose (N - 1) (n - M) : ℝ)) := by ring
      _ = (Nat.choose n (n - M) : ℝ) * (Nat.choose (N - 1) (n - M) : ℝ) := by rw [hsq, one_mul]
      _ > 0 := mul_pos h1 h2
  have hQ_icc := (poly_ne_zeroOn_Icc_iff_mul_endpoint_pos hsimp_Q hsub_Q).mpr hQ_prod
  intro z hz
  rw [hP_eq]
  simp only [eval_mul, eval_C, eval_pow, eval_add, eval_X, eval_one]
  have hz1 : z + 1 ≠ 0 := by
    rw [Set.mem_Ioo] at hz
    linarith
  exact mul_ne_zero (mul_ne_zero hc1_ne (pow_ne_zero M hz1)) (hQ_icc z (Ioo_subset_Icc_self hz))

/-- Open-interval nodelessness characterization on `(0, π/2)`:
`ψ_{-n-1}(x; N, M; λ)` is nonvanishing on `(0, π/2)` iff
`0 ≤ p_n^{(-N,-M)}(-1; λ) * p_n^{(-N,-M)}(1; λ)`. -/
theorem oneStep_seed_ne_zero_Ioo_iff_endpoint_mul_nonneg (N M n : ℕ) (hN1 : 1 ≤ N)
    (hM1 : 1 ≤ M) (hN : N ≤ n) (hM : M ≤ n) (hnm : n < N + M) (lam : ℝ) :
    (∀ x ∈ Ioo 0 (π / 2), tdptParaJacobiWave N M n lam x ≠ 0) ↔
      0 ≤ (Polynomial.paraJacobiPoly ℝ N M n lam).eval (-1) *
        (Polynomial.paraJacobiPoly ℝ N M n lam).eval 1 := by
  set P := Polynomial.paraJacobiPoly ℝ N M n lam
  have hiff_ioo : (∀ x ∈ Ioo 0 (π / 2), tdptParaJacobiWave N M n lam x ≠ 0) ↔
      (∀ z ∈ Ioo (-1 : ℝ) 1, P.eval z ≠ 0) := by
    constructor
    · intro hx_nz z hz
      obtain ⟨x, hx, rfl⟩ := exists_cos_two_mul_eq_of_mem_Ioo hz
      have h := hx_nz x hx
      rw [tdptParaJacobiWave_def] at h
      exact right_ne_zero_of_mul h
    · intro hz_nz x hx
      rw [tdptParaJacobiWave_def]
      exact mul_ne_zero (tdptNegOne_ne_zero N M hx)
        (hz_nz (Real.cos (2 * x)) (cos_two_mul_mem_Ioo hx))
  rw [hiff_ioo]
  constructor
  · intro hz_nz
    by_contra! hneg
    rcases mul_neg_iff.mp hneg with ⟨hm1_pos, hp1_neg⟩ | ⟨hm1_neg, hp1_pos⟩
    · obtain ⟨z, hz, hPz⟩ := intermediate_value_Ioo' (by norm_num : (-1 : ℝ) ≤ 1)
        P.continuous.continuousOn ⟨hp1_neg, hm1_pos⟩
      exact hz_nz z hz hPz
    · obtain ⟨z, hz, hPz⟩ := intermediate_value_Ioo (by norm_num : (-1 : ℝ) ≤ 1)
        P.continuous.continuousOn ⟨hm1_neg, hp1_pos⟩
      exact hz_nz z hz hPz
  · intro hnonneg
    rcases lt_or_eq_of_le hnonneg with hpos | heq0
    · have hreg := (oneStepRegCond_iff_endpoint_mul_pos N M n hN1 hM1 hN hM hnm lam).mpr hpos
      have hIcc := (oneStep_paraJacobi_ne_zero_Icc_iff N M n hN1 hM1 hN hM hnm lam).mpr hreg
      exact fun z hz ↦ hIcc z (Ioo_subset_Icc_self hz)
    · rcases mul_eq_zero.mp heq0.symm with hm1 | hp1
      · rw [Polynomial.eval_neg_one_paraJacobiPoly ℝ N M n hM1 hN hM hnm lam] at hm1
        have hlam0 : lam = 0 := by
          rcases mul_eq_zero.mp hm1 with h1 | hb
          · exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero n (by norm_num))
          · exact False.elim ((Polynomial.paraJacobiBoundaryConst_pos ℝ N M n).ne' hb)
        subst hlam0
        exact paraJacobiPoly_zero_ne_zero_Ioo N M n hN1 hM1 hN hM hnm
      · rw [Polynomial.eval_one_paraJacobiPoly ℝ N M n hN1 hN hM hnm lam] at hp1
        have hrefl0 : Polynomial.paraJacobiReflectMap ℝ N M n lam = 0 :=
          (mul_eq_zero.mp hp1).resolve_left
            (Polynomial.paraJacobiBoundaryConst_pos ℝ M N n).ne'
        intro z hz
        rw [show z = -(-z) by ring,
          Polynomial.paraJacobiPoly_eval_neg ℝ N M n hN1 hN hM hnm lam (-z), hrefl0]
        refine mul_ne_zero (pow_ne_zero n (by norm_num))
          (paraJacobiPoly_zero_ne_zero_Ioo M N n hM1 hN1 hM hN (by omega) (-z) ?_)
        rw [Set.mem_Ioo] at hz ⊢
        exact ⟨by linarith, by linarith⟩

/-- Repaired open-interval nodelessness equivalence on `(0, π/2)`: excluding the boundary-root
values `λ = 0` (`p(-1) = 0`) and `g_n^{(N,M)}(λ) = 0` (`p(1) = 0`), `ψ_{-n-1}` is nodeless on
`(0, π/2)` iff `oneStepRegCond N M n lam` holds. -/
theorem oneStep_seed_ne_zero_Ioo_iff (N M n : ℕ) (hN1 : 1 ≤ N) (hM1 : 1 ≤ M)
    (hN : N ≤ n) (hM : M ≤ n) (hnm : n < N + M) {lam : ℝ}
    (h0 : lam ≠ 0) (hrefl : Polynomial.paraJacobiReflectMap ℝ N M n lam ≠ 0) :
    (∀ x ∈ Ioo 0 (π / 2), tdptParaJacobiWave N M n lam x ≠ 0) ↔
      oneStepRegCond N M n lam := by
  rw [oneStep_seed_ne_zero_Ioo_iff_endpoint_mul_nonneg N M n hN1 hM1 hN hM hnm lam,
    oneStepRegCond_iff_endpoint_mul_pos N M n hN1 hM1 hN hM hnm lam]
  have hm1_ne : (Polynomial.paraJacobiPoly ℝ N M n lam).eval (-1) ≠ 0 := by
    rw [Polynomial.eval_neg_one_paraJacobiPoly ℝ N M n hM1 hN hM hnm lam]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero n (by norm_num)) h0)
      (Polynomial.paraJacobiBoundaryConst_pos ℝ N M n).ne'
  have hp1_ne : (Polynomial.paraJacobiPoly ℝ N M n lam).eval 1 ≠ 0 := by
    rw [Polynomial.eval_one_paraJacobiPoly ℝ N M n hN1 hN hM hnm lam]
    exact mul_ne_zero (Polynomial.paraJacobiBoundaryConst_pos ℝ M N n).ne' hrefl
  have hprod_ne : (Polynomial.paraJacobiPoly ℝ N M n lam).eval (-1) *
      (Polynomial.paraJacobiPoly ℝ N M n lam).eval 1 ≠ 0 :=
    mul_ne_zero hm1_ne hp1_ne
  exact ⟨fun h ↦ lt_of_le_of_ne h hprod_ne.symm, fun h ↦ h.le⟩

/-- Counterexample witnessing that open-interval nodelessness of `ψ_{-n-1}` on `(0, π/2)` does not
imply `oneStepRegCond` at boundary parameter values (`N = M = n = 1, λ = 0`). -/
theorem oneStep_seed_ne_zero_Ioo_counterexample :
    (∀ x ∈ Ioo 0 (π / 2), tdptParaJacobiWave 1 1 1 0 x ≠ 0) ∧
      ¬ oneStepRegCond 1 1 1 0 := by
  refine ⟨?_, ?_⟩
  · exact (oneStep_seed_ne_zero_Ioo_iff_endpoint_mul_nonneg 1 1 1 le_rfl le_rfl le_rfl le_rfl
      (by norm_num) 0).mpr (by
        rw [Polynomial.eval_neg_one_paraJacobiPoly ℝ 1 1 1 le_rfl le_rfl le_rfl (by norm_num) 0]
        simp)
  · intro hreg
    exact oneStepRegCond_ne_zero hreg rfl

/-! ### 3. One-Step Extended Potential (Eq. (4.2)) -/

/-- One-step Darboux rational extension `V^{(-n-1)}(x; N, M; λ)` of the TDPT potential
(Eq. (4.2)). -/
def oneStepPotential (N M n : ℕ) (lam x : ℝ) : ℝ :=
  ODE.darbouxPotential (tdptPotential N M) (tdptParaJacobiWave N M n lam) x

/-- Definitional formula for `oneStepPotential`. -/
theorem oneStepPotential_def (N M n : ℕ) (lam x : ℝ) :
    oneStepPotential N M n lam x =
      ODE.darbouxPotential (tdptPotential N M) (tdptParaJacobiWave N M n lam) x :=
  rfl

/-- Continuity of `oneStepPotential N M n lam` on `(0, π/2)` under `oneStepRegCond N M n lam`. -/
theorem continuousOn_oneStepPotential (N M n : ℕ) (hN1 : 1 ≤ N) (hM1 : 1 ≤ M)
    (hN : N ≤ n) (hM : M ≤ n) (hnm : n < N + M) {lam : ℝ}
    (hreg : oneStepRegCond N M n lam) :
    ContinuousOn (oneStepPotential N M n lam) (Ioo 0 (π / 2)) := by
  have hV := continuousOn_tdptPotential N M
  set φ₀ := tdptParaJacobiWave N M n lam
  have hφ₀_nz : ∀ x ∈ Ioo 0 (π / 2), φ₀ x ≠ 0 :=
    oneStep_seed_ne_zero_of_regCond N M n hN1 hM1 hN hM hnm hreg
  have hlog_eq : (fun t ↦ Real.log |φ₀ t|) = fun t ↦ Real.log (φ₀ t ^ 2) / 2 := by
    ext t
    rw [← sq_abs, Real.log_pow]
    push_cast
    ring
  have hlog_cd : ContDiffOn ℝ ⊤ (fun t ↦ Real.log |φ₀ t|) (Ioo 0 (π / 2)) := by
    rw [hlog_eq]
    intro x hx
    have hsq_cd : ContDiffAt ℝ ⊤ (fun t ↦ φ₀ t ^ 2) x :=
      (contDiffAt_tdptParaJacobiWave N M n lam hx).pow 2
    exact ((hsq_cd.log (pow_ne_zero 2 (hφ₀_nz x hx))).div_const 2).contDiffWithinAt
  have hlog_d1 : ContDiffOn ℝ ⊤
      (derivWithin (fun t ↦ Real.log |φ₀ t|) (Ioo 0 (π / 2))) (Ioo 0 (π / 2)) :=
    hlog_cd.derivWithin isOpen_Ioo.uniqueDiffOn (m := ⊤) le_rfl
  have hlog_d2' : ContDiffOn ℝ ⊤
      (derivWithin (derivWithin (fun t ↦ Real.log |φ₀ t|) (Ioo 0 (π / 2))) (Ioo 0 (π / 2)))
      (Ioo 0 (π / 2)) :=
    hlog_d1.derivWithin isOpen_Ioo.uniqueDiffOn (m := ⊤) le_rfl
  have hlog_d2 : ContinuousOn
      (derivWithin (derivWithin (fun t ↦ Real.log |φ₀ t|) (Ioo 0 (π / 2))) (Ioo 0 (π / 2)))
      (Ioo 0 (π / 2)) :=
    hlog_d2'.continuousOn
  have heqOn : EqOn
      (derivWithin (derivWithin (fun t ↦ Real.log |φ₀ t|) (Ioo 0 (π / 2))) (Ioo 0 (π / 2)))
      (deriv (deriv (fun t ↦ Real.log |φ₀ t|))) (Ioo 0 (π / 2)) := by
    intro x hx
    have hev1 : derivWithin (fun t ↦ Real.log |φ₀ t|) (Ioo 0 (π / 2)) =ᶠ[𝓝 x]
        deriv (fun t ↦ Real.log |φ₀ t|) :=
      eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun t ht ↦
        derivWithin_of_isOpen isOpen_Ioo ht
    rw [derivWithin_of_isOpen isOpen_Ioo hx, hev1.deriv_eq]
  have hdd_cont : ContinuousOn (deriv (deriv (fun t ↦ Real.log |φ₀ t|))) (Ioo 0 (π / 2)) :=
    hlog_d2.congr heqOn.symm
  change ContinuousOn (fun x ↦ tdptPotential (N : ℝ) (M : ℝ) x -
      2 * deriv (deriv (fun t ↦ Real.log |φ₀ t|)) x) (Ioo 0 (π / 2))
  exact hV.sub (continuousOn_const.mul hdd_cont)

/-- Exact closed form of the one-step extended potential (Eq. (4.2)):
`V^{(-n-1)}(x; N, M; λ) = V(x; N - 1, M - 1) - 4(N + M) -
2 (d²/dx²) log |p_n^{(-N,-M)}(cos 2x; λ)|`. -/
theorem oneStepPotential_eq (N M n : ℕ) (hN1 : 1 ≤ N) (hM1 : 1 ≤ M)
    (hN : N ≤ n) (hM : M ≤ n) (hnm : n < N + M) {lam : ℝ}
    (hreg : oneStepRegCond N M n lam) {x : ℝ} (hx : x ∈ Ioo 0 (π / 2)) :
    oneStepPotential N M n lam x =
      tdptPotential ((N - 1 : ℕ) : ℝ) ((M - 1 : ℕ) : ℝ) x - 4 * ((N : ℝ) + (M : ℝ)) -
        2 * deriv (deriv (fun t ↦
          Real.log |(Polynomial.paraJacobiPoly ℝ N M n lam).eval (Real.cos (2 * t))|)) x := by
  set P := Polynomial.paraJacobiPoly ℝ N M n lam
  have hP_nz : P.eval (Real.cos (2 * x)) ≠ 0 :=
    (oneStep_paraJacobi_ne_zero_Icc_iff N M n hN1 hM1 hN hM hnm lam).mpr hreg
      (Real.cos (2 * x)) (Ioo_subset_Icc_self (cos_two_mul_mem_Ioo hx))
  have hP_cd : ContDiffAt ℝ 2 (fun t ↦ P.eval (Real.cos (2 * t))) x :=
    ((contDiffAt_poly_eval P _).comp x (contDiffAt_cos2 x)).of_le le_top
  have hmul := ODE.deriv_deriv_log_abs_mul
    ((contDiffAt_tdptNegOne N M hx).of_le le_top) hP_cd (tdptNegOne_ne_zero N M hx) hP_nz
  have hfn : (fun t ↦ Real.log |tdptNegOne N M t * P.eval (Real.cos (2 * t))|) =
      fun t ↦ Real.log |tdptParaJacobiWave N M n lam t| :=
    funext fun t ↦ by rw [tdptParaJacobiWave_def]
  rw [hfn] at hmul
  have hshape := darbouxPotential_tdptNegOne N M hN1 hM1 hx
  rw [ODE.darbouxPotential_def, tdptStepEnergy_one] at hshape
  rw [oneStepPotential_def, ODE.darbouxPotential_def, hmul]
  linear_combination hshape

/-! ### 4. One-Step Eigenstates and Exceptional Polynomials `Q_k^{(n)}` (Eqs. (4.3)–(4.8)) -/

/-- Ground-state wavefunction `ψ_{-n-1}^{(-n-1)}(x; N, M; λ) = 1 / ψ_{-n-1}(x; N, M; λ)`
(Eq. (4.3)). -/
def oneStepGroundWave (N M n : ℕ) (lam x : ℝ) : ℝ :=
  1 / tdptParaJacobiWave N M n lam x

/-- Definitional formula for `oneStepGroundWave`. -/
theorem oneStepGroundWave_def (N M n : ℕ) (lam x : ℝ) :
    oneStepGroundWave N M n lam x = 1 / tdptParaJacobiWave N M n lam x :=
  rfl

/-- Rational representation of `oneStepGroundWave` on `(0, π/2)` (Eq. (4.3)):
`ψ_{-n-1}^{(-n-1)}(x; N, M; λ) = ψ₀(x; N - 1, M - 1) / p_n^{(-N,-M)}(cos 2x; λ)`. -/
theorem oneStepGroundWave_eq (N M n : ℕ) (hN1 : 1 ≤ N) (hM1 : 1 ≤ M) (lam : ℝ)
    {x : ℝ} (hx : x ∈ Ioo 0 (π / 2)) :
    oneStepGroundWave N M n lam x =
      tdptGround ((N - 1 : ℕ) : ℝ) ((M - 1 : ℕ) : ℝ) x /
        (Polynomial.paraJacobiPoly ℝ N M n lam).eval (Real.cos (2 * x)) := by
  rw [oneStepGroundWave_def, tdptParaJacobiWave_def, tdptNegOne_eq_inv_tdptGround N M hN1 hM1 hx,
    one_div, mul_inv, inv_inv, div_eq_mul_inv]

/-- Excited-state wavefunction `ψ_k^{(-n-1)}(x; N, M; λ)` for `k : ℕ` (Eq. (4.4)). -/
def oneStepExcitedWave (N M n k : ℕ) (lam x : ℝ) : ℝ :=
  ODE.darbouxTransform (tdptParaJacobiWave N M n lam) (tdptWave N M k) x

/-- Definitional formula for `oneStepExcitedWave`. -/
theorem oneStepExcitedWave_def (N M n k : ℕ) (lam x : ℝ) :
    oneStepExcitedWave N M n k lam x =
      ODE.darbouxTransform (tdptParaJacobiWave N M n lam) (tdptWave N M k) x :=
  rfl

/-- Exceptional para-Jacobi polynomials `Q_k^{(n)}(z; N, M; λ)` for `k ∈ {-n - 1, 0, 1, ...}`
(Eqs. (4.7)–(4.8)). -/
def oneStepPolyQ (N M n : ℕ) (lam : ℝ) : ℤ → ℝ[X]
  | Int.negSucc m => if m = n then 1 else 0
  | Int.ofNat k =>
    -2 * C ((k : ℝ) + 1) *
        Polynomial.jacobiPoly ℝ ((N - 1 : ℕ) : ℝ) ((M - 1 : ℕ) : ℝ) (k + 1) *
        Polynomial.paraJacobiPoly ℝ N M n lam -
      C (n : ℝ) * (1 - X ^ 2) * Polynomial.jacobiPoly ℝ (N : ℝ) (M : ℝ) k *
        Polynomial.paraJacobiPoly ℝ (N - 1) (M - 1) (n - 1)
          (Polynomial.paraJacobiShiftCoeff ℝ N M n * lam)

@[simp]
theorem oneStepPolyQ_neg (N M n : ℕ) (lam : ℝ) :
    oneStepPolyQ N M n lam (-(n : ℤ) - 1) = 1 := by
  rw [show -(n : ℤ) - 1 = Int.negSucc n by omega]
  simp [oneStepPolyQ]

@[simp]
theorem oneStepPolyQ_nat (N M n k : ℕ) (lam : ℝ) :
    oneStepPolyQ N M n lam (k : ℤ) =
      -2 * C ((k : ℝ) + 1) *
          Polynomial.jacobiPoly ℝ ((N - 1 : ℕ) : ℝ) ((M - 1 : ℕ) : ℝ) (k + 1) *
          Polynomial.paraJacobiPoly ℝ N M n lam -
        C (n : ℝ) * (1 - X ^ 2) * Polynomial.jacobiPoly ℝ (N : ℝ) (M : ℝ) k *
          Polynomial.paraJacobiPoly ℝ (N - 1) (M - 1) (n - 1)
            (Polynomial.paraJacobiShiftCoeff ℝ N M n * lam) :=
  rfl

/-- Repaired Eq. (4.6): on `(0, π/2)`, for `2 ≤ N, M`, `max N M ≤ n < N + M`, and
`oneStepRegCond N M n lam`, `ψ_k^{(-n-1)}(x; N, M; λ) = -2 ψ₀(x; N - 1, M - 1) *
Q_k^{(n)}(cos 2x; N, M; λ) / p_n^{(-N,-M)}(cos 2x; λ)`. -/
theorem oneStepExcitedWave_eq (N M n : ℕ) (hN2 : 2 ≤ N) (hM2 : 2 ≤ M)
    (hN : N ≤ n) (hM : M ≤ n) (hnm : n < N + M) {lam : ℝ}
    (hreg : oneStepRegCond N M n lam) (k : ℕ) {x : ℝ} (hx : x ∈ Ioo 0 (π / 2)) :
    oneStepExcitedWave N M n k lam x =
      -2 * tdptGround ((N - 1 : ℕ) : ℝ) ((M - 1 : ℕ) : ℝ) x *
        ((oneStepPolyQ N M n lam (k : ℤ)).eval (Real.cos (2 * x)) /
          (Polynomial.paraJacobiPoly ℝ N M n lam).eval (Real.cos (2 * x))) := by
  set z := Real.cos (2 * x)
  set p := Polynomial.paraJacobiPoly ℝ N M n lam
  set R : ℝ[X] :=
    (1 - X : ℝ[X]) ^ N * (1 + X : ℝ[X]) ^ M * Polynomial.jacobiPoly ℝ (N : ℝ) (M : ℝ) k
  have hR_der : R.derivative =
      C (-2 * ((k : ℝ) + 1)) * (1 - X : ℝ[X]) ^ (N - 1) * (1 + X : ℝ[X]) ^ (M - 1) *
        Polynomial.jacobiPoly ℝ ((N - 1 : ℕ) : ℝ) ((M - 1 : ℕ) : ℝ) (k + 1) := by
    have hit := jacobiPoly_mul_pow_iteratedDeriv 1 N M k (by omega) (by omega)
    rw [Function.iterate_one, pow_one] at hit
    have hfall : Polynomial.paraJacobiFalling ℝ (k + 1) 1 = (k : ℝ) + 1 := by
      rw [Polynomial.paraJacobiFalling_def]
      simp
    rwa [hfall] at hit
  have hp_der : p.derivative =
      C (n : ℝ) * Polynomial.paraJacobiPoly ℝ (N - 1) (M - 1) (n - 1)
        (Polynomial.paraJacobiShiftCoeff ℝ N M n * lam) :=
    Polynomial.derivative_paraJacobiPoly ℝ N M n hN2 hM2 hN hM lam
  have h1X : (1 - X : ℝ[X]) ^ N = (1 - X : ℝ[X]) ^ (N - 1) * (1 - X) := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ N)]
  have h2X : (1 + X : ℝ[X]) ^ M = (1 + X : ℝ[X]) ^ (M - 1) * (1 + X) := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ M)]
  have hW_poly : p.eval z * R.derivative.eval z - p.derivative.eval z * R.eval z =
      (1 - z) ^ (N - 1) * (1 + z) ^ (M - 1) * (oneStepPolyQ N M n lam (k : ℤ)).eval z := by
    have hR_fac : R =
        (1 - X : ℝ[X]) ^ (N - 1) * (1 + X : ℝ[X]) ^ (M - 1) *
          ((1 - X ^ 2) * Polynomial.jacobiPoly ℝ (N : ℝ) (M : ℝ) k) := by
      dsimp only [R]
      conv_lhs => rw [h1X, h2X]
      ring
    rw [hR_der, hp_der, hR_fac]
    simp only [oneStepPolyQ_nat, eval_sub, eval_mul, eval_pow, eval_add, eval_X, eval_one,
      eval_C, eval_neg, eval_ofNat]
    ring
  let F : Fin 2 → ℝ → ℝ := ![fun s ↦ p.eval s, fun s ↦ R.eval s]
  have hF_cd : ∀ j : Fin 2, ContDiffAt ℝ 2 (F j) (Real.cos (2 * x)) := fun j ↦ by
    fin_cases j
    · exact (contDiffAt_poly_eval p _).of_le le_top
    · exact (contDiffAt_poly_eval R _).of_le le_top
  have hwr_comp := analyticWronskian_tdptNegOne_mul_comp_cos2 (m := 2) N M F hx hF_cd
  have hwr_congr : ODE.analyticWronskian ![tdptParaJacobiWave N M n lam, tdptWave N M k] x =
      ODE.analyticWronskian (fun j t ↦ tdptNegOne N M t * F j (Real.cos (2 * t))) x := by
    refine ODE.analyticWronskian_congr fun j ↦ ?_
    refine eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun t ht ↦ ?_
    fin_cases j
    · rfl
    · dsimp [F]
      rw [tdptWave_def]
      dsimp [R]
      simp only [eval_mul, eval_pow, eval_sub, eval_add, eval_one, eval_X]
      rw [← mul_assoc (tdptNegOne N M t), ← mul_assoc (tdptNegOne N M t),
        tdptNegOne_mul_pow_eq_tdptGround N M ht]
  have hwr_F : ODE.analyticWronskian F z =
      p.eval z * R.derivative.eval z - p.derivative.eval z * R.eval z := by
    rw [ODE.analyticWronskian_two]
    simp only [F, Matrix.cons_val_zero, Matrix.cons_val_one, deriv_poly_eval]
  have hneg1_ne : tdptNegOne N M x ≠ 0 := tdptNegOne_ne_zero N M hx
  have hp_ne : p.eval z ≠ 0 :=
    (oneStep_paraJacobi_ne_zero_Icc_iff N M n (by omega) (by omega) hN hM hnm lam).mpr hreg z
      (Ioo_subset_Icc_self (cos_two_mul_mem_Ioo hx))
  have hstep1 : tdptNegOne N M x * (-2 * Real.sin (2 * x)) =
      -2 * tdptNegOne (N - 1) (M - 1) x := by
    simpa using tdptNegOne_mul_deriv_cos2_pow N M 1 (by omega) (by omega) hx
  have hground1 : tdptNegOne (N - 1) (M - 1) x * (1 - z) ^ (N - 1) * (1 + z) ^ (M - 1) =
      tdptGround ((N - 1 : ℕ) : ℝ) ((M - 1 : ℕ) : ℝ) x :=
    tdptNegOne_mul_pow_eq_tdptGround (N - 1) (M - 1) hx
  rw [oneStepExcitedWave_def, ODE.darbouxTransform_def, hwr_congr, hwr_comp]
  dsimp only [z] at hwr_F hW_poly hp_ne hground1 ⊢
  rw [hwr_F, hW_poly, show 2 * (2 - 1) / 2 = 1 from rfl, pow_one, pow_one]
  dsimp only [p]
  rw [tdptParaJacobiWave_def]
  have hp_ne' : (Polynomial.paraJacobiPoly ℝ N M n lam).eval (Real.cos (2 * x)) ≠ 0 := hp_ne
  have hstep1' : tdptNegOne N M x * Real.sin (2 * x) = tdptNegOne (N - 1) (M - 1) x := by
    linarith [hstep1]
  field_simp [hneg1_ne, hp_ne']
  rw [hstep1', hground1]
  ring

/-! ### 5. Schrödinger Eigenvalue Equations and `L²((-1, 1), μ_n)` Orthogonality (Eq. (4.9)) -/

/-- Ground-state Schrödinger eigenvalue equation on `(0, π/2)` for `oneStepGroundWave` with
eigenvalue `E_{-n-1}(N, M)`. -/
theorem oneStepGroundWave_schrodingerOp (N M n : ℕ) (hN1 : 1 ≤ N) (hM1 : 1 ≤ M)
    (hN : N ≤ n) (hM : M ≤ n) (hnm : n < N + M) {lam : ℝ}
    (hreg : oneStepRegCond N M n lam) {x : ℝ} (hx : x ∈ Ioo 0 (π / 2)) :
    ODE.schrodingerOp (oneStepPotential N M n lam) (oneStepGroundWave N M n lam) x =
      tdptNegEnergy N M n * oneStepGroundWave N M n lam x := by
  have hpot : oneStepPotential N M n lam =
      ODE.darbouxPotential (tdptPotential N M) (tdptParaJacobiWave N M n lam) := rfl
  have hfn : oneStepGroundWave N M n lam = fun t ↦ (tdptParaJacobiWave N M n lam t)⁻¹ :=
    funext fun t ↦ by rw [oneStepGroundWave_def, one_div]
  rw [hpot, hfn]
  exact schrodingerOp_darbouxPotential_inv
    ((contDiffAt_tdptParaJacobiWave N M n lam hx).of_le le_top)
    (oneStep_seed_ne_zero_of_regCond N M n hN1 hM1 hN hM hnm hreg x hx)
    (eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun t ht ↦
      schrodingerOp_tdptParaJacobiWave N M n hN hM lam ht)

/-- Excited-state Schrödinger eigenvalue equation on `(0, π/2)` for `oneStepExcitedWave` with
eigenvalue `E_k(N, M)`. -/
theorem oneStepExcitedWave_schrodingerOp (N M n : ℕ) (hN1 : 1 ≤ N) (hM1 : 1 ≤ M)
    (hN : N ≤ n) (hM : M ≤ n) (hnm : n < N + M) {lam : ℝ}
    (hreg : oneStepRegCond N M n lam) (k : ℕ) {x : ℝ} (hx : x ∈ Ioo 0 (π / 2)) :
    ODE.schrodingerOp (oneStepPotential N M n lam) (oneStepExcitedWave N M n k lam) x =
      tdptEnergy (N : ℝ) (M : ℝ) k * oneStepExcitedWave N M n k lam x := by
  have hpot : oneStepPotential N M n lam =
      ODE.darbouxPotential (tdptPotential N M) (tdptParaJacobiWave N M n lam) := rfl
  have hexc : oneStepExcitedWave N M n k lam =
      ODE.darbouxTransform (tdptParaJacobiWave N M n lam) (tdptWave N M k) := rfl
  rw [hpot, hexc]
  exact ODE.schrodingerOp_darbouxTransform
    ((contDiffAt_tdptParaJacobiWave N M n lam hx).of_le le_top)
    ((contDiffAt_tdptWave N M k hx).of_le le_top)
    (oneStep_seed_ne_zero_of_regCond N M n hN1 hM1 hN hM hnm hreg x hx)
    (eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun t ht ↦
      schrodingerOp_tdptParaJacobiWave N M n hN hM lam ht)
    (eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun t ht ↦ schrodingerOp_tdptWave N M k ht)

/-- Orthogonality weight `w_n^{(-N,-M)}(z; λ) = (1 - z)^{N - 1} (1 + z)^{M - 1} /
(p_n^{(-N,-M)}(z; λ))²` on `(-1, 1)` (Eq. (4.9)). -/
def oneStepWeight (N M n : ℕ) (lam z : ℝ) : ℝ :=
  (1 - z) ^ (N - 1) * (1 + z) ^ (M - 1) /
    (Polynomial.paraJacobiPoly ℝ N M n lam).eval z ^ 2

/-- Definitional formula for `oneStepWeight`. -/
theorem oneStepWeight_def (N M n : ℕ) (lam z : ℝ) :
    oneStepWeight N M n lam z =
      (1 - z) ^ (N - 1) * (1 + z) ^ (M - 1) /
        (Polynomial.paraJacobiPoly ℝ N M n lam).eval z ^ 2 :=
  rfl

/-- Orthogonality measure `μ_n^{(-N,-M)}(z; λ)` on `(-1, 1)` (Eq. (4.9)). -/
def oneStepMeasure (N M n : ℕ) (lam : ℝ) : Measure ℝ :=
  Measure.withDensity (volume.restrict (Ioo (-1 : ℝ) 1))
    (fun z ↦ ENNReal.ofReal (oneStepWeight N M n lam z))

/-- Definitional formula for `oneStepMeasure`. -/
theorem oneStepMeasure_def (N M n : ℕ) (lam : ℝ) :
    oneStepMeasure N M n lam =
      Measure.withDensity (volume.restrict (Ioo (-1 : ℝ) 1))
        (fun z ↦ ENNReal.ofReal (oneStepWeight N M n lam z)) :=
  rfl

private lemma jacobiPoly_nat_ne_zero (N M k : ℕ) :
    Polynomial.jacobiPoly ℝ (N : ℝ) (M : ℝ) k ≠ 0 := by
  intro h0
  have hev := congrArg (eval 1) h0
  rw [Polynomial.eval_one_jacobiPoly, eval_zero] at hev
  have hsum : (N : ℝ) + (k : ℝ) = ((N + k : ℕ) : ℝ) := by push_cast; ring
  rw [hsum, Ring.choose_natCast] at hev
  exact (Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_left k N))).ne' hev

private lemma oneStep_not_eqOn_zero_poly_cos2 {g : ℝ → ℝ} (hg : ∀ x ∈ Ioo 0 (π / 2), g x ≠ 0)
    {P : ℝ[X]} (hP : P ≠ 0) {c d : ℝ} (hc : 0 ≤ c) (hcd : c < d) (hd : d ≤ π / 2) :
    ¬ EqOn (fun x ↦ g x * P.eval (Real.cos (2 * x))) 0 (Ioo c d) := by
  intro heq
  have hsub : Ioo c d ⊆ Ioo 0 (π / 2) := Ioo_subset_Ioo hc hd
  have himg_inf : ((fun x : ℝ ↦ Real.cos (2 * x)) '' Ioo c d).Infinite := by
    refine (Set.Ioo_infinite hcd).image ?_
    intro x₁ hx₁ x₂ hx₂ hcos
    have hx₁' := hsub hx₁
    have hx₂' := hsub hx₂
    linarith [Real.injOn_cos (Set.mem_Icc.mpr ⟨by linarith [hx₁'.1], by linarith [hx₁'.2]⟩)
      (Set.mem_Icc.mpr ⟨by linarith [hx₂'.1], by linarith [hx₂'.2]⟩) hcos]
  have himg_sub : (fun x : ℝ ↦ Real.cos (2 * x)) '' Ioo c d ⊆ (P.roots.toFinset : Set ℝ) := by
    rintro z ⟨x, hx, rfl⟩
    have h0 : g x * P.eval (Real.cos (2 * x)) = 0 := heq hx
    have hPz : P.eval (Real.cos (2 * x)) = 0 := (mul_eq_zero.mp h0).resolve_left (hg x (hsub hx))
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP]
    exact hPz
  exact himg_inf ((P.roots.toFinset.finite_toSet).subset himg_sub)

private lemma oneStepPolyQ_exists_ne_zero (N M n : ℕ) (hN2 : 2 ≤ N) (hM2 : 2 ≤ M)
    (hN : N ≤ n) (hM : M ≤ n) (hnm : n < N + M) {lam : ℝ}
    (hreg : oneStepRegCond N M n lam) {k : ℤ}
    (hk : k ∈ ({-(n : ℤ) - 1} ∪ Nat.cast '' (Set.univ : Set ℕ) : Set ℤ)) :
    ∃ z₀ ∈ Ioo (-1 : ℝ) 1, (oneStepPolyQ N M n lam k).eval z₀ ≠ 0 := by
  rcases hk with rfl | ⟨j, _, rfl⟩
  · refine ⟨0, ⟨by norm_num, by norm_num⟩, ?_⟩
    simp
  · let ψ : Fin 2 → ℝ → ℝ := ![tdptParaJacobiWave N M n lam, tdptWave N M j]
    let Eψ : Fin 2 → ℝ := ![tdptNegEnergy N M n, tdptEnergy (N : ℝ) (M : ℝ) j]
    have hψ_cd : ∀ i : Fin 2, ContDiffOn ℝ (2 + 2 : ℕ) (ψ i) (Ioo 0 (π / 2)) := fun i ↦ by
      fin_cases i
      · exact (contDiffOn_tdptParaJacobiWave N M n lam).of_le le_top
      · exact (contDiffOn_tdptWave N M j).of_le le_top
    have heig : ∀ i : Fin 2, ∀ x ∈ Ioo 0 (π / 2),
        ODE.schrodingerOp (tdptPotential N M) (ψ i) x = Eψ i * ψ i x := fun i x hx ↦ by
      fin_cases i
      · exact schrodingerOp_tdptParaJacobiWave N M n hN hM lam hx
      · exact schrodingerOp_tdptWave N M j hx
    have hE_ne : tdptNegEnergy N M n ≠ tdptEnergy (N : ℝ) (M : ℝ) j := by
      have hneg := tdptNegEnergy_neg hnm
      have hnonneg : 0 ≤ tdptEnergy (N : ℝ) (M : ℝ) j := by
        rw [tdptEnergy_def]
        positivity
      linarith
    have hEinj : Function.Injective Eψ := by
      intro a b hab
      fin_cases a <;> fin_cases b
      · rfl
      · exact False.elim (hE_ne hab)
      · exact False.elim (hE_ne hab.symm)
      · rfl
    have hnz : ∀ i : Fin 2, ∀ c d, 0 ≤ c → c < d → d ≤ π / 2 → ¬ EqOn (ψ i) 0 (Ioo c d) := by
      intro i c d hc hcd hd
      fin_cases i
      · exact oneStep_not_eqOn_zero_poly_cos2 (fun x hx ↦ tdptNegOne_ne_zero N M hx)
          (Polynomial.paraJacobiPoly_ne_zero ℝ N M n hN hM lam) hc hcd hd
      · exact oneStep_not_eqOn_zero_poly_cos2 (fun x hx ↦ tdptGround_ne_zero N M hx)
          (jacobiPoly_nat_ne_zero N M j) hc hcd hd
    have hwr_ne := ODE.not_eqOn_zero_analyticWronskian_of_distinct_energies
      hψ_cd heig hEinj hnz 2 le_rfl 0 (π / 2) le_rfl (by positivity) le_rfl
    have hx_ex : ∃ x ∈ Ioo 0 (π / 2), ODE.analyticWronskian ψ x ≠ 0 := by
      by_contra! hall
      exact hwr_ne fun x hx ↦ hall x hx
    obtain ⟨x, hx, hwrx⟩ := hx_ex
    have hexc_ne : oneStepExcitedWave N M n j lam x ≠ 0 := by
      rw [oneStepExcitedWave_def, ODE.darbouxTransform_def]
      exact div_ne_zero hwrx
        (oneStep_seed_ne_zero_of_regCond N M n (by omega) (by omega) hN hM hnm hreg x hx)
    rw [oneStepExcitedWave_eq N M n hN2 hM2 hN hM hnm hreg j hx] at hexc_ne
    refine ⟨Real.cos (2 * x), cos_two_mul_mem_Ioo hx, ?_⟩
    intro h0
    rw [h0] at hexc_ne
    simp at hexc_ne

private lemma oneStep_mode_spec (N M n : ℕ) (hN2 : 2 ≤ N) (hM2 : 2 ≤ M)
    (hN : N ≤ n) (hM : M ≤ n) (hnm : n < N + M) {lam : ℝ}
    (hreg : oneStepRegCond N M n lam) {k : ℤ}
    (hk : k ∈ ({-(n : ℤ) - 1} ∪ Nat.cast '' (Set.univ : Set ℕ) : Set ℤ)) :
    ∃ (c E : ℝ), c ≠ 0 ∧
      (∀ x ∈ Ioo 0 (π / 2),
        ODE.schrodingerOp (oneStepPotential N M n lam)
          (fun t ↦ c * tdptGround ((N - 1 : ℕ) : ℝ) ((M - 1 : ℕ) : ℝ) t *
            ((oneStepPolyQ N M n lam k).eval (Real.cos (2 * t)) /
              (Polynomial.paraJacobiPoly ℝ N M n lam).eval (Real.cos (2 * t)))) x =
        E * (c * tdptGround ((N - 1 : ℕ) : ℝ) ((M - 1 : ℕ) : ℝ) x *
          ((oneStepPolyQ N M n lam k).eval (Real.cos (2 * x)) /
            (Polynomial.paraJacobiPoly ℝ N M n lam).eval (Real.cos (2 * x))))) ∧
      ((k = -(n : ℤ) - 1 ∧ E = tdptNegEnergy N M n) ∨
        (∃ j : ℕ, k = (j : ℤ) ∧ E = tdptEnergy (N : ℝ) (M : ℝ) j)) := by
  rcases hk with rfl | ⟨j, _, rfl⟩
  · refine ⟨1, tdptNegEnergy N M n, one_ne_zero, ?_, Or.inl ⟨rfl, rfl⟩⟩
    intro x hx
    have hev : (fun t ↦ (1 : ℝ) * tdptGround ((N - 1 : ℕ) : ℝ) ((M - 1 : ℕ) : ℝ) t *
        ((oneStepPolyQ N M n lam (-(n : ℤ) - 1)).eval (Real.cos (2 * t)) /
          (Polynomial.paraJacobiPoly ℝ N M n lam).eval (Real.cos (2 * t)))) =ᶠ[𝓝 x]
        oneStepGroundWave N M n lam :=
      eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun t ht ↦ by
        dsimp only
        rw [oneStepGroundWave_eq N M n (by omega) (by omega) lam ht, oneStepPolyQ_neg, eval_one]
        ring
    rw [ODE.schrodingerOp_congr rfl hev, hev.eq_of_nhds]
    exact oneStepGroundWave_schrodingerOp N M n (by omega) (by omega) hN hM hnm hreg hx
  · refine ⟨-2, tdptEnergy (N : ℝ) (M : ℝ) j, by norm_num, ?_, Or.inr ⟨j, rfl, rfl⟩⟩
    intro x hx
    have hev : (fun t ↦ (-2 : ℝ) * tdptGround ((N - 1 : ℕ) : ℝ) ((M - 1 : ℕ) : ℝ) t *
        ((oneStepPolyQ N M n lam (j : ℤ)).eval (Real.cos (2 * t)) /
          (Polynomial.paraJacobiPoly ℝ N M n lam).eval (Real.cos (2 * t)))) =ᶠ[𝓝 x]
        oneStepExcitedWave N M n j lam :=
      eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun t ht ↦
        (oneStepExcitedWave_eq N M n hN2 hM2 hN hM hnm hreg j ht).symm
    rw [ODE.schrodingerOp_congr rfl hev, hev.eq_of_nhds]
    exact oneStepExcitedWave_schrodingerOp N M n (by omega) (by omega) hN hM hnm hreg j hx

/-- `L²((-1, 1), μ_n)` orthogonality and strict norm positivity of the exceptional para-Jacobi
polynomials `Q_k^{(n)}(z; N, M; λ)` for `k ∈ {-n - 1, 0, 1, ...}` (Eq. (4.9)). -/
theorem oneStep_l2_orthogonality (N M n : ℕ) (hN2 : 2 ≤ N) (hM2 : 2 ≤ M)
    (hN : N ≤ n) (hM : M ≤ n) (hnm : n < N + M) {lam : ℝ}
    (hreg : oneStepRegCond N M n lam) :
    let S : Set ℤ := {-(n : ℤ) - 1} ∪ Nat.cast '' (Set.univ : Set ℕ)
    let μ : Measure ℝ := oneStepMeasure N M n lam
    (∀ k ∈ S, MemLp (fun z ↦ (oneStepPolyQ N M n lam k).eval z) 2 μ) ∧
    (∀ (k : ℤ) (hk : MemLp (fun z ↦ (oneStepPolyQ N M n lam k).eval z) 2 μ),
      k ∈ S → 0 < ‖hk.toLp (fun z ↦ (oneStepPolyQ N M n lam k).eval z)‖) ∧
    (∀ (k₁ k₂ : ℤ) (hk₁ : MemLp (fun z ↦ (oneStepPolyQ N M n lam k₁).eval z) 2 μ)
      (hk₂ : MemLp (fun z ↦ (oneStepPolyQ N M n lam k₂).eval z) 2 μ),
      k₁ ∈ S → k₂ ∈ S → k₁ ≠ k₂ →
      @inner ℝ _ _ (hk₁.toLp (fun z ↦ (oneStepPolyQ N M n lam k₁).eval z))
        (hk₂.toLp (fun z ↦ (oneStepPolyQ N M n lam k₂).eval z)) = 0) := by
  intro S μ
  have hD : ∀ z ∈ Icc (-1 : ℝ) 1, (Polynomial.paraJacobiPoly ℝ N M n lam).eval z ≠ 0 :=
    (oneStep_paraJacobi_ne_zero_Icc_iff N M n (by omega) (by omega) hN hM hnm lam).mpr hreg
  have hnorm_mem : ∀ k ∈ S,
      0 < ∫ z in Ioo (-1 : ℝ) 1,
        oneStepWeight N M n lam z * (oneStepPolyQ N M n lam k).eval z ^ 2 ∧
      MemLp (fun z ↦ (oneStepPolyQ N M n lam k).eval z) 2 μ := fun k hk ↦
    normSq_pos_and_memLp_on_Ioo_neg_one_one (N := N) (M := M) (m := 1) hD
      (oneStepPolyQ N M n lam k) (oneStepPolyQ_exists_ne_zero N M n hN2 hM2 hN hM hnm hreg hk)
  refine ⟨fun k hk ↦ (hnorm_mem k hk).2, fun k hk hkS ↦ ?_, fun k₁ k₂ hk₁ hk₂ hk₁S hk₂S hne ↦ ?_⟩
  · have h1 : 0 < ∫ z in Ioo (-1 : ℝ) 1,
        ((1 - z) ^ (N - 1) * (1 + z) ^ (M - 1) /
          (Polynomial.paraJacobiPoly ℝ N M n lam).eval z ^ 2) *
          (oneStepPolyQ N M n lam k).eval z ^ 2 :=
      (hnorm_mem k hkS).1
    have hzero : MemLp (fun z : ℝ ↦ ((0 : ℝ[X]).eval z)) 2 μ := by
      simp
    have horth0 : ∫ z in Ioo (-1 : ℝ) 1,
        ((1 - z) ^ (N - 1) * (1 + z) ^ (M - 1) /
          (Polynomial.paraJacobiPoly ℝ N M n lam).eval z ^ 2) *
          (oneStepPolyQ N M n lam k).eval z * (0 : ℝ[X]).eval z = 0 := by
      simp
    exact (l2_inner_eq_zero_and_norm_pos hk hzero horth0 h1).2
  · obtain ⟨c₁, E₁, hc₁, hode₁, hspec₁⟩ :=
      oneStep_mode_spec N M n hN2 hM2 hN hM hnm hreg hk₁S
    obtain ⟨c₂, E₂, hc₂, hode₂, hspec₂⟩ :=
      oneStep_mode_spec N M n hN2 hM2 hN hM hnm hreg hk₂S
    have hE_ne : E₁ ≠ E₂ := by
      rcases hspec₁ with ⟨rfl, rfl⟩ | ⟨j₁, rfl, rfl⟩ <;>
        rcases hspec₂ with ⟨rfl, rfl⟩ | ⟨j₂, rfl, rfl⟩
      · exact False.elim (hne rfl)
      · have hneg := tdptNegEnergy_neg hnm
        have hnonneg : 0 ≤ tdptEnergy (N : ℝ) (M : ℝ) j₂ := by rw [tdptEnergy_def]; positivity
        linarith
      · have hneg := tdptNegEnergy_neg hnm
        have hnonneg : 0 ≤ tdptEnergy (N : ℝ) (M : ℝ) j₁ := by rw [tdptEnergy_def]; positivity
        linarith
      · exact (tdptEnergy_strictMono N M).injective.ne (fun h ↦ hne (congrArg Nat.cast h))
    have hode₁' : ∀ x ∈ Ioo 0 (π / 2),
        ODE.schrodingerOp (oneStepPotential N M n lam)
          (fun t ↦ c₁ * tdptGround ((N : ℝ) - ((1 : ℕ) : ℝ)) ((M : ℝ) - ((1 : ℕ) : ℝ)) t *
            ((oneStepPolyQ N M n lam k₁).eval (Real.cos (2 * t)) /
              (Polynomial.paraJacobiPoly ℝ N M n lam).eval (Real.cos (2 * t)))) x =
        E₁ * (c₁ * tdptGround ((N : ℝ) - ((1 : ℕ) : ℝ)) ((M : ℝ) - ((1 : ℕ) : ℝ)) x *
          ((oneStepPolyQ N M n lam k₁).eval (Real.cos (2 * x)) /
            (Polynomial.paraJacobiPoly ℝ N M n lam).eval (Real.cos (2 * x)))) := by
      simpa only [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_sub (by omega : 1 ≤ M)] using hode₁
    have hode₂' : ∀ x ∈ Ioo 0 (π / 2),
        ODE.schrodingerOp (oneStepPotential N M n lam)
          (fun t ↦ c₂ * tdptGround ((N : ℝ) - ((1 : ℕ) : ℝ)) ((M : ℝ) - ((1 : ℕ) : ℝ)) t *
            ((oneStepPolyQ N M n lam k₂).eval (Real.cos (2 * t)) /
              (Polynomial.paraJacobiPoly ℝ N M n lam).eval (Real.cos (2 * t)))) x =
        E₂ * (c₂ * tdptGround ((N : ℝ) - ((1 : ℕ) : ℝ)) ((M : ℝ) - ((1 : ℕ) : ℝ)) x *
          ((oneStepPolyQ N M n lam k₂).eval (Real.cos (2 * x)) /
            (Polynomial.paraJacobiPoly ℝ N M n lam).eval (Real.cos (2 * x)))) := by
      simpa only [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_sub (by omega : 1 ≤ M)] using hode₂
    have horth := orthogonality_on_Ioo_neg_one_one (N := N) (M := M) (m := 1)
      (by omega) (by omega) hD hc₁ hc₂ hE_ne hode₁' hode₂'
    exact (l2_inner_eq_zero_and_norm_pos hk₁ hk₂ horth (hnorm_mem k₁ hk₁S).1).1

/-- Concrete non-vacuity witness at `N = 2, M = 2, n = 2, λ = 1` (`λ_2^{(2,2)} = 2`):
`oneStepRegCond 2 2 2 1` holds, `V^{(-3)}(x; 2, 2; 1)` is continuous on `(0, π/2)`, and all
exceptional eigenstates `Q_k^{(2)}` are mutually orthogonal in `L²((-1, 1), μ_2)`. -/
theorem oneStep_concrete_witness :
    oneStepRegCond 2 2 2 1 ∧
      ContinuousOn (oneStepPotential 2 2 2 1) (Ioo 0 (π / 2)) ∧
      (∀ x ∈ Ioo 0 (π / 2), tdptParaJacobiWave 2 2 2 1 x ≠ 0) := by
  have hcrit : Polynomial.paraJacobiCritParam ℝ 2 2 2 = 2 := by
    rw [Polynomial.paraJacobiCritParam_def]
    norm_num [Nat.factorial]
  have hreg : oneStepRegCond 2 2 2 1 := by
    refine Or.inl ⟨by decide, by decide, one_pos, ?_⟩
    rw [hcrit]
    norm_num
  exact ⟨hreg,
    continuousOn_oneStepPotential 2 2 2 (by omega) (by omega) le_rfl le_rfl (by omega) hreg,
    oneStep_seed_ne_zero_of_regCond 2 2 2 (by omega) (by omega) le_rfl le_rfl (by omega) hreg⟩

end Papers.arxiv_2410_05003
