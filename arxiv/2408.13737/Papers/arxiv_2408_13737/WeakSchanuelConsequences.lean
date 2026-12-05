module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tapas Chatterjee, Sonika Dhillon, "Special
   values of derivatives of certain $L$-functions", arXiv:2408.13737,
   https://arxiv.org/abs/2408.13737. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Transcendental.WeakSchanuel
public import Papers.arxiv_2408_13737.PrimePower

import PaperLib.NumberTheory.Cyclotomic.SineProduct
import PaperLib.NumberTheory.Transcendental.Baker
import Mathlib.NumberTheory.Niven

/-!
# Linear and Algebraic Independence under Weak Schanuel's Conjecture

This module formalizes linear and algebraic independence results for special values `L'(0, f)`
at prime-power moduli, assuming weak Schanuel's conjecture for the algebraic independence part,
from Chatterjee and Dhillon (`arXiv:2408.13737`).

## Main declarations

- `conjecture4_2_iff_weakSchanuelConjecture`: equivalence between the principal-logarithm
  statement on `Complex.log` and `Complex.WeakSchanuelConjecture`.
- `thm4_1_unrestricted_counterexample`, `thm4_1_repaired_algebraicValued`,
  `thm4_1_repaired_algebraicValued_of_isPrimePow`: `q = 5` non-algebraic counterexample and sharp
  `ℚ̄`-linear independence equivalences for prime-power moduli.
- `thm4_3_unrestricted_counterexample`,
  `thm4_3_impossibility_algebraicValued_algebraicIndependent`,
  `thm4_3_repaired_algebraic_of_weakSchanuel`,
  `thm4_3_repaired_algebraic_of_isPrimePow_of_weakSchanuel`, `thm4_3_repaired_of_weakSchanuel`,
  `thm4_3_nonvacuity`: counterexample, impossibility of algebraic independence over `ℚ` on
  algebraic-valued `ZMod q → ℂ` families, conditional algebraic independence under
  `Complex.WeakSchanuelConjecture`, and an explicit `q = 5`, `m = 2` non-vacuity witness.

## Source correspondence

- Theorem 4.1 (`main.tex:505-507`): `thm4_1_unrestricted_counterexample`,
  `thm4_1_repaired_algebraicValued`, `thm4_1_repaired_algebraicValued_of_isPrimePow`.
- Conjecture 4.2 (`main.tex:535-537`): `conjecture4_2_iff_weakSchanuelConjecture`.
- Theorem 4.3 (`main.tex:540-542`): `thm4_3_unrestricted_counterexample`,
  `thm4_3_impossibility_algebraicValued_algebraicIndependent`,
  `thm4_3_repaired_algebraic_of_weakSchanuel`,
  `thm4_3_repaired_algebraic_of_isPrimePow_of_weakSchanuel`, `thm4_3_repaired_of_weakSchanuel`,
  `thm4_3_nonvacuity`.

## Formalization Notes

- Theorem 4.1 (`main.tex:505-507`) omits `IsAlgebraicValued`: without algebraic values,
  `counterexampleFun5` modulo `5` is even, Dirichlet-type, and `ℚ̄`-linearly independent while
  `L'(0, counterexampleFun5) = 0` (`thm4_1_unrestricted_counterexample`); restoring
  `IsAlgebraicValued` makes the equivalence hold for all prime powers `q = p^k`
  (`thm4_1_repaired_algebraicValued`).
- Theorem 4.3 (`main.tex:540-542`) omits `IsAlgebraicValued` (`thm4_3_unrestricted_counterexample`),
  while combining `IsAlgebraicValued` with `AlgebraicIndependent ℚ f` on `ZMod q → ℂ` is impossible
  for any `q, m ≥ 1` (`thm4_3_impossibility_algebraicValued_algebraicIndependent`). Replacing
  algebraic independence of `f` by `LinearIndependent (integralClosure ℚ ℂ) f` together with
  `IsAlgebraicValued` gives the conditional algebraic independence theorem assuming
  `Complex.WeakSchanuelConjecture` (`thm4_3_repaired_algebraic_of_weakSchanuel`,
  `thm4_3_repaired_of_weakSchanuel`), witnessed non-vacuous at `q = 5`, `m = 2`
  (`thm4_3_nonvacuity`).

All declarations lie strictly inside `namespace Papers.arxiv_2408_13737` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2408_13737

/-! ### 1. Weak Schanuel's Conjecture Equivalence -/

/-- Equivalence between the principal-logarithm formulation of weak Schanuel's conjecture on
`Complex.log` and `Complex.WeakSchanuelConjecture`. -/
theorem conjecture4_2_iff_weakSchanuelConjecture :
    (∀ (n : ℕ) (α : Fin n → ℂ),
        (∀ i, IsAlgebraic ℚ (α i) ∧ α i ≠ 0) →
        LinearIndependent ℚ (fun i ↦ Complex.log (α i)) →
          AlgebraicIndependent ℚ (fun i ↦ Complex.log (α i))) ↔
      PaperLib.Complex.WeakSchanuelConjecture :=
  PaperLib.Complex.weakSchanuelConjecture_iff_principal_log.symm

/-! ### 2. Linearity of `Φ ↦ L'(0, Φ)` and the `q = 5` Transcendental-Valued Counterexample -/

private lemma deriv_LFunction_zero_add {q : ℕ} [NeZero q] (Φ Ψ : ZMod q → ℂ) :
    deriv (ZMod.LFunction (Φ + Ψ)) 0 =
      deriv (ZMod.LFunction Φ) 0 + deriv (ZMod.LFunction Ψ) 0 := by
  simp only [eq_8eq7, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
  ring

private lemma deriv_LFunction_zero_smul {q : ℕ} [NeZero q] (c : ℂ) (Φ : ZMod q → ℂ) :
    deriv (ZMod.LFunction (c • Φ)) 0 = c * deriv (ZMod.LFunction Φ) 0 := by
  simp only [eq_8eq7, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  ring

private lemma deriv_LFunction_zero_zero {q : ℕ} [NeZero q] :
    deriv (ZMod.LFunction (0 : ZMod q → ℂ)) 0 = 0 := by
  simp only [eq_8eq7, Pi.zero_apply, zero_mul, Finset.sum_const_zero, mul_zero, add_zero]

private lemma deriv_LFunction_zero_finset_sum {q : ℕ} [NeZero q] {ι : Type*}
    (s : Finset ι) (Φ : ι → ZMod q → ℂ) :
    deriv (ZMod.LFunction (∑ i ∈ s, Φ i)) 0 = ∑ i ∈ s, deriv (ZMod.LFunction (Φ i)) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [deriv_LFunction_zero_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, deriv_LFunction_zero_add, ih]

private noncomputable def counterexampleFun5 (x : ZMod 5) : ℂ :=
  if x = 1 ∨ x = -1 then (Real.log (2 * Real.sin (2 * Real.pi / 5)) : ℂ)
  else if x = 2 ∨ x = -2 then -(Real.log (2 * Real.sin (Real.pi / 5)) : ℂ)
  else 0

private lemma counterexampleFun5_even : counterexampleFun5.Even := fun x ↦ by
  have h1 : (-x = (1 : ZMod 5) ∨ -x = -1) ↔ (x = 1 ∨ x = -1) := by
    rw [neg_eq_iff_eq_neg, neg_eq_iff_eq_neg, neg_neg, or_comm]
  have h2 : (-x = (2 : ZMod 5) ∨ -x = -2) ↔ (x = 2 ∨ x = -2) := by
    rw [neg_eq_iff_eq_neg, neg_eq_iff_eq_neg, neg_neg, or_comm]
  simp only [counterexampleFun5, h1, h2]

private lemma counterexampleFun5_dirichlet : IsDirichletType counterexampleFun5 :=
  isDirichletType_iff.mpr fun x hx ↦ by
    by_cases hx0 : x = 0
    · subst hx0
      dsimp only [counterexampleFun5]
      rw [ite_eq_right_iff.mpr (by decide), ite_eq_right_iff.mpr (by decide)]
    · have : Fact (Nat.Prime 5) := ⟨by decide⟩
      exact absurd (isUnit_iff_ne_zero.mpr hx0) hx

private lemma counterexampleFun5_apply_one :
    counterexampleFun5 1 = (Real.log (2 * Real.sin (2 * Real.pi / 5)) : ℂ) := by
  dsimp only [counterexampleFun5]
  exact ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl rfl) h

private lemma counterexampleFun5_apply_two :
    counterexampleFun5 2 = -(Real.log (2 * Real.sin (Real.pi / 5)) : ℂ) := by
  dsimp only [counterexampleFun5]
  rw [ite_eq_right_iff.mpr (by decide)]
  exact ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl rfl) h

private lemma counterexampleFun5_deriv_zero :
    deriv (ZMod.LFunction counterexampleFun5) 0 = 0 := by
  rw [eq_8eq9_q_ge_three (by decide) counterexampleFun5_even counterexampleFun5_dirichlet]
  have h5 : halfCoprimeSet 5 = {1, 2} := by rw [halfCoprimeSet_def]; decide
  rw [h5, Finset.sum_pair (by decide)]
  simp only [Nat.cast_one, one_mul, Nat.cast_ofNat, counterexampleFun5_apply_one,
    counterexampleFun5_apply_two]
  ring

private lemma transcendental_counterexampleFun5_apply_one :
    Transcendental ℚ (counterexampleFun5 1) := by
  rw [counterexampleFun5_apply_one]
  have hsin_pos : 0 < 2 * Real.sin (2 * Real.pi / 5) := by
    simpa using Real.two_mul_sin_mul_pi_div_pos (q := 5) (by decide : 0 < 2) (by decide : 2 < 5)
  have hsin_ne : 2 * Real.sin (2 * Real.pi / 5) ≠ 1 := by
    intro heq
    have hex : ∃ α : ℚ,
        2 * Real.sin (((2 : ℕ) : ℝ) * Real.pi / (5 : ℕ)) = (2 : ℝ) ^ ((1 : ℝ) - α) :=
      ⟨1, by simpa using heq⟩
    rw [Real.two_mul_sin_rat_mul_pi_eq_two_rpow_iff (q := 5) (a := 2)
      (by decide) (by decide) (by decide) (by decide)] at hex
    omega
  have hlog_ne : (Real.log (2 * Real.sin (2 * Real.pi / 5)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_ne_zero_of_pos_of_ne_one hsin_pos hsin_ne)
  have hrat : (2 * Real.sin (2 * Real.pi / 5) : ℝ) =
      2 * Real.sin ((((2 : ℚ) / (5 : ℚ) : ℚ) : ℝ) * Real.pi) := by
    push_cast; ring_nf
  have hmem : (Real.log (2 * Real.sin (2 * Real.pi / 5)) : ℂ) ∈ TauCeti.algebraicLogs :=
    TauCeti.ofReal_log_mem_algebraicLogs
      ((IsIntegral.tower_top (R := ℤ) (A := ℚ) (B := ℝ)
        (by rw [hrat]; exact Real.isIntegral_two_mul_sin_rat_mul_pi ((2 : ℚ) / 5))).isAlgebraic)
  have hli : LinearIndependent ℚ
      (fun _ : Fin 1 ↦ (Real.log (2 * Real.sin (2 * Real.pi / 5)) : ℂ)) :=
    LinearIndependent.of_subsingleton (0 : Fin 1) hlog_ne
  simpa [Fin.sum_univ_one] using
    TauCeti.transcendental_sum_mul_of_linearIndependent_algebraicLogs
      (ι := Fin 1) (β := fun _ ↦ (1 : ℂ)) (fun _ ↦ hmem) hli
      (fun _ ↦ isAlgebraic_one) ⟨0, one_ne_zero⟩

/-! ### 3. Linear Independence of Special Values for Prime-Power Moduli -/

/-- Counterexample at `q = 5` showing that without `IsAlgebraicValued`, a singleton family `{Φ}`
of even Dirichlet-type functions can be `ℚ̄`-linearly independent while `L'(0, Φ)` is `ℚ̄`-linearly
dependent (indeed `L'(0, Φ) = 0`). -/
theorem thm4_1_unrestricted_counterexample :
    ∃ Φ : ZMod 5 → ℂ,
      Φ.Even ∧ IsDirichletType Φ ∧
        LinearIndependent (integralClosure ℚ ℂ) (fun _ : Fin 1 ↦ Φ) ∧
        ¬ LinearIndependent (integralClosure ℚ ℂ)
            (fun _ : Fin 1 ↦ deriv (ZMod.LFunction Φ) 0) := by
  refine ⟨counterexampleFun5, counterexampleFun5_even, counterexampleFun5_dirichlet, ?_, ?_⟩
  · refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
    fin_cases i
    rw [Fin.sum_univ_one] at hc
    have hc1 : (c 0 : ℂ) * counterexampleFun5 1 = 0 := by
      simpa [Subalgebra.smul_def] using congr_fun hc 1
    have h1_ne : counterexampleFun5 1 ≠ 0 := transcendental_counterexampleFun5_apply_one.ne_zero
    exact Subtype.ext ((mul_eq_zero.mp hc1).resolve_right h1_ne)
  · intro hli
    have h0 :
        ∑ _ : Fin 1, (1 : integralClosure ℚ ℂ) • deriv (ZMod.LFunction counterexampleFun5) 0 =
          0 := by
      simp [counterexampleFun5_deriv_zero]
    exact one_ne_zero (Fintype.linearIndependent_iff.mp hli (fun _ ↦ 1) h0 0)

/-- For any prime-power modulus `q = p ^ k` (`k ≥ 1`) and any finite family `f` of even
Dirichlet-type algebraic-valued functions, the values `L'(0, f i)` are linearly independent over
`ℚ̄` if and only if the functions `f i` are linearly independent over `ℚ̄`. -/
theorem thm4_1_repaired_algebraicValued {p k : ℕ} [NeZero (p ^ k)] (hp : p.Prime) (hk : 1 ≤ k)
    {ι : Type*} [Finite ι] {f : ι → ZMod (p ^ k) → ℂ}
    (heven : ∀ i, (f i).Even) (hdir : ∀ i, IsDirichletType (f i))
    (halg : ∀ i, IsAlgebraicValued (f i)) :
    LinearIndependent (integralClosure ℚ ℂ) (fun i ↦ deriv (ZMod.LFunction (f i)) 0) ↔
      LinearIndependent (integralClosure ℚ ℂ) f := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  constructor
  · intro hli
    refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
    have hsum_eq : ∑ j : ι, (c j : ℂ) • f j = 0 := by
      ext x
      have hx := congr_fun hc x
      simpa [Finset.sum_apply, Subalgebra.smul_def] using hx
    have hderiv0 :
        ∑ j : ι, c j • deriv (ZMod.LFunction (f j)) 0 = 0 := by
      have h0 : deriv (ZMod.LFunction (∑ j : ι, (c j : ℂ) • f j)) 0 = 0 := by
        rw [hsum_eq, deriv_LFunction_zero_zero]
      rw [deriv_LFunction_zero_finset_sum] at h0
      simpa only [deriv_LFunction_zero_smul, Subalgebra.smul_def, smul_eq_mul] using h0
    exact Fintype.linearIndependent_iff.mp hli c hderiv0 i
  · intro hli
    refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
    let Φ : ZMod (p ^ k) → ℂ := ∑ j : ι, (c j : ℂ) • f j
    have hΦ_even : Φ.Even := fun x ↦ by
      simp only [Φ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, heven _ x]
    have hΦ_dir : IsDirichletType Φ := isDirichletType_iff.mpr fun x hx ↦ by
      simp only [Φ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        isDirichletType_iff.mp (hdir _) x hx, mul_zero, Finset.sum_const_zero]
    have hΦ_alg : IsAlgebraicValued Φ := isAlgebraicValued_iff.mpr fun x ↦ by
      have hmem : Φ x ∈ integralClosure ℚ ℂ := by
        simp only [Φ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact Subalgebra.sum_mem _ fun j _ ↦
          Subalgebra.mul_mem _ (c j).2 ((halg j).apply_mem_integralClosure x)
      exact (hmem.tower_top (R := ℚ)).isAlgebraic
    have hΦ_deriv : deriv (ZMod.LFunction Φ) 0 = 0 := by
      dsimp only [Φ]
      rw [deriv_LFunction_zero_finset_sum]
      simpa only [deriv_LFunction_zero_smul, Subalgebra.smul_def, smul_eq_mul] using hc
    have hΦ_zero : Φ = 0 := by
      by_contra hne
      exact (thm2 hp hk hΦ_even hΦ_dir hΦ_alg).mpr hne
        (by rw [hΦ_deriv]; exact isAlgebraic_zero)
    have hrel : ∑ j : ι, c j • f j = 0 := by
      ext x
      have hx := congr_fun hΦ_zero x
      simpa [Φ, Finset.sum_apply, Subalgebra.smul_def] using hx
    exact Fintype.linearIndependent_iff.mp hli c hrel i

/-- Linear independence equivalence between `{L'(0, f i)}` and `{f i}` over `ℚ̄` for any finite
family of even Dirichlet-type algebraic-valued functions of prime-power modulus `q`. -/
theorem thm4_1_repaired_algebraicValued_of_isPrimePow {q : ℕ} [NeZero q] (hq : IsPrimePow q)
    {ι : Type*} [Finite ι] {f : ι → ZMod q → ℂ}
    (heven : ∀ i, (f i).Even) (hdir : ∀ i, IsDirichletType (f i))
    (halg : ∀ i, IsAlgebraicValued (f i)) :
    LinearIndependent (integralClosure ℚ ℂ) (fun i ↦ deriv (ZMod.LFunction (f i)) 0) ↔
      LinearIndependent (integralClosure ℚ ℂ) f := by
  rcases hq with ⟨p, k, hp_prime, hk, rfl⟩
  exact thm4_1_repaired_algebraicValued (Nat.prime_iff.mpr hp_prime) hk heven hdir halg

/-! ### 4. Algebraic Independence of Special Values under Weak Schanuel's Conjecture -/

/-- Counterexample at `q = 5` showing that without `IsAlgebraicValued`, a singleton family `{Φ}`
of even Dirichlet-type functions can be algebraically independent over `ℚ` while `L'(0, Φ) = 0`
(and hence algebraically dependent over `ℚ`). -/
theorem thm4_3_unrestricted_counterexample :
    ∃ Φ : ZMod 5 → ℂ,
      Φ.Even ∧ IsDirichletType Φ ∧
        AlgebraicIndependent ℚ (fun _ : Fin 1 ↦ Φ) ∧
        deriv (ZMod.LFunction Φ) 0 = 0 ∧
        ¬ AlgebraicIndependent ℚ (fun _ : Fin 1 ↦ deriv (ZMod.LFunction Φ) 0) := by
  refine ⟨counterexampleFun5, counterexampleFun5_even, counterexampleFun5_dirichlet, ?_,
    counterexampleFun5_deriv_zero, ?_⟩
  · have hvec :
        (![counterexampleFun5 1] : Fin 1 → ℂ) = fun _ : Fin 1 ↦ counterexampleFun5 1 := by
      ext i; fin_cases i; rfl
    have hind1 : AlgebraicIndependent ℚ (fun _ : Fin 1 ↦ counterexampleFun5 1) :=
      hvec ▸ algebraicIndependent_iff_transcendental.mpr
        transcendental_counterexampleFun5_apply_one
    have heval_at_one : ∀ Q : MvPolynomial (Fin 1) ℚ,
        (MvPolynomial.aeval (fun _ : Fin 1 ↦ counterexampleFun5) Q) 1 =
          MvPolynomial.aeval (fun _ : Fin 1 ↦ counterexampleFun5 1) Q := fun Q ↦ by
      induction Q using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp [map_add, hp, hq]
      | mul_X p i hp => simp [map_mul, hp]
    rw [algebraicIndependent_iff]
    intro P hP
    have hP1 : MvPolynomial.aeval (fun _ : Fin 1 ↦ counterexampleFun5 1) P = 0 := by
      rw [← heval_at_one P, hP, Pi.zero_apply]
    exact algebraicIndependent_iff.mp hind1 P hP1
  · intro hind
    have h0 : MvPolynomial.aeval (fun _ : Fin 1 ↦ deriv (ZMod.LFunction counterexampleFun5) 0)
        (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ) = 0 := by
      simp [counterexampleFun5_deriv_zero]
    exact MvPolynomial.X_ne_zero (0 : Fin 1) (algebraicIndependent_iff.mp hind _ h0)

/-- Impossibility obstruction showing that algebraic independence over `ℚ` cannot be combined with
algebraic-valuedness on `ZMod q → ℂ`: for any `q ≥ 1` and `m ≥ 1`, every family
`f : Fin m → ZMod q → ℂ` of algebraic-valued functions is algebraically dependent over `ℚ`
(annihilated in the function ring `ZMod q → ℂ` by `∏ x : ZMod q, minpoly ℚ (f 0 x)`). -/
theorem thm4_3_impossibility_algebraicValued_algebraicIndependent {q m : ℕ} (hq : 1 ≤ q)
    (hm : 1 ≤ m) {f : Fin m → ZMod q → ℂ} (halg : ∀ i, IsAlgebraicValued (f i)) :
    ¬ AlgebraicIndependent ℚ f := by
  have : NeZero q := ⟨by omega⟩
  let i₀ : Fin m := ⟨0, by omega⟩
  let Q : Polynomial ℚ := ∏ x : ZMod q, minpoly ℚ (f i₀ x)
  have hQ_ne : Q ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun x _ ↦
      minpoly.ne_zero (isAlgebraicValued_iff.mp (halg i₀) x).isIntegral
  have hQ_eval : Polynomial.aeval (f i₀) Q = 0 := by
    ext z
    dsimp only [Q]
    rw [map_prod, Finset.prod_apply, Pi.zero_apply]
    refine Finset.prod_eq_zero (Finset.mem_univ z) ?_
    change (Pi.evalAlgHom ℚ (fun _ : ZMod q ↦ ℂ) z)
        (Polynomial.aeval (f i₀) (minpoly ℚ (f i₀ z))) = 0
    rw [← Polynomial.aeval_algHom_apply, Pi.evalAlgHom_apply, minpoly.aeval]
  let P : MvPolynomial (Fin m) ℚ := Polynomial.aeval (MvPolynomial.X i₀) Q
  have hP_ne : P ≠ 0 := by
    intro h0
    let r : MvPolynomial (Fin m) ℚ →ₐ[ℚ] Polynomial ℚ :=
      MvPolynomial.aeval (fun _ ↦ Polynomial.X)
    have hr : r P = Q := by
      dsimp only [P]
      rw [← Polynomial.aeval_algHom_apply]
      simp [r, Polynomial.aeval_X_left]
    rw [h0, map_zero] at hr
    exact hQ_ne hr.symm
  have hP_eval : MvPolynomial.aeval f P = 0 := by
    dsimp only [P]
    rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X, hQ_eval]
  intro hind
  exact hP_ne (algebraicIndependent_iff.mp hind P hP_eval)

private noncomputable def algSubfield : Subfield ℂ where
  carrier := {z : ℂ | IsAlgebraic ℚ z}
  zero_mem' := isAlgebraic_zero
  one_mem' := isAlgebraic_one
  add_mem' ha hb := IsAlgebraic.add ha hb
  neg_mem' ha := IsAlgebraic.neg ha
  mul_mem' ha hb := IsAlgebraic.mul ha hb
  inv_mem' _ ha := IsAlgebraic.inv ha

private noncomputable def algSubfieldEquiv : algSubfield ≃+* integralClosure ℚ ℂ where
  toFun z := ⟨z.1, IsAlgebraic.isIntegral z.2⟩
  invFun z := ⟨z.1, (z.2.tower_top (R := ℚ)).isAlgebraic⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

private lemma algebraicIndependent_transfer {R S F : Type*} [CommRing R] [CommRing S] [CommRing F]
    [Algebra R F] [Algebra S F] (e : R ≃+* S)
    (he : ∀ r : R, algebraMap S F (e r) = algebraMap R F r)
    {ι : Type*} {v : ι → F} (hv : AlgebraicIndependent R v) :
    AlgebraicIndependent S v := by
  rw [algebraicIndependent_iff]
  intro P hP
  let P' : MvPolynomial ι R := MvPolynomial.map e.symm P
  have hcomp : (algebraMap R F).comp (e.symm : S →+* R) = algebraMap S F := by
    ext s
    change algebraMap R F (e.symm s) = algebraMap S F s
    rw [← he (e.symm s), e.apply_symm_apply]
  have hP'_eval : MvPolynomial.aeval v P' = 0 := by
    dsimp only [P']
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, hcomp]
    exact hP
  have hP'0 : P' = 0 := algebraicIndependent_iff.mp hv P' hP'_eval
  have hmap_id : MvPolynomial.map (e : R →+* S) P' = P := by
    dsimp only [P']
    rw [MvPolynomial.map_map]
    have hcomp_id : (e : R →+* S).comp (e.symm : S →+* R) = RingHom.id S := by
      ext s; simp
    rw [hcomp_id, MvPolynomial.map_id]
  rw [← hmap_id, hP'0, map_zero]

/-- Conditional algebraic independence of `L'(0, f i)` over `ℚ̄` at prime-power moduli: for
`q = p^k` (`k ≥ 1`), assuming `Complex.WeakSchanuelConjecture`, if `f : ι → ZMod q → ℂ`
(`[Finite ι]`) is a `ℚ̄`-linearly independent family of even Dirichlet-type algebraic-valued
functions, then the values `L'(0, f i)` are algebraically independent over
`ℚ̄ = integralClosure ℚ ℂ`. -/
theorem thm4_3_repaired_algebraic_of_weakSchanuel {p k : ℕ} [NeZero (p ^ k)] (hp : p.Prime)
    (hk : 1 ≤ k) (hWS : PaperLib.Complex.WeakSchanuelConjecture) {ι : Type*} [Finite ι]
    {f : ι → ZMod (p ^ k) → ℂ} (heven : ∀ i, (f i).Even) (hdir : ∀ i, IsDirichletType (f i))
    (halg : ∀ i, IsAlgebraicValued (f i)) (hli : LinearIndependent (integralClosure ℚ ℂ) f) :
    AlgebraicIndependent (integralClosure ℚ ℂ) (fun i ↦ deriv (ZMod.LFunction (f i)) 0) := by
  classical
  have hpow2 : 2 ≤ p ^ k :=
    le_trans hp.two_le (by simpa using Nat.pow_le_pow_right hp.pos hk)
  let y : halfCoprimeSet (p ^ k) → ℂ :=
    fun a ↦ (Real.log (2 * Real.sin (a.1 * Real.pi / (p ^ k : ℕ))) : ℂ)
  have hy_mem : ∀ a : halfCoprimeSet (p ^ k), y a ∈ TauCeti.algebraicLogs := fun a ↦ by
    have hrat : (2 * Real.sin (a.1 * Real.pi / (p ^ k : ℕ)) : ℝ) =
        2 * Real.sin ((((a.1 : ℚ) / ((p ^ k : ℕ) : ℚ) : ℚ) : ℝ) * Real.pi) := by
      push_cast; ring_nf
    have hint : IsIntegral ℤ (2 * Real.sin (a.1 * Real.pi / (p ^ k : ℕ))) := by
      rw [hrat]
      exact Real.isIntegral_two_mul_sin_rat_mul_pi ((a.1 : ℚ) / ((p ^ k : ℕ) : ℚ))
    exact TauCeti.ofReal_log_mem_algebraicLogs
      ((IsIntegral.tower_top (R := ℤ) (A := ℚ) (B := ℝ) hint).isAlgebraic)
  have hy_li_alg : LinearIndependent (integralClosure ℚ ℂ) y :=
    (prop5_repaired_halfCoprimeSet hpow2).mpr ⟨p, k, hp.prime, hk, rfl⟩
  have hy_li : LinearIndependent ℚ y := by
    refine Fintype.linearIndependent_iff.mpr fun c hc a ↦ ?_
    let c' : halfCoprimeSet (p ^ k) → integralClosure ℚ ℂ :=
      fun b ↦ algebraMap ℚ (integralClosure ℚ ℂ) (c b)
    have hc' : ∑ b : halfCoprimeSet (p ^ k), c' b • y b = 0 := by
      simpa [c', Subalgebra.smul_def, Rat.smul_def] using hc
    have h0 := Fintype.linearIndependent_iff.mp hy_li_alg c' hc' a
    exact (algebraMap ℚ (integralClosure ℚ ℂ)).injective (by simpa [c'] using h0)
  have hy_ind_ic : AlgebraicIndependent (integralClosure ℚ ℂ) y :=
    hWS.algebraicIndependent_integralClosure hy_mem hy_li
  have hy_ind : AlgebraicIndependent algSubfield y :=
    algebraicIndependent_transfer algSubfieldEquiv.symm (fun _ ↦ rfl) hy_ind_ic
  let A : ι → halfCoprimeSet (p ^ k) → algSubfield := fun i a ↦
    if p ^ k = 2 then -⟨f i a.1, isAlgebraicValued_iff.mp (halg i) a.1⟩ / 2
    else -⟨f i a.1, isAlgebraicValued_iff.mp (halg i) a.1⟩
  have hA_li : LinearIndependent algSubfield A := by
    let _ : Fintype ι := Fintype.ofFinite ι
    refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
    let c' : ι → integralClosure ℚ ℂ := fun j ↦ algSubfieldEquiv (c j)
    have hc'_val : ∀ j : ι, (c' j : ℂ) = (c j : ℂ) := fun _ ↦ rfl
    let Φ : ZMod (p ^ k) → ℂ := ∑ j : ι, (c' j : ℂ) • f j
    have hΦ_even : Φ.Even := fun x ↦ by
      simp only [Φ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, heven _ x]
    have hΦ_dir : IsDirichletType Φ := isDirichletType_iff.mpr fun x hx ↦ by
      simp only [Φ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        isDirichletType_iff.mp (hdir _) x hx, mul_zero, Finset.sum_const_zero]
    have hΦ_half : ∀ a ∈ halfCoprimeSet (p ^ k), Φ a = 0 := fun a ha ↦ by
      have ha_eq := congr_fun hc ⟨a, ha⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at ha_eq
      have haC := congr_arg (Subtype.val : algSubfield → ℂ) ha_eq
      push_cast at haC
      have hsum_neg : ∑ j : ι, (c' j : ℂ) * f j a = 0 := by
        by_cases hq2 : p ^ k = 2
        · have hA_val : ∀ j : ι, (A j ⟨a, ha⟩ : ℂ) = -(f j a) / 2 := fun j ↦ by
            simp only [A, hq2, ↓reduceIte]; rfl
          simp only [hA_val] at haC
          have hmul : ∑ j : ι, (c j : ℂ) * (-(f j a) / 2) =
              -(∑ j : ι, (c' j : ℂ) * f j a) / 2 := by
            have hterm : ∑ j : ι, (c j : ℂ) * (-(f j a) / 2) =
                ∑ j : ι, -((c' j : ℂ) * f j a) / 2 :=
              Finset.sum_congr rfl fun j _ ↦ by rw [hc'_val j]; ring
            rw [hterm, ← Finset.sum_div, ← Finset.sum_neg_distrib]
          rw [hmul] at haC
          linear_combination -2 * haC
        · have hA_val : ∀ j : ι, (A j ⟨a, ha⟩ : ℂ) = -(f j a) := fun j ↦ by
            simp only [A, hq2, ↓reduceIte]; rfl
          simp only [hA_val] at haC
          have hmul : ∑ j : ι, (c j : ℂ) * -(f j a) = -(∑ j : ι, (c' j : ℂ) * f j a) := by
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [hc'_val j]; ring
          rw [hmul] at haC
          exact neg_eq_zero.mp haC
      simpa [Φ, Finset.sum_apply, smul_eq_mul] using hsum_neg
    have hΦ_zero : Φ = 0 :=
      eq_zero_of_even_dirichletType_halfCoprimeSet_eq_zero hpow2 hΦ_even hΦ_dir hΦ_half
    have hrel : ∑ j : ι, c' j • f j = 0 := by
      ext x
      have hx := congr_fun hΦ_zero x
      simpa [Φ, Finset.sum_apply, Subalgebra.smul_def] using hx
    have hc'0 : c' i = 0 := Fintype.linearIndependent_iff.mp hli c' hrel i
    exact algSubfieldEquiv.injective (by simpa [c'] using hc'0)
  have hcomb_eq : (fun i ↦ ∑ a : halfCoprimeSet (p ^ k), algebraMap algSubfield ℂ (A i a) * y a) =
      fun i ↦ deriv (ZMod.LFunction (f i)) 0 := by
    ext i
    rw [deriv_LFunction_zero_of_even_dirichletType_ge_two hpow2 (heven i) (hdir i)]
    by_cases hq2 : p ^ k = 2
    · simp only [hq2, ↓reduceIte]
      have h1_mem : 1 ∈ halfCoprimeSet 2 := mem_halfCoprimeSet.mpr (by decide)
      have ha_eq : ∀ a : halfCoprimeSet (p ^ k), a = ⟨1, hq2.symm ▸ h1_mem⟩ := fun a ↦ by
        have ha_mem := mem_halfCoprimeSet.mp a.2
        have ha1 : 1 ≤ a.1 := ha_mem.1
        have ha2 : a.1 ≤ p ^ k / 2 := ha_mem.2.1
        have hdiv : p ^ k / 2 = 1 := by rw [hq2]
        rw [hdiv] at ha2
        exact Subtype.ext (show a.1 = 1 by omega)
      rw [Finset.sum_eq_single ⟨1, hq2.symm ▸ h1_mem⟩
        (fun b _ hb ↦ absurd (ha_eq b) hb) (by simp)]
      have hA_val : algebraMap algSubfield ℂ (A i ⟨1, hq2.symm ▸ h1_mem⟩) = -(f i 1) / 2 := by
        simp only [A, hq2, ↓reduceIte, map_div₀, map_neg, map_ofNat, Nat.cast_one]
        rfl
      have hy_val : y ⟨1, hq2.symm ▸ h1_mem⟩ = (Real.log 2 : ℂ) := by
        dsimp only [y]
        rw [hq2]
        norm_num [Real.sin_pi_div_two]
      rw [hA_val, hy_val]
      ring
    · simp only [hq2, ↓reduceIte]
      rw [← Finset.sum_coe_sort (halfCoprimeSet (p ^ k))
        (fun a ↦ f i a * (Real.log (2 * Real.sin (a * Real.pi / (p ^ k : ℕ))) : ℂ)),
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hA_val : algebraMap algSubfield ℂ (A i a) = -(f i a.1) := by
        simp only [A, hq2, ↓reduceIte, map_neg]
        rfl
      rw [hA_val]
      dsimp only [y]
      ring
  have hind_alg : AlgebraicIndependent algSubfield (fun i ↦ deriv (ZMod.LFunction (f i)) 0) :=
    hcomb_eq ▸ PaperLib.AlgebraicIndependent.linearCombination_of_linearIndependent hy_ind hA_li
  exact algebraicIndependent_transfer algSubfieldEquiv (fun _ ↦ rfl) hind_alg

/-- Conditional algebraic independence of `L'(0, f i)` over `ℚ̄` under
`Complex.WeakSchanuelConjecture`, stated via `IsPrimePow q` for any modulus `q` with
`[NeZero q]`. -/
theorem thm4_3_repaired_algebraic_of_isPrimePow_of_weakSchanuel {q : ℕ} [NeZero q]
    (hq : IsPrimePow q) (hWS : PaperLib.Complex.WeakSchanuelConjecture) {ι : Type*} [Finite ι]
    {f : ι → ZMod q → ℂ} (heven : ∀ i, (f i).Even) (hdir : ∀ i, IsDirichletType (f i))
    (halg : ∀ i, IsAlgebraicValued (f i)) (hli : LinearIndependent (integralClosure ℚ ℂ) f) :
    AlgebraicIndependent (integralClosure ℚ ℂ) (fun i ↦ deriv (ZMod.LFunction (f i)) 0) := by
  rcases hq with ⟨p, k, hp_prime, hk, rfl⟩
  exact thm4_3_repaired_algebraic_of_weakSchanuel (Nat.prime_iff.mpr hp_prime) hk hWS heven hdir
    halg hli

/-- Conditional algebraic independence of `L'(0, f i)` over `ℚ` at prime-power moduli `p^k`
(`k ≥ 1`) under `Complex.WeakSchanuelConjecture`, for any finite `ℚ̄`-linearly independent family
`f` of even Dirichlet-type algebraic-valued functions. -/
theorem thm4_3_repaired_of_weakSchanuel {p k : ℕ} [NeZero (p ^ k)] (hp : p.Prime) (hk : 1 ≤ k)
    (hWS : PaperLib.Complex.WeakSchanuelConjecture) {ι : Type*} [Finite ι]
    {f : ι → ZMod (p ^ k) → ℂ} (heven : ∀ i, (f i).Even) (hdir : ∀ i, IsDirichletType (f i))
    (halg : ∀ i, IsAlgebraicValued (f i)) (hli : LinearIndependent (integralClosure ℚ ℂ) f) :
    AlgebraicIndependent ℚ (fun i ↦ deriv (ZMod.LFunction (f i)) 0) := by
  have hind := thm4_3_repaired_algebraic_of_weakSchanuel hp hk hWS heven hdir halg hli
  rw [algebraicIndependent_iff]
  intro P hP
  let j : ℚ →+* integralClosure ℚ ℂ := algebraMap ℚ (integralClosure ℚ ℂ)
  have hP_map : MvPolynomial.aeval (fun i ↦ deriv (ZMod.LFunction (f i)) 0)
      (MvPolynomial.map j P) = 0 := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    simpa only [IsScalarTower.algebraMap_eq ℚ (integralClosure ℚ ℂ) ℂ, MvPolynomial.aeval_def]
      using hP
  have hmap0 := algebraicIndependent_iff.mp hind (MvPolynomial.map j P) hP_map
  exact MvPolynomial.map_injective j j.injective (by simpa using hmap0)

/-- Non-vacuity witness at `q = 5`, `m = 2`: the indicators `1_{±1}` and `1_{±2}` on `ZMod 5` are
even, Dirichlet-type, algebraic-valued, and `ℚ̄`-linearly independent, so under
`Complex.WeakSchanuelConjecture` their `L'(0, f i)` values are algebraically independent over
`ℚ̄`. -/
theorem thm4_3_nonvacuity (hWS : PaperLib.Complex.WeakSchanuelConjecture) :
    ∃ f : Fin 2 → ZMod 5 → ℂ,
      (∀ i, (f i).Even ∧ IsDirichletType (f i) ∧ IsAlgebraicValued (f i)) ∧
        LinearIndependent (integralClosure ℚ ℂ) f ∧
        AlgebraicIndependent (integralClosure ℚ ℂ)
          (fun i ↦ deriv (ZMod.LFunction (f i)) 0) := by
  let f₀ : ZMod 5 → ℂ := fun x ↦ if x = 1 ∨ x = -1 then 1 else 0
  let f₁ : ZMod 5 → ℂ := fun x ↦ if x = 2 ∨ x = -2 then 1 else 0
  have hf₀_even : f₀.Even := fun x ↦ by
    have h1 : (-x = (1 : ZMod 5) ∨ -x = -1) ↔ (x = 1 ∨ x = -1) := by
      rw [neg_eq_iff_eq_neg, neg_eq_iff_eq_neg, neg_neg, or_comm]
    simp only [f₀, h1]
  have hf₁_even : f₁.Even := fun x ↦ by
    have h2 : (-x = (2 : ZMod 5) ∨ -x = -2) ↔ (x = 2 ∨ x = -2) := by
      rw [neg_eq_iff_eq_neg, neg_eq_iff_eq_neg, neg_neg, or_comm]
    simp only [f₁, h2]
  have h5_dir : ∀ g : ZMod 5 → ℂ, g 0 = 0 → IsDirichletType g := fun g hg0 ↦
    isDirichletType_iff.mpr fun x hx ↦ by
      by_cases hx0 : x = 0
      · exact hx0 ▸ hg0
      · have : Fact (Nat.Prime 5) := ⟨by decide⟩
        exact absurd (isUnit_iff_ne_zero.mpr hx0) hx
  have hf₀_dir : IsDirichletType f₀ :=
    h5_dir f₀ (by dsimp only [f₀]; exact ite_eq_right_iff.mpr (by decide))
  have hf₁_dir : IsDirichletType f₁ :=
    h5_dir f₁ (by dsimp only [f₁]; exact ite_eq_right_iff.mpr (by decide))
  have hf₀_alg : IsAlgebraicValued f₀ := isAlgebraicValued_iff.mpr fun x ↦ by
    dsimp only [f₀]; split_ifs <;> [exact isAlgebraic_one; exact isAlgebraic_zero]
  have hf₁_alg : IsAlgebraicValued f₁ := isAlgebraicValued_iff.mpr fun x ↦ by
    dsimp only [f₁]; split_ifs <;> [exact isAlgebraic_one; exact isAlgebraic_zero]
  let f : Fin 2 → ZMod 5 → ℂ := fun i ↦ if i = 0 then f₀ else f₁
  have hf_zero : f 0 = f₀ := by dsimp only [f]; exact ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)
  have hf_one : f 1 = f₁ := by dsimp only [f]; exact ite_eq_right_iff.mpr (by decide)
  have hf_props : ∀ i, (f i).Even ∧ IsDirichletType (f i) ∧ IsAlgebraicValued (f i) := fun i ↦ by
    fin_cases i
    · rw [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl, hf_zero]
      exact ⟨hf₀_even, hf₀_dir, hf₀_alg⟩
    · rw [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl, hf_one]
      exact ⟨hf₁_even, hf₁_dir, hf₁_alg⟩
  have hf_li : LinearIndependent (integralClosure ℚ ℂ) f := by
    refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
    rw [Fin.sum_univ_two] at hc
    have h1 := congr_fun hc 1
    have h2 := congr_fun hc 2
    have hf01 : f 0 1 = 1 := by
      rw [hf_zero]; dsimp only [f₀]; exact ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl rfl) h
    have hf02 : f 0 2 = 0 := by
      rw [hf_zero]; dsimp only [f₀]; exact ite_eq_right_iff.mpr (by decide)
    have hf11 : f 1 1 = 0 := by
      rw [hf_one]; dsimp only [f₁]; exact ite_eq_right_iff.mpr (by decide)
    have hf12 : f 1 2 = 1 := by
      rw [hf_one]; dsimp only [f₁]; exact ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl rfl) h
    simp only [Pi.add_apply, Pi.smul_apply, Subalgebra.smul_def, smul_eq_mul, Pi.zero_apply,
      hf01, hf02, hf11, hf12, mul_one, mul_zero, add_zero, zero_add] at h1 h2
    fin_cases i
    · exact Subtype.ext (by simpa using h1)
    · exact Subtype.ext (by simpa using h2)
  refine ⟨f, hf_props, hf_li, ?_⟩
  exact thm4_3_repaired_algebraic_of_isPrimePow_of_weakSchanuel (Nat.prime_five.isPrimePow) hWS
    (fun i ↦ (hf_props i).1) (fun i ↦ (hf_props i).2.1) (fun i ↦ (hf_props i).2.2) hf_li

end Papers.arxiv_2408_13737
