module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aldo Conca, "A note on the 𝑉-invariant",
   arXiv:2401.00022v1, https://arxiv.org/abs/2401.00022v1, DOI: https://doi.org/10.1090/proc/16767.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Papers.arxiv_2401_00022.MainTheorem

import PaperLib.RingTheory.GradedAlgebra.HomogeneousIdeal
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.Linarith

/-!
# Concrete Polynomial Examples and Non-Vacuity Checks

This module verifies that all hypotheses of Conca's main results (`lemma_main2`, `theorem_main1`,
and `remark_reduction`) hold jointly on genuine polynomial rings over $\mathbb{Q}$, and computes
exact values of the $v$-invariant on three explicit non-degenerate examples:

1. **Principal quadratic ideal in $\mathbb{Q}[x]$**: $I = (x^2)$ and $P = (x)$ satisfy
   $v_P(I^n) = 2n - 1$ for all $n \ge 1$ (showing that the constant term $b = -1$ is genuinely
   negative) and instantiate `theorem_main1`.
2. **Proper homogeneous reduction in $\mathbb{Q}[x_0, x_1]$**: $J_2 = (x_0^2, x_1^2) \subsetneq
   I_2 = (x_0^2, x_0 x_1, x_1^2) = \mathfrak{m}^2$ satisfies $J_2 I_2 = I_2^2$ and
   $\mathrm{Ass}(R_2 / I_2^n) = \{\mathfrak{m}\}$ for all $n \ge 1$, instantiating
   `remark_reduction`.
3. **Embedded prime witness in $\mathbb{Q}[x_0, x_1]$**: $I_3 = (x_0^2, x_0 x_1)$ has minimal
   prime $P_3 = (x_0)$ and embedded prime $\mathfrak{m} = (x_0, x_1) \in X_{P_3}$ (so
   $X_{P_3} \neq \emptyset$ and $Q \neq \top$), with $v_{P_3}(I_3) = 1$, instantiating
   `lemma_main2`.

All proofs rely only on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2401_00022

open MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### Private polynomial and colon helpers -/

section PrivateHelpers

private lemma bot_colon_quotientMk_eq_colon {R : Type*} [CommRing R] (I : Ideal R) (x : R) :
    (⊥ : Submodule R (R ⧸ I)).colon {Ideal.Quotient.mk I x} = I.colon {x} := by
  ext r
  rw [Submodule.mem_colon_singleton, Submodule.mem_colon_singleton, Submodule.mem_bot]
  change r • Ideal.Quotient.mk I x = 0 ↔ r * x ∈ I
  rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]

private lemma mem_associatedPrimes_of_colon_eq {R : Type*} [CommRing R] [IsNoetherianRing R]
    {I P : Ideal R} (hP : P.IsPrime) {x : R} (hx : P = I.colon {x}) :
    P ∈ associatedPrimes R (R ⧸ I) := by
  rw [AssociatedPrimes.mem_iff, isAssociatedPrime_iff]
  exact ⟨hP, Ideal.Quotient.mk I x, by rw [bot_colon_quotientMk_eq_colon, hx]⟩

private lemma X_eq_monomial_single {σ : Type*} (i : σ) :
    (MvPolynomial.X i : MvPolynomial σ ℚ) = MvPolynomial.monomial (Finsupp.single i 1) 1 := rfl

private lemma coeff_mul_monomial_one_eq_zero_of_not_le {σ : Type*}
    (f : MvPolynomial σ ℚ) {d e : σ →₀ ℕ} (hle : ¬ e ≤ d) :
    (f * MvPolynomial.monomial e (1 : ℚ)).coeff d = 0 := by
  classical
  rw [MvPolynomial.coeff_mul]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  rw [Finset.mem_antidiagonal] at hx
  rw [MvPolynomial.coeff_monomial]
  split_ifs with he
  · exfalso
    apply hle
    rw [he, ← hx]
    exact le_add_self
  · simp

private lemma coeff_mul_monomial_one_add {σ : Type*}
    (f : MvPolynomial σ ℚ) (d e : σ →₀ ℕ) :
    (f * MvPolynomial.monomial e (1 : ℚ)).coeff (d + e) = f.coeff d := by
  simp [MvPolynomial.coeff_mul_monomial]

private lemma coeff_add_apply {σ : Type*}
    (f g : MvPolynomial σ ℚ) (d : σ →₀ ℕ) :
    (f + g).coeff d = f.coeff d + g.coeff d := by
  simp [AddMonoidAlgebra.coeff_add]

private lemma fin1_eq_single (d : Fin 1 →₀ ℕ) : d = Finsupp.single (0 : Fin 1) (d 0) :=
  Finsupp.ext fun i ↦ by fin_cases i; simp

private lemma fin1_degree_eq (d : Fin 1 →₀ ℕ) : d.degree = d 0 := by
  rw [fin1_eq_single d]
  simp [Finsupp.degree_single]

private lemma fin2_degree_eq (d : Fin 2 →₀ ℕ) : d.degree = d 0 + d 1 := by
  rw [Finsupp.degree_eq_weight_one]
  change (Finsupp.linearCombination ℕ (1 : Fin 2 → ℕ)) d = d 0 + d 1
  simp [Finsupp.linearCombination_apply, Finsupp.sum_fintype, Fin.sum_univ_two]

end PrivateHelpers

/-! ### Example 1: Principal quadratic ideal in $\mathbb{Q}[x]$ -/

section Example1

/-- The principal quadratic ideal $I = (x^2) \subset \mathbb{Q}[x]$. -/
noncomputable def ex1Ideal : Ideal (MvPolynomial (Fin 1) ℚ) :=
  Ideal.span {MvPolynomial.X (0 : Fin 1) ^ 2}

/-- Definitional unfolding of `ex1Ideal`. -/
theorem ex1Ideal_def :
    ex1Ideal = Ideal.span {MvPolynomial.X (0 : Fin 1) ^ 2} := by rfl

/-- The prime ideal $P = (x) \subset \mathbb{Q}[x]$. -/
noncomputable def ex1Prime : Ideal (MvPolynomial (Fin 1) ℚ) :=
  Ideal.span {MvPolynomial.X (0 : Fin 1)}

/-- Definitional unfolding of `ex1Prime`. -/
theorem ex1Prime_def :
    ex1Prime = Ideal.span {MvPolynomial.X (0 : Fin 1)} := by rfl

/-- The ideal $(x^2) \subset \mathbb{Q}[x]$ is nonzero. -/
theorem ex1Ideal_ne_bot : ex1Ideal ≠ ⊥ := by
  intro h
  have hmem : (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℚ) ^ 2 ∈ (⊥ : Ideal _) := by
    rw [← h, ex1Ideal_def]
    exact Ideal.subset_span (Set.mem_singleton _)
  rw [Ideal.mem_bot] at hmem
  exact pow_ne_zero 2 (MvPolynomial.X_ne_zero (0 : Fin 1)) hmem

/-- `ex1Ideal` is spanned by the single-element range of $x^2$. -/
theorem ex1Ideal_eq_span_range :
    ex1Ideal = Ideal.span (Set.range
      (fun _ : Fin 1 ↦ (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℚ) ^ 2)) := by
  rw [ex1Ideal_def, Set.range_const]

/-- The generator $x^2$ is homogeneous of degree $2$. -/
theorem ex1Gen_mem_homogeneousSubmodule :
    ∀ _ : Fin 1, (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℚ) ^ 2 ∈
      MvPolynomial.homogeneousSubmodule (Fin 1) ℚ 2 := by
  intro _
  rw [MvPolynomial.mem_homogeneousSubmodule]
  simpa using (MvPolynomial.isHomogeneous_X ℚ (0 : Fin 1)).pow 2

private lemma ex1Prime_eq_ker_eval :
    ex1Prime = RingHom.ker (MvPolynomial.eval (0 : Fin 1 → ℚ)) := by
  rw [ex1Prime_def]
  apply le_antisymm
  · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, MvPolynomial.eval_X]
    rfl
  · intro f hf
    rw [RingHom.mem_ker] at hf
    have h0 : f.coeff (0 : Fin 1 →₀ ℕ) = 0 := by
      simpa [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq] using hf
    rw [f.as_sum]
    refine Submodule.sum_mem _ fun d hd ↦ ?_
    have hd0 : d 0 ≠ 0 := by
      intro hzero
      have hd_eq : d = 0 := by
        rw [fin1_eq_single d, hzero, Finsupp.single_zero]
      exact MvPolynomial.mem_support_iff.mp hd (hd_eq ▸ h0)
    have hmon : MvPolynomial.monomial d (f.coeff d) =
        MvPolynomial.monomial (Finsupp.single 0 (d 0 - 1)) (f.coeff d) *
          MvPolynomial.X (0 : Fin 1) := by
      rw [X_eq_monomial_single, MvPolynomial.monomial_mul_monomial, mul_one, ← Finsupp.single_add,
        Nat.sub_add_cancel (Nat.pos_of_ne_zero hd0), ← fin1_eq_single d]
    rw [hmon, Ideal.mem_span_singleton]
    exact dvd_mul_left _ _

/-- The ideal $(x) \subset \mathbb{Q}[x]$ is prime. -/
theorem ex1Prime_isPrime : ex1Prime.IsPrime := by
  rw [ex1Prime_eq_ker_eval]
  exact Ideal.comap_isPrime (MvPolynomial.eval (0 : Fin 1 → ℚ)) ⊥

private lemma ex1Ideal_pow_eq (n : ℕ) :
    ex1Ideal ^ n =
      Ideal.span {(MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℚ) ^ (2 * n)} := by
  rw [ex1Ideal_def, Ideal.span_singleton_pow, ← pow_mul]

/-- For every $n \ge 1$, $(x) = (x^2)^n : x^{2n - 1}$. -/
theorem ex1Prime_eq_colon_pow {n : ℕ} (hn : 1 ≤ n) :
    ex1Prime = (ex1Ideal ^ n).colon {MvPolynomial.X (0 : Fin 1) ^ (2 * n - 1)} := by
  ext r
  rw [ex1Prime_def, Submodule.mem_colon_singleton, smul_eq_mul, ex1Ideal_pow_eq,
    Ideal.mem_span_singleton, Ideal.mem_span_singleton]
  have hpow : (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℚ) ^ (2 * n) =
      MvPolynomial.X (0 : Fin 1) * MvPolynomial.X (0 : Fin 1) ^ (2 * n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hne : (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℚ) ^ (2 * n - 1) ≠ 0 :=
    pow_ne_zero _ (MvPolynomial.X_ne_zero (0 : Fin 1))
  rw [hpow, mul_comm (MvPolynomial.X (0 : Fin 1)), mul_comm r, mul_dvd_mul_iff_left hne]

/-- For every $n \ge 1$, $(x)$ is an associated prime of $\mathbb{Q}[x] / (x^2)^n$. -/
theorem ex1Prime_mem_associatedPrimes_pow {n : ℕ} (hn : 1 ≤ n) :
    ex1Prime ∈ associatedPrimes (MvPolynomial (Fin 1) ℚ)
      (MvPolynomial (Fin 1) ℚ ⧸ ex1Ideal ^ n) :=
  mem_associatedPrimes_of_colon_eq ex1Prime_isPrime (ex1Prime_eq_colon_pow hn)

/-- The prime $(x)$ belongs to the asymptotic associated primes $\mathcal{A}((x^2))$. -/
theorem ex1Prime_mem_asymptoticAssociatedPrimes :
    ex1Prime ∈ ex1Ideal.asymptoticAssociatedPrimes := by
  rw [Ideal.mem_asymptoticAssociatedPrimes_iff, Filter.eventually_atTop]
  exact ⟨1, fun n hn ↦ ex1Prime_mem_associatedPrimes_pow hn⟩

/-- Exact formula: $v_{(x)}((x^2)^n) = 2n - 1$ for every $n \ge 1$. -/
theorem ex1_vInvariant_pow {n : ℕ} (hn : 1 ≤ n) :
    vInvariant (MvPolynomial.homogeneousSubmodule (Fin 1) ℚ) (ex1Ideal ^ n) ex1Prime =
      2 * n - 1 := by
  apply le_antisymm
  · refine vInvariant_le (u := 2 * n - 1) (f := MvPolynomial.X (0 : Fin 1) ^ (2 * n - 1)) ?_
      (ex1Prime_eq_colon_pow hn)
    rw [MvPolynomial.mem_homogeneousSubmodule]
    simpa using (MvPolynomial.isHomogeneous_X ℚ (0 : Fin 1)).pow (2 * n - 1)
  · have hI_hom : (ex1Ideal ^ n).IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin 1) ℚ) := by
      rw [ex1Ideal_pow_eq]
      refine Ideal.homogeneous_span _ _ fun y hy ↦ ?_
      rw [Set.mem_singleton_iff] at hy
      refine ⟨2 * n, hy ▸ ?_⟩
      rw [MvPolynomial.mem_homogeneousSubmodule]
      simpa using (MvPolynomial.isHomogeneous_X ℚ (0 : Fin 1)).pow (2 * n)
    refine le_vInvariant hI_hom (ex1Prime_mem_associatedPrimes_pow hn) fun u hu f hf hcol ↦ ?_
    have hf_mon : f = MvPolynomial.monomial (Finsupp.single 0 u)
        (f.coeff (Finsupp.single 0 u)) := by
      ext d
      rw [MvPolynomial.coeff_monomial]
      split_ifs with hd
      · rw [hd]
      · by_contra hne
        have hmem := (MvPolynomial.mem_homogeneousSubmodule u f).mp hf
        have hdeg : d.degree = u := by
          rw [Finsupp.degree_eq_weight_one]
          exact hmem hne
        rw [fin1_degree_eq] at hdeg
        exact hd (by rw [← hdeg, ← fin1_eq_single d])
    have hx_mem : MvPolynomial.X (0 : Fin 1) ∈ (ex1Ideal ^ n).colon {f} := by
      rw [← hcol, ex1Prime_def]
      exact Ideal.subset_span (Set.mem_singleton _)
    rw [Submodule.mem_colon_singleton, smul_eq_mul, ex1Ideal_pow_eq,
      Ideal.mem_span_singleton] at hx_mem
    obtain ⟨g, hg⟩ := hx_mem
    have hcoeff : (MvPolynomial.X (0 : Fin 1) * f).coeff (Finsupp.single 0 (u + 1)) = 0 := by
      rw [hg, mul_comm, MvPolynomial.X_pow_eq_monomial]
      refine coeff_mul_monomial_one_eq_zero_of_not_le g fun hle ↦ ?_
      have hle0 := hle (0 : Fin 1)
      simp at hle0
      omega
    have hc0 : f.coeff (Finsupp.single 0 u) = 0 := by
      have hmul : MvPolynomial.X (0 : Fin 1) * f =
          MvPolynomial.monomial (Finsupp.single 0 (u + 1)) (f.coeff (Finsupp.single 0 u)) := by
        conv_lhs => rw [hf_mon, X_eq_monomial_single, MvPolynomial.monomial_mul_monomial, one_mul,
          ← Finsupp.single_add, add_comm 1 u]
      rw [hmul, MvPolynomial.coeff_monomial] at hcoeff
      simpa using hcoeff
    have hf0 : f = 0 := by rw [hf_mon, hc0, map_zero]
    rw [hf0] at hcol
    have htop : (ex1Ideal ^ n).colon {(0 : MvPolynomial (Fin 1) ℚ)} = ⊤ := by
      ext r; simp [Submodule.mem_colon_singleton]
    exact ex1Prime_isPrime.ne_top (hcol.trans htop)

/-- Integer-valued linear form $v_{(x)}((x^2)^n) = 2n + (-1)$ for all $n \ge 1$, demonstrating
that the constant term $b = -1 \in \mathbb{Z}$ in `theorem_main1` is genuinely negative. -/
theorem ex1_vInvariant_pow_int {n : ℕ} (hn : 1 ≤ n) :
    (vInvariant (MvPolynomial.homogeneousSubmodule (Fin 1) ℚ) (ex1Ideal ^ n) ex1Prime : ℤ) =
      2 * (n : ℤ) + (-1) := by
  rw [ex1_vInvariant_pow hn, Nat.cast_sub (by omega)]
  push_cast
  ring

/-- Direct instantiation of `theorem_main1` on $(x^2) \subset \mathbb{Q}[x]$ at $P = (x)$,
verifying joint non-vacuity of all hypotheses of `theorem_main1`. -/
theorem ex1_theorem_main1 :
    ∃ (i : Fin 1) (b : ℤ) (N : ℕ), ∀ n ≥ N,
      (vInvariant (MvPolynomial.homogeneousSubmodule (Fin 1) ℚ) (ex1Ideal ^ n) ex1Prime : ℤ) =
        ((fun _ : Fin 1 ↦ (2 : ℕ)) i : ℤ) * n + b :=
  theorem_main1 (K := ℚ) ex1Ideal_ne_bot ex1Gen_mem_homogeneousSubmodule
    ex1Ideal_eq_span_range ex1Prime_mem_asymptoticAssociatedPrimes

end Example1

/-! ### Example 2: Proper homogeneous reduction in $\mathbb{Q}[x_0, x_1]$ -/

section Example2

/-- The homogeneous maximal ideal $\mathfrak{m} = (x_0, x_1) \subset \mathbb{Q}[x_0, x_1]$. -/
noncomputable def ex2MaxIdeal : Ideal (MvPolynomial (Fin 2) ℚ) :=
  Ideal.span {MvPolynomial.X (0 : Fin 2), MvPolynomial.X (1 : Fin 2)}

/-- Definitional unfolding of `ex2MaxIdeal`. -/
theorem ex2MaxIdeal_def :
    ex2MaxIdeal = Ideal.span {MvPolynomial.X (0 : Fin 2), MvPolynomial.X (1 : Fin 2)} := by rfl

/-- The ideal $I_2 = (x_0^2, x_0 x_1, x_1^2) = \mathfrak{m}^2 \subset \mathbb{Q}[x_0, x_1]$. -/
noncomputable def ex2Ideal : Ideal (MvPolynomial (Fin 2) ℚ) :=
  Ideal.span {MvPolynomial.X (0 : Fin 2) ^ 2,
    MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2),
    MvPolynomial.X (1 : Fin 2) ^ 2}

/-- Definitional unfolding of `ex2Ideal`. -/
theorem ex2Ideal_def :
    ex2Ideal = Ideal.span {MvPolynomial.X (0 : Fin 2) ^ 2,
      MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2),
      MvPolynomial.X (1 : Fin 2) ^ 2} := by rfl

/-- The proper homogeneous reduction $J_2 = (x_0^2, x_1^2) \subsetneq I_2$. -/
noncomputable def ex2Reduction : Ideal (MvPolynomial (Fin 2) ℚ) :=
  Ideal.span {MvPolynomial.X (0 : Fin 2) ^ 2, MvPolynomial.X (1 : Fin 2) ^ 2}

/-- Definitional unfolding of `ex2Reduction`. -/
theorem ex2Reduction_def :
    ex2Reduction =
      Ideal.span {MvPolynomial.X (0 : Fin 2) ^ 2, MvPolynomial.X (1 : Fin 2) ^ 2} := by
  rfl

private lemma ex2MaxIdeal_eq_ker_eval :
    ex2MaxIdeal = RingHom.ker (MvPolynomial.eval (0 : Fin 2 → ℚ)) := by
  rw [ex2MaxIdeal_def]
  apply le_antisymm
  · rw [Ideal.span_le]
    intro g hg
    rcases hg with rfl | rfl <;> simp [RingHom.mem_ker]
  · intro f hf
    rw [RingHom.mem_ker] at hf
    have h0 : f.coeff (0 : Fin 2 →₀ ℕ) = 0 := by
      simpa [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq] using hf
    rw [f.as_sum]
    refine Submodule.sum_mem _ fun d hd ↦ ?_
    have hd_ne : d ≠ 0 := fun hzero ↦ MvPolynomial.mem_support_iff.mp hd (hzero ▸ h0)
    have hdeg : 1 ≤ d 0 ∨ 1 ≤ d 1 := by
      by_contra h
      push Not at h
      apply hd_ne
      exact Finsupp.ext fun i ↦ by fin_cases i <;> simp <;> omega
    rcases hdeg with h0_pos | h1_pos
    · have hmon : MvPolynomial.monomial d (f.coeff d) =
          MvPolynomial.monomial (d - Finsupp.single 0 1) (f.coeff d) *
            MvPolynomial.X (0 : Fin 2) := by
        rw [X_eq_monomial_single, MvPolynomial.monomial_mul_monomial, mul_one]
        exact congrArg (fun e ↦ MvPolynomial.monomial e (f.coeff d))
          (Finsupp.ext fun i ↦ by fin_cases i <;> simp; omega)
      rw [hmon]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    · have hmon : MvPolynomial.monomial d (f.coeff d) =
          MvPolynomial.monomial (d - Finsupp.single 1 1) (f.coeff d) *
            MvPolynomial.X (1 : Fin 2) := by
        rw [X_eq_monomial_single, MvPolynomial.monomial_mul_monomial, mul_one]
        exact congrArg (fun e ↦ MvPolynomial.monomial e (f.coeff d))
          (Finsupp.ext fun i ↦ by fin_cases i <;> simp; omega)
      rw [hmon]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))

/-- The ideal $\mathfrak{m} = (x_0, x_1)$ is maximal in $\mathbb{Q}[x_0, x_1]$. -/
theorem ex2MaxIdeal_isMaximal : ex2MaxIdeal.IsMaximal := by
  rw [ex2MaxIdeal_eq_ker_eval]
  refine RingHom.ker_isMaximal_of_surjective _ fun q ↦ ⟨MvPolynomial.C q, by simp⟩

/-- The ideal $I_2 = (x_0^2, x_0 x_1, x_1^2)$ equals $\mathfrak{m}^2$. -/
theorem ex2Ideal_eq_maxIdeal_sq : ex2Ideal = ex2MaxIdeal ^ 2 := by
  rw [ex2Ideal_def, ex2MaxIdeal_def]
  conv_rhs => rw [pow_two, Ideal.span_mul_span]
  apply le_antisymm
  · rw [Ideal.span_le]
    intro g hg
    rcases hg with rfl | rfl | rfl
    · exact Ideal.subset_span ⟨MvPolynomial.X 0, by simp, MvPolynomial.X 0, by simp, by ring⟩
    · exact Ideal.subset_span ⟨MvPolynomial.X 0, by simp, MvPolynomial.X 1, by simp, rfl⟩
    · exact Ideal.subset_span ⟨MvPolynomial.X 1, by simp, MvPolynomial.X 1, by simp, by ring⟩
  · rw [Ideal.span_le]
    rintro g ⟨a, ha, b, hb, rfl⟩
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact Ideal.subset_span (by simp [pow_two])
    · exact Ideal.subset_span (by simp)
    · rw [mul_comm]; exact Ideal.subset_span (by simp)
    · exact Ideal.subset_span (by simp [pow_two])

/-- The ideal $I_2$ is nonzero. -/
theorem ex2Ideal_ne_bot : ex2Ideal ≠ ⊥ := by
  intro h
  have hmem : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ 2 ∈ (⊥ : Ideal _) := by
    rw [← h, ex2Ideal_def]
    exact Ideal.subset_span (by simp)
  rw [Ideal.mem_bot] at hmem
  exact pow_ne_zero 2 (MvPolynomial.X_ne_zero (0 : Fin 2)) hmem

/-- The ideal $I_2$ is homogeneous with respect to the standard $\mathbb{N}$-grading. -/
theorem ex2Ideal_isHomogeneous :
    ex2Ideal.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin 2) ℚ) := by
  rw [ex2Ideal_def]
  refine Ideal.homogeneous_span _ _ fun g hg ↦ ?_
  rcases hg with rfl | rfl | rfl
  · refine ⟨2, ?_⟩
    rw [MvPolynomial.mem_homogeneousSubmodule]
    simpa using (MvPolynomial.isHomogeneous_X ℚ (0 : Fin 2)).pow 2
  · refine ⟨2, ?_⟩
    rw [MvPolynomial.mem_homogeneousSubmodule]
    exact (MvPolynomial.isHomogeneous_X ℚ (0 : Fin 2)).mul
      (MvPolynomial.isHomogeneous_X ℚ (1 : Fin 2))
  · refine ⟨2, ?_⟩
    rw [MvPolynomial.mem_homogeneousSubmodule]
    simpa using (MvPolynomial.isHomogeneous_X ℚ (1 : Fin 2)).pow 2

/-- Strict inclusion $J_2 = (x_0^2, x_1^2) \subsetneq (x_0^2, x_0 x_1, x_1^2) = I_2$. -/
theorem ex2Reduction_lt_ex2Ideal : ex2Reduction < ex2Ideal := by
  refine lt_of_le_of_ne ?_ ?_
  · rw [ex2Reduction_def, ex2Ideal_def, Ideal.span_le]
    intro g hg
    rcases hg with rfl | rfl <;> exact Ideal.subset_span (by simp)
  · intro heq
    have hmem : MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) ∈ ex2Reduction := by
      rw [heq, ex2Ideal_def]
      exact Ideal.subset_span (by simp)
    rw [ex2Reduction_def, Ideal.mem_span_pair] at hmem
    obtain ⟨a, b, hab⟩ := hmem
    let d₁₁ : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
    have hcoeff_lhs : (a * MvPolynomial.X (0 : Fin 2) ^ 2 +
        b * MvPolynomial.X (1 : Fin 2) ^ 2).coeff d₁₁ = 0 := by
      rw [coeff_add_apply, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial]
      have ha0 := coeff_mul_monomial_one_eq_zero_of_not_le a (d := d₁₁)
        (e := Finsupp.single 0 2) (fun hle ↦ by have := hle 0; simp [d₁₁] at this)
      have hb0 := coeff_mul_monomial_one_eq_zero_of_not_le b (d := d₁₁)
        (e := Finsupp.single 1 2) (fun hle ↦ by have := hle 1; simp [d₁₁] at this)
      rw [ha0, hb0, add_zero]
    have hcoeff_rhs : (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) :
        MvPolynomial (Fin 2) ℚ).coeff d₁₁ = 1 := by
      rw [X_eq_monomial_single, X_eq_monomial_single, MvPolynomial.monomial_mul_monomial, one_mul,
        MvPolynomial.coeff_monomial]
      simp [d₁₁]
    rw [hab, hcoeff_rhs] at hcoeff_lhs
    exact one_ne_zero hcoeff_lhs

/-- Reduction equation $J_2 I_2 = I_2^2$. -/
theorem ex2Reduction_mul_ex2Ideal : ex2Reduction * ex2Ideal = ex2Ideal ^ 2 := by
  apply le_antisymm
  · rw [pow_two]
    exact Ideal.mul_mono_left ex2Reduction_lt_ex2Ideal.le
  · conv_lhs => rw [pow_two, ex2Ideal_def, Ideal.span_mul_span]
    rw [Ideal.span_le]
    rintro g ⟨a, ha, b, hb, rfl⟩
    dsimp only
    change a * b ∈ ex2Reduction * ex2Ideal
    have hx0 : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ 2 ∈ ex2Reduction := by
      rw [ex2Reduction_def]; exact Ideal.subset_span (by simp)
    have hx1 : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ 2 ∈ ex2Reduction := by
      rw [ex2Reduction_def]; exact Ideal.subset_span (by simp)
    have hmemI : ∀ y ∈ ({MvPolynomial.X (0 : Fin 2) ^ 2,
        MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2),
        MvPolynomial.X (1 : Fin 2) ^ 2} : Set (MvPolynomial (Fin 2) ℚ)), y ∈ ex2Ideal := by
      intro y hy; rw [ex2Ideal_def]; exact Ideal.subset_span hy
    rcases ha with rfl | rfl | rfl
    · exact Ideal.mul_mem_mul hx0 (hmemI b hb)
    · rcases hb with rfl | rfl | rfl
      · rw [mul_comm (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2))]
        exact Ideal.mul_mem_mul hx0 (hmemI _ (by simp))
      · have hrew : (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2)) *
            (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2)) =
            (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ 2 *
              MvPolynomial.X (1 : Fin 2) ^ 2 := by ring
        rw [hrew]
        exact Ideal.mul_mem_mul hx0 (hmemI _ (by simp))
      · rw [mul_comm (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2))]
        exact Ideal.mul_mem_mul hx1 (hmemI _ (by simp))
    · exact Ideal.mul_mem_mul hx1 (hmemI b hb)

/-- $J_2 = (x_0^2, x_1^2)$ is a reduction of $I_2 = (x_0^2, x_0 x_1, x_1^2)$. -/
theorem ex2Reduction_isReductionOn :
    ex2Reduction.IsReductionOn ex2Ideal (MvPolynomial (Fin 2) ℚ) := by
  rw [Ideal.isReductionOn_ring_iff]
  exact ⟨ex2Reduction_lt_ex2Ideal.le, 1, by simpa only [pow_one] using ex2Reduction_mul_ex2Ideal⟩

private lemma coeff_eq_zero_of_mem_maxIdeal_pow {k : ℕ} {f : MvPolynomial (Fin 2) ℚ}
    (hf : f ∈ ex2MaxIdeal ^ k) {d : Fin 2 →₀ ℕ} (hd : d 0 + d 1 < k) :
    f.coeff d = 0 := by
  induction k generalizing f d with
  | zero => omega
  | succ m ih =>
    rw [pow_succ] at hf
    refine Submodule.mul_induction_on hf (fun a ha b hb ↦ ?_) (fun x y hx hy ↦ by
      rw [coeff_add_apply, hx, hy, add_zero])
    rw [ex2MaxIdeal_def, Ideal.mem_span_pair] at hb
    obtain ⟨u, v, rfl⟩ := hb
    rw [mul_add, coeff_add_apply]
    have h1 : (a * (u * MvPolynomial.X (0 : Fin 2))).coeff d = 0 := by
      have hrew : a * (u * MvPolynomial.X (0 : Fin 2)) =
          (a * u) * MvPolynomial.monomial (Finsupp.single 0 1) 1 := by
        rw [X_eq_monomial_single, mul_assoc]
      rw [hrew]
      by_cases h0 : 1 ≤ d 0
      · have hd' : d = (d - Finsupp.single 0 1) + Finsupp.single 0 1 :=
          Finsupp.ext fun i ↦ by fin_cases i <;> simp; omega
        rw [hd', coeff_mul_monomial_one_add]
        refine ih (Ideal.mul_mem_right u _ ha) (by simp; omega)
      · exact coeff_mul_monomial_one_eq_zero_of_not_le _ fun hle ↦ by
          have := hle 0; simp at this; omega
    have h2 : (a * (v * MvPolynomial.X (1 : Fin 2))).coeff d = 0 := by
      have hrew : a * (v * MvPolynomial.X (1 : Fin 2)) =
          (a * v) * MvPolynomial.monomial (Finsupp.single 1 1) 1 := by
        rw [X_eq_monomial_single, mul_assoc]
      rw [hrew]
      by_cases h1' : 1 ≤ d 1
      · have hd' : d = (d - Finsupp.single 1 1) + Finsupp.single 1 1 :=
          Finsupp.ext fun i ↦ by fin_cases i <;> simp; omega
        rw [hd', coeff_mul_monomial_one_add]
        refine ih (Ideal.mul_mem_right v _ ha) (by simp; omega)
      · exact coeff_mul_monomial_one_eq_zero_of_not_le _ fun hle ↦ by
          have := hle 1; simp at this; omega
    rw [h1, h2, add_zero]

private lemma ex2MaxIdeal_eq_colon_maxIdeal_pow {k : ℕ} (hk : 1 ≤ k) :
    ex2MaxIdeal = (ex2MaxIdeal ^ k).colon {MvPolynomial.X (0 : Fin 2) ^ (k - 1)} := by
  apply le_antisymm
  · rw [ex2MaxIdeal_def, Ideal.span_le]
    intro g hg
    change g ∈ (ex2MaxIdeal ^ k).colon {MvPolynomial.X (0 : Fin 2) ^ (k - 1)}
    rw [Submodule.mem_colon_singleton, smul_eq_mul]
    have hxpow : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ (k - 1) ∈
        ex2MaxIdeal ^ (k - 1) :=
      Ideal.pow_mem_pow (by rw [ex2MaxIdeal_def]; exact Ideal.subset_span (by simp)) (k - 1)
    have hg_mem : g ∈ ex2MaxIdeal := by rw [ex2MaxIdeal_def]; exact Ideal.subset_span hg
    have hmul : g * MvPolynomial.X (0 : Fin 2) ^ (k - 1) ∈ ex2MaxIdeal * ex2MaxIdeal ^ (k - 1) :=
      Ideal.mul_mem_mul hg_mem hxpow
    rwa [← pow_succ', Nat.sub_add_cancel hk] at hmul
  · intro f hf
    rw [Submodule.mem_colon_singleton, smul_eq_mul] at hf
    have hcoeff := coeff_eq_zero_of_mem_maxIdeal_pow hf (d := Finsupp.single 0 (k - 1)) (by
      simp; omega)
    have h0 : f.coeff (0 : Fin 2 →₀ ℕ) = 0 := by
      have h1 := coeff_mul_monomial_one_add f 0 (Finsupp.single (0 : Fin 2) (k - 1))
      rw [zero_add, ← MvPolynomial.X_pow_eq_monomial] at h1
      rw [← h1]
      exact hcoeff
    rw [ex2MaxIdeal_eq_ker_eval, RingHom.mem_ker]
    simpa [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq] using h0

/-- For every $n \ge 1$, the unique associated prime of $\mathbb{Q}[x_0, x_1] / I_2^n$ is
$\mathfrak{m} = (x_0, x_1)$. -/
theorem ex2AssociatedPrimes_pow {n : ℕ} (hn : 1 ≤ n) :
    associatedPrimes (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ ⧸ ex2Ideal ^ n) =
      {ex2MaxIdeal} := by
  have hpow : ex2Ideal ^ n = ex2MaxIdeal ^ (2 * n) := by
    rw [ex2Ideal_eq_maxIdeal_sq, ← pow_mul]
  rw [hpow]
  ext P
  simp only [Set.mem_singleton_iff]
  constructor
  · intro hP
    have hP_prime : P.IsPrime := (AssociatedPrimes.mem_iff.mp hP).isPrime
    have hle_pow : ex2MaxIdeal ^ (2 * n) ≤ P := fun r hr ↦ by
      refine (AssociatedPrimes.mem_iff.mp hP).annihilator_le (Submodule.mem_annihilator.mpr ?_)
      intro y _
      obtain ⟨r', rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul,
        Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_right r' _ hr
    have hle : ex2MaxIdeal ≤ P := hP_prime.le_of_pow_le hle_pow
    exact (ex2MaxIdeal_isMaximal.eq_of_le hP_prime.ne_top hle).symm
  · rintro rfl
    exact mem_associatedPrimes_of_colon_eq ex2MaxIdeal_isMaximal.isPrime
      (ex2MaxIdeal_eq_colon_maxIdeal_pow (by omega))

/-- The maximal ideal $\mathfrak{m}$ belongs to $\mathcal{A}(I_2)$. -/
theorem ex2MaxIdeal_mem_asymptoticAssociatedPrimes :
    ex2MaxIdeal ∈ ex2Ideal.asymptoticAssociatedPrimes := by
  rw [Ideal.mem_asymptoticAssociatedPrimes_iff, Filter.eventually_atTop]
  exact ⟨1, fun n hn ↦ by rw [ex2AssociatedPrimes_pow hn]; exact Set.mem_singleton _⟩

/-- Direct instantiation of `remark_reduction` on the proper homogeneous reduction
$J_2 = (x_0^2, x_1^2) \subsetneq I_2 = (x_0^2, x_0 x_1, x_1^2)$ at $\mathfrak{m} = (x_0, x_1)$,
verifying joint non-vacuity of `remark_reduction`. -/
theorem ex2_remark_reduction :
    ∃ (j : Fin 2) (b : ℤ) (N : ℕ), ∀ n ≥ N,
      (vInvariant (MvPolynomial.homogeneousSubmodule (Fin 2) ℚ) (ex2Ideal ^ n) ex2MaxIdeal : ℤ) =
        ((![2, 2] : Fin 2 → ℕ) j : ℤ) * n + b := by
  let h : Fin 2 → MvPolynomial (Fin 2) ℚ :=
    ![MvPolynomial.X (0 : Fin 2) ^ 2, MvPolynomial.X (1 : Fin 2) ^ 2]
  have hh : ∀ j : Fin 2,
      h j ∈ MvPolynomial.homogeneousSubmodule (Fin 2) ℚ ((![2, 2] : Fin 2 → ℕ) j) := by
    intro j
    fin_cases j
    · rw [MvPolynomial.mem_homogeneousSubmodule]
      simpa [h] using (MvPolynomial.isHomogeneous_X ℚ (0 : Fin 2)).pow 2
    · rw [MvPolynomial.mem_homogeneousSubmodule]
      simpa [h] using (MvPolynomial.isHomogeneous_X ℚ (1 : Fin 2)).pow 2
  have hJ_span : ex2Reduction = Ideal.span (Set.range h) := by
    rw [ex2Reduction_def]
    congr 1
    ext y
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two, h,
      Matrix.cons_val_zero, Matrix.cons_val_one, eq_comm]
  exact remark_reduction (K := ℚ) ex2Ideal_ne_bot ex2Ideal_isHomogeneous
    ex2Reduction_isReductionOn hh hJ_span ex2MaxIdeal_mem_asymptoticAssociatedPrimes

end Example2

/-! ### Example 3: Embedded prime witness for Lemma 1.2 -/

section Example3

/-- The ideal $I_3 = (x_0^2, x_0 x_1) \subset \mathbb{Q}[x_0, x_1]$ having minimal prime $(x_0)$
and embedded prime $\mathfrak{m} = (x_0, x_1)$. -/
noncomputable def ex3Ideal : Ideal (MvPolynomial (Fin 2) ℚ) :=
  Ideal.span {MvPolynomial.X (0 : Fin 2) ^ 2,
    MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2)}

/-- Definitional unfolding of `ex3Ideal`. -/
theorem ex3Ideal_def :
    ex3Ideal = Ideal.span {MvPolynomial.X (0 : Fin 2) ^ 2,
      MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2)} := by rfl

/-- The minimal prime $P_3 = (x_0) \subset \mathbb{Q}[x_0, x_1]$. -/
noncomputable def ex3Prime : Ideal (MvPolynomial (Fin 2) ℚ) :=
  Ideal.span {MvPolynomial.X (0 : Fin 2)}

/-- Definitional unfolding of `ex3Prime`. -/
theorem ex3Prime_def :
    ex3Prime = Ideal.span {MvPolynomial.X (0 : Fin 2)} := by rfl

private lemma coeff_eq_zero_of_mem_ex3Ideal {f : MvPolynomial (Fin 2) ℚ} (hf : f ∈ ex3Ideal)
    {d : Fin 2 →₀ ℕ} (hd : d 0 = 0 ∨ (d 0 = 1 ∧ d 1 = 0)) :
    f.coeff d = 0 := by
  rw [ex3Ideal_def, Ideal.mem_span_pair] at hf
  obtain ⟨a, b, rfl⟩ := hf
  rw [coeff_add_apply, MvPolynomial.X_pow_eq_monomial]
  have h1 : (a * MvPolynomial.monomial (Finsupp.single 0 2) 1).coeff d = 0 :=
    coeff_mul_monomial_one_eq_zero_of_not_le a fun hle ↦ by
      have := hle 0; simp at this; omega
  have h2 : (b * (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2))).coeff d = 0 := by
    have hmon : (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) :
        MvPolynomial (Fin 2) ℚ) =
        MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
      rw [X_eq_monomial_single, X_eq_monomial_single, MvPolynomial.monomial_mul_monomial, one_mul]
    rw [hmon]
    refine coeff_mul_monomial_one_eq_zero_of_not_le b fun hle ↦ ?_
    have hle0 := hle 0
    have hle1 := hle 1
    simp at hle0 hle1
    omega
  rw [h1, h2, add_zero]

private lemma mem_ex3Prime_iff {f : MvPolynomial (Fin 2) ℚ} :
    f ∈ ex3Prime ↔ ∀ d : Fin 2 →₀ ℕ, d 0 = 0 → f.coeff d = 0 := by
  rw [ex3Prime_def, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨g, rfl⟩ d hd0
    rw [mul_comm, X_eq_monomial_single]
    exact coeff_mul_monomial_one_eq_zero_of_not_le g fun hle ↦ by
      have := hle 0; simp at this; omega
  · intro hf
    rw [f.as_sum]
    refine Finset.dvd_sum fun d hd ↦ ?_
    have hd0 : 1 ≤ d 0 := by
      by_contra h
      exact MvPolynomial.mem_support_iff.mp hd (hf d (by omega))
    refine ⟨MvPolynomial.monomial (d - Finsupp.single 0 1) (f.coeff d), ?_⟩
    rw [X_eq_monomial_single, MvPolynomial.monomial_mul_monomial, one_mul]
    exact congrArg (fun e ↦ MvPolynomial.monomial e (f.coeff d))
      (Finsupp.ext fun i ↦ by fin_cases i <;> simp; omega)

/-- The ideal $I_3 = (x_0^2, x_0 x_1)$ is homogeneous. -/
theorem ex3Ideal_isHomogeneous :
    ex3Ideal.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin 2) ℚ) := by
  rw [ex3Ideal_def]
  refine Ideal.homogeneous_span _ _ fun g hg ↦ ?_
  rcases hg with rfl | rfl
  · refine ⟨2, ?_⟩
    rw [MvPolynomial.mem_homogeneousSubmodule]
    simpa using (MvPolynomial.isHomogeneous_X ℚ (0 : Fin 2)).pow 2
  · refine ⟨2, ?_⟩
    rw [MvPolynomial.mem_homogeneousSubmodule]
    exact (MvPolynomial.isHomogeneous_X ℚ (0 : Fin 2)).mul
      (MvPolynomial.isHomogeneous_X ℚ (1 : Fin 2))

private lemma ex3Prime_eq_ker_eval2 :
    ex3Prime = RingHom.ker
      (MvPolynomial.eval₂Hom Polynomial.C (![0, Polynomial.X] : Fin 2 → Polynomial ℚ)) := by
  let φ := MvPolynomial.eval₂Hom Polynomial.C (![0, Polynomial.X] : Fin 2 → Polynomial ℚ)
  apply le_antisymm
  · rw [ex3Prime_def, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    simp
  · intro f hf
    rw [RingHom.mem_ker] at hf
    rw [mem_ex3Prime_iff]
    intro d hd0
    have hcoeff : (φ f).coeff (d 1) = f.coeff d := by
      have hφ_sum : φ f = ∑ e ∈ f.support,
          if e 0 = 0 then Polynomial.monomial (e 1) (f.coeff e) else 0 := by
        conv_lhs => rw [f.as_sum, map_sum]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ by simp),
          Fin.prod_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        split_ifs with he0
        · rw [he0, pow_zero, one_mul, Polynomial.C_mul_X_pow_eq_monomial]
        · rw [zero_pow he0, zero_mul, mul_zero]
      rw [hφ_sum, ← Polynomial.lcoeff_apply, map_sum]
      simp only [Polynomial.lcoeff_apply]
      have hd_eq : ∀ e : Fin 2 →₀ ℕ, e 0 = 0 → e 1 = d 1 → e = d := fun e he0 he1 ↦
        Finsupp.ext fun i ↦ by fin_cases i <;> simp [he0, hd0, he1]
      by_cases hd_mem : d ∈ f.support
      · rw [Finset.sum_eq_single d]
        · simp [hd0]
        · intro e _ hed
          split_ifs with he0
          · rw [Polynomial.coeff_monomial, Finsupp.single_apply]
            split_ifs with he1
            · exact absurd (hd_eq e he0 he1) hed
            · rfl
          · simp
        · intro h; exact absurd hd_mem h
      · rw [MvPolynomial.notMem_support_iff.mp hd_mem]
        refine Finset.sum_eq_zero fun e he ↦ ?_
        split_ifs with he0
        · rw [Polynomial.coeff_monomial, Finsupp.single_apply]
          split_ifs with he1
          · exact absurd (hd_eq e he0 he1 ▸ he) hd_mem
          · rfl
        · simp
    rw [← hcoeff, hf, Polynomial.coeff_zero]

/-- The ideal $P_3 = (x_0)$ is prime in $\mathbb{Q}[x_0, x_1]$. -/
theorem ex3Prime_isPrime : ex3Prime.IsPrime := by
  rw [ex3Prime_eq_ker_eval2]
  exact Ideal.comap_isPrime _ ⊥

/-- $P_3 = I_3 : x_1$. -/
theorem ex3Prime_eq_colon : ex3Prime = ex3Ideal.colon {MvPolynomial.X (1 : Fin 2)} := by
  apply le_antisymm
  · rw [ex3Prime_def, Ideal.span_singleton_le_iff_mem, Submodule.mem_colon_singleton, smul_eq_mul,
      ex3Ideal_def]
    exact Ideal.subset_span (by simp)
  · intro f hf
    rw [Submodule.mem_colon_singleton, smul_eq_mul] at hf
    rw [mem_ex3Prime_iff]
    intro d hd0
    have hcoeff := coeff_eq_zero_of_mem_ex3Ideal hf (d := d + Finsupp.single 1 1)
      (Or.inl (by simp [hd0]))
    have h1 : (f * MvPolynomial.X (1 : Fin 2)).coeff (d + Finsupp.single 1 1) = f.coeff d := by
      rw [X_eq_monomial_single]
      exact coeff_mul_monomial_one_add f d (Finsupp.single 1 1)
    rwa [h1] at hcoeff

/-- $P_3 = (x_0)$ is an associated prime of $\mathbb{Q}[x_0, x_1] / I_3$. -/
theorem ex3Prime_mem_associatedPrimes :
    ex3Prime ∈ associatedPrimes (MvPolynomial (Fin 2) ℚ)
      (MvPolynomial (Fin 2) ℚ ⧸ ex3Ideal) :=
  mem_associatedPrimes_of_colon_eq ex3Prime_isPrime ex3Prime_eq_colon

/-- $\mathfrak{m} = I_3 : x_0$. -/
theorem ex3MaxIdeal_eq_colon : ex2MaxIdeal = ex3Ideal.colon {MvPolynomial.X (0 : Fin 2)} := by
  apply le_antisymm
  · rw [ex2MaxIdeal_def, Ideal.span_le]
    intro g hg
    change g ∈ ex3Ideal.colon {MvPolynomial.X (0 : Fin 2)}
    rw [Submodule.mem_colon_singleton, smul_eq_mul, ex3Ideal_def]
    rcases hg with rfl | rfl
    · rw [← pow_two]; exact Ideal.subset_span (by simp)
    · rw [mul_comm]; exact Ideal.subset_span (by simp)
  · intro f hf
    rw [Submodule.mem_colon_singleton, smul_eq_mul] at hf
    have hcoeff := coeff_eq_zero_of_mem_ex3Ideal hf (d := Finsupp.single 0 1) (Or.inr (by simp))
    have h0 : f.coeff (0 : Fin 2 →₀ ℕ) = 0 := by
      have h1 := coeff_mul_monomial_one_add f 0 (Finsupp.single (0 : Fin 2) 1)
      rw [zero_add, ← X_eq_monomial_single] at h1
      rw [← h1]
      exact hcoeff
    rw [ex2MaxIdeal_eq_ker_eval, RingHom.mem_ker]
    simpa [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq] using h0

/-- $\mathfrak{m} = (x_0, x_1)$ is an associated prime of $\mathbb{Q}[x_0, x_1] / I_3$. -/
theorem ex3MaxIdeal_mem_associatedPrimes :
    ex2MaxIdeal ∈ associatedPrimes (MvPolynomial (Fin 2) ℚ)
      (MvPolynomial (Fin 2) ℚ ⧸ ex3Ideal) :=
  mem_associatedPrimes_of_colon_eq ex2MaxIdeal_isMaximal.isPrime ex3MaxIdeal_eq_colon

/-- Strict inclusion $P_3 = (x_0) \subsetneq (x_0, x_1) = \mathfrak{m}$. -/
theorem ex3Prime_lt_maxIdeal : ex3Prime < ex2MaxIdeal := by
  refine lt_of_le_of_ne ?_ ?_
  · rw [ex3Prime_def, ex2MaxIdeal_def, Ideal.span_singleton_le_iff_mem]
    exact Ideal.subset_span (by simp)
  · intro heq
    have hx1 : MvPolynomial.X (1 : Fin 2) ∈ ex3Prime := by
      rw [heq, ex2MaxIdeal_def]
      exact Ideal.subset_span (by simp)
    have hc := mem_ex3Prime_iff.mp hx1 (Finsupp.single 1 1) (by simp)
    rw [X_eq_monomial_single, MvPolynomial.coeff_monomial] at hc
    simp at hc

/-- The embedded prime $\mathfrak{m}$ belongs to
$X_{P_3} = \mathrm{strictlyLargerAssPrimes}\ I_3\ P_3$. -/
theorem ex3MaxIdeal_mem_strictlyLargerAssPrimes :
    ex2MaxIdeal ∈ strictlyLargerAssPrimes ex3Ideal ex3Prime :=
  mem_strictlyLargerAssPrimes_iff.mpr ⟨ex3MaxIdeal_mem_associatedPrimes, ex3Prime_lt_maxIdeal⟩

/-- The set $X_{P_3}$ of strictly larger associated primes is nonempty. -/
theorem ex3_strictlyLargerAssPrimes_nonempty :
    (strictlyLargerAssPrimes ex3Ideal ex3Prime).Nonempty :=
  ⟨ex2MaxIdeal, ex3MaxIdeal_mem_strictlyLargerAssPrimes⟩

/-- The product $Q = \prod_{P_1 \in X_{P_3}} P_1$ is a proper ideal ($Q \neq \top$). -/
theorem ex3_productLargerAssPrimes_ne_top :
    productLargerAssPrimes ex3Ideal ex3Prime ≠ ⊤ := by
  classical
  have hfin := strictlyLargerAssPrimes_finite ex3Ideal ex3Prime
  have hmem : ex2MaxIdeal ∈ hfin.toFinset :=
    hfin.mem_toFinset.mpr ex3MaxIdeal_mem_strictlyLargerAssPrimes
  have hle : productLargerAssPrimes ex3Ideal ex3Prime ≤ ex2MaxIdeal := by
    rw [productLargerAssPrimes_eq_finset_prod hfin,
      ← Finset.mul_prod_erase hfin.toFinset id hmem]
    exact Ideal.mul_le_left
  intro htop
  rw [htop, top_le_iff] at hle
  exact ex2MaxIdeal_isMaximal.ne_top hle

/-- Exact value: $v_{(x_0)}((x_0^2, x_0 x_1)) = 1$. -/
theorem ex3_vInvariant :
    vInvariant (MvPolynomial.homogeneousSubmodule (Fin 2) ℚ) ex3Ideal ex3Prime = 1 := by
  apply le_antisymm
  · refine vInvariant_le (u := 1) (f := MvPolynomial.X (1 : Fin 2)) ?_ ex3Prime_eq_colon
    rw [MvPolynomial.mem_homogeneousSubmodule]
    exact MvPolynomial.isHomogeneous_X ℚ (1 : Fin 2)
  · refine le_vInvariant ex3Ideal_isHomogeneous ex3Prime_mem_associatedPrimes
      fun u hu f hf hcol ↦ ?_
    have hu0 : u = 0 := by omega
    subst hu0
    have hf_const : f = MvPolynomial.C (f.coeff 0) := by
      ext d
      rw [MvPolynomial.coeff_C]
      split_ifs with hd
      · rw [← hd]
      · by_contra hne
        have hmem := (MvPolynomial.mem_homogeneousSubmodule 0 f).mp hf
        have hdeg : d.degree = 0 := by
          rw [Finsupp.degree_eq_weight_one]
          exact hmem hne
        rw [fin2_degree_eq] at hdeg
        apply hd
        exact Finsupp.ext fun i ↦ by fin_cases i <;> simp <;> omega
    have hx0_mem : MvPolynomial.X (0 : Fin 2) ∈ ex3Ideal.colon {f} := by
      rw [← hcol, ex3Prime_def]
      exact Ideal.subset_span (Set.mem_singleton _)
    rw [Submodule.mem_colon_singleton, smul_eq_mul] at hx0_mem
    have hcoeff := coeff_eq_zero_of_mem_ex3Ideal hx0_mem
      (d := Finsupp.single 0 1) (Or.inr (by simp))
    have hc0 : f.coeff 0 = 0 := by
      have hmul : MvPolynomial.X (0 : Fin 2) * f =
          MvPolynomial.monomial (Finsupp.single 0 1) (f.coeff 0) := by
        conv_lhs => rw [hf_const, X_eq_monomial_single, MvPolynomial.C_apply,
          MvPolynomial.monomial_mul_monomial, add_zero, one_mul]
      rw [hmul, MvPolynomial.coeff_monomial] at hcoeff
      simpa using hcoeff
    have hf0 : f = 0 := by rw [hf_const, hc0, map_zero]
    rw [hf0] at hcol
    have htop : ex3Ideal.colon {(0 : MvPolynomial (Fin 2) ℚ)} = ⊤ := by
      ext r; simp [Submodule.mem_colon_singleton]
    exact ex3Prime_isPrime.ne_top (hcol.trans htop)

/-- Direct instantiation of `lemma_main2` on the embedded-prime witness
$(I_3, P_3) = ((x_0^2, x_0 x_1), (x_0))$ where $X_{P_3} \neq \emptyset$ and $Q \neq \top$. -/
theorem ex3_lemma_main2 :
    vInvariant (MvPolynomial.homogeneousSubmodule (Fin 2) ℚ) ex3Ideal ex3Prime =
      sInf { w : ℕ | ∃ g ∈ MvPolynomial.homogeneousSubmodule (Fin 2) ℚ w,
        g ∈ ex3Ideal.colon (ex3Prime : Set (MvPolynomial (Fin 2) ℚ)) ∧
        g ∉ colonAddSaturation ex3Ideal ex3Prime (productLargerAssPrimes ex3Ideal ex3Prime) } :=
  lemma_main2 ex3Ideal_isHomogeneous ex3Prime_mem_associatedPrimes

end Example3

end Papers.arxiv_2401_00022
