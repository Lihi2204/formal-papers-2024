module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. R. Mane, "Solutions for $k$-generalized
   Fibonacci numbers using Fuss-Catalan numbers", arXiv:2410.07922 (v4),
   https://arxiv.org/abs/2410.07922v4. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Diophantine.KBonacci.DominantRoot
public import Mathlib.Algebra.LinearRecurrence
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Data.Nat.Fib.Basic

/-!
# Core Definitions for $k$-Generalized Fibonacci Numbers and Fuss-Catalan Root Series

Foundational definitions and unfolding lemmas for S. R. Mane, *Solutions for $k$-generalized
Fibonacci numbers using Fuss-Catalan numbers* (`arXiv:2410.07922v4`), Sections 1–2, under
standard Lean axioms: `fibRecurrence`, `fibSeq`, `fibSeqInt`, `bernoulliRunRecurrence`, `auxPoly`,
`trinomialPoly`, `fussCatalanCoeff`, `fussCatalanNum`, `wolframEpsilon`, `principalRoot`,
`secondaryRoot`, and `fibRoot`.
-/

public section

namespace Papers.arxiv_2410_07922

open Finset Polynomial PaperLib

/-! ### 1. The $k$-generalized Fibonacci recurrence and sequences -/

/-- The $k$-generalized Fibonacci linear recurrence $F_k(n) = \sum_{i=0}^{k-1} F_k(n-k+i)$. -/
public abbrev fibRecurrence (k : ℕ) (R : Type*) [CommSemiring R] : LinearRecurrence R :=
  LinearRecurrence.kBonacciRec R k

/-- Definitional unfolding of `fibRecurrence`. -/
theorem fibRecurrence_def (k : ℕ) (R : Type*) [CommSemiring R] :
    fibRecurrence k R = ⟨k, fun _ ↦ 1⟩ := LinearRecurrence.kBonacciRec_def R k

/-- The order of `fibRecurrence k R` is `k`. -/
theorem fibRecurrence_order (k : ℕ) (R : Type*) [CommSemiring R] :
    (fibRecurrence k R).order = k := LinearRecurrence.kBonacciRec_order R k

/-- Every coefficient of `fibRecurrence k R` is `1`. -/
theorem fibRecurrence_coeffs (k : ℕ) (R : Type*) [CommSemiring R]
    (i : Fin (fibRecurrence k R).order) :
    (fibRecurrence k R).coeffs i = 1 := LinearRecurrence.kBonacciRec_coeffs R k i

/-- Characterization of solutions to `fibRecurrence k R`. -/
theorem isSolution_fibRecurrence_iff (k : ℕ) {R : Type*} [CommSemiring R] (u : ℕ → R) :
    (fibRecurrence k R).IsSolution u ↔ ∀ n, u (n + k) = ∑ i : Fin k, u (n + i) :=
  LinearRecurrence.isSolution_kBonacciRec_iff u

/-- The standard $k$-generalized Fibonacci sequence $F_k : \mathbb{N} \to R$ (`Nat.kBonacci k`). -/
public abbrev fibSeq (k : ℕ) (R : Type*) [CommSemiring R] (n : ℕ) : R := Nat.kBonacci k n

/-- Unfolding formula for `fibSeq k R` when `0 < k`. -/
theorem fibSeq_def {k : ℕ} (hk : 0 < k) (R : Type*) [CommSemiring R] :
    fibSeq k R = (fibRecurrence k R).mkSol
      (Pi.single (Fin.cast (fibRecurrence_order k R).symm ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩)
        1) := by
  refine (fibRecurrence k R).eq_mk_of_is_sol_of_eq_init'
    (LinearRecurrence.kBonacci_isSolution_kBonacciRec R hk) fun i ↦ ?_
  have hi_lt : (i : ℕ) < k := lt_of_lt_of_eq i.isLt (fibRecurrence_order k R)
  rcases lt_or_eq_of_le (Nat.le_pred_of_lt hi_lt) with hlt | heq
  · have hne :
        i ≠ Fin.cast (fibRecurrence_order k R).symm ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ :=
      Fin.ne_of_val_ne (Nat.ne_of_lt hlt)
    simp only [fibSeq, Nat.kBonacci_eq_zero_of_lt hlt, Nat.cast_zero, Pi.single_apply]
    exact (ite_eq_right_iff.mpr fun h ↦ absurd h hne).symm
  · have hi : i = Fin.cast (fibRecurrence_order k R).symm ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ :=
      Fin.ext heq
    subst hi; simp [fibSeq, Nat.kBonacci_sub_one hk]

/-- For `0 < k`, `fibSeq k R` is a solution of `fibRecurrence k R`. -/
theorem isSolution_fibSeq {k : ℕ} (hk : 0 < k) (R : Type*) [CommSemiring R] :
    (fibRecurrence k R).IsSolution (fibSeq k R) :=
  LinearRecurrence.kBonacci_isSolution_kBonacciRec R hk

/-- The recurrence step $F_k(n + k) = \sum_{i=0}^{k-1} F_k(n + i)$ for `0 < k`. -/
theorem fibSeq_add_order {k : ℕ} (hk : 0 < k) (R : Type*) [CommSemiring R] (n : ℕ) :
    fibSeq k R (n + k) = ∑ i : Fin k, fibSeq k R (n + i) :=
  (isSolution_fibRecurrence_iff k (fibSeq k R)).mp (isSolution_fibSeq hk R) n

/-- Initial zeros $F_k(n) = 0$ for $n < k - 1$. -/
@[simp]
theorem fibSeq_eq_zero_of_lt {k n : ℕ} (R : Type*) [CommSemiring R] (hn : n < k - 1) :
    fibSeq k R n = 0 := by simp [fibSeq, Nat.kBonacci_eq_zero_of_lt hn]

/-- Initial unit value $F_k(k - 1) = 1$ for `0 < k`. -/
@[simp]
theorem fibSeq_sub_one {k : ℕ} (hk : 0 < k) (R : Type*) [CommSemiring R] :
    fibSeq k R (k - 1) = 1 := by simp [fibSeq, Nat.kBonacci_sub_one hk]

/-- For $k = 2$, `fibSeq 2 ℕ` coincides with Mathlib's `Nat.fib`. -/
theorem fibSeq_two_eq_fib (n : ℕ) : fibSeq 2 ℕ n = Nat.fib n := Nat.kBonacci_two_eq_fib n

/-- Two-sided $k$-generalized Fibonacci sequence $F_k : \mathbb{Z} \to R$ extending `fibSeq k R`
to negative integer indices via backward recurrence (totalized to `0` when `k = 0`). -/
noncomputable def fibSeqInt (k : ℕ) (R : Type*) [CommRing R] (n : ℤ) : R :=
  if hk : 0 < k then
    if hn : 0 ≤ n then fibSeq k R n.toNat
    else
      have _ : (-(n + (k : ℤ))).toNat < (-n).toNat := by omega
      fibSeqInt k R (n + (k : ℤ)) -
        ∑ i ∈ (Finset.Ico 1 k).attach,
          have _ : (-(n + (i.1 : ℤ))).toNat < (-n).toNat := by
            have := (Finset.mem_Ico.mp i.2).1; omega
          fibSeqInt k R (n + (i.1 : ℤ))
  else 0
termination_by (-n).toNat

/-- On nonnegative integers `n : ℕ`, `fibSeqInt k R n` agrees with `fibSeq k R n`. -/
@[simp, grind =]
theorem fibSeqInt_natCast (k : ℕ) (R : Type*) [CommRing R] (n : ℕ) :
    fibSeqInt k R n = fibSeq k R n := by
  rw [fibSeqInt]
  split_ifs with hk hn
  · simp
  · omega
  · have hk0 : k = 0 := Nat.eq_zero_of_not_pos hk
    simp [fibSeq, hk0, Nat.kBonacci_zero_left]

/-- Backward recurrence unfolding for `fibSeqInt k R` at negative integers when `0 < k`. -/
theorem fibSeqInt_of_not_nonneg {k : ℕ} (hk : 0 < k) (R : Type*) [CommRing R] {n : ℤ}
    (hn : ¬ 0 ≤ n) :
    fibSeqInt k R n =
      fibSeqInt k R (n + k) - ∑ i ∈ Finset.Ico 1 k, fibSeqInt k R (n + (i : ℤ)) := by
  rw [fibSeqInt]; simp only [hk, ↓reduceDIte, hn]
  exact congrArg (fibSeqInt k R (n + k) - ·)
    (Finset.sum_attach (Finset.Ico 1 k) fun i ↦ fibSeqInt k R (n + (i : ℤ)))
/-! ### 2. Bernoulli success-run recurrence and characteristic polynomials -/
/-- Linear recurrence for success-run waiting times in Bernoulli trials with parameter `p`. -/
@[expose] noncomputable def bernoulliRunRecurrence (k : ℕ) (p : ℝ) : LinearRecurrence ℝ where
  order := k
  coeffs := fun i ↦ p ^ (k - 1 - (i : ℕ)) * (1 - p)

/-- Definitional unfolding of `bernoulliRunRecurrence`. -/
theorem bernoulliRunRecurrence_def (k : ℕ) (p : ℝ) :
    bernoulliRunRecurrence k p = ⟨k, fun i : Fin k ↦ p ^ (k - 1 - (i : ℕ)) * (1 - p)⟩ := rfl

/-- The characteristic polynomial $A_k(x) = x^k - \sum_{j=0}^{k-1} x^j$ of `fibRecurrence k R`. -/
@[expose] noncomputable def auxPoly (k : ℕ) (R : Type*) [CommRing R] : R[X] :=
  (fibRecurrence k R).charPoly

/-- Comparison of `auxPoly k R` with `Polynomial.kBonacciPoly k`. -/
theorem auxPoly_eq_map_kBonacciPoly (k : ℕ) (R : Type*) [CommRing R] :
    auxPoly k R = (Polynomial.kBonacciPoly k).map (Int.castRingHom R) :=
  LinearRecurrence.charPoly_kBonacciRec R k

/-- Explicit polynomial expression for `auxPoly k R`. -/
theorem auxPoly_def (k : ℕ) (R : Type*) [CommRing R] :
    auxPoly k R = Polynomial.monomial k 1 - ∑ i : Fin k, Polynomial.monomial (i : ℕ) 1 := by
  rw [auxPoly_eq_map_kBonacciPoly, Polynomial.kBonacciPoly_def]
  simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
    ← C_mul_X_pow_eq_monomial, map_one, one_mul]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ (X : R[X]) ^ j) k]

/-- The companion trinomial $B_k(x) = x^{k+1} - 2x^k + 1 = (x - 1) A_k(x)$. -/
@[expose] noncomputable def trinomialPoly (k : ℕ) (R : Type*) [CommRing R] : R[X] :=
  X ^ (k + 1) - 2 * X ^ k + 1

/-- Explicit polynomial expression for `trinomialPoly k R`. -/
theorem trinomialPoly_def (k : ℕ) (R : Type*) [CommRing R] :
    trinomialPoly k R = X ^ (k + 1) - 2 * X ^ k + 1 := rfl

/-! ### 3. Fuss-Catalan numbers and root power series -/
/-- The Fuss-Catalan sequence $b_n = \frac{\Gamma(n - 1 + n/k)}{n! \, \Gamma(n/k)}$ (eq. (2.4)). -/
@[expose] noncomputable def fussCatalanCoeff (n k : ℕ) : ℝ :=
  Real.Gamma ((n : ℝ) - 1 + (n : ℝ) / (k : ℝ)) /
    ((Nat.factorial n : ℝ) * Real.Gamma ((n : ℝ) / (k : ℝ)))

/-- Unfolding lemma for `fussCatalanCoeff`. -/
theorem fussCatalanCoeff_def (n k : ℕ) :
    fussCatalanCoeff n k =
      Real.Gamma ((n : ℝ) - 1 + (n : ℝ) / (k : ℝ)) /
        ((Nat.factorial n : ℝ) * Real.Gamma ((n : ℝ) / (k : ℝ))) := rfl

/-- Two-parameter Fuss-Catalan numbers $A_m(\nu, r)$ (eq. (2.5)). -/
@[expose] noncomputable def fussCatalanNum (m : ℕ) (ν r : ℝ) : ℝ :=
  (r / Real.Gamma ((m : ℝ) + 1)) *
    (Real.Gamma ((m : ℝ) * ν + r) / Real.Gamma ((m : ℝ) * (ν - 1) + r + 1))

/-- Unfolding lemma for `fussCatalanNum`. -/
theorem fussCatalanNum_def (m : ℕ) (ν r : ℝ) :
    fussCatalanNum m ν r =
      (r / Real.Gamma ((m : ℝ) + 1)) *
        (Real.Gamma ((m : ℝ) * ν + r) / Real.Gamma ((m : ℝ) * (ν - 1) + r + 1)) := rfl
/-- Wolfram's series $\varepsilon_k$ (eq. (2.9)). -/
@[expose] noncomputable def wolframEpsilon (k : ℕ) : ℝ :=
  ∑' m : ℕ,
    (Nat.choose ((k + 1) * (m + 1) - 2) m : ℝ) /
      (((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ ((k + 1) * (m + 1)))

/-- Unfolding lemma for `wolframEpsilon`. -/
theorem wolframEpsilon_def (k : ℕ) :
    wolframEpsilon k =
      ∑' m : ℕ,
        (Nat.choose ((k + 1) * (m + 1) - 2) m : ℝ) /
          (((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ ((k + 1) * (m + 1))) := rfl
/-- Fuss-Catalan series for the principal root $\zeta_0$ of $A_k(x)$ (eq. (2.7)). -/
@[expose] noncomputable def principalRoot (k : ℕ) : ℝ :=
  2 - 2 * (k : ℝ) * ∑' m : ℕ, fussCatalanCoeff ((m + 1) * k) k / (2 : ℝ) ^ ((m + 1) * (k + 1))

/-- Unfolding lemma for `principalRoot`. -/
theorem principalRoot_def (k : ℕ) :
    principalRoot k =
      2 - 2 * (k : ℝ) *
        ∑' m : ℕ, fussCatalanCoeff ((m + 1) * k) k / (2 : ℝ) ^ ((m + 1) * (k + 1)) := rfl

/-- Fuss-Catalan series for the $j$-th secondary root $\zeta_j$ ($1 \le j \le k-1$)
(eq. (2.8)). -/
@[expose] noncomputable def secondaryRoot (k j : ℕ) : ℂ :=
  2 * ∑' n : ℕ,
    (fussCatalanCoeff (n + 1) k : ℂ) *
      (Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (k : ℂ)) /
        (2 : ℂ) ^ (((k : ℂ) + 1) / (k : ℂ))) ^ (n + 1)

/-- Unfolding lemma for `secondaryRoot`. -/
theorem secondaryRoot_def (k j : ℕ) :
    secondaryRoot k j =
      2 * ∑' n : ℕ,
        (fussCatalanCoeff (n + 1) k : ℂ) *
          (Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (k : ℂ)) /
            (2 : ℂ) ^ (((k : ℂ) + 1) / (k : ℂ))) ^ (n + 1) := rfl

/-- Unified enumeration of all $k$ roots $\zeta_0, \dots, \zeta_{k-1} \in \mathbb{C}$ of $A_k$. -/
noncomputable def fibRoot (k : ℕ) (j : Fin k) : ℂ :=
  if (j : ℕ) = 0 then (principalRoot k : ℂ) else secondaryRoot k j

/-- Evaluation of `fibRoot k` at index `0` returns `principalRoot k`. -/
@[simp, grind =]
theorem fibRoot_zero {k : ℕ} (hk : 0 < k) : fibRoot k ⟨0, hk⟩ = (principalRoot k : ℂ) := by
  simp [fibRoot]

/-- Evaluation of `fibRoot k` at a positive index `0 < (j : ℕ)` returns `secondaryRoot k j`. -/
@[simp, grind =]
theorem fibRoot_of_pos {k : ℕ} {j : Fin k} (hj : 0 < (j : ℕ)) : fibRoot k j =
    secondaryRoot k j := by
  simp [fibRoot, Nat.ne_of_gt hj]

end Papers.arxiv_2410_07922
