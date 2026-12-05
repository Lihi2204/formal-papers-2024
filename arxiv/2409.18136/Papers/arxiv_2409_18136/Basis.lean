module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ognyan Kounchev, Hermann Render, and Tsvetomir Tsachev, "Inequalities for exponential polynomials
with applications to moment sequences", arXiv:2409.18136 (arXiv:2409.18136v1),
https://arxiv.org/abs/2409.18136v1 (DOI: https://doi.org/10.4310/arkiv.2026.v64.n2.a5).
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Algebra.Order.Antidiag.Finsupp
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2409_18136.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Taylor Coefficients, Cauchy Basis, and Monomial-Exponential Basis of $E_{\Lambda_n}$

Explicit Taylor coefficient formula for the fundamental function $\Phi_{\Lambda_n}$,
characterization of $\Phi_{\Lambda_n}^{(n+1)} \equiv 0 \iff \Lambda_n = 0$, the Cauchy basis
$b_k(x) = k! \Phi_{\Lambda_n}^{(n-k)}(x)$ of $E_{\Lambda_n}$, entire real-analyticity of all
elements of $E_{\Lambda_n}$, and the monomial-exponential basis $x^s e^{\lambda_j x}$
($0 \le s < m_j$) together with its pairwise-distinct specialization $e^{\lambda_j x}$.

## Main declarations

- `Papers.arxiv_2409_18136.iteratedDeriv_fundamentalFun_zero_taylor`:
  explicit Taylor coefficient formula `\eqref{eqTaylorcoeffphi}` at $0$.
- `Papers.arxiv_2409_18136.iteratedDeriv_succ_fundamentalFun_eq_zero_iff`:
  $\Phi_{\Lambda_n}^{(n+1)} \equiv 0 \iff \Lambda_n = 0$.
- `Papers.arxiv_2409_18136.basisFun`, `Papers.arxiv_2409_18136.expPolyBasis`,
  `Papers.arxiv_2409_18136.finrank_expPolySpace`,
  `Papers.arxiv_2409_18136.analyticOnNhd_of_mem_expPolySpace`:
  the Cauchy basis $b_k(x) = k! \Phi_{\Lambda_n}^{(n-k)}(x)$, dimension $n + 1$, and entire
  real-analyticity of $E_{\Lambda_n}$.
- `Papers.arxiv_2409_18136.freqMult`, `Papers.arxiv_2409_18136.monomExpFun`,
  `Papers.arxiv_2409_18136.monomExpFun_mem_expPolySpace_iff`,
  `Papers.arxiv_2409_18136.monomExpBasis`,
  `Papers.arxiv_2409_18136.expBasisOfInjective`,
  `Papers.arxiv_2409_18136.mem_expPolySpace_iff_mem_span_exp`:
  the monomial-exponential basis $x^s e^{\lambda x}$ ($0 \le s < m_\lambda$) and pairwise-distinct
  exponential span characterization (`main.tex` lines 164–170, 784–798).

## Source correspondence

- `main.tex` (`arXiv:2409.18136v1`):
  - Section 1: monomial-exponential and pure-exponential bases (lines 164–170), Cauchy basis $b_k$
    (lines 202–213).
  - Section 4: monomial-exponential expansion (lines 784–798) and `\eqref{eqTaylorcoeffphi}`
    (`iteratedDeriv_fundamentalFun_zero_taylor`, lines 888–893).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2409_18136

open scoped BigOperators

private theorem contDiff_iteratedDeriv {f : ℝ → ℂ} (hf : ContDiff ℝ ⊤ f) (k : ℕ) :
    ContDiff ℝ ⊤ (iteratedDeriv k f) := by
  induction k with
  | zero => simpa using hf
  | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv'

private theorem hasDerivAt_ofReal (u : ℝ) : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 u :=
  Complex.ofRealCLM.hasDerivAt (x := u)

private theorem iteratedDeriv_comp_iteratedDeriv (f : ℝ → ℂ) (j k : ℕ) :
    iteratedDeriv j (iteratedDeriv k f) = iteratedDeriv (j + k) f := by
  induction j with
  | zero => simp
  | succ j ih => rw [iteratedDeriv_succ, ih, Nat.succ_add, ← iteratedDeriv_succ]

/-! ### Taylor coefficients and non-degeneracy of `fundamentalFun` -/

section Taylor

/-- Explicit Taylor coefficient formula `\eqref{eqTaylorcoeffphi}`:
for $m \in \mathbb{N}$, $\Phi_{\Lambda_n}^{(n+m)}(0) = \sum_{s_0 + \dots + s_n = m}
\prod_{j=0}^n \lambda_j^{s_j}$. -/
theorem iteratedDeriv_fundamentalFun_zero_taylor :
    ∀ {n : ℕ} (Λ : Fin (n + 1) → ℂ) (m : ℕ),
      iteratedDeriv (n + m) (fundamentalFun Λ) 0 =
        ∑ s ∈ (Finset.univ : Finset (Fin (n + 1))).finsuppAntidiag m, ∏ j, Λ j ^ s j
  | 0, Λ, m => by
    have hder : iteratedDeriv m (fundamentalFun Λ) =
        fun x : ℝ ↦ Λ 0 ^ m * Complex.exp (Λ 0 * (x : ℂ)) := by
      induction m with
      | zero => ext x; simp
      | succ m ih =>
        ext x
        rw [iteratedDeriv_succ, ih]
        have hlin : HasDerivAt (fun t : ℝ ↦ Λ 0 * (t : ℂ)) (Λ 0) x := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (Λ 0)
        have hd := (hlin.cexp).const_mul (Λ 0 ^ m)
        rw [hd.deriv]
        simp only [pow_succ]
        ring
    rw [zero_add, hder]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    have hcard : (Finset.univ : Finset (Fin 1)).finsuppAntidiag m =
        {Finsupp.single (0 : Fin 1) m} := by
      ext s
      simp only [Finset.mem_finsuppAntidiag, Finset.mem_singleton, Finsupp.ext_iff,
        Fin.forall_fin_one]
      constructor
      · intro ⟨hsum, _⟩
        simpa using hsum
      · intro hs
        refine ⟨?_, fun _ _ ↦ Finset.mem_univ _⟩
        rw [Fin.sum_univ_one]
        simpa using hs
    rw [hcard, Finset.sum_singleton, Fin.prod_univ_one]
    simp
  | n + 1, Λ, 0 => by
    rw [add_zero, iteratedDeriv_fundamentalFun_zero_self]
    have hcard : (Finset.univ : Finset (Fin (n + 2))).finsuppAntidiag 0 = {0} := by
      ext s
      simp only [Finset.mem_finsuppAntidiag, Finset.mem_singleton, Finsupp.ext_iff,
        Finsupp.coe_zero, Pi.zero_apply]
      constructor
      · intro ⟨hsum, _⟩ j
        exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ j)).trans hsum.le)
      · rintro h
        exact ⟨by simp [funext h], by intro i hi; simp [h i] at hi⟩
    rw [hcard, Finset.sum_singleton]
    simp
  | n + 1, Λ, m + 1 => by
    have hstep : deriv (fundamentalFun Λ) =
        fun x ↦ Λ (Fin.last (n + 1)) • fundamentalFun Λ x + fundamentalFun (Fin.init Λ) x := by
      ext x
      have h := congrFun (expDiffStep_fundamentalFun Λ) x
      rw [expDiffStep_def] at h
      simp only [smul_eq_mul]
      linear_combination h
    have hc1 := contDiff_fundamentalFun Λ
    have hc2 := contDiff_fundamentalFun (Fin.init Λ)
    have hrec : iteratedDeriv (n + 1 + (m + 1)) (fundamentalFun Λ) 0 =
        Λ (Fin.last (n + 1)) * iteratedDeriv (n + 1 + m) (fundamentalFun Λ) 0 +
          iteratedDeriv (n + (m + 1)) (fundamentalFun (Fin.init Λ)) 0 := by
      rw [show n + 1 + (m + 1) = (n + m + 1) + 1 by omega, iteratedDeriv_succ', hstep,
        iteratedDeriv_fun_add ((hc1.const_smul (Λ (Fin.last (n + 1)))).contDiffAt.of_le le_top)
          (hc2.contDiffAt.of_le le_top),
        iteratedDeriv_fun_const_smul_field]
      simp only [smul_eq_mul, show n + m + 1 = n + 1 + m by omega]
      rw [show n + 1 + m = n + (m + 1) by omega]
    rw [hrec, iteratedDeriv_fundamentalFun_zero_taylor Λ m,
      iteratedDeriv_fundamentalFun_zero_taylor (Fin.init Λ) (m + 1)]
    let S := (Finset.univ : Finset (Fin (n + 2))).finsuppAntidiag (m + 1)
    let S0 := S.filter fun s ↦ s (Fin.last (n + 1)) = 0
    let S1 := S.filter fun s ↦ s (Fin.last (n + 1)) ≠ 0
    have hsplit : ∑ s ∈ S, ∏ j, Λ j ^ s j =
        (∑ s ∈ S1, ∏ j, Λ j ^ s j) + ∑ s ∈ S0, ∏ j, Λ j ^ s j := by
      have := Finset.sum_filter_add_sum_filter_not S (fun s ↦ s (Fin.last (n + 1)) = 0)
        (fun s ↦ ∏ j, Λ j ^ s j)
      rw [add_comm] at this
      exact this.symm
    rw [hsplit]
    have hsymm : ∀ {d : ℕ} (f : Fin d → ℕ) (j : Fin d),
        (Finsupp.equivFunOnFinite.symm f) j = f j :=
      fun f j ↦ congrFun (Finsupp.equivFunOnFinite.apply_symm_apply f) j
    congr 1
    · rw [Finset.mul_sum]
      refine Finset.sum_bij
        (fun s _ ↦ s + Finsupp.single (Fin.last (n + 1)) 1)
        (fun s hs ↦ ?_) (fun s₁ _ s₂ _ h ↦ ?_) (fun t ht ↦ ?_) (fun s _ ↦ ?_)
      · simp only [Finset.mem_finsuppAntidiag] at hs
        simp only [S1, S, Finset.mem_filter, Finset.mem_finsuppAntidiag]
        refine ⟨⟨?_, fun _ _ ↦ Finset.mem_univ _⟩, ?_⟩
        · have hsum_s : (∑ x : Fin (n + 2),
              ((s + Finsupp.single (Fin.last (n + 1)) 1 : Fin (n + 2) →₀ ℕ) x)) =
              (∑ x : Fin (n + 2), s x) +
                ∑ x : Fin (n + 2), (Finsupp.single (Fin.last (n + 1)) 1 : Fin (n + 2) →₀ ℕ) x :=
            Finset.sum_add_distrib
          have hs1 : (∑ x : Fin (n + 2), s x) = m := hs.1
          change (∑ x : Fin (n + 2),
              ((s + Finsupp.single (Fin.last (n + 1)) 1 : Fin (n + 2) →₀ ℕ) x)) = m + 1
          rw [hsum_s, hs1]
          simp
        · simp
      · exact add_right_cancel h
      · simp only [S1, S, Finset.mem_filter, Finset.mem_finsuppAntidiag] at ht
        let s : Fin (n + 2) →₀ ℕ :=
          Finsupp.equivFunOnFinite.symm fun j ↦
            if j = Fin.last (n + 1) then t (Fin.last (n + 1)) - 1 else t j
        have hs_eq : s + Finsupp.single (Fin.last (n + 1)) 1 = t := by
          ext j
          rw [Finsupp.coe_add, Pi.add_apply, hsymm]
          by_cases hj : j = Fin.last (n + 1)
          · subst hj
            have hpos : 1 ≤ t (Fin.last (n + 1)) := Nat.pos_of_ne_zero ht.2
            simp only [↓reduceIte, Finsupp.single_eq_same]
            omega
          · simp [hj]
        refine ⟨s, ?_, hs_eq⟩
        simp only [Finset.mem_finsuppAntidiag]
        refine ⟨?_, fun _ _ ↦ Finset.mem_univ _⟩
        have hsum_t : (∑ x : Fin (n + 2), t x) = m + 1 := ht.1.1
        have hsum_s : (∑ x : Fin (n + 2), s x) + 1 = ∑ x : Fin (n + 2), t x := by
          calc
            (∑ x, s x) + 1 = ∑ x, (s x + Finsupp.single (Fin.last (n + 1)) 1 x) := by
              rw [Finset.sum_add_distrib]; simp
            _ = ∑ x, t x :=
              Finset.sum_congr rfl fun x _ ↦ congrArg (fun f : Fin (n + 2) →₀ ℕ ↦ f x) hs_eq
        change (∑ x : Fin (n + 2), s x) = m
        omega
      · nth_rw 1 [Fin.prod_univ_castSucc]
        nth_rw 2 [Fin.prod_univ_castSucc]
        have hrest : ∏ i : Fin (n + 1), Λ i.castSucc ^
            ((s + Finsupp.single (Fin.last (n + 1)) 1 : Fin (n + 2) →₀ ℕ) i.castSucc) =
            ∏ i : Fin (n + 1), Λ i.castSucc ^ s i.castSucc := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          simp [(Fin.castSucc_lt_last i).ne]
        rw [hrest]
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same, pow_add, pow_one]
        ring
    · refine Finset.sum_bij
        (fun s _ ↦ Finsupp.equivFunOnFinite.symm
          (Fin.snoc (fun i : Fin (n + 1) ↦ s i) 0))
        (fun s hs ↦ ?_) (fun s₁ _ s₂ _ h ↦ ?_) (fun t ht ↦ ?_) (fun s _ ↦ ?_)
      · simp only [Finset.mem_finsuppAntidiag] at hs
        simp only [S0, S, Finset.mem_filter, Finset.mem_finsuppAntidiag]
        refine ⟨⟨?_, fun _ _ ↦ Finset.mem_univ _⟩, ?_⟩
        · have hsum_snoc : (∑ j : Fin (n + 2),
              (Finsupp.equivFunOnFinite.symm (Fin.snoc (fun i : Fin (n + 1) ↦ s i) 0)) j) =
              ∑ j : Fin (n + 2), Fin.snoc (fun i : Fin (n + 1) ↦ s i) 0 j :=
            Finset.sum_congr rfl fun j _ ↦ hsymm _ j
          change (∑ j : Fin (n + 2),
              (Finsupp.equivFunOnFinite.symm (Fin.snoc (fun i : Fin (n + 1) ↦ s i) 0)) j) = m + 1
          rw [hsum_snoc, Fin.sum_univ_castSucc]
          simp only [Fin.snoc_castSucc, Fin.snoc_last, add_zero]
          exact hs.1
        · rw [hsymm]
          simp
      · have h1 : (fun i : Fin (n + 1) ↦ s₁ i) = (fun i : Fin (n + 1) ↦ s₂ i) := by
          ext i
          have := congrArg (fun f : Fin (n + 2) →₀ ℕ ↦ f i.castSucc) h
          rw [hsymm, hsymm] at this
          simpa using this
        ext i
        exact congrFun h1 i
      · simp only [S0, S, Finset.mem_filter, Finset.mem_finsuppAntidiag] at ht
        let s : Fin (n + 1) →₀ ℕ :=
          Finsupp.equivFunOnFinite.symm fun i : Fin (n + 1) ↦ t i.castSucc
        refine ⟨s, ?_, ?_⟩
        · simp only [Finset.mem_finsuppAntidiag]
          refine ⟨?_, fun _ _ ↦ Finset.mem_univ _⟩
          have hsum_t : (∑ j : Fin (n + 2), t j) = m + 1 := ht.1.1
          rw [Fin.sum_univ_castSucc, ht.2, add_zero] at hsum_t
          have hsum_s : (∑ i : Fin (n + 1), s i) = ∑ i : Fin (n + 1), t i.castSucc :=
            Finset.sum_congr rfl fun i _ ↦ hsymm _ i
          change (∑ i : Fin (n + 1), s i) = m + 1
          rw [hsum_s]
          exact hsum_t
        · ext j
          rw [hsymm]
          by_cases hj : j = Fin.last (n + 1)
          · subst hj; simp [ht.2]
          · obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr hj
            simp [s, hsymm]
      · have hprod1 : ∏ i : Fin (n + 1), (Fin.init Λ) i ^ s i =
            ∏ i : Fin (n + 1), Λ i.castSucc ^
              ((Finsupp.equivFunOnFinite.symm (Fin.snoc (fun i : Fin (n + 1) ↦ s i) 0))
                i.castSucc) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [hsymm]
          simp [Fin.init]
        rw [hprod1]
        nth_rw 2 [Fin.prod_univ_castSucc]
        rw [hsymm]
        simp

/-- Characterization of trivial exponential exponents: $\Phi_{\Lambda_n}^{(n+1)} \equiv 0$ iff
$\Lambda_n = 0$. -/
theorem iteratedDeriv_succ_fundamentalFun_eq_zero_iff {n : ℕ} (Λ : Fin (n + 1) → ℂ) :
    (∀ x : ℝ, iteratedDeriv (n + 1) (fundamentalFun Λ) x = 0) ↔ Λ = 0 := by
  constructor
  · intro hzero
    have hpoly : ∀ x : ℝ, fundamentalFun Λ x = (x : ℂ) ^ n / (Nat.factorial n : ℂ) := by
      have hexists : ∀ k : ℕ, ∀ f : ℝ → ℂ, ContDiff ℝ ⊤ f →
          (∀ x, iteratedDeriv k f x = 0) →
          ∃ p : Fin k → ℂ, ∀ x : ℝ, f x = ∑ i : Fin k, p i * (x : ℂ) ^ i.val := by
        intro k
        induction k with
        | zero => intro f _ hf; exact ⟨Fin.elim0, fun x ↦ by simpa using hf x⟩
        | succ k ih =>
          intro f hf hdk
          have hd : ∀ x : ℝ, iteratedDeriv k (deriv f) x = 0 := fun x ↦ by
            rw [← iteratedDeriv_succ']; exact hdk x
          obtain ⟨p, hp⟩ := ih (deriv f) hf.deriv' hd
          let g : ℝ → ℂ := fun x ↦
            f 0 + ∑ i : Fin k, p i / ((i.val + 1 : ℕ) : ℂ) * (x : ℂ) ^ (i.val + 1)
          have hdg : ∀ x : ℝ, deriv (f - g) x = 0 := fun x ↦ by
            have hfc := (hf.differentiable (by simp)).differentiableAt (x := x)
            have hgc : DifferentiableAt ℝ g x := by
              refine differentiableAt_const _ |>.add (.fun_sum fun i _ ↦ ?_)
              exact ((hasDerivAt_ofReal x).fun_pow (i.val + 1)).differentiableAt.const_mul _
            rw [deriv_sub hfc hgc]
            have hderg : deriv g x = ∑ i : Fin k, p i * (x : ℂ) ^ i.val := by
              have hsum : HasDerivAt g (∑ i : Fin k, p i * (x : ℂ) ^ i.val) x := by
                have h0 := hasDerivAt_const x (f 0)
                have h1 : HasDerivAt (fun u : ℝ ↦
                    ∑ i : Fin k, p i / ((i.val + 1 : ℕ) : ℂ) * (u : ℂ) ^ (i.val + 1))
                    (∑ i : Fin k, p i * (x : ℂ) ^ i.val) x := by
                  refine HasDerivAt.fun_sum fun i _ ↦ ?_
                  have hpow := ((hasDerivAt_ofReal x).fun_pow (i.val + 1)).const_mul
                    (p i / ((i.val + 1 : ℕ) : ℂ))
                  convert hpow using 1
                  have hne : ((i.val + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
                  simp only [Nat.add_sub_cancel]
                  field_simp [hne]
                exact h1.const_add (f 0)
              exact hsum.deriv
            rw [hp x, hderg, sub_self]
          have hconst := is_const_of_deriv_eq_zero
            (fun x ↦ ((hf.differentiable (by simp)).differentiableAt.sub (by
              refine differentiableAt_const _ |>.add (.fun_sum fun i _ ↦ ?_)
              exact ((hasDerivAt_ofReal x).fun_pow (i.val + 1)).differentiableAt.const_mul _)))
            hdg
          let q : Fin (k + 1) → ℂ := Fin.cases (f 0) fun i ↦ p i / ((i.val + 1 : ℕ) : ℂ)
          refine ⟨q, fun x ↦ ?_⟩
          have hx := hconst x 0
          have hg0 : g 0 = f 0 := by simp [g]
          simp only [Pi.sub_apply, hg0, sub_self] at hx
          have hfx : f x = g x := sub_eq_zero.mp hx
          rw [hfx, Fin.sum_univ_succ]
          simp [g, q]
      obtain ⟨p, hp⟩ := hexists (n + 1) (fundamentalFun Λ) (contDiff_fundamentalFun Λ) hzero
      have hderiv_pow : ∀ m d : ℕ,
          iteratedDeriv m (fun x : ℝ ↦ (x : ℂ) ^ d) 0 =
            if m = d then (Nat.factorial d : ℂ) else 0 := by
        intro m d
        have hcomp : ∀ k : ℕ, iteratedDeriv k (fun x : ℝ ↦ (x : ℂ) ^ d) =
            fun x : ℝ ↦ ((Nat.descFactorial d k : ℕ) : ℂ) * (x : ℂ) ^ (d - k) := by
          intro k
          induction k with
          | zero => ext x; simp
          | succ k ih =>
            ext x
            rw [iteratedDeriv_succ, ih]
            have hd :=
              (((hasDerivAt_ofReal x).fun_pow (d - k)).const_mul ((Nat.descFactorial d k : ℕ) : ℂ))
            rw [hd.deriv, Nat.descFactorial_succ, show d - (k + 1) = d - k - 1 from rfl]
            push_cast
            ring
        rw [hcomp m]
        rcases lt_trichotomy m d with hlt | rfl | hgt
        · have hne : m ≠ d := hlt.ne
          have hpos : 0 < d - m := Nat.sub_pos_of_lt hlt
          simp [hne, zero_pow hpos.ne']
        · simp [Nat.descFactorial_self]
        · have hne : m ≠ d := hgt.ne'
          simp [hne, Nat.descFactorial_of_lt hgt]
      have hp_eq : ∀ i : Fin (n + 1),
          p i = if i.val = n then 1 / (Nat.factorial n : ℂ) else 0 := by
        intro i
        have hf_eq : fundamentalFun Λ = fun x : ℝ ↦ ∑ j : Fin (n + 1), p j * (x : ℂ) ^ j.val :=
          funext hp
        have hid := congrArg (fun f : ℝ → ℂ ↦ iteratedDeriv i.val f 0) hf_eq
        have hsum_id :
            iteratedDeriv i.val (fun x : ℝ ↦ ∑ j : Fin (n + 1), p j * (x : ℂ) ^ j.val) 0 =
              ∑ j : Fin (n + 1), iteratedDeriv i.val (fun x : ℝ ↦ p j * (x : ℂ) ^ j.val) 0 :=
          iteratedDeriv_fun_sum fun j _ ↦
            (contDiff_const.mul (Complex.ofRealCLM.contDiff.pow j.val)).contDiffAt.of_le le_top
        rw [hsum_id] at hid
        have hterm : ∀ j : Fin (n + 1),
            iteratedDeriv i.val (fun x : ℝ ↦ p j * (x : ℂ) ^ j.val) 0 =
              if j = i then (Nat.factorial i.val : ℂ) * p i else 0 := by
          intro j
          rw [iteratedDeriv_const_mul_field, hderiv_pow]
          by_cases hji : j = i
          · subst hji; simp [mul_comm]
          · have hne : i.val ≠ j.val := fun h ↦ hji (Fin.ext h.symm)
            simp [hji, hne]
        simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hid
        by_cases hin : i.val = n
        · rw [hin, iteratedDeriv_fundamentalFun_zero_self] at hid
          have hne : (Nat.factorial n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
          simp only [hin, ↓reduceIte]
          exact eq_div_of_mul_eq hne (by linear_combination hid.symm)
        · have hlt : i.val < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) hin
          rw [iteratedDeriv_fundamentalFun_zero_lt Λ hlt] at hid
          have hne : (Nat.factorial i.val : ℂ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i.val)
          simp only [hin, ↓reduceIte]
          exact (mul_eq_zero.mp hid.symm).resolve_left hne
      intro x
      rw [hp x, Finset.sum_eq_single ⟨n, Nat.lt_succ_self n⟩]
      · simp [hp_eq ⟨n, Nat.lt_succ_self n⟩, div_eq_mul_inv, mul_comm]
      · intro b _ hb
        have hne : b.val ≠ n := fun h ↦ hb (Fin.ext h)
        simp [hp_eq b, hne]
      · simp
    have hexp_poly_step : ∀ (μ : ℂ) (p : Polynomial ℂ),
        expDiffStep μ (fun x : ℝ ↦ p.eval (x : ℂ)) =
          fun x : ℝ ↦ (Polynomial.derivative p - Polynomial.C μ * p).eval (x : ℂ) := by
      intro μ p
      have hder_eval : ∀ q : Polynomial ℂ, ∀ x : ℝ,
          HasDerivAt (fun t : ℝ ↦ q.eval (t : ℂ)) ((Polynomial.derivative q).eval (x : ℂ)) x := by
        intro q x
        induction q using Polynomial.induction_on' with
        | add p₁ p₂ ih₁ ih₂ =>
          simpa [Polynomial.eval_add, Polynomial.derivative_add] using ih₁.fun_add ih₂
        | monomial k a =>
          have hd := ((hasDerivAt_ofReal x).fun_pow k).const_mul a
          convert hd using 1
          · ext t; simp [Polynomial.eval_monomial]
          · simp [Polynomial.derivative_monomial, Polynomial.eval_monomial]; ring
      ext x
      rw [expDiffStep_def, (hder_eval p x).deriv]
      simp [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
    let polyStep : ℂ → Polynomial ℂ → Polynomial ℂ :=
      fun μ p ↦ Polynomial.derivative p - Polynomial.C μ * p
    let polyOp : ∀ {m : ℕ}, (Fin m → ℂ) → Polynomial ℂ → Polynomial ℂ :=
      fun {m} ↦ Nat.rec (fun _ p ↦ p)
        (fun k ih M p ↦ ih (Fin.init M) (polyStep (M (Fin.last k)) p)) m
    have hexp_op : ∀ {m : ℕ} (M : Fin m → ℂ) (p : Polynomial ℂ),
        expDiffOp M (fun x : ℝ ↦ p.eval (x : ℂ)) =
          fun x : ℝ ↦ (polyOp M p).eval (x : ℂ) := by
      intro m
      induction m with
      | zero => intro M p; rfl
      | succ m ih =>
        intro M p
        rw [expDiffOp_succ, hexp_poly_step, ih (Fin.init M)]
    have hpolyStep_ne : ∀ (μ : ℂ) (p : Polynomial ℂ), p ≠ 0 →
        (μ ≠ 0 → polyStep μ p ≠ 0 ∧ (polyStep μ p).natDegree = p.natDegree) ∧
        (μ = 0 → 1 ≤ p.natDegree →
          polyStep μ p ≠ 0 ∧ (polyStep μ p).natDegree = p.natDegree - 1) := by
      intro μ p hp
      constructor
      · intro hμ
        by_cases hdeg : p.natDegree = 0
        · rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg]
          have hc0 : p.coeff 0 ≠ 0 := by
            intro h0
            apply hp
            rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, h0, map_zero]
          have hsub : polyStep μ (Polynomial.C (p.coeff 0)) =
              Polynomial.C (-μ * p.coeff 0) := by
            simp [polyStep, Polynomial.derivative_C, map_mul, map_neg]
          rw [hsub]
          refine ⟨Polynomial.C_ne_zero.mpr (mul_ne_zero (neg_ne_zero.mpr hμ) hc0), ?_⟩
          rw [Polynomial.natDegree_C, Polynomial.natDegree_C]
        · have hpos : 0 < p.natDegree := Nat.pos_of_ne_zero hdeg
          have hlt : (Polynomial.derivative p).natDegree < (Polynomial.C μ * p).natDegree := by
            rw [Polynomial.natDegree_C_mul hμ]
            exact Polynomial.natDegree_derivative_lt hpos.ne'
          have hdeg_eq : (polyStep μ p).natDegree = p.natDegree := by
            dsimp only [polyStep]
            rw [Polynomial.natDegree_sub_eq_right_of_natDegree_lt hlt,
              Polynomial.natDegree_C_mul hμ]
          have hne : polyStep μ p ≠ 0 := by
            intro h0
            rw [h0, Polynomial.natDegree_zero] at hdeg_eq
            exact hpos.ne' hdeg_eq.symm
          exact ⟨hne, hdeg_eq⟩
      · rintro rfl hdeg
        have hstep0 : polyStep 0 p = Polynomial.derivative p := by simp [polyStep]
        rw [hstep0]
        have hne : Polynomial.derivative p ≠ 0 := by
          intro h0
          have hle := Polynomial.derivative_eq_zero.mp h0
          omega
        exact ⟨hne, Polynomial.natDegree_derivative p⟩
    have hpolyOp_ne : ∀ {m : ℕ} (M : Fin m → ℂ) (p : Polynomial ℂ),
        p ≠ 0 → (Finset.univ.filter fun j ↦ M j = 0).card ≤ p.natDegree →
        polyOp M p ≠ 0 := by
      intro m
      induction m with
      | zero => intro M p hp _; exact hp
      | succ m ih =>
        intro M p hp hcard
        let μ := M (Fin.last m)
        let S : Finset (Fin (m + 1)) := Finset.univ.filter fun j ↦ M j = 0
        let S' : Finset (Fin m) := Finset.univ.filter fun j ↦ Fin.init M j = 0
        have hcard_split : S'.card + (if μ = 0 then 1 else 0) = S.card := by
          have hmap : S = S'.map ⟨Fin.castSucc, Fin.castSucc_injective m⟩ ∪
              (if μ = 0 then {Fin.last m} else ∅) := by
            ext j
            by_cases hj : j = Fin.last m
            · subst hj
              by_cases hμ : μ = 0 <;> simp [S, S', μ, hμ]
            · obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr hj
              by_cases hμ : μ = 0
              · simp only [S, S', Finset.mem_union, Finset.mem_map, Finset.mem_filter,
                  Finset.mem_univ, true_and, Function.Embedding.coeFn_mk, Fin.castSucc_inj,
                  exists_eq_right, hμ, ↓reduceIte, Finset.mem_singleton,
                  (Fin.castSucc_lt_last i).ne, or_false]
                rfl
              · simp only [S, S', Finset.mem_union, Finset.mem_map, Finset.mem_filter,
                  Finset.mem_univ, true_and, Function.Embedding.coeFn_mk, Fin.castSucc_inj,
                  exists_eq_right, hμ, ↓reduceIte, Finset.notMem_empty, or_false]
                rfl
          rw [hmap, Finset.card_union_of_disjoint]
          · rw [Finset.card_map]
            by_cases hμ : μ = 0 <;> simp [hμ]
          · by_cases hμ : μ = 0 <;> simp [hμ]
        by_cases hμ : μ = 0
        · have h1 : 1 ≤ p.natDegree := by
            have hc : S.card ≤ p.natDegree := hcard
            rw [← hcard_split] at hc
            simp only [hμ, ↓reduceIte] at hc
            omega
          obtain ⟨hp', hdeg'⟩ := (hpolyStep_ne μ p hp).2 hμ h1
          apply ih (Fin.init M) (polyStep μ p) hp'
          change S'.card ≤ (polyStep μ p).natDegree
          have hc : S.card ≤ p.natDegree := hcard
          rw [← hcard_split] at hc
          simp only [hμ, ↓reduceIte] at hc
          omega
        · obtain ⟨hp', hdeg'⟩ := (hpolyStep_ne μ p hp).1 hμ
          apply ih (Fin.init M) (polyStep μ p) hp'
          change S'.card ≤ (polyStep μ p).natDegree
          have hc : S.card ≤ p.natDegree := hcard
          rw [← hcard_split] at hc
          simp only [hμ, ↓reduceIte] at hc
          omega
    by_contra hΛ
    have hex : ∃ i : Fin (n + 1), Λ i ≠ 0 := by
      by_contra h0
      push Not at h0
      exact hΛ (funext h0)
    obtain ⟨i₀, hi₀⟩ := hex
    let S : Finset (Fin (n + 1)) := Finset.univ.filter fun j ↦ Λ j = 0
    have hnot : i₀ ∉ S := by simp [S, hi₀]
    have hS_lt : S.card < n + 1 := by
      calc S.card < (insert i₀ S).card := Finset.card_lt_card (Finset.ssubset_insert hnot)
        _ ≤ (Finset.univ : Finset (Fin (n + 1))).card := Finset.card_le_univ _
        _ = n + 1 := Finset.card_fin (n + 1)
    let p₀ : Polynomial ℂ := Polynomial.C ((Nat.factorial n : ℂ)⁻¹) * Polynomial.X ^ n
    have hp₀_ne : p₀ ≠ 0 :=
      mul_ne_zero (Polynomial.C_ne_zero.mpr (inv_ne_zero (Nat.cast_ne_zero.mpr
        (Nat.factorial_ne_zero n)))) (pow_ne_zero n Polynomial.X_ne_zero)
    have hp₀_deg : p₀.natDegree = n := by
      dsimp only [p₀]
      rw [Polynomial.natDegree_C_mul (inv_ne_zero (Nat.cast_ne_zero.mpr
        (Nat.factorial_ne_zero n))), Polynomial.natDegree_X_pow]
    have hq_ne : polyOp Λ p₀ ≠ 0 :=
      hpolyOp_ne Λ p₀ hp₀_ne (by rw [hp₀_deg]; exact Nat.lt_succ_iff.mp hS_lt)
    have heq_fun : fundamentalFun Λ = fun x : ℝ ↦ p₀.eval (x : ℂ) := by
      ext x
      rw [hpoly x]
      simp only [p₀, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, div_eq_mul_inv, mul_comm]
    have hzero_op : (fun x : ℝ ↦ (polyOp Λ p₀).eval (x : ℂ)) = 0 := by
      rw [← hexp_op Λ p₀, ← heq_fun]
      exact expDiffOp_fundamentalFun Λ
    have hinf : ∀ x : ℝ, (x : ℂ) ∈ (polyOp Λ p₀).roots := fun x ↦ by
      rw [Polynomial.mem_roots hq_ne, Polynomial.IsRoot.def]
      exact congrFun hzero_op x
    have hsub : Set.range (Complex.ofReal : ℝ → ℂ) ⊆
        ((polyOp Λ p₀).roots.toFinset : Set ℂ) := by
      rintro _ ⟨x, rfl⟩
      exact Multiset.mem_toFinset.mpr (hinf x)
    have hinf_range : (Set.range (Complex.ofReal : ℝ → ℂ)).Infinite :=
      Set.infinite_range_of_injective Complex.ofReal_injective
    exact hinf_range ((polyOp Λ p₀).roots.toFinset.finite_toSet.subset hsub)
  · rintro rfl
    intro x
    rw [show fundamentalFun (0 : Fin (n + 1) → ℂ) =
        fun t : ℝ ↦ (t : ℂ) ^ n / (Nat.factorial n : ℂ)
      from funext fundamentalFun_zero_params]
    have hder : ∀ k d : ℕ, d < k →
        ∀ x : ℝ, iteratedDeriv k (fun t : ℝ ↦ (t : ℂ) ^ d) x = 0 := by
      intro k
      induction k with
      | zero => intro d hd; exact (Nat.not_lt_zero _ hd).elim
      | succ k ihk =>
        intro d hd x
        rcases d with _ | d
        · simp [iteratedDeriv_succ']
        · rw [iteratedDeriv_succ']
          have hder1 : deriv (fun t : ℝ ↦ (t : ℂ) ^ (d + 1)) =
              fun t : ℝ ↦ ((d + 1 : ℕ) : ℂ) * (t : ℂ) ^ d := by
            ext t
            simpa [Nat.add_sub_cancel, mul_one] using
              (((hasDerivAt_ofReal t).fun_pow (d + 1))).deriv
          rw [hder1, iteratedDeriv_const_mul_field, ihk d (Nat.succ_lt_succ_iff.mp hd), mul_zero]
    rw [iteratedDeriv_div_const, hder (n + 1) n (Nat.lt_succ_self n) x, zero_div]

end Taylor

/-! ### The Cauchy basis `b_k(x) = k! \Phi_{\Lambda_n}^{(n-k)}(x)` -/

section Basis

/-- The $k$-th basis function $b_k(x) = k! \Phi_{\Lambda_n}^{(n-k)}(x)$ for $E_{\Lambda_n}$. -/
@[expose] noncomputable def basisFun {n : ℕ} (Λ : Fin (n + 1) → ℂ) (k : Fin (n + 1))
    (x : ℝ) : ℂ :=
  (Nat.factorial k.val : ℂ) * iteratedDeriv (n - k.val) (fundamentalFun Λ) x

/-- Unfolding identity for `basisFun`. -/
theorem basisFun_def {n : ℕ} (Λ : Fin (n + 1) → ℂ) (k : Fin (n + 1)) (x : ℝ) :
    basisFun Λ k x = (Nat.factorial k.val : ℂ) * iteratedDeriv (n - k.val) (fundamentalFun Λ) x :=
  rfl

/-- Each `basisFun Λ k` lies in $E_{\Lambda_n}$. -/
theorem basisFun_mem_expPolySpace {n : ℕ} (Λ : Fin (n + 1) → ℂ) (k : Fin (n + 1)) :
    basisFun Λ k ∈ expPolySpace Λ := by
  change ((Nat.factorial k.val : ℂ) • iteratedDeriv (n - k.val) (fundamentalFun Λ)) ∈
    expPolySpace Λ
  exact (expPolySpace Λ).smul_mem (Nat.factorial k.val : ℂ)
    (iteratedDeriv_mem_expPolySpace (fundamentalFun_mem_expPolySpace Λ) (n - k.val))

/-- For $\Lambda_n = 0$, $b_k(x) = x^k$. -/
theorem basisFun_zero_params {n : ℕ} (k : Fin (n + 1)) (x : ℝ) :
    basisFun (0 : Fin (n + 1) → ℂ) k x = (x : ℂ) ^ k.val := by
  have hPhi : fundamentalFun (0 : Fin (n + 1) → ℂ) =
      fun t : ℝ ↦ (t : ℂ) ^ n / (Nat.factorial n : ℂ) :=
    funext fundamentalFun_zero_params
  have hder : ∀ m : ℕ, ∀ t : ℝ,
      iteratedDeriv m (fun u : ℝ ↦ (u : ℂ) ^ n) t =
        ((Nat.descFactorial n m : ℕ) : ℂ) * (t : ℂ) ^ (n - m) := by
    intro m t
    induction m generalizing t with
    | zero => simp
    | succ m ih =>
      rw [iteratedDeriv_succ]
      have hfn : iteratedDeriv m (fun u : ℝ ↦ (u : ℂ) ^ n) =
          fun u : ℝ ↦ ((Nat.descFactorial n m : ℕ) : ℂ) * (u : ℂ) ^ (n - m) :=
        funext fun u ↦ ih u
      rw [hfn]
      have hd : HasDerivAt (fun u : ℝ ↦ ((Nat.descFactorial n m : ℕ) : ℂ) * (u : ℂ) ^ (n - m))
          (((Nat.descFactorial n m : ℕ) : ℂ) *
            (((n - m : ℕ) : ℂ) * (t : ℂ) ^ (n - m - 1))) t := by
        simpa using ((hasDerivAt_ofReal t).fun_pow (n - m)).const_mul
          ((Nat.descFactorial n m : ℕ) : ℂ)
      rw [hd.deriv, Nat.descFactorial_succ, show n - (m + 1) = n - m - 1 from rfl]
      push_cast
      ring
  rw [basisFun_def, hPhi, iteratedDeriv_div_const, hder (n - k.val) x]
  have hsub : n - (n - k.val) = k.val := Nat.sub_sub_self (Nat.lt_succ_iff.mp k.isLt)
  have hdesc : (Nat.descFactorial n (n - k.val) : ℂ) * (Nat.factorial k.val : ℂ) =
      (Nat.factorial n : ℂ) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    have hdiv : Nat.factorial (n - k.val) * Nat.choose n (n - k.val) * Nat.factorial k.val =
        Nat.factorial n := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.sub_le n k.val)
      rw [hsub] at h1
      nlinarith
    exact_mod_cast hdiv
  have hnf : (Nat.factorial n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [hsub]
  calc
    (Nat.factorial k.val : ℂ) *
        ((((Nat.descFactorial n (n - k.val) : ℕ) : ℂ) * (x : ℂ) ^ k.val) /
          (Nat.factorial n : ℂ)) =
      (((Nat.descFactorial n (n - k.val) : ℕ) : ℂ) * (Nat.factorial k.val : ℂ) /
        (Nat.factorial n : ℂ)) * (x : ℂ) ^ k.val := by ring
    _ = (x : ℂ) ^ k.val := by rw [hdesc, div_self hnf, one_mul]

/-- Iterated derivatives of `basisFun Λ k` at $0$ vanish for orders $j < k$. -/
theorem iteratedDeriv_basisFun_zero_lt {n : ℕ} (Λ : Fin (n + 1) → ℂ) (k : Fin (n + 1))
    {j : ℕ} (hj : j < k.val) : iteratedDeriv j (basisFun Λ k) 0 = 0 := by
  have hdef : basisFun Λ k = fun t ↦ (Nat.factorial k.val : ℂ) *
      iteratedDeriv (n - k.val) (fundamentalFun Λ) t := rfl
  rw [hdef, iteratedDeriv_const_mul_field, iteratedDeriv_comp_iteratedDeriv]
  have hlt : j + (n - k.val) < n := by omega
  rw [iteratedDeriv_fundamentalFun_zero_lt Λ hlt, mul_zero]

/-- Iterated derivative of order $k$ of `basisFun Λ k` at $0$ equals $k!$. -/
theorem iteratedDeriv_basisFun_zero_self {n : ℕ} (Λ : Fin (n + 1) → ℂ) (k : Fin (n + 1)) :
    iteratedDeriv k.val (basisFun Λ k) 0 = (Nat.factorial k.val : ℂ) := by
  have hdef : basisFun Λ k = fun t ↦ (Nat.factorial k.val : ℂ) *
      iteratedDeriv (n - k.val) (fundamentalFun Λ) t := rfl
  rw [hdef, iteratedDeriv_const_mul_field, iteratedDeriv_comp_iteratedDeriv]
  have heq : k.val + (n - k.val) = n := by omega
  rw [heq, iteratedDeriv_fundamentalFun_zero_self, mul_one]

/-- The functions $b_0, \dots, b_n$ are linearly independent over $\mathbb{C}$ in
$E_{\Lambda_n}$. -/
theorem basisFun_linearIndependent {n : ℕ} (Λ : Fin (n + 1) → ℂ) :
    LinearIndependent ℂ
      (fun k : Fin (n + 1) ↦ (⟨basisFun Λ k, basisFun_mem_expPolySpace Λ k⟩ : expPolySpace Λ)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hfun : (fun x : ℝ ↦ ∑ k : Fin (n + 1), c k * basisFun Λ k x) = 0 := by
    ext x
    have h0 := congrArg (fun v : expPolySpace Λ ↦ (v : ℝ → ℂ) x) hc
    simpa [Submodule.coe_sum, Submodule.coe_smul] using h0
  have hzero : ∀ j : ℕ, (hj : j ≤ n) → c ⟨j, Nat.lt_succ_of_le hj⟩ = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj
      have hder := congrArg (fun f : ℝ → ℂ ↦ iteratedDeriv j f 0) hfun
      have hsum : iteratedDeriv j (fun x : ℝ ↦ ∑ k : Fin (n + 1), c k * basisFun Λ k x) 0 =
          ∑ k : Fin (n + 1), iteratedDeriv j (fun x : ℝ ↦ c k * basisFun Λ k x) 0 :=
        iteratedDeriv_fun_sum fun k _ ↦
          (contDiff_const.mul
            (mem_expPolySpace_iff.mp (basisFun_mem_expPolySpace Λ k)).1).contDiffAt.of_le le_top
      rw [hsum] at hder
      have hterm : ∀ k : Fin (n + 1),
          iteratedDeriv j (fun x : ℝ ↦ c k * basisFun Λ k x) 0 =
            if k = ⟨j, Nat.lt_succ_of_le hj⟩ then c k * (Nat.factorial j : ℂ) else 0 := by
        intro k
        rw [iteratedDeriv_const_mul_field]
        rcases lt_trichotomy k.val j with hlt | heq | hgt
        · have hne : k ≠ ⟨j, Nat.lt_succ_of_le hj⟩ := fun h ↦ hlt.ne (congrArg Fin.val h)
          simp only [hne, ↓reduceIte]
          have hck : c k = 0 := ih k.val hlt (Nat.lt_succ_iff.mp k.isLt)
          rw [hck, zero_mul]
        · have hk : k = ⟨j, Nat.lt_succ_of_le hj⟩ := Fin.ext heq
          simp only [hk, ↓reduceIte]
          rw [iteratedDeriv_basisFun_zero_self Λ ⟨j, Nat.lt_succ_of_le hj⟩]
        · have hne : k ≠ ⟨j, Nat.lt_succ_of_le hj⟩ := fun h ↦ hgt.ne' (congrArg Fin.val h)
          simp only [hne, ↓reduceIte]
          rw [iteratedDeriv_basisFun_zero_lt Λ k hgt, mul_zero]
      have hzero_der : iteratedDeriv j (0 : ℝ → ℂ) 0 = 0 := by
        rw [show (0 : ℝ → ℂ) = fun _ ↦ (0 : ℂ) * 1 from by ext; simp,
          iteratedDeriv_const_mul_field, zero_mul]
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hzero_der] at hder
      have hnf : (Nat.factorial j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      exact (mul_eq_zero.mp hder).resolve_right hnf
  intro k
  exact hzero k.val (Nat.lt_succ_iff.mp k.isLt)

/-- The Cauchy basis $b_k(x) = k! \Phi_{\Lambda_n}^{(n-k)}(x)$ spans $E_{\Lambda_n}$. -/
theorem span_basisFun_eq_top {n : ℕ} (Λ : Fin (n + 1) → ℂ) :
    ⊤ ≤ Submodule.span ℂ
      (Set.range fun k : Fin (n + 1) ↦
        (⟨basisFun Λ k, basisFun_mem_expPolySpace Λ k⟩ : expPolySpace Λ)) := by
  let S := Submodule.span ℂ
    (Set.range fun k : Fin (n + 1) ↦
      (⟨basisFun Λ k, basisFun_mem_expPolySpace Λ k⟩ : expPolySpace Λ))
  have hdown : ∀ d : ℕ, d ≤ n + 1 → ∀ g : expPolySpace Λ,
      (∀ j < n + 1 - d, iteratedDeriv j (g : ℝ → ℂ) 0 = 0) → g ∈ S := by
    intro d
    induction d with
    | zero =>
      intro _ g hg
      have hg_mem := mem_expPolySpace_iff.mp g.2
      have hg0 : (g : ℝ → ℂ) = 0 :=
        eq_zero_of_expDiffOp_eq_zero_of_iteratedDeriv_zero Λ hg_mem.1 hg_mem.2 hg
      have hgeq : g = 0 := Subtype.ext hg0
      rw [hgeq]
      exact S.zero_mem
    | succ d ih =>
      intro hd g hg
      let m := n - d
      have hm_lt : m < n + 1 := by omega
      let k : Fin (n + 1) := ⟨m, hm_lt⟩
      let bk : expPolySpace Λ := ⟨basisFun Λ k, basisFun_mem_expPolySpace Λ k⟩
      let c : ℂ := iteratedDeriv m (g : ℝ → ℂ) 0 / (Nat.factorial m : ℂ)
      let g' : expPolySpace Λ := g - c • bk
      have hg'_zero : ∀ j < n + 1 - d, iteratedDeriv j (g' : ℝ → ℂ) 0 = 0 := by
        intro j hj
        have hj_le : j ≤ m := by omega
        have hg_mem := mem_expPolySpace_iff.mp g.2
        have hder_sub : iteratedDeriv j (g' : ℝ → ℂ) 0 =
            iteratedDeriv j (g : ℝ → ℂ) 0 - c * iteratedDeriv j (basisFun Λ k) 0 := by
          have hcoeg' : (g' : ℝ → ℂ) = fun x ↦ (g : ℝ → ℂ) x - c * basisFun Λ k x := rfl
          rw [hcoeg', iteratedDeriv_fun_sub (hg_mem.1.contDiffAt.of_le le_top)
              ((contDiff_const.mul
                (mem_expPolySpace_iff.mp (basisFun_mem_expPolySpace Λ k)).1).contDiffAt.of_le
                le_top),
            iteratedDeriv_const_mul_field]
        rw [hder_sub]
        rcases lt_or_eq_of_le hj_le with hlt | rfl
        · have hgj : iteratedDeriv j (g : ℝ → ℂ) 0 = 0 := hg j (by omega)
          have hbkj : iteratedDeriv j (basisFun Λ k) 0 = 0 :=
            iteratedDeriv_basisFun_zero_lt Λ k hlt
          rw [hgj, hbkj, mul_zero, sub_zero]
        · have hbk_self : iteratedDeriv m (basisFun Λ k) 0 = (Nat.factorial m : ℂ) :=
            iteratedDeriv_basisFun_zero_self Λ k
          have hnf : (Nat.factorial m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
          rw [hbk_self]
          simp [c, div_mul_cancel₀ _ hnf]
      have hg'_mem : g' ∈ S := ih (Nat.le_of_succ_le hd) g' hg'_zero
      have hbk_mem : bk ∈ S := Submodule.subset_span ⟨k, rfl⟩
      have heq_g : g = g' + c • bk := by simp [g']
      rw [heq_g]
      exact S.add_mem hg'_mem (S.smul_mem c hbk_mem)
  intro g _
  exact hdown (n + 1) le_rfl g (fun j hj ↦ (Nat.not_lt_zero j (by omega)).elim)

/-- Bundled $\mathbb{C}$-basis $(b_0, \dots, b_n)$ of $E_{\Lambda_n}$, where
$b_k(x) = k! \Phi_{\Lambda_n}^{(n-k)}(x)$. -/
noncomputable def expPolyBasis {n : ℕ} (Λ : Fin (n + 1) → ℂ) :
    Module.Basis (Fin (n + 1)) ℂ (expPolySpace Λ) :=
  Module.Basis.mk (basisFun_linearIndependent Λ) (span_basisFun_eq_top Λ)

@[simp]
theorem expPolyBasis_apply {n : ℕ} (Λ : Fin (n + 1) → ℂ) (k : Fin (n + 1)) (x : ℝ) :
    (expPolyBasis Λ k : ℝ → ℂ) x = basisFun Λ k x := by
  simp only [expPolyBasis, Module.Basis.mk_apply]

/-- The complex vector space $E_{\Lambda_n}$ has finite dimension $n + 1$. -/
theorem finrank_expPolySpace {n : ℕ} (Λ : Fin (n + 1) → ℂ) :
    Module.finrank ℂ (expPolySpace Λ) = n + 1 := by
  rw [Module.finrank_eq_card_basis (expPolyBasis Λ), Fintype.card_fin]

/-- Every exponential polynomial $f \in E_{\Lambda_n}$ is real-analytic on all of $\mathbb{R}$. -/
theorem analyticOnNhd_of_mem_expPolySpace {n : ℕ} {Λ : Fin (n + 1) → ℂ} {f : ℝ → ℂ}
    (hf : f ∈ expPolySpace Λ) : AnalyticOnNhd ℝ f Set.univ := by
  have han_iter : ∀ m : ℕ, AnalyticOnNhd ℝ (iteratedDeriv m (fundamentalFun Λ)) Set.univ := by
    intro m
    induction m with
    | zero => simpa using analyticOnNhd_fundamentalFun Λ
    | succ m ih => rw [iteratedDeriv_succ]; exact ih.deriv
  let v : expPolySpace Λ := ⟨f, hf⟩
  have hv : v = ∑ k : Fin (n + 1), (expPolyBasis Λ).repr v k • expPolyBasis Λ k :=
    ((expPolyBasis Λ).sum_repr v).symm
  have hf_eq : f = fun x : ℝ ↦
      ∑ k : Fin (n + 1), (expPolyBasis Λ).repr v k * basisFun Λ k x := by
    ext x
    have hx : f x =
        ((∑ k : Fin (n + 1), (expPolyBasis Λ).repr v k • expPolyBasis Λ k :
          expPolySpace Λ) : ℝ → ℂ) x :=
      congrArg (fun u : expPolySpace Λ ↦ (u : ℝ → ℂ) x) hv
    simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
      smul_eq_mul, expPolyBasis_apply] at hx
    exact hx
  rw [hf_eq]
  refine Finset.analyticOnNhd_fun_sum Finset.univ fun k _ ↦ ?_
  change AnalyticOnNhd ℝ
    (fun x : ℝ ↦ (expPolyBasis Λ).repr v k *
      ((Nat.factorial k.val : ℂ) * iteratedDeriv (n - k.val) (fundamentalFun Λ) x))
    Set.univ
  exact analyticOnNhd_const.mul (analyticOnNhd_const.mul (han_iter (n - k.val)))

end Basis

/-! ### Monomial-exponential basis $x^s e^{\lambda x}$ and pairwise-distinct exponential span -/

section MonomExpBasis

private theorem hasDerivAt_cexp_mul_basis (μ : ℂ) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Complex.exp (μ * (u : ℂ))) (μ * Complex.exp (μ * (t : ℂ))) t := by
  have hlin : HasDerivAt (fun u : ℝ ↦ μ * (u : ℂ)) μ t := by
    simpa using (hasDerivAt_ofReal t).const_mul μ
  simpa [mul_comm] using hlin.cexp

private noncomputable def polyStepExp (μ ν : ℂ) (p : Polynomial ℂ) : Polynomial ℂ :=
  Polynomial.derivative p + Polynomial.C (μ - ν) * p

private noncomputable def polyOpExp (μ : ℂ) :
    {m : ℕ} → (Fin m → ℂ) → Polynomial ℂ → Polynomial ℂ
  | 0, _, p => p
  | _ + 1, Λ, p => polyOpExp μ (Fin.init Λ) (polyStepExp μ (Λ (Fin.last _)) p)

private theorem polyOpExp_zero_poly (μ : ℂ) :
    ∀ {m : ℕ} (Λ : Fin m → ℂ), polyOpExp μ Λ 0 = 0
  | 0, _ => rfl
  | _ + 1, Λ => by
    simp only [polyOpExp, polyStepExp, Polynomial.derivative_zero, mul_zero, add_zero]
    exact polyOpExp_zero_poly μ (Fin.init Λ)

private theorem expDiffStep_poly_mul_exp (μ ν : ℂ) (p : Polynomial ℂ) :
    expDiffStep ν (fun t : ℝ ↦ p.eval (t : ℂ) * Complex.exp (μ * (t : ℂ))) =
      fun t : ℝ ↦ (polyStepExp μ ν p).eval (t : ℂ) * Complex.exp (μ * (t : ℂ)) := by
  have hder_eval : ∀ q : Polynomial ℂ, ∀ x : ℝ,
      HasDerivAt (fun t : ℝ ↦ q.eval (t : ℂ)) ((Polynomial.derivative q).eval (x : ℂ)) x := by
    intro q x
    induction q using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
      simpa [Polynomial.eval_add, Polynomial.derivative_add] using ih₁.fun_add ih₂
    | monomial k a =>
      have hd := ((hasDerivAt_ofReal x).fun_pow k).const_mul a
      convert hd using 1
      · ext t; simp [Polynomial.eval_monomial]
      · simp [Polynomial.derivative_monomial, Polynomial.eval_monomial]; ring
  ext t
  rw [expDiffStep_def, ((hder_eval p t).fun_mul (hasDerivAt_cexp_mul_basis μ t)).deriv]
  simp only [polyStepExp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
  ring

private theorem expDiffOp_poly_mul_exp (μ : ℂ) :
    ∀ {m : ℕ} (Λ : Fin m → ℂ) (p : Polynomial ℂ),
      expDiffOp Λ (fun t : ℝ ↦ p.eval (t : ℂ) * Complex.exp (μ * (t : ℂ))) =
        fun t : ℝ ↦ (polyOpExp μ Λ p).eval (t : ℂ) * Complex.exp (μ * (t : ℂ))
  | 0, _, _ => rfl
  | _ + 1, Λ, p => by
    rw [expDiffOp_succ, expDiffStep_poly_mul_exp, expDiffOp_poly_mul_exp μ (Fin.init Λ)]
    rfl

private theorem card_filter_succ_eq {m : ℕ} [DecidableEq ℂ] (Λ : Fin (m + 1) → ℂ) (μ : ℂ) :
    (Finset.univ.filter fun j ↦ Λ j = μ).card =
      (Finset.univ.filter fun j : Fin m ↦ Fin.init Λ j = μ).card +
        if Λ (Fin.last m) = μ then 1 else 0 := by
  rw [Finset.card_filter, Fin.sum_univ_castSucc, ← Finset.card_filter]
  rfl

private theorem polyOpExp_eq_zero_of_natDegree_lt [DecidableEq ℂ] (μ : ℂ) :
    ∀ {m : ℕ} (Λ : Fin m → ℂ) (p : Polynomial ℂ),
      p.natDegree < (Finset.univ.filter fun j ↦ Λ j = μ).card → polyOpExp μ Λ p = 0
  | 0, _, _, h => by simp at h
  | m + 1, Λ, p, h => by
    have hsplit := card_filter_succ_eq Λ μ
    rw [polyOpExp]
    by_cases hlast : Λ (Fin.last m) = μ
    · have hlt : p.natDegree ≤ (Finset.univ.filter fun j : Fin m ↦ Fin.init Λ j = μ).card := by
        simp only [hlast, ↓reduceIte] at hsplit; omega
      have hstep : polyStepExp μ (Λ (Fin.last m)) p = Polynomial.derivative p := by
        simp [polyStepExp, hlast]
      rw [hstep]
      by_cases hdeg0 : p.natDegree = 0
      · rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, Polynomial.derivative_C,
          polyOpExp_zero_poly]
      · exact polyOpExp_eq_zero_of_natDegree_lt μ (Fin.init Λ) _
          ((Polynomial.natDegree_derivative_lt hdeg0).trans_le hlt)
    · have hlt : p.natDegree < (Finset.univ.filter fun j : Fin m ↦ Fin.init Λ j = μ).card := by
        simp only [hlast, ↓reduceIte, add_zero] at hsplit; omega
      have hdeg_le : (polyStepExp μ (Λ (Fin.last m)) p).natDegree ≤ p.natDegree := by
        refine (Polynomial.natDegree_add_le _ _).trans
          (max_le ?_ (Polynomial.natDegree_C_mul_le _ _))
        exact (Polynomial.natDegree_derivative_le p).trans (Nat.sub_le _ _)
      exact polyOpExp_eq_zero_of_natDegree_lt μ (Fin.init Λ) _ (hdeg_le.trans_lt hlt)

private theorem polyOpExp_ne_zero_of_card_le [DecidableEq ℂ] (μ : ℂ) :
    ∀ {m : ℕ} (Λ : Fin m → ℂ) (p : Polynomial ℂ),
      p ≠ 0 → (Finset.univ.filter fun j ↦ Λ j = μ).card ≤ p.natDegree → polyOpExp μ Λ p ≠ 0
  | 0, _, _, hp, _ => hp
  | m + 1, Λ, p, hp, h => by
    have hsplit := card_filter_succ_eq Λ μ
    rw [polyOpExp]
    by_cases hlast : Λ (Fin.last m) = μ
    · have hle : (Finset.univ.filter fun j : Fin m ↦ Fin.init Λ j = μ).card + 1 ≤
          p.natDegree := by
        simp only [hlast, ↓reduceIte] at hsplit; omega
      have hstep : polyStepExp μ (Λ (Fin.last m)) p = Polynomial.derivative p := by
        simp [polyStepExp, hlast]
      rw [hstep]
      have hder_ne : Polynomial.derivative p ≠ 0 := fun h0 ↦ by
        have hle0 := Polynomial.derivative_eq_zero.mp h0
        omega
      refine polyOpExp_ne_zero_of_card_le μ (Fin.init Λ) _ hder_ne ?_
      rw [Polynomial.natDegree_derivative p]
      omega
    · have hle : (Finset.univ.filter fun j : Fin m ↦ Fin.init Λ j = μ).card ≤ p.natDegree := by
        simp only [hlast, ↓reduceIte, add_zero] at hsplit; omega
      have hne : μ - Λ (Fin.last m) ≠ 0 := sub_ne_zero.mpr (Ne.symm hlast)
      by_cases hdeg0 : p.natDegree = 0
      · rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0] at hp ⊢
        have hc0 : p.coeff 0 ≠ 0 := fun h0 ↦ hp (by rw [h0, map_zero])
        have hstep : polyStepExp μ (Λ (Fin.last m)) (Polynomial.C (p.coeff 0)) =
            Polynomial.C ((μ - Λ (Fin.last m)) * p.coeff 0) := by
          simp [polyStepExp, Polynomial.derivative_C, Polynomial.C_mul]
        rw [hstep]
        refine polyOpExp_ne_zero_of_card_le μ (Fin.init Λ) _
          (Polynomial.C_ne_zero.mpr (mul_ne_zero hne hc0)) ?_
        rw [Polynomial.natDegree_C]
        omega
      · have hlt_der : (Polynomial.derivative p).natDegree <
            (Polynomial.C (μ - Λ (Fin.last m)) * p).natDegree := by
          rw [Polynomial.natDegree_C_mul hne]
          exact Polynomial.natDegree_derivative_lt hdeg0
        have hdeg_eq : (polyStepExp μ (Λ (Fin.last m)) p).natDegree = p.natDegree := by
          dsimp only [polyStepExp]
          rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt_der,
            Polynomial.natDegree_C_mul hne]
        have hstep_ne : polyStepExp μ (Λ (Fin.last m)) p ≠ 0 := fun h0 ↦ by
          rw [h0, Polynomial.natDegree_zero] at hdeg_eq
          exact hdeg0 hdeg_eq.symm
        exact polyOpExp_ne_zero_of_card_le μ (Fin.init Λ) _ hstep_ne (hdeg_eq.symm ▸ hle)

/-- Multiplicity $m_\mu = \#\{j \in \{0, \dots, n\} : \lambda_j = \mu\}$ of a frequency $\mu$ in
$\Lambda_n$. -/
@[expose] noncomputable def freqMult {n : ℕ} (Λ : Fin (n + 1) → ℂ) (μ : ℂ) : ℕ := by
  classical
  exact (Finset.univ.filter fun j ↦ Λ j = μ).card

/-- Unfolding identity for `freqMult`. -/
theorem freqMult_def {n : ℕ} [DecidableEq ℂ] (Λ : Fin (n + 1) → ℂ) (μ : ℂ) :
    freqMult Λ μ = (Finset.univ.filter fun j ↦ Λ j = μ).card := by
  simp only [freqMult]
  congr 1
  ext j
  simp

/-- Monomial-exponential function $x \mapsto x^s e^{\mu x}$. -/
@[expose] noncomputable def monomExpFun (μ : ℂ) (s : ℕ) (x : ℝ) : ℂ :=
  (x : ℂ) ^ s * Complex.exp (μ * (x : ℂ))

/-- Unfolding identity for `monomExpFun`. -/
theorem monomExpFun_def (μ : ℂ) (s : ℕ) (x : ℝ) :
    monomExpFun μ s x = (x : ℂ) ^ s * Complex.exp (μ * (x : ℂ)) := rfl

@[simp]
theorem monomExpFun_zero_deg (μ : ℂ) (x : ℝ) :
    monomExpFun μ 0 x = Complex.exp (μ * (x : ℂ)) := by
  simp [monomExpFun]

/-- Characterization of monomial-exponentials in $E_{\Lambda_n}$: $x \mapsto x^s e^{\mu x}$ lies
in $E_{\Lambda_n}$ iff $s$ is strictly less than the multiplicity of $\mu$ in $\Lambda_n$. -/
theorem monomExpFun_mem_expPolySpace_iff {n : ℕ} (Λ : Fin (n + 1) → ℂ) (μ : ℂ) (s : ℕ) :
    monomExpFun μ s ∈ expPolySpace Λ ↔ s < freqMult Λ μ := by
  classical
  have hcont : ContDiff ℝ ⊤ (monomExpFun μ s) :=
    (Complex.ofRealCLM.contDiff.pow s).mul
      (Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff))
  have heval : monomExpFun μ s =
      fun t : ℝ ↦ (Polynomial.X ^ s : Polynomial ℂ).eval (t : ℂ) * Complex.exp (μ * (t : ℂ)) := by
    ext t; simp [monomExpFun]
  have hmult : freqMult Λ μ = (Finset.univ.filter fun j ↦ Λ j = μ).card := by
    simp only [freqMult]
  rw [mem_expPolySpace_iff, hmult]
  constructor
  · rintro ⟨_, hop⟩
    by_contra hnot
    have hle : (Finset.univ.filter fun j ↦ Λ j = μ).card ≤
        (Polynomial.X ^ s : Polynomial ℂ).natDegree := by
      rw [Polynomial.natDegree_X_pow]; omega
    have hnz : polyOpExp μ Λ (Polynomial.X ^ s) ≠ 0 :=
      polyOpExp_ne_zero_of_card_le μ Λ (Polynomial.X ^ s)
        (pow_ne_zero s Polynomial.X_ne_zero) hle
    rw [heval, expDiffOp_poly_mul_exp μ Λ (Polynomial.X ^ s)] at hop
    have hsub : Set.range (Complex.ofReal : ℝ → ℂ) ⊆
        ((polyOpExp μ Λ (Polynomial.X ^ s)).roots.toFinset : Set ℂ) := by
      rintro _ ⟨t, rfl⟩
      refine Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hnz).mpr ?_)
      have ht := congrFun hop t
      simp only [Pi.zero_apply, mul_eq_zero] at ht
      exact ht.resolve_right (Complex.exp_ne_zero _)
    exact (Set.infinite_range_of_injective Complex.ofReal_injective)
      ((polyOpExp μ Λ (Polynomial.X ^ s)).roots.toFinset.finite_toSet.subset hsub)
  · intro hlt
    refine ⟨hcont, ?_⟩
    have hdeg : (Polynomial.X ^ s : Polynomial ℂ).natDegree <
        (Finset.univ.filter fun j ↦ Λ j = μ).card := by
      rwa [Polynomial.natDegree_X_pow]
    rw [heval, expDiffOp_poly_mul_exp μ Λ (Polynomial.X ^ s),
      polyOpExp_eq_zero_of_natDegree_lt μ Λ _ hdeg]
    ext t; simp

/-- The monomial-exponential family $\{x^s e^{\mu x} : \mu \in \mathrm{range}(\Lambda_n),\,
0 \le s < m_\mu\}$ is linearly independent over $\mathbb{C}$ in $E_{\Lambda_n}$
(`main.tex` lines 167–170). -/
theorem monomExpFun_linearIndependent {n : ℕ} (Λ : Fin (n + 1) → ℂ) :
    LinearIndependent ℂ
      (fun idx : Σ μ : Set.range Λ, Fin (freqMult Λ μ.1) ↦
        (⟨monomExpFun idx.1.1 idx.2.val,
          (monomExpFun_mem_expPolySpace_iff Λ idx.1.1 idx.2.val).mpr idx.2.isLt⟩ :
            expPolySpace Λ)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hfun : (fun x : ℝ ↦ ∑ idx : Σ μ : Set.range Λ, Fin (freqMult Λ μ.1),
      c idx * monomExpFun idx.1.1 idx.2.val x) = 0 := by
    ext x
    have h0 := congrArg (fun v : expPolySpace Λ ↦ (v : ℝ → ℂ) x) hc
    simpa [Submodule.coe_sum, Submodule.coe_smul] using h0
  let P : Set.range Λ → Polynomial ℂ := fun μ ↦
    ∑ k : Fin (freqMult Λ μ.1), Polynomial.C (c ⟨μ, k⟩) * Polynomial.X ^ k.val
  have hP_eval_eq : ∀ (μ : Set.range Λ) (x : ℝ),
      (P μ).eval (x : ℂ) = ∑ k : Fin (freqMult Λ μ.1), c ⟨μ, k⟩ * (x : ℂ) ^ k.val := by
    intro μ x
    change Polynomial.evalRingHom (x : ℂ) (P μ) = _
    simp only [P, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change (Polynomial.C (c ⟨μ, k⟩) * Polynomial.X ^ k.val).eval (x : ℂ) = _
    simp
  have hP_eval : ∀ x : ℝ,
      (∑ μ : Set.range Λ, (P μ).eval (x : ℂ) * Complex.exp (μ.1 * (x : ℂ))) = 0 := by
    intro x
    have hx : (∑ idx : Σ μ : Set.range Λ, Fin (freqMult Λ μ.1),
        c idx * monomExpFun idx.1.1 idx.2.val x) = 0 := congrFun hfun x
    rw [Fintype.sum_sigma] at hx
    simpa only [hP_eval_eq, Finset.sum_mul, mul_assoc, monomExpFun] using hx
  by_contra hne_all
  push Not at hne_all
  obtain ⟨idx₀, hidx₀⟩ := hne_all
  let μ₀ : Set.range Λ := idx₀.1
  have hP₀_coeff : (P μ₀).coeff idx₀.2.val = c idx₀ := by
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single idx₀.2]
    · simp only [↓reduceIte]; rfl
    · intro k _ hk
      have hne : idx₀.2.val ≠ k.val := fun h ↦ hk (Fin.ext h.symm)
      simp [hne]
    · simp
  have hP₀_ne : P μ₀ ≠ 0 := fun h0 ↦ hidx₀ (by rw [← hP₀_coeff, h0, Polynomial.coeff_zero])
  let Λ' : Fin (n + 1) → ℂ := fun j ↦ if Λ j = μ₀.1 then μ₀.1 + 1 else Λ j
  have hΛ'_zero : (Finset.univ.filter fun j ↦ Λ' j = μ₀.1).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _
    by_cases hj : Λ j = μ₀.1
    · simp [Λ', hj]
    · simp [Λ', hj]
  have hΛ'_ge : ∀ μ : Set.range Λ, μ ≠ μ₀ →
      freqMult Λ μ.1 ≤ (Finset.univ.filter fun j ↦ Λ' j = μ.1).card := by
    intro μ hμ
    have hne_val : μ.1 ≠ μ₀.1 := fun h ↦ hμ (Subtype.ext h)
    have hmult : freqMult Λ μ.1 = (Finset.univ.filter fun j ↦ Λ j = μ.1).card := by
      simp only [freqMult]
    rw [hmult]
    refine Finset.card_le_card fun j hj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    have hj0 : Λ j ≠ μ₀.1 := by rw [hj]; exact hne_val
    simp [Λ', hj, hne_val]
  have hcont_term : ∀ μ ∈ (Finset.univ : Finset (Set.range Λ)),
      ContDiff ℝ ⊤ (fun x : ℝ ↦ (P μ).eval (x : ℂ) * Complex.exp (μ.1 * (x : ℂ))) := by
    intro μ _
    have hpoly : ContDiff ℝ ⊤ (fun x : ℝ ↦ (P μ).eval (x : ℂ)) := by
      have heq : (fun x : ℝ ↦ (P μ).eval (x : ℂ)) =
          fun x : ℝ ↦ ∑ k : Fin (freqMult Λ μ.1), c ⟨μ, k⟩ * (x : ℂ) ^ k.val :=
        funext (hP_eval_eq μ)
      rw [heq]
      exact ContDiff.sum fun k _ ↦ contDiff_const.mul (Complex.ofRealCLM.contDiff.pow k.val)
    exact hpoly.mul (Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff))
  have hop_sum := expDiffOp_finset_sum Finset.univ Λ' hcont_term
  have hzero_fun : (fun x : ℝ ↦ ∑ μ : Set.range Λ,
      (P μ).eval (x : ℂ) * Complex.exp (μ.1 * (x : ℂ))) = 0 := funext hP_eval
  rw [hzero_fun, expDiffOp_zero_fun] at hop_sum
  have hsingle : (fun x : ℝ ↦ ∑ μ : Set.range Λ,
      expDiffOp Λ' (fun t : ℝ ↦ (P μ).eval (t : ℂ) * Complex.exp (μ.1 * (t : ℂ))) x) =
      fun x : ℝ ↦ (polyOpExp μ₀.1 Λ' (P μ₀)).eval (x : ℂ) * Complex.exp (μ₀.1 * (x : ℂ)) := by
    ext x
    rw [Finset.sum_eq_single μ₀]
    · rw [expDiffOp_poly_mul_exp]
    · intro μ _ hμ
      rw [expDiffOp_poly_mul_exp]
      by_cases hPμ : P μ = 0
      · simp [hPμ, polyOpExp_zero_poly]
      · have hdeg_lt : (P μ).natDegree < freqMult Λ μ.1 := by
          have hm_pos : 0 < freqMult Λ μ.1 := by
            by_contra hm0
            have hm0' : freqMult Λ μ.1 = 0 := Nat.eq_zero_of_not_pos hm0
            apply hPμ
            simp [P, hm0']
          have hle_sub : (P μ).natDegree ≤ freqMult Λ μ.1 - 1 :=
            Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ ↦
              (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.le_sub_one_of_lt k.isLt)
          exact hle_sub.trans_lt (Nat.sub_lt hm_pos zero_lt_one)
        have hdeg_Λ' : (P μ).natDegree < (Finset.univ.filter fun j ↦ Λ' j = μ.1).card :=
          hdeg_lt.trans_le (hΛ'_ge μ hμ)
        simp [polyOpExp_eq_zero_of_natDegree_lt μ.1 Λ' (P μ) hdeg_Λ']
    · simp
  rw [hsingle] at hop_sum
  have hQ_ne : polyOpExp μ₀.1 Λ' (P μ₀) ≠ 0 :=
    polyOpExp_ne_zero_of_card_le μ₀.1 Λ' (P μ₀) hP₀_ne (by rw [hΛ'_zero]; exact Nat.zero_le _)
  have hsub : Set.range (Complex.ofReal : ℝ → ℂ) ⊆
      ((polyOpExp μ₀.1 Λ' (P μ₀)).roots.toFinset : Set ℂ) := by
    rintro _ ⟨t, rfl⟩
    refine Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ_ne).mpr ?_)
    have ht := (congrFun hop_sum t).symm
    simp only [Pi.zero_apply, mul_eq_zero] at ht
    exact ht.resolve_right (Complex.exp_ne_zero _)
  exact (Set.infinite_range_of_injective Complex.ofReal_injective)
    ((polyOpExp μ₀.1 Λ' (P μ₀)).roots.toFinset.finite_toSet.subset hsub)

/-- The monomial-exponential functions $x^s e^{\mu x}$ ($\mu \in \mathrm{range}(\Lambda_n)$,
$0 \le s < m_\mu$) form a $\mathbb{C}$-basis of $E_{\Lambda_n}$
(`main.tex` lines 167–170, 784–798). -/
noncomputable def monomExpBasis {n : ℕ} (Λ : Fin (n + 1) → ℂ) :
    Module.Basis (Σ μ : Set.range Λ, Fin (freqMult Λ μ.1)) ℂ (expPolySpace Λ) := by
  classical
  have : FiniteDimensional ℂ (expPolySpace Λ) := Module.Finite.of_basis (expPolyBasis Λ)
  have hcard : Fintype.card (Σ μ : Set.range Λ, Fin (freqMult Λ μ.1)) =
      Module.finrank ℂ (expPolySpace Λ) := by
    rw [finrank_expPolySpace, Fintype.card_sigma]
    simp only [Fintype.card_fin]
    have hsum_img : ∑ μ : Set.range Λ, freqMult Λ μ.1 =
        ∑ c ∈ Finset.univ.image Λ, (Finset.univ.filter fun j ↦ Λ j = c).card := by
      refine Finset.sum_bij (fun μ _ ↦ μ.1) (fun μ _ ↦ ?_) (fun a _ b _ h ↦ Subtype.ext h)
        (fun c hc ↦ ?_) (fun μ _ ↦ ?_)
      · obtain ⟨j, hj⟩ := μ.2
        exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hc
        exact ⟨⟨Λ j, ⟨j, rfl⟩⟩, Finset.mem_univ _, rfl⟩
      · simp only [freqMult]
    rw [hsum_img, ← Finset.card_eq_sum_card_image, Finset.card_fin]
  exact Module.Basis.mk (monomExpFun_linearIndependent Λ)
    ((monomExpFun_linearIndependent Λ).span_eq_top_of_card_eq_finrank' hcard).ge

@[simp]
theorem monomExpBasis_apply {n : ℕ} (Λ : Fin (n + 1) → ℂ)
    (idx : Σ μ : Set.range Λ, Fin (freqMult Λ μ.1)) (x : ℝ) :
    (monomExpBasis Λ idx : ℝ → ℂ) x = monomExpFun idx.1.1 idx.2.val x := by
  simp only [monomExpBasis, Module.Basis.mk_apply]

/-- Pure-exponential $\mathbb{C}$-basis $(e^{\lambda_0 x}, \dots, e^{\lambda_n x})$ of
$E_{\Lambda_n}$ when $\lambda_0, \dots, \lambda_n$ are pairwise distinct
(`main.tex` lines 164–167). -/
noncomputable def expBasisOfInjective {n : ℕ} {Λ : Fin (n + 1) → ℂ}
    (hΛ : Function.Injective Λ) :
    Module.Basis (Fin (n + 1)) ℂ (expPolySpace Λ) := by
  have hpos : ∀ j : Fin (n + 1), 0 < freqMult Λ (Λ j) := fun j ↦ by
    classical
    have hmult : freqMult Λ (Λ j) = (Finset.univ.filter fun i ↦ Λ i = Λ j).card := by
      simp only [freqMult]
    rw [hmult]
    exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩
  let v : Fin (n + 1) → expPolySpace Λ := fun j ↦
    ⟨fun x : ℝ ↦ Complex.exp (Λ j * (x : ℂ)), by
      have hmem := (monomExpFun_mem_expPolySpace_iff Λ (Λ j) 0).mpr (hpos j)
      have hfn : monomExpFun (Λ j) 0 = fun x : ℝ ↦ Complex.exp (Λ j * (x : ℂ)) :=
        funext (monomExpFun_zero_deg (Λ j))
      rwa [hfn] at hmem⟩
  have hli : LinearIndependent ℂ v := by
    let emb : Fin (n + 1) → Σ μ : Set.range Λ, Fin (freqMult Λ μ.1) :=
      fun j ↦ ⟨⟨Λ j, ⟨j, rfl⟩⟩, ⟨0, hpos j⟩⟩
    have hemb : Function.Injective emb := fun i j hij ↦ by
      have h1 := congrArg (fun p : Σ μ : Set.range Λ, Fin (freqMult Λ μ.1) ↦ p.1.1) hij
      exact hΛ h1
    have hv_eq : v = (fun idx : Σ μ : Set.range Λ, Fin (freqMult Λ μ.1) ↦
        (⟨monomExpFun idx.1.1 idx.2.val,
          (monomExpFun_mem_expPolySpace_iff Λ idx.1.1 idx.2.val).mpr idx.2.isLt⟩ :
            expPolySpace Λ)) ∘ emb := by
      ext j x
      simp [v, emb, monomExpFun]
    rw [hv_eq]
    exact (monomExpFun_linearIndependent Λ).comp emb hemb
  have : FiniteDimensional ℂ (expPolySpace Λ) := Module.Finite.of_basis (expPolyBasis Λ)
  have hcard : Fintype.card (Fin (n + 1)) = Module.finrank ℂ (expPolySpace Λ) := by
    rw [finrank_expPolySpace, Fintype.card_fin]
  exact Module.Basis.mk hli (hli.span_eq_top_of_card_eq_finrank' hcard).ge

@[simp]
theorem expBasisOfInjective_apply {n : ℕ} {Λ : Fin (n + 1) → ℂ}
    (hΛ : Function.Injective Λ) (j : Fin (n + 1)) (x : ℝ) :
    (expBasisOfInjective hΛ j : ℝ → ℂ) x = Complex.exp (Λ j * (x : ℂ)) := by
  simp only [expBasisOfInjective, Module.Basis.mk_apply]

/-- When $\lambda_0, \dots, \lambda_n$ are pairwise distinct, $E_{\Lambda_n}$ equals the
$\mathbb{C}$-linear span of the functions $e^{\lambda_0 x}, \dots, e^{\lambda_n x}$
(`main.tex` lines 164–167). -/
theorem mem_expPolySpace_iff_mem_span_exp {n : ℕ} {Λ : Fin (n + 1) → ℂ}
    (hΛ : Function.Injective Λ) (f : ℝ → ℂ) :
    f ∈ expPolySpace Λ ↔
      f ∈ Submodule.span ℂ
        (Set.range fun j : Fin (n + 1) ↦ fun x : ℝ ↦ Complex.exp (Λ j * (x : ℂ))) := by
  constructor
  · intro hf
    let u : expPolySpace Λ := ⟨f, hf⟩
    have hu := ((expBasisOfInjective hΛ).sum_repr u).symm
    have hf_eq : f = ∑ j : Fin (n + 1),
        (expBasisOfInjective hΛ).repr u j • fun x : ℝ ↦ Complex.exp (Λ j * (x : ℂ)) := by
      ext x
      have hx : f x =
          ((∑ j : Fin (n + 1), (expBasisOfInjective hΛ).repr u j • expBasisOfInjective hΛ j :
            expPolySpace Λ) : ℝ → ℂ) x :=
        congrArg (fun w : expPolySpace Λ ↦ (w : ℝ → ℂ) x) hu
      simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
        smul_eq_mul, expBasisOfInjective_apply] at hx ⊢
      exact hx
    rw [hf_eq]
    refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨j, rfl⟩
  · refine Submodule.span_induction ?_ (expPolySpace Λ).zero_mem
      (fun _ _ _ _ ↦ (expPolySpace Λ).add_mem) (fun c _ _ ↦ (expPolySpace Λ).smul_mem c)
    rintro _ ⟨j, rfl⟩
    dsimp only
    have hfn : (fun x : ℝ ↦ Complex.exp (Λ j * (x : ℂ))) = expBasisOfInjective hΛ j :=
      funext fun x ↦ (expBasisOfInjective_apply hΛ j x).symm
    rw [hfn]
    exact (expBasisOfInjective hΛ j).2

end MonomExpBasis

end Papers.arxiv_2409_18136
