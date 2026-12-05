module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Sowa, J. Fransson, "Nonlocal coherent
   states in an infinite array of boson sites", arXiv:2412.05991 (v1),
   https://arxiv.org/abs/2412.05991. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.NumberTheory.LSeries.Convolution
public import Papers.arxiv_2412_05991.CollectiveOperators
public import Papers.arxiv_2412_05991.CollectiveOperatorSectors
public import Papers.arxiv_2412_05991.CompositeOperators
public import Papers.arxiv_2412_05991.FourierTorusDuality
public import Papers.arxiv_2412_05991.GeneralizedNcsSpectrum
public import Papers.arxiv_2412_05991.NonlocalCoherentStates
public import Papers.arxiv_2412_05991.NumberTheoreticSeries
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.AdjointComp

import PaperLib.Analysis.UnboundedOperator.Friedrichs
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Dirichlet-Ring Bosonic Operators, Fourier-Dual NCS Factorization, and Phase States

Formalizes Subsections 4.3, 5.2, and 5.3 of `arXiv:2412.05991v1` (lines 715–745 and 792–865)
under standard Lean axioms:

* Fourier-dual nonlocal coherent state expansion and finite-prime
  product factorization in $L^2(\mathbb{T}^\omega, d\vec{\mu})$.
* Phase-shifted nonlocal coherent states `phaseNcs s μ := phaseUnitary μ (ncs s)`, simultaneous
  $\hat{a}_n$-eigenstate equations, and $\vec{\mu}$-independent Wick-ordered polynomial
  expectations.
* Dirichlet-ring representation via composite annihilation operators, Dirichlet-convolution
  composition law, eigenstate identities on $|s\rangle$ and $|s, \vec{\mu}\rangle$, interaction
  expectations, and essential self-adjointness of finite uniform-sector Dirichlet/Wick Hamiltonians
  and the collective interaction $C_s^\dagger C_s$.
-/

public section

noncomputable section

open Complex Filter Finset MeasureTheory Submodule
open scoped ComplexConjugate ENNReal InnerProductSpace LSeries.notation LinearPMap NNReal Topology

namespace Papers.arxiv_2412_05991

/-! ### Helper arithmetic and domain bounds -/

private lemma star_pnat_cpow_neg' (k : ℕ+) (s : ℂ) :
    star ((k : ℂ) ^ (-s)) = (k : ℂ) ^ (-star s) := by
  have harg : ((k : ℝ) : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg _)]; exact Real.pi_ne_zero.symm
  symm
  rw [← Complex.ofReal_natCast, Complex.star_def, ← map_neg, Complex.cpow_conj _ _ harg,
    Complex.conj_ofReal]

private lemma pnat_cpow_neg_mul (m n : ℕ+) (s : ℂ) :
    ((m * n : ℕ+) : ℂ) ^ (-s) = (m : ℂ) ^ (-s) * (n : ℂ) ^ (-s) := by
  rw [PNat.mul_coe, Nat.cast_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
    Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)]

private lemma pnat_pow_cpow_neg_eq_mul (p : Nat.Primes) (n : ℕ) (s : ℂ) :
    (((p : ℕ+) ^ n : ℕ+) : ℂ) ^ (-s) = (p : ℂ) ^ (-((n : ℂ) * s)) := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.prop.ne_zero
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, pnat_cpow_neg_mul, ih, Nat.cast_add, Nat.cast_one, add_mul, one_mul, neg_add,
        Complex.cpow_add _ _ hp]; rfl

private lemma pnat_pow_cpow_neg' (n : ℕ+) (m : ℕ) (s : ℂ) :
    ((n ^ m : ℕ+) : ℂ) ^ (-s) = ((n : ℂ) ^ (-s)) ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, pnat_cpow_neg_mul, ih, pow_succ]

private lemma divExact_mul_right' (k n : ℕ+) : PNat.divExact (k * n) n = k :=
  mul_left_cancel (a := n) ((PNat.mul_div_exact (dvd_mul_left n k)).trans (mul_comm k n))

private lemma divExact_one_pnat (k : ℕ+) : PNat.divExact k 1 = k :=
  (one_mul _).symm.trans (PNat.mul_div_exact (one_dvd k))

/-- Finite set of positive divisors of $m \in \mathbb{N}_+$. -/
def pnatDivisors (m : ℕ+) : Finset ℕ+ :=
  (m : ℕ).divisors.preimage PNat.val PNat.coe_injective.injOn

@[simp] theorem mem_pnatDivisors_iff {k m : ℕ+} : k ∈ pnatDivisors m ↔ k ∣ m := by
  simp only [pnatDivisors, Finset.mem_preimage, Nat.mem_divisors, m.ne_zero, ne_eq,
    not_false_eq_true, and_true, PNat.dvd_iff]

/-! ### Part 1: Fourier-dual nonlocal coherent states and infinite-product factorization -/

/-- Fourier-dual expansion of the nonlocal coherent state $|s\rangle$ in
$L^2(\mathbb{T}^\omega, d\vec{\mu})$ for $\mathrm{Re}(s) > 1/2$. -/
theorem hasSum_bosonFourier_ncs {s : ℂ} (hs : 1 / 2 < s.re) :
    HasSum (fun k : ℕ+ ↦
        ((Real.exp (-Real.primeZeta (2 * s.re) / 2) : ℂ) *
          ((k : ℂ) ^ (-s) / (factWeight k : ℂ))) • torusCharLp (pnatToQPos k))
      (bosonFourier (ncs s) : Lp ℂ 2 torusMeasure) :=
  (hasSum_bosonFourier (ncs s)).congr_fun fun k ↦ by rw [ncs_apply hs k]

/-- Absolute uniform summability of the single-prime factor series
$\sum_{n=0}^\infty \frac{p^{-ns}}{\sqrt{n!}} e^{2\pi i n \mu_p}$ in
$C(\mathbb{T}^\omega, \mathbb{C})$ for every $s \in \mathbb{C}$. -/
theorem summable_norm_ncsTorusPrimeFactor (s : ℂ) (p : Nat.Primes) :
    Summable (fun n : ℕ ↦
      ‖((p : ℂ) ^ (-((n : ℂ) * s)) / ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ)) •
        torusChar (pnatToQPos ((p : ℕ+) ^ n))‖) := by
  let r : ℝ := (p : ℝ) ^ (-s.re)
  let R : ℝ := max 1 r
  have hR1 : 1 ≤ R := le_max_left 1 r
  have hr_le : r ≤ R := le_max_right 1 r
  have hr_nonneg : 0 ≤ r := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hsqrt_le : ∀ n : ℕ, ((n / 2).factorial : ℝ) ≤ Real.sqrt (n.factorial : ℝ) := fun n ↦ by
    have h2 : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
    have hch := Nat.choose_mul_factorial_mul_factorial (by omega : n / 2 ≤ 2 * (n / 2))
    rw [show 2 * (n / 2) - n / 2 = n / 2 by omega] at hch
    have hpos_ch : 1 ≤ (2 * (n / 2)).choose (n / 2) :=
      Nat.choose_pos (by omega : n / 2 ≤ 2 * (n / 2))
    have hfac_le : (n / 2).factorial ^ 2 ≤ n.factorial := by
      have h1 : (n / 2).factorial * (n / 2).factorial ≤
          (2 * (n / 2)).choose (n / 2) * (n / 2).factorial * (n / 2).factorial := by
        simpa [mul_assoc] using Nat.mul_le_mul_right ((n / 2).factorial * (n / 2).factorial) hpos_ch
      rw [sq]; exact h1.trans (hch ▸ Nat.factorial_le h2)
    exact (Real.le_sqrt_of_sq_le (by exact_mod_cast hfac_le))
  have hexp : Summable (fun m : ℕ ↦ R * ((R ^ 2) ^ m / (m.factorial : ℝ))) := by
    have h := NormedSpace.expSeries_div_hasSum_exp (R ^ 2)
    exact h.summable.mul_left R
  have heven : Summable (fun n : ℕ ↦
      if Even n then R * ((R ^ 2) ^ (n / 2) / ((n / 2).factorial : ℝ)) else 0) := by
    have hinj : Function.Injective (fun m : ℕ ↦ 2 * m) := fun _ _ h ↦ by dsimp at h; omega
    rw [← hinj.summable_iff fun n hn ↦ ite_eq_right fun hev ↦ hn <| by
      obtain ⟨m, rfl⟩ := hev; exact ⟨m, by dsimp; omega⟩]
    exact hexp.congr fun m ↦ by simp
  have hodd : Summable (fun n : ℕ ↦
      if ¬ Even n then R * ((R ^ 2) ^ (n / 2) / ((n / 2).factorial : ℝ)) else 0) := by
    have hinj : Function.Injective (fun m : ℕ ↦ 2 * m + 1) := fun _ _ h ↦ by dsimp at h; omega
    rw [← hinj.summable_iff fun n hn ↦ ite_eq_right fun hnev ↦ hn <| by
      obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp hnev; exact ⟨m, rfl⟩]
    exact hexp.congr fun m ↦ by
      rw [Function.comp_apply, ite_eq_left (by simp : ¬ Even (2 * m + 1)),
        show (2 * m + 1) / 2 = m by omega]
  have hdom : Summable (fun n : ℕ ↦ R * ((R ^ 2) ^ (n / 2) / ((n / 2).factorial : ℝ))) :=
    (heven.add hodd).congr fun n ↦ by by_cases hn : Even n <;> simp [hn]
  refine hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  have hchi : ‖torusChar (pnatToQPos ((p : ℕ+) ^ n))‖ ≤ 1 :=
    (ContinuousMap.norm_le _ zero_le_one).mpr fun μ ↦ (norm_torusChar_apply _ μ).le
  have hcoeff : ‖(p : ℂ) ^ (-((n : ℂ) * s)) / ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ)‖ ≤
      R * ((R ^ 2) ^ (n / 2) / ((n / 2).factorial : ℝ)) := by
    rw [← pnat_pow_cpow_neg_eq_mul, pnat_pow_cpow_neg', norm_div, norm_pow,
      Nat.Primes.coe_pnat_nat, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr p.prop.pos), Complex.neg_re,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hnum : r ^ n ≤ R * (R ^ 2) ^ (n / 2) := by
      have hn_le : n ≤ 2 * (n / 2) + 1 := by omega
      calc r ^ n ≤ R ^ n := pow_le_pow_left₀ hr_nonneg hr_le n
        _ ≤ R ^ (2 * (n / 2) + 1) := pow_le_pow_right₀ hR1 hn_le
        _ = R * (R ^ 2) ^ (n / 2) := by rw [pow_succ', pow_mul]
    have hdiv : r ^ n / Real.sqrt (n.factorial : ℝ) ≤
        (R * (R ^ 2) ^ (n / 2)) / ((n / 2).factorial : ℝ) :=
      div_le_div₀ (by positivity) hnum (Nat.cast_pos.mpr (Nat.factorial_pos _)) (hsqrt_le n)
    simpa [mul_div_assoc] using hdiv
  calc ‖((p : ℂ) ^ (-((n : ℂ) * s)) / ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ)) •
          torusChar (pnatToQPos ((p : ℕ+) ^ n))‖
    _ = ‖(p : ℂ) ^ (-((n : ℂ) * s)) / ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ)‖ *
          ‖torusChar (pnatToQPos ((p : ℕ+) ^ n))‖ := norm_smul _ _
    _ ≤ ‖(p : ℂ) ^ (-((n : ℂ) * s)) / ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ)‖ * 1 :=
        mul_le_mul_of_nonneg_left hchi (norm_nonneg _)
    _ ≤ R * ((R ^ 2) ^ (n / 2) / ((n / 2).factorial : ℝ)) := by simpa using hcoeff

/-- Geometric upper bound on the single-prime factor norms when $\mathrm{Re}(s) > 0$. -/
theorem summable_ncsTorusPrimeFactor_of_re_pos {s : ℂ} (hs : 0 < s.re) (p : Nat.Primes) :
    Summable (fun n : ℕ ↦ ((p : ℝ) ^ (-s.re)) ^ n) := by
  refine summable_geometric_of_lt_one (Real.rpow_nonneg (Nat.cast_nonneg _) _) ?_
  rw [Real.rpow_neg (Nat.cast_nonneg _)]
  exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by exact_mod_cast p.prop.one_lt) hs)

/-- Single-prime continuous torus factor $\sum_{n=0}^\infty \frac{p^{-ns}}{\sqrt{n!}}
e^{2\pi i n \mu_p} \in C(\mathbb{T}^\omega, \mathbb{C})$ in `\label{the_s_factorized}`. -/
def ncsTorusPrimeFactor (s : ℂ) (p : Nat.Primes) : C(PrimeTorus, ℂ) :=
  ∑' n : ℕ,
    ((p : ℂ) ^ (-((n : ℂ) * s)) / ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ)) •
      torusChar (pnatToQPos ((p : ℕ+) ^ n))

/-- Norm-convergent series representation of `ncsTorusPrimeFactor s p` in
$C(\mathbb{T}^\omega, \mathbb{C})$. -/
theorem hasSum_ncsTorusPrimeFactor (s : ℂ) (p : Nat.Primes) :
    HasSum (fun n : ℕ ↦
        ((p : ℂ) ^ (-((n : ℂ) * s)) / ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ)) •
          torusChar (pnatToQPos ((p : ℕ+) ^ n)))
      (ncsTorusPrimeFactor s p) :=
  (summable_norm_ncsTorusPrimeFactor s p).of_norm.hasSum

/-- Pointwise evaluation of `ncsTorusPrimeFactor s p` at $\vec{\mu} \in \mathbb{T}^\omega$. -/
theorem ncsTorusPrimeFactor_apply (s : ℂ) (p : Nat.Primes) (μ : PrimeTorus) :
    ncsTorusPrimeFactor s p μ = ∑' n : ℕ,
      ((p : ℂ) ^ (-((n : ℂ) * s)) / ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ)) *
        torusChar (pnatToQPos ((p : ℕ+) ^ n)) μ := by
  let ev : C(PrimeTorus, ℂ) →L[ℂ] ℂ := ContinuousMap.evalCLM ℂ μ
  change ev (ncsTorusPrimeFactor s p) = _
  rw [ncsTorusPrimeFactor, ev.map_tsum (summable_norm_ncsTorusPrimeFactor s p).of_norm]
  exact tsum_congr fun n ↦ by simp [ev]

private lemma primeFactorFinset_one : primeFactorFinset 1 = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦
    p.prop.ne_one (Nat.dvd_one.mp (PNat.dvd_iff.mp (mem_primeFactorFinset_iff.mp hp)))

private lemma primeFactorFinset_subset_empty_iff {k : ℕ+} :
    primeFactorFinset k ⊆ (∅ : Finset Nat.Primes) ↔ k = 1 := by
  refine ⟨fun h ↦ by_contra fun hk1 ↦ ?_, fun h ↦ by subst h; rw [primeFactorFinset_one]⟩
  have h1 : 1 < (k : ℕ) := lt_of_le_of_ne k.pos (fun heq ↦ hk1 (PNat.coe_injective heq.symm))
  let p : Nat.Primes := ⟨(k : ℕ).minFac, Nat.minFac_prime h1.ne'⟩
  have hp : p ∈ primeFactorFinset k :=
    mem_primeFactorFinset_iff.mpr (PNat.dvd_iff.mpr (Nat.minFac_dvd (k : ℕ)))
  exact Finset.notMem_empty p (h hp)

private lemma primeInsert_mem {p : Nat.Primes} {F : Finset Nat.Primes} (n : ℕ)
    {k : ℕ+} (hk : primeFactorFinset k ⊆ F) :
    primeFactorFinset ((p : ℕ+) ^ n * k) ⊆ insert p F := by
  intro q hq
  rw [mem_primeFactorFinset_iff, PNat.dvd_iff, PNat.mul_coe, PNat.pow_coe,
    Nat.Primes.coe_pnat_nat] at hq
  rcases q.prop.dvd_mul.mp hq with hqp | hqk
  · have hq_dvd_p : (q : ℕ) ∣ (p : ℕ) := q.prop.dvd_of_dvd_pow hqp
    have hqp_eq : q = p := Subtype.ext ((p.prop.eq_one_or_self_of_dvd q hq_dvd_p).resolve_left
      q.prop.ne_one)
    exact hqp_eq ▸ Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (hk (mem_primeFactorFinset_iff.mpr (PNat.dvd_iff.mpr hqk)))

private lemma primeInsert_inv_mem {p : Nat.Primes} {F : Finset Nat.Primes} {m : ℕ+}
    (hm : primeFactorFinset m ⊆ insert p F) :
    primeFactorFinset (PNat.divExact m ((p : ℕ+) ^ primeExp p m)) ⊆ F := by
  have hdvd : (p : ℕ+) ^ primeExp p m ∣ m := by
    rw [PNat.dvd_iff, PNat.pow_coe, Nat.Primes.coe_pnat_nat]
    exact Nat.ordProj_dvd (m : ℕ) p
  intro q hq
  have hk_eq : (p : ℕ+) ^ primeExp p m * PNat.divExact m ((p : ℕ+) ^ primeExp p m) = m :=
    PNat.mul_div_exact hdvd
  have hqm : q ∈ primeFactorFinset m := by
    rw [mem_primeFactorFinset_iff] at hq ⊢
    exact hq.trans ⟨(p : ℕ+) ^ primeExp p m, by rw [mul_comm, hk_eq]⟩
  rcases Finset.mem_insert.mp (hm hqm) with rfl | hqF
  · exfalso
    have he1 := congrArg (primeExp q) hk_eq
    rw [primeExp_mul, primeExp_prime_pow, ite_eq_left rfl] at he1
    have hpos := primeExp_pos_of_dvd (mem_primeFactorFinset_iff.mp hq)
    omega
  · exact hqF

private def primeInsertEquiv (p : Nat.Primes) {F : Finset Nat.Primes} (hp : p ∉ F) :
    ℕ × {k : ℕ+ // primeFactorFinset k ⊆ F} ≃
      {m : ℕ+ // primeFactorFinset m ⊆ insert p F} where
  toFun nk := ⟨(p : ℕ+) ^ nk.1 * nk.2.1, primeInsert_mem nk.1 nk.2.2⟩
  invFun m :=
    let n := primeExp p m.1
    ⟨n, ⟨PNat.divExact m.1 ((p : ℕ+) ^ n), primeInsert_inv_mem m.2⟩⟩
  left_inv nk := by
    rcases nk with ⟨n, k⟩
    have hnot : ¬ (p : ℕ+) ∣ k.1 := fun hpk ↦ hp (k.2 (mem_primeFactorFinset_iff.mpr hpk))
    have hexp : primeExp p ((p : ℕ+) ^ n * k.1) = n := by
      rw [primeExp_mul, primeExp_prime_pow, ite_eq_left rfl,
        primeExp_eq_zero_of_not_dvd hnot, add_zero]
    refine Prod.ext hexp (Subtype.ext ?_)
    dsimp only
    rw [hexp]
    exact mul_left_cancel (PNat.mul_div_exact (dvd_mul_right ((p : ℕ+) ^ n) k.1))
  right_inv m := Subtype.ext (PNat.mul_div_exact (by
    rw [PNat.dvd_iff, PNat.pow_coe, Nat.Primes.coe_pnat_nat]
    exact Nat.ordProj_dvd (m.1 : ℕ) p))

private def ncsTorusTerm (s : ℂ) (F : Finset Nat.Primes) (k : ℕ+) : C(PrimeTorus, ℂ) :=
  if primeFactorFinset k ⊆ F then
    ((k : ℂ) ^ (-s) / (factWeight k : ℂ)) • torusChar (pnatToQPos k)
  else 0

private lemma hasSum_finset_prod_ncsTorusPrimeFactor_aux (s : ℂ) (F : Finset Nat.Primes) :
    Summable (fun k : ℕ+ ↦ ‖ncsTorusTerm s F k‖) ∧
      HasSum (ncsTorusTerm s F) (∏ p ∈ F, ncsTorusPrimeFactor s p) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
      refine ⟨?_, ?_⟩
      · refine summable_of_ne_finset_zero (s := {1}) fun k hk ↦ ?_
        rw [Finset.mem_singleton] at hk
        dsimp only [ncsTorusTerm]
        rw [ite_eq_right (primeFactorFinset_subset_empty_iff.not.mpr hk), norm_zero]
      · refine (hasSum_ite_eq (1 : ℕ+) (1 : C(PrimeTorus, ℂ))).congr_fun fun k ↦ ?_
        dsimp only [ncsTorusTerm]
        by_cases hk : k = 1
        · subst hk; simp [primeFactorFinset_subset_empty_iff.mpr rfl]
        · rw [ite_eq_right (primeFactorFinset_subset_empty_iff.not.mpr hk),
            ite_eq_right hk]
  | @insert p F hp ih =>
      rcases ih with ⟨ih_norm, ih_sum⟩
      let termP : ℕ → C(PrimeTorus, ℂ) := fun n ↦
        ((p : ℂ) ^ (-((n : ℂ) * s)) / ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ)) •
          torusChar (pnatToQPos ((p : ℕ+) ^ n))
      have hP_norm : Summable (fun n : ℕ ↦ ‖termP n‖) :=
        summable_norm_ncsTorusPrimeFactor s p
      have hprod_norm : Summable (fun nk : ℕ × ℕ+ ↦ ‖termP nk.1 * ncsTorusTerm s F nk.2‖) :=
        hP_norm.mul_norm ih_norm
      have hprod_sum : HasSum (fun nk : ℕ × ℕ+ ↦ termP nk.1 * ncsTorusTerm s F nk.2)
          (∏ q ∈ insert p F, ncsTorusPrimeFactor s q) := by
        rw [Finset.prod_insert hp]
        exact (hasSum_ncsTorusPrimeFactor s p).mul ih_sum hprod_norm.of_norm
      let A := {k : ℕ+ // primeFactorFinset k ⊆ F}
      let B := {m : ℕ+ // primeFactorFinset m ⊆ insert p F}
      let e : ℕ × A ≃ B := primeInsertEquiv p hp
      have hterm_eq : ∀ (n : ℕ) (k : A),
          termP n * ncsTorusTerm s F k.1 = ncsTorusTerm s (insert p F) (e (n, k)).1 := fun n k ↦ by
        have hnot : ¬ (p : ℕ+) ∣ k.1 := fun hpk ↦ hp (k.2 (mem_primeFactorFinset_iff.mpr hpk))
        have hcop : Nat.Coprime (((p : ℕ+) ^ n : ℕ+) : ℕ) (k.1 : ℕ) := by
          rw [PNat.pow_coe, Nat.Primes.coe_pnat_nat]
          exact (p.prop.coprime_iff_not_dvd.mpr fun h ↦ hnot (PNat.dvd_iff.mpr h)).pow_left n
        dsimp only [termP, ncsTorusTerm, e, primeInsertEquiv, Equiv.coe_fn_mk]
        rw [ite_eq_left k.2, ite_eq_left (primeInsert_mem n k.2), smul_mul_smul_comm,
          pnat_cpow_neg_mul, pnat_pow_cpow_neg_eq_mul, factWeight_mul_of_coprime hcop,
          factWeight_prime_pow, Complex.ofReal_mul, div_mul_div_comm, map_mul, torusChar_mul]
      have ih_sub_norm : Summable (fun k : A ↦ ‖ncsTorusTerm s F k.1‖) :=
        ih_norm.comp_injective Subtype.coe_injective
      have hprod_sub_norm :
          Summable (fun x : ℕ × A ↦ ‖termP x.1 * ncsTorusTerm s F x.2.1‖) :=
        @Summable.mul_norm _ _ _ _ termP (fun k : A ↦ ncsTorusTerm s F k.1) hP_norm ih_sub_norm
      have hprod_sub_sum : HasSum (fun x : ℕ × A ↦ termP x.1 * ncsTorusTerm s F x.2.1)
          (∏ q ∈ insert p F, ncsTorusPrimeFactor s q) := by
        have hg : Function.Injective (fun x : ℕ × A ↦ (x.1, x.2.1)) := fun a b h ↦ by
          rcases Prod.mk.inj h with ⟨h1, h2⟩; exact Prod.ext h1 (Subtype.ext h2)
        refine (hg.hasSum_iff (f := fun nk : ℕ × ℕ+ ↦ termP nk.1 * ncsTorusTerm s F nk.2)
          fun ⟨n, k⟩ hnot ↦ ?_).mpr hprod_sum
        have hnotF : ¬ primeFactorFinset k ⊆ F := fun hF ↦ hnot ⟨⟨n, ⟨k, hF⟩⟩, rfl⟩
        dsimp only [ncsTorusTerm]
        rw [ite_eq_right hnotF, mul_zero]
      have hB_norm : Summable (fun m : B ↦ ‖ncsTorusTerm s (insert p F) m.1‖) := by
        rw [← e.summable_iff]
        exact hprod_sub_norm.congr fun ⟨n, k⟩ ↦ congrArg norm (hterm_eq n k)
      have hB_sum : HasSum (fun m : B ↦ ncsTorusTerm s (insert p F) m.1)
          (∏ q ∈ insert p F, ncsTorusPrimeFactor s q) := by
        rw [← e.hasSum_iff]
        exact hprod_sub_sum.congr_fun fun ⟨n, k⟩ ↦ (hterm_eq n k).symm
      have hIns_norm : Summable (fun m : ℕ+ ↦ ‖ncsTorusTerm s (insert p F) m‖) :=
        (Subtype.coe_injective.summable_iff
          (f := fun m : ℕ+ ↦ ‖ncsTorusTerm s (insert p F) m‖) fun m hm ↦ by
          have hnot : ¬ primeFactorFinset m ⊆ insert p F := fun h ↦ hm ⟨⟨m, h⟩, rfl⟩
          dsimp only [ncsTorusTerm]; rw [ite_eq_right hnot, norm_zero]).mp hB_norm
      have hIns_sum : HasSum (ncsTorusTerm s (insert p F))
          (∏ q ∈ insert p F, ncsTorusPrimeFactor s q) :=
        (Subtype.coe_injective.hasSum_iff fun m hm ↦ by
          have hnot : ¬ primeFactorFinset m ⊆ insert p F := fun h ↦ hm ⟨⟨m, h⟩, rfl⟩
          dsimp only [ncsTorusTerm]; rw [ite_eq_right hnot]).mp hB_sum
      exact ⟨hIns_norm, hIns_sum⟩

/-- Finite-prime product expansion of `∏ p ∈ F, ncsTorusPrimeFactor s p` in
$C(\mathbb{T}^\omega, \mathbb{C})$. -/
theorem hasSum_finset_prod_ncsTorusPrimeFactor (s : ℂ) (F : Finset Nat.Primes) :
    HasSum (fun k : ℕ+ ↦
        if primeFactorFinset k ⊆ F then
          ((k : ℂ) ^ (-s) / (factWeight k : ℂ)) • torusChar (pnatToQPos k)
        else 0)
      (∏ p ∈ F, ncsTorusPrimeFactor s p) :=
  (hasSum_finset_prod_ncsTorusPrimeFactor_aux s F).2

/-- Cutoff nonlocal coherent state supported on positive integers whose prime factors lie in
$F \subset \mathrm{Primes}$. -/
def cutoffNcs (s : ℂ) (F : Finset Nat.Primes) : BosonFock :=
  ⟨fun k : ℕ+ ↦ if primeFactorFinset k ⊆ F then ncs s k else 0, memℓp_gen <| by
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    exact (summable_lp_norm_sq (ncs s)).of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun k ↦ by
      split_ifs <;> simp⟩

@[simp] theorem cutoffNcs_apply (s : ℂ) (F : Finset Nat.Primes) (k : ℕ+) :
    cutoffNcs s F k = if primeFactorFinset k ⊆ F then ncs s k else 0 := by rfl

/-- Fourier transform of the prime-cutoff state equals the finite product of prime factors in
$L^2(\mathbb{T}^\omega, d\vec{\mu})$. -/
theorem bosonFourier_cutoffNcs {s : ℂ} (hs : 1 / 2 < s.re) (F : Finset Nat.Primes) :
    (bosonFourier (cutoffNcs s F) : Lp ℂ 2 torusMeasure) =
      (((Real.exp (-Real.primeZeta (2 * s.re) / 2) : ℂ) •
          ∏ p ∈ F, ncsTorusPrimeFactor s p).toLp 2 torusMeasure ℂ) := by
  let toLpMap : C(PrimeTorus, ℂ) →L[ℂ] Lp ℂ 2 torusMeasure :=
    ContinuousMap.toLp 2 torusMeasure ℂ
  have hL := ((hasSum_finset_prod_ncsTorusPrimeFactor s F).const_smul
    (Real.exp (-Real.primeZeta (2 * s.re) / 2) : ℂ)).mapL toLpMap
  refine (hasSum_bosonFourier (cutoffNcs s F)).unique (hL.congr_fun fun k ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [cutoffNcs_apply]
  split_ifs with hk
  · rw [ncs_apply hs k, map_smul, map_smul, ← torusCharLp_def, smul_smul]
  · simp

/-- Infinite-product factorization `\label{the_s_factorized}`: in
$L^2(\mathbb{T}^\omega, d\vec{\mu})$,
$e^{-P_1(2\sigma)/2} \prod_{p \in F} \sum_{n=0}^\infty \frac{p^{-ns}}{\sqrt{n!}} e^{2\pi i n\mu_p}$
converges unconditionally as $F \to \mathrm{atTop}$ to `bosonFourier (ncs s)`. -/
theorem tendsto_finset_prod_ncsTorusPrimeFactor_lp {s : ℂ} (hs : 1 / 2 < s.re) :
    Tendsto (fun F : Finset Nat.Primes ↦
        (((Real.exp (-Real.primeZeta (2 * s.re) / 2) : ℂ) •
            ∏ p ∈ F, ncsTorusPrimeFactor s p).toLp 2 torusMeasure ℂ))
      atTop (𝓝 (bosonFourier (ncs s) : Lp ℂ 2 torusMeasure)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hsum := (summable_lp_norm_sq (ncs s)).hasSum
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp hsum (ε ^ 2) (sq_pos_of_pos hε)
  let F₀ : Finset Nat.Primes := K₀.biUnion primeFactorFinset
  refine ⟨F₀, fun F hF ↦ ?_⟩
  rw [← bosonFourier_cutoffNcs hs F, dist_eq_norm, ← Submodule.coe_sub, Submodule.norm_coe,
    ← map_sub, bosonFourier.norm_map]
  have hsub_sq : ‖cutoffNcs s F - ncs s‖ ^ 2 < ε ^ 2 := by
    have hn := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (cutoffNcs s F - ncs s)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hn
    have hterm : (fun k : ℕ+ ↦ ‖(cutoffNcs s F - ncs s) k‖ ^ 2) =
        fun k : ℕ+ ↦ if primeFactorFinset k ⊆ F then 0 else ‖ncs s k‖ ^ 2 := by
      ext k; rw [lp.coeFn_sub, Pi.sub_apply, cutoffNcs_apply]
      split_ifs <;> simp
    have hle_K₀ : ∀ k : ℕ+, (if primeFactorFinset k ⊆ F then 0 else ‖ncs s k‖ ^ 2) ≤
        if k ∈ K₀ then 0 else ‖ncs s k‖ ^ 2 := fun k ↦ by
      by_cases hk0 : k ∈ K₀
      · have hkF : primeFactorFinset k ⊆ F := (Finset.subset_biUnion_of_mem _ hk0).trans hF
        simp [hk0, hkF]
      · split_ifs <;> simp
    have hsum_tail : Summable (fun k : ℕ+ ↦ if k ∈ K₀ then 0 else ‖ncs s k‖ ^ 2) :=
      (summable_lp_norm_sq (ncs s)).of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
        fun k ↦ by split_ifs <;> simp
    have htsum_tail : ∑' k : ℕ+, (if k ∈ K₀ then 0 else ‖ncs s k‖ ^ 2) =
        (∑' k : ℕ+, ‖ncs s k‖ ^ 2) - ∑ k ∈ K₀, ‖ncs s k‖ ^ 2 := by
      have hsplit := hsum_tail.tsum_add (summable_of_ne_finset_zero (s := K₀) (f := fun k ↦
        if k ∈ K₀ then ‖ncs s k‖ ^ 2 else 0) fun k hk ↦ ite_eq_right hk)
      have hadd : (fun k : ℕ+ ↦ (if k ∈ K₀ then 0 else ‖ncs s k‖ ^ 2) +
          (if k ∈ K₀ then ‖ncs s k‖ ^ 2 else 0)) = fun k : ℕ+ ↦ ‖ncs s k‖ ^ 2 := by
        ext k; split_ifs <;> ring
      have hfin : (∑' k : ℕ+, if k ∈ K₀ then ‖ncs s k‖ ^ 2 else 0) = ∑ k ∈ K₀, ‖ncs s k‖ ^ 2 := by
        rw [tsum_eq_sum (s := K₀) fun k hk ↦ ite_eq_right hk]
        exact Finset.sum_congr rfl fun k hk ↦ ite_eq_left hk
      rw [hadd, hfin] at hsplit; linarith
    have hdist : ‖(∑ k ∈ K₀, ‖ncs s k‖ ^ 2) - ∑' k : ℕ+, ‖ncs s k‖ ^ 2‖ < ε ^ 2 := by
      simpa [Real.dist_eq, hsum.tsum_eq] using hK₀ K₀ le_rfl
    have hlt_eps : (∑' k : ℕ+, ‖ncs s k‖ ^ 2) - ∑ k ∈ K₀, ‖ncs s k‖ ^ 2 < ε ^ 2 := by
      rw [Real.norm_eq_abs, abs_sub_comm] at hdist; exact (abs_lt.mp hdist).2
    rw [hn, hterm]
    exact (Summable.tsum_le_tsum hle_K₀ (summable_lp_norm_sq _ |> fun h ↦ by
      simpa only [← hterm] using h) hsum_tail).trans_lt (htsum_tail ▸ hlt_eps)
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hsub_sq

/-! ### Part 2: First generalized NCS `phaseNcs` and Wick expectations -/

/-- First generalized nonlocal coherent state $|s, \vec{\mu}\rangle := U_{\vec{\mu}} |s\rangle$. -/
def phaseNcs (s : ℂ) (μ : PrimeTorus) : BosonFock :=
  phaseUnitary μ (ncs s)

theorem phaseNcs_def (s : ℂ) (μ : PrimeTorus) :
    phaseNcs s μ = phaseUnitary μ (ncs s) := by rfl

theorem phaseNcs_eq_polarNcs_one {s : ℂ} (hs : 1 / 2 < s.re) (μ : PrimeTorus) :
    phaseNcs s μ = polarNcs s 1 μ :=
  (polarNcs_one hs μ).symm

@[simp] theorem phaseNcs_apply {s : ℂ} (hs : 1 / 2 < s.re) (μ : PrimeTorus) (k : ℕ+) :
    phaseNcs s μ k = (Real.exp (-Real.primeZeta (2 * s.re) / 2) : ℂ) *
      ((k : ℂ) ^ (-s) / (factWeight k : ℂ)) * torusChar (pnatToQPos k) μ := by
  rw [phaseNcs_def, phaseUnitary_apply, ncs_apply hs k]; ring

theorem norm_phaseNcs {s : ℂ} (hs : 1 / 2 < s.re) (μ : PrimeTorus) :
    ‖phaseNcs s μ‖ = 1 := by
  rw [phaseNcs_def, LinearIsometryEquiv.norm_map, norm_ncs hs]

@[simp] theorem phaseNcs_zero (s : ℂ) : phaseNcs s 0 = ncs s := by
  simp [phaseNcs_def]

/-- Norm-convergent Fock-basis expansion of $|s, \vec{\mu}\rangle$. -/
theorem hasSum_phaseNcs {s : ℂ} (hs : 1 / 2 < s.re) (μ : PrimeTorus) :
    HasSum (fun k : ℕ+ ↦ ((Real.exp (-Real.primeZeta (2 * s.re) / 2) : ℂ) *
        ((k : ℂ) ^ (-s) / (factWeight k : ℂ)) * torusChar (pnatToQPos k) μ) • ket k)
      (phaseNcs s μ) :=
  (hasSum_ket_repr (phaseNcs s μ)).congr_fun fun k ↦ by rw [phaseNcs_apply hs μ k]

/-- Domain membership $|s, \vec{\mu}\rangle \in D(\hat{a}_n)$ for every $n \in \mathbb{N}_+$. -/
theorem phaseNcs_mem_annihilNatDomain {s : ℂ} (hs : 1 / 2 < s.re) (μ : PrimeTorus) (n : ℕ+) :
    phaseNcs s μ ∈ annihilNatDomain n := by
  rw [phaseNcs_eq_polarNcs_one hs μ, polarNcs_def]
  exact genNcs_mem_annihilNatDomain ((isPrimeWeightedL2_polarPrimeSeq_iff s.re 1 μ).mpr
    (by simpa using Real.summable_prime_rpow_neg_iff.mpr (by linarith : 1 < 2 * s.re))) n

/-- Simultaneous composite eigenstate equation
$\hat{a}_n |s, \vec{\mu}\rangle = n^{-s} e^{2\pi i \vec{n}\cdot\vec{\mu}} |s, \vec{\mu}\rangle$. -/
theorem annihilNat_phaseNcs {s : ℂ} (hs : 1 / 2 < s.re) (μ : PrimeTorus) (n : ℕ+) :
    annihilNat n ⟨phaseNcs s μ, phaseNcs_mem_annihilNatDomain hs μ n⟩ =
      ((n : ℂ) ^ (-s) * torusChar (pnatToQPos n) μ) • phaseNcs s μ := by
  have hr : Summable (fun p : Nat.Primes ↦ (p : ℝ) ^ (-2 * s.re) * (1 : Nat.Primes → ℝ) p ^ 2) :=
    by simpa using Real.summable_prime_rpow_neg_iff.mpr (by linarith : 1 < 2 * s.re)
  have hz : IsPrimeWeightedL2 s.re (polarPrimeSeq 1 μ) :=
    (isPrimeWeightedL2_polarPrimeSeq_iff s.re 1 μ).mpr hr
  have heq : (⟨phaseNcs s μ, phaseNcs_mem_annihilNatDomain hs μ n⟩ : (annihilNat n).domain) =
      ⟨genNcs s (polarPrimeSeq 1 μ), genNcs_mem_annihilNatDomain hz n⟩ :=
    Subtype.ext ((phaseNcs_eq_polarNcs_one hs μ).trans (polarNcs_def s 1 μ))
  calc (annihilNat n ⟨phaseNcs s μ, phaseNcs_mem_annihilNatDomain hs μ n⟩ : BosonFock)
    _ = annihilNat n ⟨genNcs s (polarPrimeSeq 1 μ), genNcs_mem_annihilNatDomain hz n⟩ :=
        congrArg (fun x ↦ (annihilNat n x : BosonFock)) heq
    _ = _ := by
        rw [annihilNat_genNcs hz n, pnatPrimeProd_polarPrimeSeq,
          show pnatRealPrimeProd (1 : Nat.Primes → ℝ) n =
            pnatRealPrimeProd (fun _ ↦ 1) n from rfl,
          pnatRealPrimeProd_const_one, Complex.ofReal_one, one_mul, ← polarNcs_def,
          ← phaseNcs_eq_polarNcs_one hs μ]

/-- Site-domain membership $|s, \vec{\mu}\rangle \in D(\hat{a}_p)$ for every prime $p$. -/
theorem phaseNcs_mem_siteDomain {s : ℂ} (hs : 1 / 2 < s.re) (μ : PrimeTorus) (p : Nat.Primes) :
    phaseNcs s μ ∈ siteDomain p := by
  have h := phaseNcs_mem_annihilNatDomain hs μ (p : ℕ+)
  rwa [← annihilNat_domain, annihilNat_prime p, annihilSite_domain] at h

private lemma pmap_apply_congr_dir {T₁ T₂ : BosonFock →ₗ.[ℂ] BosonFock} (hT : T₁ = T₂)
    {v : BosonFock} (h₁ : v ∈ T₁.domain) (h₂ : v ∈ T₂.domain) :
    T₁ ⟨v, h₁⟩ = T₂ ⟨v, h₂⟩ := by subst hT; rfl

/-- Prime-site eigenstate equation $\hat{a}_p |s, \vec{\mu}\rangle = p^{-s} e^{2\pi i \mu_p}
|s, \vec{\mu}\rangle$. -/
theorem annihilSite_phaseNcs {s : ℂ} (hs : 1 / 2 < s.re) (μ : PrimeTorus) (p : Nat.Primes) :
    annihilSite p ⟨phaseNcs s μ, phaseNcs_mem_siteDomain hs μ p⟩ =
      ((p : ℂ) ^ (-s) * torusChar (pnatToQPos (p : ℕ+)) μ) • phaseNcs s μ :=
  (pmap_apply_congr_dir (annihilNat_prime p).symm _ _).trans (annihilNat_phaseNcs hs μ (p : ℕ+))

/-- Identity $\hat{a}_1^\dagger = \mathrm{id}$ on `BosonFock`. -/
theorem createNat_one :
    createNat 1 = (LinearMap.id : BosonFock →ₗ[ℂ] BosonFock).toPMap ⊤ := by
  have hdom : (createNat 1).domain = ⊤ := eq_top_iff.mpr fun v _ ↦ by
    rw [createNat_domain, mem_createNatDomain_iff]
    exact (summable_lp_norm_sq v).congr fun k ↦ by
      rw [mul_one, div_self (factWeight_ne_zero k), one_pow, mul_one]
  refine LinearPMap.ext hdom fun v hv1 _ ↦ ?_
  ext k
  rw [show (createNat 1 ⟨v, hv1⟩ : BosonFock) k = _ from createNat_apply 1 ⟨v, hv1⟩ k,
    dite_eq_left (one_dvd k), divExact_one_pnat, div_self (factWeight_ne_zero k),
    Complex.ofReal_one, one_mul]; rfl

/-- Domain closure under composition: if $v \in D(\hat{a}_n^\dagger)$ and
$\hat{a}_n^\dagger v \in D(\hat{a}_m^\dagger)$, then $v \in D(\hat{a}_{mn}^\dagger)$. -/
theorem createNat_mul_mem {m n : ℕ+} {v : BosonFock} (hv_n : v ∈ createNatDomain n)
    (hv_m : createNat n ⟨v, hv_n⟩ ∈ createNatDomain m) :
    v ∈ createNatDomain (m * n) := by
  rw [mem_createNatDomain_iff] at hv_m ⊢
  refine (hv_m.comp_injective (mul_left_injective n)).congr fun k ↦ ?_
  dsimp only [Function.comp_apply]
  rw [show (createNat n ⟨v, hv_n⟩ : BosonFock) (k * n) = _ from
      createNat_apply n ⟨v, hv_n⟩ (k * n),
    dite_eq_left (dvd_mul_left n k), divExact_mul_right', norm_mul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg (factWeight_pos _).le (factWeight_pos _).le)]
  have heq : k * n * m = k * (m * n) := by ring
  rw [heq]; field_simp [factWeight_ne_zero]

/-- Semigroup composition law $\hat{a}_m^\dagger (\hat{a}_n^\dagger v) = \hat{a}_{mn}^\dagger v$
on domain. -/
theorem createNat_mul_of_mem {m n : ℕ+} {v : BosonFock} (hv_n : v ∈ createNatDomain n)
    (hv_m : createNat n ⟨v, hv_n⟩ ∈ createNatDomain m) :
    createNat m ⟨createNat n ⟨v, hv_n⟩, hv_m⟩ =
      createNat (m * n) ⟨v, createNat_mul_mem hv_n hv_m⟩ := by
  ext k
  rw [show (createNat m ⟨createNat n ⟨v, hv_n⟩, hv_m⟩ : BosonFock) k = _ from
      createNat_apply m ⟨createNat n ⟨v, hv_n⟩, hv_m⟩ k,
    show (createNat (m * n) ⟨v, createNat_mul_mem hv_n hv_m⟩ : BosonFock) k = _ from
      createNat_apply (m * n) ⟨v, createNat_mul_mem hv_n hv_m⟩ k]
  by_cases hmn : m * n ∣ k
  · have hm : m ∣ k := dvd_trans (dvd_mul_right m n) hmn
    have hk_eq : PNat.divExact k (m * n) * (m * n) = k :=
      (mul_comm _ _).trans (PNat.mul_div_exact hmn)
    have hdiv_m : PNat.divExact k m = PNat.divExact k (m * n) * n := by
      apply mul_right_cancel (b := m)
      calc PNat.divExact k m * m = k := (mul_comm _ m).trans (PNat.mul_div_exact hm)
        _ = PNat.divExact k (m * n) * (m * n) := hk_eq.symm
        _ = PNat.divExact k (m * n) * n * m := by ring
    have hn : n ∣ PNat.divExact k m := by rw [hdiv_m]; exact dvd_mul_left n _
    have hdiv_n : PNat.divExact (PNat.divExact k m) n = PNat.divExact k (m * n) := by
      rw [hdiv_m, divExact_mul_right']
    rw [dite_eq_left hmn, dite_eq_left hm,
      show (createNat n ⟨v, hv_n⟩ : BosonFock) (PNat.divExact k m) = _ from
        createNat_apply n ⟨v, hv_n⟩ (PNat.divExact k m),
      dite_eq_left hn, hdiv_n, ← mul_assoc, ← Complex.ofReal_mul,
      div_mul_div_cancel₀ (factWeight_ne_zero (PNat.divExact k m))]
  · rw [dite_eq_right hmn]
    split_ifs with hm
    · rw [show (createNat n ⟨v, hv_n⟩ : BosonFock) (PNat.divExact k m) = _ from
          createNat_apply n ⟨v, hv_n⟩ (PNat.divExact k m)]
      have hnd : ¬ n ∣ PNat.divExact k m := fun ⟨j, hj⟩ ↦ hmn ⟨j, by
        have := (PNat.mul_div_exact hm).symm; rw [hj] at this; convert this using 1; ring⟩
      rw [dite_eq_right hnd, mul_zero]
    · rfl

/-- Domain membership $|s, \vec{\mu}\rangle \in D(\hat{a}_k^\dagger)$ for every
$k \in \mathbb{N}_+$. -/
theorem phaseNcs_mem_createNatDomain {s : ℂ} (hs : 1 / 2 < s.re) (μ : PrimeTorus) (k : ℕ+) :
    phaseNcs s μ ∈ createNatDomain k := by
  rw [mem_createNatDomain_iff]
  have hcoeff : ∀ j : ℕ+,
      ‖phaseNcs s μ j‖ ^ 2 * (factWeight (j * k) / factWeight j) ^ 2 ≤
        (Real.exp (-Real.primeZeta (2 * s.re)) * ((2 : ℝ) ^ primeOmega k * (pnatFactSq k : ℝ))) *
          eulerCoeffReal (fun p : Nat.Primes ↦ 2 * (p : ℝ) ^ (-2 * s.re)) j := fun j ↦ by
    have hj_pos : 0 < (j : ℝ) := Nat.cast_pos.mpr j.pos
    have hnorm : ‖phaseNcs s μ j‖ ^ 2 =
        Real.exp (-Real.primeZeta (2 * s.re)) *
          ((j : ℝ) ^ (-2 * s.re) / (pnatFactSq j : ℝ)) := by
      rw [phaseNcs_apply hs μ j, norm_mul, norm_mul, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, ← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos hj_pos, Complex.neg_re, Complex.norm_real,
        Real.norm_of_nonneg (factWeight_pos _).le, norm_torusChar_apply, mul_one, mul_pow,
        div_pow, ← Real.exp_nat_mul, ← pnatFactSq_cast_real,
        ← Real.rpow_natCast ((j : ℝ) ^ (-s.re)) 2, ← Real.rpow_mul hj_pos.le]
      congr 3 <;> norm_num <;> ring
    let S := primeFactorFinset j ∪ primeFactorFinset k
    have hprod_jk : (pnatFactSq (j * k) : ℝ) =
        ∏ p ∈ S, ((primeExp p j + primeExp p k).factorial : ℝ) := by
      rw [pnatFactSq_def, Nat.cast_prod]
      have hsub : primeFactorFinset (j * k) ⊆ S := fun p hp ↦ by
        rw [mem_primeFactorFinset_iff, PNat.dvd_iff, PNat.mul_coe, Nat.Primes.coe_pnat_nat] at hp
        exact (p.prop.dvd_mul.mp hp).elim
          (fun h ↦ Finset.subset_union_left (mem_primeFactorFinset_iff.mpr (PNat.dvd_iff.mpr h)))
          (fun h ↦ Finset.subset_union_right (mem_primeFactorFinset_iff.mpr (PNat.dvd_iff.mpr h)))
      rw [Finset.prod_subset hsub fun p _ hp ↦ by
        rw [primeExp_eq_zero_of_not_dvd (mem_primeFactorFinset_iff.not.mp hp), Nat.factorial_zero,
          Nat.cast_one]]
      exact Finset.prod_congr rfl fun p _ ↦ by rw [primeExp_mul]
    have hprod_j : (pnatFactSq j : ℝ) = ∏ p ∈ S, ((primeExp p j).factorial : ℝ) := by
      rw [pnatFactSq_def, Nat.cast_prod]
      exact Finset.prod_subset Finset.subset_union_left fun p _ hp ↦ by
        rw [primeExp_eq_zero_of_not_dvd (mem_primeFactorFinset_iff.not.mp hp), Nat.factorial_zero,
          Nat.cast_one]
    have hstep : ∀ p : Nat.Primes,
        ((primeExp p j + primeExp p k).factorial : ℝ) / ((primeExp p j).factorial : ℝ) ^ 2 ≤
          ((2 : ℝ) ^ primeExp p k * ((primeExp p k).factorial : ℝ)) *
            ((2 : ℝ) ^ primeExp p j / ((primeExp p j).factorial : ℝ)) := fun p ↦ by
      set a := primeExp p j; set e := primeExp p k
      have hch_eq : ((a + e).factorial : ℝ) =
          (((a + e).choose a : ℝ) * (e.factorial : ℝ)) * (a.factorial : ℝ) := by
        exact_mod_cast (Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a e) |>.symm.trans
          (by rw [Nat.add_sub_cancel_left]; ring))
      have hch_le : ((a + e).choose a : ℝ) ≤ (2 : ℝ) ^ (a + e) := by
        exact_mod_cast ((Finset.single_le_sum (f := fun i ↦ (a + e).choose i)
          (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_add_right a e)))).trans_eq
          (Nat.sum_range_choose (a + e)))
      have ha_ne : (a.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
      rw [hch_eq, pow_two, mul_div_mul_right _ _ ha_ne]
      calc (((a + e).choose a : ℝ) * (e.factorial : ℝ)) / (a.factorial : ℝ)
        _ ≤ ((2 : ℝ) ^ (a + e) * (e.factorial : ℝ)) / (a.factorial : ℝ) := by
            gcongr
        _ = ((2 : ℝ) ^ e * (e.factorial : ℝ)) * ((2 : ℝ) ^ a / (a.factorial : ℝ)) := by
            rw [pow_add]; ring
    have hprod_bound : (pnatFactSq (j * k) : ℝ) / (pnatFactSq j : ℝ) ^ 2 ≤
        ((2 : ℝ) ^ primeOmega k * (pnatFactSq k : ℝ)) *
          ((2 : ℝ) ^ primeOmega j / (pnatFactSq j : ℝ)) := by
      rw [hprod_jk, hprod_j, ← Finset.prod_pow, ← Finset.prod_div_distrib]
      refine (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun p _ ↦ hstep p).trans_eq ?_
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_div_distrib,
        Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
        ← primeOmega_eq_sum_primeExp_of_subset Finset.subset_union_right,
        ← primeOmega_eq_sum_primeExp_of_subset Finset.subset_union_left]
      have hk_prod : ∏ p ∈ S, ((primeExp p k).factorial : ℝ) = (pnatFactSq k : ℝ) := by
        rw [pnatFactSq_def, Nat.cast_prod]
        exact (Finset.prod_subset Finset.subset_union_right fun p _ hp ↦ by
          rw [primeExp_eq_zero_of_not_dvd (mem_primeFactorFinset_iff.not.mp hp), Nat.factorial_zero,
            Nat.cast_one]).symm
      have hj_prod : ∏ p ∈ S, ((primeExp p j).factorial : ℝ) = (pnatFactSq j : ℝ) := by
        rw [pnatFactSq_def, Nat.cast_prod]
        exact (Finset.prod_subset Finset.subset_union_left fun p _ hp ↦ by
          rw [primeExp_eq_zero_of_not_dvd (mem_primeFactorFinset_iff.not.mp hp), Nat.factorial_zero,
            Nat.cast_one]).symm
      rw [hk_prod, hj_prod]
    have heul : eulerCoeffReal (fun p : Nat.Primes ↦ 2 * (p : ℝ) ^ (-2 * s.re)) j =
        ((j : ℝ) ^ (-2 * s.re) / (pnatFactSq j : ℝ)) * (2 : ℝ) ^ primeOmega j := by
      rw [eulerCoeffReal_eq_div, pnatRealPrimeProd_def]
      rw [Finset.prod_congr rfl fun (p : Nat.Primes) _ ↦
          mul_pow (2 : ℝ) ((p : ℝ) ^ (-2 * s.re)) (primeExp p j),
        Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← primeOmega_eq_sum_primeExp]
      have hp_prod : ∏ p ∈ primeFactorFinset j, ((p : ℝ) ^ (-2 * s.re)) ^ primeExp p j =
          (j : ℝ) ^ (-2 * s.re) := by
        have h := (rpow_neg_mul_pnatRealPrimeProd (2 * s.re) (fun _ ↦ 1) j).symm
        rw [pnatRealPrimeProd_const_one, mul_one, pnatRealPrimeProd_def] at h
        have hneg : -(2 * s.re) = -2 * s.re := by ring
        simp only [mul_one, hneg] at h
        exact h
      rw [hp_prod]; ring
    rw [hnorm, div_pow, ← pnatFactSq_cast_real, ← pnatFactSq_cast_real, heul]
    calc Real.exp (-Real.primeZeta (2 * s.re)) * ((j : ℝ) ^ (-2 * s.re) / (pnatFactSq j : ℝ)) *
          ((pnatFactSq (j * k) : ℝ) / (pnatFactSq j : ℝ))
      _ = Real.exp (-Real.primeZeta (2 * s.re)) * (j : ℝ) ^ (-2 * s.re) *
            ((pnatFactSq (j * k) : ℝ) / (pnatFactSq j : ℝ) ^ 2) := by ring
      _ ≤ Real.exp (-Real.primeZeta (2 * s.re)) * (j : ℝ) ^ (-2 * s.re) *
            (((2 : ℝ) ^ primeOmega k * (pnatFactSq k : ℝ)) *
              ((2 : ℝ) ^ primeOmega j / (pnatFactSq j : ℝ))) :=
          mul_le_mul_of_nonneg_left hprod_bound (by positivity)
      _ = (Real.exp (-Real.primeZeta (2 * s.re)) * ((2 : ℝ) ^ primeOmega k * (pnatFactSq k : ℝ))) *
            (((j : ℝ) ^ (-2 * s.re) / (pnatFactSq j : ℝ)) * (2 : ℝ) ^ primeOmega j) := by ring
  have hsum_prime : Summable (fun p : Nat.Primes ↦ ‖2 * (p : ℝ) ^ (-2 * s.re)‖) := by
    have h1 := (Real.summable_prime_rpow_neg_iff.mpr (by linarith : 1 < 2 * s.re)).mul_left 2
    refine h1.congr fun p ↦ ?_
    rw [Real.norm_of_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg (Nat.cast_nonneg _) _))]
    congr 2; ring
  exact ((summable_eulerCoeffReal hsum_prime).mul_left _).of_nonneg_of_le
    (fun _ ↦ by positivity) hcoeff

/-- For $\mathrm{Re}(s) > 1/2$, $\hat{a}_n |s, \vec{\mu}\rangle \in D(\hat{a}_k^\dagger)$ for
all $k, n \in \mathbb{N}_+$. -/
theorem annihilNat_phaseNcs_mem_createNatDomain {s : ℂ} (hs : 1 / 2 < s.re) (μ : PrimeTorus)
    (k n : ℕ+) : annihilNat n ⟨phaseNcs s μ, phaseNcs_mem_annihilNatDomain hs μ n⟩ ∈
      createNatDomain k := by
  rw [annihilNat_phaseNcs hs μ n]
  exact (createNatDomain k).smul_mem _ (phaseNcs_mem_createNatDomain hs μ k)

/-- Iterated composite annihilation operator $\hat{a}_{n^m}$ corresponding to $\hat{a}_n^m$. -/
def annihilNatIter (n : ℕ+) (m : ℕ) : BosonFock →ₗ.[ℂ] BosonFock :=
  annihilNat (n ^ m)

/-- Iterated composite creation operator $\hat{a}_{n^m}^\dagger$ corresponding to
$(\hat{a}_n^\dagger)^m$. -/
def createNatIter (n : ℕ+) (m : ℕ) : BosonFock →ₗ.[ℂ] BosonFock :=
  createNat (n ^ m)

theorem annihilNatIter_def (n : ℕ+) (m : ℕ) :
    annihilNatIter n m = annihilNat (n ^ m) := by rfl

@[simp] theorem annihilNatIter_domain (n : ℕ+) (m : ℕ) :
    (annihilNatIter n m).domain = annihilNatDomain (n ^ m) := by rfl

theorem createNatIter_def (n : ℕ+) (m : ℕ) :
    createNatIter n m = createNat (n ^ m) := by rfl

@[simp] theorem createNatIter_domain (n : ℕ+) (m : ℕ) :
    (createNatIter n m).domain = createNatDomain (n ^ m) := by rfl

@[simp] theorem annihilNatIter_apply (n : ℕ+) (m : ℕ) {v : BosonFock}
    (hv : v ∈ annihilNatDomain (n ^ m)) :
    annihilNatIter n m ⟨v, (annihilNatIter_domain n m).symm ▸ hv⟩ =
      annihilNat (n ^ m) ⟨v, hv⟩ := by rfl

@[simp] theorem createNatIter_apply (n : ℕ+) (m : ℕ) {v : BosonFock}
    (hv : v ∈ createNatDomain (n ^ m)) :
    createNatIter n m ⟨v, (createNatIter_domain n m).symm ▸ hv⟩ =
      createNat (n ^ m) ⟨v, hv⟩ := by rfl

theorem annihilNatIter_succ_apply (n : ℕ+) (m : ℕ) {v : BosonFock}
    (h1 : v ∈ annihilNatDomain (n ^ m))
    (h2 : annihilNat (n ^ m) ⟨v, h1⟩ ∈ annihilNatDomain n) :
    annihilNatIter n (m + 1) ⟨v, (annihilNatIter_domain n (m + 1)).symm ▸
        (pow_succ' n m).symm ▸ annihilNat_mul_mem h1 h2⟩ =
      annihilNat n ⟨annihilNatIter n m ⟨v, (annihilNatIter_domain n m).symm ▸ h1⟩,
        (annihilNatIter_apply n m h1).symm ▸ h2⟩ := by
  have heq : (n ^ (m + 1) : ℕ+) = n * n ^ m := pow_succ' n m
  have h0 : (annihilNatIter n (m + 1) ⟨v, (annihilNatIter_domain n (m + 1)).symm ▸
      heq.symm ▸ annihilNat_mul_mem h1 h2⟩ : BosonFock) =
    annihilNat (n * n ^ m) ⟨v, annihilNat_mul_mem h1 h2⟩ := by
    rw [pmap_apply_congr_dir (annihilNatIter_def n (m + 1)) _
      (heq.symm ▸ annihilNat_mul_mem h1 h2)]
    exact pmap_apply_congr_dir (congrArg annihilNat heq) _ _
  rw [h0, ← annihilNat_mul_of_mem h1 h2]
  congr 1

theorem createNatIter_succ_apply (n : ℕ+) (m : ℕ) {v : BosonFock}
    (h1 : v ∈ createNatDomain (n ^ m))
    (h2 : createNat (n ^ m) ⟨v, h1⟩ ∈ createNatDomain n) :
    createNatIter n (m + 1) ⟨v, (createNatIter_domain n (m + 1)).symm ▸
        (pow_succ' n m).symm ▸ createNat_mul_mem h1 h2⟩ =
      createNat n ⟨createNatIter n m ⟨v, (createNatIter_domain n m).symm ▸ h1⟩,
        (createNatIter_apply n m h1).symm ▸ h2⟩ := by
  have heq : (n ^ (m + 1) : ℕ+) = n * n ^ m := pow_succ' n m
  have h0 : (createNatIter n (m + 1) ⟨v, (createNatIter_domain n (m + 1)).symm ▸
      heq.symm ▸ createNat_mul_mem h1 h2⟩ : BosonFock) =
    createNat (n * n ^ m) ⟨v, createNat_mul_mem h1 h2⟩ := by
    rw [pmap_apply_congr_dir (createNatIter_def n (m + 1)) _
      (heq.symm ▸ createNat_mul_mem h1 h2)]
    exact pmap_apply_congr_dir (congrArg createNat heq) _ _
  rw [h0, ← createNat_mul_of_mem h1 h2]
  congr 1

/-- Maximal domain of the Wick-ordered monomial operator $(\hat{a}_n^\dagger)^m \hat{a}_n^m$. -/
def wickMonomialDomain (n : ℕ+) (m : ℕ) : Submodule ℂ BosonFock where
  carrier := { v : BosonFock | ∃ ha : v ∈ annihilNatDomain (n ^ m),
    annihilNat (n ^ m) ⟨v, ha⟩ ∈ createNatDomain (n ^ m) }
  zero_mem' := ⟨(annihilNatDomain (n ^ m)).zero_mem, by
    have hz : (⟨0, (annihilNat_domain (n ^ m)).symm ▸
        (annihilNatDomain (n ^ m)).zero_mem⟩ : (annihilNat (n ^ m)).domain) = 0 :=
      Subtype.ext rfl
    change (annihilNat (n ^ m) ⟨0, (annihilNat_domain (n ^ m)).symm ▸
      (annihilNatDomain (n ^ m)).zero_mem⟩ : BosonFock) ∈ createNatDomain (n ^ m)
    rw [hz, (annihilNat (n ^ m)).map_zero]
    exact (createNatDomain (n ^ m)).zero_mem⟩
  add_mem' {u v} hu hv := by
    rcases hu with ⟨hau, hcu⟩; rcases hv with ⟨hav, hcv⟩
    refine ⟨(annihilNatDomain (n ^ m)).add_mem hau hav, ?_⟩
    have hadd : (⟨u + v, (annihilNat_domain (n ^ m)).symm ▸
        (annihilNatDomain (n ^ m)).add_mem hau hav⟩ : (annihilNat (n ^ m)).domain) =
        ⟨u, (annihilNat_domain (n ^ m)).symm ▸ hau⟩ +
          ⟨v, (annihilNat_domain (n ^ m)).symm ▸ hav⟩ := Subtype.ext rfl
    change (annihilNat (n ^ m) ⟨u + v, (annihilNat_domain (n ^ m)).symm ▸
      (annihilNatDomain (n ^ m)).add_mem hau hav⟩ : BosonFock) ∈ createNatDomain (n ^ m)
    rw [hadd, (annihilNat (n ^ m)).map_add]
    exact (createNatDomain (n ^ m)).add_mem hcu hcv
  smul_mem' c {v} hv := by
    rcases hv with ⟨hav, hcv⟩
    refine ⟨(annihilNatDomain (n ^ m)).smul_mem c hav, ?_⟩
    have hsm : (⟨c • v, (annihilNat_domain (n ^ m)).symm ▸
        (annihilNatDomain (n ^ m)).smul_mem c hav⟩ : (annihilNat (n ^ m)).domain) =
        c • ⟨v, (annihilNat_domain (n ^ m)).symm ▸ hav⟩ := Subtype.ext rfl
    change (annihilNat (n ^ m) ⟨c • v, (annihilNat_domain (n ^ m)).symm ▸
      (annihilNatDomain (n ^ m)).smul_mem c hav⟩ : BosonFock) ∈ createNatDomain (n ^ m)
    rw [hsm, (annihilNat (n ^ m)).map_smul]
    exact (createNatDomain (n ^ m)).smul_mem c hcv

@[simp] theorem mem_wickMonomialDomain_iff (n : ℕ+) (m : ℕ) (v : BosonFock) :
    v ∈ wickMonomialDomain n m ↔
      ∃ ha : v ∈ annihilNatDomain (n ^ m),
        annihilNat (n ^ m) ⟨v, ha⟩ ∈ createNatDomain (n ^ m) := Iff.rfl

/-- Wick-ordered monomial operator $(\hat{a}_n^\dagger)^m \hat{a}_n^m$ on `wickMonomialDomain`. -/
def wickMonomialOp (n : ℕ+) (m : ℕ) : BosonFock →ₗ.[ℂ] BosonFock where
  domain := wickMonomialDomain n m
  toFun :=
    { toFun := fun v ↦
        let h := (mem_wickMonomialDomain_iff n m v.1).mp v.2
        createNat (n ^ m) ⟨annihilNat (n ^ m) ⟨v.1, h.choose⟩, h.choose_spec⟩
      map_add' := fun u v ↦ by
        have hu := (mem_wickMonomialDomain_iff n m u.1).mp u.2
        have hv := (mem_wickMonomialDomain_iff n m v.1).mp v.2
        have huv := (mem_wickMonomialDomain_iff n m (u + v).1).mp (u + v).2
        have ha : (⟨(u + v).1, (annihilNat_domain (n ^ m)).symm ▸ huv.choose⟩ :
            (annihilNat (n ^ m)).domain) =
            ⟨u.1, (annihilNat_domain (n ^ m)).symm ▸ hu.choose⟩ +
              ⟨v.1, (annihilNat_domain (n ^ m)).symm ▸ hv.choose⟩ := Subtype.ext rfl
        have hc : (⟨annihilNat (n ^ m) ⟨(u + v).1, huv.choose⟩,
            (createNat_domain (n ^ m)).symm ▸ huv.choose_spec⟩ : (createNat (n ^ m)).domain) =
            ⟨annihilNat (n ^ m) ⟨u.1, hu.choose⟩,
              (createNat_domain (n ^ m)).symm ▸ hu.choose_spec⟩ +
            ⟨annihilNat (n ^ m) ⟨v.1, hv.choose⟩,
              (createNat_domain (n ^ m)).symm ▸ hv.choose_spec⟩ := by
          apply Subtype.ext
          change (annihilNat (n ^ m) ⟨(u + v).1,
            (annihilNat_domain (n ^ m)).symm ▸ huv.choose⟩ : BosonFock) = _
          rw [ha, (annihilNat (n ^ m)).map_add]; rfl
        change (createNat (n ^ m) ⟨annihilNat (n ^ m) ⟨(u + v).1, huv.choose⟩,
          (createNat_domain (n ^ m)).symm ▸ huv.choose_spec⟩ : BosonFock) = _
        rw [hc, (createNat (n ^ m)).map_add]
      map_smul' := fun c v ↦ by
        have hv := (mem_wickMonomialDomain_iff n m v.1).mp v.2
        have hcv := (mem_wickMonomialDomain_iff n m (c • v).1).mp (c • v).2
        have ha : (⟨(c • v).1, (annihilNat_domain (n ^ m)).symm ▸ hcv.choose⟩ :
            (annihilNat (n ^ m)).domain) =
            c • ⟨v.1, (annihilNat_domain (n ^ m)).symm ▸ hv.choose⟩ := Subtype.ext rfl
        have hc : (⟨annihilNat (n ^ m) ⟨(c • v).1, hcv.choose⟩,
            (createNat_domain (n ^ m)).symm ▸ hcv.choose_spec⟩ : (createNat (n ^ m)).domain) =
            c • ⟨annihilNat (n ^ m) ⟨v.1, hv.choose⟩,
              (createNat_domain (n ^ m)).symm ▸ hv.choose_spec⟩ := by
          apply Subtype.ext
          change (annihilNat (n ^ m) ⟨(c • v).1,
            (annihilNat_domain (n ^ m)).symm ▸ hcv.choose⟩ : BosonFock) = _
          rw [ha, (annihilNat (n ^ m)).map_smul]; rfl
        change (createNat (n ^ m) ⟨annihilNat (n ^ m) ⟨(c • v).1, hcv.choose⟩,
          (createNat_domain (n ^ m)).symm ▸ hcv.choose_spec⟩ : BosonFock) = _
        rw [hc, (createNat (n ^ m)).map_smul]; rfl }

@[simp] theorem wickMonomialOp_domain (n : ℕ+) (m : ℕ) :
    (wickMonomialOp n m).domain = wickMonomialDomain n m := by rfl

theorem mem_wickMonomialOp_domain_iff (n : ℕ+) (m : ℕ) (v : BosonFock) :
    v ∈ (wickMonomialOp n m).domain ↔
      ∃ ha : v ∈ annihilNatDomain (n ^ m),
        annihilNat (n ^ m) ⟨v, ha⟩ ∈ createNatDomain (n ^ m) := Iff.rfl

theorem wickMonomialOp_apply (n : ℕ+) (m : ℕ) {v : BosonFock} (ha : v ∈ annihilNatDomain (n ^ m))
    (hca : annihilNat (n ^ m) ⟨v, ha⟩ ∈ createNatDomain (n ^ m)) :
    wickMonomialOp n m ⟨v, (mem_wickMonomialOp_domain_iff n m v).mpr ⟨ha, hca⟩⟩ =
      createNat (n ^ m) ⟨annihilNat (n ^ m) ⟨v, ha⟩, hca⟩ := by
  change (createNat (n ^ m) ⟨annihilNat (n ^ m) ⟨v, _⟩, _⟩ : BosonFock) =
    createNat (n ^ m) ⟨annihilNat (n ^ m) ⟨v, ha⟩, hca⟩
  congr 1

theorem phaseNcs_mem_wickMonomialDomain {s : ℂ} (hs : 1 / 2 < s.re) (μ : PrimeTorus)
    (n : ℕ+) (m : ℕ) : phaseNcs s μ ∈ (wickMonomialOp n m).domain :=
  (mem_wickMonomialOp_domain_iff n m (phaseNcs s μ)).mpr
    ⟨phaseNcs_mem_annihilNatDomain hs μ (n ^ m),
      annihilNat_phaseNcs_mem_createNatDomain hs μ (n ^ m) (n ^ m)⟩

/-- Wick-ordered polynomial operator $\mathrm{Poly}(:\!\hat{a}_n^\dagger \hat{a}_n\!:)$ on
$\bigcap_{m \in \mathrm{supp}(P)} D((\hat{a}_n^\dagger)^m \hat{a}_n^m)$. -/
def wickPolyOp (P : Polynomial ℝ) (n : ℕ+) : BosonFock →ₗ.[ℂ] BosonFock where
  domain := ⨅ m ∈ P.support, (wickMonomialOp n m).domain
  toFun :=
    { toFun := fun v ↦ ∑ m ∈ P.support.attach,
        (P.coeff m.1 : ℂ) • wickMonomialOp n m.1
          ⟨v.1, (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp v.2 m.1) m.2⟩
      map_add' := fun u v ↦ by
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [← smul_add]; congr 1
        exact (wickMonomialOp n m.1).map_add
          ⟨u.1, (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp u.2 m.1) m.2⟩
          ⟨v.1, (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp v.2 m.1) m.2⟩
      map_smul' := fun c v ↦ by
        simp only [RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [smul_comm]; congr 1
        exact (wickMonomialOp n m.1).map_smul c
          ⟨v.1, (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp v.2 m.1) m.2⟩ }

@[simp] theorem wickPolyOp_domain (P : Polynomial ℝ) (n : ℕ+) :
    (wickPolyOp P n).domain = ⨅ m ∈ P.support, (wickMonomialOp n m).domain := by rfl

theorem wickPolyOp_apply (P : Polynomial ℝ) (n : ℕ+) {v : BosonFock}
    (hv : v ∈ (wickPolyOp P n).domain)
    (hm : ∀ m ∈ P.support, v ∈ (wickMonomialOp n m).domain) :
    wickPolyOp P n ⟨v, hv⟩ = ∑ m ∈ P.support.attach,
      (P.coeff m.1 : ℂ) • wickMonomialOp n m.1 ⟨v, hm m.1 m.2⟩ := by rfl

theorem phaseNcs_mem_wickPolyOp_domain {s : ℂ} (hs : 1 / 2 < s.re) (μ : PrimeTorus)
    (P : Polynomial ℝ) (n : ℕ+) : phaseNcs s μ ∈ (wickPolyOp P n).domain := by
  rw [wickPolyOp_domain]
  exact (Submodule.mem_iInf _).mpr fun m ↦
    (Submodule.mem_iInf _).mpr fun _ ↦ phaseNcs_mem_wickMonomialDomain hs μ n m

/-- Wick-monomial expectation on $|s, \vec{\mu}\rangle$:
$\langle s, \vec{\mu} | (\hat{a}_n^\dagger)^m \hat{a}_n^m | s, \vec{\mu}\rangle = n^{-2m\sigma}$,
independent of $\vec{\mu}$. -/
theorem inner_phaseNcs_wickMonomialOp {s : ℂ} (hs : 1 / 2 < s.re) (μ : PrimeTorus)
    (n : ℕ+) (m : ℕ) :
    ⟪phaseNcs s μ, wickMonomialOp n m
        ⟨phaseNcs s μ, phaseNcs_mem_wickMonomialDomain hs μ n m⟩⟫_ℂ =
      (((n : ℝ) ^ (-2 * (m : ℝ) * s.re) : ℝ) : ℂ) := by
  have hw := calc
    ⟪phaseNcs s μ, wickMonomialOp n m
        ⟨phaseNcs s μ, phaseNcs_mem_wickMonomialDomain hs μ n m⟩⟫_ℂ
      = ⟪phaseNcs s μ, createNat (n ^ m) ⟨annihilNat (n ^ m)
          ⟨phaseNcs s μ, phaseNcs_mem_annihilNatDomain hs μ (n ^ m)⟩,
          annihilNat_phaseNcs_mem_createNatDomain hs μ (n ^ m) (n ^ m)⟩⟫_ℂ := by
          rw [wickMonomialOp_apply]
    _ = ⟪(annihilNat (n ^ m) ⟨phaseNcs s μ, phaseNcs_mem_annihilNatDomain hs μ (n ^ m)⟩ :
            BosonFock),
          annihilNat (n ^ m) ⟨phaseNcs s μ, phaseNcs_mem_annihilNatDomain hs μ (n ^ m)⟩⟫_ℂ :=
          (inner_annihilNat_eq_inner_createNat (n ^ m)
            ⟨phaseNcs s μ, phaseNcs_mem_annihilNatDomain hs μ (n ^ m)⟩ _).symm
  rw [hw, annihilNat_phaseNcs hs μ (n ^ m), inner_smul_left, inner_smul_right,
    inner_self_eq_norm_sq_to_K, norm_phaseNcs hs μ]
  simp only [starRingEnd_apply, star_mul, pnat_pow_cpow_neg', star_pow, one_pow, mul_one,
    RCLike.ofReal_one]
  have hchar_sq :
      star (torusChar (pnatToQPos (n ^ m)) μ) * torusChar (pnatToQPos (n ^ m)) μ = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      norm_torusChar_apply, one_pow, Complex.ofReal_one]
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr n.pos
  have hnorm_pow :
      star ((n : ℂ) ^ (-s)) * (n : ℂ) ^ (-s) = (((n : ℝ) ^ (-2 * s.re) : ℝ) : ℂ) := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, Complex.neg_re,
      ← Real.rpow_natCast ((n : ℝ) ^ (-s.re)) 2, ← Real.rpow_mul hn_pos.le]
    congr 2; norm_num; ring
  calc (star (torusChar (pnatToQPos (n ^ m)) μ) * star ((n : ℂ) ^ (-s)) ^ m) *
        (((n : ℂ) ^ (-s)) ^ m * torusChar (pnatToQPos (n ^ m)) μ)
    _ = (star ((n : ℂ) ^ (-s)) * (n : ℂ) ^ (-s)) ^ m *
          (star (torusChar (pnatToQPos (n ^ m)) μ) * torusChar (pnatToQPos (n ^ m)) μ) := by
        rw [mul_pow]; ring
    _ = ((((n : ℝ) ^ (-2 * s.re) : ℝ) ^ m : ℝ) : ℂ) := by
        rw [hchar_sq, hnorm_pow, mul_one, Complex.ofReal_pow]
    _ = (((n : ℝ) ^ (-2 * (m : ℝ) * s.re) : ℝ) : ℂ) := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ (-2 * s.re)) m, ← Real.rpow_mul hn_pos.le]
        congr 2; ring

/-- Single-site Wick-ordered polynomial expectation on $|s, \vec{\mu}\rangle$:
$\langle s, \vec{\mu} | \mathrm{Poly}(:\!\hat{a}_n^\dagger \hat{a}_n\!: ) | s, \vec{\mu}\rangle =
\mathrm{Poly}(n^{-2\sigma})$. -/
theorem inner_phaseNcs_wickPolyOp {s : ℂ} (hs : 1 / 2 < s.re) (μ : PrimeTorus)
    (P : Polynomial ℝ) (n : ℕ+) :
    ⟪phaseNcs s μ, wickPolyOp P n ⟨phaseNcs s μ, phaseNcs_mem_wickPolyOp_domain hs μ P n⟩⟫_ℂ =
      ((P.eval ((n : ℝ) ^ (-2 * s.re)) : ℝ) : ℂ) := by
  rw [wickPolyOp_apply P n (phaseNcs_mem_wickPolyOp_domain hs μ P n)
      (fun m _ ↦ phaseNcs_mem_wickMonomialDomain hs μ n m),
    inner_sum, Polynomial.eval_eq_sum, Polynomial.sum_def, Complex.ofReal_sum,
    ← Finset.sum_attach P.support]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [inner_smul_right, inner_phaseNcs_wickMonomialOp hs μ n m.1, Complex.ofReal_mul,
    ← Real.rpow_natCast ((n : ℝ) ^ (-2 * s.re)) m.1, ← Real.rpow_mul (Nat.cast_nonneg _)]
  congr 3; ring

/-- Phase-independent Wick expectation series: for any real polynomial
`P` with `P.coeff 0 = 0` and $\mathrm{Re}(s) > 1/2$,
$\sum_{n \in \mathbb{N}_+} \langle s, \vec{\mu} | \mathrm{Poly}(:\!\hat{a}_n^\dagger \hat{a}_n\!: )
| s, \vec{\mu}\rangle = \sum_{n \in \mathbb{N}_+} \mathrm{Poly}(n^{-2\sigma})$. -/
theorem hasSum_inner_phaseNcs_wickPolyOp {P : Polynomial ℝ} (hP0 : P.coeff 0 = 0) {s : ℂ}
    (hs : 1 / 2 < s.re) (μ : PrimeTorus) :
    HasSum (fun n : ℕ+ ↦
        ⟪phaseNcs s μ, wickPolyOp P n ⟨phaseNcs s μ, phaseNcs_mem_wickPolyOp_domain hs μ P n⟩⟫_ℂ)
      (∑' n : ℕ+, ((P.eval ((n : ℝ) ^ (-2 * s.re)) : ℝ) : ℂ)) := by
  simp_rw [inner_phaseNcs_wickPolyOp hs μ P]
  have hsum_real : Summable (fun n : ℕ+ ↦ P.eval ((n : ℝ) ^ (-2 * s.re))) := by
    have heq : (fun n : ℕ+ ↦ P.eval ((n : ℝ) ^ (-2 * s.re))) =
        fun n : ℕ+ ↦ ∑ m ∈ P.support, P.coeff m * (n : ℝ) ^ (-(2 * (m : ℝ) * s.re)) := by
      ext n; rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← Real.rpow_natCast ((n : ℝ) ^ (-2 * s.re)) m, ← Real.rpow_mul (Nat.cast_nonneg _)]
      congr 2; ring
    rw [heq]; refine summable_sum fun m hm ↦ ?_
    have hm0 : m ≠ 0 := fun h0 ↦ (Polynomial.mem_support_iff.mp hm) (h0 ▸ hP0)
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hm0)
    have hgt : 1 < 2 * (m : ℝ) * s.re := by nlinarith
    exact ((Real.summable_nat_rpow.mpr (by linarith : -(2 * (m : ℝ) * s.re) < -1)).comp_injective
      PNat.coe_injective).mul_left (P.coeff m)
  exact (Complex.summable_ofReal.mpr hsum_real).hasSum

/-! ### Part 3: Dirichlet-ring representation via annihilation operators -/

/-- Lift a sequence `ℕ+ → ℂ` to `ℕ → ℂ` by sending `0 ↦ 0`. -/
def pnatToNatSeq (f : ℕ+ → ℂ) : ℕ → ℂ :=
  fun n ↦ if h : 0 < n then f ⟨n, h⟩ else 0

/-- Restrict a sequence `ℕ → ℂ` to `ℕ+ → ℂ`. -/
def natToPnatSeq (F : ℕ → ℂ) (k : ℕ+) : ℂ := F k

@[simp] theorem pnatToNatSeq_zero (f : ℕ+ → ℂ) : pnatToNatSeq f 0 = 0 := by rfl

@[simp] theorem pnatToNatSeq_pnat (f : ℕ+ → ℂ) (k : ℕ+) : pnatToNatSeq f k = f k := by
  rw [pnatToNatSeq, dite_eq_left k.pos]; rfl

@[simp] theorem natToPnatSeq_pnatToNatSeq (f : ℕ+ → ℂ) : natToPnatSeq (pnatToNatSeq f) = f :=
  funext fun k ↦ pnatToNatSeq_pnat f k

/-- Identification of `LSeries (pnatToNatSeq f) s` with the `ℕ+`-indexed Dirichlet series
$\sum_{k \in \mathbb{N}_+} f(k) k^{-s}$. -/
theorem LSeries_pnatToNatSeq_eq_tsum (f : ℕ+ → ℂ) (s : ℂ) :
    LSeries (pnatToNatSeq f) s = ∑' k : ℕ+, f k * (k : ℂ) ^ (-s) := by
  rw [LSeries]
  have h0 : LSeries.term (pnatToNatSeq f) s 0 = 0 := by rfl
  have hsub : ∑' n : ℕ, LSeries.term (pnatToNatSeq f) s n =
      ∑' k : ℕ+, LSeries.term (pnatToNatSeq f) s (k : ℕ) := by
    refine ((PNat.coe_injective).tsum_eq fun n hn ↦ ?_).symm
    by_cases hne : n = 0
    · exact False.elim (hn (hne ▸ h0))
    · exact ⟨⟨n, Nat.pos_of_ne_zero hne⟩, rfl⟩
  rw [hsub]; refine tsum_congr fun k ↦ ?_
  rw [LSeries.term_def₀ (pnatToNatSeq_zero f), pnatToNatSeq_pnat]

/-- Equivalence between `LSeriesSummable (pnatToNatSeq f) s` and norm-summability over `ℕ+`. -/
theorem lSeriesSummable_pnatToNatSeq_iff (f : ℕ+ → ℂ) (s : ℂ) :
    LSeriesSummable (pnatToNatSeq f) s ↔ Summable (fun k : ℕ+ ↦ ‖f k‖ * (k : ℝ) ^ (-s.re)) := by
  rw [LSeriesSummable, ← summable_norm_iff]
  have h0 : ‖LSeries.term (pnatToNatSeq f) s 0‖ = 0 := by simp
  have hsub : Summable (fun n : ℕ ↦ ‖LSeries.term (pnatToNatSeq f) s n‖) ↔
      Summable (fun k : ℕ+ ↦ ‖LSeries.term (pnatToNatSeq f) s (k : ℕ)‖) := by
    refine ((PNat.coe_injective).summable_iff fun n hn ↦ ?_).symm
    by_cases hne : n = 0
    · exact hne ▸ h0
    · exact False.elim (hn ⟨⟨n, Nat.pos_of_ne_zero hne⟩, rfl⟩)
  rw [hsub]; refine summable_congr fun k ↦ ?_
  rw [LSeries.term_def₀ (pnatToNatSeq_zero f), pnatToNatSeq_pnat, norm_mul,
    ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr k.pos),
    Complex.neg_re]

/-- Finite-support Fock core $\mathrm{span}_{\mathbb{C}}\{|k\rangle : k \in \mathbb{N}_+\}$. -/
def fockFinSpan : Submodule ℂ BosonFock := Submodule.span ℂ (Set.range ket)

/-- Basis ket $|k\rangle$ viewed in `fockFinSpan`. -/
def fockFinKet (k : ℕ+) : fockFinSpan := ⟨ket k, Submodule.subset_span ⟨k, rfl⟩⟩

/-- Norm density of `fockFinSpan` in `BosonFock`. -/
theorem dense_fockFinSpan : Dense (fockFinSpan : Set BosonFock) := fun v ↦
  mem_closure_of_tendsto (hasSum_ket_repr v)
    (Eventually.of_forall fun _ ↦ Submodule.sum_mem _ fun k _ ↦
      fockFinSpan.smul_mem (v k) (fockFinKet k).2)

/-- Extensionality of endomorphisms on `fockFinSpan` via `{fockFinKet k | k : ℕ+}`. -/
theorem fockFinSpan_ext {A B : Module.End ℂ fockFinSpan}
    (h : ∀ k : ℕ+, A (fockFinKet k) = B (fockFinKet k)) : A = B := by
  ext ⟨v, hv⟩ j
  change ((A ⟨v, hv⟩ : fockFinSpan) : BosonFock) j = ((B ⟨v, hv⟩ : fockFinSpan) : BosonFock) j
  refine congrArg (fun x : BosonFock ↦ x j) ?_
  have hmain : ∀ u (hu : u ∈ fockFinSpan),
      ((A ⟨u, hu⟩ : fockFinSpan) : BosonFock) = ((B ⟨u, hu⟩ : fockFinSpan) : BosonFock) := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
        rcases hx with ⟨k, rfl⟩
        have hket : (⟨ket k, (fockFinKet k).2⟩ : fockFinSpan) = fockFinKet k := Subtype.ext rfl
        rw [hket]
        exact congrArg Subtype.val (h k)
    | zero =>
        have hz : (⟨0, fockFinSpan.zero_mem⟩ : fockFinSpan) = 0 := Subtype.ext rfl
        rw [hz, map_zero, map_zero]
    | add u1 u2 hu1 hu2 ih1 ih2 =>
        have hu1' : u1 ∈ fockFinSpan := hu1
        have hu2' : u2 ∈ fockFinSpan := hu2
        have hadd : (⟨u1 + u2, fockFinSpan.add_mem hu1' hu2'⟩ : fockFinSpan) =
            ⟨u1, hu1'⟩ + ⟨u2, hu2'⟩ := Subtype.ext rfl
        rw [hadd, map_add, map_add, Submodule.coe_add, Submodule.coe_add, ih1, ih2]
    | smul c u1 hu1 ih1 =>
        have hu1' : u1 ∈ fockFinSpan := hu1
        have hsm : (⟨c • u1, fockFinSpan.smul_mem c hu1'⟩ : fockFinSpan) =
            c • ⟨u1, hu1'⟩ := Subtype.ext rfl
        rw [hsm, map_smul, map_smul, Submodule.coe_smul, Submodule.coe_smul, ih1]
  exact hmain v hv

/-- Finite-support characterization of `fockFinSpan`. -/
theorem mem_fockFinSpan_iff (v : BosonFock) :
    v ∈ fockFinSpan ↔ Set.Finite {k : ℕ+ | v k ≠ 0} := by
  refine ⟨fun hv ↦ ?_, fun hfin ↦ ?_⟩
  · induction hv using Submodule.span_induction with
    | mem _ hx =>
        rcases hx with ⟨k, rfl⟩
        exact (Set.finite_singleton k).subset fun j hj ↦ by
          by_contra hjk; exact hj (by simp [ket_apply, show j ≠ k from hjk])
    | zero => simp
    | add _ _ _ _ hu hv =>
        exact (hu.union hv).subset fun j hj ↦ by
          rw [Set.mem_ofPred_eq, lp.coeFn_add, Pi.add_apply] at hj
          by_contra hnot; rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq] at hnot
          push Not at hnot; exact hj (by rw [hnot.1, hnot.2, add_zero])
    | smul c _ _ hu =>
        exact hu.subset fun j hj ↦ by
          rw [Set.mem_ofPred_eq, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at hj
          exact fun h0 ↦ hj (by rw [h0, mul_zero])
  · have hsum : HasSum (fun k : ℕ+ ↦ v k • ket k) (∑ k ∈ hfin.toFinset, v k • ket k) :=
      hasSum_sum_of_ne_finset_zero fun k hk ↦ by
        have hk' : v k = 0 := by_contra fun hne ↦ hk (hfin.mem_toFinset.mpr hne)
        simp [hk']
    rw [(hasSum_ket_repr v).unique hsum]
    exact fockFinSpan.sum_mem fun k _ ↦ fockFinSpan.smul_mem (v k) (fockFinKet k).2

theorem fockFinSpan_le_annihilNatDomain (n : ℕ+) : fockFinSpan ≤ annihilNatDomain n :=
  Submodule.span_le.mpr fun _ ⟨k, hk⟩ ↦ hk ▸ ket_mem_annihilNatDomain n k

theorem fockFinSpan_le_createNatDomain (n : ℕ+) : fockFinSpan ≤ createNatDomain n :=
  Submodule.span_le.mpr fun _ ⟨k, hk⟩ ↦ hk ▸ ket_mem_createNatDomain n k

theorem fockFinSpan_le_siteDomain (p : Nat.Primes) : fockFinSpan ≤ siteDomain p :=
  Submodule.span_le.mpr fun _ ⟨k, hk⟩ ↦ hk ▸ ket_mem_siteDomain p k

theorem fockFinSpan_le_numberSqrtDomain : fockFinSpan ≤ numberSqrtDomain :=
  Submodule.span_le.mpr fun _ ⟨k, hk⟩ ↦ hk ▸ ket_mem_numberSqrtDomain k

private lemma pmap_mem_fockFinSpan {T : BosonFock →ₗ.[ℂ] BosonFock} (hle : fockFinSpan ≤ T.domain)
    (hket : ∀ k : ℕ+, T ⟨ket k, hle (fockFinKet k).2⟩ ∈ fockFinSpan) {v : BosonFock}
    (hv : v ∈ fockFinSpan) : T ⟨v, hle hv⟩ ∈ fockFinSpan := by
  have h : ∀ u (hu : u ∈ fockFinSpan), T ⟨u, hle hu⟩ ∈ fockFinSpan := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem _ hx =>
        rcases hx with ⟨k, rfl⟩
        exact hket k
    | zero =>
        have hz : (⟨0, hle fockFinSpan.zero_mem⟩ : T.domain) = 0 := Subtype.ext rfl
        rw [hz, T.map_zero]; exact fockFinSpan.zero_mem
    | add u1 u2 hu1 hu2 ih1 ih2 =>
        have hu1' : u1 ∈ fockFinSpan := hu1
        have hu2' : u2 ∈ fockFinSpan := hu2
        have hadd : (⟨u1 + u2, hle (fockFinSpan.add_mem hu1' hu2')⟩ : T.domain) =
            ⟨u1, hle hu1'⟩ + ⟨u2, hle hu2'⟩ := Subtype.ext rfl
        rw [hadd, T.map_add]; exact fockFinSpan.add_mem ih1 ih2
    | smul c u1 hu1 ih1 =>
        have hu1' : u1 ∈ fockFinSpan := hu1
        have hsm : (⟨c • u1, hle (fockFinSpan.smul_mem c hu1')⟩ : T.domain) =
            c • ⟨u1, hle hu1'⟩ := Subtype.ext rfl
        rw [hsm, T.map_smul]; exact fockFinSpan.smul_mem c ih1
  exact h v hv

/-- Restriction of $\hat{a}_n$ to an endomorphism on `fockFinSpan`. -/
def annihilNatFinEndo (n : ℕ+) : Module.End ℂ fockFinSpan where
  toFun v := ⟨annihilNat n ⟨v.1, fockFinSpan_le_annihilNatDomain n v.2⟩,
    pmap_mem_fockFinSpan (fockFinSpan_le_annihilNatDomain n) (fun k ↦ by
      rw [annihilNat_ket]; split_ifs
      · exact fockFinSpan.smul_mem _ (fockFinKet _).2
      · exact fockFinSpan.zero_mem) v.2⟩
  map_add' u v := Subtype.ext (map_add (annihilNat n).toFun ⟨u.1, _⟩ ⟨v.1, _⟩)
  map_smul' c v := Subtype.ext (map_smul (annihilNat n).toFun c ⟨v.1, _⟩)

/-- Restriction of $\hat{a}_n^\dagger$ to an endomorphism on `fockFinSpan`. -/
def createNatFinEndo (n : ℕ+) : Module.End ℂ fockFinSpan where
  toFun v := ⟨createNat n ⟨v.1, fockFinSpan_le_createNatDomain n v.2⟩,
    pmap_mem_fockFinSpan (fockFinSpan_le_createNatDomain n) (fun k ↦ by
      rw [createNat_ket]; exact fockFinSpan.smul_mem _ (fockFinKet _).2) v.2⟩
  map_add' u v := Subtype.ext (map_add (createNat n).toFun ⟨u.1, _⟩ ⟨v.1, _⟩)
  map_smul' c v := Subtype.ext (map_smul (createNat n).toFun c ⟨v.1, _⟩)

@[simp] theorem annihilNatFinEndo_coe (n : ℕ+) (v : fockFinSpan) :
    (annihilNatFinEndo n v : BosonFock) =
      annihilNat n ⟨v.1, fockFinSpan_le_annihilNatDomain n v.2⟩ := by rfl

@[simp] theorem createNatFinEndo_coe (n : ℕ+) (v : fockFinSpan) :
    (createNatFinEndo n v : BosonFock) =
      createNat n ⟨v.1, fockFinSpan_le_createNatDomain n v.2⟩ := by rfl

theorem annihilNatFinEndo_one : annihilNatFinEndo 1 = 1 := by
  refine fockFinSpan_ext fun k ↦ Subtype.ext ?_
  rw [annihilNatFinEndo_coe]
  change (annihilNat 1 ⟨ket k, ket_mem_annihilNatDomain 1 k⟩ : BosonFock) = _
  rw [annihilNat_ket, dite_eq_left (one_dvd k), divExact_one_pnat,
    div_self (factWeight_ne_zero k), Complex.ofReal_one, one_smul]
  rfl

theorem annihilNatFinEndo_mul (m n : ℕ+) :
    annihilNatFinEndo m * annihilNatFinEndo n = annihilNatFinEndo (m * n) :=
  fockFinSpan_ext fun k ↦ Subtype.ext (annihilNat_mul_ket m n k)

theorem createNatFinEndo_one : createNatFinEndo 1 = 1 := by
  refine fockFinSpan_ext fun k ↦ Subtype.ext ?_
  rw [createNatFinEndo_coe]
  change (createNat 1 ⟨ket k, ket_mem_createNatDomain 1 k⟩ : BosonFock) = _
  rw [createNat_ket, mul_one, div_self (factWeight_ne_zero k), Complex.ofReal_one, one_smul]
  rfl

theorem createNatFinEndo_mul (m n : ℕ+) :
    createNatFinEndo m * createNatFinEndo n = createNatFinEndo (m * n) := by
  refine fockFinSpan_ext fun k ↦ Subtype.ext ?_
  change (createNatFinEndo m (createNatFinEndo n (fockFinKet k)) : BosonFock) = _
  have hn : createNatFinEndo n (fockFinKet k) =
      ((factWeight (k * n) / factWeight k : ℝ) : ℂ) • fockFinKet (k * n) := Subtype.ext <| by
    rw [createNatFinEndo_coe]
    change (createNat n ⟨ket k, ket_mem_createNatDomain n k⟩ : BosonFock) = _
    rw [createNat_ket]; rfl
  rw [hn, map_smul, Submodule.coe_smul, createNatFinEndo_coe, createNatFinEndo_coe]
  change _ • (createNat m ⟨ket (k * n), ket_mem_createNatDomain m (k * n)⟩ : BosonFock) =
    (createNat (m * n) ⟨ket k, ket_mem_createNatDomain (m * n) k⟩ : BosonFock)
  rw [createNat_ket, createNat_ket, smul_smul, ← Complex.ofReal_mul,
    mul_comm (factWeight (k * n) / factWeight k),
    div_mul_div_cancel₀ (factWeight_ne_zero (k * n)), mul_assoc k n m, mul_comm n m]

private lemma exists_finset_annihilNatFinEndo_zero (v : fockFinSpan) :
    ∃ K : Finset ℕ+, ∀ k ∉ K, annihilNatFinEndo k v = 0 := by
  rcases v with ⟨v, hv⟩
  induction hv using Submodule.span_induction with
  | mem _ hx =>
      rcases hx with ⟨m, rfl⟩
      refine ⟨pnatDivisors m, fun k hk ↦ Subtype.ext ?_⟩
      rw [annihilNatFinEndo_coe]
      change (annihilNat k ⟨ket m, ket_mem_annihilNatDomain k m⟩ : BosonFock) = _
      rw [annihilNat_ket, dite_eq_right (mem_pnatDivisors_iff.not.mp hk)]; rfl
  | zero =>
      exact ⟨∅, fun k _ ↦ by
        simp [show (⟨0, fockFinSpan.zero_mem⟩ : fockFinSpan) = 0 from rfl]⟩
  | add u w hu hw ihu ihw =>
      rcases ihu with ⟨Ku, hKu⟩; rcases ihw with ⟨Kw, hKw⟩
      refine ⟨Ku ∪ Kw, fun k hk ↦ ?_⟩
      have hadd : (⟨u + w, fockFinSpan.add_mem hu hw⟩ : fockFinSpan) = ⟨u, hu⟩ + ⟨w, hw⟩ := rfl
      rw [hadd, map_add, hKu k (fun h ↦ hk (Finset.subset_union_left h)),
        hKw k (fun h ↦ hk (Finset.subset_union_right h)), add_zero]
  | smul c u hu ihu =>
      rcases ihu with ⟨Ku, hKu⟩
      refine ⟨Ku, fun k hk ↦ ?_⟩
      have hsm : (⟨c • u, fockFinSpan.smul_mem c hu⟩ : fockFinSpan) = c • ⟨u, hu⟩ := rfl
      rw [hsm, map_smul, hKu k hk, smul_zero]

private lemma dirichletRingTerm_mem_fockFinSpan (f : ℕ+ → ℂ) (s : ℂ) (v : fockFinSpan) :
    (∑' k : ℕ+, (f k * (k : ℂ) ^ (-s)) • (annihilNatFinEndo k v : BosonFock)) ∈ fockFinSpan := by
  obtain ⟨K, hK⟩ := exists_finset_annihilNatFinEndo_zero v
  rw [tsum_eq_sum (s := K) fun k hk ↦ by rw [hK k hk, Submodule.coe_zero, smul_zero]]
  exact fockFinSpan.sum_mem fun k _ ↦ fockFinSpan.smul_mem _ (annihilNatFinEndo k v).2

/-- Dirichlet-ring representation endomorphism
$\hat{F}_s = \sum_{k=1}^\infty f(k) k^{-s} \hat{a}_k$ on `fockFinSpan`. -/
def dirichletRingEndo (f : ℕ+ → ℂ) (s : ℂ) : Module.End ℂ fockFinSpan where
  toFun v := ⟨∑' k : ℕ+, (f k * (k : ℂ) ^ (-s)) • (annihilNatFinEndo k v : BosonFock),
    dirichletRingTerm_mem_fockFinSpan f s v⟩
  map_add' u v := Subtype.ext <| by
    obtain ⟨Ku, hKu⟩ := exists_finset_annihilNatFinEndo_zero u
    obtain ⟨Kv, hKv⟩ := exists_finset_annihilNatFinEndo_zero v
    have hsum_u : Summable (fun k : ℕ+ ↦
        (f k * (k : ℂ) ^ (-s)) • (annihilNatFinEndo k u : BosonFock)) :=
      summable_of_ne_finset_zero (s := Ku) fun k hk ↦ by
        rw [hKu k hk, Submodule.coe_zero, smul_zero]
    have hsum_v : Summable (fun k : ℕ+ ↦
        (f k * (k : ℂ) ^ (-s)) • (annihilNatFinEndo k v : BosonFock)) :=
      summable_of_ne_finset_zero (s := Kv) fun k hk ↦ by
        rw [hKv k hk, Submodule.coe_zero, smul_zero]
    simp only [map_add, Submodule.coe_add, smul_add]
    exact hsum_u.tsum_add hsum_v
  map_smul' c v := Subtype.ext <| by
    obtain ⟨K, hK⟩ := exists_finset_annihilNatFinEndo_zero v
    have hsum : Summable (fun k : ℕ+ ↦
        (f k * (k : ℂ) ^ (-s)) • (annihilNatFinEndo k v : BosonFock)) :=
      summable_of_ne_finset_zero (s := K) fun k hk ↦ by
        rw [hK k hk, Submodule.coe_zero, smul_zero]
    have hcongr : (fun k : ℕ+ ↦
        (f k * (k : ℂ) ^ (-s)) • (annihilNatFinEndo k (c • v) : BosonFock)) =
        fun k : ℕ+ ↦ c • ((f k * (k : ℂ) ^ (-s)) • (annihilNatFinEndo k v : BosonFock)) := by
      ext k; simp only [map_smul, Submodule.coe_smul, smul_comm c]
    change (∑' k : ℕ+, (f k * (k : ℂ) ^ (-s)) • (annihilNatFinEndo k (c • v) : BosonFock)) =
      c • (∑' k : ℕ+, (f k * (k : ℂ) ^ (-s)) • (annihilNatFinEndo k v : BosonFock))
    rw [hcongr, hsum.tsum_const_smul c]

@[simp] theorem dirichletRingEndo_coe (f : ℕ+ → ℂ) (s : ℂ) (v : fockFinSpan) :
    (dirichletRingEndo f s v : BosonFock) =
      ∑' k : ℕ+, (f k * (k : ℂ) ^ (-s)) • (annihilNatFinEndo k v : BosonFock) := by rfl

/-- Dirichlet-ring operator $\hat{F}_s$ as a partial linear map on `BosonFock` with domain
`fockFinSpan`. -/
def dirichletRingCore (f : ℕ+ → ℂ) (s : ℂ) : BosonFock →ₗ.[ℂ] BosonFock where
  domain := fockFinSpan
  toFun := fockFinSpan.subtype.comp (dirichletRingEndo f s)

@[simp] theorem dirichletRingCore_domain (f : ℕ+ → ℂ) (s : ℂ) :
    (dirichletRingCore f s).domain = fockFinSpan := by rfl

theorem dirichletRingCore_apply (f : ℕ+ → ℂ) (s : ℂ) (v : fockFinSpan) :
    dirichletRingCore f s ⟨v.1, (dirichletRingCore_domain f s).symm ▸ v.2⟩ =
      ∑' k : ℕ+, (f k * (k : ℂ) ^ (-s)) •
        annihilNat k ⟨v.1, fockFinSpan_le_annihilNatDomain k v.2⟩ := by rfl

theorem dirichletRingEndo_fockFinKet (f : ℕ+ → ℂ) (s : ℂ) (m : ℕ+) :
    dirichletRingEndo f s (fockFinKet m) =
      ∑ k ∈ pnatDivisors m, (f k * (k : ℂ) ^ (-s)) • annihilNatFinEndo k (fockFinKet m) := by
  apply Subtype.ext; rw [dirichletRingEndo_coe, Submodule.coe_sum]
  exact tsum_eq_sum fun k hk ↦ by
    have hz : annihilNatFinEndo k (fockFinKet m) = 0 := Subtype.ext <| by
      rw [annihilNatFinEndo_coe]
      change (annihilNat k ⟨ket m, ket_mem_annihilNatDomain k m⟩ : BosonFock) = _
      rw [annihilNat_ket, dite_eq_right (mem_pnatDivisors_iff.not.mp hk)]; rfl
    rw [hz, Submodule.coe_zero, smul_zero]

theorem dirichletRingEndo_one (s : ℂ) :
    dirichletRingEndo (fun k : ℕ+ ↦ if k = 1 then 1 else 0) s = 1 := by
  refine fockFinSpan_ext fun m ↦ Subtype.ext ?_
  rw [dirichletRingEndo_fockFinKet, Finset.sum_eq_single (1 : ℕ+)
    (fun k _ hk ↦ by simp [hk]) (fun h ↦ False.elim (h (mem_pnatDivisors_iff.mpr (one_dvd m)))),
    ite_eq_left rfl, PNat.one_coe, Nat.cast_one, Complex.one_cpow, mul_one, one_smul,
    annihilNatFinEndo_one]

theorem dirichletRingEndo_add (f g : ℕ+ → ℂ) (s : ℂ) :
    dirichletRingEndo (f + g) s = dirichletRingEndo f s + dirichletRingEndo g s := by
  refine fockFinSpan_ext fun m ↦ Subtype.ext ?_
  simp only [LinearMap.add_apply, Submodule.coe_add, dirichletRingEndo_fockFinKet,
    Submodule.coe_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Pi.add_apply, add_mul, add_smul, Submodule.coe_add, Submodule.coe_smul]

theorem dirichletRingEndo_smul (c : ℂ) (f : ℕ+ → ℂ) (s : ℂ) :
    dirichletRingEndo (c • f) s = c • dirichletRingEndo f s := by
  refine fockFinSpan_ext fun m ↦ Subtype.ext ?_
  simp only [LinearMap.smul_apply, Submodule.coe_smul, dirichletRingEndo_fockFinKet,
    Submodule.coe_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul, mul_assoc, smul_smul]

/-- Dirichlet-convolution product law $\hat{F}_s \hat{G}_s = \hat{H}_s$ for $h = f \star g$ on
`fockFinSpan`. -/
theorem dirichletRingEndo_comp (f g : ℕ+ → ℂ) (s : ℂ) :
    dirichletRingEndo f s * dirichletRingEndo g s =
      dirichletRingEndo (natToPnatSeq (pnatToNatSeq f ⍟ pnatToNatSeq g)) s := by
  refine fockFinSpan_ext fun m ↦ ?_
  change dirichletRingEndo f s (dirichletRingEndo g s (fockFinKet m)) = _
  rw [dirichletRingEndo_fockFinKet g s m, map_sum]
  have hinner : ∀ k ∈ pnatDivisors m,
      dirichletRingEndo f s ((g k * (k : ℂ) ^ (-s)) • annihilNatFinEndo k (fockFinKet m)) =
        ∑ j ∈ pnatDivisors m, (f j * g k * ((j * k : ℕ+) : ℂ) ^ (-s)) •
          annihilNatFinEndo (j * k) (fockFinKet m) := fun k hk ↦ by
    rw [map_smul]
    have hann_k : (annihilNatFinEndo k (fockFinKet m) : fockFinSpan) =
        ((factWeight m / factWeight (PNat.divExact m k) : ℝ) : ℂ) •
          fockFinKet (PNat.divExact m k) := Subtype.ext <| by
      rw [annihilNatFinEndo_coe]
      change (annihilNat k ⟨ket m, ket_mem_annihilNatDomain k m⟩ : BosonFock) = _
      rw [annihilNat_ket, dite_eq_left (mem_pnatDivisors_iff.mp hk)]; rfl
    have hj_sub : pnatDivisors (PNat.divExact m k) ⊆ pnatDivisors m := fun j hj ↦
      mem_pnatDivisors_iff.mpr ((mem_pnatDivisors_iff.mp hj).trans
        ⟨k, (PNat.mul_div_exact (mem_pnatDivisors_iff.mp hk)).symm.trans (mul_comm _ _)⟩)
    rw [hann_k, map_smul, dirichletRingEndo_fockFinKet, Finset.smul_sum, Finset.smul_sum]
    have hsum_sub : (∑ j ∈ pnatDivisors (PNat.divExact m k),
        (g k * (k : ℂ) ^ (-s)) • ((factWeight m / factWeight (PNat.divExact m k) : ℝ) : ℂ) •
          (f j * (j : ℂ) ^ (-s)) • annihilNatFinEndo j (fockFinKet (PNat.divExact m k))) =
        ∑ j ∈ pnatDivisors m,
          (g k * (k : ℂ) ^ (-s)) • ((factWeight m / factWeight (PNat.divExact m k) : ℝ) : ℂ) •
            (f j * (j : ℂ) ^ (-s)) • annihilNatFinEndo j (fockFinKet (PNat.divExact m k)) := by
      refine Finset.sum_subset hj_sub fun j _ hj ↦ ?_
      have h0 : annihilNatFinEndo j (fockFinKet (PNat.divExact m k)) = 0 := Subtype.ext <| by
        rw [annihilNatFinEndo_coe]
        change (annihilNat j ⟨ket _, ket_mem_annihilNatDomain j _⟩ : BosonFock) = _
        rw [annihilNat_ket, dite_eq_right (mem_pnatDivisors_iff.not.mp hj)]; rfl
      rw [h0, smul_zero, smul_zero, smul_zero]
    rw [hsum_sub]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hmul_a : ((factWeight m / factWeight (PNat.divExact m k) : ℝ) : ℂ) •
          annihilNatFinEndo j (fockFinKet (PNat.divExact m k)) =
        annihilNatFinEndo (j * k) (fockFinKet m) := by
      rw [← annihilNatFinEndo_mul, mul_apply_eq_comp, ← map_smul, hann_k]
    rw [smul_comm ((factWeight m / factWeight (PNat.divExact m k) : ℝ) : ℂ), hmul_a, smul_smul,
      pnat_cpow_neg_mul j k s]
    congr 1; ring
  rw [Finset.sum_congr rfl hinner, dirichletRingEndo_fockFinKet]
  let P := pnatDivisors m
  have hsplit : ∀ k ∈ P, ∀ j ∈ P,
      (f j * g k * ((j * k : ℕ+) : ℂ) ^ (-s)) • annihilNatFinEndo (j * k) (fockFinKet m) =
        ∑ d ∈ P, if j * k = d then (f j * g k * (d : ℂ) ^ (-s)) •
          annihilNatFinEndo d (fockFinKet m) else 0 := fun k _ j _ ↦ by
    by_cases hjk : j * k ∈ P
    · rw [Finset.sum_eq_single (j * k) (fun d _ hd ↦ ite_eq_right hd.symm)
        (fun h ↦ False.elim (h hjk)), ite_eq_left rfl]
    · have hz : annihilNatFinEndo (j * k) (fockFinKet m) = 0 := Subtype.ext <| by
        rw [annihilNatFinEndo_coe]
        change (annihilNat (j * k) ⟨ket m, ket_mem_annihilNatDomain (j * k) m⟩ : BosonFock) = _
        rw [annihilNat_ket, dite_eq_right (mem_pnatDivisors_iff.not.mp hjk)]; rfl
      rw [hz, smul_zero]
      exact (Finset.sum_eq_zero fun d hdP ↦ by
        split_ifs with hd
        · exact False.elim (hjk (hd ▸ hdP))
        · rfl).symm
  have hcollapse : ∀ d ∈ P,
      ∑ k ∈ P, ∑ j ∈ P, (if j * k = d then (f j * g k * (d : ℂ) ^ (-s)) •
        annihilNatFinEndo d (fockFinKet m) else 0) =
      (natToPnatSeq (pnatToNatSeq f ⍟ pnatToNatSeq g) d * (d : ℂ) ^ (-s)) •
        annihilNatFinEndo d (fockFinKet m) := fun d hd ↦ by
    have hite : ∀ k j : ℕ+, (if j * k = d then (f j * g k * (d : ℂ) ^ (-s)) •
          annihilNatFinEndo d (fockFinKet m) else 0) =
        (if j * k = d then f j * g k * (d : ℂ) ^ (-s) else 0) •
          annihilNatFinEndo d (fockFinKet m) := fun k j ↦ by split_ifs <;> simp
    simp_rw [hite, ← Finset.sum_smul]
    congr 1
    have hcoeff : ∑ k ∈ P, ∑ j ∈ P, (if j * k = d then f j * g k * (d : ℂ) ^ (-s) else 0) =
        (∑ p ∈ (d : ℕ).divisorsAntidiagonal, pnatToNatSeq f p.1 * pnatToNatSeq g p.2) *
          (d : ℂ) ^ (-s) := by
      rw [Finset.sum_mul, ← Finset.sum_product', ← Finset.sum_filter]
      refine (Finset.sum_bij
        (i := fun p hp ↦ (⟨p.2, Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_divisorsAntidiagonal
            hp).2⟩,
          ⟨p.1, Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_divisorsAntidiagonal hp).1⟩))
        (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_) (fun x hx ↦ ?_) (fun p hp ↦ ?_)).symm
      · have hmul : p.1 * p.2 = d := (Nat.mem_divisorsAntidiagonal.mp hp).1
        have hdm : d ∣ m := mem_pnatDivisors_iff.mp hd
        have hpos := Nat.ne_zero_of_mem_divisorsAntidiagonal hp
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨mem_pnatDivisors_iff.mpr ?_,
          mem_pnatDivisors_iff.mpr ?_⟩, PNat.coe_injective hmul⟩
        · exact (PNat.dvd_iff.mpr ⟨p.1, hmul.symm.trans (mul_comm _ _)⟩).trans hdm
        · exact (PNat.dvd_iff.mpr ⟨p.2, hmul.symm⟩).trans hdm
      · exact Prod.ext (congrArg PNat.val (Prod.mk.inj h).2)
          (congrArg PNat.val (Prod.mk.inj h).1)
      · rcases Finset.mem_filter.mp hx with ⟨_, hxd⟩
        have hmem : ((x.2 : ℕ), (x.1 : ℕ)) ∈ (d : ℕ).divisorsAntidiagonal :=
          Nat.mem_divisorsAntidiagonal.mpr ⟨congrArg PNat.val hxd, d.ne_zero⟩
        exact ⟨((x.2 : ℕ), (x.1 : ℕ)), hmem, Prod.ext (PNat.coe_injective rfl)
          (PNat.coe_injective rfl)⟩
      · have hpos := Nat.ne_zero_of_mem_divisorsAntidiagonal hp
        dsimp only
        rw [pnatToNatSeq, dite_eq_left (Nat.pos_of_ne_zero hpos.1),
          pnatToNatSeq, dite_eq_left (Nat.pos_of_ne_zero hpos.2)]
    rw [hcoeff, natToPnatSeq, LSeries.convolution_def]
  calc ∑ k ∈ P, ∑ j ∈ P, (f j * g k * ((j * k : ℕ+) : ℂ) ^ (-s)) •
          annihilNatFinEndo (j * k) (fockFinKet m)
    _ = ∑ k ∈ P, ∑ j ∈ P, ∑ d ∈ P, if j * k = d then
          (f j * g k * (d : ℂ) ^ (-s)) • annihilNatFinEndo d (fockFinKet m) else 0 :=
        Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun j hj ↦ hsplit k hk j hj
    _ = ∑ k ∈ P, ∑ d ∈ P, ∑ j ∈ P, if j * k = d then
          (f j * g k * (d : ℂ) ^ (-s)) • annihilNatFinEndo d (fockFinKet m) else 0 :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ d ∈ P, ∑ k ∈ P, ∑ j ∈ P, if j * k = d then
          (f j * g k * (d : ℂ) ^ (-s)) • annihilNatFinEndo d (fockFinKet m) else 0 :=
        Finset.sum_comm
    _ = ∑ d ∈ P, (natToPnatSeq (pnatToNatSeq f ⍟ pnatToNatSeq g) d * (d : ℂ) ^ (-s)) •
          annihilNatFinEndo d (fockFinKet m) := Finset.sum_congr rfl hcollapse

end Papers.arxiv_2412_05991

end
