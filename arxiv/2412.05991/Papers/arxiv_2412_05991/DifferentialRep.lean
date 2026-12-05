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

public import Mathlib.Analysis.Analytic.Basic
public import Papers.arxiv_2412_05991.FiniteBoseHubbard
public import Papers.arxiv_2412_05991.ResolutionOfIdentity
public import TauCeti.Analysis.Complex.Wirtinger.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.FDeriv.OfReal

/-!
# Differential Bargmann Representation and Finite-Site Dimer Bridge

Formalizes Subsection 6.4 (lines 1017–1056) of `arXiv:2412.05991v1` under standard Lean axioms:

* Domain witness `siteDomainCounterexample` showing `siteDomain p < ⊤` (`exists_notMem_siteDomain`),
  clarifying the informal $\ell_2(\mathbb{N})$ wording in `\label{a_p_star_psi}` and
  `\label{a_p_psi}`, alongside weak adjoint formulations valid for all `ψ : BosonFock`.
* Scaled Bargmann–Dirichlet representation `bargmannRep`, power-series
  expansion `hasSum_bargmannRep`, and entire coordinate holomorphicity
  `differentiable_bargmannRep_update` and `analyticOnNhd_bargmannRep_update`.
* Differential action of creation, annihilation, and number operators via
  `TauCeti.conjWirtingerDeriv` and the cutoff resolution of the identity
  `resolution_of_identity_inner_annihilSite`.
* Polynomial dimer map `dimerKet` bridging Fock operators on sites $2$ and $3$ to
  `FiniteBoseHubbard.finiteHoppingDeriv`, `FiniteBoseHubbard.finiteNumberDeriv`, and
  `FiniteBoseHubbard.finiteHoppingDeriv_dimer`.

## Source correspondence

Corresponds to `arXiv:2412.05991v1`, Subsection 6.4 (`\label{a_p_star_psi}`, and the dimer example
lines 1050–1055).

## Formalization Notes

In `arXiv:2412.05991v1`, Subsection 6.4, `\label{a_p_star_psi}` (line 1021) and `\label{a_p_psi}`
(line 1031) state the inner-product formulas "for any $|\psi\rangle \in \ell_2(\mathbb{N})$",
whereas $\hat{a}_p$ and $\hat{a}_p^\dagger$ are defined only on `siteDomain p`,
a proper dense subspace (`exists_notMem_siteDomain`). The identities hold literally for all
`ψ ∈ siteDomain p`, and in weak adjoint form (`inner_annihilSite_genNcs`,
`inner_createSite_genNcs_eq_wirtinger`) for all `ψ : BosonFock`.
-/

public section

noncomputable section

open Complex Filter Finset MvPolynomial
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap NNReal Topology

namespace Papers.arxiv_2412_05991

/-! ### Arithmetic, conjugation, and prime-product helpers -/

/-- Prime-weighted $\ell^2$ membership is invariant under coordinatewise complex conjugation. -/
theorem isPrimeWeightedL2_star_iff {σ : ℝ} {w : Nat.Primes → ℂ} :
    IsPrimeWeightedL2 σ (fun q ↦ star (w q)) ↔ IsPrimeWeightedL2 σ w := by
  simp [isPrimeWeightedL2_iff]

private lemma primeWeightedNormSq_star (σ : ℝ) (w : Nat.Primes → ℂ) :
    primeWeightedNormSq σ (fun q ↦ star (w q)) = primeWeightedNormSq σ w := by
  simp [primeWeightedNormSq_def]

private lemma star_pnat_cpow_neg_diff (k : ℕ+) (s : ℂ) :
    star ((k : ℂ) ^ (-s)) = (k : ℂ) ^ (-star s) := by
  have harg : ((k : ℝ) : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg _)]; exact Real.pi_ne_zero.symm
  symm
  rw [← Complex.ofReal_natCast, Complex.star_def, ← map_neg, Complex.cpow_conj _ _ harg,
    Complex.conj_ofReal]

private lemma cpow_star_sub_two_re (p : Nat.Primes) (s : ℂ) :
    (p : ℂ) ^ (star s) * (((p : ℝ) ^ (-2 * s.re) : ℝ) : ℂ) = (p : ℂ) ^ (-s) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr p.prop.pos
  have hp0 : ((p : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  have hreal : (((p : ℝ) ^ (-2 * s.re) : ℝ) : ℂ) = ((p : ℝ) : ℂ) ^ ((-2 * s.re : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow hp.le]
  have hexp : star s + ((-2 * s.re : ℝ) : ℂ) = -s := by
    apply Complex.ext
    · simp; ring
    · simp
  rw [← Complex.ofReal_natCast, hreal, ← Complex.cpow_add _ _ hp0, hexp]

private lemma cpow_star_mul_neg_star (p : Nat.Primes) (s : ℂ) :
    (p : ℂ) ^ (star s) * (p : ℂ) ^ (-star s) = 1 := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.prop.ne_zero
  rw [← Complex.cpow_add _ _ hp0, add_neg_cancel, Complex.cpow_zero]

private lemma pnat_mul_cpow_diff (a b : ℕ+) (z : ℂ) :
    ((a * b : ℕ+) : ℂ) ^ z = (a : ℂ) ^ z * (b : ℂ) ^ z := by
  rw [PNat.mul_coe, Nat.cast_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast]
  exact Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _) z

private lemma divExact_mul_right_diff (k n : ℕ+) : PNat.divExact (k * n) n = k :=
  mul_left_cancel (a := n) ((PNat.mul_div_exact (dvd_mul_left n k)).trans (mul_comm k n))

private lemma mul_self_sqrt_ofReal_diff (r : ℝ) (hr : 0 ≤ r) (z : ℂ) :
    ((Real.sqrt r : ℝ) : ℂ) * (((Real.sqrt r : ℝ) : ℂ) * z) = (r : ℂ) * z := by
  calc
    ((Real.sqrt r : ℝ) : ℂ) * (((Real.sqrt r : ℝ) : ℂ) * z)
      = ((Real.sqrt r * Real.sqrt r : ℝ) : ℂ) * z := by push_cast; ring
    _ = (r : ℂ) * z := by rw [Real.mul_self_sqrt hr]

private lemma pnatPrimeProd_update_eq (w : Nat.Primes → ℂ) (p : Nat.Primes) (u : ℂ)
    (k : ℕ+) :
    pnatPrimeProd (Function.update w p u) k =
      u ^ primeExp p k * pnatPrimeProd (Function.update w p 1) k := by
  let S : Finset Nat.Primes := insert p (primeFactorFinset k)
  rw [pnatPrimeProd_eq_prod_of_subset _ (Finset.subset_insert p _),
    pnatPrimeProd_eq_prod_of_subset _ (Finset.subset_insert p _),
    ← Finset.mul_prod_erase S _ (Finset.mem_insert_self p _),
    ← Finset.mul_prod_erase S _ (Finset.mem_insert_self p _)]
  simp only [Function.update_self, one_pow, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun q hq ↦ ?_
  rw [Function.update_of_ne (Finset.mem_erase.mp hq).1,
    Function.update_of_ne (Finset.mem_erase.mp hq).1]

private lemma pnatPrimeProd_update_self_mul (w : Nat.Primes → ℂ) (p : Nat.Primes) (j : ℕ+) :
    pnatPrimeProd (Function.update w p 1) (j * (p : ℕ+)) * w p ^ primeExp p j =
      pnatPrimeProd w j := by
  rw [pnatPrimeProd_mul, pnatPrimeProd_prime, Function.update_self, mul_one, mul_comm]
  exact (pnatPrimeProd_update_eq w p (w p) j).symm.trans (by simp)

/-! ### 1. Domain restriction counterexample (`siteDomainCounterexample`) -/

private lemma prime_pow_succ_inj (p : Nat.Primes) :
    Function.Injective (fun m : ℕ ↦ (p : ℕ+) ^ (m + 1)) := fun m₁ m₂ h ↦ by
  have h' := congrArg (primeExp p) h
  simpa [primeExp_pow, primeExp_prime] using h'

private lemma primeFactorFinset_prime_pow_succ (p : Nat.Primes) (m : ℕ) :
    primeFactorFinset ((p : ℕ+) ^ (m + 1)) ⊆ ({p} : Finset Nat.Primes) := fun q hq ↦ by
  rw [mem_primeFactorFinset_iff, PNat.dvd_iff, PNat.pow_coe, Nat.Primes.coe_pnat_nat,
    Nat.Primes.coe_pnat_nat] at hq
  rcases p.prop.eq_one_or_self_of_dvd q (q.prop.dvd_of_dvd_pow hq) with h1 | hqp
  · exact False.elim (q.prop.ne_one h1)
  · exact Finset.mem_singleton.mpr (Subtype.ext hqp)

private lemma one_lt_prime_pow_succ (p : Nat.Primes) (m : ℕ) :
    (1 : ℕ+) < (p : ℕ+) ^ (m + 1) := by
  rw [← PNat.coe_lt_coe, PNat.one_coe, PNat.pow_coe, Nat.Primes.coe_pnat_nat]
  exact one_lt_pow₀ p.prop.one_lt (Nat.succ_ne_zero m)

private lemma mem_range_prime_pow_succ_of_subset {p : Nat.Primes} {k : ℕ+}
    (hsub : primeFactorFinset k ⊆ {p}) (hk : 1 < k) :
    k ∈ Set.range (fun m : ℕ ↦ (p : ℕ+) ^ (m + 1)) := by
  have hprod : k = (p : ℕ+) ^ primeExp p k := by
    have hs := (prod_primeExp_eq_self_of_subset hsub).symm
    simpa using hs
  have hexp : primeExp p k ≠ 0 := by
    intro h0
    rw [h0, pow_zero] at hprod
    exact (hprod ▸ hk).false
  refine ⟨primeExp p k - 1, ?_⟩
  dsimp only
  rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hexp), ← hprod]

/-- Explicit Fock vector $\psi^{(p)} = \sum_{m=1}^\infty \frac{1}{m} |p^m\rangle$ belonging to
`BosonFock` (`\ell^2(\mathbb{N}_+)`) but outside `siteDomain p`. -/
def siteDomainCounterexample (p : Nat.Primes) : BosonFock :=
  ⟨fun k : ℕ+ ↦ if primeFactorFinset k ⊆ {p} ∧ 1 < k then (primeExp p k : ℂ)⁻¹ else 0, by
    apply memℓp_gen
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    have hsupp : ∀ k ∉ Set.range (fun m : ℕ ↦ (p : ℕ+) ^ (m + 1)),
        ‖if primeFactorFinset k ⊆ {p} ∧ 1 < k then (primeExp p k : ℂ)⁻¹ else 0‖ ^ 2 = 0 :=
      fun k hk ↦ by
        have hnot : ¬ (primeFactorFinset k ⊆ {p} ∧ 1 < k) :=
          fun h ↦ hk (mem_range_prime_pow_succ_of_subset h.1 h.2)
        rw [ite_eq_right hnot, norm_zero, sq, mul_zero]
    rw [← (prime_pow_succ_inj p).summable_iff hsupp]
    have hpow : Summable (fun m : ℕ ↦ 1 / ((m + 1 : ℕ) : ℝ) ^ 2) :=
      (summable_nat_add_iff 1).mpr ((Real.summable_one_div_nat_pow (p := 2)).mpr one_lt_two)
    refine hpow.congr fun m ↦ ?_
    dsimp only [Function.comp_apply]
    have h1 := primeFactorFinset_prime_pow_succ p m
    have h2 := one_lt_prime_pow_succ p m
    rw [ite_eq_left ⟨h1, h2⟩, primeExp_prime_pow, ite_eq_left rfl, norm_inv,
      Complex.norm_natCast, inv_pow, one_div]⟩

@[simp] theorem siteDomainCounterexample_apply (p : Nat.Primes) (k : ℕ+) :
    siteDomainCounterexample p k =
      if primeFactorFinset k ⊆ {p} ∧ 1 < k then (primeExp p k : ℂ)⁻¹ else 0 := by rfl

/-- The vector `siteDomainCounterexample p` does not belong to `siteDomain p`. -/
theorem siteDomainCounterexample_notMem_siteDomain (p : Nat.Primes) :
    siteDomainCounterexample p ∉ siteDomain p := by
  rw [mem_siteDomain_iff]
  have hsupp : ∀ k ∉ Set.range (fun m : ℕ ↦ (p : ℕ+) ^ (m + 1)),
      ‖siteDomainCounterexample p k‖ ^ 2 * (primeExp p k : ℝ) = 0 := fun k hk ↦ by
    have hnot : ¬ (primeFactorFinset k ⊆ {p} ∧ 1 < k) :=
      fun h ↦ hk (mem_range_prime_pow_succ_of_subset h.1 h.2)
    erw [siteDomainCounterexample_apply]
    rw [ite_eq_right hnot, norm_zero, sq, mul_zero, zero_mul]
  rw [← (prime_pow_succ_inj p).summable_iff hsupp]
  have hcongr : ((fun x ↦ ‖siteDomainCounterexample p x‖ ^ 2 * (primeExp p x : ℝ)) ∘
      fun m : ℕ ↦ (p : ℕ+) ^ (m + 1)) =
      fun m : ℕ ↦ 1 / ((m + 1 : ℕ) : ℝ) := funext fun m ↦ by
    dsimp only [Function.comp_apply]
    have h1 := primeFactorFinset_prime_pow_succ p m
    have h2 := one_lt_prime_pow_succ p m
    erw [siteDomainCounterexample_apply]
    rw [ite_eq_left ⟨h1, h2⟩, primeExp_prime_pow, ite_eq_left rfl, norm_inv,
      Complex.norm_natCast]
    have hm : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [sq, one_div, mul_assoc, inv_mul_cancel₀ hm, mul_one]
  rw [hcongr]
  exact (summable_nat_add_iff 1).not.mpr Real.not_summable_one_div_natCast

/-- Domain-restriction witness for lines 1021 and 1031: `siteDomain p` is a proper subspace of
`BosonFock`. -/
theorem exists_notMem_siteDomain (p : Nat.Primes) :
    ∃ ψ : BosonFock, ψ ∉ siteDomain p :=
  ⟨siteDomainCounterexample p, siteDomainCounterexample_notMem_siteDomain p⟩

/-! ### 2. Scaled Bargmann–Dirichlet representation and coordinate holomorphicity -/

/-- Scaled Bargmann–Dirichlet representation
$f_\psi(s^*, \vec{w}) = e^{P_1(2\sigma, |\vec{w}|^2)/2} \langle s, \vec{w}^* | \psi\rangle$. -/
def bargmannRep (s : ℂ) (w : Nat.Primes → ℂ) (ψ : BosonFock) : ℂ :=
  (Real.exp (primeWeightedNormSq s.re w / 2) : ℂ) * ⟪genNcs s (fun q ↦ star (w q)), ψ⟫_ℂ

theorem bargmannRep_def (s : ℂ) (w : Nat.Primes → ℂ) (ψ : BosonFock) :
    bargmannRep s w ψ =
      (Real.exp (primeWeightedNormSq s.re w / 2) : ℂ) *
        ⟪genNcs s (fun q ↦ star (w q)), ψ⟫_ℂ := by rfl

/-- Matching `\label{complex_rep}` at conjugated coordinates $w_q = z_q^*$:
$f_\psi(s^*, \vec{z}^*) = e^{P_1(2\sigma, |\vec{z}|^2)/2} \langle s, \vec{z} | \psi\rangle$. -/
theorem bargmannRep_conj_eq (s : ℂ) (z : Nat.Primes → ℂ) (ψ : BosonFock) :
    bargmannRep s (fun q ↦ star (z q)) ψ =
      (Real.exp (primeWeightedNormSq s.re z / 2) : ℂ) * ⟪genNcs s z, ψ⟫_ℂ := by
  rw [bargmannRep_def, primeWeightedNormSq_star]
  simp only [star_star]

/-- Cancellation of the Gaussian factor:
$f_\psi(s^*, \vec{w}) = \langle s, \vec{w}^* |_{\mathrm{unnorm}} \mid \psi\rangle$ for all
`ψ : BosonFock`. -/
theorem bargmannRep_eq_inner_genNcsUnnorm (s : ℂ) (w : Nat.Primes → ℂ) (ψ : BosonFock) :
    bargmannRep s w ψ = ⟪genNcsUnnorm s (fun q ↦ star (w q)), ψ⟫_ℂ := by
  rw [bargmannRep_def, genNcs_def, primeWeightedNormSq_star, inner_smul_left,
    starRingEnd_apply, Complex.star_def, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
    ← Real.exp_add]
  have h0 : primeWeightedNormSq s.re w / 2 + -primeWeightedNormSq s.re w / 2 = 0 := by ring
  rw [h0, Real.exp_zero, Complex.ofReal_one, one_mul]

@[simp] theorem bargmannRep_zero (s : ℂ) (w : Nat.Primes → ℂ) : bargmannRep s w 0 = 0 := by
  rw [bargmannRep_def, inner_zero_right, mul_zero]

theorem bargmannRep_add (s : ℂ) (w : Nat.Primes → ℂ) (u v : BosonFock) :
    bargmannRep s w (u + v) = bargmannRep s w u + bargmannRep s w v := by
  simp only [bargmannRep_def, inner_add_right, mul_add]

theorem bargmannRep_sub (s : ℂ) (w : Nat.Primes → ℂ) (u v : BosonFock) :
    bargmannRep s w (u - v) = bargmannRep s w u - bargmannRep s w v := by
  simp only [bargmannRep_def, inner_sub_right, mul_sub]

theorem bargmannRep_smul (s : ℂ) (w : Nat.Primes → ℂ) (c : ℂ) (ψ : BosonFock) :
    bargmannRep s w (c • ψ) = c * bargmannRep s w ψ := by
  rw [bargmannRep_def, bargmannRep_def, inner_smul_right]; ring

private lemma bargmannRep_sum {ι : Type*} (s : ℂ) (w : Nat.Primes → ℂ)
    (F : Finset ι) (f : ι → BosonFock) :
    bargmannRep s w (∑ i ∈ F, f i) = ∑ i ∈ F, bargmannRep s w (f i) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert _ _ h ih => rw [sum_insert h, sum_insert h, bargmannRep_add, ih]

private lemma star_genNcsUnnorm_apply {s : ℂ} {w : Nat.Primes → ℂ}
    (hw : IsPrimeWeightedL2 s.re w) (k : ℕ+) :
    star (genNcsUnnorm s (fun q ↦ star (w q)) k) =
      ((k : ℂ) ^ (-star s) / (factWeight k : ℂ)) * pnatPrimeProd w k := by
  have hw' : IsPrimeWeightedL2 s.re (fun q ↦ star (w q)) := isPrimeWeightedL2_star_iff.mpr hw
  rw [genNcsUnnorm_apply hw' k, star_mul, star_div₀, star_pnat_cpow_neg_diff, Complex.star_def,
    Complex.conj_ofReal, ← Complex.star_def, star_pnatPrimeProd]
  simp only [star_star]
  rw [mul_comm]

/-- Evaluation of `bargmannRep` on a basis ket $|k\rangle$. -/
theorem bargmannRep_ket {s : ℂ} {w : Nat.Primes → ℂ} (hw : IsPrimeWeightedL2 s.re w)
    (k : ℕ+) :
    bargmannRep s w (ket k) = ((k : ℂ) ^ (-star s) / (factWeight k : ℂ)) * pnatPrimeProd w k := by
  rw [bargmannRep_eq_inner_genNcsUnnorm, inner_ket_right, star_genNcsUnnorm_apply hw k]

/-- Power-series expansion of `bargmannRep s w ψ` valid for every `ψ : BosonFock`:
$f_\psi(s^*, \vec{w}) = \sum_{k \in \mathbb{N}_+} \frac{k^{-s^*}}{x_k}
\left(\prod_{p \mid k} w_p^{a_p(k)}\right) \psi_k$. -/
theorem hasSum_bargmannRep {s : ℂ} {w : Nat.Primes → ℂ} (hw : IsPrimeWeightedL2 s.re w)
    (ψ : BosonFock) :
    HasSum (fun k : ℕ+ ↦ ((k : ℂ) ^ (-star s) / (factWeight k : ℂ)) * pnatPrimeProd w k * ψ k)
      (bargmannRep s w ψ) := by
  rw [bargmannRep_eq_inner_genNcsUnnorm]
  have hsum : HasSum (fun k : ℕ+ ↦ ⟪genNcsUnnorm s (fun q ↦ star (w q)) k, ψ k⟫_ℂ)
      ⟪genNcsUnnorm s (fun q ↦ star (w q)), ψ⟫_ℂ := by
    rw [lp.inner_eq_tsum]
    exact (lp.summable_inner (genNcsUnnorm s (fun q ↦ star (w q))) ψ).hasSum
  refine hsum.congr_fun fun k ↦ ?_
  rw [RCLike.inner_apply, starRingEnd_apply, mul_comm, star_genNcsUnnorm_apply hw k]

private lemma bargmannRep_term_eq {s : ℂ} (w : Nat.Primes → ℂ) (p : Nat.Primes) (ψ : BosonFock)
    (k : ℕ+) (u : ℂ) :
    ((k : ℂ) ^ (-star s) / (factWeight k : ℂ)) * pnatPrimeProd (Function.update w p u) k * ψ k =
      (((k : ℂ) ^ (-star s) / (factWeight k : ℂ)) * pnatPrimeProd (Function.update w p 1) k * ψ k)
        * u ^ primeExp p k := by
  rw [pnatPrimeProd_update_eq]; ring

private lemma nat_mul_rpow_sub_one_le (n : ℕ) {r R : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ R) :
    (n : ℝ) * r ^ (n - 1) ≤ (2 * max R 1) ^ n := by
  have hm1 : 1 ≤ max R 1 := le_max_right R 1
  have hrM : r ≤ max R 1 := hr.trans (le_max_left R 1)
  rcases n with _ | n
  · simp
  · have hn2 : ((n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := n + 1)).le
    have hp1 : r ^ n ≤ (max R 1) ^ n := pow_le_pow_left₀ hr0 hrM n
    have hp2 : (max R 1) ^ n ≤ (max R 1) ^ (n + 1) :=
      pow_le_pow_right₀ hm1 (Nat.le_succ n)
    calc ((n + 1 : ℕ) : ℝ) * r ^ (n + 1 - 1)
        = ((n + 1 : ℕ) : ℝ) * r ^ n := by simp
      _ ≤ (2 : ℝ) ^ (n + 1) * (max R 1) ^ (n + 1) :=
          mul_le_mul hn2 (hp1.trans hp2) (pow_nonneg hr0 n) (by positivity)
      _ = (2 * max R 1) ^ (n + 1) := by rw [mul_pow]

private lemma summable_lp_norm_mul_diff {u v : BosonFock} :
    Summable (fun k : ℕ+ ↦ ‖u k‖ * ‖v k‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
    (((summable_lp_norm_sq u).add (summable_lp_norm_sq v)).div_const 2)
  nlinarith [sq_nonneg (‖u k‖ - ‖v k‖)]

private lemma hasDerivAt_bargmannRep_update {s : ℂ} {w : Nat.Primes → ℂ}
    (hw : IsPrimeWeightedL2 s.re w) (p : Nat.Primes) (ψ : BosonFock) (x : ℂ) :
    HasDerivAt (fun u : ℂ ↦ bargmannRep s (Function.update w p u) ψ)
      (∑' k : ℕ+, (((k : ℂ) ^ (-star s) / (factWeight k : ℂ)) *
        pnatPrimeProd (Function.update w p 1) k * ψ k) *
        ((primeExp p k : ℂ) * x ^ (primeExp p k - 1))) x := by
  let R : ℝ := ‖x‖ + 1
  have hR : 0 < R := by positivity
  let M : ℝ := 2 * max R 1
  have hM : 0 ≤ M := by positivity
  let wM : Nat.Primes → ℂ := Function.update w p (M : ℂ)
  have hwM : IsPrimeWeightedL2 s.re wM :=
    isPrimeWeightedL2_of_eq_outside_finset (F := {p}) hw fun q hq ↦ by
      rw [Finset.mem_singleton] at hq; exact Function.update_of_ne hq _ w
  have hwM' : IsPrimeWeightedL2 s.re (fun q ↦ star (wM q)) := isPrimeWeightedL2_star_iff.mpr hwM
  let g : ℕ+ → ℂ → ℂ := fun k u ↦
    (((k : ℂ) ^ (-star s) / (factWeight k : ℂ)) * pnatPrimeProd (Function.update w p 1) k * ψ k) *
      u ^ primeExp p k
  let g' : ℕ+ → ℂ → ℂ := fun k u ↦
    (((k : ℂ) ^ (-star s) / (factWeight k : ℂ)) * pnatPrimeProd (Function.update w p 1) k * ψ k) *
      ((primeExp p k : ℂ) * u ^ (primeExp p k - 1))
  let bound : ℕ+ → ℝ := fun k ↦ ‖genNcsUnnorm s (fun q ↦ star (wM q)) k‖ * ‖ψ k‖
  have hbound_sum : Summable bound := summable_lp_norm_mul_diff
  have hg_deriv : ∀ (k : ℕ+) (y : ℂ), y ∈ Metric.ball (0 : ℂ) R → HasDerivAt (g k) (g' k y) y :=
    fun k y _ ↦ (hasDerivAt_pow (primeExp p k) y).const_mul _
  have hg_le : ∀ (k : ℕ+) (y : ℂ), y ∈ Metric.ball (0 : ℂ) R → ‖g' k y‖ ≤ bound k :=
    fun k y hy ↦ by
      rw [Metric.mem_ball, dist_zero_right] at hy
      have hcoeff : ‖((k : ℂ) ^ (-star s) / (factWeight k : ℂ)) *
          pnatPrimeProd (Function.update w p 1) k * (M : ℂ) ^ primeExp p k‖ =
          ‖genNcsUnnorm s (fun q ↦ star (wM q)) k‖ := by
        rw [mul_assoc ((k : ℂ) ^ (-star s) / (factWeight k : ℂ)),
          mul_comm _ ((M : ℂ) ^ primeExp p k), ← pnatPrimeProd_update_eq w p (M : ℂ) k]
        erw [← star_genNcsUnnorm_apply hwM k, norm_star]
      have hpow : ‖(primeExp p k : ℂ) * y ^ (primeExp p k - 1)‖ ≤ M ^ primeExp p k := by
        rw [norm_mul, Complex.norm_natCast, norm_pow]
        exact nat_mul_rpow_sub_one_le (primeExp p k) (norm_nonneg y) hy.le
      have hMpow : ‖(M : ℂ) ^ primeExp p k‖ = M ^ primeExp p k := by
        rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hM]
      have hbound_le : ‖g' k y‖ ≤
          ‖(k : ℂ) ^ (-star s) / (factWeight k : ℂ)‖ *
            ‖pnatPrimeProd (Function.update w p 1) k‖ * M ^ primeExp p k * ‖ψ k‖ := by
        dsimp only [g']
        rw [norm_mul, norm_mul, norm_mul]
        calc ‖(k : ℂ) ^ (-star s) / (factWeight k : ℂ)‖ *
              ‖pnatPrimeProd (Function.update w p 1) k‖ * ‖ψ k‖ *
              ‖(primeExp p k : ℂ) * y ^ (primeExp p k - 1)‖
            ≤ ‖(k : ℂ) ^ (-star s) / (factWeight k : ℂ)‖ *
                ‖pnatPrimeProd (Function.update w p 1) k‖ * ‖ψ k‖ * M ^ primeExp p k :=
              mul_le_mul_of_nonneg_left hpow (by positivity)
          _ = _ := by ring
      have hbound_eq : bound k =
          ‖(k : ℂ) ^ (-star s) / (factWeight k : ℂ)‖ *
            ‖pnatPrimeProd (Function.update w p 1) k‖ * M ^ primeExp p k * ‖ψ k‖ := by
        dsimp only [bound]
        rw [← hcoeff, norm_mul, norm_mul, hMpow]
      exact hbound_le.trans_eq hbound_eq.symm
  have hw0 : IsPrimeWeightedL2 s.re (Function.update w p 0) :=
    isPrimeWeightedL2_of_eq_outside_finset (F := {p}) hw fun q hq ↦ by
      rw [Finset.mem_singleton] at hq; exact Function.update_of_ne hq _ w
  have hg0 : Summable (fun k ↦ g k 0) :=
    (hasSum_bargmannRep hw0 ψ).summable.congr fun k ↦ by
      dsimp only [g]; exact bargmannRep_term_eq (s := s) w p ψ k 0
  have hx_mem : x ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]; exact lt_add_one ‖x‖
  have htsum := hasDerivAt_tsum_of_isPreconnected hbound_sum Metric.isOpen_ball
    (convex_ball (0 : ℂ) R).isPreconnected hg_deriv hg_le (Metric.mem_ball_self hR) hg0 hx_mem
  refine htsum.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)
  have hwu : IsPrimeWeightedL2 s.re (Function.update w p u) :=
    isPrimeWeightedL2_of_eq_outside_finset (F := {p}) hw fun q hq ↦ by
      rw [Finset.mem_singleton] at hq; exact Function.update_of_ne hq _ w
  dsimp only
  rw [← (hasSum_bargmannRep hwu ψ).tsum_eq]
  exact tsum_congr fun k ↦ bargmannRep_term_eq (s := s) w p ψ k u

/-- For every fixed `s`, prime `p`, `w` with `IsPrimeWeightedL2 s.re w`, and `ψ : BosonFock`, the
coordinate slice `u ↦ bargmannRep s (Function.update w p u) ψ` is entire (`Differentiable ℂ`). -/
theorem differentiable_bargmannRep_update {s : ℂ} {w : Nat.Primes → ℂ}
    (hw : IsPrimeWeightedL2 s.re w) (p : Nat.Primes) (ψ : BosonFock) :
    Differentiable ℂ (fun u : ℂ ↦ bargmannRep s (Function.update w p u) ψ) := fun x ↦
  (hasDerivAt_bargmannRep_update hw p ψ x).differentiableAt

/-- Analyticity on `ℂ` of the coordinate slice `u ↦ bargmannRep s (Function.update w p u) ψ`. -/
theorem analyticOnNhd_bargmannRep_update {s : ℂ} {w : Nat.Primes → ℂ}
    (hw : IsPrimeWeightedL2 s.re w) (p : Nat.Primes) (ψ : BosonFock) :
    AnalyticOnNhd ℂ (fun u : ℂ ↦ bargmannRep s (Function.update w p u) ψ) Set.univ := fun z _ ↦
  (differentiable_bargmannRep_update hw p ψ).analyticAt z

/-! ### 3. Differential action via `TauCeti.conjWirtingerDeriv` and resolution of identity -/

private lemma tsum_mul_right_eq_tsum_of_support_diff {α : Type*} [AddCommMonoid α]
    [TopologicalSpace α] (f : ℕ+ → α) (n : ℕ+) (hsupp : ∀ m : ℕ+, ¬ n ∣ m → f m = 0) :
    ∑' m : ℕ+, f m = ∑' k : ℕ+, f (k * n) := by
  refine ((mul_left_injective n).tsum_eq fun m hmf ↦ ?_).symm
  exact by_contra fun hm ↦ hmf (hsupp m fun ⟨k, hk⟩ ↦ hm ⟨k, (hk.trans (mul_comm n k)).symm⟩)

private lemma genNcsUnnorm_mem_siteDomain_diff {s : ℂ} {z : Nat.Primes → ℂ}
    (hz : IsPrimeWeightedL2 s.re z) (p : Nat.Primes) : genNcsUnnorm s z ∈ siteDomain p := by
  have hgen := genNcs_mem_siteDomain hz p
  have hsmul : (Real.exp (primeWeightedNormSq s.re z / 2) : ℂ) • genNcs s z = genNcsUnnorm s z := by
    rw [genNcs_def, smul_smul, ← Complex.ofReal_mul, ← Real.exp_add]
    have h0 : primeWeightedNormSq s.re z / 2 + -primeWeightedNormSq s.re z / 2 = 0 := by ring
    rw [h0, Real.exp_zero, Complex.ofReal_one, one_smul]
  rw [← hsmul]
  exact (siteDomain p).smul_mem _ hgen

private lemma star_prime_cpow_neg (p : Nat.Primes) (s : ℂ) :
    star ((p : ℂ) ^ (-s)) = (p : ℂ) ^ (-star s) := by
  simpa [Nat.Primes.coe_pnat_nat] using star_pnat_cpow_neg_diff (p : ℕ+) s

private lemma inner_createSite_eq_annihilSite (p : Nat.Primes) (v w : siteDomain p) :
    ⟪createSite p v, (w : BosonFock)⟫_ℂ = ⟪(v : BosonFock), annihilSite p w⟫_ℂ := by
  have hadj := inner_annihilSite_eq_inner_createSite p w v
  change ⟪annihilSite p w, (v : BosonFock)⟫_ℂ = ⟪(w : BosonFock), createSite p v⟫_ℂ at hadj
  rw [← inner_conj_symm, ← hadj, inner_conj_symm]

private lemma createSite_genNcs_congr {s : ℂ} {z₁ z₂ : Nat.Primes → ℂ}
    (hz₁ : IsPrimeWeightedL2 s.re z₁) (hz₂ : IsPrimeWeightedL2 s.re z₂)
    (h : z₁ = z₂) (p : Nat.Primes) :
    createSite p ⟨genNcs s z₁, genNcs_mem_siteDomain hz₁ p⟩ =
      createSite p ⟨genNcs s z₂, genNcs_mem_siteDomain hz₂ p⟩ := by
  subst h; rfl

/-- Weak adjoint derivative formula valid for every `ψ : BosonFock` (even outside `siteDomain p`):
`∂_w bargmannRep` pairs `createSite p |s, w^*⟩` against `ψ`. -/
theorem deriv_bargmannRep_update {s : ℂ} {w : Nat.Primes → ℂ} (hw : IsPrimeWeightedL2 s.re w)
    (p : Nat.Primes) (ψ : BosonFock) :
    deriv (fun u : ℂ ↦ bargmannRep s (Function.update w p u) ψ) (w p) =
      (p : ℂ) ^ (-star s) * (Real.exp (primeWeightedNormSq s.re w / 2) : ℂ) *
        ⟪createSite p ⟨genNcs s (fun q ↦ star (w q)),
          genNcs_mem_siteDomain (isPrimeWeightedL2_star_iff.mpr hw) p⟩, ψ⟫_ℂ := by
  have hw' := isPrimeWeightedL2_star_iff.mpr hw
  have hu_mem := genNcsUnnorm_mem_siteDomain_diff hw' p
  let u_dom : (createSite p).domain := ⟨genNcsUnnorm s (fun q ↦ star (w q)), hu_mem⟩
  let v_dom : (createSite p).domain :=
    ⟨genNcs s (fun q ↦ star (w q)), genNcs_mem_siteDomain hw' p⟩
  have hsmul : u_dom = (Real.exp (primeWeightedNormSq s.re w / 2) : ℂ) • v_dom := by
    apply Subtype.ext
    change genNcsUnnorm s (fun q ↦ star (w q)) =
      (Real.exp (primeWeightedNormSq s.re w / 2) : ℂ) • genNcs s (fun q ↦ star (w q))
    rw [genNcs_def, primeWeightedNormSq_star, smul_smul, ← Complex.ofReal_mul, ← Real.exp_add]
    have h0 : primeWeightedNormSq s.re w / 2 + -primeWeightedNormSq s.re w / 2 = 0 := by ring
    rw [h0, Real.exp_zero, Complex.ofReal_one, one_smul]
  have hcreate_smul : (Real.exp (primeWeightedNormSq s.re w / 2) : ℂ) *
      ⟪createSite p ⟨genNcs s (fun q ↦ star (w q)), genNcs_mem_siteDomain hw' p⟩, ψ⟫_ℂ =
      ⟪createSite p u_dom, ψ⟫_ℂ := by
    have hmap : createSite p u_dom =
        (Real.exp (primeWeightedNormSq s.re w / 2) : ℂ) • createSite p v_dom := by
      rw [hsmul, (createSite p).map_smul]
    change (Real.exp (primeWeightedNormSq s.re w / 2) : ℂ) * ⟪createSite p v_dom, ψ⟫_ℂ =
      ⟪createSite p u_dom, ψ⟫_ℂ
    rw [hmap, inner_smul_left, starRingEnd_apply, Complex.star_def, Complex.conj_ofReal]
  rw [mul_assoc, hcreate_smul, lp.inner_eq_tsum, (hasDerivAt_bargmannRep_update hw p ψ (w p)).deriv]
  have hsupp_l : ∀ k : ℕ+, ¬ (p : ℕ+) ∣ k →
      (((k : ℂ) ^ (-star s) / (factWeight k : ℂ)) *
        pnatPrimeProd (Function.update w p 1) k * ψ k) *
        ((primeExp p k : ℂ) * w p ^ (primeExp p k - 1)) = 0 := fun k hk ↦ by
    simp [primeExp_eq_zero_of_not_dvd hk]
  have hsupp_r : ∀ k : ℕ+, ¬ (p : ℕ+) ∣ k →
      ⟪createSite p u_dom k, ψ k⟫_ℂ = 0 := fun k hk ↦ by
    erw [createSite_apply]
    rw [dite_eq_right hk, inner_zero_left]
  rw [tsum_mul_right_eq_tsum_of_support_diff _ (p : ℕ+) hsupp_l,
    tsum_mul_right_eq_tsum_of_support_diff _ (p : ℕ+) hsupp_r, ← tsum_mul_left]
  refine tsum_congr fun j ↦ ?_
  rw [RCLike.inner_apply, starRingEnd_apply, mul_comm (ψ _)]
  erw [createSite_apply]
  rw [dite_eq_left (dvd_mul_left (p : ℕ+) j), divExact_mul_right_diff, star_mul,
    Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
  dsimp only [u_dom]
  erw [star_genNcsUnnorm_apply hw j]
  rw [primeExp_mul, primeExp_prime, ite_eq_left rfl,
    Nat.add_sub_cancel, pnat_mul_cpow_diff, mul_comm j (p : ℕ+), factWeight_mul_prime,
    mul_comm (p : ℕ+) j]
  have hsq : ((primeExp p j + 1 : ℕ) : ℂ) =
      ((Real.sqrt ((primeExp p j + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
        ((Real.sqrt ((primeExp p j + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  rw [← pnatPrimeProd_update_self_mul w p j]
  simp only [Nat.Primes.coe_pnat_nat, Complex.ofReal_mul, hsq]
  push_cast
  have hsqrt_ne : (Real.sqrt ((primeExp p j : ℝ) + 1) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  have hfw : (factWeight j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (factWeight_ne_zero j)
  field_simp [hsqrt_ne, hfw]

/-- Scaled Bargmann–Dirichlet representation of site annihilation:
$f_{\hat{a}_p \psi}(s^*, \vec{w}) = p^{s^*} \partial_{w_p} f_\psi(s^*, \vec{w})$ for all
$\psi \in D(\hat{a}_p)$. -/
theorem bargmannRep_annihilSite {s : ℂ} {w : Nat.Primes → ℂ} (hw : IsPrimeWeightedL2 s.re w)
    (p : Nat.Primes) {ψ : BosonFock} (hψ : ψ ∈ siteDomain p) :
    bargmannRep s w (annihilSite p ⟨ψ, hψ⟩) =
      (p : ℂ) ^ (star s) * deriv (fun u : ℂ ↦ bargmannRep s (Function.update w p u) ψ) (w p) := by
  have hw' := isPrimeWeightedL2_star_iff.mpr hw
  rw [deriv_bargmannRep_update hw p ψ]
  have hmul1 : (p : ℂ) ^ (star s) *
      ((p : ℂ) ^ (-star s) * (Real.exp (primeWeightedNormSq s.re w / 2) : ℂ) *
        ⟪createSite p ⟨genNcs s (fun q ↦ star (w q)), genNcs_mem_siteDomain hw' p⟩, ψ⟫_ℂ) =
      (Real.exp (primeWeightedNormSq s.re w / 2) : ℂ) *
        ⟪createSite p ⟨genNcs s (fun q ↦ star (w q)), genNcs_mem_siteDomain hw' p⟩, ψ⟫_ℂ := by
    calc (p : ℂ) ^ (star s) * _
        = ((p : ℂ) ^ (star s) * (p : ℂ) ^ (-star s)) *
            ((Real.exp (primeWeightedNormSq s.re w / 2) : ℂ) *
              ⟪createSite p ⟨genNcs s (fun q ↦ star (w q)), genNcs_mem_siteDomain hw' p⟩,
                ψ⟫_ℂ) := by ring
      _ = (Real.exp (primeWeightedNormSq s.re w / 2) : ℂ) *
            ⟪createSite p ⟨genNcs s (fun q ↦ star (w q)), genNcs_mem_siteDomain hw' p⟩, ψ⟫_ℂ := by
          rw [cpow_star_mul_neg_star, one_mul]
  rw [hmul1, bargmannRep_def]
  have hadj := inner_createSite_eq_annihilSite p
    ⟨genNcs s (fun q ↦ star (w q)), genNcs_mem_siteDomain hw' p⟩ ⟨ψ, hψ⟩
  change ⟪createSite p ⟨genNcs s (fun q ↦ star (w q)), genNcs_mem_siteDomain hw' p⟩, ψ⟫_ℂ =
    ⟪genNcs s (fun q ↦ star (w q)), annihilSite p ⟨ψ, hψ⟩⟫_ℂ at hadj
  rw [hadj]

/-- Weak adjoint representation of site creation valid for every `ψ : BosonFock`. -/
theorem bargmannRep_createSite_weak {s : ℂ} {w : Nat.Primes → ℂ} (hw : IsPrimeWeightedL2 s.re w)
    (p : Nat.Primes) (ψ : BosonFock) :
    (Real.exp (primeWeightedNormSq s.re w / 2) : ℂ) *
        ⟪annihilSite p ⟨genNcs s (fun q ↦ star (w q)),
          genNcs_mem_siteDomain (isPrimeWeightedL2_star_iff.mpr hw) p⟩, ψ⟫_ℂ =
      (p : ℂ) ^ (-star s) * w p * bargmannRep s w ψ := by
  have hw' := isPrimeWeightedL2_star_iff.mpr hw
  rw [annihilSite_genNcs hw' p, inner_smul_left, starRingEnd_apply, star_mul,
    star_prime_cpow_neg p s, star_star, bargmannRep_def]
  ring

/-- Scaled Bargmann–Dirichlet representation of site creation:
$f_{\hat{a}_p^\dagger \psi}(s^*, \vec{w}) = p^{-s^*} w_p f_\psi(s^*, \vec{w})$ for all
$\psi \in D(\hat{a}_p^\dagger)$. -/
theorem bargmannRep_createSite {s : ℂ} {w : Nat.Primes → ℂ} (hw : IsPrimeWeightedL2 s.re w)
    (p : Nat.Primes) {ψ : BosonFock} (hψ : ψ ∈ siteDomain p) :
    bargmannRep s w (createSite p ⟨ψ, hψ⟩) =
      (p : ℂ) ^ (-star s) * w p * bargmannRep s w ψ := by
  have hw' := isPrimeWeightedL2_star_iff.mpr hw
  have hadj := inner_annihilSite_eq_inner_createSite p
    ⟨genNcs s (fun q ↦ star (w q)), genNcs_mem_siteDomain hw' p⟩ ⟨ψ, hψ⟩
  change ⟪annihilSite p ⟨genNcs s (fun q ↦ star (w q)), genNcs_mem_siteDomain hw' p⟩, ψ⟫_ℂ =
    ⟪genNcs s (fun q ↦ star (w q)), createSite p ⟨ψ, hψ⟩⟫_ℂ at hadj
  rw [bargmannRep_def, ← hadj]
  exact bargmannRep_createSite_weak hw p ψ

/-- Wirtinger derivative of an antiholomorphic pullback `u ↦ g (star u)` equals the complex
derivative of `g` at `star x`: $\partial_{\bar{u}} g(\bar{u}) = g'(\bar{u})$. -/
theorem conjWirtingerDeriv_comp_star {g : ℂ → ℂ} {x : ℂ} (hg : DifferentiableAt ℂ g (star x)) :
    TauCeti.conjWirtingerDeriv (fun u : ℂ ↦ g (star u)) x 1 = deriv g (star x) := by
  have hg1 : HasFDerivAt g
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv g (star x))).restrictScalars ℝ)
      (star x) :=
    hg.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have hcomp : HasFDerivAt (fun u : ℂ ↦ g (star u))
      (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv g (star x))).restrictScalars ℝ).comp
        Complex.conjCLE.toContinuousLinearMap) x :=
    hg1.comp x Complex.conjCLE.toContinuousLinearMap.hasFDerivAt
  rw [TauCeti.conjWirtingerDeriv_apply, hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul,
    ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, mul_one, map_one, one_mul,
    Complex.star_def, Complex.conj_I]
  calc (2 : ℂ)⁻¹ * (deriv g ((starRingEnd ℂ) x) + I * (-I * deriv g ((starRingEnd ℂ) x)))
      = (2 : ℂ)⁻¹ * (deriv g ((starRingEnd ℂ) x) + -(I * I) * deriv g ((starRingEnd ℂ) x)) := by
        ring
    _ = deriv g ((starRingEnd ℂ) x) := by rw [Complex.I_mul_I]; ring

/-- Conjugate Wirtinger derivative of the Gaussian factor:
$\partial_{\bar{z}} e^{-c |z|^2 / 2} = -\frac{c z}{2} e^{-c |z|^2 / 2}$. -/
theorem conjWirtingerDeriv_gaussian (c : ℝ) (z : ℂ) :
    TauCeti.conjWirtingerDeriv (fun u : ℂ ↦ (Real.exp (-c * ‖u‖ ^ 2 / 2) : ℂ)) z 1 =
      (-((c : ℂ) * z / 2)) * (Real.exp (-c * ‖z‖ ^ 2 / 2) : ℂ) := by
  have hnorm : HasFDerivAt (fun u : ℂ ↦ ‖u‖ ^ 2) (2 • innerSL ℝ z) z :=
    (hasStrictFDerivAt_norm_sq z).hasFDerivAt
  have harg : HasFDerivAt (fun u : ℂ ↦ -c * ‖u‖ ^ 2 / 2)
      ((-c / 2) • (2 • innerSL ℝ z)) z :=
    (hnorm.const_mul (-c / 2)).congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by ring)
  have hexp := harg.exp
  rw [TauCeti.conjWirtingerDeriv_apply]
  simp only [TauCeti.fderiv_ofReal_comp_apply, hexp.fderiv, smul_apply, smul_eq_mul,
    innerSL_apply_apply, real_inner_eq_re_inner ℂ, RCLike.inner_apply]
  apply Complex.ext
  · simp; ring
  · simp; ring

/-- Weak adjoint form of `\label{a_p_star_psi}` valid for every `ψ : BosonFock`. -/
theorem inner_annihilSite_genNcs {s : ℂ} {z : Nat.Primes → ℂ} (hz : IsPrimeWeightedL2 s.re z)
    (p : Nat.Primes) (ψ : BosonFock) :
    ⟪annihilSite p ⟨genNcs s z, genNcs_mem_siteDomain hz p⟩, ψ⟫_ℂ =
      (p : ℂ) ^ (-star s) * star (z p) * ⟪genNcs s z, ψ⟫_ℂ := by
  rw [annihilSite_genNcs hz p, inner_smul_left, starRingEnd_apply, star_mul,
    star_prime_cpow_neg p s]; ring

/-- Literal inner-product action of $\hat{a}_p^\dagger$:
$\langle s, \vec{z} | \hat{a}_p^\dagger | \psi\rangle =
p^{-s^*} z_p^* \langle s, \vec{z} | \psi\rangle$ for all $\psi \in D(\hat{a}_p^\dagger)$. -/
theorem inner_genNcs_createSite {s : ℂ} {z : Nat.Primes → ℂ} (hz : IsPrimeWeightedL2 s.re z)
    (p : Nat.Primes) {ψ : BosonFock} (hψ : ψ ∈ siteDomain p) :
    ⟪genNcs s z, createSite p ⟨ψ, hψ⟩⟫_ℂ =
      (p : ℂ) ^ (-star s) * star (z p) * ⟪genNcs s z, ψ⟫_ℂ := by
  have hadj := inner_annihilSite_eq_inner_createSite p
    ⟨genNcs s z, genNcs_mem_siteDomain hz p⟩ ⟨ψ, hψ⟩
  change ⟪annihilSite p ⟨genNcs s z, genNcs_mem_siteDomain hz p⟩, ψ⟫_ℂ =
    ⟪genNcs s z, createSite p ⟨ψ, hψ⟩⟫_ℂ at hadj
  rw [← hadj]
  exact inner_annihilSite_genNcs hz p ψ

private lemma inner_genNcs_update_eq_gaussian_mul_bargmannRep {s : ℂ} {z : Nat.Primes → ℂ}
    (hz : IsPrimeWeightedL2 s.re z) (p : Nat.Primes) (ψ : BosonFock) (u : ℂ) :
    ⟪genNcs s (Function.update z p u), ψ⟫_ℂ =
      ((Real.exp (-((∑' q : Nat.Primes,
          if q = p then 0 else (q : ℝ) ^ (-2 * s.re) * ‖z q‖ ^ 2) / 2)) : ℂ) *
        (Real.exp (-((p : ℝ) ^ (-2 * s.re)) * ‖u‖ ^ 2 / 2) : ℂ)) *
        bargmannRep s (Function.update (fun q ↦ star (z q)) p (star u)) ψ := by
  let w : Nat.Primes → ℂ := fun q ↦ star (z q)
  have hstar_eq : (fun q ↦ star (Function.update w p (star u) q)) = Function.update z p u := by
    ext q
    by_cases hq : q = p
    · subst hq; simp
    · simp [Function.update_of_ne hq, w]
  have hzu : IsPrimeWeightedL2 s.re (Function.update z p u) :=
    isPrimeWeightedL2_of_eq_outside_finset (F := {p}) hz fun q hq ↦ by
      rw [Finset.mem_singleton] at hq; exact Function.update_of_ne hq _ z
  have hrest_sum : Summable (fun q : Nat.Primes ↦
      if q = p then 0 else (q : ℝ) ^ (-2 * s.re) * ‖z q‖ ^ 2) :=
    ((isPrimeWeightedL2_iff s.re z).mp hz).of_nonneg_of_le
      (fun _ ↦ by split_ifs <;> positivity) fun q ↦ by
        split_ifs
        · positivity
        · exact le_rfl
  have hnorm_split : primeWeightedNormSq s.re (Function.update z p u) =
      (∑' q : Nat.Primes, if q = p then 0 else (q : ℝ) ^ (-2 * s.re) * ‖z q‖ ^ 2) +
        (p : ℝ) ^ (-2 * s.re) * ‖u‖ ^ 2 := by
    have hsingle : Summable (fun q : Nat.Primes ↦
        if q = p then (p : ℝ) ^ (-2 * s.re) * ‖u‖ ^ 2 else 0) :=
      summable_of_ne_finset_zero (s := {p}) fun q hq ↦ by
        rw [Finset.mem_singleton] at hq; simp [hq]
    rw [primeWeightedNormSq_def, ← tsum_ite_eq p (fun _ ↦ (p : ℝ) ^ (-2 * s.re) * ‖u‖ ^ 2),
      ← hrest_sum.tsum_add hsingle]
    refine tsum_congr fun q ↦ ?_
    by_cases hq : q = p
    · subst hq; simp
    · simp [hq]
  have hbar : bargmannRep s (Function.update w p (star u)) ψ =
      ⟪genNcsUnnorm s (Function.update z p u), ψ⟫_ℂ := by
    rw [bargmannRep_eq_inner_genNcsUnnorm, hstar_eq]
  rw [hbar, genNcs_def, inner_smul_left, starRingEnd_apply, Complex.star_def, Complex.conj_ofReal,
    hnorm_split]
  congr 1
  rw [← Complex.ofReal_mul, ← Real.exp_add]
  congr 2; ring

/-- Weak differential representation of site annihilation valid for every `ψ : BosonFock`
(even outside `siteDomain p`). -/
theorem inner_createSite_genNcs_eq_wirtinger {s : ℂ} {z : Nat.Primes → ℂ}
    (hz : IsPrimeWeightedL2 s.re z) (p : Nat.Primes) (ψ : BosonFock) :
    ⟪createSite p ⟨genNcs s z, genNcs_mem_siteDomain hz p⟩, ψ⟫_ℂ =
      (p : ℂ) ^ (star s) * TauCeti.conjWirtingerDeriv
          (fun u : ℂ ↦ ⟪genNcs s (Function.update z p u), ψ⟫_ℂ) (z p) 1 +
        ((p : ℂ) ^ (-s) * z p / 2) * ⟪genNcs s z, ψ⟫_ℂ := by
  let w : Nat.Primes → ℂ := fun q ↦ star (z q)
  have hw : IsPrimeWeightedL2 s.re w := isPrimeWeightedL2_star_iff.mpr hz
  let C₀ : ℝ := ∑' q : Nat.Primes, if q = p then 0 else (q : ℝ) ^ (-2 * s.re) * ‖z q‖ ^ 2
  let c : ℝ := (p : ℝ) ^ (-2 * s.re)
  let E : ℂ → ℂ := fun u ↦
    (Real.exp (-(C₀ / 2)) : ℂ) * (Real.exp (-c * ‖u‖ ^ 2 / 2) : ℂ)
  let F : ℂ → ℂ := fun v ↦ bargmannRep s (Function.update w p v) ψ
  have hcongr : (fun u : ℂ ↦ ⟪genNcs s (Function.update z p u), ψ⟫_ℂ) =
      fun u : ℂ ↦ E u * F (star u) := funext fun u ↦ by
    simpa [E, F, C₀, c, w] using inner_genNcs_update_eq_gaussian_mul_bargmannRep hz p ψ u
  have hG_diff : DifferentiableAt ℝ (fun u : ℂ ↦ (Real.exp (-c * ‖u‖ ^ 2 / 2) : ℂ)) (z p) := by
    have hnorm : DifferentiableAt ℝ (fun u : ℂ ↦ ‖u‖ ^ 2) (z p) :=
      (hasStrictFDerivAt_norm_sq (z p)).hasFDerivAt.differentiableAt
    have harg_eq : (fun u : ℂ ↦ -c * ‖u‖ ^ 2 / 2) = fun u : ℂ ↦ (-c / 2) * ‖u‖ ^ 2 :=
      funext fun u ↦ by ring
    have harg : DifferentiableAt ℝ (fun u : ℂ ↦ -c * ‖u‖ ^ 2 / 2) (z p) :=
      harg_eq ▸ hnorm.const_mul (-c / 2)
    exact harg.exp.ofReal_comp
  have hE_diff : DifferentiableAt ℝ E (z p) := hG_diff.const_mul _
  have hF_diff : DifferentiableAt ℂ F (star (z p)) :=
    differentiable_bargmannRep_update hw p ψ (star (z p))
  have hFs_diff : DifferentiableAt ℝ (fun u : ℂ ↦ F (star u)) (z p) :=
    (hF_diff.restrictScalars ℝ).comp (z p) Complex.conjCLE.toContinuousLinearMap.differentiableAt
  have hE_dbar : TauCeti.conjWirtingerDeriv E (z p) 1 = (-((c : ℂ) * z p / 2)) * E (z p) := by
    have hsmul : E = (Real.exp (-(C₀ / 2)) : ℂ) •
        fun u : ℂ ↦ (Real.exp (-c * ‖u‖ ^ 2 / 2) : ℂ) := rfl
    rw [hsmul, TauCeti.conjWirtingerDeriv_const_smul, smul_apply, smul_eq_mul,
      conjWirtingerDeriv_gaussian, Pi.smul_apply, smul_eq_mul]
    ring
  have hFs_dbar : TauCeti.conjWirtingerDeriv (fun u : ℂ ↦ F (star u)) (z p) 1 =
      deriv F (w p) := conjWirtingerDeriv_comp_star hF_diff
  have hprod_dbar : TauCeti.conjWirtingerDeriv (fun u : ℂ ↦ E u * F (star u)) (z p) 1 =
      E (z p) * deriv F (w p) + F (w p) * (-((c : ℂ) * z p / 2) * E (z p)) := by
    have hmul := TauCeti.conjWirtingerDeriv_fun_mul hE_diff hFs_diff
    have h1 := congrArg (fun L : ℂ →L⋆[ℂ] ℂ ↦ L 1) hmul
    simp only [add_apply, smul_apply, smul_eq_mul, hFs_dbar, hE_dbar] at h1
    exact h1
  have hE_val : E (z p) = (Real.exp (-primeWeightedNormSq s.re z / 2) : ℂ) := by
    have hsum_z : primeWeightedNormSq s.re z = C₀ + c * ‖z p‖ ^ 2 := by
      have hrest_sum : Summable (fun q : Nat.Primes ↦
          if q = p then 0 else (q : ℝ) ^ (-2 * s.re) * ‖z q‖ ^ 2) :=
        ((isPrimeWeightedL2_iff s.re z).mp hz).of_nonneg_of_le
          (fun _ ↦ by split_ifs <;> positivity) fun q ↦ by
            split_ifs
            · positivity
            · exact le_rfl
      have hsingle : Summable (fun q : Nat.Primes ↦
          if q = p then (p : ℝ) ^ (-2 * s.re) * ‖z p‖ ^ 2 else 0) :=
        summable_of_ne_finset_zero (s := {p}) fun q hq ↦ by
          rw [Finset.mem_singleton] at hq; simp [hq]
      dsimp only [c]
      rw [primeWeightedNormSq_def,
        ← tsum_ite_eq p (fun _ ↦ (p : ℝ) ^ (-2 * s.re) * ‖z p‖ ^ 2),
        ← hrest_sum.tsum_add hsingle]
      refine tsum_congr fun q ↦ ?_
      by_cases hq : q = p
      · subst hq; simp
      · simp [hq]
    dsimp only [E]
    rw [← Complex.ofReal_mul, ← Real.exp_add, hsum_z]
    congr 2; ring
  have hderivF : (p : ℂ) ^ (star s) * (E (z p) * deriv F (w p)) =
      ⟪createSite p ⟨genNcs s z, genNcs_mem_siteDomain hz p⟩, ψ⟫_ℂ := by
    have hderiv := deriv_bargmannRep_update hw p ψ
    have hstar_w : (fun q ↦ star (w q)) = z := funext fun q ↦ star_star (z q)
    simp only [F]
    rw [hderiv, hE_val, primeWeightedNormSq_star]
    have hpow1 : (p : ℂ) ^ (star s) * (p : ℂ) ^ (-star s) = 1 := cpow_star_mul_neg_star p s
    have hexp1 : (Real.exp (-primeWeightedNormSq s.re z / 2) : ℂ) *
        (Real.exp (primeWeightedNormSq s.re z / 2) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]
      have h0 : -primeWeightedNormSq s.re z / 2 + primeWeightedNormSq s.re z / 2 = 0 := by ring
      rw [h0, Real.exp_zero, Complex.ofReal_one]
    have hcalc : (p : ℂ) ^ (star s) * ((Real.exp (-primeWeightedNormSq s.re z / 2) : ℂ) *
          ((p : ℂ) ^ (-star s) * (Real.exp (primeWeightedNormSq s.re z / 2) : ℂ) *
            ⟪createSite p ⟨genNcs s (fun q ↦ star (w q)),
              genNcs_mem_siteDomain (isPrimeWeightedL2_star_iff.mpr hw) p⟩, ψ⟫_ℂ)) =
        ((p : ℂ) ^ (star s) * (p : ℂ) ^ (-star s)) *
          ((Real.exp (-primeWeightedNormSq s.re z / 2) : ℂ) *
            (Real.exp (primeWeightedNormSq s.re z / 2) : ℂ)) *
          ⟪createSite p ⟨genNcs s (fun q ↦ star (w q)),
            genNcs_mem_siteDomain (isPrimeWeightedL2_star_iff.mpr hw) p⟩, ψ⟫_ℂ := by ring
    rw [hcalc, hpow1, hexp1, one_mul, one_mul,
      createSite_genNcs_congr (isPrimeWeightedL2_star_iff.mpr hw) hz hstar_w p]
  have hEF : E (z p) * F (w p) = ⟪genNcs s z, ψ⟫_ℂ := by
    have h0 := inner_genNcs_update_eq_gaussian_mul_bargmannRep hz p ψ (z p)
    simp only [Function.update_eq_self] at h0
    simpa [E, F, C₀, c, w] using h0.symm
  rw [hcongr, hprod_dbar, mul_add, hderivF]
  have hterm2 : (p : ℂ) ^ (star s) * (F (w p) * (-((c : ℂ) * z p / 2) * E (z p))) =
      -(((p : ℂ) ^ (-s) * z p / 2) * ⟪genNcs s z, ψ⟫_ℂ) := by
    calc (p : ℂ) ^ (star s) * (F (w p) * (-((c : ℂ) * z p / 2) * E (z p)))
        = -((((p : ℂ) ^ (star s) * (c : ℂ)) * z p / 2) * (E (z p) * F (w p))) := by ring
      _ = -(((p : ℂ) ^ (-s) * z p / 2) * ⟪genNcs s z, ψ⟫_ℂ) := by
          rw [cpow_star_sub_two_re p s, hEF]
  rw [hterm2]; ring

/-- Literal differential representation of site annihilation:
$\langle s, \vec{z} | \hat{a}_p | \psi\rangle =
(p^{s^*} \partial_{z_p^*} + p^{-s} z_p / 2) \langle s, \vec{z} | \psi\rangle$ for all
$\psi \in D(\hat{a}_p)$. -/
theorem inner_genNcs_annihilSite {s : ℂ} {z : Nat.Primes → ℂ} (hz : IsPrimeWeightedL2 s.re z)
    (p : Nat.Primes) {ψ : BosonFock} (hψ : ψ ∈ siteDomain p) :
    ⟪genNcs s z, annihilSite p ⟨ψ, hψ⟩⟫_ℂ =
      (p : ℂ) ^ (star s) * TauCeti.conjWirtingerDeriv
          (fun u : ℂ ↦ ⟪genNcs s (Function.update z p u), ψ⟫_ℂ) (z p) 1 +
        ((p : ℂ) ^ (-s) * z p / 2) * ⟪genNcs s z, ψ⟫_ℂ := by
  have hadj := inner_createSite_eq_annihilSite p ⟨genNcs s z, genNcs_mem_siteDomain hz p⟩ ⟨ψ, hψ⟩
  change ⟪createSite p ⟨genNcs s z, genNcs_mem_siteDomain hz p⟩, ψ⟫_ℂ =
    ⟪genNcs s z, annihilSite p ⟨ψ, hψ⟩⟫_ℂ at hadj
  rw [← hadj, inner_createSite_genNcs_eq_wirtinger hz p ψ]

/-- Reproducing-kernel calculation (`\label{prod_z}` on lines 1025–1026):
$\langle s, \vec{z} | \hat{a}_p | s', \vec{z}'\rangle =
p^{-s'} z_p' \langle s, \vec{z} | s', \vec{z}'\rangle =
(p^{s^*} \partial_{z_p^*} + p^{-s} z_p / 2) \langle s, \vec{z} | s', \vec{z}'\rangle$. -/
theorem conjWirtingerDeriv_inner_genNcs {s s' : ℂ} {z z' : Nat.Primes → ℂ}
    (hz : IsPrimeWeightedL2 s.re z) (hz' : IsPrimeWeightedL2 s'.re z') (p : Nat.Primes) :
    ⟪genNcs s z, annihilSite p ⟨genNcs s' z', genNcs_mem_siteDomain hz' p⟩⟫_ℂ =
        ((p : ℂ) ^ (-s') * z' p) * ⟪genNcs s z, genNcs s' z'⟫_ℂ ∧
      ((p : ℂ) ^ (-s') * z' p) * ⟪genNcs s z, genNcs s' z'⟫_ℂ =
        (p : ℂ) ^ (star s) * TauCeti.conjWirtingerDeriv
            (fun u : ℂ ↦ ⟪genNcs s (Function.update z p u), genNcs s' z'⟫_ℂ) (z p) 1 +
          ((p : ℂ) ^ (-s) * z p / 2) * ⟪genNcs s z, genNcs s' z'⟫_ℂ := by
  have heig : ⟪genNcs s z, annihilSite p ⟨genNcs s' z', genNcs_mem_siteDomain hz' p⟩⟫_ℂ =
      ((p : ℂ) ^ (-s') * z' p) * ⟪genNcs s z, genNcs s' z'⟫_ℂ := by
    have h1 := annihilSite_genNcs hz' p
    change annihilSite p ⟨genNcs s' z', genNcs_mem_siteDomain hz' p⟩ =
      ((p : ℂ) ^ (-s') * z' p) • genNcs s' z' at h1
    rw [h1, inner_smul_right]
  exact ⟨heig, heig.symm.trans (inner_genNcs_annihilSite hz p (genNcs_mem_siteDomain hz' p))⟩

/-- Cutoff resolution-of-identity derivation of `\label{a_p_psi}` (lines 1028–1032) via
`resolution_of_identity_z`. -/
theorem resolution_of_identity_inner_annihilSite (s s' : ℂ) {z : Nat.Primes → ℂ}
    (hz : IsPrimeWeightedL2 s.re z) (p : Nat.Primes) {ψ : BosonFock} (hψ : ψ ∈ siteDomain p) :
    Tendsto (fun F : Finset Nat.Primes ↦
      ∫ r, (cutoffWeight s'.re F r : ℂ) *
        (∫ μ, ((p : ℂ) ^ (star s) * TauCeti.conjWirtingerDeriv
            (fun u : ℂ ↦ ⟪genNcs s (Function.update z p u),
              cutoffGenNcs s' F (polarPrimeSeq (fun q ↦ max (r q) 0) μ)⟫_ℂ) (z p) 1 +
            ((p : ℂ) ^ (-s) * z p / 2) *
              ⟪genNcs s z, cutoffGenNcs s' F (polarPrimeSeq (fun q ↦ max (r q) 0) μ)⟫_ℂ) *
          ⟪cutoffGenNcs s' F (polarPrimeSeq (fun q ↦ max (r q) 0) μ), ψ⟫_ℂ ∂torusMeasure)
        ∂(chiMeasure s'.re))
      atTop (𝓝 ⟪genNcs s z, annihilSite p ⟨ψ, hψ⟩⟫_ℂ) := by
  have hres := resolution_of_identity_z s'
    (createSite p ⟨genNcs s z, genNcs_mem_siteDomain hz p⟩) ψ
  have hadj := inner_createSite_eq_annihilSite p ⟨genNcs s z, genNcs_mem_siteDomain hz p⟩ ⟨ψ, hψ⟩
  change ⟪createSite p ⟨genNcs s z, genNcs_mem_siteDomain hz p⟩, ψ⟫_ℂ =
    ⟪genNcs s z, annihilSite p ⟨ψ, hψ⟩⟫_ℂ at hadj
  rw [hadj] at hres
  refine hres.congr fun F ↦ ?_
  congr 1 with r
  congr 2
  congr 1 with μ
  rw [inner_createSite_genNcs_eq_wirtinger hz p
    (cutoffGenNcs s' F (polarPrimeSeq (fun q ↦ max (r q) 0) μ))]

/-! ### 4. Number operator and dimer bridge to `FiniteBoseHubbard` -/

private lemma siteNumberDomain_le_siteDomain_diff (p : Nat.Primes) :
    siteNumberDomain p ≤ siteDomain p := fun v hv ↦ by
  rw [mem_siteNumberDomain_iff] at hv
  rw [mem_siteDomain_iff]
  exact Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun k ↦ mul_le_mul_of_nonneg_left
      (by exact_mod_cast Nat.le_self_pow (by norm_num) (primeExp p k)) (sq_nonneg _))
    hv

/-- Domain inclusion $v \in D(\hat{N}_p) \implies v \in D(\hat{a}_p)$. -/
theorem mem_siteDomain_of_mem_siteNumberDomain (p : Nat.Primes) {v : BosonFock}
    (hv : v ∈ siteNumberDomain p) : v ∈ siteDomain p :=
  siteNumberDomain_le_siteDomain_diff p hv

/-- Subset inclusion $D(\hat{N}_p) \subseteq D(\hat{a}_p)$. -/
theorem siteNumberDomain_subset_siteDomain (p : Nat.Primes) :
    (siteNumberDomain p : Set BosonFock) ⊆ siteDomain p :=
  siteNumberDomain_le_siteDomain_diff p

/-- Range preservation: if $\psi \in D(\hat{N}_p)$, then $\hat{a}_p \psi \in D(\hat{a}_p)$. -/
theorem annihilSite_mem_siteDomain_of_mem_siteNumberDomain (p : Nat.Primes) {ψ : BosonFock}
    (hψ : ψ ∈ siteNumberDomain p) :
    annihilSite p ⟨ψ, mem_siteDomain_of_mem_siteNumberDomain p hψ⟩ ∈ siteDomain p := by
  rw [mem_siteDomain_iff]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
    (((mem_siteNumberDomain_iff p ψ).mp hψ).comp_injective (mul_left_injective (p : ℕ+)))
  erw [annihilSite_apply]
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (Nat.cast_nonneg _)]
  have hexp : primeExp p (k * (p : ℕ+)) = primeExp p k + 1 := by
    rw [primeExp_mul, primeExp_prime, ite_eq_left rfl]
  have hle : (primeExp p k : ℝ) ≤ ((primeExp p k + 1 : ℕ) : ℝ) := by push_cast; linarith
  calc ((primeExp p k + 1 : ℕ) : ℝ) * ‖ψ (k * (p : ℕ+))‖ ^ 2 * (primeExp p k : ℝ)
      = ‖ψ (k * (p : ℕ+))‖ ^ 2 * (((primeExp p k + 1 : ℕ) : ℝ) * (primeExp p k : ℝ)) := by ring
    _ ≤ ‖ψ (k * (p : ℕ+))‖ ^ 2 *
          (((primeExp p k + 1 : ℕ) : ℝ) * ((primeExp p k + 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)) (sq_nonneg _)
    _ = ‖ψ (k * (p : ℕ+))‖ ^ 2 * (primeExp p (k * (p : ℕ+)) : ℝ) ^ 2 := by
        rw [hexp]; ring

private lemma siteNumberOp_apply_diff (p : Nat.Primes) {ψ : BosonFock}
    (hψ : ψ ∈ siteNumberDomain p) (k : ℕ+) :
    siteNumberOp p ⟨ψ, hψ⟩ k = (primeExp p k : ℂ) * ψ k :=
  MeasureTheory.lpDiagonalOp_apply (fun j : ℕ+ ↦ (primeExp p j : ℂ)) ⟨ψ, hψ⟩ k

/-- Operator factorization $\hat{N}_p \psi = \hat{a}_p^\dagger \hat{a}_p \psi$ for every
$\psi \in D(\hat{N}_p)$ (extending `siteNumberOp_eq_createSite_comp_annihilSite_ket`). -/
theorem siteNumberOp_eq_createSite_comp_annihilSite (p : Nat.Primes) {ψ : BosonFock}
    (hψ : ψ ∈ siteNumberDomain p) :
    siteNumberOp p ⟨ψ, hψ⟩ =
      createSite p ⟨annihilSite p ⟨ψ, mem_siteDomain_of_mem_siteNumberDomain p hψ⟩,
        annihilSite_mem_siteDomain_of_mem_siteNumberDomain p hψ⟩ := by
  ext j
  rw [siteNumberOp_apply_diff p hψ j]
  erw [createSite_apply]
  split_ifs with hp
  · erw [annihilSite_apply]
    have hj : PNat.divExact j p * (p : ℕ+) = j := (mul_comm _ _).trans (PNat.mul_div_exact hp)
    have hexp : primeExp p (PNat.divExact j p) + 1 = primeExp p j := by
      conv_rhs => rw [← hj]
      rw [primeExp_mul, primeExp_prime, ite_eq_left rfl]
    rw [hj, hexp, ← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _),
      Complex.ofReal_natCast]
  · rw [primeExp_eq_zero_of_not_dvd hp, Nat.cast_zero, zero_mul]

/-- Differential representation of the site number operator (line 1051):
$f_{\hat{N}_p \psi}(s^*, \vec{w}) = w_p \partial_{w_p} f_\psi(s^*, \vec{w})$ for all
$\psi \in D(\hat{N}_p)$. -/
theorem bargmannRep_siteNumberOp {s : ℂ} {w : Nat.Primes → ℂ} (hw : IsPrimeWeightedL2 s.re w)
    (p : Nat.Primes) {ψ : BosonFock} (hψ : ψ ∈ siteNumberDomain p) :
    bargmannRep s w (siteNumberOp p ⟨ψ, hψ⟩) =
      w p * deriv (fun u : ℂ ↦ bargmannRep s (Function.update w p u) ψ) (w p) := by
  rw [siteNumberOp_eq_createSite_comp_annihilSite p hψ,
    bargmannRep_createSite hw p (annihilSite_mem_siteDomain_of_mem_siteNumberDomain p hψ),
    bargmannRep_annihilSite hw p (mem_siteDomain_of_mem_siteNumberDomain p hψ)]
  calc (p : ℂ) ^ (-star s) * w p *
        ((p : ℂ) ^ (star s) *
          deriv (fun u : ℂ ↦ bargmannRep s (Function.update w p u) ψ) (w p))
      = ((p : ℂ) ^ (star s) * (p : ℂ) ^ (-star s)) *
          (w p * deriv (fun u : ℂ ↦ bargmannRep s (Function.update w p u) ψ) (w p)) := by ring
    _ = w p * deriv (fun u : ℂ ↦ bargmannRep s (Function.update w p u) ψ) (w p) := by
        rw [cpow_star_mul_neg_star, one_mul]

/-! ### Dimer polynomial bridge to `FiniteBoseHubbard` -/

private def dimerPNat (a b : ℕ) : ℕ+ := (2 : ℕ+) ^ a * (3 : ℕ+) ^ b

/-- Dimer Fock vector mapping a polynomial $P \in \mathbb{C}[X_0, X_1]$ to the finite-support
superposition $\sum_\alpha c_\alpha (2^{\alpha_0} 3^{\alpha_1})^{s^*}
\sqrt{\alpha_0!\alpha_1!}\, |2^{\alpha_0} 3^{\alpha_1}\rangle$. -/
def dimerKet (s : ℂ) (P : MvPolynomial (Fin 2) ℂ) : BosonFock :=
  ∑ α ∈ P.support,
    (P.coeff α * ((dimerPNat (α 0) (α 1) : ℂ) ^ (star s)) *
      (factWeight (dimerPNat (α 0) (α 1)) : ℂ)) • ket (dimerPNat (α 0) (α 1))

theorem dimerKet_def (s : ℂ) (P : MvPolynomial (Fin 2) ℂ) :
    dimerKet s P = ∑ α ∈ P.support,
      (P.coeff α * (((2 : ℕ+) ^ α 0 * (3 : ℕ+) ^ α 1 : ℕ+) : ℂ) ^ (star s) *
        (factWeight ((2 : ℕ+) ^ α 0 * (3 : ℕ+) ^ α 1) : ℂ)) •
        ket ((2 : ℕ+) ^ α 0 * (3 : ℕ+) ^ α 1) := by rfl

private lemma dimerKet_eq_sum_of_subset (s : ℂ) (P : MvPolynomial (Fin 2) ℂ)
    {S : Finset (Fin 2 →₀ ℕ)} (hS : P.support ⊆ S) :
    dimerKet s P = ∑ α ∈ S,
      (P.coeff α * ((dimerPNat (α 0) (α 1) : ℂ) ^ (star s)) *
        (factWeight (dimerPNat (α 0) (α 1)) : ℂ)) • ket (dimerPNat (α 0) (α 1)) := by
  rw [dimerKet_def]
  exact Finset.sum_subset hS fun α _ hα ↦ by
    rw [MvPolynomial.notMem_support_iff.mp hα]; simp

@[simp] theorem dimerKet_zero (s : ℂ) : dimerKet s 0 = 0 := by
  simp [dimerKet_def]

theorem dimerKet_add (s : ℂ) (P Q : MvPolynomial (Fin 2) ℂ) :
    dimerKet s (P + Q) = dimerKet s P + dimerKet s Q := by
  let S : Finset (Fin 2 →₀ ℕ) := P.support ∪ Q.support
  rw [dimerKet_eq_sum_of_subset s (P + Q) (MvPolynomial.support_add.trans Subset.rfl),
    dimerKet_eq_sum_of_subset s P Finset.subset_union_left,
    dimerKet_eq_sum_of_subset s Q Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_mul, add_mul, add_smul]

theorem dimerKet_smul (s c : ℂ) (P : MvPolynomial (Fin 2) ℂ) :
    dimerKet s (c • P) = c • dimerKet s P := by
  rw [dimerKet_eq_sum_of_subset s (c • P) MvPolynomial.support_smul, dimerKet_def,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [MvPolynomial.coeff_smul, smul_eq_mul, smul_smul]; simp only [mul_assoc, dimerPNat]

@[simp] theorem dimerKet_monomial (s : ℂ) (α : Fin 2 →₀ ℕ) (c : ℂ) :
    dimerKet s (MvPolynomial.monomial α c) =
      (c * (((2 : ℕ+) ^ α 0 * (3 : ℕ+) ^ α 1 : ℕ+) : ℂ) ^ (star s) *
        (factWeight ((2 : ℕ+) ^ α 0 * (3 : ℕ+) ^ α 1) : ℂ)) •
        ket ((2 : ℕ+) ^ α 0 * (3 : ℕ+) ^ α 1) := by
  by_cases hc : c = 0
  · subst hc; simp
  · rw [dimerKet_def, MvPolynomial.support_monomial, ite_eq_right hc, Finset.sum_singleton,
      MvPolynomial.coeff_monomial, ite_eq_left rfl]

private lemma dimerKet_monomial_pnat (s : ℂ) (α : Fin 2 →₀ ℕ) (c : ℂ) :
    dimerKet s (MvPolynomial.monomial α c) =
      (c * ((dimerPNat (α 0) (α 1) : ℂ) ^ (star s)) *
        (factWeight (dimerPNat (α 0) (α 1)) : ℂ)) • ket (dimerPNat (α 0) (α 1)) :=
  dimerKet_monomial s α c

/-- Every `dimerKet s P` lies in the finite-support Fock span of basis kets. -/
theorem dimerKet_mem_span_ket (s : ℂ) (P : MvPolynomial (Fin 2) ℂ) :
    dimerKet s P ∈ Submodule.span ℂ (Set.range ket) := by
  rw [dimerKet_def]
  exact Submodule.sum_mem _ fun α _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

/-- Every `dimerKet s P` belongs to `siteDomain p` for every prime `p`. -/
theorem dimerKet_mem_siteDomain (s : ℂ) (P : MvPolynomial (Fin 2) ℂ) (p : Nat.Primes) :
    dimerKet s P ∈ siteDomain p := by
  rw [dimerKet_def]
  exact Submodule.sum_mem _ fun α _ ↦ (siteDomain p).smul_mem _ (ket_mem_siteDomain p _)

/-- Every `dimerKet s P` belongs to `siteNumberDomain p` for every prime `p`. -/
theorem dimerKet_mem_siteNumberDomain (s : ℂ) (P : MvPolynomial (Fin 2) ℂ) (p : Nat.Primes) :
    dimerKet s P ∈ siteNumberDomain p := by
  rw [dimerKet_def]
  exact Submodule.sum_mem _ fun α _ ↦ (siteNumberDomain p).smul_mem _ (ket_mem_siteNumberDomain p _)

/-- Coordinate support of `dimerKet s P` in `ℕ+` is finite. -/
theorem dimerKet_finite_support (s : ℂ) (P : MvPolynomial (Fin 2) ℂ) :
    (Function.support (fun k : ℕ+ ↦ (dimerKet s P) k)).Finite := by
  refine (P.support.image (fun α : Fin 2 →₀ ℕ ↦ dimerPNat (α 0) (α 1))).finite_toSet.subset ?_
  intro k hk
  rw [Function.mem_support, ne_eq] at hk
  by_contra hnot
  apply hk
  rw [dimerKet_def]
  have hzero : ∀ S : Finset (Fin 2 →₀ ℕ),
      (∀ α ∈ S, dimerPNat (α 0) (α 1) ≠ k) →
      (∑ α ∈ S,
        ((P.coeff α * ((dimerPNat (α 0) (α 1) : ℂ) ^ (star s)) *
          (factWeight (dimerPNat (α 0) (α 1)) : ℂ)) •
          ket (dimerPNat (α 0) (α 1)) : BosonFock)) k = 0 := by
    intro S hS
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s' ha ih =>
      rw [Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply,
        smul_eq_mul, ket_apply, ite_eq_right (Ne.symm (hS a (Finset.mem_insert_self a s'))),
        mul_zero, zero_add]
      exact ih fun b hb ↦ hS b (Finset.mem_insert_of_mem hb)
  exact hzero P.support fun α hα heq ↦ hnot (Finset.mem_image.mpr ⟨α, hα, heq⟩)

private lemma nthPrimeSite_fin2_coe (i : Fin 2) :
    (nthPrimeSite i.1 : ℕ+) = if i = 0 then (2 : ℕ+) else (3 : ℕ+) := by
  fin_cases i
  · simp [nthPrimeSite_zero]; rfl
  · simp [nthPrimeSite_one]; rfl

private lemma primeExp_dimerPNat (i : Fin 2) (α : Fin 2 →₀ ℕ) :
    primeExp (nthPrimeSite i.1) (dimerPNat (α 0) (α 1)) = α i := by
  have h23 : nthPrimeSite 0 ≠ nthPrimeSite 1 := by
    intro h; have h' := congrArg (fun q : Nat.Primes ↦ (q : ℕ)) h; simp at h'
  have hp2 : (2 : ℕ+) = (nthPrimeSite 0 : ℕ+) := by simp [nthPrimeSite_zero]; rfl
  have hp3 : (3 : ℕ+) = (nthPrimeSite 1 : ℕ+) := by simp [nthPrimeSite_one]; rfl
  rw [dimerPNat, hp2, hp3, primeExp_mul, primeExp_prime_pow, primeExp_prime_pow]
  fin_cases i
  · rw [ite_eq_left rfl, ite_eq_right h23, add_zero]; rfl
  · rw [ite_eq_right h23.symm, ite_eq_left rfl, zero_add]; rfl

private lemma pnatPrimeProd_dimerPNat (w : Nat.Primes → ℂ) (a b : ℕ) :
    pnatPrimeProd w (dimerPNat a b) = w (nthPrimeSite 0) ^ a * w (nthPrimeSite 1) ^ b := by
  have hp2 : (2 : ℕ+) = (nthPrimeSite 0 : ℕ+) := by simp [nthPrimeSite_zero]; rfl
  have hp3 : (3 : ℕ+) = (nthPrimeSite 1 : ℕ+) := by simp [nthPrimeSite_one]; rfl
  rw [dimerPNat, hp2, hp3, pnatPrimeProd_mul]
  have hpow : ∀ (q : Nat.Primes) (n : ℕ), pnatPrimeProd w ((q : ℕ+) ^ n) = w q ^ n := fun q n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, pnatPrimeProd_mul, ih, pnatPrimeProd_prime, ← pow_succ]
  rw [hpow, hpow]

/-- Bargmann representation sends `dimerKet s P` to the evaluation of `P` at `(w 2, w 3)`:
$f_{\mathrm{dimerKet}(s, P)}(s^*, \vec{w}) = P(w_2, w_3)$. -/
theorem bargmannRep_dimerKet {s : ℂ} {w : Nat.Primes → ℂ} (hw : IsPrimeWeightedL2 s.re w)
    (P : MvPolynomial (Fin 2) ℂ) :
    bargmannRep s w (dimerKet s P) =
      MvPolynomial.eval
        (fun i : Fin 2 ↦ if i = 0 then w (nthPrimeSite 0) else w (nthPrimeSite 1)) P := by
  rw [dimerKet_def, bargmannRep_sum, MvPolynomial.eval_eq']
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  change bargmannRep s w
      ((P.coeff α * ((dimerPNat (α 0) (α 1) : ℂ) ^ (star s)) *
        (factWeight (dimerPNat (α 0) (α 1)) : ℂ)) • ket (dimerPNat (α 0) (α 1))) = _
  rw [bargmannRep_smul, bargmannRep_ket hw, Fin.prod_univ_two]
  simp only [Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff]
  rw [pnatPrimeProd_dimerPNat]
  have hcpow : ((dimerPNat (α 0) (α 1) : ℂ) ^ (star s)) *
      ((dimerPNat (α 0) (α 1) : ℂ) ^ (-star s)) = 1 := by
    have hk0 : (dimerPNat (α 0) (α 1) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (dimerPNat (α 0) (α 1)).ne_zero
    rw [← Complex.cpow_add _ _ hk0, add_neg_cancel, Complex.cpow_zero]
  have hfw : (factWeight (dimerPNat (α 0) (α 1)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (factWeight_ne_zero _)
  calc P.coeff α * (dimerPNat (α 0) (α 1) : ℂ) ^ star s *
          (factWeight (dimerPNat (α 0) (α 1)) : ℂ) *
        ((dimerPNat (α 0) (α 1) : ℂ) ^ (-star s) /
          (factWeight (dimerPNat (α 0) (α 1)) : ℂ) *
          (w (nthPrimeSite 0) ^ α 0 * w (nthPrimeSite 1) ^ α 1))
      = P.coeff α * (((dimerPNat (α 0) (α 1) : ℂ) ^ star s) *
          ((dimerPNat (α 0) (α 1) : ℂ) ^ (-star s))) *
          ((factWeight (dimerPNat (α 0) (α 1)) : ℂ) /
            (factWeight (dimerPNat (α 0) (α 1)) : ℂ)) *
          (w (nthPrimeSite 0) ^ α 0 * w (nthPrimeSite 1) ^ α 1) := by ring
    _ = P.coeff α * (w (nthPrimeSite 0) ^ α 0 * w (nthPrimeSite 1) ^ α 1) := by
        rw [hcpow, div_self hfw]; ring

private lemma dimerPNat_add_single (i : Fin 2) (α : Fin 2 →₀ ℕ) :
    dimerPNat ((α + Finsupp.single i (1 : ℕ) : Fin 2 →₀ ℕ) 0)
      ((α + Finsupp.single i (1 : ℕ) : Fin 2 →₀ ℕ) 1) =
      dimerPNat (α 0) (α 1) * (nthPrimeSite i.1 : ℕ+) := by
  rw [dimerPNat, dimerPNat, nthPrimeSite_fin2_coe]
  fin_cases i
  · simp [Finsupp.add_apply, pow_succ]; ac_rfl
  · simp [Finsupp.add_apply, pow_succ]; ac_rfl

private lemma dimerPNat_sub_single {i : Fin 2} {α : Fin 2 →₀ ℕ} (hi : 0 < α i) :
    dimerPNat (α 0) (α 1) =
      dimerPNat ((α - Finsupp.single i (1 : ℕ) : Fin 2 →₀ ℕ) 0)
        ((α - Finsupp.single i (1 : ℕ) : Fin 2 →₀ ℕ) 1) * (nthPrimeSite i.1 : ℕ+) := by
  have hadd : (α - Finsupp.single i (1 : ℕ)) + Finsupp.single i (1 : ℕ) = α := by
    ext j
    simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply, Finsupp.single_apply]
    by_cases hji : i = j
    · subst hji; simp; omega
    · simp [hji]
  conv_lhs => rw [← hadd]
  exact dimerPNat_add_single i (α - Finsupp.single i (1 : ℕ))

private lemma annihilSite_dimerKet_aux (s : ℂ) (i : Fin 2) (P : MvPolynomial (Fin 2) ℂ) :
    annihilSite (nthPrimeSite i.1) ⟨dimerKet s P, dimerKet_mem_siteDomain s P _⟩ =
      ((nthPrimeSite i.1 : ℕ) : ℂ) ^ (star s) • dimerKet s (pderiv i P) := by
  induction P using MvPolynomial.induction_on' with
  | add P Q hP hQ =>
    have hsum : (⟨dimerKet s (P + Q), dimerKet_mem_siteDomain s (P + Q) _⟩ :
          (annihilSite (nthPrimeSite i.1)).domain) =
        ⟨dimerKet s P, dimerKet_mem_siteDomain s P _⟩ +
          ⟨dimerKet s Q, dimerKet_mem_siteDomain s Q _⟩ :=
      Subtype.ext (dimerKet_add s P Q)
    rw [hsum, (annihilSite (nthPrimeSite i.1)).map_add, hP, hQ, map_add, dimerKet_add, smul_add]
  | monomial α c =>
    have hsm : (⟨dimerKet s (monomial α c), dimerKet_mem_siteDomain s (monomial α c) _⟩ :
          (annihilSite (nthPrimeSite i.1)).domain) =
        (c * ((dimerPNat (α 0) (α 1) : ℂ) ^ (star s)) *
          (factWeight (dimerPNat (α 0) (α 1)) : ℂ)) •
          ⟨ket (dimerPNat (α 0) (α 1)), ket_mem_siteDomain _ _⟩ :=
      Subtype.ext (dimerKet_monomial_pnat s α c)
    rw [hsm, (annihilSite (nthPrimeSite i.1)).map_smul, annihilSite_ket,
      MvPolynomial.pderiv_monomial, dimerKet_monomial_pnat]
    by_cases hαi : α i = 0
    · have hndvd : ¬ ((nthPrimeSite i.1 : ℕ+) ∣ dimerPNat (α 0) (α 1)) := fun hdvd ↦ by
        have hpos := primeExp_pos_of_dvd hdvd
        rw [primeExp_dimerPNat] at hpos
        omega
      rw [dite_eq_right hndvd, smul_zero, hαi, Nat.cast_zero, mul_zero, zero_mul, zero_mul,
        zero_smul, smul_zero]
    · have hi_pos : 0 < α i := Nat.pos_of_ne_zero hαi
      set β : Fin 2 →₀ ℕ := α - Finsupp.single i (1 : ℕ)
      have hsplit : dimerPNat (α 0) (α 1) =
          dimerPNat (β 0) (β 1) * (nthPrimeSite i.1 : ℕ+) :=
        dimerPNat_sub_single hi_pos
      have hdvd : (nthPrimeSite i.1 : ℕ+) ∣ dimerPNat (α 0) (α 1) :=
        ⟨dimerPNat (β 0) (β 1), hsplit.trans (mul_comm _ _)⟩
      have hdiv : PNat.divExact (dimerPNat (α 0) (α 1)) (nthPrimeSite i.1) =
          dimerPNat (β 0) (β 1) := by
        rw [hsplit, divExact_mul_right_diff]
      have hexp : primeExp (nthPrimeSite i.1) (dimerPNat (α 0) (α 1)) = α i :=
        primeExp_dimerPNat i α
      have hfw : factWeight (dimerPNat (α 0) (α 1)) =
          Real.sqrt (α i : ℝ) * factWeight (dimerPNat (β 0) (β 1)) := by
        rw [hsplit, mul_comm _ (nthPrimeSite i.1 : ℕ+), factWeight_mul_prime, primeExp_dimerPNat]
        simp only [β, Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_apply, ↓reduceIte]
        rw [Nat.sub_add_cancel hi_pos]
      rw [dite_eq_left hdvd, hdiv, hexp, smul_smul, smul_smul]
      congr 1
      rw [hfw, Complex.ofReal_mul, hsplit, pnat_mul_cpow_diff]
      simp only [Nat.Primes.coe_pnat_nat]
      have hsq : ((Real.sqrt (α i : ℝ) : ℝ) : ℂ) * ((Real.sqrt (α i : ℝ) : ℝ) : ℂ) =
          (α i : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
      trans ((nthPrimeSite i.1 : ℕ) : ℂ) ^ star s *
          (c * (((Real.sqrt (α i : ℝ) : ℝ) : ℂ) * ((Real.sqrt (α i : ℝ) : ℝ) : ℂ)) *
            (dimerPNat (β 0) (β 1) : ℂ) ^ star s *
            (factWeight (dimerPNat (β 0) (β 1)) : ℂ))
      · ring
      · rw [hsq]

private lemma createSite_dimerKet_aux (s : ℂ) (i : Fin 2) (P : MvPolynomial (Fin 2) ℂ) :
    createSite (nthPrimeSite i.1) ⟨dimerKet s P, dimerKet_mem_siteDomain s P _⟩ =
      ((nthPrimeSite i.1 : ℕ) : ℂ) ^ (-star s) • dimerKet s (X i * P) := by
  induction P using MvPolynomial.induction_on' with
  | add P Q hP hQ =>
    have hsum : (⟨dimerKet s (P + Q), dimerKet_mem_siteDomain s (P + Q) _⟩ :
          (createSite (nthPrimeSite i.1)).domain) =
        ⟨dimerKet s P, dimerKet_mem_siteDomain s P _⟩ +
          ⟨dimerKet s Q, dimerKet_mem_siteDomain s Q _⟩ :=
      Subtype.ext (dimerKet_add s P Q)
    rw [hsum, (createSite (nthPrimeSite i.1)).map_add, hP, hQ, mul_add, dimerKet_add, smul_add]
  | monomial α c =>
    have hsm : (⟨dimerKet s (monomial α c), dimerKet_mem_siteDomain s (monomial α c) _⟩ :
          (createSite (nthPrimeSite i.1)).domain) =
        (c * ((dimerPNat (α 0) (α 1) : ℂ) ^ (star s)) *
          (factWeight (dimerPNat (α 0) (α 1)) : ℂ)) •
          ⟨ket (dimerPNat (α 0) (α 1)), ket_mem_siteDomain _ _⟩ :=
      Subtype.ext (dimerKet_monomial_pnat s α c)
    rw [hsm, (createSite (nthPrimeSite i.1)).map_smul, createSite_ket,
      show X i * monomial α c = monomial (α + Finsupp.single i 1) c by
        rw [X, monomial_mul_monomial, one_mul, add_comm],
      dimerKet_monomial_pnat, smul_smul, smul_smul, dimerPNat_add_single]
    congr 1
    rw [pnat_mul_cpow_diff, mul_comm (dimerPNat (α 0) (α 1)), factWeight_mul_prime,
      primeExp_dimerPNat, Complex.ofReal_mul]
    have hpow : ((nthPrimeSite i.1 : ℕ) : ℂ) ^ (-star s) *
        ((nthPrimeSite i.1 : ℕ+) : ℂ) ^ (star s) = 1 := by
      rw [Nat.Primes.coe_pnat_nat, mul_comm]
      exact cpow_star_mul_neg_star (nthPrimeSite i.1) s
    calc c * (dimerPNat (α 0) (α 1) : ℂ) ^ star s * (factWeight (dimerPNat (α 0) (α 1)) : ℂ) *
          ((Real.sqrt ((α i + 1 : ℕ) : ℝ) : ℝ) : ℂ)
        = 1 * (c * (dimerPNat (α 0) (α 1) : ℂ) ^ star s *
            (((Real.sqrt ((α i + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
              (factWeight (dimerPNat (α 0) (α 1)) : ℂ))) := by ring
      _ = (((nthPrimeSite i.1 : ℕ) : ℂ) ^ (-star s) *
              ((nthPrimeSite i.1 : ℕ+) : ℂ) ^ (star s)) *
            (c * (dimerPNat (α 0) (α 1) : ℂ) ^ star s *
              (((Real.sqrt ((α i + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
                (factWeight (dimerPNat (α 0) (α 1)) : ℂ))) := by rw [hpow]
      _ = ((nthPrimeSite i.1 : ℕ) : ℂ) ^ (-star s) *
            (c * ((dimerPNat (α 0) (α 1) : ℂ) ^ star s *
                ((nthPrimeSite i.1 : ℕ+) : ℂ) ^ star s) *
              (((Real.sqrt ((α i + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
                (factWeight (dimerPNat (α 0) (α 1)) : ℂ))) := by ring

/-- Site annihilation on `dimerKet` matches `2^{s^*} ∂_{X_0}` at site `p₂ = 2`. -/
theorem annihilSite_dimerKet_zero (s : ℂ) (P : MvPolynomial (Fin 2) ℂ) :
    annihilSite (nthPrimeSite 0) ⟨dimerKet s P, dimerKet_mem_siteDomain s P _⟩ =
      (2 : ℂ) ^ (star s) • dimerKet s (pderiv 0 P) := by
  simpa using annihilSite_dimerKet_aux s 0 P

/-- Site annihilation on `dimerKet` matches `3^{s^*} ∂_{X_1}` at site `p₃ = 3`. -/
theorem annihilSite_dimerKet_one (s : ℂ) (P : MvPolynomial (Fin 2) ℂ) :
    annihilSite (nthPrimeSite 1) ⟨dimerKet s P, dimerKet_mem_siteDomain s P _⟩ =
      (3 : ℂ) ^ (star s) • dimerKet s (pderiv 1 P) := by
  simpa using annihilSite_dimerKet_aux s 1 P

/-- Site creation on `dimerKet` matches `2^{-s^*} X_0` at site `p₂ = 2`. -/
theorem createSite_dimerKet_zero (s : ℂ) (P : MvPolynomial (Fin 2) ℂ) :
    createSite (nthPrimeSite 0) ⟨dimerKet s P, dimerKet_mem_siteDomain s P _⟩ =
      (2 : ℂ) ^ (-star s) • dimerKet s (X 0 * P) := by
  simpa using createSite_dimerKet_aux s 0 P

/-- Site creation on `dimerKet` matches `3^{-s^*} X_1` at site `p₃ = 3`. -/
theorem createSite_dimerKet_one (s : ℂ) (P : MvPolynomial (Fin 2) ℂ) :
    createSite (nthPrimeSite 1) ⟨dimerKet s P, dimerKet_mem_siteDomain s P _⟩ =
      (3 : ℂ) ^ (-star s) • dimerKet s (X 1 * P) := by
  simpa using createSite_dimerKet_aux s 1 P

/-- Applying a dimer site annihilation operator to `dimerKet s P` preserves `siteDomain`. -/
theorem dimerKet_annihil_mem_siteDomain (s : ℂ) (P : MvPolynomial (Fin 2) ℂ)
    (i j : Fin 2) :
    annihilSite (nthPrimeSite j.1) ⟨dimerKet s P, dimerKet_mem_siteDomain s P _⟩ ∈
      siteDomain (nthPrimeSite i.1) := by
  rw [annihilSite_dimerKet_aux]
  exact (siteDomain _).smul_mem _ (dimerKet_mem_siteDomain s _ _)

/-- Site number operator $\hat{N}_{p_i}$ on `dimerKet` equals $X_i \partial_{X_i}$. -/
theorem siteNumberOp_dimerKet (s : ℂ) (i : Fin 2) (P : MvPolynomial (Fin 2) ℂ) :
    siteNumberOp (nthPrimeSite i.1) ⟨dimerKet s P, dimerKet_mem_siteNumberDomain s P _⟩ =
      dimerKet s (X i * pderiv i P) := by
  have hfac := siteNumberOp_eq_createSite_comp_annihilSite (nthPrimeSite i.1)
    (dimerKet_mem_siteNumberDomain s P (nthPrimeSite i.1))
  change siteNumberOp (nthPrimeSite i.1) ⟨dimerKet s P, dimerKet_mem_siteNumberDomain s P _⟩ = _
    at hfac
  rw [hfac]
  have h1 : (⟨annihilSite (nthPrimeSite i.1)
        ⟨dimerKet s P, mem_siteDomain_of_mem_siteNumberDomain (nthPrimeSite i.1)
          (dimerKet_mem_siteNumberDomain s P (nthPrimeSite i.1))⟩,
      annihilSite_mem_siteDomain_of_mem_siteNumberDomain (nthPrimeSite i.1)
        (dimerKet_mem_siteNumberDomain s P (nthPrimeSite i.1))⟩ :
        (createSite (nthPrimeSite i.1)).domain) =
      ((nthPrimeSite i.1 : ℕ) : ℂ) ^ (star s) •
        ⟨dimerKet s (pderiv i P), dimerKet_mem_siteDomain s _ _⟩ :=
    Subtype.ext (annihilSite_dimerKet_aux s i P)
  rw [h1, (createSite (nthPrimeSite i.1)).map_smul, createSite_dimerKet_aux, smul_smul]
  have hpow : ((nthPrimeSite i.1 : ℕ) : ℂ) ^ (star s) *
      ((nthPrimeSite i.1 : ℕ) : ℂ) ^ (-star s) = 1 :=
    cpow_star_mul_neg_star (nthPrimeSite i.1) s
  rw [hpow, one_smul]

private lemma prime_ratio_cpow_two_three (z : ℂ) :
    ((2 : ℂ) / 3) ^ z = (2 : ℂ) ^ z * (3 : ℂ) ^ (-z) := by
  rw [show (2 : ℂ) / 3 = ((2 / 3 : ℝ) : ℂ) by push_cast; rfl,
    show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num,
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr (by norm_num)),
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr (by norm_num)),
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr (by norm_num)),
    ← ofReal_log (by norm_num), ← ofReal_log (by norm_num), ← ofReal_log (by norm_num),
    Real.log_div (by norm_num) (by norm_num), ofReal_sub, ← Complex.exp_add]
  congr 1; ring

private lemma prime_ratio_cpow_three_two (z : ℂ) :
    ((3 : ℂ) / 2) ^ z = (3 : ℂ) ^ z * (2 : ℂ) ^ (-z) := by
  rw [show (3 : ℂ) / 2 = ((3 / 2 : ℝ) : ℂ) by push_cast; rfl,
    show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num,
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr (by norm_num)),
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr (by norm_num)),
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr (by norm_num)),
    ← ofReal_log (by norm_num), ← ofReal_log (by norm_num), ← ofReal_log (by norm_num),
    Real.log_div (by norm_num) (by norm_num), ofReal_sub, ← Complex.exp_add]
  congr 1; ring

/-- Exact Fock-space dimer hopping identity matching `FiniteBoseHubbard.finiteHoppingDeriv`
(lines 1052–1053):
$-\tau (\hat{a}_2^\dagger \hat{a}_3 + \hat{a}_3^\dagger \hat{a}_2) \,\mathrm{dimerKet}(s, P) =
\mathrm{dimerKet}(s, -\tau D_s(P))$. -/
theorem dimer_hopping_dimerKet (s : ℂ) (τ : ℝ) (P : MvPolynomial (Fin 2) ℂ) :
    -((τ : ℂ) •
      (createSite (nthPrimeSite 0)
          ⟨annihilSite (nthPrimeSite 1) ⟨dimerKet s P, dimerKet_mem_siteDomain s P _⟩,
            dimerKet_annihil_mem_siteDomain s P 0 1⟩ +
        createSite (nthPrimeSite 1)
          ⟨annihilSite (nthPrimeSite 0) ⟨dimerKet s P, dimerKet_mem_siteDomain s P _⟩,
            dimerKet_annihil_mem_siteDomain s P 1 0⟩)) =
      dimerKet s (-((τ : ℂ) • finiteHoppingDeriv 2 (primeRatioWeight 2 s) P)) := by
  have ha1 : (⟨annihilSite (nthPrimeSite 1) ⟨dimerKet s P, dimerKet_mem_siteDomain s P _⟩,
      dimerKet_annihil_mem_siteDomain s P 0 1⟩ : (createSite (nthPrimeSite 0)).domain) =
      (3 : ℂ) ^ (star s) • ⟨dimerKet s (pderiv 1 P), dimerKet_mem_siteDomain s _ _⟩ :=
    Subtype.ext (annihilSite_dimerKet_one s P)
  have ha0 : (⟨annihilSite (nthPrimeSite 0) ⟨dimerKet s P, dimerKet_mem_siteDomain s P _⟩,
      dimerKet_annihil_mem_siteDomain s P 1 0⟩ : (createSite (nthPrimeSite 1)).domain) =
      (2 : ℂ) ^ (star s) • ⟨dimerKet s (pderiv 0 P), dimerKet_mem_siteDomain s _ _⟩ :=
    Subtype.ext (annihilSite_dimerKet_zero s P)
  rw [ha1, ha0, (createSite (nthPrimeSite 0)).map_smul, (createSite (nthPrimeSite 1)).map_smul,
    createSite_dimerKet_zero, createSite_dimerKet_one, smul_smul, smul_smul,
    show (3 : ℂ) ^ (star s) * (2 : ℂ) ^ (-star s) = ((2 : ℂ) / 3) ^ (-star s) by
      rw [prime_ratio_cpow_two_three, neg_neg, mul_comm],
    show (2 : ℂ) ^ (star s) * (3 : ℂ) ^ (-star s) = ((3 : ℂ) / 2) ^ (-star s) by
      rw [prime_ratio_cpow_three_two, neg_neg, mul_comm]]
  rw [finiteHoppingDeriv_dimer, show -((τ : ℂ) • (((2 : ℂ) / 3) ^ (-star s) •
      (X 0 * pderiv 1 P) + ((3 : ℂ) / 2) ^ (-star s) • (X 1 * pderiv 0 P))) =
    (-((τ : ℂ))) • (((2 : ℂ) / 3) ^ (-star s) • (X 0 * pderiv 1 P) +
      ((3 : ℂ) / 2) ^ (-star s) • (X 1 * pderiv 0 P)) by rw [neg_smul],
    dimerKet_smul, dimerKet_add, dimerKet_smul, dimerKet_smul, neg_smul]

/-- Bargmann representation of the dimer hopping operator `-τ (a₂† a₃ + a₃† a₂)` matches
`FiniteBoseHubbard.finiteHoppingDeriv` and `FiniteBoseHubbard.finiteHoppingDeriv_dimer`. -/
theorem bargmannRep_dimer_hopping {s : ℂ} {w : Nat.Primes → ℂ} (hw : IsPrimeWeightedL2 s.re w)
    (τ : ℝ) (P : MvPolynomial (Fin 2) ℂ) :
    bargmannRep s w (-((τ : ℂ) •
      (createSite (nthPrimeSite 0)
          ⟨annihilSite (nthPrimeSite 1) ⟨dimerKet s P, dimerKet_mem_siteDomain s P _⟩,
            dimerKet_annihil_mem_siteDomain s P 0 1⟩ +
        createSite (nthPrimeSite 1)
          ⟨annihilSite (nthPrimeSite 0) ⟨dimerKet s P, dimerKet_mem_siteDomain s P _⟩,
            dimerKet_annihil_mem_siteDomain s P 1 0⟩))) =
      MvPolynomial.eval
        (fun i : Fin 2 ↦ if i = 0 then w (nthPrimeSite 0) else w (nthPrimeSite 1))
        (-((τ : ℂ) • finiteHoppingDeriv 2 (primeRatioWeight 2 s) P)) := by
  rw [dimer_hopping_dimerKet, bargmannRep_dimerKet hw]

/-- Explicit dimer formula matching lines 1052–1053 of `arXiv:2412.05991v1`:
$- \tau [ (2/3)^{-s^*} w_2 \partial_{w_3} + (3/2)^{-s^*} w_3 \partial_{w_2} ] P(w_2, w_3)$. -/
theorem bargmannRep_dimer_hopping_eq {s : ℂ} {w : Nat.Primes → ℂ}
    (hw : IsPrimeWeightedL2 s.re w) (τ : ℝ) (P : MvPolynomial (Fin 2) ℂ) :
    bargmannRep s w (-((τ : ℂ) •
      (createSite (nthPrimeSite 0)
          ⟨annihilSite (nthPrimeSite 1) ⟨dimerKet s P, dimerKet_mem_siteDomain s P _⟩,
            dimerKet_annihil_mem_siteDomain s P 0 1⟩ +
        createSite (nthPrimeSite 1)
          ⟨annihilSite (nthPrimeSite 0) ⟨dimerKet s P, dimerKet_mem_siteDomain s P _⟩,
            dimerKet_annihil_mem_siteDomain s P 1 0⟩))) =
      MvPolynomial.eval
        (fun i : Fin 2 ↦ if i = 0 then w (nthPrimeSite 0) else w (nthPrimeSite 1))
        (-((τ : ℂ) •
          (((2 : ℂ) / 3) ^ (-star s) • (X 0 * pderiv 1 P) +
            ((3 : ℂ) / 2) ^ (-star s) • (X 1 * pderiv 0 P)))) := by
  rw [bargmannRep_dimer_hopping hw, finiteHoppingDeriv_dimer]

/-- Bargmann representation of the dimer total site number $\hat{N}_2 + \hat{N}_3$ matches
`FiniteBoseHubbard.finiteNumberDeriv 2`. -/
theorem bargmannRep_dimer_totalNumber {s : ℂ} {w : Nat.Primes → ℂ}
    (hw : IsPrimeWeightedL2 s.re w) (P : MvPolynomial (Fin 2) ℂ) :
    bargmannRep s w
        (siteNumberOp (nthPrimeSite 0) ⟨dimerKet s P, dimerKet_mem_siteNumberDomain s P _⟩ +
          siteNumberOp (nthPrimeSite 1) ⟨dimerKet s P, dimerKet_mem_siteNumberDomain s P _⟩) =
      MvPolynomial.eval
        (fun i : Fin 2 ↦ if i = 0 then w (nthPrimeSite 0) else w (nthPrimeSite 1))
        (finiteNumberDeriv 2 P) := by
  have h0 := siteNumberOp_dimerKet s 0 P
  have h1 := siteNumberOp_dimerKet s 1 P
  change siteNumberOp (nthPrimeSite 0) ⟨dimerKet s P, dimerKet_mem_siteNumberDomain s P _⟩ = _
    at h0
  change siteNumberOp (nthPrimeSite 1) ⟨dimerKet s P, dimerKet_mem_siteNumberDomain s P _⟩ = _
    at h1
  rw [bargmannRep_add, h0, h1, ← bargmannRep_add, ← dimerKet_add, bargmannRep_dimerKet hw,
    finiteNumberDeriv_eq_sum_pderiv, Fin.sum_univ_two]

end Papers.arxiv_2412_05991

end
