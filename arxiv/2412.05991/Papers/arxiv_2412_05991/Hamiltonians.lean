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
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2412_05991.CompositeOperators
public import Papers.arxiv_2412_05991.NonlocalCoherentStates
public import Papers.arxiv_2412_05991.NumberAndSectors
public import Papers.arxiv_2412_05991.NumberTheoreticSeries

import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Bose–Hubbard and Wick-Ordered Hamiltonians on Boson Fock Space

Expectation values of number operators, squared site-number operators, all-to-all Bose–Hubbard
Hamiltonians, bosonic commutator identities on the finite-support core `ketSpan`, Wick-ordered
polynomial Hamiltonians, and bounded-sector generalized hopping Hamiltonians on nonlocal coherent
states (`arXiv:2412.05991v1`, Section 4).

## Main declarations

* Number and Bose–Hubbard expectations on $|s\rangle$ (`\label{s_particle_number_better}`–
  `\label{s_BH}`): `inner_ncs_siteNumberOp`, `inner_ncs_totalNumberOp`,
  `hasSum_norm_sq_siteNumberOp_ncs`, `hasSum_boseHubbard_interaction_ncs`,
  `hasSum_boseHubbard_hopping_ncs`, `boseHubbardExpectation`, `boseHubbardExpectation_ncs`,
  `boseHubbard_hopping_ne_zero_of_re_ge_two`.
* Finite-support core `ketSpan` and bosonic commutators: `ketSpan`,
  `annihilNatCore`, `createNatCore`, `annihilSiteCore`, `createSiteCore`, `siteNumberCore`,
  `totalNumberCore`, `comm_annihilSiteCore_pow_createSiteCore`,
  `comm_annihilSiteCore_createSiteCore_pow`,
  `comm_createNatCore_annihilNatCore_siteNumberCore`,
  `comm_createNatCore_annihilNatCore_totalNumberCore`, `comm_hoppingTerm_totalNumberCore`,
  `comm_hoppingTerm_totalNumberCore_eq_zero`.
* Wick-ordered polynomial Hamiltonians and generalized hopping (`\label{Hamilt}`–
  `\label{s_Hamiltonian_spec_zeta}`): `wickMonomial`, `wickPoly`,
  `wickMonomial_comm_totalNumberCore`, `wickPoly_comm_totalNumberCore`, `inner_ncs_wickMonomial`,
  `inner_ncs_wickPoly`, `inner_ncs_createNat_annihilNat`, `wickHamiltonianExpectation`,
  `wickHamiltonianExpectation_ncs`, `hamilt_const_poly_not_summable`, `genHoppingExpectation`,
  `genHoppingExpectation_ncs`.

## Source correspondence

Corresponds to `arXiv:2412.05991v1`, Section 4, Subsections 4.1 and 4.2.

## Formalization Notes

In Subsection 4.2 (`\label{Hamilt}` and `\label{s_Hamiltonian}`) of `arXiv:2412.05991v1`, the
diagonal polynomial sum $\sum_{n \in \mathbb{N}_+} \mathrm{Poly}(n^{-2\sigma})$ is stated for
an arbitrary real polynomial $\mathrm{Poly}$ without requiring $\mathrm{Poly}(0) = 0$ (nor a
summability hypothesis on the off-diagonal hopping weights $h_{n,k}$ when
$1/2 < \mathrm{Re}(s) \le 1$). When $\mathrm{Poly}(0) \ne 0$, the summand fails to converge to
$0$ as $n \to \infty$ (witnessed by $\mathrm{Poly} = 1$, $h = 0$, $s = 2$ in
`hamilt_const_poly_not_summable`). Requiring `P.coeff 0 = 0` and hopping-weight summability
(automatic for bounded weights when `1 < s.re`) ensures convergence and yields
`wickHamiltonianExpectation_ncs`.
-/

public section

noncomputable section

open Complex Filter Finset Submodule
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap NNReal Topology

namespace Papers.arxiv_2412_05991

/-! ### Helper lemmas and domain hierarchy -/

private lemma pmap_apply_congr_ham {T₁ T₂ : BosonFock →ₗ.[ℂ] BosonFock} (hT : T₁ = T₂)
    {v₁ v₂ : BosonFock} (hv : v₁ = v₂) (h₁ : v₁ ∈ T₁.domain) (h₂ : v₂ ∈ T₂.domain) :
    T₁ ⟨v₁, h₁⟩ = T₂ ⟨v₂, h₂⟩ := by subst hT hv; rfl

private lemma star_pnat_cpow_neg (k : ℕ+) (s : ℂ) :
    star ((k : ℂ) ^ (-s)) = (k : ℂ) ^ (-star s) := by
  have harg : ((k : ℝ) : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg _)]; exact Real.pi_ne_zero.symm
  symm; rw [← Complex.ofReal_natCast, Complex.star_def, ← map_neg, Complex.cpow_conj _ _ harg,
    Complex.conj_ofReal]

private lemma star_prime_cpow_neg (p : Nat.Primes) (s : ℂ) :
    star ((p : ℂ) ^ (-s)) = (p : ℂ) ^ (-star s) := star_pnat_cpow_neg (p : ℕ+) s

private lemma norm_pnat_cpow_neg (k : ℕ+) (s : ℂ) : ‖(k : ℂ) ^ (-s)‖ = (k : ℝ) ^ (-s.re) := by
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr k.pos),
    Complex.neg_re]

private lemma norm_prime_cpow_neg (p : Nat.Primes) (s : ℂ) :
    ‖(p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-s.re) := norm_pnat_cpow_neg (p : ℕ+) s

private lemma norm_pnat_cpow_neg_star (k : ℕ+) (s : ℂ) :
    ‖(k : ℂ) ^ (-star s)‖ = (k : ℝ) ^ (-s.re) := by
  rw [norm_pnat_cpow_neg, Complex.star_def, Complex.conj_re]

private lemma pnat_pow_cpow_neg (n : ℕ+) (m : ℕ) (s : ℂ) :
    ((n ^ m : ℕ+) : ℂ) ^ (-s) = ((n : ℂ) ^ (-s)) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [pow_succ, PNat.mul_coe, Nat.cast_mul]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
      Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      Complex.ofReal_natCast, Complex.ofReal_natCast, ih]

private lemma hasSum_prime_rpow_neg {c : ℝ} (hc : 1 < c) :
    HasSum (fun p : Nat.Primes ↦ (p : ℝ) ^ (-c)) (Real.primeZeta c) := by
  rw [Real.primeZeta_def]; exact (Real.summable_prime_rpow_neg_iff.mpr hc).hasSum

private lemma siteNumberOp_isFormalAdjoint (p : Nat.Primes) :
    (siteNumberOp p).IsFormalAdjoint (siteNumberOp p) := by
  have hd : Dense (siteNumberDomain p : Set BosonFock) := fun v ↦
    mem_closure_of_tendsto (hasSum_ket_repr v) (Eventually.of_forall fun _ ↦
      Submodule.sum_mem _ fun k _ ↦
        (siteNumberDomain p).smul_mem (v k) (ket_mem_siteNumberDomain p k))
  have hadj : (siteNumberOp p)† = siteNumberOp p :=
    LinearPMap.isSelfAdjoint_def.mp (isSelfAdjoint_siteNumberOp p)
  intro u v
  have h := LinearPMap.adjoint_isFormalAdjoint hd ⟨u.1, hadj.symm ▸ u.2⟩ v
  rwa [pmap_apply_congr_ham hadj rfl _ u.2] at h

private lemma totalNumberOp_isFormalAdjoint : totalNumberOp.IsFormalAdjoint totalNumberOp := by
  have hadj : totalNumberOp† = totalNumberOp :=
    LinearPMap.isSelfAdjoint_def.mp isSelfAdjoint_totalNumberOp
  intro u v
  have h := LinearPMap.adjoint_isFormalAdjoint dense_totalNumberDomain ⟨u.1, hadj.symm ▸ u.2⟩ v
  rwa [pmap_apply_congr_ham hadj rfl _ u.2] at h

/-- Domain inclusion $D(\hat{N}) \subseteq D(\hat{N}_p)$ for every prime $p$. -/
theorem totalNumberDomain_le_siteNumberDomain (p : Nat.Primes) :
    totalNumberDomain ≤ siteNumberDomain p := fun v hv ↦ by
  rw [mem_totalNumberDomain_iff] at hv; rw [mem_siteNumberDomain_iff]
  exact Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (primeExp_le_primeOmega p k)) 2)
    (sq_nonneg _)) hv

/-- Domain inclusion $D(\hat{N}_p) \subseteq D(\hat{a}_p)$ for every prime $p$. -/
theorem siteNumberDomain_le_siteDomain (p : Nat.Primes) :
    siteNumberDomain p ≤ siteDomain p := fun v hv ↦ by
  rw [mem_siteNumberDomain_iff] at hv; rw [mem_siteDomain_iff]
  exact Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ mul_le_mul_of_nonneg_left
    (by exact_mod_cast Nat.le_self_pow (by norm_num) (primeExp p k)) (sq_nonneg _)) hv

/-- Coordinate action $(\hat{N}_p v)_k = a_p(k)\, v_k$ for every $v \in D(\hat{N}_p)$. -/
theorem siteNumberOp_apply (p : Nat.Primes) {v : BosonFock} (hv : v ∈ siteNumberDomain p)
    (k : ℕ+) : siteNumberOp p ⟨v, hv⟩ k = (primeExp p k : ℂ) * v k := by
  rw [← inner_ket_left k (siteNumberOp p ⟨v, hv⟩),
    ← siteNumberOp_isFormalAdjoint p ⟨ket k, ket_mem_siteNumberDomain p k⟩ ⟨v, hv⟩,
    siteNumberOp_ket, inner_smul_left, inner_ket_left, starRingEnd_apply, Complex.star_def,
    Complex.conj_natCast]

/-- Coordinate action $(\hat{N} v)_k = \Omega(k)\, v_k$ for every $v \in D(\hat{N})$. -/
theorem totalNumberOp_apply {v : BosonFock} (hv : v ∈ totalNumberDomain) (k : ℕ+) :
    totalNumberOp ⟨v, hv⟩ k = (primeOmega k : ℂ) * v k := by
  rw [← inner_ket_left k (totalNumberOp ⟨v, hv⟩),
    ← totalNumberOp_isFormalAdjoint ⟨ket k, ket_mem_totalNumberDomain k⟩ ⟨v, hv⟩,
    totalNumberOp_ket, inner_smul_left, inner_ket_left, starRingEnd_apply, Complex.star_def,
    Complex.conj_natCast]

/-- Factorization $\hat{N}_p v = \hat{a}_p^\dagger \hat{a}_p v$ for $v \in D(\hat{N}_p)$
whenever $\hat{a}_p v \in D(\hat{a}_p)$. -/
theorem siteNumberOp_eq_createSite_annihilSite (p : Nat.Primes) {v : BosonFock}
    (hv : v ∈ siteNumberDomain p)
    (ha : annihilSite p ⟨v, siteNumberDomain_le_siteDomain p hv⟩ ∈ siteDomain p) :
    siteNumberOp p ⟨v, hv⟩ =
      createSite p ⟨annihilSite p ⟨v, siteNumberDomain_le_siteDomain p hv⟩, ha⟩ := by
  ext j; erw [siteNumberOp_apply p hv j, createSite_apply]
  split_ifs with hp
  · erw [annihilSite_apply]
    have hj : PNat.divExact j p * (p : ℕ+) = j := (mul_comm _ _).trans (PNat.mul_div_exact hp)
    have hexp : primeExp p (PNat.divExact j p) + 1 = primeExp p j := by
      conv_rhs => rw [← hj]
      rw [primeExp_mul, primeExp_prime, ite_eq_left rfl]
    rw [hj, hexp, ← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _),
      Complex.ofReal_natCast]
  · rw [primeExp_eq_zero_of_not_dvd hp, Nat.cast_zero, zero_mul]

/-- Every nonlocal coherent state $|s\rangle$ ($\mathrm{Re}(s) > 1/2$) lies in $D(\hat{N}_p)$. -/
theorem ncs_mem_siteNumberDomain {s : ℂ} (hs : 1 / 2 < s.re) (p : Nat.Primes) :
    ncs s ∈ siteNumberDomain p :=
  totalNumberDomain_le_siteNumberDomain p (ncs_mem_totalNumberDomain hs)

/-- Finite moments of all orders: $\sum_{k \in \mathbb{N}_+} |\langle k | s\rangle|^2
\Omega(k)^d < \infty$ for all $d \in \mathbb{N}$ and $\mathrm{Re}(s) > 1/2$. -/
theorem summable_norm_sq_mul_primeOmega_pow_ncs {s : ℂ} (hs : 1 / 2 < s.re) (d : ℕ) :
    Summable (fun k : ℕ+ ↦ ‖ncs s k‖ ^ 2 * (primeOmega k : ℝ) ^ d) := by
  set x : ℝ := Real.primeZeta (2 * s.re); have hx : 0 ≤ x := Real.primeZeta_nonneg _
  have hexp : Summable (fun n : ℕ ↦ Real.exp (-x) * (((2 : ℝ) ^ d * x) ^ n / (n.factorial : ℝ))) :=
    ((Real.exp_eq_exp_ℝ ▸
      NormedSpace.expSeries_div_hasSum_exp ((2 : ℝ) ^ d * x)).summable).mul_left _
  refine summable_of_sum_le (c := ∑' n : ℕ, Real.exp (-x) *
      (((2 : ℝ) ^ d * x) ^ n / (n.factorial : ℝ))) (fun _ ↦ by positivity) fun u ↦ ?_
  let N := u.sup primeOmega + 1
  have hmaps : ∀ k ∈ u, primeOmega k ∈ Finset.range N := fun k hk ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := primeOmega) hk))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine (Finset.sum_le_sum fun n _ ↦ ?_).trans
    (hexp.sum_le_tsum (Finset.range N) fun _ _ ↦ by positivity)
  have hfib_le : ∑ k ∈ u with primeOmega k = n, ‖ncs s k‖ ^ 2 * (primeOmega k : ℝ) ^ d ≤
      (n : ℝ) ^ d * ‖sectorProj n (ncs s)‖ ^ 2 := by
    have heq : ∑ k ∈ u with primeOmega k = n, ‖ncs s k‖ ^ 2 * (primeOmega k : ℝ) ^ d =
        (n : ℝ) ^ d * ∑ k ∈ u with primeOmega k = n, ‖sectorProj n (ncs s) k‖ ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : primeOmega k = n := (Finset.mem_filter.mp hk).2
      rw [sectorProj_apply, ite_eq_left hkn, hkn, mul_comm]
    rw [heq]; refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (Nat.cast_nonneg _) _)
    have hnorm := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (sectorProj n (ncs s))
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hnorm
    exact hnorm ▸ (summable_lp_norm_sq (sectorProj n (ncs s))).sum_le_tsum _ (fun _ _ ↦ sq_nonneg _)
  refine hfib_le.trans ?_; rw [norm_sq_sectorProj_ncs hs n]
  have hn_le : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  have hpow_le : (n : ℝ) ^ d ≤ ((2 : ℝ) ^ d) ^ n :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hn_le d).trans_eq
      (by rw [← pow_mul, mul_comm n d, pow_mul])
  exact (mul_le_mul_of_nonneg_right hpow_le (by positivity)).trans_eq (by rw [mul_pow]; ring)

/-- For $\mathrm{Re}(s) > 1/2$, $\hat{N}_p |s\rangle \in D(\hat{N}_p)$ for every prime $p$. -/
theorem siteNumberOp_ncs_mem_siteNumberDomain {s : ℂ} (hs : 1 / 2 < s.re) (p : Nat.Primes) :
    siteNumberOp p ⟨ncs s, ncs_mem_siteNumberDomain hs p⟩ ∈ siteNumberDomain p := by
  rw [mem_siteNumberDomain_iff]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
    (summable_norm_sq_mul_primeOmega_pow_ncs hs 4)
  erw [siteNumberOp_apply p (ncs_mem_siteNumberDomain hs p) k]
  rw [norm_mul, Complex.norm_natCast, mul_pow]
  have hle : (primeExp p k : ℝ) ^ 4 ≤ (primeOmega k : ℝ) ^ 4 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (primeExp_le_primeOmega p k)) 4
  exact (mul_le_mul_of_nonneg_left hle (sq_nonneg _)).trans_eq' (by ring)

private lemma factorial_add_div_factorial_le (a b : ℕ) :
    ((a + b).factorial : ℝ) / (a.factorial : ℝ) ≤ ((a + b : ℕ) : ℝ) ^ b := by
  induction b with
  | zero => rw [add_zero, pow_zero, div_self (by positivity)]
  | succ b ih =>
    rw [← add_assoc, Nat.factorial_succ, Nat.cast_mul, mul_div_assoc]
    have hle : ((a + b : ℕ) : ℝ) ≤ ((a + b + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_succ (a + b)
    have h1 := ih.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hle b)
    exact (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)).trans_eq (pow_succ' _ b).symm

private lemma factWeight_ratio_sq_le (j k : ℕ+) :
    (factWeight (j * k) / factWeight j) ^ 2 ≤
      ((primeOmega j + primeOmega k : ℕ) : ℝ) ^ primeOmega k := by
  rw [div_pow, ← pnatFactSq_cast_real, ← pnatFactSq_cast_real, pnatFactSq_def, pnatFactSq_def,
    Nat.cast_prod, Nat.cast_prod]
  have hsub_j : primeFactorFinset j ⊆ primeFactorFinset (j * k) := fun p hp ↦ by
    rw [mem_primeFactorFinset_iff] at hp ⊢; exact hp.trans (dvd_mul_right j k)
  have hsub_k : primeFactorFinset k ⊆ primeFactorFinset (j * k) := fun p hp ↦ by
    rw [mem_primeFactorFinset_iff] at hp ⊢; exact hp.trans (dvd_mul_left k j)
  have hj_eq : (∏ p ∈ primeFactorFinset j, ((primeExp p j).factorial : ℝ)) =
      ∏ p ∈ primeFactorFinset (j * k), ((primeExp p j).factorial : ℝ) :=
    Finset.prod_subset hsub_j fun p _ hp ↦ by
      rw [primeExp_eq_zero_of_not_dvd (mem_primeFactorFinset_iff.not.mp hp), Nat.factorial_zero,
        Nat.cast_one]
  rw [hj_eq, ← Finset.prod_div_distrib]
  have hres : (∏ p ∈ primeFactorFinset (j * k), ((primeExp p (j * k)).factorial : ℝ) /
        ((primeExp p j).factorial : ℝ)) =
      ∏ p ∈ primeFactorFinset k, ((primeExp p j + primeExp p k).factorial : ℝ) /
        ((primeExp p j).factorial : ℝ) := by
    rw [← Finset.prod_subset hsub_k fun p _ hp ↦ ?_]
    · exact Finset.prod_congr rfl fun p _ ↦ by rw [primeExp_mul]
    · rw [primeExp_mul, primeExp_eq_zero_of_not_dvd (mem_primeFactorFinset_iff.not.mp hp),
        add_zero, div_self (by positivity)]
  rw [hres]
  refine (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun p _ ↦
    (factorial_add_div_factorial_le _ _).trans (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (Nat.cast_le.mpr (Nat.add_le_add (primeExp_le_primeOmega p j)
        (primeExp_le_primeOmega p k))) _)).trans_eq ?_
  rw [Finset.prod_pow_eq_pow_sum, ← primeOmega_eq_sum_primeExp k]

/-- Every nonlocal coherent state $|s\rangle$ ($\mathrm{Re}(s) > 1/2$) lies in
$D(\hat{a}_k^\dagger)$ for every $k \in \mathbb{N}_+$. -/
theorem ncs_mem_createNatDomain {s : ℂ} (hs : 1 / 2 < s.re) (k : ℕ+) :
    ncs s ∈ createNatDomain k := by
  rw [mem_createNatDomain_iff]; set d := primeOmega k
  have hdom : Summable (fun j : ℕ+ ↦ ‖ncs s j‖ ^ 2 *
      ((2 : ℝ) ^ d * ((primeOmega j : ℝ) ^ d + (d : ℝ) ^ d))) :=
    (((summable_norm_sq_mul_primeOmega_pow_ncs hs d).mul_left ((2 : ℝ) ^ d)).add
      (((summable_lp_norm_sq (ncs s)).mul_right ((d : ℝ) ^ d)).mul_left ((2 : ℝ) ^ d))).congr
      fun j ↦ by ring
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun j ↦ ?_) hdom
  refine mul_le_mul_of_nonneg_left ((factWeight_ratio_sq_le j k).trans ?_) (sq_nonneg _)
  have hmax : ((primeOmega j + primeOmega k : ℕ) : ℝ) ≤ 2 * max (primeOmega j : ℝ) (d : ℝ) := by
    push_cast; simp only [d]; linarith [le_max_left (primeOmega j : ℝ) (primeOmega k : ℝ),
      le_max_right (primeOmega j : ℝ) (primeOmega k : ℝ)]
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hmax d).trans ?_
  rw [mul_pow]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases le_total (primeOmega j : ℝ) (d : ℝ) with hle | hle
  · rw [max_eq_right hle]; exact le_add_of_nonneg_left (by positivity)
  · rw [max_eq_left hle]; exact le_add_of_nonneg_right (by positivity)

/-- For $\mathrm{Re}(s) > 1/2$, $\hat{a}_n |s\rangle \in D(\hat{a}_k^\dagger)$ for all
$k, n \in \mathbb{N}_+$. -/
theorem annihilNat_ncs_mem_createNatDomain {s : ℂ} (hs : 1 / 2 < s.re) (k n : ℕ+) :
    annihilNat n ⟨ncs s, ncs_mem_annihilNatDomain hs n⟩ ∈ createNatDomain k := by
  rw [annihilNat_ncs hs n]; exact (createNatDomain k).smul_mem _ (ncs_mem_createNatDomain hs k)

/-! ### NCS expectations: number, squared-number, hopping, and Bose–Hubbard -/

/-- Site particle-number expectation $\langle s | \hat{N}_p | s\rangle = p^{-2\sigma}$ for
$\mathrm{Re}(s) > 1/2$. -/
theorem inner_ncs_siteNumberOp {s : ℂ} (hs : 1 / 2 < s.re) (p : Nat.Primes) :
    ⟪ncs s, siteNumberOp p ⟨ncs s, ncs_mem_siteNumberDomain hs p⟩⟫_ℂ =
      (((p : ℝ) ^ (-2 * s.re) : ℝ) : ℂ) := by
  have ha_dom : annihilSite p ⟨ncs s, ncs_mem_siteDomain hs p⟩ ∈ siteDomain p := by
    rw [annihilSite_ncs hs p]; exact (siteDomain p).smul_mem _ (ncs_mem_siteDomain hs p)
  let w : siteDomain p := ⟨annihilSite p ⟨ncs s, ncs_mem_siteDomain hs p⟩, ha_dom⟩
  have hw : (w : BosonFock) = ((p : ℂ) ^ (-s)) • ncs s := annihilSite_ncs hs p
  rw [siteNumberOp_eq_createSite_annihilSite p (ncs_mem_siteNumberDomain hs p) ha_dom]
  change ⟪ncs s, createSite p w⟫_ℂ = _
  have hadj := inner_annihilSite_eq_inner_createSite p ⟨ncs s, ncs_mem_siteDomain hs p⟩ w
  change ⟪annihilSite p ⟨ncs s, ncs_mem_siteDomain hs p⟩, (w : BosonFock)⟫_ℂ =
      ⟪ncs s, createSite p w⟫_ℂ at hadj
  rw [← hadj, annihilSite_ncs hs p, hw, inner_smul_left, inner_smul_right,
    inner_self_eq_norm_sq_to_K, norm_ncs hs]
  simp only [Complex.coe_algebraMap, Complex.ofReal_one, one_pow, mul_one, starRingEnd_apply]
  rw [mul_comm ((star ((p : ℂ) ^ (-s)))), Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, norm_prime_cpow_neg p s,
    ← Real.rpow_natCast ((p : ℝ) ^ (-s.re)) 2, ← Real.rpow_mul (Nat.cast_nonneg _)]
  ring_nf

/-- Prime-sum identity $\sum_p \langle s | \hat{N}_p | s\rangle = P_1(2\sigma)$ for
$\mathrm{Re}(s) > 1/2$. -/
theorem hasSum_inner_ncs_siteNumberOp {s : ℂ} (hs : 1 / 2 < s.re) :
    HasSum (fun p : Nat.Primes ↦
        ⟪ncs s, siteNumberOp p ⟨ncs s, ncs_mem_siteNumberDomain hs p⟩⟫_ℂ)
      (Real.primeZeta (2 * s.re) : ℂ) := by
  simp_rw [inner_ncs_siteNumberOp hs]
  exact Complex.hasSum_ofReal.mpr ((hasSum_prime_rpow_neg (by linarith : 1 < 2 * s.re)).congr_fun
    fun p ↦ by ring_nf)

/-- Total particle-number expectation $\langle s | \hat{N} | s\rangle = P_1(2\sigma)$ for
$\mathrm{Re}(s) > 1/2$. -/
theorem inner_ncs_totalNumberOp {s : ℂ} (hs : 1 / 2 < s.re) :
    ⟪ncs s, totalNumberOp ⟨ncs s, ncs_mem_totalNumberDomain hs⟩⟫_ℂ =
      (Real.primeZeta (2 * s.re) : ℂ) := by
  have hsum_f : Summable (fun k : ℕ+ ↦ ‖ncs s k‖ ^ 2 * (primeOmega k : ℝ)) :=
    (mem_numberSqrtDomain_iff _).mp
      (totalNumberDomain_le_numberSqrtDomain (ncs_mem_totalNumberDomain hs))
  have hfib := (hsum_f.hasSum.tsum_fiberwise primeOmega).tsum_eq
  have hsec : ∀ n : ℕ, (∑' k : primeOmega ⁻¹' {n}, ‖ncs s k.1‖ ^ 2 * (primeOmega k.1 : ℝ)) =
      (n : ℝ) * ‖sectorProj n (ncs s)‖ ^ 2 := fun n ↦ by
    have hnorm := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (sectorProj n (ncs s))
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hnorm
    rw [_root_.tsum_subtype (primeOmega ⁻¹' {n}) (fun k : ℕ+ ↦ ‖ncs s k‖ ^ 2 * (primeOmega k : ℝ)),
      hnorm, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    by_cases hk : primeOmega k = n
    · rw [Set.indicator_of_mem (by simpa using hk), sectorProj_apply, ite_eq_left hk, hk]; ring
    · rw [Set.indicator_of_notMem (by simpa using hk), sectorProj_apply, ite_eq_right hk]; simp
  simp_rw [hsec, norm_sq_sectorProj_ncs hs] at hfib
  let x : ℝ := Real.primeZeta (2 * s.re)
  have hexp_sum : HasSum (fun m : ℕ ↦ x ^ m / (m.factorial : ℝ)) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp x
  have hsucc : (fun n : ℕ ↦ (Real.exp (-x) * x) * (x ^ n / (n.factorial : ℝ))) =
      fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) *
        (Real.exp (-x) * x ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
    ext n; rw [Nat.factorial_succ, pow_succ]; push_cast
    have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  have hval : Real.exp (-x) * x * Real.exp x = x := by
    rw [mul_assoc, mul_comm x (Real.exp x), ← mul_assoc, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, one_mul]
  have hshift :
      HasSum (fun n : ℕ ↦ (n : ℝ) * (Real.exp (-x) * x ^ n / (n.factorial : ℝ))) x := by
    refine (hasSum_nat_add_iff'
      (f := fun n : ℕ ↦ (n : ℝ) * (Real.exp (-x) * x ^ n / (n.factorial : ℝ))) 1).mp ?_
    rw [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
    have hmul := hexp_sum.mul_left (Real.exp (-x) * x)
    rw [hsucc, hval] at hmul
    exact hmul
  have hreal_tsum : ∑' k : ℕ+, ‖ncs s k‖ ^ 2 * (primeOmega k : ℝ) = Real.primeZeta (2 * s.re) :=
    hfib.symm.trans hshift.tsum_eq
  rw [lp.inner_eq_tsum, ← hreal_tsum, Complex.ofReal_tsum]
  refine tsum_congr fun k ↦ ?_
  have htot := totalNumberOp_apply (ncs_mem_totalNumberDomain hs) k
  rw [RCLike.inner_apply, htot, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast; ring

/-- Squared site-number norm $\|\hat{N}_p |s\rangle\|^2 = p^{-2\sigma} + p^{-4\sigma}$ for
$\mathrm{Re}(s) > 1/2$. -/
theorem norm_sq_siteNumberOp_ncs {s : ℂ} (hs : 1 / 2 < s.re) (p : Nat.Primes) :
    ‖siteNumberOp p ⟨ncs s, ncs_mem_siteNumberDomain hs p⟩‖ ^ 2 =
      (p : ℝ) ^ (-2 * s.re) + (p : ℝ) ^ (-4 * s.re) := by
  have ha_dom : annihilSite p ⟨ncs s, ncs_mem_siteDomain hs p⟩ ∈ siteDomain p := by
    rw [annihilSite_ncs hs p]; exact (siteDomain p).smul_mem _ (ncs_mem_siteDomain hs p)
  let w : siteDomain p := ⟨annihilSite p ⟨ncs s, ncs_mem_siteDomain hs p⟩, ha_dom⟩
  have hw : (w : BosonFock) = ((p : ℂ) ^ (-s)) • ncs s := annihilSite_ncs hs p
  rw [siteNumberOp_eq_createSite_annihilSite p (ncs_mem_siteNumberDomain hs p) ha_dom]
  change ‖createSite p w‖ ^ 2 = _
  rw [norm_sq_createSite p w]
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr p.prop.pos
  have ha1 : ‖(w : BosonFock)‖ ^ 2 = (p : ℝ) ^ (-2 * s.re) := by
    rw [hw, norm_smul, norm_ncs hs, mul_one, norm_prime_cpow_neg p s,
      ← Real.rpow_natCast ((p : ℝ) ^ (-s.re)) 2, ← Real.rpow_mul hp_pos.le]; ring_nf
  have ha2_eq : annihilSite p w = ((p : ℂ) ^ (-s) * (p : ℂ) ^ (-s)) • ncs s := by
    let w' : (annihilSite p).domain := ⟨w.1, (annihilSite_domain p).symm ▸ w.2⟩
    let u' : (annihilSite p).domain :=
      ⟨ncs s, (annihilSite_domain p).symm ▸ ncs_mem_siteDomain hs p⟩
    have hsm : w' = ((p : ℂ) ^ (-s)) • u' := Subtype.ext hw
    change annihilSite p w' = _
    rw [hsm, LinearPMap.map_smul]
    change ((p : ℂ) ^ (-s)) • annihilSite p ⟨ncs s, ncs_mem_siteDomain hs p⟩ = _
    rw [annihilSite_ncs hs p, smul_smul]
  have ha2 : ‖annihilSite p w‖ ^ 2 = (p : ℝ) ^ (-4 * s.re) := by
    rw [ha2_eq, norm_smul, norm_ncs hs, mul_one, norm_mul, norm_prime_cpow_neg p s, mul_pow,
      ← Real.rpow_natCast ((p : ℝ) ^ (-s.re)) 2, ← Real.rpow_mul hp_pos.le,
      ← Real.rpow_add hp_pos]; ring_nf
  rw [ha2, ha1, add_comm]

/-- Site squared-number expectation $\langle s | \hat{N}_p^2 | s\rangle = p^{-2\sigma} +
p^{-4\sigma}$ for $\mathrm{Re}(s) > 1/2$. -/
theorem inner_ncs_siteNumberOp_sq {s : ℂ} (hs : 1 / 2 < s.re) (p : Nat.Primes) :
    ⟪ncs s, siteNumberOp p ⟨siteNumberOp p ⟨ncs s, ncs_mem_siteNumberDomain hs p⟩,
        siteNumberOp_ncs_mem_siteNumberDomain hs p⟩⟫_ℂ =
      (((p : ℝ) ^ (-2 * s.re) + (p : ℝ) ^ (-4 * s.re) : ℝ) : ℂ) := by
  have hadj := siteNumberOp_isFormalAdjoint p ⟨ncs s, ncs_mem_siteNumberDomain hs p⟩
    ⟨siteNumberOp p ⟨ncs s, ncs_mem_siteNumberDomain hs p⟩,
      siteNumberOp_ncs_mem_siteNumberDomain hs p⟩
  change ⟪siteNumberOp p ⟨ncs s, ncs_mem_siteNumberDomain hs p⟩,
      siteNumberOp p ⟨ncs s, ncs_mem_siteNumberDomain hs p⟩⟫_ℂ =
    ⟪ncs s, siteNumberOp p ⟨siteNumberOp p ⟨ncs s, ncs_mem_siteNumberDomain hs p⟩,
      siteNumberOp_ncs_mem_siteNumberDomain hs p⟩⟫_ℂ at hadj
  rw [← hadj, inner_self_eq_norm_sq_to_K]
  simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow]
  exact congrArg Complex.ofReal (norm_sq_siteNumberOp_ncs hs p)

/-- Prime-sum identity $\sum_p \|\hat{N}_p |s\rangle\|^2 = P_1(2\sigma) + P_1(4\sigma)$ for
$\mathrm{Re}(s) > 1/2$. -/
theorem hasSum_norm_sq_siteNumberOp_ncs {s : ℂ} (hs : 1 / 2 < s.re) :
    HasSum (fun p : Nat.Primes ↦ ‖siteNumberOp p ⟨ncs s, ncs_mem_siteNumberDomain hs p⟩‖ ^ 2)
      (Real.primeZeta (2 * s.re) + Real.primeZeta (4 * s.re)) := by
  simp_rw [norm_sq_siteNumberOp_ncs hs]
  exact ((hasSum_prime_rpow_neg (by linarith : 1 < 2 * s.re)).congr_fun fun p ↦ by ring_nf).add
    ((hasSum_prime_rpow_neg (by linarith : 1 < 4 * s.re)).congr_fun fun p ↦ by ring_nf)

/-- Prime-sum identity $\sum_p \langle s | \hat{N}_p^2 | s\rangle = P_1(2\sigma) + P_1(4\sigma)$
for $\mathrm{Re}(s) > 1/2$. -/
theorem hasSum_inner_ncs_siteNumberOp_sq {s : ℂ} (hs : 1 / 2 < s.re) :
    HasSum (fun p : Nat.Primes ↦
        ⟪ncs s, siteNumberOp p ⟨siteNumberOp p ⟨ncs s, ncs_mem_siteNumberDomain hs p⟩,
          siteNumberOp_ncs_mem_siteNumberDomain hs p⟩⟫_ℂ)
      ((Real.primeZeta (2 * s.re) + Real.primeZeta (4 * s.re) : ℝ) : ℂ) := by
  simp_rw [inner_ncs_siteNumberOp_sq hs]
  exact Complex.hasSum_ofReal.mpr ((hasSum_norm_sq_siteNumberOp_ncs hs).congr_fun
    fun p ↦ (norm_sq_siteNumberOp_ncs hs p).symm)

/-- Bose–Hubbard on-site interaction sum $\sum_p \langle s | \hat{N}_p(\hat{N}_p - 1) | s\rangle
= P_1(4\sigma)$ for $\mathrm{Re}(s) > 1/2$. -/
theorem hasSum_boseHubbard_interaction_ncs {s : ℂ} (hs : 1 / 2 < s.re) :
    HasSum (fun p : Nat.Primes ↦
        ⟪ncs s, siteNumberOp p ⟨siteNumberOp p ⟨ncs s, ncs_mem_siteNumberDomain hs p⟩,
            siteNumberOp_ncs_mem_siteNumberDomain hs p⟩ -
          siteNumberOp p ⟨ncs s, ncs_mem_siteNumberDomain hs p⟩⟫_ℂ)
      (Real.primeZeta (4 * s.re) : ℂ) := by
  have hterm : ∀ p : Nat.Primes,
      ⟪ncs s, siteNumberOp p ⟨siteNumberOp p ⟨ncs s, ncs_mem_siteNumberDomain hs p⟩,
          siteNumberOp_ncs_mem_siteNumberDomain hs p⟩ -
        siteNumberOp p ⟨ncs s, ncs_mem_siteNumberDomain hs p⟩⟫_ℂ =
      (((p : ℝ) ^ (-4 * s.re) : ℝ) : ℂ) := fun p ↦ by
    rw [inner_sub_right, inner_ncs_siteNumberOp_sq hs p, inner_ncs_siteNumberOp hs p]
    push_cast; ring
  simp_rw [hterm]
  exact Complex.hasSum_ofReal.mpr
    ((hasSum_prime_rpow_neg (by linarith : 1 < 4 * s.re)).congr_fun fun p ↦ by ring_nf)

/-- Site hopping matrix element $\langle \hat{a}_p s | \hat{a}_q s\rangle = p^{-s^*} q^{-s}$ for
$\mathrm{Re}(s) > 1/2$. -/
theorem inner_annihilSite_ncs_pair {s : ℂ} (hs : 1 / 2 < s.re) (p q : Nat.Primes) :
    ⟪annihilSite p ⟨ncs s, ncs_mem_siteDomain hs p⟩,
        annihilSite q ⟨ncs s, ncs_mem_siteDomain hs q⟩⟫_ℂ =
      (p : ℂ) ^ (-star s) * (q : ℂ) ^ (-s) := by
  rw [annihilSite_ncs hs p, annihilSite_ncs hs q, inner_smul_left, inner_smul_right,
    inner_self_eq_norm_sq_to_K, norm_ncs hs]
  simp only [Complex.coe_algebraMap, Complex.ofReal_one, one_pow, mul_one, starRingEnd_apply,
    star_prime_cpow_neg p s]

/-- Bose–Hubbard all-to-all hopping expectation
$\sum_{p,q} (\langle \hat{a}_p s | \hat{a}_q s\rangle + \langle \hat{a}_q s | \hat{a}_p s\rangle)
= 2 |P_1(s)|^2$ for $\mathrm{Re}(s) > 1$. -/
theorem hasSum_boseHubbard_hopping_ncs {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun pq : Nat.Primes × Nat.Primes ↦
        ⟪annihilSite pq.1 ⟨ncs s, ncs_mem_siteDomain (by linarith) pq.1⟩,
            annihilSite pq.2 ⟨ncs s, ncs_mem_siteDomain (by linarith) pq.2⟩⟫_ℂ +
          ⟪annihilSite pq.2 ⟨ncs s, ncs_mem_siteDomain (by linarith) pq.2⟩,
            annihilSite pq.1 ⟨ncs s, ncs_mem_siteDomain (by linarith) pq.1⟩⟫_ℂ)
      ((2 * Complex.normSq (Complex.primeZeta s) : ℝ) : ℂ) := by
  have h1 := Complex.summable_prime_cpow_neg_iff.mpr hs
  have h2 := Complex.summable_prime_cpow_neg_iff.mpr (by simpa using hs : 1 < (star s).re)
  have hprod := h2.hasSum.mul h1.hasSum (summable_mul_of_summable_norm h2.norm h1.norm)
  have hstar_sum : (∑' p : Nat.Primes, (p : ℂ) ^ (-star s)) = star (Complex.primeZeta s) := by
    rw [Complex.primeZeta_def, Complex.star_def, Complex.conj_tsum]
    exact tsum_congr fun p ↦ (star_prime_cpow_neg p s).symm
  have hval : (∑' p : Nat.Primes, (p : ℂ) ^ (-star s)) * (∑' q : Nat.Primes, (q : ℂ) ^ (-s)) =
      (Complex.normSq (Complex.primeZeta s) : ℂ) := by
    rw [hstar_sum, ← Complex.primeZeta_def, mul_comm, Complex.star_def, Complex.mul_conj]
  rw [hval] at hprod
  have hprod' := (Equiv.prodComm Nat.Primes Nat.Primes).hasSum_iff.mpr hprod
  have htot := hprod.add hprod'
  rw [show (Complex.normSq (Complex.primeZeta s) : ℂ) + Complex.normSq (Complex.primeZeta s) =
      ((2 * Complex.normSq (Complex.primeZeta s) : ℝ) : ℂ) by push_cast; ring] at htot
  exact htot.congr_fun fun pq ↦ by
    rw [inner_annihilSite_ncs_pair (by linarith) pq.1 pq.2,
      inner_annihilSite_ncs_pair (by linarith) pq.2 pq.1]
    rfl

/-- Expectation value $\langle v | \mathcal{H} | v\rangle$ of the all-to-all Bose–Hubbard
Hamiltonian on a Fock state $v \in \bigcap_p D(\hat{N}_p^2)$. -/
def boseHubbardExpectation (U μ τ : ℝ) (v : BosonFock)
    (hv : ∀ p : Nat.Primes, v ∈ siteNumberDomain p)
    (hv2 : ∀ p : Nat.Primes, siteNumberOp p ⟨v, hv p⟩ ∈ siteNumberDomain p) : ℂ :=
  (∑' p : Nat.Primes,
      ((U / 2 : ℂ) * ⟪v, siteNumberOp p ⟨siteNumberOp p ⟨v, hv p⟩, hv2 p⟩ -
          siteNumberOp p ⟨v, hv p⟩⟫_ℂ -
        (μ : ℂ) * ⟪v, siteNumberOp p ⟨v, hv p⟩⟫_ℂ)) -
    (τ : ℂ) * ∑' pq : Nat.Primes × Nat.Primes,
      (⟪annihilSite pq.1 ⟨v, siteNumberDomain_le_siteDomain pq.1 (hv pq.1)⟩,
          annihilSite pq.2 ⟨v, siteNumberDomain_le_siteDomain pq.2 (hv pq.2)⟩⟫_ℂ +
        ⟪annihilSite pq.2 ⟨v, siteNumberDomain_le_siteDomain pq.2 (hv pq.2)⟩,
          annihilSite pq.1 ⟨v, siteNumberDomain_le_siteDomain pq.1 (hv pq.1)⟩⟫_ℂ)

/-- Definitional unfolding of `boseHubbardExpectation`. -/
theorem boseHubbardExpectation_def (U μ τ : ℝ) (v : BosonFock)
    (hv : ∀ p : Nat.Primes, v ∈ siteNumberDomain p)
    (hv2 : ∀ p : Nat.Primes, siteNumberOp p ⟨v, hv p⟩ ∈ siteNumberDomain p) :
    boseHubbardExpectation U μ τ v hv hv2 =
      (∑' p : Nat.Primes,
          ((U / 2 : ℂ) * ⟪v, siteNumberOp p ⟨siteNumberOp p ⟨v, hv p⟩, hv2 p⟩ -
              siteNumberOp p ⟨v, hv p⟩⟫_ℂ -
            (μ : ℂ) * ⟪v, siteNumberOp p ⟨v, hv p⟩⟫_ℂ)) -
        (τ : ℂ) * ∑' pq : Nat.Primes × Nat.Primes,
          (⟪annihilSite pq.1 ⟨v, siteNumberDomain_le_siteDomain pq.1 (hv pq.1)⟩,
              annihilSite pq.2 ⟨v, siteNumberDomain_le_siteDomain pq.2 (hv pq.2)⟩⟫_ℂ +
            ⟪annihilSite pq.2 ⟨v, siteNumberDomain_le_siteDomain pq.2 (hv pq.2)⟩,
              annihilSite pq.1 ⟨v, siteNumberDomain_le_siteDomain pq.1 (hv pq.1)⟩⟫_ℂ) := by
  rfl

/-- Exact Bose–Hubbard expectation on $|s\rangle$:
$\langle s | \mathcal{H} | s\rangle = \frac{U}{2} P_1(4\sigma) - \mu P_1(2\sigma) -
2\tau |P_1(s)|^2$ for $\mathrm{Re}(s) > 1$. -/
theorem boseHubbardExpectation_ncs {s : ℂ} (hs : 1 < s.re) (U μ τ : ℝ) :
    boseHubbardExpectation U μ τ (ncs s) (ncs_mem_siteNumberDomain (by linarith))
        (siteNumberOp_ncs_mem_siteNumberDomain (by linarith)) =
      (((U / 2) * Real.primeZeta (4 * s.re) - μ * Real.primeZeta (2 * s.re) -
        2 * τ * ‖Complex.primeZeta s‖ ^ 2 : ℝ) : ℂ) := by
  have h1 := hasSum_boseHubbard_interaction_ncs (by linarith : 1 / 2 < s.re)
  have h2 := hasSum_inner_ncs_siteNumberOp (by linarith : 1 / 2 < s.re)
  have h3 := hasSum_boseHubbard_hopping_ncs hs
  rw [boseHubbardExpectation_def,
    ((h1.mul_left (U / 2 : ℂ)).sub (h2.mul_left (μ : ℂ))).tsum_eq,
    h3.tsum_eq, Complex.normSq_eq_norm_sq]
  push_cast; ring

/-- The hopping energy coefficient $2 |P_1(s)|^2$ vanishes if and only if $P_1(s) = 0$. -/
theorem boseHubbard_hopping_eq_zero_iff (s : ℂ) :
    2 * ‖Complex.primeZeta s‖ ^ 2 = 0 ↔ Complex.primeZeta s = 0 := by simp [norm_eq_zero]

/-- For $\mathrm{Re}(s) \ge 2$, the Bose–Hubbard hopping expectation $2 |P_1(s)|^2$ is nonzero. -/
theorem boseHubbard_hopping_ne_zero_of_re_ge_two {s : ℂ} (hs : 2 ≤ s.re) :
    2 * ‖Complex.primeZeta s‖ ^ 2 ≠ 0 :=
  mt (boseHubbard_hopping_eq_zero_iff s).mp (complexPrimeZeta_ne_zero_of_re_ge hs)

/-! ### Finite-support core `ketSpan` and bosonic commutators -/

/-- Finite-support Fock core $\mathrm{span}_{\mathbb{C}}\{|k\rangle : k \in \mathbb{N}_+\}$. -/
def ketSpan : Submodule ℂ BosonFock := Submodule.span ℂ (Set.range ket)

/-- Basis ket $|k\rangle$ viewed as an element of `ketSpan`. -/
def ketCore (k : ℕ+) : ketSpan := ⟨ket k, Submodule.subset_span ⟨k, rfl⟩⟩

/-- `ketSpan` is norm-dense in `BosonFock`. -/
theorem dense_ketSpan : Dense (ketSpan : Set BosonFock) := fun v ↦
  mem_closure_of_tendsto (hasSum_ket_repr v) (Eventually.of_forall fun _ ↦
    Submodule.sum_mem _ fun k _ ↦ ketSpan.smul_mem (v k) (ketCore k).2)

/-- Extensionality of endomorphisms on `ketSpan` via the basis $\{|k\rangle\}$. -/
theorem ketSpan_ext {A B : Module.End ℂ ketSpan}
    (h : ∀ k : ℕ+, A (ketCore k) = B (ketCore k)) : A = B := by
  refine LinearMap.ext fun ⟨v, hv⟩ ↦ Subtype.ext ?_
  refine Submodule.span_induction (p := fun u hu ↦
      ((A ⟨u, hu⟩ : ketSpan) : BosonFock) = ((B ⟨u, hu⟩ : ketSpan) : BosonFock))
    (fun _ ⟨k, hk⟩ ↦ by subst hk; exact congrArg Subtype.val (h k))
    (by simp [show (⟨0, ketSpan.zero_mem⟩ : ketSpan) = 0 from rfl])
    (fun u1 u2 hu1 hu2 ih1 ih2 ↦ by
      have ha : (⟨u1 + u2, ketSpan.add_mem hu1 hu2⟩ : ketSpan) = ⟨u1, hu1⟩ + ⟨u2, hu2⟩ := rfl
      rw [ha, map_add, map_add, Submodule.coe_add, Submodule.coe_add, ih1, ih2])
    (fun c u1 hu1 ih1 ↦ by
      have hs : (⟨c • u1, ketSpan.smul_mem c hu1⟩ : ketSpan) = c • ⟨u1, hu1⟩ := rfl
      rw [hs, map_smul, map_smul, Submodule.coe_smul, Submodule.coe_smul, ih1]) hv

/-- Domain inclusion `ketSpan ≤ annihilNatDomain n`. -/
theorem ketSpan_le_annihilNatDomain (n : ℕ+) : ketSpan ≤ annihilNatDomain n :=
  Submodule.span_le.mpr fun _ ⟨k, hk⟩ ↦ hk ▸ ket_mem_annihilNatDomain n k

/-- Domain inclusion `ketSpan ≤ createNatDomain n`. -/
theorem ketSpan_le_createNatDomain (n : ℕ+) : ketSpan ≤ createNatDomain n :=
  Submodule.span_le.mpr fun _ ⟨k, hk⟩ ↦ hk ▸ ket_mem_createNatDomain n k

/-- Domain inclusion `ketSpan ≤ siteDomain p`. -/
theorem ketSpan_le_siteDomain (p : Nat.Primes) : ketSpan ≤ siteDomain p :=
  Submodule.span_le.mpr fun _ ⟨k, hk⟩ ↦ hk ▸ ket_mem_siteDomain p k

/-- Domain inclusion `ketSpan ≤ siteNumberDomain p`. -/
theorem ketSpan_le_siteNumberDomain (p : Nat.Primes) : ketSpan ≤ siteNumberDomain p :=
  Submodule.span_le.mpr fun _ ⟨k, hk⟩ ↦ hk ▸ ket_mem_siteNumberDomain p k

/-- Domain inclusion `ketSpan ≤ totalNumberDomain`. -/
theorem ketSpan_le_totalNumberDomain : ketSpan ≤ totalNumberDomain :=
  Submodule.span_le.mpr fun _ ⟨k, hk⟩ ↦ hk ▸ ket_mem_totalNumberDomain k

private def ketSpanEnd (T : BosonFock →ₗ.[ℂ] BosonFock) (hle : ketSpan ≤ T.domain)
    (hket : ∀ k : ℕ+, T ⟨ket k, hle (ketCore k).2⟩ ∈ ketSpan) : Module.End ℂ ketSpan where
  toFun v := ⟨T ⟨v.1, hle v.2⟩, by
    refine Submodule.span_induction (p := fun u (hu : u ∈ ketSpan) ↦ T ⟨u, hle hu⟩ ∈ ketSpan)
      (fun _ ⟨k, hk⟩ ↦ by subst hk; exact hket k)
      (by convert ketSpan.zero_mem; exact map_zero T.toFun)
      (fun u1 u2 (hu1 : u1 ∈ ketSpan) (hu2 : u2 ∈ ketSpan) ih1 ih2 ↦ by
        have h := map_add T.toFun ⟨u1, hle hu1⟩ ⟨u2, hle hu2⟩
        exact (congrArg (· ∈ ketSpan) h).mpr (ketSpan.add_mem ih1 ih2))
      (fun c u1 (hu1 : u1 ∈ ketSpan) ih1 ↦ by
        have h := map_smul T.toFun c ⟨u1, hle hu1⟩
        exact (congrArg (· ∈ ketSpan) h).mpr (ketSpan.smul_mem c ih1)) v.2⟩
  map_add' u v := Subtype.ext (map_add T.toFun ⟨u.1, _⟩ ⟨v.1, _⟩)
  map_smul' c v := Subtype.ext (map_smul T.toFun c ⟨v.1, _⟩)

/-- Restriction of $\hat{a}_n$ to an endomorphism on `ketSpan`. -/
def annihilNatCore (n : ℕ+) : Module.End ℂ ketSpan :=
  ketSpanEnd (annihilNat n) (ketSpan_le_annihilNatDomain n) fun k ↦ by
    erw [annihilNat_ket]; split_ifs
    · exact ketSpan.smul_mem _ (ketCore _).2
    · exact ketSpan.zero_mem

/-- Restriction of $\hat{a}_n^\dagger$ to an endomorphism on `ketSpan`. -/
def createNatCore (n : ℕ+) : Module.End ℂ ketSpan :=
  ketSpanEnd (createNat n) (ketSpan_le_createNatDomain n) fun k ↦ by
    erw [createNat_ket]; exact ketSpan.smul_mem _ (ketCore _).2

/-- Restriction of $\hat{a}_p$ to an endomorphism on `ketSpan`. -/
def annihilSiteCore (p : Nat.Primes) : Module.End ℂ ketSpan :=
  ketSpanEnd (annihilSite p) (ketSpan_le_siteDomain p) fun k ↦ by
    erw [annihilSite_ket_eq]; exact ketSpan.smul_mem _ (ketCore _).2

/-- Restriction of $\hat{a}_p^\dagger$ to an endomorphism on `ketSpan`. -/
def createSiteCore (p : Nat.Primes) : Module.End ℂ ketSpan :=
  ketSpanEnd (createSite p) (ketSpan_le_siteDomain p) fun k ↦ by
    erw [createSite_ket]; exact ketSpan.smul_mem _ (ketCore _).2

/-- Restriction of $\hat{N}_p$ to an endomorphism on `ketSpan`. -/
def siteNumberCore (p : Nat.Primes) : Module.End ℂ ketSpan :=
  ketSpanEnd (siteNumberOp p) (ketSpan_le_siteNumberDomain p) fun k ↦ by
    erw [siteNumberOp_ket]; exact ketSpan.smul_mem _ (ketCore _).2

/-- Restriction of $\hat{N}$ to an endomorphism on `ketSpan`. -/
def totalNumberCore : Module.End ℂ ketSpan :=
  ketSpanEnd totalNumberOp ketSpan_le_totalNumberDomain fun k ↦ by
    erw [totalNumberOp_ket]; exact ketSpan.smul_mem _ (ketCore _).2

@[simp]
theorem annihilNatCore_coe (n : ℕ+) (v : ketSpan) :
    (annihilNatCore n v : BosonFock) = annihilNat n ⟨v.1, ketSpan_le_annihilNatDomain n v.2⟩ := by
  rfl

@[simp]
theorem createNatCore_coe (n : ℕ+) (v : ketSpan) :
    (createNatCore n v : BosonFock) = createNat n ⟨v.1, ketSpan_le_createNatDomain n v.2⟩ := by
  rfl

@[simp]
theorem annihilSiteCore_coe (p : Nat.Primes) (v : ketSpan) :
    (annihilSiteCore p v : BosonFock) = annihilSite p ⟨v.1, ketSpan_le_siteDomain p v.2⟩ := by
  rfl

@[simp]
theorem createSiteCore_coe (p : Nat.Primes) (v : ketSpan) :
    (createSiteCore p v : BosonFock) = createSite p ⟨v.1, ketSpan_le_siteDomain p v.2⟩ := by
  rfl

@[simp]
theorem siteNumberCore_coe (p : Nat.Primes) (v : ketSpan) :
    (siteNumberCore p v : BosonFock) = siteNumberOp p ⟨v.1, ketSpan_le_siteNumberDomain p v.2⟩ := by
  rfl

@[simp]
theorem totalNumberCore_coe (v : ketSpan) :
    (totalNumberCore v : BosonFock) = totalNumberOp ⟨v.1, ketSpan_le_totalNumberDomain v.2⟩ := by
  rfl

/-- Prime specialization `annihilNatCore p = annihilSiteCore p` on `ketSpan`. -/
theorem annihilNatCore_prime (p : Nat.Primes) : annihilNatCore (p : ℕ+) = annihilSiteCore p :=
  ketSpan_ext fun _ ↦ Subtype.ext (pmap_apply_congr_ham (annihilNat_prime p) rfl _ _)

/-- Prime specialization `createNatCore p = createSiteCore p` on `ketSpan`. -/
theorem createNatCore_prime (p : Nat.Primes) : createNatCore (p : ℕ+) = createSiteCore p := by
  refine ketSpan_ext fun k ↦ Subtype.ext ?_
  erw [createNatCore_coe, createSiteCore_coe, createNat_ket, createSite_ket]
  rw [mul_comm k (p : ℕ+), factWeight_mul_prime, mul_div_cancel_right₀ _ (factWeight_ne_zero k)]

/-- Identity `annihilNatCore 1 = 1` on `ketSpan`. -/
theorem annihilNatCore_one : annihilNatCore 1 = 1 := by
  refine ketSpan_ext fun k ↦ Subtype.ext ?_
  have h1 : PNat.divExact k 1 = k := (one_mul _).symm.trans (PNat.mul_div_exact (one_dvd k))
  erw [annihilNatCore_coe, annihilNat_ket]
  rw [dite_eq_left (one_dvd k), h1, div_self (factWeight_ne_zero k)]; simp [ketCore]

/-- Identity `createNatCore 1 = 1` on `ketSpan`. -/
theorem createNatCore_one : createNatCore 1 = 1 := by
  refine ketSpan_ext fun k ↦ Subtype.ext ?_
  erw [createNatCore_coe, createNat_ket]
  rw [mul_one, div_self (factWeight_ne_zero k)]; simp [ketCore]

/-- Semigroup law `annihilNatCore m * annihilNatCore n = annihilNatCore (m * n)` on `ketSpan`. -/
theorem annihilNatCore_mul (m n : ℕ+) :
    annihilNatCore m * annihilNatCore n = annihilNatCore (m * n) :=
  ketSpan_ext fun k ↦ Subtype.ext (annihilNat_mul_ket m n k)

/-- Semigroup law `createNatCore m * createNatCore n = createNatCore (m * n)` on `ketSpan`. -/
theorem createNatCore_mul (m n : ℕ+) :
    createNatCore m * createNatCore n = createNatCore (m * n) := by
  refine ketSpan_ext fun k ↦ Subtype.ext ?_
  have hn : createNatCore n (ketCore k) =
      ((factWeight (k * n) / factWeight k : ℝ) : ℂ) • ketCore (k * n) :=
    Subtype.ext (by erw [createNatCore_coe, createNat_ket]; rfl)
  change (createNatCore m (createNatCore n (ketCore k)) : BosonFock) = _
  rw [hn, map_smul, Submodule.coe_smul]
  erw [createNatCore_coe, createNatCore_coe, createNat_ket, createNat_ket]
  rw [smul_smul, ← Complex.ofReal_mul, mul_comm (factWeight (k * n) / factWeight k),
    div_mul_div_cancel₀ (factWeight_ne_zero (k * n)), mul_assoc k n m, mul_comm n m]

/-- Power identity `annihilNatCore n ^ m = annihilNatCore (n ^ m)` on `ketSpan`. -/
theorem annihilNatCore_pow (n : ℕ+) (m : ℕ) :
    annihilNatCore n ^ m = annihilNatCore (n ^ m) := by
  induction m with
  | zero => simp [annihilNatCore_one]
  | succ m ih => rw [pow_succ, ih, annihilNatCore_mul, pow_succ]

/-- Power identity `createNatCore n ^ m = createNatCore (n ^ m)` on `ketSpan`. -/
theorem createNatCore_pow (n : ℕ+) (m : ℕ) :
    createNatCore n ^ m = createNatCore (n ^ m) := by
  induction m with
  | zero => simp [createNatCore_one]
  | succ m ih => rw [pow_succ, ih, createNatCore_mul, pow_succ]

/-- Factorization $\hat{N}_p = \hat{a}_p^\dagger \hat{a}_p$ on `ketSpan`. -/
theorem siteNumberCore_eq (p : Nat.Primes) :
    siteNumberCore p = createSiteCore p * annihilSiteCore p :=
  ketSpan_ext fun k ↦ Subtype.ext (siteNumberOp_eq_createSite_comp_annihilSite_ket p k)

/-- Site CCR $[\hat{a}_p, \hat{a}_q^\dagger] = \delta_{p,q}$ on `ketSpan`. -/
theorem comm_annihilSiteCore_createSiteCore (p q : Nat.Primes) :
    annihilSiteCore p * createSiteCore q - createSiteCore q * annihilSiteCore p =
      if p = q then 1 else 0 := by
  refine ketSpan_ext fun k ↦ Subtype.ext ?_
  have h := annihilSite_createSite_sub_ket p q k
  split_ifs with hpq
  · subst hpq; simpa [ketCore] using h
  · simpa [hpq, ketCore] using h

private lemma comm_pow_right_of_comm_eq_one {R : Type*} [Ring R] {a b : R} (h : a * b - b * a = 1)
    (m : ℕ) : a ^ (m + 1) * b - b * a ^ (m + 1) = (m + 1) • a ^ m := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    have hsplit : a ^ (m + 2) * b - b * a ^ (m + 2) =
        a * (a ^ (m + 1) * b - b * a ^ (m + 1)) + (a * b - b * a) * a ^ (m + 1) := by
      rw [pow_succ' a (m + 1)]; noncomm_ring
    rw [hsplit, ih, h, one_mul, nsmul_eq_mul, nsmul_eq_mul, ← mul_assoc,
      (Nat.cast_comm (m + 1) a).symm, mul_assoc _ a (a ^ m), ← pow_succ' a m]
    push_cast; noncomm_ring

private lemma comm_left_pow_of_comm_eq_one {R : Type*} [Ring R] {a b : R} (h : a * b - b * a = 1)
    (m : ℕ) : a * b ^ (m + 1) - b ^ (m + 1) * a = (m + 1) • b ^ m := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    have hsplit : a * b ^ (m + 2) - b ^ (m + 2) * a =
        (a * b ^ (m + 1) - b ^ (m + 1) * a) * b + b ^ (m + 1) * (a * b - b * a) := by
      rw [pow_succ b (m + 1)]; noncomm_ring
    rw [hsplit, ih, h, mul_one, nsmul_eq_mul, nsmul_eq_mul, mul_assoc _ (b ^ m) b, ← pow_succ b m]
    push_cast; noncomm_ring

/-- Higher-power site commutator $[\hat{a}_p^m, \hat{a}_p^\dagger] = m \hat{a}_p^{m-1}$ on
`ketSpan` for all $m \ge 1$. -/
theorem comm_annihilSiteCore_pow_createSiteCore (p : Nat.Primes) {m : ℕ} (hm : 1 ≤ m) :
    annihilSiteCore p ^ m * createSiteCore p - createSiteCore p * annihilSiteCore p ^ m =
      m • annihilSiteCore p ^ (m - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [Nat.succ_sub_one]
  exact comm_pow_right_of_comm_eq_one
    (by simpa using comm_annihilSiteCore_createSiteCore p p) k

/-- Higher-power site commutator $[\hat{a}_p, (\hat{a}_p^\dagger)^m] = m (\hat{a}_p^\dagger)^{m-1}$
on `ketSpan` for all $m \ge 1$. -/
theorem comm_annihilSiteCore_createSiteCore_pow (p : Nat.Primes) {m : ℕ} (hm : 1 ≤ m) :
    annihilSiteCore p * createSiteCore p ^ m - createSiteCore p ^ m * annihilSiteCore p =
      m • createSiteCore p ^ (m - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [Nat.succ_sub_one]
  exact comm_left_pow_of_comm_eq_one
    (by simpa using comm_annihilSiteCore_createSiteCore p p) k

private lemma comm_createNatCore_annihilNatCore_diag (k n : ℕ+) (f : ℕ+ → ℕ)
    (hf : ∀ a b : ℕ+, f (a * b) = f a + f b) (D : Module.End ℂ ketSpan)
    (hD : ∀ j : ℕ+, D (ketCore j) = (f j : ℂ) • ketCore j) :
    (createNatCore k * annihilNatCore n) * D - D * (createNatCore k * annihilNatCore n) =
      ((f n : ℤ) - f k) • (createNatCore k * annihilNatCore n) := by
  refine ketSpan_ext fun j ↦ ?_
  change (createNatCore k * annihilNatCore n) (D (ketCore j)) -
      D ((createNatCore k * annihilNatCore n) (ketCore j)) = _
  rw [hD j, map_smul]
  have hann : annihilNatCore n (ketCore j) = if hn : n ∣ j then
      ((factWeight j / factWeight (PNat.divExact j n) : ℝ) : ℂ) • ketCore (PNat.divExact j n)
      else 0 := by
    apply Subtype.ext; erw [annihilNatCore_coe, annihilNat_ket]; split_ifs <;> rfl
  have hT : (createNatCore k * annihilNatCore n) (ketCore j) = if hn : n ∣ j then
      (((factWeight j / factWeight (PNat.divExact j n) : ℝ) *
          (factWeight (PNat.divExact j n * k) / factWeight (PNat.divExact j n)) : ℝ) : ℂ) •
        ketCore (PNat.divExact j n * k) else 0 := by
    change createNatCore k (annihilNatCore n (ketCore j)) = _; rw [hann]
    split_ifs with hn
    · apply Subtype.ext; rw [map_smul, Submodule.coe_smul]
      erw [createNatCore_coe, createNat_ket]; rw [smul_smul]; push_cast; rfl
    · rw [map_zero]
  by_cases hn : n ∣ j
  · rw [hT, dite_eq_left hn, map_smul, hD, smul_smul, smul_smul, ← sub_smul,
      LinearMap.smul_apply, hT, dite_eq_left hn, ← Int.cast_smul_eq_zsmul ℂ, smul_smul]
    have hj : j = PNat.divExact j n * n := (PNat.mul_div_exact hn).symm.trans (mul_comm _ _)
    have hdiff : (f j : ℂ) - (f (PNat.divExact j n * k) : ℂ) = (f n : ℂ) - (f k : ℂ) := by
      rw [congrArg f hj, hf (PNat.divExact j n) n, hf (PNat.divExact j n) k]; push_cast; ring
    congr 1; push_cast
    let w : ℂ := (factWeight j : ℂ) / (factWeight (PNat.divExact j n) : ℂ) *
      ((factWeight (PNat.divExact j n * k) : ℂ) / (factWeight (PNat.divExact j n) : ℂ))
    change (f j : ℂ) * w - w * (f (PNat.divExact j n * k) : ℂ) = ((f n : ℂ) - f k) * w
    calc (f j : ℂ) * w - w * (f (PNat.divExact j n * k) : ℂ)
      _ = ((f j : ℂ) - (f (PNat.divExact j n * k) : ℂ)) * w := by ring
      _ = ((f n : ℂ) - f k) * w := by rw [hdiff]
  · rw [hT, dite_eq_right hn, smul_zero, map_zero, sub_zero, LinearMap.smul_apply, hT,
      dite_eq_right hn, smul_zero]

/-- Commutator $[\hat{a}_k^\dagger \hat{a}_n, \hat{N}_p] = (a_p(n) - a_p(k))\,
\hat{a}_k^\dagger \hat{a}_n$ on `ketSpan`. -/
theorem comm_createNatCore_annihilNatCore_siteNumberCore (k n : ℕ+) (p : Nat.Primes) :
    (createNatCore k * annihilNatCore n) * siteNumberCore p -
        siteNumberCore p * (createNatCore k * annihilNatCore n) =
      ((primeExp p n : ℤ) - primeExp p k) • (createNatCore k * annihilNatCore n) :=
  comm_createNatCore_annihilNatCore_diag k n (primeExp p) (primeExp_mul p) (siteNumberCore p)
    fun j ↦ Subtype.ext (siteNumberOp_ket p j)

/-- Commutator $[\hat{a}_k^\dagger \hat{a}_n, \hat{N}] = (\Omega(n) - \Omega(k))\,
\hat{a}_k^\dagger \hat{a}_n$ on `ketSpan`. -/
theorem comm_createNatCore_annihilNatCore_totalNumberCore (k n : ℕ+) :
    (createNatCore k * annihilNatCore n) * totalNumberCore -
        totalNumberCore * (createNatCore k * annihilNatCore n) =
      ((primeOmega n : ℤ) - primeOmega k) • (createNatCore k * annihilNatCore n) :=
  comm_createNatCore_annihilNatCore_diag k n primeOmega primeOmega_mul totalNumberCore
    fun j ↦ Subtype.ext (totalNumberOp_ket j)

/-- Number-operator commutator for symmetric hopping terms:
$[h \hat{a}_n^\dagger \hat{a}_k + h^* \hat{a}_k^\dagger \hat{a}_n, \hat{N}] =
h(\Omega(k) - \Omega(n))\,\hat{a}_n^\dagger \hat{a}_k +
h^*(\Omega(n) - \Omega(k))\,\hat{a}_k^\dagger \hat{a}_n$ on `ketSpan`. -/
theorem comm_hoppingTerm_totalNumberCore (n k : ℕ+) (h : ℂ) :
    (h • (createNatCore n * annihilNatCore k) + star h • (createNatCore k * annihilNatCore n)) *
          totalNumberCore -
        totalNumberCore *
          (h • (createNatCore n * annihilNatCore k) +
            star h • (createNatCore k * annihilNatCore n)) =
      (h * ((primeOmega k : ℂ) - primeOmega n)) • (createNatCore n * annihilNatCore k) +
        (star h * ((primeOmega n : ℂ) - primeOmega k)) • (createNatCore k * annihilNatCore n) := by
  have h1 := comm_createNatCore_annihilNatCore_totalNumberCore n k
  have h2 := comm_createNatCore_annihilNatCore_totalNumberCore k n
  rw [← Int.cast_smul_eq_zsmul ℂ] at h1 h2
  have hlin :
      (h • (createNatCore n * annihilNatCore k) + star h • (createNatCore k * annihilNatCore n)) *
          totalNumberCore -
        totalNumberCore *
          (h • (createNatCore n * annihilNatCore k) +
            star h • (createNatCore k * annihilNatCore n)) =
      h • ((createNatCore n * annihilNatCore k) * totalNumberCore -
          totalNumberCore * (createNatCore n * annihilNatCore k)) +
        star h • ((createNatCore k * annihilNatCore n) * totalNumberCore -
          totalNumberCore * (createNatCore k * annihilNatCore n)) := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]; module
  rw [hlin, h1, h2, smul_smul, smul_smul]; push_cast; rfl

/-- Particle-number conservation on `ketSpan`: if $\Omega(n) = \Omega(k)$, then
$h \hat{a}_n^\dagger \hat{a}_k + h^* \hat{a}_k^\dagger \hat{a}_n$ commutes with $\hat{N}$. -/
theorem comm_hoppingTerm_totalNumberCore_eq_zero {n k : ℕ+} (hOm : primeOmega n = primeOmega k)
    (h : ℂ) :
    (h • (createNatCore n * annihilNatCore k) + star h • (createNatCore k * annihilNatCore n)) *
          totalNumberCore -
        totalNumberCore *
          (h • (createNatCore n * annihilNatCore k) +
            star h • (createNatCore k * annihilNatCore n)) = 0 := by
  rw [comm_hoppingTerm_totalNumberCore, hOm]; simp

/-! ### Wick-ordered polynomial Hamiltonians, erratum, and generalized hopping -/

/-- Wick-ordered monomial operator $(\hat{a}_n^\dagger)^m \hat{a}_n^m$ on `ketSpan`. -/
def wickMonomial (n : ℕ+) (m : ℕ) : Module.End ℂ ketSpan :=
  createNatCore n ^ m * annihilNatCore n ^ m

/-- Definitional unfolding of `wickMonomial`. -/
theorem wickMonomial_def (n : ℕ+) (m : ℕ) :
    wickMonomial n m = createNatCore n ^ m * annihilNatCore n ^ m := by rfl

/-- Wick-ordered polynomial operator $\mathrm{Poly}(:\!\hat{a}_n^\dagger \hat{a}_n\!:)$ on
`ketSpan`. -/
def wickPoly (P : Polynomial ℝ) (n : ℕ+) : Module.End ℂ ketSpan :=
  P.sum fun m c ↦ (c : ℂ) • wickMonomial n m

/-- Definitional unfolding of `wickPoly`. -/
theorem wickPoly_def (P : Polynomial ℝ) (n : ℕ+) :
    wickPoly P n = P.sum fun m c ↦ (c : ℂ) • wickMonomial n m := by rfl

/-- Every Wick-ordered monomial $(\hat{a}_n^\dagger)^m \hat{a}_n^m$ commutes with $\hat{N}$ on
`ketSpan`. -/
theorem wickMonomial_comm_totalNumberCore (n : ℕ+) (m : ℕ) :
    wickMonomial n m * totalNumberCore - totalNumberCore * wickMonomial n m = 0 := by
  rw [wickMonomial_def, createNatCore_pow, annihilNatCore_pow,
    comm_createNatCore_annihilNatCore_totalNumberCore]; simp

/-- Every Wick-ordered polynomial operator $\mathrm{Poly}(:\!\hat{a}_n^\dagger \hat{a}_n\!:)$
commutes with $\hat{N}$ on `ketSpan`. -/
theorem wickPoly_comm_totalNumberCore (P : Polynomial ℝ) (n : ℕ+) :
    wickPoly P n * totalNumberCore - totalNumberCore * wickPoly P n = 0 := by
  rw [wickPoly_def, Polynomial.sum_def, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, wickMonomial_comm_totalNumberCore, smul_zero]

/-- Eigenstate identity $\hat{a}_n^m |s\rangle = \hat{a}_{n^m} |s\rangle = n^{-ms} |s\rangle$ for
$\mathrm{Re}(s) > 1/2$. -/
theorem annihilNat_pow_ncs {s : ℂ} (hs : 1 / 2 < s.re) (n : ℕ+) (m : ℕ) :
    annihilNat (n ^ m) ⟨ncs s, ncs_mem_annihilNatDomain hs (n ^ m)⟩ =
      ((n : ℂ) ^ (-s)) ^ m • ncs s := by
  rw [annihilNat_ncs hs (n ^ m), pnat_pow_cpow_neg]

/-- Expectation of a Wick-ordered monomial on $|s\rangle$ for $\mathrm{Re}(s) > 1/2$:
$\langle s | (\hat{a}_n^\dagger)^m \hat{a}_n^m | s\rangle = n^{-2m\sigma}$. -/
theorem inner_ncs_wickMonomial {s : ℂ} (hs : 1 / 2 < s.re) (n : ℕ+) (m : ℕ) :
    ⟪ncs s, createNat (n ^ m) ⟨annihilNat (n ^ m) ⟨ncs s, ncs_mem_annihilNatDomain hs (n ^ m)⟩,
        annihilNat_ncs_mem_createNatDomain hs (n ^ m) (n ^ m)⟩⟫_ℂ =
      (((n : ℝ) ^ (-2 * (m : ℝ) * s.re) : ℝ) : ℂ) := by
  let w : createNatDomain (n ^ m) :=
    ⟨annihilNat (n ^ m) ⟨ncs s, ncs_mem_annihilNatDomain hs (n ^ m)⟩,
      annihilNat_ncs_mem_createNatDomain hs (n ^ m) (n ^ m)⟩
  have hw : (w : BosonFock) = ((n : ℂ) ^ (-s)) ^ m • ncs s := annihilNat_pow_ncs hs n m
  change ⟪ncs s, createNat (n ^ m) w⟫_ℂ = _
  have hadj :=
    inner_annihilNat_eq_inner_createNat (n ^ m) ⟨ncs s, ncs_mem_annihilNatDomain hs (n ^ m)⟩ w
  change ⟪annihilNat (n ^ m) ⟨ncs s, ncs_mem_annihilNatDomain hs (n ^ m)⟩, (w : BosonFock)⟫_ℂ =
      ⟪ncs s, createNat (n ^ m) w⟫_ℂ at hadj
  rw [← hadj, annihilNat_pow_ncs hs n m, hw, inner_self_eq_norm_sq_to_K, norm_smul, norm_pow,
    norm_ncs hs, mul_one, norm_pnat_cpow_neg n s, ← Real.rpow_natCast ((n : ℝ) ^ (-s.re)) m,
    ← Real.rpow_mul (Nat.cast_nonneg _)]
  simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow]
  rw [← Real.rpow_natCast ((n : ℝ) ^ (-s.re * m)) 2, ← Real.rpow_mul (Nat.cast_nonneg _)]
  congr 2; ring

private lemma inner_ncs_wickMonomial_eq_pow {s : ℂ} (hs : 1 / 2 < s.re) (n : ℕ+) (m : ℕ) :
    ⟪ncs s, createNat (n ^ m) ⟨annihilNat (n ^ m) ⟨ncs s, ncs_mem_annihilNatDomain hs (n ^ m)⟩,
        annihilNat_ncs_mem_createNatDomain hs (n ^ m) (n ^ m)⟩⟫_ℂ =
      ((((n : ℝ) ^ (-2 * s.re)) ^ m : ℝ) : ℂ) := by
  rw [inner_ncs_wickMonomial hs n m, ← Real.rpow_natCast ((n : ℝ) ^ (-2 * s.re)) m,
    ← Real.rpow_mul (Nat.cast_nonneg _)]
  congr 2; ring

/-- Expectation of a single site Wick-ordered polynomial on $|s\rangle$:
$\langle s | \mathrm{Poly}(:\!\hat{a}_n^\dagger \hat{a}_n\!: ) | s\rangle =
\mathrm{Poly}(n^{-2\sigma})$. -/
theorem inner_ncs_wickPoly {s : ℂ} (hs : 1 / 2 < s.re) (P : Polynomial ℝ) (n : ℕ+) :
    P.sum (fun m c ↦ (c : ℂ) *
        ⟪ncs s, createNat (n ^ m) ⟨annihilNat (n ^ m) ⟨ncs s, ncs_mem_annihilNatDomain hs (n ^ m)⟩,
          annihilNat_ncs_mem_createNatDomain hs (n ^ m) (n ^ m)⟩⟫_ℂ) =
      Complex.ofReal (P.eval ((n : ℝ) ^ (-2 * s.re))) := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Polynomial.sum_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [inner_ncs_wickMonomial_eq_pow hs n m, Complex.ofReal_mul]

/-- Composite hopping matrix element $\langle s | \hat{a}_k^\dagger \hat{a}_n | s\rangle =
n^{-s} k^{-s^*}$ for $\mathrm{Re}(s) > 1/2$. -/
theorem inner_ncs_createNat_annihilNat {s : ℂ} (hs : 1 / 2 < s.re) (k n : ℕ+) :
    ⟪ncs s, createNat k ⟨annihilNat n ⟨ncs s, ncs_mem_annihilNatDomain hs n⟩,
        annihilNat_ncs_mem_createNatDomain hs k n⟩⟫_ℂ =
      (n : ℂ) ^ (-s) * (k : ℂ) ^ (-star s) := by
  let w : createNatDomain k :=
    ⟨annihilNat n ⟨ncs s, ncs_mem_annihilNatDomain hs n⟩,
      annihilNat_ncs_mem_createNatDomain hs k n⟩
  have hw : (w : BosonFock) = ((n : ℂ) ^ (-s)) • ncs s := annihilNat_ncs hs n
  change ⟪ncs s, createNat k w⟫_ℂ = _
  have hadj := inner_annihilNat_eq_inner_createNat k ⟨ncs s, ncs_mem_annihilNatDomain hs k⟩ w
  change ⟪annihilNat k ⟨ncs s, ncs_mem_annihilNatDomain hs k⟩, (w : BosonFock)⟫_ℂ =
      ⟪ncs s, createNat k w⟫_ℂ at hadj
  rw [← hadj, annihilNat_ncs hs k, hw, inner_smul_left, inner_smul_right,
    inner_self_eq_norm_sq_to_K, norm_ncs hs]
  simp only [Complex.coe_algebraMap, Complex.ofReal_one, one_pow, mul_one, starRingEnd_apply,
    star_pnat_cpow_neg k s]
  ring

/-- Riemann-zeta summability of the diagonal polynomial expectation series
$\sum_{n \in \mathbb{N}_+} \mathrm{Poly}(n^{-2\sigma})$ whenever $\mathrm{Poly}(0) = 0$ and
$\mathrm{Re}(s) > 1/2$. -/
theorem summable_poly_rpow_neg_ncs {P : Polynomial ℝ} (hP0 : P.coeff 0 = 0) {s : ℂ}
    (hs : 1 / 2 < s.re) : Summable (fun n : ℕ+ ↦ P.eval ((n : ℝ) ^ (-2 * s.re))) := by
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

/-- Automatic summability of bounded off-diagonal hopping weights when $\mathrm{Re}(s) > 1$. -/
theorem summable_hoppingWeight_of_bounded {h : ℕ+ → ℕ+ → ℂ} {C : ℝ} (hC : ∀ n k, ‖h n k‖ ≤ C)
    {s : ℂ} (hs : 1 < s.re) :
    Summable (fun x : {x : ℕ+ × ℕ+ // x.1 ≠ x.2 ∧ primeOmega x.1 = primeOmega x.2} ↦
      ‖h x.1.1 x.1.2‖ * (x.1.1 : ℝ) ^ (-s.re) * (x.1.2 : ℝ) ^ (-s.re)) := by
  have hnat : Summable (fun n : ℕ+ ↦ (n : ℝ) ^ (-s.re)) :=
    (Real.summable_nat_rpow.mpr (by linarith : -s.re < -1)).comp_injective PNat.coe_injective
  have hpair : Summable (fun nk : ℕ+ × ℕ+ ↦ (nk.1 : ℝ) ^ (-s.re) * (nk.2 : ℝ) ^ (-s.re)) :=
    summable_mul_of_summable_norm (hnat.congr fun n ↦ (Real.norm_of_nonneg (by positivity)).symm)
      (hnat.congr fun n ↦ (Real.norm_of_nonneg (by positivity)).symm)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun x ↦ ?_)
    ((hpair.comp_injective Subtype.val_injective).mul_left C)
  rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (hC x.1.1 x.1.2) (by positivity)

/-- Expectation value $\langle v | \hat{H} | v\rangle$ of the Wick-ordered polynomial and
number-conserving hopping Hamiltonian. -/
def wickHamiltonianExpectation (P : Polynomial ℝ) (h : ℕ+ → ℕ+ → ℂ) (v : BosonFock)
    (hv_a : ∀ n : ℕ+, v ∈ annihilNatDomain n)
    (hv_ca : ∀ k n : ℕ+, annihilNat n ⟨v, hv_a n⟩ ∈ createNatDomain k) : ℂ :=
  (∑' n : ℕ+, P.sum fun m c ↦ (c : ℂ) *
      ⟪v, createNat (n ^ m) ⟨annihilNat (n ^ m) ⟨v, hv_a (n ^ m)⟩,
        hv_ca (n ^ m) (n ^ m)⟩⟫_ℂ) +
    ∑' x : {x : ℕ+ × ℕ+ // x.1 ≠ x.2 ∧ primeOmega x.1 = primeOmega x.2},
      ⟪v, h x.1.1 x.1.2 • createNat x.1.1 ⟨annihilNat x.1.2 ⟨v, hv_a x.1.2⟩,
            hv_ca x.1.1 x.1.2⟩ +
          star (h x.1.1 x.1.2) • createNat x.1.2 ⟨annihilNat x.1.1 ⟨v, hv_a x.1.1⟩,
            hv_ca x.1.2 x.1.1⟩⟫_ℂ

/-- Definitional unfolding of `wickHamiltonianExpectation`. -/
theorem wickHamiltonianExpectation_def (P : Polynomial ℝ) (h : ℕ+ → ℕ+ → ℂ) (v : BosonFock)
    (hv_a : ∀ n : ℕ+, v ∈ annihilNatDomain n)
    (hv_ca : ∀ k n : ℕ+, annihilNat n ⟨v, hv_a n⟩ ∈ createNatDomain k) :
    wickHamiltonianExpectation P h v hv_a hv_ca =
      (∑' n : ℕ+, P.sum fun m c ↦ (c : ℂ) *
          ⟪v, createNat (n ^ m) ⟨annihilNat (n ^ m) ⟨v, hv_a (n ^ m)⟩,
            hv_ca (n ^ m) (n ^ m)⟩⟫_ℂ) +
        ∑' x : {x : ℕ+ × ℕ+ // x.1 ≠ x.2 ∧ primeOmega x.1 = primeOmega x.2},
          ⟪v, h x.1.1 x.1.2 • createNat x.1.1 ⟨annihilNat x.1.2 ⟨v, hv_a x.1.2⟩,
                hv_ca x.1.1 x.1.2⟩ +
              star (h x.1.1 x.1.2) • createNat x.1.2 ⟨annihilNat x.1.1 ⟨v, hv_a x.1.1⟩,
                hv_ca x.1.2 x.1.1⟩⟫_ℂ := by
  rfl

/-- Summability of the hopping expectation series in `wickHamiltonianExpectation` on $|s\rangle$
under the hopping-weight convergence hypothesis. -/
theorem summable_wickHamiltonianHopping_ncs {s : ℂ} (hs : 1 / 2 < s.re) {h : ℕ+ → ℕ+ → ℂ}
    (hh : Summable (fun x : {x : ℕ+ × ℕ+ // x.1 ≠ x.2 ∧ primeOmega x.1 = primeOmega x.2} ↦
      ‖h x.1.1 x.1.2‖ * (x.1.1 : ℝ) ^ (-s.re) * (x.1.2 : ℝ) ^ (-s.re))) :
    Summable (fun x : {x : ℕ+ × ℕ+ // x.1 ≠ x.2 ∧ primeOmega x.1 = primeOmega x.2} ↦
      ⟪ncs s, h x.1.1 x.1.2 • createNat x.1.1 ⟨annihilNat x.1.2
              ⟨ncs s, ncs_mem_annihilNatDomain hs x.1.2⟩,
            annihilNat_ncs_mem_createNatDomain hs x.1.1 x.1.2⟩ +
          star (h x.1.1 x.1.2) • createNat x.1.2 ⟨annihilNat x.1.1
              ⟨ncs s, ncs_mem_annihilNatDomain hs x.1.1⟩,
            annihilNat_ncs_mem_createNatDomain hs x.1.2 x.1.1⟩⟫_ℂ) := by
  refine Summable.of_norm_bounded (hh.mul_left 2) fun x ↦ ?_
  rw [inner_add_right, inner_smul_right, inner_smul_right,
    inner_ncs_createNat_annihilNat hs x.1.1 x.1.2,
    inner_ncs_createNat_annihilNat hs x.1.2 x.1.1]
  calc ‖h x.1.1 x.1.2 * ((x.1.2 : ℂ) ^ (-s) * (x.1.1 : ℂ) ^ (-star s)) +
        star (h x.1.1 x.1.2) * ((x.1.1 : ℂ) ^ (-s) * (x.1.2 : ℂ) ^ (-star s))‖
    _ ≤ ‖h x.1.1 x.1.2 * ((x.1.2 : ℂ) ^ (-s) * (x.1.1 : ℂ) ^ (-star s))‖ +
        ‖star (h x.1.1 x.1.2) * ((x.1.1 : ℂ) ^ (-s) * (x.1.2 : ℂ) ^ (-star s))‖ := norm_add_le _ _
    _ = 2 * (‖h x.1.1 x.1.2‖ * (x.1.1 : ℝ) ^ (-s.re) * (x.1.2 : ℝ) ^ (-s.re)) := by
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_star, norm_pnat_cpow_neg_star,
        norm_pnat_cpow_neg_star, norm_pnat_cpow_neg, norm_pnat_cpow_neg]; ring

/-- Expectation formula for Wick-ordered polynomial Hamiltonians on $|s\rangle$: when
`P.coeff 0 = 0`, $\mathrm{Re}(s) > 1/2$, and hopping weights satisfy `hh`, both constituent series
converge and evaluate to
$\sum_n \mathrm{Poly}(n^{-2\sigma}) + \sum_{n \ne k : \Omega(n) = \Omega(k)}
(h_{n,k} n^{-s^*} k^{-s} + h_{n,k}^* k^{-s^*} n^{-s})$. -/
theorem wickHamiltonianExpectation_ncs {P : Polynomial ℝ} (hP0 : P.coeff 0 = 0)
    {h : ℕ+ → ℕ+ → ℂ} {s : ℂ} (hs : 1 / 2 < s.re)
    (hh : Summable (fun x : {x : ℕ+ × ℕ+ // x.1 ≠ x.2 ∧ primeOmega x.1 = primeOmega x.2} ↦
      ‖h x.1.1 x.1.2‖ * (x.1.1 : ℝ) ^ (-s.re) * (x.1.2 : ℝ) ^ (-s.re))) :
    Summable (fun n : ℕ+ ↦ Complex.ofReal (P.eval ((n : ℝ) ^ (-2 * s.re)))) ∧
      Summable (fun x : {x : ℕ+ × ℕ+ // x.1 ≠ x.2 ∧ primeOmega x.1 = primeOmega x.2} ↦
        h x.1.1 x.1.2 * (x.1.1 : ℂ) ^ (-star s) * (x.1.2 : ℂ) ^ (-s) +
          star (h x.1.1 x.1.2) * (x.1.2 : ℂ) ^ (-star s) * (x.1.1 : ℂ) ^ (-s)) ∧
      wickHamiltonianExpectation P h (ncs s) (ncs_mem_annihilNatDomain hs)
          (annihilNat_ncs_mem_createNatDomain hs) =
        (∑' n : ℕ+, Complex.ofReal (P.eval ((n : ℝ) ^ (-2 * s.re)))) +
          ∑' x : {x : ℕ+ × ℕ+ // x.1 ≠ x.2 ∧ primeOmega x.1 = primeOmega x.2},
            (h x.1.1 x.1.2 * (x.1.1 : ℂ) ^ (-star s) * (x.1.2 : ℂ) ^ (-s) +
              star (h x.1.1 x.1.2) * (x.1.2 : ℂ) ^ (-star s) * (x.1.1 : ℂ) ^ (-s)) := by
  have hterm : ∀ x : {x : ℕ+ × ℕ+ // x.1 ≠ x.2 ∧ primeOmega x.1 = primeOmega x.2},
      ⟪ncs s, h x.1.1 x.1.2 • createNat x.1.1 ⟨annihilNat x.1.2
              ⟨ncs s, ncs_mem_annihilNatDomain hs x.1.2⟩,
            annihilNat_ncs_mem_createNatDomain hs x.1.1 x.1.2⟩ +
          star (h x.1.1 x.1.2) • createNat x.1.2 ⟨annihilNat x.1.1
              ⟨ncs s, ncs_mem_annihilNatDomain hs x.1.1⟩,
            annihilNat_ncs_mem_createNatDomain hs x.1.2 x.1.1⟩⟫_ℂ =
      h x.1.1 x.1.2 * (x.1.1 : ℂ) ^ (-star s) * (x.1.2 : ℂ) ^ (-s) +
        star (h x.1.1 x.1.2) * (x.1.2 : ℂ) ^ (-star s) * (x.1.1 : ℂ) ^ (-s) := fun x ↦ by
    rw [inner_add_right, inner_smul_right, inner_smul_right,
      inner_ncs_createNat_annihilNat hs x.1.1 x.1.2,
      inner_ncs_createNat_annihilNat hs x.1.2 x.1.1]; ring
  refine ⟨Complex.summable_ofReal.mpr (summable_poly_rpow_neg_ncs hP0 hs),
    (summable_wickHamiltonianHopping_ncs hs hh).congr hterm, ?_⟩
  rw [wickHamiltonianExpectation_def]; congr 1
  · exact tsum_congr fun n ↦ inner_ncs_wickPoly hs P n
  · exact tsum_congr hterm

/-- Bounded-weight specialization of `wickHamiltonianExpectation_ncs` for $\mathrm{Re}(s) > 1$. -/
theorem wickHamiltonianExpectation_ncs_of_bounded {P : Polynomial ℝ} (hP0 : P.coeff 0 = 0)
    {h : ℕ+ → ℕ+ → ℂ} {C : ℝ} (hC : ∀ n k, ‖h n k‖ ≤ C) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ+ ↦ Complex.ofReal (P.eval ((n : ℝ) ^ (-2 * s.re)))) ∧
      Summable (fun x : {x : ℕ+ × ℕ+ // x.1 ≠ x.2 ∧ primeOmega x.1 = primeOmega x.2} ↦
        h x.1.1 x.1.2 * (x.1.1 : ℂ) ^ (-star s) * (x.1.2 : ℂ) ^ (-s) +
          star (h x.1.1 x.1.2) * (x.1.2 : ℂ) ^ (-star s) * (x.1.1 : ℂ) ^ (-s)) ∧
      wickHamiltonianExpectation P h (ncs s) (ncs_mem_annihilNatDomain (by linarith))
          (annihilNat_ncs_mem_createNatDomain (by linarith)) =
        (∑' n : ℕ+, Complex.ofReal (P.eval ((n : ℝ) ^ (-2 * s.re)))) +
          ∑' x : {x : ℕ+ × ℕ+ // x.1 ≠ x.2 ∧ primeOmega x.1 = primeOmega x.2},
            (h x.1.1 x.1.2 * (x.1.1 : ℂ) ^ (-star s) * (x.1.2 : ℂ) ^ (-s) +
              star (h x.1.1 x.1.2) * (x.1.2 : ℂ) ^ (-star s) * (x.1.1 : ℂ) ^ (-s)) :=
  wickHamiltonianExpectation_ncs hP0 (by linarith) (summable_hoppingWeight_of_bounded hC hs)

/-- Concrete erratum counterexample for `\label{s_Hamiltonian}` when $\mathrm{Poly}(0) \ne 0$:
for `Polynomial.C 1`, $h = 0$, and $s = 2$, the standing half-plane hypothesis holds, yet
$\mathrm{Poly}(n^{-2\sigma}) = 1$ for every $n \in \mathbb{N}_+$ and the diagonal series
diverges. -/
theorem hamilt_const_poly_not_summable :
    let P : Polynomial ℝ := Polynomial.C 1
    let s : ℂ := 2
    1 / 2 < s.re ∧ P.coeff 0 ≠ 0 ∧
      (∀ n : ℕ+, P.eval ((n : ℝ) ^ (-2 * s.re)) = 1) ∧
      ¬ Summable (fun n : ℕ+ ↦ P.eval ((n : ℝ) ^ (-2 * s.re))) := by
  intro P s
  refine ⟨by norm_num [s], by simp [P], fun n ↦ by simp [P], ?_⟩
  simp only [P, Polynomial.eval_C]
  intro hsum
  exact one_ne_zero (tendsto_const_nhds_iff.mp hsum.tendsto_cofinite_zero)

/-- Expectation value $\langle v | \hat{H}_N | v\rangle$ of the bounded-sector generalized
hopping Hamiltonian $\hat{H}_N = \sum_{\Omega(k) = \Omega(n) \le N} \hat{a}_n^\dagger \hat{a}_k$. -/
def genHoppingExpectation (N : ℕ) (v : BosonFock) (hv : ∀ k : ℕ+, v ∈ annihilNatDomain k) : ℂ :=
  ∑' kn : ℕ+ × ℕ+,
    if primeOmega kn.1 = primeOmega kn.2 ∧ primeOmega kn.1 ≤ N then
      ⟪annihilNat kn.1 ⟨v, hv kn.1⟩, annihilNat kn.2 ⟨v, hv kn.2⟩⟫_ℂ
    else 0

/-- Definitional unfolding of `genHoppingExpectation`. -/
theorem genHoppingExpectation_def (N : ℕ) (v : BosonFock)
    (hv : ∀ k : ℕ+, v ∈ annihilNatDomain k) :
    genHoppingExpectation N v hv =
      ∑' kn : ℕ+ × ℕ+,
        if primeOmega kn.1 = primeOmega kn.2 ∧ primeOmega kn.1 ≤ N then
          ⟪annihilNat kn.1 ⟨v, hv kn.1⟩, annihilNat kn.2 ⟨v, hv kn.2⟩⟫_ℂ
        else 0 := by
  rfl

/-- Splitting identity $\sum_{m=0}^N |P_m(s)|^2 = 1 + \sum_{m=1}^N |P_m(s)|^2$. -/
theorem sum_range_norm_sq_complexGenPrimeZeta (N : ℕ) (s : ℂ) :
    ∑ m ∈ Finset.range (N + 1), ‖complexGenPrimeZeta m s‖ ^ 2 =
      1 + ∑ m ∈ Finset.Icc 1 N, ‖complexGenPrimeZeta m s‖ ^ 2 := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega), add_assoc]

/-- Exact convergence and value of the bounded-sector generalized hopping expectation on $|s\rangle$
for $\mathrm{Re}(s) > 1$. -/
theorem hasSum_genHoppingExpectation_ncs (N : ℕ) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun kn : ℕ+ × ℕ+ ↦
        if primeOmega kn.1 = primeOmega kn.2 ∧ primeOmega kn.1 ≤ N then
          ⟪annihilNat kn.1 ⟨ncs s, ncs_mem_annihilNatDomain (by linarith) kn.1⟩,
            annihilNat kn.2 ⟨ncs s, ncs_mem_annihilNatDomain (by linarith) kn.2⟩⟫_ℂ
        else 0)
      ((∑ m ∈ Finset.range (N + 1), ‖complexGenPrimeZeta m s‖ ^ 2 : ℝ) : ℂ) := by
  have hs' : 1 / 2 < s.re := by linarith
  have hterm_eq : ∀ m : ℕ,
      HasSum (fun kn : ℕ+ × ℕ+ ↦
          if primeOmega kn.1 = m ∧ primeOmega kn.2 = m then
            (kn.1 : ℂ) ^ (-star s) * (kn.2 : ℂ) ^ (-s)
          else 0)
        (‖complexGenPrimeZeta m s‖ ^ 2 : ℝ) := fun m ↦ by
    have hs1 := summable_complexGenPrimeZeta m hs
    have hs2 := summable_complexGenPrimeZeta m (by simpa using hs : 1 < (star s).re)
    have hmul := hs2.hasSum.mul hs1.hasSum (summable_mul_of_summable_norm hs2.norm hs1.norm)
    have hcongr : (fun kn : ℕ+ × ℕ+ ↦
        (if primeOmega kn.1 = m then (kn.1 : ℂ) ^ (-star s) else 0) *
          (if primeOmega kn.2 = m then (kn.2 : ℂ) ^ (-s) else 0)) = fun kn : ℕ+ × ℕ+ ↦
          if primeOmega kn.1 = m ∧ primeOmega kn.2 = m then
            (kn.1 : ℂ) ^ (-star s) * (kn.2 : ℂ) ^ (-s) else 0 := by
      ext ⟨k, n⟩
      by_cases hk : primeOmega k = m <;> by_cases hn : primeOmega n = m <;> simp [hk, hn]
    rw [hcongr] at hmul
    have hstar_pz : (∑' k : ℕ+, if primeOmega k = m then (k : ℂ) ^ (-star s) else 0) =
        star (complexGenPrimeZeta m s) := by
      rw [complexGenPrimeZeta_def, Complex.star_def, Complex.conj_tsum]
      refine tsum_congr fun k ↦ ?_
      split_ifs
      · exact (star_pnat_cpow_neg k s).symm
      · simp
    have hval : (∑' k : ℕ+, if primeOmega k = m then (k : ℂ) ^ (-star s) else 0) *
          (∑' k : ℕ+, if primeOmega k = m then (k : ℂ) ^ (-s) else 0) =
        ((‖complexGenPrimeZeta m s‖ ^ 2 : ℝ) : ℂ) := by
      rw [hstar_pz, ← complexGenPrimeZeta_def, mul_comm, Complex.star_def, Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
    exact hval ▸ hmul
  have hsum_all := hasSum_sum fun m (_hm : m ∈ Finset.range (N + 1)) ↦ hterm_eq m
  rw [← Complex.ofReal_sum] at hsum_all
  refine hsum_all.congr_fun fun ⟨k, n⟩ ↦ ?_
  by_cases hkn : primeOmega k = primeOmega n ∧ primeOmega k ≤ N
  · have hmem : primeOmega k ∈ Finset.range (N + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le hkn.2)
    rw [ite_eq_left hkn, Finset.sum_eq_single (primeOmega k)
        (fun m _ hm ↦ ite_eq_right fun h ↦ hm h.1.symm) (fun h ↦ absurd hmem h),
      ite_eq_left ⟨rfl, hkn.1.symm⟩, annihilNat_ncs hs' k, annihilNat_ncs hs' n,
      inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K]
    simp only [norm_ncs hs', Complex.coe_algebraMap, Complex.ofReal_one, one_pow, mul_one,
      starRingEnd_apply, star_pnat_cpow_neg k s]
  · rw [ite_eq_right hkn]
    symm; refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [ite_eq_right]; rintro ⟨rfl, hn⟩
    exact hkn ⟨hn.symm, Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)⟩

/-- Value of the bounded-sector generalized hopping expectation on $|s\rangle$ for
$\mathrm{Re}(s) > 1$: $\langle s | \hat{H}_N | s\rangle = 1 + \sum_{m=1}^N |P_m(s)|^2$. -/
theorem genHoppingExpectation_ncs (N : ℕ) {s : ℂ} (hs : 1 < s.re) :
    genHoppingExpectation N (ncs s) (ncs_mem_annihilNatDomain (by linarith)) =
      ((1 + ∑ m ∈ Finset.Icc 1 N, ‖complexGenPrimeZeta m s‖ ^ 2 : ℝ) : ℂ) := by
  rw [genHoppingExpectation_def, (hasSum_genHoppingExpectation_ncs N hs).tsum_eq,
    sum_range_norm_sq_complexGenPrimeZeta]

end Papers.arxiv_2412_05991

end
