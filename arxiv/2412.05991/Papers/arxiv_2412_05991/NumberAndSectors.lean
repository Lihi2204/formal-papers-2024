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

public import PaperLib.Analysis.UnboundedOperator.EssentialSelfAdjoint
public import PaperLib.Analysis.UnboundedOperator.Multiplication
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Papers.arxiv_2412_05991.SiteOperators

import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Number Operators and $k$-Particle Sectors on `BosonFock`

Unbounded site and total number operators, domain hierarchy, canonical commutation relations on
$D(\hat{N})$, $k$-particle sectors, and the Hilbert direct-sum decomposition of `BosonFock`
(`arXiv:2412.05991v1`, Subsections 2.3 and 2.4):

* Site number operators `siteNumberOp` and total number operator `totalNumberOp`, self-adjointness
  `isSelfAdjoint_siteNumberOp` and `isSelfAdjoint_totalNumberOp`, and domain inclusions
  `totalNumberDomain_le_numberSqrtDomain`, `numberSqrtDomain_le_siteDomain`, and
  `totalNumberDomain_le_siteDomain`.
* Bosonic CCR on `totalNumberDomain`: `annihilSite_createSite_sub_of_mem_totalNumberDomain`,
  `annihilSite_comm_of_mem_totalNumberDomain`, and `createSite_comm_of_mem_totalNumberDomain`.
* $n$-particle sectors `particleSector`, orthogonal projections `sectorProj`, sector
  characterizations `mem_totalNumberDomain_iff_summable_sectorProj` and
  `mem_numberSqrtDomain_iff_summable_sectorProj`, vacuum sector equivalence
  `particleSector_zero_equiv`, and Hilbert direct-sum isomorphism `bosonFockSectorEquiv`.

## Source correspondence

Corresponds to `arXiv:2412.05991v1`, Subsections 2.3–2.4.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex Filter Finset Submodule
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap NNReal Topology

namespace Papers.arxiv_2412_05991

private theorem divExact_mul_right_sec (k n : ℕ+) : PNat.divExact (k * n) n = k :=
  mul_left_cancel (a := n) ((PNat.mul_div_exact (dvd_mul_left n k)).trans (mul_comm k n))

private theorem mul_self_sqrt_sec (r : ℝ) (hr : 0 ≤ r) (z : ℂ) :
    ((Real.sqrt r : ℝ) : ℂ) * (((Real.sqrt r : ℝ) : ℂ) * z) = (r : ℂ) * z := by
  calc
    ((Real.sqrt r : ℝ) : ℂ) * (((Real.sqrt r : ℝ) : ℂ) * z)
      = ((Real.sqrt r * Real.sqrt r : ℝ) : ℂ) * z := by push_cast; ring
    _ = (r : ℂ) * z := by rw [Real.mul_self_sqrt hr]

private theorem summable_mul_right_iff_sec {α : Type*} [AddCommMonoid α]
    [TopologicalSpace α] (f : ℕ+ → α) (n : ℕ+) (hsupp : ∀ m : ℕ+, ¬ n ∣ m → f m = 0) :
    Summable f ↔ Summable (fun k : ℕ+ ↦ f (k * n)) := by
  refine ((mul_left_injective n).summable_iff (f := f) fun m hm ↦ ?_).symm
  exact hsupp m fun ⟨k, hk⟩ ↦ hm ⟨k, (hk.trans (mul_comm n k)).symm⟩

/-- Domain $D(\hat{N}_p) = \{v \in \ell^2(\mathbb{N}_+) : \sum_k |v_k|^2 a_p(k)^2 < \infty\}$ of
the site number operator $\hat{N}_p$. -/
def siteNumberDomain (p : Nat.Primes) : Submodule ℂ BosonFock :=
  MeasureTheory.lpDiagonalOpDomain (fun k : ℕ+ ↦ (primeExp p k : ℂ))

/-- Unbounded site number operator $\hat{N}_p$ acting on basis states by
$\hat{N}_p |k\rangle = a_p(k) |k\rangle$. -/
noncomputable def siteNumberOp (p : Nat.Primes) : BosonFock →ₗ.[ℂ] BosonFock :=
  MeasureTheory.lpDiagonalOp (fun k : ℕ+ ↦ (primeExp p k : ℂ))

@[simp]
theorem siteNumberOp_domain (p : Nat.Primes) :
    (siteNumberOp p).domain = siteNumberDomain p := rfl

@[simp]
theorem mem_siteNumberDomain_iff (p : Nat.Primes) (v : BosonFock) :
    v ∈ siteNumberDomain p ↔ Summable (fun k : ℕ+ ↦ ‖v k‖ ^ 2 * (primeExp p k : ℝ) ^ 2) := by
  rw [siteNumberDomain, MeasureTheory.mem_lpDiagonalOpDomain_iff_summable]
  exact summable_congr fun k ↦ by rw [Complex.norm_natCast, mul_comm]

/-- Every basis ket `ket k` belongs to `siteNumberDomain p`. -/
theorem ket_mem_siteNumberDomain (p : Nat.Primes) (k : ℕ+) : ket k ∈ siteNumberDomain p :=
  MeasureTheory.lpDiagonalOp_single_mem _ k 1

/-- Eigenvalue action $\hat{N}_p |k\rangle = a_p(k) |k\rangle$. -/
theorem siteNumberOp_ket (p : Nat.Primes) (k : ℕ+) :
    siteNumberOp p ⟨ket k, ket_mem_siteNumberDomain p k⟩ = (primeExp p k : ℂ) • ket k :=
  MeasureTheory.lpDiagonalOp_single _ k 1

/-- Factorization $\hat{N}_p |k\rangle = \hat{a}_p^\dagger \hat{a}_p |k\rangle$ on basis kets. -/
theorem siteNumberOp_eq_createSite_comp_annihilSite_ket (p : Nat.Primes) (k : ℕ+) :
    siteNumberOp p ⟨ket k, ket_mem_siteNumberDomain p k⟩ =
      createSite p ⟨annihilSite p ⟨ket k, ket_mem_siteDomain p k⟩,
        annihilSite_ket_mem_siteDomain p p k⟩ := by
  rw [siteNumberOp_ket]; ext j
  rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ket_apply]
  erw [createSite_apply, annihilSite_apply]
  by_cases hj : j = k
  · subst hj
    by_cases hp : (p : ℕ+) ∣ j
    · have hm_eq : PNat.divExact j p * (p : ℕ+) = j := (mul_comm _ _).trans (PNat.mul_div_exact hp)
      generalize PNat.divExact j p = m at hm_eq ⊢; subst j
      have hk : ((⟨ket (m * (p : ℕ+)), ket_mem_siteDomain p (m * (p : ℕ+))⟩ : siteDomain p) :
          BosonFock) (m * (p : ℕ+)) = 1 := by simp [ket_apply]
      rw [dite_eq_left hp, hk, ite_eq_left rfl, mul_one, primeExp_mul, primeExp_prime,
        ite_eq_left rfl, mul_self_sqrt_sec _ (Nat.cast_nonneg _)]; push_cast; ring
    · rw [dite_eq_right hp, ite_eq_left rfl, mul_one, primeExp_eq_zero_of_not_dvd hp, Nat.cast_zero]
  · rw [ite_eq_right hj, mul_zero]
    split_ifs with hp
    · have hne : PNat.divExact j p * (p : ℕ+) ≠ k := fun heq ↦
        hj ((PNat.mul_div_exact hp).symm.trans (by rw [← heq, mul_comm]))
      rw [ket_apply, ite_eq_right hne, mul_zero, mul_zero]
    · rfl

/-- Self-adjointness of the site number operator $\hat{N}_p$. -/
theorem isSelfAdjoint_siteNumberOp (p : Nat.Primes) : IsSelfAdjoint (siteNumberOp p) :=
  MeasureTheory.isSelfAdjoint_lpDiagonalOp_ofReal (fun k : ℕ+ ↦ (primeExp p k : ℝ))

/-- Domain $D(\hat{N}) = \{v \in \ell^2(\mathbb{N}_+) : \sum_k |v_k|^2 \Omega(k)^2 < \infty\}$
of the total number operator $\hat{N}$. -/
def totalNumberDomain : Submodule ℂ BosonFock :=
  MeasureTheory.lpDiagonalOpDomain (fun k : ℕ+ ↦ (primeOmega k : ℂ))

/-- Unbounded total number operator $\hat{N} = \sum_p \hat{N}_p$ acting by
$\hat{N} |k\rangle = \Omega(k) |k\rangle$. -/
noncomputable def totalNumberOp : BosonFock →ₗ.[ℂ] BosonFock :=
  MeasureTheory.lpDiagonalOp (fun k : ℕ+ ↦ (primeOmega k : ℂ))

@[simp]
theorem totalNumberOp_domain : totalNumberOp.domain = totalNumberDomain := rfl

@[simp]
theorem mem_totalNumberDomain_iff (v : BosonFock) :
    v ∈ totalNumberDomain ↔ Summable (fun k : ℕ+ ↦ ‖v k‖ ^ 2 * (primeOmega k : ℝ) ^ 2) := by
  rw [totalNumberDomain, MeasureTheory.mem_lpDiagonalOpDomain_iff_summable]
  exact summable_congr fun k ↦ by rw [Complex.norm_natCast, mul_comm]

/-- Every basis ket `ket k` belongs to `totalNumberDomain`. -/
theorem ket_mem_totalNumberDomain (k : ℕ+) : ket k ∈ totalNumberDomain :=
  MeasureTheory.lpDiagonalOp_single_mem _ k 1

/-- Eigenvalue action $\hat{N} |k\rangle = \Omega(k) |k\rangle$. -/
theorem totalNumberOp_ket (k : ℕ+) :
    totalNumberOp ⟨ket k, ket_mem_totalNumberDomain k⟩ = (primeOmega k : ℂ) • ket k :=
  MeasureTheory.lpDiagonalOp_single _ k 1

/-- Self-adjointness of the total number operator $\hat{N}$. -/
theorem isSelfAdjoint_totalNumberOp : IsSelfAdjoint totalNumberOp :=
  MeasureTheory.isSelfAdjoint_lpDiagonalOp_ofReal (fun k : ℕ+ ↦ (primeOmega k : ℝ))

/-- `totalNumberDomain` is norm-dense in `BosonFock`. -/
theorem dense_totalNumberDomain : Dense (totalNumberDomain : Set BosonFock) :=
  MeasureTheory.lpDiagonalOp_denseDomain _

/-- Square-root number operator domain
$D(\hat{N}^{1/2}) = \{v \in \ell^2(\mathbb{N}_+) : \sum_k |v_k|^2 \Omega(k) < \infty\}$. -/
def numberSqrtDomain : Submodule ℂ BosonFock :=
  MeasureTheory.lpDiagonalOpDomain (fun k : ℕ+ ↦ ((Real.sqrt (primeOmega k : ℝ) : ℝ) : ℂ))

@[simp]
theorem mem_numberSqrtDomain_iff (v : BosonFock) :
    v ∈ numberSqrtDomain ↔ Summable (fun k : ℕ+ ↦ ‖v k‖ ^ 2 * (primeOmega k : ℝ)) := by
  rw [numberSqrtDomain, MeasureTheory.mem_lpDiagonalOpDomain_iff_summable]
  refine summable_congr fun k ↦ ?_
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _),
    mul_comm]

/-- `numberSqrtDomain` is norm-dense in `BosonFock`. -/
theorem dense_numberSqrtDomain : Dense (numberSqrtDomain : Set BosonFock) :=
  MeasureTheory.lpDiagonalOp_denseDomain _

/-- Domain inclusion $D(\hat{N}) \subseteq D(\hat{N}^{1/2})$. -/
theorem totalNumberDomain_le_numberSqrtDomain : totalNumberDomain ≤ numberSqrtDomain := by
  intro v hv; rw [mem_totalNumberDomain_iff] at hv; rw [mem_numberSqrtDomain_iff]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hv
  exact mul_le_mul_of_nonneg_left
    (by exact_mod_cast Nat.le_self_pow (by norm_num) (primeOmega k)) (sq_nonneg _)

/-- Domain inclusion $D(\hat{N}^{1/2}) \subseteq D(\hat{a}_p)$ for every prime $p$. -/
theorem numberSqrtDomain_le_siteDomain (p : Nat.Primes) : numberSqrtDomain ≤ siteDomain p := by
  intro v hv; rw [mem_numberSqrtDomain_iff] at hv; rw [mem_siteDomain_iff]
  exact Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun k ↦ mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (primeExp_le_primeOmega p k)) (sq_nonneg _))
    hv

/-- Domain inclusion $D(\hat{N}) \subseteq D(\hat{a}_p)$ for every prime $p$. -/
theorem totalNumberDomain_le_siteDomain (p : Nat.Primes) : totalNumberDomain ≤ siteDomain p :=
  totalNumberDomain_le_numberSqrtDomain.trans (numberSqrtDomain_le_siteDomain p)

/-- If $v \in D(\hat{N})$, then $\hat{a}_q v \in D(\hat{a}_p)$ for all primes $p, q$. -/
theorem annihilSite_mem_siteDomain_of_mem_totalNumberDomain (p q : Nat.Primes) {v : BosonFock}
    (hv : v ∈ totalNumberDomain) :
    annihilSite q ⟨v, totalNumberDomain_le_siteDomain q hv⟩ ∈ siteDomain p := by
  rw [mem_siteDomain_iff]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
    (((mem_totalNumberDomain_iff v).mp hv).comp_injective (mul_left_injective (q : ℕ+)))
  erw [annihilSite_apply]
  rw [norm_mul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
  have h1 : primeExp q k + 1 ≤ primeOmega (k * (q : ℕ+)) := by
    rw [primeOmega_mul, primeOmega_prime]; exact Nat.add_le_add_right (primeExp_le_primeOmega q k) 1
  have h2 : primeExp p k ≤ primeOmega (k * (q : ℕ+)) := by
    rw [primeOmega_mul, primeOmega_prime]
    exact (primeExp_le_primeOmega p k).trans (Nat.le_add_right _ 1)
  have hprod : ((primeExp q k + 1 : ℕ) : ℝ) * (primeExp p k : ℝ) ≤
      (primeOmega (k * (q : ℕ+)) : ℝ) ^ 2 := by
    exact_mod_cast (Nat.mul_le_mul h1 h2).trans_eq (sq (primeOmega (k * (q : ℕ+)))).symm
  calc
    ((primeExp q k + 1 : ℕ) : ℝ) * ‖v (k * (q : ℕ+))‖ ^ 2 * (primeExp p k : ℝ)
      = ‖v (k * (q : ℕ+))‖ ^ 2 * (((primeExp q k + 1 : ℕ) : ℝ) * (primeExp p k : ℝ)) := by ring
    _ ≤ ‖v (k * (q : ℕ+))‖ ^ 2 * (primeOmega (k * (q : ℕ+)) : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hprod (sq_nonneg _)

/-- If $v \in D(\hat{N})$, then $\hat{a}_q^\dagger v \in D(\hat{a}_p)$ for all primes $p, q$. -/
theorem createSite_mem_siteDomain_of_mem_totalNumberDomain (p q : Nat.Primes) {v : BosonFock}
    (hv : v ∈ totalNumberDomain) :
    createSite q ⟨v, totalNumberDomain_le_siteDomain q hv⟩ ∈ siteDomain p := by
  rw [mem_siteDomain_iff,
    summable_mul_right_iff_sec _ (q : ℕ+) (fun m hm ↦ by simp [hm])]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
    ((((mem_totalNumberDomain_iff v).mp hv).mul_left 4).add (summable_lp_norm_sq v))
  erw [createSite_apply]
  rw [dite_eq_left (dvd_mul_left (q : ℕ+) k), divExact_mul_right_sec, norm_mul,
    mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (Nat.cast_nonneg _), primeExp_mul, primeExp_prime, ite_eq_left rfl]
  have h1 : primeExp q k + 1 ≤ primeOmega k + 1 :=
    Nat.add_le_add_right (primeExp_le_primeOmega q k) 1
  have h2 : primeExp p (k * (q : ℕ+)) ≤ primeOmega k + 1 := by
    have hle := primeExp_le_primeOmega p (k * (q : ℕ+))
    rwa [primeOmega_mul, primeOmega_prime] at hle
  have hprod : ((primeExp q k + 1 : ℕ) : ℝ) * (primeExp p (k * (q : ℕ+)) : ℝ) ≤
      4 * (primeOmega k : ℝ) ^ 2 + 1 := by
    have hreal : ((primeExp q k + 1 : ℕ) : ℝ) * (primeExp p (k * (q : ℕ+)) : ℝ) ≤
        ((primeOmega k : ℝ) + 1) ^ 2 := by
      exact_mod_cast (Nat.mul_le_mul h1 h2).trans_eq (sq (primeOmega k + 1)).symm
    rcases Nat.eq_zero_or_pos (primeOmega k) with h0 | hpos
    · simp [h0] at hreal ⊢; linarith
    · have hge : (1 : ℝ) ≤ primeOmega k := Nat.one_le_cast.mpr hpos; nlinarith
  calc
    ((primeExp q k + 1 : ℕ) : ℝ) * ‖v k‖ ^ 2 * (primeExp p (k * (q : ℕ+)) : ℝ)
      = ‖v k‖ ^ 2 * (((primeExp q k + 1 : ℕ) : ℝ) * (primeExp p (k * (q : ℕ+)) : ℝ)) := by ring
    _ ≤ ‖v k‖ ^ 2 * (4 * (primeOmega k : ℝ) ^ 2 + 1) :=
      mul_le_mul_of_nonneg_left hprod (sq_nonneg _)
    _ = 4 * (‖v k‖ ^ 2 * (primeOmega k : ℝ) ^ 2) + ‖v k‖ ^ 2 := by ring

/-- Bosonic CCR $[\hat{a}_p, \hat{a}_q^\dagger] v = \delta_{p,q} v$ for every
$v \in D(\hat{N})$. -/
theorem annihilSite_createSite_sub_of_mem_totalNumberDomain (p q : Nat.Primes) {v : BosonFock}
    (hv : v ∈ totalNumberDomain) :
    annihilSite p ⟨createSite q ⟨v, totalNumberDomain_le_siteDomain q hv⟩,
        createSite_mem_siteDomain_of_mem_totalNumberDomain p q hv⟩ -
      createSite q ⟨annihilSite p ⟨v, totalNumberDomain_le_siteDomain p hv⟩,
        annihilSite_mem_siteDomain_of_mem_totalNumberDomain q p hv⟩ =
      if p = q then v else 0 :=
  annihilSite_createSite_sub_coord p q v _ _ (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Commutativity $[\hat{a}_p, \hat{a}_q] v = 0$ on $D(\hat{N})$. -/
theorem annihilSite_comm_of_mem_totalNumberDomain (p q : Nat.Primes) {v : BosonFock}
    (hv : v ∈ totalNumberDomain) :
    annihilSite p ⟨annihilSite q ⟨v, totalNumberDomain_le_siteDomain q hv⟩,
        annihilSite_mem_siteDomain_of_mem_totalNumberDomain p q hv⟩ =
      annihilSite q ⟨annihilSite p ⟨v, totalNumberDomain_le_siteDomain p hv⟩,
        annihilSite_mem_siteDomain_of_mem_totalNumberDomain q p hv⟩ := by
  ext j
  erw [annihilSite_apply, annihilSite_apply, annihilSite_apply, annihilSite_apply]
  simp only [mul_comm (p : ℕ+) (q : ℕ+), mul_assoc]
  by_cases hpq : p = q
  · subst hpq; rfl
  · rw [primeExp_mul, primeExp_mul, primeExp_prime, primeExp_prime, ite_eq_right hpq,
      ite_eq_right (Ne.symm hpq)]; ring

/-- Commutativity $[\hat{a}_p^\dagger, \hat{a}_q^\dagger] v = 0$ on $D(\hat{N})$. -/
theorem createSite_comm_of_mem_totalNumberDomain (p q : Nat.Primes) {v : BosonFock}
    (hv : v ∈ totalNumberDomain) :
    createSite p ⟨createSite q ⟨v, totalNumberDomain_le_siteDomain q hv⟩,
        createSite_mem_siteDomain_of_mem_totalNumberDomain p q hv⟩ =
      createSite q ⟨createSite p ⟨v, totalNumberDomain_le_siteDomain p hv⟩,
        createSite_mem_siteDomain_of_mem_totalNumberDomain q p hv⟩ :=
  createSite_comm_coord p q v _ _ (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- The $n$-particle subspace $\mathbb{H}^{\odot n} = \overline{\mathrm{span}}\{|k\rangle :
\Omega(k) = n\}$ inside `BosonFock`. -/
def particleSector (n : ℕ) : Submodule ℂ BosonFock where
  carrier := { v : BosonFock | ∀ k : ℕ+, primeOmega k ≠ n → v k = 0 }
  zero_mem' := fun _ _ ↦ rfl
  add_mem' {u v} hu hv k hk := by rw [lp.coeFn_add, Pi.add_apply, hu k hk, hv k hk, add_zero]
  smul_mem' c {v} hv k hk := by rw [lp.coeFn_smul, Pi.smul_apply, hv k hk, smul_zero]

@[simp]
theorem mem_particleSector_iff (n : ℕ) (v : BosonFock) :
    v ∈ particleSector n ↔ ∀ k : ℕ+, primeOmega k ≠ n → v k = 0 := Iff.rfl

theorem ket_mem_particleSector_iff (k : ℕ+) (n : ℕ) :
    ket k ∈ particleSector n ↔ primeOmega k = n := by
  rw [mem_particleSector_iff]
  refine ⟨fun h ↦ by_contra fun hne ↦ ?_, fun h j hj ↦ ?_⟩
  · have hk := h k hne; rw [ket_apply, ite_eq_left rfl] at hk; exact one_ne_zero hk
  · rw [ket_apply]; split_ifs with hjk
    · subst hjk; exact False.elim (hj h)
    · rfl

/-- Closedness of the $n$-particle sector `particleSector n`. -/
theorem isClosed_particleSector (n : ℕ) : IsClosed (particleSector n : Set BosonFock) := by
  have heq : (particleSector n : Set BosonFock) =
      ⋂ k : ℕ+, ⋂ (_ : primeOmega k ≠ n), { v : BosonFock | v k = 0 } := by ext v; simp
  rw [heq]
  exact isClosed_iInter fun k ↦ isClosed_iInter fun _ ↦
    isClosed_singleton.preimage (lp.evalCLM ℂ (fun _ : ℕ+ ↦ ℂ) 2 k).continuous

instance instCompleteSpaceParticleSector (n : ℕ) : CompleteSpace (particleSector n) :=
  (isClosed_particleSector n).completeSpace_coe

/-- Unitary equivalence $\mathbb{H}^{\odot 0} \simeq_{\ell i} \mathbb{C}$ identifying the
zero-particle sector with $\mathbb{C}$ via the vacuum $|1\rangle$. -/
noncomputable def particleSector_zero_equiv : particleSector 0 ≃ₗᵢ[ℂ] ℂ where
  toFun v := (v : BosonFock) 1
  invFun c :=
    ⟨c • ket 1, (particleSector 0).smul_mem c ((ket_mem_particleSector_iff 1 0).mpr primeOmega_one)⟩
  map_add' u v := by rw [Submodule.coe_add, lp.coeFn_add, Pi.add_apply]
  map_smul' c v := by
    rw [Submodule.coe_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      RingHom.id_apply]
  left_inv v := by
    refine Subtype.ext (lp.ext (funext fun k ↦ ?_))
    change ((v : BosonFock) 1 • ket 1) k = (v : BosonFock) k
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ket_apply]
    by_cases hk : k = 1
    · rw [hk, ite_eq_left rfl, mul_one]
    · have hv0 : (v : BosonFock) k = 0 :=
        (mem_particleSector_iff 0 (v : BosonFock)).mp v.2 k (mt (primeOmega_eq_zero_iff k).mp hk)
      rw [ite_eq_right hk, hv0, mul_zero]
  right_inv c := by
    change (c • ket 1) 1 = c
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ket_apply, ite_eq_left rfl, mul_one]
  norm_map' v := by
    have hv : (v : BosonFock) = (v : BosonFock) 1 • ket 1 := by
      ext k; rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ket_apply]
      by_cases hk : k = 1
      · rw [hk, ite_eq_left rfl, mul_one]
      · have hv0 : (v : BosonFock) k = 0 :=
          (mem_particleSector_iff 0 (v : BosonFock)).mp v.2 k (mt (primeOmega_eq_zero_iff k).mp hk)
        rw [ite_eq_right hk, hv0, mul_zero]
    change ‖(v : BosonFock) 1‖ = ‖(v : BosonFock)‖
    conv_rhs => rw [hv, norm_smul, norm_ket, mul_one]

/-- Orthogonal projection $\Pi_n : \ell^2(\mathbb{N}_+) \to_L \ell^2(\mathbb{N}_+)$ onto the
$n$-particle sector $\mathbb{H}^{\odot n}$. -/
noncomputable def sectorProj (n : ℕ) : BosonFock →L[ℂ] BosonFock :=
  (particleSector n).starProjection

@[simp]
theorem sectorProj_apply (n : ℕ) (v : BosonFock) (k : ℕ+) :
    sectorProj n v k = if primeOmega k = n then v k else 0 := by
  let w : BosonFock :=
    ⟨fun k : ℕ+ ↦ if primeOmega k = n then v k else 0,
      memℓp_gen (by
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
          (summable_lp_norm_sq v).of_nonneg_of_le (fun _ ↦ sq_nonneg _)
            fun k ↦ by split_ifs <;> simp)⟩
  have hw_mem : w ∈ particleSector n := fun k hk ↦ ite_eq_right hk
  have hvw_orth : v - w ∈ (particleSector n)ᗮ := by
    rw [Submodule.mem_orthogonal']
    intro u hu; rw [lp.inner_eq_tsum]
    rw [tsum_congr fun k ↦ ?_, tsum_zero]
    rw [lp.coeFn_sub, Pi.sub_apply, RCLike.inner_apply]
    by_cases hkn : primeOmega k = n
    · have hwk : w k = v k := ite_eq_left hkn; simp [hwk]
    · simp [((mem_particleSector_iff n u).mp hu) k hkn]
  have hproj : (particleSector n).starProjection v = w :=
    Submodule.eq_starProjection_of_mem_orthogonal hw_mem hvw_orth
  rw [sectorProj, hproj]

private theorem norm_sq_sectorProj (n : ℕ) (v : BosonFock) :
    ‖sectorProj n v‖ ^ 2 = ∑' k : ℕ+, if primeOmega k = n then ‖v k‖ ^ 2 else 0 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (sectorProj n v)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h; rw [h]
  refine tsum_congr fun k ↦ ?_; rw [sectorProj_apply]; split_ifs <;> simp

private theorem summable_mul_primeOmega_weight_iff (v : BosonFock) (w : ℕ → ℝ)
    (hw : ∀ n : ℕ, 0 ≤ w n) :
    Summable (fun k : ℕ+ ↦ ‖v k‖ ^ 2 * w (primeOmega k)) ↔
      Summable (fun n : ℕ ↦ w n * ‖sectorProj n v‖ ^ 2) := by
  have hpart := summable_partition (f := fun k : ℕ+ ↦ ‖v k‖ ^ 2 * w (primeOmega k))
    (fun k ↦ mul_nonneg (sq_nonneg _) (hw _))
    (s := fun n : ℕ ↦ { k : ℕ+ | primeOmega k = n })
    (fun k ↦ ⟨primeOmega k, rfl, fun m hm ↦ hm.symm⟩)
  have hfib : ∀ n : ℕ,
      (Summable (fun k : { k : ℕ+ | primeOmega k = n } ↦ ‖v k‖ ^ 2 * w (primeOmega k)) ↔
        Summable (fun k : ℕ+ ↦ if primeOmega k = n then ‖v k‖ ^ 2 * w (primeOmega k) else 0)) ∧
      (∑' k : { k : ℕ+ | primeOmega k = n }, ‖v k‖ ^ 2 * w (primeOmega k) =
        ∑' k : ℕ+, if primeOmega k = n then ‖v k‖ ^ 2 * w (primeOmega k) else 0) := fun n ↦ by
    have hinj : Function.Injective (Subtype.val : { k : ℕ+ | primeOmega k = n } → ℕ+) :=
      Subtype.coe_injective
    have hsupp : ∀ k ∉ Set.range (Subtype.val : { k : ℕ+ | primeOmega k = n } → ℕ+),
        (if primeOmega k = n then ‖v k‖ ^ 2 * w (primeOmega k) else 0) = 0 :=
      fun k hk ↦ ite_eq_right fun hkn ↦ hk ⟨⟨k, hkn⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [← hinj.summable_iff hsupp]
      exact summable_congr fun k ↦ (ite_eq_left k.2).symm
    · rw [← hinj.tsum_eq (fun k hkf ↦ by_contra fun hk ↦ hkf (hsupp k hk))]
      exact tsum_congr fun k ↦ (ite_eq_left k.2).symm
  have hfib_sum : ∀ n : ℕ,
      Summable (fun k : ℕ+ ↦ if primeOmega k = n then ‖v k‖ ^ 2 * w (primeOmega k) else 0) :=
    fun n ↦ Summable.of_nonneg_of_le
      (fun k ↦ by by_cases hk : primeOmega k = n <;> simp [hk, mul_nonneg (sq_nonneg _) (hw n)])
      (fun k ↦ by
        split_ifs with hk
        · rw [hk]
        · exact mul_nonneg (sq_nonneg _) (hw n))
      ((summable_lp_norm_sq v).mul_right (w n))
  rw [hpart]
  constructor
  · rintro ⟨_, h2⟩
    refine (h2.congr fun n ↦ (hfib n).2).congr fun n ↦ ?_
    rw [norm_sq_sectorProj, ← tsum_mul_left]
    exact tsum_congr fun k ↦ by split_ifs with hk <;> simp [hk, mul_comm]
  · intro h
    refine ⟨fun n ↦ (hfib n).1.mpr (hfib_sum n), (h.congr fun n ↦ ?_).congr fun n ↦
      (hfib n).2.symm⟩
    rw [norm_sq_sectorProj, ← tsum_mul_left]
    exact tsum_congr fun k ↦ by split_ifs with hk <;> simp [hk, mul_comm]

/-- Sector characterization of $D(\hat{N})$:
$v \in D(\hat{N}) \iff \sum_{n=0}^\infty n^2 \|\Pi_n v\|^2 < \infty$. -/
theorem mem_totalNumberDomain_iff_summable_sectorProj (v : BosonFock) :
    v ∈ totalNumberDomain ↔ Summable (fun n : ℕ ↦ (n : ℝ) ^ 2 * ‖sectorProj n v‖ ^ 2) := by
  rw [mem_totalNumberDomain_iff]
  exact summable_mul_primeOmega_weight_iff v (fun n ↦ (n : ℝ) ^ 2) (fun _ ↦ sq_nonneg _)

/-- Sector characterization of $D(\hat{N}^{1/2})$:
$v \in D(\hat{N}^{1/2}) \iff \sum_{n=0}^\infty n \|\Pi_n v\|^2 < \infty$. -/
theorem mem_numberSqrtDomain_iff_summable_sectorProj (v : BosonFock) :
    v ∈ numberSqrtDomain ↔ Summable (fun n : ℕ ↦ (n : ℝ) * ‖sectorProj n v‖ ^ 2) := by
  rw [mem_numberSqrtDomain_iff]
  exact summable_mul_primeOmega_weight_iff v (fun n ↦ (n : ℝ)) (fun _ ↦ Nat.cast_nonneg _)

/-- Pairwise orthogonality of the $n$-particle sectors `particleSector n`. -/
theorem orthogonalFamily_particleSector :
    OrthogonalFamily ℂ (fun n : ℕ ↦ particleSector n)
      (fun n : ℕ ↦ (particleSector n).subtypeₗᵢ) := by
  intro m n hmn u w
  change ⟪(u : BosonFock), (w : BosonFock)⟫_ℂ = 0
  rw [lp.inner_eq_tsum, tsum_congr fun k ↦ ?_, tsum_zero]
  rw [RCLike.inner_apply]
  by_cases hkm : primeOmega k = m
  · simp [((mem_particleSector_iff n w).mp w.2) k (fun hkn ↦ hmn (hkm.symm.trans hkn))]
  · simp [((mem_particleSector_iff m u).mp u.2) k hkm]

/-- Density of the algebraic direct sum of all $n$-particle sectors in `BosonFock`. -/
theorem top_le_topologicalClosure_iSup_particleSector :
    ⊤ ≤ (⨆ n : ℕ, particleSector n).topologicalClosure := fun v _ ↦
  mem_closure_of_tendsto (hasSum_ket_repr v) (Eventually.of_forall fun _ ↦
    Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ (v k)
      (Submodule.mem_iSup_of_mem (primeOmega k)
        ((ket_mem_particleSector_iff k (primeOmega k)).mpr rfl)))

/-- Unitary direct-sum decomposition $\ell^2(\mathbb{N}_+) \simeq_{\ell i}
\bigoplus_{n=0}^\infty \mathbb{H}^{\odot n}$ into $n$-particle sectors. -/
noncomputable def bosonFockSectorEquiv :
    BosonFock ≃ₗᵢ[ℂ] lp (fun n : ℕ ↦ particleSector n) 2 :=
  (IsHilbertSum.mkInternal (fun n : ℕ ↦ particleSector n)
    orthogonalFamily_particleSector
    top_le_topologicalClosure_iSup_particleSector).linearIsometryEquiv

@[simp]
theorem bosonFockSectorEquiv_apply (v : BosonFock) (n : ℕ) :
    (bosonFockSectorEquiv v n : BosonFock) = sectorProj n v := by
  let hsum := IsHilbertSum.mkInternal (fun n : ℕ ↦ particleSector n)
    orthogonalFamily_particleSector top_le_topologicalClosure_iSup_particleSector
  have hv0 := hsum.hasSum_linearIsometryEquiv_symm (bosonFockSectorEquiv v)
  rw [show hsum.linearIsometryEquiv.symm (bosonFockSectorEquiv v) = v from
    hsum.linearIsometryEquiv.symm_apply_apply v] at hv0
  have hv : HasSum (fun m : ℕ ↦ (bosonFockSectorEquiv v m : BosonFock)) v :=
    hv0.congr_fun fun m ↦ rfl
  have hproj := hv.mapL (sectorProj n)
  have hterm : ∀ m : ℕ, sectorProj n (bosonFockSectorEquiv v m : BosonFock) =
      if m = n then (bosonFockSectorEquiv v n : BosonFock) else 0 := fun m ↦ by
    by_cases hm : m = n
    · subst hm; ext k; rw [sectorProj_apply, ite_eq_left rfl]
      split_ifs with hkn
      · rfl
      · exact ((mem_particleSector_iff m _).mp (bosonFockSectorEquiv v m).2 k hkn).symm
    · rw [ite_eq_right hm]; ext k; rw [sectorProj_apply, lp.coeFn_zero, Pi.zero_apply]
      split_ifs with hkn
      · exact (mem_particleSector_iff m _).mp (bosonFockSectorEquiv v m).2 k
          (fun hkm ↦ hm (hkm.symm.trans hkn))
      · rfl
  simp_rw [hterm] at hproj
  exact (hproj.unique (hasSum_ite_eq n (bosonFockSectorEquiv v n : BosonFock))).symm

end Papers.arxiv_2412_05991

end
