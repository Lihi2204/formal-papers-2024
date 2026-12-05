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
public import Papers.arxiv_2412_05991.FockArithmetic

import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Site Annihilation and Creation Operators on `BosonFock`

Unbounded site annihilation and creation operators `annihilSite` and `createSite` indexed by
primes $p \in \mathrm{Primes}$ (`arXiv:2412.05991v1`, Section 2.1):

* Maximal domain `siteDomain` and its norm density `dense_siteDomain`.
* Explicit basis actions `annihilSite_ket` and `createSite_ket`, norm-squared identities
  `norm_sq_annihilSite` and `norm_sq_createSite`.
* Exact mutual adjointness `adjoint_annihilSite_eq_createSite` and
  `adjoint_createSite_eq_annihilSite` and closedness `isClosed_annihilSite` and
  `isClosed_createSite`.
* Bosonic canonical commutation relations (CCR) on basis kets:
  `annihilSite_createSite_sub_ket`, `annihilSite_comm_ket`, and `createSite_comm_ket`.

## Source correspondence

Corresponds to `arXiv:2412.05991v1`, Subsection 2.1.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex Filter Finset Submodule
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap NNReal Topology

namespace Papers.arxiv_2412_05991

private theorem norm_add_sq_le_two_mul {E : Type*} [NormedAddCommGroup E] (u v : E) :
    ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have h1 : ‖u + v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2
  have h2 : (‖u‖ + ‖v‖) ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by nlinarith [sq_nonneg (‖u‖ - ‖v‖)]
  exact h1.trans h2

private theorem summable_mul_right_iff_of_support {α : Type*} [AddCommMonoid α]
    [TopologicalSpace α] (f : ℕ+ → α) (n : ℕ+) (hsupp : ∀ m : ℕ+, ¬ n ∣ m → f m = 0) :
    Summable f ↔ Summable (fun k : ℕ+ ↦ f (k * n)) := by
  refine ((mul_left_injective n).summable_iff (f := f) fun m hm ↦ ?_).symm
  exact hsupp m fun ⟨k, hk⟩ ↦ hm (Set.mem_range.mpr ⟨k, (hk.trans (mul_comm n k)).symm⟩)

private theorem tsum_mul_right_eq_tsum_of_support {α : Type*} [AddCommMonoid α]
    [TopologicalSpace α] (f : ℕ+ → α) (n : ℕ+)
    (hsupp : ∀ m : ℕ+, ¬ n ∣ m → f m = 0) :
    ∑' m : ℕ+, f m = ∑' k : ℕ+, f (k * n) := by
  refine ((mul_left_injective n).tsum_eq fun m hmf ↦ ?_).symm
  exact by_contra fun hm ↦ hmf (hsupp m fun ⟨k, hk⟩ ↦ hm ⟨k, (hk.trans (mul_comm n k)).symm⟩)

private theorem divExact_mul_right_pnat (k n : ℕ+) : PNat.divExact (k * n) n = k :=
  mul_left_cancel (a := n) ((PNat.mul_div_exact (dvd_mul_left n k)).trans (mul_comm k n))

private theorem mul_self_sqrt_ofReal_mul (r : ℝ) (hr : 0 ≤ r) (z : ℂ) :
    ((Real.sqrt r : ℝ) : ℂ) * (((Real.sqrt r : ℝ) : ℂ) * z) = (r : ℂ) * z := by
  calc
    ((Real.sqrt r : ℝ) : ℂ) * (((Real.sqrt r : ℝ) : ℂ) * z)
      = ((Real.sqrt r * Real.sqrt r : ℝ) : ℂ) * z := by push_cast; ring
    _ = (r : ℂ) * z := by rw [Real.mul_self_sqrt hr]

private theorem prime_pnat_dvd_mul_right_iff {p q : Nat.Primes} (hpq : p ≠ q) (k : ℕ+) :
    (q : ℕ+) ∣ k * (p : ℕ+) ↔ (q : ℕ+) ∣ k := by
  rw [PNat.dvd_iff, PNat.dvd_iff, PNat.mul_coe, Nat.Primes.coe_pnat_nat,
    Nat.Primes.coe_pnat_nat, q.property.dvd_mul]
  refine ⟨fun h ↦ h.resolve_right fun hqp ↦ hpq ?_, Or.inl⟩
  rcases p.property.eq_one_or_self_of_dvd q hqp with h1 | hEq
  · exact False.elim (q.property.ne_one h1)
  · exact Subtype.ext hEq.symm

private theorem linearPMap_adjoint_eq_of_coord {T S : BosonFock →ₗ.[ℂ] BosonFock}
    (hdense : Dense (T.domain : Set BosonFock)) (hfa : T.IsFormalAdjoint S)
    (h : ∀ w (hw : w ∈ T†.domain), ∃ hw' : w ∈ S.domain, (T† ⟨w, hw⟩ : BosonFock) = S ⟨w, hw'⟩) :
    T† = S :=
  le_antisymm (LinearPMap.le_of_eqLocus_ge fun w hw ↦
    let ⟨hw', heq⟩ := h w hw; ⟨hw, hw', heq⟩) (hfa.le_adjoint hdense)

/-- Domain $D(\hat{a}_p) = D(\hat{a}_p^\dagger) = \{v \in \ell^2(\mathbb{N}_+) :
\sum_k |v_k|^2 a_p(k) < \infty\}$ of the site annihilation and creation operators at prime $p$. -/
def siteDomain (p : Nat.Primes) : Submodule ℂ BosonFock where
  carrier := { v : BosonFock | Summable (fun k : ℕ+ ↦ ‖v k‖ ^ 2 * (primeExp p k : ℝ)) }
  zero_mem' := by rw [Set.mem_ofPred_eq]; simp
  add_mem' {u v} hu hv := by
    rw [Set.mem_ofPred_eq] at hu hv ⊢
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      ((hu.mul_left 2).add (hv.mul_left 2))
    rw [lp.coeFn_add, Pi.add_apply]
    have hle := mul_le_mul_of_nonneg_right (norm_add_sq_le_two_mul (u k) (v k))
      (Nat.cast_nonneg (primeExp p k))
    linarith
  smul_mem' c {v} hv := by
    rw [Set.mem_ofPred_eq] at hv ⊢
    refine (hv.mul_left (‖c‖ ^ 2)).congr fun k ↦ ?_
    rw [lp.coeFn_smul, Pi.smul_apply, norm_smul, mul_pow]; ring

@[simp]
theorem mem_siteDomain_iff (p : Nat.Primes) (v : BosonFock) :
    v ∈ siteDomain p ↔ Summable (fun k : ℕ+ ↦ ‖v k‖ ^ 2 * (primeExp p k : ℝ)) := Iff.rfl

/-- Every basis vector `ket k` belongs to `siteDomain p`. -/
theorem ket_mem_siteDomain (p : Nat.Primes) (k : ℕ+) : ket k ∈ siteDomain p := by
  rw [mem_siteDomain_iff]
  refine summable_of_ne_finset_zero (s := {k}) fun j hj ↦ by
    rw [Finset.mem_singleton] at hj; simp [hj]

/-- `siteDomain p` is norm-dense in `BosonFock`. -/
theorem dense_siteDomain (p : Nat.Primes) : Dense (siteDomain p : Set BosonFock) := fun v ↦
  mem_closure_of_tendsto (hasSum_ket_repr v)
    (Eventually.of_forall fun _ ↦ Submodule.sum_mem _ fun k _ ↦
      (siteDomain p).smul_mem (v k) (ket_mem_siteDomain p k))

/-- Unbounded site annihilation operator $\hat{a}_p$ on `BosonFock` with domain `siteDomain p`. -/
noncomputable def annihilSite (p : Nat.Primes) : BosonFock →ₗ.[ℂ] BosonFock where
  domain := siteDomain p
  toFun :=
    { toFun := fun v ↦
        ⟨fun k : ℕ+ ↦
          ((Real.sqrt ((primeExp p k + 1 : ℕ) : ℝ) : ℝ) : ℂ) * (v : BosonFock) (k * (p : ℕ+)),
          by
            apply memℓp_gen
            simp only [ENNReal.toReal_ofNat, Real.rpow_two]
            have hv := (mem_siteDomain_iff p v).mp v.2
            rw [summable_mul_right_iff_of_support _ (p : ℕ+) (fun m hm ↦ by
              simp [primeExp_eq_zero_of_not_dvd hm])] at hv
            refine hv.congr fun k ↦ ?_
            rw [norm_mul, mul_pow, Complex.norm_real,
              Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _),
              primeExp_mul, primeExp_prime, ite_eq_left rfl]; ring⟩
      map_add' := fun u v ↦ by
        ext k
        change ((Real.sqrt ((primeExp p k + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
            ((u + v : BosonFock) (k * (p : ℕ+))) =
          ((Real.sqrt ((primeExp p k + 1 : ℕ) : ℝ) : ℝ) : ℂ) * (u : BosonFock) (k * (p : ℕ+)) +
          ((Real.sqrt ((primeExp p k + 1 : ℕ) : ℝ) : ℝ) : ℂ) * (v : BosonFock) (k * (p : ℕ+))
        rw [lp.coeFn_add, Pi.add_apply, mul_add]
      map_smul' := fun c v ↦ by
        ext k
        change ((Real.sqrt ((primeExp p k + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
            ((c • v : BosonFock) (k * (p : ℕ+))) =
          c * (((Real.sqrt ((primeExp p k + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
            (v : BosonFock) (k * (p : ℕ+)))
        rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; ring }

@[simp]
theorem annihilSite_domain (p : Nat.Primes) : (annihilSite p).domain = siteDomain p := rfl

@[simp]
theorem annihilSite_apply (p : Nat.Primes) (v : siteDomain p) (k : ℕ+) :
    annihilSite p v k =
      ((Real.sqrt ((primeExp p k + 1 : ℕ) : ℝ) : ℝ) : ℂ) * (v : BosonFock) (k * (p : ℕ+)) :=
  rfl

/-- Unbounded site creation operator $\hat{a}_p^\dagger$ on `BosonFock` with domain `siteDomain p`.
-/
noncomputable def createSite (p : Nat.Primes) : BosonFock →ₗ.[ℂ] BosonFock where
  domain := siteDomain p
  toFun :=
    { toFun := fun v ↦
        ⟨fun k : ℕ+ ↦
          if _ : (p : ℕ+) ∣ k then
            ((Real.sqrt (primeExp p k : ℝ) : ℝ) : ℂ) * (v : BosonFock) (PNat.divExact k p)
          else 0,
          by
            apply memℓp_gen
            simp only [ENNReal.toReal_ofNat, Real.rpow_two]
            rw [summable_mul_right_iff_of_support _ (p : ℕ+) (fun m hm ↦ by simp [hm])]
            refine (((mem_siteDomain_iff p v).mp v.2).add
              (summable_lp_norm_sq (v : BosonFock))).congr fun k ↦ ?_
            rw [dite_eq_left (dvd_mul_left (p : ℕ+) k), divExact_mul_right_pnat, norm_mul,
              mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
              Real.sq_sqrt (Nat.cast_nonneg _), primeExp_mul, primeExp_prime, ite_eq_left rfl]
            push_cast; ring⟩
      map_add' := fun u v ↦ by
        ext k
        change (if _ : (p : ℕ+) ∣ k then
            ((Real.sqrt (primeExp p k : ℝ) : ℝ) : ℂ) * ((u + v : BosonFock) (PNat.divExact k p))
          else 0) =
          (if _ : (p : ℕ+) ∣ k then
            ((Real.sqrt (primeExp p k : ℝ) : ℝ) : ℂ) * (u : BosonFock) (PNat.divExact k p)
          else 0) +
          (if _ : (p : ℕ+) ∣ k then
            ((Real.sqrt (primeExp p k : ℝ) : ℝ) : ℂ) * (v : BosonFock) (PNat.divExact k p)
          else 0)
        split_ifs
        · rw [lp.coeFn_add, Pi.add_apply, mul_add]
        · rw [add_zero]
      map_smul' := fun c v ↦ by
        ext k
        change (if _ : (p : ℕ+) ∣ k then
            ((Real.sqrt (primeExp p k : ℝ) : ℝ) : ℂ) * ((c • v : BosonFock) (PNat.divExact k p))
          else 0) =
          c * (if _ : (p : ℕ+) ∣ k then
            ((Real.sqrt (primeExp p k : ℝ) : ℝ) : ℂ) * (v : BosonFock) (PNat.divExact k p)
          else 0)
        split_ifs
        · rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; ring
        · rw [mul_zero] }

@[simp]
theorem createSite_domain (p : Nat.Primes) : (createSite p).domain = siteDomain p := rfl

@[simp]
theorem createSite_apply (p : Nat.Primes) (v : siteDomain p) (k : ℕ+) :
    createSite p v k =
      if _ : (p : ℕ+) ∣ k then
        ((Real.sqrt (primeExp p k : ℝ) : ℝ) : ℂ) * (v : BosonFock) (PNat.divExact k p)
      else 0 := rfl

/-- Action of $\hat{a}_p$ on a basis ket $|k\rangle$:
$\hat{a}_p |k\rangle = \sqrt{a_p(k)}\, |k/p\rangle$ if $p \mid k$ and $0$ otherwise. -/
theorem annihilSite_ket (p : Nat.Primes) (k : ℕ+) :
    annihilSite p ⟨ket k, ket_mem_siteDomain p k⟩ =
      if _ : (p : ℕ+) ∣ k then
        ((Real.sqrt (primeExp p k : ℝ) : ℝ) : ℂ) • ket (PNat.divExact k p)
      else 0 := by
  let v : siteDomain p := ⟨ket k, ket_mem_siteDomain p k⟩
  change annihilSite p v = _
  ext j; rw [annihilSite_apply, ket_apply]
  by_cases hk : (p : ℕ+) ∣ k
  · rw [dite_eq_left hk, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ket_apply]
    by_cases hj : j = PNat.divExact k p
    · subst hj
      have hk' : PNat.divExact k p * (p : ℕ+) = k := (mul_comm _ _).trans (PNat.mul_div_exact hk)
      generalize PNat.divExact k p = m at hk' ⊢; subst k
      rw [ite_eq_left rfl, ite_eq_left rfl, primeExp_mul, primeExp_prime, ite_eq_left rfl]
    · have hne : j * (p : ℕ+) ≠ k := fun heq ↦ hj (by rw [← heq, divExact_mul_right_pnat j p])
      rw [ite_eq_right hne, ite_eq_right hj, mul_zero, mul_zero]
  · have hne : j * (p : ℕ+) ≠ k := fun heq ↦ hk ⟨j, heq.symm.trans (mul_comm j p)⟩
    rw [dite_eq_right hk, ite_eq_right hne, mul_zero, lp.coeFn_zero, Pi.zero_apply]

/-- Compact action formula $\hat{a}_p |k\rangle = \sqrt{a_p(k)}\, |k/p\rangle$ using totalized
`PNat.divExact` (since $a_p(k) = 0$ when $p \nmid k$). -/
theorem annihilSite_ket_eq (p : Nat.Primes) (k : ℕ+) :
    annihilSite p ⟨ket k, ket_mem_siteDomain p k⟩ =
      ((Real.sqrt (primeExp p k : ℝ) : ℝ) : ℂ) • ket (PNat.divExact k p) := by
  rw [annihilSite_ket]; split_ifs with h
  · rfl
  · simp [primeExp_eq_zero_of_not_dvd h]

/-- Action of $\hat{a}_p^\dagger$ on a basis ket $|k\rangle$:
$\hat{a}_p^\dagger |k\rangle = \sqrt{a_p(k) + 1}\, |kp\rangle$. -/
theorem createSite_ket (p : Nat.Primes) (k : ℕ+) :
    createSite p ⟨ket k, ket_mem_siteDomain p k⟩ =
      ((Real.sqrt ((primeExp p k + 1 : ℕ) : ℝ) : ℝ) : ℂ) • ket (k * (p : ℕ+)) := by
  let v : siteDomain p := ⟨ket k, ket_mem_siteDomain p k⟩
  change createSite p v = _
  ext j
  rw [createSite_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ket_apply]
  by_cases hj : j = k * (p : ℕ+)
  · subst hj
    rw [dite_eq_left (dvd_mul_left (p : ℕ+) k), divExact_mul_right_pnat k p, ket_apply,
      ite_eq_left rfl, ite_eq_left rfl, primeExp_mul, primeExp_prime, ite_eq_left rfl]
  · rw [ket_apply, ite_eq_right hj, mul_zero]
    split_ifs with hp hj'
    · exact False.elim (hj ((PNat.mul_div_exact hp).symm.trans (by rw [hj', mul_comm])))
    · rw [mul_zero]
    · rfl

/-- Exact norm-squared identity $\|\hat{a}_p v\|^2 = \sum_k |v_k|^2 a_p(k)$. -/
theorem norm_sq_annihilSite (p : Nat.Primes) (v : siteDomain p) :
    ‖annihilSite p v‖ ^ 2 = ∑' k : ℕ+, ‖(v : BosonFock) k‖ ^ 2 * (primeExp p k : ℝ) := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (annihilSite p v)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h; rw [h]
  conv_rhs =>
    rw [tsum_mul_right_eq_tsum_of_support _ (p : ℕ+) (fun m hm ↦ by
      simp [primeExp_eq_zero_of_not_dvd hm])]
  refine tsum_congr fun k ↦ ?_
  rw [annihilSite_apply, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _), primeExp_mul,
    primeExp_prime, ite_eq_left rfl]; ring

/-- Exact Pythagorean identity
$\|\hat{a}_p^\dagger v\|^2 = \|\hat{a}_p v\|^2 + \|v\|^2$. -/
theorem norm_sq_createSite (p : Nat.Primes) (v : siteDomain p) :
    ‖createSite p v‖ ^ 2 = ‖annihilSite p v‖ ^ 2 + ‖(v : BosonFock)‖ ^ 2 := by
  have hcr := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (createSite p v)
  have hv := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (v : BosonFock)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hcr hv
  rw [hcr, norm_sq_annihilSite, hv,
    tsum_mul_right_eq_tsum_of_support _ (p : ℕ+) (fun m hm ↦ by simp [hm]),
    ← ((mem_siteDomain_iff p v).mp v.2).tsum_add (summable_lp_norm_sq (v : BosonFock))]
  refine tsum_congr fun k ↦ ?_
  rw [createSite_apply, dite_eq_left (dvd_mul_left (p : ℕ+) k), divExact_mul_right_pnat, norm_mul,
    mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (Nat.cast_nonneg _), primeExp_mul, primeExp_prime, ite_eq_left rfl]
  push_cast; ring

/-- Formal adjointness $\langle \hat{a}_p v, w\rangle = \langle v, \hat{a}_p^\dagger w\rangle$ on
`siteDomain p`. -/
theorem inner_annihilSite_eq_inner_createSite (p : Nat.Primes) (v w : siteDomain p) :
    ⟪annihilSite p v, (w : BosonFock)⟫_ℂ = ⟪(v : BosonFock), createSite p w⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  conv_rhs => rw [tsum_mul_right_eq_tsum_of_support _ (p : ℕ+) (fun m hm ↦ by simp [hm])]
  refine tsum_congr fun k ↦ ?_
  rw [annihilSite_apply, createSite_apply, dite_eq_left (dvd_mul_left (p : ℕ+) k),
    divExact_mul_right_pnat, RCLike.inner_apply, RCLike.inner_apply, map_mul, starRingEnd_apply,
    Complex.star_def, Complex.conj_ofReal, primeExp_mul, primeExp_prime, ite_eq_left rfl]; ring

/-- Exact adjoint identity $(\hat{a}_p)^\dagger = \hat{a}_p^\dagger$. -/
theorem adjoint_annihilSite_eq_createSite (p : Nat.Primes) :
    (annihilSite p)† = createSite p := by
  refine linearPMap_adjoint_eq_of_coord (dense_siteDomain p)
    (fun v w ↦ inner_annihilSite_eq_inner_createSite p v w) fun w hw ↦ ?_
  set u : BosonFock := (annihilSite p)† ⟨w, hw⟩
  have hmul : ∀ k : ℕ+, u (k * (p : ℕ+)) =
      ((Real.sqrt ((primeExp p k + 1 : ℕ) : ℝ) : ℝ) : ℂ) * w k := fun k ↦ by
    have hp := LinearPMap.adjoint_isFormalAdjoint (dense_siteDomain p) ⟨w, hw⟩
      ⟨ket (k * (p : ℕ+)), ket_mem_siteDomain p (k * (p : ℕ+))⟩
    rw [annihilSite_ket, dite_eq_left (dvd_mul_left (p : ℕ+) k), divExact_mul_right_pnat,
      inner_smul_right, inner_ket_right, inner_ket_right, primeExp_mul, primeExp_prime,
      ite_eq_left rfl] at hp
    simpa [u] using congrArg star hp
  have hw_dom : w ∈ (createSite p).domain := by
    rw [createSite_domain, mem_siteDomain_iff]
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      ((summable_lp_norm_sq u).comp_injective (mul_left_injective (p : ℕ+)))
    change ‖w k‖ ^ 2 * (primeExp p k : ℝ) ≤ ‖u (k * (p : ℕ+))‖ ^ 2
    rw [hmul k, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (Nat.cast_nonneg _)]
    have hle : (primeExp p k : ℝ) ≤ ((primeExp p k + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact (mul_le_mul_of_nonneg_left hle (sq_nonneg ‖w k‖)).trans_eq (mul_comm _ _)
  let w' : siteDomain p := ⟨w, hw_dom⟩
  refine ⟨hw_dom, lp.ext (funext fun m ↦ ?_)⟩
  change u m = createSite p w' m
  rw [createSite_apply]
  split_ifs with hm
  · have hm_eq : PNat.divExact m p * (p : ℕ+) = m := (mul_comm _ _).trans (PNat.mul_div_exact hm)
    generalize PNat.divExact m p = k at hm_eq ⊢; subst m
    rw [hmul k, primeExp_mul, primeExp_prime, ite_eq_left rfl]
  · have hp := LinearPMap.adjoint_isFormalAdjoint (dense_siteDomain p) ⟨w, hw⟩
      ⟨ket m, ket_mem_siteDomain p m⟩
    rw [annihilSite_ket, dite_eq_right hm, inner_zero_right, inner_ket_right] at hp
    exact star_eq_zero.mp hp

/-- Exact adjoint identity $(\hat{a}_p^\dagger)^\dagger = \hat{a}_p$. -/
theorem adjoint_createSite_eq_annihilSite (p : Nat.Primes) :
    (createSite p)† = annihilSite p := by
  refine linearPMap_adjoint_eq_of_coord (dense_siteDomain p) (fun v w ↦ by
      rw [← inner_conj_symm (createSite p v), ← inner_annihilSite_eq_inner_createSite p w v,
        inner_conj_symm])
    fun v hv ↦ ?_
  set u : BosonFock := (createSite p)† ⟨v, hv⟩
  have hcoord : ∀ k : ℕ+, u k =
      ((Real.sqrt ((primeExp p k + 1 : ℕ) : ℝ) : ℝ) : ℂ) * v (k * (p : ℕ+)) := fun k ↦ by
    have hp := LinearPMap.adjoint_isFormalAdjoint (dense_siteDomain p) ⟨v, hv⟩
      ⟨ket k, ket_mem_siteDomain p k⟩
    rw [createSite_ket, inner_smul_right, inner_ket_right, inner_ket_right] at hp
    simpa [u] using congrArg star hp
  have hv_dom : v ∈ (annihilSite p).domain := by
    rw [annihilSite_domain, mem_siteDomain_iff,
      summable_mul_right_iff_of_support _ (p : ℕ+) (fun m hm ↦ by
        simp [primeExp_eq_zero_of_not_dvd hm])]
    refine (summable_lp_norm_sq u).congr fun k ↦ ?_
    rw [hcoord k, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (Nat.cast_nonneg _), primeExp_mul, primeExp_prime, ite_eq_left rfl]; ring
  exact ⟨hv_dom, lp.ext (funext fun k ↦ hcoord k)⟩

/-- Closedness of the site annihilation operator $\hat{a}_p$. -/
theorem isClosed_annihilSite (p : Nat.Primes) : (annihilSite p).IsClosed := by
  rw [← adjoint_createSite_eq_annihilSite p]
  exact LinearPMap.adjoint_isClosed (dense_siteDomain p)

/-- Closedness of the site creation operator $\hat{a}_p^\dagger$. -/
theorem isClosed_createSite (p : Nat.Primes) : (createSite p).IsClosed := by
  rw [← adjoint_annihilSite_eq_createSite p]
  exact LinearPMap.adjoint_isClosed (dense_siteDomain p)

/-- Range of $\hat{a}_q$ on `ket k` lies in `siteDomain p`. -/
theorem annihilSite_ket_mem_siteDomain (p q : Nat.Primes) (k : ℕ+) :
    annihilSite q ⟨ket k, ket_mem_siteDomain q k⟩ ∈ siteDomain p := by
  rw [annihilSite_ket_eq]; exact (siteDomain p).smul_mem _ (ket_mem_siteDomain p _)

/-- Range of $\hat{a}_q^\dagger$ on `ket k` lies in `siteDomain p`. -/
theorem createSite_ket_mem_siteDomain (p q : Nat.Primes) (k : ℕ+) :
    createSite q ⟨ket k, ket_mem_siteDomain q k⟩ ∈ siteDomain p := by
  rw [createSite_ket]; exact (siteDomain p).smul_mem _ (ket_mem_siteDomain p _)

/-- Coordinate-level canonical commutation identity for $[\hat{a}_p, \hat{a}_q^\dagger]$. -/
theorem annihilSite_createSite_sub_coord (p q : Nat.Primes) (v w₁ w₂ : BosonFock)
    (hw₁ : ∀ k : ℕ+, w₁ k =
      ((Real.sqrt ((primeExp p k + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
        (if _ : (q : ℕ+) ∣ k * (p : ℕ+) then
          ((Real.sqrt (primeExp q (k * (p : ℕ+)) : ℝ) : ℝ) : ℂ) *
            v (PNat.divExact (k * (p : ℕ+)) q)
        else 0))
    (hw₂ : ∀ k : ℕ+, w₂ k =
      if _ : (q : ℕ+) ∣ k then
        ((Real.sqrt (primeExp q k : ℝ) : ℝ) : ℂ) *
          (((Real.sqrt ((primeExp p (PNat.divExact k q) + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
            v (PNat.divExact k q * (p : ℕ+)))
      else 0) :
    w₁ - w₂ = if p = q then v else 0 := by
  ext k; rw [lp.coeFn_sub, Pi.sub_apply, hw₁ k, hw₂ k]
  rcases eq_or_ne p q with rfl | hpq
  · rw [ite_eq_left rfl, dite_eq_left (dvd_mul_left (p : ℕ+) k)]
    simp only [divExact_mul_right_pnat, primeExp_mul, primeExp_prime, ite_true]
    rw [mul_self_sqrt_ofReal_mul _ (Nat.cast_nonneg _)]
    split_ifs with hq
    · have hk : PNat.divExact k p * (p : ℕ+) = k := (mul_comm _ _).trans (PNat.mul_div_exact hq)
      generalize PNat.divExact k p = m at hk ⊢; subst k
      simp only [primeExp_mul, primeExp_prime, ite_true]
      rw [mul_self_sqrt_ofReal_mul _ (Nat.cast_nonneg _)]; push_cast; ring
    · simp [primeExp_eq_zero_of_not_dvd hq]
  · rw [ite_eq_right hpq, lp.coeFn_zero, Pi.zero_apply]
    have hdvd := prime_pnat_dvd_mul_right_iff hpq k
    by_cases hqk : (q : ℕ+) ∣ k
    · rw [dite_eq_left (hdvd.mpr hqk), dite_eq_left hqk]
      have hk : PNat.divExact k q * (q : ℕ+) = k := (mul_comm _ _).trans (PNat.mul_div_exact hqk)
      generalize PNat.divExact k q = m at hk ⊢; subst k
      have hmul1 : m * (q : ℕ+) * (p : ℕ+) = m * (p : ℕ+) * (q : ℕ+) := by ring
      rw [hmul1]
      simp only [divExact_mul_right_pnat, primeExp_mul, primeExp_prime, ite_eq_right hpq.symm,
        ite_eq_right hpq, add_zero]; ring
    · rw [dite_eq_right (mt hdvd.mp hqk), dite_eq_right hqk, mul_zero, sub_self]

/-- Coordinate-level commutativity identity for $\hat{a}_p^\dagger \hat{a}_q^\dagger$. -/
theorem createSite_comm_coord (p q : Nat.Primes) (v w₁ w₂ : BosonFock)
    (hw₁ : ∀ j : ℕ+, w₁ j =
      if _ : (p : ℕ+) ∣ j then
        ((Real.sqrt (primeExp p j : ℝ) : ℝ) : ℂ) *
          (if _ : (q : ℕ+) ∣ PNat.divExact j p then
            ((Real.sqrt (primeExp q (PNat.divExact j p) : ℝ) : ℝ) : ℂ) *
              v (PNat.divExact (PNat.divExact j p) q)
          else 0)
      else 0)
    (hw₂ : ∀ j : ℕ+, w₂ j =
      if _ : (q : ℕ+) ∣ j then
        ((Real.sqrt (primeExp q j : ℝ) : ℝ) : ℂ) *
          (if _ : (p : ℕ+) ∣ PNat.divExact j q then
            ((Real.sqrt (primeExp p (PNat.divExact j q) : ℝ) : ℝ) : ℂ) *
              v (PNat.divExact (PNat.divExact j q) p)
          else 0)
      else 0) :
    w₁ = w₂ := by
  ext j; rw [hw₁ j, hw₂ j]
  rcases eq_or_ne p q with rfl | hpq
  · rfl
  · by_cases hp : (p : ℕ+) ∣ j
    · rw [dite_eq_left hp]
      have hj : PNat.divExact j p * (p : ℕ+) = j := (mul_comm _ _).trans (PNat.mul_div_exact hp)
      generalize PNat.divExact j p = m at hj ⊢; subst j
      have hdvd := prime_pnat_dvd_mul_right_iff hpq m
      by_cases hqm : (q : ℕ+) ∣ m
      · rw [dite_eq_left hqm, dite_eq_left (hdvd.mpr hqm)]
        have hm : PNat.divExact m q * (q : ℕ+) = m := (mul_comm _ _).trans (PNat.mul_div_exact hqm)
        generalize PNat.divExact m q = r at hm ⊢; subst m
        have hmul1 : r * (q : ℕ+) * (p : ℕ+) = r * (p : ℕ+) * (q : ℕ+) := by ring
        rw [hmul1]
        simp only [divExact_mul_right_pnat, dite_eq_left (dvd_mul_left (p : ℕ+) r),
          primeExp_mul, primeExp_prime, ite_eq_right hpq, ite_eq_right hpq.symm, add_zero]; ring
      · rw [dite_eq_right hqm, dite_eq_right (mt hdvd.mp hqm), mul_zero]
    · rw [dite_eq_right hp]
      by_cases hq : (q : ℕ+) ∣ j
      · rw [dite_eq_left hq]
        have hj : PNat.divExact j q * (q : ℕ+) = j := (mul_comm _ _).trans (PNat.mul_div_exact hq)
        generalize PNat.divExact j q = m at hj ⊢; subst j
        rw [dite_eq_right (mt (prime_pnat_dvd_mul_right_iff hpq.symm m).mpr hp), mul_zero]
      · rw [dite_eq_right hq]

/-- Bosonic canonical commutation relation $[\hat{a}_p, \hat{a}_q^\dagger] |k\rangle =
\delta_{p,q} |k\rangle$ on basis states. -/
theorem annihilSite_createSite_sub_ket (p q : Nat.Primes) (k : ℕ+) :
    annihilSite p ⟨createSite q ⟨ket k, ket_mem_siteDomain q k⟩,
        createSite_ket_mem_siteDomain p q k⟩ -
      createSite q ⟨annihilSite p ⟨ket k, ket_mem_siteDomain p k⟩,
        annihilSite_ket_mem_siteDomain q p k⟩ =
      if p = q then ket k else 0 :=
  annihilSite_createSite_sub_coord p q (ket k) _ _ (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Commutativity of site annihilation operators $\hat{a}_p \hat{a}_q |k\rangle =
\hat{a}_q \hat{a}_p |k\rangle$ on basis states. -/
theorem annihilSite_comm_ket (p q : Nat.Primes) (k : ℕ+) :
    annihilSite p ⟨annihilSite q ⟨ket k, ket_mem_siteDomain q k⟩,
        annihilSite_ket_mem_siteDomain p q k⟩ =
      annihilSite q ⟨annihilSite p ⟨ket k, ket_mem_siteDomain p k⟩,
        annihilSite_ket_mem_siteDomain q p k⟩ := by
  ext j
  erw [annihilSite_apply, annihilSite_apply, annihilSite_apply, annihilSite_apply]
  simp only [mul_comm (p : ℕ+) (q : ℕ+), mul_assoc]
  by_cases hpq : p = q
  · subst hpq; rfl
  · rw [primeExp_mul, primeExp_mul, primeExp_prime, primeExp_prime, ite_eq_right hpq,
      ite_eq_right (Ne.symm hpq)]; ring

/-- Commutativity of site creation operators $\hat{a}_p^\dagger \hat{a}_q^\dagger |k\rangle =
\hat{a}_q^\dagger \hat{a}_p^\dagger |k\rangle$ on basis states. -/
theorem createSite_comm_ket (p q : Nat.Primes) (k : ℕ+) :
    createSite p ⟨createSite q ⟨ket k, ket_mem_siteDomain q k⟩,
        createSite_ket_mem_siteDomain p q k⟩ =
      createSite q ⟨createSite p ⟨ket k, ket_mem_siteDomain p k⟩,
        createSite_ket_mem_siteDomain q p k⟩ :=
  createSite_comm_coord p q (ket k) _ _ (fun _ ↦ rfl) (fun _ ↦ rfl)

end Papers.arxiv_2412_05991

end
