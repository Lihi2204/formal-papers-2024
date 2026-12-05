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

public import Papers.arxiv_2412_05991.SiteOperators

import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Composite Annihilation and Creation Operators on `BosonFock`

Unbounded composite annihilation and creation operators `annihilNat` and `createNat` indexed by
positive integers $n \in \mathbb{N}_+$ (`arXiv:2412.05991v1`, Section 2.2):

* Maximal domains `annihilNatDomain` and `createNatDomain`.
* Explicit basis actions `annihilNat_ket` and `createNat_ket`, identity specialization
  `annihilNat_one`, prime specialization `annihilNat_prime`, and semigroup laws
  `annihilNat_mul_ket` and `annihilNat_mul_of_mem`.
* Exact mutual adjointness `adjoint_annihilNat_eq_createNat` and
  `adjoint_createNat_eq_annihilNat`, and closedness `isClosed_annihilNat` and
  `isClosed_createNat`.
* Non-commutativity counterexample `comm_annihilNat_createNat_ne_delta` showing
  $[\hat{a}_2, \hat{a}_4^\dagger] |2\rangle \ne 0$.

## Source correspondence

Corresponds to `arXiv:2412.05991v1`, Subsection 2.2.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex Filter Finset Submodule
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap NNReal Topology

namespace Papers.arxiv_2412_05991

private theorem norm_add_sq_le_two_mul_comp {E : Type*} [NormedAddCommGroup E] (u v : E) :
    ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have h1 : ‖u + v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2
  have h2 : (‖u‖ + ‖v‖) ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by nlinarith [sq_nonneg (‖u‖ - ‖v‖)]
  exact h1.trans h2

private theorem summable_mul_right_iff_comp {α : Type*} [AddCommMonoid α]
    [TopologicalSpace α] (f : ℕ+ → α) (n : ℕ+) (hsupp : ∀ m : ℕ+, ¬ n ∣ m → f m = 0) :
    Summable f ↔ Summable (fun k : ℕ+ ↦ f (k * n)) := by
  refine ((mul_left_injective n).summable_iff (f := f) fun m hm ↦ ?_).symm
  exact hsupp m fun ⟨k, hk⟩ ↦ hm ⟨k, (hk.trans (mul_comm n k)).symm⟩

private theorem tsum_mul_right_eq_comp {α : Type*} [AddCommMonoid α]
    [TopologicalSpace α] (f : ℕ+ → α) (n : ℕ+)
    (hsupp : ∀ m : ℕ+, ¬ n ∣ m → f m = 0) :
    ∑' m : ℕ+, f m = ∑' k : ℕ+, f (k * n) := by
  refine ((mul_left_injective n).tsum_eq fun m hmf ↦ ?_).symm
  exact by_contra fun hm ↦ hmf (hsupp m fun ⟨k, hk⟩ ↦ hm ⟨k, (hk.trans (mul_comm n k)).symm⟩)

private theorem divExact_mul_right_comp (k n : ℕ+) : PNat.divExact (k * n) n = k :=
  mul_left_cancel (a := n) ((PNat.mul_div_exact (dvd_mul_left n k)).trans (mul_comm k n))

private theorem linearPMap_adjoint_eq_comp {T S : BosonFock →ₗ.[ℂ] BosonFock}
    (hdense : Dense (T.domain : Set BosonFock)) (hfa : T.IsFormalAdjoint S)
    (h : ∀ w (hw : w ∈ T†.domain), ∃ hw' : w ∈ S.domain, (T† ⟨w, hw⟩ : BosonFock) = S ⟨w, hw'⟩) :
    T† = S :=
  le_antisymm (LinearPMap.le_of_eqLocus_ge fun w hw ↦
    let ⟨hw', heq⟩ := h w hw; ⟨hw, hw', heq⟩) (hfa.le_adjoint hdense)

/-- Maximal domain $D(\hat{a}_n)$ of the composite annihilation operator $\hat{a}_n$. -/
def annihilNatDomain (n : ℕ+) : Submodule ℂ BosonFock where
  carrier := { v : BosonFock |
    Summable (fun k : ℕ+ ↦ ‖v (k * n)‖ ^ 2 * (factWeight (k * n) / factWeight k) ^ 2) }
  zero_mem' := by rw [Set.mem_ofPred_eq]; simp
  add_mem' {u v} hu hv := by
    rw [Set.mem_ofPred_eq] at hu hv ⊢
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      ((hu.mul_left 2).add (hv.mul_left 2))
    rw [lp.coeFn_add, Pi.add_apply]
    have hle := mul_le_mul_of_nonneg_right (norm_add_sq_le_two_mul_comp (u (k * n)) (v (k * n)))
      (sq_nonneg (factWeight (k * n) / factWeight k))
    linarith
  smul_mem' c {v} hv := by
    rw [Set.mem_ofPred_eq] at hv ⊢
    refine (hv.mul_left (‖c‖ ^ 2)).congr fun k ↦ ?_
    rw [lp.coeFn_smul, Pi.smul_apply, norm_smul, mul_pow]; ring

/-- Maximal domain $D(\hat{a}_n^\dagger)$ of the composite creation operator $\hat{a}_n^\dagger$.
-/
def createNatDomain (n : ℕ+) : Submodule ℂ BosonFock where
  carrier := { v : BosonFock |
    Summable (fun k : ℕ+ ↦ ‖v k‖ ^ 2 * (factWeight (k * n) / factWeight k) ^ 2) }
  zero_mem' := by rw [Set.mem_ofPred_eq]; simp
  add_mem' {u v} hu hv := by
    rw [Set.mem_ofPred_eq] at hu hv ⊢
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      ((hu.mul_left 2).add (hv.mul_left 2))
    rw [lp.coeFn_add, Pi.add_apply]
    have hle := mul_le_mul_of_nonneg_right (norm_add_sq_le_two_mul_comp (u k) (v k))
      (sq_nonneg (factWeight (k * n) / factWeight k))
    linarith
  smul_mem' c {v} hv := by
    rw [Set.mem_ofPred_eq] at hv ⊢
    refine (hv.mul_left (‖c‖ ^ 2)).congr fun k ↦ ?_
    rw [lp.coeFn_smul, Pi.smul_apply, norm_smul, mul_pow]; ring

@[simp]
theorem mem_annihilNatDomain_iff (n : ℕ+) (v : BosonFock) :
    v ∈ annihilNatDomain n ↔
      Summable (fun k : ℕ+ ↦ ‖v (k * n)‖ ^ 2 * (factWeight (k * n) / factWeight k) ^ 2) := Iff.rfl

@[simp]
theorem mem_createNatDomain_iff (n : ℕ+) (v : BosonFock) :
    v ∈ createNatDomain n ↔
      Summable (fun k : ℕ+ ↦ ‖v k‖ ^ 2 * (factWeight (k * n) / factWeight k) ^ 2) := Iff.rfl

/-- Every basis ket `ket k` belongs to `annihilNatDomain n`. -/
theorem ket_mem_annihilNatDomain (n k : ℕ+) : ket k ∈ annihilNatDomain n := by
  rw [mem_annihilNatDomain_iff]
  by_cases h : n ∣ k
  · refine summable_of_ne_finset_zero (s := {PNat.divExact k n}) fun j hj ↦ by
      rw [Finset.mem_singleton] at hj
      simp [show j * n ≠ k from fun heq ↦ hj (by rw [← heq, divExact_mul_right_comp])]
  · exact summable_zero.congr fun j ↦ by
      simp [show j * n ≠ k from fun heq ↦ h ⟨j, heq.symm.trans (mul_comm j n)⟩]

/-- Every basis ket `ket k` belongs to `createNatDomain n`. -/
theorem ket_mem_createNatDomain (n k : ℕ+) : ket k ∈ createNatDomain n := by
  rw [mem_createNatDomain_iff]
  refine summable_of_ne_finset_zero (s := {k}) fun j hj ↦ by
    rw [Finset.mem_singleton] at hj; simp [hj]

/-- Composite annihilation operator $\hat{a}_n$ on `BosonFock` with domain `annihilNatDomain n`.
-/
noncomputable def annihilNat (n : ℕ+) : BosonFock →ₗ.[ℂ] BosonFock where
  domain := annihilNatDomain n
  toFun :=
    { toFun := fun v ↦
        ⟨fun k : ℕ+ ↦ ((factWeight (k * n) / factWeight k : ℝ) : ℂ) * (v : BosonFock) (k * n),
          by
            apply memℓp_gen
            simp only [ENNReal.toReal_ofNat, Real.rpow_two]
            refine ((mem_annihilNatDomain_iff n v).mp v.2).congr fun k ↦ ?_
            rw [norm_mul, mul_pow, Complex.norm_real,
              Real.norm_of_nonneg (div_nonneg (factWeight_pos _).le (factWeight_pos _).le)]; ring⟩
      map_add' := fun u v ↦ by
        ext k
        change ((factWeight (k * n) / factWeight k : ℝ) : ℂ) * ((u + v : BosonFock) (k * n)) =
          ((factWeight (k * n) / factWeight k : ℝ) : ℂ) * (u : BosonFock) (k * n) +
          ((factWeight (k * n) / factWeight k : ℝ) : ℂ) * (v : BosonFock) (k * n)
        rw [lp.coeFn_add, Pi.add_apply, mul_add]
      map_smul' := fun c v ↦ by
        ext k
        change ((factWeight (k * n) / factWeight k : ℝ) : ℂ) * ((c • v : BosonFock) (k * n)) =
          c * (((factWeight (k * n) / factWeight k : ℝ) : ℂ) * (v : BosonFock) (k * n))
        rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; ring }

/-- Composite creation operator $\hat{a}_n^\dagger$ on `BosonFock` with domain `createNatDomain n`.
-/
noncomputable def createNat (n : ℕ+) : BosonFock →ₗ.[ℂ] BosonFock where
  domain := createNatDomain n
  toFun :=
    { toFun := fun v ↦
        ⟨fun k : ℕ+ ↦
          if _ : n ∣ k then
            ((factWeight k / factWeight (PNat.divExact k n) : ℝ) : ℂ) *
              (v : BosonFock) (PNat.divExact k n)
          else 0,
          by
            apply memℓp_gen
            simp only [ENNReal.toReal_ofNat, Real.rpow_two]
            rw [summable_mul_right_iff_comp _ n (fun m hm ↦ by simp [hm])]
            refine ((mem_createNatDomain_iff n v).mp v.2).congr fun k ↦ ?_
            rw [dite_eq_left (dvd_mul_left n k), divExact_mul_right_comp, norm_mul, mul_pow,
              Complex.norm_real,
              Real.norm_of_nonneg (div_nonneg (factWeight_pos _).le (factWeight_pos _).le)]; ring⟩
      map_add' := fun u v ↦ by
        ext k
        change (if _ : n ∣ k then
            ((factWeight k / factWeight (PNat.divExact k n) : ℝ) : ℂ) *
              ((u + v : BosonFock) (PNat.divExact k n))
          else 0) =
          (if _ : n ∣ k then
            ((factWeight k / factWeight (PNat.divExact k n) : ℝ) : ℂ) *
              (u : BosonFock) (PNat.divExact k n)
          else 0) +
          (if _ : n ∣ k then
            ((factWeight k / factWeight (PNat.divExact k n) : ℝ) : ℂ) *
              (v : BosonFock) (PNat.divExact k n)
          else 0)
        split_ifs
        · rw [lp.coeFn_add, Pi.add_apply, mul_add]
        · rw [add_zero]
      map_smul' := fun c v ↦ by
        ext k
        change (if _ : n ∣ k then
            ((factWeight k / factWeight (PNat.divExact k n) : ℝ) : ℂ) *
              ((c • v : BosonFock) (PNat.divExact k n))
          else 0) =
          c * (if _ : n ∣ k then
            ((factWeight k / factWeight (PNat.divExact k n) : ℝ) : ℂ) *
              (v : BosonFock) (PNat.divExact k n)
          else 0)
        split_ifs
        · rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; ring
        · rw [mul_zero] }

@[simp]
theorem annihilNat_domain (n : ℕ+) : (annihilNat n).domain = annihilNatDomain n := rfl

@[simp]
theorem createNat_domain (n : ℕ+) : (createNat n).domain = createNatDomain n := rfl

@[simp]
theorem annihilNat_apply (n : ℕ+) (v : annihilNatDomain n) (k : ℕ+) :
    annihilNat n v k = ((factWeight (k * n) / factWeight k : ℝ) : ℂ) * (v : BosonFock) (k * n) :=
  rfl

@[simp]
theorem createNat_apply (n : ℕ+) (v : createNatDomain n) (k : ℕ+) :
    createNat n v k =
      if _ : n ∣ k then
        ((factWeight k / factWeight (PNat.divExact k n) : ℝ) : ℂ) *
          (v : BosonFock) (PNat.divExact k n)
      else 0 := rfl

/-- Action of $\hat{a}_n$ on $|k\rangle$:
$\hat{a}_n |k\rangle = (x_k / x_{k/n})\, |k/n\rangle$ if $n \mid k$ and $0$ otherwise. -/
theorem annihilNat_ket (n k : ℕ+) :
    annihilNat n ⟨ket k, ket_mem_annihilNatDomain n k⟩ =
      if _ : n ∣ k then
        ((factWeight k / factWeight (PNat.divExact k n) : ℝ) : ℂ) • ket (PNat.divExact k n)
      else 0 := by
  let v : annihilNatDomain n := ⟨ket k, ket_mem_annihilNatDomain n k⟩
  change annihilNat n v = _
  ext j; rw [annihilNat_apply, ket_apply]
  by_cases hk : n ∣ k
  · rw [dite_eq_left hk, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ket_apply]
    by_cases hj : j = PNat.divExact k n
    · subst hj
      have hk' : PNat.divExact k n * n = k := (mul_comm _ _).trans (PNat.mul_div_exact hk)
      generalize PNat.divExact k n = m at hk' ⊢; subst k
      rw [ite_eq_left rfl, ite_eq_left rfl]
    · have hne : j * n ≠ k := fun heq ↦ hj (by rw [← heq, divExact_mul_right_comp j n])
      rw [ite_eq_right hne, ite_eq_right hj, mul_zero, mul_zero]
  · have hne : j * n ≠ k := fun heq ↦ hk ⟨j, heq.symm.trans (mul_comm j n)⟩
    rw [dite_eq_right hk, ite_eq_right hne, mul_zero, lp.coeFn_zero, Pi.zero_apply]

/-- Action of $\hat{a}_n^\dagger$ on $|k\rangle$:
$\hat{a}_n^\dagger |k\rangle = (x_{kn} / x_k)\, |kn\rangle$. -/
theorem createNat_ket (n k : ℕ+) :
    createNat n ⟨ket k, ket_mem_createNatDomain n k⟩ =
      ((factWeight (k * n) / factWeight k : ℝ) : ℂ) • ket (k * n) := by
  let v : createNatDomain n := ⟨ket k, ket_mem_createNatDomain n k⟩
  change createNat n v = _
  ext j; rw [createNat_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ket_apply]
  by_cases hj : j = k * n
  · subst hj
    rw [dite_eq_left (dvd_mul_left n k), divExact_mul_right_comp k n, ket_apply,
      ite_eq_left rfl, ite_eq_left rfl]
  · rw [ket_apply, ite_eq_right hj, mul_zero]
    split_ifs with hn hj'
    · exact False.elim (hj ((PNat.mul_div_exact hn).symm.trans (by rw [hj', mul_comm])))
    · rw [mul_zero]
    · rfl

/-- Identity $\hat{a}_1 = \mathrm{id}$ on `BosonFock`. -/
theorem annihilNat_one :
    annihilNat 1 = (LinearMap.id : BosonFock →ₗ[ℂ] BosonFock).toPMap ⊤ := by
  have hdom : (annihilNat 1).domain = ⊤ := eq_top_iff.mpr fun v _ ↦ by
    rw [annihilNat_domain, mem_annihilNatDomain_iff]
    exact (summable_lp_norm_sq v).congr fun k ↦ by
      rw [mul_one, div_self (factWeight_ne_zero k), one_pow, mul_one]
  refine LinearPMap.ext hdom fun v _ _ ↦ ?_
  ext k
  erw [annihilNat_apply]
  rw [mul_one, div_self (factWeight_ne_zero k), Complex.ofReal_one, one_mul]
  rfl

/-- Prime specialization $\hat{a}_p = \hat{a}_p$ for $p \in \mathrm{Primes}$. -/
theorem annihilNat_prime (p : Nat.Primes) : annihilNat (p : ℕ+) = annihilSite p := by
  have hdom : (annihilNat (p : ℕ+)).domain = (annihilSite p).domain := by
    ext v; rw [annihilNat_domain, annihilSite_domain, mem_annihilNatDomain_iff, mem_siteDomain_iff]
    conv_rhs =>
      rw [summable_mul_right_iff_comp _ (p : ℕ+) (fun m hm ↦ by
        simp [primeExp_eq_zero_of_not_dvd hm])]
    refine summable_congr fun k ↦ ?_
    rw [mul_comm k (p : ℕ+), factWeight_mul_prime,
      mul_div_cancel_right₀ _ (factWeight_ne_zero k), Real.sq_sqrt (Nat.cast_nonneg _),
      primeExp_mul, primeExp_prime, ite_eq_left rfl, add_comm]
  refine LinearPMap.ext hdom fun v _ _ ↦ ?_
  ext k
  erw [annihilNat_apply, annihilSite_apply]
  rw [mul_comm k (p : ℕ+), factWeight_mul_prime, mul_div_cancel_right₀ _ (factWeight_ne_zero k)]

/-- Range of $\hat{a}_n$ on `ket k` lies in `annihilNatDomain m`. -/
theorem annihilNat_ket_mem_annihilNatDomain (m n k : ℕ+) :
    annihilNat n ⟨ket k, ket_mem_annihilNatDomain n k⟩ ∈ annihilNatDomain m := by
  rw [annihilNat_ket]; split_ifs
  · exact (annihilNatDomain m).smul_mem _ (ket_mem_annihilNatDomain m _)
  · exact (annihilNatDomain m).zero_mem

/-- Semigroup law $\hat{a}_m (\hat{a}_n |k\rangle) = \hat{a}_{mn} |k\rangle$ on basis kets. -/
theorem annihilNat_mul_ket (m n k : ℕ+) :
    annihilNat m ⟨annihilNat n ⟨ket k, ket_mem_annihilNatDomain n k⟩,
        annihilNat_ket_mem_annihilNatDomain m n k⟩ =
      annihilNat (m * n) ⟨ket k, ket_mem_annihilNatDomain (m * n) k⟩ := by
  ext j
  erw [annihilNat_apply, annihilNat_apply, annihilNat_apply]
  simp only [mul_assoc]
  rw [← mul_assoc, ← Complex.ofReal_mul, mul_comm (factWeight (j * m) / factWeight j),
    div_mul_div_cancel₀ (factWeight_ne_zero (j * m))]

/-- Domain closure under composition: if $v \in D(\hat{a}_n)$ and $\hat{a}_n v \in D(\hat{a}_m)$,
then $v \in D(\hat{a}_{mn})$. -/
theorem annihilNat_mul_mem {m n : ℕ+} {v : BosonFock} (hv_n : v ∈ annihilNatDomain n)
    (hv_m : annihilNat n ⟨v, hv_n⟩ ∈ annihilNatDomain m) :
    v ∈ annihilNatDomain (m * n) := by
  rw [mem_annihilNatDomain_iff] at hv_m ⊢
  refine hv_m.congr fun k ↦ ?_
  erw [annihilNat_apply]
  rw [norm_mul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg (factWeight_pos _).le (factWeight_pos _).le),
    mul_assoc k m n]
  field_simp [factWeight_ne_zero]

/-- Semigroup composition law $\hat{a}_m (\hat{a}_n v) = \hat{a}_{mn} v$ on domain. -/
theorem annihilNat_mul_of_mem {m n : ℕ+} {v : BosonFock} (hv_n : v ∈ annihilNatDomain n)
    (hv_m : annihilNat n ⟨v, hv_n⟩ ∈ annihilNatDomain m) :
    annihilNat m ⟨annihilNat n ⟨v, hv_n⟩, hv_m⟩ =
      annihilNat (m * n) ⟨v, annihilNat_mul_mem hv_n hv_m⟩ := by
  ext k
  erw [annihilNat_apply, annihilNat_apply, annihilNat_apply]
  simp only [mul_assoc]
  rw [← mul_assoc, ← Complex.ofReal_mul, mul_comm (factWeight (k * m) / factWeight k),
    div_mul_div_cancel₀ (factWeight_ne_zero (k * m))]

/-- Formal adjointness $\langle \hat{a}_n v, w\rangle = \langle v, \hat{a}_n^\dagger w\rangle$ on
$D(\hat{a}_n) \times D(\hat{a}_n^\dagger)$. -/
theorem inner_annihilNat_eq_inner_createNat (n : ℕ+) (v : annihilNatDomain n)
    (w : createNatDomain n) :
    ⟪annihilNat n v, (w : BosonFock)⟫_ℂ = ⟪(v : BosonFock), createNat n w⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  conv_rhs => rw [tsum_mul_right_eq_comp _ n (fun m hm ↦ by simp [hm])]
  refine tsum_congr fun k ↦ ?_
  rw [annihilNat_apply, createNat_apply, dite_eq_left (dvd_mul_left n k), divExact_mul_right_comp,
    RCLike.inner_apply, RCLike.inner_apply, map_mul, starRingEnd_apply, Complex.star_def,
    Complex.conj_ofReal]; ring

private theorem dense_annihilNatDomain (n : ℕ+) :
    Dense (annihilNatDomain n : Set BosonFock) := fun v ↦
  mem_closure_of_tendsto (hasSum_ket_repr v)
    (Eventually.of_forall fun _ ↦ Submodule.sum_mem _ fun k _ ↦
      (annihilNatDomain n).smul_mem (v k) (ket_mem_annihilNatDomain n k))

private theorem dense_createNatDomain (n : ℕ+) :
    Dense (createNatDomain n : Set BosonFock) := fun v ↦
  mem_closure_of_tendsto (hasSum_ket_repr v)
    (Eventually.of_forall fun _ ↦ Submodule.sum_mem _ fun k _ ↦
      (createNatDomain n).smul_mem (v k) (ket_mem_createNatDomain n k))

/-- Exact adjoint identity $(\hat{a}_n)^\dagger = \hat{a}_n^\dagger$ for every $n \in \mathbb{N}_+$.
-/
theorem adjoint_annihilNat_eq_createNat (n : ℕ+) : (annihilNat n)† = createNat n := by
  refine linearPMap_adjoint_eq_comp (dense_annihilNatDomain n)
    (fun v w ↦ inner_annihilNat_eq_inner_createNat n v w) fun w hw ↦ ?_
  set u : BosonFock := (annihilNat n)† ⟨w, hw⟩
  have hmul : ∀ k : ℕ+, u (k * n) = ((factWeight (k * n) / factWeight k : ℝ) : ℂ) * w k :=
    fun k ↦ by
      have hp := LinearPMap.adjoint_isFormalAdjoint (dense_annihilNatDomain n) ⟨w, hw⟩
        ⟨ket (k * n), ket_mem_annihilNatDomain n (k * n)⟩
      rw [annihilNat_ket, dite_eq_left (dvd_mul_left n k), divExact_mul_right_comp,
        inner_smul_right, inner_ket_right, inner_ket_right] at hp
      simpa [u] using congrArg star hp
  have hw_dom : w ∈ (createNat n).domain := by
    rw [createNat_domain, mem_createNatDomain_iff]
    refine ((summable_lp_norm_sq u).comp_injective (mul_left_injective n)).congr fun k ↦ ?_
    change ‖u (k * n)‖ ^ 2 = ‖w k‖ ^ 2 * (factWeight (k * n) / factWeight k) ^ 2
    rw [hmul k, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (factWeight_pos _).le (factWeight_pos _).le)]; ring
  let w' : createNatDomain n := ⟨w, hw_dom⟩
  refine ⟨hw_dom, lp.ext (funext fun m ↦ ?_)⟩
  change u m = createNat n w' m; rw [createNat_apply]
  split_ifs with hm
  · have hm_eq : PNat.divExact m n * n = m := (mul_comm _ _).trans (PNat.mul_div_exact hm)
    generalize PNat.divExact m n = k at hm_eq ⊢; subst m
    rw [hmul k]
  · have hp := LinearPMap.adjoint_isFormalAdjoint (dense_annihilNatDomain n) ⟨w, hw⟩
      ⟨ket m, ket_mem_annihilNatDomain n m⟩
    rw [annihilNat_ket, dite_eq_right hm, inner_zero_right, inner_ket_right] at hp
    exact star_eq_zero.mp hp

/-- Exact adjoint identity $(\hat{a}_n^\dagger)^\dagger = \hat{a}_n$ for every $n \in \mathbb{N}_+$.
-/
theorem adjoint_createNat_eq_annihilNat (n : ℕ+) : (createNat n)† = annihilNat n := by
  refine linearPMap_adjoint_eq_comp (dense_createNatDomain n) (fun v w ↦ by
      rw [← inner_conj_symm (createNat n v), ← inner_annihilNat_eq_inner_createNat n w v,
        inner_conj_symm])
    fun v hv ↦ ?_
  set u : BosonFock := (createNat n)† ⟨v, hv⟩
  have hcoord : ∀ k : ℕ+, u k = ((factWeight (k * n) / factWeight k : ℝ) : ℂ) * v (k * n) :=
    fun k ↦ by
      have hp := LinearPMap.adjoint_isFormalAdjoint (dense_createNatDomain n) ⟨v, hv⟩
        ⟨ket k, ket_mem_createNatDomain n k⟩
      rw [createNat_ket, inner_smul_right, inner_ket_right, inner_ket_right] at hp
      simpa [u] using congrArg star hp
  have hv_dom : v ∈ (annihilNat n).domain := by
    rw [annihilNat_domain, mem_annihilNatDomain_iff]
    refine (summable_lp_norm_sq u).congr fun k ↦ ?_
    rw [hcoord k, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (factWeight_pos _).le (factWeight_pos _).le)]; ring
  exact ⟨hv_dom, lp.ext (funext fun k ↦ hcoord k)⟩

/-- Closedness of the composite annihilation operator $\hat{a}_n$. -/
theorem isClosed_annihilNat (n : ℕ+) : (annihilNat n).IsClosed := by
  rw [← adjoint_createNat_eq_annihilNat n]
  exact LinearPMap.adjoint_isClosed (dense_createNatDomain n)

/-- Closedness of the composite creation operator $\hat{a}_n^\dagger$. -/
theorem isClosed_createNat (n : ℕ+) : (createNat n).IsClosed := by
  rw [← adjoint_annihilNat_eq_createNat n]
  exact LinearPMap.adjoint_isClosed (dense_annihilNatDomain n)

/-- Range of $\hat{a}_n^\dagger$ on `ket k` lies in `annihilNatDomain m`. -/
theorem createNat_ket_mem_annihilNatDomain (m n k : ℕ+) :
    createNat n ⟨ket k, ket_mem_createNatDomain n k⟩ ∈ annihilNatDomain m := by
  rw [createNat_ket]; exact (annihilNatDomain m).smul_mem _ (ket_mem_annihilNatDomain m _)

/-- Range of $\hat{a}_n$ on `ket k` lies in `createNatDomain m`. -/
theorem annihilNat_ket_mem_createNatDomain (m n k : ℕ+) :
    annihilNat n ⟨ket k, ket_mem_annihilNatDomain n k⟩ ∈ createNatDomain m := by
  rw [annihilNat_ket]; split_ifs
  · exact (createNatDomain m).smul_mem _ (ket_mem_createNatDomain m _)
  · exact (createNatDomain m).zero_mem

/-- Non-commutativity counterexample for composite operators:
$[\hat{a}_2, \hat{a}_4^\dagger] |2\rangle = 2\sqrt{2}\, |4\rangle \ne 0$. -/
theorem comm_annihilNat_createNat_ne_delta :
    annihilNat 2 ⟨createNat 4 ⟨ket 2, ket_mem_createNatDomain 4 2⟩,
        createNat_ket_mem_annihilNatDomain 2 4 2⟩ -
      createNat 4 ⟨annihilNat 2 ⟨ket 2, ket_mem_annihilNatDomain 2 2⟩,
        annihilNat_ket_mem_createNatDomain 4 2 2⟩ ≠ 0 := by
  intro h0
  have h4 := congrArg (fun v : BosonFock ↦ v 4) h0
  rw [lp.coeFn_sub, Pi.sub_apply] at h4
  erw [annihilNat_apply, createNat_apply, createNat_apply, annihilNat_apply] at h4
  let p2 : Nat.Primes := ⟨2, Nat.prime_two⟩
  have hp2 : (p2 : ℕ+) = 2 := PNat.coe_injective rfl
  have h4_eq : (4 : ℕ+) = (p2 : ℕ+) ^ 2 := by rw [hp2]; decide
  have h8_eq : (8 : ℕ+) = (p2 : ℕ+) ^ 3 := by rw [hp2]; decide
  have h2_eq : (2 : ℕ+) = (p2 : ℕ+) := hp2.symm
  have hk22 : ((⟨ket 2, ket_mem_createNatDomain 4 2⟩ : createNatDomain 4) : BosonFock)
      (2 : ℕ+) = 1 := by simp [ket_apply]
  have hk21 : ((⟨ket 2, ket_mem_annihilNatDomain 2 2⟩ : annihilNatDomain 2) : BosonFock)
      ((1 : ℕ+) * 2) = 1 := by simp [ket_apply]
  rw [dite_eq_left (by decide : (4 : ℕ+) ∣ 4 * 2), dite_eq_left (by decide : (4 : ℕ+) ∣ 4),
    show PNat.divExact (4 * 2) 4 = 2 by decide, show PNat.divExact 4 4 = 1 by decide] at h4
  rw [hk22, hk21, show (4 : ℕ+) * 2 = 8 by decide, show (1 : ℕ+) * 2 = 2 by decide,
    lp.coeFn_zero, Pi.zero_apply] at h4
  have hw2 : factWeight 2 = 1 := by rw [h2_eq, factWeight_prime]
  have hw4 : factWeight 4 = Real.sqrt 2 := by rw [h4_eq, factWeight_prime_pow]; norm_num
  have hw8 : factWeight 8 = Real.sqrt 6 := by rw [h8_eq, factWeight_prime_pow]; norm_num
  rw [hw2, hw4, hw8, factWeight_one] at h4
  have hreal : (Real.sqrt 6 / Real.sqrt 2) * (Real.sqrt 6 / 1) - (Real.sqrt 2 / 1) * (1 / 1) =
      0 := by simpa using congrArg Complex.re h4
  have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs6_sq : Real.sqrt 6 * Real.sqrt 6 = 6 := Real.mul_self_sqrt (by norm_num)
  have hmul : ((Real.sqrt 6 / Real.sqrt 2) * (Real.sqrt 6 / 1) -
      (Real.sqrt 2 / 1) * (1 / 1)) * Real.sqrt 2 = 0 := by rw [hreal, zero_mul]
  have hcalc : ((Real.sqrt 6 / Real.sqrt 2) * (Real.sqrt 6 / 1) -
      (Real.sqrt 2 / 1) * (1 / 1)) * Real.sqrt 2 = 4 := by
    calc
      ((Real.sqrt 6 / Real.sqrt 2) * (Real.sqrt 6 / 1) - (Real.sqrt 2 / 1) * (1 / 1)) *
          Real.sqrt 2
        = (Real.sqrt 6 * Real.sqrt 6) * (Real.sqrt 2 / Real.sqrt 2) -
            (Real.sqrt 2 * Real.sqrt 2) := by ring
      _ = 6 * 1 - 2 := by rw [hs6_sq, div_self hs2_ne, hs2_sq]
      _ = 4 := by norm_num
  linarith

end Papers.arxiv_2412_05991

end
