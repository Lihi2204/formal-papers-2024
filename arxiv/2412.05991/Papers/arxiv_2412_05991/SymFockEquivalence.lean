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

public import PaperLib.Analysis.SymmetricFock.Weyl
public import Papers.arxiv_2412_05991.FockArithmetic

import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Coherent Vectors and Unitary Equivalence with `SymmetricFock.SymFock`

Coherent (exponential) vectors `bosonExpVec` in `BosonFock`, their reproducing-kernel inner
product `inner_bosonExpVec`, totality `dense_span_range_bosonExpVec`, and the canonical unitary
equivalence `bosonFockSymFockEquiv` between `BosonFock = ℓ²(ℕ₊, ℂ)` and
`SymmetricFock.SymFock (ℓ²(Primes, ℂ))` (`arXiv:2412.05991v1`, Remark 1 `\label{inf_tens_pr}`).

## Source correspondence

Corresponds to `arXiv:2412.05991v1`, Subsection 2.4, Remark 1.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex Filter Finset PaperLib Submodule
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2412_05991

private noncomputable def primeProd (F : Finset Nat.Primes) (e : F → ℕ) : ℕ+ :=
  ∏ p : F, (p.1 : ℕ+) ^ e p

private theorem primeExp_primeProd (F : Finset Nat.Primes) (e : F → ℕ) (q : Nat.Primes) :
    primeExp q (primeProd F e) = if hq : q ∈ F then e ⟨q, hq⟩ else 0 := by
  let hom : ℕ+ →* Multiplicative ℕ :=
    { toFun := fun k ↦ Multiplicative.ofAdd (primeExp q k)
      map_one' := primeExp_one q
      map_mul' := fun m n ↦ primeExp_mul q m n }
  have hmap : Multiplicative.ofAdd (primeExp q (primeProd F e)) =
      Multiplicative.ofAdd (∑ p : F, if q = p.1 then e p else 0) := by
    change hom (∏ p : F, (p.1 : ℕ+) ^ e p) =
      Multiplicative.ofAdd (∑ p : F, if q = p.1 then e p else 0)
    rw [map_prod, ofAdd_sum]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    change Multiplicative.ofAdd (primeExp q ((p.1 : ℕ+) ^ e p)) = _
    rw [primeExp_pow, primeExp_prime]
    congr 1; split_ifs <;> simp
  rw [Multiplicative.ofAdd.injective hmap]
  split_ifs with hq
  · have hcongr : (∑ p : F, if q = p.1 then e p else 0) =
        ∑ p : F, if (⟨q, hq⟩ : F) = p then e p else 0 :=
      Finset.sum_congr rfl fun p _ ↦ by
        have hiff : (q = p.1) ↔ ((⟨q, hq⟩ : F) = p) :=
          ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
        simp only [hiff]
    rw [hcongr, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
  · exact Finset.sum_eq_zero fun p _ ↦ ite_eq_right fun (heq : q = p.1) ↦ hq (heq ▸ p.2)

private theorem primeProd_injective (F : Finset Nat.Primes) :
    Function.Injective (primeProd F) := fun e₁ e₂ heq ↦ by
  ext p
  have h := congrArg (primeExp p.1) heq
  rwa [primeExp_primeProd, primeExp_primeProd, dite_eq_left p.2, dite_eq_left p.2] at h

private theorem mem_range_primeProd_iff (F : Finset Nat.Primes) (k : ℕ+) :
    k ∈ Set.range (primeProd F) ↔ primeFactorFinset k ⊆ F := by
  constructor
  · rintro ⟨e, rfl⟩ q hq
    have hpos := primeExp_pos_of_dvd (mem_primeFactorFinset_iff.mp hq)
    rw [primeExp_primeProd] at hpos
    by_contra hnot; rw [dite_eq_right hnot] at hpos; exact lt_irrefl 0 hpos
  · intro hF
    refine ⟨fun p : F ↦ primeExp p.1 k, ?_⟩
    rw [primeProd, Finset.prod_coe_sort F (fun p : Nat.Primes ↦ (p : ℕ+) ^ primeExp p k),
      prod_primeExp_eq_self_of_subset hF]

private theorem factWeight_primeProd (F : Finset Nat.Primes) (e : F → ℕ) :
    factWeight (primeProd F e) = ∏ p : F, Real.sqrt ((e p).factorial : ℝ) := by
  have hsub : primeFactorFinset (primeProd F e) ⊆ F :=
    (mem_range_primeProd_iff F (primeProd F e)).mp ⟨e, rfl⟩
  rw [factWeight_eq_sqrt_prod_of_subset hsub,
    ← Finset.prod_coe_sort F (fun p ↦ ((primeExp p (primeProd F e)).factorial : ℝ)),
    Real.sqrt_prod _ (fun _ _ ↦ Nat.cast_nonneg _)]
  exact Finset.prod_congr rfl fun p _ ↦ by rw [primeExp_primeProd, dite_eq_left p.2]

private theorem summable_mul_of_nonneg {α β : Type*} {f : α → ℝ} {g : β → ℝ}
    (hf : Summable f) (hg : Summable g) (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ y, 0 ≤ g y) :
    Summable (fun p : α × β ↦ f p.1 * g p.2) := by
  rw [summable_prod_of_nonneg (fun p ↦ mul_nonneg (hf0 p.1) (hg0 p.2))]
  exact ⟨fun x ↦ hg.mul_left (f x), by simp_rw [tsum_mul_left]; exact hf.mul_right (∑' y, g y)⟩

private theorem hasSum_mul_of_summable_norm {α β E : Type*} [NormedCommRing E] [CompleteSpace E]
    {f : α → E} {g : β → E} (hf : Summable (fun x ↦ ‖f x‖)) (hg : Summable (fun y ↦ ‖g y‖)) :
    HasSum (fun p : α × β ↦ f p.1 * g p.2) ((∑' x, f x) * ∑' y, g y) :=
  (Summable.of_norm hf).hasSum.mul (Summable.of_norm hg).hasSum
    (Summable.of_norm_bounded (summable_mul_of_nonneg hf hg (fun _ ↦ norm_nonneg _)
      (fun _ ↦ norm_nonneg _)) (fun p ↦ norm_mul_le (f p.1) (g p.2)))

private def piFinZeroEquiv (n : ℕ) : (Fin (n + 1) → ℕ) ≃ ℕ × (Fin n → ℕ) where
  toFun e := (e 0, fun i ↦ e i.succ)
  invFun := fun (m, e') ↦ Fin.cons m e'
  left_inv e := by ext i; exact Fin.cases rfl (fun _ ↦ rfl) i
  right_inv := fun _ ↦ rfl

private theorem hasSum_fin_prod_of_summable_norm {E : Type*} [NormedCommRing E] [CompleteSpace E]
    (n : ℕ) (g : Fin n → ℕ → E) (hg : ∀ i : Fin n, Summable (fun m : ℕ ↦ ‖g i m‖)) :
    HasSum (fun e : Fin n → ℕ ↦ ∏ i : Fin n, g i (e i)) (∏ i : Fin n, ∑' m : ℕ, g i m) ∧
      Summable (fun e : Fin n → ℕ ↦ ‖∏ i : Fin n, g i (e i)‖) := by
  induction n with
  | zero =>
    have hs : HasSum (fun _ : Fin 0 → ℕ ↦ (1 : E)) 1 := by
      convert hasSum_fintype (fun _ : Fin 0 → ℕ ↦ (1 : E)); simp
    have hn : Summable (fun _ : Fin 0 → ℕ ↦ ‖(1 : E)‖) :=
      (hasSum_fintype (fun _ : Fin 0 → ℕ ↦ ‖(1 : E)‖)).summable
    simpa only [Fin.prod_univ_zero] using ⟨hs, hn⟩
  | succ n ih =>
    obtain ⟨ih_sum, ih_norm⟩ := ih (fun i ↦ g i.succ) (fun i ↦ hg i.succ)
    have hmul := hasSum_mul_of_summable_norm (hg 0) ih_norm
    rw [ih_sum.tsum_eq] at hmul
    have hprod_norm : Summable (fun z : ℕ × (Fin n → ℕ) ↦
        ‖g 0 z.1 * ∏ i : Fin n, g i.succ (z.2 i)‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun z ↦ norm_mul_le (g 0 z.1) (∏ i : Fin n, g i.succ (z.2 i)))
        (summable_mul_of_nonneg (hg 0) ih_norm (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _))
    refine ⟨?_, ?_⟩
    · rw [Fin.prod_univ_succ, ← (piFinZeroEquiv n).symm.hasSum_iff]
      refine hmul.congr_fun fun z ↦ ?_
      change ∏ i : Fin (n + 1), g i (Fin.cons (α := fun _ ↦ ℕ) z.1 z.2 i) =
        g 0 z.1 * ∏ i : Fin n, g i.succ (z.2 i)
      rw [Fin.prod_univ_succ]; rfl
    · rw [← (piFinZeroEquiv n).symm.summable_iff]
      refine hprod_norm.congr fun z ↦ ?_
      change ‖g 0 z.1 * ∏ i : Fin n, g i.succ (z.2 i)‖ =
        ‖∏ i : Fin (n + 1), g i (Fin.cons (α := fun _ ↦ ℕ) z.1 z.2 i)‖
      rw [Fin.prod_univ_succ]; rfl

private noncomputable def piFinEquiv (F : Finset Nat.Primes) : (↥F → ℕ) ≃ (Fin F.card → ℕ) where
  toFun e i := e (F.equivFin.symm i)
  invFun e' p := e' (F.equivFin p)
  left_inv e := by ext p; simp
  right_inv e' := by ext i; simp

private theorem hasSum_pi_prod_of_summable_norm {E : Type*} [NormedCommRing E] [CompleteSpace E]
    (F : Finset Nat.Primes) (g : ↥F → ℕ → E)
    (hg : ∀ p : F, Summable (fun n : ℕ ↦ ‖g p n‖)) :
    HasSum (fun e : F → ℕ ↦ ∏ p : F, g p (e p)) (∏ p : F, ∑' n : ℕ, g p n) := by
  obtain ⟨hfin, _⟩ := hasSum_fin_prod_of_summable_norm F.card
    (fun i n ↦ g (F.equivFin.symm i) n) (fun i ↦ hg (F.equivFin.symm i))
  have h1 : (fun e' : Fin F.card → ℕ ↦ ∏ i : Fin F.card, g (F.equivFin.symm i) (e' i)) =
      (fun e : F → ℕ ↦ ∏ p : F, g p (e p)) ∘ (piFinEquiv F).symm := funext fun e' ↦
    (Fintype.prod_equiv F.equivFin (fun p ↦ g p ((piFinEquiv F).symm e' p))
      (fun i ↦ g (F.equivFin.symm i) (e' i)) (fun p ↦ by simp [piFinEquiv])).symm
  have h2 : (∏ i : Fin F.card, ∑' n : ℕ, g (F.equivFin.symm i) n) = ∏ p : F, ∑' n : ℕ, g p n :=
    (Fintype.prod_equiv F.equivFin (fun p ↦ ∑' n : ℕ, g p n)
      (fun i ↦ ∑' n : ℕ, g (F.equivFin.symm i) n) (fun p ↦ by simp)).symm
  rw [h1, h2] at hfin
  exact (piFinEquiv F).symm.hasSum_iff.mp hfin

/-- Coordinate amplitude function of the coherent vector associated with
$f \in \ell^2(\mathrm{Primes}, \mathbb{C})$. -/
noncomputable def bosonExpFun (f : lp (fun _ : Nat.Primes ↦ ℂ) 2) (k : ℕ+) : ℂ :=
  (∏ p ∈ primeFactorFinset k, f p ^ primeExp p k) / (factWeight k : ℂ)

private noncomputable def cutoffPrimes (F : Finset Nat.Primes)
    (f : lp (fun _ : Nat.Primes ↦ ℂ) 2) : lp (fun _ : Nat.Primes ↦ ℂ) 2 :=
  ⟨fun p : Nat.Primes ↦ if p ∈ F then f p else 0, by
    apply memℓp_gen
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    exact summable_of_ne_finset_zero (s := F) fun p hp ↦ by simp [hp]⟩

private theorem bosonExpFun_cutoff_eq_zero_of_notMem_range (F : Finset Nat.Primes)
    (f : lp (fun _ : Nat.Primes ↦ ℂ) 2) {k : ℕ+} (hk : k ∉ Set.range (primeProd F)) :
    bosonExpFun (cutoffPrimes F f) k = 0 := by
  rw [mem_range_primeProd_iff, Finset.not_subset] at hk
  obtain ⟨q, hqk, hqF⟩ := hk
  rw [bosonExpFun, ← Finset.mul_prod_erase _ _ hqk]
  have hpos := primeExp_pos_of_dvd (mem_primeFactorFinset_iff.mp hqk)
  have hcq : cutoffPrimes F f q = 0 := ite_eq_right hqF
  rw [hcq, zero_pow hpos.ne', zero_mul, zero_div]

private theorem bosonExpFun_cutoff_primeProd (F : Finset Nat.Primes)
    (f : lp (fun _ : Nat.Primes ↦ ℂ) 2) (e : F → ℕ) :
    bosonExpFun (cutoffPrimes F f) (primeProd F e) =
      ∏ p : F, f p.1 ^ e p / (Real.sqrt ((e p).factorial : ℝ) : ℂ) := by
  have hsub : primeFactorFinset (primeProd F e) ⊆ F :=
    (mem_range_primeProd_iff F (primeProd F e)).mp ⟨e, rfl⟩
  rw [bosonExpFun, factWeight_primeProd]
  have hnum : (∏ p ∈ primeFactorFinset (primeProd F e),
      cutoffPrimes F f p ^ primeExp p (primeProd F e)) = ∏ p : F, f p.1 ^ e p := by
    rw [Finset.prod_subset hsub (fun p _ hp ↦ ?_)]
    · rw [← Finset.prod_coe_sort F (fun p : Nat.Primes ↦
        cutoffPrimes F f p ^ primeExp p (primeProd F e))]
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      have hcp : cutoffPrimes F f p.1 = f p.1 := ite_eq_left p.2
      rw [hcp, primeExp_primeProd, dite_eq_left p.2]
    · rw [primeExp_eq_zero_of_not_dvd (mem_primeFactorFinset_iff.not.mp hp), pow_zero]
  rw [hnum]; push_cast; rw [← Finset.prod_div_distrib]

private theorem bosonExpFun_eq_cutoff_of_subset (F : Finset Nat.Primes)
    (f : lp (fun _ : Nat.Primes ↦ ℂ) 2) {k : ℕ+} (hk : primeFactorFinset k ⊆ F) :
    bosonExpFun f k = bosonExpFun (cutoffPrimes F f) k := by
  rw [bosonExpFun, bosonExpFun]; congr 1
  exact Finset.prod_congr rfl fun p hp ↦ by
    rw [show cutoffPrimes F f p = f p from ite_eq_left (hk hp)]

private theorem hasSum_inner_bosonExpFun_cutoff (F : Finset Nat.Primes)
    (f g : lp (fun _ : Nat.Primes ↦ ℂ) 2) :
    HasSum (fun k : ℕ+ ↦ star (bosonExpFun (cutoffPrimes F f) k) *
        bosonExpFun (cutoffPrimes F g) k)
      (Complex.exp (∑ p ∈ F, star (f p) * g p)) := by
  have hg_sum : ∀ p : F, Summable (fun n : ℕ ↦ ‖(star (f p.1) * g p.1) ^ n / (n.factorial : ℂ)‖) :=
    fun p ↦ (NormedSpace.expSeries_div_hasSum_exp ‖star (f p.1) * g p.1‖).summable.congr
      fun n ↦ by simp [norm_pow]
  have hpi := hasSum_pi_prod_of_summable_norm F
    (fun p n ↦ (star (f p.1) * g p.1) ^ n / (n.factorial : ℂ)) hg_sum
  have hexp : (∏ p : F, ∑' n : ℕ, (star (f p.1) * g p.1) ^ n / (n.factorial : ℂ)) =
      Complex.exp (∑ p ∈ F, star (f p) * g p) := by
    rw [Complex.exp_sum, ← Finset.prod_coe_sort F (fun p ↦ Complex.exp (star (f p) * g p))]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.expSeries_div_hasSum_exp (star (f p.1) * g p.1)).tsum_eq
  rw [hexp] at hpi
  have hterm : (fun e : F → ℕ ↦
      star (bosonExpFun (cutoffPrimes F f) (primeProd F e)) *
        bosonExpFun (cutoffPrimes F g) (primeProd F e)) =
      fun e : F → ℕ ↦ ∏ p : F, (star (f p.1) * g p.1) ^ e p / ((e p).factorial : ℂ) := by
    ext e
    rw [bosonExpFun_cutoff_primeProd, bosonExpFun_cutoff_primeProd, star_prod,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    have hpos : (0 : ℝ) < (e p).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
    rw [star_div₀, star_pow, Complex.star_def, Complex.conj_ofReal, div_mul_div_comm, ← mul_pow,
      ← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le]; push_cast; rfl
  have hsupp : ∀ k ∉ Set.range (primeProd F),
      star (bosonExpFun (cutoffPrimes F f) k) * bosonExpFun (cutoffPrimes F g) k = 0 :=
    fun k hk ↦ by simp [bosonExpFun_cutoff_eq_zero_of_notMem_range F g hk]
  rw [← (primeProd_injective F).hasSum_iff hsupp]
  change HasSum (fun e : F → ℕ ↦ star (bosonExpFun (cutoffPrimes F f) (primeProd F e)) *
      bosonExpFun (cutoffPrimes F g) (primeProd F e)) _
  rw [hterm]
  exact hpi

private theorem hasSum_norm_sq_bosonExpFun_cutoff (F : Finset Nat.Primes)
    (f : lp (fun _ : Nat.Primes ↦ ℂ) 2) :
    HasSum (fun k : ℕ+ ↦ ‖bosonExpFun (cutoffPrimes F f) k‖ ^ 2)
      (Real.exp (∑ p ∈ F, ‖f p‖ ^ 2)) := by
  have hre := Complex.reCLM.hasSum (hasSum_inner_bosonExpFun_cutoff F f f)
  have hfun : (fun k : ℕ+ ↦ Complex.reCLM (star (bosonExpFun (cutoffPrimes F f) k) *
      bosonExpFun (cutoffPrimes F f) k)) =
      fun k : ℕ+ ↦ ‖bosonExpFun (cutoffPrimes F f) k‖ ^ 2 := funext fun k ↦ by
    rw [Complex.reCLM_apply, Complex.star_def, mul_comm, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hrhs : Complex.reCLM (Complex.exp (∑ p ∈ F, star (f p) * f p)) =
      Real.exp (∑ p ∈ F, ‖f p‖ ^ 2) := by
    have hsum_re : (∑ p ∈ F, star (f p) * f p) = ((∑ p ∈ F, ‖f p‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [Complex.reCLM_apply, hsum_re, Complex.exp_ofReal_re]
  rwa [hfun, hrhs] at hre

private theorem sum_norm_sq_bosonExpFun_le (f : lp (fun _ : Nat.Primes ↦ ℂ) 2) (u : Finset ℕ+) :
    ∑ k ∈ u, ‖bosonExpFun f k‖ ^ 2 ≤ Real.exp (‖f‖ ^ 2) := by
  let F : Finset Nat.Primes := u.biUnion primeFactorFinset
  have hle_u : ∑ k ∈ u, ‖bosonExpFun f k‖ ^ 2 =
      ∑ k ∈ u, ‖bosonExpFun (cutoffPrimes F f) k‖ ^ 2 :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [bosonExpFun_eq_cutoff_of_subset F f (Finset.subset_biUnion_of_mem primeFactorFinset hk)]
  rw [hle_u]
  have hreal := hasSum_norm_sq_bosonExpFun_cutoff F f
  have h1 := hreal.summable.sum_le_tsum u (fun _ _ ↦ sq_nonneg _)
  rw [hreal.tsum_eq] at h1
  refine h1.trans (Real.exp_le_exp.mpr ?_)
  have hnorm_f := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) f
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hnorm_f
  rw [hnorm_f]
  exact (summable_lp_norm_sq f).sum_le_tsum F (fun _ _ ↦ sq_nonneg _)

/-- Coherent vector in `BosonFock` associated with $f \in \ell^2(\mathrm{Primes}, \mathbb{C})$,
whose $k$-th amplitude is $\prod_{p \mid k} f(p)^{a_p(k)} / x_k$. -/
noncomputable def bosonExpVec (f : lp (fun _ : Nat.Primes ↦ ℂ) 2) : BosonFock :=
  ⟨bosonExpFun f, by
    apply memℓp_gen
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    exact summable_of_sum_le (fun _ ↦ sq_nonneg _) (sum_norm_sq_bosonExpFun_le f)⟩

@[simp]
theorem bosonExpVec_apply (f : lp (fun _ : Nat.Primes ↦ ℂ) 2) (k : ℕ+) :
    bosonExpVec f k = (∏ p ∈ primeFactorFinset k, f p ^ primeExp p k) / (factWeight k : ℂ) :=
  rfl

private theorem tendsto_cutoffPrimes (f : lp (fun _ : Nat.Primes ↦ ℂ) 2) :
    Tendsto (fun F : Finset Nat.Primes ↦ cutoffPrimes F f) atTop (𝓝 f) := by
  have hsum : HasSum (fun p : Nat.Primes ↦ lp.single (E := fun _ : Nat.Primes ↦ ℂ) 2 p (f p)) f :=
    lp.hasSum_single (by simp : (2 : ℝ≥0∞) ≠ ∞) f
  refine hsum.congr fun F ↦ ?_
  ext p; rw [lp.coeFn_sum, Finset.sum_apply]
  change (∑ q ∈ F, (lp.single (E := fun _ : Nat.Primes ↦ ℂ) 2 q (f q)) p) =
    if p ∈ F then f p else 0
  by_cases hp : p ∈ F
  · rw [ite_eq_left hp]
    have hcongr : (∑ q ∈ F, (lp.single (E := fun _ : Nat.Primes ↦ ℂ) 2 q (f q)) p) =
        ∑ q ∈ F, if q = p then f q else 0 :=
      Finset.sum_congr rfl fun q _ ↦ by rw [lp.single_apply]; split_ifs with h <;> simp [h]
    rw [hcongr, Finset.sum_ite_eq', ite_eq_left hp]
  · rw [ite_eq_right hp]
    refine Finset.sum_eq_zero fun q hq ↦ ?_
    have hqp : q ≠ p := fun heq ↦ hp (heq ▸ hq)
    have hsing : (lp.single (E := fun _ : Nat.Primes ↦ ℂ) 2 q (f q)) p = 0 := by
      rw [lp.single_apply]
      exact Pi.single_eq_of_ne (M := fun _ : Nat.Primes ↦ ℂ) hqp.symm (f q)
    exact hsing

private theorem tendsto_bosonExpVec_cutoff (f : lp (fun _ : Nat.Primes ↦ ℂ) 2) :
    Tendsto (fun F : Finset Nat.Primes ↦ bosonExpVec (cutoffPrimes F f)) atTop
      (𝓝 (bosonExpVec f)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hf2 := summable_lp_norm_sq f
  have hnorm_f := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) f
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hnorm_f
  have hexp_tend : Tendsto (fun F : Finset Nat.Primes ↦
      Real.exp (‖f‖ ^ 2) - Real.exp (∑ p ∈ F, ‖f p‖ ^ 2)) atTop (𝓝 0) := by
    have ht : Tendsto (fun F : Finset Nat.Primes ↦ ∑ p ∈ F, ‖f p‖ ^ 2) atTop (𝓝 (‖f‖ ^ 2)) := by
      rw [hnorm_f]; exact hf2.hasSum
    have hsub : Tendsto (fun F : Finset Nat.Primes ↦
        Real.exp (‖f‖ ^ 2) - Real.exp (∑ p ∈ F, ‖f p‖ ^ 2)) atTop
        (𝓝 (Real.exp (‖f‖ ^ 2) - Real.exp (‖f‖ ^ 2))) :=
      tendsto_const_nhds.sub ((Real.continuous_exp.tendsto (‖f‖ ^ 2)).comp ht)
    rwa [sub_self] at hsub
  obtain ⟨F₀, hF₀⟩ := (Metric.tendsto_atTop.mp hexp_tend) (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨F₀, fun F hF ↦ ?_⟩
  have hdist := hF₀ F hF; rw [Real.dist_eq, sub_zero] at hdist
  have hnorm_sq_le : ‖bosonExpVec f‖ ^ 2 ≤ Real.exp (‖f‖ ^ 2) := by
    have hb := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (bosonExpVec f)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hb
    rw [hb]; exact Real.tsum_le_of_sum_le (fun _ ↦ sq_nonneg _) (sum_norm_sq_bosonExpFun_le f)
  have hnorm_cut : ‖bosonExpVec (cutoffPrimes F f)‖ ^ 2 = Real.exp (∑ p ∈ F, ‖f p‖ ^ 2) := by
    have hb := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
      (bosonExpVec (cutoffPrimes F f))
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hb
    rw [hb]; exact (hasSum_norm_sq_bosonExpFun_cutoff F f).tsum_eq
  have hinner_eq : ⟪bosonExpVec f, bosonExpVec (cutoffPrimes F f)⟫_ℂ =
      ((‖bosonExpVec (cutoffPrimes F f)‖ ^ 2 : ℝ) : ℂ) := by
    have hself : ⟪bosonExpVec (cutoffPrimes F f), bosonExpVec (cutoffPrimes F f)⟫_ℂ =
        ((‖bosonExpVec (cutoffPrimes F f)‖ ^ 2 : ℝ) : ℂ) := by
      simp
    rw [← hself, lp.inner_eq_tsum, lp.inner_eq_tsum]
    refine tsum_congr fun k ↦ ?_
    by_cases hk : k ∈ Set.range (primeProd F)
    · rw [mem_range_primeProd_iff] at hk
      rw [bosonExpVec_apply, bosonExpVec_apply, ← bosonExpFun, ← bosonExpFun,
        bosonExpFun_eq_cutoff_of_subset F f hk]
    · have h0 : bosonExpVec (cutoffPrimes F f) k = 0 :=
        bosonExpFun_cutoff_eq_zero_of_notMem_range F f hk
      rw [h0, inner_zero_right, inner_zero_left]
  have hdiff_sq : ‖bosonExpVec (cutoffPrimes F f) - bosonExpVec f‖ ^ 2 =
      ‖bosonExpVec f‖ ^ 2 - Real.exp (∑ p ∈ F, ‖f p‖ ^ 2) := by
    have h1 : ⟪bosonExpVec (cutoffPrimes F f), bosonExpVec (cutoffPrimes F f)⟫_ℂ =
        ((‖bosonExpVec (cutoffPrimes F f)‖ ^ 2 : ℝ) : ℂ) := by
      simp
    have h2 : ⟪bosonExpVec f, bosonExpVec f⟫_ℂ = ((‖bosonExpVec f‖ ^ 2 : ℝ) : ℂ) := by
      simp
    rw [norm_sub_rev, ← inner_self_eq_norm_sq (𝕜 := ℂ), RCLike.re_to_complex, inner_sub_left,
      inner_sub_right, inner_sub_right, ← inner_conj_symm (bosonExpVec (cutoffPrimes F f)),
      hinner_eq, h1, h2]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.conj_ofReal]
    rw [hnorm_cut]; ring
  have hnonneg : 0 ≤ Real.exp (‖f‖ ^ 2) - Real.exp (∑ p ∈ F, ‖f p‖ ^ 2) := by
    rw [sub_nonneg, Real.exp_le_exp, hnorm_f]
    exact hf2.sum_le_tsum F (fun _ _ ↦ sq_nonneg _)
  rw [abs_of_nonneg hnonneg] at hdist
  have hlt : ‖bosonExpVec (cutoffPrimes F f) - bosonExpVec f‖ ^ 2 < ε ^ 2 := by linarith
  rw [dist_eq_norm]; exact lt_of_pow_lt_pow_left₀ 2 hε.le hlt

/-- Reproducing-kernel inner product
$\langle \mathrm{bosonExpVec}(f), \mathrm{bosonExpVec}(g)\rangle = \exp\langle f, g\rangle$. -/
@[simp]
theorem inner_bosonExpVec (f g : lp (fun _ : Nat.Primes ↦ ℂ) 2) :
    ⟪bosonExpVec f, bosonExpVec g⟫_ℂ = Complex.exp ⟪f, g⟫_ℂ := by
  have hcut : ∀ F : Finset Nat.Primes,
      ⟪bosonExpVec (cutoffPrimes F f), bosonExpVec (cutoffPrimes F g)⟫_ℂ =
        Complex.exp ⟪cutoffPrimes F f, cutoffPrimes F g⟫_ℂ := fun F ↦ by
    have hsum := hasSum_inner_bosonExpFun_cutoff F f g
    rw [lp.inner_eq_tsum]
    have h1 : (∑' k : ℕ+, ⟪bosonExpVec (cutoffPrimes F f) k, bosonExpVec (cutoffPrimes F g) k⟫_ℂ) =
        Complex.exp (∑ p ∈ F, star (f p) * g p) :=
      hsum.tsum_eq.symm ▸ tsum_congr fun k ↦ by
        rw [RCLike.inner_apply, mul_comm, starRingEnd_apply]; rfl
    have h2 : ⟪cutoffPrimes F f, cutoffPrimes F g⟫_ℂ = ∑ p ∈ F, star (f p) * g p := by
      rw [lp.inner_eq_tsum, tsum_eq_sum (s := F) (fun p hp ↦ by
        have hgp : cutoffPrimes F g p = 0 := ite_eq_right hp; simp [hgp])]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hfp : cutoffPrimes F f p = f p := ite_eq_left hp
      have hgp : cutoffPrimes F g p = g p := ite_eq_left hp
      rw [RCLike.inner_apply, hfp, hgp, mul_comm, starRingEnd_apply]
    rw [h1, h2]
  have hlhs : Tendsto (fun F : Finset Nat.Primes ↦
      ⟪bosonExpVec (cutoffPrimes F f), bosonExpVec (cutoffPrimes F g)⟫_ℂ) atTop
      (𝓝 ⟪bosonExpVec f, bosonExpVec g⟫_ℂ) :=
    (tendsto_bosonExpVec_cutoff f).inner (tendsto_bosonExpVec_cutoff g)
  have hrhs : Tendsto (fun F : Finset Nat.Primes ↦
      Complex.exp ⟪cutoffPrimes F f, cutoffPrimes F g⟫_ℂ) atTop
      (𝓝 (Complex.exp ⟪f, g⟫_ℂ)) :=
    Complex.continuous_exp.tendsto _ |>.comp
      ((tendsto_cutoffPrimes f).inner (tendsto_cutoffPrimes g))
  exact tendsto_nhds_unique (hlhs.congr hcut) hrhs

private theorem eq_zero_of_summable_norm_of_hasSum_real_pow {a : ℕ → ℂ}
    (ha_sum : Summable (fun k : ℕ ↦ ‖a k‖))
    (hsum : ∀ t : ℝ, HasSum (fun k : ℕ ↦ a k * (t : ℂ) ^ k) 0) (m : ℕ) : a m = 0 := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    have htsum : ∀ t : ℝ, t ≠ 0 → ∑' j : ℕ, a (j + m) * (t : ℂ) ^ j = 0 := fun t ht ↦ by
      have hsplit := (hasSum_nat_add_iff' m).mpr (hsum t)
      rw [Finset.sum_eq_zero fun i hi ↦ by rw [ih i (Finset.mem_range.mp hi), zero_mul],
        sub_zero] at hsplit
      have hpow_ne : ((t : ℂ) ^ m) ≠ 0 := pow_ne_zero m (Complex.ofReal_ne_zero.mpr ht)
      have hmul := hsplit.mul_right (((t : ℂ) ^ m)⁻¹)
      rw [zero_mul] at hmul
      refine (hmul.congr_fun fun j ↦ ?_).tsum_eq
      rw [pow_add, mul_assoc, mul_assoc, mul_inv_cancel₀ hpow_ne, mul_one]
    have htail_sum : Summable (fun j : ℕ ↦ ‖a (j + 1 + m)‖) :=
      ((summable_nat_add_iff (m + 1)).mpr ha_sum).congr fun j ↦
        congrArg (fun k ↦ ‖a k‖) (by omega)
    let C : ℝ := ∑' j : ℕ, ‖a (j + 1 + m)‖
    have hle : ∀ t : ℝ, 0 < t → t < 1 → ‖a m‖ ≤ t * C := fun t ht0 ht1 ↦ by
      have h0 := htsum t ht0.ne'
      have hsum_j : Summable (fun j : ℕ ↦ a (j + m) * (t : ℂ) ^ j) :=
        Summable.of_norm_bounded ((summable_nat_add_iff m).mpr ha_sum) fun j ↦ by
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0.le]
          exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ ht0.le ht1.le)
      rw [hsum_j.tsum_eq_zero_add] at h0
      simp only [Nat.zero_add, pow_zero, mul_one] at h0
      have ham : a m = -∑' j : ℕ, a (j + 1 + m) * (t : ℂ) ^ (j + 1) :=
        eq_neg_of_add_eq_zero_left h0
      have hbound : ∀ j : ℕ, ‖a (j + 1 + m) * (t : ℂ) ^ (j + 1)‖ ≤ t * ‖a (j + 1 + m)‖ :=
        fun j ↦ by
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0.le, pow_succ',
            mul_left_comm]
          exact mul_le_mul_of_nonneg_left
            (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ ht0.le ht1.le)) ht0.le
      have hshift_sum : Summable (fun j : ℕ ↦ ‖a (j + 1 + m) * (t : ℂ) ^ (j + 1)‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound (htail_sum.mul_left t)
      calc
        ‖a m‖ = ‖∑' j : ℕ, a (j + 1 + m) * (t : ℂ) ^ (j + 1)‖ := by rw [ham, norm_neg]
        _ ≤ ∑' j : ℕ, ‖a (j + 1 + m) * (t : ℂ) ^ (j + 1)‖ := norm_tsum_le_tsum_norm hshift_sum
        _ ≤ ∑' j : ℕ, t * ‖a (j + 1 + m)‖ :=
          Summable.tsum_le_tsum hbound hshift_sum (htail_sum.mul_left t)
        _ = t * C := tsum_mul_left
    have htend : Tendsto (fun t : ℝ ↦ t * C) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ ↦ t * C) (𝓝 0) (𝓝 (0 * C)) :=
        (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mul_const C
      rw [zero_mul] at h1
      exact tendsto_nhdsWithin_of_tendsto_nhds h1
    exact norm_le_zero_iff.mp <| le_of_tendsto_of_tendsto tendsto_const_nhds htend
      (Filter.Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ hle t ht.1 ht.2)

private theorem mul_le_add_sq_div_two (a b : ℝ) : a * b ≤ (a ^ 2 + b ^ 2) / 2 := by
  linarith [sq_nonneg (a - b)]

private theorem eq_zero_of_forall_hasSum_fin_prod (n : ℕ)
    (w : (Fin n → ℕ) → ℂ) (hw : Summable (fun e : Fin n → ℕ ↦ ‖w e‖ ^ 2))
    (hsum : ∀ z : Fin n → ℂ,
      HasSum (fun e : Fin n → ℕ ↦
        w e * ∏ i : Fin n, z i ^ e i / (Real.sqrt ((e i).factorial : ℝ) : ℂ)) 0)
    (e : Fin n → ℕ) : w e = 0 := by
  induction n with
  | zero =>
    have hz := hsum Fin.elim0
    simp only [Fin.prod_univ_zero, mul_one] at hz
    have hft := (hasSum_fintype w).unique hz
    rw [Fintype.sum_unique] at hft
    let e0 : Fin 0 → ℕ := fun _ ↦ 0
    exact (congrArg w (Subsingleton.elim e _)).trans hft
  | succ n ih =>
    let E := piFinZeroEquiv n
    have he_eq : e = E.symm (E e) := (E.left_inv e).symm
    rw [he_eq]
    generalize E e = z₀
    rcases z₀ with ⟨m₀, e₀⟩
    have hw_prod : Summable (fun z : ℕ × (Fin n → ℕ) ↦ ‖w (E.symm z)‖ ^ 2) :=
      E.symm.summable_iff.mpr hw
    have hFsum_of : ∀ zF : Fin n → ℂ,
        Summable (fun z : ℕ × (Fin n → ℕ) ↦
          ‖((Real.sqrt (z.1.factorial : ℝ))⁻¹ : ℂ) * w (E.symm z) *
            (∏ i : Fin n, zF i ^ z.2 i / (Real.sqrt ((z.2 i).factorial : ℝ) : ℂ))‖) :=
      fun zF ↦ by
        have hexp_t : Summable (fun m : ℕ ↦ (1 : ℝ) / (m.factorial : ℝ)) :=
          (NormedSpace.expSeries_div_hasSum_exp (1 : ℝ)).summable.congr fun m ↦ by simp
        have hgF : ∀ i : Fin n,
            Summable (fun m : ℕ ↦ ‖(‖zF i‖ ^ 2) ^ m / (m.factorial : ℝ)‖) :=
          fun i ↦ (NormedSpace.expSeries_div_hasSum_exp (‖zF i‖ ^ 2)).summable.congr
            fun m ↦ by simp [norm_pow]
        obtain ⟨_, hpiF⟩ := hasSum_fin_prod_of_summable_norm n
          (fun i m ↦ (‖zF i‖ ^ 2) ^ m / (m.factorial : ℝ)) hgF
        have hpiF' : Summable (fun e' : Fin n → ℕ ↦
            ∏ i : Fin n, (‖zF i‖ ^ 2) ^ e' i / ((e' i).factorial : ℝ)) :=
          hpiF.congr fun e' ↦ Real.norm_of_nonneg (Finset.prod_nonneg fun i _ ↦
            div_nonneg (pow_nonneg (sq_nonneg _) _) (Nat.cast_nonneg _))
        have hprod2 : Summable (fun z : ℕ × (Fin n → ℕ) ↦
            ((1 : ℝ) / (z.1.factorial : ℝ)) *
              ∏ i : Fin n, (‖zF i‖ ^ 2) ^ z.2 i / ((z.2 i).factorial : ℝ)) :=
          summable_mul_of_nonneg hexp_t hpiF'
            (fun z ↦ div_nonneg zero_le_one (Nat.cast_nonneg _))
            (fun z ↦ Finset.prod_nonneg fun i _ ↦
              div_nonneg (pow_nonneg (sq_nonneg _) _) (Nat.cast_nonneg _))
        have hdom : Summable (fun z : ℕ × (Fin n → ℕ) ↦
            (‖w (E.symm z)‖ ^ 2 + ((1 : ℝ) / (z.1.factorial : ℝ)) *
              ∏ i : Fin n, (‖zF i‖ ^ 2) ^ z.2 i / ((z.2 i).factorial : ℝ)) / 2) :=
          ((hw_prod.add hprod2).div_const 2).congr fun z ↦ rfl
        refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun z ↦ ?_) hdom
        have hB2 : ((Real.sqrt (z.1.factorial : ℝ))⁻¹ *
            ‖∏ i : Fin n, zF i ^ z.2 i / (Real.sqrt ((z.2 i).factorial : ℝ) : ℂ)‖) ^ 2 =
            ((1 : ℝ) / (z.1.factorial : ℝ)) *
              ∏ i : Fin n, (‖zF i‖ ^ 2) ^ z.2 i / ((z.2 i).factorial : ℝ) := by
          rw [mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _), one_div, norm_prod,
            ← Finset.prod_pow]
          congr 1
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
            div_pow, ← pow_mul, mul_comm (z.2 i) 2, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]
        have hnorm_eq : ‖((Real.sqrt (z.1.factorial : ℝ))⁻¹ : ℂ) * w (E.symm z) *
            (∏ i : Fin n, zF i ^ z.2 i / (Real.sqrt ((z.2 i).factorial : ℝ) : ℂ))‖ =
            ‖w (E.symm z)‖ * ((Real.sqrt (z.1.factorial : ℝ))⁻¹ *
              ‖∏ i : Fin n, zF i ^ z.2 i / (Real.sqrt ((z.2 i).factorial : ℝ) : ℂ)‖) := by
          rw [norm_mul, norm_mul, norm_inv, Complex.norm_real,
            Real.norm_of_nonneg (Real.sqrt_nonneg _)]; ring
        rw [hnorm_eq]
        exact (mul_le_add_sq_div_two _ _).trans_eq (by rw [hB2])
    have hcoeff : ∀ (zF : Fin n → ℂ) (k : ℕ),
        HasSum (fun e' : Fin n → ℕ ↦
          w (E.symm (k, e')) *
            ∏ i : Fin n, zF i ^ e' i / (Real.sqrt ((e' i).factorial : ℝ) : ℂ)) 0 := by
      intro zF k
      let Fterm : ℕ × (Fin n → ℕ) → ℂ := fun z ↦
        ((Real.sqrt (z.1.factorial : ℝ))⁻¹ : ℂ) * w (E.symm z) *
          (∏ i : Fin n, zF i ^ z.2 i / (Real.sqrt ((z.2 i).factorial : ℝ) : ℂ))
      have hFnorm : Summable (fun z ↦ ‖Fterm z‖) := hFsum_of zF
      have hFsum : Summable Fterm := Summable.of_norm hFnorm
      have hfib_sum : ∀ m : ℕ, Summable (fun e' : Fin n → ℕ ↦ Fterm (m, e')) :=
        fun m ↦ hFsum.comp_injective (fun a b h ↦ (Prod.mk.inj h).2)
      let a : ℕ → ℂ := fun m ↦ ∑' e' : Fin n → ℕ, Fterm (m, e')
      have ha_norm : Summable (fun m : ℕ ↦ ‖a m‖) := by
        have h1 : Summable (fun m : ℕ ↦ ∑' e' : Fin n → ℕ, ‖Fterm (m, e')‖) :=
          ((Equiv.sigmaEquivProd ℕ (Fin n → ℕ)).summable_iff.mpr hFnorm).sigma'
            (fun m ↦ hFnorm.comp_injective (fun a b h ↦ (Prod.mk.inj h).2))
        refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) h1
        exact norm_tsum_le_tsum_norm ((hfib_sum m).norm)
      have ha_pow : ∀ t : ℝ, HasSum (fun m : ℕ ↦ a m * (t : ℂ) ^ m) 0 := fun t ↦ by
        have hzIns := E.symm.hasSum_iff.mpr (hsum (Fin.cons (α := fun _ ↦ ℂ) (t : ℂ) zF))
        have hzIns' : HasSum (fun z : ℕ × (Fin n → ℕ) ↦ Fterm z * (t : ℂ) ^ z.1) 0 := by
          refine hzIns.congr_fun fun z ↦ ?_
          change Fterm z * (t : ℂ) ^ z.1 = w (E.symm z) *
            ∏ i : Fin (n + 1), Fin.cons (α := fun _ ↦ ℂ) (t : ℂ) zF i ^
              (Fin.cons (α := fun _ ↦ ℕ) z.1 z.2 i) /
              (Real.sqrt ((Fin.cons (α := fun _ ↦ ℕ) z.1 z.2 i).factorial : ℝ) : ℂ)
          rw [Fin.prod_univ_succ]
          simp only [Fterm, E, piFinZeroEquiv, Fin.cons_zero, Fin.cons_succ, div_eq_mul_inv]
          ring
        exact hzIns'.prod_fiberwise (fun m ↦ (hfib_sum m).hasSum.mul_right ((t : ℂ) ^ m))
      have hak0 := eq_zero_of_summable_norm_of_hasSum_real_pow ha_norm ha_pow k
      have hne : ((Real.sqrt (k.factorial : ℝ))⁻¹ : ℂ) ≠ 0 := by
        exact_mod_cast inv_ne_zero
          (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos k))).ne'
      have hsum_k := (hfib_sum k).hasSum
      have hmul_k : HasSum (fun e' : Fin n → ℕ ↦ ((Real.sqrt (k.factorial : ℝ))⁻¹ : ℂ) *
          (w (E.symm (k, e')) *
            ∏ i : Fin n, zF i ^ e' i / (Real.sqrt ((e' i).factorial : ℝ) : ℂ)))
          (((Real.sqrt (k.factorial : ℝ))⁻¹ : ℂ) * 0) := by
        rw [mul_zero, ← hak0]
        refine hsum_k.congr_fun fun e' ↦ ?_
        simp only [Fterm]; ring
      exact (hasSum_mul_left_iff hne).mp hmul_k
    have hw_slice : Summable (fun e' : Fin n → ℕ ↦ ‖w (E.symm (m₀, e'))‖ ^ 2) :=
      hw_prod.comp_injective (fun a b h ↦ (Prod.mk.inj h).2)
    exact ih (fun e' ↦ w (E.symm (m₀, e'))) hw_slice (fun zF ↦ hcoeff zF m₀) e₀

private theorem eq_zero_of_forall_hasSum_pi_prod (F : Finset Nat.Primes)
    (w : (F → ℕ) → ℂ) (hw : Summable (fun e : F → ℕ ↦ ‖w e‖ ^ 2))
    (hsum : ∀ z : F → ℂ,
      HasSum (fun e : F → ℕ ↦
        w e * ∏ p : F, z p ^ e p / (Real.sqrt ((e p).factorial : ℝ) : ℂ)) 0)
    (e : F → ℕ) : w e = 0 := by
  have hw' : Summable (fun e' : Fin F.card → ℕ ↦ ‖w ((piFinEquiv F).symm e')‖ ^ 2) :=
    (piFinEquiv F).symm.summable_iff.mpr hw
  have hsum' : ∀ z' : Fin F.card → ℂ,
      HasSum (fun e' : Fin F.card → ℕ ↦
        w ((piFinEquiv F).symm e') *
          ∏ i : Fin F.card, z' i ^ e' i / (Real.sqrt ((e' i).factorial : ℝ) : ℂ)) 0 :=
    fun z' ↦ by
      have hz := (piFinEquiv F).symm.hasSum_iff.mpr (hsum (fun p ↦ z' (F.equivFin p)))
      refine hz.congr_fun fun e' ↦ ?_
      congr 1
      exact (Fintype.prod_equiv F.equivFin
        (fun p ↦ z' (F.equivFin p) ^ ((piFinEquiv F).symm e' p) /
          (Real.sqrt (((piFinEquiv F).symm e' p).factorial : ℝ) : ℂ))
        (fun i ↦ z' i ^ e' i / (Real.sqrt ((e' i).factorial : ℝ) : ℂ))
        (fun p ↦ rfl)).symm
  have h0 := eq_zero_of_forall_hasSum_fin_prod F.card (fun e' ↦ w ((piFinEquiv F).symm e'))
    hw' hsum' (piFinEquiv F e)
  simpa [piFinEquiv] using h0

private theorem memℓp_of_finset_fun (F : Finset Nat.Primes) (z : F → ℂ) :
    Memℓp (fun p : Nat.Primes ↦ if h : p ∈ F then z ⟨p, h⟩ else 0) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  exact summable_of_ne_finset_zero (s := F) fun p hp ↦ by simp [dite_eq_right hp]

/-- Density of the linear span of coherent vectors `{bosonExpVec f}` in `BosonFock`. -/
theorem dense_span_range_bosonExpVec :
    Dense (Submodule.span ℂ (Set.range bosonExpVec) : Set BosonFock) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, ← Submodule.orthogonal_eq_bot_iff,
    Submodule.eq_bot_iff]
  intro v hv
  ext k₀; rw [lp.coeFn_zero, Pi.zero_apply]
  let F : Finset Nat.Primes := primeFactorFinset k₀
  have hw : Summable (fun e : F → ℕ ↦ ‖star (v (primeProd F e))‖ ^ 2) :=
    ((summable_lp_norm_sq v).comp_injective (primeProd_injective F)).congr fun _ ↦ by simp
  have hsum : ∀ z : F → ℂ, HasSum (fun e : F → ℕ ↦
      star (v (primeProd F e)) *
        ∏ p : F, z p ^ e p / (Real.sqrt ((e p).factorial : ℝ) : ℂ)) 0 := fun z ↦ by
    let f : lp (fun _ : Nat.Primes ↦ ℂ) 2 :=
      ⟨fun p : Nat.Primes ↦ if h : p ∈ F then z ⟨p, h⟩ else 0, memℓp_of_finset_fun F z⟩
    have hf_cut : cutoffPrimes F f = f := by
      ext p
      change (if p ∈ F then (if h : p ∈ F then z ⟨p, h⟩ else 0) else 0) =
        if h : p ∈ F then z ⟨p, h⟩ else 0
      split_ifs <;> rfl
    have hinner0 : ⟪v, bosonExpVec f⟫_ℂ = 0 := by
      have hmem : bosonExpVec f ∈ (Submodule.span ℂ (Set.range bosonExpVec)).topologicalClosure :=
        Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨f, rfl⟩)
      simpa [inner_conj_symm] using (Submodule.mem_orthogonal' _ v).mp hv (bosonExpVec f) hmem
    have hs := lp.hasSum_inner (𝕜 := ℂ) v (bosonExpVec f)
    rw [hinner0] at hs
    have hsupp : ∀ k ∉ Set.range (primeProd F), ⟪v k, bosonExpVec f k⟫_ℂ = 0 := fun k hk ↦ by
      have h0 : bosonExpVec f k = 0 := by
        rw [← hf_cut]; exact bosonExpFun_cutoff_eq_zero_of_notMem_range F f hk
      rw [h0, inner_zero_right]
    rw [← (primeProd_injective F).hasSum_iff hsupp] at hs
    refine hs.congr_fun fun e ↦ ?_
    have h1 : bosonExpVec f (primeProd F e) =
        ∏ p : F, z p ^ e p / (Real.sqrt ((e p).factorial : ℝ) : ℂ) := by
      rw [← hf_cut]
      change bosonExpFun (cutoffPrimes F f) (primeProd F e) = _
      rw [bosonExpFun_cutoff_primeProd]
      exact Finset.prod_congr rfl fun p _ ↦ by simp [f]
    change star (v (primeProd F e)) *
        (∏ p : F, z p ^ e p / (Real.sqrt ((e p).factorial : ℝ) : ℂ)) =
      ⟪v (primeProd F e), bosonExpVec f (primeProd F e)⟫_ℂ
    rw [RCLike.inner_apply, h1, mul_comm, starRingEnd_apply]
  have h0 := eq_zero_of_forall_hasSum_pi_prod F (fun e ↦ star (v (primeProd F e))) hw hsum
    (fun p : F ↦ primeExp p.1 k₀)
  have he_prod : primeProd F (fun p : F ↦ primeExp p.1 k₀) = k₀ := by
    rw [primeProd, Finset.prod_coe_sort F (fun p : Nat.Primes ↦ (p : ℕ+) ^ primeExp p k₀),
      prod_primeExp_eq_self]
  rw [he_prod, star_eq_zero] at h0
  exact h0

/-- Linear combination map sending finitely supported coefficients to linear combinations of
coherent vectors in `BosonFock`. -/
noncomputable def bosonExpCombo :
    (lp (fun _ : Nat.Primes ↦ ℂ) 2 →₀ ℂ) →ₗ[ℂ] BosonFock :=
  Finsupp.linearCombination ℂ bosonExpVec

/-- Linear combination map sending finitely supported coefficients to linear combinations of
coherent vectors in the symmetric Fock space. -/
noncomputable def symExpCombo :
    (lp (fun _ : Nat.Primes ↦ ℂ) 2 →₀ ℂ) →ₗ[ℂ]
      SymmetricFock.SymFock (lp (fun _ : Nat.Primes ↦ ℂ) 2) :=
  Finsupp.linearCombination ℂ
    (SymmetricFock.expVec (H := lp (fun _ : Nat.Primes ↦ ℂ) 2))

/-- Isometry between finite linear combinations of coherent vectors in `BosonFock` and in
symmetric Fock space. -/
theorem norm_symExpCombo_eq (α : lp (fun _ : Nat.Primes ↦ ℂ) 2 →₀ ℂ) :
    ‖symExpCombo α‖ = ‖bosonExpCombo α‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← inner_self_eq_norm_sq (𝕜 := ℂ),
    ← inner_self_eq_norm_sq (𝕜 := ℂ)]
  congr 1
  simp only [symExpCombo, bosonExpCombo, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner,
    inner_sum, inner_smul_left, inner_smul_right, SymmetricFock.inner_expVec, inner_bosonExpVec]

/-- Density of the range of `bosonExpCombo` in `BosonFock`. -/
theorem denseRange_bosonExpCombo : DenseRange bosonExpCombo := by
  change Dense (Set.range bosonExpCombo)
  have hrange : Set.range bosonExpCombo =
      (Submodule.span ℂ (Set.range bosonExpVec) : Set BosonFock) := by
    ext x; constructor
    · rintro ⟨α, rfl⟩; rw [bosonExpCombo, Finsupp.linearCombination_apply, Finsupp.sum]
      exact Submodule.sum_mem _ fun f _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨f, rfl⟩)
    · intro hx; obtain ⟨α, hα⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx
      exact ⟨α, by rw [bosonExpCombo, Finsupp.linearCombination_apply, ← hα]⟩
  rw [hrange]; exact dense_span_range_bosonExpVec

/-- Density of the range of `symExpCombo` in the symmetric Fock space. -/
theorem denseRange_symExpCombo : DenseRange symExpCombo := by
  change Dense (Set.range symExpCombo)
  have hrange : Set.range symExpCombo =
      (Submodule.span ℂ (Set.range (SymmetricFock.expVec (H := lp (fun _ : Nat.Primes ↦ ℂ) 2))) :
        Set (SymmetricFock.SymFock (lp (fun _ : Nat.Primes ↦ ℂ) 2))) := by
    ext x; constructor
    · rintro ⟨α, rfl⟩; rw [symExpCombo, Finsupp.linearCombination_apply, Finsupp.sum]
      exact Submodule.sum_mem _ fun f _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨f, rfl⟩)
    · intro hx; obtain ⟨α, hα⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx
      exact ⟨α, by rw [symExpCombo, Finsupp.linearCombination_apply, ← hα]⟩
  rw [hrange]; exact SymmetricFock.dense_span_range_expVec

/-- Forward linear isometry from `BosonFock` to the symmetric Fock space over
$\ell^2(\mathrm{Primes}, \mathbb{C})$ extending `bosonExpVec f ↦ SymmetricFock.expVec f`. -/
noncomputable def toSymFockIsometry :
    BosonFock →ₗᵢ[ℂ] SymmetricFock.SymFock (lp (fun _ : Nat.Primes ↦ ℂ) 2) :=
  symExpCombo.extendOfIsometry denseRange_bosonExpCombo norm_symExpCombo_eq

/-- Inverse linear isometry from the symmetric Fock space over $\ell^2(\mathrm{Primes}, \mathbb{C})$
to `BosonFock` extending `SymmetricFock.expVec f ↦ bosonExpVec f`. -/
noncomputable def ofSymFockIsometry :
    SymmetricFock.SymFock (lp (fun _ : Nat.Primes ↦ ℂ) 2) →ₗᵢ[ℂ] BosonFock :=
  bosonExpCombo.extendOfIsometry denseRange_symExpCombo (fun α ↦ (norm_symExpCombo_eq α).symm)

private theorem toSymFockIsometry_bosonExpVec (f : lp (fun _ : Nat.Primes ↦ ℂ) 2) :
    toSymFockIsometry (bosonExpVec f) = SymmetricFock.expVec f := by
  have hb : bosonExpCombo (Finsupp.single f 1) = bosonExpVec f := by simp [bosonExpCombo]
  have hs : symExpCombo (Finsupp.single f 1) = SymmetricFock.expVec f := by simp [symExpCombo]
  rw [← hb, ← hs]
  exact symExpCombo.extendOfIsometry_eq denseRange_bosonExpCombo norm_symExpCombo_eq
    (Finsupp.single f 1)

private theorem ofSymFockIsometry_expVec (f : lp (fun _ : Nat.Primes ↦ ℂ) 2) :
    ofSymFockIsometry (SymmetricFock.expVec f) = bosonExpVec f := by
  have hb : bosonExpCombo (Finsupp.single f 1) = bosonExpVec f := by simp [bosonExpCombo]
  have hs : symExpCombo (Finsupp.single f 1) = SymmetricFock.expVec f := by simp [symExpCombo]
  rw [← hb, ← hs]
  exact bosonExpCombo.extendOfIsometry_eq denseRange_symExpCombo
    (fun α ↦ (norm_symExpCombo_eq α).symm) (Finsupp.single f 1)

/-- Canonical unitary equivalence $\ell^2(\mathbb{N}_+, \mathbb{C}) \simeq_{\ell i}
\mathcal{F}_s(\ell^2(\mathrm{Primes}, \mathbb{C}))$ identifying the prime-site bosonic Fock space
with the symmetric Fock space over $\ell^2(\mathrm{Primes}, \mathbb{C})$ via coherent vectors. -/
noncomputable def bosonFockSymFockEquiv :
    BosonFock ≃ₗᵢ[ℂ] SymmetricFock.SymFock (lp (fun _ : Nat.Primes ↦ ℂ) 2) :=
  LinearIsometryEquiv.ofLinearIsometry toSymFockIsometry ofSymFockIsometry
    (LinearMap.ext fun Ψ ↦ by
      have hid : toSymFockIsometry.toContinuousLinearMap.comp
          ofSymFockIsometry.toContinuousLinearMap =
          ContinuousLinearMap.id ℂ _ :=
        SymmetricFock.hom_ext_expVec fun f ↦ by
          simp [toSymFockIsometry_bosonExpVec, ofSymFockIsometry_expVec]
      exact DFunLike.congr_fun hid Ψ)
    (LinearMap.ext fun v ↦ by
      have hid : ofSymFockIsometry.toContinuousLinearMap.comp
          toSymFockIsometry.toContinuousLinearMap =
          ContinuousLinearMap.id ℂ _ := by
        refine ContinuousLinearMap.ext fun w ↦ closure_minimal (fun φ hφ ↦ ?_)
          (isClosed_eq (ofSymFockIsometry.toContinuousLinearMap.comp
            toSymFockIsometry.toContinuousLinearMap).continuous continuous_id)
          (dense_span_range_bosonExpVec w)
        refine Submodule.span_induction
          (by rintro _ ⟨f, rfl⟩; simp [toSymFockIsometry_bosonExpVec, ofSymFockIsometry_expVec])
          (by simp)
          (fun x y _ _ hx hy ↦ by
            change ofSymFockIsometry (toSymFockIsometry (x + y)) = x + y
            rw [map_add, map_add]; exact congrArg₂ (· + ·) hx hy)
          (fun c x _ hx ↦ by
            change ofSymFockIsometry (toSymFockIsometry (c • x)) = c • x
            rw [map_smul, map_smul]; exact congrArg (c • ·) hx) hφ
      exact DFunLike.congr_fun hid v)

@[simp]
theorem bosonFockSymFockEquiv_bosonExpVec (f : lp (fun _ : Nat.Primes ↦ ℂ) 2) :
    bosonFockSymFockEquiv (bosonExpVec f) = SymmetricFock.expVec f :=
  toSymFockIsometry_bosonExpVec f

@[simp]
theorem bosonFockSymFockEquiv_ket_one :
    bosonFockSymFockEquiv (ket 1) = SymmetricFock.vacuum := by
  have h0 : bosonExpVec (0 : lp (fun _ : Nat.Primes ↦ ℂ) 2) = ket 1 := by
    ext k; rw [bosonExpVec_apply, ket_apply]
    split_ifs with hk
    · subst hk; simp
    · obtain ⟨p, hp⟩ := PNat.exists_prime_and_dvd hk
      let q : Nat.Primes := ⟨p, hp.1⟩
      have hdvd : (q : ℕ+) ∣ k := hp.2
      rw [← Finset.mul_prod_erase _ _ (mem_primeFactorFinset_iff.mpr hdvd)]
      simp [(primeExp_pos_of_dvd hdvd).ne']
  rw [← h0, bosonFockSymFockEquiv_bosonExpVec, SymmetricFock.expVec_zero_vec]

end Papers.arxiv_2412_05991

end
