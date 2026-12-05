module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Andrews, "Strategies in a misère
   two-player tree search game", arXiv:2411.10502, https://arxiv.org/abs/2411.10502. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2411_10502.PetkovsekNormalForm

/-!
# Nonexistence of Non-Quadratic Hypergeometric Solutions to the Search-Sum Recurrence

Formalizes Proposition 3.7 of Ben Andrews, *Strategies in a misère two-player tree search game*
(`arXiv:2411.10502`), proving that the only hypergeometric solutions to the third-order
inhomogeneous recurrence `x_n = x_{n - 1} + (2 / (n - 2)) * x_{n - 3} + 2` over any
characteristic-zero field are the quadratic family `quadraticRecSeq aStar`.

## Main declarations

- `hypergeometric_searchSumRecurrence_eq_quadratic`: necessity of the quadratic family over any
  characteristic-zero field `K`.
- `hypergeometric_searchSumRecurrence_eq_quadratic_real`: specialization to real sequences.
- `isHypergeometric_searchSumRecurrence_iff`: complete bidirectional characterization of
  hypergeometric solutions of the search-sum recurrence.
- `isHypergeometric_exact_searchSumRecurrence_iff`,
  `isHypergeometric_pos_searchSumRecurrence_iff`: exact (all `n ≥ 3` and all `n ≥ 4` / `n ≥ 1`)
  bidirectional characterizations via downward induction.

## Source correspondence

Formalizes Proposition 3.7 of `arXiv:2411.10502`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_10502

open PaperLib
open scoped Polynomial RatFunc
open Polynomial (X C)

private noncomputable def recPoly {K : Type*} [Field K] : Fin 5 → K[X]
  | 0 => 2 * (X + 2)
  | 1 => -2 * (X + 1)
  | 2 => (X + 1) * (X + 2)
  | 3 => -2 * (X + 1) * (X + 2)
  | 4 => (X + 1) * (X + 2)

private noncomputable def petkovsekPoly {K : Type*} [Field K] (A B : K[X]) (i : Fin 5) : K[X] :=
  recPoly i *
    (∏ j ∈ Finset.range (i : ℕ), A.comp (X + C (j : K))) *
    (∏ j ∈ Finset.Ico (i : ℕ) 4, B.comp (X + C (j : K)))

private lemma petkovsekPoly_expand {K : Type*} [Field K] (A B : K[X]) :
    petkovsekPoly A B 0 = 2 * (X + 2) * B * B.comp (X + 1) * B.comp (X + 2) * B.comp (X + 3) ∧
      petkovsekPoly A B 1 =
        -2 * (X + 1) * A * B.comp (X + 1) * B.comp (X + 2) * B.comp (X + 3) ∧
      petkovsekPoly A B 2 =
        (X + 1) * (X + 2) * A * A.comp (X + 1) * B.comp (X + 2) * B.comp (X + 3) ∧
      petkovsekPoly A B 3 =
        -2 * (X + 1) * (X + 2) * A * A.comp (X + 1) * A.comp (X + 2) * B.comp (X + 3) ∧
      petkovsekPoly A B 4 =
        (X + 1) * (X + 2) * A * A.comp (X + 1) * A.comp (X + 2) * A.comp (X + 3) := by
  have hI0 : Finset.Ico (0 : ℕ) 4 = {0, 1, 2, 3} := by decide
  have hI1 : Finset.Ico (1 : ℕ) 4 = {1, 2, 3} := by decide
  have hI2 : Finset.Ico (2 : ℕ) 4 = {2, 3} := by decide
  have hI3 : Finset.Ico (3 : ℕ) 4 = {3} := by decide
  have hR2 : Finset.range 2 = {0, 1} := by decide
  have hR3 : Finset.range 3 = {0, 1, 2} := by decide
  have hR4 : Finset.range 4 = {0, 1, 2, 3} := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [petkovsekPoly, recPoly, hI0, hI1, hI2, hI3, hR2, hR3, hR4, mul_assoc]

private lemma homogenize_searchSumRecurrence {K : Type*} [Field K] [CharZero K] {x : ℕ → K}
    (hx : IsSearchSumRecurrence x) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∑ i : Fin 5, (recPoly i).eval (n : K) * x (n + i) = 0 := by
  rw [isSearchSumRecurrence_iff_shifted] at hx
  obtain ⟨N, hN⟩ := hx
  refine ⟨N, fun n hn ↦ ?_⟩
  have h0 := hN n hn
  have h1 := hN (n + 1) (by omega)
  have hn1 : (n : K) + 1 ≠ 0 := by
    simpa [Nat.cast_add, Nat.cast_one] using Nat.cast_ne_zero (R := K) |>.mpr (Nat.succ_ne_zero n)
  have hn2 : (n : K) + 2 ≠ 0 := by
    simpa [Nat.cast_add, Nat.cast_ofNat] using
      Nat.cast_ne_zero (R := K) |>.mpr (by omega : n + 2 ≠ 0)
  have h1' : x (n + 4) = x (n + 3) + (2 / ((n : K) + 2)) * x (n + 1) + 2 := by
    have hcast : (((n + 1 : ℕ) : K) + 1) = (n : K) + 2 := by rw [Nat.cast_add, Nat.cast_one]; ring
    rwa [hcast, add_assoc] at h1
  rw [Fin.sum_univ_five]
  simp only [recPoly, Fin.val_zero, Fin.val_one, Fin.val_two, add_zero, Polynomial.eval_mul,
    Polynomial.eval_add, Polynomial.eval_neg, Polynomial.eval_ofNat, Polynomial.eval_X,
    Polynomial.eval_one]
  rw [show ((3 : Fin 5) : ℕ) = 3 from rfl, show ((4 : Fin 5) : ℕ) = 4 from rfl, h1', h0]
  field_simp
  ring

private lemma petkovsek_poly_eq_of_hypergeometric {K : Type*} [Field K] [CharZero K]
    {x : ℕ → K} {k₀ N₁ : ℕ} {r : K⟮X⟯} {u : K} {A B Cpoly : K[X]}
    (hr : Seq.HasRationalRatioFrom x k₀ r) (hB : B.Monic) (hC : Cpoly.Monic)
    (hr_eq : r = RatFunc.C u *
      (algebraMap K[X] K⟮X⟯ (Cpoly.comp (X + 1) * A) / algebraMap K[X] K⟮X⟯ (Cpoly * B)))
    (hrec : ∀ n : ℕ, N₁ ≤ n → ∑ i : Fin 5, (recPoly i).eval (n : K) * x (n + i) = 0) :
    ∑ i : Fin 5, C (u ^ (i : ℕ)) *
      (petkovsekPoly A B i * Cpoly.comp (X + C ((i : ℕ) : K))) = 0 := by
  let numR : K[X] := C u * Cpoly.comp (X + 1) * A
  let denR : K[X] := Cpoly * B
  have hdenR_ne : denR ≠ 0 := mul_ne_zero hC.ne_zero hB.ne_zero
  have hr_eq' : r = algebraMap K[X] K⟮X⟯ numR / algebraMap K[X] K⟮X⟯ denR := by
    rw [hr_eq, ← RatFunc.algebraMap_C u, mul_div_assoc', ← map_mul]
    congr 1
    simp only [numR, mul_assoc]
  have hcross : r.num * denR = numR * r.denom := by
    refine RatFunc.algebraMap_injective K ?_
    have hrf : algebraMap K[X] K⟮X⟯ r.num / algebraMap K[X] K⟮X⟯ r.denom =
        algebraMap K[X] K⟮X⟯ numR / algebraMap K[X] K⟮X⟯ denR := by rw [r.num_div_denom, hr_eq']
    rw [div_eq_div_iff (RatFunc.algebraMap_ne_zero r.denom_ne_zero)
      (RatFunc.algebraMap_ne_zero hdenR_ne), ← map_mul, ← map_mul] at hrf
    exact hrf
  obtain ⟨N₂, hN₂⟩ := ((Polynomial.finite_setOfPred_isRoot hdenR_ne).preimage
    Nat.cast_injective.injOn).bddAbove
  have hdenR_nz : ∀ m : ℕ, N₂ + 1 ≤ m → Cpoly.eval (m : K) ≠ 0 ∧ B.eval (m : K) ≠ 0 := fun m hm ↦ by
    have hroot : ¬ denR.IsRoot (m : K) := fun hr0 ↦ absurd (hN₂ hr0) (Nat.not_le_of_gt (by omega))
    simpa [denR, Polynomial.IsRoot.def, Polynomial.eval_mul, mul_eq_zero, not_or] using hroot
  let M : ℕ := max (max k₀ N₁) (N₂ + 1)
  have hstep : ∀ m : ℕ, M ≤ m → Cpoly.eval (m : K) * B.eval (m : K) * x (m + 1) =
      u * Cpoly.eval ((m + 1 : ℕ) : K) * A.eval (m : K) * x m := by
    intro m hm
    have hm_k₀ : k₀ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm
    obtain ⟨hCm, hBm⟩ := hdenR_nz m (le_trans (le_max_right _ _) hm)
    have hdenRm : denR.eval (m : K) ≠ 0 := by
      simp only [denR, Polynomial.eval_mul]
      exact mul_ne_zero hCm hBm
    have hxm : x m ≠ 0 := hr.ne_zero_of_le hm_k₀
    have hev := congrArg (Polynomial.eval (m : K)) hcross
    simp only [Polynomial.eval_mul] at hev
    have hratio : x (m + 1) / x m = numR.eval (m : K) / denR.eval (m : K) := by
      rw [hr.num_denom_eq hm_k₀, div_eq_div_iff (hr.denom_eval_ne_zero hm_k₀) hdenRm]
      exact hev
    have hmul := (div_eq_div_iff hxm hdenRm).mp hratio
    simp only [numR, denR, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C] at hmul
    rw [Nat.cast_add, Nat.cast_one]
    linear_combination hmul
  have hpow : ∀ n : ℕ, M ≤ n → ∀ i : ℕ,
      x (n + i) * (∏ j ∈ Finset.range i, B.eval ((n + j : ℕ) : K)) =
        (x n / Cpoly.eval (n : K)) * u ^ i *
          (∏ j ∈ Finset.range i, A.eval ((n + j : ℕ) : K)) * Cpoly.eval ((n + i : ℕ) : K) := by
    intro n hn i
    have hCn : Cpoly.eval (n : K) ≠ 0 := (hdenR_nz n (le_trans (le_max_right _ _) hn)).1
    induction i with
    | zero => simp [div_mul_cancel₀ _ hCn]
    | succ i ih =>
      have hni_M : M ≤ n + i := by omega
      have hCni : Cpoly.eval ((n + i : ℕ) : K) ≠ 0 :=
        (hdenR_nz (n + i) (le_trans (le_max_right _ _) hni_M)).1
      have hs : Cpoly.eval ((n + i : ℕ) : K) * B.eval ((n + i : ℕ) : K) * x (n + (i + 1)) =
          u * Cpoly.eval ((n + (i + 1) : ℕ) : K) * A.eval ((n + i : ℕ) : K) * x (n + i) := by
        simpa [add_assoc] using hstep (n + i) hni_M
      rw [Finset.prod_range_succ, Finset.prod_range_succ, pow_succ]
      apply mul_left_cancel₀ hCni
      linear_combination (∏ j ∈ Finset.range i, B.eval ((n + j : ℕ) : K)) * hs +
        u * Cpoly.eval ((n + (i + 1) : ℕ) : K) * A.eval ((n + i : ℕ) : K) * ih
  let H : K[X] := ∑ i : Fin 5, C (u ^ (i : ℕ)) *
    (petkovsekPoly A B i * Cpoly.comp (X + C ((i : ℕ) : K)))
  have hinf : (Set.range (fun k : ℕ ↦ ((M + k : ℕ) : K))).Infinite :=
    Set.infinite_range_of_injective fun k₁ k₂ h ↦ Nat.add_left_cancel (Nat.cast_injective h)
  refine Polynomial.eq_zero_of_infinite_isRoot H (hinf.mono ?_)
  rintro _ ⟨k, rfl⟩
  let n : ℕ := M + k
  have hn : M ≤ n := Nat.le_add_right M k
  have hCn : Cpoly.eval (n : K) ≠ 0 := (hdenR_nz n (le_trans (le_max_right _ _) hn)).1
  have hxn : x n ≠ 0 :=
    hr.ne_zero_of_le (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn)
  have hsum : (x n / Cpoly.eval (n : K)) * H.eval (n : K) =
      (∑ i : Fin 5, (recPoly i).eval (n : K) * x (n + i)) *
        (∏ j ∈ Finset.range 4, B.eval ((n + j : ℕ) : K)) := by
    change (x n / Cpoly.eval (n : K)) * (Polynomial.evalRingHom (n : K))
      (∑ i : Fin 5, C (u ^ (i : ℕ)) * (petkovsekPoly A B i * Cpoly.comp (X + C ((i : ℕ) : K)))) = _
    rw [map_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Polynomial.coe_evalRingHom, petkovsekPoly, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_prod, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
      ← Nat.cast_add]
    have hB_split : (∏ j ∈ Finset.range (i : ℕ), B.eval ((n + j : ℕ) : K)) *
        (∏ j ∈ Finset.Ico (i : ℕ) 4, B.eval ((n + j : ℕ) : K)) =
        ∏ j ∈ Finset.range 4, B.eval ((n + j : ℕ) : K) :=
      Finset.prod_range_mul_prod_Ico (fun j ↦ B.eval ((n + j : ℕ) : K)) (Nat.le_of_lt_succ i.isLt)
    calc (x n / Cpoly.eval (n : K)) * (u ^ (i : ℕ) * ((recPoly i).eval (n : K) *
          (∏ j ∈ Finset.range (i : ℕ), A.eval ((n + j : ℕ) : K)) *
          (∏ j ∈ Finset.Ico (i : ℕ) 4, B.eval ((n + j : ℕ) : K)) * Cpoly.eval ((n + i : ℕ) : K)))
        = (recPoly i).eval (n : K) *
            (x (n + i) * (∏ j ∈ Finset.range (i : ℕ), B.eval ((n + j : ℕ) : K))) *
            (∏ j ∈ Finset.Ico (i : ℕ) 4, B.eval ((n + j : ℕ) : K)) := by rw [hpow n hn i]; ring
      _ = (recPoly i).eval (n : K) * x (n + i) *
            (∏ j ∈ Finset.range 4, B.eval ((n + j : ℕ) : K)) := by rw [← hB_split]; ring
  rw [hrec n (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn), zero_mul] at hsum
  exact (mul_eq_zero.mp hsum).resolve_left (div_ne_zero hxn hCn)

private lemma dvd_two_mul_X_add_two_of_petkovsek {K : Type*} [Field K] {u : K} {A B Cpoly : K[X]}
    (hAB : Polynomial.IsShiftCoprime A B) (hAC : IsCoprime A Cpoly)
    (heq : ∑ i : Fin 5, C (u ^ (i : ℕ)) *
      (petkovsekPoly A B i * Cpoly.comp (X + C ((i : ℕ) : K))) = 0) : A ∣ 2 * (X + 2) := by
  have hAdvd_tail : ∀ i : Fin 5, i ≠ 0 → A ∣ petkovsekPoly A B i := fun i hi ↦ by
    have hdvd0 := Finset.dvd_prod_of_mem (fun j : ℕ ↦ A.comp (X + C (j : K)))
      (Finset.mem_range.mpr (Fin.pos_iff_ne_zero.mpr hi))
    have hdvd0' : A ∣ ∏ j ∈ Finset.range (i : ℕ), A.comp (X + C (j : K)) := by simpa using hdvd0
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdvd0' _) _
  have hAdvd_sum : A ∣ ∑ i : Fin 5, C (u ^ (i : ℕ)) *
      (petkovsekPoly A B i * Cpoly.comp (X + C ((i : ℕ) : K))) - petkovsekPoly A B 0 * Cpoly := by
    rw [Fin.sum_univ_five]
    have h0 : C (u ^ ((0 : Fin 5) : ℕ)) *
        (petkovsekPoly A B 0 * Cpoly.comp (X + C (((0 : Fin 5) : ℕ) : K))) =
        petkovsekPoly A B 0 * Cpoly := by simp
    have hsub : ∀ a b c d e : K[X], (a + b + c + d + e) - a = b + c + d + e :=
      fun _ _ _ _ _ ↦ by ring
    rw [h0, hsub]
    refine dvd_add (dvd_add (dvd_add ?_ ?_) ?_) ?_ <;>
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (hAdvd_tail _ (by decide)) _) _
  rw [heq, zero_sub, dvd_neg] at hAdvd_sum
  have hP0 : petkovsekPoly A B 0 =
      (2 * (X + 2)) * (∏ j ∈ Finset.range 4, B.comp (X + C (j : K))) := by
    simp [petkovsekPoly, recPoly]
  rw [hP0, mul_assoc] at hAdvd_sum
  exact ((IsCoprime.prod_right fun j _ ↦ hAB j).mul_right hAC).dvd_of_dvd_mul_right hAdvd_sum

private lemma monic_comp_X_add_C {K : Type*} [Field K] {p : K[X]} (hp : p.Monic) (c : K) :
    (p.comp (X + C c)).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff_comp (by simp),
    Polynomial.leadingCoeff_X_add_C, one_pow, mul_one]
  exact hp

private lemma comp_X_add_sub_cancel {K : Type*} [CommRing K] (p : K[X]) (c : K) :
    (p.comp (X + C c)).comp (X - C c) = p := by
  rw [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp,
    sub_add_cancel, Polynomial.comp_X]

private lemma dvd_X_sub_one_mul_X_sub_two_of_petkovsek {K : Type*} [Field K] {u : K}
    {A B Cpoly : K[X]} (hu : u ≠ 0) (hAB : Polynomial.IsShiftCoprime A B)
    (hBC : IsCoprime B (Cpoly.comp (X + 1)))
    (heq : ∑ i : Fin 5, C (u ^ (i : ℕ)) *
      (petkovsekPoly A B i * Cpoly.comp (X + C ((i : ℕ) : K))) = 0) : B ∣ (X - 1) * (X - 2) := by
  let B3 : K[X] := B.comp (X + C 3)
  have hBdvd_head : ∀ i : Fin 5, i ≠ 4 → B3 ∣ petkovsekPoly A B i := fun i hi ↦ by
    have hmem : (3 : ℕ) ∈ Finset.Ico (i : ℕ) 4 :=
      Finset.mem_Ico.mpr ⟨by have := i.isLt; have := Fin.val_ne_of_ne hi; omega, by decide⟩
    have hdvd3 := Finset.dvd_prod_of_mem (fun j : ℕ ↦ B.comp (X + C (j : K))) hmem
    have hB3 : B.comp (X + C ((3 : ℕ) : K)) = B3 := by rw [Nat.cast_ofNat]
    rw [hB3] at hdvd3
    exact dvd_mul_of_dvd_right hdvd3 _
  have hBdvd_last : B3 ∣ C (u ^ 4) * (petkovsekPoly A B 4 * Cpoly.comp (X + 4)) := by
    have hsum : B3 ∣ ∑ i : Fin 5, C (u ^ (i : ℕ)) *
        (petkovsekPoly A B i * Cpoly.comp (X + C ((i : ℕ) : K))) -
        C (u ^ 4) * (petkovsekPoly A B 4 * Cpoly.comp (X + 4)) := by
      rw [Fin.sum_univ_five]
      have h4 : C (u ^ ((4 : Fin 5) : ℕ)) *
          (petkovsekPoly A B 4 * Cpoly.comp (X + C (((4 : Fin 5) : ℕ) : K))) =
          C (u ^ 4) * (petkovsekPoly A B 4 * Cpoly.comp (X + 4)) := by
        rw [show ((4 : Fin 5) : ℕ) = 4 from rfl, Nat.cast_ofNat, Polynomial.C_ofNat]
      have hsub : ∀ a b c d e : K[X], (a + b + c + d + e) - e = a + b + c + d :=
        fun _ _ _ _ _ ↦ by ring
      rw [h4, hsub]
      refine dvd_add (dvd_add (dvd_add ?_ ?_) ?_) ?_ <;>
        exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (hBdvd_head _ (by decide)) _) _
    rwa [heq, zero_sub, dvd_neg] at hsum
  have hP4 : petkovsekPoly A B 4 =
      ((X + 1) * (X + 2)) * (∏ j ∈ Finset.range 4, A.comp (X + C (j : K))) := by
    simp [petkovsekPoly, recPoly]
  have hunit : IsUnit (C (u ^ 4)) :=
    Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (pow_ne_zero 4 hu))
  have hBdvd_mul : B3 ∣ ((X + 1) * (X + 2)) *
      ((∏ j ∈ Finset.range 4, A.comp (X + C (j : K))) * Cpoly.comp (X + 4)) := by
    have h1 := hunit.dvd_mul_left.mp hBdvd_last
    rw [hP4] at h1
    convert h1 using 1
    ring
  have haeval : ∀ (p : K[X]) (c : K),
      (Polynomial.algEquivAevalXAddC c).toRingEquiv.toRingHom p = p.comp (X + C c) :=
    fun p c ↦ by simp [Polynomial.algEquivAevalXAddC_apply, ← Polynomial.comp_eq_aeval]
  have hcopA : IsCoprime B3 (∏ j ∈ Finset.range 4, A.comp (X + C (j : K))) := by
    refine IsCoprime.prod_right fun j hj ↦ ?_
    have hj4 : j < 4 := Finset.mem_range.mp hj
    have hmap := (hAB (3 - j)).map (Polynomial.algEquivAevalXAddC (j : K)).toRingHom
    have hB_sh : (B.comp (X + C ((3 - j : ℕ) : K))).comp (X + C (j : K)) = B3 := by
      rw [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp,
        add_assoc, ← map_add, Nat.cast_sub (by omega), add_sub_cancel, Nat.cast_ofNat]
    rw [haeval, haeval, hB_sh] at hmap
    exact hmap.symm
  have hcopC : IsCoprime B3 (Cpoly.comp (X + 4)) := by
    have hmap := hBC.map (Polynomial.algEquivAevalXAddC (3 : K)).toRingHom
    have hC_sh : (Cpoly.comp (X + 1)).comp (X + C (3 : K)) = Cpoly.comp (X + 4) := by
      rw [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp,
        add_assoc, ← Polynomial.C_1, ← map_add,
        show (3 + 1 : K) = 4 by norm_num, Polynomial.C_ofNat]
    rw [haeval, haeval, hC_sh] at hmap
    exact hmap
  have hcomp := _root_.map_dvd (Polynomial.algEquivAevalXAddC (-3 : K))
    ((hcopA.mul_right hcopC).dvd_of_dvd_mul_right hBdvd_mul)
  have hB_back : B3.comp (X + C (-3 : K)) = B := by
    dsimp only [B3]
    rw [map_neg, ← sub_eq_add_neg]
    exact comp_X_add_sub_cancel B 3
  have hRHS_back : ((X + 1 : K[X]) * (X + 2)).comp (X + C (-3 : K)) = (X - 1) * (X - 2) := by
    simp only [Polynomial.mul_comp, Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp,
      Polynomial.ofNat_comp, map_neg, Polynomial.C_ofNat]
    ring
  change (Polynomial.algEquivAevalXAddC (-3 : K)).toRingEquiv.toRingHom B3 ∣
    (Polynomial.algEquivAevalXAddC (-3 : K)).toRingEquiv.toRingHom ((X + 1) * (X + 2)) at hcomp
  rw [haeval, haeval, hB_back, hRHS_back] at hcomp
  exact hcomp

private lemma monic_dvd_X_sub_one_mul_X_sub_two_self {K : Type*} [Field K] :
    ((X - 1 : K[X]) * (X - 2)).Monic ∧
      ((X - 1 : K[X]) * (X - 2)) ∣ ((X - 1 : K[X]) * (X - 2)) :=
  ⟨(Polynomial.monic_X_sub_C 1).mul (Polynomial.monic_X_sub_C 2), dvd_rfl⟩

private lemma eq_X_add_C_of_monic_one {K : Type*} [Field K] {P : K[X]}
    (hP : P.Monic) (h1 : P.natDegree = 1) : P = X + C (P.coeff 0) := by
  have h := Polynomial.eq_X_add_C_of_natDegree_le_one h1.le
  have hlc : P.coeff 1 = 1 := h1 ▸ hP.leadingCoeff
  rwa [hlc, Polynomial.C_1, one_mul] at h

private lemma monic_dvd_two_mul_X_add_two {K : Type*} [Field K] [CharZero K] {A : K[X]}
    (hA : A.Monic) (hdvd : A ∣ 2 * (X + 2)) : A = 1 ∨ A = X + 2 := by
  have hne : (2 * (X + 2) : K[X]) ≠ 0 := mul_ne_zero two_ne_zero (Polynomial.X_add_C_ne_zero 2)
  have hdeg_rhs : (2 * (X + 2) : K[X]).natDegree = 1 := by
    rw [← Polynomial.C_ofNat, Polynomial.natDegree_C_mul two_ne_zero, Polynomial.natDegree_X_add_C]
  have hdeg_le : A.natDegree ≤ 1 := hdeg_rhs ▸ Polynomial.natDegree_le_of_dvd hdvd hne
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hdeg_le with h0 | h1
  · exact Or.inl (Polynomial.eq_one_of_monic_natDegree_zero hA h0)
  · right
    have hlin := eq_X_add_C_of_monic_one hA h1
    have hroot : (2 * (X + 2) : K[X]).eval (-A.coeff 0) = 0 :=
      Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hdvd (by rw [hlin]; simp)
    simp only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_add,
      Polynomial.eval_X, mul_eq_zero, OfNat.ofNat_ne_zero, false_or] at hroot
    have hc0 : A.coeff 0 = 2 := by linear_combination -hroot
    rw [hlin, hc0, Polynomial.C_ofNat]

private lemma monic_dvd_X_sub_one_mul_X_sub_two {K : Type*} [Field K] {B : K[X]}
    (hB : B.Monic) (hdvd : B ∣ (X - 1) * (X - 2)) :
    B = 1 ∨ B = X - 1 ∨ B = X - 2 ∨ B = (X - 1) * (X - 2) := by
  have hm : ((X - 1 : K[X]) * (X - 2)).Monic := monic_dvd_X_sub_one_mul_X_sub_two_self.1
  have hne1 : (X - 1 : K[X]) ≠ 0 := by rw [← Polynomial.C_1]; exact Polynomial.X_sub_C_ne_zero 1
  have hne2 : (X - 2 : K[X]) ≠ 0 := by rw [← Polynomial.C_ofNat]; exact Polynomial.X_sub_C_ne_zero 2
  have hdeg_rhs : ((X - 1 : K[X]) * (X - 2)).natDegree = 2 := by
    rw [Polynomial.natDegree_mul hne1 hne2, ← Polynomial.C_1, Polynomial.natDegree_X_sub_C,
      ← Polynomial.C_ofNat, Polynomial.natDegree_X_sub_C]
  have hdeg_le : B.natDegree ≤ 2 := hdeg_rhs ▸ Polynomial.natDegree_le_of_dvd hdvd hm.ne_zero
  rcases Nat.le_succ_iff.mp hdeg_le with hle1 | h2
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
    · exact Or.inl (Polynomial.eq_one_of_monic_natDegree_zero hB h0)
    · right
      have hlin := eq_X_add_C_of_monic_one hB h1
      have hroot : ((X - 1 : K[X]) * (X - 2)).eval (-B.coeff 0) = 0 :=
        Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hdvd (by rw [hlin]; simp)
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_one, Polynomial.eval_ofNat, mul_eq_zero] at hroot
      rcases hroot with hr1 | hr2
      · left
        have hc0 : B.coeff 0 = -1 := by linear_combination -hr1
        rw [hlin, hc0, map_neg, Polynomial.C_1, ← sub_eq_add_neg]
      · right
        left
        have hc0 : B.coeff 0 = -2 := by linear_combination -hr2
        rw [hlin, hc0, map_neg, Polynomial.C_ofNat, ← sub_eq_add_neg]
  · right
    right
    right
    have h2' : B.natDegree = 2 := h2
    obtain ⟨hQ, hmul⟩ := monic_div_of_monic_dvd hm hB hdvd
    have hQ0 : ((X - 1 : K[X]) * (X - 2) / B).natDegree = 0 := by
      have h1 : B.natDegree + ((X - 1 : K[X]) * (X - 2) / B).natDegree = 2 := by
        rw [← Polynomial.natDegree_mul hB.ne_zero hQ.ne_zero, hmul, hdeg_rhs]
      rw [h2'] at h1
      exact Nat.add_left_cancel h1
    rw [Polynomial.eq_one_of_monic_natDegree_zero hQ hQ0, mul_one] at hmul
    exact hmul

private lemma petkovsekPoly_natDegree_le {K : Type*} [Field K] [CharZero K] (A : K[X])
    {B : K[X]} (hB : B.Monic) :
    (petkovsekPoly A B 0).natDegree = 1 + 4 * B.natDegree ∧
      (petkovsekPoly A B 1).natDegree ≤ 1 + A.natDegree + 3 * B.natDegree ∧
      (∀ i : Fin 5, i ≠ 0 →
        (petkovsekPoly A B i).natDegree ≤
          2 + (i : ℕ) * A.natDegree + (4 - (i : ℕ)) * B.natDegree) := by
  have hA_sh : ∀ j : ℕ, (A.comp (X + C (j : K))).natDegree = A.natDegree := fun j ↦ by
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]
  have hB_sh : ∀ j : ℕ, (B.comp (X + C (j : K))).Monic ∧
      (B.comp (X + C (j : K))).natDegree = B.natDegree := fun j ↦
    ⟨monic_comp_X_add_C hB (j : K),
      by rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]⟩
  have hprodA : ∀ k : ℕ,
      (∏ j ∈ Finset.range k, A.comp (X + C (j : K))).natDegree ≤ k * A.natDegree :=
    fun k ↦ (Polynomial.natDegree_prod_le _ _).trans (by
      simp only [hA_sh, Finset.sum_const, Finset.card_range, smul_eq_mul, le_refl])
  have hprodB : ∀ k : ℕ,
      (∏ j ∈ Finset.Ico k 4, B.comp (X + C (j : K))).natDegree = (4 - k) * B.natDegree := fun k ↦ by
    rw [Polynomial.natDegree_prod _ _ fun j _ ↦ (hB_sh j).1.ne_zero]
    simp only [fun j ↦ (hB_sh j).2, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
  have hdeg_add1 : (X + 1 : K[X]).natDegree = 1 := by
    rw [← Polynomial.C_1, Polynomial.natDegree_X_add_C]
  have hdeg_add2 : (X + 2 : K[X]).natDegree = 1 := by
    rw [← Polynomial.C_ofNat, Polynomial.natDegree_X_add_C]
  have hr0 : (recPoly (0 : Fin 5) : K[X]) ≠ 0 ∧ (recPoly (0 : Fin 5) : K[X]).natDegree = 1 := by
    simp only [recPoly]
    exact ⟨mul_ne_zero two_ne_zero (Polynomial.X_add_C_ne_zero 2),
      by rw [← Polynomial.C_ofNat, Polynomial.natDegree_C_mul two_ne_zero,
        Polynomial.natDegree_X_add_C]⟩
  have hr1 : (recPoly (1 : Fin 5) : K[X]).natDegree ≤ 1 := by
    simp only [recPoly]
    rw [show (-2 * (X + 1) : K[X]) = C (-2) * (X + 1) by rw [map_neg, Polynomial.C_ofNat]]
    exact (Polynomial.natDegree_C_mul_le _ _).trans hdeg_add1.le
  have hr_le : ∀ i : Fin 5, (recPoly i : K[X]).natDegree ≤ 2 := fun i ↦ by
    fin_cases i <;> simp only [recPoly]
    · exact hr0.2.le.trans (by decide)
    · exact hr1.trans (by decide)
    · exact Polynomial.natDegree_mul_le.trans (by omega)
    · rw [show (-2 * (X + 1) * (X + 2) : K[X]) = C (-2) * ((X + 1) * (X + 2)) by
        rw [map_neg, Polynomial.C_ofNat]; ring]
      exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_mul_le.trans (by omega))
    · exact Polynomial.natDegree_mul_le.trans (by omega)
  have hbound : ∀ i : Fin 5, (petkovsekPoly A B i).natDegree ≤
      (recPoly i).natDegree + (i : ℕ) * A.natDegree + (4 - (i : ℕ)) * B.natDegree := fun i ↦ by
    simp only [petkovsekPoly]
    calc (recPoly i * (∏ j ∈ Finset.range (i : ℕ), A.comp (X + C (j : K))) *
          (∏ j ∈ Finset.Ico (i : ℕ) 4, B.comp (X + C (j : K)))).natDegree
        ≤ (recPoly i * (∏ j ∈ Finset.range (i : ℕ), A.comp (X + C (j : K)))).natDegree +
            (∏ j ∈ Finset.Ico (i : ℕ) 4, B.comp (X + C (j : K))).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ ((recPoly i).natDegree +
            (∏ j ∈ Finset.range (i : ℕ), A.comp (X + C (j : K))).natDegree) +
            (4 - (i : ℕ)) * B.natDegree :=
          Nat.add_le_add Polynomial.natDegree_mul_le (hprodB (i : ℕ)).le
      _ ≤ (recPoly i).natDegree + (i : ℕ) * A.natDegree + (4 - (i : ℕ)) * B.natDegree := by
          have h2 := hprodA (i : ℕ); omega
  refine ⟨?_, ?_, fun i _ ↦ (hbound i).trans (by have := hr_le i; omega)⟩
  · have hB0_ne : (∏ j ∈ Finset.Ico (0 : ℕ) 4, B.comp (X + C (j : K))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ (hB_sh j).1.ne_zero
    change (recPoly 0 * (∏ j ∈ Finset.range 0, A.comp (X + C (j : K))) *
      (∏ j ∈ Finset.Ico (0 : ℕ) 4, B.comp (X + C (j : K)))).natDegree = 1 + 4 * B.natDegree
    rw [Finset.range_zero, Finset.prod_empty, mul_one,
      Polynomial.natDegree_mul hr0.1 hB0_ne, hr0.2, hprodB 0]
  · exact (hbound 1).trans (by
      have h1 : ((1 : Fin 5) : ℕ) = 1 := rfl; rw [h1]; omega)

private lemma coeff_mul_X_add_C_pow_succ {K : Type*} [CommRing K] (Q : K[X]) (a : K) (n k : ℕ) :
    (Q * (X + C a) ^ (n + 1)).coeff (k + 1) =
      (Q * (X + C a) ^ n).coeff k + a * (Q * (X + C a) ^ n).coeff (k + 1) := by
  have h1 : Q * (X + C a) ^ (n + 1) = (Q * (X + C a) ^ n) * X + C a * (Q * (X + C a) ^ n) := by
    rw [pow_succ]; ring
  rw [h1, Polynomial.coeff_add, Polynomial.coeff_mul_X, Polynomial.coeff_C_mul]

private lemma coeff_mul_X_add_C_pow_gt {K : Type*} [CommRing K] {Q : K[X]} {m : ℕ}
    (hQ : Q.natDegree ≤ m) (a : K) (n k : ℕ) (hk : m + n < k) :
    (Q * (X + C a) ^ n).coeff k = 0 := by
  refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
  have h1 : (X + C a).natDegree ≤ 1 :=
    le_trans (Polynomial.natDegree_add_le X (C a)) (max_le Polynomial.natDegree_X_le (by simp))
  calc (Q * (X + C a) ^ n).natDegree
      ≤ Q.natDegree + ((X + C a) ^ n).natDegree := Polynomial.natDegree_mul_le
    _ ≤ m + n * (X + C a).natDegree := Nat.add_le_add hQ Polynomial.natDegree_pow_le
    _ ≤ m + n := Nat.add_le_add_left ((Nat.mul_le_mul_left n h1).trans (mul_one n).le) m
    _ < k := hk

private lemma coeff_mul_X_add_C_pow_top {K : Type*} [CommRing K] {Q : K[X]} {m : ℕ}
    (hQ : Q.natDegree ≤ m) (a : K) (n : ℕ) :
    (Q * (X + C a) ^ n).coeff (m + n) = Q.coeff m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, coeff_mul_X_add_C_pow_succ, ih,
      coeff_mul_X_add_C_pow_gt hQ a n (m + n + 1) (by omega), mul_zero, add_zero]

private lemma coeff_mul_X_add_C_pow_mid {K : Type*} [CommRing K] {Q : K[X]} {m : ℕ}
    (hQ : Q.natDegree ≤ m + 1) (a : K) (n : ℕ) :
    (Q * (X + C a) ^ n).coeff (m + n) = Q.coeff m + (n : K) * a * Q.coeff (m + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, coeff_mul_X_add_C_pow_succ, ih, show m + n + 1 = (m + 1) + n by omega,
      coeff_mul_X_add_C_pow_top hQ a n]
    push_cast
    ring

private lemma coeff_mul_X_add_C_pow_low {K : Type*} [CommRing K] {Q : K[X]} {m : ℕ}
    (hQ : Q.natDegree ≤ m + 2) (a : K) (n : ℕ) :
    (Q * (X + C a) ^ n).coeff (m + n) =
      Q.coeff m + (n : K) * a * Q.coeff (m + 1) +
        (Nat.choose n 2 : K) * a ^ 2 * Q.coeff (m + 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, coeff_mul_X_add_C_pow_succ, ih, show m + n + 1 = (m + 1) + n by omega,
      coeff_mul_X_add_C_pow_mid hQ a n]
    have hch : (Nat.choose (n + 1) 2 : K) = (Nat.choose n 2 : K) + (n : K) := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]; push_cast; ring
    rw [hch]
    push_cast
    ring

private lemma comp_X_add_C_as_sum {K : Type*} [CommRing K] (P : K[X]) (a : K) :
    P.comp (X + C a) =
      ∑ j ∈ Finset.range (P.natDegree + 1), C (P.coeff j) * (X + C a) ^ j := by
  conv_lhs => arg 1; rw [Polynomial.as_sum_range_C_mul_X_pow P]
  simp only [Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.pow_comp, Polynomial.X_comp]

private lemma top_coeff_petkovsek_sum {K : Type*} [Field K] {Q : Fin 5 → K[X]} {Cpoly : K[X]}
    {m : ℕ} (hC : Cpoly.Monic) (hQ : ∀ i : Fin 5, (Q i).natDegree ≤ m) (u : K) :
    (∑ i : Fin 5, C (u ^ (i : ℕ)) *
      (Q i * Cpoly.comp (X + C ((i : ℕ) : K)))).coeff (m + Cpoly.natDegree) =
      ∑ i : Fin 5, u ^ (i : ℕ) * (Q i).coeff m := by
  let d := Cpoly.natDegree
  change (Polynomial.lcoeff K (m + d))
    (∑ i : Fin 5, C (u ^ (i : ℕ)) * (Q i * Cpoly.comp (X + C ((i : ℕ) : K)))) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (C (u ^ (i : ℕ)) * (Q i * Cpoly.comp (X + C ((i : ℕ) : K)))).coeff (m + d) = _
  rw [Polynomial.coeff_C_mul, comp_X_add_C_as_sum, Finset.mul_sum]
  change u ^ (i : ℕ) * (Polynomial.lcoeff K (m + d))
    (∑ j ∈ Finset.range (d + 1), Q i * (C (Cpoly.coeff j) * (X + C ((i : ℕ) : K)) ^ j)) = _
  rw [map_sum, Finset.sum_range_succ]
  have htail : ∑ j ∈ Finset.range d, (Polynomial.lcoeff K (m + d))
      (Q i * (C (Cpoly.coeff j) * (X + C ((i : ℕ) : K)) ^ j)) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_lt : j < d := Finset.mem_range.mp hj
    change (Q i * (C (Cpoly.coeff j) * (X + C ((i : ℕ) : K)) ^ j)).coeff (m + d) = 0
    rw [← mul_assoc, mul_comm (Q i) (C (Cpoly.coeff j)), mul_assoc, Polynomial.coeff_C_mul,
      coeff_mul_X_add_C_pow_gt (hQ i) ((i : ℕ) : K) j (m + d) (by omega), mul_zero]
  rw [htail, zero_add]
  change u ^ (i : ℕ) * (Q i * (C (Cpoly.coeff d) * (X + C ((i : ℕ) : K)) ^ d)).coeff (m + d) = _
  rw [← mul_assoc, mul_comm (Q i) (C (Cpoly.coeff d)), mul_assoc, Polynomial.coeff_C_mul,
    show Cpoly.coeff d = 1 from hC.leadingCoeff, one_mul,
    coeff_mul_X_add_C_pow_top (hQ i) ((i : ℕ) : K) d]

private lemma third_coeff_petkovsek_sum {K : Type*} [Field K] {Q : Fin 5 → K[X]} {Cpoly : K[X]}
    {m' : ℕ} (hC : Cpoly.Monic) (hQ : ∀ i : Fin 5, (Q i).natDegree ≤ m' + 2)
    (hsum0 : ∑ i : Fin 5, (Q i).coeff (m' + 2) = 0)
    (hsum1 : ∑ i : Fin 5, (Q i).coeff (m' + 1) = 0)
    (hsum01 : ∑ i : Fin 5, ((i : ℕ) : K) * (Q i).coeff (m' + 2) = 0) :
    (∑ i : Fin 5, Q i * Cpoly.comp (X + C ((i : ℕ) : K))).coeff (m' + Cpoly.natDegree) =
      (∑ i : Fin 5, (Q i).coeff m') +
        (Cpoly.natDegree : K) * (∑ i : Fin 5, ((i : ℕ) : K) * (Q i).coeff (m' + 1)) +
        (Nat.choose Cpoly.natDegree 2 : K) *
          (∑ i : Fin 5, ((i : ℕ) : K) ^ 2 * (Q i).coeff (m' + 2)) := by
  let d := Cpoly.natDegree
  change (Polynomial.lcoeff K (m' + d)) (∑ i : Fin 5, Q i * Cpoly.comp (X + C ((i : ℕ) : K))) = _
  rw [map_sum]
  have hexp : ∀ i : Fin 5, (Polynomial.lcoeff K (m' + d))
      (Q i * Cpoly.comp (X + C ((i : ℕ) : K))) =
      ∑ j ∈ Finset.range (d + 1),
        Cpoly.coeff j * (Q i * (X + C ((i : ℕ) : K)) ^ j).coeff (m' + d) := fun i ↦ by
    rw [comp_X_add_C_as_sum, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change (Q i * (C (Cpoly.coeff j) * (X + C ((i : ℕ) : K)) ^ j)).coeff (m' + d) = _
    rw [← mul_assoc, mul_comm (Q i) (C (Cpoly.coeff j)), mul_assoc, Polynomial.coeff_C_mul]
  simp_rw [hexp]
  rw [Finset.sum_comm, Finset.sum_range_succ]
  have htail : ∑ j ∈ Finset.range d, ∑ i : Fin 5,
      Cpoly.coeff j * (Q i * (X + C ((i : ℕ) : K)) ^ j).coeff (m' + d) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_lt : j < d := Finset.mem_range.mp hj
    rw [← Finset.mul_sum]
    suffices h : ∑ i : Fin 5, (Q i * (X + C ((i : ℕ) : K)) ^ j).coeff (m' + d) = 0 by
      rw [h, mul_zero]
    by_cases hj1 : j + 1 = d
    · rw [← hj1, show m' + (j + 1) = (m' + 1) + j by omega]
      simp_rw [coeff_mul_X_add_C_pow_mid (hQ _) _ j, Finset.sum_add_distrib, hsum1, zero_add,
        mul_assoc, ← Finset.mul_sum, hsum01, mul_zero]
    · by_cases hj2 : j + 2 = d
      · rw [← hj2, show m' + (j + 2) = (m' + 2) + j by omega]
        simp_rw [coeff_mul_X_add_C_pow_top (hQ _) _ j, hsum0]
      · refine Finset.sum_eq_zero fun i _ ↦
          coeff_mul_X_add_C_pow_gt (hQ i) ((i : ℕ) : K) j (m' + d) (by omega)
  rw [htail, zero_add]
  have hd_top : Cpoly.coeff d = 1 := hC.leadingCoeff
  simp_rw [hd_top, one_mul, coeff_mul_X_add_C_pow_low (hQ _) _ d, Finset.sum_add_distrib,
    mul_assoc, ← Finset.mul_sum]
  dsimp only [d]

private lemma choose_two_mul_two_cast {K : Type*} [Field K] (d : ℕ) :
    (Nat.choose d 2 : K) * 2 = (d : K) * ((d : K) - 1) := by
  cases d with
  | zero => simp
  | succ k =>
    have hnat : Nat.choose (k + 1) 2 * 2 = (k + 1) * k := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel]
      exact Nat.div_mul_cancel (Nat.even_mul_pred_self (k + 1)).two_dvd
    have hcast := congrArg (Nat.cast (R := K)) hnat
    push_cast at hcast ⊢
    simpa [add_sub_cancel_right] using hcast

private lemma petkovsek_quad_constraint {K : Type*} [Field K]
    {Q : Fin 5 → K[X]} {Cpoly : K[X]} {m' : ℕ} {u : K}
    (hu : u ≠ 0) (hC : Cpoly.Monic) (hQ : ∀ i : Fin 5, (Q i).natDegree ≤ m' + 2)
    (hcoeff_top : ∀ i : Fin 5, (Q i).coeff (m' + 2) = (![0, 0, 1, -2, 1] : Fin 5 → K) i)
    (hsum1 : ∑ i : Fin 5, (Q i).coeff (m' + 1) = 0)
    (heq : ∑ i : Fin 5, C (u ^ (i : ℕ)) *
      (Q i * Cpoly.comp (X + C ((i : ℕ) : K))) = 0) :
    u = 1 ∧ (Cpoly.natDegree : K) * ((Cpoly.natDegree : K) - 1) +
      (Cpoly.natDegree : K) * (∑ i : Fin 5, ((i : ℕ) : K) * (Q i).coeff (m' + 1)) +
      (∑ i : Fin 5, (Q i).coeff m') = 0 := by
  have h3 : ((3 : Fin 5) : ℕ) = 3 := rfl
  have h4 : ((4 : Fin 5) : ℕ) = 4 := rfl
  have htop := congrArg (fun f : K[X] ↦ f.coeff (m' + 2 + Cpoly.natDegree)) heq
  rw [top_coeff_petkovsek_sum hC hQ u, Polynomial.coeff_zero, Fin.sum_univ_five] at htop
  simp only [hcoeff_top, Fin.val_zero, Fin.val_one, Fin.val_two, h3, h4,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at htop
  have hu1 : u = 1 := by
    have hfac : u ^ 2 * (u - 1) ^ 2 = 0 := by linear_combination htop
    rcases mul_eq_zero.mp hfac with hu2 | hu_sub
    · exact False.elim (hu (eq_zero_of_pow_eq_zero hu2))
    · exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hu_sub)
  refine ⟨hu1, ?_⟩
  subst hu1
  simp only [one_pow, Polynomial.C_1, one_mul] at heq
  have hsum0 : ∑ i : Fin 5, (Q i).coeff (m' + 2) = 0 := by
    rw [Fin.sum_univ_five]
    simp [hcoeff_top]
    ring
  have hsum01 : ∑ i : Fin 5, ((i : ℕ) : K) * (Q i).coeff (m' + 2) = 0 := by
    rw [Fin.sum_univ_five]
    simp [hcoeff_top]
    ring
  have hsum02 : ∑ i : Fin 5, ((i : ℕ) : K) ^ 2 * (Q i).coeff (m' + 2) = 2 := by
    rw [Fin.sum_univ_five]
    simp [hcoeff_top]
    ring
  have hthird := congrArg (fun f : K[X] ↦ f.coeff (m' + Cpoly.natDegree)) heq
  rw [third_coeff_petkovsek_sum hC hQ hsum0 hsum1 hsum01, Polynomial.coeff_zero, hsum02,
    choose_two_mul_two_cast] at hthird
  linear_combination hthird

private lemma impossible_deg_six_case {K : Type*} [Field K] [CharZero K]
    {u : K} {B Cpoly : K[X]} (hu : u ≠ 0) (hB : B.Monic) (hC : Cpoly.Monic)
    (hB_deg : B.natDegree = 1) (Pexp : Fin 5 → K[X])
    (hP_exp : ∀ i : Fin 5, petkovsekPoly (X + 2) B i = Pexp i)
    (hc6 : ∀ i : Fin 5, (Pexp i).coeff 6 = (![0, 0, 1, -2, 1] : Fin 5 → K) i)
    (b₁ b₂ : K) (hb1_sum : ∑ i : Fin 5, (Pexp i).coeff 5 = 0)
    (hb1_w : ∑ i : Fin 5, ((i : ℕ) : K) * (Pexp i).coeff 5 = b₁)
    (hb0_sum : ∑ i : Fin 5, (Pexp i).coeff 4 = b₂)
    (hne : ∀ d : ℕ, (d : K) * ((d : K) - 1) + (d : K) * b₁ + b₂ ≠ 0)
    (heq : ∑ i : Fin 5, C (u ^ (i : ℕ)) *
      (petkovsekPoly (X + 2) B i * Cpoly.comp (X + C ((i : ℕ) : K))) = 0) : False := by
  have hA_deg : (X + 2 : K[X]).natDegree = 1 := by
    rw [← Polynomial.C_ofNat, Polynomial.natDegree_X_add_C]
  obtain ⟨hd0, _, hd_tail⟩ := petkovsekPoly_natDegree_le (X + 2) hB
  have hQ_le : ∀ i : Fin 5, (petkovsekPoly (X + 2) B i).natDegree ≤ 6 := fun i ↦ by
    match i with
    | ⟨0, _⟩ => change (petkovsekPoly (X + 2) B 0).natDegree ≤ 6; rw [hd0, hB_deg]; omega
    | ⟨1, _⟩ => have h1 := hd_tail 1 (by decide); simp [hA_deg, hB_deg] at h1 ⊢; omega
    | ⟨2, _⟩ => have h1 := hd_tail 2 (by decide); simp [hA_deg, hB_deg] at h1 ⊢; omega
    | ⟨3, _⟩ => have h1 := hd_tail 3 (by decide); simp [hA_deg, hB_deg] at h1 ⊢; omega
    | ⟨4, _⟩ => have h1 := hd_tail 4 (by decide); simp [hA_deg, hB_deg] at h1 ⊢; omega
  obtain ⟨_, hquad⟩ := petkovsek_quad_constraint (m' := 4) hu hC hQ_le
    (fun i ↦ by rw [hP_exp i]; exact hc6 i) (by simpa [hP_exp] using hb1_sum) heq
  simp_rw [hP_exp] at hquad
  rw [hb1_w, hb0_sum] at hquad
  exact hne Cpoly.natDegree hquad

private lemma quadratic_of_petkovsek_one_one {K : Type*} [Field K] [CharZero K]
    {x : ℕ → K} {k₀ : ℕ} {r : K⟮X⟯} {Cpoly : K[X]}
    (hr : Seq.HasRationalRatioFrom x k₀ r) (hx_rec : IsSearchSumRecurrence x)
    (hC : Cpoly.Monic) (hC_deg : Cpoly.natDegree ≤ 2)
    (hr_eq : r = RatFunc.C 1 *
      (algebraMap K[X] K⟮X⟯ (Cpoly.comp (X + 1) * 1) / algebraMap K[X] K⟮X⟯ (Cpoly * 1))) :
    ∃ aStar : K, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      x n = aStar * (n : K) ^ 2 + (7 * aStar - 2) * (n : K) + (6 * aStar - 2) := by
  obtain ⟨M₀, hM₀⟩ := ((Polynomial.finite_setOfPred_isRoot hC.ne_zero).preimage
    Nat.cast_injective.injOn).bddAbove
  have hC_nz : ∀ m : ℕ, M₀ + 1 ≤ m → Cpoly.eval (m : K) ≠ 0 := fun m hm hroot ↦
    absurd (hM₀ hroot) (Nat.not_le_of_gt (by omega))
  let M : ℕ := max k₀ (M₀ + 1)
  have hr_simp : r = algebraMap K[X] K⟮X⟯ (Cpoly.comp (X + 1)) / algebraMap K[X] K⟮X⟯ Cpoly := by
    simpa using hr_eq
  have hcross_C : r.num * Cpoly = Cpoly.comp (X + 1) * r.denom := by
    refine RatFunc.algebraMap_injective K ?_
    rw [map_mul, map_mul, ← div_eq_div_iff (RatFunc.algebraMap_ne_zero r.denom_ne_zero)
      (RatFunc.algebraMap_ne_zero hC.ne_zero), r.num_div_denom, ← hr_simp]
  have hC_step : ∀ m : ℕ, M ≤ m → Cpoly.eval (m : K) * x (m + 1) =
      Cpoly.eval ((m + 1 : ℕ) : K) * x m := by
    intro m hm
    have hm_k₀ : k₀ ≤ m := le_trans (le_max_left _ _) hm
    have hCm : Cpoly.eval (m : K) ≠ 0 := hC_nz m (le_trans (le_max_right _ _) hm)
    have hxm : x m ≠ 0 := hr.ne_zero_of_le hm_k₀
    have hev := congrArg (Polynomial.eval (m : K)) hcross_C
    simp only [Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one] at hev
    rw [Nat.cast_add, Nat.cast_one]
    have hratio : x (m + 1) / x m = Cpoly.eval ((m : K) + 1) / Cpoly.eval (m : K) := by
      rw [hr.num_denom_eq hm_k₀, div_eq_div_iff (hr.denom_eval_ne_zero hm_k₀) hCm]
      exact hev
    exact (div_eq_div_iff hxm hCm).mp hratio |>.symm.trans (mul_comm _ _) |>.symm
  let lam : K := x M / Cpoly.eval (M : K)
  have hx_lam : ∀ n : ℕ, M ≤ n → x n = lam * Cpoly.eval (n : K) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact (div_mul_cancel₀ (x M) (hC_nz M (le_max_right _ _))).symm
    | succ m hm ihm =>
      have hCm : Cpoly.eval (m : K) ≠ 0 := hC_nz m (le_trans (le_max_right _ _) hm)
      have hs := hC_step m hm
      rw [ihm] at hs
      apply mul_left_cancel₀ hCm
      linear_combination hs
  have hC_quad : Cpoly = C (Cpoly.coeff 2) * X ^ 2 + C (Cpoly.coeff 1) * X + C (Cpoly.coeff 0) := by
    ext k
    rcases k with _ | _ | _ | k
    · simp
    · simp
    · simp
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  let aStar : K := lam * Cpoly.coeff 2
  let bStar : K := lam * Cpoly.coeff 1
  let cStar : K := lam * Cpoly.coeff 0
  have hx_poly : ∀ n : ℕ, M ≤ n → x n = aStar * (n : K) ^ 2 + bStar * (n : K) + cStar := by
    intro n hn
    rw [hx_lam n hn, hC_quad]
    simp only [aStar, bStar, cStar, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    ring
  rw [isSearchSumRecurrence_iff_shifted] at hx_rec
  obtain ⟨N₂, hN₂⟩ := hx_rec
  let N : ℕ := max M N₂
  let db : K := bStar - (7 * aStar - 2)
  let dc : K := cStar - (6 * aStar - 2)
  let Qerr : K[X] := C (-db) * X + C (db - 2 * dc)
  have hinf : (Set.range (fun k : ℕ ↦ ((N + k : ℕ) : K))).Infinite :=
    Set.infinite_range_of_injective fun k₁ k₂ h ↦ Nat.add_left_cancel (Nat.cast_injective h)
  have hQerr0 : Qerr = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot Qerr (hinf.mono ?_)
    rintro _ ⟨k, rfl⟩
    let n : ℕ := N + k
    have hnM : M ≤ n := le_trans (le_max_left _ _) (Nat.le_add_right N k)
    have hrec_n := hN₂ n (le_trans (le_max_right _ _) (Nat.le_add_right N k))
    rw [hx_poly (n + 3) (by omega), hx_poly (n + 2) (by omega), hx_poly n hnM] at hrec_n
    have hn1 : (n : K) + 1 ≠ 0 := by
      simpa [Nat.cast_add, Nat.cast_one] using Nat.cast_ne_zero (R := K) |>.mpr (Nat.succ_ne_zero n)
    have hclear : ((n : K) + 1) *
        (aStar * ((n + 3 : ℕ) : K) ^ 2 + bStar * ((n + 3 : ℕ) : K) + cStar) =
        ((n : K) + 1) *
          (aStar * ((n + 2 : ℕ) : K) ^ 2 + bStar * ((n + 2 : ℕ) : K) + cStar) +
          2 * (aStar * (n : K) ^ 2 + bStar * (n : K) + cStar) + 2 * ((n : K) + 1) := by
      rw [hrec_n]
      field_simp
    simp only [Qerr, Set.mem_ofPred_eq, Polynomial.IsRoot.def, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, db, dc]
    push_cast at hclear
    linear_combination hclear
  have hb_eq : bStar = 7 * aStar - 2 := by
    have hc1 : -db = 0 := by
      have h := congrArg (fun f : K[X] ↦ f.coeff 1) hQerr0
      dsimp only [Qerr] at h
      rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C] at h
      simpa using h
    exact sub_eq_zero.mp (neg_eq_zero.mp hc1)
  have hc_eq : cStar = 6 * aStar - 2 := by
    have hc0 : db - 2 * dc = 0 := by
      have h := congrArg (fun f : K[X] ↦ f.coeff 0) hQerr0
      dsimp only [Qerr] at h
      rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C] at h
      simpa using h
    dsimp only [db] at hc0
    rw [hb_eq, sub_self, zero_sub, neg_eq_zero, mul_eq_zero] at hc0
    exact sub_eq_zero.mp (hc0.resolve_left two_ne_zero)
  refine ⟨aStar, M, fun n hn ↦ ?_⟩
  rw [hx_poly n hn, hb_eq, hc_eq]

/-- **Necessity of the quadratic family**: over any characteristic-zero field `K`, if a
hypergeometric sequence `x : ℕ → K` satisfies the search-sum recurrence, then there exists a
constant `aStar : K` such that `x n = aStar * n ^ 2 + (7 * aStar - 2) * n + (6 * aStar - 2)`
for all sufficiently large `n`. -/
theorem hypergeometric_searchSumRecurrence_eq_quadratic {K : Type*} [Field K] [CharZero K]
    {x : ℕ → K} (hx_hyp : Seq.IsHypergeometric x) (hx_rec : IsSearchSumRecurrence x) :
    ∃ aStar : K, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      x n = aStar * (n : K) ^ 2 + (7 * aStar - 2) * (n : K) + (6 * aStar - 2) := by
  obtain ⟨k₀, r, hr⟩ := hx_hyp
  obtain ⟨N₁, hN₁⟩ := homogenize_searchSumRecurrence hx_rec
  obtain ⟨u, A, B, Cpoly, hu, hA, hB, hC, hAB, hAC, hBC, hr_eq⟩ :=
    exists_petkovsekNormalForm hr.ratio_ne_zero
  have heq := petkovsek_poly_eq_of_hypergeometric hr hB hC hr_eq hN₁
  have hA_cases : A = 1 ∨ A = X + 2 :=
    monic_dvd_two_mul_X_add_two hA (dvd_two_mul_X_add_two_of_petkovsek hAB hAC heq)
  have hB_cases : B = 1 ∨ B = X - 1 ∨ B = X - 2 ∨ B = (X - 1) * (X - 2) :=
    monic_dvd_X_sub_one_mul_X_sub_two hB (dvd_X_sub_one_mul_X_sub_two_of_petkovsek hu hAB hBC heq)
  obtain ⟨hd0, hd1, hd_tail⟩ := petkovsekPoly_natDegree_le A hB
  have h3 : ((3 : Fin 5) : ℕ) = 3 := rfl
  have h4 : ((4 : Fin 5) : ℕ) = 4 := rfl
  have hlt_B : A.natDegree < B.natDegree → False := by
    intro hlt
    let m : ℕ := 1 + 4 * B.natDegree
    have hdeg_lt : ∀ i : Fin 5, i ≠ 0 → (petkovsekPoly A B i).natDegree < m := by
      intro i hi
      rcases i with ⟨_ | _ | _ | _ | _ | k, hk⟩
      · exact absurd (Fin.ext rfl) hi
      · have hfin : (⟨0 + 1, hk⟩ : Fin 5) = 1 := Fin.ext rfl
        rw [hfin]; omega
      · have hfin : (⟨0 + 1 + 1, hk⟩ : Fin 5) = 2 := Fin.ext rfl
        rw [hfin]; have h1 := hd_tail 2 (by decide); simp at h1; omega
      · have hfin : (⟨0 + 1 + 1 + 1, hk⟩ : Fin 5) = 3 := Fin.ext rfl
        rw [hfin]; have h1 := hd_tail 3 (by decide); simp at h1; omega
      · have hfin : (⟨0 + 1 + 1 + 1 + 1, hk⟩ : Fin 5) = 4 := Fin.ext rfl
        rw [hfin]; have h1 := hd_tail 4 (by decide); simp at h1; omega
      · omega
    have hQ_le : ∀ i : Fin 5, (petkovsekPoly A B i).natDegree ≤ m := fun i ↦ by
      by_cases hi : i = 0
      · subst hi; exact hd0.le
      · exact (hdeg_lt i hi).le
    have htop := congrArg (fun f : K[X] ↦ f.coeff (m + Cpoly.natDegree)) heq
    rw [top_coeff_petkovsek_sum hC hQ_le u, Polynomial.coeff_zero, Fin.sum_univ_five] at htop
    have hzero_tail : ∀ i : Fin 5, i ≠ 0 → (petkovsekPoly A B i).coeff m = 0 := fun i hi ↦
      Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg_lt i hi)
    have hP0_eq : petkovsekPoly A B 0 =
        C 2 * ((X + 2) * (∏ j ∈ Finset.range 4, B.comp (X + C (j : K)))) := by
      simp only [petkovsekPoly, recPoly, Fin.val_zero, Finset.range_eq_Ico]
      rw [Finset.Ico_self, Finset.prod_empty, mul_one, ← Polynomial.C_ofNat]
      ring
    let M0 : K[X] := (X + 2) * (∏ j ∈ Finset.range 4, B.comp (X + C (j : K)))
    have hmon0 : M0.Monic := (Polynomial.monic_X_add_C 2).mul
      (Polynomial.monic_prod_of_monic _ _ fun j _ ↦ monic_comp_X_add_C hB (j : K))
    have hdeg0 : M0.natDegree = m := by
      have h := congrArg Polynomial.natDegree hP0_eq
      rw [hd0, Polynomial.natDegree_C_mul two_ne_zero] at h
      exact h.symm
    have hlc0 : M0.coeff M0.natDegree = 1 := hmon0.leadingCoeff
    have hP0_coeff : (petkovsekPoly A B 0).coeff m = 2 := by
      rw [hP0_eq, Polynomial.coeff_C_mul, ← hdeg0, hlc0, mul_one]
    rw [hP0_coeff, hzero_tail 1 (by decide), hzero_tail 2 (by decide), hzero_tail 3 (by decide),
      hzero_tail 4 (by decide)] at htop
    simp only [Fin.val_zero, pow_zero, one_mul, mul_zero, add_zero] at htop
    exact two_ne_zero htop
  have hdeg_add2 : (X + 2 : K[X]).natDegree = 1 := by
    rw [← Polynomial.C_ofNat, Polynomial.natDegree_X_add_C]
  have hdeg_sub1 : (X - 1 : K[X]).natDegree = 1 := by
    rw [← Polynomial.C_1, Polynomial.natDegree_X_sub_C]
  have hdeg_sub2 : (X - 2 : K[X]).natDegree = 1 := by
    rw [← Polynomial.C_ofNat, Polynomial.natDegree_X_sub_C]
  have hdeg_B2 : ((X - 1 : K[X]) * (X - 2)).natDegree = 2 := by
    have hne1 : (X - 1 : K[X]) ≠ 0 := by rw [← Polynomial.C_1]; exact Polynomial.X_sub_C_ne_zero 1
    have hne2 : (X - 2 : K[X]) ≠ 0 := by
      rw [← Polynomial.C_ofNat]; exact Polynomial.X_sub_C_ne_zero 2
    rw [Polynomial.natDegree_mul hne1 hne2, hdeg_sub1, hdeg_sub2]
  have hAB_one : A = 1 ∧ B = 1 ∧ u = 1 ∧ Cpoly.natDegree ≤ 2 := by
    rcases hA_cases with rfl | rfl <;> rcases hB_cases with rfl | rfl | rfl | rfl
    · obtain ⟨p0, p1, p2, p3, p4⟩ := petkovsekPoly_expand (1 : K[X]) 1
      let Pexp : Fin 5 → K[X] := ![2 * X + 4, -2 * X - 2, X ^ 2 + 3 * X + 2,
        -2 * X ^ 2 - 6 * X - 4, X ^ 2 + 3 * X + 2]
      have hP_exp : ∀ i : Fin 5, petkovsekPoly (1 : K[X]) 1 i = Pexp i := fun i ↦ by
        fin_cases i <;> simp [Pexp, p0, p1, p2, p3, p4] <;> ring
      have hQ_le : ∀ i : Fin 5, (petkovsekPoly (1 : K[X]) 1 i).natDegree ≤ 2 := fun i ↦ by
        fin_cases i
        · change (petkovsekPoly (1 : K[X]) 1 0).natDegree ≤ 2
          rw [hd0, Polynomial.natDegree_one]; decide
        · exact (hd_tail 1 (by decide)).trans (by simp [Polynomial.natDegree_one])
        · exact (hd_tail 2 (by decide)).trans (by simp [Polynomial.natDegree_one])
        · exact (hd_tail 3 (by decide)).trans (by simp [Polynomial.natDegree_one])
        · exact (hd_tail 4 (by decide)).trans (by simp [Polynomial.natDegree_one])
      obtain ⟨hu1, hquad⟩ := petkovsek_quad_constraint (m' := 0) hu hC hQ_le
        (fun i ↦ by fin_cases i <;> simp [hP_exp, Pexp, ← Polynomial.C_ofNat])
        (by simp [Fin.sum_univ_five, hP_exp, Pexp, ← Polynomial.C_ofNat]; norm_num) heq
      have hsum_lin :
          ∑ i : Fin 5, ((i : ℕ) : K) * (petkovsekPoly (1 : K[X]) 1 i).coeff 1 = -2 := by
        simp [Fin.sum_univ_five, hP_exp, Pexp, ← Polynomial.C_ofNat]; norm_num
      have hsum_con : ∑ i : Fin 5, (petkovsekPoly (1 : K[X]) 1 i).coeff 0 = 2 := by
        simp [Fin.sum_univ_five, hP_exp, Pexp, ← Polynomial.C_ofNat]
      rw [hsum_lin, hsum_con] at hquad
      have hfac : ((Cpoly.natDegree : K) - 1) * ((Cpoly.natDegree : K) - 2) = 0 := by
        linear_combination hquad
      refine ⟨rfl, rfl, hu1, ?_⟩
      rcases mul_eq_zero.mp hfac with hd1 | hd2
      · have hnat : Cpoly.natDegree = 1 :=
          Nat.cast_injective (R := K) (by simpa using sub_eq_zero.mp hd1)
        omega
      · have hnat : Cpoly.natDegree = 2 :=
          Nat.cast_injective (R := K) (by simpa using sub_eq_zero.mp hd2)
        omega
    · exact False.elim (hlt_B (by simp [hdeg_sub1]))
    · exact False.elim (hlt_B (by simp [hdeg_sub2]))
    · exact False.elim (hlt_B (by simp [hdeg_B2]))
    · exfalso
      have hdeg_lt : ∀ i : Fin 5, i ≠ 4 → (petkovsekPoly (X + 2 : K[X]) 1 i).natDegree < 6 := by
        intro i hi
        rcases i with ⟨_ | _ | _ | _ | _ | k, hk⟩
        · have hfin : (⟨0, hk⟩ : Fin 5) = 0 := Fin.ext rfl
          rw [hfin]; have h := hd0; simp [Polynomial.natDegree_one] at h; omega
        · have hfin : (⟨0 + 1, hk⟩ : Fin 5) = 1 := Fin.ext rfl
          rw [hfin]; have h := hd_tail 1 (by decide)
          simp [Polynomial.natDegree_one, hdeg_add2] at h; omega
        · have hfin : (⟨0 + 1 + 1, hk⟩ : Fin 5) = 2 := Fin.ext rfl
          rw [hfin]; have h := hd_tail 2 (by decide)
          simp [Polynomial.natDegree_one, hdeg_add2] at h; omega
        · have hfin : (⟨0 + 1 + 1 + 1, hk⟩ : Fin 5) = 3 := Fin.ext rfl
          rw [hfin]; have h := hd_tail 3 (by decide)
          simp [Polynomial.natDegree_one, hdeg_add2] at h; omega
        · exact absurd (Fin.ext rfl) hi
        · omega
      have hQ_le : ∀ i : Fin 5, (petkovsekPoly (X + 2 : K[X]) 1 i).natDegree ≤ 6 := fun i ↦ by
        by_cases hi : i = 4
        · subst hi; have h := hd_tail 4 (by decide)
          simp [Polynomial.natDegree_one, hdeg_add2] at h; omega
        · exact (hdeg_lt i hi).le
      have htop := congrArg (fun f : K[X] ↦ f.coeff (6 + Cpoly.natDegree)) heq
      rw [top_coeff_petkovsek_sum hC hQ_le u, Polynomial.coeff_zero, Fin.sum_univ_five] at htop
      have hzero_head : ∀ i : Fin 5, i ≠ 4 → (petkovsekPoly (X + 2 : K[X]) 1 i).coeff 6 = 0 :=
        fun i hi ↦ Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg_lt i hi)
      obtain ⟨_, _, _, _, p4⟩ := petkovsekPoly_expand (X + 2 : K[X]) 1
      have hP4_c6 : (petkovsekPoly (X + 2 : K[X]) 1 4).coeff 6 = 1 := by
        have hP4 : petkovsekPoly (X + 2 : K[X]) 1 4 =
            X ^ 6 + 17 * X ^ 5 + 115 * X ^ 4 + 395 * X ^ 3 + 724 * X ^ 2 + 668 * X + 240 := by
          simp [p4, Polynomial.add_comp]; ring
        rw [hP4]
        simp [← Polynomial.C_ofNat]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, h3, h4] at htop
      rw [hzero_head 0 (by decide), hzero_head 1 (by decide), hzero_head 2 (by decide),
        hzero_head 3 (by decide), hP4_c6] at htop
      simp only [mul_zero, zero_add, mul_one] at htop
      exact hu (eq_zero_of_pow_eq_zero htop)
    · exfalso
      obtain ⟨p0, p1, p2, p3, p4⟩ := petkovsekPoly_expand (X + 2 : K[X]) (X - 1)
      let Pexp : Fin 5 → K[X] :=
        ![2 * X ^ 5 + 8 * X ^ 4 + 6 * X ^ 3 - 8 * X ^ 2 - 8 * X,
          -2 * X ^ 5 - 12 * X ^ 4 - 26 * X ^ 3 - 24 * X ^ 2 - 8 * X,
          X ^ 6 + 11 * X ^ 5 + 49 * X ^ 4 + 113 * X ^ 3 + 142 * X ^ 2 + 92 * X + 24,
          -2 * X ^ 6 - 28 * X ^ 5 - 158 * X ^ 4 - 460 * X ^ 3 - 728 * X ^ 2 - 592 * X - 192,
          X ^ 6 + 17 * X ^ 5 + 115 * X ^ 4 + 395 * X ^ 3 + 724 * X ^ 2 + 668 * X + 240]
      refine impossible_deg_six_case hu hB hC hdeg_sub1 Pexp
        (fun i ↦ by fin_cases i <;> simp [Pexp, p0, p1, p2, p3, p4, Polynomial.add_comp,
          Polynomial.sub_comp] <;> ring)
        (fun i ↦ by fin_cases i <;> simp [Pexp, ← Polynomial.C_ofNat])
        4 2
        (by simp [Fin.sum_univ_five, Pexp, ← Polynomial.C_ofNat]; norm_num)
        (by simp [Fin.sum_univ_five, Pexp, ← Polynomial.C_ofNat]; norm_num)
        (by simp [Fin.sum_univ_five, Pexp, ← Polynomial.C_ofNat]; norm_num)
        (fun d hd ↦ by
          have hprod : ((d + 1 : ℕ) : K) * ((d + 2 : ℕ) : K) = 0 := by
            push_cast; linear_combination hd
          rcases mul_eq_zero.mp hprod with h1 | h2
          · exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _) h1
          · exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _) h2) heq
    · exfalso
      obtain ⟨p0, p1, p2, p3, p4⟩ := petkovsekPoly_expand (X + 2 : K[X]) (X - 2)
      let Pexp : Fin 5 → K[X] :=
        ![2 * X ^ 5 - 10 * X ^ 3 + 8 * X,
          -2 * X ^ 5 - 6 * X ^ 4 - 2 * X ^ 3 + 6 * X ^ 2 + 4 * X,
          X ^ 6 + 9 * X ^ 5 + 31 * X ^ 4 + 51 * X ^ 3 + 40 * X ^ 2 + 12 * X,
          -2 * X ^ 6 - 26 * X ^ 5 - 134 * X ^ 4 - 350 * X ^ 3 - 488 * X ^ 2 - 344 * X - 96,
          X ^ 6 + 17 * X ^ 5 + 115 * X ^ 4 + 395 * X ^ 3 + 724 * X ^ 2 + 668 * X + 240]
      refine impossible_deg_six_case hu hB hC hdeg_sub2 Pexp
        (fun i ↦ by fin_cases i <;> simp [Pexp, p0, p1, p2, p3, p4, Polynomial.add_comp,
          Polynomial.sub_comp] <;> ring)
        (fun i ↦ by fin_cases i <;> simp [Pexp, ← Polynomial.C_ofNat])
        6 6
        (by simp [Fin.sum_univ_five, Pexp, ← Polynomial.C_ofNat]; norm_num)
        (by simp [Fin.sum_univ_five, Pexp, ← Polynomial.C_ofNat]; norm_num)
        (by simp [Fin.sum_univ_five, Pexp, ← Polynomial.C_ofNat]; norm_num)
        (fun d hd ↦ by
          have hprod : ((d + 2 : ℕ) : K) * ((d + 3 : ℕ) : K) = 0 := by
            push_cast; linear_combination hd
          rcases mul_eq_zero.mp hprod with h1 | h2
          · exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _) h1
          · exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _) h2) heq
    · exact False.elim (hlt_B (by simp [hdeg_B2, hdeg_add2]))
  rcases hAB_one with ⟨rfl, rfl, rfl, hC_deg⟩
  exact quadratic_of_petkovsek_one_one hr hx_rec hC hC_deg hr_eq

/-- Specialization of the quadratic characterization to real sequences: any hypergeometric real
sequence solving the search-sum recurrence eventually equals
`n ↦ aStar * n ^ 2 + (7 * aStar - 2) * n + (6 * aStar - 2)` for some `aStar : ℝ`. -/
theorem hypergeometric_searchSumRecurrence_eq_quadratic_real {x : ℕ → ℝ}
    (hx_hyp : Seq.IsHypergeometric x) (hx_rec : IsSearchSumRecurrence x) :
    ∃ aStar : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      x n = aStar * (n : ℝ) ^ 2 + (7 * aStar - 2) * (n : ℝ) + (6 * aStar - 2) :=
  hypergeometric_searchSumRecurrence_eq_quadratic hx_hyp hx_rec

/-- Complete bidirectional characterization over any characteristic-zero field `K`: a sequence
`x : ℕ → K` is both hypergeometric and a solution of the search-sum recurrence if and only if
it eventually agrees with `quadraticRecSeq aStar` for some `aStar : K`. -/
theorem isHypergeometric_searchSumRecurrence_iff {K : Type*} [Field K] [CharZero K] (x : ℕ → K) :
    (Seq.IsHypergeometric x ∧ IsSearchSumRecurrence x) ↔
      ∃ aStar : K, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        x n = aStar * (n : K) ^ 2 + (7 * aStar - 2) * (n : K) + (6 * aStar - 2) := by
  refine ⟨fun ⟨h1, h2⟩ ↦ hypergeometric_searchSumRecurrence_eq_quadratic h1 h2, ?_⟩
  rintro ⟨aStar, N, hN⟩
  refine ⟨(isHypergeometric_quadraticRecSeq aStar).congr_eventually ⟨N, fun n hn ↦ (hN n hn).symm⟩,
    ?_⟩
  obtain ⟨M, hM3, hM⟩ := isSearchSumRecurrence_quadraticRecSeq aStar
  refine ⟨max M (N + 3), le_trans hM3 (le_max_left _ _), fun n hn ↦ ?_⟩
  rw [hN n (by omega), hN (n - 1) (by omega), hN (n - 3) (by omega)]
  exact hM n (le_trans (le_max_left _ _) hn)

private lemma quadraticRecSeq_rec {K : Type*} [Field K] [CharZero K] (aStar : K) {n : ℕ}
    (hn : 3 ≤ n) :
    quadraticRecSeq aStar n =
      quadraticRecSeq aStar (n - 1) + (2 / ((n : K) - 2)) * quadraticRecSeq aStar (n - 3) + 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, (Nat.sub_add_cancel hn).symm⟩
  have hk1 : (k : K) + 1 ≠ 0 := by
    simpa [Nat.cast_add, Nat.cast_one] using Nat.cast_ne_zero (R := K) |>.mpr (Nat.succ_ne_zero k)
  have hsub : (((k + 3 : ℕ) : K) - 2) = (k : K) + 1 := by push_cast; ring
  rw [show k + 3 - 1 = k + 2 by omega, show k + 3 - 3 = k by omega, hsub]
  simp only [quadraticRecSeq_apply, Nat.cast_add, Nat.cast_ofNat]
  field_simp
  ring

private lemma searchSumRecurrence_eq_downward {K : Type*} [Field K] [CharZero K] {x y : ℕ → K}
    {m N : ℕ}
    (hx : ∀ n : ℕ, m + 3 ≤ n → x n = x (n - 1) + (2 / ((n : K) - 2)) * x (n - 3) + 2)
    (hy : ∀ n : ℕ, m + 3 ≤ n → y n = y (n - 1) + (2 / ((n : K) - 2)) * y (n - 3) + 2)
    (hN : ∀ n : ℕ, N ≤ n → x n = y n) :
    ∀ n : ℕ, m ≤ n → x n = y n := by
  have hstep : ∀ d : ℕ, ∀ n : ℕ, m ≤ n → N - d ≤ n → x n = y n := by
    intro d
    induction d with
    | zero =>
      intro n _ hge
      exact hN n (by omega)
    | succ d ih =>
      intro n hm hge
      rcases le_or_gt (N - d) n with hge' | hlt
      · exact ih n hm hge'
      · have hx3 := hx (n + 3) (by omega)
        have hy3 := hy (n + 3) (by omega)
        have heq3 : x (n + 3) = y (n + 3) := ih (n + 3) (by omega) (by omega)
        have heq2 : x (n + 2) = y (n + 2) := ih (n + 2) (by omega) (by omega)
        rw [show n + 3 - 1 = n + 2 by omega, show n + 3 - 3 = n by omega] at hx3 hy3
        have hn1 : (n : K) + 1 ≠ 0 := by
          simpa [Nat.cast_add, Nat.cast_one] using
            Nat.cast_ne_zero (R := K) |>.mpr (Nat.succ_ne_zero n)
        have hsub : (((n + 3 : ℕ) : K) - 2) = (n : K) + 1 := by push_cast; ring
        rw [hsub] at hx3 hy3
        have hcoef : (2 : K) / ((n : K) + 1) ≠ 0 := div_ne_zero two_ne_zero hn1
        have hmul : (2 / ((n : K) + 1)) * (x n - y n) = 0 := by
          linear_combination -hx3 + hy3 + heq3 - heq2
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hcoef)
  exact fun n hm ↦ hstep N n hm (by omega)

/-- Exact (all `n ≥ 3`) bidirectional characterization over any characteristic-zero field `K`:
a sequence `x : ℕ → K` is hypergeometric and satisfies the search-sum recurrence for every `n ≥ 3`
if and only if `x = quadraticRecSeq aStar` on all of `ℕ` for some `aStar : K`. -/
theorem isHypergeometric_exact_searchSumRecurrence_iff {K : Type*} [Field K] [CharZero K]
    (x : ℕ → K) :
    (Seq.IsHypergeometric x ∧
      ∀ n : ℕ, 3 ≤ n → x n = x (n - 1) + (2 / ((n : K) - 2)) * x (n - 3) + 2) ↔
      ∃ aStar : K, x = quadraticRecSeq aStar := by
  constructor
  · rintro ⟨hhyp, hrec⟩
    obtain ⟨aStar, N, hN⟩ := hypergeometric_searchSumRecurrence_eq_quadratic hhyp ⟨3, le_rfl, hrec⟩
    refine ⟨aStar, funext fun n ↦ ?_⟩
    exact searchSumRecurrence_eq_downward (m := 0) hrec
      (fun k hk ↦ quadraticRecSeq_rec aStar hk) (fun k hk ↦ hN k hk) n (Nat.zero_le n)
  · rintro ⟨aStar, rfl⟩
    exact ⟨isHypergeometric_quadraticRecSeq aStar, fun n hn ↦ quadraticRecSeq_rec aStar hn⟩

/-- Positive-index (`n ≥ 4` recurrence, `n ≥ 1` agreement) bidirectional characterization over any
characteristic-zero field `K`: a sequence `x : ℕ → K` is hypergeometric and satisfies the
search-sum recurrence for every `n ≥ 4` if and only if `x` agrees with `quadraticRecSeq aStar` for
every `n ≥ 1` for some `aStar : K`. -/
theorem isHypergeometric_pos_searchSumRecurrence_iff {K : Type*} [Field K] [CharZero K]
    (x : ℕ → K) :
    (Seq.IsHypergeometric x ∧
      ∀ n : ℕ, 4 ≤ n → x n = x (n - 1) + (2 / ((n : K) - 2)) * x (n - 3) + 2) ↔
      ∃ aStar : K, ∀ n : ℕ, 1 ≤ n → x n = quadraticRecSeq aStar n := by
  constructor
  · rintro ⟨hhyp, hrec⟩
    obtain ⟨aStar, N, hN⟩ := hypergeometric_searchSumRecurrence_eq_quadratic hhyp
      ⟨4, by omega, hrec⟩
    exact ⟨aStar, searchSumRecurrence_eq_downward (m := 1) hrec
      (fun k hk ↦ quadraticRecSeq_rec aStar (by omega)) (fun k hk ↦ hN k hk)⟩
  · rintro ⟨aStar, h1⟩
    refine ⟨(isHypergeometric_quadraticRecSeq aStar).congr_eventually
      ⟨1, fun n hn ↦ (h1 n hn).symm⟩, fun n hn ↦ ?_⟩
    rw [h1 n (by omega), h1 (n - 1) (by omega), h1 (n - 3) (by omega)]
    exact quadraticRecSeq_rec aStar (by omega)

end Papers.arxiv_2411_10502
