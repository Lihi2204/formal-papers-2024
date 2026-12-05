module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anay Aggarwal, Manu Isaacs,
   "An Elementary Method For Fast Modular Exponentiation With Factored Modulus",
   arXiv:2401.10497, https://arxiv.org/abs/2401.10497. Original paper copyright (c) 2024
   Anay Aggarwal, Manu Isaacs, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2401_10497.InversePairs
public import Mathlib.Data.Nat.ChineseRemainder

import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Multiplicity
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 3 Algorithms for Factored Modular Exponentiation

Formalization of Section 3 Algorithms 1–4 and Examples 3.6–3.7 of Anay Aggarwal and Manu Isaacs,
*An Elementary Method For Fast Modular Exponentiation With Factored Modulus* (`arXiv:2401.10497`),
under standard Lean axioms. Operational register-machine realizations of Theorems 3.1 and 3.2
appear in `Papers.arxiv_2401_10497.FastModExpMemOpt` and
`Papers.arxiv_2401_10497.FastModExpTable`.

## Main declarations

- **Algorithms 1–3 (`algPadicVal`, inverse-pair table generation)**:
  - `Papers.arxiv_2401_10497.algPadicVal`: recursive $p$-adic valuation routine (Algorithm 1),
    proved equal to `padicValNat p n` (`algPadicVal_eq_padicValNat`) and `n.factorization p`
    (`algPadicVal_eq_factorization`).
  - `Papers.arxiv_2401_10497.pseudocodeNextInversePair` and
    `Papers.arxiv_2401_10497.pseudocodeGenerateInversePairs`: direct translation of Algorithms 2
    and 3, proved exact whenever coprime remainders hold (`pseudocodeGenerateInversePairs_getD_eq`).
  - `Papers.arxiv_2401_10497.verifiedPrimePowerInversePairs` and
    `Papers.arxiv_2401_10497.verifiedInversePairs`: Hensel-lifted and CRT-combined inverse-pair
    table builders proved equal to `Nat.inversePair F.modulus j` for all `j ≤ ell`
    (`verifiedInversePairs_getD_eq`).
- **Algorithm 4 (`fastModExp`) and worked examples**:
  - `Papers.arxiv_2401_10497.fastModExp` and `Papers.arxiv_2401_10497.fastModExp_eq_pow_mod`:
    computable factored modular exponentiation proved equal to `a ^ n % F.modulus`.
  - `Papers.arxiv_2401_10497.fastModExp_prime_pow_one` (Example 3.6, $m = p^e, t_0 = 1$) and
    `Papers.arxiv_2401_10497.fastModExp_seven_pow_123_mod_eleven_cubed` (Example 3.7,
    $7^{123} \bmod 11^3 = 1234$).

## Source correspondence

- Section 3, Algorithm 1 (`\label{vp}`, lines 373–378): `algPadicVal`.
- Section 3, Algorithms 2–3 (lines 387–420): `pseudocodeNextInversePair`,
  `pseudocodeGenerateInversePairs`, `verifiedInversePairs`.
- Section 3, Algorithm 4 (lines 428–464) & Examples 3.6–3.7 (lines 347–356): `fastModExp`,
  `fastModExp_eq_pow_mod`, `fastModExp_prime_pow_one`,
  `fastModExp_seven_pow_123_mod_eleven_cubed`.

## Formalization Notes

See `Papers/arxiv_2401_10497/InversePairs.lean` (`Source discrepancies`) for the counterexamples and
structural repairs to Algorithm 2 (`v_{m % j} > 1`) and Algorithm 4 ($\ell = 1 + \max_i \lfloor
e_i / t_i \rfloor$ and shrinking-modulus binomial updates `Nat.modBinom`) incorporated here.
-/

@[expose] public section

namespace Papers.arxiv_2401_10497

/-! ## Algorithm 1: Recursive $p$-adic Valuation -/

/-- Recursive $p$-adic valuation routine matching Algorithm 1, guarded so that
division terminates for all `n, p : ℕ` and returns `0` when `p ≤ 1` or `n = 0`. -/
def algPadicVal (n p : ℕ) : ℕ :=
  if h : 1 < p ∧ 0 < n ∧ n % p = 0 then 1 + algPadicVal (n / p) p else 0
termination_by n
decreasing_by
  exact Nat.div_lt_self h.2.1 h.1

theorem algPadicVal_def (n p : ℕ) :
    algPadicVal n p =
      if 1 < p ∧ 0 < n ∧ n % p = 0 then 1 + algPadicVal (n / p) p else 0 := by
  rw [algPadicVal]; simp only [dite_eq_ite]

@[simp, grind =]
theorem algPadicVal_zero_left (p : ℕ) : algPadicVal 0 p = 0 := by
  rw [algPadicVal_def]; simp

theorem algPadicVal_of_le_one (n : ℕ) {p : ℕ} (hp : p ≤ 1) : algPadicVal n p = 0 := by
  rw [algPadicVal_def]; simp [show ¬ (1 < p) by omega]

theorem algPadicVal_of_dvd {n p : ℕ} (hp : 1 < p) (hn : 0 < n) (hdvd : p ∣ n) :
    algPadicVal n p = 1 + algPadicVal (n / p) p := by
  rw [algPadicVal_def]; split_ifs with h
  · rfl
  · exact absurd ⟨hp, hn, Nat.mod_eq_zero_of_dvd hdvd⟩ h

theorem algPadicVal_of_not_dvd (n : ℕ) {p : ℕ} (hndvd : ¬ p ∣ n) : algPadicVal n p = 0 := by
  rw [algPadicVal_def]
  have hmod : n % p ≠ 0 := fun h ↦ hndvd (Nat.dvd_of_mod_eq_zero h)
  simp [hmod]

/-- Algorithm 1 (`algPadicVal n p`) agrees identically with `padicValNat p n` for all `n, p : ℕ`. -/
theorem algPadicVal_eq_padicValNat (n p : ℕ) : algPadicVal n p = padicValNat p n := by
  rw [Nat.padicValNat_def]
  rcases eq_or_ne p 0 with rfl | hp0
  · rw [algPadicVal_of_le_one n (by omega)]
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · exact (multiplicity_eq_zero_of_not_dvd (by simp [hn0])).symm
  · rcases eq_or_ne p 1 with rfl | hp1
    · rw [algPadicVal_of_le_one n le_rfl]; simp
    · have hp : 1 < p := by omega
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        rcases eq_or_ne n 0 with rfl | hn0
        · simp
        · have hn_pos : 0 < n := by omega
          by_cases hdvd : p ∣ n
          · have hq_lt : n / p < n := Nat.div_lt_self hn_pos hp
            rw [algPadicVal_of_dvd hp hn_pos hdvd, ih (n / p) hq_lt]
            have hmul : n = p * (n / p) := (Nat.mul_div_cancel' hdvd).symm
            have hpow1 : p ^ (1 + multiplicity p (n / p)) ∣ n := by
              conv_rhs => rw [hmul]
              rw [pow_add, pow_one]
              exact Nat.mul_dvd_mul_left p (pow_multiplicity_dvd p (n / p))
            have hpow2 : ¬ p ^ (1 + multiplicity p (n / p) + 1) ∣ n := by
              intro hd
              rw [hmul, Nat.mul_div_cancel_left _ hp.pos,
                show 1 + multiplicity p (n / p) + 1 = 1 + (multiplicity p (n / p) + 1)
                by omega, pow_add, pow_one, Nat.mul_dvd_mul_iff_left (by omega)] at hd
              have := (Nat.pow_dvd_iff_le_multiplicity (by omega : p ≠ 1)
                (Nat.div_pos (Nat.le_of_dvd hn_pos hdvd) hp.pos).ne').mp hd
              omega
            exact (multiplicity_eq_of_dvd_of_not_dvd hpow1 hpow2).symm
          · rw [algPadicVal_of_not_dvd n hdvd]
            exact (multiplicity_eq_zero_of_not_dvd hdvd).symm

/-- For prime `p` and `n ≠ 0`, `algPadicVal n p` equals the prime-factorization exponent
`n.factorization p`. -/
theorem algPadicVal_eq_factorization {n p : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    algPadicVal n p = n.factorization p := by
  by_cases hn0 : n = 0
  · exact absurd hn0 hn
  · rw [algPadicVal_eq_padicValNat, Nat.padicValNat_def, ← Nat.factorization_def n hp]

/-! ## Algorithms 2–3: Recursive and Hensel-Lifted Inverse-Pair Tables -/

/-- Direct functional translation of Algorithm 2 (`nextInversePair(i, m, L, P)`). -/
def pseudocodeNextInversePair (i m : ℕ) (L : List (ℕ × ℕ)) (P : List ℕ) : ℕ × ℕ :=
  let v := P.foldl (fun acc p ↦ acc * p ^ algPadicVal i p) 1
  let u :=
    if v = 1 then
      let pair := L.getD (m % i) (0, 0)
      (pair.1 * ((m - m / i) / pair.2)) % m
    else
      (L.getD (i / v) (0, 0)).1
  (u, v)

/-- Direct functional translation of Algorithm 3 (`generateInversePairs(ell, m, P)`). -/
def pseudocodeGenerateInversePairs (ell m : ℕ) (P : List ℕ) : List (ℕ × ℕ) :=
  (List.range (ell + 1 - 2)).foldl
    (fun L d ↦ L ++ [pseudocodeNextInversePair (d + 2) m L P])
    [(0, 0), (1, 1)]

private lemma foldl_mul_pow_algPadicVal (i : ℕ) (P : List ℕ) (init : ℕ) :
    P.foldl (fun acc p ↦ acc * p ^ algPadicVal i p) init =
      init * (P.map fun p ↦ p ^ algPadicVal i p).prod := by
  induction P generalizing init with
  | nil => simp
  | cons p ps ih => simp only [List.foldl_cons, List.map_cons, List.prod_cons, ih]; ring

private lemma list_ofFn_prod {k : ℕ} (f : Fin k → ℕ) : (List.ofFn f).prod = ∏ i, f i := by
  rw [List.ofFn_eq_map, ← List.prod_toFinset _ (List.nodup_finRange k), List.toFinset_finRange]

private lemma list_ofFn_sum {k : ℕ} (f : Fin k → ℕ) : (List.ofFn f).sum = ∑ i, f i := by
  rw [List.ofFn_eq_map, ← List.sum_toFinset _ (List.nodup_finRange k), List.toFinset_finRange]

/-- The second component computed by `pseudocodeNextInversePair` over `List.ofFn F.primes` equals
`F.modulus.primePartOf i` for every `i ≠ 0`. -/
theorem pseudocodeNextInversePair_snd_eq_primePartOf {k : ℕ} (F : Nat.FactoredModulus k)
    {i : ℕ} (hi : i ≠ 0) (L : List (ℕ × ℕ)) :
    (pseudocodeNextInversePair i F.modulus L (List.ofFn F.primes)).2 =
      Nat.primePartOf F.modulus i := by
  dsimp only [pseudocodeNextInversePair]
  rw [foldl_mul_pow_algPadicVal, one_mul, List.map_ofFn, Function.comp_def, list_ofFn_prod,
    Nat.primePartOf_of_ne_zero F.modulus hi, F.primeFactors_modulus,
    Finset.prod_image (fun a _ b _ hab ↦ F.injective_primes hab)]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [algPadicVal_eq_padicValNat]

/-- Whenever `L` holds exact inverse pairs below `i`, `2 ≤ i < F.modulus`, and coprime `i` has
coprime remainder `F.modulus % i`, Algorithm 2 (`pseudocodeNextInversePair`) produces
`F.modulus.inversePair i`. -/
theorem pseudocodeNextInversePair_eq_inversePair {k : ℕ} (F : Nat.FactoredModulus k)
    {i : ℕ} (hi2 : 2 ≤ i) (him : i < F.modulus) (L : List (ℕ × ℕ))
    (hL : ∀ r < i, L.getD r (0, 0) = Nat.inversePair F.modulus r)
    (hcop_mod : Nat.primePartOf F.modulus i = 1 → Nat.Coprime (F.modulus % i) F.modulus) :
    pseudocodeNextInversePair i F.modulus L (List.ofFn F.primes) = Nat.inversePair F.modulus i := by
  have hi0 : i ≠ 0 := by omega
  have hm_gt1 : 1 < F.modulus := by omega
  have hv_eq := pseudocodeNextInversePair_snd_eq_primePartOf F hi0 L
  dsimp only [pseudocodeNextInversePair] at hv_eq ⊢
  refine Prod.ext ?_ (hv_eq.trans (Nat.inversePair_snd F.modulus i).symm)
  set v := (List.ofFn F.primes).foldl (fun acc p ↦ acc * p ^ algPadicVal i p) 1
  split_ifs with hv1
  · have hvp1 : Nat.primePartOf F.modulus i = 1 := hv_eq.symm.trans hv1
    have hcop_i : Nat.Coprime i F.modulus := (Nat.primePartOf_eq_one_iff (by omega) hi0).mp hvp1
    have hmod_cop := hcop_mod hvp1
    have hr_lt : F.modulus % i < i := Nat.mod_lt F.modulus (by omega)
    have hr_ne : F.modulus % i ≠ 0 := by
      intro hr0; rw [hr0, Nat.coprime_zero_left] at hmod_cop; omega
    rw [hL (F.modulus % i) hr_lt, Nat.inversePair_snd,
      (Nat.primePartOf_eq_one_iff (by omega) hr_ne).mpr hmod_cop, Nat.div_one,
      Nat.inversePair_rec_of_coprime_mod hm_gt1 hcop_i hmod_cop, ← ZMod.val_natCast]
    have : NeZero F.modulus := ⟨by omega⟩
    dsimp only; congr 1
    have hdiv : (((F.modulus : ℤ) / (i : ℤ) : ℤ) : ZMod F.modulus) =
        ((F.modulus / i : ℕ) : ZMod F.modulus) := by
      rw [← Int.natCast_ediv, Int.cast_natCast]
    rw [Nat.cast_mul, Nat.cast_sub (Nat.div_le_self F.modulus i), ZMod.natCast_self, zero_sub,
      hdiv]
    simp only [Int.cast_natCast]
    ring
  · have hv_pos : 0 < Nat.primePartOf F.modulus i := Nat.primePartOf_pos F.modulus hi0
    have hv_ne1 : Nat.primePartOf F.modulus i ≠ 1 := hv_eq ▸ hv1
    rcases Nat.inversePair_rec_of_one_lt_primePartOf
        (by omega : 1 < Nat.primePartOf F.modulus i) with
      ⟨hu_eq, _, hlt_i⟩
    rw [hv_eq, hL (i / Nat.primePartOf F.modulus i) hlt_i, hu_eq]

/-- Algorithm 3 (`pseudocodeGenerateInversePairs`) builds the exact inverse-pair table for all
`j ≤ ell` whenever `1 ≤ ell < F.modulus` and every coprime `2 ≤ i ≤ ell` satisfies
`Nat.Coprime (F.modulus % i) F.modulus` (in particular, unconditionally for prime moduli). -/
theorem pseudocodeGenerateInversePairs_getD_eq {k : ℕ} (F : Nat.FactoredModulus k)
    {ell : ℕ} (hell1 : 1 ≤ ell) (hellm : ell < F.modulus)
    (hcop_mod : ∀ i, 2 ≤ i → i ≤ ell →
      Nat.primePartOf F.modulus i = 1 → Nat.Coprime (F.modulus % i) F.modulus) :
    ∀ j ≤ ell,
      (pseudocodeGenerateInversePairs ell F.modulus (List.ofFn F.primes)).getD j (0, 0) =
        Nat.inversePair F.modulus j := by
  have hm_gt1 : 1 < F.modulus := by omega
  have hfold : ∀ s, s ≤ ell + 1 - 2 →
      let L := (List.range s).foldl
        (fun L d ↦ L ++ [pseudocodeNextInversePair (d + 2) F.modulus L (List.ofFn F.primes)])
        [(0, 0), (1, 1)]
      L.length = s + 2 ∧ ∀ j < s + 2, L.getD j (0, 0) = Nat.inversePair F.modulus j := by
    intro s; induction s with
    | zero =>
      intro _; refine ⟨rfl, fun j hj ↦ ?_⟩
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp [Nat.inversePair_one hm_gt1]
    | succ s ih =>
      intro hs; rcases ih (by omega) with ⟨hlen, hget⟩
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set L := (List.range s).foldl
        (fun L d ↦ L ++ [pseudocodeNextInversePair (d + 2) F.modulus L (List.ofFn F.primes)])
        [(0, 0), (1, 1)]
      have hnext := pseudocodeNextInversePair_eq_inversePair F (by omega) (by omega) L
        (fun r hr ↦ hget r (by omega)) (hcop_mod (s + 2) (by omega) (by omega))
      refine ⟨by simp [hlen], fun j hj ↦ ?_⟩
      by_cases hj_last : j = s + 2
      · subst hj_last; simp [List.getD_eq_getElem?_getD, hlen, hnext]
      · have hj_lt : j < s + 2 := by omega
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (hlen ▸ hj_lt)] at *
        exact hget j hj_lt
  rcases hfold (ell + 1 - 2) le_rfl with ⟨_, hget⟩
  exact fun j hj ↦ hget j (by omega)

/-- Hensel-repaired single-step inverse-pair transition modulo a prime power $p^e$. -/
def verifiedPrimePowerNextInversePair (p e j : ℕ) (L : List (ℕ × ℕ)) : ℕ × ℕ :=
  let m := p ^ e
  let v := p ^ algPadicVal j p
  let u :=
    if 1 < v then
      (L.getD (j / v) (0, 0)).1
    else if m ≤ j then
      (L.getD (j % m) (0, 0)).1
    else
      let q := m / j
      let r := m % j
      let vr := p ^ algPadicVal r p
      let ur := (L.getD r (0, 0)).1
      let x0 := (m - ((q / vr) * ur) % m) % m
      (x0 * ((2 * m + 2 - (j * x0) % m) % m)) % m
  (u, v)

/-- Hensel-repaired inverse-pair table for `0 ≤ j ≤ ell` modulo a prime power $p^e$. -/
def verifiedPrimePowerInversePairs (p e ell : ℕ) : List (ℕ × ℕ) :=
  (List.range (ell + 1 - 2)).foldl
    (fun L d ↦ L ++ [verifiedPrimePowerNextInversePair p e (d + 2) L])
    [(0, 0), (1 % (p ^ e), 1)]

lemma primePartOf_prime_pow_eq {p e j : ℕ} (hp : p.Prime) (he : 1 ≤ e) (hj : j ≠ 0) :
    Nat.primePartOf (p ^ e) j = p ^ algPadicVal j p := by
  rw [Nat.primePartOf_of_ne_zero _ hj, Nat.primeFactors_pow p (by omega), hp.primeFactors,
    Finset.prod_singleton, algPadicVal_eq_padicValNat]

lemma hensel_zmod_cast {m j q vr ur : ℕ} (hm_pos : 0 < m) :
    let x0 := (m - ((q / vr) * ur) % m) % m
    ((x0 * ((2 * m + 2 - (j * x0) % m) % m) : ℕ) : ZMod m) =
      (-((q / vr : ℕ) : ZMod m) * (ur : ZMod m)) *
        (2 - (j : ZMod m) * (-((q / vr : ℕ) : ZMod m) * (ur : ZMod m))) := by
  set x0 := (m - ((q / vr) * ur) % m) % m
  have hx0_raw : ((m - ((q / vr) * ur) % m : ℕ) : ZMod m) =
      -((q / vr : ℕ) : ZMod m) * (ur : ZMod m) := by
    rw [Nat.cast_sub (le_of_lt (Nat.mod_lt _ hm_pos)), ZMod.natCast_self, zero_sub,
      ZMod.natCast_mod, Nat.cast_mul]; ring
  have hx0 : (x0 : ZMod m) = -((q / vr : ℕ) : ZMod m) * (ur : ZMod m) := by
    dsimp only [x0]; rw [ZMod.natCast_mod, hx0_raw]
  have hsub_le : (j * x0) % m ≤ 2 * m + 2 := by
    have := Nat.mod_lt (j * x0) hm_pos; omega
  have h2 : (((2 * m + 2 - (j * x0) % m : ℕ)) : ZMod m) =
      2 - (j : ZMod m) * (x0 : ZMod m) := by
    rw [Nat.cast_sub hsub_le, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self,
      ZMod.natCast_mod, Nat.cast_mul]; norm_num
  dsimp only
  rw [Nat.cast_mul, ZMod.natCast_mod, ZMod.natCast_mod, h2, hx0_raw, hx0]

/-- Correctness of `verifiedPrimePowerInversePairs` for any prime power $p^e$ ($e \ge 1$). -/
theorem verifiedPrimePowerInversePairs_getD_eq {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) (ell : ℕ) :
    ∀ j ≤ ell,
      (verifiedPrimePowerInversePairs p e ell).getD j (0, 0) = Nat.inversePair (p ^ e) j := by
  have hm_gt1 : 1 < p ^ e := Nat.one_lt_pow (by omega) hp.one_lt
  have hstep : ∀ j L, 2 ≤ j → (∀ r < j, L.getD r (0, 0) = Nat.inversePair (p ^ e) r) →
      verifiedPrimePowerNextInversePair p e j L = Nat.inversePair (p ^ e) j := by
    intro j L hj2 hL
    have hj0 : j ≠ 0 := by omega
    have hv_eq : p ^ algPadicVal j p = Nat.primePartOf (p ^ e) j :=
      (primePartOf_prime_pow_eq hp he hj0).symm
    have hv_pos : 0 < Nat.primePartOf (p ^ e) j := Nat.primePartOf_pos _ hj0
    refine Prod.ext ?_ (hv_eq.trans (Nat.inversePair_snd (p ^ e) j).symm)
    dsimp only [verifiedPrimePowerNextInversePair]
    split_ifs with hv1 hmj
    · rw [hv_eq]
      rcases Nat.inversePair_rec_of_one_lt_primePartOf (hv_eq ▸ hv1) with ⟨hu, _, hlt⟩
      rw [hL (j / Nat.primePartOf (p ^ e) j) hlt, hu]
    · have hj_mod_lt : j % p ^ e < j := (Nat.mod_lt j (by omega)).trans_le hmj
      have hv_ne1 : ¬ 1 < Nat.primePartOf (p ^ e) j := hv_eq ▸ hv1
      have hv_one : Nat.primePartOf (p ^ e) j = 1 := by omega
      have hcop_j : Nat.Coprime j (p ^ e) :=
        (Nat.primePartOf_eq_one_iff (by omega) hj0).mp hv_one
      have hmod_ne : j % p ^ e ≠ 0 := by
        intro h0; have hdvd : p ^ e ∣ j := Nat.dvd_of_mod_eq_zero h0
        have := Nat.le_of_dvd (by omega) (hcop_j.gcd_eq_one ▸ Nat.dvd_gcd hdvd dvd_rfl); omega
      have hcop_mod : Nat.Coprime (j % p ^ e) (p ^ e) :=
        Nat.coprime_iff_gcd_eq_one.mpr (by rw [← Nat.gcd_rec, Nat.gcd_comm, hcop_j.gcd_eq_one])
      rw [hL (j % p ^ e) hj_mod_lt,
        Nat.inversePair_fst_of_coprime (by omega) hj0 hcop_j,
        Nat.inversePair_fst_of_coprime (by omega) hmod_ne hcop_mod,
        ZMod.natCast_mod]
    · have hv_ne1 : ¬ 1 < Nat.primePartOf (p ^ e) j := hv_eq ▸ hv1
      have hv_one : Nat.primePartOf (p ^ e) j = 1 := by omega
      have hcop_j : Nat.Coprime j p :=
        ((Nat.primePartOf_eq_one_iff (by omega) hj0).mp hv_one).coprime_dvd_right
          (dvd_pow_self p (by omega))
      have hjm : j < p ^ e := Nat.lt_of_not_ge hmj
      have hr_lt : p ^ e % j < j := Nat.mod_lt _ (by omega)
      rcases Nat.inversePair_prime_pow_hensel_rec hp hj2 hjm hcop_j with ⟨_, _, hu_eq⟩
      have hr_ne : p ^ e % j ≠ 0 := by
        intro h0; have hdvd : j ∣ p ^ e := Nat.dvd_of_mod_eq_zero h0
        have := Nat.le_of_dvd (by omega)
          ((hcop_j.pow_right e).gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hdvd)
        omega
      have : NeZero (p ^ e) := ⟨by omega⟩
      rw [hL (p ^ e % j) hr_lt, ← primePartOf_prime_pow_eq hp he hr_ne, ← hu_eq,
        ← ZMod.val_natCast, hensel_zmod_cast (by omega)]
  have hfold : ∀ s,
      let L := (List.range s).foldl
        (fun L d ↦ L ++ [verifiedPrimePowerNextInversePair p e (d + 2) L])
        [(0, 0), (1 % (p ^ e), 1)]
      L.length = s + 2 ∧ ∀ j < s + 2, L.getD j (0, 0) = Nat.inversePair (p ^ e) j := by
    intro s; induction s with
    | zero =>
      refine ⟨rfl, fun j hj ↦ ?_⟩
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · simp
      · simp [Nat.inversePair_one hm_gt1, Nat.mod_eq_of_lt hm_gt1]
    | succ s ih =>
      rcases ih with ⟨hlen, hget⟩
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set L := (List.range s).foldl
        (fun L d ↦ L ++ [verifiedPrimePowerNextInversePair p e (d + 2) L])
        [(0, 0), (1 % (p ^ e), 1)]
      refine ⟨by simp [hlen], fun j hj ↦ ?_⟩
      by_cases hj_last : j = s + 2
      · subst hj_last
        simp [List.getD_eq_getElem?_getD, hlen, hstep (s + 2) L (by omega)
          (fun r hr ↦ hget r (by omega))]
      · have hj_lt : j < s + 2 := by omega
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (hlen ▸ hj_lt)] at *
        exact hget j hj_lt
  rcases hfold (ell + 1 - 2) with ⟨_, hget⟩
  exact fun j hj ↦ hget j (by omega)

lemma pairwise_coprime_prime_powers {k : ℕ} (F : Nat.FactoredModulus k) :
    (List.finRange k).Pairwise (Function.onFun Nat.Coprime fun i ↦ F.primes i ^ F.exps i) := by
  rw [List.pairwise_iff_getElem]
  intro a b ha hb hab
  simp only [List.getElem_finRange, Function.onFun]
  refine (F.coprime_primes ?_).pow _ _
  intro heq; have := congrArg Fin.val heq; simp at this; omega

/-- Verified inverse-pair table for any `F : Nat.FactoredModulus k` over `0 ≤ j ≤ ell`, built
from the prime-power Hensel tables `verifiedPrimePowerInversePairs` via CRT. -/
def verifiedInversePairs {k : ℕ} (F : Nat.FactoredModulus k) (ell : ℕ) : List (ℕ × ℕ) :=
  let tables : Fin k → List (ℕ × ℕ) :=
    fun i ↦ verifiedPrimePowerInversePairs (F.primes i) (F.exps i) ell
  (List.range (ell + 1)).map fun j ↦
    if j = 0 then (0, 0)
    else
      let v := ∏ i : Fin k, ((tables i).getD j (0, 0)).2
      let u := (Nat.chineseRemainderOfList
        (fun i : Fin k ↦
          ((v / ((tables i).getD j (0, 0)).2) * ((tables i).getD j (0, 0)).1) %
            (F.primes i ^ F.exps i))
        (fun i : Fin k ↦ F.primes i ^ F.exps i)
        (List.finRange k)
        (pairwise_coprime_prime_powers F) : ℕ)
      (u, v)

theorem verifiedInversePairs_length {k : ℕ} (F : Nat.FactoredModulus k) (ell : ℕ) :
    (verifiedInversePairs F ell).length = ell + 1 := by
  simp [verifiedInversePairs]

/-- Every entry `j ≤ ell` of `verifiedInversePairs F ell` equals `Nat.inversePair F.modulus j`. -/
theorem verifiedInversePairs_getD_eq {k : ℕ} (F : Nat.FactoredModulus k) (ell : ℕ) :
    ∀ j ≤ ell, (verifiedInversePairs F ell).getD j (0, 0) = Nat.inversePair F.modulus j := by
  intro j hj
  simp only [verifiedInversePairs, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (by omega : j < ell + 1), Option.map_some, Option.getD_some]
  rcases eq_or_ne j 0 with rfl | hj0
  · simp
  · split_ifs with h0
    · exact absurd h0 hj0
    have htab : ∀ i : Fin k,
        (verifiedPrimePowerInversePairs (F.primes i) (F.exps i) ell).getD j (0, 0) =
          Nat.inversePair (F.primes i ^ F.exps i) j :=
      fun i ↦ verifiedPrimePowerInversePairs_getD_eq (F.prime_primes i) (F.one_le_exps i) ell j hj
    have hv_eq :
        (∏ i : Fin k, ((verifiedPrimePowerInversePairs (F.primes i) (F.exps i) ell).getD j
          (0, 0)).2) = Nat.primePartOf F.modulus j := by
      rw [Nat.primePartOf_of_ne_zero F.modulus hj0, F.primeFactors_modulus,
        Finset.prod_image (fun a _ b _ hab ↦ F.injective_primes hab)]
      exact Finset.prod_congr rfl fun i _ ↦ by
        rw [htab i, Nat.inversePair_snd,
          primePartOf_prime_pow_eq (F.prime_primes i) (F.one_le_exps i) hj0,
          algPadicVal_eq_padicValNat]
    refine Prod.ext ?_ (hv_eq.trans (Nat.inversePair_snd F.modulus j).symm)
    have hprod_eq : ((List.finRange k).map fun i : Fin k ↦ F.primes i ^ F.exps i).prod =
        F.modulus := by
      rw [F.modulus_def, ← list_ofFn_prod, List.ofFn_eq_map]
    set crt := Nat.chineseRemainderOfList
      (fun i : Fin k ↦
        (((∏ r : Fin k,
            ((verifiedPrimePowerInversePairs (F.primes r) (F.exps r) ell).getD j (0, 0)).2) /
          ((verifiedPrimePowerInversePairs (F.primes i) (F.exps i) ell).getD j (0, 0)).2) *
          ((verifiedPrimePowerInversePairs (F.primes i) (F.exps i) ell).getD j (0, 0)).1) %
          (F.primes i ^ F.exps i))
      (fun i : Fin k ↦ F.primes i ^ F.exps i)
      (List.finRange k) (pairwise_coprime_prime_powers F)
    have hcrt_lt : (crt : ℕ) < F.modulus := hprod_eq ▸ Nat.chineseRemainderOfList_lt_prod _ _
      (List.finRange k) (pairwise_coprime_prime_powers F)
      (fun i _ ↦ (Nat.pow_pos (F.prime_primes i).pos).ne')
    have : NeZero F.modulus := ⟨F.modulus_pos.ne'⟩
    have hmul_modEq : (j / Nat.primePartOf F.modulus j) * (crt : ℕ) ≡ 1 [MOD F.modulus] := by
      rw [← hprod_eq, Nat.modEq_list_map_prod_iff (pairwise_coprime_prime_powers F)]
      intro i _
      have hi_modEq : (crt : ℕ) ≡
          ((Nat.primePartOf F.modulus j / Nat.primePartOf (F.primes i ^ F.exps i) j) *
            (Nat.inversePair (F.primes i ^ F.exps i) j).1) % (F.primes i ^ F.exps i)
          [MOD F.primes i ^ F.exps i] := by
        refine (crt.prop i (List.mem_finRange i)).trans ?_
        rw [hv_eq, htab i, Nat.inversePair_snd]
      have hpe_pos : 0 < F.primes i ^ F.exps i := Nat.pow_pos (F.prime_primes i).pos
      have : NeZero (F.primes i ^ F.exps i) := ⟨hpe_pos.ne'⟩
      have hv_dvd_v : Nat.primePartOf (F.primes i ^ F.exps i) j ∣ Nat.primePartOf F.modulus j := by
        rw [primePartOf_prime_pow_eq (F.prime_primes i) (F.one_le_exps i) hj0,
          algPadicVal_eq_padicValNat, Nat.primePartOf_of_ne_zero F.modulus hj0,
          F.primeFactors_modulus, Finset.prod_image (fun a _ b _ hab ↦ F.injective_primes hab)]
        exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      have hquot_rel :
          Nat.primePartOf (F.primes i ^ F.exps i) j *
              ((Nat.primePartOf F.modulus j / Nat.primePartOf (F.primes i ^ F.exps i) j) *
                (j / Nat.primePartOf F.modulus j)) =
            Nat.primePartOf (F.primes i ^ F.exps i) j *
              (j / Nat.primePartOf (F.primes i ^ F.exps i) j) := by
        calc Nat.primePartOf (F.primes i ^ F.exps i) j *
              ((Nat.primePartOf F.modulus j / Nat.primePartOf (F.primes i ^ F.exps i) j) *
                (j / Nat.primePartOf F.modulus j))
            = Nat.primePartOf F.modulus j * (j / Nat.primePartOf F.modulus j) := by
                rw [← mul_assoc, Nat.mul_div_cancel' hv_dvd_v]
          _ = j := Nat.mul_div_cancel' (Nat.primePartOf_dvd F.modulus j)
          _ = Nat.primePartOf (F.primes i ^ F.exps i) j *
                (j / Nat.primePartOf (F.primes i ^ F.exps i) j) :=
              (Nat.mul_div_cancel' (Nat.primePartOf_dvd _ j)).symm
      have hqr := Nat.eq_of_mul_eq_mul_left (Nat.primePartOf_pos _ hj0) hquot_rel
      have hcrt_z : ((crt : ℕ) : ZMod (F.primes i ^ F.exps i)) =
          ((Nat.primePartOf F.modulus j / Nat.primePartOf (F.primes i ^ F.exps i) j : ℕ) :
            ZMod (F.primes i ^ F.exps i)) *
          ((Nat.inversePair (F.primes i ^ F.exps i) j).1 : ZMod (F.primes i ^ F.exps i)) := by
        have h2 := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hi_modEq
        rwa [ZMod.natCast_mod, Nat.cast_mul] at h2
      have hi_inv_z : ((j / Nat.primePartOf (F.primes i ^ F.exps i) j : ℕ) :
            ZMod (F.primes i ^ F.exps i)) *
          ((Nat.inversePair (F.primes i ^ F.exps i) j).1 : ZMod (F.primes i ^ F.exps i)) = 1 := by
        rw [Nat.inversePair_fst_of_ne_zero _ hj0]
        rw [ZMod.natCast_zmod_val,
          ZMod.coe_mul_inv_eq_one _ (Nat.coprime_div_primePartOf hpe_pos.ne' hj0)]
      have hz1 : (((j / Nat.primePartOf F.modulus j) * (crt : ℕ) : ℕ) :
          ZMod (F.primes i ^ F.exps i)) = 1 := by
        calc (((j / Nat.primePartOf F.modulus j) * (crt : ℕ) : ℕ) : ZMod (F.primes i ^ F.exps i))
            = (((Nat.primePartOf F.modulus j / Nat.primePartOf (F.primes i ^ F.exps i) j) *
                (j / Nat.primePartOf F.modulus j) : ℕ) : ZMod (F.primes i ^ F.exps i)) *
              ((Nat.inversePair (F.primes i ^ F.exps i) j).1 : ZMod (F.primes i ^ F.exps i)) := by
              rw [Nat.cast_mul, hcrt_z, Nat.cast_mul]; ring
          _ = ((j / Nat.primePartOf (F.primes i ^ F.exps i) j : ℕ) :
                ZMod (F.primes i ^ F.exps i)) *
              ((Nat.inversePair (F.primes i ^ F.exps i) j).1 : ZMod (F.primes i ^ F.exps i)) := by
              rw [hqr]
          _ = 1 := hi_inv_z
      have h1 :=
        (ZMod.natCast_eq_natCast_iff ((j / Nat.primePartOf F.modulus j) * (crt : ℕ)) 1 _).mp
          (by simpa [Nat.cast_one] using hz1)
      simpa [hprod_eq] using h1
    rw [Nat.inversePair_fst_of_ne_zero F.modulus hj0]
    have hcast :
        ((j / Nat.primePartOf F.modulus j : ℕ) : ZMod F.modulus) * ((crt : ℕ) : ZMod F.modulus) =
          1 := by
      rw [← Nat.cast_mul, ← Nat.cast_one]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmul_modEq
    rw [ZMod.inv_eq_of_mul_eq_one F.modulus _ _ hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hcrt_lt]

/-! ## Algorithm 4: Factored Modular Exponentiation and Worked Examples -/

/-- Computable factored modular exponentiation implementing Algorithm 4 (`FastModExp`) with the
corrected truncation length `F.truncLen t` and shrinking-modulus binomial update `Nat.modBinom`. -/
def fastModExp {k : ℕ} (F : Nat.FactoredModulus k) (t : Fin k → ℕ) (a n : ℕ) : ℕ :=
  let Φ := F.subTotient t
  let r := n % Φ
  let q := n / Φ
  let m := F.modulus
  let c := (a ^ Φ % m + m - 1) % m
  let ell := F.truncLen t
  let steps := min ell (q + 1)
  let loopRes := (List.range steps).foldl
    (fun (acc : ℕ × ℕ × ℕ × ℕ) i ↦
      let (sum, cExp, binom, B) := acc
      let sum' := (sum + binom * cExp) % m
      let cExp' := (cExp * c) % m
      let d := B.gcd (i + 1)
      let B' := B / d
      let w := (i + 1) / d
      let x := (binom * ((q % B + B - i % B) % B)) % B
      let binom' := ((x / d) * (((w : ZMod B')⁻¹).val)) % B'
      (sum', cExp', binom', B'))
    (0, 1 % m, 1 % m, m)
  (loopRes.1 * (a ^ r % m)) % m

lemma c_zmod_cast {m a phi : ℕ} (hm_pos : 0 < m) (hc_pos : 1 ≤ a ^ phi % m) :
    (((a ^ phi % m + m - 1) % m : ℕ) : ZMod m) = (a : ZMod m) ^ phi - 1 := by
  have hlt : a ^ phi % m - 1 < m := Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt _ hm_pos)
  have hadd : a ^ phi % m + m - 1 = (a ^ phi % m - 1) + m := by omega
  rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hlt, Nat.cast_sub hc_pos,
    ZMod.natCast_mod, Nat.cast_pow, Nat.cast_one]

/-- Correctness of `fastModExp`: for any `F : Nat.FactoredModulus k`, exponent parameters
$1 \le t_i \le e_i$, and $\gcd(a, F.\mathrm{modulus}) = 1$,
`fastModExp F t a n = a ^ n % F.modulus`. -/
theorem fastModExp_eq_pow_mod {k : ℕ} (F : Nat.FactoredModulus k)
    {t : Fin k → ℕ} (ht : ∀ i, 1 ≤ t i ∧ t i ≤ F.exps i)
    {a : ℕ} (ha : Nat.Coprime a F.modulus) (n : ℕ) :
    fastModExp F t a n = a ^ n % F.modulus := by
  rcases eq_or_ne F.modulus 1 with hm1 | hm_ne1
  · dsimp only [fastModExp]; rw [hm1]; simp [Nat.mod_one]
  have hm_pos : 0 < F.modulus := F.modulus_pos
  set Φ := F.subTotient t; set r := n % Φ; set q := n / Φ; set m := F.modulus
  set c := (a ^ Φ % m + m - 1) % m
  have hc_pos := (F.subModulus_dvd_pow_subTotient_mod_sub_one ht ha (by omega : 1 < m)).1
  have hloop : ∀ s,
      let acc := (List.range s).foldl
        (fun (acc : ℕ × ℕ × ℕ × ℕ) i ↦
          let (sum, cExp, binom, B) := acc
          let sum' := (sum + binom * cExp) % m
          let cExp' := (cExp * c) % m
          let d := B.gcd (i + 1)
          let B' := B / d
          let w := (i + 1) / d
          let x := (binom * ((q % B + B - i % B) % B)) % B
          let binom' := ((x / d) * (((w : ZMod B')⁻¹).val)) % B'
          (sum', cExp', binom', B'))
        (0, 1 % m, 1 % m, m)
      acc.1 = (∑ i ∈ Finset.range s, Nat.modBinom m q i * c ^ i) % m ∧
        acc.2.1 = c ^ s % m ∧ acc.2.2.1 = Nat.modBinom m q s ∧
        acc.2.2.2 = Nat.binomModulus m s := by
    intro s; induction s with
    | zero => simp
    | succ s ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rcases ih with ⟨hsum, hcExp, hbinom, hB⟩
      dsimp only; rw [hsum, hcExp, hbinom, hB]
      refine ⟨?_, ?_, rfl, rfl⟩
      · rw [Finset.sum_range_succ, Nat.add_mod, Nat.mod_mod, Nat.mul_mod, Nat.mod_mod,
          ← Nat.mul_mod, ← Nat.add_mod]
      · rw [pow_succ, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  dsimp only [fastModExp]
  rw [(hloop (min (F.truncLen t) (q + 1))).1]
  have hzmod := ZMod.pow_eq_pow_mod_mul_modBinom_sum F ht ha n
  dsimp only at hzmod
  have hval := congrArg ZMod.val hzmod
  rw [← Nat.cast_pow, ZMod.val_natCast, ZMod.val_mul, ← Nat.cast_pow, ZMod.val_natCast,
    Nat.mul_comm] at hval
  have hsum_cast :
      (((∑ i ∈ Finset.range (min (F.truncLen t) (q + 1)), Nat.modBinom m q i * c ^ i) : ℕ) :
        ZMod m).val =
      (∑ i ∈ Finset.range (min (F.truncLen t) (q + 1)),
        (Nat.modBinom m q i : ZMod m) * ((a : ZMod m) ^ Φ - 1) ^ i).val := by
    congr 1; rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Nat.cast_mul, Nat.cast_pow, c_zmod_cast hm_pos hc_pos]
  rw [ZMod.val_natCast] at hsum_cast
  rw [Nat.mul_mod, hsum_cast, ← Nat.mul_mod, ← hval]
/-- Example 3.6 ($k = 1, m = p^e, t_0 = 1$): `fastModExp` computes $a^n \bmod p^e$ using the
$(e)$-term truncated binomial expansion in $(a^{p-1} - 1)^i \pmod{p^e}$. -/
theorem fastModExp_prime_pow_one {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) {a : ℕ}
    (ha : Nat.Coprime a p) (n : ℕ) :
    let F : Nat.FactoredModulus 1 :=
      { primes := fun _ ↦ p
        exps := fun _ ↦ e
        injective_primes := fun _ _ _ ↦ Subsingleton.elim _ _
        prime_primes := fun _ ↦ hp
        one_le_exps := fun _ ↦ he }
    fastModExp F (fun _ ↦ 1) a n = a ^ n % (p ^ e) ∧
      (a : ZMod (p ^ e)) ^ n =
        (a : ZMod (p ^ e)) ^ (n % (p - 1)) *
          ∑ i ∈ Finset.range e,
            ((n / (p - 1)).choose i : ZMod (p ^ e)) * ((a : ZMod (p ^ e)) ^ (p - 1) - 1) ^ i := by
  intro F
  have hmod : F.modulus = p ^ e := by simp [Nat.FactoredModulus.modulus_def, F]
  have hcop : Nat.Coprime a F.modulus := hmod ▸ ha.pow_right e
  have ht : ∀ i : Fin 1, 1 ≤ (fun _ : Fin 1 ↦ 1) i ∧ (fun _ : Fin 1 ↦ 1) i ≤ F.exps i :=
    fun _ ↦ ⟨le_rfl, he⟩
  refine ⟨by rw [fastModExp_eq_pow_mod F ht hcop n, hmod], ?_⟩
  have hz := ZMod.pow_eq_pow_mod_mul_truncBinom F ht hcop n
  dsimp only at hz
  have hphi : F.subTotient (fun _ ↦ 1) = p - 1 := by
    simp [Nat.FactoredModulus.subTotient_def, F]
  have hlen : F.truncLen (fun _ ↦ 1) = e + 1 := by
    simp [Nat.FactoredModulus.truncLen_def, F, Nat.add_comm]
  rw [hphi, hlen, hmod] at hz
  have hc_prop := F.subModulus_dvd_pow_subTotient_mod_sub_one ht hcop
    (hmod ▸ Nat.one_lt_pow (by omega) hp.one_lt)
  have hT : F.subModulus (fun _ ↦ 1) = p := by
    simp [Nat.FactoredModulus.subModulus_def, F]
  have hc_cast : (((a ^ (p - 1)) % (p ^ e) - 1 : ℕ) : ZMod (p ^ e)) =
      (a : ZMod (p ^ e)) ^ (p - 1) - 1 := by
    rw [← hphi, ← hmod, Nat.cast_sub hc_prop.1, ZMod.natCast_mod, Nat.cast_pow, Nat.cast_one]
  have hv_e : ((a : ZMod (p ^ e)) ^ (p - 1) - 1) ^ e = 0 := by
    rw [← hc_cast, ← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    rw [hphi, hT, hmod] at hc_prop
    exact pow_dvd_pow_of_dvd hc_prop.2 e
  rw [hz, Finset.sum_range_succ, hv_e, mul_zero, add_zero]

/-- Example 3.7: `fastModExp` applied to $7^{123} \bmod 11^3$ with $t_0 = 1$ evaluates to `1234`. -/
theorem fastModExp_seven_pow_123_mod_eleven_cubed :
    fastModExp Nat.factoredElevenCubed (fun _ ↦ 1) 7 123 = 1234 := by
  have hcop : Nat.Coprime 7 Nat.factoredElevenCubed.modulus := by
    rw [Nat.modulus_factoredElevenCubed]; decide
  have ht : ∀ i : Fin 1, 1 ≤ (fun _ : Fin 1 ↦ 1) i ∧
      (fun _ : Fin 1 ↦ 1) i ≤ Nat.factoredElevenCubed.exps i := by decide
  rw [fastModExp_eq_pow_mod Nat.factoredElevenCubed ht hcop 123,
    Nat.modulus_factoredElevenCubed]
  norm_num

/-! ## Shared Logarithmic Complexity Helpers -/

lemma log2_mono {a b : ℕ} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_cases ha : Nat.log2 a = 0
  · simp [ha]
  · have ha0 : a ≠ 0 := by rintro rfl; simp at ha
    have h2a : 2 ^ Nat.log2 a ≤ a := (Nat.le_log2 ha0).mp le_rfl
    exact (Nat.le_log2 (by omega)).mpr (h2a.trans h)

lemma log2_mul_le (a b : ℕ) : Nat.log2 (a * b) ≤ Nat.log2 a + Nat.log2 b + 1 := by
  rcases eq_or_ne (a * b) 0 with hab | hab
  · simp [hab]
  · have hmul : a * b < 2 ^ (Nat.log2 a + Nat.log2 b + 2) := by
      calc a * b < 2 ^ (Nat.log2 a + 1) * 2 ^ (Nat.log2 b + 1) :=
            Nat.mul_lt_mul_of_lt_of_lt Nat.lt_log2_self Nat.lt_log2_self
        _ = 2 ^ (Nat.log2 a + Nat.log2 b + 2) := by rw [← pow_add]; congr 1; omega
    have hlt := (Nat.log2_lt hab).mpr hmul
    omega

lemma log2_pow_le (p e : ℕ) : Nat.log2 (p ^ e) ≤ e * (Nat.log2 p + 1) := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ']
    have h1 := log2_mul_le p (p ^ e)
    have h2 : (e + 1) * (Nat.log2 p + 1) = Nat.log2 p + e * (Nat.log2 p + 1) + 1 := by ring
    omega

lemma log2_finset_prod_le {α : Type*} (s : Finset α) (f : α → ℕ) :
    Nat.log2 (∏ i ∈ s, f i) ≤ ∑ i ∈ s, (Nat.log2 (f i) + 1) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s has ih =>
    rw [Finset.prod_cons, Finset.sum_cons]
    have h1 := log2_mul_le (f a) (∏ i ∈ s, f i)
    omega

lemma log2_le_self (n : ℕ) : Nat.log2 n ≤ n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · exact le_of_lt ((Nat.log2_lt hn0).mpr Nat.lt_two_pow_self)

lemma log2_subTotient_add_one_le {k : ℕ} (F : Nat.FactoredModulus k) (t : Fin k → ℕ) :
    Nat.log2 (F.subTotient t) + 1 ≤
      (∑ i : Fin k, t i * (Nat.log2 (F.primes i) + 1)) +
        (∑ i : Fin k, (Nat.log2 (F.primes i) + 1)) + k + 1 := by
  have hle_sub : F.subTotient t ≤ ∏ i : Fin k, F.primes i ^ (t i + 1) := by
    rw [Nat.FactoredModulus.subTotient_def]
    refine Finset.prod_le_prod fun i _ ↦ ?_
    have hp := (F.prime_primes i).pos
    calc F.primes i ^ (t i - 1) * (F.primes i - 1)
        ≤ F.primes i ^ (t i - 1) * F.primes i := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ = F.primes i ^ (t i - 1 + 1) := (pow_succ _ _).symm
      _ ≤ F.primes i ^ (t i + 1) := Nat.pow_le_pow_right hp (by omega)
  have h1 := log2_mono hle_sub
  have h2 := log2_finset_prod_le Finset.univ (fun i : Fin k ↦ F.primes i ^ (t i + 1))
  have h3 : (∑ i : Fin k, (Nat.log2 (F.primes i ^ (t i + 1)) + 1)) ≤
      (∑ i : Fin k, t i * (Nat.log2 (F.primes i) + 1)) +
        (∑ i : Fin k, (Nat.log2 (F.primes i) + 1)) + k := by
    have hterm : ∀ i : Fin k, Nat.log2 (F.primes i ^ (t i + 1)) + 1 ≤
        t i * (Nat.log2 (F.primes i) + 1) + (Nat.log2 (F.primes i) + 1) + 1 := fun i ↦ by
      have := log2_pow_le (F.primes i) (t i + 1)
      have : (t i + 1) * (Nat.log2 (F.primes i) + 1) =
          t i * (Nat.log2 (F.primes i) + 1) + (Nat.log2 (F.primes i) + 1) := by ring
      omega
    calc (∑ i : Fin k, (Nat.log2 (F.primes i ^ (t i + 1)) + 1))
        ≤ ∑ i : Fin k, (t i * (Nat.log2 (F.primes i) + 1) + (Nat.log2 (F.primes i) + 1) + 1) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (∑ i : Fin k, t i * (Nat.log2 (F.primes i) + 1)) +
            (∑ i : Fin k, (Nat.log2 (F.primes i) + 1)) + k := by
          simp [Finset.sum_add_distrib]
  omega

private lemma prod_Ico_one_eq_factorial : ∀ n : ℕ, ∏ j ∈ Finset.Ico 1 (n + 1), j = Nat.factorial n
  | 0 => by simp
  | n + 1 => by
    rw [Finset.prod_Ico_succ_top (by omega), prod_Ico_one_eq_factorial n, Nat.factorial_succ,
      Nat.mul_comm]

lemma sum_algPadicVal_Ico_two_le {p : ℕ} (hp : p.Prime) (ell : ℕ) :
    ∑ j ∈ Finset.Ico 2 ell, algPadicVal j p ≤ ell := by
  rcases le_or_gt ell 2 with hell | hell
  · simp [Finset.Ico_eq_empty_of_le hell]
  · have hle1 : ∑ j ∈ Finset.Ico 2 ell, algPadicVal j p ≤
        ∑ j ∈ Finset.Ico 1 ell, algPadicVal j p :=
      Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico (by omega) le_rfl)
    have hfact_eq :
        (∏ j ∈ Finset.Ico 1 ell, j).factorization p =
          ∑ j ∈ Finset.Ico 1 ell, algPadicVal j p := by
      rw [Nat.factorization_prod_apply (fun j hj ↦ by rw [Finset.mem_Ico] at hj; omega)]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Ico] at hj
      exact (algPadicVal_eq_factorization hp (by omega)).symm
    have hfac : ∏ j ∈ Finset.Ico 1 ell, j = Nat.factorial (ell - 1) := by
      have heq : (ell - 1) + 1 = ell := by omega
      conv_lhs => rw [← heq]
      exact prod_Ico_one_eq_factorial (ell - 1)
    have hleg := hp.sub_one_mul_multiplicity_factorial (n := ell - 1)
    have hp2 : 1 ≤ p - 1 := by have := hp.two_le; omega
    have hmul : multiplicity p (Nat.factorial (ell - 1)) ≤
        (p - 1) * multiplicity p (Nat.factorial (ell - 1)) := Nat.le_mul_of_pos_left _ hp2
    rw [hfac, Nat.factorization_def _ hp] at hfact_eq
    omega

end Papers.arxiv_2401_10497

end
