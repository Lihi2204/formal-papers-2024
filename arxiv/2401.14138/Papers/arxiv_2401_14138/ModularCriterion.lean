module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Cullinan and Rylan Gajek-Leonard,
   "On the discriminants of truncated logarithmic polynomials", arXiv:2401.14138 (2024-01-25),
   https://arxiv.org/abs/2401.14138. Original paper copyright (c) 2024 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2401_14138.Primes
public import Papers.arxiv_2401_14138.Valuations
import TauCeti.RingTheory.Polynomial.Resultant.Basic

/-!
# Modular Non-Squareness Criterion for `2 * p ^ e ≤ n < 3 * p ^ e`

This module formalizes an auxiliary modular non-squareness criterion for `(truncLogPoly n).discr`
when `n ≡ 1 (mod 4)`, `p > 3` is prime with `p ∤ n`, and `2 * p ^ e ≤ n < 3 * p ^ e`.

## Main declarations

* `Papers.«arxiv-2401.14138».not_isSquare_discr_of_two_mul_primePow_le`: modular non-squareness
  criterion when `n ≡ 1 (mod 4)`, `p > 3` is prime with `p ∤ n`, `2 * p ^ e ≤ n < 3 * p ^ e`,
  and `3 * n * (2 ^ n + 1)` is not a square modulo `p`.

## Source correspondence

* Auxiliary modular criterion supporting Section 5 (`n = 333` and cases `n = 505, 685, 15005` of
  Proposition `\label{pqprop}` in `arXiv:2401.14138v1`):
  `Papers.«arxiv-2401.14138».not_isSquare_discr_of_two_mul_primePow_le`.
-/

public section

namespace Papers.arxiv_2401_14138

open Finset
open Polynomial hiding X

/-! ### The `M = 2` modular criterion (`2 * p ^ e ≤ n < 3 * p ^ e`) -/

private lemma cast_zmod_nat {p a : ℕ} :
    Int.castRingHom (ZMod p) (a : ℤ) = (a : ZMod p) := Int.cast_natCast a

private lemma cast_zmod_eq_zero_of_dvd {p a : ℕ} (h : p ∣ a) :
    Int.castRingHom (ZMod p) (a : ℤ) = 0 := by
  rw [cast_zmod_nat, ZMod.natCast_eq_zero_iff]
  exact h

private theorem even_mul_pred_div_two_of_mod_four_eq_one {n : ℕ} (hn4 : n % 4 = 1) :
    Even (n * (n - 1) / 2) := by
  obtain ⟨k, hk⟩ : ∃ k, n = 4 * k + 1 := ⟨n / 4, by omega⟩
  rw [hk, show (4 * k + 1) * (4 * k + 1 - 1) = 2 * (2 * ((4 * k + 1) * k)) by
    rw [show 4 * k + 1 - 1 = 4 * k by omega]; ring,
    Nat.mul_div_right _ (by decide)]
  exact ⟨(4 * k + 1) * k, by ring⟩

private theorem multiset_map_pow_eq_self_of_roots {K : Type*} [Field K] {n q : ℕ}
    (hn : 1 ≤ n) (hcop : Nat.Coprime q n) {g : K[X]} (hsep : g.Separable)
    (hroots : ∀ w : K, w ∈ g.roots ↔ w ^ n = 1 ∧ w ≠ 1) :
    g.roots.map (fun w ↦ w ^ q) = g.roots := by
  have : NeZero n := ⟨by omega⟩
  let invq : ℕ := ((q : ZMod n)⁻¹).val
  have hunit : IsUnit (q : ZMod n) := (ZMod.isUnit_iff_coprime q n).mpr hcop
  have hmul_mod : ((q * invq : ℕ) : ZMod n) = 1 := by
    dsimp only [invq]
    rw [Nat.cast_mul, ZMod.natCast_zmod_val]
    exact ZMod.mul_inv_of_unit _ hunit
  have hdiv : (∃ k, q * invq = 1 + n * k) ∨ n = 1 := by
    rcases eq_or_lt_of_le hn with rfl | hn1
    · exact Or.inr rfl
    · left
      have hmod1 : (q * invq) % n = 1 := by
        have hcast : ((q * invq : ℕ) : ZMod n) = ((1 : ℕ) : ZMod n) := by simpa using hmul_mod
        rw [ZMod.natCast_eq_natCast_iff] at hcast
        simpa [Nat.ModEq, Nat.mod_eq_of_lt hn1] using hcast
      have hdm : n * (q * invq / n) + (q * invq) % n = q * invq := Nat.div_add_mod (q * invq) n
      rw [hmod1] at hdm
      exact ⟨q * invq / n, by omega⟩
  have hpow_inv : ∀ w : K, w ^ n = 1 → (w ^ q) ^ invq = w := by
    intro w hw
    rcases hdiv with ⟨k, hmul⟩ | rfl
    · rw [← pow_mul, hmul, pow_add, pow_one, pow_mul, hw, one_pow, mul_one]
    · rw [pow_one] at hw; subst hw; simp
  have hnodup : g.roots.Nodup := nodup_roots hsep
  have hinj : Set.InjOn (fun w : K ↦ w ^ q) {w | w ∈ g.roots} := fun a ha b hb hab ↦ by
    have ha1 := ((hroots a).mp ha).1
    have hb1 := ((hroots b).mp hb).1
    dsimp only at hab
    calc a = (a ^ q) ^ invq := (hpow_inv a ha1).symm
      _ = (b ^ q) ^ invq := by rw [hab]
      _ = b := hpow_inv b hb1
  have hnodup_map : (g.roots.map (fun w ↦ w ^ q)).Nodup :=
    Multiset.nodup_map_iff_inj_on hnodup |>.mpr hinj
  have hsub : ∀ z ∈ g.roots.map (fun w ↦ w ^ q), z ∈ g.roots := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hz
    obtain ⟨hw1, hwne⟩ := (hroots w).mp hw
    refine (hroots (w ^ q)).mpr ⟨by rw [← pow_mul, mul_comm q n, pow_mul, hw1, one_pow], ?_⟩
    intro h1
    apply hwne
    calc w = (w ^ q) ^ invq := (hpow_inv w hw1).symm
      _ = 1 ^ invq := by rw [h1]
      _ = 1 := one_pow invq
  exact Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset hnodup_map).mpr hsub) (by simp)

private theorem not_dvd_lcmUpto_div_two_mul_primePow {n p e : ℕ} (hp : p.Prime)
    (hp3 : 3 < p) (h2le : 2 * p ^ e ≤ n) (hlt3 : n < 3 * p ^ e) :
    ¬ p ∣ Nat.lcmUpto n / (2 * p ^ e) := by
  have hp_pow_pos : 0 < p ^ e := pow_pos hp.pos e
  have h2pe_dvd : 2 * p ^ e ∣ Nat.lcmUpto n := Nat.dvd_lcmUpto (by omega) h2le
  let c₂ : ℕ := Nat.lcmUpto n / (2 * p ^ e)
  have hc₂_mul : 2 * p ^ e * c₂ = Nat.lcmUpto n := Nat.mul_div_cancel' h2pe_dvd
  intro hdvd
  have hpow_dvd : p ^ (e + 1) ∣ Nat.lcmUpto n := by
    rw [← hc₂_mul, pow_succ, mul_comm 2 (p ^ e), mul_assoc]
    exact Nat.mul_dvd_mul_left (p ^ e) (dvd_mul_of_dvd_right hdvd 2)
  have hle := (hp.pow_dvd_lcmUpto_iff (by omega : e + 1 ≠ 0)).mp hpow_dvd
  have h3p : 3 * p ^ e < p ^ (e + 1) := by
    rw [pow_succ']
    exact Nat.mul_lt_mul_of_pos_right hp3 hp_pow_pos
  omega

private theorem map_intTruncLogPoly_zmod_of_two_mul_primePow {n p e : ℕ} (hp : p.Prime)
    (he : 1 ≤ e) (h2le : 2 * p ^ e ≤ n) (hlt3 : n < 3 * p ^ e) :
    (intTruncLogPoly n).map (Int.castRingHom (ZMod p)) =
      C ((Nat.lcmUpto n / (2 * p ^ e) : ℕ) : ZMod p) * Polynomial.X ^ (p ^ e) *
        (2 + Polynomial.X ^ (p ^ e)) := by
  have hp_pow_pos : 0 < p ^ e := pow_pos hp.pos e
  have hpe_le : p ^ e ≤ n := by omega
  have h2pe_dvd : 2 * p ^ e ∣ Nat.lcmUpto n := Nat.dvd_lcmUpto (by omega) h2le
  have hpe_dvd : p ^ e ∣ Nat.lcmUpto n := (dvd_mul_left (p ^ e) 2).trans h2pe_dvd
  have hp_lcm : p ∣ Nat.lcmUpto n := (dvd_pow_self p (by omega)).trans hpe_dvd
  let c₂ : ℕ := Nat.lcmUpto n / (2 * p ^ e)
  have hc₂_mul : 2 * p ^ e * c₂ = Nat.lcmUpto n := Nat.mul_div_cancel' h2pe_dvd
  have hp_dvd_other : ∀ k : ℕ, 1 ≤ k → k ≤ n → k ≠ p ^ e → k ≠ 2 * p ^ e →
      p ∣ Nat.lcmUpto n / k := by
    intro k hk1 hkn hne1 hne2
    by_contra hndvd_k
    have hcop : Nat.Coprime (p ^ e) (Nat.lcmUpto n / k) :=
      (hp.coprime_iff_not_dvd.mpr hndvd_k).pow_left e
    have hdvd_mul : p ^ e ∣ k * (Nat.lcmUpto n / k) := by
      rw [Nat.mul_div_cancel' (Nat.dvd_lcmUpto hk1 hkn)]
      exact hpe_dvd
    obtain ⟨m, hm⟩ := hcop.dvd_of_dvd_mul_right hdvd_mul
    rcases m with _ | _ | _ | m
    · omega
    · exact hne1 (by omega)
    · exact hne2 (by omega)
    · have hge : 3 * p ^ e ≤ k := by
        calc 3 * p ^ e = p ^ e * 3 := mul_comm _ _
          _ ≤ p ^ e * (m + 3) := Nat.mul_le_mul_left _ (by omega)
          _ = k := hm.symm
      omega
  let φ : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  have hrhs : C (c₂ : ZMod p) * Polynomial.X ^ (p ^ e) * (2 + Polynomial.X ^ (p ^ e)) =
      C ((2 * c₂ : ℕ) : ZMod p) * Polynomial.X ^ (p ^ e) +
        C (c₂ : ZMod p) * Polynomial.X ^ (2 * p ^ e) := by
    rw [show (2 * p ^ e : ℕ) = p ^ e + p ^ e by omega, pow_add, Nat.cast_mul, Nat.cast_ofNat,
      map_mul, map_ofNat]
    ring
  rw [hrhs]
  ext k
  rw [coeff_map, coeff_intTruncLogPoly, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
  have hne_pe_2pe : p ^ e ≠ 2 * p ^ e := by omega
  rcases eq_or_ne k 0 with rfl | hk0
  · have h0 : φ (Nat.lcmUpto n : ℤ) = 0 := cast_zmod_eq_zero_of_dvd hp_lcm
    rw [ite_eq_left rfl, ite_eq_right hp_pow_pos.ne'.symm,
      ite_eq_right (by omega : 0 ≠ 2 * p ^ e), h0, add_zero]
  · rw [ite_eq_right hk0]
    by_cases hkn : k ≤ n
    · rw [ite_eq_left hkn]
      by_cases hk1 : k = p ^ e
      · subst hk1
        have hdiv1 : Nat.lcmUpto n / (p ^ e) = 2 * c₂ := by
          apply Nat.div_eq_of_eq_mul_left hp_pow_pos
          rw [← hc₂_mul]; ring
        rw [ite_eq_left rfl, ite_eq_right hne_pe_2pe, add_zero, hdiv1, cast_zmod_nat]
      · by_cases hk2 : k = 2 * p ^ e
        · subst hk2
          rw [ite_eq_right hne_pe_2pe.symm, ite_eq_left rfl, zero_add, cast_zmod_nat]
        · have hzero : φ ((Nat.lcmUpto n / k : ℕ) : ℤ) = 0 :=
            cast_zmod_eq_zero_of_dvd (hp_dvd_other k (by omega) hkn hk1 hk2)
          rw [ite_eq_right hk1, ite_eq_right hk2, hzero, add_zero]
    · have hne1 : k ≠ p ^ e := fun h ↦ hkn (h ▸ hpe_le)
      have hne2 : k ≠ 2 * p ^ e := fun h ↦ hkn (h ▸ h2le)
      simp [hkn, hne1, hne2]

private theorem P_zmod_eq_of_two_mul_primePow {n p e : ℕ} (hn4 : n % 4 = 1) (hp : p.Prime)
    (hndvd : ¬ p ∣ n) (he : 1 ≤ e) (h2le : 2 * p ^ e ≤ n) (hlt3 : n < 3 * p ^ e) :
    (3 : ZMod p) ^ 2 * (n : ZMod p) * ((P n : ℤ) : ZMod p) =
      ((Nat.lcmUpto n / (2 * p ^ e) : ℕ) : ZMod p) ^ (n - 1) *
        ((3 * n * (modPow 2 n p + 1) : ℕ) : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_pow_pos : 0 < p ^ e := pow_pos hp.pos e
  have hn1 : 1 ≤ n := by omega
  let c₂ : ℕ := Nat.lcmUpto n / (2 * p ^ e)
  have hmap_int := map_intTruncLogPoly_zmod_of_two_mul_primePow hp he h2le hlt3
  let K := AlgebraicClosure (ZMod p)
  let ι : ZMod p →+* K := algebraMap (ZMod p) K
  have hcomp : Int.castRingHom K = ι.comp (Int.castRingHom (ZMod p)) := by ext; simp
  let gK : K[X] := (truncLogDerivPoly n).map (Int.castRingHom K)
  let fK : K[X] := (intTruncLogPoly n).map (Int.castRingHom K)
  have hfK : fK = C (c₂ : K) * Polynomial.X ^ (p ^ e) * (2 + Polynomial.X ^ (p ^ e)) := by
    dsimp [fK, c₂]
    rw [hcomp, ← Polynomial.map_map, hmap_int]
    simp [ι]
  have hgK_mon : gK.Monic := (monic_truncLogDerivPoly hn1).map _
  have hgK_deg : gK.natDegree = n - 1 := by
    rw [(monic_truncLogDerivPoly hn1).natDegree_map, natDegree_truncLogDerivPoly]
  have hgK_tel : (Polynomial.X - 1) * gK = Polynomial.X ^ n - 1 := by
    have h := congrArg (Polynomial.map (Int.castRingHom K)) (X_sub_one_mul_truncLogDerivPoly n)
    simpa [gK] using h
  have hgK_sep : gK.Separable := by
    have hsep_pow : (Polynomial.X ^ n - (1 : K[X])).Separable := by
      rw [← C_1]
      exact separable_X_pow_sub_C' p n (1 : K) hndvd one_ne_zero
    exact hsep_pow.of_dvd ⟨Polynomial.X - 1, by rw [mul_comm, hgK_tel]⟩
  have hroots_iff : ∀ w : K, w ∈ gK.roots ↔ w ^ n = 1 ∧ w ≠ 1 := by
    intro w
    rw [mem_roots hgK_mon.ne_zero, IsRoot.def]
    refine ⟨fun hw ↦ ⟨?_, ?_⟩, fun ⟨hw1, hwne⟩ ↦ ?_⟩
    · have h := congrArg (eval w) hgK_tel
      simp only [eval_mul, eval_sub, eval_X, eval_one, hw, mul_zero, eval_pow] at h
      exact sub_eq_zero.mp h.symm
    · rintro rfl
      have h1 : gK.eval (1 : K) = (n : K) := by
        simp [gK, map_truncLogDerivPoly]
      rw [hw] at h1
      have hnK : (n : K) ≠ 0 := by
        rw [Ne, CharP.cast_eq_zero_iff K p n]
        exact hndvd
      exact hnK h1.symm
    · have h := congrArg (eval w) hgK_tel
      simp only [eval_mul, eval_sub, eval_X, eval_one, eval_pow, hw1, sub_self] at h
      exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hwne)
  have hroots_perm : gK.roots.map (fun w ↦ w ^ (p ^ e)) = gK.roots :=
    multiset_map_pow_eq_self_of_roots hn1 ((hp.coprime_iff_not_dvd.mpr hndvd).pow_left e)
      hgK_sep hroots_iff
  have hP_K : ((P n : ℤ) : K) = (gK.roots.map fK.eval).prod := by
    have hcomm : P n = (truncLogDerivPoly n).resultant (intTruncLogPoly n) (n - 1) n := by
      rw [P_def, resultant_comm, (Nat.even_mul_pred_self n).neg_one_pow, one_mul]
    change (Int.castRingHom K) (P n) = _
    rw [hcomm, ← resultant_map_map]
    change gK.resultant fK (n - 1) n = _
    rw [← hgK_deg, resultant_eq_prod_eval gK fK n
      (natDegree_map_le.trans (natDegree_intTruncLogPoly n).le) (IsAlgClosed.splits gK),
      hgK_mon.leadingCoeff, one_pow, one_mul]
  have hfK_eval : ∀ w : K, fK.eval w = (c₂ : K) * w ^ (p ^ e) * (2 + w ^ (p ^ e)) := by
    intro w
    simp [hfK]
  have hcard : gK.roots.card = n - 1 := by
    rw [← (IsAlgClosed.splits gK).natDegree_eq_card_roots, hgK_deg]
  have heven_pred : Even (n - 1) := ⟨(n - 1) / 2, by omega⟩
  have hneg1_pred : (-1 : K) ^ gK.roots.card = 1 := by
    rw [hcard]; exact heven_pred.neg_one_pow
  have hprod_roots : gK.roots.prod = 1 := by
    have h0 := (IsAlgClosed.splits gK).eval_eq_prod_roots_of_monic hgK_mon (0 : K)
    have hg0 : gK.eval 0 = 1 := by
      rw [← coeff_zero_eq_eval_zero, coeff_map, coeff_truncLogDerivPoly,
        ite_eq_left (by omega : 0 < n), map_one]
    have hmap0 : (gK.roots.map (fun a : K ↦ 0 - a)).prod =
        (-1 : K) ^ gK.roots.card * gK.roots.prod := by
      simp only [zero_sub]
      rw [show (fun a : K ↦ -a) = fun a ↦ (-1 : K) * a by ext a; ring,
        Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, Multiset.map_id']
    rw [hg0, hmap0, hneg1_pred, one_mul] at h0
    exact h0.symm
  have hprod_two_add : (gK.roots.map (fun w : K ↦ 2 + w)).prod = gK.eval (-2) := by
    have h2 := (IsAlgClosed.splits gK).eval_eq_prod_roots_of_monic hgK_mon (-2 : K)
    have hmap2 : (gK.roots.map (fun a : K ↦ (-2 : K) - a)).prod =
        (-1 : K) ^ gK.roots.card * (gK.roots.map (fun a : K ↦ 2 + a)).prod := by
      rw [show (fun a : K ↦ (-2 : K) - a) = fun a ↦ (-1 : K) * (2 + a) by ext a; ring,
        Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate]
    rw [hmap2, hneg1_pred, one_mul] at h2
    exact h2.symm
  have h3_eval : (3 : K) * gK.eval (-2) = (2 : K) ^ n + 1 := by
    have h := congrArg (eval (-2 : K)) hgK_tel
    simp only [eval_mul, eval_sub, eval_X, eval_one, eval_pow] at h
    have hodd_n : Odd n := ⟨n / 2, by omega⟩
    have hpow2 : (-2 : K) ^ n = -((2 : K) ^ n) := by
      rw [show (-2 : K) = (-1 : K) * 2 by ring, mul_pow, hodd_n.neg_one_pow, neg_one_mul]
    rw [hpow2] at h
    linear_combination -h
  have hPK_eval : ((P n : ℤ) : K) = (c₂ : K) ^ (n - 1) * gK.eval (-2) := by
    rw [hP_K]
    simp_rw [hfK_eval]
    rw [Multiset.prod_map_mul, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate,
      hcard, hroots_perm, hprod_roots, mul_one,
      show (gK.roots.map (fun w : K ↦ 2 + w ^ (p ^ e))).prod =
        ((gK.roots.map (fun w : K ↦ w ^ (p ^ e))).map (fun z : K ↦ 2 + z)).prod by
          rw [Multiset.map_map]; rfl,
      hroots_perm, hprod_two_add]
  have hid_K : (3 : K) ^ 2 * (n : K) * ((P n : ℤ) : K) =
      (c₂ : K) ^ (n - 1) * ((3 * n * (modPow 2 n p + 1) : ℕ) : K) := by
    have hmod_K : ((modPow 2 n p : ℕ) : K) = (2 : K) ^ n := by
      rw [← map_natCast ι, modPow_eq, map_pow, show ι ((2 : ℕ) : ZMod p) = (2 : K) from
        map_natCast ι 2]
    calc (3 : K) ^ 2 * (n : K) * ((P n : ℤ) : K)
        = (c₂ : K) ^ (n - 1) * (3 : K) * (n : K) * ((3 : K) * gK.eval (-2)) := by
          rw [hPK_eval]; ring
      _ = (c₂ : K) ^ (n - 1) * (3 : K) * (n : K) * ((2 : K) ^ n + 1) := by rw [h3_eval]
      _ = (c₂ : K) ^ (n - 1) * ((3 * n * (modPow 2 n p + 1) : ℕ) : K) := by
          push_cast; rw [hmod_K]; ring
  apply (RingHom.injective ι)
  rw [map_mul, map_mul, map_pow, map_ofNat, map_natCast, map_intCast,
    map_mul, map_pow, map_natCast, map_natCast]
  exact hid_K

/-- Modular non-squareness criterion when `n ≡ 1 (mod 4)`, `p > 3` is prime with `p ∤ n`, and
`2 * p ^ e ≤ n < 3 * p ^ e`: if `3 * n * (2 ^ n + 1)` is not a square modulo `p`, then
`(truncLogPoly n).discr` is not a rational square. -/
theorem not_isSquare_discr_of_two_mul_primePow_le {n p e : ℕ} (hn4 : n % 4 = 1) (hp : p.Prime)
    (hp3 : 3 < p) (hndvd : ¬ p ∣ n) (he : 1 ≤ e) (h2le : 2 * p ^ e ≤ n) (hlt3 : n < 3 * p ^ e)
    (hns : ¬ IsSquare ((3 * n * (modPow 2 n p + 1) : ℕ) : ZMod p)) :
    ¬ IsSquare (truncLogPoly n).discr := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_pow_pos : 0 < p ^ e := pow_pos hp.pos e
  have hn1 : 1 ≤ n := by omega
  let c₂ : ℕ := Nat.lcmUpto n / (2 * p ^ e)
  have hp_ndvd_c₂ := not_dvd_lcmUpto_div_two_mul_primePow hp hp3 h2le hlt3
  have hid_zmod := P_zmod_eq_of_two_mul_primePow hn4 hp hndvd he h2le hlt3
  intro hsq
  have hdiscr_eq : (truncLogPoly n).discr =
      ((n : ℤ) * P n : ℚ) / (((Nat.lcmUpto n : ℚ) ^ ((n - 1) / 2)) ^ 2) := by
    rw [discr_truncLogPoly hn1, (even_mul_pred_div_two_of_mod_four_eq_one hn4).neg_one_pow,
      one_mul]
    have hpowL : (Nat.lcmUpto n : ℚ) ^ (n - 1) =
        ((Nat.lcmUpto n : ℚ) ^ ((n - 1) / 2)) ^ 2 := by
      rw [← pow_mul, show (n - 1) / 2 * 2 = n - 1 by omega]
    rw [hpowL]
    push_cast
    ring
  have hsq_rat : IsSquare (((((n : ℤ) * P n) : ℤ) : ℚ) / (1 : ℤ)) := by
    obtain ⟨r, hr⟩ := hsq
    rw [hdiscr_eq, ← sq] at hr
    have hL0 : (Nat.lcmUpto n : ℚ) ^ ((n - 1) / 2) ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.lcmUpto_ne_zero n))
    refine ⟨r * (Nat.lcmUpto n : ℚ) ^ ((n - 1) / 2), ?_⟩
    rw [Int.cast_one, div_one, Int.cast_mul, Int.cast_natCast]
    rw [← sq, mul_pow, ← hr, div_mul_cancel₀ _ (pow_ne_zero 2 hL0)]
    norm_cast
  have hsq_zmod : IsSquare (((n : ℤ) * P n : ZMod p)) := by
    by_contra hnsq
    exact not_isSquare_rat_of_not_isSquare_zmod hp
      (fun h ↦ hp.not_dvd_one (Int.natCast_dvd_natCast.mp h)) (by simpa using hnsq) hsq_rat
  have hsq_lhs : IsSquare ((3 : ZMod p) ^ 2 * (n : ZMod p) * ((P n : ℤ) : ZMod p)) := by
    obtain ⟨u, hu⟩ := hsq_zmod
    refine ⟨3 * u, ?_⟩
    push_cast at hu
    rw [mul_assoc, hu]
    ring
  rw [hid_zmod] at hsq_lhs
  have hc₂_ne : (c₂ : ZMod p) ≠ 0 := by
    simpa [c₂, ZMod.natCast_eq_zero_iff] using hp_ndvd_c₂
  have hc₂_pow : (c₂ : ZMod p) ^ (n - 1) = ((c₂ : ZMod p) ^ ((n - 1) / 2)) ^ 2 := by
    rw [← pow_mul, show (n - 1) / 2 * 2 = n - 1 by omega]
  obtain ⟨v, hv⟩ := hsq_lhs
  change ((c₂ : ZMod p) ^ (n - 1) * ((3 * n * (modPow 2 n p + 1) : ℕ) : ZMod p)) = v * v at hv
  rw [hc₂_pow] at hv
  apply hns
  refine ⟨v * ((c₂ : ZMod p) ^ ((n - 1) / 2))⁻¹, ?_⟩
  have hpow_ne : (c₂ : ZMod p) ^ ((n - 1) / 2) ≠ 0 := pow_ne_zero _ hc₂_ne
  rw [← sq, mul_pow, sq v, ← hv]
  field_simp [hpow_ne]

end Papers.arxiv_2401_14138
