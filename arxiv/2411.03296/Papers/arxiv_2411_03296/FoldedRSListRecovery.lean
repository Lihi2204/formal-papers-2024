module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mika Göös, Tom Gur, Siddhartha Jain, Jiawei
   Li, "Quantum Communication Advantage in TFNP", arXiv:2411.03296,
   https://arxiv.org/abs/2411.03296. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_03296.Defs

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finsupp.Fin
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Folded Reed–Solomon List-Recovery

This module proves the Guruswami–Rudra list-recoverability theorem for folded Reed–Solomon codes
(`arXiv:2411.03296`, Section 3.2, `lem: list recover of FRS`, [GR08, Rudra 2007]):

## Main definitions

* `Papers.arxiv_2411_03296.wdeg`, `Papers.arxiv_2411_03296.weightedMonomials`:
  `(1, k, …, k)`-weighted degree and monomial sets for multivariate interpolation.
* `Papers.arxiv_2411_03296.multExponents`, `Papers.arxiv_2411_03296.shiftMvPoly`,
  `Papers.arxiv_2411_03296.MvVanishesToOrder`: characteristic-independent Hasse / Taylor-shift
  vanishing to multiplicity `r`.

## Main results

* `Papers.arxiv_2411_03296.irreducible_X_pow_sub_C_of_generator`: `X^{q-1} - γ` is irreducible
  over `𝔽_q` when `γ` generates `𝔽_q^*`.
* `Papers.arxiv_2411_03296.pow_le_card_weightedMonomials`: weighted monomial counting lower bound.
* `Papers.arxiv_2411_03296.exists_nonzero_mvInterpolant`: existence of a nonzero weighted-degree
  interpolating polynomial vanishing to multiplicity `r`.
* `Papers.arxiv_2411_03296.frs_list_recoverable`: Guruswami–Rudra list-recoverability of folded
  Reed–Solomon codes (`lem: list recover of FRS`, [GR08, Rudra 2007]).
-/

public section

noncomputable section

namespace Papers.arxiv_2411_03296

open Finset Polynomial
open Cslib.Probability
open scoped BigOperators ENNReal

/-! ### 1. Irreducibility of `X^{q - 1} - γ` over `𝔽_q` -/

section Irreducibility

private theorem pow_succ_mod_sq (N : ℕ) :
    ∀ d : ℕ, ∃ c : ℕ, (N + 1) ^ d = 1 + d * N + c * N ^ 2 := by
  intro d
  induction d with
  | zero => exact ⟨0, by simp⟩
  | succ d ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨d + c + c * N, ?_⟩
    rw [pow_succ, hc]
    ring

/-- If `γ ∈ F` generates the cyclic multiplicative group `Fˣ` of a finite field `F` of order `q`,
then `X ^ (q - 1) - C γ ∈ F[X]` is irreducible. -/
theorem irreducible_X_pow_sub_C_of_generator {F : Type*} [Field F] [Fintype F]
    {γ : F} (hγ0 : γ ≠ 0) (hord : orderOf γ = Fintype.card F - 1) :
    Irreducible (X ^ (Fintype.card F - 1) - C γ) := by
  classical
  set q := Fintype.card F
  set N := q - 1
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hNpos : 0 < N := by omega
  have hq_eq : N + 1 = q := by omega
  set E : F[X] := X ^ N - C γ
  have hE_monic : E.Monic := monic_X_pow_sub_C γ hNpos.ne'
  have hE_deg : E.natDegree = N := natDegree_X_pow_sub_C γ
  have hE_not_unit : ¬IsUnit E := by
    rw [Polynomial.isUnit_iff_degree_eq_zero]
    rw [Polynomial.degree_eq_natDegree hE_monic.ne_zero, hE_deg]
    exact_mod_cast hNpos.ne'
  obtain ⟨p, hp_irr, hp_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hE_not_unit hE_monic.ne_zero
  -- Replace `p` by its monic associate `p₀`.
  set p₀ : F[X] := C (p.leadingCoeff⁻¹) * p
  have hp_ne : p ≠ 0 := hp_irr.ne_zero
  have hp₀_monic : p₀.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hp_ne)]
  have hp₀_irr : Irreducible p₀ := by
    have hu : IsUnit (C p.leadingCoeff⁻¹ : F[X]) :=
      isUnit_C.mpr (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp_ne)).isUnit
    exact (associated_unit_mul_left p (C p.leadingCoeff⁻¹) hu).symm.irreducible hp_irr
  have hp₀_dvd : p₀ ∣ E := by
    have hu : IsUnit (C p.leadingCoeff⁻¹ : F[X]) :=
      isUnit_C.mpr (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp_ne)).isUnit
    exact (associated_unit_mul_left p (C p.leadingCoeff⁻¹) hu).dvd_iff_dvd_left.mpr hp_dvd
  -- Work in the finite field `K = AdjoinRoot p₀`.
  have : Fact (Irreducible p₀) := ⟨hp₀_irr⟩
  let K := AdjoinRoot p₀
  let β : K := AdjoinRoot.root p₀
  have hE_eval : Polynomial.aeval β E = 0 := by
    obtain ⟨g, hg⟩ := hp₀_dvd
    rw [hg, map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]
  have hβN : β ^ N = algebraMap F K γ := by
    have h := hE_eval
    simp only [E, map_sub, map_pow, aeval_X, aeval_C] at h
    exact sub_eq_zero.mp h
  have hβ0 : β ≠ 0 := by
    intro h0
    rw [h0, zero_pow hNpos.ne'] at hβN
    exact hγ0 ((algebraMap F K).injective (by simpa using hβN.symm))
  have hord_pow : orderOf (β ^ N) = N := by
    rw [hβN]
    exact (orderOf_injective (algebraMap F K).toMonoidHom (algebraMap F K).injective γ).trans hord
  set d := p₀.natDegree
  have hd_pos : 0 < d := hp₀_irr.natDegree_pos
  have : Fintype K := Module.fintypeOfFintype (AdjoinRoot.powerBasis hp₀_irr.ne_zero).basis
  let uβ : Kˣ := Units.mk0 β hβ0
  have huβ_pow : orderOf (uβ ^ N) = N := by
    rw [← orderOf_units, Units.val_pow_eq_pow_val, Units.val_mk0, hord_pow]
  have hord_uβ : orderOf uβ = N * N := by
    have h1 := orderOf_pow uβ (n := N)
    rw [huβ_pow] at h1
    have hfin : IsOfFinOrder uβ := by
      rw [isOfFinOrder_iff_pow_eq_one]
      refine ⟨N * N, Nat.mul_pos hNpos hNpos, ?_⟩
      ext
      simp only [Units.val_pow_eq_pow_val, Units.val_one]
      change β ^ (N * N) = 1
      rw [pow_mul, hβN, ← map_pow, ← hord, pow_orderOf_eq_one, map_one]
    have hpos : 0 < orderOf uβ := hfin.orderOf_pos
    have hgcd_pos : 0 < Nat.gcd (orderOf uβ) N := Nat.gcd_pos_of_pos_right _ hNpos
    have hmul : N * Nat.gcd (orderOf uβ) N = orderOf uβ := by
      have hdvd : Nat.gcd (orderOf uβ) N ∣ orderOf uβ := Nat.gcd_dvd_left _ _
      conv_lhs => arg 1; rw [h1]
      exact Nat.div_mul_cancel hdvd
    have hNdvd : N ∣ orderOf uβ := ⟨Nat.gcd (orderOf uβ) N, hmul.symm⟩
    have hgcd_eq : Nat.gcd (orderOf uβ) N = N := Nat.gcd_eq_right hNdvd
    rw [← hmul, hgcd_eq]
  -- Compute `Fintype.card K = q ^ d` where `d = p₀.natDegree`.
  have hcardK : Fintype.card K = q ^ d := by
    have hfinrank : Module.finrank F K = d := by
      simpa [d] using (AdjoinRoot.powerBasis hp₀_irr.ne_zero).finrank
    have hcard := Module.card_eq_pow_finrank (K := F) (V := K)
    simpa [Nat.card_eq_fintype_card, q, hfinrank] using hcard
  have hord_dvd : N * N ∣ q ^ d - 1 := by
    have h1 : orderOf uβ ∣ Fintype.card Kˣ := orderOf_dvd_card
    rw [hord_uβ, Fintype.card_units, hcardK] at h1
    exact h1
  obtain ⟨c, hc⟩ := pow_succ_mod_sq N d
  have hqd_sub : q ^ d - 1 = d * N + c * N ^ 2 := by
    rw [← hq_eq, hc]
    omega
  have hN_dvd_d : N ∣ d := by
    rw [hqd_sub] at hord_dvd
    have h2 : N * N ∣ d * N := by
      have hsq : N * N ∣ c * N ^ 2 := ⟨c, by ring⟩
      exact (Nat.dvd_add_left hsq).mp hord_dvd
    exact (Nat.mul_dvd_mul_iff_right hNpos).mp h2
  have hN_le_d : N ≤ d := Nat.le_of_dvd hd_pos hN_dvd_d
  have hd_le_N : d ≤ N := by
    rw [← hE_deg]
    exact Polynomial.natDegree_le_of_dvd hp₀_dvd hE_monic.ne_zero
  have hd_eq : d = N := le_antisymm hd_le_N hN_le_d
  obtain ⟨g, hg⟩ := hp₀_dvd
  have hg_ne : g ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hg
    exact hE_monic.ne_zero hg
  have hg_deg : g.natDegree = 0 := by
    have h := congrArg Polynomial.natDegree hg
    rw [hE_deg, Polynomial.natDegree_mul hp₀_monic.ne_zero hg_ne] at h
    omega
  have hg_monic : g.Monic := by
    have h := congrArg Polynomial.leadingCoeff hg
    rw [hE_monic.leadingCoeff, Polynomial.leadingCoeff_mul, hp₀_monic.leadingCoeff, one_mul] at h
    exact h.symm
  have hg_one : g = 1 := Polynomial.eq_one_of_monic_natDegree_zero hg_monic hg_deg
  rw [hg, hg_one, mul_one]
  exact hp₀_irr

end Irreducibility

/-! ### 2. Weighted multivariate monomial counting and Taylor-shift vanishing -/

section MultivariateInterpolation

/-- Weighted degree `(1, k, …, k)` of a multivariate monomial exponent `e : Option (Fin s) →₀ ℕ`,
where `none` is `X` (weight `1`) and `some j` is `Y_j` (weight `k`). -/
def wdeg {s : ℕ} (k : ℕ) (e : Option (Fin s) →₀ ℕ) : ℕ :=
  e none + k * ∑ j : Fin s, e (some j)

private def exponentOfTuple {s : ℕ} (t : Option (Fin s) → ℕ) : Option (Fin s) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm t

@[simp]
private theorem exponentOfTuple_apply {s : ℕ} (t : Option (Fin s) → ℕ) (v : Option (Fin s)) :
    exponentOfTuple t v = t v :=
  rfl

/-- Finite set of all monomial exponents `e : Option (Fin s) →₀ ℕ` of `(1, k, …, k)`-weighted
degree at most `D` (for `k ≥ 1`). -/
def weightedMonomials (s k D : ℕ) : Finset (Option (Fin s) →₀ ℕ) :=
  ((Fintype.piFinset fun _ : Option (Fin s) => Finset.range (D + 1)).image exponentOfTuple).filter
    fun e => wdeg k e ≤ D

theorem mem_weightedMonomials {s k D : ℕ} (hk : 1 ≤ k) {e : Option (Fin s) →₀ ℕ} :
    e ∈ weightedMonomials s k D ↔ wdeg k e ≤ D := by
  simp only [weightedMonomials, Finset.mem_filter, Finset.mem_image, Fintype.mem_piFinset,
    Finset.mem_range, and_iff_right_iff_imp]
  intro hle
  refine ⟨fun v => e v, fun v => ?_, ?_⟩
  · cases v with
    | none =>
      have : e none ≤ wdeg k e := Nat.le_add_right _ _
      dsimp only; omega
    | some j =>
      have h1 : e (some j) ≤ ∑ i : Fin s, e (some i) :=
        Finset.single_le_sum (f := fun i => e (some i))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      have h2 : e (some j) ≤ k * ∑ i : Fin s, e (some i) := by
        calc e (some j) = 1 * e (some j) := (one_mul _).symm
          _ ≤ k * ∑ i : Fin s, e (some i) := Nat.mul_le_mul hk h1
      have h3 : k * ∑ i : Fin s, e (some i) ≤ wdeg k e := Nat.le_add_left _ _
      dsimp only; omega
  · ext v
    rfl

/-- Elementary upper bound on discrete differences: `u^(m+1) - (u-1)^(m+1) ≤ (m+1) * u^m`. -/
private theorem pow_sub_pred_pow_le (m u : ℕ) (hu : 1 ≤ u) :
    u ^ (m + 1) - (u - 1) ^ (m + 1) ≤ (m + 1) * u ^ m := by
  set a := u - 1
  have hu_eq : u = a + 1 := by omega
  have hfac : (a + 1) ^ (m + 1) - a ^ (m + 1) =
      ∑ i ∈ Finset.range (m + 1), (a + 1) ^ i * a ^ (m - i) := by
    have hmul := geom_sum₂_mul ((a : ℤ) + 1) (a : ℤ) (m + 1)
    have hsub : (((a : ℤ) + 1) - (a : ℤ)) = 1 := by ring
    rw [hsub, mul_one] at hmul
    zify [Nat.pow_le_pow_left (Nat.le_succ a) (m + 1)]
    simpa [Nat.add_sub_cancel] using hmul.symm
  rw [hu_eq, hfac]
  calc ∑ i ∈ Finset.range (m + 1), (a + 1) ^ i * a ^ (m - i)
      ≤ ∑ i ∈ Finset.range (m + 1), (a + 1) ^ i * (a + 1) ^ (m - i) := by
        refine Finset.sum_le_sum fun i _ =>
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ a) _)
    _ = ∑ i ∈ Finset.range (m + 1), (a + 1) ^ m := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
    _ = (m + 1) * (a + 1) ^ m := by simp

private theorem pow_le_mul_sum_pow (m N : ℕ) :
    N ^ (m + 1) ≤ (m + 1) * ∑ u ∈ Finset.range N, (u + 1) ^ m := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add]
    have hstep := pow_sub_pred_pow_le m (N + 1) (Nat.succ_pos N)
    simp only [Nat.add_sub_cancel] at hstep
    have hle : N ^ (m + 1) ≤ (N + 1) ^ (m + 1) := Nat.pow_le_pow_left (Nat.le_succ N) _
    omega

/-- Lower bound on the number of `(1, k, …, k)`-weighted monomials of degree at most `D`:
`(D + 1) ^ (s + 1) ≤ #(weightedMonomials s k D) * (s + 1)! * k ^ s`. -/
theorem pow_le_card_weightedMonomials (s k : ℕ) (hk : 1 ≤ k) :
    ∀ D : ℕ, (D + 1) ^ (s + 1) ≤ (weightedMonomials s k D).card * (s + 1).factorial * k ^ s := by
  induction s with
  | zero =>
    intro D
    have hcard : (weightedMonomials 0 k D).card = D + 1 := by
      have hbij : (weightedMonomials 0 k D).card = (Finset.range (D + 1)).card := by
        refine Finset.card_nbij' (fun e => e none)
          (fun a => exponentOfTuple fun | none => a | some j => Fin.elim0 j) ?_ ?_ ?_ ?_
        · intro e he
          simp only [Finset.mem_coe, mem_weightedMonomials hk, Finset.mem_range] at he ⊢
          simp [wdeg] at he
          omega
        · intro a ha
          simp only [Finset.mem_coe, mem_weightedMonomials hk, Finset.mem_range] at ha ⊢
          simp [wdeg]
          omega
        · intro e _
          refine Finsupp.ext fun v => ?_
          cases v with
          | none => rfl
          | some j => exact Fin.elim0 j
        · intro a _
          rfl
      rw [hbij, Finset.card_range]
    simp [hcard]
  | succ s ih =>
    intro D
    -- Decompose `weightedMonomials (s + 1) k D` by the last coordinate `e (some (Fin.last s))`.
    let proj : (Option (Fin (s + 1)) →₀ ℕ) → (Option (Fin s) →₀ ℕ) :=
      fun e => exponentOfTuple fun
        | none => e none
        | some j => e (some j.castSucc)
    let lift (b : ℕ) : (Option (Fin s) →₀ ℕ) → (Option (Fin (s + 1)) →₀ ℕ) :=
      fun e => exponentOfTuple fun
        | none => e none
        | some j => Fin.lastCases b (fun i => e (some i)) j
    have hcard_eq :
        (weightedMonomials (s + 1) k D).card =
          ∑ b ∈ Finset.range (D / k + 1), (weightedMonomials s k (D - k * b)).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_nbij'
        (fun e => ⟨e (some (Fin.last s)), proj e⟩)
        (fun p => lift p.1 p.2) ?_ ?_ ?_ ?_
      · intro e he
        simp only [Finset.mem_coe, mem_weightedMonomials hk] at he
        have hsum_split :
            ∑ j : Fin (s + 1), e (some j) =
              (∑ j : Fin s, e (some j.castSucc)) + e (some (Fin.last s)) :=
          Fin.sum_univ_castSucc fun j => e (some j)
        have hw : wdeg k e = wdeg k (proj e) + k * e (some (Fin.last s)) := by
          simp only [wdeg, proj, exponentOfTuple_apply, hsum_split, mul_add]
          ring
        have hb : e (some (Fin.last s)) ≤ D / k := by
          rw [Nat.le_div_iff_mul_le (by omega)]
          rw [mul_comm]
          omega
        refine Finset.mem_coe.mpr (Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩)
        · dsimp only; omega
        · rw [mem_weightedMonomials hk]
          dsimp only; omega
      · intro p hp
        obtain ⟨hb, hp2⟩ := Finset.mem_sigma.mp (Finset.mem_coe.mp hp)
        have hb_le : p.1 ≤ D / k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
        have hkb : k * p.1 ≤ D := by
          rw [mul_comm]
          exact (Nat.le_div_iff_mul_le (by omega)).mp hb_le
        rw [Finset.mem_coe, mem_weightedMonomials hk]
        rw [mem_weightedMonomials hk] at hp2
        have hsum_split :
            ∑ j : Fin (s + 1), lift p.1 p.2 (some j) =
              (∑ j : Fin s, p.2 (some j)) + p.1 := by
          rw [Fin.sum_univ_castSucc]
          simp [lift]
        have hw : wdeg k (lift p.1 p.2) = wdeg k p.2 + k * p.1 := by
          rw [wdeg, wdeg, hsum_split]
          simp only [lift, exponentOfTuple_apply]
          ring
        dsimp only; omega
      · intro e _
        ext v
        cases v with
        | none => rfl
        | some j =>
          refine Fin.lastCases ?_ (fun i => ?_) j <;> simp [lift, proj]
      · intro p _
        rcases p with ⟨b, e⟩
        refine Sigma.ext (by simp [lift]) (heq_of_eq ?_)
        ext v
        cases v with
        | none => rfl
        | some i => simp [proj, lift]
    -- Compare the `k`-replicated sum to `∑_{t ≤ D} (D + 1 - t)^(s + 1)`.
    have hsum_step :
        ∑ u ∈ Finset.range (D + 1), (u + 1) ^ (s + 1) ≤
          k * ∑ b ∈ Finset.range (D / k + 1), (D - k * b + 1) ^ (s + 1) := by
      have hrev :
          ∑ u ∈ Finset.range (D + 1), (u + 1) ^ (s + 1) =
            ∑ t ∈ Finset.range (D + 1), (D - t + 1) ^ (s + 1) := by
        refine Finset.sum_nbij' (fun u => D - u) (fun t => D - t)
          (fun u hu => Finset.mem_range.mpr (by have := Finset.mem_range.mp hu; omega))
          (fun t ht => Finset.mem_range.mpr (by have := Finset.mem_range.mp ht; omega))
          (fun u hu => by have := Finset.mem_range.mp hu; omega)
          (fun t ht => by have := Finset.mem_range.mp ht; omega)
          (fun u hu => by have := Finset.mem_range.mp hu; congr 1; omega)
      rw [hrev]
      have hsub :
          ∑ t ∈ Finset.range (D + 1), (D - t + 1) ^ (s + 1) ≤
            ∑ p ∈ Finset.range (D / k + 1) ×ˢ Finset.range k,
              (D - k * p.1 + 1) ^ (s + 1) := by
        let emb : ℕ → ℕ × ℕ := fun t => (t / k, t % k)
        have hinj : Set.InjOn emb (Finset.range (D + 1)) := by
          intro t₁ _ t₂ _ h
          have h1 : t₁ / k = t₂ / k := congrArg Prod.fst h
          have h2 : t₁ % k = t₂ % k := congrArg Prod.snd h
          rw [← Nat.div_add_mod t₁ k, ← Nat.div_add_mod t₂ k, h1, h2]
        have hmaps : ∀ t ∈ Finset.range (D + 1),
            emb t ∈ Finset.range (D / k + 1) ×ˢ Finset.range k := by
          intro t ht
          have ht_le : t ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
          have hk0 : 0 < k := by omega
          exact Finset.mem_product.mpr ⟨
            Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right ht_le)),
            Finset.mem_range.mpr (Nat.mod_lt t hk0)⟩
        calc ∑ t ∈ Finset.range (D + 1), (D - t + 1) ^ (s + 1)
            ≤ ∑ t ∈ Finset.range (D + 1), (D - k * (t / k) + 1) ^ (s + 1) := by
              refine Finset.sum_le_sum fun t _ => Nat.pow_le_pow_left ?_ _
              have := Nat.mul_div_le t k
              omega
          _ = ∑ p ∈ (Finset.range (D + 1)).image emb, (D - k * p.1 + 1) ^ (s + 1) := by
              rw [Finset.sum_image hinj]
          _ ≤ ∑ p ∈ Finset.range (D / k + 1) ×ˢ Finset.range k,
                (D - k * p.1 + 1) ^ (s + 1) := by
              refine Finset.sum_le_sum_of_subset ?_
              intro p hp
              obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hp
              exact hmaps t ht
      calc ∑ t ∈ Finset.range (D + 1), (D - t + 1) ^ (s + 1)
          ≤ ∑ p ∈ Finset.range (D / k + 1) ×ˢ Finset.range k,
              (D - k * p.1 + 1) ^ (s + 1) := hsub
        _ = k * ∑ b ∈ Finset.range (D / k + 1), (D - k * b + 1) ^ (s + 1) := by
            rw [Finset.sum_product, Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            simp
    calc (D + 1) ^ (s + 1 + 1)
        ≤ (s + 2) * ∑ u ∈ Finset.range (D + 1), (u + 1) ^ (s + 1) :=
          pow_le_mul_sum_pow (s + 1) (D + 1)
      _ ≤ (s + 2) * (k * ∑ b ∈ Finset.range (D / k + 1), (D - k * b + 1) ^ (s + 1)) :=
          Nat.mul_le_mul_left _ hsum_step
      _ ≤ (s + 2) * (k * ∑ b ∈ Finset.range (D / k + 1),
            (weightedMonomials s k (D - k * b)).card * (s + 1).factorial * k ^ s) := by
          refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_)
          exact Finset.sum_le_sum fun b _ => ih (D - k * b)
      _ = (weightedMonomials (s + 1) k D).card * (s + 1 + 1).factorial * k ^ (s + 1) := by
          rw [hcard_eq, Nat.factorial_succ (s + 1), pow_succ, ← Finset.sum_mul, ← Finset.sum_mul]
          ring

/-- Finite set of exponent tuples of total degree strictly less than `r` in `s + 1` variables. -/
def multExponents (s r : ℕ) : Finset (Option (Fin s) →₀ ℕ) :=
  ((Fintype.piFinset fun _ : Option (Fin s) => Finset.range r).image exponentOfTuple).filter
    fun e => e none + ∑ j : Fin s, e (some j) < r

theorem mem_multExponents {s r : ℕ} {e : Option (Fin s) →₀ ℕ} :
    e ∈ multExponents s r ↔ e none + ∑ j : Fin s, e (some j) < r := by
  simp only [multExponents, Finset.mem_filter, Finset.mem_image, Fintype.mem_piFinset,
    Finset.mem_range, and_iff_right_iff_imp]
  intro hlt
  refine ⟨fun v => e v, fun v => ?_, by ext v; rfl⟩
  cases v with
  | none => dsimp only; omega
  | some j =>
    have h1 : e (some j) ≤ ∑ i : Fin s, e (some i) :=
      Finset.single_le_sum (f := fun i => e (some i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    dsimp only; omega

/-- Counting stars-and-bars: `#(multExponents s r) = Nat.choose (r + s) (s + 1)`. -/
theorem card_multExponents (s : ℕ) :
    ∀ r : ℕ, (multExponents s r).card = Nat.choose (r + s) (s + 1) := by
  induction s with
  | zero =>
    intro r
    have hbij : (multExponents 0 r).card = (Finset.range r).card := by
      refine Finset.card_nbij' (fun e => e none)
        (fun a => exponentOfTuple fun | none => a | some j => Fin.elim0 j) ?_ ?_ ?_ ?_
      · intro e he
        simp only [Finset.mem_coe, mem_multExponents, Finset.mem_range] at he ⊢
        simpa using he
      · intro a ha
        simp only [Finset.mem_coe, mem_multExponents, Finset.mem_range] at ha ⊢
        simpa using ha
      · intro e _
        refine Finsupp.ext fun v => ?_
        cases v with
        | none => rfl
        | some j => exact Fin.elim0 j
      · intro a _
        rfl
    rw [hbij, Finset.card_range, add_zero, Nat.choose_one_right]
  | succ s ih =>
    intro r
    let proj : (Option (Fin (s + 1)) →₀ ℕ) → (Option (Fin s) →₀ ℕ) :=
      fun e => exponentOfTuple fun
        | none => e none
        | some j => e (some j.castSucc)
    let lift (b : ℕ) : (Option (Fin s) →₀ ℕ) → (Option (Fin (s + 1)) →₀ ℕ) :=
      fun e => exponentOfTuple fun
        | none => e none
        | some j => Fin.lastCases b (fun i => e (some i)) j
    have hcard_eq :
        (multExponents (s + 1) r).card =
          ∑ b ∈ Finset.range r, (multExponents s (r - b)).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_nbij'
        (fun e => ⟨e (some (Fin.last s)), proj e⟩)
        (fun p => lift p.1 p.2) ?_ ?_ ?_ ?_
      · intro e he
        simp only [Finset.mem_coe, mem_multExponents] at he
        have hsplit : ∑ j : Fin (s + 1), e (some j) =
            (∑ j : Fin s, e (some j.castSucc)) + e (some (Fin.last s)) :=
          Fin.sum_univ_castSucc fun j => e (some j)
        rw [hsplit] at he
        refine Finset.mem_coe.mpr (Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩)
        · dsimp only; omega
        · rw [mem_multExponents]
          simp only [proj, exponentOfTuple_apply]
          omega
      · intro p hp
        obtain ⟨hb, hp2⟩ := Finset.mem_sigma.mp (Finset.mem_coe.mp hp)
        rw [Finset.mem_range] at hb
        rw [Finset.mem_coe, mem_multExponents]
        rw [mem_multExponents] at hp2
        have hsplit : ∑ j : Fin (s + 1), lift p.1 p.2 (some j) =
            (∑ j : Fin s, p.2 (some j)) + p.1 := by
          rw [Fin.sum_univ_castSucc]
          simp [lift]
        rw [hsplit]
        simp only [lift, exponentOfTuple_apply]
        omega
      · intro e _
        ext v
        cases v with
        | none => rfl
        | some j => refine Fin.lastCases ?_ (fun i => ?_) j <;> simp [lift, proj]
      · intro p _
        rcases p with ⟨b, e⟩
        refine Sigma.ext (by simp [lift]) (heq_of_eq ?_)
        ext v
        cases v with
        | none => rfl
        | some i => simp [proj, lift]
    rw [hcard_eq]
    have hsum :
        ∑ b ∈ Finset.range r, (multExponents s (r - b)).card =
          ∑ u ∈ Finset.range r, Nat.choose (u + 1 + s) (s + 1) := by
      refine Finset.sum_nbij' (fun b => r - 1 - b) (fun u => r - 1 - u)
        (fun b hb => Finset.mem_range.mpr (by have := Finset.mem_range.mp hb; omega))
        (fun u hu => Finset.mem_range.mpr (by have := Finset.mem_range.mp hu; omega))
        (fun b hb => by have := Finset.mem_range.mp hb; omega)
        (fun u hu => by have := Finset.mem_range.mp hu; omega)
        (fun b hb => by
          have := Finset.mem_range.mp hb
          rw [ih]
          congr 1
          omega)
    rw [hsum]
    clear hcard_eq hsum
    induction r with
    | zero =>
      simp
    | succ r ihr =>
      rw [Finset.sum_range_succ, ihr]
      have h1 : r + (s + 1) = r + 1 + s := by omega
      have h2 : r + 1 + (s + 1) = (r + 1 + s) + 1 := by omega
      rw [h1, h2, Nat.choose_succ_succ (r + 1 + s) (s + 1)]
      ring

/-- Multivariate Taylor shift of `Q` at a point `p : Option (Fin s) → F`. -/
def shiftMvPoly {F : Type*} [CommRing F] {s : ℕ} (p : Option (Fin s) → F) :
    MvPolynomial (Option (Fin s)) F →ₐ[F] MvPolynomial (Option (Fin s)) F :=
  MvPolynomial.aeval fun v => MvPolynomial.X v + MvPolynomial.C (p v)

/-- `Q` vanishes to multiplicity `r` at `p` iff all shifted coefficients of total degree `< r`
vanish. -/
def MvVanishesToOrder {F : Type*} [CommRing F] {s : ℕ} (r : ℕ)
    (p : Option (Fin s) → F) (Q : MvPolynomial (Option (Fin s)) F) : Prop :=
  ∀ e ∈ multExponents s r, (shiftMvPoly p Q).coeff e = 0

/-- Existence of a nonzero `(1, k, …, k)`-weighted degree `≤ D` multivariate polynomial vanishing
to multiplicity `r` at every point in `pts`, when `#pts * C(r + s, s + 1) < #weightedMonomials`. -/
theorem exists_nonzero_mvInterpolant {F : Type*} [Field F] {s k D r : ℕ}
    (hk : 1 ≤ k) {ι : Type*} [Fintype ι] (pts : ι → Option (Fin s) → F)
    (hcnt : Fintype.card ι * Nat.choose (r + s) (s + 1) < (weightedMonomials s k D).card) :
    ∃ Q : MvPolynomial (Option (Fin s)) F,
      Q ≠ 0 ∧
      (∀ e ∈ Q.support, wdeg k e ≤ D) ∧
      (∀ i : ι, MvVanishesToOrder r (pts i) Q) := by
  classical
  let V := (weightedMonomials s k D) → F
  let W := (ι × multExponents s r) → F
  let toPoly : V →ₗ[F] MvPolynomial (Option (Fin s)) F :=
    { toFun := fun c => ∑ e : weightedMonomials s k D, MvPolynomial.monomial e.1 (c e)
      map_add' := fun c₁ c₂ => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ => ?_
        exact map_add (MvPolynomial.monomial e.1) (c₁ e) (c₂ e)
      map_smul' := fun a c => by
        simp only [RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        exact (MvPolynomial.smul_monomial (s := e.1) (a := c e) a).symm }
  let evalMap : V →ₗ[F] W :=
    { toFun := fun c p => (shiftMvPoly (pts p.1) (toPoly c)).coeff p.2.1
      map_add' := fun c₁ c₂ => by
        ext ⟨i, e⟩
        change (shiftMvPoly (pts i) (toPoly (c₁ + c₂))).coeff e.1 =
          (shiftMvPoly (pts i) (toPoly c₁)).coeff e.1 + (shiftMvPoly (pts i) (toPoly c₂)).coeff e.1
        rw [map_add, map_add]
        simp
      map_smul' := fun a c => by
        ext ⟨i, e⟩
        change (shiftMvPoly (pts i) (toPoly (a • c))).coeff e.1 =
          a * (shiftMvPoly (pts i) (toPoly c)).coeff e.1
        rw [map_smul, map_smul, MvPolynomial.coeff_smul, smul_eq_mul] }
  have hdim : Module.finrank F W < Module.finrank F V := by
    rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_prod, Fintype.card_coe, Fintype.card_coe,
      card_multExponents]
    exact hcnt
  have hker_ne : LinearMap.ker evalMap ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective evalMap := LinearMap.ker_eq_bot.mp hbot
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    omega
  obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  refine ⟨toPoly c, ?_, ?_, ?_⟩
  · intro h0
    apply hc_ne
    ext ⟨e, he⟩
    have hcoeff : (toPoly c).coeff e = 0 := by rw [h0]; rfl
    simp only [toPoly, LinearMap.coe_mk, AddHom.coe_mk, MvPolynomial.coeff_sum,
      MvPolynomial.coeff_monomial] at hcoeff
    rw [Finset.sum_eq_single ⟨e, he⟩] at hcoeff
    · simp only [↓reduceIte] at hcoeff
      exact hcoeff
    · intro b _ hb
      have : b.1 ≠ e := fun h => hb (Subtype.ext h)
      simp [this]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  · intro e he
    rw [MvPolynomial.mem_support_iff] at he
    by_contra hgt
    apply he
    simp only [toPoly, LinearMap.coe_mk, AddHom.coe_mk, MvPolynomial.coeff_sum,
      MvPolynomial.coeff_monomial]
    refine Finset.sum_eq_zero fun b _ => ?_
    have hne : b.1 ≠ e := by
      intro hbeq
      exact hgt (hbeq ▸ (mem_weightedMonomials hk).mp b.2)
    simp [hne]
  · intro i e he
    have := congrFun (LinearMap.mem_ker.mp hc_mem) (i, ⟨e, he⟩)
    simpa [evalMap] using this

/-- Characteristic-independent root multiplicity lemma: if `Q` vanishes to order `r` at
`(α, f(α), f(γ α), …, f(γ^{s-1} α))`, then `(X - C α) ^ r` divides
`Q(X, f(X), f(γ X), …, f(γ^{s-1} X))`. -/
theorem pow_X_sub_C_dvd_eval_frs {F : Type*} [CommRing F] {s r : ℕ} {γ α : F}
    {f : F[X]} {Q : MvPolynomial (Option (Fin s)) F}
    (hvan : MvVanishesToOrder r
      (fun | none => α | some j => f.eval (γ ^ (j : ℕ) * α)) Q) :
    (X - C α) ^ r ∣
      MvPolynomial.aeval (fun | none => (X : F[X]) | some j => f.comp (C (γ ^ (j : ℕ)) * X)) Q := by
  set R : F[X] :=
    MvPolynomial.aeval (fun | none => (X : F[X]) | some j => f.comp (C (γ ^ (j : ℕ)) * X)) Q
  set p : Option (Fin s) → F := fun | none => α | some j => f.eval (γ ^ (j : ℕ) * α)
  -- For each `j`, `f(γ^j (X + α)) - f(γ^j α)` vanishes at `0`, hence equals `X * g_j`.
  have hg : ∀ j : Fin s, ∃ g : F[X],
      (f.comp (C (γ ^ (j : ℕ)) * X)).comp (X + C α) = X * g + C (f.eval (γ ^ (j : ℕ) * α)) := by
    intro j
    set h : F[X] := (f.comp (C (γ ^ (j : ℕ)) * X)).comp (X + C α) - C (f.eval (γ ^ (j : ℕ) * α))
    have h0 : h.eval 0 = 0 := by
      simp [h, Polynomial.eval_comp]
    obtain ⟨g, hg⟩ := Polynomial.dvd_iff_isRoot.mpr h0
    refine ⟨g, ?_⟩
    have : h = X * g := by simpa using hg
    linear_combination this
  choose g hg using hg
  -- Express `R.comp (X + C α)` via `shiftMvPoly p Q`.
  let φ : F[X] →ₐ[F] F[X] := Polynomial.aeval (X + C α)
  have hcomp_eq : R.comp (X + C α) =
      MvPolynomial.aeval (fun | none => (X : F[X]) | some j => X * g j) (shiftMvPoly p Q) := by
    have hφ : ∀ P : F[X], φ P = P.comp (X + C α) := fun P => by
      simp [φ, Polynomial.aeval_def, Polynomial.comp]
    rw [← hφ R]
    let lhs : MvPolynomial (Option (Fin s)) F →ₐ[F] F[X] :=
      φ.comp (MvPolynomial.aeval fun v : Option (Fin s) =>
        match v with | none => (X : F[X]) | some j => f.comp (C (γ ^ (j : ℕ)) * X))
    let rhs : MvPolynomial (Option (Fin s)) F →ₐ[F] F[X] :=
      (MvPolynomial.aeval fun v : Option (Fin s) =>
        match v with | none => (X : F[X]) | some j => X * g j).comp (shiftMvPoly p)
    change lhs Q = rhs Q
    congr 1
    apply MvPolynomial.algHom_ext
    intro v
    cases v with
    | none =>
      simp [lhs, rhs, shiftMvPoly, p, hφ]
    | some j =>
      simp only [lhs, rhs, AlgHom.coe_comp, Function.comp_apply, MvPolynomial.aeval_X,
        shiftMvPoly, map_add, MvPolynomial.aeval_C, Polynomial.algebraMap_eq, p, hφ]
      exact hg j
  -- Every monomial in `shiftMvPoly p Q` has total degree `≥ r`, hence evaluates to a
  -- multiple of `X^r`.
  have hXdvd : (X : F[X]) ^ r ∣ R.comp (X + C α) := by
    rw [hcomp_eq, MvPolynomial.as_sum (shiftMvPoly p Q), map_sum]
    refine Finset.dvd_sum fun e he => ?_
    have hdeg : r ≤ e none + ∑ j : Fin s, e (some j) := by
      by_contra hlt
      push Not at hlt
      have h0 := hvan e (mem_multExponents.mpr hlt)
      exact (MvPolynomial.mem_support_iff.mp he) h0
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => by simp)]
    rw [Fintype.prod_option]
    dsimp only
    have hprod_eq :
        ∏ j : Fin s, (X * g j) ^ e (some j) =
          X ^ (∑ j : Fin s, e (some j)) * ∏ j : Fin s, (g j) ^ e (some j) := by
      simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    rw [hprod_eq, Polynomial.algebraMap_eq]
    have hpow_dvd : (X : F[X]) ^ r ∣ X ^ (e none + ∑ j : Fin s, e (some j)) :=
      pow_dvd_pow X hdeg
    obtain ⟨u, hu⟩ := hpow_dvd
    refine ⟨C ((shiftMvPoly p Q).coeff e) * u * ∏ j : Fin s, g j ^ e (some j), ?_⟩
    have hX : (X : F[X]) ^ e none * X ^ (∑ j : Fin s, e (some j)) =
        X ^ (e none + ∑ j : Fin s, e (some j)) := (pow_add _ _ _).symm
    calc C ((shiftMvPoly p Q).coeff e) *
          (X ^ e none * (X ^ (∑ j : Fin s, e (some j)) * ∏ j : Fin s, g j ^ e (some j)))
        = C ((shiftMvPoly p Q).coeff e) *
            (X ^ e none * X ^ (∑ j : Fin s, e (some j))) * ∏ j : Fin s, g j ^ e (some j) := by
          ring
      _ = C ((shiftMvPoly p Q).coeff e) *
            (X ^ r * u) * ∏ j : Fin s, g j ^ e (some j) := by rw [hX, hu]
      _ = X ^ r * (C ((shiftMvPoly p Q).coeff e) * u *
            ∏ j : Fin s, g j ^ e (some j)) := by ring
  -- Substitute `X ↦ X - C α` back.
  obtain ⟨q, hq⟩ := hXdvd
  refine ⟨q.comp (X - C α), ?_⟩
  have hback : (R.comp (X + C α)).comp (X - C α) = R := by
    rw [Polynomial.comp_assoc]
    simp
  rw [← hback, hq, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp]

/-- Degree bound on the univariate evaluation `Q(X, f(X), …, f(γ^{s-1} X))`. -/
theorem natDegree_eval_frs_le {F : Type*} [CommRing F] {s k D : ℕ} {γ : F}
    {f : F[X]} (hf : f.natDegree ≤ k) {Q : MvPolynomial (Option (Fin s)) F}
    (hQ : ∀ e ∈ Q.support, wdeg k e ≤ D) :
    (MvPolynomial.aeval (fun v : Option (Fin s) =>
        match v with | none => (X : F[X]) | some j => f.comp (C (γ ^ (j : ℕ)) * X)) Q).natDegree
      ≤ D := by
  rw [MvPolynomial.as_sum Q, map_sum]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun e he => ?_)
  dsimp only [Function.comp_def]
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => by simp),
    Fintype.prod_option, Polynomial.algebraMap_eq]
  dsimp only
  have hf_comp : ∀ j : Fin s, (f.comp (C (γ ^ (j : ℕ)) * X)).natDegree ≤ k := fun j =>
    Polynomial.natDegree_comp_le.trans <| by
      have hlin : (C (γ ^ (j : ℕ)) * X).natDegree ≤ 1 :=
        (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
      calc f.natDegree * (C (γ ^ (j : ℕ)) * X).natDegree ≤ k * 1 := Nat.mul_le_mul hf hlin
        _ = k := mul_one k
  have hprod : (∏ j : Fin s, (f.comp (C (γ ^ (j : ℕ)) * X)) ^ e (some j)).natDegree ≤
      k * ∑ j : Fin s, e (some j) := by
    calc (∏ j : Fin s, (f.comp (C (γ ^ (j : ℕ)) * X)) ^ e (some j)).natDegree
        ≤ ∑ j : Fin s, ((f.comp (C (γ ^ (j : ℕ)) * X)) ^ e (some j)).natDegree :=
          Polynomial.natDegree_prod_le _ _
      _ ≤ ∑ j : Fin s, e (some j) * k := Finset.sum_le_sum fun j _ =>
          (Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left _ (hf_comp j))
      _ = k * ∑ j : Fin s, e (some j) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hX : ((X : F[X]) ^ e none).natDegree ≤ e none := Polynomial.natDegree_X_pow_le _
  calc (C (Q.coeff e) *
        (X ^ e none * ∏ j : Fin s, (f.comp (C (γ ^ (j : ℕ)) * X)) ^ e (some j))).natDegree
      ≤ (X ^ e none * ∏ j : Fin s, (f.comp (C (γ ^ (j : ℕ)) * X)) ^ e (some j)).natDegree :=
        Polynomial.natDegree_C_mul_le _ _
    _ ≤ ((X : F[X]) ^ e none).natDegree +
          (∏ j : Fin s, (f.comp (C (γ ^ (j : ℕ)) * X)) ^ e (some j)).natDegree :=
        Polynomial.natDegree_mul_le
    _ ≤ e none + k * ∑ j : Fin s, e (some j) := Nat.add_le_add hX hprod
    _ ≤ D := hQ e he

end MultivariateInterpolation

/-! ### 3. Guruswami–Rudra list-recoverability of folded Reed–Solomon codes -/

section FRSListRecovery

private theorem base_q_encode_inj {q s : ℕ} (hq : 1 ≤ q) :
    ∀ (e₁ e₂ : Fin s →₀ ℕ), (∀ j, e₁ j < q) → (∀ j, e₂ j < q) →
      (∑ j : Fin s, e₁ j * q ^ (j : ℕ)) = (∑ j : Fin s, e₂ j * q ^ (j : ℕ)) → e₁ = e₂ := by
  induction s with
  | zero =>
    intro e₁ e₂ _ _ _
    ext j
    exact Fin.elim0 j
  | succ s ih =>
    intro e₁ e₂ h₁ h₂ hsum
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hsum
    have hfac : ∀ e : Fin (s + 1) →₀ ℕ,
        ∑ i : Fin s, e i.succ * q ^ ((i.succ : ℕ)) = q * ∑ i : Fin s, e i.succ * q ^ (i : ℕ) := by
      intro e
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.val_succ, pow_succ']
      ring
    simp only [Fin.val_zero, pow_zero, mul_one, hfac] at hsum
    have h0 : e₁ 0 = e₂ 0 := by
      have hmod := congrArg (· % q) hsum
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (h₁ 0), Nat.mod_eq_of_lt (h₂ 0)] at hmod
      exact hmod
    rw [h0] at hsum
    have hrest :
        (∑ i : Fin s, e₁ i.succ * q ^ (i : ℕ)) = ∑ i : Fin s, e₂ i.succ * q ^ (i : ℕ) :=
      Nat.eq_of_mul_eq_mul_left hq (Nat.add_left_cancel hsum)
    let e₁' : Fin s →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => e₁ i.succ
    let e₂' : Fin s →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => e₂ i.succ
    have he' : e₁' = e₂' := ih e₁' e₂' (fun i => h₁ i.succ) (fun i => h₂ i.succ) hrest
    ext j
    refine Fin.cases h0 (fun i => ?_) j
    exact DFunLike.congr_fun he' i

private theorem base_q_encode_lt {q s : ℕ} (e : Fin s →₀ ℕ) (he : ∀ j, e j < q) :
    (∑ j : Fin s, e j * q ^ (j : ℕ)) < q ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ']
    let e' : Fin s →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => e i.succ
    have hlt' : (∑ i : Fin s, e' i * q ^ (i : ℕ)) < q ^ s := ih e' fun i => he i.succ
    have hsum_eq : ∑ i : Fin s, e i.succ * (q * q ^ (i : ℕ)) =
        q * ∑ i : Fin s, e' i * q ^ (i : ℕ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change e i.succ * (q * q ^ (i : ℕ)) = q * (e i.succ * q ^ (i : ℕ))
      ring
    rw [hsum_eq]
    have h0 := he 0
    have h1 : (∑ i : Fin s, e' i * q ^ (i : ℕ)) + 1 ≤ q ^ s := hlt'
    nlinarith

/-- Frobenius shift identity in `K = AdjoinRoot (X^(q-1) - C γ)` over a finite field `F` of size
`q`: evaluating `f(γ^j X)` in `K` equals `(f(X))^(q^j)` in `K`. -/
private theorem adjoinRoot_frobenius_shift {F : Type*} [Field F] [Fintype F]
    {γ : F} {E : F[X]} (hE : E = X ^ (Fintype.card F - 1) - C γ)
    [Fact (Irreducible E)] (f : F[X]) :
    ∀ j : ℕ,
      AdjoinRoot.mk E (f.comp (C (γ ^ j) * X)) =
        (AdjoinRoot.mk E f) ^ (Fintype.card F ^ j) := by
  set q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  -- First prove the `j = 1` step: `mk E (f.comp (C γ * X)) = (mk E f) ^ q`.
  have hstep : ∀ g : F[X], AdjoinRoot.mk E (g.comp (C γ * X)) = (AdjoinRoot.mk E g) ^ q := by
    intro g
    obtain ⟨p, hchar, r, hp, hq_pow⟩ := FiniteField.card' (K := F)
    have : Fact p.Prime := ⟨hp⟩
    have : CharP F p := hchar
    have : CharP (AdjoinRoot E) p :=
      charP_of_injective_algebraMap (algebraMap F (AdjoinRoot E)).injective p
    have hq_eq : q = p ^ (r : ℕ) := by simpa [q] using hq_pow
    have hadd_q : ∀ x y : AdjoinRoot E, (x + y) ^ q = x ^ q + y ^ q := by
      intro x y
      rw [hq_eq]
      generalize (r : ℕ) = m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [pow_succ, pow_mul, pow_mul, pow_mul, ihm, add_pow_char]
    have hroot : AdjoinRoot.root E ^ q = AdjoinRoot.of E γ * AdjoinRoot.root E := by
      have hzero : Polynomial.aeval (AdjoinRoot.root E) (X ^ (q - 1) - C γ) = 0 := by
        rw [← hE, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
      simp only [map_sub, map_pow, aeval_X, aeval_C] at hzero
      have hpow : AdjoinRoot.root E ^ (q - 1) = AdjoinRoot.of E γ := sub_eq_zero.mp hzero
      have hq1 : q = (q - 1) + 1 := by omega
      conv_lhs => rw [hq1, pow_succ, hpow]
    have hF_fix : ∀ c : F, (AdjoinRoot.of E c) ^ q = AdjoinRoot.of E c := by
      intro c
      rw [← map_pow, FiniteField.pow_card c]
    refine Polynomial.induction_on' g ?_ ?_
    · intro g₁ g₂ ih₁ ih₂
      rw [Polynomial.add_comp, map_add, map_add, hadd_q, ih₁, ih₂]
    · intro n c
      rw [Polynomial.monomial_comp, ← Polynomial.C_mul_X_pow_eq_monomial]
      simp only [map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
      rw [mul_pow, mul_pow, ← pow_mul, mul_comm n q, pow_mul, hF_fix, hroot, mul_pow]
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    have hcomp : f.comp (C (γ ^ (j + 1)) * X) = (f.comp (C (γ ^ j) * X)).comp (C γ * X) := by
      rw [Polynomial.comp_assoc]
      congr 1
      simp [pow_succ, map_mul, mul_assoc]
    rw [hcomp, hstep, ih, ← pow_mul, ← pow_succ]

/-- Strip the largest power of a prime element `E` dividing a nonzero multivariate polynomial `Q`
over `F[X]`. -/
private theorem exists_not_dvd_factor_mvPoly {F : Type*} [Field F] {s : ℕ} {E : F[X]}
    (hE : Prime E) {Q : MvPolynomial (Fin s) F[X]} (hQ : Q ≠ 0) :
    ∃ (t : ℕ) (Q₁ : MvPolynomial (Fin s) F[X]),
      Q = MvPolynomial.C (E ^ t) * Q₁ ∧
      Q₁.support ⊆ Q.support ∧
      ∃ e ∈ Q₁.support, ¬(E ∣ Q₁.coeff e) := by
  classical
  obtain ⟨e₀, he₀⟩ : Q.support.Nonempty := MvPolynomial.support_nonempty.mpr hQ
  suffices h : ∀ d : ℕ, ∀ Q : MvPolynomial (Fin s) F[X],
      e₀ ∈ Q.support → (Q.coeff e₀).natDegree ≤ d →
      ∃ (t : ℕ) (Q₁ : MvPolynomial (Fin s) F[X]),
        Q = MvPolynomial.C (E ^ t) * Q₁ ∧
        Q₁.support ⊆ Q.support ∧
        ∃ e ∈ Q₁.support, ¬(E ∣ Q₁.coeff e) by
    exact h _ Q he₀ le_rfl
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro Q hQ0 hd
    by_cases hall : ∀ e ∈ Q.support, E ∣ Q.coeff e
    · choose c hc using fun e =>
        if he : e ∈ Q.support then hall e he else ⟨0, by
          rw [MvPolynomial.notMem_support_iff.mp he]; simp⟩
      let Q' : MvPolynomial (Fin s) F[X] :=
        ∑ e ∈ Q.support, MvPolynomial.monomial e (c e)
      have hQ_eq : Q = MvPolynomial.C E * Q' := by
        apply MvPolynomial.ext
        intro e
        rw [MvPolynomial.coeff_C_mul]
        simp only [Q', MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
        by_cases he : e ∈ Q.support
        · rw [Finset.sum_eq_single e (fun b _ hb => by simp [hb]) (fun h => absurd he h)]
          simp only [↓reduceIte]
          exact hc e
        · rw [Finset.sum_eq_zero (fun b hb => by
            have : b ≠ e := fun h => he (h ▸ hb)
            simp [this]), mul_zero, MvPolynomial.notMem_support_iff.mp he]
      have hsupp_sub : Q'.support ⊆ Q.support := by
        intro e he
        by_contra hnot
        apply (MvPolynomial.mem_support_iff.mp he)
        simp only [Q', MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
        exact Finset.sum_eq_zero fun b hb => by
          have : b ≠ e := fun h => hnot (h ▸ hb)
          simp [this]
      have hQ'0 : e₀ ∈ Q'.support := by
        rw [MvPolynomial.mem_support_iff]
        intro h0
        have := congrArg (fun P : MvPolynomial (Fin s) F[X] => P.coeff e₀) hQ_eq
        rw [MvPolynomial.coeff_C_mul, h0, mul_zero] at this
        exact (MvPolynomial.mem_support_iff.mp hQ0) this
      have hE_deg_pos : 0 < E.natDegree := hE.irreducible.natDegree_pos
      have hdeg_lt : (Q'.coeff e₀).natDegree < d := by
        have hce0 := congrArg (fun P : MvPolynomial (Fin s) F[X] => P.coeff e₀) hQ_eq
        rw [MvPolynomial.coeff_C_mul] at hce0
        have hc_ne : Q'.coeff e₀ ≠ 0 := MvPolynomial.mem_support_iff.mp hQ'0
        have hmul := congrArg Polynomial.natDegree hce0
        rw [Polynomial.natDegree_mul hE.ne_zero hc_ne] at hmul
        omega
      obtain ⟨t, Q₁, hQ'eq, hQ₁sub, hndvd⟩ := ih _ hdeg_lt Q' hQ'0 le_rfl
      refine ⟨t + 1, Q₁, ?_, hQ₁sub.trans hsupp_sub, hndvd⟩
      rw [hQ_eq, hQ'eq, ← mul_assoc, ← map_mul, pow_succ']
    · push Not at hall
      obtain ⟨e, he, hndvd⟩ := hall
      exact ⟨0, Q, by simp, Finset.Subset.refl _, e, he, hndvd⟩

/-- **Guruswami–Rudra list-recoverability of folded RS codes** (`lem: list recover of FRS`,
[GR08, Rudra 2007], `main.tex:412-420`): over a finite field `𝔽_q` with `N = q - 1 = n * m` and
generator `γ` of `𝔽_q^*`, the `m`-folded Reed–Solomon code `RS^{(m)}_{𝔽_q, γ, k}` (polynomials of
degree at most `k ≥ 1`) is `(ζ, ℓ, q ^ s)` list-recoverable whenever the two Guruswami–Rudra
inequalities hold. -/
theorem frs_list_recoverable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {γ : F} (hγ0 : γ ≠ 0) (hord : orderOf γ = Fintype.card F - 1)
    {n m k ℓ r s : ℕ} (hnm : n * m = Fintype.card F - 1)
    (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r) (hs : 1 ≤ s) (hsm : s ≤ m)
    {ζ : ℝ} (_hζ0 : 0 < ζ)
    (h1 : (1 + (s : ℝ) / r) * ((Fintype.card F - 1 : ℕ) * ℓ * k ^ s : ℝ) ^ (1 / (s + 1 : ℝ)) /
            (m - s + 1 : ℕ) ≤ ζ * (Fintype.card F - 1 : ℕ) / m)
    (h2 : ((r + s : ℕ) : ℝ) * (((Fintype.card F - 1 : ℕ) * ℓ : ℝ) / k) ^ (1 / (s + 1 : ℝ)) <
            (Fintype.card F : ℝ)) :
    IsListRecoverableCode
      (InformationTheory.frsCode γ m n (k + 1) : Set (Fin n → Fin m → F))
      ζ ℓ (Fintype.card F ^ s) := by
  classical
  set q := Fintype.card F
  set N := q - 1
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hNpos : 0 < N := by omega
  have hm_pos : 0 < m := by omega
  have hn_pos : 0 < n := by
    by_contra h0
    have : n = 0 := by omega
    rw [this, zero_mul] at hnm
    omega
  have hs1_pos : (0 : ℝ) < (s + 1 : ℝ) := by positivity
  have hms_pos : (0 : ℝ) < ((m - s + 1 : ℕ) : ℝ) := by positivity
  -- Choose the weighted degree bound `D = ⌈M⌉₊ - 1`.
  set M : ℝ := ((r + s : ℕ) : ℝ) * ((N * ℓ * k ^ s : ℕ) : ℝ) ^ (1 / (s + 1 : ℝ))
  have hM_pos : 0 < M := by
    unfold M
    have hbase : (0 : ℝ) < ((N * ℓ * k ^ s : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (Nat.mul_pos hNpos hℓ) (pow_pos hk s)
    exact mul_pos (by positivity) (Real.rpow_pos_of_pos hbase _)
  set D : ℕ := ⌈M⌉₊ - 1
  have hceil_pos : 1 ≤ ⌈M⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hM_pos).ne'
  have hD1 : D + 1 = ⌈M⌉₊ := Nat.sub_add_cancel hceil_pos
  have hM_le_D1 : M ≤ (D + 1 : ℝ) := by
    rw [← Nat.cast_add_one, hD1]
    exact Nat.le_ceil M
  -- Inequality (A): `N * ℓ * C(r + s, s + 1) < #(weightedMonomials s k D)`.
  have hinterp_cnt :
      N * ℓ * Nat.choose (r + s) (s + 1) < (weightedMonomials s k D).card := by
    have hM_pow : M ^ (s + 1) = ((r + s : ℕ) : ℝ) ^ (s + 1) * ((N * ℓ * k ^ s : ℕ) : ℝ) := by
      unfold M
      rw [mul_pow, ← Real.rpow_natCast (((N * ℓ * k ^ s : ℕ) : ℝ) ^ _),
        ← Real.rpow_mul (Nat.cast_nonneg _)]
      have hexp : (1 / (s + 1 : ℝ)) * ((s + 1 : ℕ) : ℝ) = 1 := by
        push_cast; field_simp
      rw [hexp, Real.rpow_one]
    have hD1_pow : ((r + s : ℕ) : ℝ) ^ (s + 1) * ((N * ℓ * k ^ s : ℕ) : ℝ) ≤
        ((D + 1 : ℕ) : ℝ) ^ (s + 1) := by
      rw [← hM_pow]
      exact pow_le_pow_left₀ hM_pos.le (by simpa using hM_le_D1) (s + 1)
    have hD1_nat : (r + s) ^ (s + 1) * (N * ℓ * k ^ s) ≤ (D + 1) ^ (s + 1) := by
      exact_mod_cast hD1_pow
    -- Strictly: `C(r + s, s + 1) * (s + 1)! = descFactorial (r + s) (s + 1) < (r + s)^(s + 1)`.
    have hdesc_lt : Nat.choose (r + s) (s + 1) * (s + 1).factorial < (r + s) ^ (s + 1) := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_lt_pow (by omega) (by omega)
    have hmon := pow_le_card_weightedMonomials s k hk D
    have hstrict :
        N * ℓ * Nat.choose (r + s) (s + 1) * (s + 1).factorial * k ^ s <
          (weightedMonomials s k D).card * (s + 1).factorial * k ^ s := by
      calc N * ℓ * Nat.choose (r + s) (s + 1) * (s + 1).factorial * k ^ s
          = (Nat.choose (r + s) (s + 1) * (s + 1).factorial) * (N * ℓ * k ^ s) := by ring
        _ < (r + s) ^ (s + 1) * (N * ℓ * k ^ s) :=
            Nat.mul_lt_mul_of_pos_right hdesc_lt (Nat.mul_pos (Nat.mul_pos hNpos hℓ) (pow_pos hk s))
        _ ≤ (D + 1) ^ (s + 1) := hD1_nat
        _ ≤ (weightedMonomials s k D).card * (s + 1).factorial * k ^ s := hmon
    have hpos_fac : 0 < (s + 1).factorial * k ^ s :=
      Nat.mul_pos (Nat.factorial_pos _) (pow_pos hk s)
    rw [mul_assoc _ (s + 1).factorial, mul_assoc _ (s + 1).factorial] at hstrict
    exact Nat.lt_of_mul_lt_mul_right hstrict
  -- Inequality (B): `D < k * q` (so every `Y_j`-exponent is strictly less than `q`).
  have hD_lt_kq : D < k * q := by
    have hM_lt : M < (k * q : ℝ) := by
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      have hdiv_eq :
          ((N * ℓ * k ^ s : ℕ) : ℝ) ^ (1 / (s + 1 : ℝ)) =
            (k : ℝ) * (((N * ℓ : ℕ) : ℝ) / k) ^ (1 / (s + 1 : ℝ)) := by
        have h1 : ((N * ℓ * k ^ s : ℕ) : ℝ) = ((k : ℝ) ^ (s + 1)) * (((N * ℓ : ℕ) : ℝ) / k) := by
          push_cast
          field_simp
          ring
        rw [h1, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (k : ℝ),
          ← Real.rpow_mul hk_pos.le]
        have hexp : ((s + 1 : ℕ) : ℝ) * (1 / (s + 1 : ℝ)) = 1 := by push_cast; field_simp
        rw [hexp, Real.rpow_one]
      have hM_eq : M = (k : ℝ) * (((r + s : ℕ) : ℝ) *
          (((N * ℓ : ℕ) : ℝ) / k) ^ (1 / (s + 1 : ℝ))) := by
        unfold M
        rw [hdiv_eq]
        ring
      rw [hM_eq]
      exact mul_lt_mul_of_pos_left (by simpa [N, q] using h2) hk_pos
    have hceil_le : ⌈M⌉₊ ≤ k * q := Nat.ceil_le.mpr (by exact_mod_cast hM_lt.le)
    omega
  -- Inequality (C): `M ≤ r * (ζ * n) * (m - s + 1)`.
  have hM_le_roots : M ≤ (r : ℝ) * (ζ * (n : ℝ)) * ((m - s + 1 : ℕ) : ℝ) := by
    have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
    have h1' : ((r + s : ℕ) : ℝ) / r * ((N * ℓ * k ^ s : ℕ) : ℝ) ^ (1 / (s + 1 : ℝ)) /
        ((m - s + 1 : ℕ) : ℝ) ≤ ζ * (n : ℝ) := by
      have hNm : ((N : ℝ) / m) = (n : ℝ) := by
        have : (n : ℝ) * (m : ℝ) = (N : ℝ) := by exact_mod_cast hnm
        field_simp
        linarith
      have hadd : (1 + (s : ℝ) / r) = ((r + s : ℕ) : ℝ) / r := by
        push_cast; field_simp
      rw [← hadd, ← hNm, ← mul_div_assoc]
      simpa [N, mul_assoc] using h1
    have h1'' := mul_le_mul_of_nonneg_left h1' (mul_nonneg hr_pos.le hms_pos.le)
    calc M = (r : ℝ) * ((m - s + 1 : ℕ) : ℝ) *
          (((r + s : ℕ) : ℝ) / r * ((N * ℓ * k ^ s : ℕ) : ℝ) ^ (1 / (s + 1 : ℝ)) /
            ((m - s + 1 : ℕ) : ℝ)) := by
          unfold M
          field_simp
      _ ≤ (r : ℝ) * ((m - s + 1 : ℕ) : ℝ) * (ζ * (n : ℝ)) := h1''
      _ = (r : ℝ) * (ζ * (n : ℝ)) * ((m - s + 1 : ℕ) : ℝ) := by ring
  -- Now prove list-recoverability for an arbitrary list tuple `S : Fin n → Finset (Fin m → F)`.
  rw [isListRecoverableCode_iff]
  intro S hS
  -- Build the finite point set of all sliding windows of length `s` from all `y ∈ S i`.
  let winIdx := Σ (i : Fin n), (S i) × Fin (m - s + 1)
  let pts : winIdx → Option (Fin s) → F := fun ⟨i, ⟨y, _⟩, j⟩ v =>
    match v with
    | none => γ ^ ((i : ℕ) * m + (j : ℕ))
    | some a => y ⟨(j : ℕ) + (a : ℕ), by omega⟩
  have hcard_pts : Fintype.card winIdx ≤ N * ℓ := by
    calc Fintype.card winIdx
        = ∑ i : Fin n, (S i).card * (m - s + 1) := by
          simp [winIdx, Fintype.card_sigma, Fintype.card_prod]
      _ ≤ ∑ _i : Fin n, ℓ * m := by
          refine Finset.sum_le_sum fun i _ => Nat.mul_le_mul (hS i) (by omega)
      _ = n * (ℓ * m) := by simp
      _ = N * ℓ := by rw [← hnm]; ring
  have hpts_cnt : Fintype.card winIdx * Nat.choose (r + s) (s +
    1) < (weightedMonomials s k D).card :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ hcard_pts) hinterp_cnt
  obtain ⟨Q, hQ_ne, hQ_deg, hQ_van⟩ := exists_nonzero_mvInterpolant hk pts hpts_cnt
  -- Every agreeing codeword `x ∈ C` comes from a polynomial `f` with `f.natDegree ≤ min k (N - 1)`
  -- satisfying `Q(X, f(X), …, f(γ^{s-1} X)) = 0`.
  have hpoly_vanish :
      ∀ x ∈ InformationTheory.frsCode γ m n (k + 1),
        ζ * (n : ℝ) ≤ ((InformationTheory.agreementFinset x S).card : ℝ) →
        ∃ f : F[X], f.natDegree < N ∧
          InformationTheory.frsEncode γ m n f = x ∧
          MvPolynomial.aeval (fun | none => (X : F[X]) | some j => f.comp (C (γ ^ (j : ℕ)) * X)) Q =
            0 := by
    intro x hx hagree
    obtain ⟨f₀, hf₀_deg, hf₀_eq⟩ := InformationTheory.mem_frsCode.mp hx
    have hf₀_lt : f₀.degree < ((k + 1 : ℕ) : WithBot ℕ) := Polynomial.mem_degreeLT.mp hf₀_deg
    set gN : F[X] := X ^ N - C (1 : F)
    have hgN_monic : gN.Monic := Polynomial.monic_X_pow_sub_C (1 : F) hNpos.ne'
    have hgN_deg : gN.degree = (N : WithBot ℕ) := Polynomial.degree_X_pow_sub_C hNpos (1 : F)
    let f : F[X] := if k < N then f₀ else f₀ %ₘ gN
    have hmod_lt : (f₀ %ₘ gN).natDegree < N := by
      by_cases h0 : f₀ %ₘ gN = 0
      · simpa [h0] using hNpos
      · have hmd := Polynomial.degree_modByMonic_lt f₀ hgN_monic
        rw [hgN_deg] at hmd
        exact (Polynomial.natDegree_lt_iff_degree_lt h0).mpr hmd
    have hf_natDeg_k : f.natDegree ≤ k := by
      dsimp only [f]
      split_ifs with hkN
      · by_cases h0 : f₀ = 0
        · simp [h0]
        · exact Nat.lt_succ_iff.mp ((Polynomial.natDegree_lt_iff_degree_lt h0).mpr hf₀_lt)
      · omega
    have hf_natDeg_N : f.natDegree < N := by
      dsimp only [f]
      split_ifs with hkN
      · by_cases h0 : f₀ = 0
        · simpa [h0] using hNpos
        · have := (Polynomial.natDegree_lt_iff_degree_lt h0).mpr hf₀_lt; omega
      · exact hmod_lt
    have hf_eval : ∀ i : Fin n, ∀ j : Fin m, f.eval (γ ^ ((i : ℕ) * m + (j : ℕ))) = x i j := by
      intro i j
      dsimp only [f]
      split_ifs with hkN
      · exact hf₀_eq i j
      · have hmod := Polynomial.modByMonic_add_div f₀ gN
        have hval := congrArg (Polynomial.eval (γ ^ ((i : ℕ) * m + (j : ℕ)))) hmod
        have hpow_one : (γ ^ ((i : ℕ) * m + (j : ℕ))) ^ N = 1 := by
          rw [← pow_mul, mul_comm, pow_mul, ← hord, pow_orderOf_eq_one, one_pow]
        have hgN_zero : gN.eval (γ ^ ((i : ℕ) * m + (j : ℕ))) = 0 := by
          simp [gN, hpow_one]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, hgN_zero, zero_mul, add_zero] at hval
        rw [hval, hf₀_eq i j]
    refine ⟨f, hf_natDeg_N, by ext i j; rw [InformationTheory.frsEncode_apply]; exact hf_eval i j,
      ?_⟩
    set R : F[X] :=
      MvPolynomial.aeval (fun | none => (X : F[X]) | some j => f.comp (C (γ ^ (j : ℕ)) * X)) Q
    by_contra hR_ne
    let agreePts : Finset F :=
      ((InformationTheory.agreementFinset x S) ×ˢ (Finset.univ : Finset (Fin (m - s + 1)))).image
        fun p => γ ^ ((p.1 : ℕ) * m + (p.2 : ℕ))
    have hinj_γ : Function.Injective (fun t : Fin (n * m) => γ ^ (t : ℕ)) := by
      have hinj := InformationTheory.injective_pow_fin_of_le_orderOf hγ0 (m := m) (N := n)
        (by rw [mul_comm, hnm, hord])
      intro t₁ t₂ ht
      have := hinj (a₁ := Fin.cast (mul_comm n m) t₁) (a₂ := Fin.cast (mul_comm n m) t₂)
        (by simpa using ht)
      exact Fin.ext (by simpa using congrArg Fin.val this)
    have hcard_agreePts :
        agreePts.card = (InformationTheory.agreementFinset x S).card * (m - s + 1) := by
      rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_univ, Fintype.card_fin]
      intro p₁ _ p₂ _ hp
      have h1 : (p₁.1 : ℕ) * m + (p₁.2 : ℕ) < n * m := by
        have hp₁1 : (p₁.1 : ℕ) + 1 ≤ n := p₁.1.isLt
        have hp₁2 : (p₁.2 : ℕ) < m := by omega
        calc (p₁.1 : ℕ) * m + (p₁.2 : ℕ) < (p₁.1 : ℕ) * m + m := by omega
          _ = ((p₁.1 : ℕ) + 1) * m := by ring
          _ ≤ n * m := Nat.mul_le_mul_right m hp₁1
      have h2 : (p₂.1 : ℕ) * m + (p₂.2 : ℕ) < n * m := by
        have hp₂1 : (p₂.1 : ℕ) + 1 ≤ n := p₂.1.isLt
        have hp₂2 : (p₂.2 : ℕ) < m := by omega
        calc (p₂.1 : ℕ) * m + (p₂.2 : ℕ) < (p₂.1 : ℕ) * m + m := by omega
          _ = ((p₂.1 : ℕ) + 1) * m := by ring
          _ ≤ n * m := Nat.mul_le_mul_right m hp₂1
      have heq : (p₁.1 : ℕ) * m + (p₁.2 : ℕ) = (p₂.1 : ℕ) * m + (p₂.2 : ℕ) :=
        congrArg Fin.val (hinj_γ (a₁ := ⟨_, h1⟩) (a₂ := ⟨_, h2⟩) hp)
      have hp1 : (p₁.2 : ℕ) < m := by omega
      have hp2 : (p₂.2 : ℕ) < m := by omega
      have hdiv : (p₁.1 : ℕ) = (p₂.1 : ℕ) := by
        have h := congrArg (· / m) heq
        rw [add_comm ((p₁.1 : ℕ) * m), Nat.add_mul_div_right _ _ hm_pos, Nat.div_eq_of_lt hp1,
          zero_add, add_comm ((p₂.1 : ℕ) * m), Nat.add_mul_div_right _ _ hm_pos,
          Nat.div_eq_of_lt hp2, zero_add] at h
        exact h
      rw [hdiv] at heq
      exact Prod.ext (Fin.ext hdiv) (Fin.ext (Nat.add_left_cancel heq))
    have hdvd_each : ∀ α ∈ agreePts, (X - C α) ^ r ∣ R := by
      intro α hα
      obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.mp hα
      have hi : x i ∈ S i := InformationTheory.mem_agreementFinset.mp (Finset.mem_product.mp hij).1
      have hvan_ij := hQ_van ⟨i, ⟨x i, hi⟩, j⟩
      have hpts_eq :
          pts ⟨i, ⟨x i, hi⟩, j⟩ =
            (fun | none => γ ^ ((i : ℕ) * m + (j : ℕ))
                 | some a => f.eval (γ ^ (a : ℕ) * γ ^ ((i : ℕ) * m + (j : ℕ)))) := by
        funext v
        cases v with
        | none => rfl
        | some a =>
          simp only [pts]
          rw [← pow_add, show (a : ℕ) + ((i : ℕ) * m + (j : ℕ)) = (i : ℕ) * m + ((j : ℕ) + (a : ℕ))
            by ring]
          exact (hf_eval i ⟨(j : ℕ) + (a : ℕ), by omega⟩).symm
      rw [hpts_eq] at hvan_ij
      exact pow_X_sub_C_dvd_eval_frs hvan_ij
    have hdvd_prod : (∏ α ∈ agreePts, (X - C α) ^ r) ∣ R := by
      refine Finset.prod_dvd_of_coprime (fun α₁ _ α₂ _ hne => ?_) hdvd_each
      exact ((Polynomial.pairwise_coprime_X_sub_C Function.injective_id hne).pow_left).pow_right
    have hdeg_prod : (∏ α ∈ agreePts, (X - C α) ^ r).natDegree = r * agreePts.card := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun α _ => (Polynomial.monic_X_sub_C α).pow r]
      simp [Polynomial.natDegree_pow, mul_comm]
    have hdeg_le : r * agreePts.card ≤ D := by
      rw [← hdeg_prod]
      have h1 := Polynomial.natDegree_le_of_dvd hdvd_prod hR_ne
      have h2 : R.natDegree ≤ D := natDegree_eval_frs_le (γ := γ) hf_natDeg_k hQ_deg
      exact h1.trans h2
    have hM_le_prod : M ≤ ((r * agreePts.card : ℕ) : ℝ) := by
      rw [hcard_agreePts, Nat.cast_mul, Nat.cast_mul]
      calc M ≤ (r : ℝ) * (ζ * (n : ℝ)) * ((m - s + 1 : ℕ) : ℝ) := hM_le_roots
        _ ≤ (r : ℝ) * ((InformationTheory.agreementFinset x S).card : ℝ) *
              ((m - s + 1 : ℕ) : ℝ) := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hagree (Nat.cast_nonneg r)) (Nat.cast_nonneg _)
        _ = (r : ℝ) * (((InformationTheory.agreementFinset x S).card : ℝ) *
              ((m - s + 1 : ℕ) : ℝ)) := by ring
    have hceil_le : ⌈M⌉₊ ≤ r * agreePts.card := Nat.ceil_le.mpr hM_le_prod
    omega
  set E : F[X] := X ^ N - C γ
  have hE_irr : Irreducible E := irreducible_X_pow_sub_C_of_generator hγ0 hord
  have : Fact (Irreducible E) := ⟨hE_irr⟩
  let K := AdjoinRoot E
  let Qpoly : MvPolynomial (Fin s) F[X] :=
    MvPolynomial.aeval (fun v : Option (Fin s) => match v with
      | none => MvPolynomial.C (X : F[X])
      | some j => MvPolynomial.X j) Q
  have hQpoly_coeff : ∀ (e : Fin s →₀ ℕ) (a : ℕ),
      (Qpoly.coeff e).coeff a =
        Q.coeff (exponentOfTuple fun | none => a | some j => e j) := by
    intro e a
    dsimp only [Qpoly]
    conv_lhs =>
      rw [MvPolynomial.as_sum Q, map_sum, MvPolynomial.coeff_sum, ← Polynomial.lcoeff_apply,
        map_sum (Polynomial.lcoeff F a)]
    simp only [Polynomial.lcoeff_apply]
    have hterm : ∀ m : Option (Fin s) →₀ ℕ,
        ((MvPolynomial.aeval
          (fun v : Option (Fin s) => match v with
            | none => MvPolynomial.C (X : F[X])
            | some j => MvPolynomial.X j)
          (MvPolynomial.monomial m (Q.coeff m))).coeff e).coeff a =
          if m = (exponentOfTuple fun | none => a | some j => e j) then Q.coeff m
          else 0 := by
      intro m
      rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => by simp),
        Fintype.prod_option]
      dsimp only
      have hC : algebraMap F (MvPolynomial (Fin s) F[X]) (Q.coeff m) =
          MvPolynomial.C (Polynomial.C (Q.coeff m)) := rfl
      rw [hC, ← map_pow, ← mul_assoc, ← map_mul, Polynomial.C_mul_X_pow_eq_monomial]
      have hprod : ∏ j : Fin s, (MvPolynomial.X j : MvPolynomial (Fin s) F[X]) ^ m (some j) =
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun j => m (some j)) 1 := by
        rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => by simp)]
        rfl
      rw [hprod, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
      split_ifs with h1 heq1 heq2
      · have hnone : m none = a := by simpa using DFunLike.congr_fun heq1 none
        simp [Polynomial.coeff_monomial, hnone]
      · have hnone : m none ≠ a := fun hna => heq1 <| by
          ext v; cases v with
          | none => exact hna
          | some j => exact DFunLike.congr_fun h1 j
        simp [Polynomial.coeff_monomial, hnone]
      · exfalso; apply h1; ext j; simpa using DFunLike.congr_fun heq2 (some j)
      · simp
    simp_rw [hterm]
    by_cases hmem : (exponentOfTuple fun | none => a | some j => e j) ∈ Q.support
    · rw [Finset.sum_eq_single _ (fun m _ hm => by simp [hm]) (fun h => absurd hmem h)]
      simp
    · rw [Finset.sum_eq_zero (fun m hm => by
          have hne : m ≠ (exponentOfTuple fun | none => a | some j => e j) :=
            fun heq => hmem (heq ▸ hm)
          simp [hne]),
        MvPolynomial.notMem_support_iff.mp hmem]
  have hQpoly_ne : Qpoly ≠ 0 := by
    obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hQ_ne
    intro h0
    have h1 := hQpoly_coeff (Finsupp.equivFunOnFinite.symm fun j => m (some j)) (m none)
    rw [h0] at h1
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at h1
    have hmeq : (exponentOfTuple fun v : Option (Fin s) =>
        match v with
        | none => m none
        | some j => (Finsupp.equivFunOnFinite.symm fun j => m (some j)) j) = m := by
      ext v; cases v <;> rfl
    rw [hmeq] at h1
    exact (MvPolynomial.mem_support_iff.mp hm) h1.symm
  have hQpoly_deg : ∀ e ∈ Qpoly.support, ∀ j : Fin s, e j < q := by
    intro e he j
    have hc_ne : Qpoly.coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
    obtain ⟨a, ha⟩ : ∃ a, (Qpoly.coeff e).coeff a ≠ 0 :=
      ⟨(Qpoly.coeff e).natDegree, Polynomial.leadingCoeff_ne_zero.mpr hc_ne⟩
    rw [hQpoly_coeff] at ha
    have hw := hQ_deg _ (MvPolynomial.mem_support_iff.mpr ha)
    have hkj : k * e j ≤ D := by
      have h1 : e j ≤ ∑ i : Fin s, e i :=
        Finset.single_le_sum (f := fun i => e i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      have h2 : k * e j ≤ wdeg k (exponentOfTuple fun | none => a | some i => e i) := by
        simp only [wdeg, exponentOfTuple_apply]
        exact le_trans (Nat.mul_le_mul_left k h1) (Nat.le_add_left _ _)
      exact h2.trans hw
    exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt hkj hD_lt_kq)
  have hQpoly_eval : ∀ f : F[X],
      MvPolynomial.eval₂ (RingHom.id F[X])
        (fun j : Fin s => f.comp (C (γ ^ (j : ℕ)) * X)) Qpoly =
        MvPolynomial.aeval
          (fun | none => (X : F[X]) | some j => f.comp (C (γ ^ (j : ℕ)) * X)) Q := by
    intro f
    let ψ : MvPolynomial (Fin s) F[X] →ₐ[F] F[X] :=
      { toRingHom := MvPolynomial.eval₂Hom (RingHom.id F[X])
          (fun j : Fin s => f.comp (C (γ ^ (j : ℕ)) * X))
        commutes' := fun c => by simp }
    let lhs : MvPolynomial (Option (Fin s)) F →ₐ[F] F[X] :=
      ψ.comp (MvPolynomial.aeval fun v : Option (Fin s) =>
        match v with | none => MvPolynomial.C (X : F[X]) | some j => MvPolynomial.X j)
    change lhs Q = _
    congr 1
    apply MvPolynomial.algHom_ext
    intro v
    cases v <;> simp [lhs, ψ]
  obtain ⟨t, Q₁, hQ_fac, hQ₁_supp, eStar, heStar, hndvd⟩ :=
    exists_not_dvd_factor_mvPoly hE_irr.prime hQpoly_ne
  let Qbar : MvPolynomial (Fin s) K := MvPolynomial.map (AdjoinRoot.mk E) Q₁
  let P : K[X] := MvPolynomial.aeval (fun j : Fin s => (X : K[X]) ^ (q ^ (j : ℕ))) Qbar
  have hQbar_supp : ∀ e ∈ Qbar.support, ∀ j : Fin s, e j < q := by
    intro e he j
    have he1 : e ∈ Q₁.support := by
      rw [MvPolynomial.mem_support_iff] at he ⊢
      rw [MvPolynomial.coeff_map] at he
      intro h0
      rw [h0, map_zero] at he
      exact he rfl
    exact hQpoly_deg e (hQ₁_supp he1) j
  have hP_coeff : ∀ e ∈ Qbar.support,
      P.coeff (∑ j : Fin s, e j * q ^ (j : ℕ)) = Qbar.coeff e := by
    intro e he
    dsimp only [P]
    let φP : MvPolynomial (Fin s) K →ₐ[K] K[X] :=
      MvPolynomial.aeval (fun j : Fin s => (X : K[X]) ^ (q ^ (j : ℕ)))
    change (φP Qbar).coeff (∑ j : Fin s, e j * q ^ (j : ℕ)) = Qbar.coeff e
    conv_lhs =>
      rw [MvPolynomial.as_sum Qbar, map_sum φP, ← Polynomial.lcoeff_apply,
        map_sum (Polynomial.lcoeff K _)]
    simp only [Polynomial.lcoeff_apply, φP]
    have hterm : ∀ m ∈ Qbar.support,
        (MvPolynomial.aeval (fun j : Fin s => (X : K[X]) ^ (q ^ (j : ℕ)))
          (MvPolynomial.monomial m (Qbar.coeff m))).coeff
            (∑ j : Fin s, e j * q ^ (j : ℕ)) =
          if m = e then Qbar.coeff m else 0 := by
      intro m hm
      rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => by simp)]
      simp_rw [← pow_mul, Finset.prod_pow_eq_pow_sum, Polynomial.algebraMap_eq]
      rw [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial]
      by_cases hme : m = e
      · subst hme
        have hcomm : (∑ i : Fin s, q ^ (i : ℕ) * m i) = ∑ j : Fin s, m j * q ^ (j : ℕ) :=
          Finset.sum_congr rfl fun _ _ => mul_comm _ _
        simp [hcomm]
      · have hne : (∑ j : Fin s, q ^ (j : ℕ) * m j) ≠ (∑ j : Fin s, e j * q ^ (j : ℕ)) := by
          intro heq
          apply hme
          refine base_q_encode_inj (by omega) m e (hQbar_supp m hm) (hQbar_supp e he) ?_
          simpa [mul_comm] using heq
        simp [hne, hme]
    rw [Finset.sum_congr rfl hterm, Finset.sum_eq_single e (fun m _ hm => by simp [hm])
      (fun h => absurd he h)]
    simp
  have heStar_bar : eStar ∈ Qbar.support := by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
    intro h0
    exact hndvd ((AdjoinRoot.mk_eq_zero).mp h0)
  have hP_ne : P ≠ 0 := by
    intro h0
    have h1 := hP_coeff eStar heStar_bar
    rw [h0, Polynomial.coeff_zero] at h1
    exact (MvPolynomial.mem_support_iff.mp heStar_bar) h1.symm
  have hP_deg : P.natDegree < q ^ s := by
    have hdeg_le : P.degree < (q ^ s : ℕ) := by
      dsimp only [P]
      rw [MvPolynomial.as_sum Qbar, map_sum]
      refine (Polynomial.degree_sum_le _ _).trans_lt ?_
      rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
      intro e he
      rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => by simp)]
      simp_rw [← pow_mul, Finset.prod_pow_eq_pow_sum, Polynomial.algebraMap_eq]
      rw [Polynomial.C_mul_X_pow_eq_monomial]
      calc (Polynomial.monomial (∑ j : Fin s, q ^ (j : ℕ) * e j) (Qbar.coeff e)).degree
          ≤ (∑ j : Fin s, q ^ (j : ℕ) * e j : ℕ) := Polynomial.degree_monomial_le _ _
        _ < (q ^ s : ℕ) := by
            rw [Nat.cast_lt]
            simpa [mul_comm] using base_q_encode_lt e (hQbar_supp e he)
    exact (Polynomial.natDegree_lt_iff_degree_lt hP_ne).mpr hdeg_le
  -- Every agreeing codeword maps injectively to a root of `P` in `K`.
  have hroot_of_agree :
      ∀ x ∈ InformationTheory.frsCode γ m n (k + 1),
        ζ * (n : ℝ) ≤ ((InformationTheory.agreementFinset x S).card : ℝ) →
        ∃ f : F[X], f.natDegree < N ∧ InformationTheory.frsEncode γ m n f = x ∧
          P.eval (AdjoinRoot.mk E f) = 0 := by
    intro x hx hagree
    obtain ⟨f, hfN, hfx, hQ0⟩ := hpoly_vanish x hx hagree
    refine ⟨f, hfN, hfx, ?_⟩
    rw [← hQpoly_eval f, hQ_fac, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C] at hQ0
    have hQ₁_zero :
        MvPolynomial.eval₂ (RingHom.id F[X]) (fun j : Fin s => f.comp (C (γ ^ (j : ℕ)) * X)) Q₁ =
          0 := (mul_eq_zero.mp hQ0).resolve_left (pow_ne_zero t hE_irr.ne_zero)
    have hmk0 := congrArg (AdjoinRoot.mk E) hQ₁_zero
    rw [map_zero, MvPolynomial.hom_eval₂] at hmk0
    have hP_eval : P.eval (AdjoinRoot.mk E f) =
        MvPolynomial.eval₂ (AdjoinRoot.mk E)
          (fun j : Fin s => AdjoinRoot.mk E (f.comp (C (γ ^ (j : ℕ)) * X))) Q₁ := by
      let lhs : MvPolynomial (Fin s) F[X] →+* K :=
        (Polynomial.evalRingHom (AdjoinRoot.mk E f)).comp
          ((MvPolynomial.aeval (fun j : Fin s => (X : K[X]) ^ (q ^ (j : ℕ)))).toRingHom.comp
            (MvPolynomial.map (AdjoinRoot.mk E)))
      let rhs : MvPolynomial (Fin s) F[X] →+* K :=
        MvPolynomial.eval₂Hom (AdjoinRoot.mk E)
          (fun j : Fin s => AdjoinRoot.mk E (f.comp (C (γ ^ (j : ℕ)) * X)))
      change lhs Q₁ = rhs Q₁; congr 1
      apply MvPolynomial.ringHom_ext
      · intro g; simp [lhs, rhs]; rfl
      · intro j
        simp only [lhs, rhs, RingHom.comp_apply, MvPolynomial.map_X, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, MvPolynomial.aeval_X, Polynomial.coe_evalRingHom, Polynomial.eval_pow,
          Polynomial.eval_X, MvPolynomial.eval₂Hom_X']
        exact (adjoinRoot_frobenius_shift (E := E) rfl f (j : ℕ)).symm
    rw [hP_eval]; simpa using hmk0
  let goodSet : Finset (Fin n → Fin m → F) :=
    Finset.univ.filter fun x =>
      x ∈ InformationTheory.frsCode γ m n (k + 1) ∧
        ζ * (n : ℝ) ≤ ((InformationTheory.agreementFinset x S).card : ℝ)
  have hncard :
      {x ∈ (InformationTheory.frsCode γ m n (k + 1) : Set (Fin n → Fin m → F)) |
          ζ * (n : ℝ) ≤ ((InformationTheory.agreementFinset x S).card : ℝ)}.ncard =
        goodSet.card := by
    rw [← Set.ncard_coe_finset goodSet]; congr 1; ext x; simp [goodSet]
  rw [hncard]
  have hcard_le : goodSet.card ≤ P.roots.toFinset.card := by
    choose f_of hf_of using fun (x : goodSet) =>
      hroot_of_agree x.1 (Finset.mem_filter.mp x.2).2.1 (Finset.mem_filter.mp x.2).2.2
    let mapRoot : goodSet → K := fun x => AdjoinRoot.mk E (f_of x)
    have hmaps : ∀ x : goodSet, mapRoot x ∈ P.roots.toFinset := fun x =>
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_ne).mpr (hf_of x).2.2)
    have hinj : Function.Injective mapRoot := by
      intro x₁ x₂ h
      have hdvd : E ∣ f_of x₁ - f_of x₂ := by
        rw [← AdjoinRoot.mk_eq_zero, map_sub]; exact sub_eq_zero.mpr h
      have hsub_eq : f_of x₁ - f_of x₂ = 0 := by
        by_contra hne
        have hle := Polynomial.natDegree_le_of_dvd hdvd hne
        have hlt : (f_of x₁ - f_of x₂).natDegree < N :=
          (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt (hf_of x₁).1 (hf_of x₂).1)
        have hEdeg : E.natDegree = N := natDegree_X_pow_sub_C γ; omega
      apply Subtype.ext
      rw [← (hf_of x₁).2.1, ← (hf_of x₂).2.1, sub_eq_zero.mp hsub_eq]
    simpa using Fintype.card_le_of_injective
      (fun x : goodSet => (⟨mapRoot x, hmaps x⟩ : P.roots.toFinset))
      (fun _ _ h => hinj (congrArg Subtype.val h))
  exact (hcard_le.trans (Multiset.toFinset_card_le P.roots)).trans
    ((Polynomial.card_roots' P).trans hP_deg.le)

end FRSListRecovery

end Papers.arxiv_2411_03296
