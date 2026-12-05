module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan-Vanja Boroja, Damjana Kokol Bukovšek,
   Nik Stopar, "When does an infinite ring have a finite compressed commuting graph?",
   arXiv:2411.07358v1, https://arxiv.org/abs/2411.07358v1, DOI:
   https://doi.org/10.1142/s0219498826501483. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07358.Nonunital
public import Papers.arxiv_2411_07358.SemidirectFinite

import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Classification of Infinite Unital Rings with Finite Unital Compressed Commuting Graph

This module proves the classification of infinite unital rings with finite unital compressed
commuting graphs and finite lattices of unital subrings under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `intAddNonUnitalSubring`, `compressedCommutingGraphIsoIntAddSubring`: the unital subring
  $\mathbb{Z} + I \le R$ for a nonunital subring $I \le R$ and the looped graph isomorphism
  $\Lambda(I) \simeq \Lambda^1(\mathbb{Z} + I)$ when $\mathbb{Z} \cap I = 0$.
* `prop_inf_ring_1_classification`: every infinite unital ring $R$ satisfies either
  $|V(\Lambda^1(R))| = |R|$ or $R \simeq \mathbb{Z}[1/m] \ltimes I$ for some $m \ge 1$ and finite
  two-sided $\mathbb{Z}[1/m]$-ring $I$.
* `thm_inf_ring_3_classification`, `finite_unitalCompressedCommutingVertex_iff`: complete
  dichotomy and necessary-and-sufficient characterization of infinite unital rings with finite
  unital compressed commuting graph.
* `infinite_range_nonUnitalSubring_closure`, `finite_range_subring_closure_iff`,
  `finite_subring_of_unitalSemidirect`,
  `natCard_subring_le_two_pow_unitalCompressedCommutingGraph`, `finite_subring_iff`:
  characterizations of infinite rings with finitely many singly generated subrings and finitely
  many unital subrings.

## Source correspondence

* `part2_arXiv.tex`, Section 5 (`\label{sec:unital}`):
  - `\label{thm:inf_ring_1}` (and proof isomorphism $\Lambda^1(\mathbb{Z} + I) \cong \Lambda(I)$):
    `compressedCommutingGraphIsoIntAddSubring`, `prop_inf_ring_1_classification`.
  - `\label{thm:inf_ring_3}`: `thm_inf_ring_3_classification`,
    `finite_unitalCompressedCommutingVertex_iff`.
  - Three Corollaries (and abstract classification of infinite unital rings with finitely many
    unital subrings): `infinite_range_nonUnitalSubring_closure`,
    `finite_range_subring_closure_iff`, `finite_subring_of_unitalSemidirect`,
    `natCard_subring_le_two_pow_unitalCompressedCommutingGraph`, `finite_subring_iff`.
-/

public section

namespace Papers.arxiv_2411_07358

universe u v

open scoped Cardinal Polynomial

/-! ### Rational Homomorphism and Image $\mathbb{Z}[1/m]$ -/

section RationalQuotient

private lemma linear_relation_of_linear_ann {R : Type u} [Ring R] [CharZero R]
    (hlin : ∀ r : R, ∃ L : ℤ[X], L ≠ 0 ∧ L.natDegree ≤ 1 ∧ Polynomial.aeval r L = 0)
    (r : R) :
    ∃ (b a : ℤ), b ≠ 0 ∧ (b : R) * r = (a : R) := by
  obtain ⟨L, hL0, hLdeg, hLr⟩ := hlin r
  have hL_eq : L = Polynomial.C (L.coeff 1) * Polynomial.X + Polynomial.C (L.coeff 0) :=
    Polynomial.eq_X_add_C_of_natDegree_le_one hLdeg
  rw [hL_eq, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X,
    eq_intCast, eq_intCast] at hLr
  have hb0 : L.coeff 1 ≠ 0 := by
    intro hc1
    rw [hc1, Int.cast_zero, zero_mul, zero_add] at hLr
    have hc0 : L.coeff 0 = 0 := Int.cast_injective (hLr.trans (Int.cast_zero).symm)
    rw [hL_eq, hc1, hc0] at hL0
    simp at hL0
  refine ⟨L.coeff 1, -L.coeff 0, hb0, ?_⟩
  rw [Int.cast_neg]
  exact eq_neg_of_add_eq_zero_left hLr

private lemma rat_div_eq_of_intCast_mul_eq {R : Type u} [Ring R] [CharZero R] {r : R}
    {b₁ a₁ b₂ a₂ : ℤ} (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    (h₁ : (b₁ : R) * r = (a₁ : R)) (h₂ : (b₂ : R) * r = (a₂ : R)) :
    (a₁ : ℚ) / (b₁ : ℚ) = (a₂ : ℚ) / (b₂ : ℚ) := by
  have hint : ((b₂ * a₁ : ℤ) : R) = ((b₁ * a₂ : ℤ) : R) := by
    calc ((b₂ * a₁ : ℤ) : R) = (b₂ : R) * ((b₁ : R) * r) := by rw [Int.cast_mul, h₁]
      _ = ((b₂ : R) * (b₁ : R)) * r := (mul_assoc _ _ _).symm
      _ = ((b₁ : R) * (b₂ : R)) * r := by rw [Int.cast_comm]
      _ = (b₁ : R) * ((b₂ : R) * r) := mul_assoc _ _ _
      _ = ((b₁ * a₂ : ℤ) : R) := by rw [h₂, Int.cast_mul]
  have hzeq : b₂ * a₁ = b₁ * a₂ := Int.cast_injective hint
  have hb₁q : (b₁ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb₁
  have hb₂q : (b₂ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb₂
  rw [div_eq_div_iff hb₁q hb₂q]
  have hqeq : ((a₁ * b₂ : ℤ) : ℚ) = ((a₂ * b₁ : ℤ) : ℚ) := by
    congr 1
    linarith
  push_cast at hqeq
  exact hqeq

private noncomputable def ringHomToRatOfLinearAnn {R : Type u} [Ring R] [CharZero R]
    (hlin : ∀ r : R, ∃ L : ℤ[X], L ≠ 0 ∧ L.natDegree ≤ 1 ∧ Polynomial.aeval r L = 0) :
    R →+* ℚ :=
  let hex := linear_relation_of_linear_ann hlin
  let b : R → ℤ := fun r ↦ (hex r).choose
  let a : R → ℤ := fun r ↦ (hex r).choose_spec.choose
  have hb0 : ∀ r : R, b r ≠ 0 := fun r ↦ (hex r).choose_spec.choose_spec.1
  have hrel : ∀ r : R, (b r : R) * r = (a r : R) := fun r ↦ (hex r).choose_spec.choose_spec.2
  have heval : ∀ (r : R) {d c : ℤ}, d ≠ 0 → (d : R) * r = (c : R) →
      (a r : ℚ) / (b r : ℚ) = (c : ℚ) / (d : ℚ) := fun r _ _ hd hrd ↦
    rat_div_eq_of_intCast_mul_eq (hb0 r) hd (hrel r) hrd
  { toFun := fun r ↦ (a r : ℚ) / (b r : ℚ)
    map_one' := by
      rw [heval 1 (d := 1) (c := 1) one_ne_zero (by simp)]
      simp
    map_mul' := fun r s ↦ by
      have hmul : ((b r * b s : ℤ) : R) * (r * s) = ((a r * a s : ℤ) : R) := by
        calc ((b r * b s : ℤ) : R) * (r * s)
            = ((b r : R) * (b s : R)) * (r * s) := by rw [Int.cast_mul]
          _ = (b r : R) * (((b s : R) * r) * s) := by simp only [mul_assoc]
          _ = (b r : R) * ((r * (b s : R)) * s) := by rw [Int.cast_comm (b s) r]
          _ = ((b r : R) * r) * ((b s : R) * s) := by simp only [mul_assoc]
          _ = ((a r * a s : ℤ) : R) := by rw [hrel r, hrel s, Int.cast_mul]
      rw [heval (r * s) (mul_ne_zero (hb0 r) (hb0 s)) hmul]
      push_cast
      exact (div_mul_div_comm _ _ _ _).symm
    map_zero' := by
      rw [heval 0 (d := 1) (c := 0) one_ne_zero (by simp)]
      simp
    map_add' := fun r s ↦ by
      have hadd : ((b r * b s : ℤ) : R) * (r + s) = ((b s * a r + b r * a s : ℤ) : R) := by
        calc ((b r * b s : ℤ) : R) * (r + s)
            = ((b r : R) * (b s : R)) * r + ((b r : R) * (b s : R)) * s := by
                rw [Int.cast_mul, mul_add]
          _ = ((b s : R) * (b r : R)) * r + ((b r : R) * (b s : R)) * s := by
                rw [← Int.cast_mul, mul_comm (b r) (b s), Int.cast_mul]
          _ = (b s : R) * ((b r : R) * r) + (b r : R) * ((b s : R) * s) := by
                simp only [mul_assoc]
          _ = ((b s * a r + b r * a s : ℤ) : R) := by
                rw [hrel r, hrel s]
                push_cast
                rfl
      rw [heval (r + s) (mul_ne_zero (hb0 r) (hb0 s)) hadd]
      have hbr : (b r : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (hb0 r)
      have hbs : (b s : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (hb0 s)
      push_cast
      field_simp }

private noncomputable def localizationAwayToRat {m : ℕ} (hm : 1 ≤ m) :
    Localization.Away (m : ℤ) →+* ℚ :=
  IsLocalization.Away.lift (m : ℤ)
    (IsUnit.mk0 (algebraMap ℤ ℚ (m : ℤ)) (by simpa using Nat.ne_of_gt hm))

private lemma localizationAwayToRat_injective {m : ℕ} (hm : 1 ≤ m) :
    Function.Injective (localizationAwayToRat hm) := by
  let Z := Localization.Away (m : ℤ)
  let φ := localizationAwayToRat hm
  rw [RingHom.injective_iff_ker_eq_bot, eq_bot_iff]
  intro z hz
  rw [Ideal.mem_bot]
  obtain ⟨k, a, hk⟩ := IsLocalization.Away.surj (S := Z) (m : ℤ) z
  have hφz : φ z = 0 := hz
  have ha0 : (a : ℚ) = 0 := by
    have h1 := congrArg φ hk
    rw [map_mul, map_pow, hφz, zero_mul, eq_intCast, map_intCast] at h1
    exact h1.symm
  have ha_int : a = 0 := Int.cast_eq_zero.mp ha0
  rw [ha_int, map_zero, mul_comm] at hk
  have hm_unit : IsUnit (algebraMap ℤ Z (m : ℤ) ^ k) :=
    (IsLocalization.Away.algebraMap_isUnit (S := Z) (m : ℤ)).pow k
  exact hm_unit.mul_right_eq_zero.mp hk

private lemma localizationAwayToRat_invSelf {m : ℕ} (hm : 1 ≤ m) :
    localizationAwayToRat hm
        (IsLocalization.Away.invSelf (S := Localization.Away (m : ℤ)) (m : ℤ)) =
      (1 : ℚ) / (m : ℚ) := by
  have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  apply mul_left_cancel₀ hm_ne
  have h1 := congrArg (localizationAwayToRat hm)
    (IsLocalization.Away.mul_invSelf (S := Localization.Away (m : ℤ)) (m : ℤ))
  rw [map_mul, map_one, eq_intCast, map_intCast, Int.cast_natCast] at h1
  rw [h1, mul_one_div_cancel hm_ne]

private lemma exists_pos_range_subring_eq_localizationAway_rat (S : Subring ℚ)
    (hfin : Finite (UnitalCompressedCommutingVertex S)) :
    ∃ (m : ℕ) (hm : 1 ≤ m), (S : Set ℚ) = Set.range (localizationAwayToRat hm) := by
  let _ : Fintype (UnitalCompressedCommutingVertex S) := Fintype.ofFinite _
  let rep : UnitalCompressedCommutingVertex S → S :=
    fun v ↦ Quotient.out (v : Quotient (unitalGenSetoid S))
  let denom : UnitalCompressedCommutingVertex S → ℕ := fun v ↦ (rep v : ℚ).den
  let m : ℕ := Finset.univ.lcm denom
  have hm : 1 ≤ m := by
    refine Nat.one_le_iff_ne_zero.mpr ?_
    rw [ne_eq]
    dsimp only [m]
    rw [Finset.lcm_eq_zero_iff]
    rintro ⟨v, _, hv0⟩
    exact (rep v : ℚ).den_nz hv0
  let φ := localizationAwayToRat hm
  refine ⟨m, hm, Set.Subset.antisymm ?_ ?_⟩
  · intro x hx
    let v : UnitalCompressedCommutingVertex S := UnitalCompressedCommutingVertex.mk ⟨x, hx⟩
    have hv_eq : Subring.closure ({(⟨x, hx⟩ : S)} : Set S) =
        Subring.closure ({rep v} : Set S) := by
      rw [← UnitalCompressedCommutingVertex.mk_eq_iff]
      exact (Quotient.out_eq (v : Quotient (unitalGenSetoid S))).symm
    have hx_mem : (⟨x, hx⟩ : S) ∈ Subring.closure ({rep v} : Set S) := by
      rw [← hv_eq]
      exact Subring.subset_closure rfl
    obtain ⟨P, hP⟩ := (mem_subring_closure_singleton_iff_aeval (rep v) ⟨x, hx⟩).mp hx_mem
    let q : ℚ := rep v
    have hd_dvd_m : q.den ∣ m := Finset.dvd_lcm (Finset.mem_univ v)
    have hd_unit : IsUnit (algebraMap ℤ (Localization.Away (m : ℤ)) (q.den : ℤ)) :=
      isUnit_of_dvd_unit (map_dvd (algebraMap ℤ _) (Int.ofNat_dvd.mpr hd_dvd_m))
        (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (m : ℤ)) (m : ℤ))
    have hq_range : q ∈ φ.range := by
      set uInv : Localization.Away (m : ℤ) := hd_unit.unit⁻¹.val
      refine ⟨algebraMap ℤ (Localization.Away (m : ℤ)) q.num * uInv, ?_⟩
      have hdq : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      apply mul_left_cancel₀ hdq
      calc (q.den : ℚ) * φ (algebraMap ℤ (Localization.Away (m : ℤ)) q.num * uInv)
          = φ (algebraMap ℤ (Localization.Away (m : ℤ)) q.num *
              (algebraMap ℤ (Localization.Away (m : ℤ)) (q.den : ℤ) * uInv)) := by
            rw [map_mul, map_mul, eq_intCast, eq_intCast, map_intCast φ, map_mul φ,
              map_intCast φ, Int.cast_natCast]
            ring
        _ = (q.num : ℚ) := by
            have hinv : algebraMap ℤ (Localization.Away (m : ℤ)) (q.den : ℤ) *
                uInv = 1 := IsUnit.mul_val_inv hd_unit
            rw [hinv, mul_one, eq_intCast, map_intCast]
        _ = (q.den : ℚ) * q := by rw [mul_comm, Rat.mul_den_eq_num]
    have hx_eval : Polynomial.aeval q P = x := by
      have hsub : S.subtype (Polynomial.aeval (rep v) P) = x := congrArg Subtype.val hP
      have hcomp : S.subtype.comp (algebraMap ℤ S) = algebraMap ℤ ℚ :=
        RingHom.ext fun z ↦ map_intCast S.subtype z
      rw [Polynomial.aeval_def] at hsub ⊢
      rw [Polynomial.hom_eval₂, hcomp] at hsub
      exact hsub
    suffices Polynomial.aeval q P ∈ φ.range by rwa [hx_eval] at this
    clear hP hx_eval
    induction P using Polynomial.induction_on' with
    | add P₁ P₂ ih₁ ih₂ =>
      rw [Polynomial.aeval_def, Polynomial.eval₂_add, ← Polynomial.aeval_def,
        ← Polynomial.aeval_def]
      exact φ.range.add_mem ih₁ ih₂
    | monomial k c =>
      rw [Polynomial.aeval_monomial]
      exact φ.range.mul_mem (intCast_mem φ.range c) (φ.range.pow_mem hq_range k)
  · have hinv_mem : (1 : ℚ) / (m : ℚ) ∈ S := by
      have hterm : ∀ v ∈ Finset.univ, (1 : ℚ) / (denom v : ℚ) ∈ S := by
        intro v _
        let q : ℚ := rep v
        have hbez := Nat.gcd_eq_gcd_ab q.num.natAbs q.den
        rw [q.reduced, Nat.cast_one] at hbez
        have hex_lin : ∃ c₁ c₂ : ℤ, c₁ * q.num + c₂ * (q.den : ℤ) = 1 := by
          rcases Int.natAbs_eq q.num with hp | hn
          · refine ⟨Nat.gcdA q.num.natAbs q.den, Nat.gcdB q.num.natAbs q.den, ?_⟩
            calc Nat.gcdA q.num.natAbs q.den * q.num +
                    Nat.gcdB q.num.natAbs q.den * (q.den : ℤ)
                = Nat.gcdA q.num.natAbs q.den * (q.num.natAbs : ℤ) +
                    Nat.gcdB q.num.natAbs q.den * (q.den : ℤ) := by
                  conv_lhs => rw [hp]
                  simp only [Int.natAbs_natCast]
              _ = (q.num.natAbs : ℤ) * Nat.gcdA q.num.natAbs q.den +
                    (q.den : ℤ) * Nat.gcdB q.num.natAbs q.den := by ring
              _ = 1 := hbez.symm
          · refine ⟨-Nat.gcdA q.num.natAbs q.den, Nat.gcdB q.num.natAbs q.den, ?_⟩
            calc (-Nat.gcdA q.num.natAbs q.den) * q.num +
                    Nat.gcdB q.num.natAbs q.den * (q.den : ℤ)
                = (-Nat.gcdA q.num.natAbs q.den) * (-(q.num.natAbs : ℤ)) +
                    Nat.gcdB q.num.natAbs q.den * (q.den : ℤ) := by
                  conv_lhs => rw [hn]
                  simp only [Int.natAbs_neg, Int.natAbs_natCast]
              _ = (q.num.natAbs : ℤ) * Nat.gcdA q.num.natAbs q.den +
                    (q.den : ℤ) * Nat.gcdB q.num.natAbs q.den := by ring
              _ = 1 := hbez.symm
        obtain ⟨c₁, c₂, hlin1⟩ := hex_lin
        have hdq : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
        have hq_eq : (1 : ℚ) / (q.den : ℚ) = (c₁ : ℚ) * q + (c₂ : ℚ) := by
          apply mul_left_cancel₀ hdq
          calc (q.den : ℚ) * ((1 : ℚ) / (q.den : ℚ)) = 1 := mul_one_div_cancel hdq
            _ = ((c₁ * q.num + c₂ * (q.den : ℤ) : ℤ) : ℚ) := by rw [hlin1, Int.cast_one]
            _ = (c₁ : ℚ) * ((q.den : ℚ) * q) + (c₂ : ℚ) * (q.den : ℚ) := by
                push_cast; rw [mul_comm (q.den : ℚ) q, Rat.mul_den_eq_num]
            _ = (q.den : ℚ) * ((c₁ : ℚ) * q + (c₂ : ℚ)) := by ring
        change (1 : ℚ) / (q.den : ℚ) ∈ S
        rw [hq_eq]
        exact S.add_mem (S.mul_mem (intCast_mem S c₁) (rep v).2) (intCast_mem S c₂)
      have hprod_mem : (∏ v ∈ Finset.univ, ((1 : ℚ) / (denom v : ℚ))) ∈ S :=
        S.prod_mem hterm
      have hprod_eq : (∏ v ∈ Finset.univ, ((1 : ℚ) / (denom v : ℚ))) =
          (1 : ℚ) / ((∏ v ∈ Finset.univ, denom v : ℕ) : ℚ) := by
        rw [one_div, Nat.cast_prod, ← Finset.prod_inv_distrib]
        simp only [one_div]
      rw [hprod_eq] at hprod_mem
      obtain ⟨C, hC⟩ := Finset.lcm_dvd_prod Finset.univ denom
      have hprod_ne : ((∏ v ∈ Finset.univ, denom v : ℕ) : ℚ) ≠ 0 := by
        rw [Nat.cast_ne_zero]
        exact Finset.prod_ne_zero_iff.mpr fun v _ ↦ (rep v : ℚ).den_nz
      have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
      have hdiv_eq : (1 : ℚ) / (m : ℚ) =
          (C : ℚ) * ((1 : ℚ) / ((∏ v ∈ Finset.univ, denom v : ℕ) : ℚ)) := by
        apply mul_left_cancel₀ hm_ne
        calc (m : ℚ) * ((1 : ℚ) / (m : ℚ)) = 1 := mul_one_div_cancel hm_ne
          _ = ((∏ v ∈ Finset.univ, denom v : ℕ) : ℚ) *
                ((1 : ℚ) / ((∏ v ∈ Finset.univ, denom v : ℕ) : ℚ)) :=
              (mul_one_div_cancel hprod_ne).symm
          _ = (m : ℚ) * ((C : ℚ) * ((1 : ℚ) / ((∏ v ∈ Finset.univ, denom v : ℕ) : ℚ))) := by
              rw [hC, Nat.cast_mul, mul_assoc]
      rw [hdiv_eq]
      exact S.mul_mem (natCast_mem S C) hprod_mem
    rintro _ ⟨z, rfl⟩
    obtain ⟨k, a, hk⟩ := IsLocalization.Away.surj (S := Localization.Away (m : ℤ)) (m : ℤ) z
    have hφz : φ z = (a : ℚ) * ((1 : ℚ) / (m : ℚ)) ^ k := by
      have hm_ne : (m : ℚ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm))
      apply mul_right_cancel₀ hm_ne
      have h1 := congrArg φ hk
      rw [map_mul, map_pow, eq_intCast, eq_intCast, map_intCast, map_intCast,
        Int.cast_natCast] at h1
      rw [h1, mul_assoc, ← mul_pow, one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)),
        one_pow, mul_one]
    rw [hφz]
    exact S.mul_mem (intCast_mem S a) (S.pow_mem hinv_mem k)

private lemma exists_surj_localizationAway_of_linearAnn {R : Type u} [Ring R] [CharZero R]
    (hfinV : Finite (UnitalCompressedCommutingVertex R))
    (hlin : ∀ r : R, ∃ L : ℤ[X], L ≠ 0 ∧ L.natDegree ≤ 1 ∧ Polynomial.aeval r L = 0) :
    ∃ (m : ℕ) (_ : 1 ≤ m) (g' : R →+* Localization.Away (m : ℤ)),
      Function.Surjective g' := by
  let g : R →+* ℚ := ringHomToRatOfLinearAnn hlin
  have hsurj_map : Function.Surjective (unitalCompressedCommutingGraphMap g.rangeRestrict) := by
    intro v
    refine v.inductionOn fun x ↦ ?_
    obtain ⟨r, hr⟩ := x.2
    exact ⟨UnitalCompressedCommutingVertex.mk r,
      congrArg UnitalCompressedCommutingVertex.mk (Subtype.ext hr)⟩
  have hfin_range : Finite (UnitalCompressedCommutingVertex g.range) :=
    Finite.of_surjective _ hsurj_map
  obtain ⟨m, hm, hrange_eq⟩ := exists_pos_range_subring_eq_localizationAway_rat g.range hfin_range
  let φ := localizationAwayToRat hm
  have hφ_inj : Function.Injective φ := localizationAwayToRat_injective hm
  have hex_pre : ∀ r : R, ∃ z : Localization.Away (m : ℤ), φ z = g r := by
    intro r
    have hmem : g r ∈ (g.range : Set ℚ) := ⟨r, rfl⟩
    rw [hrange_eq] at hmem
    exact hmem
  let g' : R →+* Localization.Away (m : ℤ) :=
    { toFun := fun r ↦ (hex_pre r).choose
      map_one' := hφ_inj (by rw [(hex_pre 1).choose_spec, map_one, map_one])
      map_mul' := fun r s ↦ hφ_inj (by
        rw [(hex_pre (r * s)).choose_spec, map_mul, map_mul,
          (hex_pre r).choose_spec, (hex_pre s).choose_spec])
      map_zero' := hφ_inj (by rw [(hex_pre 0).choose_spec, map_zero, map_zero])
      map_add' := fun r s ↦ hφ_inj (by
        rw [(hex_pre (r + s)).choose_spec, map_add, map_add,
          (hex_pre r).choose_spec, (hex_pre s).choose_spec]) }
  refine ⟨m, hm, g', fun z ↦ ?_⟩
  have hz_mem : φ z ∈ (g.range : Set ℚ) := by
    rw [hrange_eq]
    exact ⟨z, rfl⟩
  obtain ⟨r, hr⟩ := hz_mem
  refine ⟨r, hφ_inj ?_⟩
  have hg'r : φ (g' r) = g r := (hex_pre r).choose_spec
  rw [hg'r, hr]

end RationalQuotient

/-! ### Kernel Subring $\mathbb{Z} + I$ and Finiteness of $\ker g'$ -/

section KernelSubring

private lemma subring_closure_intCast_add_eq {R : Type u} [Ring R] (k : ℤ) (a : R) :
    Subring.closure ({(k : R) + a} : Set R) = Subring.closure ({a} : Set R) := by
  apply le_antisymm
  · rw [Subring.closure_le, Set.singleton_subset_iff]
    exact add_mem (intCast_mem _ k) (Subring.subset_closure rfl)
  · rw [Subring.closure_le, Set.singleton_subset_iff]
    have hmem : (k : R) + a ∈ Subring.closure ({(k : R) + a} : Set R) :=
      Subring.subset_closure (Set.mem_singleton _)
    have hsub : ((k : R) + a) - (k : R) ∈ Subring.closure ({(k : R) + a} : Set R) :=
      sub_mem hmem (intCast_mem _ k)
    rwa [add_sub_cancel_left] at hsub

private lemma mem_subring_closure_singleton_nonUnital_iff {R : Type u} [Ring R]
    (I : NonUnitalSubring R) (a : I) (z : R) :
    z ∈ Subring.closure ({(a : R)} : Set R) ↔
      ∃ (k : ℤ) (c : I), c ∈ NonUnitalSubring.closure ({a} : Set I) ∧ z = (k : R) + c.1 := by
  constructor
  · intro hz
    let S : Subring R :=
      { carrier := { x : R | ∃ (k : ℤ) (c : I),
          c ∈ NonUnitalSubring.closure ({a} : Set I) ∧ x = (k : R) + c.1 }
        mul_mem' := fun {x y} ⟨k₁, c₁, hc₁, hx⟩ ⟨k₂, c₂, hc₂, hy⟩ ↦ by
          refine ⟨k₁ * k₂, k₁ • c₂ + k₂ • c₁ + c₁ * c₂,
            add_mem (add_mem (zsmul_mem hc₂ k₁) (zsmul_mem hc₁ k₂)) (mul_mem hc₁ hc₂), ?_⟩
          have hcoe : ((k₁ • c₂ + k₂ • c₁ + c₁ * c₂ : I) : R) =
              (k₁ : R) * c₂.1 + (k₂ : R) * c₁.1 + c₁.1 * c₂.1 := by
            change (k₁ • c₂.1 + k₂ • c₁.1) + c₁.1 * c₂.1 = _
            rw [zsmul_eq_mul, zsmul_eq_mul]
          rw [hx, hy, hcoe, Int.cast_mul]
          calc ((k₁ : R) + c₁.1) * ((k₂ : R) + c₂.1)
              = (k₁ : R) * (k₂ : R) +
                  ((k₁ : R) * c₂.1 + (c₁.1 * (k₂ : R) + c₁.1 * c₂.1)) := by
                rw [add_mul, mul_add, mul_add, add_assoc]
            _ = (k₁ : R) * (k₂ : R) +
                  ((k₁ : R) * c₂.1 + (k₂ : R) * c₁.1 + c₁.1 * c₂.1) := by
                rw [(Int.cast_comm k₂ c₁.1).symm, add_assoc]
        one_mem' := ⟨1, 0, zero_mem _, by simp⟩
        add_mem' := fun {x y} ⟨k₁, c₁, hc₁, hx⟩ ⟨k₂, c₂, hc₂, hy⟩ ↦ by
          refine ⟨k₁ + k₂, c₁ + c₂, add_mem hc₁ hc₂, ?_⟩
          rw [hx, hy]
          change ((k₁ : R) + c₁.1) + ((k₂ : R) + c₂.1) = ((k₁ + k₂ : ℤ) : R) + (c₁.1 + c₂.1)
          rw [Int.cast_add]
          abel
        zero_mem' := ⟨0, 0, zero_mem _, by simp⟩
        neg_mem' := fun {x} ⟨k, c, hc, hx⟩ ↦ by
          refine ⟨-k, -c, neg_mem hc, ?_⟩
          rw [hx]
          change -((k : R) + c.1) = ((-k : ℤ) : R) + (-c.1)
          rw [Int.cast_neg]
          abel }
    have hle : Subring.closure ({(a : R)} : Set R) ≤ S :=
      Subring.closure_le.mpr (Set.singleton_subset_iff.mpr
        ⟨0, a, NonUnitalSubring.subset_closure rfl, by simp⟩)
    exact hle hz
  · rintro ⟨k, c, hc, rfl⟩
    have hc_mem : (c : R) ∈ Subring.closure ({(a : R)} : Set R) := by
      induction hc using NonUnitalSubring.closure_induction with
      | mem x hx =>
        rw [Set.mem_singleton_iff] at hx
        subst hx
        exact Subring.subset_closure rfl
      | zero => exact zero_mem _
      | add x y _ _ hx hy => exact add_mem hx hy
      | neg x _ hx => exact neg_mem hx
      | mul x y _ _ hx hy => exact mul_mem hx hy
    exact add_mem (intCast_mem _ k) hc_mem

private lemma nonUnitalClosure_eq_iff_subringClosure_val_eq {R : Type u} [Ring R]
    (I : NonUnitalSubring R) (hZI : ∀ k : ℤ, (k : R) ∈ I → k = 0) (a b : I) :
    NonUnitalSubring.closure ({a} : Set I) = NonUnitalSubring.closure ({b} : Set I) ↔
      Subring.closure ({(a : R)} : Set R) = Subring.closure ({(b : R)} : Set R) := by
  constructor
  · intro h
    ext x
    rw [mem_subring_closure_singleton_nonUnital_iff I a,
      mem_subring_closure_singleton_nonUnital_iff I b, h]
  · intro h
    ext c
    have hc_iff : (c : R) ∈ Subring.closure ({(a : R)} : Set R) ↔
        (c : R) ∈ Subring.closure ({(b : R)} : Set R) := by
      rw [h]
    rw [mem_subring_closure_singleton_nonUnital_iff I a,
      mem_subring_closure_singleton_nonUnital_iff I b] at hc_iff
    have hside : ∀ d : I,
        (∃ (k : ℤ) (e : I),
          e ∈ NonUnitalSubring.closure ({d} : Set I) ∧ (c : R) = (k : R) + e.1) ↔
        c ∈ NonUnitalSubring.closure ({d} : Set I) := by
      intro d
      constructor
      · rintro ⟨k, e, he, hce⟩
        have hk_in : (k : R) ∈ I := by
          have hk_eq : (k : R) = (c : R) - (e : R) := eq_sub_of_add_eq hce.symm
          rw [hk_eq]
          exact I.sub_mem c.2 e.2
        have hk0 : k = 0 := hZI k hk_in
        subst hk0
        rw [Int.cast_zero, zero_add] at hce
        have hce' : c = e := Subtype.ext hce
        rwa [hce']
      · intro hcd
        exact ⟨0, c, hcd, by simp⟩
    rwa [hside a, hside b] at hc_iff

/-- The unital subring $\mathbb{Z} + I \le R$ generated by the integer multiples of `1 : R` and a
nonunital subring `I : NonUnitalSubring R`. -/
def intAddNonUnitalSubring {R : Type u} [Ring R] (I : NonUnitalSubring R) : Subring R where
  carrier := { r : R | ∃ (k : ℤ) (a : I), r = (k : R) + a.1 }
  mul_mem' := fun {x y} ⟨k₁, a₁, hx⟩ ⟨k₂, a₂, hy⟩ ↦ by
    refine ⟨k₁ * k₂, k₁ • a₂ + k₂ • a₁ + a₁ * a₂, ?_⟩
    have hcoe : ((k₁ • a₂ + k₂ • a₁ + a₁ * a₂ : I) : R) =
        (k₁ : R) * a₂.1 + (k₂ : R) * a₁.1 + a₁.1 * a₂.1 := by
      change (k₁ • a₂.1 + k₂ • a₁.1) + a₁.1 * a₂.1 = _
      rw [zsmul_eq_mul, zsmul_eq_mul]
    rw [hx, hy, hcoe, Int.cast_mul, add_mul, mul_add, mul_add, ← Int.cast_comm k₂ a₁.1]
    abel
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' := fun {x y} ⟨k₁, a₁, hx⟩ ⟨k₂, a₂, hy⟩ ↦
    ⟨k₁ + k₂, a₁ + a₂, by rw [hx, hy, Int.cast_add]; change _ = _ + (a₁.1 + a₂.1); abel⟩
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := fun {x} ⟨k, a, hx⟩ ↦
    ⟨-k, -a, by rw [hx, Int.cast_neg]; change -_ = _ + -a.1; abel⟩

/-- Canonical looped graph isomorphism $\Lambda(I) \simeq \Lambda^1(\mathbb{Z} + I)$ for a
nonunital subring `I` of a unital ring `R` satisfying $\mathbb{Z} \cap I = 0$. -/
noncomputable def compressedCommutingGraphIsoIntAddSubring {R : Type u} [Ring R]
    (I : NonUnitalSubring R) (hZI : ∀ k : ℤ, (k : R) ∈ I → k = 0) :
    compressedCommutingGraph I ≃ₗᵍ unitalCompressedCommutingGraph (intAddNonUnitalSubring I) := by
  let S := intAddNonUnitalSubring I
  let incl : I → S := fun a ↦ ⟨a.1, 0, a, by simp⟩
  have hmap_inj : ∀ {A B : Subring S}, A.map S.subtype = B.map S.subtype → A = B := by
    intro A B h; ext x
    have hx := SetLike.ext_iff.mp h x.1
    simpa [Subring.mem_map, S.subtype_injective.eq_iff] using hx
  have hincl_eq : ∀ a b : I,
      NonUnitalSubring.closure ({a} : Set I) = NonUnitalSubring.closure ({b} : Set I) ↔
        Subring.closure ({incl a} : Set S) = Subring.closure ({incl b} : Set S) := by
    intro a b
    rw [nonUnitalClosure_eq_iff_subringClosure_val_eq I hZI a b]
    have hmap : ∀ c : I,
        Subring.closure ({(c : R)} : Set R) =
          (Subring.closure ({incl c} : Set S)).map S.subtype := by
      intro c
      rw [RingHom.map_closure, Set.image_singleton]; rfl
    rw [hmap a, hmap b]
    exact ⟨fun h ↦ hmap_inj h, fun h ↦ congrArg (Subring.map S.subtype) h⟩
  have hshift_S : ∀ (k : ℤ) (a : I),
      Subring.closure ({(⟨(k : R) + a.1, k, a, rfl⟩ : S)} : Set S) =
        Subring.closure ({incl a} : Set S) := by
    intro k a
    apply hmap_inj
    rw [RingHom.map_closure, RingHom.map_closure, Set.image_singleton, Set.image_singleton]
    exact subring_closure_intCast_add_eq k a.1
  let partI : S → I := fun x ↦ x.2.choose_spec.choose
  have hpartI : ∀ x : S, x.1 = (x.2.choose : R) + (partI x).1 :=
    fun x ↦ x.2.choose_spec.choose_spec
  have hpartI_incl : ∀ a : I, partI (incl a) = a := fun a ↦ by
    have h := hpartI (incl a)
    change (a : R) = ((incl a).2.choose : R) + (partI (incl a)).1 at h
    have hk0 : (incl a).2.choose = 0 := hZI _ (by
      rw [eq_sub_of_add_eq h.symm]; exact I.sub_mem a.2 (partI (incl a)).2)
    rw [hk0, Int.cast_zero, zero_add] at h
    exact Subtype.ext h.symm
  exact
    { toEquiv :=
        { toFun := Quotient.map' incl fun a b h ↦ (hincl_eq a b).mp h
          invFun := Quotient.map' partI fun x y h ↦ by
            change NonUnitalSubring.closure ({partI x} : Set I) =
              NonUnitalSubring.closure ({partI y} : Set I)
            have hx : x = ⟨(x.2.choose : R) + (partI x).1, x.2.choose, partI x, rfl⟩ :=
              Subtype.ext (hpartI x)
            have hy : y = ⟨(y.2.choose : R) + (partI y).1, y.2.choose, partI y, rfl⟩ :=
              Subtype.ext (hpartI y)
            rw [hincl_eq, ← hshift_S x.2.choose (partI x), ← hshift_S y.2.choose (partI y),
              ← hx, ← hy]
            exact h
          left_inv := fun v ↦ v.inductionOn fun a ↦ by
            change CompressedCommutingVertex.mk (partI (incl a)) = CompressedCommutingVertex.mk a
            rw [hpartI_incl a]
          right_inv := fun w ↦ w.inductionOn fun x ↦ by
            change UnitalCompressedCommutingVertex.mk (incl (partI x)) =
              UnitalCompressedCommutingVertex.mk x
            rw [UnitalCompressedCommutingVertex.mk_eq_iff]
            have hx : x = ⟨(x.2.choose : R) + (partI x).1, x.2.choose, partI x, rfl⟩ :=
              Subtype.ext (hpartI x)
            conv_rhs => rw [hx]
            exact (hshift_S x.2.choose (partI x)).symm }
      map_rel_iff' {u v} := u.inductionOn fun a ↦ v.inductionOn fun b ↦ by
        change Commute (incl a) (incl b) ↔ Commute a b
        simp only [commute_iff_eq, Subtype.ext_iff]; rfl }

private def kerNonUnitalSubring {R S : Type*} [Ring R] [Ring S] (g : R →+* S) :
    NonUnitalSubring R where
  carrier := { r : R | g r = 0 }
  mul_mem' {a _} ha _ := by
    change g (a * _) = 0
    rw [map_mul, ha, zero_mul]
  add_mem' {a b} ha hb := by
    change g (a + b) = 0
    rw [map_add, ha, hb, add_zero]
  zero_mem' := map_zero g
  neg_mem' {a} ha := by
    change g (-a) = 0
    rw [map_neg, ha, neg_zero]

private lemma pow_succ_mem_nonUnitalSubring {R : Type*} [Ring R] (I : NonUnitalSubring R)
    {y : R} (hy : y ∈ I) (i : ℕ) : y ^ (i + 1) ∈ I := by
  induction i with
  | zero => simpa using hy
  | succ i ih =>
    rw [pow_succ]
    exact I.mul_mem ih hy

private lemma finite_ker_of_surj_localizationAway {R : Type u} [Ring R]
    (hfinV : Finite (UnitalCompressedCommutingVertex R))
    {m : ℕ} (hm : 1 ≤ m) (g' : R →+* Localization.Away (m : ℤ)) :
    Finite (kerNonUnitalSubring g') := by
  let I : NonUnitalSubring R := kerNonUnitalSubring g'
  have hZI : ∀ k : ℤ, (k : R) ∈ I → k = 0 := by
    intro k hk
    have hgk : g' (k : R) = 0 := hk
    rw [map_intCast] at hgk
    apply intCast_localizationAway_injective hm
    rw [eq_intCast, map_zero]
    exact hgk
  let ψ : CompressedCommutingVertex I → UnitalCompressedCommutingVertex R :=
    Quotient.map' (fun a : I ↦ (a : R)) fun a b h ↦
      (nonUnitalClosure_eq_iff_subringClosure_val_eq I hZI a b).mp h
  have hψ_inj : Function.Injective ψ := by
    intro u v
    refine u.inductionOn fun a ↦ v.inductionOn fun b h ↦ ?_
    change UnitalCompressedCommutingVertex.mk (a : R) =
      UnitalCompressedCommutingVertex.mk (b : R) at h
    rw [UnitalCompressedCommutingVertex.mk_eq_iff,
      ← nonUnitalClosure_eq_iff_subringClosure_val_eq I hZI] at h
    exact (CompressedCommutingVertex.mk_eq_iff a b).mpr h
  have hfin_VI : Finite (CompressedCommutingVertex I) := Finite.of_injective ψ hψ_inj
  by_contra hnot_fin
  have hinf_I : Infinite I := not_finite_iff_infinite.mp hnot_fin
  have hcard_eq : #(CompressedCommutingVertex I) = #I := mk_compressedCommutingVertex_eq I
  have hlt : #(CompressedCommutingVertex I) < ℵ₀ := Cardinal.lt_aleph0_of_finite _
  have hge : ℵ₀ ≤ #I := Cardinal.aleph0_le_mk I
  rw [hcard_eq] at hlt
  exact not_lt_of_ge hge hlt

end KernelSubring

/-! ### Idempotent Section $S \simeq \mathbb{Z}[1/m]$ and Split Exact Sequence -/

section IdempotentSection

private lemma pow_span_le_of_isIntegral_int {R : Type u} [Ring R] {a : R}
    (hint : IsIntegral ℤ a) :
    ∃ d : ℕ, ∀ n : ℕ, ∃ c : Fin (d + 1) → ℤ, a ^ n = ∑ j : Fin (d + 1), c j • a ^ (j : ℕ) := by
  obtain ⟨p, hp_monic, hp_eval⟩ := hint
  refine ⟨p.natDegree, fun n ↦ ?_⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n ≤ p.natDegree
    · refine ⟨fun j ↦ if (j : ℕ) = n then 1 else 0, ?_⟩
      rw [Finset.sum_eq_single ⟨n, Nat.lt_succ_of_le hn⟩]
      · simp
      · intro j _ hj
        have hne : (j : ℕ) ≠ n := fun h ↦ hj (Fin.ext h)
        simp [hne]
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    · push Not at hn
      by_cases hd0 : p.natDegree = 0
      · have hp1 : p = 1 := by
          ext j
          cases j with
          | zero =>
            have hlc : p.coeff 0 = 1 := by
              rw [← hd0]
              exact hp_monic.leadingCoeff
            rw [hlc]
            simp
          | succ j =>
            simp [Polynomial.coeff_one,
              Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < j + 1)]
        rw [hp1, Polynomial.eval₂_one] at hp_eval
        have ha_eq : a ^ n = a ^ n * (1 : R) := (mul_one _).symm
        rw [hp_eval, mul_zero] at ha_eq
        exact ⟨fun _ ↦ 0, by simp [ha_eq]⟩
      · have hpow_d : a ^ p.natDegree = -∑ i ∈ Finset.range p.natDegree, p.coeff i • a ^ i := by
          rw [← Polynomial.aeval_def, Polynomial.aeval_eq_sum_range, Finset.sum_range_succ,
            hp_monic.coeff_natDegree, one_smul] at hp_eval
          exact eq_neg_of_add_eq_zero_right hp_eval
        have ha_split : a ^ n = a ^ (n - p.natDegree) * a ^ p.natDegree := by
          rw [← pow_add, Nat.sub_add_cancel (le_of_lt hn)]
        rw [ha_split, hpow_d, mul_neg, Finset.mul_sum]
        have hterm : ∀ i ∈ Finset.range p.natDegree,
            ∃ c_i : Fin (p.natDegree + 1) → ℤ,
              a ^ (n - p.natDegree) * (p.coeff i • a ^ i) =
                ∑ j : Fin (p.natDegree + 1), c_i j • a ^ (j : ℕ) := by
          intro i hi
          have hi_lt : i < p.natDegree := Finset.mem_range.mp hi
          obtain ⟨c_i, hc_i⟩ := ih (n - p.natDegree + i) (by omega)
          refine ⟨fun j ↦ p.coeff i * c_i j, ?_⟩
          rw [mul_smul_comm, ← pow_add, hc_i, Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [mul_smul]
        choose c_i hc_i using hterm
        refine ⟨fun j ↦ -∑ i ∈ (Finset.range p.natDegree).attach, c_i i.1 i.2 j, ?_⟩
        rw [← Finset.sum_attach (Finset.range p.natDegree)
          (fun i ↦ a ^ (n - p.natDegree) * (p.coeff i • a ^ i)),
          Finset.sum_congr rfl (fun i _ ↦ hc_i i.1 i.2)]
        simp only [neg_smul, Finset.sum_neg_distrib]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_smul]

private lemma exists_idempotent_of_finite_ker {R : Type u} [Ring R]
    {m : ℕ} (hm : 1 ≤ m) (g' : R →+* Localization.Away (m : ℤ))
    (hg'_surj : Function.Surjective g')
    (hfinI : Finite (kerNonUnitalSubring g')) :
    ∃ (r : R) (k : ℕ), 1 ≤ k ∧
      g' r = IsLocalization.Away.invSelf (S := Localization.Away (m : ℤ)) (m : ℤ) ∧
      ((m : R) * r) ^ k * ((m : R) * r) ^ k = ((m : R) * r) ^ k := by
  let Z := Localization.Away (m : ℤ)
  let I : NonUnitalSubring R := kerNonUnitalSubring g'
  obtain ⟨r, hr⟩ := hg'_surj (IsLocalization.Away.invSelf (S := Z) (m : ℤ))
  let x : R := (m : R) * r
  have hgx : g' x = 1 := by
    rw [map_mul, map_natCast, hr, ← map_natCast (algebraMap ℤ Z) m]
    exact IsLocalization.Away.mul_invSelf (S := Z) (m : ℤ)
  have hx1_mem : x - 1 ∈ I := by
    change g' (x - 1) = 0
    rw [map_sub, hgx, map_one, sub_self]
  let powSeq : ℕ → I := fun i ↦ ⟨(x - 1) ^ (i + 1), pow_succ_mem_nonUnitalSubring I hx1_mem i⟩
  obtain ⟨a, b, hab, hpow_eq⟩ := Finite.exists_ne_map_eq_of_infinite powSeq
  wlog hlt_ab : a < b generalizing a b
  · exact this b a hab.symm hpow_eq.symm (lt_of_le_of_ne (le_of_not_gt hlt_ab) hab.symm)
  let v : ℕ := a + 1
  let u : ℕ := b + 1
  have hvu : v < u := Nat.succ_lt_succ hlt_ab
  have hx1_pow : (x - 1) ^ u = (x - 1) ^ v := congrArg Subtype.val hpow_eq.symm
  have hx_int : IsIntegral ℤ x := by
    let P₀ : ℤ[X] := (Polynomial.X - 1) ^ u - (Polynomial.X - 1) ^ v
    have hX1_monic : (Polynomial.X - (1 : ℤ[X])).Monic := Polynomial.monic_X_sub_C 1
    have hdeg_lt : ((Polynomial.X - (1 : ℤ[X])) ^ v).degree <
        ((Polynomial.X - (1 : ℤ[X])) ^ u).degree := by
      refine Polynomial.degree_lt_degree ?_
      rw [Polynomial.Monic.natDegree_pow hX1_monic, Polynomial.Monic.natDegree_pow hX1_monic,
        ← Polynomial.C_1, Polynomial.natDegree_X_sub_C, mul_one, mul_one]
      exact hvu
    refine ⟨P₀, Polynomial.Monic.sub_of_left (hX1_monic.pow u) hdeg_lt, ?_⟩
    rw [← Polynomial.aeval_def]
    dsimp only [P₀]
    rw [map_sub, map_pow, map_pow, map_sub, Polynomial.aeval_X, map_one, hx1_pow, sub_self]
  obtain ⟨d, hd⟩ := pow_span_le_of_isIntegral_int hx_int
  let smulSeq : ℕ → I := fun i ↦ ⟨(i + 1) • (x - 1), nsmul_mem hx1_mem (i + 1)⟩
  obtain ⟨i₁, i₂, hi_ne, hsmul_eq⟩ := Finite.exists_ne_map_eq_of_infinite smulSeq
  wlog hlt_i : i₁ < i₂ generalizing i₁ i₂
  · exact this i₂ i₁ hi_ne.symm hsmul_eq.symm (lt_of_le_of_ne (le_of_not_gt hlt_i) hi_ne.symm)
  let n : ℕ := i₂ - i₁
  have hn_pos : 0 < n := Nat.sub_pos_of_lt hlt_i
  have hn_x1 : n • (x - 1) = 0 := by
    have h1 : (i₁ + 1) • (x - 1) = (i₂ + 1) • (x - 1) := congrArg Subtype.val hsmul_eq
    have h2 : n • (x - 1) + (i₁ + 1) • (x - 1) = (i₁ + 1) • (x - 1) := by
      rw [← add_nsmul, show n + (i₁ + 1) = i₂ + 1 by omega, h1]
    exact add_right_cancel (h2.trans (zero_add _).symm)
  have hn_x : n • x = (n : R) := by
    have hsub : n • x - (n : R) = 0 := by
      rw [← nsmul_one, ← nsmul_sub, hn_x1]
    exact sub_eq_zero.mp hsub
  have hn_pow : ∀ j : ℕ, 1 ≤ j → n • (x ^ j) = (n : R) := by
    intro j hj
    obtain ⟨w, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
    induction w with
    | zero =>
      rw [Nat.succ_eq_add_one, zero_add, pow_one]
      exact hn_x
    | succ w ih =>
      have hmul : n • (x ^ (w + 1 + 1)) = (n • (x ^ (w + 1))) * x := by
        rw [pow_succ, smul_mul_assoc]
      rw [hmul, ih (Nat.succ_pos w), ← nsmul_eq_mul]
      exact hn_x
  have hex_rep : ∀ t : ℕ, ∃ (z : ℤ) (rem : Fin (d + 1) → Fin n),
      x ^ t = (z : R) + ∑ j : Fin (d + 1), (rem j : ℕ) • x ^ (j : ℕ) := by
    intro t
    obtain ⟨c, hc⟩ := hd t
    let q : Fin (d + 1) → ℤ := fun j ↦ if (j : ℕ) = 0 then c j else c j / (n : ℤ)
    let rem : Fin (d + 1) → Fin n := fun j ↦
      if (j : ℕ) = 0 then ⟨0, hn_pos⟩
      else ⟨(c j % (n : ℤ)).toNat,
        (Int.toNat_lt (Int.emod_nonneg _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn_pos)))).mpr
          (Int.emod_lt_of_pos _ (Int.ofNat_lt.mpr hn_pos))⟩
    refine ⟨∑ j : Fin (d + 1), q j * (n : ℤ) ^ (if (j : ℕ) = 0 then 0 else 1), rem, ?_⟩
    rw [hc, Int.cast_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj0 : (j : ℕ) = 0
    · simp only [q, rem, hj0, ↓reduceIte, pow_zero, mul_one, zero_nsmul, add_zero, zsmul_one]
    · simp only [q, rem, hj0, ↓reduceIte, pow_one, Int.cast_mul, Int.cast_natCast]
      have hmod_nonneg : 0 ≤ c j % (n : ℤ) :=
        Int.emod_nonneg _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn_pos))
      have htoNat : (((c j % (n : ℤ)).toNat : ℕ) : ℤ) = c j % (n : ℤ) :=
        Int.toNat_of_nonneg hmod_nonneg
      have hdiv : c j = (c j / (n : ℤ)) * (n : ℤ) + c j % (n : ℤ) := by
        rw [mul_comm]
        exact (Int.mul_ediv_add_emod (c j) (n : ℤ)).symm
      calc c j • x ^ (j : ℕ)
          = ((c j / (n : ℤ)) * (n : ℤ) + c j % (n : ℤ)) • x ^ (j : ℕ) := by rw [← hdiv]
        _ = (c j / (n : ℤ)) • ((n : ℤ) • x ^ (j : ℕ)) +
              (c j % (n : ℤ)) • x ^ (j : ℕ) := by
            rw [add_zsmul, mul_zsmul]
        _ = ((c j / (n : ℤ)) : R) * (n : R) +
              ((c j % (n : ℤ)).toNat) • x ^ (j : ℕ) := by
            rw [natCast_zsmul, hn_pow (j : ℕ) (Nat.pos_of_ne_zero hj0), zsmul_eq_mul]
            congr 1
            conv_lhs => rw [← htoNat, natCast_zsmul]
  choose zSeq remSeq hrep using hex_rep
  obtain ⟨s₁, s₂, hs_ne, hrem_eq⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun s : ℕ ↦ remSeq (2 ^ (s + 1)))
  wlog hlt_s : s₁ < s₂ generalizing s₁ s₂
  · exact this s₂ s₁ hs_ne.symm hrem_eq.symm (lt_of_le_of_ne (le_of_not_gt hlt_s) hs_ne.symm)
  let i : ℕ := s₁ + 1
  let j : ℕ := s₂ + 1
  have hij : i < j := Nat.succ_lt_succ hlt_s
  have hdiff_int : x ^ (2 ^ j) - x ^ (2 ^ i) = ((zSeq (2 ^ j) - zSeq (2 ^ i) : ℤ) : R) := by
    rw [hrep (2 ^ j), hrep (2 ^ i), hrem_eq, Int.cast_sub]
    abel
  have hz_diff0 : zSeq (2 ^ j) - zSeq (2 ^ i) = 0 := by
    apply intCast_localizationAway_injective hm
    rw [eq_intCast, ← map_intCast g', ← hdiff_int, map_sub, map_pow, map_pow, hgx, one_pow,
      one_pow, sub_self, map_zero]
  have hx_pow_eq : x ^ (2 ^ j) = x ^ (2 ^ i) := by
    have hsub0 : x ^ (2 ^ j) - x ^ (2 ^ i) = 0 := by
      rw [hdiff_int, hz_diff0, Int.cast_zero]
    exact sub_eq_zero.mp hsub0
  let k : ℕ := 2 ^ j - 2 ^ i
  have hp_lt : 2 ^ i < 2 ^ j := Nat.pow_lt_pow_right (by omega : 1 < 2) hij
  have hp_le : 2 * 2 ^ i ≤ 2 ^ j := by
    have h1 : 2 ^ (i + 1) ≤ 2 ^ j :=
      Nat.pow_le_pow_right (by omega : 1 ≤ 2) (Nat.succ_le_of_lt hij)
    simpa [pow_succ'] using h1
  refine ⟨r, k, Nat.sub_pos_of_lt hp_lt, hr, ?_⟩
  change x ^ k * x ^ k = x ^ k
  calc x ^ k * x ^ k = x ^ (k + k) := (pow_add x k k).symm
    _ = x ^ (2 ^ j + (2 ^ j - 2 * 2 ^ i)) := by
        congr 1
        omega
    _ = x ^ (2 ^ j) * x ^ (2 ^ j - 2 * 2 ^ i) := pow_add x _ _
    _ = x ^ (2 ^ i) * x ^ (2 ^ j - 2 * 2 ^ i) := by rw [hx_pow_eq]
    _ = x ^ (2 ^ i + (2 ^ j - 2 * 2 ^ i)) := (pow_add x _ _).symm
    _ = x ^ k := by
        congr 1
        omega

private noncomputable def reciprocalPoly (d : ℕ) (p : ℤ[X]) : ℤ[X] :=
  ∑ i ∈ Finset.range (d + 1), Polynomial.monomial (d - i) (p.coeff i)

private lemma reciprocalPoly_coeff (d : ℕ) (p : ℤ[X]) (r : ℕ) :
    (reciprocalPoly d p).coeff r = if r ≤ d then p.coeff (d - r) else 0 := by
  classical
  dsimp only [reciprocalPoly]
  have hsum : ∀ (s : Finset ℕ) (f : ℕ → ℤ[X]),
      (∑ i ∈ s, f i).coeff r = ∑ i ∈ s, (f i).coeff r := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp [Finset.sum_insert ha]
  rw [hsum]
  by_cases hrd : r ≤ d
  · simp only [hrd, ↓reduceIte]
    rw [Finset.sum_eq_single (d - r)]
    · simp [Nat.sub_sub_self hrd]
    · intro i hi hne
      rw [Polynomial.coeff_monomial]
      have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hne' : d - i ≠ r := by omega
      simp [hne']
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · simp only [hrd, ↓reduceIte]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Polynomial.coeff_monomial]
    have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hne' : d - i ≠ r := by omega
    simp [hne']

private lemma reciprocalPoly_natDegree_le (d : ℕ) (p : ℤ[X]) :
    (reciprocalPoly d p).natDegree ≤ d := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun r hr ↦ ?_
  rw [reciprocalPoly_coeff]
  simp [not_le.mpr hr]

private lemma aeval_reciprocalPoly_of_mul_eq_one {A : Type*} [CommRing A] {u v : A}
    (huv : u * v = 1) {p : ℤ[X]} {d : ℕ} (hd : p.natDegree ≤ d) :
    Polynomial.aeval u (reciprocalPoly d p) = u ^ d * Polynomial.aeval v p := by
  dsimp only [reciprocalPoly]
  rw [map_sum, Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hd), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Polynomial.aeval_monomial, Algebra.smul_def, eq_intCast]
  calc ((p.coeff i : ℤ) : A) * u ^ (d - i)
      = ((p.coeff i : ℤ) : A) * (u ^ (d - i) * (u * v) ^ i) := by rw [huv, one_pow, mul_one]
    _ = u ^ d * (((p.coeff i : ℤ) : A) * v ^ i) := by
        rw [mul_pow, ← mul_assoc (u ^ (d - i)), ← pow_add, Nat.sub_add_cancel hid]; ring

private lemma poly_factor_of_eval_reciprocal_eq_zero {m : ℕ} {p : ℤ[X]}
    (hp0 : p.coeff 0 = 0) (hp_ne : p ≠ 0)
    (hPm : Polynomial.eval (m : ℤ) (reciprocalPoly p.natDegree p) = 0) :
    ∃ q : ℤ[X], p = q * ((1 - Polynomial.C (m : ℤ) * Polynomial.X) * Polynomial.X) := by
  let d : ℕ := p.natDegree
  have hd_pos : 1 ≤ d := by
    by_contra hd0
    have hdeg0 : p.natDegree = 0 := by omega
    have hp_eq0 : p = 0 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, hp0, map_zero]
    exact hp_ne hp_eq0
  let P : ℤ[X] := reciprocalPoly d p
  have hdvd : (Polynomial.X - Polynomial.C (m : ℤ)) ∣ P :=
    Polynomial.dvd_iff_isRoot.mpr hPm
  obtain ⟨H, hP_eq⟩ := hdvd
  rw [mul_comm] at hP_eq
  have hH_deg : H.natDegree ≤ d - 1 := by
    by_cases hH0 : H = 0
    · simp [hH0]
    · have hX_monic : (Polynomial.X - Polynomial.C (m : ℤ)).Monic :=
        Polynomial.monic_X_sub_C _
      have hdeg_prod : P.natDegree = H.natDegree + 1 := by
        rw [hP_eq, Polynomial.natDegree_mul hH0 hX_monic.ne_zero, Polynomial.natDegree_X_sub_C]
      have hP_le : P.natDegree ≤ d := reciprocalPoly_natDegree_le d p
      omega
  have hP_coeff0 : P.coeff 0 = -(m : ℤ) * H.coeff 0 := by
    rw [hP_eq, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, ← Polynomial.coeff_zero_eq_eval_zero]
    ring
  have hP_coeff_succ : ∀ t : ℕ, P.coeff (t + 1) = H.coeff t - (m : ℤ) * H.coeff (t + 1) := by
    intro t
    rw [hP_eq, Polynomial.coeff_mul_X_sub_C]
    ring
  have hH_top : H.coeff (d - 1) = 0 := by
    have h1 : P.coeff d = p.coeff 0 := by
      rw [reciprocalPoly_coeff]
      simp
    have h2 : P.coeff d = H.coeff (d - 1) - (m : ℤ) * H.coeff d := by
      have hd_eq : d = (d - 1) + 1 := (Nat.sub_add_cancel hd_pos).symm
      calc P.coeff d = P.coeff ((d - 1) + 1) := congrArg P.coeff hd_eq
        _ = H.coeff (d - 1) - (m : ℤ) * H.coeff ((d - 1) + 1) := hP_coeff_succ (d - 1)
        _ = H.coeff (d - 1) - (m : ℤ) * H.coeff d := by rw [← hd_eq]
    have hHd : H.coeff d = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : H.natDegree < d)
    rw [hp0] at h1
    rw [h1, hHd, mul_zero, sub_zero] at h2
    exact h2.symm
  let h : ℤ[X] := reciprocalPoly (d - 1) H
  have hp_fac : p = h * (1 - Polynomial.C (m : ℤ) * Polynomial.X) := by
    ext k
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [mul_comm (Polynomial.C (m : ℤ)) Polynomial.X, mul_sub, mul_one,
        Polynomial.coeff_sub, ← mul_assoc, Polynomial.coeff_mul_C]
      have hX0 : (h * Polynomial.X).coeff 0 = 0 := by simp
      rw [hX0, reciprocalPoly_coeff]
      simp [hH_top, hp0]
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      rw [mul_comm (Polynomial.C (m : ℤ)) Polynomial.X, mul_sub, mul_one,
        Polynomial.coeff_sub, ← mul_assoc, Polynomial.coeff_mul_C, Polynomial.coeff_mul_X,
        reciprocalPoly_coeff, reciprocalPoly_coeff]
      by_cases hk_lt_d : t + 1 < d
      · have hle1 : t + 1 ≤ d - 1 := by omega
        have hle2 : t ≤ d - 1 := by omega
        simp only [hle1, hle2, ↓reduceIte, Nat.succ_eq_add_one]
        have hsub_eq : d - 1 - t = d - (t + 1) := by omega
        rw [hsub_eq]
        have hP_dk : P.coeff (d - (t + 1)) = p.coeff (t + 1) := by
          have hle_dk : d - (t + 1) ≤ d := by omega
          rw [reciprocalPoly_coeff]
          simp only [hle_dk, ↓reduceIte]
          exact congrArg p.coeff (Nat.sub_sub_self (by omega : t + 1 ≤ d))
        have hP_dk' : P.coeff (d - (t + 1)) =
            H.coeff (d - 1 - (t + 1)) - (m : ℤ) * H.coeff (d - (t + 1)) := by
          have hdk_eq : d - (t + 1) = (d - 1 - (t + 1)) + 1 := by omega
          calc P.coeff (d - (t + 1))
              = P.coeff ((d - 1 - (t + 1)) + 1) := congrArg P.coeff hdk_eq
            _ = H.coeff (d - 1 - (t + 1)) - (m : ℤ) * H.coeff ((d - 1 - (t + 1)) + 1) :=
                hP_coeff_succ (d - 1 - (t + 1))
            _ = H.coeff (d - 1 - (t + 1)) - (m : ℤ) * H.coeff (d - (t + 1)) := by rw [← hdk_eq]
        rw [← hP_dk, hP_dk', mul_comm (H.coeff (d - (t + 1))) (m : ℤ)]
      · by_cases hkd : t + 1 = d
        · have hnot_le : ¬ t + 1 ≤ d - 1 := by omega
          have hle_sub : t ≤ d - 1 := by omega
          simp only [hnot_le, hle_sub, ↓reduceIte]
          have hsub0 : d - 1 - t = 0 := by omega
          rw [hsub0]
          have hP0 : P.coeff 0 = p.coeff (t + 1) := by
            rw [reciprocalPoly_coeff]
            simp [hkd]
          rw [← hP0, hP_coeff0]
          ring
        · have hgt : d < t + 1 := by omega
          have hnot1 : ¬ t + 1 ≤ d - 1 := by omega
          have hnot2 : ¬ t ≤ d - 1 := by omega
          simp only [hnot1, hnot2, ↓reduceIte, Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
          ring
  have hh0 : h.coeff 0 = 0 := by
    rw [reciprocalPoly_coeff]
    simp [hH_top]
  have hh_eq : Polynomial.X * h.divX = h := by
    have h1 := Polynomial.X_mul_divX_add h
    rw [hh0, map_zero, add_zero] at h1
    exact h1
  refine ⟨h.divX, ?_⟩
  conv_lhs => rw [hp_fac, ← hh_eq]
  ring

private lemma exists_section_localizationAway {R : Type u} [Ring R]
    {m : ℕ} (hm : 1 ≤ m) (g' : R →+* Localization.Away (m : ℤ))
    (hg'_surj : Function.Surjective g')
    (hfinI : Finite (kerNonUnitalSubring g')) :
    ∃ h : Localization.Away (m : ℤ) →ₙ+* R,
      ∀ z : Localization.Away (m : ℤ), g' (h z) = z := by
  let Z := Localization.Away (m : ℤ)
  let I : NonUnitalSubring R := kerNonUnitalSubring g'
  obtain ⟨r, k, hk1, hr_inv, hidem⟩ := exists_idempotent_of_finite_ker hm g' hg'_surj hfinI
  let x : R := (m : R) * r
  let e₀ : R := x ^ k
  have hgx : g' x = 1 := by
    rw [map_mul, map_natCast, hr_inv, ← map_natCast (algebraMap ℤ Z) m]
    exact IsLocalization.Away.mul_invSelf (S := Z) (m : ℤ)
  let s : R := r * x ^ (2 * k - 1)
  have hgs : g' s = IsLocalization.Away.invSelf (S := Z) (m : ℤ) := by
    rw [map_mul, map_pow, hr_inv, hgx, one_pow, mul_one]
  have hms : (m : R) * s = e₀ := by
    calc (m : R) * s = ((m : R) * r) * x ^ (2 * k - 1) := (mul_assoc _ _ _).symm
      _ = x * x ^ (2 * k - 1) := rfl
      _ = x ^ (2 * k) := by
          rw [← pow_succ', show (2 * k - 1) + 1 = 2 * k by omega]
      _ = e₀ * e₀ := by rw [two_mul, pow_add]
      _ = e₀ := hidem
  have hxr_comm : Commute x r := by
    dsimp only [x]
    calc ((m : R) * r) * r = (m : R) * (r * r) := mul_assoc _ _ _
      _ = ((m : R) * r) * r := (mul_assoc _ _ _).symm
      _ = (r * (m : R)) * r := by rw [(Nat.cast_comm m r).symm]
      _ = r * ((m : R) * r) := mul_assoc _ _ _
  have hs_e₀ : s * e₀ = s ∧ e₀ * s = s := by
    have hse : s * e₀ = s := by
      calc s * e₀ = r * (x ^ (2 * k - 1) * x ^ k) := mul_assoc _ _ _
        _ = r * x ^ ((2 * k - 1) + k) := by rw [← pow_add]
        _ = r * (x ^ (k - 1) * x ^ (2 * k)) := by
            rw [← pow_add]
            congr 2
            omega
        _ = r * (x ^ (k - 1) * (e₀ * e₀)) := by rw [two_mul, pow_add]
        _ = r * (x ^ (k - 1) * e₀) := by rw [hidem]
        _ = r * x ^ ((k - 1) + k) := by rw [← pow_add]
        _ = s := by
            dsimp only [s]
            congr 2
            omega
    have hes : e₀ * s = s := by
      calc e₀ * s = (x ^ k * r) * x ^ (2 * k - 1) := (mul_assoc _ _ _).symm
        _ = (r * x ^ k) * x ^ (2 * k - 1) := by rw [(hxr_comm.pow_left k).eq]
        _ = r * (x ^ k * x ^ (2 * k - 1)) := mul_assoc _ _ _
        _ = r * (x ^ (2 * k - 1) * x ^ k) := by rw [← pow_add, ← pow_add, Nat.add_comm]
        _ = s * e₀ := (mul_assoc _ _ _).symm
        _ = s := hse
    exact ⟨hse, hes⟩
  let S : NonUnitalSubring R := NonUnitalSubring.closure ({s} : Set R)
  have hs_mem : s ∈ S := NonUnitalSubring.subset_closure rfl
  have he₀_mem : e₀ ∈ S := by
    rw [← hms, ← nsmul_eq_mul]
    exact nsmul_mem hs_mem m
  have he₀_id : ∀ a ∈ S, e₀ * a = a ∧ a * e₀ = a := by
    intro a ha
    induction ha using NonUnitalSubring.closure_induction with
    | mem y hy =>
      rw [Set.mem_singleton_iff] at hy
      subst hy
      exact ⟨hs_e₀.2, hs_e₀.1⟩
    | zero => simp
    | add y₁ y₂ _ _ ih₁ ih₂ =>
      exact ⟨by rw [mul_add, ih₁.1, ih₂.1], by rw [add_mul, ih₁.2, ih₂.2]⟩
    | neg y _ ih =>
      exact ⟨by rw [mul_neg, ih.1], by rw [neg_mul, ih.2]⟩
    | mul y₁ y₂ _ _ ih₁ ih₂ =>
      exact ⟨by rw [← mul_assoc, ih₁.1], by rw [mul_assoc, ih₂.2]⟩
  have hSI : ∀ a : R, a ∈ S → a ∈ I → a = 0 := by
    intro a haS haI
    have ha_poly : ∃ p : ℤ[X], p.coeff 0 = 0 ∧ Polynomial.aeval s p = a := by
      let PSet : NonUnitalSubring R :=
        { carrier := { y : R | ∃ p : ℤ[X], p.coeff 0 = 0 ∧ Polynomial.aeval s p = y }
          mul_mem' := fun {y₁ y₂} ⟨p₁, hp₁, hy₁⟩ ⟨p₂, hp₂, hy₂⟩ ↦
            ⟨p₁ * p₂, by simp [Polynomial.mul_coeff_zero, hp₁], by rw [map_mul, hy₁, hy₂]⟩
          add_mem' := fun {y₁ y₂} ⟨p₁, hp₁, hy₁⟩ ⟨p₂, hp₂, hy₂⟩ ↦
            ⟨p₁ + p₂, by simp [hp₁, hp₂], by rw [map_add, hy₁, hy₂]⟩
          zero_mem' := ⟨0, by simp, map_zero _⟩
          neg_mem' := fun {y} ⟨p, hp, hy⟩ ↦
            ⟨-p, by simp [hp], by rw [map_neg, hy]⟩ }
      have hle : S ≤ PSet :=
        NonUnitalSubring.closure_le.mpr (Set.singleton_subset_iff.mpr
          ⟨Polynomial.X, Polynomial.coeff_X_zero, Polynomial.aeval_X s⟩)
      exact hle haS
    obtain ⟨p, hp0, hpa⟩ := ha_poly
    by_cases hp_ne : p = 0
    · rw [← hpa, hp_ne, map_zero]
    · have hgp : Polynomial.aeval (g' s) p = 0 := by
        have hcomp : g'.comp (algebraMap ℤ R) = algebraMap ℤ Z :=
          RingHom.ext fun z ↦ by simp
        have h1 := congrArg g' hpa
        rw [Polynomial.aeval_def, Polynomial.hom_eval₂, hcomp] at h1
        exact h1.trans haI
      have hPm : Polynomial.eval (m : ℤ) (reciprocalPoly p.natDegree p) = 0 := by
        apply intCast_localizationAway_injective hm
        have hmul1 : algebraMap ℤ Z (m : ℤ) * g' s = 1 := by
          rw [hgs]
          exact IsLocalization.Away.mul_invSelf (S := Z) (m : ℤ)
        have haeval_P : @Polynomial.aeval ℤ Z _ _ (Ring.toIntAlgebra Z)
            (algebraMap ℤ Z (m : ℤ)) (reciprocalPoly p.natDegree p) =
            (algebraMap ℤ Z (m : ℤ)) ^ p.natDegree *
              @Polynomial.aeval ℤ Z _ _ (Ring.toIntAlgebra Z) (g' s) p :=
          @aeval_reciprocalPoly_of_mul_eq_one Z _ (algebraMap ℤ Z (m : ℤ)) (g' s)
            hmul1 p p.natDegree le_rfl
        have hinst : (Ring.toIntAlgebra Z : Algebra ℤ Z) = OreLocalization.instAlgebra :=
          Subsingleton.elim _ _
        have hgp' : @Polynomial.aeval ℤ Z _ _ (Ring.toIntAlgebra Z) (g' s) p = 0 := by
          rw [hinst]
          exact hgp
        rw [hgp', mul_zero] at haeval_P
        have heval_eq : @Polynomial.aeval ℤ Z _ _ (Ring.toIntAlgebra Z)
            (algebraMap ℤ Z (m : ℤ)) (reciprocalPoly p.natDegree p) =
            algebraMap ℤ Z (Polynomial.eval (m : ℤ) (reciprocalPoly p.natDegree p)) := by
          rw [hinst, Polynomial.aeval_def, Polynomial.eval_eq_sum_range,
            Polynomial.eval₂_eq_sum_range, map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_mul, map_pow]
        rw [← heval_eq, haeval_P, map_zero]
      obtain ⟨q, hq⟩ := poly_factor_of_eval_reciprocal_eq_zero hp0 hp_ne hPm
      rw [← hpa, hq, map_mul, map_mul, map_sub, map_one, map_mul, Polynomial.aeval_C,
        Polynomial.aeval_X, eq_intCast, Int.cast_natCast, hms, sub_mul, one_mul, hs_e₀.2,
        sub_self, mul_zero]
  let _ : Ring S :=
    { S.toNonUnitalRing with
      one := ⟨e₀, he₀_mem⟩
      natCast := fun n ↦ n • ⟨e₀, he₀_mem⟩
      intCast := fun z ↦ z • ⟨e₀, he₀_mem⟩
      one_mul := fun a ↦ Subtype.ext (he₀_id a.1 a.2).1
      mul_one := fun a ↦ Subtype.ext (he₀_id a.1 a.2).2
      natCast_zero := zero_nsmul _
      natCast_succ := fun n ↦ succ_nsmul _ _
      intCast_ofNat := fun n ↦ natCast_zsmul _ _
      intCast_negSucc := fun n ↦ negSucc_zsmul _ _ }
  let gS : S →+* Z :=
    { toFun := fun a ↦ g' a.1
      map_one' := by
        change g' e₀ = 1
        rw [← hms, map_mul, map_natCast, hgs, ← map_natCast (algebraMap ℤ Z) m]
        exact IsLocalization.Away.mul_invSelf (S := Z) (m : ℤ)
      map_mul' := fun a b ↦ g'.map_mul a.1 b.1
      map_zero' := g'.map_zero
      map_add' := fun a b ↦ g'.map_add a.1 b.1 }
  have hgS_bij : Function.Bijective gS := by
    refine ⟨?_, ?_⟩
    · rw [RingHom.injective_iff_ker_eq_bot, eq_bot_iff]
      intro a ha
      rw [Ideal.mem_bot]
      have ha' : g' a.1 = 0 := ha
      exact Subtype.ext (hSI a.1 a.2 ha')
    · intro z
      obtain ⟨t, c, ht⟩ := IsLocalization.Away.surj (S := Z) (m : ℤ) z
      let sSub : S := ⟨s, hs_mem⟩
      refine ⟨c • (sSub ^ t), ?_⟩
      have hm_unit : IsUnit (algebraMap ℤ Z (m : ℤ) ^ t) :=
        (IsLocalization.Away.algebraMap_isUnit (S := Z) (m : ℤ)).pow t
      apply hm_unit.mul_right_cancel
      rw [ht]
      have hgsS : gS sSub = IsLocalization.Away.invSelf (S := Z) (m : ℤ) := hgs
      calc gS (c • sSub ^ t) * algebraMap ℤ Z (m : ℤ) ^ t
          = ((c : Z) * (gS sSub) ^ t) * algebraMap ℤ Z (m : ℤ) ^ t := by
              rw [map_zsmul, map_pow, zsmul_eq_mul]
        _ = (c : Z) * (gS sSub * algebraMap ℤ Z (m : ℤ)) ^ t := by
              rw [mul_pow, mul_assoc]
        _ = algebraMap ℤ Z c := by
              rw [hgsS, mul_comm (IsLocalization.Away.invSelf (S := Z) (m : ℤ)),
                IsLocalization.Away.mul_invSelf (S := Z) (m : ℤ), one_pow, mul_one,
                eq_intCast]
  let eS : S ≃+* Z := RingEquiv.ofBijective gS hgS_bij
  let inclS : S →ₙ+* R :=
    { toFun := Subtype.val
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  refine ⟨inclS.comp eS.symm.toRingHom.toNonUnitalRingHom, fun z ↦ ?_⟩
  change gS (eS.symm z) = z
  exact eS.apply_symm_apply z

end IdempotentSection

/-! ### Main Classification Theorems and Corollaries -/

/-- If $R$ is an infinite unital ring, then either $|V(\Lambda^1(R))| = |R|$ or $R$ is isomorphic
to a unital semidirect product $\mathbb{Z}[1/m] \ltimes I$ for some positive integer $m$ and some
finite two-sided $\mathbb{Z}[1/m]$-ring $I$. -/
theorem prop_inf_ring_1_classification (R : Type u) [Ring R] [Infinite R] :
    #(UnitalCompressedCommutingVertex R) = #R ∨
      ∃ (m : ℕ) (_ : 1 ≤ m) (I : Type u) (_ : NonUnitalRing I) (_ : Finite I)
        (_ : TwoSidedZRing (Localization.Away (m : ℤ)) I) (e : I)
        (he : IsUnitalSemidirect (Localization.Away (m : ℤ)) I e),
        Nonempty (UnitalRingSemidirectProduct (Localization.Away (m : ℤ)) I e he ≃+* R) := by
  by_cases hcard : #(UnitalCompressedCommutingVertex R) = #R
  · exact Or.inl hcard
  · right
    rcases mk_unitalCompressedCommutingVertex_eq_or_countable_charZero_linear R with
      heq | ⟨hR_aleph0, hchar, hlin⟩
    · exact absurd heq hcard
    · have hlt_aleph0 : #(UnitalCompressedCommutingVertex R) < ℵ₀ := by
        refine lt_of_le_of_ne ?_ (hR_aleph0 ▸ hcard)
        rw [← hR_aleph0]
        exact Cardinal.mk_quotient_le
      have hfinV : Finite (UnitalCompressedCommutingVertex R) :=
        Cardinal.lt_aleph0_iff_finite.mp hlt_aleph0
      have _ : CharZero R := (CharP.ringChar_zero_iff_CharZero (R := R)).mp hchar
      obtain ⟨m, hm, g', hg'_surj⟩ := exists_surj_localizationAway_of_linearAnn hfinV hlin
      let Z := Localization.Away (m : ℤ)
      let I : NonUnitalSubring R := kerNonUnitalSubring g'
      have hfinI : Finite I := finite_ker_of_surj_localizationAway hfinV hm g'
      obtain ⟨h, hgh⟩ := exists_section_localizationAway hm g' hg'_surj hfinI
      let f : I →ₙ+* R :=
        { toFun := Subtype.val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl,
          map_mul' := fun _ _ ↦ rfl }
      let g₀ : R →ₙ+* Z := g'.toNonUnitalRingHom
      have hf_inj : Function.Injective f := Subtype.val_injective
      have hfg : ∀ r : R, g₀ r = 0 ↔ r ∈ Set.range f := by
        intro r
        constructor
        · intro hr
          exact ⟨⟨r, hr⟩, rfl⟩
        · rintro ⟨x, rfl⟩
          exact x.2
      let instZ : TwoSidedZRing Z I := TwoSidedZRing.ofSplitExact f g₀ h hf_inj hfg hgh
      let φ : @RingSemidirectProduct Z I _ _ instZ ≃+* R :=
        splitExactRingEquivSemidirect f g₀ h hf_inj hfg hgh
      let Rinst : @Ring (@RingSemidirectProduct Z I _ _ instZ) :=
        { @RingSemidirectProduct.instNonUnitalRing Z I _ _ instZ with
          one := φ.symm 1
          natCast := fun n ↦ φ.symm n
          intCast := fun k ↦ φ.symm k
          one_mul := fun p ↦ φ.injective (by
            change φ (φ.symm 1 * p) = φ p
            rw [map_mul, φ.apply_symm_apply, one_mul])
          mul_one := fun p ↦ φ.injective (by
            change φ (p * φ.symm 1) = φ p
            rw [map_mul, φ.apply_symm_apply, mul_one])
          natCast_zero := by
            change φ.symm ((0 : ℕ) : R) = 0
            simp
          natCast_succ := fun n ↦ by
            change φ.symm ((n + 1 : ℕ) : R) = φ.symm (n : R) + φ.symm 1
            rw [Nat.cast_add, Nat.cast_one, map_add]
          intCast_ofNat := fun n ↦ by
            change φ.symm ((n : ℤ) : R) = φ.symm (n : R)
            rw [Int.cast_natCast]
          intCast_negSucc := fun n ↦ by
            change φ.symm ((Int.negSucc n : ℤ) : R) = -φ.symm ((n + 1 : ℕ) : R)
            rw [Int.cast_negSucc, map_neg] }
      obtain ⟨_, he⟩ := isUnitalSemidirect_of_ring Rinst rfl
      exact ⟨m, hm, I, I.toNonUnitalRing, hfinI, instZ, (@One.one _ Rinst.toOne).snd, he, ⟨φ⟩⟩

/-- If $R$ is an infinite unital ring, then either $|V(\Lambda^1(R))| = |R|$ or $R$ is isomorphic
to a unital semidirect product $\mathbb{Z}[1/m] \ltimes I$ for some positive integer $m$ and some
finite two-sided $\mathbb{Z}[1/m]$-ring $I$; in the latter case, $|R| = \aleph_0$ and
$|V(\Lambda^1(R))| < \infty$. -/
theorem thm_inf_ring_3_classification (R : Type u) [Ring R] [Infinite R] :
    #(UnitalCompressedCommutingVertex R) = #R ∨
      (#R = ℵ₀ ∧ Finite (UnitalCompressedCommutingVertex R) ∧
        ∃ (m : ℕ) (_ : 1 ≤ m) (I : Type u) (_ : NonUnitalRing I) (_ : Finite I)
          (_ : TwoSidedZRing (Localization.Away (m : ℤ)) I) (e : I)
          (he : IsUnitalSemidirect (Localization.Away (m : ℤ)) I e),
          Nonempty (UnitalRingSemidirectProduct (Localization.Away (m : ℤ)) I e he ≃+* R)) := by
  rcases prop_inf_ring_1_classification R with hcard |
    ⟨m, hm, I, hI, hfinI, hZ, e, he, ⟨φ⟩⟩
  · exact Or.inl hcard
  · right
    have hfinV_semi : Finite (UnitalCompressedCommutingVertex
        (UnitalRingSemidirectProduct (Localization.Away (m : ℤ)) I e he)) :=
      finite_unitalCompressedCommutingGraph_semidirect hm e he
    have hfinV : Finite (UnitalCompressedCommutingVertex R) :=
      Finite.of_injective _
        (unitalCompressedCommutingGraphMap_isEmbedding (f := φ.symm.toRingHom)
          φ.symm.injective).1
    have hlt : #(UnitalCompressedCommutingVertex R) < ℵ₀ := Cardinal.lt_aleph0_of_finite _
    have hne : #(UnitalCompressedCommutingVertex R) ≠ #R :=
      ne_of_lt (lt_of_lt_of_le hlt (Cardinal.aleph0_le_mk R))
    rcases mk_unitalCompressedCommutingVertex_eq_or_countable_charZero_linear R with
      heq | ⟨hR, _, _⟩
    · exact absurd heq hne
    · exact ⟨hR, hfinV, m, hm, I, hI, hfinI, hZ, e, he, ⟨φ⟩⟩

/-- Every infinite (possibly nonunital) ring $R$ has infinitely many nonunital subrings generated
by one element. -/
theorem infinite_range_nonUnitalSubring_closure (R : Type u) [NonUnitalRing R] [Infinite R] :
    Infinite (Set.range (fun a : R ↦ NonUnitalSubring.closure ({a} : Set R))) := by
  have hcard : #(CompressedCommutingVertex R) = #R := mk_compressedCommutingVertex_eq R
  have hinfV : Infinite (CompressedCommutingVertex R) :=
    Cardinal.aleph0_le_mk_iff.mp (hcard ▸ Cardinal.aleph0_le_mk R)
  exact (Equiv.infinite_iff (compressedCommutingVertexEquivRange R)).mp hinfV

/-- An infinite unital ring $R$ has finitely many unital subrings generated by one element if and
only if $R$ is isomorphic to a unital semidirect product $\mathbb{Z}[1/m] \ltimes I$ for some
positive integer $m$ and some finite two-sided $\mathbb{Z}[1/m]$-ring $I$. -/
theorem finite_range_subring_closure_iff (R : Type u) [Ring R] [Infinite R] :
    Finite (Set.range (fun a : R ↦ Subring.closure ({a} : Set R))) ↔
      ∃ (m : ℕ) (_ : 1 ≤ m) (I : Type u) (_ : NonUnitalRing I) (_ : Finite I)
        (_ : TwoSidedZRing (Localization.Away (m : ℤ)) I) (e : I)
        (he : IsUnitalSemidirect (Localization.Away (m : ℤ)) I e),
        Nonempty (UnitalRingSemidirectProduct (Localization.Away (m : ℤ)) I e he ≃+* R) := by
  rw [← Equiv.finite_iff (unitalCompressedCommutingVertexEquivRange R)]
  constructor
  · intro hfinV
    have hlt : #(UnitalCompressedCommutingVertex R) < ℵ₀ := Cardinal.lt_aleph0_of_finite _
    have hne : #(UnitalCompressedCommutingVertex R) ≠ #R :=
      ne_of_lt (lt_of_lt_of_le hlt (Cardinal.aleph0_le_mk R))
    rcases prop_inf_ring_1_classification R with hcard | hex
    · exact absurd hcard hne
    · exact hex
  · rintro ⟨m, hm, I, _, _, _, e, he, ⟨φ⟩⟩
    have hfinV_semi := finite_unitalCompressedCommutingGraph_semidirect hm e he
    exact Finite.of_injective _
      (unitalCompressedCommutingGraphMap_isEmbedding (f := φ.symm.toRingHom)
        φ.symm.injective).1

/-- An infinite unital ring $R$ has a finite unital compressed commuting graph $\Lambda^1(R)$ if
and only if $R$ is isomorphic to a unital semidirect product $\mathbb{Z}[1/m] \ltimes I$ for some
positive integer $m$ and some finite two-sided $\mathbb{Z}[1/m]$-ring $I$. -/
theorem finite_unitalCompressedCommutingVertex_iff (R : Type u) [Ring R] [Infinite R] :
    Finite (UnitalCompressedCommutingVertex R) ↔
      ∃ (m : ℕ) (_ : 1 ≤ m) (I : Type u) (_ : NonUnitalRing I) (_ : Finite I)
        (_ : TwoSidedZRing (Localization.Away (m : ℤ)) I) (e : I)
        (he : IsUnitalSemidirect (Localization.Away (m : ℤ)) I e),
        Nonempty (UnitalRingSemidirectProduct (Localization.Away (m : ℤ)) I e he ≃+* R) := by
  rw [Equiv.finite_iff (unitalCompressedCommutingVertexEquivRange R)]
  exact finite_range_subring_closure_iff R

private lemma subring_closure_set_eq_of_vertex_image_eq {R : Type u} [Ring R]
    {S₁ S₂ : Subring R}
    (h : {v : UnitalCompressedCommutingVertex R |
        ∃ s ∈ S₁, UnitalCompressedCommutingVertex.mk s = v} =
      {v : UnitalCompressedCommutingVertex R |
        ∃ s ∈ S₂, UnitalCompressedCommutingVertex.mk s = v}) :
    S₁ = S₂ := by
  have hle : ∀ {A B : Subring R},
      {v : UnitalCompressedCommutingVertex R |
        ∃ s ∈ A, UnitalCompressedCommutingVertex.mk s = v} ⊆
      {v : UnitalCompressedCommutingVertex R |
        ∃ s ∈ B, UnitalCompressedCommutingVertex.mk s = v} →
      A ≤ B := by
    intro A B hsub s hs
    obtain ⟨t, ht, hts⟩ := hsub ⟨s, hs, rfl⟩
    rw [UnitalCompressedCommutingVertex.mk_eq_iff] at hts
    have ht_le : Subring.closure ({t} : Set R) ≤ B :=
      Subring.closure_le.mpr (Set.singleton_subset_iff.mpr ht)
    exact ht_le (hts ▸ Subring.subset_closure rfl)
  exact le_antisymm (hle (le_of_eq h)) (hle (le_of_eq h.symm))

/-- For any positive integer $m$ and any finite two-sided $\mathbb{Z}[1/m]$-ring $I$, the unital
semidirect product $\mathbb{Z}[1/m] \ltimes I$ has finitely many unital subrings. -/
theorem finite_subring_of_unitalSemidirect {m : ℕ} (hm : 1 ≤ m)
    {I : Type v} [NonUnitalRing I] [Finite I] [TwoSidedZRing (Localization.Away (m : ℤ)) I]
    (e : I) (he : IsUnitalSemidirect (Localization.Away (m : ℤ)) I e) :
    Finite (Subring (UnitalRingSemidirectProduct (Localization.Away (m : ℤ)) I e he)) := by
  let R := UnitalRingSemidirectProduct (Localization.Away (m : ℤ)) I e he
  have _ : Finite (UnitalCompressedCommutingVertex R) :=
    finite_unitalCompressedCommutingGraph_semidirect hm e he
  let Φ : Subring R → Set (UnitalCompressedCommutingVertex R) :=
    fun S ↦ {v | ∃ s ∈ S, UnitalCompressedCommutingVertex.mk s = v}
  exact Finite.of_injective Φ fun _ _ h ↦ subring_closure_set_eq_of_vertex_image_eq h

/-- For any positive integer $m$ and any finite two-sided $\mathbb{Z}[1/m]$-ring $I$, the number
of unital subrings of $R = \mathbb{Z}[1/m] \ltimes I$ is at most $2^{|V(\Lambda^1(R))|}$. -/
theorem natCard_subring_le_two_pow_unitalCompressedCommutingGraph {m : ℕ} (hm : 1 ≤ m)
    {I : Type v} [NonUnitalRing I] [Finite I] [TwoSidedZRing (Localization.Away (m : ℤ)) I]
    (e : I) (he : IsUnitalSemidirect (Localization.Away (m : ℤ)) I e) :
    Nat.card (Subring (UnitalRingSemidirectProduct (Localization.Away (m : ℤ)) I e he)) ≤
      2 ^ Nat.card (UnitalCompressedCommutingVertex
        (UnitalRingSemidirectProduct (Localization.Away (m : ℤ)) I e he)) := by
  let R := UnitalRingSemidirectProduct (Localization.Away (m : ℤ)) I e he
  have _ : Finite (UnitalCompressedCommutingVertex R) :=
    finite_unitalCompressedCommutingGraph_semidirect hm e he
  have _ : Finite (Subring R) := finite_subring_of_unitalSemidirect hm e he
  let _ : Fintype (UnitalCompressedCommutingVertex R) := Fintype.ofFinite _
  let _ : Fintype (Subring R) := Fintype.ofFinite _
  let Φ : Subring R → Set (UnitalCompressedCommutingVertex R) :=
    fun S ↦ {v | ∃ s ∈ S, UnitalCompressedCommutingVertex.mk s = v}
  have hinj : Function.Injective Φ := fun _ _ h ↦ subring_closure_set_eq_of_vertex_image_eq h
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← Fintype.card_set]
  exact Fintype.card_le_of_injective Φ hinj

/-- An infinite unital ring $R$ has finitely many unital subrings if and only if $R$ is isomorphic
to a unital semidirect product $\mathbb{Z}[1/m] \ltimes I$ for some positive integer $m$ and some
finite two-sided $\mathbb{Z}[1/m]$-ring $I$. -/
theorem finite_subring_iff (R : Type u) [Ring R] [Infinite R] :
    Finite (Subring R) ↔
      ∃ (m : ℕ) (_ : 1 ≤ m) (I : Type u) (_ : NonUnitalRing I) (_ : Finite I)
        (_ : TwoSidedZRing (Localization.Away (m : ℤ)) I) (e : I)
        (he : IsUnitalSemidirect (Localization.Away (m : ℤ)) I e),
        Nonempty (UnitalRingSemidirectProduct (Localization.Away (m : ℤ)) I e he ≃+* R) := by
  rw [← finite_range_subring_closure_iff R]
  refine ⟨fun hfin ↦ Subtype.finite, fun hfin ↦ ?_⟩
  rw [finite_range_subring_closure_iff R] at hfin
  obtain ⟨m, hm, I, _, _, _, e, he, ⟨φ⟩⟩ := hfin
  have _ : Finite (Subring (UnitalRingSemidirectProduct (Localization.Away (m : ℤ)) I e he)) :=
    finite_subring_of_unitalSemidirect hm e he
  exact Finite.of_injective (fun S : Subring R ↦ S.comap φ.toRingHom) fun S₁ S₂ h ↦ by
    ext x
    have hx := SetLike.ext_iff.mp h (φ.symm x)
    simpa [Subring.mem_comap] using hx

end Papers.arxiv_2411_07358
