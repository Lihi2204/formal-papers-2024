module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lingfei Jin, Liming Ma, Chaoping Xing,
   Haiyan Zhou, "New Families of Non-Reed–Solomon MDS Codes", arXiv:2411.14779,
   https://arxiv.org/abs/2411.14779, DOI: https://doi.org/10.1109/tit.2025.3647222. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_14779.ExplicitGeneralGap

import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.PowerBasis

/-!
# Main Theorem 3, Twisted-RS Generalization, and Joint Non-Vacuity Witnesses

This module formalizes Main Theorem 3 (`\label{main:3}`, lines 327–335) and the twisted
Reed–Solomon generalization remark (`\label{sec:6}`, lines 900–902) of
`main.tex`, together with concrete computable intended-domain
joint non-vacuity witnesses over `ZMod 11`, `ZMod 13`, `ZMod 17`, `ZMod 163`, and `GF(16)`.

## Main declarations

* `main_theorem_3`: Unified explicit existence theorem (`Main Theorem 3`) for `2 ≤ r ≤ k - 1`
  covering both the prime-field regime `m = 1` and the extension-field regime `m ≥ 2`.
* `twistedPuncturedSubspace`, `twistedPuncturedSubspace_zero_eq_monomialSpan`,
  `finrank_twistedPuncturedSubspace`, `isMDS_twistedPuncturedCode`, `remark_twisted_rs`:
  Twisted-RS generalization avoiding `finsetEsymm A r = δ` for all `k`-subsets `A ⊆ T`.
* `witness_corollary_4_4_zmod_thirteen`, `witness_corollary_6_2_zmod_seventeen`,
  `witness_corollary_6_2_zmod_163`, `witness_theorem_4_14_gf16`, `witness_twisted_rs_zmod_eleven`:
  Concrete intended-domain joint non-vacuity witnesses.

## Source correspondence

Corresponds to `main.tex`:
* Main Theorem 3 (`\label{main:3}`, lines 327–335): `main_theorem_3`.
* Twisted-RS generalization remark (`\label{sec:6}`, lines 900–902): `twistedPuncturedSubspace`,
  `twistedPuncturedSubspace_zero_eq_monomialSpan`, `finrank_twistedPuncturedSubspace`,
  `isMDS_twistedPuncturedCode`, `remark_twisted_rs`.
-/

public section
noncomputable section

open Polynomial TauCeti CodingTheory
open scoped Matrix Pointwise

namespace Papers.arxiv_2411_14779

local instance instFactPrime11Main3 : Fact (Nat.Prime 11) := ⟨by decide⟩
local instance instFactPrime13Main3 : Fact (Nat.Prime 13) := ⟨by decide⟩
local instance instFactPrime17Main3 : Fact (Nat.Prime 17) := ⟨by decide⟩
local instance instFactPrime163Main3 : Fact (Nat.Prime 163) := ⟨by decide⟩

section Helpers

private lemma odd_prime_of_pow_le_factorial_mul {p k r B : ℕ} [hp : Fact (Nat.Prime p)]
    (hk3 : 3 ≤ k) (hr2 : 2 ≤ r) (hrk : r ≤ k - 1) (hB1 : 1 ≤ B)
    (hB_lo : (B * k) ^ r ≤ Nat.factorial r * p) : 2 < p := by
  by_contra hp_le2
  have hp2 : p = 2 := by have := hp.out.two_le; omega
  have hgt2 : ∀ s, 2 ≤ s → s < k → Nat.factorial s * 2 < k ^ s := by
    intro s hs2
    induction s, hs2 using Nat.le_induction with
    | base => intro _; change 4 < k ^ 2; nlinarith
    | succ s hs ih =>
      intro hsk
      rw [Nat.factorial_succ, pow_succ']
      calc
        (s + 1) * Nat.factorial s * 2 = (s + 1) * (Nat.factorial s * 2) := by ring
        _ < k * k ^ s := Nat.mul_lt_mul'' (by omega) (ih (by omega))
  have hk_le : k ^ r ≤ (B * k) ^ r := Nat.pow_le_pow_left (Nat.le_mul_of_pos_left k hB1) r
  have hB_lo' : (B * k) ^ r ≤ Nat.factorial r * 2 := hp2 ▸ hB_lo
  have hkr := hgt2 r hr2 (by omega)
  omega

private lemma forall_powersetCard_three_of_fin6 {R : Type*} [DecidableEq R]
    {v : Fin 6 → R} (hv : Function.Injective v)
    (P : Finset R → Prop)
    (hP : ∀ i j l : Fin 6, i < j → j < l → P {v i, v j, v l}) :
    ∀ A ∈ (Finset.univ.image v).powersetCard 3, P A := by
  intro A hA
  obtain ⟨hAT, hAcard⟩ := Finset.mem_powersetCard.mp hA
  obtain ⟨I, _, rfl⟩ := Finset.subset_image_iff.mp hAT
  have hIcard : I.card = 3 := by rwa [Finset.card_image_of_injective I hv] at hAcard
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hIcard
  have hsort : ∀ x y z : Fin 6, x ≠ y → x ≠ z → y ≠ z →
      ∃ i j l : Fin 6, i < j ∧ j < l ∧
        ({v x, v y, v z} : Finset R) = {v i, v j, v l} := by
    intro x y z hxy hxz hyz
    rcases lt_trichotomy x y with h1 | rfl | h1
    · rcases lt_trichotomy y z with h2 | rfl | h2
      · exact ⟨x, y, z, h1, h2, rfl⟩
      · exact (hyz rfl).elim
      · rcases lt_trichotomy x z with h3 | rfl | h3
        · exact ⟨x, z, y, h3, h2, by rw [Finset.pair_comm (v y) (v z)]⟩
        · exact (hxz rfl).elim
        · exact ⟨z, x, y, h3, h1, by
            rw [Finset.pair_comm (v y) (v z), Finset.insert_comm (v x) (v z)]⟩
    · exact (hxy rfl).elim
    · rcases lt_trichotomy x z with h2 | rfl | h2
      · exact ⟨y, x, z, h1, h2, Finset.insert_comm (v x) (v y) {v z}⟩
      · exact (hxz rfl).elim
      · rcases lt_trichotomy y z with h3 | rfl | h3
        · exact ⟨y, z, x, h3, h2, by
            rw [Finset.insert_comm (v x) (v y), Finset.pair_comm (v x) (v z)]⟩
        · exact (hyz rfl).elim
        · exact ⟨z, y, x, h3, h1, by
            rw [Finset.insert_comm (v x) (v y), Finset.pair_comm (v x) (v z),
              Finset.insert_comm (v y) (v z)]⟩
  obtain ⟨i, j, l, hij, hjl, hEq⟩ := hsort a b c hab hac hbc
  have himg : ({a, b, c} : Finset (Fin 6)).image v = {v a, v b, v c} := by
    simp [Finset.image_insert, Finset.image_singleton]
  rw [himg, hEq]
  exact hP i j l hij hjl

private lemma charP_of_card_eq_prime_pow {F : Type*} [Field F] [Fintype F] {p m : ℕ}
    [hp : Fact (Nat.Prime p)] (hcard : Fintype.card F = p ^ m) (hm : 1 ≤ m) :
    CharP F p := by
  obtain ⟨p₀, hc₀, n₀, hp₀, hcard₀⟩ := FiniteField.card' F
  have hp_eq : p = p₀ := by
    have hdvd : p ∣ p₀ ^ (n₀ : ℕ) := by
      rw [← hcard₀, hcard]; exact dvd_pow_self p (by omega)
    exact (Nat.prime_dvd_prime_iff_eq hp.out hp₀).mp (hp.out.dvd_of_dvd_pow hdvd)
  exact hp_eq ▸ hc₀

private lemma prod_X_sub_C_dvd_of_roots {F : Type*} [Field F] {A : Finset F}
    {f : F[X]} (hroots : ∀ a ∈ A, f.eval a = 0) :
    (∏ a ∈ A, (Polynomial.X - Polynomial.C a)) ∣ f := by
  classical
  exact Finset.prod_dvd_of_coprime
    (fun a _ b _ hab ↦ Polynomial.pairwise_coprime_X_sub_C Function.injective_id hab)
    fun a ha ↦ Polynomial.dvd_iff_isRoot.mpr (hroots a ha)

private lemma eq_C_leadingCoeff_mul_of_monic_dvd {F : Type*} [Field F] {P f : F[X]}
    (hPm : P.Monic) (hdvd : P ∣ f) (hf0 : f ≠ 0) (hdeg : f.natDegree ≤ P.natDegree) :
    f = Polynomial.C f.leadingCoeff * P := by
  rcases hdvd with ⟨q, rfl⟩
  have hqdeg : q.natDegree = 0 := by
    have hmul := Polynomial.natDegree_mul hPm.ne_zero (right_ne_zero_of_mul hf0); omega
  have hqC : q = Polynomial.C (P * q).leadingCoeff := by
    rw [Polynomial.leadingCoeff_mul, hPm.leadingCoeff, one_mul, Polynomial.leadingCoeff, hqdeg]
    exact Polynomial.eq_C_of_natDegree_eq_zero hqdeg
  conv_lhs => rw [hqC, mul_comm]

private lemma card_filter_eval_le_of_twisted_props {F : Type*} [Field F] [DecidableEq F]
    {T : Finset F} {k r : ℕ} (hrk : r ≤ k) (δ : F)
    (hesymm : ∀ A ∈ T.powersetCard k, finsetEsymm A r ≠ δ)
    {f : F[X]} (hf_deg : f.natDegree ≤ k)
    (hf_rel : f.coeff (k - r) = ((-1 : F) ^ r * δ) * f.coeff k) (hf0 : f ≠ 0) :
    (Finset.univ.filter fun a : T ↦ f.eval (a : F) = 0).card ≤ k - 1 := by
  by_contra hgt
  have hle : k ≤ (Finset.univ.filter fun a : T ↦ f.eval (a : F) = 0).card := by omega
  obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hle
  let A : Finset F := B.image Subtype.val
  have hAcard : A.card = k := by
    rw [Finset.card_image_of_injective B Subtype.val_injective, hBcard]
  have hAT : A ⊆ T := fun x hx ↦ by
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx; exact a.2
  have hA_roots : ∀ a ∈ A, f.eval a = 0 := fun x hx ↦ by
    obtain ⟨a, haB, rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp (hBsub haB)).2
  let P : F[X] := ∏ a ∈ A, (Polynomial.X - Polynomial.C a)
  have hPm : P.Monic := Polynomial.monic_prod_X_sub_C id A
  have hPdeg : P.natDegree = k :=
    (Polynomial.natDegree_finsetProd_X_sub_C_eq_card A id).trans hAcard
  have hfeq : f = Polynomial.C f.leadingCoeff * P :=
    eq_C_leadingCoeff_mul_of_monic_dvd hPm (prod_X_sub_C_dvd_of_roots hA_roots) hf0
      (hPdeg.symm ▸ hf_deg)
  have hfk : f.coeff k = f.leadingCoeff := by
    conv_lhs => rw [hfeq]
    rw [Polynomial.coeff_C_mul, ← hPdeg, Polynomial.coeff_natDegree, hPm.leadingCoeff, mul_one]
  have hfkr : f.coeff (k - r) = f.leadingCoeff * ((-1 : F) ^ r * finsetEsymm A r) := by
    conv_lhs => rw [hfeq]
    rw [Polynomial.coeff_C_mul, ← hAcard,
      coeff_prod_X_sub_C_eq_finsetEsymm A (hAcard ▸ hrk)]
  rw [hfkr, hfk] at hf_rel
  have hlead_ne : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf0
  have hsign_ne : (-1 : F) ^ r ≠ 0 := pow_ne_zero r (neg_ne_zero.mpr (one_ne_zero (α := F)))
  have hmul_eq : f.leadingCoeff * ((-1 : F) ^ r * finsetEsymm A r) =
      f.leadingCoeff * ((-1 : F) ^ r * δ) := hf_rel.trans (by ring)
  exact hesymm A (Finset.mem_powersetCard.mpr ⟨hAT, hAcard⟩)
    (mul_left_cancel₀ hsign_ne (mul_left_cancel₀ hlead_ne hmul_eq))

private lemma not_isMDS_finsetMonomialEvalCode_puncturedInterval_of_esymm_zero
    {F : Type*} [Field F] [DecidableEq F] {T : Finset F} {n k r : ℕ}
    (hk3 : 3 ≤ k) (hkn : k ≤ n / 2) (hrk : r ≤ k) (hT : T.card = n)
    {A : Finset F} (hA : A ∈ T.powersetCard k) (hesymm : finsetEsymm A r = 0) :
    ¬ IsMDS (finsetMonomialEvalCode T (puncturedInterval k r)) := by
  intro hMDS
  obtain ⟨hAT, hAcard⟩ := Finset.mem_powersetCard.mp hA
  let P : F[X] := ∏ a ∈ A, (Polynomial.X - Polynomial.C a)
  have hPm : P.Monic := Polynomial.monic_prod_X_sub_C id A
  have hPdeg : P.natDegree = k :=
    (Polynomial.natDegree_finsetProd_X_sub_C_eq_card A id).trans hAcard
  have hPcoeff : P.coeff (k - r) = (-1) ^ r * finsetEsymm A r :=
    hAcard ▸ coeff_prod_X_sub_C_eq_finsetEsymm A (hAcard ▸ hrk)
  have hPI : P ∈ monomialSpan F (puncturedInterval k r) :=
    mem_monomialSpan_iff.mpr fun i hi ↦ mem_puncturedInterval.mpr
      ⟨fun hikr ↦ Polynomial.mem_support_iff.mp hi (by rw [hikr, hPcoeff, hesymm, mul_zero]),
       by have hle := Polynomial.le_natDegree_of_mem_supp i hi; omega⟩
  let cw : T → F := fun a ↦ P.eval (a : F)
  have hcw_mem : cw ∈ finsetMonomialEvalCode T (puncturedInterval k r) :=
    mem_finsetMonomialEvalCode.mpr ⟨P, mem_monomialSpan_iff.mp hPI, fun _ ↦ rfl⟩
  have hcw_ne : cw ≠ 0 := by
    intro hcw0
    have hdvd := prod_X_sub_C_dvd_of_roots (fun a ha ↦ congrFun hcw0 ⟨a, ha⟩)
    have hdeg_le := Polynomial.natDegree_le_of_dvd hdvd hPm.ne_zero
    have hdegT : (∏ a ∈ T, (Polynomial.X - Polynomial.C a)).natDegree = T.card :=
      Polynomial.natDegree_finsetProd_X_sub_C_eq_card T id
    rw [hdegT, hT, hPdeg] at hdeg_le
    omega
  have hdim_le : Module.finrank F (finsetMonomialEvalCode T (puncturedInterval k r)) ≤ k := by
    have hle := finrank_finsetMonomialEvalCode_of_lt_card (T := T) (I := puncturedInterval k r)
      fun i hi ↦ by have hlt := (mem_puncturedInterval.mp hi).2; omega
    rw [hle, card_puncturedInterval]
  have hne_bot : finsetMonomialEvalCode T (puncturedInterval k r) ≠ ⊥ :=
    (Submodule.ne_bot_iff _).mpr ⟨cw, hcw_mem, hcw_ne⟩
  have hmin := (isMDS_iff_of_ne_bot hne_bot).mp hMDS
  have hdist := Set.hammingMinDist_le_hammingNorm
    (finsetMonomialEvalCode T (puncturedInterval k r)).zero_mem hcw_mem hcw_ne
  rw [Fintype.card_coe, hT] at hmin
  have hzero_sub : A.attach.image (fun x : A ↦ (⟨x.1, hAT x.2⟩ : T)) ⊆
      Finset.univ.filter (fun a : T ↦ cw a = 0) := by
    intro a ha
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp only [cw, P]; rw [Polynomial.eval_prod]; exact Finset.prod_eq_zero x.2 (by simp)
  have hinj_emb : Function.Injective (fun x : A ↦ (⟨x.1, hAT x.2⟩ : T)) :=
    fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
  have hzero_card : k ≤ (Finset.univ.filter (fun a : T ↦ cw a = 0)).card := by
    calc
      k = A.card := hAcard.symm
      _ = A.attach.card := Finset.card_attach.symm
      _ = (A.attach.image (fun x : A ↦ (⟨x.1, hAT x.2⟩ : T))).card :=
          (Finset.card_image_of_injective _ hinj_emb).symm
      _ ≤ (Finset.univ.filter (fun a : T ↦ cw a = 0)).card := Finset.card_le_card hzero_sub
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset T))
    (fun a ↦ cw a = 0)
  rw [Finset.card_univ, Fintype.card_coe, hT] at hpart
  have hwt : hammingNorm cw = (Finset.univ.filter (fun a : T ↦ ¬ cw a = 0)).card := rfl
  rw [← hwt] at hpart
  omega

end Helpers

/-! ### Main Theorem 3: Unified Explicit Construction for `2 ≤ r ≤ k - 1` -/

section MainTheorem3

/-- **Main Theorem 3**: for a prime power `q = p ^ m` (`1 ≤ m`), integers
`2 ≤ r ≤ k - 1`, `3 ≤ k ≤ n / 2`, and `B = ⌊(r! * p) ^ (1 / r) / k⌋` (specified by
`(B * k) ^ r ≤ r! * p < ((B + 1) * k) ^ r`), there exists an explicit `q`-ary `[n, k]`
non-Reed–Solomon MDS evaluation code `finsetMonomialEvalCode T (puncturedInterval k r)` whenever
either (i) `m = 1` and `(n * k) ^ r ≤ r! * p`, or (ii) `n ≤ max 1 B * p ^ ((m - 1) / r)` and
`1 ≤ B ∨ ¬ p ∣ Nat.choose k r`. -/
theorem main_theorem_3 {p m n k r B : ℕ} [hp : Fact (Nat.Prime p)]
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hcard : Fintype.card F = p ^ m) (hm : 1 ≤ m)
    (hr2 : 2 ≤ r) (hrk : r ≤ k - 1) (hk3 : 3 ≤ k) (hkn : k ≤ n / 2)
    (hB_lo : (B * k) ^ r ≤ Nat.factorial r * p)
    (hB_hi : Nat.factorial r * p < ((B + 1) * k) ^ r)
    (hcond : (m = 1 ∧ (n * k) ^ r ≤ Nat.factorial r * p) ∨
      (n ≤ max 1 B * p ^ ((m - 1) / r) ∧ (1 ≤ B ∨ ¬ p ∣ Nat.choose k r))) :
    ∃ T : Finset F, T.card = n ∧
      Module.finrank F (finsetMonomialEvalCode T (puncturedInterval k r)) = k ∧
      IsMDS (finsetMonomialEvalCode T (puncturedInterval k r)) ∧
      ¬ IsEquivalentReedSolomon (finsetMonomialEvalCode T (puncturedInterval k r)) := by
  have _ := hB_hi
  have hr1 : 1 ≤ r := by omega
  have hchar : CharP F p := charP_of_card_eq_prime_pow hcard hm
  let _ : CharP F p := hchar
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  have lift_zmod : (n * k) ^ r ≤ Nat.factorial r * p →
      ∃ T : Finset F, T.card = n ∧
        Module.finrank F (finsetMonomialEvalCode T (puncturedInterval k r)) = k ∧
        IsMDS (finsetMonomialEvalCode T (puncturedInterval k r)) ∧
        ¬ IsEquivalentReedSolomon (finsetMonomialEvalCode T (puncturedInterval k r)) := by
    intro hbound
    obtain ⟨hT₀_card, _, hMDS₀, _⟩ := corollary_6_2 hk3 hkn hr1 hrk hbound
    let T₀ : Finset (ZMod p) := (Finset.range n).image (Nat.cast : ℕ → ZMod p)
    let f : ZMod p →+* F := algebraMap (ZMod p) F
    have hf_inj : Function.Injective f := f.injective
    let T : Finset F := T₀.image f
    have hT_card : T.card = n := by
      rw [Finset.card_image_of_injective T₀ hf_inj]; exact hT₀_card
    have hesymm : ∀ A ∈ T.powersetCard k, finsetEsymm A r ≠ 0 := by
      intro A hA
      obtain ⟨hAT, hAcard⟩ := Finset.mem_powersetCard.mp hA
      obtain ⟨A₀, hA₀_sub, rfl⟩ := Finset.subset_image_iff.mp hAT
      have hA₀_card : A₀.card = k := by
        rwa [Finset.card_image_of_injective A₀ hf_inj] at hAcard
      have hA₀_mem : A₀ ∈ T₀.powersetCard k := Finset.mem_powersetCard.mpr ⟨hA₀_sub, hA₀_card⟩
      rw [finsetEsymm_map_ringHom_of_injOn f hf_inj.injOn r]
      intro h0
      exact not_isMDS_finsetMonomialEvalCode_puncturedInterval_of_esymm_zero
        hk3 hkn (by omega) hT₀_card hA₀_mem (hf_inj (h0.trans (map_zero f).symm)) hMDS₀
    have hsq_cond : 2 * k < n ∨ (2 ≤ r ∧ r ≤ k - 2) ∨ (r = 1 ∧ ∑ a ∈ T, a ≠ 0) ∨
        (r = k - 1 ∧ finsetEsymm T (2 * k - 1) ≠ 0) := by
      by_cases hgt : 2 * k < n
      · exact Or.inl hgt
      · by_cases hint : 2 ≤ r ∧ r ≤ k - 2
        · exact Or.inr (Or.inl hint)
        · have hneq : n = 2 * k := by omega
          obtain rfl : r = k - 1 := by omega
          refine Or.inr (Or.inr (Or.inr ⟨rfl, ?_⟩))
          have hT_eq : T = ((Finset.range (2 * k)).image (Nat.cast : ℕ → ZMod p)).image f := by
            dsimp only [T, T₀]; rw [hneq]
          have hfact_lt := factorial_lt_pow_of_lt hr1 (by omega : k - 1 < k)
          have hnp : n < p := by
            have hmul_lt : n * Nat.factorial (k - 1) < p * Nat.factorial (k - 1) := by
              calc
                n * Nat.factorial (k - 1) ≤ n ^ (k - 1) * Nat.factorial (k - 1) :=
                  Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) n)
                _ < n ^ (k - 1) * k ^ (k - 1) :=
                  Nat.mul_lt_mul_of_pos_left hfact_lt (Nat.pow_pos (by omega))
                _ = (n * k) ^ (k - 1) := (mul_pow n k (k - 1)).symm
                _ ≤ Nat.factorial (k - 1) * p := hbound
                _ = p * Nat.factorial (k - 1) := mul_comm _ _
            exact Nat.lt_of_mul_lt_mul_right hmul_lt
          have hinj2k : Set.InjOn (Nat.cast : ℕ → ZMod p) (Finset.range (2 * k)) := by
            intro a ha b hb hab
            have hval := congrArg ZMod.val hab
            rwa [ZMod.val_natCast_of_lt ((Finset.mem_range.mp ha).trans (hneq ▸ hnp)),
              ZMod.val_natCast_of_lt ((Finset.mem_range.mp hb).trans (hneq ▸ hnp))] at hval
          rw [hT_eq, finsetEsymm_map_ringHom_of_injOn f hf_inj.injOn (2 * k - 1),
            finsetEsymm_image_natCast_of_injOn hinj2k (2 * k - 1),
            finsetEsymm_range_two_mul_sub_one (by omega)]
          intro h0
          have hcast0 : ((Nat.factorial (2 * k - 1) : ℕ) : ZMod p) = 0 :=
            hf_inj (h0.trans (map_zero f).symm)
          have hdvd : p ∣ Nat.factorial (2 * k - 1) :=
            (ZMod.natCast_eq_zero_iff _ p).mp hcast0
          have hle_p : p ≤ 2 * k - 1 := (Nat.Prime.dvd_factorial hp.out).mp hdvd
          omega
    exact ⟨T, hT_card, proposition_6_1 hk3 hkn hr1 hrk hT_card hesymm hsq_cond⟩
  rcases hcond with ⟨_, hbound⟩ | ⟨hn_hi, hB_or_cop⟩
  · exact lift_zmod hbound
  · set t := (m - 1) / r
    by_cases ht0 : t = 0
    · have hn_le_M : n ≤ max 1 B := by simpa [t, ht0] using hn_hi
      have hn6 : 6 ≤ n := by omega
      have hB1 : 1 ≤ B := by omega
      have hn_le_B : n ≤ B := by have hmax : max 1 B = B := max_eq_right hB1; omega
      exact lift_zmod ((Nat.pow_le_pow_left (Nat.mul_le_mul_right k hn_le_B) r).trans hB_lo)
    · have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht0
      let pb : PowerBasis (ZMod p) F := Field.powerBasisOfFiniteOfSeparable (ZMod p) F
      have hpdim : pb.dim = m := by
        have hcard_pb : Fintype.card F = p ^ pb.dim := by
          rw [Module.card_eq_pow_finrank (K := ZMod p) (V := F), ZMod.card, pb.finrank]
        exact Nat.pow_right_injective hp.out.one_lt (hcard_pb.symm.trans hcard)
      have hrt_lt_m : r * t < m := by
        have hle := Nat.mul_div_le (m - 1) r; change r * ((m - 1) / r) < m; omega
      have ht_lt_dim : t < pb.dim := by have hle : t ≤ r * t := Nat.le_mul_of_pos_left t hr1; omega
      let M₀ : ℕ := max 1 B
      have hM₀_pos : 1 ≤ M₀ := le_max_left 1 B
      have hM₀_lt_p : M₀ < p := by
        rcases eq_or_ne B 0 with rfl | hB0
        · dsimp only [M₀]; rw [Nat.max_eq_left (Nat.zero_le 1)]; exact hp.out.one_lt
        · have hB1 : 1 ≤ B := Nat.pos_of_ne_zero hB0
          have hM₀_eq : M₀ = B := max_eq_right hB1
          rw [hM₀_eq]
          by_contra hge
          have hp_le_B : p ≤ B := not_lt.mp hge
          have hr_lt_k : r < k := hrk.trans_lt (Nat.sub_lt_self zero_lt_one (by omega))
          have hfact_lt : Nat.factorial r < k ^ r := factorial_lt_pow_of_lt hr1 hr_lt_k
          have hpr_gt : p < p ^ r := by
            simpa using Nat.pow_lt_pow_right hp.out.one_lt (show 1 < r by omega)
          have hgt_bound : Nat.factorial r * p < (B * k) ^ r := by
            calc
              Nat.factorial r * p < k ^ r * p ^ r := Nat.mul_lt_mul'' hfact_lt hpr_gt
              _ = (p * k) ^ r := by rw [mul_comm (k ^ r), ← mul_pow]
              _ ≤ (B * k) ^ r := Nat.pow_le_pow_left (Nat.mul_le_mul_right k hp_le_B) r
          exact not_lt.mpr hB_lo hgt_bound
      let φ : Fin M₀ × (Fin t → ZMod p) → F := fun cv ↦
        ((cv.1.1 + 1 : ℕ) : ZMod p) • pb.basis ⟨0, by omega⟩ +
          ∑ j : Fin t, cv.2 j • pb.basis ⟨j.1 + 1, by omega⟩
      have hφ_repr0 : ∀ cv : Fin M₀ × (Fin t → ZMod p),
          pb.basis.repr (φ cv) ⟨0, by omega⟩ = ((cv.1.1 + 1 : ℕ) : ZMod p) := by
        intro cv
        change (Finsupp.lapply (R := ZMod p) (M := ZMod p) ⟨0, by omega⟩)
          (pb.basis.repr (φ cv)) = ((cv.1.1 + 1 : ℕ) : ZMod p)
        dsimp only [φ]
        rw [map_add, map_sum, map_add, map_sum, Finset.sum_eq_zero (fun j _ ↦ by
          rw [Finsupp.lapply_apply, LinearEquiv.map_smul, Module.Basis.repr_self]
          simp)]
        rw [Finsupp.lapply_apply, LinearEquiv.map_smul, Module.Basis.repr_self]
        simp
      have hφ_repr_succ : ∀ (cv : Fin M₀ × (Fin t → ZMod p)) (j : Fin t),
          pb.basis.repr (φ cv) ⟨j.1 + 1, by omega⟩ = cv.2 j := by
        intro cv j
        change (Finsupp.lapply (R := ZMod p) (M := ZMod p) ⟨j.1 + 1, by omega⟩)
          (pb.basis.repr (φ cv)) = cv.2 j
        dsimp only [φ]
        rw [map_add, map_sum, map_add, map_sum, Finsupp.lapply_apply, LinearEquiv.map_smul,
          Module.Basis.repr_self]
        simp only [Finsupp.smul_apply, Finsupp.single_apply, Fin.mk.injEq, Nat.zero_ne_add_one,
          ↓reduceIte, smul_zero, zero_add]
        rw [Finset.sum_eq_single j]
        · rw [Finsupp.lapply_apply, LinearEquiv.map_smul, Module.Basis.repr_self]
          simp
        · intro i _ hij
          rw [Finsupp.lapply_apply, LinearEquiv.map_smul, Module.Basis.repr_self]
          have hne : (i : ℕ) ≠ (j : ℕ) := Fin.ext_iff.not.mp hij
          simp [hne]
        · intro hj_mem; exact (hj_mem (Finset.mem_univ j)).elim
      have hφ_repr_hi : ∀ (cv : Fin M₀ × (Fin t → ZMod p)) (j : Fin pb.dim),
          t + 1 ≤ (j : ℕ) → pb.basis.repr (φ cv) j = 0 := by
        intro cv j hj
        change (Finsupp.lapply (R := ZMod p) (M := ZMod p) j) (pb.basis.repr (φ cv)) = 0
        dsimp only [φ]
        rw [map_add, map_sum, map_add, map_sum, Finsupp.lapply_apply, LinearEquiv.map_smul,
          Module.Basis.repr_self]
        have h0ne : (0 : ℕ) ≠ j.1 := by omega
        simp only [Finsupp.smul_apply, Finsupp.single_apply, Fin.ext_iff, h0ne, ↓reduceIte,
          smul_zero, zero_add]
        exact Finset.sum_eq_zero fun i _ ↦ by
          rw [Finsupp.lapply_apply, LinearEquiv.map_smul, Module.Basis.repr_self]
          have hine : (⟨i.1 + 1, by omega⟩ : Fin pb.dim) ≠ j := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          simp [hine]
      have hφ_inj : Function.Injective φ := by
        intro cv₁ cv₂ hEq
        have hc_eq : ((cv₁.1.1 + 1 : ℕ) : ZMod p) = ((cv₂.1.1 + 1 : ℕ) : ZMod p) := by
          rw [← hφ_repr0 cv₁, ← hφ_repr0 cv₂, hEq]
        have hc_val := congrArg ZMod.val hc_eq
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hc_val
        exact Prod.ext (Fin.ext (by omega)) (funext fun j ↦ by
          rw [← hφ_repr_succ cv₁ j, ← hφ_repr_succ cv₂ j, hEq])
      let S : Finset F := Finset.univ.image φ
      have hS_card : S.card = M₀ * p ^ t := by
        rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, Fintype.card_prod,
          Fintype.card_fin, Fintype.card_pi, Finset.prod_const, Finset.card_fin, ZMod.card]
      have finish_with_T : ∀ T : Finset F, T ⊆ S → T.card = n →
          (2 * k < n ∨ (2 ≤ r ∧ r ≤ k - 2) ∨
            (r = k - 1 ∧ finsetEsymm T (2 * k - 1) ≠ 0)) →
          ∃ T' : Finset F, T'.card = n ∧
            Module.finrank F (finsetMonomialEvalCode T' (puncturedInterval k r)) = k ∧
            IsMDS (finsetMonomialEvalCode T' (puncturedInterval k r)) ∧
            ¬ IsEquivalentReedSolomon (finsetMonomialEvalCode T' (puncturedInterval k r)) := by
        intro T hTS hTcard hsq_base
        have hT_deg : ∀ α ∈ T, ∀ j : Fin pb.dim,
            (m - 1) / r + 1 ≤ (j : ℕ) → pb.basis.repr α j = 0 := by
          intro α hα j hj
          obtain ⟨cv, _, rfl⟩ := Finset.mem_image.mp (hTS hα)
          exact hφ_repr_hi cv j hj
        by_cases hB1 : 1 ≤ B
        · have hp_odd : 2 < p :=
            odd_prime_of_pow_le_factorial_mul hk3 hr2 hrk hB1 hB_lo
          have hM₀_eq : max 1 B = B := max_eq_right hB1
          have hn_hi_B : n ≤ B * p ^ ((m - 1) / r) := by
            have hn_hi' : n ≤ max 1 B * p ^ ((m - 1) / r) := hn_hi
            rwa [hM₀_eq] at hn_hi'
          have hT_const : ∀ α ∈ T,
              1 ≤ (pb.basis.repr α ⟨0, by omega⟩).val ∧
                (pb.basis.repr α ⟨0, by omega⟩).val ≤ B := by
            intro α hα
            obtain ⟨cv, _, rfl⟩ := Finset.mem_image.mp (hTS hα)
            rw [hφ_repr0, ZMod.val_natCast_of_lt (by omega)]
            omega
          have hsq' : 2 * k < n ∨ (2 ≤ r ∧ r ≤ k - 2) ∨ (r = 1 ∧ ∑ a ∈ T, a ≠ 0) ∨
              (r = k - 1 ∧ finsetEsymm T (2 * k - 1) ≠ 0) := by
            rcases hsq_base with h1 | h2 | h3
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr (Or.inr h3))
          exact ⟨T, hTcard, theorem_6_4 hp_odd hcard hm pb hpdim hk3 hr1 hrk
            (Or.inl hr2) hB1 hB_lo (by omega) hn_hi_B hTcard hT_const hT_deg hsq'⟩
        · have hB0 : B = 0 := by omega
          have hcop : ¬ p ∣ Nat.choose k r := hB_or_cop.resolve_left hB1
          have hM₀_eq : max 1 B = 1 := by rw [hB0]; simp
          have hn_hi_1 : n ≤ p ^ ((m - 1) / r) := by
            have hn_hi' : n ≤ max 1 B * p ^ ((m - 1) / r) := hn_hi
            rw [hM₀_eq, one_mul] at hn_hi'
            exact hn_hi'
          have hT_const : ∀ α ∈ T, pb.basis.repr α ⟨0, by omega⟩ = 1 := by
            intro α hα
            obtain ⟨cv, _, rfl⟩ := Finset.mem_image.mp (hTS hα)
            rw [hφ_repr0]
            have hcv0 : cv.1.1 = 0 := by omega
            simp [hcv0]
          have hsq' : 2 * k < n ∨ (2 ≤ r ∧ r ≤ k - 2) ∨ (r = 1 ∧ p ≠ 2) ∨
              (r = k - 1 ∧ finsetEsymm T (2 * k - 1) ≠ 0) := by
            rcases hsq_base with h1 | h2 | h3
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr (Or.inr h3))
          exact ⟨T, hTcard, theorem_6_3 hcard hm pb hpdim hk3 hr1 hrk hcop
            (by omega) hn_hi_1 hTcard hT_const hT_deg hsq'⟩
      by_cases hgt : 2 * k < n
      · obtain ⟨T, hTS, hTcard⟩ :=
          Finset.exists_subset_card_eq (hS_card.symm ▸ hn_hi : n ≤ S.card)
        exact finish_with_T T hTS hTcard (Or.inl hgt)
      · by_cases hint : 2 ≤ r ∧ r ≤ k - 2
        · obtain ⟨T, hTS, hTcard⟩ :=
            Finset.exists_subset_card_eq (hS_card.symm ▸ hn_hi : n ≤ S.card)
          exact finish_with_T T hTS hTcard (Or.inr (Or.inl hint))
        · have h2div : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
          have h2kn : 2 * k ≤ 2 * (n / 2) := Nat.mul_le_mul_left 2 hkn
          have hneq : n = 2 * k := by omega
          have hr_not_le : ¬ r ≤ k - 2 := fun h ↦ hint ⟨hr2, h⟩
          have hr_eq : r = k - 1 :=
            Nat.le_antisymm hrk (Nat.le_of_not_lt fun h ↦ hr_not_le (Nat.le_sub_one_of_lt h))
          subst hr_eq
          have hS_gt : 2 * k < S.card := by
            rw [hS_card]
            have hn_le_S : 2 * k ≤ M₀ * p ^ t := hneq ▸ hn_hi
            have hne_eq : M₀ * p ^ t ≠ 2 * k := by
              intro hEq
              by_cases hB1 : 1 ≤ B
              · have hp_odd : 2 < p :=
                  odd_prime_of_pow_le_factorial_mul hk3 hr2 le_rfl hB1 hB_lo
                have hM₀_eq : M₀ = B := max_eq_right hB1
                rw [hM₀_eq] at hEq hn_le_S
                by_cases hB_eq1 : B = 1
                · rw [hB_eq1, one_mul] at hEq
                  have hodd : Odd (p ^ t) := (hp.out.odd_of_ne_two (by omega)).pow
                  rw [hEq] at hodd
                  exact Nat.not_even_iff_odd.mpr hodd (even_two_mul k)
                · have hB2 : 2 ≤ B := by have h1B : 1 ≤ B := hB1; omega
                  have hpt_gt_k : k < p ^ t := by
                    by_contra hle_k
                    have hpt_le : p ^ t ≤ k := not_lt.mp hle_k
                    have hp_le_k : p ≤ k := (Nat.le_self_pow ht0 p).trans hpt_le
                    have hgt_bound : Nat.factorial (k - 1) * p < (B * k) ^ (k - 1) := by
                      have hlt2k : Nat.factorial (k - 1) * p < (2 * k) ^ (k - 1) := by
                        rcases eq_or_ne k 3 with rfl | hk4
                        · calc
                            Nat.factorial 2 * p ≤ 2 * 3 := Nat.mul_le_mul_left 2 hp_le_k
                            _ < (2 * 3) ^ 2 := by decide
                        · have hk4' : 4 ≤ k := by omega
                          have hfact_sub : ∀ s, 4 ≤ s → Nat.factorial (s - 1) ≤ s ^ (s - 2) := by
                            intro s hs4
                            induction s, hs4 using Nat.le_induction with
                            | base => decide
                            | succ s hs ih =>
                              have hsub1 : s + 1 - 1 = (s - 1) + 1 := by omega
                              have hsub2 : s + 1 - 2 = (s - 2) + 1 := by omega
                              rw [hsub1, Nat.factorial_succ, hsub2, pow_succ']
                              exact Nat.mul_le_mul (by omega)
                                (ih.trans (Nat.pow_le_pow_left (by omega) _))
                          have h2pow : 2 < 2 ^ (k - 1) := by
                            have hle4 : 2 ^ 2 ≤ 2 ^ (k - 1) :=
                              Nat.pow_le_pow_right (by decide) (by omega)
                            omega
                          have h1pow : 1 < 2 ^ (k - 1) := Nat.lt_trans Nat.one_lt_two h2pow
                          have hk_exp : k - 2 + 1 = k - 1 := by
                            have h1 : 1 ≤ k - 1 := by omega
                            rw [show k - 2 = (k - 1) - 1 by omega]
                            exact Nat.sub_add_cancel h1
                          have hk_pos : 0 < k := by omega
                          calc
                            Nat.factorial (k - 1) * p ≤ k ^ (k - 2) * k :=
                              Nat.mul_le_mul (hfact_sub k hk4') hp_le_k
                            _ = k ^ (k - 2 + 1) := (pow_succ k (k - 2)).symm
                            _ = k ^ (k - 1) := by rw [hk_exp]
                            _ = 1 * k ^ (k - 1) := (one_mul _).symm
                            _ < 2 ^ (k - 1) * k ^ (k - 1) :=
                              Nat.mul_lt_mul_of_pos_right h1pow (Nat.pow_pos hk_pos)
                            _ = (2 * k) ^ (k - 1) := (mul_pow 2 k (k - 1)).symm
                      exact hlt2k.trans_le
                        (Nat.pow_le_pow_left (Nat.mul_le_mul_right k hB2) (k - 1))
                    exact not_lt.mpr hB_lo hgt_bound
                  nlinarith
              · have hB0 : B = 0 := by omega
                have hcop : ¬ p ∣ Nat.choose k (k - 1) := hB_or_cop.resolve_left hB1
                have hM₀_eq : M₀ = 1 := by dsimp only [M₀]; rw [hB0]; simp
                rw [hM₀_eq, one_mul] at hEq
                have hp_dvd : p ∣ p ^ t := dvd_pow_self p ht0
                rw [hEq] at hp_dvd
                rw [Nat.choose_symm (by omega), Nat.choose_one_right] at hcop
                rcases hp.out.dvd_mul.mp hp_dvd with hp2 | hpk
                · have hp_eq2 : p = 2 :=
                    (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp hp2
                  subst hp_eq2
                  have hk_even : 2 ∣ k := by
                    have h2_dvd : 2 ∣ 2 ^ t := dvd_pow_self 2 ht0
                    rw [hEq] at h2_dvd
                    have ht2 : 2 ≤ t := by
                      by_contra ht_lt2
                      have ht_eq1 : t = 1 := by omega
                      rw [ht_eq1, pow_one] at hEq; omega
                    obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le ht2
                    rw [hs, pow_add, pow_two, mul_assoc] at hEq
                    exact ⟨2 ^ s, by linarith⟩
                  exact hcop hk_even
                · exact hcop hpk
            omega
          obtain ⟨T', hT'S, hT'card⟩ := Finset.exists_subset_card_eq (by omega : 2 * k - 1 ≤ S.card)
          let c₀ : F := ∏ a ∈ T', a
          let c₁ : F := finsetEsymm T' (2 * k - 2)
          have hc₀_ne : c₀ ≠ 0 := by
            refine Finset.prod_ne_zero_iff.mpr fun a ha ↦ ?_
            obtain ⟨cv, _, rfl⟩ := Finset.mem_image.mp (hT'S ha)
            intro ha0
            have h0 := hφ_repr0 cv
            rw [ha0, map_zero] at h0
            exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega : cv.1.1 + 1 < p)
              ((ZMod.natCast_eq_zero_iff _ p).mp h0.symm)
          have hrem_card : 2 ≤ (S \ T').card := by
            rw [Finset.card_sdiff_of_subset hT'S, hT'card]; omega
          have hex_x : ∃ x ∈ S \ T', c₀ + x * c₁ ≠ 0 := by
            by_cases hc₁ : c₁ = 0
            · obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (S \ T').card)
              exact ⟨x, hx, by simp [hc₁, hc₀_ne]⟩
            · obtain ⟨x₁, hx₁, x₂, hx₂, hxne⟩ := Finset.one_lt_card.mp hrem_card
              by_cases h1 : c₀ + x₁ * c₁ = 0
              · refine ⟨x₂, hx₂, fun h2 ↦ hxne ?_⟩
                have hsub : (x₁ - x₂) * c₁ = 0 := by linear_combination h1 - h2
                exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hc₁)
              · exact ⟨x₁, hx₁, h1⟩
          obtain ⟨x, hx_sdiff, hx_valid⟩ := hex_x
          have hxS : x ∈ S := (Finset.mem_sdiff.mp hx_sdiff).1
          have hx_not : x ∉ T' := (Finset.mem_sdiff.mp hx_sdiff).2
          let T : Finset F := insert x T'
          have hTS : T ⊆ S := Finset.insert_subset hxS hT'S
          have hTcard : T.card = n := by
            rw [Finset.card_insert_of_notMem hx_not, hT'card]; omega
          have hesymm_T : finsetEsymm T (2 * k - 1) ≠ 0 := by
            dsimp only [T]
            rw [finsetEsymm_insert_of_notMem hx_not (by omega) hT'card]
            simpa only [c₀, c₁, show 2 * k - 1 - 1 = 2 * k - 2 by omega] using hx_valid
          exact finish_with_T T hTS hTcard (Or.inr (Or.inr ⟨rfl, hesymm_T⟩))

end MainTheorem3

/-! ### Twisted Reed–Solomon Generalization Remark and Concrete Witnesses -/

section TwistedRSAndWitnesses

/-- **Twisted punctured polynomial subspace** (`\label{sec:6}`, lines 900–902): the `F`-submodule of
`F[X]` spanned by `{X ^ i : i ∈ {0, ..., k - 1} \ {k - r}} ∪ {(-1) ^ r * δ * X ^ (k - r) + X ^ k}`.
At `δ = 0`, this specializes to `monomialSpan F (puncturedInterval k r)`. -/
def twistedPuncturedSubspace (F : Type*) [CommRing F] (k r : ℕ) (δ : F) : Submodule F F[X] :=
  Submodule.span F
    (((fun i : ℕ ↦ (Polynomial.X : F[X]) ^ i) '' ((Finset.range k).erase (k - r) : Set ℕ)) ∪
      {Polynomial.C ((-1 : F) ^ r * δ) * Polynomial.X ^ (k - r) + Polynomial.X ^ k})

theorem twistedPuncturedSubspace_def (F : Type*) [CommRing F] (k r : ℕ) (δ : F) :
    twistedPuncturedSubspace F k r δ =
      Submodule.span F
        (((fun i : ℕ ↦ (Polynomial.X : F[X]) ^ i) '' ((Finset.range k).erase (k - r) : Set ℕ)) ∪
          {Polynomial.C ((-1 : F) ^ r * δ) * Polynomial.X ^ (k - r) + Polynomial.X ^ k}) := (rfl)

/-- At `δ = 0` (`1 ≤ r ≤ k`), `twistedPuncturedSubspace F k r 0` equals
`monomialSpan F (puncturedInterval k r)`. -/
theorem twistedPuncturedSubspace_zero_eq_monomialSpan (F : Type*) [CommRing F] {k r : ℕ}
    (hr1 : 1 ≤ r) (hrk : r ≤ k) :
    twistedPuncturedSubspace F k r 0 = monomialSpan F (puncturedInterval k r) := by
  rw [twistedPuncturedSubspace_def, monomialSpan_def, puncturedInterval_def]
  simp only [mul_zero, Polynomial.C_0, zero_mul, zero_add]
  congr 1
  ext p
  simp only [Set.mem_union, Set.mem_image, Finset.mem_coe, Finset.mem_erase, Finset.mem_range,
    Set.mem_singleton_iff]
  constructor
  · rintro (⟨i, ⟨hi_ne, hi_lt⟩, rfl⟩ | rfl)
    · exact ⟨i, ⟨hi_ne, by omega⟩, rfl⟩
    · exact ⟨k, ⟨by omega, Nat.lt_succ_self k⟩, rfl⟩
  · rintro ⟨i, ⟨hi_ne, hi_lt⟩, rfl⟩
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hi_lt) with rfl | hlt
    · exact Or.inr rfl
    · exact Or.inl ⟨i, ⟨hi_ne, hlt⟩, rfl⟩

private def twistedBasisPoly (F : Type*) [CommRing F] (k r : ℕ) (δ : F) (i : Fin k) : F[X] :=
  if (i : ℕ) = k - r then
    Polynomial.C ((-1 : F) ^ r * δ) * Polynomial.X ^ (k - r) + Polynomial.X ^ k
  else
    Polynomial.X ^ (i : ℕ)

/-- For `1 ≤ r ≤ k` over a field `F`, `twistedPuncturedSubspace F k r δ` has dimension `k`. -/
theorem finrank_twistedPuncturedSubspace (F : Type*) [Field F] {k r : ℕ}
    (hr1 : 1 ≤ r) (hrk : r ≤ k) (δ : F) :
    Module.finrank F (twistedPuncturedSubspace F k r δ) = k := by
  have hli : LinearIndependent F (twistedBasisPoly F k r δ) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let i₀ : Fin k := ⟨k - r, by omega⟩
    have hc_i₀ : c i₀ = 0 := by
      have hck := congrArg (fun p : F[X] ↦ p.coeff k) hc
      rw [polynomial_coeff_sum, Polynomial.coeff_zero, Finset.sum_eq_single i₀] at hck
      · dsimp only [twistedBasisPoly, i₀] at hck
        have hne : k ≠ k - r := by omega
        rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), AddMonoidAlgebra.coeff_smul_apply,
          Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
          ite_eq_right_of_eq_false _ _ (eq_false hne), Polynomial.coeff_X_pow_self, zero_add,
          smul_eq_mul, mul_one] at hck
        exact hck
      · intro i _ hne
        dsimp only [twistedBasisPoly]
        have hne1 : (i : ℕ) ≠ k - r := Fin.ext_iff.not.mp hne
        have hne2 : k ≠ (i : ℕ) := by omega
        rw [ite_eq_right_of_eq_false _ _ (eq_false hne1), AddMonoidAlgebra.coeff_smul_apply,
          Polynomial.coeff_X_pow, ite_eq_right_of_eq_false _ _ (eq_false hne2), smul_eq_mul,
          mul_zero]
      · intro hi₀; exact (hi₀ (Finset.mem_univ i₀)).elim
    intro i
    by_cases hi : i = i₀
    · exact hi ▸ hc_i₀
    · have hci := congrArg (fun p : F[X] ↦ p.coeff (i : ℕ)) hc
      rw [polynomial_coeff_sum, Polynomial.coeff_zero, Finset.sum_eq_single i] at hci
      · dsimp only [twistedBasisPoly] at hci
        have hne1 : (i : ℕ) ≠ k - r := Fin.ext_iff.not.mp hi
        simpa [hne1] using hci
      · intro j _ hji
        by_cases hj0 : j = i₀
        · rw [hj0, hc_i₀, zero_smul, Polynomial.coeff_zero]
        · dsimp only [twistedBasisPoly]
          have hne1 : (j : ℕ) ≠ k - r := Fin.ext_iff.not.mp hj0
          have hne2 : (i : ℕ) ≠ (j : ℕ) := Fin.ext_iff.not.mp hji.symm
          rw [ite_eq_right_of_eq_false _ _ (eq_false hne1), AddMonoidAlgebra.coeff_smul_apply,
            Polynomial.coeff_X_pow, ite_eq_right_of_eq_false _ _ (eq_false hne2), smul_eq_mul,
            mul_zero]
      · intro hi_mem; exact (hi_mem (Finset.mem_univ i)).elim
  have hspan : Submodule.span F (Set.range (twistedBasisPoly F k r δ)) =
      twistedPuncturedSubspace F k r δ := by
    rw [twistedPuncturedSubspace_def]
    congr 1
    ext p
    simp only [Set.mem_range, Set.mem_union, Set.mem_image, Finset.mem_coe, Finset.mem_erase,
      Finset.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      dsimp only [twistedBasisPoly]
      split_ifs with h
      · exact Or.inr rfl
      · exact Or.inl ⟨i, ⟨h, i.2⟩, rfl⟩
    · rintro (⟨i, ⟨hi_ne, hi_lt⟩, rfl⟩ | rfl)
      · refine ⟨⟨i, hi_lt⟩, ?_⟩
        dsimp only [twistedBasisPoly]
        simp [hi_ne]
      · refine ⟨⟨k - r, by omega⟩, ?_⟩
        dsimp only [twistedBasisPoly]
        simp
  rw [← hspan, finrank_span_eq_card hli, Fintype.card_fin]

private lemma twistedPuncturedSubspace_props {F : Type*} [CommRing F] {k r : ℕ}
    (hr1 : 1 ≤ r) (hrk : r ≤ k) {δ : F} {f : F[X]} (hf : f ∈ twistedPuncturedSubspace F k r δ) :
    f.natDegree ≤ k ∧ f.coeff (k - r) = ((-1 : F) ^ r * δ) * f.coeff k := by
  rw [twistedPuncturedSubspace_def] at hf
  induction hf using Submodule.span_induction with
  | mem p hp =>
    rcases hp with ⟨i, hi, rfl⟩ | rfl
    · obtain ⟨hi_ne, hi_lt⟩ := Finset.mem_erase.mp hi
      have hi_k : i < k := Finset.mem_range.mp hi_lt
      refine ⟨(Polynomial.natDegree_X_pow_le i).trans hi_k.le, ?_⟩
      have hne1 : k - r ≠ i := hi_ne.symm
      have hne2 : k ≠ i := by omega
      dsimp only
      rw [Polynomial.coeff_X_pow, ite_eq_right_of_eq_false _ _ (eq_false hne1),
        Polynomial.coeff_X_pow, ite_eq_right_of_eq_false _ _ (eq_false hne2), mul_zero]
    · refine ⟨?_, ?_⟩
      · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (Polynomial.natDegree_X_pow_le k))
        exact (Polynomial.natDegree_C_mul_X_pow_le _ (k - r)).trans (Nat.sub_le k r)
      · have hne1 : k - r ≠ k := by omega
        have hne2 : k ≠ k - r := by omega
        rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
          ite_eq_left_of_eq_true _ _ (eq_true rfl), Polynomial.coeff_X_pow,
          ite_eq_right_of_eq_false _ _ (eq_false hne1), add_zero,
          Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
          ite_eq_right_of_eq_false _ _ (eq_false hne2), Polynomial.coeff_X_pow_self, zero_add,
          mul_one]
  | zero => simp
  | add p q _ _ ihp ihq =>
    refine ⟨(Polynomial.natDegree_add_le p q).trans (max_le ihp.1 ihq.1), ?_⟩
    rw [Polynomial.coeff_add, Polynomial.coeff_add, ihp.2, ihq.2, mul_add]
  | smul c p _ ihp =>
    refine ⟨(Polynomial.natDegree_smul_le c p).trans ihp.1, ?_⟩
    rw [AddMonoidAlgebra.coeff_smul_apply, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
      smul_eq_mul, ihp.2]
    ring

/-- **Twisted-RS MDS criterion** (`\label{sec:6}`, lines 900–902): for `3 ≤ k ≤ n / 2`,
`1 ≤ r ≤ k - 1`, `δ : F`, and `T : Finset F` of cardinality `n`, if `finsetEsymm A r ≠ δ` for every
`k`-element subset `A ⊆ T`, then `polySubspaceEvalCode (twistedPuncturedSubspace F k r δ)
(Subtype.val : T → F)` has dimension `k` and is MDS. -/
theorem isMDS_twistedPuncturedCode {F : Type*} [Field F] [DecidableEq F]
    {T : Finset F} {n k r : ℕ} (hk3 : 3 ≤ k) (hkn : k ≤ n / 2) (hr1 : 1 ≤ r)
    (hrk : r ≤ k - 1) (hT : T.card = n) (δ : F)
    (hesymm : ∀ A ∈ T.powersetCard k, finsetEsymm A r ≠ δ) :
    Module.finrank F (polySubspaceEvalCode (twistedPuncturedSubspace F k r δ)
      (Subtype.val : T → F)) = k ∧
      IsMDS (polySubspaceEvalCode (twistedPuncturedSubspace F k r δ) (Subtype.val : T → F)) := by
  have hk1 : 1 ≤ k := by omega
  have hkn' : k ≤ Fintype.card T := by rw [Fintype.card_coe, hT]; omega
  have hVdim : Module.finrank F (twistedPuncturedSubspace F k r δ) = k :=
    finrank_twistedPuncturedSubspace F hr1 (by omega) δ
  have hroots : ∀ f ∈ twistedPuncturedSubspace F k r δ, f ≠ 0 →
      (Finset.univ.filter fun a : T ↦ f.eval (a : F) = 0).card ≤ k - 1 := by
    intro f hfV hf0
    obtain ⟨hf_deg, hf_rel⟩ := twistedPuncturedSubspace_props hr1 (by omega) hfV
    exact card_filter_eval_le_of_twisted_props (by omega) δ hesymm hf_deg hf_rel hf0
  exact ⟨finrank_polySubspaceEvalCode_of_card_filter_eval_le hVdim hk1 hkn' hroots,
    isMDS_polySubspaceEvalCode_of_card_filter_eval_le hVdim hk1 hkn' hroots⟩

/-- **Twisted-RS non-RS MDS remark** (`\label{sec:6}`, lines 900–902): when `3 ≤ k ≤ n / 2`,
`1 ≤ r ≤ k - 1`, `T.card = n`, `∀ A ∈ T.powersetCard k, finsetEsymm A r ≠ δ`, and the Schur square
of `C = polySubspaceEvalCode (twistedPuncturedSubspace F k r δ) (Subtype.val : T → F)` has
dimension at least `2 * k`, `C` is an `[n, k]` non-Reed–Solomon MDS code. -/
theorem remark_twisted_rs {F : Type*} [Field F] [DecidableEq F]
    {T : Finset F} {n k r : ℕ} (hk3 : 3 ≤ k) (hkn : k ≤ n / 2) (hr1 : 1 ≤ r)
    (hrk : r ≤ k - 1) (hT : T.card = n) (δ : F)
    (hesymm : ∀ A ∈ T.powersetCard k, finsetEsymm A r ≠ δ)
    (hsq : 2 * k ≤ Module.finrank F
      ↥((polySubspaceEvalCode (twistedPuncturedSubspace F k r δ) (Subtype.val : T → F)) ^ 2)) :
    Module.finrank F (polySubspaceEvalCode (twistedPuncturedSubspace F k r δ)
      (Subtype.val : T → F)) = k ∧
      IsMDS (polySubspaceEvalCode (twistedPuncturedSubspace F k r δ) (Subtype.val : T → F)) ∧
      ¬ IsEquivalentReedSolomon
        (polySubspaceEvalCode (twistedPuncturedSubspace F k r δ) (Subtype.val : T → F)) := by
  obtain ⟨hdim, hMDS⟩ := isMDS_twistedPuncturedCode hk3 hkn hr1 hrk hT δ hesymm
  have hdim_le : Module.finrank F (polySubspaceEvalCode (twistedPuncturedSubspace F k r δ)
      (Subtype.val : T → F)) ≤ Fintype.card T / 2 := by
    rw [hdim, Fintype.card_coe, hT]; exact hkn
  exact ⟨hdim, hMDS,
    not_isEquivalentReedSolomon_of_isMDS_of_two_mul_finrank_le_sq hMDS hdim_le (hdim.symm ▸ hsq)⟩

/-! ### Concrete Intended-Domain Joint Non-Vacuity Witnesses -/

private lemma finsetEsymm_triple_one {R : Type*} [DecidableEq R] [CommSemiring R]
    {a b c : R} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    finsetEsymm ({a, b, c} : Finset R) 1 = a + b + c := by
  rw [finsetEsymm_one, Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc, add_assoc]

private lemma finsetEsymm_triple_two {R : Type*} [DecidableEq R] [CommSemiring R]
    {a b c : R} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    finsetEsymm ({a, b, c} : Finset R) 2 = a * b + a * c + b * c := by
  have ha : a ∉ ({b, c} : Finset R) := by simp [hab, hac]
  rw [finsetEsymm_insert_of_notMem ha (by decide) (Finset.card_pair hbc),
    finsetEsymm_one, Finset.prod_pair hbc, Finset.sum_pair hbc]
  ring

private def gf16CapVecs : Finset (Fin 4 → ZMod 2) :=
  Finset.univ.filter fun v ↦
    let w := (Finset.univ.filter fun i ↦ v i ≠ 0).card
    w = 0 ∨ w = 1 ∨ w = 3

private lemma card_gf16CapVecs : gf16CapVecs.card = 9 := by decide

private lemma gf16CapVecs_three_sum_ne_zero :
    ∀ u ∈ gf16CapVecs, ∀ v ∈ gf16CapVecs, ∀ w ∈ gf16CapVecs,
      u ≠ v → u ≠ w → v ≠ w → u + v + w ≠ 0 := by decide

/-- **Concrete `[6, 3, 4]_{13}` witness** (`Corollary 4.4` / `Proposition 6.1` at `r = 1`): over
`ZMod 13`, `T = {0, 1, 2, 3, 4, 5}` yields a `[6, 3, 4]` non-Reed–Solomon MDS code for
`puncturedInterval 3 1 = {0, 1, 3}`. -/
theorem witness_corollary_4_4_zmod_thirteen :
    let T : Finset (ZMod 13) := {0, 1, 2, 3, 4, 5}
    T.card = 6 ∧
      Module.finrank (ZMod 13) (finsetMonomialEvalCode T (puncturedInterval 3 1)) = 3 ∧
      IsMDS (finsetMonomialEvalCode T (puncturedInterval 3 1)) ∧
      ¬ IsEquivalentReedSolomon (finsetMonomialEvalCode T (puncturedInterval 3 1)) := by
  intro T
  let v : Fin 6 → ZMod 13 := fun i ↦ (i.1 : ZMod 13)
  have hv_inj : Function.Injective v := by decide
  have hT_eq : T = Finset.univ.image v := by decide
  have hT : T.card = 6 := by decide
  have hesymm : ∀ A ∈ T.powersetCard 3, finsetEsymm A 1 ≠ 0 := by
    rw [hT_eq]
    refine forall_powersetCard_three_of_fin6 hv_inj _ fun i j l hij hjl ↦ ?_
    rw [finsetEsymm_triple_one (hv_inj.ne hij.ne) (hv_inj.ne (hij.trans hjl).ne)
      (hv_inj.ne hjl.ne)]
    revert i j l; decide
  have hsq : 2 * 3 < 6 ∨ (2 ≤ 1 ∧ 1 ≤ 3 - 2) ∨ (1 = 1 ∧ ∑ a ∈ T, a ≠ 0) ∨
      (1 = 3 - 1 ∧ finsetEsymm T (2 * 3 - 1) ≠ 0) :=
    Or.inr (Or.inr (Or.inl ⟨rfl, by decide⟩))
  exact ⟨hT, proposition_6_1 (by decide) (by decide) (by decide) (by decide) hT hesymm hsq⟩

/-- **Concrete `[6, 3, 4]_{17}` witness** (`Proposition 6.1` at `r = 2`): over `ZMod 17`,
`T = {0, 1, 2, 3, 4, 7}` avoids `e_2(A) = 0` on all `3`-subsets `A ⊆ T` and yields a `[6, 3, 4]`
non-Reed–Solomon MDS code for `puncturedInterval 3 2 = {0, 2, 3}`. -/
theorem witness_corollary_6_2_zmod_seventeen :
    let T : Finset (ZMod 17) := {0, 1, 2, 3, 4, 7}
    T.card = 6 ∧
      Module.finrank (ZMod 17) (finsetMonomialEvalCode T (puncturedInterval 3 2)) = 3 ∧
      IsMDS (finsetMonomialEvalCode T (puncturedInterval 3 2)) ∧
      ¬ IsEquivalentReedSolomon (finsetMonomialEvalCode T (puncturedInterval 3 2)) := by
  intro T
  let v : Fin 6 → ZMod 17 := ![0, 1, 2, 3, 4, 7]
  have hv_inj : Function.Injective v := by decide
  have hT_eq : T = Finset.univ.image v := by decide
  have hT : T.card = 6 := by decide
  have hesymm : ∀ A ∈ T.powersetCard 3, finsetEsymm A 2 ≠ 0 := by
    rw [hT_eq]
    refine forall_powersetCard_three_of_fin6 hv_inj _ fun i j l hij hjl ↦ ?_
    rw [finsetEsymm_triple_two (hv_inj.ne hij.ne) (hv_inj.ne (hij.trans hjl).ne)
      (hv_inj.ne hjl.ne)]
    revert i j l; decide
  have hsq : 2 * 3 < 6 ∨ (2 ≤ 2 ∧ 2 ≤ 3 - 2) ∨ (2 = 1 ∧ ∑ a ∈ T, a ≠ 0) ∨
      (2 = 3 - 1 ∧ finsetEsymm T (2 * 3 - 1) ≠ 0) := by
    refine Or.inr (Or.inr (Or.inr ⟨rfl, ?_⟩))
    have hT_range : T = insert (7 : ZMod 17) {0, 1, 2, 3, 4} := by decide
    rw [hT_range, finsetEsymm_insert_of_notMem (by decide) (by decide) (by decide)]
    have hprod0 : ∏ a ∈ ({0, 1, 2, 3, 4} : Finset (ZMod 17)), a = 0 := by decide
    have hes4 : finsetEsymm ({0, 1, 2, 3, 4} : Finset (ZMod 17)) 4 = 24 := by
      have h0 : ({0, 1, 2, 3, 4} : Finset (ZMod 17)) = insert 0 {1, 2, 3, 4} := by decide
      rw [h0, finsetEsymm_insert_of_notMem (by decide) (by decide) (by decide)]
      have hp : ∏ a ∈ ({1, 2, 3, 4} : Finset (ZMod 17)), a = 24 := by decide
      rw [hp]; ring
    rw [hprod0, hes4]; decide
  exact ⟨hT, proposition_6_1 (by decide) (by decide) (by decide) (by decide) hT hesymm hsq⟩

/-- **Direct instantiation of `corollary_6_2` and `main_theorem_3`** over `ZMod 163`: for `p = 163`,
`m = 1`, `n = 6`, `k = 3`, `r = 2`, `B = 6`, `(6 * 3) ^ 2 = 324 ≤ 2! * 163 = 326`, yielding an
explicit `[6, 3, 4]_{163}` non-Reed–Solomon MDS code. -/
theorem witness_corollary_6_2_zmod_163 :
    ∃ T : Finset (ZMod 163), T.card = 6 ∧
      Module.finrank (ZMod 163) (finsetMonomialEvalCode T (puncturedInterval 3 2)) = 3 ∧
      IsMDS (finsetMonomialEvalCode T (puncturedInterval 3 2)) ∧
      ¬ IsEquivalentReedSolomon (finsetMonomialEvalCode T (puncturedInterval 3 2)) := by
  have hcard : Fintype.card (ZMod 163) = 163 ^ 1 := by simp
  exact main_theorem_3 (p := 163) (m := 1) (n := 6) (k := 3) (r := 2) (B := 6)
    hcard (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (Or.inl ⟨rfl, by decide⟩)

/-- **Concrete `[9, 3, 7]_{16}` witness over `GF(16)`** (`Theorem 4.14`): over any finite field
`F` of cardinality `2 ^ 4 = 16`, the `9`-element affine cap `{0} ∪ {e_i} ∪ {1 + e_i}` (zero plus
vectors of Hamming weight `1` or `3` in a `ZMod 2`-basis) has no three distinct elements summing
to `0`, yielding a `[9, 3, 7]` non-Reed–Solomon MDS code for `puncturedInterval 3 1 = {0, 1, 3}`. -/
theorem witness_theorem_4_14_gf16 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hcard : Fintype.card F = 2 ^ 4) :
    ∃ T : Finset F, T.card = 9 ∧
      Module.finrank F (finsetMonomialEvalCode T (puncturedInterval 3 1)) = 3 ∧
      IsMDS (finsetMonomialEvalCode T (puncturedInterval 3 1)) ∧
      ¬ IsEquivalentReedSolomon (finsetMonomialEvalCode T (puncturedInterval 3 1)) := by
  have hchar2 : CharP F 2 := charP_of_card_eq_prime_pow hcard (by decide)
  let _ : CharP F 2 := hchar2
  let _ : Algebra (ZMod 2) F := ZMod.algebra F 2
  let pb : PowerBasis (ZMod 2) F := Field.powerBasisOfFiniteOfSeparable (ZMod 2) F
  have hpdim : pb.dim = 4 := by
    have hcard_pb : Fintype.card F = 2 ^ pb.dim := by
      rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := F), ZMod.card, pb.finrank]
    exact Nat.pow_right_injective (by decide : 1 < 2) (hcard_pb.symm.trans hcard)
  let b : Module.Basis (Fin 4) (ZMod 2) F := pb.basis.reindex (finCongr hpdim)
  let T : Finset F := gf16CapVecs.image b.equivFun.symm
  have hT_card : T.card = 9 := by
    rw [Finset.card_image_of_injective gf16CapVecs b.equivFun.symm.injective, card_gf16CapVecs]
  have hesymm : ∀ A ∈ T.powersetCard 3, finsetEsymm A 1 ≠ 0 := by
    intro A hA
    obtain ⟨hAT, hAcard⟩ := Finset.mem_powersetCard.mp hA
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hAcard
    have hxT : x ∈ T := hAT (by simp)
    have hyT : y ∈ T := hAT (by simp)
    have hzT : z ∈ T := hAT (by simp)
    obtain ⟨u, huC, rfl⟩ := Finset.mem_image.mp hxT
    obtain ⟨v, hvC, rfl⟩ := Finset.mem_image.mp hyT
    obtain ⟨w, hwC, rfl⟩ := Finset.mem_image.mp hzT
    rw [finsetEsymm_triple_one hxy hxz hyz, ← map_add, ← map_add]
    intro h0
    have huvw : u + v + w = 0 :=
      b.equivFun.symm.injective (h0.trans (map_zero b.equivFun.symm).symm)
    exact gf16CapVecs_three_sum_ne_zero u huC v hvC w hwC
      (fun h ↦ hxy (congrArg b.equivFun.symm h))
      (fun h ↦ hxz (congrArg b.equivFun.symm h))
      (fun h ↦ hyz (congrArg b.equivFun.symm h)) huvw
  exact ⟨T, hT_card, proposition_6_1 (by decide) (by decide) (by decide) (by decide)
    hT_card hesymm (Or.inl (by decide))⟩

/-- **Concrete `[6, 3, 4]_{11}` twisted-RS MDS witness** (`isMDS_twistedPuncturedCode`,
`δ = 2 ≠ 0`): over `ZMod 11`, every `3`-element subset `A ⊆ {0, 1, 2, 3, 4, 5}` has
`finsetEsymm A 1 ≠ 2`, so `polySubspaceEvalCode (twistedPuncturedSubspace (ZMod 11) 3 1 2)
Subtype.val` is a `[6, 3, 4]` twisted MDS code. -/
theorem witness_twisted_rs_zmod_eleven :
    let T : Finset (ZMod 11) := {0, 1, 2, 3, 4, 5}
    T.card = 6 ∧
      Module.finrank (ZMod 11)
        (polySubspaceEvalCode (twistedPuncturedSubspace (ZMod 11) 3 1 (2 : ZMod 11))
          (Subtype.val : T → ZMod 11)) = 3 ∧
      IsMDS (polySubspaceEvalCode (twistedPuncturedSubspace (ZMod 11) 3 1 (2 : ZMod 11))
        (Subtype.val : T → ZMod 11)) := by
  intro T
  let v : Fin 6 → ZMod 11 := fun i ↦ (i.1 : ZMod 11)
  have hv_inj : Function.Injective v := by decide
  have hT_eq : T = Finset.univ.image v := by decide
  have hT : T.card = 6 := by decide
  have hesymm : ∀ A ∈ T.powersetCard 3, finsetEsymm A 1 ≠ (2 : ZMod 11) := by
    rw [hT_eq]
    refine forall_powersetCard_three_of_fin6 hv_inj _ fun i j l hij hjl ↦ ?_
    rw [finsetEsymm_triple_one (hv_inj.ne hij.ne) (hv_inj.ne (hij.trans hjl).ne)
      (hv_inj.ne hjl.ne)]
    revert i j l; decide
  exact ⟨hT, isMDS_twistedPuncturedCode (by decide) (by decide) (by decide) (by decide) hT 2 hesymm⟩

end TwistedRSAndWitnesses

end Papers.arxiv_2411_14779
