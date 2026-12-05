module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shilei Fan, Mamateli Kadir, Peishan Li,
   "The structure of tiles in $\mathbb{Z}_{p^n}\times \mathbb{Z}_q$ and $\mathbb{Z}_{p^n}\times
   \mathbb{Z}_p$", arXiv:2411.02696, https://arxiv.org/abs/2411.02696v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_02696.PHomogeneous
public import Papers.arxiv_2411_02696.Preliminaries
public import PaperLib.Combinatorics.IntegerTiling.StandardSet
public import PaperLib.Combinatorics.IntegerTiling.Tijdeman

import PaperLib.RingTheory.RootsOfUnity.VanishingSum
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Coven–Meyerowitz Conditions and Cyclic Tiling Structure in $\mathbb{Z}/(p^n q)\mathbb{Z}$

This module formalizes Section 3.1 and the opening structure lemma and Chinese remainder bridge
of Section 3.2 of Fan–Kadir–Li (2024), `arXiv:2411.02696v1`, under standard Lean axioms only:

* **General-$N$ cyclotomic plane weight divisibility**:
  `pow_card_filter_dvd_sum_plane_general` and `pow_card_dvd_sum_of_cyclotomic_dvd_general`.
* **Mask polynomial zero-set and cyclotomic lemmas (`\label{lem5.1}`, Shi Lemma 2.4)**:
  `aeval_primRoot_setMaskPoly_eq_zero_iff_mem_zmodZeroSet`,
  `aeval_primRoot_setMaskPoly_unit_iff`, `aeval_primRoot_pow_setMaskPoly_iff_cyclotomic_dvd`,
  `pow_card_dvd_card_of_prime_pow_zero`, and `pow_card_image_dvd_card_of_prime_pow_zero`.
* **Coven–Meyerowitz `(T1)` and `(T2)` criteria (`\cite{CM99}`)**:
  `exists_isTilingPair_of_satisfiesT1_of_satisfiesT2`, `IsTilingPair.satisfiesT1`,
  `IsTilingPair.satisfiesT2_of_card_primeFactors_le_two`, and
  `isTilingPair_zmod_primePowMulPrime_satisfiesT1_satisfiesT2`.
* **Cardinality and branch-level partition in $\mathbb{Z}/(p^n q)\mathbb{Z}$**:
  `zmod_primePowMulPrime_tiling_card_and_branchSet`.
* **Chinese remainder equivalence bridge to
  $\mathbb{Z}/p^n\mathbb{Z} \times \mathbb{Z}/q\mathbb{Z}$**:
  `crtEquiv`, `isTilingPair_map_crtEquiv_iff`, `mem_prodZeroSet_map_crtEquiv_iff`, and
  `prodBranchSet_map_crtEquiv`.

* **Notation note**: `\label{lem5.1}`(3) at `p-homogenous1105arxiv.tex:744` writes
  `p^d ∈ \Z_N`, formalized here as `d ∈ Finset.Icc 1 (N.factorization p)` (`p ^ d ∣ N`).
-/

public section

namespace Papers.arxiv_2411_02696

open Polynomial
open scoped BigOperators Pointwise

section GeneralPlaneWeightDivisibility

private lemma plane_eq_biUnion_succ_general {N p γ : ℕ} [NeZero N] (hp : p.Prime)
    (x : ZMod N) :
    ZMod.plane p γ x =
      (Finset.range p).biUnion fun j ↦
        ZMod.plane p (γ + 1) (x + ((j * p ^ γ : ℕ) : ZMod N)) := by
  ext a
  simp only [Finset.mem_biUnion, Finset.mem_range, ZMod.mem_plane_iff]
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun ⟨j, _, y, hy⟩ ↦ ?_⟩
  · refine ⟨y.val % p, Nat.mod_lt _ hp.pos, (y.val / p : ZMod N), ?_⟩
    have hy_decomp : y = ((y.val % p : ℕ) : ZMod N) +
        (p : ZMod N) * ((y.val / p : ℕ) : ZMod N) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val y, ← Nat.mod_add_div y.val p]
      push_cast; rfl
    rw [hy]; nth_rw 1 [hy_decomp]; push_cast; rw [pow_succ']; ring
  · refine ⟨(j : ZMod N) + (p : ZMod N) * y, ?_⟩
    rw [hy]; push_cast; rw [pow_succ']; ring

private lemma pairwiseDisjoint_plane_succ_general {N p γ : ℕ} [NeZero N] (hp : p.Prime)
    (hγ : γ < N.factorization p) (x : ZMod N) :
    Set.PairwiseDisjoint (Finset.range p : Set ℕ) fun j ↦
      ZMod.plane p (γ + 1) (x + ((j * p ^ γ : ℕ) : ZMod N)) := by
  have : NeZero (p ^ (γ + 1)) := ⟨pow_ne_zero (γ + 1) hp.ne_zero⟩
  have hdiv_g1 : p ^ (γ + 1) ∣ N :=
    (pow_dvd_pow p (Nat.succ_le_of_lt hγ)).trans (Nat.ordProj_dvd N p)
  intro j₁ hj₁ j₂ hj₂ hne
  rw [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
  rw [Function.onFun, Finset.disjoint_left]
  intro a ha₁ ha₂
  rw [ZMod.plane_def, ZMod.mem_grid_iff_mod_eq hdiv_g1] at ha₁ ha₂
  have hcast : ((j₁ * p ^ γ : ℕ) : ZMod (p ^ (γ + 1))) =
      ((j₂ * p ^ γ : ℕ) : ZMod (p ^ (γ + 1))) := by
    have hz : ((x + ((j₁ * p ^ γ : ℕ) : ZMod N)).val : ZMod (p ^ (γ + 1))) =
        ((x + ((j₂ * p ^ γ : ℕ) : ZMod N)).val : ZMod (p ^ (γ + 1))) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr (ha₁.symm.trans ha₂)
    rw [ZMod.natCast_val_eq_castHom hdiv_g1, ZMod.natCast_val_eq_castHom hdiv_g1,
      map_add, map_add, map_natCast, map_natCast] at hz
    exact add_left_cancel hz
  have hv := congrArg ZMod.val hcast
  have hlt : ∀ j < p, j * p ^ γ < p ^ (γ + 1) := fun j hj ↦ by
    calc j * p ^ γ < p * p ^ γ := Nat.mul_lt_mul_of_pos_right hj (pow_pos hp.pos γ)
      _ = p ^ (γ + 1) := (pow_succ' p γ).symm
  rw [ZMod.val_natCast_of_lt (hlt j₁ hj₁), ZMod.val_natCast_of_lt (hlt j₂ hj₂)] at hv
  exact hne (Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos γ) hv)

/-- General-$N$ plane weight divisibility: for any weight `w : ZMod N → ℤ`, prime `p`, and
`S ⊆ Finset.Icc 1 (N.factorization p)` such that `Φ_{p^α} ∣ maskPoly w` for all `α ∈ S`,
every level-`γ` plane sum (`γ ≤ N.factorization p`) is divisible by
`(p : ℤ) ^ (S.filter (γ < ·)).card`. -/
theorem pow_card_filter_dvd_sum_plane_general {N p : ℕ} [NeZero N] (hp : p.Prime)
    (w : ZMod N → ℤ) {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 (N.factorization p))
    (hdvd : ∀ α ∈ S, Polynomial.cyclotomic (p ^ α) ℤ ∣ ZMod.maskPoly w) :
    ∀ γ ≤ N.factorization p, ∀ x : ZMod N,
      (p : ℤ) ^ (S.filter (γ < ·)).card ∣ ∑ a ∈ ZMod.plane p γ x, w a := by
  set n := N.factorization p
  have hstep : ∀ m ≤ n, ∀ x : ZMod N,
      (p : ℤ) ^ (S.filter (n - m < ·)).card ∣ ∑ a ∈ ZMod.plane p (n - m) x, w a := by
    intro m
    induction m with
    | zero =>
      intro _ x
      have hemp : S.filter (n - 0 < ·) = ∅ := by
        ext α
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        intro hmem
        have := (Finset.mem_Icc.mp (hS hmem.1)).2
        lia
      rw [hemp, Finset.card_empty, pow_zero]
      exact one_dvd _
    | succ m ih =>
      intro hm x
      have hm_le : m ≤ n := Nat.le_of_succ_le hm
      let γ := n - (m + 1)
      have hγ_lt : γ < n := by lia
      have hγ_succ : γ + 1 = n - m := by lia
      by_cases hmem : γ + 1 ∈ S
      · have hfilt : S.filter (γ < ·) = insert (γ + 1) (S.filter (γ + 1 < ·)) := by
          ext α
          simp only [Finset.mem_filter, Finset.mem_insert]
          lia
        rw [hfilt, Finset.card_insert_of_notMem (by simp), pow_succ']
        have hdiv : p ^ (γ + 1) ∣ N :=
          (pow_dvd_pow p (by lia)).trans (Nat.ordProj_dvd N p)
        have hcyc := (ZMod.cyclotomic_prime_pow_dvd_maskPoly_iff (α := γ + 1) hp (by lia)
          hdiv w).mp (hdvd (γ + 1) hmem) x
        rw [Nat.add_sub_cancel] at hcyc
        rw [← hcyc]
        have hih := ih hm_le x
        rw [← hγ_succ] at hih
        exact mul_dvd_mul_left (p : ℤ) hih
      · have hfilt : S.filter (γ < ·) = S.filter (γ + 1 < ·) := by
          ext α
          simp only [Finset.mem_filter]
          refine ⟨fun ⟨hα, hgt⟩ ↦ ⟨hα, ?_⟩, fun ⟨hα, hlt⟩ ↦ ⟨hα, by lia⟩⟩
          rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with h_eq | hlt
          · rw [← h_eq] at hα
            exact absurd hα hmem
          · exact hlt
        change (p : ℤ) ^ (S.filter (γ < ·)).card ∣ ∑ a ∈ ZMod.plane p γ x, w a
        rw [hfilt, plane_eq_biUnion_succ_general hp x,
          Finset.sum_biUnion (pairwiseDisjoint_plane_succ_general hp hγ_lt x)]
        refine Finset.dvd_sum fun j _ ↦ ?_
        have hih := ih hm_le (x + ((j * p ^ γ : ℕ) : ZMod N))
        rwa [← hγ_succ] at hih
  intro γ hγ x
  have hres := hstep (n - γ) (Nat.sub_le n γ) x
  rwa [Nat.sub_sub_self hγ] at hres

/-- Total weight divisibility in `ZMod N`: under the hypotheses of
`pow_card_filter_dvd_sum_plane_general`, `(p : ℤ) ^ S.card ∣ ∑ a : ZMod N, w a`. -/
theorem pow_card_dvd_sum_of_cyclotomic_dvd_general {N p : ℕ} [NeZero N] (hp : p.Prime)
    (w : ZMod N → ℤ) {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 (N.factorization p))
    (hdvd : ∀ α ∈ S, Polynomial.cyclotomic (p ^ α) ℤ ∣ ZMod.maskPoly w) :
    (p : ℤ) ^ S.card ∣ ∑ a : ZMod N, w a := by
  have h0 := pow_card_filter_dvd_sum_plane_general hp w hS hdvd 0 (Nat.zero_le _) 0
  have hfilt : S.filter (0 < ·) = S := by
    ext α
    simp only [Finset.mem_filter, and_iff_left_iff_imp]
    exact fun hα ↦ (Finset.mem_Icc.mp (hS hα)).1
  rwa [hfilt, ZMod.plane_zero] at h0

end GeneralPlaneWeightDivisibility

section MaskPolyZeroSet

private lemma zmodAddEquiv_intCast_apply {N : ℕ} [NeZero N] (u v : ℤ) :
    AddChar.zmodAddEquiv (u : ZMod N) (v : ZMod N) =
      Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) * (v : ℂ) / (N : ℂ)) := by
  rw [AddChar.zmodAddEquiv_apply]
  change ((AddChar.zmod N (u : ZMod N) (v : ZMod N) : Circle) : ℂ) = _
  rw [AddChar.zmod_intCast N u v, Circle.coe_exp]
  congr 1
  push_cast
  ring

private lemma primRootExp_pow_val_eq_zmodAddEquiv {N : ℕ} [NeZero N] (a x : ZMod N) :
    (primRootExp N ^ a.val) ^ x.val = AddChar.zmodAddEquiv a x := by
  have ha : (a.val : ZMod N) = a := ZMod.natCast_zmod_val a
  have hx : (x.val : ZMod N) = x := ZMod.natCast_zmod_val x
  conv_rhs => rw [← ha, ← hx]
  rw [← Int.cast_natCast (R := ZMod N) a.val, ← Int.cast_natCast (R := ZMod N) x.val,
    zmodAddEquiv_intCast_apply, primRootExp_def, ← pow_mul, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- Evaluating the mask polynomial `ZMod.setMaskPoly A` at `primRootExp N ^ a.val` matches
`indicatorFourier A (AddChar.zmodAddEquiv a)`. -/
theorem aeval_primRoot_setMaskPoly_eq_indicatorFourier {N : ℕ} [NeZero N]
    (A : Finset (ZMod N)) (a : ZMod N) :
    Polynomial.aeval (primRootExp N ^ a.val) (ZMod.setMaskPoly A) =
      indicatorFourier A (AddChar.zmodAddEquiv a) := by
  rw [ZMod.setMaskPoly_def, map_sum, indicatorFourier_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [map_pow, Polynomial.aeval_X, primRootExp_pow_val_eq_zmodAddEquiv]

/-- Equivalence between vanishing of `ZMod.setMaskPoly A` at `primRootExp N ^ a.val` and
membership `a ∈ zmodZeroSet A`. -/
theorem aeval_primRoot_setMaskPoly_eq_zero_iff_mem_zmodZeroSet {N : ℕ} [NeZero N]
    (A : Finset (ZMod N)) (a : ZMod N) :
    Polynomial.aeval (primRootExp N ^ a.val) (ZMod.setMaskPoly A) = 0 ↔ a ∈ zmodZeroSet A := by
  rw [aeval_primRoot_setMaskPoly_eq_indicatorFourier, mem_zmodZeroSet_iff]

/-- Unit invariance of mask polynomial vanishing: for any `a : ZMod N` and unit `g : (ZMod N)ˣ`,
`A(ω_N^a) = 0` if and only if `A(ω_N^{ag}) = 0`. -/
theorem aeval_primRoot_setMaskPoly_unit_iff {N : ℕ} [NeZero N]
    (A : Finset (ZMod N)) (a : ZMod N) (g : (ZMod N)ˣ) :
    Polynomial.aeval (primRootExp N ^ a.val) (ZMod.setMaskPoly A) = 0 ↔
      Polynomial.aeval (primRootExp N ^ (a * (g : ZMod N)).val) (ZMod.setMaskPoly A) = 0 := by
  rw [aeval_primRoot_setMaskPoly_eq_zero_iff_mem_zmodZeroSet,
    aeval_primRoot_setMaskPoly_eq_zero_iff_mem_zmodZeroSet, zmodZeroSet_unit_mul_iff]

/-- Cyclotomic divisibility characterization at divisor powers: for `d ∣ N` (`N ≠ 0`),
`A(ω_N^d) = 0` if and only if `Φ_{N / d}(X) ∣ setMaskPoly A`. -/
theorem aeval_primRoot_pow_setMaskPoly_iff_cyclotomic_dvd {N d : ℕ} [NeZero N]
    (hd : d ∣ N) (A : Finset (ZMod N)) :
    Polynomial.aeval (primRootExp N ^ d) (ZMod.setMaskPoly A) = 0 ↔
      Polynomial.cyclotomic (N / d) ℤ ∣ ZMod.setMaskPoly A := by
  have hN : N ≠ 0 := NeZero.ne N
  have hdiv_ne : N / d ≠ 0 := by
    intro h0
    have hmul := Nat.mul_div_cancel' hd
    rw [h0, mul_zero] at hmul
    exact hN hmul.symm
  have hζ : IsPrimitiveRoot (primRootExp N) N := by
    rw [primRootExp_def]
    exact Complex.isPrimitiveRoot_exp N hN
  have hζd : IsPrimitiveRoot (primRootExp N ^ d) (N / d) :=
    hζ.pow (NeZero.pos N) (Nat.mul_div_cancel' hd).symm
  exact hζd.aeval_eq_zero_iff_cyclotomic_int_dvd hdiv_ne (ZMod.setMaskPoly A)

/-- Prime-power zero-count divisibility: for a prime `p` and `A : Finset (ZMod N)`, if `S` is the
set of `d ∈ Finset.Icc 1 (N.factorization p)` where `A(ω_N^{N / p ^ d}) = 0`, then
`p ^ S.card ∣ A.card`. -/
theorem pow_card_dvd_card_of_prime_pow_zero {N p : ℕ} [NeZero N] (hp : p.Prime)
    (A : Finset (ZMod N)) :
    p ^ ((Finset.Icc 1 (N.factorization p)).filter fun d ↦
      Polynomial.aeval (primRootExp N ^ (N / p ^ d)) (ZMod.setMaskPoly A) = 0).card ∣
        A.card := by
  let S := (Finset.Icc 1 (N.factorization p)).filter fun d ↦
    Polynomial.aeval (primRootExp N ^ (N / p ^ d)) (ZMod.setMaskPoly A) = 0
  have hdvd : ∀ d ∈ S, Polynomial.cyclotomic (p ^ d) ℤ ∣ ZMod.maskPoly (ZMod.setWeight A) := by
    intro d hd
    rw [← ZMod.setMaskPoly_eq_maskPoly]
    have hd_icc := (Finset.mem_filter.mp hd).1
    have hd_zero := (Finset.mem_filter.mp hd).2
    have hpd : p ^ d ∣ N :=
      (pow_dvd_pow p (Finset.mem_Icc.mp hd_icc).2).trans (Nat.ordProj_dvd N p)
    have hndiv : N / (N / p ^ d) = p ^ d := Nat.div_div_self hpd (NeZero.ne N)
    rw [← hndiv]
    exact (aeval_primRoot_pow_setMaskPoly_iff_cyclotomic_dvd (Nat.div_dvd_of_dvd hpd) A).mp hd_zero
  have hsum_dvd := pow_card_dvd_sum_of_cyclotomic_dvd_general hp (ZMod.setWeight A)
    (Finset.filter_subset _ _) hdvd
  have hsum_eq : ∑ a : ZMod N, ZMod.setWeight A a = (A.card : ℤ) := by
    simp [ZMod.setWeight_apply, Finset.sum_ite_mem]
  rw [hsum_eq, ← Nat.cast_pow, Int.ofNat_dvd] at hsum_dvd
  exact hsum_dvd

/-- `ZMod N`-image formulation of prime-power zero-count divisibility matching
`{p ^ d ∈ ZMod N : A(ω_N^{N / p ^ d}) = 0}`. -/
theorem pow_card_image_dvd_card_of_prime_pow_zero {N p : ℕ} [NeZero N] (hp : p.Prime)
    (A : Finset (ZMod N)) :
    p ^ (((Finset.Icc 1 (N.factorization p)).filter fun d ↦
      Polynomial.aeval (primRootExp N ^ (N / p ^ d)) (ZMod.setMaskPoly A) = 0).image
        fun d ↦ ((p ^ d : ℕ) : ZMod N)).card ∣ A.card := by
  exact (pow_dvd_pow p Finset.card_image_le).trans (pow_card_dvd_card_of_prime_pow_zero hp A)

end MaskPolyZeroSet

section CovenMeyerowitzCriteria

/-- Coven–Meyerowitz sufficiency: if `Ω ⊆ ZMod N` (`N ≠ 0`) satisfies `(T1)` and `(T2)`, then
`Ω` tiles `ZMod N` with a complement `T`. -/
theorem exists_isTilingPair_of_satisfiesT1_of_satisfiesT2 {N : ℕ} [NeZero N]
    {Ω : Finset (ZMod N)} (hT1 : ZMod.SatisfiesT1 Ω) (hT2 : ZMod.SatisfiesT2 Ω) :
    ∃ T : Finset (ZMod N), IsTilingPair Ω T :=
  ⟨ZMod.complementStandardSet Ω,
    isTilingPair_zmod_iff.mpr
      (ZMod.isTiling_complementStandardSet_of_satisfiesT1_of_satisfiesT2 hT1 hT2)⟩

/-- Every cyclic tile `Ω` in `ZMod N` (`N ≠ 0`) satisfies condition `(T1)`. -/
theorem IsTilingPair.satisfiesT1 {N : ℕ} [NeZero N] {Ω T : Finset (ZMod N)}
    (h : IsTilingPair Ω T) : ZMod.SatisfiesT1 Ω :=
  (isTilingPair_zmod_iff.mp h).satisfiesT1_left

/-- Every cyclic tile `Ω` in `ZMod N` (`N ≠ 0`) whose cardinality has at most two prime factors
satisfies condition `(T2)`. -/
theorem IsTilingPair.satisfiesT2_of_card_primeFactors_le_two {N : ℕ} [NeZero N]
    {Ω T : Finset (ZMod N)} (h : IsTilingPair Ω T) (hcard : Ω.card.primeFactors.card ≤ 2) :
    ZMod.SatisfiesT2 Ω :=
  (isTilingPair_zmod_iff.mp h).satisfiesT2_of_card_primeFactors_le_two hcard

/-- Any tile `Ω` in `ZMod (p ^ n * q)` (for distinct primes `p, q`) satisfies both `(T1)` and
`(T2)`. -/
theorem isTilingPair_zmod_primePowMulPrime_satisfiesT1_satisfiesT2 {p n q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {Ω T : Finset (ZMod (p ^ n * q))} (h : IsTilingPair Ω T) :
    ZMod.SatisfiesT1 Ω ∧ ZMod.SatisfiesT2 Ω := by
  have : NeZero (p ^ n * q) := ⟨mul_ne_zero (pow_ne_zero n hp.ne_zero) hq.ne_zero⟩
  have hT1 : ZMod.SatisfiesT1 Ω := h.satisfiesT1
  have hΩ_dvd : Ω.card ∣ p ^ n * q := ⟨T.card, by simpa [ZMod.card] using h.card_mul_card.symm⟩
  have hsub : Ω.card.primeFactors ⊆ {p, q} := by
    intro r hr
    have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hr_dvd : r ∣ p ^ n * q := (Nat.dvd_of_mem_primeFactors hr).trans hΩ_dvd
    rcases hr_prime.dvd_mul.mp hr_dvd with hrp | hrq
    · exact Finset.mem_insert.mpr (Or.inl ((hp.dvd_iff_eq hr_prime.ne_one).mp
        (hr_prime.dvd_of_dvd_pow hrp)).symm)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr
        ((hq.dvd_iff_eq hr_prime.ne_one).mp hrq).symm))
  have hcard_le : Ω.card.primeFactors.card ≤ 2 :=
    (Finset.card_le_card hsub).trans (Finset.card_pair hpq).le
  exact ⟨hT1, h.satisfiesT2_of_card_primeFactors_le_two hcard_le⟩

end CovenMeyerowitzCriteria

section CyclicBranchStructure

private lemma dvd_prime_pow_mul_prime {p n q m : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hm : m ∣ p ^ n * q) : ∃ t ≤ n, m = p ^ t ∨ m = p ^ t * q := by
  by_cases hqm : q ∣ m
  · have hm_div : m / q ∣ p ^ n := by
      refine Nat.dvd_of_mul_dvd_mul_right hq.pos ?_
      rwa [Nat.div_mul_cancel hqm]
    obtain ⟨t, ht, hpow⟩ := (Nat.dvd_prime_pow hp).mp hm_div
    exact ⟨t, ht, Or.inr (by rw [← Nat.div_mul_cancel hqm, hpow])⟩
  · have hcop : m.Coprime q := (hq.coprime_iff_not_dvd.mpr hqm).symm
    obtain ⟨t, ht, hpow⟩ := (Nat.dvd_prime_pow hp).mp (hcop.dvd_of_dvd_mul_right hm)
    exact ⟨t, ht, Or.inl hpow⟩

private lemma factorization_prime_pow_mul_prime {p n q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) : (p ^ n * q).factorization p = n := by
  rw [Nat.factorization_mul (pow_ne_zero n hp.ne_zero) hq.ne_zero, Finsupp.coe_add,
    Pi.add_apply, hp.factorization_pow, Finsupp.single_eq_same, hq.factorization,
    Finsupp.single_eq_of_ne hpq, add_zero]

private lemma card_cyclicBranchSet_le_of_not_dvd {p n q : ℕ} [NeZero (p ^ n * q)]
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (A : Finset (ZMod (p ^ n * q))) {t : ℕ} (hndvd : ¬ p ^ (t + 1) ∣ A.card) :
    (cyclicBranchSet p n q A).card ≤ t := by
  let S := (Finset.Icc 1 ((p ^ n * q).factorization p)).filter fun d ↦
    Polynomial.aeval (primRootExp (p ^ n * q) ^ ((p ^ n * q) / p ^ d)) (ZMod.setMaskPoly A) = 0
  have hfac : (p ^ n * q).factorization p = n := factorization_prime_pow_mul_prime hp hq hpq
  have hS_eq : S = (cyclicBranchSet p n q A).image fun a ↦ n - a := by
    ext d
    simp only [S, hfac, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image,
      mem_cyclicBranchSet_iff]
    refine ⟨fun ⟨⟨hd1, hdn⟩, hzero⟩ ↦ ?_, fun ⟨a, ⟨ha_lt, ha_mem⟩, ha_eq⟩ ↦ ?_⟩
    · refine ⟨n - d, ⟨by lia, ?_⟩, by lia⟩
      have hpaq_lt : p ^ (n - d) * q < p ^ n * q :=
        Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right hp.one_lt (by lia)) hq.pos
      have hdiv_eq : (p ^ n * q) / p ^ d = p ^ (n - d) * q := by
        have hmul : p ^ n * q = p ^ d * (p ^ (n - d) * q) := by
          rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hdn]
        rw [hmul, Nat.mul_div_cancel_left _ (pow_pos hp.pos d)]
      rw [← aeval_primRoot_setMaskPoly_eq_zero_iff_mem_zmodZeroSet, ZMod.val_natCast_of_lt hpaq_lt,
        ← hdiv_eq]
      exact hzero
    · subst ha_eq
      refine ⟨⟨by lia, Nat.sub_le n a⟩, ?_⟩
      have hpaq_lt : p ^ a * q < p ^ n * q :=
        Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right hp.one_lt ha_lt) hq.pos
      have hdiv_eq : (p ^ n * q) / p ^ (n - a) = p ^ a * q := by
        have hmul : p ^ n * q = p ^ (n - a) * (p ^ a * q) := by
          rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel ha_lt.le]
        rw [hmul, Nat.mul_div_cancel_left _ (pow_pos hp.pos (n - a))]
      rw [hdiv_eq, ← ZMod.val_natCast_of_lt hpaq_lt]
      exact (aeval_primRoot_setMaskPoly_eq_zero_iff_mem_zmodZeroSet A _).mpr ha_mem
  have hinj : Set.InjOn (fun a ↦ n - a) (cyclicBranchSet p n q A : Set ℕ) := by
    intro a₁ ha₁ a₂ ha₂ heq
    have h1 := (mem_cyclicBranchSet_iff.mp ha₁).1
    have h2 := (mem_cyclicBranchSet_iff.mp ha₂).1
    lia
  have hcard_eq : S.card = (cyclicBranchSet p n q A).card := by
    rw [hS_eq, Finset.card_image_of_injOn hinj]
  have hdvd_card : p ^ (cyclicBranchSet p n q A).card ∣ A.card := by
    rw [← hcard_eq]
    exact pow_card_dvd_card_of_prime_pow_zero hp A
  by_contra hgt
  exact hndvd ((pow_dvd_pow p (by lia)).trans hdvd_card)

/-- Cardinality and branch-level partition for any tiling pair `(Ω, T)` in `ZMod (p ^ n * q)`
with distinct primes `p, q`: `|Ω| = p ^ t` or `p ^ t * q` for some `t ≤ n`, `|I_Ω| = t`,
`I_Ω` and `I_T` are disjoint, and `I_Ω ∪ I_T = Finset.range n`. -/
theorem zmod_primePowMulPrime_tiling_card_and_branchSet {p n q : ℕ} [NeZero (p ^ n * q)]
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {Ω T : Finset (ZMod (p ^ n * q))} (h : IsTilingPair Ω T) :
    ∃ t ≤ n, (Ω.card = p ^ t ∨ Ω.card = p ^ t * q) ∧
      (cyclicBranchSet p n q Ω).card = t ∧
      Disjoint (cyclicBranchSet p n q Ω) (cyclicBranchSet p n q T) ∧
      cyclicBranchSet p n q Ω ∪ cyclicBranchSet p n q T = Finset.range n := by
  have hcard_mul : Ω.card * T.card = p ^ n * q := by
    simpa [ZMod.card] using h.card_mul_card
  obtain ⟨t, ht_le, hΩ_card⟩ := dvd_prime_pow_mul_prime hp hq ⟨T.card, hcard_mul.symm⟩
  have hT_card : T.card = p ^ (n - t) ∨ T.card = p ^ (n - t) * q := by
    have hpow_split : p ^ n * q = p ^ t * (p ^ (n - t) * q) := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' ht_le]
    rcases hΩ_card with hΩ | hΩ
    · right
      have hmul : p ^ t * T.card = p ^ t * (p ^ (n - t) * q) :=
        calc p ^ t * T.card = Ω.card * T.card := by rw [hΩ]
          _ = p ^ n * q := hcard_mul
          _ = p ^ t * (p ^ (n - t) * q) := hpow_split
      exact mul_left_cancel₀ (pow_ne_zero t hp.ne_zero) hmul
    · left
      have hpow_split' : p ^ n * q = (p ^ t * q) * p ^ (n - t) := by
        calc p ^ n * q = (p ^ t * p ^ (n - t)) * q := by rw [← pow_add, Nat.add_sub_cancel' ht_le]
          _ = (p ^ t * q) * p ^ (n - t) := by ring
      have hmul : (p ^ t * q) * T.card = (p ^ t * q) * p ^ (n - t) :=
        calc (p ^ t * q) * T.card = Ω.card * T.card := by rw [hΩ]
          _ = p ^ n * q := hcard_mul
          _ = (p ^ t * q) * p ^ (n - t) := hpow_split'
      exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero t hp.ne_zero) hq.ne_zero) hmul
  have hnot_dvd : ∀ (A : Finset (ZMod (p ^ n * q))) (k : ℕ),
      (A.card = p ^ k ∨ A.card = p ^ k * q) → ¬ p ^ (k + 1) ∣ A.card := by
    intro A k hA hdvd
    rcases hA with hA | hA
    · rw [hA] at hdvd
      have hle := Nat.le_of_dvd (pow_pos hp.pos k) hdvd
      have hlt : p ^ k < p ^ (k + 1) := Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self k)
      lia
    · rw [hA, pow_succ] at hdvd
      have hpdvd : p ∣ q :=
        (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos k)).mp hdvd
      exact hpq ((hq.dvd_iff_eq hp.ne_one).mp hpdvd).symm
  have hΩ_le : (cyclicBranchSet p n q Ω).card ≤ t :=
    card_cyclicBranchSet_le_of_not_dvd hp hq hpq Ω (hnot_dvd Ω t hΩ_card)
  have hT_le : (cyclicBranchSet p n q T).card ≤ n - t :=
    card_cyclicBranchSet_le_of_not_dvd hp hq hpq T (hnot_dvd T (n - t) hT_card)
  have hunion : cyclicBranchSet p n q Ω ∪ cyclicBranchSet p n q T = Finset.range n := by
    ext a
    simp only [Finset.mem_union, mem_cyclicBranchSet_iff, Finset.mem_range]
    refine ⟨fun hmem ↦ hmem.elim And.left And.left, fun ha ↦ ?_⟩
    have hlt : p ^ a * q < p ^ n * q :=
      Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right hp.one_lt ha) hq.pos
    have hpos : 0 < p ^ a * q := mul_pos (pow_pos hp.pos a) hq.pos
    have hne : ((p ^ a * q : ℕ) : ZMod (p ^ n * q)) ≠ 0 := fun h0 ↦ by
      have hv := congrArg ZMod.val h0
      rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hv
      lia
    rcases h.mem_zmodZeroSet_or_mem_zmodZeroSet hne with hΩ | hT
    · exact Or.inl ⟨ha, hΩ⟩
    · exact Or.inr ⟨ha, hT⟩
  have hsum_card := Finset.card_union_add_card_inter
    (cyclicBranchSet p n q Ω) (cyclicBranchSet p n q T)
  rw [hunion, Finset.card_range] at hsum_card
  have hcard_Ω : (cyclicBranchSet p n q Ω).card = t := by lia
  have hinter_card : (cyclicBranchSet p n q Ω ∩ cyclicBranchSet p n q T).card = 0 := by lia
  have hdisj : Disjoint (cyclicBranchSet p n q Ω) (cyclicBranchSet p n q T) :=
    Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hinter_card)
  exact ⟨t, ht_le, hΩ_card, hcard_Ω, hdisj, hunion⟩

end CyclicBranchStructure

section CRTEquivalence

/-- Additive Chinese remainder equivalence `ZMod (p ^ n * q) ≃+ ZMod (p ^ n) × ZMod q` for
distinct primes `p` and `q`. -/
def crtEquiv (p n q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    ZMod (p ^ n * q) ≃+ ZMod (p ^ n) × ZMod q :=
  (ZMod.chineseRemainder (((Nat.coprime_primes hp hq).mpr hpq).pow_left n)).toAddEquiv

theorem crtEquiv_def (p n q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    crtEquiv p n q hp hq hpq =
      (ZMod.chineseRemainder (((Nat.coprime_primes hp hq).mpr hpq).pow_left n)).toAddEquiv := by
  rfl

@[simp]
theorem crtEquiv_apply (p n q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (x : ZMod (p ^ n * q)) :
    crtEquiv p n q hp hq hpq x = ((ZMod.cast x : ZMod (p ^ n)), (ZMod.cast x : ZMod q)) := by
  rw [crtEquiv_def]
  change ZMod.chineseRemainder (((Nat.coprime_primes hp hq).mpr hpq).pow_left n) x = _
  dsimp [ZMod.chineseRemainder]
  exact Prod.ext (Prod.fst_zmod_cast _) (Prod.snd_zmod_cast _)

/-- Evaluation of `crtEquiv` on natural-number casts. -/
theorem crtEquiv_natCast (p n q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (k : ℕ) :
    crtEquiv p n q hp hq hpq (k : ZMod (p ^ n * q)) = ((k : ZMod (p ^ n)), (k : ZMod q)) :=
  map_natCast (ZMod.chineseRemainder (((Nat.coprime_primes hp hq).mpr hpq).pow_left n)) k

/-- Evaluation of `crtEquiv` via natural-number `ZMod.val` reductions. -/
theorem crtEquiv_apply_val (p n q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (x : ZMod (p ^ n * q)) :
    crtEquiv p n q hp hq hpq x = ((x.val : ZMod (p ^ n)), (x.val : ZMod q)) := by
  have : NeZero (p ^ n * q) := ⟨mul_ne_zero (pow_ne_zero n hp.ne_zero) hq.ne_zero⟩
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  exact crtEquiv_natCast p n q hp hq hpq x.val

/-- Multiplicativity of `crtEquiv`. -/
theorem crtEquiv_mul (p n q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (x y : ZMod (p ^ n * q)) :
    crtEquiv p n q hp hq hpq (x * y) =
      crtEquiv p n q hp hq hpq x * crtEquiv p n q hp hq hpq y :=
  (ZMod.chineseRemainder (((Nat.coprime_primes hp hq).mpr hpq).pow_left n)).map_mul x y

/-- Any additive group isomorphism preserves tiling pairs under `Finset.map`. -/
theorem isTilingPair_map_addEquiv_iff {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) (Ω T : Finset G) :
    IsTilingPair (Ω.map e.toEquiv.toEmbedding) (T.map e.toEquiv.toEmbedding) ↔
      IsTilingPair Ω T := by
  rw [isTilingPair_iff_existsUnique, isTilingPair_iff_existsUnique]
  refine ⟨fun h g ↦ ?_, fun h y ↦ ?_⟩
  · obtain ⟨⟨a', t'⟩, ⟨hat', hsum⟩, huniq⟩ := h (e g)
    rcases Finset.mem_product.mp hat' with ⟨ha', ht'⟩
    rcases Finset.mem_map.mp ha' with ⟨a, ha, rfl⟩
    rcases Finset.mem_map.mp ht' with ⟨t, ht, rfl⟩
    change e a + e t = e g at hsum
    rw [← map_add] at hsum
    refine ⟨(a, t), ⟨Finset.mem_product.mpr ⟨ha, ht⟩, e.injective hsum⟩, ?_⟩
    rintro ⟨a₁, t₁⟩ ⟨hat₁, hsum₁⟩
    rcases Finset.mem_product.mp hat₁ with ⟨ha₁, ht₁⟩
    have heq := huniq (e a₁, e t₁) ⟨Finset.mem_product.mpr
      ⟨Finset.mem_map.mpr ⟨a₁, ha₁, rfl⟩, Finset.mem_map.mpr ⟨t₁, ht₁, rfl⟩⟩,
      by change e a₁ + e t₁ = e g; rw [← map_add, hsum₁]⟩
    exact Prod.ext (e.injective (Prod.ext_iff.mp heq).1)
      (e.injective (Prod.ext_iff.mp heq).2)
  · obtain ⟨⟨a, t⟩, ⟨hat, hsum⟩, huniq⟩ := h (e.symm y)
    rcases Finset.mem_product.mp hat with ⟨ha, ht⟩
    refine ⟨(e a, e t), ⟨Finset.mem_product.mpr
      ⟨Finset.mem_map.mpr ⟨a, ha, rfl⟩, Finset.mem_map.mpr ⟨t, ht, rfl⟩⟩,
      by change e a + e t = y; rw [← map_add, hsum, e.apply_symm_apply]⟩, ?_⟩
    rintro ⟨a', t'⟩ ⟨hat', hsum'⟩
    rcases Finset.mem_product.mp hat' with ⟨ha', ht'⟩
    rcases Finset.mem_map.mp ha' with ⟨a₁, ha₁, rfl⟩
    rcases Finset.mem_map.mp ht' with ⟨t₁, ht₁, rfl⟩
    change e a₁ + e t₁ = y at hsum'
    rw [← map_add] at hsum'
    have heq := huniq (a₁, t₁) ⟨Finset.mem_product.mpr ⟨ha₁, ht₁⟩,
      e.injective (hsum'.trans (e.apply_symm_apply y).symm)⟩
    exact Prod.ext (congrArg e (Prod.ext_iff.mp heq).1)
      (congrArg e (Prod.ext_iff.mp heq).2)

/-- `crtEquiv` preserves tiling pairs from `ZMod (p ^ n * q)` to
`ZMod (p ^ n) × ZMod q`. -/
theorem isTilingPair_map_crtEquiv_iff {p n q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (Ω T : Finset (ZMod (p ^ n * q))) :
    IsTilingPair (Ω.map (crtEquiv p n q hp hq hpq).toEquiv.toEmbedding)
        (T.map (crtEquiv p n q hp hq hpq).toEquiv.toEmbedding) ↔
      IsTilingPair Ω T :=
  isTilingPair_map_addEquiv_iff (crtEquiv p n q hp hq hpq) Ω T

private lemma prodChar_crtEquiv {p n q : ℕ} [NeZero (p ^ n)] [NeZero q]
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (g a : ZMod (p ^ n * q)) :
    prodChar (p ^ n) q (crtEquiv p n q hp hq hpq g) (crtEquiv p n q hp hq hpq a) =
      AddChar.zmodAddEquiv (((q + p ^ n : ℕ) : ZMod (p ^ n * q)) * g) a := by
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  rw [crtEquiv_apply_val p n q hp hq hpq g, crtEquiv_apply_val p n q hp hq hpq a, prodChar_apply]
  have hg_eq : ((q + p ^ n : ℕ) : ZMod (p ^ n * q)) * g =
      ((((q + p ^ n : ℕ) * g.val : ℕ) : ℤ) : ZMod (p ^ n * q)) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val g]
    push_cast; rfl
  have ha_eq : a = ((a.val : ℤ) : ZMod (p ^ n * q)) := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [hg_eq]
  conv_rhs => rw [ha_eq]
  rw [← Int.cast_natCast (R := ZMod (p ^ n)) g.val, ← Int.cast_natCast (R := ZMod (p ^ n)) a.val,
    ← Int.cast_natCast (R := ZMod q) g.val, ← Int.cast_natCast (R := ZMod q) a.val,
    zmodAddEquiv_intCast_apply, zmodAddEquiv_intCast_apply, zmodAddEquiv_intCast_apply,
    ← Complex.exp_add]
  congr 1
  push_cast
  field_simp [hp_ne, hq_ne]

private lemma coprime_add_primePow_mul_prime {p n q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) : IsCoprime ((q + p ^ n : ℕ) : ℤ) ((p ^ n * q : ℕ) : ℤ) := by
  refine Int.isCoprime_iff_nat_coprime.mpr ?_
  have hcop1 : (q + p ^ n).Coprime (p ^ n) := by
    rw [add_comm]
    exact Nat.coprime_self_add_left.mpr (((Nat.coprime_primes hq hp).mpr hpq.symm).pow_right n)
  have hcop2 : (q + p ^ n).Coprime q :=
    Nat.coprime_self_add_left.mpr (((Nat.coprime_primes hp hq).mpr hpq).pow_left n)
  exact hcop1.mul_right hcop2

/-- Fourier zero-set correspondence under `crtEquiv`: `crtEquiv p n q hp hq hpq g` belongs to
`prodZeroSet (A.map ...)` if and only if `g ∈ zmodZeroSet A`. -/
theorem crtEquiv_mem_prodZeroSet_map_crtEquiv_iff {p n q : ℕ} [NeZero (p ^ n)] [NeZero q]
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (A : Finset (ZMod (p ^ n * q))) (g : ZMod (p ^ n * q)) :
    crtEquiv p n q hp hq hpq g ∈
        prodZeroSet (A.map (crtEquiv p n q hp hq hpq).toEquiv.toEmbedding) ↔
      g ∈ zmodZeroSet A := by
  rw [mem_prodZeroSet_iff, indicatorFourier_def, Finset.sum_map]
  change (∑ a ∈ A, prodChar (p ^ n) q (crtEquiv p n q hp hq hpq g)
    (crtEquiv p n q hp hq hpq a)) = 0 ↔ g ∈ zmodZeroSet A
  simp_rw [prodChar_crtEquiv hp hq hpq g]
  rw [← indicatorFourier_def, ← mem_zmodZeroSet_iff]
  have hcast : ((((q + p ^ n : ℕ) : ℤ) : ZMod (p ^ n * q))) =
      ((q + p ^ n : ℕ) : ZMod (p ^ n * q)) := by
    rw [Int.cast_natCast]
  rw [← hcast]
  exact zmodZeroSet_zsmul_iff (coprime_add_primePow_mul_prime hp hq hpq)

/-- Fourier zero-set correspondence under `crtEquiv` for an arbitrary product frequency `ξ`. -/
theorem mem_prodZeroSet_map_crtEquiv_iff {p n q : ℕ} [NeZero (p ^ n)] [NeZero q]
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (A : Finset (ZMod (p ^ n * q))) (ξ : ZMod (p ^ n) × ZMod q) :
    ξ ∈ prodZeroSet (A.map (crtEquiv p n q hp hq hpq).toEquiv.toEmbedding) ↔
      (crtEquiv p n q hp hq hpq).symm ξ ∈ zmodZeroSet A := by
  have h := crtEquiv_mem_prodZeroSet_map_crtEquiv_iff hp hq hpq A
    ((crtEquiv p n q hp hq hpq).symm ξ)
  rwa [(crtEquiv p n q hp hq hpq).apply_symm_apply] at h

/-- Branch-level index set invariance under `crtEquiv`: `prodBranchSet p n q (A.map ...)`
equals `cyclicBranchSet p n q A`. -/
theorem prodBranchSet_map_crtEquiv {p n q : ℕ} [NeZero (p ^ n)] [NeZero q]
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (A : Finset (ZMod (p ^ n * q))) :
    prodBranchSet p n q (A.map (crtEquiv p n q hp hq hpq).toEquiv.toEmbedding) =
      cyclicBranchSet p n q A := by
  ext a
  simp only [mem_prodBranchSet_iff, mem_cyclicBranchSet_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [mem_prodZeroSet_map_crtEquiv_iff hp hq hpq A]
  have hcast : ((((q + p ^ n : ℕ) : ℤ) : ZMod (p ^ n * q))) =
      ((q + p ^ n : ℕ) : ZMod (p ^ n * q)) := by
    rw [Int.cast_natCast]
  have heq : ((q + p ^ n : ℕ) : ZMod (p ^ n * q)) *
      (crtEquiv p n q hp hq hpq).symm (((p ^ a : ℕ) : ZMod (p ^ n)), (0 : ZMod q)) =
      ((p ^ a * q : ℕ) : ZMod (p ^ n * q)) := by
    apply (crtEquiv p n q hp hq hpq).injective
    rw [crtEquiv_mul, (crtEquiv p n q hp hq hpq).apply_symm_apply, crtEquiv_natCast,
      crtEquiv_natCast]
    ext
    · simp only [Prod.fst_mul, Nat.cast_add, ZMod.natCast_self, add_zero, Nat.cast_mul]
      ring
    · simp only [Prod.snd_mul, mul_zero, Nat.cast_mul, ZMod.natCast_self]
  rw [← heq, ← hcast]
  exact (zmodZeroSet_zsmul_iff (coprime_add_primePow_mul_prime hp hq hpq)).symm

end CRTEquivalence

end Papers.arxiv_2411_02696
