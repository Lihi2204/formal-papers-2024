module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toufik Zaimi, "On the distances between
   Pisot numbers generating the same number field", arXiv:2402.06182,
   https://arxiv.org/abs/2402.06182. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Papers.arxiv_2402_06182.Theorem1_3

import PaperLib.NumberTheory.AlgebraicIntegers.RealWeil
import PaperLib.NumberTheory.Cyclotomic.CosineOrbits
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.NumberTheory.NumberField.Index.Basic
import TauCeti.NumberTheory.NumberField.Index.DedekindCriterion
import TauCeti.NumberTheory.NumberField.Index.Discriminant
import TauCeti.RingTheory.Polynomial.Monic.Irreducible

/-!
# Totally Real Cubic Fields, Root-of-Unity Trace Sets, and the Smallest Cubic Salem Trace

This module formalizes Section 2, Remark 2.3 of Toufik Zaïmi, *On the distances between Pisot
numbers generating the same number field* (`arXiv:2402.06182v1`, lines 392--417):

- `mem_rootOfUnityTraceSet_cubic_dichotomy`: in any totally real cubic number field `K`, every
  `α ∈ U_K` is either `1` or a primitive generator of `K` over `ℚ` of the form
  `2 * cos (2kπ / n)` with `φ(n) = 6`, hence `n ∈ {7, 14, 9, 18}`.
- `remark_2_3_discr_49` and `remark_2_3_discr_81`: when `U_K` contains an element with
  `n ∈ {7, 14}` (resp. `n ∈ {9, 18}`), the discriminant of `K` is `49` (resp. `81`) and
  `U_K = {-2 cos(4π/7), 1, 2 cos(2π/7), -2 cos(6π/7)}` (resp.
  `U_K = {2 cos(4π/9), 1, 2 cos(2π/9), -2 cos(8π/9)}`).
- `remark_2_3_discr_not_49_81`: if `NumberField.discr K ∉ {49, 81}`, then `U_K = {1}`.
- `smallestCubicSalem`, `smallestCubicSalemTrace`, `smallestCubicSalem_le`,
  `smallestCubicSalemTrace_le`, `remark_2_3_smallest_cubic_salem_field`, and
  `remark_2_3_smallest_cubic_salem`: the smallest degree-`6` Salem number `τ ≈ 1.4012`
  (root of `X^6 - X^4 - X^3 - X^2 + 1`), the smallest cubic Salem trace number
  `β = τ + τ⁻¹ ≈ 2.1149` (root of `X^3 - 4X - 1`), and the arithmetic invariants
  `discr ℚ(β) = 229`, `U_{ℚ(β)} = {1}`, and smallest consecutive differences `1` and `β`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2402.06182».totient_eq_six_iff`
- `Papers.«arxiv-2402.06182».mem_rootOfUnityTraceSet_cubic_dichotomy`
- `Papers.«arxiv-2402.06182».remark_2_3_discr_49`
- `Papers.«arxiv-2402.06182».remark_2_3_discr_81`
- `Papers.«arxiv-2402.06182».remark_2_3_discr_not_49_81`
- `Papers.«arxiv-2402.06182».smallestCubicSalemTracePoly`,
  `Papers.«arxiv-2402.06182».smallestCubicSalemPoly`,
  `Papers.«arxiv-2402.06182».smallestCubicSalemTrace`,
  `Papers.«arxiv-2402.06182».smallestCubicSalem`
- `Papers.«arxiv-2402.06182».smallestCubicSalemTrace_spec`,
  `Papers.«arxiv-2402.06182».smallestCubicSalem_spec`,
  `Papers.«arxiv-2402.06182».smallestCubicSalemTrace_le`,
  `Papers.«arxiv-2402.06182».smallestCubicSalem_le`
- `Papers.«arxiv-2402.06182».remark_2_3_smallest_cubic_salem_field`,
  `Papers.«arxiv-2402.06182».remark_2_3_smallest_cubic_salem`

## Source correspondence

- `main.tex` (`arXiv:2402.06182v1`, Section 2, Remark 2.3,
  lines 392--417).
-/

namespace Papers.arxiv_2402_06182

open Polynomial NumberField
open scoped IntermediateField

public section

section TotientAndDichotomy

/-- Characterization of positive integers with `Nat.totient n = 6`. -/
theorem totient_eq_six_iff {n : ℕ} :
    n.totient = 6 ↔ n ∈ ({7, 9, 14, 18} : Finset ℕ) := by
  constructor
  · intro hφ
    have hn0 : n ≠ 0 := by rintro rfl; simp at hφ
    let R : ℕ := ∏ p ∈ n.primeFactors, p
    let Φ : ℕ := ∏ p ∈ n.primeFactors, (p - 1)
    have hR_dvd : R ∣ n := Nat.prod_primeFactors_dvd n
    have hmul : (n / R) * Φ = 6 := by
      rw [← hφ, Nat.totient_eq_div_primeFactors_mul n]
    have hΦ_dvd : Φ ∣ 6 := ⟨n / R, by linarith⟩
    have hn_eq : n = (n / R) * R := (Nat.div_mul_cancel hR_dvd).symm
    have hsub : n.primeFactors ⊆ {2, 3, 7} := by
      intro p hp
      have hp_prime := Nat.prime_of_mem_primeFactors hp
      have hp1_dvd : p - 1 ∣ 6 := (Finset.dvd_prod_of_mem _ hp).trans hΦ_dvd
      have hle7 : p ≤ 7 := by have := Nat.le_of_dvd (by decide) hp1_dvd; omega
      have hge2 := hp_prime.two_le
      interval_cases p <;> first
        | (simp; done)
        | exact absurd hp_prime (by decide)
        | exact absurd hp1_dvd (by decide)
    have hpow := Finset.mem_powerset.mpr hsub
    have hcases : ∀ S ∈ ({2, 3, 7} : Finset ℕ).powerset,
        S = ∅ ∨ S = {2} ∨ S = {3} ∨ S = {7} ∨ S = {2, 3} ∨ S = {2, 7} ∨ S = {3, 7} ∨
          S = {2, 3, 7} := by decide
    rcases hcases n.primeFactors hpow with hpf | hpf | hpf | hpf | hpf | hpf | hpf | hpf
    · have hR1 : R = 1 := by dsimp [R]; rw [hpf]; decide
      rw [hR1, show Φ = 1 by dsimp [Φ]; rw [hpf]; decide] at hmul; rw [hR1] at hn_eq
      have h2 : 2 ∈ n.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨by decide, by rw [show n = 6 by omega]; decide, hn0⟩
      rw [hpf] at h2; simp at h2
    · have hR2 : R = 2 := by dsimp [R]; rw [hpf]; decide
      rw [hR2, show Φ = 1 by dsimp [Φ]; rw [hpf]; decide] at hmul; rw [hR2] at hn_eq
      have h3 : 3 ∈ n.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨by decide, by rw [show n = 12 by omega]; decide, hn0⟩
      rw [hpf] at h3; simp at h3
    · have hR3 : R = 3 := by dsimp [R]; rw [hpf]; decide
      rw [hR3, show Φ = 2 by dsimp [Φ]; rw [hpf]; decide] at hmul
      rw [hR3, show n / 3 = 3 by omega] at hn_eq; simp [hn_eq]
    · have hR7 : R = 7 := by dsimp [R]; rw [hpf]; decide
      rw [hR7, show Φ = 6 by dsimp [Φ]; rw [hpf]; decide] at hmul
      rw [hR7, show n / 7 = 1 by omega] at hn_eq; simp [hn_eq]
    · have hR6 : R = 6 := by dsimp [R]; rw [hpf]; decide
      rw [hR6, show Φ = 2 by dsimp [Φ]; rw [hpf]; decide] at hmul
      rw [hR6, show n / 6 = 3 by omega] at hn_eq; simp [hn_eq]
    · have hR14 : R = 14 := by dsimp [R]; rw [hpf]; decide
      rw [hR14, show Φ = 6 by dsimp [Φ]; rw [hpf]; decide] at hmul
      rw [hR14, show n / 14 = 1 by omega] at hn_eq; simp [hn_eq]
    · rw [show Φ = 12 by dsimp [Φ]; rw [hpf]; decide] at hmul; omega
    · rw [show Φ = 12 by dsimp [Φ]; rw [hpf]; decide] at hmul; omega
  · intro hn
    rcases Finset.mem_insert.mp hn with rfl | hn
    · exact Nat.totient_prime (by decide)
    · rcases Finset.mem_insert.mp hn with rfl | hn
      · rw [show (9 : ℕ) = 3 ^ 2 by norm_num,
          Nat.totient_prime_pow (by decide) (by decide)]; norm_num
      · rcases Finset.mem_insert.mp hn with rfl | hn
        · rw [show (14 : ℕ) = 2 * 7 by norm_num, Nat.totient_mul (by decide),
            Nat.totient_two, Nat.totient_prime (by decide)]
        · rw [Finset.mem_singleton.mp hn, show (18 : ℕ) = 2 * 3 ^ 2 by norm_num,
            Nat.totient_mul (by decide), Nat.totient_two,
            Nat.totient_prime_pow (by decide) (by decide)]; norm_num

private lemma natDegree_minpoly_two_mul {z : ℂ} (hz : IsAlgebraic ℚ z) :
    (minpoly ℚ (2 * z)).natDegree = (minpoly ℚ z).natDegree := by
  have hz2 : IsAlgebraic ℚ (2 * z) := (isAlgebraic_natCast 2).mul hz
  have hle (w : ℂ) (hw : IsAlgebraic ℚ w) (c : ℚ) (hc : c ≠ 0) :
      (minpoly ℚ (c • w)).natDegree ≤ (minpoly ℚ w).natDegree := by
    let p : ℚ[X] := (minpoly ℚ w).comp (C c⁻¹ * X)
    have hp_ne : p ≠ 0 := fun h0 ↦ (minpoly.ne_zero hw.isIntegral) <| by
      have hc1 := congrArg (fun q : ℚ[X] ↦ q.comp (C c * X)) h0
      simpa [p, comp_assoc, mul_comp, C_comp, X_comp, ← mul_assoc, ← map_mul,
        inv_mul_cancel₀ hc] using hc1
    have hev : aeval (c • w) p = 0 := by
      simp only [p, aeval_comp, map_mul, aeval_C, aeval_X, Algebra.smul_def]
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul, minpoly.aeval]
    have hdegX : (C c⁻¹ * X : ℚ[X]).natDegree = 1 := by
      rw [natDegree_mul (C_ne_zero.mpr (inv_ne_zero hc)) X_ne_zero, natDegree_C, natDegree_X,
        zero_add]
    calc (minpoly ℚ (c • w)).natDegree
        ≤ p.natDegree := Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ (c • w) hev) hp_ne
      _ = (minpoly ℚ w).natDegree := by rw [natDegree_comp, hdegX, mul_one]
  have h1 := hle z hz 2 (by norm_num)
  have h2 := hle (2 * z) hz2 2⁻¹ (by norm_num)
  rw [show (2 : ℚ) • z = 2 * z from by simp [Algebra.smul_def]] at h1
  rw [show (2⁻¹ : ℚ) • (2 * z) = z from by simp [Algebra.smul_def]] at h2
  exact le_antisymm h1 h2

private lemma minpoly_cyclotomicCos_eq_one {n k : ℕ} (hn0 : n ≠ 0) (hcop : Nat.Coprime k n) :
    minpoly ℚ (Complex.cyclotomicCos n k : ℂ) = minpoly ℚ (Complex.cyclotomicCos n 1 : ℂ) := by
  have : NeZero n := ⟨hn0⟩
  let u : (ZMod n)ˣ := ZMod.unitOfCoprime k hcop
  have hmod : (u : ZMod n).val ≡ k [MOD n] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    simp [u]
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hζ_pow : ζ ^ n = 1 := (Complex.isPrimitiveRoot_exp n hn0).pow_eq_one
  have hζinv_pow : ζ⁻¹ ^ n = 1 := by rw [inv_pow, hζ_pow, inv_one]
  have hmap_ζ : Complex.cyclotomicRingHom n u ζ = ζ ^ k :=
    Complex.cyclotomicRingHom_apply_of_modEq u hζ_pow hmod
  have hmap_ζinv : Complex.cyclotomicRingHom n u ζ⁻¹ = ζ ^ (-(k : ℤ)) := by
    rw [Complex.cyclotomicRingHom_apply_of_modEq u hζinv_pow hmod, zpow_neg, zpow_natCast,
      inv_pow]
  have hcos1 : (Complex.cyclotomicCos n 1 : ℂ) = (ζ + ζ⁻¹) / 2 := by
    simpa [ζ, zpow_one, zpow_neg] using Complex.ofReal_cyclotomicCos hn0 1
  have hcosk : (Complex.cyclotomicCos n k : ℂ) = (ζ ^ k + ζ ^ (-(k : ℤ))) / 2 := by
    simpa [ζ, zpow_natCast] using Complex.ofReal_cyclotomicCos hn0 k
  have hmap_cos :
      Complex.cyclotomicRingHom n u (Complex.cyclotomicCos n 1 : ℂ) =
        (Complex.cyclotomicCos n k : ℂ) := by
    rw [hcos1, map_div₀, map_add, map_ofNat, hmap_ζ, hmap_ζinv, ← hcosk]
  have hx1 : (Complex.cyclotomicCos n 1 : ℂ) ∈ Complex.cyclotomicIntermediateField n :=
    Complex.cyclotomicCos_mem_cyclotomicIntermediateField hn0 1
  have hcoe :
      ((Complex.cyclotomicSubfieldAut n u ⟨(Complex.cyclotomicCos n 1 : ℂ), hx1⟩ :
        Complex.cyclotomicIntermediateField n) : ℂ) = (Complex.cyclotomicCos n k : ℂ) := by
    rw [← Complex.cyclotomicRingEquiv_coe, ← Complex.cyclotomicRingHom_apply, hmap_cos]
  have horbit :
      (Complex.cyclotomicCos n k : ℂ) ∈
        Complex.cyclotomicGalOrbit n (Complex.cyclotomicCos n 1 : ℂ) :=
    (Complex.mem_cyclotomicGalOrbit_iff_of_mem hn0 hx1).mpr
      ⟨Complex.cyclotomicSubfieldAut n u, hcoe⟩
  exact ((Complex.mem_cyclotomicGalOrbit_iff_minpoly_eq hn0 hx1).mp horbit).2

private lemma card_cyclotomicGalOrbit_cos_eq_natDegree {n : ℕ} (hn0 : n ≠ 0) :
    (Complex.cyclotomicGalOrbit n (Complex.cyclotomicCos n 1 : ℂ)).card =
      (minpoly ℚ (Complex.cyclotomicCos n 1 : ℂ)).natDegree := by
  let x : ℂ := (Complex.cyclotomicCos n 1 : ℂ)
  have hx : x ∈ Complex.cyclotomicIntermediateField n :=
    Complex.cyclotomicCos_mem_cyclotomicIntermediateField hn0 1
  have : FiniteDimensional ℚ (Complex.cyclotomicIntermediateField n) :=
    let _ := Complex.isCyclotomicExtension_cyclotomicIntermediateField n
    IsCyclotomicExtension.finiteDimensional {n} ℚ _
  have hx_alg : IsAlgebraic ℚ x := by
    let x₀ : Complex.cyclotomicIntermediateField n := ⟨x, hx⟩
    exact (Algebra.IsIntegral.isIntegral x₀).isAlgebraic.algHom
      (Complex.cyclotomicIntermediateField n).val
  have hirr : Irreducible (minpoly ℚ x) := minpoly.irreducible hx_alg.isIntegral
  have hmon : (minpoly ℚ x).Monic := minpoly.monic hx_alg.isIntegral
  have hset :
      (Complex.cyclotomicGalOrbit n x : Set ℂ) =
        (((minpoly ℚ x).aroots ℂ).toFinset : Set ℂ) := by
    ext y
    simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_aroots]
    rw [Complex.mem_cyclotomicGalOrbit_iff_minpoly_eq hn0 hx]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, hmp⟩
      exact ⟨hmon.ne_zero, by rw [← hmp]; exact minpoly.aeval ℚ y⟩
    · rintro ⟨_, hy⟩
      have hmp : minpoly ℚ y = minpoly ℚ x :=
        (minpoly.eq_of_irreducible_of_monic hirr hy hmon).symm
      exact ⟨Complex.mem_cyclotomicIntermediateField_of_minpoly_eq hx hmp, hmp⟩
  have hfinset : Complex.cyclotomicGalOrbit n x = ((minpoly ℚ x).aroots ℂ).toFinset :=
    Finset.coe_injective hset
  rw [hfinset, aroots_def, Multiset.toFinset_card_of_nodup (nodup_roots hirr.separable.map),
    ← Splits.natDegree_eq_card_roots (IsAlgClosed.splits _),
    natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective]

/-- **Remark 2.3 (cubic dichotomy and totient restriction, `main.tex:392-395`)**: in a real
cubic number field `K`, every element `α ∈ rootOfUnityTraceSet K` either equals `1` or
generates `K` over `ℚ` and has the form `2 * cos (2kπ / n)` with `n ∈ {7, 14, 9, 18}`. -/
theorem mem_rootOfUnityTraceSet_cubic_dichotomy {K : Type*} [Field K] [NumberField K]
    [Algebra K ℝ] (hcubic : Module.finrank ℚ K = 3)
    {α : ℝ} (hα : α ∈ rootOfUnityTraceSet K) :
    (α = 1 ∨ ∃ a : K, algebraMap K ℝ a = α ∧ Algebra.adjoin ℚ {a} = ⊤) ∧
      (α ≠ 1 → ∃ n ∈ ({7, 14, 9, 18} : Finset ℕ), ∃ k : ℕ,
        1 ≤ k ∧ k ≤ n - 1 ∧ Nat.Coprime k n ∧ α = 2 * Real.cos (2 * (k : ℝ) * Real.pi / n)) := by
  rcases hα with ⟨hu, a, ha⟩
  have hu_int : IsIntegral ℤ α := hu.isIntegral
  have hadj_or : α = 1 ∨ Algebra.adjoin ℚ {a} = ⊤ := by
    let E : IntermediateField ℚ K := ℚ⟮a⟯
    have hdvd : Module.finrank ℚ E ∣ 3 := by
      rw [← hcubic]; exact ⟨Module.finrank E K, (Module.finrank_mul_finrank ℚ E K).symm⟩
    rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hdvd with h1 | h3
    · left
      have hbot : E = ⊥ := IntermediateField.finrank_eq_one_iff.mp h1
      have ha_mem : a ∈ (⊥ : IntermediateField ℚ K) :=
        hbot ▸ IntermediateField.mem_adjoin_simple_self ℚ a
      obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp ha_mem
      have hαq : α = (q : ℝ) := by rw [← ha, ← hq]; simp
      have hαq' : algebraMap ℚ ℝ q = α := by rw [eq_ratCast, ← hαq]
      have hq_int : IsIntegral ℤ q :=
        (isIntegral_algebraMap_iff (R := ℤ) (A := ℚ) (B := ℝ)).mp (hαq' ▸ hu_int)
      obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq_int
      have hαm : α = (m : ℝ) := by rw [hαq, ← hm]; simp
      have hIoo := hu.mem_Ioo
      rw [hαm] at hIoo
      have hlt0 : (0 : ℤ) < m := by exact_mod_cast hIoo.1
      have hlt2 : m < 2 := by exact_mod_cast hIoo.2
      have hm1 : m = 1 := by omega
      rw [hαm, hm1, Int.cast_one]
    · right
      have htop : E = ⊤ := IntermediateField.eq_of_le_of_finrank_le le_top <| by
        rw [IntermediateField.finrank_top', h3, hcubic]
      exact (IntermediateField.adjoin_simple_eq_top_iff_of_isAlgebraic
        (Algebra.IsAlgebraic.isAlgebraic a)).mp htop
  refine ⟨hadj_or.imp_right fun h ↦ ⟨a, ha, h⟩, fun hne ↦ ?_⟩
  have hadj : Algebra.adjoin ℚ {a} = ⊤ := hadj_or.resolve_left hne
  have hdegα : (minpoly ℚ α).natDegree = 3 := by
    have hadj_if : ℚ⟮a⟯ = ⊤ :=
      (IntermediateField.adjoin_simple_eq_top_iff_of_isAlgebraic
        (Algebra.IsAlgebraic.isAlgebraic a)).mpr hadj
    have hmin_eq : minpoly ℚ α = minpoly ℚ a := by
      rw [← ha]
      exact minpoly.algHom_eq ((Algebra.ofId K ℝ).restrictScalars ℚ) (RingHom.injective _) a
    rw [hmin_eq, ← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral a), hadj_if,
      IntermediateField.finrank_top', hcubic]
  rcases hu with ⟨_, n, k, hn4, hk1, hkn, hcop, hα_cos⟩
  have hn0 : n ≠ 0 := by omega
  have hαC : (α : ℂ) = 2 * (Complex.cyclotomicCos n k : ℂ) := by
    rw [hα_cos, Complex.cyclotomicCos_def,
      show (2 * (k : ℝ) * Real.pi / n : ℝ) = 2 * Real.pi * ((k : ℤ) : ℝ) / n by push_cast; ring]
    push_cast; rfl
  have hcosk_alg : IsAlgebraic ℚ (Complex.cyclotomicCos n k : ℂ) := by
    have hα_alg : IsAlgebraic ℚ (α : ℂ) :=
      (IsIntegral.algebraMap (B := ℂ) hu_int).tower_top.isAlgebraic
    have hdiv : (Complex.cyclotomicCos n k : ℂ) = ((2⁻¹ : ℚ) : ℂ) * (α : ℂ) := by
      rw [hαC, Rat.cast_inv, Rat.cast_ofNat]; ring
    rw [hdiv]
    exact (isAlgebraic_ratCast ℚ _).mul hα_alg
  have hdeg_cos1 : (minpoly ℚ (Complex.cyclotomicCos n 1 : ℂ)).natDegree = 3 := by
    rw [← minpoly_cyclotomicCos_eq_one hn0 hcop, ← natDegree_minpoly_two_mul hcosk_alg, ← hαC,
      minpoly_rat_ofReal, hdegα]
  have htot : n.totient = 6 := by
    rw [← Complex.two_mul_card_cyclotomicGalOrbit_cos (by omega : 3 ≤ n),
      card_cyclotomicGalOrbit_cos_eq_natDegree hn0, hdeg_cos1]
  have hn_mem : n ∈ ({7, 14, 9, 18} : Finset ℕ) := by
    have hmem := totient_eq_six_iff.mp htot
    fin_cases hmem <;> simp
  exact ⟨n, hn_mem, k, hk1, hkn, hcop, hα_cos⟩

end TotientAndDichotomy

section Discriminant49And81

private lemma integralPrimitiveElement_of_cubic {K : Type*} [Field K] [NumberField K]
    [Algebra K ℝ] (hcubic : Module.finrank ℚ K = 3) {a : K} {x : ℝ}
    (ha : algebraMap K ℝ a = x) {P : ℤ[X]} (hP_mon : P.Monic) (hP_deg : P.natDegree = 3)
    (hP_irr : Irreducible (P.map (algebraMap ℤ ℚ))) (hP_ev : aeval x P = 0) :
    ∃ t : TauCeti.NumberField.IntegralPrimitiveElement K, minpoly ℤ t.1 = P := by
  have hx_min : minpoly ℤ x = P := minpoly_int_eq_of_irreducible_rat hP_mon hP_irr hP_ev
  have ha_int : IsIntegral ℤ a := by
    rw [← isIntegral_algebraMap_iff (B := ℝ), ha]
    exact ⟨P, hP_mon, hP_ev⟩
  let aO : 𝓞 K := ⟨a, ha_int⟩
  have ha_min : minpoly ℤ a = P := by
    rw [← ha] at hx_min
    have h2 : minpoly ℤ (algebraMap K ℝ a) = minpoly ℤ a :=
      minpoly.algHom_eq ((Algebra.ofId K ℝ).restrictScalars ℤ) (RingHom.injective _) a
    exact h2.symm.trans hx_min
  have haO_min : minpoly ℤ aO = P := by
    have h1 : minpoly ℤ (algebraMap (𝓞 K) K aO) = minpoly ℤ aO :=
      minpoly.algHom_eq ((Algebra.ofId (𝓞 K) K).restrictScalars ℤ) Subtype.val_injective aO
    change minpoly ℤ a = minpoly ℤ aO at h1
    exact h1.symm.trans ha_min
  have ha_deg : (minpoly ℚ a).natDegree = 3 := by
    rw [ha_int.natDegree_minpoly_rat_eq, ha_min, hP_deg]
  have hadj : Algebra.adjoin ℚ {a} = ⊤ := by
    have htop : ℚ⟮a⟯ = ⊤ := IntermediateField.eq_of_le_of_finrank_le le_top <| by
      rw [IntermediateField.finrank_top', hcubic,
        IntermediateField.adjoin.finrank ha_int.tower_top, ha_deg]
    exact (IntermediateField.adjoin_simple_eq_top_iff_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic a)).mp htop
  exact ⟨⟨aO, hadj⟩, haO_min⟩

private lemma two_mul_cos_two_pi_div_eq_add_inv {n : ℕ} (hn0 : n ≠ 0) :
    algebraMap ℝ ℂ (2 * Real.cos (2 * Real.pi / n)) =
      Complex.exp (2 * Real.pi * Complex.I / n) +
        (Complex.exp (2 * Real.pi * Complex.I / n))⁻¹ := by
  have h1 : Complex.cyclotomicCos n 1 = Real.cos (2 * Real.pi / n) := by
    rw [Complex.cyclotomicCos_def]; ring_nf
  have h2 := Complex.ofReal_cyclotomicCos hn0 1
  rw [h1] at h2
  simp only [zpow_one, zpow_neg] at h2
  rw [Complex.coe_algebraMap, Complex.ofReal_mul, Complex.ofReal_ofNat, h2]; ring

private lemma two_mul_cos_two_mul_pi_div_seven_root :
    aeval (2 * Real.cos (2 * Real.pi / 7)) (X ^ 3 + X ^ 2 - 2 * X - 1 : ℤ[X]) = 0 := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / ((7 : ℕ) : ℂ))
  have hprim : IsPrimitiveRoot ζ 7 := Complex.isPrimitiveRoot_exp 7 (by decide)
  have hζ_ne0 : ζ ≠ 0 := hprim.ne_zero (by decide)
  have hζ_ne1 : ζ ≠ 1 := fun h1 ↦ by
    have := Nat.le_of_dvd zero_lt_one (hprim.dvd_of_pow_eq_one 1 (by simp [h1]))
    omega
  have hcyc : ζ ^ 6 + ζ ^ 5 + ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0 := by
    have hmul : (ζ - 1) * (ζ ^ 6 + ζ ^ 5 + ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1) = 0 := by
      calc (ζ - 1) * (ζ ^ 6 + ζ ^ 5 + ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1)
          = ζ ^ 7 - 1 := by ring
        _ = 0 := sub_eq_zero.mpr hprim.pow_eq_one
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hζ_ne1)
  have hcos : algebraMap ℝ ℂ (2 * Real.cos (2 * Real.pi / 7)) = ζ + ζ⁻¹ :=
    two_mul_cos_two_pi_div_eq_add_inv (by decide : 7 ≠ 0)
  have haevalC :
      algebraMap ℝ ℂ
        (aeval (2 * Real.cos (2 * Real.pi / 7)) (X ^ 3 + X ^ 2 - 2 * X - 1 : ℤ[X])) = 0 := by
    rw [← Polynomial.aeval_algebraMap_apply ℂ (2 * Real.cos (2 * Real.pi / 7)), hcos]
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_one, aeval_X]
    have hmul :
        ζ ^ 3 * ((ζ + ζ⁻¹) ^ 3 + (ζ + ζ⁻¹) ^ 2 - 2 * (ζ + ζ⁻¹) - 1) =
          ζ ^ 6 + ζ ^ 5 + ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 := by
      field_simp [hζ_ne0]; ring
    rw [hcyc] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 3 hζ_ne0)
  exact Complex.ofReal_injective haevalC

private lemma two_mul_cos_two_mul_pi_div_nine_root :
    aeval (2 * Real.cos (2 * Real.pi / 9)) (X ^ 3 - 3 * X + 1 : ℤ[X]) = 0 := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / ((9 : ℕ) : ℂ))
  have hprim : IsPrimitiveRoot ζ 9 := Complex.isPrimitiveRoot_exp 9 (by decide)
  have hζ_ne0 : ζ ≠ 0 := hprim.ne_zero (by decide)
  have hζ3_ne1 : ζ ^ 3 ≠ 1 := fun h1 ↦ by
    have := Nat.le_of_dvd (by decide) (hprim.dvd_of_pow_eq_one 3 h1)
    omega
  have hcyc : ζ ^ 6 + ζ ^ 3 + 1 = 0 := by
    have hmul : (ζ ^ 3 - 1) * (ζ ^ 6 + ζ ^ 3 + 1) = 0 := by
      calc (ζ ^ 3 - 1) * (ζ ^ 6 + ζ ^ 3 + 1) = ζ ^ 9 - 1 := by ring
        _ = 0 := sub_eq_zero.mpr hprim.pow_eq_one
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hζ3_ne1)
  have hcos : algebraMap ℝ ℂ (2 * Real.cos (2 * Real.pi / 9)) = ζ + ζ⁻¹ :=
    two_mul_cos_two_pi_div_eq_add_inv (by decide : 9 ≠ 0)
  have haevalC :
      algebraMap ℝ ℂ
        (aeval (2 * Real.cos (2 * Real.pi / 9)) (X ^ 3 - 3 * X + 1 : ℤ[X])) = 0 := by
    rw [← Polynomial.aeval_algebraMap_apply ℂ (2 * Real.cos (2 * Real.pi / 9)), hcos]
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_one, aeval_X]
    have hmul : ζ ^ 3 * ((ζ + ζ⁻¹) ^ 3 - 3 * (ζ + ζ⁻¹) + 1) = ζ ^ 6 + ζ ^ 3 + 1 := by
      field_simp [hζ_ne0]; ring
    rw [hcyc] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 3 hζ_ne0)
  exact Complex.ofReal_injective haevalC

private lemma two_mul_cos_double (θ : ℝ) :
    2 * Real.cos (2 * θ) = (2 * Real.cos θ) ^ 2 - 2 := by
  have h : Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 - 1 := by
    rw [two_mul, Real.cos_add, ← sq, ← sq, Real.sin_sq]; ring
  linarith

private lemma seven_cos_doubling :
    2 * Real.cos (4 * Real.pi / 7) = (2 * Real.cos (2 * Real.pi / 7)) ^ 2 - 2 ∧
      2 * Real.cos (6 * Real.pi / 7) = (2 * Real.cos (4 * Real.pi / 7)) ^ 2 - 2 ∧
      2 * Real.cos (2 * Real.pi / 7) = (2 * Real.cos (6 * Real.pi / 7)) ^ 2 - 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [show (4 * Real.pi / 7 : ℝ) = 2 * (2 * Real.pi / 7) by ring, two_mul_cos_double]
  · rw [show (6 * Real.pi / 7 : ℝ) = 2 * Real.pi - 2 * (4 * Real.pi / 7) by ring,
      Real.cos_two_pi_sub, two_mul_cos_double]
  · rw [show (2 * Real.pi / 7 : ℝ) = 2 * Real.pi - 2 * (6 * Real.pi / 7) by ring,
      Real.cos_two_pi_sub, two_mul_cos_double]

private lemma nine_cos_doubling :
    2 * Real.cos (4 * Real.pi / 9) = (2 * Real.cos (2 * Real.pi / 9)) ^ 2 - 2 ∧
      2 * Real.cos (8 * Real.pi / 9) = (2 * Real.cos (4 * Real.pi / 9)) ^ 2 - 2 ∧
      2 * Real.cos (2 * Real.pi / 9) = (2 * Real.cos (8 * Real.pi / 9)) ^ 2 - 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [show (4 * Real.pi / 9 : ℝ) = 2 * (2 * Real.pi / 9) by ring, two_mul_cos_double]
  · rw [show (8 * Real.pi / 9 : ℝ) = 2 * (4 * Real.pi / 9) by ring, two_mul_cos_double]
  · rw [show (2 * Real.pi / 9 : ℝ) = 2 * Real.pi - 2 * (8 * Real.pi / 9) by ring,
      Real.cos_two_pi_sub, two_mul_cos_double]

private lemma mem_six_cos_set {x a b c : ℝ}
    (h : x = a ∨ x = b ∨ x = c ∨ x = -a ∨ x = -b ∨ x = -c) :
    2 * x ∈ ({2 * a, 2 * b, 2 * c, -(2 * a), -(2 * b), -(2 * c)} : Set ℝ) := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

open Real in
private lemma cos_seven_or_fourteen_values {n k : ℕ} (hn : n ∈ ({7, 14} : Finset ℕ))
    (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) (hcop : Nat.Coprime k n) :
    2 * cos (2 * (k : ℝ) * Real.pi / n) ∈
      ({2 * cos (2 * Real.pi / 7), 2 * cos (4 * Real.pi / 7), 2 * cos (6 * Real.pi / 7),
        -(2 * cos (2 * Real.pi / 7)), -(2 * cos (4 * Real.pi / 7)),
        -(2 * cos (6 * Real.pi / 7))} : Set ℝ) := by
  refine mem_six_cos_set ?_
  fin_cases hn <;> interval_cases k <;> (try exact absurd hcop (by decide)) <;> push_cast
  · left; simp
  · right; left; congr 1; ring
  · right; right; left; congr 1; ring
  · right; right; left; rw [← cos_two_pi_sub]; congr 1; ring
  · right; left; rw [← cos_two_pi_sub]; congr 1; ring
  · left; rw [← cos_two_pi_sub]; congr 1; ring
  · right; right; right; right; right; rw [← cos_pi_sub]; congr 1; ring
  · right; right; right; right; left; rw [← cos_pi_sub]; congr 1; ring
  · right; right; right; left; rw [← cos_pi_sub]; congr 1; ring
  · right; right; right; left; rw [← cos_add_pi]; congr 1; ring
  · right; right; right; right; left; rw [← cos_add_pi]; congr 1; ring
  · right; right; right; right; right; rw [← cos_add_pi]; congr 1; ring

open Real in
private lemma cos_nine_or_eighteen_values {n k : ℕ} (hn : n ∈ ({9, 18} : Finset ℕ))
    (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) (hcop : Nat.Coprime k n) :
    2 * cos (2 * (k : ℝ) * Real.pi / n) ∈
      ({2 * cos (2 * Real.pi / 9), 2 * cos (4 * Real.pi / 9), 2 * cos (8 * Real.pi / 9),
        -(2 * cos (2 * Real.pi / 9)), -(2 * cos (4 * Real.pi / 9)),
        -(2 * cos (8 * Real.pi / 9))} : Set ℝ) := by
  refine mem_six_cos_set ?_
  fin_cases hn <;> interval_cases k <;> (try exact absurd hcop (by decide)) <;> push_cast
  · left; simp
  · right; left; congr 1; ring
  · right; right; left; congr 1; ring
  · right; right; left; rw [← cos_two_pi_sub]; congr 1; ring
  · right; left; rw [← cos_two_pi_sub]; congr 1; ring
  · left; rw [← cos_two_pi_sub]; congr 1; ring
  · right; right; right; right; right; rw [← cos_pi_sub]; congr 1; ring
  · right; right; right; right; left; rw [← cos_pi_sub]; congr 1; ring
  · right; right; right; left; rw [← cos_pi_sub]; congr 1; ring
  · right; right; right; left; rw [← cos_add_pi]; congr 1; ring
  · right; right; right; right; left; rw [← cos_add_pi]; congr 1; ring
  · right; right; right; right; right; rw [← cos_add_pi]; congr 1; ring

private lemma two_mul_cos_signs_seven :
    0 < 2 * Real.cos (2 * Real.pi / 7) ∧
      2 * Real.cos (4 * Real.pi / 7) < 0 ∧
      2 * Real.cos (6 * Real.pi / 7) < 0 := by
  have hpi := Real.pi_pos
  have h1 := Real.cos_pos_of_mem_Ioo (x := 2 * Real.pi / 7) ⟨by linarith, by linarith⟩
  have h2 := Real.cos_pos_of_mem_Ioo (x := 3 * Real.pi / 7) ⟨by linarith, by linarith⟩
  have h3 := Real.cos_pos_of_mem_Ioo (x := Real.pi / 7) ⟨by linarith, by linarith⟩
  have heq2 : Real.cos (4 * Real.pi / 7) = -Real.cos (3 * Real.pi / 7) := by
    rw [show (4 * Real.pi / 7 : ℝ) = Real.pi - 3 * Real.pi / 7 by ring, Real.cos_pi_sub]
  have heq3 : Real.cos (6 * Real.pi / 7) = -Real.cos (Real.pi / 7) := by
    rw [show (6 * Real.pi / 7 : ℝ) = Real.pi - Real.pi / 7 by ring, Real.cos_pi_sub]
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma two_mul_cos_signs_nine :
    0 < 2 * Real.cos (2 * Real.pi / 9) ∧
      0 < 2 * Real.cos (4 * Real.pi / 9) ∧
      2 * Real.cos (8 * Real.pi / 9) < 0 := by
  have hpi := Real.pi_pos
  have h1 := Real.cos_pos_of_mem_Ioo (x := 2 * Real.pi / 9) ⟨by linarith, by linarith⟩
  have h2 := Real.cos_pos_of_mem_Ioo (x := 4 * Real.pi / 9) ⟨by linarith, by linarith⟩
  have h3 := Real.cos_pos_of_mem_Ioo (x := Real.pi / 9) ⟨by linarith, by linarith⟩
  have heq3 : Real.cos (8 * Real.pi / 9) = -Real.cos (Real.pi / 9) := by
    rw [show (8 * Real.pi / 9 : ℝ) = Real.pi - Real.pi / 9 by ring, Real.cos_pi_sub]
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma cos_orbit_closure {K : Type*} [Field K] [Algebra K ℝ] {c₁ c₂ c₃ : ℝ}
    (h23 : c₃ = c₂ ^ 2 - 2) (h31 : c₁ = c₃ ^ 2 - 2) {α : ℝ}
    (hα : α ∈ Set.range (algebraMap K ℝ))
    (hmem : α ∈ ({c₁, c₂, c₃, -c₁, -c₂, -c₃} : Set ℝ)) :
    c₁ ∈ Set.range (algebraMap K ℝ) := by
  rcases hα with ⟨a, rfl⟩
  rcases hmem with h | h | h | h | h | h
  · exact ⟨a, h⟩
  · exact ⟨(a ^ 2 - 2) ^ 2 - 2, by simp only [map_sub, map_pow, map_ofNat]; rw [h, ← h23, ← h31]⟩
  · exact ⟨a ^ 2 - 2, by simp only [map_sub, map_pow, map_ofNat]; rw [h, ← h31]⟩
  · exact ⟨-a, by rw [map_neg, h]; ring⟩
  · refine ⟨((-a) ^ 2 - 2) ^ 2 - 2, ?_⟩
    simp only [map_sub, map_pow, map_neg, map_ofNat]
    rw [neg_sq, show (algebraMap K ℝ a) ^ 2 = c₂ ^ 2 by rw [h]; ring, ← h23, ← h31]
  · refine ⟨(-a) ^ 2 - 2, ?_⟩
    simp only [map_sub, map_pow, map_neg, map_ofNat]
    rw [neg_sq, show (algebraMap K ℝ a) ^ 2 = c₃ ^ 2 by rw [h]; ring, ← h31]

private lemma discr_eq_49_of_cubic_seven {K : Type*} [Field K] [NumberField K] [Algebra K ℝ]
    (hcubic : Module.finrank ℚ K = 3)
    (h7 : ∃ α ∈ rootOfUnityTraceSet K, ∃ n ∈ ({7, 14} : Finset ℕ), ∃ k : ℕ,
      1 ≤ k ∧ k ≤ n - 1 ∧ Nat.Coprime k n ∧ α = 2 * Real.cos (2 * (k : ℝ) * Real.pi / n)) :
    NumberField.discr K = 49 ∧ 2 * Real.cos (2 * Real.pi / 7) ∈ Set.range (algebraMap K ℝ) := by
  rcases h7 with ⟨α, ⟨_, a₀, ha₀⟩, n, hn, k, hk1, hkn, hcop, hα_eq⟩
  obtain ⟨_, hd2, hd3⟩ := seven_cos_doubling
  have hmem := cos_seven_or_fourteen_values hn hk1 hkn hcop
  rw [← hα_eq] at hmem
  obtain ⟨a, ha⟩ := cos_orbit_closure hd2 hd3 ⟨a₀, ha₀⟩ hmem
  let P7 : ℤ[X] := X ^ 3 + X ^ 2 - 2 * X - 1
  have hP7_mon : P7.Monic := by dsimp only [P7]; monicity!
  have hP7_deg : P7.natDegree = 3 := by dsimp only [P7]; compute_degree!
  have hP7_irr : Irreducible (P7.map (algebraMap ℤ ℚ)) := by
    refine Monic.irreducible_map_of_natDegree_eq_three hP7_mon hP7_deg fun m hm ↦ ?_
    have hm_ev : m ^ 3 + m ^ 2 - 2 * m - 1 = 0 := by
      dsimp only [P7] at hm
      simpa [eval_sub, eval_add, eval_mul, eval_pow, eval_ofNat, eval_X, eval_one] using hm
    have hdvd : m ∣ 1 := ⟨m ^ 2 + m - 2, by
      calc (1 : ℤ) = m * (m ^ 2 + m - 2) - (m ^ 3 + m ^ 2 - 2 * m - 1) := by ring
        _ = m * (m ^ 2 + m - 2) := by rw [hm_ev, sub_zero]⟩
    rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hdvd) with rfl | rfl <;> norm_num at hm_ev
  obtain ⟨t, ht_min⟩ := integralPrimitiveElement_of_cubic hcubic ha hP7_mon
    hP7_deg hP7_irr two_mul_cos_two_mul_pi_div_seven_root
  have hP7_discr : P7.discr = 49 := by
    dsimp only [P7]
    rw [Polynomial.discr_of_degree_eq_three (by compute_degree!)]
    norm_num [coeff_add, coeff_sub, coeff_X_pow, coeff_ofNat_mul, coeff_X, coeff_one]
  have hform := t.discr_minpoly_eq_index_sq_mul_discr
  rw [ht_min, hP7_discr] at hform
  have hm_gt : 2 < |NumberField.discr K| := NumberField.abs_discr_gt_two (by omega)
  have hidx_dvd : t.index ∣ 7 := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    (Int.ofNat_dvd.mp ⟨NumberField.discr K, by push_cast; exact hform⟩)
  have hidx1 : t.index = 1 := by
    rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp hidx_dvd with h1 | h7'
    · exact h1
    · rw [h7'] at hform; norm_num at hform
      have hd1 : NumberField.discr K = 1 := by linarith
      rw [hd1] at hm_gt; norm_num at hm_gt
  rw [hidx1] at hform; norm_num at hform
  exact ⟨by linarith, ⟨a, ha⟩⟩

private lemma discr_eq_81_of_cubic_nine {K : Type*} [Field K] [NumberField K] [Algebra K ℝ]
    (hcubic : Module.finrank ℚ K = 3)
    (h9 : ∃ α ∈ rootOfUnityTraceSet K, ∃ n ∈ ({9, 18} : Finset ℕ), ∃ k : ℕ,
      1 ≤ k ∧ k ≤ n - 1 ∧ Nat.Coprime k n ∧ α = 2 * Real.cos (2 * (k : ℝ) * Real.pi / n)) :
    NumberField.discr K = 81 ∧ 2 * Real.cos (2 * Real.pi / 9) ∈ Set.range (algebraMap K ℝ) := by
  rcases h9 with ⟨α, ⟨_, a₀, ha₀⟩, n, hn, k, hk1, hkn, hcop, hα_eq⟩
  obtain ⟨_, hd2, hd3⟩ := nine_cos_doubling
  have hmem := cos_nine_or_eighteen_values hn hk1 hkn hcop
  rw [← hα_eq] at hmem
  obtain ⟨a, ha⟩ := cos_orbit_closure hd2 hd3 ⟨a₀, ha₀⟩ hmem
  let P9 : ℤ[X] := X ^ 3 - 3 * X + 1
  let Q9 : ℤ[X] := X ^ 3 - 3 * X ^ 2 + 3
  have hQ9_eq : P9.comp (X - 1) = Q9 := by
    dsimp only [P9, Q9]
    simp only [sub_comp, add_comp, mul_comp, pow_comp, X_comp, ofNat_comp, one_comp]; ring
  have hQ9_eval : aeval (2 * Real.cos (2 * Real.pi / 9) + 1) Q9 = 0 := by
    rw [← hQ9_eq, aeval_comp]
    simp only [map_sub, aeval_X, map_one, add_sub_cancel_right]
    exact two_mul_cos_two_mul_pi_div_nine_root
  have hQ9_mon : Q9.Monic := by dsimp only [Q9]; monicity!
  have hQ9_deg : Q9.natDegree = 3 := by dsimp only [Q9]; compute_degree!
  have hQ9_irr : Irreducible (Q9.map (algebraMap ℤ ℚ)) := by
    refine Monic.irreducible_map_of_natDegree_eq_three hQ9_mon hQ9_deg fun m hm ↦ ?_
    have hm_ev : m ^ 3 - 3 * m ^ 2 + 3 = 0 := by
      dsimp only [Q9] at hm
      simpa [eval_sub, eval_add, eval_mul, eval_pow, eval_ofNat, eval_X] using hm
    have hdvdZ : (m ^ 2 : ℤ) ∣ 3 := ⟨3 - m, by
      calc (3 : ℤ) = m ^ 2 * (3 - m) + (m ^ 3 - 3 * m ^ 2 + 3) := by ring
        _ = m ^ 2 * (3 - m) := by rw [hm_ev, add_zero]⟩
    have hsq_le : m ^ 2 ≤ 3 := Int.le_of_dvd (by decide) hdvdZ
    have hlo : -2 < m := by nlinarith
    have hhi : m < 2 := by nlinarith
    interval_cases m <;> norm_num at hm_ev
  obtain ⟨t, ht_min⟩ := integralPrimitiveElement_of_cubic hcubic
    (show algebraMap K ℝ (a + 1) = 2 * Real.cos (2 * Real.pi / 9) + 1 by
      rw [map_add, map_one, ha])
    hQ9_mon hQ9_deg hQ9_irr hQ9_eval
  have hnot3 : ¬ 3 ∣ t.index := by
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    let H : ℤ[X] := -X ^ 2 + 1
    refine t.not_dvd_index_of_forall_eq_one_or_not_dvd_map
      (ι := Unit) (φ := fun _ ↦ (X : (ZMod 3)[X])) (e := fun _ ↦ 3) (Φ := fun _ ↦ X) (H := H)
      (fun _ ↦ irreducible_X) (fun _ ↦ monic_X) (Function.injective_of_subsingleton _)
      (fun _ ↦ by decide) (fun _ ↦ by simp) ?_ ?_
    · change C (3 : ℤ) * (-X ^ 2 + 1) = minpoly ℤ t.1 - ∏ _ : Unit, (X : ℤ[X]) ^ 3
      rw [ht_min, Fintype.prod_unique]; dsimp only [Q9]
      rw [show (C (3 : ℤ) : ℤ[X]) = 3 from by simp]; ring
    · intro _; right; rintro ⟨q, hq⟩
      have hev := congrArg (eval (0 : ZMod 3)) hq
      dsimp only [H] at hev; simp at hev
  have hQ9_discr : Q9.discr = 81 := by
    dsimp only [Q9]; rw [Polynomial.discr_of_degree_eq_three (by compute_degree!)]
    norm_num [coeff_add, coeff_sub, coeff_X_pow, coeff_ofNat_mul]
  have hform := t.discr_minpoly_eq_index_sq_mul_discr
  rw [ht_min, hQ9_discr] at hform
  have hidx_dvd : t.index ∣ 3 ^ 2 := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    (Int.ofNat_dvd.mp ⟨NumberField.discr K, by push_cast; exact hform⟩)
  obtain ⟨m, _, htm⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp hidx_dvd
  have hidx1 : t.index = 1 := by
    interval_cases m
    · exact htm
    · exact absurd ⟨1, by omega⟩ hnot3
    · exact absurd ⟨3, by omega⟩ hnot3
  rw [hidx1] at hform; norm_num at hform
  exact ⟨by linarith, ⟨a, ha⟩⟩

/-- **Remark 2.3 (discriminant 49 case, `main.tex:395-401`)**: if `K` is a real cubic
number field whose `rootOfUnityTraceSet K` contains an element with `n ∈ {7, 14}`, then
`NumberField.discr K = 49` and
`rootOfUnityTraceSet K = {-2 * cos(4π/7), 1, 2 * cos(2π/7), -2 * cos(6π/7)}`. -/
theorem remark_2_3_discr_49 {K : Type*} [Field K] [NumberField K]
    [Algebra K ℝ] (hcubic : Module.finrank ℚ K = 3)
    (h7 : ∃ α ∈ rootOfUnityTraceSet K, ∃ n ∈ ({7, 14} : Finset ℕ), ∃ k : ℕ,
      1 ≤ k ∧ k ≤ n - 1 ∧ Nat.Coprime k n ∧ α = 2 * Real.cos (2 * (k : ℝ) * Real.pi / n)) :
    NumberField.discr K = 49 ∧
      rootOfUnityTraceSet K =
        {-2 * Real.cos (4 * Real.pi / 7), 1, 2 * Real.cos (2 * Real.pi / 7),
          -2 * Real.cos (6 * Real.pi / 7)} := by
  obtain ⟨hdiscr, ⟨a, ha⟩⟩ := discr_eq_49_of_cubic_seven hcubic h7
  refine ⟨hdiscr, Set.Subset.antisymm ?_ ?_⟩
  · intro α hα
    by_cases h1 : α = 1
    · simp [h1]
    obtain ⟨n, hn_mem, k, hk1, hkn, hcop, hα_eq⟩ :=
      (mem_rootOfUnityTraceSet_cubic_dichotomy hcubic hα).2 h1
    have hn_not9 : n ∉ ({9, 18} : Finset ℕ) := fun hn9 ↦ by
      have h81 := (discr_eq_81_of_cubic_nine hcubic ⟨α, hα, n, hn9, k, hk1, hkn, hcop, hα_eq⟩).1
      omega
    have hn7 : n ∈ ({7, 14} : Finset ℕ) := by fin_cases hn_mem <;> simp_all
    have hmem := cos_seven_or_fourteen_values hn7 hk1 hkn hcop
    rw [← hα_eq] at hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    have hpos := hα.1.pos
    obtain ⟨hs1, hs2, hs3⟩ := two_mul_cos_signs_seven
    rcases hmem with h | h | h | h | h | h <;>
      first | (simp [h, neg_mul]; done) | (exfalso; linarith)
  · intro α hα
    obtain ⟨hs1, hs2, hs3⟩ := two_mul_cos_signs_seven
    obtain ⟨hd1, hd2, _⟩ := seven_cos_doubling
    have ha2_eq : algebraMap K ℝ (-(a ^ 2 - 2)) = -2 * Real.cos (4 * Real.pi / 7) := by
      simp only [map_neg, map_sub, map_pow, map_ofNat, ha, ← hd1]; ring
    have ha3_eq : algebraMap K ℝ (-((a ^ 2 - 2) ^ 2 - 2)) = -2 * Real.cos (6 * Real.pi / 7) := by
      simp only [map_neg, map_sub, map_pow, map_ofNat, ha, ← hd1, ← hd2]; ring
    rcases hα with rfl | rfl | rfl | rfl
    · refine ⟨⟨by linarith, 14, 3, by decide, by decide, by decide, by decide, ?_⟩,
        -(a ^ 2 - 2), ha2_eq⟩
      push_cast
      rw [show (2 * 3 * Real.pi / 14 : ℝ) = Real.pi - 4 * Real.pi / 7 by ring,
        Real.cos_pi_sub]; ring
    · exact one_mem_rootOfUnityTraceSet K
    · exact ⟨⟨hs1, 7, 1, by decide, by decide, by decide, by decide, by ring_nf⟩, a, ha⟩
    · refine ⟨⟨by linarith, 14, 1, by decide, by decide, by decide, by decide, ?_⟩,
        -((a ^ 2 - 2) ^ 2 - 2), ha3_eq⟩
      push_cast
      rw [show (2 * 1 * Real.pi / 14 : ℝ) = Real.pi - 6 * Real.pi / 7 by ring,
        Real.cos_pi_sub]; ring

/-- **Remark 2.3 (discriminant 81 case, `main.tex:395-406`)**: if `K` is a real cubic
number field whose `rootOfUnityTraceSet K` contains an element with `n ∈ {9, 18}`, then
`NumberField.discr K = 81` and
`rootOfUnityTraceSet K = {2 * cos(4π/9), 1, 2 * cos(2π/9), -2 * cos(8π/9)}`. -/
theorem remark_2_3_discr_81 {K : Type*} [Field K] [NumberField K]
    [Algebra K ℝ] (hcubic : Module.finrank ℚ K = 3)
    (h9 : ∃ α ∈ rootOfUnityTraceSet K, ∃ n ∈ ({9, 18} : Finset ℕ), ∃ k : ℕ,
      1 ≤ k ∧ k ≤ n - 1 ∧ Nat.Coprime k n ∧ α = 2 * Real.cos (2 * (k : ℝ) * Real.pi / n)) :
    NumberField.discr K = 81 ∧
      rootOfUnityTraceSet K =
        {2 * Real.cos (4 * Real.pi / 9), 1, 2 * Real.cos (2 * Real.pi / 9),
          -2 * Real.cos (8 * Real.pi / 9)} := by
  obtain ⟨hdiscr, ⟨a, ha⟩⟩ := discr_eq_81_of_cubic_nine hcubic h9
  refine ⟨hdiscr, Set.Subset.antisymm ?_ ?_⟩
  · intro α hα
    by_cases h1 : α = 1
    · simp [h1]
    obtain ⟨n, hn_mem, k, hk1, hkn, hcop, hα_eq⟩ :=
      (mem_rootOfUnityTraceSet_cubic_dichotomy hcubic hα).2 h1
    have hn_not7 : n ∉ ({7, 14} : Finset ℕ) := fun hn7 ↦ by
      have h49 := (discr_eq_49_of_cubic_seven hcubic ⟨α, hα, n, hn7, k, hk1, hkn, hcop, hα_eq⟩).1
      omega
    have hn9 : n ∈ ({9, 18} : Finset ℕ) := by fin_cases hn_mem <;> simp_all
    have hmem := cos_nine_or_eighteen_values hn9 hk1 hkn hcop
    rw [← hα_eq] at hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    have hpos := hα.1.pos
    obtain ⟨hs1, hs2, hs3⟩ := two_mul_cos_signs_nine
    rcases hmem with h | h | h | h | h | h <;>
      first | (simp [h, neg_mul]; done) | (exfalso; linarith)
  · intro α hα
    obtain ⟨hs1, hs2, hs3⟩ := two_mul_cos_signs_nine
    obtain ⟨hd1, hd2, _⟩ := nine_cos_doubling
    have ha2_eq : algebraMap K ℝ (a ^ 2 - 2) = 2 * Real.cos (4 * Real.pi / 9) := by
      simp only [map_sub, map_pow, map_ofNat, ha, ← hd1]
    have ha3_eq : algebraMap K ℝ (-((a ^ 2 - 2) ^ 2 - 2)) = -2 * Real.cos (8 * Real.pi / 9) := by
      simp only [map_neg, map_sub, map_pow, map_ofNat, ha, ← hd1, ← hd2]; ring
    rcases hα with rfl | rfl | rfl | rfl
    · exact ⟨⟨hs2, 9, 2, by decide, by decide, by decide, by decide, by ring_nf⟩,
        a ^ 2 - 2, ha2_eq⟩
    · exact one_mem_rootOfUnityTraceSet K
    · exact ⟨⟨hs1, 9, 1, by decide, by decide, by decide, by decide, by ring_nf⟩, a, ha⟩
    · refine ⟨⟨by linarith, 18, 1, by decide, by decide, by decide, by decide, ?_⟩,
        -((a ^ 2 - 2) ^ 2 - 2), ha3_eq⟩
      push_cast
      rw [show (2 * 1 * Real.pi / 18 : ℝ) = Real.pi - 8 * Real.pi / 9 by ring,
        Real.cos_pi_sub]; ring

/-- **Remark 2.3 (trivial `U_K` outside discriminants 49 and 81, `main.tex:407`)**: if `K` is a
real cubic field with `NumberField.discr K ≠ 49` and `NumberField.discr K ≠ 81`, then
`rootOfUnityTraceSet K = {1}`. -/
theorem remark_2_3_discr_not_49_81 {K : Type*} [Field K] [NumberField K]
    [Algebra K ℝ] (hcubic : Module.finrank ℚ K = 3)
    (h49 : NumberField.discr K ≠ 49) (h81 : NumberField.discr K ≠ 81) :
    rootOfUnityTraceSet K = {1} := by
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr (one_mem_rootOfUnityTraceSet K))
  intro α hα
  by_contra hne
  obtain ⟨n, hn_mem, k, hk1, hkn, hcop, hα_eq⟩ :=
    (mem_rootOfUnityTraceSet_cubic_dichotomy hcubic hα).2 hne
  have h7' (hn : n ∈ ({7, 14} : Finset ℕ)) : False :=
    h49 (discr_eq_49_of_cubic_seven hcubic ⟨α, hα, n, hn, k, hk1, hkn, hcop, hα_eq⟩).1
  have h9' (hn : n ∈ ({9, 18} : Finset ℕ)) : False :=
    h81 (discr_eq_81_of_cubic_nine hcubic ⟨α, hα, n, hn, k, hk1, hkn, hcop, hα_eq⟩).1
  fin_cases hn_mem
  · exact h7' (by decide)
  · exact h7' (by decide)
  · exact h9' (by decide)
  · exact h9' (by decide)

end Discriminant49And81

section SmallestCubicSalem

/-- The minimal polynomial `X ^ 3 - 4 * X - 1` of the smallest cubic Salem trace number. -/
@[expose] noncomputable def smallestCubicSalemTracePoly : ℤ[X] :=
  X ^ 3 - 4 * X - 1

/-- Definitional unfolding of `smallestCubicSalemTracePoly`. -/
lemma smallestCubicSalemTracePoly_def :
    smallestCubicSalemTracePoly = X ^ 3 - 4 * X - 1 := rfl

/-- The minimal polynomial `X ^ 6 - X ^ 4 - X ^ 3 - X ^ 2 + 1` of the smallest degree-`6` Salem
number. -/
@[expose] noncomputable def smallestCubicSalemPoly : ℤ[X] :=
  X ^ 6 - X ^ 4 - X ^ 3 - X ^ 2 + 1

/-- Definitional unfolding of `smallestCubicSalemPoly`. -/
lemma smallestCubicSalemPoly_def :
    smallestCubicSalemPoly = X ^ 6 - X ^ 4 - X ^ 3 - X ^ 2 + 1 := rfl

private lemma natDegree_smallestCubicSalemTracePoly :
    smallestCubicSalemTracePoly.natDegree = 3 := by
  rw [smallestCubicSalemTracePoly_def]
  have hle : (X ^ 3 - 4 * X - 1 : ℤ[X]).natDegree ≤ 3 := by compute_degree!
  have hc : (X ^ 3 - 4 * X - 1 : ℤ[X]).coeff 3 = 1 := by
    simp [coeff_X_pow, coeff_ofNat_mul, coeff_X, coeff_one]
  exact le_antisymm hle (le_natDegree_of_ne_zero (by rw [hc]; decide))

private lemma monic_smallestCubicSalemTracePoly : smallestCubicSalemTracePoly.Monic := by
  rw [Monic.def, leadingCoeff, natDegree_smallestCubicSalemTracePoly,
    smallestCubicSalemTracePoly_def]
  simp [coeff_X_pow, coeff_ofNat_mul, coeff_X, coeff_one]

private lemma irreducible_smallestCubicSalemTracePoly_rat :
    Irreducible (smallestCubicSalemTracePoly.map (algebraMap ℤ ℚ)) := by
  refine Monic.irreducible_map_of_natDegree_eq_three monic_smallestCubicSalemTracePoly
    natDegree_smallestCubicSalemTracePoly fun m hm ↦ ?_
  have hm_ev : m ^ 3 - 4 * m - 1 = 0 := by
    rw [smallestCubicSalemTracePoly_def] at hm
    simpa [eval_sub, eval_mul, eval_pow, eval_ofNat, eval_X, eval_one] using hm
  have hdvd : m ∣ 1 := ⟨m ^ 2 - 4, by
    calc (1 : ℤ) = m * (m ^ 2 - 4) - (m ^ 3 - 4 * m - 1) := by ring
      _ = m * (m ^ 2 - 4) := by rw [hm_ev, sub_zero]⟩
  rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hdvd) with rfl | rfl <;> norm_num at hm_ev

private lemma discr_smallestCubicSalemTracePoly : smallestCubicSalemTracePoly.discr = 229 := by
  rw [smallestCubicSalemTracePoly_def, Polynomial.discr_of_degree_eq_three (by compute_degree!)]
  norm_num [coeff_sub, coeff_X_pow, coeff_ofNat_mul, coeff_X, coeff_one]

private lemma exists_root_Ioo_neg_pos {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a ≤ b)
    (ha : f a < 0) (hb : 0 < f b) : ∃ x ∈ Set.Ioo a b, f x = 0 := by
  obtain ⟨x, hmem, hx⟩ := intermediate_value_Icc hab hf.continuousOn ⟨ha.le, hb.le⟩
  exact ⟨x, ⟨lt_of_le_of_ne hmem.1 fun h ↦ by linarith [h ▸ hx],
    lt_of_le_of_ne hmem.2 fun h ↦ by linarith [h ▸ hx]⟩, hx⟩

private lemma exists_three_real_roots_smallestCubicSalemTracePoly :
    ∃ β β₁ β₂ : ℝ,
      β ∈ Set.Ioo (2.1149 : ℝ) 2.1150 ∧ β₁ ∈ Set.Ioo (-2 : ℝ) (-1) ∧
      β₂ ∈ Set.Ioo (-1 : ℝ) 0 ∧ aeval β smallestCubicSalemTracePoly = 0 ∧
      aeval β₁ smallestCubicSalemTracePoly = 0 ∧ aeval β₂ smallestCubicSalemTracePoly = 0 := by
  let f : ℝ → ℝ := fun x ↦ x ^ 3 - 4 * x - 1
  have hf : Continuous f := by fun_prop
  have hf_eq (x : ℝ) : aeval x smallestCubicSalemTracePoly = f x := by
    rw [smallestCubicSalemTracePoly_def]
    simp only [map_sub, map_mul, map_pow, map_ofNat, map_one, aeval_X, f]
  obtain ⟨β, hβ, hev⟩ := exists_root_Ioo_neg_pos hf (by norm_num : (2.1149 : ℝ) ≤ 2.1150)
    (by dsimp [f]; norm_num) (by dsimp [f]; norm_num)
  obtain ⟨β₁, hβ₁, hev₁⟩ := exists_root_Ioo_neg_pos hf (by norm_num : (-2 : ℝ) ≤ -1)
    (by dsimp [f]; norm_num) (by dsimp [f]; norm_num)
  obtain ⟨β₂, hβ₂, hev₂⟩ := exists_root_Ioo_neg_pos hf.neg (by norm_num : (-1 : ℝ) ≤ 0)
    (by dsimp [f]; norm_num) (by dsimp [f]; norm_num)
  exact ⟨β, β₁, β₂, hβ, hβ₁, hβ₂, hf_eq β ▸ hev, hf_eq β₁ ▸ hev₁,
    by rw [hf_eq]; exact neg_eq_zero.mp hev₂⟩

private lemma monic_cubic_eq_prod_of_three_roots {R : Type*} [Field R] {p : R[X]}
    (hmon : p.Monic) (hdeg : p.natDegree = 3) (r₁ r₂ r₃ : R)
    (hr12 : r₁ ≠ r₂) (hr13 : r₁ ≠ r₃) (hr23 : r₂ ≠ r₃)
    (h1 : p.eval r₁ = 0) (h2 : p.eval r₂ = 0) (h3 : p.eval r₃ = 0) :
    p = (X - C r₁) * (X - C r₂) * (X - C r₃) := by
  obtain ⟨q₁, hq₁⟩ := dvd_iff_isRoot.mpr h1
  have h2' : q₁.eval r₂ = 0 := by
    have := congrArg (eval r₂) hq₁
    simp only [eval_mul, eval_sub, eval_X, eval_C, h2] at this
    exact (mul_eq_zero.mp this.symm).resolve_left (sub_ne_zero.mpr hr12.symm)
  obtain ⟨q₂, hq₂⟩ := dvd_iff_isRoot.mpr h2'
  have h3' : q₂.eval r₃ = 0 := by
    have hq₁3 : q₁.eval r₃ = 0 := by
      have := congrArg (eval r₃) hq₁
      simp only [eval_mul, eval_sub, eval_X, eval_C, h3] at this
      exact (mul_eq_zero.mp this.symm).resolve_left (sub_ne_zero.mpr hr13.symm)
    have := congrArg (eval r₃) hq₂
    simp only [eval_mul, eval_sub, eval_X, eval_C, hq₁3] at this
    exact (mul_eq_zero.mp this.symm).resolve_left (sub_ne_zero.mpr hr23.symm)
  obtain ⟨u, hu⟩ := dvd_iff_isRoot.mpr h3'
  have hfac : p = (X - C r₁) * (X - C r₂) * (X - C r₃) * u := by rw [hq₁, hq₂, hu]; ring
  have hlin_mon : ((X - C r₁) * (X - C r₂) * (X - C r₃)).Monic :=
    ((monic_X_sub_C r₁).mul (monic_X_sub_C r₂)).mul (monic_X_sub_C r₃)
  have hu_ne : u ≠ 0 := fun h0 ↦ hmon.ne_zero (by rw [h0, mul_zero] at hfac; exact hfac)
  have hu_mon : u.Monic := by
    have hlc := congrArg leadingCoeff hfac
    rw [hmon.leadingCoeff, leadingCoeff_mul, hlin_mon.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  have hlin_deg : ((X - C r₁) * (X - C r₂) * (X - C r₃)).natDegree = 3 := by
    rw [natDegree_mul ((monic_X_sub_C r₁).mul (monic_X_sub_C r₂)).ne_zero
      (monic_X_sub_C r₃).ne_zero, natDegree_mul (monic_X_sub_C r₁).ne_zero
      (monic_X_sub_C r₂).ne_zero, natDegree_X_sub_C, natDegree_X_sub_C, natDegree_X_sub_C]
  have hu_deg : u.natDegree = 0 := by
    have hdeg_eq := congrArg natDegree hfac
    rw [hdeg, natDegree_mul hlin_mon.ne_zero hu_ne, hlin_deg] at hdeg_eq; omega
  rw [eq_one_of_monic_natDegree_zero hu_mon hu_deg, mul_one] at hfac; exact hfac

private lemma unique_gt_two_root_smallestCubicSalemTracePoly :
    ∃! β : ℝ, 2 < β ∧ aeval β smallestCubicSalemTracePoly = 0 := by
  obtain ⟨β, β₁, β₂, hβ, hβ₁, hβ₂, hev, hev₁, hev₂⟩ :=
    exists_three_real_roots_smallestCubicSalemTracePoly
  have hmonR : (smallestCubicSalemTracePoly.map (algebraMap ℤ ℝ)).Monic :=
    monic_smallestCubicSalemTracePoly.map _
  have hdegR : (smallestCubicSalemTracePoly.map (algebraMap ℤ ℝ)).natDegree = 3 := by
    rw [monic_smallestCubicSalemTracePoly.natDegree_map, natDegree_smallestCubicSalemTracePoly]
  have hfac := monic_cubic_eq_prod_of_three_roots hmonR hdegR β β₁ β₂
    (by linarith [hβ.1, hβ₁.2]) (by linarith [hβ.1, hβ₂.2]) (by linarith [hβ₁.2, hβ₂.1])
    ((eval_map_algebraMap _ β).trans hev) ((eval_map_algebraMap _ β₁).trans hev₁)
    ((eval_map_algebraMap _ β₂).trans hev₂)
  refine ⟨β, ⟨by linarith [hβ.1], hev⟩, fun γ ⟨hγ2, hγ_ev⟩ ↦ ?_⟩
  have hev' := congrArg (eval γ) hfac
  simp only [eval_map_algebraMap, eval_mul, eval_sub, eval_X, eval_C] at hev'
  rw [hγ_ev] at hev'
  rcases mul_eq_zero.mp hev'.symm with h12 | h3
  · rcases mul_eq_zero.mp h12 with h1 | h2
    · exact sub_eq_zero.mp h1
    · exfalso; linarith [sub_eq_zero.mp h2, hβ₁.2]
  · exfalso; linarith [sub_eq_zero.mp h3, hβ₂.2]

/-- The unique real root `β > 2` of `X ^ 3 - 4 * X - 1`, which is the smallest cubic Salem trace
number (`β ≈ 2.1149`). -/
@[expose] noncomputable def smallestCubicSalemTrace : ℝ :=
  sSup {x : ℝ | 2 < x ∧ aeval x smallestCubicSalemTracePoly = 0}

/-- Definitional characterization of `smallestCubicSalemTrace`. -/
lemma smallestCubicSalemTrace_def :
    smallestCubicSalemTrace =
      sSup {x : ℝ | 2 < x ∧ aeval x smallestCubicSalemTracePoly = 0} := rfl

/-- The unique real root `τ > 1` of `X ^ 6 - X ^ 4 - X ^ 3 - X ^ 2 + 1`, which is the smallest
Salem number of degree `6` (`τ ≈ 1.4012`). -/
@[expose] noncomputable def smallestCubicSalem : ℝ :=
  (smallestCubicSalemTrace + Real.sqrt (smallestCubicSalemTrace ^ 2 - 4)) / 2

/-- Definitional unfolding of `smallestCubicSalem`. -/
lemma smallestCubicSalem_def :
    smallestCubicSalem =
      (smallestCubicSalemTrace + Real.sqrt (smallestCubicSalemTrace ^ 2 - 4)) / 2 := rfl

private lemma add_inv_lt_add_inv_iff {x y : ℝ} (hx : 1 < x) (hy : 1 < y) :
    x + x⁻¹ < y + y⁻¹ ↔ x < y := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hy0 : 0 < y := zero_lt_one.trans hy
  have hxy1 : 1 < x * y := by nlinarith
  have hdiff : ((y + y⁻¹) - (x + x⁻¹)) * (x * y) = (y - x) * (x * y - 1) := by
    field_simp [hx0.ne', hy0.ne']; ring
  constructor <;> intro hlt
  · have hpos : 0 < (y - x) * (x * y - 1) :=
      hdiff ▸ mul_pos (sub_pos.mpr hlt) (mul_pos hx0 hy0)
    linarith [(mul_pos_iff_of_pos_right (by linarith)).mp hpos]
  · have hpos : 0 < ((y + y⁻¹) - (x + x⁻¹)) * (x * y) :=
      hdiff.symm ▸ mul_pos (sub_pos.mpr hlt) (by linarith)
    linarith [(mul_pos_iff_of_pos_right (mul_pos hx0 hy0)).mp hpos]

/-- Complete specification of `smallestCubicSalemTrace` (`main.tex:410-414`):
it is the unique root `> 2` of `X ^ 3 - 4 * X - 1`, lies in `(2.1149, 2.1150)`, is a Salem trace
number of degree `3`, and has `minpoly ℤ β = X ^ 3 - 4 * X - 1`. -/
theorem smallestCubicSalemTrace_spec :
    aeval smallestCubicSalemTrace smallestCubicSalemTracePoly = 0 ∧
      2.1149 < smallestCubicSalemTrace ∧ smallestCubicSalemTrace < 2.1150 ∧
      IsSalemTrace smallestCubicSalemTrace ∧
      (minpoly ℚ smallestCubicSalemTrace).natDegree = 3 ∧
      minpoly ℤ smallestCubicSalemTrace = smallestCubicSalemTracePoly ∧
      ∀ γ : ℝ, 2 < γ → aeval γ smallestCubicSalemTracePoly = 0 →
        γ = smallestCubicSalemTrace := by
  set β := smallestCubicSalemTrace
  obtain ⟨β₀, ⟨hβ₀_gt2, hβ₀_ev⟩, hβ₀_uniq⟩ := unique_gt_two_root_smallestCubicSalemTracePoly
  have hset : {x : ℝ | 2 < x ∧ aeval x smallestCubicSalemTracePoly = 0} = {β₀} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun h ↦ hβ₀_uniq x h, fun h ↦ h ▸ ⟨hβ₀_gt2, hβ₀_ev⟩⟩
  have hβ_eq : β = β₀ := by dsimp [β]; rw [smallestCubicSalemTrace_def, hset, csSup_singleton]
  have hβ_gt2 : 2 < β := hβ_eq ▸ hβ₀_gt2
  have hβ_ev : aeval β smallestCubicSalemTracePoly = 0 := hβ_eq ▸ hβ₀_ev
  have huniq : ∀ γ : ℝ, 2 < γ → aeval γ smallestCubicSalemTracePoly = 0 → γ = β :=
    fun γ hγ2 hγ_ev ↦ (hβ₀_uniq γ ⟨hγ2, hγ_ev⟩).trans hβ_eq.symm
  obtain ⟨β', β₁, β₂, hβ', hβ₁, hβ₂, hev', hev₁, hev₂⟩ :=
    exists_three_real_roots_smallestCubicSalemTracePoly
  have hβ_ioo : β ∈ Set.Ioo (2.1149 : ℝ) 2.1150 :=
    (huniq β' (by linarith [hβ'.1]) hev').symm ▸ hβ'
  have hP_mon := monic_smallestCubicSalemTracePoly
  have hP_deg := natDegree_smallestCubicSalemTracePoly
  have hminZ : minpoly ℤ β = smallestCubicSalemTracePoly :=
    minpoly_int_eq_of_irreducible_rat hP_mon irreducible_smallestCubicSalemTracePoly_rat hβ_ev
  have hint : IsIntegral ℤ β := ⟨smallestCubicSalemTracePoly, hP_mon, hβ_ev⟩
  have hdeg : (minpoly ℚ β).natDegree = 3 := by rw [hint.natDegree_minpoly_rat_eq, hminZ, hP_deg]
  have hfacR := monic_cubic_eq_prod_of_three_roots (hP_mon.map _)
    (by rw [hP_mon.natDegree_map, hP_deg]) β β₁ β₂
    (by linarith [hβ_ioo.1, hβ₁.2]) (by linarith [hβ_ioo.1, hβ₂.2]) (by linarith [hβ₁.2, hβ₂.1])
    ((eval_map_algebraMap _ β).trans hβ_ev) ((eval_map_algebraMap _ β₁).trans hev₁)
    ((eval_map_algebraMap _ β₂).trans hev₂)
  have hfacC :
      smallestCubicSalemTracePoly.map (algebraMap ℤ ℂ) =
        (X - C (β : ℂ)) * (X - C (β₁ : ℂ)) * (X - C (β₂ : ℂ)) := by
    have hmap := congrArg (Polynomial.map (algebraMap ℝ ℂ)) hfacR
    rw [Polynomial.map_map] at hmap; simpa [IsScalarTower.algebraMap_eq ℤ ℝ ℂ] using hmap
  have hsalem : IsSalemTrace β := by
    refine ⟨hint, hβ_gt2, by omega, fun γ hγ hne ↦ ?_⟩
    rw [hint.rootSet_minpoly_rat_eq, hminZ, Monic.mem_rootSet hP_mon, ← eval_map_algebraMap,
      hfacC] at hγ
    simp only [eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero] at hγ
    rcases hγ with (rfl | rfl) | rfl
    · exact (hne rfl).elim
    · exact ⟨by simp, by simpa [abs_lt] using ⟨by linarith [hβ₁.1], by linarith [hβ₁.2]⟩⟩
    · exact ⟨by simp, by simpa [abs_lt] using ⟨by linarith [hβ₂.1], by linarith [hβ₂.2]⟩⟩
  exact ⟨hβ_ev, hβ_ioo.1, hβ_ioo.2, hsalem, hdeg, hminZ, huniq⟩

/-- Complete specification of `smallestCubicSalem` (`main.tex:409-411`):
`τ = (β + √(β² - 4)) / 2` is the unique root `> 1` of `X ^ 6 - X ^ 4 - X ^ 3 - X ^ 2 + 1`,
lies in `(1.4012, 1.4013)`, is a Salem number of degree `6`, and satisfies `τ + τ⁻¹ = β`. -/
theorem smallestCubicSalem_spec :
    aeval smallestCubicSalem smallestCubicSalemPoly = 0 ∧
      1.4012 < smallestCubicSalem ∧ smallestCubicSalem < 1.4013 ∧
      Real.IsSalem smallestCubicSalem ∧
      (minpoly ℚ smallestCubicSalem).natDegree = 6 ∧
      minpoly ℤ smallestCubicSalem = smallestCubicSalemPoly ∧
      smallestCubicSalem + smallestCubicSalem⁻¹ = smallestCubicSalemTrace ∧
      ∀ τ' : ℝ, 1 < τ' → aeval τ' smallestCubicSalemPoly = 0 → τ' = smallestCubicSalem := by
  obtain ⟨hβ_ev, hβ_lo, hβ_hi, hβ_salem, hβ_deg, hβ_minZ, hβ_uniq⟩ :=
    smallestCubicSalemTrace_spec
  set β := smallestCubicSalemTrace
  set τ := smallestCubicSalem
  have hP6_lift : Polynomial.weilLiftPoly 1 3 smallestCubicSalemTracePoly =
      smallestCubicSalemPoly := by
    rw [smallestCubicSalemTracePoly_def, smallestCubicSalemPoly_def]
    simp only [Polynomial.weilLiftPoly_def, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add]
    simp [coeff_X_pow, coeff_ofNat_mul, coeff_X, coeff_one]; ring
  have hτ_def : τ = (β + Real.sqrt (β ^ 2 - 4)) / 2 := smallestCubicSalem_def
  have hs_sq : (Real.sqrt (β ^ 2 - 4)) ^ 2 = β ^ 2 - 4 := Real.sq_sqrt (by nlinarith [hβ_lo])
  have hτ_gt1 : 1 < τ := by rw [hτ_def]; linarith [hβ_lo, Real.sqrt_nonneg (β ^ 2 - 4)]
  have hτ_ne : τ ≠ 0 := (zero_lt_one.trans hτ_gt1).ne'
  have hτ_inv : τ⁻¹ = (β - Real.sqrt (β ^ 2 - 4)) / 2 :=
    inv_eq_of_mul_eq_one_right (by rw [hτ_def]; nlinarith [hs_sq])
  have hsum : β = τ + τ⁻¹ := by
    calc β = (β + Real.sqrt (β ^ 2 - 4)) / 2 + (β - Real.sqrt (β ^ 2 - 4)) / 2 := by ring
      _ = τ + τ⁻¹ := by rw [← hτ_def, ← hτ_inv]
  have hP3_deg := natDegree_smallestCubicSalemTracePoly
  have hτ_ev : aeval τ smallestCubicSalemPoly = 0 := by
    rw [← hP6_lift, Polynomial.aeval_weilLiftPoly 1 3 hP3_deg.le hτ_ne,
      Nat.cast_one, one_div, ← hsum, hβ_ev, mul_zero]
  have hτ_uniq : ∀ τ' : ℝ, 1 < τ' → aeval τ' smallestCubicSalemPoly = 0 → τ' = τ := by
    intro τ' hτ'1 hτ'_ev
    have hτ'_ne : τ' ≠ 0 := (zero_lt_one.trans hτ'1).ne'
    rw [← hP6_lift, Polynomial.aeval_weilLiftPoly 1 3 hP3_deg.le hτ'_ne,
      Nat.cast_one, one_div] at hτ'_ev
    have hsum'_ev : aeval (τ' + τ'⁻¹) smallestCubicSalemTracePoly = 0 :=
      (mul_eq_zero.mp hτ'_ev).resolve_left (pow_ne_zero 3 hτ'_ne)
    have hsum'_gt2 : 2 < τ' + τ'⁻¹ := by
      have hpos : 0 < (τ' - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hτ'1.ne')
      have hmul : (τ' + τ'⁻¹ - 2) * τ' = (τ' - 1) ^ 2 := by field_simp [hτ'_ne]; ring
      nlinarith
    have hsum'_eq : τ' + τ'⁻¹ = β := hβ_uniq (τ' + τ'⁻¹) hsum'_gt2 hsum'_ev
    have hquad : (τ' - τ) * (τ' - τ⁻¹) = 0 := by
      have h : (τ' - τ) * (τ' - τ⁻¹) =
          τ' * (τ' + τ'⁻¹ - (τ + τ⁻¹)) + (τ * τ⁻¹ - τ' * τ'⁻¹) := by ring
      rw [h, ← hsum, hsum'_eq, sub_self, mul_zero, zero_add,
        mul_inv_cancel₀ hτ_ne, mul_inv_cancel₀ hτ'_ne, sub_self]
    rcases mul_eq_zero.mp hquad with h1 | h2
    · exact sub_eq_zero.mp h1
    · exfalso; linarith [inv_lt_one_of_one_lt₀ hτ_gt1, sub_eq_zero.mp h2]
  obtain ⟨τ₀, hτ₀_salem, hτ₀_deg, hτ₀_sum, hτ₀_gt1⟩ := lemma_3_1_salem_of_trace hβ_salem
  have hτ₀_ev : aeval τ₀ smallestCubicSalemPoly = 0 := by
    have hτ₀_ne : τ₀ ≠ 0 := (zero_lt_one.trans hτ₀_gt1).ne'
    rw [← hP6_lift, Polynomial.aeval_weilLiftPoly 1 3 hP3_deg.le hτ₀_ne,
      Nat.cast_one, one_div, ← hτ₀_sum, hβ_ev, mul_zero]
  have hτ₀_eq : τ₀ = τ := hτ_uniq τ₀ hτ₀_gt1 hτ₀_ev
  rw [hτ₀_eq] at hτ₀_salem hτ₀_deg
  have hdeg6 : (minpoly ℚ τ).natDegree = 6 := by rw [hτ₀_deg, hβ_deg]
  have hP6_mon : smallestCubicSalemPoly.Monic := by rw [smallestCubicSalemPoly_def]; monicity!
  have hP6_deg : smallestCubicSalemPoly.natDegree = 6 := by
    rw [smallestCubicSalemPoly_def]; compute_degree!
  have hτ_int : IsIntegral ℤ τ := hτ₀_salem.isIntegral
  have hminZ : minpoly ℤ τ = smallestCubicSalemPoly :=
    (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hτ_int) hP6_mon
      (minpoly.isIntegrallyClosed_dvd hτ_int hτ_ev)
      (by rw [← hτ_int.natDegree_minpoly_rat_eq, hdeg6, hP6_deg])).symm
  have hτ_lo : 1.4012 < τ := by
    rw [← add_inv_lt_add_inv_iff (by norm_num : (1 : ℝ) < 1.4012) hτ_gt1, ← hsum]
    exact lt_trans (by norm_num) hβ_lo
  have hτ_hi : τ < 1.4013 := by
    have hβ_lt : β < 2.11491 := by
      by_contra! hge
      have hdiff : (β ^ 3 - 4 * β - 1) - ((2.11491 : ℝ) ^ 3 - 4 * 2.11491 - 1) =
          (β - 2.11491) * (β ^ 2 + 2.11491 * β + 2.11491 ^ 2 - 4) := by ring
      have hpos1 : 0 < (2.11491 : ℝ) ^ 3 - 4 * 2.11491 - 1 := by norm_num
      have hpos2 : 0 ≤ β ^ 2 + 2.11491 * β + 2.11491 ^ 2 - 4 := by nlinarith [hβ_lo]
      have hβ_eq0 : β ^ 3 - 4 * β - 1 = 0 := by
        rw [smallestCubicSalemTracePoly_def] at hβ_ev
        simpa [map_sub, map_mul, map_pow, map_ofNat, map_one, aeval_X] using hβ_ev
      nlinarith
    rw [← add_inv_lt_add_inv_iff hτ_gt1 (by norm_num : (1 : ℝ) < 1.4013), ← hsum]
    exact lt_trans hβ_lt (by norm_num)
  exact ⟨hτ_ev, hτ_lo, hτ_hi, hτ₀_salem, hdeg6, hminZ, hsum.symm, hτ_uniq⟩

private lemma cubic_roots_prod_of_salemTrace {γ : ℝ} (hγ : IsSalemTrace γ)
    (hdeg : (minpoly ℚ γ).natDegree = 3) :
    ∃ γ₂ ∈ Set.Ioo (-2 : ℝ) 2, ∃ γ₃ ∈ Set.Ioo (-2 : ℝ) 2,
      (minpoly ℤ γ).map (algebraMap ℤ ℝ) = (X - C γ) * (X - C γ₂) * (X - C γ₃) := by
  have hint : IsIntegral ℤ γ := hγ.1
  let pC : ℂ[X] := (minpoly ℚ γ).map (algebraMap ℚ ℂ)
  have hsplits : pC.Splits := IsAlgClosed.splits _
  have hirr : Irreducible (minpoly ℚ γ) := minpoly.irreducible hint.tower_top
  have hmonC : pC.Monic := (minpoly.monic hint.tower_top).map _
  have hcard : pC.roots.card = 3 := by
    rw [← hsplits.natDegree_eq_card_roots,
      natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective, hdeg]
  have hγ_mem : (γ : ℂ) ∈ pC.roots := by
    rw [mem_roots hmonC.ne_zero, IsRoot, eval_map, ← aeval_def, ← Complex.coe_algebraMap,
      Polynomial.aeval_algebraMap_apply, minpoly.aeval, map_zero]
  have hs_card : (pC.roots.erase (γ : ℂ)).card = 2 := by
    rw [Multiset.card_erase_of_mem hγ_mem, hcard]; rfl
  obtain ⟨z₂, z₃, hs_eq⟩ := Multiset.card_eq_two.mp hs_card
  rw [Multiset.insert_eq_cons] at hs_eq
  have hroots_eq : pC.roots = (γ : ℂ) ::ₘ (z₂ ::ₘ {z₃}) := by
    rw [← hs_eq]; exact (Multiset.cons_erase hγ_mem).symm
  have hnodup' : ((γ : ℂ) ::ₘ (z₂ ::ₘ {z₃})).Nodup := hroots_eq ▸ nodup_roots hirr.separable.map
  rw [Multiset.nodup_cons, Multiset.mem_cons, Multiset.mem_singleton, not_or] at hnodup'
  have hz₂_root : z₂ ∈ (minpoly ℚ γ).rootSet ℂ := by
    rw [rootSet_def, Finset.mem_coe, Multiset.mem_toFinset, aroots_def, hroots_eq]; simp
  have hz₃_root : z₃ ∈ (minpoly ℚ γ).rootSet ℂ := by
    rw [rootSet_def, Finset.mem_coe, Multiset.mem_toFinset, aroots_def, hroots_eq]; simp
  obtain ⟨γ₂, hγ₂, hz₂_eq⟩ := (isSalemTrace_iff_Ioo.mp hγ).2.2.2 z₂ hz₂_root (Ne.symm hnodup'.1.1)
  obtain ⟨γ₃, hγ₃, hz₃_eq⟩ := (isSalemTrace_iff_Ioo.mp hγ).2.2.2 z₃ hz₃_root (Ne.symm hnodup'.1.2)
  have hfacC : pC = (X - C (γ : ℂ)) * (X - C (γ₂ : ℂ)) * (X - C (γ₃ : ℂ)) := by
    have hprod := hsplits.eq_prod_roots_of_monic hmonC
    rw [hroots_eq, hz₂_eq, hz₃_eq] at hprod; simpa [mul_assoc] using hprod
  refine ⟨γ₂, hγ₂, γ₃, hγ₃, Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective ?_⟩
  have hmap : ((minpoly ℤ γ).map (algebraMap ℤ ℝ)).map (algebraMap ℝ ℂ) = pC := by
    dsimp only [pC]
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint, Polynomial.map_map,
      Polynomial.map_map]; rfl
  rw [hmap, hfacC]; simp [Polynomial.map_mul, Polynomial.map_sub]

/-- **Minimality of `smallestCubicSalemTrace` (`main.tex:410-411`)**: every cubic Salem trace
number `γ` satisfies `smallestCubicSalemTrace ≤ γ`. -/
theorem smallestCubicSalemTrace_le {γ : ℝ} (hγ : IsSalemTrace γ)
    (hdeg : (minpoly ℚ γ).natDegree = 3) : smallestCubicSalemTrace ≤ γ := by
  by_contra! hlt
  obtain ⟨_, _, hβ_lt, _, _, _, hβ_uniq⟩ := smallestCubicSalemTrace_spec
  have hγ_gt2 : 2 < γ := hγ.2.1
  have hγ_lt : γ < 2.1150 := hlt.trans hβ_lt
  let h : ℤ[X] := minpoly ℤ γ
  have hh_mon : h.Monic := minpoly.monic hγ.1
  have hh_deg : h.natDegree = 3 := hγ.1.natDegree_minpoly_rat_eq.symm.trans hdeg
  obtain ⟨γ₂, hγ₂, γ₃, hγ₃, hfacR⟩ := cubic_roots_prod_of_salemTrace hγ hdeg
  have hev2_eq : ((h.eval 2 : ℤ) : ℝ) = (2 - γ) * (2 - γ₂) * (2 - γ₃) := by
    have h0 := congrArg (eval (algebraMap ℤ ℝ 2)) hfacR
    rw [Polynomial.eval_map_apply] at h0; simpa using h0
  have heval2_int : h.eval 2 = -1 := by
    have h1 : γ - 2 < 0.1150 := by linarith
    have h2 : 2 - γ₂ < 4 := by linarith [hγ₂.1]
    have h3 : 2 - γ₃ < 4 := by linarith [hγ₃.1]
    have hp1 : 0 < γ - 2 := by linarith
    have hp2 : 0 < 2 - γ₂ := by linarith [hγ₂.2]
    have hp3 : 0 < 2 - γ₃ := by linarith [hγ₃.2]
    have hmul : -((h.eval 2 : ℤ) : ℝ) = (γ - 2) * (2 - γ₂) * (2 - γ₃) := by rw [hev2_eq]; ring
    have hneg_pos : 0 < -((h.eval 2 : ℤ) : ℝ) := hmul ▸ mul_pos (mul_pos hp1 hp2) hp3
    have hneg_lt2 : -((h.eval 2 : ℤ) : ℝ) < 2 := by
      have h12 : (γ - 2) * (2 - γ₂) < 0.1150 * 4 := by nlinarith
      have h123 : (γ - 2) * (2 - γ₂) * (2 - γ₃) < (0.1150 * 4) * 4 := by nlinarith
      rw [hmul]; linarith
    have hlo : (-2 : ℤ) < h.eval 2 := by
      exact_mod_cast (by linarith : (-2 : ℝ) < ((h.eval 2 : ℤ) : ℝ))
    have hhi : h.eval 2 < 0 := by exact_mod_cast (by linarith : ((h.eval 2 : ℤ) : ℝ) < 0)
    omega
  let q : ℤ[X] := h.comp (X + C 2)
  have hq_mon : q.Monic := hh_mon.comp (monic_X_add_C 2) (by rw [natDegree_X_add_C]; decide)
  have hq_deg : q.natDegree = 3 := by
    dsimp only [q]; rw [natDegree_comp, hh_deg, natDegree_X_add_C, mul_one]
  have hq_c0 : q.coeff 0 = -1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]; dsimp only [q]
    rw [eval_comp]; simpa using heval2_int
  let A : ℤ := q.coeff 2
  let B : ℤ := q.coeff 1
  have hq_eq : q = X ^ 3 + C A * X ^ 2 + C B * X - 1 := by
    have hsum := q.as_sum_range_C_mul_X_pow' (by rw [hq_deg]; decide : q.natDegree < 4)
    have hlc : q.coeff 3 = 1 := by rw [← hq_deg]; exact hq_mon.leadingCoeff
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, hlc, hq_c0,
      pow_zero, mul_one, pow_one, map_neg, map_one, one_mul] at hsum
    rw [hsum]; ring
  let t₁ : ℝ := γ - 2
  let t₂ : ℝ := γ₂ - 2
  let t₃ : ℝ := γ₃ - 2
  have hq_facR : q.map (algebraMap ℤ ℝ) = (X - C t₁) * (X - C t₂) * (X - C t₃) := by
    have hC2 : (C (2 : ℤ)).map (algebraMap ℤ ℝ) = C (2 : ℝ) := by rw [map_C]; norm_num
    dsimp only [q]; rw [map_comp, Polynomial.map_add, map_X, hC2, hfacR]
    simp only [mul_comp, sub_comp, X_comp, C_comp, t₁, t₂, t₃, map_sub]; ring
  have hq_prod_eq :
      (X ^ 3 + C (A : ℝ) * X ^ 2 + C (B : ℝ) * X - 1 : ℝ[X]) =
        X ^ 3 - C (t₁ + t₂ + t₃) * X ^ 2 +
          C (t₁ * t₂ + t₂ * t₃ + t₃ * t₁) * X - C (t₁ * t₂ * t₃) := by
    have hCA : (C A).map (algebraMap ℤ ℝ) = C (A : ℝ) := by simp
    have hCB : (C B).map (algebraMap ℤ ℝ) = C (B : ℝ) := by simp
    have h1 := congrArg (Polynomial.map (algebraMap ℤ ℝ)) hq_eq
    rw [hq_facR] at h1
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      map_X, Polynomial.map_one, hCA, hCB] at h1
    rw [← h1]; simp only [map_add, map_mul]; ring
  have hA_vieta : (A : ℝ) = -(t₁ + t₂ + t₃) := by
    have h2 := congrArg (fun r : ℝ[X] ↦ r.coeff 2) hq_prod_eq
    simp only [coeff_sub, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_one, coeff_C] at h2
    norm_num at h2; linarith
  have hprod_vieta : t₁ * t₂ * t₃ = 1 := by
    have h0 := congrArg (eval (algebraMap ℤ ℝ 0)) hq_facR
    rw [Polynomial.eval_map_apply, ← Polynomial.coeff_zero_eq_eval_zero, hq_c0] at h0
    simp at h0; linarith
  have ht₁ : 0 < t₁ ∧ t₁ < 0.1150 := ⟨by dsimp [t₁]; linarith, by dsimp [t₁]; linarith⟩
  have ht₂ : -4 < t₂ ∧ t₂ < 0 :=
    ⟨by dsimp [t₂]; linarith [hγ₂.1], by dsimp [t₂]; linarith [hγ₂.2]⟩
  have ht₃ : -4 < t₃ ∧ t₃ < 0 :=
    ⟨by dsimp [t₃]; linarith [hγ₃.1], by dsimp [t₃]; linarith [hγ₃.2]⟩
  have ht₂₃_gt8 : 8 < t₂ * t₃ := by
    have : 8 * t₁ < 1 := by linarith [ht₁.2]
    nlinarith [hprod_vieta, ht₁.1]
  have hsum₂₃_gt : 5.5 < -(t₂ + t₃) := by
    have hsq : (5.5 : ℝ) ^ 2 < (-(t₂ + t₃)) ^ 2 := by nlinarith [sq_nonneg (t₂ - t₃)]
    have hpos : 0 < -(t₂ + t₃) := by linarith [ht₂.2, ht₃.2]
    nlinarith
  have hA_range : A = 6 ∨ A = 7 := by
    have h5 : 5 < A := by exact_mod_cast (by linarith : (5 : ℝ) < (A : ℝ))
    have h8 : A < 8 := by exact_mod_cast (by linarith : (A : ℝ) < 8)
    omega
  have hq_neg4 : (16 * A - 4 * B - 65 : ℤ) < 0 := by
    have hev_fac : (q.map (algebraMap ℤ ℝ)).eval (-4) = (-4 - t₁) * (-4 - t₂) * (-4 - t₃) := by
      rw [hq_facR]; simp
    have hev_poly : (q.map (algebraMap ℤ ℝ)).eval (-4) = ((16 * A - 4 * B - 65 : ℤ) : ℝ) := by
      rw [hq_eq]; simp [eval_sub, eval_add, eval_mul, eval_pow, eval_X]; ring
    have hmul_neg : (-4 - t₁) * (-4 - t₂) * (-4 - t₃) < 0 :=
      mul_neg_of_pos_of_neg
        (mul_pos_of_neg_of_neg (by linarith [ht₁.1]) (by linarith [ht₂.1]))
        (by linarith [ht₃.1])
    exact_mod_cast (hev_poly ▸ hev_fac).trans_lt hmul_neg
  have ht₂_root : t₂ ^ 3 + (A : ℝ) * t₂ ^ 2 + (B : ℝ) * t₂ - 1 = 0 := by
    have h0 := congrArg (eval t₂) hq_facR
    simp only [eval_mul, eval_sub, eval_X, eval_C, sub_self, mul_zero, zero_mul] at h0
    rw [hq_eq] at h0
    simpa [eval_sub, eval_add, eval_mul, eval_pow, eval_X] using h0
  rcases hA_range with hA6 | hA7
  · rcases eq_or_lt_of_le (by omega : 8 ≤ B) with hB8_eq | hB9
    · have hP3_eq : smallestCubicSalemTracePoly = h := by
        have hcomp : (X ^ 3 + 6 * X ^ 2 + 8 * X - 1 : ℤ[X]).comp (X - 2) =
            smallestCubicSalemTracePoly := by
          rw [smallestCubicSalemTracePoly_def]
          simp only [sub_comp, add_comp, mul_comp, pow_comp, X_comp, ofNat_comp, one_comp]; ring
        have hq68 : q = X ^ 3 + 6 * X ^ 2 + 8 * X - 1 := by
          rw [hq_eq, hA6, ← hB8_eq]; simp [map_ofNat]
        rw [← hcomp, ← hq68]; dsimp only [q]; rw [comp_assoc]
        simp [add_comp, X_comp, map_ofNat]
      linarith [hβ_uniq γ hγ_gt2 (hP3_eq ▸ minpoly.aeval ℤ γ)]
    · have hBR : (9 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (by omega : 9 ≤ B)
      have hident : t₂ ^ 3 + 6 * t₂ ^ 2 + (B : ℝ) * t₂ - 1 =
          t₂ * (t₂ + 3) ^ 2 + ((B : ℝ) - 9) * t₂ - 1 := by ring
      rw [hA6] at ht₂_root; norm_num at ht₂_root; rw [hident] at ht₂_root
      have ht1 := mul_nonpos_of_nonpos_of_nonneg ht₂.2.le (sq_nonneg (t₂ + 3))
      have ht2 := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ (B : ℝ) - 9) ht₂.2.le
      linarith
  · have hBR : (12 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (by omega : 12 ≤ B)
    have hident : t₂ ^ 3 + 7 * t₂ ^ 2 + (B : ℝ) * t₂ - 1 =
        t₂ * (t₂ + 7 / 2) ^ 2 + ((B : ℝ) - 12) * t₂ - (t₂ / 4 + 1) := by ring
    rw [hA7] at ht₂_root; norm_num at ht₂_root; rw [hident] at ht₂_root
    have ht1 := mul_nonpos_of_nonpos_of_nonneg ht₂.2.le (sq_nonneg (t₂ + 7 / 2))
    have ht2 := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ (B : ℝ) - 12) ht₂.2.le
    have ht3 : 0 < t₂ / 4 + 1 := by linarith [ht₂.1]
    linarith

/-- **Minimality of `smallestCubicSalem` (`main.tex:409-410`)**: every degree-`6` Salem number
`τ'` satisfies `smallestCubicSalem ≤ τ'`. -/
theorem smallestCubicSalem_le {τ' : ℝ} (hτ' : Real.IsSalem τ')
    (hdeg : (minpoly ℚ τ').natDegree = 6) : smallestCubicSalem ≤ τ' := by
  have hpow := lemma_3_3_salem_pow_trace (n := 1) (d := 3) hτ' (by simpa using hdeg) le_rfl
  rw [show τ' ^ 1 + (τ' ^ 1)⁻¹ = τ' + τ'⁻¹ by simp] at hpow
  obtain ⟨_, _, hγ_salem, hγ_deg, _⟩ := hpow
  have hβ_le := smallestCubicSalemTrace_le hγ_salem hγ_deg
  obtain ⟨_, hτ_lo, _, _, _, _, hτ_sum, _⟩ := smallestCubicSalem_spec
  rw [← not_lt]; intro hlt
  have hτ_gt1 : 1 < smallestCubicSalem := by linarith
  have hsum_lt := (add_inv_lt_add_inv_iff hτ'.one_lt hτ_gt1).mpr hlt
  linarith

/-- **Remark 2.3 (field invariants of `ℚ(β)`, parametric form, `main.tex:412-416`)**: for any
totally real cubic number field `K` containing `β = smallestCubicSalemTrace`, `NumberField.discr K
= 229`, `rootOfUnityTraceSet K = {1}`, `sInf (consecDiffSet K) = 1`, and
`sInf (consecDiffSet K \ {1}) = smallestCubicSalemTrace`. -/
theorem remark_2_3_smallest_cubic_salem_field {K : Type*} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] [Algebra K ℝ] (hcubic : Module.finrank ℚ K = 3)
    (hb : ∃ b : K, algebraMap K ℝ b = smallestCubicSalemTrace) :
    NumberField.discr K = 229 ∧
      rootOfUnityTraceSet K = {1} ∧
      sInf (consecDiffSet K) = 1 ∧
      sInf (consecDiffSet K \ {1}) = smallestCubicSalemTrace := by
  obtain ⟨b, hb_eq⟩ := hb
  obtain ⟨hβ_ev, _, _, hβ_salem, hβ_deg, _⟩ := smallestCubicSalemTrace_spec
  obtain ⟨t, ht_min⟩ := integralPrimitiveElement_of_cubic hcubic hb_eq
    monic_smallestCubicSalemTracePoly natDegree_smallestCubicSalemTracePoly
    irreducible_smallestCubicSalemTracePoly_rat hβ_ev
  have hadj : Algebra.adjoin ℚ {b} = ⊤ := by
    have h2 : minpoly ℚ (algebraMap K ℝ b) = minpoly ℚ b :=
      minpoly.algHom_eq ((Algebra.ofId K ℝ).restrictScalars ℚ) (RingHom.injective _) b
    have hb_deg : (minpoly ℚ b).natDegree = 3 := by rw [← h2, hb_eq, hβ_deg]
    exact (IntermediateField.adjoin_simple_eq_top_iff_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic b)).mp
        (IntermediateField.eq_of_le_of_finrank_le le_top <| by
          rw [IntermediateField.finrank_top', hcubic,
            IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral b), hb_deg])
  have hsf : Squarefree (minpoly ℤ t.1).discr := by
    rw [ht_min, discr_smallestCubicSalemTracePoly]
    exact Int.squarefree_natAbs.mp (by norm_num : Nat.Prime 229).squarefree
  have hform := t.discr_minpoly_eq_index_sq_mul_discr
  rw [ht_min, discr_smallestCubicSalemTracePoly, t.index_eq_one_of_squarefree_discr hsf] at hform
  norm_num at hform
  have hdiscr : NumberField.discr K = 229 := by linarith
  have hU := remark_2_3_discr_not_49_81 hcubic (by omega) (by omega)
  obtain ⟨_, hd1, _, hd2_eq, _, _, _⟩ := consecDiffSet_eq_one_and_second_eq_min_salemTraceSet
    (K := K) (by omega) (by rw [hU, Set.ncard_singleton])
  have hsInf_eq : sInf (salemTraceSet K) = smallestCubicSalemTrace := by
    refine IsLeast.csInf_eq ⟨(mem_salemTraceSet_iff_isSalemTrace (by omega)).mpr
      ⟨hβ_salem, b, hb_eq, hadj⟩, fun γ hγ ↦ ?_⟩
    obtain ⟨hγ_salem, hγ_deg⟩ := natDegree_of_mem_salemTraceSet (by omega) hγ
    exact smallestCubicSalemTrace_le hγ_salem (hγ_deg.trans hcubic)
  exact ⟨hdiscr, hU, hd1, hsInf_eq ▸ hd2_eq⟩

/-- **Remark 2.3 (smallest cubic Salem and `ℚ(β)` summary, `main.tex:409-416`)**:
1. `τ = smallestCubicSalem` is the unique root `> 1` of `X ^ 6 - X ^ 4 - X ^ 3 - X ^ 2 + 1`, is a
   degree-`6` Salem number (`1.4012 < τ < 1.4013`), and is minimal among all degree-`6` Salem
   numbers.
2. `β = τ + τ⁻¹ = smallestCubicSalemTrace` is the unique root `> 2` of `X ^ 3 - 4 * X - 1`, is a
   degree-`3` Salem trace number (`2.1149 < β < 2.1150`), and is minimal among all degree-`3`
   Salem trace numbers.
3. For the cubic field `K = ℚ⟮β⟯`, `K` is a totally real cubic number field with
   `NumberField.discr K = 229`, `rootOfUnityTraceSet K = {1}`, `sInf (consecDiffSet K) = 1`, and
   `sInf (consecDiffSet K \ {1}) = β`. -/
theorem remark_2_3_smallest_cubic_salem :
    (aeval smallestCubicSalem smallestCubicSalemPoly = 0 ∧
      1.4012 < smallestCubicSalem ∧ smallestCubicSalem < 1.4013 ∧
      Real.IsSalem smallestCubicSalem ∧ (minpoly ℚ smallestCubicSalem).natDegree = 6 ∧
      ∀ τ' : ℝ, Real.IsSalem τ' → (minpoly ℚ τ').natDegree = 6 → smallestCubicSalem ≤ τ') ∧
    (smallestCubicSalemTrace = smallestCubicSalem + smallestCubicSalem⁻¹ ∧
      aeval smallestCubicSalemTrace smallestCubicSalemTracePoly = 0 ∧
      2.1149 < smallestCubicSalemTrace ∧ smallestCubicSalemTrace < 2.1150 ∧
      IsSalemTrace smallestCubicSalemTrace ∧ (minpoly ℚ smallestCubicSalemTrace).natDegree = 3 ∧
      ∀ β' : ℝ, IsSalemTrace β' → (minpoly ℚ β').natDegree = 3 →
        smallestCubicSalemTrace ≤ β') ∧
    (∃ (_ : NumberField ℚ⟮smallestCubicSalemTrace⟯)
        (_ : NumberField.IsTotallyReal ℚ⟮smallestCubicSalemTrace⟯),
      Module.finrank ℚ ℚ⟮smallestCubicSalemTrace⟯ = 3 ∧
      NumberField.discr ℚ⟮smallestCubicSalemTrace⟯ = 229 ∧
      rootOfUnityTraceSet ℚ⟮smallestCubicSalemTrace⟯ = {1} ∧
      sInf (consecDiffSet ℚ⟮smallestCubicSalemTrace⟯) = 1 ∧
      sInf (consecDiffSet ℚ⟮smallestCubicSalemTrace⟯ \ {1}) = smallestCubicSalemTrace) := by
  obtain ⟨hτ_ev, hτ_lo, hτ_hi, hτ_salem, hτ_deg, _, hτ_sum, _⟩ := smallestCubicSalem_spec
  obtain ⟨hβ_ev, hβ_lo, hβ_hi, hβ_salem, hβ_deg, _, _⟩ := smallestCubicSalemTrace_spec
  set β := smallestCubicSalemTrace
  let K : IntermediateField ℚ ℝ := ℚ⟮β⟯
  have hint : IsIntegral ℚ β := hβ_salem.1.tower_top
  let _ : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional hint
  let instNF : NumberField K := ⟨⟩
  have hK_finrank : Module.finrank ℚ K = 3 := by
    rw [IntermediateField.adjoin.finrank hint, hβ_deg]
  let b : K := IntermediateField.AdjoinSimple.gen ℚ β
  have hmin_eq : minpoly ℚ b = minpoly ℚ β := (minpoly.algHom_eq K.val K.val.injective b).symm
  have hadj_K : Algebra.adjoin ℚ {b} = ⊤ :=
    (IntermediateField.adjoin_simple_eq_top_iff_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic b)).mp
        (IntermediateField.eq_of_le_of_finrank_le le_top <| by
          rw [IntermediateField.finrank_top', hK_finrank,
            IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral b), hmin_eq, hβ_deg])
  have hK_tr : NumberField.IsTotallyReal K := by
    refine ⟨fun v ↦ ?_⟩
    rw [← InfinitePlace.mk_embedding v, InfinitePlace.isReal_mk_iff, ComplexEmbedding.isReal_iff]
    let φ := v.embedding
    have hcomp : φ.comp (algebraMap ℚ K) = algebraMap ℚ ℂ := by ext q; simp
    have hroot : φ b ∈ (minpoly ℚ β).rootSet ℂ :=
      (mem_rootSet_of_ne (minpoly.ne_zero hint)).mpr <| by
        rw [← hmin_eq, aeval_def, ← hcomp, ← Polynomial.hom_eval₂, ← aeval_def,
          minpoly.aeval ℚ b, map_zero]
    have him : (φ b).im = 0 := by
      by_cases heq : φ b = (β : ℂ)
      · simp [heq]
      · exact (hβ_salem.2.2.2 (φ b) hroot heq).1
    have hφ_conj : starRingEnd ℂ (φ b) = φ b := Complex.conj_eq_iff_im.mpr him
    have hsub : ∀ x ∈ Algebra.adjoin ℚ {b}, ComplexEmbedding.conjugate φ x = φ x := fun x hx ↦ by
      induction hx using Algebra.adjoin_induction with
      | mem y hy => rw [Set.mem_singleton_iff.mp hy]; exact hφ_conj
      | algebraMap r =>
        change starRingEnd ℂ (φ (algebraMap ℚ K r)) = φ (algebraMap ℚ K r)
        have hfr : φ (algebraMap ℚ K r) = algebraMap ℚ ℂ r := RingHom.congr_fun hcomp r
        rw [hfr]; simp
      | add _ _ _ _ ih1 ih2 => simp [map_add, ih1, ih2]
      | mul _ _ _ _ ih1 ih2 => simp [map_mul, ih1, ih2]
    exact RingHom.ext fun x ↦ hsub x (hadj_K.symm ▸ Algebra.mem_top)
  obtain ⟨hdiscr, hU, hd1, hd2⟩ := remark_2_3_smallest_cubic_salem_field hK_finrank ⟨b, rfl⟩
  exact ⟨⟨hτ_ev, hτ_lo, hτ_hi, hτ_salem, hτ_deg, fun _ h1 h2 ↦ smallestCubicSalem_le h1 h2⟩,
    ⟨hτ_sum.symm, hβ_ev, hβ_lo, hβ_hi, hβ_salem, hβ_deg,
      fun _ h1 h2 ↦ smallestCubicSalemTrace_le h1 h2⟩,
    ⟨instNF, hK_tr, hK_finrank, hdiscr, hU, hd1, hd2⟩⟩

end SmallestCubicSalem

end

end Papers.arxiv_2402_06182
