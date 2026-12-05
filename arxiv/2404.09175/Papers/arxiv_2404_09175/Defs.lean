module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunlin Wang, "Expansions in completions of
   global function fields", arXiv:2404.09175v1, https://arxiv.org/abs/2404.09175. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Automata.Substitution
public import PaperLib.RingTheory.PowerSeries.NaturalBoundary
public import Mathlib.FieldTheory.RatFunc.Basic
public import TauCeti.Computability.AutomaticSequence
public import TauCeti.FieldTheory.FunctionField.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Completion.Basic

import PaperLib.Computability.AutomaticSequence.Decimation
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.PowerSeries.Trunc
import TauCeti.FieldTheory.FunctionField.Place.Degree
import TauCeti.RingTheory.LaurentSeries.Basic

/-!
# Foundations for $(\Gamma, \pi)$-Expansions in Completions of Global Function Fields

Foundations for $(\Gamma, \pi)$-expansions in completions of global function fields
(`arXiv:2404.09175v1`, Sections 1 and 3).

## Main declarations

* `PowerSeries.isRational_iff_isEventuallyPeriodicSeq_coeff`, `LaurentSeries.IsRational`,
  `LaurentSeries.isAlgebraic_ratFunc_iff_polynomial`,
  `LaurentSeries.isRational_iff_isEventuallyPeriodicSeq_coeff_from`,
  `LaurentSeries.isRational_iff_isEventuallyPeriodicSeq_coeff`,
  `LaurentSeries.isAlgebraic_iff_isAutomatic_coeff_from`, and
  `LaurentSeries.isAlgebraic_iff_isAutomatic_coeff`: Fact A and Fact B (Christol's theorem) on
  formal power series and formal Laurent series over a finite field.
* `Place.IsCompleteResidueSystem`, `Place.IsExpansionFrom`, `Place.expansionStart`,
  `Place.expansionSeqFrom`, `Place.expansionSeq`, and
  `Place.expansionStart_and_expansionSeq_unique`: complete residue systems modulo $\pi A_v$ and
  existence/uniqueness of $(\Gamma, \pi)$-expansions.
* `Place.IsRational`, `Place.IsAlgebraicOver`, `Place.HasPropertyA`, `Place.HasPropertyB`,
  `Place.isRational_pi_and_mem_of_hasPropertyA`, `Place.hasPropertyA_iff_forall_isExpansionFrom`,
  `Place.isAlgebraicOver_pi_and_mem_of_hasPropertyB`, and
  `Place.hasPropertyB_iff_forall_isExpansionFrom`.

## Source correspondence

* `arXiv:2404.09175v1`, Section 1 (Fact A, Fact B, `\label{expansion}`, Property A, Property B),
  Section 2 (necessity of rationality in proof of `\label{Property A}`), and Section 3
  (`\label{necessity of B}`): `PowerSeries.isRational_iff_isEventuallyPeriodicSeq_coeff`,
  `LaurentSeries.isRational_iff_isEventuallyPeriodicSeq_coeff`,
  `LaurentSeries.isAlgebraic_iff_isAutomatic_coeff`, `Place.existsUnique_isExpansionFrom`,
  `Place.expansionStart_and_expansionSeq_unique`, `Place.isRational_pi_and_mem_of_hasPropertyA`,
  and `Place.isAlgebraicOver_pi_and_mem_of_hasPropertyB`.
-/

public section

open scoped LaurentSeries PowerSeries Polynomial WithZero RatFunc

namespace Papers.arxiv_2404_09175

/-! ### Part 1: Fact A and Fact B on `PowerSeries` and `LaurentSeries` -/

namespace PowerSeries

private lemma finite_quotient_span_of_ne_zero {Fq : Type*} [Field Fq] [Finite Fq]
    {q : Fq[X]} (hq : q ≠ 0) : Finite (Fq[X] ⧸ Ideal.span {q}) := by
  by_cases hd0 : q.natDegree = 0
  · let c := q.coeff 0; have hqC : q = Polynomial.C c := Polynomial.eq_C_of_natDegree_eq_zero hd0
    have hc : c ≠ 0 := fun h ↦ hq (by rw [hqC, h, map_zero])
    have : Subsingleton (Fq[X] ⧸ Ideal.span {q}) := by
      rw [Ideal.span_singleton_eq_top.mpr (isUnit_iff_exists_inv.mpr
        ⟨Polynomial.C c⁻¹, by rw [hqC, ← map_mul, mul_inv_cancel₀ hc, map_one]⟩)]
      exact Ideal.Quotient.subsingleton_iff.mpr rfl
    exact Finite.of_subsingleton
  let φ : (Fin q.natDegree → Fq) → Fq[X] ⧸ Ideal.span {q} := fun c ↦
    Ideal.Quotient.mk _ (∑ i : Fin q.natDegree, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ))
  refine Finite.of_surjective φ fun z ↦ ?_; obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
  have hmk : Ideal.Quotient.mk (Ideal.span {q}) r = Ideal.Quotient.mk (Ideal.span {q}) (r % q) := by
    rw [Ideal.Quotient.eq, sub_eq_of_eq_add (EuclideanDomain.div_add_mod r q).symm]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton q))
  have hdeg : (r % q).natDegree < q.natDegree := by
    by_cases hr₀ : r % q = 0
    · simp [hr₀]; omega
    · have hlt := Polynomial.degree_mod_lt r hq; rw [Polynomial.degree_eq_natDegree hq] at hlt
      exact (Polynomial.natDegree_lt_iff_degree_lt hr₀).mpr hlt
  refine ⟨fun i ↦ (r % q).coeff i, ?_⟩; dsimp only [φ]
  rw [hmk, Fin.sum_univ_eq_sum_range (fun i ↦ Polynomial.C ((r % q).coeff i) * Polynomial.X ^ i),
    ← Polynomial.as_sum_range_C_mul_X_pow' (r % q) hdeg]

private lemma exists_dvd_one_sub_X_pow {Fq : Type*} [Field Fq] {q₀ : Fq[X]}
    (hfin : Finite (Fq[X] ⧸ Ideal.span {q₀})) (hq₀ : q₀.coeff 0 ≠ 0) :
    ∃ L > 0, q₀ ∣ (1 - Polynomial.X ^ L) := by
  let R := Fq[X] ⧸ Ideal.span {q₀}
  let u : R := Ideal.Quotient.mk _ Polynomial.X
  let v : R := Ideal.Quotient.mk _ (-Polynomial.C (q₀.coeff 0)⁻¹ * q₀.divX)
  have hq₀_eq : q₀ = Polynomial.C (q₀.coeff 0) + Polynomial.X * q₀.divX := by
    ext n; cases n <;> simp [Polynomial.coeff_divX]
  have huv : u * v = 1 := by
    have hid : 1 - Polynomial.X * (-Polynomial.C (q₀.coeff 0)⁻¹ * q₀.divX) =
        Polynomial.C (q₀.coeff 0)⁻¹ * (Polynomial.C (q₀.coeff 0) + Polynomial.X * q₀.divX) := by
      rw [mul_add, ← map_mul, inv_mul_cancel₀ hq₀, map_one]; ring
    rw [← hq₀_eq] at hid; rw [← sub_eq_zero]
    change Ideal.Quotient.mk (Ideal.span {q₀})
      (Polynomial.X * (-Polynomial.C (q₀.coeff 0)⁻¹ * q₀.divX) - 1) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, ← neg_mem_iff, neg_sub, hid]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton q₀))
  have key : ∀ {a b : ℕ}, a < b → u ^ a = u ^ b → ∃ L > 0, q₀ ∣ (1 - Polynomial.X ^ L) := by
    intro a b hlt heq; refine ⟨b - a, by omega, ?_⟩
    have hvu : v * u = 1 := mul_comm u v ▸ huv
    have h1 : (1 : R) = u ^ (b - a) := calc (1 : R) = (v * u) ^ a := by rw [hvu, one_pow]
      _ = v ^ a * u ^ b := by rw [mul_pow, heq]
      _ = v ^ a * (u ^ a * u ^ (b - a)) := by rw [← pow_add, Nat.add_sub_cancel' hlt.le]
      _ = (v * u) ^ a * u ^ (b - a) := by rw [← mul_assoc, mul_pow]
      _ = u ^ (b - a) := by rw [hvu, one_pow, one_mul]
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp (show
      Ideal.Quotient.mk (Ideal.span {q₀}) (1 - Polynomial.X ^ (b - a)) = 0 from sub_eq_zero.mpr h1))
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ ↦ u ^ n)
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact key hlt heq
  · exact (hij rfl).elim
  · exact key hgt heq.symm

/-- Over a finite field `Fq`, a formal power series `f : PowerSeries Fq` is rational if and only if
its coefficient sequence is eventually periodic. -/
theorem isRational_iff_isEventuallyPeriodicSeq_coeff {Fq : Type*} [Field Fq] [Finite Fq]
    {f : PowerSeries Fq} :
    f.IsRational ↔ Function.IsEventuallyPeriodicSeq (fun n ↦ PowerSeries.coeff n f) := by
  constructor
  · intro hf; obtain ⟨p, q, hq, hmul⟩ := _root_.PowerSeries.isRational_def.mp hf
    let k : ℕ := q.natTrailingDegree
    have hdvd : Polynomial.X ^ k ∣ q :=
      Polynomial.X_pow_dvd_iff.mpr fun _ hd ↦ Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd
    obtain ⟨q₀, hq_eq⟩ := hdvd; have hq₀_ne : q₀ ≠ 0 := by rintro rfl; simp [hq] at hq_eq
    have hq₀_coeff : q₀.coeff 0 ≠ 0 :=
      (by simpa [hq_eq] using Polynomial.coeff_X_pow_mul q₀ k 0 : q.coeff k = q₀.coeff 0) ▸
        Polynomial.trailingCoeff_ne_zero.mpr hq
    obtain ⟨L, hL, s, hs⟩ :=
      exists_dvd_one_sub_X_pow (finite_quotient_span_of_ne_zero hq₀_ne) hq₀_coeff
    have hPmul : (PowerSeries.X ^ k * (1 - PowerSeries.X ^ L) : PowerSeries Fq) * f =
        ((s * p : Fq[X]) : PowerSeries Fq) := by
      have h1 : ((Polynomial.X ^ k * (1 - Polynomial.X ^ L) : Fq[X]) : PowerSeries Fq) =
          (PowerSeries.X ^ k * (1 - PowerSeries.X ^ L) : PowerSeries Fq) := by push_cast; rfl
      rw [← h1, show Polynomial.X ^ k * (1 - Polynomial.X ^ L) = s * q by rw [hs, hq_eq]; ring,
        Polynomial.coe_mul, mul_assoc, hmul, ← Polynomial.coe_mul]
    refine Function.isEventuallyPeriodicSeq_iff.mpr ⟨(s * p).natDegree + 1, L, hL, fun n hn ↦ ?_⟩
    have hc : PowerSeries.coeff (n + k + L) ((s * p : Fq[X]) : PowerSeries Fq) = 0 := by
      rw [Polynomial.coeff_coe]; exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [← hPmul, mul_assoc, show n + k + L = (n + L) + k by omega, PowerSeries.coeff_X_pow_mul,
      sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul, sub_eq_zero] at hc; exact hc
  · intro hper; obtain ⟨N, L, hL, hper⟩ := Function.isEventuallyPeriodicSeq_iff.mp hper
    let g : PowerSeries Fq := (1 - PowerSeries.X ^ L) * f
    have hg_zero : ∀ n ≥ N + L, PowerSeries.coeff n g = 0 := fun n hn ↦ by
      have hnL : L ≤ n := by omega
      have h2 : n - L + L = n := Nat.sub_add_cancel hnL
      rw [show g = f - PowerSeries.X ^ L * f by simp [g, sub_mul], map_sub,
        PowerSeries.coeff_X_pow_mul', ite_eq_left hnL, ← h2, hper (n - L) (by omega), h2, sub_self]
    refine _root_.PowerSeries.isRational_def.mpr
      ⟨g.trunc (N + L), 1 - Polynomial.X ^ L, fun hq0 ↦ ?_, ?_⟩
    · have hc := congrArg (fun r : Fq[X] ↦ r.coeff L) hq0
      rw [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X_pow, ite_eq_right hL.ne',
        ite_eq_left rfl, zero_sub, Polynomial.coeff_zero, neg_eq_zero] at hc; exact one_ne_zero hc
    · ext n; rw [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X,
        Polynomial.coeff_coe, PowerSeries.coeff_trunc]
      split_ifs with hn <;> [rfl; exact hg_zero n (not_lt.mp hn)]

end PowerSeries

namespace LaurentSeries

/-- A formal Laurent series `f : LaurentSeries K` is *rational* if it lies in the range of
`algebraMap (RatFunc K) (LaurentSeries K)`. -/
def IsRational {K : Type*} [Field K] (f : LaurentSeries K) : Prop :=
  f ∈ Set.range (algebraMap (RatFunc K) (LaurentSeries K))
theorem isRational_def {K : Type*} [Field K] (f : LaurentSeries K) :
    IsRational f = (f ∈ Set.range (algebraMap (RatFunc K) (LaurentSeries K))) := (rfl)
@[simp, grind =] theorem isRational_iff {K : Type*} [Field K] {f : LaurentSeries K} :
    IsRational f ↔ f ∈ Set.range (algebraMap (RatFunc K) (LaurentSeries K)) := (Iff.rfl)
theorem isRational_zero {K : Type*} [Field K] : IsRational (0 : LaurentSeries K) := ⟨0, map_zero _⟩
theorem isRational_one {K : Type*} [Field K] : IsRational (1 : LaurentSeries K) := ⟨1, map_one _⟩
theorem IsRational.add {K : Type*} [Field K] {f g : LaurentSeries K} : IsRational f →
    IsRational g → IsRational (f + g) := by rintro ⟨r, rfl⟩ ⟨s, rfl⟩; exact ⟨_, map_add _ _ _⟩
theorem IsRational.neg {K : Type*} [Field K] {f : LaurentSeries K} :
    IsRational f → IsRational (-f) := by rintro ⟨r, rfl⟩; exact ⟨_, map_neg _ _⟩
theorem IsRational.sub {K : Type*} [Field K] {f g : LaurentSeries K} : IsRational f →
    IsRational g → IsRational (f - g) := by rintro ⟨r, rfl⟩ ⟨s, rfl⟩; exact ⟨_, map_sub _ _ _⟩
theorem IsRational.mul {K : Type*} [Field K] {f g : LaurentSeries K} : IsRational f →
    IsRational g → IsRational (f * g) := by rintro ⟨r, rfl⟩ ⟨s, rfl⟩; exact ⟨_, map_mul _ _ _⟩
theorem IsRational.inv {K : Type*} [Field K] {f : LaurentSeries K} :
    IsRational f → IsRational f⁻¹ := by rintro ⟨r, rfl⟩; exact ⟨_, map_inv₀ _ _⟩
theorem IsRational.div {K : Type*} [Field K] {f g : LaurentSeries K} : IsRational f →
    IsRational g → IsRational (f / g) := by rintro ⟨r, rfl⟩ ⟨s, rfl⟩; exact ⟨_, map_div₀ _ _ _⟩
theorem isRational_single {K : Type*} [Field K] (n : ℤ) (c : K) :
    IsRational (HahnSeries.single n c : LaurentSeries K) := by
  refine ⟨RatFunc.C c * RatFunc.X ^ n, ?_⟩
  rw [map_mul, map_zpow₀, ← RatFunc.algebraMap_C, ← RatFunc.coePolynomial_eq_algebraMap,
    show algebraMap (RatFunc K) (LaurentSeries K) (Polynomial.C c : RatFunc K) =
      ((Polynomial.C c : RatFunc K) : LaurentSeries K) from rfl, ← RatFunc.coe_coe,
    Polynomial.coe_C, PowerSeries.coe_C, show algebraMap (RatFunc K) (LaurentSeries K) RatFunc.X =
      ((RatFunc.X : RatFunc K) : LaurentSeries K) from rfl, RatFunc.coe_X, ← RatFunc.single_zpow,
    HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]
/-- A coerced power series `f` is rational as a Laurent series iff `IsRational f`. -/
theorem isRational_coe_powerSeries_iff {K : Type*} [Field K] (f : PowerSeries K) :
    IsRational (f : LaurentSeries K) ↔ _root_.PowerSeries.IsRational f :=
  isRational_iff.trans PowerSeries.isRational_iff_mem_range_ratFunc.symm
/-- A formal Laurent series over `K` is algebraic over `RatFunc K` iff algebraic over `K[X]`. -/
theorem isAlgebraic_ratFunc_iff_polynomial {K : Type*} [Field K] {f : LaurentSeries K} :
    IsAlgebraic (RatFunc K) f ↔ IsAlgebraic K[X] f :=
  (IsFractionRing.isAlgebraic_iff K[X] (RatFunc K) (LaurentSeries K)).symm

private lemma eq_single_mul_powerSeries_mk {K : Type*} [Field K] {f : LaurentSeries K} {m : ℤ}
    (hm : ∀ k < m, f.coeff k = 0) :
    f = HahnSeries.single m (1 : K) * (PowerSeries.mk fun n : ℕ ↦ f.coeff (m + n)) := by
  ext k; rw [HahnSeries.coeff_single_mul, one_mul, PowerSeries.coeff_coe]
  split_ifs with hk
  · exact hm k (sub_lt_zero.mp hk)
  · have hnn : 0 ≤ k - m := sub_nonneg.mpr (not_lt.mp fun h ↦ hk (sub_lt_zero.mpr h))
    rw [PowerSeries.coeff_mk, Int.natAbs_eq_iff.mpr (Or.inl (Int.ofNat_natAbs_of_nonneg hnn).symm)]
    congr 1; rw [Int.ofNat_natAbs_of_nonneg hnn]; ring

/-- Over a finite field `Fq`, a formal Laurent series `f : LaurentSeries Fq` whose coefficients
vanish below `m` is rational if and only if `(fun n ↦ f.coeff (m + n))` is eventually periodic. -/
theorem isRational_iff_isEventuallyPeriodicSeq_coeff_from {Fq : Type*} [Field Fq] [Finite Fq]
    {f : LaurentSeries Fq} {m : ℤ} (hm : ∀ k < m, f.coeff k = 0) :
    IsRational f ↔ Function.IsEventuallyPeriodicSeq (fun n : ℕ ↦ f.coeff (m + n)) := by
  let h : PowerSeries Fq := PowerSeries.mk fun n : ℕ ↦ f.coeff (m + n)
  have hf := eq_single_mul_powerSeries_mk hm
  rw [show (fun n : ℕ ↦ f.coeff (m + n)) = fun n ↦ PowerSeries.coeff n h from
    funext fun n ↦ by simp [h], ← PowerSeries.isRational_iff_isEventuallyPeriodicSeq_coeff,
    ← isRational_coe_powerSeries_iff h]
  refine ⟨fun hrat ↦ ?_, fun hrat ↦ hf ▸ (isRational_single m (1 : Fq)).mul hrat⟩
  rw [show (h : LaurentSeries Fq) = HahnSeries.single (-m) (1 : Fq) * f by
    rw [hf, ← mul_assoc, HahnSeries.single_mul_single, neg_add_cancel, mul_one,
      HahnSeries.single_zero_one, one_mul]]
  exact (isRational_single (-m) (1 : Fq)).mul hrat

/-- Over a finite field `Fq`, a formal Laurent series `f : LaurentSeries Fq` is rational if and
only if its coefficient sequence starting at `f.order` is eventually periodic. -/
theorem isRational_iff_isEventuallyPeriodicSeq_coeff {Fq : Type*} [Field Fq] [Finite Fq]
    (f : LaurentSeries Fq) :
    IsRational f ↔ Function.IsEventuallyPeriodicSeq (fun n : ℕ ↦ f.coeff (f.order + n)) :=
  isRational_iff_isEventuallyPeriodicSeq_coeff_from fun _ hk ↦
    HahnSeries.coeff_eq_zero_of_lt_order hk

/-- Over a finite field `Fq` of characteristic `p`, a formal Laurent series `f : LaurentSeries Fq`
whose coefficients vanish below `m` is algebraic over `RatFunc Fq` if and only if
`(fun n ↦ f.coeff (m + n))` is `p`-automatic. -/
theorem isAlgebraic_iff_isAutomatic_coeff_from {Fq : Type*} [Field Fq] [Finite Fq] (p : ℕ)
    [Fact p.Prime] [CharP Fq p] {f : LaurentSeries Fq} {m : ℤ} (hm : ∀ k < m, f.coeff k = 0) :
    IsAlgebraic (RatFunc Fq) f ↔ TauCeti.IsAutomatic p (fun n : ℕ ↦ f.coeff (m + n)) := by
  have : NeZero p := ⟨(Fact.out : Nat.Prime p).ne_zero⟩
  let h : PowerSeries Fq := PowerSeries.mk fun n : ℕ ↦ f.coeff (m + n)
  have hf : f = algebraMap (RatFunc Fq) (LaurentSeries Fq) (RatFunc.X ^ m) *
      (h : LaurentSeries Fq) := by
    rw [map_zpow₀, show algebraMap (RatFunc Fq) (LaurentSeries Fq) RatFunc.X =
      ((RatFunc.X : RatFunc Fq) : LaurentSeries Fq) from rfl, RatFunc.coe_X, ← RatFunc.single_zpow]
    exact eq_single_mul_powerSeries_mk hm
  have halg_h : IsAlgebraic (RatFunc Fq) f ↔ IsAlgebraic (RatFunc Fq) (h : LaurentSeries Fq) := by
    refine ⟨fun halg ↦ ?_, fun halg ↦ hf ▸ (isAlgebraic_algebraMap _).mul halg⟩
    rw [show (h : LaurentSeries Fq) = algebraMap (RatFunc Fq) (LaurentSeries Fq)
        (RatFunc.X ^ (-m)) * f by
      rw [hf, ← mul_assoc, ← map_mul, ← zpow_add₀ RatFunc.X_ne_zero, neg_add_cancel, zpow_zero,
        map_one, one_mul]]
    exact (isAlgebraic_algebraMap _).mul halg
  have hpoly : IsAlgebraic Fq[X] (h : LaurentSeries Fq) ↔ IsAlgebraic Fq[X] h :=
    isAlgebraic_algHom_iff (IsScalarTower.toAlgHom Fq[X] (PowerSeries Fq) (LaurentSeries Fq))
      HahnSeries.ofPowerSeries_injective
  rw [halg_h, isAlgebraic_ratFunc_iff_polynomial, hpoly,
    PowerSeries.isAlgebraic_iff_isAutomatic_char_coeff p]; simp [h]

/-- Over a finite field `Fq` of characteristic `p`, a formal Laurent series `f : LaurentSeries Fq`
is algebraic over `RatFunc Fq` if and only if its coefficient sequence starting at `f.order` is
`p`-automatic. -/
theorem isAlgebraic_iff_isAutomatic_coeff {Fq : Type*} [Field Fq] [Finite Fq] (p : ℕ)
    [Fact p.Prime] [CharP Fq p] (f : LaurentSeries Fq) :
    IsAlgebraic (RatFunc Fq) f ↔ TauCeti.IsAutomatic p (fun n : ℕ ↦ f.coeff (f.order + n)) :=
  isAlgebraic_iff_isAutomatic_coeff_from p fun _ hk ↦ HahnSeries.coeff_eq_zero_of_lt_order hk

end LaurentSeries

/-! ### Part 2: $(\Gamma, \pi)$-Expansions, Property A & Property B, and $\mathbb{F}_q((\pi))$ -/

namespace Place

open TauCeti (Place IsFunctionField)

section CompleteResidueSystem
variable {k F : Type*} [Field k] [Field F] [Algebra k F] (P : Place k F)

/-- A subset `Γ ⊆ A_v` is a *complete residue system* modulo `π A_v`. -/
def IsCompleteResidueSystem (Γ : Set P.Completion) (π : P.Completion) : Prop :=
  Γ ⊆ (P.completionPlace.integers : Set P.Completion) ∧ ∀ x ∈ P.completionPlace.integers,
    ∃! γ, γ ∈ Γ ∧ ∃ u ∈ P.completionPlace.integers, x - γ = π * u
theorem isCompleteResidueSystem_def (Γ : Set P.Completion) (π : P.Completion) :
    IsCompleteResidueSystem P Γ π = (Γ ⊆ (P.completionPlace.integers : Set P.Completion) ∧
      ∀ x ∈ P.completionPlace.integers,
        ∃! γ, γ ∈ Γ ∧ ∃ u ∈ P.completionPlace.integers, x - γ = π * u) := (rfl)

variable {P}
theorem IsCompleteResidueSystem.subset_integers {Γ : Set P.Completion} {π : P.Completion}
    (hΓ : IsCompleteResidueSystem P Γ π) : Γ ⊆ (P.completionPlace.integers : Set P.Completion) :=
  hΓ.1

/-- For `0 < ord π`, multiples `π * u` (`u ∈ A_v`) are precisely `filtration (ord π)`. -/
theorem exists_mem_integers_mul_eq_iff_mem_filtration {π y : P.Completion}
    (hπ : 0 < P.completionPlace.ord π) : (∃ u ∈ P.completionPlace.integers, y = π * u) ↔
      y ∈ P.completionPlace.filtration (P.completionPlace.ord π) := by
  have hπ0 : π ≠ 0 := fun h ↦ by simp [h] at hπ
  constructor
  · rintro ⟨u, hu, rfl⟩
    simpa only [add_zero] using P.completionPlace.mul_mem_filtration
      (P.completionPlace.mem_filtration_ord π) (P.completionPlace.mem_filtration_zero_iff.mpr hu)
  · intro hy; refine ⟨y / π, ?_, (mul_div_cancel₀ y hπ0).symm⟩
    rcases eq_or_ne y 0 with rfl | hy0
    · simp
    · rw [P.completionPlace.mem_integers_iff_ord_nonneg, P.completionPlace.ord_div hy0 hπ0]
      have hle := (P.completionPlace.mem_filtration_iff_le_ord hy0).mp hy; omega

private noncomputable def completeResidueEquivQuotient {Γ : Set P.Completion} {π : P.Completion}
    (hπ : 0 < P.completionPlace.ord π) (hΓ : IsCompleteResidueSystem P Γ π) :
    Γ ≃ (↥(P.completionPlace.filtration 0) ⧸ (P.completionPlace.filtration
      (P.completionPlace.ord π)).submoduleOf (P.completionPlace.filtration 0)) := by
  refine Equiv.ofBijective (fun γ ↦ Submodule.Quotient.mk ⟨γ.1,
    P.completionPlace.mem_filtration_zero_iff.mpr (hΓ.subset_integers γ.2)⟩) ⟨?_, ?_⟩
  · rintro ⟨γ₁, hγ₁⟩ ⟨γ₂, hγ₂⟩ heq; rw [Submodule.Quotient.eq] at heq
    obtain ⟨u, hu, hdiff⟩ := (exists_mem_integers_mul_eq_iff_mem_filtration hπ).mpr
      (Submodule.mem_comap.mp heq)
    exact Subtype.ext ((hΓ.2 γ₁ (hΓ.subset_integers hγ₁)).unique
      ⟨hγ₁, 0, zero_mem _, by simp⟩ ⟨hγ₂, u, hu, hdiff⟩)
  · intro q; obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨γ, ⟨hγ, u, hu, hdiff⟩, -⟩ := hΓ.2 x (P.completionPlace.mem_filtration_zero_iff.mp hx)
    refine ⟨⟨γ, hγ⟩, ?_⟩; rw [Submodule.Quotient.eq]
    exact Submodule.mem_comap.mpr (by simpa using (P.completionPlace.filtration
      (P.completionPlace.ord π)).neg_mem ((exists_mem_integers_mul_eq_iff_mem_filtration hπ).mp
        ⟨u, hu, hdiff⟩))

private lemma finiteDimensional_quotient_integers (P : Place k F) (hF : IsFunctionField k F)
    (n : ℤ) : FiniteDimensional k (↥(P.completionPlace.filtration 0) ⧸
      (P.completionPlace.filtration n).submoduleOf (P.completionPlace.filtration 0)) := by
  have := P.finiteDimensional_residueField hF
  have := P.residueFieldEquivCompletion.toLinearEquiv.finiteDimensional
  exact P.completionPlace.finiteDimensional_quotient_filtration 0 n

private lemma finrank_quotient_filtration_congr {a b b' : ℤ} (h : b = b') :
    Module.finrank k (↥(P.completionPlace.filtration a) ⧸
        (P.completionPlace.filtration b).submoduleOf (P.completionPlace.filtration a)) =
      Module.finrank k (↥(P.completionPlace.filtration a) ⧸
        (P.completionPlace.filtration b').submoduleOf (P.completionPlace.filtration a)) := by
  subst h; rfl

/-- A complete residue system modulo `π A_v` (`0 < ord π`) is finite over a finite field `k`. -/
theorem IsCompleteResidueSystem.finite [Finite k] (hF : IsFunctionField k F)
    {Γ : Set P.Completion} {π : P.Completion}
    (hπ : 0 < P.completionPlace.ord π) (hΓ : IsCompleteResidueSystem P Γ π) : Γ.Finite := by
  have := finiteDimensional_quotient_integers P hF (P.completionPlace.ord π)
  let Q := ↥(P.completionPlace.filtration 0) ⧸ (P.completionPlace.filtration
    (P.completionPlace.ord π)).submoduleOf (P.completionPlace.filtration 0)
  have : Finite Q := Finite.of_equiv _ (Module.finBasis k Q).equivFun.toEquiv.symm
  exact Set.finite_coe_iff.mp (Finite.of_equiv _ (completeResidueEquivQuotient hπ hΓ).symm)

/-- Cardinality `|Γ| = |k| ^ (ord π * deg P)` of a complete residue system modulo `π A_v`. -/
theorem IsCompleteResidueSystem.ncard_eq [Fintype k] (hF : IsFunctionField k F)
    {Γ : Set P.Completion} {π : P.Completion}
    (hπ : 0 < P.completionPlace.ord π) (hΓ : IsCompleteResidueSystem P Γ π) :
    Γ.ncard = Fintype.card k ^ ((P.completionPlace.ord π).toNat * P.degree) := by
  have := finiteDimensional_quotient_integers P hF (P.completionPlace.ord π)
  let Q := ↥(P.completionPlace.filtration 0) ⧸ (P.completionPlace.filtration
    (P.completionPlace.ord π)).submoduleOf (P.completionPlace.filtration 0)
  have hcardQ : Nat.card Q = Fintype.card k ^ Module.finrank k Q := by
    rw [Nat.card_congr (Module.finBasis k Q).equivFun.toEquiv, Nat.card_pi, Finset.prod_const,
      Finset.card_fin, Nat.card_eq_fintype_card]
  have hrank : Module.finrank k Q = (P.completionPlace.ord π).toNat * P.degree := by
    rw [← P.degree_completionPlace]
    exact (finrank_quotient_filtration_congr (by omega : P.completionPlace.ord π =
      0 + ((P.completionPlace.ord π).toNat : ℤ))).trans
        (P.completionPlace.finrank_quotient_filtration_add 0 (P.completionPlace.ord π).toNat)
  rw [← Nat.card_coe_set_eq, Nat.card_congr (completeResidueEquivQuotient hπ hΓ), hcardQ, hrank]

/-- A complete residue system modulo `π A_v` (`0 < ord π`) has at least two elements. -/
theorem IsCompleteResidueSystem.two_le_ncard [Finite k] (hF : IsFunctionField k F)
    {Γ : Set P.Completion} {π : P.Completion}
    (hπ : 0 < P.completionPlace.ord π) (hΓ : IsCompleteResidueSystem P Γ π) : 2 ≤ Γ.ncard := by
  classical
  have := Fintype.ofFinite k
  rw [hΓ.ncard_eq hF hπ]
  have h1 : 1 ≤ (P.completionPlace.ord π).toNat := by omega
  have h2 : 1 ≤ P.degree := P.one_le_degree_of_isFunctionField hF
  exact (Nat.succ_le_of_lt Fintype.one_lt_card).trans
    (Nat.le_self_pow (Nat.mul_pos h1 h2).ne' (Fintype.card k))
end CompleteResidueSystem

section Expansions
variable {k F : Type*} [Field k] [Field F] [Algebra k F] (P : Place k F)

/-- `a : ℕ → P.Completion` is a `(Γ, π)`-expansion of `x` starting at `m : ℤ`. -/
def IsExpansionFrom (Γ : Set P.Completion) (π : P.Completion) (m : ℤ) (x : P.Completion)
    (a : ℕ → P.Completion) : Prop :=
  (∀ n, a n ∈ Γ) ∧ Filter.Tendsto (fun N ↦ ∑ n ∈ Finset.range N, a n * π ^ (m + (n : ℤ)))
    Filter.atTop (nhds x)
theorem isExpansionFrom_def (Γ : Set P.Completion) (π : P.Completion) (m : ℤ) (x : P.Completion)
    (a : ℕ → P.Completion) : IsExpansionFrom P Γ π m x a = ((∀ n, a n ∈ Γ) ∧ Filter.Tendsto
      (fun N ↦ ∑ n ∈ Finset.range N, a n * π ^ (m + (n : ℤ))) Filter.atTop (nhds x)) := (rfl)

variable {P}
private lemma term_mem_filtration {π c : P.Completion} (hc : c ∈ P.completionPlace.integers)
    (j : ℤ) : c * π ^ j ∈ P.completionPlace.filtration (j * P.completionPlace.ord π) := by
  have h2 := P.completionPlace.mem_filtration_ord (π ^ j); rw [P.completionPlace.ord_zpow] at h2
  simpa only [zero_add] using
    P.completionPlace.mul_mem_filtration (P.completionPlace.mem_filtration_zero_iff.mpr hc) h2

private lemma partialSum_diff_mem_filtration {π : P.Completion}
    (hπ : 0 < P.completionPlace.ord π) (m : ℤ) {a : ℕ → P.Completion}
    (ha : ∀ n, a n ∈ P.completionPlace.integers) {N M : ℕ} (hNM : N ≤ M) :
    (∑ n ∈ Finset.range M, a n * π ^ (m + (n : ℤ))) -
      (∑ n ∈ Finset.range N, a n * π ^ (m + (n : ℤ))) ∈
        P.completionPlace.filtration ((m + (N : ℤ)) * P.completionPlace.ord π) := by
  rw [← Finset.sum_Ico_eq_sub _ hNM]
  refine Submodule.sum_mem _ fun n hn ↦ P.completionPlace.filtration_antitone
    (mul_le_mul_of_nonneg_right (by have := (Finset.mem_Ico.mp hn).1; omega) hπ.le)
    (term_mem_filtration (ha n) (m + (n : ℤ)))

private lemma eq_zero_of_forall_mem_filtration {π : P.Completion}
    (hπ : 0 < P.completionPlace.ord π) {z : P.Completion}
    (hz : ∀ N : ℕ, z ∈ P.completionPlace.filtration ((N : ℤ) * P.completionPlace.ord π)) :
    z = 0 := by
  by_contra hz0; let N : ℕ := (P.completionPlace.ord z).toNat + 1
  have hle := (P.completionPlace.mem_filtration_iff_le_ord hz0).mp (hz N)
  have hN : P.completionPlace.ord z < (N : ℤ) := by dsimp [N]; omega
  have h1 : (N : ℤ) ≤ (N : ℤ) * P.completionPlace.ord π :=
    le_mul_of_one_le_right (Nat.cast_nonneg N) (by omega)
  omega

private lemma existsUnique_series_limit {π : P.Completion} (hπ : 0 < P.completionPlace.ord π)
    {c : ℕ → P.Completion} (hc : ∀ n, c n ∈ P.completionPlace.integers) :
    ∃! y : P.Completion, ∀ N : ℕ, y - ∑ n ∈ Finset.range N, c n * π ^ (n : ℤ) ∈
      P.completionPlace.filtration ((N : ℤ) * P.completionPlace.ord π) := by
  let S : ℕ → P.Completion := fun N ↦ ∑ n ∈ Finset.range N, c n * π ^ (n : ℤ)
  have hdiff : ∀ ⦃N M : ℕ⦄, N ≤ M → S M - S N ∈
      P.completionPlace.filtration ((N : ℤ) * P.completionPlace.ord π) := fun N M hNM ↦ by
    simpa [S] using partialSum_diff_mem_filtration hπ 0 hc hNM
  obtain ⟨y, hy⟩ := P.exists_forall_sub_mem_completionPlace_filtration (fun N M hNM ↦
    P.completionPlace.filtration_antitone (le_mul_of_one_le_right (Nat.cast_nonneg N) (by omega))
      (hdiff hNM))
  have hto : ((P.completionPlace.ord π).toNat : ℤ) = P.completionPlace.ord π := by omega
  have hy_filt : ∀ N : ℕ, y - S N ∈
      P.completionPlace.filtration ((N : ℤ) * P.completionPlace.ord π) := fun N ↦ by
    have hM_eq : ((N * (P.completionPlace.ord π).toNat : ℕ) : ℤ) =
        (N : ℤ) * P.completionPlace.ord π := by rw [Nat.cast_mul, hto]
    have h1 := hy (N * (P.completionPlace.ord π).toNat); rw [hM_eq] at h1
    convert (P.completionPlace.filtration ((N : ℤ) * P.completionPlace.ord π)).add_mem h1
      (hdiff (Nat.le_mul_of_pos_right N (Int.lt_toNat.mpr hπ))) using 1; ring
  refine ⟨y, hy_filt, fun z hz ↦ sub_eq_zero.mp (eq_zero_of_forall_mem_filtration hπ fun N ↦ ?_)⟩
  convert (P.completionPlace.filtration ((N : ℤ) * P.completionPlace.ord π)).sub_mem
    (hz N) (hy_filt N) using 1; ring

/-- `IsExpansionFrom` is equivalent to coefficient membership in `Γ` together with filtration
convergence of all finite partial sums. -/
theorem isExpansionFrom_iff_forall_sub_mem_filtration {Γ : Set P.Completion} {π : P.Completion}
    (hπ : 0 < P.completionPlace.ord π) (hΓ : Γ ⊆ (P.completionPlace.integers : Set P.Completion))
    {m : ℤ} {x : P.Completion} {a : ℕ → P.Completion} :
    IsExpansionFrom P Γ π m x a ↔ (∀ n, a n ∈ Γ) ∧ ∀ N : ℕ,
      x - ∑ n ∈ Finset.range N, a n * π ^ (m + (n : ℤ)) ∈
        P.completionPlace.filtration ((m + (N : ℤ)) * P.completionPlace.ord π) := by
  refine and_congr_right fun ha ↦ ⟨fun htend N ↦ ?_, fun hfilt ↦ ?_⟩
  · exact (P.isClosed_completionPlace_filtration _).mem_of_tendsto (htend.sub tendsto_const_nhds)
      (Filter.eventually_ge_atTop N |>.mono fun M hNM ↦
        partialSum_diff_mem_filtration hπ m (fun n ↦ hΓ (ha n)) hNM)
  · rw [Filter.tendsto_iff_forall_eventually_mem]; intro U hU
    obtain ⟨γ, hγ⟩ := Valued.mem_nhds.mp hU
    obtain ⟨K, hK⟩ := WithZero.exists_exp_neg_natCast_lt
      (MonoidWithZeroHom.ValueGroup₀.embedding_unit_ne_zero γ)
    refine Filter.eventually_ge_atTop (K + (-m).toNat) |>.mono fun N hN ↦ ?_
    have hKN : (K : ℤ) ≤ (m + (N : ℤ)) * P.completionPlace.ord π :=
      (show (K : ℤ) ≤ m + (N : ℤ) by omega).trans (le_mul_of_one_le_right (by omega) (by omega))
    have hmem := P.completionPlace.filtration_antitone hKN (hfilt N)
    rw [P.completionPlace.mem_filtration_iff, P.completionPlace_valuation, Valuation.map_sub_swap]
      at hmem
    exact hγ (by
      rw [Set.mem_ofPred_eq, Valuation.restrict_lt_iff_lt_embedding]; exact hmem.trans_lt hK)

/-- Remainder of the `N`-th partial sum of a `(Γ, π)`-expansion lies in the `(m + N) * ord π`
filtration submodule. -/
theorem IsExpansionFrom.sub_sum_mem {Γ : Set P.Completion} {π : P.Completion}
    (hπ : 0 < P.completionPlace.ord π) (hΓ : Γ ⊆ (P.completionPlace.integers : Set P.Completion))
    {m : ℤ} {x : P.Completion} {a : ℕ → P.Completion} (ha : IsExpansionFrom P Γ π m x a)
    (N : ℕ) : x - ∑ n ∈ Finset.range N, a n * π ^ (m + (n : ℤ)) ∈
      P.completionPlace.filtration ((m + (N : ℤ)) * P.completionPlace.ord π) :=
  ((isExpansionFrom_iff_forall_sub_mem_filtration hπ hΓ).mp ha).2 N

/-- Every sequence in `Γ ⊆ A_v` yields a convergent `(Γ, π)`-expansion starting at `m : ℤ`. -/
theorem exists_isExpansionFrom_of_forall_mem {Γ : Set P.Completion} {π : P.Completion}
    (hπ : 0 < P.completionPlace.ord π) (hΓ : Γ ⊆ (P.completionPlace.integers : Set P.Completion))
    (m : ℤ) {a : ℕ → P.Completion} (ha : ∀ n, a n ∈ Γ) :
    ∃ x ∈ P.completionPlace.filtration (m * P.completionPlace.ord π),
      IsExpansionFrom P Γ π m x a := by
  obtain ⟨y, hy_filt, -⟩ := existsUnique_series_limit hπ (fun n ↦ hΓ (ha n))
  have hπ0 : π ≠ 0 := fun h ↦ by simp [h] at hπ
  have hx_exp : IsExpansionFrom P Γ π m (π ^ m * y) a := by
    rw [isExpansionFrom_iff_forall_sub_mem_filtration hπ hΓ]; refine ⟨ha, fun N ↦ ?_⟩
    have hsum : ∑ n ∈ Finset.range N, a n * π ^ (m + (n : ℤ)) =
        π ^ m * ∑ n ∈ Finset.range N, a n * π ^ (n : ℤ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by rw [zpow_add₀ hπ0]; ring
    rw [hsum, ← mul_sub, show (m + (N : ℤ)) * P.completionPlace.ord π =
      m * P.completionPlace.ord π + (N : ℤ) * P.completionPlace.ord π by ring]
    have hπm := P.completionPlace.mem_filtration_ord (π ^ m)
    rw [P.completionPlace.ord_zpow] at hπm
    exact P.completionPlace.mul_mem_filtration hπm (hy_filt N)
  exact ⟨π ^ m * y, by simpa using hx_exp.sub_sum_mem hπ hΓ 0, hx_exp⟩

private noncomputable def expansionRem (P : Place k F) (Γ : Set P.Completion) (π : P.Completion)
    (hΓ : IsCompleteResidueSystem P Γ π) (r₀ : P.completionPlace.integers) :
    ℕ → P.completionPlace.integers
  | 0 => r₀
  | n + 1 => let y := expansionRem P Γ π hΓ r₀ n; let h := (hΓ.2 y.1 y.2).exists
      ⟨h.choose_spec.2.choose, h.choose_spec.2.choose_spec.1⟩

/-- Every element `x ∈ filtration (m * ord π)` admits a unique `(Γ, π)`-expansion starting at
`m : ℤ`. -/
theorem existsUnique_isExpansionFrom {Γ : Set P.Completion} {π : P.Completion}
    (hπ : 0 < P.completionPlace.ord π) (hΓ : IsCompleteResidueSystem P Γ π) {m : ℤ}
    {x : P.Completion} (hx : x ∈ P.completionPlace.filtration (m * P.completionPlace.ord π)) :
    ∃! a : ℕ → P.Completion, IsExpansionFrom P Γ π m x a := by
  have hπ0 : π ≠ 0 := fun h ↦ by simp [h] at hπ
  have hx0 : π ^ (-m) * x ∈ P.completionPlace.integers := by
    apply P.completionPlace.mem_filtration_zero_iff.mp
    have hπm := P.completionPlace.mem_filtration_ord (π ^ (-m))
    rw [P.completionPlace.ord_zpow] at hπm
    simpa [neg_mul] using P.completionPlace.mul_mem_filtration hπm hx
  let rem := expansionRem P Γ π hΓ ⟨π ^ (-m) * x, hx0⟩
  let a : ℕ → P.Completion := fun n ↦ (hΓ.2 (rem n).1 (rem n).2).exists.choose
  have ha_mem : ∀ n, a n ∈ Γ := fun n ↦ (hΓ.2 (rem n).1 (rem n).2).exists.choose_spec.1
  have hrem_sum : ∀ N : ℕ, (rem 0 : P.Completion) - ∑ n ∈ Finset.range N, a n * π ^ (n : ℤ) =
      π ^ (N : ℤ) * (rem N : P.Completion) := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      have hs : (rem N : P.Completion) - a N = π * (rem (N + 1) : P.Completion) :=
        (hΓ.2 (rem N).1 (rem N).2).exists.choose_spec.2.choose_spec.2
      rw [Finset.sum_range_succ, sub_add_eq_sub_sub, ih, Nat.cast_add, Nat.cast_one,
        zpow_add₀ hπ0, zpow_one, mul_comm (a N), ← mul_sub, hs]; ring
  have ha_exp : IsExpansionFrom P Γ π m x a := by
    rw [isExpansionFrom_iff_forall_sub_mem_filtration hπ hΓ.subset_integers]
    refine ⟨ha_mem, fun N ↦ ?_⟩
    have hm_mul := congrArg (π ^ m * ·) (hrem_sum N)
    have hπm : π ^ m * (rem 0 : P.Completion) = x := by
      change π ^ m * (π ^ (-m) * x) = x
      rw [← mul_assoc, ← zpow_add₀ hπ0, add_neg_cancel, zpow_zero, one_mul]
    have hsum : π ^ m * ∑ n ∈ Finset.range N, a n * π ^ (n : ℤ) =
        ∑ n ∈ Finset.range N, a n * π ^ (m + (n : ℤ)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by rw [zpow_add₀ hπ0]; ring
    rw [mul_sub, hπm, hsum] at hm_mul
    rw [hm_mul, ← mul_assoc, ← zpow_add₀ hπ0, mul_comm (π ^ (m + (N : ℤ)))]
    exact term_mem_filtration (rem N).2 (m + (N : ℤ))
  refine ⟨a, ha_exp, fun b hb ↦ funext fun n ↦ ?_⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hsub : (b n - a n) * π ^ (m + (n : ℤ)) ∈
        P.completionPlace.filtration ((m + ((n + 1 : ℕ) : ℤ)) * P.completionPlace.ord π) := by
      have hdiff := (P.completionPlace.filtration _).sub_mem
        (ha_exp.sub_sum_mem hπ hΓ.subset_integers (n + 1))
        (hb.sub_sum_mem hπ hΓ.subset_integers (n + 1))
      have hpref : ∑ i ∈ Finset.range n, b i * π ^ (m + (i : ℤ)) =
          ∑ i ∈ Finset.range n, a i * π ^ (m + (i : ℤ)) :=
        Finset.sum_congr rfl fun i hi ↦ by rw [ih i (Finset.mem_range.mp hi)]
      convert hdiff using 1; rw [Finset.sum_range_succ, Finset.sum_range_succ, hpref]; ring
    have hπneg := P.completionPlace.mem_filtration_ord (π ^ (-(m + (n : ℤ))))
    rw [P.completionPlace.ord_zpow] at hπneg
    have hmul := P.completionPlace.mul_mem_filtration hsub hπneg
    rw [mul_assoc, ← zpow_add₀ hπ0, add_neg_cancel, zpow_zero, mul_one,
      show (m + ((n + 1 : ℕ) : ℤ)) * P.completionPlace.ord π +
        -(m + (n : ℤ)) * P.completionPlace.ord π = P.completionPlace.ord π by push_cast; ring]
      at hmul
    obtain ⟨u, hu, hdiff⟩ := (exists_mem_integers_mul_eq_iff_mem_filtration hπ).mpr (by
      simpa using (P.completionPlace.filtration (P.completionPlace.ord π)).neg_mem hmul)
    exact ((hΓ.2 (a n) (hΓ.subset_integers (ha_mem n))).unique
      ⟨ha_mem n, 0, zero_mem _, by simp⟩ ⟨hb.1 n, u, hu, hdiff⟩).symm

variable (P)
/-- The canonical starting exponent `⌊ord x / ord π⌋` (with `0` at `x = 0`). -/
noncomputable def expansionStart (π x : P.Completion) : ℤ :=
  @ite _ (x = 0) (Classical.propDecidable _) 0 (P.completionPlace.ord x / P.completionPlace.ord π)
theorem expansionStart_def (π x : P.Completion) : expansionStart P π x =
    @ite _ (x = 0) (Classical.propDecidable _) 0
      (P.completionPlace.ord x / P.completionPlace.ord π) := (rfl)

/-- The unique coefficient sequence of the `(Γ, π)`-expansion of `x` starting at `m : ℤ`. -/
noncomputable def expansionSeqFrom (Γ : Set P.Completion) (π : P.Completion) (m : ℤ)
    (x : P.Completion) : ℕ → P.Completion :=
  @dite _ (0 < P.completionPlace.ord π ∧ IsCompleteResidueSystem P Γ π ∧
      x ∈ P.completionPlace.filtration (m * P.completionPlace.ord π))
    (Classical.propDecidable _)
    (fun h ↦ (existsUnique_isExpansionFrom h.1 h.2.1 h.2.2).exists.choose) (fun _ ↦ 0)
theorem expansionSeqFrom_def (Γ : Set P.Completion) (π : P.Completion) (m : ℤ)
    (x : P.Completion) : expansionSeqFrom P Γ π m x =
    @dite _ (0 < P.completionPlace.ord π ∧ IsCompleteResidueSystem P Γ π ∧
        x ∈ P.completionPlace.filtration (m * P.completionPlace.ord π))
      (Classical.propDecidable _)
      (fun h ↦ (existsUnique_isExpansionFrom h.1 h.2.1 h.2.2).exists.choose) (fun _ ↦ 0) := (rfl)

/-- The canonical `(Γ, π)`-expansion sequence of `x : P.Completion` at `expansionStart P π x`. -/
noncomputable def expansionSeq (Γ : Set P.Completion) (π x : P.Completion) : ℕ → P.Completion :=
  expansionSeqFrom P Γ π (expansionStart P π x) x
theorem expansionSeq_def (Γ : Set P.Completion) (π x : P.Completion) :
    expansionSeq P Γ π x = expansionSeqFrom P Γ π (expansionStart P π x) x := (rfl)

variable {P}
/-- `expansionSeqFrom P Γ π m x` is a `(Γ, π)`-expansion of `x` starting at `m`. -/
theorem isExpansionFrom_expansionSeqFrom {Γ : Set P.Completion} {π : P.Completion}
    (hπ : 0 < P.completionPlace.ord π) (hΓ : IsCompleteResidueSystem P Γ π) {m : ℤ}
    {x : P.Completion} (hx : x ∈ P.completionPlace.filtration (m * P.completionPlace.ord π)) :
    IsExpansionFrom P Γ π m x (expansionSeqFrom P Γ π m x) := by
  have hcond : 0 < P.completionPlace.ord π ∧ IsCompleteResidueSystem P Γ π ∧
      x ∈ P.completionPlace.filtration (m * P.completionPlace.ord π) := ⟨hπ, hΓ, hx⟩
  rw [expansionSeqFrom_def, dite_eq_left hcond]
  exact (existsUnique_isExpansionFrom hcond.1 hcond.2.1 hcond.2.2).exists.choose_spec

/-- Any `(Γ, π)`-expansion of `x` starting at `m` equals `expansionSeqFrom P Γ π m x`. -/
theorem eq_expansionSeqFrom_of_isExpansionFrom {Γ : Set P.Completion} {π : P.Completion}
    (hπ : 0 < P.completionPlace.ord π) (hΓ : IsCompleteResidueSystem P Γ π) {m : ℤ}
    {x : P.Completion} {a : ℕ → P.Completion} (ha : IsExpansionFrom P Γ π m x a) :
    a = expansionSeqFrom P Γ π m x := by
  have hx : x ∈ P.completionPlace.filtration (m * P.completionPlace.ord π) := by
    simpa using ha.sub_sum_mem hπ hΓ.subset_integers 0
  exact (existsUnique_isExpansionFrom hπ hΓ hx).unique ha
    (isExpansionFrom_expansionSeqFrom hπ hΓ hx)

/-- `expansionSeq P Γ π x` is a `(Γ, π)`-expansion of `x` starting at `expansionStart P π x`. -/
theorem isExpansionFrom_expansionSeq {Γ : Set P.Completion} {π : P.Completion}
    (hπ : 0 < P.completionPlace.ord π) (hΓ : IsCompleteResidueSystem P Γ π) (x : P.Completion) :
    IsExpansionFrom P Γ π (expansionStart P π x) x (expansionSeq P Γ π x) := by
  rw [expansionSeq_def]; refine isExpansionFrom_expansionSeqFrom hπ hΓ ?_
  rcases eq_or_ne x 0 with rfl | hx
  · exact Submodule.zero_mem _
  · rw [expansionStart_def, ite_eq_right hx]
    exact (P.completionPlace.mem_filtration_iff_le_ord hx).mpr
      (Int.ediv_mul_le (P.completionPlace.ord x) hπ.ne')

/-- For `x ≠ 0`, `(m, a)` is the canonical `(Γ, π)`-expansion of `x` if and only if
`IsExpansionFrom P Γ π m x a` and `a 0 ∉ P.completionPlace.filtration (ord π)`. -/
theorem expansionStart_and_expansionSeq_unique {Γ : Set P.Completion} {π : P.Completion}
    (hπ : 0 < P.completionPlace.ord π) (hΓ : IsCompleteResidueSystem P Γ π) {x : P.Completion}
    (hx : x ≠ 0) {m : ℤ} {a : ℕ → P.Completion} :
    (IsExpansionFrom P Γ π m x a ∧
        a 0 ∉ P.completionPlace.filtration (P.completionPlace.ord π)) ↔
      (m = expansionStart P π x ∧ a = expansionSeq P Γ π x) := by
  have heq := Int.mul_ediv_add_emod (P.completionPlace.ord x) (P.completionPlace.ord π)
  have h0 := Int.emod_nonneg (P.completionPlace.ord x) hπ.ne'
  have hlt_rem := Int.emod_lt_of_pos (P.completionPlace.ord x) hπ
  constructor
  · rintro ⟨ha, ha0⟩; have ha0_ne : a 0 ≠ 0 := fun h ↦ ha0 (h ▸ Submodule.zero_mem _)
    have hπ0 : π ≠ 0 := fun h ↦ by simp [h] at hπ
    have ha0_ord_nonneg := P.completionPlace.mem_integers_iff_ord_nonneg.mp
      (hΓ.subset_integers (ha.1 0))
    have ha0_ord_lt : P.completionPlace.ord (a 0) < P.completionPlace.ord π :=
      lt_of_not_ge fun hle ↦ ha0 ((P.completionPlace.mem_filtration_iff_le_ord ha0_ne).mpr hle)
    let t₀ : P.Completion := a 0 * π ^ m
    have ht₀_ne : t₀ ≠ 0 := mul_ne_zero ha0_ne (zpow_ne_zero m hπ0)
    have ht₀_ord : P.completionPlace.ord t₀ =
        P.completionPlace.ord (a 0) + m * P.completionPlace.ord π := by
      rw [P.completionPlace.ord_mul ha0_ne (zpow_ne_zero m hπ0), P.completionPlace.ord_zpow]
    have hsub1 : x - t₀ ∈ P.completionPlace.filtration ((m + 1) * P.completionPlace.ord π) := by
      simpa [t₀] using ha.sub_sum_mem hπ hΓ.subset_integers 1
    have hord_x : P.completionPlace.ord x = P.completionPlace.ord t₀ := by
      rcases eq_or_ne (x - t₀) 0 with hzero | hne
      · rw [sub_eq_zero.mp hzero]
      · have hle := (P.completionPlace.mem_filtration_iff_le_ord hne).mp hsub1
        have hlt : P.completionPlace.ord t₀ < P.completionPlace.ord (x - t₀) := by
          rw [ht₀_ord]; rw [add_mul, one_mul] at hle; omega
        have hmin := P.completionPlace.ord_add_eq_min_of_ord_ne hne ht₀_ne (ne_of_gt hlt)
        rw [sub_add_cancel] at hmin; rw [hmin, min_eq_right hlt.le]
    have h1 : P.completionPlace.ord π * m ≤ P.completionPlace.ord x := by
      rw [hord_x, ht₀_ord, mul_comm]; omega
    have h2 : P.completionPlace.ord x < P.completionPlace.ord π * (m + 1) := by
      rw [hord_x, ht₀_ord, mul_comm (P.completionPlace.ord π), add_mul, one_mul]; omega
    have hm_eq : m = expansionStart P π x := by
      rw [expansionStart_def, ite_eq_right hx]
      have hlt1 : m < P.completionPlace.ord x / P.completionPlace.ord π + 1 := by nlinarith
      have hlt2 : P.completionPlace.ord x / P.completionPlace.ord π < m + 1 := by nlinarith
      omega
    exact ⟨hm_eq, by
      rw [expansionSeq_def, ← hm_eq]; exact eq_expansionSeqFrom_of_isExpansionFrom hπ hΓ ha⟩
  · rintro ⟨rfl, rfl⟩; refine ⟨isExpansionFrom_expansionSeq hπ hΓ x, fun ha0 ↦ ?_⟩
    have h1 := (isExpansionFrom_expansionSeq hπ hΓ x).sub_sum_mem hπ hΓ.subset_integers 1
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, add_zero, Nat.cast_one] at h1
    have hpow := P.completionPlace.mem_filtration_ord (π ^ expansionStart P π x)
    rw [P.completionPlace.ord_zpow] at hpow
    have hterm := P.completionPlace.mul_mem_filtration ha0 hpow
    rw [show P.completionPlace.ord π + expansionStart P π x * P.completionPlace.ord π =
      (expansionStart P π x + 1) * P.completionPlace.ord π by ring] at hterm
    have hx_mem := (P.completionPlace.filtration _).add_mem h1 hterm
    rw [sub_add_cancel] at hx_mem
    have hle := (P.completionPlace.mem_filtration_iff_le_ord hx).mp hx_mem
    rw [expansionStart_def, ite_eq_right hx] at hle; nlinarith
end Expansions

section PropertyAB
variable {k F : Type*} [Field k] [Field F] [Algebra k F] (P : Place k F)

/-- An element `x : P.Completion` is *rational* if it lies in `Set.range P.completionEmbedding`. -/
def IsRational (x : P.Completion) : Prop := x ∈ Set.range P.completionEmbedding
theorem isRational_def (x : P.Completion) :
    IsRational P x = (x ∈ Set.range P.completionEmbedding) := (rfl)
variable {P}
@[simp, grind =] theorem isRational_iff {x : P.Completion} :
    IsRational P x ↔ x ∈ Set.range P.completionEmbedding := (Iff.rfl)
theorem isRational_completionEmbedding (x : F) : IsRational P (P.completionEmbedding x) := ⟨x, rfl⟩
variable (P) in theorem isRational_zero : IsRational P 0 := ⟨0, map_zero _⟩
variable (P) in theorem isRational_one : IsRational P 1 := ⟨1, map_one _⟩
theorem IsRational.add {x y : P.Completion} : IsRational P x → IsRational P y →
    IsRational P (x + y) := by rintro ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨_, map_add _ _ _⟩
theorem IsRational.neg {x : P.Completion} : IsRational P x → IsRational P (-x) := by
  rintro ⟨a, rfl⟩; exact ⟨_, map_neg _ _⟩
theorem IsRational.sub {x y : P.Completion} : IsRational P x → IsRational P y →
    IsRational P (x - y) := by rintro ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨_, map_sub _ _ _⟩
theorem IsRational.mul {x y : P.Completion} : IsRational P x → IsRational P y →
    IsRational P (x * y) := by rintro ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨_, map_mul _ _ _⟩
theorem IsRational.inv {x : P.Completion} : IsRational P x → IsRational P x⁻¹ := by
  rintro ⟨a, rfl⟩; exact ⟨_, map_inv₀ _ _⟩
theorem IsRational.div {x y : P.Completion} : IsRational P x → IsRational P y →
    IsRational P (x / y) := by rintro ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨_, map_div₀ _ _ _⟩
theorem IsRational.zpow {x : P.Completion} (hx : IsRational P x) (n : ℤ) :
    IsRational P (x ^ n) := by obtain ⟨a, rfl⟩ := hx; exact ⟨a ^ n, map_zpow₀ _ _ _⟩

variable (P)
/-- An element `x : P.Completion` is *algebraic over `F`* if it is algebraic over
`P.completionEmbedding.fieldRange`. -/
def IsAlgebraicOver (x : P.Completion) : Prop := IsAlgebraic P.completionEmbedding.fieldRange x
theorem isAlgebraicOver_def (x : P.Completion) :
    IsAlgebraicOver P x = IsAlgebraic P.completionEmbedding.fieldRange x := (rfl)
variable {P}
@[simp, grind =] theorem isAlgebraicOver_iff {x : P.Completion} :
    IsAlgebraicOver P x ↔ IsAlgebraic P.completionEmbedding.fieldRange x := (Iff.rfl)

private noncomputable abbrev algCls (P : Place k F) : Subfield P.Completion :=
  (algebraicClosure P.completionEmbedding.fieldRange P.Completion).toSubfield
private lemma mem_algCls {x : P.Completion} : x ∈ algCls P ↔ IsAlgebraicOver P x :=
  mem_algebraicClosure_iff.trans isAlgebraicOver_iff.symm

theorem isAlgebraicOver_of_isRational {x : P.Completion} (hx : IsRational P x) :
    IsAlgebraicOver P x := by
  obtain ⟨x', rfl⟩ := hx
  exact isAlgebraicOver_iff.mpr <| isAlgebraic_algebraMap
    (⟨P.completionEmbedding x', ⟨x', rfl⟩⟩ : P.completionEmbedding.fieldRange)

variable (P) in theorem isAlgebraicOver_zero : IsAlgebraicOver P 0 :=
  mem_algCls.mp (algCls P).zero_mem
variable (P) in theorem isAlgebraicOver_one : IsAlgebraicOver P 1 :=
  mem_algCls.mp (algCls P).one_mem
theorem IsAlgebraicOver.add {x y : P.Completion} (hx : IsAlgebraicOver P x)
    (hy : IsAlgebraicOver P y) : IsAlgebraicOver P (x + y) :=
  mem_algCls.mp ((algCls P).add_mem (mem_algCls.mpr hx) (mem_algCls.mpr hy))
theorem IsAlgebraicOver.neg {x : P.Completion} (hx : IsAlgebraicOver P x) :
    IsAlgebraicOver P (-x) := mem_algCls.mp ((algCls P).neg_mem (mem_algCls.mpr hx))
theorem IsAlgebraicOver.sub {x y : P.Completion} (hx : IsAlgebraicOver P x)
    (hy : IsAlgebraicOver P y) : IsAlgebraicOver P (x - y) :=
  mem_algCls.mp ((algCls P).sub_mem (mem_algCls.mpr hx) (mem_algCls.mpr hy))
theorem IsAlgebraicOver.mul {x y : P.Completion} (hx : IsAlgebraicOver P x)
    (hy : IsAlgebraicOver P y) : IsAlgebraicOver P (x * y) :=
  mem_algCls.mp ((algCls P).mul_mem (mem_algCls.mpr hx) (mem_algCls.mpr hy))
theorem IsAlgebraicOver.inv {x : P.Completion} (hx : IsAlgebraicOver P x) :
    IsAlgebraicOver P x⁻¹ := mem_algCls.mp ((algCls P).inv_mem (mem_algCls.mpr hx))
theorem IsAlgebraicOver.div {x y : P.Completion} (hx : IsAlgebraicOver P x)
    (hy : IsAlgebraicOver P y) : IsAlgebraicOver P (x / y) :=
  mem_algCls.mp ((algCls P).div_mem (mem_algCls.mpr hx) (mem_algCls.mpr hy))
theorem IsAlgebraicOver.zpow {x : P.Completion} (hx : IsAlgebraicOver P x) (n : ℤ) :
    IsAlgebraicOver P (x ^ n) := mem_algCls.mp ((algCls P).zpow_mem (mem_algCls.mpr hx) n)

variable (P)
/-- `(Γ, π)` has *Property A* if `IsRational P x` iff `expansionSeq P Γ π x` is eventually
periodic for all `x : P.Completion`. -/
def HasPropertyA (Γ : Set P.Completion) (π : P.Completion) : Prop :=
  ∀ x : P.Completion, IsRational P x ↔ Function.IsEventuallyPeriodicSeq (expansionSeq P Γ π x)
theorem hasPropertyA_def (Γ : Set P.Completion) (π : P.Completion) : HasPropertyA P Γ π =
    (∀ x : P.Completion, IsRational P x ↔
      Function.IsEventuallyPeriodicSeq (expansionSeq P Γ π x)) := (rfl)

/-- `(Γ, π)` has *Property B* (in base `p`) if `IsAlgebraicOver P x` iff `expansionSeq P Γ π x` is
`p`-automatic for all `x : P.Completion`. -/
def HasPropertyB (p : ℕ) [NeZero p] (Γ : Set P.Completion) (π : P.Completion) : Prop :=
  ∀ x : P.Completion, IsAlgebraicOver P x ↔ TauCeti.IsAutomatic p (expansionSeq P Γ π x)
theorem hasPropertyB_def (p : ℕ) [NeZero p] (Γ : Set P.Completion) (π : P.Completion) :
    HasPropertyB P p Γ π = (∀ x : P.Completion, IsAlgebraicOver P x ↔
      TauCeti.IsAutomatic p (expansionSeq P Γ π x)) := (rfl)

variable {P}
@[simp, grind =] theorem hasPropertyA_iff {Γ : Set P.Completion} {π : P.Completion} :
    HasPropertyA P Γ π ↔ ∀ x : P.Completion, IsRational P x ↔
      Function.IsEventuallyPeriodicSeq (expansionSeq P Γ π x) := (Iff.rfl)
@[simp, grind =] theorem hasPropertyB_iff {p : ℕ} [NeZero p] {Γ : Set P.Completion}
    {π : P.Completion} : HasPropertyB P p Γ π ↔ ∀ x : P.Completion, IsAlgebraicOver P x ↔
      TauCeti.IsAutomatic p (expansionSeq P Γ π x) := (Iff.rfl)

private lemma exists_mem_not_mem_filtration [Finite k] (hF : IsFunctionField k F)
    {Γ : Set P.Completion} {π : P.Completion}
    (hπ : 0 < P.completionPlace.ord π) (hΓ : IsCompleteResidueSystem P Γ π) :
    ∃ γ₀ ∈ Γ, γ₀ ∉ P.completionPlace.filtration (P.completionPlace.ord π) := by
  have h2 : 1 < Γ.ncard := by have := hΓ.two_le_ncard hF hπ; omega
  obtain ⟨a, b, ha, hb, hab⟩ := (Set.one_lt_ncard_iff (hΓ.finite hF hπ)).mp h2
  by_cases ha_filt : a ∈ P.completionPlace.filtration (P.completionPlace.ord π)
  · refine ⟨b, hb, fun hb_filt ↦ hab ?_⟩
    obtain ⟨ua, hua, hda⟩ := (exists_mem_integers_mul_eq_iff_mem_filtration hπ).mpr
      (show 0 - a ∈ _ by rw [zero_sub]; exact (P.completionPlace.filtration _).neg_mem ha_filt)
    obtain ⟨ub, hub, hdb⟩ := (exists_mem_integers_mul_eq_iff_mem_filtration hπ).mpr
      (show 0 - b ∈ _ by rw [zero_sub]; exact (P.completionPlace.filtration _).neg_mem hb_filt)
    exact (hΓ.2 0 (zero_mem _)).unique ⟨ha, ua, hua, hda⟩ ⟨hb, ub, hub, hdb⟩
  · exact ⟨a, ha, ha_filt⟩

private lemma expansion_zero_start_of_head_not_mem {Γ : Set P.Completion} {π : P.Completion}
    (hπ : 0 < P.completionPlace.ord π) (hΓ : IsCompleteResidueSystem P Γ π)
    {γ₀ : P.Completion} (hγ₀_nfilt : γ₀ ∉ P.completionPlace.filtration (P.completionPlace.ord π))
    {a : ℕ → P.Completion} (ha : ∀ n, a n ∈ Γ) (ha0 : a 0 = γ₀) :
    ∃ u : P.Completion, u ≠ 0 ∧ IsExpansionFrom P Γ π 0 u a ∧ a = expansionSeq P Γ π u := by
  obtain ⟨u, -, hu⟩ := exists_isExpansionFrom_of_forall_mem hπ hΓ.subset_integers 0 ha
  have hu_ne : u ≠ 0 := by
    rintro rfl; have h1 := hu.sub_sum_mem hπ hΓ.subset_integers 1
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, add_zero, zpow_zero,
      mul_one, zero_sub, ha0, Nat.cast_one] at h1
    rw [zero_add, one_mul] at h1
    exact hγ₀_nfilt (by
      simpa using (P.completionPlace.filtration (P.completionPlace.ord π)).neg_mem h1)
  exact ⟨u, hu_ne, hu, ((expansionStart_and_expansionSeq_unique hπ hΓ hu_ne).mp
    ⟨hu, ha0 ▸ hγ₀_nfilt⟩).2⟩

private lemma one_sub_mul_geom_sum {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    (1 - x) * ∑ i ∈ Finset.range n, x ^ i = 1 - x ^ n := by
  induction n with | zero => simp | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

private lemma subfield_pi_and_mem_of_eventuallyPeriodic [Finite k] (hF : IsFunctionField k F)
    {Γ : Set P.Completion} {π : P.Completion}
    (hπ : 0 < P.completionPlace.ord π) (hΓ : IsCompleteResidueSystem P Γ π)
    (K : Subfield P.Completion)
    (hK : ∀ x : P.Completion, Function.IsEventuallyPeriodicSeq (expansionSeq P Γ π x) → x ∈ K) :
    π ∈ K ∧ ∀ γ ∈ Γ, γ ∈ K := by
  obtain ⟨γ₀, hγ₀_mem, hγ₀_nfilt⟩ := exists_mem_not_mem_filtration hF hπ hΓ
  have hπ0 : π ≠ 0 := fun h ↦ by simp [h] at hπ
  let a₀ : ℕ → P.Completion := fun _ ↦ γ₀
  obtain ⟨u₀, -, hu₀_exp, ha₀_seq⟩ :=
    expansion_zero_start_of_head_not_mem hπ hΓ hγ₀_nfilt (fun _ ↦ hγ₀_mem) rfl
  have hu₀_K : u₀ ∈ K := hK u₀ (ha₀_seq ▸ (Function.isPeriodicSeq_const γ₀).isEventuallyPeriodicSeq)
  have hu₀_eq : (1 - π) * u₀ = γ₀ := by
    refine sub_eq_zero.mp (eq_zero_of_forall_mem_filtration hπ fun N ↦ ?_)
    have hN := hu₀_exp.sub_sum_mem hπ hΓ.subset_integers N; rw [zero_add] at hN
    have h1π : (1 - π) ∈ P.completionPlace.filtration 0 :=
      P.completionPlace.mem_filtration_zero_iff.mpr (sub_mem (one_mem _)
        (P.completionPlace.mem_filtration_zero_iff.mp (P.completionPlace.filtration_antitone
          (by omega) (P.completionPlace.mem_filtration_ord π))))
    have hmul := P.completionPlace.mul_mem_filtration h1π hN; rw [zero_add] at hmul
    have hgeom : (1 - π) * ∑ n ∈ Finset.range N, a₀ n * π ^ (0 + (n : ℤ)) = γ₀ - γ₀ * π ^ N := by
      have hse : ∑ n ∈ Finset.range N, a₀ n * π ^ (0 + (n : ℤ)) =
          γ₀ * ∑ n ∈ Finset.range N, π ^ n := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
        dsimp [a₀]; rw [zero_add, zpow_natCast]
      rw [hse, mul_left_comm, one_sub_mul_geom_sum]; ring
    convert (P.completionPlace.filtration ((N : ℤ) * P.completionPlace.ord π)).sub_mem hmul
      (term_mem_filtration (hΓ.subset_integers hγ₀_mem) N) using 1
    rw [mul_sub, hgeom, zpow_natCast]; ring
  have hstep_K : ∀ (j : ℕ) (hj : 0 < j) {γ : P.Completion} (_ : γ ∈ Γ),
      ∃ u : P.Completion, u ∈ K ∧ u - u₀ = (γ - γ₀) * π ^ j := by
    intro j hj γ hγ; let a : ℕ → P.Completion := fun n ↦ if n = j then γ else γ₀
    have ha_mem : ∀ n, a n ∈ Γ := fun n ↦ by dsimp [a]; split_ifs <;> assumption
    obtain ⟨u, -, hu_exp, ha_seq⟩ := expansion_zero_start_of_head_not_mem hπ hΓ hγ₀_nfilt ha_mem
      (by dsimp [a]; rw [ite_eq_right hj.ne])
    have hu_K : u ∈ K := hK u <| by
      rw [← ha_seq, Function.isEventuallyPeriodicSeq_iff]
      exact ⟨j + 1, 1, one_pos, fun n hn ↦ by
        dsimp [a]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]⟩
    refine ⟨u, hu_K, sub_eq_zero.mp (eq_zero_of_forall_mem_filtration hπ fun N ↦ ?_)⟩
    refine P.completionPlace.filtration_antitone
      (mul_le_mul_of_nonneg_right (show (N : ℤ) ≤ max N (j + 1) by omega) hπ.le) ?_
    have hN₁ := hu_exp.sub_sum_mem hπ hΓ.subset_integers (max N (j + 1))
    have hN₀ := hu₀_exp.sub_sum_mem hπ hΓ.subset_integers (max N (j + 1))
    rw [zero_add] at hN₁ hN₀
    have hpref : ∑ n ∈ Finset.range (max N (j + 1)), a n * π ^ (0 + (n : ℤ)) -
        ∑ n ∈ Finset.range (max N (j + 1)), a₀ n * π ^ (0 + (n : ℤ)) = (γ - γ₀) * π ^ j := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
      · dsimp [a, a₀]; rw [ite_eq_left rfl, zero_add, zpow_natCast, sub_mul]
      · intro b _ hbj; simp [a, a₀, hbj]
      · intro hjmem; exact (hjmem (Finset.mem_range.mpr (by omega))).elim
    convert (P.completionPlace.filtration _).sub_mem hN₁ hN₀ using 1; rw [← hpref]; ring
  have h2 : 1 < Γ.ncard := by have := hΓ.two_le_ncard hF hπ; omega
  obtain ⟨γ₁, hγ₁_mem, hγ₁_ne⟩ : ∃ γ₁ ∈ Γ, γ₁ ≠ γ₀ := by
    obtain ⟨a, b, ha, hb, hab⟩ := (Set.one_lt_ncard_iff (hΓ.finite hF hπ)).mp h2
    by_cases ha0 : a = γ₀
    · exact ⟨b, hb, fun hb0 ↦ hab (ha0.trans hb0.symm)⟩
    · exact ⟨a, ha, ha0⟩
  obtain ⟨u₁, hu₁_K, hd₁⟩ := hstep_K 1 one_pos hγ₁_mem
  obtain ⟨u₂, hu₂_K, hd₂⟩ := hstep_K 2 two_pos hγ₁_mem
  have hπ_K : π ∈ K := by
    rw [show π = (u₂ - u₀) / (u₁ - u₀) by
      rw [hd₂, hd₁, pow_one, eq_div_iff (mul_ne_zero (sub_ne_zero.mpr hγ₁_ne) hπ0)]; ring]
    exact K.div_mem (K.sub_mem hu₂_K hu₀_K) (K.sub_mem hu₁_K hu₀_K)
  have hγ₀_K : γ₀ ∈ K := hu₀_eq ▸ K.mul_mem (K.sub_mem K.one_mem hπ_K) hu₀_K
  refine ⟨hπ_K, fun γ hγ ↦ ?_⟩
  obtain ⟨u₁', hu₁'_K, hd₁'⟩ := hstep_K 1 one_pos hγ
  rw [show γ = γ₀ + (u₁' - u₀) / π by
    rw [hd₁', pow_one, mul_div_cancel_right₀ _ hπ0, add_sub_cancel]]
  exact K.add_mem hγ₀_K (K.div_mem (K.sub_mem hu₁'_K hu₀_K) hπ_K)

private lemma shift_one_isExpansionFrom {Γ : Set P.Completion} {π : P.Completion}
    (hπ : 0 < P.completionPlace.ord π) (hΓ : IsCompleteResidueSystem P Γ π)
    {γ₀ : P.Completion} (hγ₀_mem : γ₀ ∈ Γ)
    (hγ₀_nfilt : γ₀ ∉ P.completionPlace.filtration (P.completionPlace.ord π))
    {x : P.Completion} {m : ℤ} {a : ℕ → P.Completion} (ha : IsExpansionFrom P Γ π m x a) :
    TauCeti.shiftRightPad 1 γ₀ a = expansionSeq P Γ π (γ₀ + π ^ (1 - m) * x) := by
  have hπ0 : π ≠ 0 := fun h ↦ by simp [h] at hπ
  let b : ℕ → P.Completion := TauCeti.shiftRightPad 1 γ₀ a
  have hb_mem : ∀ n, b n ∈ Γ := fun n ↦ by
    cases n <;> simpa [b, TauCeti.shiftRightPad_def] using (by first | exact hγ₀_mem | exact ha.1 _)
  have hy_exp : IsExpansionFrom P Γ π 0 (γ₀ + π ^ (1 - m) * x) b := by
    rw [isExpansionFrom_iff_forall_sub_mem_filtration hπ hΓ.subset_integers]
    refine ⟨hb_mem, fun N ↦ ?_⟩
    have hπ1m := P.completionPlace.mem_filtration_ord (π ^ (1 - m))
    rw [P.completionPlace.ord_zpow] at hπ1m
    cases N with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, sub_zero, Nat.cast_zero, add_zero, zero_mul]
      have hx0 := ha.sub_sum_mem hπ hΓ.subset_integers 0
      simp only [Finset.range_zero, Finset.sum_empty, sub_zero, Nat.cast_zero, add_zero] at hx0
      have hprod := P.completionPlace.mul_mem_filtration hπ1m hx0
      rw [show (1 - m) * P.completionPlace.ord π + m * P.completionPlace.ord π =
        P.completionPlace.ord π by ring] at hprod
      exact (P.completionPlace.filtration 0).add_mem
        (P.completionPlace.mem_filtration_zero_iff.mpr (hΓ.subset_integers hγ₀_mem))
        (P.completionPlace.filtration_antitone (by omega) hprod)
    | succ N =>
      have hsum : ∑ n ∈ Finset.range (N + 1), b n * π ^ (0 + (n : ℤ)) =
          γ₀ + π ^ (1 - m) * ∑ n ∈ Finset.range N, a n * π ^ (m + (n : ℤ)) := by
        rw [Finset.sum_range_succ', show b 0 * π ^ (0 + ((0 : ℕ) : ℤ)) = γ₀ by
          simp [b, TauCeti.shiftRightPad_def], add_comm _ γ₀, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
        have hbn : b (n + 1) = a n := by simp [b]
        rw [hbn, zero_add, Nat.cast_add, Nat.cast_one, mul_left_comm, ← zpow_add₀ hπ0]
        congr 2; ring
      rw [hsum, show γ₀ + π ^ (1 - m) * x -
        (γ₀ + π ^ (1 - m) * ∑ n ∈ Finset.range N, a n * π ^ (m + (n : ℤ))) =
        π ^ (1 - m) * (x - ∑ n ∈ Finset.range N, a n * π ^ (m + (n : ℤ))) by ring]
      have hprod :=
        P.completionPlace.mul_mem_filtration hπ1m (ha.sub_sum_mem hπ hΓ.subset_integers N)
      rwa [show (1 - m) * P.completionPlace.ord π + (m + (N : ℤ)) * P.completionPlace.ord π =
        (0 + ((N + 1 : ℕ) : ℤ)) * P.completionPlace.ord π by push_cast; ring] at hprod
  have hy_ne : γ₀ + π ^ (1 - m) * x ≠ 0 := by
    rintro hy0; have h1 := hy_exp.sub_sum_mem hπ hΓ.subset_integers 1
    simp only [hy0, Finset.range_one, Finset.sum_singleton, Nat.cast_zero, add_zero, zpow_zero,
      mul_one, zero_sub, Nat.cast_one] at h1
    rw [zero_add, one_mul, show b 0 = γ₀ by simp [b, TauCeti.shiftRightPad_def]] at h1
    exact hγ₀_nfilt (by
      simpa using (P.completionPlace.filtration (P.completionPlace.ord π)).neg_mem h1)
  have hb0_nfilt : b 0 ∉ P.completionPlace.filtration (P.completionPlace.ord π) := by
    simpa [b, TauCeti.shiftRightPad_def] using hγ₀_nfilt
  exact ((expansionStart_and_expansionSeq_unique hπ hΓ hy_ne).mp ⟨hy_exp, hb0_nfilt⟩).2

private lemma isEventuallyPeriodicSeq_shiftRightPad_one_iff {α : Type*} (x₀ : α) (a : ℕ → α) :
    Function.IsEventuallyPeriodicSeq (TauCeti.shiftRightPad 1 x₀ a) ↔
      Function.IsEventuallyPeriodicSeq a := by
  simp only [Function.isEventuallyPeriodicSeq_iff]
  refine ⟨fun ⟨N, L, hL, h⟩ ↦ ⟨N, L, hL, fun n hn ↦ ?_⟩,
    fun ⟨N, L, hL, h⟩ ↦ ⟨N + 1, L, hL, fun n hn ↦ ?_⟩⟩
  · simpa [show n + 1 + L = n + L + 1 by omega] using h (n + 1) (by omega)
  · rw [TauCeti.shiftRightPad_of_le (by omega), TauCeti.shiftRightPad_of_le (by omega),
      show n + L - 1 = (n - 1) + L by omega]; exact h (n - 1) (by omega)

private lemma mem_subfield_affine_iff (K : Subfield P.Completion) {a b x : P.Completion}
    (ha : a ∈ K) (hb : b ∈ K) (hb0 : b ≠ 0) : x ∈ K ↔ a + b * x ∈ K := by
  refine ⟨fun hx ↦ K.add_mem ha (K.mul_mem hb hx), fun hy ↦ ?_⟩
  rw [show x = ((a + b * x) - a) / b by rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hb0]]
  exact K.div_mem (K.sub_mem hy ha) hb

/-- If `(Γ, π)` has Property A over a global function field, then `π` and every element of `Γ` are
rational. -/
theorem isRational_pi_and_mem_of_hasPropertyA [Finite k] (hF : IsFunctionField k F)
    {Γ : Set P.Completion} {π : P.Completion}
    (hπ : 0 < P.completionPlace.ord π) (hΓ : IsCompleteResidueSystem P Γ π)
    (hA : HasPropertyA P Γ π) : IsRational P π ∧ ∀ γ ∈ Γ, IsRational P γ :=
  subfield_pi_and_mem_of_eventuallyPeriodic hF hπ hΓ P.completionEmbedding.fieldRange.toSubfield
    fun x hx ↦ (hA x).mpr hx

/-- `(Γ, π)` has Property A if and only if every `(Γ, π)`-expansion starting at any `m : ℤ` is
eventually periodic precisely when its limit is rational. -/
theorem hasPropertyA_iff_forall_isExpansionFrom [Finite k] (hF : IsFunctionField k F)
    {Γ : Set P.Completion} {π : P.Completion}
    (hπ : 0 < P.completionPlace.ord π) (hΓ : IsCompleteResidueSystem P Γ π) :
    HasPropertyA P Γ π ↔
      ∀ (x : P.Completion) (m : ℤ) (a : ℕ → P.Completion),
        IsExpansionFrom P Γ π m x a → (IsRational P x ↔ Function.IsEventuallyPeriodicSeq a) := by
  refine ⟨fun hA x m a ha ↦ ?_, fun h x ↦
    h x (expansionStart P π x) (expansionSeq P Γ π x) (isExpansionFrom_expansionSeq hπ hΓ x)⟩
  obtain ⟨hπ_rat, hΓ_rat⟩ := isRational_pi_and_mem_of_hasPropertyA hF hπ hΓ hA
  obtain ⟨γ₀, hγ₀_mem, hγ₀_nfilt⟩ := exists_mem_not_mem_filtration hF hπ hΓ
  have hπ0 : π ≠ 0 := fun h ↦ by simp [h] at hπ
  have hseq := shift_one_isExpansionFrom hπ hΓ hγ₀_mem hγ₀_nfilt ha
  have haff := mem_subfield_affine_iff P.completionEmbedding.fieldRange.toSubfield
    (hΓ_rat γ₀ hγ₀_mem) (hπ_rat.zpow (1 - m)) (zpow_ne_zero (1 - m) hπ0) (x := x)
  change IsRational P x ↔ IsRational P (γ₀ + π ^ (1 - m) * x) at haff
  rw [haff, hA (γ₀ + π ^ (1 - m) * x), ← hseq, isEventuallyPeriodicSeq_shiftRightPad_one_iff]

/-- If `(Γ, π)` has Property B over a global function field, then `π` and every element of `Γ` are
algebraic over `F`. -/
theorem isAlgebraicOver_pi_and_mem_of_hasPropertyB [Finite k] (hF : IsFunctionField k F)
    {p : ℕ} [NeZero p] {Γ : Set P.Completion} {π : P.Completion}
    (hπ : 0 < P.completionPlace.ord π) (hΓ : IsCompleteResidueSystem P Γ π)
    (hB : HasPropertyB P p Γ π) : IsAlgebraicOver P π ∧ ∀ γ ∈ Γ, IsAlgebraicOver P γ :=
  (subfield_pi_and_mem_of_eventuallyPeriodic hF hπ hΓ (algCls P)
    fun x hx ↦ mem_algCls.mpr ((hB x).mpr hx.isAutomatic)).imp
    (fun h ↦ mem_algCls.mp h) (fun h γ hγ ↦ mem_algCls.mp (h γ hγ))

/-- `(Γ, π)` has Property B if and only if every `(Γ, π)`-expansion starting at any `m : ℤ` is
`p`-automatic precisely when its limit is algebraic over `F`. -/
theorem hasPropertyB_iff_forall_isExpansionFrom [Finite k] (hF : IsFunctionField k F)
    {p : ℕ} [NeZero p] {Γ : Set P.Completion} {π : P.Completion}
    (hπ : 0 < P.completionPlace.ord π) (hΓ : IsCompleteResidueSystem P Γ π) :
    HasPropertyB P p Γ π ↔
      ∀ (x : P.Completion) (m : ℤ) (a : ℕ → P.Completion),
        IsExpansionFrom P Γ π m x a → (IsAlgebraicOver P x ↔ TauCeti.IsAutomatic p a) := by
  refine ⟨fun hB x m a ha ↦ ?_, fun h x ↦
    h x (expansionStart P π x) (expansionSeq P Γ π x) (isExpansionFrom_expansionSeq hπ hΓ x)⟩
  obtain ⟨hπ_alg, hΓ_alg⟩ := isAlgebraicOver_pi_and_mem_of_hasPropertyB hF hπ hΓ hB
  obtain ⟨γ₀, hγ₀_mem, hγ₀_nfilt⟩ := exists_mem_not_mem_filtration hF hπ hΓ
  have hπ0 : π ≠ 0 := fun h ↦ by simp [h] at hπ
  have hseq := shift_one_isExpansionFrom hπ hΓ hγ₀_mem hγ₀_nfilt ha
  have haff := mem_subfield_affine_iff (algCls P)
    (mem_algCls.mpr (hΓ_alg γ₀ hγ₀_mem)) (mem_algCls.mpr (hπ_alg.zpow (1 - m)))
    (zpow_ne_zero (1 - m) hπ0) (x := x)
  rw [mem_algCls, mem_algCls] at haff
  rw [haff, hB (γ₀ + π ^ (1 - m) * x), ← hseq, TauCeti.isAutomatic_shiftRightPad_iff]
end PropertyAB

end Place

end Papers.arxiv_2404_09175
