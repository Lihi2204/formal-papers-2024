module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. G. Karthick Babu, Ranjan Bera, B. Sury,
   "Linear Congruences in several variables with congruence restrictions", arXiv:2403.01914,
   https://arxiv.org/abs/2403.01914, DOI: https://doi.org/10.1007/s00605-026-02221-2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_01914.IntPrelims
public import PaperLib.NumberTheory.DirichletCharacter.RamanujanSum
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.GroupTheory.Index
import TauCeti.Analysis.Fourier.ZMod

/-!
# Integer Linear Congruences with Congruence Restrictions

This module formalizes the integer-side results of Babu, Bera, and Sury on systems of linear
congruences with pairwise coprime moduli and greatest common divisor restrictions, under standard
Lean axioms:

1. The `r`-even gcd indicator `gcdIndicator` (`\varrho_{r,t}`) and its discrete Fourier transform
   `dftMod_gcdIndicator` in terms of Ramanujan sums.
2. The restricted unit-coefficient sum count `restrictedSumSolCount` and its Ramanujan-sum and
   divisor-sum expansions (`restrictedSumSolCount_eq_ramanujan`,
   `restrictedSumSolCount_eq_divisor_sum`).
3. Single restricted linear congruences `singleCongResCount` (`singleCongResCount_pos_iff`,
   `singleCongResCount_eq`, `singleCongResCount_eq_prod_primes`).
4. The twisted orbicyclic function `twistedOrbicyclic`, `twistedOrbicyclicSum`, and its
   multivariate Möbius inversion identity (`sum_divisors_twistedOrbicyclic`).
5. Pairwise-coprime CRT (`exists_crt_of_pairwise_coprime`), the solvability criterion for systems
   of linear congruences (`exists_int_linearCongSys_iff`), the exact solution count
   (`linearCongSys_nonempty_iff`, `card_linearCongSysFinset`), and the exact solution count with
   gcd restrictions (`card_restrictedLinearCongSysFinset`).
-/

public section

namespace Papers.arxiv_2403_01914

open scoped ArithmeticFunction.Moebius BigOperators
open Function

private lemma pos_of_neZero_prod {k : ℕ} {m : Fin k → ℕ} [NeZero (∏ i, m i)] (i : Fin k) :
    0 < m i :=
  Nat.pos_of_ne_zero fun h ↦
    NeZero.ne (∏ j, m j) (Finset.prod_eq_zero (Finset.mem_univ i) h)

private lemma sum_Icc_eq_sum_zmod (r : ℕ) [NeZero r] (g : ZMod r → ℂ) :
    ∑ j ∈ Finset.Icc 1 r, g (j : ZMod r) = ∑ x : ZMod r, g x := by
  have hp : IsPeriodicMod r (fun k : ℤ ↦ g (k : ZMod r)) :=
    (isPeriodicMod_iff r _).mpr fun a ↦ by simp
  have h := (dftMod_eq_sum_Icc r hp 0).symm.trans (dftMod_apply r (fun k ↦ g (k : ZMod r)) 0)
  simpa using h

private lemma div_mem_divisors_of_mem {m d : ℕ} (hd : d ∈ m.divisors) :
    m / d ∈ m.divisors := by
  rw [Nat.mem_divisors] at hd ⊢
  exact ⟨Nat.div_dvd_of_dvd hd.1, hd.2⟩

private lemma prod_div_prod {ι : Type*} (s : Finset ι) (a b : ι → ℕ)
    (h : ∀ i ∈ s, b i ∣ a i) :
    (∏ i ∈ s, a i) / (∏ i ∈ s, b i) = ∏ i ∈ s, (a i / b i) := by
  by_cases hb : ∀ i ∈ s, b i ≠ 0
  · have hpos : 0 < ∏ i ∈ s, b i := Finset.prod_pos fun i hi ↦ Nat.pos_of_ne_zero (hb i hi)
    apply Nat.eq_of_mul_eq_mul_right hpos
    rw [Nat.div_mul_cancel (Finset.prod_dvd_prod_of_dvd b a h), ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i hi ↦ (Nat.div_mul_cancel (h i hi)).symm
  · push Not at hb
    rcases hb with ⟨i₀, hi₀, hb₀⟩
    have ha₀ : a i₀ = 0 := zero_dvd_iff.mp (hb₀ ▸ h i₀ hi₀)
    rw [Finset.prod_eq_zero hi₀ hb₀, Nat.div_zero,
      Finset.prod_eq_zero hi₀ (by simp [ha₀, hb₀])]

private lemma int_gcd_mul_right_of_coprime {a : ℤ} {u m : ℕ} (hcop : u.Coprime m) :
    Int.gcd (a * (u : ℤ)) m = Int.gcd a m := by
  change Nat.gcd (a * (u : ℤ)).natAbs m = Nat.gcd a.natAbs m
  rw [Int.natAbs_mul, Int.natAbs_natCast]
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd
      ((hcop.symm.coprime_dvd_left (Nat.gcd_dvd_right _ _)).dvd_of_dvd_mul_right
        (Nat.gcd_dvd_left _ _))
      (Nat.gcd_dvd_right _ _)
  · exact Nat.dvd_gcd (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) u) (Nat.gcd_dvd_right _ _)

private lemma int_gcd_eq_of_modEq {a b : ℤ} {m : ℕ} (h : a ≡ b [ZMOD m]) :
    Int.gcd a m = Int.gcd b m := by
  rw [← Int.gcd_emod a m, ← Int.gcd_emod b m, h]

private lemma zmod_mul_eq_iff_cast_eq {d m' : ℕ} (hd : 0 < d)
    {a b : ℤ} (ha : (d : ℤ) ∣ a) (hb : (d : ℤ) ∣ b) (hg : Int.gcd (a / d) m' = 1) :
    let u₀ : (ZMod m')ˣ := ZMod.unitOfIsCoprime (a / d)
      (Int.isCoprime_iff_gcd_eq_one.mpr (Int.gcd_comm (a / d) m' ▸ hg))
    ∀ y : ℕ, (a : ZMod (d * m')) * (y : ZMod (d * m')) = (b : ZMod (d * m')) ↔
      (y : ZMod m') = (u₀⁻¹ : (ZMod m')ˣ) * ((b / d : ℤ) : ZMod m') := by
  intro u₀ y
  have hu_coe : (u₀ : ZMod m') = ((a / d : ℤ) : ZMod m') := ZMod.coe_unitOfIsCoprime _ _
  have hl : (a : ZMod (d * m')) * (y : ZMod (d * m')) = (b : ZMod (d * m')) ↔
      ((d * m' : ℕ) : ℤ) ∣ b - a * (y : ℤ) := by
    rw [← Int.modEq_iff_dvd, ← ZMod.intCast_eq_intCast_iff]
    push_cast; simp [eq_comm]
  have hdiv : ((d * m' : ℕ) : ℤ) ∣ b - a * (y : ℤ) ↔
      (m' : ℤ) ∣ b / d - (a / d) * (y : ℤ) := by
    have hsub : b - a * (y : ℤ) = (d : ℤ) * (b / d - (a / d) * (y : ℤ)) := by
      conv_lhs => rw [← Int.mul_ediv_cancel' ha, ← Int.mul_ediv_cancel' hb]
      ring
    rw [hsub, Nat.cast_mul]
    exact Int.mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr hd.ne')
  have hr : (m' : ℤ) ∣ b / d - (a / d) * (y : ℤ) ↔
      ((a / d : ℤ) : ZMod m') * (y : ZMod m') = ((b / d : ℤ) : ZMod m') := by
    rw [← Int.modEq_iff_dvd, ← ZMod.intCast_eq_intCast_iff]
    push_cast; simp [eq_comm]
  have hu : ((a / d : ℤ) : ZMod m') * (y : ZMod m') = ((b / d : ℤ) : ZMod m') ↔
      (y : ZMod m') = (u₀⁻¹ : (ZMod m')ˣ) * ((b / d : ℤ) : ZMod m') := by
    constructor
    · intro h
      calc (y : ZMod m') = ((u₀⁻¹ * u₀ : (ZMod m')ˣ) : ZMod m') * (y : ZMod m') := by
            rw [inv_mul_cancel, Units.val_one, one_mul]
        _ = ((u₀⁻¹ : (ZMod m')ˣ) : ZMod m') * (((a / d : ℤ) : ZMod m') * (y : ZMod m')) := by
            rw [Units.val_mul, mul_assoc, hu_coe]
        _ = (u₀⁻¹ : (ZMod m')ˣ) * ((b / d : ℤ) : ZMod m') := by rw [h]
    · intro h
      rw [h, ← hu_coe, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  exact hl.trans (hdiv.trans (hr.trans hu))

/-! ### The GCD Indicator and Restricted Sum Solutions -/

/-- Indicator function `\varrho_{r, t}(k)` equal to `1` when `gcd(k, r) = t` and `0` otherwise. -/
def gcdIndicator (r t : ℕ) (k : ℤ) : ℂ :=
  if Int.gcd k r = t then 1 else 0

/-- Unfolded functional form of `gcdIndicator`. -/
theorem gcdIndicator_def (r t : ℕ) :
    gcdIndicator r t = fun k ↦ if Int.gcd k r = t then 1 else 0 := by
  rfl

/-- Pointwise evaluation of `gcdIndicator`. -/
@[simp]
theorem gcdIndicator_apply (r t : ℕ) (k : ℤ) :
    gcdIndicator r t k = if Int.gcd k r = t then 1 else 0 := by
  rfl

/-- `gcdIndicator r t` is `r`-even. -/
theorem isEvenMod_gcdIndicator (r t : ℕ) : IsEvenMod r (gcdIndicator r t) := by
  rw [isEvenMod_iff]
  intro a
  simp only [gcdIndicator_apply]
  have hgcd : Int.gcd (Int.gcd a r : ℤ) r = Int.gcd a r := by
    rw [Int.gcd_natCast_natCast, Nat.gcd_eq_left (Int.ofNat_dvd.mp (Int.gcd_dvd_right a r))]
  rw [hgcd]

/-- `gcdIndicator r t` is `r`-periodic. -/
theorem isPeriodicMod_gcdIndicator (r t : ℕ) : IsPeriodicMod r (gcdIndicator r t) :=
  (isEvenMod_gcdIndicator r t).isPeriodicMod

/-- Discrete Fourier transform of `gcdIndicator r t` equals the Ramanujan sum `c_{r/t}(k)`. -/
theorem dftMod_gcdIndicator (r : ℕ) [NeZero r] {t : ℕ} (ht : t ∣ r) (k : ℤ) :
    dftMod r (gcdIndicator r t) k = (ZMod.intRamanujanSum (r / t) k : ℂ) := by
  rw [dftMod_of_isEvenMod r (isEvenMod_gcdIndicator r t) k]
  have htmem : t ∈ r.divisors := Nat.mem_divisors.mpr ⟨ht, NeZero.ne r⟩
  rw [Finset.sum_eq_single t]
  · simp [Nat.gcd_eq_left ht]
  · intro d hd hdt
    have hdvd : d ∣ r := (Nat.mem_divisors.mp hd).1
    have hne : Nat.gcd d r ≠ t := by rwa [Nat.gcd_eq_left hdvd]
    simp [hne]
  · intro h; exact absurd htmem h

/-- Discrete Fourier transform of `gcdIndicator r t` in terms of `ZMod.ramanujanSum`. -/
theorem dftMod_gcdIndicator_ramanujanSum (r : ℕ) [NeZero r] {t : ℕ} (ht : t ∣ r)
    [NeZero (r / t)] (k : ℤ) :
    dftMod r (gcdIndicator r t) k = ZMod.ramanujanSum (r / t) (k : ZMod (r / t)) := by
  rw [dftMod_gcdIndicator r ht k, ZMod.ramanujanSum_intCast_eq_intRamanujanSum]

/-- Solution finset for `x₁ + ... + xₙ ≡ b (mod m)` with `(xᵢ, m) = tᵢ`. -/
def restrictedSumSolFinset (m : ℕ) [NeZero m] (b : ℤ) {n : ℕ} (t : Fin n → ℕ) :
    Finset (Fin n → ZMod m) :=
  Finset.univ.filter fun x ↦ (∑ i, x i) = (b : ZMod m) ∧ ∀ i, Nat.gcd (x i).val m = t i

/-- Unfolded definition of `restrictedSumSolFinset`. -/
theorem restrictedSumSolFinset_def (m : ℕ) [NeZero m] (b : ℤ) {n : ℕ} (t : Fin n → ℕ) :
    restrictedSumSolFinset m b t =
      Finset.univ.filter fun x ↦ (∑ i, x i) = (b : ZMod m) ∧ ∀ i, Nat.gcd (x i).val m = t i := by
  rfl

/-- Membership characterization for `restrictedSumSolFinset`. -/
@[simp]
theorem mem_restrictedSumSolFinset {m : ℕ} [NeZero m] {b : ℤ} {n : ℕ} {t : Fin n → ℕ}
    {x : Fin n → ZMod m} :
    x ∈ restrictedSumSolFinset m b t ↔
      (∑ i, x i) = (b : ZMod m) ∧ ∀ i, Nat.gcd (x i).val m = t i := by
  simp [restrictedSumSolFinset]

/-- Number of solutions `N_m(b; t₁, ..., tₙ)` to `x₁ + ... + xₙ ≡ b (mod m)` with
`(xᵢ, m) = tᵢ`. -/
def restrictedSumSolCount (m : ℕ) [NeZero m] (b : ℤ) {n : ℕ} (t : Fin n → ℕ) : ℕ :=
  (restrictedSumSolFinset m b t).card

/-- Unfolded definition of `restrictedSumSolCount`. -/
theorem restrictedSumSolCount_def (m : ℕ) [NeZero m] (b : ℤ) {n : ℕ} (t : Fin n → ℕ) :
    restrictedSumSolCount m b t =
      ((Finset.univ : Finset (Fin n → ZMod m)).filter fun x ↦
        (∑ i, x i) = (b : ZMod m) ∧ ∀ i, Nat.gcd (x i).val m = t i).card := by
  rfl

/-- `restrictedSumSolCount` as the cardinality of `restrictedSumSolFinset`. -/
theorem restrictedSumSolCount_eq_card (m : ℕ) [NeZero m] (b : ℤ) {n : ℕ} (t : Fin n → ℕ) :
    restrictedSumSolCount m b t = (restrictedSumSolFinset m b t).card := by
  rfl

/-- Expresses `(restrictedSumSolCount m b t : ℂ)` as an `n`-fold Cauchy convolution of
`gcdIndicator` functions. -/
theorem restrictedSumSolCount_eq_finCauchyConvMod (m : ℕ) [NeZero m] (b : ℤ) {n : ℕ}
    (t : Fin n → ℕ) :
    (restrictedSumSolCount m b t : ℂ) = finCauchyConvMod m (fun i ↦ gcdIndicator m (t i)) b := by
  classical
  rw [restrictedSumSolCount_eq_card, restrictedSumSolFinset_def, finCauchyConvMod_apply,
    Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hprod : (∏ i, gcdIndicator m (t i) ((x i).val : ℤ)) =
      if ∀ i, Nat.gcd (x i).val m = t i then 1 else 0 := by
    simp only [gcdIndicator_apply, Int.gcd_natCast_natCast]
    by_cases h : ∀ i, Nat.gcd (x i).val m = t i
    · simp [h]
    · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' h)]
      push Not at h
      rcases h with ⟨i₀, hi₀⟩
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  by_cases hsum : (∑ i, x i) = (b : ZMod m)
  · simp only [hsum, true_and, ↓reduceIte, hprod]
  · simp only [hsum, false_and, ↓reduceIte]

/-- Ramanujan-sum formula for `restrictedSumSolCount m b t`. -/
theorem restrictedSumSolCount_eq_ramanujan (m : ℕ) [NeZero m] (b : ℤ) {n : ℕ} {t : Fin n → ℕ}
    (ht : ∀ i, t i ∣ m) :
    (restrictedSumSolCount m b t : ℂ) =
      (m : ℂ)⁻¹ * ∑ j ∈ Finset.Icc 1 m,
        (∏ i, (ZMod.intRamanujanSum (m / t i) (j : ℤ) : ℂ)) *
          ZMod.stdAddChar ((b : ZMod m) * (j : ZMod m)) := by
  rw [restrictedSumSolCount_eq_finCauchyConvMod,
    fourier_inversion_mod m (finCauchyConvMod_isPeriodicMod m _) b]
  congr 1
  rw [← sum_Icc_eq_sum_zmod m]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [dftMod_finCauchyConvMod]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [dftMod_gcdIndicator m (ht i)]
  congr 1
  have hdiv : m / t i ∣ m := Nat.div_dvd_of_dvd (ht i)
  have hmod : (((j : ZMod m).val : ℤ) : ZMod (m / t i)) = ((j : ℤ) : ZMod (m / t i)) := by
    have hm_mod : ((j : ZMod m).val : ℤ) ≡ (j : ℤ) [ZMOD m] :=
      (ZMod.intCast_eq_intCast_iff _ _ m).mp (by simp)
    exact (ZMod.intCast_eq_intCast_iff _ _ (m / t i)).mpr (hm_mod.of_dvd (Int.ofNat_dvd.mpr hdiv))
  have heven := (isEvenMod_intRamanujanSum (m / t i)).isPeriodicMod
  simpa using heven.of_zmod_eq hmod

/-- Divisor-sum formula for `restrictedSumSolCount m b t`. -/
theorem restrictedSumSolCount_eq_divisor_sum (m : ℕ) [NeZero m] (b : ℤ) {n : ℕ}
    {t : Fin n → ℕ} (ht : ∀ i, t i ∣ m) :
    (restrictedSumSolCount m b t : ℂ) =
      (m : ℂ)⁻¹ * ∑ d ∈ m.divisors, (ZMod.intRamanujanSum d b : ℂ) *
        ∏ i, (ZMod.intRamanujanSum (m / t i) ((m / d : ℕ) : ℤ) : ℂ) := by
  rw [restrictedSumSolCount_eq_finCauchyConvMod,
    fourier_inversion_mod m (finCauchyConvMod_isPeriodicMod m _) b]
  congr 1
  let F : ℤ → ℂ := fun k ↦ ∏ i, (ZMod.intRamanujanSum (m / t i) k : ℂ)
  have hF_even : IsEvenMod m F := by
    rw [isEvenMod_iff]
    intro a
    exact Finset.prod_congr rfl fun i _ ↦
      by rw [intRamanujanSum_dvd_gcd (Nat.div_dvd_of_dvd (ht i)) a]
  have hdft_eq :
      ∑ j : ZMod m, dftMod m (finCauchyConvMod m (fun i ↦ gcdIndicator m (t i))) (j.val : ℤ) *
        ZMod.stdAddChar ((b : ZMod m) * j) = dftMod m F (-b) := by
    rw [dftMod_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [dftMod_finCauchyConvMod]
    have hprod : ∏ i, dftMod m (gcdIndicator m (t i)) (j.val : ℤ) = F (j.val : ℤ) :=
      Finset.prod_congr rfl fun i _ ↦ dftMod_gcdIndicator m (ht i) (j.val : ℤ)
    rw [hprod]
    simp
  rw [hdft_eq, dftMod_of_isEvenMod m hF_even (-b), ← Finset.sum_coe_sort m.divisors]
  symm
  rw [← Finset.sum_coe_sort m.divisors]
  refine Finset.sum_bij (fun d _ ↦ ⟨m / d.1, div_mem_divisors_of_mem d.2⟩)
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro d₁ _ d₂ _ heq
    have h1 := Nat.mem_divisors.mp d₁.2
    have h2 := Nat.mem_divisors.mp d₂.2
    ext
    have hinv := congrArg (m / ·) (congrArg Subtype.val heq)
    rwa [Nat.div_div_self h1.1 h1.2, Nat.div_div_self h2.1 h2.2] at hinv
  · intro d _
    have hd := Nat.mem_divisors.mp d.2
    exact ⟨⟨m / d.1, div_mem_divisors_of_mem d.2⟩, Finset.mem_univ _,
      Subtype.ext (Nat.div_div_self hd.1 hd.2)⟩
  · intro d _
    have hd := Nat.mem_divisors.mp d.2
    rw [Nat.div_div_self hd.1 hd.2, ZMod.intRamanujanSum_neg_right, mul_comm]

/-! ### Single Restricted Linear Congruence -/

/-- Solution finset of `a * x ≡ b (mod m)` with `gcd(x, m) = t`. -/
def singleCongResFinset (m : ℕ) [NeZero m] (a b : ℤ) (t : ℕ) : Finset (ZMod m) :=
  Finset.univ.filter fun x ↦ (a : ZMod m) * x = (b : ZMod m) ∧ Nat.gcd x.val m = t

/-- Unfolded definition of `singleCongResFinset`. -/
theorem singleCongResFinset_def (m : ℕ) [NeZero m] (a b : ℤ) (t : ℕ) :
    singleCongResFinset m a b t =
      Finset.univ.filter fun x ↦ (a : ZMod m) * x = (b : ZMod m) ∧ Nat.gcd x.val m = t := by
  rfl

/-- Membership characterization for `singleCongResFinset`. -/
@[simp]
theorem mem_singleCongResFinset {m : ℕ} [NeZero m] {a b : ℤ} {t : ℕ} {x : ZMod m} :
    x ∈ singleCongResFinset m a b t ↔
      (a : ZMod m) * x = (b : ZMod m) ∧ Nat.gcd x.val m = t := by
  simp [singleCongResFinset]

/-- Number of solutions `x ∈ ZMod m` to `a * x ≡ b (mod m)` with `(x, m) = t`. -/
def singleCongResCount (m : ℕ) [NeZero m] (a b : ℤ) (t : ℕ) : ℕ :=
  (singleCongResFinset m a b t).card

/-- Unfolded definition of `singleCongResCount`. -/
theorem singleCongResCount_def (m : ℕ) [NeZero m] (a b : ℤ) (t : ℕ) :
    singleCongResCount m a b t =
      ((Finset.univ : Finset (ZMod m)).filter fun x ↦
        (a : ZMod m) * x = (b : ZMod m) ∧ Nat.gcd x.val m = t).card := by
  rfl

/-- `singleCongResCount` as the cardinality of `singleCongResFinset`. -/
theorem singleCongResCount_eq_card (m : ℕ) [NeZero m] (a b : ℤ) (t : ℕ) :
    singleCongResCount m a b t = (singleCongResFinset m a b t).card := by
  rfl

private lemma singleCongResCount_eq_fiber_card (m : ℕ) [NeZero m] {a b : ℤ} {t : ℕ}
    (hb : (t : ℤ) ∣ Int.gcd b m)
    (hg : Int.gcd a ((m / t : ℕ) : ℤ) = Int.gcd (b / (t : ℤ)) ((m / t : ℕ) : ℤ)) :
    singleCongResCount m a b t =
      (m / t).totient / (m / (t * Int.gcd a ((m / t : ℕ) : ℤ))).totient := by
  have hm_pos : 0 < m := NeZero.pos m
  have htb_dvd : (t : ℤ) ∣ b := dvd_trans hb (Int.gcd_dvd_left b m)
  have htm : t ∣ m := Int.natCast_dvd_natCast.mp (dvd_trans hb (Int.gcd_dvd_right b m))
  have ht_pos : 0 < t := Nat.pos_of_dvd_of_pos htm hm_pos
  set m' := m / t
  have hm'_pos : 0 < m' := Nat.div_pos (Nat.le_of_dvd hm_pos htm) ht_pos
  have : NeZero m' := ⟨hm'_pos.ne'⟩
  set b' := b / (t : ℤ)
  have hb_eq : b = (t : ℤ) * b' := (Int.mul_ediv_cancel' htb_dvd).symm
  have hm_eq : m = t * m' := (Nat.mul_div_cancel' htm).symm
  set d := Int.gcd a (m' : ℤ)
  have hdm' : d ∣ m' := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right a m')
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdm' hm'_pos
  have hda : (d : ℤ) ∣ a := Int.gcd_dvd_left a m'
  have hdb' : (d : ℤ) ∣ b' := by rw [hg]; exact Int.gcd_dvd_left b' m'
  set m'' := m' / d
  have hm''_eq_div : m'' = m / (t * d) := Nat.div_div_eq_div_mul m t d
  have hm''_dvd : m'' ∣ m' := Nat.div_dvd_of_dvd hdm'
  have hm''_pos : 0 < m'' := Nat.div_pos (Nat.le_of_dvd hm'_pos hdm') hd_pos
  have : NeZero m'' := ⟨hm''_pos.ne'⟩
  have hm'_eq : m' = d * m'' := (Nat.mul_div_cancel' hdm').symm
  have hgcd_a'' : Int.gcd (a / (d : ℤ)) (m'' : ℤ) = 1 := by
    have h1 : Int.gcd ((d : ℤ) * (a / d)) ((d : ℤ) * (m'' : ℤ)) = d * Int.gcd (a / d) m'' := by
      rw [Int.gcd_mul_left, Int.natAbs_natCast]
    rw [Int.mul_ediv_cancel' hda, ← Nat.cast_mul, ← hm'_eq] at h1
    exact Nat.eq_of_mul_eq_mul_left hd_pos (h1.symm.trans (mul_one d).symm)
  have hgcd_b'' : Int.gcd (b' / (d : ℤ)) (m'' : ℤ) = 1 := by
    have h1 : Int.gcd ((d : ℤ) * (b' / d)) ((d : ℤ) * (m'' : ℤ)) =
        d * Int.gcd (b' / d) m'' := by
      rw [Int.gcd_mul_left, Int.natAbs_natCast]
    rw [Int.mul_ediv_cancel' hdb', ← Nat.cast_mul, ← hm'_eq] at h1
    have hdb_gcd : Int.gcd b' m' = d := hg.symm
    exact Nat.eq_of_mul_eq_mul_left hd_pos (h1.symm.trans (hdb_gcd.trans (mul_one d).symm))
  let ua : (ZMod m'')ˣ := ZMod.unitOfIsCoprime (a / d)
    (Int.isCoprime_iff_gcd_eq_one.mpr (Int.gcd_comm (a / d) m'' ▸ hgcd_a''))
  let ub : (ZMod m'')ˣ := ZMod.unitOfIsCoprime (b' / d)
    (Int.isCoprime_iff_gcd_eq_one.mpr (Int.gcd_comm (b' / d) m'' ▸ hgcd_b''))
  let u₀ : (ZMod m'')ˣ := ua⁻¹ * ub
  let φ : (ZMod m')ˣ →* (ZMod m'')ˣ := ZMod.unitsMap hm''_dvd
  have hφ_surj : Function.Surjective φ := ZMod.unitsMap_surjective hm''_dvd
  have hmul_iff : ∀ u : (ZMod m')ˣ,
      φ u = u₀ ↔ (a : ZMod m') * ((u : ZMod m').val : ZMod m') = (b' : ZMod m') := by
    intro u
    rw [Units.ext_iff, ZMod.unitsMap_val, ZMod.cast_eq_val]
    have hred := zmod_mul_eq_iff_cast_eq (d := d) (m' := m'') hd_pos hda hdb' hgcd_a''
      (u : ZMod m').val
    rw [← hm'_eq] at hred
    rw [hred]
    have hub_coe : (ub : ZMod m'') = ((b' / d : ℤ) : ZMod m'') := ZMod.coe_unitOfIsCoprime _ _
    simp only [u₀, ua, Units.val_mul, hub_coe]
  have hmem_iff : ∀ u : (ZMod m')ˣ,
      φ u = u₀ ↔ (a : ZMod m') * (u : ZMod m') = (b' : ZMod m') := fun u ↦ by
    simpa [ZMod.natCast_zmod_val] using hmul_iff u
  have hbij : (singleCongResFinset m a b t).card = Nat.card (φ ⁻¹' {u₀}) := by
    rw [← Fintype.card_coe]
    trans Fintype.card { u : (ZMod m')ˣ // φ u = u₀ }
    · refine Fintype.card_congr ?_
      refine
        { toFun := fun x ↦ ⟨?_, ?_⟩
          invFun := fun u ↦ ⟨((t * (u.1 : ZMod m').val : ℕ) : ZMod m), ?_⟩
          left_inv := ?_
          right_inv := ?_ }
      · have hx := mem_singleCongResFinset.mp x.2
        have htx : t ∣ x.1.val := hx.2.symm.dvd.trans (Nat.gcd_dvd_left _ _)
        have hcop : Nat.Coprime (x.1.val / t) m' := by
          apply Nat.eq_of_mul_eq_mul_left ht_pos
          calc t * Nat.gcd (x.1.val / t) m'
              = Nat.gcd (t * (x.1.val / t)) (t * m') := (Nat.gcd_mul_left t _ _).symm
            _ = Nat.gcd x.1.val m := congrArg₂ Nat.gcd (Nat.mul_div_cancel' htx) hm_eq.symm
            _ = t * 1 := hx.2.trans (mul_one t).symm
        exact ((ZMod.isUnit_iff_coprime (x.1.val / t) m').mpr hcop).unit
      · have hx := mem_singleCongResFinset.mp x.2
        have htx : t ∣ x.1.val := hx.2.symm.dvd.trans (Nat.gcd_dvd_left _ _)
        change φ _ = u₀
        rw [hmem_iff]
        have hdvd : (m : ℤ) ∣ b - a * (x.1.val : ℤ) := by
          rw [← Int.modEq_iff_dvd, ← ZMod.intCast_eq_intCast_iff]
          simpa [ZMod.natCast_zmod_val, eq_comm] using hx.1
        have hdvd' : (m' : ℤ) ∣ b' - a * ((x.1.val / t : ℕ) : ℤ) := by
          apply Int.dvd_of_mul_dvd_mul_left (Int.natCast_ne_zero.mpr ht_pos.ne')
          have htxz : (t : ℤ) * ((x.1.val / t : ℕ) : ℤ) = (x.1.val : ℤ) := by
            exact_mod_cast Nat.mul_div_cancel' htx
          have hsub : (t : ℤ) * (b' - a * ((x.1.val / t : ℕ) : ℤ)) = b - a * (x.1.val : ℤ) := by
            calc
              (t : ℤ) * (b' - a * ((x.1.val / t : ℕ) : ℤ))
                  = (t : ℤ) * b' - a * ((t : ℤ) * ((x.1.val / t : ℕ) : ℤ)) := by ring
              _ = b - a * (x.1.val : ℤ) :=
                  congrArg₂ (· - ·) hb_eq.symm (congrArg (a * ·) htxz)
          have hm_cast : (m : ℤ) = (t : ℤ) * (m' : ℤ) := by exact_mod_cast hm_eq
          rw [hsub, ← hm_cast]; exact hdvd
        have hmeq : ((a * ((x.1.val / t : ℕ) : ℤ) : ℤ) : ZMod m') = (b' : ZMod m') :=
          (ZMod.intCast_eq_intCast_iff _ _ m').mpr (Int.modEq_iff_dvd.mpr hdvd')
        simpa only [Int.cast_mul, Int.cast_natCast, IsUnit.unit_spec] using hmeq
      · have hu_lt : t * (u.1 : ZMod m').val < m := by
          calc t * (u.1 : ZMod m').val < t * m' :=
                Nat.mul_lt_mul_of_pos_left (u.1 : ZMod m').val_lt ht_pos
            _ = m := hm_eq.symm
        rw [mem_singleCongResFinset, ZMod.val_natCast_of_lt hu_lt]
        refine ⟨?_, ?_⟩
        · have hmod := (hmem_iff u.1).mp u.2
          have hdvd' : (m' : ℤ) ∣ b' - a * ((u.1 : ZMod m').val : ℤ) := by
            rw [← Int.modEq_iff_dvd, ← ZMod.intCast_eq_intCast_iff]
            simpa [ZMod.natCast_zmod_val, eq_comm] using hmod
          have hdvd : (m : ℤ) ∣ b - a * ((t * (u.1 : ZMod m').val : ℕ) : ℤ) := by
            have hsub : b - a * ((t * (u.1 : ZMod m').val : ℕ) : ℤ) =
                (t : ℤ) * (b' - a * ((u.1 : ZMod m').val : ℤ)) := by
              rw [hb_eq]; push_cast; ring
            have hm_cast : (m : ℤ) = (t : ℤ) * (m' : ℤ) := by exact_mod_cast hm_eq
            rw [hsub, hm_cast]; exact Int.mul_dvd_mul_left (t : ℤ) hdvd'
          have hmeq : ((a * ((t * (u.1 : ZMod m').val : ℕ) : ℤ) : ℤ) : ZMod m) = (b : ZMod m) :=
            (ZMod.intCast_eq_intCast_iff _ _ m).mpr (Int.modEq_iff_dvd.mpr hdvd)
          simpa using hmeq
        · have hcop : Nat.Coprime (u.1 : ZMod m').val m' := by
            rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]; exact u.1.isUnit
          rw [hm_eq, Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]
      · intro x
        ext1
        have hx := mem_singleCongResFinset.mp x.2
        have htx : t ∣ x.1.val := hx.2.symm.dvd.trans (Nat.gcd_dvd_left _ _)
        have hv_lt : x.1.val / t < m' := by
          rw [Nat.div_lt_iff_lt_mul ht_pos]
          calc x.1.val < m := x.1.val_lt
            _ = m' * t := by rw [hm_eq, mul_comm]
        change ((t * ((x.1.val / t : ℕ) : ZMod m').val : ℕ) : ZMod m) = x.1
        rw [ZMod.val_natCast_of_lt hv_lt, Nat.mul_div_cancel' htx, ZMod.natCast_zmod_val]
      · intro u
        ext1; apply Units.ext; apply ZMod.val_injective
        have hu_lt : t * (u.1 : ZMod m').val < m := by
          calc t * (u.1 : ZMod m').val < t * m' :=
                Nat.mul_lt_mul_of_pos_left (u.1 : ZMod m').val_lt ht_pos
            _ = m := hm_eq.symm
        change (((((t * (u.1 : ZMod m').val : ℕ) : ZMod m).val / t : ℕ) : ZMod m')).val =
          (u.1 : ZMod m').val
        rw [ZMod.val_natCast_of_lt hu_lt, Nat.mul_div_cancel_left _ ht_pos,
          ZMod.val_natCast_of_lt (u.1 : ZMod m').val_lt]
    · rw [← Nat.card_eq_fintype_card]; rfl
  rw [singleCongResCount_eq_card, hbij,
    Nat.card_congr (MonoidHom.fiberEquivKerOfSurjective hφ_surj u₀)]
  have hker := Subgroup.card_ker_mul_card_of_surjective hφ_surj
  have hcard1 : Nat.card (ZMod m')ˣ = m'.totient := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  have hcard2 : Nat.card (ZMod m'')ˣ = m''.totient := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  rw [hcard1, hcard2] at hker
  have hm''_tot_pos : 0 < m''.totient := Nat.totient_pos.mpr hm''_pos
  have hker_div : Nat.card ↥φ.ker = m'.totient / m''.totient := by
    rw [← hker, Nat.mul_div_cancel _ hm''_tot_pos]
  rw [hker_div, hm''_eq_div]

/-- Necessary and sufficient condition for `a * x ≡ b (mod m)` with `(x, m) = t` to have a
solution. -/
theorem singleCongResCount_pos_iff (m : ℕ) [NeZero m] (a b : ℤ) (t : ℕ) :
    0 < singleCongResCount m a b t ↔
      (t : ℤ) ∣ Int.gcd b m ∧
        Int.gcd a ((m / t : ℕ) : ℤ) = Int.gcd (b / (t : ℤ)) ((m / t : ℕ) : ℤ) := by
  constructor
  · intro hpos
    rw [singleCongResCount_eq_card, Finset.card_pos] at hpos
    rcases hpos with ⟨x, hx⟩
    rw [mem_singleCongResFinset] at hx
    rcases hx with ⟨hcong, hgcd⟩
    have hm_pos : 0 < m := NeZero.pos m
    have htx : t ∣ x.val := hgcd ▸ Nat.gcd_dvd_left x.val m
    have htm : t ∣ m := hgcd ▸ Nat.gcd_dvd_right x.val m
    have ht_pos : 0 < t := Nat.pos_of_dvd_of_pos htm hm_pos
    have hm_dvd_int : (m : ℤ) ∣ b - a * (x.val : ℤ) := by
      rw [← Int.modEq_iff_dvd, ← ZMod.intCast_eq_intCast_iff]
      simpa [ZMod.natCast_zmod_val, eq_comm] using hcong
    have htb : (t : ℤ) ∣ b := by
      have h1 : (t : ℤ) ∣ b - a * (x.val : ℤ) :=
        dvd_trans (Int.natCast_dvd_natCast.mpr htm) hm_dvd_int
      have h2 : (t : ℤ) ∣ a * (x.val : ℤ) :=
        dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr htx) a
      simpa using dvd_add h1 h2
    refine ⟨Int.natCast_dvd_natCast.mpr (Nat.dvd_gcd (Int.natCast_dvd.mp htb) htm), ?_⟩
    set m' := m / t
    set u := x.val / t
    set b' := b / (t : ℤ)
    have hcop_u : Nat.Coprime u m' := by
      apply Nat.eq_of_mul_eq_mul_left ht_pos
      rw [← Nat.gcd_mul_left, Nat.mul_div_cancel' htx, Nat.mul_div_cancel' htm, hgcd, mul_one]
    have hdvd' : (m' : ℤ) ∣ b' - a * (u : ℤ) := by
      apply Int.dvd_of_mul_dvd_mul_left (Int.natCast_ne_zero.mpr ht_pos.ne')
      have htx' : (t : ℤ) * (u : ℤ) = (x.val : ℤ) := by
        exact_mod_cast Nat.mul_div_cancel' htx
      have h1 : (t : ℤ) * (b' - a * (u : ℤ)) = b - a * (x.val : ℤ) := by
        rw [← Int.mul_ediv_cancel' htb]; calc
          (t : ℤ) * (b' - a * (u : ℤ)) = (t : ℤ) * b' - a * ((t : ℤ) * (u : ℤ)) := by ring
          _ = (t : ℤ) * b' - a * (x.val : ℤ) := by rw [htx']
      rw [h1, ← Nat.cast_mul, Nat.mul_div_cancel' htm]
      exact hm_dvd_int
    have hmod_au : Int.gcd (a * (u : ℤ)) m' = Int.gcd b' m' :=
      int_gcd_eq_of_modEq (Int.modEq_iff_dvd.mpr hdvd')
    rw [← int_gcd_mul_right_of_coprime hcop_u]
    exact hmod_au
  · rintro ⟨hb, hg⟩
    rw [singleCongResCount_eq_fiber_card m hb hg]
    have hm_pos : 0 < m := NeZero.pos m
    have htm : t ∣ m := Int.natCast_dvd_natCast.mp (dvd_trans hb (Int.gcd_dvd_right b m))
    have ht_pos : 0 < t := Nat.pos_of_dvd_of_pos htm hm_pos
    have hm'_pos : 0 < m / t := Nat.div_pos (Nat.le_of_dvd hm_pos htm) ht_pos
    set d := Int.gcd a ((m / t : ℕ) : ℤ)
    have hdm' : d ∣ m / t := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right a _)
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdm' hm'_pos
    have hm''_pos : 0 < m / (t * d) := by
      rw [← Nat.div_div_eq_div_mul]; exact Nat.div_pos (Nat.le_of_dvd hm'_pos hdm') hd_pos
    have hm''_dvd : m / (t * d) ∣ m / t := by
      rw [← Nat.div_div_eq_div_mul]; exact Nat.div_dvd_of_dvd hdm'
    exact Nat.div_pos (Nat.le_of_dvd (Nat.totient_pos.mpr hm'_pos)
      (Nat.totient_dvd_of_dvd hm''_dvd)) (Nat.totient_pos.mpr hm''_pos)

/-- Exact formula for `singleCongResCount` as a ratio of Euler totients. -/
theorem singleCongResCount_eq (m : ℕ) [NeZero m] {a b : ℤ} {t : ℕ}
    (hb : (t : ℤ) ∣ Int.gcd b m)
    (hg : Int.gcd a ((m / t : ℕ) : ℤ) = Int.gcd (b / (t : ℤ)) ((m / t : ℕ) : ℤ)) :
    singleCongResCount m a b t =
      (m / t).totient / (m / (t * Int.gcd a ((m / t : ℕ) : ℤ))).totient :=
  singleCongResCount_eq_fiber_card m hb hg

/-- Prime-factor product formula for `singleCongResCount`. -/
theorem singleCongResCount_eq_prod_primes (m : ℕ) [NeZero m] {a b : ℤ} {t : ℕ}
    (hb : (t : ℤ) ∣ Int.gcd b m)
    (hg : Int.gcd a ((m / t : ℕ) : ℤ) = Int.gcd (b / (t : ℤ)) ((m / t : ℕ) : ℤ)) :
    (singleCongResCount m a b t : ℚ) =
      (Int.gcd a ((m / t : ℕ) : ℤ) : ℚ) *
        ∏ p ∈ (Int.gcd a ((m / t : ℕ) : ℤ)).primeFactors.filter
          (fun p ↦ ¬ p ∣ m / (t * Int.gcd a ((m / t : ℕ) : ℤ))), (1 - (p : ℚ)⁻¹) := by
  have hm_pos : 0 < m := NeZero.pos m
  have htm : t ∣ m := Int.natCast_dvd_natCast.mp (dvd_trans hb (Int.gcd_dvd_right b m))
  have ht_pos : 0 < t := Nat.pos_of_dvd_of_pos htm hm_pos
  set m' := m / t
  have hm'_pos : 0 < m' := Nat.div_pos (Nat.le_of_dvd hm_pos htm) ht_pos
  set d := Int.gcd a (m' : ℤ)
  have hdm' : d ∣ m' := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right a m')
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdm' hm'_pos
  set m'' := m / (t * d)
  have hm''_eq : m'' = m' / d := (Nat.div_div_eq_div_mul m t d).symm
  have hm''_dvd : m'' ∣ m' := hm''_eq ▸ Nat.div_dvd_of_dvd hdm'
  have hm''_pos : 0 < m'' := hm''_eq ▸ Nat.div_pos (Nat.le_of_dvd hm'_pos hdm') hd_pos
  have hm'_eq : m' = d * m'' := by rw [hm''_eq, Nat.mul_div_cancel' hdm']
  have htot_dvd : m''.totient ∣ m'.totient := Nat.totient_dvd_of_dvd hm''_dvd
  have htot_ne : (m''.totient : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hm''_pos).ne'
  rw [singleCongResCount_eq m hb hg]
  change ((m'.totient / m''.totient : ℕ) : ℚ) =
    (d : ℚ) * ∏ p ∈ d.primeFactors.filter (fun p ↦ ¬ p ∣ m''), (1 - (p : ℚ)⁻¹)
  rw [Nat.cast_div htot_dvd htot_ne,
    Nat.totient_eq_mul_prod_factors m', Nat.totient_eq_mul_prod_factors m'']
  have hpf : m'.primeFactors = d.primeFactors ∪ m''.primeFactors := by
    rw [hm'_eq, Nat.primeFactors_mul hd_pos.ne' hm''_pos.ne']
  have hprod_split :
      (∏ p ∈ m'.primeFactors, (1 - (p : ℚ)⁻¹)) =
        (∏ p ∈ m''.primeFactors, (1 - (p : ℚ)⁻¹)) *
          ∏ p ∈ d.primeFactors \ m''.primeFactors, (1 - (p : ℚ)⁻¹) := by
    rw [hpf, Finset.union_comm, ← Finset.union_sdiff_self_eq_union,
      Finset.prod_union disjoint_sdiff_self_right]
  have hsdiff : d.primeFactors \ m''.primeFactors =
      d.primeFactors.filter (fun p ↦ ¬ p ∣ m'') := by
    ext p
    simp only [Finset.mem_sdiff, Finset.mem_filter, Nat.mem_primeFactors]
    exact ⟨fun ⟨hd, hm''⟩ ↦ ⟨hd, fun hdiv ↦ hm'' ⟨hd.1, hdiv, hm''_pos.ne'⟩⟩,
      fun ⟨hd, hndiv⟩ ↦ ⟨hd, fun hm'' ↦ hndiv hm''.2.1⟩⟩
  have hprod_ne : (∏ p ∈ m''.primeFactors, (1 - (p : ℚ)⁻¹)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun p hp ↦ ?_
    have hp_gt : (1 : ℚ) < p := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.one_lt
    exact sub_ne_zero.mpr (ne_of_gt (inv_lt_one_of_one_lt₀ hp_gt))
  have hm'_div : (m' : ℚ) / (m'' : ℚ) = (d : ℚ) := by
    have hm''_ne : (m'' : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm''_pos.ne'
    rw [hm'_eq, Nat.cast_mul, mul_div_cancel_right₀ _ hm''_ne]
  rw [hprod_split, hsdiff]
  calc
    ((m' : ℚ) * ((∏ p ∈ m''.primeFactors, (1 - (p : ℚ)⁻¹)) *
        ∏ p ∈ d.primeFactors.filter (fun p ↦ ¬ p ∣ m''), (1 - (p : ℚ)⁻¹))) /
      ((m'' : ℚ) * ∏ p ∈ m''.primeFactors, (1 - (p : ℚ)⁻¹))
        = ((m' : ℚ) / (m'' : ℚ)) *
            ((∏ p ∈ m''.primeFactors, (1 - (p : ℚ)⁻¹)) /
              (∏ p ∈ m''.primeFactors, (1 - (p : ℚ)⁻¹))) *
            ∏ p ∈ d.primeFactors.filter (fun p ↦ ¬ p ∣ m''), (1 - (p : ℚ)⁻¹) := by ring
    _ = (d : ℚ) * ∏ p ∈ d.primeFactors.filter (fun p ↦ ¬ p ∣ m''), (1 - (p : ℚ)⁻¹) := by
          rw [hm'_div, div_self hprod_ne, mul_one]

/-! ### Twisted Orbicyclic Function and Multivariate Möbius Inversion -/

/-- Twisted orbicyclic function `E_m(b; m₁, ..., mₙ)`. -/
noncomputable def twistedOrbicyclic (m : ℕ) [NeZero m] (b : ℤ) {n : ℕ} (ms : Fin n → ℕ) : ℂ :=
  (m : ℂ)⁻¹ * ∑ j ∈ Finset.Icc 1 m,
    (∏ i, (ZMod.intRamanujanSum (ms i) (j : ℤ) : ℂ)) *
      ZMod.stdAddChar ((b : ZMod m) * (j : ZMod m))

/-- Unfolded functional form of `twistedOrbicyclic`. -/
theorem twistedOrbicyclic_def (m : ℕ) [NeZero m] (b : ℤ) {n : ℕ} :
    twistedOrbicyclic m b (n := n) = fun ms ↦
      (m : ℂ)⁻¹ * ∑ j ∈ Finset.Icc 1 m,
        (∏ i, (ZMod.intRamanujanSum (ms i) (j : ℤ) : ℂ)) *
          ZMod.stdAddChar ((b : ZMod m) * (j : ZMod m)) := by
  rfl

/-- Pointwise evaluation of `twistedOrbicyclic`. -/
theorem twistedOrbicyclic_apply (m : ℕ) [NeZero m] (b : ℤ) {n : ℕ} (ms : Fin n → ℕ) :
    twistedOrbicyclic m b ms =
      (m : ℂ)⁻¹ * ∑ j ∈ Finset.Icc 1 m,
        (∏ i, (ZMod.intRamanujanSum (ms i) (j : ℤ) : ℂ)) *
          ZMod.stdAddChar ((b : ZMod m) * (j : ZMod m)) := by
  rfl

/-- Divisor sum target `J_m(b; m₁, ..., mₙ)` of `twistedOrbicyclic`. -/
noncomputable def twistedOrbicyclicSum (m : ℕ) (b : ℤ) {n : ℕ} (ms : Fin n → ℕ) : ℂ :=
  if ((m / Finset.univ.lcm ms : ℕ) : ℤ) ∣ b then
    ((∏ i, ms i : ℕ) : ℂ) / ((Finset.univ.lcm ms : ℕ) : ℂ)
  else 0

/-- Unfolded functional form of `twistedOrbicyclicSum`. -/
theorem twistedOrbicyclicSum_def (m : ℕ) (b : ℤ) {n : ℕ} :
    twistedOrbicyclicSum m b (n := n) = fun ms ↦
      if ((m / Finset.univ.lcm ms : ℕ) : ℤ) ∣ b then
        ((∏ i, ms i : ℕ) : ℂ) / ((Finset.univ.lcm ms : ℕ) : ℂ)
      else 0 := by
  rfl

/-- Pointwise evaluation of `twistedOrbicyclicSum`. -/
@[simp]
theorem twistedOrbicyclicSum_apply (m : ℕ) (b : ℤ) {n : ℕ} (ms : Fin n → ℕ) :
    twistedOrbicyclicSum m b ms =
      if ((m / Finset.univ.lcm ms : ℕ) : ℤ) ∣ b then
        ((∏ i, ms i : ℕ) : ℂ) / ((Finset.univ.lcm ms : ℕ) : ℂ)
      else 0 := by
  rfl

private lemma sum_Icc_filter_dvd_stdAddChar (m L : ℕ) [NeZero m] (b : ℤ) (hL : L ∣ m) :
    (m : ℂ)⁻¹ * ∑ j ∈ (Finset.Icc 1 m).filter (fun j ↦ L ∣ j),
      ZMod.stdAddChar ((b : ZMod m) * (j : ZMod m)) =
      if ((m / L : ℕ) : ℤ) ∣ b then (L : ℂ)⁻¹ else 0 := by
  have hm_pos : 0 < m := NeZero.pos m
  have hL_pos : 0 < L := Nat.pos_of_dvd_of_pos hL hm_pos
  set q := m / L
  have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd hm_pos hL) hL_pos
  have : NeZero q := ⟨hq_pos.ne'⟩
  have hm_eq : q * L = m := Nat.div_mul_cancel hL
  have hsum_bij :
      ∑ j ∈ (Finset.Icc 1 m).filter (fun j ↦ L ∣ j),
        ZMod.stdAddChar ((b : ZMod m) * (j : ZMod m)) =
      ∑ k ∈ Finset.Icc 1 q, ZMod.stdAddChar ((b : ZMod q) * (k : ZMod q)) := by
    refine Finset.sum_bij (fun j _ ↦ j / L) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_filter, Finset.mem_Icc] at hj
      rw [Finset.mem_Icc]
      exact ⟨Nat.div_pos (Nat.le_of_dvd hj.1.1 hj.2) hL_pos, Nat.div_le_div_right hj.1.2⟩
    · intro j₁ hj₁ j₂ hj₂ heq
      rw [Finset.mem_filter] at hj₁ hj₂
      rw [← Nat.mul_div_cancel' hj₁.2, ← Nat.mul_div_cancel' hj₂.2, heq]
    · intro k hk
      rw [Finset.mem_Icc] at hk
      refine ⟨L * k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hL_pos hk.1, ?_⟩,
        dvd_mul_right L k⟩, Nat.mul_div_cancel_left k hL_pos⟩
      calc L * k ≤ L * q := Nat.mul_le_mul_left L hk.2
        _ = m := by rw [mul_comm, hm_eq]
    · intro j hj
      rw [Finset.mem_filter] at hj
      set k := j / L
      have hj_eq : j = L * k := (Nat.mul_div_cancel' hj.2).symm
      rw [hj_eq]
      have h1 : (b : ZMod m) * ((L * k : ℕ) : ZMod m) =
          (((b * (k : ℤ) * (L : ℤ)) : ℤ) : ZMod m) := by push_cast; ring
      have h2 : (b : ZMod q) * (k : ZMod q) = (((b * (k : ℤ)) : ℤ) : ZMod q) := by
        push_cast; ring
      rw [h1, h2, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
      congr 1
      have hm_cast : (m : ℂ) = (q : ℂ) * (L : ℂ) := by exact_mod_cast hm_eq.symm
      have hL_ne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL_pos.ne'
      have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
      rw [hm_cast]; push_cast; field_simp
  rw [hsum_bij, sum_Icc_eq_sum_zmod q (fun x ↦ ZMod.stdAddChar ((b : ZMod q) * x))]
  have hcomm : ∑ x : ZMod q, ZMod.stdAddChar ((b : ZMod q) * x) =
      ∑ x : ZMod q, ZMod.stdAddChar (x * (b : ZMod q)) :=
    Finset.sum_congr rfl fun x _ ↦ by rw [mul_comm]
  rw [hcomm, AddChar.sum_mulShift (b : ZMod q) (ZMod.isPrimitive_stdAddChar q), ZMod.card]
  by_cases hqb : (q : ℤ) ∣ b
  · have hb0 : (b : ZMod q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd b q).mpr hqb
    rw [ite_eq_left hb0, ite_eq_left hqb]
    have hm_cast : (m : ℂ) = (q : ℂ) * (L : ℂ) := by exact_mod_cast hm_eq.symm
    have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
    rw [hm_cast]; field_simp
  · have hb0 : (b : ZMod q) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd b q).mp hqb
    rw [ite_eq_right hb0, ite_eq_right hqb, Nat.cast_zero, mul_zero]

private lemma twistedOrbicyclic_eq_sum_moebius (m : ℕ) [NeZero m] (b : ℤ) {n : ℕ}
    {ds : Fin n → ℕ} (hds : ∀ i, 0 < ds i) (hlcm : Finset.univ.lcm ds ∣ m) :
    twistedOrbicyclic m b ds =
      ∑ d ∈ Fintype.piFinset (fun i ↦ (ds i).divisors),
        twistedOrbicyclicSum m b d * ∏ i, (μ (ds i / d i) : ℂ) := by
  rw [twistedOrbicyclic_apply]
  have hterm : ∀ j ∈ Finset.Icc 1 m,
      (∏ i, (ZMod.intRamanujanSum (ds i) (j : ℤ) : ℂ)) *
        ZMod.stdAddChar ((b : ZMod m) * (j : ZMod m)) =
      ∑ d ∈ Fintype.piFinset (fun i ↦ (ds i).divisors),
        (if ∀ i, d i ∣ j then
          ((∏ i, (d i : ℂ)) * ∏ i, (μ (ds i / d i) : ℂ)) *
            ZMod.stdAddChar ((b : ZMod m) * (j : ZMod m))
        else 0) := by
    intro j _
    have hprod_ram : (∏ i, (ZMod.intRamanujanSum (ds i) (j : ℤ) : ℂ)) =
        ∑ d ∈ Fintype.piFinset (fun i ↦ (ds i).divisors),
          ∏ i, (if d i ∣ j then (d i : ℂ) * (μ (ds i / d i) : ℂ) else 0) := by
      rw [← Finset.prod_univ_sum (fun i ↦ (ds i).divisors)
        (fun i d ↦ if d ∣ j then (d : ℂ) * (μ (ds i / d) : ℂ) else 0)]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [ZMod.intRamanujanSum_def, Int.cast_sum, ← Finset.sum_filter]
      have hfilt : (ds i).divisors.filter (fun d ↦ d ∣ j) = (Int.gcd (j : ℤ) (ds i)).divisors := by
        ext d
        simp only [Finset.mem_filter, Nat.mem_divisors, Int.gcd_natCast_natCast,
          Nat.dvd_gcd_iff, (hds i).ne', Nat.gcd_ne_zero_right, ne_eq, not_false_eq_true, and_true]
        tauto
      rw [hfilt]
      refine Finset.sum_congr rfl fun d _ ↦ by simp
    rw [hprod_ram, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    by_cases hd : ∀ i, d i ∣ j
    · simp [hd, Finset.prod_mul_distrib]
    · push Not at hd
      rcases hd with ⟨i₀, hi₀⟩
      have h0 : (∏ i, if d i ∣ j then (d i : ℂ) * (μ (ds i / d i) : ℂ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
      have hnot : ¬ ∀ i, d i ∣ j := fun h ↦ hi₀ (h i₀)
      simp [h0, hnot]
  calc
    (m : ℂ)⁻¹ * ∑ j ∈ Finset.Icc 1 m,
        (∏ i, (ZMod.intRamanujanSum (ds i) (j : ℤ) : ℂ)) *
          ZMod.stdAddChar ((b : ZMod m) * (j : ZMod m))
        = (m : ℂ)⁻¹ * ∑ j ∈ Finset.Icc 1 m,
            ∑ d ∈ Fintype.piFinset (fun i ↦ (ds i).divisors),
              (if ∀ i, d i ∣ j then
                ((∏ i, (d i : ℂ)) * ∏ i, (μ (ds i / d i) : ℂ)) *
                  ZMod.stdAddChar ((b : ZMod m) * (j : ZMod m))
              else 0) := by
          congr 1; exact Finset.sum_congr rfl hterm
    _ = ∑ d ∈ Fintype.piFinset (fun i ↦ (ds i).divisors),
          ((∏ i, (d i : ℂ)) * ∏ i, (μ (ds i / d i) : ℂ)) *
            ((m : ℂ)⁻¹ * ∑ j ∈ (Finset.Icc 1 m).filter (fun j ↦ Finset.univ.lcm d ∣ j),
              ZMod.stdAddChar ((b : ZMod m) * (j : ZMod m))) := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          rw [← Finset.sum_filter, ← Finset.mul_sum]
          have hfilter : (Finset.Icc 1 m).filter (fun j ↦ ∀ i, d i ∣ j) =
              (Finset.Icc 1 m).filter (fun j ↦ Finset.univ.lcm d ∣ j) := by
            ext j
            simp only [Finset.mem_filter, Finset.lcm_dvd_iff, Finset.mem_univ, forall_true_left]
          rw [hfilter]; ring
    _ = ∑ d ∈ Fintype.piFinset (fun i ↦ (ds i).divisors),
          twistedOrbicyclicSum m b d * ∏ i, (μ (ds i / d i) : ℂ) := by
          refine Finset.sum_congr rfl fun d hd ↦ ?_
          rw [Fintype.mem_piFinset] at hd
          have hlcm_d : Finset.univ.lcm d ∣ m :=
            dvd_trans (Finset.lcm_dvd fun i _ ↦
              dvd_trans (Nat.mem_divisors.mp (hd i)).1 (Finset.dvd_lcm (Finset.mem_univ i))) hlcm
          rw [sum_Icc_filter_dvd_stdAddChar m (Finset.univ.lcm d) b hlcm_d,
            twistedOrbicyclicSum_apply]
          by_cases hdiv : ((m / Finset.univ.lcm d : ℕ) : ℤ) ∣ b
          · rw [ite_eq_left hdiv, ite_eq_left hdiv, Nat.cast_prod]; ring
          · rw [ite_eq_right hdiv, ite_eq_right hdiv, mul_zero, zero_mul]

/-- **Lemma `MI of E`**: summing `twistedOrbicyclic m b d` over `dᵢ ∣ msᵢ` yields
`twistedOrbicyclicSum m b ms`. -/
theorem sum_divisors_twistedOrbicyclic (m : ℕ) [NeZero m] (b : ℤ) {n : ℕ} {ms : Fin n → ℕ}
    (hms : ∀ i, 0 < ms i) (hlcm : Finset.univ.lcm ms ∣ m) :
    ∑ d ∈ Fintype.piFinset (fun i ↦ (ms i).divisors), twistedOrbicyclic m b d =
      twistedOrbicyclicSum m b ms := by
  let g : (Fin n → ℕ) → ℂ := fun ds ↦
    if Finset.univ.lcm ds ∣ m then twistedOrbicyclic m b ds
    else ∑ d ∈ Fintype.piFinset (fun i ↦ (ds i).divisors),
      twistedOrbicyclicSum m b d * ∏ i, (μ (ds i / d i) : ℂ)
  have hinv : ∀ ds : Fin n → ℕ, (∀ i, 0 < ds i) →
      g ds = ∑ d ∈ Fintype.piFinset (fun i ↦ (ds i).divisors),
        twistedOrbicyclicSum m b d * ∏ i, (μ (ds i / d i) : ℂ) := by
    intro ds hds
    by_cases hl : Finset.univ.lcm ds ∣ m
    · simp only [g, hl, ↓reduceIte]; exact twistedOrbicyclic_eq_sum_moebius m b hds hl
    · simp only [g, hl, ↓reduceIte]
  rw [multivar_moebius_inversion_iff.mpr hinv ms hms]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [Fintype.mem_piFinset] at hd
  have hlcm_d : Finset.univ.lcm d ∣ m :=
    dvd_trans (Finset.lcm_dvd fun i _ ↦
      dvd_trans (Nat.mem_divisors.mp (hd i)).1 (Finset.dvd_lcm (Finset.mem_univ i))) hlcm
  dsimp only [g]
  rw [ite_eq_left hlcm_d]

/-! ### Pairwise-Coprime CRT and Systems of Linear Congruences -/

/-- Solution finset of `∑ j, a i j * x j ≡ b i (mod m i)` in `Fin n → ZMod (∏ i, m i)`. -/
def linearCongSysFinset {k n : ℕ} (m : Fin k → ℕ) [NeZero (∏ i, m i)]
    (a : Fin k → Fin n → ℤ) (b : Fin k → ℤ) : Finset (Fin n → ZMod (∏ i, m i)) :=
  Finset.univ.filter fun x ↦
    ∀ i, ((∑ j, a i j * (x j).val : ℤ) : ZMod (m i)) = (b i : ZMod (m i))

/-- Unfolded definition of `linearCongSysFinset`. -/
theorem linearCongSysFinset_def {k n : ℕ} (m : Fin k → ℕ) [NeZero (∏ i, m i)]
    (a : Fin k → Fin n → ℤ) (b : Fin k → ℤ) :
    linearCongSysFinset m a b =
      Finset.univ.filter fun x ↦
        ∀ i, ((∑ j, a i j * (x j).val : ℤ) : ZMod (m i)) = (b i : ZMod (m i)) := by
  rfl

/-- Membership characterization for `linearCongSysFinset`. -/
@[simp]
theorem mem_linearCongSysFinset {k n : ℕ} {m : Fin k → ℕ} [NeZero (∏ i, m i)]
    {a : Fin k → Fin n → ℤ} {b : Fin k → ℤ} {x : Fin n → ZMod (∏ i, m i)} :
    x ∈ linearCongSysFinset m a b ↔
      ∀ i, ((∑ j, a i j * (x j).val : ℤ) : ZMod (m i)) = (b i : ZMod (m i)) := by
  simp [linearCongSysFinset]

/-- Solution finset of the restricted system `∑ j, a i j * x j ≡ b i (mod m i)` with
`(x j, m i) = t i j`. -/
def restrictedLinearCongSysFinset {k n : ℕ} (m : Fin k → ℕ) [NeZero (∏ i, m i)]
    (a : Fin k → Fin n → ℤ) (b : Fin k → ℤ) (t : Fin k → Fin n → ℕ) :
    Finset (Fin n → ZMod (∏ i, m i)) :=
  (linearCongSysFinset m a b).filter fun x ↦
    ∀ i j, Int.gcd ((x j).val : ℤ) (m i) = t i j

/-- Unfolded definition of `restrictedLinearCongSysFinset`. -/
theorem restrictedLinearCongSysFinset_def {k n : ℕ} (m : Fin k → ℕ) [NeZero (∏ i, m i)]
    (a : Fin k → Fin n → ℤ) (b : Fin k → ℤ) (t : Fin k → Fin n → ℕ) :
    restrictedLinearCongSysFinset m a b t =
      (linearCongSysFinset m a b).filter fun x ↦
        ∀ i j, Int.gcd ((x j).val : ℤ) (m i) = t i j := by
  rfl

/-- Membership characterization for `restrictedLinearCongSysFinset`. -/
@[simp]
theorem mem_restrictedLinearCongSysFinset {k n : ℕ} {m : Fin k → ℕ} [NeZero (∏ i, m i)]
    {a : Fin k → Fin n → ℤ} {b : Fin k → ℤ} {t : Fin k → Fin n → ℕ}
    {x : Fin n → ZMod (∏ i, m i)} :
    x ∈ restrictedLinearCongSysFinset m a b t ↔
      x ∈ linearCongSysFinset m a b ∧ ∀ i j, Int.gcd ((x j).val : ℤ) (m i) = t i j := by
  simp [restrictedLinearCongSysFinset]

/-- Characterization of integer-cast solutions in `linearCongSysFinset`. -/
theorem mem_linearCongSysFinset_intCast {k n : ℕ} (m : Fin k → ℕ) [NeZero (∏ i, m i)]
    (a : Fin k → Fin n → ℤ) (b : Fin k → ℤ) (x : Fin n → ℤ) :
    (fun j ↦ (x j : ZMod (∏ i, m i))) ∈ linearCongSysFinset m a b ↔
      ∀ i, (∑ j, a i j * x j : ℤ) ≡ b i [ZMOD m i] := by
  rw [mem_linearCongSysFinset]
  refine forall_congr' fun i ↦ ?_
  have hdvd : m i ∣ ∏ r, m r := Finset.dvd_prod_of_mem m (Finset.mem_univ i)
  have hcast : ∀ j, (((x j : ZMod (∏ r, m r)).val : ℤ) : ZMod (m i)) = (x j : ZMod (m i)) := by
    intro j
    have hM : (((x j : ZMod (∏ r, m r)).val : ℤ) : ZMod (∏ r, m r)) =
        (x j : ZMod (∏ r, m r)) := by simp
    exact (ZMod.intCast_eq_intCast_iff _ _ (m i)).mpr
      (((ZMod.intCast_eq_intCast_iff _ _ _).mp hM).of_dvd (Int.ofNat_dvd.mpr hdvd))
  simp_rw [Int.cast_sum, Int.cast_mul, hcast]
  simp only [← Int.cast_mul, ← Int.cast_sum]
  exact ZMod.intCast_eq_intCast_iff (∑ j, a i j * x j) (b i) (m i)

/-- Integer solvability is equivalent to nonemptiness of `linearCongSysFinset`. -/
theorem exists_int_sol_iff_linearCongSysFinset_nonempty {k n : ℕ} (m : Fin k → ℕ)
    [NeZero (∏ i, m i)] (a : Fin k → Fin n → ℤ) (b : Fin k → ℤ) :
    (∃ x : Fin n → ℤ, ∀ i, (∑ j, a i j * x j : ℤ) ≡ b i [ZMOD m i]) ↔
      (linearCongSysFinset m a b).Nonempty := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨fun j ↦ (x j : ZMod (∏ i, m i)), (mem_linearCongSysFinset_intCast m a b x).mpr hx⟩
  · rintro ⟨x, hx⟩
    refine ⟨fun j ↦ ((x j).val : ℤ), (mem_linearCongSysFinset_intCast m a b _).mp ?_⟩
    simpa [ZMod.natCast_zmod_val] using hx

/-- Chinese Remainder Theorem for pairwise coprime positive moduli `m : Fin k → ℕ`. -/
theorem exists_crt_of_pairwise_coprime {k : ℕ} (m : Fin k → ℕ) (hm : ∀ i, 0 < m i)
    (hcop : Pairwise (Nat.Coprime on m)) (b : Fin k → ℤ) :
    ∃ x : ℤ, (∀ i, x ≡ b i [ZMOD m i]) ∧
      ∀ y : ℤ, (∀ i, y ≡ b i [ZMOD m i]) → y ≡ x [ZMOD (∏ i, m i)] := by
  have hM_pos : 0 < ∏ i, m i := Finset.prod_pos fun i _ ↦ hm i
  have : NeZero (∏ i, m i) := ⟨hM_pos.ne'⟩
  let e := ZMod.prodEquivPi m hcop
  let z : ZMod (∏ i, m i) := e.symm fun i ↦ (b i : ZMod (m i))
  refine ⟨(z.val : ℤ), ?_, ?_⟩
  · intro i
    have hi := congrFun (e.apply_symm_apply fun i ↦ (b i : ZMod (m i))) i
    rw [ZMod.prodEquivPi_apply, ZMod.castHom_apply, ZMod.cast_eq_val] at hi
    rw [← ZMod.intCast_eq_intCast_iff]; simpa using hi
  · intro y hy
    rw [← Nat.cast_prod, ← ZMod.intCast_eq_intCast_iff]
    apply e.injective
    funext i
    rw [ZMod.prodEquivPi_apply, ZMod.prodEquivPi_apply, map_intCast,
      (ZMod.intCast_eq_intCast_iff y (b i) (m i)).mpr (hy i), Int.cast_natCast,
      ZMod.natCast_zmod_val, ← ZMod.prodEquivPi_apply m hcop z i]
    exact (congrFun (e.apply_symm_apply fun r ↦ (b r : ZMod (m r))) i).symm

private lemma gcd_prod_of_pairwise_coprime {ι : Type*} (s : Finset ι) (m : ι → ℕ)
    (hcop : Pairwise (Nat.Coprime on m)) (x : ℤ) :
    Int.gcd x ((∏ i ∈ s, m i : ℕ) : ℤ) = ∏ i ∈ s, Int.gcd x (m i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hcop_prod : (m a).Coprime (∏ i ∈ s, m i) :=
      Nat.Coprime.prod_right fun i hi ↦ hcop (fun h ↦ ha (h ▸ hi))
    have hma : Nat.gcd x.natAbs (m a) = Int.gcd x (m a) := by
      rw [Int.gcd_def, Int.natAbs_natCast]
    have hs : Nat.gcd x.natAbs (∏ i ∈ s, m i) = Int.gcd x ((∏ i ∈ s, m i : ℕ) : ℤ) := by
      rw [Int.gcd_def, Int.natAbs_natCast]
    rw [Int.gcd_def, Int.natAbs_natCast, hcop_prod.gcd_mul x.natAbs, hma, hs, ih]

private lemma eq_of_gcd_prod_eq {k : ℕ} {m t : Fin k → ℕ} (hcop : Pairwise (Nat.Coprime on m))
    (ht : ∀ i, t i ∣ m i) (u : ℕ) (hu : Nat.gcd u (∏ i, m i) = ∏ i, t i) (i : Fin k) :
    Nat.gcd u (m i) = t i := by
  classical
  have hprod : ∏ r, Nat.gcd u (m r) = ∏ r, t r := by
    have h1 := gcd_prod_of_pairwise_coprime Finset.univ m hcop (u : ℤ)
    rw [Int.gcd_natCast_natCast] at h1
    simpa [Int.gcd_natCast_natCast] using h1.symm.trans hu
  have hsplit : Nat.gcd u (m i) * ∏ r ∈ Finset.univ.erase i, Nat.gcd u (m r) =
      t i * ∏ r ∈ Finset.univ.erase i, t r := by
    rwa [Finset.mul_prod_erase Finset.univ (fun r ↦ Nat.gcd u (m r)) (Finset.mem_univ i),
      Finset.mul_prod_erase Finset.univ t (Finset.mem_univ i)]
  have hcop1 : (Nat.gcd u (m i)).Coprime (∏ r ∈ Finset.univ.erase i, t r) :=
    Nat.Coprime.prod_right fun r hr ↦
      (hcop (Finset.ne_of_mem_erase hr).symm).coprime_dvd_left (Nat.gcd_dvd_right u (m i))
        |>.coprime_dvd_right (ht r)
  have hcop2 : (t i).Coprime (∏ r ∈ Finset.univ.erase i, Nat.gcd u (m r)) :=
    Nat.Coprime.prod_right fun r hr ↦
      (hcop (Finset.ne_of_mem_erase hr).symm).coprime_dvd_left (ht i)
        |>.coprime_dvd_right (Nat.gcd_dvd_right u (m r))
  exact Nat.dvd_antisymm
    (hcop1.dvd_of_dvd_mul_right ⟨∏ r ∈ Finset.univ.erase i, Nat.gcd u (m r), hsplit.symm⟩)
    (hcop2.dvd_of_dvd_mul_right ⟨∏ r ∈ Finset.univ.erase i, t r, hsplit⟩)

private lemma mem_linearCongSysFinset_iff_sum_crt {k n : ℕ} (m : Fin k → ℕ) [NeZero (∏ i, m i)]
    (hcop : Pairwise (Nat.Coprime on m)) (a : Fin k → Fin n → ℤ) (b : Fin k → ℤ)
    {a_crt : Fin n → ℤ} (ha : ∀ j i, a_crt j ≡ a i j [ZMOD m i])
    {b_crt : ℤ} (hb : ∀ i, (b_crt : ZMod (m i)) = (b i : ZMod (m i)))
    (x : Fin n → ZMod (∏ i, m i)) :
    x ∈ linearCongSysFinset m a b ↔
      ∑ j, (a_crt j : ZMod (∏ i, m i)) * x j = (b_crt : ZMod (∏ i, m i)) := by
  rw [mem_linearCongSysFinset]
  let e := ZMod.prodEquivPi m hcop
  have hcast_eq : ∀ i j, ((a_crt j : ZMod (m i)) * ((x j).val : ZMod (m i))) =
      ((a i j : ZMod (m i)) * ((x j).val : ZMod (m i))) := fun i j ↦ by
    rw [(ZMod.intCast_eq_intCast_iff _ _ (m i)).mpr (ha j i)]
  have hi_eval : ∀ i, e (∑ j, (a_crt j : ZMod (∏ r, m r)) * x j) i =
      ((∑ j, a i j * (x j).val : ℤ) : ZMod (m i)) := fun i ↦ by
    rw [ZMod.prodEquivPi_apply, map_sum]
    simp_rw [map_mul, map_intCast, ZMod.castHom_apply, ZMod.cast_eq_val, hcast_eq i]
    push_cast; rfl
  have hb_eval : ∀ i, e (b_crt : ZMod (∏ r, m r)) i = (b i : ZMod (m i)) := fun i ↦ by
    rw [ZMod.prodEquivPi_apply, map_intCast, hb i]
  constructor
  · intro hx
    apply e.injective
    funext i
    rw [hi_eval i, hb_eval i, hx i]
  · intro hsum i
    have hi := congrFun (congrArg e hsum) i
    rwa [hi_eval i, hb_eval i] at hi

private lemma card_mul_eq_zmod {M : ℕ} [NeZero M] (a : ℤ) (y : ZMod M) :
    ((Finset.univ : Finset (ZMod M)).filter fun x ↦ (a : ZMod M) * x = y).card =
      if Int.gcd a M ∣ y.val then Int.gcd a M else 0 := by
  have hM_pos : 0 < M := NeZero.pos M
  set D := Int.gcd a M
  have hDM : D ∣ M := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right a M)
  have hD_pos : 0 < D := Nat.pos_of_dvd_of_pos hDM hM_pos
  have hDa : (D : ℤ) ∣ a := Int.gcd_dvd_left a M
  set M' := M / D
  have hM'_pos : 0 < M' := Nat.div_pos (Nat.le_of_dvd hM_pos hDM) hD_pos
  have : NeZero M' := ⟨hM'_pos.ne'⟩
  have hM_eq : M = D * M' := (Nat.mul_div_cancel' hDM).symm
  have hgcd_a' : Int.gcd (a / (D : ℤ)) M' = 1 := by
    have h1 : Int.gcd ((D : ℤ) * (a / D)) ((D : ℤ) * (M' : ℤ)) = D * Int.gcd (a / D) M' := by
      rw [Int.gcd_mul_left, Int.natAbs_natCast]
    rw [Int.mul_ediv_cancel' hDa, ← Nat.cast_mul, ← hM_eq] at h1
    exact Nat.eq_of_mul_eq_mul_left hD_pos (h1.symm.trans (mul_one D).symm)
  by_cases hDy : D ∣ y.val
  · rw [ite_eq_left hDy]
    have hDy_int : (D : ℤ) ∣ (y.val : ℤ) := Int.natCast_dvd_natCast.mpr hDy
    have hred := zmod_mul_eq_iff_cast_eq (d := D) (m' := M') hD_pos hDa hDy_int hgcd_a'
    set u₀ : (ZMod M')ˣ := ZMod.unitOfIsCoprime (a / D)
      (Int.isCoprime_iff_gcd_eq_one.mpr (Int.gcd_comm (a / D) M' ▸ hgcd_a'))
    let c : ZMod M' := (u₀⁻¹ : (ZMod M')ˣ) * (((y.val : ℤ) / D : ℤ) : ZMod M')
    have hmem_iff : ∀ x : ZMod M, (a : ZMod M) * x = y ↔ (x.val : ZMod M') = c := fun x ↦ by
      have hx := hred x.val
      have hsame : ((a : ZMod M) * x = y) ↔
          ((a : ZMod (D * M')) * (x.val : ZMod (D * M')) = ((y.val : ℤ) : ZMod (D * M'))) := by
        have h1 : ((a : ZMod M) * x = y) ↔ (a * (x.val : ℤ) ≡ (y.val : ℤ) [ZMOD M]) := by
          rw [← ZMod.intCast_eq_intCast_iff]; simp
        have h2 : ((a : ZMod (D * M')) * (x.val : ZMod (D * M')) = ((y.val : ℤ) : ZMod (D * M'))) ↔
            (a * (x.val : ℤ) ≡ (y.val : ℤ) [ZMOD (D * M' : ℕ)]) := by
          rw [← ZMod.intCast_eq_intCast_iff]; simp
        rw [h1, h2]
        exact iff_of_eq (congrArg (fun k : ℕ ↦ a * (x.val : ℤ) ≡ (y.val : ℤ) [ZMOD (k : ℤ)]) hM_eq)
      exact hsame.trans hx
    rw [Finset.filter_congr (fun x _ ↦ hmem_iff x), ← Fintype.card_coe]
    trans Fintype.card (Fin D)
    · refine Fintype.card_congr ?_
      refine
        { toFun := fun x ↦ ⟨x.1.val / M', ?_⟩
          invFun := fun q ↦ ⟨((c.val + q.1 * M' : ℕ) : ZMod M), ?_⟩
          left_inv := ?_
          right_inv := ?_ }
      · rw [Nat.div_lt_iff_lt_mul hM'_pos]; simpa [mul_comm, hM_eq] using x.1.val_lt
      · have hlt : c.val + q.1 * M' < M := by
          calc c.val + q.1 * M' < M' + q.1 * M' := Nat.add_lt_add_right c.val_lt _
            _ = (q.1 + 1) * M' := by ring
            _ ≤ D * M' := Nat.mul_le_mul_right M' q.2
            _ = M := hM_eq.symm
        rw [Finset.mem_filter, ZMod.val_natCast_of_lt hlt]
        refine ⟨Finset.mem_univ _, ?_⟩
        push_cast; simp
      · intro x
        ext1; apply ZMod.val_injective
        have hmod_c : (x.1.val : ZMod M') = (c.val : ZMod M') := by
          simpa [ZMod.natCast_zmod_val] using (Finset.mem_filter.mp x.2).2
        have hmod_eq : x.1.val % M' = c.val := by
          have := (ZMod.natCast_eq_natCast_iff x.1.val c.val M').mp hmod_c
          rwa [Nat.ModEq, Nat.mod_eq_of_lt c.val_lt] at this
        have hlt : c.val + x.1.val / M' * M' < M := by
          rw [← hmod_eq, mul_comm, Nat.mod_add_div]; exact x.1.val_lt
        change (((c.val + x.1.val / M' * M' : ℕ) : ZMod M)).val = x.1.val
        rw [ZMod.val_natCast_of_lt hlt, ← hmod_eq, mul_comm, Nat.mod_add_div]
      · intro q
        ext
        have hlt : c.val + q.1 * M' < M := by
          calc c.val + q.1 * M' < M' + q.1 * M' := Nat.add_lt_add_right c.val_lt _
            _ = (q.1 + 1) * M' := by ring
            _ ≤ D * M' := Nat.mul_le_mul_right M' q.2
            _ = M := hM_eq.symm
        change (((c.val + q.1 * M' : ℕ) : ZMod M)).val / M' = q.1
        rw [ZMod.val_natCast_of_lt hlt, Nat.add_mul_div_right _ _ hM'_pos,
          Nat.div_eq_of_lt c.val_lt, zero_add]
    · exact Fintype.card_fin D
  · rw [ite_eq_right hDy, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ hax
    apply hDy
    have hm_dvd : (M : ℤ) ∣ a * (x.val : ℤ) - (y.val : ℤ) := by
      rw [← Int.modEq_iff_dvd, ← ZMod.intCast_eq_intCast_iff]
      simpa [ZMod.natCast_zmod_val] using hax.symm
    have h1 : (D : ℤ) ∣ a * (x.val : ℤ) - (y.val : ℤ) :=
      dvd_trans (Int.natCast_dvd_natCast.mpr hDM) hm_dvd
    have h2 : (D : ℤ) ∣ a * (x.val : ℤ) := dvd_mul_of_dvd_left hDa _
    exact Int.natCast_dvd_natCast.mp (by simpa using dvd_sub h2 h1)

private lemma linearCongSysFinset_card_eq_sum_restricted {k n : ℕ} (m : Fin k → ℕ)
    [NeZero (∏ i, m i)] (hcop : Pairwise (Nat.Coprime on m)) (a : Fin k → Fin n → ℤ)
    (b : Fin k → ℤ) {b_crt : ℤ} (hb : ∀ i, (b_crt : ZMod (m i)) = (b i : ZMod (m i))) :
    (linearCongSysFinset m a b).card =
      (∏ j, ∏ i, Int.gcd (a i j) (m i)) *
        ∑ t ∈ Fintype.piFinset (fun j ↦ ((∏ i, m i) / ∏ i, Int.gcd (a i j) (m i)).divisors),
          restrictedSumSolCount (∏ i, m i) b_crt
            (fun j ↦ (∏ i, Int.gcd (a i j) (m i)) * t j) := by
  classical
  have hm : ∀ i, 0 < m i := pos_of_neZero_prod
  set M := ∏ i, m i
  let a_crt : Fin n → ℤ := fun j ↦
    (exists_crt_of_pairwise_coprime m hm hcop (fun i ↦ a i j)).choose
  have ha_crt : ∀ j i, a_crt j ≡ a i j [ZMOD m i] := fun j ↦
    (exists_crt_of_pairwise_coprime m hm hcop (fun i ↦ a i j)).choose_spec.1
  have hD_eq : ∀ j, Int.gcd (a_crt j) M = ∏ i, Int.gcd (a i j) (m i) := fun j ↦ by
    change Int.gcd (a_crt j) ((∏ i, m i : ℕ) : ℤ) = _
    rw [gcd_prod_of_pairwise_coprime Finset.univ m hcop (a_crt j)]
    exact Finset.prod_congr rfl fun i _ ↦ int_gcd_eq_of_modEq (ha_crt j i)
  let Φ : (Fin n → ZMod M) → (Fin n → ZMod M) := fun x j ↦ (a_crt j : ZMod M) * x j
  have hsys_iff := fun x ↦ mem_linearCongSysFinset_iff_sum_crt m hcop a b ha_crt hb x
  let D : Fin n → ℕ := fun j ↦ ∏ i, Int.gcd (a i j) (m i)
  have hDM : ∀ j, D j ∣ M := fun j ↦ Finset.prod_dvd_prod_of_dvd _ _
    fun i _ ↦ Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right (a i j) (m i))
  have hD_pos : ∀ j, 0 < D j := fun j ↦ Finset.prod_pos fun i _ ↦ Nat.gcd_pos_of_pos_right _ (hm i)
  let Y : Finset (Fin n → ZMod M) :=
    Finset.univ.filter fun y ↦ (∑ j, y j) = (b_crt : ZMod M) ∧ ∀ j, D j ∣ (y j).val
  have hmaps : ∀ x ∈ linearCongSysFinset m a b, Φ x ∈ Y := by
    intro x hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hsys_iff x).mp hx, fun j ↦ ?_⟩
    have hDa : (D j : ℤ) ∣ a_crt j := by
      dsimp only [D]; rw [← hD_eq j]; exact Int.gcd_dvd_left _ _
    have hm_dvd : (M : ℤ) ∣ a_crt j * ((x j).val : ℤ) - ((Φ x j).val : ℤ) := by
      rw [← Int.modEq_iff_dvd, ← ZMod.intCast_eq_intCast_iff]
      simp [Φ]
    have hD_dvd_phi : (D j : ℤ) ∣ ((Φ x j).val : ℤ) := by
      simpa using dvd_sub (dvd_mul_of_dvd_left hDa ((x j).val : ℤ))
        (dvd_trans (Int.natCast_dvd_natCast.mpr (hDM j)) hm_dvd)
    exact Int.natCast_dvd_natCast.mp hD_dvd_phi
  have hfiber_card : ∀ y ∈ Y,
      ((linearCongSysFinset m a b).filter fun x ↦ Φ x = y).card = ∏ j, D j := by
    intro y hy
    rw [Finset.mem_filter] at hy
    have hfilt : (linearCongSysFinset m a b).filter (fun x ↦ Φ x = y) =
        Fintype.piFinset (fun j ↦ (Finset.univ : Finset (ZMod M)).filter
          fun xj ↦ (a_crt j : ZMod M) * xj = y j) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, hsys_iff]
      refine ⟨fun ⟨_, hΦ⟩ j ↦ congrFun hΦ j, fun hΦ ↦ ⟨?_, funext hΦ⟩⟩
      change ∑ j, Φ x j = (b_crt : ZMod M)
      rw [funext hΦ]
      exact hy.2.1
    rw [hfilt, Fintype.card_piFinset]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hD_dvd_y : Int.gcd (a_crt j) M ∣ (y j).val := by
      have hyj := hy.2.2 j
      dsimp only [D] at hyj
      rwa [← hD_eq j] at hyj
    rw [card_mul_eq_zmod (a_crt j) (y j), ite_eq_left hD_dvd_y, hD_eq j]
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hfiber_card,
    Finset.sum_const, smul_eq_mul, mul_comm]
  congr 1
  have hpart :
      Y = (Fintype.piFinset (fun j ↦ (M / D j).divisors)).biUnion
        (fun t ↦ restrictedSumSolFinset M b_crt (fun j ↦ D j * t j)) := by
    ext y
    simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Fintype.mem_piFinset, mem_restrictedSumSolFinset, Nat.mem_divisors]
    constructor
    · rintro ⟨hsum, hD⟩
      have hquot_ne : ∀ j, M / D j ≠ 0 := fun j ↦
        (Nat.div_pos (Nat.le_of_dvd (NeZero.pos M) (hDM j)) (hD_pos j)).ne'
      refine ⟨fun j ↦ Nat.gcd (y j).val M / D j, fun j ↦ ?_, hsum, fun j ↦ ?_⟩
      · have hDg := Nat.dvd_gcd (hD j) (hDM j)
        exact ⟨Nat.div_dvd_div hDg (Nat.gcd_dvd_right _ _), hquot_ne j⟩
      · exact (Nat.mul_div_cancel' (Nat.dvd_gcd (hD j) (hDM j))).symm
    · rintro ⟨t, _, hsum, hgcd⟩
      exact ⟨hsum, fun j ↦ dvd_trans (dvd_mul_right _ _) (hgcd j ▸ Nat.gcd_dvd_left _ _)⟩
  have hdisj : Set.PairwiseDisjoint
      (Fintype.piFinset (fun j ↦ (M / D j).divisors) : Set (Fin n → ℕ))
      (fun t ↦ restrictedSumSolFinset M b_crt (fun j ↦ D j * t j)) := by
    intro t₁ _ t₂ _ hne
    rw [onFun, Finset.disjoint_left]
    intro y hy₁ hy₂
    rw [mem_restrictedSumSolFinset] at hy₁ hy₂
    exact hne (funext fun j ↦ Nat.eq_of_mul_eq_mul_left (hD_pos j) ((hy₁.2 j).symm.trans (hy₂.2 j)))
  rw [hpart, Finset.card_biUnion hdisj]
  rfl

/-- Unified solution-count formula for Theorem 2 (`M^(n-1) * ∏ ℓ i` when solvable, else `0`). -/
theorem card_linearCongSysFinset_eq_ite {k n : ℕ} (hn : 0 < n) (m : Fin k → ℕ)
    [NeZero (∏ i, m i)] (hcop : Pairwise (Nat.Coprime on m))
    (a : Fin k → Fin n → ℤ) (b : Fin k → ℤ) :
    (linearCongSysFinset m a b).card =
      if ∀ i, (Nat.gcd (Finset.univ.gcd fun j ↦ (a i j).natAbs) (m i) : ℤ) ∣ b i then
        (∏ i, m i) ^ (n - 1) *
          ∏ i, Nat.gcd (Finset.univ.gcd fun j ↦ (a i j).natAbs) (m i)
      else 0 := by
  have hm : ∀ i, 0 < m i := pos_of_neZero_prod
  set M := ∏ i, m i
  have hM_pos : 0 < M := NeZero.pos M
  let b_crt : ℤ := (exists_crt_of_pairwise_coprime m hm hcop b).choose
  have hb_crt_mod : ∀ i, b_crt ≡ b i [ZMOD m i] :=
    (exists_crt_of_pairwise_coprime m hm hcop b).choose_spec.1
  have hb_crt : ∀ i, (b_crt : ZMod (m i)) = (b i : ZMod (m i)) :=
    fun i ↦ (ZMod.intCast_eq_intCast_iff b_crt (b i) (m i)).mpr (hb_crt_mod i)
  let D : Fin n → ℕ := fun j ↦ ∏ i, Int.gcd (a i j) (m i)
  have hD_dvd : ∀ j, D j ∣ M := fun j ↦
    Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦
      Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right (a i j) (m i))
  have hD_pos : ∀ j, 0 < D j := fun j ↦ Finset.prod_pos fun i _ ↦ Nat.gcd_pos_of_pos_right _ (hm i)
  have hquot_pos : ∀ j, 0 < M / D j := fun j ↦
    Nat.div_pos (Nat.le_of_dvd hM_pos (hD_dvd j)) (hD_pos j)
  let ℓ : Fin k → ℕ := fun i ↦ Nat.gcd (Finset.univ.gcd fun j ↦ (a i j).natAbs) (m i)
  have hℓ_dvd : ∀ i, ℓ i ∣ m i := fun i ↦ Nat.gcd_dvd_right _ (m i)
  have hℓ_pos : ∀ i, 0 < ℓ i := fun i ↦ Nat.gcd_pos_of_pos_right _ (hm i)
  have hcond_iff : ((∏ i, ℓ i : ℕ) : ℤ) ∣ b_crt ↔ ∀ i, (ℓ i : ℤ) ∣ b i := by
    have hprod_dvd : ((∏ i, ℓ i : ℕ) : ℤ) ∣ b_crt ↔ ∀ i, (ℓ i : ℤ) ∣ b_crt := by
      have hcop_ℓ : Pairwise (Nat.Coprime on ℓ) := fun i₁ i₂ hne ↦
        (hcop hne).coprime_dvd_left (hℓ_dvd i₁) |>.coprime_dvd_right (hℓ_dvd i₂)
      have hgcd_prod := gcd_prod_of_pairwise_coprime Finset.univ ℓ hcop_ℓ b_crt
      constructor
      · intro h i
        exact dvd_trans
          (Int.natCast_dvd_natCast.mpr (Finset.dvd_prod_of_mem ℓ (Finset.mem_univ i))) h
      · intro h
        have hgcd_eq : Int.gcd b_crt ((∏ i, ℓ i : ℕ) : ℤ) = ∏ i, ℓ i := by
          rw [hgcd_prod]
          exact Finset.prod_congr rfl fun i _ ↦
            Int.ofNat.inj (Int.gcd_eq_right (Int.natCast_nonneg _) (h i))
        have hdvd := Int.gcd_dvd_left b_crt ((∏ i, ℓ i : ℕ) : ℤ)
        rwa [hgcd_eq] at hdvd
    rw [hprod_dvd]
    refine forall_congr' fun i ↦ ?_
    have hbmod : (ℓ i : ℤ) ∣ b_crt - b i :=
      dvd_trans (Int.natCast_dvd_natCast.mpr (hℓ_dvd i)) (Int.modEq_iff_dvd.mp (hb_crt_mod i).symm)
    exact ⟨fun h ↦ by simpa using dvd_sub h hbmod, fun h ↦ by simpa using dvd_add h hbmod⟩
  have hC : ((linearCongSysFinset m a b).card : ℂ) =
      if ∀ i, (ℓ i : ℤ) ∣ b i then ((M ^ (n - 1) * ∏ i, ℓ i : ℕ) : ℂ) else 0 := by
    rw [linearCongSysFinset_card_eq_sum_restricted m hcop a b hb_crt]
    push_cast
    have hsum_eq :
        ∑ t ∈ Fintype.piFinset (fun j ↦ (M / D j).divisors),
          (restrictedSumSolCount M b_crt (fun j ↦ D j * t j) : ℂ) =
        ∑ u ∈ Fintype.piFinset (fun j ↦ (M / D j).divisors), twistedOrbicyclic M b_crt u := by
      refine Finset.sum_bij (fun t _ j ↦ (M / D j) / t j) ?_ ?_ ?_ ?_
      · intro t ht; rw [Fintype.mem_piFinset] at ht ⊢
        exact fun j ↦ div_mem_divisors_of_mem (ht j)
      · intro t₁ ht₁ t₂ ht₂ heq; rw [Fintype.mem_piFinset] at ht₁ ht₂
        funext j
        have h1 := Nat.mem_divisors.mp (ht₁ j); have h2 := Nat.mem_divisors.mp (ht₂ j)
        have hinv := congrArg ((M / D j) / ·) (congrFun heq j)
        rwa [Nat.div_div_self h1.1 h1.2, Nat.div_div_self h2.1 h2.2] at hinv
      · intro u hu; rw [Fintype.mem_piFinset] at hu
        refine ⟨fun j ↦ (M / D j) / u j, Fintype.mem_piFinset.mpr fun j ↦
          div_mem_divisors_of_mem (hu j), funext fun j ↦ ?_⟩
        have h1 := Nat.mem_divisors.mp (hu j); exact Nat.div_div_self h1.1 h1.2
      · intro t ht; rw [Fintype.mem_piFinset] at ht
        have hdiv : ∀ j, D j * t j ∣ M := fun j ↦
          (Nat.mul_dvd_mul_left (D j) (Nat.mem_divisors.mp (ht j)).1).trans
            (Nat.mul_div_cancel' (hD_dvd j)).dvd
        rw [restrictedSumSolCount_eq_ramanujan M b_crt hdiv, twistedOrbicyclic_apply]
        congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
        exact Finset.prod_congr rfl fun l _ ↦ by rw [← Nat.div_div_eq_div_mul]
    rw [hsum_eq]
    have hlcm_dvd : Finset.univ.lcm (fun j ↦ M / D j) ∣ M :=
      Finset.lcm_dvd fun j _ ↦ Nat.div_dvd_of_dvd (hD_dvd j)
    rw [sum_divisors_twistedOrbicyclic M b_crt hquot_pos hlcm_dvd, twistedOrbicyclicSum_apply]
    have hlcm_eq : Finset.univ.lcm (fun j ↦ M / D j) = M / ∏ i, ℓ i :=
      lcm_prod_div_prod_gcd m hm hcop a
    have hprod_ℓ_dvd : (∏ i, ℓ i) ∣ M := Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦ hℓ_dvd i
    have hprod_ℓ_pos : 0 < ∏ i, ℓ i := Finset.prod_pos fun i _ ↦ hℓ_pos i
    have hM_div_L : M / Finset.univ.lcm (fun j ↦ M / D j) = ∏ i, ℓ i := by
      rw [hlcm_eq]; exact Nat.div_div_self hprod_ℓ_dvd hM_pos.ne'
    rw [hM_div_L]
    by_cases hcond : ∀ i, (ℓ i : ℤ) ∣ b i
    · rw [ite_eq_left (hcond_iff.mpr hcond), ite_eq_left hcond]
      have hnum : (∏ j : Fin n, D j * (M / D j)) = M ^ n := by
        calc ∏ j : Fin n, D j * (M / D j) = ∏ _j : Fin n, M :=
              Finset.prod_congr rfl fun j _ ↦ Nat.mul_div_cancel' (hD_dvd j)
          _ = M ^ n := by simp
      have hL_ne : ((Finset.univ.lcm (fun j ↦ M / D j) : ℕ) : ℂ) ≠ 0 := by
        rw [hlcm_eq]
        exact Nat.cast_ne_zero.mpr (Nat.div_pos (Nat.le_of_dvd hM_pos hprod_ℓ_dvd) hprod_ℓ_pos).ne'
      have hL_mul : Finset.univ.lcm (fun j ↦ M / D j) * (M ^ (n - 1) * ∏ i, ℓ i) = M ^ n := by
        rw [hlcm_eq]; calc
          (M / ∏ i, ℓ i) * (M ^ (n - 1) * ∏ i, ℓ i)
              = ((M / ∏ i, ℓ i) * ∏ i, ℓ i) * M ^ (n - 1) := by ring
          _ = M * M ^ (n - 1) := by rw [Nat.div_mul_cancel hprod_ℓ_dvd]
          _ = M ^ n := by rw [← pow_succ', Nat.sub_add_cancel hn]
      have hL : (∏ j : Fin n, ∏ i, ((Int.gcd (a i j) (m i) : ℕ) : ℂ)) =
          ((∏ j : Fin n, D j : ℕ) : ℂ) := by dsimp only [D]; push_cast; rfl
      have hR : (M : ℂ) ^ (n - 1) * ∏ i, (ℓ i : ℂ) =
          ((M ^ (n - 1) * ∏ i, ℓ i : ℕ) : ℂ) := by push_cast; rfl
      rw [hL, hR, ← mul_div_assoc, ← Nat.cast_mul, ← Finset.prod_mul_distrib, hnum]
      exact (div_eq_iff hL_ne).mpr (by exact_mod_cast hL_mul.symm.trans (mul_comm _ _))
    · rw [ite_eq_right (mt hcond_iff.mp hcond), ite_eq_right hcond, mul_zero]
  apply Nat.cast_injective (R := ℂ)
  rw [hC]
  split_ifs <;> simp [M, ℓ]

/-- **Theorem 2 (solvability part)**: `linearCongSysFinset m a b` is nonempty if and only if
`gcd(a_{i1}, ..., a_{in}, m_i) ∣ b_i` for every `i`. -/
theorem linearCongSys_nonempty_iff {k n : ℕ} (hn : 0 < n) (m : Fin k → ℕ) [NeZero (∏ i, m i)]
    (hcop : Pairwise (Nat.Coprime on m)) (a : Fin k → Fin n → ℤ) (b : Fin k → ℤ) :
    (linearCongSysFinset m a b).Nonempty ↔
      ∀ i, (Nat.gcd (Finset.univ.gcd fun j ↦ (a i j).natAbs) (m i) : ℤ) ∣ b i := by
  rw [← Finset.card_pos, card_linearCongSysFinset_eq_ite hn m hcop a b]
  have hm : ∀ i, 0 < m i := pos_of_neZero_prod
  have hpos : 0 < (∏ i, m i) ^ (n - 1) *
      ∏ i, Nat.gcd (Finset.univ.gcd fun j ↦ (a i j).natAbs) (m i) :=
    Nat.mul_pos (pow_pos (NeZero.pos _) _)
      (Finset.prod_pos fun i _ ↦ Nat.gcd_pos_of_pos_right _ (hm i))
  split_ifs with h <;> simp [h, hpos]

/-- **Theorem 2 (exact count)**: when solvable, `linearCongSysFinset m a b` has cardinality
`M ^ (n - 1) * ∏ i, gcd(a_{i1}, ..., a_{in}, m_i)`. -/
theorem card_linearCongSysFinset {k n : ℕ} (hn : 0 < n) (m : Fin k → ℕ) [NeZero (∏ i, m i)]
    (hcop : Pairwise (Nat.Coprime on m)) (a : Fin k → Fin n → ℤ) (b : Fin k → ℤ)
    (hb : ∀ i, (Nat.gcd (Finset.univ.gcd fun j ↦ (a i j).natAbs) (m i) : ℤ) ∣ b i) :
    (linearCongSysFinset m a b).card =
      (∏ i, m i) ^ (n - 1) * ∏ i, Nat.gcd (Finset.univ.gcd fun j ↦ (a i j).natAbs) (m i) := by
  rw [card_linearCongSysFinset_eq_ite hn m hcop a b, ite_eq_left hb]

/-- **Theorem 1**: a system of linear congruences with pairwise coprime positive moduli `m` has
an integer solution if and only if `gcd(a_{i1}, ..., a_{in}, m_i) ∣ b_i` for every `i`. -/
theorem exists_int_linearCongSys_iff {k n : ℕ} (hn : 0 < n) (m : Fin k → ℕ)
    (hm : ∀ i, 0 < m i) (hcop : Pairwise (Nat.Coprime on m)) (a : Fin k → Fin n → ℤ)
    (b : Fin k → ℤ) :
    (∃ x : Fin n → ℤ, ∀ i, (∑ j, a i j * x j : ℤ) ≡ b i [ZMOD m i]) ↔
      ∀ i, ((Nat.gcd (Finset.univ.gcd fun j ↦ (a i j).natAbs) (m i) : ℕ) : ℤ) ∣ b i := by
  have : NeZero (∏ i, m i) := ⟨(Finset.prod_pos fun i _ ↦ hm i).ne'⟩
  rw [exists_int_sol_iff_linearCongSysFinset_nonempty, linearCongSys_nonempty_iff hn m hcop]

/-- **Theorem 3**: exact formula for the number of solutions to a system of linear congruences
with pairwise coprime moduli `m` and gcd restrictions `(x_j, m_i) = t_{ij}`. -/
theorem card_restrictedLinearCongSysFinset {k n : ℕ} (m : Fin k → ℕ) [NeZero (∏ i, m i)]
    (hcop : Pairwise (Nat.Coprime on m)) (a : Fin k → Fin n → ℤ) (b : Fin k → ℤ)
    {t : Fin k → Fin n → ℕ} (ht : ∀ i j, t i j ∣ m i) {b_crt : ℤ}
    (hb : ∀ i, (b_crt : ZMod (m i)) = (b i : ZMod (m i))) :
    ((restrictedLinearCongSysFinset m a b t).card : ℂ) =
      ((∏ i, m i : ℕ) : ℂ)⁻¹ *
        (∏ j : Fin n, (((∏ i, m i) / ∏ i, t i j).totient : ℂ) /
          (((∏ i, m i) / ((∏ i, t i j) * ∏ i, Int.gcd (a i j) ((m i / t i j : ℕ) : ℤ))).totient :
            ℂ)) *
        ∑ d ∈ (∏ i, m i).divisors, (ZMod.intRamanujanSum d b_crt : ℂ) *
          ∏ l : Fin n, (ZMod.intRamanujanSum
            ((∏ i, m i) / ((∏ i, t i l) * ∏ i, Int.gcd (a i l) ((m i / t i l : ℕ) : ℤ)))
            (((∏ i, m i) / d : ℕ) : ℤ) : ℂ) := by
  classical
  have hm : ∀ i, 0 < m i := pos_of_neZero_prod
  set M := ∏ i, m i
  have hM_pos : 0 < M := NeZero.pos M
  let T : Fin n → ℕ := fun j ↦ ∏ i, t i j
  let d : Fin k → Fin n → ℕ := fun i j ↦ Int.gcd (a i j) ((m i / t i j : ℕ) : ℤ)
  let D : Fin n → ℕ := fun j ↦ ∏ i, d i j
  have ht_pos : ∀ i j, 0 < t i j := fun i j ↦ Nat.pos_of_dvd_of_pos (ht i j) (hm i)
  have hT_dvd : ∀ j, T j ∣ M := fun j ↦ Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦ ht i j
  have hT_pos : ∀ j, 0 < T j := fun j ↦ Finset.prod_pos fun i _ ↦ ht_pos i j
  have htd_dvd : ∀ i j, t i j * d i j ∣ m i := fun i j ↦
    (Nat.mul_dvd_mul_left (t i j) (Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right _ _))).trans
      (Nat.mul_div_cancel' (ht i j)).dvd
  have hTD_dvd : ∀ j, T j * D j ∣ M := fun j ↦ by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦ htd_dvd i j
  have hTD_pos : ∀ j, 0 < T j * D j := fun j ↦ Nat.pos_of_dvd_of_pos (hTD_dvd j) hM_pos
  let a_crt : Fin n → ℤ := fun j ↦
    (exists_crt_of_pairwise_coprime m hm hcop (fun i ↦ a i j)).choose
  have ha_crt : ∀ j i, a_crt j ≡ a i j [ZMOD m i] := fun j ↦
    (exists_crt_of_pairwise_coprime m hm hcop (fun i ↦ a i j)).choose_spec.1
  have ha_gcd : ∀ j, Int.gcd (a_crt j) ((M / T j : ℕ) : ℤ) = D j := fun j ↦ by
    have hquot : M / T j = ∏ i, (m i / t i j) :=
      prod_div_prod Finset.univ m (fun i ↦ t i j) (fun i _ ↦ ht i j)
    have hcop_q : Pairwise (Nat.Coprime on fun i ↦ m i / t i j) := fun i₁ i₂ hne ↦
      (hcop hne).coprime_dvd_left (Nat.div_dvd_of_dvd (ht i₁ j))
        |>.coprime_dvd_right (Nat.div_dvd_of_dvd (ht i₂ j))
    rw [hquot, gcd_prod_of_pairwise_coprime Finset.univ (fun i ↦ m i / t i j) hcop_q (a_crt j)]
    exact Finset.prod_congr rfl fun i _ ↦
      int_gcd_eq_of_modEq ((ha_crt j i).of_dvd (Int.ofNat_dvd.mpr (Nat.div_dvd_of_dvd (ht i j))))
  let Φ : (Fin n → ZMod M) → (Fin n → ZMod M) := fun x j ↦ (a_crt j : ZMod M) * x j
  have hsys_iff := fun x ↦ mem_linearCongSysFinset_iff_sum_crt m hcop a b ha_crt hb x
  have hgcd_x_iff : ∀ (x : Fin n → ZMod M) (j : Fin n),
      (∀ i, Int.gcd ((x j).val : ℤ) (m i) = t i j) ↔ Nat.gcd (x j).val M = T j := by
    intro x j
    constructor
    · intro hx
      change Nat.gcd (x j).val (∏ i, m i) = ∏ i, t i j
      have h1 := gcd_prod_of_pairwise_coprime Finset.univ m hcop ((x j).val : ℤ)
      rw [Int.gcd_natCast_natCast] at h1
      simp only [Int.gcd_natCast_natCast] at hx
      rw [h1]; exact Finset.prod_congr rfl fun i _ ↦ hx i
    · intro hx i
      rw [Int.gcd_natCast_natCast]
      exact eq_of_gcd_prod_eq hcop (fun r ↦ ht r j) (x j).val hx i
  have hmaps : ∀ x ∈ restrictedLinearCongSysFinset m a b t,
      Φ x ∈ restrictedSumSolFinset M b_crt (fun j ↦ T j * D j) := by
    intro x hx
    rw [mem_restrictedLinearCongSysFinset, hsys_iff] at hx
    rw [mem_restrictedSumSolFinset]
    refine ⟨hx.1, fun j ↦ ?_⟩
    have h1 := gcd_prod_of_pairwise_coprime Finset.univ m hcop ((Φ x j).val : ℤ)
    change Int.gcd ((Φ x j).val : ℤ) (M : ℤ) = ∏ i, Int.gcd ((Φ x j).val : ℤ) (m i) at h1
    rw [← Int.gcd_natCast_natCast, h1, show T j * D j = ∏ i, (t i j * d i j) from
      (Finset.prod_mul_distrib).symm]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hmod_Φ : ((Φ x j).val : ℤ) ≡ a i j * ((x j).val : ℤ) [ZMOD m i] := by
      have hM : (((Φ x j).val : ℤ) : ZMod M) = ((a_crt j * ((x j).val : ℤ) : ℤ) : ZMod M) := by
        simp [Φ]
      exact (((ZMod.intCast_eq_intCast_iff _ _ M).mp hM).of_dvd
        (Int.ofNat_dvd.mpr (Finset.dvd_prod_of_mem m (Finset.mem_univ i)))).trans
        ((ha_crt j i).mul_right _)
    rw [int_gcd_eq_of_modEq hmod_Φ]
    have hxi : Nat.gcd (x j).val (m i) = t i j := by
      rw [← Int.gcd_natCast_natCast]; exact hx.2 i j
    have htx : t i j ∣ (x j).val := hxi ▸ Nat.gcd_dvd_left (x j).val (m i)
    set u := (x j).val / t i j
    have hcop_u : Nat.Coprime u (m i / t i j) := by
      apply Nat.eq_of_mul_eq_mul_left (ht_pos i j)
      rw [← Nat.gcd_mul_left, Nat.mul_div_cancel' htx, Nat.mul_div_cancel' (ht i j), hxi, mul_one]
    have hx_eq : ((x j).val : ℤ) = (t i j : ℤ) * (u : ℤ) := by
      exact_mod_cast (Nat.mul_div_cancel' htx).symm
    have hm_eq : (m i : ℤ) = (t i j : ℤ) * ((m i / t i j : ℕ) : ℤ) := by
      exact_mod_cast (Nat.mul_div_cancel' (ht i j)).symm
    rw [hx_eq, hm_eq, ← mul_assoc, mul_comm (a i j) (t i j : ℤ), mul_assoc,
      Int.gcd_mul_left, Int.natAbs_natCast, int_gcd_mul_right_of_coprime hcop_u]
  have hfiber_card : ∀ y ∈ restrictedSumSolFinset M b_crt (fun j ↦ T j * D j),
      ((restrictedLinearCongSysFinset m a b t).filter fun x ↦ Φ x = y).card =
        ∏ j, ((M / T j).totient / (M / (T j * D j)).totient) := by
    intro y hy
    rw [mem_restrictedSumSolFinset] at hy
    have hfilt : (restrictedLinearCongSysFinset m a b t).filter (fun x ↦ Φ x = y) =
        Fintype.piFinset (fun j ↦ singleCongResFinset M (a_crt j) ((y j).val : ℤ) (T j)) := by
      ext x
      simp only [Finset.mem_filter, mem_restrictedLinearCongSysFinset, hsys_iff,
        Fintype.mem_piFinset, mem_singleCongResFinset]
      constructor
      · rintro ⟨⟨_, hgcd⟩, hΦ⟩ j
        refine ⟨?_, (hgcd_x_iff x j).mp (fun i ↦ hgcd i j)⟩
        simpa [Φ, ZMod.natCast_zmod_val] using congrFun hΦ j
      · intro h
        have hΦ : Φ x = y := funext fun j ↦ by
          simpa [Φ, ZMod.natCast_zmod_val] using (h j).1
        have hsum : ∑ j, (a_crt j : ZMod M) * x j = (b_crt : ZMod M) := by
          change ∑ j, Φ x j = (b_crt : ZMod M)
          rw [hΦ]
          exact hy.1
        exact ⟨⟨hsum, fun i j ↦ (hgcd_x_iff x j).mpr (h j).2 i⟩, hΦ⟩
    rw [hfilt, Fintype.card_piFinset]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    change singleCongResCount M (a_crt j) ((y j).val : ℤ) (T j) =
      (M / T j).totient / (M / (T j * D j)).totient
    have hTy_dvd : (T j : ℤ) ∣ Int.gcd ((y j).val : ℤ) M := by
      rw [Int.gcd_natCast_natCast, hy.2 j]
      exact Int.natCast_dvd_natCast.mpr (dvd_mul_right (T j) (D j))
    have hTy_gcd : Int.gcd (a_crt j) ((M / T j : ℕ) : ℤ) =
        Int.gcd (((y j).val : ℤ) / (T j : ℤ)) ((M / T j : ℕ) : ℤ) := by
      rw [ha_gcd j]
      have hT_y : T j ∣ (y j).val :=
        dvd_trans (dvd_mul_right _ _) (hy.2 j ▸ Nat.gcd_dvd_left (y j).val M)
      rw [← Int.natCast_ediv (y j).val (T j), Int.gcd_natCast_natCast]
      apply Nat.eq_of_mul_eq_mul_left (hT_pos j)
      rw [← Nat.gcd_mul_left, Nat.mul_div_cancel' hT_y, Nat.mul_div_cancel' (hT_dvd j), hy.2 j]
    rw [singleCongResCount_eq M hTy_dvd hTy_gcd, ha_gcd j]
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hfiber_card,
    Finset.sum_const, smul_eq_mul, mul_comm, ← restrictedSumSolCount_eq_card,
    Nat.cast_mul, Nat.cast_prod]
  have hprod_tot :
      (∏ j : Fin n, (((M / T j).totient / (M / (T j * D j)).totient : ℕ) : ℂ)) =
        ∏ j : Fin n, ((M / T j).totient : ℂ) / ((M / (T j * D j)).totient : ℂ) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hdiv_dvd : M / (T j * D j) ∣ M / T j := by
      rw [← Nat.div_div_eq_div_mul]
      exact Nat.div_dvd_of_dvd (Int.natCast_dvd_natCast.mp (ha_gcd j ▸ Int.gcd_dvd_right _ _))
    have hpos_div : 0 < M / (T j * D j) :=
      Nat.div_pos (Nat.le_of_dvd hM_pos (hTD_dvd j)) (hTD_pos j)
    exact Nat.cast_div (Nat.totient_dvd_of_dvd hdiv_dvd)
      (Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hpos_div).ne')
  rw [hprod_tot, restrictedSumSolCount_eq_divisor_sum M b_crt hTD_dvd]
  dsimp only [T, D, d]
  ring

end Papers.arxiv_2403_01914
