module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Greg Martin, Chau Nguyen, "The least
   primary factor of the multiplicative group", arXiv:2403.02548v1,
   https://arxiv.org/abs/2403.02548v1. Copyright © 2024 Greg Martin, Chau Nguyen (retained under
   CC BY 4.0: https://creativecommons.org/licenses/by/4.0/), provided as-is without warranties
   (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.PrimeCounting
public import PaperLib.NumberTheory.DirichletCharacter.Decomposition
public import Papers.arxiv_2403_02548.PrimaryFactor

import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.NumberTheory.MulChar.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Allowed Residue Classes, Exponents $\beta_q$, and Character Sums

Formalization of `Definition 3.8`, `Remark 3.9`, and Section 6 (`Definition 6.1`, `Remark 6.2`,
eq. `(6.1)`, `Lemma 6.3`, and `Lemma 6.4`) of Greg Martin and Chau Nguyen, *The least primary
factor of the multiplicative group*, `arXiv:2403.02548v1`. All results are proved under standard
Lean axioms.

## Main declarations

* **Modulus $Q_q$, allowed residue classes $\mathcal{B}_q$, and exponent $\beta_q$
  (`Definition 3.8`)**:
  `Papers.arxiv_2403_02548.modulusQ`,
  `Papers.arxiv_2403_02548.totient_modulusQ`,
  `Papers.arxiv_2403_02548.residueCountB`,
  `Papers.arxiv_2403_02548.allowedResidues`,
  `Papers.arxiv_2403_02548.card_allowedResidues_eq`,
  `Papers.arxiv_2403_02548.mem_oddGeCountSet_iff_prime_dvd_mem_allowedResidues`,
  `Papers.arxiv_2403_02548.exponentBeta`,
  `Papers.arxiv_2403_02548.exponentBeta_eq_prod`,
  `Papers.arxiv_2403_02548.printed_beta_next_ne_at_four`.
* **Step ratios and monotonicity of $\beta_q$ (`Remark 3.9`)**:
  `Papers.arxiv_2403_02548.exponentBeta_nextPrimePower_of_prime`,
  `Papers.arxiv_2403_02548.exponentBeta_nextPrimePower_of_prime_pow`,
  `Papers.arxiv_2403_02548.exponentBeta_nextPrimePower_lt`,
  `Papers.arxiv_2403_02548.exponentBeta_antitone`,
  `Papers.arxiv_2403_02548.exponentBeta_sub_nextPrimePower_le_one_sixth`.
* **Prime-power subgroups, CRT decomposition, and character sums (`Definition 6.1`,
  `Remark 6.2`, eq. `(6.1)`, `Lemma 6.3`, `Lemma 6.4`)**:
  `Papers.arxiv_2403_02548.unitSubgroupOneModPrime`,
  `Papers.arxiv_2403_02548.unitSubgroupOneModPrime_eq_pow_range`,
  `Papers.arxiv_2403_02548.allowedUnitModPrimePow`,
  `Papers.arxiv_2403_02548.crtUnitsEquiv`,
  `Papers.arxiv_2403_02548.charComponent`,
  `Papers.arxiv_2403_02548.charComponentEquiv`,
  `Papers.arxiv_2403_02548.sum_allowedResidues_eq_prod`,
  `Papers.arxiv_2403_02548.sum_allowedUnitModPrimePow_char`,
  `Papers.arxiv_2403_02548.sum_allowedUnitModPrimePow_two_char`,
  `Papers.arxiv_2403_02548.allowedResiduesCharSumInt`,
  `Papers.arxiv_2403_02548.sum_allowedResidues_char_eq_int`,
  `Papers.arxiv_2403_02548.sum_allowedResidues_conj_char_eq_int`,
  `Papers.arxiv_2403_02548.prod_subgroup_one_sub_char_mul`,
  `Papers.arxiv_2403_02548.prod_subgroup_one_sub_char_cpow`.

## Source correspondence

* `\label{beta_q definition}` (`Definition 3.8`) & `\label{beta_q definition equation}`
  (eq. `(3.2)`) — `modulusQ`, `residueCountB`, `allowedResidues`, `exponentBeta`,
  `exponentBeta_eq_prod`, `printed_beta_next_ne_at_four`.
* `\label{beta q plus}` (`Remark 3.9`) — `exponentBeta_nextPrimePower_of_prime`,
  `exponentBeta_nextPrimePower_of_prime_pow`, `exponentBeta_nextPrimePower_lt`,
  `exponentBeta_antitone`, `exponentBeta_sub_nextPrimePower_le_one_sixth`.
* `\label{Bpq def}` (`Definition 6.1`) — `unitSubgroupOneModPrime`, `allowedUnitModPrimePow`,
  `unitSubgroupOneModPrime_eq_pow_range`.
* `\label{Bq Blq remark}` (`Remark 6.2`) & `\label{decomposing chi eq}` (eq. `(6.1)`) —
  `crtUnitsEquiv`, `charComponent`, `charComponentEquiv`, `sum_allowedResidues_eq_prod`.
* `\label{lemma 5.1}` (`Lemma 6.3`) — `sum_allowedUnitModPrimePow_char`,
  `sum_allowedUnitModPrimePow_two_char`, `allowedResiduesCharSumInt`,
  `sum_allowedResidues_char_eq_int`, `sum_allowedResidues_conj_char_eq_int`.
* `\label{product shape}` (`Lemma 6.4`) — `prod_subgroup_one_sub_char_mul`,
  `prod_subgroup_one_sub_char_cpow`.

## Formalization Notes

* In `Definition 3.8` (`arXiv:2403.02548v1`), the display for $\beta_{q^+}$ writes the product
  over $\ell \le q$ with exponent $m(\ell, q)$ rather than over $\ell < q^+$ with exponent
  $m(\ell, q^+)$. At $q = 4$, that printed formula evaluates to $1 / 3$, whereas
  $\beta_{4^+} = \beta_5 = 1 / 6$ (`printed_beta_next_ne_at_four`).
-/

public section

open scoped TauCeti.ExactDivisor

namespace Papers.arxiv_2403_02548

/-! ### 1. Definition 3.8: `Q_q`, `B_q`, `\mathcal{B}_q`, and `\beta_q` -/

private lemma primePowThresholdExp_eq_of_bounds {p q m : ℕ} (hp : 2 ≤ p) (hm : 1 ≤ m)
    (hlt : p ^ m < q) (hle : q ≤ p ^ (m + 1)) : primePowThresholdExp p q = m := by
  have hpq : p < q := lt_of_le_of_lt (Nat.le_self_pow (by omega) p) hlt
  refine le_antisymm ?_ ((le_primePowThresholdExp_iff hp hpq hm).mpr hlt)
  by_contra hgt
  exact not_lt_of_ge hle ((le_primePowThresholdExp_iff hp hpq (by omega)).mp (by omega))

private lemma primePowThresholdExp_two_seven : primePowThresholdExp 2 7 = 2 :=
  primePowThresholdExp_eq_of_bounds (by decide) (by decide) (by decide) (by decide)

private lemma primePowThresholdExp_three_seven : primePowThresholdExp 3 7 = 1 :=
  primePowThresholdExp_eq_of_bounds (by decide) (by decide) (by decide) (by decide)

private lemma primePowThresholdExp_five_seven : primePowThresholdExp 5 7 = 1 :=
  primePowThresholdExp_eq_of_bounds (by decide) (by decide) (by decide) (by decide)

/-- **Definition 3.8**: the modulus
$Q_q = \prod_{\ell < q} \ell^{m(\ell, q) + 1}$. -/
def modulusQ (q : ℕ) : ℕ :=
  ∏ ℓ ∈ Nat.primesBelow q, ℓ ^ (primePowThresholdExp ℓ q + 1)

/-- Definitional unfolding of `modulusQ`. -/
theorem modulusQ_def (q : ℕ) :
    modulusQ q = ∏ ℓ ∈ Nat.primesBelow q, ℓ ^ (primePowThresholdExp ℓ q + 1) := by rfl

/-- `modulusQ q` is strictly positive for every $q \in \mathbb{N}$. -/
theorem modulusQ_pos (q : ℕ) : 0 < modulusQ q := by
  rw [modulusQ_def]
  exact Finset.prod_pos fun ℓ hℓ ↦ pow_pos (Nat.prime_of_mem_primesBelow hℓ).pos _

/-- `NeZero` instance for `modulusQ q`. -/
instance instNeZeroModulusQ (q : ℕ) : NeZero (modulusQ q) := ⟨(modulusQ_pos q).ne'⟩

/-- Every prime $\ell < q$ gives a prime-power divisor $\ell^{m(\ell, q) + 1} \mid Q_q$. -/
theorem primePow_dvd_modulusQ {q ℓ : ℕ} (hℓ : ℓ ∈ Nat.primesBelow q) :
    ℓ ^ (primePowThresholdExp ℓ q + 1) ∣ modulusQ q :=
  Finset.dvd_prod_of_mem _ hℓ

/-- Every prime $\ell < q$ gives a nonzero prime power $\ell^{m(\ell, q) + 1}$. -/
theorem neZero_primePow_of_mem_primesBelow {q ℓ : ℕ} (hℓ : ℓ ∈ Nat.primesBelow q) :
    NeZero (ℓ ^ (primePowThresholdExp ℓ q + 1)) :=
  ⟨pow_ne_zero _ (Nat.prime_of_mem_primesBelow hℓ).ne_zero⟩

/-- For every $q \ge 3$, $4 \le Q_q$ (and in particular $3 \le Q_q$). -/
theorem four_le_modulusQ {q : ℕ} (hq3 : 3 ≤ q) : 4 ≤ modulusQ q := by
  have h2 : 2 ∈ Nat.primesBelow q := Nat.mem_primesBelow.mpr ⟨by omega, Nat.prime_two⟩
  have hm1 : 1 ≤ primePowThresholdExp 2 q := one_le_primePowThresholdExp le_rfl (by omega)
  exact le_trans (le_trans (by decide : 4 ≤ 2 ^ 2)
      (Nat.pow_le_pow_right (by decide) (by omega : 2 ≤ primePowThresholdExp 2 q + 1)))
    (Nat.le_of_dvd (modulusQ_pos q) (primePow_dvd_modulusQ h2))

/-- For every $q \ge 3$, $3 \le Q_q$. -/
theorem three_le_modulusQ {q : ℕ} (hq3 : 3 ≤ q) : 3 ≤ modulusQ q :=
  le_trans (by decide : 3 ≤ 4) (four_le_modulusQ hq3)

private lemma pairwise_coprime_primePow (q : ℕ) :
    Pairwise (Function.onFun Nat.Coprime
      fun ℓ : Nat.primesBelow q ↦ ℓ.1 ^ (primePowThresholdExp ℓ.1 q + 1)) := fun a b hab ↦
  ((Nat.coprime_primes (Nat.prime_of_mem_primesBelow a.2)
    (Nat.prime_of_mem_primesBelow b.2)).mpr (fun h ↦ hab (Subtype.ext h))).pow _ _

/-- For every $\ell < q$ prime, $\ell^{m(\ell, q) + 1}$ is an exact divisor of $Q_q$. -/
theorem isExactDivisor_primePow_modulusQ {q ℓ : ℕ} (hℓ : ℓ ∈ Nat.primesBelow q) :
    ℓ ^ (primePowThresholdExp ℓ q + 1) ∥ modulusQ q := by
  have hmul : modulusQ q = ℓ ^ (primePowThresholdExp ℓ q + 1) *
      ∏ p ∈ (Nat.primesBelow q).erase ℓ, p ^ (primePowThresholdExp p q + 1) := by
    rw [modulusQ_def, ← Finset.mul_prod_erase _ _ hℓ]
  refine ⟨primePow_dvd_modulusQ hℓ, ?_⟩
  rw [hmul, Nat.mul_div_cancel_left _ (pow_pos (Nat.prime_of_mem_primesBelow hℓ).pos _)]
  exact Nat.Coprime.prod_right fun p hp ↦
    ((Nat.coprime_primes (Nat.prime_of_mem_primesBelow hℓ)
      (Nat.prime_of_mem_primesBelow (Finset.mem_erase.mp hp).2)).mpr
        (Finset.mem_erase.mp hp).1.symm).pow _ _

private lemma totient_prod_of_pairwise_coprime {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hcop : (s : Set ι).Pairwise (Function.onFun Nat.Coprime f)) :
    (∏ i ∈ s, f i).totient = ∏ i ∈ s, (f i).totient := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hcop_a : (f a).Coprime (∏ i ∈ s, f i) := Nat.Coprime.prod_right fun i hi ↦
      hcop (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hi)) (fun h ↦ ha (h ▸ hi))
    rw [Nat.totient_mul hcop_a, ih (hcop.mono (by simp))]

/-- Euler's totient of $Q_q$ factors as
$\phi(Q_q) = \prod_{\ell < q} \ell^{m(\ell, q)} (\ell - 1)$. -/
theorem totient_modulusQ (q : ℕ) :
    (modulusQ q).totient =
      ∏ ℓ ∈ Nat.primesBelow q, ℓ ^ primePowThresholdExp ℓ q * (ℓ - 1) := by
  rw [modulusQ_def, totient_prod_of_pairwise_coprime]
  · exact Finset.prod_congr rfl fun ℓ hℓ ↦
      Nat.totient_prime_pow_succ (Nat.prime_of_mem_primesBelow hℓ) (primePowThresholdExp ℓ q)
  · intro a ha b hb hab
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primesBelow ha)
      (Nat.prime_of_mem_primesBelow hb)).mpr hab).pow _ _

/-- $Q_3 = 4$. -/
@[simp] theorem modulusQ_three : modulusQ 3 = 4 := by
  rw [modulusQ_def, show Nat.primesBelow 3 = {2} by decide]; simp [primePowThresholdExp_two_three]

/-- $Q_4 = 36$. -/
@[simp] theorem modulusQ_four : modulusQ 4 = 36 := by
  rw [modulusQ_def, show Nat.primesBelow 4 = {2, 3} by decide]
  simp [primePowThresholdExp_two_four, primePowThresholdExp_three_four]

/-- $Q_5 = 72$. -/
@[simp] theorem modulusQ_five : modulusQ 5 = 72 := by
  rw [modulusQ_def, show Nat.primesBelow 5 = {2, 3} by decide]
  simp [primePowThresholdExp_two_five, primePowThresholdExp_three_five]

/-- $Q_7 = 1800$. -/
@[simp] theorem modulusQ_seven : modulusQ 7 = 1800 := by
  rw [modulusQ_def, show Nat.primesBelow 7 = {2, 3, 5} by decide]
  simp [primePowThresholdExp_two_seven, primePowThresholdExp_three_seven,
    primePowThresholdExp_five_seven]

/-- **Definition 3.8**: the count of allowed reduced residue classes
$B_q = \prod_{\ell < q} ((\ell - 2)\ell^{m(\ell, q)} + 1)$. -/
def residueCountB (q : ℕ) : ℕ :=
  ∏ ℓ ∈ Nat.primesBelow q, ((ℓ - 2) * ℓ ^ primePowThresholdExp ℓ q + 1)

/-- Definitional unfolding of `residueCountB`. -/
theorem residueCountB_def (q : ℕ) :
    residueCountB q = ∏ ℓ ∈ Nat.primesBelow q, ((ℓ - 2) * ℓ ^ primePowThresholdExp ℓ q + 1) := by
  rfl

/-- `residueCountB q` is strictly positive for every $q \in \mathbb{N}$. -/
theorem residueCountB_pos (q : ℕ) : 0 < residueCountB q := by
  rw [residueCountB_def]; exact Finset.prod_pos fun _ _ ↦ Nat.succ_pos _

/-- $B_3 = 1$. -/
@[simp] theorem residueCountB_three : residueCountB 3 = 1 := by
  rw [residueCountB_def, show Nat.primesBelow 3 = {2} by decide]
  simp [primePowThresholdExp_two_three]

/-- $B_4 = 4$. -/
@[simp] theorem residueCountB_four : residueCountB 4 = 4 := by
  rw [residueCountB_def, show Nat.primesBelow 4 = {2, 3} by decide]
  simp [primePowThresholdExp_two_four, primePowThresholdExp_three_four]

/-- $B_5 = 4$. -/
@[simp] theorem residueCountB_five : residueCountB 5 = 4 := by
  rw [residueCountB_def, show Nat.primesBelow 5 = {2, 3} by decide]
  simp [primePowThresholdExp_two_five, primePowThresholdExp_three_five]

/-- $B_7 = 64$. -/
@[simp] theorem residueCountB_seven : residueCountB 7 = 64 := by
  rw [residueCountB_def, show Nat.primesBelow 7 = {2, 3, 5} by decide]
  simp [primePowThresholdExp_two_seven, primePowThresholdExp_three_seven,
    primePowThresholdExp_five_seven]

private noncomputable def zmodModulusQEquivPi (q : ℕ) :
    ZMod (modulusQ q) ≃+*
      ∀ ℓ : Nat.primesBelow q, ZMod (ℓ.1 ^ (primePowThresholdExp ℓ.1 q + 1)) :=
  (ZMod.ringEquivCongr (Finset.prod_coe_sort (Nat.primesBelow q)
      (fun ℓ ↦ ℓ ^ (primePowThresholdExp ℓ q + 1))).symm).trans
    (ZMod.prodEquivPi (fun ℓ : Nat.primesBelow q ↦ ℓ.1 ^ (primePowThresholdExp ℓ.1 q + 1))
      (pairwise_coprime_primePow q))

private lemma zmodModulusQEquivPi_apply (q : ℕ) (x : ZMod (modulusQ q))
    (ℓ : Nat.primesBelow q) :
    zmodModulusQEquivPi q x ℓ =
      ZMod.castHom (primePow_dvd_modulusQ ℓ.2)
        (ZMod (ℓ.1 ^ (primePowThresholdExp ℓ.1 q + 1))) x :=
  RingHom.congr_fun (RingHom.ext_zmod
    ((Pi.evalRingHom
      (fun p : Nat.primesBelow q ↦ ZMod (p.1 ^ (primePowThresholdExp p.1 q + 1))) ℓ).comp
        (zmodModulusQEquivPi q : ZMod (modulusQ q) →+* _))
    (ZMod.castHom (primePow_dvd_modulusQ ℓ.2)
      (ZMod (ℓ.1 ^ (primePowThresholdExp ℓ.1 q + 1))))) x

/-- **Remark 6.2**: the Chinese Remainder multiplicative equivalence
$M_{Q_q} \simeq^\times \prod_{\ell < q} M_{\ell^{m(\ell, q) + 1}}$. -/
noncomputable def crtUnitsEquiv (q : ℕ) :
    (ZMod (modulusQ q))ˣ ≃*
      ∀ ℓ : Nat.primesBelow q, (ZMod (ℓ.1 ^ (primePowThresholdExp ℓ.1 q + 1)))ˣ :=
  (Units.mapEquiv (zmodModulusQEquivPi q).toMulEquiv).trans MulEquiv.piUnits

/-- On values in `ZMod`, the $\ell$-th coordinate of `crtUnitsEquiv q u` is `ZMod.castHom`. -/
@[grind =]
theorem crtUnitsEquiv_apply_val (q : ℕ) (u : (ZMod (modulusQ q))ˣ) (ℓ : Nat.primesBelow q) :
    ((crtUnitsEquiv q u ℓ : (ZMod (ℓ.1 ^ (primePowThresholdExp ℓ.1 q + 1)))ˣ) :
        ZMod (ℓ.1 ^ (primePowThresholdExp ℓ.1 q + 1))) =
      ZMod.castHom (primePow_dvd_modulusQ ℓ.2)
        (ZMod (ℓ.1 ^ (primePowThresholdExp ℓ.1 q + 1))) (u : ZMod (modulusQ q)) :=
  zmodModulusQEquivPi_apply q (u : ZMod (modulusQ q)) ℓ

/-- As a unit homomorphism, the $\ell$-th coordinate of `crtUnitsEquiv q u` is `ZMod.unitsMap`. -/
@[simp]
theorem crtUnitsEquiv_apply (q : ℕ) (u : (ZMod (modulusQ q))ˣ) (ℓ : Nat.primesBelow q) :
    crtUnitsEquiv q u ℓ = ZMod.unitsMap (primePow_dvd_modulusQ ℓ.2) u :=
  Units.ext (crtUnitsEquiv_apply_val q u ℓ)

/-- **Definition 3.8**: the set $\mathcal{B}_q \subseteq M_{Q_q}$ of
allowed reduced residue classes modulo $Q_q$. -/
noncomputable def allowedResidues (q : ℕ) : Finset (ZMod (modulusQ q))ˣ :=
  Finset.univ.filter fun (u : (ZMod (modulusQ q))ˣ) ↦
    ∀ (ℓ : ℕ) (hℓ : ℓ ∈ Nat.primesBelow q),
      have : NeZero (ℓ ^ (primePowThresholdExp ℓ q + 1)) := neZero_primePow_of_mem_primesBelow hℓ
      ZMod.castHom (primePow_dvd_modulusQ hℓ)
        (ZMod (ℓ ^ (primePowThresholdExp ℓ q + 1))) (u : ZMod (modulusQ q)) ∈
          allowedResidueModPrimePow ℓ q

/-- Definitional unfolding of `allowedResidues`. -/
theorem allowedResidues_def (q : ℕ) :
    allowedResidues q =
      Finset.univ.filter fun (u : (ZMod (modulusQ q))ˣ) ↦
        ∀ (ℓ : ℕ) (hℓ : ℓ ∈ Nat.primesBelow q),
          have : NeZero (ℓ ^ (primePowThresholdExp ℓ q + 1)) :=
            neZero_primePow_of_mem_primesBelow hℓ
          ZMod.castHom (primePow_dvd_modulusQ hℓ)
            (ZMod (ℓ ^ (primePowThresholdExp ℓ q + 1))) (u : ZMod (modulusQ q)) ∈
              allowedResidueModPrimePow ℓ q := by
  rfl

/-- Membership characterization for `allowedResidues q`. -/
@[grind =]
theorem mem_allowedResidues_iff {q : ℕ} (u : (ZMod (modulusQ q))ˣ) :
    u ∈ allowedResidues q ↔
      ∀ (ℓ : ℕ) (hℓ : ℓ ∈ Nat.primesBelow q),
        have : NeZero (ℓ ^ (primePowThresholdExp ℓ q + 1)) :=
          neZero_primePow_of_mem_primesBelow hℓ
        ZMod.castHom (primePow_dvd_modulusQ hℓ)
          (ZMod (ℓ ^ (primePowThresholdExp ℓ q + 1))) (u : ZMod (modulusQ q)) ∈
            allowedResidueModPrimePow ℓ q := by
  rw [allowedResidues_def, Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ u)

/-- $1 \in \mathcal{B}_q$ for every $q \in \mathbb{N}$. -/
@[simp]
theorem one_mem_allowedResidues (q : ℕ) : (1 : (ZMod (modulusQ q))ˣ) ∈ allowedResidues q := by
  rw [mem_allowedResidues_iff]
  intro ℓ hℓ
  have : NeZero (ℓ ^ (primePowThresholdExp ℓ q + 1)) := neZero_primePow_of_mem_primesBelow hℓ
  rw [Units.val_one, map_one, mem_allowedResidueModPrimePow_iff]
  exact Or.inr rfl

/-- $\mathcal{B}_q$ is nonempty for every $q \in \mathbb{N}$. -/
theorem allowedResidues_nonempty (q : ℕ) : (allowedResidues q).Nonempty :=
  ⟨1, one_mem_allowedResidues q⟩

/-- **Definition 6.1**: the subgroup
$\mathcal{H}_{\ell, q} = \{b \in M_{\ell^{m(\ell, q) + 1}} \mid b \equiv 1 \pmod \ell\}$. -/
def unitSubgroupOneModPrime (ℓ q : ℕ) :
    Subgroup (ZMod (ℓ ^ (primePowThresholdExp ℓ q + 1)))ˣ :=
  (ZMod.unitsMap (dvd_pow_self ℓ (Nat.succ_ne_zero (primePowThresholdExp ℓ q)))).ker

/-- Definitional unfolding of `unitSubgroupOneModPrime`. -/
theorem unitSubgroupOneModPrime_def (ℓ q : ℕ) :
    unitSubgroupOneModPrime ℓ q =
      (ZMod.unitsMap (dvd_pow_self ℓ (Nat.succ_ne_zero (primePowThresholdExp ℓ q)))).ker := by rfl

/-- Membership characterization for `unitSubgroupOneModPrime ℓ q`. -/
@[simp, grind =]
theorem mem_unitSubgroupOneModPrime_iff {ℓ q : ℕ}
    (b : (ZMod (ℓ ^ (primePowThresholdExp ℓ q + 1)))ˣ) :
    b ∈ unitSubgroupOneModPrime ℓ q ↔
      ZMod.castHom (dvd_pow_self ℓ (Nat.succ_ne_zero (primePowThresholdExp ℓ q))) (ZMod ℓ)
        (b : ZMod (ℓ ^ (primePowThresholdExp ℓ q + 1))) = 1 := by
  rw [unitSubgroupOneModPrime_def, MonoidHom.mem_ker, Units.ext_iff]; rfl

/-- Cardinality of $\mathcal{H}_{\ell, q}$: $\#\mathcal{H}_{\ell, q} = \ell^{m(\ell, q)}$. -/
theorem card_unitSubgroupOneModPrime_eq {ℓ q : ℕ} (hℓ : ℓ.Prime) :
    Nat.card (unitSubgroupOneModPrime ℓ q) = ℓ ^ primePowThresholdExp ℓ q := by
  set m := primePowThresholdExp ℓ q
  set M := ℓ ^ (m + 1)
  have hdvd : ℓ ∣ M := dvd_pow_self ℓ (Nat.succ_ne_zero m)
  let φ : (ZMod M)ˣ →* (ZMod ℓ)ˣ := ZMod.unitsMap hdvd
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have : NeZero M := ⟨pow_ne_zero (m + 1) hℓ.ne_zero⟩
  have hsurj : Function.Surjective φ := fun y ↦ by
    have hy_cop : Nat.Coprime (y : ZMod ℓ).val ℓ :=
      (ZMod.isUnit_iff_coprime (y : ZMod ℓ).val ℓ).mp (by simp)
    refine ⟨ZMod.unitOfCoprime (y : ZMod ℓ).val (hy_cop.pow_right (m + 1)), Units.ext ?_⟩
    change ZMod.castHom hdvd (ZMod ℓ) ((y : ZMod ℓ).val : ZMod M) = (y : ZMod ℓ)
    rw [map_natCast, ZMod.natCast_zmod_val]
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hsurj).toEquiv,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    ZMod.card_units_eq_totient, Nat.totient_prime_pow_succ hℓ, Nat.totient_prime hℓ,
    mul_comm (ℓ ^ m) (ℓ - 1)] at hlag
  exact Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt hℓ.one_lt) hlag.symm

/-- **Definition 6.1**: for any prime $\ell$, $\mathcal{H}_{\ell, q}$ equals
the subgroup of $(\ell - 1)$-st powers in $M_{\ell^{m(\ell, q) + 1}}$. -/
theorem unitSubgroupOneModPrime_eq_pow_range {ℓ q : ℕ} (hℓ : ℓ.Prime)
    (b : (ZMod (ℓ ^ (primePowThresholdExp ℓ q + 1)))ˣ) :
    b ∈ unitSubgroupOneModPrime ℓ q ↔
      ∃ a : (ZMod (ℓ ^ (primePowThresholdExp ℓ q + 1)))ˣ, a ^ (ℓ - 1) = b := by
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have : NeZero (ℓ ^ (primePowThresholdExp ℓ q + 1)) := ⟨pow_ne_zero _ hℓ.ne_zero⟩
  refine ⟨fun hb ↦ ?_, ?_⟩
  · have hpow_one : b ^ (ℓ ^ primePowThresholdExp ℓ q) = 1 := by
      have : Fintype (unitSubgroupOneModPrime ℓ q) := Fintype.ofFinite _
      have h := pow_card_eq_one (x := (⟨b, hb⟩ : unitSubgroupOneModPrime ℓ q))
      rw [← Nat.card_eq_fintype_card, card_unitSubgroupOneModPrime_eq hℓ] at h
      exact congrArg Subtype.val h
    rcases eq_or_lt_of_le (Nat.one_le_pow (primePowThresholdExp ℓ q) ℓ hℓ.pos) with h1 | hgt1
    · rw [← h1, pow_one] at hpow_one; exact ⟨1, by simp [hpow_one]⟩
    · have hcop : Nat.Coprime (ℓ - 1) (ℓ ^ primePowThresholdExp ℓ q) :=
        ((Nat.coprime_self_sub_left hℓ.pos).mpr (Nat.coprime_one_left ℓ)).pow_right _
      have : NeZero (ℓ ^ primePowThresholdExp ℓ q) := ⟨pow_ne_zero _ hℓ.ne_zero⟩
      let u := ZMod.unitOfCoprime (ℓ - 1) hcop
      let d := ((u⁻¹ : (ZMod (ℓ ^ primePowThresholdExp ℓ q))ˣ) :
        ZMod (ℓ ^ primePowThresholdExp ℓ q)).val
      have hmod : d * (ℓ - 1) ≡ 1 [MOD ℓ ^ primePowThresholdExp ℓ q] := by
        rw [← ZMod.natCast_eq_natCast_iff]; push_cast [d]
        simp [u, ZMod.coe_unitOfCoprime]
      have hrem : (d * (ℓ - 1)) % (ℓ ^ primePowThresholdExp ℓ q) = 1 := by
        change (d * (ℓ - 1)) % (ℓ ^ primePowThresholdExp ℓ q) =
          1 % (ℓ ^ primePowThresholdExp ℓ q) at hmod
        rwa [Nat.mod_eq_of_lt hgt1] at hmod
      refine ⟨b ^ d, ?_⟩
      have hdm : d * (ℓ - 1) =
          ℓ ^ primePowThresholdExp ℓ q * (d * (ℓ - 1) / ℓ ^ primePowThresholdExp ℓ q) + 1 := by
        have hda := (Nat.div_add_mod (d * (ℓ - 1)) (ℓ ^ primePowThresholdExp ℓ q)).symm
        rwa [hrem] at hda
      rw [← pow_mul, hdm]; simp [pow_add, pow_mul, hpow_one]
  · rintro ⟨a, rfl⟩
    rw [unitSubgroupOneModPrime_def, MonoidHom.mem_ker, map_pow]
    have hcard_ℓ : Fintype.card (ZMod ℓ)ˣ = ℓ - 1 := by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime hℓ]
    rw [← hcard_ℓ]; exact pow_card_eq_one

/-- **Definition 6.1**: the set of allowed units
$\mathcal{B}_{\ell, q} = (M_{\ell^{m(\ell, q) + 1}} \setminus \mathcal{H}_{\ell, q}) \cup \{1\}$. -/
noncomputable def allowedUnitModPrimePow (ℓ q : ℕ)
    [NeZero (ℓ ^ (primePowThresholdExp ℓ q + 1))] :
    Finset (ZMod (ℓ ^ (primePowThresholdExp ℓ q + 1)))ˣ :=
  let _ := Classical.decPred (· ∈ unitSubgroupOneModPrime ℓ q)
  (Finset.univ \ Finset.univ.filter (· ∈ unitSubgroupOneModPrime ℓ q)) ∪ {1}

/-- Definitional unfolding of `allowedUnitModPrimePow`. -/
theorem allowedUnitModPrimePow_def (ℓ q : ℕ) [NeZero (ℓ ^ (primePowThresholdExp ℓ q + 1))] :
    allowedUnitModPrimePow ℓ q =
      let _ := Classical.decPred (· ∈ unitSubgroupOneModPrime ℓ q)
      (Finset.univ \ Finset.univ.filter (· ∈ unitSubgroupOneModPrime ℓ q)) ∪ {1} := by rfl

/-- Membership characterization for `allowedUnitModPrimePow ℓ q`. -/
@[simp, grind =]
theorem mem_allowedUnitModPrimePow_iff {ℓ q : ℕ}
    [NeZero (ℓ ^ (primePowThresholdExp ℓ q + 1))]
    (b : (ZMod (ℓ ^ (primePowThresholdExp ℓ q + 1)))ˣ) :
    b ∈ allowedUnitModPrimePow ℓ q ↔ b ∉ unitSubgroupOneModPrime ℓ q ∨ b = 1 := by
  classical
  rw [allowedUnitModPrimePow_def, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter,
    Finset.mem_singleton]
  simp

/-- For a prime $\ell$, a unit $b \in M_{\ell^{m(\ell, q) + 1}}$ belongs to
`allowedUnitModPrimePow ℓ q` if and only if its value in `ZMod` belongs to
`allowedResidueModPrimePow ℓ q`. -/
theorem mem_allowedUnitModPrimePow_iff_val_mem {ℓ q : ℕ} (hℓ : ℓ.Prime)
    [NeZero (ℓ ^ (primePowThresholdExp ℓ q + 1))]
    (b : (ZMod (ℓ ^ (primePowThresholdExp ℓ q + 1)))ˣ) :
    b ∈ allowedUnitModPrimePow ℓ q ↔
      (b : ZMod (ℓ ^ (primePowThresholdExp ℓ q + 1))) ∈ allowedResidueModPrimePow ℓ q := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  rw [mem_allowedUnitModPrimePow_iff, mem_unitSubgroupOneModPrime_iff,
    mem_allowedResidueModPrimePow_iff, Units.ext_iff, Units.val_one]
  have hne0 : ZMod.castHom (dvd_pow_self ℓ (Nat.succ_ne_zero (primePowThresholdExp ℓ q))) (ZMod ℓ)
      (b : ZMod (ℓ ^ (primePowThresholdExp ℓ q + 1))) ≠ 0 :=
    (b.isUnit.map (ZMod.castHom _ (ZMod ℓ))).ne_zero
  tauto

/-- Cardinality of `allowedUnitModPrimePow ℓ q`:
$\#\mathcal{B}_{\ell, q} = (\ell - 2)\ell^{m(\ell, q)} + 1$. -/
theorem card_allowedUnitModPrimePow_eq {ℓ q : ℕ} (hℓ : ℓ.Prime)
    [NeZero (ℓ ^ (primePowThresholdExp ℓ q + 1))] :
    (allowedUnitModPrimePow ℓ q).card = (ℓ - 2) * ℓ ^ primePowThresholdExp ℓ q + 1 := by
  rw [← card_allowedResidueModPrimePow_eq hℓ]
  refine Finset.card_bij (fun b _ ↦ (b : ZMod (ℓ ^ (primePowThresholdExp ℓ q + 1))))
    (fun b hb ↦ (mem_allowedUnitModPrimePow_iff_val_mem hℓ b).mp hb)
    (fun _ _ _ _ h ↦ Units.ext h) (fun a ha ↦ ?_)
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have ha_unit : IsUnit a := by
    rw [mem_allowedResidueModPrimePow_iff] at ha
    rcases ha with ⟨hne0, _⟩ | rfl
    · have hnotdvd : ¬(ℓ ∣ a.val) := fun hdiv ↦ hne0 <| by
        rw [← ZMod.natCast_zmod_val a, map_natCast, ZMod.natCast_eq_zero_iff]; exact hdiv
      rw [← ZMod.natCast_zmod_val a]
      exact (ZMod.isUnit_iff_coprime a.val _).mpr
        ((hℓ.coprime_iff_not_dvd.mpr hnotdvd).symm.pow_right _)
    · exact isUnit_one
  exact ⟨ha_unit.unit, (mem_allowedUnitModPrimePow_iff_val_mem hℓ ha_unit.unit).mpr
    (by simpa using ha), ha_unit.unit_spec⟩

/-- When $\ell = 2$, $\mathcal{B}_{2, q} = \{1\}$. -/
@[simp]
theorem allowedUnitModPrimePow_two (q : ℕ) [NeZero (2 ^ (primePowThresholdExp 2 q + 1))] :
    allowedUnitModPrimePow 2 q = {1} := by
  ext b
  rw [mem_allowedUnitModPrimePow_iff, Finset.mem_singleton, mem_unitSubgroupOneModPrime_iff]
  have hdvd : 2 ∣ 2 ^ (primePowThresholdExp 2 q + 1) :=
    dvd_pow_self 2 (Nat.succ_ne_zero (primePowThresholdExp 2 q))
  have h1 : ZMod.castHom hdvd (ZMod 2) (b : ZMod (2 ^ (primePowThresholdExp 2 q + 1))) = 1 :=
    (by decide : ∀ y : ZMod 2, IsUnit y → y = 1) _ (b.isUnit.map (ZMod.castHom hdvd (ZMod 2)))
  simp [h1]

/-- Under the CRT equivalence `crtUnitsEquiv`, $u \in \mathcal{B}_q$ if and only if each coordinate
lies in $\mathcal{B}_{\ell, q}$ (`Remark 6.2`). -/
theorem mem_allowedResidues_iff_crtUnitsEquiv {q : ℕ} (u : (ZMod (modulusQ q))ˣ) :
    u ∈ allowedResidues q ↔
      ∀ ℓ : Nat.primesBelow q,
        have : NeZero (ℓ.1 ^ (primePowThresholdExp ℓ.1 q + 1)) :=
          neZero_primePow_of_mem_primesBelow ℓ.2
        crtUnitsEquiv q u ℓ ∈ allowedUnitModPrimePow ℓ.1 q := by
  rw [mem_allowedResidues_iff]
  refine ⟨fun h ℓ ↦ ?_, fun h ℓ hℓ ↦ ?_⟩
  · have : NeZero (ℓ.1 ^ (primePowThresholdExp ℓ.1 q + 1)) :=
      neZero_primePow_of_mem_primesBelow ℓ.2
    rw [mem_allowedUnitModPrimePow_iff_val_mem (Nat.prime_of_mem_primesBelow ℓ.2),
      crtUnitsEquiv_apply_val]
    exact h ℓ.1 ℓ.2
  · have : NeZero (ℓ ^ (primePowThresholdExp ℓ q + 1)) := neZero_primePow_of_mem_primesBelow hℓ
    have hℓ' := h ⟨ℓ, hℓ⟩
    rwa [mem_allowedUnitModPrimePow_iff_val_mem (Nat.prime_of_mem_primesBelow hℓ),
      crtUnitsEquiv_apply_val] at hℓ'

/-- **Remark 6.2**: $\mathcal{B}_q$ is the CRT image of
$\prod_{\ell < q} \mathcal{B}_{\ell, q}$. -/
theorem allowedResidues_eq_map_piFinset (q : ℕ) :
    allowedResidues q =
      (Fintype.piFinset fun ℓ : Nat.primesBelow q ↦
        have : NeZero (ℓ.1 ^ (primePowThresholdExp ℓ.1 q + 1)) :=
          neZero_primePow_of_mem_primesBelow ℓ.2
        allowedUnitModPrimePow ℓ.1 q).map (crtUnitsEquiv q).symm.toEquiv.toEmbedding := by
  ext u
  rw [Finset.mem_map, mem_allowedResidues_iff_crtUnitsEquiv]
  refine ⟨fun hu ↦ ⟨crtUnitsEquiv q u, Fintype.mem_piFinset.mpr hu,
    (crtUnitsEquiv q).symm_apply_apply u⟩, ?_⟩
  rintro ⟨f, hf, rfl⟩ ℓ
  have : NeZero (ℓ.1 ^ (primePowThresholdExp ℓ.1 q + 1)) :=
    neZero_primePow_of_mem_primesBelow ℓ.2
  change crtUnitsEquiv q ((crtUnitsEquiv q).symm f) ℓ ∈ allowedUnitModPrimePow ℓ.1 q
  rw [MulEquiv.apply_symm_apply]
  exact Fintype.mem_piFinset.mp hf ℓ

/-- **Definition 3.8**: $\#\mathcal{B}_q = B_q$. -/
theorem card_allowedResidues_eq (q : ℕ) : (allowedResidues q).card = residueCountB q := by
  rw [allowedResidues_eq_map_piFinset, Finset.card_map, Fintype.card_piFinset, residueCountB_def,
    ← Finset.prod_coe_sort (s := Nat.primesBelow q)]
  refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
  have : NeZero (ℓ.1 ^ (primePowThresholdExp ℓ.1 q + 1)) :=
    neZero_primePow_of_mem_primesBelow ℓ.2
  exact card_allowedUnitModPrimePow_eq (Nat.prime_of_mem_primesBelow ℓ.2)

private lemma castHom_eq_ringEquivCongr_castHom {a b d₁ d₂ : ℕ} (hab : a = b) (hd : d₁ = d₂)
    (h1 : d₁ ∣ a) (h2 : d₂ ∣ b) (x : ZMod a) :
    ZMod.ringEquivCongr hd (ZMod.castHom h1 (ZMod d₁) x) =
      ZMod.castHom h2 (ZMod d₂) (ZMod.ringEquivCongr hab x) :=
  RingHom.congr_fun (RingHom.ext_zmod
    ((ZMod.ringEquivCongr hd : ZMod d₁ →+* ZMod d₂).comp (ZMod.castHom h1 (ZMod d₁)))
    ((ZMod.castHom h2 (ZMod d₂)).comp (ZMod.ringEquivCongr hab : ZMod a →+* ZMod b))) x

private lemma castHom_comp_castHom_congr {a b d e : ℕ} (hab : a = b) (h1 : d ∣ a) (h2 : e ∣ d)
    (h3 : e ∣ b) (x : ZMod a) :
    ZMod.castHom h2 (ZMod e) (ZMod.castHom h1 (ZMod d) x) =
      ZMod.castHom h3 (ZMod e) (ZMod.ringEquivCongr hab x) :=
  RingHom.congr_fun (RingHom.ext_zmod
    ((ZMod.castHom h2 (ZMod e)).comp (ZMod.castHom h1 (ZMod d)))
    ((ZMod.castHom h3 (ZMod e)).comp (ZMod.ringEquivCongr hab : ZMod a →+* ZMod b))) x

private lemma mem_allowedResidue_iff_castHom {q ℓ Q M : ℕ} (hQ : modulusQ q = Q)
    (hℓ : ℓ ∈ Nat.primesBelow q) (hM : ℓ ^ (primePowThresholdExp ℓ q + 1) = M)
    (hMQ : M ∣ Q) (hℓQ : ℓ ∣ Q) (u : (ZMod (modulusQ q))ˣ) :
    (@allowedResidueModPrimePow ℓ q (neZero_primePow_of_mem_primesBelow hℓ) |>
      (ZMod.castHom (primePow_dvd_modulusQ hℓ)
        (ZMod (ℓ ^ (primePowThresholdExp ℓ q + 1))) (u : ZMod (modulusQ q)) ∈ ·)) ↔
      let x := ZMod.ringEquivCongr hQ (u : ZMod (modulusQ q))
      (ZMod.castHom hℓQ (ZMod ℓ) x ≠ 0 ∧ ZMod.castHom hℓQ (ZMod ℓ) x ≠ 1) ∨
        ZMod.castHom hMQ (ZMod M) x = 1 := by
  have : NeZero (ℓ ^ (primePowThresholdExp ℓ q + 1)) := neZero_primePow_of_mem_primesBelow hℓ
  change ZMod.castHom (primePow_dvd_modulusQ hℓ)
      (ZMod (ℓ ^ (primePowThresholdExp ℓ q + 1))) (u : ZMod (modulusQ q)) ∈
        allowedResidueModPrimePow ℓ q ↔ _
  rw [mem_allowedResidueModPrimePow_iff,
    castHom_comp_castHom_congr hQ (primePow_dvd_modulusQ hℓ) _ hℓQ,
    ← (ZMod.ringEquivCongr hM).injective.eq_iff, map_one,
    castHom_eq_ringEquivCongr_castHom hQ hM (primePow_dvd_modulusQ hℓ) hMQ]

private lemma mem_allowedResidues_two_three_iff {q Q M₂ : ℕ} (hQ : modulusQ q = Q)
    (hpb : Nat.primesBelow q = {2, 3}) (hM₂ : 2 ^ (primePowThresholdExp 2 q + 1) = M₂)
    (hM₃ : 3 ^ (primePowThresholdExp 3 q + 1) = 9) (hM₂Q : M₂ ∣ Q) (h9Q : 9 ∣ Q)
    (h2Q : 2 ∣ Q) (h3Q : 3 ∣ Q) (u : (ZMod (modulusQ q))ˣ) :
    u ∈ allowedResidues q ↔
      let x := ZMod.ringEquivCongr hQ (u : ZMod (modulusQ q))
      ((ZMod.castHom h2Q (ZMod 2) x ≠ 0 ∧ ZMod.castHom h2Q (ZMod 2) x ≠ 1) ∨
        ZMod.castHom hM₂Q (ZMod M₂) x = 1) ∧
      ((ZMod.castHom h3Q (ZMod 3) x ≠ 0 ∧ ZMod.castHom h3Q (ZMod 3) x ≠ 1) ∨
        ZMod.castHom h9Q (ZMod 9) x = 1) := by
  have h2m : 2 ∈ Nat.primesBelow q := by rw [hpb]; decide
  have h3m : 3 ∈ Nat.primesBelow q := by rw [hpb]; decide
  have hiff2 := mem_allowedResidue_iff_castHom hQ h2m hM₂ hM₂Q h2Q u
  have hiff3 := mem_allowedResidue_iff_castHom hQ h3m hM₃ h9Q h3Q u
  rw [mem_allowedResidues_iff]
  refine ⟨fun h ↦ ⟨hiff2.mp (h 2 h2m), hiff3.mp (h 3 h3m)⟩, fun ⟨h2, h3⟩ ℓ hℓ ↦ ?_⟩
  rw [hpb, Finset.mem_insert, Finset.mem_singleton] at hℓ
  rcases hℓ with rfl | rfl
  · exact hiff2.mpr h2
  · exact hiff3.mpr h3

private lemma ringEquivCongr_unit_val_coprime {a b : ℕ} [NeZero b] (hab : a = b)
    (u : (ZMod a)ˣ) :
    Nat.Coprime (ZMod.ringEquivCongr hab (u : ZMod a)).val b := by
  rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
  exact u.isUnit.map (ZMod.ringEquivCongr hab)

/-- Explicit characterization of $\mathcal{B}_3$: $\mathcal{B}_3 = \{1 \bmod 4\}$. -/
theorem mem_allowedResidues_three_iff (u : (ZMod (modulusQ 3))ˣ) :
    u ∈ allowedResidues 3 ↔ ZMod.ringEquivCongr modulusQ_three (u : ZMod (modulusQ 3)) = 1 := by
  have h3 : Nat.primesBelow 3 = {2} := by decide
  have h2m : 2 ∈ Nat.primesBelow 3 := by decide
  have hdec : ∀ y : ZMod 4, Nat.Coprime y.val 4 →
      (((ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) y ≠ 0 ∧
          ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) y ≠ 1) ∨
        ZMod.castHom (dvd_refl 4) (ZMod 4) y = 1) ↔ y = 1) := by decide
  rw [mem_allowedResidues_iff, ← hdec _ (ringEquivCongr_unit_val_coprime modulusQ_three u)]
  have hiff := mem_allowedResidue_iff_castHom modulusQ_three h2m (by simp) (dvd_refl 4)
    (by decide) u
  refine ⟨fun h ↦ hiff.mp (h 2 h2m), fun h ℓ hℓ ↦ ?_⟩
  rw [h3, Finset.mem_singleton] at hℓ; subst hℓ; exact hiff.mpr h

/-- Explicit characterization of $\mathcal{B}_4$: $\mathcal{B}_4 = \{1, 5, 17, 29 \bmod 36\}$. -/
theorem mem_allowedResidues_four_iff (u : (ZMod (modulusQ 4))ˣ) :
    u ∈ allowedResidues 4 ↔
      ZMod.ringEquivCongr modulusQ_four (u : ZMod (modulusQ 4)) ∈
        ({1, 5, 17, 29} : Finset (ZMod 36)) := by
  have hdec : ∀ y : ZMod 36, Nat.Coprime y.val 36 →
      ((((ZMod.castHom (by decide : 2 ∣ 36) (ZMod 2) y ≠ 0 ∧
            ZMod.castHom (by decide : 2 ∣ 36) (ZMod 2) y ≠ 1) ∨
          ZMod.castHom (by decide : 4 ∣ 36) (ZMod 4) y = 1) ∧
        ((ZMod.castHom (by decide : 3 ∣ 36) (ZMod 3) y ≠ 0 ∧
            ZMod.castHom (by decide : 3 ∣ 36) (ZMod 3) y ≠ 1) ∨
          ZMod.castHom (by decide : 9 ∣ 36) (ZMod 9) y = 1)) ↔
        y ∈ ({1, 5, 17, 29} : Finset (ZMod 36))) := by decide
  rw [mem_allowedResidues_two_three_iff (M₂ := 4) modulusQ_four (by decide) (by simp) (by simp)
    (by decide) (by decide) (by decide) (by decide) u]
  exact hdec _ (ringEquivCongr_unit_val_coprime modulusQ_four u)

/-- Explicit characterization of $\mathcal{B}_5$: $\mathcal{B}_5 = \{1, 17, 41, 65 \bmod 72\}$. -/
theorem mem_allowedResidues_five_iff (u : (ZMod (modulusQ 5))ˣ) :
    u ∈ allowedResidues 5 ↔
      ZMod.ringEquivCongr modulusQ_five (u : ZMod (modulusQ 5)) ∈
        ({1, 17, 41, 65} : Finset (ZMod 72)) := by
  have hdec : ∀ y : ZMod 72, Nat.Coprime y.val 72 →
      ((((ZMod.castHom (by decide : 2 ∣ 72) (ZMod 2) y ≠ 0 ∧
            ZMod.castHom (by decide : 2 ∣ 72) (ZMod 2) y ≠ 1) ∨
          ZMod.castHom (by decide : 8 ∣ 72) (ZMod 8) y = 1) ∧
        ((ZMod.castHom (by decide : 3 ∣ 72) (ZMod 3) y ≠ 0 ∧
            ZMod.castHom (by decide : 3 ∣ 72) (ZMod 3) y ≠ 1) ∨
          ZMod.castHom (by decide : 9 ∣ 72) (ZMod 9) y = 1)) ↔
        y ∈ ({1, 17, 41, 65} : Finset (ZMod 72))) := by decide
  rw [mem_allowedResidues_two_three_iff (M₂ := 8) modulusQ_five (by decide) (by simp) (by simp)
    (by decide) (by decide) (by decide) (by decide) u]
  exact hdec _ (ringEquivCongr_unit_val_coprime modulusQ_five u)

/-- Bridge from $\mathcal{A}'_q(x)$ to the residue-class set $\mathcal{B}_q$: for $q \ge 3$,
$n \in \mathcal{A}'_q(x)$ if and only if $1 \le n \le \lfloor x \rfloor$ and every prime $p \mid n$
belongs to $\mathcal{B}_q$ modulo $Q_q$. -/
theorem mem_oddGeCountSet_iff_prime_dvd_mem_allowedResidues {q n : ℕ} {x : ℝ} (hq3 : 3 ≤ q) :
    n ∈ oddGeCountSet q x ↔
      1 ≤ n ∧ n ≤ ⌊x⌋₊ ∧
        ∀ p : ℕ, p.Prime → p ∣ n →
          ∃ u ∈ allowedResidues q, (u : ZMod (modulusQ q)) = (p : ZMod (modulusQ q)) := by
  rw [mem_oddGeCountSet_iff]
  refine ⟨fun ⟨hn1, hnx, hqn, hn_odd⟩ ↦ ⟨hn1, hnx, fun p hp hpn ↦ ?_⟩,
    fun ⟨hn1, hnx, hall⟩ ↦ ?_⟩
  · have hprop := (le_leastPrimaryFactor_iff hq3 hn1).mp hqn
    have hp_odd : Odd p := hp.eq_two_or_odd'.resolve_left fun h2 ↦
      (Nat.not_even_iff_odd.mpr hn_odd) (even_iff_two_dvd.mpr (h2 ▸ hpn))
    have hp_gt : q < p := by
      by_contra hle; exact hprop.2.1 p hp hp_odd (not_lt.mp hle) hpn
    have hcop_Q : p.Coprime (modulusQ q) := by
      rw [modulusQ_def]
      exact Nat.Coprime.prod_right fun ℓ hℓ ↦
        ((Nat.coprime_primes hp (Nat.prime_of_mem_primesBelow hℓ)).mpr
          (by have := Nat.lt_of_mem_primesBelow hℓ; omega)).pow_right _
    refine ⟨ZMod.unitOfCoprime p hcop_Q, (mem_allowedResidues_iff _).mpr fun ℓ hℓ ↦ ?_,
      ZMod.coe_unitOfCoprime p hcop_Q⟩
    have : NeZero (ℓ ^ (primePowThresholdExp ℓ q + 1)) := neZero_primePow_of_mem_primesBelow hℓ
    have hℓp := Nat.prime_of_mem_primesBelow hℓ
    have hℓ_lt := Nat.lt_of_mem_primesBelow hℓ
    rw [ZMod.coe_unitOfCoprime, map_natCast, natCast_mem_allowedResidueModPrimePow_iff hℓp]
    have hndvd : ¬(ℓ ∣ p) := fun h ↦ by
      have := (Nat.prime_dvd_prime_iff_eq hℓp hp).mp h; omega
    exact (hprop.2.2 ℓ hℓp hℓ_lt p hp hp_odd hpn).imp (fun h ↦ ⟨hndvd, h⟩) id
  · have hnotdvd_of_mem {r : ℕ} (hr : r.Prime) (hrn : r ∣ n) (hrq : r < q) : False := by
      rcases hall r hr hrn with ⟨u, _, hu⟩
      have hcop : r.Coprime (modulusQ q) :=
        (ZMod.isUnit_iff_coprime r (modulusQ q)).mp (by rw [← hu]; exact u.isUnit)
      have hrQ : r ∣ modulusQ q := dvd_trans (dvd_pow_self r (Nat.succ_ne_zero _))
        (primePow_dvd_modulusQ (Nat.mem_primesBelow.mpr ⟨hrq, hr⟩))
      exact hr.not_dvd_one (hcop.dvd_of_dvd_mul_left (by simpa using hrQ))
    have hn_odd : Odd n := by
      rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
      exact fun h2n ↦ hnotdvd_of_mem Nat.prime_two h2n (by omega)
    refine ⟨hn1, hnx, (le_leastPrimaryFactor_iff hq3 hn1).mpr ⟨?_, ?_, ?_⟩, hn_odd⟩
    · exact fun h4n ↦ (Nat.not_even_iff_odd.mpr hn_odd)
        (even_iff_two_dvd.mpr (dvd_trans (by decide) h4n))
    · intro p hp hp_odd hpq hpn
      rcases lt_or_eq_of_le hpq with hlt | rfl
      · exact hnotdvd_of_mem hp hpn hlt
      · rcases hall p hp hpn with ⟨u, hu_mem, hu⟩
        have hp2 : p ≠ 2 := hp_odd.ne_two_of_dvd_nat dvd_rfl
        have hp3 : 3 ≤ p := by have := hp.two_le; omega
        let ℓ := (p - 1).minFac
        have hℓ : ℓ.Prime := Nat.minFac_prime (by omega)
        have hℓ_dvd : ℓ ∣ p - 1 := Nat.minFac_dvd (p - 1)
        have hℓ_le : ℓ ≤ p - 1 := Nat.le_of_dvd (by omega) hℓ_dvd
        have hℓmem : ℓ ∈ Nat.primesBelow p := Nat.mem_primesBelow.mpr ⟨by omega, hℓ⟩
        have : NeZero (ℓ ^ (primePowThresholdExp ℓ p + 1)) :=
          neZero_primePow_of_mem_primesBelow hℓmem
        have hmem := (mem_allowedResidues_iff u).mp hu_mem ℓ hℓmem
        rw [hu, map_natCast, natCast_mem_allowedResidueModPrimePow_iff hℓ] at hmem
        rcases hmem with ⟨_, hne1⟩ | hbig
        · exact hne1 ((Nat.modEq_iff_dvd' hp.one_lt.le).mpr hℓ_dvd).symm
        · have hle_sub : ℓ ^ (primePowThresholdExp ℓ p + 1) ≤ p - 1 :=
            Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' hp.one_lt.le).mp hbig.symm)
          have hp_le : p ≤ ℓ ^ (primePowThresholdExp ℓ p + 1) :=
            le_pow_primePowThresholdExp_succ hℓ.two_le
          omega
    · intro ℓ hℓ hℓq p hp _ hpn
      rcases hall p hp hpn with ⟨u, hu_mem, hu⟩
      have hℓmem : ℓ ∈ Nat.primesBelow q := Nat.mem_primesBelow.mpr ⟨hℓq, hℓ⟩
      have : NeZero (ℓ ^ (primePowThresholdExp ℓ q + 1)) :=
        neZero_primePow_of_mem_primesBelow hℓmem
      have hmem := (mem_allowedResidues_iff u).mp hu_mem ℓ hℓmem
      rw [hu, map_natCast, natCast_mem_allowedResidueModPrimePow_iff hℓ] at hmem
      exact hmem.imp And.right id

/-- **Definition 3.8**: the exponent
$\beta_q = B_q / \phi(Q_q)$. -/
noncomputable def exponentBeta (q : ℕ) : ℝ :=
  (residueCountB q : ℝ) / ((modulusQ q).totient : ℝ)

/-- Definitional unfolding of `exponentBeta`. -/
theorem exponentBeta_def (q : ℕ) :
    exponentBeta q = (residueCountB q : ℝ) / ((modulusQ q).totient : ℝ) := by rfl

/-- **Equation `(3.2)`**: product formula for $\beta_q$. -/
theorem exponentBeta_eq_prod (q : ℕ) :
    exponentBeta q =
      ∏ ℓ ∈ Nat.primesBelow q,
        (((ℓ : ℝ) - 2) / ((ℓ : ℝ) - 1) +
          1 / ((ℓ : ℝ) ^ primePowThresholdExp ℓ q * ((ℓ : ℝ) - 1))) := by
  rw [exponentBeta_def, residueCountB_def, totient_modulusQ]
  push_cast
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun ℓ hℓ ↦ ?_
  have hℓp := Nat.prime_of_mem_primesBelow hℓ
  have hℓ_ne : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hℓp.ne_zero
  have hℓ1_ne : (ℓ : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hℓp.ne_one)
  rw [Nat.cast_sub hℓp.two_le, Nat.cast_sub hℓp.one_lt.le]
  push_cast; field_simp [hℓ_ne, hℓ1_ne]

/-- $\beta_q > 0$ for every $q \in \mathbb{N}$. -/
theorem exponentBeta_pos (q : ℕ) : 0 < exponentBeta q :=
  div_pos (Nat.cast_pos.mpr (residueCountB_pos q))
    (Nat.cast_pos.mpr (Nat.totient_pos.mpr (modulusQ_pos q)))

/-- $\beta_q \le 1$ for every $q \in \mathbb{N}$. -/
theorem exponentBeta_le_one (q : ℕ) : exponentBeta q ≤ 1 := by
  rw [exponentBeta_def, div_le_one (Nat.cast_pos.mpr (Nat.totient_pos.mpr (modulusQ_pos q)))]
  have hle : residueCountB q ≤ (modulusQ q).totient := by
    rw [← card_allowedResidues_eq, ← ZMod.card_units_eq_totient]; exact Finset.card_le_univ _
  exact_mod_cast hle

/-- $\beta_3 = 1 / 2$. -/
@[simp] theorem exponentBeta_three : exponentBeta 3 = 1 / 2 := by
  rw [exponentBeta_def, residueCountB_three, totient_modulusQ,
    show Nat.primesBelow 3 = {2} by decide]
  simp [primePowThresholdExp_two_three]

/-- $\beta_4 = 1 / 3$. -/
@[simp] theorem exponentBeta_four : exponentBeta 4 = 1 / 3 := by
  rw [exponentBeta_def, residueCountB_four, totient_modulusQ,
    show Nat.primesBelow 4 = {2, 3} by decide]
  simp [primePowThresholdExp_two_four, primePowThresholdExp_three_four]; norm_num

/-- $\beta_5 = 1 / 6$. -/
@[simp] theorem exponentBeta_five : exponentBeta 5 = 1 / 6 := by
  rw [exponentBeta_def, residueCountB_five, totient_modulusQ,
    show Nat.primesBelow 5 = {2, 3} by decide]
  simp [primePowThresholdExp_two_five, primePowThresholdExp_three_five]; norm_num

/-- $\beta_7 = 2 / 15$. -/
@[simp] theorem exponentBeta_seven : exponentBeta 7 = 2 / 15 := by
  rw [exponentBeta_def, residueCountB_seven, totient_modulusQ,
    show Nat.primesBelow 7 = {2, 3, 5} by decide]
  simp [primePowThresholdExp_two_seven, primePowThresholdExp_three_seven,
    primePowThresholdExp_five_seven]; norm_num

/-- Evaluation of the printed $\beta_{q^+}$ display from `Definition 3.8` at $q = 4$. -/
theorem printed_beta_next_at_four_eq :
    (∏ ℓ ∈ (Finset.Icc 1 4).filter Nat.Prime,
      (((ℓ : ℝ) - 2) / ((ℓ : ℝ) - 1) +
        1 / ((ℓ : ℝ) ^ primePowThresholdExp ℓ 4 * ((ℓ : ℝ) - 1)))) = 1 / 3 := by
  have hset : (Finset.Icc 1 4).filter Nat.Prime = Nat.primesBelow 4 := by decide
  rw [hset, ← exponentBeta_eq_prod, exponentBeta_four]

/-- **Erratum witness (`Definition 3.8`)**: the printed $\beta_{q^+}$ display with $\ell \le q$
and exponent $m(\ell, q)$ disagrees with $\beta_{q^+}$ at $q = 4$ ($1 / 3 \ne 1 / 6 = \beta_5$). -/
theorem printed_beta_next_ne_at_four :
    (∏ ℓ ∈ (Finset.Icc 1 4).filter Nat.Prime,
      (((ℓ : ℝ) - 2) / ((ℓ : ℝ) - 1) +
        1 / ((ℓ : ℝ) ^ primePowThresholdExp ℓ 4 * ((ℓ : ℝ) - 1)))) ≠
      exponentBeta (nextPrimePower 4) := by
  rw [printed_beta_next_at_four_eq, nextPrimePower_four, exponentBeta_five]
  norm_num

/-! ### 2. Remark 3.9: step ratios and monotonicity of `\beta_q` -/

private lemma primesBelow_nextPrimePower_of_prime {q : ℕ} (hq : q.Prime) :
    Nat.primesBelow (nextPrimePower q) = insert q (Nat.primesBelow q) := by
  ext r
  simp only [Nat.mem_primesBelow, Finset.mem_insert]
  refine ⟨fun ⟨hr_lt, hr⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hr_le : r ≤ q := by
      by_contra hgt; exact not_le_of_gt hr_lt (nextPrimePower_le (not_le.mp hgt) hr.isPrimePow)
    exact (eq_or_lt_of_le hr_le).imp id (fun hlt ↦ ⟨hlt, hr⟩)
  · rcases h with rfl | ⟨hlt, hr⟩
    · exact ⟨lt_nextPrimePower r, hq⟩
    · exact ⟨lt_trans hlt (lt_nextPrimePower q), hr⟩

private lemma primesBelow_nextPrimePower_of_not_prime {q : ℕ} (hq : ¬q.Prime) :
    Nat.primesBelow (nextPrimePower q) = Nat.primesBelow q := by
  ext r
  simp only [Nat.mem_primesBelow]
  refine ⟨fun ⟨hr_lt, hr⟩ ↦ ⟨?_, hr⟩, fun ⟨hlt, hr⟩ ↦ ⟨lt_trans hlt (lt_nextPrimePower q), hr⟩⟩
  have hr_le : r ≤ q := by
    by_contra hgt; exact not_le_of_gt hr_lt (nextPrimePower_le (not_le.mp hgt) hr.isPrimePow)
  exact lt_of_le_of_ne hr_le fun heq ↦ hq (heq ▸ hr)

private lemma primePowThresholdExp_nextPrimePower_eq_of_not_pow {ℓ q : ℕ} (hℓ : ℓ.Prime)
    (hℓq : ℓ < q) (hne : ∀ k : ℕ, 1 ≤ k → ℓ ^ k ≠ q) :
    primePowThresholdExp ℓ (nextPrimePower q) = primePowThresholdExp ℓ q := by
  have hgt : q < ℓ ^ (primePowThresholdExp ℓ q + 1) :=
    lt_of_le_of_ne (le_pow_primePowThresholdExp_succ hℓ.two_le) (hne _ (Nat.succ_pos _)).symm
  exact primePowThresholdExp_eq_of_bounds hℓ.two_le (one_le_primePowThresholdExp hℓ.two_le hℓq)
    (lt_trans (pow_primePowThresholdExp_lt hℓ.two_le hℓq) (lt_nextPrimePower q))
    (nextPrimePower_le hgt (hℓ.isPrimePow.pow (Nat.succ_ne_zero _)))

/-- **Remark 3.9**, prime case: if $q \ge 3$ is prime, then
$\beta_{q^+} = \frac{q - 1}{q} \beta_q$. -/
theorem exponentBeta_nextPrimePower_of_prime {q : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) :
    exponentBeta (nextPrimePower q) = ((q : ℝ) - 1) / (q : ℝ) * exponentBeta q := by
  rw [exponentBeta_eq_prod, exponentBeta_eq_prod, primesBelow_nextPrimePower_of_prime hq,
    Finset.prod_insert (Nat.notMem_primesBelow q)]
  have hmq : primePowThresholdExp q (nextPrimePower q) = 1 :=
    primePowThresholdExp_eq_of_bounds hq.two_le le_rfl (by simpa using lt_nextPrimePower q)
      (nextPrimePower_le (by nlinarith [hq3] : q < q ^ 2) (hq.isPrimePow.pow (by decide)))
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have hq1_ne : (q : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hq.ne_one)
  have hfactor : ((q : ℝ) - 2) / ((q : ℝ) - 1) +
      1 / ((q : ℝ) ^ primePowThresholdExp q (nextPrimePower q) * ((q : ℝ) - 1)) =
      ((q : ℝ) - 1) / (q : ℝ) := by
    rw [hmq, pow_one]; field_simp [hq_ne, hq1_ne]; ring
  rw [hfactor]
  congr 1
  refine Finset.prod_congr rfl fun ℓ hℓ ↦ ?_
  have hℓp := Nat.prime_of_mem_primesBelow hℓ
  have hℓ_lt := Nat.lt_of_mem_primesBelow hℓ
  have hne : ∀ k : ℕ, 1 ≤ k → ℓ ^ k ≠ q := fun k hk heq ↦ by
    have hlt_pow : ℓ ≤ q := heq ▸ Nat.le_self_pow (by omega) ℓ
    have hdiv : ℓ ∣ q := heq ▸ dvd_pow_self ℓ (by omega)
    have h := (Nat.prime_dvd_prime_iff_eq hℓp hq).mp hdiv
    omega
  rw [primePowThresholdExp_nextPrimePower_eq_of_not_pow hℓp hℓ_lt hne]

/-- **Remark 3.9**, higher prime-power case: if $\ell$ is prime and
$m \ge 2$, then
$\beta_{(\ell^m)^+} = \frac{\ell - 2 + \ell^{-m}}{\ell - 2 + \ell^{1 - m}} \beta_{\ell^m}$. -/
theorem exponentBeta_nextPrimePower_of_prime_pow {ℓ m : ℕ} (hℓ : ℓ.Prime) (hm : 2 ≤ m) :
    exponentBeta (nextPrimePower (ℓ ^ m)) =
      ((ℓ : ℝ) - 2 + (ℓ : ℝ) ^ (-(m : ℤ))) / ((ℓ : ℝ) - 2 + (ℓ : ℝ) ^ (1 - (m : ℤ))) *
        exponentBeta (ℓ ^ m) := by
  have hnotp : ¬(ℓ ^ m).Prime := Nat.Prime.not_prime_pow (by omega)
  have hℓ_lt : ℓ < ℓ ^ m := by
    simpa only [pow_one] using Nat.pow_lt_pow_right hℓ.one_lt (by omega : 1 < m)
  have hℓmem : ℓ ∈ Nat.primesBelow (ℓ ^ m) := Nat.mem_primesBelow.mpr ⟨hℓ_lt, hℓ⟩
  rw [exponentBeta_eq_prod, exponentBeta_eq_prod, primesBelow_nextPrimePower_of_not_prime hnotp,
    ← Finset.mul_prod_erase _ _ hℓmem, ← Finset.mul_prod_erase _ _ hℓmem]
  have hm_curr : primePowThresholdExp ℓ (ℓ ^ m) = m - 1 :=
    primePowThresholdExp_eq_of_bounds hℓ.two_le (by omega)
      (Nat.pow_lt_pow_right hℓ.one_lt (by omega)) (by rw [Nat.sub_add_cancel (by omega)])
  have hm_next : primePowThresholdExp ℓ (nextPrimePower (ℓ ^ m)) = m :=
    primePowThresholdExp_eq_of_bounds hℓ.two_le (by omega) (lt_nextPrimePower (ℓ ^ m))
      (nextPrimePower_le (Nat.pow_lt_pow_right hℓ.one_lt (Nat.lt_succ_self m))
        (hℓ.isPrimePow.pow (Nat.succ_ne_zero m)))
  have hprod_eq :
      ∏ p ∈ (Nat.primesBelow (ℓ ^ m)).erase ℓ,
        (((p : ℝ) - 2) / ((p : ℝ) - 1) +
          1 / ((p : ℝ) ^ primePowThresholdExp p (nextPrimePower (ℓ ^ m)) * ((p : ℝ) - 1))) =
      ∏ p ∈ (Nat.primesBelow (ℓ ^ m)).erase ℓ,
        (((p : ℝ) - 2) / ((p : ℝ) - 1) +
          1 / ((p : ℝ) ^ primePowThresholdExp p (ℓ ^ m) * ((p : ℝ) - 1))) := by
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp_mem := (Finset.mem_erase.mp hp).2
    have hpp := Nat.prime_of_mem_primesBelow hp_mem
    have hne : ∀ k : ℕ, 1 ≤ k → p ^ k ≠ ℓ ^ m := fun k hk heq ↦
      (Finset.mem_erase.mp hp).1 ((Nat.prime_dvd_prime_iff_eq hpp hℓ).mp
        (hpp.dvd_of_dvd_pow (heq ▸ dvd_pow_self p (by omega))))
    rw [primePowThresholdExp_nextPrimePower_eq_of_not_pow hpp
      (Nat.lt_of_mem_primesBelow hp_mem) hne]
  rw [hprod_eq, ← mul_assoc]
  congr 1
  rw [hm_next, hm_curr]
  have hℓ_pos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ.pos
  have hℓ1_ne : (ℓ : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hℓ.ne_one)
  have h2_le : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ.two_le
  have hz1 : (ℓ : ℝ) ^ (-(m : ℤ)) = ((ℓ : ℝ) ^ m)⁻¹ := by rw [zpow_neg, zpow_natCast]
  have hz2 : (ℓ : ℝ) ^ (1 - (m : ℤ)) = ((ℓ : ℝ) ^ (m - 1))⁻¹ := by
    rw [show (1 - (m : ℤ)) = -((m - 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
  have hden_pos : 0 < (ℓ : ℝ) - 2 + ((ℓ : ℝ) ^ (m - 1))⁻¹ := by
    have : 0 < ((ℓ : ℝ) ^ (m - 1))⁻¹ := inv_pos.mpr (pow_pos hℓ_pos _); linarith
  rw [hz1, hz2]; field_simp [hℓ_pos.ne', hℓ1_ne, hden_pos.ne']

/-- **Remark 3.9**: for every prime power $q \ge 3$,
$\beta_{q^+} < \beta_q$. -/
theorem exponentBeta_nextPrimePower_lt {q : ℕ} (hq : IsPrimePow q) (hq3 : 3 ≤ q) :
    exponentBeta (nextPrimePower q) < exponentBeta q := by
  obtain ⟨ℓ, m, hℓ, hm_pos, rfl⟩ := (isPrimePow_nat_iff q).mp hq
  have hbeta_pos : 0 < exponentBeta (ℓ ^ m) := exponentBeta_pos _
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm_pos) with rfl | hm2
  · rw [pow_one] at hq3 hbeta_pos ⊢
    rw [exponentBeta_nextPrimePower_of_prime hℓ hq3]
    have hlt1 : ((ℓ : ℝ) - 1) / (ℓ : ℝ) < 1 := by
      rw [div_lt_one (Nat.cast_pos.mpr hℓ.pos)]; linarith
    nlinarith
  · rw [exponentBeta_nextPrimePower_of_prime_pow hℓ hm2]
    have hℓ1 : (1 : ℝ) < ℓ := by exact_mod_cast hℓ.one_lt
    have h2_le : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ.two_le
    have hz_lt : (ℓ : ℝ) ^ (-(m : ℤ)) < (ℓ : ℝ) ^ (1 - (m : ℤ)) :=
      zpow_lt_zpow_right₀ hℓ1 (by omega)
    have hden_pos : 0 < (ℓ : ℝ) - 2 + (ℓ : ℝ) ^ (1 - (m : ℤ)) := by
      have : 0 < (ℓ : ℝ) ^ (1 - (m : ℤ)) := zpow_pos (by linarith) _; linarith
    have hlt1 : ((ℓ : ℝ) - 2 + (ℓ : ℝ) ^ (-(m : ℤ))) /
        ((ℓ : ℝ) - 2 + (ℓ : ℝ) ^ (1 - (m : ℤ))) < 1 := by
      rw [div_lt_one hden_pos]; linarith
    nlinarith

/-- $\beta_q$ is antitone in $q \in \mathbb{N}$:
$q_1 \le q_2 \implies \beta_{q_2} \le \beta_{q_1}$. -/
theorem exponentBeta_antitone : Antitone exponentBeta := by
  intro q₁ q₂ hle
  rw [exponentBeta_eq_prod, exponentBeta_eq_prod]
  let f (q ℓ : ℕ) : ℝ :=
    ((ℓ : ℝ) - 2) / ((ℓ : ℝ) - 1) + 1 / ((ℓ : ℝ) ^ primePowThresholdExp ℓ q * ((ℓ : ℝ) - 1))
  have hf_nonneg (q ℓ : ℕ) (hℓ : ℓ.Prime) : 0 ≤ f q ℓ := by
    have h2 : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ.two_le
    exact add_nonneg (div_nonneg (by linarith) (by linarith))
      (div_nonneg zero_le_one (mul_nonneg (pow_nonneg (by linarith) _) (by linarith)))
  have hf_le_one (q ℓ : ℕ) (hℓ : ℓ.Prime) : f q ℓ ≤ 1 := by
    have h1 : (1 : ℝ) ≤ (ℓ : ℝ) ^ primePowThresholdExp ℓ q :=
      one_le_pow₀ (by exact_mod_cast hℓ.one_lt.le)
    have h2 : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ.two_le
    have hℓ1_pos : (0 : ℝ) < (ℓ : ℝ) - 1 := by linarith
    have hsub : 1 - ((ℓ : ℝ) - 2) / ((ℓ : ℝ) - 1) = 1 / ((ℓ : ℝ) - 1) := by
      field_simp [hℓ1_pos.ne']; ring
    have hstep := one_div_le_one_div_of_le hℓ1_pos (le_mul_of_one_le_left hℓ1_pos.le h1)
    dsimp only [f]; linarith
  calc
    ∏ ℓ ∈ Nat.primesBelow q₂, f q₂ ℓ
      ≤ ∏ ℓ ∈ Nat.primesBelow q₁, f q₂ ℓ :=
        Finset.prod_le_prod_of_subset_of_le_one₀ (Nat.primesBelow_mono hle)
          (fun ℓ hℓ ↦ hf_nonneg q₂ ℓ (Nat.prime_of_mem_primesBelow hℓ))
          (fun ℓ hℓ _ ↦ hf_le_one q₂ ℓ (Nat.prime_of_mem_primesBelow hℓ))
    _ ≤ ∏ ℓ ∈ Nat.primesBelow q₁, f q₁ ℓ :=
        Finset.prod_le_prod₀ (fun ℓ hℓ ↦ hf_nonneg q₂ ℓ (Nat.prime_of_mem_primesBelow hℓ))
          fun ℓ hℓ ↦ by
            have hℓp := Nat.prime_of_mem_primesBelow hℓ
            have hℓ_lt₁ := Nat.lt_of_mem_primesBelow hℓ
            have hm_le : primePowThresholdExp ℓ q₁ ≤ primePowThresholdExp ℓ q₂ :=
              (le_primePowThresholdExp_iff hℓp.two_le (lt_of_lt_of_le hℓ_lt₁ hle)
                (one_le_primePowThresholdExp hℓp.two_le hℓ_lt₁)).mpr
                (lt_of_lt_of_le (pow_primePowThresholdExp_lt hℓp.two_le hℓ_lt₁) hle)
            have h2 : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓp.two_le
            have hℓ1_pos : (0 : ℝ) < (ℓ : ℝ) - 1 := by linarith
            have hdiv := one_div_le_one_div_of_le
              (mul_pos (pow_pos (Nat.cast_pos.mpr hℓp.pos) _) hℓ1_pos)
              (mul_le_mul_of_nonneg_right
                (pow_le_pow_right₀ (by exact_mod_cast hℓp.one_lt.le) hm_le) hℓ1_pos.le)
            dsimp only [f]; linarith

/-- For every $q \ge 3$, $\beta_q \le 1 / 2$. -/
theorem exponentBeta_le_half {q : ℕ} (hq3 : 3 ≤ q) : exponentBeta q ≤ 1 / 2 :=
  exponentBeta_three ▸ exponentBeta_antitone hq3

/-- For every $q \ge 5$, $\beta_q \le 1 / 6$. -/
theorem exponentBeta_le_one_sixth {q : ℕ} (hq5 : 5 ≤ q) : exponentBeta q ≤ 1 / 6 :=
  exponentBeta_five ▸ exponentBeta_antitone hq5

/-- For every $q \ge 3$, $\beta_q - \beta_{q^+} \le 1 / 6$. -/
theorem exponentBeta_sub_nextPrimePower_le_one_sixth {q : ℕ} (hq3 : 3 ≤ q) :
    exponentBeta q - exponentBeta (nextPrimePower q) ≤ 1 / 6 := by
  rcases eq_or_lt_of_le hq3 with rfl | hq4
  · rw [nextPrimePower_three, exponentBeta_three, exponentBeta_four]; norm_num
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hq4) with rfl | hq5
    · rw [nextPrimePower_four, exponentBeta_four, exponentBeta_five]; norm_num
    · linarith [exponentBeta_le_one_sixth (Nat.succ_le_of_lt hq5),
        exponentBeta_pos (nextPrimePower q)]

/-- For every $q \ge 3$, $\beta_q - \beta_{q^+} < 1 / 4$. -/
theorem exponentBeta_sub_nextPrimePower_lt_one_fourth {q : ℕ} (hq3 : 3 ≤ q) :
    exponentBeta q - exponentBeta (nextPrimePower q) < 1 / 4 :=
  lt_of_le_of_lt (exponentBeta_sub_nextPrimePower_le_one_sixth hq3) (by norm_num)

/-! ### 3. Section 6: character decomposition, `Lemma 6.3`, and `Lemma 6.4` -/

/-- **Remark 6.2**: the $\ell$-primary component $\chi_\ell$ of a
Dirichlet character $\chi \bmod Q_q$, obtained by restricting $\chi$ along the CRT coordinate
embedding at $\ell < q$. -/
noncomputable def charComponent (q : ℕ) (χ : DirichletCharacter ℂ (modulusQ q))
    (ℓ : Nat.primesBelow q) :
    DirichletCharacter ℂ (ℓ.1 ^ (primePowThresholdExp ℓ.1 q + 1)) :=
  MulChar.ofUnitHom <|
    (χ.toUnitHom.comp (crtUnitsEquiv q).symm.toMonoidHom).comp
      (MonoidHom.mulSingle
        (fun p : Nat.primesBelow q ↦ (ZMod (p.1 ^ (primePowThresholdExp p.1 q + 1)))ˣ) ℓ)

/-- Definitional unfolding of `charComponent`. -/
theorem charComponent_def (q : ℕ) (χ : DirichletCharacter ℂ (modulusQ q))
    (ℓ : Nat.primesBelow q) :
    charComponent q χ ℓ =
      MulChar.ofUnitHom
        ((χ.toUnitHom.comp (crtUnitsEquiv q).symm.toMonoidHom).comp
          (MonoidHom.mulSingle
            (fun p : Nat.primesBelow q ↦ (ZMod (p.1 ^ (primePowThresholdExp p.1 q + 1)))ˣ) ℓ)) := by
  rfl

/-- Evaluation of `charComponent q χ ℓ` at a unit modulo $\ell^{m(\ell, q) + 1}$. -/
@[simp, grind =]
theorem charComponent_apply_unit (q : ℕ) (χ : DirichletCharacter ℂ (modulusQ q))
    (ℓ : Nat.primesBelow q) (u : (ZMod (ℓ.1 ^ (primePowThresholdExp ℓ.1 q + 1)))ˣ) :
    charComponent q χ ℓ (u : ZMod (ℓ.1 ^ (primePowThresholdExp ℓ.1 q + 1))) =
      χ ((crtUnitsEquiv q).symm (Pi.mulSingle ℓ u) : ZMod (modulusQ q)) := by
  rw [charComponent_def, MulChar.ofUnitHom_coe]; rfl

/-- **Remark 6.2**: for every unit $u \in M_{Q_q}$,
$\chi(u) = \prod_{\ell < q} \chi_\ell(u_\ell)$. -/
theorem charComponent_apply_prod (q : ℕ) (χ : DirichletCharacter ℂ (modulusQ q))
    (u : (ZMod (modulusQ q))ˣ) :
    χ (u : ZMod (modulusQ q)) =
      ∏ ℓ : Nat.primesBelow q,
        charComponent q χ ℓ
          ((crtUnitsEquiv q u ℓ : (ZMod (ℓ.1 ^ (primePowThresholdExp ℓ.1 q + 1)))ˣ) :
            ZMod (ℓ.1 ^ (primePowThresholdExp ℓ.1 q + 1))) := by
  have hu : u = ∏ ℓ : Nat.primesBelow q,
      (crtUnitsEquiv q).symm (Pi.mulSingle ℓ (crtUnitsEquiv q u ℓ)) := by
    apply (crtUnitsEquiv q).injective
    rw [map_prod]
    simp_rw [MulEquiv.apply_symm_apply]
    exact (Finset.univ_prod_mulSingle (crtUnitsEquiv q u)).symm
  have hprod_val : (u : ZMod (modulusQ q)) = ∏ ℓ : Nat.primesBelow q,
      ((crtUnitsEquiv q).symm (Pi.mulSingle ℓ (crtUnitsEquiv q u ℓ)) : ZMod (modulusQ q)) := by
    conv_lhs => rw [hu]
    exact map_prod (Units.coeHom (ZMod (modulusQ q))) _ Finset.univ
  rw [hprod_val, map_prod χ]
  exact Finset.prod_congr rfl fun ℓ _ ↦ (charComponent_apply_unit q χ ℓ _).symm

/-- `charComponent` maps the principal character to the principal character. -/
@[simp] theorem charComponent_one (q : ℕ) (ℓ : Nat.primesBelow q) : charComponent q 1 ℓ = 1 := by
  ext u; rw [charComponent_apply_unit, MulChar.one_apply_coe, MulChar.one_apply_coe]

/-- `charComponent` preserves products of Dirichlet characters. -/
@[simp] theorem charComponent_mul (q : ℕ) (χ ψ : DirichletCharacter ℂ (modulusQ q))
    (ℓ : Nat.primesBelow q) :
    charComponent q (χ * ψ) ℓ = charComponent q χ ℓ * charComponent q ψ ℓ := by
  ext u; simp [charComponent_apply_unit]

/-- `charComponent` preserves inverses of Dirichlet characters. -/
@[simp] theorem charComponent_inv (q : ℕ) (χ : DirichletCharacter ℂ (modulusQ q))
    (ℓ : Nat.primesBelow q) :
    charComponent q χ⁻¹ ℓ = (charComponent q χ ℓ)⁻¹ := by
  ext u; rw [charComponent_apply_unit, MulChar.inv_apply_eq_inv, MulChar.inv_apply_eq_inv,
    charComponent_apply_unit]

/-- `charComponent` preserves natural-number powers of Dirichlet characters. -/
@[simp] theorem charComponent_pow (q : ℕ) (χ : DirichletCharacter ℂ (modulusQ q))
    (ℓ : Nat.primesBelow q) (n : ℕ) :
    charComponent q (χ ^ n) ℓ = (charComponent q χ ℓ) ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ χ k, pow_succ (charComponent q χ ℓ) k, charComponent_mul, ih]

/-- **Remark 6.2**: the multiplicative equivalence splitting
Dirichlet characters modulo $Q_q$ into tuples of prime-power characters modulo
$\ell^{m(\ell, q) + 1}$. -/
noncomputable def charComponentEquiv (q : ℕ) :
    DirichletCharacter ℂ (modulusQ q) ≃*
      ∀ ℓ : Nat.primesBelow q,
        DirichletCharacter ℂ (ℓ.1 ^ (primePowThresholdExp ℓ.1 q + 1)) where
  toFun χ ℓ := charComponent q χ ℓ
  invFun f := MulChar.ofUnitHom
    { toFun := fun u ↦ ∏ ℓ : Nat.primesBelow q, (f ℓ).toUnitHom (crtUnitsEquiv q u ℓ)
      map_one' := by simp
      map_mul' := fun u v ↦ by simp [Finset.prod_mul_distrib] }
  left_inv χ := by
    ext u; rw [MulChar.ofUnitHom_coe]
    change (Units.coeHom ℂ
        (∏ ℓ : Nat.primesBelow q, (charComponent q χ ℓ).toUnitHom (crtUnitsEquiv q u ℓ))) =
      χ (u : ZMod (modulusQ q))
    rw [map_prod (Units.coeHom ℂ)]; exact (charComponent_apply_prod q χ u).symm
  right_inv f := by
    ext ℓ u; rw [charComponent_apply_unit, MulChar.ofUnitHom_coe]
    change (Units.coeHom ℂ (∏ p : Nat.primesBelow q,
        (f p).toUnitHom (crtUnitsEquiv q ((crtUnitsEquiv q).symm (Pi.mulSingle ℓ u)) p))) =
      f ℓ (u : ZMod _)
    simp_rw [MulEquiv.apply_symm_apply]
    rw [map_prod (Units.coeHom ℂ), Finset.prod_eq_single ℓ]
    · simp
    · intro p _ hp; simp [Pi.mulSingle_eq_of_ne hp]
    · intro h; exact absurd (Finset.mem_univ ℓ) h
  map_mul' χ ψ := by
    ext ℓ u; exact congrFun (congrArg DFunLike.coe (charComponent_mul q χ ψ ℓ)) _

/-- Forward-map evaluation of `charComponentEquiv`. -/
@[simp, grind =] theorem charComponentEquiv_apply (q : ℕ)
    (χ : DirichletCharacter ℂ (modulusQ q)) (ℓ : Nat.primesBelow q) :
    charComponentEquiv q χ ℓ = charComponent q χ ℓ := by rfl

/-- Compatibility with `DirichletCharacter.exactDivisorFst` along the exact divisor
$\ell^{m(\ell, q) + 1} \parallel Q_q$. -/
theorem charComponent_eq_exactDivisorFst (q : ℕ) (χ : DirichletCharacter ℂ (modulusQ q))
    (ℓ : Nat.primesBelow q) :
    charComponent q χ ℓ =
      DirichletCharacter.exactDivisorFst (isExactDivisor_primePow_modulusQ ℓ.2) χ := by
  set h := isExactDivisor_primePow_modulusQ ℓ.2
  ext u; rw [charComponent_apply_unit, DirichletCharacter.exactDivisorFst_apply_unit]; congr 2
  apply (crtUnitsEquiv q).injective; rw [MulEquiv.apply_symm_apply]
  ext p; rw [crtUnitsEquiv_apply_val]
  by_cases hp : p = ℓ
  · subst hp; rw [Pi.mulSingle_eq_same]
    have h1 := h.unitsEquivProd_apply_fst (h.unitsEquivProd.symm (u, 1))
    rw [MulEquiv.apply_symm_apply] at h1; exact congrArg Units.val h1
  · rw [Pi.mulSingle_eq_of_ne hp, Units.val_one]
    have h2 := h.unitsEquivProd_apply_snd (h.unitsEquivProd.symm (u, 1))
    rw [MulEquiv.apply_symm_apply] at h2
    have hdiv : p.1 ^ (primePowThresholdExp p.1 q + 1) ∣
        modulusQ q / ℓ.1 ^ (primePowThresholdExp ℓ.1 q + 1) := by
      have hmul : modulusQ q = ℓ.1 ^ (primePowThresholdExp ℓ.1 q + 1) *
          ∏ r ∈ (Nat.primesBelow q).erase ℓ.1, r ^ (primePowThresholdExp r q + 1) := by
        rw [modulusQ_def, ← Finset.mul_prod_erase _ _ ℓ.2]
      rw [hmul, Nat.mul_div_cancel_left _ (pow_pos (Nat.prime_of_mem_primesBelow ℓ.2).pos _)]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨fun heq ↦ hp (Subtype.ext heq), p.2⟩)
    have hcomp := RingHom.congr_fun (RingHom.ext_zmod
      (ZMod.castHom (primePow_dvd_modulusQ p.2)
        (ZMod (p.1 ^ (primePowThresholdExp p.1 q + 1))))
      ((ZMod.castHom hdiv (ZMod (p.1 ^ (primePowThresholdExp p.1 q + 1)))).comp
        (ZMod.castHom (Nat.div_dvd_of_dvd h.dvd)
          (ZMod (modulusQ q / ℓ.1 ^ (primePowThresholdExp ℓ.1 q + 1))))))
      (h.unitsEquivProd.symm (u, 1) : ZMod (modulusQ q))
    rw [hcomp, RingHom.comp_apply, show ZMod.castHom (Nat.div_dvd_of_dvd h.dvd)
        (ZMod (modulusQ q / ℓ.1 ^ (primePowThresholdExp ℓ.1 q + 1)))
        (h.unitsEquivProd.symm (u, 1) : ZMod (modulusQ q)) = 1 from congrArg Units.val h2.symm,
      map_one]

/-- **Equation `(6.1)`**:
$\sum_{b \in \mathcal{B}_q} \chi(b) = \prod_{\ell < q} \sum_{b_\ell \in \mathcal{B}_{\ell, q}}
\chi_\ell(b_\ell)$. -/
theorem sum_allowedResidues_eq_prod (q : ℕ) (χ : DirichletCharacter ℂ (modulusQ q)) :
    ∑ b ∈ allowedResidues q, χ (b : ZMod (modulusQ q)) =
      ∏ ℓ : Nat.primesBelow q,
        have : NeZero (ℓ.1 ^ (primePowThresholdExp ℓ.1 q + 1)) :=
          neZero_primePow_of_mem_primesBelow ℓ.2
        ∑ bℓ ∈ allowedUnitModPrimePow ℓ.1 q,
          charComponent q χ ℓ (bℓ : ZMod (ℓ.1 ^ (primePowThresholdExp ℓ.1 q + 1))) := by
  let B (ℓ : Nat.primesBelow q) : Finset (ZMod (ℓ.1 ^ (primePowThresholdExp ℓ.1 q + 1)))ˣ :=
    have : NeZero (ℓ.1 ^ (primePowThresholdExp ℓ.1 q + 1)) :=
      neZero_primePow_of_mem_primesBelow ℓ.2
    allowedUnitModPrimePow ℓ.1 q
  rw [allowedResidues_eq_map_piFinset, Finset.sum_map]
  have h1 : ∀ f ∈ Fintype.piFinset B,
      χ (((crtUnitsEquiv q).symm.toEquiv.toEmbedding f : (ZMod (modulusQ q))ˣ) :
          ZMod (modulusQ q)) =
        ∏ ℓ : Nat.primesBelow q,
          charComponent q χ ℓ (f ℓ : ZMod (ℓ.1 ^ (primePowThresholdExp ℓ.1 q + 1))) := by
    intro f _
    change χ ((crtUnitsEquiv q).symm f : ZMod (modulusQ q)) = _
    rw [charComponent_apply_prod]; simp_rw [MulEquiv.apply_symm_apply]
  rw [Finset.sum_congr rfl h1]
  have h2 : (∏ ℓ : Nat.primesBelow q, ∑ bℓ ∈ B ℓ,
      charComponent q χ ℓ (bℓ : ZMod (ℓ.1 ^ (primePowThresholdExp ℓ.1 q + 1)))) =
      ∑ g : (∀ ℓ : Nat.primesBelow q, B ℓ),
        ∏ ℓ : Nat.primesBelow q,
          charComponent q χ ℓ ((g ℓ).1 : ZMod (ℓ.1 ^ (primePowThresholdExp ℓ.1 q + 1))) := by
    let F (ℓ : Nat.primesBelow q) (x : B ℓ) : ℂ :=
      charComponent q χ ℓ (x.1 : ZMod (ℓ.1 ^ (primePowThresholdExp ℓ.1 q + 1)))
    rw [← Fintype.prod_sum F]
    exact Finset.prod_congr rfl fun ℓ _ ↦ (Finset.sum_coe_sort (B ℓ)
      (fun x ↦ charComponent q χ ℓ (x : ZMod _))).symm
  rw [h2]; symm
  refine Finset.sum_bij (fun g _ ↦ fun ℓ ↦ (g ℓ).1)
    (fun g _ ↦ Fintype.mem_piFinset.mpr fun ℓ ↦ (g ℓ).2)
    (fun _ _ _ _ h ↦ funext fun ℓ ↦ Subtype.ext (congrFun h ℓ))
    (fun f hf ↦ ⟨fun ℓ ↦ ⟨f ℓ, Fintype.mem_piFinset.mp hf ℓ⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

private lemma sum_units_eq_sum_zmod {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    ∑ b : (ZMod N)ˣ, χ (b : ZMod N) = ∑ a : ZMod N, χ a := by
  symm
  rw [← Finset.sum_subset
    (Finset.subset_univ (Finset.univ.image (Units.val : (ZMod N)ˣ → ZMod N)))]
  · exact Finset.sum_image (fun _ _ _ _ h ↦ Units.ext h)
  · intro a _ ha
    exact χ.map_nonunit fun hu ↦
      ha (Finset.mem_image.mpr ⟨hu.unit, Finset.mem_univ _, hu.unit_spec⟩)

/-- **Lemma 6.3**: for a prime $\ell$, $q \in \mathbb{N}$, and any
Dirichlet character $\chi \bmod \ell^{m(\ell, q) + 1}$,
$\sum_{b \in \mathcal{B}_{\ell, q}} \chi(b) =
\mathbf{1}_{\chi = \chi_0}\,\ell^{m(\ell, q)}(\ell - 1) -
\mathbf{1}_{\chi^{\ell - 1} = \chi_0}\,\ell^{m(\ell, q)} + 1$. -/
theorem sum_allowedUnitModPrimePow_char {ℓ q : ℕ} (hℓ : ℓ.Prime)
    [NeZero (ℓ ^ (primePowThresholdExp ℓ q + 1))]
    (χ : DirichletCharacter ℂ (ℓ ^ (primePowThresholdExp ℓ q + 1))) :
    let _ := Classical.propDecidable (χ = 1)
    let _ := Classical.propDecidable (χ ^ (ℓ - 1) = 1)
    ∑ b ∈ allowedUnitModPrimePow ℓ q,
        χ (b : ZMod (ℓ ^ (primePowThresholdExp ℓ q + 1))) =
      (((if χ = 1 then ((ℓ ^ primePowThresholdExp ℓ q * (ℓ - 1) : ℕ) : ℤ) else 0) -
        (if χ ^ (ℓ - 1) = 1 then
          ((ℓ ^ primePowThresholdExp ℓ q : ℕ) : ℤ) else 0) + 1 : ℤ) : ℂ) := by
  classical
  let Hfin : Finset (ZMod (ℓ ^ (primePowThresholdExp ℓ q + 1)))ˣ :=
    Finset.univ.filter (· ∈ unitSubgroupOneModPrime ℓ q)
  have h1H : (1 : (ZMod (ℓ ^ (primePowThresholdExp ℓ q + 1)))ˣ) ∈ Hfin :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (unitSubgroupOneModPrime ℓ q).one_mem⟩
  have hdisj : Disjoint (Finset.univ \ Hfin) {1} :=
    Finset.disjoint_singleton_right.mpr fun h ↦ (Finset.mem_sdiff.mp h).2 h1H
  have hsplit : ∑ b ∈ allowedUnitModPrimePow ℓ q, χ (b : ZMod _) =
      (∑ b : (ZMod (ℓ ^ (primePowThresholdExp ℓ q + 1)))ˣ, χ (b : ZMod _)) -
        (∑ b ∈ Hfin, χ (b : ZMod _)) + 1 := by
    rw [allowedUnitModPrimePow_def, Finset.sum_union hdisj, Finset.sum_singleton,
      Units.val_one, map_one]
    have hsdiff : (∑ b ∈ Finset.univ \ Hfin, χ (b : ZMod _)) + (∑ b ∈ Hfin, χ (b : ZMod _)) =
        ∑ b : (ZMod (ℓ ^ (primePowThresholdExp ℓ q + 1)))ˣ, χ (b : ZMod _) := by
      rw [← Finset.sum_union disjoint_sdiff_self_left,
        Finset.sdiff_union_of_subset (Finset.subset_univ Hfin)]
    linear_combination hsdiff
  have hsum_full : ∑ b : (ZMod (ℓ ^ (primePowThresholdExp ℓ q + 1)))ˣ, χ (b : ZMod _) =
      if χ = 1 then ((ℓ ^ primePowThresholdExp ℓ q * (ℓ - 1) : ℕ) : ℂ) else 0 := by
    rw [sum_units_eq_sum_zmod]
    split_ifs with h1
    · subst h1; rw [MulChar.sum_one_eq_card_units, ZMod.card_units_eq_totient,
        Nat.totient_prime_pow_succ hℓ]
    · exact MulChar.sum_eq_zero_of_ne_one h1
  have hsum_H : ∑ b ∈ Hfin, χ (b : ZMod _) =
      if χ ^ (ℓ - 1) = 1 then ((ℓ ^ primePowThresholdExp ℓ q : ℕ) : ℂ) else 0 := by
    split_ifs with hpow
    · have hall : ∀ b ∈ Hfin, χ (b : ZMod _) = 1 := fun b hb ↦ by
        obtain ⟨a, rfl⟩ :=
          (unitSubgroupOneModPrime_eq_pow_range hℓ b).mp (Finset.mem_filter.mp hb).2
        have h1 : (χ ^ (ℓ - 1)) (a : ZMod _) = 1 := by rw [hpow, MulChar.one_apply_coe]
        rw [MulChar.pow_apply_coe] at h1
        simpa [Units.val_pow_eq_pow_val, map_pow] using h1
      rw [Finset.sum_congr rfl hall, Finset.sum_const, nsmul_eq_mul, mul_one,
        show Hfin.card = Nat.card (unitSubgroupOneModPrime ℓ q) by
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype],
        card_unitSubgroupOneModPrime_eq hℓ]
    · have hex : ∃ c : (ZMod (ℓ ^ (primePowThresholdExp ℓ q + 1)))ˣ,
          (χ ^ (ℓ - 1)) (c : ZMod _) ≠ 1 := by
        by_contra hno; push Not at hno
        exact hpow (MulChar.ext fun c ↦ by rw [MulChar.one_apply_coe]; exact hno c)
      obtain ⟨c, hc⟩ := hex
      let g : (ZMod (ℓ ^ (primePowThresholdExp ℓ q + 1)))ˣ := c ^ (ℓ - 1)
      have hgH : g ∈ unitSubgroupOneModPrime ℓ q :=
        (unitSubgroupOneModPrime_eq_pow_range hℓ g).mpr ⟨c, rfl⟩
      have hshift : χ (g : ZMod _) * ∑ b ∈ Hfin, χ (b : ZMod _) = ∑ b ∈ Hfin, χ (b : ZMod _) := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun b _ ↦ g * b)
          (fun b hb ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (unitSubgroupOneModPrime ℓ q).mul_mem hgH (Finset.mem_filter.mp hb).2⟩)
          (fun _ _ _ _ h ↦ mul_left_cancel h)
          (fun b hb ↦ ⟨g⁻¹ * b, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (unitSubgroupOneModPrime ℓ q).mul_mem
              ((unitSubgroupOneModPrime ℓ q).inv_mem hgH) (Finset.mem_filter.mp hb).2⟩, by simp⟩)
          (fun b _ ↦ by rw [Units.val_mul, map_mul])
      have hg_ne1 : χ (g : ZMod _) ≠ 1 := by
        rw [MulChar.pow_apply_coe] at hc; simpa [g, Units.val_pow_eq_pow_val, map_pow] using hc
      have hzero : (1 - χ (g : ZMod _)) * ∑ b ∈ Hfin, χ (b : ZMod _) = 0 := by
        linear_combination -hshift
      exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hg_ne1.symm)
  rw [hsplit, hsum_full, hsum_H]; push_cast; split_ifs <;> simp

/-- **Lemma 6.3**, $\ell = 2$ specialization:
$\sum_{b \in \mathcal{B}_{2, q}} \chi(b) = 1$ for every Dirichlet character
$\chi \bmod 2^{m(2, q) + 1}$. -/
theorem sum_allowedUnitModPrimePow_two_char (q : ℕ)
    [NeZero (2 ^ (primePowThresholdExp 2 q + 1))]
    (χ : DirichletCharacter ℂ (2 ^ (primePowThresholdExp 2 q + 1))) :
    ∑ b ∈ allowedUnitModPrimePow 2 q,
        χ (b : ZMod (2 ^ (primePowThresholdExp 2 q + 1))) = 1 := by
  rw [allowedUnitModPrimePow_two, Finset.sum_singleton, Units.val_one, map_one]

/-- The explicit integer value of $\sum_{b \in \mathcal{B}_q} \chi(b)$ from eq. `(6.1)` and
Lemma 6.3. -/
noncomputable def allowedResiduesCharSumInt (q : ℕ)
    (χ : DirichletCharacter ℂ (modulusQ q)) : ℤ :=
  ∏ ℓ : Nat.primesBelow q,
    let _ := Classical.propDecidable (charComponent q χ ℓ = 1)
    let _ := Classical.propDecidable (charComponent q χ ℓ ^ (ℓ.1 - 1) = 1)
    ((if charComponent q χ ℓ = 1 then
        ((ℓ.1 ^ primePowThresholdExp ℓ.1 q * (ℓ.1 - 1) : ℕ) : ℤ)
      else 0) -
     (if charComponent q χ ℓ ^ (ℓ.1 - 1) = 1 then
        ((ℓ.1 ^ primePowThresholdExp ℓ.1 q : ℕ) : ℤ)
      else 0) + 1)

/-- Definitional unfolding of `allowedResiduesCharSumInt`. -/
theorem allowedResiduesCharSumInt_def (q : ℕ) (χ : DirichletCharacter ℂ (modulusQ q)) :
    allowedResiduesCharSumInt q χ =
      ∏ ℓ : Nat.primesBelow q,
        let _ := Classical.propDecidable (charComponent q χ ℓ = 1)
        let _ := Classical.propDecidable (charComponent q χ ℓ ^ (ℓ.1 - 1) = 1)
        ((if charComponent q χ ℓ = 1 then
            ((ℓ.1 ^ primePowThresholdExp ℓ.1 q * (ℓ.1 - 1) : ℕ) : ℤ)
          else 0) -
         (if charComponent q χ ℓ ^ (ℓ.1 - 1) = 1 then
            ((ℓ.1 ^ primePowThresholdExp ℓ.1 q : ℕ) : ℤ)
          else 0) + 1) := by rfl

/-- `allowedResiduesCharSumInt` is invariant under character inversion. -/
@[simp] theorem allowedResiduesCharSumInt_inv (q : ℕ)
    (χ : DirichletCharacter ℂ (modulusQ q)) :
    allowedResiduesCharSumInt q χ⁻¹ = allowedResiduesCharSumInt q χ := by
  classical
  rw [allowedResiduesCharSumInt_def, allowedResiduesCharSumInt_def]
  refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
  simp only [charComponent_inv, inv_eq_one, inv_pow]

/-- Combined eq. `(6.1)` and `Lemma 6.3`: $\sum_{b \in \mathcal{B}_q} \chi(b)$ equals the
integer `allowedResiduesCharSumInt q χ`. -/
theorem sum_allowedResidues_char_eq_int (q : ℕ) (χ : DirichletCharacter ℂ (modulusQ q)) :
    ∑ b ∈ allowedResidues q, χ (b : ZMod (modulusQ q)) =
      (allowedResiduesCharSumInt q χ : ℂ) := by
  rw [sum_allowedResidues_eq_prod, allowedResiduesCharSumInt_def, Int.cast_prod]
  refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
  have : NeZero (ℓ.1 ^ (primePowThresholdExp ℓ.1 q + 1)) :=
    neZero_primePow_of_mem_primesBelow ℓ.2
  exact sum_allowedUnitModPrimePow_char (Nat.prime_of_mem_primesBelow ℓ.2) (charComponent q χ ℓ)

/-- Because `allowedResiduesCharSumInt q χ` is an integer, the conjugated sum
$\sum_{b \in \mathcal{B}_q} \overline{\chi}(b)$ equals the same integer. -/
theorem sum_allowedResidues_conj_char_eq_int (q : ℕ) (χ : DirichletCharacter ℂ (modulusQ q)) :
    ∑ b ∈ allowedResidues q, starRingEnd ℂ (χ (b : ZMod (modulusQ q))) =
      (allowedResiduesCharSumInt q χ : ℂ) := by
  rw [← map_sum, sum_allowedResidues_char_eq_int, map_intCast]

/-- **Lemma 6.4**, algebraic form: for any finite subgroup $H$ of
Dirichlet characters modulo $Q$, any $p$ coprime to $Q$, and any $z \in \mathbb{C}$, with
$k = \#\{\chi(p) \mid \chi \in H\}$,
$\prod_{\chi \in H} (1 - \chi(p) z) = (1 - z^k)^{\#H / k}$. -/
theorem prod_subgroup_one_sub_char_mul {Q : ℕ} (H : Subgroup (DirichletCharacter ℂ Q))
    [Fintype H] [DecidableEq ℂ] {p : ℕ} (hp : p.Coprime Q) (z : ℂ) :
    let k := (Finset.image (fun χ : H ↦ χ.1 p) Finset.univ).card
    ∏ χ : H, (1 - χ.1 p * z) = (1 - z ^ k) ^ (Fintype.card H / k) := by
  classical
  let u : (ZMod Q)ˣ := ZMod.unitOfCoprime p hp
  have hu : (u : ZMod Q) = (p : ZMod Q) := ZMod.coe_unitOfCoprime p hp
  let φ : H →* ℂˣ :=
    { toFun := fun χ ↦ χ.1.toUnitHom u
      map_one' := Units.ext (by simp)
      map_mul' := fun _ _ ↦ Units.ext (by simp) }
  have hφ_val (χ : H) : (φ χ : ℂ) = χ.1 p := by
    change (χ.1.toUnitHom u : ℂ) = χ.1 (p : ZMod Q); rw [MulChar.coe_toUnitHom, hu]
  set S : Finset ℂ := Finset.image (fun χ : H ↦ χ.1 p) Finset.univ
  set k : ℕ := S.card
  have hk_pos : 0 < k :=
    Finset.card_pos.mpr ⟨(1 : H).1 p, Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩⟩
  have hcard_range : Fintype.card φ.range = k := by
    refine Finset.card_bij (fun w _ ↦ (w.1 : ℂ))
      (fun w _ ↦ by
        rcases w.2 with ⟨χ, hχ⟩
        exact Finset.mem_image.mpr ⟨χ, Finset.mem_univ _, by rw [← hφ_val, hχ]⟩)
      (fun _ _ _ _ h ↦ Subtype.ext (Units.ext h))
      (fun ζ hζ ↦ by
        rcases Finset.mem_image.mp hζ with ⟨χ, _, rfl⟩
        exact ⟨⟨φ χ, ⟨χ, rfl⟩⟩, Finset.mem_univ _, hφ_val χ⟩)
  have hS_sub : S ⊆ Polynomial.nthRootsFinset k (1 : ℂ) := fun ζ hζ ↦ by
    rcases Finset.mem_image.mp hζ with ⟨χ, _, rfl⟩
    rw [Polynomial.mem_nthRootsFinset hk_pos, ← hφ_val χ]
    have hpow := pow_card_eq_one (x := (⟨φ χ, ⟨χ, rfl⟩⟩ : φ.range))
    rw [hcard_range] at hpow
    simpa [Units.val_pow_eq_pow_val] using congrArg Units.val (congrArg Subtype.val hpow)
  have hζ_prim : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / k)) k :=
    Complex.isPrimitiveRoot_exp k hk_pos.ne'
  have hprod_S : ∏ ζ ∈ S, (1 - ζ * z) = 1 - z ^ k := by
    rw [Finset.eq_of_subset_of_card_le hS_sub (by rw [hζ_prim.card_nthRootsFinset]),
      ← hζ_prim.pow_sub_pow_eq_prod_sub_mul hk_pos (x := (1 : ℂ)) (y := z), one_pow]
  have hker_eq : Nat.card φ.ker = Fintype.card H / k := by
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card (α := φ.range), hcard_range] at hlag
    rw [hlag, Nat.mul_div_cancel_left _ hk_pos]
  have hfiber (ζ : ℂ) (hζ : ζ ∈ S) :
      (Finset.univ.filter fun χ : H ↦ χ.1 p = ζ).card = Fintype.card H / k := by
    rcases Finset.mem_image.mp hζ with ⟨χ₀, _, rfl⟩
    rw [← hker_eq, Nat.card_eq_fintype_card]
    refine Finset.card_bij (fun χ hχ ↦ ⟨χ₀⁻¹ * χ, by
        rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one]
        exact Units.ext (by rw [hφ_val, hφ_val]; exact (Finset.mem_filter.mp hχ).2.symm)⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ mul_left_cancel (Subtype.ext_iff.mp h))
      (fun ⟨ψ, hψ⟩ _ ↦ ⟨χ₀ * ψ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [← hφ_val, map_mul, MonoidHom.mem_ker.mp hψ, mul_one, hφ_val]⟩,
        Subtype.ext (by simp)⟩)
  calc
    ∏ χ : H, (1 - χ.1 p * z)
      = ∏ ζ ∈ S, ∏ χ ∈ Finset.univ.filter (fun χ : H ↦ χ.1 p = ζ), (1 - χ.1 p * z) := by
        rw [Finset.prod_fiberwise_of_maps_to
          (fun χ _ ↦ Finset.mem_image.mpr ⟨χ, Finset.mem_univ _, rfl⟩)]
    _ = ∏ ζ ∈ S, (1 - ζ * z) ^ (Fintype.card H / k) :=
        Finset.prod_congr rfl fun ζ hζ ↦ by
          rw [Finset.prod_congr rfl (fun χ hχ ↦ by rw [(Finset.mem_filter.mp hχ).2]),
            Finset.prod_const, hfiber ζ hζ]
    _ = (∏ ζ ∈ S, (1 - ζ * z)) ^ (Fintype.card H / k) := Finset.prod_pow _ _ _
    _ = (1 - z ^ k) ^ (Fintype.card H / k) := by rw [hprod_S]

/-- **Lemma 6.4**, Dirichlet-series specialization: for any finite
subgroup $H$ of Dirichlet characters modulo $Q$, any prime $p \nmid Q$, and any $s \in \mathbb{C}$,
with $k = \#\{\chi(p) \mid \chi \in H\}$,
$\prod_{\chi \in H} (1 - \chi(p) p^{-s}) = (1 - p^{-ks})^{\#H / k}$. -/
theorem prod_subgroup_one_sub_char_cpow {Q : ℕ} (H : Subgroup (DirichletCharacter ℂ Q))
    [Fintype H] [DecidableEq ℂ] {p : ℕ} (hp : p.Prime) (hpQ : ¬(p ∣ Q)) (s : ℂ) :
    let k := (Finset.image (fun χ : H ↦ χ.1 p) Finset.univ).card
    ∏ χ : H, (1 - χ.1 p * (p : ℂ) ^ (-s)) =
      (1 - (p : ℂ) ^ (-(k : ℂ) * s)) ^ (Fintype.card H / k) := by
  have h := prod_subgroup_one_sub_char_mul H (hp.coprime_iff_not_dvd.mpr hpQ) ((p : ℂ) ^ (-s))
  dsimp only at h ⊢; rw [h]
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hpow : ∀ n : ℕ, ((p : ℂ) ^ (-s)) ^ n = (p : ℂ) ^ (-(n : ℂ) * s) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ih, ← Complex.cpow_add _ _ hp_ne]; congr 1; push_cast; ring
  rw [hpow]

end Papers.arxiv_2403_02548

end
