module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Danchev, Arash Javan, Omid
   Hasanzadeh, Ahmad Moussavi, "Rings with $u-1$ Quasinilpotent for Each Unit $u$",
   arXiv:2402.15455v1, https://arxiv.org/abs/2402.15455, DOI:
   https://doi.org/10.1142/s0219498825502470. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Idempotents.VonNeumannRegular.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.LocalRing.Defs
public import Mathlib.RingTheory.SimpleModule.Basic
public import Papers.arxiv_2402_15455.BasicConstructions
public import Papers.arxiv_2402_15455.TwoPrimalAndUnits
public import TauCeti.RingTheory.Idempotents.Corner.Basic
import PaperLib.RingTheory.Idempotents.Peirce
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import TauCeti.RingTheory.Jacobson.Basic
import TauCeti.RingTheory.LocalRing.Basic
import TauCeti.RingTheory.LocalRing.Residue
import TauCeti.RingTheory.Semisimple.Wedderburn.Presentation

/-!
# Structural Properties of UQ Rings and Semipotent Characterizations

This module formalizes the structural lemmas, classification theorems for $\mathbb{Z}_n$, division
rings, local rings, and semisimple rings, and the semipotent and von Neumann regular equivalences
in Section 3 of `arXiv:2402.15455v1` (*Rings with $u - 1$ quasinilpotent for each unit $u$*, by
Peter Danchev, Arash Javan, Omid Hasanzadeh, and Ahmad Moussavi), proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2402_15455.IsUQRing.add_ne_one_of_isUnit`,
  `Papers.arxiv_2402_15455.IsUQRing.quotient_jacobson_add_ne_one_of_isUnit`: in any nontrivial
  UQ ring $R$, no two units of $R$ or of $R / J(R)$ sum to $1$.
- `Papers.arxiv_2402_15455.IsUQRing.isQuasinilpotent_two`,
  `Papers.arxiv_2402_15455.IsUQRing.two_mem_jacobson`,
  `Papers.arxiv_2402_15455.IsUQRing.isQuasinilpotent_iff_sq`,
  `Papers.arxiv_2402_15455.IsUQRing.mul_mem_quasinilpotentSet_of_add_closed`,
  `Papers.arxiv_2402_15455.IsUQRing.add_mem_quasinilpotentSet_iff_exists_nonUnitalSubring`:
  $2 \in QN(R)$ and $2 \in J(R)$, equivalence $x \in QN(R) \iff x^2 \in QN(R)$, and subring
  characterization of additive closure of $QN(R)$ in UQ rings.
- `Papers.arxiv_2402_15455.isUQRing_zmod_iff`: $\mathbb{Z}_n$ is a UQ ring if and only if
  $n = 2^k$ for some $k \in \mathbb{N}$.
- `Papers.arxiv_2402_15455.IsUQRing.ringEquivZModTwoOfDivisionRing`,
  `Papers.arxiv_2402_15455.IsUQRing.nonempty_ringEquiv_zmod_two_of_divisionRing`,
  `Papers.arxiv_2402_15455.IsUQRing.nonempty_quotient_jacobson_ringEquiv_zmod_two_of_isLocalRing`,
  `Papers.arxiv_2402_15455.isUQRing_iff_isUniquelyCleanRing_of_isLocalRing`,
  `Papers.arxiv_2402_15455.IsUQRing.exists_ringEquiv_pi_zmod_two_of_isSemisimpleRing`:
  classifications of division, local, and semisimple UQ rings.
- `Papers.arxiv_2402_15455.isSemipotentRing_quotient_jacobson`,
  `Papers.arxiv_2402_15455.IsSemipotentRing.exists_corner_equiv_matrix_two_of_sq_eq_zero`,
  `Papers.arxiv_2402_15455.isSemipotentRing_uq_tfae`: semipotent quotient inheritance,
  Levitzki's $2 \times 2$ corner matrix construction for square-zero elements, and the five-way
  equivalence for semipotent rings.
- `Papers.arxiv_2402_15455.isVonNeumannRegular_uq_tfae`: equivalence of UQ, UJ, UU, and Boolean
  conditions for von Neumann regular rings.

## Source correspondence

- `main.tex` Section 3 (`arXiv:2402.15455v1`):
  - `\label{sum two unit}` (lines 513–526): `IsUQRing.add_ne_one_of_isUnit`,
    `IsUQRing.quotient_jacobson_add_ne_one_of_isUnit`.
  - `\label{2 in J(R)}` (lines 528–550): `IsUQRing.isQuasinilpotent_two`,
    `IsUQRing.two_mem_jacobson`, `IsUQRing.isQuasinilpotent_iff_sq`,
    `IsUQRing.mul_mem_quasinilpotentSet_of_add_closed`,
    `IsUQRing.quasinilpotentSet_add_closed_iff_add_and_mul_closed`,
    `IsUQRing.add_mem_quasinilpotentSet_iff_exists_nonUnitalSubring`.
  - Unlabelled corollary on $\mathbb{Z}_n$ (lines 554–563): `instIsUQRingZModTwoPow`,
    `isUQRing_zmod_iff`.
  - Unlabelled lemma on division, local, and semisimple UQ rings (lines 565–582):
    `IsUQRing.ringEquivZModTwoOfDivisionRing`,
    `IsUQRing.nonempty_ringEquiv_zmod_two_of_divisionRing`,
    `IsUQRing.quotientJacobsonRingEquivZModTwoOfIsLocalRing`,
    `IsUQRing.nonempty_quotient_jacobson_ringEquiv_zmod_two_of_isLocalRing`,
    `isUQRing_iff_isUniquelyCleanRing_of_isLocalRing`,
    `IsUQRing.exists_ringEquiv_pi_zmod_two_of_isSemisimpleRing`.
  - `\label{semipotent}` (lines 586–612): `isSemipotentRing_quotient_jacobson`,
    `IsSemipotentRing.exists_corner_equiv_matrix_two_of_sq_eq_zero`,
    `isSemipotentRing_uq_tfae`, `IsSemipotentRing.booleanRingQuotientJacobson`.
  - Unlabelled corollary on von Neumann regular rings (lines 616–618):
    `jacobson_eq_bot_of_isVonNeumannRegular`, `isVonNeumannRegular_uq_tfae`,
    `booleanRingOfIsVonNeumannRegularOfIsUQRing`.

## Formalization Notes

None.
-/

public section

universe u

namespace Papers.arxiv_2402_15455

open PaperLib
open scoped Pointwise

/-! ### 1. Sums of Two Units in UQ Rings and Their Jacobson Quotients -/

section SumOfTwoUnits

variable {R : Type*} [Ring R]

/-- In any nontrivial UQ ring $R$, the sum of two units of $R$ is never equal to $1$. -/
theorem IsUQRing.add_ne_one_of_isUnit [Nontrivial R] [IsUQRing R] {u₁ u₂ : R}
    (hu₁ : IsUnit u₁) (hu₂ : IsUnit u₂) : u₁ + u₂ ≠ 1 := by
  intro hsum
  rcases hu₂ with ⟨v₂, rfl⟩
  have hmul : ↑v₂⁻¹ * u₁ = ↑v₂⁻¹ - 1 := by
    calc
      ↑v₂⁻¹ * u₁ = ↑v₂⁻¹ * (u₁ + (v₂ : R)) - ↑v₂⁻¹ * (v₂ : R) := by noncomm_ring
      _ = ↑v₂⁻¹ * 1 - 1 := by rw [hsum, Units.inv_mul]
      _ = ↑v₂⁻¹ - 1 := by rw [mul_one]
  have hunit : IsUnit (↑v₂⁻¹ - 1 : R) := hmul ▸ v₂⁻¹.isUnit.mul hu₁
  have hmem : (↑v₂⁻¹ : R) + (-1) ∈
      {u : R | IsUnit u} + ({u : R | IsUnit u} ∩ (Subring.center R : Set R)) :=
    Set.add_mem_add v₂⁻¹.isUnit ⟨isUnit_one.neg, neg_mem (one_mem (Subring.center R))⟩
  rw [← sub_eq_add_neg, isUQRing_iff_unit_add_central_unit_eq.mp inferInstance,
    Ring.mem_quasinilpotentSet_iff] at hmem
  exact not_isUnit_of_isQuasinilpotent hmem hunit

/-- In any nontrivial UQ ring $R$, the sum of two units of $R / J(R)$ is never equal to
$\overline{1}$. -/
theorem IsUQRing.quotient_jacobson_add_ne_one_of_isUnit [Nontrivial R] [IsUQRing R]
    {u₁ u₂ : R ⧸ Ring.jacobson R} (hu₁ : IsUnit u₁) (hu₂ : IsUnit u₂) : u₁ + u₂ ≠ 1 := by
  intro hsum
  obtain ⟨v₁, rfl⟩ := Ideal.Quotient.mk_surjective u₁
  obtain ⟨v₂, rfl⟩ := Ideal.Quotient.mk_surjective u₂
  have hv₁ : IsUnit v₁ := (isUnit_quotient_mk_iff le_rfl).mp hu₁
  have hv₂ : IsUnit v₂ := (isUnit_quotient_mk_iff le_rfl).mp hu₂
  have hj : v₁ + v₂ - 1 ∈ Ring.jacobson R := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_add, map_one, hsum, sub_self]
  have hv₂' : IsUnit (v₂ - (v₁ + v₂ - 1)) := isUnit_sub_of_mem_jacobson hv₂ hj
  have heq : v₁ + (v₂ - (v₁ + v₂ - 1)) = 1 := by abel
  exact IsUQRing.add_ne_one_of_isUnit hv₁ hv₂' heq

end SumOfTwoUnits

/-! ### 2. Properties of $2$, Squares, and Additive Closure of $QN(R)$ in UQ Rings -/

section TwoAndSquares

variable {R : Type*} [Ring R]

/-- In any UQ ring $R$, the element $2$ is quasinilpotent. -/
theorem IsUQRing.isQuasinilpotent_two [IsUQRing R] : Ring.IsQuasinilpotent (2 : R) := by
  have hq : Ring.IsQuasinilpotent ((1 : R) + 1) := IsUQRing.isQuasinilpotent_one_add isUnit_one
  rwa [one_add_one_eq_two] at hq

/-- In any UQ ring $R$, $2 \in J(R)$. -/
theorem IsUQRing.two_mem_jacobson [IsUQRing R] : (2 : R) ∈ Ring.jacobson R := by
  have hc : (2 : R) ∈ Subring.center R := by
    rw [← one_add_one_eq_two]
    exact add_mem (one_mem _) (one_mem _)
  exact mem_jacobson_of_mem_center_of_isQuasinilpotent hc IsUQRing.isQuasinilpotent_two

/-- In any UQ ring $R$, an element $x \in R$ is quasinilpotent if and only if $x^2$ is
quasinilpotent. -/
theorem IsUQRing.isQuasinilpotent_iff_sq [IsUQRing R] {x : R} :
    Ring.IsQuasinilpotent x ↔ Ring.IsQuasinilpotent (x ^ 2) := by
  constructor
  · intro hx
    have hu : IsUnit ((1 - x) * (1 + x)) :=
      (isQuasinilpotent_isUnit_one_sub hx).mul (isQuasinilpotent_isUnit_one_add hx)
    have h1x2 : (1 - x) * (1 + x) = 1 - x ^ 2 := by noncomm_ring
    rw [h1x2] at hu
    have hq := IsUQRing.isQuasinilpotent_one_sub hu
    rwa [sub_sub_cancel] at hq
  · intro hx2
    have h2x : (2 : R) * x ∈ Ring.jacobson R :=
      Ideal.mul_mem_right x (Ring.jacobson R) IsUQRing.two_mem_jacobson
    have hsq_unit : IsUnit ((1 + x ^ 2) - (2 : R) * x) :=
      isUnit_sub_of_mem_jacobson (isQuasinilpotent_isUnit_one_add hx2) h2x
    have hsq_eq : (1 + x ^ 2) - (2 : R) * x = (1 - x) * (1 - x) := by
      rw [← one_add_one_eq_two]
      noncomm_ring
    rw [hsq_eq] at hsq_unit
    rcases hsq_unit with ⟨w, hw⟩
    have hcomm_w : Commute (1 - x) (w : R) := by
      rw [hw]
      exact (Commute.refl (1 - x)).mul_right (Commute.refl (1 - x))
    have hcomm_winv : Commute (1 - x) (↑w⁻¹ : R) := hcomm_w.units_inv_right
    have h1x_unit : IsUnit (1 - x) :=
      ⟨⟨1 - x, (1 - x) * ↑w⁻¹, by rw [← mul_assoc, ← hw, Units.mul_inv],
        by rw [hcomm_winv.eq, mul_assoc, ← hw, Units.inv_mul]⟩, rfl⟩
    have hq := IsUQRing.isQuasinilpotent_one_sub h1x_unit
    rwa [sub_sub_cancel] at hq

/-- In a UQ ring $R$, if $QN(R)$ is closed under addition, then $QN(R)$ is also closed under
multiplication. -/
theorem IsUQRing.mul_mem_quasinilpotentSet_of_add_closed [IsUQRing R]
    (hadd : ∀ ⦃x y : R⦄, x ∈ Ring.quasinilpotentSet R → y ∈ Ring.quasinilpotentSet R →
      x + y ∈ Ring.quasinilpotentSet R)
    {a b : R} (ha : a ∈ Ring.quasinilpotentSet R) (hb : b ∈ Ring.quasinilpotentSet R) :
    a * b ∈ Ring.quasinilpotentSet R := by
  rw [Ring.mem_quasinilpotentSet_iff] at ha hb
  have hu : IsUnit ((1 + a) * (1 + b)) :=
    (isQuasinilpotent_isUnit_one_add ha).mul (isQuasinilpotent_isUnit_one_add hb)
  have hprod : ((1 + a) * (1 + b) - 1) ∈ Ring.quasinilpotentSet R :=
    Ring.mem_quasinilpotentSet_iff.mpr (IsUQRing.isQuasinilpotent_sub_one hu)
  have hexpand : (1 + a) * (1 + b) - 1 = (a + b) + a * b := by noncomm_ring
  rw [hexpand] at hprod
  have hneg_sum : -(a + b) ∈ Ring.quasinilpotentSet R :=
    Ring.mem_quasinilpotentSet_iff.mpr
      (isQuasinilpotent_neg (Ring.mem_quasinilpotentSet_iff.mp
        (hadd (Ring.mem_quasinilpotentSet_iff.mpr ha) (Ring.mem_quasinilpotentSet_iff.mpr hb))))
  have hres := hadd hneg_sum hprod
  have hcancel : -(a + b) + ((a + b) + a * b) = a * b := by abel
  rwa [hcancel] at hres

/-- In a UQ ring $R$, additive closure of $QN(R)$ is equivalent to simultaneous additive and
multiplicative closure of $QN(R)$. -/
theorem IsUQRing.quasinilpotentSet_add_closed_iff_add_and_mul_closed [IsUQRing R] :
    (∀ ⦃a b : R⦄, a ∈ Ring.quasinilpotentSet R → b ∈ Ring.quasinilpotentSet R →
      a + b ∈ Ring.quasinilpotentSet R) ↔
      (∀ ⦃a b : R⦄, a ∈ Ring.quasinilpotentSet R → b ∈ Ring.quasinilpotentSet R →
        a + b ∈ Ring.quasinilpotentSet R) ∧
        (∀ ⦃a b : R⦄, a ∈ Ring.quasinilpotentSet R → b ∈ Ring.quasinilpotentSet R →
          a * b ∈ Ring.quasinilpotentSet R) :=
  ⟨fun hadd ↦ ⟨hadd, fun {_ _} ha hb ↦
    IsUQRing.mul_mem_quasinilpotentSet_of_add_closed hadd ha hb⟩, fun h ↦ h.1⟩

/-- In a UQ ring $R$, $QN(R)$ is closed under addition if and only if $QN(R)$ is the underlying
set of a non-unital subring of $R$. -/
theorem IsUQRing.add_mem_quasinilpotentSet_iff_exists_nonUnitalSubring [IsUQRing R] :
    (∀ ⦃a b : R⦄, a ∈ Ring.quasinilpotentSet R → b ∈ Ring.quasinilpotentSet R →
      a + b ∈ Ring.quasinilpotentSet R) ↔
      ∃ S : NonUnitalSubring R, (S : Set R) = Ring.quasinilpotentSet R := by
  constructor
  · intro hadd
    refine ⟨{
      carrier := Ring.quasinilpotentSet R
      mul_mem' := fun {a b} ha hb ↦ IsUQRing.mul_mem_quasinilpotentSet_of_add_closed hadd ha hb
      zero_mem' := zero_mem_quasinilpotentSet
      add_mem' := fun {a b} ha hb ↦ hadd ha hb
      neg_mem' := fun {a} ha ↦
        Ring.mem_quasinilpotentSet_iff.mpr
          (isQuasinilpotent_neg (Ring.mem_quasinilpotentSet_iff.mp ha)) }, rfl⟩
  · rintro ⟨S, hS⟩ a b ha hb
    rw [← hS] at ha hb ⊢
    exact S.add_mem ha hb

end TwoAndSquares

/-! ### 3. Classification of $\mathbb{Z}_n$ as a UQ Ring -/

section ZModClassification

/-- For every $k \in \mathbb{N}$, the ring $\mathbb{Z}_{2^k}$ is a UQ ring. -/
instance instIsUQRingZModTwoPow (k : ℕ) : IsUQRing (ZMod (2 ^ k)) :=
  isUQRing_of_isUURing

private theorem eq_two_pow_of_prime_dvd_eq_two :
    ∀ n : ℕ, n ≠ 0 → (∀ p : ℕ, p.Prime → p ∣ n → p = 2) → ∃ k : ℕ, n = 2 ^ k := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn0 hprime
    by_cases hn1 : n = 1
    · exact ⟨0, hn1⟩
    · have hp : n.minFac.Prime := Nat.minFac_prime hn1
      have hpn : n.minFac ∣ n := Nat.minFac_dvd n
      have hmin2 : n.minFac = 2 := hprime n.minFac hp hpn
      rw [hmin2] at hpn
      rcases hpn with ⟨m, rfl⟩
      have hm0 : m ≠ 0 := fun hm ↦ hn0 (by simp [hm])
      have hmlt : m < 2 * m := by omega
      rcases ih m hmlt hm0 (fun p hp' hpm ↦ hprime p hp' (dvd_mul_of_dvd_right hpm 2)) with
        ⟨k, rfl⟩
      exact ⟨k + 1, by rw [pow_succ']⟩

/-- The ring $\mathbb{Z}_n$ (`ZMod n`) is a UQ ring if and only if $n = 2^k$ for some
$k \in \mathbb{N}$. -/
theorem isUQRing_zmod_iff (n : ℕ) : IsUQRing (ZMod n) ↔ ∃ k : ℕ, n = 2 ^ k := by
  constructor
  · intro hUQ
    have : IsUQRing (ZMod n) := hUQ
    have h2J : (2 : ZMod n) ∈ Ring.jacobson (ZMod n) := IsUQRing.two_mem_jacobson
    have hn0 : n ≠ 0 := by
      rintro rfl
      have h := (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right.mp h2J) 1
      change IsUnit ((3 : ℤ)) at h
      rcases Int.isUnit_iff.mp h with h3 | h3 <;> omega
    refine eq_two_pow_of_prime_dvd_eq_two n hn0 fun p hp hpn ↦ ?_
    by_contra hp2
    have hnot2 : ¬ 2 ∣ p := fun h2p ↦ by
      rcases (Nat.dvd_prime hp).mp h2p with h1 | h2 <;> omega
    let m : ℕ := p / 2
    have hpm : 1 + 2 * m = p := by omega
    have hu_n : IsUnit (1 + (2 : ZMod n) * (m : ZMod n)) :=
      (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right.mp h2J) (m : ZMod n)
    let φ : ZMod n →+* ZMod p := ZMod.castHom hpn (ZMod p)
    have hu_p : IsUnit (φ (1 + (2 : ZMod n) * (m : ZMod n))) := hu_n.map φ
    have hφ_zero : φ (1 + (2 : ZMod n) * (m : ZMod n)) = 0 := by
      calc
        φ (1 + (2 : ZMod n) * (m : ZMod n)) = 1 + (2 : ZMod p) * (m : ZMod p) := by
          simp only [map_add, map_mul, map_one, map_ofNat, map_natCast]
        _ = ((1 + 2 * m : ℕ) : ZMod p) := by push_cast; rfl
        _ = (p : ZMod p) := by rw [hpm]
        _ = 0 := ZMod.natCast_self p
    rw [hφ_zero] at hu_p
    have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr hp.ne_one
    exact not_isUnit_zero hu_p
  · rintro ⟨k, rfl⟩
    infer_instance

end ZModClassification

/-! ### 4. Division Rings, Local Rings, and Semisimple UQ Rings -/

section DivisionLocalSemisimple

/-- Every division ring $D$ that is a UQ ring is isomorphic as a ring to $\mathbb{F}_2$
(`ZMod 2`). -/
noncomputable def IsUQRing.ringEquivZModTwoOfDivisionRing (D : Type*) [DivisionRing D]
    [IsUQRing D] : D ≃+* ZMod 2 := by
  have heq01 : ∀ x : D, x = 0 ∨ x = 1 := fun x ↦ by
    by_cases hx0 : x = 0
    · exact Or.inl hx0
    · have hxu : IsUnit x := Ne.isUnit hx0
      have hq : Ring.IsQuasinilpotent (x - 1) := IsUQRing.isQuasinilpotent_sub_one hxu
      by_cases hx1 : x - 1 = 0
      · exact Or.inr (sub_eq_zero.mp hx1)
      · exact False.elim (not_isUnit_of_isQuasinilpotent hq (Ne.isUnit hx1))
  have htwo0 : (1 : D) + 1 = 0 := by
    have hq2 : Ring.IsQuasinilpotent ((1 : D) + 1) :=
      IsUQRing.isQuasinilpotent_one_add isUnit_one
    by_contra hne
    exact not_isUnit_of_isQuasinilpotent hq2 (Ne.isUnit hne)
  have h10_zmod : (1 : ZMod 2) ≠ 0 := by decide
  have h11_zmod : (1 : ZMod 2) + 1 = 0 := by decide
  have hzmod2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  let toD : ZMod 2 → D := fun a ↦ if a = 0 then 0 else 1
  have htoD_zero : toD 0 = 0 := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have htoD_one : toD 1 = 1 := ite_eq_right_iff.mpr fun h ↦ absurd h h10_zmod
  let f : ZMod 2 →+* D :=
    { toFun := toD
      map_one' := htoD_one
      map_mul' := fun a b ↦ by
        rcases hzmod2 a with rfl | rfl <;> rcases hzmod2 b with rfl | rfl
        · rw [mul_zero, htoD_zero, mul_zero]
        · rw [zero_mul, htoD_zero, zero_mul]
        · rw [mul_zero, htoD_zero, mul_zero]
        · rw [mul_one, htoD_one, mul_one]
      map_zero' := htoD_zero
      map_add' := fun a b ↦ by
        rcases hzmod2 a with rfl | rfl <;> rcases hzmod2 b with rfl | rfl
        · rw [add_zero, htoD_zero, add_zero]
        · rw [zero_add, htoD_zero, htoD_one, zero_add]
        · rw [add_zero, htoD_zero, htoD_one, add_zero]
        · rw [h11_zmod, htoD_zero, htoD_one, htwo0] }
  have hinj : Function.Injective f := fun a b hab ↦ by
    rcases hzmod2 a with rfl | rfl <;> rcases hzmod2 b with rfl | rfl
    · rfl
    · exfalso; simp [f, htoD_zero, htoD_one] at hab
    · exfalso; simp [f, htoD_zero, htoD_one] at hab
    · rfl
  have hsurj : Function.Surjective f := fun x ↦ by
    rcases heq01 x with rfl | rfl
    · exact ⟨0, htoD_zero⟩
    · exact ⟨1, map_one f⟩
  exact (RingEquiv.ofBijective f ⟨hinj, hsurj⟩).symm

/-- Nonemptiness form: any division UQ ring $D$ satisfies $D \simeq \mathbb{F}_2$. -/
theorem IsUQRing.nonempty_ringEquiv_zmod_two_of_divisionRing (D : Type*) [DivisionRing D]
    [IsUQRing D] : Nonempty (D ≃+* ZMod 2) :=
  ⟨IsUQRing.ringEquivZModTwoOfDivisionRing D⟩

/-- For any local UQ ring $R$, the residue division ring $R / J(R)$ is a UQ ring. -/
theorem IsUQRing.isUQRing_quotient_jacobson_of_isLocalRing (R : Type*) [Ring R] [IsLocalRing R]
    [IsUQRing R] : IsUQRing (R ⧸ Ring.jacobson R) where
  isQuasinilpotent_sub_one ubar hubar := by
    have h1 : ubar = 1 := by
      by_contra hne1
      have hsub_ne0 : 1 - ubar ≠ 0 := sub_ne_zero.mpr (Ne.symm hne1)
      have hsub_unit : IsUnit (1 - ubar) := Ne.isUnit hsub_ne0
      have hsum : ubar + (1 - ubar) = 1 := by abel
      exact IsUQRing.quotient_jacobson_add_ne_one_of_isUnit hubar hsub_unit hsum
    rw [h1, sub_self]
    exact isQuasinilpotent_zero

/-- For any local UQ ring $R$, the quotient $R / J(R)$ is isomorphic to $\mathbb{F}_2$
(`ZMod 2`). -/
noncomputable def IsUQRing.quotientJacobsonRingEquivZModTwoOfIsLocalRing (R : Type*) [Ring R]
    [IsLocalRing R] [IsUQRing R] : (R ⧸ Ring.jacobson R) ≃+* ZMod 2 :=
  have : IsUQRing (R ⧸ Ring.jacobson R) := IsUQRing.isUQRing_quotient_jacobson_of_isLocalRing R
  IsUQRing.ringEquivZModTwoOfDivisionRing (R ⧸ Ring.jacobson R)

/-- Nonemptiness form: if $R$ is a local UQ ring, then $R / J(R) \simeq \mathbb{F}_2$. -/
theorem IsUQRing.nonempty_quotient_jacobson_ringEquiv_zmod_two_of_isLocalRing (R : Type*)
    [Ring R] [IsLocalRing R] [IsUQRing R] :
    Nonempty ((R ⧸ Ring.jacobson R) ≃+* ZMod 2) :=
  ⟨IsUQRing.quotientJacobsonRingEquivZModTwoOfIsLocalRing R⟩

/-- A local ring $R$ is a UQ ring if and only if $R$ is a uniquely clean ring. -/
theorem isUQRing_iff_isUniquelyCleanRing_of_isLocalRing {R : Type*} [Ring R] [IsLocalRing R] :
    IsUQRing R ↔ Ring.IsUniquelyCleanRing R := by
  constructor
  · intro hUQ
    have : IsUQRing R := hUQ
    let φ : R →+* ZMod 2 :=
      (IsUQRing.quotientJacobsonRingEquivZModTwoOfIsLocalRing R).toRingHom.comp
        (Ideal.Quotient.mk (Ring.jacobson R))
    have hker : ∀ x : R, φ x = 0 ↔ ¬ IsUnit x := fun x ↦ by
      simp only [φ, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        map_eq_zero_iff _ (IsUQRing.quotientJacobsonRingEquivZModTwoOfIsLocalRing R).injective,
        TauCeti.IsLocalRing.mk_jacobson_eq_zero_iff]
    refine ⟨fun a ↦ Ring.isUniquelyCleanElem_iff.mpr ?_⟩
    have ha_cases : φ a = 0 ∨ φ a = 1 := by
      generalize φ a = z
      fin_cases z
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases ha_cases with ha0 | ha1
    · have ha_not : ¬ IsUnit a := (hker a).mp ha0
      have ha1_unit : IsUnit (a - 1) := TauCeti.isUnit_sub_of_not_isUnit_of_isUnit ha_not isUnit_one
      refine ⟨1, ⟨IsIdempotentElem.one, ha1_unit⟩, fun e ⟨he, heu⟩ ↦ ?_⟩
      rcases he.eq_zero_or_eq_one_of_isLocalRing with rfl | rfl
      · exact False.elim (ha_not (by simpa using heu))
      · rfl
    · have ha1_zero : φ (a - 1) = 0 := by rw [map_sub, map_one, ha1, sub_self]
      have ha1_not : ¬ IsUnit (a - 1) := (hker (a - 1)).mp ha1_zero
      have ha_unit : IsUnit a := by
        by_contra hnot
        have h0 : φ a = 0 := (hker a).mpr hnot
        rw [ha1] at h0
        exact one_ne_zero h0
      refine ⟨0, ⟨IsIdempotentElem.zero, by simpa using ha_unit⟩, fun e ⟨he, heu⟩ ↦ ?_⟩
      rcases he.eq_zero_or_eq_one_of_isLocalRing with rfl | rfl
      · rfl
      · exact False.elim (ha1_not heu)
  · intro hUC
    have hUJ : IsUJRing R := by
      refine ⟨fun {u} hu ↦ ?_⟩
      rw [TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit]
      intro hu1
      have h01 : (0 : R) = 1 :=
        (Ring.isUniquelyCleanElem_iff.mp (hUC.isUniquelyCleanElem u)).unique
          ⟨IsIdempotentElem.zero, by simpa using hu⟩
          ⟨IsIdempotentElem.one, hu1⟩
      exact zero_ne_one h01
    exact hUJ.toIsUQRing

private def matrixFinOneRingEquiv {S : Type*} [Ring S] {n : ℕ} (hn : n = 1) :
    Matrix (Fin n) (Fin n) S ≃+* S := by
  subst hn
  exact
    { toFun := fun M ↦ M 0 0
      invFun := fun s ↦ Matrix.of fun _ _ ↦ s
      left_inv := fun M ↦ by ext i j; fin_cases i; fin_cases j; rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun M N ↦ by simp [Matrix.mul_apply]
      map_add' := fun _ _ ↦ rfl }

/-- Every semisimple UQ ring $R$ is isomorphic to a finite direct product
$\mathbb{F}_2 \times \cdots \times \mathbb{F}_2$ (`Fin k → ZMod 2`). -/
theorem IsUQRing.exists_ringEquiv_pi_zmod_two_of_isSemisimpleRing (R : Type*) [Ring R]
    [IsSemisimpleRing R] [IsUQRing R] :
    ∃ k : ℕ, Nonempty (R ≃+* (Fin k → ZMod 2)) := by
  let P := IsSemisimpleRing.wedderburnPresentation R
  have hPiUQ : IsUQRing (∀ i : Fin P.blockCount,
      Matrix (Fin (P.degree i)) (Fin (P.degree i)) (P.divisionRing i)) :=
    (isUQRing_ringEquiv_iff P.equiv).mp inferInstance
  have hBlockUQ : ∀ i : Fin P.blockCount,
      IsUQRing (Matrix (Fin (P.degree i)) (Fin (P.degree i)) (P.divisionRing i)) :=
    isUQRing_pi_iff.mp hPiUQ
  have hdeg1 : ∀ i : Fin P.blockCount, P.degree i = 1 := fun i ↦ by
    have hne0 : P.degree i ≠ 0 := NeZero.ne (P.degree i)
    have hnot2 : ¬ 2 ≤ P.degree i := fun h2 ↦ not_isUQRing_matrix h2 (hBlockUQ i)
    omega
  have hDivUQ : ∀ i : Fin P.blockCount, IsUQRing (P.divisionRing i) := fun i ↦
    (isUQRing_ringEquiv_iff (matrixFinOneRingEquiv (hdeg1 i))).mp (hBlockUQ i)
  refine ⟨P.blockCount, ⟨P.equiv.trans (RingEquiv.piCongrRight fun i ↦ ?_)⟩⟩
  have : IsUQRing (P.divisionRing i) := hDivUQ i
  exact (matrixFinOneRingEquiv (hdeg1 i)).trans
    (IsUQRing.ringEquivZModTwoOfDivisionRing (P.divisionRing i))

end DivisionLocalSemisimple

/-! ### 5. Semipotent Rings, Levitzki's $2 \times 2$ Corner Lemma, and Von Neumann Regular Rings -/

section SemipotentAndRegular

/-- The quotient $R / J(R)$ of any semipotent ring $R$ modulo its Jacobson radical is a
semipotent ring. -/
theorem isSemipotentRing_quotient_jacobson {R : Type*} [Ring R] [IsSemipotentRing R] :
    IsSemipotentRing (R ⧸ Ring.jacobson R) :=
  isSemipotentRing_iff_forall_ideal.mpr fun Jbar hJbar ↦ by
    let π : R →+* R ⧸ Ring.jacobson R := Ideal.Quotient.mk (Ring.jacobson R)
    let I : Ideal R :=
      { carrier := π ⁻¹' (Jbar : Set (R ⧸ Ring.jacobson R))
        add_mem' := fun {a b} ha hb ↦ by
          change π (a + b) ∈ Jbar
          rw [map_add]
          exact Jbar.add_mem ha hb
        zero_mem' := by
          change π 0 ∈ Jbar
          rw [map_zero]
          exact Jbar.zero_mem
        smul_mem' := fun r {x} hx ↦ by
          change π (r * x) ∈ Jbar
          rw [map_mul]
          exact Jbar.mul_mem_left (π r) hx }
    have hnotI : ¬ I ≤ Ring.jacobson R := fun hle ↦ hJbar fun xbar hxbar ↦ by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective xbar
      have hx0 : π x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hle hxbar)
      rw [hx0]
      exact zero_mem _
    rcases isSemipotentRing_iff_forall_ideal.mp inferInstance I hnotI with
      ⟨e, heI, he0, he_idem⟩
    refine ⟨π e, heI, fun hπ0 ↦ he0 ?_, he_idem.map π⟩
    have heJ : e ∈ Ring.jacobson R := Ideal.Quotient.eq_zero_iff_mem.mp hπ0
    exact eq_zero_of_isQuasinilpotent_of_isIdempotentElem
      (Ring.isQuasinilpotent_of_mem_jacobson heJ) he_idem

/-- Levitzki's $2 \times 2$ corner matrix lemma for semipotent rings: if $x \in B \setminus J(B)$
satisfies $x^2 = 0$, then there exist a nonzero idempotent $e \in B$ and a nontrivial ring $S$
such that $e B e \simeq M_2(S)$. -/
theorem IsSemipotentRing.exists_corner_equiv_matrix_two_of_notMem_jacobson_of_sq_eq_zero
    {B : Type u} [Ring B] [IsSemipotentRing B] {x : B} (hxJ : x ∉ Ring.jacobson B)
    (hx2 : x ^ 2 = 0) :
    ∃ (e : B) (he : IsIdempotentElem e), e ≠ 0 ∧
      ∃ (S : Type u) (_ : Ring S) (_ : Nontrivial S),
        Nonempty (he.Corner ≃+* Matrix (Fin 2) (Fin 2) S) := by
  have hnotI : ¬ Ideal.span ({x} : Set B) ≤ Ring.jacobson B := fun hle ↦
    hxJ (hle (Ideal.subset_span rfl))
  rcases isSemipotentRing_iff_forall_ideal.mp inferInstance
      (Ideal.span ({x} : Set B)) hnotI with ⟨f, hfI, hf0, hf_idem⟩
  rw [Ideal.mem_span_singleton'] at hfI
  rcases hfI with ⟨r, hrx⟩
  have hxx : x * x = 0 := by rwa [← sq]
  have hfx : f * x = 0 := by rw [← hrx, mul_assoc, hxx, mul_zero]
  let a₁ : B := x * f
  let b₁ : B := f * r * (1 - f)
  have hba : b₁ * a₁ = f := by
    dsimp [a₁, b₁]
    calc
      f * r * (1 - f) * (x * f) = f * r * (x - f * x) * f := by noncomm_ring
      _ = f * (r * x) * f := by rw [hfx, sub_zero]; noncomm_ring
      _ = f := by rw [hrx, hf_idem.eq, hf_idem.eq]
  have hfa : f * a₁ = 0 := by dsimp [a₁]; rw [← mul_assoc, hfx, zero_mul]
  have haf : a₁ * f = a₁ := by dsimp [a₁]; rw [mul_assoc, hf_idem.eq]
  have hfb : f * b₁ = b₁ := by
    dsimp [b₁]
    calc
      f * (f * r * (1 - f)) = (f * f) * r * (1 - f) := by noncomm_ring
      _ = f * r * (1 - f) := by rw [hf_idem.eq]
  have hbf : b₁ * f = 0 := by
    dsimp [b₁]
    rw [mul_assoc (f * r), sub_mul, one_mul, hf_idem.eq, sub_self, mul_zero]
  have haa : a₁ * a₁ = 0 := by
    dsimp [a₁]
    calc
      (x * f) * (x * f) = x * (f * x) * f := by noncomm_ring
      _ = 0 := by rw [hfx, mul_zero, zero_mul]
  have hbb : b₁ * b₁ = 0 := by
    calc
      b₁ * b₁ = (b₁ * f) * r * (1 - f) := by dsimp [b₁]; noncomm_ring
      _ = 0 := by rw [hbf, zero_mul, zero_mul]
  let E : Fin 2 → Fin 2 → B := fun i j ↦
    if i = 0 then (if j = 0 then f else b₁) else (if j = 0 then a₁ else a₁ * b₁)
  have hE_mul : ∀ i j m l : Fin 2, E i j * E m l = if j = m then E i l else 0 := by
    intro i j m l
    fin_cases i <;> fin_cases j <;> fin_cases m <;> fin_cases l <;>
      simp only [E, Fin.isValue, Fin.zero_eta, Fin.mk_one, ↓reduceIte, zero_ne_one, one_ne_zero]
    · exact hf_idem.eq
    · exact hfb
    · exact hfa
    · rw [← mul_assoc, hfa, zero_mul]
    · exact hbf
    · exact hbb
    · exact hba
    · rw [← mul_assoc, hba, hfb]
    · exact haf
    · exact haa
    · rw [← mul_assoc, haa, zero_mul]
    · rw [mul_assoc, hbf, mul_zero]
    · rw [mul_assoc, hbb, mul_zero]
    · rw [mul_assoc, hba, haf]
    · rw [← mul_assoc (a₁ * b₁), mul_assoc a₁ b₁ a₁, hba, haf]
  let e : B := E 0 0 + E 1 1
  have he : IsIdempotentElem e := by
    dsimp [e]
    rw [IsIdempotentElem, add_mul, mul_add, mul_add,
      hE_mul 0 0 0 0, hE_mul 0 0 1 1, hE_mul 1 1 0 0, hE_mul 1 1 1 1]
    simp
  have he0 : e ≠ 0 := by
    intro h0
    have hef : e * E 0 0 = f := by
      dsimp [e]
      rw [add_mul, hE_mul 0 0 0 0, hE_mul 1 1 0 0]
      simp [E]
    rw [h0, zero_mul] at hef
    exact hf0 hef.symm
  have hE_mem : ∀ i j : Fin 2, E i j ∈ Subsemigroup.corner e := fun i j ↦ by
    rw [Subsemigroup.mem_corner_iff he]
    refine ⟨?_, ?_⟩
    · dsimp [e]; rw [add_mul, hE_mul 0 0 i j, hE_mul 1 1 i j]; fin_cases i <;> simp
    · dsimp [e]; rw [mul_add, hE_mul i j 0 0, hE_mul i j 1 1]; fin_cases j <;> simp
  let E' : Fin 2 → Fin 2 → he.Corner := fun i j ↦ ⟨E i j, hE_mem i j⟩
  have hE' : Ring.IsMatrixUnits E' := by
    rw [Ring.isMatrixUnits_iff]
    refine ⟨fun i j l ↦ Subtype.ext ?_, fun i j m l hjm ↦ Subtype.ext ?_, Subtype.ext ?_⟩
    · rw [IsIdempotentElem.Corner.val_mul]; dsimp [E']
      rw [hE_mul i j j l, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    · rw [IsIdempotentElem.Corner.val_mul, IsIdempotentElem.Corner.val_zero]; dsimp [E']
      rw [hE_mul i j m l, ite_eq_right_iff.mpr fun h ↦ absurd h hjm]
    · rw [Fin.sum_univ_two, IsIdempotentElem.Corner.val_add, IsIdempotentElem.Corner.val_one]
  have hE00_val : (E' 0 0).1 = f := by
    change E 0 0 = f
    rfl
  have hNontriv : Nontrivial (hE'.isIdempotentElem_diag 0).Corner := by
    refine ⟨⟨0, 1, fun h01 ↦ hf0 ?_⟩⟩
    have hval := congr_arg (fun z : (hE'.isIdempotentElem_diag 0).Corner ↦ z.1.1) h01
    rw [IsIdempotentElem.Corner.val_zero, IsIdempotentElem.Corner.val_one, hE00_val] at hval
    exact hval.symm
  exact ⟨e, he, he0, (hE'.isIdempotentElem_diag 0).Corner, inferInstance, hNontriv,
    ⟨hE'.ringEquivMatrixCorner 0⟩⟩

/-- Levitzki's $2 \times 2$ corner matrix lemma for Jacobson-semisimple semipotent rings: if
$J(B) = 0$ and $0 \neq x \in B$ satisfies $x^2 = 0$, then there exist a nonzero idempotent
$e \in B$ and a nontrivial ring $S$ such that $e B e \simeq M_2(S)$. -/
theorem IsSemipotentRing.exists_corner_equiv_matrix_two_of_sq_eq_zero
    {B : Type u} [Ring B] [IsSemipotentRing B] (hJ : Ring.jacobson B = ⊥) {x : B}
    (hx0 : x ≠ 0) (hx2 : x ^ 2 = 0) :
    ∃ (e : B) (he : IsIdempotentElem e), e ≠ 0 ∧
      ∃ (S : Type u) (_ : Ring S) (_ : Nontrivial S),
        Nonempty (he.Corner ≃+* Matrix (Fin 2) (Fin 2) S) :=
  IsSemipotentRing.exists_corner_equiv_matrix_two_of_notMem_jacobson_of_sq_eq_zero
    (fun hxJ ↦ hx0 ((Submodule.mem_bot B).mp (hJ ▸ hxJ))) hx2

private theorem isReduced_of_sq_eq_zero {B : Type*} [Ring B] (h : ∀ x : B, x ^ 2 = 0 → x = 0) :
    IsReduced B where
  eq_zero x := by
    rintro ⟨n, hxn⟩
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases eq_or_ne n 0 with rfl | hn0
      · have h10 : (1 : B) = 0 := by simpa using hxn
        rw [← one_mul x, h10, zero_mul]
      · rcases eq_or_ne n 1 with rfl | hn1
        · simpa using hxn
        · let m : ℕ := (n + 1) / 2
          have hmlt : m < n := by omega
          have hm2 : n ≤ 2 * m := by omega
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hm2
          have hsq : (x ^ m) ^ 2 = 0 := by
            rw [← pow_mul, mul_comm m 2, hd, pow_add, hxn, zero_mul]
          exact ih m hmlt (h (x ^ m) hsq)

private theorem forall_isIdempotentElem_of_isSemipotentRing_of_jacobson_eq_bot_of_isUQRing
    {B : Type*} [Ring B] [IsSemipotentRing B] (hJB : Ring.jacobson B = ⊥) [IsUQRing B] :
    ∀ x : B, IsIdempotentElem x := by
  have hsq0 : ∀ z : B, z ^ 2 = 0 → z = 0 := fun z hz2 ↦ by
    by_contra hz0
    rcases IsSemipotentRing.exists_corner_equiv_matrix_two_of_sq_eq_zero hJB hz0 hz2 with
      ⟨e, he, _, S, _, _, ⟨equiv⟩⟩
    have hCornerUQ : IsUQRing he.Corner := IsIdempotentElem.isUQRing_corner he
    exact not_isUQRing_matrix_fin_two ((isUQRing_ringEquiv_iff equiv).mp hCornerUQ)
  have : IsReduced B := isReduced_of_sq_eq_zero hsq0
  have hidem_central : ∀ e : B, IsIdempotentElem e → ∀ z : B, e * z = z * e := fun e he z ↦ by
    have h1 : (e * z * (1 - e)) ^ 2 = 0 := by
      calc
        (e * z * (1 - e)) ^ 2 = e * z * ((1 - e) * e) * z * (1 - e) := by noncomm_ring
        _ = 0 := by rw [he.one_sub_mul_self, mul_zero, zero_mul, zero_mul]
    have h2 : ((1 - e) * z * e) ^ 2 = 0 := by
      calc
        ((1 - e) * z * e) ^ 2 = (1 - e) * z * (e * (1 - e)) * z * e := by noncomm_ring
        _ = 0 := by rw [he.mul_one_sub_self, mul_zero, zero_mul, zero_mul]
    have hz1 : e * z * (1 - e) = 0 := hsq0 _ h1
    have hz2 : (1 - e) * z * e = 0 := hsq0 _ h2
    calc
      e * z = e * z * (1 - e) + e * z * e := by noncomm_ring
      _ = (1 - e) * z * e + e * z * e := by rw [hz1, hz2]
      _ = z * e := by noncomm_ring
  intro x
  rw [IsIdempotentElem]
  by_contra hne
  have ha_ne0 : x - x * x ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have ha_notJ : x - x * x ∉ Ring.jacobson B := fun haJ ↦
    ha_ne0 ((Submodule.mem_bot B).mp (hJB ▸ haJ))
  rcases isSemipotentRing_iff_exists_mul_right.mp inferInstance (x - x * x) ha_notJ with
    ⟨y, he0, he⟩
  let e : B := (x - x * x) * y
  change IsIdempotentElem e at he
  change e ≠ 0 at he0
  have he_cent : ∀ z : B, e * z = z * e := hidem_central e he
  have : IsUQRing he.Corner := IsIdempotentElem.isUQRing_corner he
  have : IsDedekindFiniteMonoid he.Corner := isDedekindFiniteMonoid_of_isUQRing he.Corner
  have : Nontrivial he.Corner := by
    refine ⟨⟨0, 1, fun h01 ↦ he0 ?_⟩⟩
    simpa [IsIdempotentElem.Corner.val_zero, IsIdempotentElem.Corner.val_one] using
      (congr_arg Subtype.val h01).symm
  have her : ∀ z : B, e * z * e = e * z := fun z ↦ by
    rw [mul_assoc, ← he_cent z, ← mul_assoc, he.eq]
  have hu₁ : IsUnit (he.compress x) := by
    refine IsUnit.of_mul_eq_one (he.compress ((1 - x) * y)) (Subtype.ext ?_)
    rw [IsIdempotentElem.Corner.val_mul, IsIdempotentElem.Corner.val_one,
      IsIdempotentElem.val_compress, IsIdempotentElem.val_compress, her x, her ((1 - x) * y)]
    calc
      (e * x) * (e * ((1 - x) * y)) = (x * e) * e * ((1 - x) * y) := by
        rw [← he_cent x]; noncomm_ring
      _ = (x * e) * ((1 - x) * y) := by rw [mul_assoc x e e, he.eq]
      _ = e * (x * ((1 - x) * y)) := by rw [← he_cent x, mul_assoc]
      _ = e * e := by
        have hx1x : x * ((1 - x) * y) = e := by dsimp [e]; noncomm_ring
        rw [hx1x]
      _ = e := he.eq
  have hu₂ : IsUnit (he.compress (1 - x)) := by
    refine IsUnit.of_mul_eq_one (he.compress (x * y)) (Subtype.ext ?_)
    rw [IsIdempotentElem.Corner.val_mul, IsIdempotentElem.Corner.val_one,
      IsIdempotentElem.val_compress, IsIdempotentElem.val_compress, her (1 - x), her (x * y)]
    calc
      (e * (1 - x)) * (e * (x * y)) = ((1 - x) * e) * e * (x * y) := by
        rw [← he_cent (1 - x)]; noncomm_ring
      _ = ((1 - x) * e) * (x * y) := by rw [mul_assoc (1 - x) e e, he.eq]
      _ = e * ((1 - x) * (x * y)) := by rw [← he_cent (1 - x), mul_assoc]
      _ = e * e := by
        have h1xx : (1 - x) * (x * y) = e := by dsimp [e]; noncomm_ring
        rw [h1xx]
      _ = e := he.eq
  have hsum : he.compress x + he.compress (1 - x) = 1 := Subtype.ext <| by
    rw [IsIdempotentElem.Corner.val_add, IsIdempotentElem.Corner.val_one,
      IsIdempotentElem.val_compress, IsIdempotentElem.val_compress]
    calc
      e * x * e + e * (1 - x) * e = e * (x + (1 - x)) * e := by noncomm_ring
      _ = e := by rw [add_sub_cancel, mul_one, he.eq]
  exact IsUQRing.add_ne_one_of_isUnit hu₁ hu₂ hsum

/-- Construct a `BooleanRing` structure on a ring whose elements are all idempotent, extending its
existing `Ring` structure definitionally. -/
@[instance_reducible]
def booleanRingOfForallIsIdempotentElem {A : Type*} [Ring A]
    (h : ∀ x : A, IsIdempotentElem x) : BooleanRing A :=
  { ‹Ring A› with isIdempotentElem := h }

/-- For a semipotent ring $R$, the following five conditions are equivalent:
(1) $R / J(R)$ is a UQ ring;
(2) every element of $R / J(R)$ is idempotent (so $R / J(R)$ is a Boolean ring);
(3) $R$ is a UJ ring;
(4) $R / J(R)$ is a UU ring;
(5) $R$ is a UQ ring and $QN(R) = J(R)$. -/
theorem isSemipotentRing_uq_tfae {R : Type*} [Ring R] [IsSemipotentRing R] :
    List.TFAE
      [IsUQRing (R ⧸ Ring.jacobson R),
       ∀ x : R ⧸ Ring.jacobson R, IsIdempotentElem x,
       IsUJRing R,
       Ring.IsUURing (R ⧸ Ring.jacobson R),
       IsUQRing R ∧ Ring.quasinilpotentSet R = (Ring.jacobson R : Set R)] := by
  tfae_have 1 → 2 := fun hUQ ↦
    have : IsUQRing (R ⧸ Ring.jacobson R) := hUQ
    have : IsSemipotentRing (R ⧸ Ring.jacobson R) := isSemipotentRing_quotient_jacobson
    forall_isIdempotentElem_of_isSemipotentRing_of_jacobson_eq_bot_of_isUQRing
      (Ring.jacobson_quotient_jacobson R)
  tfae_have 2 → 3 := fun hIdem ↦ by
    refine ⟨fun {u} hu ↦ ?_⟩
    let π : R →+* R ⧸ Ring.jacobson R := Ideal.Quotient.mk (Ring.jacobson R)
    have hubar : IsUnit (π u) := hu.map π
    have h1 : π u = 1 := (IsIdempotentElem.iff_eq_one_of_isUnit hubar).mp (hIdem (π u))
    exact Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, map_one, h1, sub_self])
  tfae_have 3 → 4 := fun hUJ ↦ by
    refine ⟨fun {ubar} hubar ↦ ?_⟩
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective ubar
    have hu : IsUnit u := (isUnit_quotient_mk_iff le_rfl).mp hubar
    have huJ : u - 1 ∈ Ring.jacobson R := hUJ.sub_one_mem_jacobson hu
    have hzero : Ideal.Quotient.mk (Ring.jacobson R) u - 1 = 0 := by
      rw [← map_one (Ideal.Quotient.mk (Ring.jacobson R)), ← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr huJ
    rw [hzero]
    exact IsNilpotent.zero
  tfae_have 4 → 1 := fun hUU ↦
    have : Ring.IsUURing (R ⧸ Ring.jacobson R) := hUU
    isUQRing_of_isUURing
  tfae_have 3 → 5 := fun hUJ ↦ by
    have : IsUJRing R := hUJ
    refine ⟨IsUJRing.toIsUQRing, Set.Subset.antisymm ?_ fun x hx ↦
      Ring.mem_quasinilpotentSet_iff.mpr (Ring.isQuasinilpotent_of_mem_jacobson hx)⟩
    intro q hq
    rw [Ring.mem_quasinilpotentSet_iff] at hq
    have h1q : (1 + q) - 1 ∈ Ring.jacobson R :=
      hUJ.sub_one_mem_jacobson (isQuasinilpotent_isUnit_one_add hq)
    simpa using h1q
  tfae_have 5 → 3 := fun ⟨hUQ, hEq⟩ ↦ by
    refine ⟨fun {u} hu ↦ ?_⟩
    have hq : u - 1 ∈ Ring.quasinilpotentSet R :=
      Ring.mem_quasinilpotentSet_iff.mpr (hUQ.isQuasinilpotent_sub_one hu)
    rwa [hEq] at hq
  tfae_finish

/-- Companion `BooleanRing` constructor for $R / J(R)$ when $R$ is semipotent and $R / J(R)$ is a
UQ ring. -/
@[instance_reducible]
def IsSemipotentRing.booleanRingQuotientJacobson {R : Type*} [Ring R] [IsSemipotentRing R]
    [hUQ : IsUQRing (R ⧸ Ring.jacobson R)] : BooleanRing (R ⧸ Ring.jacobson R) :=
  booleanRingOfForallIsIdempotentElem
    ((isSemipotentRing_uq_tfae (R := R).out 1 2).mp hUQ)

/-- Every von Neumann regular ring is Jacobson-semisimple: $J(R) = 0$. -/
theorem jacobson_eq_bot_of_isVonNeumannRegular (R : Type*) [Ring R]
    [Ring.IsVonNeumannRegular R] : Ring.jacobson R = ⊥ := by
  rw [eq_bot_iff]
  intro a ha
  rcases Ring.IsVonNeumannRegular.exists_mul_self a with ⟨x, haxa⟩
  have hax_idem : IsIdempotentElem (a * x) := by
    rw [IsIdempotentElem, ← mul_assoc, haxa]
  have haxJ : a * x ∈ Ring.jacobson R := Ideal.mul_mem_right x (Ring.jacobson R) ha
  have hax0 : a * x = 0 :=
    eq_zero_of_isQuasinilpotent_of_isIdempotentElem
      (Ring.isQuasinilpotent_of_mem_jacobson haxJ) hax_idem
  rw [Submodule.mem_bot, ← haxa, hax0, zero_mul]

private noncomputable def ringEquivQuotientOfEqBot {R : Type*} [Ring R] {I : Ideal R}
    [I.IsTwoSided] (hI : I = ⊥) : R ≃+* (R ⧸ I) :=
  RingEquiv.ofBijective (Ideal.Quotient.mk I)
    ⟨fun a b hab ↦ sub_eq_zero.mp <| (Submodule.mem_bot R).mp <| hI ▸
      Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, hab, sub_self]),
     Ideal.Quotient.mk_surjective⟩

/-- For a von Neumann regular ring $R$, the following four conditions are equivalent:
(1) $R$ is a UQ ring;
(2) $R$ is a UJ ring;
(3) $R$ is a UU ring;
(4) every element of $R$ is idempotent (so $R$ is a Boolean ring). -/
theorem isVonNeumannRegular_uq_tfae {R : Type*} [Ring R] [Ring.IsVonNeumannRegular R] :
    List.TFAE [IsUQRing R, IsUJRing R, Ring.IsUURing R, ∀ x : R, IsIdempotentElem x] := by
  let e : R ≃+* (R ⧸ Ring.jacobson R) :=
    ringEquivQuotientOfEqBot (jacobson_eq_bot_of_isVonNeumannRegular R)
  tfae_have 1 ↔ 2 := by
    rw [isUQRing_ringEquiv_iff e]
    exact isSemipotentRing_uq_tfae (R := R).out 1 3
  tfae_have 2 ↔ 3 := by
    rw [RingEquiv.isUURing_iff e]
    exact isSemipotentRing_uq_tfae (R := R).out 3 4
  tfae_have 1 ↔ 4 := by
    rw [isUQRing_ringEquiv_iff e]
    refine (isSemipotentRing_uq_tfae (R := R).out 1 2).trans ⟨fun h x ↦ ?_, fun h y ↦ ?_⟩
    · have hx : IsIdempotentElem (e x) := h (e x)
      simpa using hx.map e.symm
    · simpa using (h (e.symm y)).map e
  tfae_finish

/-- Companion `BooleanRing` constructor for a von Neumann regular UQ ring $R$. -/
@[instance_reducible]
def booleanRingOfIsVonNeumannRegularOfIsUQRing (R : Type*) [Ring R]
    [Ring.IsVonNeumannRegular R] [hUQ : IsUQRing R] : BooleanRing R :=
  booleanRingOfForallIsIdempotentElem
    ((isVonNeumannRegular_uq_tfae (R := R).out 1 4).mp hUQ)

end SemipotentAndRegular

end Papers.arxiv_2402_15455

end
