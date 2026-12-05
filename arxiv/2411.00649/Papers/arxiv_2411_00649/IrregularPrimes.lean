module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Busenhart, "Geometric Aspects to
   Diophantine Equations of the Form $x^2 + zxy + y^2 = M$ and $z$-Rings", arXiv:2411.00649,
   https://arxiv.org/abs/2411.00649. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2411_00649.LocalSolutions
public import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.RingTheory.Int.Basic

/-!
# Regular, Irregular, Type I/II, and Special Primes in $z$-Rings

This module formalizes Sections 4.5 and 4.6 of Chris Busenhart, *Geometric Aspects to Diophantine
Equations of the Form $x^2 + zxy + y^2 = M$ and $z$-Rings* (`arXiv:2411.00649v1`), under standard
Lean axioms.

We classify rational primes $p \in \mathbb{Z}$ with respect to $\mathbb{Z}[i_z]$ (`ZRing z`) into
regular, irregular, Type I, Type II, and special elements, establish the Gaussian and $z \in
\{0, \pm 1, \pm 2, \pm 3, 6\}$ examples, prove the two-of-three scalar divisibility lemma and the
primality of every irreducible factor of an irregular prime (`theo_prime_type_I`), and deduce the
mutual exclusivity of representations of $\pm M$ in factorial $z$-rings (`z ∉ {-3, 3}`).

## Main declarations

- `Papers.«arxiv-2411.00649».IsRegularElem`, `Papers.«arxiv-2411.00649».IsIrregularElem`,
  `Papers.«arxiv-2411.00649».IsTypeIElem`, `Papers.«arxiv-2411.00649».IsTypeIIElem`,
  `Papers.«arxiv-2411.00649».IsSpecialElem`: classification of primes $p \in \mathbb{Z}$ inside
  `ZRing z`.
- `Papers.«arxiv-2411.00649».lemma_ir_and_reg_primes`: regular-vs-irregular solvability criterion
  and conjugate norm factorization $p = \pm \alpha \overline{\alpha}$.
- `Papers.«arxiv-2411.00649».example_primes_Gaussian`,
  `Papers.«arxiv-2411.00649».example_z6_pm3_pm7`,
  `Papers.«arxiv-2411.00649».example_primes_z123`: explicit classifications in $\mathbb{Z}[i]$,
  $\mathbb{Z}[i_6]$, and $\mathbb{Z}[i_z]$ for $z \in \{0, \pm 1, \pm 2, \pm 3\}$.
- `Papers.«arxiv-2411.00649».lem_trinity_divisability`: two-of-three divisibility among
  $\mathrm{Re}(\alpha), \mathrm{Im}(\alpha), \mathrm{N}(\alpha)$ and scalar divisibility in
  `ZRing z`.
- `Papers.«arxiv-2411.00649».prop_norm_prime_argument`: divisibility of $\beta$ by $\alpha$ or
  $\overline{\alpha}$ when $p \mid \mathrm{N}(\beta)$.
- `Papers.«arxiv-2411.00649».coro_solvability_pm_p`: simultaneous Type I status of $p$ and $-p$
  characterizes $z \in \{-3, 3\}$.
- `Papers.«arxiv-2411.00649».theo_prime_type_I`: every irreducible factor of an irregular prime in
  `ZRing z` is a prime element.
- `Papers.«arxiv-2411.00649».primes_if_uniq_factor_domain`: in a factorial `ZRing z` with
  $z \notin \{-3, 3\}$, at most one of $x^2 + zxy + y^2 = \pm M$ is solvable.

## Source correspondence

- Section 4.5, Def. 4.38 (line 2421), Ex. 4.39 (`\label{example_primes_Gaussian}`, line 2430),
  Lem. 4.40 (`\label{lemma_ir_and_reg_primes}`, line 2435), Ex. 4.41 (`\label{example_z6_pm3_pm7}`,
  line 2449), & Ex. 4.42 (`\label{example_primes_z123}`, line 2529): `IsRegularElem`,
  `IsIrregularElem`, `IsTypeIElem`, `IsTypeIIElem`, `IsSpecialElem`, `example_primes_Gaussian`,
  `lemma_ir_and_reg_primes`, `example_z6_pm3_pm7`, `example_primes_z123`.
- Section 4.6, Lem. 4.43 (`\label{lem_trinity_divisability}`, line 2567), Prop. 4.44
  (`\label{prop_norm_prime_argument}`, line 2586), Cor. 4.45 (`\label{coro_solvability_pm_p}`,
  line 2634), Thm. 4.46 (`\label{theo_prime_type_I}`, line 2659), & Cor. 4.47
  (`\label{primes_if_uniq_factor_domain}`, line 2691): `lem_trinity_divisability`,
  `prop_norm_prime_argument`, `coro_solvability_pm_p`, `theo_prime_type_I`,
  `primes_if_uniq_factor_domain`.
-/

public section

namespace Papers.arxiv_2411_00649

open scoped QuadraticAlgebra

/-! ### Scalar integer casts in `ZRing z` -/

/-- Explicit coordinate representation of a scalar integer in `ZRing z`. -/
theorem intCast_zRing_eq_mk (z n : ℤ) : (n : ZRing z) = ⟨n, 0⟩ := by ext <;> simp

/-- `algebraMap ℤ (ZRing z)` coincides with integer coercion. -/
@[scoped grind =] theorem algebraMap_zRing_eq_intCast (z n : ℤ) :
    algebraMap ℤ (ZRing z) n = (n : ZRing z) := by ext <;> simp

/-- The norm of a scalar integer $n \in \mathbb{Z}[i_z]$ is $n^2$. -/
@[scoped grind =] theorem norm_intCast_zRing (z n : ℤ) : (n : ZRing z).norm = n ^ 2 := by
  rw [intCast_zRing_eq_mk, zRing_norm_eq]; dsimp only; ring

/-- Scalar integers in `ZRing z` are fixed by quadratic conjugation. -/
@[scoped grind =] theorem star_intCast_zRing (z n : ℤ) : star (n : ZRing z) = (n : ZRing z) := by
  ext <;> simp

/-- Scalar integers are preserved by the ring isomorphism `phi z`. -/
@[grind =] theorem phi_intCast_zRing (z n : ℤ) : phi z (n : ZRing z) = (n : ZRing (-z)) :=
  map_intCast (phi z) n

/-- Equality $(n : \mathbf{R}_z) = \alpha \overline{\alpha}$ is equivalent to $\mathrm{N}(\alpha) =
n$. -/
theorem intCast_eq_mul_star_iff {z n : ℤ} {α : ZRing z} :
    (n : ZRing z) = α * star α ↔ α.norm = n := by
  rw [(Nz_lemma_conj α).1, algebraMap_zRing_eq_intCast]
  exact ⟨fun h ↦ (Int.cast_injective h).symm, fun h ↦ h ▸ rfl⟩

/-- Equality $(n : \mathbf{R}_z) = -\alpha \overline{\alpha}$ is equivalent to $\mathrm{N}(\alpha)
= -n$. -/
theorem intCast_eq_neg_mul_star_iff {z n : ℤ} {α : ZRing z} :
    (n : ZRing z) = -(α * star α) ↔ α.norm = -n := by
  rw [(Nz_lemma_conj α).1, algebraMap_zRing_eq_intCast, ← Int.cast_neg]
  exact ⟨fun h ↦ neg_eq_iff_eq_neg.mp (Int.cast_injective h).symm, fun h ↦ by rw [h, neg_neg]⟩

/-! ### Section 4.5: Classification of primes in $\mathbb{Z}$ with respect to $\mathbb{Z}[i_z]$ -/

/-- A prime $p \in \mathbb{Z}$ is a regular element of `ZRing z` if $(p : \mathbf{R}_z)$ is
irreducible in `ZRing z`. -/
def IsRegularElem (z p : ℤ) : Prop := Prime p ∧ Irreducible (p : ZRing z)

theorem isRegularElem_def (z p : ℤ) : IsRegularElem z p = (Prime p ∧ Irreducible (p : ZRing z)) :=
  by rfl

@[simp, grind =] theorem isRegularElem_iff {z p : ℤ} :
    IsRegularElem z p ↔ Prime p ∧ Irreducible (p : ZRing z) := by rfl

/-- A prime $p \in \mathbb{Z}$ is an irregular element of `ZRing z` if $(p : \mathbf{R}_z)$ is not
irreducible in `ZRing z`. -/
def IsIrregularElem (z p : ℤ) : Prop := Prime p ∧ ¬Irreducible (p : ZRing z)

theorem isIrregularElem_def (z p : ℤ) :
    IsIrregularElem z p = (Prime p ∧ ¬Irreducible (p : ZRing z)) := by rfl

@[simp, grind =] theorem isIrregularElem_iff {z p : ℤ} :
    IsIrregularElem z p ↔ Prime p ∧ ¬Irreducible (p : ZRing z) := by rfl

/-- A prime $p \in \mathbb{Z}$ is of Type I in `ZRing z` if it is irregular and $x^2 + zxy + y^2 =
p$ is solvable over $\mathbb{Z}$. -/
def IsTypeIElem (z p : ℤ) : Prop := IsIrregularElem z p ∧ IsRepresented z p

theorem isTypeIElem_def (z p : ℤ) : IsTypeIElem z p = (IsIrregularElem z p ∧ IsRepresented z p) :=
  by rfl

@[simp, grind =] theorem isTypeIElem_iff {z p : ℤ} :
    IsTypeIElem z p ↔ IsIrregularElem z p ∧ IsRepresented z p := by rfl

/-- A prime $p \in \mathbb{Z}$ is of Type II in `ZRing z` if it is irregular and $x^2 + zxy + y^2 =
p$ is not solvable over $\mathbb{Z}$. -/
def IsTypeIIElem (z p : ℤ) : Prop := IsIrregularElem z p ∧ ¬IsRepresented z p

theorem isTypeIIElem_def (z p : ℤ) :
    IsTypeIIElem z p = (IsIrregularElem z p ∧ ¬IsRepresented z p) := by rfl

@[simp, grind =] theorem isTypeIIElem_iff {z p : ℤ} :
    IsTypeIIElem z p ↔ IsIrregularElem z p ∧ ¬IsRepresented z p := by rfl

/-- A prime $p \in \mathbb{Z}$ is a special element of `ZRing z` if it is irregular and admits a
factorization $p = \alpha \overline{\alpha}$ with $\alpha$ and $\overline{\alpha}$ associated in
`ZRing z`. -/
def IsSpecialElem (z p : ℤ) : Prop :=
  IsIrregularElem z p ∧ ∃ α : ZRing z, (p : ZRing z) = α * star α ∧ Associated α (star α)

theorem isSpecialElem_def (z p : ℤ) :
    IsSpecialElem z p =
      (IsIrregularElem z p ∧ ∃ α : ZRing z, (p : ZRing z) = α * star α ∧ Associated α (star α)) :=
  by rfl

@[simp, grind =] theorem isSpecialElem_iff {z p : ℤ} :
    IsSpecialElem z p ↔
      IsIrregularElem z p ∧ ∃ α : ZRing z, (p : ZRing z) = α * star α ∧ Associated α (star α) :=
  by rfl

/-- Norm formulation of `IsSpecialElem`: $p$ is special iff it is irregular and $p = \mathrm{N}
(\alpha)$ for some $\alpha \in \mathbf{R}_z$ associated to $\overline{\alpha}$. -/
theorem isSpecialElem_iff_norm {z p : ℤ} :
    IsSpecialElem z p ↔
      IsIrregularElem z p ∧ ∃ α : ZRing z, α.norm = p ∧ Associated α (star α) := by
  simp only [isSpecialElem_iff, intCast_eq_mul_star_iff]

/-- Every special element of `ZRing z` is of Type I. -/
theorem IsSpecialElem.isTypeIElem {z p : ℤ} (h : IsSpecialElem z p) : IsTypeIElem z p := by
  obtain ⟨hirr, α, hnorm, _⟩ := isSpecialElem_iff_norm.mp h
  exact isTypeIElem_iff.mpr ⟨hirr, isRepresented_iff.mpr ⟨α, hnorm⟩⟩

private theorem irreducible_phi_iff {z : ℤ} {x : ZRing z} :
    Irreducible (phi z x) ↔ Irreducible x := by
  have hu : ∀ y : ZRing z, IsUnit (phi z y) ↔ IsUnit y := fun y ↦
    ⟨fun h ↦ by simpa using h.map (phi z).symm.toMonoidHom,
     fun h ↦ h.map (phi z).toMonoidHom⟩
  refine ⟨fun h ↦ ⟨mt (hu x).mpr h.not_isUnit, fun a b hab ↦ ?_⟩,
    fun h ↦ ⟨mt (hu x).mp h.not_isUnit, fun a b hab ↦ ?_⟩⟩
  · rcases h.isUnit_or_isUnit (by rw [hab, map_mul]) with ha | hb
    · exact Or.inl ((hu a).mp ha)
    · exact Or.inr ((hu b).mp hb)
  · have hx : x = (phi z).symm a * (phi z).symm b :=
      (phi z).injective (by simp [hab])
    rcases h.isUnit_or_isUnit hx with ha | hb
    · exact Or.inl (by simpa using (hu _).mpr ha)
    · exact Or.inr (by simpa using (hu _).mpr hb)

/-- Invariance of `IsRegularElem` under $z \mapsto -z$. -/
@[grind =] theorem isRegularElem_neg_z_iff {z p : ℤ} :
    IsRegularElem (-z) p ↔ IsRegularElem z p := by
  simp only [isRegularElem_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [← phi_intCast_zRing z p, irreducible_phi_iff]

/-- Invariance of `IsIrregularElem` under $z \mapsto -z$. -/
@[grind =] theorem isIrregularElem_neg_z_iff {z p : ℤ} :
    IsIrregularElem (-z) p ↔ IsIrregularElem z p := by
  simp only [isIrregularElem_iff]
  refine and_congr_right fun _ ↦ not_congr ?_
  rw [← phi_intCast_zRing z p, irreducible_phi_iff]

/-- Invariance of `IsRepresented` under $z \mapsto -z$. -/
@[grind =] theorem isRepresented_neg_z_iff {z M : ℤ} :
    IsRepresented (-z) M ↔ IsRepresented z M :=
  ⟨fun h ↦ by obtain ⟨α, hα⟩ := isRepresented_iff.mp h
              refine isRepresented_iff.mpr ⟨(phi z).symm α, ?_⟩
              have h1 := norm_phi z ((phi z).symm α)
              rw [RingEquiv.apply_symm_apply] at h1
              exact h1.symm.trans hα,
   fun h ↦ by obtain ⟨α, hα⟩ := isRepresented_iff.mp h
              exact isRepresented_iff.mpr ⟨phi z α, by rw [norm_phi, hα]⟩⟩

/-- Invariance of `IsTypeIElem` under $z \mapsto -z$. -/
@[grind =] theorem isTypeIElem_neg_z_iff {z p : ℤ} :
    IsTypeIElem (-z) p ↔ IsTypeIElem z p := by
  rw [isTypeIElem_iff, isTypeIElem_iff, isIrregularElem_neg_z_iff, isRepresented_neg_z_iff]

/-- Invariance of `IsTypeIIElem` under $z \mapsto -z$. -/
@[grind =] theorem isTypeIIElem_neg_z_iff {z p : ℤ} :
    IsTypeIIElem (-z) p ↔ IsTypeIIElem z p := by
  rw [isTypeIIElem_iff, isTypeIIElem_iff, isIrregularElem_neg_z_iff, isRepresented_neg_z_iff]

/-- Invariance of `IsSpecialElem` under $z \mapsto -z$. -/
@[grind =] theorem isSpecialElem_neg_z_iff {z p : ℤ} :
    IsSpecialElem (-z) p ↔ IsSpecialElem z p := by
  rw [isSpecialElem_iff_norm, isSpecialElem_iff_norm, isIrregularElem_neg_z_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨α, hnorm, u, hu⟩
    refine ⟨(phi z).symm α, ?_, Units.map (phi z).symm.toMonoidHom u, ?_⟩
    · have h1 := norm_phi z ((phi z).symm α)
      rw [RingEquiv.apply_symm_apply] at h1
      exact h1.symm.trans hnorm
    · apply (phi z).injective
      rw [map_mul, RingEquiv.apply_symm_apply, phi_star, RingEquiv.apply_symm_apply]
      have hu' : phi z (((Units.map (phi z).symm.toMonoidHom u : (ZRing z)ˣ) : ZRing z)) = u :=
        (phi z).apply_symm_apply u
      rw [hu', hu]
  · rintro ⟨α, hnorm, u, hu⟩
    refine ⟨phi z α, by rw [norm_phi, hnorm], Units.map (phi z).toMonoidHom u, ?_⟩
    rw [← phi_star, ← hu, map_mul]; rfl

/-- Regular vs. irregular characterization (`\label{lemma_ir_and_reg_primes}`): a prime $p \in
\mathbb{Z}$ is regular in `ZRing z` iff neither $p$ nor $-p$ is represented by $x^2 + zxy + y^2$,
and if $p$ is irregular then $(p : \mathbf{R}_z) = \pm \alpha \overline{\alpha}$ with
$\mathrm{N}(\alpha) = \pm p$. -/
theorem lemma_ir_and_reg_primes {z p : ℤ} (hp : Prime p) :
    (IsRegularElem z p ↔ ¬IsRepresented z p ∧ ¬IsRepresented z (-p)) ∧
    (IsIrregularElem z p →
      ∃ α : ZRing z,
        ((p : ZRing z) = α * star α ∧ α.norm = p) ∨
        ((p : ZRing z) = -(α * star α) ∧ α.norm = -p)) := by
  have hp_not_unit : ¬IsUnit (p : ZRing z) := by
    rw [isUnit_zRing_iff, norm_intCast_zRing]
    rintro (h1 | hm1)
    · exact hp.not_isUnit (Int.isUnit_iff.mpr (sq_eq_one_iff.mp h1))
    · nlinarith [sq_nonneg p]
  have hfactor : ¬Irreducible (p : ZRing z) →
      ∃ α : ZRing z,
        ((p : ZRing z) = α * star α ∧ α.norm = p) ∨
        ((p : ZRing z) = -(α * star α) ∧ α.norm = -p) := fun hred ↦ by
    rw [irreducible_iff, not_and_or] at hred
    rcases hred with hu | hmul
    · exact absurd hp_not_unit hu
    · push Not at hmul
      obtain ⟨α, β, hαβ, hαu, hβu⟩ := hmul
      have hnorm_eq : p ^ 2 = α.norm * β.norm := by
        have := congrArg QuadraticAlgebra.norm hαβ
        rwa [norm_intCast_zRing, Nz_lemma_mul] at this
      have hp_nat : Nat.Prime p.natAbs := Int.prime_iff_natAbs_prime.mp hp
      have hnat_eq : p.natAbs ^ 2 = α.norm.natAbs * β.norm.natAbs := by
        rw [← Int.natAbs_pow, hnorm_eq, Int.natAbs_mul]
      have hdvd : α.norm.natAbs ∣ p.natAbs ^ 2 := ⟨β.norm.natAbs, hnat_eq⟩
      obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow hp_nat).mp hdvd
      have hα_ne1 : α.norm.natAbs ≠ 1 := fun h1 ↦
        hαu (isUnit_zRing_iff.mpr (Int.natAbs_eq_iff.mp h1))
      have hβ_ne1 : β.norm.natAbs ≠ 1 := fun h1 ↦
        hβu (isUnit_zRing_iff.mpr (Int.natAbs_eq_iff.mp h1))
      interval_cases k
      · simp only [pow_zero] at hk_eq; exact absurd hk_eq hα_ne1
      · simp only [pow_one] at hk_eq
        rcases Int.natAbs_eq_natAbs_iff.mp hk_eq with hαp | hαmp
        · exact ⟨α, Or.inl ⟨intCast_eq_mul_star_iff.mpr hαp, hαp⟩⟩
        · exact ⟨α, Or.inr ⟨intCast_eq_neg_mul_star_iff.mpr (by omega), hαmp⟩⟩
      · exfalso
        rw [hk_eq] at hnat_eq
        have hp2_pos : 0 < p.natAbs ^ 2 := pow_pos hp_nat.pos 2
        have hβ1 : β.norm.natAbs = 1 := Nat.eq_of_mul_eq_mul_left hp2_pos (by linarith)
        exact hβ_ne1 hβ1
  have hrep_to_red : IsRepresented z p ∨ IsRepresented z (-p) → ¬Irreducible (p : ZRing z) := by
    rintro (hrep | hrep) hirr
    · obtain ⟨α, hα⟩ := isRepresented_iff.mp hrep
      have hmul := intCast_eq_mul_star_iff.mpr hα
      rcases hirr.isUnit_or_isUnit hmul with hu | hu
      · rw [isUnit_zRing_iff, hα] at hu
        exact hp.not_isUnit (Int.isUnit_iff.mpr hu)
      · rw [isUnit_zRing_iff, (Nz_lemma_conj α).2, hα] at hu
        exact hp.not_isUnit (Int.isUnit_iff.mpr hu)
    · obtain ⟨α, hα⟩ := isRepresented_iff.mp hrep
      have hmul : (p : ZRing z) = (-α) * star α := by
        rw [neg_mul, intCast_eq_neg_mul_star_iff]; omega
      rcases hirr.isUnit_or_isUnit hmul with hu | hu
      · rw [isUnit_zRing_iff, QuadraticAlgebra.norm_neg, hα] at hu
        exact hp.not_isUnit (Int.isUnit_iff.mpr (by omega))
      · rw [isUnit_zRing_iff, (Nz_lemma_conj α).2, hα] at hu
        exact hp.not_isUnit (Int.isUnit_iff.mpr (by omega))
  refine ⟨⟨fun ⟨_, hirr⟩ ↦ ⟨fun h ↦ hrep_to_red (Or.inl h) hirr,
      fun h ↦ hrep_to_red (Or.inr h) hirr⟩, fun ⟨hnp, hnmp⟩ ↦ ⟨hp, ?_⟩⟩,
    fun ⟨_, hred⟩ ↦ hfactor hred⟩
  by_contra hred
  rcases hfactor hred with ⟨α, ⟨_, hα⟩ | ⟨_, hα⟩⟩
  · exact hnp (isRepresented_iff.mpr ⟨α, hα⟩)
  · exact hnmp (isRepresented_iff.mpr ⟨α, hα⟩)

private theorem prime_neg_int_iff {p : ℤ} : Prime (-p) ↔ Prime p := by
  rw [Int.prime_iff_natAbs_prime, Int.natAbs_neg, ← Int.prime_iff_natAbs_prime]

/-- Opposite-sign symmetry: $p$ is regular in `ZRing z` iff $-p$ is. -/
theorem isRegularElem_neg_iff {z p : ℤ} : IsRegularElem z (-p) ↔ IsRegularElem z p := by
  by_cases hp : Prime p
  · rw [(lemma_ir_and_reg_primes (prime_neg_int_iff.mpr hp)).1, (lemma_ir_and_reg_primes hp).1,
      neg_neg, and_comm]
  · have hnp : ¬Prime (-p) := mt prime_neg_int_iff.mp hp
    simp [isRegularElem_iff, hp, hnp]

/-- Opposite-sign symmetry for irregular primes. -/
theorem isIrregularElem_neg_iff {z p : ℤ} : IsIrregularElem z (-p) ↔ IsIrregularElem z p := by
  by_cases hp : Prime p
  · have hmp : Prime (-p) := prime_neg_int_iff.mpr hp
    simp only [isIrregularElem_iff, hp, hmp, true_and]
    exact not_congr ⟨fun h ↦ (isRegularElem_neg_iff.mp ⟨hmp, h⟩).2,
      fun h ↦ (isRegularElem_neg_iff.mpr ⟨hp, h⟩).2⟩
  · have hnp : ¬Prime (-p) := mt prime_neg_int_iff.mp hp
    simp [isIrregularElem_iff, hp, hnp]

/-- Every irregular prime in `ZRing z` is represented either as $p$ or as $-p$. -/
theorem IsIrregularElem.isRepresented_or_neg {z p : ℤ} (h : IsIrregularElem z p) :
    IsRepresented z p ∨ IsRepresented z (-p) := by
  obtain ⟨α, ⟨_, hα⟩ | ⟨_, hα⟩⟩ := (lemma_ir_and_reg_primes h.1).2 h
  · exact Or.inl (isRepresented_iff.mpr ⟨α, hα⟩)
  · exact Or.inr (isRepresented_iff.mpr ⟨α, hα⟩)

/-- Every element $\alpha \in \mathbf{R}_z$ whose norm has prime absolute value is irreducible. -/
theorem irreducible_of_prime_norm {z : ℤ} {α : ZRing z} (hp : Prime α.norm) : Irreducible α := by
  refine ⟨fun hu ↦ hp.not_isUnit (Int.isUnit_iff.mpr (isUnit_zRing_iff.mp hu)), fun a b hab ↦ ?_⟩
  have hnorm : α.norm = a.norm * b.norm := by rw [hab, Nz_lemma_mul]
  have hp_nat : Nat.Prime α.norm.natAbs := Int.prime_iff_natAbs_prime.mp hp
  have hnat : α.norm.natAbs = a.norm.natAbs * b.norm.natAbs := by rw [hnorm, Int.natAbs_mul]
  rcases (Nat.dvd_prime hp_nat).mp ⟨b.norm.natAbs, hnat⟩ with ha1 | hap
  · exact Or.inl (isUnit_zRing_iff.mpr (Int.natAbs_eq_iff.mp ha1))
  · rw [hap] at hnat
    have hb1 : b.norm.natAbs = 1 := Nat.eq_of_mul_eq_mul_left hp_nat.pos (by linarith)
    exact Or.inr (isUnit_zRing_iff.mpr (Int.natAbs_eq_iff.mp hb1))

/-- Complete classification of regular, irregular, Type I/II, and special primes in the Gaussian
integers $\mathbb{Z}[i] = \mathbf{R}_0$ (`\label{example_primes_Gaussian}`). -/
theorem example_primes_Gaussian :
    (∀ p : ℤ, Prime p → 0 < p →
      (IsRegularElem 0 p ↔ p ≡ 3 [ZMOD 4]) ∧
      (IsIrregularElem 0 p ↔ p = 2 ∨ p ≡ 1 [ZMOD 4])) ∧
    (∀ p : ℤ, IsIrregularElem 0 p →
      (0 < p ↔ IsTypeIElem 0 p) ∧ (p < 0 ↔ IsTypeIIElem 0 p)) ∧
    (∀ p : ℤ, IsSpecialElem 0 p ↔ p = 2) ∧
    (⟨0, 1⟩ : ZRing 0) * star (⟨1, 1⟩ : ZRing 0) = ⟨1, 1⟩ ∧
    ¬IsSpecialElem 0 (-2) := by
  have hnonneg_norm : ∀ α : ZRing 0, 0 ≤ α.norm := fun α ↦ by
    rw [zRing_norm_eq]; simp only [zero_mul, add_zero]; positivity
  have hnot_neg : ∀ n : ℤ, n < 0 → ¬IsRepresented 0 n := fun n hn hrep ↦ by
    obtain ⟨α, hα⟩ := isRepresented_iff.mp hrep
    linarith [hnonneg_norm α]
  have hmod3_not_rep : ∀ p : ℤ, p ≡ 3 [ZMOD 4] → ¬IsRepresented 0 p := fun p hp3 hrep ↦ by
    obtain ⟨α, hα⟩ := isRepresented_iff.mp hrep
    rw [zRing_norm_eq] at hα; simp only [zero_mul, add_zero] at hα
    rw [Int.ModEq] at hp3
    have hmod : (α.re ^ 2 + α.im ^ 2) % 4 = ((α.re % 4) ^ 2 + (α.im % 4) ^ 2) % 4 := by
      simp only [sq]
      rw [Int.add_emod, Int.mul_emod α.re, Int.mul_emod α.im, ← Int.add_emod]
    have hre0 := Int.emod_nonneg α.re (by decide : (4 : ℤ) ≠ 0)
    have hre4 := Int.emod_lt_of_pos α.re (by decide : (0 : ℤ) < 4)
    have him0 := Int.emod_nonneg α.im (by decide : (4 : ℤ) ≠ 0)
    have him4 := Int.emod_lt_of_pos α.im (by decide : (0 : ℤ) < 4)
    rw [hα] at hmod
    interval_cases (α.re % 4) <;> interval_cases (α.im % 4) <;> omega
  have hrep_of_not_mod3 : ∀ p : ℤ, Prime p → 0 < p → ¬(p ≡ 3 [ZMOD 4]) → IsRepresented 0 p := by
    intro p hp hpos hnot3
    let q : ℕ := p.natAbs
    have hqp : (q : ℤ) = p := Int.natAbs_of_nonneg hpos.le
    have hq_prime : Nat.Prime q := Int.prime_iff_natAbs_prime.mp hp
    have : Fact (Nat.Prime q) := ⟨hq_prime⟩
    have hq4 : q % 4 ≠ 3 := by
      intro h3; apply hnot3; rw [Int.ModEq, ← hqp]; exact_mod_cast h3
    obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq hq4
    refine isRepresented_iff.mpr ⟨⟨a, b⟩, ?_⟩
    rw [zRing_norm_eq]
    calc (a : ℤ) ^ 2 + 0 * (a : ℤ) * (b : ℤ) + (b : ℤ) ^ 2
        = ((a ^ 2 + b ^ 2 : ℕ) : ℤ) := by push_cast; ring
      _ = p := by rw [hab, hqp]
  have hp_trichotomy : ∀ p : ℤ, Prime p → 0 < p →
      (p ≡ 3 [ZMOD 4] ↔ ¬(p = 2 ∨ p ≡ 1 [ZMOD 4])) := fun p hp hpos ↦ by
    have hq_prime : Nat.Prime p.natAbs := Int.prime_iff_natAbs_prime.mp hp
    have hqp : (p.natAbs : ℤ) = p := Int.natAbs_of_nonneg hpos.le
    rw [Int.ModEq, Int.ModEq]
    rcases hq_prime.eq_two_or_odd with h2 | hodd
    · have hp2 : p = 2 := by omega
      subst hp2; decide
    · have hp_odd : p % 2 = 1 := by omega
      have h0 := Int.emod_nonneg p (by decide : (4 : ℤ) ≠ 0)
      have h4 := Int.emod_lt_of_pos p (by decide : (0 : ℤ) < 4)
      have hp_gt2 : p ≠ 2 := by omega
      omega
  refine ⟨fun p hp hpos ↦ ?_, fun p hirr ↦ ?_, fun p ↦ ?_, by decide, ?_⟩
  · have hreg : IsRegularElem 0 p ↔ p ≡ 3 [ZMOD 4] := by
      rw [(lemma_ir_and_reg_primes hp).1]
      refine ⟨fun ⟨hnp, _⟩ ↦ ?_, fun h3 ↦ ⟨hmod3_not_rep p h3, hnot_neg (-p) (by omega)⟩⟩
      by_contra hnot3
      exact hnp (hrep_of_not_mod3 p hp hpos hnot3)
    refine ⟨hreg, ?_⟩
    have htri := hp_trichotomy p hp hpos
    rw [isIrregularElem_iff]
    rw [isRegularElem_iff] at hreg
    tauto
  · have hp_ne0 : p ≠ 0 := hirr.1.ne_zero
    refine ⟨⟨fun hpos ↦ ⟨hirr, ?_⟩, fun ⟨_, hrep⟩ ↦ ?_⟩,
      ⟨fun hneg ↦ ⟨hirr, hnot_neg p hneg⟩, fun ⟨_, hnrep⟩ ↦ ?_⟩⟩
    · exact (hirr.isRepresented_or_neg).resolve_right (hnot_neg (-p) (by omega))
    · by_contra hle; exact hnot_neg p (lt_of_le_of_ne (not_lt.mp hle) hp_ne0) hrep
    · by_contra hge
      have hpos : 0 < p := lt_of_le_of_ne (not_lt.mp hge) hp_ne0.symm
      exact hnrep ((hirr.isRepresented_or_neg).resolve_right (hnot_neg (-p) (by omega)))
  · refine ⟨fun hsp ↦ ?_, ?_⟩
    · obtain ⟨hirr, α, hnorm, u, hu⟩ := isSpecialElem_iff_norm.mp hsp
      have hp_pos : 0 < p := by
        have h0 := hnonneg_norm α; have hne := hirr.1.ne_zero; omega
      have hu_norm : (u : ZRing 0).norm = 1 := by
        rcases isUnit_zRing_iff.mp u.isUnit with h1 | hm1
        · exact h1
        · linarith [hnonneg_norm (u : ZRing 0)]
      rw [zRing_norm_eq] at hu_norm hnorm
      simp only [zero_mul, add_zero] at hu_norm hnorm
      have hu_re_le : (u : ZRing 0).re ≤ 1 ∧ -1 ≤ (u : ZRing 0).re :=
        ⟨by nlinarith [sq_nonneg (u : ZRing 0).im], by nlinarith [sq_nonneg (u : ZRing 0).im]⟩
      have hre_eq := congrArg QuadraticAlgebra.re hu
      have him_eq := congrArg QuadraticAlgebra.im hu
      rw [zRing_mul_re, zRing_star_re] at hre_eq
      rw [zRing_mul_im, zRing_star_im] at him_eq
      simp only [zero_mul, add_zero] at hre_eq him_eq
      have hnot_sq : ∀ x : ℤ, p ≠ x ^ 2 := fun x hx ↦ by
        have hq : Nat.Prime p.natAbs := Int.prime_iff_natAbs_prime.mp hirr.1
        refine hq.not_isSquare ⟨x.natAbs, ?_⟩
        rw [← sq, ← Int.natAbs_pow, ← hx]
      rcases (show (u : ZRing 0).re = -1 ∨ (u : ZRing 0).re = 0 ∨ (u : ZRing 0).re = 1 by omega)
        with hure | hure | hure
      · rw [hure] at hu_norm hre_eq him_eq
        have huim : (u : ZRing 0).im = 0 := by nlinarith
        rw [huim] at hre_eq
        have hαre : α.re = 0 := by omega
        exact absurd (by rw [← hnorm, hαre]; ring : p = α.im ^ 2) (hnot_sq α.im)
      · rw [hure] at hu_norm hre_eq him_eq
        have huim_pm : (u : ZRing 0).im = -1 ∨ (u : ZRing 0).im = 1 := by
          have hsq1 : (u : ZRing 0).im ^ 2 = 1 := by linear_combination hu_norm
          exact sq_eq_one_iff.mp hsq1 |>.symm
        rcases huim_pm with huim | huim
        · rw [huim] at hre_eq him_eq
          have heq : α.im = α.re := by omega
          have hp2 : 2 ∣ p := ⟨α.re ^ 2, by rw [← hnorm, heq]; ring⟩
          have hq : Nat.Prime p.natAbs := Int.prime_iff_natAbs_prime.mp hirr.1
          rcases (Nat.dvd_prime hq).mp (Int.natAbs_dvd_natAbs.mpr hp2) with h1 | h2 <;> omega
        · rw [huim] at hre_eq him_eq
          have heq : α.im = -α.re := by omega
          have hp2 : 2 ∣ p := ⟨α.re ^ 2, by rw [← hnorm, heq]; ring⟩
          have hq : Nat.Prime p.natAbs := Int.prime_iff_natAbs_prime.mp hirr.1
          rcases (Nat.dvd_prime hq).mp (Int.natAbs_dvd_natAbs.mpr hp2) with h1 | h2 <;> omega
      · rw [hure] at hu_norm hre_eq him_eq
        have huim : (u : ZRing 0).im = 0 := by nlinarith
        rw [huim] at him_eq
        have hαim : α.im = 0 := by omega
        exact absurd (by rw [← hnorm, hαim]; ring : p = α.re ^ 2) (hnot_sq α.re)
    · rintro rfl
      have hp2 : Prime (2 : ℤ) := Int.prime_two
      have hrep2 : IsRepresented 0 2 := isRepresented_iff.mpr ⟨⟨1, 1⟩, by decide⟩
      have hirr2 : IsIrregularElem 0 2 :=
        ⟨hp2, fun hi ↦ ((lemma_ir_and_reg_primes hp2).1.mp ⟨hp2, hi⟩).1 hrep2⟩
      refine isSpecialElem_iff_norm.mpr ⟨hirr2, ⟨1, 1⟩, by decide, -unitOmega 0, ?_⟩
      rw [Units.val_neg, val_unitOmega]
      ext <;> simp
  · intro hneg2
    obtain ⟨_, α, hnorm, _⟩ := isSpecialElem_iff_norm.mp hneg2
    linarith [hnonneg_norm α]

/-- Classification of $\pm 3$ and $\pm 7$ in $\mathbb{Z}[i_6]$ (`\label{example_z6_pm3_pm7}`):
$-7$ is irregular of Type I, $7$ is irregular of Type II, and $-3, 3$ are regular (proved via
`coro_pos_sol` for $3$ and `theo_local_branch` on $\alpha = -2 + (6 - \sqrt{29}) i_6$ for $-3$). -/
theorem example_z6_pm3_pm7 :
    (⟨4, -1⟩ : ZRing 6).norm = -7 ∧
    IsIrregularElem 6 (-7) ∧ IsIrregularElem 6 7 ∧
    IsTypeIElem 6 (-7) ∧ IsTypeIIElem 6 7 ∧
    ¬IsRepresented 6 3 ∧ ¬IsRepresented 6 (-3) ∧
    IsRegularElem 6 (-3) ∧ IsRegularElem 6 3 := by
  have hp7 : Prime (7 : ℤ) := by rw [Int.prime_iff_natAbs_prime]; decide
  have hp3 : Prime (3 : ℤ) := by rw [Int.prime_iff_natAbs_prime]; decide
  have hnorm_m7 : (⟨4, -1⟩ : ZRing 6).norm = -7 := by decide
  have hrep_m7 : IsRepresented 6 (-7) := isRepresented_iff.mpr ⟨⟨4, -1⟩, hnorm_m7⟩
  have hnrep_7 : ¬IsRepresented 6 7 := example_exist_sol
  have hirr_7 : IsIrregularElem 6 7 :=
    ⟨hp7, fun hi ↦ ((lemma_ir_and_reg_primes hp7).1.mp ⟨hp7, hi⟩).2 hrep_m7⟩
  have hirr_m7 : IsIrregularElem 6 (-7) := isIrregularElem_neg_iff.mpr hirr_7
  have hnrep_3 : ¬IsRepresented 6 3 := by
    intro hrep
    obtain ⟨β, hβ⟩ := ((coro_pos_sol (by decide) (by decide)).1).mp hrep
    obtain ⟨hnorm, hre, him⟩ := isPosSolution_iff.mp hβ
    rw [zRing_norm_eq] at hnorm
    rcases eq_or_lt_of_le hre with hre0 | hre_pos
    · rw [← hre0] at hnorm
      by_cases h2 : β.im ≤ 2
      · interval_cases β.im <;> omega
      · nlinarith
    · rcases eq_or_lt_of_le him with him0 | him_pos
      · rw [← him0] at hnorm
        by_cases h2 : β.re ≤ 2
        · interval_cases β.re <;> omega
        · nlinarith
      · have : 1 ≤ β.re * β.im := by nlinarith
        nlinarith
  have hnrep_m3 : ¬IsRepresented 6 (-3) := by
    intro hrep
    set s : ℝ := Real.sqrt 29
    have hs_sq : s ^ 2 = 29 := Real.sq_sqrt (by norm_num)
    have hs_gt5 : 5 < s := by
      by_contra hle; push Not at hle
      have : s ^ 2 ≤ 5 ^ 2 := sq_le_sq.mpr (by
        rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (by norm_num)]; exact hle)
      linarith
    have hs_lt6 : s < 6 := by
      by_contra hge; push Not at hge
      have : 6 ^ 2 ≤ s ^ 2 := sq_le_sq.mpr (by
        rw [abs_of_pos (by norm_num), abs_of_nonneg (Real.sqrt_nonneg _)]; exact hge)
      linarith
    let α : RealZRing 6 := ⟨-2, 6 - s⟩
    have hαL : α ∈ levelSet 6 (-3) := by
      rw [mem_levelSet_iff, realZRing_norm_eq]; dsimp only [α]
      linear_combination hs_sq
    have hnonempty := ((theo_local_branch (by decide : (-3 : ℤ) ≠ 0)).mp hrep).2 α hαL
    obtain ⟨δ, hδ_sub, ⟨β, rfl⟩⟩ := hnonempty
    have hB : IsBranch 6 (-3) (branchOf 6 (-3) α) := isBranch_branchOf hαL
    have hαB : α ∈ branchOf 6 (-3) α := mem_branchOf_self hαL
    have hIαB : Ipos 6 α ∈ branchOf 6 (-3) α := hB.Ipos_mem (by decide) hαB
    have hcb : toRealZRing 6 β ∈ closedBranch (branchOf 6 (-3) α) α (Ipos 6 α) :=
      subbranch_subset_closedBranch_Ipos (by decide) (by decide) hB hαB hδ_sub
    have hconc := abs_realOrientedArea_add_le (by decide) (by decide) hB hαB hIαB hcb
    obtain ⟨hβL, hle0, hgt0⟩ :=
      (mem_subbranch_of_nonneg_of_neg (by decide) (by decide)).mp hδ_sub
    have hstep : realOrientedArea α (Ipos 6 α) = -3 := by
      rw [realOrientedArea_self_Ipos, mem_levelSet_iff.mp hαL]; norm_num
    have hcramer : realOrientedArea α (Ipos 6 α) * (β.re : ℝ) =
        realOrientedArea (toRealZRing 6 β) (Ipos 6 α) * α.re +
          realOrientedArea α (toRealZRing 6 β) * (Ipos 6 α).re := by
      simp only [realOrientedArea_def, re_toRealZRing, im_toRealZRing]; ring
    set u : ℝ := realOrientedArea (Ipos 6 α) (toRealZRing 6 β)
    set v : ℝ := -realOrientedArea α (toRealZRing 6 β)
    have hu_pos : 0 < u := hgt0
    have hv_nonneg : 0 ≤ v := by dsimp only [v]; linarith
    have huv_le : u + v ≤ 3 := by
      have h1 : |realOrientedArea α (toRealZRing 6 β)| = v := by
        dsimp only [v]; rw [abs_of_nonpos hle0]
      have h2 : |realOrientedArea (toRealZRing 6 β) (Ipos 6 α)| = u := by
        rw [realOrientedArea_swap, abs_neg]; dsimp only [u]; exact abs_of_pos hu_pos
      have h3 : |realOrientedArea α (Ipos 6 α)| = 3 := by rw [hstep]; norm_num
      linarith
    have hI_re : (Ipos 6 α).re = s - 6 := by rw [re_Ipos]; dsimp only [α]; ring
    have hlin : -3 * (β.re : ℝ) = 2 * u + (6 - s) * v := by
      rw [hstep, realOrientedArea_swap (Ipos 6 α) (toRealZRing 6 β), hI_re] at hcramer
      dsimp only [α, u, v] at hcramer ⊢
      linarith
    have hre_neg : (β.re : ℝ) < 0 := by nlinarith
    have hre_ge : (-2 : ℝ) ≤ (β.re : ℝ) := by nlinarith
    have hβ_re_lt : β.re < 0 := by exact_mod_cast hre_neg
    have hβ_re_ge : -2 ≤ β.re := by exact_mod_cast hre_ge
    have hnorm_β : β.re ^ 2 + 6 * β.re * β.im + β.im ^ 2 = -3 := by
      rw [← zRing_norm_eq]; exact toRealZRing_mem_levelSet_iff.mp hβL
    interval_cases β.re
    · have hsq29 : (β.im - 6) ^ 2 = 29 := by linear_combination hnorm_β
      by_cases hle : |β.im - 6| ≤ 5
      · nlinarith [sq_abs (β.im - 6), abs_nonneg (β.im - 6)]
      · push Not at hle
        have hge6 : 6 ≤ |β.im - 6| := by omega
        nlinarith [sq_abs (β.im - 6)]
    · have hsq5 : (β.im - 3) ^ 2 = 5 := by linear_combination hnorm_β
      by_cases hle : |β.im - 3| ≤ 2
      · nlinarith [sq_abs (β.im - 3), abs_nonneg (β.im - 3)]
      · push Not at hle
        have hge3 : 3 ≤ |β.im - 3| := by omega
        nlinarith [sq_abs (β.im - 3)]
  have hreg_3 : IsRegularElem 6 3 := (lemma_ir_and_reg_primes hp3).1.mpr ⟨hnrep_3, hnrep_m3⟩
  have hreg_m3 : IsRegularElem 6 (-3) := isRegularElem_neg_iff.mpr hreg_3
  exact ⟨hnorm_m7, hirr_m7, hirr_7, ⟨hirr_m7, hrep_m7⟩, ⟨hirr_7, hnrep_7⟩,
    hnrep_3, hnrep_m3, hreg_m3, hreg_3⟩

/-! ### Section 4.6: Irregular elements are products of prime elements -/

/-- Two-of-three and scalar divisibility in `ZRing z` (`\label{lem_trinity_divisability}`): if a
prime $p \in \mathbb{Z}$ divides any two of $\mathrm{Re}(\alpha), \mathrm{Im}(\alpha),
\mathrm{N}(\alpha)$, then $(p : \mathbf{R}_z) \mid \alpha$ and $p^2 \mid \mathrm{N}(\alpha)$; for
any $n \in \mathbb{Z}$, $(n : \mathbf{R}_z) \mid \alpha$ iff $n \mid \mathrm{Re}(\alpha)$ and
$n \mid \mathrm{Im}(\alpha)$. -/
theorem lem_trinity_divisability {z : ℤ} :
    (∀ {p : ℤ} (α : ZRing z), Prime p →
      ((p ∣ α.re ∧ p ∣ α.im) ∨ (p ∣ α.re ∧ p ∣ α.norm) ∨ (p ∣ α.im ∧ p ∣ α.norm)) →
      (p : ZRing z) ∣ α) ∧
    (∀ (p : ℤ) (α : ZRing z), p ∣ α.re ∧ p ∣ α.im → p ^ 2 ∣ α.norm) ∧
    (∀ (n : ℤ) (α : ZRing z), (n : ZRing z) ∣ α ↔ n ∣ α.re ∧ n ∣ α.im) := by
  have hscalar : ∀ (n : ℤ) (α : ZRing z), (n : ZRing z) ∣ α ↔ n ∣ α.re ∧ n ∣ α.im := fun n α ↦ by
    constructor
    · rintro ⟨β, rfl⟩
      rw [intCast_zRing_eq_mk]
      exact ⟨⟨β.re, by rw [zRing_mul_re]; dsimp only; ring⟩,
        ⟨β.im, by rw [zRing_mul_im]; dsimp only; ring⟩⟩
    · rintro ⟨⟨a₁, ha₁⟩, ⟨a₂, ha₂⟩⟩
      refine ⟨⟨a₁, a₂⟩, ?_⟩
      rw [intCast_zRing_eq_mk]
      ext
      · rw [zRing_mul_re]; dsimp only; linarith
      · rw [zRing_mul_im]; dsimp only; linarith
  refine ⟨fun {p} α hp htwo ↦ (hscalar p α).mpr ?_, fun p α ⟨⟨a₁, ha₁⟩, ⟨a₂, ha₂⟩⟩ ↦ ?_, hscalar⟩
  · rcases htwo with h | ⟨hre, hnorm⟩ | ⟨him, hnorm⟩
    · exact h
    · refine ⟨hre, ?_⟩
      have him2 : p ∣ α.im ^ 2 := by
        obtain ⟨a₁, ha₁⟩ := hre
        obtain ⟨m, hm⟩ := hnorm
        rw [zRing_norm_eq, ha₁] at hm
        exact ⟨m - p * a₁ ^ 2 - z * a₁ * α.im, by linear_combination hm⟩
      exact hp.dvd_of_dvd_pow him2
    · refine ⟨?_, him⟩
      have hre2 : p ∣ α.re ^ 2 := by
        obtain ⟨a₂, ha₂⟩ := him
        obtain ⟨m, hm⟩ := hnorm
        rw [zRing_norm_eq, ha₂] at hm
        exact ⟨m - z * α.re * a₂ - p * a₂ ^ 2, by linear_combination hm⟩
      exact hp.dvd_of_dvd_pow hre2
  · rw [zRing_norm_eq, ha₁, ha₂]
    exact ⟨a₁ ^ 2 + z * a₁ * a₂ + a₂ ^ 2, by ring⟩

/-- No prime $p \in \mathbb{Z}$ is irregular in $\mathbf{R}_{\pm 2}$, so any $z$-ring possessing an
irregular prime is an integral domain. -/
theorem not_isIrregularElem_of_abs_eq_two {z : ℤ} (hz : z = -2 ∨ z = 2) (p : ℤ) :
    ¬IsIrregularElem z p := by
  intro hirr
  have hp_nat : Nat.Prime p.natAbs := Int.prime_iff_natAbs_prime.mp hirr.1
  obtain ⟨α, ⟨_, hnorm⟩ | ⟨_, hnorm⟩⟩ := (lemma_ir_and_reg_primes hirr.1).2 hirr
  · rcases hz with rfl | rfl
    · have hsq : p = (α.re - α.im) ^ 2 := by rw [← hnorm, zRing_norm_eq]; ring
      refine hp_nat.not_isSquare ⟨(α.re - α.im).natAbs, ?_⟩
      rw [← sq, ← Int.natAbs_pow, ← hsq]
    · have hsq : p = (α.re + α.im) ^ 2 := by rw [← hnorm, zRing_norm_eq]; ring
      refine hp_nat.not_isSquare ⟨(α.re + α.im).natAbs, ?_⟩
      rw [← sq, ← Int.natAbs_pow, ← hsq]
  · rcases hz with rfl | rfl
    · have hsq : -p = (α.re - α.im) ^ 2 := by rw [← hnorm, zRing_norm_eq]; ring
      refine hp_nat.not_isSquare ⟨(α.re - α.im).natAbs, ?_⟩
      rw [← sq, ← Int.natAbs_pow, ← hsq, Int.natAbs_neg]
    · have hsq : -p = (α.re + α.im) ^ 2 := by rw [← hnorm, zRing_norm_eq]; ring
      refine hp_nat.not_isSquare ⟨(α.re + α.im).natAbs, ?_⟩
      rw [← sq, ← Int.natAbs_pow, ← hsq, Int.natAbs_neg]

/-- Any $z$-ring containing an irregular prime is an integral domain. -/
theorem IsIrregularElem.isDomain {z p : ℤ} (h : IsIrregularElem z p) : IsDomain (ZRing z) :=
  isDomain_zRing_iff.mpr ⟨fun hz ↦ not_isIrregularElem_of_abs_eq_two (Or.inl hz) p h,
    fun hz ↦ not_isIrregularElem_of_abs_eq_two (Or.inr hz) p h⟩

/-- Norm divisibility argument (`\label{prop_norm_prime_argument}`): if $p$ is irregular with
$(p : \mathbf{R}_z) = \pm \alpha \overline{\alpha}$ and $p \mid \mathrm{N}(\beta)$, then either
$\alpha \mid \beta$ or $\overline{\alpha} \mid \beta$ in `ZRing z`. -/
theorem prop_norm_prime_argument {z p : ℤ} {α β : ZRing z} (hp : IsIrregularElem z p)
    (hα : (p : ZRing z) = α * star α ∨ (p : ZRing z) = -(α * star α))
    (hβ : p ∣ β.norm) :
    α ∣ β ∨ star α ∣ β := by
  have : IsDomain (ZRing z) := hp.isDomain
  have hω_inv : (ω : ZRing z) * (((unitOmega z)⁻¹ : (ZRing z)ˣ) : ZRing z) = 1 := by
    rw [← val_unitOmega, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hp_dvd_α : p ∣ α.norm := by
    rcases hα with hpos | hneg
    · rw [intCast_eq_mul_star_iff.mp hpos]
    · rw [intCast_eq_neg_mul_star_iff.mp hneg]; exact dvd_neg.mpr dvd_rfl
  have hid : (α * β).re * (mirrorConj α * β).re =
      α.re * α.im * β.norm - β.re * β.im * α.norm := by
    simp only [zRing_mul_re, re_mirrorConj, im_mirrorConj, zRing_norm_eq]; ring
  have hdvd_prod : p ∣ (α * β).re * (mirrorConj α * β).re := by
    rw [hid]
    exact dvd_sub (dvd_mul_of_dvd_right hβ _) (dvd_mul_of_dvd_right hp_dvd_α _)
  have hα_ne : α ≠ 0 := by
    intro h0
    rcases hα with h | h
    · have h1 := intCast_eq_mul_star_iff.mp h
      rw [h0, QuadraticAlgebra.norm_zero] at h1
      exact hp.1.ne_zero h1.symm
    · have h1 := intCast_eq_neg_mul_star_iff.mp h
      rw [h0, QuadraticAlgebra.norm_zero] at h1
      exact hp.1.ne_zero (by omega)
  have hstar_ne : star α ≠ 0 := star_ne_zero.mpr hα_ne
  rcases hp.1.dvd_or_dvd hdvd_prod with hre1 | hre2
  · right
    have hdvd_p : (p : ZRing z) ∣ α * β :=
      lem_trinity_divisability.1 (α * β) hp.1
        (Or.inr (Or.inl ⟨hre1, by rw [Nz_lemma_mul]; exact dvd_mul_of_dvd_left hp_dvd_α _⟩))
    obtain ⟨γ, hγ⟩ := hdvd_p
    rcases hα with hpos | hneg
    · refine ⟨γ, mul_left_cancel₀ hα_ne ?_⟩
      calc α * β = (p : ZRing z) * γ := hγ
        _ = α * (star α * γ) := by rw [hpos]; ring
    · refine ⟨-γ, mul_left_cancel₀ hα_ne ?_⟩
      calc α * β = (p : ZRing z) * γ := hγ
        _ = α * (star α * (-γ)) := by rw [hneg]; ring
  · left
    have hdvd_p : (p : ZRing z) ∣ mirrorConj α * β :=
      lem_trinity_divisability.1 (mirrorConj α * β) hp.1
        (Or.inr (Or.inl ⟨hre2, by
          rw [Nz_lemma_mul, norm_mirrorConj]; exact dvd_mul_of_dvd_left hp_dvd_α _⟩))
    obtain ⟨γ, hγ⟩ := hdvd_p
    rw [lemma_mirror] at hγ
    rcases hα with hpos | hneg
    · refine ⟨(((unitOmega z)⁻¹ : (ZRing z)ˣ) : ZRing z) * γ, mul_left_cancel₀ hstar_ne ?_⟩
      apply mul_left_cancel₀ ((isUnit_omega z).ne_zero)
      calc (ω : ZRing z) * (star α * β) = (p : ZRing z) * γ := by linear_combination hγ
        _ = 1 * (α * star α) * γ := by rw [hpos, one_mul]
        _ = ((ω : ZRing z) * (((unitOmega z)⁻¹ : (ZRing z)ˣ) : ZRing z)) * (α * star α) * γ := by
          rw [hω_inv]
        _ = (ω : ZRing z) * (star α * (α * ((((unitOmega z)⁻¹ : (ZRing z)ˣ) : ZRing z) * γ))) := by
          ring
    · refine ⟨-((((unitOmega z)⁻¹ : (ZRing z)ˣ) : ZRing z) * γ), mul_left_cancel₀ hstar_ne ?_⟩
      apply mul_left_cancel₀ ((isUnit_omega z).ne_zero)
      calc (ω : ZRing z) * (star α * β) = (p : ZRing z) * γ := by linear_combination hγ
        _ = 1 * (-(α * star α)) * γ := by rw [hneg, one_mul]
        _ = ((ω : ZRing z) * (((unitOmega z)⁻¹ : (ZRing z)ˣ) : ZRing z)) * (-(α * star α)) * γ := by
          rw [hω_inv]
        _ = (ω : ZRing z) *
            (star α * (α * -((((unitOmega z)⁻¹ : (ZRing z)ˣ) : ZRing z) * γ))) := by
          ring

/-- Simultaneous Type I status of $p$ and $-p$ (`\label{coro_solvability_pm_p}`): for an irregular
prime $p$ in `ZRing z`, both $p$ and $-p$ are of Type I iff $z \in \{-3, 3\}$. -/
theorem coro_solvability_pm_p {z p : ℤ} (hp : IsIrregularElem z p) :
    (IsTypeIElem z p ∧ IsTypeIElem z (-p)) ↔ z = -3 ∨ z = 3 := by
  constructor
  · rintro ⟨⟨_, hrep_p⟩, ⟨_, hrep_mp⟩⟩
    obtain ⟨α₁, hα₁⟩ := isRepresented_iff.mp hrep_p
    obtain ⟨α₂, hα₂⟩ := isRepresented_iff.mp hrep_mp
    have hdiv := prop_norm_prime_argument hp (Or.inl (intCast_eq_mul_star_iff.mpr hα₁))
      ⟨-1, by linear_combination hα₂⟩
    have hp_ne : p ≠ 0 := hp.1.ne_zero
    rcases hdiv with ⟨ε, rfl⟩ | ⟨ε, rfl⟩
    · rw [Nz_lemma_mul, hα₁] at hα₂
      have hε : ε.norm = -1 := mul_left_cancel₀ hp_ne (by linarith)
      exact coro_z_eq_three_sol_neg_one.1 z |>.mp (isRepresented_iff.mpr ⟨ε, hε⟩)
    · rw [Nz_lemma_mul, (Nz_lemma_conj α₁).2, hα₁] at hα₂
      have hε : ε.norm = -1 := mul_left_cancel₀ hp_ne (by linarith)
      exact coro_z_eq_three_sol_neg_one.1 z |>.mp (isRepresented_iff.mpr ⟨ε, hε⟩)
  · intro hz
    have hz_mem : z ∈ ({-3, 3} : Set ℤ) := by simpa using hz
    have heq := coro_z_eq_three_sol_neg_one.2 z hz_mem p
    rcases hp.isRepresented_or_neg with hrep | hrep
    · exact ⟨⟨hp, hrep⟩, ⟨isIrregularElem_neg_iff.mpr hp, heq.mp hrep⟩⟩
    · exact ⟨⟨hp, heq.mpr hrep⟩, ⟨isIrregularElem_neg_iff.mpr hp, hrep⟩⟩

/-- Behavior of irregular and Type I primes for $z \in \{0, \pm 1, \pm 2, \pm 3\}$
(`\label{example_primes_z123}`): for $z = \pm 3$, $p$ is Type I iff $-p$ is Type I; existence of a
prime $p$ with both $\pm p$ of Type I characterizes $z \in \{-3, 3\}$; for $|z| \le 2$ no $\pm p$
are both Type I, and for $z = \pm 2$ there are no irregular elements at all. -/
theorem example_primes_z123 :
    (∀ z ∈ ({-3, 3} : Set ℤ), ∀ p : ℤ, Prime p → (IsTypeIElem z p ↔ IsTypeIElem z (-p))) ∧
    (∀ z : ℤ, (∃ p : ℤ, IsTypeIElem z p ∧ IsTypeIElem z (-p)) ↔ z = -3 ∨ z = 3) ∧
    (∀ z ∈ ({-2, -1, 0, 1, 2} : Set ℤ), ∀ p : ℤ, ¬(IsTypeIElem z p ∧ IsTypeIElem z (-p))) ∧
    (∀ z ∈ ({-2, 2} : Set ℤ), ∀ p : ℤ, ¬IsIrregularElem z p) := by
  refine ⟨fun z hz p _ ↦ ?_, fun z ↦ ⟨?_, ?_⟩, fun z hz p hboth ↦ ?_, fun z hz p ↦ ?_⟩
  · have heq := coro_z_eq_three_sol_neg_one.2 z hz p
    simp only [isTypeIElem_iff, isIrregularElem_neg_iff, heq]
  · rintro ⟨p, h1, h2⟩
    exact (coro_solvability_pm_p h1.1).mp ⟨h1, h2⟩
  · rintro (rfl | rfl)
    · have hp5 : Prime (5 : ℤ) := by rw [Int.prime_iff_natAbs_prime]; decide
      have hrep5 : IsRepresented (-3) 5 := isRepresented_iff.mpr ⟨⟨1, -1⟩, by decide⟩
      have hirr5 : IsIrregularElem (-3) 5 :=
        ⟨hp5, fun hi ↦ ((lemma_ir_and_reg_primes hp5).1.mp ⟨hp5, hi⟩).1 hrep5⟩
      exact ⟨5, (coro_solvability_pm_p hirr5).mpr (Or.inl rfl)⟩
    · have hp5 : Prime (5 : ℤ) := by rw [Int.prime_iff_natAbs_prime]; decide
      have hrep5 : IsRepresented 3 5 := isRepresented_iff.mpr ⟨⟨1, 1⟩, by decide⟩
      have hirr5 : IsIrregularElem 3 5 :=
        ⟨hp5, fun hi ↦ ((lemma_ir_and_reg_primes hp5).1.mp ⟨hp5, hi⟩).1 hrep5⟩
      exact ⟨5, (coro_solvability_pm_p hirr5).mpr (Or.inr rfl)⟩
  · have hz3 := (coro_solvability_pm_p hboth.1.1).mp hboth
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    omega
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    exact not_isIrregularElem_of_abs_eq_two hz p

/-- Every irreducible divisor of an irregular element in `ZRing z` is a prime element
(`\label{theo_prime_type_I}`). -/
theorem theo_prime_type_I {z p : ℤ} {α : ZRing z} (hp : IsIrregularElem z p)
    (hα_irr : Irreducible α) (hα_dvd : α ∣ (p : ZRing z)) :
    Prime α := by
  have : IsDomain (ZRing z) := hp.isDomain
  have hω_inv : (ω : ZRing z) * (((unitOmega z)⁻¹ : (ZRing z)ˣ) : ZRing z) = 1 := by
    rw [← val_unitOmega, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  obtain ⟨δ, hδ⟩ := hα_dvd
  have hnorm_eq : p ^ 2 = α.norm * δ.norm := by
    have := congrArg QuadraticAlgebra.norm hδ
    rwa [norm_intCast_zRing, Nz_lemma_mul] at this
  have hp_nat : Nat.Prime p.natAbs := Int.prime_iff_natAbs_prime.mp hp.1
  have hnat_eq : p.natAbs ^ 2 = α.norm.natAbs * δ.norm.natAbs := by
    rw [← Int.natAbs_pow, hnorm_eq, Int.natAbs_mul]
  obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow hp_nat).mp ⟨δ.norm.natAbs, hnat_eq⟩
  have hα_norm_pm : α.norm = p ∨ α.norm = -p := by
    interval_cases k
    · simp only [pow_zero] at hk_eq
      exact absurd (isUnit_zRing_iff.mpr (Int.natAbs_eq_iff.mp hk_eq)) hα_irr.not_isUnit
    · simp only [pow_one] at hk_eq
      exact Int.natAbs_eq_natAbs_iff.mp hk_eq
    · exfalso
      rw [hk_eq] at hnat_eq
      have hδ1 : δ.norm.natAbs = 1 :=
        Nat.eq_of_mul_eq_mul_left (pow_pos hp_nat.pos 2) (by linarith)
      have hδu : IsUnit δ := isUnit_zRing_iff.mpr (Int.natAbs_eq_iff.mp hδ1)
      obtain ⟨u, rfl⟩ := hδu
      exact hp.2 (hδ ▸ (Associated.irreducible_iff ⟨u, rfl⟩).mp hα_irr)
  have hp_dvd_αnorm : p ∣ α.norm := by
    rcases hα_norm_pm with h1 | h2
    · rw [h1]
    · rw [h2]; exact dvd_neg.mpr dvd_rfl
  have hα_ne : α ≠ 0 := hα_irr.ne_zero
  have hstar_ne : star α ≠ 0 := star_ne_zero.mpr hα_ne
  refine ⟨hα_ne, hα_irr.not_isUnit, fun β γ hdiv ↦ ?_⟩
  obtain ⟨ξ, hξ⟩ := hdiv
  have hdvd_mirror_prod : (p : ZRing z) ∣ mirrorConj α * (β * γ) := by
    rw [lemma_mirror, hξ]
    rcases hα_norm_pm with h1 | h2
    · refine ⟨(ω : ZRing z) * ξ, ?_⟩
      rw [intCast_eq_mul_star_iff.mpr h1]; ring
    · refine ⟨-((ω : ZRing z) * ξ), ?_⟩
      rw [intCast_eq_neg_mul_star_iff.mpr (by omega)]; ring
  have hre_prod : p ∣ (mirrorConj α * (β * γ)).re :=
    ((lem_trinity_divisability.2.2 p _).mp hdvd_mirror_prod).1
  have hid : (mirrorConj α * β).re * (mirrorConj α * γ).re =
      α.im * (mirrorConj α * (β * γ)).re + β.im * γ.im * α.norm := by
    simp only [zRing_mul_re, zRing_mul_im, re_mirrorConj, im_mirrorConj, zRing_norm_eq]; ring
  have hdvd_mul_re : p ∣ (mirrorConj α * β).re * (mirrorConj α * γ).re := by
    rw [hid]
    exact dvd_add (dvd_mul_of_dvd_right hre_prod _) (dvd_mul_of_dvd_right hp_dvd_αnorm _)
  have hcancel : ∀ η : ZRing z, p ∣ (mirrorConj α * η).re → α ∣ η := fun η hre_η ↦ by
    have hdvd_p : (p : ZRing z) ∣ mirrorConj α * η :=
      lem_trinity_divisability.1 (mirrorConj α * η) hp.1
        (Or.inr (Or.inl ⟨hre_η, by
          rw [Nz_lemma_mul, norm_mirrorConj]; exact dvd_mul_of_dvd_left hp_dvd_αnorm _⟩))
    obtain ⟨ζ, hζ⟩ := hdvd_p
    rw [lemma_mirror] at hζ
    rcases hα_norm_pm with h1 | h2
    · refine ⟨(((unitOmega z)⁻¹ : (ZRing z)ˣ) : ZRing z) * ζ, mul_left_cancel₀ hstar_ne ?_⟩
      apply mul_left_cancel₀ ((isUnit_omega z).ne_zero)
      calc (ω : ZRing z) * (star α * η) = (p : ZRing z) * ζ := by linear_combination hζ
        _ = 1 * (α * star α) * ζ := by rw [intCast_eq_mul_star_iff.mpr h1, one_mul]
        _ = ((ω : ZRing z) * (((unitOmega z)⁻¹ : (ZRing z)ˣ) : ZRing z)) * (α * star α) * ζ := by
          rw [hω_inv]
        _ = (ω : ZRing z) * (star α * (α * ((((unitOmega z)⁻¹ : (ZRing z)ˣ) : ZRing z) * ζ))) := by
          ring
    · refine ⟨-((((unitOmega z)⁻¹ : (ZRing z)ˣ) : ZRing z) * ζ), mul_left_cancel₀ hstar_ne ?_⟩
      apply mul_left_cancel₀ ((isUnit_omega z).ne_zero)
      calc (ω : ZRing z) * (star α * η) = (p : ZRing z) * ζ := by linear_combination hζ
        _ = 1 * (-(α * star α)) * ζ := by
          rw [intCast_eq_neg_mul_star_iff.mpr (by omega), one_mul]
        _ = ((ω : ZRing z) * (((unitOmega z)⁻¹ : (ZRing z)ˣ) : ZRing z)) *
            (-(α * star α)) * ζ := by rw [hω_inv]
        _ = (ω : ZRing z) *
            (star α * (α * -((((unitOmega z)⁻¹ : (ZRing z)ˣ) : ZRing z) * ζ))) := by
          ring
  rcases hp.1.dvd_or_dvd hdvd_mul_re with hβ_re | hγ_re
  · exact Or.inl (hcancel β hβ_re)
  · exact Or.inr (hcancel γ hγ_re)

/-- In a unique factorization domain `ZRing z` with $z \notin \{-3, 3\}$, at most one of the
Diophantine equations $x^2 + zxy + y^2 = M$ and $x^2 + zxy + y^2 = -M$ is solvable
(`\label{primes_if_uniq_factor_domain}`). -/
theorem primes_if_uniq_factor_domain {z : ℤ} (hUFD : UniqueFactorizationMonoid (ZRing z))
    (hz : z ∉ ({-3, 3} : Set ℤ)) (M : ℤ) :
    {m ∈ ({M, -M} : Set ℤ) | IsRepresented z m}.ncard ≤ 1 ∧
    (M ≠ 0 → ¬(IsRepresented z M ∧ IsRepresented z (-M))) := by
  have : UniqueFactorizationMonoid (ZRing z) := hUFD
  have hmain : ∀ n : ℕ, ∀ K : ℤ, K.natAbs = n → K ≠ 0 →
      ¬(IsRepresented z K ∧ IsRepresented z (-K)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro K hK_abs hK_ne ⟨hrep_K, hrep_mK⟩
      rcases (show n = 0 ∨ n = 1 ∨ 2 ≤ n by omega) with rfl | rfl | hn2
      · exact hK_ne (Int.natAbs_eq_zero.mp hK_abs)
      · have hz3 : z = -3 ∨ z = 3 := by
          rcases Int.natAbs_eq_iff.mp hK_abs with rfl | rfl
          · exact (coro_z_eq_three_sol_neg_one.1 z).mp hrep_mK
          · exact (coro_z_eq_three_sol_neg_one.1 z).mp (by simpa using hrep_K)
        exact hz (by simpa using hz3)
      · let q : ℕ := n.minFac
        have hq_prime : Nat.Prime q := Nat.minFac_prime (by omega)
        have hq_dvd_n : q ∣ n := Nat.minFac_dvd n
        let p : ℤ := (q : ℤ)
        have hp_prime : Prime p := Int.prime_iff_natAbs_prime.mpr (by simpa [p] using hq_prime)
        have hp_dvd_K : p ∣ K :=
          Int.ofNat_dvd_left.mpr (hK_abs ▸ hq_dvd_n)
        obtain ⟨α, hα⟩ := isRepresented_iff.mp hrep_K
        obtain ⟨β, hβ⟩ := isRepresented_iff.mp hrep_mK
        by_cases hp_irr : Irreducible (p : ZRing z)
        · have hp_zprime : Prime (p : ZRing z) :=
            UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr
          have hdvd_αstar : (p : ZRing z) ∣ α * star α := by
            rw [← intCast_eq_mul_star_iff.mpr hα]
            exact map_dvd (Int.castRingHom (ZRing z)) hp_dvd_K
          have hdvd_α : (p : ZRing z) ∣ α := by
            rcases hp_zprime.dvd_or_dvd hdvd_αstar with h1 | ⟨ξ, hξ⟩
            · exact h1
            · refine ⟨star ξ, ?_⟩
              calc α = star (star α) := (star_star α).symm
                _ = star ((p : ZRing z) * ξ) := by rw [hξ]
                _ = (p : ZRing z) * star ξ := by rw [star_mul', star_intCast_zRing]
          have hdvd_βstar : (p : ZRing z) ∣ β * star β := by
            rw [← intCast_eq_mul_star_iff.mpr hβ]
            exact map_dvd (Int.castRingHom (ZRing z)) (dvd_neg.mpr hp_dvd_K)
          have hdvd_β : (p : ZRing z) ∣ β := by
            rcases hp_zprime.dvd_or_dvd hdvd_βstar with h1 | ⟨ξ, hξ⟩
            · exact h1
            · refine ⟨star ξ, ?_⟩
              calc β = star (star β) := (star_star β).symm
                _ = star ((p : ZRing z) * ξ) := by rw [hξ]
                _ = (p : ZRing z) * star ξ := by rw [star_mul', star_intCast_zRing]
          obtain ⟨α', rfl⟩ := hdvd_α
          obtain ⟨β', rfl⟩ := hdvd_β
          rw [Nz_lemma_mul, norm_intCast_zRing] at hα hβ
          have hp2_ne : p ^ 2 ≠ 0 := pow_ne_zero 2 hp_prime.ne_zero
          let K' : ℤ := α'.norm
          have hK_eq : K = p ^ 2 * K' := hα.symm
          have hβ'_norm : β'.norm = -K' := mul_left_cancel₀ hp2_ne (by linarith)
          have hK'_ne : K' ≠ 0 := fun h0 ↦ hK_ne (by rw [hK_eq, h0, mul_zero])
          have hK'_lt : K'.natAbs < n := by
            have hmul_abs : n = q ^ 2 * K'.natAbs := by
              rw [← hK_abs, hK_eq, Int.natAbs_mul, Int.natAbs_pow]
              rfl
            have hq2_gt1 : 1 < q ^ 2 := one_lt_pow₀ hq_prime.one_lt (by decide)
            have hpos : 0 < K'.natAbs := Int.natAbs_pos.mpr hK'_ne
            nlinarith
          exact ih K'.natAbs hK'_lt K' rfl hK'_ne
            ⟨isRepresented_iff.mpr ⟨α', rfl⟩, isRepresented_iff.mpr ⟨β', hβ'_norm⟩⟩
        · have hirr_elem : IsIrregularElem z p := ⟨hp_prime, hp_irr⟩
          obtain ⟨γ, ⟨hγ_mul, hγ_norm⟩ | ⟨hγ_mul, hγ_norm⟩⟩ :=
            (lemma_ir_and_reg_primes hp_prime).2 hirr_elem
          · have hα_div := prop_norm_prime_argument hirr_elem (Or.inl hγ_mul) (hα ▸ hp_dvd_K)
            have hβ_div := prop_norm_prime_argument hirr_elem (Or.inl hγ_mul)
              (hβ ▸ dvd_neg.mpr hp_dvd_K)
            have hex_α : ∃ α₁ : ZRing z, α₁.norm = K ∧ γ ∣ α₁ := by
              rcases hα_div with hd | ⟨ξ, hξ⟩
              · exact ⟨α, hα, hd⟩
              · refine ⟨star α, by rw [(Nz_lemma_conj α).2, hα], star ξ, ?_⟩
                rw [hξ, star_mul', star_star]
            have hex_β : ∃ β₁ : ZRing z, β₁.norm = -K ∧ γ ∣ β₁ := by
              rcases hβ_div with hd | ⟨ξ, hξ⟩
              · exact ⟨β, hβ, hd⟩
              · refine ⟨star β, by rw [(Nz_lemma_conj β).2, hβ], star ξ, ?_⟩
                rw [hξ, star_mul', star_star]
            obtain ⟨α₁, hα₁_norm, α', rfl⟩ := hex_α
            obtain ⟨β₁, hβ₁_norm, β', rfl⟩ := hex_β
            rw [Nz_lemma_mul, hγ_norm] at hα₁_norm hβ₁_norm
            let K' : ℤ := α'.norm
            have hK_eq : K = p * K' := hα₁_norm.symm
            have hβ'_norm : β'.norm = -K' := mul_left_cancel₀ hp_prime.ne_zero (by linarith)
            have hK'_ne : K' ≠ 0 := fun h0 ↦ hK_ne (by rw [hK_eq, h0, mul_zero])
            have hK'_lt : K'.natAbs < n := by
              have hmul_abs : n = q * K'.natAbs := by
                rw [← hK_abs, hK_eq, Int.natAbs_mul]; rfl
              have hq_gt1 : 1 < q := hq_prime.one_lt
              have hpos : 0 < K'.natAbs := Int.natAbs_pos.mpr hK'_ne
              nlinarith
            exact ih K'.natAbs hK'_lt K' rfl hK'_ne
              ⟨isRepresented_iff.mpr ⟨α', rfl⟩, isRepresented_iff.mpr ⟨β', hβ'_norm⟩⟩
          · have hα_div := prop_norm_prime_argument hirr_elem (Or.inr hγ_mul) (hα ▸ hp_dvd_K)
            have hβ_div := prop_norm_prime_argument hirr_elem (Or.inr hγ_mul)
              (hβ ▸ dvd_neg.mpr hp_dvd_K)
            have hex_α : ∃ α₁ : ZRing z, α₁.norm = K ∧ γ ∣ α₁ := by
              rcases hα_div with hd | ⟨ξ, hξ⟩
              · exact ⟨α, hα, hd⟩
              · refine ⟨star α, by rw [(Nz_lemma_conj α).2, hα], star ξ, ?_⟩
                rw [hξ, star_mul', star_star]
            have hex_β : ∃ β₁ : ZRing z, β₁.norm = -K ∧ γ ∣ β₁ := by
              rcases hβ_div with hd | ⟨ξ, hξ⟩
              · exact ⟨β, hβ, hd⟩
              · refine ⟨star β, by rw [(Nz_lemma_conj β).2, hβ], star ξ, ?_⟩
                rw [hξ, star_mul', star_star]
            obtain ⟨α₁, hα₁_norm, α', rfl⟩ := hex_α
            obtain ⟨β₁, hβ₁_norm, β', rfl⟩ := hex_β
            rw [Nz_lemma_mul, hγ_norm] at hα₁_norm hβ₁_norm
            let K' : ℤ := α'.norm
            have hK_eq : K = (-p) * K' := hα₁_norm.symm
            have hβ'_norm : β'.norm = -K' :=
              mul_left_cancel₀ (neg_ne_zero.mpr hp_prime.ne_zero) (by linarith)
            have hK'_ne : K' ≠ 0 := fun h0 ↦ hK_ne (by rw [hK_eq, h0, mul_zero])
            have hK'_lt : K'.natAbs < n := by
              have hmul_abs : n = q * K'.natAbs := by
                rw [← hK_abs, hK_eq, Int.natAbs_mul, Int.natAbs_neg]; rfl
              have hq_gt1 : 1 < q := hq_prime.one_lt
              have hpos : 0 < K'.natAbs := Int.natAbs_pos.mpr hK'_ne
              nlinarith
            exact ih K'.natAbs hK'_lt K' rfl hK'_ne
              ⟨isRepresented_iff.mpr ⟨α', rfl⟩, isRepresented_iff.mpr ⟨β', hβ'_norm⟩⟩
  refine ⟨?_, fun hM ↦ hmain M.natAbs M rfl hM⟩
  by_cases hM0 : M = 0
  · subst hM0
    have hsub : {m ∈ ({(0 : ℤ), -(0 : ℤ)} : Set ℤ) | IsRepresented z m} ⊆ {0} := by
      intro m hm
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, neg_zero, or_self] at hm ⊢
      exact hm.1
    exact (Set.ncard_le_ncard hsub (Set.finite_singleton 0)).trans (by simp)
  · have hnot_both := hmain M.natAbs M rfl hM0
    by_cases h1 : IsRepresented z M
    · have h2 : ¬IsRepresented z (-M) := fun h ↦ hnot_both ⟨h1, h⟩
      have hsub : {m ∈ ({M, -M} : Set ℤ) | IsRepresented z m} ⊆ {M} := by
        rintro m ⟨rfl | rfl, hm⟩
        · rfl
        · exact absurd hm h2
      exact (Set.ncard_le_ncard hsub (Set.finite_singleton M)).trans (by simp)
    · have hsub : {m ∈ ({M, -M} : Set ℤ) | IsRepresented z m} ⊆ {-M} := by
        rintro m ⟨rfl | rfl, hm⟩
        · exact absurd hm h1
        · rfl
      exact (Set.ncard_le_ncard hsub (Set.finite_singleton (-M))).trans (by simp)

end Papers.arxiv_2411_00649
