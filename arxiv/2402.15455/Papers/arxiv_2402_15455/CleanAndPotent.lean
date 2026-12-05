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

public import PaperLib.RingTheory.Idempotents.CleanExchange
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Artinian.Defs
public import Papers.arxiv_2402_15455.BasicConstructions
public import Papers.arxiv_2402_15455.StructureAndSemipotent
public import TauCeti.RingTheory.Idempotents.Corner.Basic
import PaperLib.RingTheory.Noetherian.FormalTriangular
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Ring.ULift
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import TauCeti.RingTheory.Idempotents.Corner.Jacobson
import TauCeti.RingTheory.Jacobson.Basic
import TauCeti.RingTheory.Jacobson.Semiperfect

/-!
# Clean, Strongly Quasi Nil-Clean, Potent, Artinian, and $J$-Clean UQ Rings

This module formalizes the clean, strongly quasi nil-clean, potent, Artinian, finite, and
$J$-clean characterizations of UQ rings in the second half of Section 3 of `arXiv:2402.15455v1`
(*Rings with $u - 1$ quasinilpotent for each unit $u$*, by Peter Danchev, Arash Javan, Omid
Hasanzadeh, and Ahmad Moussavi), together with genuine counterexamples and sharp repairs for two
discrepancies in the compiled source, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2402_15455.IsUQRing.isCleanElem_iff_isQuasiNilCleanElem`,
  `Papers.arxiv_2402_15455.IsUQRing.isStronglyCleanElem_iff_isStronglyQuasiNilCleanElem`:
  in any UQ ring, an element is clean (resp. strongly clean) if and only if it is quasi nil-clean
  (resp. strongly quasi nil-clean).
- `Papers.arxiv_2402_15455.isUQRing_clean_tfae`,
  `Papers.arxiv_2402_15455.exists_isUQRing_and_isCleanElem_not_isStronglyQuasiNilCleanElem`,
  `Papers.arxiv_2402_15455.not_forall_isUQRing_isCleanElem_imp_isStronglyQuasiNilCleanElem`:
  the three-way equivalence characterizing UQ rings via strongly clean elements and central
  idempotent-plus-quasinilpotent unit decompositions, paired with a formal-triangular UQ ring
  counterexample refuting the literal clean-to-strongly-quasi-nil-clean implication.
- `Papers.arxiv_2402_15455.IsStronglyQuasiNilCleanRing.toIsUQRing`,
  `Papers.arxiv_2402_15455.IsStronglyQuasiNilCleanRing.toIsStronglyCleanRing`,
  `Papers.arxiv_2402_15455.isStronglyQuasiNilCleanRing_iff_isUQRing_and_isStronglyCleanRing`,
  `Papers.arxiv_2402_15455.isGSDrazinRing_iff_isUQRing_and_isStronglyCleanRing`:
  characterizations of strongly quasi nil-clean and gs-Drazin rings as strongly clean UQ rings.
- `Papers.arxiv_2402_15455.IsPotentRing.corner_quotient_jacobson_add_ne_one_of_isUnit` and
  `IsPotentRing.not_nonempty_corner_quotient_jacobson_ringEquiv_matrix_two`:
  structural obstructions in $\overline{R} = R / J(R)$ for potent UQ rings, together with
  boundary counterexamples on $\mathbb{Z}_2$ at $\bar{e} = 0$ and the zero ring $\mathbb{Z}_1$.
- `Papers.arxiv_2402_15455.isPotentRing_uq_tfae`,
  `Papers.arxiv_2402_15455.IsPotentRing.booleanRingQuotientJacobson`,
  `Papers.arxiv_2402_15455.isArtinianRing_uq_tfae`,
  `Papers.arxiv_2402_15455.finite_uq_tfae`:
  six-way equivalence for potent UQ rings and three-way UQ/UJ/UU equivalences for Artinian and
  finite rings.
- `Papers.arxiv_2402_15455.isPotentRing_and_isUQRing_iff_isJCleanRing`:
  a ring is a potent UQ ring if and only if it is $J$-clean.

## Source correspondence

- `main.tex` Section 3 (`arXiv:2402.15455v1`):
  - Proposition 3.15 (`\label{pro clean element}`, lines 622–636):
    `IsUQRing.isCleanElem_iff_isQuasiNilCleanElem`,
    `IsUQRing.isStronglyCleanElem_iff_isStronglyQuasiNilCleanElem`.
  - Corollary 3.16 (`\label{impor cor equ}`, lines 640–658): `isUQRing_clean_tfae`,
    `isUQRing_iff_forall_isStronglyCleanElem_imp_isStronglyQuasiNilCleanElem`,
    `isUQRing_iff_forall_isUnit_exists_central_idempotent_add_quasinilpotent`,
    `exists_isUQRing_and_isCleanElem_not_isStronglyQuasiNilCleanElem`.
  - Corollary 3.17 (`\label{cor1}`, lines 662–668), Lemma 3.18 (`\label{cor2}`, lines 670–676),
    and unlabelled Corollary 3.19 (lines 680–690):
    `IsStronglyQuasiNilCleanRing.toIsUQRing`,
    `IsStronglyQuasiNilCleanRing.toIsStronglyCleanRing`,
    `isStronglyQuasiNilCleanRing_iff_isUQRing_and_isStronglyCleanRing`,
    `isGSDrazinRing_iff_isUQRing_and_isStronglyCleanRing`.
  - Lemma 3.20 (`\label{exe}`, lines 692–708):
    `IsPotentRing.corner_quotient_jacobson_add_ne_one_of_isUnit`,
    `IsPotentRing.val_corner_quotient_jacobson_add_ne_of_isUnit`,
    `IsPotentRing.not_nonempty_corner_quotient_jacobson_ringEquiv_matrix_two`,
    `exists_isPotentRing_isUQRing_zero_corner_units_add_eq_one`,
    `exists_isPotentRing_isUQRing_zero_corner_ringEquiv_matrix_two_zmod_one`.
  - Corollary 3.21 (`\label{exe 2}`, lines 712–737): `isPotentRing_uq_tfae`,
    `IsPotentRing.booleanRingQuotientJacobson`, `IsPotentRing.isUQRing_iff_isUJRing`.
  - Example 3.22 (lines 739–751) and Corollary 3.23 (lines 753–761):
    `isArtinianRing_uq_tfae`, `finite_uq_tfae`.
  - Unlabelled Corollary 3.24 (lines 763–775):
    `isPotentRing_and_isUQRing_iff_isJCleanRing`.

## Formalization Notes

- In `main.tex` Corollary 3.16(2) (`\label{impor cor equ}`, line 645), condition (2) is stated as
  "Every clean element is a strongly quasi nil-clean", whereas its proof of `(1) ⇒ (2)` appeals to
  Proposition 3.15(2) (which requires the element to be *strongly* clean) and its proof of
  `(2) ⇒ (1)` only applies (2) to units $u \in U(R)$, noting explicitly that $u$ is strongly
  clean. Over a formal triangular UQ ring built from the local UJ subring of $\mathbb{F}_2(X)$
  twisted by $X \mapsto X + 1$, there exists a clean element that is not strongly quasi nil-clean
  (`exists_isUQRing_and_isCleanElem_not_isStronglyQuasiNilCleanElem`). Replacing "clean" by
  "strongly clean" in (2) restores the equivalence (`isUQRing_clean_tfae`). See
  `README.md#formalization-notes`.
- In `main.tex` Lemma 3.20 (`\label{exe}`, lines 695–697), part (1) omits $\bar{e} \neq 0$ and
  part (2) omits $S \neq 0$ (`[Nontrivial S]`), hypotheses that are explicitly present where
  Lemma 3.20 is invoked in the proof of Corollary 3.21 (lines 734–736). For $R = \mathbb{Z}_2$ and
  $\bar{e} = 0$, the corner ring $\bar{e} \overline{R} \bar{e}$ is the zero ring, where
  $\bar{0} + \bar{0} = \bar{0} = \bar{e}$ with $\bar{0} \in U(\bar{e} \overline{R} \bar{e})$ and
  $\bar{e} \overline{R} \bar{e} \simeq M_2(\mathbb{Z}_1)$. See `README.md#formalization-notes`.
-/

public section

universe u

namespace Papers.arxiv_2402_15455

open MulOpposite PaperLib Polynomial

/-! ### 1. Clean and Strongly Clean Elements in UQ Rings -/

section CleanElements

variable {R : Type*} [Ring R]

/-- In any UQ ring $R$, an element $a \in R$ is clean if and only if $a$ is quasi nil-clean. -/
theorem IsUQRing.isCleanElem_iff_isQuasiNilCleanElem [IsUQRing R] {a : R} :
    Ring.IsCleanElem a ↔ IsQuasiNilCleanElem a := by
  constructor
  · intro ha
    rcases Ring.isCleanElem_iff.mp ha with ⟨e, u, he, hu, rfl⟩
    let q : R := u - 1
    have hq : Ring.IsQuasinilpotent q := IsUQRing.isQuasinilpotent_sub_one hu
    have h2e : (2 : R) * e ∈ Ring.jacobson R :=
      Ideal.mul_mem_right e (Ring.jacobson R) IsUQRing.two_mem_jacobson
    have hu' : IsUnit ((1 + q) + (2 : R) * e) :=
      isUnit_add_of_mem_jacobson (isQuasinilpotent_isUnit_one_add hq) h2e
    have hq' : Ring.IsQuasinilpotent ((2 : R) * e + q) := by
      have h := IsUQRing.isQuasinilpotent_sub_one hu'
      have heq : ((1 + q) + (2 : R) * e) - 1 = (2 : R) * e + q := by abel
      rwa [heq] at h
    refine isQuasiNilCleanElem_iff_exists_add.mpr ⟨1 - e, (2 : R) * e + q, he.one_sub, hq', ?_⟩
    dsimp [q]
    rw [← one_add_one_eq_two, add_mul, one_mul]
    abel
  · intro ha
    rcases isQuasiNilCleanElem_iff_exists_add.mp ha with ⟨e, q, he, hq, rfl⟩
    have h2e : (2 : R) * e ∈ Ring.jacobson R :=
      Ideal.mul_mem_right e (Ring.jacobson R) IsUQRing.two_mem_jacobson
    have hu1 : IsUnit ((1 - q) - (2 : R) * e) :=
      isUnit_sub_of_mem_jacobson (isQuasinilpotent_isUnit_one_sub hq) h2e
    have hu : IsUnit (-((1 - q) - (2 : R) * e)) := hu1.neg
    refine Ring.isCleanElem_iff.mpr ⟨1 - e, -((1 - q) - (2 : R) * e), he.one_sub, hu, ?_⟩
    rw [← one_add_one_eq_two, add_mul, one_mul]
    abel

/-- In any UQ ring $R$, an element $a \in R$ is strongly clean if and only if $a$ is strongly
quasi nil-clean. -/
theorem IsUQRing.isStronglyCleanElem_iff_isStronglyQuasiNilCleanElem [IsUQRing R] {a : R} :
    Ring.IsStronglyCleanElem a ↔ IsStronglyQuasiNilCleanElem a := by
  constructor
  · intro ha
    rcases Ring.isStronglyCleanElem_iff_commute_self.mp ha with ⟨e, he, hu, hcomm⟩
    have h2e : (2 : R) * e ∈ Ring.jacobson R :=
      Ideal.mul_mem_right e (Ring.jacobson R) IsUQRing.two_mem_jacobson
    have hu' : IsUnit ((a - e) + (2 : R) * e) := isUnit_add_of_mem_jacobson hu h2e
    have hq' : Ring.IsQuasinilpotent (a - (1 - e)) := by
      have h := IsUQRing.isQuasinilpotent_sub_one hu'
      have heq : ((a - e) + (2 : R) * e) - 1 = a - (1 - e) := by
        rw [← one_add_one_eq_two, add_mul, one_mul]
        abel
      rwa [heq] at h
    exact isStronglyQuasiNilCleanElem_iff.mpr
      ⟨1 - e, he.one_sub, (Commute.one_left a).sub_left hcomm, hq'⟩
  · intro ha
    rcases isStronglyQuasiNilCleanElem_iff.mp ha with ⟨e, he, hcomm, hq⟩
    have h2e : (2 : R) * e ∈ Ring.jacobson R :=
      Ideal.mul_mem_right e (Ring.jacobson R) IsUQRing.two_mem_jacobson
    have hu1 : IsUnit ((1 - (a - e)) - (2 : R) * e) :=
      isUnit_sub_of_mem_jacobson (isQuasinilpotent_isUnit_one_sub hq) h2e
    have hu : IsUnit (a - (1 - e)) := by
      have h := hu1.neg
      have heq : -((1 - (a - e)) - (2 : R) * e) = a - (1 - e) := by
        rw [← one_add_one_eq_two, add_mul, one_mul]
        abel
      rwa [heq] at h
    exact Ring.isStronglyCleanElem_iff_commute_self.mpr
      ⟨1 - e, he.one_sub, hu, (Commute.one_left a).sub_left hcomm⟩

end CleanElements

/-! ### 2. Clean Equivalence for UQ Rings and Formal-Triangular Counterexample -/

section CleanCharacterizations

private theorem eq_one_of_isUnit_eq_idempotent_add_quasinilpotent {R : Type*} [Ring R]
    {u e q : R} (hu : IsUnit u) (he : IsIdempotentElem e) (hq : Ring.IsQuasinilpotent q)
    (heq : Commute e q) (hueq : u = e + q) : e = 1 := by
  rcases hu with ⟨v, rfl⟩
  have hvq : Commute (v : R) q := by
    rw [hueq]
    exact heq.add_left (Commute.refl q)
  have hvinv_q : Commute (↑v⁻¹ : R) q := hvq.units_inv_left
  have hu_sub : IsUnit (1 - ↑v⁻¹ * q) := isQuasinilpotent_isUnit_one_sub_mul_left hq hvinv_q
  have hve_eq : (↑v⁻¹ : R) * e = 1 - ↑v⁻¹ * q := by
    calc
      (↑v⁻¹ : R) * e = ↑v⁻¹ * (e + q) - ↑v⁻¹ * q := by noncomm_ring
      _ = ↑v⁻¹ * (v : R) - ↑v⁻¹ * q := by rw [← hueq]
      _ = 1 - ↑v⁻¹ * q := by rw [Units.inv_mul]
  have hve_unit : IsUnit ((↑v⁻¹ : R) * e) := hve_eq ▸ hu_sub
  have he_unit : IsUnit e := by
    have he_id : e = (v : R) * ((↑v⁻¹ : R) * e) := by rw [← mul_assoc, Units.mul_inv, one_mul]
    exact he_id ▸ v.isUnit.mul hve_unit
  exact (IsIdempotentElem.iff_eq_one_of_isUnit he_unit).mp he

/-- For any ring $R$, the following three conditions are equivalent:
(1) $R$ is a UQ ring;
(2) every strongly clean element of $R$ is strongly quasi nil-clean;
(3) every unit $u \in U(R)$ decomposes as $u = e + q$ for some central idempotent $e \in Z(R)$
and quasinilpotent element $q \in QN(R)$. -/
theorem isUQRing_clean_tfae {R : Type*} [Ring R] :
    List.TFAE
      [IsUQRing R,
       ∀ a : R, Ring.IsStronglyCleanElem a → IsStronglyQuasiNilCleanElem a,
       ∀ u : R, IsUnit u →
         ∃ e q : R, IsIdempotentElem e ∧ e ∈ Subring.center R ∧
           Ring.IsQuasinilpotent q ∧ u = e + q] := by
  tfae_have 1 → 2 := fun hUQ a ha ↦
    have : IsUQRing R := hUQ
    IsUQRing.isStronglyCleanElem_iff_isStronglyQuasiNilCleanElem.mp ha
  tfae_have 2 → 1 := fun h ↦ by
    refine ⟨fun {u} hu ↦ ?_⟩
    have hsq := h u (Ring.isStronglyCleanElem_of_isUnit hu)
    rcases isStronglyQuasiNilCleanElem_iff_exists_add.mp hsq with ⟨e, q, he, hq, heq, hueq⟩
    have he1 : e = 1 := eq_one_of_isUnit_eq_idempotent_add_quasinilpotent hu he hq heq hueq
    have hq_eq : u - 1 = q := by rw [hueq, he1]; abel
    rwa [hq_eq]
  tfae_have 1 → 3 := fun hUQ u hu ↦
    ⟨1, u - 1, IsIdempotentElem.one, one_mem (Subring.center R),
      hUQ.isQuasinilpotent_sub_one hu, by abel⟩
  tfae_have 3 → 1 := fun h ↦ by
    refine ⟨fun {u} hu ↦ ?_⟩
    rcases h u hu with ⟨e, q, he, hc, hq, hueq⟩
    have heq : Commute e q := (Subring.mem_center_iff.mp hc q).symm
    have he1 : e = 1 := eq_one_of_isUnit_eq_idempotent_add_quasinilpotent hu he hq heq hueq
    have hq_eq : u - 1 = q := by rw [hueq, he1]; abel
    rwa [hq_eq]
  tfae_finish

/-- A ring $R$ is UQ if and only if every strongly clean element of $R$ is strongly quasi
nil-clean. -/
theorem isUQRing_iff_forall_isStronglyCleanElem_imp_isStronglyQuasiNilCleanElem
    {R : Type*} [Ring R] :
    IsUQRing R ↔ ∀ a : R, Ring.IsStronglyCleanElem a → IsStronglyQuasiNilCleanElem a :=
  isUQRing_clean_tfae.out 1 2

/-- A ring $R$ is UQ if and only if every unit of $R$ is the sum of a central idempotent and a
quasinilpotent element. -/
theorem isUQRing_iff_forall_isUnit_exists_central_idempotent_add_quasinilpotent
    {R : Type*} [Ring R] :
    IsUQRing R ↔
      ∀ u : R, IsUnit u →
        ∃ e q : R, IsIdempotentElem e ∧ e ∈ Subring.center R ∧
          Ring.IsQuasinilpotent q ∧ u = e + q :=
  isUQRing_clean_tfae.out 1 3

/-! #### Counterexample to the literal clean-to-strongly-quasi-nil-clean implication -/

private abbrev RatFuncF2 : Type := FractionRing (ZMod 2)[X]

private noncomputable def localSubringF2 : Subring RatFuncF2 where
  carrier := {z : RatFuncF2 |
    ∃ f g : (ZMod 2)[X], g.coeff 0 = 1 ∧
      z * algebraMap (ZMod 2)[X] RatFuncF2 g = algebraMap (ZMod 2)[X] RatFuncF2 f}
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  one_mem' := ⟨1, 1, by simp, by simp⟩
  add_mem' := by
    rintro z₁ z₂ ⟨f₁, g₁, hg₁, hz₁⟩ ⟨f₂, g₂, hg₂, hz₂⟩
    refine ⟨f₁ * g₂ + f₂ * g₁, g₁ * g₂,
      by rw [Polynomial.mul_coeff_zero, hg₁, hg₂, mul_one], ?_⟩
    calc
      (z₁ + z₂) * algebraMap (ZMod 2)[X] RatFuncF2 (g₁ * g₂)
          = (z₁ * algebraMap (ZMod 2)[X] RatFuncF2 g₁) * algebraMap (ZMod 2)[X] RatFuncF2 g₂ +
              (z₂ * algebraMap (ZMod 2)[X] RatFuncF2 g₂) *
                algebraMap (ZMod 2)[X] RatFuncF2 g₁ := by
            rw [map_mul]; ring
      _ = algebraMap (ZMod 2)[X] RatFuncF2 (f₁ * g₂ + f₂ * g₁) := by
            rw [hz₁, hz₂, map_add, map_mul, map_mul]
  neg_mem' := by
    rintro z ⟨f, g, hg, hz⟩
    exact ⟨-f, g, hg, by rw [neg_mul, hz, map_neg]⟩
  mul_mem' := by
    rintro z₁ z₂ ⟨f₁, g₁, hg₁, hz₁⟩ ⟨f₂, g₂, hg₂, hz₂⟩
    refine ⟨f₁ * f₂, g₁ * g₂, by rw [Polynomial.mul_coeff_zero, hg₁, hg₂, mul_one], ?_⟩
    calc
      (z₁ * z₂) * algebraMap (ZMod 2)[X] RatFuncF2 (g₁ * g₂)
          = (z₁ * algebraMap (ZMod 2)[X] RatFuncF2 g₁) *
              (z₂ * algebraMap (ZMod 2)[X] RatFuncF2 g₂) := by rw [map_mul]; ring
      _ = algebraMap (ZMod 2)[X] RatFuncF2 (f₁ * f₂) := by rw [hz₁, hz₂, map_mul]

private theorem algebraMap_ne_zero_of_coeff_zero_eq_one {g : (ZMod 2)[X]} (hg : g.coeff 0 = 1) :
    algebraMap (ZMod 2)[X] RatFuncF2 g ≠ 0 := by
  intro h0
  have hg0 : g = 0 := (map_eq_zero_iff _ (IsFractionRing.injective (ZMod 2)[X] RatFuncF2)).mp h0
  rw [hg0, Polynomial.coeff_zero] at hg
  exact zero_ne_one hg

private theorem isUnit_localSubringF2_of_coeff_zero_eq_one {s : localSubringF2}
    {f g : (ZMod 2)[X]} (hf : f.coeff 0 = 1)
    (hs : s.1 * algebraMap (ZMod 2)[X] RatFuncF2 g = algebraMap (ZMod 2)[X] RatFuncF2 f) :
    IsUnit s := by
  have hgf0 : algebraMap (ZMod 2)[X] RatFuncF2 f ≠ 0 := algebraMap_ne_zero_of_coeff_zero_eq_one hf
  have hs0 : s.1 ≠ 0 := fun h0 ↦ hgf0 (by rw [← hs, h0, zero_mul])
  have hinv_mem : s.1⁻¹ ∈ localSubringF2 := by
    refine ⟨g, f, hf, ?_⟩
    calc
      s.1⁻¹ * algebraMap (ZMod 2)[X] RatFuncF2 f
          = s.1⁻¹ * (s.1 * algebraMap (ZMod 2)[X] RatFuncF2 g) := by rw [hs]
      _ = (s.1⁻¹ * s.1) * algebraMap (ZMod 2)[X] RatFuncF2 g := (mul_assoc _ _ _).symm
      _ = algebraMap (ZMod 2)[X] RatFuncF2 g := by rw [inv_mul_cancel₀ hs0, one_mul]
  exact ⟨⟨s, ⟨s.1⁻¹, hinv_mem⟩, Subtype.ext (mul_inv_cancel₀ hs0),
    Subtype.ext (inv_mul_cancel₀ hs0)⟩, rfl⟩

private theorem mem_jacobson_localSubringF2_of_coeff_zero_eq_zero {r : localSubringF2}
    {f g : (ZMod 2)[X]} (hf : f.coeff 0 = 0) (hg : g.coeff 0 = 1)
    (hr : r.1 * algebraMap (ZMod 2)[X] RatFuncF2 g = algebraMap (ZMod 2)[X] RatFuncF2 f) :
    r ∈ Ring.jacobson localSubringF2 := by
  rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right]
  intro y
  rcases y.2 with ⟨f', g', hg', hy⟩
  refine isUnit_localSubringF2_of_coeff_zero_eq_one (f := g * g' + f * f') (g := g * g') ?_ ?_
  · rw [Polynomial.coeff_add, Polynomial.mul_coeff_zero, Polynomial.mul_coeff_zero,
      hg, hg', hf, zero_mul, add_zero, mul_one]
  · change (1 + r.1 * y.1) * algebraMap (ZMod 2)[X] RatFuncF2 (g * g') =
      algebraMap (ZMod 2)[X] RatFuncF2 (g * g' + f * f')
    calc
      (1 + r.1 * y.1) * algebraMap (ZMod 2)[X] RatFuncF2 (g * g')
          = algebraMap (ZMod 2)[X] RatFuncF2 (g * g') +
              (r.1 * algebraMap (ZMod 2)[X] RatFuncF2 g) *
                (y.1 * algebraMap (ZMod 2)[X] RatFuncF2 g') := by
            rw [map_mul]; ring
      _ = algebraMap (ZMod 2)[X] RatFuncF2 (g * g' + f * f') := by
            rw [hr, hy, map_add, map_mul, map_mul]

private theorem isUJRing_localSubringF2 : IsUJRing localSubringF2 where
  sub_one_mem_jacobson u hu := by
    rcases hu with ⟨v, rfl⟩
    rcases v.1.2 with ⟨f₁, g₁, hg₁, hv₁⟩
    rcases (↑v⁻¹ : localSubringF2).2 with ⟨f₂, g₂, hg₂, hv₂⟩
    have hmul_val : v.1.1 * (↑v⁻¹ : localSubringF2).1 = 1 := congr_arg Subtype.val v.mul_inv
    have hfg : f₁ * f₂ = g₁ * g₂ := by
      apply IsFractionRing.injective (ZMod 2)[X] RatFuncF2
      calc
        algebraMap (ZMod 2)[X] RatFuncF2 (f₁ * f₂)
            = (v.1.1 * algebraMap (ZMod 2)[X] RatFuncF2 g₁) *
                ((↑v⁻¹ : localSubringF2).1 * algebraMap (ZMod 2)[X] RatFuncF2 g₂) := by
              rw [map_mul, hv₁, hv₂]
        _ = (v.1.1 * (↑v⁻¹ : localSubringF2).1) *
              algebraMap (ZMod 2)[X] RatFuncF2 (g₁ * g₂) := by rw [map_mul]; ring
        _ = algebraMap (ZMod 2)[X] RatFuncF2 (g₁ * g₂) := by rw [hmul_val, one_mul]
    have hf₁0 : f₁.coeff 0 = 1 := by
      have hc := congr_arg (fun p : (ZMod 2)[X] ↦ p.coeff 0) hfg
      rw [Polynomial.mul_coeff_zero, Polynomial.mul_coeff_zero, hg₁, hg₂, mul_one] at hc
      have hz2 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
      rcases hz2 (f₁.coeff 0) with hc0 | hc1
      · rw [hc0, zero_mul] at hc
        exact absurd hc zero_ne_one
      · exact hc1
    refine mem_jacobson_localSubringF2_of_coeff_zero_eq_zero (f := f₁ - g₁) (g := g₁) ?_ hg₁ ?_
    · rw [Polynomial.coeff_sub, hf₁0, hg₁, sub_self]
    · change (v.1.1 - 1) * algebraMap (ZMod 2)[X] RatFuncF2 g₁ =
        algebraMap (ZMod 2)[X] RatFuncF2 (f₁ - g₁)
      rw [sub_mul, one_mul, hv₁, map_sub]

private noncomputable def shiftEquivF2 : RatFuncF2 ≃+* RatFuncF2 :=
  IsFractionRing.ringEquivOfRingEquiv (Polynomial.algEquivAevalXAddC (1 : ZMod 2)).toRingEquiv

@[ext]
private structure ShiftBimodule where
  val : RatFuncF2

private noncomputable instance instZeroShiftBimodule : Zero ShiftBimodule := ⟨⟨0⟩⟩
private noncomputable instance instAddShiftBimodule : Add ShiftBimodule :=
  ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
private noncomputable instance instNegShiftBimodule : Neg ShiftBimodule := ⟨fun x ↦ ⟨-x.val⟩⟩
private noncomputable instance instSubShiftBimodule : Sub ShiftBimodule :=
  ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

private noncomputable instance instAddCommGroupShiftBimodule : AddCommGroup ShiftBimodule where
  add_assoc _ _ _ := ShiftBimodule.ext (add_assoc _ _ _)
  zero_add _ := ShiftBimodule.ext (zero_add _)
  add_zero _ := ShiftBimodule.ext (add_zero _)
  nsmul n x := ⟨n • x.val⟩
  nsmul_zero _ := ShiftBimodule.ext (zero_smul ℕ _)
  nsmul_succ n _ := ShiftBimodule.ext (succ_nsmul _ n)
  zsmul n x := ⟨n • x.val⟩
  zsmul_zero' _ := ShiftBimodule.ext (zero_zsmul _)
  zsmul_succ' n _ := ShiftBimodule.ext (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n _ := ShiftBimodule.ext (SubNegMonoid.zsmul_neg' n _)
  neg_add_cancel _ := ShiftBimodule.ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := ShiftBimodule.ext (sub_eq_add_neg _ _)
  add_comm _ _ := ShiftBimodule.ext (add_comm _ _)

private noncomputable instance instModuleLeftShiftBimodule :
    Module localSubringF2 ShiftBimodule where
  smul r m := ⟨shiftEquivF2 r.1 * m.val⟩
  one_smul m := ShiftBimodule.ext (by change shiftEquivF2 1 * m.val = m.val; simp)
  mul_smul r s m := ShiftBimodule.ext (by
    change shiftEquivF2 (r.1 * s.1) * m.val = shiftEquivF2 r.1 * (shiftEquivF2 s.1 * m.val)
    rw [map_mul, mul_assoc])
  smul_zero r := ShiftBimodule.ext (mul_zero _)
  smul_add r m₁ m₂ := ShiftBimodule.ext (mul_add _ _ _)
  add_smul r s m := ShiftBimodule.ext (by
    change shiftEquivF2 (r.1 + s.1) * m.val = shiftEquivF2 r.1 * m.val + shiftEquivF2 s.1 * m.val
    rw [map_add, add_mul])
  zero_smul m := ShiftBimodule.ext (by change shiftEquivF2 0 * m.val = 0; simp)

private noncomputable instance instModuleRightShiftBimodule :
    Module localSubringF2ᵐᵒᵖ ShiftBimodule where
  smul r m := ⟨m.val * r.unop.1⟩
  one_smul m := ShiftBimodule.ext (mul_one m.val)
  mul_smul r s m := ShiftBimodule.ext (by
    change m.val * (s.unop.1 * r.unop.1) = (m.val * s.unop.1) * r.unop.1
    exact (mul_assoc _ _ _).symm)
  smul_zero _ := ShiftBimodule.ext (zero_mul _)
  smul_add _ m₁ m₂ := ShiftBimodule.ext (add_mul m₁.val m₂.val _)
  add_smul r s m := ShiftBimodule.ext (mul_add m.val r.unop.1 s.unop.1)
  zero_smul m := ShiftBimodule.ext (mul_zero m.val)

private noncomputable instance instSMulCommClassShiftBimodule :
    SMulCommClass localSubringF2 localSubringF2ᵐᵒᵖ ShiftBimodule where
  smul_comm r s m := ShiftBimodule.ext (mul_assoc (shiftEquivF2 r.1) m.val s.unop.1).symm

private theorem isStronglyQuasiNilCleanElem_ringEquiv_iff {A B : Type*} [Ring A] [Ring B]
    (e : A ≃+* B) {a : A} :
    IsStronglyQuasiNilCleanElem (e a) ↔ IsStronglyQuasiNilCleanElem a := by
  simp only [isStronglyQuasiNilCleanElem_iff]
  constructor
  · rintro ⟨f, hf, hcomm, hq⟩
    refine ⟨e.symm f, hf.map e.symm, ?_, ?_⟩
    · simpa using hcomm.map e.symm
    · have hq' : Ring.IsQuasinilpotent (e.symm (e a - f)) :=
        e.symm.isQuasinilpotent_iff.mpr hq
      simpa [map_sub] using hq'
  · rintro ⟨f, hf, hcomm, hq⟩
    refine ⟨e f, hf.map e, hcomm.map e, ?_⟩
    have hq' : Ring.IsQuasinilpotent (e (a - f)) :=
      e.isQuasinilpotent_iff.mpr hq
    simpa [map_sub] using hq'

/-- Genuine counterexample to the literal clean-to-strongly-quasi-nil-clean implication: in every
universe $u$, there exists a UQ ring $R$ and a clean element $a \in R$ that is not strongly quasi
nil-clean (and hence not strongly clean). -/
theorem exists_isUQRing_and_isCleanElem_not_isStronglyQuasiNilCleanElem :
    ∃ (R : Type u) (_ : Ring R) (_ : IsUQRing R) (a : R),
      Ring.IsCleanElem a ∧ ¬ IsStronglyQuasiNilCleanElem a := by
  have hUQR₀ : IsUQRing localSubringF2 := isUJRing_localSubringF2.toIsUQRing
  let T : Type := FormalTriangular localSubringF2 localSubringF2 ShiftBimodule
  have hUQT : IsUQRing T := isUQRing_formalTriangular_iff.mpr ⟨hUQR₀, hUQR₀⟩
  let x₀ : localSubringF2 :=
    ⟨algebraMap (ZMod 2)[X] RatFuncF2 Polynomial.X, Polynomial.X, 1,
      by simp, by rw [map_one, mul_one]⟩
  have hx₀J : x₀ ∈ Ring.jacobson localSubringF2 :=
    mem_jacobson_localSubringF2_of_coeff_zero_eq_zero Polynomial.coeff_X_zero
      (show (1 : (ZMod 2)[X]).coeff 0 = 1 by simp) (by rw [map_one, mul_one])
  have hu_one_add : IsUnit (1 + x₀) := isUnit_add_of_mem_jacobson isUnit_one hx₀J
  have hu_sub_one : IsUnit (x₀ - 1) := by
    have h1 : IsUnit (1 - x₀) := isUnit_sub_of_mem_jacobson isUnit_one hx₀J
    simpa [neg_sub] using h1.neg
  let A : T := ⟨1 + x₀, ⟨1⟩, x₀⟩
  let E : T := FormalTriangular.idemRight localSubringF2 localSubringF2 ShiftBimodule
  have hE_idem : IsIdempotentElem E := FormalTriangular.isIdempotentElem_idemRight
  have hAE_fst : (A - E).fst = 1 + x₀ := by
    rw [FormalTriangular.sub_fst, FormalTriangular.idemRight_fst, sub_zero]
  have hAE_snd : (A - E).snd = x₀ - 1 := by
    rw [FormalTriangular.sub_snd, FormalTriangular.idemRight_snd]
  have hAE_unit : IsUnit (A - E) := by
    rw [isUnit_formalTriangular_iff, hAE_fst, hAE_snd]
    exact ⟨hu_one_add, hu_sub_one⟩
  have hA_clean : Ring.IsCleanElem A :=
    Ring.isCleanElem_iff.mpr ⟨E, A - E, hE_idem, hAE_unit, by abel⟩
  have hA_not_sqnc : ¬ IsStronglyQuasiNilCleanElem A := by
    intro hAsq
    rcases isStronglyQuasiNilCleanElem_iff.mp hAsq with ⟨F, hF_idem, hFA_comm, hAF_qn⟩
    have hidem01 : ∀ e : localSubringF2, IsIdempotentElem e → e = 0 ∨ e = 1 := fun e he ↦ by
      have hmul : e.1 * (e.1 - 1) = 0 := by
        rw [mul_sub, mul_one, ← Subring.coe_mul, he.eq, sub_self]
      rcases mul_eq_zero.mp hmul with h0 | h1
      · exact Or.inl (Subtype.ext h0)
      · exact Or.inr (Subtype.ext (sub_eq_zero.mp h1))
    have hFfst_idem : IsIdempotentElem F.fst := congr_arg FormalTriangular.fst hF_idem.eq
    have hFsnd_idem : IsIdempotentElem F.snd := congr_arg FormalTriangular.snd hF_idem.eq
    rcases (@isQuasinilpotent_formalTriangular_iff _ _ _ _ _ _ _ _ _ hUQR₀ hUQR₀ (A - F)).mp
        hAF_qn with ⟨hq_fst, hq_snd⟩
    have hFfst : F.fst = 1 := by
      rcases hidem01 F.fst hFfst_idem with h0 | h1
      · exfalso
        have hq' : Ring.IsQuasinilpotent (1 + x₀) := by
          rwa [FormalTriangular.sub_fst, h0, sub_zero] at hq_fst
        exact not_isUnit_of_isQuasinilpotent hq' hu_one_add
      · exact h1
    have hFsnd : F.snd = 0 := by
      rcases hidem01 F.snd hFsnd_idem with h0 | h1
      · exact h0
      · exfalso
        have hq' : Ring.IsQuasinilpotent (x₀ - 1) := by
          rwa [FormalTriangular.sub_snd, h1] at hq_snd
        exact not_isUnit_of_isQuasinilpotent hq' hu_sub_one
    have hshift : shiftEquivF2 (1 + x₀).1 = algebraMap (ZMod 2)[X] RatFuncF2 Polynomial.X := by
      change shiftEquivF2 (1 + algebraMap (ZMod 2)[X] RatFuncF2 Polynomial.X) =
        algebraMap (ZMod 2)[X] RatFuncF2 Polynomial.X
      rw [map_add, map_one, shiftEquivF2, IsFractionRing.ringEquivOfRingEquiv_algebraMap]
      have hφX : (Polynomial.algEquivAevalXAddC (1 : ZMod 2)).toRingEquiv Polynomial.X =
          Polynomial.X + 1 := by simp
      rw [hφX, map_add, map_one]
      have htwo0 : (1 : RatFuncF2) + 1 = 0 := by
        rw [← map_one (algebraMap (ZMod 2)[X] RatFuncF2), ← map_add]
        have h2 : (1 : (ZMod 2)[X]) + 1 = 0 := by
          rw [← C_1, ← map_add]
          have hc2 : (1 : ZMod 2) + 1 = 0 := by decide
          rw [hc2, map_zero]
        rw [h2, map_zero]
      calc
        (1 : RatFuncF2) + (algebraMap (ZMod 2)[X] RatFuncF2 Polynomial.X + 1)
            = algebraMap (ZMod 2)[X] RatFuncF2 Polynomial.X + (1 + 1) := by ring
        _ = algebraMap (ZMod 2)[X] RatFuncF2 Polynomial.X := by rw [htwo0, add_zero]
    have hoff := congr_arg (fun M : T ↦ M.offDiag.val) hFA_comm.eq
    change shiftEquivF2 F.fst.1 * (1 : RatFuncF2) + F.offDiag.val * x₀.1 =
      shiftEquivF2 (1 + x₀).1 * F.offDiag.val + (1 : RatFuncF2) * F.snd.1 at hoff
    rw [hFfst, hFsnd, hshift] at hoff
    change shiftEquivF2 1 * 1 +
        F.offDiag.val * algebraMap (ZMod 2)[X] RatFuncF2 Polynomial.X =
      algebraMap (ZMod 2)[X] RatFuncF2 Polynomial.X * F.offDiag.val + 1 * 0 at hoff
    rw [map_one, mul_one, mul_zero, add_zero,
      mul_comm (algebraMap (ZMod 2)[X] RatFuncF2 Polynomial.X) F.offDiag.val] at hoff
    have h10 : (1 : RatFuncF2) = 0 := by
      calc
        (1 : RatFuncF2) =
            (1 + F.offDiag.val * algebraMap (ZMod 2)[X] RatFuncF2 Polynomial.X) -
              F.offDiag.val * algebraMap (ZMod 2)[X] RatFuncF2 Polynomial.X := by ring
        _ = 0 := by rw [hoff, sub_self]
    exact one_ne_zero h10
  let eqv : ULift.{u} T ≃+* T := ULift.ringEquiv
  have hUQ_lift : IsUQRing (ULift.{u} T) := (isUQRing_ringEquiv_iff eqv).mpr hUQT
  refine ⟨ULift.{u} T, inferInstance, hUQ_lift, eqv.symm A,
    hA_clean.map eqv.symm.toRingHom, ?_⟩
  intro hsqnc
  exact hA_not_sqnc ((isStronglyQuasiNilCleanElem_ringEquiv_iff eqv.symm).mp hsqnc)

/-- Negation form of the counterexample: it is not true that in every UQ ring every clean element
is strongly quasi nil-clean. -/
theorem not_forall_isUQRing_isCleanElem_imp_isStronglyQuasiNilCleanElem :
    ¬ (∀ (R : Type u) [Ring R] [IsUQRing R] (a : R),
      Ring.IsCleanElem a → IsStronglyQuasiNilCleanElem a) := by
  intro hall
  rcases exists_isUQRing_and_isCleanElem_not_isStronglyQuasiNilCleanElem.{u} with
    ⟨R, hR, hUQ, a, hclean, hnot⟩
  exact hnot (@hall R hR hUQ a hclean)

end CleanCharacterizations

/-! ### 3. Strongly Quasi Nil-Clean and gs-Drazin Rings -/

section StronglyQuasiNilCleanRings

variable {R : Type*} [Ring R]

/-- Every strongly quasi nil-clean ring is a UQ ring. -/
instance (priority := 100) IsStronglyQuasiNilCleanRing.toIsUQRing
    [IsStronglyQuasiNilCleanRing R] : IsUQRing R :=
  isUQRing_iff_forall_isStronglyCleanElem_imp_isStronglyQuasiNilCleanElem.mpr
    fun a _ ↦ IsStronglyQuasiNilCleanRing.isStronglyQuasiNilCleanElem a

/-- Every strongly quasi nil-clean ring is a strongly clean ring. -/
instance (priority := 100) IsStronglyQuasiNilCleanRing.toIsStronglyCleanRing
    [IsStronglyQuasiNilCleanRing R] : Ring.IsStronglyCleanRing R where
  isStronglyCleanElem a :=
    IsUQRing.isStronglyCleanElem_iff_isStronglyQuasiNilCleanElem.mpr
      (IsStronglyQuasiNilCleanRing.isStronglyQuasiNilCleanElem a)

/-- A ring $R$ is strongly quasi nil-clean if and only if $R$ is gs-Drazin invertible. -/
theorem isStronglyQuasiNilCleanRing_iff_isGSDrazinRing :
    IsStronglyQuasiNilCleanRing R ↔ IsGSDrazinRing R := by
  simp only [isStronglyQuasiNilCleanRing_iff, isGSDrazinRing_iff,
    isStronglyQuasiNilCleanElem_iff_isGSDrazinInvertible]

/-- Every gs-Drazin ring is strongly quasi nil-clean. -/
theorem IsGSDrazinRing.toIsStronglyQuasiNilCleanRing [h : IsGSDrazinRing R] :
    IsStronglyQuasiNilCleanRing R :=
  isStronglyQuasiNilCleanRing_iff_isGSDrazinRing.mpr h

/-- Every gs-Drazin ring is a UQ ring. -/
theorem IsGSDrazinRing.toIsUQRing [IsGSDrazinRing R] : IsUQRing R :=
  have : IsStronglyQuasiNilCleanRing R := IsGSDrazinRing.toIsStronglyQuasiNilCleanRing
  inferInstance

/-- A ring $R$ is strongly quasi nil-clean if and only if $R$ is both a UQ ring and a strongly
clean ring. -/
theorem isStronglyQuasiNilCleanRing_iff_isUQRing_and_isStronglyCleanRing :
    IsStronglyQuasiNilCleanRing R ↔ IsUQRing R ∧ Ring.IsStronglyCleanRing R := by
  constructor
  · intro h
    exact ⟨@IsStronglyQuasiNilCleanRing.toIsUQRing R _ h,
      @IsStronglyQuasiNilCleanRing.toIsStronglyCleanRing R _ h⟩
  · rintro ⟨hUQ, hSC⟩
    have : IsUQRing R := hUQ
    exact ⟨fun a ↦
      IsUQRing.isStronglyCleanElem_iff_isStronglyQuasiNilCleanElem.mp (hSC.isStronglyCleanElem a)⟩

/-- A ring $R$ is a gs-Drazin ring if and only if $R$ is both a UQ ring and a strongly clean
ring. -/
theorem isGSDrazinRing_iff_isUQRing_and_isStronglyCleanRing :
    IsGSDrazinRing R ↔ IsUQRing R ∧ Ring.IsStronglyCleanRing R :=
  isStronglyQuasiNilCleanRing_iff_isGSDrazinRing.symm.trans
    isStronglyQuasiNilCleanRing_iff_isUQRing_and_isStronglyCleanRing

/-- For every $k \in \mathbb{N}$, $\mathbb{Z}_{2^k}$ is a strongly quasi nil-clean ring. -/
instance instIsStronglyQuasiNilCleanRingZModTwoPow (k : ℕ) :
    IsStronglyQuasiNilCleanRing (ZMod (2 ^ k)) :=
  isStronglyQuasiNilCleanRing_iff_isUQRing_and_isStronglyCleanRing.mpr
    ⟨instIsUQRingZModTwoPow k, ZMod.isStronglyCleanRing (2 ^ k)⟩

/-- Every Boolean ring is strongly quasi nil-clean. -/
instance instIsStronglyQuasiNilCleanRingBooleanRing {B : Type*} [BooleanRing B] :
    IsStronglyQuasiNilCleanRing B :=
  isStronglyQuasiNilCleanRing_iff_isUQRing_and_isStronglyCleanRing.mpr
    ⟨IsUJRing.toIsUQRing, BooleanRing.isStronglyCleanRing⟩

/-- For every $k \in \mathbb{N}$, $\mathbb{Z}_{2^k}$ is a gs-Drazin ring. -/
instance instIsGSDrazinRingZModTwoPow (k : ℕ) : IsGSDrazinRing (ZMod (2 ^ k)) :=
  isGSDrazinRing_iff_isUQRing_and_isStronglyCleanRing.mpr
    ⟨instIsUQRingZModTwoPow k, ZMod.isStronglyCleanRing (2 ^ k)⟩

/-- Every Boolean ring is a gs-Drazin ring. -/
instance instIsGSDrazinRingBooleanRing {B : Type*} [BooleanRing B] : IsGSDrazinRing B :=
  isGSDrazinRing_iff_isUQRing_and_isStronglyCleanRing.mpr
    ⟨IsUJRing.toIsUQRing, BooleanRing.isStronglyCleanRing⟩

end StronglyQuasiNilCleanRings

/-! ### 4. Corner Rings in $R / J(R)$ and Potent UQ Rings -/

section PotentCornersAndCharacterizations

/-- In a potent UQ ring $R$, for any nonzero idempotent $\bar{e} \in R / J(R)$, no two units of
the corner ring $\bar{e} (R / J(R)) \bar{e}$ sum to the corner identity $\bar{e}$. -/
theorem IsPotentRing.corner_quotient_jacobson_add_ne_one_of_isUnit {R : Type*} [Ring R]
    [IsPotentRing R] [IsUQRing R] {ebar : R ⧸ Ring.jacobson R} (he : IsIdempotentElem ebar)
    (he0 : ebar ≠ 0) {u₁ u₂ : he.Corner} (hu₁ : IsUnit u₁) (hu₂ : IsUnit u₂) :
    u₁ + u₂ ≠ 1 := by
  intro hsum
  rcases IsPotentRing.exists_isIdempotentElem_mk_eq ebar he with ⟨f, hf, rfl⟩
  let equiv := hf.cornerQuotientJacobsonEquiv
  have : Nontrivial hf.Corner := by
    refine ⟨⟨0, 1, fun h01 ↦ he0 ?_⟩⟩
    have hf0 : f = 0 := by
      simpa [IsIdempotentElem.Corner.val_zero, IsIdempotentElem.Corner.val_one] using
        (congr_arg Subtype.val h01).symm
    rw [hf0, map_zero]
  have : IsUQRing hf.Corner := IsIdempotentElem.isUQRing_corner hf
  have hsum' : equiv.symm u₁ + equiv.symm u₂ = 1 := by
    rw [← map_add, hsum, map_one]
  exact IsUQRing.quotient_jacobson_add_ne_one_of_isUnit
    (hu₁.map equiv.symm) (hu₂.map equiv.symm) hsum'

/-- Ambient-quotient form: in a potent UQ ring $R$, for any nonzero idempotent
$\bar{e} \in R / J(R)$ and units $\bar{u}_1, \bar{u}_2 \in U(\bar{e} (R / J(R)) \bar{e})$,
$\bar{u}_1 + \bar{u}_2 \neq \bar{e}$ in $R / J(R)$. -/
theorem IsPotentRing.val_corner_quotient_jacobson_add_ne_of_isUnit {R : Type*} [Ring R]
    [IsPotentRing R] [IsUQRing R] {ebar : R ⧸ Ring.jacobson R} (he : IsIdempotentElem ebar)
    (he0 : ebar ≠ 0) {u₁ u₂ : he.Corner} (hu₁ : IsUnit u₁) (hu₂ : IsUnit u₂) :
    u₁.1 + u₂.1 ≠ ebar := fun hval ↦
  IsPotentRing.corner_quotient_jacobson_add_ne_one_of_isUnit he he0 hu₁ hu₂ (Subtype.ext hval)

/-- In a potent UQ ring $R$, no idempotent corner $\bar{e} (R / J(R)) \bar{e}$ is isomorphic as a
ring to $M_2(S)$ for any nontrivial ring $S$. -/
theorem IsPotentRing.not_nonempty_corner_quotient_jacobson_ringEquiv_matrix_two
    {R : Type*} [Ring R] [IsPotentRing R] [IsUQRing R] (ebar : R ⧸ Ring.jacobson R)
    (he : IsIdempotentElem ebar) (S : Type*) [Ring S] [Nontrivial S] :
    ¬ Nonempty (he.Corner ≃+* Matrix (Fin 2) (Fin 2) S) := by
  rintro ⟨equiv⟩
  have he0 : ebar ≠ 0 := by
    intro h0
    have h0z : ∀ z : he.Corner, z.1 = 0 := fun z ↦ by
      calc
        z.1 = ebar * z.1 := (he.mul_corner_val z).symm
        _ = 0 * z.1 := congr_arg (· * z.1) h0
        _ = 0 := zero_mul _
    have h01_mat : (0 : Matrix (Fin 2) (Fin 2) S) = 1 := by
      have hcorner : equiv.symm 0 = equiv.symm 1 :=
        Subtype.ext ((h0z (equiv.symm 0)).trans (h0z (equiv.symm 1)).symm)
      simpa using congr_arg equiv hcorner
    exact zero_ne_one (congr_fun (congr_fun h01_mat 0) 0)
  let M₁ : Matrix (Fin 2) (Fin 2) S :=
    Matrix.of fun i j ↦ if i = 0 then 1 else if j = 0 then 1 else 0
  let N₁ : Matrix (Fin 2) (Fin 2) S :=
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then 1 else -1)
  have hM₁ : IsUnit M₁ := by
    refine ⟨⟨M₁, N₁, ?_, ?_⟩, rfl⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [M₁, N₁, Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [M₁, N₁, Matrix.mul_apply, Fin.sum_univ_two]
  let M₂ : Matrix (Fin 2) (Fin 2) S :=
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 0 else -1) else (if j = 0 then -1 else 1)
  let N₂ : Matrix (Fin 2) (Fin 2) S :=
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then -1 else -1) else (if j = 0 then -1 else 0)
  have hM₂ : IsUnit M₂ := by
    refine ⟨⟨M₂, N₂, ?_, ?_⟩, rfl⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [M₂, N₂, Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [M₂, N₂, Matrix.mul_apply, Fin.sum_univ_two]
  have hM_sum : M₁ + M₂ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M₁, M₂]
  have hcorner_sum : equiv.symm M₁ + equiv.symm M₂ = 1 := by
    rw [← map_add, hM_sum, map_one]
  exact IsPotentRing.corner_quotient_jacobson_add_ne_one_of_isUnit he he0
    (hM₁.map equiv.symm) (hM₂.map equiv.symm) hcorner_sum

/-- Boundary sharpness at $\bar{e} = 0$: over the potent UQ ring $\mathbb{Z}_2$, the zero
idempotent $\bar{e} = 0 \in \mathbb{Z}_2 / J(\mathbb{Z}_2)$ has units $\bar{u}_1, \bar{u}_2$ in
its corner ring satisfying $\bar{u}_1 + \bar{u}_2 = 1$
(i.e., $\bar{u}_1 + \bar{u}_2 = \bar{e}$). -/
theorem exists_isPotentRing_isUQRing_zero_corner_units_add_eq_one :
    IsPotentRing (ZMod 2) ∧ IsUQRing (ZMod 2) ∧
      ∃ (ebar : ZMod 2 ⧸ Ring.jacobson (ZMod 2)) (he : IsIdempotentElem ebar)
        (u₁ u₂ : he.Corner), IsUnit u₁ ∧ IsUnit u₂ ∧ u₁ + u₂ = 1 := by
  refine ⟨inferInstance, instIsUQRingZModTwoPow 1, 0, IsIdempotentElem.zero, 1, 1,
    isUnit_one, isUnit_one, Subtype.ext ?_⟩
  simp [IsIdempotentElem.Corner.val_add, IsIdempotentElem.Corner.val_one]

/-- Boundary sharpness at $S = \mathbb{Z}_1$: over the potent UQ ring $\mathbb{Z}_2$, the zero
corner ring $\bar{0} (\mathbb{Z}_2 / J(\mathbb{Z}_2)) \bar{0}$ is isomorphic to
$M_2(\mathbb{Z}_1)$. -/
theorem exists_isPotentRing_isUQRing_zero_corner_ringEquiv_matrix_two_zmod_one :
    IsPotentRing (ZMod 2) ∧ IsUQRing (ZMod 2) ∧
      ∃ (ebar : ZMod 2 ⧸ Ring.jacobson (ZMod 2)) (he : IsIdempotentElem ebar),
        Nonempty (he.Corner ≃+* Matrix (Fin 2) (Fin 2) (ZMod 1)) := by
  let he : IsIdempotentElem (0 : ZMod 2 ⧸ Ring.jacobson (ZMod 2)) := IsIdempotentElem.zero
  have : Subsingleton he.Corner :=
    ⟨fun x y ↦ Subtype.ext <| by
      rw [← he.mul_corner_val x, ← he.mul_corner_val y, zero_mul, zero_mul]⟩
  refine ⟨inferInstance, instIsUQRingZModTwoPow 1, 0, he, ⟨{
    toFun := fun _ ↦ 0
    invFun := fun _ ↦ 0
    left_inv := fun x ↦ Subsingleton.elim _ x
    right_inv := fun M ↦ Subsingleton.elim _ M
    map_mul' := fun _ _ ↦ Subsingleton.elim _ _
    map_add' := fun _ _ ↦ Subsingleton.elim _ _ }⟩⟩

/-- For a potent ring $R$, the following six conditions are equivalent:
(1) $R$ is a UQ ring;
(2) $R / J(R)$ is a UQ ring;
(3) every element of $R / J(R)$ is idempotent (so $R / J(R)$ is a Boolean ring);
(4) $R$ is a UJ ring;
(5) $R / J(R)$ is a UJ ring;
(6) $R / J(R)$ is a UU ring. -/
theorem isPotentRing_uq_tfae {R : Type u} [Ring R] [IsPotentRing R] :
    List.TFAE
      [IsUQRing R,
       IsUQRing (R ⧸ Ring.jacobson R),
       ∀ x : R ⧸ Ring.jacobson R, IsIdempotentElem x,
       IsUJRing R,
       IsUJRing (R ⧸ Ring.jacobson R),
       Ring.IsUURing (R ⧸ Ring.jacobson R)] := by
  tfae_have 2 ↔ 3 := isSemipotentRing_uq_tfae (R := R).out 1 2
  tfae_have 3 ↔ 4 := isSemipotentRing_uq_tfae (R := R).out 2 3
  tfae_have 4 ↔ 6 := isSemipotentRing_uq_tfae (R := R).out 3 4
  tfae_have 4 ↔ 5 := isUJRing_iff_quotient_jacobson
  tfae_have 4 → 1 := fun hUJ ↦
    have : IsUJRing R := hUJ
    IsUJRing.toIsUQRing
  tfae_have 1 → 3 := fun hUQ ↦ by
    have : IsUQRing R := hUQ
    let B := R ⧸ Ring.jacobson R
    have : IsSemipotentRing B := isSemipotentRing_quotient_jacobson
    have hJB : Ring.jacobson B = ⊥ := Ring.jacobson_quotient_jacobson R
    have hsq0 : ∀ z : B, z ^ 2 = 0 → z = 0 := fun z hz2 ↦ by
      by_contra hz0
      rcases IsSemipotentRing.exists_corner_equiv_matrix_two_of_sq_eq_zero hJB hz0 hz2 with
        ⟨ebar, he, _, S, _, _, hex⟩
      exact IsPotentRing.not_nonempty_corner_quotient_jacobson_ringEquiv_matrix_two ebar he S hex
    have hidem_central : ∀ e : B, IsIdempotentElem e → ∀ z : B, e * z = z * e := fun e he z ↦ by
      have h1 : (e * z * (1 - e)) ^ 2 = 0 := by
        calc
          (e * z * (1 - e)) ^ 2 = e * z * ((1 - e) * e) * z * (1 - e) := by noncomm_ring
          _ = 0 := by rw [he.one_sub_mul_self, mul_zero, zero_mul, zero_mul]
      have h2 : ((1 - e) * z * e) ^ 2 = 0 := by
        calc
          ((1 - e) * z * e) ^ 2 = (1 - e) * z * (e * (1 - e)) * z * e := by noncomm_ring
          _ = 0 := by rw [he.mul_one_sub_self, mul_zero, zero_mul, zero_mul]
      calc
        e * z = e * z * (1 - e) + e * z * e := by noncomm_ring
        _ = (1 - e) * z * e + e * z * e := by rw [hsq0 _ h1, hsq0 _ h2]
        _ = z * e := by noncomm_ring
    intro x
    rw [IsIdempotentElem]
    by_contra hne
    have ha_ne0 : x - x * x ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    have ha_notJ : x - x * x ∉ Ring.jacobson B := fun haJ ↦
      ha_ne0 ((Submodule.mem_bot B).mp (hJB ▸ haJ))
    rcases isSemipotentRing_iff_exists_mul_right.mp inferInstance (x - x * x) ha_notJ with
      ⟨y, he0, he⟩
    let ebar : B := (x - x * x) * y
    change IsIdempotentElem ebar at he
    change ebar ≠ 0 at he0
    have he_cent : ∀ z : B, ebar * z = z * ebar := hidem_central ebar he
    have her : ∀ z : B, ebar * z * ebar = ebar * z := fun z ↦ by
      rw [mul_assoc, ← he_cent z, ← mul_assoc, he.eq]
    have hunit_compress : ∀ a b : B, a * b = ebar → IsUnit (he.compress a) := fun a b hab_eq ↦ by
      let u := he.compress a
      let v := he.compress b
      have huv_val : u.1 * v.1 = ebar := by
        rw [IsIdempotentElem.val_compress, IsIdempotentElem.val_compress, her a, her b]
        calc
          (ebar * a) * (ebar * b) = (a * ebar) * ebar * b := by rw [← he_cent a]; noncomm_ring
          _ = (a * ebar) * b := by rw [mul_assoc a ebar ebar, he.eq]
          _ = ebar * (a * b) := by rw [← he_cent a, mul_assoc]
          _ = ebar := by rw [hab_eq, he.eq]
      let f : B := v.1 * u.1
      have hf : IsIdempotentElem f := by
        dsimp [f]
        rw [IsIdempotentElem, mul_assoc v.1 u.1, ← mul_assoc u.1 v.1 u.1, huv_val,
          he.mul_corner_val]
      have huf : u.1 * f = u.1 := by
        dsimp [f]
        rw [← mul_assoc u.1 v.1 u.1, huv_val, he.mul_corner_val]
      have hvu_val : v.1 * u.1 = ebar := by
        calc
          v.1 * u.1 = f * ebar := by dsimp [f]; rw [mul_assoc, he.corner_val_mul]
          _ = f * (u.1 * v.1) := by rw [huv_val]
          _ = (u.1 * f) * v.1 := by rw [← mul_assoc, hidem_central f hf u.1]
          _ = u.1 * v.1 := by rw [huf]
          _ = ebar := huv_val
      exact ⟨⟨u, v, Subtype.ext huv_val, Subtype.ext hvu_val⟩, rfl⟩
    have hu₁ : IsUnit (he.compress x) :=
      hunit_compress x ((1 - x) * y) (by dsimp [ebar]; noncomm_ring)
    have hu₂ : IsUnit (he.compress (1 - x)) :=
      hunit_compress (1 - x) (x * y) (by dsimp [ebar]; noncomm_ring)
    have hsum : he.compress x + he.compress (1 - x) = 1 := Subtype.ext <| by
      rw [IsIdempotentElem.Corner.val_add, IsIdempotentElem.Corner.val_one,
        IsIdempotentElem.val_compress, IsIdempotentElem.val_compress]
      calc
        ebar * x * ebar + ebar * (1 - x) * ebar = ebar * (x + (1 - x)) * ebar := by noncomm_ring
        _ = ebar := by rw [add_sub_cancel, mul_one, he.eq]
    exact IsPotentRing.corner_quotient_jacobson_add_ne_one_of_isUnit he he0 hu₁ hu₂ hsum
  tfae_finish

/-- Companion `BooleanRing` constructor on $R / J(R)$ for any potent UQ ring $R$. -/
@[instance_reducible]
def IsPotentRing.booleanRingQuotientJacobson (R : Type u) [Ring R] [IsPotentRing R]
    [hUQ : IsUQRing R] : BooleanRing (R ⧸ Ring.jacobson R) :=
  booleanRingOfForallIsIdempotentElem ((isPotentRing_uq_tfae (R := R).out 1 3).mp hUQ)

/-- A potent ring $R$ is a UQ ring if and only if $R$ is a UJ ring. -/
theorem IsPotentRing.isUQRing_iff_isUJRing {R : Type u} [Ring R] [IsPotentRing R] :
    IsUQRing R ↔ IsUJRing R :=
  isPotentRing_uq_tfae (R := R).out 1 4

end PotentCornersAndCharacterizations

/-! ### 5. Artinian Rings, Finite Rings, and $J$-Clean Rings -/

section ArtinianFiniteAndJClean

/-- For any nil two-sided ideal $I \subseteq J(R)$, $R$ is a UU ring if and only if $R / I$ is a
UU ring. -/
theorem isUURing_iff_quotient_of_le_jacobson_of_forall_isNilpotent {R : Type*} [Ring R]
    {I : Ideal R} [I.IsTwoSided] (hIJ : I ≤ Ring.jacobson R)
    (hNil : ∀ x ∈ I, IsNilpotent x) :
    Ring.IsUURing R ↔ Ring.IsUURing (R ⧸ I) := by
  rw [Ring.isUURing_iff, Ring.isUURing_iff]
  constructor
  · intro h ubar hubar
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective ubar
    have hu : IsUnit u := (isUnit_quotient_mk_iff hIJ).mp hubar
    simpa [map_sub, map_one] using (h hu).map (Ideal.Quotient.mk I)
  · intro h u hu
    have hubar : IsUnit (Ideal.Quotient.mk I u) := hu.map (Ideal.Quotient.mk I)
    rcases h hubar with ⟨m, hm⟩
    have hm' : Ideal.Quotient.mk I ((u - 1) ^ m) = 0 := by
      simpa [map_pow, map_sub, map_one] using hm
    rcases hNil ((u - 1) ^ m) (Ideal.Quotient.eq_zero_iff_mem.mp hm') with ⟨k, hk⟩
    exact ⟨m * k, by rw [pow_mul, hk]⟩

/-- Every left Artinian ring is a potent ring. -/
instance (priority := 100) instIsPotentRingOfIsArtinianRing {R : Type*} [Ring R]
    [IsArtinianRing R] : IsPotentRing R :=
  inferInstance

/-- For an Artinian ring $R$, the following three conditions are equivalent:
(1) $R$ is a UQ ring;
(2) $R$ is a UJ ring;
(3) $R$ is a UU ring. -/
theorem isArtinianRing_uq_tfae {R : Type*} [Ring R] [IsArtinianRing R] :
    List.TFAE [IsUQRing R, IsUJRing R, Ring.IsUURing R] := by
  tfae_have 1 ↔ 2 := IsPotentRing.isUQRing_iff_isUJRing
  tfae_have 2 ↔ 3 := by
    have hJnil : ∀ x ∈ Ring.jacobson R, IsNilpotent x := by
      rcases IsArtinianRing.isNilpotent_jacobson R with ⟨k, hk⟩
      intro x hx
      refine ⟨k, ?_⟩
      have hxk : x ^ k ∈ (Ring.jacobson R) ^ k := Ideal.pow_mem_pow hx k
      rwa [hk, Ideal.zero_eq_bot, Submodule.mem_bot] at hxk
    rw [isUURing_iff_quotient_of_le_jacobson_of_forall_isNilpotent le_rfl hJnil]
    exact isPotentRing_uq_tfae (R := R).out 4 6
  tfae_finish

/-- Every finite ring is left Artinian, hence potent, and the following three conditions are
equivalent:
(1) $R$ is a UQ ring;
(2) $R$ is a UJ ring;
(3) $R$ is a UU ring. -/
theorem finite_uq_tfae {R : Type*} [Ring R] [Finite R] :
    List.TFAE [IsUQRing R, IsUJRing R, Ring.IsUURing R] :=
  isArtinianRing_uq_tfae

/-- Every $J$-clean ring is a UJ ring. -/
theorem IsJCleanRing.toIsUJRing (R : Type*) [Ring R] [Ring.IsJCleanRing R] : IsUJRing R where
  sub_one_mem_jacobson u hu := by
    rcases Ring.isJCleanElem_iff.mp (Ring.IsJCleanRing.isJCleanElem u) with
      ⟨e, j, he, hj, hu_eq⟩
    have he_eq : e = u - j := by rw [hu_eq]; abel
    have he_unit : IsUnit e := he_eq ▸ isUnit_sub_of_mem_jacobson hu hj
    have he1 : e = 1 := (IsIdempotentElem.iff_eq_one_of_isUnit he_unit).mp he
    have hj_eq : u - 1 = j := by rw [hu_eq, he1]; abel
    rwa [hj_eq]

/-- Every $J$-clean ring is a UQ ring. -/
theorem IsJCleanRing.toIsUQRing (R : Type*) [Ring R] [Ring.IsJCleanRing R] : IsUQRing R :=
  have : IsUJRing R := IsJCleanRing.toIsUJRing R
  IsUJRing.toIsUQRing

/-- Every $J$-clean ring is a clean ring. -/
theorem IsJCleanRing.toIsCleanRing (R : Type*) [Ring R] [Ring.IsJCleanRing R] :
    Ring.IsCleanRing R := by
  have : IsUQRing R := IsJCleanRing.toIsUQRing R
  refine ⟨fun a ↦ ?_⟩
  rcases Ring.isJCleanElem_iff.mp (Ring.IsJCleanRing.isJCleanElem a) with
    ⟨e, j, he, hj, ha_eq⟩
  have h2e : (2 : R) * e ∈ Ring.jacobson R :=
    Ideal.mul_mem_right e (Ring.jacobson R) IsUQRing.two_mem_jacobson
  have hu : IsUnit ((-1 : R) + (j + (2 : R) * e)) :=
    isUnit_add_of_mem_jacobson isUnit_one.neg (add_mem hj h2e)
  refine Ring.isCleanElem_iff.mpr ⟨1 - e, (-1 : R) + (j + (2 : R) * e), he.one_sub, hu, ?_⟩
  rw [ha_eq, ← one_add_one_eq_two, add_mul, one_mul]
  abel

/-- Every $J$-clean ring is a potent ring. -/
theorem IsJCleanRing.toIsPotentRing (R : Type*) [Ring R] [Ring.IsJCleanRing R] :
    IsPotentRing R :=
  have : Ring.IsCleanRing R := IsJCleanRing.toIsCleanRing R
  inferInstance

/-- A ring $R$ is a potent UQ ring if and only if $R$ is a $J$-clean ring. -/
theorem isPotentRing_and_isUQRing_iff_isJCleanRing {R : Type*} [Ring R] :
    (IsPotentRing R ∧ IsUQRing R) ↔ Ring.IsJCleanRing R := by
  constructor
  · rintro ⟨hPot, hUQ⟩
    have : IsPotentRing R := hPot
    have : IsUQRing R := hUQ
    have hBool : ∀ x : R ⧸ Ring.jacobson R, IsIdempotentElem x :=
      (isPotentRing_uq_tfae (R := R).out 1 3).mp hUQ
    refine ⟨fun a ↦ Ring.isJCleanElem_iff.mpr ?_⟩
    let abar : R ⧸ Ring.jacobson R := Ideal.Quotient.mk (Ring.jacobson R) a
    rcases IsPotentRing.exists_isIdempotentElem_mk_eq abar (hBool abar) with ⟨e, he, hmk⟩
    refine ⟨e, a - e, he, Ideal.Quotient.eq_zero_iff_mem.mp ?_, by abel⟩
    rw [map_sub, hmk]
    exact sub_self abar
  · intro hJC
    have : Ring.IsJCleanRing R := hJC
    exact ⟨IsJCleanRing.toIsPotentRing R, IsJCleanRing.toIsUQRing R⟩

/-- Non-Boolean finite witness: $\mathbb{Z}_4$ is a $J$-clean ring. -/
theorem isJCleanRing_zmod_four : Ring.IsJCleanRing (ZMod 4) :=
  isPotentRing_and_isUQRing_iff_isJCleanRing.mp
    ⟨inferInstance, instIsUQRingZModTwoPow 2⟩

end ArtinianFiniteAndJClean

end Papers.arxiv_2402_15455

end
