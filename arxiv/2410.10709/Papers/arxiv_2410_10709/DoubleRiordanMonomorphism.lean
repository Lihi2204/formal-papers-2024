module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shakuan Frankson, "Finding an Isomorphism
   between the Riordan Group and a Subgroup of the Double Riordan Group", arXiv:2410.10709,
   https://arxiv.org/abs/2410.10709. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Riordan.MultipleGroup

import TauCeti.RingTheory.PowerSeries.SubstInv
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Monomorphism Theorems for Double and $k$-Riordan Groups

Section 2.1 (Lemma 1, Definition 5, Theorem 5, type-2 `ψ`, Corollary 1) of Shakuan Frankson,
*Finding an Isomorphism between the Riordan Group and a Subgroup of the Double Riordan Group*
(`arXiv:2410.10709v1`, 2024), over arbitrary commutative rings `R` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`). Source: `main.tex`
(lines 207--299).
-/

public section

namespace Papers.arxiv_2410_10709

open Combinatorics PowerSeries
open scoped PowerSeries

/-! ### 1. Aerated Power-Series Lifts -/

section AeratedLifts

variable {R : Type*} [CommRing R]

/-- The $k$-aerated lift `g(X ^ k)` of a formal power series `g : R⟦X⟧` (`k ≠ 0`). -/
noncomputable def aeratedLiftG (k : ℕ) (hk : k ≠ 0) (g : R⟦X⟧) : R⟦X⟧ := g.expand k hk

/-- Unfolding formula for `aeratedLiftG`. -/
theorem aeratedLiftG_def (k : ℕ) (hk : k ≠ 0) (g : R⟦X⟧) :
    aeratedLiftG k hk g = g.expand k hk := by rfl

/-- Rewriting `PowerSeries.expand k hk g` as `aeratedLiftG k hk g`. -/
theorem expand_eq_aeratedLiftG (k : ℕ) (hk : k ≠ 0) (g : R⟦X⟧) :
    g.expand k hk = aeratedLiftG k hk g := by rfl

/-- Coefficient `[X ^ (k * n)]` of `aeratedLiftG k hk g`. -/
@[simp] theorem coeff_aeratedLiftG_mul (k : ℕ) (hk : k ≠ 0) (g : R⟦X⟧) (n : ℕ) :
    coeff (k * n) (aeratedLiftG k hk g) = coeff n g := PowerSeries.coeff_expand_mul k hk g n

/-- Constant coefficient of `aeratedLiftG k hk g` equals `constantCoeff g`. -/
@[simp] theorem constantCoeff_aeratedLiftG (k : ℕ) (hk : k ≠ 0) (g : R⟦X⟧) :
    constantCoeff (aeratedLiftG k hk g) = constantCoeff g :=
  PowerSeries.constantCoeff_expand k hk g

/-- `aeratedLiftG k hk` preserves `1`. -/
@[simp] theorem aeratedLiftG_one (k : ℕ) (hk : k ≠ 0) : aeratedLiftG k hk (1 : R⟦X⟧) = 1 :=
  map_one (PowerSeries.expand k hk)

/-- `aeratedLiftG k hk` preserves multiplication. -/
@[simp] theorem aeratedLiftG_mul (k : ℕ) (hk : k ≠ 0) (g₁ g₂ : R⟦X⟧) :
    aeratedLiftG k hk (g₁ * g₂) = aeratedLiftG k hk g₁ * aeratedLiftG k hk g₂ :=
  map_mul (PowerSeries.expand k hk) g₁ g₂

/-- `aeratedLiftG k hk` is injective for every `k ≠ 0`. -/
theorem aeratedLiftG_injective (k : ℕ) (hk : k ≠ 0) :
    Function.Injective (aeratedLiftG (R := R) k hk) := PowerSeries.expand_injective k hk

/-- Contracting `aeratedLiftG k hk g` by `k` recovers `g`. -/
@[simp] theorem contract_aeratedLiftG (k : ℕ) (hk : k ≠ 0) (g : R⟦X⟧) :
    contract k (aeratedLiftG k hk g) = g := PowerSeries.contract_expand hk g

/-- At `k = 2`, `aeratedLiftG 2 _ g` is even. -/
theorem aeratedLiftG_isEven {hk : 2 ≠ 0} (g : R⟦X⟧) : (aeratedLiftG 2 hk g).IsEven :=
  (isModSupported_two_zero_iff_isEven _).mp
    ((isModSupported_zero_mod_iff 2 _).mpr (PowerSeries.isSupportedOnDvd_expand hk g))

/-- Aerated lifting commutes with power-series substitution. -/
theorem aeratedLiftG_subst_eq (k : ℕ) (hk : k ≠ 0) (g : R⟦X⟧) {f : R⟦X⟧} (hf : HasSubst f) :
    aeratedLiftG k hk (g.subst f) = g.subst (aeratedLiftG k hk f) :=
  PowerSeries.expand_subst k hk hf g

/-- The division-free $k$-aerated multiplier lift `PowerSeries.aeratedShift k hk f`. -/
noncomputable def aeratedLiftF (k : ℕ) (hk : k ≠ 0) (f : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.aeratedShift k hk f

/-- Unfolding formula for `aeratedLiftF`. -/
theorem aeratedLiftF_def (k : ℕ) (hk : k ≠ 0) (f : R⟦X⟧) :
    aeratedLiftF k hk f = PowerSeries.aeratedShift k hk f := by rfl

/-- Constant coefficient of `aeratedLiftF k hk f` is `0`. -/
@[simp] theorem constantCoeff_aeratedLiftF (k : ℕ) (hk : k ≠ 0) (f : R⟦X⟧) :
    constantCoeff (aeratedLiftF k hk f) = 0 := PowerSeries.constantCoeff_aeratedShift hk f

/-- Linear coefficient of `aeratedLiftF k hk f` equals `coeff 1 f`. -/
@[simp] theorem coeff_one_aeratedLiftF (k : ℕ) (hk : k ≠ 0) (f : R⟦X⟧) :
    coeff 1 (aeratedLiftF k hk f) = coeff 1 f := PowerSeries.coeff_one_aeratedShift hk f

/-- `aeratedLiftF k hk` fixes `X`. -/
@[simp] theorem aeratedLiftF_X (k : ℕ) (hk : k ≠ 0) :
    aeratedLiftF k hk (PowerSeries.X : R⟦X⟧) = PowerSeries.X := by
  rw [aeratedLiftF_def, PowerSeries.aeratedShift_def, PowerSeries.shift_X, map_one, mul_one]

/-- Contracting `shift (aeratedLiftF k hk f)` by `k` recovers `shift f`. -/
@[simp] theorem contract_shift_aeratedLiftF (k : ℕ) (hk : k ≠ 0) (f : R⟦X⟧) :
    contract k (shift (aeratedLiftF k hk f)) = shift f :=
  PowerSeries.contract_shift_aeratedShift hk f

/-- At `k = 2`, `aeratedLiftF 2 _ f` is odd. -/
theorem aeratedLiftF_isOdd {hk : 2 ≠ 0} (f : R⟦X⟧) : (aeratedLiftF 2 hk f).IsOdd :=
  PowerSeries.aeratedShift_two_isOdd f

/-- Clearing `X ^ (k - 1)` in `aeratedLiftF k hk f` when `constantCoeff f = 0`. -/
@[simp] theorem X_pow_mul_aeratedLiftF (k : ℕ) (hk : k ≠ 0) {f : R⟦X⟧}
    (hf₀ : constantCoeff f = 0) :
    PowerSeries.X ^ (k - 1) * aeratedLiftF k hk f = aeratedLiftG k hk f :=
  PowerSeries.X_pow_sub_one_mul_aeratedShift hk hf₀

/-- At `k = 2`, `X * aeratedLiftF 2 hk f = aeratedLiftG 2 hk f` when `constantCoeff f = 0`. -/
@[simp] theorem X_mul_aeratedLiftF_two {hk : 2 ≠ 0} {f : R⟦X⟧} (hf₀ : constantCoeff f = 0) :
    PowerSeries.X * aeratedLiftF 2 hk f = aeratedLiftG 2 hk f := by
  simpa using X_pow_mul_aeratedLiftF 2 hk hf₀

/-- `aeratedLiftF k hk` is injective on power series with zero constant coefficient. -/
theorem aeratedLiftF_injOn (k : ℕ) (hk : k ≠ 0) :
    Set.InjOn (aeratedLiftF (R := R) k hk) {f : R⟦X⟧ | constantCoeff f = 0} :=
  PowerSeries.aeratedShift_injOn hk

/-- Composition law for `aeratedLiftF` when `f(0) = g(0) = 0`. -/
theorem aeratedLiftF_subst_eq (k : ℕ) (hk : k ≠ 0) {f g : R⟦X⟧}
    (hf₀ : constantCoeff f = 0) (hg₀ : constantCoeff g = 0) :
    aeratedLiftF k hk (g.subst f) =
      aeratedLiftF k hk f * (shift g).subst (aeratedLiftG k hk f) := by
  have hs : HasSubst f := .of_constantCoeff_zero' hf₀
  have hsub : PowerSeries.expand k hk ((shift g).subst f) =
      (shift g).subst (PowerSeries.expand k hk f) := PowerSeries.expand_subst k hk hs (shift g)
  have hgf : g.subst f = f * (shift g).subst f := by
    conv_lhs => rw [← X_mul_shift_of_constantCoeff_zero hg₀]
    rw [PowerSeries.subst_mul hs, PowerSeries.subst_X hs]
  rw [aeratedLiftF_def, PowerSeries.aeratedShift_def, hgf,
    shift_mul_of_constantCoeff_zero hf₀, map_mul, hsub, ← mul_assoc,
    ← PowerSeries.aeratedShift_def, ← aeratedLiftF_def, ← aeratedLiftG_def]

private lemma substInvOfIsUnit_congr {a b : R⟦X⟧} (hab : a = b) (ha : IsUnit (coeff 1 a))
    (hb : IsUnit (coeff 1 b)) : a.substInvOfIsUnit ha = b.substInvOfIsUnit hb := by subst hab; rfl

end AeratedLifts

/-! ### 2. Lemma 1 and Definition 5: Type-1 Almost Appell Subgroup -/

section Lemma1AndDef5

private lemma two_ne_zero : (2 : ℕ) ≠ 0 := by decide

/-- The carrier set `S` of Lemma 1 (`main.tex:212`): double Riordan arrays of the form
`(g(X ^ 2), X, f(X ^ 2) / X)` with `g(0) ∈ Rˣ`, `f(0) = 0`, and `[X¹] f ∈ Rˣ`. -/
def type1AlmostAppellCarrier (R : Type*) [CommRing R] : Set (DoubleRiordanArray R) :=
  {D | ∃ (g f : R⟦X⟧) (hg₀ : IsUnit (constantCoeff g)) (_hf₀ : constantCoeff f = 0)
    (hf₁ : IsUnit (coeff 1 f)),
    D = DoubleRiordanArray.mk₂ (aeratedLiftG 2 two_ne_zero g) PowerSeries.X
      (aeratedLiftF 2 two_ne_zero f) (by simpa using hg₀) (aeratedLiftG_isEven g)
      PowerSeries.isOdd_X (by simp) (aeratedLiftF_isOdd f) (by simpa using hf₁)}

variable {R : Type*} [CommRing R]

/-- Unfolding formula for `type1AlmostAppellCarrier`. -/
theorem type1AlmostAppellCarrier_def :
    type1AlmostAppellCarrier R =
      {D | ∃ (g f : R⟦X⟧) (hg₀ : IsUnit (constantCoeff g)) (_hf₀ : constantCoeff f = 0)
        (hf₁ : IsUnit (coeff 1 f)),
        D = DoubleRiordanArray.mk₂ (aeratedLiftG 2 two_ne_zero g) PowerSeries.X
          (aeratedLiftF 2 two_ne_zero f) (by simpa using hg₀) (aeratedLiftG_isEven g)
          PowerSeries.isOdd_X (by simp) (aeratedLiftF_isOdd f) (by simpa using hf₁)} := by rfl

/-- Equivalent `RiordanArray` parametrization of `type1AlmostAppellCarrier R`. -/
theorem mem_type1AlmostAppellCarrier_iff_exists_riordan {D : DoubleRiordanArray R} :
    D ∈ type1AlmostAppellCarrier R ↔
      ∃ D₀ : RiordanArray R,
        D = DoubleRiordanArray.mk₂ (aeratedLiftG 2 two_ne_zero D₀.g) PowerSeries.X
          (aeratedLiftF 2 two_ne_zero D₀.f) (by simpa using D₀.isUnit_constantCoeff_g)
          (aeratedLiftG_isEven D₀.g) PowerSeries.isOdd_X (by simp)
          (aeratedLiftF_isOdd D₀.f) (by simpa using D₀.isUnit_coeff_one_f) := by
  rw [type1AlmostAppellCarrier_def]
  refine ⟨fun ⟨g, f, hg₀, hf₀, hf₁, hD⟩ ↦ ⟨⟨g, f, hg₀, hf₀, hf₁⟩, ?_⟩, fun ⟨D₀, hD⟩ ↦
    ⟨D₀.g, D₀.f, D₀.isUnit_constantCoeff_g, D₀.constantCoeff_f, D₀.isUnit_coeff_one_f, ?_⟩⟩ <;>
    exact hD.trans (DoubleRiordanArray.ext₂
      (by simp [DoubleRiordanArray.mk₂_g]) (by simp [DoubleRiordanArray.mk₂_f_zero])
      (by simp [DoubleRiordanArray.mk₂_f_one]))

private noncomputable def type1Mk (D : RiordanArray R) : DoubleRiordanArray R :=
  DoubleRiordanArray.mk₂ (aeratedLiftG 2 two_ne_zero D.g) PowerSeries.X
    (aeratedLiftF 2 two_ne_zero D.f) (by simpa using D.isUnit_constantCoeff_g)
    (aeratedLiftG_isEven D.g) PowerSeries.isOdd_X (by simp) (aeratedLiftF_isOdd D.f)
    (by simpa using D.isUnit_coeff_one_f)

private lemma type1Mk_g (D : RiordanArray R) :
    (type1Mk D).g = aeratedLiftG 2 two_ne_zero D.g := DoubleRiordanArray.mk₂_g ..
private lemma type1Mk_f_zero (D : RiordanArray R) :
    (type1Mk D).f 0 = PowerSeries.X := DoubleRiordanArray.mk₂_f_zero ..
private lemma type1Mk_f_one (D : RiordanArray R) :
    (type1Mk D).f 1 = aeratedLiftF 2 two_ne_zero D.f := DoubleRiordanArray.mk₂_f_one ..

private lemma type1Mk_eq (D : RiordanArray R) :
    type1Mk D = DoubleRiordanArray.mk₂ (aeratedLiftG 2 two_ne_zero D.g) PowerSeries.X
      (aeratedLiftF 2 two_ne_zero D.f) (by simpa using D.isUnit_constantCoeff_g)
      (aeratedLiftG_isEven D.g) PowerSeries.isOdd_X (by simp) (aeratedLiftF_isOdd D.f)
      (by simpa using D.isUnit_coeff_one_f) :=
  DoubleRiordanArray.ext₂ (by rw [type1Mk_g, DoubleRiordanArray.mk₂_g])
    (by rw [type1Mk_f_zero, DoubleRiordanArray.mk₂_f_zero])
    (by rw [type1Mk_f_one, DoubleRiordanArray.mk₂_f_one])

private lemma type1Mk_one : type1Mk (1 : RiordanArray R) = 1 :=
  DoubleRiordanArray.ext₂ (by simp [type1Mk_g, RiordanArray.one_g])
    (by simp [type1Mk_f_zero]) (by simp [type1Mk_f_one, RiordanArray.one_f])

private lemma type1Mk_prodF (D : RiordanArray R) :
    (type1Mk D).prodF = aeratedLiftG 2 two_ne_zero D.f := by
  rw [MultipleRiordanArray.prodF_double_eq, type1Mk_f_zero, type1Mk_f_one,
    X_mul_aeratedLiftF_two D.constantCoeff_f]

private lemma type1Mk_mul (D₁ D₂ : RiordanArray R) :
    type1Mk (D₁ * D₂) = type1Mk D₁ * type1Mk D₂ := by
  refine (DoubleRiordanArray.ext₂ ?_ ?_ ?_).symm
  · rw [MultipleRiordanArray.mul_g, type1Mk_g, MultipleRiordanArray.contractG_def, type1Mk_g,
      contract_aeratedLiftG, type1Mk_prodF, type1Mk_g, RiordanArray.mul_g, aeratedLiftG_mul,
      aeratedLiftG_subst_eq 2 two_ne_zero D₂.g D₁.hasSubst_f]
  · rw [MultipleRiordanArray.mul_f, type1Mk_f_zero, MultipleRiordanArray.contractF_def,
      type1Mk_f_zero, PowerSeries.shift_X, PowerSeries.contract_one two_ne_zero,
      PowerSeries.subst_one, mul_one, type1Mk_f_zero]
  · rw [MultipleRiordanArray.mul_f, type1Mk_f_one, MultipleRiordanArray.contractF_def,
      type1Mk_f_one, contract_shift_aeratedLiftF, type1Mk_prodF, type1Mk_f_one,
      RiordanArray.mul_f,
      aeratedLiftF_subst_eq 2 two_ne_zero D₁.constantCoeff_f D₂.constantCoeff_f]

private lemma type1Mk_inv (D : RiordanArray R) : (type1Mk D)⁻¹ = type1Mk (D⁻¹) :=
  inv_eq_of_mul_eq_one_left (by rw [← type1Mk_mul, inv_mul_cancel, type1Mk_one])

/-- Equation `main.tex:228`: whenever `h : R⟦X⟧` satisfies `h(0) = 0`, `[X¹] h ∈ Rˣ`, and
`h ^ 2 = aeratedLiftG 2 _ f`, its compositional inverse satisfies
`(h.substInvOfIsUnit hh₁) ^ 2 = aeratedLiftG 2 _ (f.substInvOfIsUnit hf₁)`. -/
theorem hbar_sq_eq_expand_inv_f {f h : R⟦X⟧} (hf₀ : constantCoeff f = 0)
    (hf₁ : IsUnit (coeff 1 f)) (hh₀ : constantCoeff h = 0) (hh₁ : IsUnit (coeff 1 h))
    (hh₂ : h ^ 2 = aeratedLiftG 2 two_ne_zero f) :
    (h.substInvOfIsUnit hh₁) ^ 2 = aeratedLiftG 2 two_ne_zero (f.substInvOfIsUnit hf₁) := by
  let D₀ : RiordanArray R := ⟨1, f, by simp, hf₀, hf₁⟩
  let D := type1Mk D₀
  have hcp : D.contractProdF = f := by
    rw [← MultipleRiordanArray.contract_prodF, type1Mk_prodF, contract_aeratedLiftG]
  have hinv := (D.inv_g_of_pow_eq hh₀ hh₁ (hh₂.trans (type1Mk_prodF D₀).symm)).1
  rwa [show D.invContractProdF = f.substInvOfIsUnit hf₁ from by
    rw [MultipleRiordanArray.invContractProdF_def]
    exact substInvOfIsUnit_congr hcp D.isUnit_coeff_one_contractProdF hf₁] at hinv

omit [CommRing R] in
/-- Lemma 1 (`main.tex:209--215`) and Definition 5 (`main.tex:235--241`):
the type-1 almost Appell subgroup `type1AlmostAppellSubgroup R` of `DoubleRiordanArray R`. -/
noncomputable def type1AlmostAppellSubgroup (R : Type*) [CommRing R] :
    Subgroup (DoubleRiordanArray R) where
  carrier := type1AlmostAppellCarrier R
  one_mem' := mem_type1AlmostAppellCarrier_iff_exists_riordan.mpr
    ⟨1, by rw [← type1Mk_eq, type1Mk_one]⟩
  mul_mem' {A B} hA hB := by
    rcases mem_type1AlmostAppellCarrier_iff_exists_riordan.mp hA with ⟨D₁, rfl⟩
    rcases mem_type1AlmostAppellCarrier_iff_exists_riordan.mp hB with ⟨D₂, rfl⟩
    rw [← type1Mk_eq D₁, ← type1Mk_eq D₂, ← type1Mk_mul]
    exact mem_type1AlmostAppellCarrier_iff_exists_riordan.mpr ⟨D₁ * D₂, type1Mk_eq _⟩
  inv_mem' {A} hA := by
    rcases mem_type1AlmostAppellCarrier_iff_exists_riordan.mp hA with ⟨D, rfl⟩
    rw [← type1Mk_eq D, type1Mk_inv]
    exact mem_type1AlmostAppellCarrier_iff_exists_riordan.mpr ⟨D⁻¹, type1Mk_eq _⟩

/-- Definitional carrier formula for `type1AlmostAppellSubgroup R`. -/
theorem type1AlmostAppellSubgroup_def :
    (type1AlmostAppellSubgroup R : Set (DoubleRiordanArray R)) = type1AlmostAppellCarrier R := by
  rfl

/-- Membership characterization for `type1AlmostAppellSubgroup R` (`main.tex:238`). -/
@[simp, grind =] theorem mem_type1AlmostAppellSubgroup_iff {D : DoubleRiordanArray R} :
    D ∈ type1AlmostAppellSubgroup R ↔ D.f 0 = PowerSeries.X := by
  change D ∈ type1AlmostAppellCarrier R ↔ D.f 0 = PowerSeries.X; refine ⟨?_, fun hD₀ ↦ ?_⟩
  · rintro ⟨g, f, hg₀, hf₀, hf₁, rfl⟩; exact DoubleRiordanArray.mk₂_f_zero ..
  · refine ⟨D.contractG, PowerSeries.X * D.contractF 1, by simp [D.isUnit_constantCoeff_g],
      by simp, by rw [coeff_succ_X_mul 0, coeff_zero_eq_constantCoeff_apply,
        MultipleRiordanArray.constantCoeff_contractF]; exact D.isUnit_coeff_one_f 1,
      DoubleRiordanArray.ext₂ (by rw [DoubleRiordanArray.mk₂_g, aeratedLiftG_def,
        D.expand_contractG]) (by rw [DoubleRiordanArray.mk₂_f_zero, hD₀])
        (by rw [DoubleRiordanArray.mk₂_f_one, aeratedLiftF_def, PowerSeries.aeratedShift_def,
          shift_X_mul, D.X_mul_expand_contractF 1])⟩

/-- Equivalence between `type1AlmostAppellCarrier R` and `{(g, X, f₂) : g even, f₂ odd}`. -/
theorem type1AlmostAppellCarrier_eq_even_X_odd :
    type1AlmostAppellCarrier R =
      {D : DoubleRiordanArray R | D.g.IsEven ∧ D.f 0 = PowerSeries.X ∧ (D.f 1).IsOdd} := by
  ext D; change D ∈ type1AlmostAppellSubgroup R ↔ _; rw [mem_type1AlmostAppellSubgroup_iff]
  exact ⟨fun h ↦ ⟨D.isEven_g, h, D.isOdd_f 1⟩, fun h ↦ h.2.1⟩

/-- `DoubleRiordanArray.appellSubgroup R ≤ type1AlmostAppellSubgroup R` (`main.tex:240`). -/
theorem doubleAppellSubgroup_le_type1AlmostAppellSubgroup :
    DoubleRiordanArray.appellSubgroup R ≤ type1AlmostAppellSubgroup R := fun _ h ↦
  mem_type1AlmostAppellSubgroup_iff.mpr (DoubleRiordanArray.mem_appellSubgroup.mp h).1

/-- The Appell subgroup of `DoubleRiordanArray R` is normal (`main.tex:240`). -/
theorem doubleAppellSubgroup_normal : (DoubleRiordanArray.appellSubgroup R).Normal :=
  DoubleRiordanArray.appellSubgroup_normal R

/-- Conjugation counterexample showing non-normality of `type1AlmostAppellSubgroup R` over any
nontrivial commutative ring `R` (`main.tex:240`). -/
theorem exists_conj_not_mem_type1AlmostAppellSubgroup [Nontrivial R] :
    ∃ D ∈ type1AlmostAppellSubgroup R, ∃ G : DoubleRiordanArray R,
      G * D * G⁻¹ ∉ type1AlmostAppellSubgroup R := by
  have hodd : (PowerSeries.X + PowerSeries.X ^ 3 : R⟦X⟧).IsOdd :=
    PowerSeries.isOdd_X.add (PowerSeries.IsOdd.X_pow_of_odd ⟨1, rfl⟩)
  have hu : IsUnit (coeff 1 (PowerSeries.X + PowerSeries.X ^ 3 : R⟦X⟧)) := by simp [coeff_X_pow]
  let D := DoubleRiordanArray.mk₂ (1 : R⟦X⟧) PowerSeries.X (PowerSeries.X + PowerSeries.X ^ 3)
    (by simp) PowerSeries.isEven_one PowerSeries.isOdd_X (by simp) hodd hu
  let G := DoubleRiordanArray.mk₂ (1 : R⟦X⟧) (PowerSeries.X + PowerSeries.X ^ 3) PowerSeries.X
    (by simp) PowerSeries.isEven_one hodd hu PowerSeries.isOdd_X (by simp)
  have hDf0 : D.f 0 = PowerSeries.X := DoubleRiordanArray.mk₂_f_zero ..
  have hDf1 : D.f 1 = PowerSeries.X + PowerSeries.X ^ 3 := DoubleRiordanArray.mk₂_f_one ..
  have hGf0 : G.f 0 = PowerSeries.X + PowerSeries.X ^ 3 := DoubleRiordanArray.mk₂_f_zero ..
  have hGf1 : G.f 1 = PowerSeries.X := DoubleRiordanArray.mk₂_f_one ..
  refine ⟨D, mem_type1AlmostAppellSubgroup_iff.mpr hDf0, G, fun hconj ↦ ?_⟩
  rw [mem_type1AlmostAppellSubgroup_iff] at hconj
  let C := G * D * G⁻¹; have hCG : C * G = G * D := by dsimp [C]; group
  have hx3 : contract 2 (shift (PowerSeries.X + PowerSeries.X ^ 3 : R⟦X⟧)) =
      1 + PowerSeries.X := by
    rw [show (PowerSeries.X + PowerSeries.X ^ 3 : R⟦X⟧) = PowerSeries.X *
        (1 + PowerSeries.X : R⟦X⟧).expand 2 two_ne_zero by simp [map_add, expand_X]; ring,
      shift_X_mul, PowerSeries.contract_expand two_ne_zero]
  have hGD0 : (G * D).f 0 = PowerSeries.X + PowerSeries.X ^ 3 := by
    rw [MultipleRiordanArray.mul_f, hGf0, MultipleRiordanArray.contractF_def, hDf0,
      PowerSeries.shift_X, PowerSeries.contract_one two_ne_zero, PowerSeries.subst_one, mul_one]
  have hGD1 : (G * D).f 1 = PowerSeries.X + PowerSeries.X ^ 3 + PowerSeries.X ^ 5 := by
    rw [MultipleRiordanArray.mul_f, hGf1, MultipleRiordanArray.contractF_def, hDf1, hx3,
      PowerSeries.subst_add G.hasSubst_prodF, PowerSeries.subst_one,
      PowerSeries.subst_X G.hasSubst_prodF, MultipleRiordanArray.prodF_double_eq, hGf0, hGf1]
    ring
  have hCf1 : C.f 1 = PowerSeries.X + PowerSeries.X ^ 3 + PowerSeries.X ^ 5 := by
    have h1 := congrArg (fun E : DoubleRiordanArray R ↦ E.f 1) hCG
    rwa [MultipleRiordanArray.mul_f, MultipleRiordanArray.contractF_def, hGf1,
      PowerSeries.shift_X, PowerSeries.contract_one two_ne_zero, PowerSeries.subst_one, mul_one,
      hGD1] at h1
  have hCG0 : (C * G).f 0 =
      PowerSeries.X + PowerSeries.X ^ 3 + PowerSeries.X ^ 5 + PowerSeries.X ^ 7 := by
    rw [MultipleRiordanArray.mul_f, hconj, MultipleRiordanArray.contractF_def, hGf0, hx3,
      PowerSeries.subst_add C.hasSubst_prodF, PowerSeries.subst_one,
      PowerSeries.subst_X C.hasSubst_prodF, MultipleRiordanArray.prodF_double_eq, hconj, hCf1]
    ring
  have h5 := congrArg (fun E : DoubleRiordanArray R ↦ coeff 5 (E.f 0)) hCG
  rw [hCG0, hGD0] at h5; simp [coeff_X, coeff_X_pow] at h5

/-- Over any nontrivial commutative ring `R`, `type1AlmostAppellSubgroup R` is not normal. -/
theorem not_normal_type1AlmostAppellSubgroup [Nontrivial R] :
    ¬ (type1AlmostAppellSubgroup R).Normal := fun hN ↦
  let ⟨D, hD, G, hbad⟩ := exists_conj_not_mem_type1AlmostAppellSubgroup (R := R)
  hbad (hN.conj_mem D hD G)

end Lemma1AndDef5

/-! ### 3. Theorem 5: Monomorphism Theorem I -/

section MonomorphismTheoremI

variable {R : Type*} [CommRing R]

/-- Theorem 5 (`main.tex:242--248`, Monomorphism Theorem I):
`phi : RiordanArray R →* DoubleRiordanArray R` sending `(g, f) ↦ (g(X ^ 2), X, f(X ^ 2) / X)`. -/
noncomputable def phi : RiordanArray R →* DoubleRiordanArray R where
  toFun := type1Mk
  map_one' := type1Mk_one
  map_mul' := type1Mk_mul

/-- Unfolding formula for `phi`. -/
theorem phi_def (D : RiordanArray R) :
    phi D = DoubleRiordanArray.mk₂ (aeratedLiftG 2 two_ne_zero D.g) PowerSeries.X
      (aeratedLiftF 2 two_ne_zero D.f) (by simpa using D.isUnit_constantCoeff_g)
      (aeratedLiftG_isEven D.g) PowerSeries.isOdd_X (by simp) (aeratedLiftF_isOdd D.f)
      (by simpa using D.isUnit_coeff_one_f) := by change type1Mk D = _; exact type1Mk_eq D

/-- Leading column generating series of `phi D`. -/
@[simp] theorem phi_g (D : RiordanArray R) : (phi D).g = aeratedLiftG 2 two_ne_zero D.g := by
  rw [phi_def, DoubleRiordanArray.mk₂_g]

/-- First multiplier series `(phi D).f 0` equals `X`. -/
@[simp] theorem phi_f_zero (D : RiordanArray R) : (phi D).f 0 = PowerSeries.X := by
  rw [phi_def, DoubleRiordanArray.mk₂_f_zero]

/-- Second multiplier series `(phi D).f 1` equals `aeratedLiftF 2 _ D.f`. -/
@[simp] theorem phi_f_one (D : RiordanArray R) :
    (phi D).f 1 = aeratedLiftF 2 two_ne_zero D.f := by rw [phi_def, DoubleRiordanArray.mk₂_f_one]

/-- Multiplier product `(phi D).prodF` equals `aeratedLiftG 2 _ D.f`. -/
@[simp] theorem phi_prodF (D : RiordanArray R) :
    (phi D).prodF = aeratedLiftG 2 two_ne_zero D.f := type1Mk_prodF D

/-- `phi : RiordanArray R →* DoubleRiordanArray R` is injective (`main.tex:247`). -/
theorem phi_injective : Function.Injective (phi (R := R)) := fun D₁ D₂ h ↦
  RiordanArray.ext (aeratedLiftG_injective 2 two_ne_zero (by simpa using congrArg (·.g) h))
    (aeratedLiftF_injOn 2 two_ne_zero D₁.constantCoeff_f D₂.constantCoeff_f
      (by simpa using congrArg (fun E : DoubleRiordanArray R ↦ E.f 1) h))

/-- The range of `phi` equals `type1AlmostAppellSubgroup R` (`main.tex:243`). -/
theorem phi_range_eq_type1AlmostAppellSubgroup :
    (phi (R := R)).range = type1AlmostAppellSubgroup R := by
  ext D; change (∃ D₀ : RiordanArray R, phi D₀ = D) ↔ D ∈ type1AlmostAppellCarrier R
  rw [mem_type1AlmostAppellCarrier_iff_exists_riordan]
  exact ⟨fun ⟨D₀, h⟩ ↦ ⟨D₀, by rw [← h, phi_def]⟩, fun ⟨D₀, h⟩ ↦ ⟨D₀, by rw [h, ← phi_def]⟩⟩

/-- Group isomorphism `RiordanArray R ≃* type1AlmostAppellSubgroup R` (`main.tex:243`). -/
noncomputable def riordanEquivType1AlmostAppell :
    RiordanArray R ≃* type1AlmostAppellSubgroup R where
  toFun D := ⟨phi D, mem_type1AlmostAppellSubgroup_iff.mpr (phi_f_zero D)⟩
  invFun E := ⟨E.1.contractG, PowerSeries.X * E.1.contractF 1,
    by simp [E.1.isUnit_constantCoeff_g], by simp,
    by rw [coeff_succ_X_mul 0, coeff_zero_eq_constantCoeff_apply,
        MultipleRiordanArray.constantCoeff_contractF]; exact E.1.isUnit_coeff_one_f 1⟩
  left_inv D := by
    ext <;> simp [MultipleRiordanArray.contractG_def, MultipleRiordanArray.contractF_def,
      X_mul_shift_of_constantCoeff_zero D.constantCoeff_f]
  right_inv E := by
    ext : 1
    exact DoubleRiordanArray.ext₂ (by rw [phi_g, aeratedLiftG_def, E.1.expand_contractG])
      (by rw [phi_f_zero, mem_type1AlmostAppellSubgroup_iff.mp E.2])
      (by rw [phi_f_one, aeratedLiftF_def, PowerSeries.aeratedShift_def, shift_X_mul,
        E.1.X_mul_expand_contractF 1])
  map_mul' D₁ D₂ := by ext : 1; simp

/-- Forward evaluation of `riordanEquivType1AlmostAppell`. -/
@[simp] theorem riordanEquivType1AlmostAppell_apply_coe (D : RiordanArray R) :
    (riordanEquivType1AlmostAppell D : DoubleRiordanArray R) = phi D := by rfl

/-- Leading column series under `(riordanEquivType1AlmostAppell).symm`. -/
@[simp] theorem riordanEquivType1AlmostAppell_symm_apply_g (E : type1AlmostAppellSubgroup R) :
    ((riordanEquivType1AlmostAppell).symm E).g = E.1.contractG := by rfl

/-- Multiplier series under `(riordanEquivType1AlmostAppell).symm`. -/
@[simp] theorem riordanEquivType1AlmostAppell_symm_apply_f (E : type1AlmostAppellSubgroup R) :
    ((riordanEquivType1AlmostAppell).symm E).f = PowerSeries.X * E.1.contractF 1 := by rfl

end MonomorphismTheoremI

/-! ### 4. Generalized Monomorphisms `phiKAt` and `phiK` (Corollary 1) -/

section Corollary1

variable {R : Type*} [CommRing R]

private noncomputable def phiKAtFun (k : ℕ) [NeZero k] (i : Fin k) (D : RiordanArray R) :
    MultipleRiordanArray R k where
  g := aeratedLiftG k (NeZero.ne k) D.g
  f j := if j = i then aeratedLiftF k (NeZero.ne k) D.f else PowerSeries.X
  isUnit_constantCoeff_g := by simpa using D.isUnit_constantCoeff_g
  isSupportedOnDvd_g := PowerSeries.isSupportedOnDvd_expand (NeZero.ne k) D.g
  constantCoeff_f j := by split_ifs <;> simp
  isSupportedOnDvd_shift_f j := by
    split_ifs; exacts [PowerSeries.isSupportedOnDvd_shift_aeratedShift (NeZero.ne k) D.f,
      by rw [PowerSeries.shift_X]; exact IsSupportedOnDvd.one k]
  isUnit_coeff_one_f j := by split_ifs; exacts [by simpa using D.isUnit_coeff_one_f, by simp]

private lemma phiKAtFun_contractF (k : ℕ) [NeZero k] (i j : Fin k) (D : RiordanArray R) :
    (phiKAtFun k i D).contractF j = if j = i then shift D.f else 1 := by
  rw [MultipleRiordanArray.contractF_def]; dsimp [phiKAtFun]
  split_ifs <;> simp [PowerSeries.shift_X, PowerSeries.contract_one (NeZero.ne k)]

private lemma phiKAtFun_prodF (k : ℕ) [NeZero k] (i : Fin k) (D : RiordanArray R) :
    (phiKAtFun k i D).prodF = aeratedLiftG k (NeZero.ne k) D.f := by
  have hprod : (∏ j ∈ Finset.univ.erase i, (phiKAtFun k i D).f j) = PowerSeries.X ^ (k - 1) := by
    rw [Finset.prod_congr rfl fun j hj ↦ show (phiKAtFun k i D).f j = PowerSeries.X from
          ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hj).1,
      Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
  rw [MultipleRiordanArray.prodF_def, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), hprod,
    show (phiKAtFun k i D).f i = aeratedLiftF k (NeZero.ne k) D.f from
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_comm]
  exact X_pow_mul_aeratedLiftF k (NeZero.ne k) D.constantCoeff_f

/-- The $k$-Riordan group monomorphism `phiKAt k i : RiordanArray R →* MultipleRiordanArray R k`
placing `aeratedLiftF k _ f` in slot `i` and `X` in all other slots (`main.tex:280--283`). -/
noncomputable def phiKAt (k : ℕ) [NeZero k] (i : Fin k) :
    RiordanArray R →* MultipleRiordanArray R k where
  toFun := phiKAtFun k i
  map_one' := MultipleRiordanArray.ext
    (by dsimp only [phiKAtFun]; simp [RiordanArray.one_g])
    (funext fun j ↦ by dsimp only [phiKAtFun]; simp [RiordanArray.one_f])
  map_mul' D₁ D₂ := MultipleRiordanArray.ext
    (by rw [MultipleRiordanArray.mul_g, MultipleRiordanArray.contractG_def, phiKAtFun_prodF]
        dsimp only [phiKAtFun]; rw [contract_aeratedLiftG, RiordanArray.mul_g, aeratedLiftG_mul,
          aeratedLiftG_subst_eq k (NeZero.ne k) D₂.g D₁.hasSubst_f])
    (funext fun j ↦ by
      rw [MultipleRiordanArray.mul_f, phiKAtFun_contractF, phiKAtFun_prodF]
      dsimp only [phiKAtFun]
      by_cases hj : j = i <;> simp [hj, RiordanArray.mul_f,
        aeratedLiftF_subst_eq k (NeZero.ne k) D₁.constantCoeff_f D₂.constantCoeff_f])

/-- Leading column generating series of `phiKAt k i D`. -/
@[simp] theorem phiKAt_g (k : ℕ) [NeZero k] (i : Fin k) (D : RiordanArray R) :
    (phiKAt k i D).g = aeratedLiftG k (NeZero.ne k) D.g := by rfl

/-- Multiplier series `(phiKAt k i D).f j`. -/
@[simp] theorem phiKAt_f (k : ℕ) [NeZero k] (i j : Fin k) (D : RiordanArray R) :
    (phiKAt k i D).f j = if j = i then aeratedLiftF k (NeZero.ne k) D.f else PowerSeries.X := by
  rfl

/-- Multiplier product `(phiKAt k i D).prodF` equals `aeratedLiftG k _ D.f`. -/
@[simp] theorem phiKAt_prodF (k : ℕ) [NeZero k] (i : Fin k) (D : RiordanArray R) :
    (phiKAt k i D).prodF = aeratedLiftG k (NeZero.ne k) D.f := phiKAtFun_prodF k i D

/-- Corollary 1 (`main.tex:283`): for every `k ≥ 1` and `i : Fin k`, `phiKAt k i` is injective. -/
theorem phiKAt_injective (k : ℕ) [NeZero k] (i : Fin k) :
    Function.Injective (phiKAt k i (R := R)) := fun D₁ D₂ h ↦
  RiordanArray.ext (aeratedLiftG_injective k (NeZero.ne k) (by simpa using congrArg (·.g) h))
    (aeratedLiftF_injOn k (NeZero.ne k) D₁.constantCoeff_f D₂.constantCoeff_f
      (by simpa using congrArg (fun E : MultipleRiordanArray R k ↦ E.f i) h))

/-- Membership characterization of `(phiKAt k i).range`. -/
theorem mem_range_phiKAt_iff (k : ℕ) [NeZero k] (i : Fin k) (E : MultipleRiordanArray R k) :
    E ∈ (phiKAt k i (R := R)).range ↔ ∀ j : Fin k, j ≠ i → E.f j = PowerSeries.X := by
  refine ⟨fun ⟨D, hD⟩ j hj ↦ by rw [← hD]; simp [hj], fun hE ↦ ⟨⟨E.contractG,
    PowerSeries.X * E.contractF i, by simp [E.isUnit_constantCoeff_g], by simp,
    by rw [coeff_succ_X_mul 0, coeff_zero_eq_constantCoeff_apply,
        MultipleRiordanArray.constantCoeff_contractF]; exact E.isUnit_coeff_one_f i⟩, ?_⟩⟩
  ext j
  · rw [phiKAt_g, aeratedLiftG_def, E.expand_contractG]
  · by_cases hj : j = i
    · subst hj; simp [aeratedLiftF_def, PowerSeries.aeratedShift_def, shift_X_mul,
        E.X_mul_expand_contractF j]
    · simp [hj, hE j hj]

/-- Corollary 1 (`main.tex:281`): `φ_k : RiordanArray R →* MultipleRiordanArray R k` sending
`(g, f)` to `(g(X ^ k), X, ..., X, f(X ^ k) / X ^ (k - 1))`. -/
noncomputable def phiK (k : ℕ) [NeZero k] : RiordanArray R →* MultipleRiordanArray R k :=
  phiKAt k ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩

/-- Unfolding formula for `phiK`. -/
theorem phiK_def (k : ℕ) [NeZero k] :
    phiK (R := R) k = phiKAt k ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩ := by rfl

/-- Leading column generating series of `phiK k D`. -/
@[simp] theorem phiK_g (k : ℕ) [NeZero k] (D : RiordanArray R) :
    (phiK k D).g = aeratedLiftG k (NeZero.ne k) D.g := by rfl

/-- Multiplier series `(phiK k D).f j`. -/
@[simp] theorem phiK_f (k : ℕ) [NeZero k] (j : Fin k) (D : RiordanArray R) :
    (phiK k D).f j = if j = ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩ then
      aeratedLiftF k (NeZero.ne k) D.f else PowerSeries.X := by rfl

/-- `phiK k` is injective for every `k ≥ 1` (`main.tex:283`). -/
theorem phiK_injective (k : ℕ) [NeZero k] : Function.Injective (phiK k (R := R)) :=
  phiKAt_injective k _

/-- Permuting the multipliers of `phiK k` by `σ` yields `phiKAt k (σ.symm _)` (`main.tex:283`). -/
theorem phiK_rearrange (k : ℕ) [NeZero k] (σ : Equiv.Perm (Fin k)) (D : RiordanArray R)
    (j : Fin k) : (phiK k D).f (σ j) =
      (phiKAt k (σ.symm ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩) D).f j := by
  simp [Equiv.eq_symm_apply]

/-- At `k = 2`, `phiK 2` coincides with `phi`. -/
theorem phiK_two_eq_phi : phiK (R := R) 2 = phi (R := R) := by
  ext D j <;> [rw [phiK_g, phi_g]; (fin_cases j <;> simp)]

/-- At `k = 2`, `phiKAt 2 1` coincides with `phi`. -/
theorem phiKAt_two_one_eq_phi : phiKAt (R := R) 2 1 = phi (R := R) := phiK_two_eq_phi

/-- Pairwise distinctness of the `k` ranges `(phiKAt k i).range` over `[Nontrivial R]`. -/
theorem phiKAt_range_pairwise_distinct [Nontrivial R] (k : ℕ) [NeZero k] :
    Pairwise fun i j : Fin k ↦ (phiKAt k i (R := R)).range ≠ (phiKAt k j (R := R)).range := by
  intro i j hij hEq
  let D₀ : RiordanArray R :=
    ⟨1, PowerSeries.X + PowerSeries.X ^ 2, by simp, by simp, by simp [coeff_X_pow]⟩
  have hX : aeratedLiftF k (NeZero.ne k) D₀.f = PowerSeries.X := by
    simpa using (mem_range_phiKAt_iff k j (phiKAt k i D₀)).mp (hEq ▸ ⟨D₀, rfl⟩) i hij
  have h1 := congrArg (fun p : R⟦X⟧ ↦ coeff 1 (contract k (shift p))) hX
  simp [D₀, PowerSeries.contract_one (NeZero.ne k)] at h1

omit [CommRing R] in
/-- Corollary 1 (`main.tex:283`): `k` isomorphic copies of `RiordanArray R` in `k`-Riordan. -/
theorem exists_k_copies_of_riordan_in_multipleRiordan (R : Type*) [CommRing R] [Nontrivial R]
    (k : ℕ) [NeZero k] :
    ∃ S : Finset (Subgroup (MultipleRiordanArray R k)),
      S.card = k ∧ ∀ H ∈ S, Nonempty (RiordanArray R ≃* H) := by
  classical
  refine ⟨Finset.univ.image fun i : Fin k ↦ (phiKAt k i (R := R)).range,
    by rw [Finset.card_image_of_injective _ fun i j hij ↦ by
        by_contra hne; exact phiKAt_range_pairwise_distinct (R := R) k hne hij,
      Finset.card_fin], fun H hH ↦ by
    rcases Finset.mem_image.mp hH with ⟨i, _, rfl⟩
    exact ⟨MonoidHom.ofInjective (phiKAt_injective (R := R) k i)⟩⟩

end Corollary1

/-! ### 5. Type-2 Monomorphism and Two Copies in the Double Riordan Group -/

section Type2Monomorphism

variable {R : Type*} [CommRing R]

/-- The type-2 monomorphism `ψ : RiordanArray R →* DoubleRiordanArray R` (`main.tex:272`). -/
noncomputable def psiType2 : RiordanArray R →* DoubleRiordanArray R := phiKAt 2 0

/-- Unfolding formula for `psiType2`. -/
theorem psiType2_def : psiType2 (R := R) = phiKAt 2 0 := by rfl

/-- At `k = 2`, `phiKAt 2 0` coincides with `psiType2`. -/
theorem phiKAt_two_zero_eq_psiType2 : phiKAt (R := R) 2 0 = psiType2 (R := R) := by rfl

/-- Leading column generating series of `psiType2 D`. -/
@[simp] theorem psiType2_g (D : RiordanArray R) :
    (psiType2 D).g = aeratedLiftG 2 two_ne_zero D.g := by rw [psiType2_def, phiKAt_g]

/-- First multiplier series `(psiType2 D).f 0` equals `aeratedLiftF 2 _ D.f`. -/
@[simp] theorem psiType2_f_zero (D : RiordanArray R) :
    (psiType2 D).f 0 = aeratedLiftF 2 two_ne_zero D.f := by simp [psiType2_def]

/-- Second multiplier series `(psiType2 D).f 1` equals `X`. -/
@[simp] theorem psiType2_f_one (D : RiordanArray R) : (psiType2 D).f 1 = PowerSeries.X := by
  simp [psiType2_def]

/-- Multiplier product `(psiType2 D).prodF` equals `aeratedLiftG 2 _ D.f`. -/
@[simp] theorem psiType2_prodF (D : RiordanArray R) :
    (psiType2 D).prodF = aeratedLiftG 2 two_ne_zero D.f := phiKAt_prodF 2 0 D

/-- The type-2 homomorphism `psiType2` is injective (`main.tex:272`). -/
theorem psiType2_injective : Function.Injective (psiType2 (R := R)) := phiKAt_injective 2 0

omit [CommRing R] in
/-- The type-2 almost Appell subgroup of `DoubleRiordanArray R` (`main.tex:274--277`). -/
noncomputable def type2AlmostAppellSubgroup (R : Type*) [CommRing R] :
    Subgroup (DoubleRiordanArray R) := (psiType2 (R := R)).range

/-- Definitional carrier formula for `type2AlmostAppellSubgroup R`. -/
theorem type2AlmostAppellSubgroup_def :
    type2AlmostAppellSubgroup R = (psiType2 (R := R)).range := by rfl

/-- Membership characterization for `type2AlmostAppellSubgroup R` (`main.tex:275`). -/
@[simp, grind =] theorem mem_type2AlmostAppellSubgroup_iff {D : DoubleRiordanArray R} :
    D ∈ type2AlmostAppellSubgroup R ↔ D.f 1 = PowerSeries.X := by
  rw [type2AlmostAppellSubgroup_def, psiType2_def, mem_range_phiKAt_iff]
  exact ⟨fun h ↦ h 1 (by decide), fun h j hj ↦ by fin_cases j <;> [exact absurd rfl hj; exact h]⟩

/-- Equivalence of descriptions of `type2AlmostAppellSubgroup R` (`main.tex:274--275`). -/
theorem type2AlmostAppellCarrier_eq_even_odd_X :
    (type2AlmostAppellSubgroup R : Set (DoubleRiordanArray R)) =
      {D : DoubleRiordanArray R | D.g.IsEven ∧ (D.f 0).IsOdd ∧ D.f 1 = PowerSeries.X} := by
  ext D; change D ∈ type2AlmostAppellSubgroup R ↔ _; rw [mem_type2AlmostAppellSubgroup_iff]
  exact ⟨fun h ↦ ⟨D.isEven_g, D.isOdd_f 0, h⟩, fun h ↦ h.2.2⟩

/-- Group isomorphism `RiordanArray R ≃* type2AlmostAppellSubgroup R` induced by `psiType2`. -/
noncomputable def riordanEquivType2AlmostAppell :
    RiordanArray R ≃* type2AlmostAppellSubgroup R := MonoidHom.ofInjective psiType2_injective

/-- Evaluation of `riordanEquivType2AlmostAppell`. -/
@[simp] theorem riordanEquivType2AlmostAppell_apply_coe (D : RiordanArray R) :
    (riordanEquivType2AlmostAppell D : DoubleRiordanArray R) = psiType2 D :=
  MonoidHom.ofInjective_apply psiType2_injective

/-- `DoubleRiordanArray.appellSubgroup R ≤ type2AlmostAppellSubgroup R`. -/
theorem doubleAppellSubgroup_le_type2AlmostAppellSubgroup :
    DoubleRiordanArray.appellSubgroup R ≤ type2AlmostAppellSubgroup R := fun _ h ↦
  mem_type2AlmostAppellSubgroup_iff.mpr (DoubleRiordanArray.mem_appellSubgroup.mp h).2

/-- Distinctness of `type1AlmostAppellSubgroup R` and `type2AlmostAppellSubgroup R`. -/
theorem type1_ne_type2_almostAppellSubgroup [Nontrivial R] :
    type1AlmostAppellSubgroup R ≠ type2AlmostAppellSubgroup R := by
  have hne : (phiKAt (R := R) 2 1).range ≠ (phiKAt (R := R) 2 0).range :=
    phiKAt_range_pairwise_distinct (R := R) 2 (by decide)
  rwa [phiKAt_two_one_eq_phi, phi_range_eq_type1AlmostAppellSubgroup,
    phiKAt_two_zero_eq_psiType2, ← type2AlmostAppellSubgroup_def] at hne

omit [CommRing R] in
/-- Over `[Nontrivial R]`, `DoubleRiordanArray R` has at least two copies of `RiordanArray R`. -/
theorem at_least_two_copies_of_riordan_in_doubleRiordan (R : Type*) [CommRing R] [Nontrivial R] :
    ∃ S : Finset (Subgroup (DoubleRiordanArray R)),
      2 ≤ S.card ∧ ∀ H ∈ S, Nonempty (RiordanArray R ≃* H) := by
  classical
  refine ⟨{type1AlmostAppellSubgroup R, type2AlmostAppellSubgroup R},
    by rw [Finset.card_pair (type1_ne_type2_almostAppellSubgroup (R := R))], fun H hH ↦ ?_⟩
  rcases Finset.mem_insert.mp hH with rfl | hH2
  · exact ⟨riordanEquivType1AlmostAppell⟩
  · rw [Finset.mem_singleton.mp hH2]; exact ⟨riordanEquivType2AlmostAppell⟩

end Type2Monomorphism

/-! ### 6. Non-Vacuity Witnesses over `ℤ` and `ℚ` -/

section Witnesses

/-- Concrete integer witness using Pascal's triangle `RiordanArray.pascal ℤ`. -/
theorem monomorphism_witness_int :
    let P := RiordanArray.pascal ℤ
    phi P ∈ type1AlmostAppellSubgroup ℤ ∧ phi P ∉ type2AlmostAppellSubgroup ℤ ∧
      phi P ∉ DoubleRiordanArray.appellSubgroup ℤ ∧
      psiType2 P ∈ type2AlmostAppellSubgroup ℤ ∧ phi P ≠ psiType2 P ∧
      phi (P⁻¹) = (phi P)⁻¹ ∧ (phi P).entry 4 2 = 2 ∧
      (∃ S : Finset (Subgroup (MultipleRiordanArray ℤ 3)),
        S.card = 3 ∧ ∀ H ∈ S, Nonempty (RiordanArray ℤ ≃* H)) := by
  intro P
  have hnot2 : phi P ∉ type2AlmostAppellSubgroup ℤ := by
    rw [mem_type2AlmostAppellSubgroup_iff, phi_f_one]; intro h
    have hc := congrArg (coeff 3) h
    rw [aeratedLiftF_def, PowerSeries.aeratedShift_def, coeff_succ_X_mul 2] at hc
    nth_rw 1 [show (2 : ℕ) = 2 * 1 from rfl] at hc
    rw [coeff_expand_mul, coeff_shift, RiordanArray.pascal_f, coeff_succ_X_mul 1,
      coeff_invOneSubX, coeff_X, ite_eq_right (by decide)] at hc; exact one_ne_zero hc
  have hentry : (phi P).entry 4 2 = 2 := by
    rw [MultipleRiordanArray.entry_def, MultipleRiordanArray.colGen_k, phi_g, phi_prodF,
      ← aeratedLiftG_mul, show (4 : ℕ) = 2 * 2 from rfl, coeff_aeratedLiftG_mul,
      RiordanArray.pascal_g, RiordanArray.pascal_f,
      show invOneSubX ℤ * (PowerSeries.X * invOneSubX ℤ) = PowerSeries.X * invOneSubX ℤ ^ 2
        by ring, invOneSubX_pow_succ, coeff_succ_X_mul 1, coeff_mk]; decide
  exact ⟨mem_type1AlmostAppellSubgroup_iff.mpr (phi_f_zero P), hnot2,
    fun h ↦ hnot2 (doubleAppellSubgroup_le_type2AlmostAppellSubgroup h),
    mem_type2AlmostAppellSubgroup_iff.mpr (psiType2_f_one P),
    fun h ↦ hnot2 (h ▸ mem_type2AlmostAppellSubgroup_iff.mpr (psiType2_f_one P)),
    map_inv phi P, hentry, exists_k_copies_of_riordan_in_multipleRiordan ℤ 3⟩

/-- Rational witness for `hbar_sq_eq_expand_inv_f` (`main.tex:228`) on Pascal's triangle. -/
theorem monomorphism_witness_rat :
    let P := RiordanArray.pascal ℚ
    let h : ℚ⟦X⟧ := PowerSeries.X * PowerSeries.posSqrt ((invOneSubX ℚ).expand 2 two_ne_zero)
    constantCoeff h = 0 ∧ ∃ hh₁ : IsUnit (coeff 1 h),
      h ^ 2 = aeratedLiftG 2 two_ne_zero P.f ∧
      (h.substInvOfIsUnit hh₁) ^ 2 = aeratedLiftG 2 two_ne_zero (P⁻¹).f ∧
      coeff 2 ((phi P)⁻¹).g = -1 ∧ coeff 3 (((phi P)⁻¹).f 1) = -1 := by
  intro P h
  have hh₀ : constantCoeff h = 0 := by simp [h]
  have hh₁ : IsUnit (coeff 1 h) := by simp [h, coeff_succ_X_mul]
  have hh₂ : h ^ 2 = aeratedLiftG 2 two_ne_zero P.f := by
    rw [show h ^ 2 = PowerSeries.X ^ 2 * PowerSeries.posSqrt
        ((invOneSubX ℚ).expand 2 two_ne_zero) ^ 2 by dsimp [h]; ring,
      PowerSeries.posSqrt_sq (by rw [PowerSeries.constantCoeff_expand, constantCoeff_invOneSubX]),
      aeratedLiftG_def, RiordanArray.pascal_f, map_mul, PowerSeries.expand_X]
  have hbar := hbar_sq_eq_expand_inv_f P.constantCoeff_f P.isUnit_coeff_one_f hh₀ hh₁ hh₂
  refine ⟨hh₀, hh₁, hh₂, by rwa [← RiordanArray.inv_f P] at hbar, ?_, ?_⟩
  · rw [← map_inv phi P, phi_g]; nth_rw 1 [show (2 : ℕ) = 2 * 1 from rfl]
    rw [coeff_aeratedLiftG_mul, RiordanArray.inv_pascal_g, coeff_mk]; norm_num
  · rw [← map_inv phi P, phi_f_one, aeratedLiftF_def, PowerSeries.aeratedShift_def,
      coeff_succ_X_mul 2]; nth_rw 1 [show (2 : ℕ) = 2 * 1 from rfl]
    rw [coeff_expand_mul, coeff_shift, RiordanArray.inv_pascal_f, coeff_succ_X_mul 1, coeff_mk]
    norm_num

end Witnesses

end Papers.arxiv_2410_10709
