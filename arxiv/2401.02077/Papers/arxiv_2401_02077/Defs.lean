module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Somphong Jitman, "Characterizations and Constructions of Linear Intersection Pairs of Cyclic
Codes over Finite Fields", arXiv:2401.02077 (v1, 2024), https://arxiv.org/abs/2401.02077v1.
Original paper copyright (c) 2024 Somphong Jitman, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import PaperLib.InformationTheory.Coding.CyclicCode
public import PaperLib.InformationTheory.Coding.LCD

import PaperLib.InformationTheory.Coding.CyclicIdempotent

/-!
# Linear Intersection Pairs and Generator Polynomials of Cyclic Codes

Formalization of Sections 2.1 and 2.2 of Somphong Jitman, *"Characterizations and Constructions
of Linear Intersection Pairs of Cyclic Codes over Finite Fields"* (`arXiv:2401.02077v1`).

## Main declarations

* `Papers.arxiv_2401_02077.IsLinearIntersectionPair`,
  `Papers.arxiv_2401_02077.isLinearIntersectionPair_iff`,
  `Papers.arxiv_2401_02077.isLinearIntersectionPair_comm`: predicate for a pair of linear codes
  of length `n` over a field `F` to intersect in dimension `ℓ`.
* `Papers.arxiv_2401_02077.isSelfOrthogonal_iff_isLinearIntersectionPair_euclideanDual`,
  `Papers.arxiv_2401_02077.isSelfDual_iff_isLinearIntersectionPair_euclideanDual`,
  `Papers.arxiv_2401_02077.isLCD_iff_isLinearIntersectionPair_zero`,
  `Papers.arxiv_2401_02077.finrank_hull_eq_iff_isLinearIntersectionPair`,
  `Papers.arxiv_2401_02077.isComplementaryPair_iff_isLinearIntersectionPair`: specializations to
  self-orthogonal, self-dual, linear complementary dual (LCD) codes, Euclidean hull dimension, and
  linear complementary pairs (LCPs).
* `Papers.arxiv_2401_02077.polyGcd`, `Papers.arxiv_2401_02077.polyLcm`: canonical monic
  greatest common divisor and least common multiple in `F[X]`.
* `Papers.arxiv_2401_02077.finrank_cyclicCodeOfGenPoly_eq_iff`,
  `Papers.arxiv_2401_02077.exists_monic_genPoly_of_isCyclicCode`: dimension–degree correspondence
  and unique monic generator polynomial for cyclic codes over a field.
* `Papers.arxiv_2401_02077.cyclicCodeOfGenPoly_inf`,
  `Papers.arxiv_2401_02077.cyclicCodeOfGenPoly_sup`: monic generator polynomials of the
  intersection `C₁ ⊓ C₂` (`polyLcm`) and sum `C₁ ⊔ C₂` (`polyGcd`) of two cyclic codes.

## Source correspondence

* `main.tex` (`arXiv:2401.02077v1`):
  * Section 2.1 (lines 120–135): `IsLinearIntersectionPair` and its specializations.
  * Section 2.2, Theorem 2.1 (`\label{genC}`, lines 146–148):
    `finrank_cyclicCodeOfGenPoly_eq_iff`.
  * Section 2.2, Theorem 2.2 (`\label{lcm}`, lines 157–161):
    `cyclicCodeOfGenPoly_inf`, `isCyclicCode_cyclicCodeOfGenPoly_inf`,
    `cyclicCodeOfGenPoly_sup`, `isCyclicCode_cyclicCodeOfGenPoly_sup`.

## Formalization Notes

None in Sections 2.1–2.2.
-/

@[expose] public section

open Polynomial

namespace Papers.arxiv_2401_02077

section LinearIntersectionPairs

variable {F : Type*} [Field F] {n : ℕ}

/-- Two linear codes `C` and `D` of length `n` over a field `F` form a **linear `ℓ`-intersection
pair** if their intersection `C ⊓ D` has dimension `ℓ` over `F`. -/
def IsLinearIntersectionPair (C D : TauCeti.LinearCode F (Fin n)) (ℓ : ℕ) : Prop :=
  Module.finrank F ↥(C ⊓ D) = ℓ

/-- Definitional unfolding of `IsLinearIntersectionPair`. -/
theorem isLinearIntersectionPair_def (C D : TauCeti.LinearCode F (Fin n)) (ℓ : ℕ) :
    IsLinearIntersectionPair C D ℓ ↔ Module.finrank F ↥(C ⊓ D) = ℓ := Iff.rfl

/-- Unfolding `IsLinearIntersectionPair` to `Module.finrank F ↥(C ⊓ D) = ℓ`. -/
@[simp, grind =]
theorem isLinearIntersectionPair_iff {C D : TauCeti.LinearCode F (Fin n)} {ℓ : ℕ} :
    IsLinearIntersectionPair C D ℓ ↔ Module.finrank F ↥(C ⊓ D) = ℓ := Iff.rfl

/-- Forming a linear `ℓ`-intersection pair is symmetric in `C` and `D`. -/
theorem isLinearIntersectionPair_comm {C D : TauCeti.LinearCode F (Fin n)} {ℓ : ℕ} :
    IsLinearIntersectionPair C D ℓ ↔ IsLinearIntersectionPair D C ℓ := by
  rw [isLinearIntersectionPair_iff, isLinearIntersectionPair_iff, inf_comm]

/-- If `C` and `D` form a linear `ℓ`-intersection pair, then `ℓ ≤ dim C`. -/
theorem isLinearIntersectionPair_le_left {C D : TauCeti.LinearCode F (Fin n)} {ℓ : ℕ}
    (h : IsLinearIntersectionPair C D ℓ) : ℓ ≤ Module.finrank F C := by
  rw [← h]
  exact Submodule.finrank_mono inf_le_left

/-- If `C` and `D` form a linear `ℓ`-intersection pair, then `ℓ ≤ dim D`. -/
theorem isLinearIntersectionPair_le_right {C D : TauCeti.LinearCode F (Fin n)} {ℓ : ℕ}
    (h : IsLinearIntersectionPair C D ℓ) : ℓ ≤ Module.finrank F D := by
  rw [← h]
  exact Submodule.finrank_mono inf_le_right

/-- If `C` and `D` form a linear `ℓ`-intersection pair of length `n`, then `ℓ ≤ n`. -/
theorem isLinearIntersectionPair_le_length {C D : TauCeti.LinearCode F (Fin n)} {ℓ : ℕ}
    (h : IsLinearIntersectionPair C D ℓ) : ℓ ≤ n := by
  calc ℓ = Module.finrank F ↥(C ⊓ D) := h.symm
    _ ≤ Module.finrank F (Fin n → F) := Submodule.finrank_le (C ⊓ D)
    _ = n := Module.finrank_fin_fun (R := F) (n := n)

/-- A linear code `C` is self-orthogonal if and only if `C` and `Submodule.euclideanDual C` form a
linear `(dim C)`-intersection pair. -/
theorem isSelfOrthogonal_iff_isLinearIntersectionPair_euclideanDual
    (C : TauCeti.LinearCode F (Fin n)) :
    Submodule.IsSelfOrthogonal C ↔
      IsLinearIntersectionPair C (Submodule.euclideanDual C) (Module.finrank F C) := by
  rw [Submodule.isSelfOrthogonal_iff_le, isLinearIntersectionPair_iff]
  constructor
  · intro hle
    rw [inf_eq_left.mpr hle]
  · intro hfin
    exact inf_eq_left.mp (Submodule.eq_of_le_of_finrank_eq inf_le_left hfin)

/-- A linear code `C` is self-dual if and only if `C` and `Submodule.euclideanDual C` form a
linear `(dim C)`-intersection pair and `2 * dim C = n`. -/
theorem isSelfDual_iff_isLinearIntersectionPair_euclideanDual
    (C : TauCeti.LinearCode F (Fin n)) :
    Submodule.IsSelfDual C ↔
      IsLinearIntersectionPair C (Submodule.euclideanDual C) (Module.finrank F C) ∧
        2 * Module.finrank F C = n := by
  rw [Submodule.isSelfDual_iff_isSelfOrthogonal_and_two_mul_finrank_eq,
    Fintype.card_fin, isSelfOrthogonal_iff_isLinearIntersectionPair_euclideanDual]

/-- A linear code `C` is linear complementary dual (LCD) if and only if `C` and
`Submodule.euclideanDual C` form a linear `0`-intersection pair. -/
theorem isLCD_iff_isLinearIntersectionPair_zero (C : TauCeti.LinearCode F (Fin n)) :
    Submodule.IsLCD C ↔ IsLinearIntersectionPair C (Submodule.euclideanDual C) 0 := by
  rw [Submodule.isLCD_iff_inf_eq_bot, isLinearIntersectionPair_iff, Submodule.finrank_eq_zero]

/-- The Euclidean hull `C ⊓ Submodule.euclideanDual C` has dimension `ℓ` if and only if `C` and
`Submodule.euclideanDual C` form a linear `ℓ`-intersection pair. -/
theorem finrank_hull_eq_iff_isLinearIntersectionPair (C : TauCeti.LinearCode F (Fin n)) (ℓ : ℕ) :
    Module.finrank F ↥(C ⊓ Submodule.euclideanDual C) = ℓ ↔
      IsLinearIntersectionPair C (Submodule.euclideanDual C) ℓ := Iff.rfl

/-- Two linear codes `C` and `D` of length `n` form a linear complementary pair (LCP), i.e.,
`C ⊓ D = ⊥` and `C ⊔ D = ⊤`, if and only if they form a linear `0`-intersection pair and
`dim C + dim D = n`. -/
theorem isComplementaryPair_iff_isLinearIntersectionPair
    (C D : TauCeti.LinearCode F (Fin n)) :
    (C ⊓ D = ⊥ ∧ C ⊔ D = ⊤) ↔
      (IsLinearIntersectionPair C D 0 ∧ Module.finrank F C + Module.finrank F D = n) := by
  rw [isLinearIntersectionPair_iff, Submodule.finrank_eq_zero]
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq C D
  have htop : Module.finrank F (⊤ : TauCeti.LinearCode F (Fin n)) = n := by
    rw [finrank_top, Module.finrank_fin_fun]
  constructor
  · rintro ⟨hinf, hsup⟩
    refine ⟨hinf, ?_⟩
    rw [hinf, hsup, finrank_bot, add_zero, htop] at hsum
    exact hsum.symm
  · rintro ⟨hinf, hdim⟩
    refine ⟨hinf, Submodule.eq_top_of_finrank_eq ?_⟩
    rw [hinf, finrank_bot, add_zero, hdim] at hsum
    rw [Module.finrank_fin_fun]
    exact hsum

end LinearIntersectionPairs

section PolyGcdLcm

variable {F : Type*} [Field F]

/-- Monic normalization of a polynomial in `F[X]` (`0 ↦ 0`, nonzero `p ↦ p * C p.leadingCoeff⁻¹`).
-/
noncomputable def makeMonic (p : F[X]) : F[X] :=
  let _ := Classical.decEq F
  if p = 0 then 0 else p * Polynomial.C p.leadingCoeff⁻¹

/-- Definitional unfolding of `makeMonic`. -/
theorem makeMonic_def (p : F[X]) :
    makeMonic p =
      let _ := Classical.decEq F
      if p = 0 then 0 else p * Polynomial.C p.leadingCoeff⁻¹ := rfl

/-- `makeMonic p` is associated to `p`. -/
theorem associated_makeMonic (p : F[X]) : Associated (makeMonic p) p := by
  classical
  by_cases hp : p = 0
  · simp [makeMonic, hp]
  · simp only [makeMonic, hp, ↓reduceIte]
    exact associated_mul_unit_left p _
      (Polynomial.isUnit_C.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr hp)).isUnit)

/-- `makeMonic p` is monic whenever `p ≠ 0`. -/
theorem monic_makeMonic {p : F[X]} (hp : p ≠ 0) : (makeMonic p).Monic := by
  classical
  simp only [makeMonic, hp, ↓reduceIte]
  exact monic_mul_leadingCoeff_inv hp

/-- `makeMonic p` has the same `natDegree` as `p`. -/
theorem natDegree_makeMonic (p : F[X]) : (makeMonic p).natDegree = p.natDegree :=
  natDegree_eq_of_degree_eq (degree_eq_degree_of_associated (associated_makeMonic p))

/-- Canonical monic greatest common divisor in `F[X]`. -/
noncomputable def polyGcd (f g : F[X]) : F[X] :=
  let _ := Classical.decEq F
  makeMonic (EuclideanDomain.gcd f g)

/-- Definitional unfolding of `polyGcd`. -/
theorem polyGcd_def (f g : F[X]) :
    polyGcd f g =
      let _ := Classical.decEq F
      makeMonic (EuclideanDomain.gcd f g) := rfl

/-- Canonical monic least common multiple in `F[X]`. -/
noncomputable def polyLcm (f g : F[X]) : F[X] :=
  let _ := Classical.decEq F
  makeMonic (EuclideanDomain.lcm f g)

/-- Definitional unfolding of `polyLcm`. -/
theorem polyLcm_def (f g : F[X]) :
    polyLcm f g =
      let _ := Classical.decEq F
      makeMonic (EuclideanDomain.lcm f g) := rfl

/-- `polyGcd f g` divides `f`. -/
theorem polyGcd_dvd_left (f g : F[X]) : polyGcd f g ∣ f := by
  classical
  exact (associated_makeMonic _).dvd.trans (EuclideanDomain.gcd_dvd_left f g)

/-- `polyGcd f g` divides `g`. -/
theorem polyGcd_dvd_right (f g : F[X]) : polyGcd f g ∣ g := by
  classical
  exact (associated_makeMonic _).dvd.trans (EuclideanDomain.gcd_dvd_right f g)

/-- Divisibility into `polyGcd f g`: `h ∣ polyGcd f g ↔ h ∣ f ∧ h ∣ g`. -/
@[simp]
theorem dvd_polyGcd_iff {f g h : F[X]} : h ∣ polyGcd f g ↔ h ∣ f ∧ h ∣ g := by
  classical
  rw [polyGcd, (associated_makeMonic _).dvd_iff_dvd_right]
  exact ⟨fun hd ↦ ⟨hd.trans (EuclideanDomain.gcd_dvd_left f g),
      hd.trans (EuclideanDomain.gcd_dvd_right f g)⟩,
    fun ⟨hf, hg⟩ ↦ EuclideanDomain.dvd_gcd hf hg⟩

/-- Bézout representation for `polyGcd f g`: there exist `a, b ∈ F[X]` such that
`polyGcd f g = f * a + g * b`. -/
theorem exists_bezout_polyGcd (f g : F[X]) : ∃ a b : F[X], polyGcd f g = f * a + g * b := by
  classical
  obtain ⟨u, hu⟩ := (associated_makeMonic (EuclideanDomain.gcd f g)).symm
  refine ⟨EuclideanDomain.gcdA f g * (u : F[X]), EuclideanDomain.gcdB f g * (u : F[X]), ?_⟩
  change makeMonic (EuclideanDomain.gcd f g) = _
  rw [← hu, EuclideanDomain.gcd_eq_gcd_ab f g]
  ring

/-- `f` divides `polyLcm f g`. -/
theorem dvd_polyLcm_left (f g : F[X]) : f ∣ polyLcm f g := by
  classical
  exact (EuclideanDomain.dvd_lcm_left f g).trans (associated_makeMonic _).symm.dvd

/-- `g` divides `polyLcm f g`. -/
theorem dvd_polyLcm_right (f g : F[X]) : g ∣ polyLcm f g := by
  classical
  exact (EuclideanDomain.dvd_lcm_right f g).trans (associated_makeMonic _).symm.dvd

/-- Divisibility out of `polyLcm f g`: `polyLcm f g ∣ h ↔ f ∣ h ∧ g ∣ h`. -/
@[simp]
theorem polyLcm_dvd_iff {f g h : F[X]} : polyLcm f g ∣ h ↔ f ∣ h ∧ g ∣ h := by
  classical
  rw [polyLcm, (associated_makeMonic _).dvd_iff_dvd_left]
  exact ⟨fun hd ↦ ⟨(EuclideanDomain.dvd_lcm_left f g).trans hd,
      (EuclideanDomain.dvd_lcm_right f g).trans hd⟩,
    fun ⟨hf, hg⟩ ↦ EuclideanDomain.lcm_dvd hf hg⟩

/-- `polyLcm f g` is nonzero whenever `f ≠ 0` and `g ≠ 0`. -/
theorem polyLcm_ne_zero {f g : F[X]} (hf : f ≠ 0) (hg : g ≠ 0) : polyLcm f g ≠ 0 := by
  classical
  have hprod : EuclideanDomain.gcd f g * EuclideanDomain.lcm f g = f * g :=
    EuclideanDomain.gcd_mul_lcm f g
  have hlcm_ne : EuclideanDomain.lcm f g ≠ 0 :=
    right_ne_zero_of_mul (hprod.symm ▸ mul_ne_zero hf hg)
  rw [polyLcm, (associated_makeMonic _).ne_zero_iff]
  exact hlcm_ne

/-- `polyLcm f g` is monic whenever `f ≠ 0` and `g ≠ 0`. -/
theorem monic_polyLcm {f g : F[X]} (hf : f ≠ 0) (hg : g ≠ 0) : (polyLcm f g).Monic := by
  classical
  have hprod : EuclideanDomain.gcd f g * EuclideanDomain.lcm f g = f * g :=
    EuclideanDomain.gcd_mul_lcm f g
  exact monic_makeMonic (right_ne_zero_of_mul (hprod.symm ▸ mul_ne_zero hf hg))

/-- `polyGcd f g` is nonzero whenever `f ≠ 0`. -/
theorem polyGcd_ne_zero_left {f : F[X]} (hf : f ≠ 0) (g : F[X]) : polyGcd f g ≠ 0 :=
  fun h ↦ hf (zero_dvd_iff.mp (h ▸ polyGcd_dvd_left f g))

/-- `polyGcd f g` is monic whenever `f ≠ 0`. -/
theorem monic_polyGcd_left {f : F[X]} (hf : f ≠ 0) (g : F[X]) : (polyGcd f g).Monic := by
  classical
  exact monic_makeMonic (fun h ↦ hf (EuclideanDomain.gcd_eq_zero_iff.mp h).1)

/-- Degree identity `(polyLcm f g).natDegree + (polyGcd f g).natDegree = f.natDegree + g.natDegree`
for nonzero polynomials `f, g ∈ F[X]`. -/
theorem natDegree_polyLcm_add_natDegree_polyGcd {f g : F[X]} (hf : f ≠ 0) (hg : g ≠ 0) :
    (polyLcm f g).natDegree + (polyGcd f g).natDegree = f.natDegree + g.natDegree := by
  classical
  have hprod : EuclideanDomain.gcd f g * EuclideanDomain.lcm f g = f * g :=
    EuclideanDomain.gcd_mul_lcm f g
  have hne_gcd : EuclideanDomain.gcd f g ≠ 0 :=
    left_ne_zero_of_mul (hprod.symm ▸ mul_ne_zero hf hg)
  have hne_lcm : EuclideanDomain.lcm f g ≠ 0 :=
    right_ne_zero_of_mul (hprod.symm ▸ mul_ne_zero hf hg)
  have hdeg := congrArg natDegree hprod
  rw [natDegree_mul hne_gcd hne_lcm, natDegree_mul hf hg] at hdeg
  rw [polyLcm, polyGcd, natDegree_makeMonic, natDegree_makeMonic]
  omega

/-- Degree upper bound `(polyLcm f g).natDegree ≤ f.natDegree + g.natDegree` for nonzero
polynomials `f, g ∈ F[X]`. -/
theorem natDegree_polyLcm_le {f g : F[X]} (hf : f ≠ 0) (hg : g ≠ 0) :
    (polyLcm f g).natDegree ≤ f.natDegree + g.natDegree := by
  have h := natDegree_polyLcm_add_natDegree_polyGcd hf hg
  omega

end PolyGcdLcm

section CyclicGeneratorPolynomials

variable {F : Type*} [Field F]

private lemma monic_X_pow_sub_one (n : ℕ) [NeZero n] : (X ^ n - 1 : F[X]).Monic := by
  simpa only [C_1] using monic_X_pow_sub_C (1 : F) (NeZero.ne n)

/-- Dimension–degree equivalence for cyclic codes: if `g ∣ X ^ n - 1` (`n ≠ 0`) and `k ≤ n`, then
`TauCeti.cyclicCodeOfGenPoly n g` has dimension `k` if and only if `g.natDegree = n - k`. -/
theorem finrank_cyclicCodeOfGenPoly_eq_iff {n : ℕ} [NeZero n] {g : F[X]}
    (hg : g ∣ X ^ n - 1) {k : ℕ} (hk : k ≤ n) :
    Module.finrank F (TauCeti.cyclicCodeOfGenPoly n g) = k ↔ g.natDegree = n - k := by
  have hdeg : g.natDegree ≤ n := TauCeti.natDegree_le_of_dvd_X_pow_sub_one hg
  rw [TauCeti.finrank_cyclicCodeOfGenPoly hg]
  omega

/-- Every cyclic code `C` of length `n ≠ 0` over a field `F` is generated by a unique monic
polynomial `g ∣ X ^ n - 1`. -/
theorem exists_monic_genPoly_of_isCyclicCode {n : ℕ} [NeZero n]
    {C : TauCeti.LinearCode F (Fin n)} (hC : TauCeti.IsCyclicCode C) :
    ∃! g : F[X], g.Monic ∧ g ∣ X ^ n - 1 ∧ C = TauCeti.cyclicCodeOfGenPoly n g := by
  let J := Ideal.span ({X ^ n - 1} : Set F[X])
  let φ := TauCeti.cyclicQuotLinearEquiv F n
  have hshift : ∀ f : F[X],
      φ.symm (Ideal.Quotient.mk J (X * f)) =
        TauCeti.cyclicShift F n (φ.symm (Ideal.Quotient.mk J f)) := by
    intro f
    apply φ.injective
    rw [φ.apply_symm_apply, TauCeti.cyclicQuotLinearEquiv_cyclicShift, φ.apply_symm_apply, map_mul]
  let I : Ideal F[X] :=
    { carrier := {f : F[X] | φ.symm (Ideal.Quotient.mk J f) ∈ C}
      add_mem' := fun {a b} ha hb ↦ by
        rw [Set.mem_ofPred_eq, map_add, map_add]
        exact C.add_mem ha hb
      zero_mem' := by simp
      smul_mem' := fun p {f} hf ↦ by
        rw [Set.mem_ofPred_eq] at hf ⊢
        change φ.symm (Ideal.Quotient.mk J (p * f)) ∈ C
        induction p using Polynomial.induction_on' with
        | add p₁ p₂ hp₁ hp₂ =>
          rw [add_mul, map_add, map_add]
          exact C.add_mem hp₁ hp₂
        | monomial m a =>
          rw [← C_mul_X_pow_eq_monomial]
          induction m with
          | zero =>
            rw [pow_zero, mul_one, ← smul_eq_C_mul]
            change φ.symm (a • Ideal.Quotient.mk J f) ∈ C
            rw [map_smul]
            exact C.smul_mem a hf
          | succ m ihm =>
            rw [show Polynomial.C a * X ^ (m + 1) * f = X * (Polynomial.C a * X ^ m * f) by ring,
              hshift]
            exact hC _ ihm }
  obtain ⟨g₀, hg₀⟩ := Submodule.IsPrincipal.principal I
  have hXn_mem : (X ^ n - 1 : F[X]) ∈ I := by
    change φ.symm (Ideal.Quotient.mk J (X ^ n - 1)) ∈ C
    have hmk : Ideal.Quotient.mk J (X ^ n - 1) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    rw [hmk, map_zero]
    exact C.zero_mem
  have hg₀_dvd : g₀ ∣ X ^ n - 1 := by
    rw [← Ideal.mem_span_singleton, ← Ideal.submodule_span_eq, ← hg₀]
    exact hXn_mem
  have hg₀_ne : g₀ ≠ 0 := TauCeti.ne_zero_of_dvd_X_pow_sub_one hg₀_dvd
  let u₀ : (F[X])ˣ :=
    (Polynomial.isUnit_C.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr hg₀_ne)).isUnit).unit
  let g : F[X] := g₀ * Polynomial.C g₀.leadingCoeff⁻¹
  have hg_monic : g.Monic := monic_mul_leadingCoeff_inv hg₀_ne
  have hg_dvd : g ∣ X ^ n - 1 := by
    obtain ⟨q, hq⟩ := hg₀_dvd
    refine ⟨q * Polynomial.C g₀.leadingCoeff, ?_⟩
    calc (X ^ n - 1 : F[X]) = g₀ * q := hq
      _ = g₀ * (Polynomial.C g₀.leadingCoeff⁻¹ * Polynomial.C g₀.leadingCoeff) * q := by
          rw [← Polynomial.C_mul, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hg₀_ne),
            Polynomial.C_1, mul_one]
      _ = g * (q * Polynomial.C g₀.leadingCoeff) := by ring
  have hI_eq : I = Ideal.span {g} := by
    rw [hg₀, Ideal.submodule_span_eq]
    exact Ideal.span_singleton_eq_span_singleton.mpr ⟨u₀, rfl⟩
  have hC_eq : C = TauCeti.cyclicCodeOfGenPoly n g := by
    ext v
    rw [TauCeti.mem_cyclicCodeOfGenPoly, ← Ideal.mem_span_singleton, ← hI_eq]
    change v ∈ C ↔ φ.symm (Ideal.Quotient.mk J (TauCeti.codewordToPoly v)) ∈ C
    have hv_eq : φ.symm (Ideal.Quotient.mk J (TauCeti.codewordToPoly v)) = v :=
      φ.symm_apply_apply v
    rw [hv_eq]
  have hdvd_of_eq : ∀ a b : F[X], a.Monic → a ∣ X ^ n - 1 → b ∣ X ^ n - 1 →
      TauCeti.cyclicCodeOfGenPoly n a = TauCeti.cyclicCodeOfGenPoly n b → b ∣ a := by
    intro a b ha_monic ha_dvd hb_dvd hab
    have ha_deg : a.natDegree ≤ n := TauCeti.natDegree_le_of_dvd_X_pow_sub_one ha_dvd
    by_cases hlt : a.natDegree < n
    · have ha_wdeg : a.degree < (n : WithBot ℕ) :=
        (Polynomial.natDegree_lt_iff_degree_lt ha_monic.ne_zero).mp hlt
      have hmem : TauCeti.polyToCodeword n a ∈ TauCeti.cyclicCodeOfGenPoly n a :=
        TauCeti.polyToCodeword_mem_cyclicCodeOfGenPoly_of_degree_lt ha_wdeg dvd_rfl
      rw [hab, TauCeti.mem_cyclicCodeOfGenPoly,
        TauCeti.codewordToPoly_polyToCodeword_of_degree_lt ha_wdeg] at hmem
      exact hmem
    · have ha_eq_deg : a.natDegree = n := by omega
      have hXn_monic := monic_X_pow_sub_one (F := F) n
      obtain ⟨u, hu⟩ := ha_dvd
      have hu_ne : u ≠ 0 := fun h ↦ hXn_monic.ne_zero (by simpa [h] using hu)
      have hu_deg : u.natDegree = 0 := by
        have hd := congrArg natDegree hu
        rw [← C_1, natDegree_X_pow_sub_C, natDegree_mul ha_monic.ne_zero hu_ne, ha_eq_deg] at hd
        omega
      have hu_lc : u.leadingCoeff = 1 := by
        have hlc := congrArg leadingCoeff hu
        rw [hXn_monic.leadingCoeff, leadingCoeff_mul, ha_monic.leadingCoeff, one_mul] at hlc
        exact hlc.symm
      have hu_one : u = 1 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hu_deg]
        simpa [Polynomial.leadingCoeff, hu_deg] using congrArg Polynomial.C hu_lc
      have ha_eq : a = X ^ n - 1 := by simpa [hu_one] using hu.symm
      rwa [ha_eq]
  refine ⟨g, ⟨hg_monic, hg_dvd, hC_eq⟩, ?_⟩
  rintro g' ⟨hg'_monic, hg'_dvd, hC'_eq⟩
  have hcode : TauCeti.cyclicCodeOfGenPoly n g' = TauCeti.cyclicCodeOfGenPoly n g :=
    hC'_eq.symm.trans hC_eq
  exact eq_of_monic_of_associated hg'_monic hg_monic
    (associated_of_dvd_dvd
      (hdvd_of_eq g g' hg_monic hg_dvd hg'_dvd hcode.symm)
      (hdvd_of_eq g' g hg'_monic hg'_dvd hg_dvd hcode))

/-- The intersection of two cyclic codes generated by `g₁` and `g₂` has monic generator polynomial
`polyLcm g₁ g₂`. -/
theorem cyclicCodeOfGenPoly_inf (n : ℕ) (g₁ g₂ : F[X]) :
    TauCeti.cyclicCodeOfGenPoly n g₁ ⊓ TauCeti.cyclicCodeOfGenPoly n g₂ =
      TauCeti.cyclicCodeOfGenPoly n (polyLcm g₁ g₂) := by
  ext v
  simp only [Submodule.mem_inf, TauCeti.mem_cyclicCodeOfGenPoly, polyLcm_dvd_iff]

/-- If `g₁ ∣ X ^ n - 1` and `g₂ ∣ X ^ n - 1` (`n ≠ 0`), then `polyLcm g₁ g₂` is a monic divisor
of `X ^ n - 1`. -/
theorem monic_and_dvd_polyLcm {n : ℕ} [NeZero n] {g₁ g₂ : F[X]}
    (hg₁ : g₁ ∣ X ^ n - 1) (hg₂ : g₂ ∣ X ^ n - 1) :
    (polyLcm g₁ g₂).Monic ∧ polyLcm g₁ g₂ ∣ X ^ n - 1 :=
  ⟨monic_polyLcm (TauCeti.ne_zero_of_dvd_X_pow_sub_one hg₁)
    (TauCeti.ne_zero_of_dvd_X_pow_sub_one hg₂), polyLcm_dvd_iff.mpr ⟨hg₁, hg₂⟩⟩

/-- The sum `C₁ ⊔ C₂` of two cyclic codes generated by divisors `g₁, g₂ ∣ X ^ n - 1` (`n ≠ 0`) has
monic generator polynomial `polyGcd g₁ g₂`. -/
theorem cyclicCodeOfGenPoly_sup {n : ℕ} [NeZero n] {g₁ g₂ : F[X]}
    (hg₁ : g₁ ∣ X ^ n - 1) (hg₂ : g₂ ∣ X ^ n - 1) :
    TauCeti.cyclicCodeOfGenPoly n g₁ ⊔ TauCeti.cyclicCodeOfGenPoly n g₂ =
      TauCeti.cyclicCodeOfGenPoly n (polyGcd g₁ g₂) := by
  refine le_antisymm
    (sup_le (TauCeti.cyclicCodeOfGenPoly_antitone (polyGcd_dvd_left g₁ g₂))
      (TauCeti.cyclicCodeOfGenPoly_antitone (polyGcd_dvd_right g₁ g₂)))
    fun v hv ↦ ?_
  rw [TauCeti.mem_cyclicCodeOfGenPoly] at hv
  obtain ⟨q, hq⟩ := hv
  obtain ⟨a, b, hbez⟩ := exists_bezout_polyGcd g₁ g₂
  set p₁ : F[X] := g₁ * a * q
  set p₂ : F[X] := g₂ * b * q
  let J := Ideal.span ({X ^ n - 1} : Set F[X])
  let φ := TauCeti.cyclicQuotLinearEquiv F n
  let v₁ : Fin n → F := φ.symm (Ideal.Quotient.mk J p₁)
  let v₂ : Fin n → F := φ.symm (Ideal.Quotient.mk J p₂)
  have hmem_of_dvd : ∀ {g p : F[X]}, g ∣ X ^ n - 1 → g ∣ p →
      φ.symm (Ideal.Quotient.mk J p) ∈ TauCeti.cyclicCodeOfGenPoly n g := by
    intro g p hg hp
    rw [TauCeti.cyclicQuotLinearEquiv_symm_apply_mk, TauCeti.mem_cyclicCodeOfGenPoly]
    have hXn_monic := monic_X_pow_sub_one (F := F) n
    have hXn_deg : (X ^ n - 1 : F[X]).degree = (n : WithBot ℕ) := by
      simpa only [C_1] using degree_X_pow_sub_C (NeZero.pos n) (1 : F)
    have hp_deg : (p %ₘ (X ^ n - 1)).degree < (n : WithBot ℕ) :=
      hXn_deg ▸ degree_modByMonic_lt p hXn_monic
    rw [TauCeti.codewordToPoly_polyToCodeword_of_degree_lt hp_deg, modByMonic_eq_sub_mul_div]
    exact dvd_sub hp (dvd_mul_of_dvd_left hg _)
  have hv₁ : v₁ ∈ TauCeti.cyclicCodeOfGenPoly n g₁ :=
    hmem_of_dvd hg₁ (dvd_mul_of_dvd_left (dvd_mul_right g₁ _) q)
  have hv₂ : v₂ ∈ TauCeti.cyclicCodeOfGenPoly n g₂ :=
    hmem_of_dvd hg₂ (dvd_mul_of_dvd_left (dvd_mul_right g₂ _) q)
  have hsum_eq : v₁ + v₂ = v := by
    apply φ.injective
    rw [map_add]
    dsimp only [v₁, v₂]
    rw [φ.apply_symm_apply, φ.apply_symm_apply, TauCeti.cyclicQuotLinearEquiv_apply, ← map_add,
      show p₁ + p₂ = polyGcd g₁ g₂ * q by rw [hbez]; ring, ← hq]
  rw [← hsum_eq]
  exact Submodule.add_mem _ (Submodule.mem_sup_left hv₁) (Submodule.mem_sup_right hv₂)

/-- If `g₁ ∣ X ^ n - 1` (`n ≠ 0`), then `polyGcd g₁ g₂` is a monic divisor of `X ^ n - 1`. -/
theorem monic_and_dvd_polyGcd {n : ℕ} [NeZero n] {g₁ : F[X]}
    (hg₁ : g₁ ∣ X ^ n - 1) (g₂ : F[X]) :
    (polyGcd g₁ g₂).Monic ∧ polyGcd g₁ g₂ ∣ X ^ n - 1 :=
  ⟨monic_polyGcd_left (TauCeti.ne_zero_of_dvd_X_pow_sub_one hg₁) g₂,
    dvd_trans (polyGcd_dvd_left g₁ g₂) hg₁⟩

/-- The intersection `C₁ ⊓ C₂` of two cyclic codes generated by divisors `g₁, g₂ ∣ X ^ n - 1`
(`n ≠ 0`) is a cyclic code. -/
theorem isCyclicCode_cyclicCodeOfGenPoly_inf {n : ℕ} [NeZero n] {g₁ g₂ : F[X]}
    (hg₁ : g₁ ∣ X ^ n - 1) (hg₂ : g₂ ∣ X ^ n - 1) :
    TauCeti.IsCyclicCode
      (TauCeti.cyclicCodeOfGenPoly n g₁ ⊓ TauCeti.cyclicCodeOfGenPoly n g₂) := by
  rw [cyclicCodeOfGenPoly_inf]
  exact TauCeti.isCyclicCode_cyclicCodeOfGenPoly (monic_and_dvd_polyLcm hg₁ hg₂).2

/-- The sum `C₁ ⊔ C₂` of two cyclic codes generated by divisors `g₁, g₂ ∣ X ^ n - 1` (`n ≠ 0`) is
a cyclic code. -/
theorem isCyclicCode_cyclicCodeOfGenPoly_sup {n : ℕ} [NeZero n] {g₁ g₂ : F[X]}
    (hg₁ : g₁ ∣ X ^ n - 1) (hg₂ : g₂ ∣ X ^ n - 1) :
    TauCeti.IsCyclicCode
      (TauCeti.cyclicCodeOfGenPoly n g₁ ⊔ TauCeti.cyclicCodeOfGenPoly n g₂) := by
  rw [cyclicCodeOfGenPoly_sup hg₁ hg₂]
  exact TauCeti.isCyclicCode_cyclicCodeOfGenPoly (monic_and_dvd_polyGcd hg₁ g₂).2

end CyclicGeneratorPolynomials

end Papers.arxiv_2401_02077
