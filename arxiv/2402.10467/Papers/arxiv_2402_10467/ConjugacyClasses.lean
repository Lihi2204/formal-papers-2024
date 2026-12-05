module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Namrata Arvind, Saikat Panja, "Character
   covering number of $\mathrm{PSL}_2 (q)$", arXiv:2402.10467v1, https://arxiv.org/abs/2402.10467v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.NormalForm
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.Determinant
public import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.FinTwo
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic
import TauCeti.Algebra.Group.Conj
import TauCeti.FieldTheory.Finite.Card
import TauCeti.FieldTheory.Finite.EulerCriterion
import TauCeti.FieldTheory.Finite.FrobeniusFixed
import TauCeti.GroupTheory.Index.Basic
import TauCeti.GroupTheory.SpecificGroups.Cyclic.PowMonoidHom
import TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Centralizer
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ClassSize
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.Card
import TauCeti.RingTheory.Norm.Quadratic

/-!
# Conjugacy Classes and Class Sizes of $\mathrm{PSL}_2(q)$

Formalizes the order of $\mathrm{PSL}_2(q)$, coherent quadratic-extension generators
$(\tau, \sigma, \tau_0)$, conjugacy-class representatives $I, N, N', S(a), T(b)$, and class sizes
across all prime-power regimes, proved under standard Lean axioms.

## Main declarations
* `QuadraticExt`, `ringChar_ne_two_iff_odd_card`, `natCard_psl_of_char_two`,
  `natCard_psl_of_char_ne_two`, `pslQuadGen`, `pslSplitGen`, `pslEllipticGen`, `slCompanion`,
  `pslRepI`, `pslRepN`, `pslRepNPrime`, `pslRepS`, `pslRepT`, and `det_literal_matrix_T_eq_neg_one`.

## Source correspondence
* `arXiv:2402.10467`, `prelim.tex` (Section 2, lines 2–96, Tables 2-1, 2-2, 2-3).
-/
public section
open scoped MatrixGroups
namespace Papers.arxiv_2402_10467
/-! ### Order of $\mathrm{PSL}_2(F)$ and index in $\mathrm{PGL}_2(F)$ -/
/-- Every finite field `F : Type` admits a quadratic field extension `E : Type`. -/
theorem exists_quadraticExtension (F : Type) [Field F] [Finite F] :
    ∃ (E : Type) (_ : Field E) (_ : Algebra F E), Algebra.IsQuadraticExtension F E := by
  have : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
  exact ⟨FiniteField.Extension F (ringChar F) 2, inferInstance, inferInstance,
    ⟨FiniteField.finrank_extension F (ringChar F) 2⟩⟩
/-- A chosen quadratic field extension of a finite field `F` in `Type`. -/
@[expose] noncomputable def QuadraticExt (F : Type) [Field F] [Finite F] : Type :=
  let _ : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
  FiniteField.Extension F (ringChar F) 2
/-- Field structure on the chosen quadratic extension `QuadraticExt F`. -/
noncomputable instance instFieldQuadraticExt (F : Type) [Field F] [Finite F] :
    Field (QuadraticExt F) :=
  let _ : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
  inferInstanceAs (Field (FiniteField.Extension F (ringChar F) 2))
/-- Finiteness of the chosen quadratic extension `QuadraticExt F`. -/
instance instFiniteQuadraticExt (F : Type) [Field F] [Finite F] :
    Finite (QuadraticExt F) :=
  let _ : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
  inferInstanceAs (Finite (FiniteField.Extension F (ringChar F) 2))
/-- `F`-algebra structure on the chosen quadratic extension `QuadraticExt F`. -/
noncomputable instance instAlgebraQuadraticExt (F : Type) [Field F] [Finite F] :
    Algebra F (QuadraticExt F) :=
  let _ : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
  inferInstanceAs (Algebra F (FiniteField.Extension F (ringChar F) 2))
/-- Degree-two quadratic-extension witness for `QuadraticExt F` over `F`. -/
instance instIsQuadraticExtensionQuadraticExt (F : Type) [Field F] [Finite F] :
    Algebra.IsQuadraticExtension F (QuadraticExt F) :=
  let _ : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
  ⟨FiniteField.finrank_extension F (ringChar F) 2⟩

/-- A finite field has characteristic `2` if and only if its cardinality is even. -/
theorem ringChar_eq_two_iff_even_card {F : Type*} [Field F] [Fintype F] :
    ringChar F = 2 ↔ Even (Fintype.card F) := by
  refine ⟨fun h => Nat.even_iff.mpr (FiniteField.even_card_of_char_two h), fun heven => ?_⟩
  by_contra hne
  have hodd : Fintype.card F % 2 = 1 := FiniteField.odd_card_of_char_ne_two hne
  rw [Nat.even_iff] at heven
  omega

/-- A finite field has characteristic different from `2` if and only if its cardinality is odd. -/
theorem ringChar_ne_two_iff_odd_card {F : Type*} [Field F] [Fintype F] :
    ringChar F ≠ 2 ↔ Odd (Fintype.card F) := by
  rw [Ne, ringChar_eq_two_iff_even_card, Nat.not_even_iff_odd]

/-- In characteristic `2`, the natural inclusion `PSL(2, F) →* PGL(2, F)` is surjective. -/
theorem toPGL_surjective_of_char_two {F : Type*} [Field F] [Finite F]
    (hchar : ringChar F = 2) :
    Function.Surjective (Matrix.ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := F)) := by
  let _ := Fintype.ofFinite F
  refine Matrix.ProjectiveSpecialLinearGroup.toPGL_surj_of_roots fun r => ?_
  obtain ⟨x, hx⟩ := FiniteField.isSquare_of_char_two hchar (r : F)
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact r.ne_zero (by simp [hx])
  exact ⟨Units.mk0 x hx0, Units.ext (by simp [Fintype.card_fin, sq, hx.symm])⟩

/-- In characteristic `2`, `PSL(2, F)` is isomorphic to `PGL(2, F)` via `toPGL`. -/
noncomputable def pslEquivPGLOfCharTwo (F : Type*) [Field F] [Finite F]
    (hchar : ringChar F = 2) : PSL(2, F) ≃* PGL(2, F) :=
  MulEquiv.ofBijective Matrix.ProjectiveSpecialLinearGroup.toPGL
    ⟨Matrix.ProjectiveSpecialLinearGroup.toPGL_injective, toPGL_surjective_of_char_two hchar⟩

/-- Applying `pslEquivPGLOfCharTwo` agrees with `Matrix.ProjectiveSpecialLinearGroup.toPGL`. -/
@[simp, grind =]
theorem pslEquivPGLOfCharTwo_apply {F : Type*} [Field F] [Finite F]
    (hchar : ringChar F = 2) (g : PSL(2, F)) :
    pslEquivPGLOfCharTwo F hchar g = Matrix.ProjectiveSpecialLinearGroup.toPGL g := by
  rw [pslEquivPGLOfCharTwo]
  rfl

/-- In characteristic `2`, the center of `SL(2, F)` is trivial, giving `SL(2, F) ≃* PSL(2, F)`. -/
noncomputable def slEquivPSLOfCharTwo (F : Type*) [Field F]
    (hchar : ringChar F = 2) : SL(2, F) ≃* PSL(2, F) := by
  refine MulEquiv.ofBijective (QuotientGroup.mk' (Subgroup.center SL(2, F)))
    ⟨?_, QuotientGroup.mk'_surjective _⟩
  rw [← MonoidHom.ker_eq_bot_iff, QuotientGroup.ker_mk']
  have htwo : (2 : F) = 0 := by
    simpa using (ringChar.spec F 2).mpr (hchar ▸ dvd_rfl)
  ext g
  simp only [Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one, Subgroup.mem_bot,
    or_iff_left_iff_imp]
  rintro rfl
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  · linear_combination -htwo
  · linear_combination -htwo

/-- Applying `slEquivPSLOfCharTwo` projects an element of `SL(2, F)` to `PSL(2, F)`. -/
@[simp, grind =]
theorem slEquivPSLOfCharTwo_apply {F : Type*} [Field F]
    (hchar : ringChar F = 2) (g : SL(2, F)) :
    slEquivPSLOfCharTwo F hchar g = (g : PSL(2, F)) := by
  rw [slEquivPSLOfCharTwo]
  rfl

/-- Order of `PSL(2, F)` in characteristic `2`: `|PSL(2, F)| = q^3 - q`. -/
theorem natCard_psl_of_char_two (F : Type*) [Field F] [Fintype F] (hchar : ringChar F = 2) :
    Nat.card PSL(2, F) = Fintype.card F ^ 3 - Fintype.card F := by
  rw [Nat.card_congr (pslEquivPGLOfCharTwo F hchar).toEquiv, TauCeti.natCard_PGL_fin_two]

/-- Order of `PSL(2, F)` when `#F` is even: `|PSL(2, F)| = q^3 - q`. -/
theorem natCard_psl_of_even_card (F : Type*) [Field F] [Fintype F]
    (heven : Even (Fintype.card F)) :
    Nat.card PSL(2, F) = Fintype.card F ^ 3 - Fintype.card F :=
  natCard_psl_of_char_two F (ringChar_eq_two_iff_even_card.mpr heven)

/-- The images of `PSL(2, F)` and `SL(2, F)` in `PGL(2, F)` coincide. -/
theorem range_psl_toPGL_eq_range_sl_toPGL (F : Type*) [CommRing F] :
    (Matrix.ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := F)).range =
      (Matrix.SpecialLinearGroup.toPGL (n := Fin 2) (R := F)).range := by
  ext x
  simp only [MonoidHom.mem_range]
  constructor
  · rintro ⟨g, rfl⟩
    induction g using QuotientGroup.induction_on with | H a => exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨a, rfl⟩

/-- In odd characteristic, the image of `SL(2, F)` in `PGL(2, F)` has index `2`. -/
theorem index_range_toPGL_of_char_ne_two (F : Type*) [Field F] [Finite F]
    (hchar : ringChar F ≠ 2) :
    (Matrix.SpecialLinearGroup.toPGL (n := Fin 2) (R := F)).range.index = 2 := by
  let _ := Fintype.ofFinite F
  rw [Subgroup.index_eq_card,
    Nat.card_congr (Matrix.ProjGenLinGroup.quotientRangeToPGLEquiv (n := Fin 2) (R := F)).toEquiv,
    ← Subgroup.index_eq_card, IsCyclic.index_powMonoidHom_range, Fintype.card_fin,
    Nat.card_units, Nat.card_eq_fintype_card]
  obtain ⟨k, hk⟩ := Nat.odd_iff.mpr (FiniteField.odd_card_of_char_ne_two hchar)
  rw [hk]
  exact Nat.gcd_eq_right ⟨k, by omega⟩

/-- In odd characteristic, the image of `PSL(2, F)` in `PGL(2, F)` has index `2`. -/
theorem index_range_psl_toPGL_of_char_ne_two (F : Type*) [Field F] [Finite F]
    (hchar : ringChar F ≠ 2) :
    (Matrix.ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := F)).range.index = 2 := by
  rw [range_psl_toPGL_eq_range_sl_toPGL]
  exact index_range_toPGL_of_char_ne_two F hchar

/-- Twice the order of `PSL(2, F)` in odd characteristic equals `q^3 - q`. -/
theorem two_mul_natCard_psl_of_char_ne_two (F : Type*) [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) :
    2 * Nat.card PSL(2, F) = Fintype.card F ^ 3 - Fintype.card F := by
  let H := (Matrix.ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := F)).range
  have hcardH : Nat.card H = Nat.card PSL(2, F) :=
    (Nat.card_congr
      (MonoidHom.ofInjective Matrix.ProjectiveSpecialLinearGroup.toPGL_injective).toEquiv).symm
  calc
    2 * Nat.card PSL(2, F) = H.index * Nat.card H := by
      rw [index_range_psl_toPGL_of_char_ne_two F hchar, hcardH]
    _ = Nat.card PGL(2, F) := H.index_mul_card
    _ = Fintype.card F ^ 3 - Fintype.card F := TauCeti.natCard_PGL_fin_two F

/-- Order of `PSL(2, F)` in odd characteristic: `|PSL(2, F)| = (q^3 - q) / 2`. -/
theorem natCard_psl_of_char_ne_two (F : Type*) [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) :
    Nat.card PSL(2, F) = (Fintype.card F ^ 3 - Fintype.card F) / 2 := by
  rw [← two_mul_natCard_psl_of_char_ne_two F hchar, Nat.mul_div_right _ two_pos]

/-- Order of `PSL(2, F)` when `#F` is odd: `|PSL(2, F)| = (q^3 - q) / 2`. -/
theorem natCard_psl_of_odd_card (F : Type*) [Field F] [Fintype F]
    (hodd : Odd (Fintype.card F)) :
    Nat.card PSL(2, F) = (Fintype.card F ^ 3 - Fintype.card F) / 2 :=
  natCard_psl_of_char_ne_two F (ringChar_ne_two_iff_odd_card.mpr hodd)

/-! ### Coherent multiplicative generators $(\tau, \sigma, \tau_0)$ -/

section Generators

/-- A quadratic extension `E` of a finite field `F` of cardinality `q` has cardinality `q ^ 2`. -/
theorem natCard_quad_ext (F : Type*) [Field F] [Fintype F] (E : Type*) [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] :
    Nat.card E = Fintype.card F ^ 2 := by
  rw [Module.natCard_eq_pow_finrank (K := F) (V := E),
    Algebra.IsQuadraticExtension.finrank_eq_two F E, Nat.card_eq_fintype_card]

/-- The unit group `Eˣ` of a quadratic extension `E/F` has cardinality `q ^ 2 - 1`. -/
theorem natCard_quad_units (F : Type*) [Field F] [Fintype F] (E : Type*) [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] :
    Nat.card Eˣ = Fintype.card F ^ 2 - 1 := by
  have : Finite E := Module.finite_of_finite F
  rw [Nat.card_units, natCard_quad_ext F E]

/-- Chosen cyclic generator `τ` of `Eˣ` for a quadratic extension `E` of a finite field `F`. -/
noncomputable def pslQuadGen (F : Type) [Field F] [Finite F] (E : Type*) [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] : Eˣ :=
  let _ : Finite E := Module.finite_of_finite F
  (IsCyclic.exists_ofOrder_eq_natCard (α := Eˣ)).choose

/-- The generator `pslQuadGen F E` has multiplicative order `q ^ 2 - 1` in `Eˣ`. -/
theorem orderOf_pslQuadGen (F : Type) [Field F] [Fintype F] (E : Type*) [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] :
    orderOf (pslQuadGen F E) = Fintype.card F ^ 2 - 1 := by
  have : Finite E := Module.finite_of_finite F
  rw [pslQuadGen, (IsCyclic.exists_ofOrder_eq_natCard (α := Eˣ)).choose_spec,
    natCard_quad_units F E]

/-- The powers of `pslQuadGen F E` exhaust the unit group `Eˣ`. -/
theorem zpowers_pslQuadGen (F : Type) [Field F] [Finite F] (E : Type*) [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] :
    Subgroup.zpowers (pslQuadGen F E) = ⊤ := by
  let _ := Fintype.ofFinite F
  have : Finite E := Module.finite_of_finite F
  refine Subgroup.eq_top_of_card_eq _ ?_
  rw [Nat.card_zpowers, orderOf_pslQuadGen, natCard_quad_units F E]

/-- Split-torus generator `σ := N_{E/F}(τ) ∈ Fˣ` coherently derived from `τ = pslQuadGen F E`. -/
noncomputable def pslSplitGen (F : Type) [Field F] [Finite F] (E : Type*) [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] : Fˣ :=
  TauCeti.Algebra.normUnits F (pslQuadGen F E)

/-- Unfolding lemma for `pslSplitGen`. -/
theorem pslSplitGen_def (F : Type) [Field F] [Finite F] (E : Type*) [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] :
    pslSplitGen F E = TauCeti.Algebra.normUnits F (pslQuadGen F E) := by
  rw [pslSplitGen]

private theorem algebraMap_norm_quad_eq_pow (F : Type*) [Field F] [Fintype F] (E : Type*)
    [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E] (x : E) :
    algebraMap F E (Algebra.norm F x) = x ^ (Fintype.card F + 1) := by
  have : Finite E := Module.finite_of_finite F
  rw [FiniteField.algebraMap_norm_eq_pow_sum F E x,
    Algebra.IsQuadraticExtension.finrank_eq_two F E, Nat.card_eq_fintype_card]
  simp [Finset.sum_range_succ, add_comm]

private theorem unitsMap_normUnits_quad_eq_pow (F : Type*) [Field F] [Fintype F] (E : Type*)
    [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E] (u : Eˣ) :
    Units.map (algebraMap F E : F →* E) (TauCeti.Algebra.normUnits F u) =
      u ^ (Fintype.card F + 1) := by
  apply Units.ext
  rw [Units.coe_map, MonoidHom.coe_ofClass, TauCeti.Algebra.coe_normUnits,
    algebraMap_norm_quad_eq_pow, Units.val_pow_eq_pow_val]

/-- Embedded in `Eˣ`, `pslSplitGen F E` equals `(pslQuadGen F E) ^ (q + 1)`. -/
theorem unitsMap_pslSplitGen (F : Type) [Field F] [Fintype F] (E : Type*) [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] :
    Units.map (algebraMap F E : F →* E) (pslSplitGen F E) =
      (pslQuadGen F E) ^ (Fintype.card F + 1) := by
  rw [pslSplitGen_def, unitsMap_normUnits_quad_eq_pow]

/-- Embedded in `E`, `pslSplitGen F E` equals `(pslQuadGen F E : E) ^ (q + 1)`. -/
theorem algebraMap_pslSplitGen (F : Type) [Field F] [Fintype F] (E : Type*) [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] :
    algebraMap F E (pslSplitGen F E : F) =
      (pslQuadGen F E : E) ^ (Fintype.card F + 1) := by
  simpa using congrArg Units.val (unitsMap_pslSplitGen F E)

private theorem card_sq_sub_one_eq_mul (q : ℕ) (hq : 1 ≤ q) :
    q ^ 2 - 1 = (q - 1) * (q + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  have h : (m + 1) ^ 2 = m * (m + 2) + 1 := by ring
  rw [h]
  simp

/-- The split generator `pslSplitGen F E` has multiplicative order `q - 1` in `Fˣ`. -/
theorem orderOf_pslSplitGen (F : Type) [Field F] [Fintype F] (E : Type*) [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] :
    orderOf (pslSplitGen F E) = Fintype.card F - 1 := by
  have : Finite E := Module.finite_of_finite F
  have hinj : Function.Injective (Units.map (algebraMap F E : F →* E)) :=
    Units.map_injective (algebraMap F E).injective
  rw [← orderOf_injective (Units.map (algebraMap F E : F →* E)) hinj (pslSplitGen F E),
    unitsMap_pslSplitGen, orderOf_pow, orderOf_pslQuadGen]
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  rw [card_sq_sub_one_eq_mul _ (by omega), Nat.gcd_eq_right (dvd_mul_left _ _),
    Nat.mul_div_cancel _ (by omega)]

/-- The powers of `pslSplitGen F E` exhaust the unit group `Fˣ`. -/
theorem zpowers_pslSplitGen (F : Type) [Field F] [Finite F] (E : Type*) [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] :
    Subgroup.zpowers (pslSplitGen F E) = ⊤ := by
  let _ := Fintype.ofFinite F
  refine Subgroup.eq_top_of_card_eq _ ?_
  rw [Nat.card_zpowers, orderOf_pslSplitGen F E, Nat.card_units, Nat.card_eq_fintype_card]

/-- The unit norm `TauCeti.Algebra.normUnits F : Eˣ →* Fˣ` is surjective for a quadratic
extension of a finite field. -/
theorem normUnits_surjective (F : Type) [Field F] [Finite F] (E : Type*) [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] :
    Function.Surjective (TauCeti.Algebra.normUnits F : Eˣ →* Fˣ) := by
  rw [← MonoidHom.range_eq_top]
  refine top_unique ?_
  rw [← zpowers_pslSplitGen F E, Subgroup.zpowers_le]
  exact ⟨pslQuadGen F E, (pslSplitGen_def F E).symm⟩

/-- In odd characteristic, `pslSplitGen F E` is not a square in `Fˣ`. -/
theorem not_isSquare_pslSplitGen (F : Type) [Field F] [Finite F] (E : Type*) [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] (hchar : ringChar F ≠ 2) :
    ¬ IsSquare (pslSplitGen F E) := by
  classical
  let _ := Fintype.ofFinite F
  rintro ⟨u, hu⟩
  have hodd : Odd (Fintype.card F) := ringChar_ne_two_iff_odd_card.mp hchar
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  obtain ⟨k, hk⟩ := hodd
  have hkpos : 0 < k := by omega
  have hpow : (pslSplitGen F E) ^ k = 1 := by
    rw [hu, ← sq, ← pow_mul, show 2 * k = Fintype.card F - 1 by omega,
      ← Fintype.card_units, pow_card_eq_one]
  have hdvd : orderOf (pslSplitGen F E) ∣ k := orderOf_dvd_of_pow_eq_one hpow
  rw [orderOf_pslSplitGen F E] at hdvd
  have hle : Fintype.card F - 1 ≤ k := Nat.le_of_dvd hkpos hdvd
  omega

/-- In odd characteristic, `(pslSplitGen F E : F)` is not a square in `F`. -/
theorem not_isSquare_val_pslSplitGen (F : Type) [Field F] [Finite F] (E : Type*) [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] (hchar : ringChar F ≠ 2) :
    ¬ IsSquare (pslSplitGen F E : F) := by
  rintro ⟨x, hx⟩
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact (pslSplitGen F E).ne_zero (by simp [hx])
  exact not_isSquare_pslSplitGen F E hchar ⟨Units.mk0 x hx0, Units.ext (by simp [hx])⟩

/-- Elliptic-torus generator `τ₀ := τ ^ (q - 1) ∈ Eˣ` coherently derived from `pslQuadGen F E`. -/
noncomputable def pslEllipticGen (F : Type) [Field F] [Finite F] (E : Type*) [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] : Eˣ :=
  (pslQuadGen F E) ^ (Nat.card F - 1)

/-- Unfolding lemma for `pslEllipticGen` in terms of `Fintype.card F`. -/
theorem pslEllipticGen_def (F : Type) [Field F] [Fintype F] (E : Type*) [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] :
    pslEllipticGen F E = (pslQuadGen F E) ^ (Fintype.card F - 1) := by
  rw [pslEllipticGen, Nat.card_eq_fintype_card]

/-- The elliptic generator `pslEllipticGen F E` has multiplicative order `q + 1` in `Eˣ`. -/
theorem orderOf_pslEllipticGen (F : Type) [Field F] [Fintype F]
    (E : Type*) [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E] :
    orderOf (pslEllipticGen F E) = Fintype.card F + 1 := by
  have : Finite E := Module.finite_of_finite F
  rw [pslEllipticGen_def, orderOf_pow, orderOf_pslQuadGen]
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  rw [card_sq_sub_one_eq_mul _ (by omega), Nat.gcd_eq_right (dvd_mul_right _ _),
    Nat.mul_div_cancel_left _ (by omega)]

/-- The elliptic generator `pslEllipticGen F E` has unit norm `1`. -/
@[simp]
theorem normUnits_pslEllipticGen (F : Type) [Field F] [Finite F] (E : Type*) [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] :
    TauCeti.Algebra.normUnits F (pslEllipticGen F E) = 1 := by
  let _ := Fintype.ofFinite F
  apply Units.ext
  apply (algebraMap F E).injective
  rw [TauCeti.Algebra.coe_normUnits, Units.val_one, map_one, algebraMap_norm_quad_eq_pow F E,
    ← Units.val_pow_eq_pow_val, Units.val_eq_one, pslEllipticGen_def, ← pow_mul,
    ← card_sq_sub_one_eq_mul _ Fintype.one_lt_card.le, ← orderOf_pslQuadGen F E,
    pow_orderOf_eq_one]

/-- The algebra norm of `(pslEllipticGen F E : E)` over `F` equals `1`. -/
@[simp]
theorem norm_pslEllipticGen (F : Type) [Field F] [Finite F] (E : Type*) [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] :
    Algebra.norm F (pslEllipticGen F E : E) = 1 := by
  have h := congrArg Units.val (normUnits_pslEllipticGen F E)
  rwa [TauCeti.Algebra.coe_normUnits, Units.val_one] at h

/-- Frobenius acts on `pslEllipticGen F E` by inversion: `τ₀ ^ q = τ₀⁻¹`. -/
theorem pslEllipticGen_pow_card (F : Type) [Field F] [Fintype F] (E : Type*) [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] :
    (pslEllipticGen F E) ^ Fintype.card F = (pslEllipticGen F E)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← pow_succ, ← orderOf_pslEllipticGen F E, pow_orderOf_eq_one]

/-- An integer power `τ₀ ^ b` lies in the base field `F` if and only if `(q + 1) ∣ 2 * b`. -/
theorem mem_range_algebraMap_pslEllipticGen_zpow_iff (F : Type) [Field F] [Fintype F]
    (E : Type*) [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E] (b : ℤ) :
    (((pslEllipticGen F E) ^ b : Eˣ) : E) ∈ Set.range (algebraMap F E) ↔
      ((Fintype.card F + 1 : ℕ) : ℤ) ∣ 2 * b := by
  rw [← TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap,
    ← Units.val_pow_eq_pow_val, Units.val_inj, ← zpow_natCast, ← zpow_mul, mul_comm b, zpow_mul,
    zpow_natCast, pslEllipticGen_pow_card, inv_zpow, ← zpow_neg, eq_comm,
    ← mul_inv_eq_one, ← zpow_neg, neg_neg, ← zpow_add, ← two_mul,
    ← orderOf_dvd_iff_zpow_eq_one, orderOf_pslEllipticGen]

/-- A natural-number power `τ₀ ^ b` lies in `F` if and only if `(q + 1) ∣ 2 * b`. -/
theorem mem_range_algebraMap_pslEllipticGen_pow_iff (F : Type) [Field F] [Fintype F]
    (E : Type*) [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E] (b : ℕ) :
    (((pslEllipticGen F E) ^ b : Eˣ) : E) ∈ Set.range (algebraMap F E) ↔
      Fintype.card F + 1 ∣ 2 * b := by
  simpa [← Int.natCast_dvd_natCast] using
    mem_range_algebraMap_pslEllipticGen_zpow_iff F E (b : ℤ)

/-- Whenever `(q + 1) ∤ 2 * b`, the power `(pslEllipticGen F E ^ b : E)` lies outside `F`. -/
theorem pslEllipticGen_zpow_notMem_range_algebraMap (F : Type) [Field F] [Fintype F]
    (E : Type*) [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E] {b : ℤ}
    (hb : ¬ (((Fintype.card F + 1 : ℕ) : ℤ) ∣ 2 * b)) :
    (((pslEllipticGen F E) ^ b : Eˣ) : E) ∉ Set.range (algebraMap F E) := by
  rwa [mem_range_algebraMap_pslEllipticGen_zpow_iff]

/-- Whenever `(q + 1) ∤ 2 * b` for `b : ℕ`, `(pslEllipticGen F E ^ b : E)` lies outside `F`. -/
theorem pslEllipticGen_pow_notMem_range_algebraMap (F : Type) [Field F] [Fintype F]
    (E : Type*) [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E] {b : ℕ}
    (hb : ¬ (Fintype.card F + 1 ∣ 2 * b)) :
    (((pslEllipticGen F E) ^ b : Eˣ) : E) ∉ Set.range (algebraMap F E) := by
  rwa [mem_range_algebraMap_pslEllipticGen_pow_iff]

/-- When `#F` is even and `(q + 1) ∤ b`, `(pslEllipticGen F E ^ b : E)` lies outside `F`. -/
theorem pslEllipticGen_zpow_notMem_range_of_even (F : Type) [Field F] [Fintype F]
    (E : Type*) [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    (heven : Even (Fintype.card F)) {b : ℤ}
    (hb : ¬ (((Fintype.card F + 1 : ℕ) : ℤ) ∣ b)) :
    (((pslEllipticGen F E) ^ b : Eˣ) : E) ∉ Set.range (algebraMap F E) := by
  refine pslEllipticGen_zpow_notMem_range_algebraMap F E fun hdvd => hb ?_
  obtain ⟨m, hm⟩ := heven
  have hcop : IsCoprime ((Fintype.card F + 1 : ℕ) : ℤ) 2 := by
    refine ⟨1, -(m : ℤ), ?_⟩
    push_cast [hm]
    ring
  exact hcop.dvd_of_dvd_mul_left hdvd

/-- When `#F` is even and `(q + 1) ∤ b` (`b : ℕ`), `(pslEllipticGen F E ^ b : E)` lies outside
`F`. -/
theorem pslEllipticGen_pow_notMem_range_of_even (F : Type) [Field F] [Fintype F]
    (E : Type*) [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    (heven : Even (Fintype.card F)) {b : ℕ} (hb : ¬ (Fintype.card F + 1 ∣ b)) :
    (((pslEllipticGen F E) ^ b : Eˣ) : E) ∉ Set.range (algebraMap F E) := by
  simpa using pslEllipticGen_zpow_notMem_range_of_even F E heven (b := (b : ℤ))
    (by exact_mod_cast hb)

/-- Elliptic trace parameter `Tr_{E/F}(τ₀ ^ b) ∈ F` for `b : ℤ`. -/
noncomputable def pslEllipticTrace (F : Type) [Field F] [Finite F] (E : Type*) [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] (b : ℤ) : F :=
  Algebra.trace F E (((pslEllipticGen F E) ^ b : Eˣ) : E)

/-- Unfolding lemma for `pslEllipticTrace`. -/
theorem pslEllipticTrace_def (F : Type) [Field F] [Finite F] (E : Type*) [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] (b : ℤ) :
    pslEllipticTrace F E b = Algebra.trace F E (((pslEllipticGen F E) ^ b : Eˣ) : E) := by
  rw [pslEllipticTrace]

/-- Embedded in `E`, `pslEllipticTrace F E b` equals `τ₀ ^ b + τ₀ ^ (b * q)`. -/
theorem algebraMap_pslEllipticTrace (F : Type) [Field F] [Fintype F] (E : Type*) [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] (b : ℤ) :
    algebraMap F E (pslEllipticTrace F E b) =
      (pslEllipticGen F E : E) ^ b + (pslEllipticGen F E : E) ^ (b * (Fintype.card F : ℤ)) := by
  have : Finite E := Module.finite_of_finite F
  rw [pslEllipticTrace_def, FiniteField.algebraMap_trace_eq_sum_pow,
    Algebra.IsQuadraticExtension.finrank_eq_two F E, Nat.card_eq_fintype_card,
    Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, pow_one,
    Units.val_zpow_eq_zpow_val, ← zpow_natCast, ← zpow_mul]

/-- Embedded in `E`, `pslEllipticTrace F E b` equals `τ₀ ^ b + τ₀ ^ (-b)`. -/
theorem algebraMap_pslEllipticTrace_eq_add_neg (F : Type) [Field F] [Finite F] (E : Type*)
    [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E] (b : ℤ) :
    algebraMap F E (pslEllipticTrace F E b) =
      (pslEllipticGen F E : E) ^ b + (pslEllipticGen F E : E) ^ (-b) := by
  let _ := Fintype.ofFinite F
  rw [algebraMap_pslEllipticTrace, mul_comm b, zpow_mul, zpow_natCast,
    ← Units.val_pow_eq_pow_val, pslEllipticGen_pow_card, Units.val_inv_eq_inv_val,
    inv_zpow, ← zpow_neg]

/-- The elliptic trace is even in `b`: `pslEllipticTrace F E (-b) = pslEllipticTrace F E b`. -/
@[simp]
theorem pslEllipticTrace_neg (F : Type) [Field F] [Finite F] (E : Type*) [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] (b : ℤ) :
    pslEllipticTrace F E (-b) = pslEllipticTrace F E b := by
  apply (algebraMap F E).injective
  rw [algebraMap_pslEllipticTrace_eq_add_neg, algebraMap_pslEllipticTrace_eq_add_neg, neg_neg,
    add_comm]

/-- For every `b : ℤ`, `τ₀ ^ b` is a root of `X ^ 2 - (pslEllipticTrace F E b) * X + 1 = 0`. -/
theorem pslEllipticGen_zpow_sq_sub_trace_mul_add_one (F : Type) [Field F] [Finite F]
    (E : Type*) [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E] (b : ℤ) :
    (((pslEllipticGen F E) ^ b : Eˣ) : E) ^ 2 -
      algebraMap F E (pslEllipticTrace F E b) * (((pslEllipticGen F E) ^ b : Eˣ) : E) + 1 =
      0 := by
  set u : Eˣ := (pslEllipticGen F E) ^ b
  have htr : algebraMap F E (pslEllipticTrace F E b) = (u : E) + ((u⁻¹ : Eˣ) : E) := by
    rw [algebraMap_pslEllipticTrace_eq_add_neg]
    simp [u, Units.val_zpow_eq_zpow_val, zpow_neg]
  rw [htr]
  have huinv : ((u⁻¹ : Eˣ) : E) * (u : E) = 1 := u.inv_mul
  linear_combination -huinv

end Generators

/-! ### Conjugacy class representatives in $\mathrm{PSL}_2(F)$ and torus bridge -/

section Representatives

/-- Diagonal homomorphism `u ↦ diag(u, u⁻¹)` from `Fˣ` into `SL(2, F)`. -/
def slDiag {F : Type*} [CommRing F] : Fˣ →* SL(2, F) where
  toFun u := ⟨Matrix.diagonal ![(u : F), ((u⁻¹ : Fˣ) : F)], by
    rw [Matrix.det_diagonal, Fin.prod_univ_two]
    exact u.mul_inv⟩
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' u v := by
    apply Subtype.ext
    change Matrix.diagonal ![(u * v : Fˣ).val, ((u * v : Fˣ)⁻¹).val] =
      Matrix.diagonal ![u.val, (u⁻¹).val] * Matrix.diagonal ![v.val, (v⁻¹).val]
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_comm]

/-- Underlying matrix of `slDiag u`. -/
@[simp, grind =]
theorem coe_slDiag {F : Type*} [CommRing F] (u : Fˣ) :
    (slDiag u : Matrix (Fin 2) (Fin 2) F) = Matrix.diagonal ![(u : F), ((u⁻¹ : Fˣ) : F)] := by
  rw [slDiag]
  rfl

/-- Inclusion of `slDiag u` into `GL (Fin 2) F` agrees with `TauCeti.diagGL ![u, u⁻¹]`. -/
@[simp, grind =]
theorem toGL_slDiag {F : Type*} [CommRing F] (u : Fˣ) :
    Matrix.SpecialLinearGroup.toGL (slDiag u) = TauCeti.diagGL ![u, u⁻¹] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coe_slDiag]

/-- Negating `slDiag u` in `SL(2, F)` equals `slDiag (-u)`. -/
theorem neg_slDiag {F : Type*} [CommRing F] (u : Fˣ) :
    -slDiag u = slDiag (-u) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coe_slDiag]

/-- Determinant-`1` companion matrix `Matrix.of ![![0, -1], ![1, t]]` in `SL(2, F)`. -/
def slCompanion {F : Type*} [CommRing F] (t : F) : SL(2, F) :=
  ⟨TauCeti.companionFinTwo t 1, TauCeti.det_companionFinTwo t 1⟩

/-- Underlying matrix of `slCompanion t`. -/
@[simp, grind =]
theorem coe_slCompanion {F : Type*} [CommRing F] (t : F) :
    (slCompanion t : Matrix (Fin 2) (Fin 2) F) = TauCeti.companionFinTwo t 1 := by
  rw [slCompanion]

/-- Entrywise formula `Matrix.of ![![0, -1], ![1, t]]` for `slCompanion t`. -/
theorem coe_slCompanion_eq_of {F : Type*} [CommRing F] (t : F) :
    (slCompanion t : Matrix (Fin 2) (Fin 2) F) = Matrix.of ![![0, -1], ![1, t]] :=
  TauCeti.companionFinTwo_def t 1

/-- Inclusion of `slCompanion t` into `GL (Fin 2) F` agrees with `TauCeti.companionGL t 1`. -/
@[simp, grind =]
theorem toGL_slCompanion {F : Type*} [Field F] (t : F) :
    Matrix.SpecialLinearGroup.toGL (slCompanion t) = TauCeti.companionGL t 1 := by
  apply Units.ext
  rw [Matrix.SpecialLinearGroup.coe_GL_coe_matrix, coe_slCompanion, TauCeti.coe_companionGL,
    Units.val_one]

/-- Identity conjugacy class representative `I = 1` in `PSL(2, F)`. -/
def pslRepI {F : Type*} [CommRing F] : PSL(2, F) := 1

/-- Unfolding lemma for `pslRepI`. -/
@[simp, grind =]
theorem pslRepI_def {F : Type*} [CommRing F] : (pslRepI : PSL(2, F)) = 1 := by
  rw [pslRepI]

/-- Standard unipotent conjugacy class representative `N` in `PSL(2, F)`. -/
def pslRepN {F : Type*} [CommRing F] : PSL(2, F) :=
  Matrix.ProjectiveSpecialLinearGroup.upperRightHom (1 : F)

/-- Unfolding lemma for `pslRepN`. -/
theorem pslRepN_def {F : Type*} [CommRing F] :
    (pslRepN : PSL(2, F)) = Matrix.ProjectiveSpecialLinearGroup.upperRightHom (1 : F) := by
  rw [pslRepN]

/-- Non-square unipotent conjugacy class representative `N'` in `PSL(2, F)`. -/
noncomputable def pslRepNPrime (F : Type) [Field F] [Finite F] (E : Type*) [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] : PSL(2, F) :=
  Matrix.ProjectiveSpecialLinearGroup.upperRightHom (pslSplitGen F E : F)

/-- Unfolding lemma for `pslRepNPrime`. -/
theorem pslRepNPrime_def (F : Type) [Field F] [Finite F] (E : Type*) [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] :
    pslRepNPrime F E = Matrix.ProjectiveSpecialLinearGroup.upperRightHom (pslSplitGen F E : F) := by
  rw [pslRepNPrime]

/-- Split semisimple lift `diag(σ^a, σ^(-a))` in `SL(2, F)`. -/
noncomputable def slRepS (F : Type) [Field F] [Finite F] (E : Type*) [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] (a : ℤ) : SL(2, F) :=
  slDiag ((pslSplitGen F E) ^ a)

/-- Split semisimple conjugacy class representative `S(a)` in `PSL(2, F)`. -/
noncomputable def pslRepS (F : Type) [Field F] [Finite F] (E : Type*) [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] (a : ℤ) : PSL(2, F) :=
  (slRepS F E a : PSL(2, F))

/-- Unfolding lemma for `pslRepS`. -/
theorem pslRepS_def (F : Type) [Field F] [Finite F] (E : Type*) [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] (a : ℤ) :
    pslRepS F E a = (slDiag ((pslSplitGen F E) ^ a) : PSL(2, F)) := by
  rw [pslRepS, slRepS]

/-- Elliptic companion-matrix lift `Matrix.of ![![0, -1], ![1, Tr(τ₀^b)]]` in `SL(2, F)`. -/
noncomputable def slRepT (F : Type) [Field F] [Finite F] (E : Type*) [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] (b : ℤ) : SL(2, F) :=
  slCompanion (pslEllipticTrace F E b)

/-- Unfolding lemma for `slRepT`. -/
theorem slRepT_def (F : Type) [Field F] [Finite F] (E : Type*) [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] (b : ℤ) :
    slRepT F E b = slCompanion (pslEllipticTrace F E b) := by
  rw [slRepT]

/-- Elliptic conjugacy class representative `T(b)` in `PSL(2, F)`. -/
noncomputable def pslRepT (F : Type) [Field F] [Finite F] (E : Type*) [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] (b : ℤ) : PSL(2, F) :=
  (slRepT F E b : PSL(2, F))

/-- Unfolding lemma for `pslRepT`. -/
theorem pslRepT_def (F : Type) [Field F] [Finite F] (E : Type*) [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] (b : ℤ) :
    pslRepT F E b = (slRepT F E b : PSL(2, F)) := by
  rw [pslRepT]

/-- `pslRepT F E b` is the class of `slCompanion (pslEllipticTrace F E b)`. -/
theorem pslRepT_eq_slCompanion (F : Type) [Field F] [Finite F] (E : Type*) [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] (b : ℤ) :
    pslRepT F E b = (slCompanion (pslEllipticTrace F E b) : PSL(2, F)) := by
  rw [pslRepT, slRepT]

/-- Image of `pslRepN` in `PGL(2, F)` equals `Matrix.ProjGenLinGroup.mk (TauCeti.jordanGL 1 1)`. -/
theorem toPGL_pslRepN {F : Type*} [Field F] :
    Matrix.ProjectiveSpecialLinearGroup.toPGL (pslRepN : PSL(2, F)) =
      Matrix.ProjGenLinGroup.mk (TauCeti.jordanGL (1 : Fˣ) (1 : F)) := by
  rw [pslRepN_def, Matrix.ProjectiveSpecialLinearGroup.upperRightHom_apply,
    Matrix.ProjectiveSpecialLinearGroup.toPGL_mk]
  congr 1
  apply Units.ext
  rw [Matrix.SpecialLinearGroup.coe_GL_coe_matrix, Matrix.SpecialLinearGroup.transvection_coe,
    TauCeti.coe_jordanGL]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Image of `pslRepS F E a` in `PGL(2, F)` is the class of `diag(σ^a, σ^(-a))`. -/
theorem toPGL_pslRepS (F : Type) [Field F] [Finite F] (E : Type*) [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] (a : ℤ) :
    Matrix.ProjectiveSpecialLinearGroup.toPGL (pslRepS F E a) =
      Matrix.ProjGenLinGroup.mk
        (TauCeti.diagGL ![(pslSplitGen F E) ^ a, (pslSplitGen F E) ^ (-a)]) := by
  rw [pslRepS_def, Matrix.ProjectiveSpecialLinearGroup.toPGL_mk, toGL_slDiag, zpow_neg]

/-- Any translation `upperRightHom ξ` by a nonzero square `ξ` is conjugate to `pslRepN` in
`PSL(2, F)`. -/
theorem isConj_upperRightHom_pslRepN {F : Type*} [Field F] {ξ : F}
    (hξ0 : ξ ≠ 0) (hξ : IsSquare ξ) :
    IsConj (Matrix.ProjectiveSpecialLinearGroup.upperRightHom ξ) (pslRepN : PSL(2, F)) := by
  obtain ⟨c, rfl⟩ := hξ
  have hc0 : c ≠ 0 := fun hc => hξ0 (by simp [hc])
  refine IsConj.symm (isConj_iff.mpr ⟨(slDiag (Units.mk0 c hc0) : PSL(2, F)), ?_⟩)
  rw [pslRepN_def,
    Matrix.ProjectiveSpecialLinearGroup.mk_mul_upperRightHom_mul_inv (slDiag (Units.mk0 c hc0))
      (by simp [coe_slDiag]) 1]
  simp [coe_slDiag, sq]

/-- Any translation `upperRightHom η` by a non-square `η : F` is conjugate to `pslRepNPrime F E`
in `PSL(2, F)`. -/
theorem isConj_upperRightHom_pslRepNPrime (F : Type) [Field F] [Finite F] (E : Type*)
    [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E] {η : F} (hη : ¬ IsSquare η) :
    IsConj (Matrix.ProjectiveSpecialLinearGroup.upperRightHom η) (pslRepNPrime F E) := by
  classical
  let _ := Fintype.ofFinite F
  have hη0 : η ≠ 0 := fun h => hη (h ▸ IsSquare.zero)
  have hchar : ringChar F ≠ 2 := fun h => hη (FiniteField.isSquare_of_char_two h η)
  set σ : F := (pslSplitGen F E : F)
  have hσ0 : σ ≠ 0 := (pslSplitGen F E).ne_zero
  have hσ : ¬ IsSquare σ := not_isSquare_val_pslSplitGen F E hchar
  have hqη : quadraticChar F η = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr hη
  have hqσ : quadraticChar F σ = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr hσ
  have hqinv : quadraticChar F σ⁻¹ = -1 := by
    have hmul : quadraticChar F σ * quadraticChar F σ⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hσ0, map_one]
    rw [hqσ] at hmul
    omega
  have hsq : IsSquare (η * σ⁻¹) := by
    rw [← quadraticChar_one_iff_isSquare (mul_ne_zero hη0 (inv_ne_zero hσ0)), map_mul, hqη,
      hqinv]
    norm_num
  obtain ⟨c, hc⟩ := hsq
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact mul_ne_zero hη0 (inv_ne_zero hσ0) (by simp [hc])
  have hηeq : c ^ 2 * σ = η := by
    rw [sq, ← hc, mul_assoc, inv_mul_cancel₀ hσ0, mul_one]
  refine IsConj.symm (isConj_iff.mpr ⟨(slDiag (Units.mk0 c hc0) : PSL(2, F)), ?_⟩)
  rw [pslRepNPrime_def,
    Matrix.ProjectiveSpecialLinearGroup.mk_mul_upperRightHom_mul_inv (slDiag (Units.mk0 c hc0))
      (by simp [coe_slDiag]) σ]
  simp [coe_slDiag, hηeq]

/-- When `#F ≡ 3 (mod 4)`, `pslRepN⁻¹` is conjugate to `pslRepNPrime F E` in `PSL(2, F)`. -/
theorem isConj_pslRepN_inv_pslRepNPrime_of_mod_four_eq_three (F : Type) [Field F] [Fintype F]
    (E : Type*) [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    (hq : Fintype.card F % 4 = 3) :
    IsConj (pslRepN : PSL(2, F))⁻¹ (pslRepNPrime F E) := by
  have hinv : (pslRepN : PSL(2, F))⁻¹ =
      Matrix.ProjectiveSpecialLinearGroup.upperRightHom (-1 : F) := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [pslRepN_def, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  rw [hinv]
  exact isConj_upperRightHom_pslRepNPrime F E
    (by rw [FiniteField.isSquare_neg_one_iff]; exact not_not.mpr hq)

/-- When `#F ≡ 1 (mod 4)`, `pslRepN⁻¹` is conjugate to `pslRepN` in `PSL(2, F)`. -/
theorem isConj_pslRepN_inv_pslRepN_of_mod_four_eq_one {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 4 = 1) :
    IsConj (pslRepN : PSL(2, F))⁻¹ (pslRepN : PSL(2, F)) := by
  have hinv : (pslRepN : PSL(2, F))⁻¹ =
      Matrix.ProjectiveSpecialLinearGroup.upperRightHom (-1 : F) := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [pslRepN_def, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  rw [hinv]
  exact isConj_upperRightHom_pslRepN (neg_ne_zero.mpr one_ne_zero)
    (FiniteField.isSquare_neg_one_iff.mpr (by omega))

/-- Whenever `τ₀ ^ b ∉ F`, `toGL (slRepT F E b)` is conjugate in `GL (Fin 2) F` to
`TauCeti.GL2NonSplitTorusHom F E (τ₀ ^ b)`. -/
theorem isConj_toGL_slRepT_gl2NonSplitTorusHom (F : Type) [Field F] [Finite F] (E : Type*)
    [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E] {b : ℤ}
    (hb : (((pslEllipticGen F E) ^ b : Eˣ) : E) ∉ Set.range (algebraMap F E)) :
    IsConj (Matrix.SpecialLinearGroup.toGL (slRepT F E b))
      (TauCeti.GL2NonSplitTorusHom F E ((pslEllipticGen F E) ^ b)) := by
  refine TauCeti.isConj_gl2NonSplitTorusHom_of_trace_of_det hb
    (t := pslEllipticTrace F E b) (d := 1) ?_ ?_ ?_
  · have hroot := pslEllipticGen_zpow_sq_sub_trace_mul_add_one F E b
    rw [map_one]
    linear_combination hroot
  · simp [slRepT]
  · simp [slRepT]

/-- Whenever `τ₀ ^ b ∉ F`, `toPGL (slRepT F E b)` is conjugate in `PGL(2, F)` to
`Matrix.ProjGenLinGroup.mk (TauCeti.GL2NonSplitTorusHom F E (τ₀ ^ b))`. -/
theorem isConj_toPGL_pslRepT_gl2NonSplitTorusHom (F : Type) [Field F] [Finite F] (E : Type*)
    [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E] {b : ℤ}
    (hb : (((pslEllipticGen F E) ^ b : Eˣ) : E) ∉ Set.range (algebraMap F E)) :
    IsConj (Matrix.ProjectiveSpecialLinearGroup.toPGL (pslRepT F E b))
      (Matrix.ProjGenLinGroup.mk
        (TauCeti.GL2NonSplitTorusHom F E ((pslEllipticGen F E) ^ b))) := by
  rw [pslRepT, Matrix.ProjectiveSpecialLinearGroup.toPGL_mk]
  exact Matrix.ProjGenLinGroup.mk.map_isConj (isConj_toGL_slRepT_gl2NonSplitTorusHom F E hb)

/-- In any field of characteristic other than `2`, the matrix `Matrix.of ![![0, 1], ![1, t]]`
has determinant `-1 ≠ 1`, whereas `Matrix.of ![![0, -1], ![1, t]]` has determinant `1` and
characteristic polynomial `X ^ 2 - C t * X + 1`. -/
theorem det_literal_matrix_T_eq_neg_one {F : Type*} [Field F] (hchar : ringChar F ≠ 2) (t : F) :
    (Matrix.of ![![(0 : F), 1], ![1, t]]).det = -1 ∧ (-1 : F) ≠ 1 ∧
      (Matrix.of ![![(0 : F), -1], ![1, t]]).det = 1 ∧
      (Matrix.of ![![(0 : F), -1], ![1, t]]).charpoly =
        Polynomial.X ^ 2 - Polynomial.C t * Polynomial.X + 1 := by
  refine ⟨by simp [Matrix.det_fin_two_of], Ring.neg_one_ne_one_of_char_ne_two hchar,
    by simp [Matrix.det_fin_two_of], ?_⟩
  rw [Matrix.charpoly_fin_two]
  simp [Matrix.trace_fin_two_of, Matrix.det_fin_two_of]

/-- In characteristic `2`, `-1 = 1`, so `Matrix.of ![![0, 1], ![1, t]]` has determinant `1`. -/
theorem det_literal_matrix_T_of_char_two {F : Type*} [Field F] (hchar : ringChar F = 2) (t : F) :
    (Matrix.of ![![(0 : F), 1], ![1, t]]).det = 1 := by
  have htwo : (2 : F) = 0 := by simpa using (ringChar.spec F 2).mpr (hchar ▸ dvd_rfl)
  rw [Matrix.det_fin_two_of]
  linear_combination -htwo

end Representatives

/-! ### Conjugacy invariants, centralizer counts, and class sizes -/

section InvariantsAndCentralizers

/-- Squared trace invariant `tr(A)^2` descended from `SL(2, F)` to `PSL(2, F)`. -/
def traceSq {F : Type*} [CommRing F] [NoZeroDivisors F] : PSL(2, F) → F :=
  Quotient.lift (fun A : SL(2, F) => (A : Matrix (Fin 2) (Fin 2) F).trace ^ 2)
    fun A B h => by
      have hAB : B = A ∨ B = -A :=
        Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff.mp (Quotient.sound h)
      rcases hAB with rfl | rfl
      · rfl
      · simp [Matrix.trace_neg]

/-- Value of `traceSq` on a representative `A : SL(2, F)`. -/
@[simp, grind =]
theorem traceSq_mk {F : Type*} [CommRing F] [NoZeroDivisors F] (A : SL(2, F)) :
    traceSq (A : PSL(2, F)) = (A : Matrix (Fin 2) (Fin 2) F).trace ^ 2 := by
  rw [traceSq]
  rfl

/-- `traceSq` is invariant under conjugation in `PSL(2, F)`. -/
theorem traceSq_eq_of_isConj {F : Type*} [CommRing F] [NoZeroDivisors F] {x y : PSL(2, F)}
    (hxy : IsConj x y) : traceSq x = traceSq y := by
  obtain ⟨c, hc⟩ := isConj_iff.mp hxy
  induction c using QuotientGroup.induction_on with | H C => ?_
  induction x using QuotientGroup.induction_on with | H A => ?_
  induction y using QuotientGroup.induction_on with | H B => ?_
  rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul] at hc
  have hAB : B = C * A * C⁻¹ ∨ B = -(C * A * C⁻¹) :=
    Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff.mp hc
  rw [traceSq_mk, traceSq_mk]
  have htr : ((C : Matrix (Fin 2) (Fin 2) F) * (A : Matrix (Fin 2) (Fin 2) F) *
      ((C⁻¹ : SL(2, F)) : Matrix (Fin 2) (Fin 2) F)).trace =
      (A : Matrix (Fin 2) (Fin 2) F).trace := by
    rw [Matrix.trace_mul_cycle, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]
  rcases hAB with rfl | rfl
  · rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, htr]
  · rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.trace_neg, neg_sq,
      Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, htr]

@[simp]
theorem traceSq_one {F : Type*} [CommRing F] [NoZeroDivisors F] :
    traceSq (1 : PSL(2, F)) = 4 := by
  rw [← QuotientGroup.mk_one, traceSq_mk, Matrix.SpecialLinearGroup.coe_one,
    Matrix.trace_one, Fintype.card_fin]
  norm_num

@[simp]
theorem traceSq_upperRightHom {F : Type*} [CommRing F] [NoZeroDivisors F] (x : F) :
    traceSq (Matrix.ProjectiveSpecialLinearGroup.upperRightHom x) = 4 := by
  rw [Matrix.ProjectiveSpecialLinearGroup.upperRightHom_apply, traceSq_mk,
    Matrix.SpecialLinearGroup.transvection_coe, ← Matrix.transvection, Matrix.trace_fin_two]
  simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply_eq, Matrix.single_apply]
  norm_num

@[simp]
theorem traceSq_pslRepS (F : Type) [Field F] [Finite F] (E : Type*) [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] (a : ℤ) :
    traceSq (pslRepS F E a) =
      (((pslSplitGen F E) ^ a : Fˣ) + ((pslSplitGen F E) ^ (-a) : Fˣ) : F) ^ 2 := by
  rw [pslRepS_def, traceSq_mk, coe_slDiag, Matrix.trace_diagonal, Fin.sum_univ_two, zpow_neg]
  simp

@[simp]
theorem traceSq_pslRepT (F : Type) [Field F] [Finite F] (E : Type*) [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] (b : ℤ) :
    traceSq (pslRepT F E b) = pslEllipticTrace F E b ^ 2 := by
  rw [pslRepT_eq_slCompanion, traceSq_mk, coe_slCompanion, TauCeti.trace_companionFinTwo]

/-- In `PSL(2, F)`, `1` is conjugate only to `1`. -/
theorem isConj_one_iff_eq_one {G : Type*} [Group G] {x : G} : IsConj (1 : G) x ↔ x = 1 :=
  ⟨fun h => isConj_one_left.mp h.symm, fun h => h ▸ IsConj.refl (1 : G)⟩

/-- If `x` is parabolic in `PSL(2, F)`, then `x ≠ 1` and `traceSq x = 4` (in fact `x` is not
conjugate to `1`). -/
theorem not_isConj_one_upperRightHom {F : Type*} [Field F] {x : F} (hx : x ≠ 0) :
    ¬ IsConj (1 : PSL(2, F)) (Matrix.ProjectiveSpecialLinearGroup.upperRightHom x) := by
  intro h
  have h1 := isConj_one_iff_eq_one.mp h
  have h0 : Matrix.ProjectiveSpecialLinearGroup.upperRightHom (0 : F) = (1 : PSL(2, F)) :=
    AddChar.map_zero_eq_one _
  exact hx (Matrix.ProjectiveSpecialLinearGroup.upperRightHom_injective (h1.trans h0.symm))

/-- In odd characteristic, `upperRightHom 1` (`N`) and `upperRightHom η` (`N'`, `¬ IsSquare η`)
are not conjugate in `PSL(2, F)`. -/
theorem not_isConj_pslRepN_upperRightHom {F : Type*} [Field F] (hchar : ringChar F ≠ 2) {η : F}
    (hη : ¬ IsSquare η) :
    ¬ IsConj (pslRepN : PSL(2, F)) (Matrix.ProjectiveSpecialLinearGroup.upperRightHom η) := by
  intro h
  obtain ⟨g, hg⟩ := isConj_iff.mp h
  induction g using QuotientGroup.induction_on with | H A => ?_
  rw [pslRepN_def, Matrix.ProjectiveSpecialLinearGroup.upperRightHom_apply,
    Matrix.ProjectiveSpecialLinearGroup.upperRightHom_apply, ← QuotientGroup.mk_inv,
    ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
    Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff] at hg
  have htwo : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
  have hη0 : η ≠ 0 := fun h0 => hη (h0 ▸ IsSquare.zero)
  rcases hg with hpos | hneg
  · have hm : (A : Matrix (Fin 2) (Fin 2) F) * Matrix.transvection (0 : Fin 2) 1 1 *
        ((A⁻¹ : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) = Matrix.transvection (0 : Fin 2) 1 η := by
      have h' := congrArg (fun M : SL(2, F) => (M : Matrix (Fin 2) (Fin 2) F)) hpos.symm
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
        Matrix.SpecialLinearGroup.transvection_coe, Matrix.SpecialLinearGroup.transvection_coe,
        ← Matrix.transvection, ← Matrix.transvection] at h'
      exact h'
    have hmul : Matrix.transvection (0 : Fin 2) 1 η * (A : Matrix (Fin 2) (Fin 2) F) =
        (A : Matrix (Fin 2) (Fin 2) F) * Matrix.transvection (0 : Fin 2) 1 1 := by
      calc
        Matrix.transvection (0 : Fin 2) 1 η * (A : Matrix (Fin 2) (Fin 2) F)
            = (A : Matrix (Fin 2) (Fin 2) F) * Matrix.transvection (0 : Fin 2) 1 1 *
                ((A⁻¹ : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) *
                (A : Matrix (Fin 2) (Fin 2) F) := by rw [hm]
        _ = (A : Matrix (Fin 2) (Fin 2) F) * Matrix.transvection (0 : Fin 2) 1 1 := by
            rw [Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul A⁻¹ A, inv_mul_cancel,
              Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one]
    have h00 := congrFun₂ hmul 0 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transvection, Matrix.add_apply,
      Matrix.one_apply, Matrix.single_apply, Fin.isValue, zero_ne_one, one_ne_zero, ↓reduceIte,
      false_and, true_and, add_zero, zero_add, mul_one, mul_zero] at h00
    have hA10 : A 1 0 = 0 := by
      have : η * A 1 0 = 0 := by linear_combination h00
      exact (mul_eq_zero.mp this).resolve_left hη0
    have hconj := Matrix.ProjectiveSpecialLinearGroup.mk_mul_upperRightHom_mul_inv A hA10 1
    have hconj' : (A : PSL(2, F)) * Matrix.ProjectiveSpecialLinearGroup.upperRightHom 1 *
        (A : PSL(2, F))⁻¹ = Matrix.ProjectiveSpecialLinearGroup.upperRightHom η := by
      rw [Matrix.ProjectiveSpecialLinearGroup.upperRightHom_apply,
        Matrix.ProjectiveSpecialLinearGroup.upperRightHom_apply, ← QuotientGroup.mk_inv,
        ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, hpos]
    have heq : A 0 0 ^ 2 * 1 = η :=
      Matrix.ProjectiveSpecialLinearGroup.upperRightHom_injective (hconj.symm.trans hconj')
    exact hη ⟨A 0 0, by simpa [sq] using heq.symm⟩
  · have hm : (A : Matrix (Fin 2) (Fin 2) F) * Matrix.transvection (0 : Fin 2) 1 1 *
        ((A⁻¹ : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) =
        -Matrix.transvection (0 : Fin 2) 1 η := by
      have hneg' : A * Matrix.SpecialLinearGroup.transvection (zero_ne_one' (Fin 2)) 1 * A⁻¹ =
          -Matrix.SpecialLinearGroup.transvection (zero_ne_one' (Fin 2)) η :=
        neg_eq_iff_eq_neg.mp hneg.symm
      have h' := congrArg (fun M : SL(2, F) => (M : Matrix (Fin 2) (Fin 2) F)) hneg'
      rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_mul,
        Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.transvection_coe,
        Matrix.SpecialLinearGroup.transvection_coe, ← Matrix.transvection,
        ← Matrix.transvection] at h'
      exact h'
    have hmul : -(Matrix.transvection (0 : Fin 2) 1 η * (A : Matrix (Fin 2) (Fin 2) F)) =
        (A : Matrix (Fin 2) (Fin 2) F) * Matrix.transvection (0 : Fin 2) 1 1 := by
      calc
        -(Matrix.transvection (0 : Fin 2) 1 η * (A : Matrix (Fin 2) (Fin 2) F))
            = -Matrix.transvection (0 : Fin 2) 1 η * (A : Matrix (Fin 2) (Fin 2) F) := by
              rw [Matrix.neg_mul]
        _ = (A : Matrix (Fin 2) (Fin 2) F) * Matrix.transvection (0 : Fin 2) 1 1 *
              ((A⁻¹ : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) *
              (A : Matrix (Fin 2) (Fin 2) F) := by rw [hm]
        _ = (A : Matrix (Fin 2) (Fin 2) F) * Matrix.transvection (0 : Fin 2) 1 1 := by
            rw [Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul A⁻¹ A, inv_mul_cancel,
              Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one]
    have h10 := congrFun₂ hmul 1 0
    have h00 := congrFun₂ hmul 0 0
    simp only [Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transvection,
      Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, Fin.isValue, zero_ne_one,
      one_ne_zero, ↓reduceIte, false_and, true_and, add_zero, mul_one, mul_zero] at h10
    simp only [Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transvection,
      Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, Fin.isValue, zero_ne_one,
      one_ne_zero, ↓reduceIte, false_and, true_and, add_zero, zero_add, mul_one, mul_zero] at h00
    have hA10 : A 1 0 = 0 := mul_left_cancel₀ htwo (by linear_combination -h10)
    have hA00 : A 0 0 = 0 := mul_left_cancel₀ htwo (by linear_combination -h00 - η * hA10)
    have hdet := A.fin_two_mul_sub_mul_eq_one
    rw [hA00, hA10] at hdet
    exact one_ne_zero (by linear_combination -hdet)

/-- In odd characteristic, `pslRepN` and `pslRepNPrime F E` are not conjugate in `PSL(2, F)`. -/
theorem not_isConj_pslRepN_pslRepNPrime (F : Type) [Field F] [Finite F] (E : Type*) [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] (hchar : ringChar F ≠ 2) :
    ¬ IsConj (pslRepN : PSL(2, F)) (pslRepNPrime F E) := by
  rw [pslRepNPrime_def]
  exact not_isConj_pslRepN_upperRightHom hchar (not_isSquare_val_pslSplitGen F E hchar)

private theorem add_inv_sq_sub_four {F : Type*} [Field F] (x : Fˣ) :
    ((x : F) + ((x⁻¹ : Fˣ) : F)) ^ 2 - 4 = ((x : F) - ((x⁻¹ : Fˣ) : F)) ^ 2 := by
  have hmul : (x : F) * ((x⁻¹ : Fˣ) : F) = 1 := x.mul_inv
  linear_combination 4 * hmul

private theorem add_inv_sq_eq_four_iff {F : Type*} [Field F] (x : Fˣ) :
    ((x : F) + ((x⁻¹ : Fˣ) : F)) ^ 2 = 4 ↔ x = 1 ∨ x = -1 := by
  constructor
  · intro h
    have hsq : ((x : F) - ((x⁻¹ : Fˣ) : F)) ^ 2 = 0 := by
      rw [← add_inv_sq_sub_four, h, sub_self]
    have heq : (x : F) = ((x⁻¹ : Fˣ) : F) := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hmul : (x : F) * (x : F) = 1 := by
      calc
        (x : F) * (x : F) = (x : F) * ((x⁻¹ : Fˣ) : F) := by rw [← heq]
        _ = 1 := x.mul_inv
    rcases mul_self_eq_one_iff.mp hmul with h1 | h1
    · exact Or.inl (Units.ext h1)
    · exact Or.inr (Units.ext h1)
  · rintro (rfl | rfl) <;> norm_num

private theorem add_inv_sq_eq_iff {F : Type*} [Field F] (x y : Fˣ) :
    ((x : F) + ((x⁻¹ : Fˣ) : F)) ^ 2 = ((y : F) + ((y⁻¹ : Fˣ) : F)) ^ 2 ↔
      x = y ∨ x = y⁻¹ ∨ x = -y ∨ x = -y⁻¹ := by
  constructor
  · intro h
    have hsq := sq_eq_sq_iff_eq_or_eq_neg.mp h
    rcases hsq with hpos | hneg
    · have hmul : ((x : F) - (y : F)) * ((x : F) - ((y⁻¹ : Fˣ) : F)) = 0 := by
        have hx : (x : F) * ((x⁻¹ : Fˣ) : F) = 1 := x.mul_inv
        have hy : (y : F) * ((y⁻¹ : Fˣ) : F) = 1 := y.mul_inv
        linear_combination (x : F) * hpos - hx + hy
      rcases mul_eq_zero.mp hmul with hxy | hxy
      · exact Or.inl (Units.ext (sub_eq_zero.mp hxy))
      · exact Or.inr (Or.inl (Units.ext (sub_eq_zero.mp hxy)))
    · have hmul : ((x : F) + (y : F)) * ((x : F) + ((y⁻¹ : Fˣ) : F)) = 0 := by
        have hx : (x : F) * ((x⁻¹ : Fˣ) : F) = 1 := x.mul_inv
        have hy : (y : F) * ((y⁻¹ : Fˣ) : F) = 1 := y.mul_inv
        linear_combination (x : F) * hneg - hx + hy
      rcases mul_eq_zero.mp hmul with hxy | hxy
      · exact Or.inr (Or.inr (Or.inl (Units.ext (eq_neg_of_add_eq_zero_left hxy))))
      · exact Or.inr (Or.inr (Or.inr (Units.ext (eq_neg_of_add_eq_zero_left hxy))))
  · rintro (rfl | rfl | rfl | rfl)
    · rfl
    · rw [inv_inv, add_comm]
    · have hnegy : ((-y : Fˣ) : F) = -(y : F) := Units.val_neg y
      have hneginv : (((-y : Fˣ)⁻¹ : Fˣ) : F) = -((y⁻¹ : Fˣ) : F) := by
        rw [inv_neg, Units.val_neg]
      rw [hnegy, hneginv]
      ring
    · have hnegy : ((-y⁻¹ : Fˣ) : F) = -((y⁻¹ : Fˣ) : F) := Units.val_neg y⁻¹
      have hneginv : (((-y⁻¹ : Fˣ)⁻¹ : Fˣ) : F) = -(y : F) := by
        rw [inv_neg, inv_inv, Units.val_neg]
      rw [hnegy, hneginv]
      ring

/-- Exact centralizer size of `upperRightHom c` (`c ≠ 0`) in `PSL(2, F)` is `#F`. -/
theorem natCard_centralizer_upperRightHom {F : Type*} [Field F] [Fintype F] {c : F}
    (hc : c ≠ 0) :
    Nat.card (Subgroup.centralizer {Matrix.ProjectiveSpecialLinearGroup.upperRightHom c}) =
      Fintype.card F := by
  let S := Subgroup.centralizer {Matrix.ProjectiveSpecialLinearGroup.upperRightHom c}
  let φ : F → S := fun x => ⟨Matrix.ProjectiveSpecialLinearGroup.upperRightHom x, by
    rw [Subgroup.mem_centralizer_singleton_iff]
    dsimp only [Commute, SemiconjBy]
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, add_comm]⟩
  have hbij : Function.Bijective φ := by
    refine ⟨fun x y hxy => Matrix.ProjectiveSpecialLinearGroup.upperRightHom_injective
      (congrArg Subtype.val hxy), fun ⟨g, hg⟩ => ?_⟩
    rw [Subgroup.mem_centralizer_singleton_iff] at hg
    dsimp only [Commute, SemiconjBy] at hg
    obtain ⟨x, hx⟩ := Matrix.ProjectiveSpecialLinearGroup.exists_eq_upperRightHom_of_commute hc hg
    exact ⟨x, Subtype.ext hx.symm⟩
  rw [← Nat.card_congr (Equiv.ofBijective φ hbij), Nat.card_eq_fintype_card]

private theorem ncard_carrier_mk_upperRightHom_of_char_two {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F = 2) {c : F} (hc : c ≠ 0) :
    (ConjClasses.mk (Matrix.ProjectiveSpecialLinearGroup.upperRightHom c)).carrier.ncard =
      Fintype.card F ^ 2 - 1 := by
  rw [ConjClasses.ncard_carrier_mk]
  refine TauCeti.index_eq_of_natCard_eq_mul Fintype.card_pos
    (natCard_centralizer_upperRightHom hc) ?_
  rw [natCard_psl_of_char_two F hchar]
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hq3 : Fintype.card F ≤ Fintype.card F ^ 3 := by
    have : 1 ≤ Fintype.card F ^ 2 := Nat.one_le_pow 2 _ (by omega)
    nlinarith
  have hq2 : 1 ≤ Fintype.card F ^ 2 := Nat.one_le_pow 2 _ (by omega)
  zify [hq3, hq2]
  ring

private theorem ncard_carrier_mk_upperRightHom_of_char_ne_two {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) {c : F} (hc : c ≠ 0) :
    (ConjClasses.mk (Matrix.ProjectiveSpecialLinearGroup.upperRightHom c)).carrier.ncard =
      (Fintype.card F ^ 2 - 1) / 2 := by
  rw [ConjClasses.ncard_carrier_mk]
  refine TauCeti.index_eq_of_natCard_eq_mul Fintype.card_pos
    (natCard_centralizer_upperRightHom hc) ?_
  rw [natCard_psl_of_char_ne_two F hchar]
  have hodd : Odd (Fintype.card F) := ringChar_ne_two_iff_odd_card.mp hchar
  have hdvd : 2 ∣ Fintype.card F ^ 2 - 1 := by
    obtain ⟨k, hk⟩ := hodd
    have h1 : (2 * k + 1) ^ 2 - 1 = 2 * (2 * k ^ 2 + 2 * k) := by
      have : (2 * k + 1) ^ 2 = 2 * (2 * k ^ 2 + 2 * k) + 1 := by ring
      omega
    rw [hk, h1]
    exact dvd_mul_right _ _
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hq3 : Fintype.card F ≤ Fintype.card F ^ 3 := by
    have : 1 ≤ Fintype.card F ^ 2 := Nat.one_le_pow 2 _ (by omega)
    nlinarith
  have hq2 : 1 ≤ Fintype.card F ^ 2 := Nat.one_le_pow 2 _ (by omega)
  have hmul : 2 * (Fintype.card F * ((Fintype.card F ^ 2 - 1) / 2)) =
      Fintype.card F ^ 3 - Fintype.card F := by
    calc
      2 * (Fintype.card F * ((Fintype.card F ^ 2 - 1) / 2)) =
          Fintype.card F * (2 * ((Fintype.card F ^ 2 - 1) / 2)) := by ring
      _ = Fintype.card F * (Fintype.card F ^ 2 - 1) := by rw [Nat.mul_div_cancel' hdvd]
      _ = Fintype.card F ^ 3 - Fintype.card F := by zify [hq3, hq2]; ring
  rw [← hmul, Nat.mul_div_right _ two_pos]

/-- Class size of `pslRepN` in `PSL(2, F)` when `ringChar F = 2` is `q ^ 2 - 1`. -/
theorem ncard_carrier_pslRepN_of_char_two {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F = 2) :
    (ConjClasses.mk (pslRepN : PSL(2, F))).carrier.ncard = Fintype.card F ^ 2 - 1 := by
  rw [pslRepN_def]
  exact ncard_carrier_mk_upperRightHom_of_char_two hchar one_ne_zero

/-- Class size of `pslRepN` in `PSL(2, F)` when `ringChar F ≠ 2` is `(q ^ 2 - 1) / 2`. -/
theorem ncard_carrier_pslRepN_of_char_ne_two {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) :
    (ConjClasses.mk (pslRepN : PSL(2, F))).carrier.ncard = (Fintype.card F ^ 2 - 1) / 2 := by
  rw [pslRepN_def]
  exact ncard_carrier_mk_upperRightHom_of_char_ne_two hchar one_ne_zero

/-- Class size of `pslRepNPrime F E` in `PSL(2, F)` when `ringChar F ≠ 2` is `(q ^ 2 - 1) / 2`. -/
theorem ncard_carrier_pslRepNPrime_of_char_ne_two (F : Type) [Field F] [Fintype F] (E : Type*)
    [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E] (hchar : ringChar F ≠ 2) :
    (ConjClasses.mk (pslRepNPrime F E)).carrier.ncard = (Fintype.card F ^ 2 - 1) / 2 := by
  rw [pslRepNPrime_def]
  exact ncard_carrier_mk_upperRightHom_of_char_ne_two hchar (pslSplitGen F E).ne_zero

private def slAntiDiag {F : Type*} [Field F] (v : Fˣ) : SL(2, F) :=
  ⟨Matrix.of ![![(0 : F), -((v⁻¹ : Fˣ) : F)], ![(v : F), 0]], by
    rw [Matrix.det_fin_two_of]; simp⟩

private theorem coe_slAntiDiag {F : Type*} [Field F] (v : Fˣ) :
    (slAntiDiag v : Matrix (Fin 2) (Fin 2) F) =
      Matrix.of ![![(0 : F), -((v⁻¹ : Fˣ) : F)], ![(v : F), 0]] := rfl

private theorem neg_slAntiDiag {F : Type*} [Field F] (v : Fˣ) :
    -slAntiDiag v = slAntiDiag (-v) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [coe_slAntiDiag]

private theorem slAntiDiag_mul_slDiag {F : Type*} [Field F] (v u : Fˣ) :
    slAntiDiag v * slDiag u = slDiag u⁻¹ * slAntiDiag v := by
  ext i j
  simp only [Matrix.SpecialLinearGroup.coe_mul, coe_slAntiDiag, coe_slDiag,
    Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [mul_comm]

private theorem eq_slDiag_of_commute_slDiag {F : Type*} [Field F] {u : Fˣ} (hu : u ≠ u⁻¹)
    {A : SL(2, F)} (hA : A * slDiag u = slDiag u * A) :
    ∃ v : Fˣ, A = slDiag v := by
  have hm := congrArg (fun M : SL(2, F) => (M : Matrix (Fin 2) (Fin 2) F)) hA
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, coe_slDiag] at hm
  have hne : (u : F) - ((u⁻¹ : Fˣ) : F) ≠ 0 :=
    sub_ne_zero.mpr (fun h => hu (Units.ext h))
  have h01 := congrFun₂ hm 0 1
  have h10 := congrFun₂ hm 1 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, Fin.isValue, zero_ne_one,
    one_ne_zero, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero,
    zero_add] at h01 h10
  have hA01 : A 0 1 = 0 :=
    (mul_eq_zero.mp (by linear_combination -h01)).resolve_right hne
  have hA10 : A 1 0 = 0 :=
    (mul_eq_zero.mp (by linear_combination h10)).resolve_right hne
  have hdet := A.fin_two_mul_sub_mul_eq_one
  rw [hA01, hA10, mul_zero, sub_zero] at hdet
  have hA00_ne : A 0 0 ≠ 0 := fun h0 => one_ne_zero (by linear_combination -hdet + h0 * A 1 1)
  refine ⟨Units.mk0 (A 0 0) hA00_ne, ?_⟩
  have hA11 : A 1 1 = ((Units.mk0 (A 0 0) hA00_ne)⁻¹ : Fˣ).val := by
    have hinv : A 0 0 * ((Units.mk0 (A 0 0) hA00_ne)⁻¹ : Fˣ).val = 1 := by
      simpa [Units.val_mk0] using (Units.mk0 (A 0 0) hA00_ne).mul_inv
    exact mul_left_cancel₀ hA00_ne (by linear_combination hdet - hinv)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coe_slDiag, hA01, hA10, hA11]

private theorem eq_slAntiDiag_of_antiCommute_slDiag {F : Type*} [Field F] {u : Fˣ}
    (hchar : ringChar F ≠ 2) {A : SL(2, F)} (hA : A * slDiag u = -(slDiag u * A)) :
    u = -u⁻¹ ∧ ∃ v : Fˣ, A = slAntiDiag v := by
  have hm := congrArg (fun M : SL(2, F) => (M : Matrix (Fin 2) (Fin 2) F)) hA
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_neg,
    Matrix.SpecialLinearGroup.coe_mul, coe_slDiag] at hm
  have h00 := congrFun₂ hm 0 0
  have h11 := congrFun₂ hm 1 1
  have h10 := congrFun₂ hm 1 0
  simp only [Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply,
    Fin.isValue, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, zero_ne_one, one_ne_zero,
    mul_zero, add_zero, zero_add] at h00 h11 h10
  have htwo : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
  have hA00 : A 0 0 = 0 := mul_left_cancel₀ (mul_ne_zero htwo u.ne_zero) (by linear_combination h00)
  have hA11 : A 1 1 = 0 :=
    mul_left_cancel₀ (mul_ne_zero htwo u⁻¹.ne_zero) (by linear_combination h11)
  have hdet := A.fin_two_mul_sub_mul_eq_one
  rw [hA00, hA11, zero_mul, zero_sub] at hdet
  have hA10_ne : A 1 0 ≠ 0 := fun h0 => by
    rw [h0, mul_zero, neg_zero] at hdet; exact one_ne_zero hdet.symm
  have hA01 : A 0 1 = -(((Units.mk0 (A 1 0) hA10_ne)⁻¹ : Fˣ) : F) := by
    have hinv : A 1 0 * ((Units.mk0 (A 1 0) hA10_ne)⁻¹ : Fˣ).val = 1 := by
      simpa [Units.val_mk0] using (Units.mk0 (A 1 0) hA10_ne).mul_inv
    exact mul_right_cancel₀ hA10_ne (by linear_combination -hdet + hinv)
  have hu_neg : (u : F) = -((u⁻¹ : Fˣ) : F) :=
    eq_neg_of_add_eq_zero_left
      ((mul_eq_zero.mp (by linear_combination h10)).resolve_left hA10_ne)
  refine ⟨Units.ext hu_neg, Units.mk0 (A 1 0) hA10_ne, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coe_slAntiDiag, hA00, hA11, hA01]

private theorem slDiag_injective {F : Type*} [CommRing F] :
    Function.Injective (slDiag (F := F)) := by
  intro u v huv
  have h00 := congrArg (fun M : SL(2, F) => (M : Matrix (Fin 2) (Fin 2) F) 0 0) huv
  simp only [coe_slDiag, Matrix.diagonal_apply_eq] at h00
  exact Units.ext h00

private theorem slDiag_ne_slAntiDiag {F : Type*} [Field F] (u v : Fˣ) :
    slDiag u ≠ slAntiDiag v := by
  intro h
  have h00 := congrArg (fun M : SL(2, F) => (M : Matrix (Fin 2) (Fin 2) F) 0 0) h
  simp only [coe_slDiag, Matrix.diagonal_apply_eq, coe_slAntiDiag, Matrix.of_apply,
    Matrix.cons_val_zero] at h00
  exact u.ne_zero h00

private theorem mem_centralizer_slDiag_iff {F : Type*} [Field F] {u : Fˣ} (A : SL(2, F)) :
    (A : PSL(2, F)) ∈ Subgroup.centralizer {(slDiag u : PSL(2, F))} ↔
      A * slDiag u = slDiag u * A ∨ A * slDiag u = -(slDiag u * A) := by
  rw [Subgroup.mem_centralizer_singleton_iff]
  dsimp only [Commute, SemiconjBy]
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
    Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff]
  constructor
  · rintro (h | h)
    · exact Or.inl h.symm
    · exact Or.inr (by rw [h, neg_neg])
  · rintro (h | h)
    · exact Or.inl h.symm
    · exact Or.inr (by rw [h, neg_neg])

private theorem natCard_centralizer_slDiag_even {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F = 2) {u : Fˣ} (hu : u ≠ u⁻¹) :
    Nat.card (Subgroup.centralizer {(slDiag u : PSL(2, F))}) = Fintype.card F - 1 := by
  let S := Subgroup.centralizer {(slDiag u : PSL(2, F))}
  let φ : Fˣ → S := fun v => ⟨(slDiag v : PSL(2, F)), by
    rw [Subgroup.mem_centralizer_singleton_iff]
    dsimp only [Commute, SemiconjBy]
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, ← map_mul, ← map_mul, mul_comm v u]⟩
  have hinj : Function.Injective φ := by
    intro v w hvw
    have hmk : (slDiag v : PSL(2, F)) = (slDiag w : PSL(2, F)) := congrArg Subtype.val hvw
    rcases Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff.mp hmk with h | h
    · exact slDiag_injective h.symm
    · rw [neg_slDiag] at h
      have hvw' : w = -v := slDiag_injective h
      have htwo : (2 : F) = 0 := by simpa using (ringChar.spec F 2).mpr (hchar ▸ dvd_rfl)
      have hneg1 : (-1 : F) = 1 := neg_eq_iff_add_eq_zero.mpr (by linear_combination htwo)
      rw [hvw']
      ext
      rw [Units.val_neg, show -(v : F) = (v : F) * (-1) by ring, hneg1, mul_one]
  have hsurj : Function.Surjective φ := by
    rintro ⟨g, hg⟩
    induction g using QuotientGroup.induction_on with | H A => ?_
    rw [mem_centralizer_slDiag_iff] at hg
    have hA : A * slDiag u = slDiag u * A := by
      rcases hg with h | h
      · exact h
      · have htwo : (2 : F) = 0 := by simpa using (ringChar.spec F 2).mpr (hchar ▸ dvd_rfl)
        have hneg (M : SL(2, F)) : -M = M := by
          ext i j; simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply]
          linear_combination -(M i j) * htwo
        rw [hneg] at h
        exact h
    obtain ⟨v, rfl⟩ := eq_slDiag_of_commute_slDiag hu hA
    exact ⟨v, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective φ ⟨hinj, hsurj⟩), Nat.card_units,
    Nat.card_eq_fintype_card]

private theorem slDiag_mk_eq_one_iff {F : Type*} [Field F] (v : Fˣ) :
    (slDiag v : PSL(2, F)) = 1 ↔ v = 1 ∨ v = -1 := by
  rw [← QuotientGroup.mk_one, Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff,
    ← map_one (slDiag (F := F))]
  constructor
  · rintro (h | h)
    · exact Or.inl (slDiag_injective h.symm)
    · rw [neg_slDiag] at h
      have h' : v = -1 := by
        have h1 : (1 : Fˣ) = -v := slDiag_injective h
        rw [← neg_eq_iff_eq_neg] at h1
        exact h1.symm
      exact Or.inr h'
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · right
      rw [neg_slDiag]
      exact congrArg slDiag (neg_neg 1).symm

private theorem ker_slDiagHom {F : Type*} [Field F] {S : Subgroup PSL(2, F)}
    (f : Fˣ →* S) (hf : ∀ v : Fˣ, (f v : PSL(2, F)) = slDiag v) :
    f.ker = Subgroup.zpowers (-1 : Fˣ) := by
  ext v
  simp only [MonoidHom.mem_ker, Subtype.ext_iff, OneMemClass.coe_one, hf,
    slDiag_mk_eq_one_iff, Subgroup.mem_zpowers_iff]
  have hsq : (-1 : Fˣ) ^ (2 : ℤ) = 1 := by simp
  constructor
  · rintro (rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
  · rintro ⟨n, rfl⟩
    rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · left; rw [← two_mul, zpow_mul, hsq, one_zpow]
    · right; rw [zpow_add, zpow_mul, hsq, one_zpow, zpow_one, one_mul]

private theorem natCard_units_quot_zpowers_neg_one {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) :
    Nat.card (Fˣ ⧸ Subgroup.zpowers (-1 : Fˣ)) = (Fintype.card F - 1) / 2 := by
  have hneg1 : (-1 : Fˣ) ≠ 1 := fun h =>
    Ring.neg_one_ne_one_of_char_ne_two hchar (congrArg Units.val h)
  have hord : orderOf (-1 : Fˣ) = 2 := orderOf_eq_prime_iff.mpr ⟨by simp, hneg1⟩
  have hcardK : Nat.card (Subgroup.zpowers (-1 : Fˣ)) = 2 := by rw [Nat.card_zpowers, hord]
  have hmul : 2 * Nat.card (Fˣ ⧸ Subgroup.zpowers (-1 : Fˣ)) = Fintype.card F - 1 := by
    calc
      2 * Nat.card (Fˣ ⧸ Subgroup.zpowers (-1 : Fˣ)) =
          Nat.card (Subgroup.zpowers (-1 : Fˣ)) * (Subgroup.zpowers (-1 : Fˣ)).index := by
        rw [hcardK, Subgroup.index_eq_card]
      _ = Nat.card Fˣ := Subgroup.card_mul_index _
      _ = Fintype.card F - 1 := by rw [Nat.card_units, Nat.card_eq_fintype_card]
  rw [← hmul, Nat.mul_div_right _ two_pos]

private theorem natCard_centralizer_slDiag_odd_ne {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) {u : Fˣ} (hu : u ≠ u⁻¹) (hu2 : u ≠ -u⁻¹) :
    Nat.card (Subgroup.centralizer {(slDiag u : PSL(2, F))}) = (Fintype.card F - 1) / 2 := by
  let S := Subgroup.centralizer {(slDiag u : PSL(2, F))}
  let f : Fˣ →* S := {
    toFun := fun v => ⟨(slDiag v : PSL(2, F)), by
      rw [Subgroup.mem_centralizer_singleton_iff]
      dsimp only [Commute, SemiconjBy]
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, ← map_mul, ← map_mul, mul_comm v u]⟩
    map_one' := Subtype.ext (by simp)
    map_mul' := fun v w => Subtype.ext (by simp [map_mul, QuotientGroup.mk_mul]) }
  have hsurj : Function.Surjective f := by
    rintro ⟨g, hg⟩
    induction g using QuotientGroup.induction_on with | H A => ?_
    rw [mem_centralizer_slDiag_iff] at hg
    rcases hg with h | h
    · obtain ⟨v, rfl⟩ := eq_slDiag_of_commute_slDiag hu h
      exact ⟨v, rfl⟩
    · exact absurd (eq_slAntiDiag_of_antiCommute_slDiag hchar h).1 hu2
  rw [← Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hsurj).toEquiv,
    ker_slDiagHom f (fun _ => rfl), natCard_units_quot_zpowers_neg_one hchar]

private theorem natCard_centralizer_slDiag_odd_eq {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) {u : Fˣ} (hu : u ≠ u⁻¹) (hu2 : u = -u⁻¹) :
    Nat.card (Subgroup.centralizer {(slDiag u : PSL(2, F))}) = Fintype.card F - 1 := by
  let S := Subgroup.centralizer {(slDiag u : PSL(2, F))}
  let fDiag : Fˣ →* S := {
    toFun := fun v => ⟨(slDiag v : PSL(2, F)), by
      rw [Subgroup.mem_centralizer_singleton_iff]
      dsimp only [Commute, SemiconjBy]
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, ← map_mul, ← map_mul, mul_comm v u]⟩
    map_one' := Subtype.ext (by simp)
    map_mul' := fun v w => Subtype.ext (by simp [map_mul, QuotientGroup.mk_mul]) }
  have hanti (v : Fˣ) : (slAntiDiag v : PSL(2, F)) ∈ S := by
    rw [Subgroup.mem_centralizer_singleton_iff]
    dsimp only [Commute, SemiconjBy]
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
      Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff]
    right
    rw [slAntiDiag_mul_slDiag]
    ext i j
    simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, coe_slDiag, coe_slAntiDiag,
      Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    have huval : (u : F)⁻¹ = -(u : F) := by
      have h : (u : F) = -(u : F)⁻¹ := by
        simpa [Units.val_neg, Units.val_inv_eq_inv_val] using congrArg Units.val hu2
      exact neg_eq_iff_eq_neg.mp h.symm
    fin_cases i <;> fin_cases j <;> simp [huval]
  have hind : fDiag.range.index = 2 := by
    rw [Subgroup.index_eq_two_iff]
    refine ⟨⟨(slAntiDiag (1 : Fˣ) : PSL(2, F)), hanti 1⟩, fun y => ?_⟩
    by_cases hy : y ∈ fDiag.range
    · refine (xor_iff_or_and_not_and _ _).mpr ⟨Or.inr hy, fun ⟨h1, _⟩ => ?_⟩
      obtain ⟨v, hv⟩ := hy
      obtain ⟨w, hw⟩ := h1
      have hmk : (slDiag v : PSL(2, F)) * (slAntiDiag (1 : Fˣ) : PSL(2, F)) =
          (slDiag w : PSL(2, F)) := by
        have h' := congrArg Subtype.val (hv ▸ hw.symm)
        simpa [fDiag] using h'
      rw [← QuotientGroup.mk_mul, Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff] at hmk
      have hmul : slDiag v * slAntiDiag (1 : Fˣ) = slAntiDiag v⁻¹ := by
        ext i j; simp only [Matrix.SpecialLinearGroup.coe_mul, coe_slDiag, coe_slAntiDiag,
          Matrix.mul_apply, Fin.sum_univ_two]
        fin_cases i <;> fin_cases j <;> simp
      rw [hmul] at hmk
      rcases hmk with h | h
      · exact slDiag_ne_slAntiDiag w v⁻¹ h
      · rw [neg_slAntiDiag] at h
        exact slDiag_ne_slAntiDiag w (-v⁻¹) h
    · refine (xor_iff_or_and_not_and _ _).mpr ⟨Or.inl ?_, fun ⟨_, h2⟩ => hy h2⟩
      rcases y with ⟨g, hg⟩
      induction g using QuotientGroup.induction_on with | H A => ?_
      rw [mem_centralizer_slDiag_iff] at hg
      rcases hg with h | h
      · exfalso; obtain ⟨v, rfl⟩ := eq_slDiag_of_commute_slDiag hu h; exact hy ⟨v, rfl⟩
      · obtain ⟨-, v, rfl⟩ := eq_slAntiDiag_of_antiCommute_slDiag hchar h
        have hmul : slAntiDiag v * slAntiDiag (1 : Fˣ) = slDiag (-v⁻¹) := by
          ext i j; simp only [Matrix.SpecialLinearGroup.coe_mul, coe_slAntiDiag, coe_slDiag,
            Matrix.mul_apply, Fin.sum_univ_two]
          fin_cases i <;> fin_cases j <;> simp
        refine ⟨-v⁻¹, Subtype.ext ?_⟩
        simp [fDiag, ← hmul, QuotientGroup.mk_mul]
  have hcardR : Nat.card fDiag.range = (Fintype.card F - 1) / 2 := by
    rw [← Nat.card_congr (QuotientGroup.quotientKerEquivRange fDiag).toEquiv,
      ker_slDiagHom fDiag (fun _ => rfl), natCard_units_quot_zpowers_neg_one hchar]
  have hodd : Odd (Fintype.card F) := ringChar_ne_two_iff_odd_card.mp hchar
  have hdvd : 2 ∣ Fintype.card F - 1 := by
    obtain ⟨k, hk⟩ := hodd; rw [hk]; exact ⟨k, by omega⟩
  rw [← fDiag.range.card_mul_index, hind, hcardR, mul_comm, Nat.mul_div_cancel' hdvd]

/-- Class size of `slDiag u` in `PSL(2, F)` when `ringChar F = 2` and `u ≠ u⁻¹` is `q * (q + 1)`. -/
theorem ncard_carrier_slDiag_of_char_two {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F = 2) {u : Fˣ} (hu : u ≠ u⁻¹) :
    (ConjClasses.mk (slDiag u : PSL(2, F))).carrier.ncard =
      Fintype.card F * (Fintype.card F + 1) := by
  rw [ConjClasses.ncard_carrier_mk]
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  have hq3 : Fintype.card F ≤ Fintype.card F ^ 3 := by
    have : 1 ≤ Fintype.card F ^ 2 := Nat.one_le_pow 2 _ (by omega)
    nlinarith
  have hpos : 0 < Fintype.card F - 1 := by
    have : Fintype.card F ≠ 1 := (Fintype.one_lt_card (α := F)).ne'
    have h1 : 1 < Fintype.card F := Fintype.one_lt_card
    omega
  refine TauCeti.index_eq_of_natCard_eq_mul hpos
    (natCard_centralizer_slDiag_even hchar hu) ?_
  rw [natCard_psl_of_char_two F hchar]
  zify [hq, hq3]; ring

/-- Class size of `slDiag u` in `PSL(2, F)` when `ringChar F ≠ 2`, `u ≠ u⁻¹`, `u ≠ -u⁻¹`, is
`q * (q + 1)`. -/
theorem ncard_carrier_slDiag_of_char_ne_two_ne {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) {u : Fˣ} (hu : u ≠ u⁻¹) (hu2 : u ≠ -u⁻¹) :
    (ConjClasses.mk (slDiag u : PSL(2, F))).carrier.ncard =
      Fintype.card F * (Fintype.card F + 1) := by
  rw [ConjClasses.ncard_carrier_mk]
  have hodd : Odd (Fintype.card F) := ringChar_ne_two_iff_odd_card.mp hchar
  have hq : 3 ≤ Fintype.card F := by
    have := Fintype.one_lt_card (α := F); obtain ⟨k, hk⟩ := hodd; omega
  have hq3 : Fintype.card F ≤ Fintype.card F ^ 3 := by
    have : 1 ≤ Fintype.card F ^ 2 := Nat.one_le_pow 2 _ (by omega)
    nlinarith
  have hpos : 0 < (Fintype.card F - 1) / 2 := by omega
  refine TauCeti.index_eq_of_natCard_eq_mul hpos
    (natCard_centralizer_slDiag_odd_ne hchar hu hu2) ?_
  rw [natCard_psl_of_char_ne_two F hchar]
  obtain ⟨k, hk⟩ := hodd
  have h1 : Fintype.card F - 1 = 2 * k := by omega
  have hmul : 2 * (k * (Fintype.card F * (Fintype.card F + 1))) =
      Fintype.card F ^ 3 - Fintype.card F := by
    zify [hq3]
    have hk2 : 2 * (k : ℤ) = (Fintype.card F : ℤ) - 1 := by omega
    calc
      2 * ((k : ℤ) * ((Fintype.card F : ℤ) * ((Fintype.card F : ℤ) + 1))) =
          (2 * (k : ℤ)) * ((Fintype.card F : ℤ) * ((Fintype.card F : ℤ) + 1)) := by ring
      _ = ((Fintype.card F : ℤ) - 1) * ((Fintype.card F : ℤ) * ((Fintype.card F : ℤ) + 1)) := by
          rw [hk2]
      _ = (Fintype.card F : ℤ) ^ 3 - (Fintype.card F : ℤ) := by ring
  rw [h1, Nat.mul_div_right _ two_pos, ← hmul, Nat.mul_div_right _ two_pos]

/-- Class size of `slDiag u` in `PSL(2, F)` when `ringChar F ≠ 2`, `u ≠ u⁻¹`, `u = -u⁻¹`, is
`q * (q + 1) / 2`. -/
theorem ncard_carrier_slDiag_of_char_ne_two_eq {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) {u : Fˣ} (hu : u ≠ u⁻¹) (hu2 : u = -u⁻¹) :
    (ConjClasses.mk (slDiag u : PSL(2, F))).carrier.ncard =
      Fintype.card F * (Fintype.card F + 1) / 2 := by
  rw [ConjClasses.ncard_carrier_mk]
  have hodd : Odd (Fintype.card F) := ringChar_ne_two_iff_odd_card.mp hchar
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hq3 : Fintype.card F ≤ Fintype.card F ^ 3 := by
    have : 1 ≤ Fintype.card F ^ 2 := Nat.one_le_pow 2 _ (by omega)
    nlinarith
  refine TauCeti.index_eq_of_natCard_eq_mul (by omega)
    (natCard_centralizer_slDiag_odd_eq hchar hu hu2) ?_
  rw [natCard_psl_of_char_ne_two F hchar]
  obtain ⟨k, hk⟩ := hodd
  have hdvd : 2 ∣ Fintype.card F * (Fintype.card F + 1) := by
    rw [hk, show 2 * k + 1 + 1 = 2 * (k + 1) by omega]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have hmul : 2 * ((Fintype.card F - 1) * (Fintype.card F * (Fintype.card F + 1) / 2)) =
      Fintype.card F ^ 3 - Fintype.card F := by
    calc
      2 * ((Fintype.card F - 1) * (Fintype.card F * (Fintype.card F + 1) / 2)) =
          (Fintype.card F - 1) * (2 * (Fintype.card F * (Fintype.card F + 1) / 2)) := by ring
      _ = (Fintype.card F - 1) * (Fintype.card F * (Fintype.card F + 1)) := by
          rw [Nat.mul_div_cancel' hdvd]
      _ = Fintype.card F ^ 3 - Fintype.card F := by
          zify [hq, hq3]; ring
  rw [← hmul, Nat.mul_div_right _ two_pos]

end InvariantsAndCentralizers

end Papers.arxiv_2402_10467
