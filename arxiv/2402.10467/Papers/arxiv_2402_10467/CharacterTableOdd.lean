module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Namrata Arvind, Saikat Panja, "Character covering number of $\mathrm{PSL}_2 (q)$",
   arXiv:2402.10467v1, https://arxiv.org/abs/2402.10467v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2402_10467.CharacterTableOddSplit
public import Papers.arxiv_2402_10467.CoveringNumber
import Mathlib.Analysis.Complex.Norm
import Mathlib.LinearAlgebra.Projectivization.PSL.PSL2
import Mathlib.Tactic
import TauCeti.RepresentationTheory.CharacterTable.Table
/-!
# Classification and Pairing Formulas for $\mathrm{Irr}(\mathrm{PSL}_2(q))$ with Odd $q$

Completes the odd-$q$ character tables of $\mathrm{PSL}_2(F)$, irreducible-character bijections,
faithfulness criteria, and class-weighted pairing formulas under standard Lean axioms.

## Main declarations

* Character-value specializations (`character_pslOddPsiQ_pslRepS_*`,
  `character_pslOddPsiPlus_pslRepS_*`, `character_pslOddPsiMinus_pslRepT_*`) and index bounds
  (`even_and_two_mul_lt_sub_one_iff_of_three_mod_four`,
  `even_and_two_mul_lt_add_one_iff_of_three_mod_four`,
  `even_and_two_mul_lt_sub_one_iff_of_one_mod_four`,
  `even_and_two_mul_lt_add_one_iff_of_one_mod_four`).
* Complete irreducible-character bijections `pslOddIrreducibleCharactersEquivThreeModFour` and
  `pslOddIrreducibleCharactersEquivOneModFour`, simplicity and faithfulness
  (`isSimpleGroup_psl_of_four_le`, `isFaithfulCharacter_iff_ne_one_of_four_le`), and pairings
  `characterPairing_psl_of_three_mod_four_eq` and `characterPairing_psl_of_one_mod_four_eq`.

## Source correspondence

* `arXiv:2402.10467`, `prelim.tex` (`\label{table-psl(q)34}`, Table 2-2, lines 54–76;
  `\label{table-psl(q)14}`, Table 2-3, lines 77–96).
-/
public section
open scoped MatrixGroups
open CategoryTheory
namespace Papers.arxiv_2402_10467
private theorem ringChar_ne_two_of_mod_two {F : Type} [Field F] [Fintype F]
    (hodd : Fintype.card F % 2 = 1) : ringChar F ≠ 2 :=
  fun h => by obtain ⟨_, _⟩ := ringChar_eq_two_iff_even_card.mp h; omega
section CharacterValues
variable (F : Type) [Field F] [Fintype F] (E : Type*) [Field E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] {ε η₀ : ℂ}
private theorem splitGen_ne_neg_half {a : ℕ} (ha1 : 1 ≤ a) (ha2 : 2 * a < Fintype.card F - 1) :
    (pslSplitGen F E) ^ (a : ℤ) ≠ (pslSplitGen F E) ^ (-(a : ℤ)) := fun h => by
  have h1 : (pslSplitGen F E) ^ (2 * a) = 1 := by
    exact_mod_cast (show (pslSplitGen F E) ^ ((2 * a : ℕ) : ℤ) = 1 by
      rw [Nat.cast_mul, Nat.cast_ofNat, two_mul, zpow_add]; conv_lhs => rhs; rw [h, zpow_neg]
      exact mul_inv_cancel ((pslSplitGen F E) ^ (a : ℤ)))
  have := Nat.le_of_dvd (by omega) ((orderOf_pslSplitGen F E) ▸ orderOf_dvd_of_pow_eq_one h1); omega
private theorem splitGen_ne_neg_quarter {a : ℕ} (ha1 : 1 ≤ a) (ha2 : a ≤ (Fintype.card F - 1) / 4) :
    (pslSplitGen F E) ^ (a : ℤ) ≠ (pslSplitGen F E) ^ (-(a : ℤ)) :=
  splitGen_ne_neg_half F E ha1 (by have := Fintype.one_lt_card (α := F); omega)
private theorem ellipticGen_notMem_quarter {b : ℕ} (hb1 : 1 ≤ b)
    (hb2 : b ≤ (Fintype.card F + 1) / 4) :
    (((pslEllipticGen F E) ^ (b : ℤ) : Eˣ) : E) ∉ Set.range (algebraMap F E) :=
  pslEllipticGen_zpow_notMem_range_algebraMap F E fun hd => by
    have := Int.le_of_dvd (by omega) hd; omega
private theorem add_inv_quarter {ζ : ℂ} {N k : ℕ} (hN : 4 * (N / 4) = N)
    (hζ : IsPrimitiveRoot ζ N) (hk : Even k) :
    ζ ^ (N / 4 * k) + (ζ ^ (N / 4 * k))⁻¹ = 2 * ζ ^ (N / 4 * k) := by
  obtain ⟨r, rfl⟩ := hk; rw [inv_eq_of_mul_eq_one_right (by rw [← pow_add, show N / 4 * (r + r) +
    N / 4 * (r + r) = N * r by linear_combination r * hN, pow_mul, hζ.pow_eq_one, one_pow])]; ring
/-- Value of `ψ_q` at `pslRepS F E a` for `1 ≤ a ≤ (q - 1) / 4`: `1`. -/
theorem character_pslOddPsiQ_pslRepS_of_one_mod_four {a : ℕ} (ha1 : 1 ≤ a)
    (ha2 : a ≤ (Fintype.card F - 1) / 4) : (pslOddPsiQ F).character (pslRepS F E a) = 1 :=
  character_pslOddPsiQ_pslRepS F E (splitGen_ne_neg_quarter F E ha1 ha2)
/-- Value of `ψ_q` at `pslRepS F E a` for `1 ≤ a ≤ (q - 3) / 4`: `1`. -/
theorem character_pslOddPsiQ_pslRepS_of_three_mod_four {a : ℕ} (ha1 : 1 ≤ a)
    (ha2 : a ≤ (Fintype.card F - 3) / 4) : (pslOddPsiQ F).character (pslRepS F E a) = 1 :=
  character_pslOddPsiQ_pslRepS_of_one_mod_four F E ha1 (by omega)
/-- Value of `ψ_q` at `pslRepT F E b` for `1 ≤ b ≤ (q + 1) / 4`: `-1`. -/
theorem character_pslOddPsiQ_pslRepT_of_three_mod_four {b : ℕ} (hb1 : 1 ≤ b)
    (hb2 : b ≤ (Fintype.card F + 1) / 4) : (pslOddPsiQ F).character (pslRepT F E b) = -1 :=
  character_pslOddPsiQ_pslRepT F E (ellipticGen_notMem_quarter F E hb1 hb2)
/-- Value of `ψ_q` at `pslRepT F E b` for `1 ≤ b ≤ (q - 1) / 4`: `-1`. -/
theorem character_pslOddPsiQ_pslRepT_of_one_mod_four {b : ℕ} (hb1 : 1 ≤ b)
    (hb2 : b ≤ (Fintype.card F - 1) / 4) : (pslOddPsiQ F).character (pslRepT F E b) = -1 :=
  character_pslOddPsiQ_pslRepT_of_three_mod_four F E hb1 (by omega)
/-- Value of `ψ_{q+1}^{(k)}` at `pslRepS F E a` for `1 ≤ a ≤ (q - 1) / 4`. -/
theorem character_pslOddPsiPlus_pslRepS_of_one_mod_four
    (hε : IsPrimitiveRoot ε (Fintype.card F - 1)) {k : ℕ} (hk : Even k) (hk1 : 2 ≤ k)
    (hk2 : 2 * k < Fintype.card F - 1) {a : ℕ} (ha1 : 1 ≤ a) (ha2 : a ≤ (Fintype.card F - 1) / 4) :
    (pslOddPsiPlus F E hε hk hk1 hk2).character (pslRepS F E a) =
      ε ^ (a * k) + (ε ^ (a * k))⁻¹ := by
  rw [character_pslOddPsiPlus_pslRepS F E hε hk hk1 hk2 (splitGen_ne_neg_quarter F E ha1 ha2),
    zpow_neg, zpow_natCast, ← pow_mul, mul_comm k a]
/-- Value of `ψ_{q+1}^{(k)}` at `pslRepS F E a` for `1 ≤ a ≤ (q - 3) / 4`. -/
theorem character_pslOddPsiPlus_pslRepS_of_three_mod_four
    (hε : IsPrimitiveRoot ε (Fintype.card F - 1)) {k : ℕ} (hk : Even k) (hk1 : 2 ≤ k)
    (hk2 : 2 * k < Fintype.card F - 1) {a : ℕ} (ha1 : 1 ≤ a) (ha2 : a ≤ (Fintype.card F - 3) / 4) :
    (pslOddPsiPlus F E hε hk hk1 hk2).character (pslRepS F E a) = ε ^ (a * k) + (ε ^ (a * k))⁻¹ :=
  character_pslOddPsiPlus_pslRepS_of_one_mod_four F E hε hk hk1 hk2 ha1 (by omega)
/-- Midpoint value of `ψ_{q+1}^{(k)}` at `pslRepS F E ((q - 1) / 4)` when `q ≡ 1 (mod 4)`. -/
theorem character_pslOddPsiPlus_pslRepS_quarter_of_one_mod_four (hq1 : Fintype.card F % 4 = 1)
    (hε : IsPrimitiveRoot ε (Fintype.card F - 1)) {k : ℕ} (hk : Even k) (hk1 : 2 ≤ k)
    (hk2 : 2 * k < Fintype.card F - 1) : (pslOddPsiPlus F E hε hk hk1 hk2).character
      (pslRepS F E ((Fintype.card F - 1) / 4)) = 2 * ε ^ ((Fintype.card F - 1) / 4 * k) := by
  have := Fintype.one_lt_card (α := F); refine Eq.trans ?_ (add_inv_quarter (by omega) hε hk)
  rw [show ((Fintype.card F : ℤ) - 1) / 4 = (((Fintype.card F - 1) / 4 : ℕ) : ℤ) by omega,
    character_pslOddPsiPlus_pslRepS_of_one_mod_four F E hε hk hk1 hk2 (by omega) le_rfl]
/-- Value of `ψ_{q+1}^{(k)}` at `pslRepT F E b` for `1 ≤ b ≤ (q + 1) / 4`: `0`. -/
theorem character_pslOddPsiPlus_pslRepT_of_three_mod_four
    (hε : IsPrimitiveRoot ε (Fintype.card F - 1)) {k : ℕ} (hk : Even k) (hk1 : 2 ≤ k)
    (hk2 : 2 * k < Fintype.card F - 1) {b : ℕ} (hb1 : 1 ≤ b) (hb2 : b ≤ (Fintype.card F + 1) / 4) :
    (pslOddPsiPlus F E hε hk hk1 hk2).character (pslRepT F E b) = 0 :=
  character_pslOddPsiPlus_pslRepT F E hε hk hk1 hk2 (ellipticGen_notMem_quarter F E hb1 hb2)
/-- Value of `ψ_{q+1}^{(k)}` at `pslRepT F E b` for `1 ≤ b ≤ (q - 1) / 4`: `0`. -/
theorem character_pslOddPsiPlus_pslRepT_of_one_mod_four
    (hε : IsPrimitiveRoot ε (Fintype.card F - 1)) {k : ℕ} (hk : Even k) (hk1 : 2 ≤ k)
    (hk2 : 2 * k < Fintype.card F - 1) {b : ℕ} (hb1 : 1 ≤ b) (hb2 : b ≤ (Fintype.card F - 1) / 4) :
    (pslOddPsiPlus F E hε hk hk1 hk2).character (pslRepT F E b) = 0 :=
  character_pslOddPsiPlus_pslRepT_of_three_mod_four F E hε hk hk1 hk2 hb1 (by omega)
/-- Value of `ψ_{q-1}^{(j)}` at `pslRepS F E a` for `1 ≤ a ≤ (q - 1) / 4`: `0`. -/
theorem character_pslOddPsiMinus_pslRepS_of_one_mod_four
    (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1)) {j : ℕ} (hj : Even j) (hj1 : 2 ≤ j)
    (hj2 : 2 * j < Fintype.card F + 1) {a : ℕ} (ha1 : 1 ≤ a) (ha2 : a ≤ (Fintype.card F - 1) / 4) :
    (pslOddPsiMinus F E hη₀ hj hj1 hj2).character (pslRepS F E a) = 0 :=
  character_pslOddPsiMinus_pslRepS F E hη₀ hj hj1 hj2 (splitGen_ne_neg_quarter F E ha1 ha2)
/-- Value of `ψ_{q-1}^{(j)}` at `pslRepS F E a` for `1 ≤ a ≤ (q - 3) / 4`: `0`. -/
theorem character_pslOddPsiMinus_pslRepS_of_three_mod_four
    (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1)) {j : ℕ} (hj : Even j) (hj1 : 2 ≤ j)
    (hj2 : 2 * j < Fintype.card F + 1) {a : ℕ} (ha1 : 1 ≤ a) (ha2 : a ≤ (Fintype.card F - 3) / 4) :
    (pslOddPsiMinus F E hη₀ hj hj1 hj2).character (pslRepS F E a) = 0 :=
  character_pslOddPsiMinus_pslRepS_of_one_mod_four F E hη₀ hj hj1 hj2 ha1 (by omega)
/-- Value of `ψ_{q-1}^{(j)}` at `pslRepT F E b` for `1 ≤ b ≤ (q + 1) / 4`. -/
theorem character_pslOddPsiMinus_pslRepT_of_three_mod_four
    (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1)) {j : ℕ} (hj : Even j) (hj1 : 2 ≤ j)
    (hj2 : 2 * j < Fintype.card F + 1) {b : ℕ} (hb1 : 1 ≤ b) (hb2 : b ≤ (Fintype.card F + 1) / 4) :
    (pslOddPsiMinus F E hη₀ hj hj1 hj2).character (pslRepT F E b) =
      -(η₀ ^ (b * j) + (η₀ ^ (b * j))⁻¹) := by
  rw [character_pslOddPsiMinus_pslRepT F E hη₀ hj hj1 hj2 (ellipticGen_notMem_quarter F E hb1 hb2),
    zpow_neg, zpow_natCast, ← pow_mul, mul_comm j b]
/-- Value of `ψ_{q-1}^{(j)}` at `pslRepT F E b` for `1 ≤ b ≤ (q - 1) / 4`. -/
theorem character_pslOddPsiMinus_pslRepT_of_one_mod_four
    (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1)) {j : ℕ} (hj : Even j) (hj1 : 2 ≤ j)
    (hj2 : 2 * j < Fintype.card F + 1) {b : ℕ} (hb1 : 1 ≤ b) (hb2 : b ≤ (Fintype.card F - 1) / 4) :
    (pslOddPsiMinus F E hη₀ hj hj1 hj2).character (pslRepT F E b) =
      -(η₀ ^ (b * j) + (η₀ ^ (b * j))⁻¹) :=
  character_pslOddPsiMinus_pslRepT_of_three_mod_four F E hη₀ hj hj1 hj2 hb1 (by omega)
/-- Midpoint value of `ψ_{q-1}^{(j)}` at `pslRepT F E ((q + 1) / 4)` when `q ≡ 3 (mod 4)`. -/
theorem character_pslOddPsiMinus_pslRepT_quarter_of_three_mod_four (hq3 : Fintype.card F % 4 = 3)
    (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1)) {j : ℕ} (hj : Even j) (hj1 : 2 ≤ j)
    (hj2 : 2 * j < Fintype.card F + 1) : (pslOddPsiMinus F E hη₀ hj hj1 hj2).character
      (pslRepT F E ((Fintype.card F + 1) / 4)) = -2 * η₀ ^ ((Fintype.card F + 1) / 4 * j) := by
  rw [show ((Fintype.card F : ℤ) + 1) / 4 = (((Fintype.card F + 1) / 4 : ℕ) : ℤ) by omega,
    character_pslOddPsiMinus_pslRepT_of_three_mod_four F E hη₀ hj hj1 hj2 (by omega) le_rfl,
    add_inv_quarter (by omega) hη₀ hj]; ring
/-- Value of `η₁` at `pslRepS F E a` for `1 ≤ a ≤ (q - 3) / 4` (`q % 4 = 3`): `0`. -/
theorem character_pslOddEta1_pslRepS_of_three_mod_four (hq3 : Fintype.card F % 4 = 3)
    (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1)) {a : ℕ} (ha1 : 1 ≤ a)
    (ha2 : a ≤ (Fintype.card F - 3) / 4) : (pslOddEta1 F E hq3 hη₀).character (pslRepS F E a) = 0 :=
  character_pslOddEta1_pslRepS F E hq3 hη₀ (splitGen_ne_neg_quarter F E ha1 (by omega))
/-- Value of `η₂` at `pslRepS F E a` for `1 ≤ a ≤ (q - 3) / 4` (`q % 4 = 3`): `0`. -/
theorem character_pslOddEta2_pslRepS_of_three_mod_four (hq3 : Fintype.card F % 4 = 3)
    (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1)) {a : ℕ} (ha1 : 1 ≤ a)
    (ha2 : a ≤ (Fintype.card F - 3) / 4) : (pslOddEta2 F E hq3 hη₀).character (pslRepS F E a) = 0 :=
  character_pslOddEta2_pslRepS F E hq3 hη₀ (splitGen_ne_neg_quarter F E ha1 (by omega))
/-- Value of `η₁` at `pslRepT F E b` for `1 ≤ b ≤ (q + 1) / 4` (`q % 4 = 3`). -/
theorem character_pslOddEta1_pslRepT_of_three_mod_four (hq3 : Fintype.card F % 4 = 3)
    (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1)) {b : ℕ} (hb1 : 1 ≤ b)
    (hb2 : b ≤ (Fintype.card F + 1) / 4) :
    (pslOddEta1 F E hq3 hη₀).character (pslRepT F E b) = (-1 : ℂ) ^ (b + 1) := by
  rw [character_pslOddEta1_pslRepT F E hq3 hη₀ (ellipticGen_notMem_quarter F E hb1 hb2),
    zpow_natCast, pow_succ]; ring
/-- Value of `η₂` at `pslRepT F E b` for `1 ≤ b ≤ (q + 1) / 4` (`q % 4 = 3`). -/
theorem character_pslOddEta2_pslRepT_of_three_mod_four (hq3 : Fintype.card F % 4 = 3)
    (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1)) {b : ℕ} (hb1 : 1 ≤ b)
    (hb2 : b ≤ (Fintype.card F + 1) / 4) :
    (pslOddEta2 F E hq3 hη₀).character (pslRepT F E b) = (-1 : ℂ) ^ (b + 1) := by
  rw [character_pslOddEta2_pslRepT F E hq3 hη₀ (ellipticGen_notMem_quarter F E hb1 hb2),
    zpow_natCast, pow_succ]; ring
/-- Value of `ξ₁` at `pslRepS F E a` for `1 ≤ a ≤ (q - 1) / 4` (`q % 4 = 1`). -/
theorem character_pslOddXi1_pslRepS_of_one_mod_four (hq1 : Fintype.card F % 4 = 1)
    (hε : IsPrimitiveRoot ε (Fintype.card F - 1)) {a : ℕ} (ha1 : 1 ≤ a)
    (ha2 : a ≤ (Fintype.card F - 1) / 4) :
    (pslOddXi1 F E hq1 hε).character (pslRepS F E a) = (-1 : ℂ) ^ a := by
  rw [character_pslOddXi1_pslRepS F E hq1 hε (splitGen_ne_neg_quarter F E ha1 ha2), zpow_natCast]
/-- Value of `ξ₂` at `pslRepS F E a` for `1 ≤ a ≤ (q - 1) / 4` (`q % 4 = 1`). -/
theorem character_pslOddXi2_pslRepS_of_one_mod_four (hq1 : Fintype.card F % 4 = 1)
    (hε : IsPrimitiveRoot ε (Fintype.card F - 1)) {a : ℕ} (ha1 : 1 ≤ a)
    (ha2 : a ≤ (Fintype.card F - 1) / 4) :
    (pslOddXi2 F E hq1 hε).character (pslRepS F E a) = (-1 : ℂ) ^ a := by
  rw [character_pslOddXi2_pslRepS F E hq1 hε (splitGen_ne_neg_quarter F E ha1 ha2), zpow_natCast]
/-- Value of `ξ₁` at `pslRepT F E b` for `1 ≤ b ≤ (q - 1) / 4` (`q % 4 = 1`): `0`. -/
theorem character_pslOddXi1_pslRepT_of_one_mod_four (hq1 : Fintype.card F % 4 = 1)
    (hε : IsPrimitiveRoot ε (Fintype.card F - 1)) {b : ℕ} (hb1 : 1 ≤ b)
    (hb2 : b ≤ (Fintype.card F - 1) / 4) : (pslOddXi1 F E hq1 hε).character (pslRepT F E b) = 0 :=
  character_pslOddXi1_pslRepT F E hq1 hε (ellipticGen_notMem_quarter F E hb1 (by omega))
/-- Value of `ξ₂` at `pslRepT F E b` for `1 ≤ b ≤ (q - 1) / 4` (`q % 4 = 1`): `0`. -/
theorem character_pslOddXi2_pslRepT_of_one_mod_four (hq1 : Fintype.card F % 4 = 1)
    (hε : IsPrimitiveRoot ε (Fintype.card F - 1)) {b : ℕ} (hb1 : 1 ≤ b)
    (hb2 : b ≤ (Fintype.card F - 1) / 4) : (pslOddXi2 F E hq1 hε).character (pslRepT F E b) = 0 :=
  character_pslOddXi2_pslRepT F E hq1 hε (ellipticGen_notMem_quarter F E hb1 (by omega))
end CharacterValues
section Classification
/-- Arithmetic equivalence `Even k ∧ 2 * k < q - 1 ↔ Even k ∧ k ≤ (q - 3) / 2` when `q % 4 = 3`. -/
theorem even_and_two_mul_lt_sub_one_iff_of_three_mod_four {q k : ℕ} (hq3 : q % 4 = 3) :
    (Even k ∧ 2 * k < q - 1) ↔ (Even k ∧ k ≤ (q - 3) / 2) :=
  ⟨fun ⟨⟨r, hr⟩, _⟩ => ⟨⟨r, hr⟩, by omega⟩, fun ⟨⟨r, hr⟩, _⟩ => ⟨⟨r, hr⟩, by omega⟩⟩
/-- Arithmetic equivalence `Even j ∧ 2 * j < q + 1 ↔ Even j ∧ j ≤ (q - 3) / 2` when `q % 4 = 3`. -/
theorem even_and_two_mul_lt_add_one_iff_of_three_mod_four {q j : ℕ} (hq3 : q % 4 = 3) :
    (Even j ∧ 2 * j < q + 1) ↔ (Even j ∧ j ≤ (q - 3) / 2) :=
  ⟨fun ⟨⟨s, hs⟩, _⟩ => ⟨⟨s, hs⟩, by omega⟩, fun ⟨⟨s, hs⟩, _⟩ => ⟨⟨s, hs⟩, by omega⟩⟩
/-- Arithmetic equivalence `Even k ∧ 2 * k < q - 1 ↔ Even k ∧ k ≤ (q - 5) / 2` (`q % 4 = 1`). -/
theorem even_and_two_mul_lt_sub_one_iff_of_one_mod_four {q k : ℕ} (hq1 : q % 4 = 1) (hq5 : 5 ≤ q) :
    (Even k ∧ 2 * k < q - 1) ↔ (Even k ∧ k ≤ (q - 5) / 2) :=
  ⟨fun ⟨⟨r, hr⟩, _⟩ => ⟨⟨r, hr⟩, by omega⟩, fun ⟨⟨r, hr⟩, _⟩ => ⟨⟨r, hr⟩, by omega⟩⟩
/-- Arithmetic equivalence `Even j ∧ 2 * j < q + 1 ↔ Even j ∧ j ≤ (q - 1) / 2` when `q % 4 = 1`. -/
theorem even_and_two_mul_lt_add_one_iff_of_one_mod_four {q j : ℕ} (hq1 : q % 4 = 1) :
    (Even j ∧ 2 * j < q + 1) ↔ (Even j ∧ j ≤ (q - 1) / 2) :=
  ⟨fun ⟨⟨s, hs⟩, _⟩ => ⟨⟨s, hs⟩, by omega⟩, fun ⟨⟨s, hs⟩, _⟩ => ⟨⟨s, hs⟩, by omega⟩⟩
/-- Parameter space for `ψ₁, ψ_q, η₁, η₂, ψ_{q+1}^{(2r)}, ψ_{q-1}^{(2s)}` (`q % 4 = 3`). -/
abbrev PSL2OddCharThreeModFourParam (q : ℕ) : Type :=
  Unit ⊕ Unit ⊕ Unit ⊕ Unit ⊕ ↥(Finset.Icc 1 ((q - 3) / 4)) ⊕ ↥(Finset.Icc 1 ((q - 3) / 4))
/-- For `q % 4 = 3`, `PSL2OddCharThreeModFourParam q` has cardinality `(q + 5) / 2`. -/
theorem fintypeCard_psl2OddCharThreeModFourParam {q : ℕ} (hq3 : q % 4 = 3) :
    Fintype.card (PSL2OddCharThreeModFourParam q) = (q + 5) / 2 := by
  simp only [Fintype.card_sum, Fintype.card_unique, Fintype.card_coe, Nat.card_Icc]; omega
/-- Parameter space for `ψ₁, ψ_q, ξ₁, ξ₂, ψ_{q+1}^{(2r)}, ψ_{q-1}^{(2s)}` (`q % 4 = 1`). -/
abbrev PSL2OddCharOneModFourParam (q : ℕ) : Type :=
  Unit ⊕ Unit ⊕ Unit ⊕ Unit ⊕ ↥(Finset.Icc 1 ((q - 5) / 4)) ⊕ ↥(Finset.Icc 1 ((q - 1) / 4))
/-- For `q % 4 = 1` with `5 ≤ q`, `PSL2OddCharOneModFourParam q` has cardinality `(q + 5) / 2`. -/
theorem fintypeCard_psl2OddCharOneModFourParam {q : ℕ} (hq1 : q % 4 = 1) (hq5 : 5 ≤ q) :
    Fintype.card (PSL2OddCharOneModFourParam q) = (q + 5) / 2 := by
  simp only [Fintype.card_sum, Fintype.card_unique, Fintype.card_coe, Nat.card_Icc]; omega
private theorem eq_of_pow_add_inv_eq_of_prim {ζ : ℂ} {N m₁ m₂ : ℕ} (hζ : IsPrimitiveRoot ζ N)
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (hsum : m₁ + m₂ < N)
    (heq : ζ ^ m₁ + (ζ ^ m₁)⁻¹ = ζ ^ m₂ + (ζ ^ m₂)⁻¹) : m₁ = m₂ := by
  have hζ0 := hζ.ne_zero (by omega)
  have hmul : (ζ ^ m₁ - ζ ^ m₂) * (ζ ^ m₁ * ζ ^ m₂ - 1) = 0 := by
    have h1 := mul_inv_cancel₀ (pow_ne_zero m₁ hζ0); have h2 := mul_inv_cancel₀ (pow_ne_zero m₂ hζ0)
    linear_combination ζ ^ m₁ * ζ ^ m₂ * heq - ζ ^ m₂ * h1 + ζ ^ m₁ * h2
  exact (mul_eq_zero.mp hmul).elim (fun h1 => hζ.pow_inj (by omega) (by omega) (sub_eq_zero.mp h1))
    fun h2 => absurd (pow_add ζ m₁ m₂ ▸ sub_eq_zero.mp h2) (hζ.pow_ne_one_of_pos_of_lt (by omega)
      hsum)
variable (F : Type) [Field F] [Fintype F] (E : Type*) [Field E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E]
private abbrev OddParam (A B : ℕ) : Type :=
  Unit ⊕ Unit ⊕ Unit ⊕ Unit ⊕ ↥(Finset.Icc 1 A) ⊕ ↥(Finset.Icc 1 B)
private noncomputable def oddRepAux (A B : ℕ) {ε η₀ : ℂ}
    (hε : IsPrimitiveRoot ε (Fintype.card F - 1)) (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1))
    (W₁ W₂ : FDRep ℂ PSL(2, F)) (hA : 4 * A < Fintype.card F - 1)
    (hB : 4 * B < Fintype.card F + 1) : OddParam A B → FDRep ℂ PSL(2, F)
  | .inl _ => pslOddPsiOne F | .inr (.inl _) => pslOddPsiQ F
  | .inr (.inr (.inl _)) => W₁ | .inr (.inr (.inr (.inl _))) => W₂
  | .inr (.inr (.inr (.inr (.inl r)))) => pslOddPsiPlus F E hε (even_two_mul r.1)
      (by have := (Finset.mem_Icc.mp r.2).1; omega) (by have := (Finset.mem_Icc.mp r.2).2; omega)
  | .inr (.inr (.inr (.inr (.inr s)))) => pslOddPsiMinus F E hη₀ (even_two_mul s.1)
      (by have := (Finset.mem_Icc.mp s.2).1; omega) (by have := (Finset.mem_Icc.mp s.2).2; omega)
private theorem oddRepAux_bijective (A B : ℕ) (hodd : Fintype.card F % 2 = 1) {ε η₀ : ℂ}
    (hε : IsPrimitiveRoot ε (Fintype.card F - 1)) (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1))
    (W₁ W₂ : FDRep ℂ PSL(2, F)) (h₁ : Simple W₁) (h₂ : Simple W₂) (hA : 4 * A < Fintype.card F - 1)
    (hB : 4 * B < Fintype.card F + 1)
    (hinj : Function.Injective fun p => (oddRepAux F E A B hε hη₀ W₁ W₂ hA hB p).character)
    {Q : Type} [Fintype Q] (e : Q ≃ ConjClasses PSL(2, F)) (hPQ : Fintype.card Q ≤ 4 + A + B) :
    Function.Bijective (fun p => (⟨(oddRepAux F E A B hε hη₀ W₁ W₂ hA hB p).character, by
      have hc := ringChar_ne_two_of_mod_two hodd
      have : Simple (oddRepAux F E A B hε hη₀ W₁ W₂ hA hB p) := by
        rcases p with _ | _ | _ | _ | _ | _; exacts [simple_pslOddPsiOne F, simple_pslOddPsiQ F hc,
          h₁, h₂, simple_pslOddPsiPlus F E hc hε _ _ _, simple_pslOddPsiMinus F E hc hη₀ _ _ _]
      exact FDRep.character_mem_irreducibleCharacters _⟩ :
      ↥(TauCeti.irreducibleCharacters ℂ PSL(2, F)))) := by
  let _ : Invertible (Nat.card PSL(2, F) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  refine Function.Injective.bijective_of_nat_card_le (fun _ _ h => hinj (congrArg Subtype.val h)) ?_
  rw [TauCeti.card_irreducibleCharacters, ← Nat.card_congr e, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card]; simp only [OddParam, Fintype.card_sum, Fintype.card_unique,
    Fintype.card_coe, Nat.card_Icc]; omega
private theorem psiPlus_sub_eq {A : ℕ} (hA : 4 * A < Fintype.card F - 1) {ε : ℂ}
    (hε : IsPrimitiveRoot ε (Fintype.card F - 1)) {r₁ r₂ : Finset.Icc 1 A} {a₁ b₁ a₂ b₂}
    (h : (pslOddPsiPlus F E hε (even_two_mul r₁.1) a₁ b₁).character =
      (pslOddPsiPlus F E hε (even_two_mul r₂.1) a₂ b₂).character) : r₁ = r₂ := by
  have := Finset.mem_Icc.mp r₁.2; have := Finset.mem_Icc.mp r₂.2
  have hS := congrFun h (pslRepS F E (1 : ℕ))
  rw [character_pslOddPsiPlus_pslRepS_of_one_mod_four F E hε _ _ _ le_rfl (by omega),
    character_pslOddPsiPlus_pslRepS_of_one_mod_four F E hε _ _ _ le_rfl (by omega), one_mul,
    one_mul] at hS
  exact Subtype.ext (Nat.mul_left_cancel two_pos (eq_of_pow_add_inv_eq_of_prim hε (by omega)
    (by omega) (lt_of_le_of_lt (by omega) hA) hS))
private theorem psiMinus_sub_eq {B : ℕ} (hB : 4 * B < Fintype.card F + 1) {η₀ : ℂ}
    (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1)) {s₁ s₂ : Finset.Icc 1 B} {a₁ b₁ a₂ b₂}
    (h : (pslOddPsiMinus F E hη₀ (even_two_mul s₁.1) a₁ b₁).character =
      (pslOddPsiMinus F E hη₀ (even_two_mul s₂.1) a₂ b₂).character) : s₁ = s₂ := by
  have := Finset.mem_Icc.mp s₁.2; have := Finset.mem_Icc.mp s₂.2
  have hT := congrFun h (pslRepT F E (1 : ℕ))
  rw [character_pslOddPsiMinus_pslRepT_of_three_mod_four F E hη₀ _ _ _ le_rfl (by omega),
    character_pslOddPsiMinus_pslRepT_of_three_mod_four F E hη₀ _ _ _ le_rfl (by omega), one_mul,
    one_mul] at hT
  exact Subtype.ext (Nat.mul_left_cancel two_pos (eq_of_pow_add_inv_eq_of_prim hη₀ (by omega)
    (by omega) (lt_of_le_of_lt (by omega) hB) (neg_inj.mp hT)))
private theorem oddRepAux_char_injective (A B : ℕ) (hq : 3 ≤ Fintype.card F) {ε η₀ : ℂ}
    (hε : IsPrimitiveRoot ε (Fintype.card F - 1)) (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1))
    (W₁ W₂ : FDRep ℂ PSL(2, F)) (hA : 4 * A < Fintype.card F - 1) (hB : 4 * B < Fintype.card F + 1)
    (hd1 : Module.finrank ℂ W₁ < Fintype.card F - 1) (hd2 : Module.finrank ℂ W₂ <
      Fintype.card F - 1) (hW1 : W₁.character ≠ (pslOddPsiOne F).character)
    (hW2 : W₂.character ≠ (pslOddPsiOne F).character) (hW12 : W₁.character ≠ W₂.character) :
    Function.Injective fun p => (oddRepAux F E A B hε hη₀ W₁ W₂ hA hB p).character := by
  intro p₁ p₂ h
  let dims : OddParam A B → ℕ
    | .inl _ => 1 | .inr (.inl _) => Fintype.card F | .inr (.inr (.inl _)) => Module.finrank ℂ W₁
    | .inr (.inr (.inr (.inl _))) => Module.finrank ℂ W₂
    | .inr (.inr (.inr (.inr (.inl _)))) => Fintype.card F + 1
    | .inr (.inr (.inr (.inr (.inr _)))) => Fintype.card F - 1
  have hc (p : OddParam A B) : (oddRepAux F E A B hε hη₀ W₁ W₂ hA hB p).character 1 = dims p := by
    rcases p with _ | _ | _ | _ | _ | _ <;> simp [oddRepAux, dims, FDRep.char_one]
  have hfr : dims p₁ = dims p₂ :=
    (Nat.cast_inj (R := ℂ)).mp ((hc p₁).symm.trans ((congrFun h 1).trans (hc p₂)))
  rcases p₁ with _ | _ | _ | _ | r₁ | s₁ <;> rcases p₂ with _ | _ | _ | _ | r₂ | s₂ <;>
    dsimp only [oddRepAux, dims] at h hfr
  all_goals first | rfl | exact (hW1 h.symm).elim | exact (hW2 h.symm).elim | exact (hW1 h).elim |
    exact (hW2 h).elim | exact (hW12 h).elim | exact (hW12 h.symm).elim | omega |
    (congr 5; exact psiPlus_sub_eq F E hA hε h) | (congr 5; exact psiMinus_sub_eq F E hB hη₀ h)
omit [Fintype F] in
private theorem irr_eq_range_of_equiv {P : Type}
    (e : P ≃ ↥(TauCeti.irreducibleCharacters ℂ PSL(2, F))) (c : P → PSL(2, F) → ℂ)
    (hc : ∀ p, (e p : PSL(2, F) → ℂ) = c p) : TauCeti.irreducibleCharacters ℂ PSL(2, F) =
      Set.range c := by
  ext χ; refine ⟨fun hχ => ?_, fun ⟨p, hp⟩ => hp ▸ hc p ▸ (e p).2⟩
  obtain ⟨p, hp⟩ := e.surjective ⟨χ, hχ⟩; exact ⟨p, (hc p).symm.trans (congrArg Subtype.val hp)⟩
private theorem mem_six_families_iff (A B : ℕ) {ε η₀ : ℂ}
    (hε : IsPrimitiveRoot ε (Fintype.card F - 1)) (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1))
    (W₁ W₂ : FDRep ℂ PSL(2, F)) (hA : 4 * A < Fintype.card F - 1)
    (hA' : ∀ r, 4 * r < Fintype.card F - 1 → r ≤ A) (hB : 4 * B < Fintype.card F + 1)
    (hB' : ∀ s, 4 * s < Fintype.card F + 1 → s ≤ B) {χ : PSL(2, F) → ℂ} :
    (χ ∈ Set.range fun p => (oddRepAux F E A B hε hη₀ W₁ W₂ hA hB p).character) ↔ χ = 1 ∨
      χ = (pslOddPsiQ F).character ∨ (∃ (k : ℕ) (hk : Even k) (hk1 : 2 ≤ k)
        (hk2 : 2 * k < Fintype.card F - 1), χ = (pslOddPsiPlus F E hε hk hk1 hk2).character) ∨
      (∃ (j : ℕ) (hj : Even j) (hj1 : 2 ≤ j) (hj2 : 2 * j < Fintype.card F + 1),
        χ = (pslOddPsiMinus F E hη₀ hj hj1 hj2).character) ∨ χ = W₁.character ∨
      χ = W₂.character := by
  have hcP {k₁ k₂} (hk : k₁ = k₂) (e₁ : Even k₁) (a₁ b₁) (e₂ : Even k₂) (a₂ b₂) :
      pslOddPsiPlus F E hε e₁ a₁ b₁ = pslOddPsiPlus F E hε e₂ a₂ b₂ := by subst hk; rfl
  have hcM {j₁ j₂} (hj : j₁ = j₂) (e₁ : Even j₁) (a₁ b₁) (e₂ : Even j₂) (a₂ b₂) :
      pslOddPsiMinus F E hη₀ e₁ a₁ b₁ = pslOddPsiMinus F E hη₀ e₂ a₂ b₂ := by subst hj; rfl
  rw [Set.mem_range]; refine ⟨fun ⟨p, hp⟩ => ?_, ?_⟩
  · rcases p with _ | _ | _ | _ | r | s <;> subst hp
    exacts [Or.inl (funext (character_pslOddPsiOne F)), Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inl rfl)))), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), Or.inr (Or.inr
      (Or.inl ⟨2 * r.1, even_two_mul r.1, _, _, rfl⟩)), Or.inr (Or.inr (Or.inr (Or.inl ⟨2 * s.1,
      even_two_mul s.1, _, _, rfl⟩)))]
  · rintro (rfl | rfl | ⟨k, ⟨r, rfl⟩, hk1, hk2, rfl⟩ | ⟨j, ⟨s, rfl⟩, hj1, hj2, rfl⟩ | rfl | rfl)
    exacts [⟨.inl (), funext (character_pslOddPsiOne F)⟩, ⟨.inr (.inl ()), rfl⟩, ⟨.inr (.inr (.inr
      (.inr (.inl ⟨r, Finset.mem_Icc.mpr ⟨by omega, hA' r (by omega)⟩⟩)))),
      congrArg FDRep.character (hcP (two_mul r) _ _ _ _ _ _)⟩, ⟨.inr (.inr (.inr (.inr (.inr
      ⟨s, Finset.mem_Icc.mpr ⟨by omega, hB' s (by omega)⟩⟩)))),
      congrArg FDRep.character (hcM (two_mul s) _ _ _ _ _ _)⟩,
      ⟨.inr (.inr (.inl ())), rfl⟩, ⟨.inr (.inr (.inr (.inl ()))), rfl⟩]
/-- Bundled `FDRep ℂ PSL(2, F)` attached to `PSL2OddCharThreeModFourParam (Fintype.card F)`. -/
noncomputable def pslOddRepOfThreeModFourParam (hq3 : Fintype.card F % 4 = 3) {ε η₀ : ℂ}
    (hε : IsPrimitiveRoot ε (Fintype.card F - 1)) (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1)) :
    PSL2OddCharThreeModFourParam (Fintype.card F) → FDRep ℂ PSL(2, F) :=
  oddRepAux F E ((Fintype.card F - 3) / 4) ((Fintype.card F - 3) / 4) hε hη₀
    (pslOddEta1 F E hq3 hη₀) (pslOddEta2 F E hq3 hη₀) (by omega) (by omega)
/-- Complex character attached to `p : PSL2OddCharThreeModFourParam (Fintype.card F)`. -/
noncomputable def pslOddCharOfThreeModFourParam (hq3 : Fintype.card F % 4 = 3) {ε η₀ : ℂ}
    (hε : IsPrimitiveRoot ε (Fintype.card F - 1)) (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1))
    (p : PSL2OddCharThreeModFourParam (Fintype.card F)) : PSL(2, F) → ℂ :=
  (pslOddRepOfThreeModFourParam F E hq3 hε hη₀ p).character
/-- Distinct parameters in `PSL2OddCharThreeModFourParam` give distinct characters (`q % 4 = 3`). -/
theorem pslOddCharOfThreeModFourParam_injective (hq3 : Fintype.card F % 4 = 3) {ε η₀ : ℂ}
    (hε : IsPrimitiveRoot ε (Fintype.card F - 1)) (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1)) :
    Function.Injective (pslOddCharOfThreeModFourParam F E hq3 hε hη₀) :=
  oddRepAux_char_injective F E _ _ (by omega) hε hη₀ _ _ _ _ (by simp; omega) (by simp; omega)
    (fun h => by have := congrArg (fun χ => (χ pslRepN).re) h; simp at this; norm_num at this)
    (fun h => by have := congrArg (fun χ => (χ pslRepN).re) h; simp at this; norm_num at this)
    fun h => by
      have := congrArg (fun χ => (χ pslRepN).im) h; simp at this
      linarith [Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Fintype.card_pos (α := F)))]
/-- Bijection from `PSL2OddCharThreeModFourParam` onto `Irr(PSL_2(F))` when `q ≡ 3 (mod 4)`. -/
noncomputable def pslOddIrreducibleCharactersEquivThreeModFour (hq3 : Fintype.card F % 4 = 3)
    {ε η₀ : ℂ} (hε : IsPrimitiveRoot ε (Fintype.card F - 1))
    (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1)) :
    PSL2OddCharThreeModFourParam (Fintype.card F) ≃ ↥(TauCeti.irreducibleCharacters ℂ PSL(2, F)) :=
  Equiv.ofBijective _ (oddRepAux_bijective F E _ _ (by omega) hε hη₀ _ _
    (simple_pslOddEta1 F E hq3 hη₀) (simple_pslOddEta2 F E hq3 hη₀) _ _
    (pslOddCharOfThreeModFourParam_injective F E hq3 hε hη₀) (pslConjClassEquivThreeModFour F E hq3)
    (by simp only [Fintype.card_sum, Fintype.card_unique, Fintype.card_coe, Nat.card_Icc]; omega))
/-- Coercion formula for `pslOddIrreducibleCharactersEquivThreeModFour`. -/
@[simp, grind =] theorem coe_pslOddIrreducibleCharactersEquivThreeModFour_apply
    (hq3 : Fintype.card F % 4 = 3) {ε η₀ : ℂ} (hε : IsPrimitiveRoot ε (Fintype.card F - 1))
    (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1))
    (p : PSL2OddCharThreeModFourParam (Fintype.card F)) :
    (pslOddIrreducibleCharactersEquivThreeModFour F E hq3 hε hη₀ p : PSL(2, F) → ℂ) =
      pslOddCharOfThreeModFourParam F E hq3 hε hη₀ p := by
  rw [pslOddIrreducibleCharactersEquivThreeModFour]; rfl
/-- Exhaustion of `TauCeti.irreducibleCharacters ℂ PSL(2, F)` when `q ≡ 3 (mod 4)`. -/
theorem irreducibleCharacters_psl_eq_of_three_mod_four (hq3 : Fintype.card F % 4 = 3) {ε η₀ : ℂ}
    (hε : IsPrimitiveRoot ε (Fintype.card F - 1)) (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1)) :
    TauCeti.irreducibleCharacters ℂ PSL(2, F) =
      Set.range (pslOddCharOfThreeModFourParam F E hq3 hε hη₀) :=
  irr_eq_range_of_equiv F (pslOddIrreducibleCharactersEquivThreeModFour F E hq3 hε hη₀) _
    (coe_pslOddIrreducibleCharactersEquivThreeModFour_apply F E hq3 hε hη₀)
/-- Six-family characterization of `TauCeti.irreducibleCharacters ℂ PSL(2, F)` (`q ≡ 3 (mod 4)`). -/
theorem mem_irreducibleCharacters_psl_of_three_mod_four_iff (hq3 : Fintype.card F % 4 = 3)
    {ε η₀ : ℂ} (hε : IsPrimitiveRoot ε (Fintype.card F - 1))
    (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1)) {χ : PSL(2, F) → ℂ} :
    χ ∈ TauCeti.irreducibleCharacters ℂ PSL(2, F) ↔ χ = 1 ∨ χ = (pslOddPsiQ F).character ∨
      (∃ (k : ℕ) (hk : Even k) (hk1 : 2 ≤ k) (hk2 : 2 * k < Fintype.card F - 1),
        χ = (pslOddPsiPlus F E hε hk hk1 hk2).character) ∨
      (∃ (j : ℕ) (hj : Even j) (hj1 : 2 ≤ j) (hj2 : 2 * j < Fintype.card F + 1),
        χ = (pslOddPsiMinus F E hη₀ hj hj1 hj2).character) ∨
      χ = (pslOddEta1 F E hq3 hη₀).character ∨ χ = (pslOddEta2 F E hq3 hη₀).character :=
  (irreducibleCharacters_psl_eq_of_three_mod_four F E hq3 hε hη₀) ▸
    mem_six_families_iff F E _ _ hε hη₀ _ _ _ (fun _ _ => by omega) _ (fun _ _ => by omega)
/-- Bundled `FDRep ℂ PSL(2, F)` attached to `PSL2OddCharOneModFourParam (Fintype.card F)`. -/
noncomputable def pslOddRepOfOneModFourParam (hq1 : Fintype.card F % 4 = 1) {ε η₀ : ℂ}
    (hε : IsPrimitiveRoot ε (Fintype.card F - 1)) (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1)) :
    PSL2OddCharOneModFourParam (Fintype.card F) → FDRep ℂ PSL(2, F) :=
  oddRepAux F E ((Fintype.card F - 5) / 4) ((Fintype.card F - 1) / 4) hε hη₀
    (pslOddXi1 F E hq1 hε) (pslOddXi2 F E hq1 hε)
    (by have := Fintype.one_lt_card (α := F); omega) (by omega)
/-- Complex character attached to `p : PSL2OddCharOneModFourParam (Fintype.card F)`. -/
noncomputable def pslOddCharOfOneModFourParam (hq1 : Fintype.card F % 4 = 1) {ε η₀ : ℂ}
    (hε : IsPrimitiveRoot ε (Fintype.card F - 1)) (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1))
    (p : PSL2OddCharOneModFourParam (Fintype.card F)) : PSL(2, F) → ℂ :=
  (pslOddRepOfOneModFourParam F E hq1 hε hη₀ p).character
/-- Distinct parameters in `PSL2OddCharOneModFourParam` give distinct characters (`q % 4 = 1`). -/
theorem pslOddCharOfOneModFourParam_injective (hq1 : Fintype.card F % 4 = 1) {ε η₀ : ℂ}
    (hε : IsPrimitiveRoot ε (Fintype.card F - 1)) (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1)) :
    Function.Injective (pslOddCharOfOneModFourParam F E hq1 hε hη₀) := by
  have hq5 : 5 ≤ Fintype.card F := by have := Fintype.one_lt_card (α := F); omega
  have hne1 {W : FDRep ℂ PSL(2, F)} (hd : 1 < Module.finrank ℂ W)
      (h : W.character = (pslOddPsiOne F).character) : False :=
    absurd ((Nat.cast_inj (R := ℂ)).mp ((FDRep.char_one W).symm.trans ((congrFun h 1).trans
      ((character_pslOddPsiOne F 1).trans Nat.cast_one.symm)))) (by omega)
  exact oddRepAux_char_injective F E _ _ (by omega) hε hη₀ _ _ _ _ (by simp; omega) (by simp; omega)
    (hne1 (by simp; omega)) (hne1 (by simp; omega)) fun h => by
      have := congrArg (fun χ => (χ pslRepN).re) h; simp at this
      linarith [Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Fintype.card_pos (α := F)))]
/-- Bijection from `PSL2OddCharOneModFourParam` onto `Irr(PSL_2(F))` when `q ≡ 1 (mod 4)`. -/
noncomputable def pslOddIrreducibleCharactersEquivOneModFour (hq1 : Fintype.card F % 4 = 1)
    {ε η₀ : ℂ} (hε : IsPrimitiveRoot ε (Fintype.card F - 1))
    (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1)) :
    PSL2OddCharOneModFourParam (Fintype.card F) ≃ ↥(TauCeti.irreducibleCharacters ℂ PSL(2, F)) :=
  Equiv.ofBijective _ (oddRepAux_bijective F E _ _ (by omega) hε hη₀ _ _
    (simple_pslOddXi1 F E hq1 hε) (simple_pslOddXi2 F E hq1 hε) _ _
    (pslOddCharOfOneModFourParam_injective F E hq1 hε hη₀) (pslConjClassEquivOneModFour F E hq1)
    (by have := Fintype.one_lt_card (α := F); simp only [Fintype.card_sum, Fintype.card_unique,
      Fintype.card_coe, Nat.card_Icc]; omega))
/-- Coercion of `pslOddIrreducibleCharactersEquivOneModFour` is `pslOddCharOfOneModFourParam`. -/
@[simp, grind =] theorem coe_pslOddIrreducibleCharactersEquivOneModFour_apply
    (hq1 : Fintype.card F % 4 = 1) {ε η₀ : ℂ} (hε : IsPrimitiveRoot ε (Fintype.card F - 1))
    (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1))
    (p : PSL2OddCharOneModFourParam (Fintype.card F)) :
    (pslOddIrreducibleCharactersEquivOneModFour F E hq1 hε hη₀ p : PSL(2, F) → ℂ) =
      pslOddCharOfOneModFourParam F E hq1 hε hη₀ p := by
  rw [pslOddIrreducibleCharactersEquivOneModFour]; rfl
/-- Exhaustion of `TauCeti.irreducibleCharacters ℂ PSL(2, F)` when `q ≡ 1 (mod 4)`. -/
theorem irreducibleCharacters_psl_eq_of_one_mod_four (hq1 : Fintype.card F % 4 = 1) {ε η₀ : ℂ}
    (hε : IsPrimitiveRoot ε (Fintype.card F - 1)) (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1)) :
    TauCeti.irreducibleCharacters ℂ PSL(2, F) =
      Set.range (pslOddCharOfOneModFourParam F E hq1 hε hη₀) :=
  irr_eq_range_of_equiv F (pslOddIrreducibleCharactersEquivOneModFour F E hq1 hε hη₀) _
    (coe_pslOddIrreducibleCharactersEquivOneModFour_apply F E hq1 hε hη₀)
/-- Six-family characterization of `TauCeti.irreducibleCharacters ℂ PSL(2, F)` (`q ≡ 1 (mod 4)`). -/
theorem mem_irreducibleCharacters_psl_of_one_mod_four_iff (hq1 : Fintype.card F % 4 = 1)
    {ε η₀ : ℂ} (hε : IsPrimitiveRoot ε (Fintype.card F - 1))
    (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1)) {χ : PSL(2, F) → ℂ} :
    χ ∈ TauCeti.irreducibleCharacters ℂ PSL(2, F) ↔ χ = 1 ∨ χ = (pslOddPsiQ F).character ∨
      (∃ (k : ℕ) (hk : Even k) (hk1 : 2 ≤ k) (hk2 : 2 * k < Fintype.card F - 1),
        χ = (pslOddPsiPlus F E hε hk hk1 hk2).character) ∨
      (∃ (j : ℕ) (hj : Even j) (hj1 : 2 ≤ j) (hj2 : 2 * j < Fintype.card F + 1),
        χ = (pslOddPsiMinus F E hη₀ hj hj1 hj2).character) ∨
      χ = (pslOddXi1 F E hq1 hε).character ∨ χ = (pslOddXi2 F E hq1 hε).character :=
  (irreducibleCharacters_psl_eq_of_one_mod_four F E hq1 hε hη₀) ▸
    have hq5 : 5 ≤ Fintype.card F := by have := Fintype.one_lt_card (α := F); omega
    mem_six_families_iff F E _ _ hε hη₀ _ _ _ (fun _ _ => by omega) _ (fun _ _ => by omega)
end Classification
section StarAndFaithfulness
/-- On any finite group `G`, `W.character g⁻¹ = star (W.character g)` for `W : FDRep ℂ G`. -/
theorem character_inv_eq_star {G : Type*} [Group G] [Finite G] (W : FDRep ℂ G) (g : G) :
    W.character g⁻¹ = star (W.character g) := by
  rw [← FDRep.character_ρ, ← Representation.conj_char, RCLike.star_def, FDRep.character_ρ]
/-- For every `ψ ∈ TauCeti.irreducibleCharacters ℂ G` on a finite group, `ψ g⁻¹ = star (ψ g)`. -/
theorem apply_inv_eq_star_of_mem_irreducibleCharacters {G : Type*} [Group G] [Finite G]
    {ψ : G → ℂ} (hψ : ψ ∈ TauCeti.irreducibleCharacters ℂ G) (g : G) : ψ g⁻¹ = star (ψ g) :=
  let ⟨_, ρ, _, h⟩ := TauCeti.mem_irreducibleCharacters_iff.mp hψ
  h ▸ character_inv_eq_star (FDRep.of ρ) g
private theorem fdRep_char_isConj {G : Type*} [Group G] (W : FDRep ℂ G) {x y : G}
    (hxy : IsConj x y) : W.character x = W.character y :=
  let ⟨c, hc⟩ := isConj_iff.mp hxy; hc ▸ (W.char_conj x c).symm
private theorem star_pow_add_inv_eq {ζ : ℂ} {N : ℕ} (hN : 0 < N) (hζ : IsPrimitiveRoot ζ N)
    (k : ℕ) (m : ℤ) : star ((ζ ^ k) ^ m + (ζ ^ k) ^ (-m)) = (ζ ^ k) ^ m + (ζ ^ k) ^ (-m) := by
  have h1 : (ζ ^ k) ^ N = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  have hs : star (ζ ^ k) = (ζ ^ k)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [RCLike.star_def,
    Complex.conj_mul', Complex.norm_eq_one_of_pow_eq_one h1 hN.ne', Complex.ofReal_one, one_pow])
  rw [star_add, star_zpow₀, star_zpow₀, hs, inv_zpow, ← zpow_neg, inv_zpow, ← zpow_neg, neg_neg,
    add_comm]
private theorem star_char_eq_of_rep {F : Type} [Field F] [Fintype F] (E : Type*) [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] (W₁ W₂ : FDRep ℂ PSL(2, F))
    (hI : star (W₁.character pslRepI) = W₂.character pslRepI)
    (hN : star (W₁.character pslRepN) = W₂.character pslRepN)
    (hNP : star (W₁.character (pslRepNPrime F E)) = W₂.character (pslRepNPrime F E))
    (hS : ∀ a ≤ Fintype.card F, (pslSplitGen F E) ^ (a : ℤ) ≠ (pslSplitGen F E) ^ (-(a : ℤ)) →
      star (W₁.character (pslRepS F E a)) = W₂.character (pslRepS F E a))
    (hT : ∀ b : ℤ, (((pslEllipticGen F E) ^ b : Eˣ) : E) ∉ Set.range (algebraMap F E) →
      star (W₁.character (pslRepT F E b)) = W₂.character (pslRepT F E b)) :
    star W₁.character = W₂.character := by
  ext g; rw [Pi.star_apply]
  have hs {x} (hc : IsConj g x) (hx : star (W₁.character x) = W₂.character x) :=
    (congrArg star (fdRep_char_isConj W₁ hc)).trans (hx.trans (fdRep_char_isConj W₂ hc).symm)
  by_cases hchar : ringChar F = 2
  · rcases exists_isConj_rep_of_even F E hchar g with hc | hc | ⟨a, ha1, _, hc⟩ | ⟨b, _, hb2, hc⟩
    exacts [hs hc hI, hs hc hN, hs hc (hS a (by omega) (splitGen_ne_neg_half F E ha1 (by omega))),
      hs hc (hT b (pslEllipticGen_zpow_notMem_range_of_even F E (ringChar_eq_two_iff_even_card.mp
        hchar) fun hd => by have := Int.le_of_dvd (by omega) hd; omega))]
  · obtain ⟨_, _⟩ := ringChar_ne_two_iff_odd_card.mp hchar
    rcases (show Fintype.card F % 4 = 1 ∨ Fintype.card F % 4 = 3 by omega) with hq1 | hq3
    · rcases exists_isConj_rep_of_one_mod_four F E hq1 g with
        hc | hc | hc | ⟨a, ha1, ha2, hc⟩ | ⟨b, hb1, _, hc⟩
      exacts [hs hc hI, hs hc hN, hs hc hNP, hs hc (hS a (by omega) (splitGen_ne_neg_quarter F E ha1
        ha2)), hs hc (hT b (ellipticGen_notMem_quarter F E hb1 (by omega)))]
    · rcases exists_isConj_rep_of_three_mod_four F E hq3 g with
        hc | hc | hc | ⟨a, ha1, _, hc⟩ | ⟨b, hb1, hb2, hc⟩
      exacts [hs hc hI, hs hc hN, hs hc hNP, hs hc (hS a (by omega) (splitGen_ne_neg_quarter F E
        ha1 (by omega))), hs hc (hT b (ellipticGen_notMem_quarter F E hb1 hb2))]
/-- Unapplied identity `(pslOddPsiOne F).character = 1`. -/
theorem character_pslOddPsiOne_eq_one (F : Type) [Field F] : (pslOddPsiOne F).character = 1 :=
  funext (character_pslOddPsiOne F)
/-- Complex conjugation fixes `(pslOddPsiOne F).character`. -/
@[simp] theorem star_character_pslOddPsiOne (F : Type) [Field F] :
    star (pslOddPsiOne F).character = (pslOddPsiOne F).character := by ext g; simp
/-- Complex conjugation fixes `(pslOddPsiQ F).character`. -/
@[simp] theorem star_character_pslOddPsiQ (F : Type) [Field F] [Fintype F] :
    star (pslOddPsiQ F).character = (pslOddPsiQ F).character :=
  star_char_eq_of_rep (QuadraticExt F) _ _ (by simp) (by simp) (by simp) (fun _ _ ha => by
    rw [character_pslOddPsiQ_pslRepS _ _ ha, star_one]) fun _ hb => by
    rw [character_pslOddPsiQ_pslRepT _ _ hb, star_neg, star_one]
section WithQuadExt
variable (F : Type) [Field F] [Fintype F] (E : Type*) [Field E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E]
/-- Complex conjugation fixes every principal-series character `(pslOddPsiPlus ...).character`. -/
@[simp] theorem star_character_pslOddPsiPlus {ε : ℂ} (hε : IsPrimitiveRoot ε (Fintype.card F - 1))
    {k : ℕ} (hk : Even k) (hk1 : 2 ≤ k) (hk2 : 2 * k < Fintype.card F - 1) :
    star (pslOddPsiPlus F E hε hk hk1 hk2).character =
      (pslOddPsiPlus F E hε hk hk1 hk2).character :=
  star_char_eq_of_rep E _ _ (by simp) (by simp) (by simp) (fun a _ ha =>
    character_pslOddPsiPlus_pslRepS F E hε hk hk1 hk2 ha ▸ star_pow_add_inv_eq (by omega) hε k a)
    fun _ hb => by rw [character_pslOddPsiPlus_pslRepT F E hε hk hk1 hk2 hb, star_zero]
/-- Complex conjugation fixes every cuspidal character `(pslOddPsiMinus ...).character`. -/
@[simp] theorem star_character_pslOddPsiMinus {η₀ : ℂ}
    (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1)) {j : ℕ} (hj : Even j) (hj1 : 2 ≤ j)
    (hj2 : 2 * j < Fintype.card F + 1) : star (pslOddPsiMinus F E hη₀ hj hj1 hj2).character =
      (pslOddPsiMinus F E hη₀ hj hj1 hj2).character :=
  star_char_eq_of_rep E _ _ (by simp) (by simp) (by simp) (fun _ _ ha => by
    rw [character_pslOddPsiMinus_pslRepS F E hη₀ hj hj1 hj2 ha, star_zero]) fun b hb => by
    rw [character_pslOddPsiMinus_pslRepT F E hη₀ hj hj1 hj2 hb, star_neg,
      star_pow_add_inv_eq (by omega) hη₀ j b]
/-- Complex conjugation swaps `pslOddEta1` to `pslOddEta2` when `q ≡ 3 (mod 4)`. -/
@[simp] theorem star_character_pslOddEta1 (hq3 : Fintype.card F % 4 = 3) {η₀ : ℂ}
    (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1)) :
    star (pslOddEta1 F E hq3 hη₀).character = (pslOddEta2 F E hq3 hη₀).character :=
  star_char_eq_of_rep E _ _ (by simp) (by simp [RCLike.star_def, Complex.conj_I]; ring)
    (by simp [RCLike.star_def, Complex.conj_I]) (fun _ _ ha => by simp
    [character_pslOddEta1_pslRepS F E hq3 hη₀ ha, character_pslOddEta2_pslRepS F E hq3 hη₀ ha])
    fun _ hb => by simp [character_pslOddEta1_pslRepT F E hq3 hη₀ hb,
      character_pslOddEta2_pslRepT F E hq3 hη₀ hb]
/-- Complex conjugation swaps `pslOddEta2` to `pslOddEta1` when `q ≡ 3 (mod 4)`. -/
@[simp] theorem star_character_pslOddEta2 (hq3 : Fintype.card F % 4 = 3) {η₀ : ℂ}
    (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1)) :
    star (pslOddEta2 F E hq3 hη₀).character = (pslOddEta1 F E hq3 hη₀).character := by
  rw [← star_character_pslOddEta1 F E hq3 hη₀, star_star]
private theorem star_xi_aux (W : FDRep ℂ PSL(2, F))
    (hI : W.character pslRepI = ((Fintype.card F : ℂ) + 1) / 2)
    (hN : star (W.character pslRepN) = W.character pslRepN)
    (hNP : star (W.character (pslRepNPrime F E)) = W.character (pslRepNPrime F E))
    (hS : ∀ a ≤ Fintype.card F, (pslSplitGen F E) ^ (a : ℤ) ≠ (pslSplitGen F E) ^ (-(a : ℤ)) →
      W.character (pslRepS F E a) = (-1 : ℂ) ^ (a : ℤ))
    (hT : ∀ b : ℤ, (((pslEllipticGen F E) ^ b : Eˣ) : E) ∉ Set.range (algebraMap F E) →
      W.character (pslRepT F E b) = 0) : star W.character = W.character :=
  star_char_eq_of_rep E W W (by rw [hI]; simp) hN hNP
    (fun a ha h => by simp [hS a ha h]) fun b hb => by rw [hT b hb, star_zero]
/-- Complex conjugation fixes `(pslOddXi1 F E hq1 hε).character` when `q ≡ 1 (mod 4)`. -/
@[simp] theorem star_character_pslOddXi1 (hq1 : Fintype.card F % 4 = 1) {ε : ℂ}
    (hε : IsPrimitiveRoot ε (Fintype.card F - 1)) :
    star (pslOddXi1 F E hq1 hε).character = (pslOddXi1 F E hq1 hε).character :=
  star_xi_aux F E _ (character_pslOddXi1_pslRepI F E hq1 hε) (by simp) (by simp)
    (fun _ _ => character_pslOddXi1_pslRepS F E hq1 hε) fun _ =>
      character_pslOddXi1_pslRepT F E hq1 hε
/-- Complex conjugation fixes `(pslOddXi2 F E hq1 hε).character` when `q ≡ 1 (mod 4)`. -/
@[simp] theorem star_character_pslOddXi2 (hq1 : Fintype.card F % 4 = 1) {ε : ℂ}
    (hε : IsPrimitiveRoot ε (Fintype.card F - 1)) :
    star (pslOddXi2 F E hq1 hε).character = (pslOddXi2 F E hq1 hε).character :=
  star_xi_aux F E _ (character_pslOddXi2_pslRepI F E hq1 hε) (by simp) (by simp)
    (fun _ _ => character_pslOddXi2_pslRepS F E hq1 hε) fun _ =>
      character_pslOddXi2_pslRepT F E hq1 hε
end WithQuadExt
/-- Simplicity of `PSL(2, F)` for every finite field `F` of cardinality `#F ≥ 4`. -/
theorem isSimpleGroup_psl_of_four_le (F : Type) [Field F] [Fintype F] (hq4 : 4 ≤ Fintype.card F) :
    IsSimpleGroup PSL(2, F) :=
  Matrix.ProjectiveSpecialLinearGroup.rank_two_simple (by rwa [Nat.card_eq_fintype_card])
/-- For `#F ≥ 4`, an irreducible complex character `χ` of `PSL(2, F)` is faithful iff `χ ≠ 1`. -/
theorem isFaithfulCharacter_iff_ne_one_of_four_le (F : Type) [Field F] [Fintype F]
    (hq4 : 4 ≤ Fintype.card F) {χ : PSL(2, F) → ℂ}
    (hχ : χ ∈ TauCeti.irreducibleCharacters ℂ PSL(2, F)) : IsFaithfulCharacter χ ↔ χ ≠ 1 :=
  @isFaithfulCharacter_iff_ne_one_of_isSimpleGroup _ _ _ (isSimpleGroup_psl_of_four_le F hq4) _ hχ
end StarAndFaithfulness
section CharacterPairing
private theorem pow_quarter_eq_neg_inv {R : Type*} [Field R] {u : Rˣ} {m : ℕ}
    (hm : 0 < m) (hord : orderOf u = 4 * m) : u ^ m = -(u ^ m)⁻¹ := by
  have hsq : ((u ^ (2 * m) : Rˣ) : R) ^ 2 = 1 := by rw [← Units.val_pow_eq_pow_val, ← pow_mul,
    show 2 * m * 2 = orderOf u by omega, pow_orderOf_eq_one, Units.val_one]
  have h2 : u ^ (2 * m) = -1 := (sq_eq_one_iff.mp hsq).elim (fun h1 => absurd (Nat.le_of_dvd
    (by omega) (hord ▸ orderOf_dvd_of_pow_eq_one (Units.ext h1))) (by omega))
    fun h1 => Units.ext (by simpa using h1)
  exact mul_right_cancel (b := u ^ m) (by rw [neg_mul, inv_mul_cancel, ← pow_add, ← two_mul, h2])
private theorem pow_four_mul_eq_one {R : Type*} [Ring R] {u : Rˣ} {k : ℕ}
    (h : u ^ k = -(u ^ k)⁻¹) : u ^ (4 * k) = 1 := by
  have h2 : u ^ (2 * k) = -1 := by
    rw [two_mul, pow_add]; simpa [neg_mul, inv_mul_cancel] using congrArg (· * u ^ k) h
  rw [show 4 * k = 2 * k * 2 by ring, pow_mul, h2, neg_one_sq]
private theorem cast_even_div_two {n : ℕ} (hdvd : 2 ∣ n) : ((n / 2 : ℕ) : ℂ) = (n : ℂ) / 2 := by
  obtain ⟨m, rfl⟩ := hdvd; rw [Nat.mul_div_right m two_pos]; push_cast; ring
private theorem sum_Icc_split_last {m : ℕ} (hm : 1 ≤ m) (u : ℕ → ℂ) :
    (∑ x : Finset.Icc 1 m, u x.1) = u m + ∑ x : Finset.Icc 1 (m - 1), u x.1 := by
  rw [Finset.sum_coe_sort (Finset.Icc 1 m) u, Finset.sum_coe_sort (Finset.Icc 1 (m - 1)) u, show
    Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) by ext x; simp; omega, Finset.sum_insert (by
    simp; omega)]
private theorem sum_Icc_const {F : Type} [Field F] (m : ℕ) (rep : ℕ → PSL(2, F))
    (g : PSL(2, F) → ℂ) {C : ℂ}
    (hC : ∀ x ∈ Finset.Icc 1 m, ((ConjClasses.mk (rep x)).carrier.ncard : ℂ) = C) :
    (∑ x : Finset.Icc 1 m, ((ConjClasses.mk (rep x.1)).carrier.ncard : ℂ) * g (rep x.1)) =
      C * ∑ x ∈ Finset.Icc 1 m, g (rep x) := by
  rw [Finset.sum_coe_sort (Finset.Icc 1 m) (fun x : ℕ => ((ConjClasses.mk (rep x)).carrier.ncard :
    ℂ) * g (rep x)), Finset.sum_congr rfl fun x hx => by rw [hC x hx], ← Finset.mul_sum]
section Helpers
variable {F : Type} [Field F] [Fintype F] (E : Type*) [Field E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E]
private theorem sum_S_lt (hchar : ringChar F ≠ 2) {A : ℕ} (hA : 4 * A < Fintype.card F - 1)
    (g : PSL(2, F) → ℂ) : (∑ a : Finset.Icc 1 A, ((ConjClasses.mk (pslRepS F E a.1)).carrier.ncard
      : ℂ) * g (pslRepS F E a.1)) = (Fintype.card F : ℂ) * ((Fintype.card F : ℂ) + 1) *
        ∑ a ∈ Finset.Icc 1 A, g (pslRepS F E a) :=
  sum_Icc_const A (fun a => pslRepS F E a) g fun a ha => by
    have ha1 := (Finset.mem_Icc.mp ha).1; have := (Finset.mem_Icc.mp ha).2
    have hne : (pslSplitGen F E) ^ (a : ℤ) ≠ ((pslSplitGen F E) ^ (a : ℤ))⁻¹ := by
      have h := splitGen_ne_neg_quarter F E ha1 (by omega); rwa [ne_eq, zpow_neg] at h
    rw [pslRepS_def, ncard_carrier_slDiag_of_char_ne_two_ne hchar hne fun h => by
      rw [zpow_natCast] at h; have := Nat.le_of_dvd (by omega) ((orderOf_pslSplitGen F E) ▸
      orderOf_dvd_of_pow_eq_one (pow_four_mul_eq_one h)); omega, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one]
private theorem sum_T_lt (hchar : ringChar F ≠ 2) {B : ℕ} (hB : 4 * B < Fintype.card F + 1)
    (g : PSL(2, F) → ℂ) : (∑ b : Finset.Icc 1 B, ((ConjClasses.mk (pslRepT F E b.1)).carrier.ncard
      : ℂ) * g (pslRepT F E b.1)) = (Fintype.card F : ℂ) * ((Fintype.card F : ℂ) - 1) *
        ∑ b ∈ Finset.Icc 1 B, g (pslRepT F E b) :=
  sum_Icc_const B (fun b => pslRepT F E b) g fun b hb => by
    have hb1 := (Finset.mem_Icc.mp hb).1; have := (Finset.mem_Icc.mp hb).2
    rw [ncard_carrier_pslRepT_of_trace_ne_zero F E hchar (ellipticGen_notMem_quarter F E hb1 (by
      omega)) fun htr0 => by
      have hE := htr0 ▸ algebraMap_pslEllipticTrace_eq_add_neg F E (b : ℤ)
      rw [map_zero, zpow_neg, zpow_natCast] at hE
      have hu : (pslEllipticGen F E) ^ b = -((pslEllipticGen F E) ^ b)⁻¹ := Units.ext <| by
        simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_inv_eq_inv_val]
        linear_combination -hE
      exact absurd (Nat.le_of_dvd (by omega) ((orderOf_pslEllipticGen F E) ▸
        orderOf_dvd_of_pow_eq_one (pow_four_mul_eq_one hu))) (by omega), Nat.cast_mul,
      Nat.cast_sub Fintype.card_pos, Nat.cast_one]
private noncomputable def oddClassRep (A B : ℕ) :
    Unit ⊕ Unit ⊕ Unit ⊕ ↥(Finset.Icc 1 A) ⊕ ↥(Finset.Icc 1 B) → PSL(2, F)
  | .inl _ => pslRepI | .inr (.inl _) => pslRepN | .inr (.inr (.inl _)) => pslRepNPrime F E
  | .inr (.inr (.inr (.inl a))) => pslRepS F E a.1 | .inr (.inr (.inr (.inr b))) => pslRepT F E b.1
private theorem pairing_odd_aux [Fintype PSL(2, F)] (hodd : Fintype.card F % 2 = 1) {A B : ℕ}
    (e : (Unit ⊕ Unit ⊕ Unit ⊕ ↥(Finset.Icc 1 A) ⊕ ↥(Finset.Icc 1 B)) ≃ ConjClasses PSL(2, F))
    (he : ∀ p, e p = ConjClasses.mk (oddClassRep E A B p)) {f ψ : PSL(2, F) → ℂ}
    (hf : ∀ x y, IsConj x y → f x = f y) (hψ : ψ ∈ TauCeti.irreducibleCharacters ℂ PSL(2, F)) :
    (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ x : PSL(2, F), f x * ψ x⁻¹ =
      2 / ((Fintype.card F : ℂ) ^ 3 - Fintype.card F) * (f pslRepI * star (ψ pslRepI) +
        ((Fintype.card F : ℂ) ^ 2 - 1) / 2 *
          (f pslRepN * star (ψ pslRepN) + f (pslRepNPrime F E) * star (ψ (pslRepNPrime F E))) +
        (∑ a : Finset.Icc 1 A, ((ConjClasses.mk (pslRepS F E a.1)).carrier.ncard : ℂ) *
          (f (pslRepS F E a.1) * star (ψ (pslRepS F E a.1)))) +
        (∑ b : Finset.Icc 1 B, ((ConjClasses.mk (pslRepT F E b.1)).carrier.ncard : ℂ) *
          (f (pslRepT F E b.1) * star (ψ (pslRepT F E b.1))))) := by
  classical obtain ⟨_, ρ, _, rfl⟩ := TauCeti.mem_irreducibleCharacters_iff.mp hψ
  simp_rw [apply_inv_eq_star_of_mem_irreducibleCharacters hψ]
  have hchar := ringChar_ne_two_of_mod_two hodd; let _ := Fintype.ofFinite (ConjClasses PSL(2, F))
  have hle2 : 1 ≤ Fintype.card F ^ 2 := Nat.one_le_pow 2 _ Fintype.card_pos
  have hcard : (Nat.card PSL(2, F) : ℂ) = ((Fintype.card F : ℂ) ^ 3 - Fintype.card F) / 2 := by
    have h2 := congrArg (Nat.cast (R := ℂ)) (two_mul_natCard_psl_of_char_ne_two F hchar)
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by nlinarith), Nat.cast_pow] at h2
    linear_combination h2 / 2
  obtain ⟨k, hk⟩ := ringChar_ne_two_iff_odd_card.mp hchar
  have hN2 : (((Fintype.card F ^ 2 - 1) / 2 : ℕ) : ℂ) = ((Fintype.card F : ℂ) ^ 2 - 1) / 2 := by
    rw [cast_even_div_two ⟨2 * k * (k + 1), by zify [hle2]; rw [hk]; push_cast; ring⟩,
      Nat.cast_sub hle2, Nat.cast_pow, Nat.cast_one]
  let Φ : TauCeti.ClassFunction ℂ PSL(2, F) := ⟨fun x => f x * star (ρ.character x),
    TauCeti.ClassFunction.mem_iff.mpr fun x h => by
      rw [hf _ _ (isConj_iff.mpr ⟨h, rfl⟩).symm, ρ.char_conj]⟩
  change (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ x : PSL(2, F), Φ.1 x = _
  rw [hcard, inv_div, TauCeti.ClassFunction.sum_eq_sum_conjClasses Φ, ← Equiv.sum_comp e]
  simp_rw [he, TauCeti.ClassFunction.toConjClasses_mk, Nat.card_coe_set_eq, Fintype.sum_sum_type,
    Fintype.sum_unique]; dsimp only [oddClassRep]
  rw [pslRepI_def, show (ConjClasses.mk (1 : PSL(2, F))).carrier = {1} by ext x; simp,
    Set.ncard_singleton, Nat.cast_one, one_mul, ← pslRepI_def,
    ncard_carrier_pslRepN_of_char_ne_two hchar, ncard_carrier_pslRepNPrime_of_char_ne_two F E hchar,
    hN2]; ring
end Helpers
variable (F : Type) [Field F] [Fintype F] [Fintype PSL(2, F)] (E : Type*) [Field E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E]
/-- Class-weighted normalized character-pairing formula when `q ≡ 3 (mod 4)`. -/
theorem characterPairing_psl_of_three_mod_four_eq (hq3 : Fintype.card F % 4 = 3)
    {f ψ : PSL(2, F) → ℂ} (hf : ∀ x y, IsConj x y → f x = f y)
    (hψ : ψ ∈ TauCeti.irreducibleCharacters ℂ PSL(2, F)) :
    (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g : PSL(2, F), f g * ψ g⁻¹ =
      2 / ((Fintype.card F : ℂ) ^ 3 - Fintype.card F) * (f pslRepI * star (ψ pslRepI) +
        ((Fintype.card F : ℂ) ^ 2 - 1) / 2 *
          (f pslRepN * star (ψ pslRepN) + f (pslRepNPrime F E) * star (ψ (pslRepNPrime F E))) +
        (Fintype.card F : ℂ) * ((Fintype.card F : ℂ) + 1) * ∑ a ∈
          Finset.Icc 1 ((Fintype.card F - 3) / 4), f (pslRepS F E a) * star (ψ (pslRepS F E a)) +
        (Fintype.card F : ℂ) * ((Fintype.card F : ℂ) - 1) * ∑ b ∈
          Finset.Icc 1 ((Fintype.card F - 3) / 4), f (pslRepT F E b) * star (ψ (pslRepT F E b)) +
        (Fintype.card F : ℂ) * ((Fintype.card F : ℂ) - 1) / 2 * f (pslRepT F E
          ((Fintype.card F + 1) / 4)) * star (ψ (pslRepT F E ((Fintype.card F + 1) / 4)))) := by
  have hc := ringChar_ne_two_of_mod_two (F := F) (by omega); set bm : ℕ := (Fintype.card F + 1) / 4
  have hbm := congrArg Units.val (pow_quarter_eq_neg_inv (m := bm) (by omega)
    ((orderOf_pslEllipticGen F E).trans (by omega)))
  have htr0 : pslEllipticTrace F E bm = 0 := (algebraMap F E).injective <| by
    rw [map_zero, algebraMap_pslEllipticTrace_eq_add_neg, zpow_neg, zpow_natCast]
    simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_inv_eq_inv_val] at hbm
    linear_combination hbm
  rw [pairing_odd_aux E (by omega) (pslConjClassEquivThreeModFour F E hq3) (by rintro (_ | _ | _ |
    _ | _) <;> simp [oddClassRep]) hf hψ, sum_S_lt E hc (by omega) (fun x => f x * star (ψ x)),
    sum_Icc_split_last (m := bm) (by omega) (fun b => ((ConjClasses.mk (pslRepT F E
    b)).carrier.ncard : ℂ) * (f (pslRepT F E b) * star (ψ (pslRepT F E b)))), show bm - 1 =
    (Fintype.card F - 3) / 4 by omega, sum_T_lt E hc (by omega) (fun x => f x * star (ψ x)),
    ncard_carrier_pslRepT_of_trace_eq_zero F E hc (ellipticGen_notMem_quarter F E (by omega) le_rfl)
    htr0, cast_even_div_two (Dvd.dvd.mul_left (show 2 ∣ Fintype.card F - 1 by omega) _),
    Nat.cast_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one, show ((bm : ℕ) : ℤ) =
    ((Fintype.card F : ℤ) + 1) / 4 by omega]; ring
/-- Class-weighted normalized character-pairing formula when `q ≡ 1 (mod 4)`. -/
theorem characterPairing_psl_of_one_mod_four_eq (hq1 : Fintype.card F % 4 = 1)
    {f ψ : PSL(2, F) → ℂ} (hf : ∀ x y, IsConj x y → f x = f y)
    (hψ : ψ ∈ TauCeti.irreducibleCharacters ℂ PSL(2, F)) :
    (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g : PSL(2, F), f g * ψ g⁻¹ =
      2 / ((Fintype.card F : ℂ) ^ 3 - Fintype.card F) * (f pslRepI * star (ψ pslRepI) +
        ((Fintype.card F : ℂ) ^ 2 - 1) / 2 *
          (f pslRepN * star (ψ pslRepN) + f (pslRepNPrime F E) * star (ψ (pslRepNPrime F E))) +
        (Fintype.card F : ℂ) * ((Fintype.card F : ℂ) + 1) * ∑ a ∈
          Finset.Icc 1 ((Fintype.card F - 5) / 4), f (pslRepS F E a) * star (ψ (pslRepS F E a)) +
        (Fintype.card F : ℂ) * ((Fintype.card F : ℂ) + 1) / 2 * f (pslRepS F E
          ((Fintype.card F - 1) / 4)) * star (ψ (pslRepS F E ((Fintype.card F - 1) / 4))) +
        (Fintype.card F : ℂ) * ((Fintype.card F : ℂ) - 1) * ∑ b ∈ Finset.Icc 1
          ((Fintype.card F - 1) / 4), f (pslRepT F E b) * star (ψ (pslRepT F E b))) := by
  have hq5 : 5 ≤ Fintype.card F := by have := Fintype.one_lt_card (α := F); omega
  have hc := ringChar_ne_two_of_mod_two (F := F) (by omega); set am : ℕ := (Fintype.card F - 1) / 4
  have hnc : (ConjClasses.mk (pslRepS F E am)).carrier.ncard = Fintype.card F *
      (Fintype.card F + 1) / 2 := pslRepS_def F E am ▸ ncard_carrier_slDiag_of_char_ne_two_eq hc
    (by have h := splitGen_ne_neg_quarter F E (a := am) (by omega) le_rfl
        rwa [ne_eq, zpow_neg] at h) ((zpow_natCast _ am).trans (pow_quarter_eq_neg_inv (m := am)
    (by omega) ((orderOf_pslSplitGen F E).trans (by omega))))
  rw [pairing_odd_aux E (by omega) (pslConjClassEquivOneModFour F E hq1) (by rintro (_ | _ | _ |
    _ | _) <;> simp [oddClassRep]) hf hψ, sum_Icc_split_last (m := am) (by omega) (fun a =>
    ((ConjClasses.mk (pslRepS F E a)).carrier.ncard : ℂ) * (f (pslRepS F E a) * star (ψ (pslRepS F E
    a)))), show am - 1 = (Fintype.card F - 5) / 4 by omega, sum_S_lt E hc (by omega) (fun x =>
    f x * star (ψ x)), sum_T_lt E hc (by omega) (fun x => f x * star (ψ x)), hnc, cast_even_div_two
    (Dvd.dvd.mul_left (show 2 ∣ Fintype.card F + 1 by omega) _), Nat.cast_mul, Nat.cast_add,
    Nat.cast_one, show ((am : ℕ) : ℤ) = ((Fintype.card F : ℤ) - 1) / 4 by omega]; ring
end CharacterPairing
end Papers.arxiv_2402_10467
