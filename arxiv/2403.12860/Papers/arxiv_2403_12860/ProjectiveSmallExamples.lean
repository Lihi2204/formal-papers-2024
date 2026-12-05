module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Saaltink, "Mutually orthogoval
   projective and affine spaces", arXiv:2403.12860 (v1), https://arxiv.org/abs/2403.12860. Original
   paper copyright (c) 2024 Mark Saaltink, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2403_12860.ProjectiveOrbit

import Mathlib.Data.Nat.Prime.Basic

/-!
# Small Projective Orthogoval Sets (`PG(4, F_2)`, `PG(6, F_2)`, `PG(4, F_3)`, `PG(4, F_4)`)

Formalizes the first four rows of `\label{thm:big-sets-pg}` (lines 365–395 of
`higher-dimensions.tex`): `6` mutually orthogoval $\mathrm{PG}(4, \mathbb{F}_2)$, `18` mutually
orthogoval $\mathrm{PG}(6, \mathbb{F}_2)$, `10` mutually orthogoval
$\mathrm{PG}(4, \mathbb{F}_3)$, and `3` mutually orthogoval $\mathrm{PG}(4, \mathbb{F}_4)$,
together with their generating $\Phi_{w^i}$ orthomorphisms under standard Lean axioms.

## Main declarations

- `PG(4, F_2)`: `exists_six_pg_four_f2_and_orths_of_card`,
  `exists_six_isMutuallyOrthogoval_pg_four_f2_of_card`,
  `exists_six_isMutuallyOrthogoval_pg_four_f2_on`,
  `exists_six_isMutuallyOrthogoval_pg_four_galoisField`.
- `PG(6, F_2)`: `exists_eighteen_pg_six_f2_and_orths_of_card`,
  `exists_eighteen_isMutuallyOrthogoval_pg_six_f2_of_card`,
  `exists_eighteen_isMutuallyOrthogoval_pg_six_f2_on`,
  `exists_eighteen_isMutuallyOrthogoval_pg_six_galoisField`.
- `PG(4, F_3)`: `exists_ten_pg_four_f3_and_orths_of_card`,
  `exists_ten_isMutuallyOrthogoval_pg_four_f3_of_card`,
  `exists_ten_isMutuallyOrthogoval_pg_four_f3_on`,
  `exists_ten_isMutuallyOrthogoval_pg_four_galoisField`.
- `PG(4, F_4)`: `exists_three_pg_four_f4_and_orths_of_card`,
  `exists_three_isMutuallyOrthogoval_pg_four_f4_of_card`,
  `exists_three_isMutuallyOrthogoval_pg_four_f4_on`,
  `exists_three_isMutuallyOrthogoval_pg_four_galoisField`.

## Source correspondence

- `higher-dimensions.tex`, Section 3
  (`\label{thm:big-sets-pg}`, lines 365–395): table rows `(2, 5)`, `(2, 7)`, `(3, 5)`, and
  `(4, 5)`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2403_12860

open scoped LinearAlgebra.Projectivization

/-! ### 1. Six Mutually Orthogoval `PG(4, F_2)` (`q = 2, r = 5, w ∈ {3, 11, 13, 17}, n = 5`) -/

private def exps25 : List ℕ :=
    [3, 5, 15]

private def seed25 : PackTree ℕ :=
    .node 16 .leaf .leaf

private def rep25 : PackTree (ℕ × ℕ × ℕ) :=
    .node (17, 16, 1) (.node (16, 16, 0) .leaf .leaf) (.node (65553, 16, 2) .leaf .leaf)

private def cov25 : PackTree (ℕ × ℕ × Bool) :=
    .node (65553, 65553, false) (.node (17, 17, false) (.node (16, 16, false) .leaf .leaf) (.node
    (65552, 16, true) .leaf .leaf)) (.node (69889, 65553, true) (.node (69888, 17, true) .leaf
    .leaf) .leaf)

private lemma pg25_irred : checkIrredPacked 2 16 5 257 2 = true := by decide
private lemma pg25_moore : checkMooreTree 2 16 5 257 1 4 exps25 seed25 = true := by decide
private lemma pg25_rep : checkRepTree 2 16 5 257 seed25 rep25 = true := by decide
private lemma pg25_cov : checkCovTree 2 16 5 257 rep25 cov25 = true := by decide
private lemma pg25_orb : checkOrbSlice 2 16 5 257 1 cov25 5 0 = true := by decide
private lemma pg25_ws :
    ([3, 11, 13, 17] : List ℕ).all (fun w => checkExpReduction (2 ^ 5 - 1) 2 5 5 w exps25) =
      true := by decide

/-- Table row `(q = 2, r = 5, w ∈ {3, 11, 13, 17}, n = 5)` of `\label{thm:big-sets-pg}`:
certifies `6` mutually orthogoval `PG(4, F)` spaces over any field `F` of cardinality `2` and
all tabulated `Φ_{w^i}` (`1 ≤ i ≤ 5`) orthomorphisms. -/
theorem exists_six_pg_four_f2_and_orths_of_card
    {F : Type*} [Field F] [Finite F] (hF : Nat.card F = 2) :
    (∃ calS : Finset (ProjectiveSpaceOn F 4 (ℙ F (Fin 5 → F))),
        calS.card = 6 ∧ ProjectiveSpaceOn.IsMutuallyOrthogoval
          (calS : Set (ProjectiveSpaceOn F 4 (ℙ F (Fin 5 → F))))) ∧
      (∀ w ∈ ([3, 11, 13, 17] : List ℕ),
        ∃ (L : Type) (_ : Field L) (_ : Finite L) (_ : Algebra F L)
          (eV : (Fin 5 → F) ≃ₗ[F] L)
          (hw : IsCoprime (w : ℤ) (Nat.card L - 1 : ℤ)),
          ∀ i : ℕ, 1 ≤ i → i ≤ 5 →
            (ProjectiveSpaceOn.ofLinearEquiv eV (Equiv.refl (ℙ F L))).IsOrthomorphism
              ((phiPerm (w : ℤ) hw) ^ i)) := by
  have hexps : ∀ exp ∈ exps25, exp < 2 ^ 4 :=
    fun exp hexp => of_decide_eq_true
      (List.all_eq_true.mp (by decide : exps25.all (· < 2 ^ 4) = true) exp hexp)
  exact exists_pg_and_orths_of_packed (F := F) (p := 2) (base := 16) (d := 5) (R := 257)
    (len := 4) (powPowIrr := 2) (powPowOrb := 5) (n := 5) hF (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) pg25_irred hexps
    seed25 rep25 cov25 pg25_moore pg25_rep pg25_cov (by decide) pg25_orb (by decide) pg25_ws

/-- Existence of `6` mutually orthogoval `PG(4, F)` spaces over any field `F` of cardinality `2`. -/
theorem exists_six_isMutuallyOrthogoval_pg_four_f2_of_card
    {F : Type*} [Field F] [Finite F] (hF : Nat.card F = 2) :
    ∃ calS : Finset (ProjectiveSpaceOn F 4 (ℙ F (Fin 5 → F))),
      calS.card = 6 ∧ ProjectiveSpaceOn.IsMutuallyOrthogoval
        (calS : Set (ProjectiveSpaceOn F 4 (ℙ F (Fin 5 → F)))) :=
  (exists_six_pg_four_f2_and_orths_of_card hF).1

/-- Point-set transport form of `exists_six_isMutuallyOrthogoval_pg_four_f2_of_card`. -/
theorem exists_six_isMutuallyOrthogoval_pg_four_f2_on
    {F X : Type*} [Field F] [Finite F] (hF : Nat.card F = 2) (eX : ℙ F (Fin 5 → F) ≃ X) :
    ∃ calS : Finset (ProjectiveSpaceOn F 4 X),
      calS.card = 6 ∧ ProjectiveSpaceOn.IsMutuallyOrthogoval
        (calS : Set (ProjectiveSpaceOn F 4 X)) :=
  let ⟨_, hcard, hmut⟩ := exists_six_isMutuallyOrthogoval_pg_four_f2_of_card hF
  ProjectiveSpaceOn.exists_finset_isMutuallyOrthogoval_of_equiv eX hcard hmut

/-- Six mutually orthogoval `PG(4, GaloisField 2 1)` spaces. -/
theorem exists_six_isMutuallyOrthogoval_pg_four_galoisField :
    ∃ calS : Finset (ProjectiveSpaceOn (GaloisField 2 1) 4 (ℙ (GaloisField 2 1)
      (Fin 5 → GaloisField 2 1))),
      calS.card = 6 ∧ ProjectiveSpaceOn.IsMutuallyOrthogoval
        (calS : Set (ProjectiveSpaceOn (GaloisField 2 1) 4 (ℙ (GaloisField 2 1)
          (Fin 5 → GaloisField 2 1)))) :=
  exists_six_isMutuallyOrthogoval_pg_four_f2_of_card
    (by rw [GaloisField.card 2 1 one_ne_zero, pow_one])

/-! ### 2. Eighteen Mutually Orthogoval `PG(6, F_2)` (`q = 2, r = 7, w ∈ {3, 7}, n = 17`) -/

private def exps27 : List ℕ :=
    [3, 5, 7, 9, 11, 19, 21, 23, 63]

private def seed27 : PackTree ℕ :=
    .node 4352 (.node 16 .leaf .leaf) (.node 69632 .leaf .leaf)

private def rep27 : PackTree (ℕ × ℕ × ℕ) :=
    .node (69632, 69632, 0) (.node (4352, 4352, 0) (.node (17, 16, 1) (.node (16, 16, 0) .leaf
    .leaf) .leaf) (.node (4353, 4352, 1) .leaf .leaf)) (.node (16777216, 16, 2) (.node
    (1052944, 69632, 2) (.node (69633, 69632, 1) .leaf .leaf) .leaf) (.node (16847121, 4352, 2)
    .leaf .leaf))

private def cov27 : PackTree (ℕ × ℕ × Bool) :=
    .node (1052945, 69632, true) (.node (69632, 69632, false) (.node (4352, 4352, false) (.node
    (17, 17, false) (.node (16, 16, false) .leaf .leaf) .leaf) (.node (4353, 4353, false) .leaf
    .leaf)) (.node (1048593, 69633, true) (.node (1048592, 1052944, true) (.node
    (69633, 69633, false) .leaf .leaf) .leaf) (.node (1052944, 1052944, false) .leaf .leaf)))
    (.node (16847120, 4352, true) (.node (16781584, 16847121, true) (.node (16777217, 16, true)
    (.node (16777216, 16777216, false) .leaf .leaf) .leaf) (.node (16781585, 4353, true) .leaf
    .leaf)) (.node (17895696, 17, true) (.node (16847121, 16847121, false) .leaf .leaf) (.node
    (17895697, 16777216, true) .leaf .leaf)))

private lemma pg27_irred : checkIrredPacked 2 16 7 17 3 = true := by decide
private lemma pg27_moore : checkMooreTree 2 16 7 17 1 6 exps27 seed27 = true := by decide
private lemma pg27_rep : checkRepTree 2 16 7 17 seed27 rep27 = true := by decide
private lemma pg27_cov : checkCovTree 2 16 7 17 rep27 cov27 = true := by decide
private lemma pg27_orb : checkOrbSlice 2 16 7 17 1 cov27 7 0 = true := by decide
private lemma pg27_ws :
    ([3, 7] : List ℕ).all (fun w => checkExpReduction (2 ^ 7 - 1) 2 7 17 w exps27) = true := by
  decide

/-- Table row `(q = 2, r = 7, w ∈ {3, 7}, n = 17)` of `\label{thm:big-sets-pg}`:
certifies `18` mutually orthogoval `PG(6, F)` spaces over any field `F` of cardinality `2` and
all tabulated `Φ_{w^i}` (`1 ≤ i ≤ 17`) orthomorphisms. -/
theorem exists_eighteen_pg_six_f2_and_orths_of_card
    {F : Type*} [Field F] [Finite F] (hF : Nat.card F = 2) :
    (∃ calS : Finset (ProjectiveSpaceOn F 6 (ℙ F (Fin 7 → F))),
        calS.card = 18 ∧ ProjectiveSpaceOn.IsMutuallyOrthogoval
          (calS : Set (ProjectiveSpaceOn F 6 (ℙ F (Fin 7 → F))))) ∧
      (∀ w ∈ ([3, 7] : List ℕ),
        ∃ (L : Type) (_ : Field L) (_ : Finite L) (_ : Algebra F L)
          (eV : (Fin 7 → F) ≃ₗ[F] L)
          (hw : IsCoprime (w : ℤ) (Nat.card L - 1 : ℤ)),
          ∀ i : ℕ, 1 ≤ i → i ≤ 17 →
            (ProjectiveSpaceOn.ofLinearEquiv eV (Equiv.refl (ℙ F L))).IsOrthomorphism
              ((phiPerm (w : ℤ) hw) ^ i)) := by
  have hexps : ∀ exp ∈ exps27, exp < 2 ^ 6 :=
    fun exp hexp => of_decide_eq_true
      (List.all_eq_true.mp (by decide : exps27.all (· < 2 ^ 6) = true) exp hexp)
  exact exists_pg_and_orths_of_packed (F := F) (p := 2) (base := 16) (d := 7) (R := 17)
    (len := 6) (powPowIrr := 3) (powPowOrb := 7) (n := 17) hF (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) pg27_irred hexps
    seed27 rep27 cov27 pg27_moore pg27_rep pg27_cov (by decide) pg27_orb (by decide) pg27_ws

/-- Existence of `18` mutually orthogoval `PG(6, F)` spaces over any field `F` of cardinality
`2`. -/
theorem exists_eighteen_isMutuallyOrthogoval_pg_six_f2_of_card
    {F : Type*} [Field F] [Finite F] (hF : Nat.card F = 2) :
    ∃ calS : Finset (ProjectiveSpaceOn F 6 (ℙ F (Fin 7 → F))),
      calS.card = 18 ∧ ProjectiveSpaceOn.IsMutuallyOrthogoval
        (calS : Set (ProjectiveSpaceOn F 6 (ℙ F (Fin 7 → F)))) :=
  (exists_eighteen_pg_six_f2_and_orths_of_card hF).1

/-- Point-set transport form of `exists_eighteen_isMutuallyOrthogoval_pg_six_f2_of_card`. -/
theorem exists_eighteen_isMutuallyOrthogoval_pg_six_f2_on
    {F X : Type*} [Field F] [Finite F] (hF : Nat.card F = 2) (eX : ℙ F (Fin 7 → F) ≃ X) :
    ∃ calS : Finset (ProjectiveSpaceOn F 6 X),
      calS.card = 18 ∧ ProjectiveSpaceOn.IsMutuallyOrthogoval
        (calS : Set (ProjectiveSpaceOn F 6 X)) :=
  let ⟨_, hcard, hmut⟩ := exists_eighteen_isMutuallyOrthogoval_pg_six_f2_of_card hF
  ProjectiveSpaceOn.exists_finset_isMutuallyOrthogoval_of_equiv eX hcard hmut

/-- Eighteen mutually orthogoval `PG(6, GaloisField 2 1)` spaces. -/
theorem exists_eighteen_isMutuallyOrthogoval_pg_six_galoisField :
    ∃ calS : Finset (ProjectiveSpaceOn (GaloisField 2 1) 6 (ℙ (GaloisField 2 1)
      (Fin 7 → GaloisField 2 1))),
      calS.card = 18 ∧ ProjectiveSpaceOn.IsMutuallyOrthogoval
        (calS : Set (ProjectiveSpaceOn (GaloisField 2 1) 6 (ℙ (GaloisField 2 1)
          (Fin 7 → GaloisField 2 1)))) :=
  exists_eighteen_isMutuallyOrthogoval_pg_six_f2_of_card
    (by rw [GaloisField.card 2 1 one_ne_zero, pow_one])

/-! ### 3. Ten Mutually Orthogoval `PG(4, F_3)` (`q = 3, r = 5, w ∈ {17, 19}, n = 9`) -/

private def exps35 : List ℕ :=
    [5, 7, 13, 17, 23, 31, 41, 43, 47]

private def seed35 : PackTree ℕ :=
    .node 1025 (.node 34 (.node 33 (.node 32 .leaf .leaf) .leaf) (.node 1024 .leaf .leaf)) (.node
    1057 (.node 1026 .leaf .leaf) (.node 33794 .leaf .leaf))

private def rep35 : PackTree (ℕ × ℕ × ℕ) :=
    .node (2050, 1024, 1) (.node (1024, 1024, 0) (.node (64, 34, 1) (.node (33, 33, 0) (.node
    (32, 32, 0) .leaf .leaf) (.node (34, 34, 0) .leaf .leaf)) (.node (66, 32, 1) (.node
    (65, 33, 1) .leaf .leaf) .leaf)) (.node (1057, 1057, 0) (.node (1026, 1026, 0) (.node
    (1025, 1025, 0) .leaf .leaf) .leaf) (.node (2049, 1025, 1) (.node (2048, 1026, 1) .leaf .leaf)
    .leaf))) (.node (1048577, 32, 2) (.node (32834, 1025, 2) (.node (32802, 1026, 2) (.node
    (2113, 1057, 1) .leaf .leaf) .leaf) (.node (67584, 33794, 1) (.node (33794, 33794, 0) .leaf
    .leaf) .leaf)) (.node (1115202, 33, 2) (.node (1082402, 34, 2) (.node (1081345, 1024, 2) .leaf
    .leaf) .leaf) (.node (2164738, 33794, 2) (.node (2098240, 1057, 2) .leaf .leaf) .leaf)))

private def cov35 : PackTree (ℕ × ℕ × Bool) :=
    .node (1048577, 1048577, false) (.node (2050, 2050, false) (.node (1024, 1024, false) (.node
    (64, 64, false) (.node (33, 33, false) (.node (32, 32, false) .leaf .leaf) (.node
    (34, 34, false) .leaf .leaf)) (.node (66, 66, false) (.node (65, 65, false) .leaf .leaf)
    .leaf)) (.node (1057, 1057, false) (.node (1026, 1026, false) (.node (1025, 1025, false) .leaf
    .leaf) .leaf) (.node (2049, 2049, false) (.node (2048, 2048, false) .leaf .leaf) .leaf)))
    (.node (33794, 33794, false) (.node (32802, 32802, false) (.node (32800, 2049, true) (.node
    (2113, 2113, false) .leaf .leaf) .leaf) (.node (32834, 32834, false) (.node
    (32832, 2050, true) .leaf .leaf) .leaf)) (.node (65600, 1026, true) (.node
    (65570, 1081345, true) (.node (65568, 1025, true) .leaf .leaf) .leaf) (.node
    (67584, 67584, false) (.node (65602, 32834, true) .leaf .leaf) .leaf)))) (.node
    (2097152, 1082402, true) (.node (1082368, 33794, true) (.node (1050658, 1057, true) (.node
    (1049664, 67584, true) (.node (1048578, 64, true) .leaf .leaf) .leaf) (.node
    (1081346, 2048, true) (.node (1081345, 1081345, false) .leaf .leaf) .leaf)) (.node
    (1115200, 66, true) (.node (1082402, 1082402, false) (.node (1082400, 65, true) .leaf .leaf)
    .leaf) (.node (1116161, 2113, true) (.node (1115202, 1115202, false) .leaf .leaf) .leaf)))
    (.node (2132002, 1048577, true) (.node (2099234, 2164738, true) (.node
    (2098240, 2098240, false) (.node (2097153, 32, true) .leaf .leaf) .leaf) (.node
    (2132000, 33, true) (.node (2130945, 2098240, true) .leaf .leaf) .leaf)) (.node
    (2164738, 2164738, false) (.node (2162689, 1024, true) (.node (2162688, 32802, true) .leaf
    .leaf) .leaf) (.node (2164802, 1115202, true) (.node (2164800, 34, true) .leaf .leaf)
    .leaf))))

private lemma pg35_irred : checkIrredPacked 3 32 5 34 4 = true := by decide
private lemma pg35_moore : checkMooreTree 3 32 5 34 1 6 exps35 seed35 = true := by decide
private lemma pg35_rep : checkRepTree 3 32 5 34 seed35 rep35 = true := by decide
private lemma pg35_cov : checkCovTree 3 32 5 34 rep35 cov35 = true := by decide
private lemma pg35_orb : checkOrbSlice 3 32 5 34 1 cov35 8 0 = true := by decide
private lemma pg35_ws :
    ([17, 19] : List ℕ).all (fun w => checkExpReduction (3 ^ 5 - 1) 3 5 9 w exps35) = true := by
  decide

/-- Table row `(q = 3, r = 5, w ∈ {17, 19}, n = 9)` of `\label{thm:big-sets-pg}`:
certifies `10` mutually orthogoval `PG(4, F)` spaces over any field `F` of cardinality `3` and
all tabulated `Φ_{w^i}` (`1 ≤ i ≤ 9`) orthomorphisms. -/
theorem exists_ten_pg_four_f3_and_orths_of_card
    {F : Type*} [Field F] [Finite F] (hF : Nat.card F = 3) :
    (∃ calS : Finset (ProjectiveSpaceOn F 4 (ℙ F (Fin 5 → F))),
        calS.card = 10 ∧ ProjectiveSpaceOn.IsMutuallyOrthogoval
          (calS : Set (ProjectiveSpaceOn F 4 (ℙ F (Fin 5 → F))))) ∧
      (∀ w ∈ ([17, 19] : List ℕ),
        ∃ (L : Type) (_ : Field L) (_ : Finite L) (_ : Algebra F L)
          (eV : (Fin 5 → F) ≃ₗ[F] L)
          (hw : IsCoprime (w : ℤ) (Nat.card L - 1 : ℤ)),
          ∀ i : ℕ, 1 ≤ i → i ≤ 9 →
            (ProjectiveSpaceOn.ofLinearEquiv eV (Equiv.refl (ℙ F L))).IsOrthomorphism
              ((phiPerm (w : ℤ) hw) ^ i)) := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hexps : ∀ exp ∈ exps35, exp < 2 ^ 6 :=
    fun exp hexp => of_decide_eq_true
      (List.all_eq_true.mp (by decide : exps35.all (· < 2 ^ 6) = true) exp hexp)
  exact exists_pg_and_orths_of_packed (F := F) (p := 3) (base := 32) (d := 5) (R := 34)
    (len := 6) (powPowIrr := 4) (powPowOrb := 8) (n := 9) hF (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) pg35_irred hexps
    seed35 rep35 cov35 pg35_moore pg35_rep pg35_cov (by decide) pg35_orb (by decide) pg35_ws

/-- Existence of `10` mutually orthogoval `PG(4, F)` spaces over any field `F` of cardinality
`3`. -/
theorem exists_ten_isMutuallyOrthogoval_pg_four_f3_of_card
    {F : Type*} [Field F] [Finite F] (hF : Nat.card F = 3) :
    ∃ calS : Finset (ProjectiveSpaceOn F 4 (ℙ F (Fin 5 → F))),
      calS.card = 10 ∧ ProjectiveSpaceOn.IsMutuallyOrthogoval
        (calS : Set (ProjectiveSpaceOn F 4 (ℙ F (Fin 5 → F)))) :=
  (exists_ten_pg_four_f3_and_orths_of_card hF).1

/-- Point-set transport form of `exists_ten_isMutuallyOrthogoval_pg_four_f3_of_card`. -/
theorem exists_ten_isMutuallyOrthogoval_pg_four_f3_on
    {F X : Type*} [Field F] [Finite F] (hF : Nat.card F = 3) (eX : ℙ F (Fin 5 → F) ≃ X) :
    ∃ calS : Finset (ProjectiveSpaceOn F 4 X),
      calS.card = 10 ∧ ProjectiveSpaceOn.IsMutuallyOrthogoval
        (calS : Set (ProjectiveSpaceOn F 4 X)) :=
  let ⟨_, hcard, hmut⟩ := exists_ten_isMutuallyOrthogoval_pg_four_f3_of_card hF
  ProjectiveSpaceOn.exists_finset_isMutuallyOrthogoval_of_equiv eX hcard hmut

/-- Ten mutually orthogoval `PG(4, GaloisField 3 1)` spaces. -/
theorem exists_ten_isMutuallyOrthogoval_pg_four_galoisField :
    ∃ calS : Finset (ProjectiveSpaceOn (GaloisField 3 1) 4 (ℙ (GaloisField 3 1)
      (Fin 5 → GaloisField 3 1))),
      calS.card = 10 ∧ ProjectiveSpaceOn.IsMutuallyOrthogoval
        (calS : Set (ProjectiveSpaceOn (GaloisField 3 1) 4 (ℙ (GaloisField 3 1)
          (Fin 5 → GaloisField 3 1)))) :=
  exists_ten_isMutuallyOrthogoval_pg_four_f3_of_card
    (by rw [GaloisField.card 3 1 one_ne_zero, pow_one])

/-! ### 4. Three Mutually Orthogoval `PG(4, F_4)` (`q = 4, r = 5, w = 7, n = 2`) -/

private def exps45 : List ℕ :=
    [7, 49]

private def seed45 : PackTree ℕ :=
    .node 1082400 (.node 33792 (.node 32768 (.node 1056 (.node 32 .leaf .leaf) .leaf) (.node 32800
    .leaf .leaf)) (.node 1049632 (.node 1048608 (.node 33824 .leaf .leaf) .leaf) (.node 1082368
    .leaf .leaf))) (.node 1108377632 (.node 34636832 (.node 34603008 (.node 33587200 .leaf .leaf)
    .leaf) (.node 1073775648 .leaf .leaf)) (.node 34360819712 (.node 34359771168 (.node
    34359738400 .leaf .leaf) .leaf) (.node 34360819744 .leaf .leaf)))

private def rep45 : PackTree (ℕ × ℕ × ℕ) :=
    .node (1073775649, 1073775648, 1) (.node (1048609, 1048608, 1) (.node (32800, 32800, 0) (.node
    (1057, 1056, 1) (.node (33, 32, 1) (.node (32, 32, 0) .leaf .leaf) (.node (1056, 1056, 0)
    .leaf .leaf)) (.node (32769, 32768, 1) (.node (32768, 32768, 0) .leaf .leaf) .leaf)) (.node
    (33824, 33824, 0) (.node (33792, 33792, 0) (.node (32801, 32800, 1) .leaf .leaf) (.node
    (33793, 33792, 1) .leaf .leaf)) (.node (1048608, 1048608, 0) (.node (33825, 33824, 1) .leaf
    .leaf) .leaf))) (.node (33587200, 33587200, 0) (.node (1082369, 1082368, 1) (.node
    (1049633, 1049632, 1) (.node (1049632, 1049632, 0) .leaf .leaf) (.node (1082368, 1082368, 0)
    .leaf .leaf)) (.node (1082401, 1082400, 1) (.node (1082400, 1082400, 0) .leaf .leaf) .leaf))
    (.node (34636832, 34636832, 0) (.node (34603008, 34603008, 0) (.node (33587201, 33587200, 1)
    .leaf .leaf) (.node (34603009, 34603008, 1) .leaf .leaf)) (.node (1073775648, 1073775648, 0)
    (.node (34636833, 34636832, 1) .leaf .leaf) .leaf)))) (.node (1099546230784, 1082400, 2)
    (.node (34359771168, 34359771168, 0) (.node (34359738368, 32768, 2) (.node
    (1108377632, 1108377632, 0) (.node (1074824193, 1049632, 2) .leaf .leaf) (.node
    (1108377633, 1108377632, 1) .leaf .leaf)) (.node (34359738401, 34359738400, 1) (.node
    (34359738400, 34359738400, 0) .leaf .leaf) .leaf)) (.node (34360819744, 34360819744, 0) (.node
    (34360819712, 34360819712, 0) (.node (34359771169, 34359771168, 1) .leaf .leaf) (.node
    (34360819713, 34360819712, 1) .leaf .leaf)) (.node (35468117025, 33792, 2) (.node
    (34360819745, 34360819744, 1) .leaf .leaf) .leaf))) (.node (35219805569056, 34636832, 2)
    (.node (35184406724640, 34603008, 2) (.node (1134979744769, 1056, 2) (.node
    (1100618957856, 33824, 2) .leaf .leaf) (.node (35184372089857, 32, 2) .leaf .leaf)) (.node
    (35218766431264, 34359738400, 2) (.node (35218766430240, 1082368, 2) .leaf .leaf) .leaf))
    (.node (36319318245409, 33587200, 2) (.node (36283917271073, 1048608, 2) (.node
    (36283884798977, 34360819712, 2) .leaf .leaf) .leaf) (.node (36319351799809, 1108377632, 2)
    (.node (36319350784032, 1073775648, 2) .leaf .leaf) .leaf))))

private def cov45 : PackTree (ℕ × ℕ × Bool) :=
    .node (35434529825, 36283917271073, true) (.node (1073775649, 1073775649, false) (.node
    (1048609, 1048609, false) (.node (32800, 32800, false) (.node (1057, 1057, false) (.node
    (33, 33, false) (.node (32, 32, false) .leaf .leaf) (.node (1056, 1056, false) .leaf .leaf))
    (.node (32769, 32769, false) (.node (32768, 32768, false) .leaf .leaf) .leaf)) (.node
    (33824, 33824, false) (.node (33792, 33792, false) (.node (32801, 32801, false) .leaf .leaf)
    (.node (33793, 33793, false) .leaf .leaf)) (.node (1048608, 1048608, false) (.node
    (33825, 33825, false) .leaf .leaf) .leaf))) (.node (33587200, 33587200, false) (.node
    (1082369, 1082369, false) (.node (1049633, 1049633, false) (.node (1049632, 1049632, false)
    .leaf .leaf) (.node (1082368, 1082368, false) .leaf .leaf)) (.node (1082401, 1082401, false)
    (.node (1082400, 1082400, false) .leaf .leaf) .leaf)) (.node (34636832, 34636832, false)
    (.node (34603008, 34603008, false) (.node (33587201, 33587201, false) .leaf .leaf) (.node
    (34603009, 34603009, false) .leaf .leaf)) (.node (1073775648, 1073775648, false) (.node
    (34636833, 34636833, false) .leaf .leaf) .leaf)))) (.node (34359771169, 34359771169, false)
    (.node (1108377632, 1108377632, false) (.node (1074824193, 1074824193, false) (.node
    (1074823169, 1074824193, true) (.node (1074823168, 1049633, true) .leaf .leaf) (.node
    (1074824192, 1049632, true) .leaf .leaf)) (.node (1107329025, 35218766430240, true) (.node
    (1107329024, 1082369, true) .leaf .leaf) .leaf)) (.node (34359738400, 34359738400, false)
    (.node (34359738368, 34359738368, false) (.node (1108377633, 1108377633, false) .leaf .leaf)
    (.node (34359738369, 32768, true) .leaf .leaf)) (.node (34359771168, 34359771168, false)
    (.node (34359738401, 34359738401, false) .leaf .leaf) .leaf))) (.node
    (34393326624, 36283884798977, true) (.node (34360819745, 34360819745, false) (.node
    (34360819713, 34360819713, false) (.node (34360819712, 34360819712, false) .leaf .leaf) (.node
    (34360819744, 34360819744, false) .leaf .leaf)) (.node (34360820737, 1108377633, true) (.node
    (34360820736, 36319351799809, true) .leaf .leaf) .leaf)) (.node (34394374144, 32801, true)
    (.node (34394342432, 34360819744, true) (.node (34393326625, 34360819713, true) .leaf .leaf)
    .leaf) (.node (35434529824, 1048609, true) (.node (35433514016, 34360819745, true) .leaf
    .leaf) .leaf))))) (.node (35218766430240, 35218766430240, false) (.node
    (1133871399969, 1082401, true) (.node (1099546230784, 1099546230784, false) (.node
    (35468117025, 35468117025, false) (.node (35467067393, 35468117025, true) (.node
    (35467067392, 33793, true) .leaf .leaf) (.node (35468117024, 33792, true) .leaf .leaf)) (.node
    (1099545214977, 36319350784032, true) (.node (1099545214976, 1073775649, true) .leaf .leaf)
    .leaf)) (.node (1133871398944, 35184406724640, true) (.node
    (1100618957856, 1100618957856, false) (.node (1099546230785, 1082400, true) .leaf .leaf)
    (.node (1100618957857, 33824, true) .leaf .leaf)) (.node (1133871399968, 1099546230784, true)
    (.node (1133871398945, 34603009, true) .leaf .leaf) .leaf))) (.node
    (35184406724640, 35184406724640, false) (.node (1134979744769, 1134979744769, false) (.node
    (1133904921633, 33587201, true) (.node (1133904921632, 36319318245409, true) .leaf .leaf)
    (.node (1134979744768, 1056, true) .leaf .leaf)) (.node
    (35184372089857, 35184372089857, false) (.node (35184372089856, 32, true) .leaf .leaf) .leaf))
    (.node (35185445864449, 32769, true) (.node (35185445864448, 34359738368, true) (.node
    (35184406724641, 34603008, true) .leaf .leaf) .leaf) (.node
    (35185479385121, 1100618957856, true) (.node (35185479385120, 33825, true) .leaf .leaf)
    .leaf)))) (.node (36283917271073, 36283917271073, false) (.node
    (35219806651425, 1134979744769, true) (.node (35219805569056, 35219805569056, false) (.node
    (35218766431264, 35218766431264, false) (.node (35218766430241, 1082368, true) .leaf .leaf)
    (.node (35218766431265, 34359738400, true) .leaf .leaf)) (.node (35219806651424, 1057, true)
    (.node (35219805569057, 34636832, true) .leaf .leaf) .leaf)) (.node
    (36283884798976, 34360819712, true) (.node (35219839156256, 35218766431264, true) (.node
    (35219839156224, 34359771168, true) .leaf .leaf) (.node (35219839156257, 34359738401, true)
    .leaf .leaf)) (.node (36283917271072, 1048608, true) (.node
    (36283884798977, 36283884798977, false) .leaf .leaf) .leaf))) (.node
    (36319350784032, 36319350784032, false) (.node (36319318245408, 33587200, true) (.node
    (36318277042176, 35219805569056, true) (.node (36284958507041, 32800, true) .leaf .leaf)
    (.node (36318277042177, 34636833, true) .leaf .leaf)) (.node
    (36319350751233, 34359771169, true) (.node (36319318245409, 36319318245409, false) .leaf
    .leaf) .leaf)) (.node (36319351799809, 36319351799809, false) (.node
    (36319351799808, 1108377632, true) (.node (36319350784033, 1073775648, true) .leaf .leaf)
    .leaf) (.node (36319351832577, 35184372089857, true) (.node (36319351832576, 33, true) .leaf
    .leaf) .leaf)))))

private lemma pg45_irred : checkIrredPacked 2 32 10 32769 5 = true := by decide
private lemma pg45_moore : checkMooreTree 2 32 10 32769 2 6 exps45 seed45 = true := by decide
private lemma pg45_rep : checkRepTree 2 32 10 32769 seed45 rep45 = true := by decide
private lemma pg45_cov : checkCovTree 2 32 10 32769 rep45 cov45 = true := by decide
private lemma pg45_orb0 : checkOrbSlice 2 32 10 32769 2 cov45 8 0 = true := by decide
private lemma pg45_orb1 : checkOrbSlice 2 32 10 32769 2 cov45 8 256 = true := by decide
private lemma pg45_orb2 : checkOrbSlice 2 32 10 32769 2 cov45 8 512 = true := by decide
private lemma pg45_orb3 : checkOrbSlice 2 32 10 32769 2 cov45 8 768 = true := by decide

private lemma pg45_orb : checkOrbSlice 2 32 10 32769 2 cov45 10 0 = true :=
  checkOrbSlice_succ _ _ _ _ _ _ _ _
    (checkOrbSlice_succ _ _ _ _ _ _ _ _ pg45_orb0 pg45_orb1)
    (checkOrbSlice_succ _ _ _ _ _ _ _ _ pg45_orb2 pg45_orb3)

private lemma pg45_ws :
    ([7] : List ℕ).all (fun w => checkExpReduction (2 ^ 10 - 1) 2 10 2 w exps45) = true := by
  decide

/-- Table row `(q = 4, r = 5, w = 7, n = 2)` of `\label{thm:big-sets-pg}`:
certifies `3` mutually orthogoval `PG(4, F)` spaces over any field `F` of cardinality `4` and
all tabulated `Φ_{w^i}` (`1 ≤ i ≤ 2`) orthomorphisms. -/
theorem exists_three_pg_four_f4_and_orths_of_card
    {F : Type*} [Field F] [Finite F] (hF : Nat.card F = 4) :
    (∃ calS : Finset (ProjectiveSpaceOn F 4 (ℙ F (Fin 5 → F))),
        calS.card = 3 ∧ ProjectiveSpaceOn.IsMutuallyOrthogoval
          (calS : Set (ProjectiveSpaceOn F 4 (ℙ F (Fin 5 → F))))) ∧
      (∀ w ∈ ([7] : List ℕ),
        ∃ (L : Type) (_ : Field L) (_ : Finite L) (_ : Algebra F L)
          (eV : (Fin 5 → F) ≃ₗ[F] L)
          (hw : IsCoprime (w : ℤ) (Nat.card L - 1 : ℤ)),
          ∀ i : ℕ, 1 ≤ i → i ≤ 2 →
            (ProjectiveSpaceOn.ofLinearEquiv eV (Equiv.refl (ℙ F L))).IsOrthomorphism
              ((phiPerm (w : ℤ) hw) ^ i)) := by
  have hexps : ∀ exp ∈ exps45, exp < 2 ^ 6 :=
    fun exp hexp => of_decide_eq_true
      (List.all_eq_true.mp (by decide : exps45.all (· < 2 ^ 6) = true) exp hexp)
  exact exists_pg_and_orths_of_packed_f4 (F := F) (base := 32) (r := 5) (R := 32769)
    (len := 6) (powPowIrr := 5) (powPowOrb := 10) (n := 2) hF (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) pg45_irred hexps
    seed45 rep45 cov45 pg45_moore pg45_rep pg45_cov (by decide) pg45_orb (by decide) pg45_ws

/-- Existence of `3` mutually orthogoval `PG(4, F)` spaces over any field `F` of cardinality `4`. -/
theorem exists_three_isMutuallyOrthogoval_pg_four_f4_of_card
    {F : Type*} [Field F] [Finite F] (hF : Nat.card F = 4) :
    ∃ calS : Finset (ProjectiveSpaceOn F 4 (ℙ F (Fin 5 → F))),
      calS.card = 3 ∧ ProjectiveSpaceOn.IsMutuallyOrthogoval
        (calS : Set (ProjectiveSpaceOn F 4 (ℙ F (Fin 5 → F)))) :=
  (exists_three_pg_four_f4_and_orths_of_card hF).1

/-- Point-set transport form of `exists_three_isMutuallyOrthogoval_pg_four_f4_of_card`. -/
theorem exists_three_isMutuallyOrthogoval_pg_four_f4_on
    {F X : Type*} [Field F] [Finite F] (hF : Nat.card F = 4) (eX : ℙ F (Fin 5 → F) ≃ X) :
    ∃ calS : Finset (ProjectiveSpaceOn F 4 X),
      calS.card = 3 ∧ ProjectiveSpaceOn.IsMutuallyOrthogoval
        (calS : Set (ProjectiveSpaceOn F 4 X)) :=
  let ⟨_, hcard, hmut⟩ := exists_three_isMutuallyOrthogoval_pg_four_f4_of_card hF
  ProjectiveSpaceOn.exists_finset_isMutuallyOrthogoval_of_equiv eX hcard hmut

/-- Three mutually orthogoval `PG(4, GaloisField 2 2)` spaces. -/
theorem exists_three_isMutuallyOrthogoval_pg_four_galoisField :
    ∃ calS : Finset (ProjectiveSpaceOn (GaloisField 2 2) 4 (ℙ (GaloisField 2 2)
      (Fin 5 → GaloisField 2 2))),
      calS.card = 3 ∧ ProjectiveSpaceOn.IsMutuallyOrthogoval
        (calS : Set (ProjectiveSpaceOn (GaloisField 2 2) 4 (ℙ (GaloisField 2 2)
          (Fin 5 → GaloisField 2 2)))) :=
  exists_three_isMutuallyOrthogoval_pg_four_f4_of_card
    (by rw [GaloisField.card 2 2 (by omega)]; norm_num)

end Papers.arxiv_2403_12860

end
