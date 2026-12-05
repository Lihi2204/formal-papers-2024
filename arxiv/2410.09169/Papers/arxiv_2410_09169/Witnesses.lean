module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksandr Kuznetsov, Emanuele Frontoni,
   Marco Arnesano, Kateryna Kuznetsova, "Efficient Zero-Knowledge Proofs for Set Membership in
   Blockchain-Based Sensor Networks: A Novel OR-Aggregation Approach", arXiv:2410.09169,
   https://arxiv.org/abs/2410.09169, DOI: https://doi.org/10.3390/jsan13060078. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.ZMod
public import Papers.arxiv_2410_09169.ECProtocol
public import Papers.arxiv_2410_09169.ORComposition
public import Papers.arxiv_2410_09169.RSAProtocol
import Mathlib.Tactic.FinCases

/-!
# Concrete Non-Degenerate Intended-Domain Witnesses (`arXiv:2410.09169`)

Unconditional, non-degenerate intended-domain witnesses certifying joint satisfiability of all
standing hypotheses in `Papers.arxiv_2410_09169` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Concrete prime-order elliptic curve over `𝔽₇`**: the short Weierstrass curve
   `E : y² = x³ + x + 1` over `ZMod 7` (`concreteCurve`), proved nonsingular
   (`4 * 1³ + 27 * 1² = 31 ≡ 3 ≠ 0 (mod 7)`), with explicit generator `G = (0, 1)`
   (`concreteGenerator`), exact group order `5` (`concreteCurve_equiv_zmod_five`), and
   `ZMod 5`-module structure (`concreteCurveModule`).
2. **Concrete elliptic-curve instantiation of Theorem 3 refutations**
   (`theorem_3_ec_refuted_on_concrete_curve`): on `E(𝔽₇)` with `S = {1, 2}`, completeness fails,
   `3 ∉ S` produces accepting transcripts for every challenge `c`, `ecOrAggExtract` fails
   special soundness, and every simulator fails `SpecialHVZK`.
3. **Concrete elliptic-curve witness for Theorem 1 (OR-composition)**
   (`theorem_1_nonvacuity_on_concrete_curve`): two Schnorr Sigma protocols on `E(𝔽₇)` with
   `Cslib.BitString 2` XOR challenges (`4 < 5`), simultaneously satisfying completeness, special
   soundness, and special HVZK for both `orProof` and `pairedOrProof`.
4. **Concrete RSA key witness (`concreteRSADesc`)**: distinct odd primes `p = 5`, `q = 7`,
   `N = 35`, `φ(35) = 24`, `e = 5`, `d = 5` satisfying `IsStandardRSAKey`, with nontrivial unit
   `g = 2 ∈ (ZMod 35)ˣ` (`concreteRSAGen`), instantiating all RSA refutations of Theorem 3
   (`theorem_3_rsa_refuted_on_concrete_key`).

## Main definitions

- `concreteCurve`, `concreteGenerator`, `concreteCurveGroup`, `concreteCurveModule`,
  `concreteCurve_equiv_zmod_five`.
- `bitString2ToZMod5`: injective embedding of 2-bit XOR challenges into `ZMod 5`.
- `concreteRSADesc`, `concreteRSAGen`.

## Main results

- `theorem_3_ec_refuted_on_concrete_curve`: unconditional EC Theorem 3 refutation on `E(𝔽₇)`.
- `theorem_1_nonvacuity_on_concrete_curve`: unconditional Theorem 1 witness on `E(𝔽₇)`.
- `theorem_3_rsa_refuted_on_concrete_key`: unconditional RSA Theorem 3 refutation on `N = 35`.
-/

public section

namespace Papers.arxiv_2410_09169

open Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.SigmaProtocol

/-! ### 1. Concrete Prime-Order Elliptic Curve `E : y² = x³ + x + 1` over `𝔽₇` (Order `5`) -/

/-- Explicit `Fact (Nat.Prime 5)` witness (kept as a theorem, not a global `Fact` instance). -/
theorem factPrimeFive : Fact (Nat.Prime 5) :=
  ⟨by decide⟩

/-- Explicit `Fact (Nat.Prime 7)` witness (kept as a theorem, not a global `Fact` instance). -/
theorem factPrimeSeven : Fact (Nat.Prime 7) :=
  ⟨by decide⟩

/-- Explicit `Field (ZMod 7)` structure derived from `factPrimeSeven`. -/
@[instance_reducible, expose] def fieldZMod7 : Field (ZMod 7) :=
  @ZMod.instField 7 factPrimeSeven

/-- The short Weierstrass elliptic curve `E : y² = x³ + x + 1` over `𝔽₇ = ZMod 7`
(Definition 3, `paper.md:161-166`). -/
abbrev concreteCurve : WeierstrassCurve (ZMod 7) :=
  shortWeierstrassCurve 1 1

/-- Explicit `AddCommGroup` structure on `E(𝔽₇) = concreteCurve.toAffine.Point`. -/
@[instance_reducible, expose] def concreteCurveGroup :
    AddCommGroup concreteCurve.toAffine.Point :=
  @WeierstrassCurve.Affine.Point.instAddCommGroup (ZMod 7) fieldZMod7 concreteCurve.toAffine _

/-- The short Weierstrass discriminant condition `4 * a₄³ + 27 * a₆² ≠ 0` holds for
`concreteCurve` in `𝔽₇`. -/
theorem concreteCurve_discriminant_ne_zero :
    4 * concreteCurve.a₄ ^ 3 + 27 * concreteCurve.a₆ ^ 2 ≠ 0 := by
  simp only [concreteCurve, shortWeierstrassCurve_a₄, shortWeierstrassCurve_a₆]
  decide

/-- `concreteCurve` has nonzero discriminant in `𝔽₇`. -/
theorem concreteCurve_Δ_ne_zero : concreteCurve.Δ ≠ 0 := by
  have h2 : (2 : ZMod 7) ≠ 0 := by decide
  have : Fact (Nat.Prime 7) := factPrimeSeven
  have hd : 4 * (1 : ZMod 7) ^ 3 + 27 * (1 : ZMod 7) ^ 2 ≠ 0 := by
    simpa only [concreteCurve, shortWeierstrassCurve_a₄, shortWeierstrassCurve_a₆] using
      concreteCurve_discriminant_ne_zero
  exact (shortWeierstrassCurve_Δ_ne_zero_iff h2 1 1).mpr hd

private theorem concreteCurve_nonsingular_0_1 : concreteCurve.toAffine.Nonsingular 0 1 := by
  have heq : (1 : ZMod 7) ^ 2 = 0 ^ 3 + 1 * 0 + 1 := by decide
  have : Fact (Nat.Prime 7) := factPrimeSeven
  rw [← WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero concreteCurve_Δ_ne_zero,
    shortWeierstrassCurve_equation_iff]
  exact heq

private theorem concreteCurve_nonsingular_2_5 : concreteCurve.toAffine.Nonsingular 2 5 := by
  have heq : (5 : ZMod 7) ^ 2 = 2 ^ 3 + 1 * 2 + 1 := by decide
  have : Fact (Nat.Prime 7) := factPrimeSeven
  rw [← WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero concreteCurve_Δ_ne_zero,
    shortWeierstrassCurve_equation_iff]
  exact heq

private theorem concreteCurve_nonsingular_2_2 : concreteCurve.toAffine.Nonsingular 2 2 := by
  have heq : (2 : ZMod 7) ^ 2 = 2 ^ 3 + 1 * 2 + 1 := by decide
  have : Fact (Nat.Prime 7) := factPrimeSeven
  rw [← WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero concreteCurve_Δ_ne_zero,
    shortWeierstrassCurve_equation_iff]
  exact heq

private theorem concreteCurve_nonsingular_0_6 : concreteCurve.toAffine.Nonsingular 0 6 := by
  have heq : (6 : ZMod 7) ^ 2 = 0 ^ 3 + 1 * 0 + 1 := by decide
  have : Fact (Nat.Prime 7) := factPrimeSeven
  rw [← WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero concreteCurve_Δ_ne_zero,
    shortWeierstrassCurve_equation_iff]
  exact heq

/-- The generator point `G = (0, 1)` on `E(𝔽₇)`. -/
def concreteGenerator : concreteCurve.toAffine.Point :=
  .some 0 1 concreteCurve_nonsingular_0_1

/-- The generator point `G = (0, 1)` is nonzero (distinct from the point at infinity `𝒪`). -/
theorem concreteGenerator_ne_zero : concreteGenerator ≠ 0 :=
  WeierstrassCurve.Affine.Point.some_ne_zero concreteCurve_nonsingular_0_1

private def concreteP2 : concreteCurve.toAffine.Point :=
  .some 2 5 concreteCurve_nonsingular_2_5

private def concreteP3 : concreteCurve.toAffine.Point :=
  .some 2 2 concreteCurve_nonsingular_2_2

private def concreteP4 : concreteCurve.toAffine.Point :=
  .some 0 6 concreteCurve_nonsingular_0_6

private theorem concreteGenerator_add_self :
    @Add.add _ concreteCurveGroup.toAdd concreteGenerator concreteGenerator = concreteP2 := by
  have h1ne : (1 : ZMod 7) ≠ -1 - 0 * 0 - 0 := by decide
  have h2_inv : (2 : ZMod 7) * 4 = 1 := by decide
  have hnum : (3 : ZMod 7) * 0 ^ 2 + 2 * 0 * 0 + 1 - 0 * 1 = 1 := by decide
  have hden : (1 : ZMod 7) - (-1 - 0 * 0 - 0) = 2 := by decide
  have hx_eq : (4 : ZMod 7) ^ 2 + 0 * 4 - 0 - 0 - 0 = 2 := by decide
  have hy_eq : -((4 : ZMod 7) * (2 - 0) + 1) - 0 * 2 - 0 = 5 := by decide
  let _ : Field (ZMod 7) := fieldZMod7
  have hinv2 : (2 : ZMod 7)⁻¹ = 4 := inv_eq_of_mul_eq_one_right h2_inv
  have hy : (1 : ZMod 7) ≠ concreteCurve.toAffine.negY 0 1 := by
    simpa only [concreteCurve, WeierstrassCurve.Affine.negY, shortWeierstrassCurve_a₁,
      shortWeierstrassCurve_a₃] using h1ne
  change concreteGenerator + concreteGenerator = concreteP2
  rw [concreteGenerator, concreteP2, WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy]
  simp only [WeierstrassCurve.Affine.Point.some.injEq]
  have hslope : concreteCurve.toAffine.slope 0 0 1 1 = 4 := by
    simp only [WeierstrassCurve.Affine.slope, WeierstrassCurve.Affine.negY, concreteCurve,
      shortWeierstrassCurve_a₁, shortWeierstrassCurve_a₂, shortWeierstrassCurve_a₃,
      shortWeierstrassCurve_a₄, ↓reduceIte, h1ne]
    rw [hnum, hden, one_div, hinv2]
  have haddX : concreteCurve.toAffine.addX 0 0 4 = 2 := by
    simp only [WeierstrassCurve.Affine.addX, concreteCurve, shortWeierstrassCurve_a₁,
      shortWeierstrassCurve_a₂]
    exact hx_eq
  constructor
  · rw [hslope, haddX]
  · rw [hslope, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
      WeierstrassCurve.Affine.negAddY, haddX]
    simp only [concreteCurve, shortWeierstrassCurve_a₁, shortWeierstrassCurve_a₃]
    exact hy_eq

private theorem concreteGenerator_add_P2 :
    @Add.add _ concreteCurveGroup.toAdd concreteGenerator concreteP2 = concreteP3 := by
  have hx : (0 : ZMod 7) ≠ 2 := by decide
  have hneg2_inv : (-2 : ZMod 7) * 3 = 1 := by decide
  have hnum : (1 : ZMod 7) - 5 = 3 := by decide
  have hden : (0 : ZMod 7) - 2 = -2 := by decide
  have hmul : (3 : ZMod 7) * 3 = 2 := by decide
  have hx_eq : (2 : ZMod 7) ^ 2 + 0 * 2 - 0 - 0 - 2 = 2 := by decide
  have hy_eq : -((2 : ZMod 7) * (2 - 0) + 1) - 0 * 2 - 0 = 2 := by decide
  let _ : Field (ZMod 7) := fieldZMod7
  have hinv : (-2 : ZMod 7)⁻¹ = 3 := inv_eq_of_mul_eq_one_right hneg2_inv
  change concreteGenerator + concreteP2 = concreteP3
  rw [concreteGenerator, concreteP2, concreteP3, WeierstrassCurve.Affine.Point.add_of_X_ne hx]
  simp only [WeierstrassCurve.Affine.Point.some.injEq]
  have hslope : concreteCurve.toAffine.slope 0 2 1 5 = 2 := by
    simp only [WeierstrassCurve.Affine.slope, hx, ↓reduceIte]
    rw [hnum, hden, div_eq_mul_inv, hinv, hmul]
  have haddX : concreteCurve.toAffine.addX 0 2 2 = 2 := by
    simp only [WeierstrassCurve.Affine.addX, concreteCurve, shortWeierstrassCurve_a₁,
      shortWeierstrassCurve_a₂]
    exact hx_eq
  constructor
  · rw [hslope, haddX]
  · rw [hslope, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
      WeierstrassCurve.Affine.negAddY, haddX]
    simp only [concreteCurve, shortWeierstrassCurve_a₁, shortWeierstrassCurve_a₃]
    exact hy_eq

private theorem concreteP4_eq_neg_gen : concreteP4 = -concreteGenerator := by
  rw [concreteGenerator, concreteP4, WeierstrassCurve.Affine.Point.neg_some]
  simp only [WeierstrassCurve.Affine.Point.some.injEq, true_and]
  simp only [WeierstrassCurve.Affine.negY, concreteCurve, shortWeierstrassCurve_a₁,
    shortWeierstrassCurve_a₃]
  decide

private theorem concreteP3_eq_neg_P2 : concreteP3 = -concreteP2 := by
  rw [concreteP2, concreteP3, WeierstrassCurve.Affine.Point.neg_some]
  simp only [WeierstrassCurve.Affine.Point.some.injEq, true_and]
  simp only [WeierstrassCurve.Affine.negY, concreteCurve, shortWeierstrassCurve_a₁,
    shortWeierstrassCurve_a₃]
  decide

private theorem concreteGenerator_two_smul :
    concreteCurveGroup.toAddMonoid.nsmul 2 concreteGenerator = concreteP2 := by
  let _ : AddCommGroup concreteCurve.toAffine.Point := concreteCurveGroup
  change (2 : ℕ) • concreteGenerator = concreteP2
  rw [two_nsmul]
  exact concreteGenerator_add_self

private theorem concreteGenerator_three_smul :
    concreteCurveGroup.toAddMonoid.nsmul 3 concreteGenerator = concreteP3 := by
  let _ : AddCommGroup concreteCurve.toAffine.Point := concreteCurveGroup
  change (3 : ℕ) • concreteGenerator = concreteP3
  have h3 : (3 : ℕ) • concreteGenerator =
      concreteGenerator + (2 : ℕ) • concreteGenerator := by
    rw [show (3 : ℕ) = 1 + 2 by decide, add_nsmul, one_nsmul]
  rw [h3]
  have h2 : (2 : ℕ) • concreteGenerator = concreteP2 := concreteGenerator_two_smul
  rw [h2]
  exact concreteGenerator_add_P2

private theorem concreteGenerator_five_smul :
    concreteCurveGroup.toAddMonoid.nsmul 5 concreteGenerator = 0 := by
  let _ : AddCommGroup concreteCurve.toAffine.Point := concreteCurveGroup
  change (5 : ℕ) • concreteGenerator = 0
  have h5 : (5 : ℕ) • concreteGenerator =
      (2 : ℕ) • concreteGenerator + (3 : ℕ) • concreteGenerator := by
    rw [show (5 : ℕ) = 2 + 3 by decide, add_nsmul]
  have h2 : (2 : ℕ) • concreteGenerator = concreteP2 := concreteGenerator_two_smul
  have h3 : (3 : ℕ) • concreteGenerator = concreteP3 := concreteGenerator_three_smul
  rw [h5, h2, h3, concreteP3_eq_neg_P2, add_neg_cancel]

private theorem concreteGenerator_four_smul :
    concreteCurveGroup.toAddMonoid.nsmul 4 concreteGenerator = concreteP4 := by
  let _ : AddCommGroup concreteCurve.toAffine.Point := concreteCurveGroup
  change (4 : ℕ) • concreteGenerator = concreteP4
  have h5 : (4 : ℕ) • concreteGenerator + concreteGenerator = 0 := by
    rw [← succ_nsmul]
    exact concreteGenerator_five_smul
  rw [concreteP4_eq_neg_gen]
  exact eq_neg_of_add_eq_zero_left h5

/-- Every point on `E(𝔽₇)` is one of the 5 multiples `k • concreteGenerator` (`0 ≤ k < 5`). -/
theorem concreteCurve_point_classification (P : concreteCurve.toAffine.Point) :
    P = 0 ∨ P = concreteGenerator ∨
      P = concreteCurveGroup.toAddMonoid.nsmul 2 concreteGenerator ∨
      P = concreteCurveGroup.toAddMonoid.nsmul 3 concreteGenerator ∨
      P = concreteCurveGroup.toAddMonoid.nsmul 4 concreteGenerator := by
  cases P with
  | zero => exact Or.inl rfl
  | some x y h =>
    have heq : y ^ 2 = x ^ 3 + 1 * x + 1 :=
      (shortWeierstrassCurve_equation_iff 1 1 x y).mp h.1
    fin_cases x <;> fin_cases y
    all_goals first
      | (exfalso; revert heq; decide)
      | (right; left; rfl)
      | (right; right; right; right; rw [concreteGenerator_four_smul]; rfl)
      | (right; right; left; rw [concreteGenerator_two_smul]; rfl)
      | (right; right; right; left; rw [concreteGenerator_three_smul]; rfl)

/-- Every point `P` on `E(𝔽₇)` has order dividing `5`: `5 • P = 0`. -/
theorem concreteCurve_five_smul (P : concreteCurve.toAffine.Point) :
    concreteCurveGroup.toAddMonoid.nsmul 5 P = 0 := by
  let _ : AddCommGroup concreteCurve.toAffine.Point := concreteCurveGroup
  change (5 : ℕ) • P = 0
  rcases concreteCurve_point_classification P with rfl | rfl | rfl | rfl | rfl
  · simp
  · exact concreteGenerator_five_smul
  · change (5 : ℕ) • ((2 : ℕ) • concreteGenerator) = 0
    rw [smul_comm]
    have h5 : (5 : ℕ) • concreteGenerator = 0 := concreteGenerator_five_smul
    rw [h5, smul_zero]
  · change (5 : ℕ) • ((3 : ℕ) • concreteGenerator) = 0
    rw [smul_comm]
    have h5 : (5 : ℕ) • concreteGenerator = 0 := concreteGenerator_five_smul
    rw [h5, smul_zero]
  · change (5 : ℕ) • ((4 : ℕ) • concreteGenerator) = 0
    rw [smul_comm]
    have h5 : (5 : ℕ) • concreteGenerator = 0 := concreteGenerator_five_smul
    rw [h5, smul_zero]

/-- The `ZMod 5`-module structure on the elliptic curve group `E(𝔽₇)` of prime order `5`
(kept as a plain `def`, not a global orphan instance). -/
@[instance_reducible, expose] def concreteCurveModule :
    @Module (ZMod 5) concreteCurve.toAffine.Point _ concreteCurveGroup.toAddCommMonoid :=
  @AddCommGroup.zmodModule 5 concreteCurve.toAffine.Point concreteCurveGroup
    concreteCurve_five_smul

/-- Group isomorphism `ZMod 5 ≃+ E(𝔽₇)` sending `k ↦ k • concreteGenerator`, certifying that
`E(𝔽₇)` is a cyclic elliptic curve group of prime order `5` generated by `(0, 1)`. -/
noncomputable def concreteCurve_equiv_zmod_five :
    @AddEquiv (ZMod 5) concreteCurve.toAffine.Point _ concreteCurveGroup.toAdd :=
  let _ : AddCommGroup concreteCurve.toAffine.Point := concreteCurveGroup
  let _ : Module (ZMod 5) concreteCurve.toAffine.Point := concreteCurveModule
  let f : ZMod 5 →+ concreteCurve.toAffine.Point :=
    { toFun := fun k ↦ k • concreteGenerator
      map_zero' := zero_smul (ZMod 5) concreteGenerator
      map_add' := fun a b ↦ add_smul a b concreteGenerator }
  AddEquiv.ofBijective f <| by
    have : Fact (Nat.Prime 5) := factPrimeFive
    constructor
    · intro a b hab
      have hsub : (a - b) • concreteGenerator = 0 := by
        rw [sub_smul]
        exact sub_eq_zero.mpr hab
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right concreteGenerator_ne_zero)
    · intro P
      rcases concreteCurve_point_classification P with rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, zero_smul (ZMod 5) concreteGenerator⟩
      · exact ⟨1, one_smul (ZMod 5) concreteGenerator⟩
      · exact ⟨2, by
          change ((2 : ℕ) : ZMod 5) • concreteGenerator = (2 : ℕ) • concreteGenerator
          exact Nat.cast_smul_eq_nsmul (ZMod 5) 2 concreteGenerator⟩
      · exact ⟨3, by
          change ((3 : ℕ) : ZMod 5) • concreteGenerator = (3 : ℕ) • concreteGenerator
          exact Nat.cast_smul_eq_nsmul (ZMod 5) 3 concreteGenerator⟩
      · exact ⟨4, by
          change ((4 : ℕ) : ZMod 5) • concreteGenerator = (4 : ℕ) • concreteGenerator
          exact Nat.cast_smul_eq_nsmul (ZMod 5) 4 concreteGenerator⟩

/-! ### 2. Concrete Elliptic-Curve Instantiation of Theorem 3 Refutations -/

/-- **Unconditional concrete elliptic-curve refutation of Theorem 3 (EC variant)**
(`paper.md:308-315`): on the genuine nonsingular elliptic curve `E : y² = x³ + x + 1` over `𝔽₇`
(prime order `5`, generator `G = (0, 1)`) and the 2-element set `S = {1, 2} ⊆ ZMod 5`:
1. Completeness fails (`¬ Complete`);
2. The non-member `3 ∉ S` produces accepting transcripts for every challenge `c`;
3. The paper's extractor `ecOrAggExtract` fails special soundness;
4. Special HVZK fails for *every* simulator `sim`. -/
theorem theorem_3_ec_refuted_on_concrete_curve :
    let S : Finset (ZMod 5) := {1, 2}
    let P := @ecOrAggProtocol 5 factPrimeFive concreteCurve.toAffine.Point
      concreteCurveGroup concreteCurveModule _ concreteGenerator
    let R := @ecSetMembershipRel 5 factPrimeFive concreteCurve.toAffine.Point
      concreteCurveGroup concreteCurveModule concreteGenerator S
    let Y := @ecSetup 5 factPrimeFive concreteCurve.toAffine.Point
      concreteCurveGroup concreteCurveModule concreteGenerator S
    ¬ P.Complete R ∧
      ((3 : ZMod 5) ∉ S ∧
        ∀ c : ZMod 5, ∀ tz ∈ (P.transcript 3 Y c).support, P.Accepts Y tz.1 c tz.2) ∧
      ¬ P.SpecialSoundness R (ecOrAggExtract 5) ∧
      ∀ sim : concreteCurve.toAffine.Point → ZMod 5 →
          PMF (concreteCurve.toAffine.Point × ZMod 5),
        ¬ P.SpecialHVZK R sim := by
  let S : Finset (ZMod 5) := {1, 2}
  have hcard : S.card = 2 := Finset.card_pair (by decide : (1 : ZMod 5) ≠ 2)
  have hsum_not : (∑ s ∈ S, s) ∉ S := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact @theorem_3_ec_completeness_false 5 factPrimeFive concreteCurve.toAffine.Point
      concreteCurveGroup concreteCurveModule _ concreteGenerator concreteGenerator_ne_zero S
      (by omega)
  · exact @theorem_3_ec_nonmember_forgery_odd_prime 5 factPrimeFive concreteCurve.toAffine.Point
      concreteCurveGroup concreteCurveModule _ concreteGenerator (by omega)
  · exact @theorem_3_ec_paper_extractor_fails 5 factPrimeFive concreteCurve.toAffine.Point
      concreteCurveGroup concreteCurveModule _ concreteGenerator S hsum_not
  · intro sim
    exact @theorem_3_ec_specialHVZK_false 5 factPrimeFive concreteCurve.toAffine.Point
      concreteCurveGroup concreteCurveModule _ concreteGenerator concreteGenerator_ne_zero S
      (by omega) sim

/-! ### 3. Concrete Elliptic-Curve Non-Vacuity Witness for Theorem 1 (OR-Composition) -/

/-- Injective embedding of 2-bit XOR challenges `Cslib.BitString 2` (`4` elements) into `ZMod 5`.
-/
def bitString2ToZMod5 : Cslib.BitString 2 ↪ ZMod 5 where
  toFun b := ((Cslib.BitString.equivFin 2 b : ℕ) : ZMod 5)
  inj' := by
    intro a b hab
    apply (Cslib.BitString.equivFin 2).injective
    apply Fin.ext
    have ha : (Cslib.BitString.equivFin 2 a : ℕ) < 5 :=
      lt_trans (Cslib.BitString.equivFin 2 a).isLt (by decide)
    have hb : (Cslib.BitString.equivFin 2 b : ℕ) < 5 :=
      lt_trans (Cslib.BitString.equivFin 2 b).isLt (by decide)
    have hval := congrArg ZMod.val hab
    rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hval

/-- **Concrete non-vacuity witness for Theorem 1 (OR-composition)** (`paper.md:196-205`):
composing two Schnorr Sigma protocols on the genuine prime-order elliptic curve `E(𝔽₇)` with
`Cslib.BitString 2` XOR challenges simultaneously satisfies completeness, special soundness, and
special HVZK for both `orProof` and `pairedOrProof`. -/
theorem theorem_1_nonvacuity_on_concrete_curve :
    let P := @SigmaProtocol.schnorr 5 _ concreteCurve.toAffine.Point (Cslib.BitString 2)
      concreteCurveGroup concreteCurveModule _ bitString2ToZMod5 concreteGenerator
    let R : ZMod 5 → concreteCurve.toAffine.Point → Prop :=
      fun w Y ↦ @SMul.smul (ZMod 5) concreteCurve.toAffine.Point concreteCurveModule.toSMul
        w concreteGenerator = Y
    let sim := @SigmaProtocol.linearSimulate 5 (ZMod 5) concreteCurve.toAffine.Point
      concreteCurve.toAffine.Point (Cslib.BitString 2) _ _ _ concreteCurveGroup
      concreteCurveModule
      (fun _ ↦ @LinearMap.toSpanSingleton (ZMod 5) concreteCurve.toAffine.Point _
        concreteCurveGroup.toAddCommMonoid concreteCurveModule concreteGenerator)
      id bitString2ToZMod5
    let ext := @SigmaProtocol.linearExtract 5 (ZMod 5) concreteCurve.toAffine.Point
      concreteCurve.toAffine.Point (Cslib.BitString 2) _ _ bitString2ToZMod5
    (SigmaProtocol.orProof P P sim sim).Complete (SigmaProtocol.orRelation R R) ∧
      (SigmaProtocol.orProof P P sim sim).SpecialSoundness (SigmaProtocol.orRelation R R)
        (SigmaProtocol.orExtract ext ext) ∧
      (SigmaProtocol.orProof P P sim sim).SpecialHVZK (SigmaProtocol.orRelation R R)
        (SigmaProtocol.orSimulate sim sim) ∧
      (pairedOrProof R P P sim sim).Complete (pairedOrRelation R R) ∧
      (pairedOrProof R P P sim sim).SpecialSoundness (pairedOrRelation R R)
        (pairedOrExtract ext ext) ∧
      (pairedOrProof R P P sim sim).SpecialHVZK (pairedOrRelation R R)
        (pairedOrSimulate sim sim) := by
  have hcomp := @SigmaProtocol.schnorr_complete 5 _ concreteCurve.toAffine.Point
    (Cslib.BitString 2) concreteCurveGroup concreteCurveModule _ bitString2ToZMod5
    concreteGenerator
  have hss := @SigmaProtocol.schnorr_specialSoundness 5 _ concreteCurve.toAffine.Point
    (Cslib.BitString 2) concreteCurveGroup concreteCurveModule _ bitString2ToZMod5
    concreteGenerator factPrimeFive
  have hzk := @SigmaProtocol.schnorr_specialHVZK 5 _ concreteCurve.toAffine.Point
    (Cslib.BitString 2) concreteCurveGroup concreteCurveModule _ bitString2ToZMod5
    concreteGenerator
  exact ⟨theorem_1_or_composition_complete hcomp hcomp hzk hzk,
    theorem_1_or_composition_specialSoundness hss hss,
    theorem_1_or_composition_specialHVZK hzk hzk,
    theorem_1_paired_or_complete hcomp hcomp hzk hzk,
    theorem_1_paired_or_specialSoundness hss hss,
    theorem_1_paired_or_specialHVZK hzk hzk⟩

/-! ### 4. Concrete RSA Key Witness (`N = 5 * 7 = 35`) and Theorem 3 RSA Refutations -/

/-- Concrete RSA key with distinct odd primes `p = 5`, `q = 7`, modulus `N = 35`, totient
`φ(35) = 24`, public exponent `e = 5`, and private exponent `d = 5` (Definition 1,
`paper.md:142-151`). -/
@[expose] def concreteRSADesc : RSADesc where
  p := 5
  q := 7
  e := 5
  d := 5
  hp := by decide
  hq := by decide
  hpq := by decide
  he := by decide
  hed := by decide

/-- `concreteRSADesc` satisfies the standard exponent range `1 < e < φ(N)` of Definition 1. -/
theorem concreteRSADesc_isStandard : IsStandardRSAKey concreteRSADesc := by
  rw [isStandardRSAKey_iff]
  decide

/-- Concrete nontrivial unit `g = 2 ∈ (ZMod 35)ˣ` (inverse `18`, order `12`). -/
def concreteRSAGen : (ZMod concreteRSADesc.modulus)ˣ where
  val := 2
  inv := 18
  val_inv := by decide
  inv_val := by decide

/-- **Unconditional concrete RSA refutation of Theorem 3 (RSA variant)** (`paper.md:308-315`):
on the genuine standard RSA key `concreteRSADesc` (`p = 5, q = 7, N = 35, φ(35) = 24, e = d = 5`),
base unit `g = 2 ∈ (ZMod 35)ˣ`, and set `S = {1, 2}`:
1. `(ZMod 35)ˣ` is not cyclic (no generator of `ℤ_N*` exists);
2. Completeness fails on `S = {1, 2}`;
3. The non-member `3 ∉ S` produces accepting transcripts for every challenge `c`;
4. `c = 2 ≠ 0` in `ZMod 24` has non-unit difference `2 - 0`, so `(c - c')⁻¹ mod φ(N)` fails;
5. Special HVZK fails for *every* simulator `sim`. -/
theorem theorem_3_rsa_refuted_on_concrete_key :
    ¬ IsCyclic (ZMod concreteRSADesc.modulus)ˣ ∧
      ¬ (rsaOrAggProtocol concreteRSADesc concreteRSAGen).Complete
        (rsaSetMembershipRel concreteRSADesc concreteRSAGen {1, 2}) ∧
      ((3 : ℕ) ∉ ({1, 2} : Finset ℕ) ∧
        ∀ c : ZMod concreteRSADesc.totient,
          ∀ tz ∈ ((rsaOrAggProtocol concreteRSADesc concreteRSAGen).transcript 3
            (rsaSetup concreteRSADesc concreteRSAGen {1, 2}) c).support,
            (rsaOrAggProtocol concreteRSADesc concreteRSAGen).Accepts
              (rsaSetup concreteRSADesc concreteRSAGen {1, 2}) tz.1 c tz.2) ∧
      ((2 : ZMod concreteRSADesc.totient) ≠ 0 ∧
        ¬ IsUnit ((2 : ZMod concreteRSADesc.totient) - 0)) ∧
      ∀ sim : (ZMod concreteRSADesc.modulus)ˣ → ZMod concreteRSADesc.totient →
          PMF ((ZMod concreteRSADesc.modulus)ˣ × ZMod concreteRSADesc.totient),
        ¬ (rsaOrAggProtocol concreteRSADesc concreteRSAGen).SpecialHVZK
          (rsaSetMembershipRel concreteRSADesc concreteRSAGen {1, 2}) sim := by
  have h1mem : (1 : ℕ) ∈ ({1, 2} : Finset ℕ) := by decide
  have h1ne : concreteRSAGen ^ (1 : ℕ) ≠ rsaSetup concreteRSADesc concreteRSAGen {1, 2} := by
    rw [rsaSetup_eq_pow_sum]
    decide
  have h3not : (∑ s ∈ ({1, 2} : Finset ℕ), s) ∉ ({1, 2} : Finset ℕ) := by decide
  have hextr := theorem_3_rsa_extractor_diff_not_unit concreteRSADesc (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ⟨hextr.2.1, hextr.2.2⟩, ?_⟩
  · exact theorem_rsa_units_not_cyclic_of_odd_primes concreteRSADesc.hp concreteRSADesc.hq
      concreteRSADesc.hpq (by decide) (by decide)
  · exact theorem_3_rsa_completeness_false concreteRSADesc concreteRSAGen h1mem h1ne
  · simpa [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)] using
      theorem_3_rsa_nonmember_forgery concreteRSADesc concreteRSAGen h3not
  · intro sim
    exact theorem_3_rsa_specialHVZK_false concreteRSADesc concreteRSAGen h1mem h1ne sim

end Papers.arxiv_2410_09169
