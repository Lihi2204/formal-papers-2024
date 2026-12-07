module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Ali Shaaban, Almohammady S.
   Alsharkawy, Mohammad T. AbouKreisha, Mohammed Abdel Razek, "Efficient ECC-based
   authentication scheme for fog-based IoT environment", arXiv:2408.02826,
   https://arxiv.org/abs/2408.02826, DOI: https://doi.org/10.5121/ijcnc.2023.15404. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.AlgebraicGeometry.EllipticCurve.Edwards
public import CslibFrontier.Foundations.AlgebraicGeometry.EllipticCurve.Montgomery
public import CslibFrontier.Foundations.AlgebraicGeometry.EllipticCurve.VariableChange
public import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
public import Mathlib.Data.ZMod.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Montgomery.Ladder.Relations

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Elliptic Curve Models and Montgomery Ladder (Section 3, Eqs. 1–4)

Formalizes the elliptic curve representations presented in Section 3 (Equations 1–4) of
Shaaban et al., *"Efficient ECC-based authentication scheme for fog-based IoT environment"*
(`arXiv:2408.02826`, `paper.md`, lines 70–99):

- **General Weierstrass curves (Eq. 1)**: `WeierstrassCurve F` and its abelian group of affine
  points `WeierstrassCurve.Affine.Point` with identity `0`.
- **Short Weierstrass curves (Eq. 2)**: the repaired form `y² = x³ + u x + v` with discriminant
  `-16 (4 u³ + 27 v²)`, its `IsElliptic` characterization, and the universal group isomorphism
  from every elliptic Weierstrass curve over a field of characteristic `> 3` via
  `WeierstrassCurve.toShortNF` and `WeierstrassCurve.variableChangePointEquiv`. We also prove a
  counterexample to the typographical quadratic term `u x²` printed in Eq. (2).
- **Montgomery curves (Eq. 3)**: canonical `MontgomeryCurve F` (`B y² = x³ + A x² + x` with
  `B (A² - 4) ≠ 0`), its equivalence with Weierstrass and short Weierstrass models, cofactor
  divisibility by `4` over odd-characteristic finite fields, the group isomorphism to
  `TauCeti.Montgomery.model`, and an executable x-coordinate-only Montgomery ladder backed by
  `TauCeti.Montgomery.LadderRel.coordinates`.
- **Edwards and Twisted Edwards curves (Eq. 4)**: canonical untwisted `EdwardsCurve F` together
  with general `TwistedEdwardsCurve F` (`u x² + y² = 1 + v x² y²`), counterexamples demonstrating
  that `v (1 - v) ≠ 0` alone is insufficient for nondegeneracy or completeness, and the complete
  unified addition and doubling law when `IsSquare u` and `¬ IsSquare v`.
-/

public section

namespace Papers.arxiv_2408_02826

/-! ### Section 3, Eq. (1) & Eq. (2): General and Short Weierstrass Curves -/

/-- General Weierstrass curve `y² + b₁ x y + b₃ y = x³ + b₂ x² + b₄ x + b₆` over a type `R`
(Section 3, Eq. 1, `paper.md:70-76`). -/
def generalWeierstrassCurve {R : Type*} (b₁ b₂ b₃ b₄ b₆ : R) :
    WeierstrassCurve R :=
  ⟨b₁, b₂, b₃, b₄, b₆⟩

/-- Affine equation characterization of `generalWeierstrassCurve` matching Eq. (1). -/
theorem generalWeierstrassCurve_equation_iff {R : Type*} [CommRing R]
    (b₁ b₂ b₃ b₄ b₆ x y : R) :
    (generalWeierstrassCurve b₁ b₂ b₃ b₄ b₆).toAffine.Equation x y ↔
      y ^ 2 + b₁ * x * y + b₃ * y = x ^ 3 + b₂ * x ^ 2 + b₄ * x + b₆ := by
  simp only [generalWeierstrassCurve, WeierstrassCurve.Affine.equation_iff]

/-- Literal cubic printed in Section 3, Eq. (2) (`paper.md:81`): `y² = x³ + u x² + v`. -/
def eq2LiteralCurve {R : Type*} [CommRing R] (u v : R) : WeierstrassCurve R :=
  ⟨0, u, 0, 0, v⟩

/-- Counterexample showing that the literal Eq. (2) cubic `y² = x³ + u x² + v` with
`(u, v) = (1, 0)` satisfies the paper's side condition `4 u³ + 27 v² ≠ 0` over any field of
characteristic `≠ 2`, yet has vanishing discriminant (`¬ IsElliptic`) and is singular at
`(0, 0)`. -/
theorem eq2_literal_singular_counterexample {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) :
    4 * (1 : F) ^ 3 + 27 * (0 : F) ^ 2 ≠ 0 ∧
      (eq2LiteralCurve (1 : F) 0).Δ = 0 ∧
      ¬ (eq2LiteralCurve (1 : F) 0).IsElliptic ∧
      (eq2LiteralCurve (1 : F) 0).toAffine.Equation 0 0 ∧
      ¬ (eq2LiteralCurve (1 : F) 0).toAffine.Nonsingular 0 0 := by
  have h4 : (4 : F) ≠ 0 := by
    have h4eq : (4 : F) = 2 * 2 := by norm_num
    rw [h4eq]
    exact mul_ne_zero h2 h2
  have hΔ : (eq2LiteralCurve (1 : F) 0).Δ = 0 := by
    simp [eq2LiteralCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  refine ⟨by simpa using h4, hΔ, ?_, ?_, ?_⟩
  · intro hE
    exact hE.isUnit.ne_zero hΔ
  · simp [eq2LiteralCurve, WeierstrassCurve.Affine.equation_iff]
  · intro hns
    have hns' := (WeierstrassCurve.Affine.nonsingular_iff
      (W := (eq2LiteralCurve (1 : F) 0).toAffine) 0 0).mp hns
    simp [eq2LiteralCurve] at hns'

/-- Concrete finite-field witness of `eq2_literal_singular_counterexample` over `GF(5)`. -/
theorem eq2_literal_singular_counterexample_gf5 :
    4 * (1 : ZMod 5) ^ 3 + 27 * (0 : ZMod 5) ^ 2 ≠ 0 ∧
      ¬ (eq2LiteralCurve (1 : ZMod 5) 0).IsElliptic := by
  have h2 : (2 : ZMod 5) ≠ 0 := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h := eq2_literal_singular_counterexample (F := ZMod 5) h2
  exact ⟨h.1, h.2.2.1⟩

/-- Repaired short Weierstrass curve `y² = x³ + u x + v` (Section 3 Eq. 2 repaired to match
Section 4 items 3–4, `paper.md:119-120`). -/
def shortWeierstrassCurve {R : Type*} [CommRing R] (u v : R) : WeierstrassCurve R :=
  ⟨0, 0, 0, u, v⟩

/-- `a₁` coefficient of `shortWeierstrassCurve u v` is `0`. -/
@[simp] theorem shortWeierstrassCurve_a₁ {R : Type*} [CommRing R] (u v : R) :
    (shortWeierstrassCurve u v).a₁ = 0 := by rfl

/-- `a₂` coefficient of `shortWeierstrassCurve u v` is `0`. -/
@[simp] theorem shortWeierstrassCurve_a₂ {R : Type*} [CommRing R] (u v : R) :
    (shortWeierstrassCurve u v).a₂ = 0 := by rfl

/-- `a₃` coefficient of `shortWeierstrassCurve u v` is `0`. -/
@[simp] theorem shortWeierstrassCurve_a₃ {R : Type*} [CommRing R] (u v : R) :
    (shortWeierstrassCurve u v).a₃ = 0 := by rfl

/-- `a₄` coefficient of `shortWeierstrassCurve u v` is `u`. -/
@[simp] theorem shortWeierstrassCurve_a₄ {R : Type*} [CommRing R] (u v : R) :
    (shortWeierstrassCurve u v).a₄ = u := by rfl

/-- `a₆` coefficient of `shortWeierstrassCurve u v` is `v`. -/
@[simp] theorem shortWeierstrassCurve_a₆ {R : Type*} [CommRing R] (u v : R) :
    (shortWeierstrassCurve u v).a₆ = v := by rfl

/-- `shortWeierstrassCurve u v` is in short Weierstrass normal form (`a₁ = a₂ = a₃ = 0`). -/
theorem isShortNF_shortWeierstrassCurve {R : Type*} [CommRing R] (u v : R) :
    (shortWeierstrassCurve u v).IsShortNF :=
  ⟨rfl, rfl, rfl⟩

/-- Affine equation of `shortWeierstrassCurve u v`: `y² = x³ + u x + v`. -/
theorem shortWeierstrassCurve_equation_iff {R : Type*} [CommRing R] (u v x y : R) :
    (shortWeierstrassCurve u v).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + u * x + v := by
  rw [WeierstrassCurve.Affine.equation_iff]
  change y ^ 2 + 0 * x * y + 0 * y = x ^ 3 + 0 * x ^ 2 + u * x + v ↔ _
  simp only [zero_mul, add_zero]

/-- Discriminant of `shortWeierstrassCurve u v` is `-16 * (4 * u ^ 3 + 27 * v ^ 2)`. -/
theorem shortWeierstrassCurve_Δ {R : Type*} [CommRing R] (u v : R) :
    (shortWeierstrassCurve u v).Δ = -16 * (4 * u ^ 3 + 27 * v ^ 2) := by
  have := isShortNF_shortWeierstrassCurve u v
  simpa [shortWeierstrassCurve] using (shortWeierstrassCurve u v).Δ_of_isShortNF

/-- Over a field of characteristic `≠ 2`, `shortWeierstrassCurve u v` is an elliptic curve if and
only if `4 * u ^ 3 + 27 * v ^ 2 ≠ 0` (Section 3, Item 1, `paper.md:84`). -/
theorem isElliptic_shortWeierstrassCurve_iff {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (u v : F) :
    (shortWeierstrassCurve u v).IsElliptic ↔ 4 * u ^ 3 + 27 * v ^ 2 ≠ 0 := by
  rw [WeierstrassCurve.isElliptic_iff, shortWeierstrassCurve_Δ, isUnit_iff_ne_zero]
  have h16 : (-16 : F) ≠ 0 := by
    have hpow : (-16 : F) = -(2 ^ 4) := by norm_num
    rw [hpow]
    exact neg_ne_zero.mpr (pow_ne_zero 4 h2)
  exact mul_ne_zero_iff_left h16

/-- Over any field of characteristic `> 3` (`Invertible 2`, `Invertible 3`), every elliptic
Weierstrass curve `W` is isomorphic (with an explicit `AddEquiv` on affine points) to a short
Weierstrass curve `y² = x³ + u x + v` satisfying `4 u³ + 27 v² ≠ 0`
(Section 3, Item 1, `paper.md:84`). -/
theorem exists_shortWeierstrass_addEquiv {F : Type*} [Field F] [DecidableEq F]
    [Invertible (2 : F)] [Invertible (3 : F)] (W : WeierstrassCurve F) [W.IsElliptic] :
    ∃ u v : F, 4 * u ^ 3 + 27 * v ^ 2 ≠ 0 ∧
      Nonempty ((shortWeierstrassCurve u v).toAffine.Point ≃+ W.toAffine.Point) := by
  let W' : WeierstrassCurve F := W.toShortNF • W
  have hshort : W'.IsShortNF := W.toShortNF_spec
  have hW'_eq : W' = shortWeierstrassCurve W'.a₄ W'.a₆ := by
    ext
    · exact hshort.a₁
    · exact hshort.a₂
    · exact hshort.a₃
    · rfl
    · rfl
  have h2 : (2 : F) ≠ 0 := fun h => by
    have hinv := mul_invOf_self (2 : F)
    simp [h] at hinv
  have hEll : (shortWeierstrassCurve W'.a₄ W'.a₆).IsElliptic := by
    rw [← hW'_eq]
    infer_instance
  have hdisc : 4 * W'.a₄ ^ 3 + 27 * W'.a₆ ^ 2 ≠ 0 :=
    (isElliptic_shortWeierstrassCurve_iff h2 W'.a₄ W'.a₆).mp hEll
  refine ⟨W'.a₄, W'.a₆, hdisc, ⟨?_⟩⟩
  rw [← hW'_eq]
  exact WeierstrassCurve.variableChangePointEquiv W.toShortNF W

/-! ### Section 3, Eq. (3): Montgomery Curves and X-Only Montgomery Ladder -/

/-- Canonical variable change taking `TauCeti.Montgomery.model M.A M.B` to `M.toWeierstrass`. -/
noncomputable def montgomeryToTauCetiVarChange {F : Type*} [Field F] (M : MontgomeryCurve F) :
    WeierstrassCurve.VariableChange F :=
  ⟨Units.mk0 M.B M.B_ne_zero, 0, 0, 0⟩

/-- `montgomeryToTauCetiVarChange M • TauCeti.Montgomery.model M.A M.B = M.toWeierstrass`. -/
theorem montgomeryToTauCetiVarChange_smul {F : Type*} [Field F] (M : MontgomeryCurve F) :
    montgomeryToTauCetiVarChange M • TauCeti.Montgomery.model M.A M.B = M.toWeierstrass := by
  have hB : M.B ≠ 0 := M.B_ne_zero
  rw [MontgomeryCurve.toWeierstrass_eq_quadraticTwist]
  ext
  · simp [montgomeryToTauCetiVarChange, TauCeti.Montgomery.model_a₁,
      WeierstrassCurve.variableChange_a₁]
  · simp only [montgomeryToTauCetiVarChange, TauCeti.Montgomery.model_a₂,
      TauCeti.Montgomery.model_a₁, WeierstrassCurve.variableChange_a₂,
      WeierstrassCurve.quadraticTwist_a₂, WeierstrassCurve.ofCubic_a₂,
      Units.val_inv_eq_inv_val, Units.val_mk0]
    field_simp
    ring
  · simp [montgomeryToTauCetiVarChange, TauCeti.Montgomery.model_a₃,
      TauCeti.Montgomery.model_a₁, WeierstrassCurve.variableChange_a₃]
  · simp only [montgomeryToTauCetiVarChange, TauCeti.Montgomery.model_a₄,
      TauCeti.Montgomery.model_a₃, TauCeti.Montgomery.model_a₂, TauCeti.Montgomery.model_a₁,
      WeierstrassCurve.variableChange_a₄, WeierstrassCurve.quadraticTwist_a₄,
      WeierstrassCurve.ofCubic_a₄, Units.val_inv_eq_inv_val, Units.val_mk0]
    field_simp
    ring
  · simp [montgomeryToTauCetiVarChange, TauCeti.Montgomery.model_a₆,
      TauCeti.Montgomery.model_a₄, TauCeti.Montgomery.model_a₂, TauCeti.Montgomery.model_a₃,
      TauCeti.Montgomery.model_a₁, WeierstrassCurve.variableChange_a₆,
      WeierstrassCurve.quadraticTwist_a₆, WeierstrassCurve.ofCubic_a₆]

/-- Additive group isomorphism between `M.toWeierstrass.toAffine.Point` and
`(TauCeti.Montgomery.model M.A M.B).toAffine.Point`. -/
noncomputable def montgomeryToTauCetiEquiv {F : Type*} [Field F] [DecidableEq F]
    (M : MontgomeryCurve F) :
    M.toWeierstrass.toAffine.Point ≃+ (TauCeti.Montgomery.model M.A M.B).toAffine.Point := by
  rw [← montgomeryToTauCetiVarChange_smul M]
  exact WeierstrassCurve.variableChangePointEquiv
    (montgomeryToTauCetiVarChange M) (TauCeti.Montgomery.model M.A M.B)

/-- For a Montgomery curve with `B = 1`, `M.toWeierstrass` equals `TauCeti.Montgomery.model M.A 1`
on all Weierstrass coefficients. -/
theorem montgomery_toWeierstrass_eq_tauCeti_of_B_eq_one {F : Type*} [Field F]
    (M : MontgomeryCurve F) (hB : M.B = 1) :
    M.toWeierstrass = TauCeti.Montgomery.model M.A 1 := by
  rw [MontgomeryCurve.toWeierstrass_eq_quadraticTwist, hB, inv_one]
  ext
  · simp [TauCeti.Montgomery.model_a₁]
  · simp [WeierstrassCurve.ofCubic_a₂, TauCeti.Montgomery.model_a₂]
  · simp [TauCeti.Montgomery.model_a₃]
  · simp [WeierstrassCurve.ofCubic_a₄, TauCeti.Montgomery.model_a₄]
  · simp [WeierstrassCurve.ofCubic_a₆, TauCeti.Montgomery.model_a₆]

/-- Over a finite field of odd characteristic, if a Montgomery curve `M` has `h * n` points with
`n` odd, then `4 ∣ h` (explaining why M-221, M-511, and Curve25519 have cofactor divisible by `4`,
specifically `h = 8`). -/
theorem four_dvd_cofactor_of_montgomery {F : Type*} [Field F] [Finite F]
    (M : MontgomeryCurve F) (hF : ringChar F ≠ 2) {h n : ℕ}
    (hcard : Nat.card M.Point = h * n) (hn : Odd n) : 4 ∣ h := by
  have h4 : 4 ∣ h * n := hcard ▸ M.four_dvd_natCard_point hF
  have hcop : Nat.Coprime 4 n := by
    have h2 : Nat.Coprime 2 n := Nat.coprime_two_left.mpr hn
    simpa [show (4 : ℕ) = 2 ^ 2 by norm_num] using h2.pow_left 2
  exact (hcop.dvd_mul_right).mp h4

/-- Executable binary Montgomery ladder over a commutative ring `R`, returning projective
x-coordinate pairs `(U, V)` representing `([k]P, [k + 1]P)` using only `double` and `diffAdd`
(Section 3, Item 2, `paper.md:91`). -/
def montLadder {R : Type*} [CommRing R] (N D : R) (S : TauCeti.Montgomery.Pair R) :
    ℕ → TauCeti.Montgomery.Pair R × TauCeti.Montgomery.Pair R
  | 0 => (⟨1, 0⟩, S)
  | k + 1 =>
    let n := (k + 1) / 2
    let b := ((k + 1) % 2 == 1)
    let ih := montLadder N D S n
    (if b then TauCeti.Montgomery.diffAdd ih.2 ih.1 S else TauCeti.Montgomery.double N D ih.1,
     if b then TauCeti.Montgomery.double N D ih.2 else TauCeti.Montgomery.diffAdd ih.2 ih.1 S)
termination_by k => k

/-- `montLadder` satisfies the `TauCeti.Montgomery.LadderRel` invariant for every natural `k`. -/
theorem montLadder_rel {R : Type*} [CommRing R] (N D : R) (S : TauCeti.Montgomery.Pair R)
    (k : ℕ) :
    TauCeti.Montgomery.LadderRel N D S k (montLadder N D S k).1 (montLadder N D S k).2 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      simpa [montLadder] using TauCeti.Montgomery.LadderRel.zero (N := N) (D := D) (S := S)
    | succ k =>
      have hlt : (k + 1) / 2 < k + 1 := Nat.div_lt_self (Nat.succ_pos k) (by decide)
      have hrec := ih ((k + 1) / 2) hlt
      have hstep :
          montLadder N D S (k + 1) =
            (if ((k + 1) % 2 == 1) then
                TauCeti.Montgomery.diffAdd
                  (montLadder N D S ((k + 1) / 2)).2 (montLadder N D S ((k + 1) / 2)).1 S
             else TauCeti.Montgomery.double N D (montLadder N D S ((k + 1) / 2)).1,
             if ((k + 1) % 2 == 1) then
                TauCeti.Montgomery.double N D (montLadder N D S ((k + 1) / 2)).2
             else
                TauCeti.Montgomery.diffAdd
                  (montLadder N D S ((k + 1) / 2)).2 (montLadder N D S ((k + 1) / 2)).1 S) := by
        rw [montLadder]
      rw [hstep]
      have hbit := hrec.bit ((k + 1) % 2 == 1)
      have hnum : 2 * ((k + 1) / 2) + ((k + 1) % 2 == 1).toNat = k + 1 := by
        cases hmod : (k + 1) % 2 with
        | zero => simp; omega
        | succ m =>
          have hm : m = 0 := by omega
          subst hm
          simp; omega
      simpa [hnum] using hbit

/-- **Correctness of the x-coordinate-only Montgomery ladder** (Section 3, Item 2, `paper.md:91`):
starting from a nonzero projective x-coordinate representative `S` of `P ≠ 0, T₂`, the first
output of `montLadder` is a nonzero projective x-coordinate representative of `k • P`. -/
theorem montLadder_correct {K : Type*} [Field K] [DecidableEq K] {A B N D : K}
    {S : TauCeti.Montgomery.Pair K} (k : ℕ) (h₂ : (2 : K) ≠ 0) (hB : B ≠ 0) (hD : D ≠ 0)
    (hND : 4 * N = (A + 2) * D) {P : (TauCeti.Montgomery.model A B).toAffine.Point}
    (hS : S ≠ 0) (hSP : S.cross (TauCeti.Montgomery.coordinates A B P) = 0)
    (hP : P ≠ 0) (hPT : P ≠ TauCeti.Montgomery.twoTorsionPoint A hB) :
    (montLadder N D S k).1 ≠ 0 ∧
      (montLadder N D S k).1.cross (TauCeti.Montgomery.coordinates A B (k • P)) = 0 := by
  have h := (montLadder_rel N D S k).coordinates h₂ hB hD hND hS hSP hP hPT
  exact ⟨h.1, h.2.1⟩

/-- If the x-only Montgomery ladder reaches a projective pair with `z = 0`, then `k • P = 0` on
`TauCeti.Montgomery.model A B`. -/
theorem montLadder_z_eq_zero_implies_nsmul_eq_zero {K : Type*} [Field K] [DecidableEq K]
    {A B N D : K} {S : TauCeti.Montgomery.Pair K} (k : ℕ) (h₂ : (2 : K) ≠ 0) (hB : B ≠ 0)
    (hD : D ≠ 0) (hND : 4 * N = (A + 2) * D) {P : (TauCeti.Montgomery.model A B).toAffine.Point}
    (hS : S ≠ 0) (hSP : S.cross (TauCeti.Montgomery.coordinates A B P) = 0)
    (hP : P ≠ 0) (hPT : P ≠ TauCeti.Montgomery.twoTorsionPoint A hB)
    (hz : (montLadder N D S k).1.z = 0) :
    k • P = 0 := by
  obtain ⟨hU, hcross⟩ := montLadder_correct k h₂ hB hD hND hS hSP hP hPT
  have hUx : (montLadder N D S k).1.x ≠ 0 := by
    rcases (TauCeti.Montgomery.Pair.ne_zero_iff).mp hU with hx | hznz
    · exact hx
    · exact absurd hz hznz
  rw [TauCeti.Montgomery.Pair.cross_def, hz, mul_zero, sub_zero] at hcross
  have hcoordz : (TauCeti.Montgomery.coordinates A B (k • P)).z = 0 :=
    (mul_eq_zero.mp hcross).resolve_left hUx
  exact (TauCeti.Montgomery.coordinates_z_eq_zero_iff hB).mp hcoordz

/-- Ring-homomorphism compatibility of `montLadder`. -/
theorem montLadder_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (N D : R)
    (P : TauCeti.Montgomery.Pair R) (k : ℕ) :
    ((montLadder N D P k).1.map f, (montLadder N D P k).2.map f) =
      montLadder (f N) (f D) (P.map f) k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      simp only [montLadder, Prod.mk.injEq, and_true]
      ext <;> simp [TauCeti.Montgomery.Pair.map_x, TauCeti.Montgomery.Pair.map_z]
    | succ k =>
      have hlt : (k + 1) / 2 < k + 1 := Nat.div_lt_self (Nat.succ_pos k) (by decide)
      have hrec := ih ((k + 1) / 2) hlt
      have hih1 : (montLadder N D P ((k + 1) / 2)).1.map f =
          (montLadder (f N) (f D) (P.map f) ((k + 1) / 2)).1 := congrArg Prod.fst hrec
      have hih2 : (montLadder N D P ((k + 1) / 2)).2.map f =
          (montLadder (f N) (f D) (P.map f) ((k + 1) / 2)).2 := congrArg Prod.snd hrec
      rw [montLadder, montLadder]
      cases ((k + 1) % 2 == 1) <;>
        simp [TauCeti.Montgomery.map_double, TauCeti.Montgomery.map_diffAdd, hih1, hih2]

/-- Fast modular `Nat` Montgomery doubling step matching `TauCeti.Montgomery.double` over
`ZMod p`. -/
@[expose] def montDoubleMod (p N D x z : ℕ) : ℕ × ℕ :=
  let s := (x + z) % p
  let d := (x + p - z % p) % p
  let s2 := s * s % p
  let d2 := d * d % p
  let diff := (s2 + p - d2 % p) % p
  let x' := D * (s2 * d2 % p) % p
  let z' := diff * ((D * d2 + N * diff) % p) % p
  (x', z')

/-- Fast modular `Nat` Montgomery differential addition step matching `TauCeti.Montgomery.diffAdd`
over `ZMod p`. -/
@[expose] def montDiffAddMod (p px pz qx qz dx dz : ℕ) : ℕ × ℕ :=
  let a := (px * qx + p - pz * qz % p) % p
  let c := (px * qz + p - qx * pz % p) % p
  let x' := 4 * dz % p * (a * a % p) % p
  let z' := 4 * dx % p * (c * c % p) % p
  (x', z')

/-- Structurally recursive fuel-bounded modular `Nat` Montgomery ladder (kernel-reducible by
`rfl` / `decide` without well-founded recursion overhead). -/
@[expose] def montLadderModFuel (p N D sx sz : ℕ) : ℕ → ℕ → (ℕ × ℕ) × (ℕ × ℕ)
  | 0, _ => ((1 % p, 0), (sx % p, sz % p))
  | fuel + 1, k =>
    if k = 0 then
      ((1 % p, 0), (sx % p, sz % p))
    else
      let ih := montLadderModFuel p N D sx sz fuel (k / 2)
      if k % 2 == 1 then
        (montDiffAddMod p ih.2.1 ih.2.2 ih.1.1 ih.1.2 sx sz,
         montDoubleMod p N D ih.2.1 ih.2.2)
      else
        (montDoubleMod p N D ih.1.1 ih.1.2,
         montDiffAddMod p ih.2.1 ih.2.2 ih.1.1 ih.1.2 sx sz)

/-- Fast modular `Nat` Montgomery ladder matching `montLadder` over `ZMod p`. -/
def montLadderMod (p N D sx sz : ℕ) : ℕ → (ℕ × ℕ) × (ℕ × ℕ)
  | 0 => ((1 % p, 0), (sx % p, sz % p))
  | k + 1 =>
    let n := (k + 1) / 2
    let b := ((k + 1) % 2 == 1)
    let ih := montLadderMod p N D sx sz n
    if b then
      (montDiffAddMod p ih.2.1 ih.2.2 ih.1.1 ih.1.2 sx sz,
       montDoubleMod p N D ih.2.1 ih.2.2)
    else
      (montDoubleMod p N D ih.1.1 ih.1.2,
       montDiffAddMod p ih.2.1 ih.2.2 ih.1.1 ih.1.2 sx sz)
termination_by k => k

/-- Whenever `k < 2 ^ fuel`, the structurally recursive `montLadderModFuel` equals
`montLadderMod`. -/
theorem montLadderModFuel_eq (p N D sx sz fuel k : ℕ) (hk : k < 2 ^ fuel) :
    montLadderModFuel p N D sx sz fuel k = montLadderMod p N D sx sz k := by
  induction fuel generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    simp [montLadderModFuel, montLadderMod]
  | succ fuel ih =>
    cases k with
    | zero =>
      simp [montLadderModFuel, montLadderMod]
    | succ k =>
      have hdiv : (k + 1) / 2 < 2 ^ fuel := by
        rw [pow_succ'] at hk
        omega
      rw [montLadderModFuel, montLadderMod]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, ih _ hdiv]

private lemma zmod_cast_sub_mod {p : ℕ} (hp : 0 < p) (a b : ℕ) :
    ((a + p - b % p : ℕ) : ZMod p) = (a : ZMod p) - (b : ZMod p) := by
  have hb : b % p ≤ a + p := by
    have hlt : b % p < p := Nat.mod_lt b hp
    omega
  rw [Nat.cast_sub hb, Nat.cast_add, ZMod.natCast_self, add_zero, ZMod.natCast_mod]

private lemma montDoubleMod_cast {p : ℕ} (hp : 0 < p) (N D x z : ℕ) :
    (⟨((montDoubleMod p N D x z).1 : ZMod p),
      ((montDoubleMod p N D x z).2 : ZMod p)⟩ : TauCeti.Montgomery.Pair (ZMod p)) =
      TauCeti.Montgomery.double (N : ZMod p) (D : ZMod p) ⟨(x : ZMod p), (z : ZMod p)⟩ := by
  ext
  · simp only [montDoubleMod, TauCeti.Montgomery.double_x, ZMod.natCast_mod, Nat.cast_mul,
      Nat.cast_add, zmod_cast_sub_mod hp]
    ring
  · simp only [montDoubleMod, TauCeti.Montgomery.double_z, ZMod.natCast_mod, Nat.cast_mul,
      Nat.cast_add, zmod_cast_sub_mod hp]
    ring

private lemma montDiffAddMod_cast {p : ℕ} (hp : 0 < p) (px pz qx qz dx dz : ℕ) :
    (⟨((montDiffAddMod p px pz qx qz dx dz).1 : ZMod p),
      ((montDiffAddMod p px pz qx qz dx dz).2 : ZMod p)⟩ : TauCeti.Montgomery.Pair (ZMod p)) =
      TauCeti.Montgomery.diffAdd ⟨(px : ZMod p), (pz : ZMod p)⟩ ⟨(qx : ZMod p), (qz : ZMod p)⟩
        ⟨(dx : ZMod p), (dz : ZMod p)⟩ := by
  ext
  · simp only [montDiffAddMod, TauCeti.Montgomery.diffAdd_x, ZMod.natCast_mod, Nat.cast_mul,
      Nat.cast_ofNat, zmod_cast_sub_mod hp]
    ring
  · simp only [montDiffAddMod, TauCeti.Montgomery.diffAdd_z, TauCeti.Montgomery.Pair.cross_def,
      ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat, zmod_cast_sub_mod hp]
    ring

/-- Soundness of `montLadderMod`: casting its outputs to `ZMod p` equals `montLadder`. -/
theorem montLadderMod_cast {p : ℕ} (hp : 0 < p) (N D sx sz k : ℕ) :
    ((⟨((montLadderMod p N D sx sz k).1.1 : ZMod p),
       ((montLadderMod p N D sx sz k).1.2 : ZMod p)⟩ : TauCeti.Montgomery.Pair (ZMod p)),
     (⟨((montLadderMod p N D sx sz k).2.1 : ZMod p),
       ((montLadderMod p N D sx sz k).2.2 : ZMod p)⟩ : TauCeti.Montgomery.Pair (ZMod p))) =
      montLadder (N : ZMod p) (D : ZMod p) ⟨(sx : ZMod p), (sz : ZMod p)⟩ k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      simp only [montLadderMod, montLadder, ZMod.natCast_mod, Nat.cast_one, Nat.cast_zero]
    | succ k =>
      have hlt : (k + 1) / 2 < k + 1 := Nat.div_lt_self (Nat.succ_pos k) (by decide)
      have hrec := ih ((k + 1) / 2) hlt
      have hih1 : (⟨((montLadderMod p N D sx sz ((k + 1) / 2)).1.1 : ZMod p),
            ((montLadderMod p N D sx sz ((k + 1) / 2)).1.2 : ZMod p)⟩ :
            TauCeti.Montgomery.Pair (ZMod p)) =
          (montLadder (N : ZMod p) (D : ZMod p) ⟨(sx : ZMod p), (sz : ZMod p)⟩ ((k + 1) / 2)).1 :=
        congrArg Prod.fst hrec
      have hih2 : (⟨((montLadderMod p N D sx sz ((k + 1) / 2)).2.1 : ZMod p),
            ((montLadderMod p N D sx sz ((k + 1) / 2)).2.2 : ZMod p)⟩ :
            TauCeti.Montgomery.Pair (ZMod p)) =
          (montLadder (N : ZMod p) (D : ZMod p) ⟨(sx : ZMod p), (sz : ZMod p)⟩ ((k + 1) / 2)).2 :=
        congrArg Prod.snd hrec
      rw [montLadderMod, montLadder]
      cases ((k + 1) % 2 == 1) <;>
        simp only [Bool.false_eq_true, ↓reduceIte, montDoubleMod_cast hp,
          montDiffAddMod_cast hp, hih1, hih2]

/-- Soundness of `TauCeti.Montgomery.LadderRel` when `U.z = 0`: implies `k • P = 0`. -/
theorem montLadderRel_nsmul_eq_zero {p : ℕ} [Fact p.Prime] (hp2 : (2 : ZMod p) ≠ 0)
    (A Gx k : ℕ) {Gy : ZMod p}
    (hG : (TauCeti.Montgomery.model (A : ZMod p) 1).toAffine.Nonsingular (Gx : ZMod p) Gy)
    (hGx0 : (Gx : ZMod p) ≠ 0) {U V : TauCeti.Montgomery.Pair (ZMod p)}
    (hrel : TauCeti.Montgomery.LadderRel ((A + 2 : ℕ) : ZMod p) (4 : ZMod p)
      ⟨(Gx : ZMod p), (1 : ZMod p)⟩ k U V)
    (hz : U.z = 0) :
    k • (WeierstrassCurve.Affine.Point.some (Gx : ZMod p) Gy hG) = 0 := by
  have h1 : (1 : ZMod p) ≠ 0 := one_ne_zero
  have h4 : (4 : ZMod p) ≠ 0 := by
    have : (4 : ZMod p) = 2 * 2 := by norm_num
    rw [this]
    exact mul_ne_zero hp2 hp2
  have hND : (4 : ZMod p) * ((A + 2 : ℕ) : ZMod p) = ((A : ZMod p) + 2) * (4 : ZMod p) := by
    push_cast; ring
  have hS : (⟨(Gx : ZMod p), (1 : ZMod p)⟩ : TauCeti.Montgomery.Pair (ZMod p)) ≠ 0 := by
    rw [TauCeti.Montgomery.Pair.ne_zero_iff]
    exact Or.inr h1
  have hSP : (⟨(Gx : ZMod p), (1 : ZMod p)⟩ : TauCeti.Montgomery.Pair (ZMod p)).cross
      (TauCeti.Montgomery.coordinates (A : ZMod p) 1 (.some (Gx : ZMod p) Gy hG)) = 0 := by
    rw [TauCeti.Montgomery.coordinates_some]
    exact TauCeti.Montgomery.Pair.cross_self _
  have hP0 : (WeierstrassCurve.Affine.Point.some (Gx : ZMod p) Gy hG) ≠ 0 := by simp
  have hPT : WeierstrassCurve.Affine.Point.some (Gx : ZMod p) Gy hG ≠
      TauCeti.Montgomery.twoTorsionPoint (A : ZMod p) h1 := fun h =>
    hGx0 ((TauCeti.Montgomery.some_eq_twoTorsionPoint_iff h1 hG).mp h)
  have hcoords := hrel.coordinates hp2 h1 h4 hND hS hSP hP0 hPT
  have hUx : U.x ≠ 0 := by
    rcases (TauCeti.Montgomery.Pair.ne_zero_iff).mp hcoords.1 with hx | hznz
    · exact hx
    · exact absurd hz hznz
  have hcross := hcoords.2.1
  rw [TauCeti.Montgomery.Pair.cross_def, hz, mul_zero, sub_zero] at hcross
  have hcoordz : (TauCeti.Montgomery.coordinates (A : ZMod p) 1
      (k • WeierstrassCurve.Affine.Point.some (Gx : ZMod p) Gy hG)).z = 0 :=
    (mul_eq_zero.mp hcross).resolve_left hUx
  exact (TauCeti.Montgomery.coordinates_z_eq_zero_iff h1).mp hcoordz

/-- Certifying `k • P = 0` on `TauCeti.Montgomery.model A 1` over `ZMod p` directly from
`(montLadderMod p (A + 2) 4 Gx 1 k).1.2 % p = 0`. -/
theorem montLadderMod_certifies_nsmul_eq_zero {p : ℕ} [Fact p.Prime] (hp2 : (2 : ZMod p) ≠ 0)
    (A Gx k : ℕ) {Gy : ZMod p}
    (hG : (TauCeti.Montgomery.model (A : ZMod p) 1).toAffine.Nonsingular (Gx : ZMod p) Gy)
    (hGx0 : (Gx : ZMod p) ≠ 0)
    (hcert : (montLadderMod p (A + 2) 4 Gx 1 k).1.2 % p = 0) :
    k • (WeierstrassCurve.Affine.Point.some (Gx : ZMod p) Gy hG) = 0 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hcast := congrArg (fun q => q.1.z) (montLadderMod_cast hp (A + 2) 4 Gx 1 k)
  simp only [Nat.cast_ofNat, Nat.cast_one] at hcast
  have hz : (montLadder ((A + 2 : ℕ) : ZMod p) (4 : ZMod p)
      ⟨(Gx : ZMod p), (1 : ZMod p)⟩ k).1.z = 0 := by
    rw [← hcast, ← ZMod.natCast_mod, hcert, Nat.cast_zero]
  exact montLadderRel_nsmul_eq_zero hp2 A Gx k hG hGx0
    (montLadder_rel ((A + 2 : ℕ) : ZMod p) (4 : ZMod p) ⟨(Gx : ZMod p), (1 : ZMod p)⟩ k) hz

/-- Fuel-bounded kernel-reducible version of `montLadderMod_certifies_nsmul_eq_zero`. -/
theorem montLadderModFuel_certifies_nsmul_eq_zero {p : ℕ} [Fact p.Prime] (hp2 : (2 : ZMod p) ≠ 0)
    (A Gx fuel k : ℕ) (hk : k < 2 ^ fuel) {Gy : ZMod p}
    (hG : (TauCeti.Montgomery.model (A : ZMod p) 1).toAffine.Nonsingular (Gx : ZMod p) Gy)
    (hGx0 : (Gx : ZMod p) ≠ 0)
    (hcert : (montLadderModFuel p (A + 2) 4 Gx 1 fuel k).1.2 % p = 0) :
    k • (WeierstrassCurve.Affine.Point.some (Gx : ZMod p) Gy hG) = 0 := by
  rw [montLadderModFuel_eq p (A + 2) 4 Gx 1 fuel k hk] at hcert
  exact montLadderMod_certifies_nsmul_eq_zero hp2 A Gx k hG hGx0 hcert

/-- Binary-tree iteration `f^[2 ^ d] x` executing `2 ^ d` steps at kernel recursion depth `d`. -/
@[expose] def repeatPow2 {α : Type*} : ℕ → (α → α) → α → α
  | 0, f, x => f x
  | d + 1, f, x => repeatPow2 d f (repeatPow2 d f x)

/-- `repeatPow2 d f x` equals `f^[2 ^ d] x`. -/
theorem repeatPow2_eq_iterate {α : Type*} (d : ℕ) (f : α → α) (x : α) :
    repeatPow2 d f x = f^[2 ^ d] x := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih =>
    rw [repeatPow2, ih, ih, ← Function.iterate_add_apply, pow_succ, mul_two]

/-- One MSB-first Montgomery ladder step advancing `mask := mask / 2` and processing bit
`(k / mask) % 2`. -/
@[expose] def montLadderStepMod (p N D sx sz k : ℕ)
    (st : ℕ × (ℕ × ℕ) × (ℕ × ℕ)) : ℕ × (ℕ × ℕ) × (ℕ × ℕ) :=
  let mask := st.1
  if mask = 0 then
    st
  else
    let U := st.2.1
    let V := st.2.2
    let st' :=
      if (k / mask) % 2 == 1 then
        (montDiffAddMod p V.1 V.2 U.1 U.2 sx sz, montDoubleMod p N D V.1 V.2)
      else
        (montDoubleMod p N D U.1 U.2, montDiffAddMod p V.1 V.2 U.1 U.2 sx sz)
    (mask / 2, st')

private lemma div_pow_two_step (k j : ℕ) :
    2 * (k / 2 ^ (j + 1)) + ((k / 2 ^ j) % 2 == 1).toNat = k / 2 ^ j := by
  have hdiv : k / 2 ^ (j + 1) = (k / 2 ^ j) / 2 := by
    rw [pow_succ, Nat.div_div_eq_div_mul]
  rw [hdiv]
  cases hmod : (k / 2 ^ j) % 2 with
  | zero => simp; omega
  | succ m =>
    have hm : m = 0 := by omega
    subst hm
    simp; omega

private lemma montLadderStepMod_iterate {p : ℕ} (hp : 0 < p) (N D sx sz k : ℕ) :
    ∀ t (st : ℕ × (ℕ × ℕ) × (ℕ × ℕ)),
      (0 < t → st.1 = 2 ^ (t - 1)) →
      TauCeti.Montgomery.LadderRel (N : ZMod p) (D : ZMod p) ⟨(sx : ZMod p), (sz : ZMod p)⟩
        (k / 2 ^ t) ⟨(st.2.1.1 : ZMod p), (st.2.1.2 : ZMod p)⟩
        ⟨(st.2.2.1 : ZMod p), (st.2.2.2 : ZMod p)⟩ →
      TauCeti.Montgomery.LadderRel (N : ZMod p) (D : ZMod p) ⟨(sx : ZMod p), (sz : ZMod p)⟩
        k
        ⟨(((montLadderStepMod p N D sx sz k)^[t] st).2.1.1 : ZMod p),
         (((montLadderStepMod p N D sx sz k)^[t] st).2.1.2 : ZMod p)⟩
        ⟨(((montLadderStepMod p N D sx sz k)^[t] st).2.2.1 : ZMod p),
         (((montLadderStepMod p N D sx sz k)^[t] st).2.2.2 : ZMod p)⟩ := by
  intro t
  induction t with
  | zero =>
    intro st _ hrel
    simpa using hrel
  | succ t ih =>
    intro st hmask hrel
    rw [Function.iterate_succ_apply]
    have hm : st.1 = 2 ^ t := hmask (Nat.succ_pos t)
    have hne : (2 : ℕ) ^ t ≠ 0 := pow_ne_zero t (by decide)
    have hstep : montLadderStepMod p N D sx sz k st =
        (2 ^ t / 2,
          if (k / 2 ^ t) % 2 == 1 then
            (montDiffAddMod p st.2.2.1 st.2.2.2 st.2.1.1 st.2.1.2 sx sz,
             montDoubleMod p N D st.2.2.1 st.2.2.2)
          else
            (montDoubleMod p N D st.2.1.1 st.2.1.2,
             montDiffAddMod p st.2.2.1 st.2.2.2 st.2.1.1 st.2.1.2 sx sz)) := by
      unfold montLadderStepMod
      simp only [hm, hne, ↓reduceIte]
    rw [hstep]
    apply ih
    · intro ht
      cases t with
      | zero => omega
      | succ m =>
        simp only [Nat.add_sub_cancel, pow_succ, Nat.mul_div_cancel _ (by decide : 0 < 2)]
    · have hbit := hrel.bit ((k / 2 ^ t) % 2 == 1)
      rw [div_pow_two_step k t] at hbit
      cases hb : ((k / 2 ^ t) % 2 == 1) <;>
        simpa only [hb, Bool.false_eq_true, ↓reduceIte, montDoubleMod_cast hp,
          montDiffAddMod_cast hp] using hbit

private lemma zmod_cast_mod_dvd' {r p : ℕ} (hr : r ∣ p) (x : ℕ) :
    ((x % p : ℕ) : ZMod r) = (x : ZMod r) := by
  have hpz : (p : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff p r).mpr hr
  have hdecomp : x / p * p + x % p = x := Nat.div_add_mod' x p
  have hcast := congrArg (Nat.cast (R := ZMod r)) hdecomp
  simpa [hpz] using hcast

private lemma zmod_cast_sub_mod_dvd' {r p : ℕ} (hr : r ∣ p) (hp : 0 < p) (a b : ℕ) :
    ((a + p - b % p : ℕ) : ZMod r) = (a : ZMod r) - (b : ZMod r) := by
  have hb : b % p ≤ a + p := by
    have hlt : b % p < p := Nat.mod_lt b hp
    omega
  have hpz : (p : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff p r).mpr hr
  rw [Nat.cast_sub hb, Nat.cast_add, hpz, add_zero, zmod_cast_mod_dvd' hr]

private lemma montDoubleMod_cast_dvd {r p : ℕ} (hr : r ∣ p) (hp : 0 < p) (N D x z : ℕ) :
    (⟨((montDoubleMod p N D x z).1 : ZMod r),
      ((montDoubleMod p N D x z).2 : ZMod r)⟩ : TauCeti.Montgomery.Pair (ZMod r)) =
      TauCeti.Montgomery.double (N : ZMod r) (D : ZMod r) ⟨(x : ZMod r), (z : ZMod r)⟩ := by
  ext
  · simp only [montDoubleMod, TauCeti.Montgomery.double_x, zmod_cast_mod_dvd' hr, Nat.cast_mul,
      Nat.cast_add, zmod_cast_sub_mod_dvd' hr hp]
    ring
  · simp only [montDoubleMod, TauCeti.Montgomery.double_z, zmod_cast_mod_dvd' hr, Nat.cast_mul,
      Nat.cast_add, zmod_cast_sub_mod_dvd' hr hp]
    ring

private lemma montDiffAddMod_cast_dvd {r p : ℕ} (hr : r ∣ p) (hp : 0 < p)
    (px pz qx qz dx dz : ℕ) :
    (⟨((montDiffAddMod p px pz qx qz dx dz).1 : ZMod r),
      ((montDiffAddMod p px pz qx qz dx dz).2 : ZMod r)⟩ : TauCeti.Montgomery.Pair (ZMod r)) =
      TauCeti.Montgomery.diffAdd ⟨(px : ZMod r), (pz : ZMod r)⟩ ⟨(qx : ZMod r), (qz : ZMod r)⟩
        ⟨(dx : ZMod r), (dz : ZMod r)⟩ := by
  ext
  · simp only [montDiffAddMod, TauCeti.Montgomery.diffAdd_x, zmod_cast_mod_dvd' hr, Nat.cast_mul,
      Nat.cast_ofNat, zmod_cast_sub_mod_dvd' hr hp]
    ring
  · simp only [montDiffAddMod, TauCeti.Montgomery.diffAdd_z, TauCeti.Montgomery.Pair.cross_def,
      zmod_cast_mod_dvd' hr, Nat.cast_mul, Nat.cast_ofNat, zmod_cast_sub_mod_dvd' hr hp]
    ring

/-- Factor-ring (`r ∣ p`) invariance of `montLadderStepMod` with respect to
`TauCeti.Montgomery.LadderRel` over `ZMod r`. -/
theorem montLadderStepMod_iterate_dvd {r p : ℕ} (hr : r ∣ p) (hp : 0 < p) (N D sx sz k : ℕ) :
    ∀ t (st : ℕ × (ℕ × ℕ) × (ℕ × ℕ)),
      (0 < t → st.1 = 2 ^ (t - 1)) →
      TauCeti.Montgomery.LadderRel (N : ZMod r) (D : ZMod r) ⟨(sx : ZMod r), (sz : ZMod r)⟩
        (k / 2 ^ t) ⟨(st.2.1.1 : ZMod r), (st.2.1.2 : ZMod r)⟩
        ⟨(st.2.2.1 : ZMod r), (st.2.2.2 : ZMod r)⟩ →
      TauCeti.Montgomery.LadderRel (N : ZMod r) (D : ZMod r) ⟨(sx : ZMod r), (sz : ZMod r)⟩
        k
        ⟨(((montLadderStepMod p N D sx sz k)^[t] st).2.1.1 : ZMod r),
         (((montLadderStepMod p N D sx sz k)^[t] st).2.1.2 : ZMod r)⟩
        ⟨(((montLadderStepMod p N D sx sz k)^[t] st).2.2.1 : ZMod r),
         (((montLadderStepMod p N D sx sz k)^[t] st).2.2.2 : ZMod r)⟩ := by
  intro t
  induction t with
  | zero =>
    intro st _ hrel
    simpa using hrel
  | succ t ih =>
    intro st hmask hrel
    rw [Function.iterate_succ_apply]
    have hm : st.1 = 2 ^ t := hmask (Nat.succ_pos t)
    have hne : (2 : ℕ) ^ t ≠ 0 := pow_ne_zero t (by decide)
    have hstep : montLadderStepMod p N D sx sz k st =
        (2 ^ t / 2,
          if (k / 2 ^ t) % 2 == 1 then
            (montDiffAddMod p st.2.2.1 st.2.2.2 st.2.1.1 st.2.1.2 sx sz,
             montDoubleMod p N D st.2.2.1 st.2.2.2)
          else
            (montDoubleMod p N D st.2.1.1 st.2.1.2,
             montDiffAddMod p st.2.2.1 st.2.2.2 st.2.1.1 st.2.1.2 sx sz)) := by
      unfold montLadderStepMod
      simp only [hm, hne, ↓reduceIte]
    rw [hstep]
    apply ih
    · intro ht
      cases t with
      | zero => omega
      | succ m =>
        simp only [Nat.add_sub_cancel, pow_succ, Nat.mul_div_cancel _ (by decide : 0 < 2)]
    · have hbit := hrel.bit ((k / 2 ^ t) % 2 == 1)
      rw [div_pow_two_step k t] at hbit
      cases hb : ((k / 2 ^ t) % 2 == 1) <;>
        simpa only [hb, Bool.false_eq_true, ↓reduceIte, montDoubleMod_cast_dvd hr hp,
          montDiffAddMod_cast_dvd hr hp] using hbit

private lemma montLadderStepMod_iterate_nsmul_eq_zero {p : ℕ} [Fact p.Prime]
    (hp2 : (2 : ZMod p) ≠ 0) (A Gx initMask k Nsteps : ℕ)
    (hmask : initMask = 2 ^ (Nsteps - 1)) (hk : k < 2 ^ Nsteps) {Gy : ZMod p}
    (hG : (TauCeti.Montgomery.model (A : ZMod p) 1).toAffine.Nonsingular (Gx : ZMod p) Gy)
    (hGx0 : (Gx : ZMod p) ≠ 0)
    (hfin : ((montLadderStepMod p (A + 2) 4 Gx 1 k)^[Nsteps]
      (initMask, (1 % p, 0), (Gx % p, 1 % p))).2.1.2 % p = 0) :
    k • (WeierstrassCurve.Affine.Point.some (Gx : ZMod p) Gy hG) = 0 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hrel0 : TauCeti.Montgomery.LadderRel ((A + 2 : ℕ) : ZMod p) ((4 : ℕ) : ZMod p)
      ⟨(Gx : ZMod p), ((1 : ℕ) : ZMod p)⟩ (k / 2 ^ Nsteps)
      ⟨((1 % p : ℕ) : ZMod p), ((0 : ℕ) : ZMod p)⟩
      ⟨((Gx % p : ℕ) : ZMod p), ((1 % p : ℕ) : ZMod p)⟩ := by
    rw [Nat.div_eq_of_lt hk]
    simpa only [ZMod.natCast_mod, Nat.cast_one, Nat.cast_zero] using
      TauCeti.Montgomery.LadderRel.zero
        (N := ((A + 2 : ℕ) : ZMod p)) (D := ((4 : ℕ) : ZMod p))
        (S := ⟨(Gx : ZMod p), (1 : ZMod p)⟩)
  have hrel := montLadderStepMod_iterate hp (A + 2) 4 Gx 1 k Nsteps
    (initMask, (1 % p, 0), (Gx % p, 1 % p)) (fun _ => hmask) hrel0
  simp only [Nat.cast_ofNat, Nat.cast_one] at hrel
  have hz : (((montLadderStepMod p (A + 2) 4 Gx 1 k)^[Nsteps]
      (initMask, (1 % p, 0), (Gx % p, 1 % p))).2.1.2 : ZMod p) = 0 := by
    rw [← ZMod.natCast_mod, hfin, Nat.cast_zero]
  exact montLadderRel_nsmul_eq_zero hp2 A Gx k hG hGx0 hrel hz

/-- Low-depth (`depth = d`) kernel-reducible certificate for `k • P = 0` on
`TauCeti.Montgomery.model A 1` via `repeatPow2 d (montLadderStepMod ...)`. -/
theorem montLadderPow2_certifies_nsmul_eq_zero {p : ℕ} [Fact p.Prime] (hp2 : (2 : ZMod p) ≠ 0)
    (A Gx d initMask k : ℕ) (hmask : initMask = 2 ^ (2 ^ d - 1)) (hk : k < 2 ^ (2 ^ d))
    {Gy : ZMod p}
    (hG : (TauCeti.Montgomery.model (A : ZMod p) 1).toAffine.Nonsingular (Gx : ZMod p) Gy)
    (hGx0 : (Gx : ZMod p) ≠ 0)
    (hcert :
      (repeatPow2 d (montLadderStepMod p (A + 2) 4 Gx 1 k)
        (initMask, (1 % p, 0), (Gx % p, 1 % p))).2.1.2 % p = 0) :
    k • (WeierstrassCurve.Affine.Point.some (Gx : ZMod p) Gy hG) = 0 := by
  rw [repeatPow2_eq_iterate] at hcert
  exact montLadderStepMod_iterate_nsmul_eq_zero hp2 A Gx initMask k (2 ^ d) hmask hk hG hGx0 hcert

/-- Checkpointed iteration chain: each step checks `g cur = mid` independently so kernel `rfl`
evaluation stays within default recursion depth on multi-hundred-bit scalars. -/
@[expose] def StepChain {α : Type*} (g : α → α) (P : α → Prop) : α → List α → Prop
  | cur, [] => P (g cur)
  | cur, mid :: rest => g cur = mid ∧ StepChain g P mid rest

/-- Soundness of `StepChain`: a valid chain of `mids` under `repeatPow2 d f` establishes `P` after
`(mids.length + 1) * 2 ^ d` iterations of `f`. -/
theorem stepChain_sound {α : Type*} (f : α → α) (d : ℕ) (P : α → Prop) :
    ∀ (cur : α) (mids : List α),
      StepChain (repeatPow2 d f) P cur mids →
      P (f^[((mids.length + 1) * 2 ^ d)] cur) := by
  intro cur mids
  induction mids generalizing cur with
  | nil =>
    intro h
    simpa [StepChain, repeatPow2_eq_iterate] using h
  | cons mid rest ih =>
    intro ⟨hstep, hrest⟩
    have hcur : f^[2 ^ d] cur = mid := by
      simpa [repeatPow2_eq_iterate] using hstep
    have hfin := ih mid hrest
    rw [← hcur, ← Function.iterate_add_apply] at hfin
    have hlen : (rest.length + 1) * 2 ^ d + 2 ^ d = ((mid :: rest).length + 1) * 2 ^ d := by
      simp [Nat.add_mul]
    rwa [hlen] at hfin

/-- Low-overhead direct-`Nat` Montgomery doubling step matching `montDoubleMod` without typeclass
dispatch overhead during kernel `rfl` reduction. -/
@[expose] def montDoubleFast (p N D x z : ℕ) : ℕ × ℕ :=
  let a := Nat.mod (Nat.add x z) p
  let b := Nat.mod (Nat.sub (Nat.add x p) (Nat.mod z p)) p
  let aa := Nat.mod (Nat.mul a a) p
  let bb := Nat.mod (Nat.mul b b) p
  let c := Nat.mod (Nat.sub (Nat.add aa p) bb) p
  let x' := Nat.mod (Nat.mul (Nat.mod (Nat.mul D aa) p) bb) p
  let z' := Nat.mod (Nat.mul c (Nat.mod (Nat.add (Nat.mul D bb) (Nat.mul N c)) p)) p
  (x', z')

/-- Low-overhead direct-`Nat` Montgomery differential addition matching `montDiffAddMod`. -/
@[expose] def montDiffAddFast (p px pz qx qz dx dz : ℕ) : ℕ × ℕ :=
  let a := Nat.mod (Nat.sub (Nat.add (Nat.mul px qx) p) (Nat.mod (Nat.mul pz qz) p)) p
  let c := Nat.mod (Nat.sub (Nat.add (Nat.mul px qz) p) (Nat.mod (Nat.mul qx pz) p)) p
  let x' := Nat.mod (Nat.mul (Nat.mod (Nat.mul 4 dz) p) (Nat.mod (Nat.mul a a) p)) p
  let z' := Nat.mod (Nat.mul (Nat.mod (Nat.mul 4 dx) p) (Nat.mod (Nat.mul c c) p)) p
  (x', z')

/-- Low-overhead direct-`Nat` Montgomery ladder step equal to `montLadderStepMod`. -/
@[expose] def montStepFast (p N D sx sz k : ℕ)
    (st : ℕ × (ℕ × ℕ) × (ℕ × ℕ)) : ℕ × (ℕ × ℕ) × (ℕ × ℕ) :=
  match st with
  | (mask, (x1, z1), (x2, z2)) =>
    match Nat.beq mask 0 with
    | true => st
    | false =>
      let nxt :=
        match Nat.beq (Nat.mod (Nat.div k mask) 2) 1 with
        | true => (montDiffAddFast p x2 z2 x1 z1 sx sz, montDoubleFast p N D x2 z2)
        | false => (montDoubleFast p N D x1 z1, montDiffAddFast p x2 z2 x1 z1 sx sz)
      (Nat.div mask 2, nxt)

private lemma nat_beq_false_of_ne {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b with
  | false => rfl
  | true => exact absurd (Nat.eq_of_beq_eq_true hb) h

private lemma montDoubleFast_eq (p N D x z : ℕ) :
    montDoubleFast p N D x z = montDoubleMod p N D x z := by
  unfold montDoubleFast montDoubleMod
  change ((D * ((x + z) % p * ((x + z) % p) % p) % p *
      ((x + p - z % p) % p * ((x + p - z % p) % p) % p)) % p,
      ((((x + z) % p * ((x + z) % p) % p + p -
          ((x + p - z % p) % p * ((x + p - z % p) % p) % p)) % p) *
        ((D * ((x + p - z % p) % p * ((x + p - z % p) % p) % p) +
          N * (((x + z) % p * ((x + z) % p) % p + p -
            ((x + p - z % p) % p * ((x + p - z % p) % p) % p)) % p)) % p)) % p) = _
  dsimp only
  rw [Nat.mod_mod ((x + p - z % p) % p * ((x + p - z % p) % p)) p]
  congr 1
  simp only [Nat.mod_mul_mod, Nat.mul_mod_mod, mul_assoc]

private lemma montDiffAddFast_eq (p px pz qx qz dx dz : ℕ) :
    montDiffAddFast p px pz qx qz dx dz = montDiffAddMod p px pz qx qz dx dz := rfl

/-- `montStepFast` equals `montLadderStepMod`. -/
theorem montStepFast_eq (p N D sx sz k : ℕ) (st : ℕ × (ℕ × ℕ) × (ℕ × ℕ)) :
    montStepFast p N D sx sz k st = montLadderStepMod p N D sx sz k st := by
  rcases st with ⟨mask, ⟨x1, z1⟩, ⟨x2, z2⟩⟩
  unfold montStepFast montLadderStepMod
  by_cases hm : mask = 0
  · subst hm; rfl
  · have hbeq : Nat.beq mask 0 = false := nat_beq_false_of_ne hm
    simp only [hbeq, hm, ↓reduceIte, montDoubleFast_eq, montDiffAddFast_eq]
    cases hb : Nat.beq (Nat.mod (Nat.div k mask) 2) 1
    · have hfalse : ((k / mask) % 2 == 1) = false := hb
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
      rfl
    · have htrue : ((k / mask) % 2 == 1) = true := hb
      simp only [htrue, ↓reduceIte]
      rfl

/-- Checkpointed low-depth kernel certificate for `k • P = 0` on `TauCeti.Montgomery.model A 1`
via `StepChain (repeatPow2 d (montStepFast ...))`. -/
theorem montLadderChain_certifies_nsmul_eq_zero {p : ℕ} [Fact p.Prime] (hp2 : (2 : ZMod p) ≠ 0)
    (A Gx d initMask k : ℕ) (mids : List (ℕ × (ℕ × ℕ) × (ℕ × ℕ)))
    (hmask : initMask = 2 ^ ((mids.length + 1) * 2 ^ d - 1))
    (hk : k < 2 ^ ((mids.length + 1) * 2 ^ d))
    {Gy : ZMod p}
    (hG : (TauCeti.Montgomery.model (A : ZMod p) 1).toAffine.Nonsingular (Gx : ZMod p) Gy)
    (hGx0 : (Gx : ZMod p) ≠ 0)
    (hcert : StepChain (repeatPow2 d (montStepFast p (A + 2) 4 Gx 1 k))
      (fun st => st.2.1.2 % p = 0)
      (initMask, (1 % p, 0), (Gx % p, 1 % p)) mids) :
    k • (WeierstrassCurve.Affine.Point.some (Gx : ZMod p) Gy hG) = 0 := by
  have hfeq : montStepFast p (A + 2) 4 Gx 1 k = montLadderStepMod p (A + 2) 4 Gx 1 k :=
    funext (montStepFast_eq p (A + 2) 4 Gx 1 k)
  have hfin : ((montLadderStepMod p (A + 2) 4 Gx 1 k)^[((mids.length + 1) * 2 ^ d)]
      (initMask, (1 % p, 0), (Gx % p, 1 % p))).2.1.2 % p = 0 := by
    rw [← hfeq]
    exact stepChain_sound (montStepFast p (A + 2) 4 Gx 1 k) d (fun st => st.2.1.2 % p = 0)
      (initMask, (1 % p, 0), (Gx % p, 1 % p)) mids hcert
  exact montLadderStepMod_iterate_nsmul_eq_zero hp2 A Gx initMask k
    ((mids.length + 1) * 2 ^ d) hmask hk hG hGx0 hfin

/-! ### Section 3, Eq. (4): Edwards and Twisted Edwards Curves -/

/-- Counterexample (i) to Section 3, Eq. (4) (`paper.md:95-98`): `v (1 - v) ≠ 0` alone does not
exclude `u = 0`, where `u x² + y² = 1 + v x² y²` degenerates (e.g. `u = 0, v = 2` over `GF(7)`
admits the affine point `P = (3, 3)` with zero unified doubling denominator
`1 - v x² y² = 0`). -/
theorem eq4_degenerate_u_zero_counterexample :
    let u : ZMod 7 := 0
    let v : ZMod 7 := 2
    let x : ZMod 7 := 3
    let y : ZMod 7 := 3
    v * (1 - v) ≠ 0 ∧
      u * x ^ 2 + y ^ 2 = 1 + v * x ^ 2 * y ^ 2 ∧
      1 - v * x * x * y * y = 0 := by
  decide

/-- Counterexample (ii) to Section 3, Eq. (4) (`paper.md:95-98`): `v (1 - v) ≠ 0` alone does not
exclude `u = v`, where `u x² + y² = 1 + v x² y²` factors as `(u x² - 1) (1 - y²) = 0`. -/
theorem eq4_reducible_u_eq_v_counterexample {F : Type*} [Field F] (u x y : F) :
    (u * x ^ 2 + y ^ 2 = 1 + u * x ^ 2 * y ^ 2) ↔ (u * x ^ 2 - 1) * (1 - y ^ 2) = 0 := by
  constructor
  · intro h
    linear_combination h
  · intro h
    linear_combination h

/-- Concrete instance of `eq4_reducible_u_eq_v_counterexample` over `GF(5)` with `u = v = 2`,
satisfying `v (1 - v) ≠ 0`. -/
theorem eq4_reducible_u_eq_v_gf5 :
    let u : ZMod 5 := 2
    let v : ZMod 5 := 2
    v * (1 - v) ≠ 0 ∧ ∀ x y : ZMod 5,
      u * x ^ 2 + y ^ 2 = 1 + v * x ^ 2 * y ^ 2 ↔ (u * x ^ 2 - 1) * (1 - y ^ 2) = 0 := by
  decide

/-- Counterexample (iii) to Section 3, Eq. (4) (`paper.md:95-98`): even for untwisted Edwards
(`u = 1`) with `v (1 - v) ≠ 0`, when `v` is a square in `GF(q)`, the unified addition and doubling
denominator can vanish on affine points — here over `GF(13)` with `u = 1`, `v = 3 = 4²`, and
`P = (4, 6)`, doubling `P + P` has zero denominator `1 + v x² y² = 0`. -/
theorem eq4_incomplete_square_v_counterexample :
    let v : ZMod 13 := 3
    let x : ZMod 13 := 4
    let y : ZMod 13 := 6
    v * (1 - v) ≠ 0 ∧
      x ^ 2 + y ^ 2 = 1 + v * x ^ 2 * y ^ 2 ∧
      1 + v * x * x * y * y = 0 := by
  decide

/-- A twisted Edwards curve `u x² + y² = 1 + v x² y²` over a commutative ring `R` with proper
non-degeneracy conditions `u ≠ 0`, `v ≠ 0`, `u ≠ v` (Section 3, Eq. 4 repaired). -/
@[ext]
structure TwistedEdwardsCurve (R : Type*) [CommRing R] where
  /-- The coefficient `u` of `x²` in `u x² + y² = 1 + v x² y²`. -/
  u : R
  /-- The coefficient `v` of `x² y²` in `u x² + y² = 1 + v x² y²`. -/
  v : R
  /-- Non-degeneracy: `u ≠ 0`. -/
  u_ne_zero : u ≠ 0
  /-- Non-degeneracy: `v ≠ 0`. -/
  v_ne_zero : v ≠ 0
  /-- Non-degeneracy: `u ≠ v` (prevents splitting into `(u x² - 1)(1 - y²) = 0`). -/
  u_ne_v : u ≠ v

namespace TwistedEdwardsCurve

section Basic

variable {R : Type*} [CommRing R] (E : TwistedEdwardsCurve R)

/-- The affine twisted Edwards equation `u x² + y² = 1 + v x² y²`. -/
@[expose] def Equation (x y : R) : Prop :=
  E.u * x ^ 2 + y ^ 2 = 1 + E.v * x ^ 2 * y ^ 2

instance [DecidableEq R] (x y : R) : Decidable (E.Equation x y) :=
  inferInstanceAs (Decidable (_ = _))

/-- An affine point on the twisted Edwards curve `E`. -/
@[ext]
structure Point where
  /-- The `x`-coordinate. -/
  x : R
  /-- The `y`-coordinate. -/
  y : R
  /-- Proof that `(x, y)` satisfies `E.Equation`. -/
  eq : E.Equation x y
  deriving DecidableEq

/-- The neutral element `(0, 1)` on `E`. -/
def zero : E.Point := ⟨0, 1, by simp [Equation]⟩

/-- The `x`-coordinate of `E.zero` is `0`. -/
@[simp] theorem zero_x : E.zero.x = 0 := by rfl

/-- The `y`-coordinate of `E.zero` is `1`. -/
@[simp] theorem zero_y : E.zero.y = 1 := by rfl

/-- Point negation `(x, y) ↦ (-x, y)` on `E`. -/
def neg (P : E.Point) : E.Point := ⟨-P.x, P.y, by simpa [Equation] using P.eq⟩

/-- The `x`-coordinate of `E.neg P` is `-P.x`. -/
@[simp] theorem neg_x (P : E.Point) : (E.neg P).x = -P.x := by rfl

/-- The `y`-coordinate of `E.neg P` is `P.y`. -/
@[simp] theorem neg_y (P : E.Point) : (E.neg P).y = P.y := by rfl

/-- Negation is involutive on `E.Point`. -/
@[simp] theorem neg_neg (P : E.Point) : E.neg (E.neg P) = P := by
  ext <;> simp

end Basic

section Complete

variable {F : Type*} [Field F] (E : TwistedEdwardsCurve F)

/-- Underlying untwisted `EdwardsCurve F` with parameter `d = v / u`, equivalent to `E` when
`u` is a square in `F`. -/
noncomputable def toUntwistedEdwards : EdwardsCurve F where
  d := E.v / E.u
  d_ne_zero := div_ne_zero E.v_ne_zero E.u_ne_zero
  d_ne_one := by
    intro h
    exact E.u_ne_v ((div_eq_one_iff_eq E.u_ne_zero).mp h).symm

/-- When `u = c²` is a square and `v` is a non-square, `v / u` is a non-square. -/
theorem not_isSquare_div_of_isSquare {c : F} (hc : c ^ 2 = E.u) (hv : ¬ IsSquare E.v) :
    ¬ IsSquare E.toUntwistedEdwards.d := by
  intro ⟨r, hr⟩
  have hcr : (c * r) * (c * r) = E.v := by
    have h0 : r * r = E.v / E.u := hr.symm
    calc (c * r) * (c * r) = c ^ 2 * (r * r) := by ring
      _ = E.u * (E.v / E.u) := by rw [hc, h0]
      _ = E.v := mul_div_cancel₀ E.v E.u_ne_zero
  exact hv ⟨c * r, hcr.symm⟩

/-- Scaling equivalence `(x, y) ↦ (c * x, y)` from `E.Point` to `E.toUntwistedEdwards.Point`
whenever `c ^ 2 = E.u`. -/
noncomputable def equivUntwisted {c : F} (hc : c ^ 2 = E.u) :
    E.Point ≃ E.toUntwistedEdwards.Point where
  toFun P :=
    { x := c * P.x
      y := P.y
      eq := by
        have hP : E.u * P.x ^ 2 + P.y ^ 2 = 1 + E.v * P.x ^ 2 * P.y ^ 2 := P.eq
        have hu : E.u ≠ 0 := E.u_ne_zero
        simp only [EdwardsCurve.Equation, toUntwistedEdwards]
        have hcx : (c * P.x) ^ 2 = E.u * P.x ^ 2 := by rw [mul_pow, hc]
        have hdiv : E.v / E.u * (E.u * P.x ^ 2) * P.y ^ 2 = E.v * P.x ^ 2 * P.y ^ 2 := by
          rw [← mul_assoc, div_mul_cancel₀ _ hu]
        rw [hcx, hdiv]
        exact hP }
  invFun Q :=
    { x := Q.x / c
      y := Q.y
      eq := by
        have hu : E.u ≠ 0 := E.u_ne_zero
        have hQ : Q.x ^ 2 + Q.y ^ 2 = 1 + (E.v / E.u) * Q.x ^ 2 * Q.y ^ 2 := Q.eq
        simp only [Equation]
        rw [div_pow, hc]
        have h1 : E.u * (Q.x ^ 2 / E.u) = Q.x ^ 2 := mul_div_cancel₀ _ hu
        have h2 : E.v * (Q.x ^ 2 / E.u) * Q.y ^ 2 = (E.v / E.u) * Q.x ^ 2 * Q.y ^ 2 := by ring
        rw [h1, h2]
        exact hQ }
  left_inv P := by
    have hc0 : c ≠ 0 := fun h => E.u_ne_zero (by rw [← hc, h]; ring)
    ext
    · exact mul_div_cancel_left₀ P.x hc0
    · rfl
  right_inv Q := by
    have hc0 : c ≠ 0 := fun h => E.u_ne_zero (by rw [← hc, h]; ring)
    ext
    · exact mul_div_cancel₀ Q.x hc0
    · rfl

/-- **Completeness of the twisted Edwards unified addition denominators**: when `IsSquare E.u` and
`¬ IsSquare E.v`, both denominators `1 ± E.v * P.x * Q.x * P.y * Q.y` are nonzero for all affine
points `P, Q : E.Point` (so addition and doubling are unified with no point at infinity). -/
theorem denom_ne_zero (hu : IsSquare E.u) (hv : ¬ IsSquare E.v) (P Q : E.Point) :
    1 + E.v * P.x * Q.x * P.y * Q.y ≠ 0 ∧ 1 - E.v * P.x * Q.x * P.y * Q.y ≠ 0 := by
  obtain ⟨c, hc⟩ := hu
  have hc2 : c ^ 2 = E.u := by rw [sq, hc]
  have hd : ¬ IsSquare E.toUntwistedEdwards.d := E.not_isSquare_div_of_isSquare hc2 hv
  have hden := E.toUntwistedEdwards.denom_ne_zero hd
    (E.equivUntwisted hc2 P) (E.equivUntwisted hc2 Q)
  have hmul : E.toUntwistedEdwards.d * (E.equivUntwisted hc2 P).x *
      (E.equivUntwisted hc2 Q).x * (E.equivUntwisted hc2 P).y *
      (E.equivUntwisted hc2 Q).y = E.v * P.x * Q.x * P.y * Q.y := by
    simp only [toUntwistedEdwards, equivUntwisted]
    change (E.v / E.u) * (c * P.x) * (c * Q.x) * P.y * Q.y = _
    calc (E.v / E.u) * (c * P.x) * (c * Q.x) * P.y * Q.y
        = (E.v / E.u) * c ^ 2 * P.x * Q.x * P.y * Q.y := by ring
      _ = (E.v / E.u) * E.u * P.x * Q.x * P.y * Q.y := by rw [hc2]
      _ = E.v * P.x * Q.x * P.y * Q.y := by rw [div_mul_cancel₀ _ E.u_ne_zero]
  simpa [hmul] using hden

/-- Complete unified twisted Edwards addition law (Section 3, Eq. 4 repaired):
`(x₁, y₁) + (x₂, y₂) = ((x₁ y₂ + x₂ y₁)/(1 + v x₁ x₂ y₁ y₂),
  (y₁ y₂ - u x₁ x₂)/(1 - v x₁ x₂ y₁ y₂))`. -/
def add (hu : IsSquare E.u) (hv : ¬ IsSquare E.v) (P Q : E.Point) : E.Point where
  x := (P.x * Q.y + Q.x * P.y) / (1 + E.v * P.x * Q.x * P.y * Q.y)
  y := (P.y * Q.y - E.u * P.x * Q.x) / (1 - E.v * P.x * Q.x * P.y * Q.y)
  eq := by
    obtain ⟨c, hc⟩ := hu
    have hc2 : c ^ 2 = E.u := by rw [sq, hc]
    have hc0 : c ≠ 0 := fun h => E.u_ne_zero (by rw [← hc2, h]; ring)
    have hd : ¬ IsSquare E.toUntwistedEdwards.d := E.not_isSquare_div_of_isSquare hc2 hv
    let R := E.toUntwistedEdwards.add hd (E.equivUntwisted hc2 P) (E.equivUntwisted hc2 Q)
    have hR := ((E.equivUntwisted hc2).symm R).eq
    have hmul : E.toUntwistedEdwards.d * (c * P.x) * (c * Q.x) * P.y * Q.y =
        E.v * P.x * Q.x * P.y * Q.y := by
      simp only [toUntwistedEdwards]
      calc (E.v / E.u) * (c * P.x) * (c * Q.x) * P.y * Q.y
          = (E.v / E.u) * c ^ 2 * P.x * Q.x * P.y * Q.y := by ring
        _ = (E.v / E.u) * E.u * P.x * Q.x * P.y * Q.y := by rw [hc2]
        _ = E.v * P.x * Q.x * P.y * Q.y := by rw [div_mul_cancel₀ _ E.u_ne_zero]
    have hRx : ((E.equivUntwisted hc2).symm R).x =
        (P.x * Q.y + Q.x * P.y) / (1 + E.v * P.x * Q.x * P.y * Q.y) := by
      change (E.toUntwistedEdwards.add hd (E.equivUntwisted hc2 P)
        (E.equivUntwisted hc2 Q)).x / c = _
      rw [EdwardsCurve.add_x]
      change (c * P.x * Q.y + c * Q.x * P.y) /
        (1 + E.toUntwistedEdwards.d * (c * P.x) * (c * Q.x) * P.y * Q.y) / c = _
      rw [hmul, show c * P.x * Q.y + c * Q.x * P.y = c * (P.x * Q.y + Q.x * P.y) by ring,
        mul_div_assoc, mul_div_cancel_left₀ _ hc0]
    have hRy : ((E.equivUntwisted hc2).symm R).y =
        (P.y * Q.y - E.u * P.x * Q.x) / (1 - E.v * P.x * Q.x * P.y * Q.y) := by
      change (E.toUntwistedEdwards.add hd (E.equivUntwisted hc2 P) (E.equivUntwisted hc2 Q)).y = _
      rw [EdwardsCurve.add_y]
      change (P.y * Q.y - c * P.x * (c * Q.x)) /
        (1 - E.toUntwistedEdwards.d * (c * P.x) * (c * Q.x) * P.y * Q.y) = _
      rw [hmul, show P.y * Q.y - c * P.x * (c * Q.x) = P.y * Q.y - c ^ 2 * P.x * Q.x by ring, hc2]
    rwa [← hRx, ← hRy]

/-- The `x`-coordinate of `E.add hu hv P Q`. -/
@[simp] theorem add_x (hu : IsSquare E.u) (hv : ¬ IsSquare E.v) (P Q : E.Point) :
    (E.add hu hv P Q).x =
      (P.x * Q.y + Q.x * P.y) / (1 + E.v * P.x * Q.x * P.y * Q.y) := by rfl

/-- The `y`-coordinate of `E.add hu hv P Q`. -/
@[simp] theorem add_y (hu : IsSquare E.u) (hv : ¬ IsSquare E.v) (P Q : E.Point) :
    (E.add hu hv P Q).y =
      (P.y * Q.y - E.u * P.x * Q.x) / (1 - E.v * P.x * Q.x * P.y * Q.y) := by rfl

/-- Left identity for `E.add`. -/
theorem zero_add (hu : IsSquare E.u) (hv : ¬ IsSquare E.v) (P : E.Point) :
    E.add hu hv E.zero P = P := by
  ext <;> simp

/-- Right identity for `E.add`. -/
theorem add_zero (hu : IsSquare E.u) (hv : ¬ IsSquare E.v) (P : E.Point) :
    E.add hu hv P E.zero = P := by
  ext <;> simp

/-- Commutativity of `E.add`. -/
theorem add_comm (hu : IsSquare E.u) (hv : ¬ IsSquare E.v) (P Q : E.Point) :
    E.add hu hv P Q = E.add hu hv Q P := by
  ext <;> simp <;> ring

/-- Left inverse cancellation for `E.add`. -/
theorem neg_add_cancel (hu : IsSquare E.u) (hv : ¬ IsSquare E.v) (P : E.Point) :
    E.add hu hv (E.neg P) P = E.zero := by
  have hden := (E.denom_ne_zero hu hv (E.neg P) P).2
  have heq : E.u * P.x ^ 2 + P.y ^ 2 = 1 + E.v * P.x ^ 2 * P.y ^ 2 := P.eq
  simp only [neg_x, neg_y] at hden
  ext <;> simp only [add_x, add_y, neg_x, neg_y, zero_x, zero_y]
  · ring
  · rw [div_eq_one_iff_eq hden]
    linear_combination heq

/-- Unified doubling formula on `E`: `E.add hu hv P P` requires no separate branch for `P = Q`. -/
theorem add_self_x_y (hu : IsSquare E.u) (hv : ¬ IsSquare E.v) (P : E.Point) :
    (E.add hu hv P P).x = (2 * P.x * P.y) / (1 + E.v * P.x ^ 2 * P.y ^ 2) ∧
      (E.add hu hv P P).y = (P.y ^ 2 - E.u * P.x ^ 2) / (1 - E.v * P.x ^ 2 * P.y ^ 2) := by
  constructor <;> simp only [add_x, add_y] <;> ring_nf

end Complete

end TwistedEdwardsCurve

end Papers.arxiv_2408_02826
