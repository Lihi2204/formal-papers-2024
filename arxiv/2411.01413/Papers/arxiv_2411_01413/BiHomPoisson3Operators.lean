module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Othmen Ncib and Sergei Silvestrov, "Kupershmidt operators on 3-BiHom-Poisson color algebras and
3-BiHom-pre-Poisson color algebras structures", arXiv:2411.01413 (v1),
https://arxiv.org/abs/2411.01413v1. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2411_01413.BiHomPoisson3Reps

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Regular-Representation Counterexample and Operators on 3-BiHom-Poisson Color Algebras

Formalization of the regular-representation counterexample showing that the literal exponent
formula `\eqref{repr-BiHom-colr-Poisson3}` (`main.tex` line 759) fails when `β ≠ id`, together
with Kupershmidt operators, weight-zero Rota–Baxter operators, and the Rota–Baxter-induced
noncommutative `3`-BiHom-Poisson color algebra from Section 3 of Othmen Ncib and Sergei Silvestrov
(`arXiv:2411.01413v1`).

## Main declarations

- `Papers.arxiv_2411_01413.regCexGrading`,
  `Papers.arxiv_2411_01413.counterexample_literal_poisson3_rep_axiom3_regular_fails`.
- `Papers.arxiv_2411_01413.IsNoncommBiHomPoisson3Kupershmidt`,
  `Papers.arxiv_2411_01413.IsNoncommBiHomPoisson3RotaBaxter`,
  `Papers.arxiv_2411_01413.isNoncommBiHomPoisson3RotaBaxter_iff_kupershmidt_regular`,
  `Papers.arxiv_2411_01413.NoncommBiHomPoisson3ColorAlg.ofRotaBaxter` (`_mul`, `_bracket`,
  `_isMultiplicative`, `_isBiHomCommutative`, `_hom`).

## Source correspondence

- `main.tex` (`arXiv:2411.01413v1`, Section 3, lines 759, 813–844):
  - Counterexample to literal `\eqref{repr-BiHom-colr-Poisson3}` (line 759):
    `counterexample_literal_poisson3_rep_axiom3_regular_fails`.
  - Section 3.2 Kupershmidt / Rota–Baxter Definition and Theorem (lines 813–844):
    `IsNoncommBiHomPoisson3Kupershmidt`, `IsNoncommBiHomPoisson3RotaBaxter`,
    `isNoncommBiHomPoisson3RotaBaxter_iff_kupershmidt_regular`,
    `NoncommBiHomPoisson3ColorAlg.ofRotaBaxter`.
-/

@[expose] public section

open scoped DirectSum
open ColorAlgebra

namespace Papers.arxiv_2411_01413

/-! ### 1. Counterexample to literal `\eqref{repr-BiHom-colr-Poisson3}` (`main.tex` line 759) -/

section Counterexample

/-- Trivial `Unit`-grading on `Fin 4 → K` used for the regular-representation counterexample. -/
def regCexGrading (K : Type*) [Field K] : Unit → Submodule K (Fin 4 → K) := fun _ ↦ ⊤

/-- Evaluation of `regCexGrading` at any degree `a : Unit`. -/
@[simp]
theorem regCexGrading_apply (K : Type*) [Field K] (a : Unit) : regCexGrading K a = ⊤ := rfl

@[instance_reducible]
private noncomputable def regCexDecomp (K : Type*) [Field K] :
    DirectSum.Decomposition (regCexGrading K) :=
  let dec : (Fin 4 → K) →ₗ[K] DirectSum Unit (fun a ↦ ↥(regCexGrading K a)) :=
    DirectSum.lof K Unit (fun a ↦ ↥(regCexGrading K a)) () ∘ₗ
      (LinearMap.id.codRestrict (regCexGrading K ()) fun _ ↦ trivial)
  DirectSum.Decomposition.ofLinearMap (regCexGrading K) dec
    (LinearMap.ext fun x ↦ by
      simp only [dec, LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.id_apply]
      rfl)
    (DirectSum.linearMap_ext K fun a ↦ LinearMap.ext fun x ↦ by
      cases a
      simp only [dec, LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.id_apply]
      rfl)

private def regCexMul (K : Type*) [Field K] :
    (Fin 4 → K) →ₗ[K] (Fin 4 → K) →ₗ[K] (Fin 4 → K) :=
  LinearMap.mk₂ K
    (fun x y k ↦ match k with
      | 0 => x 0 * y 0
      | 1 => x 0 * y 1 + x 1 * y 0
      | 2 => x 0 * y 2 + x 2 * y 0
      | 3 => x 0 * y 3 + x 3 * y 0)
    (fun _ _ _ ↦ by funext k; fin_cases k <;> simp <;> ring)
    (fun _ _ _ ↦ by funext k; fin_cases k <;> simp <;> ring)
    (fun _ _ _ ↦ by funext k; fin_cases k <;> simp <;> ring)
    (fun _ _ _ ↦ by funext k; fin_cases k <;> simp <;> ring)

private lemma regCexMul_zero {K : Type*} [Field K] (x y : Fin 4 → K) :
    regCexMul K x y 0 = x 0 * y 0 := rfl

private lemma regCexMul_one {K : Type*} [Field K] (x y : Fin 4 → K) :
    regCexMul K x y 1 = x 0 * y 1 + x 1 * y 0 := rfl

private lemma regCexMul_two {K : Type*} [Field K] (x y : Fin 4 → K) :
    regCexMul K x y 2 = x 0 * y 2 + x 2 * y 0 := rfl

private lemma regCexMul_three {K : Type*} [Field K] (x y : Fin 4 → K) :
    regCexMul K x y 3 = x 0 * y 3 + x 3 * y 0 := rfl

private def regCexDet {K : Type*} [Field K] (x y z : Fin 4 → K) : K :=
  x 1 * (y 2 * z 3 - y 3 * z 2) - x 2 * (y 1 * z 3 - y 3 * z 1) + x 3 * (y 1 * z 2 - y 2 * z 1)

private def regCexBracket (K : Type*) [Field K] :
    (Fin 4 → K) →ₗ[K] (Fin 4 → K) →ₗ[K] (Fin 4 → K) →ₗ[K] (Fin 4 → K) :=
  LinearMap.mk₂ K
    (fun x y ↦
      { toFun := fun z k ↦ match k with | 0 => 0 | 1 => regCexDet x y z | 2 => 0 | 3 => 0
        map_add' := fun _ _ ↦ by funext k; fin_cases k <;> simp [regCexDet]; ring
        map_smul' := fun _ _ ↦ by funext k; fin_cases k <;> simp [regCexDet]; ring })
    (fun _ _ _ ↦ by ext z k; fin_cases k <;> simp [regCexDet]; ring)
    (fun _ _ _ ↦ by ext z k; fin_cases k <;> simp [regCexDet]; ring)
    (fun _ _ _ ↦ by ext z k; fin_cases k <;> simp [regCexDet]; ring)
    (fun _ _ _ ↦ by ext z k; fin_cases k <;> simp [regCexDet]; ring)

private lemma regCexBracket_zero {K : Type*} [Field K] (x y z : Fin 4 → K) :
    regCexBracket K x y z 0 = 0 := rfl

private lemma regCexBracket_one {K : Type*} [Field K] (x y z : Fin 4 → K) :
    regCexBracket K x y z 1 = regCexDet x y z := rfl

private lemma regCexBracket_two {K : Type*} [Field K] (x y z : Fin 4 → K) :
    regCexBracket K x y z 2 = 0 := rfl

private lemma regCexBracket_three {K : Type*} [Field K] (x y z : Fin 4 → K) :
    regCexBracket K x y z 3 = 0 := rfl

private lemma regCexBracket_nested_right {K : Type*} [Field K] (x y z t u : Fin 4 → K) :
    regCexBracket K x y (regCexBracket K z t u) 1 =
      (x 2 * y 3 - x 3 * y 2) * regCexDet z t u := by
  rw [regCexBracket_one, regCexDet, regCexBracket_one, regCexBracket_two, regCexBracket_three]
  ring

private lemma regCexBracket_nested_left {K : Type*} [Field K] (x y z t u : Fin 4 → K) :
    regCexBracket K (regCexBracket K x y z) t u 1 =
      regCexDet x y z * (t 2 * u 3 - t 3 * u 2) := by
  rw [regCexBracket_one, regCexDet, regCexBracket_one, regCexBracket_two, regCexBracket_three]
  ring

private lemma regCexBracket_nested_mid {K : Type*} [Field K] (x y z t u : Fin 4 → K) :
    regCexBracket K x (regCexBracket K y z t) u 1 =
      regCexDet y z t * (x 3 * u 2 - x 2 * u 3) := by
  rw [regCexBracket_one, regCexDet, regCexBracket_one, regCexBracket_two, regCexBracket_three]
  ring

private def regCexBeta (K : Type*) [Field K] : (Fin 4 → K) →ₗ[K] (Fin 4 → K) where
  toFun x k := match k with | 0 => x 0 | 1 => 2 * x 1 | 2 => 3 * x 2 | 3 => (1 / 3 : K) * x 3
  map_add' _ _ := by funext k; fin_cases k <;> simp <;> ring
  map_smul' _ _ := by funext k; fin_cases k <;> simp <;> ring

private lemma regCexBeta_zero {K : Type*} [Field K] (x : Fin 4 → K) :
    regCexBeta K x 0 = x 0 := rfl

private lemma regCexBeta_one {K : Type*} [Field K] (x : Fin 4 → K) :
    regCexBeta K x 1 = 2 * x 1 := rfl

private lemma regCexBeta_two {K : Type*} [Field K] (x : Fin 4 → K) :
    regCexBeta K x 2 = 3 * x 2 := rfl

private lemma regCexBeta_three {K : Type*} [Field K] (x : Fin 4 → K) :
    regCexBeta K x 3 = (1 / 3 : K) * x 3 := rfl

private def regCexUntwisted (K : Type*) [Field K] :
    NoncommPoisson3ColorAlg (regCexGrading K) (CommutationFactor.trivial Unit K) where
  mul := regCexMul K
  toLie3 :=
    { bracket := regCexBracket K
      bracket_even := fun _ _ _ _ _ _ _ _ _ ↦ trivial
      skew_12 := fun _ _ _ _ _ _ _ _ _ ↦ by
        rw [Units.smul_def]
        funext k; fin_cases k <;>
          simp only [Fin.reduceFinMk, CommutationFactor.trivial_apply, Units.val_one,
            Pi.neg_apply, Pi.smul_apply, smul_eq_mul, one_mul,
            regCexBracket_zero, regCexBracket_one, regCexBracket_two, regCexBracket_three,
            regCexDet, neg_zero]; ring
      skew_23 := fun _ _ _ _ _ _ _ _ _ ↦ by
        rw [Units.smul_def]
        funext k; fin_cases k <;>
          simp only [Fin.reduceFinMk, CommutationFactor.trivial_apply, Units.val_one,
            Pi.neg_apply, Pi.smul_apply, smul_eq_mul, one_mul,
            regCexBracket_zero, regCexBracket_one, regCexBracket_two, regCexBracket_three,
            regCexDet, neg_zero]; ring
      fundamental := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ↦ by
        rw [Units.smul_def, Units.smul_def]
        funext k; fin_cases k
        · simp only [Fin.reduceFinMk, Pi.add_apply, Pi.smul_apply,
            regCexBracket_zero, smul_zero, add_zero]
        · simp only [Fin.reduceFinMk, CommutationFactor.trivial_apply, Units.val_one,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul,
            regCexBracket_nested_right, regCexBracket_nested_left, regCexBracket_nested_mid,
            regCexDet]
          ring
        · simp only [Fin.reduceFinMk, Pi.add_apply, Pi.smul_apply,
            regCexBracket_two, smul_zero, add_zero]
        · simp only [Fin.reduceFinMk, Pi.add_apply, Pi.smul_apply,
            regCexBracket_three, smul_zero, add_zero] }
  mul_even := fun _ _ _ _ _ _ ↦ trivial
  mul_assoc := fun _ _ _ _ _ _ _ _ _ ↦ by
    funext k; fin_cases k <;>
      simp only [Fin.reduceFinMk,
        regCexMul_zero, regCexMul_one, regCexMul_two, regCexMul_three] <;> ring
  leibniz := fun _ _ _ _ _ _ _ _ _ _ _ _ ↦ by
    rw [Units.smul_def]
    funext k; fin_cases k
    · simp only [Fin.reduceFinMk, CommutationFactor.trivial_apply, Units.val_one,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        regCexBracket_zero, regCexMul_zero, mul_zero, zero_mul, add_zero]
    · simp only [Fin.reduceFinMk, CommutationFactor.trivial_apply, Units.val_one,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul,
        regCexBracket_zero, regCexBracket_one, regCexMul_one, regCexMul_two, regCexMul_three,
        regCexDet, mul_zero, zero_mul, add_zero]
      ring
    · simp only [Fin.reduceFinMk, CommutationFactor.trivial_apply, Units.val_one,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        regCexBracket_two, regCexMul_two, regCexBracket_zero, mul_zero, zero_mul, add_zero]
    · simp only [Fin.reduceFinMk, CommutationFactor.trivial_apply, Units.val_one,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        regCexBracket_three, regCexMul_three, regCexBracket_zero, mul_zero, zero_mul, add_zero]

private lemma regCexBeta_mul {K : Type*} [Field K] (x y : Fin 4 → K) :
    regCexMul K (regCexBeta K x) (regCexBeta K y) = regCexBeta K (regCexMul K x y) := by
  funext k; fin_cases k <;>
    simp only [Fin.reduceFinMk, regCexMul_zero, regCexMul_one, regCexMul_two, regCexMul_three,
      regCexBeta_zero, regCexBeta_one, regCexBeta_two, regCexBeta_three] <;> ring

private lemma regCexBeta_bracket {K : Type*} [Field K] [CharZero K] (x y z : Fin 4 → K) :
    regCexBeta K (regCexBracket K x y z) =
      regCexBracket K (regCexBeta K x) (regCexBeta K y) (regCexBeta K z) := by
  funext k; fin_cases k
  · simp only [Fin.reduceFinMk, regCexBeta_zero, regCexBracket_zero]
  · simp only [Fin.reduceFinMk, regCexBeta_one, regCexBracket_one, regCexDet,
      regCexBeta_two, regCexBeta_three]
    field_simp
  · simp only [Fin.reduceFinMk, regCexBeta_two, regCexBracket_two, mul_zero]
  · simp only [Fin.reduceFinMk, regCexBeta_three, regCexBracket_three, mul_zero]

private lemma regCexMul_comm {K : Type*} [Field K] (x y : Fin 4 → K) :
    regCexMul K x y = CommutationFactor.trivial Unit K () () • regCexMul K y x := by
  rw [Units.smul_def]
  funext k; fin_cases k <;>
    simp only [Fin.reduceFinMk, CommutationFactor.trivial_apply, Units.val_one,
      Pi.smul_apply, smul_eq_mul, one_mul,
      regCexMul_zero, regCexMul_one, regCexMul_two, regCexMul_three] <;> ring

private lemma regCexBeta_bijective (K : Type*) [Field K] [CharZero K] :
    Function.Bijective (regCexBeta K) :=
  ⟨fun x y h ↦ by
    funext k; have hk := congrArg (· k) h
    fin_cases k
    · exact hk
    · exact mul_left_cancel₀ (by norm_num : (2 : K) ≠ 0) hk
    · exact mul_left_cancel₀ (by norm_num : (3 : K) ≠ 0) hk
    · exact mul_left_cancel₀ (by norm_num : (1 / 3 : K) ≠ 0) hk,
   fun y ↦ ⟨fun k ↦ match k with
      | 0 => y 0 | 1 => (1 / 2 : K) * y 1 | 2 => (1 / 3 : K) * y 2 | 3 => 3 * y 3,
    by funext k; fin_cases k <;> simp [regCexBeta]⟩⟩

/-- Counterexample to the literal exponent formula `\eqref{repr-BiHom-colr-Poisson3}` (`main.tex`
line 759): on a `4`-dimensional regular commutative `3`-BiHom-Poisson algebra over a
characteristic-zero field `K` (even with trivial `Unit`-grading, trivial commutation factor
`ε = 1`, and `α = id`), the regular representation `(g, ad, L, R, α, β)` violates the literal
identity
`ad(αβ x, μ(β y, β z)) ∘ α²β = R(αβ z) ∘ ad(x, β² y) ∘ αβ + L(αβ y) ∘ ad(α x, β z) ∘ α²`. -/
theorem counterexample_literal_poisson3_rep_axiom3_regular_fails
    {K : Type*} [Field K] [CharZero K] :
    ∃ (h𝒢 : DirectSum.Decomposition (regCexGrading K))
      (P : NoncommBiHomPoisson3ColorAlg (regCexGrading K) (CommutationFactor.trivial Unit K)),
      let _ := h𝒢
      DirectSum.IsInternal (regCexGrading K) ∧
      P.IsRegular ∧ P.IsBiHomCommutative ∧
      ∃ x y z v : Fin 4 → K,
        x ∈ regCexGrading K () ∧ y ∈ regCexGrading K () ∧
        z ∈ regCexGrading K () ∧ v ∈ regCexGrading K () ∧
        P.bracket (P.alpha (P.beta x)) (P.mul (P.beta y) (P.beta z))
            (P.alpha (P.alpha (P.beta v))) ≠
          P.mul (P.bracket x (P.beta (P.beta y)) (P.alpha (P.beta v))) (P.alpha (P.beta z)) +
            P.mul (P.alpha (P.beta y))
              (P.bracket (P.alpha x) (P.beta z) (P.alpha (P.alpha v))) := by
  have hβ_mul : ∀ ⦃a b : Unit⦄ ⦃x y : Fin 4 → K⦄, x ∈ regCexGrading K a → y ∈ regCexGrading K b →
      (regCexUntwisted K).mul (regCexBeta K x) (regCexBeta K y) =
        regCexBeta K ((regCexUntwisted K).mul x y) :=
    fun _ _ x y _ _ ↦ regCexBeta_mul x y
  have hβ_br : ∀ ⦃a b c : Unit⦄ ⦃x y z : Fin 4 → K⦄, x ∈ regCexGrading K a →
      y ∈ regCexGrading K b → z ∈ regCexGrading K c →
      regCexBeta K ((regCexUntwisted K).toLie3.bracket x y z) =
        (regCexUntwisted K).toLie3.bracket (regCexBeta K x) (regCexBeta K y)
          (regCexBeta K z) :=
    fun _ _ _ x y z _ _ _ ↦ regCexBeta_bracket x y z
  have hεcomm : ∀ ⦃a b : Unit⦄ ⦃x y : Fin 4 → K⦄, x ∈ regCexGrading K a → y ∈ regCexGrading K b →
      (regCexUntwisted K).mul x y =
        CommutationFactor.trivial Unit K a b • (regCexUntwisted K).mul y x :=
    fun _ _ x y _ _ ↦ regCexMul_comm x y
  let h𝒢 : DirectSum.Decomposition (regCexGrading K) := regCexDecomp K
  have hInt : DirectSum.IsInternal (regCexGrading K) :=
    let _ := h𝒢
    DirectSum.Decomposition.isInternal (regCexGrading K)
  let P := NoncommBiHomPoisson3ColorAlg.ofPoissonTwist (regCexUntwisted K) LinearMap.id
    (regCexBeta K) (fun _ _ _ ↦ trivial) (fun _ _ _ ↦ trivial) (fun _ ↦ rfl)
    (fun _ _ _ _ _ _ ↦ rfl) hβ_mul (fun _ _ _ _ _ _ _ _ _ ↦ rfl) hβ_br
  refine ⟨h𝒢, P, hInt,
    ⟨NoncommBiHomPoisson3ColorAlg.ofPoissonTwist_isMultiplicative (regCexUntwisted K)
      LinearMap.id (regCexBeta K)
      (fun _ _ _ ↦ trivial) (fun _ _ _ ↦ trivial) (fun _ ↦ rfl)
      (fun _ _ _ _ _ _ ↦ rfl) hβ_mul (fun _ _ _ _ _ _ _ _ _ ↦ rfl) hβ_br,
      Function.bijective_id, regCexBeta_bijective K⟩,
    NoncommBiHomPoisson3ColorAlg.ofPoissonTwist_isBiHomCommutative (regCexUntwisted K)
      LinearMap.id (regCexBeta K)
      (fun _ _ _ ↦ trivial) (fun _ _ _ ↦ trivial) (fun _ ↦ rfl)
      (fun _ _ _ _ _ _ ↦ rfl) hβ_mul (fun _ _ _ _ _ _ _ _ _ ↦ rfl) hβ_br hεcomm,
    ![0, 1, 0, 0], ![0, 0, 1, 0], ![1, 0, 0, 0], ![0, 0, 0, 1],
    trivial, trivial, trivial, trivial, fun h ↦ ?_⟩
  have h1 := congrArg (· 1) h
  have hm : P.mul = twistMul (regCexUntwisted K).mul LinearMap.id (regCexBeta K) := rfl
  have hb : P.bracket = twistBracket (regCexUntwisted K).toLie3 LinearMap.id (regCexBeta K) := rfl
  have hα : P.alpha = LinearMap.id := rfl
  have hβ : P.beta = regCexBeta K := rfl
  rw [hb, hm, hα, hβ] at h1
  norm_num [twistMul_apply, twistBracket_apply, regCexUntwisted, regCexBeta, regCexMul,
    regCexBracket, regCexDet] at h1

end Counterexample

/-! ### 2. Kupershmidt and Rota–Baxter operators on 3-BiHom-Poisson algebras (lines 813–844) -/

section KupershmidtAndRotaBaxter

variable {R Γ g V : Type*} [CommRing R] [AddCommGroup Γ]
  [AddCommGroup g] [Module R g] [AddCommGroup V] [Module R V]
  {𝒢 : Γ → Submodule R g} {𝒱 : Γ → Submodule R V} {ε : CommutationFactor Γ R}

/-- Predicate that `T : V →ₗ[R] g` is a Kupershmidt operator on a noncommutative
`3`-BiHom-Poisson color algebra `P` with respect to a representation `M` (`main.tex`
lines 815–820). -/
structure IsNoncommBiHomPoisson3Kupershmidt (P : NoncommBiHomPoisson3ColorAlg 𝒢 ε)
    (M : NoncommBiHomPoisson3Rep P 𝒱)
    (hαV : Function.Bijective M.toLie3Rep.alphaV) (hβV : Function.Bijective M.toLie3Rep.betaV)
    (T : V →ₗ[R] g) : Prop where
  /-- Kupershmidt operator on the underlying BiHom-associative color algebra. -/
  toAssocKupershmidt : IsBiHomAssocKupershmidt P.toBiHomAssoc M.toBimodule T
  /-- Kupershmidt operator on the underlying `3`-BiHom-Lie color algebra. -/
  toLie3Kupershmidt : IsBiHomLie3Kupershmidt P.toBiHomLie3 M.toLie3Rep hαV hβV T

/-- Predicate that `Rop : g →ₗ[R] g` is a Rota–Baxter operator of weight zero on a noncommutative
`3`-BiHom-Poisson color algebra `P` (`main.tex` lines 821–829). -/
structure IsNoncommBiHomPoisson3RotaBaxter (P : NoncommBiHomPoisson3ColorAlg 𝒢 ε)
    (Rop : g →ₗ[R] g) : Prop where
  /-- Weight-zero Rota–Baxter operator on `P.toBiHomAssoc`. -/
  toAssocRotaBaxter : IsBiHomAssocRotaBaxter P.toBiHomAssoc Rop
  /-- Weight-zero Rota–Baxter operator on `P.toBiHomLie3`. -/
  toLie3RotaBaxter : IsBiHomLie3RotaBaxter P.toBiHomLie3 Rop

/-- On a regular noncommutative `3`-BiHom-Poisson color algebra `P`, a weight-zero Rota–Baxter
operator is equivalent to a Kupershmidt operator with respect to `P.regularRep hreg` (`main.tex`
lines 821–829). -/
theorem isNoncommBiHomPoisson3RotaBaxter_iff_kupershmidt_regular [DecidableEq Γ]
    [DirectSum.Decomposition 𝒢] (P : NoncommBiHomPoisson3ColorAlg 𝒢 ε) (hreg : P.IsRegular)
    (Rop : g →ₗ[R] g) :
    IsNoncommBiHomPoisson3RotaBaxter P Rop ↔
      IsNoncommBiHomPoisson3Kupershmidt P (P.regularRep hreg) hreg.2.1 hreg.2.2 Rop :=
  ⟨fun ⟨hA, hL⟩ ↦
    ⟨(isBiHomAssocRotaBaxter_iff_kupershmidt_regular P.toBiHomAssoc Rop hreg.1.1).mp hA,
      (isBiHomLie3RotaBaxter_iff_kupershmidt_ad P.toBiHomLie3
        ⟨hreg.1.2, hreg.2.1, hreg.2.2⟩ Rop).mp hL⟩,
   fun ⟨hA, hL⟩ ↦
    ⟨(isBiHomAssocRotaBaxter_iff_kupershmidt_regular P.toBiHomAssoc Rop hreg.1.1).mpr hA,
      (isBiHomLie3RotaBaxter_iff_kupershmidt_ad P.toBiHomLie3
        ⟨hreg.1.2, hreg.2.1, hreg.2.2⟩ Rop).mpr hL⟩⟩

/-- Any Rota–Baxter operator `Rop` of weight zero on a noncommutative `3`-BiHom-Poisson color
algebra `P` induces a noncommutative `3`-BiHom-Poisson color algebra `(g, {·,·,·}_R, μ_R, ε, α, β)`
(`main.tex` Theorem lines 831–844). -/
def NoncommBiHomPoisson3ColorAlg.ofRotaBaxter (P : NoncommBiHomPoisson3ColorAlg 𝒢 ε)
    (Rop : g →ₗ[R] g) (hR : IsNoncommBiHomPoisson3RotaBaxter P Rop) :
    NoncommBiHomPoisson3ColorAlg 𝒢 ε :=
  NoncommBiHomPoisson3ColorAlg.ofAssocAndLie3
    (BiHomAssocColorAlg.ofRotaBaxter hR.toAssocRotaBaxter)
    (P.toBiHomLie3.ofRotaBaxter Rop hR.toLie3RotaBaxter)
    rfl rfl
    (fun a b c d x y z t hx hy hz ht ↦ by
      have hRx := hR.toAssocRotaBaxter.even hx
      have hRy := hR.toAssocRotaBaxter.even hy
      have hRz := hR.toAssocRotaBaxter.even hz
      have hRt := hR.toAssocRotaBaxter.even ht
      have hαR : ∀ s, P.alpha (Rop s) = Rop (P.alpha s) :=
        fun s ↦ (hR.toAssocRotaBaxter.map_alpha s).symm
      have hβR : ∀ s, P.beta (Rop s) = Rop (P.beta s) :=
        fun s ↦ (hR.toAssocRotaBaxter.map_beta s).symm
      simp only [BiHomAssocColorAlg.ofRotaBaxter_mul, BiHomAssocColorAlg.ofRotaBaxter_alpha,
        BiHomAssocColorAlg.ofRotaBaxter_beta, BiHomLie3ColorAlg.ofRotaBaxter_bracket,
        NoncommBiHomPoisson3ColorAlg.toBiHomAssoc_alpha,
        NoncommBiHomPoisson3ColorAlg.toBiHomAssoc_beta,
        NoncommBiHomPoisson3ColorAlg.toBiHomAssoc_mul,
        NoncommBiHomPoisson3ColorAlg.toBiHomLie3_bracket,
        rbMul_apply, rotaBaxterBracket_apply, map_add, LinearMap.add_apply]
      have hRB_zt : Rop (P.mul (Rop z) t) + Rop (P.mul z (Rop t)) = P.mul (Rop z) (Rop t) := by
        have hm : P.mul (Rop z) (Rop t) = Rop (P.mul (Rop z) t + P.mul z (Rop t)) :=
          hR.toAssocRotaBaxter.mul_map hz ht
        rw [← map_add, hm]
      have hmid1 : P.bracket (Rop (P.alpha (P.beta x))) (P.alpha (P.beta y))
            (Rop (P.mul (Rop z) t)) +
          P.bracket (Rop (P.alpha (P.beta x))) (P.alpha (P.beta y))
            (Rop (P.mul z (Rop t))) =
          P.bracket (Rop (P.alpha (P.beta x))) (P.alpha (P.beta y)) (P.mul (Rop z) (Rop t)) := by
        rw [← map_add, hRB_zt]
      have hmid2 : P.bracket (P.alpha (P.beta x)) (Rop (P.alpha (P.beta y)))
            (Rop (P.mul (Rop z) t)) +
          P.bracket (P.alpha (P.beta x)) (Rop (P.alpha (P.beta y)))
            (Rop (P.mul z (Rop t))) =
          P.bracket (P.alpha (P.beta x)) (Rop (P.alpha (P.beta y))) (P.mul (Rop z) (Rop t)) := by
        rw [← map_add, hRB_zt]
      have hLHS :
          P.bracket (Rop (P.alpha (P.beta x))) (Rop (P.alpha (P.beta y))) (P.mul (Rop z) t) +
            P.bracket (Rop (P.alpha (P.beta x))) (P.alpha (P.beta y)) (Rop (P.mul (Rop z) t)) +
            P.bracket (P.alpha (P.beta x)) (Rop (P.alpha (P.beta y))) (Rop (P.mul (Rop z) t)) +
            (P.bracket (Rop (P.alpha (P.beta x))) (Rop (P.alpha (P.beta y))) (P.mul z (Rop t)) +
              P.bracket (Rop (P.alpha (P.beta x))) (P.alpha (P.beta y)) (Rop (P.mul z (Rop t))) +
              P.bracket (P.alpha (P.beta x)) (Rop (P.alpha (P.beta y))) (Rop (P.mul z (Rop t)))) =
          P.bracket (P.alpha (P.beta (Rop x))) (P.alpha (P.beta (Rop y))) (P.mul (Rop z) t) +
            P.bracket (P.alpha (P.beta (Rop x))) (P.alpha (P.beta (Rop y))) (P.mul z (Rop t)) +
            P.bracket (P.alpha (P.beta (Rop x))) (P.alpha (P.beta y)) (P.mul (Rop z) (Rop t)) +
            P.bracket (P.alpha (P.beta x)) (P.alpha (P.beta (Rop y))) (P.mul (Rop z) (Rop t)) := by
        calc _ = P.bracket (Rop (P.alpha (P.beta x))) (Rop (P.alpha (P.beta y))) (P.mul (Rop z) t) +
                P.bracket (Rop (P.alpha (P.beta x))) (Rop (P.alpha (P.beta y))) (P.mul z (Rop t)) +
                (P.bracket (Rop (P.alpha (P.beta x))) (P.alpha (P.beta y)) (Rop (P.mul (Rop z) t)) +
                  P.bracket (Rop (P.alpha (P.beta x))) (P.alpha (P.beta y))
                    (Rop (P.mul z (Rop t)))) +
                (P.bracket (P.alpha (P.beta x)) (Rop (P.alpha (P.beta y))) (Rop (P.mul (Rop z) t)) +
                  P.bracket (P.alpha (P.beta x)) (Rop (P.alpha (P.beta y)))
                    (Rop (P.mul z (Rop t)))) := by abel
          _ = _ := by
            rw [hmid1, hmid2]
            simp only [← hαR, ← hβR]
      rw [hLHS,
        P.bihom_leibniz hRx hRy hRz ht, P.bihom_leibniz hRx hRy hz hRt,
        P.bihom_leibniz hRx hy hRz hRt, P.bihom_leibniz hx hRy hRz hRt]
      have hbr_xyz : Rop (P.bracket (Rop (P.beta x)) (Rop (P.beta y)) z +
            P.bracket (Rop (P.beta x)) (P.beta y) (Rop z) +
            P.bracket (P.beta x) (Rop (P.beta y)) (Rop z)) =
          P.bracket (Rop (P.beta x)) (Rop (P.beta y)) (Rop z) :=
        (hR.toLie3RotaBaxter.rotaBaxter (P.beta_even hx) (P.beta_even hy) hz).symm
      have hbr_xyt : Rop (P.bracket (Rop (P.alpha x)) (Rop (P.alpha y)) t +
            P.bracket (Rop (P.alpha x)) (P.alpha y) (Rop t) +
            P.bracket (P.alpha x) (Rop (P.alpha y)) (Rop t)) =
          P.bracket (Rop (P.alpha x)) (Rop (P.alpha y)) (Rop t) :=
        (hR.toLie3RotaBaxter.rotaBaxter (P.alpha_even hx) (P.alpha_even hy) ht).symm
      simp only [← hαR, ← hβR] at hbr_xyz hbr_xyt ⊢
      rw [map_add, map_add] at hbr_xyz hbr_xyt
      rw [← hbr_xyz, ← hbr_xyt]
      simp only [map_add, LinearMap.add_apply, smul_add]
      abel)

@[simp]
theorem NoncommBiHomPoisson3ColorAlg.ofRotaBaxter_mul (P : NoncommBiHomPoisson3ColorAlg 𝒢 ε)
    (Rop : g →ₗ[R] g) (hR : IsNoncommBiHomPoisson3RotaBaxter P Rop) :
    (P.ofRotaBaxter Rop hR).mul = rbMul P.toBiHomAssoc Rop := rfl

@[simp]
theorem NoncommBiHomPoisson3ColorAlg.ofRotaBaxter_bracket (P : NoncommBiHomPoisson3ColorAlg 𝒢 ε)
    (Rop : g →ₗ[R] g) (hR : IsNoncommBiHomPoisson3RotaBaxter P Rop) :
    (P.ofRotaBaxter Rop hR).bracket = rotaBaxterBracket P.toBiHomLie3 Rop := rfl

/-- If `P` is multiplicative, then `P.ofRotaBaxter Rop hR` is multiplicative. -/
theorem NoncommBiHomPoisson3ColorAlg.ofRotaBaxter_isMultiplicative
    (P : NoncommBiHomPoisson3ColorAlg 𝒢 ε) (Rop : g →ₗ[R] g) (hmult : P.IsMultiplicative)
    (hR : IsNoncommBiHomPoisson3RotaBaxter P Rop) :
    (P.ofRotaBaxter Rop hR).IsMultiplicative :=
  ⟨BiHomAssocColorAlg.ofRotaBaxter_isMultiplicative hmult.1 hR.toAssocRotaBaxter,
    P.toBiHomLie3.ofRotaBaxter_isMultiplicative Rop hmult.2 hR.toLie3RotaBaxter⟩

/-- If `P` is BiHom-commutative (`3`-BiHom-Poisson), then `P.ofRotaBaxter Rop hR` is also
BiHom-commutative (`3`-BiHom-Poisson). -/
theorem NoncommBiHomPoisson3ColorAlg.ofRotaBaxter_isBiHomCommutative
    (P : NoncommBiHomPoisson3ColorAlg 𝒢 ε) (Rop : g →ₗ[R] g) (hcomm : P.IsBiHomCommutative)
    (hR : IsNoncommBiHomPoisson3RotaBaxter P Rop) :
    (P.ofRotaBaxter Rop hR).IsBiHomCommutative :=
  BiHomAssocColorAlg.ofRotaBaxter_isBiHomCommutative hcomm hR.toAssocRotaBaxter

/-- `Rop` is a morphism of noncommutative `3`-BiHom-Poisson color algebras from
`P.ofRotaBaxter Rop hR` to `P`. -/
theorem NoncommBiHomPoisson3ColorAlg.ofRotaBaxter_hom (P : NoncommBiHomPoisson3ColorAlg 𝒢 ε)
    (Rop : g →ₗ[R] g) (hR : IsNoncommBiHomPoisson3RotaBaxter P Rop) :
    IsNoncommBiHomPoisson3ColorHom (P.ofRotaBaxter Rop hR) P Rop :=
  ⟨hR.toAssocRotaBaxter.isBiHomAssocColorHom,
    P.toBiHomLie3.ofRotaBaxter_hom Rop hR.toLie3RotaBaxter⟩

end KupershmidtAndRotaBaxter

end Papers.arxiv_2411_01413
