module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Othmen Ncib and Sergei Silvestrov, "Kupershmidt operators on 3-BiHom-Poisson color algebras and
3-BiHom-pre-Poisson color algebras structures", arXiv:2411.01413 (v1),
https://arxiv.org/abs/2411.01413v1. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2411_01413.BiHomLie3Defs

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counterexamples for Section 2 3-BiHom-Lie Color Algebra Statements

Formalization of explicit counterexamples demonstrating statement discrepancies in Section 2 of
Othmen Ncib and Sergei Silvestrov (`arXiv:2411.01413v1`):

1. `counterexample_homLie3_not_skew23`: a regular multiplicative $3$-Hom-Lie color algebra
   (`α = id`, `Unit`-grading over a characteristic-zero field `K`, trivial `ε`) satisfying
   `\eqref{epsilon-antisymm}` (`skew_12`) and `\eqref{epsilon-Hom-Nambu}` (`hom_jacobi`) while
   violating `[x, y, z] = -ε(y, z) [x, z, y]` (`\eqref{Bihom-epsilon-symm2}`).
2. `counterexample_example_literal_bracket_not_skew12`: defining only `[e₁, e₂, e₃] = 2 e₃` with
   remaining basis brackets zero fails `\eqref{Bihom-epsilon-symm1}` (extending by the `3 × 3`
   determinant in `BiHomLie3Defs.lean` restores skew-symmetry).
3. `counterexample_literal_rep_axiom3_ad_fails` and `counterexample_literal_rep_axiom4_ad_fails`:
   the literal commutation-factor degree orderings `ε(x + y, u + v)` and `ε(x, u + v)` in
   `\eqref{cond-rep-3-BiHom-Lie3}` and `\eqref{cond-rep-3-BiHom-Lie4}` fail on the adjoint
   representation `ad` of a regular `3`-BiHom-Lie color algebra (`α = β = id`) over a
   characteristic-zero field `K` when `ε` is non-symmetric (`skewExpIntProd 2` on `ℤ × ℤ`).

## Main declarations

- `Papers.arxiv_2411_01413.counterexample_homLie3_not_skew23`
- `Papers.arxiv_2411_01413.counterexample_example_literal_bracket_not_skew12`
- `Papers.arxiv_2411_01413.counterexample_literal_rep_axiom3_ad_fails`
- `Papers.arxiv_2411_01413.counterexample_literal_rep_axiom4_ad_fails`

## Source correspondence

- `main.tex` (`arXiv:2411.01413v1`, Section 2):
  - Definition `\label{Color-3-HomLieAlg}` (lines 361–373) and Remark (lines 400–407):
    `counterexample_homLie3_not_skew23`.
  - Example at lines 415–430:
    `counterexample_example_literal_bracket_not_skew12`.
  - `\label{cond-rep-3-BiHom-Lie3}`, `\label{cond-rep-3-BiHom-Lie4}` (lines 459–463) and
    Proposition at lines 605–644: `counterexample_literal_rep_axiom3_ad_fails`,
    `counterexample_literal_rep_axiom4_ad_fails`.

## Formalization notes

See `Papers/arxiv_2411_01413/README.md` (`## Formalization Notes`, Items 2–4).
-/

@[expose] public section

open ColorAlgebra

namespace Papers.arxiv_2411_01413

/-! ### 1. Counterexample showing `HomLie3ColorAlg` does not imply `skew_23` -/

section HomLie3Counterexample

private def homLie3CeGrading (K : Type*) [Field K] : Unit → Submodule K (Fin 3 → K) :=
  fun _ ↦ ⊤

@[instance_reducible]
private noncomputable def homLie3CeDecomp (K : Type*) [Field K] :
    DirectSum.Decomposition (homLie3CeGrading K) :=
  let dec : (Fin 3 → K) →ₗ[K] DirectSum Unit (fun a ↦ ↥(homLie3CeGrading K a)) :=
    DirectSum.lof K Unit (fun a ↦ ↥(homLie3CeGrading K a)) () ∘ₗ
      (LinearMap.id.codRestrict (homLie3CeGrading K ()) fun _ ↦ trivial)
  DirectSum.Decomposition.ofLinearMap (homLie3CeGrading K) dec
    (LinearMap.ext fun x ↦ by
      simp only [dec, LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.id_apply]
      rfl)
    (DirectSum.linearMap_ext K fun a ↦ LinearMap.ext fun x ↦ by
      cases a
      simp only [dec, LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.id_apply]
      rfl)

private def homLie3CeBracket (K : Type*) [Field K] :
    (Fin 3 → K) →ₗ[K] (Fin 3 → K) →ₗ[K] (Fin 3 → K) →ₗ[K] (Fin 3 → K) :=
  LinearMap.mk₂ K
    (fun x y ↦
      { toFun := fun z ↦ ![0, 0, (x 0 * y 1 - x 1 * y 0) * z 0]
        map_add' := fun u v ↦ by ext i; fin_cases i <;> simp; ring
        map_smul' := fun r u ↦ by ext i; fin_cases i <;> simp; ring })
    (fun x₁ x₂ y ↦ LinearMap.ext fun z ↦ by ext i; fin_cases i <;> simp; ring)
    (fun r x y ↦ LinearMap.ext fun z ↦ by ext i; fin_cases i <;> simp; ring)
    (fun x y₁ y₂ ↦ LinearMap.ext fun z ↦ by ext i; fin_cases i <;> simp; ring)
    (fun r x y ↦ LinearMap.ext fun z ↦ by ext i; fin_cases i <;> simp; ring)

private lemma homLie3CeBracket_apply {K : Type*} [Field K] (x y z : Fin 3 → K) :
    homLie3CeBracket K x y z = ![0, 0, (x 0 * y 1 - x 1 * y 0) * z 0] := rfl

private lemma homLie3CeBracket_comp {K : Type*} [Field K] (p q r u v : Fin 3 → K) :
    homLie3CeBracket K p q (homLie3CeBracket K r u v) = 0 := by
  ext i; fin_cases i <;> simp [homLie3CeBracket_apply]

private def homLie3CeAlg (K : Type*) [Field K] :
    HomLie3ColorAlg (homLie3CeGrading K) (CommutationFactor.trivial Unit K) where
  bracket := homLie3CeBracket K
  alpha := LinearMap.id
  bracket_even _ _ _ _ _ _ _ _ _ := trivial
  alpha_even := isEvenLinear_id (homLie3CeGrading K)
  skew_12 _ _ _ x y z _ _ _ := by
    ext i; fin_cases i <;> simp [homLie3CeBracket_apply]; ring
  hom_jacobi _ _ _ _ _ x y z u v _ _ _ _ _ := by
    simp only [LinearMap.id_apply, homLie3CeBracket_comp, smul_zero, sub_zero, add_zero]

/-- Explicit regular multiplicative $3$-Hom-Lie color algebra (`Unit`-graded over a
characteristic-zero field `K`, `α = id`, trivial `ε`) satisfying `skew_12` and `hom_jacobi`
(`\eqref{epsilon-antisymm}` and `\eqref{epsilon-Hom-Nambu}`) whose bracket fails
`[x, y, z] = -ε(y, z) [x, z, y]` at `(e₀, e₁, e₀)`. -/
theorem counterexample_homLie3_not_skew23 {K : Type*} [Field K] [CharZero K] :
    ∃ (𝒢 : Unit → Submodule K (Fin 3 → K)) (h𝒢 : DirectSum.Decomposition 𝒢)
      (ε : CommutationFactor Unit K) (H : HomLie3ColorAlg 𝒢 ε),
      let _ := h𝒢
      H.IsRegular ∧ H.IsLie3Color ∧
      ∃ (a b c : Unit) (x y z : Fin 3 → K), x ∈ 𝒢 a ∧ y ∈ 𝒢 b ∧ z ∈ 𝒢 c ∧
        H.bracket x y z ≠ -(ε b c • H.bracket x z y) := by
  refine ⟨homLie3CeGrading K, homLie3CeDecomp K, CommutationFactor.trivial Unit K,
    homLie3CeAlg K, ⟨fun _ _ _ _ _ _ _ _ _ ↦ rfl, Function.bijective_id⟩, rfl,
    (), (), (), Pi.single 0 1, Pi.single 1 1, Pi.single 0 1,
    trivial, trivial, trivial, fun h ↦ ?_⟩
  have h2 := congrFun h 2
  have h00 : (Pi.single 0 (1 : K) : Fin 3 → K) 0 = 1 := by
    rw [Pi.single_apply]; exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have h01 : (Pi.single 0 (1 : K) : Fin 3 → K) 1 = 0 := by
    rw [Pi.single_apply]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)
  have h10 : (Pi.single 1 (1 : K) : Fin 3 → K) 0 = 0 := by
    rw [Pi.single_apply]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)
  have h11 : (Pi.single 1 (1 : K) : Fin 3 → K) 1 = 1 := by
    rw [Pi.single_apply]; exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  change (homLie3CeBracket K (Pi.single 0 1) (Pi.single 1 1) (Pi.single 0 1)) 2 =
    -(CommutationFactor.trivial Unit K () () •
      homLie3CeBracket K (Pi.single 0 1) (Pi.single 0 1) (Pi.single 1 1)) 2 at h2
  rw [homLie3CeBracket_apply, homLie3CeBracket_apply, CommutationFactor.trivial_apply,
    one_smul, h00, h01, h10, h11] at h2
  simp only [mul_one, mul_zero, sub_zero, sub_self] at h2
  change (1 : K) = -(0 : K) at h2
  rw [neg_zero] at h2
  exact one_ne_zero h2

end HomLie3Counterexample

/-! ### 2. Counterexample to the un-skew-symmetrized 3-dimensional bracket -/

section LiteralExampleCounterexample

/-- Counterexample showing that the literal un-skew-symmetrized bracket
`(x, y, z) ↦ ![0, 0, 2 * x 0 * y 1 * z 2]` with `exampleAlpha` and `exampleBeta` fails
BiHom-skew-symmetry at `(e₂, e₂, e₃)`. -/
theorem counterexample_example_literal_bracket_not_skew12 :
    let B : (Fin 3 → ℚ) → (Fin 3 → ℚ) → (Fin 3 → ℚ) → (Fin 3 → ℚ) :=
      fun x y z ↦ ![0, 0, 2 * x 0 * y 1 * z 2]
    ∃ (x y z : Fin 3 → ℚ),
      x ∈ exampleGrading 0 ∧ y ∈ exampleGrading 0 ∧ z ∈ exampleGrading 1 ∧
        B (exampleBeta x) (exampleBeta y) (exampleAlpha z) ≠
          -(CommutationFactor.koszulZMod2 ℚ 0 0 •
            B (exampleBeta y) (exampleBeta x) (exampleAlpha z)) := by
  refine ⟨Pi.single 1 1, Pi.single 1 1, Pi.single 2 1,
    mem_exampleGrading_zero.mpr rfl, mem_exampleGrading_zero.mpr rfl,
    mem_exampleGrading_one.mpr ⟨rfl, rfl⟩, fun h ↦ ?_⟩
  have h2 := congrFun h 2
  norm_num [exampleAlpha_apply, exampleBeta_apply, Units.smul_def] at h2

end LiteralExampleCounterexample

/-! ### 3. Non-symmetric counterexamples to literal representation axioms 3 and 4 -/

section NonSymmetricCounterexamples

private def ceEps (K : Type*) [Field K] [CharZero K] : CommutationFactor (ℤ × ℤ) K :=
  CommutationFactor.skewExpIntProd (Units.mk0 (2 : K) two_ne_zero)

private def ceDeg : Fin 3 → ℤ × ℤ := ![(1, 0), (-1, 0), (0, 1)]

private def ceGrading (K : Type*) [Field K] (a : ℤ × ℤ) : Submodule K (Fin 3 → K) :=
  if a = (1, 0) then Submodule.span K {Pi.single 0 (1 : K)}
  else if a = (-1, 0) then Submodule.span K {Pi.single 1 (1 : K)}
  else if a = (0, 1) then Submodule.span K {Pi.single 2 (1 : K)} else ⊥

private lemma ceGrading_eq_fiber (K : Type*) [Field K] :
    ceGrading K =
      fun a ↦ Submodule.span K ((_root_.Pi.basisFun K (Fin 3)) '' {i | ceDeg i = a}) := by
  ext a
  have hs0 : {i : Fin 3 | ceDeg i = (1, 0)} = {0} := by
    ext i; fin_cases i <;> simp [ceDeg]
  have hs1 : {i : Fin 3 | ceDeg i = (-1, 0)} = {1} := by
    ext i; fin_cases i <;> simp [ceDeg]
  have hs2 : {i : Fin 3 | ceDeg i = (0, 1)} = {2} := by
    ext i; fin_cases i <;> simp [ceDeg]
  simp only [ceGrading]
  split_ifs with h0 h1 h2
  · rw [h0, hs0, Set.image_singleton, Pi.basisFun_apply]
  · rw [h1, hs1, Set.image_singleton, Pi.basisFun_apply]
  · rw [h2, hs2, Set.image_singleton, Pi.basisFun_apply]
  · have hmt : {i : Fin 3 | ceDeg i = a} = ∅ := by
      ext i; fin_cases i <;> simp [ceDeg] <;> tauto
    rw [hmt, Set.image_empty, Submodule.span_empty]

private def ceBracketFun {K : Type*} [Field K] (x y z : Fin 3 → K) : Fin 3 → K :=
  ![0, 0, x 0 * y 1 * z 2 - x 1 * y 0 * z 2 - 2 * x 0 * y 2 * z 1 +
      x 2 * y 0 * z 1 + (1 / 2 : K) * x 1 * y 2 * z 0 - x 2 * y 1 * z 0]

private def ceBracket (K : Type*) [Field K] :
    (Fin 3 → K) →ₗ[K] (Fin 3 → K) →ₗ[K] (Fin 3 → K) →ₗ[K] (Fin 3 → K) :=
  LinearMap.mk₂ K
    (fun x y ↦
      { toFun := ceBracketFun x y
        map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp [ceBracketFun]; ring
        map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp [ceBracketFun]; ring })
    (fun _ _ _ ↦ by ext z i; fin_cases i <;> simp [ceBracketFun]; ring)
    (fun _ _ _ ↦ by ext z i; fin_cases i <;> simp [ceBracketFun]; ring)
    (fun _ _ _ ↦ by ext z i; fin_cases i <;> simp [ceBracketFun]; ring)
    (fun _ _ _ ↦ by ext z i; fin_cases i <;> simp [ceBracketFun]; ring)

private lemma ceBracket_apply {K : Type*} [Field K] (x y z : Fin 3 → K) :
    ceBracket K x y z = ceBracketFun x y z := rfl

private lemma ceBasis_mem {K : Type*} [Field K] (i : Fin 3) :
    (Pi.single i (1 : K) : Fin 3 → K) ∈ ceGrading K (ceDeg i) := by
  fin_cases i <;> simp [ceDeg, ceGrading]

private lemma ceBracketFun_basis {K : Type*} [Field K] (a b c : Fin 3) :
    ceBracketFun (Pi.single a (1 : K)) (Pi.single b 1) (Pi.single c 1) =
      if a = 0 ∧ b = 1 ∧ c = 2 then ![0, 0, 1]
      else if a = 1 ∧ b = 0 ∧ c = 2 then ![0, 0, -1]
      else if a = 0 ∧ b = 2 ∧ c = 1 then ![0, 0, -2]
      else if a = 2 ∧ b = 0 ∧ c = 1 then ![0, 0, 1]
      else if a = 1 ∧ b = 2 ∧ c = 0 then ![0, 0, (1 / 2 : K)]
      else if a = 2 ∧ b = 1 ∧ c = 0 then ![0, 0, -1]
      else 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> (ext m; fin_cases m <;> simp [ceBracketFun])

private lemma ceBracketFun_diag {K : Type*} [Field K] (a : Fin 3) (v : Fin 3 → K) :
    ceBracketFun (Pi.single a (1 : K)) (Pi.single a 1) v = 0 := by
  fin_cases a <;> ext idx <;> fin_cases idx <;> simp [ceBracketFun]

private lemma ceBracketFun_zero_right {K : Type*} [Field K] (x y : Fin 3 → K) :
    ceBracketFun x y 0 = 0 := by
  ext idx; fin_cases idx <;> simp [ceBracketFun]

private lemma ceBracket_basis_coord {K : Type*} [Field K] [CharZero K]
    (i j k l m : Fin 3) (hij : i ≠ j) :
    (ceBracketFun (Pi.single i (1 : K)) (Pi.single j 1)
        (ceBracketFun (Pi.single k 1) (Pi.single l 1) (Pi.single m 1))) 2 =
      (ceBracketFun (ceBracketFun (Pi.single i 1) (Pi.single j 1) (Pi.single k 1))
          (Pi.single l 1) (Pi.single m 1)) 2 + (ceEps K (ceDeg i + ceDeg j) (ceDeg k) : K) *
        (ceBracketFun (Pi.single k 1) (ceBracketFun (Pi.single i 1) (Pi.single j 1)
          (Pi.single l 1)) (Pi.single m 1)) 2 +
        (ceEps K (ceDeg i + ceDeg j) (ceDeg k + ceDeg l) : K) * (ceBracketFun (Pi.single k 1)
          (Pi.single l 1) (ceBracketFun (Pi.single i 1) (Pi.single j 1) (Pi.single m 1))) 2 := by
  have htbl : ∀ a b c : Fin 3,
      ceBracketFun (Pi.single a (1 : K)) (Pi.single b 1) (Pi.single c 1) 2 =
      if a = 0 ∧ b = 1 ∧ c = 2 then 1 else if a = 1 ∧ b = 0 ∧ c = 2 then -1
      else if a = 0 ∧ b = 2 ∧ c = 1 then -2 else if a = 2 ∧ b = 0 ∧ c = 1 then 1
      else if a = 1 ∧ b = 2 ∧ c = 0 then (1 / 2 : K) else if a = 2 ∧ b = 1 ∧ c = 0 then -1
      else 0 := fun a b c ↦ by fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [ceBracketFun]
  have heps : ∀ a b : Fin 3, (ceEps K (ceDeg a) (ceDeg b) : K) =
      if a = 0 ∧ b = 2 then 2 else if a = 2 ∧ b = 0 then (1 / 2 : K)
      else if a = 1 ∧ b = 2 then (1 / 2 : K) else if a = 2 ∧ b = 1 then 2 else 1 :=
    fun a b ↦ by fin_cases a <;> fin_cases b <;> simp [ceEps, ceDeg]
  have h01 : ∀ x y z : Fin 3 → K,
      (ceBracketFun x y z) 0 = 0 ∧ (ceBracketFun x y z) 1 = 0 :=
    fun _ _ _ ↦ ⟨rfl, rfl⟩
  have hout : ∀ (a b : Fin 3) (v : Fin 3 → K), v 0 = 0 → v 1 = 0 →
      ceBracketFun (Pi.single a 1) (Pi.single b 1) v =
        v 2 • ceBracketFun (Pi.single a 1) (Pi.single b 1) (Pi.single 2 1) :=
    fun a b v h0 h1 ↦ by ext idx; fin_cases idx <;> simp [ceBracketFun, h0, h1]; ring
  have hin1 : ∀ (a b : Fin 3) (v : Fin 3 → K), v 0 = 0 → v 1 = 0 →
      ceBracketFun v (Pi.single a 1) (Pi.single b 1) =
        v 2 • ceBracketFun (Pi.single 2 1) (Pi.single a 1) (Pi.single b 1) :=
    fun a b v h0 h1 ↦ by ext idx; fin_cases idx <;> simp [ceBracketFun, h0, h1]; ring
  have hin2 : ∀ (a b : Fin 3) (v : Fin 3 → K), v 0 = 0 → v 1 = 0 →
      ceBracketFun (Pi.single a 1) v (Pi.single b 1) =
        v 2 • ceBracketFun (Pi.single a 1) (Pi.single 2 1) (Pi.single b 1) :=
    fun a b v h0 h1 ↦ by ext idx; fin_cases idx <;> simp [ceBracketFun, h0, h1]; ring
  rw [hout i j _ (h01 _ _ _).1 (h01 _ _ _).2, hin1 l m _ (h01 _ _ _).1 (h01 _ _ _).2,
    hin2 k m _ (h01 _ _ _).1 (h01 _ _ _).2, hout k l _ (h01 _ _ _).1 (h01 _ _ _).2]
  simp only [Pi.smul_apply, smul_eq_mul, (ceEps K).map_add_left, (ceEps K).map_add_right,
    Units.val_mul, heps, htbl]
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · fin_cases k <;> fin_cases l <;> fin_cases m <;> norm_num
  · fin_cases k <;> fin_cases l <;> fin_cases m <;> norm_num
  · fin_cases k <;> fin_cases l <;> fin_cases m <;> norm_num
  · exact absurd rfl hij
  · fin_cases k <;> fin_cases l <;> fin_cases m <;> norm_num
  · fin_cases k <;> fin_cases l <;> fin_cases m <;> norm_num
  · fin_cases k <;> fin_cases l <;> fin_cases m <;> norm_num
  · exact absurd rfl hij

private lemma ceBracket_basis_fundamental {K : Type*} [Field K] [CharZero K]
    (i j k l m : Fin 3) :
    ceBracket K (Pi.single i 1) (Pi.single j 1)
        (ceBracket K (Pi.single k 1) (Pi.single l 1) (Pi.single m 1)) =
      ceBracket K (ceBracket K (Pi.single i 1) (Pi.single j 1) (Pi.single k 1))
          (Pi.single l 1) (Pi.single m 1) +
        ceEps K (ceDeg i + ceDeg j) (ceDeg k) • ceBracket K (Pi.single k 1)
          (ceBracket K (Pi.single i 1) (Pi.single j 1) (Pi.single l 1)) (Pi.single m 1) +
        ceEps K (ceDeg i + ceDeg j) (ceDeg k + ceDeg l) • ceBracket K (Pi.single k 1)
          (Pi.single l 1) (ceBracket K (Pi.single i 1) (Pi.single j 1) (Pi.single m 1)) := by
  rcases eq_or_ne i j with rfl | hij
  · simp [ceBracket_apply, ceBracketFun_diag, ceBracketFun_zero_right]
  ext idx; fin_cases idx
  · simp [ceBracket_apply, ceBracketFun]
  · simp [ceBracket_apply, ceBracketFun]
  · simp only [ceBracket_apply, Pi.add_apply, Pi.smul_apply, Units.smul_def, smul_eq_mul]
    exact ceBracket_basis_coord i j k l m hij

private lemma ceGrading_hom {K : Type*} [Field K] {a : ℤ × ℤ} {x : Fin 3 → K}
    (hx : x ∈ ceGrading K a) :
    x = 0 ∨ ∃ (i : Fin 3) (c : K), a = ceDeg i ∧ x = c • Pi.single i 1 := by
  simp only [ceGrading] at hx; split_ifs at hx with h0 h1 h2
  · rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩; exact Or.inr ⟨0, c, h0, rfl⟩
  · rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩; exact Or.inr ⟨1, c, h1, rfl⟩
  · rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩; exact Or.inr ⟨2, c, h2, rfl⟩
  · exact Or.inl hx

private def ceLie3 (K : Type*) [Field K] [CharZero K] :
    Lie3ColorAlg (ceGrading K) (ceEps K) where
  bracket := ceBracket K
  bracket_even _ _ _ _ _ _ hx hy hz := by
    rcases ceGrading_hom hx with rfl | ⟨i, ci, rfl, rfl⟩; · simp
    rcases ceGrading_hom hy with rfl | ⟨j, cj, rfl, rfl⟩; · simp
    rcases ceGrading_hom hz with rfl | ⟨k, ck, rfl, rfl⟩; · simp
    simp only [map_smul, LinearMap.smul_apply]
    have hb : ceBracket K (Pi.single i 1) (Pi.single j 1) (Pi.single k 1) ∈
        ceGrading K (ceDeg i + ceDeg j + ceDeg k) := by
      have h2 : ∀ r : K, ![0, 0, r] ∈ ceGrading K (0, 1) := fun r ↦ by
        rw [show ![(0 : K), 0, r] = r • Pi.single 2 1 by ext m; fin_cases m <;> simp]
        exact Submodule.smul_mem _ r (ceBasis_mem 2)
      rw [ceBracket_apply, ceBracketFun_basis]
      split_ifs with h012 h102 h021 h201 h120 h210
      · rcases h012 with ⟨rfl, rfl, rfl⟩
        rw [show ceDeg 0 + ceDeg 1 + ceDeg 2 = (0, 1) by decide]; exact h2 _
      · rcases h102 with ⟨rfl, rfl, rfl⟩
        rw [show ceDeg 1 + ceDeg 0 + ceDeg 2 = (0, 1) by decide]; exact h2 _
      · rcases h021 with ⟨rfl, rfl, rfl⟩
        rw [show ceDeg 0 + ceDeg 2 + ceDeg 1 = (0, 1) by decide]; exact h2 _
      · rcases h201 with ⟨rfl, rfl, rfl⟩
        rw [show ceDeg 2 + ceDeg 0 + ceDeg 1 = (0, 1) by decide]; exact h2 _
      · rcases h120 with ⟨rfl, rfl, rfl⟩
        rw [show ceDeg 1 + ceDeg 2 + ceDeg 0 = (0, 1) by decide]; exact h2 _
      · rcases h210 with ⟨rfl, rfl, rfl⟩
        rw [show ceDeg 2 + ceDeg 1 + ceDeg 0 = (0, 1) by decide]; exact h2 _
      · exact Submodule.zero_mem _
    exact Submodule.smul_mem _ ck (Submodule.smul_mem _ cj (Submodule.smul_mem _ ci hb))
  skew_12 _ _ _ _ _ _ hx hy hz := by
    rcases ceGrading_hom hx with rfl | ⟨i, ci, rfl, rfl⟩; · simp
    rcases ceGrading_hom hy with rfl | ⟨j, cj, rfl, rfl⟩; · simp
    rcases ceGrading_hom hz with rfl | ⟨k, ck, rfl, rfl⟩; · simp
    have hb : ceBracket K (Pi.single i 1) (Pi.single j 1) (Pi.single k 1) =
        -(ceEps K (ceDeg i) (ceDeg j) • ceBracket K (Pi.single j 1) (Pi.single i 1)
          (Pi.single k 1)) := by
      fin_cases i <;> fin_cases j <;> fin_cases k <;>
        (ext m; fin_cases m <;>
          simp [ceBracket_apply, ceBracketFun_basis, ceEps, ceDeg, Units.smul_def])
    simp only [map_smul, LinearMap.smul_apply, hb, Units.smul_def]; module
  skew_23 _ _ _ _ _ _ hx hy hz := by
    rcases ceGrading_hom hx with rfl | ⟨i, ci, rfl, rfl⟩; · simp
    rcases ceGrading_hom hy with rfl | ⟨j, cj, rfl, rfl⟩; · simp
    rcases ceGrading_hom hz with rfl | ⟨k, ck, rfl, rfl⟩; · simp
    have hb : ceBracket K (Pi.single i 1) (Pi.single j 1) (Pi.single k 1) =
        -(ceEps K (ceDeg j) (ceDeg k) • ceBracket K (Pi.single i 1) (Pi.single k 1)
          (Pi.single j 1)) := by
      fin_cases i <;> fin_cases j <;> fin_cases k <;>
        (ext m; fin_cases m <;>
          simp [ceBracket_apply, ceBracketFun_basis, ceEps, ceDeg, Units.smul_def])
    simp only [map_smul, LinearMap.smul_apply, hb, Units.smul_def]; module
  fundamental _ _ _ _ _ _ _ _ _ _ hx hy hz ht hu := by
    rcases ceGrading_hom hx with rfl | ⟨i, ci, rfl, rfl⟩; · simp
    rcases ceGrading_hom hy with rfl | ⟨j, cj, rfl, rfl⟩; · simp
    rcases ceGrading_hom hz with rfl | ⟨k, ck, rfl, rfl⟩; · simp
    rcases ceGrading_hom ht with rfl | ⟨l, cl, rfl, rfl⟩; · simp
    rcases ceGrading_hom hu with rfl | ⟨m, cm, rfl, rfl⟩; · simp
    simp only [map_smul, LinearMap.smul_apply, ceBracket_basis_fundamental i j k l m,
      smul_add, Units.smul_def]; module

/-- Counterexample proving that the source paper's literal representation axiom
`\eqref{cond-rep-3-BiHom-Lie3}` fails for the adjoint representation `ad` of a regular
$3$-BiHom-Lie color algebra (`α = β = id`) over a non-symmetric commutation factor `ε`. -/
theorem counterexample_literal_rep_axiom3_ad_fails {K : Type*} [Field K] [CharZero K] :
    ∃ (ε : CommutationFactor (ℤ × ℤ) K) (𝒢 : (ℤ × ℤ) → Submodule K (Fin 3 → K))
      (h𝒢 : DirectSum.Decomposition 𝒢) (A : BiHomLie3ColorAlg 𝒢 ε),
      let _ := h𝒢
      ¬ ε.IsSymmetric ∧ A.IsRegular ∧
      ∃ (a b c d e : ℤ × ℤ) (u v x y t : Fin 3 → K),
        u ∈ 𝒢 a ∧ v ∈ 𝒢 b ∧ x ∈ 𝒢 c ∧ y ∈ 𝒢 d ∧ t ∈ 𝒢 e ∧
        A.bracket (A.alpha (A.beta u)) (A.alpha (A.beta v)) (A.bracket x y t) ≠
          ε (c + d) (a + b) •
              A.bracket (A.beta x) (A.beta y) (A.bracket (A.alpha u) (A.alpha v) t) +
            A.bracket (A.bracket (A.beta u) (A.beta v) x) (A.beta y) (A.beta t) +
            ε c (a + b) •
              A.bracket (A.beta x) (A.bracket (A.beta u) (A.beta v) y) (A.beta t) := by
  have hu : (Units.mk0 (2 : K) two_ne_zero) ^ 2 ≠ 1 := fun h ↦ by
    have hval := congrArg Units.val h; norm_num at hval
  let h𝒢 : DirectSum.Decomposition (ceGrading K) :=
    ((ceGrading_eq_fiber K) ▸
      (_root_.Pi.basisFun K (Fin 3)).isInternal_span_image_fiber ceDeg).chooseDecomposition
  refine ⟨ceEps K, ceGrading K, h𝒢, BiHomLie3ColorAlg.ofLie3Color (ceLie3 K),
    CommutationFactor.not_isSymmetric_skewExpIntProd hu,
    BiHomLie3ColorAlg.ofLie3Color_isRegular (ceLie3 K), ceDeg 0, ceDeg 2, ceDeg 0, ceDeg 1,
    ceDeg 1, Pi.single 0 1, Pi.single 2 1, Pi.single 0 1, Pi.single 1 1, Pi.single 1 1,
    ceBasis_mem 0, ceBasis_mem 2, ceBasis_mem 0, ceBasis_mem 1, ceBasis_mem 1, ?_⟩
  intro h; have h2 := congrFun h 2
  norm_num [BiHomLie3ColorAlg.ofLie3Color_bracket, BiHomLie3ColorAlg.ofLie3Color_alpha,
    BiHomLie3ColorAlg.ofLie3Color_beta, ceLie3, ceBracket_apply, ceBracketFun, ceEps, ceDeg,
    Units.smul_def] at h2

/-- Counterexample proving that the source paper's literal representation axiom
`\eqref{cond-rep-3-BiHom-Lie4}` fails for the adjoint representation `ad` of a regular
$3$-BiHom-Lie color algebra (`α = β = id`) over a non-symmetric commutation factor `ε`. -/
theorem counterexample_literal_rep_axiom4_ad_fails {K : Type*} [Field K] [CharZero K] :
    ∃ (ε : CommutationFactor (ℤ × ℤ) K) (𝒢 : (ℤ × ℤ) → Submodule K (Fin 3 → K))
      (h𝒢 : DirectSum.Decomposition 𝒢) (A : BiHomLie3ColorAlg 𝒢 ε),
      let _ := h𝒢
      ¬ ε.IsSymmetric ∧ A.IsRegular ∧
      ∃ (a b c d e : ℤ × ℤ) (u v x y t : Fin 3 → K),
        u ∈ 𝒢 a ∧ v ∈ 𝒢 b ∧ x ∈ 𝒢 c ∧ y ∈ 𝒢 d ∧ t ∈ 𝒢 e ∧
        A.bracket (A.bracket (A.beta u) (A.beta v) x) (A.beta y) (A.beta t) ≠
          ε a (b + c) •
              A.bracket (A.alpha (A.beta v)) (A.beta x) (A.bracket (A.alpha u) y t) +
            ε c (a + b) •
              A.bracket (A.beta x) (A.alpha (A.beta u)) (A.bracket (A.alpha v) y t) +
            A.bracket (A.alpha (A.beta u)) (A.alpha (A.beta v)) (A.bracket x y t) := by
  have hu : (Units.mk0 (2 : K) two_ne_zero) ^ 2 ≠ 1 := fun h ↦ by
    have hval := congrArg Units.val h; norm_num at hval
  let h𝒢 : DirectSum.Decomposition (ceGrading K) :=
    ((ceGrading_eq_fiber K) ▸
      (_root_.Pi.basisFun K (Fin 3)).isInternal_span_image_fiber ceDeg).chooseDecomposition
  refine ⟨ceEps K, ceGrading K, h𝒢, BiHomLie3ColorAlg.ofLie3Color (ceLie3 K),
    CommutationFactor.not_isSymmetric_skewExpIntProd hu,
    BiHomLie3ColorAlg.ofLie3Color_isRegular (ceLie3 K), ceDeg 0, ceDeg 2, ceDeg 1, ceDeg 0,
    ceDeg 1, Pi.single 0 1, Pi.single 2 1, Pi.single 1 1, Pi.single 0 1, Pi.single 1 1,
    ceBasis_mem 0, ceBasis_mem 2, ceBasis_mem 1, ceBasis_mem 0, ceBasis_mem 1, ?_⟩
  intro h; have h2 := congrFun h 2
  norm_num [BiHomLie3ColorAlg.ofLie3Color_bracket, BiHomLie3ColorAlg.ofLie3Color_alpha,
    BiHomLie3ColorAlg.ofLie3Color_beta, ceLie3, ceBracket_apply, ceBracketFun, ceEps, ceDeg,
    Units.smul_def] at h2

end NonSymmetricCounterexamples

end Papers.arxiv_2411_01413
