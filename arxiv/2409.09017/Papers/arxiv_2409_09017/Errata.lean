module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. García-Delgado, "Invariant Metrics on
   Nilpotent Lie algebras", arXiv:2409.09017, https://arxiv.org/abs/2409.09017. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.Rat
public import Mathlib.LinearAlgebra.Dual.Defs
public import Papers.arxiv_2409_09017.HeisenbergExample

/-!
# Source Discrepancy Witnesses (`arXiv:2409.09017v1`)

1. **Equation (14) (`\eqref{metrica X}`, Section 2, line 471)**:
   In Section 2 (`\label{proposicion X}`, equation `\eqref{metrica X}`) of R. García-Delgado,
   *Invariant Metrics on Nilpotent Lie algebras* (`arXiv:2409.09017v1`), the bilinear form on
   `𝔥 ⊕ 𝔞 ⊕ 𝔥*` is printed as `B(x + u + α, y + v + β) = α(x) + β(x) + B_𝔞(u, v)` rather than
   `B(x + u + α, y + v + β) = α(y) + β(x) + B_𝔞(u, v)` (which is used in `\eqref{B1}` and
   `\eqref{B2}` earlier in the same section).

2. **Section 2.5 Worked Example (`main.tex`, line 653)**:
   Pulling back the canonical bilinear form along the isomorphism `Ψ(x, u, α) = (x, u - ξ x, α)`
   on `heisExtLieAlg ξ` gives `B(x_j, x_k) = ξ² δ_{jk}` in addition to `B(x_j, u_k) = -ξ δ_{jk}`
   and `B(u_j, u_k) = B(x_j, α_k) = δ_{jk}`. Line 653 omits the `B(x_j, x_k) = ξ² δ_{jk}` term,
   which breaks Lie-invariance whenever `ξ ≠ 0`.

## Main declarations

* `Papers.arxiv_2409_09017.literalMetricaXPairing`: the literal pairing printed in
  `\eqref{metrica X}` on `ℚ × Unit × Module.Dual ℚ ℚ`.
* `Papers.arxiv_2409_09017.not_add_left_literalMetricaXPairing`: failure of left-additivity.
* `Papers.arxiv_2409_09017.not_symm_literalMetricaXPairing`: failure of symmetry.
* `Papers.arxiv_2409_09017.exists_left_radical_literalMetricaXPairing`: failure of
  left-separation.
* `Papers.arxiv_2409_09017.literalHeisExtMetric`: the bilinear form on `heisExtLieAlg ξ`
  omitting `B(x_j, x_k) = ξ² δ_{jk}`.
* `Papers.arxiv_2409_09017.not_lieInvariant_literalHeisExtMetric`: failure of Lie-invariance
  for `ξ = 1` over `ℚ`.

## Source correspondence

* Section 2, Proposition 2.1, equation `\eqref{metrica X}` (line 471):
  counterexample to the literal printed formula `α(x) + β(x) + B_𝔞(u, v)`.
* Section 2.5, line 653: counterexample to omitting `B(x_j, x_k) = ξ² δ_{jk}` in the invariant
  metric on `h(λ_ξ, μ_ξ, φ, ad_h^*)`.
-/

@[expose] public section

namespace Papers.arxiv_2409_09017

open Module (Dual)

/-- The literal pairing printed in `\eqref{metrica X}` on `ℚ × Unit × Dual ℚ ℚ`
(with `B_𝔞 = 0` on `𝔞 = Unit`), sending `(x, u, α)` and `(y, v, β)` to `α x + β x`. -/
def literalMetricaXPairing (p q : ℚ × Unit × Dual ℚ ℚ) : ℚ :=
  p.2.2 p.1 + q.2.2 p.1

@[simp]
theorem literalMetricaXPairing_apply (p q : ℚ × Unit × Dual ℚ ℚ) :
    literalMetricaXPairing p q = p.2.2 p.1 + q.2.2 p.1 := rfl

/-- The literal pairing `α(x) + β(x)` from `\eqref{metrica X}` is not additive in its first
argument when `𝔥 ≠ 0`. -/
theorem not_add_left_literalMetricaXPairing :
    ¬ ∀ p₁ p₂ q : ℚ × Unit × Dual ℚ ℚ,
      literalMetricaXPairing (p₁ + p₂) q =
        literalMetricaXPairing p₁ q + literalMetricaXPairing p₂ q := by
  intro hadd
  let p₁ : ℚ × Unit × Dual ℚ ℚ := (1, (), 0)
  let p₂ : ℚ × Unit × Dual ℚ ℚ := (0, (), LinearMap.id)
  have h := hadd p₁ p₂ 0
  simp [p₁, p₂] at h

/-- The literal pairing `α(x) + β(x)` from `\eqref{metrica X}` is not symmetric when `𝔥 ≠ 0`. -/
theorem not_symm_literalMetricaXPairing :
    ¬ ∀ p q : ℚ × Unit × Dual ℚ ℚ,
      literalMetricaXPairing p q = literalMetricaXPairing q p := by
  intro hsymm
  let p : ℚ × Unit × Dual ℚ ℚ := (1, (), 0)
  let q : ℚ × Unit × Dual ℚ ℚ := (0, (), LinearMap.id)
  have h := hsymm p q
  simp [p, q] at h

/-- The literal pairing `α(x) + β(x)` from `\eqref{metrica X}` has a non-zero left radical when
`𝔥 ≠ 0`: `(0, (), id)` pairs to `0` with every element. -/
theorem exists_left_radical_literalMetricaXPairing :
    ∃ q : ℚ × Unit × Dual ℚ ℚ, q ≠ 0 ∧ ∀ p : ℚ × Unit × Dual ℚ ℚ,
      literalMetricaXPairing q p = 0 := by
  refine ⟨(0, (), LinearMap.id), ?_, fun p ↦ by simp⟩
  intro hq
  have h1 : (LinearMap.id : Dual ℚ ℚ) 1 = (0 : Dual ℚ ℚ) 1 :=
    congrArg (fun z : ℚ × Unit × Dual ℚ ℚ ↦ z.2.2 1) hq
  simp at h1

/-- The bilinear form printed on line 653 of `main.tex` (`arXiv:2409.09017v1`) for
`heisExtLieAlg ξ`, omitting the `ξ² B_A(x, y)` term. -/
noncomputable def literalHeisExtMetric {𝔽 : Type*} [Field 𝔽] (ξ : 𝔽) :
    LinearMap.BilinForm 𝔽 (heisExtLieAlg ξ) :=
  LinearMap.mk₂ 𝔽
    (fun p q ↦
      p.toExt.i q.toExt.h + q.toExt.i p.toExt.h +
        dotBilinForm p.toExt.a q.toExt.a -
        ξ * (dotBilinForm (TauCeti.heisenbergEquivFun 𝔽 p.toExt.h) q.toExt.a +
          dotBilinForm (TauCeti.heisenbergEquivFun 𝔽 q.toExt.h) p.toExt.a))
    (fun _ _ _ ↦ by simp [map_add]; ring)
    (fun _ _ _ ↦ by
      simp only [AbelianExtLieAlgebra.smul_toExt, AbelianExt.smul_h, AbelianExt.smul_a,
        AbelianExt.smul_i, map_smul, dotBilinForm_apply, smul_eq_mul,
        LinearMap.smul_apply]
      ring)
    (fun _ _ _ ↦ by simp [map_add]; ring)
    (fun _ _ _ ↦ by
      simp only [AbelianExtLieAlgebra.smul_toExt, AbelianExt.smul_h, AbelianExt.smul_a,
        AbelianExt.smul_i, map_smul, dotBilinForm_apply, smul_eq_mul,
        LinearMap.smul_apply]
      ring)

/-- For `ξ = 1` over `ℚ`, the printed form `literalHeisExtMetric (1 : ℚ)` (which omits
`B(x_j, x_k) = ξ² δ_{jk}`) fails Lie-invariance on `(x_1, x_2, x_3)`. -/
theorem not_lieInvariant_literalHeisExtMetric :
    ¬ (literalHeisExtMetric (1 : ℚ)).lieInvariant (heisExtLieAlg (1 : ℚ)) := by
  intro hinv
  have h := hinv ⟨⟨TauCeti.heisenbergBasis ℚ 0, 0, 0⟩⟩
    ⟨⟨TauCeti.heisenbergBasis ℚ 1, 0, 0⟩⟩ ⟨⟨TauCeti.heisenbergBasis ℚ 2, 0, 0⟩⟩
  simp only [literalHeisExtMetric, LinearMap.mk₂_apply, AbelianExtLieAlgebra.bracket_toExt,
    extBracket_h, extBracket_a, extBracket_i, LinearMap.add_apply, LinearMap.sub_apply,
    Module.Dual.lie_apply, heisPhi_apply, tripleDet_apply, heisLam_apply_zero, heisLam_apply_one,
    heisLam_apply_two, heisMu_apply, dotBilinForm_apply, TauCeti.heisenbergBasis_zero,
    TauCeti.heisenbergBasis_one, TauCeti.heisenbergBasis_two, TauCeti.lie_heisenbergX_heisenbergY,
    TauCeti.heisenbergZ_lie, TauCeti.lie_heisenbergZ, TauCeti.heisenbergEquivFun_apply,
    TauCeti.coe_heisenbergX, TauCeti.coe_heisenbergY, TauCeti.coe_heisenbergZ,
    Matrix.single_apply, Fin.isValue, zero_ne_one, one_ne_zero] at h
  norm_num at h

end Papers.arxiv_2409_09017
