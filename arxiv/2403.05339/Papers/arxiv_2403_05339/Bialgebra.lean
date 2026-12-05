module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Chuangchuang Kang, Guilai Liu, Zhuo Wang, and Shizhuo Yu, "Manin triples and bialgebras of
   Left-Alia algebras associated to invariant theory", arXiv:2403.05339 (v1),
   https://arxiv.org/abs/2403.05339. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Algebra.NonAssociative.LeftAlia.Bialgebra
public import PaperLib.Algebra.NonAssociative.LeftAlia.Coalgebra
public import Papers.arxiv_2403_05339.LeftAliaTheory

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Manin Triples and Bialgebras of Left-Alia Algebras (`arXiv:2403.05339v1`)

This module formalizes Section 4 ("Manin Triples of Left-Alia Algebras and Left-Alia Bialgebras")
and Theorem B of Chuangchuang Kang, Guilai Liu, Zhuo Wang, and Shizhuo Yu, *Manin triples and
bialgebras of Left-Alia algebras associated to invariant theory* (`arXiv:2403.05339v1`,
`main.tex`).

## Main declarations

- **Section 4.1 (Manin triples of left-Alia algebras)**:
  `Papers.arxiv_2403_05339.isManinTriple_doubleCommFrobenius`,
  `Papers.arxiv_2403_05339.maninTriple_iff_coadjointMatchedPair`,
  `Papers.arxiv_2403_05339.maninTriple_bracket_eq_coadjoint`.
- **Section 4.2 (Left-Alia coalgebras, bialgebras, Theorem B, and Example 4.9)**:
  `Papers.arxiv_2403_05339.isLeftAliaCoalgebra_iff_dual`,
  `Papers.arxiv_2403_05339.coadjointMatchedPair_iff_isLeftAliaBialgebra`,
  `Papers.arxiv_2403_05339.maninTriple_matchedPair_bialgebra_tfae`,
  `Papers.arxiv_2403_05339.theoremB_maninTriple_iff_bialgebra`,
  `Papers.arxiv_2403_05339.example49Comul`,
  `Papers.arxiv_2403_05339.example49_bialgebra_maninTriple_matchedPair`,
  `Papers.arxiv_2403_05339.theoremB_semidirect_formula_discrepancy_counterexample`.

## Source correspondence

- Section 4.1, Definition 4.1 (ll. 1052–1057): `LeftAlia.IsManinTriple`.
- Section 4.1, Corollary 4.2 (ll. 1063–1077): `isManinTriple_doubleCommFrobenius`.
- Section 4.1, Theorem 4.3 (ll. 1079–1128): `maninTriple_iff_coadjointMatchedPair`,
  `maninTriple_bracket_eq_coadjoint`.
- Section 4.2, Definition 4.4 & Proposition 4.5 (ll. 1137–1169):
  `LeftAlia.IsLeftAliaCoalgebra`, `isLeftAliaCoalgebra_iff_dual`.
- Section 4.2, Definition 4.6 & Theorem 4.7 (ll. 1171–1212):
  `LeftAlia.IsLeftAliaBialgebra`, `coadjointMatchedPair_iff_isLeftAliaBialgebra`.
- Section 4.2, Corollary 4.8 & Section 1.3 Theorem B (ll. 316–330, 1216–1225):
  `maninTriple_matchedPair_bialgebra_tfae`, `theoremB_maninTriple_iff_bialgebra`,
  `theoremB_semidirect_formula_discrepancy_counterexample`.
- Section 4.2, Example 4.9 (ll. 1227–1245): `example49Comul`,
  `example49_bialgebra_maninTriple_matchedPair`.

See `README.md` (`## Formalization Notes`) for statement notes and counterexample witnesses.
-/

@[expose] public section

open scoped TensorProduct

namespace Papers.arxiv_2403_05339

open PaperLib.LeftAlia

/-! ### Section 4.1: Manin Triples of Left-Alia Algebras -/

section Section41

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- Section 4.1 Corollary 4.2 (ll. 1063–1077): a double construction of commutative Frobenius
algebras `((A ⊕ A*, ·_d, B_d), A, A*)` together with linear maps `P : A → A` and `Q* : A* → A*`
(on a reflexive module `A`, in particular any finite-dimensional vector space) induces a Manin
triple of left-Alia algebras with brackets
`[x, y]_A = x ·_A P(y) - Q(x ·_A y)`, `[a*, b*]_{A*} = a* ·_{A*} Q*(b*) - P*(a* ·_{A*} b*)`, and
`[u, v]_d = u ·_d (P + Q*)(v) - (Q + P*)(u ·_d v)`. -/
theorem isManinTriple_doubleCommFrobenius [Module.IsReflexive R A]
    (mulA : A →ₗ[R] A →ₗ[R] A)
    (mulDual : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A)
    (mulD : (A × Module.Dual R A) →ₗ[R] (A × Module.Dual R A) →ₗ[R] (A × Module.Dual R A))
    (hComm : ∀ u v, mulD u v = mulD v u) (hAssoc : ∀ u v w, mulD (mulD u v) w = mulD u (mulD v w))
    (hSubA : ∀ x y : A, mulD (x, 0) (y, 0) = (mulA x y, 0))
    (hSubDual : ∀ a b : Module.Dual R A, mulD (0, a) (0, b) = (0, mulDual a b))
    (hFrob : ∀ u v w, doublePairing R A (mulD u v) w = doublePairing R A u (mulD v w))
    (P : A →ₗ[R] A) (QDual : Module.Dual R A →ₗ[R] Module.Dual R A) :
    let Q : A →ₗ[R] A := (Module.evalEquiv R A).symm.toLinearMap ∘ₗ
      QDual.dualMap ∘ₗ (Module.evalEquiv R A).toLinearMap
    IsManinTriple (assocSpecialBracket mulA P (-Q))
      (assocSpecialBracket mulDual QDual (-P.dualMap))
      (assocSpecialBracket mulD (P.prodMap QDual) (-(Q.prodMap P.dualMap))) :=
  isManinTriple_doubleCommFrobenius_of_isReflexive mulA mulDual mulD hComm hAssoc hSubA hSubDual
    hFrob P QDual

/-- Section 4.1 Theorem 4.3 (uniqueness of the double bracket,
Eq. (35)): any Manin triple bracket `μd` on `A × A*` extending `μA` and
`μDual` coincides with `coadjointDoubleBracket μA μDual`. -/
theorem maninTriple_bracket_eq_coadjoint [Module.IsReflexive R A]
    {μA : A →ₗ[R] A →ₗ[R] A}
    {μDual : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A}
    {μd : (A × Module.Dual R A) →ₗ[R] (A × Module.Dual R A) →ₗ[R] (A × Module.Dual R A)}
    (hM : IsManinTriple μA μDual μd) :
    μd = coadjointDoubleBracket μA μDual :=
  eq_coadjointDoubleBracket_of_isManinTriple hM

/-- Section 4.1 Theorem 4.3 (ll. 1079–1128): for left-Alia algebras `(A, μA)` and
`(A*, μDual)` on a reflexive `R`-module `A`, there is a Manin triple of left-Alia algebras
`((A × A*, μd, B_d), A, A*)` if and only if the coadjoint data form a matched pair of left-Alia
algebras. -/
theorem maninTriple_iff_coadjointMatchedPair [Module.IsReflexive R A]
    {μA : A →ₗ[R] A →ₗ[R] A}
    {μDual : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A}
    (hA : IsLeftAlia μA) (hDual : IsLeftAlia μDual) :
    (∃ μd, IsManinTriple μA μDual μd) ↔
      IsMatchedPair μA μDual (negDualMap (leftMul μA))
        (negDualMap (leftMul μA) - negDualMap (rightMul μA))
        (evalDualAction (leftMul μDual))
        (evalDualAction (leftMul μDual) - evalDualAction (rightMul μDual)) :=
  exists_isManinTriple_iff_isMatchedPair hA hDual

end Section41

/-! ### Section 4.2: Left-Alia Coalgebras, Bialgebras, Theorem B, and Example 4.9 -/

section Section42

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- Section 4.2 Proposition 4.5 (ll. 1144–1169): on a finitely generated free
`R`-module `A`, `(A, δ)` is a left-Alia coalgebra if and only if its linear dual
`(A*, dualBracket δ)` is a left-Alia algebra. -/
theorem isLeftAliaCoalgebra_iff_dual [Module.Free R A] [Module.Finite R A]
    (δ : A →ₗ[R] A ⊗[R] A) :
    IsLeftAliaCoalgebra δ ↔ IsLeftAlia (dualBracket δ) :=
  isLeftAliaCoalgebra_iff_isLeftAlia_dualBracket δ

/-- Section 4.2 Theorem 4.7 (ll. 1183–1212): for left-Alia algebras `(A, μA)` and
`(A*, μDual)` on a finitely generated free `R`-module `A` with `δ` the linear dual of `μDual`
(`dualBracket δ = μDual`), the coadjoint data form a matched pair of left-Alia algebras if and
only if `(A, μA, δ)` is a left-Alia bialgebra. -/
theorem coadjointMatchedPair_iff_isLeftAliaBialgebra [Module.Free R A] [Module.Finite R A]
    {μA : A →ₗ[R] A →ₗ[R] A}
    {μDual : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A}
    {δ : A →ₗ[R] A ⊗[R] A} (hA : IsLeftAlia μA) (hDual : IsLeftAlia μDual)
    (hδ : dualBracket δ = μDual) :
    IsMatchedPair μA μDual (negDualMap (leftMul μA))
        (negDualMap (leftMul μA) - negDualMap (rightMul μA))
        (evalDualAction (leftMul μDual))
        (evalDualAction (leftMul μDual) - evalDualAction (rightMul μDual)) ↔
      IsLeftAliaBialgebra μA δ :=
  isMatchedPair_coadjoint_iff_isLeftAliaBialgebra_of_dualBracket hA hDual hδ

/-- Section 4.2 Corollary 4.8 (ll. 1216–1225): four-way equivalence among existence of
a Manin triple, the explicit coadjoint double bracket forming a Manin triple, the coadjoint matched
pair, and `(A, μA, δ)` being a left-Alia bialgebra. -/
theorem maninTriple_matchedPair_bialgebra_tfae [Module.Free R A] [Module.Finite R A]
    {μA : A →ₗ[R] A →ₗ[R] A}
    {μDual : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A}
    {δ : A →ₗ[R] A ⊗[R] A} (hA : IsLeftAlia μA) (hDual : IsLeftAlia μDual)
    (hδ : dualBracket δ = μDual) :
    [∃ μd, IsManinTriple μA μDual μd,
      IsManinTriple μA μDual (coadjointDoubleBracket μA μDual),
      IsMatchedPair μA μDual (negDualMap (leftMul μA))
        (negDualMap (leftMul μA) - negDualMap (rightMul μA))
        (evalDualAction (leftMul μDual))
        (evalDualAction (leftMul μDual) - evalDualAction (rightMul μDual)),
      IsLeftAliaBialgebra μA δ].TFAE :=
  PaperLib.LeftAlia.maninTriple_matchedPair_bialgebra_tfae_of_dualBracket hA hDual hδ

/-- Section 1.3 Theorem B (repaired, ll. 316–330): for left-Alia algebras `(A, μA)` and
`(A*, μDual)` on a finitely generated free `R`-module `A` with `δ` the linear dual of `μDual`,
there is a Manin triple `((A × A*, μd, B_d), A, A*)` (necessarily with
`μd = coadjointDoubleBracket μA μDual`) if and only if `(A, μA, δ)` is a left-Alia bialgebra. -/
theorem theoremB_maninTriple_iff_bialgebra [Module.Free R A] [Module.Finite R A]
    {μA : A →ₗ[R] A →ₗ[R] A}
    {μDual : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A}
    {δ : A →ₗ[R] A ⊗[R] A} (hA : IsLeftAlia μA) (hDual : IsLeftAlia μDual)
    (hδ : dualBracket δ = μDual) :
    IsManinTriple μA μDual (coadjointDoubleBracket μA μDual) ↔ IsLeftAliaBialgebra μA δ :=
  (maninTriple_matchedPair_bialgebra_tfae hA hDual hδ).out 2 4

end Section42

/-! ### Example 4.9 and Theorem B Semi-Direct Formula Discrepancy Witness -/

section Example49

/-- Example 4.9 (ll. 1227–1245): the nonzero comultiplication `δ` on `Fin 3 → K` (in particular
for `K = ℂ`) sending `e₁ ↦ e₁ ⊗ₜ e₁` and `e₂, e₃ ↦ 0`. -/
def example49Comul (K : Type*) [CommRing K] :
    (Fin 3 → K) →ₗ[K] (Fin 3 → K) ⊗[K] (Fin 3 → K) :=
  (LinearMap.proj (0 : Fin 3)).smulRight
    (Pi.single (0 : Fin 3) (1 : K) ⊗ₜ[K] Pi.single (0 : Fin 3) (1 : K))

/-- Definitional unfolding of `example49Comul`. -/
theorem example49Comul_def (K : Type*) [CommRing K] :
    example49Comul K =
      (LinearMap.proj (0 : Fin 3)).smulRight
        (Pi.single (0 : Fin 3) (1 : K) ⊗ₜ[K] Pi.single (0 : Fin 3) (1 : K)) := rfl

@[simp, grind =] theorem example49Comul_apply (K : Type*) [CommRing K] (x : Fin 3 → K) :
    example49Comul K x =
      x 0 • (Pi.single (0 : Fin 3) (1 : K) ⊗ₜ[K] Pi.single (0 : Fin 3) (1 : K)) := rfl

/-- Example 4.9 dual bracket evaluation: `[e₁*, e₁*]_{A*} = e₁*`, and all other dual basis
products vanish. -/
theorem dualBracket_example49Comul_proj (K : Type*) [CommRing K] (i j : Fin 3) :
    dualBracket (example49Comul K) (LinearMap.proj i) (LinearMap.proj j) =
      if i = 0 ∧ j = 0 then LinearMap.proj (0 : Fin 3) else 0 := by
  ext x
  fin_cases i <;> fin_cases j <;> simp [dualBracket_apply, example49Comul_apply]

/-- Example 4.9 (ll. 1227–1245): on `Fin 3 → K` (with `Nontrivial K`, in particular `K = ℂ`),
`example49Comul K` is nonzero, `(example38Bracket K, example49Comul K)` is a left-Alia bialgebra,
its coadjoint double bracket forms a Manin triple, and its coadjoint actions form a matched pair. -/
theorem example49_bialgebra_maninTriple_matchedPair (K : Type*) [CommRing K] [Nontrivial K] :
    example49Comul K ≠ 0 ∧
      IsLeftAliaBialgebra (example38Bracket K) (example49Comul K) ∧
      IsManinTriple (example38Bracket K) (dualBracket (example49Comul K))
        (coadjointDoubleBracket (example38Bracket K) (dualBracket (example49Comul K))) ∧
      IsMatchedPair (example38Bracket K) (dualBracket (example49Comul K))
        (negDualMap (leftMul (example38Bracket K)))
        (negDualMap (leftMul (example38Bracket K)) - negDualMap (rightMul (example38Bracket K)))
        (evalDualAction (leftMul (dualBracket (example49Comul K))))
        (evalDualAction (leftMul (dualBracket (example49Comul K))) -
          evalDualAction (rightMul (dualBracket (example49Comul K)))) := by
  have hne : example49Comul K ≠ 0 := by
    intro h
    have hp := congr_arg
      (pairTensor2 (LinearMap.proj (0 : Fin 3)) (LinearMap.proj (0 : Fin 3)))
      (LinearMap.congr_fun h (Pi.single 0 1))
    simp at hp
  have hco : IsLeftAliaCoalgebra (example49Comul K) := by
    have hr :
        ((tensorSwap K (Fin 3 → K)).rTensor (Fin 3 → K) - LinearMap.id) ∘ₗ
            (example49Comul K).rTensor (Fin 3 → K) ∘ₗ example49Comul K = 0 := by
      refine LinearMap.ext fun x ↦ ?_
      simp [LinearMap.rTensor_tmul]
    rw [isLeftAliaCoalgebra_iff, coalgebraOperator_def, hr, LinearMap.comp_zero]
  have hcompat : IsBialgebraCompat (example38Bracket K) (example49Comul K) := by
    intro x y
    let e0 : Fin 3 → K := Pi.single (0 : Fin 3) (1 : K)
    have hinner :
        example49Comul K (example38Bracket K x y - example38Bracket K y x) +
            (rightMul (example38Bracket K) x).rTensor (Fin 3 → K) (example49Comul K y) -
            (rightMul (example38Bracket K) y).rTensor (Fin 3 → K) (example49Comul K x) = 0 := by
      have hcoeff :
          (example38Bracket K x y 0 - example38Bracket K y x 0) • e0 +
              (y 0 • example38Bracket K e0 x - x 0 • example38Bracket K e0 y) = 0 := by
        ext k
        fin_cases k <;>
          simp [e0, example38Bracket_apply_zero, example38Bracket_apply_one,
            example38Bracket_apply_two] <;>
          ring
      calc
        example49Comul K (example38Bracket K x y - example38Bracket K y x) +
              (rightMul (example38Bracket K) x).rTensor (Fin 3 → K) (example49Comul K y) -
              (rightMul (example38Bracket K) y).rTensor (Fin 3 → K) (example49Comul K x)
            = ((example38Bracket K x y 0 - example38Bracket K y x 0) • e0 +
                (y 0 • example38Bracket K e0 x - x 0 • example38Bracket K e0 y)) ⊗ₜ[K]
                e0 := by
              simp [e0, LinearMap.rTensor_tmul, TensorProduct.smul_tmul,
                TensorProduct.add_tmul, TensorProduct.sub_tmul]
              abel
        _ = 0 := by rw [hcoeff, TensorProduct.zero_tmul]
    rw [bialgebraCompatExpr_def, hinner, map_zero]
  have hbialg : IsLeftAliaBialgebra (example38Bracket K) (example49Comul K) :=
    ⟨isLeftAlia_example38Bracket K, hco, hcompat⟩
  have htfae := maninTriple_matchedPair_bialgebra_tfae (isLeftAlia_example38Bracket K)
    hco.isLeftAlia_dualBracket rfl
  exact ⟨hne, hbialg, (htfae.out 2 4).mpr hbialg, (htfae.out 3 4).mpr hbialg⟩

/-- Counterexample showing that the semi-direct product formula `[(x, u), (y, v)]_d =
([x, y], l(x)v + r(y)u)` printed in Theorem B(1) (l. 322 of `arXiv:2403.05339v1`) cannot form a
Manin triple for a left-Alia bialgebra with nonzero dual bracket: in Example 4.9 over `ℂ`,
`(example38Bracket ℂ, example49Comul ℂ)` is a left-Alia bialgebra, yet no choice of `l, r` makes
`semidirectBracket (example38Bracket ℂ) l r` a Manin triple containing
`dualBracket (example49Comul ℂ)` on `A*`. -/
theorem theoremB_semidirect_formula_discrepancy_counterexample :
    IsLeftAliaBialgebra (example38Bracket ℂ) (example49Comul ℂ) ∧
      ∀ l r : (Fin 3 → ℂ) →ₗ[ℂ] Module.End ℂ (Module.Dual ℂ (Fin 3 → ℂ)),
        ¬ IsManinTriple (example38Bracket ℂ) (dualBracket (example49Comul ℂ))
            (semidirectBracket (example38Bracket ℂ) l r) := by
  refine ⟨(example49_bialgebra_maninTriple_matchedPair ℂ).2.1, fun l r hM ↦ ?_⟩
  have hsub := hM.2.2.2.2.1 (LinearMap.proj (0 : Fin 3)) (LinearMap.proj (0 : Fin 3))
  have hsnd := congrArg Prod.snd hsub
  simp only [semidirectBracket_apply, map_zero, LinearMap.zero_apply, add_zero] at hsnd
  have heval := LinearMap.congr_fun hsnd (Pi.single (0 : Fin 3) (1 : ℂ))
  simp [dualBracket_apply, example49Comul_apply] at heval

end Example49

end Papers.arxiv_2403_05339
