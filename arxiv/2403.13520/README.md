# The Defect, the Malgrange Functor, and Linear Control Systems (`arXiv:2403.13520v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Alex Martsinkovsky's paper *The defect, the Malgrange functor, and
linear control systems* (`arXiv:2403.13520v1`, `main.tex`) on
canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers, proved entirely under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record claims or statements in the compiled LaTeX source of Alex Martsinkovsky,
*The defect, the Malgrange functor, and linear control systems* (`main.tex`, `arXiv:2403.13520v1`) that do not hold as stated under the stated hypotheses.

### 1. Theorem 4.2(iv) (`main.tex:454`, ): generator vs. cogenerator in `L`

- **Source location**: `main.tex`, Section 4, Theorem , item `(iv)` (line 454).
- **Statement in source**: The theorem asserts that for functors $F, G : \mathbf{L} \longrightarrow \mathbf{K}$, the class $(F, G)$ of natural transformations forms a set provided:
  > `(iv) L has a generator and G has a left adjoint.`
- **Note**: By duality with item (iii) (`L` has a generator and `F` has a right adjoint) and Linton (1965, *J. Algebra* 2, Theorem (1.5)(iv)), the hypothesis needed on the source category $\mathbf{L}$ when $G$ has a left adjoint is that $\mathbf{L}$ has a **cogenerator** (coseparator), not a generator. Under the literal assumption that $\mathbf{L}$ has a generator (`IsSeparator`) and $G$ is a right adjoint (`G.IsRightAdjoint`), $(F, G)$ need not be small.
- **Counterexample in formalization**:
  - `CategoryTheory.not_small_natTrans_of_isSeparator_isRightAdjoint_target` in `PaperLib/CategoryTheory/Functor/KellySmallness.lean` (re-exported in the paper namespace as `Papers.arxiv_2403_13520.not_kelly_clause_iv_with_generator`) constructs a locally small category `SharpnessCat` (with an initial object `init`, a separator `pt`, and a large family `leaf (i : Type 1)` receiving one morphism from `init`, two morphisms indexed by `Bool` from `pt`, and no morphisms between distinct leaves), takes $G = \mathrm{id}_{\mathbf{L}}$ (which is a right adjoint), and defines $F$ sending `init, pt ↦ init` and `leaf i ↦ pt`. Every natural transformation $F \longrightarrow G$ can independently assign an arbitrary boolean value at each `leaf i`, giving an injection `(Type 1 → Bool) ↪ (F ⟶ G)`, so `(F ⟶ G)` is not small in `Type 0`.
- **Formalized statement**: Replacing "generator" in $\mathbf{L}$ by "cogenerator" (`IsCoseparator` / `HasCoseparator` in $\mathbf{L}$) makes clause (iv) true and is formalized in `CategoryTheory.small_natTrans_of_isCoseparator_of_rightAdjunction` and `CategoryTheory.small_natTrans_of_hasCoseparator_isRightAdjoint` in `PaperLib/CategoryTheory/Functor/KellySmallness.lean`.

## Source & Attribution

- **Title**: *The defect, the Malgrange functor, and linear control systems*
- **Author(s)**: Alex Martsinkovsky
- **Copyright**: Copyright © 2024 Alex Martsinkovsky (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.13520 (`arXiv:2403.13520v1`); arXiv math.RT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All formalized definitions, constructions, lemmas, propositions, theorems, and examples across
  Sections 2–5 of `arXiv:2403.13520v1` compile with zero `sorry` under **standard Lean axioms**
  (`propext`, `Classical.choice`, `Quot.sound`), with no megatheorems or unproved hypotheses.
- Open research questions A–D in Section 5 are unproved open questions in the
  source paper rather than claimed results; the cotorsion coradical `\mathfrak{q}(M) = (\overline{\Lambda, M})`
  from Question C is formalized alongside Example 4.15.
- One formalization note in Theorem 4.2(iv) (, `main.tex:454`) is documented in
  `## Formalization Notes` along with its verified counterexample
  (`not_kelly_clause_iv_with_generator`) and repaired cogenerator hypothesis.

## Module Map

| Module | Source Section | Key Formalized Contents |
| --- | --- | --- |
| `Papers.arxiv_2403_13520` (`Papers/arxiv_2403_13520.lean`) | Umbrella | Re-exports all 5 paper modules |
| `Papers.arxiv_2403_13520.LinearControlSystems` | Section 2 | `MatrixLinearSystem`, `solutionSubgroup`, `solutionFunctor`, `MalgrangeModule`, `malgrangeFunctor`, `malgrangeIso`, Remark 2.1 (`malgrangeIso_one_by_one`), `StateSpaceSystem`, `stateInputSolutionsEquiv`, `fullSystemSolutionsEquiv` |
| `Papers.arxiv_2403_13520.FinitelyPresentedFunctors` | Section 3 | `IsFinitelyGenerated{Cov,Contra}Functor` (Def 3.1), smallness `Prop 3.2`, `FPCovFunctor` (Def 3.3), componentwise mono/epi/iso, `HasKernels`/`HasCokernels` (Prop 3.4), `Abelian` (Prop 3.5), `EnoughProjectives` (Prop 3.6), left-exactness = representability (Rem 3.7), Auslander defects `fpCovDefect` / `fpContraDefect` & Lemmas 3.9, 3.11 |
| `Papers.arxiv_2403_13520.CovariantDefect` | Section 4 (L429–518) | `defect` (Def 4.1), Kelly smallness & `small_defect` (Thm 4.2 via `PaperLib.CategoryTheory.Functor.KellySmallness`, plus `not_kelly_clause_iv_with_generator`), left-exactness of `defectFunctor` (Lem 4.3), product/coproduct lemmas (Lem 4.4–4.5), right-adjointness `(F, (A, -)) ≃+ Hom_Λ(A, w(F))` (Prop 4.6), Fisher Palmquist–Newell dual (Rem 4.8), agreement with Auslander's defect (Prop 4.9) |
| `Papers.arxiv_2403_13520.BassTorsionAndAutonomy` | Section 4 (L519–555, L583–586) | `bassTorsion`, coincidence with classical torsion for finitely presented modules over domains, `shortExact_stableCovHom`, Theorem 4.10 (: `w(\underline{A, -}) ≃ₗ[Λ] 𝔱(A)` + naturality), Remark 4.11 (`w(\overline{A, -}) ≃ 0`), Theorem 4.16 (autonomy `≃ₗ[D]` defect of stabilized Malgrange functor) + nontriviality sanity checks |
| `Papers.arxiv_2403_13520.ContravariantDefect` | Section 4 (L556–582), Sec 5 (L606) | `contraDefect` (Def 4.12), exactness of `contraDefectFunctor`, Example 4.13 (`v(\underline{-, A}) ≃ 0`), Remark 4.14 (Yoneda form), `injectiveTrace`, `cotorsion`, Example 4.15 (`v(\overline{-, A}) ≃ₗ[Λ] 𝔮(A)`) + nontriviality check on `ℤ` |

## Upstream Reusable Library Contributions

- `PaperLib.CategoryTheory.Functor.KellySmallness` (`PaperLib/CategoryTheory/Functor/KellySmallness.lean`):
  Freyd/Kelly smallness theorems for categories of natural transformations `F ⟶ G` under
  generator/cogenerator and adjointness hypotheses (`small_natTrans_of_*`), smallness of
  natural transformations out of the forgetful functor on `AddCommGrpCat`, and the sharpness
  counterexample `not_small_natTrans_of_isSeparator_isRightAdjoint_target`.
