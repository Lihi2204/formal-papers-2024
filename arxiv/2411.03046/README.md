# Universal Enveloping Algebras of Weighted Differential Poisson Algebras (`arXiv:2411.03046v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Universal enveloping algebras of weighted differential Poisson algebras* by Ying Chen, Chuangchuang Kang, and Jiafeng Lü (`arXiv:2411.03046v1`).

All formalizations are complete with zero `sorry`s and proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Five verified mathematical statement discrepancies identified during formalization are accompanied by compiling counterexamples and amended formulations in `## Formalization Notes`.

## Formalization Notes

The notes below record mathematical statement discrepancies observed in the compiled TeX source `main.tex` (`arXiv:2411.03046v1`), together with compiling counterexamples on genuine carriers and the proved formulations in the Lean 4 formalization (all proved under standard Lean axioms).

---

### 1. Commutativity Hypothesis Omitted in Definition 2.1 vs. Proposition 2.7 and Lemma 3.6

- **Source location**: Section 2.1, Definition 2.1, Example 2.2, Proposition 2.7 (`main.tex:584-618`, `main.tex:718-801`), and Section 3, Lemma 3.6 (`main.tex:1506-1562`).
- **Note**: Definition 2.1 introduces a `λ`-DP (or `λ`-mDP) algebra on a `λ`-differential algebra `(A, ·, d)` without explicitly requiring `·` to be commutative (or associative). Example 2.2 (`main.tex:593-618`) defines `{x, y} := x · y - y · x`, which vanishes on every commutative algebra and is genuinely non-trivial only on non-commutative associative algebras. By contrast, the proof of Proposition 2.7 (`main.tex:755` and `794-797`) relies essentially on commutativity (`a a' = a' a` and `b b' = b' b`) of both tensor factors (and similarly Lemma 3.6 at `main.tex:1557` uses `f(a₁) f(a₂) = f(a₂) f(a₁)` and `j(b₁) j(b₂) = j(b₂) j(b₁)` for `R`-algebra maps into non-commutative target algebras); without commutativity, the bilinear tensor bracket `(a₁ ⊗ b₁, a₂ ⊗ b₂) ↦ (a₁ · a₂) ⊗ {b₁, b₂}_B + {a₁, a₂}_A ⊗ (b₁ * b₂)` fails skew-symmetry and alternating vanishing.
- **Lean counterexample**: In [`Examples.lean`](Papers/arxiv_2411_03046/Examples.lean), `isNonCommLambdaDP_matrix_commutator_zero`, `exists_rawTensorBracket_matrix_commutator_self_ne_zero`, `exists_rawTensorBracket_matrix_commutator_not_skew`, and `matrix_commutator_rawTensorBracket_counterexample` prove over any field `K` of characteristic `0` that `M = Matrix (Fin 2) (Fin 2) K` with `B = commutatorBracket K M` and `d = 0` satisfies `IsNonCommLambdaDP (0 : K)`, yet `rawTensorBracket K M M B B` on `M ⊗[K] M` fails both `T z z = 0` (witnessed by `z = E₀₀ ⊗ E₀₁ + E₀₁ ⊗ E₁₀`) and skew-symmetry `T x y = -T y x`.
- **Formalized formulation**: [`Defs.lean`](Papers/arxiv_2411_03046/Defs.lean) defines `IsLambdaDP` and `IsModLambdaDP` over commutative `R`-algebras `[CommRing A]`, under which `IsLambdaDP.tensor` and `IsModLambdaDP.tensor` hold unconditionally in [`Algebras.lean`](Papers/arxiv_2411_03046/Algebras.lean) and `IsLambdaPTriple.tensor` / `IsModLambdaPTriple.tensor` hold in [`EnvelopingTheorems.lean`](Papers/arxiv_2411_03046/EnvelopingTheorems.lean), while `IsNonCommLambdaDP` and `IsNonCommModLambdaDP` preserve Example 2.2 (`IsLambdaDiffOp.isNonCommLambdaDP_commutator`, `IsModLambdaDiffOp.isNonCommModLambdaDP_commutator`).

---

### 2. Non-Associative, Non-Commutative, Non-Unital Multiplication in Section 2.1, Example 2.3

- **Source location**: Section 2.1, Example 2.3 (`main.tex:620-639`).
- **Note**: Example 2.3 defines a `ℂ`-bilinear product `·` on `sl₂(ℂ)` with basis `{h, e, f}` satisfying `h · h = 0`, `h · e = k e`, `h · f = -k f`, `e · h = -k e`, `e · e = 0`, `e · f = (k/2) h`, `f · h = k f`, `f · e = -(k/2) h`, `f · f = 0` (`k ∈ ℂ`), which equals `(k / 2) • ⁅·, ·⁆`. Although Section 1 defines differential algebras as unital associative algebras (`d(1_A) = 0`), this multiplication on `sl₂(ℂ)` is neither associative nor commutative for any `k ≠ 0`, and admits no left or right multiplicative identity for any `k ∈ ℂ`.
- **Lean verification**: In [`Examples.lean`](Papers/arxiv_2411_03046/Examples.lean), `sl2Prod_not_assoc` (`k ≠ 0`), `sl2Prod_not_comm` (`k ≠ 0`), `sl2Prod_no_left_id`, and `sl2Prod_no_right_id` (all `k : ℂ`) verify these non-associativity, non-commutativity, and non-unitality properties on `LieAlgebra.SpecialLinear.sl (Fin 2) ℂ`, alongside `isLambdaDiffLie_sl2Diff1`, `isModLambdaDiffLie_sl2Diff2`, `sl2Diff1_sl2Prod`, `sl2Diff2_sl2Prod`, `lie_sl2Prod`, and the nine basis multiplication formulas (`sl2Prod_H_H` through `sl2Prod_F_F`).

---

### 3. Omitted Complex Hypotheses and Modified-Case Obstruction in Propositions 2.11 and 2.20

- **Source location**: Section 2.1, Proposition 2.11 (`main.tex:1069-1154`) and Section 2.2, Proposition 2.20 (`main.tex:1266-1278`).
- **Note**:
  1. Both propositions form `H(A) = ker d / im d` and `H(M) = ker d_M / im d_M` without stating the complex hypotheses `d² = 0` and `d_M² = 0` needed for `im d ⊆ ker d` and `im d_M ⊆ ker d_M`, and write coset formulas for arbitrary `x, y ∈ A` (`m ∈ M`) rather than cocycles in `ker d` (`ker d_M`).
  2. In the modified case with nonzero weight `λ ≠ 0`, `d² = 0` cannot hold on any nontrivial unital `λ`-mD algebra (`d(1) = -λ · 1` implies `d²(1) = λ² · 1 ≠ 0` and `1 ∉ ker d`). Moreover, `ker d` is not closed under multiplication (`1 ∉ ker d`), and on any nontrivial algebra or module the naive quotient differential `d_{H} = 0` fails `IsModLambdaDiffOp` (`d_{H}(1) = -λ · 1`) and `IsLeftModLambdaDiffMod`.
- **Lean counterexamples**:
  - `exists_isLambdaDP_zero_comp_ne_zero_polynomial` and `exists_isLambdaDP_zero_comp_ne_zero_darboux` in [`AlgebraCohomology.lean`](Papers/arxiv_2411_03046/AlgebraCohomology.lean) construct `0`-DP algebras over any characteristic-`0` field `K` (including the nontrivial Darboux algebra `(K[q, p], darbouxBracket, {q, ·})`) satisfying `d ∘ₗ d ≠ 0` and `im d ⊈ ker d`.
  - `exists_isLeftLambdaDPMod_zero_comp_ne_zero` in [`ModuleCohomology.lean`](Papers/arxiv_2411_03046/ModuleCohomology.lean) shows that even when `d_A² = 0`, a left `0`-DP module `(K[x], 0, d/dx)` over `(K, 0, 0)` violates `d_M² = 0` and `im d_M ⊆ ker d_M`.
  - `not_coho_modLambdaDP_naive` ([`AlgebraCohomology.lean`](Papers/arxiv_2411_03046/AlgebraCohomology.lean)) and `not_cohoMod_modLambdaDP_naive` ([`ModuleCohomology.lean`](Papers/arxiv_2411_03046/ModuleCohomology.lean)) prove that for `λ ≠ 0`, every nontrivial unital `λ`-mDP algebra has `(d ∘ₗ d) 1 = (λ * λ) • 1 ≠ 0` and `1 ∉ ker d`, and the zero operator on any nontrivial unital algebra or module fails the modified Leibniz identities.
- **Formalized statement**:
  - In the unweighted/non-modified `λ`-DP case, `IsLambdaDP.cohomology`, `IsLambdaDPIso.cohomology` ([`AlgebraCohomology.lean`](Papers/arxiv_2411_03046/AlgebraCohomology.lean)), `IsLeftLambdaDPMod.cohomology`, and `IsLambdaDPModIso.cohomology` ([`ModuleCohomology.lean`](Papers/arxiv_2411_03046/ModuleCohomology.lean)) assume `dA ∘ₗ dA = 0` (and `dM ∘ₗ dM = 0`) and act on cocycles (`kerDiffSubalgebra` / `kerDiffModSubmodule`).
  - In the modified `λ`-mDP case, shifting by `+λ · id` (`isModLambdaDP_iff_add_smul_id`, `isLeftModLambdaDPMod_iff_add_smul_id`) produces `0`-differential operators `dA + λ · id` and `dM + λ · id`. Assuming `(dA + λ · id)² = 0` and `(dM + λ · id)² = 0`, the shifted cohomology `modCohomologyAlgebra = ker(dA + λ · id) ⧸ im(dA + λ · id)` and `modCohomologyModule = ker(dM + λ · id) ⧸ im(dM + λ · id)` carry genuine `λ`-mDP structures (`IsModLambdaDP.modCohomology`, `IsLeftModLambdaDPMod.modCohomology`) with induced differentials `-λ · id` agreeing with `x ↦ dA(x)` and `m ↦ dM(m)` on shifted cocycles (`modCohomologyDiff_mk`, `modCohomologyModDiff_mk`), witnessed on nontrivial examples in `nonvacuity_modCohomology_darbouxTensorSquareZero` and `nonvacuity_modCohomologyMod_darbouxTensorSquareZero`.

---

### 4. Sign / Base-Algebra Discrepancy in Opposite Right Modules (Proposition 2.15)

- **Source location**: Section 2.2, Proposition 2.15 (`main.tex:1201-1209`).
- **Note**: Proposition 2.15 defines `m *^{op} a := a * m`, `{m, a}_M^{op} := {a, m}_M`, and `d_M^{op} := d_M` on a left `λ`-DP (or `λ`-mDP) `A`-module `M`, stating that this yields a right `λ`-DP (or `λ`-mDP) module over `A` (citing Proposition 2.6). However, Proposition 2.6 negates the Poisson bracket on `A` to `{-,-}_{op} := -{-,-}`: with `{m, a}_M^{op} = {a, m}_M`, `{b * m, a}_M = {a, b * m}_M = {a, b}_A * m + b * {a, m}_M = -{b, a}_A * m + b * {a, m}_M`, which satisfies the right module Leibniz identity over `(A, -B, d_A)` rather than `(A, B, d_A)`. Staying over `(A, B, d_A)` itself requires negating the module bracket to `{m, a}_M^{op} := -{a, m}_M`.
- **Counterexample and formalization**: In [`ModulesBasic.lean`](Papers/arxiv_2411_03046/ModulesBasic.lean), `not_isRightLambdaDPMod_oppModuleConnUnneg_darboux` proves on the regular left `0`-DP / `0`-mDP module of `(K[q, p], darbouxBracket, 0)` over any characteristic-`0` field `K` that `oppModuleConnUnneg` fails both `IsRightLambdaDPMod` and `IsRightModLambdaDPMod` over `(A, B, 0)`. Both valid versions are proved: `IsLeftLambdaDPMod.isRightLambdaDPMod_oppModuleConnUnneg` and `IsLeftModLambdaDPMod.isRightModLambdaDPMod_oppModuleConnUnneg` over `(A, -B, dA)`, and `IsLeftLambdaDPMod.isRightLambdaDPMod_oppModuleConnNeg` and `IsLeftModLambdaDPMod.isRightModLambdaDPMod_oppModuleConnNeg` over `(A, B, dA)`.

---

### 5. Spurious Commutativity Requirement `(P1)` in Definition 3.3

- **Source location**: Section 3, Definition 3.3 (`main.tex:1435-1445`) and Remark 3.4 (`main.tex:1462-1464`).
- **Note**: Condition `(P1)` of Definition 3.3 (`main.tex:1438`) requires the target `λ`-differential (or `λ`-mD) algebra `(B, ·_B, d_B)` of a `P`-triple `(B, f, g)` to be *commutative*. However, if `B` is commutative, then `(P3)` (`f({a, b}_A) = g(a) ·_B f(b) - f(b) ·_B g(a)`) forces `f({a, b}_A) = 0` for all `a, b ∈ A`. This contradicts Remark 3.4 (`main.tex:1462-1464`), which asserts that `(A^{ue}, M, H)` is a `P`-triple of `A`, whenever `A^{ue}` is non-commutative; moreover, whenever `A` has elements with `{a, b}_A = 1`, forcing `B` commutative collapses `B` to the zero ring (`1_B = 0_B`). In contrast, Theorem 3.5, Lemma 3.6, and Theorem 3.7 apply to non-commutative targets such as `A^{ue}`.
- **Counterexample and formalization**: In [`EnvelopingDefs.lean`](Papers/arxiv_2411_03046/EnvelopingDefs.lean), `subsingleton_of_comm_lambdaPTriple_darboux` and `darboux_enveloping_noncomm_and_comm_ptriple_subsingleton` prove over any nontrivial commutative ring `K` that for `(K[q, p], darbouxBracket, 0)`, the universal enveloping algebra `B.PoissonEnveloping` is nontrivial and non-commutative, whereas any `λ`-differential `P`-triple into a commutative `K`-algebra `C` forces `Subsingleton C`. `IsLambdaPTriple` and `IsModLambdaPTriple` omit commutativity on the target algebra `C` (`[Ring C] [Algebra R C]`), making `isLambdaPTriple_enveloping`, `isModLambdaPTriple_enveloping`, `existsUnique_lambdaPTriple_hom`, `existsUnique_modLambdaPTriple_hom`, `IsLambdaPTriple.tensor`, `IsModLambdaPTriple.tensor`, and the three Section 3 enveloping isomorphisms (`envelopingNegEquivOp`, `envelopingTensorEquiv`, `envelopingTensorNegEquiv` in [`EnvelopingTheorems.lean`](Papers/arxiv_2411_03046/EnvelopingTheorems.lean)) hold in full generality.

## Source & Attribution

- **Title**: *Universal enveloping algebras of weighted differential Poisson algebras*
- **Author(s)**: Ying Chen, Chuangchuang Kang, Jiafeng Lü
- **Copyright**: Copyright © 2024 Ying Chen, Chuangchuang Kang, Jiafeng Lü (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.03046 (`arXiv:2411.03046v1`); arXiv math-ph (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Architecture

The formalization builds on canonical Poisson algebra, Poisson module, tensor-product bracket, Darboux polynomial, Rota–Baxter, graded Poisson, and Oh–Umirbaev Poisson universal enveloping algebra (`LinearMap.PoissonEnveloping`) interfaces in `PaperLib` and `TauCeti`, keeping all paper-specific definitions, theorems, examples, and counterexamples strictly inside `namespace Papers.arxiv_2411_03046`.

### Reusable `PaperLib` Module

- [`PaperLib/RingTheory/Poisson/Enveloping.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/RingTheory/Poisson/Enveloping.lean) — Paper-independent construction of the Oh–Umirbaev universal enveloping algebra `LinearMap.PoissonEnveloping B` as a quotient of `TensorAlgebra R (P × P)`, with universal property (`LinearMap.poissonEnvelopingLift`, `LinearMap.existsUnique_poissonEnveloping_algHom`), functoriality (`LinearMap.IsPoissonAlgHom.poissonEnvelopingMap`), equivalence with Poisson module connections (`LinearMap.poissonEnvelopingModuleEquiv`), and the commutativity dichotomy (`LinearMap.poissonEnveloping_mul_comm_zero` vs. `LinearMap.exists_mul_ne_mul_poissonEnveloping_darbouxBracket`).

### Paper Modules (`Papers/arxiv_2411_03046/`)

| Module | Sections / Results Covered | Summary |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2411_03046/Defs.lean) | §1, §2.1 (Equations (1)–(4), Definitions 2.1, 2.4–2.5) | Weighted and modified `λ`-differential operators, `λ`-DP / `λ`-mDP algebras (commutative and non-commutative associative variants), modified Rota–Baxter and differential graded Poisson definitions, tensor differential operators |
| [`Examples.lean`](Papers/arxiv_2411_03046/Examples.lean) | §1.1, §2.1 (Examples 2.2–2.3) | Polynomial differentiation `Polynomial.derivative`; commutator bracket on associative algebras and `2 × 2` matrix tensor counterexample; `sl₂(ℂ)` weighted/modified differential Lie operators and bilinear product `sl2Prod k` |
| [`Algebras.lean`](Papers/arxiv_2411_03046/Algebras.lean) | §2.1 (Propositions 2.6–2.10) | Subalgebra restriction, opposite algebras (both negated-bracket and `MulOpposite` forms), tensor-product `λ`-DP / `λ`-mDP algebras, quotients, and the First Isomorphism Theorem |
| [`AlgebraCohomology.lean`](Papers/arxiv_2411_03046/AlgebraCohomology.lean) | §2.1 (Proposition 2.11) | Cohomology algebra `ker d ⧸ im d` under `d² = 0`, functoriality/isomorphism invariance, shifted cohomology `(d + λ · id)` for `λ`-mDP algebras, counterexamples for the omitted complex hypotheses, and joint non-vacuity witness |
| [`ModuleDefs.lean`](Papers/arxiv_2411_03046/ModuleDefs.lean) | §2.2 (module definitions, submodules, homomorphisms, tensor carriers) | Left and right `λ`-DP / `λ`-mDP modules, submodules, simplicity, module homomorphisms, and tensor-product module/Poisson-connection operations |
| [`ModulesBasic.lean`](Papers/arxiv_2411_03046/ModulesBasic.lean) | §2.2 (Propositions 2.15–2.19) | Regular modules, submodule restriction, opposite right modules (over `(A, -B, d)` and with negated bracket over `(A, B, d)` plus Darboux counterexample), tensor modules, quotient modules, and the First Isomorphism Theorem for modules |
| [`ModuleCohomology.lean`](Papers/arxiv_2411_03046/ModuleCohomology.lean) | §2.2 (Proposition 2.20) | Cohomology module `ker d_M ⧸ im d_M` over `cohomologyAlgebra` under `d_A² = d_M² = 0`, functoriality/isomorphism invariance, shifted `λ`-mDP cohomology module, counterexamples, and non-vacuity witness |
| [`EnvelopingDefs.lean`](Papers/arxiv_2411_03046/EnvelopingDefs.lean) | §3 (Definition 3.1, Proposition 3.2, Definition 3.3, Remark 3.4, Theorem 3.5) | Unique (modified) `λ`-differential operators `envelopingLambdaDiff` and `envelopingModLambdaDiff` on `B.PoissonEnveloping`, `P`-triples (`IsLambdaPTriple`, `IsModLambdaPTriple`), canonical enveloping `P`-triple, Darboux commutativity counterexample, and bi-commuting universal property |
| [`EnvelopingTheorems.lean`](Papers/arxiv_2411_03046/EnvelopingTheorems.lean) | §3 (Lemma 3.6, Theorem 3.7) | Tensor product of `P`-triples, opposite associative differential operators, the three `λ`-differential `R`-algebra isomorphisms `(A^{op})^{ue} ≃ (A^{ue})^{op}`, `(A ⊗ B)^{ue} ≃ A^{ue} ⊗ B^{ue}`, and `(A ⊗ A^{op})^{ue} ≃ A^{ue} ⊗ (A^{ue})^{op}`, and Darboux non-vacuity witnesses |

## Verification

All declarations depend only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and compile with zero warnings under Lean `v4.36.0`.

```bash
lake build PaperLib.RingTheory.Poisson.Enveloping
lake exe runLinter --no-build PaperLib.RingTheory.Poisson.Enveloping
lake exe module-system Papers.arxiv_2411_03046 PaperLib.RingTheory.Poisson.Enveloping
lake exe axioms --module Papers.arxiv_2411_03046
lake exe axioms --module PaperLib.RingTheory.Poisson.Enveloping
```
