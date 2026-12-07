# Different Theories of Parts (`arXiv:2412.06663`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Andrzej Pietruszczak's paper *"Different Theories of Parts"*.

## Source & Attribution

- **Title**: *Different Theories of Parts*
- **Author(s)**: Andrzej Pietruszczak
- **Copyright**: Copyright © 2024 Andrzej Pietruszczak (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.06663 (`arXiv:2412.06663v2`); DOI: https://doi.org/10.18778/0138-0680.2024.12; "Różne teorie części", *Przegląd Filozoficzny – Nowa Seria* 32, 1 (2024) 125–148
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, theorems, separation examples, and counterexamples across the paper (`main.tex`, Sections 2–6) are proved with zero `sorry`s strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Seven typographical quantifier/variable slips in displayed formulas or prose of the source preprint (detailed in [Formalization Notes](#formalization-notes)) are explicitly documented, disproved by compiling counterexamples, and paired with their standard corrected mathematical statements.

## Module Map

### Paper Modules (`Papers.arxiv_2412_06663`)

- [`Papers/arxiv_2412_06663.lean`](Papers/arxiv_2412_06663/): Root module exporting all seven modules.
- [`Papers/arxiv_2412_06663/BasicConcepts.lean`](Papers/arxiv_2412_06663/BasicConcepts.lean): Section 2 — primitive proper parthood (`P`), irreflexivity/antisymmetry/asymmetry/acyclicity, improper parthood (`ingrediens`), zero/unity (`NoZero`), exteriority, overlapping, crossing, `NonemptyFinsetNat` witness, and Section 2 printed-typo counterexamples.
- [`Papers/arxiv_2412_06663/SumsAndSuprema.lean`](Papers/arxiv_2412_06663/SumsAndSuprema.lean): Section 3 — Leśniewski–Tarski mereological sums (`IsPartSum`), uniqueness (`HasUniqueSum`, `HasUniqueSingletonSum`), extensionality (`HasPartExtensionality`, `HasIngrediensExtensionality`), and order suprema (`IsSup`).
- [`Papers/arxiv_2412_06663/ExistentiallyNeutral.lean`](Papers/arxiv_2412_06663/ExistentiallyNeutral.lean): Section 4 — Weak and Strong Supplementation (`WSP`, `SSP`, `SSP_O`, `SSP_E`), Leśniewski's second sum characterizations (`$_E`, `$_O`), Proper Parts Principle (`PPP`), overlap/exteriority extensionality, and hierarchy of the three featured neutral theories.
- [`Papers/arxiv_2412_06663/NeutralSeparation.lean`](Papers/arxiv_2412_06663/NeutralSeparation.lean): Section 4 separating models (`fiveEltNonPPP`, `cylinderPart` on `TopologicalSpace.Clopens (ℕ → Bool)`, `NonemptyFinsetNat`), sharpness witnesses, and Section 4 printed-typo counterexamples.
- [`Papers/arxiv_2412_06663/ExistentiallyInvolved.lean`](Papers/arxiv_2412_06663/ExistentiallyInvolved.lean): Sections 5.1–5.3 — mereological strict partial orders (`sum = sup` and `‡` / `†`), 4-element separating model (`fourEltThreeAtoms`) and 7-element completion (`SevenEltCarrier`), `Unit` separation, Simons' Minimal Extensional Mereology (`MEM`, `HasCondProd`), mutual incomparability with MSPOs (`fourteenEltNonProd`), Minimal Closure Mereology (`MCM`, `HasCondBinSum` / `HasCondBinSumOv`), and Section 5.3 `(c∃⊔)` typo counterexample.
- [`Papers/arxiv_2412_06663/GrzegorczykAndClassical.lean`](Papers/arxiv_2412_06663/GrzegorczykAndClassical.lean): Sections 5.4–5.5 — Grzegorczykian mereology (`SSP+`, `∃⊔`, `mereoDiff`, piecewise product, finite sums, unity/complements, impossibility of top-extending unity-free models), correspondence with non-degenerate Grzegorczykian lattices / generalized Boolean algebras / Boolean algebras, classical (Leśniewskian) mereology, universe-polymorphic non-first-order axiomatizability in `FirstOrder.Language.strictOrder`, Tarski's `CompleteBooleanAlgebra` representation, finite `2^n - 1` classification, infinite separation (`NonemptyFinsetNat` and `TopologicalSpace.Clopens (ℕ → Bool)`), and Section 5.4 `(∃⊔)` typo counterexample.
- [`Papers/arxiv_2412_06663/LocalTransitivity.lean`](Papers/arxiv_2412_06663/LocalTransitivity.lean): Section 6 — acyclicity (`ac-PP`) and local transitivity (including equivalence with nonempty chains), maximally transitively closed subsets (Zorn's lemma and uniqueness of `Set.univ` under transitivity), John Lyons' 5-element semantic parthood model (`LyonsEntity`), the 7-element extended non-transitive anatomical/functional model (`LyonsExtendedEntity`), and the concrete four-element orchestral chain (`OrchestraSectionEntity`).

### Reusable Mereology Infrastructure (`PaperLib/Order/Mereology/`)

- `PaperLib.Order.Mereology.Basic`
- `PaperLib.Order.Mereology.Supplementation`
- `PaperLib.Order.Mereology.Involved`
- `PaperLib.Order.Mereology.LatticeCorrespondence`

## Formalization Notes

This section records seven typographical slips in mathematical formulas or statements appearing in Andrzej Pietruszczak, *"Different Theories of Parts"* (`main.tex`, `arXiv:2412.06663v2`), where the printed text is mathematically false under the paper's standing assumptions. Each entry gives the exact source location, a compiling Lean counterexample theorem under `Papers.arxiv_2412_06663`, and the repaired formalization.

1. **`main.tex:211` (Section 2.5, exteriority in terms of proper parthood)**:
   - **Printed**: $x \mathrel{\mathsf{E}} y \iff \bigl(x \neq y \land x \not\sqsubset y \land y \not\sqsubset y \land \neg\exists_{z\in U}(z \sqsubset x \land z \sqsubset y)\bigr)$, printing $y \not\sqsubset y$ instead of $y \not\sqsubset x$.
   - **Counterexample**: In `NonemptyFinsetNat` under strict subset inclusion (which satisfies `IsStrictOrder`, `HasExterior`, and `NoZero`), taking `x = {0, 1}` and `y = {0}` makes the printed right-hand side true while `exterior nonemptyFinsetStrictSubset x y` is false (`{0}` is a common ingrediens). Proved in [`erratum_exterior_ne_not_part_self_false`](Papers/arxiv_2412_06663/BasicConcepts.lean).
   - **Repair**: Formalized with `¬ P y x` in [`exterior_iff_not_part_and_no_common_part`](Papers/arxiv_2412_06663/BasicConcepts.lean).

2. **`main.tex:212` (Section 2.5, exteriority in terms of ingrediens)**:
   - **Printed**: $x \mathrel{\mathsf{E}} y \iff \bigl(x \not\sqsubseteq y \land y \not\sqsubseteq y \land \neg\exists_{z\in U}(z \sqsubset x \land z \sqsubset y)\bigr)$, printing $y \not\sqsubseteq y$ instead of $y \not\sqsubseteq x$. Since $\sqsubseteq$ is reflexive, $y \not\sqsubseteq y$ is always false.
   - **Counterexample**: In `NonemptyFinsetNat` under strict subset inclusion, `{0}` and `{1}` are exterior yet fail the printed right-hand side because `ingrediens nonemptyFinsetStrictSubset {1} {1}` holds. Proved in [`erratum_exterior_not_ingrediens_self_false`](Papers/arxiv_2412_06663/BasicConcepts.lean).
   - **Repair**: Formalized with `¬ ingrediens P y x` in [`exterior_iff_not_ingrediens_and_no_common_part`](Papers/arxiv_2412_06663/BasicConcepts.lean).

3. **`main.tex:224` (Section 2.6, reflexivity of overlapping)**:
   - **Printed**: *"Since $\sqsubseteq$ is reflexive, $\mathsf{E}$ is also reflexive."* ($\mathsf{E}$ printed in place of $\mathsf{O}$).
   - **Counterexample**: In every nonempty universe, exteriority $\mathsf{E}$ is irreflexive (`exterior_irrefl`), hence never reflexive (`¬ Std.Refl (exterior P)`). Proved in [`erratum_exterior_not_refl`](Papers/arxiv_2412_06663/BasicConcepts.lean).
   - **Repair**: Formalized for overlapping $\mathsf{O}$ in `Mereology.overlaps_refl`.

4. **`main.tex:350` (Section 4.1, entailment from `(WSP)`)**:
   - **Printed**: *"In [2000b, 2018] it is shown that `(WSP)` entails `(t_⊏)`."* (`(t_⊏)`, i.e., transitivity, printed in place of `(irr_⊏)`, irreflexivity; the immediately following sentence proves `¬ P x x` and concludes that given `(WSP)` and `(t_⊏)` one need not assume `(irr_⊏)` or `(as_⊏)`).
   - **Counterexample**: On `Fin 5` with `0 ⊏ 2`, `1 ⊏ 2`, `2 ⊏ 3`, and `4 ⊏ 3`, `SatisfiesWSP`, irreflexivity, and asymmetry all hold, yet transitivity fails (`0 ⊏ 2` and `2 ⊏ 3`, while `¬ (0 ⊏ 3)`). Proved in [`erratum_wsp_not_implies_trans`](Papers/arxiv_2412_06663/NeutralSeparation.lean).
   - **Repair**: Formalized for irreflexivity `(irr_⊏)` in `Mereology.SatisfiesWSP.irrefl` and [`strictOrder_of_wsp_and_trans`](Papers/arxiv_2412_06663/ExistentiallyNeutral.lean).

5. **`main.tex:428` (Section 4.3, `(PPP)`)**:
   - **Printed**: $\forall_{x, y \in U}\bigl((\forall_{z\in U}\; z \sqsubset x \land \forall_{u\in U}(u \sqsubset x \Rightarrow u \sqsubset y)) \Rightarrow x \sqsubseteq y\bigr)$, with universal quantifier $\forall_{z \in U}\; z \sqsubset x$ in place of $\exists_{z \in U}\; z \sqsubset x$.
   - **Counterexample**: Under irreflexivity of $\sqsubset$, $\forall_{z \in U}\; z \sqsubset x$ is always false (witnessed by $z = x$), making the printed formula vacuously true on every strict partial order—in particular on `fiveEltNonPPP` (`IsNeutralTheoryOne`), where Simons' Proper Parts Principle (`SatisfiesPPP`) fails. Proved in [`erratum_ppp_forall_parts_of_irrefl`](Papers/arxiv_2412_06663/NeutralSeparation.lean) and [`erratum_ppp_forall_parts_trivial_on_fiveEltNonPPP`](Papers/arxiv_2412_06663/NeutralSeparation.lean).
   - **Repair**: Formalized with `∃ z, P z x` in `Mereology.SatisfiesPPP` and [`ppp_of_ssp`](Papers/arxiv_2412_06663/ExistentiallyNeutral.lean).

6. **`main.tex:499` (Section 5.3, `(c∃⊔)`)**:
   - **Printed**: $\forall_{x, y \in U}\bigl(\exists_{u \in U}(x \sqsubseteq u \land y \sqsubseteq u) \Rightarrow \forall_{z \in U}\; z \mathrel{\mathsf{sum}} \{x, y\}\bigr)$, with universal quantifier $\forall_{z \in U}$ instead of existential $\exists_{z \in U}$.
   - **Counterexample**: In `NonemptyFinsetNat` (a model of Minimal Closure Mereology), `{0}` and `{1}` share the upper bound `{0, 1}`, yet `z = {0}` is not a mereological sum of `{{0}, {1}}`. Proved in [`erratum_cEs_forall_false`](Papers/arxiv_2412_06663/ExistentiallyInvolved.lean).
   - **Repair**: Formalized with `∃ z, IsPartSum P z {x, y}` in `Mereology.HasCondBinSum` and [`existsUnique_condBinSum_of_isMinimalClosureMereology`](Papers/arxiv_2412_06663/ExistentiallyInvolved.lean).

7. **`main.tex:519` (Section 5.4, `(∃⊔)`)**:
   - **Printed**: $\forall_{x, y \in U}\;\forall_{z \in U}\; z \mathrel{\mathsf{sum}} \{x, y\}$, with universal quantifier $\forall_{z \in U}$ instead of existential $\exists_{z \in U}$.
   - **Counterexample**: In `NonemptyFinsetNat` (a model of Grzegorczykian mereology), `z = {0}` is not a mereological sum of `{{0}, {1}}`. Proved in [`erratum_Es_forall_false`](Papers/arxiv_2412_06663/GrzegorczykAndClassical.lean).
   - **Repair**: Formalized with `∃ z, IsPartSum P z {x, y}` in `Mereology.HasBinSum`.
