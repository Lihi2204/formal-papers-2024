# LEGO-like Small-Model Constructions for Åqvist's Logics

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dmitry Rozplokhas, *LEGO-like Small-Model Constructions for Åqvist's Logics* (`arXiv:2404.18205`). All definitions, small-model constructions, finite-model characterizations, propositional encodings, appendices, and Turing-machine-backed `coNP`-completeness results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *LEGO-like Small-Model Constructions for Åqvist's Logics*
- **Author(s)**: Dmitry Rozplokhas
- **Copyright**: Copyright © 2024 Dmitry Rozplokhas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.18205 (`arXiv:2404.18205v2`); arXiv:2404.18205
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

All declarations live in `namespace Papers.arxiv_2404_18205` and are exported by `Papers/arxiv_2404_18205.lean`:

- `Papers/arxiv_2404_18205/Defs.lean` — Åqvist syntax (`Formula`), preference models (`PreferenceModel`), maximality semantics (`Sat`, `Validates`), limit conditions (`IsLimited`, `IsSmooth`), finite-model limit lemmas, satisfaction-preserving model transformations, and the four logics (`Logic.E`, `Logic.F`, `Logic.FCM`, `Logic.G`).
- `Papers/arxiv_2404_18205/Composite.lean` — Rearrangements, `lem:rearranged_countermodel_conditions` (and Appendix A inductive proof), falsifying worlds `Fal(φ, M)`, blocks (`antichain`, `chain`, `clique`), composite constructions (`CompositeConstruction.gen`), and `lem:composite_countermodel_conditions` (with irreflexivity repair and counterexample).
- `Papers/arxiv_2404_18205/SmallModelsEF.lean` — Selections, orbits, clouds, `SMC^E` (`≤ 5 · |φ|²`), maximal-element sequences, rays, and `SMC^F` (`≤ 3 · |φ|²`).
- `Papers/arxiv_2404_18205/SmallModelsFCMG.lean` — Orbit rays, `SMC^{F+(CM)}` (`≤ 2 · |φ|²`), unique stratifications of finite total preorders, clique orbit rays, and `SMC^G` (`≤ 2 · |φ|²`).
- `Papers/arxiv_2404_18205/Applications.lean` — Uniform quadratic finite-frame countermodels, `lem:alternative_semantics_generator`, `lem:finite_model_semantics` (Fig. 3), antisymmetry and partial-order characterizations, Conditional Excluded Middle counterexample for **G**, and Appendix B strong-completeness counterexample.
- `Papers/arxiv_2404_18205/PropositionalEncoding.lean` — Prefix-order binary encoding `encFormula`, Appendix C propositional encodings `F_L(φ)` in quantifier-free `Cslib.Logic.PL.QBF ℕ`, equisatisfiability and `Cslib.Complexity.TAUTOLOGY` equivalence, plus Appendix C formalization-note witnesses.
- `Papers/arxiv_2404_18205/Complexity.lean` — Polynomial-time computability of `encodeCountermodel L`, polynomial-time reductions to `TAUTOLOGY` and from `UNSAT` (via Cook–Levin `Cslib.Complexity.CookLevin.UNSAT_coNPComplete`), `coNPComplete encFormula (AqvistTheorem L)` for all four Åqvist logics, monotonicity, and joint non-vacuity witnesses.

## Main Results

| Paper Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2404_18205.*`) |
| :--- | :--- |
| §2 Preference models, semantics, limit conditions, Fig. 1 (`L385-467`) | `Formula`, `PreferenceModel`, `Sat`, `Validates`, `IsLimited`, `IsSmooth`, `Logic`, `SatisfiesLogic`, `IsValidIn` |
| §3.0 Rearranged countermodel conditions (`lem:rearranged_countermodel_conditions`, `L594-617`) & App. A (`L1753-1775`) | `rearranged_subformula_sat_iff`, `rearranged_countermodel_conditions` |
| §3.0 Blocks & composite countermodel conditions (`lem:composite_countermodel_conditions`, `L640-917`) | `Block`, `CompositeConstruction.gen`, `composite_countermodel_conditions`, `composite_countermodel_conditions_counterexample` |
| §3.1 Selection lemma (`lem:cond_iv_for_selection`, `L1015-1021`) | `antichain_selection_ivCovers` |
| §3.1 Small model construction for **E** (`L1100-1121`) | `smcE`, `smcE_countermodel` (finite, antisymmetric, `Nat.card ≤ 5 * φ.size ^ 2`) |
| §3.2 Acyclic finite ⇒ limited (`lem:acyclic_limited`, `L1147-1153`) | `PreferenceModel.isLimited_of_finite_strictAcyclic` |
| §3.2 Maximal sequences & rays (`lem:chain_iv_safe`, `lem:chain_iv_covers_F`, `L1175-1220`) | `maxSeq`, `chain_maxSeq_isIVSafe`, `ray`, `ray_ivCovers` |
| §3.2 Small model construction for **F** (`L1235-1246`) | `smcF`, `smcF_countermodel` (finite, antisymmetric, strict-acyclic, `Nat.card ≤ 3 * φ.size ^ 2`) |
| §3.3 Transitive finite ⇒ smooth (`lem:transitive-smooth`, `L1269-1275`) | `PreferenceModel.isSmooth_of_finite_transitive` |
| §3.3 Orbit rays & **F+(CM)** construction (`lem:chain_iv_covers_FCM`, `L1330-1365`) | `rayOrb`, `rayOrb_ivCovers_singleton`, `smcFCM`, `smcFCM_countermodel` (finite, transitive, antisymmetric, smooth, `Nat.card ≤ 2 * φ.size ^ 2`) |
| §3.4 Unique stratification (`L1406-1417`) | `IsStratification`, `existsUnique_stratification`, `stratification` |
| §3.4 Clique orbit rays & **G** construction (`lem:chain_iv_covers_G`, `L1438-1484`) | `rayOrb_ivCovers_clique`, `smcG`, `smcG_countermodel` (finite, transitive, total, smooth, `Nat.card ≤ 2 * φ.size ^ 2`) |
| §4.1 Alternative semantics generator (`lem:alternative_semantics_generator`, `L1505-1511`) | `alternative_semantics_generator` |
| §4.1 Finite-model characterizations (`lem:finite_model_semantics`, Fig. 3, `L1545-1573`) | `SatisfiesFiniteFrame`, `finite_model_semantics`, `isValidIn_iff_exact_size_fin` |
| §4.1 Antisymmetry, partial orders, and CEM (`L1656`) | `finite_antisymmetric_semantics_E_F_FCM`, `finite_partial_order_semantics_FCM`, `finite_strict_partial_order_semantics_FCM`, `cem_valid_of_total_antisymm`, `cem_not_theorem_G` |
| §4.2 `coNP`-completeness (`lem:finite_characterization`, `L1670-1676`) | `AqvistTheorem`, `aqvistTheorem_mem_coNP`, `aqvistTheorem_coNPHard`, `aqvistTheorem_coNPComplete` |
| App. B Strong completeness vs. finite models (`sec:strong_completeness`, `L1807-1813`) | `epsFormula`, `gammaDiamond`, `gammaDiamond_unsat_finite`, `gammaDiamond_sat_infinite_G` |
| App. C Propositional countermodel encodings (`sec:SAT_encoding`, `L1815-1881`) | `encodeCountermodel`, `encodeCountermodel_quantifierFree`, `encodeCountermodel_sat_iff`, `isValidIn_iff_not_encodeCountermodel_mem_TAUTOLOGY`, `computableInPolyTime_encodeCountermodel` |

## Upstream Libraries Reused

The `coNP`-completeness proof in `PropositionalEncoding.lean` and `Complexity.lean` builds directly on the Turing-machine complexity and logic infrastructure in `CslibFrontier`:

- `Cslib.Logic.PL.QBF`, `Cslib.Logic.PL.QBF.QuantifierFree`, `Cslib.Logic.PL.CNF`
- `Cslib.PrefixParser.parseFuel`, `Cslib.PrefixParser.append_injective`
- `Cslib.Complexity.TAUTOLOGY`, `Cslib.Complexity.TAUTOLOGY_mem_coNP`
- `Cslib.Complexity.UNSAT`, `Cslib.Complexity.CookLevin.UNSAT_coNPComplete`
- `Cslib.Complexity.coNP`, `Cslib.Complexity.coNPHard`, `Cslib.Complexity.coNPComplete`, `Cslib.Complexity.PolyTimeReducible`, `Cslib.Complexity.PolyTimeReducible.mem_coNP`
- `Turing.MultiTapeTM.ComputableInPolyTime` and its certified list/fold/arithmetic combinators (`foldl_spec`, `finite_cases`, `flatMapWith`, `unary_pair`, `unary_to_binary`, `binary_add'`, `binary_mul'`, `binary_lt`)

## Formalization Notes

Two minor formal discrepancies in `arXiv:2404.18205` were identified during formalization, verified with compiling counterexamples under standard Lean axioms, and cleanly resolved without affecting any downstream results:

1. **Irreflexivity of `⪰_L` in `lem:composite_countermodel_conditions` (`main.tex:666,903-914`):**
   The generated preference relation in `main.tex:666` is defined by `(w₁, l₁) ⪰^{gen} (w₂, l₂) ↔ l₁ ⪰_L l₂ ∨ (l₁ = l₂ ∧ w₁ ⪰_{B(l₁)} w₂)`. If a label `l ∈ L` carries a reflexive self-loop `l ⪰_L l`, then the first disjunct makes `(w₁, l) ⪰^{gen} (w₂, l)` hold for *all* pairs `w₁, w₂` inside block `B(l)`, collapsing every internal strict preference `w₁ ≻_{B(l)} w₂` and breaking condition `(iv)` for `(iv)`-safe blocks.
   - **Witness:** `Papers.arxiv_2404_18205.composite_countermodel_conditions_counterexample` constructs a 3-world linear **G**-countermodel and a single-block composite construction satisfying every literal hypothesis of `lem:composite_countermodel_conditions` except irreflexivity of `⪰_L`, whose generated model `gen(C)` validates `φ` (so it is not a countermodel).
   - **Resolution:** Adding the mild irreflexivity hypothesis `∀ l, ¬C.labelPref l l` (which already holds in all four concrete constructions `SMC^E`, `SMC^F`, `SMC^{F+(CM)}`, and `SMC^G`) makes `Papers.arxiv_2404_18205.composite_countermodel_conditions` completely sound and suffices for every application in Sections 3.1–3.4.

2. **Polarity and `F`-assignment multiplicity in Appendix C (`main.tex:1818` vs. `main.tex:1876-1880`):**
   - *Polarity:* Line 1818 describes `F_L(φ)` as having classical *countermodels* corresponding to `L`-countermodels of `φ` and states that `φ` is valid in `L` iff `F_L(φ)` is classically valid. The explicit formulas `F_L(φ)` written in `main.tex:1876-1880` instead assert `¬v_1^φ ∧ C^{ev}(φ) ∧ …`, so `F_L(φ)` is classically *satisfiable* iff `φ` has an `L`-countermodel on `N` worlds, and `φ` is a theorem of `L` iff `¬F_L(φ)` is a classical tautology (`Papers.arxiv_2404_18205.encodeCountermodel_sat_iff` and `Papers.arxiv_2404_18205.isValidIn_iff_not_encodeCountermodel_mem_TAUTOLOGY`). This is witnessed by `Papers.arxiv_2404_18205.encoding_polarity_counterexample` on `φ = ¬(x₀ ∧ ¬x₀)`.
   - *Multiplicity of `t_{i,j}` for logic **F**:* Because `C^{acyclic}` (`main.tex:1861-1870`) constrains `t_{i,j}` to be any strict partial order extending `p_{i,j}` (not necessarily its minimal transitive closure), a single acyclic `Fin N` countermodel can correspond to multiple distinct satisfying assignments of `F_F(φ)` differing on `t_{i,j}`. Equisatisfiability holds unconditionally; the multiplicity is witnessed by `Papers.arxiv_2404_18205.encoding_F_multiplicity_counterexample`.
