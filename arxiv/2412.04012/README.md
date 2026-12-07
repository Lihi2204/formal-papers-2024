# On Explicit Solutions to Fixed-Point Equations in Propositional Dynamic Logic (`arXiv:2412.04012v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tim S. Lyon, *On Explicit Solutions to Fixed-Point Equations in
Propositional Dynamic Logic* (`arXiv:2412.04012v1`).

## Scope

- Every compiled definition, equivalence, theorem, and example of `arXiv:2412.04012v1` is
  formalized in `Papers/arxiv-2412.04012/` inside `namespace Papers.arxiv_2412_04012` under
  **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external
  axioms or megatheorems.
- Four minor compiled source discrepancies (a repeated conjunct in the biconditional
  definition, `⟨⊥?⟩φ ≡ φ` in Figure 1 item E10, retained negation bars in `λ₃`/`λ₄`, and
  the interaction of extra variables `y ≠ x` with `ȳ := y`) are documented in `## Formalization Notes`,
  each with a compiling counterexample theorem in `Errata.lean` and its adjusted formulation proved
  in `Semantics.lean`, `Hierarchy.lean`, `Solutions.lean`, and `MainResults.lean`.
- Theorem 1 (`thm:fixed-point-solution`) is proved in two complementary forms:
  1. `Papers.arxiv_2412_04012.fixed_point_solution_pdl`: for every `φ ∈ Π^x ∪ Σ^x` whose
     side formulae are variable-free (`Var(φ) ⊆ {x}`), giving an explicit variable-free
     solution (`λ₁`, `λ₂`, repaired `λ₃`, repaired `λ₄`) under both semantic equivalence and
     the repaired syntactic biconditional `iffSyn`.
  2. `Papers.arxiv_2412_04012.fixed_point_solution_general`: for every `φ ∈ Π^x ∪ Σ^x` in
     the full `L_x` hierarchy (allowing arbitrary extra variables `y ≠ x`), using PDL-definable
     exact negation `[φ?]⊥` (`lambda1True`, `lambda2True`, `lambda3Repaired`, `lambda4Repaired`)
     under semantic equivalence and the true-negation biconditional `iffTrue`.

## Module Map

- `Papers/arxiv-2412.04012.lean`: Public umbrella module exporting all submodules.
- `Papers/arxiv-2412.04012/Syntax.lean`: Mutually inductive NNF `PDL` formulae (`Formula`)
  and regular programs (`Program`), variable sets (`vars`), fragments `IsPDL` / `IsXFree`,
  substitution (`subst`), syntactic NNF negation (`negNNF`), exact PDL negation (`trueNeg`),
  biconditionals (`iffLit`, `iffSyn`, `iffTrue`), and iterated folds (`compChain`, `bigAnd`,
  `bigOr`).
- `Papers/arxiv-2412.04012/Semantics.lean`: Definition 1 (`Model`, `Formula.Sat`,
  `Program.Rel`, `Formula.Valid`, `Formula.PDLSet`), semantic equivalence (`SemEquiv`) with
  congruence laws, and Figure 1 equivalences E1--E9 plus repaired E10.
- `Papers/arxiv-2412.04012/Hierarchy.lean`: Solution predicates (`IsSolution`, `IsSynSolution`,
  `IsTrueSynSolution`), dual hierarchies (`PiLevel`, `PiSet`, `SigmaLevel`, `SigmaSet`),
  layer decompositions (`piLevel_even_decomp`, `piLevel_odd_decomp`,
  `sigmaLevel_even_decomp`, `sigmaLevel_odd_decomp`), and normal-form Equations (1)--(4).
- `Papers/arxiv-2412.04012/Solutions.lean`: Left-associated composition chains, prefix
  box/diamond folds, unified `boxChainSolution` and `diaChainSolution`, Equations (5)--(9)
  unfolding proofs (`semEquiv_boxStepTail_boxDiaChain`, `semEquiv_boxChainSolution`, and
  their diamond duals), and explicit formulae `lambda1`--`lambda4` (literal and repaired).
- `Papers/arxiv-2412.04012/MainResults.lean`: Explicit verification of all four solution
  families, Theorem 1 (`fixed_point_solution_pdl`, `fixed_point_solution_general`),
  step-by-step verification of the worked Example (`example_lambda1_isSolution`,
  `example_lambda1_isSynSolution`), and the 3-world non-vacuity witness
  (`nonvacuity_example_three_world`).
- `Papers/arxiv-2412.04012/Errata.lean`: Compiling counterexample theorems and standing-
  hypothesis non-vacuity witness for all four items in `## Formalization Notes`.

## Formalization Notes

This document records compiled mathematical discrepancies identified during the formalization of
Tim S. Lyon, *On Explicit Solutions to Fixed-Point Equations in Propositional Dynamic Logic*
(`arXiv:2412.04012v1`). Each discrepancy is accompanied by a compiling counterexample theorem
in `Papers/arxiv-2412.04012/Errata.lean` (proved under standard Lean axioms) and its sharp
repair in `Semantics.lean`, `Hierarchy.lean`, `Solutions.lean`, and `MainResults.lean`.

### 1. Biconditional definition (`body-logical-prelims.tex:13`)

- **Compiled text (`arXiv:2412.04012v1`)**: Section 2 defines
  $\phi \equiv \psi := (\psi \to \phi) \land (\psi \to \phi)$, repeating $\psi \to \phi$ in
  both conjuncts instead of $(\phi \to \psi) \land (\psi \to \phi)$.
- **Counterexample**: Under the literal definition (`Formula.iffLit`), $\top \equiv \bot$ is
  valid across all Kripke models even though $\top$ and $\bot$ are not semantically equivalent;
  see `Papers.arxiv_2412_04012.erratum1_iffLit_top_bot_valid`.
- **Formalization**: Define $\phi \equiv \psi := (\phi \to \psi) \land (\psi \to \phi)$
  (`Formula.iffSyn`), which coincides with semantic equivalence on variable-free formulae
  `L_PDL` (`Formula.valid_iffSyn_iff_semEquiv_of_isPDL`), and use `Formula.iffTrue` (built
  from exact PDL negation `[\phi?]\bot`) when variables occur.

### 2. Equivalence E10 in Figure 1 (`body-logical-prelims.tex:85`)

- **Compiled text (`arXiv:2412.04012v1`)**: Figure 1, item E10 lists
  $\langle \bot? \rangle \phi \equiv \phi$ as a valid equivalence in $\mathsf{PDL}$.
- **Counterexample**: Taking $\phi = \top \in \mathscr{L}_{\mathsf{PDL}}$ in any non-empty
  Kripke model, $M, w \models \top$ holds while $M, w \models \langle \bot? \rangle \top$
  fails because $R_{\bot?} = \emptyset$; see
  `Papers.arxiv_2412_04012.erratum2_E10_not_valid`.
- **Formalization**: Dualizing E5 ($[\top?]\phi \equiv \phi$) yields
  $\langle \top? \rangle \phi \equiv \phi$ (`equiv_E10_repaired`, `valid_E10_repaired_pdl`),
  while $\langle \bot? \rangle \phi \equiv \bot$ (`equiv_E10_bot`). E10 is not invoked in the
  proof of Theorem 1 or in the worked Example.

### 3. Negation bars in the explicit dual solutions $\lambda_3$ and $\lambda_4$ (`body-eq-solutions.tex:46,48`)

- **Compiled text (`arXiv:2412.04012v1`)**: Lines 46 and 48 display
  $$\lambda_3 = \left\langle \left(\overline{\phi_1}? ; \bigodot_{i=2}^n \alpha_i ; \overline{\phi_i}?\right)^* \right\rangle \bigvee_{j=1}^n \left\langle \overline{\phi_1}? ; \bigodot_{k=2}^j \alpha_k ; \overline{\phi_k}? \right\rangle \psi_j,$$
  $$\lambda_4 = \left\langle \left(\bigodot_{i=1}^n \alpha_i ; \overline{\phi_i}?\right)^* \right\rangle \bigvee_{j=1}^n \left\langle \bigodot_{k=1}^j \alpha_k ; \overline{\phi_k}? \right\rangle \psi_j$$
  with $\overline{\phi_i}?$ and unnegated $\psi_j$.
- **Counterexamples**: Both possible coordinate readings fail even for variable-free side
  formulae in $\mathscr{L}_{\mathsf{PDL}}$:
  1. In the coordinates $(\alpha_i, \phi_i, \psi_i)$ of Equation (3) (`body-eq-solutions.tex:32`),
     literal $\lambda_3$ fails on $\bot \land (\top \lor x) \in \Sigma_0^x$ and literal $\lambda_4$
     fails on $\langle a \rangle (\bot \land (\top \lor x)) \in \Sigma_1^x$; see
     `Papers.arxiv_2412_04012.erratum3_lambda3Lit_eq3_not_solution` and
     `Papers.arxiv_2412_04012.erratum3_lambda4Lit_eq3_not_solution`.
  2. In pre-negation coordinates (dualizing $\phi \in \Pi_k^x$ to $\overline{\phi} \in \Sigma_k^x$),
     literal $\lambda_3$ fails on $\overline{\bot \lor (\bot \land x)} \in \Sigma_0^x$ and
     literal $\lambda_4$ fails on $\overline{[a](\bot \lor (\bot \land x))} \in \Sigma_1^x$;
     see `Papers.arxiv_2412_04012.erratum3_lambda3Lit_preNeg_not_solution` and
     `Papers.arxiv_2412_04012.erratum3_lambda4Lit_preNeg_not_solution`.
- **Formalization**: In Equation (3) coordinates, replace $\overline{\phi_i}?$ with $\phi_i?$
  (`lambda3Repaired`, `lambda4Repaired`), which is syntactically identical to taking
  $\overline{\lambda_1}$ and $\overline{\lambda_2}$ in pre-negation coordinates
  (`negNNF_lambda1`, `negNNF_lambda2`). Verified in `lambda3Repaired_isSolution_sigmaEven` and
  `lambda4Repaired_isSolution_sigmaOdd`.

### 4. Interaction between extra variables $y \neq x$ and $\overline{y} := y$ (`body-logical-prelims.tex:13,79`; `body-eq-solutions.tex:3,14,40,42,55`)

- **Compiled text (`arXiv:2412.04012v1`)**: Section 2 defines $\overline{y} := y$ for every
  variable $y \in \mathsf{Var}$ and builds implication $\phi \to \psi := \overline{\phi} \lor \psi$
  and E7 ($\phi \lor \psi \equiv [\overline{\phi}?]\psi$) from $\overline{\cdot}$, while
  Section 3 defines $\Pi_0^x, \Pi_{2n+2}^x$ using side formulae $\phi, \psi \in \mathscr{L}_x$,
  which permits additional variables $y \in \mathsf{Var} \setminus \{x\}$.
- **Counterexamples**:
  1. E7 fails when $\phi = y \in \mathsf{Var}$ (`erratum4_E7_not_valid_with_var`).
  2. Under the syntactic biconditional $(\psi \to \phi(\psi)) \land (\phi(\psi) \to \psi)$ built
     from $\overline{\cdot}$ with $\overline{y} = y$, for any distinct variables $y \neq x$ the
     formula $\phi(x) = y \lor (y \land x)$ lies in $\Pi_0^x$, yet *no* formula
     $\psi \in \mathscr{L}_x$ makes $\psi \equiv_{\mathrm{syn}} \phi(\psi)$ valid
     (`erratum4_iffSyn_no_solution_with_extra_var`).
  3. Even under semantic equivalence, the literal formulae $\lambda_1$ and $\lambda_2$ using
     $\overline{\phi_i}?$ fail on $y \lor (\bot \land x) \in \Pi_0^x$ and
     $[a](y \lor (\bot \land x)) \in \Pi_1^x$
     (`erratum4_lambda1_not_solution_with_extra_var`,
     `erratum4_lambda2_not_solution_with_extra_var`).
- **Adjusted formulations (both proved in `MainResults.lean`)**:
  1. **Variable-free side formulae ($\mathrm{Var}(\phi) \subseteq \{x\}$)**: Restricting the
     side formulae and programs to $\mathscr{L}_{\mathsf{PDL}}$ (matching
     $\mathsf{PDL} \subseteq \mathscr{L}_{\mathsf{PDL}}$) makes $\overline{\cdot}$ exact
     semantic negation, validates E7 and `iffSyn`, and proves Theorem 1 with the exact printed
     $\lambda_1, \lambda_2$ and repaired $\lambda_3, \lambda_4$ (`fixed_point_solution_pdl`).
  2. **Arbitrary $\mathscr{L}_x$ side formulae (allowing extra variables $y \neq x$)**:
     Replacing $\overline{\phi_i}?$ in $\lambda_1, \lambda_2$ by the PDL-definable exact
     negation $([\phi_i?]\bot)? \in \mathscr{L}_x$ (`lambda1True`, `lambda2True`) and using
     semantic equivalence (equivalently `iffTrue`) proves Theorem 1 for the entire literal
     hierarchy $\Pi^x \cup \Sigma^x$ without restricting extra variables
     (`fixed_point_solution_general`).

Non-vacuity of the paper's standing assumptions for all four counterexamples simultaneously
(with countable `Prop`, `Var`, `Prog` instantiated by `ℕ`) is verified in
`Papers.arxiv_2412_04012.nonvacuity_errata_countable`.

## Source & Attribution

- **Title**: *On Explicit Solutions to Fixed-Point Equations in Propositional Dynamic Logic*
- **Author(s)**: Tim S. Lyon
- **Copyright**: Copyright © 2024 Tim S. Lyon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.04012 (`arXiv:2412.04012v1`); arXiv cs.LO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
