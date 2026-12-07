# Formalization of *A Remark on the Expressivity of Asynchronous TeamLTL and HyperLTL* (`arXiv:2406.04833`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Juha Kontinen, Max Sandström, and Jonni Virtema,
*A Remark on the Expressivity of Asynchronous TeamLTL and HyperLTL* (`arXiv:2406.04833`),
proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
including self-contained proofs of the two normal-form theorems from `[KontinenSV23]` used in the
main proofs.

## Source & Attribution

- **Title**: *A Remark on the Expressivity of Asynchronous TeamLTL and HyperLTL*
- **Author(s)**: Juha Kontinen, Max Sandström, Jonni Virtema
- **Copyright**: Copyright © 2024 Juha Kontinen, Max Sandström, Jonni Virtema (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.04833 (`arXiv:2406.04833v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- `Papers/arxiv_2406_04833.lean`: public umbrella importing all four modules.
- `Papers/arxiv_2406_04833/Defs.lean`: traces (`Cslib.ωSequence (Set AP)`), teams, asynchronous
  shifts `T[f, ∞]`, strict ordering `f' < f`, `TeamLTL` syntax and lax semantics, single-trace
  `LTL` semantics and NNF dualization, `HyperLTL` syntax and semantics, syntactic fragments
  (`∀*HyperLTL`, `∀HyperLTL`, `QHyperLTL`, `TeamLTL`, `TeamLTL(⋎)`, `left-dc-TeamLTL(~)`),
  generic positive and full Boolean closures (`PosBoolClosure`, `BoolClosure`), and semantic
  expressivity relations (`LogicLe`, `LogicEquiv`).
- `Papers/arxiv_2406_04833/TeamLTLNormalForms.lean`: Proposition 1 (flatness and downward
  closure) together with unconditional proofs of `⋎`-disjunctive normal form for `TeamLTL(⋎)`
  and quasi-flat normal form for `left-dc-TeamLTL(~)`.
- `Papers/arxiv_2406_04833/HyperLTLBooleanClosure.lean`: generic DNF for `PosBoolClosure` and
  `BoolClosure`, capture-avoiding renaming and prenex pullout, Propositions 2 and 3 (both closed
  sentence and nonempty-team formulations), and counterexamples for open formulae over empty
  teams.
- `Papers/arxiv_2406_04833/Expressivity.lean`: Remark 2 (hyperification and back-translation),
  Theorem 1, Corollary 1, the strict-separation remark (`∀HyperLTL < PBC(∀HyperLTL)`), Theorem 2,
  and a non-degenerate intended-domain non-vacuity witness on `AP = Fin 2`, `V = ℕ`.

## Source Correspondence

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2406_04833.*`) |
| :--- | :--- |
| Definition (`TeamLTL`, `main.tex:906-959`) | `TeamLTLFormula`, `TeamLTLFormula.sat`, `teamShift`, `StrictBefore` |
| Definability of `⋎` in `TeamLTL(~)` (`main.tex:961-966`) | `TeamLTLFormula.sat_boolOr_iff_boolNeg_and` |
| Proposition 1 (`main.tex:980-985`) | `TeamLTLFormula.proposition_one_flatness_downwardClosure`, `TeamLTLFormula.isFlat_of_isLTL`, `TeamLTLFormula.isDownwardClosed_of_isTeamLTLBoolOr`, `TeamLTLFormula.not_all_isFlat_teamLTLBoolOr` |
| `⋎`-DNF for `TeamLTL(⋎)` (`main.tex:992-998`) | `TeamLTLFormula.exists_boolOrDNF_of_isTeamLTLBoolOr` |
| Quasi-flat normal form (`main.tex:1000-1011`) | `TeamLTLFormula.exists_quasiFlatNF_of_isLeftDC`, `TeamLTLFormula.exists_quasiFlatFormula_of_isLeftDC` |
| Definition (`Syntax & Semantics of HyperLTL`, `main.tex:1017-1097`) | `HyperLTLQF`, `HyperLTL`, `TraceAssign`, `HyperLTLQF.sat`, `HyperLTL.sat`, `HyperLTL.satSentence` |
| Definition (`Universal Fragments`, `main.tex:1099-1107`) | `HyperLTL.IsUniversal`, `HyperLTL.IsOneVar`, `HyperLTL.IsOneVarUniversal` |
| Definition (`(Positive) Boolean Closure`, `main.tex:1109-1139`) | `PosBoolClosure`, `BoolClosure`, `PosBoolClosure.exists_dnf`, `BoolClosure.exists_dnf` |
| Proposition 2 (`prop:pbcforallhyltl=hyltl`, `main.tex:1168-1215`) | `HyperLTL.pbc_forallStarHyperLTL_equiv_sentences`, `HyperLTL.pbc_forallStarHyperLTL_equiv_nonempty`, `HyperLTL.not_pbc_forallStarHyperLTL_le_open_emptyTeam` |
| Remark 1 (`rem:neghyltl`, `main.tex:1221-1231`) | `HyperLTL.dual`, `HyperLTL.sat_dual` |
| Proposition 3 (`main.tex:1269-1271`) | `HyperLTL.bc_hyperLTL_equiv_sentences`, `HyperLTL.bc_hyperLTL_equiv_nonempty`, `HyperLTL.not_bc_hyperLTL_le_open_emptyTeam` |
| Remark 2 (`rem:hyperified`, `main.tex:1306-1318`) | `hyperify`, `toLTL`, `sat_hyperify`, `sat_toLTL` |
| Theorem 1 (`thm:teamltl=pbcovuhyltl`, `main.tex:1343-1453`) | `teamLTLBoolOr_equiv_pbc_oneVarForallHyperLTL` |
| Corollary 1 (`cor:teamltl(clor)leqUhyltl`, `main.tex:1460-1462`) | `teamLTLBoolOr_le_forallStarHyperLTL` |
| Strict separation remark (`main.tex:1473-1484`) | `oneVarForallHyperLTL_equiv_teamLTL`, `oneVarForallHyperLTL_flat`, `oneVarForallHyperLTL_strictly_lt_pbc` |
| Theorem 2 (`thm:teamltlsim=bcovuhyltl`, `main.tex:1486-1641`) | `leftDCTeamLTLBoolNeg_equiv_bc_oneVarHyperLTL`, `bc_oneVarHyperLTL_equiv_bc_oneVarForallHyperLTL`, `theorem_two_leftDC_equiv_bc_oneVar_and_bc_oneVarForall` |

## Formalization Notes

1. **Open formulae and empty teams in Propositions 2 and 3 (`main.tex:1168-1215, 1269-1271`)**:
   In `arXiv:2406.04833`, teams are arbitrary sets of traces (including `T = ∅`, used explicitly in
   the `Until` clause at `main.tex:945` and in Section 3 at `main.tex:1337`), while the proof of
   Proposition 2 (`main.tex:1175-1198`) considers open `HyperLTL` formulae with a trace assignment
   `Π` and asserts at `main.tex:1193` that *"redundant quantifiers do not effect evaluation"*.
   Over `T = ∅`, adding a vacuous universal quantifier turns a false open formula into a true one
   (and an existential quantifier turns a true one into a false one). Consequently, the formula
   `(∀π. a_π) ∧ a_π ∈ PBC(∀*HyperLTL) ⊆ BC(HyperLTL)` is not equivalent to any `HyperLTL` formula
   over all `(T, Π)` pairs when `T = ∅` is permitted:
   - `Papers.arxiv_2406_04833.HyperLTL.not_pbc_forallStarHyperLTL_le_open_emptyTeam`
   - `Papers.arxiv_2406_04833.HyperLTL.not_bc_hyperLTL_le_open_emptyTeam`

   Both natural formulations hold unconditionally (for infinite variable sets `[Infinite V]`):
   - **Closed sentences over all teams (including `T = ∅`)**: every closed `HyperLTL` sentence
     contains at least one trace quantifier (since quantifier-free formulae contain at least one
     indexed proposition `a_π`), so selecting the outermost quantifier order carefully preserves
     truth on `T = ∅` as well as on nonempty teams (`HyperLTL.pbc_forallStarHyperLTL_equiv_sentences`
     and `HyperLTL.bc_hyperLTL_equiv_sentences`). This is the exact version used to derive
     Corollary 1 over all teams.
   - **Arbitrary (possibly open) formulae over nonempty teams (`T.Nonempty`)**: redundant
     quantifiers indeed preserve evaluation on nonempty teams, giving full equivalence for open
     formulae (`HyperLTL.pbc_forallStarHyperLTL_equiv_nonempty` and
     `HyperLTL.bc_hyperLTL_equiv_nonempty`).

2. **Normal forms from `[KontinenSV23]` (`main.tex:992-1012`)**:
   Both the `⋎`-disjunctive normal form for `TeamLTL^l(⋎)` (`[KontinenSV23, Theorem 10]`) and the
   quasi-flat normal form for `left-dc-TeamLTL^l(~)` are proved from first principles in
   `TeamLTLNormalForms.lean` under standard Lean axioms, using the canonical maximal
   strictly-preceding time-evaluation function `maximalBefore`.

3. **Standing variable-supply and proposition assumptions**:
   Results involving fresh variable renaming (Propositions 2 and 3, Corollary 1) assume an infinite
   set of trace variables `[Infinite V]`, matching the standard `HyperLTL` convention (`main.tex:1019`,
   `1205`). Results requiring only a single trace variable (Theorems 1 and 2) assume `[Nonempty V]`,
   and negative separation/non-flatness witnesses assume `[Nonempty AP]` so that formulae exist.
   All definitions and theorems are universe-polymorphic in `AP` and `V`.
