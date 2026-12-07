# Black Hole Zeckendorf Games (`arXiv:2409.10981`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

None. See `## Formalization Notes`.

## Source & Attribution

- **Title**: *Black Hole Zeckendorf Games*
- **Author(s)**: Caroline Cashman, Steven J. Miller, Jenna Shuffleton, Daeyoung Son
- **Copyright**: Copyright © 2025 Caroline Cashman, Steven J. Miller, Jenna Shuffleton, Daeyoung Son (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.10981 (`arXiv:2409.10981v3`, 2025-08-27 source `BlackHoleZeck8.27.25.tex`); arXiv math.NT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Foundations

This directory formalizes the mathematical definitions, lemmas, corollaries, theorems, and constructive game strategies of Cashman, Miller, Shuffleton, and Son, *Black Hole Zeckendorf Games* (`arXiv:2409.10981`, `BlackHoleZeck8.27.25.tex`) in Lean 4 inside `namespace Papers.arxiv_2409_10981`. Every declaration is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero open-conjecture hypotheses.

Impartial normal-play game graphs, `IsPPosition` / `IsNPosition`, well-foundedness, out-local finiteness, and remoteness are imported from `PaperLib.Combinatorics.ImpartialGame.Remoteness`, and the classical infinite-column Zeckendorf game (`Digraph.zeckendorfDigraph`, monovariants, confluence to `Digraph.zeckendorfBoard`, and the Baird-Smith–Epstein–Flint–Miller theorem) is imported from `PaperLib.Combinatorics.ImpartialGame.ZeckendorfGame`.

Following the paper's Fibonacci indexing $F_1 = 1, F_2 = 2, F_{k+1} = F_k + F_{k-1}$ (`Nat.fib (i + 2)` at 0-based column `i`), an $F_m$ Black Hole Zeckendorf game board is represented on `Fin (m - 1) → ℕ` (with `![a]`, `![a, b]`, `![a, b, c]`, and `![a, b, c, d]` for $m = 2, 3, 4, 5$), where any output token reaching index `m - 1` (weight `Nat.fib (m + 1)`) falls into the black hole and is removed via `colPiece`. An Empty Board $F_m$ Black Hole Zeckendorf game state is represented on `ℕ × (Fin (m - 1) → ℕ)` starting at `(n, 0)`, tracking the unplaced piece reserve alongside the active board. Non-negative integer inequalities of the form $\alpha \le \gamma - k$ in $\mathbb{Z}^{\ge 0}$ are stated on `ℕ` in guarded additive form `α + k ≤ γ`.

## Section-to-Module Mapping

| Paper Section | Lean Module | Formalized Content |
|:--- |:--- |:--- |
| §1 Background | `PaperLib.Combinatorics.ImpartialGame.ZeckendorfGame` | Classical Zeckendorf game `Digraph.zeckendorfDigraph`, weight/piece/quadratic-moment monovariants, finite termination, confluence to `Digraph.zeckendorfBoard`, and the Baird-Smith–Epstein–Flint–Miller theorem (`n ≠ 2`). |
| §2 Rules & §3 ($F_1$) | `Papers/arxiv_2409_10981/Defs.lean` | Board embeddings `toFinsupp` / `truncateFinsupp`, `colPiece`, `boardWeight`, `BlackHoleMove`, `blackHoleDigraph`, move characterizations for $m = 1, 2, 3, 4$ (Figure 2), weight monovariant, modular invariance, well-foundedness, confluence to `Digraph.zeckendorfBoard (boardWeight m s₀ % Nat.fib (m + 1))`, and terminal board classifications for $m = 2, 3, 4$. |
| §2 Empty Board & §3 ($F_2$) | `Papers/arxiv_2409_10981/EmptyBoard.lean` | Two-phase `EmptyBoardMove` and `emptyBoardDigraph`, Empty Board playability and terminal Zeckendorf decomposition modulo `Nat.fib (m + 1)`, constructive `Player2Strategy` / `Player1Strategy` structures, placement-forcing `CanForcePlacement` / `Player1ForcesBoard` / `Player2ForcesBoard` and compatibility, and complete constructive classifications of the $F_2$ Black Hole and Empty Board $F_2$ games. |
| §4 ($F_3$ Black Hole & Empty Board) | `Papers/arxiv_2409_10981/F3BlackHole.lean` | Single-column P/N setups (Theorems 4.1–4.2, Corollary 4.3), general mod-3 P/N classification `a % 3 + b % 3 ≤ 1` and constructive strategies (Theorems 4.4–4.6), Tweedledum–Tweedledee Empty Board $F_3$ placement forcing modulo 9 (Theorem 4.7), and complete Empty Board $F_3$ winning classification and constructive strategies for Player 1 (`n % 9 ∈ {1, 2, 3, 6, 8}`) and Player 2 (`n % 9 ∈ {0, 4, 5, 7}`) (Theorem 4.8). |
| §5.1, Lemma 5.5 & Appendices A–C | `Papers/arxiv_2409_10981/F4SingleColumn.lean` | Single-column $F_4$ classifications for `![a, 0, 0]` (`a ≠ 2`, Theorem 5.1 & Appendix A) and `![0, 0, c]` (`c ∉ {0, 1, 5}`, Theorem 5.3 & Appendix B), Corollaries 5.2 & 5.4, and non-constructive Lemma 5.5 (`![3 * α + k₁, 1, 4 * γ + k₃]` for `1 ≤ k₁ ≤ 2`, Figure 3 & Appendix C). |
| §5.2 (Part 1, Figs. 4–5) | `Papers/arxiv_2409_10981/F4MidGame.lean` | Strong-induction proof for `![3 * α, 0, 4 * γ]` (`γ ≤ α`, Lemma 5.7 & Figure 4), Corollaries 5.8–5.10, `![3 * α, 1, 4 * γ + k₃]` for `α + 2 ≤ γ` and diagonal `![3 * α, 1, 4 * α]` (Lemma 5.11, Corollary 5.12 & Figure 5), and complete P/N classification of `![3 * α, 1, 4 * γ + k₃]` (Theorem 5.13). |
| §5.2 (Part 2) & Figure 1 | `Papers/arxiv_2409_10981/F4General.lean` | Lemma 5.14, constructive P-position strategies on `![3 * α + k₁, 0, 4 * γ + k₃]` (Theorem 5.15), constructive `b = 1` opening moves (Lemma 5.16), constructive N-position strategies on `![3 * α + k₁, 0, 4 * γ + k₃]` (Theorem 5.17), the complete 12-cell Figure 1 characterization `F4BZeroPTable`, and explicit computable `Player2Strategy` / `Player1Strategy` certificates. |
| §5.3 Placement & §6 ($F_5$) | `Papers/arxiv_2409_10981/F4Placement.lean` | Empty Board $F_4$ Tweedledum–Tweedledee placement forcing modulo 4 and non-singleton forcing at `n % 4 = 3` (Theorem 5.18), plus the Section 6 $F_5$ (`m = 5`, black hole at `8`) move characterization and 6-ply convergent branching game tree for `9 ≤ n` versus forced play at `n = 8`. |
| §5.3 Main Theorem | `Papers/arxiv_2409_10981/F4EmptyBoard.lean` | Complete Empty Board $F_4$ winning classification modulo 16 with sporadic exceptions `{2, 32}` and `{17, 47}` (Theorem 5.19), explicit computable `Player2Strategy` and `Player1Strategy` witnesses on `emptyBoardDigraph 4`, and concrete non-vacuity checks. |
| Top-level export | `Papers/arxiv_2409_10981.lean` | Re-exports all modules of the formalization. |
