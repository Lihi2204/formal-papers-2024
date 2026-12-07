# Elementary Proofs of the Diameter Bounds for the Power Graphs (`arXiv:2411.05429v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Marco Barbieri and Kamilla Rekvényi, *Elementary proofs of the diameter bounds for the power graphs* (`arXiv:2411.05429v1`).

## Formalization Notes

All main statements (Theorem 1, Remark 3, and Corollary 2) in Marco Barbieri and Kamilla Rekvényi, *Elementary proofs of the diameter bounds for the power graphs* (`arXiv:2411.05429v1`, `main.tex`), hold unconditionally and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Below are four localized discrepancies in an introduction sharpness example and three intermediate proof steps of Section 3 (Corollary 2), each accompanied by a compiling Lean counterexample and a repaired formal proof.

### 1. Diameter of the Direct Product $C_{pr} \times C_{p^2}$ (`main.tex:85`)

- **Compiled statement (`main.tex:85`)**: *"Indeed, for two distinct primes $p$ and $r$, the complement of the power graph and of the enhanced power graph of $C_{pr} \times C_{p^2}$ have diameter $3$ (see [MDW, Lemma 2.6 and Lemma 3.3])."*
- **Note**: At $p = 2, r = 3$, the group $C_{pr} \times C_{p^2} \cong C_6 \times C_4$ has extended and integer diameter **`2`** (not `3`) on both non-isolated complements. Specifically, every element `(a, b) ∈ ZMod 6 × ZMod 4` with `a` even and `b = 0` is isolated in `(Group.enhancedPowerGraph _)ᶜ`, while the two hubs `(0, 1)` and `(3, 0)` dominate all remaining vertices in at most two steps.
- **Lean counterexample & sharpness replacement**:
  - `Papers.arxiv_2411_05429.ediam_nonIsolatedEnhancedPowerGraphCompl_c6_prod_c4` (`= 2`) and `Papers.arxiv_2411_05429.ediam_nonIsolatedPowerGraphCompl_c6_prod_c4` (`= 2`) in [Papers/arxiv_2411_05429/SharpnessWitnesses.lean](Papers/arxiv_2411_05429/SharpnessWitnesses.lean).
  - Sharpness of the diameter-`3` upper bound for both main theorems holds via `ediam_nonIsolatedPowerGraphCompl_zmod_twelve` (`Multiplicative (ZMod 12)`) and `ediam_nonIsolatedEnhancedPowerGraphCompl_semidirect_c6_c4` ($C_6 \rtimes_{-1} C_4$, `SemidirectProductC6C4`).

### 2. Maximal-Order Element Isolation in Cyclic Composite-Order Groups (`main.tex:117`)

- **Compiled step (`main.tex:117`)**: The proof of Corollary 2 assumes that a maximal-order element `g` lies in the unique non-isolated connected component of `(Group.powerGraph G)ᶜ`, deriving a contradiction when some power `g^ℓ` lies in a component not containing `g`.
- **Note**: When `G` is cyclic of composite order (e.g., `G = Multiplicative (ZMod 6)`), every generator `g` of order `6` is **isolated** in `(Group.powerGraph G)ᶜ`, whereas `g^2` is nontrivial, non-isolated (adjacent to `g^3`), and unreachable from `g`.
- **Counterexample and formalization**:
  - `Papers.arxiv_2411_05429.counterexample_cor_proof_cyclic_max_isolated` in [Papers/arxiv_2411_05429/ProofStepCounterexamples.lean](Papers/arxiv_2411_05429/ProofStepCounterexamples.lean).
  - Cyclic groups of composite order are proved directly via prime-factorization walk constructions in `Papers.arxiv_2411_05429.edist_powerGraph_compl_le_three_of_isCyclic` ([Papers/arxiv_2411_05429/PowerGraphFiltration.lean](Papers/arxiv_2411_05429/PowerGraphFiltration.lean)).

### 3. Sylow-Subgroup Deduction in Non-Cyclic Groups (`main.tex:117`)

- **Compiled step (`main.tex:117`)**: From the hypothesis that `g^ℓ` is a power of every `h ∈ G \ ⟨g⟩` and two distinct primes `p, r` divide `|G|`, the text infers that `g^ℓ` is a power of both a `p`-element and an `r`-element, forcing `g^ℓ = 1`.
- **Note**: Even for non-cyclic `G` whose order is divisible by two distinct primes, every element of prime order `r` may belong to `⟨g⟩`. On `G = QuaternionGroup 2 × Multiplicative (ZMod 3)` (`|G| = 24`), `g = (xa 0, 1)` has maximal order `12` and is non-isolated, and `g^6 = (a 2, 1)` lies in `⟨h⟩` for every `h ∉ ⟨g⟩`, yet `g^6 ≠ 1` and `g^6` is non-isolated (adjacent to `(1, ofAdd 1)`).
- **Counterexample and formalization**:
  - `Papers.arxiv_2411_05429.counterexample_cor_proof_sylow_step` in [Papers/arxiv_2411_05429/ProofStepCounterexamples.lean](Papers/arxiv_2411_05429/ProofStepCounterexamples.lean).
  - `Papers.arxiv_2411_05429.edist_powerGraph_compl_le_three_of_not_isCyclic` in [Papers/arxiv_2411_05429/PowerGraphDiameter.lean](Papers/arxiv_2411_05429/PowerGraphDiameter.lean) replaces this inference with a $p$-part/$p'$-part decomposition (`pPart_decomposition`), showing `u` has prime-power order $p^e$ while $\langle g \rangle$ cannot be a $p$-group once `u` is non-isolated in `(Group.powerGraph G)ᶜ`, and explicitly constructing a path of length at most `3`.

### 4. One-Sided Non-Containment in the Diameter-`4` Chord Step (`main.tex:120–123`)

- **Compiled step (`main.tex:120–123`)**: Given a path `g^a ~ x ~ y ~ z ~ g^b` in `(Group.powerGraph G)ᶜ`, from `g^a ∉ ⟨x⟩`, `g^b ∉ ⟨z⟩`, and `x ∈ ⟨z⟩` (after swapping `(a, x)` with `(b, z)` if `z ∈ ⟨x⟩`), the text deduces `g^b ∉ ⟨x⟩` and concludes that `g^b` and `x` are adjacent without checking `x ∉ ⟨g^b⟩`.
- **Note**: While no minimal-distance path of length `4` exists in `(Group.powerGraph G)ᶜ` (since `Corollary 2` holds), the local implication `(g^b ∉ ⟨z⟩ ∧ x ∈ ⟨z⟩ ∧ g^b ∉ ⟨x⟩) → Adj g^b x` fails. In `(Group.powerGraph (Multiplicative (ZMod 36)))ᶜ`, the five vertices `(g^12, g^18, g^4, g^3, g^2)` form an induced chordless path `P_5` satisfying `g^12 ∉ ⟨g^18⟩`, `g^2 ∉ ⟨g^3⟩`, `g^18 ∈ ⟨g^3⟩`, and `g^2 ∉ ⟨g^18⟩`, yet `g^18 ∈ ⟨g^2⟩` so `g^2` and `g^18` are non-adjacent (and `g^12, g^2` have distance `2` via `g^9`).
- **Counterexample and formalization**:
  - `Papers.arxiv_2411_05429.counterexample_cor_proof_chord_step` and `Papers.arxiv_2411_05429.edist_chordStep_endpoints` in [Papers/arxiv_2411_05429/ProofStepCounterexamples.lean](Papers/arxiv_2411_05429/ProofStepCounterexamples.lean).
  - `Papers.arxiv_2411_05429.edist_powerGraph_compl_le_three_of_not_isCyclic` in [Papers/arxiv_2411_05429/PowerGraphDiameter.lean](Papers/arxiv_2411_05429/PowerGraphDiameter.lean) establishes the diameter bound `≤ 3` constructively without invoking this local step.

## Source & Attribution

- **Title**: *Elementary proofs of the diameter bounds for the power graphs*
- **Author(s)**: Marco Barbieri, Kamilla Rekvényi
- **Copyright**: Copyright © 2024 Marco Barbieri, Kamilla Rekvényi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.05429 (`arXiv:2411.05429`); arXiv math.GR (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled TeX scope**: All compiled definitions, remarks, theorems, corollaries, and proofs in `main.tex` (`arXiv:2411.05429v1`, lines 1–126 and 217–219; lines 127–214 are enclosed in `\begin{comment}...\end{comment}` and are not part of the compiled document).
- **Discrepancies**: While both main results (Theorem 1 and Corollary 2) hold unconditionally as stated, `main.tex:85` (`C_{pr} \times C_{p^2}` having diameter `3` for all distinct primes `p, r`) fails at `p = 2, r = 3` (`C_6 × C_4` has diameter `2`), and three localized proof steps in Section 3 (`main.tex:117–123`) require case separation / refinement. All four points are documented with compiling Lean counterexamples and repaired proofs in `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| [Papers/arxiv_2411_05429.lean](Papers/arxiv_2411_05429/) | Top-level module re-exporting the formalization |
| [Papers/arxiv_2411_05429/EnhancedPowerDiameter.lean](Papers/arxiv_2411_05429/EnhancedPowerDiameter.lean) | Section 2 & Theorem 1: maximal-order independent set, maximal cyclic subgroup argument, `ediam ≤ 3`, `diam ≤ 3`, `Preconnected`, `Connected ↔ ¬ IsCyclic G`, and `Equiv.Perm (Fin 3)` witness |
| [Papers/arxiv_2411_05429/PowerGraphFiltration.lean](Papers/arxiv_2411_05429/PowerGraphFiltration.lean) | Isometric bridge to `(Group.powerGraph G)ᶜ`, Remark 3 subgroup filtration `cyclicPrimePowerSubgroup`, completeness of `powerGraph C` for cyclic `p`-groups + Footnote 3 converse, and cyclic composite-order bound `edist ≤ 3` |
| [Papers/arxiv_2411_05429/PowerGraphDiameter.lean](Papers/arxiv_2411_05429/PowerGraphDiameter.lean) | Section 3 non-cyclic `p`-part/Bézout analysis & Corollary 2: `ediam ≤ 3`, `diam ≤ 3`, `Preconnected`, `Connected ↔ ¬ (IsCyclic G ∧ ∃ p, p.Prime ∧ IsPGroup p G)`, and `Multiplicative (ZMod 6)` witness |
| [Papers/arxiv_2411_05429/SharpnessWitnesses.lean](Papers/arxiv_2411_05429/SharpnessWitnesses.lean) | Diameter-`3` sharpness witnesses (`Multiplicative (ZMod 12)` and `SemidirectProductC6C4`) and the diameter-`2` counterexample on `Multiplicative (ZMod 6) × Multiplicative (ZMod 4)` |
| [Papers/arxiv_2411_05429/ProofStepCounterexamples.lean](Papers/arxiv_2411_05429/ProofStepCounterexamples.lean) | Counterexamples on `Multiplicative (ZMod 6)`, `QuaternionGroup 2 × Multiplicative (ZMod 3)`, and `Multiplicative (ZMod 36)` for localized proof steps in `main.tex:117–123` |
| [PaperLib/GroupTheory/PowerGraph/Clique.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/GroupTheory/PowerGraph/Clique.lean) | Shared library module formalizing Cameron's Proposition 2.4 (`[Cam22]`): cliques of `Group.enhancedPowerGraph G` generate cyclic subgroups, maximal-clique / maximal-independent-set bijections with `Group.maximalCyclicSubgroups G`, and maximum independent set from maximal-order elements |

## Source Correspondence

| Compiled Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2411_05429.*` / `Group.*`) |
|:--- |:--- |
| Cameron Prop. 2.4 (`main.tex:92`) | `Group.isCyclic_closure_of_isClique_enhancedPowerGraph`, `Group.maximalIndepSetEnhancedPowerGraphComplEquiv`, `Group.isMaximumIndepSet_enhancedPowerGraph_compl_zpowers_of_max_orderOf` |
| Theorem 1 (`main.tex:73–75`) | `ediam_nonIsolatedEnhancedPowerGraphCompl_le_three`, `diam_nonIsolatedEnhancedPowerGraphCompl_le_three`, `preconnected_nonIsolatedEnhancedPowerGraphCompl`, `connected_nonIsolatedEnhancedPowerGraphCompl_iff`, `reachable_and_edist_le_three_enhancedPowerGraph_compl` |
| Diameter-`3` sharpness (`main.tex:85`) | `ediam_nonIsolatedPowerGraphCompl_zmod_twelve`, `ediam_nonIsolatedEnhancedPowerGraphCompl_semidirect_c6_c4` (plus `ediam_nonIsolatedEnhancedPowerGraphCompl_c6_prod_c4` and `ediam_nonIsolatedPowerGraphCompl_c6_prod_c4` for the `C_6 × C_4` discrepancy) |
| Remark 3 & Footnote 3 (`main.tex:108–112`) | `cyclicPrimePowerSubgroup`, `cyclicPrimePowerSubgroup_antitone`, `eq_cyclicPrimePowerSubgroup_of_subgroup`, `subgroup_le_total_of_isCyclic_prime_pow`, `powerGraph_eq_top_of_isCyclic_card_prime_pow`, `powerGraph_compl_eq_bot_of_isCyclic_card_prime_pow`, `powerGraph_zmod_prime_pow_eq_top`, `powerGraph_eq_top_iff_isCyclic_prime_pow` |
| Corollary 2 (`main.tex:77–79`) | `ediam_nonIsolatedPowerGraphCompl_le_three`, `diam_nonIsolatedPowerGraphCompl_le_three`, `preconnected_nonIsolatedPowerGraphCompl`, `connected_nonIsolatedPowerGraphCompl_iff`, `reachable_and_edist_le_three_powerGraph_compl` |
