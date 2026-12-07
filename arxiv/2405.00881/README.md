# Bijective and Automated Approaches to Abel Sums

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization (under standard Lean axioms: `propext`, `Classical.choice`, `Quot.sound`) of *Bijective and Automated Approaches to Abel Sums* by Gil Kalai and Doron Zeilberger (`arXiv:2405.00881v1` / `arXiv:2405.00881v1`, May 1, 2024).

## Formalization Notes

All main algebraic and enumerative identities in Gil Kalai and Doron Zeilberger, *Bijective and Automated Approaches to Abel Sums* (`arXiv:2405.00881v1`, version `arXiv:2405.00881v1`, dated May 1, 2024), hold as stated. Below we record four minor statement and proof-step discrepancies in the prose and intermediate bijection formulas of Part I (`main.tex`), together with their compiling finite counterexamples and amended formulations in `Papers.arxiv_2405_00881.BijectiveIdentities`.

---

### 1. Surjection Characterization of Stirling Numbers of the Second Kind (`main.tex`, line 61, `arXiv:2405.00881v1`)

- **Source text**: Following Equation (1), line 61 states: *"Here, $S(n,k)$ are the Stirling numbers of the second kind, and $k!\,S(n,k)$ is the number of maps from a set of size $k$ onto a set of size $n$. (This property can serve as the definition of these numbers.)"*
- **Note**: Under the standard definition of the Stirling numbers of the second kind $S(n, k)$ (`Nat.stirlingSecond n k`), $k!\,S(n, k)$ counts surjective maps from a domain of size $n$ onto a codomain of size $k$ (rather than from size $k$ onto size $n$). Substituting the swapped count into the right-hand side of Equation (1) at $n = 1, p = 1$ yields $0$ (since there are no surjections from a set of size $1 - k$ onto a set of size $2 - k$ for $k \in \{0, 1\}$), whereas the left-hand side of Equation (1) evaluates to $1$.
- **Counterexample and amended statement**:
  - Counterexample: `Papers.arxiv_2405_00881.disproof_swapped_stirling_surjection_def`.
  - Repaired characterization and main identity: `Papers.arxiv_2405_00881.card_surjective_fin` ($r!\,S(m, r)$ counts surjections $\mathrm{Fin}\,m \twoheadrightarrow \mathrm{Fin}\,r$) and `Papers.arxiv_2405_00881.kalai_abel_stirling_identity` (Equation (1) with standard `Nat.stirlingSecond`).

---

### 2. Preimage Formula for $C$ in Equation (5) (`main.tex`, line 110, `arXiv:2405.00881v1`)

- **Source text**: Given a pair $(A, B)$ satisfying Equation (3) ($A \cup B = [n]$, $A \cap B = \emptyset$, $f(A) \subseteq A$, $f(B) \subseteq B$), Equation (5) on line 110 defines the forward image $(C, D)$ satisfying Equation (4) by
  $$D = f(f(\cdots(f(B))\cdots)) \quad \text{and} \quad C = f^{-1}(f^{-1}(\cdots(f^{-1}(A))\cdots)).$$
- **Note**: Whenever $(A, B)$ satisfies Equation (3), complementary forward invariance forces $f^{-1}(A) = A$ identically (`preimage_eq_self_of_isInvariantSplit`), so iterating $S \mapsto f^{-1}(S)$ on $A$ leaves $A$ unchanged and omits the non-periodic transient elements of $B \setminus f^n(B)$. For $n = 2$, $f : \{0, 1\} \to \{0, 1\}$ given by $f(0) = 1, f(1) = 1$, and $(A, B) = (\emptyset, \{0, 1\})$, all preimage iterates of $A$ equal $\emptyset$ while $D = f^2(B) = \{1\}$, failing $C \cup D = \{0, 1\}$ in Equation (4). In the forward bijection one takes $D = f^n(B)$ and $C = [n] \setminus D$, whereas iterated preimages $A = f^{-n}(C)$ define the inverse map from $(C, D)$ back to $(A, B)$.
- **Counterexample and amended statement**:
  - Counterexamples: `Papers.arxiv_2405_00881.preimage_eq_self_of_isInvariantSplit`, `Papers.arxiv_2405_00881.iterate_preimage_eq_self_of_isInvariantSplit`, and `Papers.arxiv_2405_00881.disproof_literal_eq5_and_line115`.
  - Repaired equivalence: `Papers.arxiv_2405_00881.splitEquiv` and `Papers.arxiv_2405_00881.card_invariantSplit_eq_card_cycleCoreSplit`.

---

### 3. Set-Builder Reformulation of $(D, C)$ (`main.tex`, line 115, `arXiv:2405.00881v1`)

- **Source text**: Line 115 paraphrases Equation (5) as
  $$D = \{d \in [n] : d = f^k(a) \text{ for some } a \in B \text{ and } k \ge 0\}, \qquad C = \{c \in [n] : f^k(c) \in B \text{ for some } k \ge 0\}.$$
- **Note**: Quantifying existentially over $k \ge 0$ (in particular allowing $k = 0$) makes the first set equal to $\bigcup_{k \ge 0} f^k(B) = B$ rather than the eventual image $\bigcap_{k \ge 0} f^k(B) = f^n(B)$, and the second expression describes the basin $\bigcup_{k \ge 0} f^{-k}(B) = B$ (which, with $D$ in place of $B$, recovers $B$ in the inverse map rather than $C$). On $n = 2$ with $f \equiv 1$ and $(A, B) = (\emptyset, \{0, 1\})$, the first set equals $\{0, 1\}$, whose image under $f$ is $\{1\} \neq \{0, 1\}$.
- **Counterexample and amended statement**:
  - Counterexample: `Papers.arxiv_2405_00881.disproof_literal_eq5_and_line115`.
  - Repaired characterization: `Papers.arxiv_2405_00881.splitEquiv` and `Papers.arxiv_2405_00881.iterate_mem_iff_exists_iterate_mem`.

---

### 4. Augmented Iteration for $f : [n + p] \to [n]$ when $p > 0$ (`main.tex`, lines 134–135, `arXiv:2405.00881v1`)

- **Source text**: Lines 134–135 state that for every $f : [n + p] \to [n]$, *"there is a bijection between pairs $(A, B)$ satisfying equation $(6)$ and pairs $(C, D)$ satisfying equation $(7)$ and the bijection is given again by $(5)$."*
- **Note**: While the fiberwise equinumerosity and existence of a natural bijection hold for every $f : [n + p] \to [n]$, when $p \ge 1$ iterating the unaugmented map $S \mapsto f(S)$ on $B$ need not preserve images of the extra elements $[n + 1, n + p]$ required by Equation (7) ($f(D \cup [n + 1, n + p]) = D$). For $n = 2, p = 1$ with $f(0) = 1, f(1) = 1, f(2) = 0$ and $(A, B) = (\emptyset, \{0, 1\})$, iterating $S \mapsto f(S)$ stabilizes at $\{1\}$, whereas $f(\{1\} \cup \{2\}) = \{0, 1\} \neq \{1\}$. Iterating the augmented operator $S \mapsto f(S \cup [n + 1, n + p])$ $n$ times (`augImage f`) yields $D = \{0, 1\}$ and gives an exact bijection for all $n, p \ge 0$ that reduces to $S \mapsto f(S)$ at $p = 0$.
- **Counterexample and amended statement**:
  - Counterexample: `Papers.arxiv_2405_00881.disproof_unaugmented_iter_eq7_of_pos_p`.
  - Repaired equivalence: `Papers.arxiv_2405_00881.augImage`, `Papers.arxiv_2405_00881.extendedSplitEquiv`, and `Papers.arxiv_2405_00881.card_extendedInvariantSplit_eq_card_extendedSurjSplit`.

## Source & Attribution

- **Title**: *Bijective and Automated Approaches to Abel Sums*
- **Author(s)**: Gil Kalai, Doron Zeilberger
- **Copyright**: Copyright © 2024 Gil Kalai, Doron Zeilberger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.00881 (`arXiv:2405.00881v1`, `arXiv:2405.00881v1`, dated May 1, 2024); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Highlights

Every identity, bijection, recurrence, differential-recurrence equation, and existence principle in both parts of `arXiv:2405.00881v1` is formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or unproven assumptions:

1. **Part I — Foata-style bijective proofs and Hurwitz-type weighted generalizations**:
   - Combinatorial split predicates for Equations (3), (4), (6), and (7) on `Fin n` and `Fin (n + p)`, together with explicit fiberwise equivalences `splitEquiv` and `extendedSplitEquiv` for every map $f : [n] \to [n]$ and $f : [n + p] \to [n]$.
   - Stratified triple enumerations proving **Kalai's Abel–Stirling identity** (Equation (1), `kalai_abel_stirling_identity`) and **Cauchy's identity** (Equation (2), `cauchy_abel_identity`) for all $n, p \in \mathbb{N}$.
   - **Hurwitz-type vertex-weighted generalizations** over arbitrary commutative semirings (`hurwitz_weighted_cauchy_identity` and `hurwitz_weighted_stirling_identity`).
   - Explicit finite counterexamples and repaired bijection formulas for four minor Part I prose/formula discrepancies (see `## Formalization Notes`).

2. **Part II — Ekhad–Majewicz WZ proof, Sister Celine's method, and Majewicz's Abel–Celine recurrences**:
   - Complete **Ekhad–Majewicz WZ proof of Abel's original identity** (Equations (8)–(9)): summand telescoping identity `abelSummand_wz_eq_sub`, functional recurrence `abelSum_recurrence_eq_zero`, cleared commutative-ring identity `mul_abel_poly_identity`, and general-field `abel_identity` for any `r ≠ 0`.
   - **Sister Celine's summation and existence theorems** (`celineSum_recurrence_eq_zero`, `exists_celine_poly_operator`, `binomClearedNumerator`, `choose_mul_eval_binomClearedNumerator`, `pascal_binomClearedNumerator_sum_eq_zero`, `exists_binom_celine_operator`) and **Majewicz's Abel–Celine summation, $(p, q)$-independent kernel ratio, and operator-existence theorems** (`majewiczSum_recurrence_eq_zero`, `majewiczKernel_shift_div`, `exists_majewicz_operator`).
   - **Sample Outputs 1 and 2** (`binomAbelSum_recurrence` for $F_{n,k} = \binom{n}{k}$ and `besselAbelSum_recurrence` for $F_{n,k} = \frac{1}{k!^2 (n - k)!}$), proved both over general fields with minimal negative-exponent pole guards (and zero pole guards in the polynomial regime $1 \le p$, $0 \le q$) and symbolically over $\mathbb{Q}(R, S, X)$ for all $p, q \in \mathbb{Z}$.

3. **Part II — Differential recurrences and rational-logarithmic kernels**:
   - Analytic (`iteratedDeriv`) summation transfer for general kernel sums `kernelSum` and algebraic operator-existence theorems for kernels whose logarithmic derivatives are rational in $k$, instantiated on the binomial Abel kernel in both $\partial / \partial r$ and $\partial / \partial s$.
   - Algebraic (`MvPolynomial.pderiv`) and analytic (`deriv`) proofs of the **`PaperD` pair of first-order differential-recurrence equations** (`abelDiffPoly_pderiv_r_recurrence`, `abelDiffPoly_pderiv_s_recurrence`, `abelDiffSum_deriv_r_recurrence`, `abelDiffSum_deriv_s_recurrence`), unified with `binomAbelSum` via `abelDiffSum_eq_binomAbelSum`.
   - Initial-value ODE uniqueness (`abel_diff_uniqueness_real`) and the **standalone automatic differential proof of Abel's identity** at $x = 1, p = 0, q = 0$ over $\mathbb{R}$ (`abelDiffSum_zero_zero_one_eq`).

## Section-to-Module Mapping

| Paper Section (`main.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Part I: Bijective proofs of Equations (1)–(2) and Hurwitz remark (lines 52–148) | `Papers/arxiv_2405_00881/BijectiveIdentities.lean` | `IsInvariantSplit`, `IsCycleCoreSplit`, `IsExtendedInvariantSplit`, `IsExtendedSurjSplit`, `splitEquiv`, `extendedSplitEquiv`, `kalai_abel_stirling_identity`, `cauchy_abel_identity`, `hurwitz_weighted_cauchy_identity`, `hurwitz_weighted_stirling_identity` |
| Part II: Abel's identity, Ekhad–Majewicz WZ proof, and Sister Celine's technique (lines 149–206) | `Papers/arxiv_2405_00881/SisterCeline.lean` | `abelSummand_wz_eq_sub`, `abelSum_recurrence_eq_zero`, `mul_abel_poly_identity`, `abel_identity`, `finsum_double_shift_eq_zero`, `celineSum_recurrence_eq_zero`, `exists_celine_poly_operator`, `binomClearedNumerator`, `choose_mul_eval_binomClearedNumerator`, `pascal_binomClearedNumerator_sum_eq_zero`, `exists_binom_celine_operator` |
| Part II: Majewicz's Abel–Celine technique and Sample Outputs 1–2 (lines 209–303) | `Papers/arxiv_2405_00881/MajewiczRecurrences.lean` | `majewiczSummand`, `majewiczSum`, `majewiczSum_recurrence_eq_zero`, `majewiczSum_backward_recurrence_eq_zero`, `majewiczKernel_shift_div`, `majewiczClearedKernelPoly`, `exists_majewicz_operator`, `binomAbelSum_recurrence`, `besselAbelSum_recurrence`, `binomAbelSum_formal_recurrence`, `besselAbelSum_formal_recurrence` |
| Part II: Differential recurrences, general kernels, `PaperD` output, and differential proof of Eq. (8) (lines 305–361) | `Papers/arxiv_2405_00881/DifferentialRecurrences.lean` | `kernelSum`, `kernelDiff_recurrence_r_of_summand`, `kernelDiff_recurrence_s_of_summand`, `abelDiffPoly_pderiv_r_recurrence`, `abelDiffPoly_pderiv_s_recurrence`, `abelDiffSum_deriv_r_recurrence`, `abelDiffSum_deriv_s_recurrence`, `abel_diff_uniqueness_real`, `abelDiffSum_zero_zero_one_eq` |
| Top-level entry & cross-module bridge | `Papers/arxiv_2405_00881.lean` | Re-exports all modules + `abelDiffSum_eq_binomAbelSum` |
