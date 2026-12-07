# Formalization of `arXiv:2402.16813` — *On $e^*$-topological Rings*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Title:** *On $e^*$-topological Rings*
- **Authors:** Can Dalkiran and Murad Özkoç
- **Source:** [arXiv:2402.16813](https://arxiv.org/abs/2402.16813) (2024-02-26; source file `main.tex`)
- **Umbrella module:** `Papers.arxiv_2402_16813` ([`Papers/arxiv-2402.16813.lean`](Papers/arxiv_2402_16813/))
- **Foundation & Dependencies:** Lean 4 (`v4.36.0`, `module` system) with standard axioms (`propext`, `Classical.choice`, `Quot.sound`), `sorry`-free, built on `Mathlib` and `PaperLib.Topology.GeneralizedOpen` (together with `PaperLib.Topology.Separation.Semiregular` and `PaperLib.Topology.Sets.RegularClosed`).

## Formalization Notes

Paper: Can Dalkiran and Murad Özkoç, *"On $e^*$-topological Rings"*,
[arXiv:2402.16813](https://arxiv.org/abs/2402.16813) (`arXiv:2402.16813`, 2024-02-26; source file
`main.tex`).

Three statements in the preprint admit counterexamples on genuine $e^*$-topological rings as
literally written. Each item below records the exact location in `main.tex`, explains the
mathematical obstruction, gives the compiling Lean 4 counterexample satisfying all standing
assumptions of the paper, and identifies the sharp amended theorem in
`Papers/arxiv-2402.16813/Errata.lean`.

---

### 1. Corollary 3.9(a)–(b): Inner $\mathrm{int}$ vs. $\delta\text{-}\mathrm{int}$ (`main.tex:293–299`)

1. **Source location**: `main.tex`, Section 3, Corollary 3.9,
   lines 293–299:
   > Let $(R,+,\cdot,\tau)$ be an $e^*$-topological ring and $A\subseteq R$. Then, the following
   > statements hold.
   > $a)$ If $A\in C(R),$ then $\mathrm{int}(\mathrm{cl}(\mathrm{int}(-A)))\subseteq -A,$
   > $b)$ If $A\in C(R),$ then $\mathrm{int}(\mathrm{cl}(\mathrm{int}(x+A)))\subseteq x+A$ for
   > all $x\in R$.

2. **Mathematical analysis**:
   Taking complements in the definition of $e^*$-openness yields the exact characterization
   $$F \text{ is } e^*\text{-closed} \iff \mathrm{int}(\mathrm{cl}(\delta\text{-}\mathrm{int}(F))) \subseteq F,$$
   whereas $\mathrm{int}(\mathrm{cl}(\mathrm{int}(F))) \subseteq F$ characterizes the strictly
   stronger property of being $\beta$-closed. Because $\delta\text{-}\mathrm{int}(F) \subseteq
   \mathrm{int}(F)$ can be strict on non-semiregular spaces, an $e^*$-closed subset need not
   satisfy $\mathrm{int}(\mathrm{cl}(\mathrm{int}(F))) \subseteq F$.

   - **Part (b)**: On the finite non-unital commutative $e^*$-topological ring `TwoMulZModFour`
     ($\{0, 1, 2, 3\}$ with addition mod $4$, multiplication $(x, y) \mapsto 2xy \pmod 4$, and
     topology $\{\emptyset, \{0\}, \{0, 1\}, \mathrm{univ}\}$; Example 3.3 of the paper),
     the subset $A = \{1, 2, 3\}$ is closed and $x = 1 \in R$ gives $1 + A = \{0, 2, 3\}$. Then
     $\mathrm{int}(1 + A) = \{0\}$, $\mathrm{cl}(\{0\}) = R$, and
     $\mathrm{int}(\mathrm{cl}(\mathrm{int}(1 + A))) = R \not\subseteq \{0, 2, 3\}$ since
     $1 \notin 1 + A$.
   - **Part (a)**: Equipping the same ring with the shifted chain topology
     $\{\emptyset, \{1\}, \{1, 2\}, \mathrm{univ}\}$ (`ShiftedTwoMulZModFour`) again gives an
     $e^*$-topological ring in which every subset is $e^*$-open. For the closed set
     $A = \{0, 2, 3\}$, one has $-A = \{0, 1, 2\}$, $\mathrm{int}(-A) = \{1, 2\}$,
     $\mathrm{cl}(\{1, 2\}) = R$, and $\mathrm{int}(\mathrm{cl}(\mathrm{int}(-A))) = R
     \not\subseteq \{0, 1, 2\}$ since $3 \notin -A$.

3. **Compiling Lean counterexamples** (`Papers/arxiv-2402.16813/Errata.lean`):
   - `Papers.arxiv_2402_16813.not_cor39_part_b_twoMulZModFour`
   - `Papers.arxiv_2402_16813.not_cor39_part_a_shiftedTwoMulZModFour`

4. **Sharp repaired Lean statements** (`Papers/arxiv-2402.16813/Errata.lean`):
   - `Papers.arxiv_2402_16813.IsEStarTopologicalRing.interior_closure_deltaInterior_neg_subset`:
     for any $e^*$-topological ring $R$ and closed $A \subseteq R$,
     $\mathrm{int}(\mathrm{cl}(\delta\text{-}\mathrm{int}(-A))) \subseteq -A$.
   - `Papers.arxiv_2402_16813.IsEStarTopologicalRing.interior_closure_deltaInterior_singleton_add_subset_of_isClosed`:
     for any $e^*$-topological ring $R$, closed $A \subseteq R$, and $x \in R$,
     $\mathrm{int}(\mathrm{cl}(\delta\text{-}\mathrm{int}(\{x\} + A))) \subseteq \{x\} + A$.

---

### 2. Theorem 4.5(b): Left-Cancellation Requirement for $\mathrm{int}(rA) \subseteq r \cdot e^*\text{-}\mathrm{int}(A)$ (`main.tex:408`, proof `442–444`)

1. **Source location**: `main.tex`, Section 4, Theorem 4.5,
   part (b), line 408 and proof lines 442–444:
   > Let $(R,+,\cdot,\tau)$ be an $e^*$-topological ring with unity and $A\subseteq R$. Then, the
   > following properties hold: ...
   > $b)$ $\mathrm{int}(rA)\subseteq r\cdot e^*\text{-}\mathrm{int}(A)$ for each $r\in R.$

2. **Mathematical analysis**:
   Line 443 of the proof passes from $rV \subseteq UV \subseteq \mathrm{int}(rA) \subseteq rA$ to
   $V \subseteq A$. When $v \mapsto r v$ is not injective, $r v \in r A$ does not imply $v \in A$.
   Take the commutative unital topological ring $R = \mathbb{R}_{\mathrm{Eucl}} \times
   \mathbb{R}_{\mathrm{disc}}$ (`ℝ × DiscreteReal`, a product of two topological rings with unity
   and hence an $e^*$-topological ring with unity), the idempotent zero divisor $r = (1, 0)$, and
   the diagonal $A = \{(x, x) \mid x \in \mathbb{R}\}$. Then $r A = \mathbb{R} \times \{0\}$ is
   open, so $(0, 0) \in \mathrm{int}(r A)$. Meanwhile, every point off $A$ is separated from $A$
   by a regular open rectangle $(x - |x - y|, x + |x - y|) \times \{y\}$, so
   $\delta\text{-}\mathrm{cl}(A) = A$, and $A$ has empty interior ($\mathrm{int}(A) = \emptyset$),
   whence $e^*\text{-}\mathrm{int}(A) = \emptyset$ and $r \cdot e^*\text{-}\mathrm{int}(A) =
   \emptyset$.

3. **Compiling Lean counterexample** (`Papers/arxiv-2402.16813/Errata.lean`):
   - `Papers.arxiv_2402_16813.not_thm45_part_b_prod_real_discrete`

4. **Sharp repaired Lean statements** (`Papers/arxiv-2402.16813/Errata.lean`):
   - `Papers.arxiv_2402_16813.IsEStarTopologicalRing.interior_singleton_mul_subset_singleton_mul_eStarInterior_of_injective`:
     holds in any $e^*$-topological ring whenever `Function.Injective (r * ·)`.
   - `Papers.arxiv_2402_16813.IsEStarTopologicalRing.interior_singleton_mul_subset_singleton_mul_eStarInterior_of_isUnit`:
     holds in any unital $e^*$-topological ring whenever `IsUnit r` ($r \in R^*$).

---

### 3. Theorem 4.5(c): Missing Left Factor $r$ on the Right-Hand Side (`main.tex:410`, proof `446–449`)

1. **Source location**: `main.tex`, Section 4, Theorem 4.5,
   part (c), line 410:
   > $c)$ $r\cdot \mathrm{int}(A)\subseteq e^*\text{-}\mathrm{int}(A)$ for each $r\in R^*,$

2. **Mathematical analysis**:
   Line 448 of the proof actually proves $r \cdot \mathrm{int}(A) \subseteq
   e^*\text{-}\mathrm{int}(rA)$, and the proof of Theorem 4.6 (`main.tex:476`) invokes Theorem
   4.5(c) in the form $r^{-1} \cdot \mathrm{int}(U) \subseteq e^*\text{-}\mathrm{int}(r^{-1} U)$.
   As written on line 410 without the factor $r$ inside $e^*\text{-}\mathrm{int}$, the inclusion
   fails already on Euclidean $\mathbb{R}$ (Example 3.4 of the paper) with $r = 2 \in \mathbb{R}^*$
   and $A = (0, 1)$, since $\{2\} \cdot \mathrm{int}((0, 1)) = (0, 2)$ contains $3/2$ whereas
   $e^*\text{-}\mathrm{int}((0, 1)) \subseteq (0, 1)$.

3. **Compiling Lean counterexample** (`Papers/arxiv-2402.16813/Errata.lean`):
   - `Papers.arxiv_2402_16813.not_thm45_part_c_real`

4. **Sharp repaired Lean statement** (`Papers/arxiv-2402.16813/Errata.lean`):
   - `Papers.arxiv_2402_16813.IsEStarTopologicalRing.singleton_mul_interior_subset_eStarInterior_singleton_mul_of_isUnit`:
     for any unital $e^*$-topological ring $R$, unit $r \in R$, and $A \subseteq R$,
     $\{r\} \cdot \mathrm{int}(A) \subseteq e^*\text{-}\mathrm{int}(\{r\} \cdot A)$.

---

### Minor Formalization and Notation Notes

The remaining statements in the compiled paper hold as written; the following minor typographical
slips in `main.tex` do not affect theorem validity:
- **Example 3.5 (`main.tex:185`)**: writes $2^X$ instead of $2^R$ for the discrete topology on $R$.
- **Theorem 4.4 proof (`main.tex:372–402`)**: proves part (b) ($rA$) first and labels the
  closing symmetric reference `$b)$`; in line 385 writes $M \in e^*O(R, r^{-1})$ for
  $M \in e^*O(R, y)$ and $y \neq rA$ for $y \neq rk$ in line 373. Both parts (a) and (b) hold.
- **Theorem 4.6 proof (`main.tex:482, 487`)**: writes $y \in f_r^{-1}[U]$ instead of
  $y \in e^*\text{-}\mathrm{int}(f_r^{-1}[U])$ and $e^*O(X)$ instead of $e^*O(R)$.
- **Theorem 4.9(c)–(d) (`main.tex:575, 577, 616–620`)**: line 575 writes $\mathrm{in}$ for
  $\mathrm{int}$. Line 577 omits $\mathrm{int}$ inside $\mathrm{cl}(\delta\text{-}\mathrm{cl}(A))$,
  giving $\mathrm{int}(x + A) \subseteq x + \mathrm{cl}(\delta\text{-}\mathrm{cl}(A))$, which is
  weaker than the inclusion $\mathrm{int}(x + A) \subseteq x +
  \mathrm{cl}(\mathrm{int}(\delta\text{-}\mathrm{cl}(A)))$ proved at line 619 and remains true;
  both forms are formalized in `AdditiveResults.lean`.
- **Theorem 4.11 proof (`main.tex:653–657`)**: writes $e^*\text{-}\mathrm{cl}(A) +
  e^*\text{-}\mathrm{cl}(A)$ and $O(R, x), O(R, y)$ where $e^*\text{-}\mathrm{cl}(A) +
  e^*\text{-}\mathrm{cl}(B)$ and $e^*O(R, x), e^*O(R, y)$ are intended; the statement (`line 651`)
  is true.
- **Theorem 4.14 proof (`main.tex:714–726`)**: writes $O(R, \cdot)$ for neighborhoods in the
  codomain $S$; the theorem (`lines 711–713`) is true.

## Source & Attribution

- **Title**: *On $e^*$-topological Rings*
- **Author(s)**: Can Dalkiran, Murad Özkoç
- **Source**: [https://arxiv.org/abs/2402.16813](https://arxiv.org/abs/2402.16813) (`arXiv:2402.16813v1`, published 2024-02-26; arXiv `math.GN`)
- **Copyright**: Copyright © 2024 Can Dalkiran and Murad Özkoç (retained by the original author(s) / copyright holder(s) under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its disclaimer of warranties and limitation of liability (Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv-2402.16813.lean` and `Papers/arxiv-2402.16813/**/*.lean`) and accompanying `README.md` is a modified, adapted work generated autonomously by AI from the source preprint: informal definitions, examples, theorems, and proofs were translated into Lean 4 declarations with machine-checked proofs (and statement discrepancies together with sharp repairs recorded in `## Formalization Notes`). Original paper source files are not redistributed here. Nothing in this formalization implies endorsement by, or affiliation with, the original authors or copyright holders.

## Overview

This formalization covers all definitions, examples, remarks, theorems, lemmas, and corollaries of
Can Dalkiran and Murad Özkoç, *On $e^*$-topological Rings* (`arXiv:2402.16813`), in Lean with
standard axioms:

- **Generalized open-set topology (`PaperLib.Topology.GeneralizedOpen`)**: $\delta$-open and
  $\delta$-closed subsets, the semiregularization operators $\delta\text{-}\mathrm{cl}$ and
  $\delta\text{-}\mathrm{int}$, $\beta$-open/$\beta$-closed sets, $e^*$-open/$e^*$-closed sets,
  $e^*$-closure and $e^*$-interior, and $e^*$-continuity (`EStarContinuous`) with Ekici's
  pointwise open-neighborhood characterization.
- **$\beta$-topological and $e^*$-topological rings (`Defs.lean`)**: equivalence of Mathlib's
  `IsTopologicalRing` with the three open-set neighborhood conditions, definitions of
  `IsBetaTopologicalRing` and `IsEStarTopologicalRing` over arbitrary `NonUnitalNonAssocRing`s,
  hierarchy implications ($\text{topological ring} \implies \beta\text{-topological ring} \implies
  e^*\text{-topological ring}$), and basic examples ($\mathbb{R}$, arbitrary discrete rings, and
  discrete $\mathbb{Z}/n\mathbb{Z}$ with unity).
- **Finite separation & closure-sum counterexamples (`Examples.lean`)**: the four-element non-unital
  commutative ring `TwoMulZModFour` ($\mathbb{Z}/4\mathbb{Z}$ with $x \cdot y = 2xy \pmod 4$) and
  chain topology $\{\emptyset, \{0\}, \{0, 1\}, \mathrm{univ}\}$, proving $e^*O(R) = 2^R$,
  characterizing $\beta O(R)$ (the nine sets containing $0$ or empty), separating
  `IsEStarTopologicalRing` from `IsBetaTopologicalRing`, and refuting the converse of
  $e^*\text{-}\mathrm{cl}(A) + e^*\text{-}\mathrm{cl}(B) \subseteq \overline{A + B}$.
- **Additive invariance, continuity, closure/interior inclusions & homomorphisms
  (`AdditiveResults.lean`)**: $e^*$-openness and $e^*$-closedness of $-A$ and $x + A$,
  $e^*$-continuity of left translation and negation, interaction laws between topological
  closure/interior, $\delta$-operators, and $e^*$-closure/$e^*$-interior, sum-closure inclusion
  $e^*\text{-}\mathrm{cl}(A) + e^*\text{-}\mathrm{cl}(B) \subseteq \overline{A + B}$, and
  $e^*$-continuity of ring homomorphisms continuous at $0$.
- **Unital & multiplicative results (`MultiplicativeResults.lean`)**: $e^*$-openness and
  $e^*$-closedness of $Ar$ and $rA$ for $r \in R^*$, $r \cdot e^*\text{-}\mathrm{cl}(A) \subseteq
  \overline{rA}$ (valid without unity) and $e^*\text{-}\mathrm{cl}(rA) \subseteq r \cdot
  \overline{A}$ for $r \in R^*$, and $e^*$-continuity of unit multiplication maps.
- **Statement discrepancies & repairs (`Errata.lean`, `## Formalization Notes`)**: compiling
  counterexamples on genuine $e^*$-topological rings and sharp amended theorems for Corollary
  3.9(a)–(b), Theorem 4.5(b), and Theorem 4.5(c).

## Build

```bash
lake build
```

## Module Layout

| File | Lines | Scope |
|:--- | ---: |:--- |
| [`Papers/arxiv-2402.16813/Defs.lean`](Papers/arxiv_2402_16813/Defs.lean) | 319 | Neighborhood characterization of `IsTopologicalRing`, `IsBetaTopologicalRing`, `IsEStarTopologicalRing`, hierarchy instances, Euclidean $\mathbb{R}$, discrete rings, and $\mathbb{Z}/n\mathbb{Z}$ examples. |
| [`Papers/arxiv-2402.16813/Examples.lean`](Papers/arxiv_2402_16813/Examples.lean) | 595 | Four-element ring `TwoMulZModFour`, full classification of open/closed/$\beta$-open/$e^*$-open sets, separation of `IsEStarTopologicalRing` from `IsBetaTopologicalRing`, and closure-sum counterexample. |
| [`Papers/arxiv-2402.16813/AdditiveResults.lean`](Papers/arxiv_2402_16813/AdditiveResults.lean) | 428 | Additive invariance (`-A`, `x + A`), $e^*$-continuity of translation and negation, closure/interior and $\delta$-operator inclusions, sum-closure inclusion, and ring homomorphisms continuous at $0$. |
| [`Papers/arxiv-2402.16813/MultiplicativeResults.lean`](Papers/arxiv_2402_16813/MultiplicativeResults.lean) | 265 | Unital $e^*$-openness/closedness under unit multiplication, `r * eStarClosure A ⊆ closure (r * A)`, `eStarClosure (r * A) ⊆ r * closure A`, and $e^*$-continuity of unit multiplication. |
| [`Papers/arxiv-2402.16813/Errata.lean`](Papers/arxiv_2402_16813/Errata.lean) | 961 | Compiling counterexamples on `TwoMulZModFour`, `ShiftedTwoMulZModFour`, `ℝ × DiscreteReal`, and `ℝ`, plus sharp amended theorems for Corollary 3.9(a)–(b), Theorem 4.5(b), and Theorem 4.5(c). |
| [`Papers/arxiv-2402.16813.lean`](Papers/arxiv_2402_16813/) | 115 | Root umbrella module re-exporting all five submodules. |
| `## Formalization Notes` | 139 | Detailed statement discrepancies, counterexample analysis, and minor formalization notes. |

## Paper-to-Lean Correspondence

| Paper item (`arXiv:2402.16813`, `main.tex`) | Module | Lean declaration(s) | Notes |
|:--- |:--- |:--- |:--- |
| Sec. 2, regular open / closed sets (L90) | `PaperLib` | `IsRegularOpen`, `IsRegularClosed` | Imported from `PaperLib.Topology.Separation.Semiregular` and `PaperLib.Topology.Sets.RegularClosed`. |
| Sec. 2, $\delta$-open / $\delta$-closed / $\delta\text{-}\mathrm{cl}$ / $\delta\text{-}\mathrm{int}$ (L91) | `PaperLib` | `IsDeltaOpen`, `IsDeltaClosed`, `deltaClosure`, `deltaInterior` | In `PaperLib.Topology.GeneralizedOpen.DeltaOpen`. |
| Sec. 2, $e^*$-open / $e^*$-closed / $e^*\text{-}\mathrm{cl}$ / $e^*\text{-}\mathrm{int}$ (L92–94) | `PaperLib` | `IsEStarOpen`, `IsEStarClosed`, `eStarClosure`, `eStarInterior` | In `PaperLib.Topology.GeneralizedOpen.EStarOpen`. |
| Sec. 2, Def. 2.1 (L95–103) | `Defs.lean` | `isTopologicalRing_iff_nhds` | Equivalence with `IsTopologicalRing`. |
| Sec. 2, Def. 2.2 (L105–113) | `Defs.lean` | `IsBetaTopologicalRing`, `isBetaTopologicalRing_iff`, `IsTopologicalRing.toIsBetaTopologicalRing` | Defined over `[NonUnitalNonAssocRing R]`. |
| Sec. 2, Def. 2.3 & Lemma 2.4 (L115–121) | `PaperLib` | `EStarContinuous`, `eStarContinuous_iff_forall_exists` | In `PaperLib.Topology.GeneralizedOpen.EStarOpen`. |
| Sec. 3, Def. 3.1 (L133–141) | `Defs.lean` | `IsEStarTopologicalRing`, `isEStarTopologicalRing_iff` | Defined over `[NonUnitalNonAssocRing R]`. |
| Sec. 3, Remark 3.2 (L143–145) | `Defs.lean`, `Examples.lean` | `IsBetaTopologicalRing.toIsEStarTopologicalRing`, `not_isBetaTopologicalRing_twoMulZModFour` | Every $\beta$-topological ring is $e^*$-topological; converse fails on `TwoMulZModFour`. |
| Sec. 3, Example 3.3 (L147–180) | `Examples.lean` | `TwoMulZModFour`, `isEStarOpen_twoMulZModFour`, `isBetaOpen_twoMulZModFour_iff`, `isEStarTopologicalRing_twoMulZModFour`, `not_isBetaTopologicalRing_twoMulZModFour` | Exact classification $e^*O(R) = 2^R$ and nine $\beta$-open sets. |
| Sec. 3, Examples 3.4 & 3.5 (L182–186) | `Defs.lean` | `isEStarTopologicalRing_real`, `isEStarTopologicalRing_of_discreteTopology` | Real line and discrete rings. |
| Sec. 3, Theorem 3.6 (L188–232) | `AdditiveResults.lean` | `IsEStarTopologicalRing.isEStarOpen_neg`, `IsEStarTopologicalRing.isEStarOpen_singleton_add` | Parts (a) and (b). |
| Sec. 3, Corollary 3.7 (L235–240) | `AdditiveResults.lean` | `IsEStarTopologicalRing.neg_subset_closure_interior_deltaClosure`, `IsEStarTopologicalRing.singleton_add_subset_closure_interior_deltaClosure` | Parts (a) and (b). |
| Sec. 3, Theorem 3.8 (L242–291) | `AdditiveResults.lean` | `IsEStarTopologicalRing.isEStarClosed_neg`, `IsEStarTopologicalRing.isEStarClosed_singleton_add` | Parts (a) and (b). |
| Sec. 3, Corollary 3.9 (L293–299) | `Errata.lean` | `not_cor39_part_b_twoMulZModFour`, `not_cor39_part_a_shiftedTwoMulZModFour`, `interior_closure_deltaInterior_neg_subset`, `interior_closure_deltaInterior_singleton_add_subset_of_isClosed` | Counterexamples and sharp $\delta\text{-}\mathrm{int}$ repairs; see `## Formalization Notes`. |
| Sec. 4, Theorem 4.1 (L306–324) | `AdditiveResults.lean` | `IsEStarTopologicalRing.eStarContinuous_add_left`, `IsEStarTopologicalRing.eStarContinuous_neg` | Parts (a) and (b). |
| Sec. 4, Definition 4.2 (L326–327) | `Defs.lean` | `[TopologicalSpace R] [Ring R] [IsEStarTopologicalRing R]`, `isEStarTopologicalRing_zmod` | Units modeled by `IsUnit r` / `Rˣ`. |
| Sec. 4, Theorem 4.3 (L329–362) | `MultiplicativeResults.lean` | `IsEStarTopologicalRing.isEStarOpen_mul_singleton_of_isUnit`, `IsEStarTopologicalRing.isEStarOpen_singleton_mul_of_isUnit` | Parts (a) and (b). |
| Sec. 4, Theorem 4.4 (L365–402) | `MultiplicativeResults.lean` | `IsEStarTopologicalRing.isEStarClosed_mul_singleton_of_isUnit`, `IsEStarTopologicalRing.isEStarClosed_singleton_mul_of_isUnit` | Parts (a) and (b). |
| Sec. 4, Theorem 4.5 (L404–460) | `MultiplicativeResults.lean`, `Errata.lean` | `singleton_mul_eStarClosure_subset_closure`, `eStarClosure_singleton_mul_subset_closure_of_isUnit`, `not_thm45_part_b_prod_real_discrete`, `interior_singleton_mul_subset_singleton_mul_eStarInterior_of_injective`, `interior_singleton_mul_subset_singleton_mul_eStarInterior_of_isUnit`, `not_thm45_part_c_real`, `singleton_mul_interior_subset_eStarInterior_singleton_mul_of_isUnit` | Parts (a) and (d) proved faithfully; parts (b) and (c) refuted and repaired in `Errata.lean` (see `## Formalization Notes`). |
| Sec. 4, Theorem 4.6 (L461–488) | `MultiplicativeResults.lean` | `IsEStarTopologicalRing.eStarContinuous_mul_left_of_isUnit`, `IsEStarTopologicalRing.eStarContinuous_mul_right_of_isUnit` | Left (and symmetric right) unit multiplication is $e^*$-continuous. |
| Sec. 4, Theorem 4.7 (L490–540) | `AdditiveResults.lean` | `singleton_add_eStarClosure_subset_closure`, `eStarClosure_singleton_add_subset_closure`, `singleton_add_interior_subset_eStarInterior`, `interior_singleton_add_subset_eStarInterior` | Parts (a)–(d). |
| Sec. 4, Theorem 4.8 (L542–565) | `AdditiveResults.lean` | `neg_eStarClosure_subset_closure`, `eStarClosure_neg_subset_closure`, `neg_interior_subset_eStarInterior`, `interior_neg_subset_eStarInterior` | Parts (a)–(d). |
| Sec. 4, Theorem 4.9 (L567–621) | `AdditiveResults.lean` | `singleton_add_interior_closure_deltaInterior_subset_closure`, `interior_closure_deltaInterior_singleton_add_subset`, `singleton_add_interior_subset_closure_interior_deltaClosure`, `interior_singleton_add_subset_closure_interior_deltaClosure`, `interior_singleton_add_subset_closure_deltaClosure` | Parts (a)–(d), including both line 577 and stronger line 619 conclusions for (d). |
| Sec. 4, Theorem 4.10 (L623–650) | `AdditiveResults.lean` | `neg_interior_closure_deltaInterior_subset_closure`, `interior_closure_deltaInterior_neg_subset_closure`, `neg_interior_subset_closure_interior_deltaClosure`, `interior_neg_subset_closure_interior_deltaClosure` | Parts (a)–(d). |
| Sec. 4, Theorem 4.11 (L651–673) | `AdditiveResults.lean` | `IsEStarTopologicalRing.eStarClosure_add_eStarClosure_subset_closure_add` | Closure-sum inclusion. |
| Sec. 4, Remark 4.12 & Example 4.13 (L675–710) | `Examples.lean` | `closure_add_twoMulZModFour_example`, `eStarClosure_add_eStarClosure_twoMulZModFour_example`, `not_closure_add_subset_eStarClosure_add_twoMulZModFour` | Strictness counterexample on `TwoMulZModFour` with `{0}` and `{2}`. |
| Sec. 4, Theorem 4.14 (L711–727) | `AdditiveResults.lean` | `IsEStarTopologicalRing.eStarContinuous_of_continuousAt_zero`, `IsEStarTopologicalRing.eStarContinuous_ringHom_of_continuousAt_zero` | Both non-unital `R →ₙ+* S` and unital `R →+* S` versions. |
