# Formalization of *On $a$-locally Closed Sets* (`arXiv:2408.03169`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record minor typographical discrepancies in `main.tex` (Bilge İzci and Murad Özkoç, *On $a$-locally Closed Sets*, `arXiv:2408.03169`) resolved during formalization.

1. **Definition 2.7 (`main.tex`, line 140 — omission of "$e$-" prefix in "$e$-dense")**
   - *Source text*: "A subset $A$ of a space $X$ is called dense if $e\text{-}cl(A)=X$. A space $X$ is called $e$-submaximal if every $e$-dense subset of $X$ is $e$-open in $X$."
   - *Resolution*: The first sentence omits the "$e$-" prefix before "dense" used in the immediately following sentence ("$e$-dense"). Formalized as `Papers.arxiv_2408_03169.IsEDense`.

2. **Theorem 3.5(b) (`main.tex`, line 208 — $\alpha C(X)$ written for $\alpha LC(X)$)**
   - *Source text*: "$b)$ $aLC(X)\subseteq \alpha C(X).$"
   - *Resolution*: The proof in `main.tex` (lines 225–233) proves $A \in \alpha LC(X)$, and the implication diagram (line 247) displays $a\text{-locally closed} \Rightarrow \alpha\text{-locally closed}$. Moreover, $aLC(X) \subseteq \alpha C(X)$ does not hold in general (an open set that is not $\alpha$-closed belongs to $aO(X) \subseteq aLC(X)$). Formalized as `Papers.arxiv_2408_03169.IsALocallyClosed.isAlphaLocallyClosed` ($aLC(X) \subseteq \alpha LC(X)$).

3. **Lemma 3.12(b) (`main.tex`, line 301 — $A \cap B \in eC(X)$ vs. $A \cup B \in eC(X)$)**
   - *Source text*: "$b)$ If $A\in aC(X)$ and $B\in eC(X),$ then $A\cap B\in eC(X).$"
   - *Resolution*: The proof in `main.tex` (lines 338–341) applies De Morgan's law and Lemma 3.12(a) to deduce $A \cup B \in eC(X)$ (also writing `\cap` for `\cup` at line 333), whereas Theorem 3.13 (line 355) uses $V_1 \cap V_2 \in eC(X)$ for $V_1 \in aC(X)$ and $V_2 \in eC(X)$. Both $A \cup B \in eC(X)$ and $A \cap B \in eC(X)$ hold (the latter since $aC(X) \subseteq eC(X)$ and $eC(X)$ is closed under binary intersections). Both statements are formalized (`isEClosed_union_of_isAClosed` and `isEClosed_inter_of_isAClosed`).

4. **Theorems 3.11 and 3.18 (`main.tex`, lines 279–282 and lines 415–419 — duplicate theorem statement)**
   - *Source text*: Both theorem blocks state and prove that if $A, B \in aLC(X)$, then $A \cap B \in aLC(X)$.
   - *Resolution*: Formalized once as `Papers.arxiv_2408_03169.IsALocallyClosed.inter`.

5. **Corollary 3.22(c) (`main.tex`, line 521 — missing $X$ and "$a$-closed" written for "$a$-open")**
   - *Source text*: "$c)$ $(\setminus A) \cup a\text{-}int(A)$ is $a$-closed;"
   - *Resolution*: By complementation applied to Theorem 3.21(d) ($B \cup (X \setminus a\text{-}\mathrm{cl}(B))$ is $a$-open for $B = X \setminus A$), the set $(X \setminus A) \cup a\text{-}\mathrm{int}(A)$ is $a$-open (the complement of item (d), $A \cap (X \setminus a\text{-}\mathrm{int}(A))$, which is $a$-closed), and `(\setminus A)` omits $X$. Formalized in `Papers.arxiv_2408_03169.isALocallyOpen_tfae` with `IsAOpen (Aᶜ ∪ aInterior A)`.

## Source & Attribution

- **Title**: *On $a$-locally Closed Sets*
- **Author(s)**: Bilge İzci, Murad Özkoç
- **Copyright**: Copyright © 2024 Bilge İzci, Murad Özkoç (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.03169 (`arXiv:2408.03169v1`); arXiv math.GN (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, theorems, lemmas, corollaries, remarks, and concrete finite topological space examples in Bilge İzci and Murad Özkoç, *On $a$-locally Closed Sets* (`arXiv:2408.03169`, `main.tex`). All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

General-purpose topological definitions and calculus for semi-open, $\alpha$-open, $b$-open, $e$-open, feebly open, and $a$-open sets and their closure/interior operators are provided in `PaperLib.Topology.GeneralizedOpen.AOpen`, building on `PaperLib.Topology.GeneralizedOpen.DeltaOpen` and Mathlib's `IsLocallyClosed`. All paper-specific definitions, hierarchy theorems, characterizations, submaximality theorems, product theorems, and finite four-point topological space examples are isolated in `namespace Papers.arxiv_2408_03169` and re-exported via `Papers/arxiv_2408_03169.lean`.

## Module Structure

- `Papers/arxiv_2408_03169.lean`: Root umbrella module re-exporting the formalization.
- `Papers/arxiv_2408_03169/Defs.lean`: Definitions of $\alpha$-, $b$-, $e$-, feebly, and $a$-locally closed sets, $a$-locally open sets, $e$-dense and $a$-dense sets, submaximal, $e$-submaximal, and $a$-submaximal spaces, $a$-spaces, $e$-spaces, and $a$-separated sets.
- `Papers/arxiv_2408_03169/Hierarchy.lean`: Inclusion hierarchy theorems among locally closed set classes and concrete four-point topological space witnesses and counterexamples.
- `Papers/arxiv_2408_03169/Characterizations.lean`: Binary intersection stability, $a$-closed disjointness, five-way characterizations of $a$-locally closed and $a$-locally open sets, and sandwich/interpolation theorems.
- `Papers/arxiv_2408_03169/SubmaximalProducts.lean`: Characterization of $a$-submaximal spaces via $aLC(X) = 2^X$, coincidence of submaximality, $a$-submaximality, and $e$-submaximality in regular $e$-spaces, union stability for $a$-separated $a$-locally closed sets, and binary product theorems.
- `## Formalization Notes`: Notes on minor typographical discrepancies in the source TeX.

## Statement Correspondence

| Source (`main.tex`) | Lean Declaration |
| --- | --- |
| Definition 2.1–2.2 (`lines 73–95`) | `TopologicalSpace.IsSemiOpen`, `IsAlphaOpen`, `IsAOpen`, `IsBOpen`, `IsEOpen`, `IsFeeblyOpen`, `semiClosure`, `aClosure`, `eClosure`, `semiInterior`, `aInterior`, `eInterior` (`PaperLib.Topology.GeneralizedOpen.AOpen`) |
| Definition 2.3 (`lines 98–111`) | `IsLocallyClosed` (Mathlib), `IsAlphaLocallyClosed`, `IsBLocallyClosed`, `IsELocallyClosed`, `IsFeeblyLocallyClosed` (`Defs.lean`) |
| Lemma 2.4 & Corollary 2.5 (`lines 114–133`) | `TopologicalSpace.isAOpen_empty`, `isAOpen_univ`, `IsAOpen.inter`, `IsAOpen.sUnion`, `isAClosed_empty`, `isAClosed_univ`, `IsAClosed.union`, `IsAClosed.sInter` (`AOpen.lean`) |
| Definition 2.6–2.7 (`lines 135–141`) | `Dense` (Mathlib), `IsSubmaximal`, `IsEDense`, `IsESubmaximal` (`Defs.lean`) |
| Definition 3.1 (`lines 146–148`) | `IsALocallyClosed`, `IsALocallyOpen` (`Defs.lean`) |
| Theorem 3.2 (`lines 150–154`) | `isALocallyClosed_of_isAOpen`, `isALocallyClosed_of_isAClosed` (`Hierarchy.lean`) |
| Theorem 3.3 (`lines 169–171`) | `IsALocallyClosed.isELocallyClosed` (`Hierarchy.lean`) |
| Lemma 3.4 (`lines 183–188`) | `isFeeblyOpen_of_isAOpen`, `isFeeblyClosed_of_isAClosed` (`Hierarchy.lean`) |
| Theorem 3.5 (`lines 203–209`) | `IsALocallyClosed.isFeeblyLocallyClosed`, `IsALocallyClosed.isAlphaLocallyClosed` (`Hierarchy.lean`) |
| Remark 3.6 diagram (`lines 240–250`) | `isFeeblyLocallyClosed_of_isLocallyClosed`, `isAlphaLocallyClosed_of_isLocallyClosed`, `IsFeeblyLocallyClosed.isBLocallyClosed`, `IsFeeblyLocallyClosed.isELocallyClosed`, `IsAlphaLocallyClosed.isBLocallyClosed`, `IsAlphaLocallyClosed.isELocallyClosed` (`Hierarchy.lean`) |
| Example 3.7 (`lines 263–265`) | `fin4Example1Topology`, `isFeeblyLocallyClosed_singleton_zero_fin4Example1`, `isELocallyClosed_singleton_zero_fin4Example1`, `isAlphaLocallyClosed_singleton_zero_fin4Example1`, `not_isALocallyClosed_singleton_zero_fin4Example1` (`Hierarchy.lean`) |
| Example 3.8 (`lines 267–269`) | `fin4Example2Topology`, `isLocallyClosed_singleton_zero_fin4Example2`, `not_isALocallyClosed_singleton_zero_fin4Example2` (`Hierarchy.lean`) |
| Example 3.9 (`lines 271–273`) | `fin4Example3Topology`, `isALocallyClosed_singleton_two_fin4Example3`, `not_isLocallyClosed_singleton_two_fin4Example3` (`Hierarchy.lean`) |
| Theorem 3.11 & Theorem 3.18 (`lines 279–282, 415–419`) | `IsALocallyClosed.inter` (`Characterizations.lean`) |
| Lemma 3.12 (`lines 298–302`) | `isEOpen_inter_of_isAOpen`, `isEClosed_union_of_isAClosed`, `isEClosed_inter_of_isAClosed` (`Characterizations.lean`) |
| Theorem 3.13 (`lines 344–346`) | `IsALocallyClosed.inter_isELocallyClosed` (`Characterizations.lean`) |
| Theorem 3.14 (`lines 368–370`) | `IsALocallyClosed.exists_isAClosed_disjoint` (`Characterizations.lean`) |
| Remark 3.15 & Example 3.16 (`lines 383–391`) | `exists_isAClosed_disjoint_not_isALocallyClosed_fin4Example1` (`Hierarchy.lean`) |
| Theorem 3.17 (`lines 393–395`) | `exists_isAOpen_isAClosed_between` (`Characterizations.lean`) |
| Definition 3.19 & Example 3.20 (`lines 439–445`) | `IsASpace` (`Defs.lean`), `fin4ASpaceTopology`, `isASpace_fin4ASpace` (`Hierarchy.lean`) |
| Theorem 3.21 (`lines 451–459`) | `isALocallyClosed_tfae` and individual iff lemmas (`Characterizations.lean`) |
| Corollary 3.22 (`lines 517–524`) | `isALocallyOpen_tfae` and individual iff lemmas (`Characterizations.lean`) |
| Theorem 3.23 (`lines 526–528`) | `exists_isALocallyClosed_between` (`Characterizations.lean`) |
| Definition 3.24 & Theorem 3.25 (`lines 546–555`) | `IsADense`, `IsASubmaximal` (`Defs.lean`), `isASubmaximal_iff_forall_isALocallyClosed` (`SubmaximalProducts.lean`) |
| Definition 3.26 & Remark 3.27 (`lines 583–648`) | `IsESpace` (`Defs.lean`), `isSubmaximal_tfae_of_regularSpace_of_isESpace` (`SubmaximalProducts.lean`) |
| Definition 3.28 & Theorem 3.29 (`lines 650–679`) | `IsASeparated` (`Defs.lean`), `IsALocallyClosed.union_of_isASeparated` (`SubmaximalProducts.lean`) |
| Lemma 3.30 (`lines 682–688`) | `isAOpen_prod`, `isAClosed_prod` (`SubmaximalProducts.lean`) |
| Theorem 3.31 (`lines 721–723`) | `IsALocallyClosed.prod` (`SubmaximalProducts.lean`) |
