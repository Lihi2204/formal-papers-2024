# Generalized Cayley Graphs and Perfect Code (`arXiv:2401.11180`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record statement discrepancies and formalization notes encountered while formalizing Liao Qianfen and Liu Weijun, *Generalized Cayley graphs and perfect code* (`arXiv:2401.11180`, staged in `main.tex`, submitted 2024-01-20). Every substantive statement repair is paired with a compiling counterexample on a finite group with a nontrivial involutory automorphism (`α ^ 2 = 1`, `α ≠ 1`) in `Papers/arxiv_2401_11180/Counterexamples.lean`, proved under standard Lean axioms.

---

### 1. Lemma 2.1(iii) (`main.tex:101-113`, label `lem1`): Empty-Set Boundary Case

- **Source statement** (`arXiv:2401.11180`, `main.tex:110`): Asserts that each vertex of $GC(G, S, \alpha)$ having at most one neighbor in $X$ is equivalent to $(\alpha(X^{-1})\alpha(X)) \cap (S S^{-1}) = \{e\}$ for an arbitrary subset $X \subseteq G$ and generalized Cayley subset $S \subseteq G$.
- **Note**: When $X = \emptyset$ or $S = \emptyset$, conditions (i) and (ii) of Lemma 2.1 hold vacuously, whereas $(\alpha(X^{-1})\alpha(X)) \cap (S S^{-1}) = \emptyset \ne \{e\}$.
- **Formalized resolution & counterexample**:
  - `Papers.arxiv_2401_11180.atMostOneAdj_tfae` (`SubsetPerfectCode.lean`) states the unconditional equivalence with `((α '' X⁻¹) * (α '' X)) ∩ (S * S⁻¹) ⊆ {1}`.
  - `Papers.arxiv_2401_11180.atMostOneAdj_tfae_of_nonempty` (`SubsetPerfectCode.lean`) proves exact equality `= {1}` under `X.Nonempty` and `S.Nonempty`.
  - `Papers.arxiv_2401_11180.lem1_empty_counterexample` and `Papers.arxiv_2401_11180.lem1_empty_generator_counterexample` (`Counterexamples.lean`) exhibit finite counterexamples on `Multiplicative (ZMod 4)` under inversion.

---

### 2. Lemma 2.4(iii) (`main.tex:151-163`, label `lem4`) and Section 3 Proposition (iii) (`main.tex:515-527`): Intersection Equals `{e}`, Not `∅`

- **Source statements** (`arXiv:2401.11180`, `main.tex:160` and `main.tex:524`): Both Lemma 2.4(iii) (for perfect codes) and the Section 3 proposition (iii) (for total perfect codes) write $(\alpha(X^{-1})\alpha(X)) \cap (S S^{-1}) = \emptyset$.
- **Note**: As shown in Lemma 2.1(iii) (`main.tex:110`), for any nonempty $x \in X$ and $s \in S$, the identity element $e = \alpha(x)^{-1}\alpha(x) = s s^{-1}$ belongs to both $\alpha(X^{-1})\alpha(X)$ and $S S^{-1}$. Consequently, $(\alpha(X^{-1})\alpha(X)) \cap (S S^{-1}) = \emptyset$ is impossible whenever $X$ and $S$ are nonempty.
- **Formalized resolution & counterexamples**:
  - `Papers.arxiv_2401_11180.isPerfectCode_genCayley_tfae_of_finite` (`SubsetPerfectCode.lean`) and `Papers.arxiv_2401_11180.isTotalPerfectCode_genCayley_tfae_of_finite` (`TotalPerfectCode.lean`) use `⊆ {1}`, and `isPerfectCode_genCayley_tfae_of_finite_nonempty` / `isTotalPerfectCode_genCayley_tfae_of_finite_nonempty` sharpen this to `= {1}` when `X.Nonempty` and `S.Nonempty`.
  - `Papers.arxiv_2401_11180.lem4_nonempty_counterexample` (`Counterexamples.lean`, on `Multiplicative (ZMod 4)`) and `Papers.arxiv_2401_11180.sec3_totalPerfectCode_nonempty_counterexample` (`Counterexamples.lean`, on `Multiplicative (ZMod 2 × ZMod 2)`) prove that nonempty subgroup perfect codes and total perfect codes have nonempty intersection `{1} ≠ ∅`.

---

### 3. Proposition 2.12 (`main.tex:280-283`, label `pro2.12`) and Section 3 Transfer (`main.tex:540`): Omitted Conjugation of `H^β` by `g`

- **Source statements** (`arXiv:2401.11180`, `main.tex:280-283` and `main.tex:540`): Proposition 2.12 combines Propositions 2.10 and 2.11 to assert that for $\beta \in \mathrm{Aut}(G)$ and $g \in \mathrm{fix}_{\alpha^\beta}(G)$, if $H$ is a perfect code of $GC(G, S, \alpha)$, then $H^\beta$ is a perfect code of $GC(G, g^{-1} S^\beta g, \alpha^\beta)$. Line 540 states that Propositions 2.10–2.12 also hold for subgroup total perfect codes.
- **Note**: Applying Proposition 2.11 transports $(H, S, \alpha)$ to $(H^\beta, S^\beta, \alpha^\beta)$, and then applying Proposition 2.10 with $g \in \mathrm{fix}_{\alpha^\beta}(G)$ conjugates *both* the subgroup and the connection set by $g$, yielding $g^{-1} H^\beta g$ rather than $H^\beta$. When $g$ does not normalize $H^\beta$, $H^\beta$ itself can fail to be a (total) perfect code of $GC(G, g^{-1} S^\beta g, \alpha^\beta)$.
- **Formalized resolution & counterexamples**:
  - `Papers.arxiv_2401_11180.isGenCayleySubset_and_isPerfectCode_conj_inv_conj` and `IsSubgroupPerfectCode.map_aut_inv_conj` (`SymmetryAndProduct.lean`), together with `isGenCayleySubset_and_isTotalPerfectCode_conj_inv_conj` and `IsSubgroupTotalPerfectCode.map_aut_inv_conj` (`TotalPerfectCode.lean`), prove the amended conclusion for $g^{-1} H^\beta g$.
  - `Papers.arxiv_2401_11180.pro2_12_counterexample` (`Counterexamples.lean`, on `Equiv.Perm (Fin 4)`) and `Papers.arxiv_2401_11180.sec3_pro2_12_totalPerfectCode_counterexample` (`Counterexamples.lean`, on `DihedralGroup 4`) exhibit explicit non-normalizing elements $g \in \mathrm{fix}_{\alpha^\beta}(G)$ for which $H^\beta$ fails to be a perfect code (respectively, a total perfect code) of $GC(G, g^{-1} S^\beta g, \alpha^\beta)$.

---

### 4. Section 2 Second Product Proposition (`main.tex:340-343`): Factor Total Perfect Codes Required

- **Source statement** (`arXiv:2401.11180`, `main.tex:340-343`): States that if $H_1$ is a subgroup perfect code of $GC(G_1, S_1, \alpha_1)$ and $H_2$ is a subgroup perfect code of $GC(G_2, S_2, \alpha_2)$, then $H_1 \times H_2$ is a subgroup total perfect code of $GC(G_1 \times G_2, S_1 \times S_2, \bar{\alpha})$ where $T_1 = S_1 \times S_2$.
- **Note**: In $GC(G_1 \times G_2, S_1 \times S_2, \bar{\alpha})$, two vertices $(u_1, u_2)$ and $(v_1, v_2)$ are adjacent if and only if $u_1 \sim v_1$ in $GC(G_1, S_1, \alpha_1)$ and $u_2 \sim v_2$ in $GC(G_2, S_2, \alpha_2)$. If $H_1$ is a perfect code, $H_1$ is an independent set, so no vertex $(h_1, h_2) \in H_1 \times H_2$ has any neighbor in $H_1 \times H_2$. By contrast, if $H_1$ and $H_2$ are *total* perfect codes of their respective factor graphs, then $H_1 \times H_2$ is indeed a total perfect code of $GC(G_1 \times G_2, S_1 \times S_2, \bar{\alpha})$.
- **Formalized resolution & counterexample**:
  - `Papers.arxiv_2401_11180.isTotalPerfectCode_prod_of_isTotalPerfectCode`, `isTotalPerfectCode_subgroup_prod`, and `IsSubgroupTotalPerfectCode.prod` (`SymmetryAndProduct.lean`) formalize the direct-product theorem assuming `IsTotalPerfectCode` / `IsSubgroupTotalPerfectCode` on each factor.
  - `Papers.arxiv_2401_11180.sec2_product_totalPerfectCode_counterexample` (`Counterexamples.lean`) provides a counterexample to the literal perfect-code hypothesis on `Multiplicative (ZMod 4) × Multiplicative (ZMod 4)`.

---

### 5. Minor Typographic Notes and Natural Generalizations

- **Corollary 2.19 (`main.tex:474-477`, label `cor2`)**: Assumes $H$ is a characteristic subgroup of $G$. Because $H \subseteq \omega_\alpha(G)$ and $H = \omega_\alpha(G)$ already imply $\alpha(H) = H$ when $\alpha^2 = \mathrm{id}$, `isSubgroupPerfectCode_iff_eq_omegaSet_and_forall` (`AbelianSubgroupCodes.lean`) holds for arbitrary subgroups $H \le G$ without requiring $H$ to be characteristic.
- **Corollary 2.20 (`main.tex:480-489`, label `cor4`)**: Line 482 ("Then $H$ is subgroup perfect code of $G$") refers to the ordinary Cayley case $\alpha = \mathrm{id}$, formalized as `isSubgroupPerfectCode_one_of_odd` (`AbelianSubgroupCodes.lean`); `cor4_odd_order_inv_counterexample` (`Counterexamples.lean`) shows that an odd-order subgroup of an abelian group need not be a subgroup perfect code with respect to inversion $\iota$. Lines 483 and 488 print $\omega_\alpha(G)$ where the proof uses the inversion automorphism $\iota(g) = g^{-1}$; `isSubgroupPerfectCode_mulEquivInv_iff_of_odd` states `MulAut.omegaSet (MulEquiv.inv G)`.
- **Proposition 2.21 (`main.tex:491-501`, label `pro5`)**: Line 500 writes $\{e\} \cap S_1$ as a typographic slip for $\{e\} \cup S_1$; `isSubgroupPerfectCode_subgroupOf` (`AbelianSubgroupCodes.lean`) uses `insert 1 S₁`.
- **Generalizations beyond `[Finite G]`**: Several results whose paper proofs are purely algebraic or coset-theoretic (`isPerfectCode_genCayley_iff_partition`, `isPerfectCode_subgroup_iff`, Propositions 2.10–2.12, the direct-product theorems, Theorem 2.17 `isSubgroupPerfectCode_iff_of_commGroup`, Proposition 2.21 `isSubgroupPerfectCode_subgroupOf`, and Section 3 `isTotalPerfectCode_genCayley_iff_partition` / `isTotalPerfectCode_subgroup_iff`) are proved in `Papers.arxiv_2401_11180` without requiring `[Finite G]`.

## Source & Attribution

- **Title**: *Generalized Cayley graphs and perfect code*
- **Author(s)**: Liao Qianfen, Liu Weijun
- **Copyright**: Copyright © 2024 Liao Qianfen, Liu Weijun (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.11180 (`arXiv:2401.11180v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes the mathematical definitions, lemmas, propositions, theorems, corollaries, and formalizable remarks of Liao Qianfen and Liu Weijun, *Generalized Cayley graphs and perfect code* (`arXiv:2401.11180`, staged in `main.tex` without a version suffix in `SOURCE_LICENSE.txt`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorem axioms and zero assumed open-conjecture hypotheses.

All results are stated on canonical shared carriers across `Mathlib`, `TauCeti`, and `PaperLib`:
- Graphs and code predicates: `SimpleGraph`, `SimpleGraph.genCayley`, `SimpleGraph.IsPerfectCode`, and `SimpleGraph.IsTotalPerfectCode`.
- Groups, automorphisms, and transversals: `Group`, `CommGroup`, `MulAut`, `MulAut.omegaSet`, `MulAut.antiFixedSet`, `MulAut.genCayleyInvolutiveSet`, `MulAut.genCayleyNonInvolutiveSet`, `MulAut.IsGenCayleySubset`, `TauCeti.fixedSubgroup`, `Subgroup.IsComplement`, and `Subgroup.normalizer`.

Several minor statement discrepancies in `arXiv:2401.11180` (empty-set edge cases in Lemma 2.1(iii), nonempty intersection identities `= {1}` vs. `= ∅` in Lemma 2.4(iii) and the Section 3 proposition, omitted `g⁻¹ · g` subgroup conjugation in Proposition 2.12 and its Section 3 total-perfect-code analogue, factor total-perfect-code hypotheses in the second Section 2 product proposition, and typographic slips in Corollary 2.20 and Proposition 2.21) are repaired and accompanied by compiling finite-group counterexamples; see `## Formalization Notes` and `Papers/arxiv_2401_11180/Counterexamples.lean`.

## Module Structure

- `Papers/arxiv_2401_11180.lean`: Umbrella export module re-exporting all formalization and counterexample modules inside `namespace Papers.arxiv_2401_11180`.
- `Papers/arxiv_2401_11180/SubsetPerfectCode.lean`: Subgroup perfect code and total perfect code predicates (`IsSubgroupPerfectCode`, `IsSubgroupTotalPerfectCode`), generalized Cayley transversals (`IsGenCayleyTransversal`), subset neighbor/covering/independence/partition equivalences (Lemmas 2.1–2.4), subgroup `α`-invariance (Proposition 2.5), right and left coset transversal characterizations (Corollary 2.6 and Remark), and non-involutive generator constraints (Section 2 Remark).
- `Papers/arxiv_2401_11180/SymmetryAndProduct.lean`: Fixed-subgroup conjugation and automorphism transport of subgroup perfect codes (Propositions 2.10–2.12), product automorphism sets (Lemma 2.13), and direct-product constructions for subgroup perfect codes and subgroup total perfect codes.
- `Papers/arxiv_2401_11180/AbelianSubgroupCodes.lean`: Abelian omega subgroup (`omegaSubgroup`), odd-order and general abelian subgroup perfect code characterizations (Proposition 2.16, Theorem 2.17, Remark 2.18, Corollaries 2.19–2.20), and restriction to `α`-invariant intermediate subgroups and normalizers (Proposition 2.21 and Corollary 2.22).
- `Papers/arxiv_2401_11180/TotalPerfectCode.lean`: Section 3 subset partition and finite TFAE characterizations for total perfect codes, subgroup right/left coset transversal equivalences, conjugation and automorphism stability, and a finite group witness (`Multiplicative (ZMod 2 × ZMod 2)`) where a subgroup total perfect code is not `α`-invariant.
- `Papers/arxiv_2401_11180/Counterexamples.lean`: Compiling finite-group counterexamples for every statement discrepancy in `## Formalization Notes`.
- `Papers/arxiv_2401_11180/Witnesses.lean`: Concrete non-degenerate intended-domain joint-satisfiability witnesses on finite groups with nontrivial involutory automorphisms for the main definitions and theorems.

Reusable paper-independent theory for generalized Cayley graphs (`PaperLib/Combinatorics/SimpleGraph/GeneralizedCayley.lean`) and total perfect codes (`PaperLib/Combinatorics/TotalDomination/PerfectCode.lean`) lives in `PaperLib/`.
