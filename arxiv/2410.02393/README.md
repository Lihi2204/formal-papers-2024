# An Arad and Fisman's Theorem on Products of Conjugacy Classes Revisited

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Antonio Beltrán, María José Felipe, and Carmen Melchor**, *An Arad and Fisman's theorem on products of conjugacy classes revisited* (`arXiv:2410.02393v1`).

## Source & Attribution

- **Title**: *An Arad and Fisman's theorem on products of conjugacy classes revisited*
- **Author(s)**: Antonio Beltrán, María José Felipe, Carmen Melchor
- **Copyright**: Copyright © 2024 Antonio Beltrán, María José Felipe, Carmen Melchor (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.02393 (`arXiv:2410.02393v1`); arXiv math.GR (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable theorem and lemma in `arXiv:2410.02393v1` (Theorems A, B, C, 2.1(a)–(b), and 3.1, together with Lemmas 2.2 and 2.3(i)–(iii)) is formalized in `namespace Papers.arxiv_2410_02393` on Mathlib's `Group`, `Finite`, `Subgroup`, `ConjClasses`, and `MonoidAlgebra` carriers, accompanied by concrete finite non-abelian witnesses (`Equiv.Perm (Fin 3)`, the order-`21` Frobenius group $\mathbb{Z}_7 \rtimes \mathbb{Z}_3$, and `DihedralGroup 5` of order `10`):

- **Theorem C** (`theorem_C`, `theorem_C_mulInvCarrier`, `theorem_C_classSum_multiplicities`, `theorem_C_sq_eq_union`): if $A$ is a conjugacy class of a finite group $G$ satisfying $A A^{-1} = 1 \cup A \cup A^{-1}$, then $\langle A \rangle = A A^{-1}$ is an elementary abelian $p$-group for some prime $p$.
- **Theorem 2.1(a)–(b)** (`theorem_2_1_a`, `theorem_2_1_b`), using Guralnick–Navarro coset solvability (`PaperLib.GroupTheory.Coset.ConjugateCoset`) for part (a), and proving part (b) directly via character restriction to $p$-group extensions (`PaperLib.RepresentationTheory.CharacterTable.PGroupExtension`), Thompson's character-degree normal $p$-complement theorem (`PaperLib.RepresentationTheory.CharacterTable.Thompson`), and `Subgroup.isPNilpotent_of_forall_mem_isConj_mul` without appealing to the Classification of Finite Simple Groups.
- **Lemma 2.2** (`lemma_2_2`, `lemma_2_2_isRealClass`, `lemma_2_2_mulInvCarrier`) and **Lemma 2.3(i)–(iii)** (`lemma_2_3_i`, `lemma_2_3_ii`, `lemma_2_3_iii`) in $\mathbb{C}[G]$.
- **Theorems A, B, and 3.1** (`theorem_A`, `theorem_3_1_structure`, `theorem_3_1`, `theorem_B_closure_eq`, `theorem_B_eq_of_mul_eq_inv_union`, `theorem_B`), including class equality $A = B$ whenever $A B = A^{-1} \cup B$ and $A \neq A^{-1}$.
- **Concrete non-vacuity witnesses**: `permThreeCycleClass_theorem_C` ($S_3$), `group21ClassA_theorem_C`, `group21ClassA_theorem_3_1_witness`, `group21ClassA_theorem_B_witness` ($\mathbb{Z}_7 \rtimes \mathbb{Z}_3$ of order $21$), and `dihedralFive_mul_eq_union`, `dihedralFive_witness` ($D_{10}$ of order $10$).
- **Post-proof prose remarks**: the additional `GAP` `SmallGroups` catalog illustrations (`Id(1176, 213)`, `Id(108, 15)`, `Id(168, 43)`) and the metacyclic family remark in the unnumbered prose paragraphs after the proofs of Theorems A and B (`main.tex`, lines 286–290 and 379) are not separately modeled beyond the concrete $S_3$, order-$21$, and $D_{10}$ witnesses above.

## Section-to-Module Mapping

| Source section / statement (`arXiv:2410.02393v1`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| §2, Theorem 2.1(a)–(b) (`main.tex:121–128`) | `Papers/arxiv_2410_02393/Preliminaries.lean` | `theorem_2_1_a`, `theorem_2_1_b`, `forall_mem_isConj_leftCoset_iff`, `forall_mem_isConj_smul_iff` |
| §2, Lemma 2.2 (`main.tex:133–135`) | `Papers/arxiv_2410_02393/Preliminaries.lean` | `lemma_2_2`, `lemma_2_2_isRealClass`, `lemma_2_2_mulInvCarrier` |
| §2, Class-sum pairing & Lemma 2.3(i)–(iii) (`main.tex:137–147`) | `Papers/arxiv_2410_02393/Preliminaries.lean` | `classSumPairing`, `lemma_2_3_i`, `lemma_2_3_ii`, `lemma_2_3_iii` |
| §1 & §3, Theorem C & examples (`main.tex:101–103, 154–228`) | `Papers/arxiv_2410_02393/TheoremC.lean` | `theorem_C`, `theorem_C_mulInvCarrier`, `theorem_C_classSum_multiplicities`, `theorem_C_sq_eq_union`, `permThreeCycleClass_theorem_C`, `group21ClassA_theorem_C` |
| §1 & §3, Theorem A & $D_{10}$ example (`main.tex:91, 233–286`) | `Papers/arxiv_2410_02393/TheoremA.lean` | `theorem_A`, `dihedralFive_mul_eq_union`, `dihedralFive_witness` |
| §3, Theorem 3.1 (`main.tex:295–298`) | `Papers/arxiv_2410_02393/Theorem31.lean` | `theorem_3_1`, `theorem_3_1_structure`, `isPNilpotent_of_normal_of_quotient_isPGroup`, `group21ClassA_theorem_3_1_witness` |
| §1 & §3, Theorem B (`main.tex:95, 301–377`) | `Papers/arxiv_2410_02393/TheoremB.lean` | `theorem_B`, `theorem_B_closure_eq`, `theorem_B_eq_of_mul_eq_inv_union`, `group21ClassA_theorem_B_witness` |
| Paper umbrella | `Papers/arxiv_2410_02393.lean` | Re-exports all modules above |
