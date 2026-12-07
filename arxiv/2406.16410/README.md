# Perfectly Clustering Words and Iterated Palindromes over a Ternary Alphabet

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Authors:** Mélodie Lapointe, Nathan Plourde-Hébert  
**Source:** EPTCS 403, 2024, pp. 134–138 (`arXiv:2406.16410v1`, DOI: `10.4204/EPTCS.403.28`)  
**Namespace:** `Papers.arxiv_2406_16410`  
**Umbrella module:** [Papers/arxiv_2406_16410.lean](Papers/arxiv_2406_16410/)

This Lean 4 formalization covers every compiled definition, example, lemma, proposition, and open conjecture from `gascom_Lapointe.tex` (`arXiv:2406.16410v1`), together with complete self-contained proofs of the external `[PS2008]` length-$2$ factor classification (Lemma `\ref{2-factors}`), the `[MRS2003]` binary structural theorem, and the `[LR2024]` ternary characterization (`pclSet` = ternary perfectly clustering Lyndon words with unique palindromic special factorizations).

## Source & Attribution

- **Title**: *Perfectly Clustering Words and Iterated Palindromes over a Ternary Alphabet*
- **Author(s)**: Mélodie Lapointe, Nathan Plourde-Hébert
- **Copyright**: Copyright © 2024 Mélodie Lapointe, Nathan Plourde-Hébert (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.16410 (`arXiv:2406.16410v1`); DOI: https://doi.org/10.4204/EPTCS.403.28; EPTCS 403, 2024, pp. 134–138
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):**
  - `Papers.arxiv_2406_16410.TernaryPalindromicIntersectionConjecture` is formalized as a `Prop` predicate capturing the open conjecture at the end of Section 4 (`gascom_Lapointe.tex:190-192`). Its backward direction is proved unconditionally (`Papers.arxiv_2406_16410.mem_P1Set_inter_P2Set_of_iteratedPal`), and the full equivalence is stated conditionally under an explicit `(h : TernaryPalindromicIntersectionConjecture)` hypothesis (`Papers.arxiv_2406_16410.mem_P1Set_inter_P2Set_iff_of_conjecture`).
  - The Section 2.2 `[LR2024]` characterization of ternary perfectly clustering Lyndon words (cited to an unrefereed submitted manuscript in `gascom_Lapointe.bbl`) is proved unconditionally from first principles under standard Lean axioms in `Papers.arxiv_2406_16410.PerfectlyClusteringCharacterization`.

## Formalization Notes

- **Section 4 Lemma proof completion (`gascom_Lapointe.tex:169-176`, `arXiv:2406.16410v1`):** The lemma statement itself ($\mathrm{Alph}(u) = A \implies \mathrm{Pal}(bu) \notin P_1 \land \mathrm{Pal}(bu) \notin P_2$) is true and proved unconditionally in `Papers.arxiv_2406_16410.iteratedPal_letB_not_mem_P1Set_and_P2Set`. The informal proof at `gascom_Lapointe.tex:175` argues that since $b$ separates every length-$2$ factor of $\mathrm{Pal}(bu)$, one has $ac \notin \mathrm{Fact}_2(\mathrm{Pal}(bu))$, and pairs this with $ac$ appearing in every candidate set of Lemma `\ref{2-factors}`; however, `Fact_2(Pal(bu))` being a subset of `Fact_2(w)` does not forbid `ac` in the outer word `w`, and indeed `[letA, letC]` belongs to all four candidate sets `twoFactorSet1..4` (`Papers.arxiv_2406_16410.letA_letC_mem_all_twoFactorSets`), so `ac ∉ Fact_2(Pal(bu))` alone does not rule out `Fact_2(w) ⊆ S_k`. In `Papers/arxiv_2406_16410/IteratedPalindromes.lean`, the proof uses the exact length-$2$ factor obstructions in the surrounding words: $\{ab, bb, bc, cb\} \subseteq \mathrm{Fact}_2(a\,\mathrm{Pal}(bu)\,b\,\pi_2\,c)$ (from $c \in u$, formalized as `twoFactor_obstruction_iteratedPal_letB_left`) and $\{ab, ba, bb, bc\} \subseteq \mathrm{Fact}_2(a\,\pi_1\,b\,\mathrm{Pal}(bu)\,c)$ (from $a \in u$, formalized as `twoFactor_obstruction_iteratedPal_letB_right`), neither of which is contained in any of `twoFactorSet1..4`.

## Modules

- `Papers/arxiv_2406_16410/Basic.lean` — Ternary alphabet `Fin 3` (`letA < letB < letC`), `parikhVector`, `alph`, `fact`, `factK`, `IsSpecialFactorization`, `IsPalindromicSpecialFactorization`, `HasPalindromicSpecialFactorization`, `pclSet` ($\mathcal{P}$), `P1Set`, `P2Set`, `thetaLetter`, `thetaWord`, `omegaWord`, `omegaWord_mem_pclSet_iff`, Lemma `\ref{theta}` (`P1Set_eq_theta_P2Set`), and concrete examples from Sections 2–4.
- `Papers/arxiv_2406_16410/TwoFactors.lean` — Lemma `\ref{2-factors}` (`[PS2008]`: `factK_two_subset_of_isPerfectlyClustering`, `cyclic_twoFactor_subset_of_isPerfectlyClustering`), factor-exclusion corollaries (`not_isPerfectlyClustering_of_twoFactors`, `not_isPerfectlyClustering_bcb_prefix`), and the forward binary `[MRS2003]` central two-palindrome structure theorem (`two_letter_lyndon_perfectlyClustering_structure`; converse proved via `List.isLyndon_and_isPerfectlyClustering_of_palindrome_of_isTwoPalindrome`).
- `Papers/arxiv_2406_16410/FreeGroupMorphisms.lean` — Free-group automorphisms `lambdaA`, `lambdaB`, `rhoB`, `rhoC` on `FreeGroup (Fin 3)`, word embedding `wordToFreeGroup`, reversal anti-equivalence `revFreeGroup`, positive-word steps `stepLamB`, `stepInvLamB`, `stepRhoB`, `stepInvRhoB`, `IsAcAbStar`, and the `abac` chain proving `{a,c}^* {a,b}^* ⊆ Pal⁻¹(P_1)` (`iteratedPal_mem_P1Set_of_isAcAbStar`).
- `Papers/arxiv_2406_16410/PclTwoFactors.lean` — Self-contained proof that every word in `pclSet` satisfies the length-$2$ factor classification of Lemma `\ref{2-factors}` (`factK_two_subset_of_mem_pclSet`).
- `Papers/arxiv_2406_16410/PositiveStepBWT.lean` — Palindrome, two-palindrome, Lyndonness, and Burrows–Wheeler invariance/reflection for `stepLamB` on `twoFactorSet1` and `stepRhoB` on `twoFactorSet3`.
- `Papers/arxiv_2406_16410/PerfectlyClusteringCharacterization.lean` — Full equivalence between `pclSet` and ternary perfectly clustering Lyndon words (`mem_pclSet_iff_isLyndon_and_isPerfectlyClustering`) plus uniqueness of palindromic special factorizations (`unique_palindromicSpecialFactorization_of_mem_pclSet`).
- `Papers/arxiv_2406_16410/IteratedPalindromes.lean` — Section 3 proposition (`P1Set_ne_P2Set`), Section 4 `bacab` witness (`ex_bacab_not_iteratedPal`), Proposition `\ref{P1}` (`iteratedPal_mem_P1Set_iff`), Section 4 lemma (`iteratedPal_letB_not_mem_P1Set_and_P2Set`), Proposition `\ref{P2}` (`iteratedPal_mem_P2Set_iff`), Section 4 intersection proposition (`iteratedPal_mem_P1Set_inter_P2Set_iff`), and the Section 4 conjecture (`TernaryPalindromicIntersectionConjecture`).

### Reusable Combinatorics on Words Library Foundations
- `PaperLib/Combinatorics/Words/BurrowsWheeler.lean` — General Burrows–Wheeler matrix/transform, conjugacy class size characterization of primitivity, order-isomorphism and strict-anti-monotone BWT transformations, and perfect clustering equivalences.
- `PaperLib/Combinatorics/Words/PalindromicClosure.lean` — Right palindromic closure `List.rightPalClosure`, iterated palindromization `List.iteratedPal`, two-palindromes `List.IsTwoPalindrome`, Justin morphisms `List.justinLeft` / `List.justinRight`, and separating-letter / two-letter central word theorems.
- `PaperLib/Combinatorics/Words/PalindromicBWT.lean` — Reversal conjugacy of two-palindromes, Justin-morphism invariance of Lyndonness and perfect clustering, and Lyndonness + perfect clustering of two-letter central words.

## Claim Coverage (`gascom_Lapointe.tex`)

| Paper Item | Source Location | Lean Declaration(s) |
|---|---|---|
| Ordered alphabet, Parikh vector, `Alph`, conjugates, Lyndon words, reversal, palindromes, `Fact`, `Fact_k` | §2.1 (`gascom_Lapointe.tex:66-86`) | `letA`, `letB`, `letC`, `parikhVector`, `alph`, `fact`, `factK`, `List.IsPrimitive`, `List.IsLyndon`, `List.Palindrome`, `List.IsRotated` |
| Special factorization, palindromic special factorization, $\mathcal{P}$, `acbcbbcbc` example | §2.2 (`gascom_Lapointe.tex:87-96`) | `IsSpecialFactorization`, `IsPalindromicSpecialFactorization`, `HasPalindromicSpecialFactorization`, `pclSet`, `ex_acbcbbcbc_mem_pclSet` |
| `[LR2024]` equivalence & uniqueness of palindromic special factorization | §2.2 (`gascom_Lapointe.tex:90-96`) | `mem_pclSet_iff_isLyndon_and_isPerfectlyClustering`, `isLyndon_and_isPerfectlyClustering_of_mem_pclSet`, `unique_palindromicSpecialFactorization_of_mem_pclSet` |
| `[MRS2003]` forward binary perfectly clustering central structure (converse in `PalindromicBWT.lean`) | §2.2 (`gascom_Lapointe.tex:98-99`) | `two_letter_lyndon_perfectlyClustering_structure`, `List.isLyndon_and_isPerfectlyClustering_of_palindrome_of_isTwoPalindrome` |
| Lemma `\ref{2-factors}` (`[PS2008]` length-2 factor sets) | §2.2 (`gascom_Lapointe.tex:101-111`) | `twoFactorSet1`..`twoFactorSet4`, `factK_two_subset_of_isPerfectlyClustering`, `cyclic_twoFactor_subset_of_isPerfectlyClustering`, `factK_two_subset_of_mem_pclSet` |
| Right palindromic closure, $\mathrm{Pal}$, `Pal(abba) = ababaababa` | §2.3 (`gascom_Lapointe.tex:113-117`) | `List.rightPalClosure`, `List.iteratedPal`, `ex_iteratedPal_abba` |
| Sets $P_1, P_2$ and Proposition $P_1 \neq P_2$ (`bcb ∈ P_2`, `bcb ∉ P_1`) | §3 (`gascom_Lapointe.tex:120-136`) | `P1Set`, `P2Set`, `ex_bcb_mem_P2Set`, `letB_letC_letB_not_mem_P1Set`, `P1Set_ne_P2Set` |
| Example `cac ∈ P_1 ∩ P_2` | §3 (`gascom_Lapointe.tex:138`) | `ex_cac_mem_P1Set_inter_P2Set` |
| Morphism $\theta$, antimorphism $\omega$, invariance of $\mathcal{P}$, Lemma `\ref{theta}` ($P_1 = \theta(P_2)$) | §3 (`gascom_Lapointe.tex:140-155`) | `thetaLetter`, `thetaWord`, `omegaWord`, `omegaWord_mem_pclSet_iff`, `P1Set_eq_theta_P2Set`, `P2Set_eq_theta_P1Set` |
| Example `bacab ∈ P_1` and `bacab ∉ im(Pal)` | §4 (`gascom_Lapointe.tex:159`) | `ex_bacab_mem_P1Set`, `ex_bacab_not_iteratedPal` |
| Proposition `\ref{P1}` ($\mathrm{Pal}(u) \in P_1 \iff u \in \{a,c\}^*\{a,b\}^*$) | §4 (`gascom_Lapointe.tex:161-167`) | `IsAcAbStar`, `lambdaA`, `lambdaB`, `rhoB`, `rhoC`, `exists_abac_chain_of_isAcAbStar`, `iteratedPal_mem_P1Set_of_isAcAbStar`, `isAcAbStar_of_iteratedPal_mem_P1Set`, `iteratedPal_mem_P1Set_iff` |
| Section 4 Lemma ($\mathrm{Alph}(u) = A \implies \mathrm{Pal}(bu) \notin P_1 \land \mathrm{Pal}(bu) \notin P_2$) | §4 (`gascom_Lapointe.tex:169-176`) | `iteratedPal_letB_not_mem_P1Set_and_P2Set`, `twoFactor_obstruction_iteratedPal_letB_left`, `twoFactor_obstruction_iteratedPal_letB_right` |
| Proposition `\ref{P2}` ($\mathrm{Pal}(u) \in P_2 \iff u \in \{a,c\}^*\{b,c\}^*$) | §4 (`gascom_Lapointe.tex:180-182`) | `IsAcBcStar`, `iteratedPal_mem_P2Set_iff` |
| Section 4 Proposition ($\mathrm{Pal}(u) \in P_1 \cap P_2 \iff u \in \{a,c\}^* b^*$) | §4 (`gascom_Lapointe.tex:185-187`) | `IsAcBStar`, `iteratedPal_mem_P1Set_inter_P2Set_iff` |
| Section 4 Conjecture ($w \in P_1 \cap P_2 \iff \exists u,\, \mathrm{Pal}(u) = w \land u \in \{a,c\}^* b^*$) | §4 (`gascom_Lapointe.tex:190-192`) | `TernaryPalindromicIntersectionConjecture`, `mem_P1Set_inter_P2Set_of_iteratedPal`, `mem_P1Set_inter_P2Set_iff_of_conjecture` |
