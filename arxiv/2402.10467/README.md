# Character covering number of $\mathrm{PSL}_2(q)$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Namrata Arvind and Saikat Panja, *"Character covering number of
$\mathrm{PSL}_2 (q)$"* (`arXiv:2402.10467`, submitted 2024-02-16), computing the character covering
number of $\mathrm{PSL}_2(F)$ for finite fields $F$ of cardinality $\#F \ge 8$.

## Formalization Notes

This note records every compiled statement in Namrata Arvind and Saikat Panja, *"Character
covering number of $\mathrm{PSL}_2 (q)$"* (`arXiv:2402.10467`, submitted 2024-02-16) that
differs mathematically under the paper's standing assumptions, together with the verified Lean 4
counterexamples and amended formulations proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2402_10467`. All line numbers refer
to the active compiled `.tex` files (`main.tex`, `intro.tex`, `prelim.tex`, `even.tex`, `odd.tex`).

### 1. Main Theorem, Abstract, and $q \equiv 3 \pmod{4}$ Covering Number

- **Source location**: `main.tex:105–108` (abstract), `intro.tex:30–32` (Theorem 1.1), and
  `odd.tex:186` (conclusion of Section 3.2.1).
- **Source statement**: For every prime power $q \ge 8$, the character covering number of
  $\mathrm{PSL}_2(q)$ is $4$ if $q = 2^{2m+1}$ for some $m$, and $3$ otherwise (and every
  nontrivial irreducible character $\chi$ satisfies $c(\chi^4) = \mathrm{Irr}(\mathrm{PSL}_2(q))$
  if $q = 2^{2m+1}$ and $c(\chi^3) = \mathrm{Irr}(\mathrm{PSL}_2(q))$ otherwise).
- **Discrepancy and repair**: For every prime power $q \equiv 3 \pmod{4}$ with $q \ge 8$ (hence
  $q \ge 11$), $q$ is odd and therefore not of the form $2^{2m+1}$, yet the two split cuspidal
  characters $\eta_1 = \psi'_-$ and $\eta_2 = \psi''_-$ of degree $(q - 1) / 2$ have zero
  self-pairing in the third power: $\langle \eta_1^3, \eta_1 \rangle = 0$ and
  $\langle \eta_2^3, \eta_2 \rangle = 0$ (whereas Table 3-1 in `odd.tex:161–164` lists
  $\frac{q-3}{4}$; the cross-pairings $\langle \eta_1^3, \eta_2 \rangle$ and
  $\langle \eta_2^3, \eta_1 \rangle$ equal $\frac{q-3}{4}$). Consequently $c(\eta_i^3) \neq
  \mathrm{Irr}(\mathrm{PSL}_2(q))$, while $c(\eta_i^4) = \mathrm{Irr}(\mathrm{PSL}_2(q))$ and
  every other nontrivial irreducible character covers at power $2$ or $3$. Thus the character
  covering number of $\mathrm{PSL}_2(q)$ ($q \ge 8$) is $4$ when $q \equiv 3 \pmod{4}$ or
  $q = 2^{2m+1}$, and $3$ otherwise.
- **Lean counterexamples**: `characterPairing_pslOddEta1_cube_eta1`,
  `characterPairing_pslOddEta2_cube_eta2`, `not_isPowerCovering_pslOddEta1_three`,
  `not_isPowerCovering_pslOddEta2_three`, and `characterCoveringNumber_psl_zmod_eleven_counterexample`
  (`OddCaseThreeModFour.lean`); `main_theorem_literal_counterexample` (`MainTheorem.lean`, on
  `PSL(2, ZMod 11)`).
- **Amended Lean theorems**: `isPowerCovering_pslOddEta1_four`,
  `isPowerCovering_psl_of_three_mod_four_four`, and `characterCoveringNumber_psl_of_three_mod_four`
  (`OddCaseThreeModFour.lean`); `main_theorem_psl`, `characterCoveringNumber_psl`,
  `characterCoveringNumber_psl_galoisField`, and
  `exists_nontrivial_not_isPowerCovering_three_of_three_mod_four` (`MainTheorem.lean`).

### 2. Matrix Representative $T(b)$ in Odd Characteristic

- **Source location**: `prelim.tex:7–9`.
- **Source definition**: $T(b) = \begin{pmatrix} ~ & 1 \\ 1 & \tau_0^b + \tau_0^{bq} \end{pmatrix}$.
- **Discrepancy and repair**: Over any field of characteristic $\neq 2$,
  $\det \begin{pmatrix} 0 & 1 \\ 1 & t \end{pmatrix} = -1 \neq 1$, so this matrix does not lie in
  $\mathrm{SL}_2(q)$. Replacing the $(1,2)$-entry by $-1$ gives
  $\begin{pmatrix} 0 & -1 \\ 1 & \tau_0^b + \tau_0^{bq} \end{pmatrix} \in \mathrm{SL}_2(q)$ with
  characteristic polynomial $X^2 - (\tau_0^b + \tau_0^{bq})X + 1$ (which also agrees with the
  printed matrix in characteristic $2$).
- **Counterexample and formalization**: `det_literal_matrix_T_eq_neg_one`,
  `det_literal_matrix_T_of_char_two`, `slCompanion`, and `pslRepT` (`ConjugacyClasses.lean`).

### 3. Symmetric Root-of-Unity Sum Lemmas

- **Source locations**: `even.tex:12` (Lemma 3.1), `odd.tex:15–18`
  (Lemma 3.2), and `odd.tex:193–203` (Lemma 3.3).
- **Discrepancies and repairs**:
  1. In `even.tex:12`, the second summand writes $(\epsilon^{tj})^{-b}$ (using the $(q-1)$-th root
     $\epsilon$) instead of $(\eta_0^{tj})^{-b}$. Disproved at $q = 8, j = 1, t = 9$ by
     `sum_roots_even_snd_literal_counterexample` and `exists_sum_roots_even_snd_literal_counterexample`;
     repaired by `sum_roots_even_snd` (`RootsOfUnitySums.lean`).
  2. In `odd.tex:15–18`, the second sum writes $(\epsilon^{tj})^{-b}$ instead of $(\eta_0^{tj})^{-b}$,
     and gives $\frac{q+1}{2}$ in the divisible branch $(tj, q+1) = q+1$, whereas the sum over
     $1 \le b \le (q-3)/4$ equals $\frac{q-3}{2}$ (reaching $\frac{q-1}{2}$ when the midpoint term
     $\eta_0^{\frac{q+1}{4}tj} = 1$ is added, or $\frac{q+1}{2}$ only if counted with multiplicity
     $2$). Disproved at $q = 11, j = 2, t = 6$ by `sum_roots_odd_three_snd_literal_counterexample`
     and `exists_sum_roots_odd_three_snd_literal_counterexample`; repaired by
     `sum_roots_odd_three_snd` and `sum_roots_odd_three_snd_add_quarter` (`RootsOfUnitySums.lean`).
  3. In `odd.tex:193–203`, the variable roles ($k, a$ vs. $j, b$) and primitive roots ($\eta, \epsilon_0$)
     are interchanged, the side conditions mix moduli ($(tk, q-1) \neq q+1$ and
     $\bigl(\frac{tj}{2}, \frac{q+1}{2}\bigr) \neq \frac{q-1}{2}$), and the divisible branch in the
     second display gives $\frac{q+1}{2}$ instead of $\frac{q-1}{2}$ (since $2 \cdot \frac{q-5}{4} + 2
     = \frac{q-1}{2}$). Disproved at $q = 9, k = 2, j = 2$ by
     `sum_roots_odd_one_fst_literal_counterexample`,
     `sum_roots_odd_one_snd_literal_counterexample`, and
     `exists_sum_roots_odd_one_literal_counterexamples`; repaired by `sum_roots_odd_one_eta`,
     `sum_roots_odd_one_eps_add_one`, and `sum_roots_odd_one_eps_add_two` (`RootsOfUnitySums.lean`).

### 4. Even-$q$ Multiplicity Formulas (`even.tex`)

- **Omitted $2k = k'$ branch (`even.tex:79–85`)**: The case split for
  $\langle (\psi_{q+1}^{(k)})^2, \psi_{q+1}^{(k')} \rangle$ tests only $2k + k' = q - 1$, omitting
  the branch $2k = k'$ (where $(q - 1) \mid (2k - k')$). Disproved on $\mathrm{PSL}_2(\mathbb{F}_8)$
  ($k = 1, k' = 2$) by `characterPairing_pslEvenPsiPlus_sq_literal_counterexample`; repaired by
  `characterPairing_pslEvenPsiPlus_sq_psiPlus` and `existsUnique_pslEvenPsiPlus_sq_two`
  (`EvenCase.lean`).
- **Intermediate polynomial (`even.tex:88`)**: The middle expression in
  $\langle (\psi_{q-1}^{(j)})^2, \psi_q \rangle = q(q+1)^2 - q(q^2 - q) + q(q - 1) = 0$ evaluates to
  $4q^2 \neq 0$ for all $q \ge 1$ (though the pairing itself is indeed $0$). Verified by
  `even_middle_display_counterexample` (`MainTheorem.lean`) and
  `characterPairing_pslEvenPsiMinus_sq_psiQ` (`EvenCase.lean`).
- **Omitted branches in $(\psi_{q-1}^{(j)})^3$ (`even.tex:106–109`)**: The formula for
  $\langle (\psi_{q-1}^{(j)})^3, \psi_{q-1}^{(j')} \rangle$ accounts only for $(3j + j', q + 1) =
  q + 1$, omitting the diagonal $j = j'$ (which contributes $+3$) and the difference condition
  $3j = j' \lor 3j = q + 1 + j'$ (which contributes $+1$). Disproved on $\mathrm{PSL}_2(\mathbb{F}_8)$
  ($j = j' = 1$, where $3j + j' = 4 \neq 9$ yet the pairing is $7 \neq 4$) by
  `characterPairing_pslEvenPsiMinus_cube_literal_counterexample`; repaired by
  `characterPairing_pslEvenPsiMinus_cube_psiMinus` (`EvenCase.lean`).

### 5. Odd $q \equiv 3 \pmod{4}$ Computations and Table 3-1 (`odd.tex`)

- **Modulus and missing $2k = k'$ branch for $(\psi_{q+1}^{(k)})^2$ (`odd.tex:45, 63, 102`)**: Lines
  45 and 63 test $2k \pm k' = q + 1$ instead of modulus $q - 1$, and line 102 writes $2k - k' =
  q - 1$ rather than $2k = k'$; the pairing $\langle (\psi_{q+1}^{(k)})^2, \psi_{q+1}^{(k')} \rangle$
  is $3$ iff $2k + k' = q - 1 \lor 2k = k'$ and $2$ otherwise. Disproved on
  $\mathrm{PSL}_2(\mathbb{F}_{11})$ by `characterPairing_pslOddPsiPlus_sq_literal_counterexample`;
  repaired by `characterPairing_pslOddPsiPlus_sq_psiPlus` and
  `existsUnique_pslOddPsiPlus_sq_three_of_three_mod_four` (`OddCaseThreeModFour.lean`).
- **Omitted $2j = j'$ branch and split cuspidal pairings of $(\psi_{q-1}^{(j)})^2$
  (`odd.tex:69–98, 103, 160`)**: Line 103 defines $j'$ via $2j \pm j' = q + 1$ rather than
  $2j + j' = q + 1 \lor 2j = j'$ (and when $4j = q + 1$, which occurs whenever $q \equiv 7
  \pmod{8}$ at $j = (q + 1) / 4$, no even $j'$ with $2 \le j' \le (q - 3) / 2$ satisfies
  $2j + j' = q + 1 \lor 2j = j'$, so every $\psi_{q-1}^{(j')}$ pairing equals $2$ and Table 3-1's
  $\psi_{q-1}^{(j')}$ column value $1$ has no index in range). Furthermore, lines 69–98 compute
  $\langle (\psi_{q-1}^{(j)})^2, \psi'_- \rangle = 2$ (using an unnormalized class sum and assuming
  $\eta_0^{2j}$ has exact order $(q+1)/4$), whereas Table 3-1 (`odd.tex:160`) lists $1$
  unconditionally; in fact, $\langle (\psi_{q-1}^{(j)})^2, \eta_i \rangle$ equals $0$ when
  $4j = q + 1$ (e.g. $q = 23, j = 6$; its cube still covers `Irr(PSL(2, F))`) and $1$ otherwise.
  Disproved on $\mathrm{PSL}_2(\mathbb{F}_{11})$ ($j = 2, j' = 4$) and
  $\mathrm{PSL}_2(\mathbb{F}_{23})$ ($j = 6$) by
  `characterPairing_pslOddPsiMinus_sq_eta1_zmod_eleven_counterexample`,
  `characterPairing_pslOddPsiMinus_sq_psiMinus_zmod_eleven_counterexample`, and
  `characterPairing_pslOddPsiMinus_sq_eta1_zmod_twenty_three_counterexample`; repaired by
  `characterPairing_pslOddPsiMinus_sq_psiMinus`, `characterPairing_pslOddPsiMinus_sq_eta1`,
  `characterPairing_pslOddPsiMinus_sq_eta2`, and
  `isPowerCovering_pslOddPsiMinus_three_of_three_mod_four` (`OddCaseThreeModFour.lean`).
- **Table 3-1 rows 3–4 (`odd.tex:161–164`)**: Lists $\langle (\psi'_-)^3, \psi'_- \rangle =
  \langle (\psi''_-)^3, \psi''_- \rangle = \frac{q-3}{4}$; the true values are $0$, leading to the
  covering-number repair in Section 1 above.

### 6. Odd $q \equiv 1 \pmod{4}$ Pairings and Table 3-2 (`odd.tex`)

- **Table 3-2 row 1 (`odd.tex:242–247, 258, 272`)**: States
  $\langle (\psi_{q+1}^{(k)})^2, \psi'_+ \rangle = \langle (\psi_{q+1}^{(k)})^2, \psi''_+ \rangle = 1$
  unconditionally; the pairing is $2$ when $4k = q - 1$ (which occurs whenever $q \equiv 1 \pmod{8}$)
  and $1$ otherwise. Also line 247 writes $2k - k' = q - 1$ instead of $2k = k'$, line 258
  switches notation to $k''$ and writes $2k - k'' = q - 1$ instead of $2k = k''$, and when
  $4k = q - 1$ no even index $k''$ with $2 \le k'' \le (q - 5) / 2$ satisfies $2k + k'' = q - 1
  \lor 2k = k''$. Disproved on $\mathrm{PSL}_2(\mathbb{F}_{17})$ ($k = 4$) and
  $\mathrm{PSL}_2(\mathbb{F}_{13})$ ($k = 2, k' = 4$) by
  `characterPairing_pslOddPsiPlus_sq_xi_literal_counterexample` and
  `characterPairing_pslOddPsiPlus_sq_psiPlus_literal_counterexample`; repaired by
  `characterPairing_pslOddPsiPlus_sq_psiPlus_of_one_mod_four`,
  `characterPairing_pslOddPsiPlus_sq_xi1_of_one_mod_four`,
  `characterPairing_pslOddPsiPlus_sq_xi2_of_one_mod_four`, and
  `existsUnique_pslOddPsiPlus_sq_three_of_one_mod_four` (`OddCaseOneModFour.lean`).
- **Covering exponent of $\psi_{q+1}^{(k)}$ (`odd.tex:249`)**: States *"Hence the character
  covering number for $\psi_{q+1}^{(k)}$ is equal to 3."* Because $(\psi_{q+1}^{(k)})^2$ already
  contains every irreducible character of $\mathrm{PSL}_2(q)$ while $(\psi_{q+1}^{(k)})^1$ is
  irreducible and therefore does not cover $\mathrm{Irr}(\mathrm{PSL}_2(q))$, its covering
  exponent is $e(\psi_{q+1}^{(k)}) = 2 \neq 3$. Disproved on $\mathrm{PSL}_2(\mathbb{F}_{13})$
  ($k = 2$) by `characterPairing_pslOddPsiPlus_sq_psiPlus_literal_counterexample`
  (`coveringExponent ... = 2`) and proved for all $q \equiv 1 \pmod{4}$ and even
  $2 \le k \le (q - 5)/2$ by `coveringExponent_pslOddPsiPlus_of_one_mod_four`
  (`OddCaseOneModFour.lean`).
- **Table 3-2 row 2 (`odd.tex:258, 273`)**: Defines $j''$ via $2j \pm j'' = q + 1$ instead of
  $2j + j'' = q + 1 \lor 2j = j''$. Disproved on $\mathrm{PSL}_2(\mathbb{F}_{13})$ ($j = 2, j' = 4$)
  by `characterPairing_pslOddPsiMinus_sq_psiMinus_literal_counterexample`; repaired by
  `characterPairing_pslOddPsiMinus_sq_psiMinus_of_one_mod_four` and
  `existsUnique_pslOddPsiMinus_sq_one_of_one_mod_four` (`OddCaseOneModFour.lean`).
- **Table 3-2 row 4 (`odd.tex:275`)**: Repeats row 3's $\psi'_+, \psi''_+$ entries verbatim, giving
  $\langle (\psi''_+)^3, \psi'_+ \rangle = \frac{q+7}{4}$ and $\langle (\psi''_+)^3, \psi''_+ \rangle = 1$;
  the actual pairings are $\langle (\psi''_+)^3, \psi'_+ \rangle = 1$ and
  $\langle (\psi''_+)^3, \psi''_+ \rangle = \frac{q+7}{4}$. Disproved on
  $\mathrm{PSL}_2(\mathbb{F}_9)$ by `characterPairing_pslOddXi2_cube_literal_counterexample`;
  repaired by `characterPairing_pslOddXi2_cube_xi1_of_one_mod_four` and
  `characterPairing_pslOddXi2_cube_xi2_of_one_mod_four` (`OddCaseOneModFour.lean`).

## Source & Attribution

- **Title**: *Character covering number of $\mathrm{PSL}_2 (q)$*
- **Author(s)**: Namrata Arvind, Saikat Panja
- **Copyright**: Copyright © 2024 Namrata Arvind, Saikat Panja (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.10467v1 (`arXiv:2402.10467v1`); arXiv math.GR (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Formalization Notes

- **Formalized coverage**: All compiled mathematical definitions, background character-table and
  conjugacy-class constructions, root-of-unity sum lemmas (Lemma 3.1, Lemma 3.2, Lemma 3.3),
  Section 3 character-power multiplicity tables, and the main theorem (Theorem 1.1) for
  $\#F \ge 8$ are formalized in amended form in Lean 4 (`namespace Papers.arxiv_2402_10467`).
- **Amended Theorem 1.1 (`## Formalization Notes`)**: The source preprint states in the abstract
  (`main.tex:105–108`), Theorem 1.1 (`intro.tex:30–32`), and Section 3.2.1 (`odd.tex:186`) that the
  character covering number of $\mathrm{PSL}_2(q)$ ($q \ge 8$) is $4$ when $q = 2^{2m+1}$ and $3$
  otherwise. When $q \equiv 3 \pmod{4}$ ($q \ge 11$), however, the split cuspidal characters
  $\eta_1, \eta_2$ of degree $(q-1)/2$ satisfy $\langle \eta_i^3, \eta_i \rangle = 0$ and cover
  only at power $4$, so the character covering number is $4$ whenever $\#F \equiv 3 \pmod{4}$ or
  $\#F = 2^{2m+1}$, and $3$ otherwise (`main_theorem_psl`, `characterCoveringNumber_psl`, disproved
  on `PSL(2, ZMod 11)` by `main_theorem_literal_counterexample`). Additional formalization notes on
  the matrix $T(b)$, root-of-unity sums, and intermediate tables appear in
  [Formalization Notes](#formalization-notes).

## Main Theorems

* `Papers.arxiv_2402_10467.main_theorem_psl` and
  `Papers.arxiv_2402_10467.characterCoveringNumber_psl` (`MainTheorem.lean`): for any finite field
  `F : Type*` with `8 ≤ Fintype.card F`, `PSL(2, F)` is simple,
  `characterCoveringNumber PSL(2, F) = 4 ↔ Fintype.card F % 4 = 3 ∨ ∃ m : ℕ, Fintype.card F = 2 ^ (2 * m + 1)`,
  and `characterCoveringNumber PSL(2, F) = 3` otherwise.
* `Papers.arxiv_2402_10467.characterCoveringNumber_psl_galoisField` (`MainTheorem.lean`):
  specialization to `GaloisField p r` (`8 ≤ p ^ r`), yielding `4` iff `p ^ r % 4 = 3 ∨ (p = 2 ∧ Odd r)`
  and `3` otherwise.
* `Papers.arxiv_2402_10467.isPowerCovering_psl_three`,
  `Papers.arxiv_2402_10467.isPowerCovering_psl_four`, and
  `Papers.arxiv_2402_10467.exists_nontrivial_not_isPowerCovering_three_of_three_mod_four`
  (`MainTheorem.lean`): uniform power-covering theorems for all faithful (equivalently, nontrivial)
  irreducible complex characters and sharp counterexample family for `#F ≡ 3 (mod 4)`.
* `Papers.arxiv_2402_10467.characterCoveringNumber_eq_of_mulEquiv` and
  `Papers.arxiv_2402_10467.pslMulEquivOfRingEquiv` (`MainTheorem.lean`): arbitrary-universe
  group-isomorphism invariance of character covering numbers and ring-isomorphism functoriality on
  `PSL(2, F)`.
* Concrete intended-domain witnesses across all four prime-power regimes (`MainTheorem.lean`):
  `q = 8` (`characterCoveringNumber_psl_galoisField_two_three`), `q = 16`
  (`characterCoveringNumber_psl_galoisField_two_four`), `q = 9`
  (`characterCoveringNumber_psl_galoisField_three_two`), and `q = 11`
  (`characterCoveringNumber_psl_zmod_eleven`), alongside the `S₃` benchmark
  `characterCoveringNumber_perm_fin_three` (`CoveringNumber.lean`).

## Shared Carriers and Module Map

The formalization builds directly on canonical shared carriers for `PSL(2, F)` / `SL(2, F)` /
`PGL(2, F)`, finite fields (`GaloisField`, `FiniteField.Extension`), complex finite-dimensional
representations (`FDRep ℂ G`), irreducible character enumeration and constituents
(`TauCeti.irreducibleCharacters`, `PaperLib.RepresentationTheory.CharacterTable.Constituents`),
the character table of $\mathrm{GL}_2(F)$ (`TauCeti.RepresentationTheory.CharacterTable.GL2.*`),
and index-$2$ Clifford/Gallagher splitting (`PaperLib.RepresentationTheory.Induction.Gallagher`).

* `Papers/arxiv-2402.10467.lean`: public umbrella exporting all 13 paper modules.
* `Papers/arxiv-2402.10467/RootsOfUnitySums.lean`: general symmetric root-of-unity sum engine and
  repaired specializations for $q$ even, $q \equiv 3 \pmod{4}$, and $q \equiv 1 \pmod{4}$.
* `Papers/arxiv-2402.10467/CoveringNumber.lean`: `IsFaithfulCharacter`, `IsPowerCovering`,
  `coveringExponent`, `characterCoveringNumber`, simple-group reduction, monotonicity lemmas, and
  `S₃` benchmark.
* `Papers/arxiv-2402.10467/ConjugacyClasses.lean`,
  `Papers/arxiv-2402.10467/ConjugacyClassesClassification.lean`, and
  `Papers/arxiv-2402.10467/ConjugacyClassesOddClassification.lean`: order of $\mathrm{PSL}_2(F)$,
  quadratic-extension generators, explicit representatives (`I, N, N', S(a), T(b)`), class sizes,
  and complete bijections onto `ConjClasses PSL(2, F)`.
* `Papers/arxiv-2402.10467/CharacterTableEven.lean`: irreducible complex representations and
  complete character table of $\mathrm{PSL}_2(F)$ in characteristic $2$, faithfulness criterion, and
  class-weighted character pairing.
* `Papers/arxiv-2402.10467/CharacterTableOddDescent.lean`,
  `Papers/arxiv-2402.10467/CharacterTableOddSplit.lean`, and
  `Papers/arxiv-2402.10467/CharacterTableOdd.lean`: center-trivial descent from
  $\mathrm{GL}_2(F)$ to $\mathrm{PSL}_2(F)$, outer conjugation action, Clifford/Gallagher
  index-$2$ splitting for $\eta_1, \eta_2$ and $\xi_1, \xi_2$, complete odd-$q$ character tables
  (Tables 2-2 and 2-3), and class-weighted pairing formulas.
* `Papers/arxiv-2402.10467/EvenCase.lean`: Section 3.1 ($q$ even), repaired omitted branches, and
  char-$2$ covering number.
* `Papers/arxiv-2402.10467/OddCaseOneModFour.lean`: Section 3.2 Case II ($q \equiv 1 \pmod{4}$),
  repaired Table 3-2, and covering number $3$.
* `Papers/arxiv-2402.10467/OddCaseThreeModFour.lean`: Section 3.2 Case I ($q \equiv 3 \pmod{4}$),
  repaired Table 3-1, and covering number $4$.
* `Papers/arxiv-2402.10467/MainTheorem.lean`: isomorphism invariance, reduction from arbitrary
  `F : Type*` to `GaloisField (ringChar F) r`, amended Theorem 1.1, and regime witnesses.

## Verification

Verified on the frozen repository `HEAD` using:

- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system 'Papers.arxiv_2402_10467'`
- `lake exe axioms --module 'Papers.arxiv_2402_10467'`
