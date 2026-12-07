# Reversibility of rings with respect to the Zhou Radical (`arXiv:2405.08942v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tugce Pekacar Calci and Serhat Emirhan Soycan, *"Reversibility of rings
with respect to the Zhou Radical"* (`arXiv:2405.08942v1`), proved entirely under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem
axioms.

## Scope & Summary

Every compiled definition, theorem, proposition, lemma, corollary, remark, and example in
`main.tex` (Sections 1–3) is formalized in
`namespace Papers.arxiv_2405_08942` on canonical shared carriers (`Ring.jacobson`,
`TauCeti.socle`, `TauCeti.IsEssential`, `Module.singularSubmodule`, `Module.IsSingular`,
`TwoSidedIdeal`, `Ring.IsReversible`, `Ring.IsSymmetric`, `IsReduced`, `Ring.IsIdempotentCentral`,
`Ring.leftAnnihilator`, `Ring.rightAnnihilator`, `IsIdempotentElem.Corner`, `Ring.doubleCommutant`,
`PowerSeries`, `Algebra.MoritaPairing`, `FormalTriangular`, `Matrix.upperTriangularSubring`, and
`Matrix`), together with unconditional non-degenerate joint-hypothesis witnesses
(`nonvacuity_prop_2_8_upperTriangular_zmod_two`, `nonvacuity_upperTriangular_int_witnesses`,
`isDeltaArmendariz_int`, `isDeltaQuasipolar_and_isDeltaClean_zmod_four`, and
`nonvacuity_extensions_morita_triangular`).

Where a compiled claim in `arXiv:2405.08942v1` fails as literally stated (Propositions 2.13 and
2.14, the intermediate equality $e\delta(R)e = \delta(eRe)$ in the proof of Proposition 2.15,
Example 2.25, the Introduction's converse claim for upper triangular matrices, Lemmas 3.10 and
3.12, and Theorems 3.11 and 3.13), this formalization provides a formal counterexample under
standard Lean axioms together with the sharp corrected characterization (see
`## Formalization Notes` below). Two minor typographical slips in the source are also handled
silently without altering the intended mathematics: the missing word *"if"* in Proposition 2.8
(`main.tex:190`, matching the Introduction at `main.tex:67` and the proof at `main.tex:194-201`),
and writing $M_2(R)$ instead of $H_{(s,t)}(R) \subseteq M_3(R)$ in Lemma 3.8 (`main.tex:620`).

## Source & Attribution

- **Title**: *Reversibility of rings with respect to the Zhou Radical*
- **Author(s)**: Tugce Pekacar Calci, Serhat Emirhan Soycan
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2405.08942 (`arXiv:2405.08942v1`); arXiv math.RA (2024)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- [`Papers/arxiv_2405_08942.lean`](Papers/arxiv_2405_08942/): umbrella module exporting all eight
  submodules.
- [`Defs.lean`](Papers/arxiv_2405_08942/Defs.lean): $\delta$-small submodules (`IsDeltaSmall`, using canonical
  `Module.IsSingular`), right socle ideal $S_r$ (`rightSocleIdeal`), Zhou radical $\delta(R)$
  (`moduleZhouRadical`, `zhouRadical`, `zhouRadicalTwoSided`), and Theorem 2.1 (Zhou's five
  characterizations $R_1, \dots, R_5$).
- [`Basic.lean`](Papers/arxiv_2405_08942/Basic.lean): Remark 2.2 ($J(R/S_r) = \delta(R)/S_r$, $J(R) \subseteq \delta(R)$,
  $\delta(R) = R \iff R_R$ semisimple), surjective homomorphism functoriality, Lemma 2.3
  (semiprimeness of $\delta(R)$), Definition 2.4 (`IsDeltaReversible`, `IsJReversible`),
  Proposition 2.6, Theorem 2.7, and retraction transfer.
- [`Characterizations.lean`](Papers/arxiv_2405_08942/Characterizations.lean): Example 2.5 ($M_2(\mathbb{Z}_3)$),
  Proposition 2.8 and Corollary 2.9 (idempotents lifting modulo $\delta(R)$ and
  $eR(1-e) + (1-e)Re \subseteq \delta(R)$), Example 2.10 ($M_2(\mathbb{Z})$), Lemma 2.11
  (square-zero characterizations), Theorem 2.12 (annihilator characterizations), $\delta^\#(R)$
  (`zhouRadicalRad`), Example 2.16, Corollary 2.17, Proposition 2.18, and Corollary 2.19.
- [`IdealsProductsCorners.lean`](Papers/arxiv_2405_08942/IdealsProductsCorners.lean): Propositions 2.13 (ideals,
  counterexamples, and direct-summand / $I \cap \delta(R)$ repairs), 2.14 (direct products,
  infinite-product counterexample, and finite-product equivalence), and 2.15 (corners $eRe$,
  inclusion $e\delta(R)e \subseteq \delta(eRe)$, and strictness counterexample).
- [`ArmendarizCleanQuasipolar.lean`](Papers/arxiv_2405_08942/ArmendarizCleanQuasipolar.lean): Definition 2.20
  (`IsDeltaArmendariz`, `IsDeltaLinearArmendariz`), Proposition 2.21, Theorem 2.22
  (`IsDeltaClean`), Lemma 2.23 (`IsDeltaSpectralIdempotent`), Corollary 2.24
  (`IsDeltaQuasipolar`, both proofs), and Example 2.25 ($p = 2$ disproof, $p = 3$ and $\mathbb{Z}$
  repairs).
- [`ExtensionsMorita.lean`](Papers/arxiv_2405_08942/ExtensionsMorita.lean): Lemma 3.1 and Proposition 3.2
  ($R\llbracket x \rrbracket$), Lemma 3.3 and Theorem 3.4 (trivial and general Morita contexts),
  Corollary 3.5 (`FormalTriangular`), Corollary 3.6 ($T_n(R)$ and Introduction converse
  counterexample), Remark 3.7 ($M_n(R)$ for $n \ge 2$), and $K_s(R)$ / $K_0(R)$ (exact
  characterizations and disproofs for Lemma 3.12 and Theorem 3.13).
- [`MatrixSubrings.lean`](Papers/arxiv_2405_08942/MatrixSubrings.lean): $H_{(s,t)}(R)$ (ring isomorphism
  $H_{(s,t)}(R) \cong R^3$, Lemma 3.8, Theorem 3.9) and $L_{(s,t)}(R)$ (exact Zhou radical
  characterization, exact $J$-reversibility characterization, and disproofs for Lemma 3.10 and
  Theorem 3.11).
- [`Nonvacuity.lean`](Papers/arxiv_2405_08942/Nonvacuity.lean): unconditional non-degenerate joint-hypothesis witnesses
  for Proposition 2.8 (`nonvacuity_prop_2_8_upperTriangular_zmod_two`) and Proposition 2.6,
  Theorem 2.7, Proposition 2.18, and Corollary 2.19 (`nonvacuity_upperTriangular_int_witnesses`).

## Result Correspondence

| Source (`main.tex`) | Primary Lean Declaration(s) in `Papers.arxiv_2405_08942` | Notes |
| :--- | :--- | :--- |
| Thm 2.1 (`86-97`) | `zhouSetR1_eq_zhouRadical`, …, `zhouSetR5_eq_zhouRadical`, `isDeltaSmall_moduleZhouRadical` | Proved directly |
| Rem 2.2 (`99-108`) | `jacobson_quotient_rightSocleIdeal`, `jacobson_le_zhouRadical`, `zhouRadical_eq_top_iff` | Proved directly |
| Lem 2.3 (`112-122`) | `mem_zhouRadical_of_forall_mul_mul_mem`, `isSemiprime_zhouRadicalTwoSided` | Proved directly |
| Def 2.4 (`127-129`) | `IsDeltaReversible`, `IsJReversible`, `isDeltaReversible_of_isJReversible` | Faithful |
| Ex 2.5 (`137-161`) | `example_2_5`, `zhouRadical_matrix_fin_two_zmod_three`, `jacobson_matrix_fin_two_zmod_three` | Proved directly |
| Prop 2.6 (`166-176`) | `isDeltaReversible_iff_isJReversible_of_rightSocleIdeal_le` | Proved directly |
| Thm 2.7 (`178-184`) | `isDeltaReversible_of_isJReversible_quotient_rightSocleIdeal` | Proved directly |
| Prop 2.8 (`188-201`) | `isIdempotentCentral_quotient_zhouRadical` | Proved directly |
| Cor 2.9 (`203-206`) | `mul_mul_one_sub_add_one_sub_mul_mul_mem_zhouRadical` | Proved directly |
| Ex 2.10 (`211-225`) | `zhouRadical_int`, `zhouRadical_matrix_fin_two_int`, `not_isDeltaReversible_matrix_fin_two_int` | Proved directly |
| Lem 2.11 (`240-248`) | `isDeltaReversible_sq_zero_tfae` | Proved directly |
| Thm 2.12 (`253-268`) | `isDeltaReversible_annihilator_tfae` | Proved directly |
| Prop 2.13 (`275-284`) | `not_prop_2_13_upperTriangular_zmod_four`, `isDeltaReversibleIdeal_of_isCompl`, `mul_mem_inf_zhouRadical_of_isDeltaReversible` | Counterexample + sharp repairs (Note 1) |
| Prop 2.14 (`286-301`) | `not_isDeltaReversible_pi_nat_matrix_fin_two_zmod_two`, `isDeltaReversible_of_pi`, `isDeltaReversible_pi_iff` | Counterexample + sharp repairs (Note 2) |
| Prop 2.15 (`304-314`) | `isDeltaReversible_iff_forall_corner`, `compress_mem_zhouRadical_corner`, `exists_corner_zhouRadical_strict_inclusion` | Theorem proved; proof step repaired (Note 3) |
| Ex 2.16 (`318-331`) | `example_2_16` | Proved directly |
| Cor 2.17 (`332-338`) | `zhouRadicalRad_eq_zhouRadical_of_isLocalRing` | Proved directly |
| Prop 2.18 (`342-348`) | `isDeltaReversible_of_zhouRadicalRad_eq` | Proved directly |
| Cor 2.19 (`350-356`) | `isDeltaReversible_of_isReduced_quotient_zhouRadical` | Proved directly |
| Def 2.20 (`358-366`) | `IsDeltaArmendariz`, `IsDeltaLinearArmendariz` | Faithful |
| Prop 2.21 (`368-384`) | `isDeltaLinearArmendariz_of_isDeltaReversible` | Proved directly |
| Thm 2.22 (`389-395`) | `isDeltaReversible_of_isDeltaClean` | Proved directly |
| Lem 2.23 (`397-456`) | `mem_zhouRadical_of_isNilpotent_of_isDeltaSpectralIdempotent` | Proved directly |
| Cor 2.24 (`460-469`) | `isDeltaReversible_of_isDeltaQuasipolar`, `isDeltaReversible_of_isDeltaQuasipolar_via_lemma` | Both proofs formalized |
| Ex 2.25 (`473-478`) | `isDeltaQuasipolar_eventuallyConstTailSubring_two`, `example_2_25_repaired_three`, `isDeltaReversible_and_not_isDeltaQuasipolar_int` | Disproof at $p=2$ + repairs (Note 4) |
| Lem 3.1 (`489-491`) | `constantCoeff_mem_zhouRadical_of_mem_zhouRadical`, `zhouRadical_powerSeries_le` | Proved directly |
| Prop 3.2 (`493-499`) | `isDeltaReversible_of_powerSeries` | Proved directly |
| Lem 3.3 (`518-560`) | `mem_zhouRadical_trivialMorita_tl_and_br` | Proved directly |
| Thm 3.4 (`564-574`) | `isDeltaReversible_of_moritaMatrixRing` | Generalizes to all Morita contexts |
| Cor 3.5 (`589-597`) | `isDeltaReversible_of_formalTriangular`, `mem_zhouRadical_formalTriangular_fst_and_snd` | Proved directly |
| Cor 3.6 (`599-601`) | `isDeltaReversible_of_upperTriangular`, `not_isDeltaReversible_upperTriangular_fin_two_matrix_zmod_two` | Proved for $n \ge 1$; Intro converse disproved (Note 5) |
| Rem 3.7 (`603-605`) | `exists_isDeltaReversible_not_isDeltaReversible_matrix_fin_n` | Proved for all $n \ge 2$ |
| Lem 3.8 (`618-621`) | `ringHEquivProd`, `mem_zhouRadical_ringH_iff` | Proved directly |
| Thm 3.9 (`625-634`) | `isDeltaReversible_iff_ringH` | Proved directly |
| Lem 3.10 (`642-646`) | `mem_zhouRadical_ringL_iff`, `not_lemma_3_10_zmod_two` | Counterexample + sharp repair (Note 6) |
| Thm 3.11 (`648-654`) | `isDeltaReversible_ringL_iff`, `isDeltaReversible_of_ringL`, `not_thm_3_11_matrix_fin_two_zmod_two` | Counterexample + sharp repair (Note 6) |
| Lem 3.12 (`662-674`) | `zhouRadical_K0_eq_jacobson`, `mem_zhouRadical_K0_iff`, `not_lemma_3_12_zmod_two` | Counterexample + sharp repair (Note 7) |
| Thm 3.13 (`676-682`) | `isDeltaReversible_K0_iff`, `isDeltaReversible_of_K0`, `not_thm_3_13_matrix_fin_two_zmod_two` | Counterexample + sharp repair (Note 7) |

## Formalization Notes

Each note below records an exact compiled statement in `main.tex`
(`arXiv:2405.08942v1`) that does not hold as literally stated under all standing hypotheses,
together with a formal counterexample proved under standard Lean axioms and the sharp corrected
result formalized in `Papers/arxiv_2405_08942/`. None of the remaining theorems in the paper
depend on the refuted literal statements.

1. **Proposition 2.13 (Ideals of $\delta$-Reversible Rings, `main.tex:273-284`, `arXiv:2405.08942v1`)**:
   - *Compiled statement*: For any ring $R$ and ideal $I$ of $R$, if $R$ is $\delta$-reversible,
     then $I$ is $\delta$-reversible ($a, b \in I,\ ab = 0 \implies ba \in \delta(I_R)$), using the
     claimed identity $\delta(I) = I \cap \delta(R)$ (`main.tex:282-283`).
   - *Mathematical resolution*: In general, $\delta(I_R) \subseteq I \cap \delta(R)$ can be strict,
     and a two-sided ideal $I$ of a $\delta$-reversible ring need not be $\delta$-reversible. Over
     $R = \mathbb{Z}/4\mathbb{Z}$ and $I = (2)$, $I$ is a simple right $R$-module, so
     $\delta(I_R) = 0$ whereas $I \cap \delta(R) = I \neq 0$
     (`Papers.arxiv_2405_08942.not_moduleZhouRadical_ideal_eq_inf_zmod_four`). Moreover,
     $T_2(\mathbb{Z}/4\mathbb{Z})$ is $J$-reversible (hence $\delta$-reversible), yet its
     two-sided ideal $I = \left\{\begin{bmatrix} 0 & * \\ 0 & * \end{bmatrix}\right\}$
     (`Matrix.secondColIdeal2 (ZMod 4)`) is not $\delta$-reversible
     (`Papers.arxiv_2405_08942.not_prop_2_13_upperTriangular_zmod_four`).
   - *Sharp repairs formalized*: For every two-sided ideal $I$ of a $\delta$-reversible ring $R$,
     $ab = 0 \implies ba \in I \cap \delta(R)$
     (`Papers.arxiv_2405_08942.mul_mem_inf_zhouRadical_of_isDeltaReversible`), and whenever $I_R$
     is a direct summand of $R_R$, $\delta(I_R) = I \cap \delta(R)$
     (`Papers.arxiv_2405_08942.moduleZhouRadical_eq_inf_of_isCompl`) and $I$ is
     $\delta$-reversible (`Papers.arxiv_2405_08942.isDeltaReversibleIdeal_of_isCompl`).

2. **Proposition 2.14 (Direct Products of $\delta$-Reversible Rings, `main.tex:286-301`, `arXiv:2405.08942v1`)**:
   - *Compiled statement*: For an arbitrary index set $\mathcal{I}$, $\prod_{i \in \mathcal{I}}
     R_i$ is $\delta$-reversible if and only if each $R_i$ is $\delta$-reversible, using
     $\delta(\prod_{i \in \mathcal{I}} R_i) = \prod_{i \in \mathcal{I}} \delta(R_i)$
     (`main.tex:298-299`).
   - *Mathematical resolution*: For infinite $\mathcal{I}$, the right socle of $\prod_i R_i$
     consists only of finitely supported tuples, so $\delta(\prod_i R_i)$ can be strictly smaller
     than $\prod_i \delta(R_i)$ and the reverse implication fails: each factor
     $M_2(\mathbb{Z}/2\mathbb{Z})$ is semisimple (hence $\delta$-reversible), yet
     $\prod_{n \in \mathbb{N}} M_2(\mathbb{Z}/2\mathbb{Z})$ is not $\delta$-reversible
     (`Papers.arxiv_2405_08942.not_isDeltaReversible_pi_nat_matrix_fin_two_zmod_two`).
   - *Sharp repairs formalized*: For arbitrary $\mathcal{I}$, $\prod_i R_i$ $\delta$-reversible
     implies each $R_i$ is $\delta$-reversible (`Papers.arxiv_2405_08942.isDeltaReversible_of_pi`).
     For any finite index set $\mathcal{I}$, $\delta(\prod_i R_i) = \prod_i \delta(R_i)$
     (`Papers.arxiv_2405_08942.mem_zhouRadical_pi_iff`) and $\prod_i R_i$ is
     $\delta$-reversible if and only if every $R_i$ is $\delta$-reversible
     (`Papers.arxiv_2405_08942.isDeltaReversible_pi_iff`,
     `Papers.arxiv_2405_08942.isDeltaReversible_prod_iff`).

3. **Intermediate Identity in the Proof of Proposition 2.15 (`main.tex:309-314`, `arXiv:2405.08942v1`)**:
   - *Compiled proof step*: The proof of Proposition 2.15 asserts
     $e\delta(R)e = \delta(eRe)$ (`main.tex:312`).
   - *Mathematical resolution*: While the inclusion $e\delta(R)e \subseteq \delta(eRe)$ always
     holds (`Papers.arxiv_2405_08942.compress_mem_zhouRadical_corner`) and suffices to prove
     Proposition 2.15 in full (`Papers.arxiv_2405_08942.isDeltaReversible_iff_forall_corner`),
     equality can fail: in $R = T_2(\mathbb{Z}/2\mathbb{Z})$ with $e = E_{1,1}$, $eRe \cong
     \mathbb{Z}/2\mathbb{Z}$ satisfies $\delta(eRe) = eRe$ while $e \notin \delta(R)$
     (`Papers.arxiv_2405_08942.exists_corner_zhouRadical_strict_inclusion`).

4. **Example 2.25 (Commutative $\delta$-Reversible Ring Not $\delta$-Quasipolar, `main.tex:473-478`, `arXiv:2405.08942v1`)**:
   - *Compiled statement*: Sets $R = \{(q_1, \dots, q_n, a, a, \dots) : n \ge 1,\ q_i \in
     \mathbb{Q},\ a \in \mathbb{Z}_2\}$ and cites [Calci–Halicioglu–Harmanci 2017, Example 5] to
     conclude $R$ is not $\delta$-quasipolar.
   - *Mathematical resolution*: In `main.tex:72-73`, $\mathbb{Z}_n$ denotes $\mathbb{Z}/n\mathbb{Z}$,
     whereas the eventually-constant subring of $\mathbb{Q}^{\mathbb{N}}$ requires a subring of
     $\mathbb{Q}$, such as the localization $\mathbb{Z}_{(p)}$ at a prime $p$. Moreover, for $p = 2$,
     the ring $R_{(2)}$ with tail in $\mathbb{Z}_{(2)}$ is actually $\delta$-quasipolar
     (`Papers.arxiv_2405_08942.isDeltaQuasipolar_eventuallyConstTailSubring_two`).
   - *Sharp repairs formalized*: Replacing $\mathbb{Z}_{(2)}$ by $\mathbb{Z}_{(p)}$ for any odd
     prime $p$ yields a commutative (hence $\delta$-reversible) ring that is not $\delta$-quasipolar
     (`Papers.arxiv_2405_08942.not_isDeltaQuasipolar_eventuallyConstTailSubring_of_ne_two`,
     instantiated at $p = 3$ in `Papers.arxiv_2405_08942.example_2_25_repaired_three`), and
     $\mathbb{Z}$ gives an elementary witness
     (`Papers.arxiv_2405_08942.isDeltaReversible_and_not_isDeltaQuasipolar_int`).

5. **Introduction Claim on Upper Triangular Matrix Rings (`main.tex:67-68`, `arXiv:2405.08942v1`)**:
   - *Compiled statement*: The Introduction states *"It is proved $R$ is $\delta$-reversible if
     and only if upper triangular matrix ring over $R$ is $\delta$-reversible"*
     (`main.tex:67-68`), whereas Corollary 3.6 (`\label{tnr}`, `main.tex:599-601`) states only the
     one-way implication "$T_n(R)$ is $\delta$-reversible $\implies R$ is $\delta$-reversible".
   - *Mathematical resolution*: The converse implication ($R$ $\delta$-reversible $\implies T_n(R)$
     $\delta$-reversible) fails: $M_2(\mathbb{Z}/2\mathbb{Z})$ is $\delta$-reversible, yet
     $T_2(M_2(\mathbb{Z}/2\mathbb{Z}))$ is not
     (`Papers.arxiv_2405_08942.not_isDeltaReversible_upperTriangular_fin_two_matrix_zmod_two`).
     Corollary 3.6 itself holds for all $n \ge 1$
     (`Papers.arxiv_2405_08942.isDeltaReversible_of_upperTriangular`).

6. **Lemma 3.10 and Theorem 3.11 (The Subring $L_{(s,t)}(R)$, `main.tex:642-654`, `arXiv:2405.08942v1`)**:
   - *Compiled statements*: Lemma 3.10 (`\label{Lst}`, `main.tex:642-646`) claims
     $\delta(L_{(s,t)}(R))$ consists of all matrices in $L_{(s,t)}(R)$ with diagonal entries
     $a, d, f \in \delta(R)$; Theorem 3.11 (`main.tex:648-654`) claims $R$ is $\delta$-reversible if
     and only if $L_{(s,t)}(R)$ is $\delta$-reversible.
   - *Mathematical resolution*: For $s, t \in C(R) \cap U(R)$ and any maximal right ideal $N$ of
     $R$, $\{X \in L_{(s,t)}(R) \mid X_{2,2} \in N\}$ is an essential maximal right ideal of
     $L_{(s,t)}(R)$, forcing $d = X_{2,2} \in J(R)$ rather than merely $\delta(R)$. Over
     $\mathbb{Z}/2\mathbb{Z}$ with $s = t = 1$, $E_{2,2} \notin \delta(L_{(1,1)}(\mathbb{Z}/2\mathbb{Z}))$
     (`Papers.arxiv_2405_08942.not_lemma_3_10_zmod_two`), and $M_2(\mathbb{Z}/2\mathbb{Z})$ is
     $\delta$-reversible while $L_{(1,1)}(M_2(\mathbb{Z}/2\mathbb{Z}))$ is not
     (`Papers.arxiv_2405_08942.not_thm_3_11_matrix_fin_two_zmod_two`).
   - *Sharp repairs formalized*: $M \in \delta(L_{(s,t)}(R)) \iff M_{0,0} \in \delta(R) \land
     M_{1,1} \in J(R) \land M_{2,2} \in \delta(R)$
     (`Papers.arxiv_2405_08942.mem_zhouRadical_ringL_iff`), and $L_{(s,t)}(R)$ is
     $\delta$-reversible if and only if $R$ is $J$-reversible
     (`Papers.arxiv_2405_08942.isDeltaReversible_ringL_iff`, with sound direction
     `Papers.arxiv_2405_08942.isDeltaReversible_of_ringL`).

7. **Lemma 3.12 and Theorem 3.13 (The Generalized Matrix Ring $K_0(R)$, `main.tex:662-682`, `arXiv:2405.08942v1`)**:
   - *Compiled statements*: Lemma 3.12 (`\label{K0R}`, `main.tex:662-666`) claims
     $\delta(K_0(R)) = \left\{\begin{bmatrix} a & b \\ c & d \end{bmatrix} \in K_0(R) \mid a, d
     \in \delta(R)\right\}$; Theorem 3.13 (`main.tex:676-682`) claims $R$ is $\delta$-reversible if
     and only if $K_0(R)$ is $\delta$-reversible.
   - *Mathematical resolution*: Every maximal right ideal of $K_0(R)$ is essential, so
     $\delta(K_0(R)) = J(K_0(R))$ (`Papers.arxiv_2405_08942.zhouRadical_K0_eq_jacobson`), forcing
     both diagonal entries into $J(R)$ (`Papers.arxiv_2405_08942.mem_zhouRadical_K0_iff`). Over
     $\mathbb{Z}/2\mathbb{Z}$, $1 \notin \delta(K_0(\mathbb{Z}/2\mathbb{Z}))$
     (`Papers.arxiv_2405_08942.not_lemma_3_12_zmod_two`), and over
     $M_2(\mathbb{Z}/2\mathbb{Z})$, $K_0(M_2(\mathbb{Z}/2\mathbb{Z}))$ is not $\delta$-reversible
     (`Papers.arxiv_2405_08942.not_thm_3_13_matrix_fin_two_zmod_two`).
   - *Sharp repairs formalized*: $K_0(R)$ is $\delta$-reversible if and only if $R$ is
     $J$-reversible (`Papers.arxiv_2405_08942.isDeltaReversible_K0_iff`, with sound direction
     `Papers.arxiv_2405_08942.isDeltaReversible_of_K0`).
