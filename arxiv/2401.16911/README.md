# Generalized Reed-Muller codes: A new construction of information sets

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **arXiv:2401.16911v1**:

* **Author**: José Joaquín Bernal
* **Title**: *Generalized Reed-Muller codes: A new construction of information sets*
* **arXiv**: [`arXiv:2401.16911v1`](https://arxiv.org/abs/2401.16911) (submitted 30 January 2024)

## Formalization Notes

The notes below record the discrepancies observed in **arXiv:2401.16911v1** (*"Generalized
Reed-Muller codes: A new construction of information sets"* by José Joaquín Bernal) during Lean 4
formalization under standard Lean axioms, together with compiling counterexamples on genuine
domain carriers and adjusted formulations. All main results (Theorem 10, Theorem 18, Corollary 19, Theorem 24,
and Corollary 25) hold in full.

---

### 1. Root Inversion in the CRT Embedding (`main.tex:186`)

* **Source location (`arXiv:2401.16911v1`)**:
  Section III (*Information sets for cyclic codes seen as two-dimensional abelian codes*),
  `main.tex` line 186.
* **Statement in `arXiv:2401.16911v1`**:
  Given $n = r_1 r_2$, $\gcd(r_1, r_2) = 1$, Bezout integers $\eta_1 r_1 + \eta_2 r_2 = 1$,
  primitive roots $\alpha_1 = \alpha^{\eta_2 r_2}$, $\alpha_2 = \alpha^{\eta_1 r_1}$, and an
  additive isomorphism $T : \mathbb{Z}_n \to \mathbb{Z}_{r_1} \times \mathbb{Z}_{r_2}$ with
  $T(1) = (\delta_1, \delta_2)$, the paper defines the abelian code $\mathcal{C} =
  \mathcal{C}_{(\mathcal{C}^*, T)} \le \mathbb{A}(r_1, r_2)$ with defining set $T(D^*)$ with
  respect to
  $$(\beta_1, \beta_2) = \left(\alpha_1^{\delta_1^{-1}}, \alpha_2^{\delta_2^{-1}}\right),$$
  and asserts that $\mathcal{C}$ is the image of $\mathcal{C}^*$ under the CRT reindexing
  $\sum a_i X^i \mapsto \sum b_{j l} X^j Y^l$ ($b_{j l} = a_i \iff T(i) = (j, l)$).
* **Explanation of the discrepancy**:
  Since $T$ is an additive group isomorphism, $T(a) = (a \delta_1, a \delta_2)$ and the inverse
  projection satisfies $i \equiv \delta_1^{-1} j \pmod{r_1}$ and $i \equiv \delta_2^{-1} l
  \pmod{r_2}$ whenever $T(i) = (j, l)$. Evaluating the reindexed bivariate codeword
  $P(X, Y) = \sum_i a_i X^{T_1(i)} Y^{T_2(i)}$ at $(\beta_1^{T_1(e)}, \beta_2^{T_2(e)})$ yields
  $$\sum_i a_i \left(\beta_1^{\delta_1^2} \beta_2^{\delta_2^2}\right)^{e i}.$$
  For this to equal $a(\alpha^e) = \sum_i a_i \alpha^{e i}$, one needs $\beta_1^{\delta_1^2}
  \beta_2^{\delta_2^2} = \alpha$, i.e. $\beta_k = \alpha_k^{\delta_k^{-2}}$ rather than
  $\alpha_k^{\delta_k^{-1}}$. When $(\beta_1, \beta_2) = (\alpha_1^{\delta_1^{-1}},
  \alpha_2^{\delta_2^{-1}})$, the combined root is $\alpha_1^{\delta_1} \alpha_2^{\delta_2}$,
  which differs from $\alpha$ whenever $\delta_1^2 \not\equiv 1 \pmod{r_1}$ or
  $\delta_2^2 \not\equiv 1 \pmod{r_2}$, and maps $D^*$ to a shifted defining set.
* **Compiling Lean counterexample on genuine domain carriers**:
  In [`AbelianCode/InformationSets.lean`](Papers/arxiv_2401_16911/AbelianCode/InformationSets.lean),
  `Papers.arxiv_2401_16911.counterexample_printed_crt_roots` (with non-vacuity
  `Papers.arxiv_2401_16911.exists_isPrimitiveRoot_galoisField_two_four`) proves over
  $F = \mathbb{F}_2$ (`ZMod 2`) and $E = \mathrm{GaloisField}\ 2\ 4$ with $n = 15 = 5 \cdot 3$,
  $T(1) = (2, 1)$ (`Papers.arxiv_2401_16911.counterexampleEquivCRT`), $\eta_1 = 2$,
  $\eta_2 = -3$, and $D^* = C_{15}(1) = \{1, 2, 4, 8\}$ that the printed roots
  $(\beta_1, \beta_2) = (\alpha_1^{\delta_1^{-1}}, \alpha_2^{\delta_2^{-1}})$ are indeed primitive
  $5$-th and $3$-rd roots of unity, yet the abelian code with defining set $T(D^*)$ relative to
  $(\beta_1, \beta_2)$ is strictly unequal to the CRT reindexing of $\mathcal{C}^*$ (the combined
  root equals $\alpha^7$, mapping $C_{15}(1)$ to $\{7, 14, 13, 11\}$).
* **Sharp amended statement**:
  `Papers.arxiv_2401_16911.repaired_crt_roots` in
  [`AbelianCode/InformationSets.lean`](Papers/arxiv_2401_16911/AbelianCode/InformationSets.lean) proves that setting
  $(\beta_1, \beta_2) = (\alpha_1^{\delta_1^{-2}}, \alpha_2^{\delta_2^{-2}})$ yields
  `combinedRoot T β₁ β₂ = α` and makes the abelian code with defining set $T(D^*)$ equal to the
  CRT image of $\mathcal{C}^*$ for every $q$-cyclotomic-coset-closed $D^*$, so Theorem 10
  (`Papers.arxiv_2401_16911.isCheckPositions_preimage_abelianCheckPositions`) holds directly.

---

### 2. Proposition 22(3) (`main.tex:437, 443–444`) and Proof of Theorem 24 (`main.tex:483–491`)

* **Source location (`arXiv:2401.16911v1`)**:
  Section V.B (*Second-order GRM codes*), Proposition 22, item 3 (`main.tex` lines 437 and
  443–444) and the proof of Theorem 24 (`main.tex` lines 483–491).
* **Statement in `arXiv:2401.16911v1`**:
  Under the standing assumptions of Section V.B ($q > 2$,
  $n = q^m - 1 = r_1 r_2$, $r_1, r_2 > 1$, $\gcd(r_1, r_2) = 1$, $r_1 = q^a - 1$ with $m = a b$
  and $b > 1$), Proposition 22 states that one can choose a suitable set of representatives
  $\overline{D^*}$ of $D^* = \Omega(1) \cup \Omega(2) = \Omega(1) \cup B_1 \cup B_2$ and a
  set of $T_1$-equivalence representatives $\mathcal{U} \subseteq \overline{D^*}$ such that:
  1. $1, 2 \in \overline{D^*}$,
  2. $1, 2 \in \mathcal{U}$,
  3. *"$\mathcal{O}(2) = \{2\}$."*
  In the proof of Proposition 22 (`main.tex` lines 443–444), the paper argues that
  $\mathcal{O}(2) = \{2\}$ because *"by definition, $B_2$ does not contain elements congruent to
  $2 \cdot q^k$ modulo $r_1$."* Correspondingly, the proof of Theorem 24 (`main.tex` lines 483–491)
  cites the binary ($q = 2$) computation from Bernal–Simón (2018) to write $M(1) = b(b + 1)/2$ and
  uses $\mathcal{O}(2) = \{2\}$ to write $M(2) = b$.
* **Explanation of the discrepancy**:
  In the binary setting $q = 2$ studied in Bernal–Simón (2018), elements of the form
  $q^i + q^j$ with $0 \le i < j < a b$ and $i \equiv j \pmod a$ reduce modulo $r_1 = 2^a - 1$ to
  $2^{i \bmod a} + 2^{i \bmod a} = 2^{(i \bmod a) + 1} \in C_{r_1}(1)$. For $q > 2$ and
  $r_1 = q^a - 1$, however, every element $q^i + q^j \in B_2(a b)$ with $i \equiv j \pmod a$
  satisfies
  $$q^i + q^j \equiv 2 q^{i \bmod a} \pmod{q^a - 1} \in C_{r_1}(2)$$
  (`Papers.arxiv_2401_16911.modCast_pow_add_pow_mem_cyclotomicCoset_two_iff`), whereas no
  element of $B_2(a b)$ reduces modulo $q^a - 1$ into $C_{r_1}(1)$
  (`Papers.arxiv_2401_16911.disjoint_image_modCast_weightTwoB2_cyclotomicCoset_one`).
  Specifically, for $b > 1$, the $b(b - 1)/2$ elements $q^{a k_1} + q^{a k_2} \in B_2(a b)$
  ($0 \le k_1 < k_2 < b$) are all congruent to $2 \pmod{q^a - 1}$, so the $q$-cyclotomic cosets in
  $B_2(a b)$ that they generate have their suitable representatives in $\mathcal{O}(2) \setminus
  \{2\}$ rather than $\mathcal{O}(1) \setminus \{1\}$.
  Therefore, for $q > 2$ and $b > 1$, the roles of $1$ and $2$ in Proposition 22(3) and in the proof
  of Theorem 24 are exchanged:
  $$\mathcal{O}(1) = \{1\}, \qquad M(1) = b, \qquad |\mathcal{O}(2)| > 1 \quad (\mathcal{O}(2) \neq \{2\}), \qquad M(2) = b + \frac{b(b - 1)}{2} = \frac{b(b + 1)}{2}.$$
  Because Lemma 21(2) establishes $|C_{r_1}(1)| = |C_{r_1}(2)| = a$, exchanging $M(1)$ and $M(2)$
  leaves the sorted multiplicity sequence $f_1 = b^2 > f_2 = b(b + 1)/2 > f_3 = b$ and the
  cumulative widths $g_1 = a(a - 1)/2 < g_2 = a(a + 1)/2 < g_3 = a(a + 3)/2$ in Theorem 24 and
  Corollary 25 completely unchanged.
* **Compiling Lean counterexample on genuine domain carriers**:
  In [`GRM/SecondOrderReps.lean`](Papers/arxiv_2401_16911/GRM/SecondOrderReps.lean),
  `Papers.arxiv_2401_16911.counterexample_prop22_part3_example28` (with non-vacuity witness
  `Papers.arxiv_2401_16911.exists_counterexample_prop22_part3_example28` and general proof
  `Papers.arxiv_2401_16911.one_lt_card_equivClassO_two_secondOrder`) verifies on the paper's own
  Example 28 parameters $(q, m, n, r_1, r_2, a, b) = (5, 3, 124, 4, 31, 1, 3)$ (satisfying all
  standing assumptions: $q = 5 > 2$ prime, $n = 5^3 - 1 = 124 = 4 \times 31$, $r_1 = 5^1 - 1 = 4 > 1$,
  $r_2 = 31 > 1$, $\gcd(4, 31) = 1$, $a = 1 \ge 1$, $b = 3 > 1$) that for every additive
  isomorphism $T : \mathbb{Z}_{124} \simeq_+ \mathbb{Z}_4 \times \mathbb{Z}_{31}$ and every
  suitable set of representatives $\overline{D^*}$ of $D^*$ containing $1$ and $2$, we have
  $\mathcal{O}(2) \neq \{2\}$ and $M(2) = 6 \neq 3$ (specifically, the coset
  $C_{124}(6) = \{6, 30, 26\} \subseteq B_2 \subseteq D^*$ has every element congruent to
  $2 \pmod 4$, so its representative in $\overline{D^*}$ belongs to $\mathcal{O}(2) \setminus
  \{2\}$).
* **Sharp amended statement**:
  Formalized in [`GRM/SecondOrderReps.lean`](Papers/arxiv_2401_16911/GRM/SecondOrderReps.lean) as:
  * `Papers.arxiv_2401_16911.exists_suitable_and_equiv_reps_secondOrder`: existence of suitable
    representatives $\overline{D^*}$ and equivalence representatives $\mathcal{U} \subseteq
    \overline{D^*}$ with $1, 2 \in \mathcal{U}$ (Proposition 22(1)–(2)).
  * `Papers.arxiv_2401_16911.equivClassO_one_secondOrder`: $\mathcal{O}(1) = \{1\}$ and
    $M(1) = b$.
  * `Papers.arxiv_2401_16911.orbitMultiplicity_two_secondOrder` and
    `Papers.arxiv_2401_16911.one_lt_card_equivClassO_two_secondOrder`: $M(2) = b(b + 1)/2$,
    $\sum_{v \in \mathcal{O}(2)} |C_n(v)| = a \cdot (b(b + 1)/2)$, and $|\mathcal{O}(2)| > 1$
    ($\mathcal{O}(2) \neq \{2\}$).
  * `Papers.arxiv_2401_16911.orbitMultiplicity_of_ne_one_ne_two_secondOrder`: $M(u) = b^2$ for
    every $u \in \overline{D^*}$ with $(T u)_1 \neq (T 1)_1, (T 2)_1$.

---

### 3. Misprinted Entry in Table 1 (`main.tex:527`)

* **Source location (`arXiv:2401.16911v1`)**:
  Section VI.A (*Examples for first-order GRM codes*), Table 1 (`main.tex` line 527).
* **Statement in `arXiv:2401.16911v1`**:
  Row $(q, m) = (5, 8)$ prints $(r_1, r_2) = (313, 1284)$ as a decomposition $5^8 - 1 = r_1 r_2$.
* **Explanation of the discrepancy**:
  The digits `4` and `8` in $r_2$ were transposed: $5^8 - 1 = 390624 = 313 \cdot 1248$, whereas
  $313 \cdot 1284 = 401892 \neq 5^8 - 1$. Notice that $r_2 = 1248$ satisfies $1 < r_1, r_2$ and
  $\gcd(313, 1248) = 1$.
* **Lean 4 counterexample and formalization**:
  In [`GRM/Examples.lean`](Papers/arxiv_2401_16911/GRM/Examples.lean):
  * `Papers.arxiv_2401_16911.table1_five_eight_printed_false`: proves $313 \cdot 1284 \neq 5^8 - 1$.
  * `Papers.arxiv_2401_16911.table1_five_eight_repaired`: proves
    `IsSuitableFirstOrderDecomp 5 8 313 1248`.
  * `Papers.arxiv_2401_16911.table1_valid_rows_suitable`: verifies the remaining 15 rows of
    Table 1.

---

### 4. Converse for Affine-Invariant Defining Sets (`main.tex:289–290`) and Parity-Coordinate Boundary (`main.tex:291`)

* **Source location (`arXiv:2401.16911v1`)**:
  Section IV (*Generalized Reed-Muller codes*), Definition 12 (`main.tex` lines 289–291).
* **Statement in `arXiv:2401.16911v1`**:
  At `main.tex:289–290`, the paper asserts: *"Conversely, any subset of $\{0,\dots,n\}$ which is a
  union of $q$-cyclotomic cosets and contains $0$ defines an affine-invariant code in $\mathbb{F} G$."*
  Additionally, `main.tex:291` states $D(\mathcal{C}^*) = D(\mathcal{C}) \setminus \{0\}$.
* **Explanation of the discrepancies**:
  1. **False converse (`main.tex:289–290`)**: A $q$-cyclotomic-coset-closed subset $D \subseteq
     \mathbb{Z}_n$ containing $0$ always defines an **extended cyclic** code (`IsExtendedCyclicCode`),
     not necessarily an **affine-invariant** code (`IsAffineInvariantCode`). By the
     Kasami–Lin–Peterson theorem, an extended cyclic code $\mathcal{C}$ with defining set $D \ni 0$
     is affine-invariant if and only if $D$ is also closed under the **binomial shadow condition** in
     characteristic $p = \mathrm{char}(F)$: for every $s \in D$ and every $t \le s_{\mathrm{val}}$
     with $\binom{s_{\mathrm{val}}}{t} \not\equiv 0 \pmod p$, we must have $t \bmod n \in D$.
     (Over $F = \mathbb{F}_2$, $n = 7$, $D = \{0\} \cup C_7(3) = \{0, 3, 5, 6\}$ is $2$-cyclotomic
     closed and contains $0$, so it defines a $4$-dimensional extended cyclic code in $\mathbb{F}_2
     \mathbb{F}_8$; however $\binom{3}{1} = 3 \equiv 1 \pmod 2$ while $1 \notin D$, so the code is
     not invariant under translations $x \mapsto x + b$.)
  2. **Boundary on $0 \in D(\mathcal{C}^*)$ (`main.tex:291`)**: On $\{0, \dots, n - 1\}$ (`ZMod n`),
     defining-set recovery $D(\mathcal{C}^*) = D(\mathcal{C}) \setminus \{0\}$ (`main.tex:291`)
     and `eq_of_extendedDefiningSet_eq_of_isExtendedCyclicCode` hold provided the parity coordinate is
     not identically zero (`∃ c ∈ C, c none ≠ 0`, equivalently $0 \notin D(\mathcal{C}^*)$). When
     $0 \in D(\mathcal{C}^*)$ (for example $\mathcal{C} = \{0\}$), working with the full defining
     set on $\{0, \dots, n\}$ (`Fin (n + 1)`, formalized as `extendedFullDefiningSet`) removes this
     restriction unconditionally (`eq_of_extendedFullDefiningSet_eq_of_isExtendedCyclicCode`).
* **Compiling Lean counterexample on genuine domain carriers**:
  In [`GRM/AffineInvariance.lean`](Papers/arxiv_2401_16911/GRM/AffineInvariance.lean),
  `Papers.arxiv_2401_16911.counterexample_affine_converse` (with non-vacuity witness
  `Papers.arxiv_2401_16911.exists_counterexample_affine_converse` and primitive root
  `Papers.arxiv_2401_16911.exists_isPrimitiveRoot_galoisField_two_three`) proves over
  $F = \mathbb{F}_2$ (`ZMod 2`) and $E = \mathrm{GaloisField}\ 2\ 3$ ($n = 7$) that $D = \{0\} \cup
  C_7(3) = \{0, 3, 5, 6\}$ contains $0$, is $2$-cyclotomic-coset closed, defines a $4$-dimensional
  extended cyclic code `C = extendedCodeOfDefiningSet (ZMod 2) α D` with
  `Fin.last 7 ∉ extendedFullDefiningSet α C` (so $\{0, \dots, 7\}$ defining set equals $\{0, 3,
  5, 6\}$ verbatim), yet `¬ IsAffineInvariantCode (fieldExpEnum 7 hα hcard) C`.
* **Sharp amended statement**:
  In [`GRM/AffineInvariance.lean`](Papers/arxiv_2401_16911/GRM/AffineInvariance.lean) and [`GRM/AffineCode.lean`](Papers/arxiv_2401_16911/GRM/AffineCode.lean):
  * `Papers.arxiv_2401_16911.isAffineInvariantCode_extendedCodeOfDefiningSet_iff`: exact
    necessary and sufficient Kasami–Lin–Peterson condition characterizing when
    `extendedCodeOfDefiningSet F α D` is affine-invariant (namely $0 \in D$ together with binomial
    shadow closure).
  * `Papers.arxiv_2401_16911.eq_of_extendedFullDefiningSet_eq_of_isExtendedCyclicCode` and
    `Papers.arxiv_2401_16911.eq_of_extendedFullDefiningSet_eq_of_isAffineInvariantCode`:
    unconditional uniqueness on $\{0, \dots, n\}$ (`Fin (n + 1)`).
  * `Papers.arxiv_2401_16911.isAffineInvariantCode_grmCode` in
    [`GRM/ReedMullerBridge.lean`](Papers/arxiv_2401_16911/GRM/ReedMullerBridge.lean): every GRM code $R_q(\rho, m)$ with
    $\rho < m(q - 1)$ actually used in the paper is indeed affine-invariant.

---

### 5. Upper Boundary $\rho = m(q - 1)$ in Definition 15 (`main.tex:311`) and Typographical Notes

* **Upper boundary in Definition 15 (`main.tex:311–312`)**:
  Definition 15 states $0 < \rho \le m(q - 1)$ when describing the defining set
  $\{0 \le j < q^m - 1 \mid \mathrm{wt}_q(j) < m(q - 1) - \rho\}$ of an affine-invariant code.
  At $\rho = m(q - 1)$ (and for all $m(q - 1) \le \rho$), $m(q - 1) - \rho \le 0$ so the defining
  set is empty, `grmCode` equals the full ambient space `⊤` (`Papers.arxiv_2401_16911.grmCode_eq_top_of_le`),
  and hence it does not satisfy the zero-sum parity-check property of an extended cyclic code
  (`Papers.arxiv_2401_16911.not_isExtendedCyclicCode_grmCode_of_le` in [`GRM/Basic.lean`](Papers/arxiv_2401_16911/GRM/Basic.lean)).
  All structure, duality, and affine-invariance theorems in the paper hold strictly for
  $\rho < m(q - 1)$ (`isExtendedCyclicCode_grmCode`, `isAffineInvariantCode_grmCode`,
  `euclideanDual_grmCode`).
* **Typographical notes across `main.tex`**:
  * `main.tex:139` (Definition 3): prints $\alpha_l^{a_2}$ for $\alpha_2^{a_2}$ in $D_\alpha(\mathcal{C})$.
  * `main.tex:168` (Definition 5): prints $\overline{D_1}$ for $\overline{D}_1$ when defining the projection of $\overline{D}$ onto $\mathbb{Z}_{r_1}$.
  * `main.tex:278` (Definition 12): prints the codomain of $\phi_s$ as $G$ ($\phi_s : \mathbb{F} G \to G$) instead of the extension field $E$.
  * `main.tex:280` (Definition 12): omits the coefficient $b$ before $0^s$ in $\phi_s\left(b X^0 + \sum_{i=0}^{n-1} a_i X^{\alpha^i}\right) = 0^s + \sum_{i=0}^{n-1} a_i \alpha^{i s}$; by $\mathbb{F}$-linearity (`main.tex:278`) and $0 \in D(\mathcal{C})$ (`main.tex:290`), the intended formula is $b \cdot 0^s + \sum_{i=0}^{n-1} a_i \alpha^{i s}$ (`evalExtendedWord`).
  * `main.tex:332` (Section V): prints an extra closing parenthesis in $R_q(m(q - 1) - i - 1), m)$.
  * `main.tex:359` (Lemma 17 proof): writes $\mathrm{wt}(j) = 1$ omitting the subscript $q$.
  * `main.tex:436` (Proposition 22(2)): prints $\mathcal{U} \subseteq D^*$ instead of $\mathcal{U} \subseteq \overline{D^*}$ (the macro `\D^*` omitting `\overline`).
  * `main.tex:542` (Example 26) and `main.tex:591` (Example 28): omit the field-cardinality subscripts on GRM codes, printing $R(1, 3)$ for $R_3(1, 3)$ and $R(2, 3)$ for $R_5(2, 3)$.

## Source & Attribution

- **Title**: *Generalized Reed-Muller codes: A new construction of information sets*
- **Author(s)**: José Joaquín Bernal (Departamento de Matemáticas, Universidad de Murcia, Murcia, Spain)
- **Copyright**: Copyright © 2024 José Joaquín Bernal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.16911 (`arXiv:2401.16911v1`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv-2401.16911.lean` and `Papers/arxiv-2401.16911/**/*.lean`) and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

This directory contains a complete formalization of every formalizable definition, lemma, proposition, theorem, corollary, table, and example in Sections I–VI of `arXiv:2401.16911v1` (environment counter `1..28`), wrapped strictly in `namespace Papers.arxiv_2401_16911` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Section VII discusses open research directions and contains no formal claims.

Linear codes, information sets, parity extensions, Euclidean duals, group-algebra identifications, $q$-cyclotomic cosets, and multivariate Reed-Muller codes are built directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`TauCeti.LinearCode`, `TauCeti.IsInformationSet`, `TauCeti.parityExtension`, `TauCeti.reedMullerCode`, `TauCeti.permutationAut`, `TauCeti.cyclicQuotLinearEquiv`, `Submodule.euclideanDual`, `ZMod.cyclotomicCoset`, `InformationTheory.groupAlgebraEquivFun`, `InformationTheory.bivariateQuotAlgEquiv`, `GaloisField`, and `IsPrimitiveRoot`).

Four formalization notes in `arXiv:2401.16911v1`—root inversion in Section III (`main.tex:186`), the false converse for affine-invariant defining sets in Section IV (`main.tex:289–290`), the $\mathcal{O}(1)$ vs. $\mathcal{O}(2)$ multiplicity swap in Section V.B Proposition 22(3) (`main.tex:437, 443–444, 483–491`), and row `(5, 8, 313, 1284)` in Table 1 (`main.tex:527`)—along with the $\rho = m(q - 1)$ upper-boundary condition in Definition 15 (`main.tex:311`) and typographical notes (`main.tex:139, 168, 278, 280, 332, 359, 436, 542, 591`), are documented in `## Formalization Notes` with compiling counterexamples and adjusted formulations. The main results (Theorem 10, Theorem 18, Corollary 19, Theorem 24, Corollary 25) hold in full.

## Section-to-Module Mapping

All declarations below reside in `namespace Papers.arxiv_2401_16911`.

| Paper Section | Module | Main Formalized Results |
|:--- |:--- |:--- |
| Section II (*Preliminaries*: 1D cyclic codes, Def. 1 & Rem. 2) | [`AbelianCode/Cyclic.lean`](Papers/arxiv_2401_16911/AbelianCode/Cyclic.lean) | $q$-cyclotomic coset closure via `ZMod.cyclotomicCoset` (`IsCyclotomicCosetClosed`), Frobenius helpers (`frobeniusCardHom`), `evalCyclicWord`, `cyclicDefiningSet`, `cyclicCodeOfDefiningSet`, exact dimension (`finrank_cyclicCodeOfDefiningSet`), cyclic invariance (`isCyclicCode_cyclicCodeOfDefiningSet`), defining-set recovery and injectivity (`cyclicCodeOfDefiningSet_injOn`, `eq_cyclicCodeOfDefiningSet_of_isCyclicCode`, `eq_of_cyclicDefiningSet_eq`), and quotient ideal correspondence (`cyclicCodeIdealOfDefiningSet`) via `TauCeti.cyclicQuotLinearEquiv`. |
| Section II (*Preliminaries*: 2D abelian codes, Defs. 1, 3, 4) | [`AbelianCode/Basic.lean`](Papers/arxiv_2401_16911/AbelianCode/Basic.lean) | Two-dimensional $q$-orbits (`qOrbit`, `IsQOrbitClosed`), `evalAbelianWord`, `abelianDefiningSet`, `abelianCodeOfDefiningSet`, quotient-algebra isomorphism (`abelianAlgebraEquiv`) via `InformationTheory.bivariateQuotAlgEquiv` and `InformationTheory.groupAlgebraEquivFun`, and ideal correspondence (`abelianCodeIdealOfDefiningSet`). |
| Section II (*Preliminaries*: dimension & check positions, Defs. 5, 6) | [`AbelianCode/Dimension.lean`](Papers/arxiv_2401_16911/AbelianCode/Dimension.lean) | Exact abelian code dimension (`finrank_abelianCodeOfDefiningSet`), defining-set recovery and injectivity (`abelianDefiningSet_abelianCodeOfDefiningSet`, `abelianCodeOfDefiningSet_injOn`), restricted representatives (`IsRestrictedRepresentatives`, Definition 5), and check-position sets (`IsCheckPositions`, Definition 6). |
| Section III (*Two-dimensional cyclic codes*: Defs. 7–8, Rem. 9) | [`AbelianCode/CheckPositions.lean`](Papers/arxiv_2401_16911/AbelianCode/CheckPositions.lean) | Suitable sets of representatives (`IsSuitableRepresentatives`, Definition 7, `exists_isSuitableRepresentatives`), $T_1$-equivalence classes $\mathcal{O}(u)$ and representatives $\mathcal{U}$ (`equivClassO`, `IsEquivRepresentatives`, Definition 8, Remark 9 `existsUnique_mem_U_fst_eq`), orbit multiplicities $M(u)$ (`orbitMultiplicity`), descending levels and cumulative widths (`multiplicityLevels`, `cumulativeWidth`), and check diagram $\Gamma(\mathcal{C})$ (`abelianCheckPositions`, `card_abelianCheckPositions`). |
| Section III (*Theorem 10* & *Note 1*) | [`AbelianCode/InformationSets.lean`](Papers/arxiv_2401_16911/AbelianCode/InformationSets.lean) | Combined CRT root (`combinedRoot`), **Theorem 10** (`isCheckPositions_abelianCheckPositions`, `isCheckPositions_preimage_abelianCheckPositions`), and **Note 1** (`repaired_crt_roots`, `counterexample_printed_crt_roots`, `counterexampleEquivCRT`, `exists_isPrimitiveRoot_galoisField_two_four`). |
| Sections IV & V (*$q$-weight & shells*, Def. 14) | [`CyclotomicWeight/Basic.lean`](Papers/arxiv_2401_16911/CyclotomicWeight/Basic.lean) | $q$-ary digit weight (`qWeight`), complement identity $\mathrm{wt}_q(q^m - 1 - k) = m(q - 1) - \mathrm{wt}_q(k)$ (`qWeight_sub_of_le`), cyclic shift invariance (`qWeight_mul_pow_mod_pow_sub_one`), and weight shells $\Omega(1)$ and $\Omega(2) = B_1 \cup B_2$ (`weightShell`, `weightOneSet`, `weightTwoB1`, `weightTwoB2`, `weightShell_two_eq_union`). |
| Section V.B (*Reduction modulo $q^a - 1$*) | [`CyclotomicWeight/Reduction.lean`](Papers/arxiv_2401_16911/CyclotomicWeight/Reduction.lean) | Cyclotomic cosets modulo $q^a - 1$, reduction projection `modCast`, disjointness of $B_2(a b)$ from $C_{q^a-1}(1)$ (`disjoint_image_modCast_weightTwoB2_cyclotomicCoset_one`), exact fiber counts $b(b - 1)/2$ and $b^2$, and $\lfloor a/2 \rfloor$ orbit decomposition of $B_2(a)$ (`card_weightTwoB2Orbits`). |
| Section IV (*Check-position parity duality*, Rem. 13) | [`GRM/ParityDuality.lean`](Papers/arxiv_2401_16911/GRM/ParityDuality.lean) | **Remark 13** duality equivalences relating check positions and information sets across `TauCeti.parityExtension` and `Submodule.euclideanDual` (`isCheckPositions_iff_isInformationSet_euclideanDual`, `isInformationSet_parityExtension_image_some_iff`, `isCheckPositions_parityExtension_insert_none_iff`, `isInformationSet_euclideanDual_parityExtension_insert_none_iff`). |
| Section IV (*Group algebra embedding*) | [`GRM/GroupAlgebra.lean`](Papers/arxiv_2401_16911/GRM/GroupAlgebra.lean) | Ambient group algebra $\mathbb{F} G$ coordinate isomorphism (`fieldExpEnum`, `groupAlgebraEquiv`) and cyclic-to-group-algebra embedding (`cyclicAlgebraToGroupAlgebra`, `map_cyclicAlgebraToGroupAlgebra_eq_map_parityExtension`). |
| Section IV (*Affine-invariant codes*, Defs. 11–12) | [`GRM/AffineCode.lean`](Papers/arxiv_2401_16911/GRM/AffineCode.lean) | Extended cyclic and affine-invariant codes (`IsExtendedCyclicCode`, `IsAffineInvariantCode`), extended evaluation (`evalExtendedWord`, `extendedCodeOfDefiningSet`, `extendedFullDefiningSet`), and defining-set uniqueness (`eq_of_extendedDefiningSet_eq_of_isExtendedCyclicCode`, `eq_of_extendedFullDefiningSet_eq_of_isExtendedCyclicCode`). |
| Section IV (*KLP criterion* & *Note 4*, Def. 12) | [`GRM/AffineInvariance.lean`](Papers/arxiv_2401_16911/GRM/AffineInvariance.lean) | Sharp Kasami–Lin–Peterson affine-invariance criterion (`isAffineInvariantCode_extendedCodeOfDefiningSet_iff`) and counterexample refuting the unamended converse at `main.tex:289–290` (`counterexample_affine_converse`, `exists_counterexample_affine_converse`, `exists_isPrimitiveRoot_galoisField_two_three`). |
| Section IV (*GRM codes*, Def. 15 & Rems. 16) | [`GRM/Basic.lean`](Papers/arxiv_2401_16911/GRM/Basic.lean) | Punctured and full GRM defining sets and codes $R_q^*(\rho, m)$ and $R_q(\rho, m)$ (`puncturedGRMDefiningSet`, `grmDefiningSet`, `puncturedGRMCode`, `grmCode`), upper-boundary behavior at $m(q - 1) \le \rho$ (`grmCode_eq_top_of_le`, `not_isExtendedCyclicCode_grmCode_of_le`), and Euclidean duality $R_q(\rho, m)^\perp = R_q(m(q - 1) - \rho - 1, m)$ (`euclideanDual_grmCode`). |
| Section IV (*Multivariate Reed-Muller bridge*) | [`GRM/ReedMullerBridge.lean`](Papers/arxiv_2401_16911/GRM/ReedMullerBridge.lean) | Identification with canonical multivariate Reed-Muller codes (`grmCode_eq_reindex_reedMullerCode` via `TauCeti.reedMullerCode`) and proof of affine invariance (`isAffineInvariantCode_grmCode` via `TauCeti.aglFuncRep_mem_reedMullerCode`). |
| Section V.A (*First-order GRM codes*, Lem. 17, Thm. 18, Cor. 19) | [`GRM/FirstOrder.lean`](Papers/arxiv_2401_16911/GRM/FirstOrder.lean) | Order divisibility $a \mid m$ (`orderOf_natCast_dvd_of_addEquiv`), **Lemma 17** (`isSuitableRepresentatives_singleton_one_firstOrder`), **Theorem 18** (`firstOrderCheckDiagram`, `isCheckPositions_puncturedGRMCode_dual_firstOrder`), and **Corollary 19** (`isInformationSet_grmCode_firstOrder`, `isInformationSet_grmCode_dual_firstOrder`, and literal-$E$ companions `*_field`). |
| Section V.B (*Second-order fibers*, Rem. 20 & Lem. 21) | [`GRM/SecondOrderFibers.lean`](Papers/arxiv_2401_16911/GRM/SecondOrderFibers.lean) | Second-order dual defining set $D^* = \Omega(1) \cup \Omega(2)$ (`secondOrderDualDefiningSet`), **Lemma 21** on $T_1$-projected cosets (`cyclotomicCoset_fst_one_ne_cyclotomicCoset_fst_two`, `card_cyclotomicCoset_fst_one_pow_sub_one`, `card_cyclotomicCoset_fst_two`), and vertical fiber cardinalities ($b$, $b(b+1)/2$, $b^2$). |
| Section V.B (*Prop. 22*, *Note 2*, *Lem. 23*) | [`GRM/SecondOrderReps.lean`](Papers/arxiv_2401_16911/GRM/SecondOrderReps.lean) | Repaired **Proposition 22** (`exists_suitable_and_equiv_reps_secondOrder`, `equivClassO_one_secondOrder`, `orbitMultiplicity_two_secondOrder`, `one_lt_card_equivClassO_two_secondOrder`, `orbitMultiplicity_of_ne_one_ne_two_secondOrder`), **Note 2** counterexample (`counterexample_prop22_part3_example28`, `exists_counterexample_prop22_part3_example28`), and **Lemma 23** (`card_equivRepresentatives_secondOrder`). |
| Section V.B (*Theorem 24* & *Corollary 25*) | [`GRM/SecondOrder.lean`](Papers/arxiv_2401_16911/GRM/SecondOrder.lean) | **Theorem 24** (`secondOrderCheckDiagram`, `isCheckPositions_puncturedGRMCode_dual_secondOrder`) and **Corollary 25** (`isInformationSet_grmCode_secondOrder`, `isInformationSet_grmCode_dual_secondOrder`, and literal-$E$ companions `isInformationSet_grmCode_secondOrder_field`, `isInformationSet_grmCode_dual_secondOrder_field`). |
| Section VI.A (*Table 1*, *Ex. 26*, *Rem. 27*, *Note 3*) | [`GRM/Examples.lean`](Papers/arxiv_2401_16911/GRM/Examples.lean) | **Table 1** (`table1_valid_rows_suitable`) and **Note 3** (`table1_five_eight_printed_false`, `table1_five_eight_repaired`), **Example 26** + `GaloisField 3 3` witnesses (`exists_example26_grmCode_witness`, `isInformationSet_grmCode_example26_field`, `exists_example26_grmCode_field_witness`), and **Remark 27** (`puncturedGRMCode_pow_unit`, `grmCode_pow_unit`, `isCheckPositions_pow_unit_iff`, `isCheckPositions_puncturedGRMCode_pow_unit_iff`, `isInformationSet_grmCode_pow_unit_iff`, `isInformationSet_grmCode_dual_pow_unit_iff`, `fieldExpEnum_pow_unit_image_preimage`, `ncard_range_le_card_addEquiv`, `example26_distinct_informationSets`). |
| Section VI.B (*Table 2*, *Ex. 28*, joint witness) | [`GRM/SecondOrderExamples.lean`](Papers/arxiv_2401_16911/GRM/SecondOrderExamples.lean) | **Table 2** (`table2_valid_rows_suitable`), **Example 28** + `GaloisField 5 3` witnesses (`isCheckPositions_example28`, `isInformationSet_grmCode_example28`, `exists_example28_grmCode_witness`, `isInformationSet_grmCode_example28_field`, `exists_example28_grmCode_field_witness`, `example28_distinct_informationSets`), and joint nonempty-block witness (`exists_secondOrder_nonempty_blocks_witness` in `GaloisField 3 6`). |
