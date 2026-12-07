# Vectorial Negabent Concepts: Similarities, Differences, and Generalizations (`arXiv:2402.05677v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Nurdagül Anbar, Sadmir Kudin, Wilfried Meidl, Enes Pasalic,
and Alexandr Polujan, *Vectorial Negabent Concepts: Similarities, Differences, and Generalizations*
(`arXiv:2402.05677v1`, compiled source `akmpp_vectorial_negabent_concepts_f4.tex`).

## Formalization Notes

All items below concern compiled statements in
`akmpp_vectorial_negabent_concepts_f4.tex` (`arXiv:2402.05677v1`,
*Vectorial Negabent Concepts: Similarities, Differences, and Generalizations* by Nurdagül Anbar,
Sadmir Kudin, Wilfried Meidl, Enes Pasalic, and Alexandr Polujan). Each discrepancy is accompanied
by a machine-checked counterexample theorem proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2402_05677`, together with the
amended Lean formalization used downstream.

---

### 1. Unsquared parameter `c` in the univariate modified derivative

- **Source location**: `akmpp_vectorial_negabent_concepts_f4.tex:182, 193` (Section 1,
  `arXiv:2402.05677v1`).
- **Note**: Line 182 writes the parenthetical univariate `c`-bent$_4$ modified derivative as
  $f(x) + f(x + a) + \mathrm{Tr}^n_1(c a x)$ (and line 193 writes the twisted group operation with
  $\mathrm{Tr}^n_1(c x_1 x_2)$), with $c$ unsquared. Under the univariate $c$-bent$_4$ transform
  (1.4) (line 167) and the polarization identity Lemma 2 (line 596),
  $\sigma(c, x_1 + x_2) = \sigma(c, x_1) + \sigma(c, x_2) + \mathrm{Tr}^n_1(c x_1)\mathrm{Tr}^n_1(c x_2) + \mathrm{Tr}^n_1(c^2 x_1 x_2)$,
  so the bilinear cross term has coefficient $c^2$ (matching $\mathrm{Tr}^k_1(c^2 F(x))$ in
  Proposition 2(ii),(iv), lines 293 and 303). Whenever $c \notin \mathbb{F}_2$,
  $c^2 \neq c$, so the unsquared derivative fails to characterize univariate $c$-bent$_4$ functions.
- **Disproof theorem**: `Papers.arxiv_2402_05677.exists_isUnivariateBent4_not_isBalanced_linear_c_deriv`
  (in `VectorialBent4Comparison.lean`) constructs $c \in \mathbb{F}_4 \setminus \mathbb{F}_2 \subset \mathbb{F}_{16}$
  (`GaloisField 2 4`) and a univariate $c$-bent$_4$ function $f$ (`f x = sigmaBool c x`) for which
  $x \mapsto f(x) + f(x + 1) + \mathrm{Tr}^4_1(c x)$ is constant (equal to $\sigma(c, 1)$) and
  therefore not balanced.
- **Amended formalization**: `Papers.arxiv_2402_05677.isUnivariateBent4_iff_isBalanced_deriv`
  (in `VectorialBent4Comparison.lean`) proves the equivalence using
  `Algebra.trace (ZMod 2) E (c ^ 2 * a * x)`, and `TwistedGraphGroup` (`VectorialBent4.lean`) uses
  `c ^ 2` consistently across all four equivalences of `isUnivariateVectorialBent4_tfae`.

---

### 2. Shift formulas for nega-gbent and nega-$\mathbb{Z}_{2^k}$-bent functions (Section 3.2)

#### 2a. Repeated bit `b_{k-1}` in Theorem 3.2

- **Source location**: `akmpp_vectorial_negabent_concepts_f4.tex:884` (Section 3.2, Theorem 3.2,
  `arXiv:2402.05677v1`).
- **Note**: Line 884 prints
  $g(x) = a_0(x) + 2 a_1(x) + \cdots + 2^{k-2} b_{k-1}(x) + 2^{k-1} b_{k-1}(x)$, repeating
  $b_{k-1}(x)$ in the $2^{k-2}$ slot instead of $b_{k-2}(x)$ (in contrast with line 885 and the
  proof at line 894).
- **Disproof theorem**: `Papers.arxiv_2402_05677.exists_isNegaGbent_not_literal_g_shift` (in
  `NegaZ2kShiftWitnesses.lean`) exhibits a nega-gbent function on `GaloisField 2 2` ($k = 2$) for
  which the literal line-884 expression has transform value $3 - i$ (norm $\sqrt{10} \neq 2$) at
  $u = 0$ and fails univariate gbentness.
- **Amended formalization**: `Papers.arxiv_2402_05677.isNegaGbent_iff_isUnivariateGbent_negaShift`
  and `Papers.arxiv_2402_05677.isNegaGbent_iff_isUnivariateGbent_shift` (in `NegaZ2kShift.lean`).

#### 2b. Omitted base-2 carry in Theorem 3.2

- **Source location**: `akmpp_vectorial_negabent_concepts_f4.tex:885` (Section 3.2, Theorem 3.2,
  `arXiv:2402.05677v1`).
- **Note**: Adding $2^{k-2}\mathrm{Tr}^n_1(x) + 2^{k-1}\sigma(1,x)$ to
  $f(x) = \sum_{j=0}^{k-1} 2^j a_j(x)$ in $\mathbb{Z}_{2^k}$ ($k \ge 2$) produces a base-2 carry
  $a_{k-2}(x)\mathrm{Tr}^n_1(x)$ into bit $k - 1$:
  $b_{k-2}(x) = a_{k-2}(x) + \mathrm{Tr}^n_1(x)$ and
  $b_{k-1}(x) = a_{k-1}(x) + \sigma(1, x) + a_{k-2}(x)\mathrm{Tr}^n_1(x)$. Line 885 (and the
  exponent rewrite on line 894) writes $b_{k-1}(x) = a_{k-1}(x) + \sigma(1,x)$ without the carry
  term.
- **Disproof theorem**: `Papers.arxiv_2402_05677.exists_isNegaGbent_not_carryless_g_shift` (in
  `NegaZ2kShiftWitnesses.lean`) exhibits a nega-gbent function on `GaloisField 2 2` ($k = 2$) whose
  carryless bit-wise shift `![a 0 + Tr, a 1 + σ(1, ·)]` has transform value $2 + 2i$
  (norm $\sqrt{8} \neq 2$) at $u = 0$ and is not univariate gbent.
- **Amended formalization**: `negaShift` and `negaShiftBits` (with `genBoolBitsEquiv_negaShiftBits`
  and `isNegaGbent_iff_isUnivariateGbent_shift` in `NegaZ2kShift.lean`) incorporate the exact
  modular carry $a_{k-2}(x)\mathrm{Tr}^n_1(x)$.

#### 2c. Omitted base-2 carry in Lemma 5 and Theorem 3.3

- **Source location**: `akmpp_vectorial_negabent_concepts_f4.tex:909–912, 981–982` (Section 3.2,
  Lemma 5(1)–(2) and Theorem 3.3, `arXiv:2402.05677v1`).
- **Note**: Just as in Formalization note 2b, the bit expansions of $g$ and $h$ in Lemma
  5(1)–(2) (lines 909–912) and of $g$ in Theorem 3.3 (lines 981–982)
  omit the base-2 carry $a_{k-2}(x)\mathrm{Tr}^n_1(x)$ from the $2^{k-1}$ bit when $k \ge 2$
  (whereas the proof at lines 927 and 936–937 operates directly with the modular shift
  $f(x) + 2^{k-2}\mathrm{Tr}^n_1(x) + 2^{k-1}\sigma(1, x)$ in $\mathbb{Z}_{2^k}$).
- **Disproof theorem**: `Papers.arxiv_2402_05677.exists_not_isNegaZ2kBent_of_carryless_k_shift`
  (in `NegaZ2kShiftWitnesses.lean`) constructs binary bits `a` on `GaloisField 2 4` ($k = 2$) such
  that the carryless shift `genBoolBitsEquiv ![a 0 + Tr, a 1 + σ(1, ·)]` is univariate
  $\mathbb{Z}_4$-bent while `genBoolBitsEquiv a` is not nega-$\mathbb{Z}_4$-bent (nor even
  nega-gbent).
- **Amended formalization**: `Papers.arxiv_2402_05677.isNegaZ2kBent_iff_gbent_and_sub` and
  `Papers.arxiv_2402_05677.isNegaZ2kBent_iff_isUnivariateZ2kBent_shift` (along with
  `isNegaZ2kBent_iff_isUnivariateZ2kBent_negaShift` in `NegaZ2kShiftEquiv.lean`).

---

### 3. Constructions of gbent and $\mathbb{Z}_8$-bent functions from $(\mathcal{A}_m)$ permutations (Section 4.1)

#### 3a. Omitted `y^6` monomials in Example 1

- **Source location**: `akmpp_vectorial_negabent_concepts_f4.tex:1083–1088` (Section 4.1, Example 1,
  `arXiv:2402.05677v1`).
- **Note**: Line 1070 sets $\pi_i(y) = \alpha_i y^6$ ($d = 2^3 - 2 = 6$) and defines
  $f_i(x, y) = \mathrm{Tr}^3_1(x \pi_i(y))$, yet the displayed component equations on lines
  1083–1085 print $a_2(x, y) = \mathrm{Tr}^3_1(x(a y))$, $a_0(x, y) = \mathrm{Tr}^3_1(x(a^2 y))$,
  and $a_1(x, y) = \mathrm{Tr}^3_1(x(a^5 y))$, omitting $y^6$ (and line 1088 orders the bits as
  $a_2 + 2a_0 + 4a_1$ rather than $a_0 + 2a_1 + 4a_2$).
- **Disproof theorem**: `Papers.arxiv_2402_05677.exists_not_isBivariateGbent_example41_linear_typo`
  (in `AmExample41AndTrivial.lean`) proves that for any root $a \in \mathbb{F}_8$ of
  $a^3 + a + 1 = 0$, the literal linear expressions without $y^6$ fail bivariate gbentness under
  both digit orders (`![a₂, a₀, a₁]` and `![a₀, a₁, a₂]`).
- **Amended formalization**: `Papers.arxiv_2402_05677.example41_corrected_isBivariateZ2kBent`
  (in `AmExample41AndTrivial.lean`) restores $y^6$ and establishes both bivariate gbentness and
  bivariate $\mathbb{Z}_8$-bentness for both digit orders on $\mathbb{F}_8$.

#### 3b. Missing hypothesis `m ≥ 3` in Construction 4.2

- **Source location**: `akmpp_vectorial_negabent_concepts_f4.tex:1095` (Section 4.1, Construction
  4.2, `arXiv:2402.05677v1`).
- **Note**: Line 1095 states "Let $m \in \mathbb{N}$" without carrying over the condition
  $m \ge 3$ from Theorem 4.1 (line 1063). When $m = 2$, every
  primitive element $a \in \mathbb{F}_4^\times$ satisfies $1 + a + a^2 = 0$, forcing
  $\alpha_4 = \alpha_1 + \alpha_2 + \alpha_3 = 0$ and making $\pi_4 = 0$ non-bijective; when
  $m = 1$, $\alpha_1 = \alpha_2 = \alpha_3 = \alpha_4 = 1$ coincide. In both cases the construction
  fails to produce a gbent function.
- **Counterexample theorems**: `Papers.arxiv_2402_05677.not_construction_hi_trivial_finrank_two` (on
  `GaloisField 2 2`) and `Papers.arxiv_2402_05677.not_construction_hi_trivial_finrank_one` (on
  `GaloisField 2 1`) in `AmExample41AndTrivial.lean`.
- **Amended formalization**: `Papers.arxiv_2402_05677.construction_hi_trivial` (in
  `AmExample41AndTrivial.lean`) assumes `3 ≤ Module.finrank (ZMod 2) E` and establishes both
  bivariate gbentness and $\mathbb{Z}_8$-bentness for both bit orderings.

#### 3c. Bit ordering in Construction 4.3

- **Source location**: `akmpp_vectorial_negabent_concepts_f4.tex:1165` (Section 4.1, Construction
  4.3, `arXiv:2402.05677v1`).
- **Note**: Lines 1160–1162 set $a_2 = f_1$, $a_0 = f_2 + f_1$, $a_1 = f_3 + f_1$, and line
  1165 then writes $f(x, y) = a_2(x, y) + 2a_0(x, y) + 4a_1(x, y)$, placing $a_1 = f_3 + f_1$
  rather than $a_2 = f_1$ in the most significant bit ($2^2$) required by Proposition 3
  (unlike Example 2, line 1179, which writes
  $f_1 + 2(f_2 + f_1) + 4(f_3 + f_1)$ in the $1 + 2 + 4$ order of $f_1$, $f_2 + f_1$, $f_3 + f_1$
  only after noting the symmetry of the four trivial-offset components; with nontrivial
  $h_i(y) = \mathrm{Tr}^m_1(\alpha_i y^d)$, the asymmetry in $\alpha_i$ breaks gbentness under the
  permuted digit order).
- **Disproof theorem**:
  `Papers.arxiv_2402_05677.exists_not_isBivariateGbent_literal_digit_order_gf256` (in
  `AmNontrivialAndErratum3c.lean`) exhibits $(\alpha_1, \alpha_2, \alpha_3)$ in
  $\mathbb{F}_{2^8}$ (`GaloisField 2 8`) with $d = 101$ ($d^2 \equiv 1 \pmod{255}$) satisfying all
  hypotheses of Construction 4.3, where the literal digit order
  $f_1 + 2(f_2 + f_1) + 4(f_3 + f_1)$ fails dual additivity and is not bivariate gbent.
- **Amended formalization**: `Papers.arxiv_2402_05677.construction_hi_nontrivial` (in
  `AmNontrivialAndErratum3c.lean`) uses `(f₂ + f₁) + 2(f₃ + f₁) + 4f₁` (standard MSB `a₂ = f₁`).

#### 3d. Defining polynomial of $\mathbb{F}_{2^3}$ in Example 2

- **Source location**: `akmpp_vectorial_negabent_concepts_f4.tex:1172` (Section 4.1, Example 2,
  `arXiv:2402.05677v1`).
- **Note**: Line 1172 states $\mathbb{F}_{2^m}^* = \langle a \rangle$ (with $m = 3$) where
  $a^6 + a^4 + a^3 + a + 1 = 0$. Over $\mathbb{F}_2$, $x^6 + x^4 + x^3 + x + 1$ is irreducible
  of degree $6$ (so its roots lie in $\mathbb{F}_{64}$, outside $\mathbb{F}_8$); the intended
  defining relation for $\mathbb{F}_8$ (used in line 1182 and Example 1, line 1070) is
  the primitive cubic $a^3 + a + 1 = 0$.
- **Disproof theorem**: `Papers.arxiv_2402_05677.not_exists_root_deg6_poly_gf8` (in
  `AmExample47Remark48.lean`) proves `∀ a : GaloisField 2 3, a ^ 6 + a ^ 4 + a ^ 3 + a + 1 ≠ 0`.
- **Amended formalization**: `Papers.arxiv_2402_05677.example47_spectrum` and
  `Papers.arxiv_2402_05677.example47_z8_bent` (in `AmExample47Remark48.lean`) assume
  `a ^ 3 + a + 1 = 0` on `GaloisField 2 3`.

---

### 4. Splitting of the forbidden subgroup $N$ for $k > 1$ (Section 3.1)

- **Source location**: `akmpp_vectorial_negabent_concepts_f4.tex:865–872` (Section 3.1, Remark 5,
  after Theorem 3.1, `arXiv:2402.05677v1`).
- **Note**: For any $x \in \mathbb{F}_{2^n}$ with $\mathrm{Tr}^n_1(x) = 1$, Remark 5
  correctly notes that $(x, 0) +_\star (x, 0) = (0, 2^{k-1}) \in N = \{0\} \times \mathbb{Z}_{2^k}$
  (so the coordinate slice $\mathbb{F}_{2^n} \times \{0\}$ is not a subgroup of
  $G = (\mathbb{F}_{2^n} \times \mathbb{Z}_{2^k}, +_\star)$), but concludes from this that *"as
  for $k = 1$, the forbidden subgroup $N$ of $G$ in Theorem 3.1 is non-splitting
  also for $k > 1$, i.e., if $G$ is represented as $(\mathbb{F}_{2^n} \times \mathbb{Z}_{2^k}, +)$
  with the conventional component-wise addition, then the forbidden subgroup is not
  $\{0\} \times (\mathbb{Z}_{2^k}, +)$, but a different subgroup of $G$ isomorphic to
  $\mathbb{Z}_{2^k}$."* In fact, for every $k \ge 2$, the group isomorphism
  $\Phi(x, y) = (x,\, y - 2^{k-1}\sigma(1, x) - 2^{k-2}\mathrm{Tr}^n_1(x))$ from Proposition 5
  maps $N = \{0\} \times \mathbb{Z}_{2^k}$ directly onto $\{0\} \times \mathbb{Z}_{2^k}$ (since
  $\sigma(1, 0) = \mathrm{Tr}^n_1(0) = 0$), and $H = \{\langle x, 2^{k-1}\sigma(1, x) + 2^{k-2}\mathrm{Tr}^n_1(x)\rangle : x \in \mathbb{F}_{2^n}\}$
  is a complementary subgroup satisfying $G = H \oplus N$. Thus $N$ splits in $G$ for every
  $k \ge 2$, and fails to split only at $k = 1$.
- **Counterexample theorems**:
  - `Papers.arxiv_2402_05677.exists_isCompl_negaZ2kForbiddenSubgroup` (in `NegaZ2kTransform.lean`)
    proves `∃ H : AddSubgroup (NegaZ2kGroup E k), IsCompl H (negaZ2kForbiddenSubgroup E k)` for
    every finite extension $E / \mathbb{F}_2$ and every $k \ge 2$.
  - `Papers.arxiv_2402_05677.map_negaZ2kForbiddenSubgroup_splitEquiv` and
    `Papers.arxiv_2402_05677.map_negaZ2kForbiddenSubgroup_finEquiv` prove that the splitting
    isomorphisms map `negaZ2kForbiddenSubgroup E k` onto `AddSubgroup.prod ⊥ ⊤`
    ($\{0\} \times \mathbb{Z}_{2^k}$).
  - `Papers.arxiv_2402_05677.not_exists_isCompl_negaZ2kForbiddenSubgroup_one` proves the sharp
    $k = 1$ contrast `¬ ∃ H : AddSubgroup (NegaZ2kGroup E 1), IsCompl H (negaZ2kForbiddenSubgroup E 1)`.
- **Amended formalization**: Theorem 3.1 itself holds unconditionally for all
  $k \ge 1$ (`isNegaZ2kBent_tfae` and `isNegaZ2kBent_iff_isRelativeDifferenceSet_two_pow_sub` in
  `NegaZ2kTransform.lean`), while `mk_zero_add_self_mem_negaZ2kForbiddenSubgroup` and
  `not_exists_addSubgroup_snd_eq_zero_negaZ2kGroup` capture the valid non-closure observation for
  $\mathbb{F}_{2^n} \times \{0\}$ alongside the $k \ge 2$ vs. $k = 1$ splitting dichotomy.

## Source & Attribution

- **Title**: *Vectorial Negabent Concepts: Similarities, Differences, and Generalizations*
- **Author(s)**: Nurdagül Anbar, Sadmir Kudin, Wilfried Meidl, Enes Pasalic, Alexandr Polujan
- **Copyright**: Copyright © 2024 Nurdagül Anbar, Sadmir Kudin, Wilfried Meidl, Enes Pasalic, Alexandr Polujan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.05677 (`arXiv:2402.05677v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` constitute an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, construction, lemma, proposition, theorem, and corollary in Sections 1–4
of `akmpp_vectorial_negabent_concepts_f4.tex` is formalized in `namespace Papers.arxiv_2402_05677`
and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero
`sorry`s, zero external megatheorems, and zero conjecture axioms.

Nine localized statement discrepancies identified during formalization (unsquared parameter `c` in
the Section 1 univariate modified derivative, Remark 5 after Theorem 3.1 asserting
non-splitting of `N` for `k > 1` in Section 3.1, repeated/carryless shift formulas in Section 3.2,
and missing `y^6` monomials, missing `m ≥ 3` bound, bit ordering, and a degree-6 polynomial typo
in Section 4.1) are shown not to hold as stated by standard-Lean-axioms counterexamples and proved in
amended form across the paper's full theorem chain; see `## Formalization Notes`. Section 4.2
concludes with an open problem (lines 1256–1268) and four open questions, which remain open in the
paper and are not asserted as theorems.

## Canonical Shared Carriers

The formalization reuses shared definitions and theorems from `Mathlib` and `PaperLib`:

- **Relative difference sets**: `Finset.IsRelativeDifferenceSet`, `Finset.addDiffCount`, and
  `Finset.isRelativeDifferenceSet_iff` (`PaperLib.Combinatorics.DifferenceSet.Defs`).
- **Boolean bent functions**: `BooleanFunction.IsBentFunction`,
  `BooleanFunction.boolVecEquivZMod2`, `BooleanFunction.walshHadamardTransform`, and
  `BooleanFunction.walshChar_boolSupport_eq_prod` (`PaperLib.Combinatorics.BooleanFunction.BentFunction`).
- **Finite-field subfield lattice and quadratic forms**: `IntermediateField.frobeniusPow`,
  `IntermediateField.finrank_frobeniusPow_of_dvd`, `quadUpperForm`, and `symplecticBlockSplit`
  (`PaperLib.FieldTheory.Finite.SubfieldLattice`, `PaperLib.FieldTheory.Finite.QuadraticInvolution`).
- **Differential uniformity and APN functions**: `FiniteField.IsAlmostPerfectCNonlinear` and
  `FiniteField.IsDifferentiallyCUniform` (`PaperLib.InformationTheory.DifferentialUniformity.Basic`).
- **Additive characters, cyclotomic roots, and finite-field traces**: `AddChar`, `ZMod.stdAddChar`,
  `IsPrimitiveRoot`, `GaloisField`, `Algebra.trace`, and `FiniteField.trace_surjective` (`Mathlib`).

## Module Map

Root re-export umbrella: [`Papers/arxiv_2402_05677.lean`](Papers/arxiv_2402_05677/).

| Module | Sections / Results Covered | Key Formalized Results |
|:--- |:--- |:--- |
| [`TraceSigma.lean`](Papers/arxiv_2402_05677/TraceSigma.lean) | §1, §2 (Prop. 1), §3.1 (Lemmas 2, 3) | `s2Form`, `hyperbolicForm`, `exists_linearEquiv_s2Form_ones_eq_hyperbolicForm`, `sigmaElem`, `sigmaBool_add`, `forall_sum_sigmaBool_eq_apply_zero_iff`, `traceDualPairEquiv` |
| [`BalancedRDS.lean`](Papers/arxiv_2402_05677/BalancedRDS.lean) | §1 (Eq. (1.1)), §3.1 (Lemma 1) | `IsBalanced`, `isRelativeDifferenceSet_iff_norm_sq_addChar`, `IsAbelianBent`, `isAbelianBent_iff_isBalanced_sub`, `isAbelianBent_iff_isRelativeDifferenceSet` |
| [`CyclotomicRigidity.lean`](Papers/arxiv_2402_05677/CyclotomicRigidity.lean) | §3, §3.1 (Lemma 4) | `zetaTwoPow`, `linearIndependent_zetaTwoPow_pow`, `isBalanced_iff_sum_stdAddChar_eq_zero`, `exists_eq_two_pow_mul_stdAddChar_of_norm_eq` |
| [`PropertyAm.lean`](Papers/arxiv_2402_05677/PropertyAm.lean) | §4 (Thm. 4.1, Remark 6) | `SatisfiesPropertyAm`, `monomialInvolutionPerm`, `satisfiesPropertyAm_monomialInvolutionPerm`, `exists_monomialInvolutionPerm_satisfiesPropertyAm` |
| [`BooleanBent4.lean`](Papers/arxiv_2402_05677/BooleanBent4.lean) | §1 (Eqs. (1.2)–(1.4), Fact 1.1) | `IsMultivariateBent`, `isMultivariateBent_iff_isBentFunction`, `IsMultivariateBent4`, `IsMultivariateNegabent`, `IsUnivariateBent`, `IsUnivariateBent4`, Fact 1.1 shift theorems |
| [`VectorialNegabent.lean`](Papers/arxiv_2402_05677/VectorialNegabent.lean) | §2 (Prop. 1) | `IsVectorialBent`, `IsVectorialNegabent`, `IsVectorialBentNegabent`, `nyberg_bound_of_isVectorialBent`, `vectorialBentNegabent_dim_le`, `exists_affineEquiv_isVectorialBentNegabent` |
| [`VectorialBent4.lean`](Papers/arxiv_2402_05677/VectorialBent4.lean) | §2 (Eq. (2.1), Prop. 2) | `IsModifiedPlanar`, `IsUnivariateVectorialBent4`, `TwistedGraphGroup`, `isUnivariateVectorialBent4_tfae`, `maioranaMcFarlandBentBent4_isBentBent4` |
| [`VectorialBent4Comparison.lean`](Papers/arxiv_2402_05677/VectorialBent4Comparison.lean) | §1 (L177–199), §2 (Remarks 1–2, comparison), Note 1 | `twistedGraphGroupAddEquiv`, `isUnivariateBent4_iff_isBalanced_deriv`, `exists_isUnivariateBent4_not_isBalanced_linear_c_deriv`, `isUnivariateVectorialNegabent_iff_forall_twistedGraph_rds`, `exists_isUnivariateVectorialBent4_not_vectorialBent_modifiedPlanar` |
| [`GeneralizedBent.lean`](Papers/arxiv_2402_05677/GeneralizedBent.lean) | §3 (Prop. 3), §3.2 (Lemma 6), §4 | `genBoolBitsEquiv`, `IsMvZ2kBent`, `IsMvGbent`, `IsUnivariateZ2kBent`, `IsUnivariateGbent`, `IsBivariateZ2kBent`, `IsBivariateGbent`, dual additivity characterizations |
| [`BentPartitions.lean`](Papers/arxiv_2402_05677/BentPartitions.lean) | §3 (L463–498, Def. 1, Prop. 4) | `isMvZ2kBent_iff_forall_two_pow_mul_isMvGbent`, `not_isMvZ2kBent_of_odd`, `IsBentPartition`, `IsNormalBentPartition`, `IsNormalBentPartition.isMvZ2kBent`, `exists_isMvZ2kBent_two_mul` |
| [`NegaZ2kTransform.lean`](Papers/arxiv_2402_05677/NegaZ2kTransform.lean) | §3.1 (Props. 5–6, Defs. 2–3, Eq. (3.10), Thm. 3.1, Remark 5), Note 4 | `NegaZ2kGroup`, `negaZ2kGroupFinEquiv`, `nonempty_negaZ2kGroup_one_addEquiv_prod_zmod4`, `negaZ2kChar_equiv`, `negaZ2kTransform`, `IsNegaZ2kBent`, `isNegaZ2kBent_tfae`, `exists_isCompl_negaZ2kForbiddenSubgroup`, `not_exists_isCompl_negaZ2kForbiddenSubgroup_one` |
| [`NegaZ2kShift.lean`](Papers/arxiv_2402_05677/NegaZ2kShift.lean) | §3.2 (Thm. 3.2, Lemma 6) | `IsNegaGbent`, `negaShift`, `negaShiftBits`, `isNegaGbent_iff_isUnivariateGbent_shift`, `IsUnivariateGbent.add_top_trace`, `IsUnivariateZ2kBent.add_top_trace` |
| [`NegaZ2kShiftEquiv.lean`](Papers/arxiv_2402_05677/NegaZ2kShiftEquiv.lean) | §3.2 (Lemma 5, Thm. 3.3, Cor. 1) | `isNegaZ2kBent_iff_gbent_and_sub`, `isNegaZ2kBent_iff_isUnivariateZ2kBent_shift`, `not_isNegaZ2kBent_of_odd`, `isNegaZ2kBent_one_zero` |
| [`NegaZ2kShiftWitnesses.lean`](Papers/arxiv_2402_05677/NegaZ2kShiftWitnesses.lean) | §3.2 witnesses & Formalization notes 2a–2c | `exists_isNegaGbent_not_literal_g_shift`, `exists_isNegaGbent_not_carryless_g_shift`, `exists_isNegaZ2kBent_galoisField_two_four`, `exists_not_isNegaZ2kBent_of_carryless_k_shift`, `exists_isNegaZ2kBent_one_galoisField_two_three` |
| [`AmConstructions.lean`](Papers/arxiv_2402_05677/AmConstructions.lean) | §4 (Eq. (4.1), Def. 4, L1025–1059) | `isBivariateGbent_of_satisfiesPropertyAm`, `isBivariateZ2kBent_of_satisfiesPropertyAm_linear`, `isBivariateZ2kBent_akm22_example` |
| [`AmExample41AndTrivial.lean`](Papers/arxiv_2402_05677/AmExample41AndTrivial.lean) | §4.1 (Example 1, Construction 4.2), Formalization notes 3a–3b | `exists_akm22_example_galoisField_two_three`, `example41_corrected_isBivariateZ2kBent`, `exists_not_isBivariateGbent_example41_linear_typo`, `construction_hi_trivial`, `not_construction_hi_trivial_finrank_two`, `not_construction_hi_trivial_finrank_one` |
| [`AmNontrivialAndErratum3c.lean`](Papers/arxiv_2402_05677/AmNontrivialAndErratum3c.lean) | §4.1 (Prop. 7, Construction 4.3), Formalization note 3c | `prop_nontrivial_hi_correct`, `construction_hi_nontrivial`, `exists_not_isBivariateGbent_literal_digit_order_gf256` |
| [`AmExample47Remark48.lean`](Papers/arxiv_2402_05677/AmExample47Remark48.lean) | §4.1 (Example 2, Remark 6), Formalization note 3d | `not_exists_root_deg6_poly_gf8`, `example47_spectrum`, `example47_z8_bent`, `remark_subfield_chain_hi`, `exists_remark_subfield_chain_hi_galoisField_two_six`, `remark_flat_hi` |
| [`InverseGbent.lean`](Papers/arxiv_2402_05677/InverseGbent.lean) | §4.2 (Prop. 8, Thm. 4.4) | `isAlmostPerfectCNonlinear_inv_of_odd`, `isDifferentiallyCUniform_inv_four_of_even`, `not_isBivariateGbent_linear_inv`, `isBivariateZ2kBent_inverse`, `not_bijective_mul_inv_add_self` |
