# Lean 4 Formalization of `arXiv:2409.06376`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of:

> J. C. Rosales, R. Tapia-Ramos, and A. Vigneron-Tenorio,
> *A computational approach to the study of finite-complement submonoids of an affine cone*,
> `arXiv:2409.06376` (`main.tex`).

## Scope

- Every compiled definition, proposition, lemma, theorem, corollary, algorithm specification, and
  mathematical conjecture across Sections 1–5 of `arXiv:2409.06376` is formalized inside
  `namespace Papers.arxiv_2409_06376`, built on the reusable cone-semigroup theory in
  `PaperLib.Algebra.AffineMonoid.ConeSemigroup.{Basic,MonomialInvariants,WilfConjectures}`
  and Mathlib's `AddSubmonoid (Fin p →₀ ℕ)` and `MonomialOrder (Fin p)` / `MonomialOrder.degLex`.
- Six minor mathematical discrepancies in the source preprint (affecting Proposition 1,
  Proposition 7, Theorem 20 & Algorithm 3 in Section 3, Lemma 27, Lemma 28, and Lemma 37 in
  Section 5) are recorded with compiling counterexamples or repaired hypotheses and sharp amended
  theorems in `## Formalization Notes`.
- Non-theorem empirical software tables (Table 1 for `g = 5..12`, Table 2 for `g = 1..9`, and
  the `Normaliz`/`Mathematica` counts of 202 and 500 in Example 22) are computational
  illustrations rather than proved claims; key representative examples (Example 6 interval,
  Example 8, Example 11, ordinary `(7, 3)` with `e(S) = 169` in Example 36, mult-embedded
  `k = 3, m = (4, 2)` with `e(S) = 209` in Example 41) are formalized and proved.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** Open conjectures discussed in the
  paper (`ConeSemigroup.GeneralizedWilfConjecture`, `ConeSemigroup.ExtendedWilfConjecture`, and
  `Papers.arxiv_2409_06376.bSemigroupGenusStrictMonoConjecture`) are defined strictly as `Prop`
  predicates and are never assumed in any proof.

## Module Map

### Paper Modules (`Papers/arxiv_2409_06376/`)

| Module | Paper Section | Key Declarations (`Papers.arxiv_2409_06376.*`) |
| --- | --- | --- |
| `Papers/arxiv_2409_06376.lean` | Umbrella | Re-exports all five section modules |
| `FixedFrobeniusGenus.lean` | Section 1 | `erratum_EIrreducible_not_addClosed`, `prop_EIrreducible_repaired`, `prop_S_irred`, `coro_CistoHuecos`, `thm_cacCFG`, `coro_cacCFG`, `thm_algComputeCFrGenus_eq`, `erratum_propn_false`, `prop_propn_repaired`, `exampleNota19_genus_lt_smallCount`, `coro_CoroAgse`, `prop_prosetF` |
| `BSemigroups.lean` | Section 2 | `boxClosure`, `IsBSemigroup`, `bRoot`, `alphaElem`, `thm_tree`, `thm_algComputeBFr_eq`, `prop_cotaBsemig`, `coro_cotaBsemig_orthant`, `bFrobeniusSetOfGenus_eq`, `bSemigroupGenusStrictMonoConjecture` |
| `PartitionTree.lean` | Section 3 | `boxSetoid`, `prop_PropUnion_quotient`, `prop_PropUnion_disjoint`, `semigroupsWithFb_eq_biUnion_boxClass`, `lambdaElem`, `lemma_adjoin_lambda`, `erratum_classTree_root_empty_under_paper_formula`, `erratum_classTree_without_box_guard_leaves_class`, `thm_classTree`, `thm_algComputeClass_eq`, `thm_algComputeFb_eq` |
| `OrdinarySemigroups.lean` | Section 4 | `prop_ordinary_genus_lt_embeddingDim`, `lemma_satu_arf`, `prop_ordinary_saturated`, `coro_ordinary_arf`, `erratum_upperboundMSG_one_ray`, `lemma_upperboundMSG`, `lemma_lowerboundMSG`, `prop_propOR0_msg`, `prop_propOR0_embeddingDim`, `prop_propOr2_msg`, `prop_propOr2_embeddingDim`, `prop_propAUX`, `coro_coroORWilf`, `example_ordinary_7_3` |
| `MultEmbeddedSemigroups.lean` | Section 5 | `multEmbeddedSemigroup`, `erratum_multEmbedded_upperbound_axis`, `remark_nota_cota`, `lemma_multEmbedded_upperboundMSG`, `thm_thrmEmbedded_pairwise_disjoint`, `thm_thrmEmbedded_msg`, `thm_thrmEmbedded_embeddingDim`, `coro_multEmbedded_wilf`, `example_multEmbedded_4_2` |

### Reusable Foundation Modules (`PaperLib/Algebra/AffineMonoid/ConeSemigroup/`)

- `Basic.lean`: affine integer cones, rational/real conic lattice point coincidence, primitive
  ray generators, extremal rays, `C`-semigroups, gaps, genus, minimal generating sets (`msg`),
  automatic finite generation, Hilbert basis identification, cone order boxes, special gaps,
  irreducibility, and saturated/Arf submonoids.
- `MonomialInvariants.lean`: finite initial segments, primary weights, Frobenius element,
  Frobenius rank $\mathcal{N}(f)$, small elements and counting identity, multiplicity, conductor,
  ray multiplicities, ordinary semigroups $S_c$, $\Delta(f)$, irreducible $\Delta(\mathcal{C}, f)$,
  irreducibility genus characterization, and `degLex` specialization.
- `WilfConjectures.lean`: gap-dominated sets ($\gamma(S)$, $\nu(S)$), Generalized Wilf Conjecture
  (Cisto et al. 2020), Extended Wilf Conjecture (García-García et al. 2018), and the implication
  from Generalized Wilf to Extended Wilf.

## Formalization Notes

Source checked: `main.tex` (`arXiv:2409.06376`, submitted
2024-09-10). Each entry below records a compiled statement in `arXiv:2409.06376` that is
not valid under the stated hypotheses as written under the paper's standing assumptions, together with a
machine-checked counterexample (where applicable) and a sharp amended theorem in `Papers/arxiv_2409_06376/`.

---

### 1. Proposition 1 (Section 1, `main.tex` lines 113–120)

- **Compiled statement**: For any $\mathcal{C}$-semigroup $S$ and $f \in \mathcal{C} \setminus \{0\}$,
  the set
  $$\Delta(S, f) = (\mathcal{C} \setminus \{f\}) \setminus \{x \in S \setminus \{0\} \mid x \le_{\mathcal{C}} f \text{ and } x \preceq f/2\}$$
  is an irreducible $\mathcal{C}$-semigroup with Frobenius element $f$.
- **Why it fails**: When $S \subsetneq \mathcal{C}$ omits an element $x \le_{\mathcal{C}} f$ with
  $2x \preceq f$, that element $x$ remains inside $\Delta(S, f)$ while its multiples (such as $2x$)
  may be removed, breaking additive closure.
- **Counterexample** (`Papers.arxiv_2409_06376.erratum_EIrreducible_not_addClosed` in
  `FixedFrobeniusGenus.lean`): Take $\mathcal{C} = \mathbb{N}^2$, the degree lexicographic order,
  $f = (5, 0)$, and $S = \mathbb{N}^2 \setminus \{(1, 0), (3, 0)\}$. Then
  $(1, 0) \in \Delta(S, f)$ because $(1, 0) \notin S$, whereas
  $(1, 0) + (1, 0) = (2, 0) \notin \Delta(S, f)$ because $(2, 0) \in S$, $(2, 0) \le (5, 0)$, and
  $2 \cdot (2, 0) = (4, 0) \preceq (5, 0)$. Hence $\Delta(S, f)$ is not closed under addition.
- **Adjusted formulation** (`Papers.arxiv_2409_06376.prop_EIrreducible_repaired` and
  `ConeSemigroup.isIrreducibleConeSemigroup_irreducibleDelta`): Taking $S = \mathcal{C}$ (which is
  the sole case invoked in Theorem 4 and Proposition 14),
  $\Delta(\mathcal{C}, f)$ is always an irreducible $\mathcal{C}$-semigroup with Frobenius element
  $f$ and genus $\lceil \sharp\mathcal{B}(f) / 2 \rceil$.

---

### 2. Proposition 7 (Section 1, `main.tex` lines 223–225)

- **Compiled statement**: For $f \in \mathcal{C} \setminus \{0\}$ and $g$ with
  $\lceil \sharp\mathcal{B}(f)/2 \rceil \le g \le \mathcal{N}(f)$,
  $S \in \mathfrak{C}(Fb=f, gen=g)$ if and only if $\mathrm{n}(S) = \mathcal{N}(f) - 1 - g$ and
  $\mathrm{g}(S) = g$.
- **Why it fails**: Because $0 \in \mathrm{N}(S)$ (consistent with line 83, line 221
  $\mathrm{n}(S) - 1 + \mathrm{g}(S) = \mathcal{N}(\mathrm{Fb}(S))$, Corollary 9
  on line 244, and line 670 $\mathrm{n}(S_c) = 1$), solving line 221 for $\mathrm{n}(S)$ gives
  $\mathrm{n}(S) = \mathcal{N}(f) + 1 - g$ rather than $\mathcal{N}(f) - 1 - g$. (Similarly, in
  Example 8 on line 230, the depicted $\mathbb{N}^2$-semigroup has
  $\mathrm{g}(S) = 9$, $\mathrm{Fb}(S) = (5, 1)$, $\mathcal{N}(5, 1) = 26$, and therefore
  $\mathrm{n}(S) = 26 + 1 - 9 = 18$ rather than $17$, though $\mathrm{n}(S) > \mathrm{g}(S)$
  still holds.)
- **Counterexample** (`Papers.arxiv_2409_06376.erratum_propn_false` in
  `FixedFrobeniusGenus.lean`): For $\mathcal{C} = \mathbb{N}^2$, `degLex`, $f = (2, 2)$, $g = 5$,
  and $S = \Delta(\mathbb{N}^2, (2, 2)) \in \mathfrak{C}(Fb=(2,2), gen=5)$, we have
  $\mathcal{N}(2, 2) = 12$ and $\mathrm{n}(S) = 8 \neq 6 = 12 - 1 - 5$.
- **Adjusted formulation** (`Papers.arxiv_2409_06376.prop_propn_repaired`): Under finite initial
  segments, $S \in \mathfrak{C}(Fb=f, gen=g)$ if and only if
  $\mathrm{n}(S) = \mathcal{N}(f) + 1 - g$ and $\mathrm{g}(S) = g$.

---

### 3. Theorem 20 (Section 3, `main.tex` lines 446–450) and Algorithm 3 (line 475)

- **Compiled statement**: In the tree $G([R])$ with root $\mathcal{O}(R)$, the set of children of
  any $T \in [R]$ is $\{T \setminus \{x\} \mid x \in \mathrm{msg}(T) \text{ and } 0 \neq \lambda(T) \prec x \prec f\}$.
- **Why it fails** (two independent issues):
  1. At the root $T = \mathcal{O}(R) \in \mathfrak{B}(Fb=f)$, the outside-box gap set
     $(\mathcal{C} \setminus \mathcal{B}(f)) \cap \mathcal{H}(T)$ is empty, so $\lambda(T) = 0$.
     Requiring $0 \neq \lambda(T)$ forces the root to have no children at all, even when $[R]$ has
     strictly more than one element.
  2. Even after dropping $0 \neq \lambda(T)$, removing a minimal generator $x \in \mathrm{msg}(T)$
     that lies inside $\mathcal{B}(f)$ changes $T \cap \mathcal{B}(f)$, so $T \setminus \{x\} \notin [R]$.
- **Counterexamples** (`PartitionTree.lean`):
  1. `Papers.arxiv_2409_06376.erratum_classTree_root_empty_under_paper_formula`: For
     $\mathcal{C} = \mathbb{N}^2$, `degLex`, $f = (2, 2)$, and $R = (\mathbb{N}^2 \setminus \mathcal{B}(f)) \cup \{0\}$,
     the literal formula yields $\emptyset$, whereas removing $(0, 3) \in \mathrm{msg}(R) \setminus \mathcal{B}(f)$
     produces a valid child of $R$ in $G([R])$.
  2. `Papers.arxiv_2409_06376.erratum_classTree_without_box_guard_leaves_class`: For
     $\mathcal{C} = \mathbb{N}^2$, `degLex`, $f = (2, 2)$, and the $\mathcal{B}$-semigroup
     $R = \mathcal{O}(S)$ of Example 21 (lines 484–490), $(1, 2) \in \mathrm{msg}(R) \cap \mathcal{B}(2, 2)$
     satisfies $0 = \lambda(R) \prec (1, 2) \prec (2, 2)$, yet $R \setminus \{(1, 2)\} \notin [R]$.
- **Adjusted formulation** (`Papers.arxiv_2409_06376.thm_classTree` and `thm_algComputeClass_eq`):
  For every $T \in [R]$, the exact set of children of $T$ in $G([R])$ is
  $$\{T \setminus \{x\} \mid x \in \mathrm{msg}(T) \setminus \mathcal{B}(f) \text{ and } \lambda(T) \prec x \prec f\}.$$

---

### 4. Lemma 27 (Section 4, `main.tex` lines 564–574)

- **Compiled statement**: For any ordinary $\mathcal{C}$-semigroup $S_c$ with $t$ extremal rays
  and any $x \in \mathrm{msg}(S_c)$, $\pi_{\preceq}(x) \le \pi_{\preceq}(m)$, where
  $m = \sum_{i=1}^t \mathrm{mult}_i(S_c)$.
- **Why it fails**: When $\mathcal{C}$ has only $t = 1$ extremal ray, the sum
  $\sum_{i \neq j} \pi_{\preceq}(m_i)$ in the proof (line 570) is empty (equal to $0$), so it
  cannot dominate $\pi_{\preceq}(c)$.
- **Counterexample** (`Papers.arxiv_2409_06376.erratum_upperboundMSG_one_ray` in
  `OrdinarySemigroups.lean`): Take $p = 1$, $\mathcal{C} = \mathbb{N}$ ($t = 1$ extremal ray),
  `degLex` with primary weight $w = (1)$, and $c = 3$. Then $S_3 = \{0, 3, 4, 5, \dots\}$ has
  $\mathrm{mult}_1(S_3) = 3$, yet $5 \in \mathrm{msg}(S_3)$ satisfies $\pi(5) = 5 > 3 = \pi(m)$.
- **Adjusted formulation** (`Papers.arxiv_2409_06376.lemma_upperboundMSG`): Adding the hypothesis
  $t \ge 2$ (`2 ≤ (ConeSemigroup.extremalRays C).card`, which holds for $\mathcal{C} = \mathbb{N}^2$
  and every cone of dimension $\ge 2$) makes the bound hold for all ordinary $\mathcal{C}$-semigroups.

---

### 5. Lemma 28 (Section 4, `main.tex` lines 578–585)

- **Compiled statement**: For an ordinary $\mathcal{C}$-semigroup $S_c$ with $c \neq 0$, if
  $x \in S_c$ satisfies $\pi_{\preceq}(x) < 2\pi_{\preceq}(c)$, then $x \in \mathrm{msg}(S_c)$.
- **Why it fails for $x = 0$**: By definition, $0 \in S_c$. When $c \neq 0$ (and the primary weight
  vector has positive entries), $\pi_{\preceq}(0) = 0 < 2\pi_{\preceq}(c)$, yet $0$ is never a
  minimal generator of $S_c$ ($0 \notin \mathrm{msg}(S_c)$).
- **Adjusted formulation** (`Papers.arxiv_2409_06376.lemma_lowerboundMSG` in
  `OrdinarySemigroups.lean`): Explicitly adds the intended hypothesis `hx0 : x ≠ 0`. For every
  nonzero $x \in S_c$ with $\pi_{\preceq}(x) < 2\pi_{\preceq}(c)$, $x \in \mathrm{msg}(S_c)$.

---

### 6. Lemma 37 (Section 5, `main.tex` lines 706–711)

- **Compiled statement**: For a mult-embedded $\mathbb{N}^2$-semigroup $S$ ordered by `degLex`
  with multiplicity $m \neq 0$ and conductor $km$ ($k \ge 1$), if $x \in \mathbb{N}^2$ satisfies
  $\pi(x) > \pi(\mathrm{mult}_1(S)) + \pi(\mathrm{mult}_2(S))$, then $x \notin \mathrm{msg}(S)$.
- **Why it fails**: When $k \ge 2$ and $m$ lies on a coordinate axis ($m_1 = 0$ or $m_2 = 0$),
  the ray multiplicity of $S$ along that axis is $m$ itself rather than $\mathrm{mult}_i(S_{km})$,
  which strictly lowers $\pi(\mathrm{mult}_1(S)) + \pi(\mathrm{mult}_2(S))$ below the bound from
  Lemma 27 applied to $S_{km}$. (Notice Remark 38 on
  line 714 already computes $\pi(\mathrm{mult}_1(S_{km})) + \pi(\mathrm{mult}_2(S_{km}))$.)
- **Counterexample** (`Papers.arxiv_2409_06376.erratum_multEmbedded_upperbound_axis` in
  `MultEmbeddedSemigroups.lean`): Take $k = 2$ and $m = (0, 2)$, so $S = \{0, (0, 2)\} \sqcup S_{(0, 4)}$.
  Then $\mathrm{mult}_1(S) = (4, 0)$ and $\mathrm{mult}_2(S) = (0, 2)$, giving sum $6$, whereas
  $(7, 0) \in \mathrm{msg}(S)$ has $\pi(7, 0) = 7 > 6$.
- **Adjusted formulation** (`Papers.arxiv_2409_06376.lemma_multEmbedded_upperboundMSG`): Replacing
  $\mathrm{mult}_i(S)$ by $\mathrm{mult}_i(S_{km})$ restores the exact bound
  $\pi(x) > \pi(\mathrm{mult}_1(S_{km})) + \pi(\mathrm{mult}_2(S_{km})) \implies x \notin \mathrm{msg}(S)$
  matching Remark 38 and the proof in line 710.

## Source & Attribution

- **Title**: *A computational approach to the study of finite-complement submonoids of an affine cone*
- **Author(s)**: J. C. Rosales, R. Tapia-Ramos, A. Vigneron-Tenorio
- **Copyright**: Copyright © 2024 J. C. Rosales, R. Tapia-Ramos, A. Vigneron-Tenorio (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.06376 (`arXiv:2409.06376v1`); arXiv math.AC
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
