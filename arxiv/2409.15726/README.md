# Some Properties of Selectively Star-CCC Spaces (`arXiv:2409.15726`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Some properties of selectively star-ccc spaces*
- **Author(s)**: Yuan Sun
- **Copyright**: Copyright © 2024 Yuan Sun (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.15726 (`arXiv:2409.15726v1`, `v1`, 2024-09-24); arXiv math.GN (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (including `## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Mathematical Overview & Scope

This directory formalizes under standard Lean axioms Yuan Sun's paper *Some properties of
selectively star-ccc spaces* (`arXiv:2409.15726`, `v1`), which investigates Aurichi's selectively
ccc property and Bal–Kočinac's selectively $k$-star-ccc properties in relation to the countable
chain condition (CCC), the discrete countable chain condition (DCCC), and the $k$-star-Lindelöf
($k$-SL), strongly $k$-star-Lindelöf ($k$-SSL), weakly (strongly) $k$-star-Lindelöf, and
$\omega$-star-Lindelöf covering hierarchies.

All definitions, general implications, inline hierarchy comparisons, separation-axiom equivalences,
cited comparison theorems, remark reductions, and counterexample existence results in Sections 1–3
are formalized inside `namespace Papers.arxiv_2409_15726`:

1. **General star-covering & selective-ccc theory (Sections 1 & 2)**:
   - Iterated star operators $\mathrm{st}^k(A, \mathcal{U})$ and $\mathrm{ST}^k(A, \mathcal{U})$,
     elementary covering hierarchy implications (including comparison with Xuan–Song's Lindelöf-star
     definition in `Papers.arxiv_2409_15726.isStarLindelof_one_of_exists_isLindelof_starOf` and
     `Papers.arxiv_2409_15726.IsWeaklyStarLindelof.isWeaklyStronglyStarLindelof_succ`), and
     homeomorphism invariance.
   - Every selectively $k$-star-ccc space is $k$-SL
     (`Papers.arxiv_2409_15726.IsSelectivelyStarCCC.isStarLindelof`), and every nonempty $k$-SL
     space is selectively $(k + 1)$-star-ccc
     (`Papers.arxiv_2409_15726.IsStarLindelof.isSelectivelyStarCCC_succ`), so every nonempty
     weakly Lindelöf or CCC space is selectively $2$-star-ccc
     (`Papers.arxiv_2409_15726.IsWeaklyLindelof.isSelectivelyStarCCC_two`,
     `Papers.arxiv_2409_15726.HasCCC.isSelectivelyStarCCC_two`).
   - Selectively $\omega$-star-ccc is equivalent to $\omega$-SL on nonempty spaces
     (`Papers.arxiv_2409_15726.isSelectivelyOmegaStarCCC_iff_isOmegaStarLindelof`).
2. **Chain condition equivalences under separation axioms (Sections 1 & 2)**:
   - Unconditional transfinite-recursion proof that DCCC implies weakly $1$-SL
     (`Papers.arxiv_2409_15726.HasDCCC.isWeaklyStarLindelof_one`), regular collapse of
     $\omega$-SL, weakly $k$-SL ($k \ge 1$), $k$-SL ($k \ge 2$), weakly $k$-SSL ($k \ge 2$),
     $k$-SSL ($k \ge 3$), and selectively $k$-star-ccc ($k \ge 3$) to DCCC
     (`Papers.arxiv_2409_15726.dccc_tfae_of_regularSpace`,
     `Papers.arxiv_2409_15726.dccc_selectivelyStarCCC_tfae_of_regularSpace`,
     `Papers.arxiv_2409_15726.hasDCCC_iff_isWeaklyStronglyStarLindelof_of_regularSpace`,
     `Papers.arxiv_2409_15726.hasDCCC_iff_isStronglyStarLindelof_of_regularSpace`), normal
     ($T_4$ / $R_0$) collapse of DCCC, weakly $1$-SSL, $2$-SSL, and selectively $3$-star-ccc
     (`Papers.arxiv_2409_15726.dccc_tfae_of_normalSpace`,
     `Papers.arxiv_2409_15726.dccc_selectivelyStarCCC_tfae_of_normalSpace`,
     `Papers.arxiv_2409_15726.isWeaklyStronglyStarLindelof_one_iff_isSelectivelyStarCCC_three_of_normalSpace`),
     and perfectly normal equivalence of CCC, weakly Lindelöf, and $1$-SL
     (`Papers.arxiv_2409_15726.ccc_tfae_of_perfectlyNormalSpace`).
   - Implications from selectively $1$-star-ccc to DCCC and weakly $1$-SSL in $R_0$ (hence $T_1$)
     spaces (`Papers.arxiv_2409_15726.IsSelectivelyStarCCC.hasDCCC_of_r0Space`,
     `Papers.arxiv_2409_15726.IsSelectivelyStarCCC.isWeaklyStronglyStarLindelof_one_of_r0Space`),
     paired with a non-$R_0$ sharpness counterexample
     (`Papers.arxiv_2409_15726.exists_isSelectivelyStarCCC_one_not_hasDCCC`).
   - Equivalence of the open normal-space Questions 2.8 and 2.9 and their reduction to normal
     $2$-SSL non-$1$-SL spaces from the Remark following Question 2.9
     (`Papers.arxiv_2409_15726.exists_normal_isWeaklyStronglyStarLindelof_one_not_two_starCCC_iff`,
     `Papers.arxiv_2409_15726.exists_normal_two_ssl_not_one_sl_of_question`).
     Questions 2.7–2.9 themselves remain open questions posed by the author.
3. **Distinguishing examples and product counterexamples (Sections 1 & 3)**:
   - Ordinal space $[0, \omega_1)$
     (`Papers.arxiv_2409_15726.firstUncountableOrdinal_example_properties`), Isbell–Mrówka space
     $\Psi(\omega)$ (`Papers.arxiv_2409_15726.PsiOmega`,
     `Papers.arxiv_2409_15726.firstCountableTopology_psiOmega`,
     `Papers.arxiv_2409_15726.separableSpace_psiOmega`,
     `Papers.arxiv_2409_15726.locallyCompactSpace_psiOmega`,
     `Papers.arxiv_2409_15726.isClosed_and_discrete_and_not_countable_rem_psiOmega`,
     `Papers.arxiv_2409_15726.psiOmega_example_properties`), ordinal product
     $[0, \omega_1) \times [0, \omega_1]$
     (`Papers.arxiv_2409_15726.exists_t2Space_isStronglyStarLindelof_one_not_isSelectivelyStarCCC_one`),
     product of $\Psi(\omega)$ with a compact fan
     (`Papers.arxiv_2409_15726.exists_not_isSelectivelyStarCCC_one_prod_compactSpace`,
     `Papers.arxiv_2409_15726.exists_not_isStronglyStarLindelof_one_prod_compactSpace`,
     `Papers.arxiv_2409_15726.exists_t35Space_hasDCCC_not_isSelectivelyStarCCC_one`,
     `Papers.arxiv_2409_15726.exists_t35Space_isSelectivelyStarCCC_two_not_ssl_not_one`), and
     Michael-type Cantor modifications over Bernstein sets
     (`Papers.arxiv_2409_15726.exists_t35Space_lindelofSpace_prod_not_isSelectivelyStarCCC_one`).
   - General $(2n + 1)$-piece (`Papers.arxiv_2409_15726.SarkhelSpace`) and $2$-piece
     (`Papers.arxiv_2409_15726.SarkhelPrimeOneSpace`) Sarkhel refinement topologies, instantiated
     on the compact first-countable lexicographic square `TopologicalSpace.LexUnitSquare` to
     establish both parts of Example 3.4
     (`Papers.arxiv_2409_15726.exists_t2Space_firstCountable_isStarLindelof_one_not_isSelectivelyStarCCC_one`
     and `Papers.arxiv_2409_15726.exists_t2Space_firstCountable_isStarLindelof_two_counterexample`),
     alongside verified counterexamples documenting two proof-level construction discrepancies on
     the closed long line $(X, \tau_1')$ and open long ray $(Y, \tau_1)$, $(Y, \tau_2)$ (see
     `## Formalization Notes`).

---

## Module Map

| Source Section / Item (`main.tex`) | Lean Module | Key Declarations (`Papers.arxiv_2409_15726`) |
| :--- | :--- | :--- |
| §1 Iterated stars (`main.tex:56`), Defs. 1.1–1.6, 1.8–1.9, inline hierarchy (`main.tex:71-90`), Thm. 1.7(1a), Thm. 1.10(1); §2 Thms. 2.1, 2.2, 2.5, Cor. 2.3, Def. 2.4 | `Papers/arxiv_2409_15726/Defs.lean` | `iteratedStar`, `iteratedStarFamily`, `HasCCC`, `HasDCCC`, `IsStarLindelof`, `IsStronglyStarLindelof`, `IsWeaklyLindelof`, `IsWeaklyStarLindelof`, `IsWeaklyStronglyStarLindelof`, `IsOmegaStarLindelof`, `IsSelectivelyCCC`, `IsSelectivelyStarCCC`, `IsSelectivelyOmegaStarCCC`, `isStarLindelof_one_of_exists_isLindelof_starOf`, `IsWeaklyStarLindelof.isWeaklyStronglyStarLindelof_succ`, `IsSelectivelyStarCCC.isStarLindelof`, `IsStarLindelof.isSelectivelyStarCCC_succ`, `IsWeaklyLindelof.isSelectivelyStarCCC_two`, `HasCCC.isSelectivelyStarCCC_two`, `isSelectivelyOmegaStarCCC_iff_isOmegaStarLindelof`, `isSelectivelyCCC_real`, `hasCCC_and_isStarLindelof_and_not_isSelectivelyStarCCC_empty` |
| §1 Thm. 1.7(1b, 2, 3, 4), Thm. 1.10(2a, 2b); §2 Cor. 2.6(1, 2), Remark (`main.tex:209-212`) | `Papers/arxiv_2409_15726/ChainConditions.lean` | `HasDCCC.isWeaklyStarLindelof_one`, `IsOmegaStarLindelof.hasDCCC_of_regularSpace`, `dccc_tfae_of_regularSpace`, `hasDCCC_iff_isWeaklyStronglyStarLindelof_of_regularSpace`, `hasDCCC_iff_isStronglyStarLindelof_of_regularSpace`, `HasDCCC.isWeaklyStronglyStarLindelof_one_of_normalSpace`, `dccc_tfae_of_normalSpace`, `ccc_tfae_of_perfectlyNormalSpace`, `dccc_selectivelyStarCCC_tfae_of_regularSpace`, `dccc_selectivelyStarCCC_tfae_of_normalSpace`, `isWeaklyStronglyStarLindelof_one_iff_isSelectivelyStarCCC_three_of_normalSpace`, `exists_normal_isWeaklyStronglyStarLindelof_one_not_two_starCCC_iff`, `exists_normal_two_ssl_not_one_sl_of_question`, `IsSelectivelyStarCCC.hasDCCC_of_t1Space`, `IsSelectivelyStarCCC.isWeaklyStronglyStarLindelof_one_of_t1Space`, `exists_isSelectivelyStarCCC_one_not_hasDCCC`, `isDiscreteOpenFamily_range_even_Ioo_real`, `isMaximalPairwiseDisjointOpenFamily_Iio_Ioi_real`, `perfectlyNormal_joint_witness_real` |
| §1 Thm. 1.10(2c, 3, 4a, 4b); §3 Examples 3.1, 3.2, 3.3 (statement), 3.5 | `Papers/arxiv_2409_15726/OrdinalPsiExamples.lean` | `firstUncountableOrdinal_example_properties`, `PsiOmega`, `t2Space_psiOmega`, `firstCountableTopology_psiOmega`, `separableSpace_psiOmega`, `locallyCompactSpace_psiOmega`, `isClosed_and_discrete_and_not_countable_rem_psiOmega`, `psiOmega_example_properties`, `exists_t2Space_isStronglyStarLindelof_one_not_isSelectivelyStarCCC_one`, `exists_not_isSelectivelyStarCCC_one_prod_compactSpace`, `exists_not_isStronglyStarLindelof_one_prod_compactSpace`, `exists_t35Space_hasDCCC_not_isSelectivelyStarCCC_one`, `exists_t35Space_isSelectivelyStarCCC_two_not_ssl_not_one`, `exists_t35Space_lindelofSpace_prod_not_isSelectivelyStarCCC_one` |
| §3 General Sarkhel topologies $\tau_n$ and $\tau_1'$ | `Papers/arxiv_2409_15726/SarkhelTopology.lean` | `IsDensePartition`, `SarkhelSpace`, `SarkhelPrimeOneSpace`, `isStarLindelof_one_sarkhelSpace`, `isStarLindelof_two_sarkhelSpace`, `not_isSelectivelyStarCCC_one_sarkhelPrimeOneSpace`, `not_isSelectivelyStarCCC_one_sarkhelSpace`, `not_isSelectivelyStarCCC_two_sarkhelSpace`, `not_isWeaklyStronglyStarLindelof_one_sarkhelSpace`, `not_hasDCCC_sarkhelSpace` |
| §3 Examples 3.3 & 3.4 witnesses and long-line / long-ray analysis | `Papers/arxiv_2409_15726/SarkhelExamples.lean` | `ratIrratPartition`, `isDensePartition_ratIrratPartition`, `exists_isDensePartition_real`, `exists_t2Space_firstCountable_isStarLindelof_one_not_isSelectivelyStarCCC_one`, `exists_t2Space_firstCountable_isStarLindelof_two_counterexample`, `ClosedLongLine`, `OpenLongRay`, `IsLongRaySarkhelPartition.isDensePartition`, `exists_isDensePartition_openLongRay`, `isSelectivelyStarCCC_one_of_ssl_closedLongLine_sarkhelPrimeOne`, `not_isStronglyStarLindelof_one_closedLongLine_sarkhelPrimeOne`, `not_isStarLindelof_one_openLongRay_sarkhelOne`, `not_isStarLindelof_two_openLongRay_sarkhelTwo`, `not_isSelectivelyStarCCC_one_openLongRay_sarkhelOne`, `not_starCCC_two_and_not_wssl_and_not_dccc_openLongRay_sarkhelTwo` |
| Top-level umbrella export | `Papers/arxiv_2409_15726.lean` | Re-exports all five modules above |

---

## Formalization Notes

Every top-level theorem, corollary, and existential example statement in `arXiv:2409.15726` (`v1`)
is mathematically valid under standard general-topology conventions:
- **Nonemptiness in selective-ccc implications (`main.tex:110`, `main.tex:152`, `main.tex:161`,
  `main.tex:176`)**: `IsSelectivelyCCC`, `IsSelectivelyStarCCC`, and `IsSelectivelyOmegaStarCCC`
  select one nonempty open set from each maximal pairwise disjoint nonempty open family
  $\mathcal{A}_n$. On an empty space, the unique pairwise disjoint nonempty open family is $\emptyset$,
  so `[Nonempty X]` is recorded explicitly where positive selective-ccc properties are concluded;
  sharpness on `Empty` is verified in
  `Papers.arxiv_2409_15726.not_isSelectivelyStarCCC_of_isEmpty` and
  `Papers.arxiv_2409_15726.hasCCC_and_isStarLindelof_and_not_isSelectivelyStarCCC_empty`.
- **Point-closure separation (`main.tex:96`, `main.tex:121`, `main.tex:191`)**: Following standard
  general-topology terminology (`[van, p. 73]`), normal spaces in Theorem 1.7(3) (`main.tex:96`) and
  Corollary 2.6(2) (`main.tex:191`) satisfy $T_1$ (`[NormalSpace X] [T1Space X]`, with the weaker
  `[NormalSpace X] [R0Space X]` versions also proved), and Theorem 1.10(2a, 2b) (`main.tex:121`)
  records `[R0Space X]` / `[T1Space X]`; sharpness of $R_0$ in Theorem 1.10(2a) (`main.tex:121`) is
  established by the $T_0$ non-$R_0$ counterexample
  `Papers.arxiv_2409_15726.exists_isSelectivelyStarCCC_one_not_hasDCCC`.

In Section 3, two Sarkhel-type spaces constructed inside the proofs of Examples 3.3 and 3.4 do not
enjoy the positive star-Lindelöf properties claimed for them. Both proof-level discrepancies are
verified below by public `0`-`sorry` counterexample theorems on the exact spaces described in
`main.tex` together with repaired witness constructions proving the stated existential claims under
standard Lean axioms.

---

### 1. Example 3.3 Proof Construction (`main.tex:246`–`main.tex:262`, )

#### Source Claim in Proof
To prove Example 3.3 (`main.tex:243`: *"There exists a Hausdorff space that is SSL but not
selectively star-ccc"*), `main.tex:246`–`main.tex:262` constructs the compact order space $(X, \tau)$
obtained from $[0, \omega_1]$ by inserting an open interval $(0, 1)$ between each $\alpha$ and
$\alpha + 1$, partitions $X$ into pairwise disjoint dense subsets placing $0$ and all limit ordinals
into the final piece (`main.tex:249`), invokes `[van, Theorem 2.1.5]` at $n = 1$ with
$X = A_1 \cup A_2$ (`main.tex:259`) to assert that the $2$-piece refinement $(X, \tau_1')$ is
$1$-SSL (`IsStronglyStarLindelof 1`), and uses the open cover (`main.tex:261`)
$$\mathcal{U} = \{E_2\} \cup \{(x_\alpha, y_\alpha) : \alpha < \omega_1\}$$
to show that $(X, \tau_1')$ is not selectively $1$-star-ccc.

#### Discrepancy
The two halves of the argument on $(X, \tau_1')$ require incompatible boundary placements of the
countable limit ordinals between $A_1$ (with envelope $E_1 = A_1 \cup A_2 = X$) and $A_2$ (with
envelope $E_2 = A_2$):
- In van Douwen et al. `[van, Theorem 2.1.5]`, $(X, \tau_1')$ is $1$-SSL because $0$ and the
  countable limit ordinals $< \omega_1$ are placed in $A_1$ while $\omega_1 \in A_2$; under that
  placement, $\mathcal{U}$ on `main.tex:261` fails to cover the countable limit ordinals and is not
  an open cover of $(X, \tau_1')$.
- Conversely, if $0$ and all limit ordinals $\le \omega_1$ are placed in $A_2$ (`main.tex:249`),
  then $\mathcal{U}$ is an open cover refuting selectively $1$-star-ccc, but the same cover
  $\mathcal{U}$ also refutes `IsStronglyStarLindelof 1`: any countable subset $C \subseteq X$ misses
  some $(x_\alpha, y_\alpha)$, leaving $a_\alpha \in A_1 \cap (x_\alpha, y_\alpha)$ outside
  $\mathrm{st}(C, \mathcal{U})$.
- More generally, for *every* $2$-piece dense partition $X = A_1 \cup A_2$ whatsoever, if
  $(X, \tau_1')$ is $1$-SSL then every open cover is refined outside a neighborhood of $\omega_1$ by
  stars of points below a single countable ordinal bound $\beta_1 < \omega_1$, where rational
  fractional intervals intersected with $A_2$ form a countable nonempty open family; consequently
  $(X, \tau_1')$ is necessarily selectively $1$-star-ccc whenever it is $1$-SSL.

#### Counterexamples and Repaired Witness in Lean
- **Verified counterexamples on $(X, \tau_1')$** (`Papers/arxiv_2409_15726/SarkhelExamples.lean`):
  `Papers.arxiv_2409_15726.ClosedLongLine` models the compact Hausdorff order space $(X, \tau)$
  (`Papers.arxiv_2409_15726.compactSpace_closedLongLine`,
  `Papers.arxiv_2409_15726.t2Space_closedLongLine`),
  `Papers.arxiv_2409_15726.exists_isLongLineSarkhelPartition` constructs admissible dense
  partitions placing $0$ and limit ordinals in $A_2$
  (`Papers.arxiv_2409_15726.IsLongLineSarkhelPartition`),
  `Papers.arxiv_2409_15726.not_isSelectivelyStarCCC_one_closedLongLine_sarkhelPrimeOne` and
  `Papers.arxiv_2409_15726.not_isStronglyStarLindelof_one_closedLongLine_sarkhelPrimeOne` prove
  that `Papers.arxiv_2409_15726.SarkhelPrimeOneSpace` over `ClosedLongLine` fails both selectively
  $1$-star-ccc and $1$-SSL under `IsLongLineSarkhelPartition`, and the partition-independent theorem
  `Papers.arxiv_2409_15726.isSelectivelyStarCCC_one_of_ssl_closedLongLine_sarkhelPrimeOne` (with
  corollary `Papers.arxiv_2409_15726.not_ssl_and_not_starCCC_one_closedLongLine_sarkhelPrimeOne`)
  proves that for *every* $2$-piece dense partition `Papers.arxiv_2409_15726.IsDensePartition`,
  `IsStronglyStarLindelof 1` implies `IsSelectivelyStarCCC 1` on
  `SarkhelPrimeOneSpace ClosedLongLine A`.
- **Unconditional proof of Example 3.3 (`main.tex:243`)**
  (`Papers/arxiv_2409_15726/OrdinalPsiExamples.lean`):
  The ordinal product $[0, \omega_1) \times [0, \omega_1]$
  (`Papers.arxiv_2409_15726.OrdinalCompactProduct`) is Tychonoff (hence Hausdorff) and countably
  compact (`Papers.arxiv_2409_15726.countablyCompactSpace_ordinalCompactProduct`, hence strongly
  $1$-star-Lindelöf in `Papers.arxiv_2409_15726.isStronglyStarLindelof_one_ordinalCompactProduct`)
  while failing selectively $1$-star-ccc
  (`Papers.arxiv_2409_15726.not_isSelectivelyStarCCC_one_ordinalCompactProduct`), establishing
  Example 3.3 in
  `Papers.arxiv_2409_15726.exists_t2Space_isStronglyStarLindelof_one_not_isSelectivelyStarCCC_one`
  (and
  `Papers.arxiv_2409_15726.exists_t35Space_isStronglyStarLindelof_one_not_isSelectivelyStarCCC_one`).

---

### 2. Example 3.4 Proof Construction (`main.tex:271`–`main.tex:288`, )

#### Source Claim in Proof
To prove Example 3.4 (`main.tex:267`: *"There exists a Hausdorff and first-countable space that has
the SL property but is not selectively star-ccc. Moreover, there exists a Hausdorff and
first-countable space that is $2$-SL but not selectively $2$-star-ccc and does not have the DCCC"*),
`main.tex:271`–`main.tex:288` replaces $[0, \omega_1]$ by the first-countable open long ray $Y$
built on $[0, \omega_1)$ with its order topology $\tau$ and Sarkhel refinements $\tau_1$ ($3$ pieces)
and $\tau_2$ ($5$ pieces). Claim 2 (`main.tex:277`) selects a countable subfamily
$\{I_{x_i} : i \in \omega\}$ with $\mathrm{st}(\bigcup_{i \in \omega} I_{x_i}, \mathcal{I}) = Y$ and
asserts that *"for any $x \in Y$, since $\mathrm{st}(\bigcup_{i \in \omega} I_{x_i}, \mathcal{I}) = Y$,
there exists some integer $i$ such that $I_x \cap I_{x_i} \neq \emptyset$."* Claim 3
(`main.tex:282`) repeats the same step to assert that $(Y, \tau_2)$ is $2$-SL.

#### Discrepancy
The deduction $x \in \mathrm{st}(\bigcup_{i \in \omega} I_{x_i}, \mathcal{I}) \implies \exists i,\,
I_x \cap I_{x_i} \neq \emptyset$ requires $\bigcup_{i \in \omega} I_{x_i} = Y$ (Lindelöfness of
$(Y, \tau)$), whereas $x \in \mathrm{st}(\bigcup_{i \in \omega} I_{x_i}, \mathcal{I})$ only yields
some $z \in Y$ with $x \in I_z$ and $I_z \cap I_{x_i} \neq \emptyset$, adding one star iteration.
Because $[0, \omega_1)$ has uncountable cofinality $\omega_1$, $(Y, \tau)$ is not Lindelöf, and this
extra star iteration cannot be eliminated:
- On $(Y, \tau_1)$, covering each $\omega$-block by $\mathrm{openLongRayBlock}(\xi) \cap E_1$
  ($\xi < \omega_1$) and limit endpoints by $[0, \beta) \cap E_3$ ($\beta < \omega_1$) bounds every
  countable subfamily strictly below some limit ordinal $\omega \cdot \xi_0 < \omega_1$, leaving
  $A_1 \cap \mathrm{openLongRayBlock}(\xi_0)$ outside $\mathrm{st}(\bigcup \mathcal{U}', \mathcal{U})$.
  Hence $(Y, \tau_1)$ is not $1$-SL.
- Analogously, on $(Y, \tau_2)$, covering by $\mathrm{openLongRayBlock}(\xi) \cap E_k$ ($1 \le k \le 4$,
  $\xi < \omega_1$) and $[0, \beta) \cap E_5$ ($\beta < \omega_1$) keeps
  $\mathrm{st}^1(\bigcup \mathcal{U}', \mathcal{U})$ disjoint from
  $\mathrm{openLongRayBlock}(\xi_0) \cap E_1$, leaving $A_1 \cap \mathrm{openLongRayBlock}(\xi_0)$
  outside $\mathrm{st}^2(\bigcup \mathcal{U}', \mathcal{U})$. Hence $(Y, \tau_2)$ is not $2$-SL.

#### Counterexamples and Repaired Witnesses in Lean
- **Verified counterexamples on $(Y, \tau_1)$ and $(Y, \tau_2)$**
  (`Papers/arxiv_2409_15726/SarkhelExamples.lean`):
  `Papers.arxiv_2409_15726.OpenLongRay` models $(Y, \tau)$,
  `Papers.arxiv_2409_15726.exists_isLongRaySarkhelPartition` constructs admissible dense
  partitions (`Papers.arxiv_2409_15726.IsLongRaySarkhelPartition`),
  `Papers.arxiv_2409_15726.t2Space_and_firstCountable_openLongRay_sarkhel` verifies Claim 1
  (`main.tex:274`), `Papers.arxiv_2409_15726.not_isStarLindelof_one_openLongRay_sarkhelOne`
  refutes the positive half of Claim 2 (`main.tex:277`) for *every* admissible $3$-piece partition
  (while `Papers.arxiv_2409_15726.not_isSelectivelyStarCCC_one_openLongRay_sarkhelOne` verifies
  the negative half on `main.tex:279`), and
  `Papers.arxiv_2409_15726.not_isStarLindelof_two_openLongRay_sarkhelTwo` refutes the positive
  half of Claim 3 (`main.tex:282`) for *every* admissible $5$-piece partition (while
  `Papers.arxiv_2409_15726.not_starCCC_two_and_not_wssl_and_not_dccc_openLongRay_sarkhelTwo`
  verifies the negative properties on `main.tex:284`–`main.tex:287`).
- **Unconditional proofs of Example 3.4 (`main.tex:267`)**
  (`Papers/arxiv_2409_15726/SarkhelTopology.lean` and
  `Papers/arxiv_2409_15726/SarkhelExamples.lean`):
  Proving the Sarkhel $1$-SL and $2$-SL covering theorems over any Lindelöf (in particular compact)
  base space (`Papers.arxiv_2409_15726.isStarLindelof_one_sarkhelSpace`,
  `Papers.arxiv_2409_15726.isStarLindelof_two_sarkhelSpace`) and instantiating them on the compact
  Hausdorff first-countable lexicographic unit square `TopologicalSpace.LexUnitSquare`
  ($[0, 1] \times_{\mathrm{lex}} [0, 1]$) makes the covering argument of Claims 2 and 3 hold
  verbatim and establishes both parts of Example 3.4 (as well as `main.tex:132` and `main.tex:136`)
  in
  `Papers.arxiv_2409_15726.exists_t2Space_firstCountable_isStarLindelof_one_not_isSelectivelyStarCCC_one`
  and `Papers.arxiv_2409_15726.exists_t2Space_firstCountable_isStarLindelof_two_counterexample`.
