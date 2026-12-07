# Virtual Braids and Cluster Algebras (`arXiv:2408.12684v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Andrey Egorov, *"Virtual braids and cluster algebras"*
(`arXiv:2408.12684v1`), covering Sections 1–6 (cluster mutations, Hikami–Inoue $R$-operators,
birational representations of the virtual braid group $VB_n$, flat braid group $FB_n$, and flat
virtual braid group $FVB_n$, and failure of the forbidden relations in $VB_n$). All definitions,
theorems, and examples are proved under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`) with zero additional axioms or conjectural hypotheses.

## Formalization Notes

The notes below record three statement-level discrepancies identified in the compiled LaTeX source
`cluster_algebras_and_virtual_braids.tex` (`arXiv:2408.12684v1`)
together with compiling counterexamples on canonical carriers and the corresponding repaired
formalizations.

1. **Line 306 — Fifth coordinate $\Phi_5(\mathbf{x})$ (Section 2, display for $\Phi(\mathbf{x})$)**
   - **Printed statement**: The 5th coordinate of the $n = 2$ $x$-variable R-operator
     $\Phi(\mathbf{x})$ is printed as
     $$\Phi_5(\mathbf{x}) = \frac{x_1 x_3 x_5 + x_3 x_4 x_5 + x_1 x_2 x_6}{x_4 x_6},$$
     repeating the numerator of $\Phi_3(\mathbf{x})$ (line 304) rather than the cluster-mutation
     expression $\frac{x_3 x_4 x_5 + x_3 x_5 x_7 + x_2 x_6 x_7}{x_4 x_6}$.
   - **Counterexample**: In `Papers/arxiv_2408_12684/ClusterMutations.lean`, theorem
     `Papers.arxiv_2408_12684.erratum1_psiXOp_phiXRawTuple` evaluates the printed tuple formula
     `phiXRawTuple` at `erratum1Point = ![1, 1, 1, 1, 1, 1, 2]` over `ℚ`, obtaining
     `![1, 1, 3, 8, 3, 1, 2]`, and applies $\Psi = \Phi^{-1}$ (`psiXOp ℚ`) to obtain
     `![1, 3/4, 1, 3/2, 1, 7/6, 2]`, whose sixth coordinate (`7/6`) differs from `1`.
   - **Amended formalization**: `phiXNum` and `phiXOp` use the cluster-mutation numerator
     $x_3 x_4 x_5 + x_3 x_5 x_7 + x_2 x_6 x_7$, proved directly from the Hikami–Inoue mutation
     sequence `[3, 1, 5, 3]` and index permutation `(1 ↦ 2 ↦ 5 ↦ 4 ↦ 1)` in
     `mutateWord_hikamiInoue_two`, with `phiXOp * psiXOp = 1`.

2. **Line 351 — Third coordinate $\varphi_3(\mathbf{y})$ (Section 2, Eq. (16))**
   - **Printed statement**: The 3rd coordinate of the $n = 2$ $y$-variable R-operator
     $\varphi(\mathbf{y})$ is printed as
     $$\varphi_3(\mathbf{y}) = \frac{1 + y_2 + y_4 + y_2 y_6 + y_2 y_4 y_6}{y_2 y_4},$$
     substituting $y_4$ for $y_6$ in the linear term (cf. the shared polynomial
     $C' = 1 + y_2 + y_6 + y_2 y_6 + y_2 y_4 y_6$ appearing in $\varphi_2, \varphi_5, \varphi_6$ on
     lines 350, 353, 354).
   - **Counterexample**: In `Papers/arxiv_2408_12684/ClusterMutations.lean`, theorem
     `Papers.arxiv_2408_12684.erratum2_psiYOp_phiYRawTuple` evaluates the printed tuple formula
     `phiYRawTuple` at `erratum2Point = ![1, 1, 1, 2, 1, 1, 1]` over `ℚ`, obtaining
     `![4, 1/3, 7/2, 1/8, 3, 1/3, 4]`, and applies $\psi = \varphi^{-1}$ (`psiYOp ℚ`) to obtain
     `![28/25, 12/13, 13/12, 25/14, 13/12, 14/13, 1]`, whose first coordinate (`28/25`) differs
     from `1`.
   - **Amended formalization**: `phiYNum` and `phiYOp` use
     $\varphi_3(\mathbf{y}) = (1 + y_2 + y_6 + y_2 y_6 + y_2 y_4 y_6)/(y_2 y_4)$, derived from
     $\Phi$ via `phiXOp_intertwines_seedYVar` and verified inverse to `psiYOp`.

3. **Lines 550 & 660 — Right-hand side of Lemma 4.1(b) and Theorem 4.1(b) (Section 4, Eq. (22))**
   - **Printed statement**: Lemma 4.1(b) (Section 4, line 550) prints
     $$T_{i+1} S_i S_{i+1}(\mathbf{z}) = S_i S_{i+1} T_{i+1}(\mathbf{z}),$$
     asserting equivalence to at least one of $z_{2i-1}, z_{2i+1}, z_{2i+4}$ equalling $-1$, and
     Theorem 4.1(b) (line 660) writes $T_{i+1} S_i S_{i+1} \neq S_i S_{i+1} T_{i+1}$. The intended
     second forbidden relation (Section 1, Eq. (10), line 115, and the proof computation on
     lines 620–651) is $T_{i+1} S_i S_{i+1} = S_i S_{i+1} T_i$, with $T_i$ rather than $T_{i+1}$ on
     the right.
   - **Counterexample**: In `Papers/arxiv_2408_12684/ForbiddenRelationsB.lean`, theorem
     `Papers.arxiv_2408_12684.erratum3_counterexample` evaluates $n = 3$, $i = 0$, $j = 1$ at
     `erratum3Point = ![-1, 1, -1, 2, 3, -1]` over `ℚ`, where all three boundary conditions
     $z_1 = z_3 = z_6 = -1$ hold simultaneously and both maps are regular. The operator
     `opT ℚ 3 1 * opS ℚ 3 0 * opS ℚ 3 1` maps `erratum3Point` to `![3, -1, -1, 2, -1, 1]`,
     whereas the printed RHS `opS ℚ 3 0 * opS ℚ 3 1 * opT ℚ 3 1` maps it to
     `![1, -2, -1, 1, -3, 1]` (`3 ≠ 1` at coordinate `0`), while the repaired RHS
     `opS ℚ 3 0 * opS ℚ 3 1 * opT ℚ 3 0` agrees with `![3, -1, -1, 2, -1, 1]`.
   - **Amended formalization**: Lemma 4.1(b) (`lemma_four_one_b_iff`, `lemma_four_one_b_cases`)
     and Theorem 4.1(b) (`opT_opS_opS_ne_b`, `vb_forbidden_rel9_ne`) are proved for the intended
     relation $T_{i+1} S_i S_{i+1} \neq S_i S_{i+1} T_i$; the operator inequality of printed line
     660 is also proved as `opT_opS_opS_ne_b_printed`.

## Source & Attribution

- **Title**: *Virtual Braids and Cluster Algebras*
- **Author(s)**: Andrey Egorov
- **Copyright**: Copyright © 2024 Andrey Egorov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.12684 (`arXiv:2408.12684v1`); arXiv math.GT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Base field generality**: All rational-function constructions and algebraic theorems—including
  the cluster-mutation identities, Theorem 3.1, Theorem 4.1, Theorem 5.1, Theorem 6.1, and the
  $(-1, \dots, -1)$ regularity theorems—hold over an arbitrary ground field `K` (including finite
  characteristic). Only the rational-coordinate examples $w_1, \dots, w_5$ and the Formalization Notes 1–3
  numerical counterexamples are instantiated over `ℚ` (or `[CharZero K]`).
- **Cluster seed predicate**: `IsRationalClusterSeed` matches the paper's literal definition
  (`AlgebraicIndependent K s.x` and antisymmetric `s.B`); `initialClusterSeed` generates
  `RatFun K N` and all constructed operators are `BirationalOp` automorphisms of `RatFun K N`.
- **Discrepancies handled**: Three statement discrepancies in `arXiv:2408.12684v1` are documented
  with compiling counterexamples and repaired proofs in `## Formalization Notes`.

## Module Map

### Supporting `PaperLib` Modules

- `PaperLib/GroupTheory/Braid/VirtualBraid/Basic.lean`: presentation of `Braid.VirtualBraidGroup n`
  ($VB_n$), universal property, canonical maps to/from `TauCeti.BraidGroup n`,
  `WeldedBraidGroup n`, `Equiv.Perm (Fin n)`, and `Multiplicative ℤ`, and non-degeneracy of
  generators.
- `PaperLib/GroupTheory/Braid/FlatBraid.lean`: presentation of `Braid.FlatBraidGroup n` ($FB_n$),
  canonical Coxeter isomorphism `Braid.FlatBraidGroup n ≃* Equiv.Perm (Fin n)`, and generator
  properties.
- `PaperLib/GroupTheory/Braid/FlatVirtualBraid.lean`: presentation of
  `Braid.FlatVirtualBraidGroup n` ($FVB_n$), flattening maps `ofVirtualBraid` and `ofFlatBraid`,
  virtual projection `virtPermHom`, injectivity of `ofFlatBraid`, and non-degeneracy.

### Paper Modules (`Papers/arxiv_2408_12684/`)

- `Papers/arxiv_2408_12684/RatFunBirational.lean`: rational function fields `RatFun K n`,
  generators `rfX`, birational automorphism group `BirationalOp K n`, constructors
  `BirationalOp.ofAlgIndepPair` / `ofInverseFractions`, and single-valued specialization engine
  `EvalAt` / `MapsPoint`.
- `Papers/arxiv_2408_12684/ClusterMutations.lean`: Section 2 — `IsROperator` and Yang–Baxter
  identities, `IsRationalClusterSeed`, matrix and $y$-variable mutation formulas, Hikami–Inoue
  quiver $\Gamma$ and exchange matrix $\mathbf{B}$, cluster-mutation derivation of $\Phi$ and
  $\Psi$, $x$-to-$y$ intertwining $\varphi$ and $\psi$, Lemma 2.1, and Formalization Notes 1–2 counterexamples.
- `Papers/arxiv_2408_12684/VirtualBraidRep.lean`: Section 3 — $S, S^{-1}, T, S_i, T_i$, subgroup
  $\Theta_n$, surjective homomorphism $F : VB_n \to \Theta_n$ (`vbThetaHom`), regularity at
  $(-1, \dots, -1)$ (Lemma 3.1, Theorem 3.1), and nontrivial witnesses $w_1, w_2, w_3$.
- `Papers/arxiv_2408_12684/FlatBraidRep.lean`: Sections 5 & 6 — operators $R_i$ and $V_i$,
  subgroups $\Omega_n$ and $\Delta_n$, surjective representations $F_{FB} : FB_n \to \Omega_n$ and
  $F_{FVB} : FVB_n \to \Delta_n$, regularity at $(-1, \dots, -1)$ (Lemmas 5.1, 6.1; Theorems 5.1,
  6.1), and witnesses $w_4 \in FB_3$, $w_5 \in FVB_3$.
- `Papers/arxiv_2408_12684/CrossSectionBridges.lean`: specialization bridges linking Sections 2, 3,
  and 5–6, plus shared block-embedding and linear-polynomial non-vanishing lemmas for Section 4.
- `Papers/arxiv_2408_12684/ForbiddenRelationsA.lean`: Section 4(a) & Section 1 — Lemma 4.1(a),
  Theorem 4.1(a) over arbitrary fields, and failure of the first forbidden relation (Eq. (9))
  in $VB_n$.
- `Papers/arxiv_2408_12684/ForbiddenRelationsB.lean`: Section 4(b) & Section 1 — Note 3
  counterexample, amended Lemma 4.1(b) and Theorem 4.1(b) over arbitrary fields, and failure of
  the second forbidden relation (Eq. (10)) in $VB_n$.

## Verification

```bash
lake build Papers_arxiv_2408_12684
lake exe runLinter --no-build \
  Papers.arxiv_2408_12684.RatFunBirational \
  Papers.arxiv_2408_12684.ClusterMutations \
  Papers.arxiv_2408_12684.VirtualBraidRep \
  Papers.arxiv_2408_12684.FlatBraidRep \
  Papers.arxiv_2408_12684.CrossSectionBridges \
  Papers.arxiv_2408_12684.ForbiddenRelationsA \
  Papers.arxiv_2408_12684.ForbiddenRelationsB
lake exe axioms \
  --module Papers.arxiv_2408_12684.ClusterMutations \
  --module Papers.arxiv_2408_12684.VirtualBraidRep \
  --module Papers.arxiv_2408_12684.FlatBraidRep \
  --module Papers.arxiv_2408_12684.ForbiddenRelationsA \
  --module Papers.arxiv_2408_12684.ForbiddenRelationsB
```
