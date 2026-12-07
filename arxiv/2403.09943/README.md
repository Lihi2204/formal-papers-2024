# The Width of a Ball in a Hypercube (`arXiv:2403.09943v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *The Width of a Ball in a Hypercube* by Kada K. Williams
(`arXiv:2403.09943v1`, `math.CO`, 2024). All definitions, lemmas, propositions, corollaries, and
theorems in this formalization are proved **under standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`) with zero custom or external axioms.

## Formalization Notes

Source: Kada K. Williams, *"The Width of a Ball in a Hypercube"*, `arXiv:2403.09943v1`
(`math.CO`, submitted March 14, 2024; dated March 15, 2024 in `main.tex`).

All statement discrepancies below refer to the compiled text of `main.tex`
and are accompanied by machine-checked counterexamples in `namespace Papers.arxiv_2403_09943`
(`Papers/arxiv_2403_09943/LayerCriterion.lean` and `Papers/arxiv_2403_09943/MainTheorem.lean`)
defined on the canonical hypercube subposet carriers `↥(ball p q r)` and `↥(sphere p q r)`.

---

### 1. Parity Tie Obstruction in Conjecture 2 and the Cubic Regime (`main.tex:90-92`, `179-183`)

- **Source text (`arXiv:2403.09943v1`, `main.tex:90-92` and `main.tex:179-183`)**:
  - Conjecture 2 (`main.tex:90-92`) proposes without restriction on $(p, q, r)$ that *"the largest
    layer of $B_r[p,q]$ is its unique largest antichain"*.
  - The second assertion of the main theorem (`main.tex:180-183`) states under $r \le \frac{1}{2}(p+q)$
    that *"if $\max(p,q) = \Omega(r^3)$, then Conjecture 2 holds"*.
- **Note**:
  1. **Diagonal balls $p = q$ with odd radius $r$**: Under the complement-and-swap involution
     (`swapDual`), $B_r[p,p]$ is self-dual, mapping height layer $h$ bijectively to height layer
     $2r - h$ whenever $r \le p$ (`card_heightLayer_ball_swap`). When $r = 2k + 1$ is odd and
     $r \le p$, the middle height layer $h = r$ ($j = i$, $2i \le 2k + 1$) misses the outer sphere
     $S_r[p,p]$ completely and satisfies $|L_r| \le |L_{r+1}| = |L_{r-1}|$. Consequently, the
     maximum layer cardinality of $B_r[p,p]$ is attained simultaneously at two distinct heights
     $h \ne 2r - h$, so $B_r[p,p]$ never has a unique largest antichain—even for arbitrarily large
     $p = q \gg r^3$.
  2. **Large radii $2r > p + q$**: When $r \ge p + q$ and $p + q$ is odd (for instance
     $B_3[0,3] = \mathcal{P}([3])$), $B_r[p,q]$ coincides with the full Boolean lattice on an
     odd-cardinality ground set and has two middle layers of equal maximum cardinality.
- **Formalization repair & counterexamples**:
  - `BallUniqueLargestAntichain` (`Defs.lean`) formalizes Conjecture 2 verbatim as a `Prop`
    predicate so both positive regimes and counterexamples are stated directly on it.
  - `ballUniqueLargestAntichain_of_cubic_bound`, `ballUniqueLargestAntichain_of_cube_le`, and
    `exists_const_ballUniqueLargestAntichain` (`CubicRegime.lean`, `MainTheorem.lean`) include the
    necessary and natural non-tie parity condition `p ≠ q ∨ Even r` alongside `2 * r ≤ p + q`.
  - `not_ballUniqueLargestAntichain_diag_odd` (`MainTheorem.lean`) proves `¬ BallUniqueLargestAntichain p p r`
    for **every** `p, r : ℕ` with `Odd r` and `r ≤ p` (with concrete cubic-regime specialization
    e.g. `p = q = 100, r = 3`, where `max p q = 100 > 27 = r ^ 3`).
  - `not_ballUniqueLargestAntichain_large_radius` (`MainTheorem.lean`) proves
    `¬ BallUniqueLargestAntichain 0 3 3`.

---

### 2. Reversed Inequality Direction in the Sublayer-Proportion Lemma (`main.tex:96-98`)

- **Source text (`arXiv:2403.09943v1`, `main.tex:96-98`)**:
  *"In view of the proportions $\frac{|\mathcal{C}_{i,j}|}{|X_{i,j}|}$, if there is a layer such
  that these proportions are no larger outside than within, that layer is a maximal antichain."*
- **Note**:
  The prose statement reverses `"no larger"` and `"no smaller"`. As the paper's own proof
  immediately explains (`main.tex:105-108`), bounding $\sum_{x \in A} |\mathcal{C}(x)| \le |\mathcal{C}|$
  from below by $|A|$ times the minimum point weight requires weights **outside** $L$ to be **at
  least as large** as weights **within** $L$ (`main.tex:105`: *"values outside $L$ are strictly
  larger than values within"*; `main.tex:108`: *"passes through every point of this layer once, but
  includes a point in $X_{i,j}$ no less than $|X_{i,j}|$ times"*). Under the literal reversed
  hypothesis (`outside ≤ within`), on $B_1[0,2]$ ($2r = 2 \le p + q$) the single chain
  $C = \{\emptyset, \{2\}\}$ of weight $1$ visits both height layers $L_0 = X_{0,0}$ (size $1$,
  proportion $1$) and $L_1 = X_{0,1}$ (size $2$, proportion $1/2 \le 1$), yet $|L_0| = 1 < 2 = w(B_1[0,2])$.
- **Formalization repair & counterexample**:
  - `heightLayer_maxAntichain_of_sublayerProportions` and
    `ballUniqueLargestAntichain_of_sublayerProportions` (`LayerCriterion.lean`) formalize the
    intended `within ≤ κ ≤ outside` (and strict `within ≤ κ < outside`) criteria proved in
    `main.tex:100-106`.
  - `literal_reversed_layerCriterion_false` (`LayerCriterion.lean`) verifies the counterexample on
    `ball 0 2 1` (`2 * 1 ≤ 0 + 2`).

---

### 3. AM–GM Constant Factor and Exact Sphere-Peak Tie Shift in the Cubic Proof (`main.tex:190-195`)

- **Source text (`arXiv:2403.09943v1`, `main.tex:190-193`)**:
  In proving $|X_{i,j}| - |X_{i+1,j-1}| \ge |X_{i,j-2}|$ at the largest sphere sublayer
  $X_{i,j} \subset S_r[p,q]$ (with $p \le q$), the proof bounds $j(j-1)(i+1)$ via
  $q \ge \left(\frac{r + 1/2}{3}\right)^3 + r - 3$, assuming $\frac{q - j + 1}{j} - \frac{p - i}{i + 1} \ge \frac{1}{j(i+1)}$.
- **Note**:
  1. **Missing factor of $4$ in the AM–GM sum**: Since $(i + 1) + j = r + 1$, the three factors
     $i + 1$, $j$, and $j - 1$ have sum $(i + 1) + 2j - 1 \le 2r$, not $r + \frac{1}{2}$; balancing
     $2(i + 1) + j + (j - 1) \le 2r + 1$ by AM–GM yields
     $54\,(i + 1)j(j - 1) \le (2r + 1)^3$ (equivalently $\frac{(2r + 1)^3}{54}$, four times larger
     than $\left(\frac{r + 1/2}{3}\right)^3 = \frac{(2r + 1)^3}{216}$). At $(p, q, r) = (3, 6, 4)$,
     $q = 6 \ge \left(\frac{4.5}{3}\right)^3 + 4 - 3 = 4.375$, yet at the unique sphere peak
     $(i_0, j_0) = (1, 3)$, $|X_{1,3}| - |X_{2,2}| = 60 - 45 = 15 < 18 = |X_{1,1}|$.
  2. **Exact sphere-peak tie $(q + 1)(i_0 + 1) = (p + 1)j_0$**: When $(p + q + 2) \mid (q + 1)(r + 1)$
     with $p < q$, rounding $j_0 = \lfloor \frac{(q+1)(r+1)}{p+q+2} \rfloor$ gives an exact tie
     $|X_{i_0, j_0}| = |X_{i_0 + 1, j_0 - 1}|$, so the left-hand difference vanishes at $(i_0, j_0)$
     rather than being $\ge \frac{1}{j_0(i_0 + 1)}$: for $(p, q, r) = (100, 201, 5)$,
     $(i_0, j_0) = (1, 4)$ gives $|X_{1,4}| - |X_{2,3}| = 0 < |X_{1,2}|$. Selecting the tied
     partner $(i_*, j_*) = (i_0 + 1, j_0 - 1)$ (here $(2, 3)$, which remains at $j_* \ge i_*$ since
     $p < q$) restores strict positivity $(q + 1)(i_* + 1) > (p + 1)j_*$.
- **Formalization repair & counterexamples**:
  - `CubicRegime.lean` uses the tie-shifted peak `(shiftedPeakI, shiftedPeakJ)` and the exact bound
    `54 * (max p q - r + 2) ≥ (2 * r + 1) ^ 3 + 54` (which holds whenever `r ^ 3 ≤ max p q`,
    preserving the $\Omega(r^3)$ order of growth in `main.tex:182`).
  - `unrepaired_cubic_formula_counterexample` and `unshifted_spherePeak_tie_counterexample`
    (`MainTheorem.lean`) verify both $(3, 6, 4)$ and $(100, 201, 5)$ in Lean.

## Source & Attribution

- **Title**: *The Width of a Ball in a Hypercube*
- **Author(s)**: Kada Williams (`Kada K Williams` in `main.tex`)
- **Copyright**: Copyright © 2024 Kada Williams (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.09943 (`arXiv:2403.09943v1`; submitted 2024-03-14, dated March 15, 2024 in `main.tex`); arXiv `math.CO` (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Carrier Overview

For natural numbers $p, q, r \in \mathbb{N}$, the ambient power set $\mathcal{P}([p+q])$ is modeled
on `Finset (Fin p ⊕ Fin q)` (equipped with the canonical order isomorphism `hypercubeOrderIso` to
`Finset (Fin (p + q))`), with poset width `Order.antichainWidth`, strict point height
`Order.strictPointHeight`, height layers `Order.heightLayer`, maximum height-layer cardinality
`Order.maxHeightLayerCard`, and the `Order.IsSpernerPoset` / `Order.IsKlymPoset` classes from
`PaperLib.Order.UpperLower.CompactPoset` and `PaperLib.Order.UpperLower.KlymPoset`.

Every formalizable definition, observation, lemma, corollary, figure computation, conjecture
statement, and theorem of `main.tex` is formalized inside
`namespace Papers.arxiv_2403_09943`:

1. **Sublayers, balls, spheres, symmetries, and Conjecture 2 (`Defs.lean`)**:
   - Sublayers `sublayer p q i j` ($X_{i,j}$, with `card_sublayer : (sublayer p q i j).card = p.choose i * q.choose j`),
     balls `ball p q r` ($B_r[p,q]$), and spheres `sphere p q r` ($S_r[p,q]$).
   - Product-symmetric-group action `permAct` (`Equiv.Perm (Fin p) × Equiv.Perm (Fin q)`) acting
     transitively on each sublayer (`exists_permAct_eq`), and complement-swap duality `swapDual`
     giving `(↥(ball p q r))ᵒᵈ ≃o ↥(ball q p r)` (`ballDualOrderIso`, `antichainWidth_ball_comm`,
     `maxHeightLayerCard_ball_comm`, `ballUniqueLargestAntichain_comm`).
   - Exact strict point height `strictPointHeight_ball_eq`
     ($h(x) = \min(r,p) - i + j$) and height-layer decomposition `card_heightLayer_ball_eq_sum`.
   - Conjecture 2 (`BallUniqueLargestAntichain p q r`) and its equivalence with `IsSpernerPoset`
     plus uniqueness of the maximum-size antichain (`ballUniqueLargestAntichain_iff_unique`).

2. **Weighted-chain layer criteria, sublayer ratios, and KLYM spheres (`LayerCriterion.lean`)**:
   - General weighted-chain maximality and uniqueness criteria on finite posets
     (`maxAntichain_of_weightedChains`, `uniqueMaxAntichain_of_weightedChains`) and their
     `Perm (Fin p) × Perm (Fin q)`-symmetrized specializations to sublayer proportions on
     `↥(ball p q r)` (`heightLayer_maxAntichain_of_sublayerProportions`,
     `ballUniqueLargestAntichain_of_sublayerProportions`), alongside
     `literal_reversed_layerCriterion_false` (see `## Formalization Notes` §2).
   - Exact adjacent sublayer ratio identity and strict decrease (`card_sublayer_adj_mul_eq`,
     `sublayer_adj_ratio_eq`, `sublayer_adj_ratio_strictAnti`, `card_sublayer_le_adj_iff`).
   - `instIsKlymPosetSphere : IsKlymPoset ↥(sphere p q r)` and closed-form sphere width
     `antichainWidth_sphere_eq_choose` at `spherePeakJ p q r = ((q + 1) * (r + 1)) / (p + q + 2)`.

3. **Consecutive-sphere unions and width upper bounds (`ConsecutiveSpheres.lean`)**:
   - Exact height layers and `instIsKlymPosetTwoSpheres : IsKlymPoset ↥(twoSpheres p q r)` on
     $S_r[p,q] \cup S_{r-1}[p,q]$, sphere width monotonicity `antichainWidth_sphere_mono` for
     $2r \le p + q$, and both the step-2 consecutive-sphere bound `antichainWidth_ball_le_sum_step2`
     ($w(B_r) \le \sum_{t=0}^{\lfloor r/2 \rfloor} w(S_{r-2t})$) and the literal even-sphere bound
     `antichainWidth_ball_le_sum_evenSpheres` ($w(B_r) \le \sum_{m=0}^r w(S_{2m})$).

4. **Cubic regime for `BallUniqueLargestAntichain` and Figures 1–2 (`CubicRegime.lean`)**:
   - Tie-aware sphere-peak selection, binomial cubic surplus bounds, and explicit weighted chain
     covers establishing `BallUniqueLargestAntichain p q r` whenever $2r \le p + q$,
     $p \ne q \lor 2 \mid r$, and $54(\max(p,q) - r + 2) \ge (2r + 1)^3 + 54$ for $r \ge 2$
     (hence whenever $r^3 \le \max(p,q)$, `ballUniqueLargestAntichain_of_cube_le`, and
     asymptotically with $C = 1$, `exists_const_ballUniqueLargestAntichain`).
   - Exact layer evaluations for Figure 1 ($B_4[5,8]$, maximum layer cardinality $321$) and
     Figure 2 ($B_{10}[9,17]$, maximum ball layer $2{,}171{,}104$ at $j - i = 2$ vs. maximum sphere
     sublayer $1{,}633{,}632$ at $j - i = 4$).

5. **Headline exports and formalization notes counterexamples (`MainTheorem.lean`, `## Formalization Notes`)**:
   - Combined headline theorem `width_ball_and_unique_largest_antichain`, intended-domain
     non-vacuity witnesses, and machine-checked counterexamples for odd-radius diagonal balls
     (`not_ballUniqueLargestAntichain_diag_odd`), large radii (`not_ballUniqueLargestAntichain_large_radius`),
     and the constant/tie-shift refinements (`unrepaired_cubic_formula_counterexample`,
     `unshifted_spherePeak_tie_counterexample`).

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2403_09943'
lake exe axioms --module 'Papers.arxiv_2403_09943'
```
