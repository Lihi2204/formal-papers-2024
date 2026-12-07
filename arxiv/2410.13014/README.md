# A note on rational surgeries on a Hopf link (`arXiv:2410.13014v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *A note on rational surgeries on a Hopf link* by Velibor Bojković,
Jovana Nikolić, and Mladen Zekić (`arXiv:2410.13014v1`,
DOI `10.21136/CMJ.2023.0144-22`, *Czechoslovak Mathematical Journal* 73.2 (2023): 603–611).

## Formalization Notes

All statements below concern the compiled LaTeX source `main.tex`
of Velibor Bojković, Jovana Nikolić, and Mladen Zekić, *A note on rational surgeries on a Hopf
link* (`arXiv:2410.13014v1`).

1. **Section 3, Proposition 3.1 (line 346) — omitted `+ 1` on $b_m$ in $e/f$ (and $l \ge 1$)**

   - **Compiled statement**: Given $\frac{p}{q} = [a_0; a_1, \dots, a_n]$,
     $\frac{r}{s} = [b_0; b_1, \dots, b_m + 1]$, and $k_1, \dots, k_l \in \mathbb{Z}$, Part 1
     writes $\frac{c}{d} = [k_l; \dots, k_1, a_0, \dots, a_n]^{(-1)^l}$ and
     $\frac{e}{f} = [k_l; \dots, k_1 + b_0, \dots, b_m]^{(-1)^{l+1}}$.
   - **Note**: The entry $k_1 + b_0$ requires $l \ge 1$, and the final entry of $e/f$ must
     retain $+ 1$ as $b_m + 1$, matching Corollary 2.3 applied to $[b_0; b_1, \dots, b_m + 1]$.
   - **Counterexample (`Papers.arxiv_2410_13014.erratum_prop3_1_unedited_counterexample`)**:
     Taking $\frac{p}{q} = 2 = [2]$, $\frac{r}{s} = \frac{3}{2} = [1; 1 + 1]$, and $k = [0]$
     ($l = 1$), the true surgery manifold is $L(4, 3)$ (`hopfSurgerySpace 2 (3/2)`), whereas the
     printed unedited formula (`prop3_1_unedited_c`, `prop3_1_unedited_e`) evaluates to
     $(\frac{c}{d}, \frac{e}{f}) = (2, 2)$, whose Hopf surgery manifold is $L(3, 2)$. By
     `TauCeti.LensSpace.eq_of_homeomorph`, $L(4, 3) \not\cong L(3, 2)$ because their fundamental
     groups have distinct orders $4 \ne 3$.
   - **Amended formalization**: `hopfSurgerySpace_homeomorph_prop3_1` and
     `hopfSurgerySpace_homeomorph_prop3_1_tail_add_one` in
     `Papers/arxiv_2410_13014/SurgeryCalculus.lean` formulate Part 1 for nonempty twist lists
     $k_1 :: ks$ with $b_m + 1$ preserved via `snocAddOne`.

2. **Section 3, Lemma 3.3 (line 386) — inductive rational-function clause**

   - **Compiled statement**: For a standard continued fraction $[a_0; a_1, \dots, a_n]$ and variable
     $x$, Equation (3.1) states $[a_0; a_1, \dots, a_n, x] = \frac{p_n x + p_{n-1}}{q_n x + q_{n-1}}$,
     while line 386 writes the $n \ge 1$ inductive clause as
     $[a_0; a_1, \dots, a_{n-1}, \frac{a_n + 1}{x}]$.
   - **Note**: By the standard continued-fraction recurrence (Khinchin, Theorem 1), appending
     $x$ replaces the final entry $a_n$ by $a_n + \frac{1}{x}$, not $\frac{a_n + 1}{x}$.
   - **Counterexample (`Papers.arxiv_2410_13014.erratum_lemma3_3_counterexample` and
     `cfRatFuncUnedited_ne_cfRatFunc_zero_two`)**: On the standard continued fraction $[0; 2]$,
     the printed clause (`cfRatFuncUnedited 0 [2]`) evaluates in `RatFunc ℚ` to $X / 3$, whereas
     Equation (3.1) evaluates to $X / (2X + 1)$.
   - **Amended formalization**: `cfRatFunc` and `cfRatFunc_eq_div_of_isStandardCF` in
     `Papers/arxiv_2410_13014/StandardCF.lean` formalize the standard $a_n + \frac{1}{x}$
     definition and prove Equation (3.1) in `RatFunc ℚ`.

3. **Section 3, Proof of Corollary 3.2 (lines 401–404) — parity typo in displayed exponent**

   - **Compiled display**: After expanding $\frac{p}{q} = [a_0; a_1, \dots, a_n]$ and
     $\frac{r}{s} = [0; a_0, a_1, \dots, a_n, l]$, lines 401–404 evaluate Theorem 1.1 as
     $[-l + 1; -a_n, \dots, -a_1, -a_0, 0, a_0, a_1, \dots, a_n]^{(-1)^n} - 1$, yielding
     $\frac{1}{0}$ for even $n$ and $\frac{1}{-1}$ for odd $n$.
   - **Note**: The continued fraction $[0; a_0, a_1, \dots, a_n, l]$ has $m + 1 = n + 3$
     coefficients, so the exponent in Theorem 1.1 is $(-1)^{n+3} = (-1)^{n+1}$ rather than
     $(-1)^n$, reversing which parity produces $\frac{1}{0}$ versus $\frac{1}{-1}$.
   - **Counterexample (`Papers.arxiv_2410_13014.erratum_cor3_2_proof_parity_mismatch`)**:
     For $\frac{p}{q} = \frac{3}{2} = [1; 2]$ ($n = 1$, odd) and
     $\frac{r}{s} = \frac{3}{4} = [0; 1, 2, 1]$ ($l = 1$, $3 \cdot 3 - 2 \cdot 4 = 1$), the
     Theorem 1.1 evaluation yields $\frac{1}{0} = \infty$ (matching Example 1.4), whereas the
     printed $(-1)^n$ expression yields $-1 \ne \infty$. Because both $L(1, 0)$ and $L(1, -1)$
     are homeomorphic to $\mathbb{S}^3$, the theorem statement of Corollary 3.2 itself remains
     completely valid.
   - **Amended formalization**: `hopfSurgery_sphere_of_mul_sub_mul_eq_one_or_neg_one` in
     `Papers/arxiv_2410_13014/MainTheorem.lean` proves Corollary 3.2 using the exact parity of
     `as.length + 3`.

## Source & Attribution

- **Title**: *A note on rational surgeries on a Hopf link*
- **Author(s)**: Velibor Bojković, Jovana Nikolić, Mladen Zekić
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2410.13014 (`arXiv:2410.13014v1`); DOI: https://doi.org/10.21136/CMJ.2023.0144-22; Czechoslovak Mathematical Journal 73.2 (2023): 603-611
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Verification Scope

- **Axioms**: Every theorem in `Papers/arxiv_2410_13014/` and its supporting upstream modules
  `PaperLib.LowDimTopology.SolidTorusNeighborhood.HopfLink` and
  `PaperLib.LowDimTopology.SolidTorusNeighborhood.HopfShell` is proved unconditionally under
  standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero
  external megatheorems, and zero extra conjecture hypotheses.
- **Scope**: All compiled mathematical definitions, constructions, lemmas, propositions,
  theorems, corollaries, remarks, and examples in `main.tex`
  (`arXiv:2410.13014v1`) are formalized on genuine 3-manifold Dehn surgery carriers
  (`TauCeti.LinkDehnFilling`, `TauCeti.DehnFilling`, `TauCeti.LensSpace`,
  `Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1`,
  `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle`). General $n$-component Rolfsen moves
  (Equation (2.1)) and Rolfsen's 3-component Hopf-chain trefoil example
  (Figure 3) appear in the paper as cited expository background, whereas all
  results of the note specialize Rolfsen moves to 2-component Hopf links. Three source
  typos/omissions discovered during formalization are proved in amended form and documented with
  genuine-carrier counterexamples in `## Formalization Notes` and `Papers/arxiv_2410_13014/Errata.lean`.

## Module Map

- `Papers/arxiv_2410_13014.lean` — Top-level export module (`Papers.arxiv_2410_13014`).
- `Papers/arxiv_2410_13014/ContinuedFraction.lean` — Projective `OnePoint ℚ` arithmetic, integer
  continued fractions `cfEval`, `GL (Fin 2) ℤ` Möbius action, Rolfsen operations `rolfsenPos` /
  `rolfsenNeg` and their alternating compositions, Equation (2.2), Lemma 2.2, Corollaries 2.3–2.5,
  and negative-palindrome collapse (`cfEval_neg_add_one_reverse_zero_append`).
- `Papers/arxiv_2410_13014/StandardCF.lean` — Standard continued fractions `IsStandardCF`,
  existence and uniqueness `existsUnique_isStandardCF` / `ratStandardCF`, Khinchin convergent
  identities, rational-function identity in `RatFunc ℚ` (Lemma 3.3), and integer Diophantine
  parametrization of `p x - q y = ±1` (Lemma 3.4).
- `Papers/arxiv_2410_13014/Defs.lean` — Preferred Seifert framing number `0` on both components of
  `LowDimTopology.hopfSolidTorus`, slope map `hopfSlopes`, canonical surgery 3-manifold
  `hopfSurgerySpace`, unified lens space carrier `LensSpaceManifold` (including
  $L(1, 0) \cong \mathbb{S}^3$ and $L(0, 1) \cong \mathbb{S}^2 \times \mathbb{S}^1$), predicates
  `IsLensSpaceManifold` / `IsLensSpaceSurgery`, and complete unknot Dehn surgery realization.
- `Papers/arxiv_2410_13014/SurgeryCalculus.lean` — Concentric torus-shell twist homeomorphisms
  (`hopfShellTorusMap`, `hopfShellTwistFilling`), Lemma 2.1,
  component-exchange symmetry (`hopfSwapFilling`), $\infty$-deletion, $(p/q, 1)$ and $(1, r/s)$
  reductions, slam-dunk equivalence, and Proposition 3.1 (repaired Part 1 and Part 2).
- `Papers/arxiv_2410_13014/MainTheorem.lean` — Slam-dunk theorem (`slamDunk_hopfSurgery`),
  Theorem 1.1 (`hopfSurgery_theorem_basic_of_slopeValue`,
  `hopfSurgery_theorem_basic_canonical`, `hopfSurgery_theorem_basic_tail_add_one`,
  `hopfSurgery_isLensSpaceSurgery`), Remark 1.2 (`remark1_2_nonunique_presentation`),
  Example 1.3 (`example1_3_hopfSurgery`), Example 1.4 (`example1_4_hopfSurgery`), and
  Corollary 3.2 (`hopfSurgery_sphere_of_mul_sub_mul_eq_one_or_neg_one`,
  `hopfSurgery_sphere_dehnFilling_of_mul_sub_mul`, `hopfSurgery_sphere_of_rat`).
- `Papers/arxiv_2410_13014/Errata.lean` — Counterexample proofs for the unedited Proposition 3.1
  formula, unedited Lemma 3.3 inductive clause, and Corollary 3.2 proof-display parity typo.

## Upstream Hopf Link Modules

- `PaperLib/LowDimTopology/SolidTorusNeighborhood/HopfLink.lean` — Standard two-component
  Hopf link `LowDimTopology.hopfLink`, coordinate-plane exchange `LowDimTopology.hopfSwapLinearIsometry`,
  and solid-torus link neighborhood `LowDimTopology.isSolidTorusLinkNeighborhood_hopfSolidTorus`.
- `PaperLib/LowDimTopology/SolidTorusNeighborhood/HopfShell.lean` — Concentric spherical shell
  homeomorphism `LowDimTopology.hopfShellHomeomorph`, link exterior/complement homotopy type and
  fundamental group, unknot exterior isomorphism `LowDimTopology.hopfZeroKnotExteriorHomeomorph`,
  and Seifert framing number `0` proof `LowDimTopology.framingNumber_hopfSolidTorus`.

## Source Correspondence

| Source Reference (`arXiv:2410.13014v1`) | Lean 4 Declaration(s) |
|:--- |:--- |
| Section 1, lines 55–57 (Lens spaces & lens space surgery) | `LensSpaceManifold`, `IsLensSpaceManifold`, `IsLensSpaceSurgery`, `lensSpaceManifoldZeroHomeomorph`, `lensSpaceManifoldHomeomorphSphere` |
| Section 1, line 59 & Figure 1 (Slam-dunk move) | `hopfSurgerySpace_homeomorph_slamDunk`, `hopfSurgerySpace_homeomorph_slamDunk_rat`, `slamDunk_hopfSurgery`, `slamDunk_hopfLink_dehnFilling` |
| Section 1, lines 77–81 (Projective continued fractions) | `projAdd`, `projDivInfty`, `projInv`, `cfEval`, `cfEvalSnocAddOne` |
| Theorem 1.1 (lines 84–87) | `hopfSurgery_theorem_basic_of_slopeValue`, `hopfSurgery_theorem_basic_dehnFilling_of_slopeValue`, `hopfSurgery_theorem_basic_canonical`, `hopfSurgery_theorem_basic_tail_add_one`, `hopfSurgery_isLensSpaceSurgery` |
| Remark 1.2 (lines 105–106) | `remark1_2_nonunique_presentation` |
| Example 1.3 (lines 172–186) | `example1_3_hopfSurgery` |
| Example 1.4 (lines 188–190) | `example1_4_hopfSurgery` |
| Section 2, line 228 (`(1, r/s)` and `(p/q, 1)` reductions) | `hopfSurgerySpace_homeomorph_lensSpaceManifold_one_left`, `hopfSurgerySpace_homeomorph_lensSpaceManifold_slope_one` |
| Lemma 2.1 (lines 233–254) | `hopfSurgerySpace_homeomorph_rolfsenPos_rolfsenNeg`, `hopfSurgerySpace_homeomorph_rolfsenNeg_rolfsenPos`, `hopfSurgerySpace_homeomorph_rolfsenStep` |
| Equation (2.2) (lines 257–261) | `cfEvalPrepend_replicate_zero`, `cfEval_zero_replicate_zero_append` |
| Lemma 2.2 (lines 264–276) | `cfEval_add_eq_rolfsenPos`, `cfEval_zero_cons_eq_rolfsenNeg` |
| Corollary 2.3 (lines 278–295) | `rolfsenCompNegStart_cfEval`, `rolfsenCompPosStart_cons_cfEval` |
| Corollary 2.4 (lines 297–308) | `rolfsenCompPosStart_take_neg_cfEval_eq_zeros`, `rolfsenCompPosStart_take_neg_cfEval_eq_projSignPow` |
| Corollary 2.5 (lines 310–321) | `rolfsenCompPosStart_neg_cfEvalSnocAddOne` |
| Proposition 3.1 (lines 328–371, Part 1 repaired) | `hopfSurgerySpace_homeomorph_prop3_1`, `hopfSurgerySpace_homeomorph_prop3_1_tail_add_one`, `hopfSurgerySpace_homeomorph_one_right_of_cfEvalSnocAddOne` |
| Corollary 3.2 (lines 376–407) | `hopfSurgery_sphere_of_mul_sub_mul_eq_one_or_neg_one`, `hopfSurgery_sphere_dehnFilling_of_mul_sub_mul`, `hopfSurgery_sphere_of_rat` |
| Section 3, line 379 (Standard continued fractions) | `IsStandardCF`, `existsUnique_isStandardCF`, `ratStandardCF` |
| Lemma 3.3 (lines 381–390, repaired) | `cfRatFunc`, `cfRatFunc_eq_div`, `cfRatFunc_eq_div_of_isStandardCF` |
| Lemma 3.4 (lines 391–396) | `exists_cfEval_append_eq_slopeValue_of_sub_eq_one`, `exists_cfEval_append_eq_slopeValue_of_sub_eq_neg_one`, `exists_cfEval_zero_cons_append_eq_rat_div` |
