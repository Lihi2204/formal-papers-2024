# On Differential Operators and Linear Differential Equations on Torus (`arXiv:2407.01632`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing Vladimir P. Burskii's *"On differential operators and linear differential equations on torus"* (`main.tex`, `arXiv:2407.01632`) in Lean 4, together with Lean counterexamples and sharp amended statements.

### 1. Proposition 2 (`main.tex` lines 278–298)

- **Location & statement**: Section 2.2 (Proposition 2) asserts that for any $x_1$-even right-hand side $\tilde f \in H^{-\infty}$, the periodic Mizohata equation $\partial_{x_1} u + i \sin(x_1)\,\partial_{x_2} u = \tilde f$ admits a unique $x_1$-odd periodic solution $u$ in $l_1^*(|k_1|!)$.
- **Statement discrepancies**:
  1. *Mean-mode obstruction*: For any formal series $u$, the $(0,0)$-mode of $\partial_{x_1} u + i \sin(x_1)\,\partial_{x_2} u$ vanishes identically (`mizohataOp u ![0, 0] = 0`). Thus no periodic solution exists unless $f_{0,0} = 0$.
  2. *Missing $2^{|k_1|}$ factor at $k_2 = \pm 1$*: Even for $x_1$-even zero-mean $f \in H^0$, the factor $2 / k_2$ in the Fourier recurrence yields $2^{|k_1|}|k_1|!$ growth when $|k_2| = 1$. For $\tilde f = e^{i x_2} \in H^0$, the unique $x_1$-odd solution satisfies $\lvert u_{n,1} \rvert \ge 2^{n-1}(n-1)!$ for all $n \ge 1$ and does not lie in $l_1^*(|k_1|!)$.
  3. *Polynomial $k_2$-growth for $f \in H^{-\infty} \setminus H^0$*: For $f \in H^m$ with $m < 0$, Fourier coefficients can grow like $(1 + k_2^2)^{-m/2}$, so $u_{1, k_2}$ need not remain bounded in $k_2$.
  4. *Equation typos*: Equation (2.3) (`main.tex` line 291) omits the factor $i$ on the left-hand side, and Equation (2.4) (`main.tex` line 296) writes multiplication by $u_{k_2 - 1, k_2}$ instead of adding $u_{k_1 - 1, k_2}$ with sign/factor $2i f_k / k_2$.
- **Lean counterexamples & repairs** (`Papers/arxiv-2407.01632/MizohataAndGeneral.lean`):
  - Counterexamples: `prop2_counterexample_mean_obstruction` ($f = 1$), `prop2_counterexample_not_memFactorialDual` ($f = e^{i x_2}$), `prop2_counterexample_hNegInfty_unbounded_x2`.
  - Amended theorems: `prop2_repaired_sobolev` (requiring $f_{0,0} = 0$), `prop2_repaired_nonneg` ($m \ge 0 \implies u \in \text{MemExpFactorialDual } 2$, i.e., $\lvert u_k \rvert \le C \cdot 2^{\lvert k_1 \rvert} \lvert k_1 \rvert!$), and `prop2_repaired_hNegInfty` (weighted $2^{\lvert k_1 \rvert} \lvert k_1 \rvert! (1 + k_2^2)^{(-m)/2}$ bound for general $m < 0$).

### 2. Proposition 3 (`main.tex` lines 315–337)

- **Location & statement**: Section 2.2 (Proposition 3) asserts that every homogeneous solution of the periodic Mizohata equation with bounded slices $u_0(x_2), u_1(x_2)$ belongs to $l_1^*(|k_1|!)$.
- **Note**: At $k_2 = 1$, the recurrence factor $2 / k_2 = 2$ again produces $2^{|k_1|}|k_1|!$ growth. Taking $u_0 = 0$ and $u_1 = e^{i x_2}$ yields a unique homogeneous solution satisfying $\lvert u_{n,1} \rvert \ge 2^{n-1}(n-1)!$ for all $n \ge 1$, outside $l_1^*(|k_1|!)$. In addition, prescribed slice existence requires $u_{1,0} = 0$ (which holds automatically for any homogeneous solution). (Notational note: the 1D pairing in lines 320, 323, and 335 omits $(2\pi)^{-1}$ on $[0, 2\pi]$ and writes $\overline{v_{-m,n}}$ in place of $\overline{v_{m,n}}$.)
- **Lean counterexample & repairs** (`Papers/arxiv-2407.01632/MizohataAndGeneral.lean`):
  - Counterexample: `prop3_counterexample_not_memFactorialDual`.
  - Amended theorems: `prop3_isEvenX1_and_unique`, `prop3_existsUnique_of_slices` (with $u_{1,0} = 0$), and `prop3_repaired_expFactorialDual` ($u \in \text{MemExpFactorialDual } 2$).

### 3. Proposition 4 (`main.tex` lines 371–389)

- **Location & statement**: Section 2.3 (Proposition 4) states that under Assumption 1 (`HasNoIntRoot`), every formal solution of $L u = 0$ with trigonometric frequency box $[-s^1, s^1] \times [-s^2, s^2]$ is uniquely determined by $s^1 + 1$ columns ($0 \le p \le s^1$) and $s^2 + 1$ rows ($0 \le q \le s^2$).
- **Note**: Because $[-s^1, s^1] \times [-s^2, s^2]$ has width $2 s^1 + 1$ and height $2 s^2 + 1$, prescribing only $s^1 + 1$ columns and $s^2 + 1$ rows is underdetermined whenever $s^1 \ge 2$ or $s^2 \ge 2$.
- **Lean counterexamples & repairs** (`Papers/arxiv-2407.01632/MizohataAndGeneral.lean`):
  - Counterexamples: `prop4_counterexample_cols` ($2 \le s_1$), `prop4_counterexample_rows` ($2 \le s_2$), and `prop4_counterexample_two_two` ($s_1 = s_2 = 2$, $L = \sum_{n \in [-2,2]^2} e^{i n x} \cdot 1$, nonzero $u$ vanishing on columns $0,1,2$ and rows $0,1,2$ with $u_{3,3} = 1$).
  - Amended theorems: `prop4_repaired_zero_of_slices`, `prop4_repaired_unique`, and `prop4_repaired_existsUnique` using $2 s^1$ columns ($0 \le p < 2 s^1$) and $2 s^2$ rows ($0 \le q < 2 s^2$) compatible on $[0, 2 s^1) \times [0, 2 s^2)$, alongside `prop4_small_degree_true` verifying sufficiency of $s^1 + 1, s^2 + 1$ when $s^1, s^2 \le 1$.

### 4. Remark 2 (`main.tex` line 507)

- **Location & statement**: Section 2.4 (Remark 2) states that all linear sections are reflexive spaces under the sequence pairing $\alpha^* = \{g \in F \mid \forall f \in \alpha,\, \langle f, g \rangle \text{ converges}\}$.
- **Note**: Under unconditional sequence-pairing duality (`sectionDual`), not every linear section satisfies $\alpha^{**} = \alpha$: `sectionDual ⊥ = ⊤` and `sectionDual ⊤ = trigPolySection`, so `sectionDual (sectionDual ⊥) = trigPolySection ≠ ⊥`, and the nonzero proper closed hyperplane $\alpha = \{u \in F \mid u_0 = 0\}$ satisfies `sectionDual α = trigPolySection` and `sectionDual (sectionDual α) = ⊤ ≠ α`.
- **Lean counterexamples & sharp properties** (`Papers/arxiv-2407.01632/LinearSections.lean`):
  - Counterexamples: `sectionDual_twice_bot_ne_bot`, `sectionDual_twice_hyperplane_ne`.
  - Sharp results: `le_sectionDual_twice`, `sectionDual_three`, and `sectionDual_sobolevSection` (reflexivity holds on the Sobolev scale `sobolevSection s`).

### 5. Proposition 5 (`main.tex` lines 439–472) & Mizohata Section Solvability (line 493)

- **Location & statements**: Section 2.5 (Proposition 5 and line 493) asserts that (1) $L$ maps every linear section to a linear section and induces a lattice endomorphism $\tilde L$ on $M$, (2) under Assumption 1, $L u = e^{i n x}$ has a trigonometric-polynomial solution, $\tilde L$ is a lattice epimorphism, and for every section $G$ the maximum section $\beta$ with $\tilde L \alpha \le G$ satisfies $\beta \neq F$, and (3) the solution section $\beta$ of the periodic Mizohata equation with $G = H^m$ satisfies $\beta \subset l_1^*(|k_1|!)$.
- **Statement discrepancies**:
  1. The pointwise image $L(\alpha)$ need not be downward-closed; one must pass to its linear-section closure `linSecMap L α = linSecClosure (L '' α)` (`prop5_erratum_image_not_linearSection`).
  2. `linSecMap L` preserves arbitrary suprema (`linSecMap_sSup`, `linSecMap_sup`) but need not preserve binary meets $\sqcap$ (`prop5_erratum_not_inf_preserving`).
  3. Even under `TrigDiffHasNoIntRoot L`, $L u = e^{i n x}$ need not have a trigonometric-polynomial solution (`prop5_erratum_no_trigPoly_solution`), and `linSecMap L` need not be surjective on `LinearSection` (`prop5_erratum_not_surjective`).
  4. When $G = \top$ ($= F$), the maximum preimage $\beta = \mathrm{linSecPreimage}\ L\ \top$ equals $\top$, so $\beta \neq \top$ requires $G \neq \top$ (`prop5_erratum_top_eq_top`).
  5. At `main.tex` line 493, the inclusion $\beta \subset l_1^*(|k_1|!)$ for the periodic Mizohata operator with $G = H^m$ holds sharply for all $m \ge -1$ (`linSecPreimage_mizohata_le_bounded`, `linSecPreimage_mizohata_le_factorialDual`), whereas for every $m < -1$ the dyadic series supported on $(0, 2^j)$ with amplitude $2^{-(m+1)j/2}$ lies in `linSecPreimage mizohataDiffOp (sobolevSection m) \ factorialDualSection` (`prop5_erratum_mizohata_neg_sobolev`).
- **Lean repairs** (`Papers/arxiv-2407.01632/SectionOperators.lean`): `linSecMap_sSup`, `linSecMap_sup`, `trigDiffOp_surjective`, `linSecMap_top_eq_top`, `le_linSecPreimage_iff`, `linSecPreimage_ne_top` (for `TrigDiffHasNoIntRoot L` and `G ≠ ⊤`), `linSecPreimage_mizohata_le_bounded`, and `linSecPreimage_mizohata_le_factorialDual` (for `-1 ≤ m`).

### 6. Remark 1 (`main.tex` lines 476–483)

- **Location & statement**: Section 2.5 (Remark 1) states that Assumption 1 can be replaced by the weaker condition $\forall m \in \mathbb{Z}^2,\, \exists n,\, P_n(m) \neq 0$.
- **Note**: Under the weaker condition `TrigDiffWeakNonzero L` ($\forall m \in \mathbb{Z}^2, \exists n, P_n(m) \neq 0$), the operator $L = (-i\partial_{x_1}) + e^{i x_1}(-i\partial_{x_1} + I)$ vanishes identically at Fourier mode $0$, so $L u = 1$ has no formal solution and `linSecPreimage L {v | v 0 = 0} = ⊤` even though $G \neq \top$ (`prop5_erratum_remark1_weak_nonzero_insufficient`).

### 7. Proposition 6 (`main.tex` lines 598–608)

- **Location & statement**: Section 3 (Proposition 6) characterizes torus hypoellipticity of a homogeneous polynomial $P(x_1, x_2)$ of degree $p \ge 2$ solely by Diophantine rational-approximation lower bounds on every real root $\alpha$ of $P(x, 1)$.
- **Note**: The condition $P(1, 0) \neq 0$ (governing the frequency axis $n_2 = 0$, i.e., roots at infinity) is omitted. For $P(x_1, x_2) = x_2^2$ (homogeneous of degree $p = 2$), $P(x, 1) = 1$ has no real roots so the root-approximation condition holds vacuously, yet $P(n_1, 0) = 0$ for all $n_1 \in \mathbb{Z}$, so $\hat P = -\partial_{x_2}^2$ is not torus-hypoelliptic. (Minor proof typo in lines 638–646: missing minus sign in $\lvert n_1/n_2 - \alpha \rvert^r$ and inverted sign in $k = \frac{1}{r}(k_1 - p/2)$.)
- **Lean counterexample & repairs** (`Papers/arxiv-2407.01632/HypoellipticityCriterion.lean`):
  - Counterexample: `prop6_unamended_counterexample`.
  - Amended theorems: `prop6_hypoelliptic_iff`, `prop6_hypoelliptic_iff_rat`, and `prop6_hypoelliptic_iff_strict` add the exact condition `MvPolynomial.eval ![1, 0] P ≠ 0` and establish equivalence with `IsTorusHypoelliptic P`.

## Source & Attribution

- **Title**: *On differential operators and linear differential equations on torus*
- **Author(s)**: Vladimir P. Burskii
- **Copyright**: Copyright © 2024 Vladimir P. Burskii (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.01632 (`arXiv:2407.01632v1`); arXiv math.AP (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, examples, lemmas, propositions, and remarks of Vladimir P. Burskii's *On differential operators and linear differential equations on torus* (`main.tex`, `arXiv:2407.01632`) in Lean 4 (`v4.36.0`) strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- No custom axioms or external oracle assumptions are introduced; in particular, the Thue–Siegel–Roth inverse estimate in Proposition 8 is proved directly using the full formalized proof of Roth's theorem under standard Lean axioms.
- Where statements in the preprint admit counterexamples under the stated hypotheses (Propositions 2, 3, 4, 5, 6, and Remarks 1–2), explicit Lean counterexamples on genuine carriers and sharp amended statements are both formalized and documented in `## Formalization Notes`.

## Section-to-Module Mapping

| Source Section (`main.tex`) | Module | Key Declarations |
|:--- |:--- |:--- |
| §2.1 Periodic Sobolev spaces & $\hat{P}$ (lines 115–153, 242–251) | [SobolevSpaces.lean](Papers/arxiv_2407_01632/SobolevSpaces.lean) | `FormalSeries`, `MemRealSobolev`, `RealSobolev`, `toTorusSobolev`, `polyOp`, `polyOpCLM` |
| §2.1 Proposition 1 & Examples 1–3 (lines 159–240) | [FunctionSpaces.lean](Papers/arxiv_2407_01632/FunctionSpaces.lean) | `MemHInfty`, `MemHNegInfty`, `MemAnalyticSpace`, `MemAnalyticDual`, `MemFactorialL1`, `MemFactorialDual`, `prop1_dual_embedding`, `prop1_barreled_surjective`, `prop1_barreled_surjective_conj`, `prop1_witness_realSobolev_zero` |
| §2.2–2.3 Mizohata & general equations (Props. 2–4, lines 254–392) | [MizohataAndGeneral.lean](Papers/arxiv_2407_01632/MizohataAndGeneral.lean) | `mizohataOp`, `mFourierCoeff_mizohata_toTorusSobolev`, `MemExpFactorialDual`, `prop2_*`, `prop3_*`, `trigBox`, `genTrigOp`, `HasNoIntRoot`, `prop4_*` |
| §2.4 Linear sections, duality & convolution (lines 394–435, 497–513) | [LinearSections.lean](Papers/arxiv_2407_01632/LinearSections.lean) | `MoreRegular`, `LinearSection` (`CompleteLattice`, `Order.Frame`), `sectionDual`, `sectionDual_twice_hyperplane_ne`, `sectionConv` |
| §2.5 Section operators, Prop. 5 & Mizohata (lines 437–494) | [SectionOperators.lean](Papers/arxiv_2407_01632/SectionOperators.lean) | `TrigDiffOperator`, `linSecMap`, `linSecPreimage`, `trigDiffOp_surjective`, `linSecPreimage_ne_top`, `linSecPreimage_mizohata_le_bounded`, `prop5_erratum_*` |
| §3 Hypoellipticity criterion & Prop. 6 (lines 517–650) | [HypoellipticityCriterion.lean](Papers/arxiv_2407_01632/HypoellipticityCriterion.lean) | `IsTorusHypoelliptic`, `ZeroMeanSobolev`, `RealSobolevQuot`, `realSobolevQuotEquivZeroMean`, `lemma1_hypoelliptic_iff`, `HasPlaneHypoellipticLowerBound.isTorusHypoelliptic`, `isTorusHypoelliptic_sub_two_sq`, `slicePoly`, `IsRealRoot`, `prop6_unamended_counterexample`, `lowerBound_of_root_diophantine`, `prop6_hypoelliptic_iff` |
| §3 Remark 3, Props. 7–8, Remark 4 (lines 654–700) | [Hypoellipticity.lean](Papers/arxiv_2407_01632/Hypoellipticity.lean) | `liouvilleTenTail`, `remark3_liouvilleTenTail_counterexample`, `remark3_liouville_algebraic_bound`, `prop7_hypoelliptic_of_irreducible_rat`, `prop7_hypoelliptic_of_irreducible_int`, `prop8_inv_continuous_sharp`, `prop8_inv_continuous`, `prop8_inv_continuous_quot`, `note2_inv_continuous_deg_two` |
| Umbrella export | [../arxiv-2407.01632.lean](Papers/arxiv_2407_01632/) | Public re-export of all seven modules above |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2407_01632'
lake exe axioms --module 'Papers.arxiv_2407_01632'
```
