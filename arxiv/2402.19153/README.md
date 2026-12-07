# Asympotic Bounds for Bombieri's Inequality on Products of Homogeneous Polynomials

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of J. M. Aldaz and H. Render, *Asympotic bounds for Bombieri's inequality on
products of homogeneous polynomials* (`arXiv:2402.19153v1`).

## Formalization Notes

The notes below record two minor Section 1 transcription discrepancies identified during the Lean 4
formalization of J. M. Aldaz and H. Render, *Asympotic bounds for Bombieri's inequality on products
of homogeneous polynomials*, `arXiv:2402.19153v1` (submitted 2024-02-29). In both cases, the
underlying mathematical arguments in Section 4 are sound and determine the intended statements
unambiguously.

---

### 1. Conjugation in Theorem 1, Equation (3)

- **Source location**: `main.tex`, Theorem 1, lines 142–164, equation (3), in `arXiv:2402.19153v1`.
- **Note**: Under the hypothesis that $c \in \mathbb{C}^d$ satisfies $|c| = 1$ and
  $(\partial^\alpha P_k)(c) = 0$ for all multi-indices $|\alpha| = \rho$ (with $P_k \ne 0$
  homogeneous of degree $k \ge 2$ and $1 \le \rho < k$), Theorem 1 defines
  $$C_2 = \left(\sum_{\rho < |\alpha| \le k} \frac{|(\partial^\alpha P^*)(c)|^2}{\alpha!}\right)^{1/2}$$
  and states that for all $m \ge k$,
  $$\|P_k(z) \langle z, \overline{c} \rangle_2^m\|_a \le C_2 \cdot m^{(k - \rho - 1)/2} \cdot \|\langle z, \overline{c} \rangle_2^m\|_a.$$
  In Section 4 (lines 831–880), the authors prove the necessity bound for $\langle z, c \rangle_2^m$
  under the hypothesis $(\partial^\alpha P^*)(\overline{c}) = 0$ ($|\alpha| = \rho$), with constant
  $\sum_{\rho < |\alpha| \le k} \frac{|(\partial^\alpha P^*)(\overline{c})|^2}{\alpha!} \frac{|c|^{2|\alpha|}}{|c|^{2k}}$.
  Because $Q^*(\overline{c}) = \overline{Q(c)}$ for every polynomial $Q \in \mathbb{C}[z_1, \dots, z_d]$,
  the Section 4 condition $(\partial^\alpha P_k^*)(\overline{c}) = 0$ is already equivalent to
  $(\partial^\alpha P_k)(c) = 0$ for the *same* vector $c$ without replacing $c$ by $\overline{c}$.
  Replacing $c$ by $\overline{c}$ in Theorem 1 holds when $P_k$ has real coefficients ($P_k = P_k^*$),
  but does not hold in general for complex-coefficient polynomials in $\mathcal{P}_k(\mathbb{C}^d)$.
- **Counterexample in Lean**: `Papers.arxiv_2402_19153.counterexample_ksUpper_conjVec`
  (`Papers/arxiv_2402_19153/Characterization.lean`) takes $d = 2$, $k = 2$, $\rho = 1$,
  $P_2(z_0, z_1) = (z_0 - i z_1)^2 \in \mathcal{P}_2(\mathbb{C}^2)$ (`errataPoly1`), and
  $c = 2^{-1/2}(i, 1) \in \mathbb{C}^2$ (`errataVec1`). Here $P_2 \ne 0$ is homogeneous of degree
  $2$, $\|c\| = 1$, and $\partial_0 P_2(c) = \partial_1 P_2(c) = 0$, yet
  $\langle z, \overline{c} \rangle_2 = 2^{-1/2} i (z_0 - i z_1)$ is proportional rather than
  apolar-orthogonal to $z_0 - i z_1$. Consequently
  $\|P_2(z)\langle z, \overline{c} \rangle_2^m\|_a / \|\langle z, \overline{c} \rangle_2^m\|_a = 2\sqrt{(m + 1)(m + 2)}$,
  which strictly exceeds $C_2 \cdot 2^0 = 2\sqrt{2}$ already at $m = 2$ ($4\sqrt{3} > 2\sqrt{2}$, or $4\sqrt{6} > 4$ before dividing by $\|\langle z, \overline{c} \rangle_2^2\|_a = \sqrt{2}$) and grows
  as $\Theta(m)$ rather than $O(m^0)$ as $m \to \infty$.
- **Amended statement in Lean**:
  `Papers.arxiv_2402_19153.fischerNorm_mul_hermitianLinearForm_pow_le_ksUpperConstant`
  (`Papers/arxiv_2402_19153/Necessity.lean`) proves that with
  $$C_2 = \left(\sum_{\rho < |\alpha| \le k} \frac{|(\partial^\alpha P_k^*)(\overline{c})|^2}{\alpha!}\right)^{1/2} = \left(\sum_{\rho < |\alpha| \le k} \frac{|(\partial^\alpha P_k)(c)|^2}{\alpha!}\right)^{1/2}$$
  (`ksUpperConstant`), the inequality
  $$\|P_k(z) \langle z, c \rangle_2^m\|_a \le C_2 \cdot m^{(k - \rho - 1)/2} \cdot \|\langle z, c \rangle_2^m\|_a$$
  holds for all $m \ge k$, yielding $l(P_k) \le k - \rho - 1$
  (`khavinsonShapiroExponent_le_of_common_zero`). In addition,
  `fischerNorm_mul_hermitianLinearForm_conjVec_pow_le_of_conjCoeff_eq` confirms that when
  $P_k^* = P_k$ (real coefficients), the inequality with $\langle z, \overline{c} \rangle_2^m$ also
  holds as printed.

---

### 2. Extremal Infimum vs. Supremum in Corollary 2, Equation (7)

- **Source location**: `main.tex`, Corollary 2, lines 271–285, equation (7), in `arXiv:2402.19153v1`.
- **Note**: Under the hypothesis that $\{\partial^\alpha P_k : |\alpha| = \rho\}$
  ($\rho < k$) has a nonzero common zero $c \in \mathbb{C}^d \setminus \{0\}$, equation (7) writes
  $$S_m^a(P_k) \le C_2 \sqrt{m^{k - \rho - 1}}$$
  for all $m \ge 1$, where $S_m^a(P_k) = \sup\{\|P_k f_m\|_a : f_m \in \mathcal{P}_m(\mathbb{C}^d),\, \|f_m\|_a = 1\}$.
  The necessity part of Theorem 1 exhibits a *single* family of test polynomials
  $f_m(z) = \langle z, c \rangle_2^m / \|\langle z, c \rangle_2^m\|_a$ satisfying
  $\|P_k f_m\|_a \le C_2 \sqrt{m^{k - \rho - 1}}$, which bounds the extremal *infimum*
  $I_m^a(P_k) = \inf\{\|P_k f_m\|_a : f_m \in \mathcal{P}_m(\mathbb{C}^d),\, \|f_m\|_a = 1\}$ from
  above rather than the supremum $S_m^a(P_k)$ (compare also Pinasco's asymptotic formula
  $S_m^a(P_k) \sim \Theta(m^{k/2})$ cited at lines 246–252 of `main.tex`).
- **Counterexample in Lean**: `Papers.arxiv_2402_19153.counterexample_apolarSupProduct_upper`
  (`Papers/arxiv_2402_19153/Characterization.lean`) takes $d = 2$, $k = 2$, $\rho = 1$,
  $P_2(z_0, z_1) = z_0^2 \in \mathcal{P}_2(\mathbb{C}^2)$ (`errataPoly2`), and
  $c = (0, 1) \in \mathbb{C}^2 \setminus \{0\}$ (`errataVec2`). Here $P_2 \ne 0$ is homogeneous of
  degree $2$ and $\partial_0 P_2(c) = \partial_1 P_2(c) = 0$, while evaluating on the unit-norm
  monomials $f_m(z_0, z_1) = (m!)^{-1/2} z_0^m$ yields
  $S_m^a(P_2) \ge \sqrt{(m + 1)(m + 2)} > m$ for every $m \ge 1$
  (`lt_apolarSupProduct_errataPoly2`), so no constant $C_2 > 0$ satisfies
  $S_m^a(P_2) \le C_2 \sqrt{m^{2 - 1 - 1}} = C_2$ for all $m \ge 1$.
- **Amended statement in Lean**:
  `Papers.arxiv_2402_19153.exists_apolarInfProduct_le_of_common_zero`
  (`Papers/arxiv_2402_19153/Necessity.lean`) and `Papers.arxiv_2402_19153.apolarInfProduct_dichotomy`
  (`Papers/arxiv_2402_19153/Characterization.lean`) prove that under the exact hypotheses of
  Corollary 2, there exists $C_2 > 0$ such that
  $$I_m^a(P_k) \le C_2 \sqrt{m^{k - \rho - 1}}$$
  for all $m \ge 1$ (while `apolarSupProduct_le_mul_sqrt_pow` in `Background.lean` proves the
  universal upper bound $S_m^a(P_k) \le C \sqrt{m^k}$ from equation (8)).

## Source & Attribution

- **Title**: *Asympotic bounds for Bombieri's inequality on products of homogeneous polynomials*
- **Author(s)**: J. M. Aldaz, H. Render
- **Copyright**: Copyright © 2024 J. M. Aldaz, H. Render (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.19153 (`arXiv:2402.19153v1`, submitted 2024-02-29); arXiv math.AP (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every formalizable definition, background identity, lemma, proposition, theorem, corollary, and
illustrative example in Sections 1–4 of `arXiv:2402.19153v1` is formalized and proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no
external axioms or unproved assumptions, inside `namespace Papers.arxiv_2402_19153`:

- **Apolar and Bombieri norms, Newman–Shapiro identity, and Bargmann–Segal integral**:
  polynomial coefficient conjugation $P^*$, multi-index partial operators $\partial^\alpha P$,
  Fischer adjointness $\langle Q^*(D) f, g \rangle_a = \langle f, Q \cdot g \rangle_a$, the
  Newman–Shapiro identity, Bombieri's inequality in both the apolar norm $\|\cdot\|_a$ and the
  Bombieri normalization $[\cdot]_B$, and the Gaussian integral representation on $\mathbb{C}^d$
  against $\pi^{-d} e^{-\|z\|^2}\,dz$.
- **Khavinson–Shapiro exponent characterization**: for a nonzero homogeneous polynomial
  $P_k \in \mathcal{P}_k(\mathbb{C}^d)$ and $\rho < k$, the sharp equivalence between
  $l(P_k) \ge k - \rho$ and the absence of nonzero common complex zeros of
  $\{\partial^\alpha P_k : |\alpha| = \rho\}$, with explicit lower constant $C_1$ (attained on the
  unit sphere $\mathbb{S}^{2d-1}$ via polar–Gaussian integration and Gamma-function estimates) and
  explicit upper constant $C_2$ along powers $\langle z, c \rangle_2^m$.
- **Rank criterion, amenability, extremal product norms, real-coefficient polynomials, and examples**:
  the rank criterion $l(P_k) \ge 1 \iff \dim_{\mathbb{C}} V_{k-1}(P_k) = d$, the $d \ge 2$ bound
  $l(P_k) \le k - 1$ and $k = 1$ dichotomy, Khavinson–Shapiro amenability and its strict inclusion
  in the full-rank class, asymptotic bounds for $I_m^a(P_k)$ and $S_m^a(P_k)$ together with
  Reznick's monomial identity, existence of nonzero real-coefficient homogeneous extremizers
  $q_m \in \mathcal{P}_m(\mathbb{R}^d)$, and exact computations $l(x^4 + 4 x^2 y^2 + 2 y^4) = 3$
  and $l(x^4 + 2 x^2 y^2 + y^4) = 2$.

Two minor transcription discrepancies in Section 1 of `arXiv:2402.19153v1` (a conjugation in
equation (3) when passing from Section 4 back to Section 1, and writing $S_m^a(P_k)$ in place of
$I_m^a(P_k)$ in equation (7) of Corollary 2) are documented with explicit Lean counterexamples and
amended theorems in `## Formalization Notes`.

## Module Structure

| Module | Sections Covered | Principal Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2402_19153/Background.lean` | Sections 1 & 2 (lines 87–396, 567) | `conjCoeff`, `conjVec`, `partialDeriv`, `apolarInner`, `bombieriNorm`, Fischer adjointness, Newman–Shapiro identity, Bombieri's inequality, Bargmann–Segal integral identity, `apolarInfProduct`, `apolarSupProduct`, Beauzamy's $O(m^{k/2})$ bound, Reznick's monomial formula, and `khavinsonShapiroExponent`. |
| `Papers/arxiv_2402_19153/Sufficiency.lean` | Section 3 & Section 1 sufficiency (lines 122–141, 256–270, 397–559) | Lemma 3 and multi-index derivative bounds (`fischerNorm_pderiv_mul_le`, `fischerNorm_partialDeriv_mul_le`), polar–Gaussian Gamma identity on $\mathbb{S}^{2d-1}$, `ksLowerConstant`, Theorem 1 sufficiency (`ksLowerConstant_pos_and_fischerNorm_mul_ge`), Theorem 4 (`sub_le_khavinsonShapiroExponent_of_no_common_zero`), and Corollary 2 lower bound (`exists_apolarInfProduct_ge_of_no_common_zero`). |
| `Papers/arxiv_2402_19153/Necessity.lean` | Section 4 & Section 1 necessity (lines 142–167, 271–285, 561–973) | `hermitianLinearForm`, Propositions 5 & 6, Theorem 7 (`fischerNorm_mul_hermitianLinearForm_pow_sq`), Lemma 8 (`eval_partialDeriv_eq_zero_of_le`), Corollaries 9 & 10 (`linearDerivSubmodule`, `exists_hermitianLinearForm_eq_and_khavinsonShapiroExponent_eq_zero`), Theorem 11, amended Theorem 1 upper bound (`ksUpperConstant`, `fischerNorm_mul_hermitianLinearForm_pow_le_ksUpperConstant`), amended Corollary 2 upper bound (`exists_apolarInfProduct_le_of_common_zero`), and real-coefficient Corollary 12 (`exists_real_homogeneous_fischerNorm_mul_sq_le`). |
| `Papers/arxiv_2402_19153/Characterization.lean` | Section 1 synthesis, examples & formalization notes disproofs (lines 118–285) | Combined main dichotomy (`khavinsonShapiro_main_dichotomy`), iff characterization (`sub_le_khavinsonShapiroExponent_iff`), rank criterion (`one_le_khavinsonShapiroExponent_iff_finrank_eq`), $d \ge 2$ and $k = 1$ bounds, `IsAmenable` and `nonAmenableExample`, quartic examples (`examplePoly1`, `examplePoly2`), and counterexamples (`counterexample_ksUpper_conjVec`, `counterexample_apolarSupProduct_upper`). |
| `Papers/arxiv_2402_19153.lean` | Umbrella | Re-exports all modules of the formalization. |
