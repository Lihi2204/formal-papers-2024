# Fourier Coefficients and Rapid Decay in Reduced Groupoid $C^*$-Algebras

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Fourier coefficients and rapid decay in reduced groupoid C*-algebras*
- **Author(s)**: Adam H. Fuller, Pradyut Karmakar
- **Copyright**: Copyright © 2025 Adam H. Fuller, Pradyut Karmakar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.05410 (`arXiv:2412.05410v1`); DOI: https://doi.org/10.1090/proc/17429; *Proceedings of the American Mathematical Society* (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
- **Status**: Formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)

## Mathematical Overview

Given a twist $\Sigma \to G$ over a locally compact Hausdorff étale groupoid $G$, the canonical contractive injective linear map $j \colon C_r^*(\Sigma; G) \to C_0(\Sigma; G)$ assigns to each $a \in C_r^*(\Sigma; G)$ its continuous section of Fourier coefficients, with open support $\mathrm{supp}(a) = \{\gamma \in G \colon j(a)(\gamma) \neq 0\}$. The paper investigates when every $a \in C_r^*(\Sigma; G)$ can be approximated in the reduced $C^*$-norm by compactly supported sections $C_c(\Sigma|_U; U)$ supported inside $U = \mathrm{supp}(a)$.

This formalization proves all definitions, lemmas, propositions, theorems, and counterexamples of Sections 1–4 under standard Lean axioms (including the background Theorem 2.2 on amenable groupoids via topological amenability):

1. **Section 1 & Section 2.1 — Fourier coefficients, amenability, and closed support** ([`FourierSupport.lean`](Papers/arxiv_2412_05410/FourierSupport.lean)):
   - Fourier coefficient embedding $j \colon C_r^*(\Sigma; G) \to C_0(\Sigma; G)$, open support $\mathrm{supp}(a)$, and Question 1 (`OpenSupportApproximation`, `OpenSupportQuestion`, Definition 2.1).
   - Open-support approximation for all topologically amenable locally compact Hausdorff étale groupoids (`amenable_openSupport_approx`, Theorem 2.2 / Brown--Exel--Fuller--Pitts--Reznikoff, Theorem 4.2 & 2024 Corrigendum).
   - Sharp repairs of Theorem 2.3 (`clopenSubgroupoid_openSupport_approx` for clopen subgroupoids cf. [DGNRW, Lemma 3.8], and `compact_openSupport_approx` / `closed_openSupport_approx_of_compactSpace` for compact supports) together with a counterexample showing that merely closed open support is insufficient on non-compact groupoids (`exists_closed_openSupport_not_mem_closure`; see [Formalization Notes](#formalization-notes)).

2. **Section 2.1 — Conditional expectations, invariant subgroupoid sequences, and Example 2.4** ([`UnitExpectation.lean`](Papers/arxiv_2412_05410/UnitExpectation.lean), [`TwistRestriction.lean`](Papers/arxiv_2412_05410/TwistRestriction.lean), [`InvariantSequence.lean`](Papers/arxiv_2412_05410/InvariantSequence.lean), [`InvariantDiagram.lean`](Papers/arxiv_2412_05410/InvariantDiagram.lean)):
   - Faithful unit-space conditional expectation $E \colon C_r^*(\Sigma; G) \to C_0(G^{(0)})$ and exact bottom row $C_0(U) \hookrightarrow C_0(G^{(0)}) \twoheadrightarrow C_0(F)$ for $F = G^{(0)} \setminus U$ (`UnitExpectation.lean`).
   - Twist restrictions $\Sigma|_{G_V} \to G_V$, open-invariant section extension, and surjective closed-invariant restriction (`TwistRestriction.lean`).
   - Top complex $C_r^*(\Sigma|_{G_U}; G_U) \hookrightarrow C_r^*(\Sigma; G) \twoheadrightarrow C_r^*(\Sigma|_{G_F}; G_F)$ with kernel $\{a : \mathrm{supp}(a) \subseteq G_U\}$ (`InvariantSequence.lean`).
   - Commutative invariant subgroupoid diagram, non-exactness equivalence, and the Higson--Lafforgue--Skandalis counterexample $G_{\mathrm{HLS}}(\mathbb{F}_2)$ witnessing non-amenability of $\mathbb{F}_2$ and $G_{\mathrm{HLS}}$, non-exactness, and failure of Question 1 (`hlsFreeGroup_openSupport_counterexample`, Example 2.4; `InvariantDiagram.lean`). Note that Willett's remark at `main.tex:437` identifying the algebraic quotient $C_r^*(G)/C_r^*(G_{\mathbb{N}})$ with the *full* group $C^*$-algebra $C^*(\mathbb{F}_2)$ lies outside the reduced groupoid $C^*$-algebra scope formalized here.

3. **Section 3.1 — The $2$-norm and $\ell^2$-support recovery** ([`TwoNormSupport.lean`](Papers/arxiv_2412_05410/TwoNormSupport.lean)):
   - Groupoid $2$-norm $\|\cdot\|_2$, completion $\ell^2(\Sigma; G) \subseteq C_0(\Sigma; G)$, and norm inequalities $\|f\|_\infty \le \|f\|_2 \le \|f\|_r$ (Definition 3.1).
   - Continuity of fiberwise $\ell^2$-sums on $G^{(0)}$ for $f \in \ell^2(\Sigma; G)$ (Lemma 3.2) and open-support approximation in $\ell^2(\Sigma; G)$ (Proposition 3.3).

4. **Section 3.2 — Schwartz spaces and rapid decay on $H^{2,L}(\Sigma; G)$** ([`SchwartzSupport.lean`](Papers/arxiv_2412_05410/SchwartzSupport.lean)):
   - Length functions, weighted Sobolev–Schwartz spaces $H^{2,L,p}(\Sigma; G)$, Schwartz space $H^{2,L}(\Sigma; G)$, localized Schwartz space $H^{2,L}(\Sigma|_U; U)$, and support recovery in $H^{2,L,p}$ and $H^{2,L}$ (Definitions 3.4, 3.5, and 3.7; Proposition 3.8).
   - Rapid decay property and open-support approximation for all $f \in H^{2,L}(\Sigma; G) \subseteq C_r^*(\Sigma; G)$ (Definition 3.9, Theorem 3.10).

5. **Section 3.3 — Schur multipliers, CND lengths, and product permanence** ([`MultiplierSupport.lean`](Papers/arxiv_2412_05410/MultiplierSupport.lean)):
   - Positive-definite functions and completely positive Schur multipliers $M_k$ with $\|M_k\| = \sup_{x \in G^{(0)}} |k(x)| = \sup_{\gamma \in G} |k(\gamma)|$ (Definition 3.11, Proposition 3.12) and strong net convergence (Theorem 3.13).
   - Open-support approximation for all $a \in C_r^*(\Sigma; G)$ under rapid decay with respect to a continuous conditionally negative definite length function $L$ (Theorem 3.14), twist invariance, and product stability $G \times H$ for compact étale $H$.

6. **Section 4 — Negative type functions, the Haagerup property, and non-vacuity** ([`HaagerupSupport.lean`](Papers/arxiv_2412_05410/HaagerupSupport.lean)):
   - Locally proper negative type functions and the directed-net / sequential Haagerup properties (Definitions 4.1–4.2), together with Proposition 4.4 and Corollary 4.5 repaired under $G^{(0)} \neq G$ (or without "non-zero") alongside the `SingleObj Unit` counterexample when $G = G^{(0)}$ (`singleObj_unit_sequentialHaagerup_and_no_ne_zero_locallyProperNegativeType`; see [Formalization Notes](#formalization-notes)).
   - Positive semidefiniteness of the Gromov product matrix (Lemma 4.6), the induced Haagerup length function $L = \sqrt{\psi}$ (Theorem 4.7), Theorem 4.8 (`locallyProperNegativeType_rapidDecay_openSupport_approx`, `haagerup_rapidDecay_openSupport_approx`, `exists_locallyProperNegativeType_rapidDecay_openSupport_approx`, `locallyProperNegativeType_rapidDecay_prod_openSupport_approx`), and joint intended-domain non-vacuity witnesses on the non-amenable groupoids $\mathbb{F}_2$ and $\mathbb{F}_2 \times \mathbb{N}^+$.

## Formalization Notes

Two mathematical inaccuracies in `arXiv:2412.05410v1` are documented below with formalized counterexamples and sharp repairs:
1. Theorem 2.3 (Section 2.1): assuming only that $\mathrm{supp}(f)$ is closed in $G$ fails on $G_{\mathrm{HLS}}(\mathbb{F}_2)$; clopen subgroupoid or compact-support hypotheses restore the conclusion.
2. Proposition 4.4 `(ii) => (i)` and Corollary 4.5 (`⇐`) (Section 4): when $G = G^{(0)}$, `SingleObj Unit` has the sequential Haagerup property while every normalized function vanishes identically; adding $G^{(0)} \neq G$ (or dropping "non-zero") restores the equivalence.

---

### 1. Theorem 2.3 (Section 2.1, `main.tex` lines 396–400)

#### Statement in `arXiv:2412.05410v1`

In Section 2.1, Theorem 2.3 (`main.tex` lines 396–400, attributed to `[DGNRW, Lemma 3.8]`) states:

> Let $G$ be a locally compact Hausdorff étale groupoid, and let $\Sigma \to G$ be a twist. Take $f \in C_r^*(\Sigma; G)$ with $\mathrm{supp}(f) = U$. If $U$ is closed in $G$, then $f \in \overline{C_c(\Sigma|_U; U)}^{\|\cdot\|_r}$.

#### Inaccuracy and Counterexample

As stated, assuming only that the open support $U = \mathrm{supp}(f) = \{\gamma \in G : j(f)(\gamma) \neq 0\}$ is closed in $G$ is insufficient when $G$ is non-compact and $U$ is not assumed to be a subgroupoid. (In `[DGNRW, Lemma 3.8]`, the corresponding statement is applied to clopen subgroupoids / normalizer bisections rather than arbitrary closed open sets in a non-compact groupoid.)

Specifically, let $G = G_{\mathrm{HLS}}(\mathbb{F}_2) = \bigsqcup_{n \in \mathbb{N} \cup \{\infty\}} \Gamma_n$ be the Higson–Lafforgue–Skandalis groupoid over $\mathbb{N} \cup \{\infty\}$ attached to the $2$-adic Sanov congruence subgroups of $\mathbb{F}_2$ (with trivial twist $\Sigma = \mathbb{T} \times G$), and let $a_{\mathrm{HLS}} \in C_r^*(G)$ be the standard non-approximable element (`hlsNonApproxElement`), which vanishes at $\infty$, has support inside the open invariant subgroupoid $G_{\mathbb{N}}$, and satisfies $\|\pi_n(a_{\mathrm{HLS}})\| \ge 4 - 2\sqrt{3} > 0$ for all $n \in \mathbb{N}$. Enumerating $\mathbb{F}_2 = \{g_0, g_1, \dots\}$ and choosing strictly increasing thresholds $N_0 < N_1 < \cdots$ so that $|j(a_{\mathrm{HLS}})(n, g_i)| < \frac{4 - 2\sqrt{3}}{4(m+2)^2}$ for all $i \le m$ and $n \ge N_m$, the level-wise finite clopen sections
$$h_k(\gamma) = \begin{cases} j(a_{\mathrm{HLS}})(\gamma), & \gamma \in \{(k, g_i) : N_i \le k\}, \\ 0, & \text{otherwise} \end{cases}$$
satisfy $\|h_k\|_r \le \|h_k\|_I \le \delta / (m + 2)$ for all $k \ge N_m$ (where $\delta := \frac{4 - 2\sqrt{3}}{4}$) and vanish on all fibers $\Gamma_n$ with $n \neq k$. Because the sections $\Pi(h_k)$ act on pairwise disjoint level fibers $\Gamma_k$, the partial sums $S_M = \sum_{k=0}^{M-1} \Pi(h_k)$ satisfy $\|S_Q - S_P\|_r = \max_{P \le k < Q} \|\pi_k(\Pi(h_k))\| \le \delta / (M + 2)$ whenever $N_M \le P \le Q$, hence $(S_M)$ is Cauchy in $C_r^*(G)$ and converges to a limit $c = \sum_{k=0}^\infty \Pi(h_k) \in C_r^*(G)$ with $\pi_k(c) = \pi_k(\Pi(h_k))$ for every $k \in \mathbb{N}$ and $\pi_\infty(c) = 0$. Setting $b = a_{\mathrm{HLS}} - c \in C_r^*(G)$:

1. $j(b)(\infty, g) = 0$ for every $g \in \mathbb{F}_2$, and $j(b)(k, g_i) = 0$ for every $k \ge N_i$. Thus for each fixed $g_i \in \mathbb{F}_2$, the intersection of $U = \mathrm{supp}(b)$ with the bisection $(\mathbb{N} \cup \{\infty\}) \times \{g_i\}$ lies inside the finite set $\{0, \dots, N_i - 1\} \times \{g_i\}$, so $U$ is both open and closed (clopen) in $G_{\mathrm{HLS}}(\mathbb{F}_2)$.
2. By the triangle inequality, $\|\pi_n(b)\| \ge 3\delta = \frac{3}{4}(4 - 2\sqrt{3}) > 0$ for every $n \in \mathbb{N}$, so $U$ is nonempty.
3. Since $U \subseteq G_{\mathbb{N}}$, any $g \in C_c(U)$ has compact support inside $G_{\mathbb{N}}$ and therefore vanishes on all levels $n > N_0$ for some $N_0 \in \mathbb{N}$; evaluating $\pi_{N_0 + 1}$ gives $\|b - \Pi(g)\|_r \ge \|\pi_{N_0+1}(b)\| \ge 3\delta > 0$. Hence $b \notin \overline{C_c(U)}^{\|\cdot\|_r}$.

This counterexample is formalized in `Papers/arxiv_2412_05410/FourierSupport.lean` as:

- `Papers.arxiv_2412_05410.exists_closed_openSupport_not_mem_closure`

#### Sharp Repairs Formalized

Either of the following additional hypotheses restores the conclusion of Theorem 2.3:

1. **Clopen subgroupoid hypothesis (matching `[DGNRW, Lemma 3.8]`)**: If $H \subseteq G$ is a clopen subgroupoid (`IsClopenSubgroupoid H`) and $\mathrm{supp}(a) \subseteq H$, then multiplying by the positive-definite Schur multiplier $\mathbf{1}_H$ fixes $a$ and maps $C_c(\Sigma; G)$ into $C_c(\Sigma|_H; H)$, yielding $a \in \overline{C_c(\Sigma|_H; H)}^{\|\cdot\|_r}$. Formalized as `Papers.arxiv_2412_05410.clopenSubgroupoid_openSupport_approx`.
2. **Compactness of the open support (or compactness of $G$)**: If $U = \mathrm{supp}(a)$ is compact (for example, if $U$ is closed and $G$ is compact), then $j(a)$ itself belongs to $C_c(\Sigma|_U; U)$ and satisfies $\Pi(j(a)) = a$, so $a \in C_c(\Sigma|_U; U) \subseteq \overline{C_c(\Sigma|_U; U)}^{\|\cdot\|_r}$. Formalized as `Papers.arxiv_2412_05410.compact_openSupport_approx` and `Papers.arxiv_2412_05410.closed_openSupport_approx_of_compactSpace`.

---

### 2. Proposition 4.4 `(ii) => (i)` and Corollary 4.5 (`⇐`) (Section 4, `main.tex` lines 880–894)

#### Statements in `arXiv:2412.05410v1`

In Section 4, Proposition 4.4 (`main.tex` lines 880–889) and Corollary 4.5 (`main.tex` lines 891–894) state:

> **Proposition 4.4.** Let $G$ be an étale locally compact Hausdorff groupoid. Consider the following properties:
> (i) there is a non-zero locally proper negative type function on $G$;
> (ii) $G$ has the sequential Haagerup property.
> Then (i) implies (ii). Further, if $G$ is $\sigma$-compact then (i) and (ii) are equivalent.
>
> **Corollary 4.5.** Let $G$ be an étale locally compact second-countable Hausdorff groupoid. Then $G$ admits a non-zero locally proper negative type function if and only if $G$ has the sequential Haagerup property.

#### Inaccuracy and Counterexample

In condition (i), every locally proper negative type function $\psi \colon G \to \mathbb{R}$ is required to be normalized ($\psi|_{G^{(0)}} = 0$). Whenever $G = G^{(0)}$ consists solely of units, the normalization condition forces $\psi = 0$ identically, so no *non-zero* locally proper negative type function exists on $G$. Nevertheless, $G = G^{(0)}$ can still satisfy all topological hypotheses and the sequential Haagerup property (ii).

Specifically, let $G = \mathrm{SingleObj}(\mathrm{Unit})$ be the one-object trivial groupoid ($G = G^{(0)} = \{\ast\}$). Then:

1. $G$ is locally compact, Hausdorff, second-countable, $\sigma$-compact, and étale.
2. The zero function $\psi = 0$ is continuous, normalized, symmetric, conditionally negative definite, and locally proper (since $G$ is compact, every closed subset of $G$ is compact), and its constant sequence $k_n = e^{-\psi/(n+1)} \equiv 1$ witnesses the sequential Haagerup property for $G$.
3. Yet every normalized function $\psi \colon G \to \mathbb{R}$ satisfies $\psi = 0$, so $G$ admits no non-zero locally proper negative type function.

(Notice the same edge case when $G = G^{(0)}$ arises in passing from the sequential Haagerup property to a non-zero $\psi$ in the "In particular" remark of Theorem 4.8 at `main.tex` lines 980–981, though dropping "non-zero" leaves Theorem 4.8 valid for all second-countable Haagerup groupoids.)

This counterexample is formalized in `Papers/arxiv_2412_05410/HaagerupSupport.lean` as:

- `Papers.arxiv_2412_05410.singleObj_unit_sequentialHaagerup_and_no_ne_zero_locallyProperNegativeType`

#### Sharp Repairs Formalized

Either of the following adjustments restores the equivalence:

1. **Non-triviality assumption $G^{(0)} \neq G$**: Assuming $G^{(0)} \neq G$ (`Set.range gunit ≠ Set.univ`), adding the clopen complement indicator $1 - \mathbf{1}_{G^{(0)}}$ to any locally proper negative type function produces a non-zero locally proper negative type function, restoring `(i) ↔ (ii)` in both the $\sigma$-compact and second-countable regimes (`Papers.arxiv_2412_05410.sequentialHaagerup_iff_exists_ne_zero_locallyProperNegativeType` and `Papers.arxiv_2412_05410.secondCountable_sequentialHaagerup_iff_exists_ne_zero_locallyProperNegativeType`), paired with the non-zero existential formulation of Theorem 4.8 (`Papers.arxiv_2412_05410.exists_locallyProperNegativeType_rapidDecay_openSupport_approx`).
2. **Omitting "non-zero" from condition (i)**: Without restricting to $G^{(0)} \neq G$, the Haagerup property (both directed-net and sequential) on $\sigma$-compact or second-countable groupoids is unconditionally equivalent to the existence of a locally proper negative type function (`Papers.arxiv_2412_05410.haagerup_iff_locallyProperNegativeType` and `Papers.arxiv_2412_05410.secondCountable_haagerup_iff_locallyProperNegativeType`), paired with the unconditional existential formulation of Theorem 4.8 (`Papers.arxiv_2412_05410.haagerup_rapidDecay_openSupport_approx`).

## Section-to-Module Map

| Paper Section | Results | Lean Module |
| :--- | :--- | :--- |
| Section 1, 2.1 (Theorems 2.2–2.3) | Question 1, Def 2.1, Thm 2.2, Thm 2.3 (repairs + counterexample) | [`FourierSupport.lean`](Papers/arxiv_2412_05410/FourierSupport.lean) |
| Section 2.1 (Diagram bottom row & expectation) | Conditional expectation $E$, $C_0(U) \to C_0(G^{(0)}) \to C_0(F)$ | [`UnitExpectation.lean`](Papers/arxiv_2412_05410/UnitExpectation.lean) |
| Section 2.1 (Invariant twist restrictions) | $\Sigma|_{G_V}$, $C_c$ extension and surjective restriction | [`TwistRestriction.lean`](Papers/arxiv_2412_05410/TwistRestriction.lean) |
| Section 2.1 (Diagram top sequence) | $C_r^*(\Sigma|_{G_U}; G_U) \to C_r^*(\Sigma; G) \to C_r^*(\Sigma|_{G_F}; G_F)$ | [`InvariantSequence.lean`](Papers/arxiv_2412_05410/InvariantSequence.lean) |
| Section 2.1 (Diagram & Example 2.4) | Commutative diagram, non-exactness, Example 2.4 ($G_{\mathrm{HLS}}(\mathbb{F}_2)$) | [`InvariantDiagram.lean`](Papers/arxiv_2412_05410/InvariantDiagram.lean) |
| Section 3.1 | Def 3.1, Lemma 3.2, Proposition 3.3 | [`TwoNormSupport.lean`](Papers/arxiv_2412_05410/TwoNormSupport.lean) |
| Section 3.2 | Defs 3.4, 3.5, 3.7; Proposition 3.8; Def 3.9, Theorem 3.10 | [`SchwartzSupport.lean`](Papers/arxiv_2412_05410/SchwartzSupport.lean) |
| Section 3.3 | Def 3.11, Prop 3.12, Thm 3.13, Thm 3.14, product permanence | [`MultiplierSupport.lean`](Papers/arxiv_2412_05410/MultiplierSupport.lean) |
| Section 4 | Defs 4.1–4.2, Prop 4.4, Cor 4.5, Lem 4.6, Thm 4.7, Thm 4.8, witnesses | [`HaagerupSupport.lean`](Papers/arxiv_2412_05410/HaagerupSupport.lean) |
| Root Export | Re-exports all 9 paper modules | [`Papers/arxiv_2412_05410.lean`](Papers/arxiv_2412_05410/) |
