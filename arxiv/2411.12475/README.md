# Connections Between Conjugation Quandles and Their Underlying Groups via Residual Finiteness and the Hopf Property

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mohamed Elhamdadi and Jan Kim, *Connections between conjugation quandles and their underlying groups via residual finiteness and the Hopf property* (`arXiv:2411.12475v2`, 2025-09-17 revision `250815_ConjugationQuandles__1_.tex`).

## Formalization Notes

All formal theorem, lemma, and claim statements in Mohamed Elhamdadi and Jan Kim, *Connections between conjugation quandles and their underlying groups via residual finiteness and the Hopf property* (`arXiv:2411.12475v2`, 2025-09-17 revision `250815_ConjugationQuandles__1_.tex`), hold mathematically as stated and are formalized without extra hypotheses.

During formalization of Section 4, we recorded two proof-step discrepancies in the intermediate endomorphism constructions used inside Cases 1 and 2 of the proof of Theorem 4.1. Both the intermediate non-residual-finiteness statement for the Dehn quandle $\mathcal{D}$ and Theorem 4.1 itself remain valid as stated.

---

### 1. Case 1 Endomorphism Construction in Proof of Theorem 4.1

- **Source location**: `250815_ConjugationQuandles__1_.tex`, Section 4, Proof of Theorem 4.1, Case 1, lines 344–348 (`arXiv:2411.12475v2`).
- **Source proof step**: For $m, n \in \mathbb{Z} \setminus \{0\}$ with $1 \neq \lvert m \rvert \neq \lvert n \rvert \neq 1$ and $\pi(m) \neq \pi(n)$, let $\mathcal{D} = \mathcal{D}(\{a, b, a^m\}^{\mathrm{BS}(m, n)})$ be the Dehn subquandle of $\mathrm{Conj}(\mathrm{BS}(m, n))$ with respect to $\{a, b, a^m\}$, where $\mathrm{BS}(m, n) = \langle a, b \mid b^{-1} a^m b = a^n \rangle$ and $x * y = y^{-1} x y$. Lines 344–348 state that the homomorphism $\phi$ from the free quandle on $\{a, b, a^m\}$ to $\mathcal{D}$ given by
  $$a \mapsto a^m, \qquad b \mapsto b, \qquad a^m \mapsto a$$
  induces a quandle endomorphism $\tilde{\phi}$ of $\mathcal{D}$.
- **Note**: Because $\mathcal{D}$ is not free on $\{a, b, a^m\}$, a map on $\{a, b, a^m\}$ descends to $\mathcal{D}$ only if it preserves all quandle relations satisfied in $\mathcal{D}$. In $\mathcal{D}$, since $a^m * b = b^{-1} a^m b = a^n$ commutes with $a$, one has the identity
  $$(a^m * b) * a = a^n * a = a^n = a^m * b.$$
  Any quandle endomorphism $\tilde{\phi} : \mathcal{D} \to \mathcal{D}$ satisfying $\tilde{\phi}(a) = a^m$, $\tilde{\phi}(b) = b$, and $\tilde{\phi}(a^m) = a$ would therefore satisfy $(a * b) * a^m = a * b$, meaning that $b^{-1} a b$ commutes with $a^m$ (equivalently, $b a^m b^{-1}$ commutes with $a$) in $\mathrm{BS}(m, n)$. For $(m, n) = (2, 3)$—which satisfies $2, 3 \in \mathbb{Z} \setminus \{0\}$, $1 \neq \lvert 2 \rvert \neq \lvert 3 \rvert \neq 1$, and $\pi(2) = \{2\} \neq \{3\} = \pi(3)$ (`Papers.arxiv_2411_12475.primeDivisors_two_ne_three`)—$b a^2 b^{-1}$ does not commute with $a$ in $\mathrm{BS}(2, 3)$ by Britton's Lemma since $3 \nmid 2$ and $\lvert 2 \rvert \neq 1$.
- **Lean counterexample**: `Papers.arxiv_2411_12475.not_exists_bsDehnQuandle_end_case1_two_three` in `Papers/arxiv_2411_12475/BaumslagSolitarQuandles.lean` proves that no quandle endomorphism of `BSDehnQuandle 2 3` satisfies $a \mapsto a^2$, $b \mapsto b$, and $a^2 \mapsto a$.
- **Amended proof of the target claim and Theorem 4.1**: `Papers.arxiv_2411_12475.not_isResiduallyFiniteQuandle_bsDehnQuandle` proves directly that `BSDehnQuandle m n` is not residually finite whenever $2 \le \lvert m \rvert$, $2 \le \lvert n \rvert$, and $\lvert m \rvert \neq \lvert n \rvert$, by showing that every surjective quandle homomorphism from `BSDehnQuandle m n` onto a finite quandle $P$ induces a group homomorphism $\mathrm{BS}(m, n) \to \mathrm{Perm}(P)$ intertwining conjugation on $\mathcal{D}$, and combining this with Meskin's residual-finiteness classification (`Papers.arxiv_2411_12475.baumslagSolitar_residuallyFinite_iff`) and triviality of the center of $\mathrm{BS}(m, n)$ (`Papers.arxiv_2411_12475.center_baumslagSolitar_eq_bot`). Theorem 4.1 (`Papers.arxiv_2411_12475.isResiduallyFiniteQuandle_conj_baumslagSolitar_iff`) then follows with its exact statement unchanged.

---

### 2. Case 2 Endomorphism Construction in Proof of Theorem 4.1

- **Source location**: `250815_ConjugationQuandles__1_.tex`, Section 4, Proof of Theorem 4.1, Case 2, lines 364–368 (`arXiv:2411.12475v2`).
- **Source proof step**: Under Case 2 ($n = \ell m$ for $\ell \in \mathbb{Z} \setminus \{0, \pm 1\}$, $m \in \mathbb{Z} \setminus \{0\}$, $\lvert m \rvert \neq 1$, and $\pi(m) = \pi(n)$), lines 364–368 state that the homomorphism $\phi$ from the free quandle on $\{a, b, a^m\}$ to $\mathcal{D} = \mathcal{D}(\{a, b, a^m\}^{\mathrm{BS}(m, n)})$ given by
  $$a \mapsto a, \qquad b \mapsto b, \qquad a^m \mapsto a^m * b$$
  induces a quandle endomorphism $\tilde{\phi}$ of $\mathcal{D}$. (On line 373, $a^m *^{-1} b$ is also written as $b a^{-m} b^{-1}$ rather than $b a^m b^{-1}$, though the inequality $a^{-1} b a^m b^{-1} a \neq b a^m b^{-1}$ holds by Britton's Lemma as formalized in `Papers.arxiv_2411_12475.case2_word_ne`.)
- **Note**: In $\mathcal{D}$, iterating right conjugation by $a$ (or $*^{-1}$ by $a$ when $m < 0$) $\lvert m \rvert$ times starting from $b$ expresses $b * a^m = a^{-m} b a^m$ purely as an iterated quandle word in $b$ and $a$. Consequently, any quandle endomorphism $\tilde{\phi} : \mathcal{D} \to \mathcal{D}$ fixing both $a$ and $b$ must also fix $b * a^m$:
  $$\tilde{\phi}(b * a^m) = b * a^m = a^{-m} b a^m.$$
  On the other hand, $\tilde{\phi}(a^m) = a^m * b = b^{-1} a^m b = a^n$ forces
  $$\tilde{\phi}(b * a^m) = \tilde{\phi}(b) * \tilde{\phi}(a^m) = b * a^n = a^{-n} b a^n,$$
  so $b^{-1} a^{n - m} b = a^{n - m}$ in $\mathrm{BS}(m, n)$. Raising both sides to the $m$-th power yields $a^{n(n - m)} = a^{m(n - m)}$; because $a$ has infinite order in $\mathrm{BS}(m, n)$ (`Papers.arxiv_2411_12475.injective_bsA_zpow`), this forces $(n - m)^2 = 0$, i.e., $\ell = 1$, contradicting $\ell \notin \{0, \pm 1\}$. In particular, $(m, n) = (2, 4)$ ($\ell = 2$, $\pi(2) = \pi(4) = \{2\}$ via `Papers.arxiv_2411_12475.primeDivisors_two_eq_four`) satisfies all standing and Case 2 hypotheses and admits no such endomorphism.
- **Lean counterexamples**: `Papers.arxiv_2411_12475.not_exists_bsDehnQuandle_end_case2` (for all $m \neq 0$ and $\ell \in \mathbb{Z} \setminus \{0, \pm 1\}$) and `Papers.arxiv_2411_12475.not_exists_bsDehnQuandle_end_case2_two_four` (at $(m, n) = (2, 4)$) in `Papers/arxiv_2411_12475/BaumslagSolitarQuandles.lean`.
- **Amended proof of the target claim and Theorem 4.1**: Covered uniformly by `Papers.arxiv_2411_12475.not_isResiduallyFiniteQuandle_bsDehnQuandle` and `Papers.arxiv_2411_12475.isResiduallyFiniteQuandle_conj_baumslagSolitar_iff`, proving non-residual finiteness of both $\mathcal{D}$ and $\mathrm{Conj}(\mathrm{BS}(m, n))$ for all $2 \le \lvert m \rvert, \lvert n \rvert$ with $\lvert m \rvert \neq \lvert n \rvert$.

## Source & Attribution

- **Title**: *Connections between conjugation quandles and their underlying groups via residual finiteness and the Hopf property*
- **Author(s)**: Mohamed Elhamdadi, Jan Kim
- **Copyright**: Copyright © 2025 Mohamed Elhamdadi, Jan Kim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.12475v2 (`arXiv:2411.12475v2`); arXiv math.GT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

Every definition, lemma, and theorem of `arXiv:2411.12475v2` (Sections 1–4), together with all cited group-theoretic and quandle-theoretic prerequisites—including Bardakov–Singh–Singh's theorems on residual finiteness and Hopficity of quandles, Dhanwani–Raundal–Singh's generation property for Dehn quandles, Britton's Lemma consequences via HNN extensions, and Meskin's residual-finiteness classification of Baumslag–Solitar groups—is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or external megatheorems. Questions 4.3 and 4.4 at the end of Section 4 are open problems posed by the authors rather than theorems assumed in the text.

Mathlib's `Quandle` class uses the left-action convention `x ◃ y` (so `x ◃ y = x * y * x⁻¹` on `Quandle.Conj G`), whereas the source preprint writes quandles on the right via $x * y = y^{-1} x y$ and $x *^{-1} y = y x y^{-1}$. In `QuandleHopfResidual.lean`, `rightAct x y = y ◃⁻¹ x` and `rightInvAct x y = y ◃ x` establish the exact algebraic correspondence and verify that `ShelfHom` (`Q₁ →◃ Q₂`) coincides with homomorphisms for the right-action convention. Likewise, `BaumslagSolitarResidual.lean` connects `BaumslagSolitar m n` ($\langle a, t \mid t a^m t^{-1} = a^n \rangle$) to the preprint's presentation $\langle a, b \mid b^{-1} a^m b = a^n \rangle$ via $b = t^{-1}$ (`bsA`, `bsB`, and the explicit presentation isomorphism `paperBSMulEquiv`).

## Section-to-Module Mapping

| Paper Section | Lean Module | Mathematical Content |
|:--- |:--- |:--- |
| Sections 1–2 | `Papers/arxiv_2411_12475/QuandleHopfResidual.lean` | Right-quandle axioms (Definition 2.1), conjugation quandles, Dehn subquandles $\mathcal{D}(X^G)$ and finite generation from group generators, residual finiteness (`IsResiduallyFiniteQuandle`), Hopficity (`IsHopfianQuandle`), finite generation (`IsFGQuandle`), subquandle permanence, residual finiteness of `Quandle.Conj G` from `Group.ResiduallyFinite G`, and Mal'cev's theorem for quandles. |
| Section 3 | `Papers/arxiv_2411_12475/QuandleHopfResidual.lean` | Descent of Hopficity from $\mathrm{Conj}(G)$ to $G$ (Lemma 3.1), non-Hopficity of $\mathrm{Conj}(G)$ for infinite cyclic groups $G = \langle a \rangle$ alongside Hopficity of $G$ (Theorem 3.2), and existence of infinitely generated residually finite non-Hopfian quandles. |
| Section 4 (Group prerequisites) | `Papers/arxiv_2411_12475/BaumslagSolitarResidual.lean` | Presentation bridge `paperBSMulEquiv`, HNN extension realization `baumslagSolitarEquivHNN` ($m, n \neq 0$), Britton's Lemma commutator and subgroup-embedding theorems (`divSubgroupHom_injective`), center triviality (`center_baumslagSolitar_eq_bot`), Meskin's residual-finiteness classification `baumslagSolitar_residuallyFinite_iff`, and prime-divisor non-Hopficity `not_isHopfian_baumslagSolitar_of_primeDivisors_ne`. |
| Section 4 (Theorem 4.1, Theorem 4.2) | `Papers/arxiv_2411_12475/BaumslagSolitarQuandles.lean` | Non-Hopficity of $\mathrm{Conj}(\mathrm{BS}(2, 3))$ and $\mathrm{Conj}(\mathrm{BS}(m, n))$ when $\lvert m \rvert \neq 1 \neq \lvert n \rvert$ and $\pi(m) \neq \pi(n)$, infinite generation of $\mathrm{Conj}(\mathrm{BS}(m, n))$ (Theorem 4.2), finite generation and non-residual finiteness of the Dehn subquandle $\mathcal{D}$ on $\{a, b, a^m\}$, complete residual-finiteness classification of $\mathrm{Conj}(\mathrm{BS}(m, n))$ for $m, n \neq 0$ (Theorem 4.1), proof-step counterexamples on $\mathcal{D}$, and five-regime non-vacuity checks. |
| Umbrella | `Papers/arxiv_2411_12475.lean` | Public re-export of all paper modules. |

## Headline Declarations (`namespace Papers.arxiv_2411_12475`)

- `group_isHopfian_of_isHopfianQuandle_conj`: if `Quandle.Conj G` is Hopfian, then the group `G` is Hopfian (Lemma 3.1).
- `not_isHopfianQuandle_conj_and_group_isHopfian_of_infinite_cyclic`: for any infinite cyclic group `G` generated by `a`, `Quandle.Conj G` is non-Hopfian while `G` is Hopfian (Theorem 3.2).
- `baumslagSolitar_residuallyFinite_iff`: for $m, n \neq 0$, `Group.ResiduallyFinite (BaumslagSolitar m n) ↔ |m| = 1 ∨ |n| = 1 ∨ |m| = |n|` (Meskin's theorem).
- `not_isFGQuandle_conj_baumslagSolitar` / `not_isFGQuandle_conj_paperBS`: the conjugation quandle $\mathrm{Conj}(\mathrm{BS}(m, n))$ is infinitely generated (Theorem 4.2).
- `isFGQuandle_bsDehnQuandle` and `not_isResiduallyFiniteQuandle_bsDehnQuandle`: the Dehn subquandle $\mathcal{D}$ of $\mathrm{BS}(m, n)$ with respect to $\{a, b, a^m\}$ is finitely generated, and is non-residually finite whenever $2 \le \lvert m \rvert, \lvert n \rvert$ and $\lvert m \rvert \neq \lvert n \rvert$.
- `isResiduallyFiniteQuandle_conj_baumslagSolitar_iff` / `isResiduallyFiniteQuandle_conj_paperBS_iff`: for $m, n \neq 0$, $\mathrm{Conj}(\mathrm{BS}(m, n))$ is residually finite if and only if $\lvert m \rvert = 1$, $\lvert n \rvert = 1$, or $\lvert m \rvert = \lvert n \rvert$ (Theorem 4.1).

## Source Notes

All theorem statements hold without modification. Two intermediate free-quandle endomorphism steps in Cases 1 and 2 of the proof of Theorem 4.1 do not descend to the Dehn subquandle $\mathcal{D}$ (`not_exists_bsDehnQuandle_end_case1_two_three`, `not_exists_bsDehnQuandle_end_case2`); see `## Formalization Notes` for details and the alternative finite-permutation-quotient proof formalized in `BaumslagSolitarQuandles.lean`.
