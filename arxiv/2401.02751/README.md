# A Convenient Category to Study Asymptotic Primes and Related Questions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tony J. Puthenpurakal's paper studying Puthenpurakal's category $\mathcal{A}(\mathcal{R})$, Auslander–Hartshorne coherent functors, an analogue of Amao's theorem, and asymptotic stability of associated primes, Hilbert–Samuel lengths, and grades for graded quotients $N_n / M_n$.

## Formalization Notes

All theorem, proposition, lemma, and corollary statements in Tony J. Puthenpurakal, *"A convenient category to study asymptotic primes and related questions"* (*Journal of Pure and Applied Algebra* 2025, DOI: https://doi.org/10.1016/j.jpaa.2025.108071, `arXiv:2401.02751v1`) hold as stated and are formalized in full generality under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

During the line-by-line formalization of Section 6, two intermediate proof-step discrepancies were identified. Neither affects the validity of Theorem 1.1 / Theorem 6.1 or the concluding Corollary; both intermediate claims are documented below together with machine-checked counterexamples in `Papers/arxiv-2401.02751/WitnessesAndErrata.lean` and the repaired proof arguments in `Papers/arxiv-2401.02751/MainTheorem.lean`.

---

### 1. Section 6, Proof of Theorem 6.1(2) (`main.tex` line 625): Irrelevant Torsion of Quotients in $\mathcal{A}(\mathcal{R})(1)$

### Source statement in proof
In the proof of Theorem 6.1(2) (`main.tex` lines 621–626), for an object $X = N / M \in \mathcal{A}(\mathcal{R})(1)$ with $M \in \operatorname{gmod}(\mathcal{R})$ and $N \in \operatorname{gmod}(\mathcal{S})$, after noting $H^0_{\mathcal{R}_+}(M)_n = 0$ and $H^0_{\mathcal{R}_+}(M)_{n-1} = 0$ for $n \gg 0$, line 625 writes:
> "It follows that $H^0_{\mathcal{R}_+}(X)_n = H^0_{\mathcal{R}_+}(\mathcal{S})_n$ for $n \gg 0$."

### Analysis and counterexample
First, $N \in \operatorname{gmod}(\mathcal{S})$ need not equal $\mathcal{S}$ itself; second, even comparing $H^0_{\mathcal{R}_+}(N)_n$ against $H^0_{\mathcal{R}_+}(\mathcal{S})_n$, an $\mathcal{S}$-finitely generated quotient $N$ can carry nonzero $\mathcal{R}_+$-torsion in arbitrarily high degrees even when $\mathcal{S}$ is an integral domain with $H^0_{\mathcal{R}_+}(\mathcal{S}) = 0$.

Specifically, take $A = \mathbb{Q}$, $\mathcal{R} = \mathbb{Q}[X_0]$, $\mathcal{S} = \mathbb{Q}[X_0, X_1]$ (with the standard grading and natural inclusion $\mathcal{R} \hookrightarrow \mathcal{S}$), $M = 0 \in \operatorname{gmod}(\mathcal{R})$, and $N = \mathcal{S} / (X_0) \in \operatorname{gmod}(\mathcal{S})$. Then $X = N / M \cong N \in \mathcal{A}(\mathcal{R})(1)$, and for every $n \ge 0$:
- $X_1^n \bmod (X_0) \in N_n$ is nonzero and annihilated by $\mathcal{R}_+ = (X_0)$, so $H^0_{\mathcal{R}_+}(X)_n \cong \mathbb{Q} \neq 0$;
- meanwhile $\mathcal{S} = \mathbb{Q}[X_0, X_1]$ is a domain with $X_0 \neq 0$, so $H^0_{\mathcal{R}_+}(\mathcal{S})_n = 0$.

This counterexample is formalized under standard Lean axioms as `Papers.arxiv_2401_02751.erratum_sec6_line625_irrelevantTorsion_ne` in `Papers/arxiv-2401.02751/WitnessesAndErrata.lean`.

### Proof of Theorem 6.1(2) in `MainTheorem.lean`
Theorem 6.1(2) (`Papers.arxiv_2401_02751.InCatA.hasStableAss`) holds unconditionally for all $X \in \mathcal{A}(\mathcal{R})$:
1. By Theorem 5.1(1) (`InCatA1.associatedPrimes_finite`) and Proposition 6.2 (`associatedPrimes_restrictScalars_finite`), $\operatorname{Ass}_A(X) = \bigcup_{n \in \mathbb{Z}} \operatorname{Ass}_A(X_n)$ is finite (`InCatA.associatedPrimes_finite`).
2. For each prime $P \in \operatorname{Ass}_A(X)$, localizing $X$ at $P$ preserves membership in $\mathcal{A}(\mathcal{R}_P)$ (`inCatA_localized` in `LocalizeCatA.lean`). Over the Noetherian local ring $(A_P, \mathfrak{m}_P)$ with residue field $k(P) = A_P / \mathfrak{m}_P$, the representable functor $F_P = \operatorname{Hom}_{A_P}(k(P), -)$ is coherent (`CoherentFunctors.lean`), so $W = F_P(X_P) \in \mathcal{A}(\mathcal{R}_P)$ by Theorem 3.3 (`inCatA_applyGradedFunctor`).
3. Every piece $W_n \cong \operatorname{Hom}_{A_P}(k(P), (X_n)_P)$ is annihilated by $\mathfrak{m}_P$ and finitely generated over $A_P$, hence has finite length over $A_P$. By Theorem 6.1(3) (`InCatA.hilbertPoly_of_finiteLength`), $n \mapsto \ell_{A_P}(W_n)$ is of polynomial type; a rational polynomial is either identically zero or has only finitely many roots, so $W_n \neq 0$ (equivalently $P \in \operatorname{Ass}_A(X_n)$) has constant truth value for $n \gg 0$. Taking the maximum threshold over the finite set $\operatorname{Ass}_A(X)$ yields $\operatorname{Ass}_A(X_n)$ constant for $n \gg 0$.

---

### 2. Section 6, Proof of Theorem 6.1(5) (`main.tex` line 651): Off-by-One Generator Bound on Grade

### Source statement in proof
In the proof of Theorem 6.1(5) (`main.tex` lines 649–656), for an ideal $J = (a_1, \ldots, a_m)$ of $A$, line 650 notes that $\operatorname{grade}(J, E) < \infty$ implies $\operatorname{grade}(J, E) \le m$ (Bruns–Herzog Proposition 1.2.10(d) / Corollary 1.6.19). Immediately afterward, line 651 writes:
> "Suppose $\operatorname{grade}(J, X_n) = r < \infty$ for $n \ge s$. Notice $r \le m - 1$."

and inspects the coherent functors $\operatorname{Ext}^i_A(A/J, -)$ only for $0 \le i \le m - 1$.

### Analysis and counterexample
When $J = (a_1, \ldots, a_m)$ is generated by an $E$-regular sequence of length $m$ with $J E \neq E$, one has $\operatorname{grade}(J, E) = m > m - 1$. Specifically, take $A = \mathbb{Q}[T]$, $s = \{T\}$ ($m = 1$), $J = (T)$, $\mathcal{R} = A[X_0]$, and $X = \mathcal{R} \in \mathcal{A}(\mathcal{R})$. For every $n \ge 0$, $X_n \cong A$ as an $A$-module, $J X_n = (T) \neq A$, and $T$ is $A$-regular, so
$$\operatorname{grade}(J, X_n) = 1 > 0 = m - 1.$$

This counterexample is formalized under standard Lean axioms as `Papers.arxiv_2401_02751.erratum_sec6_line651_depth_eq_num_generators` in `Papers/arxiv-2401.02751/WitnessesAndErrata.lean`.

### Proof of Theorem 6.1(5) in `MainTheorem.lean`
We prove the sharp generator bound $\operatorname{grade}(J, E) \le |s|$ whenever $J = \operatorname{span}(s)$ and $J E \neq E$ (`Papers.arxiv_2401_02751.ideal_depth_le_card_generators`) via Krull's Height Theorem in $A / \operatorname{Ann}_A(E)$, and then stabilize the coherent functors $\operatorname{Ext}^i_A(A/J, X_n)$ across the full range $0 \le i \le m = |s|$ (`Fin (m + 1)`), proving Theorem 6.1(5) (`Papers.arxiv_2401_02751.InCatA.eventually_const_depth`) in full generality.

## Source & Attribution

- **Title**: A convenient category to study asymptotic primes and related questions
- **Author(s)**: Tony J. Puthenpurakal
- **Copyright**: Copyright (c) 2025 Tony J. Puthenpurakal (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2401.02751 (`arXiv:2401.02751v1`) (Journal of Pure and Applied Algebra; DOI: https://doi.org/10.1016/j.jpaa.2025.108071)
- **Source Paper License**: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/; full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided without warranties of any kind (Section 5 of CC BY 4.0; https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying [Formalization Notes](#formalization-notes) are an AI-generated formalization adapted from the source e-print; mathematical statements and proofs were translated and formalized in Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Let $A$ be a Noetherian commutative ring and let $\mathcal{R} = \bigoplus_{n \ge 0} \mathcal{R}_n$ be a standard $\mathbb{N}$-graded $A$-algebra with $\mathcal{R}_0 = A$. Motivated by Brodmann's theorem on the stability of $\operatorname{Ass}_A(N/I^n M)$ and Katz–West's theorem on inclusions of finitely generated Rees modules over standard graded extensions $\mathcal{R} \subseteq \mathcal{S}$ with $\mathcal{S}_0 = A$, Puthenpurakal introduces a category $\mathcal{A}(\mathcal{R}) = \mathcal{A}(\mathcal{R})(2)$ of $\mathbb{Z}$-graded $\mathcal{R}$-modules built in two stages:

1. $\mathcal{A}(\mathcal{R})(0) = \operatorname{gmod}(\mathcal{R})$, the category of finitely generated $\mathbb{Z}$-graded $\mathcal{R}$-modules;
2. $\mathcal{A}(\mathcal{R})(1)$, the graded $\mathcal{R}$-modules isomorphic to $N / M$ where $\mathcal{R} \subseteq \mathcal{S}$ is an inclusion of standard graded $A$-algebras with $\mathcal{S}_0 = A$, $M \in \operatorname{gmod}(\mathcal{R})$, and $N \in \operatorname{gmod}(\mathcal{S})$;
3. $\mathcal{A}(\mathcal{R}) = \mathcal{A}(\mathcal{R})(2)$, the graded $\mathcal{R}$-modules $X$ fitting into a graded short exact sequence $0 \to Y \to X \to D \to 0$ with $Y \in \mathcal{A}(\mathcal{R})(1)$ and $D \in \operatorname{gmod}(\mathcal{R})$.

Every definition, lemma, proposition, theorem, and corollary across Sections 1–6 of the paper is formalized in `namespace Papers.arxiv_2401_02751` under standard Lean axioms, together with concrete intended-domain non-vacuity witnesses and machine-checked counterexamples for two intermediate proof-step discrepancies in Section 6 (documented in `## Formalization Notes`).

### TeX-to-Lean Correspondence Table

| Paper Item | Description | Module | Lean Declaration(s) |
|:--- |:--- |:--- |:--- |
| Section 1 | Standard $\mathbb{N}$-graded algebras, $\operatorname{gmod}(\mathcal{R})$, $\mathcal{A}(\mathcal{R})(1)$, $\mathcal{A}(\mathcal{R})(2) = \mathcal{A}(\mathcal{R})$, ${}^*\!\operatorname{Mod}_f(\mathcal{R})$ | `Defs.lean`, `CategoryA.lean` | `IsStandardGraded`, `InGMod`, `InCatA1`, `InCatA2`, `InCatA`, `InLModF`, `InGMod.inCatA1`, `InCatA1.inCatA` |
| Lemma 2.1 | Extension stability: $0 \to Y \to Z \to D \to 0$ with $Y \in \mathcal{A}(\mathcal{R})$ and $D \in \operatorname{gmod}(\mathcal{R})$ implies $Z \in \mathcal{A}(\mathcal{R})$ | `CategoryA.lean` | `inCatA_of_shortExact_gmod` |
| Proposition 2.2 | Quotient stability: $0 \to D \to Y \to Z \to 0$ with $D \in \operatorname{gmod}(\mathcal{R})$ and $Y \in \mathcal{A}(\mathcal{R})(1)$ (resp. $\mathcal{A}(\mathcal{R})$) implies $Z \in \mathcal{A}(\mathcal{R})(1)$ (resp. $\mathcal{A}(\mathcal{R})$) | `CategoryA.lean` | `inCatA1_quotient_gmod`, `inCatA_quotient_gmod` |
| Definition 3.1, Remark 3.2, Theorem 3.3, Proposition 3.4 | Covariant coherent functors on $\operatorname{mod}(A)$: representable presentations, closure under kernels, cokernels, extensions, and compositions | `CoherentFunctors.lean` | `IsRepresentableFunctor`, `IsCoherentFunctor`, `isCoherentFunctor_of_exact_cokernel`, `isCoherentFunctor_of_exact_kernel`, `isCoherentFunctor_of_shortExact`, `IsCoherentFunctor.comp` |
| Theorem 1.1(1) / 6.1(1) | Every $X \in \mathcal{A}(\mathcal{R})$ lies in ${}^*\!\operatorname{Mod}_f(\mathcal{R})$ ($X_i \in \operatorname{mod}(A)$ and $X_i = 0$ for $i \ll 0$) | `CoherentFunctors.lean` | `InCatA1.inLModF`, `InCatA.inLModF` |
| Theorem 3.3 / 1.1(4) / 6.1(4) | If $X \in \mathcal{A}(\mathcal{R})$ and $F$ is coherent on $\operatorname{mod}(A)$, then $F(X) = \bigoplus_{n \in \mathbb{Z}} F(X_n) \in \mathcal{A}(\mathcal{R})$ | `CoherentStability.lean` | `applyGradedFunctorGrade`, `inCatA_applyGradedFunctor` |
| Section 1 / Section 6 functor instances | Coherence of $(-) \otimes_A A/J \cong (-) / J(-)$ and $\operatorname{Ext}^i_A(N, -)$ on $\operatorname{mod}(A)$ | `CoherentExamples.lean` | `modIdealFGFunctor`, `isCoherentFunctor_modIdealFGFunctor`, `extFGFunctor`, `isCoherentFunctor_extFGFunctor` |
| Proposition 4.1 | Irrelevant torsion $H^0_{\mathcal{R}_+}(X)$ and quasi-finiteness of $X / H^0_{\mathcal{R}_+}(X)$ for $X \in {}^*\!\operatorname{Mod}_f(\mathcal{R})$ | `QuasiFinite.lean` | `irrelevantTorsion`, `IsQuasiFinite`, `InGMod.isQuasiFinite`, `irrelevantTorsion_quotient_irrelevantTorsion_eq_bot`, `InLModF.isQuasiFinite_quotient_irrelevantTorsion` |
| Proposition 4.2 | Eventual monotonicity $\operatorname{Ass}_A(X_n) \subseteq \operatorname{Ass}_A(X_{n+1})$ for $n \gg 0$ when $X$ is quasi-finite | `QuasiFinite.lean` | `associatedPrimes_mono_eventually_of_isQuasiFinite` |
| Proposition 4.3 | Associated primes of graded modules and torsion-quotient exactness | `QuasiFinite.lean` | `associatedPrimes_graded_eq_iUnion`, `associatedPrimes_eq_union_irrelevantTorsion`, `exists_mem_associatedPrimes_add_of_mem_quotient_irrelevantTorsion` |
| Theorem 4.4 | Stability criterion for $\operatorname{Ass}_A(X_n)$ from finiteness of $\operatorname{Ass}_A(X)$ and stability of $\operatorname{Ass}_A(H^0_{\mathcal{R}_+}(X)_n)$ | `QuasiFinite.lean` | `HasStableAss`, `hasStableAss_of_finite_of_irrelevantTorsion_stable` |
| Section 5 background (Bruns–Herzog 4.1.3 & 4.5.6) | Polynomial-type sequences, Hilbert–Serre polynomial theorem, extended Rees and associated graded Krull dimension over local bases | `PolynomialType.lean`, `HilbertSerre.lean`, `ExtendedRees.lean`, `ExtendedReesDim.lean`, `GradedKrullDim.lean`, `AssociatedGradedDim.lean`, `LocalHilbertSerre.lean` | `IsPolynomialType`, `IsPolynomialTypeOfDimBound`, `hilbertPoly_gradedModule_of_artinian`, `ringKrullDim_extendedRees_le_succ`, `ringKrullDim_eq_height_gradedMaximal`, `ringKrullDim_associatedGraded_eq`, `hilbertPoly_inGMod_of_finiteLength` |
| Construction 5.2 & Theorem 5.1 | Trivial extension ring $D = S \ltimes N$, graded Rees embedding, finiteness of $\operatorname{Ass}_A(X)$, and polynomial type of $n \mapsto \ell_A(X_n)$ of degree $\le \dim S + \dim A - 1$ for $X \in \mathcal{A}(\mathcal{R})(1)$ | `AmaoTrivialExt.lean`, `AmaoAnalogue.lean` | `InCatA1.associatedPrimes_finite`, `InCatA1.hilbertPoly_of_finiteLength` |
| Proposition 6.2 | Matsumura Exercise 6.7: $\operatorname{Ass}_R(M) = f^{-1}(\operatorname{Ass}_S(M))$ and finiteness under restriction of scalars | `AssociatedPrimesRestrict.lean` | `associatedPrimes_restrictScalars_eq_image`, `associatedPrimes_restrictScalars_finite` |
| Section 6 localization | Localization of standard graded algebras and stability of $\operatorname{gmod}(\mathcal{R})$, $\mathcal{A}(\mathcal{R})(1)$, and $\mathcal{A}(\mathcal{R})$ under $S_0^{-1}(-)$ | `LocalizeCatA.lean` | `isStandardGraded_locAlgGrade`, `inGMod_localized`, `inCatA1_localized`, `inCatA_localized` |
| Theorem 1.1 / Theorem 6.1 | Five-part main theorem on $\mathcal{A}(\mathcal{R})$: ${}^*\!\operatorname{Mod}_f(\mathcal{R})$ membership, asymptotic stability of $\operatorname{Ass}_A(X_n)$, Hilbert polynomial of finite-length pieces, stability under coherent functors, and eventual constancy of $\operatorname{grade}(J, X_n)$ | `MainTheorem.lean` | `InCatA.associatedPrimes_finite`, `InCatA.hilbertPoly_of_finiteLength`, `InCatA.hasStableAss`, `ideal_depth_le_card_generators`, `InCatA.eventually_const_depth`, `main_theorem_catA` |
| Section 6 Corollary (Questions 1.1(1)–(3)) | Affirmative resolution of Questions 1.1(1)–(3) for $F(N_n / M_n)$ over any coherent functor $F$ | `MainTheorem.lean` | `corollary_coherent_quotient_asymptotics` |
| Witnesses & Formalization notes | Non-vacuity witness $\mathbb{Q}[X_0, X_1] / \mathbb{Q}[X_0] \in \mathcal{A}(\mathbb{Q}[X_0]) \setminus \operatorname{gmod}(\mathbb{Q}[X_0])$ and counterexamples for two Section 6 intermediate proof steps | `WitnessesAndErrata.lean` | `witness_catA_strict_inclusion`, `erratum_sec6_line625_irrelevantTorsion_ne`, `erratum_sec6_line651_depth_eq_num_generators` |

## Module Layout

- `Papers/arxiv-2401.02751.lean` — Root umbrella module re-exporting all 19 submodules.
- `Papers/arxiv-2401.02751/Defs.lean` — Core definitions of standard graded algebras, graded modules, and the categories $\operatorname{gmod}(\mathcal{R})$, $\mathcal{A}(\mathcal{R})(1)$, $\mathcal{A}(\mathcal{R})(2) = \mathcal{A}(\mathcal{R})$, and ${}^*\!\operatorname{Mod}_f(\mathcal{R})$.
- `Papers/arxiv-2401.02751/CategoryA.lean` — Structural properties of standard graded algebras and Section 2 closure results (Lemma 2.1, Proposition 2.2).
- `Papers/arxiv-2401.02751/CoherentFunctors.lean` — Auslander–Hartshorne coherent functors on $\operatorname{mod}(A)$ and abelian subcategory closure (Section 3).
- `Papers/arxiv-2401.02751/CoherentStability.lean` — Degree-wise functor application on graded modules and proof of Theorem 3.3 (`F(X) \in \mathcal{A}(\mathcal{R})`).
- `Papers/arxiv-2401.02751/CoherentExamples.lean` — Coherence of quotient functors $(-) / J(-)$ and derived functors $\operatorname{Ext}^i_A(N, -)$.
- `Papers/arxiv-2401.02751/QuasiFinite.lean` — Irrelevant torsion $H^0_{\mathcal{R}_+}(X)$, quasi-finite modules, Propositions 4.1, 4.2, 4.3, and Theorem 4.4.
- `Papers/arxiv-2401.02751/PolynomialType.lean` — Sequences of polynomial type and discrete antidifferentiation.
- `Papers/arxiv-2401.02751/HilbertSerre.lean` — Hilbert–Serre polynomial theorem over Artinian local base rings.
- `Papers/arxiv-2401.02751/ExtendedRees.lean` — Extended Rees algebra $R[It, t^{-1}]$ and quotient isomorphism with $\operatorname{gr}_I(R)$.
- `Papers/arxiv-2401.02751/ExtendedReesDim.lean` — Krull dimension bound $\dim R[It, t^{-1}] \le \dim R + 1$.
- `Papers/arxiv-2401.02751/GradedKrullDim.lean` — Equality of graded Krull dimension and height of the homogeneous maximal ideal over a local base.
- `Papers/arxiv-2401.02751/AssociatedGradedDim.lean` — Equality $\dim \operatorname{gr}_I(A) = \dim A$ for proper ideals in a Noetherian local ring.
- `Papers/arxiv-2401.02751/LocalHilbertSerre.lean` — Hilbert–Serre polynomial theorem for graded modules with finite-length pieces over a Noetherian local ring.
- `Papers/arxiv-2401.02751/AmaoTrivialExt.lean` — Trivial extension construction $D = S \ltimes N$ (Construction 5.2 Steps 1–3).
- `Papers/arxiv-2401.02751/AmaoAnalogue.lean` — Associated graded quotient reduction and proof of Theorem 5.1 (Analogue of Amao's Theorem).
- `Papers/arxiv-2401.02751/AssociatedPrimesRestrict.lean` — Restriction of scalars for associated primes (Proposition 6.2).
- `Papers/arxiv-2401.02751/LocalizeCatA.lean` — Localization stability of standard graded algebras and $\mathcal{A}(\mathcal{R})$.
- `Papers/arxiv-2401.02751/MainTheorem.lean` — Proof of Theorem 1.1 / Theorem 6.1 and the Section 6 Corollary.
- `Papers/arxiv-2401.02751/WitnessesAndErrata.lean` — Non-vacuity witness and Section 6 proof-step counterexamples.
