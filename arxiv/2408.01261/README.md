# Generic Dichotomy for Homomorphisms for $E_0^{\mathbb{N}}$ (`arXiv:2408.01261v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Assaf Shani, *Generic dichotomy for homomorphisms for $E_0^\mathbb{N}$*, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source: Assaf Shani, *"Generic dichotomy for homomorphisms for $E_0^\mathbb{N}$"*,
`arXiv:2408.01261v1` (`2024-08-02`, https://arxiv.org/abs/2408.01261;
`main.tex`; no separate version metadata file is present in the
staged source directory).

### 1. Section 3.1, Lemma 3.1 (`\label{lemma: permutations}`, `main.tex` line 254): $G_\delta$ hypothesis in the comeager specialization

#### Source statement (`arXiv:2408.01261v1`, `main.tex` lines 243–255)

For infinite sets $X$ and $Y$, let $G = (\bigoplus_{x \in X} \mathbb{Z}_2)^Y$ act coordinatewise on
$(2^X)^Y$ with the product topology (where $\bigoplus_{x \in X} \mathbb{Z}_2$ carries the discrete
topology), and let $\Gamma \le G$ be the subgroup of finitely supported sequences. Given a dense
open $D \subseteq (2^X)^Y$ and $\zeta \in (2^X)^Y$ such that
$D_{\gamma \cdot \zeta \restriction Y_0} \subseteq (2^X)^{Y \setminus Y_0}$ is nonempty for every
finite $Y_0 \subseteq Y$ and every $\gamma \in \Gamma$, the first part of Lemma 3.1 proves that
$\{g \in G : g \cdot \zeta \in D\}$ is dense open in $G$. Line 254 adds:

> *"In particular, if $D$ is assumed to be comeager, then we conclude that
> $\{g \in G : g \cdot \zeta \in D\}$ is comeager."*

#### Note

When $D \subseteq (2^X)^Y$ is an arbitrary comeager set (even a Borel $\boldsymbol{\Sigma}^0_3$
comeager set) rather than a dense $G_\delta$ set, nonemptiness — or even comeagerness — of every
finite-complement slice $D_{\gamma \cdot \zeta \restriction Y_0}$ in $(2^X)^{Y \setminus Y_0}$ is
not sufficient to ensure that $\{g \in G : g \cdot \zeta \in D\}$ is comeager (or even nonempty) in
$G$. Passing to a dense $G_\delta$ subset $D' = \bigcap_{n \in \mathbb{N}} O_n \subseteq D$ preserves
comeagerness of $D'$ in $(2^X)^Y$, but need not preserve nonemptiness of the lower-dimensional
slices $D'_{\gamma \cdot \zeta \restriction Y_0}$.

Specifically, let $X = \mathbb{N}$ and $Y = \mathbb{N}$ (both infinite), let
$\zeta = 0 \in (2^{\mathbb{N}})^{\mathbb{N}}$ be the constant zero configuration, and define
$$
D = \bigl\{ z \in (2^{\mathbb{N}})^{\mathbb{N}} :
  \exists N \in \mathbb{N},\; \forall y \ge N,\; z(y) \not\mathrel{E_0} 0 \bigr\}.
$$
1. $D$ is Borel and comeager in $(2^{\mathbb{N}})^{\mathbb{N}}$, since it contains the countable
   intersection $\bigcap_{y \in \mathbb{N}} \{z : z(y) \not\mathrel{E_0} 0\}$ of comeager $G_\delta$
   sets.
2. For every finite subset $Y_0 \subseteq \mathbb{N}$ and every $\gamma \in \Gamma$, choosing
   $N > \max Y_0$ shows that $D_{\gamma \cdot \zeta \restriction Y_0}$ contains
   $\{b \in (2^{\mathbb{N}})^{\mathbb{N} \setminus Y_0} : \forall y \notin Y_0,\; b(y) \not\mathrel{E_0} 0\}$,
   which is comeager (and hence nonempty) in $(2^{\mathbb{N}})^{\mathbb{N} \setminus Y_0}$.
3. However, for every $g \in G = (\bigoplus_{x \in \mathbb{N}} \mathbb{Z}_2)^{\mathbb{N}}$ and every
   $y \in \mathbb{N}$, $(g \cdot \zeta)(y) = g(y) \cdot 0$ has finite support and therefore satisfies
   $(g \cdot \zeta)(y) \mathrel{E_0} 0$. Consequently $\{g \in G : g \cdot \zeta \in D\} = \emptyset$,
   which is not comeager in the nonempty Polish Baire space $G$.

#### Formalized counterexample and amended statement

* **Counterexample** (`Papers/arxiv_2408_01261/Symmetries.lean`):
  `Papers.arxiv_2408_01261.exists_borel_mem_residual_forall_fiberSlice_mem_residual_smul_mem_empty`
  constructs the Borel comeager set $D \subseteq (2^{\mathbb{N}})^{\mathbb{N}}$ and $\zeta = 0$ on
  $X = \mathbb{N}$, $Y = \mathbb{N}$ in Lean under standard Lean axioms and proves that every
  finite-complement slice $D_{\gamma \cdot \zeta \restriction Y_0}$ ($\gamma \in \Gamma$) is
  comeager and nonempty while $\{g \in G : g \cdot \zeta \in D\} = \emptyset \notin \mathrm{residual}(G)$.
* **Amended statements** (`Papers/arxiv_2408_01261/Symmetries.lean`):
  `Papers.arxiv_2408_01261.mem_residual_smul_mem_of_isGδ`,
  `Papers.arxiv_2408_01261.mem_residual_smul_mem_of_isGδ_subset`,
  `Papers.arxiv_2408_01261.mem_residual_smul_mem_of_isGδ_forall_mem_residual`, and
  `Papers.arxiv_2408_01261.mem_residual_smul_mem_of_isGδ_subset_forall_mem_residual` prove that
  $\{g \in G : g \cdot \zeta \in D\}$ is comeager in $G$ whenever $D$ is $G_\delta$ (or contains a
  $G_\delta$ subset $D' \subseteq D$) whose finite-complement slices along $\Gamma \cdot \zeta$ are
  nonempty (in particular, comeager).
* **Impact on downstream results**: None. In the proofs of Theorem 3.2 (`\label{thm: main reformulated}`,
  lines 289–388) and Section 3.4 (`\label{subsec: E3 retains complexity}`, lines 393–398), shrinking
  the initial comeager set $C_k$ (resp. $C$) to a comeager $G_\delta$ subset $C'_k \subseteq C_k$
  (resp. $C' \subseteq C$) prior to defining $D_{k,m}$ (resp. $D_m$) ensures that the repaired
  $G_\delta$ hypothesis holds verbatim, so Theorems 1.1, 1.4, 2.1, 2.2, 3.2, and Section 3.4 hold in
  their stated generality without any additional assumptions.

## Source & Attribution

- **Title**: *Generic dichotomy for homomorphisms for $E_0^\mathbb{N}$*
- **Author(s)**: Assaf Shani
- **Copyright**: Copyright © 2024 Assaf Shani (retained under CC BY 4.0)
- **Source**: [https://arxiv.org/abs/2408.01261](https://arxiv.org/abs/2408.01261) (`arXiv:2408.01261v1`, `2024-08-02`, arXiv `math.LO`; `main.tex`; no separate version metadata file is present in the staged source directory)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2408_01261/*.lean`, `Papers/arxiv_2408_01261.lean`) and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint, translating its definitions, lemmas, constructions, and proofs into machine-checked Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers every definition, lemma, claim, theorem, and proof in `arXiv:2408.01261v1` (`main.tex`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with one statement clarification in Section 3.1 (`Lemma 3.1`, line 254) documented with a compiling Lean counterexample and repaired $G_\delta$ statements in `## Formalization Notes`:

- **Section 1 & Section 1.1 (`Theorem 1.1`, `Definitions 1.2–1.3`, `Theorem 1.4`)**:
  - Formalizes the main generic factorization dichotomy (`main_dichotomy`) for Borel homomorphisms $f \colon E_0^{\mathbb{N}} \to_B E$ into an arbitrary analytic equivalence relation $E$ on a Polish Borel space $Y$: either $E_0^{\mathbb{N}} \le_B E$, or every Borel homomorphism $f \colon E_0^{\mathbb{N}} \to_B E$ factors on a comeager set through some finite prefix projection $\pi_k \colon (2^{\mathbb{N}})^{\mathbb{N}} \to (2^{\mathbb{N}})^k$ via a Borel homomorphism $h \colon E_0^k \to_B E$ defined on a Borel comeager set (together with `main_dichotomy_global_hom`, which extends $h$ globally to $(2^{\mathbb{N}})^k$, and `main_dichotomy_reformulated_of_main_dichotomy`, recovering `Theorem 3.2` via the identity map).
  - Formalizes Clemens's relative primeness (`Setoid.IsPrimeTo`), primeness (`Setoid.IsPrimeBorel`), and regularity (`Setoid.IsRegularBorel`), and proves `Theorem 1.4` (`eZeroNat_dichotomy_prime_to`, `isPrimeBorel_eZeroNat`, `isRegularBorel_eZeroNat`): for every analytic equivalence relation $E$, either $E_0^{\mathbb{N}} \le_B E$ or $E_0^{\mathbb{N}}$ is prime to $E$; in particular $E_0^{\mathbb{N}}$ is prime and regular among Borel equivalence relations, resolving Clemens's Question 4.2.
- **Section 2 (`Theorems 2.1–2.2`, `Fact 2.3`)**:
  - Proves the $E_0$-respecting splitting lemma (`exists_borelHom_eZero_mem_of_not_eZero`, `Fact 2.3`) via stagewise coherent binary word extensions, derives the generic dichotomy for analytic extensions of $E_0$ (`eZero_dichotomy_of_extends`, `Theorem 2.2`) using Marczewski's theorem and generic ergodicity of $E_0$, establishes the pullback/comeager-class equivalence (`mem_residual_preimage_class_iff_exists_mem_residual_comap_class`), deduces the generic homomorphism dichotomy for $E_0$ (`homom_dichotomy_eZero`, `Theorem 2.1`), and proves analytic primeness, Borel primeness, and regularity of $E_0$ (`eZero_dichotomy_prime_to`, `isPrimeBorel_eZero`, `isRegularBorel_eZero`).
- **Section 3.1 (`Lemma 3.1`)**:
  - Proves the dense open Vaught-transform lemma (`isOpen_and_dense_smul_mem_of_isOpen`) for the coordinatewise action $(\bigoplus_{x \in X} \mathbb{Z}_2)^Y \curvearrowright (2^X)^Y$, proves the repaired $G_\delta$ comeager Vaught-transform theorems (`mem_residual_smul_mem_of_isGδ`, `mem_residual_smul_mem_of_isGδ_subset`, `mem_residual_smul_mem_of_isGδ_forall_mem_residual`), and constructs a Borel comeager counterexample on $X = \mathbb{N}, Y = \mathbb{N}$ showing why the $G_\delta$ hypothesis is necessary (`exists_borel_mem_residual_forall_fiberSlice_mem_residual_smul_mem_empty`).
- **Section 3.2 & Section 3.3 (`Theorem 3.2`, `Lemma 3.3`, `Remark 3.4`, `Claim 3.5`, `Claim 3.6`)**:
  - Proves the generic $E$-inequivalence lemma (`exists_mem_residual_triple_not_rel`, `Lemma 3.3`) via Kuratowski–Ulam and generic ergodicity of the finite-support bit-flip group, constructs the stagewise coherent sequence of continuous Borel homomorphisms $\alpha_n$ and $f(x)(n) = \alpha_n(x \restriction (n+1))$ (`exists_borelHom_eZeroNat_of_mem_residual_stageTuple`, `Remark 3.4`, `Claim 3.5`), proves `Claim 3.6` and the resulting continuous Borel reduction (`exists_borelReduction_eZeroNat_of_not_eventually_eZeroFin`), and deduces `Theorem 3.2` (`main_dichotomy_reformulated`).
- **Section 3.4 (`Complexity on comeager sets`)**:
  - Proves `borelReducible_eZeroNat_subtype_of_mem_residual`: for every comeager set $C \subseteq (2^{\mathbb{N}})^{\mathbb{N}}$, $E_0^{\mathbb{N}} \le_B E_0^{\mathbb{N}} \restriction C$, using the stagewise construction and Kechris's Category Uniformization Theorem (`Descriptive.exists_measurable_selector_of_forall_mem_residual`).
- **Non-vacuity witnesses**:
  - Includes concrete witnesses verifying that both branches of the dichotomies are inhabited on intended-domain Polish spaces (`Descriptive.eZeroNat`, `TauCeti.eZero`, `Descriptive.eZeroFin 2`, `⊥ : Setoid ℝ`, and a two-class Borel relation extending $E_0$).

## Section-to-Module Map

| Source section | Lean module | Key declarations |
|:--- |:--- |:--- |
| §2 Generic dichotomy for homomorphisms for $E_0$ (`Theorems 2.1–2.2`, `Fact 2.3`) | `Papers/arxiv_2408_01261/EZeroDichotomy.lean` | `exists_borelHom_eZero_mem_of_not_eZero`, `mem_residual_preimage_class_iff_exists_mem_residual_comap_class`, `eZero_dichotomy_of_extends`, `homom_dichotomy_eZero`, `homom_dichotomy_eZero_comap`, `borelReducible_eZero_subtype_of_mem_residual`, `eZero_dichotomy_prime_to`, `isPrimeBorel_eZero`, `isRegularBorel_eZero` |
| §3.1 Symmetries of $E_0^{\mathbb{N}}$ (`Lemma 3.1`) | `Papers/arxiv_2408_01261/Symmetries.lean` | `restrictOn`, `restrictCompl`, `spliceOn`, `spliceHomeomorph`, `fiberSlice`, `isOpen_and_dense_smul_mem_of_isOpen`, `mem_residual_smul_mem_of_isGδ`, `mem_residual_smul_mem_of_isGδ_forall_mem_residual`, `exists_borel_mem_residual_forall_fiberSlice_mem_residual_smul_mem_empty` |
| §3.3 Inductive tree construction (`Remark 3.4`, `Claim 3.5`) | `Papers/arxiv_2408_01261/StageConstruction.lean` | `transposeCantor`, `evalStageTuple`, `projStageTuple`, `exists_borelHom_eZeroNat_of_mem_residual_stageTuple` |
| §3.2–3.3 Reformulation, `Lemma 3.3`, `Claim 3.6`, `Theorem 3.2` | `Papers/arxiv_2408_01261/Reformulation.lean` | `splitAt`, `splitAtHomeomorph`, `TripleIndex`, `tripleToPair`, `exists_mem_residual_triple_not_rel`, `exists_borelReduction_eZeroNat_of_not_eventually_eZeroFin`, `main_dichotomy_reformulated` |
| §1 `Theorems 1.1 & 1.4`, §3.4 Complexity on comeager sets | `Papers/arxiv_2408_01261/MainDichotomy.lean` | `borelReducible_eZeroNat_subtype_of_mem_residual`, `main_dichotomy`, `main_dichotomy_global_hom`, `main_dichotomy_reformulated_of_main_dichotomy`, `eZeroNat_dichotomy_prime_to`, `isPrimeBorel_eZeroNat`, `isRegularBorel_eZeroNat` |
| Umbrella export | `Papers/arxiv_2408_01261.lean` | Re-exports all five modules under `Papers.arxiv_2408_01261` |
