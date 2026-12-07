# Further Notes on Tightness (`arXiv:2411.12410`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Further Notes on Tightness* by Nasief Khlaif and Mohammad Saleh (`arXiv:2411.12410`).

## Formalization Notes

- **Paper**: Nasief Khlaif and Mohammad Saleh, *Further Notes on Tightness*, `arXiv:2411.12410`
  (`paper.tex`, 466 lines; right unital modules over an associative
  unital ring $R$).

Below we record only mathematical discrepancies where a compiled claim in `paper.tex` (`arXiv:2411.12410`) does not hold as stated under the paper's standing assumptions, together with the formal counterexample proved under standard Lean axioms and the sharp amended statement proved in `Papers/arxiv_2411_12410/`.

---

### 1. Infinite-Goldie-Dimension Failure of Essential Tightness $\implies$ Weak Injectivity / Tightness

- **Locations in `paper.tex` (`arXiv:2411.12410`)**:
  - Proposition 3.1 (lines 131–133): *"If $M$ is a module with $E(M)$ is a direct sum of indecomposables. Then $M$ is essentially tight if and only if $M$ is weakly injective."*
  - Corollary 3.2 (lines 135–140): *"Over a noetherian ring, a module is weakly injective if and only if it is essentially tight."*
  - Corollary 3.3 (lines 142–150): *"If $M$ is a module with $E(M)$ is a direct sum of indecomposables. Then, the following are equivalent: (1) $M$ is tight, (2) $M$ is weakly injective, (3) $M$ is essentially tight."*
  - Corollary 3.4 (lines 152–160): *"Over a noetherian ring, the following are equivalent: (1) $M$ is tight, (2) $M$ is weakly injective, (3) $M$ is essentially tight."*
  - Theorem 3.7 (lines 183–185): *"Essentially tight modules are weakly injective over q.f.d.'s."*
  - Theorem 3.8 (lines 187–195): *"Over a q.f.d. ring, the following are equivalent: (1) $M$ is tight, (2) $M$ is weakly injective, (3) $M$ is essentially tight."*
  - Theorem 3.11(2)–(3) (lines 212–221): *"Essential tightness of a module $M$ is equivalent to tightness whenever ... (2) $E(M)$ can be written as a direct sum of indecomposables; (3) over a q.f.d. ring."*
  - Theorem 4.25(1)–(4) (lines 451–457): *"Over a q.f.d. ring, the following are equivalent: (1) $M$ is tight, (2) $M$ is weakly injective, (3) $M$ is essentially tight, (4) $M$ is quasi tight ..."*
- **Reason for failure**:
  For tightness ($M$ is $N$-tight for every finitely generated $N$), any embedding $N/K \hookrightarrow E(M)$ lands in a *finitely* indexed partial sum of an indecomposable decomposition of $E(M)$. For *essential* tightness (and *quasi* tightness), however, the hypothesis only tests quotients $N/K$ of finitely generated modules $N$ that embed **essentially** into $E(M)$. Over a Noetherian or q.f.d. ring $R$, every finitely generated module has finite Goldie (uniform) dimension, so if $M$ (and hence $E(M)$) has *infinite* Goldie dimension, **no** quotient $N/K$ of any finitely generated module $N$ can embed essentially into $E(M)$. Consequently, $M$ is vacuously essentially tight and vacuously quasi tight without needing to be tight or weakly injective.
- **Formal counterexample (`Papers/arxiv_2411_12410/Counterexamples.lean`)**:
  `counterexample_inf_goldie_dim` and `counterexample_inf_goldie_dim_right`: over the finite commutative Artinian, Noetherian, q.f.d., CEP ring $R = \mathbb{Z}/4\mathbb{Z}$, the infinite direct sum $M = \bigoplus_{n \in \mathbb{N}} 2R$ has injective envelope $E(M) = \bigoplus_{n \in \mathbb{N}} R$ (a direct sum of uniform indecomposable injectives) and satisfies `IsEssentiallyTight` and `IsQuasiTight`, yet fails both `IsTight` and `IsWeaklyInjective` (since the cyclic module $R$ embeds into $E(M)$ via the first coordinate, whereas $2 \cdot M = 0$ prevents $R$ from embedding into $M$).
- **Adjusted formulation (`Papers/arxiv_2411_12410/TightEquivalence.lean`)**:
  Adding `Module.HasFiniteGoldieDim` (equivalently `HasFiniteIndecomposableEnvelope`, which holds automatically for every finitely generated module over a Noetherian or q.f.d. ring) restores the full four-way equivalence `IsTight ↔ IsWeaklyInjective ↔ IsEssentiallyTight ↔ IsQuasiTight`: see `tight_tfae_of_hasFiniteGoldieDim`, `tight_tfae_of_hasFiniteIndecomposableEnvelope`, `prop_3_1_repaired`, `cor_3_2_repaired`, `cor_3_2_of_isNoetherianRing_of_finite`, `cor_3_3_repaired`, `cor_3_4_repaired`, `cor_3_4_of_isNoetherianRing_of_finite`, `thm_3_7_repaired`, `thm_3_7_of_isLeftQfd_of_finite`, `thm_3_8_repaired`, `thm_3_8_of_isLeftQfd_of_finite`, `thm_3_11_2_repaired`, `thm_3_11_3_repaired`, `thm_4_25_1_to_4_repaired`, `thm_4_25_of_isLeftQfd_of_finite`, and their `*_right` counterparts. (By contrast, Corollary 3.6, Corollaries 3.9–3.10, and Theorem 3.11(1),(4) hold unconditionally as stated.)

---

### 2. Remark 4.6 for Finitely Generated Modules of Infinite Goldie Dimension

- **Location in `paper.tex` (`arXiv:2411.12410`)**:
  - Remark 4.6 (lines 257–259): *"Let $M$ be a finitely generated module. $M$ is weakly injective if and only if it is quasi tight."*
- **Reason for failure**:
  Over a general associative ring $R$ that is not q.f.d., a finitely generated module $M$ can have $E(M) \cong E(M) \oplus E(M)$ embedding into a proper direct summand of $M$ while $M$ is not isomorphic to any submodule containing all of $E(M)$. Then every quotient embedding into $E(M)$ embeds into $M$ (making $M$ tight and hence quasi tight), yet when $E(M)$ itself is finitely generated, the identity map $\mathrm{id}_{E(M)} : E(M) \to E(M)$ cannot be absorbed into an $M$-isomorphic submodule unless $E(M) \cong M$.
- **Formal counterexample (`Papers/arxiv_2411_12410/MinimalCounterexamples.lean`)**:
  `counterexample_rem_4_6_left` and `counterexample_rem_4_6_right`: let $V = \bigoplus_{n \in \mathbb{N}} \mathbb{Q}$, $A = \mathrm{End}_{\mathbb{Q}}(V)^{\mathrm{op}}$ (a left self-injective ring satisfying ${}_A A \cong {}_A A \oplus {}_A A$), $R = A \ltimes A$ (`TrivSqZeroExt A A`, also left self-injective with central nilpotent element $t = (0, 1)$ and essential cyclic ideal $I = Rt = 0 \times A$), and $M = I \oplus R$ (2-generated, with injective envelope $E(M) = R \oplus R \cong R$). Because $E(M) \cong R$ embeds into the second summand of $M$, $M$ is both tight and quasi tight, yet $M$ is not weakly injective because $\ker(t \cdot -) = \mathrm{im}(t \cdot -)$ on $E(M)$ whereas $((0, 1), 0) \in \ker(t \cdot -) \setminus \mathrm{im}(t \cdot -)$ on $M$.
- **Adjusted formulation (`Papers/arxiv_2411_12410/TightEquivalence.lean`)**:
  `rem_4_6_repaired`, `rem_4_6_repaired_right`, `rem_4_6_of_isLeftQfd`, and `rem_4_6_of_isRightQfd`: for a finitely generated module $M$ of finite Goldie dimension (in particular, for *every* finitely generated module over a q.f.d. or Noetherian ring), $M$ is weakly injective if and only if $M$ is quasi tight.

---

### 3. Factorization `(1) → (3)` in Lemma 4.7

- **Location in `paper.tex` (`arXiv:2411.12410`)**:
  - Lemma 4.7 (lines 263–274): *"For modules $M$ and $N$. The following are equivalent: (1) $M$ is quasi $N$-tight; (2) $M$ is quasi $N/K$-tight for any $K \subset N$; (3) For every submodule $K$ of $N$ and for every essential monomorphism $h : N/K \to E(M)$ there exist an essential monomorphism $\sigma : M \to E(M)$ and a monomorphism $g : N/K \to M$ such that $h = \sigma \circ g$."*
- **Reason for failure**:
  In Theorem 3.2 of Koşan–Quynh–Şahinkaya (2017) (for essential tightness), the map $g : N/K \to M$ is an *essential* monomorphism, so extending $h : N/K \to E(M)$ along $g$ by injectivity of $E(M)$ automatically forces the extension $\sigma : M \to E(M)$ to be injective (and essential). For quasi $N$-tightness, $g : N/K \to M$ is only guaranteed to be a monomorphism, not an essential monomorphism; if $\mathrm{im}(g)$ fails to meet a direct summand of $M$, no injective map $\sigma : M \to E(M)$ (let alone an essential monomorphism) can satisfy $\sigma \circ g = h$.
- **Formal counterexample (`Papers/arxiv_2411_12410/Counterexamples.lean`)**:
  `counterexample_lem_4_7` and `counterexample_lem_4_7_right`: over $R = \mathbb{Z}/4\mathbb{Z}$, let $M = 2R \oplus \bigoplus_{n \in \mathbb{N}} R$ and $N = \bigoplus_{n \in \mathbb{N}} R$, with $E(M) = R \oplus N \cong N$. Then $M$ is both $N$-tight and quasi $N$-tight (as $E(M) \cong N$ embeds into the second summand of $M$), yet for $K = 0$ and the isomorphism $h : N/0 \xrightarrow{\sim} E(M)$, any factorization $h = \sigma \circ g$ with $\sigma$ injective forces $\sigma : M \to E(M)$ to be an isomorphism, which is impossible because $\ker(2 \cdot -) = \mathrm{im}(2 \cdot -)$ on $E(M)$ whereas $(2, 0) \in \ker(2 \cdot -) \setminus \mathrm{im}(2 \cdot -)$ on $M$.
- **Adjusted formulation (`Papers/arxiv_2411_12410/TightEquivalence.lean`)**:
  Equivalence `(1) ↔ (2)` (`lem_4_7_1_iff_2`, `lem_4_7_1_iff_2_right`) and implication `(3) → (1)` (`lem_4_7_3_imp_1`, `lem_4_7_3_imp_1_right`) hold unconditionally for all modules $M, N$, and the full three-way equivalence `(1) ↔ (2) ↔ (3)` holds whenever $M$ is uniform (`lem_4_7_tfae_of_isUniform`, `lem_4_7_tfae_of_isUniform_right`).

---

### 4. Boundary Case $K = N$ and Non-Uniform Failure of Minimal Tightness in Section 4.2

- **Locations in `paper.tex` (`arXiv:2411.12410`)**:
  - Definitions 4.14–4.15 (lines 356–362): *"A module $M$ is minimally $N$-tight if for any submodule $K$ of $N$, $N/K$ embeds in $E(M)$ implies that $N/K$ essentially embeds in $M$."*
  - Corollary 4.19 (lines 387–389): *"Every weakly injective module is minimally tight."*
  - Theorem 4.22 (lines 406–413): *"A ring $R$ is CEP if and only if (1) $R$ is artinian, (2) Indecomposable projectives are uniform and minimally $R$-tight."*
  - Theorem 4.23 (lines 415–423): *"The following are equivalent for a ring $R$: (1) $R$ is q.f.d.; (2) Every direct sum of minimally tight modules is minimally tight; (3) Every direct sum of injective $R$-modules is minimally tight; (4) Every direct sum of indecomposable injectives is minimally tight."*
  - Theorem 4.24(15)–(18) (lines 444–448): equivalence of $R$ being q.f.d. with direct sums of minimally tight / weakly injective / indecomposable injective modules being minimally ($R$-)tight.
  - Theorem 4.25(5) (lines 451–460): equivalence of `(5)` $M$ is minimally tight with `(1)–(4)` over a q.f.d. ring.
- **Reasons for failure**:
  1. **Zero-quotient collapse (`K = N`)**: Taking $K = N$ in Definition 4.14 gives $N/N = 0$, which always embeds into $E(M)$; requiring $0 \to M$ to have essential image forces $0 \trianglelefteq_e M$, hence $M = 0$ (`isRelMinimallyTight_iff_subsingleton`, `isMinimallyTight_iff_subsingleton` in `BasicProperties.lean`). Thus literal minimal tightness fails on every nonzero module (counterexample to literal Corollary 4.19 on $\mathbb{Q}$ in `counterexample_cor_4_19_literal` and literal Theorem 4.22 `(→)` on $\mathbb{Z}/4\mathbb{Z}$ in `counterexample_thm_4_22_literal_zmod_four`).
  2. **Non-uniform obstruction even for nonzero quotients (`K ≠ N`)**: Even after restricting Definition 4.14 to proper submodules $K \subsetneq N$ (`IsRelNonzeroMinimallyTight`, `IsNonzeroMinimallyTight` in `Defs.lean`), if $M$ is not uniform while a uniform nonzero cyclic/finitely-generated quotient $N/K$ embeds into $E(M)$, then $N/K$ cannot embed *essentially* into $M$ because any module admitting an essential embedding from a uniform module is itself uniform (`isUniform_iff_of_isEssentialEmbedding`). In particular:
     - Over the field $R = \mathbb{Q}$ (Artinian, Noetherian, q.f.d., CEP), $M = \mathbb{Q} \oplus \mathbb{Q}$ is finitely generated, injective, and weakly injective, yet $\mathbb{Q} \cong \mathbb{Q}/0$ embeds into $E(M) = \mathbb{Q} \oplus \mathbb{Q}$ and cannot embed essentially into $\mathbb{Q} \oplus \mathbb{Q}$ (`counterexample_cor_4_19_and_thm_4_25_nonzero`), giving a counterexample to Corollary 4.19 and Theorem 4.25 `(2) → (5)` even for nonzero quotients.
     - Over **every** nontrivial ring $R$, choosing a maximal right/left ideal $\mathfrak{m} \subsetneq R$ gives a simple module $S = R/\mathfrak{m}$ whose injective hull $E(S)$ is indecomposable injective; the 2-summand direct sum $M = E(S) \oplus E(S)$ is a finite direct sum of indecomposable injectives (and injective / weakly injective), yet $S = R/\mathfrak{m}$ embeds into $E(M) = M$ and cannot embed essentially into the non-uniform module $M$ (`not_forall_dfinsupp_indec_injective_relNonzeroMinimallyTight_of_nontrivial` and `not_forall_dfinsupp_indec_injective_relMinimallyTight_of_nontrivial` in `MinimalCounterexamples.lean`). Hence Theorem 4.23 `(1) → (2),(3),(4)` and Theorem 4.24 `(1) → (15)–(18)` fail over **every** nontrivial q.f.d. ring under both literal and nonzero-quotient minimal tightness.
- **Adjusted formulations (`CEPCharacterization.lean`, `TightEquivalence.lean`, `QfdRings.lean`)**:
  - In **Lemmas 4.20–4.21 and Theorem 4.22**, where all indecomposable projective modules are explicitly assumed **uniform**, replacing literal minimal tightness by nonzero-quotient minimal tightness (`IsRelNonzeroMinimallyTight`) yields a completely faithful, non-vacuous characterization of left and right CEP rings (`lem_4_20_equiv_of_relNonzeroMinimallyTight`, `lem_4_21`, `thm_4_22_left`, `thm_4_22_right`, verified non-vacuous on $\mathbb{Z}/4\mathbb{Z}$ by `witness_nonvacuous_zmod_four`).
  - In **Corollary 4.19 and Theorem 4.25**, adding `Module.IsUniform` yields the full five-way equivalence `IsTight ↔ IsWeaklyInjective ↔ IsEssentiallyTight ↔ IsQuasiTight ↔ IsNonzeroMinimallyTight` (`tight_tfae_of_isUniform`, `cor_4_19_repaired`, `thm_4_25_tfae_of_isUniform`, and `*_right`).
  - In **Theorem 4.24**, conditions `(1)–(14)` form a genuine 14-way characterization of left and right q.f.d. rings proved in full generality (`thm_4_24_left_tfae`, `thm_4_24_right_tfae` in `QfdRings.lean`).

## Source & Attribution

- **Title**: *Further Notes on Tightness*
- **Author(s)**: Nasief Khlaif, Mohammad Saleh
- **Copyright**: Copyright © 2025 Nasief Khlaif, Mohammad Saleh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.12410 (`arXiv:2411.12410v3`); arXiv math.RA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Mathematical Overview & Scope

The paper studies generalizations and specializations of weakly injective modules over an associative unital ring $R$ (with right unital $R$-modules as the standing convention):

- **Weak injectivity, tightness, and essential tightness** (Sections 2–3): investigating when tightness and essential tightness coincide with weak injectivity over direct sums of indecomposable injectives, Noetherian rings, q.f.d. (quotient finite-dimensional) rings, uniform modules, and nonsingular modules over semiprime Goldie rings.
- **Quasi tight modules** (Section 4.1): modules $M$ such that every quotient $N/K$ of a finitely generated module $N$ that embeds *essentially* into the injective hull $E(M)$ embeds into $M$; closure properties, CEP ring characterization, and q.f.d. ring characterization.
- **Minimally tight modules** (Section 4.2): modules $M$ such that every quotient $N/K$ of a finitely generated module $N$ that embeds into $E(M)$ embeds *essentially* into $M$; CEP ring characterization and interaction with uniformity.

Every declaration in `Papers/arxiv_2411_12410/` lives inside `namespace Papers.arxiv_2411_12410` and is stated on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`TauCeti.IsInjectiveEnvelope`, `TauCeti.IsEssential`, `TauCeti.IsIndecomposableModule`, `TauCeti.socle`, `Module.IsUniform`, `Module.HasFiniteGoldieDim`, `Module.IsNonsingular`, `IsSemiprimeRing`, `IsGoldieRing`, `Ring.IsLeftCEPRing`, `Ring.IsRightCEPRing`), with both left-module (`[Module R M]`) and right-module (`[Module Rᵐᵒᵖ M]`) theorems exported.

Where compiled statements in `arXiv:2411.12410` fail as written (infinite-Goldie-dimension modules in Section 3 and Theorem 4.25, finitely generated infinite-Goldie-dimension modules in Remark 4.6, non-essential factorizations in Lemma 4.7 `(1) → (3)`, and the $K = N$ boundary / non-uniformity obstructions for minimal tightness in Section 4.2), this formalization proves both genuine module-theoretic counterexamples under standard Lean axioms and sharp amended theorems; see `## Formalization Notes` for details.

---

## Module Architecture

### Shared `PaperLib` Ring-Theory Leaves

| Module | Contents |
|:--- |:--- |
| `PaperLib/RingTheory/Artinian/CEPRing.lean` | `Ring.IsLeftCEPRing`, `Ring.IsRightCEPRing`, finite-free embedding characterization, ring-equivalence transport, the unconditional Vámos–CEP finite-cogeneration base case (left CEP rings with finitely generated essential left socle are left Artinian), and concrete witnesses ($\mathbb{Z}/4\mathbb{Z}$, $\mathbb{Z}$, $\mathbb{Q} \ltimes (\mathbb{Q} \times \mathbb{Q})$). |
| `PaperLib/RingTheory/Artinian/CEPRingArtinian.lean` | Published pillar `Ring.isArtinianRing_of_isLeftCEPRing`, opposite-ring corollary `Ring.isArtinianRing_op_of_isRightCEPRing`, and base-case / sharpness witnesses under standard Lean axioms. |

### Paper Modules (`Papers/arxiv_2411_12410/`)

| Module | Paper Coverage (`paper.tex`) |
|:--- |:--- |
| `Defs.lean` | Section 2 & Definitions 4.1–4.2, 4.14–4.15: `IsEssentialEmbedding`, `IsWeaklyRelInjective`, `IsWeaklyInjective`, `IsRelTight`, `IsTight`, `IsRelEssentiallyTight`, `IsEssentiallyTight`, `IsRelQuasiTight`, `IsQuasiTight`, `IsRelMinimallyTight`, `IsMinimallyTight`, `IsRelNonzeroMinimallyTight`, `IsNonzeroMinimallyTight`, indecomposable-envelope predicates, `IsLeftQfd` / `IsRightQfd`, and injective-envelope independence. |
| `BasicProperties.lean` | Section 2 hierarchy, Proposition 2.1, Proposition 3.5, Corollaries 4.3–4.5, Theorems 4.8–4.9, Corollaries 4.16–4.17, and Lemma 4.18 (literal and nonzero-quotient forms). |
| `LocalCancellation.lean` | Local endomorphism ring of indecomposable injectives, Warfield–Evans cancellation for finite direct sums of indecomposables, and weak-injectivity lifting. |
| `IndecomposableEnvelope.lean` | Equivalence `HasFiniteIndecomposableEnvelope ↔ Module.HasFiniteGoldieDim` and finite direct summand extraction in direct sums of indecomposable injectives. |
| `Preliminaries.lean` | Proposition 2.2, Remark 2.3 (Matlis–Papp theorem), Camillo's theorem over q.f.d. rings, Theorem 2.4, and Proposition 2.6 (nonsingular modules over semiprime Goldie rings). |
| `TightEquivalence.lean` | Master finite-Goldie-dimension 4-way TFAE, master uniform 5-way TFAE, all Section 3 items (Proposition 3.1, Corollaries 3.2–3.4 & 3.6, Theorems 3.7–3.8, Corollaries 3.9–3.10, Theorem 3.11), and adjusted formulations for Remark 4.6, Lemma 4.7, Corollary 4.19, and Theorem 4.25. |
| `CEPRings.lean` | Lemma 4.10 and Lemma 4.11 (socle classification and arbitrary-universe projective isomorphism invariance over Artinian rings). |
| `CEPCharacterization.lean` | Theorem 4.12, Lemma 4.20, Lemma 4.21, and Theorem 4.22 characterizing left and right CEP rings. |
| `QfdRings.lean` | Finite product closure of weak injectivity, direct-sum closure over q.f.d. rings, reverse socle finiteness from direct sums of indecomposable injectives, and Theorems 2.5, 4.13, and 4.24(1)–(14). |
| `Counterexamples.lean` | Infinite-Goldie-dimension counterexamples over $\mathbb{Z}/4\mathbb{Z}$ (`counterexample_inf_goldie_dim`), Lemma 4.7 `(1) → (3)` counterexample (`counterexample_lem_4_7`), and non-vacuity witnesses (`witness_nonvacuous_zmod_four`). |
| `MinimalCounterexamples.lean` | Remark 4.6 finitely generated counterexample over $\mathrm{End}_{\mathbb{Q}}(\bigoplus_{\mathbb{N}}\mathbb{Q})^{\mathrm{op}} \ltimes \mathrm{End}_{\mathbb{Q}}(\bigoplus_{\mathbb{N}}\mathbb{Q})^{\mathrm{op}}$, Corollary 4.19 / Theorem 4.25(5) counterexamples over $\mathbb{Q}$, literal Theorem 4.22 counterexample over $\mathbb{Z}/4\mathbb{Z}$, and universal refutation of Theorem 4.23 and Theorem 4.24(15)–(18) over every nontrivial ring. |
