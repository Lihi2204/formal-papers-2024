# Presentation of Kernels of Rational Characters of Right-Angled Artin Groups

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Montserrat Casals-Ruiz, Ilya Kazachkov, and Mallika Roy,
*Presentation of kernels of rational characters of right-angled Artin groups*
(`arXiv:2409.06315v1`).

## Source & Attribution

- **Title**: *Presentation of kernels of rational characters of right‐angled Artin groups*
- **Author(s)**: Montserrat Casals‐Ruiz, Ilya Kazachkov, Mallika Roy
- **Copyright**: Copyright © 2025 Montserrat Casals‐Ruiz, Ilya Kazachkov, Mallika Roy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.06315 (`arXiv:2409.06315v1`); DOI: https://doi.org/10.1112/blms.70090; Bulletin of the London Mathematical Society
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All results in this formalization are proved completely without `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or external theorem postulates. All declarations live in `namespace Papers.arxiv_2409_06315` and are stated on canonical `SimpleGraph`, `SimpleGraph.RightAngledArtinGroup`, `PreAbstractSimplicialComplex`, `TauCeti.Schreier`, `PresentedGroup`, and `Group.IsFinitelyPresented` carriers.

Every original definition, lemma, observation, theorem, corollary, and worked example in `main.tex` is formalized (background definitions and cited results—Definition 2.1 on Bestvina–Brady groups, Bestvina–Brady Theorem 2.2 on $\mathrm{FP}_{n+1}$, Dicks–Leary Theorem 2.3 on presentations of $H_\Gamma$, Meier–Meinert–VanWyk Theorem 3.2 on type $\mathbf{F}_n$, and Magnus–Karrass–Solitar Theorem 3.3—serve as prior-literature references, with Reidemeister–Schreier machinery provided by `TauCeti.Schreier` and Dicks–Leary presentations imported from `PaperLib`). Three statement/proof discrepancies found in the source text—the informal gloss of $1$-acyclic-domination, a proof-step gap at $r = 1$ in the Type-(2) generator index bound (whose theorem statement holds verbatim at the exact bounds $\lvert m \rvert < \ell r N^2$ and $\lvert t \rvert < \ell^2 r^2 N^3$), and the collapse of the closed-walk relators $R_1$ together with the missing height-shift relations in Theorems 3.14 and 3.16 (plus the implicit basepoint relator $x_{0, v_0} = 1$ and edge-power parenthesization in the Bestvina–Brady corollaries)—are documented with compiling counterexamples and sharp repairs in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Contents |
| --- | --- |
| [`Domination.lean`](Papers/arxiv_2409_06315/Domination.lean) | Meier–Meinert–VanWyk $(-1)$-, $0$-, and $1$-acyclic-domination (Definition 3.1), flag-complex characterizations (`IsZeroDominating`, `IsOneDominating`), and the $C_4$ $(1,1,1,0)$ counterexample (`c4ErratumChar`). |
| [`ReidemeisterSchreier.lean`](Papers/arxiv_2409_06315/ReidemeisterSchreier.lean) | Living subgraph $\Gamma_L$, sign-flip automorphism, Bézout transversal words $w_m$, Reidemeister rewriting $\tau$ (Definition 3.4, Remark 3.6, Lemma 3.7), and the infinite Reidemeister–Schreier presentation (Theorem 3.5). |
| [`WeightedPaths.lean`](Papers/arxiv_2409_06315/WeightedPaths.lean) | Least common multiple $N$, weighted edges and walks, edge-power expansion (Lemma 3.8), membership in the bounded subgroup (Observation 3.9), and improved index bounds (Lemma 3.10). |
| [`FiniteGeneration.lean`](Papers/arxiv_2409_06315/FiniteGeneration.lean) | Exact paper bounds `genBound ℓ r N = ℓ * r * N ^ 2` and `relBound ℓ r N = ℓ ^ 2 * r ^ 2 * N ^ 3`, finite generating set `rsGenBounded`, and full equivalence `ker_fg_iff_isZeroAcyclic_and_isZeroAcyclicDominating` (Theorem 3.11). |
| [`FiniteGenPresentation.lean`](Papers/arxiv_2409_06315/FiniteGenPresentation.lean) | Finite-generator presentations `finiteGenPresentationEquiv` and `finiteGenPresentationPaperBoundsEquiv` (Theorem 3.11, Remark 3.12), Bestvina–Brady corollary (Corollary 3.13), and the $(K_2, (1, 2))$ proof-step analysis (`erratum2_type2_index_ge_paper_bound`). |
| [`SlabComplex.lean`](Papers/arxiv_2409_06315/SlabComplex.lean) | Height-bounded slab $2$-complexes $Q_{[a, b]}$, greedy slab connectivity for $b - a \ge 2 M_{\max}$, and identification `infSlabPresentationEquiv` ($\pi_1(Q_\infty, 0) \simeq \ker \varphi$). |
| [`SlabRetraction.lean`](Papers/arxiv_2409_06315/SlabRetraction.lean) | `SlabRetractionFrame`, upper and lower push retractions on height-bounded slabs under `IsOneDominating`, base relator sets, and upward homotopy-equivalence lemmas. |
| [`SlabPresentation.lean`](Papers/arxiv_2409_06315/SlabPresentation.lean) | Downward homotopy-equivalence lemmas, $3$-cube triangle collapse, cycle presentation `slabCyclePresentationEquiv`, finite presentation `slabFinitePresentationEquiv`, and `isFinitelyPresented_ker_of_nonneg` for nonnegative weights. |
| [`Presentation.lean`](Papers/arxiv_2409_06315/Presentation.lean) | Repaired general signed-weight presentations (`signedSlabCyclePresentationEquiv`, `signedSlabFinitePresentationEquiv`, `exists_cycle_presentation_ker`, `exists_finite_presentation_ker`, `isFinitelyPresented_ker`, `isFinitelyPresented_ker_of_isOneAcyclicDominating`), Dicks–Leary Bestvina–Brady corollaries (`bestvinaBradyCycleEquiv`, `bestvinaBradyTriangleEquiv`), and the Papadima–Suciu $6$-vertex example (`psBestvinaBradyEquiv`, Example 2.4 / Figure 2). |
| [`Witnesses.lean`](Papers/arxiv_2409_06315/Witnesses.lean) | Discrepancy 1 & 3 counterexamples (`not_isFinitelyPresented_c4ErratumKer`, `weightedWalkFG_closed_eq_one`, `not_mulEquiv_literalK2_ker`) and joint non-vacuity witnesses (`witness_k3_mixed_isFinitelyPresented`, `witness_nonAbelian_signed_isFinitelyPresented`). |

## Main Source-to-Lean Correspondence

| Paper Result (`main.tex`) | Lean Declaration(s) |
| --- | --- |
| Definition 3.1 | `IsNegOneAcyclicDominating`, `IsZeroAcyclicDominating`, `IsOneAcyclicDominating`, `isZeroAcyclicDominating_cliqueComplex_iff`, `isOneAcyclicDominating_cliqueComplex_iff` |
| Definition 3.4, Remark 3.6, Lemma 3.7 | `reidemeisterRewrite`, `reidemeisterRewriteFG`, `reidemeisterRewriteKerHom` |
| Theorem 3.5 | `rsRelators`, `reidemeisterSchreierEquiv` |
| Lemma 3.8 | `weightedEdge_edgeLcm_eq_prod` |
| Observation 3.9 | `weightedEdge_mem_closure` |
| Lemma 3.10 | `weightedWalk_mem_closure` |
| Theorem 3.11 & Remark 3.12 | `ker_eq_closure_rsGenBounded`, `ker_fg_iff_connected_and_isZeroDominating`, `ker_fg_iff_isZeroAcyclic_and_isZeroAcyclicDominating`, `finiteGenPresentationEquiv`, `finiteGenPresentationPaperBoundsEquiv` |
| Corollary 3.13 | `bestvinaBradyRSInfiniteEquiv`, `fg_bestvinaBradySubgroup_of_connected_via_char` |
| Theorem 3.14 (repaired; see [Formalization Notes](#formalization-notes)) | `slabCyclePresentationEquiv`, `signedSlabCyclePresentationEquiv`, `exists_cycle_presentation_ker`, `exists_cycle_presentation_ker_of_isOneAcyclicDominating` |
| Corollary 3.15 (cf. Dicks–Leary Theorem 1) | `bestvinaBradyCycleEquiv` |
| Theorem 3.16 (repaired; see [Formalization Notes](#formalization-notes)) | `slabFinitePresentationEquiv`, `signedSlabFinitePresentationEquiv`, `exists_finite_presentation_ker`, `exists_finite_presentation_ker_of_isOneAcyclicDominating`, `isFinitelyPresented_ker`, `isFinitelyPresented_ker_of_isOneAcyclicDominating` |
| Corollaries 1.1 & 3.17 (cf. Dicks–Leary Proposition 2 & Corollary 3) | `bestvinaBradyTriangleEquiv` |
| Example 2.4 (Figure 2, Papadima–Suciu) | `psGraph`, `isRelSimplyConnected_psGraph`, `psRelators`, `psBestvinaBradyEquiv` |

## Companion Reusable Foundations

Two paper-independent reusable modules support this formalization under standard Lean axioms:

- `PaperLib.GroupTheory.BassSerre.NormalSubgroup`: non-finite generation of kernels of surjective characters from nontrivial free products to $\mathbb{Z}$ (`Monoid.Coprod.not_fg_ker_of_surjective_int`).
- `PaperLib.GroupTheory.RightAngledArtin.BestvinaBrady`: canonical Bestvina–Brady characters and subgroups, Dicks–Leary cycle and triangle presentations (`dicksLearyCycleEquiv`, `dicksLearyTriangleEquiv`), and non-finite presentability of $H_{C_4}$ (`not_isFinitelyPresented_bestvinaBradySubgroup_cycleGraph_four`).

## Formalization Notes

This section records mathematical discrepancies found in the compiled LaTeX source `main.tex` of Montserrat Casals-Ruiz, Ilya Kazachkov, and Mallika Roy, *Presentation of kernels of rational characters of right-angled Artin groups* (`arXiv:2409.06315v1`, Bulletin of the London Mathematical Society, DOI `10.1112/blms.70090`), together with formal counterexamples and sharp repairs verified in Lean 4.

---

### Discrepancy 1: Informal Gloss of $1$-Acyclic-Domination Omits Connectedness of Restricted Links

- **Location**: `main.tex`, Section 1 (line 168) and Section 3 (line 495).
- **Statement in source**: Both passages paraphrase $1$-acyclic-domination of the living flag subcomplex $\triangle_{\Gamma_L} \le \triangle_\Gamma$ (formally defined in Definition 3.1, lines 476–480, after Meier–Meinert–VanWyk) as the edge-domination condition: for every edge $(a_i, a_j) \in E(\Gamma)$, either $a_i$ or $a_j$ lies in $V(\Gamma_L)$, or there exists $a_k \in V(\Gamma_L)$ adjacent to both $a_i$ and $a_j$.
- **Why this is false**: For a dead vertex $v \notin V(\Gamma_L)$, Definition 3.1 requires the restricted link $\mathrm{lk}_{\triangle_{\Gamma_L}}(v)$ to be **both** $0$-acyclic (i.e. nonempty and **connected**) **and** $0$-acyclic-dominating in $\mathrm{lk}_{\triangle_\Gamma}(v)$. Edge-domination (`IsEdgeDominating`) captures only the second clause (together with $0$-acyclic-domination) and omits connectedness of $\mathrm{lk}_{\triangle_{\Gamma_L}}(v)$. Moreover, the finite-presentation conclusion of Theorem 3.16 fails if $1$-acyclic-domination is weakened to edge-domination.
- **Formal counterexample**: On the $4$-cycle $\Gamma = C_4$ (`SimpleGraph.cycleGraph 4`) with character $\varphi = \text{c4ErratumChar}$ sending $0, 1, 2 \mapsto 1$ and $3 \mapsto 0$ (living vertex set $\{0, 1, 2\}$):
  - `c4ErratumChar_surjective` (`Domination.lean`): $\varphi$ is surjective onto $\mathbb{Z}$.
  - `isZeroDominating_cycleGraph_four`, `isEdgeDominating_cycleGraph_four`, and `isRelSimplyConnected_induce_cycleGraph_four` (`Domination.lean`): the living subgraph $\Gamma_L \cong P_3$ is a tree (hence simply connected), $0$-dominating, and edge-dominating in $C_4$.
  - `not_isOneDominating_cycleGraph_four` (`Domination.lean`): $1$-acyclic-domination fails at the dead vertex $3$, whose restricted link is the disconnected two-vertex set $\{0, 2\}$.
  - `c4ErratumKerEquiv` (`Domination.lean`) and `not_isFinitelyPresented_c4ErratumKer` (`Witnesses.lean`): the Nielsen automorphism `c4ErratumAut` sending $a_3 \mapsto a_3 a_1^{-1}$ conjugates $\varphi$ to the canonical Bestvina–Brady character on $C_4$, giving $\ker \varphi \simeq H_{C_4}$ (the kernel of the canonical character on $G_{C_4} \cong F_2 \times F_2$), which is **not finitely presented** (`not_isFinitelyPresented_bestvinaBradySubgroup_cycleGraph_four`).
- **Sharp repair**: Use the true Meier–Meinert–VanWyk condition `IsOneAcyclicDominating` (characterized on flag complexes by `IsOneDominating` via `isOneAcyclicDominating_cliqueComplex_iff`), requiring that for every dead vertex $v \notin V(\Gamma_L)$ the restricted link $\mathrm{lk}_{\Gamma_L}(v)$ is connected and every dead neighbor $w$ of $v$ shares a common living neighbor with $v$.

---

### Discrepancy 2: Proof-Step Gap in the Type-(2) Generator Index Bound of Theorem 3.11

- **Location**: `main.tex`, Section 3, proof of Theorem 3.11 (lines 717–726 and 748–751).
- **Statement in source**: Theorem 3.11 asserts that $\ker \varphi$ is generated by $\{x_{m, i} \mid 0 \le |m| < \ell r N^2\}$ (with relations $R_3$ over $0 \le |t| < \ell^2 r^2 N^3$). To justify this bound, the proof writes
  $$|x|, |x + n_i y| \le \max_{1 \le k \le \ell} \Bigl\{ |n_1 s_1| + \dots + |n_k s_k| + n_i \Bigl|\sum_{1 \le j < k} n_j r_j\Bigr| \Bigr\}$$
  (lines 717–721), invokes the strict inequality $N^2 < r N^2$ at line 723, and then at lines 748–751 expands the Type-(2) conjugate $w_x e_{j_1, j_2}^N w_x^{-1} = (w_x a_{j_1}^{N/n_{j_1}} w_{x + N}^{-1})(w_{x + N} a_{j_2}^{-N/n_{j_2}} w_x^{-1})$ upward from $x$ claiming all resulting generator indices satisfy $|m| < \ell r N^2$.
- **Why the proof step fails**: Two issues occur when $r = 1$ (which happens whenever a Bézout witness has coefficients in $\{-1, 0, 1\}$, e.g. when some vertex has weight $1$):
  1. The strict inequality $N^2 < r N^2$ at line 723 is false when $r = 1$ ($N^2 = r N^2$).
  2. The upward Type-(2) expansion at lines 748–751 uses indices up to $x + N - n_{j_2}$ rather than staying below $x$, which can reach or exceed $\ell r N^2$.
- **Formal counterexample to the proof step**: On $\Gamma = K_2$ (`⊤ : SimpleGraph (Fin 2)`) with weights $n = (1, 2)$ (`k2OneTwoChar`) and Bézout witness $a = (0)$, $r = (1)$, we have $\ell = 1$, $r = 1$, $N = 2$, so $\ell r N^2 = 4$. The theorem `erratum2_type2_index_ge_paper_bound` (`FiniteGenPresentation.lean`) verifies that:
  1. $N^2 < r N^2$ is false ($4 < 4$ fails);
  2. at $m = 3$, $i = 1$, the single-sided residue shift gives $x = d' + n_1 = 3$;
  3. the upward Type-(2) weighted-edge word `paperTypeTwoEdgeWord 3` uses the Reidemeister–Schreier generator at index $x + N - n_0 = 4 \ge \ell r N^2 = 4$, and has nonzero $(4, 0)$-coordinate in the abelianization $\mathbb{Z}^{\mathbb{Z} \times \mathrm{Fin}\, 2}$.
- **Sharp repair (theorem statement holds verbatim)**: The statement of Theorem 3.11 with the paper's exact bounds `genBound ℓ r N = ℓ * r * N ^ 2` and `relBound ℓ r N = ℓ ^ 2 * r ^ 2 * N ^ 3` holds unconditionally for all $\ell, r, N \ge 1$ (confirmed on $(K_2, (1, 2))$ by `k2OneTwoChar_ker_eq_closure_paperBound`). Applying the prefix factorization `transversalElem_prefix_factor` symmetrically to both $w_m$ and $w_{m + n_i}$ keeps every Type-(2) shift at a prefix sum $P_j$ with $0 \le P_j$ and $P_j + N \le \ell N^2 \le \ell r N^2$ (for $\ell = 1$, Bézout forces $n_{a_0} = 1$, so $P_j + N \le 2N - 1 \le N^2$; for $\ell \ge 2$, $P_j + N \le \ell N(N - 1) + N \le \ell N^2 - N < \ell N^2$), and a positive-weight step $w_x a_v^k w_{x + n_v k}^{-1}$ uses only indices strictly below $\max(x, x + n_v k) \le \ell r N^2$. Thus `ker_eq_closure_rsGenBounded` (`FiniteGeneration.lean`) and `finiteGenPresentationEquiv` / `finiteGenPresentationPaperBoundsEquiv` (`FiniteGenPresentation.lean`) establish the exact stated bounds $|m| < \ell r N^2$ and $|t| < \ell^2 r^2 N^3$.

---

### Discrepancy 3: Triviality of Free-Group Weighted Cycles $R_1$, Missing Height-Shift Relations in Theorems 3.14 and 3.16, and Implicit Basepoint Relator in Bestvina–Brady Corollaries

- **Location**: `main.tex`, Section 1 (lines 179–205) and Section 3, Corollary 3.13 (lines 788–794), Theorem 3.14 (lines 797–915), Corollary 3.15 (lines 920–926), Theorem 3.16 (lines 930–950), and Corollary 3.17 (lines 954–960).
- **Statement in source**: Theorems 3.14 and 3.16 state that $\ker \varphi$ is presented on generators $x_{m, i}$ ($|m| < \ell r N^2$) by three families $R_1$ (or $R_1'$), $R_2$, and $R_3$:
  - $R_1$: $\tau(w_s e_{i_1, i_2}^{Nq} e_{i_2, i_3}^{Nq} \cdots e_{i_{k-1}, i_k}^{Nq} w_s^{-1}) = 1$ for directed cycles in $\Gamma_L$, $|s| < N$, $q \in \mathbb{Z}$ (or $3$-cycles with $q = \pm 1$ in $R_1'$);
  - $R_2$: $\tau(w_s [a_i, a_j] w_s^{-1}) = 1$ for $(a_i, a_j) \in E(\Gamma)$ and $|s| < N$;
  - $R_3$: $x_{t, i} = \tau(w_t a_i (w_{t + n_i})^{-1})$ for $|t| < \ell^2 r^2 N^3$.
- **Why this is false**: Two compounding issues prevent this literal relator set from presenting $\ker \varphi$:
  1. **Collapse of $R_1$ in the free group**: Because each weighted edge is defined in the free group $F(V(\Gamma))$ as $e_{u, v}^{Nq} = a_u^{Nq / n_u} a_v^{-Nq / n_v}$, any product along a walk in $\Gamma_L$ telescopes identically in $F(V(\Gamma))$ to $a_{u_0}^{Nq / n_{u_0}} a_{u_k}^{-Nq / n_{u_k}}$, so every **closed** walk word equals $1$ in $F(V(\Gamma))$. Consequently, by Lemma 3.7, applying the Reidemeister rewriting homomorphism $\tau$ yields $\tau(w_s C w_s^{-1}) = 1$ identically in the free group on $\{x_{m, i}\}$, contributing zero nontrivial relations. (In the proof at lines 836–912, conjugating $[a_i, a_j]$ by $w_{kN}$ leaves an uncancelled factor $a_d^{kN / n_d}$ unless $[a_d, a_i] = [a_d, a_j] = 1$, which uses commutators at heights outside $|s| < N$.)
  2. **Missing height-shift commutator relations**: Because $R_1$ is trivial and $R_2$ only imposes commutators $\tau(w_s [a_i, a_j] w_s^{-1}) = 1$ for $|s| < N$, the literal presentation misses commutator relations at larger heights $|s| \ge N$ even on a complete graph $K_2$ with no dead vertices.
- **Formal counterexamples** (`Witnesses.lean`):
  1. `weightedWalkFG_eq_weightedEdgeFG`, `weightedWalkFG_closed_eq_one`, and `reidemeisterRewriteFG_conj_weightedWalkFG_closed`: for every graph $\Gamma$, weight function $n$, Bézout transversal $(a, r)$, shift $s$, multiplicity $m$, and closed walk $p$ in $\Gamma_L$, the free-group weighted walk word satisfies `weightedWalkFG n p m = 1` and its $\tau$-rewrite is identically `1`.
  2. `not_mulEquiv_literalK2_ker`: on $\Gamma = K_2$ with weights $(1, 2)$ (`k2OneTwoChar`, where $\Gamma = \Gamma_L$ is a single edge—hence simply connected and $1$-acyclic-dominating—with $N = 2$ and transversal $w_m = a_0^m$), `k2OneTwoChar.ker` is abelian, whereas the literal `R₁, R₂, R₃` presentation `PresentedGroup literalK2Relators` (with `R₁`, `R₂` restricted to $|s| < 2$, and `R₃` included for **all** $t \in \mathbb{Z}$) surjects onto the non-abelian free group `FreeGroup Bool` (separating generators $(2, 1)$ and $(3, 1)$) and is therefore **not** isomorphic to `k2OneTwoChar.ker`.
- **Sharp repair**: Work directly in the Salvetti / height-graded slab $2$-complex $Q_{[a, b]}$ of the infinite cyclic cover of the RAAG Salvetti complex (`SlabComplex.lean`, `SlabRetraction.lean`, `SlabPresentation.lean`). For a height window of width $3 M_{\max}$ (where $M_{\max} = \max_v n_v$), $1$-acyclic-domination (`IsOneDominating`) yields explicit upper and lower push retractions from $Q_\infty$ onto the finite slab $Q_{[0, 3 M_{\max}]}$:
  - When $\Gamma_L$ is connected and $1$-dominating, `slabCyclePresentationEquiv` / `signedSlabCyclePresentationEquiv` / `exists_cycle_presentation_ker` (`SlabPresentation.lean`, `Presentation.lean`) give an explicit presentation of $\ker \varphi$ on finitely many slab-edge generators with finite slab square/tree relators plus pushed closed-walk relators.
  - When $\Gamma_L$ is additionally triangle-simply-connected (`IsRelSimplyConnected (fun c ↦ c.IsCycle ∧ c.length ≤ 3)`), every pushed closed-walk relator reduces to the finite slab relators (`mk_pushUpFG_eq_one_of_isRelSimplyConnected`, `mk_pushDownFG_eq_one_of_isRelSimplyConnected`), yielding an explicit **finite presentation** (`slabFinitePresentationEquiv`, `signedSlabFinitePresentationEquiv`, `exists_finite_presentation_ker`) and establishing `Group.IsFinitelyPresented φ.ker` (`isFinitelyPresented_ker`, `isFinitelyPresented_ker_of_isOneAcyclicDominating`) for arbitrary signed integer weights.
  - **Bestvina–Brady corollaries (Corollaries 1.1, 3.13, 3.15, 3.17)**: When $n_v \equiv 1$, the source indexes the generators $x_{0, i} = a_i a_{v_0}^{-1}$ over all vertices $i \in V(\Gamma)$ (including $v_0$). Under $x_{0, i} = a_i a_{v_0}^{-1}$, the basepoint relation $x_{0, v_0} = a_{v_0} a_{v_0}^{-1} = 1$ holds implicitly and is mathematically required in `PresentedGroup` on `FreeGroup V` (omitting `FreeGroup.of v₀` leaves an unconstrained generator or extra $\mathbb{Z}$ factor, e.g. on $K_1$ or $K_3$). In addition, Corollary 3.15 (`main.tex:923–925`) writes $e_{i_r, i_s}^m = a_{i_r}^m a_{i_s}^{-m}$, which would telescope to $1$ in `FreeGroup V` for $|m| \ge 2$ as in $R_1$; `freeCycleEdgeWord` interprets $e_{i_r, i_s}^q$ as $(a_{i_r} a_{i_s}^{-1})^q$ matching Dicks–Leary's Theorem 1. With the explicit basepoint relator `FreeGroup.of v₀`, `bestvinaBradyRSInfiniteEquiv` (`FiniteGenPresentation.lean`, derived from `reidemeisterSchreierEquiv`), `bestvinaBradyCycleEquiv`, and `bestvinaBradyTriangleEquiv` (`Presentation.lean`, proved by identifying relators with `PaperLib`'s `dicksLearyCycleRelators` and `dicksLearyTriangleRelators` and applying `dicksLearyCycleEquiv` and `dicksLearyTriangleEquiv`) establish Corollaries 1.1, 3.13, 3.15, and 3.17 cleanly.
