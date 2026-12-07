# A Note on the Cuntz Algebra Automorphisms

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Junyao Pan, *"A note on the Cuntz algebra automorphisms"*
(`arXiv:2412.20318v2`; *Israel Journal of Mathematics*, 2025, DOI
`10.1007/s11856-025-2851-x`).

## Source & Attribution

- **Title**: *A note on the Cuntz algebra automorphisms*
- **Author(s)**: Junyao Pan
- **Copyright**: Copyright © 2025 Junyao Pan (retained under CC BY 4.0).
- **Source**: [arXiv:2412.20318v2](https://arxiv.org/abs/2412.20318) (`arXiv:2412.20318v2`);
  published in *Israel Journal of Mathematics* (2025-11-18), DOI
  [10.1007/s11856-025-2851-x](https://doi.org/10.1007/s11856-025-2851-x)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  [canonical URL](https://creativecommons.org/licenses/by/4.0/),
  [legal code](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2412_20318.lean` and
  `Papers/arxiv_2412_20318/*.lean`) and companion `README.md` are an AI-generated mathematical
  formalization adapted from the source preprint. No endorsement by or affiliation with the
  original authors or copyright holders is implied.

## Scope

All combinatorial definitions, lemmas, and theorems in `arXiv:2412.20318v2` are formalized and
proved unconditionally in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`s and no additional axioms.

- **Formalized mathematical content (Sections 1–2, lines 157, 169–257)**:
  - Tuple permutation tensor products $u \otimes v \in S([n]^{t+r})$, shifted factor embeddings
    $1^{\otimes l} \otimes u \otimes 1^{\otimes (k-l)}$, the Brenti–Conti stability sequence
    $\Psi_k(u) \in S([n]^{t+k})$, stability (`Equiv.Perm.IsStable`, `Equiv.Perm.IsStableAt`,
    `Equiv.Perm.IsStableOfRank`), the minimal stability rank $\mathrm{rank}(u)$
    (`Equiv.Perm.permRank`), and the rank-$1$ stability of every permutation in $S_n$ for $t = 1$
    (`Equiv.Perm.isStableOfRank_one_fin_one`, recalled as `isStableOfRank_one_length_one`).
  - Lemma 2.1 (`\label{pan2-0}`, Brenti–Conti Proposition 4.5): $v \in S([n]^2)$ is stable of
    rank $1$ if and only if $(v \otimes 1)(1 \otimes v) = (1 \otimes v)(v \otimes 1)$ in
    $S([n]^3)$.
  - Fibered double transpositions
    $u = ((a_1, b_1), (a_1, b_2))((a_2, b_3), (a_2, b_4))$ ($a_1 \ne a_2$) on both `Fin 2 → α`
    (`panInvolution`) and `α × α` (`panProdInvolution`), their involution and
    `Equiv.Perm.IsDoubleTransposition` properties, symmetry identities, Lemma 2.2, Lemma 2.3, and Theorem 1.2 resolving
    Conjecture 1.1 (`\label{pan1-1}`, Brenti–Conti Conjecture 12.2) over general alphabets with
    decidable equality as well as on `Fin n` and `[n] = Set.Icc 1 n`.
  - Concrete and parametric intended-domain witnesses realizing the $6$-parameter disjoint family
    (`Fin 6`, `Set.Icc 1 n` for `n ≥ 6`), the equal-set branch (`Fin 2`, `Set.Icc 1 n` for
    `n ≥ 2`), and both obstruction cases (`Fin 3`).
- **Introductory background survey (Section 1, lines 161–165)**:
  - The opening prose reviewing $C^*$-algebras, the Cuntz algebras $\mathcal{O}_n$, the core-UHF
    subalgebra $\mathcal{F}_n$, and the literature identification between permutative automorphisms
    in the reduced Weyl group of $\mathrm{Aut}(\mathcal{O}_n)$ and stable permutations serves as
    motivational background for Brenti–Conti's combinatorial stability framework and is not
    modeled separately at the infinite-dimensional $C^*$-algebra level.

## Paper-to-Module Mapping

| Source location (`PAQ6666.tex`) | Lean module | Main declarations |
| :--- | :--- | :--- |
| Sec. 1, L169 ($u \otimes v$, shifted tensor factors) | `PaperLib.GroupTheory.Perm.Tensor.Basic` | `Equiv.Perm.tensor`, `Equiv.Perm.tensorHom`, `Equiv.Perm.tensor_assoc`, `Equiv.Perm.tensorAt`, `Equiv.Perm.commute_tensorAt_of_disjoint` |
| Sec. 1, L169–170 & Sec. 2, Lemma 2.1 `\label{pan2-0}` ($\Psi_k(u)$, stability, $\mathrm{rank}(u)$, $t=1$, rank-$1$ commutation) | `PaperLib.GroupTheory.Perm.Tensor.Stability` | `Equiv.Perm.psiSeq`, `Equiv.Perm.IsStableAt`, `Equiv.Perm.IsStable`, `Equiv.Perm.permRank`, `Equiv.Perm.IsStableOfRank`, `Equiv.Perm.isStableOfRank_one_fin_one`, `Equiv.Perm.isStableOfRank_one_iff_commute`, `Equiv.Perm.fiberPerm` |
| Sec. 1, L170 & Sec. 2, L196–253 ($t=1$ recall, involutions, symmetries, Lemmas 2.1–2.3 `\label{pan2-0}`–`\label{pan2-2}`) | [DoubleTranspositions.lean](Papers/arxiv_2412_20318/DoubleTranspositions.lean) | `panInvolution`, `panProdInvolution`, `isDoubleTransposition_panInvolution`, `involutive_panInvolution`, `isStableOfRank_one_length_one`, `isStableOfRank_one_iff_commute_pan`, `not_isStableOfRank_one_of_card_inter_eq_one`, `not_isStableOfRank_one_of_ssubset` |
| Sec. 1, Conjecture 1.1 `\label{pan1-1}`, Theorem 1.2 `\label{pan1-2}` & Sec. 2, L205, L257 | [MainTheorem.lean](Papers/arxiv_2412_20318/MainTheorem.lean) | `isStableOfRank_one_of_disjoint`, `isStableOfRank_one_of_eq`, `isStableOfRank_one_panInvolution_iff`, `isStableOfRank_one_panInvolution_iff_nodup`, `isStableOfRank_one_panProdInvolution_iff`, `isStableOfRank_one_panInvolution_fin_iff`, `isStableOfRank_one_panInvolution_icc_iff`, `isStableOfRank_one_panProdInvolution_fin_iff`, `isStableOfRank_one_panProdInvolution_icc_iff`, `sixParameterWitness_fin_six`, `equalSetWitness_fin_two`, `sixParameterFamily_icc`, `exists_sixParameterWitness_icc`, `exists_equalSetWitness_icc` |
| Paper umbrella | [../arxiv-2412.20318.lean](Papers/arxiv_2412_20318/) | Re-exports `DoubleTranspositions` and `MainTheorem` |

## Main Results Verified

Inside `namespace Papers.arxiv_2412_20318`:

- **Theorem 1.2 / Conjecture 1.1** (`isStableOfRank_one_panInvolution_iff_nodup`):
  For four distinct elements `![a₁, b₁], ![a₁, b₂], ![a₂, b₃], ![a₂, b₄] : Fin 2 → α` with
  `a₁ ≠ a₂`, the involution `panInvolution a₁ b₁ b₂ a₂ b₃ b₄` is stable of rank `1`
  (`Equiv.Perm.IsStableOfRank · 1`) if and only if
  `({a₁, a₂} : Finset α) ∩ {b₁, b₂, b₃, b₄} = ∅ ∨ ({a₁, a₂} : Finset α) = {b₁, b₂, b₃, b₄}`.
- **Specializations to `[n]`** (`isStableOfRank_one_panInvolution_fin_iff`,
  `isStableOfRank_one_panInvolution_icc_iff`, `isStableOfRank_one_panProdInvolution_fin_iff`,
  `isStableOfRank_one_panProdInvolution_icc_iff`):
  Direct specializations of Theorem 1.2 to `Fin n` and `Set.Icc 1 n` (with `two_le_of_ne_fin` and
  `two_le_of_ne_icc` verifying `2 ≤ n` from `a₁ ≠ a₂`), plus `isStableOfRank_one_panProdInvolution_iff`
  on `Equiv.Perm (α × α)`.
- **Obstruction Lemmas 2.2 & 2.3** (`not_isStableOfRank_one_of_nodup_card_inter_eq_one`,
  `not_isStableOfRank_one_of_nodup_ssubset`):
  Whenever `({a₁, a₂} ∩ {b₁, b₂, b₃, b₄}).card = 1` or `{a₁, a₂} ⊂ {b₁, b₂, b₃, b₄}`, explicit
  triples `w : Fin 3 → α` witness `(u ⊗ 1)(1 ⊗ u)(w) ≠ (1 ⊗ u)(u ⊗ 1)(w)`, contradicting rank-$1$
  stability via Lemma 2.1 (`isStableOfRank_one_iff_commute_pan`).

## Formalization Notes

None.
