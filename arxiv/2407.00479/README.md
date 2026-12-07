# Faces of Quasidensity (`arXiv:2407.00479`)

> This formalization is of v7 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Stephen Simons**, *"Faces of quasidensity"*, `arXiv:2407.00479`
(`math.FA`, 2025-10-06).

## Source & Attribution

- **Title**: *Faces of quasidensity*
- **Author / Creator**: Stephen Simons (Department of Mathematics, University of California,
  Santa Barbara)
- **Source**: https://arxiv.org/abs/2407.00479 (`arXiv:2407.00479v7`; staged LaTeX source
  `FacesArx07.tex`, dated 2025-10-06; 2020 MSC Primary 47H05,
  Secondary 47N10, 46A20)
- **Copyright**: Copyright © 2024–2025 Stephen Simons, retained under the license below.
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  https://creativecommons.org/licenses/by/4.0/
  (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode). Provided without
  warranties of any kind as set forth in Section 5 (*Disclaimer of Warranties and Limitation of
  Liability*) of CC BY 4.0.
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2407_00479/`,
  `Papers/arxiv_2407_00479.lean`, and `README.md` constitute an AI-generated formal
  adaptation of the mathematical definitions, lemmas, theorems, corollaries, and examples from the
  source preprint into Lean 4.
- **Non-Endorsement Notice**: Nothing in this adaptation implies endorsement by the original author
  or licensor.

## Scope

- **Coverage**: Complete formalization of all thirteen sections (Sections 1–13) of
  `FacesArx07.tex`, including every definition, lemma, theorem, corollary, fact, concrete
  sequence-space counterexample, and mathematical remark.
- **Formalization notes**: None (`## Formalization Notes`). Every statement and proof in `FacesArx07.tex` holds as stated on
  canonical Banach-space carriers.

## Mathematical Overview & Canonical Carriers

Let $E$ be a real normed or Banach space with continuous dual $E^* = \text{StrongDual }\mathbb{R}\ E$
and bidual $E^{**}$.

1. **Primal–Dual Product Hierarchy (`Preliminaries.lean`)**:
   - The product space $B = E \times E^*$ with Euclidean product norm
     $\|(x, x^*)\| = \sqrt{\|x\|^2 + \|x^*\|^2}$ is represented as
     `Papers.arxiv_2407_00479.PrimalDualProd E` (`WithLp 2 (E × StrongDual ℝ E)`).
   - Iterating `PrimalDualProd` on `StrongDual ℝ E` and `StrongDual ℝ (StrongDual ℝ E)` represents
     $B^* = E^* \times E^{**}$ and $B^{**} = E^{**} \times E^{***}$ with the same $\ell_2$ norm,
     paired via `Papers.arxiv_2407_00479.primalDualPairing` and identified isometrically with
     `StrongDual ℝ (PrimalDualProd E)` via `Papers.arxiv_2407_00479.primalDualDualEquiv`.
   - Consequently, the quadratic forms $q, \widetilde{q}$, canonical linear isometries
     $L \colon B \to B^*$ and $\widetilde{L} \colon B^* \to B^{**}$, and nonnegative quadratic
     functionals $r = q + \frac{1}{2}\|\cdot\|^2$ and
     $\widetilde{r} = \widetilde{q} + \frac{1}{2}\|\cdot\|^2$ are unified polymorphically as
     `Papers.arxiv_2407_00479.simonsQ`, `Papers.arxiv_2407_00479.simonsL`, and `Papers.arxiv_2407_00479.simonsR`.
2. **Extended-Real Potentials & Exact Infimal Convolution (`Potentials.lean`)**:
   - Extended-real infima and suprema for $P_M$, $F_M$, $\Phi_M = P_M + q$, and $G_M$ are valued in
     `EReal` (`[-\infty, \infty]`), avoiding empty-set clamping in `ℝ`.
   - Using Fenchel–Moreau biconjugation and Moreau–Rockafellar exact infimal-convolution duality, we
     establish $\Phi_M^* = F_M + \widetilde{q}$,
     $\Phi_M^{**}(\widetilde{L} b^*) = \widetilde{q}(b^*) - (F_M \mathbin{\square} \widetilde{q})(b^*)$,
     $P_M = -(F_M \mathbin{\square} \widetilde{q}) \circ L$, and the exact duality
     $P_M \mathbin{\square} r = -(F_M \mathbin{\square_e} \widetilde{r}) \circ L$, together with the
     quantitative distance estimate $\inf \|M - c\|^2 \le 4 P_M(c)$ and sufficiency of
     $P_M \mathbin{\square} r \le 0$ for `CMQd` on Banach spaces.
3. **Type `(NI)`, Sequence-Space Counterexamples, and Surjectivity (`TypeNI.lean`)**:
   - Using Hahn–Banach shift-invariant generalized limits (`SequenceSpace.exists_isBanachLimit`
     in `PaperLib.Analysis.SequenceSpace.BanachLimit`) and the `TauCeti` dualities
     $(\ell_1)^* \simeq \ell_\infty$ and $(c_0)^* \simeq \ell_1$, we formalize the tail operator
     $T \colon \ell_1 \to \ell_\infty$, prove $G(T)$ is maximally monotone but not of type `(NI)`,
     and construct $U \colon \ell_1 \to c_0$ whose inverse graph $U^{-1} \subseteq c_0 \times \ell_1$
     is maximally monotone of type `(NI)` while $(U^{-1})^\sharp \simeq G(T)$ is maximally monotone
     yet not of type `(NI)`.
   - From exact infimal-convolution attainment, we deduce nonreflexive surjectivity decompositions
     for $S^\sharp + \mathbb{J}$ and $(S^\sharp)^{-1} + \mathbb{J}^{-1}$ (modeled with
     `TauCeti.dualitySet ℝ`) and specialize to Rockafellar's surjectivity theorem on reflexive
     spaces.
4. **Monotone Linear Subspaces & Adjoints (`LinearSubspaces.lean`)**:
   - Via the Brøndsted–Rockafellar theorem (`PaperLib.Analysis.Convex.BrondstedRockafellar`) and
     Moreau–Rockafellar sum subdifferentiation applied to $g_d = q + \mathbb{I}_{V - d}$, we prove
     automatic maximal monotonicity of $V$ and its skew-adjoint $V^{\mathbb{A}}$ when both lie in
     $\mathcal{CML}$, the five-way type-`(NI)` equivalence for $V \in \mathcal{CML}(B)$, and the
     reflexive Brezis–Browder theorem.
5. **Biconjugate Nets, Gossez Extensions, Type `(D)`, and Type `(WD)` (`BiconjugateNets.lean`,
   `Equivalences.lean`)**:
   - Using the Fitzpatrick–Simons biconjugate formula for finite pointwise maxima of convex
     functions (`PaperLib.Analysis.Convex.MaxBiconjugate`), we construct directed nets
     $b_\alpha \in B$ satisfying $\limsup_\alpha f_0(b_\alpha) \le f_0^{**}(\widetilde{L} b^*)$,
     $L b_\alpha \to b^*$ in $\mathcal{T}_{\mathcal{NW}} = \text{norm} \times w(E^{**}, E^*)$,
     $\limsup_\alpha \|b_\alpha\| \le \|b^*\|$, and $q(b_\alpha) \to \widetilde{q}(b^*)$.
   - Combining this net theorem with the ten-way characterization of $b^* \in M^\sharp$ for `CMQd`
     sets yields the equivalence of quasidensity, `CMQd`, type `(NI)`, $F_M \ge 0$,
     $P_M \mathbin{\square} r \le 0$, $(F_M \mathbin{\square} \widetilde{r}) \circ L \ge 0$,
     type `(D)`, and type `(WD)` for maximally monotone subsets of $B$, subsuming Gossez's
     surjectivity theorem and Marques Alves–Svaiter's equivalence.

## Section-to-Module Mapping

| Paper Section & Labels (`FacesArx07.tex`) | Module | Key Lean Declarations |
|:--- |:--- |:--- |
| §2 Banach space notation | `Preliminaries.lean` | `Papers.arxiv_2407_00479.IsPC`, `Papers.arxiv_2407_00479.IsPCLSC`, `Papers.arxiv_2407_00479.simonsConj`, `Papers.arxiv_2407_00479.simonsBiconj`, `Papers.arxiv_2407_00479.fenchel_moreau_bidual`, `Papers.arxiv_2407_00479.simonsBiconj_simonsL_simonsL` |
| §3 $q$, $L$ and $r$ (`\label{RLsec}`, `\eqref{not1}`–`\eqref{qcont}`) | `Preliminaries.lean` | `Papers.arxiv_2407_00479.PrimalDualProd`, `Papers.arxiv_2407_00479.primalDualPairing`, `Papers.arxiv_2407_00479.primalDualDualEquiv`, `Papers.arxiv_2407_00479.simonsQ`, `Papers.arxiv_2407_00479.simonsL`, `Papers.arxiv_2407_00479.simonsR`, `Papers.arxiv_2407_00479.simonsQ_weighted_parallelogram`, `Papers.arxiv_2407_00479.simonsQ_parallelogram`, `Papers.arxiv_2407_00479.continuous_simonsQ` |
| §4 Monotone, Quasidense and `CMQd` sets | `Preliminaries.lean`, `TypeNI.lean`, `Equivalences.lean` | `Papers.arxiv_2407_00479.IsMonotoneSubset`, `Papers.arxiv_2407_00479.IsMaximalMonotoneSubset`, `Papers.arxiv_2407_00479.IsQuasidense`, `Papers.arxiv_2407_00479.IsCMQd`, `Papers.arxiv_2407_00479.IsCMQd.isMaximalMonotoneSubset`, `Papers.arxiv_2407_00479.tailOpLp`, `Papers.arxiv_2407_00479.not_isQuasidense_tailOpDual` |
| §5 The function $P_M$ | `Potentials.lean` | `Papers.arxiv_2407_00479.simonsP`, `Papers.arxiv_2407_00479.lowerSemicontinuous_simonsP`, `Papers.arxiv_2407_00479.IsMaximalMonotoneSubset.infimalConv_simonsP_simonsQ_eq_zero`, `Papers.arxiv_2407_00479.IsMaximalMonotoneSubset.neg_simonsQ_sub_le_two_simonsP`, `Papers.arxiv_2407_00479.IsMaximalMonotoneSubset.norm_sub_norm_sq_le_simonsP_simonsR`, `Papers.arxiv_2407_00479.IsMaximalMonotoneSubset.iInf_norm_sub_sq_le_four_simonsP`, `Papers.arxiv_2407_00479.IsMaximalMonotoneSubset.isCMQd_of_infimalConv_simonsP_simonsR_nonpos` |
| §6 $\widetilde{q}$, $\widetilde{L}$ and $\widetilde{r}$ (`\label{RLTsec}`, `\eqref{not3}`–`\eqref{not9}`) | `Preliminaries.lean` | `Papers.arxiv_2407_00479.simonsQ_simonsL_sub_combo`, `Papers.arxiv_2407_00479.primalDualPairing_simonsL_simonsL`, `Papers.arxiv_2407_00479.simonsQ_simonsL`, `Papers.arxiv_2407_00479.simonsR_simonsL`, `Papers.arxiv_2407_00479.simonsQ_simonsL_sub` |
| §7 The function $F_M$ | `Potentials.lean` | `Papers.arxiv_2407_00479.simonsF`, `Papers.arxiv_2407_00479.simonsPhi`, `Papers.arxiv_2407_00479.IsMaximalMonotoneSubset.isPCLSC_simonsPhi`, `Papers.arxiv_2407_00479.IsMaximalMonotoneSubset.simonsConj_simonsPhi`, `Papers.arxiv_2407_00479.IsMaximalMonotoneSubset.simonsBiconj_simonsPhi_simonsL`, `Papers.arxiv_2407_00479.IsMaximalMonotoneSubset.simonsP_eq_neg_infimalConv_simonsF_simonsQ_simonsL`, `Papers.arxiv_2407_00479.simonsConj_halfNormSubSq`, `Papers.arxiv_2407_00479.IsMaximalMonotoneSubset.infimalConv_simonsP_simonsR_eq`, `Papers.arxiv_2407_00479.IsMaximalMonotoneSubset.isExactInfimalConv_simonsF_simonsR_simonsL`, `Papers.arxiv_2407_00479.IsMaximalMonotoneSubset.isCMQd_of_simonsF_nonneg` |
| §8 The function $G_M$ | `Potentials.lean` | `Papers.arxiv_2407_00479.simonsG`, `Papers.arxiv_2407_00479.simonsG_simonsL`, `Papers.arxiv_2407_00479.IsMaximalMonotoneSubset.simonsG_le_simonsF`, `Papers.arxiv_2407_00479.gossezExt`, `Papers.arxiv_2407_00479.IsMaximalMonotoneSubset.preimage_simonsL_gossezExt` |
| §9 Type `(NI)` | `Potentials.lean`, `TypeNI.lean` | `Papers.arxiv_2407_00479.IsTypeNI`, `Papers.arxiv_2407_00479.isMaximalMonotoneSubset_linearMapGraph`, `Papers.arxiv_2407_00479.isMaximalMonotoneSubset_tailOpDual`, `Papers.arxiv_2407_00479.not_isTypeNI_tailOpDual`, `Papers.arxiv_2407_00479.IsTypeNI.combo_simonsG_add_simonsQ_nonneg`, `Papers.arxiv_2407_00479.IsMaximalMonotoneSubset.isMaximalMonotoneSubset_gossezExt`, `Papers.arxiv_2407_00479.isTypeNI_of_surjective`, `Papers.arxiv_2407_00479.tailOpC0InvGraph`, `Papers.arxiv_2407_00479.isTypeNI_tailOpC0InvGraph`, `Papers.arxiv_2407_00479.not_isTypeNI_gossezExt_tailOpC0InvGraph`, `Papers.arxiv_2407_00479.IsMaximalMonotoneSubset.exists_mem_gossezExt_simonsR_eq_zero`, `Papers.arxiv_2407_00479.exists_mem_gossezMultifun_add_dualitySet`, `Papers.arxiv_2407_00479.opRange_opInv_gossezMultifun_add_opInv_dualitySet_eq_univ`, `Papers.arxiv_2407_00479.IsMaximalMonotoneSubset.isTypeNI_of_reflexive`, `Papers.arxiv_2407_00479.rockafellar_surjectivity_of_reflexive` |
| §10 Linear subspaces and their adjoints | `LinearSubspaces.lean` | `Papers.arxiv_2407_00479.IsClosedMonotoneSubspace`, `Papers.arxiv_2407_00479.IsMaximalMonotoneSubspace`, `Papers.arxiv_2407_00479.skewPairing`, `Papers.arxiv_2407_00479.adjointSubspace`, `Papers.arxiv_2407_00479.simonsRho`, `Papers.arxiv_2407_00479.subspaceQuadPotential`, `Papers.arxiv_2407_00479.IsClosedMonotoneSubspace.mem_simonsSubdiff_subspaceQuadPotential_iff`, `Papers.arxiv_2407_00479.exists_mem_simonsSubdiff_norm_le`, `Papers.arxiv_2407_00479.exists_mem_simonsSubdiff_norm_le_three_and_pairing_le`, `Papers.arxiv_2407_00479.IsClosedMonotoneSubspace.isMaximalMonotoneSubspace_of_adjoint`, `Papers.arxiv_2407_00479.IsClosedMonotoneSubspace.isMaximalMonotoneSubspace_adjointSubspace`, `Papers.arxiv_2407_00479.IsClosedMonotoneSubspace.tfae_adjoint_typeNI`, `Papers.arxiv_2407_00479.brezis_browder_of_reflexive` |
| §11 Two sets of equivalences | `Equivalences.lean` | `Papers.arxiv_2407_00479.IsQuasidense.isTypeNI`, `Papers.arxiv_2407_00479.IsMaximalMonotoneSubset.tfae_quasidense`, `Papers.arxiv_2407_00479.IsCMQd.tfae_mem_gossezExt`, `Papers.arxiv_2407_00479.IsCMQd.mem_gossezExt_iff_simonsBiconj_simonsPhi_eq` |
| §12 Limiting results for certain biconjugates | `BiconjugateNets.lean` | `Papers.arxiv_2407_00479.primalHalfNormSq`, `Papers.arxiv_2407_00479.dualShiftHalfNormSq`, `Papers.arxiv_2407_00479.primalLinearEval`, `Papers.arxiv_2407_00479.simonsBiconj_primalHalfNormSq_simonsL`, `Papers.arxiv_2407_00479.exists_forall_le_simonsBiconj_simonsL_add_inv`, `Papers.arxiv_2407_00479.tnwTopology`, `Papers.arxiv_2407_00479.exists_net_simonsBiconj_simonsL` |
| §13 Type `CMQd`, type `(D)` and type `(WD)` | `Equivalences.lean` | `Papers.arxiv_2407_00479.IsCMQd.exists_net_gossezExt`, `Papers.arxiv_2407_00479.IsTypeD`, `Papers.arxiv_2407_00479.IsTypeWD`, `Papers.arxiv_2407_00479.IsMaximalMonotoneSubset.tfae_cmqd_typeD_typeWD`, `Papers.arxiv_2407_00479.IsMaximalMonotoneSubset.isTypeNI_iff_isTypeD`, `Papers.arxiv_2407_00479.IsMaximalMonotoneSubset.tfae_quasidense_all`, `Papers.arxiv_2407_00479.opRange_opInv_gossezMultifun_add_opInv_dualitySet_eq_univ_of_isTypeD`, `Papers.arxiv_2407_00479.isTypeD_tailOpC0InvGraph`, `Papers.arxiv_2407_00479.not_isTypeD_gossezExt_tailOpC0InvGraph` |

## Reusable `PaperLib` Module Added

- `PaperLib.Analysis.Convex.MaxBiconjugate`: Fitzpatrick–Simons biconjugate formula $(f_0 \vee \bigvee_{i=1}^k f_i)^{**} = f_0^{**} \vee \bigvee_{i=1}^k f_i^{**}$ for proper convex lower semicontinuous $f_0$ and continuous convex $f_1, \dots, f_k$ on locally convex spaces, simultaneous primal $\varepsilon$-approximation, and hypothesis-sharpness counterexamples.

## Verification

From the repository root:

```bash
lake build --no-ansi -q PaperLib.Analysis.Convex.MaxBiconjugate 'Papers.arxiv_2407_00479'
lake exe runLinter --no-build PaperLib.Analysis.Convex.MaxBiconjugate 'Papers.arxiv_2407_00479'
lake exe module-system PaperLib.Analysis.Convex.MaxBiconjugate 'Papers.arxiv_2407_00479'
lake exe axioms --module 'Papers.arxiv_2407_00479'
```
