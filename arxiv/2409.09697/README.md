# Adding Abraham Clubs and $\alpha$-Properness (`arXiv:2409.09697v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Mohammad Golshani and Rouholah Hoseini Naveh, *"Adding Abraham clubs and $\alpha$-properness"* (`arXiv:2409.09697v1`), constructed under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms and zero `sorry`s.

## Source & Attribution

- **Title**: *Adding Abraham clubs and $\alpha$-properness*
- **Author(s)**: Mohammad Golshani, Rouholah Hoseini Naveh
- **Copyright**: Copyright © 2024 Mohammad Golshani, Rouholah Hoseini Naveh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.09697 (`arXiv:2409.09697v1`); arXiv math.LO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source text**: `main.tex` (`arXiv:2409.09697v1`, dated 2024-09-15).
- **Coverage**: Formalizes all definitions, claims, lemmas, and theorems across Sections 1–3 of the paper:
  - **Section 1 (Preliminaries)**: strongly $(N, \mathbb{P})$-generic conditions, strongly proper forcing, Lemma 1.3 (strong properness $\implies$ properness, stationary preservation, countable ground covering, and non-collapse of $\aleph_1$), $\alpha$-towers over $(H(\lambda), \in, \lhd^*)$, $\alpha$-properness, and $<\alpha$-properness.
  - **Section 2 (Finite-condition Abraham forcing $\mathbb{P}$)**: `FiniteAbrahamCond` (`finiteAbrahamPoset`, `finiteAbrahamLe`), ordinal-height extension (Claim 2.3), generic club addition in $\omega_1$ (Lemma 2.2, in `Forcing.RegularOpenAlgebra` via `ZFSet.bvOrdSetName` and for generic filters via `finiteAbrahamClubDenseFamily`), restriction and amalgamation (Claims 2.5–2.6), strong properness and properness of $\mathbb{P}$ (Lemma 2.4), failure of $\omega$-properness and $\omega$-tower genericity (Lemma 2.7), and non-trivial condition witnesses.
  - **Section 3 (General forcing $\mathbb{P}[\alpha]$)**: `GeneralAbrahamCond` (`generalAbrahamPoset`, `generalAbrahamLe`), generic club addition (Lemma 3.2), master $\beta$-tower extension $p' \le p$ for $\beta < \alpha$ (Lemma 3.4) satisfying $(\ast)^{\beta, \mathcal{N}}_{p'}$ (strong genericity at non-limit stages via Claims 3.6–3.7 and Lemma 3.5, and limit-step preservation via Lemma 3.8), $<\alpha$-properness, strong properness, properness, failure of $\alpha$-properness (Lemma 3.9), the combined separation theorem `generalAbraham_lt_alpha_proper_and_not_alpha_proper` (Theorem 3.3), joint tower/condition non-vacuity witnesses, and the $\alpha = \omega^2$ specialization.

## Formalization Notes

1. **Infinite additively indecomposable ordinals $\omega \le \alpha < \omega_1$ (`main.tex:82, 96, 99, 101, 205–207, 219, 231–232, 314–315`, `arXiv:2409.09697v1`)**:
   Following the standard set-theoretic convention for $\alpha$-properness separations, Section 3 is formalized under `Papers.arxiv_2409_09697.IsInfAddIndecomposableCountable α` ($\omega \le \alpha < \omega_1$ closed under ordinal addition). Under the literal predicate `Ordinal.IsPrincipal (· + ·)`, the finite ordinals $\alpha = 0$ and $\alpha = 1$ also satisfy additive indecomposability (`Papers.arxiv_2409_09697.isPrincipal_add_zero`, `Papers.arxiv_2409_09697.isPrincipal_add_one`), but exhibit degenerate behavior:
   - For $\alpha = 0$: `GeneralAbrahamCond 0` is empty (`Papers.arxiv_2409_09697.isEmpty_generalAbrahamCond_zero`), `generalAbrahamPoset 0 = ∅` (`Papers.arxiv_2409_09697.generalAbrahamPoset_zero_eq_empty`), and no `Order.PFilter` exists on $\mathbb{P}[0]$ (`Papers.arxiv_2409_09697.isEmpty_pfilter_generalAbraham_zero`), so $\mathbb{P}[0]$ is vacuously $0$-proper (`Papers.arxiv_2409_09697.isZFAlphaProper_generalAbraham_zero`).
   - For $\alpha = 1$: every condition $p \in \mathbb{P}[1]$ has top index $\gamma_p = 0$ (`Papers.arxiv_2409_09697.generalAbrahamCond_one_len_eq_zero`), so every extension $q \le p$ has `q.models 0 = p.models 0` (`Papers.arxiv_2409_09697.generalAbrahamCond_one_models_zero_eq_of_le`). Consequently, height extension, density of $D_\gamma$, and generic club cofinality fail (`Papers.arxiv_2409_09697.not_exists_extension_gt_ordHeight_generalAbraham_one`, `Papers.arxiv_2409_09697.not_isZFDenseOpen_abrahamUnboundedZFDense_one`, `Papers.arxiv_2409_09697.not_isClub_abrahamGenericClub_one`), while every $p \in \mathbb{P}[1] \cap N$ is strongly $(N, \mathbb{P}[1])$-generic (`Papers.arxiv_2409_09697.isZFStrongGeneric_generalAbraham_one`) and $\mathbb{P}[1]$ is $\beta$-proper for every $\beta < \omega_1$ (`Papers.arxiv_2409_09697.isZFAlphaProper_generalAbraham_one`).
2. **Singleton side conditions in the master $\beta$-tower extension (`main.tex:252`)**:
   Line 252 writes $f_{p'}(M^{p'}_{\gamma_p + 1 + \zeta}) = f_{p'}(N_\zeta) = \delta_{N_\zeta} + 1$, whereas Definition 3.1 (line 212) requires each $f_{p'}(M^{p'}_\xi)$ to be a finite subset of $M^{p'}_{\xi + 1}$ (or of $H(\omega_1)$ at the top index), and under the von Neumann encoding $\omega \le \delta_M$ makes $\delta_M + 1$ an infinite set (`Papers.arxiv_2409_09697.not_finite_ordHeight_add_one_of_mem_countableElemSubmodels`, `Papers.arxiv_2409_09697.not_finite_ordHeight_add_one_of_isAlphaTower`). Following line 333 of `main.tex`, `towerExtension` and `alphaTowerExtension` assign the singleton $\{(\delta_{N_\zeta} + 1).\mathrm{toZFSet}\}$.
3. **Top index of the concatenated sequence $\mathcal{M}_{p'}$ (`main.tex:261`)**:
   Line 261 states that $\mathcal{M}_{p'}$ has length $\gamma_p + \beta$. Since $\mathcal{M}_p = \langle M^p_\xi : \xi \le \gamma_p \rangle$ is indexed through $\gamma_p$ and $N_\zeta$ ($\zeta \le \beta$) is placed at $\gamma_p + 1 + \zeta$ (line 252), the concatenated sequence has top index $\gamma_p + 1 + \beta$ (order type $\gamma_p + 1 + \beta + 1$), which differs from $\gamma_p + \beta$ for all $\beta < \omega$ (`Papers.arxiv_2409_09697.add_one_add_ne_add_of_lt_omega0`, `Papers.arxiv_2409_09697.add_one_add_add_one_ne_add`, `Papers.arxiv_2409_09697.alphaTowerExtension_len_ne_add_of_lt_omega0`) and remains strictly below $\alpha$ by `IsInfAddIndecomposableCountable.add_one_add_lt`.
4. **Ambient $H(\lambda)$-towers vs. $H(\omega_1)$-projections (`main.tex:197, 248, 250`)**:
   Lines 197 and 248–250 speak of towers of elements of $\mathcal{S}$ containing $\mathbb{P} \in N_0$ or $\mathbb{P}[\alpha] \in N_0$. Every $M \in \mathcal{S}$ satisfies $M \subseteq H(\omega_1)$, whereas `finiteAbrahamPoset` and `generalAbrahamPoset α` ($\alpha > 0$) lie outside $H(\omega_1)$ (`Papers.arxiv_2409_09697.finiteAbrahamPoset_notMem_of_mem_countableElemSubmodels`, `Papers.arxiv_2409_09697.alphaTower_notMem_countableElemSubmodels_of_finiteAbrahamPoset_mem`, `Papers.arxiv_2409_09697.generalAbrahamPoset_notMem_of_mem_countableElemSubmodels`, `Papers.arxiv_2409_09697.alphaTower_notMem_countableElemSubmodels_of_generalAbrahamPoset_mem`). Following Definitions 1.4–1.5, towers $\mathcal{N} = \langle N_\zeta : \zeta \le \beta \rangle$ are taken over $H(\lambda)$ for $\lambda \ge \aleph_1$ (allowing $\mathbb{P}, \mathbb{P}[\alpha], \dot{C} \in N_0$), and in Section 3 `alphaTowerExtension` appends the projected $\mathcal{S}$-tower $\langle N_\zeta \cap H(\omega_1) : \zeta \le \beta \rangle$ via `Papers.arxiv_2409_09697.isSubmodelTower_inter_of_isAlphaTower`.
5. **Non-limit stage $\zeta = 0$ in $(\ast)^{\beta, \mathcal{N}}_{p'}$ (`main.tex:239`)**:
   Clause (a) on line 239 says "successor ordinal", whereas lines 253 and 266 (Lemma 3.5) include all non-limit ordinals (covering $\zeta = 0$ as well). The formalization quantifies over all `¬ Order.IsSuccLimit ζ` ($\zeta \le \beta$).

## Module Map

### Paper Formalization (`Papers.arxiv_2409_09697`)

- `Papers/arxiv_2409_09697.lean` — Top-level export module.
- `Papers/arxiv_2409_09697/FiniteAbraham.lean` — Finite-condition Abraham forcing $\mathbb{P}$, club addition, strong properness, and failure of $\omega$-properness.
- `Papers/arxiv_2409_09697/StrongProperAndFiniteClub.lean` — Section 1 recalls, Lemma 1.3 (strong properness $\implies$ properness and non-collapse of $\aleph_1$), Section 2 generic-filter club density family, $\omega$-tower non-genericity, and non-triviality witnesses.
- `Papers/arxiv_2409_09697/GeneralAbrahamDefs.lean` — `IsInfAddIndecomposableCountable`, `GeneralAbrahamCond`, ZFC encoding of $\mathbb{P}[\alpha]$, height extension, and generic club addition.
- `Papers/arxiv_2409_09697/GeneralAbrahamTower.lean` — `IsSubmodelTower`, $H(\omega_1)$ projection of `ZFSet.IsAlphaTower`, first-order prefix definability, and limit-step preservation.
- `Papers/arxiv_2409_09697/GeneralAbrahamExtension.lean` — Condition concatenation (`GeneralAbrahamCond.concat`) and master $\beta$-tower extensions (`towerExtension`, `alphaTowerExtension`).
- `Papers/arxiv_2409_09697/GeneralAbrahamImproper.lean` — Gap existence via indecomposability, submodel insertion, refutation of $\alpha$-tower genericity, and failure of $\alpha$-properness.
- `Papers/arxiv_2409_09697/GeneralAbrahamProper.lean` — Truncation/amalgamation, strong genericity at non-limit stages, $(\ast)^{\beta, \mathcal{N}}_{p'}$, $<\alpha$-properness, strong properness, and the combined main theorem `generalAbraham_lt_alpha_proper_and_not_alpha_proper`.
- `Papers/arxiv_2409_09697/AlphaProperSeparationWitnesses.lean` — Explicit `IsAlphaTower` limit-step recall (Lemma 3.8), $\alpha = 0, 1$ generic-filter club refutations, joint tower/condition non-vacuity witnesses, and the $\alpha = \omega^2$ separation specialization.

### Reusable Set-Theoretic Foundations (`PaperLib.SetTheory.IteratedProperForcing.AlphaProper`)

- `PaperLib/SetTheory/IteratedProperForcing/AlphaProper/HereditarySubmodel.lean` — Countable elementary submodels of $(H(\lambda), \in, \lhd^*)$ and $\mathcal{S}$, ordinal heights, $H(\omega_1)$ intersection projections, and Skolem clubs.
- `PaperLib/SetTheory/IteratedProperForcing/AlphaProper/Tower.lean` — $\alpha$-towers `ZFSet.IsAlphaTower` over $(H(\lambda), \in, \lhd^*)$, continuity, existence, and witnesses.
- `PaperLib/SetTheory/IteratedProperForcing/AlphaProper/ForcingModel.lean` — Top-free set-theoretic forcing preorders, strong genericity, strong properness, properness, $\aleph_1$-preservation, and `ZFSet.bvOrdSetName`.
- `PaperLib/SetTheory/IteratedProperForcing/AlphaProper/AlphaProperness.lean` — `ZFSet.IsZFTowerGeneric`, `ZFSet.IsZFAlphaProper`, `ZFSet.IsZFLtAlphaProper`, and tower limit-step preservation.
