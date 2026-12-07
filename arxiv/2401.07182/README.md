# Erroneous Proofs of the Wildness of Some Automorphisms of Free Metabelian Lie Algebras

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ualbai Umirbaev, *"Erroneous proofs of the wildness of some automorphisms of free metabelian Lie algebras"* (`arXiv:2401.07182v2`, submitted `2024-01-13`, `main.tex` compiled lines 1–672 prior to `\end{document}`).

## Formalization Notes

Formalization target: `main.tex` (lines 1–672 before `\end{document}`; `arXiv:2401.07182v2`, `2024-01-13`).

### 1. Statement Discrepancies in the Compiled Source

#### 1.1 Unqualified application of `[BD93-2]` at `main.tex:455` in rank `4`, characteristic `3` (`arXiv:2401.07182v2`)

- **Source text (`main.tex:455-460`)**: For any field $K$ and rank $n \ge 4$, the paper cites Bryant and Drensky `[BD93-2]` (*Canad. J. Math.* 45 (1993), 1135–1154, proved over fields of characteristic $0$) to assert the existence of a tame automorphism $\overline{\phi} \in \mathrm{TAut}(M_n) \cap \mathrm{IAut}_3(M_n)$ satisfying $\overline{\phi}^{-1}\psi \in \mathrm{IAut}_4(M_n)$, where $\psi = (x_1 + [[x_1, [x_2, x_3]], x_4], x_2, \ldots, x_n)$.
- **Note**: The existence of such a tame approximation $\overline{\phi}$ holds unconditionally for $n \ge 5$ over arbitrary commutative rings (including characteristic $3$) and for $n = 4$ whenever $3$ is invertible ($\mathrm{char}\,K \neq 3$), but **fails** when $n = 4$ and $\mathrm{char}\,K = 3$.
- **Formalized repair and counterexample**:
  - `Papers.arxiv_2401_07182.exists_tame_approx_ozkurtEkiciPsi_of_five_le` (`Section3Witness.lean`): proves existence for all `5 ≤ n` over any `[CommRing K]` via an explicit `3`-commutator product of shears.
  - `Papers.arxiv_2401_07182.exists_tame_approx_ozkurtEkiciPsi_fin_four_of_isUnit_three` (`Section3Witness.lean`): proves existence for `n = 4` whenever `IsUnit (3 : K)` via an explicit `4`-term commutator product.
  - `Papers.arxiv_2401_07182.exists_tame_approx_ozkurtEkiciPsi` (`Section3.lean`): states the sharp combined theorem under `(hchar : 5 ≤ n ∨ ¬ CharP K 3)`.
  - `Papers.arxiv_2401_07182.not_exists_tame_approx_ozkurtEkiciPsi_fin_four_char_three` (`Section3Obstruction.lean`): constructs a mod-`3` cubic divergence invariant (`prefixInv` / `modThreeInvI123`) vanishing on all tame automorphisms in `TAut(M₄) ∩ IAut₃(M₄)` over any `[Field K] [CharP K 3]`, while evaluating to `-2 ≠ 0` on `ψ`. Consequently, `[OE, Theorem 4.1]` is still refuted by `exists_ozkurtEkici_trace_counterexample` under `5 ≤ n ∨ ¬ CharP K 3`.

#### 1.2 Factor-count notation in (4) (`main.tex:375`) and generator indexing (`arXiv:2401.07182v2`)

- **Source text (`main.tex:375`)**: The display equation `(E + Φ₁ Ψ₁) … (E + Φ_n Ψ_n) = E - Y ∂(z)` reuses the algebra rank symbol `n` for the number of rank-`1` factors in a general product.
- **Formalization note**: `tame_expAd_implies_prod_vecMulVec_eq` (`Section2.lean`) quantifies over an arbitrary finite `List` of conjugate shear factors rather than tying factor count to the rank `n`. Throughout all modules, the $n$ free generators are $0$-indexed on `Fin n` (`0, …, n - 1` in place of `x₁, …, xₙ`).

### 2. External Literature Arguments Analyzed in the Source Paper

For clarity, a central aim of `arXiv:2401.07182v2` is to analyze gaps in external published arguments rather than endorse them; these external claims are formalized faithfully as objects of analysis and counterexample:
- `[BN, Theorem 2]` (`main.tex:268-270`, Remark 1): `jacobianGL` is injective (`lemma1_jacobian_injective`) but not surjective onto `GL_n(U(Y_n))` (`remark1_jacobianGL_not_surjective`, `remark1_jacobianGL_not_surjective_of_two_ne_zero`), since every image satisfies `(J(φ) - 1) *ᵥ X = 0` (`jacobianGL_sub_one_mulVec_X`).
- `[BN, Theorem 4]` (`main.tex:370-419`, Theorem 1): the reduced equation (8) (`main.tex:415`) retains `λ₂₁ Ψ₁`, shown nonzero on concrete rank-`3` conjugate shears in `bn_triangular_step_counterexample` (`Section2.lean`).
- `[OE, Theorem 4.1]` (`main.tex:428-482`): refuted under `5 ≤ n ∨ ¬ CharP K 3` by `exists_ozkurtEkici_trace_counterexample` (`Section3.lean`).

## Source & Attribution

- **Title**: *Erroneous proofs of the wildness of some automorphisms of free metabelian Lie algebras*
- **Author(s)**: Ualbai Umirbaev
- **Copyright**: Copyright © 2024 Ualbai Umirbaev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.07182 (`arXiv:2401.07182v2`); arXiv math.RA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizations in `Papers/arxiv_2401_07182/` and the supporting library modules `PaperLib/Algebra/Lie/FreeMetabelian/*.lean` are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with **zero `sorry`s** and **zero megatheorems**.

In particular:
- The cited Bryant–Drensky trace obstruction `[BD93-1, Theorem 3.7]` is proved directly in `PaperLib.Algebra.Lie.FreeMetabelian.TraceObstruction` over arbitrary fields (characteristic `0` directly via formal logarithmic derivatives, and prime characteristic `p > 0` via Witt vector lifts and $p$-adic valuation scaling).
- The degree-`4` tame approximation $\overline{\phi} \in \mathrm{TAut}(M_n) \cap \mathrm{IAut}_3(M_n)$ satisfying $\overline{\phi}^{-1}\psi \in \mathrm{IAut}_4(M_n)$ (cited from `[BD93-2]` at `main.tex:455`) is constructed explicitly via shear-automorphism commutators unconditionally for $n \ge 5$ over any commutative ring and for $n = 4$ whenever $3$ is invertible (`char K ≠ 3`), while `not_exists_tame_approx_ozkurtEkiciPsi_fin_four_char_three` proves that no such tame approximation exists in the exceptional case `(n = 4, CharP K 3)` (documented in `## Formalization Notes`).
- Generators `x₁, …, xₙ` (`1`-based in `main.tex`) are indexed on `Fin n` (`0`-based: `0, …, n - 1`).

## Formalization Contents

### Paper Modules (`Papers/arxiv_2401_07182/`)
- **`Papers/arxiv_2401_07182.lean`**: Root entry module re-exporting all formalization modules.
- **`Papers/arxiv_2401_07182/Section1.lean`** (`main.tex:108-194`): Free metabelian Lie algebra generators (`metabelianGen`), wildness predicate (`IsWildAutomorphism`), adjoint index-`2` nilpotency (`ad_sq_eq_zero`), inner exponential automorphisms (`expAd`), rank-`2` isomorphism `TAut(M₂) ≃* GL₂(K)` (`tameAutFinTwoMulEquivGL`) and inner wildness (`inner_aut_isWild_fin_two`, `inner_bracket_isWild_fin_two`), Bryant–Drensky density (`BryantDrenskyDensityProperty`), and Problem 1 (`Problem1Statement`).
- **`Papers/arxiv_2401_07182/Section2.lean`** (`main.tex:196-420`): Shmel'kin's wreath embedding (`§2.1`), Fox derivatives (1), chain rule (2), Lemma 1 (`lemma1_jacobian_injective_antiHom`), Remark 1 non-surjectivity of `jacobianGL` (`remark1_jacobianGL_not_surjective`), shear Jacobian and Lemma 2 (`lemma2_conj_shearAut`), inner Jacobian (3) (`equation_f3`), 3-factor equations (4)–(8) and conjugation identity (`rankOne_conjugation_identity`), plus an explicit rank-`3` counterexample (`bn_triangular_step_counterexample`) showing the omitted summand `λ₂₁ Ψ₁` in `[BN]` is nonzero.
- **`Papers/arxiv_2401_07182/Section3Witness.lean`** (`main.tex:424-460`): Degree-filtration Jacobian criteria, the Özkurt–Ekici automorphism `ozkurtEkiciPsi`, and explicit commutator witnesses proving `exists_tame_approx_ozkurtEkiciPsi_of_five_le` (`5 ≤ n`, arbitrary `CommRing K`) and `exists_tame_approx_ozkurtEkiciPsi_fin_four_of_isUnit_three` (`n = 4`, `IsUnit (3 : K)`).
- **`Papers/arxiv_2401_07182/Section3Obstruction.lean`** (`main.tex:455`): Proof of `not_exists_tame_approx_ozkurtEkiciPsi_fin_four_char_three` via a cubic mod-`3` divergence invariant showing `(n = 4, CharP K 3)` admits no tame degree-`4` approximation to `ψ`.
- **`Papers/arxiv_2401_07182/Section3.lean`** (`main.tex:455-483`): Unified tame approximation (`exists_tame_approx_ozkurtEkiciPsi`), free Lie lift (`exists_freeLie_lift_ozkurtEkiciApprox`), Bryant–Drensky trace contradiction (`ozkurtEkici_trace_in_commutatorSubspace`, `ozkurtEkici_sum_leftFoxDeriv_v_not_mem_commutatorSubspace`), and the main Section 3 counterexample (`exists_ozkurtEkici_trace_counterexample`) refuting `[OE, Theorem 4.1]`.

### Reusable Algebra Library Modules (`PaperLib/Algebra/Lie/FreeMetabelian/`)
- `Defs`, `FoxDeriv`, `Tame`, `Shmelkin`, `Jacobian`, `CyclicTrace`, `FreeLieJacobian`, and `TraceObstruction`: free metabelian Lie algebras `L / L''`, grading and `IAut` congruence filtration, associative Fox derivatives and Jacobians, tame automorphism groups and lifting from `Mₙ` to `Lₙ`, Shmel'kin's wreath product embedding and metabelian Fox Jacobian, cyclic-word trace criteria in `U(Lₙ)`, free Lie Jacobian factorization on `TAut ∩ IAut₁`, and the characteristic-free Bryant–Drensky trace obstruction `[BD93-1, Theorem 3.7]`.
