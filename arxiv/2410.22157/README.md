# A Quantum Cloning Game with Applications to Quantum Position Verification

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *A quantum cloning game with applications to quantum position verification* (`arXiv:2410.22157`) by Llorenç Escolà-Farràs, Léo Colisson Palais, and Florian Speelman.

## Source & Attribution

- **Title**: *A quantum cloning game with applications to quantum position verification*
- **Author(s)**: Llorenç Escolà-Farràs, Léo Colisson Palais, Florian Speelman
- **Copyright**: Copyright © 2024 Llorenç Escolà-Farràs, Léo Colisson Palais, Florian Speelman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.22157 (`arXiv:2410.22157v1`); DOI: https://doi.org/10.4230/LIPIcs.TQC.2025.2
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

All declarations live in `namespace Papers.arxiv_2410_22157` and are exported via `Papers/arxiv_2410_22157.lean`:

| Module | Summary |
| --- | --- |
| `Defs.lean` | Finite-dimensional CPTP `KrausChannel`, unitary `ℓ²` operator-norm invariance, variational spectral characterizations, `IsOrthProj`, and Stinespring unitary dilation (`KrausChannel.exists_unitary_dilation`). |
| `ProjectorNorms.lean` | Orthogonal permutations (`IsOrthogonalPerm`, `MutuallyOrthogonalPerms`), cyclic/XOR shift families, Lemma 10 (`norm_sum_orthProj_le`), and Lemma 12 counterexample (`norm_product_literal_false`) and repair (`norm_product_le`). |
| `CloningGame.lean` | `k`-party quantum cloning game `Ψ-QCG_k` and `QCG_k` (Definition 1, Theorem 3 `psiQCG_optimalWinProb_eq`, Theorem 2 `qcg_optimalWinProb_eq`, optimal state `optimalCloningState`, `k = 2` value `3/4`, and `k → ∞` limit `1/2`). |
| `ParallelCloning.lean` | `n`-parallel repetition `QCG_2^{\times n}` (Theorem 4 `parallelQCG2_optimalWinProb_bounds`: `(3/4)^n ≤ ω*(QCG_2^{\times n}) ≤ (1/2 + 1/(2√2))^n`). |
| `RoutingNoPE.lean` | `α`-soundness (Definition 5 `IsAlphaSound`), No-PE routing model (`RoutingNoPEAttack`), reduction to `QCG_2^{\times n}`, and Proposition 7 (`eprRouting_parallel_sound`, `isAlphaSound_eprRouting_parallel`). |
| `SingleRoundRouting.lean` | 1-round CPTP no-signalling (`trace_projRA_applyParallelChannels_congr`, `trace_projRB_applyParallelChannels_congr`) and Proposition 6 upper bound (`eprRouting_single_sound`, `isAlphaSound_eprRouting_single`). |
| `BB84RoutingSharp.lean` | Explicit teleportation attack (`teleportationRoutingAttack`) attaining `3/4` on EPR routing (`eprRoutingAcceptProb_teleportationAttack`) and `5/6` on literal BB84 routing (`bb84_ne_epr_routing`, `bb84Routing_not_three_fourths_sound`), plus the sharp 1-round literal BB84 No-PE optimum `1/2 + 1/(2√2)` (`bb84Routing_single_sound`, `bb84RoutingAcceptProb_phaseCovariantAttack`). |
| `UnruhReprog.lean` | Tensor isometry algebra (`tensorRightIsometry`, `tensorLeftIsometry`, `tensor_isometry_comm`) and Unruh's reprogrammable random-oracle lemma (Lemma 13 `unruh_reprogrammable_oracle`, `unruh_reprogrammable_oracle_bitstring`). |
| `RandomOracleQPV.lean` | Entangled QROM adversary model (`QROMRoutingAttack`), Theorem 8 (`qrom_eprRouting_sound`, `isAlphaSound_qrom_eprRouting`), and `Cslib.Crypto.Negligible` corollary (`qrom_soundness_negligible`). |
| `NonVacuity.lean` | Unconditional non-degenerate joint-hypothesis witnesses for all strategy structures, attack models, and main theorems. |

## Main Results

| Source Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2410_22157.*`) |
| --- | --- |
| Definition 1 (`\label{def:kpartyQCG}`, `L260-267`) | `PsiQCGStrategy`, `psiQCGWinProb`, `psiQCGOptimalWinProb` |
| Theorem 2 (`\label{thm:w_k_parties_EPR}`, `L274-288`) | `qcg_optimalWinProb_eq`, `qcg_winProb_optimalCloningState`, `qcg_optimalWinProb_two`, `tendsto_qcg_optimalWinProb`, `qcg_winProb_zeroProductState` |
| Theorem 3 (`\label{thm:bound_k_parties}`, `L291-295`) | `psiQCG_winProb_le`, `psiQCG_optimalWinProb_eq` |
| Theorem 4 (`\label{thm:optimal2QCGparallel}`, `L309-313`) | `parallelQCG2_winProb_le`, `parallelQCG2_productStrategy_winProb`, `parallelQCG2_optimalWinProb_bounds` |
| Definition 5 (`L337-339`) | `IsAlphaSound` |
| Proposition 6 (`\label{thm:routing_3/4}`, `L364-368`, EPR-purified) | `eprRouting_single_sound`, `isAlphaSound_eprRouting_single`, `eprRoutingAcceptProb_teleportationAttack` |
| Proposition 7 (`\label{thm:routing_n_parallel}`, `L370-373`, EPR-purified) | `eprRouting_parallel_sound`, `isAlphaSound_eprRouting_parallel` |
| Theorem 8 (`\label{thm:securityQPVinRO}`, `L380-386`, EPR-purified) | `qrom_eprRouting_sound`, `isAlphaSound_qrom_eprRouting`, `qrom_soundness_negligible` |
| Definition 9 & Remark 11 (`L489-490`, `L499-501`, `L573`) | `IsOrthogonalPerm`, `MutuallyOrthogonalPerms`, `cyclicShiftPerm`, `mutuallyOrthogonalPerms_cyclicShiftPerm`, `xorShiftPerm`, `mutuallyOrthogonalPerms_xorShiftPerm` |
| Lemma 10 (`\label{lem:sum_projectors}`, `L492-497`) | `norm_sum_orthProj_le`, `norm_sum_orthProj_fin_le` |
| Lemma 12 (`\label{lem:norm_product}`, `L503-505`, repaired) | `norm_product_le`, `norm_mul_le_of_le_proj` (counterexample to literal print: `norm_product_literal_false`) |
| Lemma 13 (`\label{unr14:reprogrammable}`, `L583-591`) | `unruh_reprogrammable_oracle`, `unruh_reprogrammable_oracle_bitstring` |

## Upstream Libraries Reused

This formalization builds directly on canonical definitions and theorems from `Mathlib`, `TauCeti`, `Cslib`, and `CslibFrontier`:

- `Mathlib.Analysis.CStarAlgebra.Matrix` (`Matrix.Norms.L2Operator`, `Matrix.l2_opNorm_conjTranspose_mul_self`, `Matrix.toEuclideanCLM`)
- `TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm` (`Matrix.PosSemidef.l2_opNorm_eq_eigenvalues₀_zero`)
- `CslibFrontier.Foundations.Quantum.{DensityMatrix,Bell,Measurement,Measurement.Overlap}` (`IsDensityMatrix`, `pureState`, `bell`, `ket`, `measureProb`, `abs_measureProb_sub_le_norm_sub`)
- `CslibFrontier.Foundations.LinearAlgebra.Matrix.{PosSemidefTrace,UnitaryGroup}` (`Matrix.PosSemidef.trace_mul_nonneg`, `Matrix.mem_unitaryGroup_iff_orthonormal_cols`)
- `CslibFrontier.Foundations.Data.BitString.Basic` (`Cslib.BitString`, `BitString.card`, `BitString.add_cancel_left`, `BitString.add_cancel_right`)
- `CslibFrontier.Computability.QueryComplexity.Quantum.ValueQueryUpdate` (`ValueState`, `valueOracle`, `addStep`, `runValue`, `querySlice`, `sum_sq_norm_querySlice`, `norm_runValue_update_sub_le`)
- `Cslib.Crypto.Negligible` & `Cslib.Foundations.Data.Nat.PolynomialBound` (`Cslib.Crypto.Negligible`, `Cslib.PolynomiallyBounded`)

## Formalization Notes

During formalization, two mathematical discrepancies in the compiled source `main.tex` (`arXiv:2410.22157`) were identified and formally resolved under standard Lean axioms:

1. **Order of factors in Lemma 12 (`\label{lem:norm_product}`, `main.tex:503-505`, `arXiv:2410.22157`)**:
   The printed statement writes `$A A^\dagger \succeq B^\dagger B \implies \|AL\| \ge \|BL\|$`, which differs by a conjugate-transpose swap from Tomamichel et al. (2013, Lemma 1). Under the literal printed hypothesis, the implication does not hold: taking $A = E_{01}$, $B = E_{00}$, and $L = E_{00}$ on $\mathbb{C}^2$ gives $A A^\dagger = E_{00} = B^\dagger B$ while $\|AL\| = 0 < 1 = \|BL\|$ (`Papers.arxiv_2410_22157.norm_product_literal_false`). Replacing $A A^\dagger \succeq B^\dagger B$ with $A^\dagger A \succeq B^\dagger B$ restores the theorem (`Papers.arxiv_2410_22157.norm_product_le`), and all downstream applications in the proof of Theorem 4 apply the lemma to orthogonal projectors (where $A^\dagger A = A A^\dagger = A$).

2. **Literal BB84 prepare-and-measure routing (`main.tex:318-322`) vs. EPR-purified Bell-measurement routing (`main.tex:366`, Game 2 at `main.tex:605`, `arXiv:2410.22157`)**:
   In `main.tex:318-322`, the routing QPV protocol has $\mathsf{V}_0$ send a uniformly random BB84 state $|\phi\rangle \in \{|0\rangle, |1\rangle, |+\rangle, |-\rangle\}$ and $\mathsf{V}_x$ project onto $|\phi\rangle\langle\phi|$. In `main.tex:366` and Game 2 (`main.tex:605`), the paper treats this protocol as equivalent ($\Pr[\text{Game 1} = \text{Accept}] = \Pr[\text{Game 2} = \text{Accept}]$) to the EPR-purified routing protocol where $\mathsf{V}_0$ keeps one half of $|\Phi^+\rangle$ and the verifiers project onto $|\Phi^+\rangle\langle\Phi^+|$. Because BB84 states only form a 1-design in two mutually unbiased bases (rather than an informationally complete set with singlet suppression), the Choi–Jamiołkowski verification operator of literal BB84 routing is
   $$M_{\mathrm{BB84}} = \frac{1}{2}\sum_{\theta, b \in \{0,1\}} |\phi_{\theta,b}\rangle\langle\phi_{\theta,b}|_R \otimes |\phi_{\theta,b}\rangle\langle\phi_{\theta,b}|_C = |\Phi^+\rangle\langle\Phi^+| + \frac{1}{2}|\Phi^-\rangle\langle\Phi^-| + \frac{1}{2}|\Psi^+\rangle\langle\Psi^+| \succeq |\Phi^+\rangle\langle\Phi^+|,$$
   which strictly exceeds $|\Phi^+\rangle\langle\Phi^+|$ on $|\Phi^-\rangle$ and $|\Psi^+\rangle$.
   - On the authors' own explicit teleportation attack from `main.tex:368` (`teleportationRoutingAttack`), the EPR-purified acceptance probability is exactly `3/4` (`Papers.arxiv_2410_22157.eprRoutingAcceptProb_teleportationAttack`), whereas the literal BB84 acceptance probability is `5/6 > 3/4` (`Papers.arxiv_2410_22157.bb84RoutingAcceptProb_teleportationAttack`). This formally refutes both $\Pr[\text{Game 1} = \text{Accept}] = \Pr[\text{Game 2} = \text{Accept}]$ (`Papers.arxiv_2410_22157.bb84_ne_epr_routing`) and `3/4`-soundness of the literal BB84 routing protocol (`Papers.arxiv_2410_22157.bb84Routing_not_three_fourths_sound`).
   - For the **EPR-purified routing protocol** (Game 2, which is the protocol actually analyzed by all proofs in `main.tex:366-386, 605-636`), Proposition 6 (`eprRouting_single_sound` + `eprRoutingAcceptProb_teleportationAttack`), Proposition 7 (`eprRouting_parallel_sound`), and Theorem 8 (`qrom_eprRouting_sound` + `qrom_soundness_negligible`) all hold verbatim and are proved in full.
   - For the **literal 1-round BB84 routing protocol** (`main.tex:318-322`), we additionally establish the sharp No-PE soundness bound $\frac{1}{2} + \frac{1}{2\sqrt{2}} \approx 0.8536$ (`Papers.arxiv_2410_22157.bb84Routing_single_sound`) and prove exact optimality via the 2-Kraus optimal $1 \to 2$ phase-covariant cloner (`Papers.arxiv_2410_22157.bb84RoutingAcceptProb_phaseCovariantAttack`).
