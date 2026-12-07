module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Agissilaos Athanassoulis, Theodoros
   Katsaounis, Irene Kyza, "Efficient numerical approximations for a non-conservative Nonlinear
   Schrodinger equation appearing in wind-forced ocean waves", arXiv:2401.16835,
   https://arxiv.org/abs/2401.16835. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Papers.arxiv_2401_16835.ConformingCubeMesh
import Papers.arxiv_2401_16835.ConformingPartition
import Papers.arxiv_2401_16835.FiniteElementSpaces
import Papers.arxiv_2401_16835.ContinuousBalance
import Papers.arxiv_2401_16835.RelaxationScheme
import Papers.arxiv_2401_16835.DFPScheme
import Papers.arxiv_2401_16835.ManufacturedSolutions
import Papers.arxiv_2401_16835.ErrataCounterexamples

/-!
# Formalization of `arXiv:2401.16835`

Lean 4 formalization of Agissilaos Athanassoulis, Theodoros Katsaounis, and Irene Kyza,
*"Efficient numerical approximations for a non-conservative Nonlinear Schrödinger equation
appearing in wind-forced ocean waves"* (`arXiv:2401.16835`,
`main.tex`), verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

- `Papers.arxiv_2401_16835.ConformingCubeMesh`: conforming, quasi-uniform $d$-dimensional cube
  meshes (`IsConformingCubeMesh`), coordinate-degree $\mathbb{Q}^\ell$ polynomial finite
  element spaces (`ConformingCubeScalarFE`), and weak gradient / $W^{1,2}_0(\Omega)$ embeddings.
- `Papers.arxiv_2401_16835.ConformingPartition`: unified conforming partition
  `ConformingPartition Ω` covering both simplicial ($\mathbb{P}^\ell$) and $d$-dimensional cube
  ($\mathbb{Q}^\ell$) meshes, `ConformingScalarSpace`, and 2D cube non-vacuity.
- `Papers.arxiv_2401_16835.FiniteElementSpaces`: real and complex conforming Dirichlet finite
  element spaces $\mathcal{V}_h(\mathcal{T}_h; \mathbb{R})$ and
  $\mathcal{V}_h(\mathcal{T}_h; \mathbb{C})$, $L^2$-projection $\mathcal{P}_h$, and discrete
  negative Laplacian $-\Delta_h$.
- `Papers.arxiv_2401_16835.ContinuousBalance`: continuous non-conservative NLS equation,
  augmented relaxation system equivalence, and continuous mass and energy balance laws
  (Lemma 2.1, Remarks 2.1 and 2.2).
- `Papers.arxiv_2401_16835.RelaxationScheme`: time-discrete and fully-discrete relaxation
  schemes, local discrete mass and energy balance laws (Lemmas 3.1 and 3.2, Remarks 3.1 and 3.2),
  stage reformulation, and two-stage initialization (Section 5.1).
- `Papers.arxiv_2401_16835.DFPScheme`: modified Delfour–Fortin–Payre (DFP) fully implicit
  scheme, local discrete mass balance, local discrete energy balance (Lemma 4.1), and
  conservative limit (Remark 4.1).
- `Papers.arxiv_2401_16835.ManufacturedSolutions`: exponential gauge transformation from the
  classical cubic NLS to the non-conservative NLS and exact 1D bright soliton solutions
  (Section 5.3).
- `Papers.arxiv_2401_16835.ErrataCounterexamples`: explicit counterexamples for the
  typographical sign and factor discrepancies recorded in `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2401_16835

end Papers.arxiv_2401_16835
