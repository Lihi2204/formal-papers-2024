module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jukka Tuomela, "On the restriction of
   various Laplace operators on submanifolds", arXiv:2405.11562v1,
   https://arxiv.org/abs/2405.11562v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11562.DiffusionOperators.EnergyEstimate
public import Papers.arxiv_2405_11562.DiffusionOperators.Identities
public import Papers.arxiv_2405_11562.DiffusionOperators.NavierStokes
public import Papers.arxiv_2405_11562.DiffusionOperators.NavierStokesWitnesses
public import Papers.arxiv_2405_11562.DiffusionOperators.Operators

/-!
# Riemannian Diffusion Operators and Incompressible Navier–Stokes Special Solutions

This umbrella module re-exports the complete formalization of Section 2.2 ("Navier-Stokes
equations") of Jukka Tuomela, *On the restriction of various Laplace operators on submanifolds*
(`arXiv:2405.11562`), split across five cohesive submodules:

* `Papers.arxiv_2405_11562.DiffusionOperators.Operators`: musical isomorphisms (`flatForm`,
  `flatSmooth`, `sharpField`), `div u = -δ(u^♭)`, `bochnerLaplacian` (`Δ_B`), `ricciOp` (`Ri`),
  `hodgeLaplacianVec` (`Δ_H`), `deformationTensor` (`Σ u`), `tensorDivergence`,
  `symmetricLaplacian` (`L`), and `unifiedDiffusion` (`A_β`).
* `Papers.arxiv_2405_11562.DiffusionOperators.Identities`: Weitzenböck identity
  (`Δ_H = Δ_B - Ri`), symmetric Laplacian (`L = Δ_B + grad div + Ri`), and Ricci-flat/flat
  manifold equivalences.
* `Papers.arxiv_2405_11562.DiffusionOperators.EnergyEstimate`: `L²` energy nonnegativity
  for `|β| ≤ 1` (`integral_inner_neg_unifiedDiffusion_self_nonneg`).
* `Papers.arxiv_2405_11562.DiffusionOperators.NavierStokes`: `IsNavierStokesSol`,
  `IsSteadyNavierStokesSol`, and items (i)–(iii) (with local `d(u^♭) = 0`, compactly supported, and
  compact boundaryless repairs for item (ii)).
* `Papers.arxiv_2405_11562.DiffusionOperators.NavierStokesWitnesses`: concrete witnesses and
  counterexamples on `ℝ²` and `S²`.

## Source correspondence

- `laplace.tex`, Section 2.2 (Eq. (8)). See `README.md ## Formalization Notes` for the item (ii)
  compactness/closedness repair and `ℝ²` counterexample.
-/
