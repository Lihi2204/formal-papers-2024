# On the geometry of exponential random graphs and applications (`arXiv:2404.09680v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mohabat Tarkeshian, *On the geometry of exponential random graphs and applications*, `arXiv:2404.09680v1` (`extensions--ergms.tex`). All results in this formalization are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

**Paper**: Mohabat Tarkeshian, *On the geometry of exponential random graphs and applications*, `arXiv:2404.09680v1` (`extensions--ergms.tex`).

### 1. Proposition 4.2 (`extensions--ergms.tex:268-273`, `arXiv:2404.09680v1`)

- **Compiled source statement** (`extensions--ergms.tex:268-273`):
  > The cubic Markov random graph is strongly Rayleigh if and only if the triangle parameter $\beta \le 0$ and the $2$-star parameter $\beta_2$ is such that
  > $$\beta_2 = \frac{9T}{2} \ln\left(3 \exp\left(\frac{2}{9T} \beta\right) - 2\right) - 2\beta.$$

- **Mathematical analysis**:
  Let $a = \exp\left(\frac{2}{9T}\beta_1\right) > 0$, $b = \exp\left(\frac{2}{9T}\beta_2\right) > 0$, and $c = \exp\left(\frac{2}{9T}\beta\right) > 0$. By Example 2.5 (`extensions--ergms.tex:140-183`), up to the positive normalizing constant $Z > 0$ and positive variable scaling $y_i = a x_i$, the generating polynomial of the cubic Markov random graph on $K_3$ is the symmetric multiaffine polynomial
  $$f(y_1, y_2, y_3) = 1 + (y_1 + y_2 + y_3) + b (y_1 y_2 + y_1 y_3 + y_2 y_3) + b^2 c\, y_1 y_2 y_3.$$
  For any distinct pair of edge variables $(y_i, y_j)$ with remaining variable $y_k = t \in \mathbb{R}$, the Rayleigh difference in Proposition 3.5 is the quadratic polynomial
  $$\frac{\partial f}{\partial y_i} \frac{\partial f}{\partial y_j} - \frac{\partial^2 f}{\partial y_i \partial y_j} f = (1 + b t)^2 - (b + b^2 c t)(1 + t) = b^2 (1 - c) t^2 + b (1 - b c) t + (1 - b).$$
  This quadratic is nonnegative for all $t \in \mathbb{R}$ if and only if:
  $$\beta \le 0 \quad (c \le 1), \qquad \beta_2 \le 0 \quad (b \le 1), \qquad \text{and} \qquad (1 - b c)^2 \le 4 (1 - c)(1 - b).$$
  The curve $\beta_2 = \frac{9T}{2} \ln\left(3 \exp\left(\frac{2}{9T}\beta\right) - 2\right) - 2\beta$ (i.e., $b = \frac{3c - 2}{c^2}$ for $c \in (2/3, 1]$) satisfies $1 - b = \frac{(1 - c)(2 - c)}{c^2} \ge 0$ and $4(1 - c)(1 - b) - (1 - b c)^2 = \frac{4(1 - c)^3}{c^2} \ge 0$, so it is a sufficient 1-dimensional curve inside the strongly Rayleigh region when $3 \exp\left(\frac{2}{9T}\beta\right) - 2 > 0$ ($\frac{9T}{2}\ln(2/3) < \beta \le 0$), but it is not necessary: for instance, when $c = \frac{5}{6}$ ($\beta = \frac{9T}{2}\ln(5/6) < 0$, so $3c - 2 = \frac{1}{2} > 0$) and $b = \frac{3}{4}$ ($\beta_2 = \frac{9T}{2}\ln(3/4) < 0$), we have $(1 - b c)^2 = \frac{9}{64} < \frac{1}{6} = 4(1 - c)(1 - b)$, so the model is strongly Rayleigh even though $b = \frac{3}{4} \ne \frac{18}{25} = \frac{3c - 2}{c^2}$.

- **Formalized resolution** (`Papers/arxiv_2404_09680/StronglyRayleighGraphs.lean`):
  1. `Papers.arxiv_2404_09680.isStronglyRayleigh_cubicMarkov_iff`: proves the exact necessary and sufficient characterization ($\beta \le 0$, $\beta_2 \le 0$, and $(1 - b c)^2 \le 4(1 - c)(1 - b)$).
  2. `Papers.arxiv_2404_09680.isStronglyRayleigh_cubicMarkov_of_curve`: proves that every point on the stated curve with $\frac{9T}{2}\ln(2/3) < \beta \le 0$ is strongly Rayleigh.
  3. `Papers.arxiv_2404_09680.exists_cubicMarkov_isStronglyRayleigh_not_on_curve`: proves under standard Lean axioms that there exist parameters with $\beta \le 0$ and $3 \exp\left(\frac{2}{9T}\beta\right) - 2 > 0$ for which the cubic Markov random graph is strongly Rayleigh while $\beta_2 \ne \frac{9T}{2} \ln\left(3 \exp\left(\frac{2}{9T}\beta\right) - 2\right) - 2\beta$.

## Source & Attribution

- **Title**: *On the geometry of exponential random graphs and applications*
- **Author(s)**: Mohabat Tarkeshian
- **Copyright**: Copyright © 2024 Mohabat Tarkeshian (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.09680 (`arXiv:2404.09680v1`); arXiv math.CO
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- `Papers/arxiv_2404_09680/Defs.lean`:
  Formalizes Section 2 and the core generating-polynomial and probability-distribution definitions of Sections 3 and 5:
  - Discrete probability distributions (`ProbabilityTheory.IsProbDist`, `IsPositiveProbDist`), event probabilities (`eventProb`), discrete random variables (`pmfOfRV`), and Bernoulli random variables (`bernoulliDist`, `isProbDist_bernoulliDist`).
  - **Definition 2.1**: Binary configuration spaces (`Config`) and coordinate random variables (`coordRV`).
  - **Definition 2.2**: Neighbourhood systems (`NeighbourhoodSystem`, `NeighbourhoodSystem.toSimpleGraph`).
  - **Definition 2.3**: Markov random fields (`IsMarkovRandomField`), positive Markov random fields (`IsPositiveMarkovRandomField`), and finite Gibbs fields (`gibbsEnergy`, `gibbsWeight`).
  - **Definition 2.4**: The Markov edge-adjacency neighbourhood system (`markovNeighbourhoodSystem`), spanning subgraphs (`spanningSubgraph`), homomorphism counts and densities via `TauCeti.DenseGraphLimits.homDensityFin` and `SimpleGraph.starGraph` / `SimpleGraph.maxDegree`, the star and triangle homomorphism identities (`card_hom_starGraph_eq_sum_degree_pow`, `card_hom_triangleGraph_eq_six_mul_card_cliqueFinset`, `homDensityFin_starGraph_eq`, `homDensityFin_triangleGraph_eq`, `starHomDensity`, `triangleHomDensity`), and the Markov random graph model (`MarkovGraphParams`, `markovGraphExponent`, `markovGraphWeight`, `markovGraphZ`, `markovGraphProb`, `isPositiveProbDist_markovGraphProb`).
  - **Example 2.5**: Explicit homomorphism densities and unnormalized Gibbs weights for all $2^3 = 8$ spanning subgraphs of $K_3$ (`markovGraphWeight_K3_card_zero`, `starHomDensity_K3_card_one`, `markovGraphWeight_K3_card_one`, `starHomDensity_K3_card_two`, `markovGraphWeight_K3_card_two`, `homDensities_K3_card_three`, `markovGraphWeight_K3_card_three`).
  - **Definitions 3.1, 3.2, 3.4, 3.6 & 5.4**: Generating polynomials (`setMonomial`, `generatingPoly`), multiaffine polynomials (`IsMultiaffine`), Bernoulli graph distributions (`bernoulliGraphDist`), complex and real stability (`IsStableComplex`, `MvPolynomial.IsRealStable`), strongly Rayleigh distributions (`IsStronglyRayleigh`), homogenized generating polynomials (`homogenizedGeneratingPoly`), and Lorentzian probability distributions (`IsLorentzianDist`).

- `Papers/arxiv_2404_09680/StablePolynomials.lean`:
  Formalizes Section 3:
  - **Example 3.3 & Equation (1)**: Product factorization of the Bernoulli generating polynomial (`generatingPoly_bernoulliGraphDist`, `isProbDist_bernoulliGraphDist`).
  - **Proposition 3.5**: Wagner / Brändén partial-derivative characterization of real stability for multiaffine polynomials (`isRealStable_iff_rayleigh_of_isMultiaffine`).
  - **Proposition 3.7**: The Bernoulli distribution on any finite graph $G$ is strongly Rayleigh (`isStronglyRayleigh_bernoulliGraphDist`).

- `Papers/arxiv_2404_09680/StronglyRayleighGraphs.lean`:
  Formalizes Section 4:
  - Negative lattice condition for strongly Rayleigh distributions (`IsStronglyRayleigh.mul_le_mul_insert`).
  - **Proposition 4.1**: The edge-triangle cubic Markov random graph on $K_3$ is strongly Rayleigh if and only if $\beta = 0$ (`isStronglyRayleigh_cubicMarkov_edgeTriangle_iff`).
  - **Proposition 4.2**: Full necessary and sufficient characterization of strongly Rayleigh cubic Markov random graphs on $K_3$ (`isStronglyRayleigh_cubicMarkov_iff`), sufficiency of the curve stated in Proposition 4.2 (`isStronglyRayleigh_cubicMarkov_of_curve`), and an off-curve counterexample to necessity (`exists_cubicMarkov_isStronglyRayleigh_not_on_curve`; see `## Formalization Notes`).
  - **Proposition 4.3**: Necessary condition $\beta \le -\beta_2$ (along with $\beta \le 0$ and $\beta_2 \le 0$) for any strongly Rayleigh Markov random graph on a finite graph containing a triangle (`beta_le_neg_beta2_of_isStronglyRayleigh_of_hasTriangle`).
  - **Proposition 4.4**: Necessary condition $\beta_3 \le -\frac{1}{5} |V(G)| \beta_2$ (along with $\beta_2 \le 0$ and $\beta_3 \le 0$) for any strongly Rayleigh Markov random graph on a finite graph containing a $3$-star (`beta3_le_neg_one_fifth_card_mul_beta2_of_isStronglyRayleigh_of_hasThreeStar`).
  - **Proposition 4.5** (unlabeled, `extensions--ergms.tex:292-296`): Invariance of strong Rayleigh stability under the edge parameter $\beta_1$ (`isStronglyRayleigh_markovGraphProb_withBeta1_iff`).

- `Papers/arxiv_2404_09680/LorentzianGraphs.lean`:
  Formalizes Section 5:
  - **Definitions 5.1–5.4**: Normalized polynomial support (`normalizedCoeff`, `normalizedSupport`, `normalizedSupport_eq_support`), M-convexity and symmetric exchange (`IsMConvex`, `IsSymmetricMConvex`), Lorentzian polynomials (`MvPolynomial.IsLorentzian`), and homogenized generating polynomials (`eval_homogenizedGeneratingPoly_of_ne_zero`).
  - **Proposition 5.5**: Every strongly Rayleigh probability distribution is Lorentzian (`isLorentzian_of_isRealStable_of_isHomogeneous`, `IsStronglyRayleigh.isLorentzianDist`).
  - **Proposition 5.6**: The cubic edge-triangle Markov random graph on $K_3$ is Lorentzian if and only if $\beta \le 0$ (`isLorentzianDist_cubicMarkov_edgeTriangle_iff`).
  - **Proposition 5.7**: The cubic Markov random graph on $K_3$ is Lorentzian if and only if $\beta_2 \le 0$ and $\beta \le 0$ (`isLorentzianDist_cubicMarkov_iff`).

- `Papers/arxiv_2404_09680/SocialNetworks.lean`:
  Formalizes Section 6:
  - **Propositions 6.1–6.4**: Concrete graph definitions extracted from `svg-inkscape/{medici,sampson,lazega,bankwiring}_svg-tex.pdf` together with their MCMC maximum likelihood parameter estimates and proofs that the Markov random graph models on the Medici, Sampson, Lazega, and Bank Wiring social networks are not strongly Rayleigh (`not_isStronglyRayleigh_medici`, `not_isStronglyRayleigh_sampson`, `not_isStronglyRayleigh_lazega`, `not_isStronglyRayleigh_bankWiring`).
