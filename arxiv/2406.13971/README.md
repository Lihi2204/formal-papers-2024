# Complex Fractal Trainability Boundary Can Arise from Trivial Non-Convexity (`arXiv:2406.13971v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical derivations, renormalization scaling laws, and convexity/non-convexity transitions in Yizhou Liu, *Complex fractal trainability boundary can arise from trivial non-convexity* (`arXiv:2406.13971v1`).

## Formalization Notes

1. **Unperturbed quadratic trainability boundary in Figure S2 (`main.tex:353`)**:
   - **Compiled source statement**: The caption of Figure S2 (`fig:SIsanity`, `main.tex:353`) states: *"The quadratic function $f_0=x^2$, on which we know there is only one trainability boundary $s=0$."*
   - **Note**: In Methods (`main.tex:174-178`), the text correctly states that on `[0, 1.5]` the quadratic objective $f_0(x) = x^2$ has its unique trainability boundary at $s = 1.0$, deriving $|1 - 2s| < 1 \iff 0 < s < 1$. At $s = 0$, the gradient descent iterates satisfy $x^{(k)} = x^{(0)}$ (constant and bounded), and $s = 0$ is the left endpoint of `[0, 1.5]` rather than a transition between bounded and divergent regimes; trajectories remain bounded throughout $s \in [0, 1]$ and diverge for $s > 1$ (when $x^{(0)} \neq 0$).
   - **Lean formalization**: `Papers.arxiv_2406_13971.quadLoss_bounded_at_zero`, `quadLoss_bounded_on_Icc_zero_one`, and `quadLoss_unbounded_of_gt_one` (`Papers/arxiv_2406_13971/QuadraticBoundary.lean`) verify boundedness on `[0, 1]` (including $s = 0$) and unboundedness for $s > 1$, while `isBoundedTraj_quadLoss_iff` and `boundarySegmentCount_quadLoss_dyadic` formalize the sharp boundary at $s = 1$ with $|B_{2^n}| = 1$ on `[0, 3/2]`.
2. **Asymptotic finite-box threshold in Supplementary Information (`main.tex:333-338`, Eqs. S2–S3)**:
   - **Compiled source statement**: In the large-$\sqrt{f_{\max}}$ asymptotic regime, the paper estimates $\min \nabla^2 f_\times \approx 2 - \epsilon f_{\max} (2\pi/\lambda)^2$ and sets this to zero to obtain the non-convexity boundary $\epsilon = \lambda^2 / (2\pi^2 f_{\max})$ for $|x| < \sqrt{f_{\max}}$.
   - **Note**: Because the $2\epsilon \cos(2\pi x/\lambda)$ term and the wavelength discretization gap between $\sqrt{f_{\max}}$ and $\lfloor \sqrt{f_{\max}} / \lambda \rfloor \lambda$ are dropped in the asymptotic estimate, the bare inequality $\epsilon > \lambda^2 / (2\pi^2 f_{\max})$ does not by itself force non-convexity for arbitrary finite $f_{\max}$ and $\lambda$ (for instance at $f_{\max} = \lambda = 1$ and $\epsilon = 1 / (2\pi^2 - 1/2) > 1 / (2\pi^2)$, $f_\times$ remains strictly convex on $[-1, 1]$). For finite boxes with $\lambda \le \sqrt{f_{\max}}$ and $\lambda^2 < 2\pi^2 (\sqrt{f_{\max}} - \lambda)^2$, the exact integer-wavelength condition $\epsilon \ge \lambda^2 / (2\pi^2 (\sqrt{f_{\max}} - \lambda)^2 - \lambda^2)$ suffices, and for any slack factor $c > 1$, once $\sqrt{f_{\max}} / \lambda$ is large enough that $f_{\max} \le c((\sqrt{f_{\max}} - \lambda)^2 - \lambda^2 / (2\pi^2))$, every $\epsilon \ge c \cdot \lambda^2 / (2\pi^2 f_{\max})$ yields negative second derivative and non-convexity on $[-\sqrt{f_{\max}}, \sqrt{f_{\max}}]$.
   - **Lean formalization**: `Papers.arxiv_2406_13971.exists_deriv2_multiplicativeLoss_neg_on_Icc`, `deriv2_multiplicativeLoss_neg_of_threshold`, `not_convexOn_multiplicativeLoss_on_Icc_of_threshold`, and `strictConvexOn_multiplicativeLoss_on_Icc_unit_above_asymptotic` (`Papers/arxiv_2406_13971/ConvexityTransition.lean`).

## Source & Attribution

- **Title**: *Complex fractal trainability boundary can arise from trivial non-convexity*
- **Author(s)**: Yizhou Liu
- **Copyright**: Copyright © 2024 Yizhou Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.13971 (`arXiv:2406.13971v1`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live in `namespace Papers.arxiv_2406_13971` and are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Formalized analytical results**:
  1. **Gradient descent dynamics & boundary grids** (`Dynamics.lean`): discrete gradient descent `gdStep` and `gdIter`, asymptotic trajectory boundedness `IsBoundedTraj`, finite-horizon cumulative-loss divergence `isFiniteHorizonDivergent`, coarse-grained learning-rate grids `gridPoint` and boundary segment sets `boundarySegments` (`B_N`), 1D and `d`-dimensional additive/multiplicative cosine-perturbed quadratic objectives, roughness invariants `θ₊ = ε / λ²` and `θ_× = ε`, and first-order gradients/derivatives.
  2. **Unperturbed quadratic trainability boundary** (`QuadraticBoundary.lean`): closed-form iterates `x^(k) = (1 - 2s)^k x^(0)`, exact convergence (`0 < s < 1`), boundedness (`0 ≤ s ≤ 1`), and divergence (`s ∉ [0, 1]`) characterizations for `x^(0) ≠ 0`, proof that `|B_N| = 1` on `[0, 3/2]` whenever the grid avoids `s = 1` (in particular for all dyadic grids `N = 2^n` with `n ≥ 1`), and a formal counterexample resolving the `s = 0` vs. `s = 1` caption discrepancy in `fig:SIsanity` (`## Formalization Notes`).
  3. **Renormalization scaling & roughness invariants** (`Renormalization.lean`): coordinate-rescaling conjugacy `x̃ = b⁻¹ • x`, `f̃(x̃) = f(b • x̃) / ζ`, `s̃ = s ζ / b²`, quadratic normalization `ζ = b²` preserving `s`, `IsBoundedTraj`, and `boundarySegmentCount` (`|B_N|`), exact orbit characterization by `θ₊ = ε / λ²` and `θ_× = ε`, and generalizations to two-cosine and `d`-dimensional perturbed quadratics.
  4. **Convexity vs. non-convexity transition** (`ConvexityTransition.lean`): second-order derivatives of `f₊` and `f_×`, sharp convexity threshold `θ₊ = 1 / (2π²)` separating global convexity (`θ₊ ≤ 1 / (2π²)`) from non-convexity (`θ₊ > 1 / (2π²)`) for `f₊`, global non-convexity of `f_×` for every `ε ≠ 0, λ ≠ 0`, local strict convexity of `f_×` on `[-√f_max, √f_max]` for small `ε`, and emergence of negative curvature and non-convexity on `[-√f_max, √f_max]` past the exact finite-box and asymptotic `c · λ² / (2π² f_max)` (`c > 1`) thresholds.
- **Non-formalized numerical experiments**: Empirical floating-point grid-search simulations, least-squares linear-regression estimates of box-counting exponents `α` (Figures 1–4, S1, S3–S5), and qualitative physical analogies in the Discussion are empirical measurements rather than mathematical theorems and are not formalized.

## Module Map

- `Papers/arxiv_2406_13971/Dynamics.lean`: core gradient descent dynamics, boundary grids, objective functions, roughness definitions, and first-order calculus.
- `Papers/arxiv_2406_13971/QuadraticBoundary.lean`: exact analysis of `f₀(x) = x²`, dyadic boundary count `|B_{2^n}| = 1`, and `fig:SIsanity` formalization note counterexample.
- `Papers/arxiv_2406_13971/Renormalization.lean`: rescaling conjugacy, quadratic normalization `ζ = b²`, invariance of trajectory boundedness and `|B_N|`, and roughness orbit equivalences.
- `Papers/arxiv_2406_13971/ConvexityTransition.lean`: second derivatives, `θ₊ = 1 / (2π²)` convexity transition for `f₊`, and global non-convexity vs. bounded-region convexity and finite-box thresholds for `f_×`.
- `## Formalization Notes`: statement discrepancy and asymptotic-threshold notes for `arXiv:2406.13971v1`.
