module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wilson Cabanillas B, "A note about an upper
   bound for a hitting time of the fractional Ornstein-Uhlenbeck process", arXiv:2408.08240,
   https://arxiv.org/abs/2408.08240. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_08240.GaussianInequalities.BorellConcentration
public import Papers.arxiv_2408_08240.GaussianInequalities.SeparableBounds
public import Papers.arxiv_2408_08240.GaussianInequalities.SlepianComparison
public import Papers.arxiv_2408_08240.GaussianInequalities.SudakovDudley

/-!
# Gaussian Process Supremum Inequalities and Moment Bounds

This umbrella module re-exports the Appendix results of Wilson A. Cabanillas B., *A note about an
upper bound for a hitting time of the fractional Ornstein-Uhlenbeck process* (`arXiv:2408.08240v1`),
formalized under standard Lean axioms:

1. `Papers.«arxiv-2408.08240».GaussianInequalities.SudakovDudley`: diameter covering numbers,
   canonical `L²` pseudometric, automatic `L²`-continuity and total boundedness on `[0, T]`,
   and Sudakov–Dudley inequality (`\label{D_S_D}`).
2. `Papers.«arxiv-2408.08240».GaussianInequalities.BorellConcentration`: Pisier's theorem
   counterexample and sharp `L²`/sub-Gaussian repairs (`\label{Pisier}`), and the Borell–TIS
   concentration inequality (`\label{des-Bor}`).
3. `Papers.«arxiv-2408.08240».GaussianInequalities.SlepianComparison`: Slepian's inequality and
   the Dębicki–Tomanek moment bounds (`\label{estimative_RfBm}`).
4. `Papers.«arxiv-2408.08240».GaussianInequalities.SeparableBounds`: Doob separability
   (`IsSeparableOn`), automatic `AEMeasurable` and uniform variance boundedness for a.s. bounded
   centered Gaussian processes, separable a.s.-bounded Borell–TIS, Slepian, Sudakov–Dudley, and
   Dębicki–Tomanek inequalities without sample-path continuity, and a non-separable Gaussian
   sharpness counterexample.
-/

public section
