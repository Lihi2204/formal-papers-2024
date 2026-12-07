module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Bläser, Julian Dörfler, Gorav
   Jindal, "PosSLP and Sum of Squares", arXiv:2403.00115v1, https://arxiv.org/abs/2403.00115v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_00115.Defs
public import Papers.arxiv_2403_00115.Div2SLP
public import Papers.arxiv_2403_00115.Div2SLPCH
public import Papers.arxiv_2403_00115.GRHNonResidue
public import Papers.arxiv_2403_00115.LegendreThreeSquares
public import Papers.arxiv_2403_00115.MDegSLP
public import Papers.arxiv_2403_00115.NonVacuity
public import Papers.arxiv_2403_00115.PolySLPConstruct
public import Papers.arxiv_2403_00115.PosPolySLP
public import Papers.arxiv_2403_00115.RealPosPoly
public import Papers.arxiv_2403_00115.SLPConstruct
public import Papers.arxiv_2403_00115.SqPolyBound
public import Papers.arxiv_2403_00115.SqPolySLP
public import Papers.arxiv_2403_00115.StepanovSieve
public import Papers.arxiv_2403_00115.ThreeSquares
public import Papers.arxiv_2403_00115.TwoSquares
public import Papers.arxiv_2403_00115.UniformTC0

/-!
# PosSLP and Sum of Squares (`arXiv:2403.00115v1`)

Complete Lean 4 formalization of *PosSLP and Sum of Squares* by Markus Bläser, Julian Dörfler,
and Gorav Jindal (`arXiv:2403.00115v1`), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Module Architecture

- `Papers.arxiv_2403_00115.Defs`: constant-free integer, univariate polynomial, and
  multivariate polynomial straight-line programs (`IntSLP`, `PolySLP`, `MvSLP`), modular
  evaluation, sum-of-squares predicates, complexity problems (`PosSLP`, `EquSLP`, `BitSLP`,
  `DegSLP`, `OrdSLP`, `MDegSLP`, `ThreeSoSSLP`, `TwoSoSSLP`, `Div2SLP`, `PosPolySLP`, `SqSLP`,
  `SqPolySLP`), the Counting Hierarchy `CH`, and `GeneralizedCramerConjectureA`.
- `Papers.arxiv_2403_00115.SLPConstruct`: polynomial-time `IntSLP` combinators, binary
  integer construction, iterated squaring, and `PolySLP.substIntSLP`.
- `Papers.arxiv_2403_00115.LegendreThreeSquares`: self-contained proof of Legendre's
  three-square theorem (`isThreeSoS_iff`, Theorem 2.1).
- `Papers.arxiv_2403_00115.ThreeSquares`: `PosSLP ∈ P^{ThreeSoSSLP}` (Theorem 1.4),
  `EquSLP ≤_P ThreeSoSSLP` (Lemma 2.3), and
  `ThreeSoSSLP ∈ P^{{Div2SLP, PosSLP}}` (Theorem 1.6).
- `Papers.arxiv_2403_00115.TwoSquares`: Fermat–Euler sum-of-two-squares characterization
  (`not_isTwoSoS_iff`, Theorem 3.1), `EquSLP ≤_P TwoSoSSLP` (Lemma 3.1), and
  `PosSLP ∈ NP^{TwoSoSSLP}` under `GeneralizedCramerConjectureA` (Theorem 1.5).
- `Papers.arxiv_2403_00115.Div2SLP`: polynomial SLP reversal (`reversePolySLP`,
  Lemma 2.4), `OrdSLP ≡_P DegSLP ≤_P Div2SLP` (Theorems 1.7, 2.2, and 2.3).
- `Papers.arxiv_2403_00115.Div2SLPCH`: unconditional `PosSLP ∈ CH` and `Div2SLP ∈ CH`
  (Lemma 2.7) via RNS/CRT bit extraction in `CslibFrontier`.
- `Papers.arxiv_2403_00115.UniformTC0`: dlogtime-uniform `TC₀` circuit families,
  conditional `SLP(B) ∈ CH` lifting given `BitSLP ∈ CH` (Appendix B, Lemma B.1), and alternative
  conditional `Div2SLP ∈ CH` proof.
- `Papers.arxiv_2403_00115.MDegSLP`: `MDegSLP ≡_P DegSLP` (Appendix C, Observation C.1).
- `Papers.arxiv_2403_00115.RealPosPoly`: real positive polynomials as sums of two squares
  (Appendix A, Lemma A.1), Basu–Leroy–Roy lower bound (`minVal_posPoly_on_Icc`,
  Theorem 4.2), real-line extension (`minVal_posPoly_on_univ`, Lemma 4.1),
  and the `d = 0` boundary counterexample (`minValPosPoly_counterexample_deg_zero`).
- `Papers.arxiv_2403_00115.PolySLPConstruct` & `Papers.arxiv_2403_00115.PosPolySLP`:
  Chebyshev/Dirichlet polynomial SLPs, Perrucci–Sabia encoding (`perrucciSabiaSLP_spec`,
  Theorem 4.1), and `coNP`-hardness of `PosPolySLP` (`posPolySLP_coNPHard`, Theorem 1.8).
- `Papers.arxiv_2403_00115.StepanovSieve` & `Papers.arxiv_2403_00115.SqPolyBound`:
  Stepanov's polynomial method over `𝔽_p`, Turán's second-moment sieve, Murty's theorem
  (`isSquare_poly_iff_forall_eval_isSquare`, Theorem 4.3), the quantitative square-value
  bound (`sqPolyRanBound`, Corollary 4.1), and its `s = 0` counterexample
  (`sqPolyRanBound_counterexample_size_zero`).
- `Papers.arxiv_2403_00115.GRHNonResidue` & `Papers.arxiv_2403_00115.SqPolySLP`:
  Dirichlet GRH (`PaperLib.NumberTheory.LSeries.DirichletGeneralizedRiemannHypothesis`),
  Perron/contour density bound for quadratic non-residues, polynomial-time binary Jacobi symbol
  (`jacobiSymNegOneBin`), `SqSLP ∈ coRP` under GRH, and `SqPolySLP ∈ coRP` under GRH
  (`sqPolySLP_mem_coRP_of_grh`, Theorem 4.5).
- `Papers.arxiv_2403_00115.NonVacuity`: unconditional non-degenerate joint-hypothesis
  non-vacuity witnesses (`nonvacuity_minValPosPoly`, `nonvacuity_sqPolyRanBound`,
  `nonvacuity_dlogtimeUniformTC0`, `nonvacuity_slpLanguages`).
-/
