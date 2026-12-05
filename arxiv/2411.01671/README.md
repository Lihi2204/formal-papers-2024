# Gravitational Reheating Formulas and Bounds in Oscillating Backgrounds

Lean 4 formalization of Jaume de Haro, Llibert Aresté Saló, and Supriya Pan, *"Gravitational reheating formulas and bounds in oscillating backgrounds"* ([arXiv:2411.01671v1](https://arxiv.org/abs/2411.01671), submitted 2024-11-03).

- **Lean Namespace:** `Papers.arxiv_2411_01671`
- **Root Umbrella Module:** [`Papers.arxiv_2411_01671`](Papers/arxiv_2411_01671/)
- **Source Pin:** `arXiv:2411.01671v1` (`main.tex`)

All compiled derivations, exact formulas, asymptotic limits, upper and lower reheating temperature bounds, numerical estimates, Table I mass windows, and Appendix A Boltzmann decay calculations from `arXiv:2411.01671v1` are formalized inside `namespace Papers.arxiv_2411_01671` under standard Lean axioms. Minor local algebraic and typographical discrepancies in the source preprint are repaired in the main theorems and documented with explicit counterexamples under [Formalization Notes](#formalization-notes).

## Module Overview

| Module | Source Coverage | Key Contents |
| :--- | :--- | :--- |
| [`Defs`](Papers/arxiv_2411_01671/Defs.lean) | §§II–III, V | Conformal coupling `1/6`, `g_reh = 106.75`, Stefan–Boltzmann prefactors, `w_eff`, `ω_k`, inflaton potentials, `T_reh^max` |
| [`FieldAndBogoliubov`](Papers/arxiv_2411_01671/FieldAndBogoliubov.lean) | §§II, IV.A | 4D flat FLRW Ricci scalar, conformal Lagrangian gauge equivalence, Bogoliubov ODE equivalence, `\|α_k\|^2 - \|β_k\|^2 = 1`, 2nd-order `α_k` ODEs, energy density comparison |
| [`ReheatingFormulas`](Papers/arxiv_2411_01671/ReheatingFormulas.lean) | §II, §§II.A–II.B | Viability `n > 2`, pre-domination `F_n`, `F_∞`, Cardano `F_3`, `T_reh(n)`, domination constraints, `T_reh^max(n)` monotonicity, post-domination `G_n`, repaired `G_∞` and `T_reh(∞)`, `G_3` |
| [`AdiabaticBounds`](Papers/arxiv_2411_01671/AdiabaticBounds.lean) | §IV | Adiabatic ratio `ω'_k / ω_k^2 < H / m_χ`, stabilization `e`-folds `N > (1/3) ln(10^7 H_END / m_χ)`, horizon and super-horizon initial adiabaticity bounds |
| [`ModeEnergyBounds`](Papers/arxiv_2411_01671/ModeEnergyBounds.lean) | §IV | Infrared mode energy integral suppression (`< 2e-23 M_pl`), SM prefactor bounds, AM–GM bound on `\|β_k\|`, UV integral bound on `⟨ρ_END⟩`, and `Θ₁` upper bound |
| [`GenericTempBounds`](Papers/arxiv_2411_01671/GenericTempBounds.lean) | §IV | Exact `H_END` cancellation, uniform `n ≥ 2` upper bound, `n → ∞` convergence, and `≤ 2e-9 M_pl` bound on `T_reh^max` |
| [`QuadraticAndEmaBounds`](Papers/arxiv_2411_01671/QuadraticAndEmaBounds.lean) | §III.A | Quadratic slow-roll relations and Ema–Chung–Kolb Eq. `(40)` reheating temperature bounds |
| [`AlphaAttractorBounds`](Papers/arxiv_2411_01671/AlphaAttractorBounds.lean) | §III.B | Hyperbolic-tangent `α`-attractor derivative, `ε`, repaired `ε = 1` solution, `H_END`, and `n = 4, 8` numerical bounds |
| [`KolbLongAndSection42`](Papers/arxiv_2411_01671/KolbLongAndSection42.lean) | §§III.A, IV.A | Kolb–Long Eq. `(48)` reheating bounds, end-of-inflation equipartition, and `n = 3` numerical estimates |
| [`BornApproximation`](Papers/arxiv_2411_01671/BornApproximation.lean) | §V | Auxiliary envelope field `Φ(t)`, scale-factor expansion, Born creation rate Eq. `(102)`, `ω_END`, Born-Boltzmann `Θ₁` Eq. `(106)`, T-model slow-roll and Eq. `(107)`, repaired Eqs. `(112)`–`(113)` |
| [`BornTableBounds`](Papers/arxiv_2411_01671/BornTableBounds.lean) | §§III.A–III.B, IV.A, V | Numerical estimates and certified Table I (`n = 3..7`) prefactor brackets, upper bounds, monotonicity, and BBN mass windows |
| [`BoltzmannDecay`](Papers/arxiv_2411_01671/BoltzmannDecay.lean) | §§II, II.A, V, App. A | Quartic `n = 2` non-redomination remark, coupled Boltzmann ODEs via integrating factors, static approximation, Appendix A Gamma-integral evaluation (Eqs. `(114)`–`(124)`), Eq. `(27)` equivalence, and decay-rate window |
| [`ErrataCounterexamples`](Papers/arxiv_2411_01671/ErrataCounterexamples.lean) | §§II–V | Explicit counterexamples and repairs for the local source discrepancies in `arXiv:2411.01671v1` |

## Formalization Notes

During formalization of `main.tex` (`arXiv:2411.01671v1`), several minor local algebraic and typographical discrepancies in the preprint were identified. Each discrepancy is refuted on genuine carriers under standard Lean axioms in [`ErrataCounterexamples`](Papers/arxiv_2411_01671/ErrataCounterexamples.lean), while the main formalization proves the repaired formulas and all downstream results:

1. **Bogoliubov ODE exponential signs (`main.tex:222–230`, Eq. `(13)`)**:
   - *Source discrepancy:* Eq. `(13)` writes `e^{-2i ∫ (ω_k / a) dt}` in `α̇_k(t)` and `e^{+2i ∫ (ω_k / a) dt}` in `β̇_k(t)`, which are opposite to the signs required by Eqs. `(10)–(12)` (`main.tex:205–218`) and used in Eqs. `(93a)–(93b)` (`main.tex:948–971`).
   - *Formalization:* Falsified generally in `Papers.arxiv_2411_01671.bogoliubov_printed_eq13_incompatible` and on a flat 4D de Sitter witness (`a(t) = exp t`, `m_χ = 1`, `k = 0`) in `Papers.arxiv_2411_01671.erratum_bogoliubov_eq13_sign_false`. The consistent `+2i / -2i` system is proved in `Papers.arxiv_2411_01671.bogoliubov_ode_iff` and `Papers.arxiv_2411_01671.secondOrderBogoliubov_re_im`.

2. **Post-domination stiff-matter limit and `G_3` argument (`main.tex:465–476`, Eqs. `(38)–(39)` and line `475`)**:
   - *Source discrepancy:* Solving `y^2 + y - Θ₂ Θ₁^{-2} = 0` yields `G_∞(Θ₂ Θ₁^{-2}) = (√(Θ₁^4 + 4 Θ₂ Θ₁^2) - Θ₁^2) / (2 Θ₁^2)`, whereas Eqs. `(38)–(39)` print `4 Θ₂^2` inside the square root; additionally, `main.tex:475` prints `G_3(Θ₁ Θ₂^{-3})` instead of `G_3(Θ₂ Θ₁^{-3})`.
   - *Formalization:* Falsified in `Papers.arxiv_2411_01671.erratum_G_infty_eq38_false`, `Papers.arxiv_2411_01671.erratum_reheatingTempAfterInfty_eq39_false`, and `Papers.arxiv_2411_01671.erratum_G3_arg_eq_false`. The repaired expressions and their `n → ∞` convergence are proved in `Papers.arxiv_2411_01671.scaleRatioAfterInfty_sq_add`, `Papers.arxiv_2411_01671.tendsto_reheatingTempAfter_atTop`, and `Papers.arxiv_2411_01671.scaleRatioAfterThree_eq_of_theta`.

3. **`α`-attractor potential prefactor and `ε = 1` solution (`main.tex:677, 705, 709–717`, Section III.B, Eqs. `(63)`, `(68)–(70)`)**:
   - *Source discrepancy:* Eq. `(63)` (`main.tex:677`) prints `M_pl` instead of `M_pl^4` (cf. `main.tex:141, 709`). Moreover, solving `ε = 1` for `V_n(φ)` gives `sinh^2(2 φ_END / (√6 M_pl)) = 4 n^2 / 3` rather than `2 n^2 / 9` in Eq. `(68)` (`main.tex:705`, which gives `ε = 6 ≠ 1`), propagating into the algebraic expression for `tanh^2(φ_END / (√6 M_pl))` in Eqs. `(69)–(70)` (`main.tex:709–717`).
   - *Formalization:* Falsified in `Papers.arxiv_2411_01671.erratum_alphaAttractor_eq63_dim_false`, `Papers.arxiv_2411_01671.erratum_alphaAttractor_line705_false`, and `Papers.arxiv_2411_01671.erratum_alphaAttractor_line709_false`. The exact `ε = 1` characterization, repaired `H_END`, and resulting `n = 4, 8` numerical reheating bounds are proved in `Papers.arxiv_2411_01671.alphaAttractor_end_sinh_sq_iff`, `Papers.arxiv_2411_01671.alphaAttractor_hubble_end`, and `Papers.arxiv_2411_01671.alphaAttractor_repaired_hubble_bounds`.

4. **Closed-form Born `T_reh^max(n)` exponent and Table I prefactors (`main.tex:1180`, Eq. `(113)`, and `main.tex:1076–1116`, Table I)**:
   - *Source discrepancy:* Substituting Eqs. `(107)` and `(111)` (`Θ₁ ∝ (1 - r_n)^{-2n}`, `H_END ∝ (1 - r_n)^n`) into `T_reh^max(n)` yields `(1 - r_n)^{-n(n + 1) / (2(n - 1))}` rather than `(1 - r_n)^{-n(n + 1) / (n - 1)}` printed in Eq. `(113)` (`main.tex:1180`), which also shifts the rounded Table I (`main.tex:1076–1116`) prefactors `(10^4, 2 × 10^3, 6 × 10^2, 4 × 10^2, 2 × 10^2)`.
   - *Formalization:* Falsified in `Papers.arxiv_2411_01671.erratum_eq113_exponent_false`. The exact closed-form Eq. `(113)` and certified Table I (`n = 3..7`) prefactor brackets, upper bounds, monotonicity, and BBN viability mass windows are proved in `Papers.arxiv_2411_01671.bornTModelReheatingTempMax_eq`, `Papers.arxiv_2411_01671.bornTable_coeff_brackets_and_separation`, `Papers.arxiv_2411_01671.bornTable_upper_bounds_and_mono`, and `Papers.arxiv_2411_01671.bornTable_bbn_lower_bounds`.

5. **Intermediate numerical and constant-factor discrepancies (`main.tex:516, 578, 936, 1160`)**:
   - *`main.tex:516` (Section III.A, Eq. `(44)`):* At `n_s = 0.96`, `3 π^2 × 10^{-9} (1 - 0.96)^2 = 4.8 π^2 × 10^{-12} ≠ 3 π^2 × 10^{-12}` (falsified in `Papers.arxiv_2411_01671.erratum_line516_quadMass_false`; certified bracket in `Papers.arxiv_2411_01671.quadPotential_massSq_numerical`).
   - *`main.tex:1160` (Eq. `(111)`):* Combining `H_*^2 = (λ / 3) M_pl^2`, `ε_* = 3 (1 - n_s)^2 / 16`, and `P_ζ = 2 × 10^{-9}` yields `λ = 9 π^2 (1 - n_s)^2 × 10^{-9}` rather than `3 π^2 (1 - n_s)^2 × 10^{-9}` (falsified in `Papers.arxiv_2411_01671.erratum_eq111_lambda_factor_false`; exact derivation in `Papers.arxiv_2411_01671.tModel_leading_lambda_eq`).
   - *`main.tex:578, 936`:* Evaluating Eq. `(107)` at `n = 3` and `λ = 5 × 10^{-11}` gives `2.3 × 10^{-6} M_pl < H_END < 2.4 × 10^{-6} M_pl` rather than `9 × 10^{-7} M_pl` (falsified in `Papers.arxiv_2411_01671.erratum_line578_n3_hubble_false`).

## Source & Attribution

- **Title**: *Gravitational reheating formulas and bounds in oscillating backgrounds*
- **Author(s)**: Jaume de Haro, Llibert Aresté Saló, Supriya Pan
- **Copyright**: Copyright © 2024 Jaume de Haro, Llibert Aresté Saló, Supriya Pan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.01671 (`arXiv:2411.01671v1`); arXiv gr-qc (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
