# Lorentzian Problems on the Heisenberg Group (`arXiv:2407.07379`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of I. A. Galyaev and Yu. L. Sachkov, *Lorentzian problems on the Heisenberg
group* (*Лоренцева задача на группе Гейзенберга*), `arXiv:2407.07379` (dated `2025-07-08`).

## Source & Attribution

- **Title**: *Lorentzian problems on the Heisenberg group* (*Лоренцева задача на группе Гейзенберга*)
- **Authors**: I. A. Galyaev, Yu. L. Sachkov (И. А. Галяев, Ю. Л. Сачков)
- **Copyright**: Copyright © 2024–2025 I. A. Galyaev, Yu. L. Sachkov (retained under CC BY 4.0)
- **Source**: <https://arxiv.org/abs/2407.07379> (`arXiv:2407.07379v2`, dated `2025-07-08`; compiled
  LaTeX source `main.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The original paper is provided "as-is" without warranties or
  representations of any kind, as set forth in Section 5 of the CC BY 4.0 Public License
  (<https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2407_07379/*.lean`)
  together with `README.md` constitute an AI-generated mathematical formalization adapted from
  the source preprint (translating and formalizing its definitions, calculations, theorems, and
  proofs in Lean 4 under Apache-2.0). No endorsement by or affiliation with the original authors
  or copyright holders is implied.

## Scope

All mathematical definitions, Pontryagin Maximum Principle case classifications, explicit abnormal
and normal extremal parametrizations, reachability characterizations, Lorentzian length maximizer
existence and non-existence results, intrinsic Lorentzian causal geometry bridges, and Lorentzian
arc-length reparametrization results in `arXiv:2407.07379` (Sections 1–4; Section 5 `Заключение` is
a three-sentence prose summary introducing no additional definitions, lemmas, or theorems, and the
figure environments in Sections 2–4 plot the formalized closed-form extremal families) are proved
unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with
zero `sorry`s.

- **Geometric model**: The three-dimensional Heisenberg group `ℝ × ℝ × ℝ` with symmetric group law
  `(x, y, z) · (x', y', z') = (x + x', y + y', z + z' + (x y' - x' y) / 2)` (`Heisenberg.symmMul`)
  is equipped with three smooth left-invariant Lorentzian metrics `lorentzMetric1`,
  `lorentzMetric2`, `lorentzMetric3` of signature `(2, 1)` (`TauCeti.Manifold.IsLorentzianMetric 2`)
  and global time orientations (`timeOrientation1`, `timeOrientation2`, `timeOrientation3`),
  corresponding to the three causal characters (timelike, spacelike, and lightlike) of the
  one-dimensional center `[𝔤, 𝔤] = ℝ X₃`. Admissible curves (`IsAdmissible1`, `IsAdmissible2`,
  `IsAdmissible3`) are modeled directly as Lipschitz curves on `[0, t₁]` whose coframe velocity
  lies almost everywhere in the future nonspacelike cone, and bridged to `TauCeti.Manifold` /
  `LorentzianSpacetime` causal curves, Lorentzian arc-length reparametrization, time separation, and
  global hyperbolicity in `CausalGeometry.lean` and `ArcLengthAndScaling.lean`.
- **Concluding summary and illustrative plots**: Section 5 (`Заключение`) summarizes the findings of
  Sections 2–4 without further claims, and the figure environments in Sections 2–4 (`1.png`–`4.png`,
  `Anormal2.png`, `Normal2.png`, `Anormal3.png`, `Normal3.png`, `Normal32.png`) plot the closed-form
  extremal families formalized in `FirstProblem.lean`, `SecondExtremals.lean`, and
  `ThirdAbnormal.lean` / `ThirdNormal.lean`.
- **Statement notes**: Minor sign, subscript, radical-sign, basepoint-translation, and Lipschitz
  arc-length regularity notes in Sections 1–4 are recorded with compiling Lean counterexamples and
  sharp repaired theorems under `## Formalization Notes` below.

## Section-to-Module Mapping

All paper declarations reside in `namespace Papers.arxiv_2407_07379` across
[`Papers/arxiv_2407_07379/`](Papers/arxiv_2407_07379/):

| Manuscript Section | Module | Key Declarations (`Papers.arxiv_2407_07379.*`) |
| :--- | :--- | :--- |
| §1 (Lorentzian causal character, arc length, distance Eq. (1), maximizers, frame `(X₁, X₂, X₃)`) & §2.1, §3.1, §4.1 setups | [`Defs.lean`](Papers/arxiv_2407_07379/Defs.lean) | `vecY1`, `vecY2`, `vecY3`, `frameEquiv12`, `frameEquiv3`, `lieBracket_derivX_derivY`, `lorentzMetric1`, `lorentzMetric2`, `lorentzMetric3`, `isLorentzianMetric_lorentzMetric1`, `isLorentzianMetric_lorentzMetric2`, `isLorentzianMetric_lorentzMetric3`, `timeOrientation1`, `timeOrientation2`, `timeOrientation3`, `controlSet1`, `controlSet2`, `controlSet3`, `IsAdmissibleTraj`, `lorentzianLength`, `causalFuture`, `causalPast`, `lorentzianDist`, `IsLorentzianMaximizer` |
| §2.1–§2.4 (First problem: abnormal/normal PMP, trigonometric/helicoidal extremals, Theorem 1, Corollaries 1 & 2) | [`FirstProblem.lean`](Papers/arxiv_2407_07379/FirstProblem.lean) | `hasDerivAt_controlSys1_iff`, `leftInvHam1`, `pontryagin1`, `pontryagin1Abn`, `pontryagin1Norm`, `abnTraj1`, `hamiltonian1`, `normTraj1`, `global_controllability_first`, `reachableSet1_eq_univ`, `exists_closed_admissible1_pos_length`, `lorentzianDist1_eq_top`, `not_exists_isLorentzianMaximizer1` |
| §3.1–§3.3 (Second problem: abnormal/normal PMP, Eqs. (15)–(18), hyperbolic extremals) | [`SecondExtremals.lean`](Papers/arxiv_2407_07379/SecondExtremals.lean) | `leftInvHam2`, `pontryagin2`, `pontryagin2Abn`, `pontryagin2Norm`, `abnCovec2`, `abnTraj2`, `hamiltonian2`, `normCovec2`, `normTraj2`, `lorentzianLength2_abnTraj2`, `lorentzianLength2_normTraj2` |
| §3.4 (Second problem: reachable set Theorem 2 & maximizer existence Theorem 3) | [`SecondReachability.lean`](Papers/arxiv_2407_07379/SecondReachability.lean) | `lorentzBoost2`, `reflYZ2`, `reachableSet2_zero_eq`, `reachableSet2_zero_eq_simple`, `reachableSet2_eq_image_symmLeftMul`, `lorentzianDist2_lt_top`, `exists_isLorentzianMaximizer2_zero`, `exists_isLorentzianMaximizer2` |
| §4.1–§4.2 (Third problem: Eq. (25), adjoint equivalence, abnormal PMP, cubic abnormal extremals) | [`ThirdAbnormal.lean`](Papers/arxiv_2407_07379/ThirdAbnormal.lean) | `hasDerivAt_controlSys3_iff`, `leftInvHam3`, `pontryagin3`, `pontryagin3Abn`, `pontryagin3Norm`, `abnConstC3`, `abnCovec3`, `abnTraj3`, `lorentzianLength3_abnTraj3`, `eq_abnTraj3_of_ode` |
| §4.3 (Third problem: normal PMP classification, Hamiltonian ODEs, cubic normal geodesics) | [`ThirdNormal.lean`](Papers/arxiv_2407_07379/ThirdNormal.lean) | `bddAbove_pontryagin3Norm_iff`, `hamiltonian3`, `hamiltonian3_canonical_ode_iff`, `normConstC3`, `normCovec3`, `normTraj3`, `lorentzianLength3_normTraj3`, `eq_normTraj3_of_ode` |
| §4 (Third problem unified export, `ν < 0` scaling, joint non-vacuity witness) | [`ThirdProblem.lean`](Papers/arxiv_2407_07379/ThirdProblem.lean) | `pontryagin3_neg_eq_mul_norm`, `isGreatest_pontryagin3_neg_iff`, `leftInvHam3_smul`, `pontryagin3_pos_nu_sign_witness`, `nonvacuity_problem3_witness` |
| §1, §2.4, §3.4 (Intrinsic `TauCeti.Manifold` causal hierarchy, causal past duality, non-causality of Problem 1, global hyperbolicity of Problem 2) | [`CausalGeometry.lean`](Papers/arxiv_2407_07379/CausalGeometry.lean) | `mem_controlSet1_iff_isFutureCausalVector`, `mem_controlSet2_iff_isFutureCausalVector`, `mem_controlSet3_iff_isFutureCausalVector`, `mem_causalPast_iff_mem_causalFuture`, `closedTimelikeLoop1`, `not_isCausalSpacetime_timeOrientation1`, `isLipCausalSpacetime_timeOrientation2`, `isLipGloballyHyperbolic_lorentzMetric2`, `isGloballyHyperbolic_lorentzMetric2` |
| §1, §2.1, §3.1 (PMP `ν < 0` scaling for Problems 1–2, Lorentzian arc-length reparametrization, `LorentzianSpacetime` length/time-separation bridges, non-vacuity witnesses) | [`ArcLengthAndScaling.lean`](Papers/arxiv_2407_07379/ArcLengthAndScaling.lean) | `pontryagin1_neg_eq_mul_norm`, `pontryagin2_neg_eq_mul_norm`, `exists_lorentzianArcLength_reparam`, `exists_lorentzianArcLength_reparam_ae`, `exists_lorentzianArcLength_reparam_of_speed_ge`, `not_lipschitz_lorentzianArcLength_reparam_witness`, `lorentzianELength_eq_ofReal_lorentzianLength`, `timeSeparation_le_lorentzianDist2`, `timeSeparation_timeOrientation1_self_eq_top`, `nonvacuity_problem1_witness`, `nonvacuity_problem2_witness` |

## Formalization Notes

1. **Sign of `ν` in the general Pontryagin function** (`main.tex:145`, `main.tex:633`, `arXiv:2407.07379`, dated `2025-07-08`):
   - Lines 145 and 633 write `+ ν √(...)` with `ν ≤ 0`, whereas the subsequent expanded formulas on lines 157, 270, 403, 504, and 638 use `- ν √(...)` so that `ν = -1` gives `+ √(...)` in the maximization problem. The formalization uses `- ν √(...)` consistently (`pontryagin1`, `pontryagin2`, `pontryagin3`) and records the sign difference at `ν = -1` in `Papers.arxiv_2407_07379.pontryagin1_pos_nu_sign_witness` (`FirstProblem.lean`) and `Papers.arxiv_2407_07379.pontryagin3_pos_nu_sign_witness` (`ThirdProblem.lean`).
2. **Sign of `h₃` in the abnormal polar parametrization of the first problem** (`main.tex:240,250–258`, `arXiv:2407.07379`):
   - In Region 2 (`h₁² + h₂² - h₃² = 0`, `h₃ < 0`, line 212), line 250 sets `h₁² + h₂² = 1, h₃ = 1` and `θ = h₃ t + θ₀`. With `h₃ = 1 > 0`, `(cos θ, sin θ, 1)` falls in Region 1 where `h_u⁰` is unbounded above on `U`, and `y'(t) = sin(t + θ₀)` differs in sign at `t = π / 2, θ₀ = 0` from the derivative of `y(t) = cos(t - θ₀) - cos θ₀` (line 256). Setting `h₃ = -1` gives `θ(t) = θ₀ - t` and matches lines 255–257 identically (likewise line 240 omits the factor `1 / 2` on the horizontal drift terms, which is present in Eq. (6) line 139 and in `z(t) = (t + sin t) / 2` line 257).
   - Counterexample: `Papers.arxiv_2407_07379.not_bddAbove_pontryagin1Abn_h3_pos_one`; sharp repaired statements: `Papers.arxiv_2407_07379.hasDerivAt_abnTraj1`, `Papers.arxiv_2407_07379.hasDerivAt_abnCovec1`, `Papers.arxiv_2407_07379.isGreatest_pontryagin1Abn_abnCovec1`, `Papers.arxiv_2407_07379.isAdmissible1_abnTraj1`, `Papers.arxiv_2407_07379.lorentzianLength1_abnTraj1`.
3. **Sign under the radical and normal Hamiltonian level in the first problem** (`main.tex:312–313,324`, `arXiv:2407.07379`):
   - In Region 4 (`h₁² + h₂² - h₃² < 0`, `h₃ < 0`), the hyperbolic radius at `R = 1` satisfies `h₃² - h₁² - h₂² = 1` (`h₁² + h₂² - h₃² = -1 < 0`), so the real radicand on lines 312–313 is `h₃² - h₁² - h₂²`, the maximum of `h_u⁻¹` on `U` is `0` (attained on `ρ (h₁, h₂, -h₃)`, and uniquely at `(h₁, h₂, -h₃)` under unit-speed normalization), and the conserved Hamiltonian level on line 324 is `H = (h₁² + h₂² - h₃²) / 2 = -1 / 2`.
   - Counterexample: `Papers.arxiv_2407_07379.normMax1_discrepancy_witness`; sharp repaired statements: `Papers.arxiv_2407_07379.isGreatest_pontryagin1Norm_region4_eq_one`, `Papers.arxiv_2407_07379.pontryagin1Norm_eq_zero_iff_region4_eq_one`, `Papers.arxiv_2407_07379.eq_of_pontryagin1Norm_max_unit_speed1`, `Papers.arxiv_2407_07379.hamiltonian1_normCovec1`.
4. **Radical sign and normal Hamiltonian sign in the second problem** (`main.tex:543–554`, `arXiv:2407.07379`):
   - In Region 4 (`h₂² + h₃² - h₁² < 0`, `h₁ < 0`), at `R = 1` (`h₁² - h₂² - h₃² = 1`), lines 543–544 write `h₂² + h₃² - h₁²` under the radical, line 546 writes `H = (h₁² + h₂² - h₃²) / 2`, and line 554 writes `h₂² + h₃² - h₁² = 1, H = 1 / 2`. The Hamiltonian generating Eqs. (15)–(18) is `H = (-h₁² + h₂² + h₃²) / 2`, with conserved level `H = -1 / 2` on `h₁² - h₂² - h₃² = 1` and `max_{u ∈ U} h_u⁻¹ = 0`.
   - Counterexample: `Papers.arxiv_2407_07379.hamiltonian2_sign_discrepancy_witness`; sharp repaired statements: `Papers.arxiv_2407_07379.isGreatest_pontryagin2Norm_case4_eq_one`, `Papers.arxiv_2407_07379.pontryagin2Norm_eq_zero_unit_iff_case4_eq_one`, `Papers.arxiv_2407_07379.hamiltonian2_canonical_ode_iff`, `Papers.arxiv_2407_07379.hamiltonian2_normCovec2_eq_neg_half`.
5. **Future-cone guard and left translation in the reachable set of the second problem** (`main.tex:589–593`, `arXiv:2407.07379`):
   - In the first theorem of Section 3.4, the displayed formula for `𝒜_{q₀}` omits `x ≥ |y|` on the `z ≠ 0` branch (allowing `(-2, 0, 1 / 2)`, which is unreachable since `x' = u₁ ≥ 0` a.e.) and is written at the origin `(0, 0, 0)` without left translation `q₀ · 𝒜₀` (for example `(-1, 0, 0) ∈ 𝒜_{(-1,0,0)} \ 𝒜₀`).
   - Counterexamples: `Papers.arxiv_2407_07379.notMem_reachableSet2_zero_neg_two`, `Papers.arxiv_2407_07379.mem_reachableSet2_self_notMem_zero_formula`; sharp repaired statements: `Papers.arxiv_2407_07379.reachableSet2_zero_eq`, `Papers.arxiv_2407_07379.reachableSet2_zero_eq_simple`, `Papers.arxiv_2407_07379.reachableSet2_eq_image_symmLeftMul`.
6. **Basepoint subscript in the maximizer existence theorem for the second problem** (`main.tex:598–600`, `arXiv:2407.07379`):
   - The second theorem of Section 3.4 writes `q₁ ∈ 𝒜₀` instead of `q₁ ∈ 𝒜_{q₀}` (`(0, 0, 0) ∈ 𝒜₀`, yet no admissible curve connects `q₀ = (1, 0, 0)` to `q₁ = (0, 0, 0)` because `x` is nondecreasing). Replacing `𝒜₀` by `𝒜_{q₀}` gives unconditional existence for all `q₀ ∈ M` and `q₁ ∈ 𝒜_{q₀}`.
   - Counterexample: `Papers.arxiv_2407_07379.not_exists_isLorentzianMaximizer2_one_zero`; sharp repaired statements: `Papers.arxiv_2407_07379.exists_isLorentzianMaximizer2`, `Papers.arxiv_2407_07379.exists_isLorentzianMaximizer2_zero`.
7. **Initial-value subscript `h₃₀` in the cubic `z`-coordinate formula of the third problem** (`main.tex:730,777`, `arXiv:2407.07379`):
   - In `z = h₃ t - c h₂₀ t² - c³ t³ / 3` (lines 730 and 777), the linear coefficient written `h₃` denotes the initial value `h₃₀` rather than `h₃(t) = h₃₀ - 2 c h₂₀ t - 2 c³ t²`.
   - Counterexamples: `Papers.arxiv_2407_07379.abnTraj3_z_sub_zero_witness`, `Papers.arxiv_2407_07379.normTraj3_z_sub_zero_witness`; sharp repaired statements: `Papers.arxiv_2407_07379.hasDerivAt_abnTraj3`, `Papers.arxiv_2407_07379.hasDerivAt_normTraj3`.
8. **Lorentzian arc-length reparametrization for Lipschitz curves** (`main.tex:87`, `arXiv:2407.07379`):
   - Line 87 defines a timelike curve as a Lipschitz curve with timelike velocity almost everywhere and asserts that any future-directed timelike curve can be parametrized by Lorentzian arc length (`g(γ', γ') = -1`), analogously to Riemannian geometry. Any Lipschitz curve on `[a, b]` (`a < b`) with future-directed timelike velocity almost everywhere admits a strictly monotone, continuous reparametrization `γ₀ = γ ∘ φ` on `[0, L]` satisfying `g(γ₀', γ₀') = -1` almost everywhere and `lorentzianLength g γ₀ L = L` (`Papers.arxiv_2407_07379.exists_lorentzianArcLength_reparam_ae`), and `γ₀` remains Lipschitz under a uniform positive lower bound on Lorentzian speed (`Papers.arxiv_2407_07379.exists_lorentzianArcLength_reparam_of_speed_ge`, specialized to smooth curves in `exists_lorentzianArcLength_reparam`), whereas without a uniform positive speed bound `γ₀` need not remain Lipschitz near the null cone (`Papers.arxiv_2407_07379.not_lipschitz_lorentzianArcLength_reparam_witness` on `γ(t) = (t - t³ / 3, 0, t)` for `lorentzMetric1`).
