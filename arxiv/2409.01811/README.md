# A Constitutive Condition for Idealized Isotropic Cauchy Elasticity Involving the Logarithmic Strain

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Marco Valerio d'Agostino, Sebastian Holthausen, Davide Bernardini, Adam Sky, Ionel-Dumitrel Ghiba, Robert J. Martin, and Patrizio Neff, *A constitutive condition for idealized isotropic Cauchy elasticity involving the logarithmic strain* (`arXiv:2409.01811`, `Leblond.tex`). All results in `Papers/arxiv_2409_01811/` are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) strictly inside `namespace Papers.arxiv_2409_01811`.

## Formalization Notes

Source paper: Marco Valerio d'Agostino, Sebastian Holthausen, Davide Bernardini, Adam Sky, Ionel-Dumitrel Ghiba, Robert J. Martin, and Patrizio Neff, *A constitutive condition for idealized isotropic Cauchy elasticity involving the logarithmic strain*, `arXiv:2409.01811` (`Leblond.tex`).

Every item below records: (1) the exact compiled location in `Leblond.tex` (`arXiv:2409.01811`), (2) the mathematical diagnosis, (3) a compiling Lean 4 counterexample satisfying all standing assumptions, and (4) the repaired Lean definitions and theorems proved under standard Lean axioms.

---

### 1. Extraneous Jacobian Factor `J = det F` in Kirchhoff Power Identity (`\eqref{eqappendix01}`)

1. **Exact compiled source location**:
   `Leblond.tex`, Appendix Subsection `\label{appendixhill}` (`The hyperelastic case`), lines 3813–3820 (`\label{eqappendix01}` on line 3816), and the parallel line in the Cauchy-elastic Appendix case (`\ref{eqappendix01}` referenced at line 3981).
2. **Mathematical diagnosis**:
   Line 3805 establishes the exact Zaremba–Jaumann transport formula for the Kirchhoff stress `τ = J σ = F S₂ Fᵀ`:
   `D^{ZJ}/Dt[τ] = F S₂' Fᵀ + D F S₂ Fᵀ + F S₂ Fᵀ D`,
   without any `1 / J` prefactor (because `τ` already absorbs `J = det F`). Taking the Frobenius inner product with `D = F⁻ᵀ E' F⁻¹` immediately yields
   `⟨D^{ZJ}/Dt[τ], D⟩ = ⟨S₂', E'⟩ + 2 tr(C⁻¹ E' S₂ E') = Q_{τ,hyp}(E')`.
   However, the displayed equation at line 3814 writes an extra `J` on the left-hand side (`J ⟨D^{ZJ}/Dt[τ], D⟩ = ⟨F S₂' Fᵀ + D F S₂ Fᵀ + F S₂ Fᵀ D, D⟩ = ...`), copied over from the Cauchy-stress identity `\eqref{eqleblond01}`. Whenever `J = det F ≠ 1` and `Q_{τ,hyp}(E') ≠ 0`, the two sides differ by the factor `J`. For example, at `F(s) = (2 + 2 s) I₃` (`F(0) = 2 I₃`, `det F(0) = 8`), `S₂(s) = I₃`, `F'(0) = 2 I₃`, and `S₂'(0) = 0`, one has `Q_{τ,hyp}(E') = 24` while `J ⟨D^{ZJ}/Dt[τ], D⟩ = 8 · 24 = 192 ≠ 24`.
3. **Compiling Lean counterexample**:
   `Papers.arxiv_2409_01811.exists_det_mul_inner_zarembaJaumannRate_kirchhoffFromPK2_ne` ([`Kinematics.lean`](Papers/arxiv_2409_01811/Kinematics.lean)) constructs the explicit motion `F(s) = (2 + 2 s) • 1` with `S₂(s) = 1`, `0 ≠ (F 0).det`, and proves `(F 0).det * ⟪zarembaJaumannRate τ τ' W, D⟫_ℝ ≠ quadraticKirchhoffRate C S₂ S₂' E'`.
4. **Amended Lean theorem**:
   `Papers.arxiv_2409_01811.inner_zarembaJaumannRate_kirchhoffFromPK2_eq` ([`Kinematics.lean`](Papers/arxiv_2409_01811/Kinematics.lean)) proves the exact `J`-free identity `⟪zarembaJaumannRate τ τ' W, D⟫_ℝ = quadraticKirchhoffRate C S₂ S₂' E'` for arbitrary finite dimension, which underlies both Cauchy-elastic and hyperelastic Hill equivalences in [`Hill.lean`](Papers/arxiv_2409_01811/Hill.lean).

---

### 2. Extraneous `λ_i²` Weight with Unnormalized Spatial Eigenvectors `u^i = F . U^i`

1. **Exact compiled source location**:
   `Leblond.tex`, Subsection 2.3 lines 1714–1718 and Subsection 3.3 lines 2975–2980 (defining `u^j := F . U^j` at lines 1678 and 2942 where `{U^j}` is an orthonormal eigenbasis of `C = Fᵀ F` with eigenvalues `λ_j²`).
2. **Mathematical diagnosis**:
   Since `⟨u^i, u^j⟩ = ⟨F U^i, F U^j⟩ = ⟨U^i, C U^j⟩ = λ_i² δ_{ij}`, the spatial vectors `u^i = F U^i` are orthogonal with Euclidean norms `‖u^i‖ = λ_i`, not unit vectors. Writing `û^i := λ_i⁻¹ u^i` for the orthonormal spatial eigenbasis (`spatialEigenframe`), the rank-one outer product transforms as
   `(1 / J) F (U^i ⊗ U^i) Fᵀ = (1 / J) (u^i ⊗ u^i) = (λ_i² / J) (û^i ⊗ û^i)`.
   Consequently,
   `σ = ∑_i (s_i / J) u^i ⊗ u^i = ∑_i σ_i û^i ⊗ û^i`, where `σ_i = (λ_i² / J) s_i`.
   Lines 1714 and 2976 instead write `σ = ∑_i (λ_i² / J) s_i u^i ⊗ u^i` with the unnormalized vectors `u^i = F U^i`, which introduces an extra factor `λ_i²` (for instance, at `F = 2 I₃`, `U = I₃`, `λ = (2, 2, 2)`, `s = (1, 1, 1)`, one gets `σ = (1/2) I₃` whereas `∑_i (λ_i² / J) s_i u^i ⊗ u^i = 2 I₃ ≠ σ`). Note that the eigenvalue formula `\eqref{eq:princ_stresses_sigmaa}` / `\eqref{eq:princ_stresses_sigma}` (`σ_i = (λ_i² / J) s_i`) and `\eqref{eqeigenvaluessigma}` (`σ . u^j = σ_j u^j`) remain exact.
3. **Compiling Lean counterexample**:
   `Papers.arxiv_2409_01811.exists_unnormalized_spatialEigenvector_sum_ne` ([`PrincipalStress.lean`](Papers/arxiv_2409_01811/PrincipalStress.lean)) exhibits `F = 2 • 1`, `U = 1`, `λ = (2, 2, 2)`, and `s = (1, 1, 1)` satisfying `0 < F.det`, `U ∈ unitaryGroup (Fin 3) ℝ`, `C = U * diagonal (λ^2) * Uᵀ`, and `cauchyFromPK2 F (U * diagonal s * Uᵀ) ≠ ∑ i, (((λ i)^2 / F.det) * s i) • rankOneOuter (spatialEigenvector F U i) (spatialEigenvector F U i)`.
4. **Amended Lean theorems**:
   In [`PrincipalStress.lean`](Papers/arxiv_2409_01811/PrincipalStress.lean):
   - `Papers.arxiv_2409_01811.cauchyFromPK2_eq_sum_unitSpatialEigenvector` proves `σ = ∑ i, (((λ i)² / F.det) * s i) • (û^i ⊗ û^i)` in the orthonormal spatial eigenbasis `spatialEigenframe F U λ`.
   - `Papers.arxiv_2409_01811.cauchyFromPK2_eq_sum_spatialEigenvector` proves `σ = ∑ i, (s i / F.det) • (u^i ⊗ u^i)` in the unnormalized spatial vectors `spatialEigenvector F U i`.
   - `Papers.arxiv_2409_01811.cauchyFromPK2_mulVec_spatialEigenvector` and `Papers.arxiv_2409_01811.kirchhoffFromPK2_mulVec_spatialEigenvector` verify the exact eigenvalue equations for `u^j`.

---

### 3. Omitted Parameter Conditions (`0 ≤ λ`, `3/8 < k`, `1/8 < \hat k`) in Section 4 Item 6 (Exponentiated Hencky Energy)

1. **Exact compiled source location**:
   `Leblond.tex`, Section 4 (`Conclusion and open questions`), Item 6, lines 3573–3577.
2. **Mathematical diagnosis**:
   Lines 3573–3577 state that the exponentiated Hencky energy
   `W(F) = (μ / k) exp(k ‖log V‖²) + (λ / (2 \hat k)) exp(\hat k tr(log V)²)`
   "satisfies the CSP condition throughout" under only `μ > 0` and `2 μ + 3 λ > 0`, leaving the exponent parameters `k, \hat k` implicit (implicitly following Neff–Ghiba–Lankeit 2015). Direct computation of the quadratic form of `sym (D_{log V} \widehatσ(log V))` at `z = log λ` along variation `v` yields
   `e^{-S} [ 2 μ e^{k ‖z‖²} (‖v‖² + 2 k ⟨z, v⟩² - ⟨z, v⟩ ∑ v_i) + λ e^{\hat k S²} (1 + 2 \hat k S² - S) (∑ v_i)² ]`,
   where `S = ∑ z_i`. Completing the square shows this form is globally positive definite on all `z ∈ ℝ³`, `v ≠ 0` if and only if:
   - `0 ≤ λ` (if `λ < 0` with `2 μ + 3 λ > 0`, e.g., `μ = 1, λ = -1/2, k = \hat k = 1`, taking `z = v = (1, 1, 1)` makes `e^{\hat k S²} = e⁹` overwhelm `e^{k ‖z‖²} = e³`, turning the quadratic form negative);
   - `3 / 8 < k` (if `0 < k ≤ 3 / 8` and `λ = 0`, e.g., `μ = 1, λ = 0, k = 1/8, \hat k = 1`, taking `z = (2, 2, 2)`, `v = (1, 1, 1)` gives `‖v‖² + 2 k ⟨z, v⟩² - ⟨z, v⟩ ∑ v_i = 3 + 9 - 18 = -6 < 0`);
   - `1 / 8 < \hat k` (if `0 < \hat k ≤ 1 / 8`, taking `S = 4` makes `1 + 2 \hat k S² - S ≤ 0`, so for large `λ > 0` and `z = (4/3, 4/3, 4/3)`, `v = (0, 1, 1)`, the `λ` term dominates and turns negative).
3. **Compiling Lean counterexamples**:
   In [`ExpHencky.lean`](Papers/arxiv_2409_01811/ExpHencky.lean):
   - `Papers.arxiv_2409_01811.expHencky_counterexample_negative_lambda` proves failure of `IsTSTSMPlusPlus` and both spectral and hyperelastic `SatisfiesCSP` at `μ = 1`, `λ = -1/2`, `k = 1`, `\hat k = 1` (with `0 < μ`, `0 < 2 μ + 3 λ`, `3/8 < k`, `1/8 < \hat k`).
   - `Papers.arxiv_2409_01811.expHencky_counterexample_small_k` proves failure at `μ = 1`, `λ = 0`, `k = 1/8`, `\hat k = 1`.
   - `Papers.arxiv_2409_01811.expHencky_counterexample_small_khat` proves failure at `μ = 1`, `λ = 100`, `k = 1/2`, `\hat k = 1/16`.
4. **Amended Lean theorems**:
   Under `0 < μ`, `0 ≤ λ`, `3 / 8 < k`, and `1 / 8 < \hat k`, [`ExpHencky.lean`](Papers/arxiv_2409_01811/ExpHencky.lean) proves globally:
   - `Papers.arxiv_2409_01811.expHencky_isTSTSMPlusPlus`,
   - `Papers.arxiv_2409_01811.expHencky_satisfiesCSP`,
   - `Papers.arxiv_2409_01811.expHencky_hyperelastic_satisfiesCSP`, and
   - `Papers.arxiv_2409_01811.expHencky_satisfiesBakerEricksen`.

## Source & Attribution

- **Title**: *A constitutive condition for idealized isotropic Cauchy elasticity involving the logarithmic strain*
- **Author(s)**: Marco Valerio d'Agostino, Sebastian Holthausen, Davide Bernardini, Adam Sky, Ionel-Dumitrel Ghiba, Robert J. Martin, Patrizio Neff
- **Copyright**: Copyright © 2024 Marco Valerio d'Agostino, Sebastian Holthausen, Davide Bernardini, Adam Sky, Ionel-Dumitrel Ghiba, Robert J. Martin, Patrizio Neff (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.01811 (`arXiv:2409.01811v1`); arXiv math.AP (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

**Umbrella**: `Papers.arxiv_2409_01811` ([`Papers/arxiv_2409_01811.lean`](Papers/arxiv_2409_01811/)).

## Scope

- **Compiled TeX coverage**: Every mathematical definition, lemma, proposition, theorem, corollary, constitutive model, and proof argument in the compiled body of `Leblond.tex` (`\end{document}` at line 4218) is formalized faithfully (noting that Section 4 items 1–5 and 7 are heuristic open research questions rather than mathematical claims), including the full hyperelastic and `SO(3)`-equivariant Cauchy-elastic chains of reasoning, Appendix Hilbert-monotonicity (`\label{theorem:mainResult}`, `\ref{remA5}`), Appendix `TSTS-M` hierarchy (`\ref{remarkmon}`), Appendix Hill's equivalence and strict convexity, quadratic Hencky stability vs. non-monotonicity (`\eqref{eq4}`), and the exponentiated Hencky model (Section 4, Item 6).
- **Statement notes**: Three statement discrepancies in `arXiv:2409.01811` are documented with compiling Lean counterexamples and amended theorems in `## Formalization Notes` — in particular, the exponentiated Hencky `CSP` theorem requires explicit parameter bounds `0 ≤ λ`, `3 / 8 < k`, and `1 / 8 < \hat k` alongside `0 < μ` (and the source archive has no `arxiv_metadata.json`, so only `arXiv:2409.01811` is recorded in `SOURCE_LICENSE.txt`).

## Module Architecture

| Module | Lines | Scope (`Leblond.tex`) |
|:--- | ---: |:--- |
| `Kinematics.lean` | 1004 | Section `\label{sec3.01}` (`\eqref{ZJrate01}`, `\eqref{eqfirsteq01}`, `\eqref{eqleblond01}`), Appendix `\label{appendixnotation}` & `\label{appendixhill}` (`\eqref{eqtau1}`, `\eqref{eqtau3}`, repaired `\eqref{eqappendix01}`): left Cauchy–Green tensor `B = F Fᵀ`, velocity gradient `L`, stretching `D`, vorticity `W`, Zaremba–Jaumann rate `D^{ZJ}/Dt`, Cauchy/Kirchhoff push-forwards, corotational power identities, rotating-frame witness, and tangent motion witness `exists_curve_with_strainRate_fin3`. |
| `Eigenbasis.lean` | 1294 | Sections 2.2 & 3.1–3.2 (`prop1`, `cor2`, `lem3`, `\eqref{eq.2}`, `prop5`, `eigenbasis`, `propeqall.2`): eigenbasis PK2 representations for isotropic hyperelasticity and Cauchy elasticity, skew-symmetric eigenframe differentiation (`hasDerivAt_pk2Stress_eigenbasis_distinct`), normal/shear quadratic-form splittings (`prop5_hyperelastic_identities_of_distinct_eigenframe`, `propeqall2_cauchy_identities_of_distinct_eigenframe`, `quadraticCauchyRate_hyperelastic_eq_split`, `quadraticCauchyRate_cauchy_eq_split`), and block positive-definiteness characterizations. |
| `PrincipalStress.lean` | 788 | Subsections 2.3 & 3.3 and Appendix `\label{appendixhill}` (`\eqref{eqeigenvaluessigma}`, `\eqref{eq:princ_stresses_sigmaa}`, `\eqref{eq:princ_stresses_sigma}`, `\eqref{eqtau2}`): stretch/strain/logarithmic reparameterizations (`strainFromStretch`, `strainFromLog`), left stretch `V = √B` and `log V`, spatial eigenframes, principal Cauchy/Kirchhoff stress decompositions, and global spectral-lift pushforwards. |
| `ConstitutivePostulates.lean` | 427 | Introduction (`\eqref{eqCPSdef}`–`\eqref{eq5}`), Subsection 2.3.2 (`\ref{prop3.7}`), Appendix `\label{ips2}` & `\label{appendixtstsm}` (`\ref{remA5}`, `\ref{remarkmon}`): `IsTSTSM`, `IsTSTSMPlus`, `IsTSTSMPlusPlus`, spectral monotonicity equivalence, Baker–Ericksen inequalities `BE⁺`, `SatisfiesCSP`, and `SatisfiesKirchhoffCSP`. |
| `LogarithmicStrain.lean` | 925 | Subsections 2.3 & 3.3 and Section 3: logarithmic-strain chain rule, congruence of `Q_{hyp(1)}` / `Q_{ela(1)}` with `sym (D_{log V} \widehat\sigma)`, unified Daleckii–Krein shear positivity, main `SO(3)`-equivariant and spectral-lift `CSP ↔ TSTS-M⁺⁺` equivalences (`cauchyElastic_satisfiesCSP_iff_isTSTSMPlusPlus`, `cauchyElastic_satisfiesCSP_spectralLift_iff_isTSTSMPlusPlus`, `hyperelastic_satisfiesCSP_iff_isTSTSMPlusPlus`), `BE⁺` and `TSTS-M⁺` consequences, and explicit non-hyperelastic Cauchy-elastic witnesses (`exists_nonHyperelastic_cauchyElastic_satisfiesCSP`, `exists_nonHyperelastic_tensor_cauchyElastic_satisfiesCSP`). |
| `Hill.lean` | 979 | Appendix `\label{appendixhill}` (`\eqref{eqappendix02}`–`\eqref{eqappendix04}`, `\eqref{eqsym01}`, `\eqref{eqsym02}`, `\eqref{eq2.1}`, `\eqref{eq3}`): Kirchhoff distinct-eigenframe splits, quadratic-form congruence, `SO(3)`-equivariant Cauchy-elastic, spectral-lift, and hyperelastic Kirchhoff `CSP ↔ TSTS-M⁺⁺` (`cauchyElastic_satisfiesKirchhoffCSP_iff`, `cauchyElastic_satisfiesKirchhoffCSP_spectralLift_iff`), Hill's inequality, and strict convexity of `\widehat W(log V)`. |
| `Hencky.lean` | 894 | Introduction (`\eqref{eq4}`, L600–609) & Section 2.3.3 (L2321): material logarithmic strain `materialLogStrainSymm`, quadratic Hencky model (`henckyEnergy`, `henckyLogEnergySymm`, `henckyStrainEnergySymm`, `henckyPK2Principal`), Kirchhoff `CSP` & strict convexity under `0 < μ ∧ 0 < 2 μ + 3 λ`, volumetric non-monotonicity, and failure of Cauchy `TSTS-M` and `CSP`. |
| `ExpHencky.lean` | 816 | Section 4, Item 6 (L3573–3577): exponentiated Hencky model (`expHenckyEnergy`, `expHenckyLogEnergySymm`, `expHenckyStrainEnergySymm`, `expHenckyPK2Principal`), global `TSTS-M⁺⁺` / `CSP` / `BE⁺` proofs under `0 < μ`, `0 ≤ λ`, `3/8 < k`, `1/8 < \hat k`, and sharpness counterexamples for omitted bounds. |

## Foundational Reuse

Canonical carriers and shared isotropic matrix analysis are imported directly from `Mathlib`, `TauCeti`, and `PaperLib`:
- `Matrix.PosDef`, `cfc Real.log`, `cfc Real.sqrt`, `ContinuousLinearMap`, `ContDiffOn`, `StrictConvexOn` (`Mathlib`).
- Dyson-series ODE well-posedness and matrix logarithm properties (`TauCeti.Analysis.ODE.DysonSeries`, `TauCeti.Analysis.Matrix.Exponential.Log`).
- Continuum elasticity kinematics (`PaperLib.Analysis.Elasticity.IncompressibleKinematics`: `Matrix.greenStVenant`, `Matrix.rightCauchyGreen`, `Matrix.infinitesimalStrain`, `Matrix.infinitesimalRotation`).
- Symmetric Frobenius inner-product Hilbert space (`PaperLib.Optimization.Conic.SymmFrobenius`: `Matrix.SymmFrobenius`, `symmSingle`, `inner_eq_trace_mul`).
- Elementary symmetric invariants of real symmetric matrices (`PaperLib.LinearAlgebra.Matrix.SymmetricEigenPoly`: `Matrix.eigenEsymm`).
- Permutation-equivariant spectral lifts, spectral-domain regularity, Daleckii–Krein Fréchet derivative, and strong vector/matrix monotonicity equivalences (`PaperLib.Analysis.Matrix.Isotropic.{Defs,Polynomial,SpectralDomain,SpectralDeriv,Monotonicity}`), providing a self-contained proof of `\ref{theorem:mainResult}` under standard Lean axioms.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2409_01811'
lake exe axioms --module 'Papers.arxiv_2409_01811'
```
