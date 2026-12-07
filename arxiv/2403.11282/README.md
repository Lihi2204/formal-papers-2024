# On non-Newtonian Helices in Multiplicative Euclidean Space

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A complete, `sorry`-free Lean 4 formalization of Aykut Has and Beyhan Yılmaz, *On non-Newtonian Helices in Multiplicative Euclidean Space*, `arXiv:2403.11282v1` (2024), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope & Mathematical Content

All declarations are scoped inside `namespace Papers.arxiv_2403_11282` and built on canonical `Mathlib` and `PaperLib` carriers (`PaperLib.Geometry.DifferentialGeometry.FrenetSerret` and `PaperLib.Geometry.DifferentialGeometry.Lancret`):

- **Section 2 & Table 1 (`Arithmetic.lean`)**: Multiplicative field $\mathbb{R}_* = (0, \infty)$ formalized as the subtype `RStar := { x : ℝ // 0 < x }` (`addStar`, `subStar`, `mulStar`, `divStar`, `powStar`, `rpowStar`, `sqrtStar`, `sinStar`, `cosStar`, `tanStar`, `cotStar`, `arccosStar`, `arctanStar`) and the exponential/logarithmic isomorphism pair `ofReal` / `logStar`.
- **Section 3 (`Arithmetic.lean`, `CalculusAndFrenet.lean`)**: Multiplicative Euclidean space $\mathbb{E}_*^3$ (`EStar3`), inner product, norm, cross product, multiplicative angle, multiplicative unit sphere $\mathbb{S}_*^2$ (`MulSphere2`), multiplicative differentiation and integration, arc length, unit-speed parameterization, and the multiplicative Frenet–Serret frame $\{\mathbf{t}, \mathbf{n}, \mathbf{b}\}$, curvature $\kappa$, and torsion $\tau$.
- **Section 4.1 (`SphericalIndicatrices.lean`)**: Multiplicative spherical indicatrices of the tangent, principal normal, and binormal vectors—establishing their arc lengths, Frenet frames, curvatures, and torsions (Propositions 4.1, 4.3, 4.4, 4.6, 4.7, 4.9 and Theorems 4.2, 4.5, 4.8). The frame-vector theorems use sharp regularity (`C_*^3` for `tangentIndicatrix_frenet_vectors`; `C_*^4` for `normalIndicatrix_frenet_vectors`, `normalIndicatrix_frenet_vectors_div_free`, and `binormalIndicatrix_frenet_vectors`). For Theorem 4.5, both the source's division-by-$\sigma$ formula (`normalIndicatrix_frenet_vectors`, guarded by `mulSlantRatio x s ≠ zeroStar`) and the unconditional division-free formula (`normalIndicatrix_frenet_vectors_div_free`) are formalized and proved equivalent (`normalIndicatrix_normal_eq_div_free`). For Proposition 4.7, Theorem 4.8, and Proposition 4.9, the formalization makes explicit the paper's implicit orientation convention `0 < logStar (mulTorsion x s)` (equivalently $\tau(s) > 0_*$), which is required for $\|\mathbf{b}^*(s)\|_* = \tau(s)$, $T_b = -_*\mathbf{n}$, and $f(s) = \tau(s) /_* \kappa(s) > 0_*$.
- **Section 4.2 (`Helices.lean`, `GCladAndHierarchy.lean`)**: Multiplicative general helices, slant helices, clad helices, and $g$-clad helices (Definitions 4.1–4.4), together with their necessary and sufficient ratio characterizations over arbitrary connected open intervals `I ⊂ ℝ_*` (`IsOpen (logStar '' I)` and `IsPreconnected (logStar '' I)`), the pointwise slant-axis decomposition over open domains `I ⊂ ℝ_*`, and the nested inclusion hierarchy $\text{general} \subset \text{slant} \subset \text{clad} \subset \text{g-clad}$ (Theorems 4.11, 4.13, 4.15, 4.16 and Conclusion 1), with strictness formalized for the first inclusion ($\text{general} \subsetneq \text{slant}$).
- **Concrete Witnesses & Formalization Notes (`Examples.lean`, `ErrataCounterexamples.lean`)**: Explicit unit-speed multiplicative general helix and strictly slant helix examples, plus genuine-carrier counterexamples for source discrepancies documented in `## Formalization Notes`.

## Module Map

| File | Content |
|:--- |:--- |
| [`Arithmetic.lean`](Papers/arxiv_2403_11282/Arithmetic.lean) | Multiplicative arithmetic on `RStar` and geometry on $\mathbb{E}_*^3$ |
| [`CalculusAndFrenet.lean`](Papers/arxiv_2403_11282/CalculusAndFrenet.lean) | Multiplicative calculus, arc length, and Frenet–Serret apparatus |
| [`SphericalIndicatrices.lean`](Papers/arxiv_2403_11282/SphericalIndicatrices.lean) | Tangent, normal, and binormal spherical indicatrices (Section 4.1) |
| [`Helices.lean`](Papers/arxiv_2403_11282/Helices.lean) | General, slant, and clad multiplicative helices (Section 4.2) |
| [`GCladAndHierarchy.lean`](Papers/arxiv_2403_11282/GCladAndHierarchy.lean) | Multiplicative $g$-clad helices and inclusion hierarchy (Section 4.2) |
| [`Examples.lean`](Papers/arxiv_2403_11282/Examples.lean) | Concrete unit-speed general and strictly slant helix witnesses |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2403_11282/ErrataCounterexamples.lean) | Genuine-carrier counterexamples for formalization notes |

## Formalization Notes

The notes below record mathematical discrepancies and implicit hypotheses identified in the compiled LaTeX source (`elsarticle-template-num.tex`) of Aykut Has and Beyhan Yılmaz, *On non-Newtonian Helices in Multiplicative Euclidean Space*, `arXiv:2403.11282v1` (<https://arxiv.org/abs/2403.11282>), together with their adjusted formulations and compiling counterexamples in [`ErrataCounterexamples.lean`](Papers/arxiv_2403_11282/ErrataCounterexamples.lean).

In addition to the numbered items below, three minor source conditions are handled explicitly:
- **Proposition 4.1 (ordinary integral display)**: Proposition 4.1 equates $s_t = \int_*^s \kappa(u) \cdot_* d_* u$ with $e^{\int^s \frac{1}{u}\kappa(u)\,du}$, omitting the $\log$ inside the ordinary integral (by the definition of the multiplicative integral, $\int_{*s_0}^s \kappa(u)\cdot_* d_* u = e^{\int_{\log s_0}^{\log s} \log \kappa(e^t)\,dt} = e^{\int_{s_0}^s \frac{\log \kappa(u)}{u}\,du}$). The Lean theorem `tangentIndicatrix_arcLength` proves the exact multiplicative integral identity `mulArcLength (tangentIndicatrix x) s₀ s = mulStarIntegral (mulCurvature x) s₀ s`.
- **Theorem 4.5 (implicit $\sigma(s) \neq 0_*$ guard in $N_n$)**: Theorem 4.5 writes $N_n = \frac{\sigma}{\mu} \cdot_* (B_t -_* \frac{1_*}{\sigma} \cdot_* \mathbf{n})$, dividing by $\sigma(s)$. In Lean, `normalIndicatrix_frenet_vectors` retains this exact formula under the explicit guard `mulSlantRatio x s ≠ zeroStar`, while `normalIndicatrix_frenet_vectors_div_free` proves the unconditional division-free form $N_n = \frac{1_*}{\mu} \cdot_* (-_* \mathbf{n} +_* \sigma \cdot_* B_t)$ (and `normalIndicatrix_normal_eq_div_free` proves they agree whenever $\sigma(s) \neq 0_*$).
- **Proposition 4.7, Theorem 4.8, and Proposition 4.9 (implicit $\tau(s) > 0_*$ orientation convention)**: These results implicitly assume `0 < logStar (mulTorsion x s)` (i.e., $\tau(s) > 0_*$), which is stated explicitly as a hypothesis in `binormalIndicatrix_arcLength`, `binormalIndicatrix_frenet_vectors`, and `binormalIndicatrix_curvatures`.

1. **Section 3 (line 270) vs. Figure 4 caption (line 275): third coordinate of the multiplicative circle**
   - *Source statement*: The text defines the multiplicative circle $\mathbf{x}(s) = e^{-2} \cdot_* (e^{1/2} \cos_* 2s,\ e^{1/2} \cdot_* \sin_* 2s,\ e^{\sqrt{3}})$, whereas the Figure 4 caption writes $z = e^{\sqrt{3}/2}$.
   - *Discrepancy & repair*: Under multiplicative scalar multiplication ($c \cdot_* z = e^{\log c \cdot \log z}$), the third coordinate is $e^{-2} \cdot_* e^{\sqrt{3}} = e^{-2\sqrt{3}} \neq e^{\sqrt{3}/2}$.
   - *Counterexample*: `Papers.arxiv_2403_11282.erratum_section3_circle_z_coord`.

2. **Section 3 (line 282) and Section 4.2, Example 4.12 (line 507): literal $e^s$ factor in the third coordinate of the general helix**
   - *Source statement*: Both displays write $\mathbf{x}(s) = \left((e^3 /_* e^5) \cdot_* \cos_* s,\ (e^3 /_* e^5) \cdot_* \sin_* s,\ (e^4 /_* e^5) \cdot_* e^s\right)$, yet immediately state $\mathbf{t}_3(s) = e^4 /_* e^5$, unit speed, $\kappa = e^3 /_* e^5$, and $\tau = e^4 /_* e^5$.
   - *Discrepancy & repair*: With $e^s$ as printed ($\log x_3(e^t) = \frac{4}{5} e^t$), the curve is not unit-speed: at $s = 1_*$, $\|\mathbf{x}^*(1_*)\|_* = e^{\sqrt{9/25 + (16/25)e^2}} \neq 1_*$. Replacing $e^s$ by $s$ yields the true unit-speed multiplicative general helix `mulGeneralHelixExample` matching every stated Frenet vector and invariant.
   - *Counterexample*: `Papers.arxiv_2403_11282.erratum_example4_13_non_unit_speed`.

3. **Section 4.1, Theorem 4.5 (line 442): sign of $\sigma \cdot_* \mathbf{n}$ in the binormal $B_n$ of the normal indicatrix**
   - *Source statement*: Theorem 4.5 writes $B_n = \frac{1_*}{e^{(1+(\log_* \sigma)^2)^{1/2}}} \cdot_* \left(\frac{1_*}{e^{(1+(\log_* f)^2)^{1/2}}} \cdot_* (f \cdot_* \mathbf{t} +_* \mathbf{b}) -_* \mathbf{n} \cdot_* \sigma\right)$.
   - *Discrepancy & repair*: Differentiating $T_n$ along the normal indicatrix yields $B_n = \frac{1_*}{\mu} \cdot_* (B_t +_* \sigma \cdot_* \mathbf{n})$ with a plus sign $+_* \sigma \cdot_* \mathbf{n}$ (`normalIndicatrix_frenet_vectors`). Whenever $\sigma(s) \neq 0_*$, the minus sign produces a distinct vector whose multiplicative inner product with $\mathbf{n}$ has the opposite sign.
   - *Counterexample*: `Papers.arxiv_2403_11282.erratum_thm4_5_binormal_sign`.

4. **Section 4.1, Proposition 4.6 (Eq. (11), lines 449–451) and Section 4.2, Theorem 4.15 (line 625): omitted $1/2$ exponents and wrong $\tau_n$ argument**
   - *Source statement*: Proposition 4.6 writes $\kappa_n = e^{1 + (\log_* \sigma)^2}$, $\tau_n = \Gamma \cdot_* e^{1 + (\log_* f(s))^2}$, and $\Gamma = \frac{\sigma^*}{e^{\log\kappa (1 + (\log f(s))^2)(1 + (\log \sigma(s))^2)^{3/2}}}$ (line 451), and Theorem 4.15 writes $\Gamma = \frac{\sigma^*}{\kappa \cdot_* (e +_* f^{2*}) \cdot_* (e +_* \sigma^{2*})^{3/2*}}$.
   - *Discrepancy & repair*: All four expressions omit the square-root exponent $1/2$, and $\tau_n$ also writes $f(s)$ in place of $\sigma(s)$: the true normal-indicatrix curvature and torsion are $\kappa_n = e^{(1 + (\log_* \sigma)^2)^{1/2}}$ and $\tau_n = \Gamma \cdot_* e^{(1 + (\log_* \sigma)^2)^{1/2}}$ (`normalIndicatrix_curvatures`, matching the paper's own lines 633–634), and the true clad ratio is $\Gamma = \frac{\sigma^*}{\kappa \cdot_* (e +_* f^{2*})^{1/2*} \cdot_* (e +_* \sigma^{2*})^{3/2*}}$ (`isMulCladHelix_iff_mulCladRatio_const`).
   - *Counterexample*: `Papers.arxiv_2403_11282.erratum_prop4_6_and_thm4_18_exponents`.

5. **Section 4.1, Proposition 4.9 (line 473): $\log_* \sigma(s)$ in place of $\log_* f(s)$ in the torsion $\tau_b$ of the binormal indicatrix**
   - *Source statement*: Proposition 4.9 writes $\tau_b = \frac{-_* \sigma(s) \cdot_* e^{(1 + (\log_* \sigma(s))^2)^{1/2}}}{f(s)}$.
   - *Discrepancy & repair*: In the binormal indicatrix, $T_b = -\mathbf{n}$ and $N_b = \frac{1_*}{\lambda} \cdot_* (\mathbf{t} -_* f \cdot_* \mathbf{b})$ involve $f = \tau /_* \kappa$, so differentiating $B_b$ gives $\tau_b = \frac{-_* \sigma(s) \cdot_* e^{(1 + (\log_* f(s))^2)^{1/2}}}{f(s)}$ (`binormalIndicatrix_curvatures`).
   - *Counterexample*: `Papers.arxiv_2403_11282.erratum_prop4_9_torsion_arg`.

6. **Section 4.1, Example 4.10 (line 481): degenerate straight-line curve**
   - *Source statement*: Example 4.10 presents $\mathbf{x}(s) = (e^s, e^{e^2/2}, e^{e^3/6})$ as a regular curve with non-vanishing curvature and spherical indicatrices.
   - *Discrepancy & repair*: Under the logarithmic isomorphism $\log \mathbf{x}(e^t) = (e^t, e^2/2, e^3/6)$, the second and third coordinates are constant, so $\mathbf{x}$ is a straight line with $\kappa(s) = 0_*$ identically (and $\|\mathbf{x}^*(1_*)\|_* = e^e \neq 1_*$), so its principal normal and binormal indicatrices are undefined.
   - *Counterexample*: `Papers.arxiv_2403_11282.erratum_example4_10_zero_curvature`.

7. **Section 4.2, proof of Theorem 4.13 (Eqs. (16) & (18), lines 546–575): intermediate constancy claim for $\langle \mathbf{b}(s), \mathbf{v} \rangle_*$**
   - *Source statement*: While proving Theorem 4.13, the proof sets $c = \langle \mathbf{b}(s), \mathbf{v} \rangle_*$ with constant $c \in \mathbb{R}_*$ for the slant helix axis $\mathbf{v}$ (Eq. (16)) and substitutes $c$ into Eq. (18).
   - *Discrepancy & repair*: The theorem statement itself is true and formalized via the multiplicative tangent-indicatrix reduction (`isMulSlantHelix_iff_mulSlantRatio_const`), whereas the intermediate claim that $\langle \mathbf{b}(s), \mathbf{v} \rangle_*$ is constant fails: on the unit-speed multiplicative slant helix `mulSlantHelixExample` with axis $\mathbf{v} = (0_*, 0_*, 1_*)$, $\langle \mathbf{b}(0_*), \mathbf{v} \rangle_* = e^{\sqrt{3}/2}$ while $\langle \mathbf{b}(e^{\pi/6}), \mathbf{v} \rangle_* = e^{3/4} \neq e^{\sqrt{3}/2}$.
   - *Counterexample*: `Papers.arxiv_2403_11282.erratum_thm4_15_binormal_component_nonconstant`.

8. **Section 4.2, Example 4.14 (lines 605–607): non-unit-speed parameterization**
   - *Source statement*: Example 4.14 exhibits $\mathbf{x}(s) = \left(e^{\frac{9}{400}\sin(\log_* s + \log 25) + \frac{25}{144}\sin(\log_* s + \log 9)},\ e^{-\frac{9}{400}\cos(\log_* s + \log 25) + \frac{25}{144}\cos(\log_* s + \log 9)},\ e^{\frac{15}{136}\sin(\log_* s + \log 17)}\right)$ as a unit-speed multiplicative slant helix.
   - *Discrepancy & repair*: At $s = 0_*$, $\|\mathbf{x}^*(0_*)\|_* \neq 1_*$ because the Euclidean speed squared is $\left(\frac{9}{400}\cos\log 25 + \frac{25}{144}\cos\log 9\right)^2 + \left(\frac{9}{400}\sin\log 25 + \frac{25}{144}\sin\log 9\right)^2 + \left(\frac{15}{136}\cos\log 17\right)^2 < 1$. A genuine unit-speed multiplicative slant helix witness is provided by `mulSlantHelixExample` (`mulSlantHelixExample_unitSpeed`, `mulSlantHelixExample_isMulSlantHelix_and_not_general`).
   - *Counterexample*: `Papers.arxiv_2403_11282.erratum_example4_16_non_unit_speed`.

9. **Section 4.2, Example 4.17 (lines 680–682): non-unit-speed parameterization**
   - *Source statement*: Example 4.17 exhibits $\mathbf{x}(s) = \left(e^{18\cos(3\log_* s)\cos(6\cos(3\log_* s))},\ e^{-18\cos(3\log_* s)\sin(6\cos(3\log_* s))},\ e^{\sin(2\log_* s)}\right)$ as a unit-speed multiplicative clad helix.
   - *Discrepancy & repair*: At $s = 0_*$, $\log(\mathbf{x}(e^t))'(0) = (0, 0, 2)$, so $\|\mathbf{x}^*(0_*)\|_* = e^2 \neq 1_*$.
   - *Counterexample*: `Papers.arxiv_2403_11282.erratum_example4_22_non_unit_speed`.

## Source & Attribution

- **Title**: On non-Newtonian Helices in Multiplicative Euclidean Space
- **Authors / Creators**: Aykut Has, Beyhan Yılmaz
- **Source**: `arXiv:2403.11282v1` (<https://arxiv.org/abs/2403.11282>)
- **Copyright**: Copyright © 2024 the author(s)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see CC BY 4.0 Section 5 at <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Adaptation / Modification Notice**: This directory contains an AI-generated Lean 4 formalization adapted from the source preprint `arXiv:2403.11282v1` by translating and formally proving its mathematical definitions, theorems, and examples in Lean 4, with documented repairs in `## Formalization Notes`.
- **Non-Endorsement**: No endorsement by the original authors or by arXiv is implied.
