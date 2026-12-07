# Bertrand Lightcone Framed Curves in Lorentz–Minkowski 3-Space

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Nozomi Nakatsuyama and Masatomo Takahashi, *Bertrand lightcone framed curves in the Lorentz-Minkowski 3-space* (`arXiv:2412.10708`).

## Formalization Notes

The notes below record typographical and sign discrepancies identified in the compiled LaTeX source `main.tex` of Nozomi Nakatsuyama and Masatomo Takahashi, *Bertrand lightcone framed curves in the Lorentz-Minkowski 3-space* (`arXiv:2412.10708`, submitted 2024-12-14), together with compiling Lean counterexamples on smooth `IsLightconeFramedCurve` objects in [ErrataCounterexamples.lean](Papers/arxiv_2412_10708/ErrataCounterexamples.lean) and the amended formulations proved in the main modules.

1. **Domain of projections $\pi_{41}, \pi_{42}$ (`main.tex:155`, Section 1.1)**
   - **Printed statement**: $\pi_{41} : \Delta_1 \to LC^*$ and $\pi_{42} : \Delta_1 \to LC^*$.
   - **Note**: For $(\mathbf{v}, \mathbf{w}) \in \Delta_1 \subset H^2(-1) \times S^2_1$, $\langle \mathbf{v}, \mathbf{v} \rangle = -1 \neq 0$, so $\mathbf{v} \notin LC^*$; the intended domain is $\Delta_4$.
   - **Counterexample and formalization**: `erratum_pi41_domain` shows $(\mathbf{e}_0, \mathbf{e}_1) \in \Delta_1$ with $\mathbf{e}_0 \notin LC^*$; `pi41`, `pi42 : Delta4 → LCStar` in [LorentzSpace.lean](Papers/arxiv_2412_10708/LorentzSpace.lean) use $\Delta_4$.

2. **Rescaled curvature $\overline{\kappa}_1$ (`main.tex:325`, Section 1.2)**
   - **Printed statement**: Under $\overline{\ell}^+ = c^{-1}\ell^+$, $\overline{\ell}^- = c\ell^-$, the source prints $\overline{\kappa}_1(t) = (-\dot{c}(t) + c(t)\kappa_1(t))/c^2(t)$.
   - **Note**: Differentiating $\overline{\ell}^+$ gives $(\overline{\ell}^+)' = (-\dot{c}/c + \kappa_1)\overline{\ell}^+ + 2(\kappa_3/c)\mathbf{n}$, so the denominator is $c(t)$ rather than $c^2(t)$.
   - **Counterexample and formalization**: `erratum_rescaled_kappa1` evaluates `(e^t(1,1,0), e^{-t}(1,-1,0))` with $c \equiv 2$ at $t = 0$, obtaining $\overline{\kappa}_1(0) = 1 \neq 1/2$; `kappa1_rescaled` in [FundamentalTheorems.lean](Papers/arxiv_2412_10708/FundamentalTheorems.lean) proves $\overline{\kappa}_1 = (-c' + c\kappa_1)/c$.

3. **Parameters in Remark 2.4 (2) (`main.tex:496-498`, Section 2.1)**
   - **Printed statement**: For $\beta(t) \not\equiv 0$, the remark takes $k(t) = \kappa_2(t)$ and $\lambda(t) = \beta(t)$, writing $\overline{\ell}^-(t) = \kappa_2^2(t)\ell^+(t) + \ell^-(t) + 2\beta(t)\mathbf{n}(t)$.
   - **Note**: The mate condition $k(t)\beta(t) = \lambda(t)\kappa_3(t)$ of Theorem 2.2 with $\lambda = \beta$ requires $k = \kappa_3$, and the formula for $\overline{\ell}^-$ from Proposition 2.3 requires coefficient $2k(t) = 2\kappa_3(t)$ rather than $2\beta(t)$ (otherwise $\langle \overline{\ell}^-, \overline{\ell}^- \rangle = 4(\beta^2 - k^2) \neq 0$).
   - **Counterexample and formalization**: `erratum_remark_lightlike_mate_1_re_part2` verifies on the `sin` curve of Example 2 ($\kappa_2 \equiv 0$, $\kappa_3(t) = \sin t$, $\beta(t) = \cos t$) that $k = \kappa_2$ fails $k\beta = \lambda\kappa_3$ at $t = \pi/4$ and both printed $\overline{\ell}^-$ variants leave $\Delta_4$ at $t = 0$; `evolute_lp_lp_of_beta_ne_zero` in [SpecialMates.lean](Papers/arxiv_2412_10708/SpecialMates.lean) uses $k = \kappa_3$ and $\overline{\ell}^- = \kappa_3^2\ell^+ + \ell^- + 2\kappa_3\mathbf{n}$.

4. **Sign of $\overline{\kappa}^T$ in Proposition 2.14 (`main.tex:741`, Section 2.1)**
   - **Printed statement**: $\overline{\kappa}^T(t) = -\bigl((k^2(t)/2 - 1)\kappa_1(t) + k(t)\kappa^T(t) + (k^2(t)/2)\kappa^S(t) + \dot{k}(t)\bigr)$.
   - **Note**: Under the paper's Frenet convention $(\overline{\mathbf{n}}^T)' = \overline{\kappa}_1 \overline{\mathbf{n}}^S + \overline{\kappa}^T \overline{\mathbf{n}}$, direct differentiation gives the opposite overall sign on $\overline{\kappa}^T(t)$ (the other four invariants $\overline{\kappa}_1, \overline{\kappa}^S, \overline{a}, \overline{b}$ match).
   - **Counterexample and formalization**: `erratum_curvature_lightlike_mate_5` shows on the `sin` curve with $k \equiv 1, \lambda = 2\cos t$ at $t = \pi/2$ that $\overline{\kappa}^T(\pi/2) = 1/2 \neq -1/2$; `curvature_tildeLp_lp` in [LightlikeMates.lean](Papers/arxiv_2412_10708/LightlikeMates.lean) proves the exact signs.

5. **Mate definition, $\overline{\ell}^+$ sign, and $\overline{\kappa}^T$ sign in Proposition 2.17 (`main.tex:813, 820`, Section 2.1)**
   - **Printed statement**: In the $(\widetilde{\ell}^+, \overline{\ell}^-)$-mate curvature proposition, the statement prints $\overline{\gamma}(t) = \gamma(t) + \lambda(t)\widetilde{\ell}^-(t)$, $\overline{\ell}^+(t) = (k^2(t)+1)\mathbf{n}^T(t) + 2k(t)\mathbf{n}^S(t) + (k^2(t)-1)\mathbf{n}(t)$, and $\overline{\kappa}^T(t) = (k^2/2 - 1)\kappa_1 + k\kappa^T + (k^2/2)\kappa^S + \dot{k}$.
   - **Note**: As obtained by reflecting Proposition 2.14, the mate curve is $\overline{\gamma} = \gamma + \lambda\widetilde{\ell}^+$ (not $\widetilde{\ell}^-$), the coefficient of $\mathbf{n}^S$ in $\overline{\ell}^+$ is $-2k$ (not $+2k$), and $\overline{\kappa}^T$ carries the negated sign.
   - **Counterexample and formalization**: `erratum_curvature_lightlike_mate_6` shows on the `sin` curve ($k \equiv 1, \lambda = 2\cos t$) that the literal printed curve fails `IsLightconeFramedCurve` ($\langle \overline{\gamma}'(\pi/4), \overline{\mathbf{n}}(\pi/4)\rangle \neq 0$) and the repaired frame has $\overline{\kappa}^T(\pi/2) = -1/2 \neq +1/2$; `curvature_tildeLp_lm` in [LightlikeMates.lean](Papers/arxiv_2412_10708/LightlikeMates.lean) proves the exact formulas.

6. **Definition of $\overline{\ell}^+$ in Remark 2.20 (1) after Proposition 2.19 (`main.tex:933`, Section 2.1)**
   - **Printed statement**: For $k = 0$, the remark prints $\overline{\ell}^+(t) = \widetilde{\ell}^+(t)$ and $\overline{\ell}^-(t) = \mathbf{n}^T(t) + \mathbf{n}(t) = \widetilde{\ell}^+(t)$.
   - **Note**: For a $(\widetilde{\ell}^-, \overline{\ell}^+)$-mate, $\overline{\ell}^+(t) = \widetilde{\ell}^-(t)$ and $\overline{\ell}^-(t) = \widetilde{\ell}^+(t)$; setting both to $\widetilde{\ell}^+(t)$ gives a pair outside $\Delta_4$.
   - **Counterexample and formalization**: `erratum_remark_lightlike_mate_7_case1` confirms on the `sin` curve of Example 2 over $I = (0, \pi/2)$ (where $\kappa_1(s) - \kappa^S(s) = \sin s \neq 0$ everywhere on $I$ and $b \not\equiv 0$) at $t = \pi/4 \in I$ that $(\widetilde{\ell}^+(\pi/4), \widetilde{\ell}^+(\pi/4)) \notin \Delta_4$ and $\widetilde{\ell}^+(\pi/4) \neq \widetilde{\ell}^-(\pi/4)$; `evolute_tildeLm_lp_case0` in [SpecialMates.lean](Papers/arxiv_2412_10708/SpecialMates.lean) uses $\overline{\ell}^+ = \widetilde{\ell}^-$, $\overline{\ell}^- = \widetilde{\ell}^+$.

7. **Sign of $2k\mathbf{n}^S$ in $\overline{\ell}^+$ in Proposition 2.22 (`main.tex:966`, Section 2.1)**
   - **Printed statement**: $\overline{\ell}^+(t) = (k^2(t)+1)\mathbf{n}^T(t) - 2k(t)\mathbf{n}^S(t) - (k^2(t)-1)\mathbf{n}(t)$.
   - **Note**: Reflecting Proposition 2.19 swaps $\overline{\ell}^+$ and $\overline{\ell}^-$, so the $\mathbf{n}^S$ term in $\overline{\ell}^+$ is $+2k(t)\mathbf{n}^S(t)$.
   - **Counterexample and formalization**: `erratum_curvature_lightlike_mate_8` shows on the `sin` curve ($k \equiv -1, \lambda = -2\cos t$) that the printed $\overline{\ell}^+$ fails `IsLightconeFramedCurve` ($\langle \overline{\gamma}'(\pi/4), \overline{\mathbf{n}}(\pi/4)\rangle \neq 0$) and produces $\overline{\kappa}_1(\pi/2) = 2 \neq 0$; `curvature_tildeLm_lm` in [LightlikeMates.lean](Papers/arxiv_2412_10708/LightlikeMates.lean) proves the exact formulas.

8. **Sign of $\kappa^T \sin\theta$ in Proposition 2.24 (`main.tex:1065`, Section 2.2)**
   - **Printed statement**: $\overline{\kappa}_1(t) = \kappa_1(t)\cos\theta(t) - \kappa^T(t)\sin\theta(t)$.
   - **Note**: In the proof of the same proposition (`main.tex:1077`), $(\overline{\mathbf{n}}^T)' = (\kappa_1\cos\theta + \kappa^T\sin\theta)\overline{\mathbf{n}}^S + \dots$ (writing $\overline{\mathbf{n}}^T$ by typo for $\overline{\mathbf{n}}^S$ on line 1077), giving $+\kappa^T\sin\theta$.
   - **Counterexample and formalization**: `erratum_curvature_timelike_mate` checks the `sin` curve with $\theta(t) = t$, $\lambda(t) = \sin t - 1$ at $t = \pi/2$, where $\overline{\kappa}_1(\pi/2) = 1 \neq -1$; `curvature_nT` in [TimelikeMates.lean](Papers/arxiv_2412_10708/TimelikeMates.lean) proves $\overline{\kappa}_1 = \kappa_1\cos\theta + \kappa^T\sin\theta$.

9. **Sign of $\overline{\kappa}^T$ in Proposition 2.30 (`main.tex:1246`, Section 2.3)**
   - **Printed statement**: $\overline{\kappa}^T(t) = \pm(\dot{\theta}(t) + \kappa^T(t))$ (correlated with the $\pm$ sign in $\overline{\mathbf{n}}^T, \overline{\mathbf{n}}$).
   - **Note**: Because both $\overline{\mathbf{n}}^T$ and $\overline{\mathbf{n}}$ carry the same sign $\sigma \in \{+1, -1\}$, their signs cancel in $\overline{\kappa}^T = \langle (\overline{\mathbf{n}}^T)', \overline{\mathbf{n}} \rangle = \sigma^2(\dot{\theta} + \kappa^T) = +(\dot{\theta} + \kappa^T)$ even when $\sigma = -1$. (Intermediate proof lines `main.tex:1260-1267` also have minor typos writing $\sinh(t)$ and $\kappa^S\sinh\theta$ in place of $\sinh\theta(t)$ and $\kappa^S\cosh\theta$.)
   - **Counterexample and formalization**: `erratum_curvature_spacelike_mate2` checks the `sinh` curve with $\sigma = -1$, $\theta \equiv 1$, $\lambda = \tanh 1 (\cosh t - 1)$ at $t = 1$, obtaining $\overline{\kappa}^T(1) = +\sinh 1 \neq -\sinh 1$; `curvature_nS` in [SpacelikeMates.lean](Papers/arxiv_2412_10708/SpacelikeMates.lean) proves the exact $\sigma$-indexed formulas.

10. **Sign of $\overline{\kappa}^T$ in Proposition 2.32 (`main.tex:1369`, Section 2.3)**
    - **Printed statement**: $\overline{\kappa}^T(t) = \mp(\dot{\theta}(t) + \kappa_1(t))$.
    - **Note**: Here $\overline{\mathbf{n}}^T$ carries $-\sigma$ and $\overline{\mathbf{n}}$ carries $+\sigma$, so $\overline{\kappa}^T = -\sigma^2(\dot{\theta} + \kappa_1) = -(\dot{\theta} + \kappa_1)$ for both $\sigma = +1$ and $\sigma = -1$.
    - **Counterexample and formalization**: `erratum_curvature_spacelike_mate3` checks the `sinh` curve with $\sigma = -1$, $\theta(t) = t$, $\lambda(t) = e^{-2t}\cosh t + 1$ at $t = 0$, obtaining $\overline{\kappa}^T(0) = -1 \neq +1$; `curvature_nVec_nS` in [SpacelikeMates.lean](Papers/arxiv_2412_10708/SpacelikeMates.lean) proves the exact $\sigma$-indexed formulas.

11. **Frame labels, curvature swap, and integration constant in proof of Theorem 2.33 (`main.tex:1419-1434`, Section 2.3)**
    - **Printed proof**: Sets $\overline{\ell}^+ = \widetilde{\ell}^- = \mathbf{n}^T + \mathbf{n}$, $\overline{\ell}^- = \widetilde{\ell}^+ = \mathbf{n}^T - \mathbf{n}$, and $\lambda(t) = -\int b(t)\,dt$, asserting $(\overline{\kappa}_1, \overline{\kappa}^T, \overline{\kappa}^S) = (-\kappa^T, \kappa^S, \kappa_1)$.
    - **Note**: By `main.tex:393`, $\widetilde{\ell}^+ = \mathbf{n}^T + \mathbf{n}$ and $\widetilde{\ell}^- = \mathbf{n}^T - \mathbf{n}$ (swapped in the proof; using $(\widetilde{\ell}^+, \widetilde{\ell}^-)$ reverses $\overline{\mathbf{n}} = -\mathbf{n}^S$, whereas $(\widetilde{\ell}^-, \widetilde{\ell}^+)$ gives $\overline{\mathbf{n}} = +\mathbf{n}^S$). For $(\overline{\ell}^+, \overline{\ell}^-) = (\widetilde{\ell}^-, \widetilde{\ell}^+)$, the true curvatures are $(\overline{\kappa}_1, \overline{\kappa}^T, \overline{\kappa}^S) = (-\kappa^T, \kappa_1, \kappa^S)$ (the labels $\kappa^S$ and $\kappa_1$ are swapped in `main.tex:1433`). Moreover, when $b$ vanishes identically or on a subinterval, a nonzero integration constant $c$ is needed in $\lambda(t) = c - \int_{t_0}^t b(s)\,ds$ so that $\lambda \not\equiv 0$.
    - **Counterexample and formalization**: `erratum_spacelike_mate4_proof` verifies all three points on the `sinh` curve and `example1GammaNe 1 0 1 2`; `isBertrandCurve_nS_nVec` and `curvature_nS_nVec` in [SpacelikeMates.lean](Papers/arxiv_2412_10708/SpacelikeMates.lean) formalize the exact construction and curvatures.

12. **Sign discrepancies in Example 1 (`main.tex:1458, 1475, 1479`, Section 3)**
    - **Printed statement**: For $n \neq m$, the third coordinate of $\gamma$ prints $-(q/2)(\dots)$; for $(\widetilde{\ell}^-, \overline{\ell}^\pm)$-mates, it prints $\lambda(t) = -((k(t)p - q)/n)\sin mt$; and for $(\mathbf{n}, \overline{\mathbf{n}}^S)$-mates, it prints $\lambda(t) = ((p\tanh\theta(t) - q)/n)\sin mt$.
    - **Note**: Matching $\dot{\gamma} = \alpha\ell^+ + \beta\ell^-$ requires $+(q/2)$ in the third coordinate of $\gamma$; Theorem 2.18 requires $+((k(t)p - q)/n)\sin mt$; and Theorem 2.31 requires $((q - p\tanh\theta(t))/n)\sin mt$.
    - **Counterexample and formalization**: `erratum_example1` tests $p = 3, q = 1, n = 1, m = 2$ at $t = \pi/4$ (with $k \equiv 1$ and $\theta \equiv 0$); `example1GammaNe`, `example1Ne_bertrand_types`, and `example1Eq_bertrand_types` in [Examples.lean](Papers/arxiv_2412_10708/Examples.lean) use the exact amended formulas.

13. **Sign discrepancies in Example 2 (`main.tex:1512, 1522`, Section 3)**
    - **Printed statement**: For the $\sin$ curve with $k(t) = 1$, `main.tex:1512` prints $\lambda(t) = -2\cos t$ for $(\widetilde{\ell}^+, \overline{\ell}^\pm)$-mates; for the $\sinh$ curve, `main.tex:1522` prints $\lambda(t) = -\tanh\theta(t)\,(\cosh t - 1)$ for $(\mathbf{n}^S, \overline{\mathbf{n}}^S)$-mates.
    - **Note**: With $\kappa_1 = \kappa_2 = 0$, $\kappa_3 = \sin t$, $\alpha = \sin t\cos t$, $\beta = \cos t$, Theorem 2.13 requires $\lambda(t) = +2\cos t$ when $k \equiv 1$ (while $k \equiv -1$ indeed uses $-2\cos t$). Similarly, with $\kappa_1 = \kappa_2 = 0$, $\kappa_3 = \sinh t$, $\alpha = \sinh t\cosh t$, $\beta = -\sinh t$, Theorem 2.29 requires $\lambda(t) = +\tanh\theta(t)\,(\cosh t - 1)$.
    - **Counterexample and formalization**: `erratum_example2` checks the $\sin$ curve at $t = \pi/4$ and the $\sinh$ curve with $\theta \equiv 1$ at $t = 1$; `example2Sin_bertrand` and `example2Sinh_bertrand` in [Examples.lean](Papers/arxiv_2412_10708/Examples.lean) prove the repaired parameterizations.

## Source & Attribution

- **Title**: *Bertrand lightcone framed curves in the Lorentz-Minkowski 3-space*
- **Author(s)**: Nozomi Nakatsuyama, Masatomo Takahashi
- **Copyright**: Copyright © 2024 Nozomi Nakatsuyama, Masatomo Takahashi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.10708 (`arXiv:2412.10708v1`); arXiv math.DG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, theorems, propositions, remarks, and worked examples across Sections 1–3 of `arXiv:2412.10708` (submitted 2024-12-14) are formalized and verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s and no additional axioms.

Where the compiled preprint contains sign, domain, or parameter typos in formulas or worked examples, the main modules prove the corrected mathematical statements and `## Formalization Notes` + [ErrataCounterexamples.lean](Papers/arxiv_2412_10708/ErrataCounterexamples.lean) document each discrepancy with concrete compiling counterexamples.

## Module Structure

Umbrella entrypoint: [Papers/arxiv_2412_10708.lean](Papers/arxiv_2412_10708/) (namespace `Papers.arxiv_2412_10708`).

| Module | Source Section | Main Formalized Content |
|:--- |:--- |:--- |
| [LorentzSpace.lean](Papers/arxiv_2412_10708/LorentzSpace.lean) | Section 1.1 & Section 2 | Lorentz–Minkowski space `ℝ³₁` (`lorentzSign`, `minkowskiInner`, `minkowskiCross`), quadrics (`H2`, `S2_1`, `LCStar`, `S1Plus`), double Legendrian fibrations (`Delta1`, `Delta4`, `phiEquiv`, contact 1-form pullbacks), Lorentz groups `O12` and `SO12`, and `IsOpenInterval` / `DenseNonzeroOn`. |
| [LightconeFrame.lean](Papers/arxiv_2412_10708/LightconeFrame.lean) | Section 1.2 | `IsLightconeFramedCurve`, `IsLightconeFramedBaseCurve`, orthonormal frame `{nT, nS, nVec}`, curvatures `(kappa1, kappa2, kappa3, alphaCoeff, betaCoeff)` and `(kappaT, kappaS, aCoeff, bCoeff)`, Frenet derivatives, and causal velocity classification. |
| [FundamentalTheorems.lean](Papers/arxiv_2412_10708/FundamentalTheorems.lean) | Section 1.2 | `IsCongruent`, `uniqueness`, `existence` (via linear propagator ODE), `IsLightconeFramedCurve.reflection`, frame rescaling (`kappa1_rescaled`, `kappa2_rescaled`, `kappa3_rescaled`, `alphaCoeff_rescaled`, `betaCoeff_rescaled`), `IsAdaptedFrame`, `exists_adaptedFrame`, `IsLightconeCircleFrame`, and `exists_theta_of_isLightconeCircleFrame`. |
| [LightlikeMates.lean](Papers/arxiv_2412_10708/LightlikeMates.lean) | Section 2 & Section 2.1 | `AreMates`, `IsBertrandCurve`, auxiliary lightlike vectors `ellTildePlus` and `ellTildeMinus`, and all 8 lightlike Bertrand characterizations and curvature propositions (`(ℓ^+, ℓ̄^+)`, `(ℓ^+, ℓ̄^-)`, `(ℓ^-, ℓ̄^+)`, `(ℓ^-, ℓ̄^-)`, `(ℓ̃^+, ℓ̄^+)`, `(ℓ̃^+, ℓ̄^-)`, `(ℓ̃^-, ℓ̄^+)`, `(ℓ̃^-, ℓ̄^-)`). |
| [TimelikeMates.lean](Papers/arxiv_2412_10708/TimelikeMates.lean) | Section 2.2 | Timelike `(n^T, n̄^T)`-mate characterization (`isBertrandCurve_nT_iff`), curvature formulas (`curvature_nT`), and lightcone-circle frame special case (`isBertrandCurve_nT_of_lightconeCircleFrame`). |
| [SpacelikeMates.lean](Papers/arxiv_2412_10708/SpacelikeMates.lean) | Section 2.3 | `lambda_const_of_areMates_nVec` and all 4 spacelike Bertrand characterizations and curvature formulas (`(n, n̄)`, `(n^S, n̄^S)`, `(n, n̄^S)`, `(n^S, n̄)` including the pseudo-circular involute construction `isBertrandCurve_nS_nVec`). |
| [SpecialMates.lean](Papers/arxiv_2412_10708/SpecialMates.lean) | Section 2 & Section 2.1 Remarks | Auxiliary frame characterization (`isLightconeFramedCurve_ellTilde_iff`, `exists_not_isLightconeFramedCurve_ellTilde`) and mixed-type / pseudo-circular evolute remarks (`evolute_lp_lp_*`, `evolute_lm_lp_*`, `evolute_tildeLp_lp_*`, `evolute_tildeLm_lp_*`). |
| [Examples.lean](Papers/arxiv_2412_10708/Examples.lean) | Section 3 | Worked examples: `Example 1` (`example1GammaNe`, `example1GammaEq`, curvatures, and all 13 Bertrand types) and `Example 2` (general integral family, mixed-type `sin` curve, and spacelike `sinh` curve with causal classifications and Bertrand specializations). |
| [ErrataCounterexamples.lean](Papers/arxiv_2412_10708/ErrataCounterexamples.lean) | Sections 1–3 | Concrete compiling counterexamples on smooth `IsLightconeFramedCurve` objects for the statement discrepancies catalogued in `## Formalization Notes`. |
