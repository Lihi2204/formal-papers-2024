# Structure of Undercompressive Shock Waves in Three-Phase Flow in Porous Media

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of L. F. Lozano, I. Ledoino, B. J. Plohr, and D. Marchesin, *"Structure of undercompressive shock waves in three-phase flow in porous media"* ([`arXiv:2412.04439`](https://arxiv.org/abs/2412.04439), math.AP, 2024).

## Formalization Notes

This document records five mathematical statement discrepancies identified while formalizing L. F. Lozano, I. Ledoino, B. J. Plohr, and D. Marchesin, *"Structure of undercompressive shock waves in three-phase flow in porous media"* (`arXiv:2412.04439`, source file `main.tex`). Each entry includes a compiling counterexample on genuine domain objects satisfying the paper's standing hypotheses together with the sharp amended statement formalized in `Papers/arxiv_2412_04439/`.

---

### 1. Non-symmetry of the capillary diffusion matrix $\mathcal{B}(U) = Q(U) P'(U)$

- **Source location**: Section 2.4.2, `main.tex:375` (`arXiv:2412.04439`).
- **Source statement**: *"In \cite{V.2002}, it is shown that $\mathcal{B}(U)$ is symmetric and positive definite in the interior of the saturation triangle $\Omega$ and $\det \mathcal{B}(U) = 0$ on $\partial \Omega$."*
- **Note**: While both factors $Q(U)$ (`\eqref{system6}`) and $P'(U)$ (`\eqref{PUprima}`) are individually symmetric positive definite on $\mathrm{int}(\Omega)$, they do not generally commute, so their product $\mathcal{B}(U) = Q(U) P'(U)$ is not generally symmetric in $\mathrm{int}(\Omega)$. With unit parameters $\mu_w = \mu_o = \mu_g = c_{ow} = c_{og} = 1$ at $U = (1/4, 1/2) \in \mathrm{int}(\Omega)$, one obtains $\mathcal{B}(U)_{0,1} \neq \mathcal{B}(U)_{1,0}$.
- **Adjusted formulation & Lean counterexample**: The physically invariant property (established in Azevedo–Marchesin–Plohr–Zumbrun 2002) is that $\mathcal{B}(U)$ is *symmetrizable* and positive definite with respect to the $P'(U)$-inner product: $P'(U)\mathcal{B}(U) = P'(U)Q(U)P'(U)$ is symmetric positive definite on $\mathrm{int}(\Omega)$, which guarantees $\det \mathcal{B}(U) > 0$, $\operatorname{tr}\mathcal{B}(U) > 0$, and two strictly positive real eigenvalues (`capillaryB_symmetrized_posDef_of_mem_satTriangleInterior`, `capillaryB_det_pos_of_mem_satTriangleInterior`, `capillaryB_charRoot_real_pos` in `CapillaryDiffusion.lean`). The concrete counterexample is proved in `capillaryB_not_isHermitian_witness` (`CapillaryDiffusion.lean`) and combined with the adjusted formulation in `erratum_L375_capillaryB_not_symmetric` (`ExamplesAndErrata.lean`):

```lean
import Papers.arxiv_2412_04439.ExamplesAndErrata

open Papers.arxiv_2412_04439

example :
    (![(1 / 4 : ℝ), 1 / 2] : Fin 2 → ℝ) ∈ satTriangleInterior ∧
      ¬ (capillaryB 1 1 1 1 1 ![(1 / 4 : ℝ), 1 / 2]).IsHermitian ∧
      (capillaryP' 1 1 ![(1 / 4 : ℝ), 1 / 2] *
        capillaryB 1 1 1 1 1 ![(1 / 4 : ℝ), 1 / 2]).PosDef ∧
      0 < (capillaryB 1 1 1 1 1 ![(1 / 4 : ℝ), 1 / 2]).det :=
  erratum_L375_capillaryB_not_symmetric
```

---

### 2. Speed in the prose example of a left-characteristic $u$-shock

- **Source location**: Section 2.5, `main.tex:435` (`arXiv:2412.04439`).
- **Source statement**: *"For instance, $M \xrightarrow{\CS_u} N$ indicates an undercompressive shock from $M$ to $N$ with $\sigma(M; N) = \lambda_s(M)$ ({\it i.e.}, a left-char.$\,u$-shock)."*
- **Note**: Three lines earlier, Definition `\label{def:charequilibium}` item (3) (`main.tex:432`) defines a left-characteristic $u$-shock by
  $$\lambda_s(U^-) < \sigma = \lambda_f(U^-) \quad \text{and} \quad \lambda_s(U^+) < \sigma < \lambda_f(U^+).$$
  Because $\lambda_s(U^-) < \lambda_f(U^-) = \sigma$, no left-characteristic $u$-shock can satisfy $\sigma(U^-; U^+) = \lambda_s(U^-)$ (which instead characterizes a left-characteristic $s$-shock in Definition `\label{def:charequilibium}` item (1)).
- **Adjusted formulation & Lean counterexample**: The formalization follows Definition `\label{def:charequilibium}` item (3) (`IsLeftCharUShock` in `Defs.lean`). `isLeftCharUShock_speed_ne_slowSpeed` (`ExamplesAndErrata.lean`) proves $\sigma = \lambda_f(U^-) \land \sigma \neq \lambda_s(U^-)$ for every left-characteristic $u$-shock, and `erratum_L435_leftCharUShock_witness` exhibits an explicit admissible left-characteristic $u$-shock along $[G, D]$ at $(\mu_w, \mu_o, \mu_g) = (2, 2, 1)$ ($\nu_G = 4$, $s_M = 1$, $s_L = s_{\mathcal{F}, B}(4, 1)$) with a 2D viscous profile:

```lean
import Papers.arxiv_2412_04439.ExamplesAndErrata

open Papers.arxiv_2412_04439

example :
    let Uminus := invState 2 2 1 .gas (sFBState 4 1)
    let Uplus := invOpposite 2 2 1 .gas
    let σ := invShockSpeed 4 (sFBState 4 1) 1
    Uminus ∈ satTriangleInterior ∧
      Uplus ∈ satTriangle ∧
      IsLeftCharUShock 2 2 1 σ Uminus Uplus ∧
      (∃ γ : ℝ → Fin 2 → ℝ,
        IsRescaledViscousProfile (coreyFlux 2 2 1) (fun _ ↦ 1) σ Uminus Uplus γ) ∧
      σ = fastSpeed 2 2 1 Uminus ∧
      σ ≠ slowSpeed 2 2 1 Uminus :=
  erratum_L435_leftCharUShock_witness
```

---

### 3. Sign discrepancy in the reduced Rankine–Hugoniot equation `\eqref{RankHugParameter}`

- **Source location**: Section 4.1, Equation `\eqref{RankHugParameter}`, `main.tex:565` (`arXiv:2412.04439`).
- **Source statement**:
  $$-\sigma(s_N - s_M) - f(s_N, \nu) - f(s_M, \nu) = 0.$$
- **Note**: Substituting the invariant-line flux reduction (`\eqref{surface7}`) into the 2D Rankine–Hugoniot balance `\eqref{Si9}` yields $f(s_N, \nu) - f(s_M, \nu) - \sigma(s_N - s_M) = 0$, not $-f(s_N, \nu) - f(s_M, \nu)$. Notice that the paper's subsequent Equation `\eqref{identity0}` (`main.tex:584`) is derived from the standard difference $f(s_N, \nu) - f(s_M, \nu) = \sigma(s_N - s_M)$, whereas $-\sigma(s_N - s_M) - f(s_N, \nu) - f(s_M, \nu) = -2 f(s_N, \nu) \neq 0$ for every shock with $s_N \in (0, 1]$ and $\nu > 0$.
- **Adjusted formulation & Lean counterexample**: `satisfiesRankineHugoniot_invState_iff` (`InvariantLines.lean`) proves the equivalence between the 2D Rankine–Hugoniot relation on `coreyFlux` and `MeasureTheory.SatisfiesRankineHugoniot (reducedFlux ν)`, and `reducedRH_identity_iff` proves its equivalence with `\eqref{identity0}`. `erratum_L565_reducedRankHugParameter_sign` (`ExamplesAndErrata.lean`) verifies at $(\mu_w, \mu_o, \mu_g) = (1, 1, 1)$ ($\nu_G = 2$) and interior states $(s_M, s_N) = (1/4, 3/4)$ that both 2D/1D Rankine–Hugoniot and `\eqref{identity0}` hold at $\sigma = \mathrm{invShockSpeed}\; 2\; (1/4)\; (3/4)$, while the printed expression in `\eqref{RankHugParameter}` is nonzero:

```lean
import Papers.arxiv_2412_04439.ExamplesAndErrata

open Papers.arxiv_2412_04439

example :
    let sM : ℝ := 1 / 4
    let sN : ℝ := 3 / 4
    let σ := invShockSpeed 2 sM sN
    invState 1 1 1 .gas sM ∈ satTriangleInterior ∧
      invState 1 1 1 .gas sN ∈ satTriangleInterior ∧
      MeasureTheory.SatisfiesRankineHugoniot (coreyFlux 1 1 1) σ
        (invState 1 1 1 .gas sM) (invState 1 1 1 .gas sN) ∧
      MeasureTheory.SatisfiesRankineHugoniot (reducedFlux 2) σ sM sN ∧
      -σ * (sN - sM) - reducedFlux 2 sN - reducedFlux 2 sM ≠ 0 ∧
      (σ / 2) * reducedDenom 2 sM * reducedDenom 2 sN = sN + sM - 2 * sN * sM :=
  erratum_L565_reducedRankHugParameter_sign
```

---

### 4. Closed triangle $\Omega_{\mathcal{U}}$ versus interior $\mathrm{int}(\Omega_{\mathcal{U}})$ in Corollary `\ref{cor:NuUmbilic}` item (4)

- **Source location**: Section 4.3, Corollary `\ref{cor:NuUmbilic}` item (4), `main.tex:705` (`arXiv:2412.04439`).
- **Source statement**: *"4. $\mathcal{U} \in \Omega_{\mathcal{U}} \iff \nu_O, \nu_G$ and $\nu_W$ are greater than one."*
- **Note**: Definition `\label{def:traingleI}` (`main.tex:674–677`) defines $\Omega_{\mathcal{U}}$ as the closed triangle with vertices $(0, 1/2)$, $(1/2, 0)$, and $(1/2, 1/2)$, while Theorem `\label{Thm:MatostypeI/II}` (`main.tex:679–686`) distinguishes type-$I$ points ($\mathcal{U}$ *inside* $\Omega_{\mathcal{U}}$) from border-type $I/II$ points ($\mathcal{U}$ *on the edges* of $\Omega_{\mathcal{U}}$). Along the boundary edges of $\Omega_{\mathcal{U}}$, one viscosity ratio equals $1$ rather than exceeding $1$.
- **Adjusted formulation & Lean counterexample**: `cor_nuUmbilic` (`ViscosityRegions.lean`) proves both sharp equivalences: $\mathcal{U} \in \mathrm{int}(\Omega_{\mathcal{U}})$ (`omegaUmbilicInterior`) holds iff $\nu_O, \nu_G, \nu_W > 1$, whereas $\mathcal{U} \in \Omega_{\mathcal{U}}$ (`omegaUmbilic`) holds iff $\nu_O, \nu_G, \nu_W \ge 1$. At $(\mu_w, \mu_o, \mu_g) = (1, 2, 1)$, $\mathcal{U} = (1/4, 1/2)$ lies on the boundary edge $u_o = 1/2$ of $\Omega_{\mathcal{U}}$ with $\nu_O = 1$, witnessed by `erratum_L705_omegaUmbilic_boundary_witness` (`ExamplesAndErrata.lean`):

```lean
import Papers.arxiv_2412_04439.ExamplesAndErrata

open Papers.arxiv_2412_04439

example :
    umbilicPoint 1 2 1 ∈ omegaUmbilic ∧
      umbilicPoint 1 2 1 ∉ omegaUmbilicInterior ∧
      viscRatio 1 2 1 .oil = 1 ∧
      1 < viscRatio 1 2 1 .gas ∧
      1 < viscRatio 1 2 1 .water :=
  erratum_L705_omegaUmbilic_boundary_witness
```

---

### 5. Upper endpoint of $GUB^+$ for $\nu_G > 8$ in Lemma `\ref{lem:transnu3bondariesmayor8}` item (3)

- **Source location**: Section 6, Lemma `\ref{lem:transnu3bondariesmayor8}` item (3), `main.tex:1113` (`arXiv:2412.04439`).
- **Source statement**: *"3. The curves $GUB^- \subset \mathcal{T}^-$ and $GUB^+ \subset \mathcal{T}^+$ connecting the points $\widehat{D}_2^*$ and $\widehat{D}_1$, and $\widehat{D}$ and $\widehat{\mathcal{U}}$ respectively."*
- **Note**: For $\nu_G > 8$, every triple $(U^-, U^+, \sigma) \in GUB$ has $U^+ = D \in \partial\Omega$ ($s = 1$) and shock speed $\sigma \in (\sigma(D_1; D), \sigma(D_2^*; D)) = (\sigma(D_1; D), 2)$, matching Figure `\ref{fig:Transiplane1e8}`(b) (`FigureTr3_Version2023.pdf`). Because the right state coordinate along $GUB^+$ is constantly $D$ (never $\mathcal{U}$) and $\mathcal{U} \neq D$, the upper endpoint of $GUB^+$ is $\widecheck{D} = (D, 2)$ (where $GUB^+$ meets $FCB^+$), while $\widehat{\mathcal{U}} = (\mathcal{U}, 2)$ does not belong to the closure $\overline{GUB^+}$.
- **Adjusted formulation & Lean counterexample**: `lem_transnu3bondariesmayor8` (`IdentitySurfaceBoundaries.lean`) proves `invGUBPlus` equals $\{ (B, \sigma) \mid \sigma \in (\sigma(B_1; B), 2) \}$ connecting $\widehat{B}$ and $\widecheck{B} = (B, 2)$, and `lem_transnu3bondariesmayor8_gubPlus_not_mem_closure_umbilic` proves $(\mathcal{U}, 2) \notin \overline{GUB^+}$ for every $\nu_\Gamma > 8$. For $(\mu_w, \mu_o, \mu_g) = (5, 5, 1)$ ($\nu_G = 10 > 8$), `erratum_L1113_gubPlus_upper_endpoint` (`ExamplesAndErrata.lean`) proves $(\mathcal{U}, 2) \notin \overline{GUB^+}$ while $(D, 2) \in \overline{GUB^+}$:

```lean
import Papers.arxiv_2412_04439.ExamplesAndErrata

open Papers.arxiv_2412_04439

example :
    8 < viscRatio 5 5 1 .gas ∧
      (umbilicPoint 5 5 1, (2 : ℝ)) ∉ closure (invGUBPlus 5 5 1 .gas) ∧
      (invOpposite 5 5 1 .gas, (2 : ℝ)) ∈ closure (invGUBPlus 5 5 1 .gas) :=
  erratum_L1113_gubPlus_upper_endpoint
```

## Source & Attribution

- **Title**: *Structure of undercompressive shock waves in three-phase flow in porous media*
- **Author(s)**: L. F. Lozano, I. Ledoino, B. J. Plohr, D. Marchesin
- **Copyright**: Copyright © 2024 L. F. Lozano, I. Ledoino, B. J. Plohr, D. Marchesin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.04439 (`arXiv:2412.04439v1`); arXiv math.AP (publication date 2024-12-05; primary TeX `main.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All theorems, lemmas, and corollaries in this formalization are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms and zero `sorry`s.

- **Analytical coverage**: All mathematical definitions, model equations, invariant-line reductions, viscosity-region classifications, fast and mixed double-contact characterizations, reduced undercompressive intervals (`1 < ν_Γ ≤ 8`, `ν_Γ > 8`, `0 < ν_Γ ≤ 1`), intermediate-equilibrium ODE obstructions, transitional rarefaction wave sequences, the ruled undercompressive shock surface $\mathcal{T}^\pm$ and boundary regimes for $\mathcal{B}(U) = I$, the capillary diffusion matrix structural properties ($\det \mathcal{B} > 0$, $P'$-symmetrizability, real positive eigenvalues, adjugate rescaling, saddle-to-saddle preservation, and general-$\mathcal{B}$ boundary properties), and the bisection invariants and $\delta$-convergence of Appendix A Algorithms 1–3 are formally verified in Lean 4.
- **Computational and numerical boundaries**:
  - **Section 7.4 simulations & general-$\mathcal{B}$ continuation plots**: In Section 7, global construction of the undercompressive shock surface for $\mathcal{B}(U) \neq I$ and the time-dependent Riemann simulation profiles (`t = 100`) rely on numerical PDE/ODE integration (software ELI and Crank–Nicolson finite differences). This formalization proves all underlying structural properties of $\mathcal{B}(U)$ and its boundaries (`CapillaryDiffusion.lean`), proves termination and convergence of the Appendix A bisection routines (`Algorithms.lean`), and analytically verifies the Section 7.4 parameters ($\mu_w = 1$, $\mu_o = 2$, $\mu_g = 3/4$, $c_{ow} = c_{og} = 1$) and initial states $L, R$ (`simulationParams_umbilic_and_capillaryB`). Constructing the full non-invariant 2D heteroclinic shooting surface or simulating the discretized Crank–Nicolson PDE time evolution is outside the analytical scope.
  - **Appendix A bisection routines (`Algorithms.lean`)**: Formalizes the step-level bisection loop invariants, bracket shrinking, iteration bounds, and $\delta$-tolerance convergence given a transversal displacement evaluation on the Sotomayor line $\overline{s}$. Two minor editorial slips in the source text are handled directly: Section 7.2 lines 1242 and 1244 transpose the cross-references `\ref{Alg:2}` and `\ref{Alg:3}` relative to the Appendix A captions, and Algorithm 3 line 1496 writes $\mathbf{d}_{SS}$ in place of $\mathbf{d}_{SSN}$.
- **Statement discrepancies**: Five mathematical statement discrepancies in `main.tex` are documented with compiling genuine-carrier counterexamples and adjusted formulations in [Formalization Notes](#formalization-notes) (`## Formalization Notes`).

## Main Results & Paper-to-Module Map

| Source Location (`main.tex`) | Mathematical Content | Lean Module & Key Declarations |
|:--- |:--- |:--- |
| Sections 2–3 (`sec:MathModel`, `sec:geomUSS`) | Saturation triangle $\Omega$, Corey quadratic flux & Jacobian, characteristic speeds, Hugoniot locus, Lax/crossing/overcompressive shocks, capillary matrices $Q, P', \mathcal{B}$, viscous profile ODEs, equilibrium types, characteristic shocks, bifurcation loci, undercompressive map | `Papers.arxiv_2412_04439.Defs` (`satTriangle`, `coreyFlux`, `coreyJacobian`, `slowSpeed`, `fastSpeed`, `IsLaxSlowShock`, `IsLaxFastShock`, `IsCrossingDiscontinuity`, `capillaryQ`, `capillaryP'`, `capillaryB`, `IsViscousProfile`, `IsRescaledViscousProfile`, `typeEqui_of_lax_id`, `IsLeftCharSShock`, `IsRightCharFShock`, `IsLeftCharUShock`, `undercompressiveSurface`, `undercompressiveMap`) |
| Section 4.1 (`\eqref{surface1}`–`\eqref{identity0}`, `re:paramS`) | Invariant lines $[G, D], [W, E], [O, B]$, effective saturation $s$, viscosity ratio $\nu_\Gamma$, Buckley–Leverett flux $f(s, \nu)$, 2D–1D Rankine–Hugoniot reduction, `\eqref{identity0}` | `Papers.arxiv_2412_04439.InvariantLines` (`InvariantVertex`, `invState`, `effSat`, `viscRatio`, `reducedFlux`, `coreyFlux_invState`, `satisfiesRankineHugoniot_invState_iff`, `reducedRH_identity_iff`) |
| Section 4.2 (`\eqref{eigenoverbif}`, `rem:charspeed`, `\eqref{eq:umbilic}`) | Characteristic speeds $\lambda_a, \lambda_b$, $f'(s) = \lambda_b(s)$, eigenpairs of $DF$ along invariant lines, $s_{\mathcal{U}} = \nu_\Gamma/(1+\nu_\Gamma)$, secondary bifurcation membership | `Papers.arxiv_2412_04439.InvariantEigenpairs` (`lambdaA`, `lambdaB`, `hasDerivAt_reducedFlux`, `isRightEigenvec_lambdaB_invState`, `isLeftEigenvec_lambdaA_invState`, `slowSpeed_invState`, `fastSpeed_invState`, `sUmbilic`, `inSecondaryBifurcationLocus_invState_of_rh`) |
| Sections 4.2 & 5 (`rem:DoubleContact`, `\eqref{eq:extenD}`, `rem:D0E0B0`) | Fast double-contact pair $\mathcal{Y}^\Gamma, \mathrm{Y}^\Gamma$, boundary extensions $\mathbb{B}_1, \mathbb{B}_2$, umbilic extension $\mathbb{B}_0$ ($s = 1/2$), 2D-to-1D heteroclinic reduction & transverse trapping | `Papers.arxiv_2412_04439.InvariantProfiles` (`invState_sUmbilic`, `sFastDoubleLeft`, `sFastDoubleRight`, `sB1`, `sB2`, `sB0`, `isViscousProfile_id_invState_iff`, `eq_invState_along_viscousProfile_of_crossing`) |
| Section 4.3 (`def:traingleI`, `Thm:MatostypeI/II`, `cor:NuUmbilic`, `rem:inflection`, `lemm:DoubleContact`, `rem:UmY2`, `rem:compsISy2`) | Umbilic triangle $\Omega_{\mathcal{U}}$, regions $II_O, II_W, II_G$, trichotomy & viscosity ratios, inflection root $s_{\mathbb{I}}$ & $\lambda_b$ unimodality, fast double contact iff $1 < \nu_\Gamma \le 8$ | `Papers.arxiv_2412_04439.ViscosityRegions` (`omegaUmbilic`, `omegaUmbilicInterior`, `regionIIO`, `regionIIW`, `regionIIG`, `umbilic_type_trichotomy`, `cor_nuUmbilic`, `sInflection`, `fastDoubleContact_exists_iff`, `rem_umY2`, `sFastDoubleLeft_lt_sInflection`) |
| Section 4.3 (mixed ratio & permutation symmetries) | Signed ratio $\nu_\Gamma^-$, mixed-contact umbilic ellipse, water–oil swap & cyclic phase covariance across $F, DF, \lambda_{s,f}$, invariant lines, type-$II$ flanking regions | `Papers.arxiv_2412_04439.PhaseSymmetries` (`viscRatioMinus`, `mixedContactEllipse`, `viscRatioMinus_gas_sq_div_le_eight_iff`, `swapWO`, `rotState`, `InFlankingTypeIIRegion`) |
| Section 4.3 (`lemm:MixedContact` algebraic core) | Off-line $[E, B]$ Hugoniot locus parameterization and cubic double-root reduction ruling out mixed double contact for $(\nu_G^-)^2/\nu_G > 8$ | `Papers.arxiv_2412_04439.MixedContactCubic` (`offLineState`, `cubicG`, `cubicGDeriv`, `offLine_double_root_of_mixedContact`, `no_double_root_cubicG_of_gt`) |
| Section 4.3 (`lemm:MixedContact` & cyclic extension) | Complete characterization: mixed double contact state $\mathrm{X}^\Gamma \in (\mathcal{U}, \mathbb{B}]$ exists iff $(\nu_\Gamma^-)^2/\nu_\Gamma \le 8$ | `Papers.arxiv_2412_04439.MixedContact` (`mixedContact_gas_iff`, `mixedContact_endpoint_D_iff`, `mixedContact_invariantLine_iff`, `inMixedDoubleContactLocus_of_mixedContact`) |
| Section 5 (`thm:x1x2`, `\eqref{eq:x1x2}`–`\eqref{eq:discX2}`) | Explicit shock speed, 1D heteroclinic viscous profiles, characteristic endpoints $s_{\mathfrak{S}}, s_{\mathcal{F}}$, undercompressive interval for $1 < \nu_\Gamma \le 8$ | `Papers.arxiv_2412_04439.ReducedNonClassical` (`invShockSpeed`, `isRescaledViscousProfile_id_of_rh_le_lambdaB`, `sSState`, `sFAState`, `sFBState`, `sB2Star`, `thm_x1x2`) |
| Sections 5–6 (`cor:x1x2r8`, `thm:x1x2x32`, `Claim` line 1145) | Undercompressive intervals for $\nu_\Gamma > 8$ (`cor:x1x2r8`) and $0 < \nu_\Gamma \le 1$ (`thm:x1x2x32`), ODE obstructions, $(\mathcal{U}, \mathbb{B}_0]$ non-existence claim, sharp global iff | `Papers.arxiv_2412_04439.ReducedSharpness` (`cor_x1x2r8`, `cor_x1x2r8_of_viscRatioMinus`, `thm_x1x2x32`, `no_viscousProfile_crossing_above_sUmbilic`, `claim_L1145_no_undercompressive_before_D0`, `admissibleUndercompressive_invState_iff`) |
| Section 5.1 (`thm:transRaref`) | Invariant-line rarefactions, intermediate state $M_3$, transitional rarefaction wave sequences for $0 < \nu_\Gamma < 1$ on $(\mathcal{U}, s_{\mathbb{I}}]$ and $(s_{\mathbb{I}}, 1/2]$ | `Papers.arxiv_2412_04439.TransitionalRarefaction` (`IsInvariantRarefaction`, `sM3State`, `leftCharSShock_sM3State`, `thm_transRaref`) |
| Sections 2.4.2 & 7.1–7.3 (`\eqref{system6}`–`\eqref{V9}`, general $\mathcal{B}$) | SPD proofs for $Q, P'$, $\det\mathcal{B} > 0$ in $\mathrm{int}(\Omega)$, $\det\mathcal{B} = 0$ on $\partial\Omega$, $P'$-symmetrizability & positive real eigenvalues of $\mathcal{B}$, adjugate rescaling, saddle preservation, general-$\mathcal{B}$ boundaries `SCB`, `FCB`, `UCB`, `GUB` | `Papers.arxiv_2412_04439.CapillaryDiffusion` (`capillaryQ_posDef_of_mem_satTriangleInterior`, `capillaryP'_posDef_of_mem_satTriangleInterior`, `capillaryB_det_pos_of_mem_satTriangleInterior`, `capillaryB_symmetrized_posDef_of_mem_satTriangleInterior`, `capillaryB_charRoot_real_pos`, `rescaledViscousField_eq_det_smul`, `crossing_saddles_capillaryB_of_mem_satTriangleInterior`, `generalSCB`, `generalFCB`, `generalUCB`, `generalGUB`) |
| Appendix A (`Alg:1`–`Alg:3`) | Sotomayor line & transversal displacement, bisection invariants, bracket shrinking, step bounds, $\delta$-convergence for Algorithms 1–3 | `Papers.arxiv_2412_04439.Algorithms` (`sotomayorLine`, `sotomayorDispVec`, `isHugoniotSaddleBranch_of_isCrossingDiscontinuity`, `saddleSaddleIter_termination`, `saddleSaddleAlg_correct`, `boundaryBisect_termination`, `boundaryBisect_exists_frontier`, `isCharSSNBranch_of_generalSCB`, `isCharSSNBranch_of_generalUCB`, `ssnBisect_termination`, `ssnAlg_correct`) |
| Section 6 (`\eqref{1060}`, `\eqref{1061}`, ruled surface $\mathcal{T}^\pm$) | Unified endpoint $s_{\mathcal{F}}$, speed monotonicity, ruled curves $\mathcal{C}_M^\pm$, surface projections $\mathcal{T}^\pm$ for $\mathcal{B} = I$, continuity & limits | `Papers.arxiv_2412_04439.IdentitySurface` (`sFState`, `invShockSpeed_strictAntiOn_undercompressiveInterval`, `invCurveMinus`, `invCurvePlus`, `invSurfaceMinus_eq_iUnion`, `invSurfacePlus_eq_iUnion`) |
| Section 6 (`Def:TranBoun`, `lem:transnu4bondaries`, `lem:transnu3bondariesmayor8`, `lem:transnu3bondariesmenor1`, `Claim`, `rem:transitionalBY1`) | Undercompressive boundaries $SCB, FCB, UCB, GUB$, endpoint/limit characterizations across all $\nu_\Gamma$ regimes, $(\mathcal{U}, \mathbb{B}_0]$ gap, mixed-contact compatibility boundary | `Papers.arxiv_2412_04439.IdentitySurfaceBoundaries` (`invSCB`, `invFCB`, `invUCB`, `invGUB`, `lem_transnu4bondaries`, `lem_transnu3bondariesmayor8`, `lem_transnu3bondariesmayor8_gubPlus_not_mem_closure_umbilic`, `lem_transnu3bondariesmenor1`, `identitySurface_gap_before_D0`, `rem_transitionalBY1`) |
| Section 7.4 & formalization notes witnesses | Verification of Section 7.4 physical parameters and initial states $L, R$, Algorithm 2 interior non-vacuity witness, and compiling counterexamples for source discrepancies | `Papers.arxiv_2412_04439.ExamplesAndErrata` (`simulationParams_umbilic_and_capillaryB`, `boundaryBisect_undercompressiveDomain_inhabited_witness`, `erratum_L375_capillaryB_not_symmetric`, `erratum_L435_leftCharUShock_witness`, `erratum_L565_reducedRankHugParameter_sign`, `erratum_L705_omegaUmbilic_boundary_witness`, `erratum_L1113_gubPlus_upper_endpoint`) |
| Umbrella export | Re-exports all 16 paper modules | `Papers/arxiv_2412_04439.lean` |

## Shared Upstream Infrastructure

- `PaperLib.Analysis.ODE.ScalarHeteroclinic` — 1D autonomous phase-line heteroclinic existence (`ODE.exists_strictMono_heteroclinic_of_pos_on_Ioo`, `ODE.exists_strictAnti_heteroclinic_of_neg_on_Ioo`), intermediate-equilibrium obstruction (`ODE.not_exists_heteroclinic_of_root_mem_Ioo`), and invariant-hyperplane trapping (`ODE.eq_zero_along_orbit_of_linear_invariant_nonneg`).
- `PaperLib.Analysis.ODE.PlanarStability` — 2×2 planar equilibrium classification (`ODE.IsPlanarCharRoot`, `ODE.forall_re_neg_of_isPlanarCharRoot_iff`).
- `PaperLib.Analysis.NonlinearKineticDecoupling.KruzkovConservation` — canonical Rankine–Hugoniot jump condition (`MeasureTheory.SatisfiesRankineHugoniot`).
- `PaperLib.NumericalAnalysis.SemiLagrangian.Displacement` — interval bisection primitives (`NumericalAnalysis.bisectionInterval`, `NumericalAnalysis.bisectionMidpoint`).
