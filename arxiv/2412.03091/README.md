# Fast Energy Decay for Damped Wave Equations with a Potential and Rotational Inertia Terms (`arXiv:2412.03091`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the damped wave equation with a positive potential and rotational inertia on the real line:

$$u_{tt} - u_{ttxx} - u_{xx} + V(x) u + u_t = 0, \qquad (t, x) \in (0, \infty) \times \mathbb{R},$$

with initial data $u(0, \cdot) = u_0$, $u_t(0, \cdot) = u_1$.

## Formalization Notes

Target source: `main.tex` (`arXiv:2412.03091`, DOI `10.1016/j.jmaa.2025.129939`), Ruy Coimbra Charão & Ryo Ikehata, *"Fast energy decay for damped wave equations with a potential and rotational inertia terms"*.

All counterexamples below are formalized under standard Lean axioms in `Papers/arxiv_2412_03091/Errata.lean` on genuine `TauCeti.Wkp (volume : Measure ℝ) ⊤ 2 k` ($H^k(\mathbb{R})$) and `BC²(ℝ)` objects satisfying every standing and local assumption of the paper (`(V.1)`, $\alpha^2 \lVert V \rVert_\infty < 1$, and `(u₀ + u₁ - Δu₁) / √V ∈ L²(ℝ)`).

### 1. Missing `1/2` Factor on $\lVert u(t) \rVert^2$ in Lemma 2.1 (and Downstream Bound for $K(t)$)

- **Source location**: Lemma 2.1 (`main.tex:191, 217–220`) and downstream bound `K(t) ≤ J₁²` (`main.tex:469–470`).
- **Note**: In the proof of Lemma 2.1, the energy identity for $w(t) = \int_0^t u(s)\,ds$ at `main.tex:206` gives
  $$\frac{1}{2}\big(\lVert w_t(t)\rVert^2 + \lVert \nabla w_t(t)\rVert^2 + \lVert \nabla w(t)\rVert^2 + \lVert \sqrt{V} w(t)\rVert^2\big) + \int_0^t \lVert w_s(s)\rVert^2\,ds = \dots,$$
  leading to `main.tex:217–218` with a $\frac{1}{2}$ coefficient in front of $\lVert w_t(t)\rVert^2 = \lVert u(t)\rVert^2$. The statement of Lemma 2.1 (`main.tex:191`) omits this $\frac{1}{2}$ factor, writing $\lVert u(t)\rVert^2 + \int_0^t \lVert u(s)\rVert^2\,ds \le J_0^2$ with $J_0^2 := \frac{1}{2}(\lVert u_0\rVert^2 + \lVert \nabla u_0\rVert^2) + \frac{1}{2}\lVert (u_0 + u_1 - \Delta u_1)/\sqrt{V}\rVert^2$. At `main.tex:470`, this unhalved inequality is used to write $K(t) \le E(0) + \frac{1}{2} J_0^2$.
- **Lean counterexample**: `Papers.arxiv_2412_03091.lemma21_missing_half_counterexample` (`Errata.lean:218`) takes $V \equiv 1$, $\alpha = 1/2$, $u_0(x) = e^{-(x/2)^2}$, and $u_1 = -(1 - \Delta)^{-1} u_0$ (so the weighted initial norm vanishes), showing $J_0^2 < \lVert u(0)\rVert^2 + \int_0^0 \lVert u(s)\rVert^2\,ds$ already at $t = 0$.
- **Amended formalization**: `repaired_lemma21` and `repaired_lemma21_full` (`SlowDecay.lean:148, 199`) prove $\frac{1}{2}\lVert u(t)\rVert^2 + \int_0^t \lVert u(s)\rVert^2\,ds \le J_0^2$, and `J1SqRep` / `KtFun_le_J1SqRep` (`EnergyConstants.lean:289`, `FastDecay.lean:445`) use $J_1^2 = E_u(0) + J_0^2$.

### 2. Sign of the Initial Inner-Product Quantities $I_0$ and $C_0$

- **Source location**: Definition of $I_0$ (`main.tex:250`, written as $I_0^2$ in `(2.3)`, `(2.9)`, `(2.11)` at `main.tex:247, 297, 308`) and definition of $C_0$ (`main.tex:601–603`, asserted as $C_0 > 0$ in Lemma 3.5).
- **Note**: The expressions
  $$I_0^2 := (u_0, u_1) + (\nabla u_0, \nabla u_1) + \frac{1}{2}\lVert u_0\rVert^2, \qquad C_0 := (\nabla u_1, \nabla u_0) + (\Delta u_1, \Delta u_0) + \frac{1}{2}\lVert \nabla u_0\rVert^2$$
  are signed initial inner products rather than nonnegative quantities, so $I_0$ need not have a real square root and $C_0$ need not be positive (likewise $K_0 := (\nabla u_1, \nabla u_0) - \frac{1}{2}\lVert \nabla u_0\rVert^2 + (u_1, u_0)$ at `main.tex:399` is signed, though not squared in the paper).
- **Lean counterexamples**: `I0_negative_witness` (`Errata.lean:278`) and `C0_negative_witness` (`Errata.lean:303`) take $V \equiv 1$, $\alpha = 1/2$, $u_0(x) = e^{-x^2}$, and $u_1 = -2 u_0$, proving `I0Signed < 0` and `C0Signed < 0` while `WeightedL2Condition` holds.
- **Amended formalization**: `I0Signed`, `K0FastSigned`, and `C0Signed` (`EnergyConstants.lean:200, 210, 307`) represent these quantities directly without square roots or positivity claims. Their combinations with $E_u(0)$ (`K1Sq`) and $I_1^2$ (`L1SqRep`) remain nonnegative (`totalEnergy_add_I0Signed_nonneg`, `C0Signed_add_I1Sq_nonneg`).

### 3. Product vs. Sum in `(2.12)` and Lemma 3.1, and Constant Assembly in $L_0^2$ and $L_1^2$

- **Source location**: Estimate `(2.12)` (`main.tex:314`), Lemma 3.1 (`main.tex:355, 377`), Lemma 3.4 (`main.tex:530, 582`), and Lemma 3.5 (`main.tex:600, 677–678`).
- **Note**:
  1. In `(2.12)` (`main.tex:314`) and Lemma 3.1 (`main.tex:355, 377`), combining `(1.3)`, `(2.10)`/`(2.13)` ($\int_0^t \lVert \nabla u_s\rVert^2 \le K_2^2 := K_0^2 / (1 - \varepsilon\lVert V'\rVert_\infty)$), and `(2.11)` ($\int_0^t \lVert \nabla u\rVert^2 \le K_1^2$) requires the **sum** $K_2^2 + K_1^2$, whereas the text writes the **product** $\frac{K_0^2}{1 - \varepsilon\lVert V'\rVert_\infty} K_1^2$. Because the left-hand sides scale quadratically in $(u_0, u_1)$ while the product scales quartically, the product inequality fails for small initial data.
  2. In Lemma 3.4 (`main.tex:530, 582`), the two stated formulas for $L_0^2$ omit the squares on $\lVert V''\rVert_\infty$ and $2\lVert V'\rVert_\infty$ arising from Young's inequality on `-(V'' u + 2 V' ∇u, Δu_s)` at `main.tex:558` (and `main.tex:530` writes $E(0)$ and $\lVert V\rVert_\infty J_2^2$ instead of $K_1^2$ and $\frac{1}{2}\int V\lvert\Delta u_0\rvert^2$).
  3. In Lemma 3.5 (`main.tex:600, 677–678`), dividing the left-hand side of `main.tex:648` by $\frac{1}{2}$ multiplies the upper bound for $\int_0^t \lVert \Delta u\rVert^2\,ds$ by $2$, which is omitted in the displayed $L_1^2$ formula, and `main.tex:600, 678` write $\frac{1}{2}\lVert V\rVert_\infty^2 (2 J_0^2 + 2 L_0^2)$ where `main.tex:677` had $\frac{1}{2}\lVert V\rVert_\infty^2 J_0^2 + \frac{1}{2}\lVert V\rVert_\infty (J_0^2 + 2 L_0^2)$.
- **Lean counterexample**: `estimate_2_11_and_lemma31_product_counterexample` (`Errata.lean:442`) takes $V \equiv 1$, $\alpha = 1/2$, $u_0 = c\,e^{-(10x)^2}$ with small $c > 0$, and $u_1 = 0$, proving that for every $\varepsilon \in \mathbb{R}$ both $(1 + t) E_u(t)$ (at $t = 4$) and $\int_0^T (1 + s)\lVert u_s\rVert^2\,ds$ (at large $T$) strictly exceed $2 E_u(0) + \lVert V\rVert_\infty J_0^2 + (K_0^2 / (1 - \varepsilon\lVert V'\rVert_\infty)) K_1^2$.
- **Amended formalization**: `C1SqRep` and `K3SqRep` (`EnergyConstants.lean:269, 277`), `repaired_estimate_2_11` (`SlowDecay.lean:538`), and `repaired_lemma31` (`FastDecay.lean:347`) use the additive bound $2 E_u(0) + \lVert V\rVert_\infty J_0^2 + K_2^2 + K_1^2$; `L0SqRep` and `L1SqRep` (`EnergyConstants.lean:329, 340`) use the exact constants derived from the proofs of Lemmas 3.4 and 3.5 (`repaired_lemma34` and `repaired_lemma35` in `FastDecay.lean`), yielding `fastDecayConst` in `MainTheorem.lean`.

### 4. Sign of the Potential Perturbation $L_V$ in the Appendix

- **Source location**: Section 4 Appendix (`main.tex:773`), operator $L_V$ in the semigroup system $U_t = \mathcal{A} U + L_V U + F U$ (`main.tex:763`).
- **Note**: With $\mathcal{A}(u, v) = (v, -J(I + A)u)$ (`main.tex:742`) and $F(u, v) = (0, -J(v - u))$ (`main.tex:777`), `main.tex:773` defines $L_V(u, v) := (0, J V(\cdot) u)$ with a plus sign. Substituting into $U_t = \mathcal{A} U + L_V U + F U$ produces $u_{tt} + u - J(V u) + J(u_t - u) = 0$, giving the opposite sign on $V u$ relative to `(1.1)` (`main.tex:84`) and the scalar equation stated at `main.tex:782`.
- **Lean counterexample**: `appendix_LV_sign_counterexample` (`Errata.lean:670`) evaluates the paper's generator $\mathcal{A} + L_V + F$ at $V \equiv 1$, $u_0(x) = e^{-x^2}$, $u_1 = 0$, proving that the second component $u_{tt}(0)$ violates $(1 - \Delta) u_{tt}(0) - \Delta u_0 + V u_0 + u_1 = 0$.
- **Amended formalization**: `wavePotOp` (`Existence.lean:182`) defines $L_V(u, v) = (0, -J(V u))$, under which `helmholtzOp1D_waveSolDtt` (`Existence.lean:504`) and `waveSol_pde_ae` (`Existence.lean:515`) satisfy `(1.1)` exactly.

## Source & Attribution

- **Title**: *Fast energy decay for damped wave equations with a potential and rotational inertia terms*
- **Author(s)**: Ruy Coimbra Charão, Ryo Ikehata
- **Copyright**: Copyright © 2024–2025 Ruy Coimbra Charão, Ryo Ikehata (2024 arXiv preprint; 2025 published article, retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.03091 (`arXiv:2412.03091v1`); DOI: https://doi.org/10.1016/j.jmaa.2025.129939; *Journal of Mathematical Analysis and Applications*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Axioms**: Every theorem and counterexample in `Papers.arxiv_2412_03091` is verified strictly **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero `sorry`.
- **Canonical carriers**: Solutions and initial data are formalized directly on the 1D Sobolev spaces `TauCeti.Wkp (volume : Measure ℝ) ⊤ 2 k` ($H^k(\mathbb{R})$ for $k = 0, 1, 2, 3, 4$), paired with strongly continuous semigroups from `TauCeti.Semigroups`, the 1D Helmholtz operator and resolvent (`helmholtzOp1D`, `helmholtzResolvent1D`), and symmetric frequency truncation (`wkpFreqCutoff1D`) for the $H^4 \to H^3$ density argument in Lemma 3.4.
- **Dimension scope**: Sections 1–3 of `main.tex` treat the 1D Cauchy problem and are formalized in full. Section 4 (Appendix) sketches the semigroup setup on $H^k(\mathbb{R}^n) \times H^k(\mathbb{R}^n)$; `Existence.lean` formalizes this semigroup construction, regularity ($k = 2, 3, 4$), and uniqueness on the 1D spaces $W^{k,2}(\mathbb{R}) \times W^{k,2}(\mathbb{R})$ matching (1.1)–(1.2).
- **Statement discrepancies**: Four compiled-source discrepancies found during formalization (missing `1/2` in Lemma 2.1, signed initial quantities `I₀` and `C₀`, product-vs-sum constant error in `(2.12)` / Lemma 3.1 together with refined `J₁²`, `L₀²`, `L₁²` constants, and the sign of `L_V` in the Appendix) are documented in `## Formalization Notes`, disproved on genuine `W^{k,2}(ℝ)` and `BC²(ℝ)` witnesses in `Errata.lean`, and repaired in the main proofs.
- **Intended-domain non-vacuity**: `theorem_1_1_polyDecay_gaussian_witness` instantiates all hypotheses of Theorem 1.1 jointly on the non-constant short-range potential $V(x) = \frac{1}{2}(1 + x^2)^{-1/2}$ ($\alpha = 1$, $\alpha^2 \lVert V \rVert_\infty = \frac{1}{2} < 1$) and nonzero Gaussian data $u_0 = u_1 = e^{-x^2} \in W^{3,2}(\mathbb{R})$.

## Section-to-Module Mapping

| Source Section (`main.tex`) | Module (`Papers/arxiv_2412_03091/`) | Main Declarations & Contents |
|:--- |:--- |:--- |
| §1 Notation, `(V.1)`, Examples (`93, 150–152, 170`) | `Potential.lean` | `IsBC`, `IsBC1`, `IsBC2`, `SatisfiesV1`, `polyDecayPotential`, `satisfiesV1_polyDecayPotential`, `gaussianPotential`, `not_satisfiesV1_gaussianPotential`, `isBC2_const`, `satisfiesV1_const`, `wkpOfContDiff1D`, `gaussianScaledWkp`, `gaussianWkp` |
| §1–2 Weighted `L²` condition, §4 `L_V` boundedness (`158, 165–166, 188, 783–797`) | `Multiplication.lean` | `mulLp0L`, `mulWkp0L`, `mulWkp1L`, `mulWkp2L`, `WeightedL2Condition`, `weightedL2NormSq`, `weightedL2Condition_of_contDiff_hasCompactSupport`, `weightedL2Condition_polyDecay_gaussian` |
| §1–3 Energies & Decay Constants (`107, 192–686`) | `EnergyConstants.lean` | `totalEnergy`, `secondEnergy`, `epsChoice`, `cEps`, `CStar`, `I0Signed`, `K0FastSigned`, `C0Signed`, `J0Sq`, `I1Sq`, `K0Sq`, `K1Sq`, `K2Sq`, `C1SqRep`, `K3SqRep`, `J1SqRep`, `J2Sq`, `E2Init`, `L0SqRep`, `L1SqRep`, `C2SqRep`, `E0SqRep`, `*_nonneg`, `*_le` |
| §1 & §4 Appendix (`100–111, 733–802`) | `Existence.lean` | `PhaseSpace`, `waveSkewOp`, `isMDissipative_waveSkewOpPMap`, `wavePotOp`, `waveDampOp`, `waveTotalOp`, `waveSemigroup`, `waveOrbit`, `waveSol`, `waveSolDt`, `waveSolDtt`, `helmholtzOp1D_waveSolDtt`, `waveSol_pde_ae`, `waveSol_unique`, `waveSol_lowerOrder`, `waveSol_three_lowerOrder_two`, `waveSol_four_lowerOrder_three` |
| §1 `(1.3)`, §2 `(2.1)`, §3 `(3.1)`–`(3.1a)` (`104–107, 197–215, 330–375`) | `Identities.lean` | `totalEnergy_identity`, `totalEnergy_antitone`, `totalEnergy_weighted_identity`, `totalEnergy_sq_weighted_le`, `waveAntideriv`, `helmholtzOp1D_waveAntideriv_ode`, `waveAntideriv_energy_identity` |
| §2 Multipliers `u` & `-Δu_t` (`241–274`) | `MultiplierIdentities.lean` | `u_multiplier_identity`, `inner_neg_laplacian_mul_V`, `laplacian_dt_multiplier_raw_identity`, `laplacian_dt_multiplier_identity` |
| §3 Multipliers `(1+t)u`, `E*`, `Δ²u_t`, `-Δu` (`382–623`) | `HigherMultipliers.lean` | `weighted_u_multiplier_identity`, `weighted_secondEnergy_identity`, `biharmonic_dt_multiplier_identity`, `neg_laplacian_u_multiplier_identity` |
| §2 Lemma 2.1, Prop 2.1, Remarks 2.1–2.2, §3 Lemma 3.3 (`187–325, 496–520`) | `SlowDecay.lean` | `repaired_lemma21_full`, `repaired_lemma21`, `estimate_2_1_weighted_energy`, `estimate_2_5_young`, `estimate_2_6_laplacian_dt`, `lemma33_laplacian_bound`, `estimate_2_8_K0`, `remark22_grad_dt_integral_le`, `estimate_2_7_grad_u`, `estimate_2_9_grad_integral_le`, `repaired_estimate_2_11`, `slowDecayConst`, `proposition21`, `remark21_const_potential` |
| §2–4 Statement Discrepancies (`191–773`) | `Errata.lean` | `norm_grad_gaussianScaledWkp_sq`, `lemma21_missing_half_counterexample`, `I0_negative_witness`, `C0_negative_witness`, `estimate_2_11_and_lemma31_product_counterexample`, `appendix_LV_sign_counterexample` |
| §3 Lemmas 3.1–3.5 & `(3.22)` (`347–687`) | `FastDecay.lean` | `totalEnergy3_eq`, `repaired_lemma31`, `repaired_lemma31_H3`, `KtFun`, `KtFun_le_J1SqRep`, `estimate_3_4_weighted_u`, `estimate_3_7_weighted_grad_dt`, `repaired_lemma32`, `repaired_lemma33`, `repaired_lemma34`, `repaired_lemma35`, `secondEnergy_integral_le_C2SqRep` |
| §1 & §3 Theorem 1.1 & Remark 1.1 (`156–166, 682–721`) | `MainTheorem.lean` | `fastDecayConst`, `fastDecayConst_pos`, `theorem_1_1_energy_decay`, `theorem_1_1_L2_decay`, `theorem_1_1`, `theorem_1_1_compact_support`, `theorem_1_1_polyDecay_gaussian_witness` |
