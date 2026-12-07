# Left-invariant Codazzi tensors and harmonic curvature on Lie groups endowed with a left invariant Lorentzian metric (`arXiv:2402.16381v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record verified statement and formula discrepancies observed while formalizing the compiled source `main.tex` (`arXiv:2402.16381v1`, 2024-02-26) in `Papers.arxiv_2402_16381`. In each of the six substantive items below, the repository includes a compiling witness or counterexample on genuine mathematical carriers alongside the amended theorem statement, all verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Proposition 2.5, item 2: index typo `u_j ∈ \mathfrak{h}_k`

- **Compiled location**: `main.tex:506-508` (`arXiv:2402.16381v1`).
- **Printed statement**: "For any $i,j,k$ distinct and for any $u_i \in \mathfrak{h}_i$, $u_j \in \mathfrak{h}_k$ and $u_k \in \mathfrak{h}_k$,
  $$(\alpha_i-\alpha_j)^2\langle [u_j,u_k],u_i\rangle + (\alpha_j-\alpha_k)^2\langle [u_j,u_i],u_k\rangle = 0.$$"
- **Note**: $u_j \in \mathfrak{h}_k$ repeats $\mathfrak{h}_k$, leaving the three-distinct-eigenspace condition with $u_j \in \mathfrak{h}_j$ unchecked (and making $[u_j, u_k]$ vanish on 1-dimensional eigenspaces $\mathfrak{h}_k$). In Theorem 3.3, item 2 (`main.tex:880`), the same identity is stated with $u_j \in \mathfrak{h}_j$.
- **Compiling counterexample**: `Papers.arxiv_2402_16381.counterexample_prop_a3_item2_typo` in [`CodazziPreliminary.lean`](Papers/arxiv_2402_16381/CodazziPreliminary.lean) constructs a 6-dimensional Lorentzian Lie algebra `sl(2, ℝ) × (Fin 3 → so(2, ℝ))` equipped with an `{n, a3}` operator having three 1-dimensional eigenspaces (`α = ![0, 1, 2]`, `a = 0`) that satisfies every condition of Proposition 2.5 with literal $u_j \in \mathfrak{h}_k$, yet fails to be Codazzi (`¬ IsCodazziOp`).
- **Formalization**: Replace $u_j \in \mathfrak{h}_k$ by $u_j \in \mathfrak{h}_j$, formalized in `Papers.arxiv_2402_16381.isCodazziOp_a3_prelim_iff` ([`CodazziPreliminary.lean`](Papers/arxiv_2402_16381/CodazziPreliminary.lean)).

---

### 2. Theorem 3.3, statement: Jordan-block misprint `A(f) = f + af`

- **Compiled location**: `main.tex:876` (`arXiv:2402.16381v1`).
- **Printed statement**: "... of type $\{n, 3a\}$. ... $A(e)=ae$, $A(f)=f+af$ and $A(\bar{e})=f+a\bar{e}$."
- **Note**: The definition of type $\{n, a3\}$ (`main.tex:339, 375, 502, 1595`) has $A(f) = e + af$, not $A(f) = f + af$. With $\langle f, f \rangle = 1$ and $\langle f, \bar{e} \rangle = 0$, the printed relations give $\langle A f, \bar{e} \rangle = (1 + a)\langle f, \bar{e} \rangle = 0 \ne 1 = \langle f, f + a\bar{e} \rangle = \langle f, A\bar{e} \rangle$, so $A$ cannot even be `g`-symmetric.
- **Compiling obstruction**: `Papers.arxiv_2402_16381.not_isGSelfAdjoint_of_a3_typo` in [`CodazziCharacterization.lean`](Papers/arxiv_2402_16381/CodazziCharacterization.lean) proves `¬ IsGSelfAdjoint g A` from `g f₀ eb = 0`, `g f₀ f₀ = 1`, `A f₀ = f₀ + a • f₀`, and `A eb = f₀ + a • eb`.
- **Formalization**: Read type $\{n, a3\}$ with $A(f) = e + af$, formalized in `Papers.arxiv_2402_16381.isCodazziOp_a3_iff` ([`CodazziCharacterization.lean`](Papers/arxiv_2402_16381/CodazziCharacterization.lean)).

---

### 3. Theorem 3.3, item 5: `\bar{e}` vs. `e` in mixed bracket relation

- **Compiled location**: `main.tex:952-955` (`arXiv:2402.16381v1`).
- **Printed statement**: For $i \ne j$, $u_i \in \mathfrak{h}_i$, $v_j \in \mathfrak{h}_j$,
  $$\langle [u_i, f], v_j \rangle = -\frac{a_i}{(\alpha_i - \alpha_j)^2}\left(a_i \langle [u_i, v_j], f \rangle + 2 \langle [u_i, v_j], \bar{e} \rangle\right).$$
- **Note**: The second term inside the parentheses has $\langle [u_i, v_j], \bar{e} \rangle$ instead of $\langle [u_i, v_j], e \rangle$. In the Appendix proof (`main.tex:1182, 1208-1209`), the solved formula uses $Z = \langle [u_i, v_j], e \rangle$, giving $2\langle [u_i, v_j], e \rangle$.
- **Compiling counterexample**: `Papers.arxiv_2402_16381.counterexample_thm_maina3_item5_typo` in [`CodazziCharacterization.lean`](Papers/arxiv_2402_16381/CodazziCharacterization.lean) constructs a 5-dimensional nilpotent Lorentzian Lie algebra (`M4NilpLie × so(2, ℝ)`) with a genuine `{n, a3}` Codazzi operator (`α = ![-1, 0]`, `a = 0`) for which `IsCodazziOp g hg.nondegenerate A` holds while the literal $\langle [u_i, v_j], \bar{e} \rangle$ equation fails (`0 ≠ -2`).
- **Formalization**: Replace $2\langle [u_i, v_j], \bar{e} \rangle$ by $2\langle [u_i, v_j], e \rangle$, formalized in `Papers.arxiv_2402_16381.isCodazziOp_a3_iff` ([`CodazziCharacterization.lean`](Papers/arxiv_2402_16381/CodazziCharacterization.lean)).

---

### 4. Proposition 6.4 (Jacobi reduction): omitted `C = 0 ∨ U ∈ ℝ X` condition

- **Compiled location**: `main.tex:1767-1773` (`arXiv:2402.16381v1`).
- **Printed statement**: States that the Jacobi system of Proposition 6.3 is equivalent to the 10-equation system: $x = z = 0$, $A = 0$, $B = \frac{\langle T, X\rangle}{\langle X, X\rangle} C$, $CX = CU = 0$, $C$ is a derivation of $\mathfrak{h}$, $X \in [\mathfrak{h}, \mathfrak{h}]^\perp$, $\langle U, [U, X] \rangle = \langle U, U \rangle \langle X, X \rangle - \langle X, U \rangle^2$, and $\langle U, [\mathfrak{h}, P^\perp] \rangle = 0$ ($P = \mathrm{span}(X, U)$).
- **Note**: In the Proposition 6.3 Jacobi condition $B[u, v]_{\mathfrak{h}} = [u, Bv]_{\mathfrak{h}} + [Bu, v]_{\mathfrak{h}} + \langle T, u \rangle Cv - \langle T, v \rangle Cu + \langle Y, u \rangle Av - \langle Y, v \rangle Au$, substituting $A = 0$ and $B = \mu C$ ($\mu = \langle T, X \rangle / \langle X, X \rangle$) together with the derivation property of $C$ leaves the linear equation $(\langle T, u \rangle - \mu \langle X, u \rangle) C v = (\langle T, v \rangle - \mu \langle X, v \rangle) C u$. Since $C X = C U = 0$ and $T = \frac{2}{\rho} X - U$, choosing $u = W := \mu X - T$ and arbitrary $v \in \mathfrak{h}$ forces $\|W\|^2 C v = 0$, i.e., $C = 0$ or $W = 0$ (equivalently $U \in \mathbb{R} X$). When $C \ne 0$ and $U \notin \mathbb{R} X$, the 10 printed equations hold while $B$ fails that Jacobi bracket equation. (Theorem 6.1 is unaffected because its hypothesis already assumes `L` is a Lie algebra, so the Jacobi system holds automatically.)
- **Compiling counterexample**: `Papers.arxiv_2402_16381.counterexample_jacobi_a3_system_literal` in [`HarmonicA3Jacobi.lean`](Papers/arxiv_2402_16381/HarmonicA3Jacobi.lean) exhibits a 4-dimensional Euclidean Lie algebra (`aff(1) × ℝ²` on `Fin 4 → ℝ` with `ρ = 1`, `X = e₀`, `U = e₁`, and nonzero skew-adjoint derivation `C` rotating `ℝ²`) satisfying all 10 literal conditions of `main.tex:1767-1772`, yet violating `IsA3JacobiSystem`.
- **Formalization**: Adjoin `C = 0 ∨ ∃ c : ℝ, U = c • X` to the reduced system, formalized as an exact equivalence in `Papers.arxiv_2402_16381.jacobi_a3_system_iff` and `jacobi_a3_system_of_relations_iff` ([`HarmonicA3Jacobi.lean`](Papers/arxiv_2402_16381/HarmonicA3Jacobi.lean)).

---

### 5. Example 1, item 1 (5D): coefficient `2l - 1` vs. `2l - 3` in `[\bar{e}, H]`

- **Compiled location**: `main.tex:1874` (`arXiv:2402.16381v1`).
- **Printed formula**: $[\bar{e}, H] = \frac{(2l-1)(-1\pm\sqrt{5})}{2l} e - \frac{-1\pm\sqrt{5}}{2} l \bar{e} + \frac{(2-l)(-1\pm\sqrt{5})}{2} f$.
- **Note**: Theorem 6.1 gives $Y = -\frac{1}{\alpha}\left(2U + \frac{3}{\alpha} X\right)$ with $X = U = a H$, $\alpha = -l$, and $a = \frac{-1 \pm \sqrt{5}}{2}$, so
  $$\langle Y, H \rangle = \frac{1}{l}\left(2 a l - \frac{3}{l} a l\right) = \frac{(2l - 3)(-1 \pm \sqrt{5})}{2l}.$$
  With the printed numerator factor $2l - 1$, the resulting 5D bracket still satisfies the Jacobi identity and Lorentzian metric conditions, yet gives $\mathrm{Ric}(\bar{e}) = \frac{5 \mp \sqrt{5}}{l} e + f \ne f$ and violates harmonic curvature for both signs $\pm$.
- **Compiling counterexample**: `Papers.arxiv_2402_16381.counterexample_example5d_literal_2l_minus_1` in [`HarmonicA3Examples5D.lean`](Papers/arxiv_2402_16381/HarmonicA3Examples5D.lean) proves for both signs `s = 1` and `s = -1` that the literal $2l - 1$ Lie algebra `L5ExLit s` is Lorentzian (`IsLorentzianBilin`), satisfies `ricciOp g hnd eb = ((5 - s * Real.sqrt 5) / ex5dL s) • e + f ≠ f`, and satisfies `¬ HasHarmonicCurvature`.
- **Formalization**: Replace $2l - 1$ by $2l - 3$ (`ex5dYSharp`), proved in `ricciOp_l5ExSharp_normalForm`, `hasHarmonicCurvature_l5ExSharp`, and `not_isRicciParallel_l5ExSharp` ([`HarmonicA3Examples5D.lean`](Papers/arxiv_2402_16381/HarmonicA3Examples5D.lean)).

---

### 6. Example 1, item 2 (6D): sign of the `(1, 2)/(2, 1)` entries in `\mathrm{Ric}_{\mathfrak{h}}`

- **Compiled location**: `main.tex:1894-1895` (`arXiv:2402.16381v1`).
- **Printed formula**: $\left(\mathrm{Ric}_{\mathfrak{h}}\right)_{1,2} = \left(\mathrm{Ric}_{\mathfrak{h}}\right)_{2,1} = \frac{l-b}{l} c$ in the orthogonal basis $(H, e_1, e_2)$ with $[H, e_1] = (l - b) e_1$, $[H, e_2] = c e_1 + b e_2$, $\langle H, H \rangle = l > 0$, $\langle e_1, e_1 \rangle = \langle e_2, e_2 \rangle = 1$.
- **Note**: Direct evaluation of the Ricci operator in basis $(H, e_1, e_2)$ yields $\left(\mathrm{Ric}_{\mathfrak{h}}\right)_{1,2} = \left(\mathrm{Ric}_{\mathfrak{h}}\right)_{2,1} = \frac{b - l}{l} c = -\frac{l - b}{l} c$. (The subsequent deduction that the Einstein condition forces $c = 0$ and $b = l/2$ is unaffected because $\frac{b-l}{l} c = 0 \iff \frac{l-b}{l} c = 0$.)
- **Compiling witness**: `Papers.arxiv_2402_16381.erratum_h3Ex_ricci_offdiag` in [`HarmonicA3Examples6D.lean`](Papers/arxiv_2402_16381/HarmonicA3Examples6D.lean) establishes the exact formula `(b - l) * c / l = -((l - b) / l * c)` for all `l > 0`, `c ≠ 0`, `b ≠ l`, together with the concrete witness `(l, b, c) = (2, 1, 1)` giving `(Ric_h)_{1,2} = -1/2 ≠ 1/2`.
- **Formalization**: Exact 3×3 matrix `ricciOp_h3Ex_matrix` and Einstein equivalence `isEinsteinLieAlgebra_h3Ex_iff` ([`HarmonicA3Examples6D.lean`](Papers/arxiv_2402_16381/HarmonicA3Examples6D.lean)).

---

### Minor Typographical & Normalization Notes

- **Sign $\varepsilon = \pm 1$ in type $\{n, a2\}$** (`main.tex:335` vs. `main.tex:374, 458, 764, 1444`): Theorem 2.1 prints $\begin{pmatrix} a & \pm 1 \\ 0 & a \end{pmatrix}$, whereas Proposition 2.4 and Theorems 3.2/5.1 write $A(\bar{e}) = e + a\bar{e}$ (`ε = +1`). As recorded in `isA2NormalForm_neg_of_neg_sign` ([`NormalFormsDefs.lean`](Papers/arxiv_2402_16381/NormalFormsDefs.lean)), rescaling $(e, \bar{e})$ while preserving $\langle e, \bar{e} \rangle = 1$ preserves the sign $\varepsilon \in \{1, -1\}$, while replacing $A$ by $-A$ flips $\varepsilon$. The formalization covers both the full signed case `ε ∈ {1, -1}` (`IsA2SignedEigenspaceDecomp`, `isCodazziOp_a2Signed_iff`, `hasHarmonicCurvature_a2Signed_singleEigenvalue_iff`, and 4D witness `witness_harmonicA2_4d`) and the `ε = +1` specializations (`isCodazziOp_a2_iff`, `hasHarmonicCurvature_a2_singleEigenvalue_iff`).
- **Metric symbol in Proposition 4.1** (`main.tex:1248`): $M(\langle\cdot,\cdot\rangle_1, \mathcal{B})$ appears for $M(\langle\cdot,\cdot\rangle_0, \mathcal{B})$.
- **Intermediate $\mathrm{ad}_u^* e$ expression** (`main.tex:1661`): The proof displays $\mathrm{ad}_u^* e = \langle Z, u \rangle e$, omitting $-\frac{\rho^2}{3} \langle u_0, u \rangle f$ prior to deducing $u_0 = 0$; the statement itself holds and `HarmonicA3.lean` computes the full adjoint directly.
- **Auxiliary typography in Sections 5–6**: `main.tex:1576` prints a stray $w$ in $(\nabla_X \mathrm{ric})(\bar{e}, \bar{e})$ before evaluating $-4|X|^2 \ne 0$; `main.tex:1897` writes $\mathrm{Ric}_{\mathfrak{h}}(e_3)$ for $\mathrm{Ric}_{\mathfrak{h}}(e_2)$ and writes $a = \frac{-1-\sqrt{3}}{2}$ without the $\pm$ sign used at `main.tex:1906-1908` (`HarmonicA3Examples6D.lean` proves Example 1, item 2 for both signs `s ∈ {1, -1}`).

## Source & Attribution

- **Title**: *Left-invariant Codazzi tensors and harmonic curvature on Lie groups endowed with a left invariant Lorentzian metric*
- **Author(s)**: Ilyes Aberaouze, Mohamed Boucetta
- **Copyright**: Copyright © 2024 Ilyes Aberaouze, Mohamed Boucetta (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.16381 (`arXiv:2402.16381v1`, 2024-02-26); arXiv math.DG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled source coverage**: All 25 formalizable compiled statements (1 Conjecture, 17 Propositions, 7 Theorems) and the 2-part Example 1 in `main.tex` (`arXiv:2402.16381v1`) are formalized under `namespace Papers.arxiv_2402_16381` (with Conjecture 1 defined paper-independently in `PaperLib.Geometry.Riemannian.HomogeneousHarmonicCurvature`).
- **Open Riemannian conjecture & Lorentzian refutation**: Conjecture 1 (*Every homogeneous Riemannian manifold with harmonic curvature is Ricci-parallel*) is formalized as the open `Prop` definition `Manifold.HomogeneousHarmonicCurvatureConjecture` alongside unconditionally proved Riemannian special cases (symmetric spaces, Euclidean spaces, spheres, and `Nil^3`). By contrast, Proposition 4.1 (`sl2LeftInvariantLorentzianMetric_harmonic_not_ricciParallel`) unconditionally constructs a smooth left-invariant Lorentzian metric on `SL(2, ℝ)` (`Matrix.SpecialLinearGroup (Fin 2) ℝ`) with harmonic curvature and non-parallel Ricci tensor, proving `not_forall_lorentzianLieGroup_harmonic_imp_ricciParallel`.
- **Source-text discrepancies**: Six statement and formula discrepancies present in the literal text of `arXiv:2402.16381v1` are paired with compiling counterexamples/obstructions and formalized in sharp amended form; see `## Formalization Notes` for full details.

## Module Map

- [`Papers/arxiv_2402_16381.lean`](Papers/arxiv_2402_16381/): Umbrella export module for `Papers.arxiv_2402_16381`.
- [`PaperLib/Geometry/Riemannian/HomogeneousHarmonicCurvature.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Riemannian/HomogeneousHarmonicCurvature.lean): Paper-independent Riemannian formalization of `Manifold.IsHomogeneousRiemannian`, `Manifold.HasParallelRicci`, `Manifold.HomogeneousHarmonicCurvatureConjecture` (Conjecture 1), and unconditional Riemannian special cases.
- [`LorentzianAlgebra.lean`](Papers/arxiv_2402_16381/LorentzianAlgebra.lean): Finite-dimensional real Lorentzian Lie algebras (`IsLorentzianBilin`, `leviCivita`, `curvOp`, `ricciBilin`, `ricciOp`, `IsCodazziOp`, `HasHarmonicCurvature`, `IsRicciParallel`), Proposition 2.1 (`isCodazziOp_iff`), the Ricci trace formula (`ricciBilin_eq_trace_formula`), and Euclidean skew-adjoint Lie algebra lemmas.
- [`SmoothLieGroupBridge.lean`](Papers/arxiv_2402_16381/SmoothLieGroupBridge.lean): Smooth left-invariant Lorentzian metrics on real Lie groups and equivalence between manifold harmonic curvature / Ricci parallelism and the algebraic Lie algebra conditions (`hasHarmonicCurvature_leftInvariant_iff`, `isRicciParallel_leftInvariant_iff`).
- [`NormalFormsDefs.lean`](Papers/arxiv_2402_16381/NormalFormsDefs.lean): Definitions and block-matrix equivalences for the four O'Neill Lorentzian normal forms (`IsDiagNormalForm`, `IsZZNormalForm`, `IsA2NormalForm`, `IsA3NormalForm`), including sign tracking `ε ∈ {1, -1}` in `{n, a2}`.
- [`NormalFormsHelpers.lean`](Papers/arxiv_2402_16381/NormalFormsHelpers.lean): Spectral and signature linear-algebra helpers supporting O'Neill's classification.
- [`NormalFormsWitnesses.lean`](Papers/arxiv_2402_16381/NormalFormsWitnesses.lean): Concrete 3D and 4D Minkowski witnesses realizing all four normal-form types.
- [`NormalFormsClassification.lean`](Papers/arxiv_2402_16381/NormalFormsClassification.lean): Theorem 2.1 (`exists_lorentzianNormalForm`, `exists_lorentzianNormalForm_matrix`).
- [`MetricLieProduct.lean`](Papers/arxiv_2402_16381/MetricLieProduct.lean): Euclidean bilinear forms (`IsEuclideanBilin`), `α`-Einstein Lie algebras (`IsEinsteinLieAlgebra`), unimodularity for `α > 0`, metric Lie algebra equivalences (`IsMetricLieEquiv`), orthogonal products (`prodBilin`), and subalgebra restrictions (`subalgebraBilin`).
- [`CodazziDefs.lean`](Papers/arxiv_2402_16381/CodazziDefs.lean): Trilinear bracket condition `codazziBracketEq`, spanning/splitting reductions across orthogonal sums, and eigenspace decomposition APIs (`IsDiagEigenspaceDecomp`, `IsZZEigenspaceDecomp`, `IsA2SignedEigenspaceDecomp`, `IsA2EigenspaceDecomp`, `IsA3EigenspaceDecomp`).
- [`CodazziPreliminary.lean`](Papers/arxiv_2402_16381/CodazziPreliminary.lean): Preliminary Codazzi bracket systems for all four types — Propositions 2.2, 2.3, 2.4, and 2.5 (`isCodazziOp_diag_iff`, `isCodazziOp_zz_prelim_iff`, `isCodazziOp_a2_prelim_iff`, `isCodazziOp_a3_prelim_iff`) — plus `counterexample_prop_a3_item2_typo`.
- [`CodazziCharacterization.lean`](Papers/arxiv_2402_16381/CodazziCharacterization.lean): Explicit solved characterizations for non-diagonal Codazzi operators — Theorems 3.1, 3.2 (both `ε = 1` and `ε = ±1`), and 3.3 (`isCodazziOp_zz_iff`, `isCodazziOp_a2_iff`, `isCodazziOp_a2Signed_iff`, `isCodazziOp_a3_iff`) — plus `not_isGSelfAdjoint_of_a3_typo` and `counterexample_thm_maina3_item5_typo`.
- [`HarmonicSL2.lean`](Papers/arxiv_2402_16381/HarmonicSL2.lean): Proposition 4.1 on `LieAlgebra.SpecialLinear.sl (Fin 2) ℝ`, its smooth lift to `Matrix.SpecialLinearGroup (Fin 2) ℝ` (`sl2LeftInvariantLorentzianMetric_harmonic_not_ricciParallel`), `not_forall_lorentzianLieGroup_harmonic_imp_ricciParallel`, and the 2D `(-1)`-Einstein algebra `Aff2`.
- [`HarmonicZZ.lean`](Papers/arxiv_2402_16381/HarmonicZZ.lean): Section 4 classification of type `{n-2, z\bar{z}}` harmonic Lorentzian Lie algebras (`codazzi_zz_single_structure`, `ricciBilin_zz_self_e`, `zz_u0_ne_zero`, Proposition 4.3, `exists_isMetricLieEquiv_sl2_of_zz`, Theorem 4.1 `hasHarmonicCurvature_zz_singleEigenvalue_iff`) and 5D product witness `witness_harmonicZZ_product_5d`.
- [`HarmonicA2.lean`](Papers/arxiv_2402_16381/HarmonicA2.lean): Section 5 classification of type `{n, a2}` (`α ≠ a`) harmonic Lorentzian Lie algebras (`codazzi_a2Signed_single_bracket_form`, Proposition 5.1, `jacobi_a2_vanishing`, Proposition 5.3, Theorem 5.1 `hasHarmonicCurvature_a2Signed_singleEigenvalue_iff` and `hasHarmonicCurvature_a2_singleEigenvalue_iff`) and 4D witnesses `witness_harmonicA2_4d` (`ε = ±1`).
- [`HarmonicA3.lean`](Papers/arxiv_2402_16381/HarmonicA3.lean): First part of Section 6 for type `{n, a3}` (`α ≠ a`): single-eigenvalue Codazzi structure (`codazzi_a3_single_bracket_form`), `ricciBilin_a3_self_e_and_u0_eq_zero` (`u_0 = 0`), and `ricciBilin_a3_eb_f` (`X ≠ 0`).
- [`HarmonicA3Jacobi.lean`](Papers/arxiv_2402_16381/HarmonicA3Jacobi.lean): Proposition 6.3 (`jacobi_a3_iff`), Jacobi system reduction (Proposition 6.4: `jacobi_a3_system_iff`, `jacobi_a3_system_of_relations_iff`), and `counterexample_jacobi_a3_system_literal`.
- [`HarmonicA3Ricci.lean`](Papers/arxiv_2402_16381/HarmonicA3Ricci.lean): Derivation trace vanishing, Proposition 6.5 (`ricciBilin_a3_formulas`), and Theorem 6.1 (`hasHarmonicCurvature_a3_singleEigenvalue_iff`).
- [`HarmonicA3Examples5D.lean`](Papers/arxiv_2402_16381/HarmonicA3Examples5D.lean): Example 1, item 1 (5D Lie algebras for `s = ±1` with sharp `2l - 3` coefficient: `ricciOp_l5ExSharp_normalForm`, `hasHarmonicCurvature_l5ExSharp`, `not_isRicciParallel_l5ExSharp`) and `counterexample_example5d_literal_2l_minus_1`.
- [`HarmonicA3Examples6D.lean`](Papers/arxiv_2402_16381/HarmonicA3Examples6D.lean): Example 1, item 2 (3D Euclidean family `H3Ex`, `h3_trace_forces_d_eq_zero`, `erratum_h3Ex_ricci_offdiag`, `isEinsteinLieAlgebra_h3Ex_iff`, and 6D Lorentzian family `L6Ex` for both signs `s = ±1` and all `λ ∈ ℝ`: `ricciOp_l6Ex_normalForm`, `hasHarmonicCurvature_l6Ex`, `not_isRicciParallel_l6Ex`).

## Core Paper Mapping (`arXiv:2402.16381v1`)

| Source item | `main.tex` lines | Lean declaration(s) |
|:--- |:--- |:--- |
| Conjecture 1 | `269–270` | `Manifold.HomogeneousHarmonicCurvatureConjecture`; Lorentzian refutation `not_forall_lorentzianLieGroup_harmonic_imp_ricciParallel` |
| Theorem 2.1 | `324–342` | `exists_lorentzianNormalForm`, `exists_lorentzianNormalForm_matrix` |
| Proposition 2.1 / Equation (5) | `358–366` | `isCodazziOp_iff`, `isCodazziOp_iff_codazziBracketEq` |
| Proposition 2.2 | `390–399` | `isCodazziOp_diag_iff` |
| Proposition 2.3 | `404–456` | `isCodazziOp_zz_prelim_iff` |
| Proposition 2.4 | `458–499` | `isCodazziOp_a2_prelim_iff` |
| Proposition 2.5 | `501–591` | `isCodazziOp_a3_prelim_iff` (sharp `u_j ∈ H j`; counterexample `counterexample_prop_a3_item2_typo`) |
| Theorem 3.1 | `605–637` | `isCodazziOp_zz_iff`, `isCodazziOp_zz_single_iff` |
| Theorem 3.2 | `764–810` | `isCodazziOp_a2_iff`, `isCodazziOp_a2Signed_iff` |
| Theorem 3.3 | `876–968` | `isCodazziOp_a3_iff`, `isCodazziOp_a3_single_iff` (counterexamples `not_isGSelfAdjoint_of_a3_typo`, `counterexample_thm_maina3_item5_typo`) |
| Theorem 4.1 | `1226–1233` | `hasHarmonicCurvature_zz_singleEigenvalue_iff`, `witness_harmonicZZ_product_5d` |
| Proposition 4.1 | `1237–1264` | `hasHarmonicCurvature_sl2LorentzBilin`, `not_isRicciParallel_sl2LorentzBilin`, `sl2LeftInvariantLorentzianMetric_harmonic_not_ricciParallel` |
| Proposition 4.2 (`ric(e,e)` / `μ ≠ 0`) | `1280–1284` | `ricciBilin_zz_self_e`, `zz_u0_ne_zero` |
| Proposition 4.3 | `1320–1325` | `jacobi_zz_vanishing` |
| Proposition 4.4 (`G₀ ≃ sl(2, ℝ)`) | `1402–1404` | `exists_isMetricLieEquiv_sl2_of_zz` |
| Theorem 5.1 | `1446–1450` | `hasHarmonicCurvature_a2Signed_singleEigenvalue_iff`, `hasHarmonicCurvature_a2_singleEigenvalue_iff`, `witness_harmonicA2_4d` |
| Proposition 5.1 | `1468–1472` | `ricciBilin_a2_eb_eb` |
| Proposition 5.2 (`A = B = 0, μ = 0`) | `1508–1510` | `jacobi_a2_vanishing` |
| Proposition 5.3 | `1562–1570` | `ricciBilin_a2_formulas` |
| Theorem 6.1 | `1593–1611` | `hasHarmonicCurvature_a3_singleEigenvalue_iff` |
| Proposition 6.1 (`ric(e,e)` / `u_0 = 0`) | `1637–1640` | `ricciBilin_a3_self_e_and_u0_eq_zero` |
| Proposition 6.2 (`ric(eb,f)` / `X ≠ 0`) | `1684–1687` | `ricciBilin_a3_eb_f` |
| Proposition 6.3 | `1747–1762` | `jacobi_a3_iff` |
| Proposition 6.4 (Jacobi reduction) | `1767–1773` | `jacobi_a3_system_iff`, `jacobi_a3_system_of_relations_iff` (counterexample `counterexample_jacobi_a3_system_literal`) |
| Proposition 6.5 | `1829–1839` | `ricciBilin_a3_formulas` |
| Example 1 (Item 1, 5D & Item 2, 6D) | `1861–1922` | `hasHarmonicCurvature_l5ExSharp`, `not_isRicciParallel_l5ExSharp`, `hasHarmonicCurvature_l6Ex`, `not_isRicciParallel_l6Ex` (formalization notes `counterexample_example5d_literal_2l_minus_1`, `erratum_h3Ex_ricci_offdiag`) |
