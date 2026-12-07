# Mid-Surface Scaling Invariance of Some Bending Strain Measures

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization (under standard Lean axioms) of Amit Acharya, *Mid-surface scaling invariance of some bending strain measures* (`arXiv:2403.00779v3`).

## Source & Attribution

- **Title**: *Mid-surface scaling invariance of some bending strain measures*
- **Author(s)**: Amit Acharya
- **Copyright**: Copyright © 2024 Amit Acharya (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.00779 (`arXiv:2403.00779v3`); arXiv math.AP (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, equation, and invariance claim in `arXiv:2403.00779v3` is formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axiomatic assumptions.

Reference and deformed thin-shell mid-surfaces are modeled as parametrized surfaces $\mathbf{X}, \mathbf{x} : \mathbb{R}^2 \to \mathbb{R}^3$ (`EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)`) in convected coordinates $(\xi^\alpha)_{\alpha = 1, 2}$:

1. **Convected Shell Kinematics and Right Polar Decomposition (§1)**:
   - Tangent planes $T_{\mathbf{X}}(\xi), T_{\mathbf{x}}(\xi) \subseteq \mathbb{R}^3$ (`tangentPlane`), convected tangent vectors $\mathbf{E}_\alpha, \mathbf{e}_\alpha$ (`tangentBasisVec`), and contravariant dual tangent vectors $\mathbf{E}^\alpha, \mathbf{e}^\alpha$ (`dualTangent`, `dualTangentVec`).
   - Shell deformation gradient $\mathbf{f} = \mathbf{e}_\alpha \otimes \mathbf{E}^\alpha : T_{\mathbf{X}}(\xi) \to T_{\mathbf{x}}(\xi)$ (`defGrad` and `ambientDefGrad`), its right polar decomposition $\mathbf{f} = \mathbf{r} \cdot \mathbf{U}$ (`polarRotation_comp_rightStretch`) into the positive symmetric right stretch tensor $\mathbf{U} : T_{\mathbf{X}} \to T_{\mathbf{X}}$ (`rightStretch`) and isometric polar factor $\mathbf{r} : T_{\mathbf{X}} \to T_{\mathbf{x}}$ (`polarRotation`, `polarRotationIsometry`), and uniqueness (`right_polar_unique`).
   - Reference and deformed shell curvature tensors $\mathbf{B} = \mathbf{N}_{,\beta} \otimes \mathbf{E}^\beta$ and $\mathbf{b} = \mathbf{n}_{,\beta} \otimes \mathbf{e}^\beta$ (`curvatureTensor`, `ambientCurvatureTensor`), Weingarten pairing with the second fundamental form, symmetry (`isSymmetric_curvatureTensor`), and the Frobenius stretch norm $|\mathbf{U}| = \sqrt{\mathbf{U} : \mathbf{U}} = \sqrt{\mathrm{tr}(\mathbf{f}^T\mathbf{f})}$ (`stretchNorm`, `stretchNorm_eq_sqrt_trace_rightStretch_sq`, `stretchNorm_eq_sqrt_trace_adjoint_defGrad_comp_defGrad`).
2. **Pure Bending Strain Measures (§2, Equations (1a)–(1c) and (2a)–(2b))**:
   - The unsymmetric generalized Koiter–Sanders–Budiansky measure $\widetilde{\mathbf{K}} = \mathbf{f}^T \cdot \mathbf{b} \cdot \mathbf{f} - \mathbf{U} \cdot \mathbf{B}$ (`unsymBendingStrain`), its symmetric counterpart $\check{\mathbf{K}} = \mathbf{f}^T \cdot \mathbf{b} \cdot \mathbf{f} - (\mathbf{U} \cdot \mathbf{B})_{\mathrm{sym}}$ (`symBendingStrain`), and the polar-rotation bending measure $\overline{\mathbf{K}} = \mathbf{r}^T \cdot \mathbf{b} \cdot \mathbf{f} - \mathbf{B}$ (`polarBendingStrain`), together with $\widetilde{\mathbf{K}} = \mathbf{U} \cdot \overline{\mathbf{K}}$ and equivalence with their convected-dyadic $\mathbf{E}^\alpha \otimes \mathbf{E}^\beta$ component expressions (`unsymBendingStrain_eq_sum_dyad`, `symBendingStrain_eq_sum_dyad`, `polarBendingStrain_eq_sum_dyad`).
   - The normalized modifications $\widetilde{\mathbf{K}}_{\mathrm{mod}} = |\mathbf{U}|^{-1}\widetilde{\mathbf{K}}$ (`modUnsymBendingStrain`) and $\check{\mathbf{K}}_{\mathrm{mod}} = |\mathbf{U}|^{-1}\check{\mathbf{K}}$ (`modSymBendingStrain`), proving both the $|\mathbf{U}|^{-1}$ and $(\mathrm{tr}(\mathbf{f}^T\mathbf{f}))^{-1/2}$ dyadic formulas (`modUnsymBendingStrain_eq_inv_stretchNorm_smul_sum_dyad`, `modUnsymBendingStrain_eq_rpow_trace_smul_sum_dyad`, `modSymBendingStrain_eq_inv_stretchNorm_smul_sum_dyad`, `modSymBendingStrain_eq_rpow_trace_smul_sum_dyad`), and vanishing of all five measures under proper Euclidean rigid motions.
3. **Mid-Surface Scaling Laws and Scaling Invariance (§2)**:
   - Under simple mid-surface scaling $\mathbf{x} \mapsto a\mathbf{x}$ with $0 < a \in \mathbb{R}$ (`scaleSurface`), the deformation gradient and polar factors transform as $\mathbf{f} \mapsto a\mathbf{f} = \mathbf{r} \cdot (a\mathbf{U})$ (`defGrad_scaleSurface`, `rightStretch_scaleSurface_of_pos`, `polarRotation_scaleSurface_of_pos`, `polar_decomp_scaleSurface_of_pos`), the deformed curvature tensor transforms as $\mathbf{b} \mapsto a^{-1}\mathbf{b}$ (`curvatureTensor_scaleSurface`), and $|\mathbf{U}| \mapsto a|\mathbf{U}|$ (`stretchNorm_scaleSurface_of_pos`).
   - Resulting scaling laws $\widetilde{\mathbf{K}} \mapsto a\widetilde{\mathbf{K}}$ (`unsymBendingStrain_scaleSurface_of_pos`), $\check{\mathbf{K}} \mapsto a\check{\mathbf{K}}$ (`symBendingStrain_scaleSurface_of_pos`), and exact mid-surface scaling invariance of $\overline{\mathbf{K}}$ (`polarBendingStrain_scaleSurface_of_pos`), $\widetilde{\mathbf{K}}_{\mathrm{mod}}$ (`modUnsymBendingStrain_scaleSurface_of_pos`), and $\check{\mathbf{K}}_{\mathrm{mod}}$ (`modSymBendingStrain_scaleSurface_of_pos`), together with concrete plate-bending, curved-shell, and anisotropic-stretch witnesses (`plate_bending_scaling_witness`, `curved_shell_scaling_witness`, `anisotropic_stretch_scaling_witness`).

## Section-to-Module Mapping

| Paper Section | Lean Module | Contents |
|:--- |:--- |:--- |
| §1 (Introduction & Convected Kinematics) & §2 (`\|U\|` formula) | `Papers.arxiv_2403_00779.ConvectedKinematics` | Tangent planes, convected and dual bases, dyadic outer product, deformation gradient, right polar decomposition, curvature tensors, and Frobenius stretch norm `\|U\|` |
| §2, Equations `(1a)`–`(1c)` and `(2a)`–`(2b)` | `Papers.arxiv_2403_00779.BendingMeasures` | Symmetrization `symPart`, intrinsic and ambient bending strain measures `K̃`, `Ǩ`, `K̄`, `K̃_mod`, `Ǩ_mod`, convected-dyadic identities, rigid-motion vanishing, and curved-shell benchmarks |
| §2, Mid-surface scaling kinematics (`x ↦ a x`) | `Papers.arxiv_2403_00779.ScaledKinematics` | `scaleSurface`, tangent-plane isometric transport, scaling of `f`, `U`, `r`, `b`, and `\|U\|`, and curvature pullback scaling laws |
| §2, Scaling laws & scaling invariance | `Papers.arxiv_2403_00779.ScalingInvariance` | Linear scaling and non-invariance of `K̃` and `Ǩ`, exact scaling invariance of `K̄`, `K̃_mod`, and `Ǩ_mod`, similarity vanishing, and plate/curved-shell/anisotropic-stretch witnesses |
| Umbrella export | `Papers.arxiv_2403_00779` | Public re-export of all modules for `arXiv:2403.00779v3` |
