module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitri Loutchko, Yuki Sughiyama, Tetsuya
   J. Kobayashi, "Cramer-Rao bound and absolute sensitivity in chemical reaction networks",
   arXiv:2401.06987 (v1), https://arxiv.org/abs/2401.06987v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_06987.AbsoluteSensitivity
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Glyoxylate Bypass Regulation System (IDHKP-IDH Core Module)

This module formalizes the complete analysis of the core module of the isocitrate dehydrogenase
kinase-phosphatase / isocitrate dehydrogenase (IDHKP-IDH) glyoxylate bypass regulation chemical
reaction network from Section 5 and Supplementary Sections S2–S3 of Loutchko, Sughiyama, and
Kobayashi, *Cramer-Rao bound and absolute sensitivity in chemical reaction networks*
(`arXiv:2401.06987v1`), under standard Lean axioms.

The network comprises five chemical species
$X_1 = \mathrm{E}$, $X_2 = \mathrm{I_p}$, $X_3 = \mathrm{EI_p}$, $X_4 = \mathrm{I}$, and
$X_5 = \mathrm{EI_pI}$ (indexed by `0, 1, 2, 3, 4 : Fin 5`) and four reversible reactions:
$$X_1 + X_2 \rightleftharpoons X_3 \rightleftharpoons X_1 + X_4, \qquad
  X_3 + X_4 \rightleftharpoons X_5 \rightleftharpoons X_3 + X_2.$$

## Main declarations

* `Papers.arxiv_2401_06987.idhSMinus`, `Papers.arxiv_2401_06987.idhSPlus`,
  `Papers.arxiv_2401_06987.idhReactionNetwork`, `Papers.arxiv_2401_06987.idhStoichMatrix`:
  reactant/product stoichiometric matrices, reaction network structure, and the $5 \times 4$
  stoichiometric matrix $S_{\mathrm{IDH}}$.
* `Papers.arxiv_2401_06987.idhV1`, `Papers.arxiv_2401_06987.idhV2`,
  `Papers.arxiv_2401_06987.idhBasisU`,
  `Papers.arxiv_2401_06987.isConservationBasisMatrix_idhBasisU`,
  `Papers.arxiv_2401_06987.finrank_kerST_idhStoichMatrix`: conservation basis vectors
  $v_1 = (-1, 1, 0, 1, 1)^T$ and $v_2 = (1, 0, 1, 0, 1)^T$, basis matrix $U = (v_1, v_2)$, proof
  that the columns of $U$ form a basis of $\mathrm{Ker}[S_{\mathrm{IDH}}^T]$, and
  $\dim \mathrm{Ker}[S_{\mathrm{IDH}}^T] = 2$.
* `Papers.arxiv_2401_06987.idhEta1`, `Papers.arxiv_2401_06987.idhEta2`,
  `Papers.arxiv_2401_06987.idhPhysicalBasisU`,
  `Papers.arxiv_2401_06987.idhChangeOfBasisB`,
  `Papers.arxiv_2401_06987.quasiThermostaticAbsSensitivityMatrix_idhPhysicalBasisU`: physical
  total-enzyme conserved quantities $\eta_1 = x_1 + x_3 + x_5$ and
  $\eta_2 = x_2 + x_3 + x_4 + 2 x_5$, physical conservation basis $U_{\mathrm{phys}}$, change of
  basis matrix $B$, and concrete verification of basis independence of absolute sensitivities.
* `Papers.arxiv_2401_06987.idhW1`, `Papers.arxiv_2401_06987.idhW2`,
  `Papers.arxiv_2401_06987.idhLambda`, `Papers.arxiv_2401_06987.idhW3`,
  `Papers.arxiv_2401_06987.projTangent_idhBasisU_single_three_eq_smul_idhW3`: orthogonal basis
  construction $(w_2, w_3)$ on $T_x \mathcal{V}^{ss} = \mathrm{diag}(x)\mathrm{Ker}[S^T]$ with
  respect to $\langle \cdot, \cdot \rangle_{1/x}$ and explicit projection $\pi(e_4)$.
* `Papers.arxiv_2401_06987.idhDenom`, `Papers.arxiv_2401_06987.idhNumeratorR`,
  `Papers.arxiv_2401_06987.idhRatio`,
  `Papers.arxiv_2401_06987.idh_absSensitivity_four_eq_div_denom`,
  `Papers.arxiv_2401_06987.idh_absSensitivity_four_eq_inv_one_add_ratio`: closed-form formulas
  $\alpha_4 = \frac{x_4(x_1 + x_3 + x_5)}{(x_1 + x_3 + x_5)(x_1 + x_2 + x_4 + x_5) -
  (x_5 - x_1)^2} = \frac{1}{1 + r}$.
* `Papers.arxiv_2401_06987.idh_absSensitivity_one_eq`,
  `Papers.arxiv_2401_06987.idh_absSensitivity_two_eq`,
  `Papers.arxiv_2401_06987.idh_absSensitivity_three_eq`,
  `Papers.arxiv_2401_06987.idh_absSensitivity_four_eq`,
  `Papers.arxiv_2401_06987.idh_absSensitivity_five_eq`,
  `Papers.arxiv_2401_06987.idh_absSensitivity_pos_and_lt_one`,
  `Papers.arxiv_2401_06987.idh_sum_absSensitivity_eq_two`: closed-form formulas, strict interval
  bounds $\alpha_i \in (0, 1)$, and trace identity $\sum_{i=1}^5 \alpha_i = 2$ for all five
  chemical species.
* `Papers.arxiv_2401_06987.idhMassActionFlux`,
  `Papers.arxiv_2401_06987.idhComplexBalanceCondition`,
  `Papers.arxiv_2401_06987.idhComplexBalanceCondition_of_flux_eq_zero`,
  `Papers.arxiv_2401_06987.exists_positive_rates_complexBalanced_at`: reversible mass-action
  fluxes, the complex-balancing rate-constant cycle relation
  $k^+_1 k^+_2 k^+_3 k^+_4 = k^-_1 k^-_2 k^-_3 k^-_4$, its Section S3 specialization
  $\epsilon^2 k^-_1 k^-_3 = 1$, and proof that every $x \in X$ is realized as a complex-balanced
  steady state with positive equilibrium locus `quasiThermostaticManifold idhStoichMatrix x`.
* `Papers.arxiv_2401_06987.exists_concentrationSpace_absSensitivity_ne`,
  `Papers.arxiv_2401_06987.idh_absSensitivity_comp_rev`,
  `Papers.arxiv_2401_06987.idh_absSensitivity_comp_swap_one_three`: pointwise asymmetry witness
  ($\alpha_2(x) \ne \alpha_4(x)$ and $\alpha_1(x) \ne \alpha_5(x)$) together with the exact
  coordinate-involution symmetries explaining the identical marginal distributions of
  $(\alpha_1, \alpha_5)$ and $(\alpha_2, \alpha_4)$.

## Source correspondence

* Section 5, Example (`\label{sec:example}`, lines 713–730) and Supplementary
  Section S2 (`\label{app:details}`, lines 961–990):
  `idhSMinus`, `idhSPlus`, `idhReactionNetwork`, `idhStoichMatrix`, `idhV1`, `idhV2`, `idhBasisU`,
  `idhV1_mem_kerST`, `idhV2_mem_kerST`, `isConservationBasisMatrix_idhBasisU`,
  `finrank_kerST_idhStoichMatrix`.
* Section 5.1, Absolute sensitivity in the case of complex balancing (`\label{eq:a4}`, lines
  726–753) and Supplementary Section S2 (`\label{app:details}`, eq. (S3), lines 991–1007):
  `idhW1`, `idhW2`, `invXInner_idhW2_self`, `invXInner_idhW1_idhW2`, `invXInner_idhW1_self`,
  `idhLambda`, `idhW3`, `invXInner_idhW2_idhW3_eq_zero`, `invXInner_idhW3_self`,
  `projTangent_idhBasisU_single_three_eq_smul_idhW3`, `idhDenom`, `idhNumeratorR`, `idhRatio`,
  `idhDenom_eq_add_idhNumeratorR`, `det_fisherInverseMatrix_idhBasisU`,
  `idh_absSensitivity_four_eq_div_denom`, `idh_absSensitivity_four_eq_inv_one_add_ratio`,
  `idh_absSensitivity_one_eq`, `idh_absSensitivity_two_eq`, `idh_absSensitivity_three_eq`,
  `idh_absSensitivity_four_eq`, `idh_absSensitivity_five_eq`.
* Section 5.2, Interpretation with respect to concentration robustness (lines 754–760):
  `idh_absSensitivity_four_lt_iff_idhRatio_lt`, `idh_absSensitivity_four_lt_of_idhRatio_lt`,
  `idh_absSensitivity_four_lt_iff_gt_inv_sub_one`,
  `idh_one_sub_lt_absSensitivity_four_iff_idhRatio_lt`.
* Section 5.3, Numerical tests (`\label{sec:numerical}`, lines 761–826) and Supplementary
  Section S3 (`\label{app:numerical}`, eqs. (S4)–(S7), lines 1009–1092):
  `idhEta1`, `idhEta2`, `idhPhysicalBasisU`, `idhChangeOfBasisB`,
  `isConservationBasisMatrix_idhPhysicalBasisU`,
  `quasiThermostaticAbsSensitivityMatrix_idhPhysicalBasisU`, `idhMassActionFlux`,
  `idhComplexBalanceCondition`, `idhComplexBalanceCondition_of_flux_eq_zero`,
  `idhComplexBalanceCondition_unit_forward_iff`, `exists_positive_rates_complexBalanced_at`,
  `exists_concentrationSpace_absSensitivity_ne`, `idh_absSensitivity_comp_rev`,
  `idh_absSensitivity_comp_swap_one_three`, `idh_absSensitivity_two_div_eq_four_div`.
-/

@[expose] public section

namespace Papers.arxiv_2401_06987

open Matrix BigOperators

/-! ### Helper Summation Lemmas on `Fin 2`, `Fin 4`, and `Fin 5` -/

private theorem sum_fin_two (f : Fin 2 → ℝ) :
    (∑ i : Fin 2, f i) = f 0 + f 1 :=
  Fin.sum_univ_two f

private theorem sum_fin_five (f : Fin 5 → ℝ) :
    (∑ i : Fin 5, f i) = f 0 + f 1 + f 2 + f 3 + f 4 := by
  rw [Fin.sum_univ_five]

private theorem log_sub_log_eq_zero_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.log a - Real.log b = 0 ↔ a = b := by
  rw [sub_eq_zero]
  exact Real.log_injOn_pos.eq_iff ha hb

/-! ### Section 5 & Section S2: Stoichiometric Matrix and Conservation Laws of IDHKP-IDH -/

/-- Reactant stoichiometric coefficient matrix $S^- \in \mathbb{N}^{5 \times 4}$ for the four
reversible reactions $X_1 + X_2 \rightleftharpoons X_3$, $X_3 \rightleftharpoons X_1 + X_4$,
$X_3 + X_4 \rightleftharpoons X_5$, and $X_5 \rightleftharpoons X_3 + X_2$ of the IDHKP-IDH
glyoxylate bypass regulation network. -/
def idhSMinus : Matrix (Fin 5) (Fin 4) ℕ :=
  Matrix.of ![![1, 0, 0, 0], ![1, 0, 0, 0], ![0, 1, 1, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem idhSMinus_def :
    idhSMinus =
      Matrix.of ![![1, 0, 0, 0], ![1, 0, 0, 0], ![0, 1, 1, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]] := by
  rfl

/-- Product stoichiometric coefficient matrix $S^+ \in \mathbb{N}^{5 \times 4}$ for the four
reversible reactions of the IDHKP-IDH glyoxylate bypass regulation network. -/
def idhSPlus : Matrix (Fin 5) (Fin 4) ℕ :=
  Matrix.of ![![0, 1, 0, 0], ![0, 0, 0, 1], ![1, 0, 0, 1], ![0, 1, 0, 0], ![0, 0, 1, 0]]

theorem idhSPlus_def :
    idhSPlus =
      Matrix.of ![![0, 1, 0, 0], ![0, 0, 0, 1], ![1, 0, 0, 1], ![0, 1, 0, 0], ![0, 0, 1, 0]] := by
  rfl

/-- The chemical reaction network structure of the core IDHKP-IDH glyoxylate bypass regulation
system with 5 species and 4 reversible reaction pairs. -/
def idhReactionNetwork : ReactionNetwork 5 4 where
  SMinus := idhSMinus
  SPlus := idhSPlus

theorem idhReactionNetwork_def :
    idhReactionNetwork = { SMinus := idhSMinus, SPlus := idhSPlus } := by rfl

/-- The $5 \times 4$ stoichiometric matrix $S_{\mathrm{IDH}}$ of the IDHKP-IDH glyoxylate bypass
regulation system:
$$S = \begin{bmatrix}
  -1 & 1 & 0 & 0 \\
  -1 & 0 & 0 & 1 \\
  1 & -1 & -1 & 1 \\
  0 & 1 & -1 & 0 \\
  0 & 0 & 1 & -1
\end{bmatrix}.$$ -/
def idhStoichMatrix : Matrix (Fin 5) (Fin 4) ℝ :=
  Matrix.of ![![-1, 1, 0, 0], ![-1, 0, 0, 1], ![1, -1, -1, 1], ![0, 1, -1, 0], ![0, 0, 1, -1]]

theorem idhStoichMatrix_def :
    idhStoichMatrix =
      Matrix.of
        ![![-1, 1, 0, 0], ![-1, 0, 0, 1], ![1, -1, -1, 1], ![0, 1, -1, 0], ![0, 0, 1, -1]] := by
  rfl

/-- The stoichiometric matrix of `idhReactionNetwork` equals `idhStoichMatrix`. -/
theorem idhReactionNetwork_stoichMatrix :
    idhReactionNetwork.stoichMatrix = idhStoichMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ReactionNetwork.stoichMatrix_apply, idhReactionNetwork, idhSPlus, idhSMinus,
      idhStoichMatrix]

/-- First conservation basis vector $v_1 = (-1, 1, 0, 1, 1)^T \in \mathrm{Ker}[S_{\mathrm{IDH}}^T]$
of the IDHKP-IDH network. -/
def idhV1 : Fin 5 → ℝ := ![-1, 1, 0, 1, 1]

theorem idhV1_def : idhV1 = ![-1, 1, 0, 1, 1] := by rfl

@[simp] theorem idhV1_zero : idhV1 0 = -1 := by rfl
@[simp] theorem idhV1_one : idhV1 1 = 1 := by rfl
@[simp] theorem idhV1_two : idhV1 2 = 0 := by rfl
@[simp] theorem idhV1_three : idhV1 3 = 1 := by rfl
@[simp] theorem idhV1_four : idhV1 4 = 1 := by rfl

/-- Second conservation basis vector $v_2 = (1, 0, 1, 0, 1)^T \in \mathrm{Ker}[S_{\mathrm{IDH}}^T]$
of the IDHKP-IDH network. -/
def idhV2 : Fin 5 → ℝ := ![1, 0, 1, 0, 1]

theorem idhV2_def : idhV2 = ![1, 0, 1, 0, 1] := by rfl

@[simp] theorem idhV2_zero : idhV2 0 = 1 := by rfl
@[simp] theorem idhV2_one : idhV2 1 = 0 := by rfl
@[simp] theorem idhV2_two : idhV2 2 = 1 := by rfl
@[simp] theorem idhV2_three : idhV2 3 = 0 := by rfl
@[simp] theorem idhV2_four : idhV2 4 = 1 := by rfl

/-- The $5 \times 2$ conservation basis matrix $U = (v_1, v_2)$ whose columns are `idhV1` and
`idhV2`. -/
def idhBasisU : Matrix (Fin 5) (Fin 2) ℝ :=
  Matrix.of (fun i k ↦ if k = 0 then idhV1 i else idhV2 i)

theorem idhBasisU_def :
    idhBasisU = Matrix.of (fun i k ↦ if k = 0 then idhV1 i else idhV2 i) := by rfl

@[simp] theorem idhBasisU_apply_zero (i : Fin 5) : idhBasisU i 0 = idhV1 i := by rfl

@[simp] theorem idhBasisU_apply_one (i : Fin 5) : idhBasisU i 1 = idhV2 i := by rfl

/-- The vector $v_1 = (-1, 1, 0, 1, 1)^T$ belongs to $\mathrm{Ker}[S_{\mathrm{IDH}}^T]$. -/
theorem idhV1_mem_kerST : idhV1 ∈ kerST idhStoichMatrix := by
  rw [mem_kerST_iff]
  ext j
  rw [mulVec, dotProduct, sum_fin_five]
  fin_cases j <;> simp [idhStoichMatrix, idhV1]

/-- The vector $v_2 = (1, 0, 1, 0, 1)^T$ belongs to $\mathrm{Ker}[S_{\mathrm{IDH}}^T]$. -/
theorem idhV2_mem_kerST : idhV2 ∈ kerST idhStoichMatrix := by
  rw [mem_kerST_iff]
  ext j
  rw [mulVec, dotProduct, sum_fin_five]
  fin_cases j <;> simp [idhStoichMatrix, idhV2]

/-- Explicit characterization of $\mathrm{Ker}[S_{\mathrm{IDH}}^T]$: a vector $u \in \mathbb{R}^5$
lies in $\mathrm{Ker}[S_{\mathrm{IDH}}^T]$ if and only if
$u = u_2 v_1 + u_3 v_2$ (in 1-indexed species coordinates, i.e.,
`u = u 1 • idhV1 + u 2 • idhV2`). -/
theorem mem_kerST_idhStoichMatrix_iff (u : Fin 5 → ℝ) :
    u ∈ kerST idhStoichMatrix ↔ u = u 1 • idhV1 + u 2 • idhV2 := by
  constructor
  · intro hu
    rw [mem_kerST_iff] at hu
    have h0 : (idhStoichMatrixᵀ.mulVec u) 0 = 0 := congr_fun hu 0
    have h1 : (idhStoichMatrixᵀ.mulVec u) 1 = 0 := congr_fun hu 1
    have h2 : (idhStoichMatrixᵀ.mulVec u) 2 = 0 := congr_fun hu 2
    simp only [mulVec, dotProduct, sum_fin_five, transpose_apply, idhStoichMatrix,
      of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
    ext i
    fin_cases i <;> simp [idhV1, idhV2] <;> linarith
  · intro hu
    rw [hu]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ idhV1_mem_kerST)
      (Submodule.smul_mem _ _ idhV2_mem_kerST)

/-- For any vector $c \in \mathbb{R}^2$, `idhBasisU.mulVec c = c 0 • idhV1 + c 1 • idhV2`. -/
theorem idhBasisU_mulVec (c : Fin 2 → ℝ) :
    idhBasisU.mulVec c = c 0 • idhV1 + c 1 • idhV2 := by
  ext i
  simp [mulVec, dotProduct, idhBasisU, mul_comm]

/-- The columns of `idhBasisU` form a basis of the conservation subspace
$\mathrm{Ker}[S_{\mathrm{IDH}}^T]$. -/
theorem isConservationBasisMatrix_idhBasisU :
    IsConservationBasisMatrix idhStoichMatrix idhBasisU := by
  rw [isConservationBasisMatrix_def]
  constructor
  · rw [Submodule.eq_bot_iff]
    intro c hc
    rw [LinearMap.mem_ker, mulVecLin_apply, idhBasisU_mulVec] at hc
    have hc0 : (c 0 • idhV1 + c 1 • idhV2) 1 = 0 := congr_fun hc 1
    have hc1 : (c 0 • idhV1 + c 1 • idhV2) 2 = 0 := congr_fun hc 2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, idhV1_one, idhV2_one,
      idhV1_two, idhV2_two, mul_one, mul_zero, add_zero, zero_add] at hc0 hc1
    ext k
    fin_cases k
    · exact hc0
    · exact hc1
  · ext u
    rw [LinearMap.mem_range, mem_kerST_idhStoichMatrix_iff]
    constructor
    · rintro ⟨c, rfl⟩
      rw [mulVecLin_apply, idhBasisU_mulVec]
      have hu1 : (c 0 • idhV1 + c 1 • idhV2) 1 = c 0 := by simp
      have hu2 : (c 0 • idhV1 + c 1 • idhV2) 2 = c 1 := by simp
      rw [hu1, hu2]
    · intro hu
      refine ⟨![u 1, u 2], ?_⟩
      rw [mulVecLin_apply, idhBasisU_mulVec]
      simpa using hu.symm

/-- The conservation subspace $\mathrm{Ker}[S_{\mathrm{IDH}}^T]$ of the IDHKP-IDH network has
dimension $q = 2$. -/
theorem finrank_kerST_idhStoichMatrix :
    Module.finrank ℝ (kerST idhStoichMatrix) = 2 :=
  isConservationBasisMatrix_idhBasisU.finrank_kerST

/-! ### Physical Conserved Quantities $\eta_1, \eta_2$ and Concrete Basis Independence -/

/-- The first physical conserved quantity $\eta_1 = x_1 + x_3 + x_5$ quantifying the total
concentration of the bifunctional kinase-phosphatase enzyme $\mathrm{E}$. -/
def idhEta1 (x : Fin 5 → ℝ) : ℝ := x 0 + x 2 + x 4

theorem idhEta1_def (x : Fin 5 → ℝ) : idhEta1 x = x 0 + x 2 + x 4 := by rfl

/-- The second physical conserved quantity $\eta_2 = x_2 + x_3 + x_4 + 2 x_5$ quantifying the total
concentration of the isocitrate dehydrogenase enzyme $\mathrm{I}$ across all phosphorylation and
complex states. -/
def idhEta2 (x : Fin 5 → ℝ) : ℝ := x 1 + x 2 + x 3 + 2 * x 4

theorem idhEta2_def (x : Fin 5 → ℝ) : idhEta2 x = x 1 + x 2 + x 3 + 2 * x 4 := by rfl

/-- The physical conservation basis matrix $U_{\mathrm{phys}} = (v_2, v_1 + v_2)$ whose columns
define the total-enzyme conserved quantities $\eta_1 = x_1 + x_3 + x_5$ and
$\eta_2 = x_2 + x_3 + x_4 + 2 x_5$. -/
def idhPhysicalBasisU : Matrix (Fin 5) (Fin 2) ℝ :=
  Matrix.of (fun i k ↦ if k = 0 then idhV2 i else idhV1 i + idhV2 i)

theorem idhPhysicalBasisU_def :
    idhPhysicalBasisU = Matrix.of (fun i k ↦ if k = 0 then idhV2 i else idhV1 i + idhV2 i) := by
  rfl

/-- The invertible $2 \times 2$ change-of-basis matrix
$B = \begin{bmatrix} 0 & 1 \\ 1 & 1 \end{bmatrix}$ relating `idhBasisU` and `idhPhysicalBasisU` via
$U_{\mathrm{phys}} = U B$. -/
def idhChangeOfBasisB : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, 1], ![1, 1]]

theorem idhChangeOfBasisB_def :
    idhChangeOfBasisB = Matrix.of ![![0, 1], ![1, 1]] := by rfl

/-- The physical basis matrix satisfies $U_{\mathrm{phys}} = U B$. -/
theorem idhPhysicalBasisU_eq_mul_idhChangeOfBasisB :
    idhPhysicalBasisU = idhBasisU * idhChangeOfBasisB := by
  ext i k
  rw [Matrix.mul_apply, sum_fin_two]
  fin_cases i <;> fin_cases k <;> simp [idhPhysicalBasisU, idhBasisU, idhChangeOfBasisB]

/-- The change-of-basis matrix $B$ has determinant $-1$. -/
@[simp] theorem det_idhChangeOfBasisB : idhChangeOfBasisB.det = -1 := by
  rw [Matrix.det_fin_two]
  simp [idhChangeOfBasisB]

theorem isUnit_det_idhChangeOfBasisB : IsUnit idhChangeOfBasisB.det := by
  rw [det_idhChangeOfBasisB]
  exact isUnit_one.neg

/-- The first conserved quantity associated with `idhPhysicalBasisU` is $\eta_1$. -/
theorem conservedQuantities_idhPhysicalBasisU_zero (x : Fin 5 → ℝ) :
    conservedQuantities idhPhysicalBasisU x 0 = idhEta1 x := by
  rw [conservedQuantities_apply, sum_fin_five]
  simp [idhPhysicalBasisU, idhV2, idhEta1]

/-- The second conserved quantity associated with `idhPhysicalBasisU` is $\eta_2$. -/
theorem conservedQuantities_idhPhysicalBasisU_one (x : Fin 5 → ℝ) :
    conservedQuantities idhPhysicalBasisU x 1 = idhEta2 x := by
  rw [conservedQuantities_apply, sum_fin_five, idhEta2_def]
  simp only [idhPhysicalBasisU, idhV1, idhV2, of_apply, Fin.isValue, one_ne_zero, ite_false,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- The physical conservation matrix `idhPhysicalBasisU` is a basis matrix of
$\mathrm{Ker}[S_{\mathrm{IDH}}^T]$. -/
theorem isConservationBasisMatrix_idhPhysicalBasisU :
    IsConservationBasisMatrix idhStoichMatrix idhPhysicalBasisU := by
  rw [isConservationBasisMatrix_def]
  constructor
  · rw [Submodule.eq_bot_iff]
    intro c hc
    rw [LinearMap.mem_ker, mulVecLin_apply, idhPhysicalBasisU_eq_mul_idhChangeOfBasisB,
      ← mulVec_mulVec] at hc
    have hc' : idhChangeOfBasisB.mulVec c = 0 :=
      isConservationBasisMatrix_idhBasisU.mulVec_injective
        (by simpa only [mulVec_zero] using hc)
    have h0 : (idhChangeOfBasisB.mulVec c) 0 = 0 := congr_fun hc' 0
    have h1 : (idhChangeOfBasisB.mulVec c) 1 = 0 := congr_fun hc' 1
    simp only [mulVec, dotProduct, sum_fin_two, idhChangeOfBasisB, of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    ext k
    fin_cases k <;> dsimp <;> linarith
  · ext u
    rw [LinearMap.mem_range, mem_kerST_idhStoichMatrix_iff]
    constructor
    · rintro ⟨c, rfl⟩
      have hmem : idhPhysicalBasisU.mulVec c ∈ kerST idhStoichMatrix := by
        rw [idhPhysicalBasisU_eq_mul_idhChangeOfBasisB, ← mulVec_mulVec,
          ← isConservationBasisMatrix_idhBasisU.2]
        exact ⟨idhChangeOfBasisB.mulVec c, rfl⟩
      exact (mem_kerST_idhStoichMatrix_iff _).mp hmem
    · intro hu
      refine ⟨![u 2 - u 1, u 1], ?_⟩
      ext i
      rw [mulVecLin_apply, idhPhysicalBasisU_eq_mul_idhChangeOfBasisB, ← mulVec_mulVec,
        idhBasisU_mulVec]
      have hB0 : (idhChangeOfBasisB.mulVec ![u 2 - u 1, u 1]) 0 = u 1 := by
        simp [mulVec, dotProduct, idhChangeOfBasisB]
      have hB1 : (idhChangeOfBasisB.mulVec ![u 2 - u 1, u 1]) 1 = u 2 := by
        simp [mulVec, dotProduct, idhChangeOfBasisB]
      rw [hB0, hB1]
      exact (congr_fun hu i).symm

/-- General basis independence of the quasi-thermostatic absolute sensitivity matrix
$A(x) = \mathrm{diag}(x) U [U^T \mathrm{diag}(x) U]^{-1} U^T$ under right multiplication
$U' = U B$ by any invertible matrix $B \in \mathrm{GL}_q(\mathbb{R})$. -/
theorem quasiThermostaticAbsSensitivityMatrix_mul_basis_independent {n q : ℕ}
    (x : Fin n → ℝ) (U : Matrix (Fin n) (Fin q) ℝ)
    (B : Matrix (Fin q) (Fin q) ℝ) (hB : IsUnit B.det) :
    quasiThermostaticAbsSensitivityMatrix x (U * B) =
      quasiThermostaticAbsSensitivityMatrix x U := by
  have hBt : IsUnit Bᵀ.det := by simpa [det_transpose] using hB
  have hfisher : fisherInverseMatrix x (U * B) = Bᵀ * fisherInverseMatrix x U * B := by
    simp only [fisherInverseMatrix_def, transpose_mul, Matrix.mul_assoc]
  have hgEta : gEta x (U * B) = B⁻¹ * gEta x U * (Bᵀ)⁻¹ := by
    rw [gEta_def, gEta_def, hfisher,
      Matrix.mul_inv_rev (Bᵀ * fisherInverseMatrix x U) B,
      Matrix.mul_inv_rev Bᵀ (fisherInverseMatrix x U), Matrix.mul_assoc]
  rw [quasiThermostaticAbsSensitivityMatrix_def, quasiThermostaticAbsSensitivityMatrix_def,
    hgEta, transpose_mul]
  have h1 : diagX x * (U * B) * (B⁻¹ * gEta x U * (Bᵀ)⁻¹) * (Bᵀ * Uᵀ) =
      diagX x * U * (B * B⁻¹) * gEta x U * ((Bᵀ)⁻¹ * Bᵀ) * Uᵀ := by
    simp only [Matrix.mul_assoc]
  rw [h1, mul_nonsing_inv B hB, Matrix.mul_one, nonsing_inv_mul Bᵀ hBt, Matrix.mul_one]

/-- Concrete instantiation of basis independence on the IDHKP-IDH network: computing the
quasi-thermostatic absolute sensitivity matrix in the physical basis $U_{\mathrm{phys}}$ yields the
same matrix as in the kernel basis $U = (v_1, v_2)$. -/
theorem quasiThermostaticAbsSensitivityMatrix_idhPhysicalBasisU (x : Fin 5 → ℝ) :
    quasiThermostaticAbsSensitivityMatrix x idhPhysicalBasisU =
      quasiThermostaticAbsSensitivityMatrix x idhBasisU := by
  rw [idhPhysicalBasisU_eq_mul_idhChangeOfBasisB]
  exact quasiThermostaticAbsSensitivityMatrix_mul_basis_independent x idhBasisU
    idhChangeOfBasisB isUnit_det_idhChangeOfBasisB

/-- Concrete basis independence for individual species' absolute sensitivities on the IDHKP-IDH
network. -/
theorem quasiThermostaticAbsSensitivity_idhPhysicalBasisU (x : Fin 5 → ℝ) (i : Fin 5) :
    quasiThermostaticAbsSensitivity x idhPhysicalBasisU i =
      quasiThermostaticAbsSensitivity x idhBasisU i := by
  simp only [quasiThermostaticAbsSensitivity_def,
    quasiThermostaticAbsSensitivityMatrix_idhPhysicalBasisU]

/-! ### Supplementary Section S2: Orthogonal Basis $(w_2, w_3)$ and Projection $\pi(e_4)$ -/

/-- The first tangent basis vector $w_1(x) = \mathrm{diag}(x) v_1 = (-x_1, x_2, 0, x_4, x_5)^T$
spanning $T_x \mathcal{V}^{ss} = \mathrm{diag}(x)\mathrm{Ker}[S_{\mathrm{IDH}}^T]$ together with
$w_2(x)$. -/
def idhW1 (x : Fin 5 → ℝ) : Fin 5 → ℝ := (diagX x).mulVec idhV1

theorem idhW1_def (x : Fin 5 → ℝ) : idhW1 x = (diagX x).mulVec idhV1 := by rfl

@[simp] theorem idhW1_apply (x : Fin 5 → ℝ) (i : Fin 5) :
    idhW1 x i = x i * idhV1 i := by
  simp [idhW1]

/-- The second tangent basis vector $w_2(x) = \mathrm{diag}(x) v_2 = (x_1, 0, x_3, 0, x_5)^T$
spanning $T_x \mathcal{V}^{ss} = \mathrm{diag}(x)\mathrm{Ker}[S_{\mathrm{IDH}}^T]$ together with
$w_1(x)$. -/
def idhW2 (x : Fin 5 → ℝ) : Fin 5 → ℝ := (diagX x).mulVec idhV2

theorem idhW2_def (x : Fin 5 → ℝ) : idhW2 x = (diagX x).mulVec idhV2 := by rfl

@[simp] theorem idhW2_apply (x : Fin 5 → ℝ) (i : Fin 5) :
    idhW2 x i = x i * idhV2 i := by
  simp [idhW2]

/-- Both $w_1(x)$ and $w_2(x)$ lie in the tangent subspace
$T_x \mathcal{V}^{ss} = \mathrm{diag}(x)\mathrm{Ker}[S_{\mathrm{IDH}}^T]$. -/
theorem idhW1_mem_tangentSubspace (x : Fin 5 → ℝ) :
    idhW1 x ∈ tangentSubspace idhStoichMatrix x :=
  ⟨idhV1, idhV1_mem_kerST, rfl⟩

theorem idhW2_mem_tangentSubspace (x : Fin 5 → ℝ) :
    idhW2 x ∈ tangentSubspace idhStoichMatrix x :=
  ⟨idhV2, idhV2_mem_kerST, rfl⟩

/-- For $x \in X$, $\langle w_2(x), w_2(x) \rangle_{1/x} = x_1 + x_3 + x_5$. -/
theorem invXInner_idhW2_self {x : Fin 5 → ℝ} (hx : x ∈ concentrationSpace 5) :
    invXInner x (idhW2 x) (idhW2 x) = x 0 + x 2 + x 4 := by
  have hx0 : ∀ i, x i ≠ 0 := fun i ↦ (hx i).ne'
  rw [idhW2_def, invXInner_diagX_left hx0, stdInner_eq_sum, sum_fin_five]
  simp [idhV2]

/-- For $x \in X$, $\langle w_1(x), w_2(x) \rangle_{1/x} = x_5 - x_1$. -/
theorem invXInner_idhW1_idhW2 {x : Fin 5 → ℝ} (hx : x ∈ concentrationSpace 5) :
    invXInner x (idhW1 x) (idhW2 x) = x 4 - x 0 := by
  have hx0 : ∀ i, x i ≠ 0 := fun i ↦ (hx i).ne'
  rw [idhW1_def, invXInner_diagX_left hx0, stdInner_eq_sum, sum_fin_five]
  simp [idhV1, idhV2]
  ring

/-- For $x \in X$, $\langle w_2(x), w_1(x) \rangle_{1/x} = x_5 - x_1$. -/
theorem invXInner_idhW2_idhW1 {x : Fin 5 → ℝ} (hx : x ∈ concentrationSpace 5) :
    invXInner x (idhW2 x) (idhW1 x) = x 4 - x 0 := by
  rw [invXInner_comm, invXInner_idhW1_idhW2 hx]

/-- For $x \in X$, $\langle w_1(x), w_1(x) \rangle_{1/x} = x_1 + x_2 + x_4 + x_5$. -/
theorem invXInner_idhW1_self {x : Fin 5 → ℝ} (hx : x ∈ concentrationSpace 5) :
    invXInner x (idhW1 x) (idhW1 x) = x 0 + x 1 + x 3 + x 4 := by
  have hx0 : ∀ i, x i ≠ 0 := fun i ↦ (hx i).ne'
  rw [idhW1_def, invXInner_diagX_left hx0, stdInner_eq_sum, sum_fin_five]
  simp [idhV1]

/-- When $x_1 = x_5$, $(w_1(x), w_2(x))$ is already an
$\langle \cdot, \cdot \rangle_{1/x}$-orthogonal basis of $T_x \mathcal{V}^{ss}$. -/
theorem invXInner_idhW1_idhW2_eq_zero_of_eq {x : Fin 5 → ℝ}
    (hx : x ∈ concentrationSpace 5) (h04 : x 0 = x 4) :
    invXInner x (idhW1 x) (idhW2 x) = 0 := by
  rw [invXInner_idhW1_idhW2 hx, h04, sub_self]

/-- The orthogonalization coefficient $\lambda(x) = \frac{x_1 + x_3 + x_5}{x_1 - x_5}$ from
Supplementary Section S2, Eq. (S3). -/
noncomputable def idhLambda (x : Fin 5 → ℝ) : ℝ :=
  (x 0 + x 2 + x 4) / (x 0 - x 4)

theorem idhLambda_def (x : Fin 5 → ℝ) :
    idhLambda x = (x 0 + x 2 + x 4) / (x 0 - x 4) := by rfl

/-- The Gram-Schmidt orthogonalized tangent vector $w_3(x) = w_2(x) + \lambda(x) w_1(x) \in
\mathrm{diag}(x)\mathrm{Ker}[S_{\mathrm{IDH}}^T]$. -/
noncomputable def idhW3 (x : Fin 5 → ℝ) : Fin 5 → ℝ :=
  idhW2 x + idhLambda x • idhW1 x

theorem idhW3_def (x : Fin 5 → ℝ) :
    idhW3 x = idhW2 x + idhLambda x • idhW1 x := by rfl

theorem idhW3_mem_tangentSubspace (x : Fin 5 → ℝ) :
    idhW3 x ∈ tangentSubspace idhStoichMatrix x :=
  Submodule.add_mem _ (idhW2_mem_tangentSubspace x)
    (Submodule.smul_mem _ _ (idhW1_mem_tangentSubspace x))

/-- When $x \in X$ and $x_1 \ne x_5$, $w_2(x)$ and $w_3(x)$ are orthogonal with respect to
$\langle \cdot, \cdot \rangle_{1/x}$: $\langle w_2(x), w_3(x) \rangle_{1/x} = 0$. -/
theorem invXInner_idhW2_idhW3_eq_zero {x : Fin 5 → ℝ}
    (hx : x ∈ concentrationSpace 5) (h04 : x 0 ≠ x 4) :
    invXInner x (idhW2 x) (idhW3 x) = 0 := by
  have hsub : x 0 - x 4 ≠ 0 := sub_ne_zero.mpr h04
  rw [idhW3_def, invXInner_add_right, invXInner_smul_right,
    invXInner_idhW2_self hx, invXInner_idhW2_idhW1 hx, idhLambda_def]
  have hcancel : (x 0 + x 2 + x 4) / (x 0 - x 4) * (x 4 - x 0) = -(x 0 + x 2 + x 4) := by
    calc
      (x 0 + x 2 + x 4) / (x 0 - x 4) * (x 4 - x 0) =
          -((x 0 + x 2 + x 4) / (x 0 - x 4) * (x 0 - x 4)) := by ring
      _ = -(x 0 + x 2 + x 4) := by rw [div_mul_cancel₀ _ hsub]
  rw [hcancel, add_neg_cancel]

/-- Inner product of $w_3(x)$ with itself (Supplementary Section S2, line 1001): when $x \in X$ and
$x_1 \ne x_5$,
$\langle w_3, w_3 \rangle_{1/x} = \lambda (x_5 - x_1) + \lambda^2 (x_1 + x_2 + x_4 + x_5)$. -/
theorem invXInner_idhW3_self {x : Fin 5 → ℝ}
    (hx : x ∈ concentrationSpace 5) (h04 : x 0 ≠ x 4) :
    invXInner x (idhW3 x) (idhW3 x) =
      idhLambda x * (x 4 - x 0) + (idhLambda x) ^ 2 * (x 0 + x 1 + x 3 + x 4) := by
  have horth : invXInner x (idhW2 x) (idhW3 x) = 0 := invXInner_idhW2_idhW3_eq_zero hx h04
  have hsplit : invXInner x (idhW3 x) (idhW3 x) =
      invXInner x (idhW2 x + idhLambda x • idhW1 x) (idhW3 x) := by
    nth_rw 1 [idhW3_def]
  rw [hsplit, invXInner_add_left, invXInner_smul_left, horth, zero_add, idhW3_def,
    invXInner_add_right, invXInner_smul_right, invXInner_idhW1_idhW2 hx,
    invXInner_idhW1_self hx]
  ring

/-- For $x \in X$, $\langle e_4, w_2(x) \rangle_{1/x} = 0$. -/
theorem invXInner_single_three_idhW2 (x : Fin 5 → ℝ) :
    invXInner x (Pi.single 3 1) (idhW2 x) = 0 := by
  rw [invXInner_single_left, idhW2_apply, idhV2_three, mul_zero, mul_zero]

/-- For $x \in X$, $\langle e_4, w_1(x) \rangle_{1/x} = 1$. -/
theorem invXInner_single_three_idhW1 {x : Fin 5 → ℝ} (hx : x ∈ concentrationSpace 5) :
    invXInner x (Pi.single 3 1) (idhW1 x) = 1 := by
  rw [invXInner_single_left, idhW1_apply, idhV1_three, mul_one, inv_mul_cancel₀ (hx 3).ne']

/-- For $x \in X$, $\langle e_4, w_3(x) \rangle_{1/x} = \lambda(x)$. -/
theorem invXInner_single_three_idhW3 {x : Fin 5 → ℝ} (hx : x ∈ concentrationSpace 5) :
    invXInner x (Pi.single 3 1) (idhW3 x) = idhLambda x := by
  rw [idhW3_def, invXInner_add_right, invXInner_smul_right,
    invXInner_single_three_idhW2, invXInner_single_three_idhW1 hx, mul_one, zero_add]

/-! ### Section 5.1 & Section S2: Closed-Form Formulas for $\alpha_4$ and All Five Species -/

/-- The common denominator polynomial
$D(x) = (x_1 + x_3 + x_5)(x_1 + x_2 + x_4 + x_5) - (x_5 - x_1)^2$ of the absolute sensitivities of
the IDHKP-IDH network. -/
def idhDenom (x : Fin 5 → ℝ) : ℝ :=
  (x 0 + x 2 + x 4) * (x 0 + x 1 + x 3 + x 4) - (x 4 - x 0) ^ 2

theorem idhDenom_def (x : Fin 5 → ℝ) :
    idhDenom x = (x 0 + x 2 + x 4) * (x 0 + x 1 + x 3 + x 4) - (x 4 - x 0) ^ 2 := by rfl

/-- The numerator polynomial
$N_r(x) = (x_2 + x_5)(x_1 + x_3) + x_1(x_3 + 3 x_5) + x_2 x_5$ appearing in the sensitivity ratio
$r(x)$ for chemical $X_4$ ($\mathrm{I}$). -/
def idhNumeratorR (x : Fin 5 → ℝ) : ℝ :=
  (x 1 + x 4) * (x 0 + x 2) + x 0 * (x 2 + 3 * x 4) + x 1 * x 4

theorem idhNumeratorR_def (x : Fin 5 → ℝ) :
    idhNumeratorR x = (x 1 + x 4) * (x 0 + x 2) + x 0 * (x 2 + 3 * x 4) + x 1 * x 4 := by rfl

/-- The dimensionless ratio
$r(x) = \frac{(x_2 + x_5)(x_1 + x_3) + x_1(x_3 + 3 x_5) + x_2 x_5}{x_4(x_1 + x_3 + x_5)}$ governing
the absolute sensitivity $\alpha_4 = \frac{1}{1 + r}$ of the IDH enzyme $X_4$. -/
noncomputable def idhRatio (x : Fin 5 → ℝ) : ℝ :=
  idhNumeratorR x / (x 3 * (x 0 + x 2 + x 4))

theorem idhRatio_def (x : Fin 5 → ℝ) :
    idhRatio x = idhNumeratorR x / (x 3 * (x 0 + x 2 + x 4)) := by rfl

/-- Algebraic rearrangement identity relating the denominator $D(x)$ of the Supplementary Section S2
derivation to the denominator $x_4(x_1 + x_3 + x_5) + N_r(x)$ of Section 5.1. -/
theorem idhDenom_eq_add_idhNumeratorR (x : Fin 5 → ℝ) :
    idhDenom x = x 3 * (x 0 + x 2 + x 4) + idhNumeratorR x := by
  simp only [idhDenom_def, idhNumeratorR_def]
  ring

/-- For $x \in X = \mathbb{R}^5_{>0}$, the numerator $N_r(x)$ of $r(x)$ is strictly positive. -/
theorem idhNumeratorR_pos {x : Fin 5 → ℝ} (hx : x ∈ concentrationSpace 5) :
    0 < idhNumeratorR x := by
  have h0 := hx 0
  have h1 := hx 1
  have h2 := hx 2
  have h4 := hx 4
  rw [idhNumeratorR_def]
  positivity

/-- For $x \in X = \mathbb{R}^5_{>0}$, $x_1 + x_3 + x_5 > 0$. -/
theorem idhEta1_pos {x : Fin 5 → ℝ} (hx : x ∈ concentrationSpace 5) :
    0 < x 0 + x 2 + x 4 := by
  have h0 := hx 0
  have h2 := hx 2
  have h4 := hx 4
  positivity

/-- For $x \in X = \mathbb{R}^5_{>0}$, the denominator $D(x)$ is strictly positive. -/
theorem idhDenom_pos {x : Fin 5 → ℝ} (hx : x ∈ concentrationSpace 5) :
    0 < idhDenom x := by
  have h3 := hx 3
  have heta := idhEta1_pos hx
  have hnum := idhNumeratorR_pos hx
  rw [idhDenom_eq_add_idhNumeratorR]
  positivity

theorem idhDenom_ne_zero {x : Fin 5 → ℝ} (hx : x ∈ concentrationSpace 5) :
    idhDenom x ≠ 0 :=
  (idhDenom_pos hx).ne'

/-- For $x \in X = \mathbb{R}^5_{>0}$, the sensitivity ratio $r(x)$ is strictly positive. -/
theorem idhRatio_pos {x : Fin 5 → ℝ} (hx : x ∈ concentrationSpace 5) :
    0 < idhRatio x := by
  have h3 := hx 3
  have heta := idhEta1_pos hx
  have hnum := idhNumeratorR_pos hx
  rw [idhRatio_def]
  positivity

/-- Explicit entries of the $2 \times 2$ Fisher inverse matrix
$U^T \mathrm{diag}(x) U$ for `idhBasisU`. -/
theorem fisherInverseMatrix_idhBasisU_eq (x : Fin 5 → ℝ) :
    fisherInverseMatrix x idhBasisU =
      Matrix.of ![![x 0 + x 1 + x 3 + x 4, x 4 - x 0], ![x 4 - x 0, x 0 + x 2 + x 4]] := by
  ext k l
  rw [fisherInverseMatrix_def, Matrix.mul_apply, sum_fin_five]
  simp only [Matrix.mul_apply, sum_fin_five, transpose_apply, diagX_apply, idhBasisU]
  fin_cases k <;> fin_cases l <;> simp [idhV1, idhV2] <;> ring

/-- The determinant of $U^T \mathrm{diag}(x) U$ for `idhBasisU` equals `idhDenom x`. -/
theorem det_fisherInverseMatrix_idhBasisU (x : Fin 5 → ℝ) :
    (fisherInverseMatrix x idhBasisU).det = idhDenom x := by
  rw [fisherInverseMatrix_idhBasisU_eq, Matrix.det_fin_two, idhDenom_def]
  simp only [of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Explicit formula for the $2 \times 2$ Fisher metric matrix
$g_\eta(x) = [U^T \mathrm{diag}(x) U]^{-1}$ for `idhBasisU` at any $x \in X$. -/
theorem gEta_idhBasisU_eq {x : Fin 5 → ℝ} (hx : x ∈ concentrationSpace 5) :
    gEta x idhBasisU =
      (idhDenom x)⁻¹ •
        Matrix.of ![![x 0 + x 2 + x 4, x 0 - x 4], ![x 0 - x 4, x 0 + x 1 + x 3 + x 4]] := by
  rw [gEta_def]
  apply Matrix.inv_eq_right_inv
  have hD : idhDenom x ≠ 0 := idhDenom_ne_zero hx
  rw [fisherInverseMatrix_idhBasisU_eq, Matrix.mul_smul]
  ext k l
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, sum_fin_two]
  fin_cases k <;> fin_cases l
  · simp only [Fin.zero_eta, Fin.isValue, of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.one_apply_eq]
    have h1 : (x 0 + x 1 + x 3 + x 4) * (x 0 + x 2 + x 4) + (x 4 - x 0) * (x 0 - x 4) =
        idhDenom x := by
      rw [idhDenom_def]; ring
    rw [h1, inv_mul_cancel₀ hD]
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne]
    ring
  · simp only [Fin.mk_one, Fin.zero_eta, Fin.isValue, of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, ne_eq, one_ne_zero, not_false_eq_true, Matrix.one_apply_ne]
    ring
  · simp only [Fin.mk_one, Fin.isValue, of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.one_apply_eq]
    have h1 : (x 4 - x 0) * (x 0 - x 4) + (x 0 + x 2 + x 4) * (x 0 + x 1 + x 3 + x 4) =
        idhDenom x := by
      rw [idhDenom_def]; ring
    rw [h1, inv_mul_cancel₀ hD]

/-- General entry formula for the absolute sensitivity matrix $A(x)$ of the IDHKP-IDH network at
$x \in X$. -/
theorem quasiThermostaticAbsSensitivityMatrix_idhBasisU_apply
    {x : Fin 5 → ℝ} (hx : x ∈ concentrationSpace 5) (i j : Fin 5) :
    quasiThermostaticAbsSensitivityMatrix x idhBasisU i j =
      x i *
        (idhV1 i * ((x 0 + x 2 + x 4) * idhV1 j + (x 0 - x 4) * idhV2 j) +
          idhV2 i * ((x 0 - x 4) * idhV1 j + (x 0 + x 1 + x 3 + x 4) * idhV2 j)) /
        idhDenom x := by
  rw [quasiThermostaticAbsSensitivityMatrix_def, gEta_idhBasisU_eq hx]
  have h1 : diagX x * idhBasisU *
      ((idhDenom x)⁻¹ •
        Matrix.of ![![x 0 + x 2 + x 4, x 0 - x 4], ![x 0 - x 4, x 0 + x 1 + x 3 + x 4]]) *
      idhBasisUᵀ =
      (idhDenom x)⁻¹ •
        (diagX x * (idhBasisU *
          Matrix.of ![![x 0 + x 2 + x 4, x 0 - x 4], ![x 0 - x 4, x 0 + x 1 + x 3 + x 4]] *
          idhBasisUᵀ)) := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  rw [h1, Matrix.smul_apply, smul_eq_mul, diagX_def, Matrix.diagonal_mul]
  simp only [Matrix.mul_apply, sum_fin_two, transpose_apply, idhBasisU_apply_zero,
    idhBasisU_apply_one, Fin.isValue, of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    div_eq_inv_mul]
  ring

/-- Explicit formula for the projection $\pi(e_4)$ onto
$T_x \mathcal{V}^{ss} = \mathrm{diag}(x)\mathrm{Ker}[S_{\mathrm{IDH}}^T]$ in terms of $w_1(x)$ and
$w_2(x)$, valid for all $x \in X$. -/
theorem projTangent_idhBasisU_single_three_eq {x : Fin 5 → ℝ} (hx : x ∈ concentrationSpace 5) :
    projTangent x idhBasisU (Pi.single 3 1) =
      ((x 0 + x 2 + x 4) / idhDenom x) • idhW1 x + ((x 0 - x 4) / idhDenom x) • idhW2 x := by
  ext i
  rw [projTangent_def, mulVec, dotProduct, sum_fin_five]
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Fin.isValue,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, idhW1_apply, idhW2_apply]
  have h03 : ((0 : Fin 5) = 3) = False := by decide
  have h13 : ((1 : Fin 5) = 3) = False := by decide
  have h23 : ((2 : Fin 5) = 3) = False := by decide
  have h43 : ((4 : Fin 5) = 3) = False := by decide
  simp only [h03, h13, h23, h43, ite_false, ite_true, zero_add, add_zero,
    quasiThermostaticAbsSensitivityMatrix_idhBasisU_apply hx i 3, idhV1_three, idhV2_three]
  ring

/-- Relation between $\langle w_3(x), w_3(x) \rangle_{1/x}$ and the denominator $D(x)$ when
$x \in X$ and $x_1 \ne x_5$:
$\langle w_3(x), w_3(x) \rangle_{1/x} = \frac{x_1 + x_3 + x_5}{(x_1 - x_5)^2} D(x)$. -/
theorem invXInner_idhW3_self_eq_mul_idhDenom {x : Fin 5 → ℝ}
    (hx : x ∈ concentrationSpace 5) (h04 : x 0 ≠ x 4) :
    invXInner x (idhW3 x) (idhW3 x) =
      (x 0 + x 2 + x 4) / (x 0 - x 4) ^ 2 * idhDenom x := by
  have hsub : x 0 - x 4 ≠ 0 := sub_ne_zero.mpr h04
  rw [invXInner_idhW3_self hx h04, idhLambda_def, idhDenom_def]
  field_simp [hsub]
  ring

/-- When $x \in X$ and $x_1 \ne x_5$, $\langle w_3(x), w_3(x) \rangle_{1/x} > 0$. -/
theorem invXInner_idhW3_self_pos {x : Fin 5 → ℝ}
    (hx : x ∈ concentrationSpace 5) (h04 : x 0 ≠ x 4) :
    0 < invXInner x (idhW3 x) (idhW3 x) := by
  have hsub : x 0 - x 4 ≠ 0 := sub_ne_zero.mpr h04
  have heta := idhEta1_pos hx
  have hD := idhDenom_pos hx
  rw [invXInner_idhW3_self_eq_mul_idhDenom hx h04]
  positivity

/-- Supplementary Section S2 projection formula (line 999): when $x \in X$ and $x_1 \ne x_5$,
$$\pi(e_4) = \frac{\langle e_4, w_2 \rangle_{1/x}}{\langle w_2, w_2 \rangle_{1/x}} w_2 +
  \frac{\langle e_4, w_3 \rangle_{1/x}}{\langle w_3, w_3 \rangle_{1/x}} w_3 =
  \frac{\lambda(x)}{\langle w_3, w_3 \rangle_{1/x}} w_3(x).$$ -/
theorem projTangent_idhBasisU_single_three_eq_smul_idhW3 {x : Fin 5 → ℝ}
    (hx : x ∈ concentrationSpace 5) (h04 : x 0 ≠ x 4) :
    projTangent x idhBasisU (Pi.single 3 1) =
      (idhLambda x / invXInner x (idhW3 x) (idhW3 x)) • idhW3 x := by
  have hsub : x 0 - x 4 ≠ 0 := sub_ne_zero.mpr h04
  have heta : x 0 + x 2 + x 4 ≠ 0 := (idhEta1_pos hx).ne'
  have hD : idhDenom x ≠ 0 := idhDenom_ne_zero hx
  rw [projTangent_idhBasisU_single_three_eq hx, invXInner_idhW3_self_eq_mul_idhDenom hx h04,
    idhW3_def, idhLambda_def]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  field_simp [hsub, heta, hD]
  ring

/-- Orthogonal basis decomposition of $\pi(e_4)$ along $(w_2(x), w_3(x))$ (Supplementary Section
S2, line 999 first equality). -/
theorem projTangent_idhBasisU_single_three_eq_orthogonal_expansion {x : Fin 5 → ℝ}
    (hx : x ∈ concentrationSpace 5) (h04 : x 0 ≠ x 4) :
    projTangent x idhBasisU (Pi.single 3 1) =
      (invXInner x (Pi.single 3 1) (idhW2 x) / invXInner x (idhW2 x) (idhW2 x)) • idhW2 x +
        (invXInner x (Pi.single 3 1) (idhW3 x) / invXInner x (idhW3 x) (idhW3 x)) • idhW3 x := by
  rw [invXInner_single_three_idhW2, zero_div, zero_smul, zero_add,
    invXInner_single_three_idhW3 hx, projTangent_idhBasisU_single_three_eq_smul_idhW3 hx h04]

/-- Boundary case $x_1 = x_5$ (Supplementary Section S2, footnote 5, line 1001): when $x_1 = x_5$,
$\pi(e_4) = \frac{1}{\langle w_1(x), w_1(x) \rangle_{1/x}} w_1(x)$. -/
theorem projTangent_idhBasisU_single_three_eq_smul_idhW1_of_eq {x : Fin 5 → ℝ}
    (hx : x ∈ concentrationSpace 5) (h04 : x 0 = x 4) :
    projTangent x idhBasisU (Pi.single 3 1) =
      (1 / invXInner x (idhW1 x) (idhW1 x)) • idhW1 x := by
  have heta4 : x 4 + x 2 + x 4 ≠ 0 := by
    have h := (idhEta1_pos hx).ne'
    rwa [h04] at h
  rw [projTangent_idhBasisU_single_three_eq hx, invXInner_idhW1_self hx, idhDenom_def, h04,
    sub_self, zero_div, zero_smul, add_zero]
  congr 1
  have hsq : (x 4 + x 2 + x 4) * (x 4 + x 1 + x 3 + x 4) - 0 ^ 2 =
      (x 4 + x 2 + x 4) * (x 4 + x 1 + x 3 + x 4) := by ring
  rw [hsq, div_mul_eq_div_div, div_self heta4]

/-- Closed-form formula for the absolute sensitivity $\alpha_1$ of chemical $X_1 = \mathrm{E}$
(index `0 : Fin 5`) at $x \in X$:
$$\alpha_1(x) = \frac{x_1 (x_2 + x_3 + x_4 + 4 x_5)}{D(x)}.$$ -/
theorem idh_absSensitivity_one_eq {x : Fin 5 → ℝ} (hx : x ∈ concentrationSpace 5) :
    quasiThermostaticAbsSensitivity x idhBasisU 0 =
      x 0 * (x 1 + x 2 + x 3 + 4 * x 4) / idhDenom x := by
  rw [quasiThermostaticAbsSensitivity_def,
    quasiThermostaticAbsSensitivityMatrix_idhBasisU_apply hx 0 0, idhV1_zero, idhV2_zero]
  ring

/-- Closed-form formula for the absolute sensitivity $\alpha_2$ of chemical $X_2 = \mathrm{I_p}$
(index `1 : Fin 5`) at $x \in X$:
$$\alpha_2(x) = \frac{x_2 (x_1 + x_3 + x_5)}{D(x)}.$$ -/
theorem idh_absSensitivity_two_eq {x : Fin 5 → ℝ} (hx : x ∈ concentrationSpace 5) :
    quasiThermostaticAbsSensitivity x idhBasisU 1 =
      x 1 * (x 0 + x 2 + x 4) / idhDenom x := by
  rw [quasiThermostaticAbsSensitivity_def,
    quasiThermostaticAbsSensitivityMatrix_idhBasisU_apply hx 1 1, idhV1_one, idhV2_one]
  ring

/-- Closed-form formula for the absolute sensitivity $\alpha_3$ of chemical $X_3 = \mathrm{EI_p}$
(index `2 : Fin 5`) at $x \in X$:
$$\alpha_3(x) = \frac{x_3 (x_1 + x_2 + x_4 + x_5)}{D(x)}.$$ -/
theorem idh_absSensitivity_three_eq {x : Fin 5 → ℝ} (hx : x ∈ concentrationSpace 5) :
    quasiThermostaticAbsSensitivity x idhBasisU 2 =
      x 2 * (x 0 + x 1 + x 3 + x 4) / idhDenom x := by
  rw [quasiThermostaticAbsSensitivity_def,
    quasiThermostaticAbsSensitivityMatrix_idhBasisU_apply hx 2 2, idhV1_two, idhV2_two]
  ring

/-- Closed-form formula for the absolute sensitivity $\alpha_4$ of chemical $X_4 = \mathrm{I}$
(index `3 : Fin 5`) at $x \in X$ (Supplementary Section S2, line 1005):
$$\alpha_4(x) = \frac{x_4 (x_1 + x_3 + x_5)}{(x_1 + x_3 + x_5)(x_1 + x_2 + x_4 + x_5) -
  (x_5 - x_1)^2}.$$ -/
theorem idh_absSensitivity_four_eq_div_denom {x : Fin 5 → ℝ} (hx : x ∈ concentrationSpace 5) :
    quasiThermostaticAbsSensitivity x idhBasisU 3 =
      x 3 * (x 0 + x 2 + x 4) / idhDenom x := by
  rw [quasiThermostaticAbsSensitivity_def,
    quasiThermostaticAbsSensitivityMatrix_idhBasisU_apply hx 3 3, idhV1_three, idhV2_three]
  ring

/-- Alias for `idh_absSensitivity_four_eq_div_denom` matching the five-species naming pattern. -/
theorem idh_absSensitivity_four_eq {x : Fin 5 → ℝ} (hx : x ∈ concentrationSpace 5) :
    quasiThermostaticAbsSensitivity x idhBasisU 3 =
      x 3 * (x 0 + x 2 + x 4) / idhDenom x :=
  idh_absSensitivity_four_eq_div_denom hx

/-- Closed-form formula for the absolute sensitivity $\alpha_5$ of chemical $X_5 = \mathrm{EI_pI}$
(index `4 : Fin 5`) at $x \in X$:
$$\alpha_5(x) = \frac{x_5 (4 x_1 + x_2 + x_3 + x_4)}{D(x)}.$$ -/
theorem idh_absSensitivity_five_eq {x : Fin 5 → ℝ} (hx : x ∈ concentrationSpace 5) :
    quasiThermostaticAbsSensitivity x idhBasisU 4 =
      x 4 * (4 * x 0 + x 1 + x 2 + x 3) / idhDenom x := by
  rw [quasiThermostaticAbsSensitivity_def,
    quasiThermostaticAbsSensitivityMatrix_idhBasisU_apply hx 4 4, idhV1_four, idhV2_four]
  ring

/-- Geometric formula $\alpha_4 = x_4 \langle e_4, \pi(e_4) \rangle_{1/x} =
\frac{x_4 \lambda^2}{\langle w_3, w_3 \rangle_{1/x}}$ from Supplementary Section S2 (line 1003) when
$x \in X$ and $x_1 \ne x_5$. -/
theorem idh_absSensitivity_four_eq_mul_sq_idhLambda_div {x : Fin 5 → ℝ}
    (hx : x ∈ concentrationSpace 5) (h04 : x 0 ≠ x 4) :
    quasiThermostaticAbsSensitivity x idhBasisU 3 =
      x 3 * (idhLambda x) ^ 2 / invXInner x (idhW3 x) (idhW3 x) := by
  have hsub : x 0 - x 4 ≠ 0 := sub_ne_zero.mpr h04
  have heta : x 0 + x 2 + x 4 ≠ 0 := (idhEta1_pos hx).ne'
  have hD : idhDenom x ≠ 0 := idhDenom_ne_zero hx
  rw [idh_absSensitivity_four_eq_div_denom hx, invXInner_idhW3_self_eq_mul_idhDenom hx h04,
    idhLambda_def]
  field_simp [hsub, heta, hD]

/-- Closed-form formula for $\alpha_4$ in terms of the dimensionless ratio $r(x)$ (Section 5.1,
Eq. (17)):
$$\alpha_4(x) = \frac{1}{1 + r(x)}$$
for every $x \in X = \mathbb{R}^5_{>0}$. -/
theorem idh_absSensitivity_four_eq_inv_one_add_ratio {x : Fin 5 → ℝ}
    (hx : x ∈ concentrationSpace 5) :
    quasiThermostaticAbsSensitivity x idhBasisU 3 = 1 / (1 + idhRatio x) := by
  have h3 : x 3 ≠ 0 := (hx 3).ne'
  have heta : x 0 + x 2 + x 4 ≠ 0 := (idhEta1_pos hx).ne'
  have hprod : x 3 * (x 0 + x 2 + x 4) ≠ 0 := mul_ne_zero h3 heta
  have hD : x 3 * (x 0 + x 2 + x 4) + idhNumeratorR x ≠ 0 := by
    rw [← idhDenom_eq_add_idhNumeratorR]
    exact idhDenom_ne_zero hx
  rw [idh_absSensitivity_four_eq_div_denom hx, idhDenom_eq_add_idhNumeratorR, idhRatio_def]
  field_simp [hprod, hD]

/-- Strict bounds $0 < \alpha_i(x) < 1$ for all five chemical species $i \in \mathrm{Fin}\, 5$ of
the IDHKP-IDH network at any $x \in X = \mathbb{R}^5_{>0}$. -/
theorem idh_absSensitivity_pos_and_lt_one {x : Fin 5 → ℝ}
    (hx : x ∈ concentrationSpace 5) (i : Fin 5) :
    0 < quasiThermostaticAbsSensitivity x idhBasisU i ∧
      quasiThermostaticAbsSensitivity x idhBasisU i < 1 := by
  have h0 := hx 0
  have h1 := hx 1
  have h2 := hx 2
  have h3 := hx 3
  have h4 := hx 4
  have hD := idhDenom_pos hx
  fin_cases i
  · change 0 < quasiThermostaticAbsSensitivity x idhBasisU 0 ∧
        quasiThermostaticAbsSensitivity x idhBasisU 0 < 1
    rw [idh_absSensitivity_one_eq hx]
    refine ⟨by positivity, (div_lt_one hD).mpr ?_⟩
    have hdiff : idhDenom x - x 0 * (x 1 + x 2 + x 3 + 4 * x 4) =
        x 2 * (x 1 + x 3 + x 4) + x 4 * (x 1 + x 3) := by
      rw [idhDenom_def]; ring
    have hpos : 0 < x 2 * (x 1 + x 3 + x 4) + x 4 * (x 1 + x 3) := by positivity
    linarith
  · change 0 < quasiThermostaticAbsSensitivity x idhBasisU 1 ∧
        quasiThermostaticAbsSensitivity x idhBasisU 1 < 1
    rw [idh_absSensitivity_two_eq hx]
    refine ⟨by positivity, (div_lt_one hD).mpr ?_⟩
    have hdiff : idhDenom x - x 1 * (x 0 + x 2 + x 4) =
        x 3 * (x 0 + x 2 + x 4) + x 0 * x 2 + 4 * x 0 * x 4 + x 2 * x 4 := by
      rw [idhDenom_def]; ring
    have hpos : 0 < x 3 * (x 0 + x 2 + x 4) + x 0 * x 2 + 4 * x 0 * x 4 + x 2 * x 4 := by
      positivity
    linarith
  · change 0 < quasiThermostaticAbsSensitivity x idhBasisU 2 ∧
        quasiThermostaticAbsSensitivity x idhBasisU 2 < 1
    rw [idh_absSensitivity_three_eq hx]
    refine ⟨by positivity, (div_lt_one hD).mpr ?_⟩
    have hdiff : idhDenom x - x 2 * (x 0 + x 1 + x 3 + x 4) =
        (x 0 + x 4) * (x 1 + x 3) + 4 * x 0 * x 4 := by
      rw [idhDenom_def]; ring
    have hpos : 0 < (x 0 + x 4) * (x 1 + x 3) + 4 * x 0 * x 4 := by positivity
    linarith
  · change 0 < quasiThermostaticAbsSensitivity x idhBasisU 3 ∧
        quasiThermostaticAbsSensitivity x idhBasisU 3 < 1
    rw [idh_absSensitivity_four_eq hx]
    refine ⟨by positivity, (div_lt_one hD).mpr ?_⟩
    have hdiff : idhDenom x - x 3 * (x 0 + x 2 + x 4) = idhNumeratorR x := by
      rw [idhDenom_eq_add_idhNumeratorR]; ring
    have hpos := idhNumeratorR_pos hx
    linarith
  · change 0 < quasiThermostaticAbsSensitivity x idhBasisU 4 ∧
        quasiThermostaticAbsSensitivity x idhBasisU 4 < 1
    rw [idh_absSensitivity_five_eq hx]
    refine ⟨by positivity, (div_lt_one hD).mpr ?_⟩
    have hdiff : idhDenom x - x 4 * (4 * x 0 + x 1 + x 2 + x 3) =
        x 2 * (x 0 + x 1 + x 3) + x 0 * (x 1 + x 3) := by
      rw [idhDenom_def]; ring
    have hpos : 0 < x 2 * (x 0 + x 1 + x 3) + x 0 * (x 1 + x 3) := by positivity
    linarith

/-- Trace identity for the five species' absolute sensitivities of the IDHKP-IDH network:
$$\sum_{i=1}^5 \alpha_i(x) = 2 = \dim \mathrm{Ker}[S_{\mathrm{IDH}}^T]$$
for every $x \in X = \mathbb{R}^5_{>0}$. -/
theorem idh_sum_absSensitivity_eq_two {x : Fin 5 → ℝ} (hx : x ∈ concentrationSpace 5) :
    (∑ i : Fin 5, quasiThermostaticAbsSensitivity x idhBasisU i) = 2 := by
  have hD : idhDenom x ≠ 0 := idhDenom_ne_zero hx
  rw [sum_fin_five, idh_absSensitivity_one_eq hx, idh_absSensitivity_two_eq hx,
    idh_absSensitivity_three_eq hx, idh_absSensitivity_four_eq hx, idh_absSensitivity_five_eq hx]
  have hsum :
      x 0 * (x 1 + x 2 + x 3 + 4 * x 4) / idhDenom x +
        x 1 * (x 0 + x 2 + x 4) / idhDenom x +
        x 2 * (x 0 + x 1 + x 3 + x 4) / idhDenom x +
        x 3 * (x 0 + x 2 + x 4) / idhDenom x +
        x 4 * (4 * x 0 + x 1 + x 2 + x 3) / idhDenom x =
      (2 * idhDenom x) / idhDenom x := by
    rw [idhDenom_def]
    ring
  rw [hsum, mul_div_cancel_right₀ 2 hD]

/-! ### Section 5.2: Concentration Robustness Regimes for $X_4$ ($\mathrm{I}$) -/

/-- Strict antimonotonicity of $\alpha_4$ as a function of the sensitivity ratio $r$: for
$x, y \in X$, $\alpha_4(y) < \alpha_4(x) \iff r(x) < r(y)$. -/
theorem idh_absSensitivity_four_lt_iff_idhRatio_lt {x y : Fin 5 → ℝ}
    (hx : x ∈ concentrationSpace 5) (hy : y ∈ concentrationSpace 5) :
    quasiThermostaticAbsSensitivity y idhBasisU 3 <
        quasiThermostaticAbsSensitivity x idhBasisU 3 ↔
      idhRatio x < idhRatio y := by
  have hrx : 0 < 1 + idhRatio x := by linarith [idhRatio_pos hx]
  have hry : 0 < 1 + idhRatio y := by linarith [idhRatio_pos hy]
  rw [idh_absSensitivity_four_eq_inv_one_add_ratio hx,
    idh_absSensitivity_four_eq_inv_one_add_ratio hy, one_div_lt_one_div hry hrx]
  exact add_lt_add_iff_left 1

theorem idh_absSensitivity_four_lt_of_idhRatio_lt {x y : Fin 5 → ℝ}
    (hx : x ∈ concentrationSpace 5) (hy : y ∈ concentrationSpace 5)
    (hxy : idhRatio x < idhRatio y) :
    quasiThermostaticAbsSensitivity y idhBasisU 3 <
      quasiThermostaticAbsSensitivity x idhBasisU 3 :=
  (idh_absSensitivity_four_lt_iff_idhRatio_lt hx hy).mpr hxy

/-- Low-sensitivity (approximate concentration robustness) regime for $X_4$ (Section 5.2): for any
threshold $\varepsilon > 0$ and $x \in X$,
$\alpha_4(x) < \varepsilon \iff r(x) > \frac{1}{\varepsilon} - 1$. -/
theorem idh_absSensitivity_four_lt_iff_gt_inv_sub_one {x : Fin 5 → ℝ}
    (hx : x ∈ concentrationSpace 5) {ε : ℝ} (hε : 0 < ε) :
    quasiThermostaticAbsSensitivity x idhBasisU 3 < ε ↔ 1 / ε - 1 < idhRatio x := by
  have hr : 0 < 1 + idhRatio x := by linarith [idhRatio_pos hx]
  rw [idh_absSensitivity_four_eq_inv_one_add_ratio hx, div_lt_iff₀ hr,
    sub_lt_iff_lt_add, div_lt_iff₀ hε]
  constructor <;> intro h <;> linarith

/-- High-sensitivity regime for $X_4$ (Section 5.2): for any $\varepsilon \in (0, 1)$ and
$x \in X$, $\alpha_4(x) > 1 - \varepsilon \iff r(x) < \frac{\varepsilon}{1 - \varepsilon}$. -/
theorem idh_one_sub_lt_absSensitivity_four_iff_idhRatio_lt {x : Fin 5 → ℝ}
    (hx : x ∈ concentrationSpace 5) {ε : ℝ} (hε1 : ε < 1) :
    1 - ε < quasiThermostaticAbsSensitivity x idhBasisU 3 ↔
      idhRatio x < ε / (1 - ε) := by
  have hr : 0 < 1 + idhRatio x := by linarith [idhRatio_pos hx]
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
  rw [idh_absSensitivity_four_eq_inv_one_add_ratio hx, lt_div_iff₀ hr, lt_div_iff₀ h1ε]
  constructor <;> intro h <;> linarith

/-! ### Section 5.1 & Section S3: Reversible Mass-Action Kinetics and Complex Balancing -/

/-- The reversible mass-action reaction flux vector $j(x) = (j_1(x), j_2(x), j_3(x), j_4(x))^T$ of
the IDHKP-IDH network with forward rate constants $k^+ \in \mathbb{R}^4$ and reverse rate constants
$k^- \in \mathbb{R}^4$:
* $j_1(x) = k^+_1 x_1 x_2 - k^-_1 x_3$
* $j_2(x) = k^+_2 x_3 - k^-_2 x_1 x_4$
* $j_3(x) = k^+_3 x_3 x_4 - k^-_3 x_5$
* $j_4(x) = k^+_4 x_5 - k^-_4 x_3 x_2$. -/
def idhMassActionFlux (kPlus kMinus : Fin 4 → ℝ) (x : Fin 5 → ℝ) : Fin 4 → ℝ :=
  ![kPlus 0 * x 0 * x 1 - kMinus 0 * x 2,
    kPlus 1 * x 2 - kMinus 1 * x 0 * x 3,
    kPlus 2 * x 2 * x 3 - kMinus 2 * x 4,
    kPlus 3 * x 4 - kMinus 3 * x 2 * x 1]

theorem idhMassActionFlux_def (kPlus kMinus : Fin 4 → ℝ) (x : Fin 5 → ℝ) :
    idhMassActionFlux kPlus kMinus x =
      ![kPlus 0 * x 0 * x 1 - kMinus 0 * x 2,
        kPlus 1 * x 2 - kMinus 1 * x 0 * x 3,
        kPlus 2 * x 2 * x 3 - kMinus 2 * x 4,
        kPlus 3 * x 4 - kMinus 3 * x 2 * x 1] := by rfl

@[simp] theorem idhMassActionFlux_zero (kPlus kMinus : Fin 4 → ℝ) (x : Fin 5 → ℝ) :
    idhMassActionFlux kPlus kMinus x 0 = kPlus 0 * x 0 * x 1 - kMinus 0 * x 2 := by rfl

@[simp] theorem idhMassActionFlux_one (kPlus kMinus : Fin 4 → ℝ) (x : Fin 5 → ℝ) :
    idhMassActionFlux kPlus kMinus x 1 = kPlus 1 * x 2 - kMinus 1 * x 0 * x 3 := by rfl

@[simp] theorem idhMassActionFlux_two (kPlus kMinus : Fin 4 → ℝ) (x : Fin 5 → ℝ) :
    idhMassActionFlux kPlus kMinus x 2 = kPlus 2 * x 2 * x 3 - kMinus 2 * x 4 := by rfl

@[simp] theorem idhMassActionFlux_three (kPlus kMinus : Fin 4 → ℝ) (x : Fin 5 → ℝ) :
    idhMassActionFlux kPlus kMinus x 3 = kPlus 3 * x 4 - kMinus 3 * x 2 * x 1 := by rfl

/-- The complex-balancing rate-constant cycle condition
$$k^+_1 k^+_2 k^+_3 k^+_4 = k^-_1 k^-_2 k^-_3 k^-_4$$
for the IDHKP-IDH network (Section 5.1, footnote 4, and Supplementary Section S3, Eq. (S4)). -/
def idhComplexBalanceCondition (kPlus kMinus : Fin 4 → ℝ) : Prop :=
  kPlus 0 * kPlus 1 * kPlus 2 * kPlus 3 = kMinus 0 * kMinus 1 * kMinus 2 * kMinus 3

theorem idhComplexBalanceCondition_def (kPlus kMinus : Fin 4 → ℝ) :
    idhComplexBalanceCondition kPlus kMinus ↔
      kPlus 0 * kPlus 1 * kPlus 2 * kPlus 3 = kMinus 0 * kMinus 1 * kMinus 2 * kMinus 3 := by rfl

/-- Any detailed/complex-balanced steady state $x \in X$ ($j(x) = 0$) lies in the deterministic
steady state manifold $\mathcal{V}^{ss} = \{x \in X \mid S_{\mathrm{IDH}} j(x) = 0\}$. -/
theorem mem_steadyStateManifold_of_idhMassActionFlux_eq_zero
    {kPlus kMinus : Fin 4 → ℝ} {x : Fin 5 → ℝ}
    (hx : x ∈ concentrationSpace 5) (hj : idhMassActionFlux kPlus kMinus x = 0) :
    x ∈ steadyStateManifold idhStoichMatrix (idhMassActionFlux kPlus kMinus) :=
  ⟨hx, by rw [hj, mulVec_zero]⟩

/-- If $x \in X = \mathbb{R}^5_{>0}$ is a detailed/complex-balanced steady state
($j_1(x) = j_2(x) = j_3(x) = j_4(x) = 0$), then the rate constants satisfy the cycle condition
$k^+_1 k^+_2 k^+_3 k^+_4 = k^-_1 k^-_2 k^-_3 k^-_4$. -/
theorem idhComplexBalanceCondition_of_flux_eq_zero
    {kPlus kMinus : Fin 4 → ℝ} {x : Fin 5 → ℝ}
    (hx : x ∈ concentrationSpace 5) (hj : idhMassActionFlux kPlus kMinus x = 0) :
    idhComplexBalanceCondition kPlus kMinus := by
  have hj0 : kPlus 0 * x 0 * x 1 = kMinus 0 * x 2 :=
    sub_eq_zero.mp (congr_fun hj 0)
  have hj1 : kPlus 1 * x 2 = kMinus 1 * x 0 * x 3 :=
    sub_eq_zero.mp (congr_fun hj 1)
  have hj2 : kPlus 2 * x 2 * x 3 = kMinus 2 * x 4 :=
    sub_eq_zero.mp (congr_fun hj 2)
  have hj3 : kPlus 3 * x 4 = kMinus 3 * x 2 * x 1 :=
    sub_eq_zero.mp (congr_fun hj 3)
  have hprod_pos : 0 < x 0 * x 1 * (x 2) ^ 2 * x 3 * x 4 := by
    have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3; have h4 := hx 4
    positivity
  have hmul :
      (kPlus 0 * kPlus 1 * kPlus 2 * kPlus 3) * (x 0 * x 1 * (x 2) ^ 2 * x 3 * x 4) =
        (kMinus 0 * kMinus 1 * kMinus 2 * kMinus 3) * (x 0 * x 1 * (x 2) ^ 2 * x 3 * x 4) := by
    calc
      (kPlus 0 * kPlus 1 * kPlus 2 * kPlus 3) * (x 0 * x 1 * (x 2) ^ 2 * x 3 * x 4) =
          (kPlus 0 * x 0 * x 1) * (kPlus 1 * x 2) * (kPlus 2 * x 2 * x 3) * (kPlus 3 * x 4) := by
        ring
      _ = (kMinus 0 * x 2) * (kMinus 1 * x 0 * x 3) * (kMinus 2 * x 4) *
            (kMinus 3 * x 2 * x 1) := by
        rw [hj0, hj1, hj2, hj3]
      _ = (kMinus 0 * kMinus 1 * kMinus 2 * kMinus 3) *
            (x 0 * x 1 * (x 2) ^ 2 * x 3 * x 4) := by
        ring
  exact mul_right_cancel₀ hprod_pos.ne' hmul

/-- Under the Supplementary Section S3 parameter specialization
$k^+_1 = k^+_2 = k^+_3 = k^+_4 = 1$ and $k^-_2 = k^-_4 = \epsilon$ (lines 1021–1027), the
complex-balancing cycle condition is equivalent to $\epsilon^2 k^-_1 k^-_3 = 1$. -/
theorem idhComplexBalanceCondition_unit_forward_iff (ε kMinus1 kMinus3 : ℝ) :
    idhComplexBalanceCondition (fun _ ↦ 1) ![kMinus1, ε, kMinus3, ε] ↔
      ε ^ 2 * kMinus1 * kMinus3 = 1 := by
  rw [idhComplexBalanceCondition_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  constructor <;> intro h <;> linarith

/-- Equivalence between equilibrium flux vanishing $j(y) = 0$ and membership in the
quasi-thermostatic steady state manifold `quasiThermostaticManifold idhStoichMatrix x` whenever
$x \in X$ is a reference equilibrium state ($j(x) = 0$) with positive rate constants. -/
theorem idhMassActionFlux_eq_zero_iff_mem_quasiThermostaticManifold
    {kPlus kMinus : Fin 4 → ℝ} (hkPlus : ∀ m, 0 < kPlus m)
    {x y : Fin 5 → ℝ} (hx : x ∈ concentrationSpace 5) (hy : y ∈ concentrationSpace 5)
    (hjx : idhMassActionFlux kPlus kMinus x = 0) :
    idhMassActionFlux kPlus kMinus y = 0 ↔
      y ∈ quasiThermostaticManifold idhStoichMatrix x := by
  have hx0 := hx 0; have hx1 := hx 1; have hx2 := hx 2; have hx3 := hx 3; have hx4 := hx 4
  have hy0 := hy 0; have hy1 := hy 1; have hy2 := hy 2; have hy3 := hy 3; have hy4 := hy 4
  have hk0 : kMinus 0 = kPlus 0 * x 0 * x 1 / x 2 :=
    (eq_div_iff hx2.ne').mpr (sub_eq_zero.mp (congr_fun hjx 0)).symm
  have hk1 : kMinus 1 = kPlus 1 * x 2 / (x 0 * x 3) := by
    have h := sub_eq_zero.mp (congr_fun hjx 1)
    rw [eq_div_iff (mul_pos hx0 hx3).ne']; linarith
  have hk2 : kMinus 2 = kPlus 2 * x 2 * x 3 / x 4 :=
    (eq_div_iff hx4.ne').mpr (sub_eq_zero.mp (congr_fun hjx 2)).symm
  have hk3 : kMinus 3 = kPlus 3 * x 4 / (x 2 * x 1) := by
    have h := sub_eq_zero.mp (congr_fun hjx 3)
    rw [eq_div_iff (mul_pos hx2 hx1).ne']; linarith
  have hiff0 : idhMassActionFlux kPlus kMinus y 0 = 0 ↔
      (idhStoichMatrixᵀ.mulVec (vecLog y - vecLog x)) 0 = 0 := by
    rw [idhMassActionFlux_zero, hk0, sub_eq_zero]
    simp only [mulVec, dotProduct, sum_fin_five, transpose_apply, idhStoichMatrix, of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, vecLog_apply]
    have hlog : -1 * (Real.log (y 0) - Real.log (x 0)) + -1 * (Real.log (y 1) - Real.log (x 1)) +
        1 * (Real.log (y 2) - Real.log (x 2)) + 0 * (Real.log (y 3) - Real.log (x 3)) +
        0 * (Real.log (y 4) - Real.log (x 4)) =
        Real.log (x 0 * x 1 * y 2) - Real.log (y 0 * y 1 * x 2) := by
      rw [Real.log_mul (mul_pos hx0 hx1).ne' hy2.ne', Real.log_mul hx0.ne' hx1.ne',
        Real.log_mul (mul_pos hy0 hy1).ne' hx2.ne', Real.log_mul hy0.ne' hy1.ne']
      ring
    rw [hlog, log_sub_log_eq_zero_iff (by positivity) (by positivity),
      div_mul_eq_mul_div, eq_div_iff hx2.ne']
    exact ⟨fun h ↦ mul_left_cancel₀ (hkPlus 0).ne' (by linear_combination -h),
      fun h ↦ by linear_combination -kPlus 0 * h⟩
  have hiff1 : idhMassActionFlux kPlus kMinus y 1 = 0 ↔
      (idhStoichMatrixᵀ.mulVec (vecLog y - vecLog x)) 1 = 0 := by
    rw [idhMassActionFlux_one, hk1, sub_eq_zero]
    simp only [mulVec, dotProduct, sum_fin_five, transpose_apply, idhStoichMatrix, of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, vecLog_apply]
    have hlog : 1 * (Real.log (y 0) - Real.log (x 0)) + 0 * (Real.log (y 1) - Real.log (x 1)) +
        -1 * (Real.log (y 2) - Real.log (x 2)) + 1 * (Real.log (y 3) - Real.log (x 3)) +
        0 * (Real.log (y 4) - Real.log (x 4)) =
        Real.log (y 0 * y 3 * x 2) - Real.log (x 0 * x 3 * y 2) := by
      rw [Real.log_mul (mul_pos hy0 hy3).ne' hx2.ne', Real.log_mul hy0.ne' hy3.ne',
        Real.log_mul (mul_pos hx0 hx3).ne' hy2.ne', Real.log_mul hx0.ne' hx3.ne']
      ring
    have hdiv : kPlus 1 * x 2 / (x 0 * x 3) * y 0 * y 3 =
        kPlus 1 * x 2 * y 0 * y 3 / (x 0 * x 3) := by ring
    rw [hlog, log_sub_log_eq_zero_iff (by positivity) (by positivity), hdiv,
      eq_div_iff (mul_pos hx0 hx3).ne']
    exact ⟨fun h ↦ mul_left_cancel₀ (hkPlus 1).ne' (by linear_combination -h),
      fun h ↦ by linear_combination -kPlus 1 * h⟩
  have hiff2 : idhMassActionFlux kPlus kMinus y 2 = 0 ↔
      (idhStoichMatrixᵀ.mulVec (vecLog y - vecLog x)) 2 = 0 := by
    rw [idhMassActionFlux_two, hk2, sub_eq_zero]
    simp only [mulVec, dotProduct, sum_fin_five, transpose_apply, idhStoichMatrix, of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, vecLog_apply]
    have hlog : 0 * (Real.log (y 0) - Real.log (x 0)) + 0 * (Real.log (y 1) - Real.log (x 1)) +
        -1 * (Real.log (y 2) - Real.log (x 2)) + -1 * (Real.log (y 3) - Real.log (x 3)) +
        1 * (Real.log (y 4) - Real.log (x 4)) =
        Real.log (x 2 * x 3 * y 4) - Real.log (y 2 * y 3 * x 4) := by
      rw [Real.log_mul (mul_pos hx2 hx3).ne' hy4.ne', Real.log_mul hx2.ne' hx3.ne',
        Real.log_mul (mul_pos hy2 hy3).ne' hx4.ne', Real.log_mul hy2.ne' hy3.ne']
      ring
    rw [hlog, log_sub_log_eq_zero_iff (by positivity) (by positivity),
      div_mul_eq_mul_div, eq_div_iff hx4.ne']
    exact ⟨fun h ↦ mul_left_cancel₀ (hkPlus 2).ne' (by linear_combination -h),
      fun h ↦ by linear_combination -kPlus 2 * h⟩
  have hiff3 : idhMassActionFlux kPlus kMinus y 3 = 0 ↔
      (idhStoichMatrixᵀ.mulVec (vecLog y - vecLog x)) 3 = 0 := by
    rw [idhMassActionFlux_three, hk3, sub_eq_zero]
    simp only [mulVec, dotProduct, sum_fin_five, transpose_apply, idhStoichMatrix, of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, vecLog_apply]
    have hlog : 0 * (Real.log (y 0) - Real.log (x 0)) + 1 * (Real.log (y 1) - Real.log (x 1)) +
        1 * (Real.log (y 2) - Real.log (x 2)) + 0 * (Real.log (y 3) - Real.log (x 3)) +
        -1 * (Real.log (y 4) - Real.log (x 4)) =
        Real.log (y 1 * y 2 * x 4) - Real.log (x 1 * x 2 * y 4) := by
      rw [Real.log_mul (mul_pos hy1 hy2).ne' hx4.ne', Real.log_mul hy1.ne' hy2.ne',
        Real.log_mul (mul_pos hx1 hx2).ne' hy4.ne', Real.log_mul hx1.ne' hx2.ne']
      ring
    have hdiv : kPlus 3 * x 4 / (x 2 * x 1) * y 2 * y 1 =
        kPlus 3 * x 4 * y 2 * y 1 / (x 2 * x 1) := by ring
    rw [hlog, log_sub_log_eq_zero_iff (by positivity) (by positivity), hdiv,
      eq_div_iff (mul_pos hx2 hx1).ne']
    exact ⟨fun h ↦ mul_left_cancel₀ (hkPlus 3).ne' (by linear_combination -h),
      fun h ↦ by linear_combination -kPlus 3 * h⟩
  rw [mem_quasiThermostaticManifold_iff, and_iff_right hy, mem_kerST_iff]
  constructor
  · intro hjy; ext m; fin_cases m
    · exact hiff0.mp (congr_fun hjy 0)
    · exact hiff1.mp (congr_fun hjy 1)
    · exact hiff2.mp (congr_fun hjy 2)
    · exact hiff3.mp (congr_fun hjy 3)
  · intro hker; ext m; fin_cases m
    · exact hiff0.mpr (congr_fun hker 0)
    · exact hiff1.mpr (congr_fun hker 1)
    · exact hiff2.mpr (congr_fun hker 2)
    · exact hiff3.mpr (congr_fun hker 3)

/-- Any point $x \in X = \mathbb{R}^5_{>0}$ can be realized as a complex-balanced steady state of
the IDHKP-IDH network by a suitable choice of positive kinetic rate constants $k^+, k^-$, and for
those rate constants the positive equilibrium locus $\{y \in X \mid j(y) = 0\}$ is precisely
`quasiThermostaticManifold idhStoichMatrix x` (Section 5.1, line 752). -/
theorem exists_positive_rates_complexBalanced_at {x : Fin 5 → ℝ}
    (hx : x ∈ concentrationSpace 5) :
    ∃ kPlus kMinus : Fin 4 → ℝ,
      (∀ m, 0 < kPlus m ∧ 0 < kMinus m) ∧
      idhComplexBalanceCondition kPlus kMinus ∧
      idhMassActionFlux kPlus kMinus x = 0 ∧
      {y ∈ concentrationSpace 5 | idhMassActionFlux kPlus kMinus y = 0} =
        quasiThermostaticManifold idhStoichMatrix x := by
  have hx0 := hx 0; have hx1 := hx 1; have hx2 := hx 2; have hx3 := hx 3; have hx4 := hx 4
  let kPlus : Fin 4 → ℝ := fun _ ↦ 1
  let kMinus : Fin 4 → ℝ :=
    ![x 0 * x 1 / x 2, x 2 / (x 0 * x 3), x 2 * x 3 / x 4, x 4 / (x 2 * x 1)]
  have hkPos : ∀ m, 0 < kPlus m ∧ 0 < kMinus m := by
    intro m
    fin_cases m <;> refine ⟨zero_lt_one, ?_⟩ <;> dsimp [kMinus] <;> positivity
  have hjx : idhMassActionFlux kPlus kMinus x = 0 := by
    ext m
    fin_cases m <;> dsimp [idhMassActionFlux, kPlus, kMinus]
    · rw [one_mul, div_mul_cancel₀ _ hx2.ne', sub_self]
    · have h : x 2 / (x 0 * x 3) * x 0 * x 3 = x 2 / (x 0 * x 3) * (x 0 * x 3) := by ring
      rw [one_mul, h, div_mul_cancel₀ _ (mul_pos hx0 hx3).ne', sub_self]
    · rw [one_mul, div_mul_cancel₀ _ hx4.ne', sub_self]
    · have h : x 4 / (x 2 * x 1) * x 2 * x 1 = x 4 / (x 2 * x 1) * (x 2 * x 1) := by ring
      rw [one_mul, h, div_mul_cancel₀ _ (mul_pos hx2 hx1).ne', sub_self]
  refine ⟨kPlus, kMinus, hkPos, idhComplexBalanceCondition_of_flux_eq_zero hx hjx, hjx, ?_⟩
  ext y
  constructor
  · rintro ⟨hy, hjy⟩
    exact (idhMassActionFlux_eq_zero_iff_mem_quasiThermostaticManifold
      (fun m ↦ (hkPos m).1) hx hy hjx).mp hjy
  · intro hy
    refine ⟨hy.1, (idhMassActionFlux_eq_zero_iff_mem_quasiThermostaticManifold
      (fun m ↦ (hkPos m).1) hx hy.1 hjx).mpr hy⟩

/-! ### Section 5.3 & Section S3.2: Pointwise Asymmetry vs Distributional Symmetry -/

/-- A concrete positive concentration vector $x = (1, 2, 1, 3, 4)^T \in \mathbb{R}^5_{>0}$ on which
$\alpha_2(x) \ne \alpha_4(x)$ and $\alpha_1(x) \ne \alpha_5(x)$. -/
def idhSampleConcentration : Fin 5 → ℝ := ![1, 2, 1, 3, 4]

theorem idhSampleConcentration_def :
    idhSampleConcentration = ![1, 2, 1, 3, 4] := by rfl

theorem idhSampleConcentration_mem_concentrationSpace :
    idhSampleConcentration ∈ concentrationSpace 5 := by
  intro i
  fin_cases i <;> simp [idhSampleConcentration]

/-- At the fixed concentration vector $x = (1, 2, 1, 3, 4)^T \in X$, neither
$\alpha_2(x) = \alpha_4(x)$ nor $\alpha_1(x) = \alpha_5(x)$ holds (Section 5.3, line 777 &
Supplementary Section S3.2, line 1090). -/
theorem idhSampleConcentration_absSensitivity_ne :
    quasiThermostaticAbsSensitivity idhSampleConcentration idhBasisU 1 ≠
      quasiThermostaticAbsSensitivity idhSampleConcentration idhBasisU 3 ∧
    quasiThermostaticAbsSensitivity idhSampleConcentration idhBasisU 0 ≠
      quasiThermostaticAbsSensitivity idhSampleConcentration idhBasisU 4 := by
  have hx := idhSampleConcentration_mem_concentrationSpace
  have hD : idhDenom idhSampleConcentration = 51 := by
    simp [idhDenom_def, idhSampleConcentration]; norm_num
  constructor
  · rw [idh_absSensitivity_two_eq hx, idh_absSensitivity_four_eq hx, hD]
    simp [idhSampleConcentration]; norm_num
  · rw [idh_absSensitivity_one_eq hx, idh_absSensitivity_five_eq hx, hD]
    simp [idhSampleConcentration]; norm_num

/-- Pointwise asymmetry of the IDHKP-IDH absolute sensitivities: there exists a positive
concentration vector $x \in X$ at which $\alpha_2(x) \ne \alpha_4(x)$ and
$\alpha_1(x) \ne \alpha_5(x)$. -/
theorem exists_concentrationSpace_absSensitivity_ne :
    ∃ x ∈ concentrationSpace 5,
      quasiThermostaticAbsSensitivity x idhBasisU 1 ≠
        quasiThermostaticAbsSensitivity x idhBasisU 3 ∧
      quasiThermostaticAbsSensitivity x idhBasisU 0 ≠
        quasiThermostaticAbsSensitivity x idhBasisU 4 :=
  ⟨idhSampleConcentration, idhSampleConcentration_mem_concentrationSpace,
    idhSampleConcentration_absSensitivity_ne⟩

/-- Order-reversing species permutation $X_1 \leftrightarrow X_5$, $X_2 \leftrightarrow X_4$,
$X_3 \mapsto X_3$ (`Fin.rev`) preserves the positive concentration space $X = \mathbb{R}^5_{>0}$. -/
theorem comp_rev_mem_concentrationSpace {x : Fin 5 → ℝ} (hx : x ∈ concentrationSpace 5) :
    (x ∘ Fin.rev) ∈ concentrationSpace 5 :=
  fun i ↦ hx (Fin.rev i)

private lemma comp_rev_eq_vec (x : Fin 5 → ℝ) :
    x ∘ Fin.rev = ![x 4, x 3, x 2, x 1, x 0] := by
  ext i; fin_cases i <;> rfl

/-- Under the species order-reversal involution `Fin.rev` ($X_1 \leftrightarrow X_5,
X_2 \leftrightarrow X_4, X_3 \mapsto X_3$), the Fisher inverse matrix
$U^T \mathrm{diag}(x) U$ transforms by conjugation with the sign-flip matrix
$\mathrm{diag}(-1, 1)$ (negating the off-diagonal cross-term while preserving both diagonal
entries). -/
theorem fisherInverseMatrix_idhBasisU_comp_rev (x : Fin 5 → ℝ) :
    fisherInverseMatrix (x ∘ Fin.rev) idhBasisU =
      Matrix.diagonal ![-1, 1] * fisherInverseMatrix x idhBasisU * Matrix.diagonal ![-1, 1] := by
  rw [comp_rev_eq_vec, fisherInverseMatrix_idhBasisU_eq, fisherInverseMatrix_idhBasisU_eq]
  ext k l
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  fin_cases k <;> fin_cases l <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] <;>
    ring

/-- The denominator polynomial $D(x)$ is invariant under the species order-reversal involution
`Fin.rev`: $D(x_5, x_4, x_3, x_2, x_1) = D(x_1, x_2, x_3, x_4, x_5)$. -/
@[simp] theorem idhDenom_comp_rev (x : Fin 5 → ℝ) :
    idhDenom (x ∘ Fin.rev) = idhDenom x := by
  rw [comp_rev_eq_vec, idhDenom_def, idhDenom_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Exact coordinate-involution symmetry of the IDHKP-IDH absolute sensitivities under the species
order-reversal involution `Fin.rev` ($X_1 \leftrightarrow X_5, X_2 \leftrightarrow X_4,
X_3 \mapsto X_3$), explaining why $(\alpha_1, \alpha_5)$ and $(\alpha_2, \alpha_4)$ have identical
marginal distributions under any permutation-invariant distribution on $X = \mathbb{R}^5_{>0}$
(Section 5.3, Figure 1 and Table 1, lines 771–779):
$$\alpha_i(x_5, x_4, x_3, x_2, x_1) = \alpha_{6-i}(x_1, x_2, x_3, x_4, x_5).$$ -/
theorem idh_absSensitivity_comp_rev {x : Fin 5 → ℝ} (hx : x ∈ concentrationSpace 5) (i : Fin 5) :
    quasiThermostaticAbsSensitivity (x ∘ Fin.rev) idhBasisU i =
      quasiThermostaticAbsSensitivity x idhBasisU (Fin.rev i) := by
  have hx' : (x ∘ Fin.rev) ∈ concentrationSpace 5 := comp_rev_mem_concentrationSpace hx
  fin_cases i
  · change quasiThermostaticAbsSensitivity (x ∘ Fin.rev) idhBasisU 0 =
        quasiThermostaticAbsSensitivity x idhBasisU 4
    rw [idh_absSensitivity_one_eq hx', idh_absSensitivity_five_eq hx, idhDenom_comp_rev,
      comp_rev_eq_vec]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  · change quasiThermostaticAbsSensitivity (x ∘ Fin.rev) idhBasisU 1 =
        quasiThermostaticAbsSensitivity x idhBasisU 3
    rw [idh_absSensitivity_two_eq hx', idh_absSensitivity_four_eq hx, idhDenom_comp_rev,
      comp_rev_eq_vec]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  · change quasiThermostaticAbsSensitivity (x ∘ Fin.rev) idhBasisU 2 =
        quasiThermostaticAbsSensitivity x idhBasisU 2
    rw [idh_absSensitivity_three_eq hx', idh_absSensitivity_three_eq hx, idhDenom_comp_rev,
      comp_rev_eq_vec]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  · change quasiThermostaticAbsSensitivity (x ∘ Fin.rev) idhBasisU 3 =
        quasiThermostaticAbsSensitivity x idhBasisU 1
    rw [idh_absSensitivity_four_eq hx', idh_absSensitivity_two_eq hx, idhDenom_comp_rev,
      comp_rev_eq_vec]
    simp only [Matrix.cons_val_zero, Matrix.cons_val]; ring
  · change quasiThermostaticAbsSensitivity (x ∘ Fin.rev) idhBasisU 4 =
        quasiThermostaticAbsSensitivity x idhBasisU 0
    rw [idh_absSensitivity_five_eq hx', idh_absSensitivity_one_eq hx, idhDenom_comp_rev,
      comp_rev_eq_vec]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

/-- Explicit component corollaries of the species order-reversal symmetry `Fin.rev`:
$\alpha_1(x \circ \mathrm{rev}) = \alpha_5(x)$,
$\alpha_5(x \circ \mathrm{rev}) = \alpha_1(x)$,
$\alpha_2(x \circ \mathrm{rev}) = \alpha_4(x)$,
$\alpha_4(x \circ \mathrm{rev}) = \alpha_2(x)$, and
$\alpha_3(x \circ \mathrm{rev}) = \alpha_3(x)$. -/
theorem idh_absSensitivity_one_comp_rev {x : Fin 5 → ℝ} (hx : x ∈ concentrationSpace 5) :
    quasiThermostaticAbsSensitivity (x ∘ Fin.rev) idhBasisU 0 =
      quasiThermostaticAbsSensitivity x idhBasisU 4 :=
  idh_absSensitivity_comp_rev hx 0

theorem idh_absSensitivity_five_comp_rev {x : Fin 5 → ℝ} (hx : x ∈ concentrationSpace 5) :
    quasiThermostaticAbsSensitivity (x ∘ Fin.rev) idhBasisU 4 =
      quasiThermostaticAbsSensitivity x idhBasisU 0 :=
  idh_absSensitivity_comp_rev hx 4

theorem idh_absSensitivity_two_comp_rev {x : Fin 5 → ℝ} (hx : x ∈ concentrationSpace 5) :
    quasiThermostaticAbsSensitivity (x ∘ Fin.rev) idhBasisU 1 =
      quasiThermostaticAbsSensitivity x idhBasisU 3 :=
  idh_absSensitivity_comp_rev hx 1

theorem idh_absSensitivity_four_comp_rev {x : Fin 5 → ℝ} (hx : x ∈ concentrationSpace 5) :
    quasiThermostaticAbsSensitivity (x ∘ Fin.rev) idhBasisU 3 =
      quasiThermostaticAbsSensitivity x idhBasisU 1 :=
  idh_absSensitivity_comp_rev hx 3

theorem idh_absSensitivity_three_comp_rev {x : Fin 5 → ℝ} (hx : x ∈ concentrationSpace 5) :
    quasiThermostaticAbsSensitivity (x ∘ Fin.rev) idhBasisU 2 =
      quasiThermostaticAbsSensitivity x idhBasisU 2 :=
  idh_absSensitivity_comp_rev hx 2

/-- Pure $(X_2 \leftrightarrow X_4)$ transposition symmetry: swapping only the concentrations
$x_2 \leftrightarrow x_4$ (indices `1` and `3 : Fin 5`) leaves $D(x)$ invariant and swaps $\alpha_2$
and $\alpha_4$ while leaving $\alpha_1, \alpha_3, \alpha_5$ unchanged. -/
@[simp] theorem idhDenom_comp_swap_one_three (x : Fin 5 → ℝ) :
    idhDenom (x ∘ Equiv.swap (1 : Fin 5) 3) = idhDenom x := by
  have h0 : Equiv.swap (1 : Fin 5) 3 0 = 0 := by decide
  have h1 : Equiv.swap (1 : Fin 5) 3 1 = 3 := by decide
  have h2 : Equiv.swap (1 : Fin 5) 3 2 = 2 := by decide
  have h3 : Equiv.swap (1 : Fin 5) 3 3 = 1 := by decide
  have h4 : Equiv.swap (1 : Fin 5) 3 4 = 4 := by decide
  simp only [idhDenom_def, Function.comp_apply, h0, h1, h2, h3, h4]
  ring

theorem idh_absSensitivity_comp_swap_one_three {x : Fin 5 → ℝ}
    (hx : x ∈ concentrationSpace 5) (i : Fin 5) :
    quasiThermostaticAbsSensitivity (x ∘ Equiv.swap (1 : Fin 5) 3) idhBasisU i =
      quasiThermostaticAbsSensitivity x idhBasisU (Equiv.swap (1 : Fin 5) 3 i) := by
  have hx' : (x ∘ Equiv.swap (1 : Fin 5) 3) ∈ concentrationSpace 5 :=
    fun j ↦ hx (Equiv.swap (1 : Fin 5) 3 j)
  have h0 : Equiv.swap (1 : Fin 5) 3 0 = 0 := by decide
  have h1 : Equiv.swap (1 : Fin 5) 3 1 = 3 := by decide
  have h2 : Equiv.swap (1 : Fin 5) 3 2 = 2 := by decide
  have h3 : Equiv.swap (1 : Fin 5) 3 3 = 1 := by decide
  have h4 : Equiv.swap (1 : Fin 5) 3 4 = 4 := by decide
  fin_cases i
  · change quasiThermostaticAbsSensitivity (x ∘ Equiv.swap (1 : Fin 5) 3) idhBasisU 0 =
        quasiThermostaticAbsSensitivity x idhBasisU 0
    rw [idh_absSensitivity_one_eq hx', idh_absSensitivity_one_eq hx,
      idhDenom_comp_swap_one_three]
    simp only [Function.comp_apply, h0, h1, h2, h3, h4]; ring
  · change quasiThermostaticAbsSensitivity (x ∘ Equiv.swap (1 : Fin 5) 3) idhBasisU 1 =
        quasiThermostaticAbsSensitivity x idhBasisU 3
    rw [idh_absSensitivity_two_eq hx', idh_absSensitivity_four_eq hx,
      idhDenom_comp_swap_one_three]
    simp only [Function.comp_apply, h0, h1, h2, h4]
  · change quasiThermostaticAbsSensitivity (x ∘ Equiv.swap (1 : Fin 5) 3) idhBasisU 2 =
        quasiThermostaticAbsSensitivity x idhBasisU 2
    rw [idh_absSensitivity_three_eq hx', idh_absSensitivity_three_eq hx,
      idhDenom_comp_swap_one_three]
    simp only [Function.comp_apply, h0, h1, h2, h3, h4]; ring
  · change quasiThermostaticAbsSensitivity (x ∘ Equiv.swap (1 : Fin 5) 3) idhBasisU 3 =
        quasiThermostaticAbsSensitivity x idhBasisU 1
    rw [idh_absSensitivity_four_eq hx', idh_absSensitivity_two_eq hx,
      idhDenom_comp_swap_one_three]
    simp only [Function.comp_apply, h0, h2, h3, h4]
  · change quasiThermostaticAbsSensitivity (x ∘ Equiv.swap (1 : Fin 5) 3) idhBasisU 4 =
        quasiThermostaticAbsSensitivity x idhBasisU 4
    rw [idh_absSensitivity_five_eq hx', idh_absSensitivity_five_eq hx,
      idhDenom_comp_swap_one_three]
    simp only [Function.comp_apply, h0, h1, h2, h3, h4]; ring

/-- Concentration-normalized proportionality between $\alpha_2(x)$ and $\alpha_4(x)$: for all
$x \in X$, $\frac{\alpha_2(x)}{x_2} = \frac{\alpha_4(x)}{x_4} = \frac{x_1 + x_3 + x_5}{D(x)}$. -/
theorem idh_absSensitivity_two_div_eq_four_div {x : Fin 5 → ℝ}
    (hx : x ∈ concentrationSpace 5) :
    quasiThermostaticAbsSensitivity x idhBasisU 1 / x 1 =
      quasiThermostaticAbsSensitivity x idhBasisU 3 / x 3 := by
  have h1 : x 1 ≠ 0 := (hx 1).ne'
  have h3 : x 3 ≠ 0 := (hx 3).ne'
  rw [idh_absSensitivity_two_eq hx, idh_absSensitivity_four_eq hx,
    div_right_comm, mul_div_cancel_left₀ _ h1, div_right_comm, mul_div_cancel_left₀ _ h3]

end Papers.arxiv_2401_06987
