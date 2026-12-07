module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masahiro Yukawa, "Continuous Relaxation of
   Discontinuous Shrinkage Operator: Proximal Inclusion and Conversion", arXiv:2409.05316 (v4),
   https://arxiv.org/abs/2409.05316, DOI: https://doi.org/10.1109/OJSP.2025.3579646. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_05316.ProximalConversion
public import Papers.arxiv_2409_05316.RowlEnvelope

/-!
# Extended ROWL Shrinkage Operator and Closed-Form Planar Geometry

This module formalizes the extended ROWL (eROWL) shrinkage construction and closed-form planar
geometry of Section IV-B and Appendix A of Masahiro Yukawa, *"Continuous Relaxation of
Discontinuous Shrinkage Operator: Proximal Inclusion and Conversion"*, `arXiv:2409.05316v4`
(`paper_ojsp_accept.tex`, *IEEE Open Journal of Signal Processing*, 2025), under standard Lean
axioms:

- **eROWL shrinkage and proximal conversion**: `erowlShrinkage`,
  `erowlShrinkage_double_inv_set_eq`, `eq_erowlShrinkage_iff_mem_opAdd`,
  `eq_erowlShrinkage_iff_mem_rowlRelaxedOp`, `erowlShrinkage_eq_resolvent_comp`.
- **Planar regions $\mathcal{C}_1, \mathcal{C}_2$ and closed-form shrinkage**:
  `erowlRegionC1_derivation`, `erowlRegionC2_derivation`, `rowlRelaxedOp_preimage_axis_segment`,
  `erowlShrinkage_eq_formulaPos`, `erowlShrinkage_sign_equivariant`, `erowlShrinkage_eq_formula`.

## Main declarations

- `erowlShrinkage`, `erowlShrinkage_double_inv_set_eq`, `eq_erowlShrinkage_iff_mem_opAdd`,
  `eq_erowlShrinkage_iff_mem_rowlRelaxedOp`, `erowlShrinkage_eq_resolvent_comp`
- `erowlHalfspaceBackslashMinus`, `erowlHalfspaceBackslashPlus`, `erowlHalfspaceSlash1Plus`,
  `erowlHalfspaceSlash2Plus`, `erowlSlab`, `erowlRegionC1`, `erowlRegionC2`, `erowlParamM`,
  `erowlAlpha`, `erowlWeightAlpha`, `erowlOmega`, `erowlFormulaPos`, `erowlFormula`,
  `erowlRegionC1_derivation`, `erowlRegionC2_derivation`, `rowlRelaxedOp_preimage_axis_segment`,
  `erowlShrinkage_eq_formulaPos`, `erowlFormulaPos_eq_paperOrder`,
  `erowlShrinkage_sign_equivariant`, `erowlShrinkage_eq_formula`

## Source correspondence

Read against `paper_ojsp_accept.tex` (`arXiv:2409.05316v4`, Section IV-B, lines 2027–2147, and
Appendix A, lines 3427–3606): Eq. (31), Eq. (34), Eq. (35), and the planar derivation of $\omega$.

## Formalization Notes

None in this module (see `RowlRelaxation` for the diagonal $\delta \downarrow 0$ limit analysis).
-/

public section

open Filter Metric Set Topology
open scoped NNReal RealInnerProductSpace

namespace Papers.arxiv_2409_05316

open MonotoneOperator (ofFun opAdd opInv opSmul resolvent)
open VariationalAnalysis (InGamma0 IsProperPotential halfNormSq)

private lemma if_true_eq {α : Type*} {p : Prop} [Decidable p] (hp : p) (a b : α) :
    (if p then a else b) = a := ite_eq_left_iff.mpr fun h ↦ absurd hp h

private lemma if_false_eq {α : Type*} {p : Prop} [Decidable p] (hp : ¬ p) (a b : α) :
    (if p then a else b) = b := ite_eq_right_iff.mpr fun h ↦ absurd h hp

private lemma ereal_div_coe_eq_inv_mul {c : ℝ} (hc : 0 < c) (a : EReal) :
    a / (c : EReal) = ((c⁻¹ : ℝ) : EReal) * a := by
  have hc_pos : (0 : EReal) < (c : EReal) := EReal.coe_pos.mpr hc
  induction a with
  | bot => rw [EReal.bot_div_of_pos_ne_top hc_pos (EReal.coe_ne_top c),
      EReal.coe_mul_bot_of_pos (inv_pos.mpr hc)]
  | top => rw [EReal.top_div_of_pos_ne_top hc_pos (EReal.coe_ne_top c),
      EReal.coe_mul_top_of_pos (inv_pos.mpr hc)]
  | coe _ => rw [← EReal.coe_div, ← EReal.coe_mul]; congr 1; ring

/-! ### 1. Definition of eROWL shrinkage $R_\delta$, conversion, and resolvent characterizations -/

/-- Extended ROWL (eROWL) shrinkage operator
$R_\delta(\mathbf{x}) = \mathrm{s\text{-}Prox}_{(\delta + 1)^{-1} \widetilde{\Omega}_{\mathbf{w}}}
(\mathbf{x})$ on $\mathbb{R}^2$. -/
noncomputable def erowlShrinkage (w : Fin 2 → ℝ) (δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  sProx (fun y ↦ (((δ + 1)⁻¹ : ℝ) : EReal) * weaklyConvexEnv (rowlPenalty w) y) x
theorem erowlShrinkage_def (w : Fin 2 → ℝ) (δ : ℝ) :
    erowlShrinkage w δ =
      sProx (fun y ↦ (((δ + 1)⁻¹ : ℝ) : EReal) * weaklyConvexEnv (rowlPenalty w) y) := by rfl
@[grind =]
theorem erowlShrinkage_apply (w : Fin 2 → ℝ) (δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    erowlShrinkage w δ x =
      sProx (fun y ↦ (((δ + 1)⁻¹ : ℝ) : EReal) * weaklyConvexEnv (rowlPenalty w) y) x := by rfl

/-- Division-form representation $R_\delta =
\mathrm{s\text{-}Prox}_{\widetilde{\Omega}_{\mathbf{w}} / (\delta + 1)}$ for $\delta > 0$. -/
theorem erowlShrinkage_eq_sProx_div (w : Fin 2 → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    erowlShrinkage w δ =
      sProx (fun y ↦ weaklyConvexEnv (rowlPenalty w) y / ((δ + 1 : ℝ) : EReal)) := by
  rw [erowlShrinkage_def]; congr 1; ext y
  exact (ereal_div_coe_eq_inv_mul (by linarith : 0 < δ + 1) _).symm

/-- Single-valuedness of $\mathbf{Prox}_{\widetilde{\Omega}_{\mathbf{w}} / (\delta + 1)}$ for
$0 \le w_1 \le w_2$ and $\delta > 0$. -/
theorem isSingleValuedProx_weaklyConvexEnv_rowlPenalty_div_add_one {w : Fin 2 → ℝ}
    (hw0 : 0 ≤ w 0) (hw : w 0 ≤ w 1) {δ : ℝ} (hδ : 0 < δ) :
    IsSingleValuedProx (fun y ↦ weaklyConvexEnv (rowlPenalty w) y / ((δ + 1 : ℝ) : EReal)) :=
  isSingleValuedProx_div_add_one (inGamma0_weaklyConvexEnv_rowlPenalty_add_halfNormSq hw0 hw) hδ

/-- **Double-inversion proximal conversion identity for eROWL shrinkage**: for
$0 \le w_1 < w_2$ and $\delta > 0$,
$[\mathsf{R}^{-1} + \delta\,\mathrm{Id}]^{-1}((\delta + 1)\mathbf{x}) =
\{R_\delta(\mathbf{x})\}$. -/
theorem erowlShrinkage_double_inv_set_eq {w : Fin 2 → ℝ} (hw0 : 0 ≤ w 0) (hw : w 0 < w 1)
    {δ : ℝ} (hδ : 0 < δ) (x : EuclideanSpace ℝ (Fin 2)) :
    opInv (opAdd (opInv (rowlRelaxedOp w)) (opSmul δ (ofFun id))) ((δ + 1) • x) =
      {erowlShrinkage w δ x} := by
  rw [← funext (proxSet_weaklyConvexEnv_rowlPenalty_eq hw0 hw), erowlShrinkage_apply]
  exact proxConversion_set_eq (inGamma0_weaklyConvexEnv_rowlPenalty_add_halfNormSq hw0 hw.le) hδ x

/-- Operator-sum inclusion characterization: $\mathbf{p} = R_\delta(\mathbf{x})$ iff
$(\delta + 1)\mathbf{x} \in (\mathsf{R}^{-1} + \delta\,\mathrm{Id})(\mathbf{p})$. -/
theorem eq_erowlShrinkage_iff_mem_opAdd {w : Fin 2 → ℝ} (hw0 : 0 ≤ w 0) (hw : w 0 < w 1)
    {δ : ℝ} (hδ : 0 < δ) {x p : EuclideanSpace ℝ (Fin 2)} :
    p = erowlShrinkage w δ x ↔
      (δ + 1) • x ∈ opAdd (opInv (rowlRelaxedOp w)) (opSmul δ (ofFun id)) p := by
  rw [← Set.mem_singleton_iff, ← erowlShrinkage_double_inv_set_eq hw0 hw hδ x,
    MonotoneOperator.mem_opInv_iff]

/-- Fixed-point inclusion characterization: $\mathbf{p} = R_\delta(\mathbf{x})$ iff
$\mathbf{p} \in \mathsf{R}((\delta + 1)\mathbf{x} - \delta\mathbf{p})$. -/
theorem eq_erowlShrinkage_iff_mem_rowlRelaxedOp {w : Fin 2 → ℝ} (hw0 : 0 ≤ w 0) (hw : w 0 < w 1)
    {δ : ℝ} (hδ : 0 < δ) {x p : EuclideanSpace ℝ (Fin 2)} :
    p = erowlShrinkage w δ x ↔ p ∈ rowlRelaxedOp w ((δ + 1) • x - δ • p) := by
  rw [erowlShrinkage_apply,
    eq_sProx_div_add_one_iff_mem_proxSet
      (inGamma0_weaklyConvexEnv_rowlPenalty_add_halfNormSq hw0 hw.le) hδ,
    proxSet_weaklyConvexEnv_rowlPenalty_eq hw0 hw]

/-- Monotone-resolvent composition formula $R_\delta(\mathbf{x}) =
J_{\delta^{-1}\mathsf{R}^{-1}}(\delta^{-1}(\delta + 1)\mathbf{x})$ for $0 \le w_1 < w_2$ and
$\delta > 0$. -/
theorem erowlShrinkage_eq_resolvent_comp {w : Fin 2 → ℝ} (hw0 : 0 ≤ w 0) (hw : w 0 < w 1)
    {δ : ℝ} (hδ : 0 < δ) :
    erowlShrinkage w δ =
      (fun z ↦ resolvent (opSmul δ⁻¹ (opInv (rowlRelaxedOp w))) 1 (δ⁻¹ • z)) ∘
        (fun x ↦ (δ + 1) • x) := by
  rw [erowlShrinkage_def, ← funext (proxSet_weaklyConvexEnv_rowlPenalty_eq hw0 hw)]
  exact sProx_inv_add_one_mul_eq_resolvent_comp
    (inGamma0_weaklyConvexEnv_rowlPenalty_add_halfNormSq hw0 hw.le) hδ

/-! ### 2. Geometric regions, supplementary material derivations, and closed-form formula -/

/-- Closed halfspace $\mathcal{H}_{\backslash}^- = \{\mathbf{x} \in \mathbb{R}^2 \mid
x_1 + x_2 \le (w_1 + w_2)/(\delta + 1) + w_2 - w_1\}$. -/
def erowlHalfspaceBackslashMinus (w : Fin 2 → ℝ) (δ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 + x 1 ≤ (w 0 + w 1) / (δ + 1) + w 1 - w 0}
theorem erowlHalfspaceBackslashMinus_def (w : Fin 2 → ℝ) (δ : ℝ) :
    erowlHalfspaceBackslashMinus w δ = {x | x 0 + x 1 ≤ (w 0 + w 1) / (δ + 1) + w 1 - w 0} := by rfl
@[simp, grind =] theorem mem_erowlHalfspaceBackslashMinus_iff {w : Fin 2 → ℝ} {δ : ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ erowlHalfspaceBackslashMinus w δ ↔ x 0 + x 1 ≤ (w 0 + w 1) / (δ + 1) + w 1 - w 0 := Iff.rfl

/-- Open halfspace $\mathcal{H}_{\backslash}^+ = \{\mathbf{x} \in \mathbb{R}^2 \mid
(w_1 + w_2)/(\delta + 1) + w_2 - w_1 < x_1 + x_2\}$. -/
def erowlHalfspaceBackslashPlus (w : Fin 2 → ℝ) (δ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | (w 0 + w 1) / (δ + 1) + w 1 - w 0 < x 0 + x 1}
theorem erowlHalfspaceBackslashPlus_def (w : Fin 2 → ℝ) (δ : ℝ) :
    erowlHalfspaceBackslashPlus w δ = {x | (w 0 + w 1) / (δ + 1) + w 1 - w 0 < x 0 + x 1} := by rfl
@[simp, grind =] theorem mem_erowlHalfspaceBackslashPlus_iff {w : Fin 2 → ℝ} {δ : ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ erowlHalfspaceBackslashPlus w δ ↔ (w 0 + w 1) / (δ + 1) + w 1 - w 0 < x 0 + x 1 := Iff.rfl

/-- Open halfspace $\mathcal{H}_{/ 1}^+ = \{\mathbf{x} \in \mathbb{R}^2 \mid
\delta w_1 / (\delta + 1) < -x_1 + (\delta + 1) x_2\}$. -/
def erowlHalfspaceSlash1Plus (w : Fin 2 → ℝ) (δ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | δ * w 0 / (δ + 1) < -x 0 + (δ + 1) * x 1}
theorem erowlHalfspaceSlash1Plus_def (w : Fin 2 → ℝ) (δ : ℝ) :
    erowlHalfspaceSlash1Plus w δ = {x | δ * w 0 / (δ + 1) < -x 0 + (δ + 1) * x 1} := by rfl
@[simp, grind =] theorem mem_erowlHalfspaceSlash1Plus_iff {w : Fin 2 → ℝ} {δ : ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ erowlHalfspaceSlash1Plus w δ ↔ δ * w 0 / (δ + 1) < -x 0 + (δ + 1) * x 1 := Iff.rfl

/-- Open halfspace $\mathcal{H}_{/ 2}^+ = \{\mathbf{x} \in \mathbb{R}^2 \mid
\delta w_1 / (\delta + 1) < (\delta + 1) x_1 - x_2\}$. -/
def erowlHalfspaceSlash2Plus (w : Fin 2 → ℝ) (δ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | δ * w 0 / (δ + 1) < (δ + 1) * x 0 - x 1}
theorem erowlHalfspaceSlash2Plus_def (w : Fin 2 → ℝ) (δ : ℝ) :
    erowlHalfspaceSlash2Plus w δ = {x | δ * w 0 / (δ + 1) < (δ + 1) * x 0 - x 1} := by rfl
@[simp, grind =] theorem mem_erowlHalfspaceSlash2Plus_iff {w : Fin 2 → ℝ} {δ : ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ erowlHalfspaceSlash2Plus w δ ↔ δ * w 0 / (δ + 1) < (δ + 1) * x 0 - x 1 := Iff.rfl

/-- Open hyperslab $\mathcal{S} = \{\mathbf{x} \in \mathbb{R}^2 \mid
|x_1 - x_2| < \delta(w_2 - w_1)/(\delta + 1)\}$. -/
def erowlSlab (w : Fin 2 → ℝ) (δ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | |x 0 - x 1| < δ * (w 1 - w 0) / (δ + 1)}
theorem erowlSlab_def (w : Fin 2 → ℝ) (δ : ℝ) :
    erowlSlab w δ = {x | |x 0 - x 1| < δ * (w 1 - w 0) / (δ + 1)} := by rfl
@[simp, grind =] theorem mem_erowlSlab_iff {w : Fin 2 → ℝ} {δ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ erowlSlab w δ ↔ |x 0 - x 1| < δ * (w 1 - w 0) / (δ + 1) := Iff.rfl

/-- Triangular region $\mathcal{C}_1 = \mathcal{H}_{\backslash}^- \cap \mathcal{H}_{/ 1}^+ \cap
\mathcal{H}_{/ 2}^+$. -/
def erowlRegionC1 (w : Fin 2 → ℝ) (δ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  erowlHalfspaceBackslashMinus w δ ∩ erowlHalfspaceSlash1Plus w δ ∩ erowlHalfspaceSlash2Plus w δ
theorem erowlRegionC1_def (w : Fin 2 → ℝ) (δ : ℝ) :
    erowlRegionC1 w δ = erowlHalfspaceBackslashMinus w δ ∩ erowlHalfspaceSlash1Plus w δ ∩
      erowlHalfspaceSlash2Plus w δ := by rfl
@[grind =] theorem mem_erowlRegionC1_iff {w : Fin 2 → ℝ} {δ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ erowlRegionC1 w δ ↔
      (x ∈ erowlHalfspaceBackslashMinus w δ ∧ x ∈ erowlHalfspaceSlash1Plus w δ) ∧
        x ∈ erowlHalfspaceSlash2Plus w δ := Iff.rfl

/-- Unbounded slab region $\mathcal{C}_2 = \mathcal{H}_{\backslash}^+ \cap \mathcal{S}$. -/
def erowlRegionC2 (w : Fin 2 → ℝ) (δ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  erowlHalfspaceBackslashPlus w δ ∩ erowlSlab w δ
theorem erowlRegionC2_def (w : Fin 2 → ℝ) (δ : ℝ) :
    erowlRegionC2 w δ = erowlHalfspaceBackslashPlus w δ ∩ erowlSlab w δ := by rfl
@[grind =] theorem mem_erowlRegionC2_iff {w : Fin 2 → ℝ} {δ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ erowlRegionC2 w δ ↔ x ∈ erowlHalfspaceBackslashPlus w δ ∧ x ∈ erowlSlab w δ := Iff.rfl

/-- Classical decidability of membership in $\mathcal{C}_1$. -/
noncomputable local instance instDecidableMemErowlRegionC1 (w : Fin 2 → ℝ) (δ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : Decidable (x ∈ erowlRegionC1 w δ) :=
  inferInstanceAs (Decidable
    ((x 0 + x 1 ≤ (w 0 + w 1) / (δ + 1) + w 1 - w 0 ∧
      δ * w 0 / (δ + 1) < -x 0 + (δ + 1) * x 1) ∧
      δ * w 0 / (δ + 1) < (δ + 1) * x 0 - x 1))

/-- Classical decidability of membership in $\mathcal{C}_2$. -/
noncomputable local instance instDecidableMemErowlRegionC2 (w : Fin 2 → ℝ) (δ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : Decidable (x ∈ erowlRegionC2 w δ) :=
  inferInstanceAs (Decidable
    ((w 0 + w 1) / (δ + 1) + w 1 - w 0 < x 0 + x 1 ∧ |x 0 - x 1| < δ * (w 1 - w 0) / (δ + 1)))

/-- Classical decidability of membership in $\mathcal{C}_1 \cup \mathcal{C}_2$. -/
noncomputable local instance instDecidableMemErowlRegionUnion (w : Fin 2 → ℝ) (δ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : Decidable (x ∈ erowlRegionC1 w δ ∪ erowlRegionC2 w δ) :=
  inferInstanceAs (Decidable (x ∈ erowlRegionC1 w δ ∨ x ∈ erowlRegionC2 w δ))

/-- Diagonal preimage parameter $m(\mathbf{x}) =
[(\delta + 1)(x_1 + x_2) + \delta w_1] / (\delta + 2)$ for $\mathbf{x} \in \mathcal{C}_1$. -/
noncomputable def erowlParamM (w : Fin 2 → ℝ) (δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ((δ + 1) * (x 0 + x 1) + δ * w 0) / (δ + 2)
theorem erowlParamM_def (w : Fin 2 → ℝ) (δ : ℝ) :
    erowlParamM w δ = fun x ↦ ((δ + 1) * (x 0 + x 1) + δ * w 0) / (δ + 2) := by rfl
@[grind =] theorem erowlParamM_apply (w : Fin 2 → ℝ) (δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    erowlParamM w δ x = ((δ + 1) * (x 0 + x 1) + δ * w 0) / (δ + 2) := by rfl

/-- Convex-combination weight $\alpha(\mathbf{x}) = \frac{1}{2} +
\frac{(\delta + 1)(x_1 - x_2)}{2\delta(w_2 - w_1)}$ on $\mathcal{S}$. -/
noncomputable def erowlAlpha (w : Fin 2 → ℝ) (δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 / 2 + (δ + 1) * (x 0 - x 1) / (2 * δ * (w 1 - w 0))
theorem erowlAlpha_def (w : Fin 2 → ℝ) (δ : ℝ) :
    erowlAlpha w δ = fun x ↦ 1 / 2 + (δ + 1) * (x 0 - x 1) / (2 * δ * (w 1 - w 0)) := by rfl
@[grind =] theorem erowlAlpha_apply (w : Fin 2 → ℝ) (δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    erowlAlpha w δ x = 1 / 2 + (δ + 1) * (x 0 - x 1) / (2 * δ * (w 1 - w 0)) := by rfl

/-- Interpolated weight vector $\mathbf{w}_\alpha = \alpha \mathbf{w} +
(1 - \alpha)\mathbf{w}_\downarrow$. -/
noncomputable def erowlWeightAlpha (w : Fin 2 → ℝ) (α : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  α • weightVec w + (1 - α) • weightSwap w
theorem erowlWeightAlpha_def (w : Fin 2 → ℝ) (α : ℝ) :
    erowlWeightAlpha w α = α • weightVec w + (1 - α) • weightSwap w := by rfl
@[grind =] theorem erowlWeightAlpha_apply (w : Fin 2 → ℝ) (α : ℝ) :
    erowlWeightAlpha w α = α • weightVec w + (1 - α) • weightSwap w := by rfl
@[simp, grind =] theorem erowlWeightAlpha_zero_apply (w : Fin 2 → ℝ) (α : ℝ) :
    erowlWeightAlpha w α 0 = α * w 0 + (1 - α) * w 1 := by simp [erowlWeightAlpha_def]
@[simp, grind =] theorem erowlWeightAlpha_one_apply (w : Fin 2 → ℝ) (α : ℝ) :
    erowlWeightAlpha w α 1 = α * w 1 + (1 - α) * w 0 := by simp [erowlWeightAlpha_def]

/-- Convex-combination weight $\omega(\mathbf{x}) =
\frac{(\delta + 1) x_2 - m(\mathbf{x})}{\delta (m(\mathbf{x}) - w_1)}$ on $\mathcal{C}_1$. -/
noncomputable def erowlOmega (w : Fin 2 → ℝ) (δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ((δ + 1) * x 1 - erowlParamM w δ x) / (δ * (erowlParamM w δ x - w 0))
theorem erowlOmega_def (w : Fin 2 → ℝ) (δ : ℝ) :
    erowlOmega w δ =
      fun x ↦ ((δ + 1) * x 1 - erowlParamM w δ x) / (δ * (erowlParamM w δ x - w 0)) := by rfl
@[grind =] theorem erowlOmega_apply (w : Fin 2 → ℝ) (δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    erowlOmega w δ x = ((δ + 1) * x 1 - erowlParamM w δ x) / (δ * (erowlParamM w δ x - w 0)) := by
  rfl

/-- Closed-form eROWL shrinkage formula restricted to $\mathbb{R}_+^2$. -/
noncomputable def erowlFormulaPos (w : Fin 2 → ℝ) (δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  if x ∈ erowlRegionC1 w δ then
    vec2 (erowlParamM w δ x - w 0) 0 + (((δ + 1) * x 1 - erowlParamM w δ x) / δ) • vec2 (-1) 1
  else if x ∈ erowlRegionC2 w δ then x - (δ + 1)⁻¹ • erowlWeightAlpha w (erowlAlpha w δ x)
  else if x 1 ≤ x 0 then vecPosPart (x - (δ + 1)⁻¹ • weightVec w)
  else vecPosPart (x - (δ + 1)⁻¹ • weightSwap w)
theorem erowlFormulaPos_def (w : Fin 2 → ℝ) (δ : ℝ) :
    erowlFormulaPos w δ = fun x ↦
      if x ∈ erowlRegionC1 w δ then
        vec2 (erowlParamM w δ x - w 0) 0 + (((δ + 1) * x 1 - erowlParamM w δ x) / δ) • vec2 (-1) 1
      else if x ∈ erowlRegionC2 w δ then x - (δ + 1)⁻¹ • erowlWeightAlpha w (erowlAlpha w δ x)
      else if x 1 ≤ x 0 then vecPosPart (x - (δ + 1)⁻¹ • weightVec w)
      else vecPosPart (x - (δ + 1)⁻¹ • weightSwap w) := by rfl
@[grind =] theorem erowlFormulaPos_apply (w : Fin 2 → ℝ) (δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    erowlFormulaPos w δ x =
      if x ∈ erowlRegionC1 w δ then
        vec2 (erowlParamM w δ x - w 0) 0 + (((δ + 1) * x 1 - erowlParamM w δ x) / δ) • vec2 (-1) 1
      else if x ∈ erowlRegionC2 w δ then x - (δ + 1)⁻¹ • erowlWeightAlpha w (erowlAlpha w δ x)
      else if x 1 ≤ x 0 then vecPosPart (x - (δ + 1)⁻¹ • weightVec w)
      else vecPosPart (x - (δ + 1)⁻¹ • weightSwap w) := by rfl

/-- Sign-extended closed-form eROWL shrinkage formula $\mathrm{sgn}(\mathbf{x}) \odot
R_\delta(|\mathbf{x}|)$ on $\mathbb{R}^2$. -/
noncomputable def erowlFormula (w : Fin 2 → ℝ) (δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  hadamard (vecSign x) (erowlFormulaPos w δ (vecAbs x))
theorem erowlFormula_def (w : Fin 2 → ℝ) (δ : ℝ) :
    erowlFormula w δ = fun x ↦ hadamard (vecSign x) (erowlFormulaPos w δ (vecAbs x)) := by rfl
@[grind =] theorem erowlFormula_apply (w : Fin 2 → ℝ) (δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    erowlFormula w δ x = hadamard (vecSign x) (erowlFormulaPos w δ (vecAbs x)) := by rfl

/-- Complementarity $(\mathcal{H}_{\backslash}^-)^c = \mathcal{H}_{\backslash}^+$. -/
theorem erowlHalfspaceBackslashPlus_eq_compl (w : Fin 2 → ℝ) (δ : ℝ) :
    (erowlHalfspaceBackslashMinus w δ)ᶜ = erowlHalfspaceBackslashPlus w δ := by ext x; simp [not_le]

/-- Disjointness of the planar regions $\mathcal{C}_1$ and $\mathcal{C}_2$. -/
theorem disjoint_erowlRegionC1_erowlRegionC2 (w : Fin 2 → ℝ) (δ : ℝ) :
    Disjoint (erowlRegionC1 w δ) (erowlRegionC2 w δ) :=
  Set.disjoint_left.mpr fun _ hx1 hx2 ↦
    (mem_erowlHalfspaceBackslashMinus_iff.mp hx1.1.1).not_gt
      (mem_erowlHalfspaceBackslashPlus_iff.mp hx2.1)

/-- Equivalence of `erowlFormulaPos` with the four-branch display ordered with the exterior of
$\mathcal{C}_1 \cup \mathcal{C}_2$ listed first. -/
theorem erowlFormulaPos_eq_paperOrder (w : Fin 2 → ℝ) (δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    erowlFormulaPos w δ x =
      if x 1 ≤ x 0 ∧ x ∉ erowlRegionC1 w δ ∪ erowlRegionC2 w δ then
        vecPosPart (x - (δ + 1)⁻¹ • weightVec w)
      else if x 0 < x 1 ∧ x ∉ erowlRegionC1 w δ ∪ erowlRegionC2 w δ then
        vecPosPart (x - (δ + 1)⁻¹ • weightSwap w)
      else if x ∈ erowlRegionC1 w δ then
        vec2 (erowlParamM w δ x - w 0) 0 +
          (((δ + 1) * x 1 - erowlParamM w δ x) / δ) • vec2 (-1) 1
      else
        x - (δ + 1)⁻¹ • erowlWeightAlpha w (erowlAlpha w δ x) := by
  rw [erowlFormulaPos_apply]
  by_cases hc1 : x ∈ erowlRegionC1 w δ
  · simp [hc1]
  · by_cases hc2 : x ∈ erowlRegionC2 w δ
    · simp [hc1, hc2]
    · have hu : x ∉ erowlRegionC1 w δ ∪ erowlRegionC2 w δ := fun h ↦ h.elim hc1 hc2
      by_cases hle : x 1 ≤ x 0
      · simp [hc1, hc2, hu, hle]
      · simp [hc1, hc2, hu, hle, not_le.mp hle]

/-- Membership $\mathbf{x} \in \mathcal{S}$ is equivalent to $\alpha(\mathbf{x}) \in (0, 1)$
whenever $w_1 < w_2$ and $\delta > 0$. -/
theorem mem_erowlSlab_iff_erowlAlpha_mem_Ioo {w : Fin 2 → ℝ} (hw : w 0 < w 1) {δ : ℝ}
    (hδ : 0 < δ) {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ erowlSlab w δ ↔ erowlAlpha w δ x ∈ Set.Ioo 0 1 := by
  have hc1 : 0 < δ + 1 := by linarith
  have hdw : 0 < w 1 - w 0 := sub_pos.mpr hw
  set r := δ * (w 1 - w 0) / (δ + 1)
  have hr : 0 < 2 * r := by dsimp [r]; positivity
  have hα_eq : erowlAlpha w δ x = 1 / 2 + (x 0 - x 1) / (2 * r) := by
    rw [erowlAlpha_apply]; dsimp [r]; field_simp [hδ.ne', hc1.ne', hdw.ne']
  rw [mem_erowlSlab_iff, abs_lt, hα_eq, Set.mem_Ioo]
  refine ⟨fun ⟨hlo, hhi⟩ ↦ ⟨?_, ?_⟩, fun ⟨hlo, hhi⟩ ↦ ⟨?_, ?_⟩⟩
  · linarith [(lt_div_iff₀ hr).mpr (show -(1 / 2 : ℝ) * (2 * r) < x 0 - x 1 by linarith)]
  · linarith [(div_lt_iff₀ hr).mpr (show x 0 - x 1 < 1 / 2 * (2 * r) by linarith)]
  · linarith [(lt_div_iff₀ hr).mp (show -(1 / 2 : ℝ) < (x 0 - x 1) / (2 * r) by linarith)]
  · linarith [(div_lt_iff₀ hr).mp (show (x 0 - x 1) / (2 * r) < 1 / 2 by linarith)]

/-- Algebraic identity $(\delta + 1) x_2 - m(\mathbf{x}) =
\frac{\delta + 1}{\delta + 2}(-x_1 + (\delta + 1) x_2 - \frac{\delta w_1}{\delta + 1})$ for
$\delta > 0$. -/
theorem sub_erowlParamM_x1_eq (w : Fin 2 → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (δ + 1) * x 1 - erowlParamM w δ x =
      (δ + 1) / (δ + 2) * (-x 0 + (δ + 1) * x 1 - δ * w 0 / (δ + 1)) := by
  have hc1 : δ + 1 ≠ 0 := by linarith
  have hc2 : δ + 2 ≠ 0 := by linarith
  rw [erowlParamM_apply]; field_simp [hc1, hc2]; ring

/-- Algebraic identity $(\delta + 1) x_1 - m(\mathbf{x}) =
\frac{\delta + 1}{\delta + 2}((\delta + 1) x_1 - x_2 - \frac{\delta w_1}{\delta + 1})$ for
$\delta > 0$. -/
theorem sub_erowlParamM_x0_eq (w : Fin 2 → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (δ + 1) * x 0 - erowlParamM w δ x =
      (δ + 1) / (δ + 2) * ((δ + 1) * x 0 - x 1 - δ * w 0 / (δ + 1)) := by
  have hc1 : δ + 1 ≠ 0 := by linarith
  have hc2 : δ + 2 ≠ 0 := by linarith
  rw [erowlParamM_apply]; field_simp [hc1, hc2]; ring

/-- Decomposition $\delta (m(\mathbf{x}) - w_1) = ((\delta + 1) x_2 - m(\mathbf{x})) +
((\delta + 1) x_1 - m(\mathbf{x}))$ for $\delta > 0$. -/
theorem mul_erowlParamM_sub_w0_eq (w : Fin 2 → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    δ * (erowlParamM w δ x - w 0) =
      ((δ + 1) * x 1 - erowlParamM w δ x) + ((δ + 1) * x 0 - erowlParamM w δ x) := by
  have hc2 : δ + 2 ≠ 0 := by linarith
  rw [erowlParamM_apply]; field_simp [hc2]; ring

/-- Equivalence between $m(\mathbf{x}) \le w_2$ and $\mathbf{x} \in \mathcal{H}_{\backslash}^-$ for
$\delta > 0$. -/
theorem erowlParamM_le_iff_mem_backslashMinus (w : Fin 2 → ℝ) {δ : ℝ} (hδ : 0 < δ)
    {x : EuclideanSpace ℝ (Fin 2)} :
    erowlParamM w δ x ≤ w 1 ↔ x ∈ erowlHalfspaceBackslashMinus w δ := by
  have hc1 : 0 < δ + 1 := by linarith
  have hc2 : 0 < δ + 2 := by linarith
  rw [erowlParamM_apply, mem_erowlHalfspaceBackslashMinus_iff, div_le_iff₀ hc2]
  have hrew : (w 0 + w 1) / (δ + 1) + w 1 - w 0 = (w 1 * (δ + 2) - δ * w 0) / (δ + 1) := by
    field_simp [hc1.ne']; ring
  rw [hrew, le_div_iff₀ hc1]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Equivalence between $m(\mathbf{x}) > w_1 \wedge \omega(\mathbf{x}) \in (0, 1)$ and
$\mathbf{x} \in \mathcal{H}_{/ 1}^+ \cap \mathcal{H}_{/ 2}^+$ for $\delta > 0$. -/
theorem mem_slash1_inter_slash2_iff_omega_mem_Ioo (w : Fin 2 → ℝ) {δ : ℝ} (hδ : 0 < δ)
    {x : EuclideanSpace ℝ (Fin 2)} :
    (w 0 < erowlParamM w δ x ∧ erowlOmega w δ x ∈ Set.Ioo 0 1) ↔
      x ∈ erowlHalfspaceSlash1Plus w δ ∩ erowlHalfspaceSlash2Plus w δ := by
  have hfac : 0 < (δ + 1) / (δ + 2) := by positivity
  have hA_iff : 0 < (δ + 1) * x 1 - erowlParamM w δ x ↔ x ∈ erowlHalfspaceSlash1Plus w δ := by
    rw [sub_erowlParamM_x1_eq w hδ x, mul_pos_iff_of_pos_left hfac, sub_pos,
      mem_erowlHalfspaceSlash1Plus_iff]
  have hB_iff : 0 < (δ + 1) * x 0 - erowlParamM w δ x ↔ x ∈ erowlHalfspaceSlash2Plus w δ := by
    rw [sub_erowlParamM_x0_eq w hδ x, mul_pos_iff_of_pos_left hfac, sub_pos,
      mem_erowlHalfspaceSlash2Plus_iff]
  have hsum := mul_erowlParamM_sub_w0_eq w hδ x
  rw [Set.mem_inter_iff, ← hA_iff, ← hB_iff, erowlOmega_apply, Set.mem_Ioo]
  refine ⟨fun ⟨hm, hω0, hω1⟩ ↦ ?_, fun ⟨hA, hB⟩ ↦ ?_⟩
  · have hden : 0 < δ * (erowlParamM w δ x - w 0) := mul_pos hδ (sub_pos.mpr hm)
    exact ⟨(div_pos_iff_of_pos_right hden).mp hω0, by linarith [(div_lt_one hden).mp hω1]⟩
  · have hden : 0 < δ * (erowlParamM w δ x - w 0) := by linarith
    exact ⟨sub_pos.mp (pos_of_mul_pos_right hden hδ.le), div_pos hA hden,
      (div_lt_one hden).mpr (by linarith)⟩

private lemma rowlRelaxedOp_eq_pos_of_nonneg {w : Fin 2 → ℝ} (hw0 : 0 ≤ w 0) (hw : w 0 ≤ w 1)
    {u : EuclideanSpace ℝ (Fin 2)} (hu0 : 0 ≤ u 0) (hu1 : 0 ≤ u 1) :
    rowlRelaxedOp w u = rowlRelaxedOpPos w u := by
  have hw1 : 0 ≤ w 1 := hw0.trans hw
  have habs : vecAbs u = u := ext_fin2 (by simp [abs_of_nonneg hu0]) (by simp [abs_of_nonneg hu1])
  rw [rowlRelaxedOp_apply, habs]
  have hid : ∀ y ∈ rowlRelaxedOpPos w u, hadamard (vecSign u) y = y := fun y hy ↦ by
    have hz_end (i : Fin 2) (hui : u i = 0) :
        vecPosPart (u - weightVec w) i = 0 ∧ vecPosPart (u - weightSwap w) i = 0 := by
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, vecPosPart_apply, PiLp.sub_apply,
          weightVec_zero_apply, weightSwap_zero_apply]
        rw [show u 0 = 0 from hui]; simp [hw0, hw1]
      · simp only [Fin.mk_one, Fin.isValue, vecPosPart_apply, PiLp.sub_apply,
          weightVec_one_apply, weightSwap_one_apply]
        rw [show u 1 = 0 from hui]; simp [hw0, hw1]
    have hz_y (i : Fin 2) (hui : u i = 0) : y i = 0 := by
      rw [rowlRelaxedOpPos_apply] at hy; split_ifs at hy with h1 h2
      · rw [Set.mem_singleton_iff.mp hy]; exact (hz_end i hui).1
      · rw [closure_convexHull_pair_fin2, segment_eq_image] at hy
        rcases hy with ⟨t, _, rfl⟩
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, (hz_end i hui).1,
          (hz_end i hui).2, mul_zero, add_zero]
      · rw [Set.mem_singleton_iff.mp hy]; exact (hz_end i hui).2
    have hcoord (i : Fin 2) (hui : 0 ≤ u i) : (hadamard (vecSign u) y) i = y i := by
      simp only [hadamard_apply, vecSign_apply]
      rcases eq_or_lt_of_le hui with h0 | hpos
      · rw [hz_y i h0.symm, mul_zero]
      · rw [Real.sign_of_pos hpos, one_mul]
    exact ext_fin2 (hcoord 0 hu0) (hcoord 1 hu1)
  ext z; simp only [Set.mem_ofPred_eq]
  exact ⟨fun ⟨y, hy, hzy⟩ ↦ by rwa [← hzy, hid y hy], fun hz ↦ ⟨z, hz, hid z hz⟩⟩

/-- **Derivation of $R_\delta(\mathbf{x})$ on $\mathcal{C}_1$**: for $0 \le w_1 < w_2$,
$\delta > 0$, and $\mathbf{x} \in \mathcal{C}_1$, setting $m = m(\mathbf{x})$ and
$\omega = \omega(\mathbf{x})$ gives $m \in (w_1, w_2]$, $\omega \in (0, 1)$,
$\omega [0, m - w_1]^\top + (1 - \omega)[m - w_1, 0]^\top = R_\delta^+(\mathbf{x}) \in
\mathsf{R}([m, m]^\top)$, and
$(\delta + 1)\mathbf{x} = [m, m]^\top + \delta R_\delta^+(\mathbf{x})$. -/
theorem erowlRegionC1_derivation {w : Fin 2 → ℝ} (hw0 : 0 ≤ w 0) (hw : w 0 < w 1) {δ : ℝ}
    (hδ : 0 < δ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ erowlRegionC1 w δ) :
    let m := erowlParamM w δ x
    let ω := erowlOmega w δ x
    m ∈ Set.Ioc (w 0) (w 1) ∧ ω ∈ Set.Ioo 0 1 ∧
      ω • vec2 0 (m - w 0) + (1 - ω) • vec2 (m - w 0) 0 = erowlFormulaPos w δ x ∧
      erowlFormulaPos w δ x ∈ rowlRelaxedOp w (vec2 m m) ∧
      (δ + 1) • x = vec2 m m + δ • erowlFormulaPos w δ x := by
  dsimp only
  obtain ⟨hm_gt, hω⟩ := (mem_slash1_inter_slash2_iff_omega_mem_Ioo w hδ).mpr ⟨hx.1.2, hx.2⟩
  have hm_le := (erowlParamM_le_iff_mem_backslashMinus w hδ).mpr hx.1.1
  set m := erowlParamM w δ x
  set ω := erowlOmega w δ x
  have hm_nn : 0 ≤ m := hw0.trans hm_gt.le
  have hdm : m - w 0 ≠ 0 := (sub_pos.mpr hm_gt).ne'
  have hc2 : δ + 2 ≠ 0 := by linarith
  have hf_eq : erowlFormulaPos w δ x =
      vec2 (m - w 0) 0 + (((δ + 1) * x 1 - m) / δ) • vec2 (-1) 1 := by
    rw [erowlFormulaPos_apply, if_true_eq hx]
  have hω_val : ω = ((δ + 1) * x 1 - m) / (δ * (m - w 0)) := rfl
  have hconv : ω • vec2 0 (m - w 0) + (1 - ω) • vec2 (m - w 0) 0 = erowlFormulaPos w δ x := by
    rw [hf_eq, hω_val]
    refine ext_fin2 ?_ ?_ <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      vec2_zero_apply, vec2_one_apply] <;> field_simp [hδ.ne', hdm] <;> ring
  have hmem : erowlFormulaPos w δ x ∈ rowlRelaxedOp w (vec2 m m) := by
    rw [rowlRelaxedOp_eq_pos_of_nonneg hw0 hw.le (by simp [hm_nn]) (by simp [hm_nn]),
      rowlRelaxedOpPos_of_eq (by simp), ← hconv, segment_eq_image]
    have hp1 : vecPosPart (vec2 m m - weightVec w) = vec2 (m - w 0) 0 :=
      ext_fin2 (by simp [hm_gt.le]) (by simp [hm_le])
    have hp2 : vecPosPart (vec2 m m - weightSwap w) = vec2 0 (m - w 0) :=
      ext_fin2 (by simp [hm_le]) (by simp [hm_gt.le])
    rw [hp1, hp2]; exact ⟨ω, ⟨hω.1.le, hω.2.le⟩, ext_fin2 (by simp) (by simp)⟩
  have hlin : (δ + 1) • x = vec2 m m + δ • erowlFormulaPos w δ x := by
    rw [hf_eq]; dsimp only [m]; rw [erowlParamM_apply]
    refine ext_fin2 ?_ ?_ <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      vec2_zero_apply, vec2_one_apply] <;> field_simp [hδ.ne', hc2] <;> ring
  exact ⟨⟨hm_gt, hm_le⟩, hω, hconv, hmem, hlin⟩

/-- **Derivation of $R_\delta(\mathbf{x})$ on $\mathcal{C}_2$**: for $0 \le w_1 < w_2$,
$\delta > 0$, and $\mathbf{x} \in \mathcal{C}_2$, setting
$m_2 = \frac{x_1 + x_2}{2} + \frac{\delta(w_1 + w_2)}{2(\delta + 1)}$ and
$\alpha = \alpha(\mathbf{x})$ gives $m_2 > w_2$, $\alpha \in (0, 1)$,
$\alpha [m_2 - w_1, m_2 - w_2]^\top + (1 - \alpha)[m_2 - w_2, m_2 - w_1]^\top =
R_\delta^+(\mathbf{x}) \in \mathsf{R}([m_2, m_2]^\top)$, and
$(\delta + 1)\mathbf{x} = [m_2, m_2]^\top + \delta R_\delta^+(\mathbf{x})$. -/
theorem erowlRegionC2_derivation {w : Fin 2 → ℝ} (hw0 : 0 ≤ w 0) (hw : w 0 < w 1) {δ : ℝ}
    (hδ : 0 < δ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ erowlRegionC2 w δ) :
    let m₂ := (x 0 + x 1) / 2 + δ * (w 0 + w 1) / (2 * (δ + 1))
    let α := erowlAlpha w δ x
    w 1 < m₂ ∧ α ∈ Set.Ioo 0 1 ∧
      α • vec2 (m₂ - w 0) (m₂ - w 1) + (1 - α) • vec2 (m₂ - w 1) (m₂ - w 0) =
        erowlFormulaPos w δ x ∧
      erowlFormulaPos w δ x ∈ rowlRelaxedOp w (vec2 m₂ m₂) ∧
      (δ + 1) • x = vec2 m₂ m₂ + δ • erowlFormulaPos w δ x := by
  dsimp only
  set m₂ := (x 0 + x 1) / 2 + δ * (w 0 + w 1) / (2 * (δ + 1))
  set α := erowlAlpha w δ x
  have hc1 : 0 < δ + 1 := by linarith
  have hdw : w 1 - w 0 ≠ 0 := (sub_pos.mpr hw).ne'
  have hnotc1 := Set.disjoint_right.mp (disjoint_erowlRegionC1_erowlRegionC2 w δ) hx
  have hf_eq : erowlFormulaPos w δ x = x - (δ + 1)⁻¹ • erowlWeightAlpha w α := by
    rw [erowlFormulaPos_apply, if_false_eq hnotc1, if_true_eq hx]
  have hm2_gt : w 1 < m₂ := by
    have hbp : (w 0 + w 1) / (δ + 1) + w 1 - w 0 < x 0 + x 1 := hx.1
    have hid : m₂ - w 1 = (x 0 + x 1 - ((w 0 + w 1) / (δ + 1) + w 1 - w 0)) / 2 := by
      dsimp only [m₂]; field_simp [hc1.ne']; ring
    linarith
  have hm2_nn : 0 ≤ m₂ := (hw0.trans hw.le).trans hm2_gt.le
  have hα : α ∈ Set.Ioo 0 1 := (mem_erowlSlab_iff_erowlAlpha_mem_Ioo hw hδ).mp hx.2
  have hconv : α • vec2 (m₂ - w 0) (m₂ - w 1) + (1 - α) • vec2 (m₂ - w 1) (m₂ - w 0) =
      erowlFormulaPos w δ x := by
    rw [hf_eq]; dsimp only [m₂, α]; rw [erowlAlpha_apply]
    refine ext_fin2 ?_ ?_ <;> simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul, vec2_zero_apply, vec2_one_apply, erowlWeightAlpha_zero_apply,
      erowlWeightAlpha_one_apply] <;> field_simp [hδ.ne', hc1.ne', hdw] <;> ring
  have hmem : erowlFormulaPos w δ x ∈ rowlRelaxedOp w (vec2 m₂ m₂) := by
    rw [rowlRelaxedOp_eq_pos_of_nonneg hw0 hw.le (by simp [hm2_nn]) (by simp [hm2_nn]),
      rowlRelaxedOpPos_of_eq (by simp), ← hconv, segment_eq_image]
    have hm0_le : w 0 ≤ m₂ := hw.le.trans hm2_gt.le
    have hp1 : vecPosPart (vec2 m₂ m₂ - weightVec w) = vec2 (m₂ - w 0) (m₂ - w 1) :=
      ext_fin2 (by simp [hm0_le]) (by simp [hm2_gt.le])
    have hp2 : vecPosPart (vec2 m₂ m₂ - weightSwap w) = vec2 (m₂ - w 1) (m₂ - w 0) :=
      ext_fin2 (by simp [hm2_gt.le]) (by simp [hm0_le])
    rw [hp1, hp2]
    exact ⟨1 - α, ⟨by linarith [hα.2], by linarith [hα.1]⟩, ext_fin2 (by simp) (by simp)⟩
  have hlin : (δ + 1) • x = vec2 m₂ m₂ + δ • erowlFormulaPos w δ x := by
    rw [hf_eq]; dsimp only [m₂, α]; rw [erowlAlpha_apply]
    refine ext_fin2 ?_ ?_ <;> simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul, vec2_zero_apply, vec2_one_apply, erowlWeightAlpha_zero_apply,
      erowlWeightAlpha_one_apply] <;> field_simp [hδ.ne', hc1.ne', hdw] <;> ring
  exact ⟨hm2_gt, hα, hconv, hmem, hlin⟩

/-- **Axis inverse-image segment of $\mathsf{R}$**: for $0 \le w_1 < w_2$ and
$0 < p_2 \le w_2 - w_1$, the nonnegative preimage of $[0, p_2]^\top$ under $\mathsf{R}$ is the
horizontal segment $\{[u_0, p_2 + w_1]^\top \mid u_0 \in [0, p_2 + w_1]\}$. -/
theorem rowlRelaxedOp_preimage_axis_segment {w : Fin 2 → ℝ} (hw0 : 0 ≤ w 0) (hw : w 0 < w 1)
    {p₂ : ℝ} (hp₂_pos : 0 < p₂) (hp₂_le : p₂ ≤ w 1 - w 0) :
    {u : EuclideanSpace ℝ (Fin 2) | 0 ≤ u 0 ∧ 0 ≤ u 1 ∧ vec2 0 p₂ ∈ rowlRelaxedOp w u} =
      {vec2 u₀ (p₂ + w 0) | u₀ ∈ Set.Icc 0 (p₂ + w 0)} := by
  have hmax_pos {a b : ℝ} (hb : 0 < b) (heq : max a 0 = b) : a = b := by
    rcases le_total a 0 with h | h
    · rw [max_eq_right h] at heq; linarith
    · rwa [max_eq_left h] at heq
  ext u; simp only [Set.mem_ofPred_eq, Set.mem_Icc]
  constructor
  · rintro ⟨hu0, hu1, hmem⟩
    rw [rowlRelaxedOp_eq_pos_of_nonneg hw0 hw.le hu0 hu1, rowlRelaxedOpPos_apply] at hmem
    split_ifs at hmem with hgt heq
    · rw [Set.mem_singleton_iff] at hmem
      have h0 : max (u 0 - w 0) 0 = 0 := by simpa using congrArg (· 0) hmem.symm
      have hu0_le : u 0 ≤ w 0 := by
        by_contra hc; push Not at hc; rw [max_eq_left (by linarith)] at h0; linarith
      linarith [hmax_pos hp₂_pos (by simpa using congrArg (· 1) hmem.symm)]
    · rw [closure_convexHull_pair_fin2, segment_eq_image] at hmem
      rcases hmem with ⟨s, ⟨hs0, hs1⟩, hs_eq⟩
      have h0 := congrArg (· 0) hs_eq; have h1 := congrArg (· 1) hs_eq
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vecPosPart_apply, PiLp.sub_apply,
        weightVec_zero_apply, weightVec_one_apply, weightSwap_zero_apply, weightSwap_one_apply,
        vec2_zero_apply, vec2_one_apply, heq] at h0 h1
      have hu1_le_w1 : u 1 ≤ w 1 := by
        by_contra hc; push Not at hc
        rw [max_eq_left (by linarith : 0 ≤ u 1 - w 0),
          max_eq_left (by linarith : 0 ≤ u 1 - w 1)] at h0
        linarith [mul_nonneg (sub_nonneg.mpr hs1) (sub_nonneg.mpr hw.le)]
      rw [max_eq_right (by linarith : u 1 - w 1 ≤ 0)] at h0 h1
      have ha_pos : 0 < max (u 1 - w 0) 0 := by
        by_contra hc; push Not at hc; rw [le_antisymm hc (le_max_right _ _)] at h1; linarith
      have hu1_eq : u 1 = p₂ + w 0 :=
        by linarith [hmax_pos hp₂_pos (by nlinarith : max (u 1 - w 0) 0 = p₂)]
      exact ⟨p₂ + w 0, ⟨by linarith, le_rfl⟩,
        ext_fin2 (by simp [heq, hu1_eq]) (by simp [hu1_eq])⟩
    · rw [Set.mem_singleton_iff] at hmem
      have hlt : u 0 < u 1 := lt_of_le_of_ne (not_lt.mp hgt) heq
      have hu1_eq : u 1 = p₂ + w 0 :=
        by linarith [hmax_pos hp₂_pos (by simpa using congrArg (· 1) hmem.symm)]
      exact ⟨u 0, ⟨hu0, by linarith⟩, ext_fin2 (by simp) (by simp [hu1_eq])⟩
  · rintro ⟨u₀, ⟨hu₀_nn, hu₀_le⟩, rfl⟩
    have hu1_nn : 0 ≤ p₂ + w 0 := by linarith
    refine ⟨by simpa using hu₀_nn, by simpa using hu1_nn, ?_⟩
    rw [rowlRelaxedOp_eq_pos_of_nonneg hw0 hw.le (by simpa using hu₀_nn) (by simpa using hu1_nn),
      rowlRelaxedOpPos_apply]
    simp only [vec2_zero_apply, vec2_one_apply]
    rcases lt_or_eq_of_le hu₀_le with hlt | rfl
    · rw [if_false_eq (by linarith), if_false_eq hlt.ne, Set.mem_singleton_iff]
      exact ext_fin2 (by simp [show u₀ ≤ w 1 by linarith]) (by simp [hp₂_pos.le])
    · rw [if_false_eq (lt_irrefl _), if_true_eq rfl, closure_convexHull_pair_fin2]
      have hp2_eq : vecPosPart (vec2 (p₂ + w 0) (p₂ + w 0) - weightSwap w) = vec2 0 p₂ :=
        ext_fin2 (by simp [show p₂ + w 0 ≤ w 1 by linarith]) (by simp [hp₂_pos.le])
      rw [hp2_eq]; exact right_mem_segment _ _ _

private lemma oneDim_outer_fixed_point {δ t α : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t) (hα : 0 ≤ α) :
    let q := max (t - (δ + 1)⁻¹ * α) 0
    let v := (δ + 1) * t - δ * q
    0 ≤ v ∧ max (v - α) 0 = q := by
  have hc1 : 0 < δ + 1 := by linarith
  dsimp only
  rcases le_total (t - (δ + 1)⁻¹ * α) 0 with hle | hge
  · rw [max_eq_right hle, mul_zero, sub_zero]
    have hv_le : (δ + 1) * t ≤ α := by
      have := mul_le_mul_of_nonneg_left (sub_nonpos.mp hle) hc1.le
      rwa [← mul_assoc, mul_inv_cancel₀ hc1.ne', one_mul] at this
    exact ⟨by positivity, max_eq_right (sub_nonpos.mpr hv_le)⟩
  · rw [max_eq_left hge]
    have hv_eq : (δ + 1) * t - δ * (t - (δ + 1)⁻¹ * α) - α = t - (δ + 1)⁻¹ * α := by
      field_simp [hc1.ne']; ring
    exact ⟨by linarith [hv_eq], by rw [hv_eq, max_eq_left hge]⟩

private lemma erowl_outer_ordered_mem {w : Fin 2 → ℝ} (hw0 : 0 ≤ w 0) (hw : w 0 < w 1)
    {δ : ℝ} (hδ : 0 < δ) {x : EuclideanSpace ℝ (Fin 2)} (hx0 : 0 ≤ x 0) (hx1 : 0 ≤ x 1)
    (hnc1 : x ∉ erowlRegionC1 w δ) (hnc2 : x ∉ erowlRegionC2 w δ) (hle : x 1 ≤ x 0) :
    let p := vecPosPart (x - (δ + 1)⁻¹ • weightVec w)
    let u := (δ + 1) • x - δ • p
    0 ≤ u 0 ∧ 0 ≤ u 1 ∧ u 1 ≤ u 0 ∧ vecPosPart (u - weightVec w) = p := by
  have hw1 : 0 ≤ w 1 := hw0.trans hw.le
  have hc1 : 0 < δ + 1 := by linarith
  dsimp only
  set p := vecPosPart (x - (δ + 1)⁻¹ • weightVec w)
  set u := (δ + 1) • x - δ • p
  obtain ⟨hu0_nn, hp0_eq⟩ := oneDim_outer_fixed_point hδ hx0 hw0
  obtain ⟨hu1_nn, hp1_eq⟩ := oneDim_outer_fixed_point hδ hx1 hw1
  refine ⟨by simpa [u, p] using hu0_nn, by simpa [u, p] using hu1_nn, ?_,
    ext_fin2 (by simpa [p, u] using hp0_eq) (by simpa [p, u] using hp1_eq)⟩
  rcases le_or_gt (x 0) ((δ + 1)⁻¹ * w 0) with hx0_le | hx0_gt
  · have hx1_le : x 1 ≤ (δ + 1)⁻¹ * w 1 :=
      hle.trans (hx0_le.trans (mul_le_mul_of_nonneg_left hw.le (inv_nonneg.mpr hc1.le)))
    have hu0_val : u 0 = (δ + 1) * x 0 := by simp [u, p, hx0_le]
    have hu1_val : u 1 = (δ + 1) * x 1 := by simp [u, p, hx1_le]
    nlinarith
  · have hu0_val : u 0 = x 0 + δ * w 0 / (δ + 1) := by
      simp only [u, p, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, vecPosPart_apply,
        weightVec_zero_apply, max_eq_left (sub_nonneg.mpr hx0_gt.le)]
      field_simp [hc1.ne']; ring
    rcases le_or_gt (x 1) ((δ + 1)⁻¹ * w 1) with hx1_le | hx1_gt
    · rw [show u 1 = (δ + 1) * x 1 by simp [u, p, hx1_le], hu0_val]; by_contra hlt; push Not at hlt
      have hs1 : x ∈ erowlHalfspaceSlash1Plus w δ := by
        rw [mem_erowlHalfspaceSlash1Plus_iff]; linarith
      have hs2 : x ∈ erowlHalfspaceSlash2Plus w δ := by
        rw [mem_erowlHalfspaceSlash2Plus_iff]
        linarith [mem_erowlHalfspaceSlash1Plus_iff.mp hs1,
          show -x 0 + (δ + 1) * x 1 ≤ (δ + 1) * x 0 - x 1 by nlinarith]
      have hbp : x ∈ erowlHalfspaceBackslashPlus w δ := by
        rw [mem_erowlHalfspaceBackslashPlus_iff]
        exact lt_of_not_ge fun hbm ↦ hnc1 ⟨⟨hbm, hs1⟩, hs2⟩
      have hnslab : ¬ (x ∈ erowlSlab w δ) := fun hslab ↦ hnc2 ⟨hbp, hslab⟩
      rw [mem_erowlSlab_iff, abs_of_nonneg (sub_nonneg.mpr hle), not_lt] at hnslab
      have hx1_mul : (δ + 1) * x 1 ≤ w 1 := by
        have := mul_le_mul_of_nonneg_left hx1_le hc1.le
        rwa [← mul_assoc, mul_inv_cancel₀ hc1.ne', one_mul] at this
      have hdx1 : δ * x 1 - δ * w 0 / (δ + 1) ≤ δ * (w 1 - w 0) / (δ + 1) := by
        rw [show δ * x 1 - δ * w 0 / (δ + 1) = δ * ((δ + 1) * x 1 - w 0) / (δ + 1) by
          field_simp [hc1.ne']]
        exact div_le_div_of_nonneg_right (by nlinarith) hc1.le
      linarith
    · have hu1_val : u 1 = x 1 + δ * w 1 / (δ + 1) := by
        simp only [u, p, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, vecPosPart_apply,
          weightVec_one_apply, max_eq_left (sub_nonneg.mpr hx1_gt.le)]
        field_simp [hc1.ne']; ring
      rw [hu1_val, hu0_val]; by_contra hlt; push Not at hlt
      have hdiff : x 0 - x 1 < δ * (w 1 - w 0) / (δ + 1) := by
        linarith [show δ * w 1 / (δ + 1) - δ * w 0 / (δ + 1) = δ * (w 1 - w 0) / (δ + 1) by ring]
      have hslab : x ∈ erowlSlab w δ := by
        rw [mem_erowlSlab_iff, abs_of_nonneg (sub_nonneg.mpr hle)]; exact hdiff
      have hbm : x ∈ erowlHalfspaceBackslashMinus w δ := by
        rw [mem_erowlHalfspaceBackslashMinus_iff]
        exact le_of_not_gt fun hbp ↦ hnc2 ⟨hbp, hslab⟩
      have hx1_div : w 1 / (δ + 1) < x 1 := by rwa [div_eq_inv_mul]
      have hs1 : x ∈ erowlHalfspaceSlash1Plus w δ := by
        rw [mem_erowlHalfspaceSlash1Plus_iff]
        linarith [mul_lt_mul_of_pos_left hx1_div hδ,
          show -x 0 + (δ + 1) * x 1 = -(x 0 - x 1) + δ * x 1 by ring,
          show -(δ * (w 1 - w 0) / (δ + 1)) + δ * (w 1 / (δ + 1)) = δ * w 0 / (δ + 1) by ring]
      have hs2 : x ∈ erowlHalfspaceSlash2Plus w δ := by
        rw [mem_erowlHalfspaceSlash2Plus_iff]
        linarith [mem_erowlHalfspaceSlash1Plus_iff.mp hs1,
          show -x 0 + (δ + 1) * x 1 ≤ (δ + 1) * x 0 - x 1 by nlinarith]
      exact hnc1 ⟨⟨hbm, hs1⟩, hs2⟩

private lemma coordSwap_mem_erowlRegionC1_iff {w : Fin 2 → ℝ} {δ : ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} :
    coordSwap x ∈ erowlRegionC1 w δ ↔ x ∈ erowlRegionC1 w δ := by
  simp only [mem_erowlRegionC1_iff, mem_erowlHalfspaceBackslashMinus_iff,
    mem_erowlHalfspaceSlash1Plus_iff, mem_erowlHalfspaceSlash2Plus_iff,
    coordSwap_zero_apply, coordSwap_one_apply]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨by linarith, by linarith⟩, by linarith⟩,
    fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨by linarith, by linarith⟩, by linarith⟩⟩

private lemma coordSwap_mem_erowlRegionC2_iff {w : Fin 2 → ℝ} {δ : ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} :
    coordSwap x ∈ erowlRegionC2 w δ ↔ x ∈ erowlRegionC2 w δ := by
  simp only [mem_erowlRegionC2_iff, mem_erowlHalfspaceBackslashPlus_iff, mem_erowlSlab_iff,
    coordSwap_zero_apply, coordSwap_one_apply, abs_sub_comm (x 1) (x 0)]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩⟩

/-- **Closed-form eROWL shrinkage on $\mathbb{R}_+^2$**: for $0 \le w_1 < w_2$, $\delta > 0$,
and $\mathbf{x} \in \mathbb{R}_+^2$, $R_\delta(\mathbf{x}) = \mathrm{erowlFormulaPos}\,
\mathbf{w}\,\delta\,\mathbf{x}$. -/
theorem erowlShrinkage_eq_formulaPos {w : Fin 2 → ℝ} (hw0 : 0 ≤ w 0) (hw : w 0 < w 1)
    {δ : ℝ} (hδ : 0 < δ) {x : EuclideanSpace ℝ (Fin 2)} (hx0 : 0 ≤ x 0) (hx1 : 0 ≤ x 1) :
    erowlShrinkage w δ x = erowlFormulaPos w δ x := by
  symm; rw [eq_erowlShrinkage_iff_mem_rowlRelaxedOp hw0 hw hδ]
  by_cases hc1 : x ∈ erowlRegionC1 w δ
  · obtain ⟨_, _, _, hmem, hlin⟩ := erowlRegionC1_derivation hw0 hw hδ hc1
    rwa [show (δ + 1) • x - δ • erowlFormulaPos w δ x = vec2 (erowlParamM w δ x)
      (erowlParamM w δ x) by rw [hlin, add_sub_cancel_right]]
  · by_cases hc2 : x ∈ erowlRegionC2 w δ
    · obtain ⟨_, _, _, hmem, hlin⟩ := erowlRegionC2_derivation hw0 hw hδ hc2
      rwa [show (δ + 1) • x - δ • erowlFormulaPos w δ x =
        vec2 ((x 0 + x 1) / 2 + δ * (w 0 + w 1) / (2 * (δ + 1)))
          ((x 0 + x 1) / 2 + δ * (w 0 + w 1) / (2 * (δ + 1))) by rw [hlin, add_sub_cancel_right]]
    · rw [erowlFormulaPos_apply, if_false_eq hc1, if_false_eq hc2]; split_ifs with hle
      · obtain ⟨hu0, hu1, hu_le, hp_eq⟩ := erowl_outer_ordered_mem hw0 hw hδ hx0 hx1 hc1 hc2 hle
        set p := vecPosPart (x - (δ + 1)⁻¹ • weightVec w); set u := (δ + 1) • x - δ • p
        rw [rowlRelaxedOp_eq_pos_of_nonneg hw0 hw.le hu0 hu1, rowlRelaxedOpPos_apply]
        rcases lt_or_eq_of_le hu_le with hlt | heq
        · rw [if_true_eq hlt, Set.mem_singleton_iff, hp_eq]
        · rw [if_false_eq (by linarith), if_true_eq heq.symm, closure_convexHull_pair_fin2, hp_eq]
          exact left_mem_segment _ _ _
      · have hlt_x : x 0 < x 1 := not_le.mp hle
        obtain ⟨hsu0, hsu1, hsu_le, hsp_eq⟩ := erowl_outer_ordered_mem hw0 hw hδ
          (by simpa using hx1) (by simpa using hx0) (coordSwap_mem_erowlRegionC1_iff.not.mpr hc1)
          (coordSwap_mem_erowlRegionC2_iff.not.mpr hc2) (by simpa using hlt_x.le)
        set p := vecPosPart (x - (δ + 1)⁻¹ • weightSwap w); set u := (δ + 1) • x - δ • p
        have hp_swap : vecPosPart (coordSwap x - (δ + 1)⁻¹ • weightVec w) = coordSwap p :=
          ext_fin2 (by simp [p]) (by simp [p])
        have hu_swap : (δ + 1) • coordSwap x -
            δ • vecPosPart (coordSwap x - (δ + 1)⁻¹ • weightVec w) = coordSwap u := by
          rw [hp_swap]; exact ext_fin2 (by simp [u]) (by simp [u])
        rw [hu_swap] at hsu0 hsu1 hsu_le hsp_eq; rw [hp_swap] at hsp_eq
        simp only [coordSwap_zero_apply, coordSwap_one_apply] at hsu0 hsu1 hsu_le
        have hp_eq : vecPosPart (u - weightSwap w) = p := ext_fin2
          (by simpa using congrArg (· 1) hsp_eq) (by simpa using congrArg (· 0) hsp_eq)
        rw [rowlRelaxedOp_eq_pos_of_nonneg hw0 hw.le hsu1 hsu0, rowlRelaxedOpPos_apply]
        rcases lt_or_eq_of_le hsu_le with hlt_u | heq_u
        · rw [if_false_eq (not_lt_of_gt hlt_u), if_false_eq hlt_u.ne, Set.mem_singleton_iff, hp_eq]
        · rw [if_false_eq (by linarith), if_true_eq heq_u, closure_convexHull_pair_fin2, hp_eq]
          exact right_mem_segment _ _ _

private lemma erowlFormulaPos_zero_coord {w : Fin 2 → ℝ} (hw0 : 0 ≤ w 0) (hw : w 0 < w 1)
    {δ : ℝ} (hδ : 0 < δ) {z : EuclideanSpace ℝ (Fin 2)} (hz0 : 0 ≤ z 0) (hz1 : 0 ≤ z 1) :
    (z 0 = 0 → erowlFormulaPos w δ z 0 = 0) ∧ (z 1 = 0 → erowlFormulaPos w δ z 1 = 0) := by
  have hc1 : 0 < δ + 1 := by linarith
  have hw1 : 0 < w 1 := lt_of_le_of_lt hw0 hw
  have hgap : δ * (w 1 - w 0) / (δ + 1) < (w 0 + w 1) / (δ + 1) + w 1 - w 0 := by
    have : ((w 0 + w 1) / (δ + 1) + w 1 - w 0) - δ * (w 1 - w 0) / (δ + 1) =
        2 * w 1 / (δ + 1) := by field_simp [hc1.ne']; ring
    linarith [show 0 < 2 * w 1 / (δ + 1) by positivity]
  have hnw0 : 0 ≤ (δ + 1)⁻¹ * w 0 := by positivity
  have hnw1 : 0 ≤ (δ + 1)⁻¹ * w 1 := by positivity
  refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_⟩
  · have hnc1 : z ∉ erowlRegionC1 w δ := fun hc ↦ by
      have hs2 := mem_erowlHalfspaceSlash2Plus_iff.mp hc.2
      rw [h0, mul_zero, zero_sub] at hs2; linarith [show 0 ≤ δ * w 0 / (δ + 1) by positivity]
    have hnc2 : z ∉ erowlRegionC2 w δ := fun hc ↦ by
      have hbp := mem_erowlHalfspaceBackslashPlus_iff.mp hc.1
      have hsl := mem_erowlSlab_iff.mp hc.2
      rw [h0, zero_add] at hbp; rw [h0, zero_sub, abs_neg, abs_of_nonneg hz1] at hsl; linarith
    rw [erowlFormulaPos_apply, if_false_eq hnc1, if_false_eq hnc2]
    split_ifs <;> simp [h0, hnw0, hnw1]
  · have hnc1 : z ∉ erowlRegionC1 w δ := fun hc ↦ by
      have hs1 := mem_erowlHalfspaceSlash1Plus_iff.mp hc.1.2
      rw [h1, mul_zero, add_zero] at hs1; linarith [show 0 ≤ δ * w 0 / (δ + 1) by positivity]
    have hnc2 : z ∉ erowlRegionC2 w δ := fun hc ↦ by
      have hbp := mem_erowlHalfspaceBackslashPlus_iff.mp hc.1
      have hsl := mem_erowlSlab_iff.mp hc.2
      rw [h1, add_zero] at hbp; rw [h1, sub_zero, abs_of_nonneg hz0] at hsl; linarith
    rw [erowlFormulaPos_apply, if_false_eq hnc1, if_false_eq hnc2]
    split_ifs <;> simp [h1, hnw0, hnw1]

private lemma erowlShrinkage_hadamard_vecUnitSign {w : Fin 2 → ℝ} (hw0 : 0 ≤ w 0) (hw : w 0 < w 1)
    {δ : ℝ} (hδ : 0 < δ) (z y : EuclideanSpace ℝ (Fin 2)) :
    erowlShrinkage w δ (hadamard (vecUnitSign z) y) =
      hadamard (vecUnitSign z) (erowlShrinkage w δ y) := by
  symm
  let φ : EuclideanSpace ℝ (Fin 2) → EReal :=
    fun q ↦ (((δ + 1)⁻¹ : ℝ) : EReal) * weaklyConvexEnv (rowlPenalty w) q
  have hsv := isSingleValuedProx_inv_add_one_mul
    (inGamma0_weaklyConvexEnv_rowlPenalty_add_halfNormSq hw0 hw.le) hδ
  rw [erowlShrinkage_apply, erowlShrinkage_apply, hsv.eq_sProx_iff_mem_proxSet, mem_proxSet_iff]
  have hmem := mem_proxSet_iff.mp (hsv.sProx_mem_proxSet y)
  have hφ_inv (v : EuclideanSpace ℝ (Fin 2)) :
      (((δ + 1)⁻¹ : ℝ) : EReal) * weaklyConvexEnv (rowlPenalty w) (hadamard (vecUnitSign z) v) =
        (((δ + 1)⁻¹ : ℝ) : EReal) * weaklyConvexEnv (rowlPenalty w) v := by
    rw [weaklyConvexEnv_rowlPenalty_eq_exact hw0 hw, weaklyConvexEnv_rowlPenalty_eq_exact hw0 hw,
      rowlEnvExact_apply, rowlEnvExact_apply]
    have h0 := congrArg (· 0) (vecAbs_hadamard_vecUnitSign z v)
    have h1 := congrArg (· 1) (vecAbs_hadamard_vecUnitSign z v)
    simp only [vecAbs_apply] at h0 h1; rw [h0, h1]
  have hnorm_inv (a b : EuclideanSpace ℝ (Fin 2)) :
      ‖hadamard (vecUnitSign z) a - hadamard (vecUnitSign z) b‖ = ‖a - b‖ := by
    rw [show hadamard (vecUnitSign z) a - hadamard (vecUnitSign z) b =
        hadamard (vecUnitSign z) (a - b) from ext_fin2
      (by simp only [PiLp.sub_apply, hadamard_apply, vecUnitSign_apply]; split_ifs <;> ring)
      (by simp only [PiLp.sub_apply, hadamard_apply, vecUnitSign_apply]; split_ifs <;> ring),
      norm_hadamard_vecUnitSign]
  intro q; have hq := hmem (hadamard (vecUnitSign z) q)
  rwa [← hφ_inv (sProx φ y), ← hφ_inv (hadamard (vecUnitSign z) q),
    hadamard_vecUnitSign_self z q, ← hnorm_inv y (sProx φ y),
    ← hnorm_inv y (hadamard (vecUnitSign z) q), hadamard_vecUnitSign_self z q] at hq

/-- **Sign equivariance of eROWL shrinkage**: for $0 \le w_1 < w_2$, $\delta > 0$, and every
$\mathbf{x} \in \mathbb{R}^2$,
$R_\delta(\mathbf{x}) = \mathrm{sgn}(\mathbf{x}) \odot R_\delta(|\mathbf{x}|)$. -/
theorem erowlShrinkage_sign_equivariant {w : Fin 2 → ℝ} (hw0 : 0 ≤ w 0) (hw : w 0 < w 1)
    {δ : ℝ} (hδ : 0 < δ) (x : EuclideanSpace ℝ (Fin 2)) :
    erowlShrinkage w δ x = hadamard (vecSign x) (erowlShrinkage w δ (vecAbs x)) := by
  conv_lhs => rw [← hadamard_vecUnitSign_vecAbs x]
  rw [erowlShrinkage_hadamard_vecUnitSign hw0 hw hδ x (vecAbs x)]
  obtain ⟨hz0, hz1⟩ := erowlFormulaPos_zero_coord (z := vecAbs x) hw0 hw hδ (by simp) (by simp)
  rw [erowlShrinkage_eq_formulaPos hw0 hw hδ (by simp) (by simp)]
  exact hadamard_vecUnitSign_eq_vecSign
    (fun h0 ↦ hz0 (by simp [h0])) (fun h1 ↦ hz1 (by simp [h1]))

/-- **Global closed-form formula for eROWL shrinkage on $\mathbb{R}^2$**: for $0 \le w_1 < w_2$,
$\delta > 0$, and every $\mathbf{x} \in \mathbb{R}^2$,
$R_\delta(\mathbf{x}) = \mathrm{erowlFormula}\,\mathbf{w}\,\delta\,\mathbf{x}$. -/
theorem erowlShrinkage_eq_formula {w : Fin 2 → ℝ} (hw0 : 0 ≤ w 0) (hw : w 0 < w 1)
    {δ : ℝ} (hδ : 0 < δ) (x : EuclideanSpace ℝ (Fin 2)) :
    erowlShrinkage w δ x = erowlFormula w δ x := by
  rw [erowlShrinkage_sign_equivariant hw0 hw hδ x,
    erowlShrinkage_eq_formulaPos hw0 hw hδ (by simp) (by simp), erowlFormula_apply]


end Papers.arxiv_2409_05316
