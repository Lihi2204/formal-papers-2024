module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Heinz H. Bauschke, Walaa M. Moursi, and Shambhavi Singh,
"Eckstein-Ferris-Pennanen-Robinson duality revisited: paramonotonicity, total Fenchel-Rockafellar
duality, and the Chambolle-Pock operator", arXiv:2412.11880v3 (arxivFinal.tex, Oct 28, 2025;
Optimization, 1-23 (2025), DOI 10.1080/02331934.2025.2577413), https://arxiv.org/abs/2412.11880.
Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 and
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2412_11880.Paramonotone
public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The Chambolle–Pock Operator in the Bredies–Chenchene–Lorenz–Naldi Framework

Formalization of Section 7 of `arXiv:2412.11880v3` (`arxivFinal.tex`, October 28, 2025): the
Chambolle–Pock (Primal-Dual Hybrid Gradient) operator for composite monotone inclusions on real
Hilbert spaces, its fixed-point identification with the saddle-point set, its representation and
metric firm nonexpansiveness inside the Bredies–Chenchene–Lorenz–Naldi (BCLN) block-preconditioned
resolvent framework, the reduced firmly nonexpansive operator associated with a factorization
$C C^* = \mathbf{M}$, and structural specializations to principal square-root factorizations,
dual solutions inside $\ker L^*$, scaled co-isometries $\sigma \tau L L^* = \mathrm{Id}_Y$, and
Douglas–Rachford splitting.

## Main declarations

All declarations live in `Papers.arxiv_2412_11880`:

- **Chambolle–Pock operator and fixed-point geometry**:
  `chambollePockOp`, `bclnT`, `mem_fixedPoints_chambollePockOp_iff`,
  `fixedPoints_chambollePockOp`, `isClosed_fixedPoints_chambollePockOp`,
  `convex_fixedPoints_chambollePockOp`, `mem_fixedPoints_bclnT_iff`, `fixedPoints_bclnT`,
  `fixedPoints_bclnT_eq_zeroSet_bclnA`, `isClosed_fixedPoints_bclnT`,
  `convex_fixedPoints_bclnT`, `fixedPoints_chambollePockOp_of_isParamonotone`,
  `fixedPoints_bclnT_of_isParamonotone`.
- **BCLN preconditioner, shifted inverse, weighted geometry, and reduced operator**:
  `bclnM`, `adjoint_bclnM`, `isSelfAdjoint_bclnM`, `isSymmetric_bclnM`, `inner_bclnM_self`,
  `inner_bclnM_self_nonneg`, `isPositive_bclnM`, `exists_isMetricOperator_bclnM_iff`,
  `metricNorm_bclnM_eq_zero_imp_eq_zero_iff`, `bclnInvAdd`, `opInv_opAdd_bclnA_bclnM`,
  `bclnInvAdd_omitted_L_counterexample`, `bclnT_eq_bclnInvAdd_comp_bclnM`,
  `bclnM_sub_bclnT_mem_bclnA`, `isMetricFirmlyNonexpansive_bclnT`,
  `metricNorm_bclnT_firm_nonexpansive`, `metricNorm_bclnT_sub_le_metricNorm`,
  `exists_isMetricOperator_and_isMetricFirmlyNonexpansive_bclnT`, `bclnReducedOp`,
  `isFirmlyNonexpansive_bclnReducedOp`, `fixedPoints_bclnReducedOp`,
  `isClosed_fixedPoints_bclnReducedOp`, `convex_fixedPoints_bclnReducedOp`.
- **General block factorization and dual solutions in $\ker L^*$**:
  `bclnGenC`, `adjoint_bclnGenC`, `bclnGenC_comp_adjoint`, `bclnSqrtR`, `isPositive_bclnSqrtR`,
  `isSelfAdjoint_bclnSqrtR`, `adjoint_bclnSqrtR`, `bclnSqrtR_comp_self`,
  `bclnGenC_bclnSqrtR_comp_adjoint`, `bclnSqrtR_apply_of_mem_ker_adjoint`,
  `bclnSqrtR_apply_of_mem_dualSol`, `fixedPoints_bclnReducedOp_bclnGenC_bclnSqrtR`.
- **Scaled-isometry regime ($\sigma \tau L L^* = \mathrm{Id}_Y$)**:
  `norm_adjoint_sq_of_scaledIso`, `norm_adjoint_of_scaledIso`,
  `isometry_sqrt_smul_adjoint_of_scaledIso`, `mul_norm_sq_le_one_of_scaledIso`,
  `mul_norm_comp_adjoint_eq_one_of_scaledIso`, `mul_norm_sq_eq_one_of_scaledIso`,
  `mul_norm_adjoint_sq_eq_one_of_scaledIso`, `isClosed_image_adjoint_of_scaledIso`,
  `nearestPointProj_image_adjoint_of_scaledIso`,
  `nearestPointProj_smul_image_adjoint_of_scaledIso`,
  `nearestPointProj_image_adjoint_unscaled_counterexample`, `bclnIsoC`,
  `adjoint_bclnIsoC_apply`, `bclnIsoC_comp_adjoint`, `fixedPoints_bclnReducedOp_bclnIsoC`,
  `sub_smul_adjoint_dualSol_eq_smul_fixedPoints`, `nearestPointProj_sub_smul_adjoint_dualSol`,
  `nearestPointProj_fixedPoints_bclnReducedOp_bclnIsoC`,
  `isClosed_sub_smul_adjoint_dualSol_of_scaledIso`,
  `convex_sub_smul_adjoint_dualSol_of_scaledIso`.
- **Douglas–Rachford specialization ($Y = X$, $L = \mathrm{Id}_X$, $\sigma = \tau = 1$)**:
  `bclnIsoC_one_id`, `adjoint_bclnIsoC_one_id`, `bclnReducedOp_one_id`,
  `fixedPoints_bclnReducedOp_one_id`.

## Source correspondence

Formalizes Section 7 (`\label{s:CP}`, lines 1514–1789) of `arXiv:2412.11880v3` (`arxivFinal.tex`,
October 28, 2025):
- `\label{e:T}` & `\label{p:CPpd}`: `chambollePockOp`, `bclnT`, `fixedPoints_chambollePockOp`,
  `isClosed_fixedPoints_chambollePockOp`, `convex_fixedPoints_chambollePockOp`, `fixedPoints_bclnT`,
  `fixedPoints_bclnT_eq_zeroSet_bclnA`, `isClosed_fixedPoints_bclnT`, `convex_fixedPoints_bclnT`.
- BCLN block operators, & `\label{e:Fixx1}`: `bclnM`,
  `inner_bclnM_self`, `isPositive_bclnM`, `exists_isMetricOperator_bclnM_iff`,
  `metricNorm_bclnM_eq_zero_imp_eq_zero_iff`, `bclnInvAdd`, `opInv_opAdd_bclnA_bclnM`,
  `bclnInvAdd_omitted_L_counterexample`, `bclnT_eq_bclnInvAdd_comp_bclnM`,
  `metricNorm_bclnT_firm_nonexpansive`, `metricNorm_bclnT_sub_le_metricNorm`,
  `isMetricFirmlyNonexpansive_bclnT`, `bclnReducedOp`,
  `isFirmlyNonexpansive_bclnReducedOp`, `fixedPoints_bclnReducedOp`,
  `isClosed_fixedPoints_bclnReducedOp`, `convex_fixedPoints_bclnReducedOp`.
- Subsection 7.1: `bclnGenC`, `bclnGenC_comp_adjoint`, `bclnSqrtR`,
  `isPositive_bclnSqrtR`, `adjoint_bclnSqrtR`, `bclnSqrtR_comp_self`,
  `bclnGenC_bclnSqrtR_comp_adjoint`.
- Subsection 7.2 ($K \subseteq \ker L^*$, arbitrary real Hilbert spaces $Y$):
  `bclnSqrtR_apply_of_mem_ker_adjoint`, `bclnSqrtR_apply_of_mem_dualSol`,
  `fixedPoints_bclnReducedOp_bclnGenC_bclnSqrtR`.
- Subsection 7.3:
  `norm_adjoint_sq_of_scaledIso`, `isometry_sqrt_smul_adjoint_of_scaledIso`,
  `mul_norm_comp_adjoint_eq_one_of_scaledIso`, `mul_norm_sq_eq_one_of_scaledIso`,
  `mul_norm_adjoint_sq_eq_one_of_scaledIso`, `isClosed_image_adjoint_of_scaledIso`,
  `image_adjoint_nonempty_isClosed_convex_of_scaledIso`,
  `nearestPointProj_image_adjoint_of_scaledIso`,
  `nearestPointProj_smul_image_adjoint_of_scaledIso`,
  `nearestPointProj_image_adjoint_unscaled_counterexample`, `bclnIsoC`, `adjoint_bclnIsoC_apply`,
  `bclnIsoC_comp_adjoint`, `fixedPoints_bclnReducedOp_bclnIsoC`,
  `nearestPointProj_sub_smul_adjoint_dualSol`,
  `nearestPointProj_fixedPoints_bclnReducedOp_bclnIsoC`,
  `isClosed_sub_smul_adjoint_dualSol_of_scaledIso`, `convex_sub_smul_adjoint_dualSol_of_scaledIso`.
- Subsection 7.4: `bclnIsoC_one_id`,
  `adjoint_bclnIsoC_one_id`, `bclnReducedOp_one_id`, `fixedPoints_bclnReducedOp_one_id`.

## Formalization Notes

Two formula discrepancies in Section 7 of `arXiv:2412.11880v3` (`arxivFinal.tex`) are repaired and
accompanied by explicit counterexamples satisfying all standing assumptions:

1. **Omitted operator $L$ in `\label{e:inv(A+M)}` (`arxivFinal.tex`, line 1595)**:
   The second component of $(\mathbf{A} + \mathbf{M})^{-1}(x, y)$ is printed as
   $J_{\tau B^{-1}}(2 \tau J_{\sigma A}(\sigma x) + \tau y)$, omitting $L$ (required both for type
   compatibility when $X \neq Y$ and numerically when $X = Y$; compare `\label{e:241128d}` on line
   2046, which includes $L$). The exact formula is
   $J_{\tau B^{-1}}(2 \tau L J_{\sigma A}(\sigma x) + \tau y)$, formalized in `bclnInvAdd` and
   verified in `opInv_opAdd_bclnA_bclnM`, with counterexample `bclnInvAdd_omitted_L_counterexample`
   on $X = Y = \mathbb{R}$.
2. **Missing scale factor $\sigma \tau$ in the scaled-isometry projection formulas
   (`arxivFinal.tex`, lines 1716 and 1720–1726)**:
   Under $\sigma \tau L L^* = \mathrm{Id}_Y$, the paper writes $P_{L^* V}(x) = L^*(P_V(L x))$ and
   $P_{\rho L^* V}(x) = \rho L^* P_V(L x / \rho)$, omitting the factor $\sigma \tau$ when
   $\sigma \tau \neq 1$. Because $\langle x - L^* v, L^*(w - v) \rangle =
   (\sigma \tau)^{-1} \langle \sigma \tau L x - v, w - v \rangle$, the exact identities are
   $P_{L^* V}(x) = L^*(P_V(\sigma \tau L x))$ (`nearestPointProj_image_adjoint_of_scaledIso`) and
   $P_{\rho L^* V}(x) = \rho L^* P_V((\sigma \tau / \rho) L x)$
   (`nearestPointProj_smul_image_adjoint_of_scaledIso`), with counterexample
   `nearestPointProj_image_adjoint_unscaled_counterexample` on $X = Y = \mathbb{R}$ at
   $\sigma = \tau = 1 / 2$ and $L = 2\,\mathrm{Id}_{\mathbb{R}}$.
-/

@[expose] public section

namespace Papers.arxiv_2412_11880

open MonotoneOperator Set
open scoped InnerProductSpace Pointwise

/-! ### Chambolle–Pock Operator and Fixed-Point Characterization -/

section ChambollePockOperator

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- The Chambolle–Pock (Primal-Dual Hybrid Gradient) operator on $X \times Y$ associated with the
composite monotone inclusion triple $(A, L, B)$ and step sizes $\sigma, \tau \in \mathbb{R}$,
mapping $(x, y)$ to $(x^+, J_{\tau B^{-1}}(y + \tau L(2 x^+ - x)))$ where
$x^+ := J_{\sigma A}(x - \sigma L^* y)$. -/
noncomputable def chambollePockOp (A : X → Set X) (L : X →L[ℝ] Y) (B : Y → Set Y)
    (σ τ : ℝ) (p : X × Y) : X × Y :=
  let xPlus := resolvent A σ (p.1 - σ • L.adjoint p.2)
  (xPlus, resolvent (opInv B) τ (p.2 + τ • L ((2 : ℝ) • xPlus - p.1)))

theorem chambollePockOp_def (A : X → Set X) (L : X →L[ℝ] Y) (B : Y → Set Y) (σ τ : ℝ) :
    chambollePockOp A L B σ τ = fun p ↦
      let xPlus := resolvent A σ (p.1 - σ • L.adjoint p.2)
      (xPlus, resolvent (opInv B) τ (p.2 + τ • L ((2 : ℝ) • xPlus - p.1))) := rfl
@[simp, grind =] theorem chambollePockOp_apply (A : X → Set X) (L : X →L[ℝ] Y) (B : Y → Set Y)
    (σ τ : ℝ) (p : X × Y) :
    chambollePockOp A L B σ τ p =
      (resolvent A σ (p.1 - σ • L.adjoint p.2),
        resolvent (opInv B) τ
          (p.2 + τ • L ((2 : ℝ) • resolvent A σ (p.1 - σ • L.adjoint p.2) - p.1))) := rfl
/-- Primal coordinate $(x^+)$ of `chambollePockOp A L B σ τ p`. -/
theorem chambollePockOp_fst (A : X → Set X) (L : X →L[ℝ] Y) (B : Y → Set Y)
    (σ τ : ℝ) (p : X × Y) :
    (chambollePockOp A L B σ τ p).1 = resolvent A σ (p.1 - σ • L.adjoint p.2) := rfl
/-- Dual coordinate $(y^+)$ of `chambollePockOp A L B σ τ p`. -/
theorem chambollePockOp_snd (A : X → Set X) (L : X →L[ℝ] Y) (B : Y → Set Y)
    (σ τ : ℝ) (p : X × Y) :
    (chambollePockOp A L B σ τ p).2 =
      resolvent (opInv B) τ
        (p.2 + τ • L ((2 : ℝ) • resolvent A σ (p.1 - σ • L.adjoint p.2) - p.1)) := rfl

/-- The Chambolle–Pock operator transported to the $L^2$ Hilbert direct sum `WithLp 2 (X × Y)`. -/
noncomputable def bclnT (A : X → Set X) (L : X →L[ℝ] Y) (B : Y → Set Y)
    (σ τ : ℝ) (p : WithLp 2 (X × Y)) : WithLp 2 (X × Y) :=
  WithLp.toLp 2 (chambollePockOp A L B σ τ p.ofLp)
theorem bclnT_def (A : X → Set X) (L : X →L[ℝ] Y) (B : Y → Set Y) (σ τ : ℝ) :
    bclnT A L B σ τ = fun p ↦ WithLp.toLp 2 (chambollePockOp A L B σ τ p.ofLp) := rfl
@[simp, grind =] theorem bclnT_apply (A : X → Set X) (L : X →L[ℝ] Y) (B : Y → Set Y)
    (σ τ : ℝ) (p : WithLp 2 (X × Y)) :
    bclnT A L B σ τ p = WithLp.toLp 2 (chambollePockOp A L B σ τ p.ofLp) := rfl
@[simp, grind =] theorem ofLp_bclnT (A : X → Set X) (L : X →L[ℝ] Y) (B : Y → Set Y)
    (σ τ : ℝ) (p : WithLp 2 (X × Y)) :
    (bclnT A L B σ τ p).ofLp = chambollePockOp A L B σ τ p.ofLp := rfl
/-- Primal coordinate of `bclnT A L B σ τ p`. -/
theorem bclnT_fst (A : X → Set X) (L : X →L[ℝ] Y) (B : Y → Set Y)
    (σ τ : ℝ) (p : WithLp 2 (X × Y)) :
    (bclnT A L B σ τ p).fst = resolvent A σ (p.fst - σ • L.adjoint p.snd) := rfl
/-- Dual coordinate of `bclnT A L B σ τ p`. -/
theorem bclnT_snd (A : X → Set X) (L : X →L[ℝ] Y) (B : Y → Set Y)
    (σ τ : ℝ) (p : WithLp 2 (X × Y)) :
    (bclnT A L B σ τ p).snd =
      resolvent (opInv B) τ
        (p.snd + τ • L ((2 : ℝ) • resolvent A σ (p.fst - σ • L.adjoint p.snd) - p.fst)) := rfl

/-- Pointwise fixed-point characterization of the Chambolle–Pock operator: for maximally monotone
$A$ and $B$ and positive step sizes $\sigma, \tau > 0$, $(x, y)$ is fixed by
`chambollePockOp A L B σ τ` if and only if $(x, y) \in \mathbf{S}$. -/
theorem mem_fixedPoints_chambollePockOp_iff {A : X → Set X} {L : X →L[ℝ] Y} {B : Y → Set Y}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    {p : X × Y} :
    p ∈ Function.fixedPoints (chambollePockOp A L B σ τ) ↔ p ∈ saddleSet A L B := by
  rcases p with ⟨x, y⟩
  change chambollePockOp A L B σ τ (x, y) = (x, y) ↔ (x, y) ∈ saddleSet A L B
  rw [chambollePockOp_apply, Prod.mk.injEq, mem_saddleSet_iff]
  refine ⟨fun ⟨hx, hy⟩ ↦ ?_, fun ⟨hAx, hBy⟩ ↦ ?_⟩
  · rw [hx, two_smul, add_sub_cancel_right] at hy
    exact ⟨by simpa [inv_smul_smul₀ hσ.ne'] using (hA.eq_resolvent_iff_mem hσ).mp hx.symm,
      by simpa [inv_smul_smul₀ hτ.ne'] using (hB.opInv.eq_resolvent_iff_mem hτ).mp hy.symm⟩
  · have hx : resolvent A σ (x - σ • L.adjoint y) = x :=
      ((hA.eq_resolvent_iff_mem hσ).mpr (by simpa [inv_smul_smul₀ hσ.ne'] using hAx)).symm
    refine ⟨hx, ?_⟩
    rw [hx, two_smul, add_sub_cancel_right]
    exact ((hB.opInv.eq_resolvent_iff_mem hτ).mpr (by simpa [inv_smul_smul₀ hτ.ne'] using hBy)).symm

/-- For maximally monotone $A$ and $B$ and $\sigma, \tau > 0$, the fixed-point set of the
Chambolle–Pock operator coincides with the saddle-point set $\mathbf{S}$. -/
theorem fixedPoints_chambollePockOp {A : X → Set X} (L : X →L[ℝ] Y) {B : Y → Set Y}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) :
    Function.fixedPoints (chambollePockOp A L B σ τ) = saddleSet A L B :=
  Set.ext fun _ ↦ mem_fixedPoints_chambollePockOp_iff hA hB hσ hτ
/-- For maximally monotone $A$ and $B$ and $\sigma, \tau > 0$, the fixed-point set of
`chambollePockOp A L B σ τ` is closed in $X \times Y$. -/
theorem isClosed_fixedPoints_chambollePockOp {A : X → Set X} (L : X →L[ℝ] Y) {B : Y → Set Y}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) :
    IsClosed (Function.fixedPoints (chambollePockOp A L B σ τ)) := by
  rw [fixedPoints_chambollePockOp L hA hB hσ hτ]; exact isClosed_saddleSet L hA hB
/-- For maximally monotone $A$ and $B$ and $\sigma, \tau > 0$, the fixed-point set of
`chambollePockOp A L B σ τ` is convex in $X \times Y$. -/
theorem convex_fixedPoints_chambollePockOp {A : X → Set X} (L : X →L[ℝ] Y) {B : Y → Set Y}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) :
    Convex ℝ (Function.fixedPoints (chambollePockOp A L B σ τ)) := by
  rw [fixedPoints_chambollePockOp L hA hB hσ hτ]; exact convex_saddleSet L hA hB
/-- Pointwise fixed-point characterization of `bclnT` on `WithLp 2 (X × Y)`. -/
theorem mem_fixedPoints_bclnT_iff {A : X → Set X} {L : X →L[ℝ] Y} {B : Y → Set Y}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    {p : WithLp 2 (X × Y)} :
    p ∈ Function.fixedPoints (bclnT A L B σ τ) ↔ p.ofLp ∈ saddleSet A L B := by
  rw [← mem_fixedPoints_chambollePockOp_iff hA hB hσ hτ]
  change bclnT A L B σ τ p = p ↔ chambollePockOp A L B σ τ p.ofLp = p.ofLp
  rw [← (WithLp.ofLp_injective 2).eq_iff, ofLp_bclnT]
/-- For maximally monotone $A$ and $B$ and $\sigma, \tau > 0$, the fixed-point set of `bclnT` is
`WithLp.ofLp ⁻¹' saddleSet A L B`. -/
theorem fixedPoints_bclnT {A : X → Set X} (L : X →L[ℝ] Y) {B : Y → Set Y}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) :
    Function.fixedPoints (bclnT A L B σ τ) = WithLp.ofLp ⁻¹' saddleSet A L B :=
  Set.ext fun _ ↦ mem_fixedPoints_bclnT_iff hA hB hσ hτ
/-- For maximally monotone $A$ and $B$ and $\sigma, \tau > 0$, the fixed-point set of `bclnT`
coincides with the zero set of the primal-dual monotone operator `bclnA A L B`. -/
theorem fixedPoints_bclnT_eq_zeroSet_bclnA {A : X → Set X} (L : X →L[ℝ] Y) {B : Y → Set Y}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) :
    Function.fixedPoints (bclnT A L B σ τ) = zeroSet (bclnA A L B) := by
  rw [fixedPoints_bclnT L hA hB hσ hτ, zeroSet_bclnA]
/-- For maximally monotone $A$ and $B$ and $\sigma, \tau > 0$, the fixed-point set of `bclnT` is
closed in `WithLp 2 (X × Y)`. -/
theorem isClosed_fixedPoints_bclnT {A : X → Set X} (L : X →L[ℝ] Y) {B : Y → Set Y}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) :
    IsClosed (Function.fixedPoints (bclnT A L B σ τ)) := by
  rw [fixedPoints_bclnT_eq_zeroSet_bclnA L hA hB hσ hτ]
  exact (isMaximalMonotone_bclnA L hA hB).isClosed_zeroSet
/-- For maximally monotone $A$ and $B$ and $\sigma, \tau > 0$, the fixed-point set of `bclnT` is
convex in `WithLp 2 (X × Y)`. -/
theorem convex_fixedPoints_bclnT {A : X → Set X} (L : X →L[ℝ] Y) {B : Y → Set Y}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) :
    Convex ℝ (Function.fixedPoints (bclnT A L B σ τ)) := by
  rw [fixedPoints_bclnT_eq_zeroSet_bclnA L hA hB hσ hτ]
  exact (isMaximalMonotone_bclnA L hA hB).convex_zeroSet
/-- Rectangular decomposition of Chambolle–Pock fixed points under paramonotonicity: if $A$ and $B$
are maximally monotone and paramonotone and $\sigma, \tau > 0$, then
$\mathrm{Fix}(\mathbf{T}) = Z \times K$. -/
theorem fixedPoints_chambollePockOp_of_isParamonotone {A : X → Set X} (L : X →L[ℝ] Y)
    {B : Y → Set Y} (hA_max : IsMaximalMonotone A) (hB_max : IsMaximalMonotone B)
    (hA_para : IsParamonotone A) (hB_para : IsParamonotone B)
    {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) :
    Function.fixedPoints (chambollePockOp A L B σ τ) = primalSol A L B ×ˢ dualSol A L B := by
  rw [fixedPoints_chambollePockOp L hA_max hB_max hσ hτ, saddleSet_eq_prod hA_para hB_para]
/-- Rectangular decomposition of `bclnT` fixed points on `WithLp 2 (X × Y)` under
paramonotonicity. -/
theorem fixedPoints_bclnT_of_isParamonotone {A : X → Set X} (L : X →L[ℝ] Y)
    {B : Y → Set Y} (hA_max : IsMaximalMonotone A) (hB_max : IsMaximalMonotone B)
    (hA_para : IsParamonotone A) (hB_para : IsParamonotone B)
    {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) :
    Function.fixedPoints (bclnT A L B σ τ) =
      WithLp.ofLp ⁻¹' (primalSol A L B ×ˢ dualSol A L B) := by
  rw [fixedPoints_bclnT L hA_max hB_max hσ hτ, saddleSet_eq_prod hA_para hB_para]

end ChambollePockOperator

/-! ### BCLN Block Preconditioner, Shifted Inverse, and Reduced Operator -/

section BCLNInvAddDefs

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Explicit single-valued inverse $(\mathbf{A} + \mathbf{M})^{-1}$ on `WithLp 2 (X × Y)`, mapping
$(x, y)$ to $(u, J_{\tau B^{-1}}(2 \tau L u + \tau y))$ where $u := J_{\sigma A}(\sigma x)$. -/
noncomputable def bclnInvAdd (A : X → Set X) (L : X →L[ℝ] Y) (B : Y → Set Y)
    (σ τ : ℝ) (p : WithLp 2 (X × Y)) : WithLp 2 (X × Y) :=
  let u := resolvent A σ (σ • p.fst)
  WithLp.toLp 2 (u, resolvent (opInv B) τ ((2 * τ) • L u + τ • p.snd))

theorem bclnInvAdd_def (A : X → Set X) (L : X →L[ℝ] Y) (B : Y → Set Y) (σ τ : ℝ) :
    bclnInvAdd A L B σ τ = fun p ↦
      let u := resolvent A σ (σ • p.fst)
      WithLp.toLp 2 (u, resolvent (opInv B) τ ((2 * τ) • L u + τ • p.snd)) := rfl
@[simp, grind =] theorem bclnInvAdd_apply (A : X → Set X) (L : X →L[ℝ] Y) (B : Y → Set Y)
    (σ τ : ℝ) (p : WithLp 2 (X × Y)) :
    bclnInvAdd A L B σ τ p =
      WithLp.toLp 2 (resolvent A σ (σ • p.fst),
        resolvent (opInv B) τ ((2 * τ) • L (resolvent A σ (σ • p.fst)) + τ • p.snd)) := rfl
/-- Primal coordinate of `bclnInvAdd A L B σ τ p`. -/
theorem bclnInvAdd_fst (A : X → Set X) (L : X →L[ℝ] Y) (B : Y → Set Y)
    (σ τ : ℝ) (p : WithLp 2 (X × Y)) :
    (bclnInvAdd A L B σ τ p).fst = resolvent A σ (σ • p.fst) := rfl
/-- Dual coordinate of `bclnInvAdd A L B σ τ p`. -/
theorem bclnInvAdd_snd (A : X → Set X) (L : X →L[ℝ] Y) (B : Y → Set Y)
    (σ τ : ℝ) (p : WithLp 2 (X × Y)) :
    (bclnInvAdd A L B σ τ p).snd =
      resolvent (opInv B) τ ((2 * τ) • L (resolvent A σ (σ • p.fst)) + τ • p.snd) := rfl
end BCLNInvAddDefs

section BCLNPreconditioner

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- The Bredies–Chenchene–Lorenz–Naldi self-adjoint block preconditioner
$\mathbf{M} = \begin{bmatrix} \sigma^{-1} \mathrm{Id}_X & -L^* \\ -L & \tau^{-1} \mathrm{Id}_Y
\end{bmatrix}$ on `WithLp 2 (X × Y)`. -/
noncomputable def bclnM (σ τ : ℝ) (L : X →L[ℝ] Y) :
    WithLp 2 (X × Y) →L[ℝ] WithLp 2 (X × Y) :=
  ContinuousLinearMap.blockOp ((1 / σ) • .id ℝ X) (-L.adjoint) (-L) ((1 / τ) • .id ℝ Y)
theorem bclnM_def (σ τ : ℝ) (L : X →L[ℝ] Y) :
    bclnM σ τ L =
      ContinuousLinearMap.blockOp ((1 / σ) • .id ℝ X) (-L.adjoint) (-L) ((1 / τ) • .id ℝ Y) := rfl
@[simp, grind =] theorem bclnM_apply (σ τ : ℝ) (L : X →L[ℝ] Y) (p : WithLp 2 (X × Y)) :
    bclnM σ τ L p =
      WithLp.toLp 2 ((1 / σ) • p.fst - L.adjoint p.snd, -L p.fst + (1 / τ) • p.snd) := by
  simp [bclnM_def, sub_eq_add_neg]
/-- Primal coordinate of `bclnM σ τ L p`. -/
theorem bclnM_fst (σ τ : ℝ) (L : X →L[ℝ] Y) (p : WithLp 2 (X × Y)) :
    (bclnM σ τ L p).fst = (1 / σ) • p.fst - L.adjoint p.snd := by simp
/-- Dual coordinate of `bclnM σ τ L p`. -/
theorem bclnM_snd (σ τ : ℝ) (L : X →L[ℝ] Y) (p : WithLp 2 (X × Y)) :
    (bclnM σ τ L p).snd = -L p.fst + (1 / τ) • p.snd := by simp

/-- The BCLN preconditioner `bclnM σ τ L` equals its Hilbert-space adjoint. -/
@[simp, grind =]
theorem adjoint_bclnM (σ τ : ℝ) (L : X →L[ℝ] Y) : (bclnM σ τ L).adjoint = bclnM σ τ L := by
  rw [bclnM_def, ContinuousLinearMap.adjoint_blockOp]; simp [ContinuousLinearMap.adjoint_id]

/-- The BCLN preconditioner `bclnM σ τ L` is self-adjoint. -/
theorem isSelfAdjoint_bclnM (σ τ : ℝ) (L : X →L[ℝ] Y) :
    IsSelfAdjoint (bclnM σ τ L) :=
  ContinuousLinearMap.isSelfAdjoint_iff'.mpr (adjoint_bclnM σ τ L)

/-- The underlying linear map of `bclnM σ τ L` is symmetric with respect to the inner product. -/
theorem isSymmetric_bclnM (σ τ : ℝ) (L : X →L[ℝ] Y) :
    (bclnM σ τ L).toLinearMap.IsSymmetric := fun u v ↦ by
  change ⟪bclnM σ τ L u, v⟫_ℝ = ⟪u, bclnM σ τ L v⟫_ℝ
  rw [← ContinuousLinearMap.adjoint_inner_right, adjoint_bclnM]

/-- Quadratic-form completion of the square for the BCLN preconditioner when $\sigma \neq 0$ and
$\tau \neq 0$:
$\langle p, \mathbf{M} p \rangle = \sigma^{-1} \|x - \sigma L^* y\|^2 +
\tau^{-1}(\|y\|^2 - \sigma \tau \|L^* y\|^2)$. -/
theorem inner_bclnM_self {σ τ : ℝ} (hσ : σ ≠ 0) (hτ : τ ≠ 0) (L : X →L[ℝ] Y)
    (p : WithLp 2 (X × Y)) :
    ⟪p, bclnM σ τ L p⟫_ℝ =
      (1 / σ) * ‖p.fst - σ • L.adjoint p.snd‖ ^ 2 +
        (1 / τ) * (‖p.snd‖ ^ 2 - σ * τ * ‖L.adjoint p.snd‖ ^ 2) := by
  rw [bclnM_def, ContinuousLinearMap.inner_blockOp_apply]
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, FunLike.coe_neg,
    Pi.neg_apply, real_inner_smul_right, inner_neg_right, real_inner_self_eq_norm_sq]
  rw [← ContinuousLinearMap.adjoint_inner_left L p.fst p.snd, real_inner_comm (L.adjoint p.snd),
    norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_comm (L.adjoint p.snd) p.fst]
  field_simp [hσ, hτ]
  ring

private lemma mul_norm_adjoint_apply_sq_le (L : X →L[ℝ] Y) (y : Y) :
    ‖L.adjoint y‖ ^ 2 ≤ ‖L‖ ^ 2 * ‖y‖ ^ 2 := by
  have h1 : ‖L.adjoint y‖ ≤ ‖L‖ * ‖y‖ := by
    simpa [ContinuousLinearMap.adjoint.norm_map L] using L.adjoint.le_opNorm y
  calc ‖L.adjoint y‖ ^ 2 ≤ (‖L‖ * ‖y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = ‖L‖ ^ 2 * ‖y‖ ^ 2 := mul_pow _ _ 2

/-- Positive semidefiniteness of the BCLN quadratic form: when $\sigma > 0$, $\tau > 0$, and
$\sigma \tau \|L\|^2 \le 1$, $\langle p, \mathbf{M} p \rangle \ge 0$ for all $p$. -/
theorem inner_bclnM_self_nonneg {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) {L : X →L[ℝ] Y}
    (hL : σ * τ * ‖L‖ ^ 2 ≤ 1) (p : WithLp 2 (X × Y)) :
    0 ≤ ⟪p, bclnM σ τ L p⟫_ℝ := by
  rw [inner_bclnM_self hσ.ne' hτ.ne']
  have hsub : 0 ≤ ‖p.snd‖ ^ 2 - σ * τ * ‖L.adjoint p.snd‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left (mul_norm_adjoint_apply_sq_le L p.snd)
      (mul_nonneg hσ.le hτ.le)
    have hbd : σ * τ * (‖L‖ ^ 2 * ‖p.snd‖ ^ 2) ≤ 1 * ‖p.snd‖ ^ 2 := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hL (sq_nonneg _)
    linarith
  positivity

/-- For $\sigma > 0$, $\tau > 0$, and $\sigma \tau \|L\|^2 \le 1$, `bclnM σ τ L` is a positive
self-adjoint operator on `WithLp 2 (X × Y)`. -/
theorem isPositive_bclnM {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) {L : X →L[ℝ] Y}
    (hL : σ * τ * ‖L‖ ^ 2 ≤ 1) :
    (bclnM σ τ L).IsPositive := by
  rw [ContinuousLinearMap.isPositive_def']
  refine ⟨isSelfAdjoint_bclnM σ τ L, fun p ↦ ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf, RCLike.re_to_real, real_inner_comm]
  exact inner_bclnM_self_nonneg hσ hτ hL p

/-- Spectral coercivity equivalence for the BCLN preconditioner: for $\sigma > 0$ and $\tau > 0$,
`bclnM σ τ L` is a uniformly positive-definite metric operator if and only if
$\sigma \tau \|L\|^2 < 1$. -/
theorem exists_isMetricOperator_bclnM_iff {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (L : X →L[ℝ] Y) :
    (∃ lMin lMax : ℝ, IsMetricOperator (bclnM σ τ L) lMin lMax) ↔ σ * τ * ‖L‖ ^ 2 < 1 := by
  constructor
  · rintro ⟨lMin, lMax, hM⟩
    have hlMin : 0 < lMin := hM.pos_lower
    by_cases hY : ∀ y : Y, y = 0
    · have hL0 : L = 0 := ContinuousLinearMap.ext fun x ↦ hY (L x)
      simp [hL0]
    · push Not at hY
      obtain ⟨y₀, hy₀⟩ := hY
      have hineq : ∀ y : Y, σ * τ * ‖L.adjoint y‖ ^ 2 ≤ (1 - τ * lMin) * ‖y‖ ^ 2 := fun y ↦ by
        let p : WithLp 2 (X × Y) := WithLp.toLp 2 (σ • L.adjoint y, y)
        have hlow := hM.lower_le p
        have hqp := inner_bclnM_self hσ.ne' hτ.ne' L p
        simp only [p, WithLp.toLp_fst, WithLp.toLp_snd, sub_self, norm_zero, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add] at hqp
        have hp_norm : ‖y‖ ^ 2 ≤ ‖p‖ ^ 2 := by
          rw [WithLp.prod_norm_sq_eq_of_L2]
          simp only [p, WithLp.toLp_fst, WithLp.toLp_snd]
          linarith [sq_nonneg ‖σ • L.adjoint y‖]
        have hcomb : lMin * ‖y‖ ^ 2 ≤ (1 / τ) * (‖y‖ ^ 2 - σ * τ * ‖L.adjoint y‖ ^ 2) :=
          (mul_le_mul_of_nonneg_left hp_norm hlMin.le).trans (hlow.trans_eq hqp)
        have hmul := mul_le_mul_of_nonneg_left hcomb hτ.le
        have hrhs : τ * (1 / τ * (‖y‖ ^ 2 - σ * τ * ‖L.adjoint y‖ ^ 2)) =
            ‖y‖ ^ 2 - σ * τ * ‖L.adjoint y‖ ^ 2 := by field_simp [hτ.ne']
        linarith
      have h1_nonneg : 0 ≤ 1 - τ * lMin := by
        have h0 := hineq y₀
        have hy₀_pos : 0 < ‖y₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hy₀)
        have hnn : 0 ≤ (1 - τ * lMin) * ‖y₀‖ ^ 2 :=
          (mul_nonneg (mul_nonneg hσ.le hτ.le) (sq_nonneg _)).trans h0
        exact nonneg_of_mul_nonneg_left hnn hy₀_pos
      set c : ℝ := Real.sqrt ((1 - τ * lMin) / (σ * τ))
      have hc_nn : 0 ≤ (1 - τ * lMin) / (σ * τ) := div_nonneg h1_nonneg (mul_pos hσ hτ).le
      have hop : ‖L.adjoint‖ ≤ c := by
        refine L.adjoint.opNorm_le_bound (Real.sqrt_nonneg _) fun y ↦ ?_
        have hy_sq : ‖L.adjoint y‖ ^ 2 ≤ (c * ‖y‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hc_nn, div_mul_eq_mul_div, le_div_iff₀ (mul_pos hσ hτ)]
          linarith [hineq y]
        have habs := sq_le_sq.mp hy_sq
        rwa [abs_of_nonneg (norm_nonneg _),
          abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))] at habs
      have hop_sq : ‖L‖ ^ 2 ≤ (1 - τ * lMin) / (σ * τ) := by
        rw [← ContinuousLinearMap.adjoint.norm_map L, ← Real.sq_sqrt hc_nn]
        exact pow_le_pow_left₀ (norm_nonneg _) hop 2
      have hmul := (le_div_iff₀ (mul_pos hσ hτ)).mp hop_sq
      linarith [mul_pos hτ hlMin]
  · intro hL
    set δ : ℝ := 1 - σ * τ * ‖L‖ ^ 2
    have hδ : 0 < δ := sub_pos.mpr hL
    have hden : 0 < 1 + 2 * σ ^ 2 * ‖L‖ ^ 2 := by positivity
    set lMin : ℝ := min (1 / (2 * σ)) (δ / (τ * (1 + 2 * σ ^ 2 * ‖L‖ ^ 2)))
    refine ⟨lMin, ‖bclnM σ τ L‖, isSymmetric_bclnM σ τ L,
      lt_min (by positivity) (by positivity), fun p ↦ ?_, fun p ↦ ?_⟩
    · set w : X := p.fst - σ • L.adjoint p.snd
      have hfst_le : ‖p.fst‖ ≤ ‖w‖ + σ * ‖L‖ * ‖p.snd‖ := by
        calc ‖p.fst‖ = ‖w + σ • L.adjoint p.snd‖ := congrArg norm (by simp [w])
          _ ≤ ‖w‖ + ‖σ • L.adjoint p.snd‖ := norm_add_le _ _
          _ ≤ ‖w‖ + σ * (‖L‖ * ‖p.snd‖) := by
              rw [norm_smul, Real.norm_of_nonneg hσ.le]; gcongr
              simpa [ContinuousLinearMap.adjoint.norm_map L] using L.adjoint.le_opNorm p.snd
          _ = ‖w‖ + σ * ‖L‖ * ‖p.snd‖ := by ring
      have hfst_sq : ‖p.fst‖ ^ 2 ≤ 2 * ‖w‖ ^ 2 + 2 * σ ^ 2 * ‖L‖ ^ 2 * ‖p.snd‖ ^ 2 := by
        nlinarith [sq_nonneg (‖w‖ - σ * ‖L‖ * ‖p.snd‖), pow_le_pow_left₀ (norm_nonneg _) hfst_le 2]
      have hl₁ : 2 * lMin ≤ 1 / σ := by
        linarith [min_le_left (1 / (2 * σ)) (δ / (τ * (1 + 2 * σ ^ 2 * ‖L‖ ^ 2))),
          show 2 * (1 / (2 * σ)) = 1 / σ by field_simp [hσ.ne']]
      have hl₂ : (1 + 2 * σ ^ 2 * ‖L‖ ^ 2) * lMin ≤ δ / τ := by
        have hmul := mul_le_mul_of_nonneg_left (min_le_right (1 / (2 * σ))
          (δ / (τ * (1 + 2 * σ ^ 2 * ‖L‖ ^ 2)))) hden.le
        rwa [show (1 + 2 * σ ^ 2 * ‖L‖ ^ 2) * (δ / (τ * (1 + 2 * σ ^ 2 * ‖L‖ ^ 2))) =
          δ / τ by field_simp [hτ.ne', hden.ne']] at hmul
      have hysnd : δ * ‖p.snd‖ ^ 2 ≤ ‖p.snd‖ ^ 2 - σ * τ * ‖L.adjoint p.snd‖ ^ 2 := by
        have hm := mul_le_mul_of_nonneg_left (mul_norm_adjoint_apply_sq_le L p.snd)
          (mul_nonneg hσ.le hτ.le)
        dsimp only [δ]; linarith
      calc lMin * ‖p‖ ^ 2
          = lMin * (‖p.fst‖ ^ 2 + ‖p.snd‖ ^ 2) := by rw [WithLp.prod_norm_sq_eq_of_L2]
        _ ≤ lMin * (2 * ‖w‖ ^ 2 + 2 * σ ^ 2 * ‖L‖ ^ 2 * ‖p.snd‖ ^ 2 + ‖p.snd‖ ^ 2) := by gcongr
        _ = (2 * lMin) * ‖w‖ ^ 2 + ((1 + 2 * σ ^ 2 * ‖L‖ ^ 2) * lMin) * ‖p.snd‖ ^ 2 := by ring
        _ ≤ (1 / σ) * ‖w‖ ^ 2 + (δ / τ) * ‖p.snd‖ ^ 2 := by gcongr
        _ = (1 / σ) * ‖w‖ ^ 2 + (1 / τ) * (δ * ‖p.snd‖ ^ 2) := by ring
        _ ≤ (1 / σ) * ‖w‖ ^ 2 + (1 / τ) * (‖p.snd‖ ^ 2 - σ * τ * ‖L.adjoint p.snd‖ ^ 2) := by
            gcongr
        _ = ⟪p, bclnM σ τ L p⟫_ℝ := (inner_bclnM_self hσ.ne' hτ.ne' L p).symm
    · calc ⟪p, bclnM σ τ L p⟫_ℝ ≤ ‖p‖ * ‖bclnM σ τ L p‖ := real_inner_le_norm _ _
        _ ≤ ‖p‖ * (‖bclnM σ τ L‖ * ‖p‖) :=
            mul_le_mul_of_nonneg_left ((bclnM σ τ L).le_opNorm p) (norm_nonneg p)
        _ = ‖bclnM σ τ L‖ * ‖p‖ ^ 2 := by ring

/-- When $Y$ is finite-dimensional, $\sigma > 0$, $\tau > 0$, and $\sigma \tau \|L\|^2 \le 1$, the
seminorm `metricNorm (bclnM σ τ L)` is point-separating (hence a norm) if and only if
$\sigma \tau \|L\|^2 < 1$. -/
theorem metricNorm_bclnM_eq_zero_imp_eq_zero_iff [FiniteDimensional ℝ Y]
    {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) {L : X →L[ℝ] Y} (hL : σ * τ * ‖L‖ ^ 2 ≤ 1) :
    (∀ p : WithLp 2 (X × Y), metricNorm (bclnM σ τ L) p = 0 → p = 0) ↔
      σ * τ * ‖L‖ ^ 2 < 1 := by
  constructor
  · intro hsep
    by_contra hnot_lt
    have heq1 : σ * τ * ‖L‖ ^ 2 = 1 := le_antisymm hL (not_lt.mp hnot_lt)
    by_cases hY : ∀ y : Y, y = 0
    · have hL0 : L = 0 := ContinuousLinearMap.ext fun x ↦ hY (L x)
      simp [hL0] at heq1
    · push Not at hY
      obtain ⟨v, hv⟩ := hY
      have hs_ne : (Metric.sphere (0 : Y) 1).Nonempty :=
        ⟨‖v‖⁻¹ • v, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩
      obtain ⟨y₀, hy₀_mem, hy₀_max⟩ := (isCompact_sphere (0 : Y) 1).exists_isMaxOn hs_ne
        (continuous_norm.comp L.adjoint.continuous).continuousOn
      have hy₀_norm : ‖y₀‖ = 1 := by simpa using hy₀_mem
      have hy₀_op : ‖L.adjoint y₀‖ = ‖L‖ := by
        refine le_antisymm ?_ ?_
        · simpa [hy₀_norm, ContinuousLinearMap.adjoint.norm_map L] using L.adjoint.le_opNorm y₀
        · rw [← ContinuousLinearMap.adjoint.norm_map L]
          refine L.adjoint.opNorm_le_bound (norm_nonneg _) fun y ↦ ?_
          by_cases hy : y = 0
          · simp [hy]
          · have hmem : ‖y‖⁻¹ • y ∈ Metric.sphere (0 : Y) 1 := by
              simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
            have hle : ‖L.adjoint (‖y‖⁻¹ • y)‖ ≤ ‖L.adjoint y₀‖ := hy₀_max hmem
            rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg y))] at hle
            have hle' := (inv_mul_le_iff₀ (norm_pos_iff.mpr hy)).mp hle
            linarith
      let p : WithLp 2 (X × Y) := WithLp.toLp 2 (σ • L.adjoint y₀, y₀)
      have hp0 : metricNorm (bclnM σ τ L) p = 0 := by
        rw [metricNorm_def, inner_bclnM_self hσ.ne' hτ.ne']
        simp [p, hy₀_norm, hy₀_op, heq1]
      have hy₀_zero : y₀ = 0 := congrArg WithLp.snd (hsep p hp0)
      simp [hy₀_zero] at hy₀_norm
  · intro hlt p hp0
    obtain ⟨lMin, lMax, hM⟩ := (exists_isMetricOperator_bclnM_iff hσ hτ L).mpr hlt
    exact (metricNorm_eq_zero_iff hM).mp hp0

/-- Closed-form lower-triangular inversion of $\mathbf{A} + \mathbf{M}$: for maximally monotone $A$
and $B$ and $\sigma, \tau > 0$, the relational inverse $(\mathbf{A} + \mathbf{M})^{-1}$ equals the
single-valued operator `ofFun (bclnInvAdd A L B σ τ)`. -/
theorem opInv_opAdd_bclnA_bclnM {A : X → Set X} (L : X →L[ℝ] Y) {B : Y → Set Y}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) :
    opInv (opAdd (bclnA A L B) (ofFun (bclnM σ τ L))) = ofFun (bclnInvAdd A L B σ τ) := by
  funext p; ext q
  simp only [mem_opInv_iff, mem_opAdd_iff, mem_ofFun_iff]
  have hsub_iff : (∃ w ∈ bclnA A L B q, ∃ v, v = bclnM σ τ L q ∧ w + v = p) ↔
      p - bclnM σ τ L q ∈ bclnA A L B q :=
    ⟨fun ⟨w, hw, _, rfl, hwp⟩ ↦ by rwa [← hwp, add_sub_cancel_right],
      fun h ↦ ⟨p - bclnM σ τ L q, h, bclnM σ τ L q, rfl, sub_add_cancel _ _⟩⟩
  rw [hsub_iff, mem_bclnA_iff]
  have hfst_eq : (p - bclnM σ τ L q).fst - L.adjoint q.snd = σ⁻¹ • (σ • p.fst - q.fst) := by
    simp only [WithLp.sub_fst, bclnM_apply, WithLp.toLp_fst, one_div]
    rw [smul_sub, inv_smul_smul₀ hσ.ne']
    abel
  have hsnd_eq : (p - bclnM σ τ L q).snd + L q.fst =
      τ⁻¹ • (((2 * τ) • L q.fst + τ • p.snd) - q.snd) := by
    simp only [WithLp.sub_snd, bclnM_apply, WithLp.toLp_snd, one_div]
    rw [smul_sub, smul_add, smul_smul, inv_smul_smul₀ hτ.ne',
      show τ⁻¹ * (2 * τ) = (2 : ℝ) by field_simp [hτ.ne'], two_smul]
    abel
  have h1_iff : (p - bclnM σ τ L q).fst - L.adjoint q.snd ∈ A q.fst ↔
      q.fst = resolvent A σ (σ • p.fst) := by rw [hfst_eq, ← hA.eq_resolvent_iff_mem hσ]
  have h2_iff : q.snd ∈ B ((p - bclnM σ τ L q).snd + L q.fst) ↔
      q.snd = resolvent (opInv B) τ ((2 * τ) • L q.fst + τ • p.snd) := by
    rw [hsnd_eq, ← mem_opInv_iff, ← hB.opInv.eq_resolvent_iff_mem hτ]
  rw [h1_iff, h2_iff, ← (WithLp.ofLp_injective 2).eq_iff, Prod.ext_iff]
  simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, bclnInvAdd_apply]
  exact ⟨fun ⟨hq1, hq2⟩ ↦ ⟨hq1, by rwa [← hq1]⟩, fun ⟨hq1, hq2⟩ ↦ ⟨hq1, by rwa [hq1]⟩⟩

/-- Counterexample on $X = Y = \mathbb{R}$ showing that omitting $L$ in the second component of
$(\mathbf{A} + \mathbf{M})^{-1}(x, y)$ fails under all standing assumptions: for $L = 0$, $A = 0$,
$B = N_{\{0\}}$, $\sigma = \tau = 1$, and $p = (1, 0)$, the unmapped tuple
$(J_{\sigma A}(\sigma x), J_{\tau B^{-1}}(2 \tau J_{\sigma A}(\sigma x) + \tau y)) = (1, 2)$ does
not belong to $(\mathbf{A} + \mathbf{M})^{-1}(p) = \{(1, 0)\}$. -/
theorem bclnInvAdd_omitted_L_counterexample :
    let A : ℝ → Set ℝ := ofFun 0
    let L : ℝ →L[ℝ] ℝ := 0
    let B : ℝ → Set ℝ := VariationalAnalysis.convexNormalCone {0}
    let σ : ℝ := 1
    let τ : ℝ := 1
    let p : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (1, 0)
    IsMaximalMonotone A ∧ IsMaximalMonotone B ∧ 0 < σ ∧ 0 < τ ∧ σ * τ * ‖L‖ ^ 2 ≤ 1 ∧
      WithLp.toLp 2 (resolvent A σ (σ • p.fst),
        resolvent (opInv B) τ ((2 * τ) • resolvent A σ (σ • p.fst) + τ • p.snd)) ∉
          opInv (opAdd (bclnA A L B) (ofFun (bclnM σ τ L))) p := by
  dsimp only
  have hA : IsMaximalMonotone (ofFun (0 : ℝ → ℝ)) := isMaximalMonotone_zero
  have hB : IsMaximalMonotone (VariationalAnalysis.convexNormalCone ({0} : Set ℝ)) :=
    isMaximalMonotone_convexNormalCone (singleton_nonempty 0) isClosed_singleton
      (convex_singleton 0)
  refine ⟨hA, hB, zero_lt_one, zero_lt_one, by simp, ?_⟩
  rw [opInv_opAdd_bclnA_bclnM 0 hA hB zero_lt_one zero_lt_one, mem_ofFun_iff]
  have hopInvB : opInv (VariationalAnalysis.convexNormalCone ({0} : Set ℝ)) =
      ofFun (0 : ℝ → ℝ) := by
    funext y; ext x
    simp only [mem_opInv_iff, VariationalAnalysis.mem_convexNormalCone_iff, mem_singleton_iff,
      forall_eq, mem_ofFun_iff, Pi.zero_apply]
    exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, by simp [hx]⟩⟩
  have hres0 : ∀ z : ℝ, resolvent (ofFun (0 : ℝ → ℝ)) 1 z = z := fun z ↦ by
    symm
    rw [hA.eq_resolvent_iff_mem zero_lt_one]
    simp
  intro heq
  have hsnd := congrArg WithLp.snd heq
  simp only [bclnInvAdd_apply, WithLp.toLp_snd, FunLike.coe_zero, Pi.zero_apply,
    hopInvB, hres0] at hsnd
  norm_num at hsnd

/-- Pointwise factorization $\mathbf{T}(p) = (\mathbf{A} + \mathbf{M})^{-1}(\mathbf{M} p)$ for
$\sigma > 0$ and $\tau > 0$. -/
theorem bclnT_apply_eq_bclnInvAdd_bclnM (A : X → Set X) (L : X →L[ℝ] Y) (B : Y → Set Y)
    {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (p : WithLp 2 (X × Y)) :
    bclnT A L B σ τ p = bclnInvAdd A L B σ τ (bclnM σ τ L p) := by
  refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
  · simp only [WithLp.ofLp_fst, bclnT_fst, bclnInvAdd_fst, bclnM_fst, smul_sub, smul_smul,
      mul_one_div_cancel hσ.ne', one_smul]
  · have h1 : σ • (bclnM σ τ L p).fst = p.fst - σ • L.adjoint p.snd := by
      rw [bclnM_fst, smul_sub, smul_smul, mul_one_div_cancel hσ.ne', one_smul]
    set xPlus : X := resolvent A σ (p.fst - σ • L.adjoint p.snd)
    have h2 : (2 * τ) • L xPlus + τ • (bclnM σ τ L p).snd =
        p.snd + τ • L ((2 : ℝ) • xPlus - p.fst) := by
      rw [bclnM_snd, smul_add, smul_neg, smul_smul, mul_one_div_cancel hτ.ne', one_smul, map_sub,
        map_smul, smul_sub, smul_smul, mul_comm 2 τ]; abel
    simp only [WithLp.ofLp_snd, bclnT_snd, bclnInvAdd_snd, h1]
    exact congrArg (resolvent (opInv B) τ) h2.symm

/-- Operator composition identity $\mathbf{T} = (\mathbf{A} + \mathbf{M})^{-1} \circ \mathbf{M}$
for $\sigma > 0$ and $\tau > 0$. -/
theorem bclnT_eq_bclnInvAdd_comp_bclnM (A : X → Set X) (L : X →L[ℝ] Y) (B : Y → Set Y)
    {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) :
    bclnT A L B σ τ = bclnInvAdd A L B σ τ ∘ bclnM σ τ L :=
  funext (bclnT_apply_eq_bclnInvAdd_bclnM A L B hσ hτ)

/-- Preconditioned resolvent inclusion $\mathbf{M}(u - \mathbf{T} u) \in \mathbf{A}(\mathbf{T} u)$
for maximally monotone $A$ and $B$ and $\sigma, \tau > 0$. -/
theorem bclnM_sub_bclnT_mem_bclnA {A : X → Set X} (L : X →L[ℝ] Y) {B : Y → Set Y}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    (u : WithLp 2 (X × Y)) :
    bclnM σ τ L (u - bclnT A L B σ τ u) ∈ bclnA A L B (bclnT A L B σ τ u) := by
  have hmem : bclnT A L B σ τ u ∈
      opInv (opAdd (bclnA A L B) (ofFun (bclnM σ τ L))) (bclnM σ τ L u) := by
    rw [opInv_opAdd_bclnA_bclnM L hA hB hσ hτ, mem_ofFun_iff]
    exact bclnT_apply_eq_bclnInvAdd_bclnM A L B hσ hτ u
  rw [mem_opInv_iff, mem_opAdd_iff] at hmem
  obtain ⟨w, hw, _, rfl, heq⟩ := hmem
  exact (show w = bclnM σ τ L (u - bclnT A L B σ τ u) by
    rw [map_sub, ← heq, add_sub_cancel_right]) ▸ hw

/-- For maximally monotone $A$ and $B$ and $\sigma, \tau > 0$, `bclnT A L B σ τ` satisfies the
$\mathbf{M}$-firm nonexpansiveness inner-product inequality `IsMetricFirmlyNonexpansive`. -/
theorem isMetricFirmlyNonexpansive_bclnT {A : X → Set X} (L : X →L[ℝ] Y) {B : Y → Set Y}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) :
    IsMetricFirmlyNonexpansive (bclnM σ τ L) (bclnT A L B σ τ) := by
  rw [isMetricFirmlyNonexpansive_iff]; intro u v
  have hmono := (isMaximalMonotone_bclnA L hA hB).isSetMonotone
    (bclnM_sub_bclnT_mem_bclnA L hA hB hσ hτ u) (bclnM_sub_bclnT_mem_bclnA L hA hB hσ hτ v)
  rw [← map_sub, show (u - bclnT A L B σ τ u) - (v - bclnT A L B σ τ v) =
      (u - v) - (bclnT A L B σ τ u - bclnT A L B σ τ v) by abel, map_sub, inner_sub_right] at hmono
  linarith

/-- Squared $\mathbf{M}$-seminorm firm nonexpansiveness of `bclnT` when $\sigma > 0$, $\tau > 0$,
and $\sigma \tau \|L\|^2 \le 1$:
$\|\mathbf{T} u - \mathbf{T} v\|_{\mathbf{M}}^2 +
\|(u - \mathbf{T} u) - (v - \mathbf{T} v)\|_{\mathbf{M}}^2 \le \|u - v\|_{\mathbf{M}}^2$. -/
theorem metricNorm_bclnT_firm_nonexpansive {A : X → Set X} (L : X →L[ℝ] Y) {B : Y → Set Y}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    (hL : σ * τ * ‖L‖ ^ 2 ≤ 1) (u v : WithLp 2 (X × Y)) :
    metricNorm (bclnM σ τ L) (bclnT A L B σ τ u - bclnT A L B σ τ v) ^ 2 +
      metricNorm (bclnM σ τ L) ((u - bclnT A L B σ τ u) - (v - bclnT A L B σ τ v)) ^ 2 ≤
      metricNorm (bclnM σ τ L) (u - v) ^ 2 := by
  have hsq (z : WithLp 2 (X × Y)) : metricNorm (bclnM σ τ L) z ^ 2 = ⟪z, bclnM σ τ L z⟫_ℝ :=
    Real.sq_sqrt (inner_bclnM_self_nonneg hσ hτ hL z)
  set a := bclnT A L B σ τ u - bclnT A L B σ τ v
  set b := (u - bclnT A L B σ τ u) - (v - bclnT A L B σ τ v)
  have hab : a + b = u - v := by dsimp only [a, b]; abel
  rw [hsq a, hsq b, ← hab, hsq (a + b), map_add, inner_add_left, inner_add_right, inner_add_right]
  have hsym : ⟪b, bclnM σ τ L a⟫_ℝ = ⟪a, bclnM σ τ L b⟫_ℝ :=
    (real_inner_comm _ _).trans (isSymmetric_bclnM σ τ L a b)
  have hmono := (isMaximalMonotone_bclnA L hA hB).isSetMonotone
    (bclnM_sub_bclnT_mem_bclnA L hA hB hσ hτ u) (bclnM_sub_bclnT_mem_bclnA L hA hB hσ hτ v)
  rw [← map_sub] at hmono; linarith

/-- $\mathbf{M}$-seminorm nonexpansiveness of `bclnT` when $\sigma > 0$, $\tau > 0$,
and $\sigma \tau \|L\|^2 \le 1$:
$\|\mathbf{T} u - \mathbf{T} v\|_{\mathbf{M}} \le \|u - v\|_{\mathbf{M}}$. -/
theorem metricNorm_bclnT_sub_le_metricNorm {A : X → Set X} (L : X →L[ℝ] Y) {B : Y → Set Y}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    (hL : σ * τ * ‖L‖ ^ 2 ≤ 1) (u v : WithLp 2 (X × Y)) :
    metricNorm (bclnM σ τ L) (bclnT A L B σ τ u - bclnT A L B σ τ v) ≤
      metricNorm (bclnM σ τ L) (u - v) := by
  have hsq := metricNorm_bclnT_firm_nonexpansive L hA hB hσ hτ hL u v
  nlinarith [sq_nonneg (metricNorm (bclnM σ τ L) ((u - bclnT A L B σ τ u) -
    (v - bclnT A L B σ τ v))), metricNorm_nonneg (bclnM σ τ L) (bclnT A L B σ τ u -
    bclnT A L B σ τ v), metricNorm_nonneg (bclnM σ τ L) (u - v)]

/-- In the strict step-size regime $\sigma > 0$, $\tau > 0$, and $\sigma \tau \|L\|^2 < 1$,
$\mathbf{M}$ is a metric operator (inducing an equivalent Hilbert norm) and $\mathbf{T}$ is firmly
nonexpansive with respect to $\|\cdot\|_{\mathbf{M}}$. -/
theorem exists_isMetricOperator_and_isMetricFirmlyNonexpansive_bclnT
    {A : X → Set X} (L : X →L[ℝ] Y) {B : Y → Set Y}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    (hL : σ * τ * ‖L‖ ^ 2 < 1) :
    (∃ lMin lMax : ℝ, IsMetricOperator (bclnM σ τ L) lMin lMax) ∧
      IsMetricFirmlyNonexpansive (bclnM σ τ L) (bclnT A L B σ τ) :=
  ⟨(exists_isMetricOperator_bclnM_iff hσ hτ L).mpr hL,
    isMetricFirmlyNonexpansive_bclnT L hA hB hσ hτ⟩

/-- The BCLN reduced operator $\widetilde{T} := C^* (\mathbf{A} + \mathbf{M})^{-1} C : H_0 \to H_0$
associated with a continuous linear factorization operator $C : H_0 \to_L X \times Y$. -/
noncomputable def bclnReducedOp (A : X → Set X) (L : X →L[ℝ] Y) (B : Y → Set Y) (σ τ : ℝ)
    {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    (C : H₀ →L[ℝ] WithLp 2 (X × Y)) : H₀ → H₀ :=
  fun w ↦ C.adjoint (bclnInvAdd A L B σ τ (C w))

theorem bclnReducedOp_def (A : X → Set X) (L : X →L[ℝ] Y) (B : Y → Set Y) (σ τ : ℝ)
    {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    (C : H₀ →L[ℝ] WithLp 2 (X × Y)) :
    bclnReducedOp A L B σ τ C = fun w ↦ C.adjoint (bclnInvAdd A L B σ τ (C w)) := rfl
@[simp, grind =] theorem bclnReducedOp_apply (A : X → Set X) (L : X →L[ℝ] Y) (B : Y → Set Y)
    (σ τ : ℝ) {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    (C : H₀ →L[ℝ] WithLp 2 (X × Y)) (w : H₀) :
    bclnReducedOp A L B σ τ C w = C.adjoint (bclnInvAdd A L B σ τ (C w)) := rfl

private lemma apply_sub_bclnReducedOp_mem_bclnA {A : X → Set X} {L : X →L[ℝ] Y} {B : Y → Set Y}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    {C : H₀ →L[ℝ] WithLp 2 (X × Y)} (hC : C.comp C.adjoint = bclnM σ τ L) (w : H₀) :
    C (w - bclnReducedOp A L B σ τ C w) ∈ bclnA A L B (bclnInvAdd A L B σ τ (C w)) := by
  set u := bclnInvAdd A L B σ τ (C w)
  have hu : u ∈ opInv (opAdd (bclnA A L B) (ofFun (bclnM σ τ L))) (C w) := by
    rw [opInv_opAdd_bclnA_bclnM L hA hB hσ hτ, mem_ofFun_iff]
  rw [mem_opInv_iff, mem_opAdd_iff] at hu
  obtain ⟨v, hv, _, rfl, heq⟩ := hu
  have hMu : bclnM σ τ L u = C (bclnReducedOp A L B σ τ C w) := by
    rw [← hC, ContinuousLinearMap.comp_apply, bclnReducedOp_apply]
  have hv_eq : v = C (w - bclnReducedOp A L B σ τ C w) := by
    rw [map_sub, ← hMu, ← heq, add_sub_cancel_right]
  exact hv_eq ▸ hv

/-- Whenever $A$ and $B$ are maximally monotone, $\sigma, \tau > 0$, and $C C^* = \mathbf{M}$, the
reduced operator $\widetilde{T} = C^* (\mathbf{A} + \mathbf{M})^{-1} C$ is firmly nonexpansive in
the standard Hilbert norm on $H_0$. -/
theorem isFirmlyNonexpansive_bclnReducedOp {A : X → Set X} {L : X →L[ℝ] Y} {B : Y → Set Y}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    {C : H₀ →L[ℝ] WithLp 2 (X × Y)} (hC : C.comp C.adjoint = bclnM σ τ L) :
    IsFirmlyNonexpansive (bclnReducedOp A L B σ τ C) := by
  rw [isFirmlyNonexpansive_iff_isCocoercive_one, isCocoercive_iff]
  intro w₁ w₂
  have hmono := (isMaximalMonotone_bclnA L hA hB).isSetMonotone
    (apply_sub_bclnReducedOp_mem_bclnA hA hB hσ hτ hC w₁)
    (apply_sub_bclnReducedOp_mem_bclnA hA hB hσ hτ hC w₂)
  rw [← map_sub, ← ContinuousLinearMap.adjoint_inner_left, map_sub, ← bclnReducedOp_apply,
    ← bclnReducedOp_apply,
    show (w₁ - bclnReducedOp A L B σ τ C w₁) - (w₂ - bclnReducedOp A L B σ τ C w₂) =
        (w₁ - w₂) - (bclnReducedOp A L B σ τ C w₁ - bclnReducedOp A L B σ τ C w₂) by abel,
    inner_sub_right, real_inner_self_eq_norm_sq] at hmono
  linarith

/-- Fixed-point transport formula for the reduced operator: if $A$ and $B$ are maximally monotone,
$\sigma, \tau > 0$, and $C C^* = \mathbf{M}$, then
$\mathrm{Fix}(\widetilde{T}) = C^*(\mathrm{Fix}(\mathbf{T}))$. -/
theorem fixedPoints_bclnReducedOp {A : X → Set X} {L : X →L[ℝ] Y} {B : Y → Set Y}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    {C : H₀ →L[ℝ] WithLp 2 (X × Y)} (hC : C.comp C.adjoint = bclnM σ τ L) :
    Function.fixedPoints (bclnReducedOp A L B σ τ C) =
      C.adjoint '' Function.fixedPoints (bclnT A L B σ τ) := by
  ext w
  constructor
  · intro hw
    have hw_eq : bclnReducedOp A L B σ τ C w = w := hw
    have hmem := apply_sub_bclnReducedOp_mem_bclnA hA hB hσ hτ hC w
    rw [hw_eq, sub_self, map_zero] at hmem
    have hu_fix : bclnInvAdd A L B σ τ (C w) ∈ Function.fixedPoints (bclnT A L B σ τ) := by
      rw [fixedPoints_bclnT_eq_zeroSet_bclnA L hA hB hσ hτ, mem_zeroSet_iff]
      exact hmem
    exact ⟨bclnInvAdd A L B σ τ (C w), hu_fix, hw_eq⟩
  · rintro ⟨p, hp, rfl⟩
    change C.adjoint (bclnInvAdd A L B σ τ (C (C.adjoint p))) = C.adjoint p
    have hCC : C (C.adjoint p) = bclnM σ τ L p := DFunLike.congr_fun hC p
    rw [hCC, ← bclnT_apply_eq_bclnInvAdd_bclnM A L B hσ hτ p, Function.mem_fixedPoints_iff.mp hp]

/-- Whenever $A$ and $B$ are maximally monotone, $\sigma, \tau > 0$, and $C C^* = \mathbf{M}$, the
fixed-point set of $\widetilde{T}$ is closed in $H_0$. -/
theorem isClosed_fixedPoints_bclnReducedOp {A : X → Set X} {L : X →L[ℝ] Y} {B : Y → Set Y}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    {C : H₀ →L[ℝ] WithLp 2 (X × Y)} (hC : C.comp C.adjoint = bclnM σ τ L) :
    IsClosed (Function.fixedPoints (bclnReducedOp A L B σ τ C)) :=
  isClosed_fixedPoints_of_lipschitzWith_one
    (isFirmlyNonexpansive_bclnReducedOp hA hB hσ hτ hC).lipschitzWith_one
/-- Whenever $A$ and $B$ are maximally monotone, $\sigma, \tau > 0$, and $C C^* = \mathbf{M}$, the
fixed-point set of $\widetilde{T}$ is convex in $H_0$. -/
theorem convex_fixedPoints_bclnReducedOp {A : X → Set X} {L : X →L[ℝ] Y} {B : Y → Set Y}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    {C : H₀ →L[ℝ] WithLp 2 (X × Y)} (hC : C.comp C.adjoint = bclnM σ τ L) :
    Convex ℝ (Function.fixedPoints (bclnReducedOp A L B σ τ C)) :=
  convex_fixedPoints_of_lipschitzWith_one
    (isFirmlyNonexpansive_bclnReducedOp hA hB hσ hτ hC).lipschitzWith_one

end BCLNPreconditioner

/-! ### General Block Factorization and Kernel Dual-Solution Case -/

section BCLNGenCDefs

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Lower-triangular block factorization operator
$C = \begin{bmatrix} \sigma^{-1/2} \mathrm{Id}_X & 0 \\ -\sqrt{\sigma} L & \tau^{-1/2} R
\end{bmatrix}$ on `WithLp 2 (X × Y)`. -/
noncomputable def bclnGenC (σ τ : ℝ) (L : X →L[ℝ] Y) (R : Y →L[ℝ] Y) :
    WithLp 2 (X × Y) →L[ℝ] WithLp 2 (X × Y) :=
  ContinuousLinearMap.blockOp ((1 / Real.sqrt σ) • .id ℝ X) 0 (-Real.sqrt σ • L)
    ((1 / Real.sqrt τ) • R)

theorem bclnGenC_def (σ τ : ℝ) (L : X →L[ℝ] Y) (R : Y →L[ℝ] Y) :
    bclnGenC σ τ L R =
      ContinuousLinearMap.blockOp ((1 / Real.sqrt σ) • .id ℝ X) 0 (-Real.sqrt σ • L)
        ((1 / Real.sqrt τ) • R) := rfl
@[simp, grind =] theorem bclnGenC_apply (σ τ : ℝ) (L : X →L[ℝ] Y) (R : Y →L[ℝ] Y)
    (p : WithLp 2 (X × Y)) :
    bclnGenC σ τ L R p =
      WithLp.toLp 2 ((1 / Real.sqrt σ) • p.fst,
        -Real.sqrt σ • L p.fst + (1 / Real.sqrt τ) • R p.snd) := by
  simp [bclnGenC_def]
end BCLNGenCDefs

section GeneralAndKernelFactorization

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Adjoint of `bclnGenC σ τ L R` as an upper-triangular `2 × 2` block operator. -/
@[simp, grind =] theorem adjoint_bclnGenC (σ τ : ℝ) (L : X →L[ℝ] Y) (R : Y →L[ℝ] Y) :
    (bclnGenC σ τ L R).adjoint =
      ContinuousLinearMap.blockOp ((1 / Real.sqrt σ) • .id ℝ X) (-Real.sqrt σ • L.adjoint) 0
        ((1 / Real.sqrt τ) • R.adjoint) := by
  rw [bclnGenC_def, ContinuousLinearMap.adjoint_blockOp]; simp [ContinuousLinearMap.adjoint_id]

/-- If $\sigma > 0$, $\tau > 0$, and $R R^* = \mathrm{Id}_Y - \sigma \tau L L^*$, then
`bclnGenC σ τ L R` factors the preconditioner: $C C^* = \mathbf{M}$. -/
theorem bclnGenC_comp_adjoint {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (L : X →L[ℝ] Y)
    {R : Y →L[ℝ] Y} (hR : R.comp R.adjoint = .id ℝ Y - (σ * τ) • (L.comp L.adjoint)) :
    (bclnGenC σ τ L R).comp (bclnGenC σ τ L R).adjoint = bclnM σ τ L := by
  have hsσ : Real.sqrt σ ≠ 0 := (Real.sqrt_pos.mpr hσ).ne'
  rw [adjoint_bclnGenC, bclnGenC_def, bclnM_def, ContinuousLinearMap.blockOp_comp_blockOp,
    ContinuousLinearMap.blockOp_eq_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext x
    simp only [FunLike.coe_add, Pi.add_apply, ContinuousLinearMap.comp_apply, FunLike.coe_smul,
      Pi.smul_apply, ContinuousLinearMap.id_apply, FunLike.coe_zero, Pi.zero_apply, add_zero,
      smul_smul]
    rw [show 1 / Real.sqrt σ * (1 / Real.sqrt σ) = 1 / σ by
      rw [one_div_mul_one_div, Real.mul_self_sqrt hσ.le]]
  · ext y
    simp only [FunLike.coe_add, Pi.add_apply, ContinuousLinearMap.comp_apply, FunLike.coe_smul,
      Pi.smul_apply, ContinuousLinearMap.id_apply, FunLike.coe_neg, Pi.neg_apply,
      FunLike.coe_zero, Pi.zero_apply, add_zero, smul_smul]
    rw [show 1 / Real.sqrt σ * -Real.sqrt σ = (-1 : ℝ) by field_simp [hsσ], neg_one_smul]
  · ext x
    simp only [FunLike.coe_add, Pi.add_apply, ContinuousLinearMap.comp_apply, FunLike.coe_smul,
      Pi.smul_apply, ContinuousLinearMap.id_apply, FunLike.coe_neg, Pi.neg_apply,
      FunLike.coe_zero, Pi.zero_apply, map_zero, add_zero, map_smul, smul_smul]
    rw [show 1 / Real.sqrt σ * -Real.sqrt σ = (-1 : ℝ) by field_simp [hsσ], neg_one_smul]
  · ext y
    have hRy : R (R.adjoint y) = y - (σ * τ) • L (L.adjoint y) := by
      simpa using DFunLike.congr_fun hR y
    simp only [FunLike.coe_add, Pi.add_apply, ContinuousLinearMap.comp_apply, FunLike.coe_smul,
      Pi.smul_apply, map_smul, smul_smul, hRy, smul_sub]
    have hc1 : -Real.sqrt σ * -Real.sqrt σ = σ := by
      rw [neg_mul_neg, Real.mul_self_sqrt hσ.le]
    have hc2 : 1 / Real.sqrt τ * (1 / Real.sqrt τ * (σ * τ)) = σ := by
      rw [← mul_assoc, one_div_mul_one_div, Real.mul_self_sqrt hτ.le]
      field_simp [hτ.ne']
    have hc3 : 1 / Real.sqrt τ * (1 / Real.sqrt τ) = 1 / τ := by
      rw [one_div_mul_one_div, Real.mul_self_sqrt hτ.le]
    rw [hc1, hc2, hc3, ContinuousLinearMap.id_apply]; abel

/-- Principal positive square root $R := (\mathrm{Id}_Y - \sigma \tau L L^*)^{1/2}$ on an arbitrary
real Hilbert space $Y$, constructed via the continuous functional calculus. -/
noncomputable def bclnSqrtR (σ τ : ℝ) (L : X →L[ℝ] Y) : Y →L[ℝ] Y :=
  CFC.sqrt (ContinuousLinearMap.id ℝ Y - (σ * τ) • (L.comp L.adjoint))

theorem bclnSqrtR_def (σ τ : ℝ) (L : X →L[ℝ] Y) :
    bclnSqrtR σ τ L = CFC.sqrt (ContinuousLinearMap.id ℝ Y - (σ * τ) • (L.comp L.adjoint)) := rfl

private lemma nonneg_id_sub_smul_comp_adjoint {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) {L : X →L[ℝ] Y}
    (hL : σ * τ * ‖L‖ ^ 2 ≤ 1) :
    0 ≤ ContinuousLinearMap.id ℝ Y - (σ * τ) • (L.comp L.adjoint) := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
  refine ⟨?_, fun y ↦ ?_⟩
  · rw [ContinuousLinearMap.isSelfAdjoint_iff', map_sub, ContinuousLinearMap.adjoint_id, map_smul,
      ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
  · rw [ContinuousLinearMap.reApplyInnerSelf, RCLike.re_to_real]
    simp only [FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.id_apply, FunLike.coe_smul,
      Pi.smul_apply, ContinuousLinearMap.comp_apply, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    rw [← ContinuousLinearMap.adjoint_inner_right L (L.adjoint y) y, real_inner_self_eq_norm_sq]
    have hmul := mul_le_mul_of_nonneg_left (mul_norm_adjoint_apply_sq_le L y)
      (mul_nonneg hσ.le hτ.le)
    have hbd : σ * τ * (‖L‖ ^ 2 * ‖y‖ ^ 2) ≤ 1 * ‖y‖ ^ 2 := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hL (sq_nonneg _)
    linarith

/-- The principal square root `bclnSqrtR σ τ L` is a positive operator on $Y$. -/
theorem isPositive_bclnSqrtR (σ τ : ℝ) (L : X →L[ℝ] Y) : (bclnSqrtR σ τ L).IsPositive :=
  ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg _)
/-- The principal square root `bclnSqrtR σ τ L` is self-adjoint on $Y$. -/
theorem isSelfAdjoint_bclnSqrtR (σ τ : ℝ) (L : X →L[ℝ] Y) : IsSelfAdjoint (bclnSqrtR σ τ L) :=
  (isPositive_bclnSqrtR σ τ L).isSelfAdjoint
/-- Self-adjointness identity `(bclnSqrtR σ τ L).adjoint = bclnSqrtR σ τ L`. -/
@[simp, grind =] theorem adjoint_bclnSqrtR (σ τ : ℝ) (L : X →L[ℝ] Y) :
    (bclnSqrtR σ τ L).adjoint = bclnSqrtR σ τ L :=
  ContinuousLinearMap.isSelfAdjoint_iff'.mp (isSelfAdjoint_bclnSqrtR σ τ L)
/-- When $\sigma > 0$, $\tau > 0$, and $\sigma \tau \|L\|^2 \le 1$, squaring `bclnSqrtR σ τ L`
recovers $\mathrm{Id}_Y - \sigma \tau L L^*$. -/
theorem bclnSqrtR_comp_self {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) {L : X →L[ℝ] Y}
    (hL : σ * τ * ‖L‖ ^ 2 ≤ 1) :
    (bclnSqrtR σ τ L).comp (bclnSqrtR σ τ L) =
      ContinuousLinearMap.id ℝ Y - (σ * τ) • (L.comp L.adjoint) :=
  CFC.sqrt_mul_sqrt_self _ (nonneg_id_sub_smul_comp_adjoint hσ hτ hL)

/-- When $\sigma > 0$, $\tau > 0$, and $\sigma \tau \|L\|^2 \le 1$, choosing
$R = \mathrm{bclnSqrtR}\,\sigma\,\tau\,L$ in `bclnGenC` yields $C C^* = \mathbf{M}$ on arbitrary
real Hilbert spaces $X$ and $Y$. -/
theorem bclnGenC_bclnSqrtR_comp_adjoint {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) {L : X →L[ℝ] Y}
    (hL : σ * τ * ‖L‖ ^ 2 ≤ 1) :
    (bclnGenC σ τ L (bclnSqrtR σ τ L)).comp (bclnGenC σ τ L (bclnSqrtR σ τ L)).adjoint =
      bclnM σ τ L :=
  bclnGenC_comp_adjoint hσ hτ L <| by
    rw [adjoint_bclnSqrtR]
    exact bclnSqrtR_comp_self hσ hτ hL

/-- On any real Hilbert space $Y$, if $\sigma > 0$, $\tau > 0$, $\sigma \tau \|L\|^2 \le 1$, and
$k \in \ker L^*$, then the principal square root $(\mathrm{Id}_Y - \sigma \tau L L^*)^{1/2}$ fixes
$k$: `bclnSqrtR σ τ L k = k`. -/
theorem bclnSqrtR_apply_of_mem_ker_adjoint {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) {L : X →L[ℝ] Y}
    (hL : σ * τ * ‖L‖ ^ 2 ≤ 1) {k : Y} (hk : k ∈ LinearMap.ker L.adjoint.toLinearMap) :
    bclnSqrtR σ τ L k = k := by
  set R : Y →L[ℝ] Y := bclnSqrtR σ τ L
  have hk0 : L.adjoint k = 0 := hk
  have hR2k : R (R k) = k := by
    have h := DFunLike.congr_fun (bclnSqrtR_comp_self hσ hτ hL) k
    simpa [R, hk0] using h
  set v : Y := R k - k
  have hRv : R v = -v := by
    calc R v = R (R k) - R k := map_sub R (R k) k
      _ = k - R k := by rw [hR2k]
      _ = -v := by simp [v]
  have hpos : 0 ≤ ⟪v, R v⟫_ℝ := by
    have hp := (ContinuousLinearMap.isPositive_def'.mp (isPositive_bclnSqrtR σ τ L)).2 v
    rwa [ContinuousLinearMap.reApplyInnerSelf, RCLike.re_to_real, real_inner_comm] at hp
  rw [hRv, inner_neg_right, real_inner_self_eq_norm_sq, neg_nonneg] at hpos
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hpos (sq_nonneg _))))

/-- Whenever $K \subseteq \ker L^*$ and $\sigma > 0$, $\tau > 0$, $\sigma \tau \|L\|^2 \le 1$,
every dual solution $k \in K$ satisfies `bclnSqrtR σ τ L k = k`. -/
theorem bclnSqrtR_apply_of_mem_dualSol {A : X → Set X} {L : X →L[ℝ] Y} {B : Y → Set Y}
    {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (hL : σ * τ * ‖L‖ ^ 2 ≤ 1)
    (hK : dualSol A L B ⊆ (LinearMap.ker L.adjoint.toLinearMap : Set Y))
    {k : Y} (hk : k ∈ dualSol A L B) :
    bclnSqrtR σ τ L k = k :=
  bclnSqrtR_apply_of_mem_ker_adjoint hσ hτ hL (hK hk)

/-- When $A$ and $B$ are maximally monotone and paramonotone, $\sigma > 0$, $\tau > 0$,
$\sigma \tau \|L\|^2 \le 1$, and $K \subseteq \ker L^*$, the fixed-point set of the reduced
operator associated with
$C = \mathrm{bclnGenC}\,\sigma\,\tau\,L\,(\mathrm{bclnSqrtR}\,\sigma\,\tau\,L)$ is the scaled
product $\sigma^{-1/2} Z \times \tau^{-1/2} K$. -/
theorem fixedPoints_bclnReducedOp_bclnGenC_bclnSqrtR {A : X → Set X} {L : X →L[ℝ] Y}
    {B : Y → Set Y} (hA_max : IsMaximalMonotone A) (hB_max : IsMaximalMonotone B)
    (hA_para : IsParamonotone A) (hB_para : IsParamonotone B)
    {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (hL : σ * τ * ‖L‖ ^ 2 ≤ 1)
    (hK : dualSol A L B ⊆ (LinearMap.ker L.adjoint.toLinearMap : Set Y)) :
    Function.fixedPoints (bclnReducedOp A L B σ τ (bclnGenC σ τ L (bclnSqrtR σ τ L))) =
      {p : WithLp 2 (X × Y) |
        p.fst ∈ (1 / Real.sqrt σ) • primalSol A L B ∧
          p.snd ∈ (1 / Real.sqrt τ) • dualSol A L B} := by
  rw [fixedPoints_bclnReducedOp hA_max hB_max hσ hτ (bclnGenC_bclnSqrtR_comp_adjoint hσ hτ hL),
    fixedPoints_bclnT_of_isParamonotone L hA_max hB_max hA_para hB_para hσ hτ]
  ext p
  simp only [mem_image, mem_preimage, mem_prod, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨q, ⟨hq1, hq2⟩, rfl⟩
    have hLk : L.adjoint q.snd = 0 := hK hq2
    have hRk : bclnSqrtR σ τ L q.snd = q.snd := bclnSqrtR_apply_of_mem_dualSol hσ hτ hL hK hq2
    simp only [adjoint_bclnGenC, adjoint_bclnSqrtR, ContinuousLinearMap.blockOp_apply,
      FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, FunLike.coe_zero,
      Pi.zero_apply, hLk, hRk, smul_zero, add_zero, zero_add, WithLp.toLp_fst, WithLp.toLp_snd]
    exact ⟨smul_mem_smul_set hq1, smul_mem_smul_set hq2⟩
  · rintro ⟨⟨z, hz, hzfst⟩, ⟨k, hk, hksnd⟩⟩
    refine ⟨WithLp.toLp 2 (z, k), ⟨hz, hk⟩, WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_⟩
    · have hLk : L.adjoint k = 0 := hK hk
      change ((bclnGenC σ τ L (bclnSqrtR σ τ L)).adjoint (WithLp.toLp 2 (z, k))).fst = p.fst
      rw [← hzfst]; simp [hLk]
    · have hRk : bclnSqrtR σ τ L k = k := bclnSqrtR_apply_of_mem_dualSol hσ hτ hL hK hk
      change ((bclnGenC σ τ L (bclnSqrtR σ τ L)).adjoint (WithLp.toLp 2 (z, k))).snd = p.snd
      rw [← hksnd]; simp [hRk]

end GeneralAndKernelFactorization

/-! ### Scaled Isometry Case -/

section BCLNIsoCDefs

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Primal-space BCLN factorization operator
$C : X \to_L X \times Y$, $x \mapsto (\sigma^{-1/2} x, -\sqrt{\sigma} L x)$, for the
scaled-isometry regime $\sigma \tau L L^* = \mathrm{Id}_Y$. -/
noncomputable def bclnIsoC (σ : ℝ) (L : X →L[ℝ] Y) : X →L[ℝ] WithLp 2 (X × Y) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ X Y).symm.toContinuousLinearMap.comp
    (((1 / Real.sqrt σ) • ContinuousLinearMap.id ℝ X).prod (-Real.sqrt σ • L))
theorem bclnIsoC_def (σ : ℝ) (L : X →L[ℝ] Y) :
    bclnIsoC σ L =
      (WithLp.prodContinuousLinearEquiv 2 ℝ X Y).symm.toContinuousLinearMap.comp
        (((1 / Real.sqrt σ) • ContinuousLinearMap.id ℝ X).prod (-Real.sqrt σ • L)) := rfl
@[simp, grind =] theorem bclnIsoC_apply (σ : ℝ) (L : X →L[ℝ] Y) (x : X) :
    bclnIsoC σ L x = WithLp.toLp 2 ((1 / Real.sqrt σ) • x, -Real.sqrt σ • L x) := rfl
/-- In the Douglas–Rachford specialization $Y = X$, $L = \mathrm{Id}_X$, and $\sigma = 1$,
`bclnIsoC 1 (.id ℝ X)` maps $x \mapsto (x, -x)$. -/
theorem bclnIsoC_one_id (x : X) :
    bclnIsoC 1 (.id ℝ X) x = WithLp.toLp 2 (x, -x) := by simp

end BCLNIsoCDefs

section ScaledIsometry

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Under $\sigma > 0$, $\tau > 0$, and $\sigma \tau L L^* = \mathrm{Id}_Y$, $\|L^* y\|^2 =
(\sigma \tau)^{-1} \|y\|^2$ for every $y \in Y$. -/
theorem norm_adjoint_sq_of_scaledIso {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) {L : X →L[ℝ] Y}
    (hiso : (σ * τ) • (L.comp L.adjoint) = .id ℝ Y) (y : Y) :
    ‖L.adjoint y‖ ^ 2 = (σ * τ)⁻¹ * ‖y‖ ^ 2 := by
  have hy : (σ * τ) • L (L.adjoint y) = y := DFunLike.congr_fun hiso y
  have hinner : ‖y‖ ^ 2 = (σ * τ) * ‖L.adjoint y‖ ^ 2 := by
    calc ‖y‖ ^ 2 = ⟪y, y⟫_ℝ := (real_inner_self_eq_norm_sq y).symm
      _ = ⟪y, (σ * τ) • L (L.adjoint y)⟫_ℝ := by nth_rw 2 [← hy]
      _ = (σ * τ) * ⟪L.adjoint y, L.adjoint y⟫_ℝ := by
          rw [real_inner_smul_right, ContinuousLinearMap.adjoint_inner_left]
      _ = (σ * τ) * ‖L.adjoint y‖ ^ 2 := by rw [real_inner_self_eq_norm_sq]
  rw [hinner, inv_mul_cancel_left₀ (mul_pos hσ hτ).ne']

/-- Under $\sigma > 0$, $\tau > 0$, and $\sigma \tau L L^* = \mathrm{Id}_Y$,
$\|L^* y\| = (\sqrt{\sigma \tau})^{-1} \|y\|$ for every $y \in Y$. -/
theorem norm_adjoint_of_scaledIso {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) {L : X →L[ℝ] Y}
    (hiso : (σ * τ) • (L.comp L.adjoint) = .id ℝ Y) (y : Y) :
    ‖L.adjoint y‖ = (Real.sqrt (σ * τ))⁻¹ * ‖y‖ := by
  have hst : 0 < σ * τ := mul_pos hσ hτ
  rw [← Real.sqrt_sq (norm_nonneg (L.adjoint y)), norm_adjoint_sq_of_scaledIso hσ hτ hiso y,
    Real.sqrt_mul (inv_nonneg.mpr hst.le), Real.sqrt_inv, Real.sqrt_sq (norm_nonneg y)]

/-- Under $\sigma > 0$, $\tau > 0$, and $\sigma \tau L L^* = \mathrm{Id}_Y$, the scaled adjoint
$\sqrt{\sigma \tau} L^* : Y \to X$ is an isometry. -/
theorem isometry_sqrt_smul_adjoint_of_scaledIso {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    {L : X →L[ℝ] Y} (hiso : (σ * τ) • (L.comp L.adjoint) = .id ℝ Y) :
    Isometry (Real.sqrt (σ * τ) • L.adjoint) := by
  have hs : 0 < Real.sqrt (σ * τ) := Real.sqrt_pos.mpr (mul_pos hσ hτ)
  refine AddMonoidHomClass.isometry_of_norm (Real.sqrt (σ * τ) • L.adjoint) fun y ↦ ?_
  rw [FunLike.coe_smul, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hs.le,
    norm_adjoint_of_scaledIso hσ hτ hiso y, mul_inv_cancel_left₀ hs.ne']

/-- Under $\sigma > 0$, $\tau > 0$, and $\sigma \tau L L^* = \mathrm{Id}_Y$, the step-size bound
$\sigma \tau \|L\|^2 \le 1$ holds unconditionally (including when $Y = \{0\}$). -/
theorem mul_norm_sq_le_one_of_scaledIso {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) {L : X →L[ℝ] Y}
    (hiso : (σ * τ) • (L.comp L.adjoint) = .id ℝ Y) :
    σ * τ * ‖L‖ ^ 2 ≤ 1 := by
  have hst : 0 < σ * τ := mul_pos hσ hτ
  have hop : ‖L.adjoint‖ ≤ (Real.sqrt (σ * τ))⁻¹ :=
    L.adjoint.opNorm_le_bound (by positivity) fun y ↦
      (norm_adjoint_of_scaledIso hσ hτ hiso y).le
  have hsq : ‖L‖ ^ 2 ≤ (σ * τ)⁻¹ := by
    rw [← ContinuousLinearMap.adjoint.norm_map L]
    calc ‖L.adjoint‖ ^ 2 ≤ ((Real.sqrt (σ * τ))⁻¹) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hop 2
      _ = (σ * τ)⁻¹ := by rw [inv_pow, Real.sq_sqrt hst.le]
  calc σ * τ * ‖L‖ ^ 2 ≤ σ * τ * (σ * τ)⁻¹ := mul_le_mul_of_nonneg_left hsq hst.le
    _ = 1 := mul_inv_cancel₀ hst.ne'

/-- When $Y$ is nontrivial, $\sigma > 0$, $\tau > 0$, and $\sigma \tau L L^* = \mathrm{Id}_Y$,
$\sigma \tau \|L L^*\| = 1$. -/
theorem mul_norm_comp_adjoint_eq_one_of_scaledIso [Nontrivial Y] {σ τ : ℝ}
    (hσ : 0 < σ) (hτ : 0 < τ) {L : X →L[ℝ] Y}
    (hiso : (σ * τ) • (L.comp L.adjoint) = .id ℝ Y) :
    σ * τ * ‖L.comp L.adjoint‖ = 1 := by
  have h := congrArg norm hiso
  rwa [norm_smul, Real.norm_of_nonneg (mul_pos hσ hτ).le, ContinuousLinearMap.norm_id] at h

/-- When $Y$ is nontrivial, $\sigma > 0$, $\tau > 0$, and $\sigma \tau L L^* = \mathrm{Id}_Y$,
$\sigma \tau \|L^*\|^2 = 1$. -/
theorem mul_norm_adjoint_sq_eq_one_of_scaledIso [Nontrivial Y] {σ τ : ℝ}
    (hσ : 0 < σ) (hτ : 0 < τ) {L : X →L[ℝ] Y}
    (hiso : (σ * τ) • (L.comp L.adjoint) = .id ℝ Y) :
    σ * τ * ‖L.adjoint‖ ^ 2 = 1 := by
  have hst : 0 < σ * τ := mul_pos hσ hτ
  obtain ⟨y₀, hy₀⟩ := exists_ne (0 : Y)
  have hy₀_pos : 0 < ‖y₀‖ := norm_pos_iff.mpr hy₀
  have hlow : (Real.sqrt (σ * τ))⁻¹ ≤ ‖L.adjoint‖ := by
    have h := L.adjoint.le_opNorm y₀
    rw [norm_adjoint_of_scaledIso hσ hτ hiso y₀] at h
    exact le_of_mul_le_mul_right h hy₀_pos
  have hup : ‖L.adjoint‖ ≤ (Real.sqrt (σ * τ))⁻¹ :=
    L.adjoint.opNorm_le_bound (by positivity) fun y ↦
      (norm_adjoint_of_scaledIso hσ hτ hiso y).le
  rw [le_antisymm hup hlow, inv_pow, Real.sq_sqrt hst.le, mul_inv_cancel₀ hst.ne']

/-- When $Y$ is nontrivial, $\sigma > 0$, $\tau > 0$, and $\sigma \tau L L^* = \mathrm{Id}_Y$,
$\sigma \tau \|L\|^2 = 1$. -/
theorem mul_norm_sq_eq_one_of_scaledIso [Nontrivial Y] {σ τ : ℝ}
    (hσ : 0 < σ) (hτ : 0 < τ) {L : X →L[ℝ] Y}
    (hiso : (σ * τ) • (L.comp L.adjoint) = .id ℝ Y) :
    σ * τ * ‖L‖ ^ 2 = 1 := by
  rw [← ContinuousLinearMap.adjoint.norm_map L]
  exact mul_norm_adjoint_sq_eq_one_of_scaledIso hσ hτ hiso

/-- Under $\sigma > 0$, $\tau > 0$, and $\sigma \tau L L^* = \mathrm{Id}_Y$, $L^*$ maps closed
subsets of $Y$ to closed subsets of $X$. -/
theorem isClosed_image_adjoint_of_scaledIso {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) {L : X →L[ℝ] Y}
    (hiso : (σ * τ) • (L.comp L.adjoint) = .id ℝ Y) {V : Set Y} (hV : IsClosed V) :
    IsClosed (L.adjoint '' V) := by
  set c : ℝ := Real.sqrt (σ * τ)
  have hc : c ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hσ hτ)).ne'
  have himg : L.adjoint '' V = (c • L.adjoint) '' ((fun y : Y ↦ c • y) ⁻¹' V) := by
    ext x
    simp only [mem_image, mem_preimage, FunLike.coe_smul, Pi.smul_apply]
    exact ⟨fun ⟨v, hv, h⟩ ↦ ⟨c⁻¹ • v, by rwa [smul_inv_smul₀ hc],
        by rw [← h, map_smul, smul_inv_smul₀ hc]⟩,
      fun ⟨y, hy, h⟩ ↦ ⟨c • y, hy, by rw [← h, map_smul]⟩⟩
  rw [himg]
  exact (isometry_sqrt_smul_adjoint_of_scaledIso hσ hτ hiso).isClosedEmbedding.isClosedMap _
    (hV.preimage (continuous_const_smul c))

/-- Under $\sigma > 0$, $\tau > 0$, and $\sigma \tau L L^* = \mathrm{Id}_Y$, if $V \subseteq Y$ is
nonempty, closed, and convex, then $L^* V \subseteq X$ is nonempty, closed, and convex. -/
theorem image_adjoint_nonempty_isClosed_convex_of_scaledIso {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    {L : X →L[ℝ] Y} (hiso : (σ * τ) • (L.comp L.adjoint) = .id ℝ Y) {V : Set Y}
    (hV_ne : V.Nonempty) (hV_closed : IsClosed V) (hV_conv : Convex ℝ V) :
    (L.adjoint '' V).Nonempty ∧ IsClosed (L.adjoint '' V) ∧ Convex ℝ (L.adjoint '' V) :=
  ⟨hV_ne.image L.adjoint, isClosed_image_adjoint_of_scaledIso hσ hτ hiso hV_closed,
    hV_conv.linear_image L.adjoint.toLinearMap⟩

private lemma isClosed_smul_set_of_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ρ : ℝ} (hρ : ρ ≠ 0) {S : Set E} (hS : IsClosed S) :
    IsClosed (ρ • S) := by
  have heq : ρ • S = (fun x : E ↦ ρ⁻¹ • x) ⁻¹' S := by
    ext x
    simp only [mem_smul_set, mem_preimage]
    exact ⟨fun ⟨s, hs, h⟩ ↦ by rwa [← h, inv_smul_smul₀ hρ],
      fun hx ↦ ⟨ρ⁻¹ • x, hx, smul_inv_smul₀ hρ x⟩⟩
  rw [heq]
  exact hS.preimage (continuous_const_smul ρ⁻¹)

private lemma nearestPointProj_smul_of_isClosed_convex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {ρ : ℝ} (hρ : ρ ≠ 0) {S : Set E}
    (hS_closed : IsClosed S) (hS_conv : Convex ℝ S) (x : E) :
    Metric.nearestPointProj (ρ • S) x = ρ • Metric.nearestPointProj S (ρ⁻¹ • x) := by
  rcases S.eq_empty_or_nonempty with rfl | hS_ne
  · simp [smul_inv_smul₀ hρ]
  · have hx_unp : x ∈ Metric.unpSet (ρ • S) := by
      rw [Metric.unpSet_eq_univ_of_isClosed_convex hS_ne.smul_set
        (isClosed_smul_set_of_ne_zero hρ hS_closed) (hS_conv.smul ρ)]; trivial
    have hy_unp : ρ⁻¹ • x ∈ Metric.unpSet S := by
      rw [Metric.unpSet_eq_univ_of_isClosed_convex hS_ne hS_closed hS_conv]; trivial
    obtain ⟨hp_mem, hp_le⟩ := Metric.mem_metricProjSet_iff_norm.mp
      (Metric.nearestPointProj_mem_metricProjSet_of_mem_unpSet hy_unp)
    refine (Metric.eq_nearestPointProj_of_mem_unpSet hx_unp ?_).symm
    rw [Metric.mem_metricProjSet_iff_norm]
    refine ⟨smul_mem_smul_set hp_mem, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    rw [show x - ρ • Metric.nearestPointProj S (ρ⁻¹ • x) =
          ρ • (ρ⁻¹ • x - Metric.nearestPointProj S (ρ⁻¹ • x)) by rw [smul_sub, smul_inv_smul₀ hρ],
      show x - ρ • q = ρ • (ρ⁻¹ • x - q) by rw [smul_sub, smul_inv_smul₀ hρ],
      norm_smul, norm_smul]
    exact mul_le_mul_of_nonneg_left (hp_le q hq) (norm_nonneg ρ)

/-- Nearest-point projection onto $L^* V$ in the scaled-isometry regime: for $\sigma > 0$,
$\tau > 0$, $\sigma \tau L L^* = \mathrm{Id}_Y$, and nonempty closed convex $V \subseteq Y$,
$P_{L^* V}(x) = L^*(P_V(\sigma \tau L x))$. -/
theorem nearestPointProj_image_adjoint_of_scaledIso {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    {L : X →L[ℝ] Y} (hiso : (σ * τ) • (L.comp L.adjoint) = .id ℝ Y)
    {V : Set Y} (hV_ne : V.Nonempty) (hV_closed : IsClosed V) (hV_conv : Convex ℝ V) (x : X) :
    Metric.nearestPointProj (L.adjoint '' V) x =
      L.adjoint (Metric.nearestPointProj V ((σ * τ) • L x)) := by
  obtain ⟨hLV_ne, hLV_closed, hLV_conv⟩ :=
    image_adjoint_nonempty_isClosed_convex_of_scaledIso hσ hτ hiso hV_ne hV_closed hV_conv
  have hx_unp : x ∈ Metric.unpSet (L.adjoint '' V) := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hLV_ne hLV_closed hLV_conv]; trivial
  have hy_unp : (σ * τ) • L x ∈ Metric.unpSet V := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hV_ne hV_closed hV_conv]; trivial
  set v : Y := Metric.nearestPointProj V ((σ * τ) • L x)
  obtain ⟨hv_mem, hv_vi⟩ := (Metric.mem_metricProjSet_iff_inner_le_zero hV_conv).mp
    (Metric.nearestPointProj_mem_metricProjSet_of_mem_unpSet hy_unp)
  refine (Metric.eq_nearestPointProj_of_mem_unpSet hx_unp ?_).symm
  rw [Metric.mem_metricProjSet_iff_inner_le_zero hLV_conv]
  refine ⟨mem_image_of_mem L.adjoint hv_mem, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  have hLLv : L (L.adjoint v) = (σ * τ)⁻¹ • v := by
    have hv_eq : (σ * τ) • L (L.adjoint v) = v := DFunLike.congr_fun hiso v
    calc L (L.adjoint v) = (σ * τ)⁻¹ • ((σ * τ) • L (L.adjoint v)) :=
          (inv_smul_smul₀ (mul_pos hσ hτ).ne' _).symm
      _ = (σ * τ)⁻¹ • v := congrArg _ hv_eq
  have hinner : ⟪x - L.adjoint v, L.adjoint w - L.adjoint v⟫_ℝ =
      (σ * τ)⁻¹ * ⟪(σ * τ) • L x - v, w - v⟫_ℝ := by
    rw [← map_sub, ContinuousLinearMap.adjoint_inner_right, map_sub, hLLv,
      show L x - (σ * τ)⁻¹ • v = (σ * τ)⁻¹ • ((σ * τ) • L x - v) by
        rw [smul_sub, inv_smul_smul₀ (mul_pos hσ hτ).ne'], real_inner_smul_left]
  rw [hinner]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (mul_pos hσ hτ).le) (hv_vi w hw)

/-- Scaled projection identity onto $\rho L^* V$: for $\sigma > 0$, $\tau > 0$,
$\sigma \tau L L^* = \mathrm{Id}_Y$, $\rho \neq 0$, and nonempty closed convex $V \subseteq Y$,
$P_{\rho L^* V}(x) = \rho L^*(P_V((\sigma \tau / \rho) L x))$. -/
theorem nearestPointProj_smul_image_adjoint_of_scaledIso {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    {L : X →L[ℝ] Y} (hiso : (σ * τ) • (L.comp L.adjoint) = .id ℝ Y)
    {V : Set Y} (hV_ne : V.Nonempty) (hV_closed : IsClosed V) (hV_conv : Convex ℝ V)
    {ρ : ℝ} (hρ : ρ ≠ 0) (x : X) :
    Metric.nearestPointProj (ρ • (L.adjoint '' V)) x =
      ρ • L.adjoint (Metric.nearestPointProj V ((σ * τ / ρ) • L x)) := by
  rw [nearestPointProj_smul_of_isClosed_convex hρ
      (isClosed_image_adjoint_of_scaledIso hσ hτ hiso hV_closed)
      (hV_conv.linear_image L.adjoint.toLinearMap) x,
    nearestPointProj_image_adjoint_of_scaledIso hσ hτ hiso hV_ne hV_closed hV_conv (ρ⁻¹ • x),
    map_smul, smul_smul, div_eq_mul_inv]

/-- Counterexample on $X = Y = \mathbb{R}$ showing that omitting the factor $\sigma \tau$ inside
$P_V$ fails under all assumptions of the scaled-isometry projection formula: for
$\sigma = \tau = 1 / 2$, $L = 2\,\mathrm{Id}_{\mathbb{R}}$, $V = [0, 1]$, and $x = 1$, we have
$\sigma \tau L L^* = \mathrm{Id}_{\mathbb{R}}$, yet $P_{L^* V}(x) = 1 \neq 2 = L^*(P_V(L x))$. -/
theorem nearestPointProj_image_adjoint_unscaled_counterexample :
    let σ : ℝ := 1 / 2
    let τ : ℝ := 1 / 2
    let L : ℝ →L[ℝ] ℝ := (2 : ℝ) • .id ℝ ℝ
    let V : Set ℝ := Icc 0 1
    let x : ℝ := 1
    0 < σ ∧ 0 < τ ∧ (σ * τ) • (L.comp L.adjoint) = .id ℝ ℝ ∧
      V.Nonempty ∧ IsClosed V ∧ Convex ℝ V ∧
      Metric.nearestPointProj (L.adjoint '' V) x ≠
        L.adjoint (Metric.nearestPointProj V (L x)) := by
  dsimp only
  have hLadj : ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ).adjoint =
      (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ := by
    simp [ContinuousLinearMap.adjoint_id]
  have hiso : ((1 / 2 : ℝ) * (1 / 2)) •
      (((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ).comp
        ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ).adjoint) = .id ℝ ℝ := by
    ext
    simp only [hLadj, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul]
    ring
  have hV_ne : (Icc (0 : ℝ) 1).Nonempty := nonempty_Icc.mpr zero_le_one
  refine ⟨by norm_num, by norm_num, hiso, hV_ne, isClosed_Icc, convex_Icc 0 1, ?_⟩
  have hmem_LV : (1 : ℝ) ∈ ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ).adjoint '' Icc (0 : ℝ) 1 :=
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by rw [hLadj]; norm_num⟩
  have hlhs : Metric.nearestPointProj
      (((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ).adjoint '' Icc (0 : ℝ) 1) 1 = 1 :=
    Metric.nearestPointProj_of_mem hmem_LV
  have h2_unp : (2 : ℝ) ∈ Metric.unpSet (Icc (0 : ℝ) 1) := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hV_ne isClosed_Icc (convex_Icc 0 1)]; trivial
  have hproj2 : Metric.nearestPointProj (Icc (0 : ℝ) 1) 2 = 1 := by
    refine (Metric.eq_nearestPointProj_of_mem_unpSet h2_unp ?_).symm
    rw [Metric.mem_metricProjSet_iff_inner_le_zero (convex_Icc 0 1)]
    refine ⟨⟨zero_le_one, le_rfl⟩, fun q hq ↦ ?_⟩
    simp only [RCLike.inner_apply, conj_trivial]
    linarith [hq.2]
  rw [hlhs, hLadj]
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
    smul_eq_mul, mul_one, hproj2]
  norm_num

/-- Adjoint evaluation formula
`(bclnIsoC σ L).adjoint p = (1 / √σ) • (p.fst - σ • L.adjoint p.snd)`. -/
@[simp, grind =] theorem adjoint_bclnIsoC_apply (σ : ℝ) (L : X →L[ℝ] Y) (p : WithLp 2 (X × Y)) :
    (bclnIsoC σ L).adjoint p = (1 / Real.sqrt σ) • (p.fst - σ • L.adjoint p.snd) := by
  refine ext_inner_left ℝ fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, bclnIsoC_apply, WithLp.prod_inner_apply]
  simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, neg_smul, real_inner_smul_left, inner_neg_left,
    ContinuousLinearMap.adjoint_inner_right, smul_sub, inner_sub_right, real_inner_smul_right,
    smul_smul]
  rcases le_or_gt σ 0 with hσ | hσ
  · simp [Real.sqrt_eq_zero_of_nonpos hσ]
  · have hmul : 1 / Real.sqrt σ * σ = Real.sqrt σ := by
      have hs : Real.sqrt σ ≠ 0 := (Real.sqrt_pos.mpr hσ).ne'
      calc 1 / Real.sqrt σ * σ = 1 / Real.sqrt σ * (Real.sqrt σ * Real.sqrt σ) := by
            rw [Real.mul_self_sqrt hσ.le]
        _ = Real.sqrt σ := by field_simp [hs]
    rw [hmul, sub_eq_add_neg]

/-- Under $\sigma > 0$, $\tau > 0$, and $\sigma \tau L L^* = \mathrm{Id}_Y$, `bclnIsoC σ L`
satisfies $C C^* = \mathbf{M}$. -/
theorem bclnIsoC_comp_adjoint {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) {L : X →L[ℝ] Y}
    (hiso : (σ * τ) • (L.comp L.adjoint) = .id ℝ Y) :
    (bclnIsoC σ L).comp (bclnIsoC σ L).adjoint = bclnM σ τ L := by
  have hs : Real.sqrt σ ≠ 0 := (Real.sqrt_pos.mpr hσ).ne'
  ext p
  refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
  · simp only [WithLp.ofLp_fst, ContinuousLinearMap.comp_apply, adjoint_bclnIsoC_apply,
      bclnIsoC_apply, bclnM_fst, smul_sub, smul_smul]
    have hc1 : 1 / Real.sqrt σ * (1 / Real.sqrt σ) = 1 / σ := by
      rw [one_div_mul_one_div, Real.mul_self_sqrt hσ.le]
    have hc2 : 1 / Real.sqrt σ * (1 / Real.sqrt σ * σ) = 1 := by
      rw [← mul_assoc, hc1, one_div_mul_cancel hσ.ne']
    rw [hc1, hc2, one_smul]
  · have hLLp : σ • L (L.adjoint p.snd) = (1 / τ) • p.snd := by
      have hp : (σ * τ) • L (L.adjoint p.snd) = p.snd := DFunLike.congr_fun hiso p.snd
      calc σ • L (L.adjoint p.snd) = (1 / τ) • ((σ * τ) • L (L.adjoint p.snd)) := by
            rw [smul_smul]; congr 1; field_simp [hτ.ne']
        _ = (1 / τ) • p.snd := by rw [hp]
    have hcomp2 : ((bclnIsoC σ L) ((bclnIsoC σ L).adjoint p)).snd =
        (-Real.sqrt σ) • L ((1 / Real.sqrt σ) • (p.fst - σ • L.adjoint p.snd)) := by
      rw [bclnIsoC_apply, WithLp.toLp_snd, adjoint_bclnIsoC_apply]
    change (((bclnIsoC σ L) ((bclnIsoC σ L).adjoint p))).snd = (bclnM σ τ L p).snd
    rw [hcomp2, bclnM_snd, map_smul, smul_smul,
      show -Real.sqrt σ * (1 / Real.sqrt σ) = -1 by field_simp [hs],
      neg_one_smul, map_sub, map_smul, hLLp, neg_sub, add_comm, sub_eq_add_neg]

/-- Fixed-point formula for the reduced operator in the scaled-isometry paramonotone setting: for
maximally monotone paramonotone $A$ and $B$ with $\sigma > 0$, $\tau > 0$, and
$\sigma \tau L L^* = \mathrm{Id}_Y$,
$\mathrm{Fix}(\widetilde{T}) = \sigma^{-1/2}(Z - \sigma L^* K)$. -/
theorem fixedPoints_bclnReducedOp_bclnIsoC {A : X → Set X} {L : X →L[ℝ] Y} {B : Y → Set Y}
    (hA_max : IsMaximalMonotone A) (hB_max : IsMaximalMonotone B)
    (hA_para : IsParamonotone A) (hB_para : IsParamonotone B)
    {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (hiso : (σ * τ) • (L.comp L.adjoint) = .id ℝ Y) :
    Function.fixedPoints (bclnReducedOp A L B σ τ (bclnIsoC σ L)) =
      (1 / Real.sqrt σ) • (primalSol A L B - σ • (L.adjoint '' dualSol A L B)) := by
  rw [fixedPoints_bclnReducedOp hA_max hB_max hσ hτ (bclnIsoC_comp_adjoint hσ hτ hiso),
    fixedPoints_bclnT_of_isParamonotone L hA_max hB_max hA_para hB_para hσ hτ]
  ext w
  simp only [mem_image, mem_preimage, mem_prod, mem_smul_set, Set.mem_sub]
  constructor
  · rintro ⟨p, ⟨hz, hk⟩, rfl⟩
    rw [adjoint_bclnIsoC_apply]
    exact ⟨p.fst - σ • L.adjoint p.snd,
      ⟨p.fst, hz, σ • L.adjoint p.snd, ⟨L.adjoint p.snd, ⟨p.snd, hk, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨z, hz, _, ⟨_, ⟨k, hk, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    exact ⟨WithLp.toLp 2 (z, k), ⟨hz, hk⟩, by simp⟩

/-- Scaled inverse relation $Z - \sigma L^* K = \sqrt{\sigma}\,\mathrm{Fix}(\widetilde{T})$ under
paramonotonicity and $\sigma \tau L L^* = \mathrm{Id}_Y$. -/
theorem sub_smul_adjoint_dualSol_eq_smul_fixedPoints {A : X → Set X} {L : X →L[ℝ] Y}
    {B : Y → Set Y} (hA_max : IsMaximalMonotone A) (hB_max : IsMaximalMonotone B)
    (hA_para : IsParamonotone A) (hB_para : IsParamonotone B)
    {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (hiso : (σ * τ) • (L.comp L.adjoint) = .id ℝ Y) :
    primalSol A L B - σ • (L.adjoint '' dualSol A L B) =
      Real.sqrt σ • Function.fixedPoints (bclnReducedOp A L B σ τ (bclnIsoC σ L)) := by
  have hs : Real.sqrt σ ≠ 0 := (Real.sqrt_pos.mpr hσ).ne'
  rw [fixedPoints_bclnReducedOp_bclnIsoC hA_max hB_max hA_para hB_para hσ hτ hiso, smul_smul,
    mul_one_div_cancel hs, one_smul]

/-- Projection onto $Z - \sigma L^* K$ via the reduced fixed-point set: for maximally monotone
paramonotone $A$ and $B$ with $\sigma > 0$, $\tau > 0$, and $\sigma \tau L L^* = \mathrm{Id}_Y$,
$P_{Z - \sigma L^* K}(x) = \sqrt{\sigma}\,P_{\mathrm{Fix}(\widetilde{T})}(\sigma^{-1/2} x)$. -/
theorem nearestPointProj_sub_smul_adjoint_dualSol {A : X → Set X} {L : X →L[ℝ] Y} {B : Y → Set Y}
    (hA_max : IsMaximalMonotone A) (hB_max : IsMaximalMonotone B)
    (hA_para : IsParamonotone A) (hB_para : IsParamonotone B)
    {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (hiso : (σ * τ) • (L.comp L.adjoint) = .id ℝ Y) (x : X) :
    Metric.nearestPointProj (primalSol A L B - σ • (L.adjoint '' dualSol A L B)) x =
      Real.sqrt σ •
        Metric.nearestPointProj
          (Function.fixedPoints (bclnReducedOp A L B σ τ (bclnIsoC σ L)))
          ((1 / Real.sqrt σ) • x) := by
  have hs : Real.sqrt σ ≠ 0 := (Real.sqrt_pos.mpr hσ).ne'
  have hcomp := bclnIsoC_comp_adjoint hσ hτ hiso
  rw [sub_smul_adjoint_dualSol_eq_smul_fixedPoints hA_max hB_max hA_para hB_para hσ hτ hiso,
    nearestPointProj_smul_of_isClosed_convex hs
      (isClosed_fixedPoints_bclnReducedOp hA_max hB_max hσ hτ hcomp)
      (convex_fixedPoints_bclnReducedOp hA_max hB_max hσ hτ hcomp) x,
    one_div]

/-- Equivalent projection onto $\mathrm{Fix}(\widetilde{T})$ in terms of $P_{Z - \sigma L^* K}$:
$P_{\mathrm{Fix}(\widetilde{T})}(w) = \sigma^{-1/2}\,P_{Z - \sigma L^* K}(\sqrt{\sigma} w)$. -/
theorem nearestPointProj_fixedPoints_bclnReducedOp_bclnIsoC {A : X → Set X} {L : X →L[ℝ] Y}
    {B : Y → Set Y} (hA_max : IsMaximalMonotone A) (hB_max : IsMaximalMonotone B)
    (hA_para : IsParamonotone A) (hB_para : IsParamonotone B)
    {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (hiso : (σ * τ) • (L.comp L.adjoint) = .id ℝ Y) (w : X) :
    Metric.nearestPointProj
        (Function.fixedPoints (bclnReducedOp A L B σ τ (bclnIsoC σ L))) w =
      (1 / Real.sqrt σ) •
        Metric.nearestPointProj
          (primalSol A L B - σ • (L.adjoint '' dualSol A L B)) (Real.sqrt σ • w) := by
  have hs : Real.sqrt σ ≠ 0 := (Real.sqrt_pos.mpr hσ).ne'
  rw [nearestPointProj_sub_smul_adjoint_dualSol hA_max hB_max hA_para hB_para hσ hτ hiso,
    smul_smul, one_div_mul_cancel hs, one_smul, smul_smul, one_div_mul_cancel hs, one_smul]

private lemma isClosed_convex_sub_smul_adjoint_dualSol_aux {A : X → Set X} {L : X →L[ℝ] Y}
    {B : Y → Set Y} (hA_max : IsMaximalMonotone A) (hB_max : IsMaximalMonotone B)
    (hA_para : IsParamonotone A) (hB_para : IsParamonotone B)
    {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (hiso : (σ * τ) • (L.comp L.adjoint) = .id ℝ Y)
    {ρ : ℝ} (hρ : 0 < ρ) :
    IsClosed (primalSol A L B - ρ • (L.adjoint '' dualSol A L B)) ∧
      Convex ℝ (primalSol A L B - ρ • (L.adjoint '' dualSol A L B)) := by
  set τ' : ℝ := σ * τ / ρ
  have hτ' : 0 < τ' := div_pos (mul_pos hσ hτ) hρ
  have hiso' : (ρ * τ') • (L.comp L.adjoint) = .id ℝ Y := by
    rwa [show ρ * τ' = σ * τ by dsimp only [τ']; exact mul_div_cancel₀ _ hρ.ne']
  rw [sub_smul_adjoint_dualSol_eq_smul_fixedPoints hA_max hB_max hA_para hB_para hρ hτ' hiso']
  have hcomp := bclnIsoC_comp_adjoint hρ hτ' hiso'
  exact ⟨isClosed_smul_set_of_ne_zero (Real.sqrt_pos.mpr hρ).ne'
      (isClosed_fixedPoints_bclnReducedOp hA_max hB_max hρ hτ' hcomp),
    (convex_fixedPoints_bclnReducedOp hA_max hB_max hρ hτ' hcomp).smul (Real.sqrt ρ)⟩

/-- Under maximally monotone paramonotone $A$ and $B$ and $\sigma \tau L L^* = \mathrm{Id}_Y$ with
$\sigma, \tau > 0$, the difference set $Z - \rho L^* K$ is closed in $X$ for every $\rho > 0$. -/
theorem isClosed_sub_smul_adjoint_dualSol_of_scaledIso {A : X → Set X} {L : X →L[ℝ] Y}
    {B : Y → Set Y} (hA_max : IsMaximalMonotone A) (hB_max : IsMaximalMonotone B)
    (hA_para : IsParamonotone A) (hB_para : IsParamonotone B)
    {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (hiso : (σ * τ) • (L.comp L.adjoint) = .id ℝ Y)
    {ρ : ℝ} (hρ : 0 < ρ) :
    IsClosed (primalSol A L B - ρ • (L.adjoint '' dualSol A L B)) :=
  (isClosed_convex_sub_smul_adjoint_dualSol_aux hA_max hB_max hA_para hB_para hσ hτ hiso hρ).1

/-- Under maximally monotone paramonotone $A$ and $B$ and $\sigma \tau L L^* = \mathrm{Id}_Y$ with
$\sigma, \tau > 0$, the difference set $Z - \rho L^* K$ is convex in $X$ for every $\rho > 0$. -/
theorem convex_sub_smul_adjoint_dualSol_of_scaledIso {A : X → Set X} {L : X →L[ℝ] Y}
    {B : Y → Set Y} (hA_max : IsMaximalMonotone A) (hB_max : IsMaximalMonotone B)
    (hA_para : IsParamonotone A) (hB_para : IsParamonotone B)
    {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (hiso : (σ * τ) • (L.comp L.adjoint) = .id ℝ Y)
    {ρ : ℝ} (hρ : 0 < ρ) :
    Convex ℝ (primalSol A L B - ρ • (L.adjoint '' dualSol A L B)) :=
  (isClosed_convex_sub_smul_adjoint_dualSol_aux hA_max hB_max hA_para hB_para hσ hτ hiso hρ).2

end ScaledIsometry

/-! ### Douglas–Rachford Specialization -/

section DouglasRachford

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- In the Douglas–Rachford specialization $Y = X$, $L = \mathrm{Id}_X$, and $\sigma = 1$,
`(bclnIsoC 1 (.id ℝ X)).adjoint` maps $(x, y) \mapsto x - y$. -/
theorem adjoint_bclnIsoC_one_id (p : WithLp 2 (X × X)) :
    (bclnIsoC 1 (.id ℝ X)).adjoint p = p.fst - p.snd := by simp [ContinuousLinearMap.adjoint_id]
/-- When $Y = X$, $L = \mathrm{Id}_X$, $\sigma = \tau = 1$, and $B$ is maximally monotone, the BCLN
reduced operator `bclnReducedOp A (.id ℝ X) B 1 1 (bclnIsoC 1 (.id ℝ X))` equals the classical
Douglas–Rachford splitting operator $x \mapsto x - J_A x + J_B(2 J_A x - x)$. -/
theorem bclnReducedOp_one_id (A : X → Set X) {B : X → Set X} (hB : IsMaximalMonotone B) (x : X) :
    bclnReducedOp A (.id ℝ X) B 1 1 (bclnIsoC 1 (.id ℝ X)) x =
      x - resolvent A 1 x + resolvent B 1 ((2 : ℝ) • resolvent A 1 x - x) := by
  rw [bclnReducedOp_apply, bclnIsoC_one_id, adjoint_bclnIsoC_one_id]
  simp only [bclnInvAdd_apply, WithLp.toLp_fst, WithLp.toLp_snd, ContinuousLinearMap.id_apply,
    one_smul, mul_one, ← sub_eq_add_neg, hB.resolvent_opInv_eq zero_lt_one, inv_one]
  set u := resolvent A 1 x; set v := resolvent B 1 ((2 : ℝ) • u - x)
  calc u - (((2 : ℝ) • u - x) - v) = u - ((u + u - x) - v) := by rw [two_smul]
    _ = x - u + v := by abel
/-- Fixed-point set of the Douglas–Rachford reduced operator under paramonotonicity: for maximally
monotone paramonotone $A$ and $B$ on $X$, $\mathrm{Fix}(\widetilde{T}) = Z - K$. -/
theorem fixedPoints_bclnReducedOp_one_id {A B : X → Set X}
    (hA_max : IsMaximalMonotone A) (hB_max : IsMaximalMonotone B)
    (hA_para : IsParamonotone A) (hB_para : IsParamonotone B) :
    Function.fixedPoints (bclnReducedOp A (.id ℝ X) B 1 1 (bclnIsoC 1 (.id ℝ X))) =
      primalSol A (.id ℝ X) B - dualSol A (.id ℝ X) B := by
  have hiso : ((1 : ℝ) * 1) • ((ContinuousLinearMap.id ℝ X).comp
      (ContinuousLinearMap.id ℝ X).adjoint) = .id ℝ X := by
    ext x; simp [ContinuousLinearMap.adjoint_id]
  rw [fixedPoints_bclnReducedOp_bclnIsoC hA_max hB_max hA_para hB_para zero_lt_one zero_lt_one hiso]
  simp [ContinuousLinearMap.adjoint_id]
end DouglasRachford

end Papers.arxiv_2412_11880
