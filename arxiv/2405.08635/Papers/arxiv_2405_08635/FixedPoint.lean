module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco J. Aragón-Artacho, Weiwei Cai,
   Yair Censor, Aviv Gibali, Chongyuan Shui, and David Torregrosa-Belén, "Approaches to iterative
   algorithms for solving nonlinear equations with an application in tomographic absorption
   spectroscopy", arXiv:2405.08635 (v1), https://arxiv.org/abs/2405.08635v1. Original paper
   copyright (c) 2024 the author(s) (supplied notice: (c) 2022 Communications in Optimization
   Theory), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors or copyright holders is implied.
   See README.md. -/

public import PaperLib.Optimization.MonotoneOperator.QuasiNonexpansive
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Problem Formulation and Alternating Common Fixed Point Algorithm

This module formalizes Section 2 of Aragón-Artacho, Cai, Censor, Gibali, Shui, and
Torregrosa-Belén, *Approaches to iterative algorithms for solving nonlinear equations with an
application in tomographic absorption spectroscopy* (`arXiv:2405.08635v1`):

1. **Coupled nonlinear equations on $\mathbb{R}^M \times \mathbb{R}^M$**:
   given mappings $\beta_k : \mathbb{R}^M \times \mathbb{R}^M \to \mathbb{R}^M$ and target vectors
   $b^k \in \mathbb{R}^M$ ($k \in \mathrm{Fin}\,W$) without differentiability assumptions, finding
   $x, y \in \mathbb{R}^M$ with $\beta_k(x, y) = b^k$ for all $k$ (`IsNonlinearSystemSol`).
2. **Operator-equation and fixed-point translation for self-mappings**:
   coordinate assembly $\Gamma(z)_j = \gamma_j(z)$ (`coordOperator`), the affine-shift fixed-point
   operator $T(x) = c + (x - \Gamma(x))$ (`fixedPointShiftOp`), and the equivalence
   $x^* \in \mathrm{Fix}(T) \iff \Gamma(x^*) = c$.
3. **Product-space doubling and common fixed-point reformulation**:
   the doubled self-mappings $B_k(x, y) = (\beta_k(x, y), \beta_k(x, y))$ (`doubledOp`) and
   $T_k(x, y) = (b^k, b^k) + ((x, y) - B_k(x, y))$ (`doubledFixedPointOp`), proving that solving
   the coupled nonlinear system is equivalent to $(x^*, y^*) \in \bigcap_k \mathrm{Fix}(T_k)$
   (`isNonlinearSystemSol_iff_mem_iInter_fixedPoints`).
4. **Cyclic Sequential Algorithm (CSA) and Alternating Common Fixed Points Algorithm**:
   cyclic control $i(\ell) = \ell \bmod W$ (`cyclicIndex`), general CSA step and iteration
   (`csaStep`, `csaIter`), specialization to the doubled operators (`altCommonFixedPointStep`,
   `altCommonFixedPointIter`), stationarity at solutions, and invariance of the block-coordinate
   difference $x^\ell - y^\ell = x^0 - y^0$ (`fst_sub_snd_altCommonFixedPointIter`).
5. **Directed operators ("cutters"), diagonal-subspace projection, and non-vacuity**:
   the cutter predicate $\forall q \in \mathrm{Fix}(T),\, \|x - T(x)\|^2 \le
   \langle x - T(x), x - q \rangle$ (`IsCutter`), its equivalence with $1$-strong
   quasi-nonexpansiveness (`isCutter_iff_isStronglyQuasiNonexpansive_one`), Fejér monotonicity of
   CSA for families of cutters with relaxation parameters in $[0, 2]$, verification of all cutter
   and closedness-at-zero properties for orthogonal projection onto the diagonal subspace
   (`diagSubspaceProj`), and a concrete non-affine system on $\mathbb{R}^2$ admitting a unique
   common fixed point (`exists_nonlinearSystem_cfpp_fin2`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2405_08635`:

- `IsNonlinearSystemSol`, `isNonlinearSystemSol_def`, `isNonlinearSystemSol_iff`
- `coordOperator`, `coordOperator_def`, `coordOperator_apply`,
  `forall_coord_eq_iff_coordOperator_eq`
- `fixedPointShiftOp`, `fixedPointShiftOp_def`, `fixedPointShiftOp_apply`,
  `fixedPointShiftOp_eq_self_iff`, `mem_fixedPoints_fixedPointShiftOp_iff`,
  `mem_fixedPoints_fixedPointShiftOp_coordOperator_iff`
- `doubledOp`, `doubledOp_def`, `doubledOp_apply`, `eq_iff_doubledOp_eq`
- `doubledFixedPointOp`, `doubledFixedPointOp_def`, `doubledFixedPointOp_apply`,
  `doubledFixedPointOp_fst`, `doubledFixedPointOp_snd`, `doubledFixedPointOp_eq_self_iff`,
  `mem_fixedPoints_doubledFixedPointOp_iff`, `isNonlinearSystemSol_iff_mem_iInter_fixedPoints`
- `cyclicIndex`, `cyclicIndex_def`, `val_cyclicIndex`, `cyclicIndex_add_right`
- `csaStep`, `csaStep_def`, `csaStep_apply`, `csaIter`, `csaIter_def`, `csaIter_zero`,
  `csaIter_succ`, `csaStep_eq_self_of_mem_fixedPoints`,
  `csaIter_eq_self_of_mem_iInter_fixedPoints`
- `altCommonFixedPointStep`, `altCommonFixedPointStep_def`, `altCommonFixedPointStep_apply`,
  `altCommonFixedPointStep_eq_add_smul_sub`, `altCommonFixedPointIter`,
  `altCommonFixedPointIter_def`, `altCommonFixedPointIter_zero`, `altCommonFixedPointIter_succ`,
  `altCommonFixedPointStep_eq_csaStep`, `altCommonFixedPointIter_eq_csaIter`,
  `altCommonFixedPointStep_eq_self_of_isNonlinearSystemSol`,
  `altCommonFixedPointIter_eq_self_of_isNonlinearSystemSol`,
  `fst_sub_snd_altCommonFixedPointStep`, `fst_sub_snd_altCommonFixedPointIter`,
  `ne_of_fst_sub_snd_ne_altCommonFixedPointIter`
- `IsCutter`, `isCutter_def`, `isCutter_iff`, `isCutter_iff_isStronglyQuasiNonexpansive_one`,
  `IsFirmlyNonexpansive.isCutter`, `norm_csaStep_sub_sq_le_of_isCutter`,
  `isFejerMonotone_csaIter_of_isCutter`
- `diagSubspaceProj`, `diagSubspaceProj_def`, `ofLp_diagSubspaceProj`, `fst_diagSubspaceProj`,
  `snd_diagSubspaceProj`, `mem_fixedPoints_diagSubspaceProj_iff`, `fixedPoints_diagSubspaceProj`,
  `diagSubspaceProj_idem`, `isFirmlyNonexpansive_diagSubspaceProj`,
  `isStronglyQuasiNonexpansive_diagSubspaceProj`, `isCutter_diagSubspaceProj`,
  `isWeaklyDemiclosedAtZero_diagSubspaceProj`,
  `mem_fixedPoints_diagSubspaceProj_of_tendsto_of_tendsto_sub_zero`
- `exists_nonlinearSystem_cfpp_fin2`

## Source correspondence

- `COT_tem-_Rev_AFP_110524.tex` (`arXiv:2405.08635v1`), Section 2
  (`\label{sect:1}`, lines 252–444):
  - Problem 1 (`\label{prob:nonl-syst}`), Eq. (2.1) (`\label{e:absyst}`), and Condition 1
    (`\label{cond:no-derivatives}`, modeled by imposing zero differentiability assumptions on
    $\beta_k$): `IsNonlinearSystemSol`, `isNonlinearSystemSol_def`, `isNonlinearSystemSol_iff`.
  - Eqs. (2.2)–(2.6) (`\label{eq:generic-prob}`, `\label{eq:operator-1}`, `\label{e:trick}`):
    `coordOperator`, `forall_coord_eq_iff_coordOperator_eq`, `fixedPointShiftOp`,
    `fixedPointShiftOp_eq_self_iff`, `mem_fixedPoints_fixedPointShiftOp_iff`,
    `mem_fixedPoints_fixedPointShiftOp_coordOperator_iff`.
  - Eqs. (2.7)–(2.12) (`\label{e:Tkdouble}`, `\label{e:CFFP}`): `doubledOp`,
    `eq_iff_doubledOp_eq`, `doubledFixedPointOp`, `doubledFixedPointOp_fst`,
    `doubledFixedPointOp_snd`, `doubledFixedPointOp_eq_self_iff`,
    `mem_fixedPoints_doubledFixedPointOp_iff`, `isNonlinearSystemSol_iff_mem_iInter_fixedPoints`.
  - Algorithm 1 (`\label{alg:AFP-1}`) and Alternating Common Fixed Points Algorithm Eq. (2.13)
    (`\label{eq:scheme0}`, plus lines 438–443 on identical block coordinates): `cyclicIndex`,
    `csaStep`, `csaIter`, `csaStep_eq_self_of_mem_fixedPoints`,
    `csaIter_eq_self_of_mem_iInter_fixedPoints`, `altCommonFixedPointStep`,
    `altCommonFixedPointIter`, `altCommonFixedPointStep_eq_csaStep`,
    `altCommonFixedPointIter_eq_csaIter`,
    `altCommonFixedPointStep_eq_self_of_isNonlinearSystemSol`,
    `altCommonFixedPointIter_eq_self_of_isNonlinearSystemSol`,
    `fst_sub_snd_altCommonFixedPointStep`, `fst_sub_snd_altCommonFixedPointIter`,
    `ne_of_fst_sub_snd_ne_altCommonFixedPointIter`.
  - Directed operators ("cutters") and diagonal-subspace projection example (lines 421–426,
    Footnote 2): `IsCutter`, `isCutter_iff_isStronglyQuasiNonexpansive_one`,
    `norm_csaStep_sub_sq_le_of_isCutter`, `isFejerMonotone_csaIter_of_isCutter`,
    `diagSubspaceProj`, `fixedPoints_diagSubspaceProj`, `diagSubspaceProj_idem`,
    `isFirmlyNonexpansive_diagSubspaceProj`, `isStronglyQuasiNonexpansive_diagSubspaceProj`,
    `isCutter_diagSubspaceProj`, `isWeaklyDemiclosedAtZero_diagSubspaceProj`,
    `mem_fixedPoints_diagSubspaceProj_of_tendsto_of_tendsto_sub_zero`.

-/

@[expose] public section

open Filter Topology

namespace Papers.arxiv_2405_08635

/-! ### Coupled System of Nonlinear Equations on $\mathbb{R}^M \times \mathbb{R}^M$ -/

section NonlinearSystem

/-- Solution predicate for a finite family of coupled nonlinear vector equations on
$\mathbb{R}^M \times \mathbb{R}^M$: a pair $(x, y) \in \mathbb{R}^M \times \mathbb{R}^M$ solves the
system specified by $\beta_k : \mathbb{R}^M \times \mathbb{R}^M \to \mathbb{R}^M$ and target vectors
$b^k \in \mathbb{R}^M$ ($k \in \mathrm{Fin}\,W$) if $\beta_k(x, y) = b^k$ for every $k$. -/
def IsNonlinearSystemSol {M W : ℕ}
    (β : Fin W → EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (b : Fin W → EuclideanSpace ℝ (Fin M)) (x y : EuclideanSpace ℝ (Fin M)) : Prop :=
  ∀ k, β k (x, y) = b k

/-- Definitional equality for `IsNonlinearSystemSol`. -/
theorem isNonlinearSystemSol_def {M W : ℕ}
    (β : Fin W → EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (b : Fin W → EuclideanSpace ℝ (Fin M)) (x y : EuclideanSpace ℝ (Fin M)) :
    IsNonlinearSystemSol β b x y = (∀ k, β k (x, y) = b k) := rfl

/-- Equationwise characterization of `IsNonlinearSystemSol`. -/
@[simp, grind =]
theorem isNonlinearSystemSol_iff {M W : ℕ}
    {β : Fin W → EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M)}
    {b : Fin W → EuclideanSpace ℝ (Fin M)} {x y : EuclideanSpace ℝ (Fin M)} :
    IsNonlinearSystemSol β b x y ↔ ∀ k, β k (x, y) = b k := Iff.rfl

end NonlinearSystem

/-! ### Coordinate Operator Assembly and Self-Mapping Fixed-Point Translation -/

section SelfMappingFixedPoint

/-- Self-mapping $\Gamma : \mathbb{R}^M \to \mathbb{R}^M$ assembled from $M$ scalar component
functions $\gamma_j : \mathbb{R}^M \to \mathbb{R}$ via $\Gamma(z)_j = \gamma_j(z)$. -/
def coordOperator {M : ℕ} (γ : Fin M → EuclideanSpace ℝ (Fin M) → ℝ)
    (z : EuclideanSpace ℝ (Fin M)) : EuclideanSpace ℝ (Fin M) :=
  (WithLp.equiv 2 (Fin M → ℝ)).symm fun j ↦ γ j z

/-- Definitional equality for `coordOperator`. -/
theorem coordOperator_def {M : ℕ} (γ : Fin M → EuclideanSpace ℝ (Fin M) → ℝ)
    (z : EuclideanSpace ℝ (Fin M)) :
    coordOperator γ z = (WithLp.equiv 2 (Fin M → ℝ)).symm fun j ↦ γ j z := rfl

/-- Coordinate evaluation of `coordOperator`: the $j$-th component of `coordOperator γ z` is
`γ j z`. -/
@[simp, grind =]
theorem coordOperator_apply {M : ℕ} (γ : Fin M → EuclideanSpace ℝ (Fin M) → ℝ)
    (z : EuclideanSpace ℝ (Fin M)) (j : Fin M) :
    coordOperator γ z j = γ j z := rfl

/-- Equivalence between the scalar system $\forall j,\, \gamma_j(z) = c_j$ and the vector operator
equation $\Gamma(z) = c$ on $\mathbb{R}^M$. -/
theorem forall_coord_eq_iff_coordOperator_eq {M : ℕ}
    {γ : Fin M → EuclideanSpace ℝ (Fin M) → ℝ} {z c : EuclideanSpace ℝ (Fin M)} :
    (∀ j, γ j z = c j) ↔ coordOperator γ z = c := by
  rw [PiLp.ext_iff]
  simp only [coordOperator_apply]

/-- Fixed-point shift operator $T(x) = c + (x - \Gamma(x))$ associated with an operator equation
$\Gamma(x) = c$ on an additive commutative group $E$. -/
def fixedPointShiftOp {E : Type*} [AddCommGroup E] (c : E) (Γ : E → E) (x : E) : E :=
  c + (x - Γ x)

/-- Function-level definitional equality for `fixedPointShiftOp`. -/
theorem fixedPointShiftOp_def {E : Type*} [AddCommGroup E] (c : E) (Γ : E → E) :
    fixedPointShiftOp c Γ = fun x ↦ c + (x - Γ x) := rfl

/-- Pointwise evaluation of `fixedPointShiftOp`. -/
@[simp, grind =]
theorem fixedPointShiftOp_apply {E : Type*} [AddCommGroup E] (c : E) (Γ : E → E) (x : E) :
    fixedPointShiftOp c Γ x = c + (x - Γ x) := rfl

/-- Fixed-point equivalence for `fixedPointShiftOp`: $c + (x^* - \Gamma(x^*)) = x^*$ if and only if
$\Gamma(x^*) = c$. -/
theorem fixedPointShiftOp_eq_self_iff {E : Type*} [AddCommGroup E]
    {c : E} {Γ : E → E} {xStar : E} :
    fixedPointShiftOp c Γ xStar = xStar ↔ Γ xStar = c := by
  rw [fixedPointShiftOp_apply]
  constructor
  · intro h
    calc Γ xStar = (xStar + c) - (c + (xStar - Γ xStar)) := by abel
      _ = (xStar + c) - xStar := by rw [h]
      _ = c := by abel
  · intro h
    rw [h]
    abel

/-- Membership in the fixed-point set of `fixedPointShiftOp c Γ` is equivalent to solving the
operator equation $\Gamma(x^*) = c$. -/
@[grind =]
theorem mem_fixedPoints_fixedPointShiftOp_iff {E : Type*} [AddCommGroup E]
    {c : E} {Γ : E → E} {xStar : E} :
    xStar ∈ Function.fixedPoints (fixedPointShiftOp c Γ) ↔ Γ xStar = c := by
  rw [Function.mem_fixedPoints_iff, fixedPointShiftOp_eq_self_iff]

/-- Solving the scalar system $\forall j,\, \gamma_j(x^*) = c_j$ on $\mathbb{R}^M$ is equivalent to
$x^*$ being a fixed point of `fixedPointShiftOp c (coordOperator γ)`. -/
theorem mem_fixedPoints_fixedPointShiftOp_coordOperator_iff {M : ℕ}
    {γ : Fin M → EuclideanSpace ℝ (Fin M) → ℝ}
    {c xStar : EuclideanSpace ℝ (Fin M)} :
    xStar ∈ Function.fixedPoints (fixedPointShiftOp c (coordOperator γ)) ↔
      ∀ j, γ j xStar = c j := by
  rw [mem_fixedPoints_fixedPointShiftOp_iff, ← forall_coord_eq_iff_coordOperator_eq]

end SelfMappingFixedPoint

/-! ### Product-Space Doubled Self-Mappings and Common Fixed-Point Equivalence -/

section DoubledOperators

/-- Doubled product-space self-mapping $B_k : \mathbb{R}^M \times \mathbb{R}^M \to
\mathbb{R}^M \times \mathbb{R}^M$ given by $B_k(p) = (\beta_k(p), \beta_k(p))$. -/
def doubledOp {M W : ℕ}
    (β : Fin W → EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (k : Fin W) (p : EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M)) :
    EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M) :=
  (β k p, β k p)

/-- Function-level definitional equality for `doubledOp`. -/
theorem doubledOp_def {M W : ℕ}
    (β : Fin W → EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (k : Fin W) :
    doubledOp β k = fun p ↦ (β k p, β k p) :=
  rfl

/-- Pointwise evaluation of `doubledOp`. -/
@[simp, grind =]
theorem doubledOp_apply {M W : ℕ}
    (β : Fin W → EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (k : Fin W) (p : EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M)) :
    doubledOp β k p = (β k p, β k p) :=
  rfl

/-- Equivalence between the $k$-th equation $\beta_k(x, y) = b^k$ and the doubled product equation
$B_k(x, y) = (b^k, b^k)$. -/
theorem eq_iff_doubledOp_eq {M W : ℕ}
    {β : Fin W → EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M)}
    {b : Fin W → EuclideanSpace ℝ (Fin M)} {k : Fin W}
    {x y : EuclideanSpace ℝ (Fin M)} :
    β k (x, y) = b k ↔ doubledOp β k (x, y) = (b k, b k) := by
  simp only [doubledOp_apply, Prod.mk.injEq, and_self]

/-- Product-space fixed-point operator
$T_k(p) = (b^k, b^k) + (p - B_k(p))$ on $\mathbb{R}^M \times \mathbb{R}^M$, obtained by applying
`fixedPointShiftOp` to the doubled target $(b^k, b^k)$ and doubled operator `doubledOp β k`. -/
def doubledFixedPointOp {M W : ℕ}
    (β : Fin W → EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (b : Fin W → EuclideanSpace ℝ (Fin M)) (k : Fin W) :
    EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M) →
      EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M) :=
  fixedPointShiftOp (b k, b k) (doubledOp β k)

/-- Definitional equality expressing `doubledFixedPointOp` via `fixedPointShiftOp` and
`doubledOp`. -/
theorem doubledFixedPointOp_def {M W : ℕ}
    (β : Fin W → EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (b : Fin W → EuclideanSpace ℝ (Fin M)) (k : Fin W) :
    doubledFixedPointOp β b k = fixedPointShiftOp (b k, b k) (doubledOp β k) :=
  rfl

/-- Pointwise evaluation of `doubledFixedPointOp`:
$T_k(p) = (b^k, b^k) + (p - B_k(p))$. -/
@[simp, grind =]
theorem doubledFixedPointOp_apply {M W : ℕ}
    (β : Fin W → EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (b : Fin W → EuclideanSpace ℝ (Fin M)) (k : Fin W)
    (p : EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M)) :
    doubledFixedPointOp β b k p = (b k, b k) + (p - doubledOp β k p) :=
  rfl

/-- First block coordinate of `doubledFixedPointOp`:
$(T_k(p))_1 = b^k + (p_1 - \beta_k(p))$. -/
theorem doubledFixedPointOp_fst {M W : ℕ}
    (β : Fin W → EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (b : Fin W → EuclideanSpace ℝ (Fin M)) (k : Fin W)
    (p : EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M)) :
    (doubledFixedPointOp β b k p).1 = b k + (p.1 - β k p) :=
  rfl

/-- Second block coordinate of `doubledFixedPointOp`:
$(T_k(p))_2 = b^k + (p_2 - \beta_k(p))$. -/
theorem doubledFixedPointOp_snd {M W : ℕ}
    (β : Fin W → EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (b : Fin W → EuclideanSpace ℝ (Fin M)) (k : Fin W)
    (p : EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M)) :
    (doubledFixedPointOp β b k p).2 = b k + (p.2 - β k p) :=
  rfl

/-- A pair $(x^*, y^*)$ satisfies $T_k(x^*, y^*) = (x^*, y^*)$ if and only if
$\beta_k(x^*, y^*) = b^k$. -/
theorem doubledFixedPointOp_eq_self_iff {M W : ℕ}
    {β : Fin W → EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M)}
    {b : Fin W → EuclideanSpace ℝ (Fin M)} {k : Fin W}
    {xStar yStar : EuclideanSpace ℝ (Fin M)} :
    doubledFixedPointOp β b k (xStar, yStar) = (xStar, yStar) ↔ β k (xStar, yStar) = b k := by
  rw [doubledFixedPointOp_def, fixedPointShiftOp_eq_self_iff, ← eq_iff_doubledOp_eq]

/-- Membership of $(x^*, y^*)$ in $\mathrm{Fix}(T_k)$ is equivalent to the $k$-th equation
$\beta_k(x^*, y^*) = b^k$. -/
@[grind =]
theorem mem_fixedPoints_doubledFixedPointOp_iff {M W : ℕ}
    {β : Fin W → EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M)}
    {b : Fin W → EuclideanSpace ℝ (Fin M)} {k : Fin W}
    {xStar yStar : EuclideanSpace ℝ (Fin M)} :
    (xStar, yStar) ∈ Function.fixedPoints (doubledFixedPointOp β b k) ↔
      β k (xStar, yStar) = b k := by
  rw [doubledFixedPointOp_def, mem_fixedPoints_fixedPointShiftOp_iff, ← eq_iff_doubledOp_eq]

/-- Common fixed-point reformulation of the coupled nonlinear system: $(x^*, y^*)$ solves
$\beta_k(x^*, y^*) = b^k$ for all $k \in \mathrm{Fin}\,W$ if and only if $(x^*, y^*)$ belongs to
$\bigcap_k \mathrm{Fix}(T_k)$. -/
theorem isNonlinearSystemSol_iff_mem_iInter_fixedPoints {M W : ℕ}
    {β : Fin W → EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M)}
    {b : Fin W → EuclideanSpace ℝ (Fin M)}
    {xStar yStar : EuclideanSpace ℝ (Fin M)} :
    IsNonlinearSystemSol β b xStar yStar ↔
      (xStar, yStar) ∈ ⋂ k, Function.fixedPoints (doubledFixedPointOp β b k) := by
  simp only [isNonlinearSystemSol_iff, Set.mem_iInter, mem_fixedPoints_doubledFixedPointOp_iff]

end DoubledOperators

/-! ### Cyclic Sequential Algorithm (CSA) and Alternating Common Fixed Points Algorithm -/

section CyclicSequentialAlgorithm

/-- Zero-indexed cyclic control sequence $i(\ell) = \ell \bmod W \in \mathrm{Fin}\,W$ for a
nonempty finite family of $W$ operators. -/
def cyclicIndex (W : ℕ) [NeZero W] (ℓ : ℕ) : Fin W :=
  ⟨ℓ % W, Nat.mod_lt ℓ (NeZero.pos W)⟩

/-- Definitional equality for `cyclicIndex`. -/
theorem cyclicIndex_def (W : ℕ) [NeZero W] (ℓ : ℕ) :
    cyclicIndex W ℓ = ⟨ℓ % W, Nat.mod_lt ℓ (NeZero.pos W)⟩ := rfl

/-- Underlying natural-number value of `cyclicIndex W ℓ`. -/
@[simp, grind =]
theorem val_cyclicIndex (W : ℕ) [NeZero W] (ℓ : ℕ) : (cyclicIndex W ℓ : ℕ) = ℓ % W := rfl

/-- Periodicity of `cyclicIndex` with period $W$. -/
@[simp, grind =]
theorem cyclicIndex_add_right (W : ℕ) [NeZero W] (ℓ : ℕ) :
    cyclicIndex W (ℓ + W) = cyclicIndex W ℓ := by
  ext
  simp only [val_cyclicIndex, Nat.add_mod_right]

/-- Single update step $x \mapsto x + \lambda_\ell (T_{i(\ell)}(x) - x)$ of the Cyclic Sequential
Algorithm (CSA) at iteration $\ell$ on a real module $E$. -/
def csaStep {E : Type*} [AddCommGroup E] [Module ℝ E] {W : ℕ} [NeZero W]
    (T : Fin W → E → E) (lam : ℕ → ℝ) (ℓ : ℕ) (x : E) : E :=
  x + lam ℓ • (T (cyclicIndex W ℓ) x - x)

/-- Function-level definitional equality for `csaStep`. -/
theorem csaStep_def {E : Type*} [AddCommGroup E] [Module ℝ E] {W : ℕ} [NeZero W]
    (T : Fin W → E → E) (lam : ℕ → ℝ) (ℓ : ℕ) :
    csaStep T lam ℓ = fun x ↦ x + lam ℓ • (T (cyclicIndex W ℓ) x - x) := rfl

/-- Pointwise evaluation of `csaStep`. -/
@[simp, grind =]
theorem csaStep_apply {E : Type*} [AddCommGroup E] [Module ℝ E] {W : ℕ} [NeZero W]
    (T : Fin W → E → E) (lam : ℕ → ℝ) (ℓ : ℕ) (x : E) :
    csaStep T lam ℓ x = x + lam ℓ • (T (cyclicIndex W ℓ) x - x) := rfl

/-- Trajectory of the Cyclic Sequential Algorithm (CSA) starting at $x_0 \in E$ and applying
`csaStep T lam ℓ` at step $\ell$. -/
def csaIter {E : Type*} [AddCommGroup E] [Module ℝ E] {W : ℕ} [NeZero W]
    (T : Fin W → E → E) (lam : ℕ → ℝ) (x₀ : E) (ℓ : ℕ) : E :=
  Nat.rec x₀ (fun k x ↦ csaStep T lam k x) ℓ

/-- Recursor definitional equality for `csaIter`. -/
theorem csaIter_def {E : Type*} [AddCommGroup E] [Module ℝ E] {W : ℕ} [NeZero W]
    (T : Fin W → E → E) (lam : ℕ → ℝ) (x₀ : E) :
    csaIter T lam x₀ = Nat.rec x₀ (fun k x ↦ csaStep T lam k x) := rfl

/-- Initial iterate of `csaIter` at $\ell = 0$. -/
@[simp, grind =]
theorem csaIter_zero {E : Type*} [AddCommGroup E] [Module ℝ E] {W : ℕ} [NeZero W]
    (T : Fin W → E → E) (lam : ℕ → ℝ) (x₀ : E) : csaIter T lam x₀ 0 = x₀ := rfl

/-- Successor recurrence for `csaIter` at $\ell + 1$. -/
@[simp, grind =]
theorem csaIter_succ {E : Type*} [AddCommGroup E] [Module ℝ E] {W : ℕ} [NeZero W]
    (T : Fin W → E → E) (lam : ℕ → ℝ) (x₀ : E) (ℓ : ℕ) :
    csaIter T lam x₀ (ℓ + 1) = csaStep T lam ℓ (csaIter T lam x₀ ℓ) := rfl

/-- A fixed point of the active operator $T_{i(\ell)}$ is left unchanged by `csaStep` at step
$\ell$. -/
theorem csaStep_eq_self_of_mem_fixedPoints {E : Type*} [AddCommGroup E] [Module ℝ E]
    {W : ℕ} [NeZero W] (T : Fin W → E → E) (lam : ℕ → ℝ) (ℓ : ℕ) {x : E}
    (hx : x ∈ Function.fixedPoints (T (cyclicIndex W ℓ))) :
    csaStep T lam ℓ x = x := by
  rw [csaStep_apply, Function.mem_fixedPoints_iff.mp hx, sub_self, smul_zero, add_zero]

/-- Any common fixed point $x_0 \in \bigcap_k \mathrm{Fix}(T_k)$ is stationary under all CSA
iterations `csaIter T lam x₀ ℓ`. -/
theorem csaIter_eq_self_of_mem_iInter_fixedPoints {E : Type*} [AddCommGroup E] [Module ℝ E]
    {W : ℕ} [NeZero W] (T : Fin W → E → E) (lam : ℕ → ℝ) {x₀ : E}
    (hx₀ : x₀ ∈ ⋂ k, Function.fixedPoints (T k)) (ℓ : ℕ) :
    csaIter T lam x₀ ℓ = x₀ := by
  induction ℓ with
  | zero => exact csaIter_zero T lam x₀
  | succ k ih =>
    rw [csaIter_succ, ih]
    exact csaStep_eq_self_of_mem_fixedPoints T lam k (Set.mem_iInter.mp hx₀ (cyclicIndex W k))

/-- Single update step of the Alternating Common Fixed Points Algorithm on
$\mathbb{R}^M \times \mathbb{R}^M$:
$(x, y) \mapsto (x + \lambda_\ell (b^{i(\ell)} - \beta_{i(\ell)}(x, y)),\,
y + \lambda_\ell (b^{i(\ell)} - \beta_{i(\ell)}(x, y)))$. -/
noncomputable def altCommonFixedPointStep {M W : ℕ} [NeZero W]
    (β : Fin W → EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (b : Fin W → EuclideanSpace ℝ (Fin M)) (lam : ℕ → ℝ) (ℓ : ℕ)
    (z : EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M)) :
    EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M) :=
  (z.1 + lam ℓ • (b (cyclicIndex W ℓ) - β (cyclicIndex W ℓ) z),
   z.2 + lam ℓ • (b (cyclicIndex W ℓ) - β (cyclicIndex W ℓ) z))

/-- Function-level definitional equality for `altCommonFixedPointStep`. -/
theorem altCommonFixedPointStep_def {M W : ℕ} [NeZero W]
    (β : Fin W → EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (b : Fin W → EuclideanSpace ℝ (Fin M)) (lam : ℕ → ℝ) (ℓ : ℕ) :
    altCommonFixedPointStep β b lam ℓ = fun z ↦
      (z.1 + lam ℓ • (b (cyclicIndex W ℓ) - β (cyclicIndex W ℓ) z),
       z.2 + lam ℓ • (b (cyclicIndex W ℓ) - β (cyclicIndex W ℓ) z)) :=
  rfl

/-- Pointwise evaluation of `altCommonFixedPointStep`. -/
@[simp, grind =]
theorem altCommonFixedPointStep_apply {M W : ℕ} [NeZero W]
    (β : Fin W → EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (b : Fin W → EuclideanSpace ℝ (Fin M)) (lam : ℕ → ℝ) (ℓ : ℕ)
    (z : EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M)) :
    altCommonFixedPointStep β b lam ℓ z =
      (z.1 + lam ℓ • (b (cyclicIndex W ℓ) - β (cyclicIndex W ℓ) z),
       z.2 + lam ℓ • (b (cyclicIndex W ℓ) - β (cyclicIndex W ℓ) z)) :=
  rfl

/-- Product-vector expression for `altCommonFixedPointStep`:
$z^{\ell+1} = z^\ell + \lambda_\ell ((b^{i(\ell)}, b^{i(\ell)}) -
(\beta_{i(\ell)}(z^\ell), \beta_{i(\ell)}(z^\ell)))$. -/
theorem altCommonFixedPointStep_eq_add_smul_sub {M W : ℕ} [NeZero W]
    (β : Fin W → EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (b : Fin W → EuclideanSpace ℝ (Fin M)) (lam : ℕ → ℝ) (ℓ : ℕ)
    (z : EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M)) :
    altCommonFixedPointStep β b lam ℓ z =
      z + lam ℓ • ((b (cyclicIndex W ℓ), b (cyclicIndex W ℓ)) -
        (β (cyclicIndex W ℓ) z, β (cyclicIndex W ℓ) z)) :=
  rfl

/-- Trajectory of the Alternating Common Fixed Points Algorithm starting at
$z_0 \in \mathbb{R}^M \times \mathbb{R}^M$ and applying `altCommonFixedPointStep β b lam ℓ` at step
$\ell$. -/
noncomputable def altCommonFixedPointIter {M W : ℕ} [NeZero W]
    (β : Fin W → EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (b : Fin W → EuclideanSpace ℝ (Fin M)) (lam : ℕ → ℝ)
    (z₀ : EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M)) (ℓ : ℕ) :
    EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M) :=
  Nat.rec z₀ (fun k z ↦ altCommonFixedPointStep β b lam k z) ℓ

/-- Recursor definitional equality for `altCommonFixedPointIter`. -/
theorem altCommonFixedPointIter_def {M W : ℕ} [NeZero W]
    (β : Fin W → EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (b : Fin W → EuclideanSpace ℝ (Fin M)) (lam : ℕ → ℝ)
    (z₀ : EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M)) :
    altCommonFixedPointIter β b lam z₀ =
      Nat.rec z₀ (fun k z ↦ altCommonFixedPointStep β b lam k z) :=
  rfl

/-- Initial iterate of `altCommonFixedPointIter` at $\ell = 0$. -/
@[simp, grind =]
theorem altCommonFixedPointIter_zero {M W : ℕ} [NeZero W]
    (β : Fin W → EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (b : Fin W → EuclideanSpace ℝ (Fin M)) (lam : ℕ → ℝ)
    (z₀ : EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M)) :
    altCommonFixedPointIter β b lam z₀ 0 = z₀ :=
  rfl

/-- Successor recurrence for `altCommonFixedPointIter` at $\ell + 1$. -/
@[simp, grind =]
theorem altCommonFixedPointIter_succ {M W : ℕ} [NeZero W]
    (β : Fin W → EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (b : Fin W → EuclideanSpace ℝ (Fin M)) (lam : ℕ → ℝ)
    (z₀ : EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M)) (ℓ : ℕ) :
    altCommonFixedPointIter β b lam z₀ (ℓ + 1) =
      altCommonFixedPointStep β b lam ℓ (altCommonFixedPointIter β b lam z₀ ℓ) :=
  rfl

/-- Specialization identity: `altCommonFixedPointStep` coincides with the CSA update step `csaStep`
applied to the doubled fixed-point operators `doubledFixedPointOp β b`. -/
theorem altCommonFixedPointStep_eq_csaStep {M W : ℕ} [NeZero W]
    (β : Fin W → EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (b : Fin W → EuclideanSpace ℝ (Fin M)) (lam : ℕ → ℝ) (ℓ : ℕ)
    (z : EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M)) :
    altCommonFixedPointStep β b lam ℓ z =
      csaStep (doubledFixedPointOp β b) lam ℓ z := by
  refine Prod.ext ?_ ?_
  · simp only [altCommonFixedPointStep_apply, csaStep_apply, doubledFixedPointOp_apply,
      doubledOp_apply, Prod.fst_add, Prod.fst_sub, Prod.smul_fst]
    apply congrArg (z.1 + ·)
    apply congrArg (lam ℓ • ·)
    abel
  · simp only [altCommonFixedPointStep_apply, csaStep_apply, doubledFixedPointOp_apply,
      doubledOp_apply, Prod.snd_add, Prod.snd_sub, Prod.smul_snd]
    apply congrArg (z.2 + ·)
    apply congrArg (lam ℓ • ·)
    abel

/-- Trajectory equivalence: `altCommonFixedPointIter` coincides at every iteration $\ell$ with the
CSA trajectory `csaIter` driven by `doubledFixedPointOp β b`. -/
theorem altCommonFixedPointIter_eq_csaIter {M W : ℕ} [NeZero W]
    (β : Fin W → EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (b : Fin W → EuclideanSpace ℝ (Fin M)) (lam : ℕ → ℝ)
    (z₀ : EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M)) (ℓ : ℕ) :
    altCommonFixedPointIter β b lam z₀ ℓ =
      csaIter (doubledFixedPointOp β b) lam z₀ ℓ := by
  induction ℓ with
  | zero => rfl
  | succ k ih =>
    rw [altCommonFixedPointIter_succ, csaIter_succ, ih, altCommonFixedPointStep_eq_csaStep]

/-- Any solution $(x^*, y^*)$ of the coupled nonlinear system is a fixed point of
`altCommonFixedPointStep` for every step $\ell$ and relaxation schedule $\lambda$. -/
theorem altCommonFixedPointStep_eq_self_of_isNonlinearSystemSol {M W : ℕ} [NeZero W]
    {β : Fin W → EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M)}
    {b : Fin W → EuclideanSpace ℝ (Fin M)} (lam : ℕ → ℝ) (ℓ : ℕ)
    {xStar yStar : EuclideanSpace ℝ (Fin M)}
    (hsol : IsNonlinearSystemSol β b xStar yStar) :
    altCommonFixedPointStep β b lam ℓ (xStar, yStar) = (xStar, yStar) := by
  rw [altCommonFixedPointStep_eq_csaStep]
  exact csaStep_eq_self_of_mem_fixedPoints (doubledFixedPointOp β b) lam ℓ
    (mem_fixedPoints_doubledFixedPointOp_iff.mpr (isNonlinearSystemSol_iff.mp hsol _))

/-- Any solution $(x^*, y^*)$ of the coupled nonlinear system is stationary under all iterations of
`altCommonFixedPointIter`. -/
theorem altCommonFixedPointIter_eq_self_of_isNonlinearSystemSol {M W : ℕ} [NeZero W]
    {β : Fin W → EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M)}
    {b : Fin W → EuclideanSpace ℝ (Fin M)} (lam : ℕ → ℝ)
    {xStar yStar : EuclideanSpace ℝ (Fin M)}
    (hsol : IsNonlinearSystemSol β b xStar yStar) (ℓ : ℕ) :
    altCommonFixedPointIter β b lam (xStar, yStar) ℓ = (xStar, yStar) := by
  rw [altCommonFixedPointIter_eq_csaIter]
  exact csaIter_eq_self_of_mem_iInter_fixedPoints (doubledFixedPointOp β b) lam
    (isNonlinearSystemSol_iff_mem_iInter_fixedPoints.mp hsol) ℓ

/-- Because both block coordinates of `altCommonFixedPointStep` apply the same increment
$\lambda_\ell (b^{i(\ell)} - \beta_{i(\ell)}(z))$, the block-coordinate difference $z_1 - z_2$ is
invariant across a single step. -/
theorem fst_sub_snd_altCommonFixedPointStep {M W : ℕ} [NeZero W]
    (β : Fin W → EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (b : Fin W → EuclideanSpace ℝ (Fin M)) (lam : ℕ → ℝ) (ℓ : ℕ)
    (z : EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M)) :
    (altCommonFixedPointStep β b lam ℓ z).1 - (altCommonFixedPointStep β b lam ℓ z).2 =
      z.1 - z.2 := by
  simp only [altCommonFixedPointStep_apply]
  abel

/-- Invariance of the block-coordinate difference along the entire Alternating Common Fixed Points
trajectory: $x^\ell - y^\ell = x^0 - y^0$ for every $\ell \in \mathbb{N}$. -/
theorem fst_sub_snd_altCommonFixedPointIter {M W : ℕ} [NeZero W]
    (β : Fin W → EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (b : Fin W → EuclideanSpace ℝ (Fin M)) (lam : ℕ → ℝ)
    (z₀ : EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M)) (ℓ : ℕ) :
    (altCommonFixedPointIter β b lam z₀ ℓ).1 - (altCommonFixedPointIter β b lam z₀ ℓ).2 =
      z₀.1 - z₀.2 := by
  induction ℓ with
  | zero => rfl
  | succ k ih =>
    rw [altCommonFixedPointIter_succ, fst_sub_snd_altCommonFixedPointStep, ih]

/-- Structural obstruction to reaching solutions with mismatched coordinate difference: if
$z_0.1 - z_0.2 \ne x^* - y^*$, then no iterate of `altCommonFixedPointIter` starting at $z_0$ can
equal $(x^*, y^*)$. -/
theorem ne_of_fst_sub_snd_ne_altCommonFixedPointIter {M W : ℕ} [NeZero W]
    (β : Fin W → EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (b : Fin W → EuclideanSpace ℝ (Fin M)) (lam : ℕ → ℝ)
    {z₀ : EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M)}
    {xStar yStar : EuclideanSpace ℝ (Fin M)}
    (hdiff : z₀.1 - z₀.2 ≠ xStar - yStar) (ℓ : ℕ) :
    altCommonFixedPointIter β b lam z₀ ℓ ≠ (xStar, yStar) := by
  intro heq
  apply hdiff
  have hinv := fst_sub_snd_altCommonFixedPointIter β b lam z₀ ℓ
  rw [heq] at hinv
  exact hinv.symm

end CyclicSequentialAlgorithm

/-! ### Directed Operators ("Cutters") and CSA Fejér Monotonicity -/

section Cutters

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- An operator $T : H \to H$ on a real inner product space is a *cutter* (also called a *directed
operator*) if $\|x - T(x)\|^2 \le \langle x - T(x), x - q \rangle$ for all $x \in H$ and every
fixed point $q \in \mathrm{Fix}(T)$. -/
def IsCutter (T : H → H) : Prop :=
  ∀ x, ∀ q ∈ Function.fixedPoints T, ‖x - T x‖ ^ 2 ≤ inner ℝ (x - T x) (x - q)

/-- Definitional equality for `IsCutter`. -/
theorem isCutter_def (T : H → H) :
    IsCutter T =
      (∀ x, ∀ q ∈ Function.fixedPoints T, ‖x - T x‖ ^ 2 ≤ inner ℝ (x - T x) (x - q)) :=
  rfl

/-- Inner-product characterization of `IsCutter`. -/
@[simp, grind =]
theorem isCutter_iff {T : H → H} :
    IsCutter T ↔
      ∀ x, ∀ q ∈ Function.fixedPoints T, ‖x - T x‖ ^ 2 ≤ inner ℝ (x - T x) (x - q) :=
  Iff.rfl

/-- On a real inner product space, an operator $T$ is a cutter if and only if $T$ is $1$-strongly
quasi-nonexpansive: $\|T(x) - q\|^2 + \|x - T(x)\|^2 \le \|x - q\|^2$ for all $x \in H$ and
$q \in \mathrm{Fix}(T)$. -/
theorem isCutter_iff_isStronglyQuasiNonexpansive_one {T : H → H} :
    IsCutter T ↔ MonotoneOperator.IsStronglyQuasiNonexpansive 1 T := by
  simp only [isCutter_iff, MonotoneOperator.isStronglyQuasiNonexpansive_iff, one_mul]
  refine forall_congr' fun x ↦ forall₂_congr fun q _ ↦ ?_
  have hsub : T x - q = (x - q) - (x - T x) := by abel
  have hnorm : ‖T x - q‖ ^ 2 = ‖x - q‖ ^ 2 - 2 * inner ℝ (x - T x) (x - q) + ‖x - T x‖ ^ 2 := by
    rw [hsub, norm_sub_sq_real, real_inner_comm]
  constructor <;> intro h <;> linarith

/-- Every firmly nonexpansive operator on a real inner product space is a cutter. -/
theorem IsFirmlyNonexpansive.isCutter {T : H → H} (hT : IsFirmlyNonexpansive T) :
    IsCutter T :=
  isCutter_iff_isStronglyQuasiNonexpansive_one.mpr hT.isStronglyQuasiNonexpansive_one

/-- One-step squared-norm contraction for `csaStep` when the active operator $T_{i(\ell)}$ is a
cutter and $\lambda_\ell \ge 0$: for every $q \in \mathrm{Fix}(T_{i(\ell)})$,
$\|\mathrm{csaStep}(x) - q\|^2 + \lambda_\ell (2 - \lambda_\ell) \|x - T_{i(\ell)}(x)\|^2 \le
\|x - q\|^2$. -/
theorem norm_csaStep_sub_sq_le_of_isCutter {W : ℕ} [NeZero W]
    {T : Fin W → H → H} {lam : ℕ → ℝ} {ℓ : ℕ}
    (hT : IsCutter (T (cyclicIndex W ℓ))) (hlam : 0 ≤ lam ℓ) (x : H)
    {q : H} (hq : q ∈ Function.fixedPoints (T (cyclicIndex W ℓ))) :
    ‖csaStep T lam ℓ x - q‖ ^ 2 +
        lam ℓ * (2 - lam ℓ) * ‖x - T (cyclicIndex W ℓ) x‖ ^ 2 ≤
      ‖x - q‖ ^ 2 := by
  have hsub : csaStep T lam ℓ x - q =
      (1 - lam ℓ) • (x - q) + lam ℓ • (T (cyclicIndex W ℓ) x - q) := by
    rw [csaStep_apply]
    simp only [sub_smul, one_smul, smul_sub]
    abel
  have hdiff : (x - q) - (T (cyclicIndex W ℓ) x - q) = x - T (cyclicIndex W ℓ) x := by abel
  have hsqne := MonotoneOperator.isStronglyQuasiNonexpansive_iff.mp
    (isCutter_iff_isStronglyQuasiNonexpansive_one.mp hT) x q hq
  have hmul : lam ℓ * (‖T (cyclicIndex W ℓ) x - q‖ ^ 2 + 1 * ‖x - T (cyclicIndex W ℓ) x‖ ^ 2) ≤
      lam ℓ * ‖x - q‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hsqne hlam
  rw [hsub, norm_one_sub_smul_add_smul_sq, hdiff]
  linarith

/-- Fejér monotonicity of CSA iterations `csaIter T lam x₀` toward the common fixed-point set
$\bigcap_k \mathrm{Fix}(T_k)$ whenever every $T_k$ is a cutter and the relaxation parameters satisfy
$\lambda_\ell \in [0, 2]$. -/
theorem isFejerMonotone_csaIter_of_isCutter {W : ℕ} [NeZero W]
    {T : Fin W → H → H} {lam : ℕ → ℝ} (x₀ : H)
    (hT : ∀ k, IsCutter (T k)) (hlam : ∀ ℓ, lam ℓ ∈ Set.Icc 0 2) :
    Metric.IsFejerMonotone (⋂ k, Function.fixedPoints (T k)) (csaIter T lam x₀) := by
  rw [Metric.isFejerMonotone_iff]
  intro q hq ℓ
  rw [dist_eq_norm, dist_eq_norm, csaIter_succ]
  have hstep := norm_csaStep_sub_sq_le_of_isCutter (hT (cyclicIndex W ℓ)) (hlam ℓ).1
    (csaIter T lam x₀ ℓ) (Set.mem_iInter.mp hq (cyclicIndex W ℓ))
  have hwt : 0 ≤ lam ℓ * (2 - lam ℓ) :=
    mul_nonneg (hlam ℓ).1 (by linarith [(hlam ℓ).2])
  have hsq : ‖csaStep T lam ℓ (csaIter T lam x₀ ℓ) - q‖ ^ 2 ≤ ‖csaIter T lam x₀ ℓ - q‖ ^ 2 := by
    linarith [mul_nonneg hwt
      (sq_nonneg ‖csaIter T lam x₀ ℓ - T (cyclicIndex W ℓ) (csaIter T lam x₀ ℓ)‖)]
  have habs := sq_le_sq.mp hsq
  rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at habs

end Cutters

/-! ### Diagonal Subspace Projection Witness on $\mathbb{R}^M \times \mathbb{R}^M$ -/

section DiagonalSubspaceProjection

/-- Orthogonal projection onto the diagonal subspace
$\{(x, y) \in \mathbb{R}^M \times \mathbb{R}^M \mid x = y\}$ of the $L^2$-product Hilbert space
`WithLp 2 (EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M))`, sending $(x, y)$ to
$(\tfrac{1}{2}(x + y), \tfrac{1}{2}(x + y))$. -/
noncomputable def diagSubspaceProj {M : ℕ}
    (z : WithLp 2 (EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M))) :
    WithLp 2 (EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M)) :=
  (WithLp.equiv 2 _).symm ((1 / 2 : ℝ) • (z.ofLp.1 + z.ofLp.2),
    (1 / 2 : ℝ) • (z.ofLp.1 + z.ofLp.2))

/-- Definitional equality for `diagSubspaceProj`. -/
theorem diagSubspaceProj_def {M : ℕ}
    (z : WithLp 2 (EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M))) :
    diagSubspaceProj z =
      (WithLp.equiv 2 _).symm ((1 / 2 : ℝ) • (z.ofLp.1 + z.ofLp.2),
        (1 / 2 : ℝ) • (z.ofLp.1 + z.ofLp.2)) :=
  rfl

/-- Underlying pair representation of `diagSubspaceProj z`. -/
@[simp, grind =]
theorem ofLp_diagSubspaceProj {M : ℕ}
    (z : WithLp 2 (EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M))) :
    (diagSubspaceProj z).ofLp =
      ((1 / 2 : ℝ) • (z.ofLp.1 + z.ofLp.2), (1 / 2 : ℝ) • (z.ofLp.1 + z.ofLp.2)) :=
  rfl

/-- First block coordinate of `diagSubspaceProj z`. -/
@[simp, grind =]
theorem fst_diagSubspaceProj {M : ℕ}
    (z : WithLp 2 (EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M))) :
    (diagSubspaceProj z).fst = (1 / 2 : ℝ) • (z.ofLp.1 + z.ofLp.2) :=
  rfl

/-- Second block coordinate of `diagSubspaceProj z`. -/
@[simp, grind =]
theorem snd_diagSubspaceProj {M : ℕ}
    (z : WithLp 2 (EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M))) :
    (diagSubspaceProj z).snd = (1 / 2 : ℝ) • (z.ofLp.1 + z.ofLp.2) :=
  rfl

/-- Pointwise fixed-point characterization of `diagSubspaceProj`: $z$ is fixed by
`diagSubspaceProj` if and only if its two block coordinates coincide. -/
@[grind =]
theorem mem_fixedPoints_diagSubspaceProj_iff {M : ℕ}
    {z : WithLp 2 (EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M))} :
    z ∈ Function.fixedPoints diagSubspaceProj ↔ z.ofLp.1 = z.ofLp.2 := by
  rw [Function.mem_fixedPoints_iff, WithLp.ext_iff, ofLp_diagSubspaceProj, Prod.ext_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact h1.symm.trans h2
  · intro h
    have havg : (1 / 2 : ℝ) • (z.ofLp.2 + z.ofLp.2) = z.ofLp.2 := by
      rw [← two_smul ℝ z.ofLp.2, smul_smul]
      norm_num
    rw [h]
    exact ⟨havg, havg⟩

/-- The fixed-point set of `diagSubspaceProj` is the diagonal subspace
$\{z \mid z_1 = z_2\}$. -/
theorem fixedPoints_diagSubspaceProj {M : ℕ} :
    Function.fixedPoints (diagSubspaceProj (M := M)) = {z | z.ofLp.1 = z.ofLp.2} := by
  ext z
  exact mem_fixedPoints_diagSubspaceProj_iff

/-- Idempotence of `diagSubspaceProj`: projecting twice equals projecting once. -/
@[simp, grind =]
theorem diagSubspaceProj_idem {M : ℕ}
    (z : WithLp 2 (EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M))) :
    diagSubspaceProj (diagSubspaceProj z) = diagSubspaceProj z :=
  Function.mem_fixedPoints_iff.mp (mem_fixedPoints_diagSubspaceProj_iff.mpr rfl)

/-- Orthogonal projection `diagSubspaceProj` onto the diagonal subspace is firmly nonexpansive. -/
theorem isFirmlyNonexpansive_diagSubspaceProj {M : ℕ} :
    IsFirmlyNonexpansive (diagSubspaceProj (M := M)) := by
  rw [isFirmlyNonexpansive_iff]
  intro z w
  set u₁ : EuclideanSpace ℝ (Fin M) := z.ofLp.1 - w.ofLp.1
  set u₂ : EuclideanSpace ℝ (Fin M) := z.ofLp.2 - w.ofLp.2
  have hpfst : (diagSubspaceProj z - diagSubspaceProj w).fst = (1 / 2 : ℝ) • (u₁ + u₂) := by
    simp only [WithLp.sub_fst, fst_diagSubspaceProj, ← smul_sub, u₁, u₂]
    apply congrArg ((1 / 2 : ℝ) • ·)
    abel
  have hpsnd : (diagSubspaceProj z - diagSubspaceProj w).snd = (1 / 2 : ℝ) • (u₁ + u₂) := by
    simp only [WithLp.sub_snd, snd_diagSubspaceProj, ← smul_sub, u₁, u₂]
    apply congrArg ((1 / 2 : ℝ) • ·)
    abel
  have hrfst : ((z - diagSubspaceProj z) - (w - diagSubspaceProj w)).fst =
      (1 / 2 : ℝ) • (u₁ - u₂) := by
    have htwo : u₁ = (1 / 2 : ℝ) • (u₁ + u₁) := by
      rw [← two_smul ℝ u₁, smul_smul]
      norm_num
    calc ((z - diagSubspaceProj z) - (w - diagSubspaceProj w)).fst
        = u₁ - (1 / 2 : ℝ) • (u₁ + u₂) := by
          change (z.ofLp.1 - (1 / 2 : ℝ) • (z.ofLp.1 + z.ofLp.2)) -
              (w.ofLp.1 - (1 / 2 : ℝ) • (w.ofLp.1 + w.ofLp.2)) =
            u₁ - (1 / 2 : ℝ) • (u₁ + u₂)
          simp only [smul_add, smul_sub, u₁, u₂]
          abel
      _ = (1 / 2 : ℝ) • (u₁ + u₁) - (1 / 2 : ℝ) • (u₁ + u₂) := by nth_rw 1 [htwo]
      _ = (1 / 2 : ℝ) • (u₁ - u₂) := by
          rw [← smul_sub]
          apply congrArg ((1 / 2 : ℝ) • ·)
          abel
  have hrsnd : ((z - diagSubspaceProj z) - (w - diagSubspaceProj w)).snd =
      -((1 / 2 : ℝ) • (u₁ - u₂)) := by
    have htwo : u₂ = (1 / 2 : ℝ) • (u₂ + u₂) := by
      rw [← two_smul ℝ u₂, smul_smul]
      norm_num
    calc ((z - diagSubspaceProj z) - (w - diagSubspaceProj w)).snd
        = u₂ - (1 / 2 : ℝ) • (u₁ + u₂) := by
          change (z.ofLp.2 - (1 / 2 : ℝ) • (z.ofLp.1 + z.ofLp.2)) -
              (w.ofLp.2 - (1 / 2 : ℝ) • (w.ofLp.1 + w.ofLp.2)) =
            u₂ - (1 / 2 : ℝ) • (u₁ + u₂)
          simp only [smul_add, smul_sub, u₁, u₂]
          abel
      _ = (1 / 2 : ℝ) • (u₂ + u₂) - (1 / 2 : ℝ) • (u₁ + u₂) := by nth_rw 1 [htwo]
      _ = -((1 / 2 : ℝ) • (u₁ - u₂)) := by
          rw [← smul_sub, ← smul_neg]
          apply congrArg ((1 / 2 : ℝ) • ·)
          abel
  rw [WithLp.prod_norm_sq_eq_of_L2 (diagSubspaceProj z - diagSubspaceProj w),
    WithLp.prod_norm_sq_eq_of_L2 ((z - diagSubspaceProj z) - (w - diagSubspaceProj w)),
    WithLp.prod_norm_sq_eq_of_L2 (z - w), hpfst, hpsnd, hrfst, hrsnd, norm_neg]
  have hhalf : ‖(1 / 2 : ℝ)‖ = 1 / 2 := by norm_num
  rw [norm_smul, norm_smul, hhalf]
  have hadd := norm_add_sq_real u₁ u₂
  have hsub := norm_sub_sq_real u₁ u₂
  have hzw1 : (z - w).fst = u₁ := rfl
  have hzw2 : (z - w).snd = u₂ := rfl
  rw [hzw1, hzw2]
  linarith

/-- Orthogonal projection `diagSubspaceProj` onto the diagonal subspace is $1$-strongly
quasi-nonexpansive. -/
theorem isStronglyQuasiNonexpansive_diagSubspaceProj {M : ℕ} :
    MonotoneOperator.IsStronglyQuasiNonexpansive 1 (diagSubspaceProj (M := M)) :=
  isFirmlyNonexpansive_diagSubspaceProj.isStronglyQuasiNonexpansive_one

/-- Orthogonal projection `diagSubspaceProj` onto the diagonal subspace is a cutter (directed
operator). -/
theorem isCutter_diagSubspaceProj {M : ℕ} :
    IsCutter (diagSubspaceProj (M := M)) :=
  IsFirmlyNonexpansive.isCutter isFirmlyNonexpansive_diagSubspaceProj

/-- Orthogonal projection `diagSubspaceProj` onto the diagonal subspace is weakly demiclosed at
zero ($\mathrm{Id} - P_\Delta$ is weakly demiclosed at $0$). -/
theorem isWeaklyDemiclosedAtZero_diagSubspaceProj {M : ℕ} :
    MonotoneOperator.IsWeaklyDemiclosedAtZero (diagSubspaceProj (M := M)) :=
  isFirmlyNonexpansive_diagSubspaceProj.isWeaklyDemiclosedAtZero

/-- Strong (norm) closedness of `diagSubspaceProj - id` at zero: if $z_n \to z^*$ in norm and
$P_\Delta(z_n) - z_n \to 0$, then $z^* \in \mathrm{Fix}(P_\Delta)$. -/
theorem mem_fixedPoints_diagSubspaceProj_of_tendsto_of_tendsto_sub_zero {M : ℕ}
    {z : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M))}
    {zStar : WithLp 2 (EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M))}
    (hz : Tendsto z atTop (𝓝 zStar))
    (hres : Tendsto (fun n ↦ diagSubspaceProj (z n) - z n) atTop (𝓝 0)) :
    zStar ∈ Function.fixedPoints diagSubspaceProj := by
  have hcont : Continuous (diagSubspaceProj (M := M)) :=
    isFirmlyNonexpansive_diagSubspaceProj.lipschitzWith_one.continuous
  have hlim : Tendsto (fun n ↦ diagSubspaceProj (z n) - z n) atTop
      (𝓝 (diagSubspaceProj zStar - zStar)) :=
    (hcont.tendsto zStar).comp hz |>.sub hz
  have heq : diagSubspaceProj zStar - zStar = 0 := tendsto_nhds_unique hlim hres
  exact Function.mem_fixedPoints_iff.mpr (sub_eq_zero.mp heq)

end DiagonalSubspaceProjection

/-! ### Non-Vacuity Witness on $\mathbb{R}^2$ -/

section NonVacuity

/-- Concrete non-vacuity witness on $\mathbb{R}^2$ ($M = 2$, $W = 2$): there exist a non-affine
coupled operator family $\beta : \mathrm{Fin}\,2 \to \mathbb{R}^2 \times \mathbb{R}^2 \to
\mathbb{R}^2$ and right-hand side vectors $b : \mathrm{Fin}\,2 \to \mathbb{R}^2$ admitting a unique
common fixed point $p^* \in \bigcap_k \mathrm{Fix}(T_k)$ (hence a unique solution of
`IsNonlinearSystemSol β b`) with distinct block coordinates $p^*_1 \ne p^*_2$, such that starting
`altCommonFixedPointIter` on the diagonal at $(0, 0)$ never reaches $p^*$ under any relaxation
schedule. -/
theorem exists_nonlinearSystem_cfpp_fin2 :
    ∃ (β : Fin 2 → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (b : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      (∃ z, β 0 ((2 : ℝ) • z) ≠ (2 : ℝ) • β 0 z) ∧
      (∃! p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
        p ∈ ⋂ k, Function.fixedPoints (doubledFixedPointOp β b k)) ∧
      ∀ p ∈ ⋂ k, Function.fixedPoints (doubledFixedPointOp β b k),
        IsNonlinearSystemSol β b p.1 p.2 ∧
        p.1 ≠ p.2 ∧
        ∀ (lam : ℕ → ℝ) (ℓ : ℕ), altCommonFixedPointIter β b lam (0, 0) ℓ ≠ p := by
  let mkVec : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun u v ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![u, v]
  let β : Fin 2 → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun k p ↦
      if k = 0 then mkVec (p.1 0 ^ 3 + p.2 0) (p.1 1 ^ 3 + p.2 1)
      else mkVec (p.1 0 ^ 3 - p.2 0) (p.1 1 ^ 3 - p.2 1)
  let b : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    fun k ↦ if k = 0 then mkVec 2 9 else mkVec 0 7
  let xStar : EuclideanSpace ℝ (Fin 2) := mkVec 1 2
  let yStar : EuclideanSpace ℝ (Fin 2) := mkVec 1 1
  have hsolStar : IsNonlinearSystemSol β b xStar yStar := by
    rw [isNonlinearSystemSol_iff, Fin.forall_fin_two]
    constructor <;>
    · ext j
      fin_cases j <;>
        simp only [β, b, xStar, yStar, mkVec, Fin.isValue, ↓reduceIte, one_ne_zero,
          WithLp.equiv_symm_apply, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one] <;>
        norm_num
  have huniq : ∀ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
      p ∈ ⋂ k, Function.fixedPoints (doubledFixedPointOp β b k) → p = (xStar, yStar) := by
    rintro ⟨x, y⟩ hmem
    have hsol : IsNonlinearSystemSol β b x y :=
      isNonlinearSystemSol_iff_mem_iInter_fixedPoints.mpr hmem
    have hk0 := isNonlinearSystemSol_iff.mp hsol 0
    have hk1 := isNonlinearSystemSol_iff.mp hsol 1
    have h00 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hk0
    have h01 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hk0
    have h10 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hk1
    have h11 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hk1
    simp only [β, b, mkVec, Fin.isValue, ↓reduceIte, one_ne_zero, WithLp.equiv_symm_apply,
      PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      at h00 h01 h10 h11
    have hx0 : x 0 = 1 := by
      have hcube : x 0 ^ 3 - 1 = 0 := by linarith
      have hfac : (x 0 - 1) * ((x 0 + 1 / 2) ^ 2 + 3 / 4) = 0 := by
        calc (x 0 - 1) * ((x 0 + 1 / 2) ^ 2 + 3 / 4) = x 0 ^ 3 - 1 := by ring
          _ = 0 := hcube
      rcases mul_eq_zero.mp hfac with h | h
      · linarith
      · exfalso; nlinarith [sq_nonneg (x 0 + 1 / 2)]
    have hy0 : y 0 = 1 := by linarith [h00, h10]
    have hx1 : x 1 = 2 := by
      have hcube : x 1 ^ 3 - 8 = 0 := by linarith
      have hfac : (x 1 - 2) * ((x 1 + 1) ^ 2 + 3) = 0 := by
        calc (x 1 - 2) * ((x 1 + 1) ^ 2 + 3) = x 1 ^ 3 - 8 := by ring
          _ = 0 := hcube
      rcases mul_eq_zero.mp hfac with h | h
      · linarith
      · exfalso; nlinarith [sq_nonneg (x 1 + 1)]
    have hy1 : y 1 = 1 := by linarith [h01, h11]
    rw [Prod.ext_iff, PiLp.ext_iff, PiLp.ext_iff, Fin.forall_fin_two, Fin.forall_fin_two]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · simpa only [xStar, mkVec, WithLp.equiv_symm_apply, PiLp.toLp_apply,
        Matrix.cons_val_zero] using hx0
    · simpa only [xStar, mkVec, WithLp.equiv_symm_apply, PiLp.toLp_apply,
        Matrix.cons_val_one, Matrix.cons_val_fin_one] using hx1
    · simpa only [yStar, mkVec, WithLp.equiv_symm_apply, PiLp.toLp_apply,
        Matrix.cons_val_zero] using hy0
    · simpa only [yStar, mkVec, WithLp.equiv_symm_apply, PiLp.toLp_apply,
        Matrix.cons_val_one, Matrix.cons_val_fin_one] using hy1
  refine ⟨β, b, ?_, ⟨(xStar, yStar), isNonlinearSystemSol_iff_mem_iInter_fixedPoints.mp hsolStar,
    huniq⟩, ?_⟩
  · refine ⟨(xStar, yStar), ?_⟩
    intro hlin
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hlin
    simp only [β, xStar, yStar, mkVec, ↓reduceIte, Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply,
      smul_eq_mul, WithLp.equiv_symm_apply, PiLp.toLp_apply, Matrix.cons_val_zero] at h0
    norm_num at h0
  · intro p hp
    rw [huniq p hp]
    have hne : xStar ≠ yStar := by
      intro heq
      have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
      simp only [xStar, yStar, mkVec, WithLp.equiv_symm_apply, PiLp.toLp_apply,
        Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
      norm_num at h1
    refine ⟨hsolStar, hne, fun lam ℓ ↦ ?_⟩
    refine ne_of_fst_sub_snd_ne_altCommonFixedPointIter β b lam ?_ ℓ
    rw [sub_self]
    exact fun hzero ↦ hne (sub_eq_zero.mp hzero.symm)

end NonVacuity

end Papers.arxiv_2405_08635
