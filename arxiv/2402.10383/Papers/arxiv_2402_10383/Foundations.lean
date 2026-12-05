module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Colombo, Peter Schlosser,
   "Interpolation between domains of powers of operators in quaternionic Banach spaces",
   arXiv:2402.10383, https://arxiv.org/abs/2402.10383, DOI: https://doi.org/10.1090/proc/17020.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Interpolation.Holmstedt
public import PaperLib.Analysis.Interpolation.Reiteration
public import PaperLib.Analysis.Quaternion.AxialSphere
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.LinearAlgebra.LinearPMap
public import TauCeti.Analysis.Normed.Interpolation.Exponent

import Mathlib.Analysis.Normed.Operator.Banach
import TauCeti.MeasureTheory.Function.LpSeminorm.Count

/-!
# Foundations of Real Interpolation for Right Quaternionic Banach Spaces

This module formalizes the foundational operator-theoretic and interpolation-theoretic framework
for right quaternionic Banach spaces from Section 2 of Colombo and Schlosser, *Interpolation
between domains of powers of operators in quaternionic Banach spaces* (`arXiv:2402.10383v1`),
under standard Lean axioms:

1. **Quaternionic preliminaries and right Banach spaces**: right $\mathbb{H}$-modules (`Module
   ℍᵐᵒᵖ X`, `x <• s`), `‖x <• s‖ = ‖x‖ * ‖s‖`, slices ($\mathbb{S}$, $\mathbb{C}_i$, $[s]$), and
   the operator norm on `X →L[ℍᵐᵒᵖ] Y` (`instNormQuatCLM`).
2. **Unbounded right $\mathbb{H}$-linear operators and closedness**: `X →ₗ.[ℍᵐᵒᵖ] X`, domain-
   preserving real scalar action `realSMulPMap`, graph-norm space `DomainSpace T`, closedness
   `IsClosedQuatOp T`, closed-graph equivalence, and the closed graph theorem.
3. **Quaternionic couples, $K$-functional, $L^p_*(0, \infty)$, and $(X, Y)_{\theta, p}$**:
   `QuatCompatibleCouple X Y Z`, right $\mathbb{H}$-Banach structures on `InterSpace`, `SumSpace`,
   and `InterpSpace θ p`, infimal norm formulas, right homogeneity of $K(t, \cdot)$, and power
   scaling on $L^p_*(0, \infty)$ (`eLpNorm_multHaar_eq_rpow_comp`).
4. **Structural properties of $(X, Y)_{\theta, p}$**: symmetry with equal norms, diagonal
   equivalence $(X, X)_{\theta, p} \simeq X$, trivial-intersection collapse, embedding chain
   $X \cap Y \hookrightarrow (X, Y)_{\theta, p} \hookrightarrow (X, Y)_{\theta, q} \hookrightarrow
   X + Y$, ordered-couple embeddings, and density of $X \cap Y$ for $p < \infty$.
5. **Operator interpolation and intermediate classes $J_\theta, K_\theta$**: exact bound
   `‖T|_{(X,Y)_{θ,p}}‖ ≤ ‖T|_X‖ ^ (1 - θ) * ‖T|_Y‖ ^ θ`, classes `InClassJ` and `InClassK`,
   characterizations via $(X, Y)_{\theta, 1}$ and $(X, Y)_{\theta, \infty}$, and
   $(X, Y)_{\theta, p} \in J_\theta(X, Y) \cap K_\theta(X, Y)$.

## Main declarations

- `Papers.arxiv_2402_10383.instNormedDivisionRingQuatOp`,
  `Papers.arxiv_2402_10383.instNormQuatCLM`, `Papers.arxiv_2402_10383.toRealCLM`,
  `Papers.arxiv_2402_10383.instNormSMulClassQuatOpLp`
- `Papers.arxiv_2402_10383.DomainSpace`, `Papers.arxiv_2402_10383.IsClosedQuatOp`,
  `Papers.arxiv_2402_10383.isClosedQuatOp_iff_isClosed_graph`,
  `Papers.arxiv_2402_10383.exists_clm_of_domain_eq_top_of_isClosedQuatOp`
- `Papers.arxiv_2402_10383.QuatCompatibleCouple` (`InterSpace`, `SumSpace`, `InterpSpace`),
  `Papers.arxiv_2402_10383.eLpNorm_multHaar_eq_rpow_comp`
- `QuatCompatibleCouple.interpSymmEquiv`, `QuatCompatibleCouple.interpReflEquiv`,
  `QuatCompatibleCouple.subsingleton_interpSpace_of_subsingleton_inter`,
  `QuatCompatibleCouple.interpInclusion`, `QuatCompatibleCouple.orderedInclusion`,
  `QuatCompatibleCouple.denseRange_ofInter`
- `QuatCompatibleCouple.interpMap`, `QuatCompatibleCouple.opNorm_interpMap_le`,
  `QuatCompatibleCouple.IsQuatIntermediate`, `QuatCompatibleCouple.InClassJ`,
  `QuatCompatibleCouple.InClassK`,
  `QuatCompatibleCouple.inClassJ_iff_exists_clm_of_interpSpace_one`,
  `QuatCompatibleCouple.inClassK_iff_exists_clm_to_interpSpace_top`,
  `QuatCompatibleCouple.interpSpace_inClassJ_and_inClassK`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2402.10383v1`), Section 2
(`\label{sec_Interpolation_theory_of_quaternionic_Banach_spaces}`, lines 85–259):
- Lines 91–118 ($\mathbb{S}$, $\mathbb{C}_i$, $[s]$): `slicePlane`, `mem_slicePlane_iff`,
  `sAxialSphere_eq_setOf_imaginaryUnitSphere`.
- Definition 2.1 (lines 119–132): `instNormedDivisionRingQuatOp`, `norm_op_smul`,
  `op_smul_op_smul`, `op_smul_add`, `add_op_smul`, `op_smul_one`, `op_smul_coe_real`,
  `toRealCLM`, `instNormQuatCLM`, `le_opNorm`, `opNorm_le_bound`, `opNorm_smul`.
- Definition 2.2 (lines 136–149): `realSMulPMap`, `DomainSpace`, `DomainSpace.norm_def`,
  `IsClosedQuatOp`, `isClosedQuatOp_iff_isClosed_graph`,
  `exists_clm_of_domain_eq_top_of_isClosedQuatOp`.
- Definition 2.3 (lines 151–160): `QuatCompatibleCouple`, `InterSpace`, `SumSpace`,
  `norm_interSpace`, `norm_sumSpace_eq_sInf`.
- Definition 2.4 & Equations (2.1)–(2.3) (lines 162–176): `kFunctional`, `kFunctional_eq_sInf`,
  `kFunctional_op_smul`, `eLpNorm_multHaar_eq_rpow_comp`.
- Definition 2.5 (lines 179–191): `InterpSpace`, `norm_interpSpace_def`, `norm_interpSpace_op_smul`.
- Lemma 2.6 (`\label{lem_Properties_interpolation_spaces}`, lines 193–204): `interpSymmEquiv`,
  `interpReflEquiv`, `subsingleton_interpSpace_of_subsingleton_inter`, `ofInter`,
  `interpInclusion`, `toSum`, `orderedInclusion`, `denseRange_ofInter`.
- Theorem 2.7 (lines 212–217): `interpMap`, `opNorm_interpMap_le`.
- Definition 2.8 (`\label{defi_Intermediate_spaces}`, lines 225–238): `IsQuatIntermediate`,
  `InClassJ`, `InClassK`.
- Proposition 2.9 & line 257 (lines 242–258): `inClassJ_iff_exists_clm_of_interpSpace_one`,
  `inClassK_iff_exists_clm_to_interpSpace_top`, `interpSpace_inClassJ_and_inClassK`.

## Formalization Notes

None.
-/

@[expose] public noncomputable section
open Filter MeasureTheory Set Topology
open scoped Quaternion RightActions ENNReal

namespace Papers.arxiv_2402_10383

/-! ### 1. Quaternionic Preliminaries, Right Banach Spaces, and Bounded Right Linear Maps -/

/-- Normed division ring structure on `ℍᵐᵒᵖ`, governing right scalar multiplication `x <• s`. -/
scoped instance instNormedDivisionRingQuatOp : NormedDivisionRing ℍᵐᵒᵖ where
  dist_eq x y := by exact dist_eq_norm_neg_add x y
  norm_mul a b := by
    rw [← MulOpposite.norm_unop (a * b), MulOpposite.unop_mul, norm_mul, MulOpposite.norm_unop,
      MulOpposite.norm_unop, mul_comm]
/-- For $i \in \mathbb{H}$, the slice plane $\mathbb{C}_i = \{x + i y \mid x, y \in \mathbb{R}\}$
realized as the range of `Quaternion.sliceEmbed i`. -/
def slicePlane (i : ℍ) : Set ℍ := Set.range (Quaternion.sliceEmbed i)
theorem slicePlane_def (i : ℍ) : slicePlane i = Set.range (Quaternion.sliceEmbed i) := rfl
/-- Membership in $\mathbb{C}_i$ in terms of real coordinates $x + i y$. -/
@[simp, grind =] theorem mem_slicePlane_iff {i q : ℍ} :
    q ∈ slicePlane i ↔ ∃ x y : ℝ, (x : ℍ) + i * (y : ℍ) = q := by
  rw [slicePlane_def, Set.mem_range]
  refine ⟨fun ⟨z, hz⟩ ↦ ⟨z.re, z.im, ?_⟩, fun ⟨x, y, hxy⟩ ↦ ⟨⟨x, y⟩, ?_⟩⟩
  · rw [← hz, Quaternion.sliceEmbed_def, ← Quaternion.coe_commutes, Quaternion.coe_mul_eq_smul]
  · rw [Quaternion.sliceEmbed_def, ← hxy, ← Quaternion.coe_commutes, Quaternion.coe_mul_eq_smul]
/-- Slice representation $[s] = \{\mathrm{Re}(s) + i |\mathrm{Im}(s)| \mid i \in \mathbb{S}\}$ of
the axial $2$-sphere over $\mathbb{S}$. -/
theorem sAxialSphere_eq_setOf_imaginaryUnitSphere (s : ℍ) :
    Quaternion.sAxialSphere s =
      {q : ℍ | ∃ i ∈ Quaternion.imaginaryUnitSphere, (s.re : ℍ) + i * (‖s.im‖ : ℍ) = q} := by
  ext q; rw [Quaternion.mem_sAxialSphere_iff_exists_imaginaryUnitSphere, Set.mem_ofPred_eq]
  exact exists_congr fun i ↦ and_congr_right fun _ ↦ by
    rw [Quaternion.sliceEmbed_def, ← Quaternion.coe_commutes, Quaternion.coe_mul_eq_smul]
/-- Associativity `x <• (s * q) = (x <• s) <• q` of right quaternionic scalar multiplication. -/
theorem op_smul_op_smul {X : Type*} [AddCommMonoid X] [Module ℍᵐᵒᵖ X] (x : X) (s q : ℍ) :
    x <• (s * q) = (x <• s) <• q := by
  rw [show x <• (s * q) = MulOpposite.op (s * q) • x from rfl, MulOpposite.op_mul, mul_smul]
/-- Right distributivity `x <• (s + q) = x <• s + x <• q` over quaternion addition. -/
theorem op_smul_add {X : Type*} [AddCommMonoid X] [Module ℍᵐᵒᵖ X] (x : X) (s q : ℍ) :
    x <• (s + q) = x <• s + x <• q := by
  rw [show x <• (s + q) = MulOpposite.op (s + q) • x from rfl, MulOpposite.op_add, add_smul]
/-- Left distributivity `(x + y) <• s = x <• s + y <• s` over vector addition. -/
theorem add_op_smul {X : Type*} [AddCommMonoid X] [Module ℍᵐᵒᵖ X] (x y : X) (s : ℍ) :
    (x + y) <• s = x <• s + y <• s := smul_add (MulOpposite.op s) x y
/-- Unit law `x <• 1 = x` for right quaternionic scalar multiplication. -/
@[scoped grind =] theorem op_smul_one {X : Type*} [AddCommMonoid X] [Module ℍᵐᵒᵖ X] (x : X) :
    x <• (1 : ℍ) = x := one_smul ℍᵐᵒᵖ x
/-- Right multiplication by a coerced real scalar `(r : ℍ)` agrees with `r • x`. -/
@[scoped simp, scoped grind =]
theorem op_smul_coe_real {X : Type*} [AddCommMonoid X] [Module ℝ X] [Module ℍᵐᵒᵖ X]
    [IsScalarTower ℝ ℍᵐᵒᵖ X] (x : X) (r : ℝ) : x <• (r : ℍ) = r • x := by
  have hr : MulOpposite.op (r : ℍ) = r • (1 : ℍᵐᵒᵖ) := by
    rw [← MulOpposite.op_one, ← MulOpposite.op_smul, Algebra.smul_def, mul_one]; rfl
  rw [show x <• (r : ℍ) = MulOpposite.op (r : ℍ) • x from rfl, hr, smul_assoc, one_smul]
/-- Commutativity of the `ℍᵐᵒᵖ`-action and the `ℝ`-action on a right quaternionic module. -/
scoped instance instSMulCommClassQuatOpReal {X : Type*} [AddCommMonoid X] [Module ℝ X]
    [Module ℍᵐᵒᵖ X] [IsScalarTower ℝ ℍᵐᵒᵖ X] : SMulCommClass ℍᵐᵒᵖ ℝ X where
  smul_comm q r x := by
    obtain ⟨s, rfl⟩ := MulOpposite.op_surjective q
    rw [← op_smul_coe_real (x <• s) r, ← op_smul_coe_real x r,
      ← op_smul_op_smul, ← op_smul_op_smul, Quaternion.coe_commutes]
scoped instance instSMulCommClassRealQuatOp {X : Type*} [AddCommMonoid X] [Module ℝ X]
    [Module ℍᵐᵒᵖ X] [IsScalarTower ℝ ℍᵐᵒᵖ X] : SMulCommClass ℝ ℍᵐᵒᵖ X :=
  SMulCommClass.symm ℍᵐᵒᵖ ℝ X
/-- Right norm multiplicativity `‖x <• s‖ = ‖x‖ * ‖s‖` on a right quaternionic normed space. -/
@[scoped simp, scoped grind =]
theorem norm_op_smul {X : Type*} [NormedAddCommGroup X] [Module ℍᵐᵒᵖ X] [NormSMulClass ℍᵐᵒᵖ X]
    (x : X) (s : ℍ) : ‖x <• s‖ = ‖x‖ * ‖s‖ := by
  rw [norm_smul, MulOpposite.norm_op, mul_comm]
/-- Multiplicative right quaternionic norm `‖f <• s‖ = ‖f‖ * ‖s‖` on `ℓ^p` sequence spaces
(`1 ≤ p`). -/
scoped instance instNormSMulClassQuatOpLp {α : Type*} {E : α → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, Module ℍᵐᵒᵖ (E i)] [∀ i, NormSMulClass ℍᵐᵒᵖ (E i)]
    (p : ℝ≥0∞) [hp : Fact (1 ≤ p)] : NormSMulClass ℍᵐᵒᵖ (lp E p) where
  norm_smul _ f := lp.norm_const_smul (zero_lt_one.trans_le hp.out).ne' f
@[scoped grind =]
theorem clm_map_op_smul {X Y : Type*} [AddCommGroup X] [TopologicalSpace X] [Module ℍᵐᵒᵖ X]
    [AddCommGroup Y] [TopologicalSpace Y] [Module ℍᵐᵒᵖ Y]
    (T : X →L[ℍᵐᵒᵖ] Y) (x : X) (s : ℍ) : T (x <• s) = (T x) <• s :=
  T.map_smul (MulOpposite.op s) x
@[scoped grind =]
theorem lm_map_op_smul {X Y : Type*} [AddCommGroup X] [Module ℍᵐᵒᵖ X] [AddCommGroup Y]
    [Module ℍᵐᵒᵖ Y] (T : X →ₗ[ℍᵐᵒᵖ] Y) (x : X) (s : ℍ) :
    T (x <• s) = (T x) <• s := T.map_smul (MulOpposite.op s) x
section MkQuatMaps
variable {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X] [Module ℍᵐᵒᵖ X]
  [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] [Module ℍᵐᵒᵖ Y]
/-- Upgrades an `ℝ`-continuous linear map preserving `<•` to `X →L[ℍᵐᵒᵖ] Y`. -/
def mkQuatCLM (f : X →L[ℝ] Y) (hf : ∀ (x : X) (s : ℍ), f (x <• s) = (f x) <• s) :
    X →L[ℍᵐᵒᵖ] Y where
  toLinearMap := { toFun := f, map_add' := f.map_add, map_smul' q x := by exact hf x q.unop }
  cont := f.cont
@[simp, grind =] theorem mkQuatCLM_apply (f : X →L[ℝ] Y) (hf : ∀ x s, f (x <• s) = (f x) <• s)
    (x : X) : mkQuatCLM f hf x = f x := rfl
/-- Upgrades an `ℝ`-continuous linear equivalence preserving `<•` to `X ≃L[ℍᵐᵒᵖ] Y`. -/
def mkQuatCLE (e : X ≃L[ℝ] Y) (he : ∀ (x : X) (s : ℍ), e (x <• s) = (e x) <• s) :
    X ≃L[ℍᵐᵒᵖ] Y where
  toLinearEquiv :=
    { toFun := e, map_add' := e.map_add, map_smul' q x := by exact he x q.unop
      invFun := e.symm, left_inv := e.left_inv, right_inv := e.right_inv }
  continuous_toFun := e.continuous_toFun
  continuous_invFun := e.continuous_invFun
@[simp, grind =] theorem mkQuatCLE_apply (e : X ≃L[ℝ] Y) (he : ∀ x s, e (x <• s) = (e x) <• s)
    (x : X) : mkQuatCLE e he x = e x := rfl
@[simp, grind =] theorem mkQuatCLE_symm_apply (e : X ≃L[ℝ] Y) (he : ∀ x s, e (x <• s) = (e x) <• s)
    (y : Y) : (mkQuatCLE e he).symm y = e.symm y := rfl
/-- Upgrades an `ℝ`-linear isometric equivalence preserving `<•` to `X ≃ₗᵢ[ℍᵐᵒᵖ] Y`. -/
def mkQuatLIE (e : X ≃ₗᵢ[ℝ] Y) (he : ∀ (x : X) (s : ℍ), e (x <• s) = (e x) <• s) :
    X ≃ₗᵢ[ℍᵐᵒᵖ] Y where
  toLinearEquiv :=
    { toFun := e, map_add' := e.map_add, map_smul' q x := by exact he x q.unop
      invFun := e.symm, left_inv := e.left_inv, right_inv := e.right_inv }
  norm_map' := e.norm_map'
@[simp, grind =] theorem mkQuatLIE_apply (e : X ≃ₗᵢ[ℝ] Y) (he : ∀ x s, e (x <• s) = (e x) <• s)
    (x : X) : mkQuatLIE e he x = e x := rfl
@[simp, grind =] theorem mkQuatLIE_symm_apply (e : X ≃ₗᵢ[ℝ] Y) (he : ∀ x s, e (x <• s) = (e x) <• s)
    (y : Y) : (mkQuatLIE e he).symm y = e.symm y := rfl
end MkQuatMaps
section QuatCLM
variable {X Y W : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [Module ℍᵐᵒᵖ X] [IsScalarTower ℝ ℍᵐᵒᵖ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Module ℍᵐᵒᵖ Y] [IsScalarTower ℝ ℍᵐᵒᵖ Y]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [Module ℍᵐᵒᵖ W] [IsScalarTower ℝ ℍᵐᵒᵖ W]
/-- Scalar restriction from `X →L[ℍᵐᵒᵖ] Y` to `X →L[ℝ] Y`. -/
def toRealCLM : (X →L[ℍᵐᵒᵖ] Y) →ₗ[ℝ] (X →L[ℝ] Y) where
  toFun T := { toLinearMap := T.toLinearMap.restrictScalars ℝ, cont := T.cont }
  map_add' _ _ := rfl; map_smul' _ _ := rfl
@[simp, grind =] theorem toRealCLM_apply (T : X →L[ℍᵐᵒᵖ] Y) (x : X) : toRealCLM T x = T x := rfl
theorem toRealCLM_injective : Function.Injective (toRealCLM (X := X) (Y := Y)) :=
  fun _ _ h ↦ ContinuousLinearMap.ext fun x ↦ DFunLike.congr_fun h x
@[simp, grind =] theorem toRealCLM_mkQuatCLM (f : X →L[ℝ] Y) (hf : ∀ x s, f (x <• s) = (f x) <• s) :
    toRealCLM (mkQuatCLM f hf) = f := by ext x; rfl
/-- Operator norm on `X →L[ℍᵐᵒᵖ] Y`, defined via `‖toRealCLM T‖` without inducing a topological
diamond on `ContinuousLinearMap`. -/
scoped instance instNormQuatCLM : Norm (X →L[ℍᵐᵒᵖ] Y) := ⟨fun T ↦ ‖toRealCLM T‖⟩
theorem norm_quatCLM_def (T : X →L[ℍᵐᵒᵖ] Y) : ‖T‖ = ‖toRealCLM T‖ := rfl
theorem le_opNorm (T : X →L[ℍᵐᵒᵖ] Y) (x : X) : ‖T x‖ ≤ ‖T‖ * ‖x‖ := (toRealCLM T).le_opNorm x
theorem opNorm_le_bound (T : X →L[ℍᵐᵒᵖ] Y) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ x : X, ‖T x‖ ≤ M * ‖x‖) : ‖T‖ ≤ M := (toRealCLM T).opNorm_le_bound hM h
theorem opNorm_nonneg (T : X →L[ℍᵐᵒᵖ] Y) : 0 ≤ ‖T‖ := norm_nonneg (toRealCLM T)
theorem opNorm_eq_zero_iff (T : X →L[ℍᵐᵒᵖ] Y) : ‖T‖ = 0 ↔ T = 0 :=
  ⟨fun h ↦ toRealCLM_injective ((norm_eq_zero.mp h).trans (map_zero _).symm),
    fun h ↦ by rw [h, norm_quatCLM_def, map_zero, norm_zero]⟩
theorem opNorm_add_le (S T : X →L[ℍᵐᵒᵖ] Y) : ‖S + T‖ ≤ ‖S‖ + ‖T‖ := by
  simpa only [norm_quatCLM_def, map_add] using norm_add_le (toRealCLM S) (toRealCLM T)
theorem opNorm_smul (r : ℝ) (T : X →L[ℍᵐᵒᵖ] Y) : ‖r • T‖ = |r| * ‖T‖ := by
  rw [norm_quatCLM_def, map_smul, norm_smul, Real.norm_eq_abs, norm_quatCLM_def]
theorem opNorm_comp_le (S : Y →L[ℍᵐᵒᵖ] W) (T : X →L[ℍᵐᵒᵖ] Y) : ‖S.comp T‖ ≤ ‖S‖ * ‖T‖ :=
  (toRealCLM S).opNorm_comp_le (toRealCLM T)
theorem opNorm_mul_le (S T : X →L[ℍᵐᵒᵖ] X) : ‖S * T‖ ≤ ‖S‖ * ‖T‖ := opNorm_comp_le S T
theorem opNorm_pow_le (T : X →L[ℍᵐᵒᵖ] X) : ∀ {n : ℕ}, 0 < n → ‖T ^ n‖ ≤ ‖T‖ ^ n
  | 1, _ => by simp
  | n + 2, _ => by
      rw [pow_succ, pow_succ]
      exact (opNorm_mul_le (T ^ (n + 1)) T).trans
        (mul_le_mul_of_nonneg_right (opNorm_pow_le T (Nat.succ_pos n)) (opNorm_nonneg T))
end QuatCLM

/-! ### 2. Unbounded Right Linear Operators, Graph Norm Domain Space, and Closedness -/

@[scoped simp, scoped grind =]
theorem pmap_map_op_smul {X : Type*} [AddCommGroup X] [Module ℍᵐᵒᵖ X]
    (T : X →ₗ.[ℍᵐᵒᵖ] X) (x : T.domain) (s : ℍ) : T (x <• s) = (T x) <• s :=
  T.map_smul (MulOpposite.op s) x
section RealSMulPMap
variable {X : Type*} [AddCommGroup X] [Module ℝ X] [Module ℍᵐᵒᵖ X] [IsScalarTower ℝ ℍᵐᵒᵖ X]
/-- Real scalar multiple `λ T` of `T : X →ₗ.[ℍᵐᵒᵖ] X`, preserving `D(λ T) = D(T)` for all `λ`
(including `λ = 0`) and acting via `(T x) <• (λ : ℍ)`. -/
def realSMulPMap (r : ℝ) (T : X →ₗ.[ℍᵐᵒᵖ] X) : X →ₗ.[ℍᵐᵒᵖ] X := r • T
theorem realSMulPMap_def (r : ℝ) (T : X →ₗ.[ℍᵐᵒᵖ] X) : realSMulPMap r T = r • T := rfl
@[simp, grind =] theorem realSMulPMap_domain (r : ℝ) (T : X →ₗ.[ℍᵐᵒᵖ] X) :
    (realSMulPMap r T).domain = T.domain := rfl
@[simp, grind =] theorem realSMulPMap_apply (r : ℝ) (T : X →ₗ.[ℍᵐᵒᵖ] X)
    (x : (realSMulPMap r T).domain) : realSMulPMap r T x = (T x) <• (r : ℍ) :=
  (op_smul_coe_real (T x) r).symm
theorem realSMulPMap_apply_eq_smul (r : ℝ) (T : X →ₗ.[ℍᵐᵒᵖ] X) (x : (realSMulPMap r T).domain) :
    realSMulPMap r T x = r • T x := rfl
end RealSMulPMap
/-- The domain $D(T)$ of an unbounded right $\mathbb{H}$-linear operator `T : X →ₗ.[ℍᵐᵒᵖ] X`,
packaged as a dedicated type equipped with the graph norm `‖x‖_{D(T)} = ‖x‖ + ‖T x‖`. -/
@[ext]
structure DomainSpace {X : Type*} [AddCommGroup X] [Module ℍᵐᵒᵖ X] (T : X →ₗ.[ℍᵐᵒᵖ] X) where
  /-- Underlying element of `T.domain`. -/
  toSubtype : T.domain

namespace DomainSpace
section Algebra
variable {X : Type*} [AddCommGroup X] [Module ℍᵐᵒᵖ X] {T : X →ₗ.[ℍᵐᵒᵖ] X}
/-- Ambient vector in `X` underlying an element of `DomainSpace T`. -/
def val (x : DomainSpace T) : X := (x.toSubtype : X)
/-- Proof that `x.val` belongs to `T.domain`. -/
theorem prop (x : DomainSpace T) : x.val ∈ T.domain := x.toSubtype.2
/-- Constructs an element of `DomainSpace T` from `v : X` and `hv : v ∈ T.domain`. -/
def ofMem (v : X) (hv : v ∈ T.domain) : DomainSpace T := ⟨⟨v, hv⟩⟩
@[simp, grind =] theorem val_ofMem (v : X) (hv : v ∈ T.domain) :
    (ofMem v hv : DomainSpace T).val = v := rfl
@[simp, grind =] theorem toSubtype_ofMem (v : X) (hv : v ∈ T.domain) :
    (ofMem v hv : DomainSpace T).toSubtype = ⟨v, hv⟩ := rfl
theorem ext_val {x y : DomainSpace T} (h : x.val = y.val) : x = y := DomainSpace.ext (Subtype.ext h)
instance instAddCommGroup : AddCommGroup (DomainSpace T) where
  zero := ⟨0⟩; add x y := ⟨x.toSubtype + y.toSubtype⟩; neg x := ⟨-x.toSubtype⟩
  sub x y := ⟨x.toSubtype - y.toSubtype⟩
  nsmul n x := ⟨n • x.toSubtype⟩; zsmul n x := ⟨n • x.toSubtype⟩
  add_assoc _ _ _ := by exact DomainSpace.ext (add_assoc _ _ _)
  zero_add _ := by exact DomainSpace.ext (zero_add _)
  add_zero _ := by exact DomainSpace.ext (add_zero _)
  neg_add_cancel _ := by exact DomainSpace.ext (neg_add_cancel _)
  add_comm _ _ := by exact DomainSpace.ext (add_comm _ _)
  sub_eq_add_neg _ _ := by exact DomainSpace.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := by exact DomainSpace.ext (zero_smul ℕ _)
  nsmul_succ _ _ := by exact DomainSpace.ext (succ_nsmul _ _)
  zsmul_zero' _ := by exact DomainSpace.ext (zero_zsmul _)
  zsmul_succ' _ _ := by exact DomainSpace.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := by exact DomainSpace.ext (SubNegMonoid.zsmul_neg' _ _)
instance instModuleQuatOp : Module ℍᵐᵒᵖ (DomainSpace T) where
  smul q x := ⟨q • x.toSubtype⟩; one_smul _ := by exact DomainSpace.ext (one_smul _ _)
  mul_smul _ _ _ := by exact DomainSpace.ext (mul_smul _ _ _)
  smul_zero _ := by exact DomainSpace.ext (smul_zero _)
  smul_add _ _ _ := by exact DomainSpace.ext (smul_add _ _ _)
  add_smul _ _ _ := by exact DomainSpace.ext (add_smul _ _ _)
  zero_smul _ := by exact DomainSpace.ext (zero_smul _ _)
@[simp, grind =] theorem toSubtype_zero : (0 : DomainSpace T).toSubtype = 0 := rfl
@[simp, grind =] theorem toSubtype_add (x y : DomainSpace T) :
    (x + y).toSubtype = x.toSubtype + y.toSubtype := rfl
@[simp, grind =] theorem toSubtype_neg (x : DomainSpace T) : (-x).toSubtype = -x.toSubtype := rfl
@[simp, grind =] theorem toSubtype_sub (x y : DomainSpace T) :
    (x - y).toSubtype = x.toSubtype - y.toSubtype := rfl
@[simp, grind =] theorem toSubtype_smul_quatOp (q : ℍᵐᵒᵖ) (x : DomainSpace T) :
    (q • x).toSubtype = q • x.toSubtype := rfl
@[simp, grind =] theorem val_zero : (0 : DomainSpace T).val = 0 := rfl
@[simp, grind =] theorem val_add (x y : DomainSpace T) : (x + y).val = x.val + y.val := rfl
@[simp, grind =] theorem val_neg (x : DomainSpace T) : (-x).val = -x.val := rfl
@[simp, grind =] theorem val_sub (x y : DomainSpace T) : (x - y).val = x.val - y.val := rfl
@[simp, grind =] theorem val_op_smul (x : DomainSpace T) (s : ℍ) :
    (x <• s).val = x.val <• s := rfl
instance instModuleReal [Module ℝ X] [IsScalarTower ℝ ℍᵐᵒᵖ X] : Module ℝ (DomainSpace T) where
  smul r x := ⟨r • x.toSubtype⟩; one_smul _ := by exact DomainSpace.ext (one_smul _ _)
  mul_smul _ _ _ := by exact DomainSpace.ext (mul_smul _ _ _)
  smul_zero _ := by exact DomainSpace.ext (smul_zero _)
  smul_add _ _ _ := by exact DomainSpace.ext (smul_add _ _ _)
  add_smul _ _ _ := by exact DomainSpace.ext (add_smul _ _ _)
  zero_smul _ := by exact DomainSpace.ext (zero_smul _ _)
instance instIsScalarTowerRealQuatOp [Module ℝ X] [IsScalarTower ℝ ℍᵐᵒᵖ X] :
    IsScalarTower ℝ ℍᵐᵒᵖ (DomainSpace T) where
  smul_assoc r q x := by exact DomainSpace.ext (smul_assoc r q x.toSubtype)
@[simp, grind =] theorem toSubtype_smul_real [Module ℝ X] [IsScalarTower ℝ ℍᵐᵒᵖ X]
    (r : ℝ) (x : DomainSpace T) : (r • x).toSubtype = r • x.toSubtype := rfl
@[simp, grind =] theorem val_smul_real [Module ℝ X] [IsScalarTower ℝ ℍᵐᵒᵖ X]
    (r : ℝ) (x : DomainSpace T) : (r • x).val = r • x.val := rfl
end Algebra
section Normed
variable {X : Type*} [NormedAddCommGroup X] [Module ℍᵐᵒᵖ X] {T : X →ₗ.[ℍᵐᵒᵖ] X}
/-- Graph norm `‖x‖_{D(T)} = ‖x‖ + ‖T x‖` making `DomainSpace T` a normed group. -/
instance instNormedAddCommGroup : NormedAddCommGroup (DomainSpace T) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun x := ‖x.val‖ + ‖T x.toSubtype‖, map_zero' := by simp
      add_le' x y := by
        rw [val_add, toSubtype_add, T.map_add]
        linarith [norm_add_le x.val y.val, norm_add_le (T x.toSubtype) (T y.toSubtype)]
      neg' x := by simp [T.map_neg]
      eq_zero_of_map_eq_zero' x hx := by
        have h0 : ‖x.val‖ = 0 :=
          le_antisymm (by linarith [norm_nonneg (T x.toSubtype)]) (norm_nonneg _)
        exact ext_val ((norm_eq_zero.mp h0).trans val_zero.symm) }
@[simp, grind =] theorem norm_def (x : DomainSpace T) : ‖x‖ = ‖x.val‖ + ‖T x.toSubtype‖ := rfl
@[simp, grind =] theorem norm_ofMem (v : X) (hv : v ∈ T.domain) :
    ‖(ofMem v hv : DomainSpace T)‖ = ‖v‖ + ‖T ⟨v, hv⟩‖ := rfl
theorem norm_val_le (x : DomainSpace T) : ‖x.val‖ ≤ ‖x‖ := le_add_of_nonneg_right (norm_nonneg _)
theorem norm_apply_le (x : DomainSpace T) : ‖T x.toSubtype‖ ≤ ‖x‖ :=
  le_add_of_nonneg_left (norm_nonneg _)
instance instNormSMulClassQuatOp [NormSMulClass ℍᵐᵒᵖ X] : NormSMulClass ℍᵐᵒᵖ (DomainSpace T) where
  norm_smul q x := by
    change ‖q • (x.toSubtype : X)‖ + ‖T (q • x.toSubtype)‖ =
      ‖q‖ * (‖(x.toSubtype : X)‖ + ‖T x.toSubtype‖)
    rw [T.map_smul, norm_smul, norm_smul, mul_add]
section NormedReal
variable [NormedSpace ℝ X] [IsScalarTower ℝ ℍᵐᵒᵖ X]
instance instNormedSpaceReal : NormedSpace ℝ (DomainSpace T) where
  norm_smul_le r x := by
    rw [norm_def, norm_def, val_smul_real, toSubtype_smul_real]
    have hT : T (r • x.toSubtype) = r • T x.toSubtype := by
      rw [← op_smul_coe_real x.toSubtype r, pmap_map_op_smul, op_smul_coe_real]
    rw [hT, norm_smul, norm_smul, mul_add]
variable (T) in
/-- Continuous right `ℍ`-linear inclusion `DomainSpace T →L[ℍᵐᵒᵖ] X` (`D(T) ↪ X`), of norm `≤ 1`. -/
def valCLM : DomainSpace T →L[ℍᵐᵒᵖ] X :=
  mkQuatCLM (LinearMap.mkContinuous
    { toFun := val, map_add' := val_add, map_smul' := val_smul_real } 1 fun _ ↦ by simp) val_op_smul
@[simp, grind =] theorem valCLM_apply (x : DomainSpace T) : valCLM T x = x.val := rfl
theorem valCLM_injective : Function.Injective (valCLM T) := fun _ _ h ↦ ext_val h
theorem opNorm_valCLM_le : ‖valCLM T‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun _ ↦ by simp
variable (T) in
/-- `T` viewed as a bounded right `ℍ`-linear operator `DomainSpace T →L[ℍᵐᵒᵖ] X`, of norm `≤ 1`. -/
def applyCLM : DomainSpace T →L[ℍᵐᵒᵖ] X :=
  mkQuatCLM (LinearMap.mkContinuous
    { toFun x := T x.toSubtype, map_add' x y := by rw [toSubtype_add, T.map_add]
      map_smul' r x := by
        rw [RingHom.id_apply, toSubtype_smul_real, ← op_smul_coe_real x.toSubtype r,
          pmap_map_op_smul, op_smul_coe_real] } 1 fun _ ↦ by simp)
    (by intro x s; exact pmap_map_op_smul T x.toSubtype s)
@[simp, grind =] theorem applyCLM_apply (x : DomainSpace T) : applyCLM T x = T x.toSubtype := rfl
theorem opNorm_applyCLM_le : ‖applyCLM T‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun _ ↦ by simp
/-- Isometric `ℝ`-linear embedding `x ↦ (x, T x)` into `WithLp 1 (X × X)`. -/
def graphIsometry : DomainSpace T →ₗᵢ[ℝ] WithLp 1 (X × X) where
  toLinearMap :=
    { toFun x := WithLp.toLp 1 (x.val, T x.toSubtype)
      map_add' x y := by simp [← WithLp.toLp_add, T.map_add]
      map_smul' r x := by
        have hT : T (r • x.toSubtype) = r • T x.toSubtype := by
          rw [← op_smul_coe_real x.toSubtype r, pmap_map_op_smul, op_smul_coe_real]
        simp [← WithLp.toLp_smul, hT] }
  norm_map' x := by simp [WithLp.prod_norm_eq_of_L1, norm_def]
@[simp, grind =] theorem range_graphIsometry :
    Set.range (graphIsometry (T := T)) =
      (WithLp.prodContinuousLinearEquiv 1 ℝ X X).symm '' (T.graph : Set (X × X)) := by
  ext p; refine ⟨fun ⟨x, hx⟩ ↦ hx ▸ ⟨(x.val, T x.toSubtype), T.mem_graph x.toSubtype, rfl⟩, ?_⟩
  rintro ⟨⟨a, b⟩, hab, rfl⟩; obtain ⟨y, rfl, rfl⟩ := T.mem_graph_iff.mp hab; exact ⟨⟨y⟩, rfl⟩
end NormedReal
end Normed
end DomainSpace
section ClosedOperators
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Module ℍᵐᵒᵖ X]
  [IsScalarTower ℝ ℍᵐᵒᵖ X]
/-- An unbounded right $\mathbb{H}$-linear operator `T : X →ₗ.[ℍᵐᵒᵖ] X` is *closed* if
`DomainSpace T` is complete with respect to the graph norm `‖x‖_{D(T)} = ‖x‖ + ‖T x‖`. -/
def IsClosedQuatOp (T : X →ₗ.[ℍᵐᵒᵖ] X) : Prop := CompleteSpace (DomainSpace T)
omit [NormedSpace ℝ X] [IsScalarTower ℝ ℍᵐᵒᵖ X] in
theorem isClosedQuatOp_def (T : X →ₗ.[ℍᵐᵒᵖ] X) :
    IsClosedQuatOp T = CompleteSpace (DomainSpace T) := rfl
omit [NormedSpace ℝ X] [IsScalarTower ℝ ℍᵐᵒᵖ X] in
@[simp, grind =] theorem isClosedQuatOp_iff {T : X →ₗ.[ℍᵐᵒᵖ] X} :
    IsClosedQuatOp T ↔ CompleteSpace (DomainSpace T) := Iff.rfl
/-- On a right Banach space `X`, `IsClosedQuatOp T` holds iff the graph of `T` is closed in
`X × X`. -/
theorem isClosedQuatOp_iff_isClosed_graph [CompleteSpace X] {T : X →ₗ.[ℍᵐᵒᵖ] X} :
    IsClosedQuatOp T ↔ IsClosed (T.graph : Set (X × X)) := by
  set e := (WithLp.prodContinuousLinearEquiv 1 ℝ X X).toHomeomorph
  have hrange : e '' Set.range (DomainSpace.graphIsometry (T := T)) = (T.graph : Set (X × X)) := by
    rw [DomainSpace.range_graphIsometry]; ext p; simp [e]
  rw [isClosedQuatOp_iff, completeSpace_iff_isComplete_range
    DomainSpace.graphIsometry.isometry.isUniformInducing]
  refine ⟨fun hc ↦ hrange ▸ e.isClosed_image.mpr hc.isClosed, fun hg ↦ IsClosed.isComplete ?_⟩
  have hpre : Set.range (DomainSpace.graphIsometry (T := T)) = e ⁻¹' (T.graph : Set (X × X)) := by
    rw [← hrange, e.preimage_image]
  exact hpre ▸ hg.preimage e.continuous
/-- **Closed Graph Theorem for right quaternionic Banach spaces.** An everywhere-defined closed
right $\mathbb{H}$-linear operator `T : X →ₗ.[ℍᵐᵒᵖ] X` (`T.domain = ⊤`) on a right Banach space
`X` extends to a bounded right $\mathbb{H}$-linear operator `A : X →L[ℍᵐᵒᵖ] X`. -/
theorem exists_clm_of_domain_eq_top_of_isClosedQuatOp [CompleteSpace X] {T : X →ₗ.[ℍᵐᵒᵖ] X}
    (hdom : T.domain = ⊤) (hclosed : IsClosedQuatOp T) :
    ∃ A : X →L[ℍᵐᵒᵖ] X, ∀ x : T.domain, A x = T x := by
  set eTop := (LinearEquiv.ofTop T.domain hdom).symm
  set L : X →ₗ[ℍᵐᵒᵖ] X := T.toFun.comp eTop.toLinearMap
  have hL_apply (x : T.domain) : L x = T x := congrArg T (Subtype.ext rfl)
  have hgraph : ((L.restrictScalars ℝ).graph : Set (X × X)) = (T.graph : Set (X × X)) := by
    ext ⟨a, b⟩
    simp only [SetLike.mem_coe, LinearMap.mem_graph_iff, LinearMap.restrictScalars_apply,
      LinearPMap.mem_graph_iff]
    exact ⟨fun h ↦ ⟨eTop a, rfl, (hL_apply (eTop a)).symm.trans h.symm⟩,
      by rintro ⟨y, rfl, rfl⟩; exact (hL_apply y).symm⟩
  set A_real : X →L[ℝ] X := ContinuousLinearMap.ofIsClosedGraph
    (hgraph ▸ isClosedQuatOp_iff_isClosed_graph.mp hclosed)
  refine ⟨mkQuatCLM A_real (by
    intro x s
    rw [ContinuousLinearMap.coeFn_ofIsClosedGraph, LinearMap.restrictScalars_apply,
      LinearMap.restrictScalars_apply]
    exact L.map_smul (MulOpposite.op s) x), fun x ↦ ?_⟩
  rw [mkQuatCLM_apply, ContinuousLinearMap.coeFn_ofIsClosedGraph,
    LinearMap.restrictScalars_apply, hL_apply]
/-- Every bounded operator `A : X →L[ℍᵐᵒᵖ] X` viewed as a `LinearPMap` on `⊤` is closed. -/
theorem isClosedQuatOp_toPMap_top [CompleteSpace X] (A : X →L[ℍᵐᵒᵖ] X) :
    IsClosedQuatOp (A.toLinearMap.toPMap ⊤) := by
  rw [isClosedQuatOp_iff_isClosed_graph]
  have heq : ((A.toLinearMap.toPMap ⊤).graph : Set (X × X)) = {p : X × X | A p.1 = p.2} := by
    ext ⟨a, b⟩
    simp only [SetLike.mem_coe, LinearPMap.mem_graph_iff, LinearMap.toPMap_domain,
      LinearMap.toPMap_apply]
    exact ⟨fun ⟨y, hy1, hy2⟩ ↦ by simp [← hy1, ← hy2], fun h ↦ ⟨⟨a, Submodule.mem_top⟩, rfl, h⟩⟩
  exact heq ▸ isClosed_eq (A.continuous.comp continuous_fst) continuous_snd
end ClosedOperators

/-! ### 3. Quaternionic Interpolation Couples, $K$-Functional, $L^p_*$, and $(X, Y)_{\theta, p}$ -/

/-- **Power-scaling symmetry of $L^p_*(0, \infty)$.** For `α ≠ 0`, `p ≠ 0` (including all
`p ∈ [1, ∞]`, with `(∞ : ℝ≥0∞).toReal⁻¹ = 0`), and `f : ℝ → E`,
`‖f‖_{L^p_*(0, ∞)} = |α| ^ (1 / p) * ‖t ↦ f(t ^ α)‖_{L^p_*(0, ∞)}`. -/
theorem eLpNorm_multHaar_eq_rpow_comp {E : Type*} [TopologicalSpace E] [ContinuousENorm E]
    {α : ℝ} (hα : α ≠ 0) {p : ℝ≥0∞} (hp : p ≠ 0) (f : ℝ → E) :
    eLpNorm f p TauCeti.multHaar =
      ENNReal.ofReal (|α| ^ p.toReal⁻¹) * eLpNorm (fun t : ℝ ↦ f (t ^ α)) p TauCeti.multHaar := by
  have hexp : MeasurableEmbedding Real.exp :=
    (MeasurableEmbedding.subtype_coe measurableSet_Ioi).comp
      Real.expOrderIso.toHomeomorph.measurableEmbedding
  have hmul : MeasurableEmbedding (α * · : ℝ → ℝ) :=
    (Homeomorph.mulLeft₀ α hα).measurableEmbedding
  have hcomp : (fun t : ℝ ↦ f (t ^ α)) ∘ Real.exp = (f ∘ Real.exp) ∘ (α * ·) := by
    ext u; simp [← Real.exp_mul, mul_comm]
  have hc0 : ENNReal.ofReal |α|⁻¹ ≠ 0 := (ENNReal.ofReal_pos.2 (inv_pos.2 (abs_pos.2 hα))).ne'
  rw [← TauCeti.map_volume_exp, hexp.eLpNorm_map_measure, hexp.eLpNorm_map_measure, hcomp,
    ← hmul.eLpNorm_map_measure, Real.map_volume_mul_left hα, abs_inv,
    eLpNorm_smul_measure_of_ne_zero hc0, smul_eq_mul, ← mul_assoc]
  suffices ENNReal.ofReal (|α| ^ p.toReal⁻¹) * ENNReal.ofReal |α|⁻¹ ^ (1 / p).toReal = 1 by
    rw [this, one_mul]
  rcases eq_or_ne p ∞ with rfl | hp_top
  · simp
  · have habs : 0 < |α| := abs_pos.2 hα
    rw [one_div, ENNReal.toReal_inv, ENNReal.ofReal_rpow_of_pos (inv_pos.2 habs),
      Real.inv_rpow habs.le, ← Real.rpow_neg habs.le, ← ENNReal.ofReal_mul (by positivity),
      ← Real.rpow_add habs, add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one]
private theorem map_op_smul_of_injective {A B C : Type*} [SMul ℍᵐᵒᵖ A] [SMul ℍᵐᵒᵖ B] [SMul ℍᵐᵒᵖ C]
    {ι : B → C} (hι_inj : Function.Injective ι) (hι_smul : ∀ (b : B) (s : ℍ), ι (b <• s) = ι b <• s)
    {g : A → C} (hg_smul : ∀ (a : A) (s : ℍ), g (a <• s) = g a <• s)
    {f : A → B} (hf : ∀ a : A, ι (f a) = g a) (a : A) (s : ℍ) :
    f (a <• s) = f a <• s :=
  hι_inj (by rw [hf, hg_smul, ← hf, hι_smul])
/-- A *quaternionic compatible couple* `(X, Y)` consists of two right quaternionic normed spaces
continuously and injectively embedded via right $\mathbb{H}$-linear maps into a topological right
$\mathbb{H}$-module `Z`. -/
@[ext]
structure QuatCompatibleCouple (X Y Z : Type*)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [Module ℍᵐᵒᵖ X] [NormSMulClass ℍᵐᵒᵖ X]
    [IsScalarTower ℝ ℍᵐᵒᵖ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Module ℍᵐᵒᵖ Y]
    [NormSMulClass ℍᵐᵒᵖ Y] [IsScalarTower ℝ ℍᵐᵒᵖ Y] [AddCommGroup Z] [Module ℝ Z]
    [Module ℍᵐᵒᵖ Z] [IsScalarTower ℝ ℍᵐᵒᵖ Z] [TopologicalSpace Z] where
  /-- Underlying `ℝ`-compatible couple. -/
  realCouple : TauCeti.CompatibleCouple ℝ X Y Z
  /-- Right `ℍ`-linearity of `realCouple.embed₀`. -/
  embed₀_op_smul : ∀ (x : X) (s : ℍ), realCouple.embed₀ (x <• s) = realCouple.embed₀ x <• s
  /-- Right `ℍ`-linearity of `realCouple.embed₁`. -/
  embed₁_op_smul : ∀ (y : Y) (s : ℍ), realCouple.embed₁ (y <• s) = realCouple.embed₁ y <• s

namespace QuatCompatibleCouple
section Basic
variable {X Y Z : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [Module ℍᵐᵒᵖ X] [NormSMulClass ℍᵐᵒᵖ X]
  [IsScalarTower ℝ ℍᵐᵒᵖ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Module ℍᵐᵒᵖ Y]
  [NormSMulClass ℍᵐᵒᵖ Y] [IsScalarTower ℝ ℍᵐᵒᵖ Y] [AddCommGroup Z] [Module ℝ Z]
  [Module ℍᵐᵒᵖ Z] [IsScalarTower ℝ ℍᵐᵒᵖ Z] [TopologicalSpace Z] (C : QuatCompatibleCouple X Y Z)
/-- Constructs a `QuatCompatibleCouple` from injective bounded right `ℍ`-linear embeddings. -/
def ofCLM (e₀ : X →L[ℍᵐᵒᵖ] Z) (e₁ : Y →L[ℍᵐᵒᵖ] Z)
    (h₀ : Function.Injective e₀) (h₁ : Function.Injective e₁) : QuatCompatibleCouple X Y Z where
  realCouple :=
    { embed₀ := { toLinearMap := e₀.toLinearMap.restrictScalars ℝ, cont := e₀.cont }
      embed₁ := { toLinearMap := e₁.toLinearMap.restrictScalars ℝ, cont := e₁.cont }
      embed₀_injective := h₀, embed₁_injective := h₁ }
  embed₀_op_smul x s := by exact e₀.map_smul (MulOpposite.op s) x
  embed₁_op_smul y s := by exact e₁.map_smul (MulOpposite.op s) y
/-- Continuous right `ℍ`-linear embedding `X →L[ℍᵐᵒᵖ] Z`. -/
def embed₀ : X →L[ℍᵐᵒᵖ] Z where
  toLinearMap := { toFun := C.realCouple.embed₀, map_add' := C.realCouple.embed₀.map_add,
                   map_smul' q x := by exact C.embed₀_op_smul x q.unop }
  cont := C.realCouple.embed₀.cont
/-- Continuous right `ℍ`-linear embedding `Y →L[ℍᵐᵒᵖ] Z`. -/
def embed₁ : Y →L[ℍᵐᵒᵖ] Z where
  toLinearMap := { toFun := C.realCouple.embed₁, map_add' := C.realCouple.embed₁.map_add,
                   map_smul' q y := by exact C.embed₁_op_smul y q.unop }
  cont := C.realCouple.embed₁.cont
@[simp, grind =] theorem embed₀_apply (x : X) : C.embed₀ x = C.realCouple.embed₀ x := rfl
@[simp, grind =] theorem embed₁_apply (y : Y) : C.embed₁ y = C.realCouple.embed₁ y := rfl
theorem embed₀_injective : Function.Injective C.embed₀ := C.realCouple.embed₀_injective
theorem embed₁_injective : Function.Injective C.embed₁ := C.realCouple.embed₁_injective
@[simp, grind =] theorem embed₀_ofCLM (e₀ : X →L[ℍᵐᵒᵖ] Z) (e₁ : Y →L[ℍᵐᵒᵖ] Z)
    (h₀ : Function.Injective e₀) (h₁ : Function.Injective e₁) :
    (ofCLM e₀ e₁ h₀ h₁).embed₀ = e₀ := by ext x; rfl
@[simp, grind =] theorem embed₁_ofCLM (e₀ : X →L[ℍᵐᵒᵖ] Z) (e₁ : Y →L[ℍᵐᵒᵖ] Z)
    (h₀ : Function.Injective e₀) (h₁ : Function.Injective e₁) :
    (ofCLM e₀ e₁ h₀ h₁).embed₁ = e₁ := by ext y; rfl

/-! #### Intersection space $X \cap Y$ -/

/-- Intersection space $X \cap Y$, normed by `max ‖x‖_X ‖x‖_Y`. -/
abbrev InterSpace : Type _ := ↥C.realCouple.inter
private theorem smul_mem_inter_aux (q : ℍᵐᵒᵖ) {p : X × Y} (hp : p ∈ C.realCouple.inter) :
    q • p ∈ C.realCouple.inter := by
  rw [TauCeti.CompatibleCouple.mem_inter_iff] at hp ⊢
  change C.realCouple.embed₀ (p.1 <• q.unop) = C.realCouple.embed₁ (p.2 <• q.unop)
  rw [C.embed₀_op_smul, C.embed₁_op_smul, hp]
instance instModuleQuatInter : Module ℍᵐᵒᵖ C.InterSpace where
  smul q x := ⟨q • x.1, by exact smul_mem_inter_aux C q x.2⟩
  one_smul x := by exact Subtype.ext (one_smul _ x.1)
  mul_smul a b x := by exact Subtype.ext (mul_smul a b x.1)
  smul_zero _ := by exact Subtype.ext (smul_zero _)
  smul_add q x y := by exact Subtype.ext (smul_add q x.1 y.1)
  add_smul a b x := by exact Subtype.ext (add_smul a b x.1)
  zero_smul x := by exact Subtype.ext (zero_smul _ x.1)
instance instIsScalarTowerInter : IsScalarTower ℝ ℍᵐᵒᵖ C.InterSpace where
  smul_assoc r q x := by exact Subtype.ext (smul_assoc r q x.1)
instance instNormSMulClassInter : NormSMulClass ℍᵐᵒᵖ C.InterSpace where
  norm_smul q x := by exact norm_smul q (x : X × Y)
/-- Continuous right `ℍ`-linear inclusion `X ∩ Y →L[ℍᵐᵒᵖ] X`. -/
def interFst : C.InterSpace →L[ℍᵐᵒᵖ] X :=
  mkQuatCLM (X := C.InterSpace) C.realCouple.interFst
    (by intro x s; simp only [TauCeti.CompatibleCouple.interFst_apply]; rfl)
/-- Continuous right `ℍ`-linear inclusion `X ∩ Y →L[ℍᵐᵒᵖ] Y`. -/
def interSnd : C.InterSpace →L[ℍᵐᵒᵖ] Y :=
  mkQuatCLM (X := C.InterSpace) C.realCouple.interSnd
    (by intro x s; simp only [TauCeti.CompatibleCouple.interSnd_apply]; rfl)
@[simp, grind =] theorem interFst_apply (x : C.InterSpace) : C.interFst x = (x : X × Y).1 :=
  C.realCouple.interFst_apply x
@[simp, grind =] theorem interSnd_apply (x : C.InterSpace) : C.interSnd x = (x : X × Y).2 :=
  C.realCouple.interSnd_apply x
theorem norm_interSpace (x : C.InterSpace) : ‖x‖ = max ‖C.interFst x‖ ‖C.interSnd x‖ := by
  simp [C.realCouple.norm_inter x]
theorem embed₀_interFst (x : C.InterSpace) : C.embed₀ (C.interFst x) = C.embed₁ (C.interSnd x) := by
  simpa using C.realCouple.embed₀_interFst x
theorem interFst_injective : Function.Injective C.interFst := C.realCouple.interFst_injective
theorem interSnd_injective : Function.Injective C.interSnd := C.realCouple.interSnd_injective
/-- Completeness of $X \cap Y$ for right Banach spaces $X, Y$ in a Hausdorff space $Z$. -/
theorem completeSpace_interSpace [CompleteSpace X] [CompleteSpace Y] [T2Space Z] :
    CompleteSpace C.InterSpace := inferInstance

/-! #### Sum space $X + Y$ and $K$-functional -/

section SumAndK
variable [ContinuousAdd Z]
/-- Sum space $X + Y$, normed by `inf_{a + b = u} (‖a‖_X + ‖b‖_Y)`. -/
abbrev SumSpace : Type _ := C.realCouple.SumSpace
/-- Completeness of $X + Y$ for right Banach spaces $X, Y$ in a topological group $Z$. -/
theorem completeSpace_sumSpace [CompleteSpace X] [CompleteSpace Y] :
    CompleteSpace C.SumSpace := inferInstance
/-- Action of `q ∈ ℍᵐᵒᵖ` as a continuous `ℝ`-linear endomorphism of `C.SumSpace`. -/
def smulQuatOpEnd (q : ℍᵐᵒᵖ) : C.SumSpace →L[ℝ] C.SumSpace :=
  let mX : X →L[ℝ] X := LinearMap.mkContinuous
    { toFun x := q • x, map_add' := smul_add q
      map_smul' := fun (r : ℝ) x ↦ by rw [RingHom.id_apply]; exact smul_comm q r x }
    ‖q‖ (by intro x; rw [LinearMap.coe_mk, AddHom.coe_mk, norm_smul])
  let mY : Y →L[ℝ] Y := LinearMap.mkContinuous
    { toFun y := q • y, map_add' := smul_add q
      map_smul' := fun (r : ℝ) y ↦ by rw [RingHom.id_apply]; exact smul_comm q r y }
    ‖q‖ (by intro y; rw [LinearMap.coe_mk, AddHom.coe_mk, norm_smul])
  C.realCouple.sumLift (C.realCouple.fstToSum.comp mX) (C.realCouple.sndToSum.comp mY) (by
    intro x; refine C.realCouple.sumSpace_ext ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      TauCeti.CompatibleCouple.sumSpaceEmbed_fstToSum,
      TauCeti.CompatibleCouple.sumSpaceEmbed_sndToSum]
    change C.realCouple.embed₀ (C.realCouple.interFst x <• q.unop) =
      C.realCouple.embed₁ (C.realCouple.interSnd x <• q.unop)
    rw [C.embed₀_op_smul, C.embed₁_op_smul, C.realCouple.embed₀_interFst])
theorem smulQuatOpEnd_fstToSum (q : ℍᵐᵒᵖ) (a : X) :
    C.smulQuatOpEnd q (C.realCouple.fstToSum a) = C.realCouple.fstToSum (q • a) :=
  C.realCouple.sumLift_fstToSum _ _ _ a
theorem smulQuatOpEnd_sndToSum (q : ℍᵐᵒᵖ) (b : Y) :
    C.smulQuatOpEnd q (C.realCouple.sndToSum b) = C.realCouple.sndToSum (q • b) :=
  C.realCouple.sumLift_sndToSum _ _ _ b
instance instModuleQuatSum : Module ℍᵐᵒᵖ C.SumSpace where
  smul q u := C.smulQuatOpEnd q u
  one_smul u := by
    obtain ⟨a, b, rfl⟩ := C.realCouple.exists_fstToSum_add_sndToSum_eq u
    change C.smulQuatOpEnd 1 _ = _; simp [map_add, smulQuatOpEnd_fstToSum, smulQuatOpEnd_sndToSum]
  mul_smul p q u := by
    obtain ⟨a, b, rfl⟩ := C.realCouple.exists_fstToSum_add_sndToSum_eq u
    change C.smulQuatOpEnd (p * q) _ = C.smulQuatOpEnd p (C.smulQuatOpEnd q _)
    simp [map_add, smulQuatOpEnd_fstToSum, smulQuatOpEnd_sndToSum, mul_smul]
  smul_zero q := by exact map_zero (C.smulQuatOpEnd q)
  smul_add q u v := by exact map_add (C.smulQuatOpEnd q) u v
  add_smul p q u := by
    obtain ⟨a, b, rfl⟩ := C.realCouple.exists_fstToSum_add_sndToSum_eq u
    change C.smulQuatOpEnd (p + q) _ = C.smulQuatOpEnd p _ + C.smulQuatOpEnd q _
    simp only [map_add, smulQuatOpEnd_fstToSum, smulQuatOpEnd_sndToSum, add_smul]; abel
  zero_smul u := by
    obtain ⟨a, b, rfl⟩ := C.realCouple.exists_fstToSum_add_sndToSum_eq u
    change C.smulQuatOpEnd 0 _ = 0; simp [map_add, smulQuatOpEnd_fstToSum, smulQuatOpEnd_sndToSum]
instance instIsScalarTowerSum : IsScalarTower ℝ ℍᵐᵒᵖ C.SumSpace where
  smul_assoc r q u := by
    obtain ⟨a, b, rfl⟩ := C.realCouple.exists_fstToSum_add_sndToSum_eq u
    change C.smulQuatOpEnd (r • q) _ = r • C.smulQuatOpEnd q _
    rw [map_add, map_add, smul_add, smulQuatOpEnd_fstToSum, smulQuatOpEnd_sndToSum,
      smulQuatOpEnd_fstToSum, smulQuatOpEnd_sndToSum, smul_assoc, smul_assoc,
      C.realCouple.fstToSum.map_smul, C.realCouple.sndToSum.map_smul]
/-- Peetre's $K$-functional `K(t, u) = inf_{a + b = u} (‖a‖_X + t ‖b‖_Y)` on `C.SumSpace`. -/
def kFunctional (t : ℝ) (u : C.SumSpace) : ℝ := C.realCouple.kFunctional t u
theorem kFunctional_def (t : ℝ) (u : C.SumSpace) :
    C.kFunctional t u = C.realCouple.kFunctional t u := rfl
private theorem kFunctional_smul_quatOp_le {t : ℝ} (ht : 0 ≤ t) (q : ℍᵐᵒᵖ) (u : C.SumSpace) :
    C.kFunctional t (q • u) ≤ ‖q‖ * C.kFunctional t u := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  rcases eq_or_ne q 0 with rfl | hq
  · rw [zero_smul, norm_zero, zero_mul, zero_add]
    exact (C.kFunctional_def t 0 ▸ TauCeti.CompatibleCouple.kFunctional_zero ht).trans_lt hε
  · have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq
    obtain ⟨a, b, hu_eq, hab⟩ := (TauCeti.CompatibleCouple.kFunctional_lt_iff ht).mp
      (lt_add_of_pos_right (C.realCouple.kFunctional t u) (div_pos hε hq_pos))
    have hdecomp : C.realCouple.fstToSum (q • a) + C.realCouple.sndToSum (q • b) = q • u := by
      rw [← hu_eq]; change _ = C.smulQuatOpEnd q _
      rw [map_add, smulQuatOpEnd_fstToSum, smulQuatOpEnd_sndToSum]
    refine (TauCeti.CompatibleCouple.kFunctional_le ht hdecomp).trans_lt ?_
    rw [norm_smul, norm_smul]; have hm := mul_lt_mul_of_pos_left hab hq_pos
    have hdiv : ‖q‖ * (C.realCouple.kFunctional t u + ε / ‖q‖) = ‖q‖ * C.kFunctional t u + ε := by
      rw [mul_add, mul_div_cancel₀ _ hq_pos.ne', kFunctional_def]
    linarith
/-- Right quaternionic norm homogeneity `K(t, u <• s) = K(t, u) * ‖s‖` (`t ≥ 0`). -/
@[simp, grind =] theorem kFunctional_op_smul {t : ℝ} (ht : 0 ≤ t) (u : C.SumSpace) (s : ℍ) :
    C.kFunctional t (u <• s) = C.kFunctional t u * ‖s‖ := by
  rw [← MulOpposite.norm_op s, mul_comm]
  refine le_antisymm (C.kFunctional_smul_quatOp_le ht (MulOpposite.op s) u) ?_
  rcases eq_or_ne s 0 with rfl | hs
  · simp [kFunctional_def, TauCeti.CompatibleCouple.kFunctional_zero ht]
  · have hq : MulOpposite.op s ≠ 0 := fun h ↦ hs (congrArg MulOpposite.unop h)
    calc ‖MulOpposite.op s‖ * C.kFunctional t u
        = ‖MulOpposite.op s‖ * C.kFunctional t ((MulOpposite.op s)⁻¹ • (MulOpposite.op s • u)) := by
          rw [inv_smul_smul₀ hq]
      _ ≤ ‖MulOpposite.op s‖ *
            (‖(MulOpposite.op s)⁻¹‖ * C.kFunctional t (MulOpposite.op s • u)) :=
          mul_le_mul_of_nonneg_left (C.kFunctional_smul_quatOp_le ht _ _) (norm_nonneg _)
      _ = C.kFunctional t (u <• s) := by
          rw [norm_inv, ← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hq), one_mul]
instance instNormSMulClassSum : NormSMulClass ℍᵐᵒᵖ C.SumSpace where
  norm_smul q u := by
    obtain ⟨s, rfl⟩ := MulOpposite.op_surjective q
    rw [MulOpposite.norm_op, mul_comm, ← TauCeti.CompatibleCouple.kFunctional_one,
      ← TauCeti.CompatibleCouple.kFunctional_one u]
    exact C.kFunctional_op_smul zero_le_one u s
/-- Continuous right `ℍ`-linear inclusion `X →L[ℍᵐᵒᵖ] X + Y`. -/
def fstToSum : X →L[ℍᵐᵒᵖ] C.SumSpace := mkQuatCLM (Y := C.SumSpace) C.realCouple.fstToSum
  (by intro a s; exact (C.smulQuatOpEnd_fstToSum (MulOpposite.op s) a).symm)
/-- Continuous right `ℍ`-linear inclusion `Y →L[ℍᵐᵒᵖ] X + Y`. -/
def sndToSum : Y →L[ℍᵐᵒᵖ] C.SumSpace := mkQuatCLM (Y := C.SumSpace) C.realCouple.sndToSum
  (by intro b s; exact (C.smulQuatOpEnd_sndToSum (MulOpposite.op s) b).symm)
@[grind =] theorem fstToSum_apply (a : X) : C.fstToSum a = C.realCouple.fstToSum a := rfl
@[grind =] theorem sndToSum_apply (b : Y) : C.sndToSum b = C.realCouple.sndToSum b := rfl
/-- Injective ambient inclusion `X + Y →ₗ[ℍᵐᵒᵖ] Z`. -/
def sumSpaceEmbed : C.SumSpace →ₗ[ℍᵐᵒᵖ] Z where
  toFun := C.realCouple.sumSpaceEmbed; map_add' := C.realCouple.sumSpaceEmbed.map_add
  map_smul' q u := by
    obtain ⟨a, b, rfl⟩ := C.realCouple.exists_fstToSum_add_sndToSum_eq u
    change C.realCouple.sumSpaceEmbed (C.smulQuatOpEnd q _) = _
    simp only [map_add, smulQuatOpEnd_fstToSum, smulQuatOpEnd_sndToSum,
      TauCeti.CompatibleCouple.sumSpaceEmbed_fstToSum,
      TauCeti.CompatibleCouple.sumSpaceEmbed_sndToSum, RingHom.id_apply, smul_add]
    exact congrArg₂ (· + ·) (C.embed₀_op_smul a q.unop) (C.embed₁_op_smul b q.unop)
@[simp, grind =] theorem sumSpaceEmbed_fstToSum (a : X) :
    C.sumSpaceEmbed (C.fstToSum a) = C.embed₀ a := C.realCouple.sumSpaceEmbed_fstToSum a
@[simp, grind =] theorem sumSpaceEmbed_sndToSum (b : Y) :
    C.sumSpaceEmbed (C.sndToSum b) = C.embed₁ b := C.realCouple.sumSpaceEmbed_sndToSum b
theorem sumSpaceEmbed_injective : Function.Injective C.sumSpaceEmbed :=
  C.realCouple.sumSpaceEmbed_injective
theorem fstToSum_interFst (x : C.InterSpace) :
    C.fstToSum (C.interFst x) = C.sndToSum (C.interSnd x) := by
  simpa [fstToSum_apply, sndToSum_apply] using C.realCouple.fstToSum_interFst x
/-- Infimum formula `K(t, u) = sInf {‖a‖ + t * ‖b‖ | fstToSum a + sndToSum b = u}` (`t ≥ 0`). -/
theorem kFunctional_eq_sInf {t : ℝ} (ht : 0 ≤ t) (u : C.SumSpace) :
    C.kFunctional t u =
      sInf {r : ℝ | ∃ (a : X) (b : Y), C.fstToSum a + C.sndToSum b = u ∧ ‖a‖ + t * ‖b‖ = r} := by
  set S := {r : ℝ | ∃ (a : X) (b : Y), C.fstToSum a + C.sndToSum b = u ∧ ‖a‖ + t * ‖b‖ = r}
  have hne : S.Nonempty := by
    obtain ⟨a, b, hab⟩ := C.realCouple.exists_fstToSum_add_sndToSum_eq u
    exact ⟨‖a‖ + t * ‖b‖, a, b, hab, rfl⟩
  have hbdd : BddBelow S := ⟨0, by rintro _ ⟨a, b, -, rfl⟩; positivity⟩
  refine le_antisymm (le_csInf hne fun _ ⟨a, b, hab, hr⟩ ↦
    hr ▸ TauCeti.CompatibleCouple.kFunctional_le ht hab) ?_
  rw [kFunctional_def, TauCeti.CompatibleCouple.le_kFunctional_iff ht]
  exact fun a b hab ↦ csInf_le hbdd ⟨a, b, hab, rfl⟩
/-- Infimum formula `‖u‖_{X + Y} = sInf {‖a‖ + ‖b‖ | fstToSum a + sndToSum b = u}`. -/
theorem norm_sumSpace_eq_sInf (u : C.SumSpace) :
    ‖u‖ = sInf {r : ℝ | ∃ (a : X) (b : Y), C.fstToSum a + C.sndToSum b = u ∧ ‖a‖ + ‖b‖ = r} := by
  rw [← TauCeti.CompatibleCouple.kFunctional_one u, ← C.kFunctional_def,
    C.kFunctional_eq_sInf zero_le_one]; simp only [one_mul]

/-! #### Quaternionic real interpolation spaces $(X, Y)_{\theta, p}$ -/

/-- Extended `K`-method norm homogeneity `‖u <• s‖_{θ, p} = ‖s‖ₑ * ‖u‖_{θ, p}`. -/
theorem kMethodENorm_op_smul (θ : ℝ) (p : ℝ≥0∞) (u : C.SumSpace) (s : ℍ) :
    C.realCouple.kMethodENorm θ p (u <• s) = ‖s‖ₑ * C.realCouple.kMethodENorm θ p u := by
  have hae : (fun t : ℝ ↦ t ^ (-θ) * C.realCouple.kFunctional t (u <• s)) =ᵐ[TauCeti.multHaar]
      ‖s‖ • fun t : ℝ ↦ t ^ (-θ) * C.realCouple.kFunctional t u := by
    filter_upwards [TauCeti.ae_pos_multHaar] with t ht
    rw [← C.kFunctional_def, C.kFunctional_op_smul ht.le, C.kFunctional_def, Pi.smul_apply,
      smul_eq_mul]; ring
  rw [TauCeti.CompatibleCouple.kMethodENorm_def, eLpNorm_congr_ae hae, eLpNorm_const_smul,
    eNorm_norm, TauCeti.CompatibleCouple.kMethodENorm_def]
private theorem op_smul_mem_kMethod_aux {θ : ℝ} {p : ℝ≥0∞} {u : C.SumSpace}
    (hu : u ∈ C.realCouple.kMethod θ p) (s : ℍ) : u <• s ∈ C.realCouple.kMethod θ p := by
  rw [TauCeti.CompatibleCouple.mem_kMethod_iff, C.kMethodENorm_op_smul]
  exact ENNReal.mul_lt_top eNorm_lt_top (TauCeti.CompatibleCouple.mem_kMethod_iff.mp hu)
/-- The quaternionic real interpolation space $(X, Y)_{\theta, p}$. -/
abbrev InterpSpace (θ : ℝ) (p : ℝ≥0∞) : Type _ := C.realCouple.KMethodSpace θ p
/-- Completeness of $(X, Y)_{\theta, p}$ (`p ∈ [1, ∞]`) for right Banach spaces $X, Y$. -/
theorem completeSpace_interpSpace [CompleteSpace X] [CompleteSpace Y] [T2Space Z]
    (θ : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] : CompleteSpace (C.InterpSpace θ p) := inferInstance
instance instSMulQuatInterp (θ : ℝ) (p : ℝ≥0∞) : SMul ℍᵐᵒᵖ (C.InterpSpace θ p) where
  smul q u := TauCeti.CompatibleCouple.KMethodSpace.mk
    ((TauCeti.CompatibleCouple.KMethodSpace.toSumₗ u) <• q.unop)
    (by exact op_smul_mem_kMethod_aux C (TauCeti.CompatibleCouple.KMethodSpace.toSumₗ_mem u) q.unop)
@[simp, grind =] theorem toSumₗ_smul_quatOp {θ : ℝ} {p : ℝ≥0∞} (q : ℍᵐᵒᵖ) (u : C.InterpSpace θ p) :
    TauCeti.CompatibleCouple.KMethodSpace.toSumₗ (q • u) =
      q • TauCeti.CompatibleCouple.KMethodSpace.toSumₗ u :=
  TauCeti.CompatibleCouple.KMethodSpace.toSumₗ_mk _ _
@[grind =] theorem toSumₗ_op_smul {θ : ℝ} {p : ℝ≥0∞} (u : C.InterpSpace θ p) (s : ℍ) :
    TauCeti.CompatibleCouple.KMethodSpace.toSumₗ (u <• s) =
      (TauCeti.CompatibleCouple.KMethodSpace.toSumₗ u) <• s :=
  C.toSumₗ_smul_quatOp (MulOpposite.op s) u
instance instModuleQuatInterp (θ : ℝ) (p : ℝ≥0∞) : Module ℍᵐᵒᵖ (C.InterpSpace θ p) where
  one_smul u := by exact TauCeti.CompatibleCouple.KMethodSpace.ext (by simp)
  mul_smul a b u := by exact TauCeti.CompatibleCouple.KMethodSpace.ext (by simp [mul_smul])
  smul_zero _ := by exact TauCeti.CompatibleCouple.KMethodSpace.ext (by simp)
  smul_add q u v := by exact TauCeti.CompatibleCouple.KMethodSpace.ext (by simp [smul_add])
  add_smul a b u := by exact TauCeti.CompatibleCouple.KMethodSpace.ext (by simp [add_smul])
  zero_smul u := by exact TauCeti.CompatibleCouple.KMethodSpace.ext (by simp)
instance instIsScalarTowerInterp (θ : ℝ) (p : ℝ≥0∞) :
    IsScalarTower ℝ ℍᵐᵒᵖ (C.InterpSpace θ p) where
  smul_assoc r q u := by exact TauCeti.CompatibleCouple.KMethodSpace.ext (by simp [smul_assoc])
instance instNormSMulClassInterp [T2Space Z] (θ : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    NormSMulClass ℍᵐᵒᵖ (C.InterpSpace θ p) where
  norm_smul q u := by
    obtain ⟨s, rfl⟩ := MulOpposite.op_surjective q
    rw [TauCeti.CompatibleCouple.KMethodSpace.norm_def,
      TauCeti.CompatibleCouple.KMethodSpace.norm_def, toSumₗ_op_smul, C.kMethodENorm_op_smul,
      ENNReal.toReal_mul, toReal_eNorm, MulOpposite.norm_op]
theorem norm_interpSpace_def [T2Space Z] {θ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : C.InterpSpace θ p) :
    ‖u‖ = (eLpNorm (fun t ↦ t ^ (-θ) * C.kFunctional t
      (TauCeti.CompatibleCouple.KMethodSpace.toSumₗ u)) p TauCeti.multHaar).toReal := by
  rw [TauCeti.CompatibleCouple.KMethodSpace.norm_def, TauCeti.CompatibleCouple.kMethodENorm_def]
  rfl
theorem norm_interpSpace_op_smul [T2Space Z] {θ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : C.InterpSpace θ p) (s : ℍ) : ‖u <• s‖ = ‖u‖ * ‖s‖ := norm_op_smul u s
end SumAndK
end Basic

/-! ### 4. Structural Properties of Quaternionic Interpolation Spaces -/

section Properties
variable {X Y Z : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [Module ℍᵐᵒᵖ X] [NormSMulClass ℍᵐᵒᵖ X]
  [IsScalarTower ℝ ℍᵐᵒᵖ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Module ℍᵐᵒᵖ Y] [NormSMulClass ℍᵐᵒᵖ Y]
  [IsScalarTower ℝ ℍᵐᵒᵖ Y]
  [AddCommGroup Z] [Module ℝ Z] [Module ℍᵐᵒᵖ Z] [IsScalarTower ℝ ℍᵐᵒᵖ Z]
  [TopologicalSpace Z] [ContinuousAdd Z] [T2Space Z] (C : QuatCompatibleCouple X Y Z)
/-- Continuous right `ℍ`-linear inclusion `(X, Y)_{θ, p} →L[ℍᵐᵒᵖ] X + Y`. -/
def toSum (θ : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] : C.InterpSpace θ p →L[ℍᵐᵒᵖ] C.SumSpace :=
  mkQuatCLM (X := C.InterpSpace θ p) (Y := C.SumSpace) TauCeti.CompatibleCouple.KMethodSpace.toSum
    (by intro _ _; simp)
@[grind =] theorem toSum_apply {θ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : C.InterpSpace θ p) :
    C.toSum θ p u = TauCeti.CompatibleCouple.KMethodSpace.toSumₗ u :=
  TauCeti.CompatibleCouple.KMethodSpace.toSum_apply u
theorem toSum_injective (θ : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] : Function.Injective (C.toSum θ p) :=
  TauCeti.CompatibleCouple.KMethodSpace.toSum_injective
/-- Continuous right `ℍ`-linear inclusion `X ∩ Y →L[ℍᵐᵒᵖ] (X, Y)_{θ, p}` (`θ ∈ (0, 1)`). -/
def ofInter (θ : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hθ : θ ∈ Ioo 0 1) :
    C.InterSpace →L[ℍᵐᵒᵖ] C.InterpSpace θ p :=
  mkQuatCLM (X := C.InterSpace) (Y := C.InterpSpace θ p)
    (TauCeti.CompatibleCouple.KMethodSpace.ofInter θ p hθ) (by
      intro x s
      exact map_op_smul_of_injective (C.toSum_injective θ p)
        (fun u t ↦ (C.toSum θ p).map_smul (MulOpposite.op t) u)
        (fun a t ↦ (C.fstToSum.comp C.interFst).map_smul (MulOpposite.op t) a)
        (fun a ↦ by
          rw [toSum_apply, TauCeti.CompatibleCouple.KMethodSpace.toSumₗ_ofInter hθ a]; rfl) x s)
@[simp, grind =] theorem toSum_ofInter {θ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hθ : θ ∈ Ioo 0 1)
    (x : C.InterSpace) : C.toSum θ p (C.ofInter θ p hθ x) = C.fstToSum (C.interFst x) := by
  simp [toSum_apply, ofInter, fstToSum_apply,
    TauCeti.CompatibleCouple.KMethodSpace.toSumₗ_ofInter hθ x]
theorem ofInter_injective {θ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hθ : θ ∈ Ioo 0 1) :
    Function.Injective (C.ofInter θ p hθ) := fun _ _ h ↦
  C.interFst_injective <| C.realCouple.fstToSum_injective <| by
    have hsum := congrArg (C.toSum θ p) h
    rwa [toSum_ofInter, toSum_ofInter, fstToSum_apply, fstToSum_apply] at hsum
/-- **Secondary-exponent embedding**: `(X, Y)_{θ, p} →L[ℍᵐᵒᵖ] (X, Y)_{θ, q}` for `1 ≤ p ≤ q`. -/
def interpInclusion (θ : ℝ) {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q) :
    C.InterpSpace θ p →L[ℍᵐᵒᵖ] C.InterpSpace θ q :=
  mkQuatCLM (X := C.InterpSpace θ p) (Y := C.InterpSpace θ q)
    (TauCeti.CompatibleCouple.KMethodSpace.inclusion hpq) (by
      intro u s
      exact map_op_smul_of_injective (C.toSum_injective θ q)
        (fun v t ↦ (C.toSum θ q).map_smul (MulOpposite.op t) v)
        (fun v t ↦ (C.toSum θ p).map_smul (MulOpposite.op t) v)
        (fun _ ↦ by simp [toSum_apply]) u s)
@[simp, grind =] theorem toSum_interpInclusion {θ : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p ≤ q) (u : C.InterpSpace θ p) :
    C.toSum θ q (C.interpInclusion θ hpq u) = C.toSum θ p u := by
  simp [toSum_apply, interpInclusion]
theorem interpInclusion_injective (θ : ℝ) {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p ≤ q) : Function.Injective (C.interpInclusion θ hpq) :=
  TauCeti.CompatibleCouple.KMethodSpace.inclusion_injective hpq
@[simp, grind =] theorem interpInclusion_ofInter {θ : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p ≤ q) (hθ : θ ∈ Ioo 0 1) (x : C.InterSpace) :
    C.interpInclusion θ hpq (C.ofInter θ p hθ x) = C.ofInter θ q hθ x :=
  C.toSum_injective θ q (by rw [toSum_interpInclusion, toSum_ofInter, toSum_ofInter])
/-- Swapped quaternionic compatible couple `(Y, X)` in `Z`. -/
def symm : QuatCompatibleCouple Y X Z where
  realCouple := C.realCouple.symm
  embed₀_op_smul y s := by simpa using C.embed₁_op_smul y s
  embed₁_op_smul x s := by simpa using C.embed₀_op_smul x s
omit [ContinuousAdd Z] [T2Space Z] in
@[simp, grind =] theorem symm_realCouple : C.symm.realCouple = C.realCouple.symm := rfl
/-- Right `ℍ`-linear isometric equivalence `X + Y ≃ₗᵢ[ℍᵐᵒᵖ] Y + X`. -/
def sumSpaceSymm : C.SumSpace ≃ₗᵢ[ℍᵐᵒᵖ] C.symm.SumSpace :=
  mkQuatLIE (X := C.SumSpace) (Y := C.symm.SumSpace) C.realCouple.sumSpaceSymm (by
    intro u s
    exact map_op_smul_of_injective C.symm.sumSpaceEmbed_injective
      (fun b t ↦ C.symm.sumSpaceEmbed.map_smul (MulOpposite.op t) b)
      (fun a t ↦ C.sumSpaceEmbed.map_smul (MulOpposite.op t) a)
      (fun a ↦ C.realCouple.sumSpaceEmbed_sumSpaceSymm a) u s)
/-- **Couple symmetry with equal norms**: `(X, Y)_{θ, p} ≃ₗᵢ[ℍᵐᵒᵖ] (Y, X)_{1 - θ, p}`. -/
def interpSymmEquiv (θ : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    C.InterpSpace θ p ≃ₗᵢ[ℍᵐᵒᵖ] C.symm.InterpSpace (1 - θ) p :=
  mkQuatLIE (X := C.InterpSpace θ p) (Y := C.symm.InterpSpace (1 - θ) p)
    (TauCeti.CompatibleCouple.KMethodSpace.symmEquiv C.realCouple) (by
      intro u s
      exact map_op_smul_of_injective (C.symm.toSum_injective (1 - θ) p)
        (fun b t ↦ (C.symm.toSum (1 - θ) p).map_smul (MulOpposite.op t) b)
        (g := fun a ↦ C.sumSpaceSymm (C.toSum θ p a))
        (fun a t ↦ by rw [(C.toSum θ p).map_smul, C.sumSpaceSymm.map_smul])
        (fun a ↦ TauCeti.CompatibleCouple.KMethodSpace.toSum_symmEquiv C.realCouple a) u s)
@[grind =] theorem norm_interpSymmEquiv (θ : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (u : C.InterpSpace θ p) : ‖C.interpSymmEquiv θ p u‖ = ‖u‖ :=
  (C.interpSymmEquiv θ p).norm_map u
variable (X) in
/-- Diagonal quaternionic compatible couple `(X, X)` in `X`. -/
def refl : QuatCompatibleCouple X X X where
  realCouple := TauCeti.CompatibleCouple.refl ℝ X
  embed₀_op_smul _ _ := by simp
  embed₁_op_smul _ _ := by simp
@[simp, grind =] theorem refl_realCouple :
    (refl X).realCouple = TauCeti.CompatibleCouple.refl ℝ X := rfl
variable (X) in
/-- Diagonal `ℝ`-linear map `X →ₗ[ℝ] (refl X).InterSpace`. -/
def reflDiagInterₗ : X →ₗ[ℝ] (refl X).InterSpace where
  toFun x := ⟨(x, x), by
    rw [TauCeti.CompatibleCouple.mem_inter_iff]
    simp [refl_realCouple]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
@[simp, grind =] theorem reflDiagInterₗ_val (x : X) :
    (reflDiagInterₗ X x : X × X) = (x, x) := rfl
variable (X) in
/-- Diagonal `ℝ`-linear isometric inclusion `X →L[ℝ] (refl X).InterSpace`. -/
def reflDiagInter : X →L[ℝ] (refl X).InterSpace :=
  (reflDiagInterₗ X).mkContinuous 1 fun x ↦ by
    rw [(refl X).realCouple.norm_inter (reflDiagInterₗ X x), reflDiagInterₗ_val, max_self, one_mul]
@[simp, grind =] theorem reflDiagInter_fst (x : X) : (reflDiagInter X x : X × X).1 = x := by
  rw [reflDiagInter, LinearMap.mkContinuous_apply, reflDiagInterₗ_val]
/-- **Diagonal identification with equivalent norms**: `(X, X)_{θ, p} ≃L[ℍᵐᵒᵖ] X` (`θ ∈ (0, 1)`). -/
def interpReflEquiv {θ : ℝ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (hθ : θ ∈ Ioo 0 1) :
    (refl X).InterpSpace θ p ≃L[ℍᵐᵒᵖ] X :=
  let fwd : (refl X).InterpSpace θ p →L[ℝ] X :=
    (refl X).realCouple.sumSpaceEmbed.comp (toRealCLM ((refl X).toSum θ p))
  let bwd : X →L[ℝ] (refl X).InterpSpace θ p :=
    (toRealCLM ((refl X).ofInter θ p hθ)).comp (reflDiagInter X)
  have hfb : Function.LeftInverse bwd fwd := fun u ↦ (refl X).toSum_injective θ p <| by
    have hb : bwd (fwd u) = (refl X).ofInter θ p hθ (reflDiagInter X
        ((refl X).realCouple.sumSpaceEmbed ((refl X).toSum θ p u))) := rfl
    rw [hb, (refl X).toSum_ofInter hθ]
    refine (refl X).realCouple.sumSpace_ext ?_
    rw [fstToSum_apply, interFst_apply, reflDiagInter_fst,
      TauCeti.CompatibleCouple.sumSpaceEmbed_fstToSum]
    simp [refl_realCouple]
  have hbf : Function.RightInverse bwd fwd := fun x ↦ by
    have hf : fwd (bwd x) = (refl X).realCouple.sumSpaceEmbed
        ((refl X).toSum θ p ((refl X).ofInter θ p hθ (reflDiagInter X x))) := rfl
    rw [hf, (refl X).toSum_ofInter hθ, fstToSum_apply, interFst_apply, reflDiagInter_fst,
      TauCeti.CompatibleCouple.sumSpaceEmbed_fstToSum]
    simp [refl_realCouple]
  mkQuatCLE (X := (refl X).InterpSpace θ p) (Y := X)
    (ContinuousLinearEquiv.equivOfInverse fwd bwd hfb hbf)
    (by
      intro u s
      change (refl X).sumSpaceEmbed ((refl X).toSum θ p (u <• s)) =
        (refl X).sumSpaceEmbed ((refl X).toSum θ p u) <• s
      rw [((refl X).toSum θ p).map_smul, (refl X).sumSpaceEmbed.map_smul])
@[simp, grind =] theorem interpReflEquiv_apply {θ : ℝ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (hθ : θ ∈ Ioo 0 1)
    (u : (refl X).InterpSpace θ p) :
    interpReflEquiv (X := X) p hθ u = (refl X).sumSpaceEmbed ((refl X).toSum θ p u) := rfl
@[simp, grind =] theorem interpReflEquiv_symm_apply {θ : ℝ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hθ : θ ∈ Ioo 0 1) (x : X) :
    (interpReflEquiv (X := X) p hθ).symm x = (refl X).ofInter θ p hθ (reflDiagInter X x) := rfl
theorem norm_interpReflEquiv {θ : ℝ} (p : ℝ≥0∞) [hq : Fact (1 ≤ p)] (hθ : θ ∈ Ioo 0 1)
    (u : (refl X).InterpSpace θ p) :
    ‖interpReflEquiv (X := X) p hθ u‖ =
      (TauCeti.CompatibleCouple.kMethodConst θ p).toReal⁻¹ * ‖u‖ := by
  have hpos : 0 < (TauCeti.CompatibleCouple.kMethodConst θ p).toReal :=
    ENNReal.toReal_pos
      (TauCeti.CompatibleCouple.kMethodConst_ne_zero θ (zero_lt_one.trans_le hq.out).ne')
      (TauCeti.CompatibleCouple.kMethodConst_lt_top hθ p).ne
  have heq : interpReflEquiv (X := X) p hθ u =
      (TauCeti.CompatibleCouple.refl ℝ X).sumSpaceEmbed
        (TauCeti.CompatibleCouple.KMethodSpace.toSumₗ u) := by
    rw [interpReflEquiv_apply, (refl X).toSum_apply]; rfl
  have hnr : ‖u‖ = (TauCeti.CompatibleCouple.kMethodConst θ p).toReal *
      ‖TauCeti.CompatibleCouple.KMethodSpace.toSumₗ u‖ :=
    TauCeti.CompatibleCouple.KMethodSpace.norm_refl u
  have hse : ‖(TauCeti.CompatibleCouple.refl ℝ X).sumSpaceEmbed
      (TauCeti.CompatibleCouple.KMethodSpace.toSumₗ u)‖ =
      ‖TauCeti.CompatibleCouple.KMethodSpace.toSumₗ u‖ :=
    TauCeti.CompatibleCouple.norm_refl_sumSpaceEmbed _
  rw [heq, hse, hnr, inv_mul_cancel_left₀ hpos.ne']
theorem norm_interpReflEquiv_symm {θ : ℝ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (hθ : θ ∈ Ioo 0 1) (x : X) :
    ‖(interpReflEquiv (X := X) p hθ).symm x‖ =
      (TauCeti.CompatibleCouple.kMethodConst θ p).toReal * ‖x‖ := by
  set v : (refl X).InterpSpace θ p := (interpReflEquiv (X := X) p hθ).symm x
  have heq : TauCeti.CompatibleCouple.KMethodSpace.toSumₗ v = (refl X).fstToSum x := by
    rw [← (refl X).toSum_apply, show v = (interpReflEquiv (X := X) p hθ).symm x from rfl,
      interpReflEquiv_symm_apply, (refl X).toSum_ofInter hθ, interFst_apply, reflDiagInter_fst]
  have hnr : ‖v‖ = (TauCeti.CompatibleCouple.kMethodConst θ p).toReal *
      ‖TauCeti.CompatibleCouple.KMethodSpace.toSumₗ v‖ :=
    TauCeti.CompatibleCouple.KMethodSpace.norm_refl v
  have hfx : ‖(refl X).fstToSum x‖ = ‖x‖ := by
    rw [fstToSum_apply]
    have hse : ‖(TauCeti.CompatibleCouple.refl ℝ X).sumSpaceEmbed
        ((refl X).realCouple.fstToSum x)‖ = ‖(refl X).realCouple.fstToSum x‖ :=
      TauCeti.CompatibleCouple.norm_refl_sumSpaceEmbed _
    have hid : (TauCeti.CompatibleCouple.refl ℝ X).sumSpaceEmbed
        ((refl X).realCouple.fstToSum x) = x := by
      change (refl X).realCouple.sumSpaceEmbed ((refl X).realCouple.fstToSum x) = x
      rw [TauCeti.CompatibleCouple.sumSpaceEmbed_fstToSum]; simp [refl_realCouple]
    exact hse.symm.trans (congrArg norm hid)
  rw [hnr, heq, hfx]
/-- **Collapse under trivial intersection** (submodule form): `X ∩ Y = ⊥ → (X, Y)_{θ, p} = ⊥`. -/
theorem kMethod_eq_bot_of_inter_eq_bot {θ : ℝ} (hθ : θ ∈ Ioo 0 1) {p : ℝ≥0∞} (hp : p ≠ 0)
    (hinter : C.realCouple.inter = ⊥) : C.realCouple.kMethod θ p = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro u hu
  obtain ⟨v, hv, -⟩ := TauCeti.CompatibleCouple.exists_isJRep_jFunctional_le hθ hp hu
  rw [TauCeti.CompatibleCouple.isJRep_iff] at hv
  have hv0 : (fun m : ℤ ↦ C.realCouple.fstToSum (C.realCouple.interFst (v m))) = 0 := by
    ext m; set q : X × Y := (v m).1
    have hmem : q ∈ C.realCouple.inter := (v m).2
    rw [hinter, Submodule.mem_bot] at hmem; simp [show v m = 0 from Subtype.ext hmem]
  exact (hv0 ▸ hv).unique hasSum_zero
/-- **Collapse under trivial intersection**: `Subsingleton C.InterSpace → Subsingleton
(C.InterpSpace θ p)`. -/
theorem subsingleton_interpSpace_of_subsingleton_inter {θ : ℝ} (hθ : θ ∈ Ioo 0 1)
    (p : ℝ≥0∞) [hp : Fact (1 ≤ p)] (hsub : Subsingleton C.InterSpace) :
    Subsingleton (C.InterpSpace θ p) := by
  have hinter : C.realCouple.inter = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro x hx; exact congrArg Subtype.val (hsub.elim ⟨x, hx⟩ 0)
  have hbot := C.kMethod_eq_bot_of_inter_eq_bot hθ (zero_lt_one.trans_le hp.out).ne' hinter
  refine ⟨fun u v ↦ TauCeti.CompatibleCouple.KMethodSpace.ext ?_⟩
  have hu := (Submodule.mem_bot ℝ).mp (hbot ▸ TauCeti.CompatibleCouple.KMethodSpace.toSumₗ_mem u)
  have hv := (Submodule.mem_bot ℝ).mp (hbot ▸ TauCeti.CompatibleCouple.KMethodSpace.toSumₗ_mem v)
  rw [hu, hv]
/-- **Ordered-couple embedding**: if `Y ↪ X` inside `Z` (`C.embed₀ ∘ j = C.embed₁`) and
`0 < η < θ < 1`, then `(X, Y)_{θ, p} ↪ (X, Y)_{η, q}` for all `p, q ∈ [1, ∞]`. -/
def orderedInclusion (j : Y →L[ℍᵐᵒᵖ] X) (hj : ∀ y : Y, C.embed₀ (j y) = C.embed₁ y)
    {θ η : ℝ} (hη : 0 < η) (hθ : θ < 1) (hηθ : η < θ)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [hq : Fact (1 ≤ q)] :
    C.InterpSpace θ p →L[ℍᵐᵒᵖ] C.InterpSpace η q :=
  let πX : C.SumSpace →L[ℝ] X := C.realCouple.sumLift (ContinuousLinearMap.id ℝ X) (toRealCLM j)
    (by
      intro x; refine C.realCouple.embed₀_injective ?_
      exact (C.realCouple.embed₀_interFst x).trans (hj (C.realCouple.interSnd x)).symm)
  let c_p := (TauCeti.CompatibleCouple.kMethodConst θ p).toReal⁻¹
  let c_q := (TauCeti.CompatibleCouple.kMethodConst (η / θ) q).toReal
  let M := (1 + ‖πX‖) * c_p * θ ^ (-q.toReal⁻¹) * c_q
  have hENorm : ∀ u : C.InterpSpace θ p,
      C.realCouple.kMethodENorm η q (TauCeti.CompatibleCouple.KMethodSpace.toSumₗ u) ≤
        ENNReal.ofReal (M * ‖u‖) := by
    intro u
    have hθ_pos : 0 < θ := hη.trans hηθ
    have hdiv_mem : η / θ ∈ Ioo 0 1 := ⟨div_pos hη hθ_pos, (div_lt_one hθ_pos).2 hηθ⟩
    have hfst_πX (w : C.SumSpace) : C.realCouple.fstToSum (πX w) = w := by
      obtain ⟨a, b, rfl⟩ := C.realCouple.exists_fstToSum_add_sndToSum_eq w
      refine C.realCouple.sumSpace_ext ?_
      have ha : πX (C.realCouple.fstToSum a) = a := C.realCouple.sumLift_fstToSum _ _ _ a
      have hb : πX (C.realCouple.sndToSum b) = j b := C.realCouple.sumLift_sndToSum _ _ _ b
      rw [TauCeti.CompatibleCouple.sumSpaceEmbed_fstToSum, map_add, ha, hb, map_add, map_add,
        TauCeti.CompatibleCouple.sumSpaceEmbed_fstToSum,
        TauCeti.CompatibleCouple.sumSpaceEmbed_sndToSum]
      exact congrArg (C.realCouple.embed₀ a + ·) (hj b)
    set w := TauCeti.CompatibleCouple.KMethodSpace.toSumₗ u
    set A := (1 + ‖πX‖) * c_p * ‖u‖
    have hA0 : 0 ≤ A := by positivity
    have hpt (t : ℝ) (ht : 0 < t) :
        t ^ (-η) * C.realCouple.kFunctional t w ≤
          A * ((t ^ θ) ^ (-(η / θ)) * min 1 (t ^ θ)) := by
      have hpow : (t ^ θ) ^ (-(η / θ)) = t ^ (-η) := by
        rw [← Real.rpow_mul ht.le, mul_neg, mul_div_cancel₀ _ hθ_pos.ne']
      rcases le_total t 1 with ht1 | ht1
      · rw [min_eq_right (Real.rpow_le_one ht.le ht1 hθ_pos.le), hpow, ← Real.rpow_add ht,
          show -η + θ = θ - η by ring,
          show t ^ (-η) * C.realCouple.kFunctional t w =
            t ^ (θ - η) * (t ^ (-θ) * C.realCouple.kFunctional t w) by
            rw [← mul_assoc, ← Real.rpow_add ht, show θ - η + -θ = -η by ring], mul_comm A]
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg ht.le _)
        exact (TauCeti.CompatibleCouple.KMethodSpace.rpow_mul_kFunctional_le_norm u ht).trans
          (by dsimp [A, c_p]; nlinarith [norm_nonneg πX, norm_nonneg u, show 0 ≤ c_p by positivity])
      · rw [min_eq_left (Real.one_le_rpow ht1 hθ_pos.le), mul_one, hpow, mul_comm A]
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg ht.le _)
        have hk : C.realCouple.kFunctional t w ≤ ‖πX‖ * (c_p * ‖u‖) :=
          calc C.realCouple.kFunctional t w
              = C.realCouple.kFunctional t (C.realCouple.fstToSum (πX w)) := by rw [hfst_πX]
            _ ≤ ‖πX w‖ := C.realCouple.kFunctional_fstToSum_le ht.le (πX w)
            _ ≤ ‖πX‖ * ‖w‖ := πX.le_opNorm w
            _ ≤ ‖πX‖ * (c_p * ‖u‖) := mul_le_mul_of_nonneg_left
                (TauCeti.CompatibleCouple.KMethodSpace.norm_toSumₗ_le u) (norm_nonneg πX)
        exact hk.trans (by dsimp [A, c_p]; nlinarith [norm_nonneg u, show 0 ≤ c_p by positivity])
    have hmeas : AEStronglyMeasurable (fun s : ℝ ↦ s ^ (-(η / θ)) * min 1 s) TauCeti.multHaar :=
      ContinuousOn.aestronglyMeasurable_multHaar <|
        (continuousOn_id.rpow_const fun _ hs ↦ Or.inl (ne_of_gt hs)).mul
          (continuous_const.min continuous_id).continuousOn
    calc C.realCouple.kMethodENorm η q w
        ≤ eLpNorm (A • fun t : ℝ ↦ (t ^ θ) ^ (-(η / θ)) * min 1 (t ^ θ)) q TauCeti.multHaar :=
          TauCeti.CompatibleCouple.kMethodENorm_le_eLpNorm_of_le hpt
      _ = ENNReal.ofReal A * (ENNReal.ofReal (θ ^ (-q.toReal⁻¹)) *
            TauCeti.CompatibleCouple.kMethodConst (η / θ) q) := by
          rw [eLpNorm_const_smul, Real.eNorm_of_nonneg hA0,
            TauCeti.eLpNorm_rpow_multHaar hθ_pos.ne' (zero_lt_one.trans_le hq.out).ne' hmeas,
            abs_of_pos hθ_pos, TauCeti.CompatibleCouple.kMethodConst_def]
      _ = ENNReal.ofReal (M * ‖u‖) := by
          have hcq_fin := (TauCeti.CompatibleCouple.kMethodConst_lt_top hdiv_mem q).ne
          rw [← ENNReal.ofReal_toReal hcq_fin, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul hA0]
          congr 1; dsimp [A, M, c_q]; ring
  let F : C.InterpSpace θ p →L[ℝ] C.InterpSpace η q := LinearMap.mkContinuous
    { toFun := fun u ↦ TauCeti.CompatibleCouple.KMethodSpace.mk
        (TauCeti.CompatibleCouple.KMethodSpace.toSumₗ u)
        (TauCeti.CompatibleCouple.mem_kMethod_iff.2
          ((hENorm u).trans_lt ENNReal.ofReal_lt_top)),
      map_add' := fun _ _ ↦ TauCeti.CompatibleCouple.KMethodSpace.ext
        (by simp [TauCeti.CompatibleCouple.KMethodSpace.toSumₗ_mk]),
      map_smul' := fun _ _ ↦ TauCeti.CompatibleCouple.KMethodSpace.ext
        (by simp [TauCeti.CompatibleCouple.KMethodSpace.toSumₗ_mk]) }
    M (by
      intro u
      have hM0 : 0 ≤ M := by have := hη.trans hηθ; positivity
      change ‖TauCeti.CompatibleCouple.KMethodSpace.mk _ _‖ ≤ M * ‖u‖
      rw [TauCeti.CompatibleCouple.KMethodSpace.norm_mk]
      exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hM0 (norm_nonneg u)) (hENorm u))
  mkQuatCLM (X := C.InterpSpace θ p) (Y := C.InterpSpace η q) F (by
    intro u s; refine TauCeti.CompatibleCouple.KMethodSpace.ext ?_
    change TauCeti.CompatibleCouple.KMethodSpace.toSumₗ (F (u <• s)) =
      TauCeti.CompatibleCouple.KMethodSpace.toSumₗ (F u <• s)
    simp [F, TauCeti.CompatibleCouple.KMethodSpace.toSumₗ_mk])
@[simp, grind =] theorem toSum_orderedInclusion (j : Y →L[ℍᵐᵒᵖ] X)
    (hj : ∀ y, C.embed₀ (j y) = C.embed₁ y) {θ η : ℝ} (hη : 0 < η) (hθ : θ < 1) (hηθ : η < θ)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (u : C.InterpSpace θ p) :
    C.toSum η q (C.orderedInclusion j hj hη hθ hηθ p q u) = C.toSum θ p u := by
  rw [toSum_apply, toSum_apply]
  exact TauCeti.CompatibleCouple.KMethodSpace.toSumₗ_mk _ _
theorem orderedInclusion_injective (j : Y →L[ℍᵐᵒᵖ] X) (hj : ∀ y, C.embed₀ (j y) = C.embed₁ y)
    {θ η : ℝ} (hη : 0 < η) (hθ : θ < 1) (hηθ : η < θ)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    Function.Injective (C.orderedInclusion j hj hη hθ hηθ p q) := fun _ _ h ↦
  TauCeti.CompatibleCouple.KMethodSpace.ext <| by
    have hsum := congrArg (C.toSum η q) h
    rwa [toSum_orderedInclusion, toSum_orderedInclusion, toSum_apply, toSum_apply] at hsum
/-- **Density of $X \cap Y$ in $(X, Y)_{\theta, p}$ for finite $p < \infty$.** -/
theorem denseRange_ofInter {θ : ℝ} (hθ : θ ∈ Ioo 0 1) {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) : DenseRange (C.ofInter θ p hθ) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp.out).ne'
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  intro u; rw [Metric.mem_closure_iff]; intro ε hε
  obtain ⟨v, hv_rep, hv_le⟩ := TauCeti.CompatibleCouple.exists_isJRep_jFunctional_le hθ hp0
    (TauCeti.CompatibleCouple.KMethodSpace.toSumₗ_mem u)
  set a : ℤ → ℝ := fun m ↦ (2 : ℝ) ^ (-θ * (m : ℝ)) *
    C.realCouple.jFunctional ((2 : ℝ) ^ (m : ℝ)) (v m)
  have ha0 (m : ℤ) : 0 ≤ a m :=
    mul_nonneg (by positivity) (TauCeti.CompatibleCouple.jFunctional_nonneg _)
  have hap0 (m : ℤ) : 0 ≤ a m ^ p.toReal := Real.rpow_nonneg (ha0 m) _
  have hj_fin : C.realCouple.jSeqENorm θ p v < ∞ := by
    have hdom : C.realCouple.jSeqENorm θ p v ≤ ENNReal.ofReal 4 *
        eLpNorm (fun m : ℤ ↦ (2 : ℝ) ^ (-θ * (m : ℝ)) *
          C.realCouple.kFunctional ((2 : ℝ) ^ (m : ℝ))
            (TauCeti.CompatibleCouple.KMethodSpace.toSumₗ u)) p Measure.count := by
      rw [TauCeti.CompatibleCouple.jSeqENorm_def,
        (Real.eNorm_of_nonneg (by positivity) : ‖(4 : ℝ)‖ₑ = ENNReal.ofReal 4).symm,
        ← eLpNorm_const_smul]
      refine eLpNorm_mono_ae_real .of_discrete (Eventually.of_forall fun m ↦ ?_)
      rw [Real.norm_of_nonneg (ha0 m), Pi.smul_apply, smul_eq_mul]
      exact (mul_le_mul_of_nonneg_left (hv_le m) (by positivity)).trans_eq (by ring)
    exact hdom.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((TauCeti.CompatibleCouple.mem_kMethod_iff_eLpNorm_dyadic_lt_top hp0).mp
        (TauCeti.CompatibleCouple.KMethodSpace.toSumₗ_mem u)))
  have htsum_fin : (∑' m : ℤ, ENNReal.ofReal (a m ^ p.toReal)) < ∞ := by
    rw [TauCeti.CompatibleCouple.jSeqENorm_def, eLpNorm_count_eq_tsum hp0 hp_top,
      ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.2 hr)] at hj_fin
    have hcongr : (∑' m : ℤ, ENNReal.ofReal (a m ^ p.toReal)) = ∑' m : ℤ, ‖a m‖ₑ ^ p.toReal :=
      tsum_congr fun m ↦ by
        rw [Real.eNorm_of_nonneg (ha0 m), ENNReal.ofReal_rpow_of_nonneg (ha0 m) hr.le]
    exact hcongr ▸ hj_fin
  have hsum_real : Summable (fun m : ℤ ↦ a m ^ p.toReal) :=
    (ENNReal.summable_toReal htsum_fin.ne).congr fun m ↦ ENNReal.toReal_ofReal (hap0 m)
  set C_J := 2 * (Real.log 2) ^ p.toReal⁻¹ * (2 : ℝ) ^ |θ| *
    TauCeti.CompatibleCouple.jKernelSum θ
  have hCJ_pos : 0 < C_J := mul_pos (mul_pos (mul_pos two_pos
    (Real.rpow_pos_of_pos (Real.log_pos one_lt_two) _)) (by positivity))
    (TauCeti.CompatibleCouple.jKernelSum_pos hθ)
  have hδ : 0 < (ε / (2 * C_J)) ^ p.toReal := Real.rpow_pos_of_pos (div_pos hε (by positivity)) _
  obtain ⟨s, hs⟩ := eventually_atTop.mp
    ((tendsto_order.mp hsum_real.hasSum).1 _ (sub_lt_self (∑' m : ℤ, a m ^ p.toReal) hδ))
  refine ⟨C.ofInter θ p hθ (∑ m ∈ s, v m), ⟨∑ m ∈ s, v m, rfl⟩, ?_⟩
  classical
  set w : ℤ → C.InterSpace := fun m ↦ if m ∈ s then 0 else v m
  have hw_rep : C.realCouple.IsJRep
      (TauCeti.CompatibleCouple.KMethodSpace.toSumₗ (u - C.ofInter θ p hθ (∑ m ∈ s, v m))) w := by
    rw [TauCeti.CompatibleCouple.isJRep_iff] at hv_rep ⊢
    set f : ℤ → C.SumSpace := fun m ↦ C.realCouple.fstToSum (C.realCouple.interFst (v m))
    have h0 : HasSum (fun m : ℤ ↦ if m ∈ s then f m else 0)
        (∑ m ∈ s, if m ∈ s then f m else 0) :=
      hasSum_sum_of_ne_finset_zero fun m hm ↦ by simp [hm]
    have hfin : HasSum (fun m : ℤ ↦ if m ∈ s then f m else 0) (∑ m ∈ s, f m) := by
      rwa [Finset.sum_congr rfl (g := f) fun m hm ↦ by simp [hm]] at h0
    have hsub := hv_rep.sub hfin
    simp only [map_sub, ofInter, mkQuatCLM_apply,
      TauCeti.CompatibleCouple.KMethodSpace.toSumₗ_ofInter hθ, map_sum]
    exact hsub.congr_fun fun m ↦ by by_cases hm : m ∈ s <;> simp [w, f, hm]
  have hw_seq : C.realCouple.jSeqENorm θ p w ≤ ENNReal.ofReal (ε / (2 * C_J)) := by
    rw [TauCeti.CompatibleCouple.jSeqENorm_def, eLpNorm_count_eq_tsum hp0 hp_top]
    set g : ℤ → ℝ := fun m ↦ if m ∈ s then 0 else a m ^ p.toReal
    have hg0 (m : ℤ) : 0 ≤ g m := by by_cases hm : m ∈ s <;> simp [g, hm, hap0 m]
    have hgle (m : ℤ) : g m ≤ a m ^ p.toReal := by by_cases hm : m ∈ s <;> simp [g, hm, hap0 m]
    have hterm (m : ℤ) :
        ‖(2 : ℝ) ^ (-θ * (m : ℝ)) * C.realCouple.jFunctional ((2 : ℝ) ^ (m : ℝ)) (w m)‖ₑ ^
          p.toReal = ENNReal.ofReal (g m) := by
      by_cases hm : m ∈ s
      · simp [w, g, hm, ENNReal.zero_rpow_of_pos hr]
      · simp only [w, g, hm, ↓reduceIte, a, Real.eNorm_of_nonneg (ha0 m),
          ENNReal.ofReal_rpow_of_nonneg (ha0 m) hr.le]
    simp_rw [hterm]
    have hsum_g : Summable g := hsum_real.of_nonneg_of_le hg0 hgle
    have hg_tsum_nonneg : 0 ≤ ∑' m : ℤ, g m := tsum_nonneg hg0
    rw [← ENNReal.ofReal_tsum_of_nonneg hg0 hsum_g,
      ENNReal.ofReal_rpow_of_nonneg hg_tsum_nonneg (one_div_nonneg.2 hr.le)]
    refine ENNReal.ofReal_le_ofReal ?_
    set gf : ℤ → ℝ := fun m ↦ if m ∈ s then a m ^ p.toReal else 0
    have htail : (∑' m : ℤ, g m) ≤ (ε / (2 * C_J)) ^ p.toReal := by
      have hsum_gf : Summable gf := hsum_real.of_nonneg_of_le
        (fun m ↦ by by_cases hm : m ∈ s <;> simp [gf, hm, hap0 m])
        (fun m ↦ by by_cases hm : m ∈ s <;> simp [gf, hm, hap0 m])
      have hgf_eq : (∑' m : ℤ, gf m) = ∑ m ∈ s, a m ^ p.toReal :=
        (tsum_eq_sum (s := s) fun m hm ↦ by simp [gf, hm]).trans
          (Finset.sum_congr rfl fun m hm ↦ by simp [gf, hm])
      have hsplit : (∑ m ∈ s, a m ^ p.toReal) + (∑' m : ℤ, g m) = ∑' m : ℤ, a m ^ p.toReal := by
        rw [← hgf_eq, ← hsum_gf.tsum_add hsum_g]
        exact tsum_congr fun m ↦ by by_cases hm : m ∈ s <;> simp [gf, g, hm]
      linarith [hs s Subset.rfl]
    exact (Real.rpow_le_rpow hg_tsum_nonneg htail (one_div_nonneg.2 hr.le)).trans_eq
      (by rw [one_div, ← Real.rpow_mul (by positivity), mul_inv_cancel₀ hr.ne', Real.rpow_one])
  have hk_le : ENNReal.ofReal ‖u - C.ofInter θ p hθ (∑ m ∈ s, v m)‖ ≤ ENNReal.ofReal (ε / 2) := by
    rw [TauCeti.CompatibleCouple.KMethodSpace.ofReal_norm]
    refine (TauCeti.CompatibleCouple.kMethodENorm_le_mul_jMethodENorm hθ hp.out _).trans ?_
    refine (mul_le_mul_right ((TauCeti.CompatibleCouple.jMethodENorm_le_of_isJRep hw_rep).trans
      hw_seq) _).trans_eq ?_
    rw [← ENNReal.ofReal_mul hCJ_pos.le]
    exact congrArg ENNReal.ofReal (by have := hCJ_pos.ne'; field_simp)
  rw [dist_eq_norm]
  exact ((ENNReal.ofReal_le_ofReal_iff (half_pos hε).le).mp hk_le).trans_lt (half_lt_self hε)
end Properties

/-! ### 5. Exact Operator Interpolation and Intermediate Space Classes $J_\theta$, $K_\theta$ -/

section OperatorInterp
variable {X Y Z₁ V W Z₂ : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [Module ℍᵐᵒᵖ X] [NormSMulClass ℍᵐᵒᵖ X]
  [IsScalarTower ℝ ℍᵐᵒᵖ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Module ℍᵐᵒᵖ Y]
  [NormSMulClass ℍᵐᵒᵖ Y] [IsScalarTower ℝ ℍᵐᵒᵖ Y] [AddCommGroup Z₁] [Module ℝ Z₁]
  [Module ℍᵐᵒᵖ Z₁] [IsScalarTower ℝ ℍᵐᵒᵖ Z₁] [TopologicalSpace Z₁] [ContinuousAdd Z₁] [T2Space Z₁]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Module ℍᵐᵒᵖ V] [NormSMulClass ℍᵐᵒᵖ V]
  [IsScalarTower ℝ ℍᵐᵒᵖ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [Module ℍᵐᵒᵖ W]
  [NormSMulClass ℍᵐᵒᵖ W] [IsScalarTower ℝ ℍᵐᵒᵖ W] [AddCommGroup Z₂] [Module ℝ Z₂]
  [Module ℍᵐᵒᵖ Z₂] [IsScalarTower ℝ ℍᵐᵒᵖ Z₂] [TopologicalSpace Z₂] [ContinuousAdd Z₂] [T2Space Z₂]
  (C : QuatCompatibleCouple X Y Z₁) (D : QuatCompatibleCouple V W Z₂)
/-- Bounded right `ℍ`-linear operator `(X, Y)_{θ, p} →L[ℍᵐᵒᵖ] (V, W)_{θ, p}` induced by
`T : X + Y →ₗ[ℍᵐᵒᵖ] V + W` with bounded endpoint restrictions `T₀` and `T₁`. -/
def interpMap {θ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (T : C.SumSpace →ₗ[ℍᵐᵒᵖ] D.SumSpace) {T₀ : X →L[ℍᵐᵒᵖ] V} {T₁ : Y →L[ℍᵐᵒᵖ] W}
    (hT₀ : ∀ x : X, T (C.fstToSum x) = D.fstToSum (T₀ x))
    (hT₁ : ∀ y : Y, T (C.sndToSum y) = D.sndToSum (T₁ y)) :
    C.InterpSpace θ p →L[ℍᵐᵒᵖ] D.InterpSpace θ p :=
  mkQuatCLM (X := C.InterpSpace θ p) (Y := D.InterpSpace θ p)
    (TauCeti.CompatibleCouple.KMethodSpace.map (T.restrictScalars ℝ)
      (T₀ := toRealCLM T₀) (T₁ := toRealCLM T₁)
      (by intro x; simpa [fstToSum_apply] using hT₀ x)
      (by intro y; simpa [sndToSum_apply] using hT₁ y)) (by
      intro u s
      exact map_op_smul_of_injective (D.toSum_injective θ p)
        (fun a t ↦ (D.toSum θ p).map_smul (MulOpposite.op t) a)
        (g := fun a ↦ T (C.toSum θ p a))
        (fun a t ↦ by rw [(C.toSum θ p).map_smul, T.map_smul])
        (fun a ↦ by
          rw [toSum_apply, TauCeti.CompatibleCouple.KMethodSpace.toSumₗ_map, ← toSum_apply,
            LinearMap.restrictScalars_apply])
        u s)
@[simp, grind =] theorem toSum_interpMap {θ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (T : C.SumSpace →ₗ[ℍᵐᵒᵖ] D.SumSpace) {T₀ : X →L[ℍᵐᵒᵖ] V} {T₁ : Y →L[ℍᵐᵒᵖ] W}
    (hT₀ : ∀ x, T (C.fstToSum x) = D.fstToSum (T₀ x))
    (hT₁ : ∀ y, T (C.sndToSum y) = D.sndToSum (T₁ y)) (u : C.InterpSpace θ p) :
    D.toSum θ p (interpMap C D T hT₀ hT₁ u) = T (C.toSum θ p u) := by
  rw [toSum_apply, interpMap, mkQuatCLM_apply, TauCeti.CompatibleCouple.KMethodSpace.toSumₗ_map,
    ← toSum_apply, LinearMap.restrictScalars_apply]
/-- **Exact operator interpolation for right quaternionic Banach couples**:
`‖T|_{(X, Y)_{θ, p}}‖ ≤ ‖T₀‖ ^ (1 - θ) * ‖T₁‖ ^ θ` for `θ ∈ (0, 1)` and `p ∈ [1, ∞]`. -/
theorem opNorm_interpMap_le {θ : ℝ} (hθ : θ ∈ Ioo 0 1) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (T : C.SumSpace →ₗ[ℍᵐᵒᵖ] D.SumSpace) {T₀ : X →L[ℍᵐᵒᵖ] V} {T₁ : Y →L[ℍᵐᵒᵖ] W}
    (hT₀ : ∀ x, T (C.fstToSum x) = D.fstToSum (T₀ x))
    (hT₁ : ∀ y, T (C.sndToSum y) = D.sndToSum (T₁ y)) :
    ‖interpMap C D (θ := θ) (p := p) T hT₀ hT₁‖ ≤ ‖T₀‖ ^ (1 - θ) * ‖T₁‖ ^ θ := by
  have hlim : Tendsto (fun ε : ℝ ↦ (‖T₀‖ + ε) ^ (1 - θ) * (‖T₁‖ + ε) ^ θ) (𝓝[>] 0)
      (𝓝 (‖T₀‖ ^ (1 - θ) * ‖T₁‖ ^ θ)) := by
    have hcont : ContinuousAt (fun ε : ℝ ↦ (‖T₀‖ + ε) ^ (1 - θ) * (‖T₁‖ + ε) ^ θ) 0 :=
      (((continuous_const.add continuous_id).continuousAt.rpow_const
        (Or.inr (sub_pos.2 hθ.2).le)).mul
        ((continuous_const.add continuous_id).continuousAt.rpow_const (Or.inr hθ.1.le)))
    simpa only [add_zero] using tendsto_nhdsWithin_of_tendsto_nhds hcont.tendsto
  refine ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ ?_)
  rw [norm_quatCLM_def, interpMap, toRealCLM_mkQuatCLM]
  exact TauCeti.CompatibleCouple.KMethodSpace.opNorm_map_le (T.restrictScalars ℝ)
    (fun x ↦ by simpa [fstToSum_apply] using hT₀ x)
    (fun y ↦ by simpa [sndToSum_apply] using hT₁ y)
    (add_pos_of_nonneg_of_pos (opNorm_nonneg T₀) hε)
    (add_pos_of_nonneg_of_pos (opNorm_nonneg T₁) hε)
    (fun x ↦ (le_opNorm T₀ x).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg x)))
    (fun y ↦ (le_opNorm T₁ y).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg y)))
theorem norm_interpMap_le {θ : ℝ} (hθ : θ ∈ Ioo 0 1) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (T : C.SumSpace →ₗ[ℍᵐᵒᵖ] D.SumSpace) {T₀ : X →L[ℍᵐᵒᵖ] V} {T₁ : Y →L[ℍᵐᵒᵖ] W}
    (hT₀ : ∀ x, T (C.fstToSum x) = D.fstToSum (T₀ x))
    (hT₁ : ∀ y, T (C.sndToSum y) = D.sndToSum (T₁ y)) (u : C.InterpSpace θ p) :
    ‖interpMap C D (θ := θ) (p := p) T hT₀ hT₁ u‖ ≤ ‖T₀‖ ^ (1 - θ) * ‖T₁‖ ^ θ * ‖u‖ :=
  (le_opNorm _ u).trans
    (mul_le_mul_of_nonneg_right (opNorm_interpMap_le C D hθ T hT₀ hT₁) (norm_nonneg u))
end OperatorInterp
section IntermediateClasses
variable {X Y Z E : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [Module ℍᵐᵒᵖ X] [NormSMulClass ℍᵐᵒᵖ X]
  [IsScalarTower ℝ ℍᵐᵒᵖ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Module ℍᵐᵒᵖ Y]
  [NormSMulClass ℍᵐᵒᵖ Y] [IsScalarTower ℝ ℍᵐᵒᵖ Y] [AddCommGroup Z] [Module ℝ Z]
  [Module ℍᵐᵒᵖ Z] [IsScalarTower ℝ ℍᵐᵒᵖ Z] [TopologicalSpace Z] [ContinuousAdd Z]
  [NormedAddCommGroup E] [Module ℍᵐᵒᵖ E] (C : QuatCompatibleCouple X Y Z)
/-- Predicate asserting `X ∩ Y ↪ E ↪ X + Y` via `j : C.InterSpace →L[ℍᵐᵒᵖ] E` and injective
`ι : E →L[ℍᵐᵒᵖ] C.SumSpace`. -/
def IsQuatIntermediate (j : C.InterSpace →L[ℍᵐᵒᵖ] E) (ι : E →L[ℍᵐᵒᵖ] C.SumSpace) : Prop :=
  Function.Injective ι ∧ ∀ x : C.InterSpace, ι (j x) = C.fstToSum (C.interFst x)
theorem isQuatIntermediate_def (j : C.InterSpace →L[ℍᵐᵒᵖ] E) (ι : E →L[ℍᵐᵒᵖ] C.SumSpace) :
    C.IsQuatIntermediate j ι =
      (Function.Injective ι ∧ ∀ x : C.InterSpace, ι (j x) = C.fstToSum (C.interFst x)) := rfl
@[simp, grind =] theorem isQuatIntermediate_iff {j : C.InterSpace →L[ℍᵐᵒᵖ] E}
    {ι : E →L[ℍᵐᵒᵖ] C.SumSpace} : C.IsQuatIntermediate j ι ↔
      Function.Injective ι ∧ ∀ x : C.InterSpace, ι (j x) = C.fstToSum (C.interFst x) := Iff.rfl
theorem IsQuatIntermediate.j_injective {C : QuatCompatibleCouple X Y Z}
    {j : C.InterSpace →L[ℍᵐᵒᵖ] E} {ι : E →L[ℍᵐᵒᵖ] C.SumSpace}
    (h : C.IsQuatIntermediate j ι) : Function.Injective j := fun x y hxy ↦
  C.interFst_injective <| C.realCouple.fstToSum_injective <| by
    have hsum : ι (j x) = ι (j y) := congrArg ι hxy
    rwa [h.2 x, h.2 y, fstToSum_apply, fstToSum_apply] at hsum
/-- Intermediate space class $J_\theta(X, Y)$: `X ∩ Y ↪ E ↪ X + Y` and
`∃ C_J ≥ 0, ∀ x ∈ X ∩ Y, ‖j x‖_E ≤ C_J * ‖x‖_X ^ (1 - θ) * ‖x‖_Y ^ θ`. -/
def InClassJ (θ : ℝ) (j : C.InterSpace →L[ℍᵐᵒᵖ] E) (ι : E →L[ℍᵐᵒᵖ] C.SumSpace) : Prop :=
  C.IsQuatIntermediate j ι ∧
    ∃ C_J : ℝ, 0 ≤ C_J ∧ ∀ x : C.InterSpace,
      ‖j x‖ ≤ C_J * ‖C.interFst x‖ ^ (1 - θ) * ‖C.interSnd x‖ ^ θ
theorem inClassJ_def (θ : ℝ) (j : C.InterSpace →L[ℍᵐᵒᵖ] E) (ι : E →L[ℍᵐᵒᵖ] C.SumSpace) :
    C.InClassJ θ j ι = (C.IsQuatIntermediate j ι ∧
      ∃ C_J : ℝ, 0 ≤ C_J ∧ ∀ x : C.InterSpace,
        ‖j x‖ ≤ C_J * ‖C.interFst x‖ ^ (1 - θ) * ‖C.interSnd x‖ ^ θ) := rfl
@[simp, grind =] theorem inClassJ_iff {θ : ℝ} {j : C.InterSpace →L[ℍᵐᵒᵖ] E}
    {ι : E →L[ℍᵐᵒᵖ] C.SumSpace} : C.InClassJ θ j ι ↔ C.IsQuatIntermediate j ι ∧
      ∃ C_J : ℝ, 0 ≤ C_J ∧ ∀ x : C.InterSpace,
        ‖j x‖ ≤ C_J * ‖C.interFst x‖ ^ (1 - θ) * ‖C.interSnd x‖ ^ θ := Iff.rfl
/-- Intermediate space class $K_\theta(X, Y)$: `X ∩ Y ↪ E ↪ X + Y` and
`∃ C_K ≥ 0, ∀ t > 0, ∀ x ∈ E, K(t, ι x) ≤ C_K * t ^ θ * ‖x‖_E`. -/
def InClassK (θ : ℝ) (j : C.InterSpace →L[ℍᵐᵒᵖ] E) (ι : E →L[ℍᵐᵒᵖ] C.SumSpace) : Prop :=
  C.IsQuatIntermediate j ι ∧
    ∃ C_K : ℝ, 0 ≤ C_K ∧ ∀ t > 0, ∀ x : E, C.kFunctional t (ι x) ≤ C_K * t ^ θ * ‖x‖
theorem inClassK_def (θ : ℝ) (j : C.InterSpace →L[ℍᵐᵒᵖ] E) (ι : E →L[ℍᵐᵒᵖ] C.SumSpace) :
    C.InClassK θ j ι = (C.IsQuatIntermediate j ι ∧
      ∃ C_K : ℝ, 0 ≤ C_K ∧ ∀ t > 0, ∀ x : E, C.kFunctional t (ι x) ≤ C_K * t ^ θ * ‖x‖) := rfl
@[simp, grind =] theorem inClassK_iff {θ : ℝ} {j : C.InterSpace →L[ℍᵐᵒᵖ] E}
    {ι : E →L[ℍᵐᵒᵖ] C.SumSpace} : C.InClassK θ j ι ↔ C.IsQuatIntermediate j ι ∧
      ∃ C_K : ℝ, 0 ≤ C_K ∧ ∀ t > 0, ∀ x : E, C.kFunctional t (ι x) ≤ C_K * t ^ θ * ‖x‖ := Iff.rfl
section HolmstedtBridges
variable [T2Space Z] [NormedSpace ℝ E] [IsScalarTower ℝ ℍᵐᵒᵖ E]
/-- Equivalence between quaternionic `InClassJ` and Lions–Peetre `IsClassCJ` over `ℝ`. -/
theorem inClassJ_iff_isClassCJ {C : QuatCompatibleCouple X Y Z} {θ : ℝ} (hθ : θ ∈ Ioo 0 1)
    {j : C.InterSpace →L[ℍᵐᵒᵖ] E} {ι : E →L[ℍᵐᵒᵖ] C.SumSpace}
    (hInt : C.IsQuatIntermediate j ι) :
    C.InClassJ θ j ι ↔ C.realCouple.IsClassCJ θ (toRealCLM ι) := by
  have hι_inj : Function.Injective (toRealCLM ι) := hInt.1
  rw [inClassJ_iff, and_iff_right hInt,
    TauCeti.CompatibleCouple.isClassCJ_iff_norm_le_rpow_mul_rpow hθ]
  refine ⟨fun ⟨C_J, hCJ, hb⟩ ↦ ⟨hι_inj, toRealCLM j, C_J, ?_, hCJ, fun x ↦ ?_⟩, ?_⟩
  · intro x; simpa [fstToSum_apply] using hInt.2 x
  · simpa [mul_assoc] using hb x
  · rintro ⟨_, j', C_J, hj', hCJ, hb⟩
    refine ⟨C_J, hCJ, fun x ↦ ?_⟩
    have hj_eq : j' x = j x :=
      hInt.1 <| by simpa using (hj' x).trans (by simpa [fstToSum_apply] using (hInt.2 x).symm)
    simpa only [hj_eq, interFst_apply, interSnd_apply, TauCeti.CompatibleCouple.interFst_apply,
      TauCeti.CompatibleCouple.interSnd_apply, mul_assoc] using hb x
/-- Equivalence between quaternionic `InClassK` and Lions–Peetre `IsClassCK` over `ℝ`. -/
theorem inClassK_iff_isClassCK {C : QuatCompatibleCouple X Y Z} {θ : ℝ}
    {j : C.InterSpace →L[ℍᵐᵒᵖ] E} {ι : E →L[ℍᵐᵒᵖ] C.SumSpace}
    (hInt : C.IsQuatIntermediate j ι) :
    C.InClassK θ j ι ↔ C.realCouple.IsClassCK θ (toRealCLM ι) := by
  have hι_inj : Function.Injective (toRealCLM ι) := hInt.1
  rw [inClassK_iff, and_iff_right hInt, TauCeti.CompatibleCouple.isClassCK_iff,
    and_iff_right hι_inj]
  refine exists_congr fun C_K ↦ and_congr_right fun _ ↦ forall₂_congr fun t ht ↦
    forall_congr' fun x ↦ ?_
  rw [kFunctional_def, toRealCLM_apply, Real.rpow_neg ht.le, inv_mul_le_iff₀ (by positivity)]
  ring_nf
/-- **Characterization of $J_\theta(X, Y)$**: `E ∈ J_θ(X, Y) ↔ (X, Y)_{θ, 1} ↪ E`. -/
theorem inClassJ_iff_exists_clm_of_interpSpace_one [CompleteSpace E] {θ : ℝ} (hθ : θ ∈ Ioo 0 1)
    {j : C.InterSpace →L[ℍᵐᵒᵖ] E} {ι : E →L[ℍᵐᵒᵖ] C.SumSpace}
    (hInt : C.IsQuatIntermediate j ι) :
    C.InClassJ θ j ι ↔
      ∃ Φ : C.InterpSpace θ 1 →L[ℍᵐᵒᵖ] E, ∀ u : C.InterpSpace θ 1, ι (Φ u) = C.toSum θ 1 u := by
  have hι_inj : Function.Injective (toRealCLM ι) := hInt.1
  rw [inClassJ_iff_isClassCJ hθ hInt,
    TauCeti.CompatibleCouple.isClassCJ_iff_exists_ofKMethodSpaceOne hθ, and_iff_right hι_inj]
  refine ⟨fun ⟨Φ, hΦ⟩ ↦ ⟨mkQuatCLM (X := C.InterpSpace θ 1) Φ (by
    intro u s
    exact map_op_smul_of_injective hInt.1 (fun b t ↦ ι.map_smul (MulOpposite.op t) b)
      (fun a t ↦ (C.toSum θ 1).map_smul (MulOpposite.op t) a)
      (fun a ↦ by simpa [toSum_apply] using hΦ a) u s),
      fun u ↦ by simpa [toSum_apply] using hΦ u⟩, ?_⟩
  rintro ⟨Φ, hΦ⟩; exact ⟨toRealCLM Φ, fun u ↦ by simpa [toSum_apply] using hΦ u⟩
/-- **Characterization of $K_\theta(X, Y)$**: `E ∈ K_θ(X, Y) ↔ E ↪ (X, Y)_{θ, ∞}`. -/
theorem inClassK_iff_exists_clm_to_interpSpace_top {θ : ℝ}
    {j : C.InterSpace →L[ℍᵐᵒᵖ] E} {ι : E →L[ℍᵐᵒᵖ] C.SumSpace}
    (hInt : C.IsQuatIntermediate j ι) :
    C.InClassK θ j ι ↔
      ∃ Ψ : E →L[ℍᵐᵒᵖ] C.InterpSpace θ ∞, ∀ x : E, C.toSum θ ∞ (Ψ x) = ι x := by
  have hι_inj : Function.Injective (toRealCLM ι) := hInt.1
  rw [inClassK_iff_isClassCK hInt,
    TauCeti.CompatibleCouple.isClassCK_iff_exists_toKMethodSpaceTop, and_iff_right hι_inj]
  refine ⟨fun ⟨Ψ, hΨ⟩ ↦ ⟨mkQuatCLM (Y := C.InterpSpace θ ∞) Ψ (by
    intro x s
    exact map_op_smul_of_injective (C.toSum_injective θ ∞)
      (fun b t ↦ (C.toSum θ ∞).map_smul (MulOpposite.op t) b)
      (fun a t ↦ ι.map_smul (MulOpposite.op t) a)
      (fun a ↦ by simpa [toSum_apply] using hΨ a) x s),
      fun x ↦ by simpa [toSum_apply] using hΨ x⟩, ?_⟩
  rintro ⟨Ψ, hΨ⟩; exact ⟨toRealCLM Ψ, fun x ↦ by simpa [toSum_apply] using hΨ x⟩
end HolmstedtBridges
/-- Every interpolation space `(X, Y)_{θ, p}` (`θ ∈ (0, 1)`, `p ∈ [1, ∞]`) belongs to
`J_θ(X, Y) ∩ K_θ(X, Y)`. -/
theorem interpSpace_inClassJ_and_inClassK [T2Space Z] {θ : ℝ} (hθ : θ ∈ Ioo 0 1)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    C.InClassJ θ (C.ofInter θ p hθ) (C.toSum θ p) ∧
      C.InClassK θ (C.ofInter θ p hθ) (C.toSum θ p) := by
  have hInt : C.IsQuatIntermediate (C.ofInter θ p hθ) (C.toSum θ p) :=
    ⟨C.toSum_injective θ p, fun x ↦ C.toSum_ofInter hθ x⟩
  rw [inClassJ_iff_isClassCJ hθ hInt, inClassK_iff_isClassCK hInt]
  exact ⟨TauCeti.CompatibleCouple.KMethodSpace.isClassCJ hθ,
    TauCeti.CompatibleCouple.KMethodSpace.isClassCK⟩
end IntermediateClasses
end QuatCompatibleCouple

/-! ### 6. Non-Vacuity Verification on Non-Commutative Right Quaternionic Banach Spaces -/

/-- Non-vacuity witness on `ℍ` as a right quaternionic Banach space (`x <• s = x * s`), exhibiting
genuinely non-commutative right quaternion scalars, a closed unbounded operator on `ℍ`, and a
nonzero element in `(ℍ, ℍ)_{1/2, 1} ∈ J_{1/2}(ℍ, ℍ) ∩ K_{1/2}(ℍ, ℍ)`. -/
theorem nonvacuity_quaternionic_banach_interpolation :
    ∃ (C : QuatCompatibleCouple ℍ ℍ ℍ) (T : ℍ →ₗ.[ℍᵐᵒᵖ] ℍ)
      (u : C.InterpSpace (1 / 2) (1 : ℝ≥0∞)),
      IsClosedQuatOp T ∧ u ≠ 0 ∧
      (∃ x s q : ℍ, (x <• s) <• q ≠ (x <• q) <• s) ∧
      C.InClassJ (1 / 2) (C.ofInter (1 / 2) (1 : ℝ≥0∞) ⟨by norm_num, by norm_num⟩)
        (C.toSum (1 / 2) (1 : ℝ≥0∞)) ∧
      C.InClassK (1 / 2) (C.ofInter (1 / 2) (1 : ℝ≥0∞) ⟨by norm_num, by norm_num⟩)
        (C.toSum (1 / 2) (1 : ℝ≥0∞)) := by
  have hθ : (1 / 2 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  set C := QuatCompatibleCouple.refl ℍ
  set T : ℍ →ₗ.[ℍᵐᵒᵖ] ℍ := (ContinuousLinearMap.id ℍᵐᵒᵖ ℍ).toLinearMap.toPMap ⊤
  set e := QuatCompatibleCouple.interpReflEquiv (X := ℍ) (1 : ℝ≥0∞) hθ
  set u := e.symm 1
  have hu0 : u ≠ 0 := fun h ↦ (one_ne_zero (α := ℍ)) <| by
    have he := congrArg e h
    rwa [e.apply_symm_apply, map_zero] at he
  refine ⟨C, T, u, isClosedQuatOp_toPMap_top _, hu0,
    ⟨1, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ?_⟩, C.interpSpace_inClassJ_and_inClassK hθ (1 : ℝ≥0∞)⟩
  intro hcomm
  have hval : ((1 : ℍ) * ⟨0, 1, 0, 0⟩) * ⟨0, 0, 1, 0⟩ =
      ((1 : ℍ) * ⟨0, 0, 1, 0⟩) * ⟨0, 1, 0, 0⟩ := hcomm
  have hk := congrArg QuaternionAlgebra.imK hval
  norm_num at hk

end Papers.arxiv_2402_10383
