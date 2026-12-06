module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robbert W. Scholtens, Marcello Seri, Holger
   Waalkens, Rien van de Weygaert, "Fundamental Cosmic Anisotropy and its Ramifications I:
   Killing vector fields and constructing their metric", arXiv:2408.04938 (v4),
   https://arxiv.org/abs/2408.04938. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.Bianchi.Classification
public import PaperLib.Algebra.Lie.Bianchi.Defs
public import PaperLib.Algebra.Lie.Bianchi.Equivalences
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.VectorField.LieBracket
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2408_04938.InvariantFrame
public import TauCeti.Geometry.Manifold.Diffeomorph.Basic
public import TauCeti.Geometry.Manifold.VectorField.LieBracket

import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Geometry.Manifold.VectorBundle.FrameTrivialization

/-!
# Characteristics, Uniqueness, and Transformation Laws for Invariant Frames

Formalization of Subsections 4.3 (*To frame a Killing*) and 4.4
(*Auxiliary results & classification*) of Scholtens, Seri, Waalkens,
and van de Weygaert, *Fundamental Cosmic Anisotropy and its Ramifications I: Killing vector fields
and constructing their metric* (`arXiv:2408.04938v4`).

## Main declarations

* `commute_iff_coords_pde`, `coords_ode_along_integralCurve`,
  `coords_eq_matrixExp_along_integralCurve`, `adjointMatrix_col_eq_zero`,
  `matrixExp_neg_smul_col_eq`, `adjointMatrix_eq_toMatrix_ad`,
  `coordDeriv_coords_eq_of_inverseFrame`: determining PDE (`methodology.tex:171-177`), method of
  characteristics ODE, matrix exponential solution, vanishing `a`-th column of `C_a`,
  adjoint-representation remark (Remark 4.10), and coordinate-flow
  inverse-frame identity.
* `invariantFrame_structConst_at`, `invariantFrame_structConst`,
  `adjointMatrix_eq_toMatrix_ad_preKLASubalgebra`, `adjointMatrix_bianchiV_eq_toMatrix_ad`,
  `invariantFrame_lieEquiv_preKLA`, `invariantFrame_same_bianchiType`: structure constants
  `D_{ij}^k = -C_{ij}^k`, `X_i ↦ -ξ_i` Lie algebra isomorphism (`methodology.tex:185-193`), and
  equality of Bianchi type (`methodology.tex:364`).
* `eq_zero_of_commute_of_eq_zero`, `invariantFrame_unique`, `eq_sum_invariantFrame_of_commute`,
  `invariantFrame_gl3_equivariance`: Uniqueness on connected manifolds
  (`methodology.tex:333-345`) and `GL(3)` equivariance (`methodology.tex:361`).
* `pushforwardVectorField`, `pushforwardSection`, `PreKLA.pushforward`,
  `invariantFrame_pushforward`, `PreKLA.gl3Transform`,
  `invariantFrame_gl3Transform_coords`, `invariantFrame_constScale_coords`: diffeomorphism
  naturality (`methodology.tex:348-358`) and `GL(3)` naturality for IF components, plus the
  constant-scaling corollary (`methodology.tex:361`).

## Source correspondence

* `methodology.tex`:
  * Subsection 4.3 (`\label{sec:findingFrame}`, lines 171--217 & 303--328):
    `commute_iff_coords_pde`, `coords_ode_along_integralCurve`,
    `coords_eq_matrixExp_along_integralCurve`, `adjointMatrix_col_eq_zero`,
    `matrixExp_neg_smul_col_eq`, `adjointMatrix_eq_toMatrix_ad`,
    `coordDeriv_coords_eq_of_inverseFrame`, `invariantFrame_structConst_at`,
    `invariantFrame_structConst`, `invariantFrame_lieEquiv_preKLA`,
    `invariantFrame_same_bianchiType`.
  * Subsection 4.4 (`\label{sec:auxillaries}`, lines 333--345, Uniqueness):
    `eq_zero_of_commute_of_eq_zero`, `invariantFrame_unique`, `eq_sum_invariantFrame_of_commute`,
    `invariantFrame_gl3_equivariance`.
  * Subsection 4.4 (`\label{sec:auxillaries}`, lines 348--361, Diffeomorphism & `GL(3)`
    naturality): `pushforwardVectorField`, `pushforwardSection`, `PreKLA.pushforward`,
    `invariantFrame_pushforward`, `PreKLA.gl3Transform`,
    `invariantFrame_gl3Transform_coords`, `invariantFrame_constScale_coords`.
-/

public section

noncomputable section

open Bundle Filter LieAlgebra Manifold Module Set TauCeti TauCeti.Manifold VectorField
open scoped ContDiff Manifold Matrix Topology

namespace Papers.arxiv_2408_04938

private lemma eq_of_sum_smul_eq_char {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ V) {s : ι → V}
    (hs : ∀ i, b i = s i) {f g : ι → ℝ} (h : ∑ i, f i • s i = ∑ i, g i • s i) :
    ∀ i, f i = g i := by
  classical
  intro i
  have hsum_apply (t : Finset ι) (φ : ι → ι →₀ ℝ) : (∑ x ∈ t, φ x) i = ∑ x ∈ t, φ x i :=
    Finset.induction_on t (by simp) fun a t ha _ ↦ by simp [Finset.sum_insert ha]
  have hrepr := congrArg (fun v ↦ b.repr v i)
    (show ∑ j, f j • b j = ∑ j, g j • b j by simpa [hs] using h)
  simp only [map_sum, map_smul, Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one] at hrepr
  rw [hsum_apply, hsum_apply] at hrepr; simpa [Finsupp.single_apply] using hrepr

private theorem mlieBracket_fin3_sum_right_char
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (V : Π x : M, TangentSpace I x) (W : Fin 3 → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (x : M) :
    mlieBracket I V (fun y ↦ ∑ i : Fin 3, W i y) x = ∑ i : Fin 3, mlieBracket I V (W i) x := by
  rw [show (fun y : M ↦ ∑ i : Fin 3, W i y) =
      ((W 0 + W 1 : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) : Π y, TangentSpace I y) + W 2 by
      funext y; simp [Fin.sum_univ_three, add_assoc],
    mlieBracket_add_right ((W 0 + W 1).contMDiff.mdifferentiableAt (by simp))
      ((W 2).contMDiff.mdifferentiableAt (by simp))]
  change mlieBracket I V (⇑(W 0) + ⇑(W 1)) x + mlieBracket I V (⇑(W 2)) x = _
  rw [mlieBracket_add_right ((W 0).contMDiff.mdifferentiableAt (by simp))
    ((W 1).contMDiff.mdifferentiableAt (by simp)), Fin.sum_univ_three]

private theorem mlieBracket_fin3_sum_left_char
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (V : Fin 3 → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (W : Π x : M, TangentSpace I x)
    (x : M) :
    mlieBracket I (fun y ↦ ∑ i : Fin 3, V i y) W x = ∑ i : Fin 3, mlieBracket I (V i) W x := by
  rw [mlieBracket_swap_apply, mlieBracket_fin3_sum_right_char W V x, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [mlieBracket_swap_apply, neg_neg]

/-! ### 1. Determining PDE, Characteristic ODE, and Matrix Exponential Solution -/

section DeterminingPDEAndCharacteristics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **Determining PDE for invariant vector fields** (`methodology.tex:171-177`):
`[ξ_a, V] = 0` iff for all `b, x`, `ξ_a(V^b)(x) = - ∑ c, C_{ac}^b V^c(x)`. -/
theorem commute_iff_coords_pde (P : PreKLA I M)
    (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (a : Fin 3) :
    (∀ x, mlieBracket I (P.ξ a) V x = 0) ↔
      ∀ b x, mvfderiv I (P.coords V b) x (P.ξ a x) =
        - ∑ c, P.structConst a c b * P.coords V c x := by
  have hbr (x : M) : mlieBracket I (P.ξ a) V x =
      ∑ b, (mvfderiv I (P.coords V b) x (P.ξ a x) +
        ∑ c, P.structConst a c b * P.coords V c x) • P.ξ b x := by
    let W : Fin 3 → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := fun c ↦
      ⟨fun y ↦ P.coords V c y • P.ξ c y, (P.contMDiff_coords V c).smul_section (P.ξ c).contMDiff⟩
    conv_lhs =>
      rw [show (V : Π y : M, TangentSpace I y) = fun y ↦ ∑ c, W c y from
        funext fun y ↦ (P.sum_coords_smul V y).symm,
        mlieBracket_fin3_sum_right_char (P.ξ a) W x]
    have hterm (c : Fin 3) : mlieBracket I (P.ξ a) (W c) x =
        mvfderiv I (P.coords V c) x (P.ξ a x) • P.ξ c x +
          P.coords V c x • mlieBracket I (P.ξ a) (P.ξ c) x :=
      mlieBracket_smul_right ((P.contMDiff_coords V c).mdifferentiableAt (by simp))
        ((P.ξ c).contMDiff.mdifferentiableAt (by simp))
    simp_rw [hterm, P.bracket_eq, Finset.smul_sum, smul_smul, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun c b ↦ (P.coords V c x * P.structConst a c b) • P.ξ b x),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_; rw [← Finset.sum_smul, ← add_smul]
    exact congrArg (· • P.ξ b x) (congrArg _ (Finset.sum_congr rfl fun c _ ↦ mul_comm _ _))
  constructor
  · intro h b x; linarith [eq_of_sum_smul_eq_char (P.frameAt x) (P.frameAt_apply x) (show
      ∑ d, (mvfderiv I (P.coords V d) x (P.ξ a x) + ∑ c, P.structConst a c d * P.coords V c x) •
        P.ξ d x = ∑ d, (0 : ℝ) • P.ξ d x by simpa using (hbr x).symm.trans (h x)) b]
  · intro h x; rw [hbr x]
    exact Finset.sum_eq_zero fun b _ ↦ by rw [h b x, neg_add_cancel, zero_smul]

/-- **Characteristic ODE along integral curves** (`\label{eq:equationAlongFlows}`,
`methodology.tex:180-182`): along any integral curve `γ` of `P.ξ a` on `s`, if `[P.ξ a, V] = 0`,
then for `t ∈ s`,
`HasDerivWithinAt (fun τ ↦ P.coords V b (γ τ)) (- ∑ c, C_{ac}^b P.coords V c (γ t)) s t`. -/
theorem coords_ode_along_integralCurve (P : PreKLA I M)
    (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (a b : Fin 3)
    (hcomm : ∀ x, mlieBracket I (P.ξ a) V x = 0)
    {γ : ℝ → M} {s : Set ℝ} (hγ : IsMIntegralCurveOn γ (P.ξ a) s) {t : ℝ} (ht : t ∈ s) :
    HasDerivWithinAt (fun τ ↦ P.coords V b (γ τ))
      (- ∑ c, P.structConst a c b * P.coords V c (γ t)) s t := by
  have hpde := (commute_iff_coords_pde P V a).1 hcomm b (γ t)
  rw [hasDerivWithinAt_iff_hasFDerivWithinAt]
  refine (hasMFDerivWithinAt_iff_hasFDerivWithinAt.mp
    (((P.contMDiff_coords V b).mdifferentiableAt (by simp)).hasMFDerivAt
      |>.comp_hasMFDerivWithinAt t (hγ t ht))).congr_fderiv ?_
  ext
  change mvfderiv I (P.coords V b) (γ t) ((1 : ℝ) • P.ξ a (γ t)) =
    (1 : ℝ) • (- ∑ c, P.structConst a c b * P.coords V c (γ t))
  rw [one_smul, one_smul, hpde]

private theorem hasDerivWithinAt_pi_fin {n : ℕ} {f : ℝ → Fin n → ℝ} {f' : Fin n → ℝ}
    {s : Set ℝ} {t : ℝ} :
    HasDerivWithinAt f f' s t ↔ ∀ b : Fin n, HasDerivWithinAt (fun τ ↦ f τ b) (f' b) s t := by
  simp only [hasDerivWithinAt_iff_hasFDerivWithinAt]
  rw [show ContinuousLinearMap.toSpanSingleton ℝ f' =
      ContinuousLinearMap.pi fun b ↦ ContinuousLinearMap.toSpanSingleton ℝ (f' b) by
      ext b; simp,
    hasFDerivWithinAt_pi]

section MatrixExpProofs

open scoped Matrix.Norms.Operator

private def mulVecCLM (w : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] (Fin 3 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Q ↦ Q *ᵥ w, map_add' := fun Q₁ Q₂ ↦ Matrix.add_mulVec Q₁ Q₂ w,
      map_smul' := fun r Q ↦ Matrix.smul_mulVec r Q w }

@[simp] private lemma mulVecCLM_apply (w : Fin 3 → ℝ) (Q : Matrix (Fin 3) (Fin 3) ℝ) :
    mulVecCLM w Q = Q *ᵥ w := rfl

private theorem matrixExp_neg_smul_mulVec_hasDerivAt (A : Matrix (Fin 3) (Fin 3) ℝ)
    (v₀ : Fin 3 → ℝ) (τ : ℝ) :
    HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (-r • A) *ᵥ v₀)
      ((-A) *ᵥ (NormedSpace.exp (-τ • A) *ᵥ v₀)) τ := by
  have h1 : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp ((-r) • A))
      ((-1 : ℝ) • (A * NormedSpace.exp ((-τ) • A))) τ :=
    (hasDerivAt_exp_smul_const' A (-τ)).scomp τ (hasDerivAt_neg τ)
  simp only [neg_smul, one_smul] at h1 ⊢
  convert (mulVecCLM v₀).hasFDerivAt.comp_hasDerivAt τ h1 using 1
  · ext r; rfl
  · exact Eq.trans (by rw [Matrix.neg_mulVec, Matrix.mulVec_mulVec, ← Matrix.neg_mulVec])
      (rfl : (-(A * NormedSpace.exp (-(τ • A)))) *ᵥ v₀ = _)

private theorem matrixExp_neg_smul_col_eq_aux (A : Matrix (Fin 3) (Fin 3) ℝ) (a b : Fin 3)
    (hcol : ∀ r, A r a = 0) (t : ℝ) :
    NormedSpace.exp (-t • A) b a = if b = a then 1 else 0 := by
  let B : Matrix (Fin 3) (Fin 3) ℝ := -t • A; let e_a : Fin 3 → ℝ := Pi.single a 1
  have hBe : B *ᵥ e_a = 0 := by
    ext r; simp [B, e_a, Matrix.mulVec, dotProduct, Pi.single_apply, hcol r]
  have hpow (n : ℕ) : (B ^ n) *ᵥ e_a = if n = 0 then e_a else 0 := by
    induction n with | zero => simp | succ n _ => rw [pow_succ, ← Matrix.mulVec_mulVec, hBe]; simp
  have hexp : HasSum (fun n : ℕ ↦ (Nat.factorial n : ℝ)⁻¹ • B ^ n) (NormedSpace.exp B) := by
    rw [NormedSpace.exp_eq_tsum ℝ]
    exact ((NormedSpace.expSeries_summable (𝕂 := ℝ) B).congr
      (fun n ↦ NormedSpace.expSeries_apply_eq B n)).hasSum
  have hmap : HasSum (fun n : ℕ ↦ if n = 0 then e_a else 0) (NormedSpace.exp B *ᵥ e_a) :=
    (hexp.map (mulVecCLM e_a) (mulVecCLM e_a).continuous).congr_fun fun n ↦ by
      symm
      change mulVecCLM e_a ((Nat.factorial n : ℝ)⁻¹ • B ^ n) = if n = 0 then e_a else 0
      rw [mulVecCLM_apply, Matrix.smul_mulVec, hpow n]
      split_ifs with hn <;> simp [hn]
  have heq : NormedSpace.exp B *ᵥ e_a = e_a := hmap.unique (hasSum_ite_eq 0 e_a)
  simpa [B, e_a, Matrix.mulVec, dotProduct, Pi.single_apply, eq_comm] using congrFun heq b

end MatrixExpProofs

private theorem gronwall_icc_zero {T : ℝ} (hT : 0 ≤ T) {M₀ : Matrix (Fin 3) (Fin 3) ℝ}
    {f : ℝ → Fin 3 → ℝ}
    (hf : ∀ τ ∈ Set.Icc 0 T, HasDerivWithinAt f (M₀ *ᵥ f τ) (Set.Icc 0 T) τ) (hf0 : f 0 = 0) :
    f T = 0 :=
  eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (fun τ hτ ↦ (hf τ hτ).continuousWithinAt)
    (fun τ hτ ↦ ((hf τ ⟨hτ.1, hτ.2.le⟩).mono
      (Set.Icc_subset_Icc_left hτ.1)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hτ.2))
    hf0 (fun _ _ ↦ (Matrix.mulVecLin M₀).toContinuousLinearMap.le_opNorm _) T ⟨hT, le_rfl⟩

/-- **Matrix exponential solution along characteristics**
(`\label{eq:evolutionAlongCharacteristic}`, `methodology.tex:199-201`): if `[P.ξ a, V] = 0` and
`γ` is an integral curve of `P.ξ a` on a convex set `s` containing `0`, then for all `t ∈ s`,
`coords V (γ t) = exp (-t • adjointMatrix a) *ᵥ coords V (γ 0)`. -/
theorem coords_eq_matrixExp_along_integralCurve (P : PreKLA I M)
    (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (a : Fin 3)
    (hcomm : ∀ x, mlieBracket I (P.ξ a) V x = 0)
    {γ : ℝ → M} {s : Set ℝ} (hγ : IsMIntegralCurveOn γ (P.ξ a) s)
    (hs : Convex ℝ s) (h0 : (0 : ℝ) ∈ s) {t : ℝ} (ht : t ∈ s) :
    (fun b ↦ P.coords V b (γ t)) =
      NormedSpace.exp (-t • P.adjointMatrix a) *ᵥ (fun b ↦ P.coords V b (γ 0)) := by
  let A := P.adjointMatrix a; let v₀ : Fin 3 → ℝ := fun b ↦ P.coords V b (γ 0)
  let u : ℝ → Fin 3 → ℝ := fun τ b ↦ P.coords V b (γ τ)
  let v : ℝ → Fin 3 → ℝ := fun τ ↦ NormedSpace.exp (-τ • A) *ᵥ v₀
  have hdiff_deriv {τ : ℝ} (hτ : τ ∈ s) : HasDerivWithinAt (u - v) ((-A) *ᵥ (u - v) τ) s τ := by
    have hu : HasDerivWithinAt u ((-A) *ᵥ u τ) s τ := by
      rw [hasDerivWithinAt_pi_fin]; intro b
      exact (coords_ode_along_integralCurve P V a b hcomm hγ hτ).congr_deriv
        (by simp [Matrix.mulVec, dotProduct, A, u])
    exact (hu.sub (matrixExp_neg_smul_mulVec_hasDerivAt A v₀ τ).hasDerivWithinAt).congr_deriv
      (by simp [v, Matrix.mulVec_sub])
  rcases le_or_gt 0 t with ht0 | ht0
  · exact sub_eq_zero.mp (gronwall_icc_zero ht0
      (fun τ hτ ↦ (hdiff_deriv (hs.ordConnected.out h0 ht hτ)).mono (hs.ordConnected.out h0 ht))
      (by simp [u, v, v₀]))
  · have hsub := hs.ordConnected.out ht h0
    simpa [u, v, v₀, A, neg_smul, sub_eq_zero] using gronwall_icc_zero (M₀ := A)
      (by linarith : 0 ≤ -t)
      (fun σ hσ ↦ ((hdiff_deriv (hsub ⟨by linarith [hσ.2], by linarith [hσ.1]⟩)).hasFDerivWithinAt
        |>.comp_hasDerivWithinAt σ (hasDerivAt_neg σ).hasDerivWithinAt fun r (hr : r ∈
          Set.Icc 0 (-t)) ↦ hsub ⟨by linarith [hr.2], by linarith [hr.1]⟩).congr_deriv
        (by simp [Matrix.neg_mulVec]))
      (by simp [u, v, v₀])

omit [FiniteDimensional ℝ E] in
/-- The `a`-th column of `P.adjointMatrix a` vanishes identically: `(C_a)^b_a = C_{aa}^b = 0`. -/
theorem adjointMatrix_col_eq_zero [Nonempty M] (P : PreKLA I M) (a b : Fin 3) :
    P.adjointMatrix a b a = 0 := structConst_self P a b

omit [FiniteDimensional ℝ E] in
/-- The `a`-th column of `NormedSpace.exp (-t • P.adjointMatrix a)` is the `a`-th standard basis
vector `Pi.single a 1`: `exp (-t • C_a) b a = if b = a then 1 else 0`. -/
theorem matrixExp_neg_smul_col_eq [Nonempty M] (P : PreKLA I M) (a b : Fin 3) (t : ℝ) :
    NormedSpace.exp (-t • P.adjointMatrix a) b a = if b = a then 1 else 0 :=
  matrixExp_neg_smul_col_eq_aux (P.adjointMatrix a) a b (adjointMatrix_col_eq_zero P a) t

omit [FiniteDimensional ℝ E] in
/-- **Adjoint representation interpretation** (Remark 4.10,
`methodology.tex:202, 303-316`): when `{P.ξ a}` spans the Lie algebra `P.spanLie`,
`P.adjointMatrix a` equals the matrix of `LieAlgebra.ad ℝ _ (P.ξ a)` in the `{P.ξ}` basis. -/
theorem adjointMatrix_eq_toMatrix_ad (P : PreKLA I M)
    (L : Type*) [LieRing L] [LieAlgebra ℝ L] (e : Fin 3 → L)
    (bL : Module.Basis (Fin 3) ℝ L) (hbL : ∀ i, bL i = e i)
    (hbr : ∀ a c : Fin 3, ⁅e a, e c⁆ = ∑ b : Fin 3, P.structConst a c b • e b)
    (a : Fin 3) :
    P.adjointMatrix a = LinearMap.toMatrix bL bL (LieAlgebra.ad ℝ L (e a)) := by
  ext i j
  rw [PreKLA.adjointMatrix_apply, LinearMap.toMatrix_apply, LieAlgebra.ad_apply, hbL j, hbr a j]
  simp_rw [← hbL]
  rw [Basis.repr_sum_self]

/-- **Coordinate-flow inverse-frame identity**: if `A x` is the pointwise inverse frame matrix to
`P.ξ` in a local frame `{∂_e}` (`∑ a, ξ_a^f A^a_e = δ^f_e`), contracting `[ξ_a, V] = 0` with
`A^a_e` gives `∂_e(V^b)(x) = - ∑ a c, A^a_e(x) C_{ac}^b V^c(x)`. -/
theorem coordDeriv_coords_eq_of_inverseFrame (P : PreKLA I M)
    (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (hcomm : ∀ a x, mlieBracket I (P.ξ a) V x = 0)
    (x : M) (basisVec : Fin 3 → TangentSpace I x) (ξcomp : Fin 3 → Fin 3 → ℝ)
    (hξ_exp : ∀ a, P.ξ a x = ∑ f, ξcomp a f • basisVec f)
    (A : Fin 3 → Fin 3 → ℝ)
    (hA_right : ∀ e f, (∑ a, ξcomp a f * A a e) = if f = e then 1 else 0) (e b : Fin 3) :
    mvfderiv I (P.coords V b) x (basisVec e) =
      - ∑ a, A a e * ∑ c, P.structConst a c b * P.coords V c x := by
  have hsum_A : ∑ a, A a e • P.ξ a x = basisVec e := by
    simp_rw [hξ_exp, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul]
    calc ∑ f, (∑ a, A a e * ξcomp a f) • basisVec f
        = ∑ f, (∑ a, ξcomp a f * A a e) • basisVec f :=
            Finset.sum_congr rfl fun f _ ↦ by
              congr 1; exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
      _ = ∑ f, (if f = e then (1 : ℝ) else 0) • basisVec f := by
            refine Finset.sum_congr rfl fun f _ ↦ by rw [hA_right e f]
      _ = basisVec e := by simp
  calc mvfderiv I (P.coords V b) x (basisVec e)
      = mvfderiv I (P.coords V b) x (∑ a, A a e • P.ξ a x) := by rw [hsum_A]
    _ = ∑ a, A a e * mvfderiv I (P.coords V b) x (P.ξ a x) := by
          simp only [map_sum, map_smul, smul_eq_mul]
    _ = ∑ a, A a e * (- ∑ c, P.structConst a c b * P.coords V c x) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [(commute_iff_coords_pde P V a).1 (hcomm a) b x]
    _ = - ∑ a, A a e * ∑ c, P.structConst a c b * P.coords V c x := by
          simp_rw [mul_neg, Finset.sum_neg_distrib]

end DeterminingPDEAndCharacteristics

/-! ### 2. Uniqueness, Structure Constants, and `GL(3)` Equivariance -/

section UniquenessAndStructureConstants

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Real Lie ring structure on smooth vector-field sections `Cₛ^∞⟮I; E, TangentSpace I⟯` via
`mlieBracket`. -/
@[instance_reducible]
def sectionLieRing : LieRing (Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :=
  let _ : IsManifold I (minSmoothness ℝ 3) M :=
    IsManifold.of_le (m := minSmoothness ℝ 3) (n := ∞) (by
      rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out)
  let _ : IsManifold I (∞ + 1) M := IsManifold.of_le (m := ∞ + 1) (n := ∞) (by simp)
  { bracket := fun V W ↦ ⟨mlieBracket I V W, contMDiff_mlieBracket V.contMDiff W.contMDiff⟩
    add_lie := fun V W Z ↦ by
      ext x; exact mlieBracket_add_left (V.contMDiff.mdifferentiableAt (by simp))
        (W.contMDiff.mdifferentiableAt (by simp))
    lie_add := fun V W Z ↦ by
      ext x
      change mlieBracket I ⇑V (⇑W + ⇑Z) x = mlieBracket I ⇑V ⇑W x + mlieBracket I ⇑V ⇑Z x
      rw [mlieBracket_swap_apply, mlieBracket_add_left (W.contMDiff.mdifferentiableAt (by simp))
        (Z.contMDiff.mdifferentiableAt (by simp)), mlieBracket_swap_apply (V := V) (W := W),
        mlieBracket_swap_apply (V := V) (W := Z)]
      abel
    lie_self := fun V ↦ by ext x; change mlieBracket I ⇑V ⇑V x = 0; simp [mlieBracket_self]
    leibniz_lie := fun V W Z ↦ by
      ext x
      have h2 : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) := by
        rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out
      exact leibniz_identity_mlieBracket_apply
        ((V.contMDiff x).of_le h2) ((W.contMDiff x).of_le h2) ((Z.contMDiff x).of_le h2) }

attribute [local instance] sectionLieRing

/-- Real Lie algebra structure on smooth vector-field sections `Cₛ^∞⟮I; E, TangentSpace I⟯`. -/
@[instance_reducible]
def sectionLieAlgebra : LieAlgebra ℝ (Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :=
  LieAlgebra.mk fun c V W ↦ by
    ext x
    change mlieBracket I ⇑V (c • ⇑W) x = c • mlieBracket I ⇑V ⇑W x
    rw [mlieBracket_swap_apply,
      mlieBracket_const_smul_left (W.contMDiff.mdifferentiableAt (by simp)),
      mlieBracket_swap_apply (V := V) (W := W), smul_neg]

attribute [local instance] sectionLieAlgebra

private lemma sectionLie_apply
    (U V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    (⁅U, V⁆ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x = mlieBracket I U V x := rfl

omit [FiniteDimensional ℝ E] in
private lemma coe_section_sum_apply {ι : Type*} (t : Finset ι)
    (f : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    (∑ i ∈ t, f i) x = ∑ i ∈ t, f i x := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

private lemma coe_lieSubalgebra_sum {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (S : LieSubalgebra ℝ L) {ι : Type*} (t : Finset ι) (f : ι → S) :
    ((∑ i ∈ t, f i : S) : L) = ∑ i ∈ t, (f i : L) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

private lemma mlieBracket_sub_right_section
    (V : Π x : M, TangentSpace I x)
    (A B : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (y : M) :
    mlieBracket I V (A - B : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) y =
      mlieBracket I V A y - mlieBracket I V B y := by
  rw [sub_eq_add_neg, ContMDiffSection.coe_add, mlieBracket_add_right
    (A.contMDiff.mdifferentiableAt (by simp)) ((-B).contMDiff.mdifferentiableAt (by simp)),
    ContMDiffSection.coe_neg, mlieBracket_neg_right, sub_eq_add_neg]

/-- **Core uniqueness lemma for commuting vector fields**: on a connected manifold `M`, any smooth
vector field `W` commuting with all generators `{P.ξ a}` and vanishing at a point `p ∈ M`
vanishes identically on `M`. -/
theorem eq_zero_of_commute_of_eq_zero [PreconnectedSpace M] (P : PreKLA I M)
    (W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hcomm : ∀ a x, mlieBracket I (P.ξ a) W x = 0)
    {p : M} (hp : W p = 0) (x : M) : W x = 0 := by
  let S : Set M := {y : M | W y = 0}
  have hS_closed : IsClosed S := by
    rw [show S = ⋂ b : Fin 3, (P.coords W b) ⁻¹' {0} by
      ext y; simp only [S, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
      change W y = 0 ↔ _
      refine ⟨fun hy b ↦ by simp [PreKLA.coords_def, hy], fun hy ↦ ?_⟩
      rw [← P.sum_coords_smul W y]; exact Finset.sum_eq_zero fun b _ ↦ by rw [hy b, zero_smul]]
    exact isClosed_iInter fun b ↦ isClosed_singleton.preimage (P.contMDiff_coords W b).continuous
  have hS_open : IsOpen S := by
    rw [isOpen_iff_forall_mem_open]; intro x₀ hx₀; let c := extChartAt I x₀
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp
      (extChartAt_target_mem_nhdsWithin (I := I) x₀)
    refine ⟨c.source ∩ c ⁻¹' Metric.ball (c x₀) r, fun y hy ↦ ?_,
      (continuousOn_extChartAt x₀).isOpen_inter_preimage (isOpen_extChartAt_source x₀)
        Metric.isOpen_ball, ⟨mem_extChartAt_source x₀, Metric.mem_ball_self hr⟩⟩
    let ℓ : ℝ → E := fun s ↦ c x₀ + s • (c y - c x₀)
    have hmaps : Set.MapsTo ℓ (Set.Icc 0 1) c.target := fun s hs ↦
      hball (((convex_ball (c x₀) r).inter I.convex_range).add_smul_sub_mem
        ⟨Metric.mem_ball_self hr, extChartAt_target_subset_range x₀ (mem_extChartAt_target x₀)⟩
        ⟨hy.2, extChartAt_target_subset_range x₀ (c.map_source hy.1)⟩ hs)
    let γ : ℝ → M := fun s ↦ c.symm (ℓ s)
    have hγ_cont : ContinuousOn γ (Set.Icc 0 1) := (continuousOn_extChartAt_symm x₀).comp
      (continuous_const.add (continuous_id.smul continuous_const)).continuousOn hmaps
    let e₀ := trivializationAt E (TangentSpace I : M → Type _) x₀
    let vTan : ∀ s : ℝ, TangentSpace I (γ s) := fun s ↦ e₀.symmL ℝ (γ s) (c y - c x₀)
    have hγ_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        HasMFDerivWithinAt 𝓘(ℝ, ℝ) I γ (Set.Icc 0 1) s ((1 : ℝ →L[ℝ] ℝ).smulRight (vTan s)) := by
      intro s hs; have hℓs : ℓ s ∈ c.target := hmaps hs
      refine (((contMDiffOn_extChartAt_symm (n := ∞) x₀).mdifferentiableOn
        (by simp) (ℓ s) hℓs).hasMFDerivWithinAt.comp s (by
          change HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
            (fun r : ℝ ↦ c x₀ + r • (c y - c x₀)) (Set.Icc 0 1) s _
          simpa using (((hasDerivAt_id s).smul_const (c y - c x₀)).const_add (c x₀)
            |>.hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt (s := Set.Icc 0 1))) hmaps).congr_mfderiv
        ?_
      ext
      change (mfderivWithin 𝓘(ℝ, E) I c.symm c.target (ℓ s)) ((1 : ℝ) • (c y - c x₀)) =
        (1 : ℝ) • vTan s
      rw [one_smul, one_smul]
      have hγs_src : γ s ∈ c.source := c.map_target hℓs
      have hnhds : c.target =ᶠ[𝓝 (ℓ s)] Set.range I := by
        rw [← nhdsWithin_eq_iff_eventuallyEqSet]
        refine le_antisymm (nhdsWithin_mono _ (extChartAt_target_subset_range x₀)) ?_
        have hmem := extChartAt_target_mem_nhdsWithin' (I := I) (x := x₀) hγs_src
        rw [c.right_inv hℓs] at hmem
        exact nhdsWithin_le_iff.mpr hmem
      rw [mfderivWithin_congr_set hnhds]
      have hsymm := congrArg (fun L ↦ L (c y - c x₀))
        (TangentBundle.symmL_trivializationAt (I := I) (by rwa [extChartAt_source] at hγs_src))
      rw [c.right_inv hℓs] at hsymm
      exact hsymm.symm
    let lf := P.toIsLocalFrameOnUniv
    let F : ℝ → Fin 3 → ℝ := fun s a ↦ (P.frameAt (γ s)).repr (vTan s) a
    have hF_cont (a : Fin 3) : ContinuousOn (fun s ↦ F s a) (Set.Icc 0 1) := by
      refine ((lf.continuousOn_coeff_totalSpace isOpen_univ a).comp
        ((e₀.continuousOn_invFun.comp (hγ_cont.prodMk continuousOn_const) fun s hs ↦ by
          rw [e₀.target_eq]; refine ⟨?_, Set.mem_univ _⟩
          change γ s ∈ (chartAt H x₀).source; rw [← extChartAt_source (I := I)]
          exact c.map_target (hmaps hs)).congr fun s hs ↦ by
            have hγs_base : γ s ∈ e₀.baseSet := by
              change γ s ∈ (chartAt H x₀).source; rw [← extChartAt_source (I := I)]
              exact c.map_target (hmaps hs)
            simp only [Function.comp_apply]
            exact e₀.mk_symm hγs_base (c y - c x₀))
        fun s _ ↦ Set.mem_univ _).congr fun s hs ↦ ?_
      have hγs_base : γ s ∈ e₀.baseSet := by
        change γ s ∈ (chartAt H x₀).source; rw [← extChartAt_source (I := I)]
        exact c.map_target (hmaps hs)
      change F s a = lf.coeff a (γ s) (e₀.symm (γ s) (c y - c x₀))
      rw [← e₀.symmL_apply (R := ℝ) hγs_base (c y - c x₀)]
      symm
      rw [IsLocalFrameOn.coeff_apply_of_mem lf (Set.mem_univ (γ s))
          (fun m ↦ e₀.symmL ℝ m (c y - c x₀)) a,
        show lf.toBasisAt (Set.mem_univ (γ s)) = P.frameAt (γ s) by
          ext k; simp [IsLocalFrameOn.toBasisAt_coe, P.frameAt_apply]]
    choose C_bound hC_bound using fun a : Fin 3 ↦
      isCompact_Icc.exists_bound_of_continuousOn (hF_cont a)
    have hC_nn (a : Fin 3) : 0 ≤ C_bound a :=
      (norm_nonneg (F 0 a)).trans (hC_bound a 0 ⟨le_rfl, zero_le_one⟩)
    let K : ℝ := ∑ c : Fin 3, ∑ b : Fin 3, ∑ a : Fin 3, C_bound a * |P.structConst a c b|
    let w : ℝ → Fin 3 → ℝ := fun s b ↦ P.coords W b (γ s)
    let w' : ℝ → Fin 3 → ℝ :=
      fun s b ↦ ∑ c : Fin 3, (- ∑ a : Fin 3, F s a * P.structConst a c b) * w s c
    have hw_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt w (w' s) (Set.Icc 0 1) s := by
      intro s hs; rw [hasDerivWithinAt_pi_fin]; intro b
      rw [hasDerivWithinAt_iff_hasFDerivWithinAt]
      refine (hasMFDerivWithinAt_iff_hasFDerivWithinAt.mp
        (((P.contMDiff_coords W b).mdifferentiableAt (by simp)).hasMFDerivAt
          |>.comp_hasMFDerivWithinAt s (hγ_deriv s hs))).congr_fderiv ?_
      ext
      change mvfderiv I (P.coords W b) (γ s) ((1 : ℝ) • vTan s) = (1 : ℝ) • w' s b
      rw [one_smul, one_smul]; symm
      rw [show vTan s = ∑ a : Fin 3, F s a • P.ξ a (γ s) by
        simp_rw [F, ← P.frameAt_apply (γ s)]; exact ((P.frameAt (γ s)).sum_repr (vTan s)).symm,
        map_sum]
      simp_rw [map_smul, smul_eq_mul, (commute_iff_coords_pde P W _).1 (hcomm _) b (γ s), mul_neg,
        Finset.mul_sum]
      rw [Finset.sum_neg_distrib, Finset.sum_comm]
      dsimp only [w', w]
      rw [Finset.sum_congr rfl fun c _ ↦ by rw [neg_mul, Finset.sum_mul], Finset.sum_neg_distrib]
      congr 1; exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
    have hw1 := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (f := w) (f' := w') (K := K)
      (continuousOn_pi.2 fun b ↦ (P.contMDiff_coords W b).continuous.comp_continuousOn hγ_cont)
      (fun s hs ↦ ((hw_deriv s ⟨hs.1, hs.2.le⟩).mono
        (Set.Icc_subset_Icc_left hs.1)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hs.2))
      (by ext b; change P.coords W b (γ 0) = 0
          rw [show γ 0 = x₀ by simp [γ, ℓ, c], PreKLA.coords_def, show W x₀ = 0 from hx₀,
            map_zero, Finsupp.coe_zero, Pi.zero_apply])
      (fun s hs ↦ by
        have hsIcc : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.le⟩
        have hK_nn : 0 ≤ K := Finset.sum_nonneg fun c _ ↦ Finset.sum_nonneg fun b _ ↦
          Finset.sum_nonneg fun a _ ↦ mul_nonneg (hC_nn a) (abs_nonneg _)
        rw [pi_norm_le_iff_of_nonneg (mul_nonneg hK_nn (norm_nonneg (w s)))]
        intro b
        calc ‖w' s b‖ ≤ ∑ c : Fin 3, |(- ∑ a : Fin 3, F s a * P.structConst a c b) * w s c| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ c : Fin 3, (∑ a : Fin 3, C_bound a * |P.structConst a c b|) * ‖w s‖ := by
            refine Finset.sum_le_sum fun c _ ↦ ?_; rw [abs_mul, abs_neg]
            have hin : |∑ a : Fin 3, F s a * P.structConst a c b| ≤
                ∑ a : Fin 3, C_bound a * |P.structConst a c b| :=
              (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun a _ ↦ by
                rw [abs_mul, ← Real.norm_eq_abs]
                exact mul_le_mul_of_nonneg_right (hC_bound a s hsIcc) (abs_nonneg _)
            exact mul_le_mul hin (norm_le_pi_norm (w s) c) (abs_nonneg _)
              (Finset.sum_nonneg fun a _ ↦ mul_nonneg (hC_nn a) (abs_nonneg _))
          _ = (∑ c : Fin 3, ∑ a : Fin 3, C_bound a * |P.structConst a c b|) * ‖w s‖ :=
            (Finset.sum_mul _ _ _).symm
          _ ≤ K * ‖w s‖ := mul_le_mul_of_nonneg_right ((Finset.single_le_sum
            (f := fun b' ↦ ∑ c : Fin 3, ∑ a : Fin 3, C_bound a * |P.structConst a c b'|)
            (fun b' _ ↦ Finset.sum_nonneg fun c _ ↦ Finset.sum_nonneg fun a _ ↦
              mul_nonneg (hC_nn a) (abs_nonneg _)) (Finset.mem_univ b)).trans_eq Finset.sum_comm)
            (norm_nonneg _))
      1 ⟨zero_le_one, le_rfl⟩
    have hγ1 : γ 1 = y := by
      simp only [γ, ℓ, one_smul, add_sub_cancel]; exact c.left_inv hy.1
    change W y = 0; rw [← P.sum_coords_smul W y]
    exact Finset.sum_eq_zero fun b _ ↦ by
      rw [show P.coords W b y = 0 by simpa [w, hγ1] using congrFun hw1 b, zero_smul]
  exact (IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨p, hp⟩).ge (Set.mem_univ x)

/-- **Pointwise structure constants of the invariant frame** at the normalization point `p`:
if `X.X i p = P.ξ i p` for all `i`, then `[X_i, X_j]_p = ∑ k, (- C_{ij}^k) • X_k(p)`. -/
theorem invariantFrame_structConst_at (P : PreKLA I M) (X : InvariantFrame P) (p : M)
    (hp : ∀ i, X.X i p = P.ξ i p) (i j : Fin 3) :
    mlieBracket I (X.X i) (X.X j) p = ∑ k, (- P.structConst i j k) • X.X k p := by
  let _ : Nonempty M := ⟨p⟩
  let W : Fin 3 → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := fun a ↦
    ⟨fun y ↦ P.coords (X.X i) a y • P.ξ a y,
      (P.contMDiff_coords (X.X i) a).smul_section (P.ξ a).contMDiff⟩
  have hWa (a : Fin 3) : mlieBracket I (W a) (X.X j) p =
      -(mvfderiv I (P.coords (X.X i) a) p (X.X j p)) • P.ξ a p +
        P.coords (X.X i) a p • mlieBracket I (P.ξ a) (X.X j) p :=
    mlieBracket_smul_left ((P.contMDiff_coords (X.X i) a).mdifferentiableAt (by simp))
      ((P.ξ a).contMDiff.mdifferentiableAt (by simp))
  conv_lhs =>
    rw [show (X.X i : Π y : M, TangentSpace I y) = fun y ↦ ∑ a, W a y from
      funext fun y ↦ (P.sum_coords_smul (X.X i) y).symm,
      mlieBracket_fin3_sum_left_char W (X.X j) p]
  simp_rw [hWa, X.commute _ j p, smul_zero, add_zero, hp j,
    fun a b : Fin 3 ↦ (commute_iff_coords_pde P (X.X i) a).1 (X.commute a i) b p,
    show ∀ m r : Fin 3, P.coords (X.X m) r p = if m = r then 1 else 0 from fun m r ↦ by
      rw [PreKLA.coords_def, hp m, ← P.frameAt_apply p m, Basis.repr_self, Finsupp.single_apply],
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, neg_neg, hp]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [structConst_antisymm P j i k]

/-- **Structure constants of the invariant frame** (`methodology.tex:185-193`):
if `X : InvariantFrame P` coincides with `P.ξ` at some `p : M`, then on a connected manifold `M`,
`[X_i, X_j] = ∑ k, (- C_{ij}^k) • X_k` everywhere on `M`. -/
theorem invariantFrame_structConst [PreconnectedSpace M] (P : PreKLA I M) (X : InvariantFrame P)
    (p : M) (hp : ∀ i, X.X i p = P.ξ i p) (i j : Fin 3) (x : M) :
    mlieBracket I (X.X i) (X.X j) x = ∑ k, (- P.structConst i j k) • X.X k x := by
  let _ : IsManifold I (minSmoothness ℝ 3) M :=
    IsManifold.of_le (m := minSmoothness ℝ 3) (n := ∞) (by simp)
  let _ : IsManifold I (∞ + 1) M := IsManifold.of_le (m := ∞ + 1) (n := ∞) (by simp)
  let brSec : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨mlieBracket I (X.X i) (X.X j), contMDiff_mlieBracket (X.X i).contMDiff (X.X j).contMDiff⟩
  let terms : Fin 3 → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    fun k ↦ (- P.structConst i j k) • X.X k
  let sumSec : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨fun z ↦ ∑ k : Fin 3, terms k z, ContMDiff.sum_section fun k _ ↦ (terms k).contMDiff⟩
  refine sub_eq_zero.mp (eq_zero_of_commute_of_eq_zero P (brSec - sumSec) (fun a y ↦ by
    rw [mlieBracket_sub_right_section]
    have hjac := leibniz_identity_mlieBracket_apply ((P.ξ a).contMDiff.of_le (by simp) y)
      ((X.X i).contMDiff.of_le (by simp) y) ((X.X j).contMDiff.of_le (by simp) y)
    rw [show mlieBracket I (P.ξ a) (X.X i) = 0 from funext (X.commute a i),
      show mlieBracket I (P.ξ a) (X.X j) = 0 from funext (X.commute a j),
      mlieBracket_zero_left, mlieBracket_zero_right, Pi.zero_apply, add_zero] at hjac
    rw [show mlieBracket I (P.ξ a) brSec y = 0 from hjac, zero_sub, neg_eq_zero]
    change mlieBracket I (P.ξ a) (fun z ↦ ∑ k : Fin 3, terms k z) y = 0
    rw [mlieBracket_fin3_sum_right_char (P.ξ a) terms y]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [show terms k = (- P.structConst i j k) • X.X k from rfl, ContMDiffSection.coe_smul,
      mlieBracket_const_smul_right ((X.X k).contMDiff.mdifferentiableAt (by simp)),
      X.commute a k y, smul_zero])
    (by change brSec p - sumSec p = 0
        exact sub_eq_zero.mpr (invariantFrame_structConst_at P X p hp i j)) x)

/-- The 3-dimensional real Lie subalgebra of smooth vector fields spanned by `{P.ξ a}`. -/
def preKLASubalgebra (P : PreKLA I M) :
    LieSubalgebra ℝ (Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :=
  { Submodule.span ℝ (Set.range P.ξ) with
    lie_mem' := by
      intro U V hU hV
      change U ∈ Submodule.span ℝ (Set.range P.ξ) at hU
      change V ∈ Submodule.span ℝ (Set.range P.ξ) at hV
      change ⁅U, V⁆ ∈ Submodule.span ℝ (Set.range P.ξ)
      rw [Submodule.mem_span_range_iff_exists_fun] at hU hV ⊢
      obtain ⟨u, rfl⟩ := hU; obtain ⟨v, rfl⟩ := hV
      refine ⟨fun c ↦ ∑ a : Fin 3, ∑ b : Fin 3, u a * v b * P.structConst a b c, ?_⟩
      simp_rw [sum_lie, lie_sum, smul_lie, lie_smul, smul_smul]
      have hξbr (a b : Fin 3) : ⁅P.ξ a, P.ξ b⁆ = ∑ c : Fin 3, P.structConst a b c • P.ξ c := by
        ext x; rw [sectionLie_apply, coe_section_sum_apply]
        simpa only [ContMDiffSection.coe_smul, Pi.smul_apply] using (P.bracket_eq a b x)
      simp_rw [hξbr, Finset.smul_sum, smul_smul, Finset.sum_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_comm] }

/-- The 3-dimensional real Lie subalgebra of smooth vector fields spanned by an invariant frame
`X` normalized at `p ∈ M`. -/
def invariantFrameSubalgebra [PreconnectedSpace M] (P : PreKLA I M) (X : InvariantFrame P)
    (p : M) (hp : ∀ i, X.X i p = P.ξ i p) :
    LieSubalgebra ℝ (Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :=
  { Submodule.span ℝ (Set.range X.X) with
    lie_mem' := by
      intro U V hU hV
      change U ∈ Submodule.span ℝ (Set.range X.X) at hU
      change V ∈ Submodule.span ℝ (Set.range X.X) at hV
      change ⁅U, V⁆ ∈ Submodule.span ℝ (Set.range X.X)
      rw [Submodule.mem_span_range_iff_exists_fun] at hU hV ⊢
      obtain ⟨u, rfl⟩ := hU; obtain ⟨v, rfl⟩ := hV
      refine ⟨fun k ↦ ∑ i : Fin 3, ∑ j : Fin 3, u i * v j * (-P.structConst i j k), ?_⟩
      simp_rw [sum_lie, lie_sum, smul_lie, lie_smul, smul_smul]
      have hXbr (i j : Fin 3) : ⁅X.X i, X.X j⁆ = ∑ k : Fin 3, (-P.structConst i j k) • X.X k := by
        ext x; rw [sectionLie_apply, coe_section_sum_apply]
        simpa only [ContMDiffSection.coe_smul, Pi.smul_apply] using
          (invariantFrame_structConst P X p hp i j x)
      simp_rw [hXbr, Finset.smul_sum, smul_smul, Finset.sum_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm] }

/-- Basis `{P.ξ a}` of `preKLASubalgebra P` when `M` is nonempty. -/
def preKLASubalgebraBasis [Nonempty M] (P : PreKLA I M) :
    Module.Basis (Fin 3) ℝ (preKLASubalgebra P) := by
  let e : Fin 3 → preKLASubalgebra P := fun a ↦ ⟨P.ξ a, Submodule.subset_span ⟨a, rfl⟩⟩
  have hli : LinearIndependent ℝ e := by
    obtain ⟨x₀⟩ := ‹Nonempty M›; rw [Fintype.linearIndependent_iff]; intro c hc
    have h0 : ∑ a : Fin 3, c a • P.ξ a x₀ = 0 := by
      have hx := congrArg (fun s : preKLASubalgebra P ↦ (s : Cₛ^∞⟮I; E, TangentSpace I⟯) x₀) hc
      rw [coe_lieSubalgebra_sum, coe_section_sum_apply] at hx
      simpa only [SetLike.val_smul, ContMDiffSection.coe_smul, Pi.smul_apply, ZeroMemClass.coe_zero,
        ContMDiffSection.coe_zero, Pi.zero_apply] using hx
    exact eq_of_sum_smul_eq_char (P.frameAt x₀) (P.frameAt_apply x₀)
      (by simpa using h0)
  refine Module.Basis.mk hli fun ⟨W, hW⟩ _ ↦ ?_
  change W ∈ Submodule.span ℝ (Set.range P.ξ) at hW
  rw [Submodule.mem_span_range_iff_exists_fun] at hW ⊢
  obtain ⟨c, rfl⟩ := hW
  exact ⟨c, Subtype.ext (by rw [coe_lieSubalgebra_sum]; rfl)⟩

private lemma preKLASubalgebraBasis_bracket [Nonempty M] (P : PreKLA I M) (a c : Fin 3) :
    ⁅preKLASubalgebraBasis P a, preKLASubalgebraBasis P c⁆ =
      ∑ b : Fin 3, P.structConst a c b • preKLASubalgebraBasis P b := by
  refine Subtype.ext ?_
  have hbi (k : Fin 3) : (preKLASubalgebraBasis P k : Cₛ^∞⟮I; E, TangentSpace I⟯) = P.ξ k := by
    simp [preKLASubalgebraBasis]
  rw [LieSubalgebra.coe_bracket, hbi a, hbi c, coe_lieSubalgebra_sum]
  ext x; rw [sectionLie_apply, coe_section_sum_apply]
  simpa only [SetLike.val_smul, hbi, ContMDiffSection.coe_smul, Pi.smul_apply] using
    P.bracket_eq a c x

/-- Non-vacuous instantiation of `adjointMatrix_eq_toMatrix_ad` on the Lie subalgebra
`preKLASubalgebra P` and its basis `preKLASubalgebraBasis P`. -/
theorem adjointMatrix_eq_toMatrix_ad_preKLASubalgebra [Nonempty M] (P : PreKLA I M) (a : Fin 3) :
    P.adjointMatrix a =
      LinearMap.toMatrix (preKLASubalgebraBasis P) (preKLASubalgebraBasis P)
        (LieAlgebra.ad ℝ (preKLASubalgebra P) (preKLASubalgebraBasis P a)) :=
  adjointMatrix_eq_toMatrix_ad P (preKLASubalgebra P) (preKLASubalgebraBasis P)
    (preKLASubalgebraBasis P) (fun _ ↦ rfl) (preKLASubalgebraBasis_bracket P) a

/-- Concrete non-vacuous witness of `adjointMatrix_eq_toMatrix_ad` on the canonical non-abelian
Bianchi V pre-KLA `bianchiVPreKLA` on `ℝ³`. -/
theorem adjointMatrix_bianchiV_eq_toMatrix_ad (a : Fin 3) :
    bianchiVPreKLA.adjointMatrix a =
      LinearMap.toMatrix (preKLASubalgebraBasis bianchiVPreKLA)
        (preKLASubalgebraBasis bianchiVPreKLA)
        (LieAlgebra.ad ℝ (preKLASubalgebra bianchiVPreKLA)
          (preKLASubalgebraBasis bianchiVPreKLA a)) :=
  adjointMatrix_eq_toMatrix_ad_preKLASubalgebra bianchiVPreKLA a

/-- Basis `{X.X i}` of `invariantFrameSubalgebra P X p hp`. -/
def invariantFrameSubalgebraBasis [PreconnectedSpace M] (P : PreKLA I M) (X : InvariantFrame P)
    (p : M) (hp : ∀ i, X.X i p = P.ξ i p) :
    Module.Basis (Fin 3) ℝ (invariantFrameSubalgebra P X p hp) := by
  let e : Fin 3 → invariantFrameSubalgebra P X p hp :=
    fun i ↦ ⟨X.X i, Submodule.subset_span ⟨i, rfl⟩⟩
  have hli : LinearIndependent ℝ e := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have h0 : ∑ i : Fin 3, c i • X.X i p = 0 := by
      have hx := congrArg
        (fun s : invariantFrameSubalgebra P X p hp ↦ (s : Cₛ^∞⟮I; E, TangentSpace I⟯) p) hc
      rw [coe_lieSubalgebra_sum, coe_section_sum_apply] at hx
      simpa only [SetLike.val_smul, ContMDiffSection.coe_smul, Pi.smul_apply, ZeroMemClass.coe_zero,
        ContMDiffSection.coe_zero, Pi.zero_apply] using hx
    exact eq_of_sum_smul_eq_char (X.frameAt p) (X.frameAt_apply p) (by simpa using h0)
  refine Module.Basis.mk hli fun ⟨W, hW⟩ _ ↦ ?_
  change W ∈ Submodule.span ℝ (Set.range X.X) at hW
  rw [Submodule.mem_span_range_iff_exists_fun] at hW ⊢
  obtain ⟨c, rfl⟩ := hW
  exact ⟨c, Subtype.ext (by rw [coe_lieSubalgebra_sum]; rfl)⟩

private def lieEquivOfNegatedStructConst
    {L_ξ L_X : Type*} [LieRing L_ξ] [LieAlgebra ℝ L_ξ] [LieRing L_X] [LieAlgebra ℝ L_X]
    (bξ : Module.Basis (Fin 3) ℝ L_ξ) (bX : Module.Basis (Fin 3) ℝ L_X)
    (C : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (hbrξ : ∀ i j, ⁅bξ i, bξ j⁆ = ∑ k, C i j k • bξ k)
    (hbrX : ∀ i j, ⁅bX i, bX j⁆ = ∑ k, (-C i j k) • bX k) :
    L_X ≃ₗ⁅ℝ⁆ L_ξ :=
  let e : L_X ≃ₗ[ℝ] L_ξ := (bX.equivFun.trans (LinearEquiv.neg ℝ)).trans bξ.equivFun.symm
  have he_apply (i : Fin 3) : e (bX i) = - bξ i := by
    change bξ.equivFun.symm (- bX.equivFun (bX i)) = - bξ i
    rw [map_neg, Basis.equivFun_symm_apply]
    simp [Basis.equivFun_self]
  { e with
    map_lie' := fun {u v} ↦ by
      have hlhs : e ⁅u, v⁆ =
          ∑ i : Fin 3, ∑ j : Fin 3, bX.repr u i • bX.repr v j • ∑ k : Fin 3, C i j k • bξ k := by
        conv_lhs => rw [← bX.sum_repr u, ← bX.sum_repr v]
        simp_rw [sum_lie, lie_sum, smul_lie, lie_smul, hbrX]
        simp only [map_sum, map_smul, he_apply]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        congr 2
        exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_neg, neg_smul, neg_neg]
      have hrhs : ⁅e u, e v⁆ =
          ∑ i : Fin 3, ∑ j : Fin 3, bX.repr u i • bX.repr v j • ∑ k : Fin 3, C i j k • bξ k := by
        conv_lhs => rw [← bX.sum_repr u, ← bX.sum_repr v]
        simp_rw [map_sum, map_smul, he_apply, sum_lie, lie_sum, smul_lie, lie_smul,
          lie_neg, neg_lie, neg_neg, hbrξ]
      exact hlhs.trans hrhs.symm }

/-- **Lie algebra isomorphism between IF and pre-KLA** (`methodology.tex:193`): the real Lie
algebra spanned by an invariant frame `X` normalized at `p ∈ M` is isomorphic to the Lie algebra
spanned by the pre-KLA `P` via `X_i ↦ -ξ_i`. -/
def invariantFrameLieEquivPreKLA [PreconnectedSpace M] (P : PreKLA I M)
    (X : InvariantFrame P) (p : M) (hp : ∀ i, X.X i p = P.ξ i p) :
    let _ : Nonempty M := ⟨p⟩
    invariantFrameSubalgebra P X p hp ≃ₗ⁅ℝ⁆ preKLASubalgebra P :=
  let _ : Nonempty M := ⟨p⟩
  lieEquivOfNegatedStructConst (preKLASubalgebraBasis P) (invariantFrameSubalgebraBasis P X p hp)
    P.structConst
    (preKLASubalgebraBasis_bracket P)
    (fun i j ↦ Subtype.ext <| by
      have hbi (k : Fin 3) :
          (invariantFrameSubalgebraBasis P X p hp k : Cₛ^∞⟮I; E, TangentSpace I⟯) = X.X k := by
        simp [invariantFrameSubalgebraBasis]
      rw [LieSubalgebra.coe_bracket, hbi i, hbi j, coe_lieSubalgebra_sum]
      ext x; rw [sectionLie_apply, coe_section_sum_apply]
      simpa only [SetLike.val_smul, hbi, ContMDiffSection.coe_smul, Pi.smul_apply] using
        invariantFrame_structConst P X p hp i j x)

/-- Nonemptiness witness for the Lie algebra isomorphism between `invariantFrameSubalgebra` and
`preKLASubalgebra` (`methodology.tex:193`). -/
theorem invariantFrame_lieEquiv_preKLA [PreconnectedSpace M] (P : PreKLA I M)
    (X : InvariantFrame P) (p : M) (hp : ∀ i, X.X i p = P.ξ i p) :
    let _ : Nonempty M := ⟨p⟩
    Nonempty (invariantFrameSubalgebra P X p hp ≃ₗ⁅ℝ⁆ preKLASubalgebra P) :=
  let _ : Nonempty M := ⟨p⟩
  ⟨invariantFrameLieEquivPreKLA P X p hp⟩

/-- **Bianchi type invariance** (`methodology.tex:193, 364`): on a connected manifold `M`, the Lie
subalgebra spanned by an invariant frame normalized at `p` and the Lie subalgebra spanned by the
pre-KLA belong to the exact same unique Bianchi--Behr type `T : BianchiType`. -/
theorem invariantFrame_same_bianchiType [PreconnectedSpace M] (P : PreKLA I M)
    (X : InvariantFrame P) (p : M) (hp : ∀ i, X.X i p = P.ξ i p) :
    ∃! T : BianchiType,
      Nonempty (preKLASubalgebra P ≃ₗ⁅ℝ⁆ BianchiAlgebra T) ∧
      Nonempty (invariantFrameSubalgebra P X p hp ≃ₗ⁅ℝ⁆ BianchiAlgebra T) := by
  let _ : Nonempty M := ⟨p⟩
  let bξ := preKLASubalgebraBasis P
  have hfin : Module.Finite ℝ (preKLASubalgebra P) := Module.Finite.of_basis bξ
  have hdim : Module.finrank ℝ (preKLASubalgebra P) = 3 := by
    rw [Module.finrank_eq_card_basis bξ, Fintype.card_fin]
  obtain ⟨T, ⟨eT⟩, huniq⟩ := existsUnique_bianchiType_lieEquiv (preKLASubalgebra P) hdim
  let iso := invariantFrameLieEquivPreKLA P X p hp
  exact ⟨T, ⟨⟨eT⟩, ⟨iso.trans eT⟩⟩, fun T' ⟨hT', _⟩ ↦ huniq T' hT'⟩

/-- **Uniqueness of the invariant frame** (`methodology.tex:333-345`): on a connected manifold `M`,
if two invariant frames `A` and `B` for `P` agree with `P.ξ` at some point `p ∈ M`, then
`A.X = B.X`. -/
theorem invariantFrame_unique [PreconnectedSpace M] (P : PreKLA I M)
    (A B : InvariantFrame P) (p : M) (hA : ∀ i, A.X i p = P.ξ i p) (hB : ∀ i, B.X i p = P.ξ i p) :
    ∀ i, A.X i = B.X i := by
  intro i; ext x
  refine sub_eq_zero.mp (eq_zero_of_commute_of_eq_zero P (A.X i - B.X i) (fun a y ↦ by
    rw [mlieBracket_sub_right_section, A.commute a i y, B.commute a i y, sub_zero])
    (by change A.X i p - B.X i p = 0; rw [hA i, hB i, sub_self]) x)

/-- Any smooth vector field `W` commuting with `{P.ξ a}` on a connected manifold `M` with
`W p = ∑ a, c a • P.ξ a p` equals `∑ j, c j • X.X j x` everywhere on `M`. -/
theorem eq_sum_invariantFrame_of_commute [PreconnectedSpace M] (P : PreKLA I M)
    (X : InvariantFrame P) (p : M) (hp : ∀ i, X.X i p = P.ξ i p)
    (W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (hcomm : ∀ a x, mlieBracket I (P.ξ a) W x = 0)
    (c : Fin 3 → ℝ) (hWp : W p = ∑ a, c a • P.ξ a p) (x : M) :
    W x = ∑ j, c j • X.X j x := by
  let _ : IsManifold I (∞ + 1) M := IsManifold.of_le (m := ∞ + 1) (n := ∞) (by simp)
  let terms : Fin 3 → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := fun j ↦ c j • X.X j
  let sumSec : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨fun z ↦ ∑ j : Fin 3, terms j z, ContMDiff.sum_section fun j _ ↦ (terms j).contMDiff⟩
  refine sub_eq_zero.mp (eq_zero_of_commute_of_eq_zero P (W - sumSec) (fun a y ↦ by
    rw [mlieBracket_sub_right_section, hcomm a y, zero_sub, neg_eq_zero]
    change mlieBracket I (P.ξ a) (fun z ↦ ∑ j : Fin 3, terms j z) y = 0
    rw [mlieBracket_fin3_sum_right_char (P.ξ a) terms y]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [show terms j = c j • X.X j from rfl, ContMDiffSection.coe_smul,
      mlieBracket_const_smul_right ((X.X j).contMDiff.mdifferentiableAt (by simp)),
      X.commute a j y, smul_zero]) (by
    change W p - ∑ j : Fin 3, c j • X.X j p = 0
    rw [sub_eq_zero, hWp]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hp j]) x)

/-- **`GL(3)` equivariance of the invariant frame** (`methodology.tex:333-345, 361`): if `X` is the
invariant frame normalized at `p`, and `Y` is a triple of smooth vector fields commuting with
`{P.ξ a}` with `Y_i(p) = ∑ a, y_{ia} ξ_a(p)` for an invertible constant matrix `y`, then
`Y_i = ∑ j, y_{ij} X_j`. -/
theorem invariantFrame_gl3_equivariance [PreconnectedSpace M] (P : PreKLA I M)
    (X : InvariantFrame P) (p : M) (hp : ∀ i, X.X i p = P.ξ i p)
    (Y : Fin 3 → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hY_comm : ∀ a i x, mlieBracket I (P.ξ a) (Y i) x = 0)
    (y : Matrix (Fin 3) (Fin 3) ℝ) (hy : IsUnit y.det) (hYp : ∀ i, Y i p = ∑ a, y i a • P.ξ a p) :
    ∀ i x, Y i x = ∑ j, y i j • X.X j x := by
  let _ : IsManifold I (∞ + 1) M := IsManifold.of_le (m := ∞ + 1) (n := ∞) (by simp)
  let Ytilde_sec : Fin 3 → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := fun j ↦
    ⟨fun z ↦ ∑ k : Fin 3, (y⁻¹ j k • Y k) z,
      ContMDiff.sum_section fun k _ ↦ contMDiff_const.smul_section (Y k).contMDiff⟩
  have hleft (j a : Fin 3) : (∑ k : Fin 3, y⁻¹ j k * y k a) = if j = a then 1 else 0 := by
    simpa [Matrix.mul_apply, Matrix.one_apply] using
      congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M j a) (Matrix.nonsing_inv_mul y hy)
  have hright (i k : Fin 3) : (∑ j : Fin 3, y i j * y⁻¹ j k) = if i = k then 1 else 0 := by
    simpa [Matrix.mul_apply, Matrix.one_apply] using
      congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M i k) (Matrix.mul_nonsing_inv y hy)
  have hinv_collapse {x : M} (W : Fin 3 → TangentSpace I x) (j : Fin 3) :
      (∑ k : Fin 3, y⁻¹ j k • ∑ a : Fin 3, y k a • W a) = W j := by
    simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul, hleft j, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  let Ytilde : InvariantFrame P :=
    { X := Ytilde_sec
      commute := fun a j x ↦ by
        change mlieBracket I (P.ξ a) (fun z ↦ ∑ k : Fin 3, (y⁻¹ j k • Y k) z) x = 0
        rw [mlieBracket_fin3_sum_right_char (P.ξ a) (fun k ↦ y⁻¹ j k • Y k) x]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [ContMDiffSection.coe_smul,
          mlieBracket_const_smul_right ((Y k).contMDiff.mdifferentiableAt (by simp)),
          hY_comm a k x, smul_zero]
      frameAt := X.frameAt
      frameAt_apply := fun x j ↦ (X.frameAt_apply x j).trans (by
        change X.X j x = ∑ k : Fin 3, y⁻¹ j k • Y k x
        simp_rw [fun k ↦ eq_sum_invariantFrame_of_commute P X p hp (Y k) (fun a z ↦ hY_comm a k z)
          (y k) (hYp k) x]
        exact (hinv_collapse (fun a ↦ X.X a x) j).symm) }
  have huniq := invariantFrame_unique P Ytilde X p (fun j ↦ by
    change ∑ k : Fin 3, y⁻¹ j k • Y k p = P.ξ j p
    simp_rw [hYp]; exact hinv_collapse (fun a ↦ P.ξ a p) j) hp
  intro i x
  rw [show Y i x = ∑ j, y i j • Ytilde_sec j x by
    change Y i x = ∑ j, y i j • ∑ k, y⁻¹ j k • Y k x
    simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul, hright i, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]]
  exact Finset.sum_congr rfl fun j _ ↦ congrArg (y i j • ·)
    (congrArg (fun s : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ ↦ s x) (huniq j))

end UniquenessAndStructureConstants

/-! ### 3. Naturality under Diffeomorphisms and `GL(3)` Transformations -/

section FrameTransformations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

section DiffeomorphismPushforward

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- Pushforward `Φ_* V` of a vector field `V` on `M` along a smooth diffeomorphism `Φ : M ≃ₘ^∞ N`,
implemented canonically as `VectorField.mpullback J I Φ.symm V`. -/
def pushforwardVectorField (Φ : M ≃ₘ^∞⟮I, J⟯ N) (V : Π x : M, TangentSpace I x) :
    Π y : N, TangentSpace J y :=
  VectorField.mpullback J I Φ.symm V

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [IsManifold I ∞ M] [IsManifold J ∞ N] in
@[simp, grind =] theorem pushforwardVectorField_apply (Φ : M ≃ₘ^∞⟮I, J⟯ N)
    (V : Π x : M, TangentSpace I x) (x : M) :
    pushforwardVectorField Φ V (Φ x) = mfderiv I J Φ x (V x) := by
  have h1 := (Φ.mfderiv_apply_mfderiv_symm_apply (by simp) x
    (pushforwardVectorField Φ V (Φ x))).symm
  have h2 := Φ.symm.mfderiv_apply_mpullback (by simp) V (Φ x)
  rw [pushforwardVectorField, h2, Φ.symm_apply_apply] at h1
  exact h1

/-- Smooth section pushforward `Φ_* V` along a smooth diffeomorphism `Φ : M ≃ₘ^∞ N`. -/
def pushforwardSection (Φ : M ≃ₘ^∞⟮I, J⟯ N)
    (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    Cₛ^∞⟮J; E', (TangentSpace J : N → Type _)⟯ :=
  ⟨pushforwardVectorField Φ V, by
    let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
    let _ : CompleteSpace E' := FiniteDimensional.completeSpace ℝ E'
    exact ContMDiff.mpullback_vectorField V.contMDiff Φ.symm.contMDiff
      (fun y ↦ Φ.symm.isInvertible_mfderiv (by simp)) (by simp)⟩

@[simp] theorem coe_pushforwardSection (Φ : M ≃ₘ^∞⟮I, J⟯ N)
    (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ⇑(pushforwardSection Φ V) = pushforwardVectorField Φ V := by rfl

/-- Naturality of the Lie bracket under diffeomorphism pushforward:
`[Φ_* V, Φ_* W] = Φ_* [V, W]`. -/
theorem mlieBracket_pushforward (Φ : M ≃ₘ^∞⟮I, J⟯ N)
    (V W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (y : N) :
    mlieBracket J (pushforwardSection Φ V) (pushforwardSection Φ W) y =
      pushforwardSection Φ ⟨mlieBracket I V W, by
        let _ : IsManifold I (∞ + 1) M := IsManifold.of_le (m := ∞ + 1) (n := ∞) (by simp)
        exact contMDiff_mlieBracket V.contMDiff W.contMDiff⟩ y := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let _ : CompleteSpace E' := FiniteDimensional.completeSpace ℝ E'
  let _ : IsManifold I (minSmoothness ℝ 2) M :=
    IsManifold.of_le (m := minSmoothness ℝ 2) (n := ∞) (by simp)
  let _ : IsManifold J (minSmoothness ℝ 2) N :=
    IsManifold.of_le (m := minSmoothness ℝ 2) (n := ∞) (by simp)
  exact (VectorField.mpullback_mlieBracket (V.contMDiff.mdifferentiableAt (by simp))
    (W.contMDiff.mdifferentiableAt (by simp)) (Φ.symm.contMDiffAt (x := y))
    (by simp : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω))).symm

/-- Pushforward of a `PreKLA` on `M` along a smooth diffeomorphism `Φ : M ≃ₘ^∞ N`, preserving
the same structure constants `P.structConst`. -/
def PreKLA.pushforward (Φ : M ≃ₘ^∞⟮I, J⟯ N) (P : PreKLA I M) : PreKLA J N where
  ξ a := pushforwardSection Φ (P.ξ a)
  frameAt y := (P.frameAt (Φ.symm y)).map
    ((Φ.symm.mfderivToContinuousLinearEquiv (by simp) y).symm.toLinearEquiv)
  frameAt_apply y a := by
    rw [Basis.map_apply, ContinuousLinearEquiv.coe_toLinearEquiv, coe_pushforwardSection]
    refine (Φ.symm.mfderivToContinuousLinearEquiv (by simp) y).injective ?_
    rw [ContinuousLinearEquiv.apply_symm_apply, P.frameAt_apply,
      ← ContinuousLinearEquiv.coe_coe, Diffeomorph.mfderivToContinuousLinearEquiv_coe,
      pushforwardVectorField, Φ.symm.mfderiv_apply_mpullback (by simp)]
  structConst := P.structConst
  bracket_eq a b y := by
    rw [mlieBracket_pushforward Φ (P.ξ a) (P.ξ b) y]
    obtain ⟨x, rfl⟩ := Φ.surjective y
    change pushforwardVectorField Φ (mlieBracket I (P.ξ a) (P.ξ b)) (Φ x) =
      ∑ c, P.structConst a b c • pushforwardVectorField Φ (P.ξ c) (Φ x)
    rw [pushforwardVectorField_apply, P.bracket_eq, map_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [map_smul, pushforwardVectorField_apply]

/-- **Diffeomorphism naturality of invariant frames** (`methodology.tex:348-358`):
if `Φ : M ≃ₘ^∞ N` pushes forward a pre-KLA `P` on `M` to `P.pushforward Φ` on `N`, then pushing
forward an invariant frame `X` of `P` normalized at `p` yields an invariant frame `Φ_* X` for
`P.pushforward Φ` normalized at `Φ p` (and agreeing with the unique IF for `P.pushforward Φ`
normalized at `Φ p` when `N` is connected). -/
def invariantFrame_pushforward (Φ : M ≃ₘ^∞⟮I, J⟯ N) (P : PreKLA I M) (X : InvariantFrame P) :
    InvariantFrame (P.pushforward Φ) where
  X i := pushforwardSection Φ (X.X i)
  commute a i y := by
    change mlieBracket J (pushforwardSection Φ (P.ξ a)) (pushforwardSection Φ (X.X i)) y = 0
    rw [mlieBracket_pushforward Φ (P.ξ a) (X.X i) y]
    obtain ⟨x, rfl⟩ := Φ.surjective y
    change pushforwardVectorField Φ (mlieBracket I (P.ξ a) (X.X i)) (Φ x) = 0
    rw [pushforwardVectorField_apply, X.commute a i x, map_zero]
  frameAt y := (X.frameAt (Φ.symm y)).map
    ((Φ.symm.mfderivToContinuousLinearEquiv (by simp) y).symm.toLinearEquiv)
  frameAt_apply y i := by
    rw [Basis.map_apply, ContinuousLinearEquiv.coe_toLinearEquiv, coe_pushforwardSection]
    refine (Φ.symm.mfderivToContinuousLinearEquiv (by simp) y).injective ?_
    rw [ContinuousLinearEquiv.apply_symm_apply, X.frameAt_apply,
      ← ContinuousLinearEquiv.coe_coe, Diffeomorph.mfderivToContinuousLinearEquiv_coe,
      pushforwardVectorField, Φ.symm.mfderiv_apply_mpullback (by simp)]

/-- Normalization of `invariantFrame_pushforward`: if `X_i(p) = ξ_i(p)` for all `i`, then
`(Φ_* X)_i(Φ p) = (Φ_* ξ)_i(Φ p)` for all `i`. -/
theorem invariantFrame_pushforward_normalized (Φ : M ≃ₘ^∞⟮I, J⟯ N) (P : PreKLA I M)
    (X : InvariantFrame P) {p : M} (hp : ∀ i, X.X i p = P.ξ i p) (i : Fin 3) :
    (invariantFrame_pushforward Φ P X).X i (Φ p) = (P.pushforward Φ).ξ i (Φ p) := by
  change pushforwardVectorField Φ (X.X i) (Φ p) = pushforwardVectorField Φ (P.ξ i) (Φ p)
  rw [pushforwardVectorField_apply, pushforwardVectorField_apply, hp i]

end DiffeomorphismPushforward

section GL3Transformation

attribute [local instance] sectionLieRing sectionLieAlgebra

private def gl3LinearEquiv {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : Module.Basis (Fin 3) ℝ V) (φ : Matrix (Fin 3) (Fin 3) ℝ) (hφ : IsUnit φ.det) :
    V ≃ₗ[ℝ] V :=
  B.equivFun.trans <| (Matrix.toLin' φᵀ).equivOfDetNeZero
    (by
      rw [LinearMap.det_toLin', Matrix.det_transpose]
      exact hφ.ne_zero) |>.trans B.equivFun.symm

private theorem gl3LinearEquiv_basis_apply {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : Module.Basis (Fin 3) ℝ V) (φ : Matrix (Fin 3) (Fin 3) ℝ) (hφ : IsUnit φ.det)
    (s : Fin 3) :
    gl3LinearEquiv B φ hφ (B s) = ∑ a : Fin 3, φ s a • B a := by
  change B.equivFun.symm (Matrix.mulVec φᵀ (B.equivFun (B s))) = ∑ a : Fin 3, φ s a • B a
  have hmul : Matrix.mulVec φᵀ (B.equivFun (B s)) = fun a ↦ φ s a := by
    ext a
    rw [Matrix.mulVec, dotProduct]
    simp [Basis.equivFun_self, Matrix.transpose_apply]
  rw [hmul, Basis.equivFun_symm_apply]

/-- Linear change of basis `ξ'_s = ∑ a, φ s a • ξ a` of a pre-KLA by an invertible constant
matrix `φ : Matrix (Fin 3) (Fin 3) ℝ`. -/
def PreKLA.gl3Transform (P : PreKLA I M) (φ : Matrix (Fin 3) (Fin 3) ℝ) (hφ : IsUnit φ.det) :
    PreKLA I M where
  ξ s := ⟨fun x ↦ ∑ a : Fin 3, φ s a • P.ξ a x,
    ContMDiff.sum_section fun a _ ↦ contMDiff_const.smul_section (P.ξ a).contMDiff⟩
  frameAt x := (P.frameAt x).map (gl3LinearEquiv (P.frameAt x) φ hφ)
  frameAt_apply x s := by
    rw [Basis.map_apply, gl3LinearEquiv_basis_apply]
    exact Finset.sum_congr rfl fun a _ ↦ congrArg (φ s a • ·) (P.frameAt_apply x a)
  structConst s t u :=
    ∑ a, ∑ b, ∑ c, φ s a * φ t b * P.structConst a b c * φ⁻¹ c u
  bracket_eq s t x := by
    let _ : IsManifold I (∞ + 1) M := IsManifold.of_le (m := ∞ + 1) (n := ∞) (by simp)
    let W (r : Fin 3) : Fin 3 → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
      fun a ↦ φ r a • P.ξ a
    let Wsum (r : Fin 3) : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
      ⟨fun y ↦ ∑ a : Fin 3, W r a y, ContMDiff.sum_section fun a _ ↦ (W r a).contMDiff⟩
    change mlieBracket I (Wsum s) (Wsum t) x =
      ∑ u : Fin 3, (∑ a, ∑ b, ∑ c, φ s a * φ t b * P.structConst a b c * φ⁻¹ c u) •
        ∑ d : Fin 3, φ u d • P.ξ d x
    have hlhs : mlieBracket I (Wsum s) (Wsum t) x =
        ∑ c : Fin 3, (∑ a : Fin 3, ∑ b : Fin 3, φ s a * φ t b * P.structConst a b c) • P.ξ c x := by
      change mlieBracket I (fun y ↦ ∑ a : Fin 3, W s a y) (Wsum t) x = _
      rw [mlieBracket_fin3_sum_left_char (W s) (Wsum t) x]
      have hstep (a : Fin 3) : mlieBracket I (W s a) (Wsum t) x =
          ∑ c : Fin 3, (∑ b : Fin 3, φ s a * φ t b * P.structConst a b c) • P.ξ c x := by
        rw [show W s a = φ s a • P.ξ a from rfl, ContMDiffSection.coe_smul,
          mlieBracket_const_smul_left ((P.ξ a).contMDiff.mdifferentiableAt (by simp))]
        change φ s a • mlieBracket I (P.ξ a) (fun y ↦ ∑ b : Fin 3, W t b y) x = _
        rw [mlieBracket_fin3_sum_right_char (P.ξ a) (W t) x]
        have hWt (b : Fin 3) : mlieBracket I (P.ξ a) (W t b) x =
            φ t b • mlieBracket I (P.ξ a) (P.ξ b) x := by
          rw [show W t b = φ t b • P.ξ b from rfl, ContMDiffSection.coe_smul,
            mlieBracket_const_smul_right ((P.ξ b).contMDiff.mdifferentiableAt (by simp))]
        simp_rw [hWt, P.bracket_eq a _ x, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [← Finset.sum_smul]
        exact congrArg (· • P.ξ c x) (Finset.sum_congr rfl fun b _ ↦ by ring)
      simp_rw [hstep]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [← Finset.sum_smul]
    rw [hlhs]
    symm
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [← Finset.sum_smul]
    refine congrArg (· • P.ξ d x) ?_
    have hinv (c : Fin 3) : ∑ u : Fin 3, φ⁻¹ c u * φ u d = if c = d then 1 else 0 := by
      simpa [Matrix.mul_apply, Matrix.one_apply] using
        congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M c d) (Matrix.nonsing_inv_mul φ hφ)
    calc
      (∑ u : Fin 3, (∑ a, ∑ b, ∑ c, φ s a * φ t b * P.structConst a b c * φ⁻¹ c u) * φ u d)
        = ∑ a, ∑ b, ∑ c, (φ s a * φ t b * P.structConst a b c) * ∑ u, φ⁻¹ c u * φ u d := by
          simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.sum_comm]
      _ = ∑ a, ∑ b, φ s a * φ t b * P.structConst a b d := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          have hsum : (∑ c : Fin 3, (φ s a * φ t b * P.structConst a b c) *
              ∑ u : Fin 3, φ⁻¹ c u * φ u d) =
              ∑ c : Fin 3, if c = d then φ s a * φ t b * P.structConst a b c else 0 :=
            Finset.sum_congr rfl fun c _ ↦ by rw [hinv c]; split_ifs <;> ring
          rw [hsum, Finset.sum_ite_eq']
          simp

/-- Transformed invariant frame `X'_s = ∑ i, φ s i • X_i` associated to `P.gl3Transform φ hφ`. -/
def invariantFrame_gl3Transform (P : PreKLA I M) (X : InvariantFrame P)
    (φ : Matrix (Fin 3) (Fin 3) ℝ) (hφ : IsUnit φ.det) :
    InvariantFrame (P.gl3Transform φ hφ) where
  X s := ⟨fun x ↦ ∑ i : Fin 3, φ s i • X.X i x,
    ContMDiff.sum_section fun i _ ↦ contMDiff_const.smul_section (X.X i).contMDiff⟩
  commute r s x := by
    let _ : IsManifold I (∞ + 1) M := IsManifold.of_le (m := ∞ + 1) (n := ∞) (by simp)
    let U : Fin 3 → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := fun a ↦ φ r a • P.ξ a
    let V : Fin 3 → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := fun i ↦ φ s i • X.X i
    let Vsum : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
      ⟨fun y ↦ ∑ i : Fin 3, V i y, ContMDiff.sum_section fun i _ ↦ (V i).contMDiff⟩
    change mlieBracket I (fun y ↦ ∑ a : Fin 3, U a y) Vsum x = 0
    rw [mlieBracket_fin3_sum_left_char U Vsum x]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [show U a = φ r a • P.ξ a from rfl, ContMDiffSection.coe_smul,
      mlieBracket_const_smul_left ((P.ξ a).contMDiff.mdifferentiableAt (by simp))]
    change φ r a • mlieBracket I (P.ξ a) (fun y ↦ ∑ i : Fin 3, V i y) x = 0
    rw [mlieBracket_fin3_sum_right_char (P.ξ a) V x]
    have hVi : ∑ i : Fin 3, mlieBracket I (P.ξ a) (V i) x = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rw [show V i = φ s i • X.X i from rfl, ContMDiffSection.coe_smul,
          mlieBracket_const_smul_right ((X.X i).contMDiff.mdifferentiableAt (by simp)),
          X.commute a i x, smul_zero]
    rw [hVi, smul_zero]
  frameAt x := (X.frameAt x).map (gl3LinearEquiv (X.frameAt x) φ hφ)
  frameAt_apply x s := by
    rw [Basis.map_apply, gl3LinearEquiv_basis_apply]
    exact Finset.sum_congr rfl fun i _ ↦ congrArg (φ s i • ·) (X.frameAt_apply x i)

/-- Normalization of `invariantFrame_gl3Transform`: if `X_i(p) = ξ_i(p)` for all `i`, then
`X'_s(p) = ξ'_s(p)` for all `s`. -/
theorem invariantFrame_gl3Transform_normalized (P : PreKLA I M) (X : InvariantFrame P)
    (φ : Matrix (Fin 3) (Fin 3) ℝ) (hφ : IsUnit φ.det) {p : M} (hp : ∀ i, X.X i p = P.ξ i p)
    (s : Fin 3) :
    (invariantFrame_gl3Transform P X φ hφ).X s p = (P.gl3Transform φ hφ).ξ s p := by
  change ∑ i : Fin 3, φ s i • X.X i p = ∑ a : Fin 3, φ s a • P.ξ a p
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hp i]

/-- **`GL(3)` naturality for invariant frame components** (`methodology.tex:361`):
under `ξ'_s = ∑ a, φ_{sa} ξ_a`, the components `X'_s^t` of the transformed invariant frame
`X'_s = ∑ i, φ_{si} X_i` with respect to `{ξ'_t}` transform as
`X'_s^t = ∑ i, ∑ a, φ_{si} X_i^a (φ⁻¹)_{at}`. -/
theorem invariantFrame_gl3Transform_coords (P : PreKLA I M) (X : InvariantFrame P)
    (φ : Matrix (Fin 3) (Fin 3) ℝ) (hφ : IsUnit φ.det) (s t : Fin 3) (x : M) :
    (P.gl3Transform φ hφ).coords ((invariantFrame_gl3Transform P X φ hφ).X s) t x =
      ∑ i : Fin 3, ∑ a : Fin 3, φ s i * P.coords (X.X i) a x * φ⁻¹ a t := by
  let P' := P.gl3Transform φ hφ
  let X' := invariantFrame_gl3Transform P X φ hφ
  let c : Fin 3 → ℝ := fun u ↦ ∑ i : Fin 3, ∑ a : Fin 3, φ s i * P.coords (X.X i) a x * φ⁻¹ a u
  have hexp : X'.X s x = ∑ u : Fin 3, c u • P'.ξ u x := by
    have hlhs : (∑ i : Fin 3, φ s i • X.X i x) =
        ∑ b : Fin 3, ∑ i : Fin 3, (φ s i * P.coords (X.X i) b x) • P.ξ b x := by
      have hexpi (i : Fin 3) : φ s i • X.X i x =
          ∑ b : Fin 3, (φ s i * P.coords (X.X i) b x) • P.ξ b x := by
        rw [← P.sum_coords_smul (X.X i) x, Finset.smul_sum]
        exact Finset.sum_congr rfl fun b _ ↦ smul_smul _ _ _
      rw [Finset.sum_congr rfl fun i _ ↦ hexpi i, Finset.sum_comm]
    have hrhs : (∑ u : Fin 3, c u • ∑ b : Fin 3, φ u b • P.ξ b x) =
        ∑ b : Fin 3, ∑ u : Fin 3, (c u * φ u b) • P.ξ b x := by
      simp_rw [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
    change (∑ i : Fin 3, φ s i • X.X i x) = ∑ u : Fin 3, c u • ∑ b : Fin 3, φ u b • P.ξ b x
    rw [hlhs, hrhs]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← Finset.sum_smul, ← Finset.sum_smul]
    refine congrArg (· • P.ξ b x) ?_
    have hinv (a : Fin 3) : ∑ u : Fin 3, φ⁻¹ a u * φ u b = if a = b then 1 else 0 := by
      simpa [Matrix.mul_apply, Matrix.one_apply] using
        congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M a b) (Matrix.nonsing_inv_mul φ hφ)
    symm
    calc
      (∑ u : Fin 3, c u * φ u b)
        = ∑ i : Fin 3, ∑ a : Fin 3,
            (φ s i * P.coords (X.X i) a x) * ∑ u : Fin 3, φ⁻¹ a u * φ u b := by
          simp_rw [c, Finset.sum_mul, Finset.mul_sum, mul_assoc]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]
      _ = ∑ i : Fin 3, φ s i * P.coords (X.X i) b x := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hsum : (∑ a : Fin 3, (φ s i * P.coords (X.X i) a x) *
              ∑ u : Fin 3, φ⁻¹ a u * φ u b) =
              ∑ a : Fin 3, if a = b then φ s i * P.coords (X.X i) a x else 0 :=
            Finset.sum_congr rfl fun a _ ↦ by rw [hinv a]; split_ifs <;> ring
          rw [hsum, Finset.sum_ite_eq']
          simp
  have hrepr : P'.coords (X'.X s) t x = ((P'.frameAt x).repr (X'.X s x)) t := rfl
  rw [hrepr, hexp]
  simp_rw [← P'.frameAt_apply x]
  rw [Basis.repr_sum_self]

/-- **Constant-scaling invariance of IF components**: scaling `ξ'_s = γ • ξ_s` by a nonzero
real constant `γ ≠ 0` (`φ = γ • 1`) leaves the invariant frame coordinate functions unchanged:
`(P.gl3Transform (γ • 1) _).coords (X'_s) t x = P.coords (X_s) t x`. -/
theorem invariantFrame_constScale_coords (P : PreKLA I M) (X : InvariantFrame P)
    {γ : ℝ} (hγ : γ ≠ 0)
    (hφ : IsUnit (γ • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det := by
      rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
      exact (pow_ne_zero 3 hγ).isUnit)
    (s t : Fin 3) (x : M) :
    (P.gl3Transform (γ • 1) hφ).coords
      ((invariantFrame_gl3Transform P X (γ • 1) hφ).X s) t x =
      P.coords (X.X s) t x := by
  rw [invariantFrame_gl3Transform_coords]
  have hinv : (γ • (1 : Matrix (Fin 3) (Fin 3) ℝ))⁻¹ = γ⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    refine Matrix.inv_eq_left_inv ?_
    rw [smul_mul_smul_comm, one_mul, inv_mul_cancel₀ hγ, one_smul]
  rw [hinv]
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, ite_mul,
    mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  rw [mul_assoc, mul_comm _ γ⁻¹, ← mul_assoc, mul_inv_cancel₀ hγ, one_mul]

/-- A `GL(3)` transformation preserves the Lie algebra `preKLASubalgebra P` (hence preserves the
Bianchi--Behr class of the pre-KLA). -/
theorem preKLASubalgebra_gl3Transform_eq (P : PreKLA I M) (φ : Matrix (Fin 3) (Fin 3) ℝ)
    (hφ : IsUnit φ.det) :
    preKLASubalgebra (P.gl3Transform φ hφ) = preKLASubalgebra P := by
  apply LieSubalgebra.ext
  intro W
  change W ∈ Submodule.span ℝ (Set.range (P.gl3Transform φ hφ).ξ) ↔
    W ∈ Submodule.span ℝ (Set.range P.ξ)
  refine ⟨fun hW ↦ ?_, fun hW ↦ ?_⟩
  · refine Submodule.span_le.mpr ?_ hW
    rintro _ ⟨s, rfl⟩
    have hsec : (P.gl3Transform φ hφ).ξ s = ∑ a : Fin 3, φ s a • P.ξ a := by
      ext x; rw [coe_section_sum_apply]; rfl
    rw [hsec]
    exact sum_mem fun a _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  · refine Submodule.span_le.mpr ?_ hW
    rintro _ ⟨b, rfl⟩
    have hsec : P.ξ b = ∑ s : Fin 3, φ⁻¹ b s • (P.gl3Transform φ hφ).ξ s := by
      ext x
      rw [coe_section_sum_apply]
      change P.ξ b x = ∑ s : Fin 3, φ⁻¹ b s • ∑ a : Fin 3, φ s a • P.ξ a x
      simp_rw [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      have hinv (a : Fin 3) : ∑ s : Fin 3, φ⁻¹ b s * φ s a = if b = a then 1 else 0 := by
        simpa [Matrix.mul_apply, Matrix.one_apply] using
          congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M b a) (Matrix.nonsing_inv_mul φ hφ)
      simp_rw [← Finset.sum_smul, hinv, ite_smul, one_smul, zero_smul]
      rw [Finset.sum_ite_eq]; simp
    rw [hsec]
    exact sum_mem fun s _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)

end GL3Transformation

end FrameTransformations

end Papers.arxiv_2408_04938

end
