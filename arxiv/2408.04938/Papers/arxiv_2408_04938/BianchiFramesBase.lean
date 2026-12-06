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

public import Papers.arxiv_2408_04938.Characteristics
public import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic

import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Cartan Role Reversal and Table 1 Master Formalism (Section 2 & Remark 4.10)

Foundation for Section 2 (*From KVFs to metric frame*, Table 1) and Remark 4.10 (Section 4.3) of
Scholtens, Seri, Waalkens, and van de Weygaert, *Fundamental Cosmic Anisotropy and its
Ramifications I: Killing vector fields and constructing their metric* (`arXiv:2408.04938v4`).

## Main declarations

* `cartanStructure_iff_mlieBracket`, `cartanStructure_form_iff_mlieBracket`, `preKLAOfCartan`,
  `mlieDerivForm_of_commute_dual`, `isKillingField_liftSpatial_of_coframe`,
  `isKillingField_liftSpatial_invariantFrame_of_coframe`, `roleReversalPreKLA`,
  `roleReversalInvariantFrame`, `roleReversalDualFrame`, `roleReversal_isKillingField_liftSpatial`:
  Remark 4.10 (`\label{rem:jantzen}`, `methodology.tex:303-328`) on Maurer--Cartan structure
  equations `de^i = -(1/2) C^i_{ab} e^a ∧ e^b` and the role-reversal Killing vector field
  corollary.
* `tripleLinear`, `contDiff_coordP`, `contDiff_coordQ`, `contDiff_coordR`,
  `hasFDerivAt_triple_const`, `hasFDerivAt_triple_p`, `hasFDerivAt_triple_q`,
  `hasFDerivAt_triple_r`, `hasFDerivAt_triple_neg_p`, `hasFDerivAt_triple_neg_q`,
  `hasFDerivAt_triple_exp_mul_r`, `hasFDerivAt_triple_r_exp_r`, `hasFDerivAt_triple_neg_add_pq`,
  `mvfderiv_triple_comp`, `table2Section`, `table2BasisAt`, `commute_table2Section_iff`,
  `commute_table2Section_of_pde`, `table2InvariantFrameAlg`, `table2InvariantFrame`,
  `table2Section_normalized`, `mvfderiv_mlieBracket_preKLA`: master PDE reduction and
  invariant-frame construction for Table 1.

## Source correspondence

* `methodology.tex`:
  * Section 4.3 Remark 4.10 (`\label{rem:jantzen}`, lines 303--328): Maurer--Cartan structure
    equations and role-reversal Killing corollary.
* `results.tex`:
  * Section 2 Table 1 (`\label{tab:forms}`, lines 40--59): generic coordinate-matrix reduction and
    Frobenius commutator identity (instantiated per Bianchi type in `BianchiFramesPart1.lean` and
    `BianchiFramesPart2.lean`, with formalization-note disproofs and 3D witnesses in
    `BianchiFrames.lean`).
-/

public section

noncomputable section

open Bundle FiberBundle Filter LieAlgebra Manifold Module Set TauCeti TauCeti.Manifold VectorField
open scoped ContDiff Manifold Matrix Topology

namespace Papers.arxiv_2408_04938

/-! ### 1. Cartan Structure Equations and Role-Reversal Killing Corollary -/

section CartanRoleReversal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private lemma cartan_lhs_eval (ξ : Fin 3 → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (e : Fin 3 → SmoothForm I M ℝ 1)
    (he : ∀ i j x, (e i).1 x ![ξ j x] = if i = j then 1 else 0) (i j k : Fin 3) (x : M) :
    mextDeriv (e i).1 x ![ξ j x, ξ k x] = -(e i).1 x ![mlieBracket I (ξ j) (ξ k) x] := by
  let _ : IsManifold I 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  rw [TauCeti.SmoothForm.mextDeriv_apply_one
    ((ξ j).contMDiff.mdifferentiableAt (by simp))
    ((ξ k).contMDiff.mdifferentiableAt (by simp)),
    show (fun y ↦ (e i).1 y ![ξ k y]) = fun _ ↦ if i = k then (1 : ℝ) else 0 from
      funext (he i k),
    show (fun y ↦ (e i).1 y ![ξ j y]) = fun _ ↦ if i = j then (1 : ℝ) else 0 from
      funext (he i j),
    mvfderiv_const, mvfderiv_const, zero_apply, zero_apply, sub_zero, zero_sub]

private lemma cartan_rhs_eval (ξ : Fin 3 → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (e : Fin 3 → SmoothForm I M ℝ 1)
    (he : ∀ i j x, (e i).1 x ![ξ j x] = if i = j then 1 else 0)
    (C : Fin 3 → Fin 3 → Fin 3 → ℝ) (hC : ∀ i l m, C i l m = -C i m l)
    (i j k : Fin 3) (x : M) :
    -(1 / 2 : ℝ) * ∑ l : Fin 3, ∑ m : Fin 3,
      C i l m * (SmoothForm.wedge (e l) (e m)).1 x ![ξ j x, ξ k x] = -C i j k := by
  simp_rw [TauCeti.SmoothForm.wedge_apply_one_one, he, mul_sub, Finset.sum_sub_distrib]
  have h1 : (∑ l : Fin 3, ∑ m : Fin 3,
      C i l m * ((if l = j then (1 : ℝ) else 0) * (if m = k then 1 else 0))) = C i j k := by
    fin_cases j <;> fin_cases k <;> simp
  have h2 : (∑ l : Fin 3, ∑ m : Fin 3,
      C i l m * ((if l = k then (1 : ℝ) else 0) * (if m = j then 1 else 0))) = C i k j := by
    fin_cases j <;> fin_cases k <;> simp
  rw [h1, h2, hC i k j]; ring

private lemma expand_sum_of_dual (ξ : Fin 3 → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (frameAt : ∀ x : M, Module.Basis (Fin 3) ℝ (TangentSpace I x))
    (hframe : ∀ x i, frameAt x i = ξ i x) (e : Fin 3 → SmoothForm I M ℝ 1)
    (he : ∀ i j x, (e i).1 x ![ξ j x] = if i = j then 1 else 0) (x : M)
    (v : TangentSpace I x) :
    v = ∑ i : Fin 3, (e i).1 x ![v] • ξ i x := by
  have hv : v = ∑ j : Fin 3, (frameAt x).repr v j • ξ j x := by
    simp_rw [← hframe x]; exact ((frameAt x).sum_repr v).symm
  have hcoord (i : Fin 3) : (e i).1 x ![v] = (frameAt x).repr v i := by
    conv_lhs => rw [hv]
    let L : TangentSpace I x →L[ℝ] ℝ :=
      (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1)).symm
        ((e i).1 x)
    have hL (w : TangentSpace I x) : (e i).1 x ![w] = L w := by
      simp [L, Matrix.vec_single_eq_const]
    rw [hL, map_sum]; simp_rw [map_smul, smul_eq_mul, ← hL, he i]; simp
  conv_lhs => rw [hv]
  exact Finset.sum_congr rfl fun i _ ↦ congrArg (· • ξ i x) (hcoord i).symm

/-- **Cartan structure equations vs. Lie bracket commutation** (Remark 4.10,
`methodology.tex:318-321`): for a global smooth frame `{ξ_a}` with dual 1-forms `{e^i}`
(`e^i(ξ_j) = δ^i_j`) and skew-symmetric constants `C^i_{lm} = -C^i_{ml}`, Cartan's structure
equation `de^i = -(1/2) ∑ l m, C^i_{lm} e^l ∧ e^m` holds on frame pairs `(ξ_j, ξ_k)` if and only
if `[ξ_j, ξ_k] = ∑ i, C^i_{jk} ξ_i`. -/
theorem cartanStructure_iff_mlieBracket
    (ξ : Fin 3 → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (frameAt : ∀ x : M, Module.Basis (Fin 3) ℝ (TangentSpace I x))
    (hframe : ∀ x i, frameAt x i = ξ i x) (e : Fin 3 → SmoothForm I M ℝ 1)
    (he : ∀ i j x, (e i).1 x ![ξ j x] = if i = j then 1 else 0)
    (C : Fin 3 → Fin 3 → Fin 3 → ℝ) (hC : ∀ i l m, C i l m = -C i m l) :
    (∀ i j k x, mextDeriv (e i).1 x ![ξ j x, ξ k x] =
      -(1 / 2 : ℝ) * ∑ l : Fin 3, ∑ m : Fin 3,
        C i l m * (SmoothForm.wedge (e l) (e m)).1 x ![ξ j x, ξ k x]) ↔
      ∀ j k x, mlieBracket I (ξ j) (ξ k) x = ∑ i : Fin 3, C i j k • ξ i x := by
  constructor
  · intro h j k x
    have hcoeff (i : Fin 3) : (e i).1 x ![mlieBracket I (ξ j) (ξ k) x] = C i j k := by
      have hi := h i j k x
      rw [cartan_lhs_eval ξ e he i j k x, cartan_rhs_eval ξ e he C hC i j k x] at hi
      linarith
    calc mlieBracket I (ξ j) (ξ k) x
        = ∑ i : Fin 3, (e i).1 x ![mlieBracket I (ξ j) (ξ k) x] • ξ i x :=
            expand_sum_of_dual ξ frameAt hframe e he x _
      _ = ∑ i : Fin 3, C i j k • ξ i x :=
            Finset.sum_congr rfl fun i _ ↦ by rw [hcoeff i]
  · intro h i j k x
    rw [cartan_lhs_eval ξ e he i j k x, cartan_rhs_eval ξ e he C hC i j k x, h j k x]
    let L : TangentSpace I x →L[ℝ] ℝ :=
      (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1)).symm
        ((e i).1 x)
    have hL (w : TangentSpace I x) : (e i).1 x ![w] = L w := by
      simp [L, Matrix.vec_single_eq_const]
    rw [hL, map_sum]; simp_rw [map_smul, smul_eq_mul, ← hL, he i]; simp

private lemma alt2_eq_of_basis_apply {V : Type*} [TopologicalSpace V] [AddCommGroup V]
    [Module ℝ V] (ξ : Fin 3 → V) (b : Module.Basis (Fin 3) ℝ V) (hb : ∀ i, b i = ξ i)
    {α β : V [⋀^Fin 2]→L[ℝ] ℝ} (h : ∀ j k, α ![ξ j, ξ k] = β ![ξ j, ξ k]) :
    α = β := by
  ext v
  have hv0 : v 0 = ∑ j : Fin 3, b.repr (v 0) j • ξ j := by
    simp_rw [← hb]; exact (b.sum_repr (v 0)).symm
  have hv1 : v 1 = ∑ k : Fin 3, b.repr (v 1) k • ξ k := by
    simp_rw [← hb]; exact (b.sum_repr (v 1)).symm
  have hv : v = ![v 0, v 1] := (FinVec.etaExpand_eq v).symm
  have hsum (γ : V [⋀^Fin 2]→L[ℝ] ℝ) : γ v =
      ∑ j : Fin 3, ∑ k : Fin 3, (b.repr (v 0) j * b.repr (v 1) k) * γ ![ξ j, ξ k] := by
    conv_lhs => rw [hv, hv0, hv1]
    have h0 : (![∑ j : Fin 3, b.repr (v 0) j • ξ j, ∑ k : Fin 3, b.repr (v 1) k • ξ k] :
        Fin 2 → V) = Function.update ![0, ∑ k : Fin 3, b.repr (v 1) k • ξ k] 0
          (∑ j : Fin 3, b.repr (v 0) j • ξ j) := by
      ext i; fin_cases i <;> rfl
    rw [h0, ← ContinuousAlternatingMap.coe_toAlternatingMap,
      γ.toAlternatingMap.map_update_sum Finset.univ 0]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h0j : (Function.update ![0, ∑ k : Fin 3, b.repr (v 1) k • ξ k] 0
        (b.repr (v 0) j • ξ j)) = Function.update ![b.repr (v 0) j • ξ j, 0] 1
          (∑ k : Fin 3, b.repr (v 1) k • ξ k) := by
      ext i; fin_cases i <;> rfl
    rw [h0j, γ.toAlternatingMap.map_update_sum Finset.univ 1]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hjk : (Function.update ![b.repr (v 0) j • ξ j, 0] 1 (b.repr (v 1) k • ξ k)) =
        fun i : Fin 2 ↦ ![b.repr (v 0) j, b.repr (v 1) k] i • ![ξ j, ξ k] i := by
      ext i; fin_cases i <;> rfl
    rw [hjk, γ.toAlternatingMap.map_smul_univ, ContinuousAlternatingMap.coe_toAlternatingMap,
      Fin.prod_univ_two, smul_eq_mul]; simp
  rw [hsum α, hsum β]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by rw [h j k]

/-- Full 2-form equality version of Cartan's structure equations (Remark 4.10,
`methodology.tex:318-321`): `(∀ i x, de^i_x = -(1/2) ∑ l m, C^i_{lm} (e^l ∧ e^m)_x)` iff
`∀ j k x, [ξ_j, ξ_k]_x = ∑ i, C^i_{jk} ξ_i(x)`. -/
theorem cartanStructure_form_iff_mlieBracket
    (ξ : Fin 3 → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (frameAt : ∀ x : M, Module.Basis (Fin 3) ℝ (TangentSpace I x))
    (hframe : ∀ x i, frameAt x i = ξ i x) (e : Fin 3 → SmoothForm I M ℝ 1)
    (he : ∀ i j x, (e i).1 x ![ξ j x] = if i = j then 1 else 0)
    (C : Fin 3 → Fin 3 → Fin 3 → ℝ) (hC : ∀ i l m, C i l m = -C i m l) :
    (∀ i x, mextDeriv (e i).1 x = -(1 / 2 : ℝ) • ∑ l : Fin 3, ∑ m : Fin 3,
      C i l m • (SmoothForm.wedge (e l) (e m)).1 x) ↔
      ∀ j k x, mlieBracket I (ξ j) (ξ k) x = ∑ i : Fin 3, C i j k • ξ i x := by
  rw [← cartanStructure_iff_mlieBracket ξ frameAt hframe e he C hC]
  constructor
  · intro h i j k x
    have hi := congrArg (fun α : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ ↦ α ![ξ j x, ξ k x]) (h i x)
    simpa [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sum_apply, smul_eq_mul]
      using hi
  · intro h i x
    refine alt2_eq_of_basis_apply (fun j ↦ ξ j x) (frameAt x) (hframe x) fun j k ↦ ?_
    simpa [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sum_apply, smul_eq_mul]
      using h i j k x

/-- Construct a `PreKLA` on `M` directly from a global smooth frame `{ξ_a}` whose dual 1-forms
`{e^i}` satisfy Cartan's structure equation `de^i = -(1/2) ∑ l m, C^i_{lm} e^l ∧ e^m`. -/
def preKLAOfCartan (ξ : Fin 3 → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (frameAt : ∀ x : M, Module.Basis (Fin 3) ℝ (TangentSpace I x))
    (hframe : ∀ x i, frameAt x i = ξ i x) (e : Fin 3 → SmoothForm I M ℝ 1)
    (he : ∀ i j x, (e i).1 x ![ξ j x] = if i = j then 1 else 0)
    (C : Fin 3 → Fin 3 → Fin 3 → ℝ) (hC : ∀ i l m, C i l m = -C i m l)
    (hcartan : ∀ i x, mextDeriv (e i).1 x = -(1 / 2 : ℝ) • ∑ l : Fin 3, ∑ m : Fin 3,
      C i l m • (SmoothForm.wedge (e l) (e m)).1 x) : PreKLA I M where
  ξ := ξ
  frameAt := frameAt
  frameAt_apply := hframe
  structConst j k i := C i j k
  bracket_eq := (cartanStructure_form_iff_mlieBracket ξ frameAt hframe e he C hC).mp hcartan

@[simp, grind =] theorem preKLAOfCartan_xi
    (ξ : Fin 3 → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (frameAt : ∀ x : M, Module.Basis (Fin 3) ℝ (TangentSpace I x))
    (hframe : ∀ x i, frameAt x i = ξ i x) (e : Fin 3 → SmoothForm I M ℝ 1)
    (he : ∀ i j x, (e i).1 x ![ξ j x] = if i = j then 1 else 0)
    (C : Fin 3 → Fin 3 → Fin 3 → ℝ) (hC : ∀ i l m, C i l m = -C i m l)
    (hcartan : ∀ i x, mextDeriv (e i).1 x = -(1 / 2 : ℝ) • ∑ l : Fin 3, ∑ m : Fin 3,
      C i l m • (SmoothForm.wedge (e l) (e m)).1 x) (a : Fin 3) :
    (preKLAOfCartan ξ frameAt hframe e he C hC hcartan).ξ a = ξ a := by rfl

theorem preKLAOfCartan_structConst
    (ξ : Fin 3 → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (frameAt : ∀ x : M, Module.Basis (Fin 3) ℝ (TangentSpace I x))
    (hframe : ∀ x i, frameAt x i = ξ i x) (e : Fin 3 → SmoothForm I M ℝ 1)
    (he : ∀ i j x, (e i).1 x ![ξ j x] = if i = j then 1 else 0)
    (C : Fin 3 → Fin 3 → Fin 3 → ℝ) (hC : ∀ i l m, C i l m = -C i m l)
    (hcartan : ∀ i x, mextDeriv (e i).1 x = -(1 / 2 : ℝ) • ∑ l : Fin 3, ∑ m : Fin 3,
      C i l m • (SmoothForm.wedge (e l) (e m)).1 x) (j k i : Fin 3) :
    (preKLAOfCartan ξ frameAt hframe e he C hC hcartan).structConst j k i = C i j k := by rfl

/-- Direct Lie-derivative invariance (without `PreconnectedSpace` or normalization point `p`):
if `{ξ_k}` is a global smooth frame with dual coframe `{e^j}` and `V` commutes with every `ξ_k`,
then `𝓛_V e^j = 0`. -/
theorem mlieDerivForm_of_commute_dual
    (ξ : Fin 3 → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (frameAt : ∀ x : M, Module.Basis (Fin 3) ℝ (TangentSpace I x))
    (hframe : ∀ x k, frameAt x k = ξ k x) (e : Fin 3 → SmoothForm I M ℝ 1)
    (he : ∀ j k x, (e j).1 x ![ξ k x] = if j = k then 1 else 0)
    (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hcomm : ∀ k x, mlieBracket I (ξ k) V x = 0) (j : Fin 3) :
    TauCeti.mlieDerivForm V (e j : RoughForm I M ℝ 1) = 0 := by
  ext x v; rw [show v = ![v 0] by ext r; fin_cases r; rfl, Pi.zero_apply]
  let L : TangentSpace I x →L[ℝ] ℝ :=
    (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1)).symm
      (TauCeti.mlieDerivForm V (e j : RoughForm I M ℝ 1) x)
  have hL (w : TangentSpace I x) :
      TauCeti.mlieDerivForm V (e j : RoughForm I M ℝ 1) x ![w] = L w := by
    simp [L, Matrix.vec_single_eq_const]
  rw [show TauCeti.mlieDerivForm V (e j : RoughForm I M ℝ 1) x ![v 0] = L (v 0) from hL (v 0)]
  conv_lhs => rw [expand_sum_of_dual ξ frameAt hframe e he x (v 0)]
  rw [map_sum]; refine Finset.sum_eq_zero fun k _ ↦ ?_; rw [map_smul, smul_eq_mul, ← hL]
  have hlie := TauCeti.mlieDerivForm_apply_one (I := I) (φ := (e j : RoughForm I M ℝ 1))
    (V := V) (W := ξ k) (x := x) ((e j).mdifferentiableAt x)
    ((ξ k).contMDiff.mdifferentiableAt (by simp))
  have hbr : mlieBracket I V (ξ k) x = 0 := by
    rw [mlieBracket_swap_apply, hcomm k x, neg_zero]
  rw [show (fun y ↦ (e j).1 y ![ξ k y]) = fun _ ↦ if j = k then (1 : ℝ) else 0 from
      funext (he j k), mvfderiv_const, zero_apply, hbr,
    show (![(0 : TangentSpace I x)] : Fin 1 → TangentSpace I x) = 0 by ext r; fin_cases r; rfl,
    ContinuousAlternatingMap.map_zero, sub_self] at hlie
  rw [hlie, mul_zero]

/-- Direct role-reversal Killing criterion (without `PreconnectedSpace` or normalization point `p`):
if a smooth vector field `V` commutes with a global smooth frame `{ξ_k}` dual to `{e^i}`, then
`liftSpatial V` is a Killing vector field of any synchronous metric
`g = g₀₀(t) dt² + ∑ i j, γ_{ij}(t) e^i ⊗ e^j` on `ℝ × M`. -/
theorem isKillingField_liftSpatial_of_coframe [FiniteDimensional ℝ E]
    (ξ : Fin 3 → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (frameAt : ∀ x : M, Module.Basis (Fin 3) ℝ (TangentSpace I x))
    (hframe : ∀ x k, frameAt x k = ξ k x) (e : Fin 3 → SmoothForm I M ℝ 1)
    (he : ∀ i j x, (e i).1 x ![ξ j x] = if i = j then 1 else 0)
    (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hcomm : ∀ k x, mlieBracket I (ξ k) V x = 0)
    (g₀₀ : ℝ → ℝ) (hg₀₀ : ContDiff ℝ ∞ g₀₀)
    (g_spatial : ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (hg_sp : ∀ i j, ContDiff ℝ ∞ (fun t ↦ g_spatial t i j))
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ).prod I) (M := ℝ × M))
    (hg_eq : ∀ p u v, g p u v = g₀₀ p.1 * (u.1 * v.1) +
      ∑ i : Fin 3, ∑ j : Fin 3, g_spatial p.1 i j * ((e i).1 p.2 ![u.2] * (e j).1 p.2 ![v.2]))
    {cov : CovariantDerivative (𝓘(ℝ, ℝ).prod I) (ℝ × E)
      (fun p : ℝ × M ↦ TangentSpace (𝓘(ℝ, ℝ).prod I) p)}
    (hcov : g.IsLeviCivitaConnection cov) :
    g.IsKillingField cov (liftSpatial (I := I) V) := by
  let _ : IsManifold I (minSmoothness ℝ 2) M :=
    IsManifold.of_le (m := minSmoothness ℝ 2) (n := ∞) (by simp)
  let _ : IsManifold 𝓘(ℝ, ℝ) (minSmoothness ℝ 2) ℝ :=
    IsManifold.of_le (m := minSmoothness ℝ 2) (n := ∞) (by simp)
  let fr : Fin 4 → Cₛ^∞⟮𝓘(ℝ, ℝ).prod I; ℝ × E,
      (TangentSpace (𝓘(ℝ, ℝ).prod I) : ℝ × M → Type _)⟯ :=
    Fin.cases
      ⟨prodVectorField (fun _ : ℝ ↦ (1 : ℝ)) 0,
        contMDiff_prodVectorField ((contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const)
          (contMDiff_zeroSection ℝ _)⟩
      fun k ↦ ⟨liftSpatial (ξ k), contMDiff_liftSpatial (ξ k)⟩
  have hfr0 (q : ℝ × M) : fr 0 q = ((1 : ℝ), (0 : TangentSpace I q.2)) :=
    Prod.ext (prodVectorField_fst (fun _ : ℝ ↦ (1 : ℝ)) (0 : Π _ : M, TangentSpace I _) q)
      (prodVectorField_snd (fun _ : ℝ ↦ (1 : ℝ)) (0 : Π _ : M, TangentSpace I _) q)
  have hfr_succ (k : Fin 3) (q : ℝ × M) : fr k.succ q = ((0 : ℝ), ξ k q.2) :=
    Prod.ext (prodVectorField_fst (0 : Π _ : ℝ, TangentSpace 𝓘(ℝ, ℝ) _) (fun y ↦ ξ k y) q)
      (prodVectorField_snd (0 : Π _ : ℝ, TangentSpace 𝓘(ℝ, ℝ) _) (fun y ↦ ξ k y) q)
  let LV : Π p : ℝ × M, TangentSpace (𝓘(ℝ, ℝ).prod I) p := liftSpatial (I := I) V
  have hbr (μ : Fin 4) (p : ℝ × M) :
      mlieBracket (𝓘(ℝ, ℝ).prod I) LV (fr μ) p = 0 := by
    have h0R : MDiffAt (T% (0 : Π y : ℝ, TangentSpace 𝓘(ℝ, ℝ) y)) p.1 :=
      (contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ))).mdifferentiableAt one_ne_zero
    have hV : MDiffAt (T% (V : Π y : M, TangentSpace I y)) p.2 :=
      V.contMDiff.mdifferentiableAt (by simp)
    induction μ using Fin.cases with
    | zero =>
      have h1R : MDiffAt (T% (fun y : ℝ ↦ (1 : TangentSpace 𝓘(ℝ, ℝ) y))) p.1 :=
        ((contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const).mdifferentiableAt (by simp)
      change mlieBracket (𝓘(ℝ, ℝ).prod I) (prodVectorField 0 V)
        (prodVectorField (fun y : ℝ ↦ (1 : TangentSpace 𝓘(ℝ, ℝ) y)) 0) p = 0
      rw [mlieBracket_swap_apply, mlieBracket_prodVectorField_horizontal_vertical h1R hV, neg_zero]
    | succ k =>
      change mlieBracket (𝓘(ℝ, ℝ).prod I) (prodVectorField 0 V)
        (prodVectorField 0 (ξ k)) p = 0
      rw [mlieBracket_prodVectorField h0R h0R hV ((ξ k).contMDiff.mdifferentiableAt (by simp))]
      refine Prod.ext ((prodVectorField_fst (mlieBracket 𝓘(ℝ, ℝ) 0 0)
        (mlieBracket I V (ξ k)) p).trans (mlieBracket_const_model_space 0 0 p.1)) ?_
      refine (prodVectorField_snd (mlieBracket 𝓘(ℝ, ℝ) 0 0)
        (mlieBracket I V (ξ k)) p).trans ?_
      rw [mlieBracket_swap_apply, hcomm k p.2, neg_zero]; rfl
  have hmetric (μ ν : Fin 4) (p : ℝ × M) :
      g.lieDerivMetric cov LV p (fr μ p) (fr ν p) = 0 := by
    rw [hcov.lieDerivMetric_eq_mvfderiv ((contMDiff_liftSpatial V).mdifferentiableAt (by simp))
      ((fr μ).contMDiff.mdifferentiableAt (by simp))
      ((fr ν).contMDiff.mdifferentiableAt (by simp)), hbr μ p, hbr ν p,
      show g p 0 (fr ν p) = 0 by simp, show g p (fr μ p) 0 = 0 by simp, sub_zero, sub_zero]
    let f_t : ℝ → ℝ := fun t ↦ blockDiag4 (g₀₀ t) (g_spatial t) μ ν
    have hft : ContDiff ℝ ∞ f_t := by
      induction μ using Fin.cases with
      | zero =>
        induction ν using Fin.cases with
        | zero => simpa [f_t] using hg₀₀
        | succ j => simpa [f_t] using contDiff_const
      | succ i =>
        induction ν using Fin.cases with
        | zero => simpa [f_t] using contDiff_const
        | succ j => simpa [f_t] using hg_sp i j
    have h0vec (q : ℝ × M) : (![(0 : TangentSpace I q.2)] : Fin 1 → TangentSpace I q.2) = 0 := by
      ext r; fin_cases r; rfl
    have hfn : (fun q : ℝ × M ↦ g q (fr μ q) (fr ν q)) = f_t ∘ Prod.fst := by
      funext q; rw [Function.comp_apply, hg_eq]
      induction μ using Fin.cases with
      | zero =>
        induction ν using Fin.cases with
        | zero => simp [hfr0, h0vec, f_t]
        | succ j => simp [hfr0, hfr_succ, h0vec, f_t]
      | succ i =>
        induction ν using Fin.cases with
        | zero => simp [hfr0, hfr_succ, h0vec, f_t]
        | succ j => simp [hfr_succ, he, mul_ite, f_t]
    have hcomp := mvfderiv_comp_apply p (hft.contMDiff.mdifferentiableAt (by simp))
      (mdifferentiableAt_fst (I := 𝓘(ℝ, ℝ)) (I' := I)) (LV p)
    have hVp : mfderiv (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) Prod.fst p (LV p) = 0 := by
      rw [(hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ)) (I' := I) p).mfderiv]
      change (LV p).1 = 0; simp [LV]
    rw [hfn, hcomp, hVp, map_zero]
  rw [ContMDiffNondegenerateMetric.isKillingField_iff_apply]; intro p u v
  rw [← ContMDiffNondegenerateMetric.lieDerivMetric_apply]
  have expand_u (w : TangentSpace (𝓘(ℝ, ℝ).prod I) p) :
      w = w.1 • fr 0 p + ∑ k : Fin 3, (e k).1 p.2 ![w.2] • fr k.succ p := by
    let f0 : ℝ × TangentSpace I p.2 := fr 0 p
    let fk : Fin 3 → ℝ × TangentSpace I p.2 := fun k ↦ fr k.succ p
    have hf0 : f0 = ((1 : ℝ), (0 : TangentSpace I p.2)) := hfr0 p
    have hfk (k : Fin 3) : fk k = ((0 : ℝ), ξ k p.2) := hfr_succ k p
    let rhs : ℝ × TangentSpace I p.2 := w.1 • f0 + ∑ k : Fin 3, (e k).1 p.2 ![w.2] • fk k
    change (w : ℝ × TangentSpace I p.2) = rhs
    refine Prod.ext ?_ ?_
    · simp [rhs, hf0, hfk, Fin.sum_univ_three]
    · simp only [rhs, hf0, hfk, Fin.sum_univ_three, Prod.smul_mk, Prod.mk_add_mk, smul_zero,
        zero_add]
      have hsum := expand_sum_of_dual ξ frameAt hframe e he p.2 w.2
      rw [Fin.sum_univ_three] at hsum; exact hsum
  conv_lhs => rw [expand_u u, expand_u v]
  simp only [map_add, map_smul, map_sum, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, smul_eq_mul]
  dsimp only [LV] at hmetric
  simp only [hmetric, mul_zero, Finset.sum_const_zero, add_zero]

/-- Specialization of `isKillingField_liftSpatial_of_coframe` to any invariant frame `X` of a
pre-KLA `P`, without requiring `[PreconnectedSpace M]` or a normalization point. -/
theorem isKillingField_liftSpatial_invariantFrame_of_coframe [FiniteDimensional ℝ E]
    (P : PreKLA I M) (X : InvariantFrame P) (e : Fin 3 → SmoothForm I M ℝ 1)
    (he : ∀ i j x, (e i).1 x ![P.ξ j x] = if i = j then 1 else 0)
    (g₀₀ : ℝ → ℝ) (hg₀₀ : ContDiff ℝ ∞ g₀₀)
    (g_spatial : ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (hg_sp : ∀ i j, ContDiff ℝ ∞ (fun t ↦ g_spatial t i j))
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ).prod I) (M := ℝ × M))
    (hg_eq : ∀ p u v, g p u v = g₀₀ p.1 * (u.1 * v.1) +
      ∑ i : Fin 3, ∑ j : Fin 3,
        g_spatial p.1 i j * ((e i).1 p.2 ![u.2] * (e j).1 p.2 ![v.2]))
    {cov : CovariantDerivative (𝓘(ℝ, ℝ).prod I) (ℝ × E)
      (fun p : ℝ × M ↦ TangentSpace (𝓘(ℝ, ℝ).prod I) p)}
    (hcov : g.IsLeviCivitaConnection cov) (i : Fin 3) :
    g.IsKillingField cov (liftSpatial (I := I) (X.X i)) :=
  isKillingField_liftSpatial_of_coframe P.ξ P.frameAt P.frameAt_apply e he (X.X i)
    (fun k x ↦ X.commute k i x) g₀₀ hg₀₀ g_spatial hg_sp g hg_eq hcov

/-- **Role-reversal PreKLA** (Remark 4.10, `methodology.tex:303-328`): on a connected manifold
`M`, an invariant frame `X : InvariantFrame P` normalized at `p` (`X_i(p) = ξ_i(p)`) forms a
`PreKLA I M` with structure constants `-P.structConst`. -/
def roleReversalPreKLA [FiniteDimensional ℝ E] [PreconnectedSpace M] (P : PreKLA I M)
    (X : InvariantFrame P) (p : M) (hp : ∀ i, X.X i p = P.ξ i p) : PreKLA I M where
  ξ := X.X
  frameAt := X.frameAt
  frameAt_apply := X.frameAt_apply
  structConst i j k := -P.structConst i j k
  bracket_eq := invariantFrame_structConst P X p hp

@[simp, grind =] theorem roleReversalPreKLA_xi [FiniteDimensional ℝ E] [PreconnectedSpace M]
    (P : PreKLA I M) (X : InvariantFrame P) (p : M) (hp : ∀ i, X.X i p = P.ξ i p) (i : Fin 3) :
    (roleReversalPreKLA P X p hp).ξ i = X.X i := by rfl

@[simp, grind =] theorem roleReversalPreKLA_structConst [FiniteDimensional ℝ E]
    [PreconnectedSpace M] (P : PreKLA I M) (X : InvariantFrame P) (p : M)
    (hp : ∀ i, X.X i p = P.ξ i p) (i j k : Fin 3) :
    (roleReversalPreKLA P X p hp).structConst i j k = -P.structConst i j k := by rfl

/-- Under role reversal, the original pre-KLA generators `{P.ξ a}` form an `InvariantFrame` for
`roleReversalPreKLA P X p hp`. -/
def roleReversalInvariantFrame [FiniteDimensional ℝ E] [PreconnectedSpace M] (P : PreKLA I M)
    (X : InvariantFrame P) (p : M) (hp : ∀ i, X.X i p = P.ξ i p) :
    InvariantFrame (roleReversalPreKLA P X p hp) where
  X := P.ξ
  commute i a x := by
    change mlieBracket I (X.X i) (P.ξ a) x = 0
    rw [mlieBracket_swap_apply, X.commute a i x, neg_zero]
  frameAt := P.frameAt
  frameAt_apply := P.frameAt_apply

@[simp, grind =] theorem roleReversalInvariantFrame_X [FiniteDimensional ℝ E]
    [PreconnectedSpace M] (P : PreKLA I M) (X : InvariantFrame P) (p : M)
    (hp : ∀ i, X.X i p = P.ξ i p) (a : Fin 3) :
    (roleReversalInvariantFrame P X p hp).X a = P.ξ a := by rfl

/-- Any coframe `e` dual to `P.ξ` serves as the `DualFrame` of `roleReversalInvariantFrame`. -/
def roleReversalDualFrame [FiniteDimensional ℝ E] [PreconnectedSpace M] (P : PreKLA I M)
    (X : InvariantFrame P) (p : M) (hp : ∀ i, X.X i p = P.ξ i p)
    (e : Fin 3 → SmoothForm I M ℝ 1)
    (he : ∀ i j x, (e i).1 x ![P.ξ j x] = if i = j then 1 else 0) :
    DualFrame (roleReversalPreKLA P X p hp) (roleReversalInvariantFrame P X p hp) where
  e := e
  pair_eq := he

@[simp, grind =] theorem roleReversalDualFrame_e [FiniteDimensional ℝ E] [PreconnectedSpace M]
    (P : PreKLA I M) (X : InvariantFrame P) (p : M) (hp : ∀ i, X.X i p = P.ξ i p)
    (e : Fin 3 → SmoothForm I M ℝ 1)
    (he : ∀ i j x, (e i).1 x ![P.ξ j x] = if i = j then 1 else 0) (i : Fin 3) :
    (roleReversalDualFrame P X p hp e he).e i = e i := by rfl

/-- **Role-reversal Killing corollary** (Remark 4.10, `methodology.tex:303-328`): if `{e^i}` is
dual to `{P.ξ_j}` (e.g. satisfying Cartan's structure equation `de^i = -(1/2) C^i_{jk} e^j ∧ e^k`),
and `X` is an invariant frame for `P` normalized at `p`, then the spatial lift of every `X_i` is a
Killing vector field of `spacetimeMetric` built from `e`. -/
theorem roleReversal_isKillingField_liftSpatial [FiniteDimensional ℝ E] [PreconnectedSpace M]
    (P : PreKLA I M) (X : InvariantFrame P) (p : M) (hp : ∀ i, X.X i p = P.ξ i p)
    (e : Fin 3 → SmoothForm I M ℝ 1)
    (he : ∀ i j x, (e i).1 x ![P.ξ j x] = if i = j then 1 else 0)
    (g₀₀ : ℝ → ℝ) (hg₀₀_smooth : ContDiff ℝ ∞ g₀₀) (hg₀₀_ne : ∀ t, g₀₀ t ≠ 0)
    (g_spatial : ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (hg_sp_smooth : ∀ i j, ContDiff ℝ ∞ (fun t ↦ g_spatial t i j))
    (hg_sp_symm : ∀ t, (g_spatial t).IsSymm) (hg_sp_det : ∀ t, IsUnit (g_spatial t).det)
    {cov : CovariantDerivative (𝓘(ℝ, ℝ).prod I) (ℝ × E)
      (fun q : ℝ × M ↦ TangentSpace (𝓘(ℝ, ℝ).prod I) q)}
    (hcov : (spacetimeMetric (roleReversalDualFrame P X p hp e he) g₀₀ hg₀₀_smooth hg₀₀_ne
      g_spatial hg_sp_smooth hg_sp_symm hg_sp_det).IsLeviCivitaConnection cov) (i : Fin 3) :
    (spacetimeMetric (roleReversalDualFrame P X p hp e he) g₀₀ hg₀₀_smooth hg₀₀_ne
      g_spatial hg_sp_smooth hg_sp_symm hg_sp_det).IsKillingField cov
      (liftSpatial (I := I) (X.X i)) :=
  isKillingField_liftSpatial (roleReversalPreKLA P X p hp)
    (roleReversalDualFrame P X p hp e he) g₀₀ hg₀₀_smooth hg₀₀_ne g_spatial
    hg_sp_smooth hg_sp_symm hg_sp_det hcov i

end CartanRoleReversal

/-! ### 2. Table 1 Master Commutator Lemma and Frame Builder -/

section TripleDerivHelpers

/-- Linear functional `(a, b, c) ↦ dp * a + dq * b + dr * c` on `ℝ × ℝ × ℝ`. -/
def tripleLinear (dp dq dr : ℝ) : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  dp • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
    dq • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
    dr • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

theorem tripleLinear_def (dp dq dr : ℝ) :
    tripleLinear dp dq dr =
      dp • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
        dq • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
        dr • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) := by rfl

@[simp, grind =] theorem tripleLinear_apply (dp dq dr a b c : ℝ) :
    tripleLinear dp dq dr (a, b, c) = dp * a + dq * b + dr * c := by
  simp [tripleLinear]

theorem contDiff_coordP : ContDiff ℝ ∞ (fun t : ℝ × ℝ × ℝ ↦ t.1) := contDiff_fst
theorem contDiff_coordQ : ContDiff ℝ ∞ (fun t : ℝ × ℝ × ℝ ↦ t.2.1) :=
  contDiff_fst.comp contDiff_snd
theorem contDiff_coordR : ContDiff ℝ ∞ (fun t : ℝ × ℝ × ℝ ↦ t.2.2) :=
  contDiff_snd.comp contDiff_snd

theorem hasFDerivAt_triple_const (c p₀ q₀ r₀ : ℝ) :
    HasFDerivAt (fun _ : ℝ × ℝ × ℝ ↦ c) (tripleLinear 0 0 0) (p₀, q₀, r₀) :=
  (hasFDerivAt_const c (p₀, q₀, r₀)).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨_, _, _⟩ ↦ by simp)

theorem hasFDerivAt_triple_p (p₀ q₀ r₀ : ℝ) :
    HasFDerivAt (fun t : ℝ × ℝ × ℝ ↦ t.1) (tripleLinear 1 0 0) (p₀, q₀, r₀) :=
  ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt (x := (p₀, q₀, r₀))).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨_, _, _⟩ ↦ by simp)

theorem hasFDerivAt_triple_q (p₀ q₀ r₀ : ℝ) :
    HasFDerivAt (fun t : ℝ × ℝ × ℝ ↦ t.2.1) (tripleLinear 0 1 0) (p₀, q₀, r₀) :=
  (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
    (x := (p₀, q₀, r₀))).congr_fderiv (ContinuousLinearMap.ext fun ⟨_, _, _⟩ ↦ by simp)

theorem hasFDerivAt_triple_r (p₀ q₀ r₀ : ℝ) :
    HasFDerivAt (fun t : ℝ × ℝ × ℝ ↦ t.2.2) (tripleLinear 0 0 1) (p₀, q₀, r₀) :=
  (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
    (x := (p₀, q₀, r₀))).congr_fderiv (ContinuousLinearMap.ext fun ⟨_, _, _⟩ ↦ by simp)

theorem hasFDerivAt_triple_neg_p (p₀ q₀ r₀ : ℝ) :
    HasFDerivAt (fun t : ℝ × ℝ × ℝ ↦ -t.1) (tripleLinear (-1) 0 0) (p₀, q₀, r₀) :=
  (hasFDerivAt_triple_p p₀ q₀ r₀).neg.congr_fderiv
    (ContinuousLinearMap.ext fun ⟨_, _, _⟩ ↦ by simp)

theorem hasFDerivAt_triple_neg_q (p₀ q₀ r₀ : ℝ) :
    HasFDerivAt (fun t : ℝ × ℝ × ℝ ↦ -t.2.1) (tripleLinear 0 (-1) 0) (p₀, q₀, r₀) :=
  (hasFDerivAt_triple_q p₀ q₀ r₀).neg.congr_fderiv
    (ContinuousLinearMap.ext fun ⟨_, _, _⟩ ↦ by simp)

theorem hasFDerivAt_triple_exp_mul_r (h p₀ q₀ r₀ : ℝ) :
    HasFDerivAt (fun t : ℝ × ℝ × ℝ ↦ Real.exp (h * t.2.2))
      (tripleLinear 0 0 (h * Real.exp (h * r₀))) (p₀, q₀, r₀) := by
  have hr := hasFDerivAt_triple_r p₀ q₀ r₀
  have hmul := (hasFDerivAt_const h (p₀, q₀, r₀)).mul hr
  have hexp := (Real.hasDerivAt_exp (h * r₀)).comp_hasFDerivAt (p₀, q₀, r₀) hmul
  exact hexp.congr_fderiv (ContinuousLinearMap.ext fun ⟨_, _, _⟩ ↦ by simp; ring)

theorem hasFDerivAt_triple_r_exp_r (p₀ q₀ r₀ : ℝ) :
    HasFDerivAt (fun t : ℝ × ℝ × ℝ ↦ t.2.2 * Real.exp t.2.2)
      (tripleLinear 0 0 ((1 + r₀) * Real.exp r₀)) (p₀, q₀, r₀) := by
  have hr := hasFDerivAt_triple_r p₀ q₀ r₀
  have hexp := (Real.hasDerivAt_exp r₀).comp_hasFDerivAt (p₀, q₀, r₀) hr
  exact (hr.mul hexp).congr_fderiv (ContinuousLinearMap.ext fun ⟨_, _, _⟩ ↦ by simp; ring)

theorem hasFDerivAt_triple_neg_add_pq (p₀ q₀ r₀ : ℝ) :
    HasFDerivAt (fun t : ℝ × ℝ × ℝ ↦ -(t.1 + t.2.1))
      (tripleLinear (-1) (-1) 0) (p₀, q₀, r₀) :=
  ((hasFDerivAt_triple_p p₀ q₀ r₀).add (hasFDerivAt_triple_q p₀ q₀ r₀)).neg.congr_fderiv
    (ContinuousLinearMap.ext fun ⟨_, _, _⟩ ↦ by simp; ring)

end TripleDerivHelpers

section Table2Master

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
/-- Chain rule for composing a differentiable function `F(p, q, r)` with scalar functions
`p, q, r : M → ℝ`. -/
theorem mvfderiv_triple_comp {F : ℝ → ℝ → ℝ → ℝ} {p q r : M → ℝ} {x : M}
    {dp dq dr : ℝ} (hp : MDiffAt p x) (hq : MDiffAt q x) (hr : MDiffAt r x)
    (hF : HasFDerivAt (fun t : ℝ × ℝ × ℝ ↦ F t.1 t.2.1 t.2.2)
      (tripleLinear dp dq dr) (p x, q x, r x))
    (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ F (p y) (q y) (r y)) x v =
      dp * mvfderiv I p x v + dq * mvfderiv I q x v + dr * mvfderiv I r x v := by
  have hqr : HasMFDerivAt I 𝓘(ℝ, ℝ × ℝ) (fun y ↦ (q y, r y)) x
      ((mvfderiv I q x).prod (mvfderiv I r x)) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact hq.hasMFDerivAt.prodMk hr.hasMFDerivAt
  have htriple : HasMFDerivAt I 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y ↦ (p y, q y, r y)) x
      ((mvfderiv I p x).prod ((mvfderiv I q x).prod (mvfderiv I r x))) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact hp.hasMFDerivAt.prodMk hqr
  have hcomp := (hF.hasMFDerivAt).comp x htriple
  have hmf := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L v) hcomp.mfderiv
  change mvfderiv I (fun y ↦ F (p y) (q y) (r y)) x v = _ at hmf
  rw [hmf]
  change tripleLinear dp dq dr (mvfderiv I p x v, mvfderiv I q x v, mvfderiv I r x v) = _
  rw [tripleLinear_apply]

/-- Smooth vector field section `V_i(x) = ∑ b, M(p x, q x, r x)_{ib} ξ_b(x)`. -/
def table2Section (P : PreKLA I M) (p q r : M → ℝ)
    (hp : ContMDiff I 𝓘(ℝ, ℝ) ∞ p) (hq : ContMDiff I 𝓘(ℝ, ℝ) ∞ q)
    (hr : ContMDiff I 𝓘(ℝ, ℝ) ∞ r)
    (mat : ℝ → ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (hmat : ∀ i b, ContDiff ℝ ∞ (fun t : ℝ × ℝ × ℝ ↦ mat t.1 t.2.1 t.2.2 i b)) (i : Fin 3) :
    Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
  ⟨fun x ↦ ∑ b : Fin 3, mat (p x) (q x) (r x) i b • P.ξ b x, by
    let _ : IsManifold I (∞ + 1) M := IsManifold.of_le (m := ∞ + 1) (n := ∞) (by simp)
    let _ : ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I :=
      TangentBundle.contMDiffVectorBundle
    have hqr : ContMDiff I 𝓘(ℝ, ℝ × ℝ) ∞ (fun x ↦ (q x, r x)) := by
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      exact hq.prodMk hr
    have hpqr : ContMDiff I 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (fun x ↦ (p x, q x, r x)) := by
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      exact hp.prodMk hqr
    exact ContMDiff.sum_section fun b _ ↦
      ((hmat i b).comp_contMDiff hpqr).smul_section (P.ξ b).contMDiff⟩

@[simp, grind =] theorem table2Section_apply (P : PreKLA I M) (p q r : M → ℝ)
    (hp : ContMDiff I 𝓘(ℝ, ℝ) ∞ p) (hq : ContMDiff I 𝓘(ℝ, ℝ) ∞ q)
    (hr : ContMDiff I 𝓘(ℝ, ℝ) ∞ r)
    (mat : ℝ → ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (hmat : ∀ i b, ContDiff ℝ ∞ (fun t : ℝ × ℝ × ℝ ↦ mat t.1 t.2.1 t.2.2 i b))
    (i : Fin 3) (x : M) :
    table2Section P p q r hp hq hr mat hmat i x =
      ∑ b : Fin 3, mat (p x) (q x) (r x) i b • P.ξ b x := by rfl

@[simp, grind =] theorem coords_table2Section (P : PreKLA I M) (p q r : M → ℝ)
    (hp : ContMDiff I 𝓘(ℝ, ℝ) ∞ p) (hq : ContMDiff I 𝓘(ℝ, ℝ) ∞ q)
    (hr : ContMDiff I 𝓘(ℝ, ℝ) ∞ r)
    (mat : ℝ → ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (hmat : ∀ i b, ContDiff ℝ ∞ (fun t : ℝ × ℝ × ℝ ↦ mat t.1 t.2.1 t.2.2 i b))
    (i b : Fin 3) (x : M) :
    P.coords (table2Section P p q r hp hq hr mat hmat i) b x = mat (p x) (q x) (r x) i b := by
  rw [PreKLA.coords_def, table2Section_apply]
  simp_rw [← P.frameAt_apply x]; rw [Basis.repr_sum_self]

/-- Pointwise tangent-space basis formed by `∑ b, mat_{ib} ξ_b(x)` when `mat.det` is a unit. -/
def table2BasisAt (P : PreKLA I M) (mat : Matrix (Fin 3) (Fin 3) ℝ) (hdet : IsUnit mat.det)
    (x : M) : Module.Basis (Fin 3) ℝ (TangentSpace I x) :=
  (P.frameAt x).map <| (P.frameAt x).equivFun.trans <|
    ((Matrix.toLin' matᵀ).equivOfDetNeZero (by
      rw [LinearMap.det_toLin', Matrix.det_transpose]; exact hdet.ne_zero)).trans
      (P.frameAt x).equivFun.symm

@[simp, grind =] theorem table2BasisAt_apply (P : PreKLA I M) (mat : Matrix (Fin 3) (Fin 3) ℝ)
    (hdet : IsUnit mat.det) (x : M) (i : Fin 3) :
    table2BasisAt P mat hdet x i = ∑ b : Fin 3, mat i b • P.ξ b x := by
  rw [table2BasisAt, Basis.map_apply]
  change (P.frameAt x).equivFun.symm (matᵀ *ᵥ (P.frameAt x).equivFun (P.frameAt x i)) = _
  have hmul : matᵀ *ᵥ (P.frameAt x).equivFun (P.frameAt x i) = fun b ↦ mat i b := by
    ext b; rw [Matrix.mulVec, dotProduct]; simp [Basis.equivFun_self, Matrix.transpose_apply]
  rw [hmul, Basis.equivFun_symm_apply]
  exact Finset.sum_congr rfl fun b _ ↦ congrArg (mat i b • ·) (P.frameAt_apply x b)

/-- **Table 1 Commutator Master Lemma**: using `commute_iff_coords_pde`, reduces `[ξ_a, V_i] = 0`
for `V_i = ∑ b, M(p, q, r)_{ib} ξ_b` to pointwise PDEs involving the partial derivatives of `M`
and the directional derivatives `ξ_a(p), ξ_a(q), ξ_a(r)`. -/
theorem commute_table2Section_iff [FiniteDimensional ℝ E] (P : PreKLA I M) (p q r : M → ℝ)
    (hp : ContMDiff I 𝓘(ℝ, ℝ) ∞ p) (hq : ContMDiff I 𝓘(ℝ, ℝ) ∞ q)
    (hr : ContMDiff I 𝓘(ℝ, ℝ) ∞ r)
    (mat mp mq mr : ℝ → ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (hmat : ∀ i b, ContDiff ℝ ∞ (fun t : ℝ × ℝ × ℝ ↦ mat t.1 t.2.1 t.2.2 i b))
    (hderiv : ∀ i b p₀ q₀ r₀,
      HasFDerivAt (fun t : ℝ × ℝ × ℝ ↦ mat t.1 t.2.1 t.2.2 i b)
        (tripleLinear (mp p₀ q₀ r₀ i b) (mq p₀ q₀ r₀ i b) (mr p₀ q₀ r₀ i b)) (p₀, q₀, r₀))
    (a i : Fin 3) :
    (∀ x, mlieBracket I (P.ξ a) (table2Section P p q r hp hq hr mat hmat i) x = 0) ↔
      ∀ b x, mp (p x) (q x) (r x) i b * mvfderiv I p x (P.ξ a x) +
          mq (p x) (q x) (r x) i b * mvfderiv I q x (P.ξ a x) +
          mr (p x) (q x) (r x) i b * mvfderiv I r x (P.ξ a x) =
        -∑ c : Fin 3, P.structConst a c b * mat (p x) (q x) (r x) i c := by
  rw [commute_iff_coords_pde P (table2Section P p q r hp hq hr mat hmat i) a]
  have hfn (b : Fin 3) :
      P.coords (table2Section P p q r hp hq hr mat hmat i) b =
        fun y ↦ mat (p y) (q y) (r y) i b :=
    funext (coords_table2Section P p q r hp hq hr mat hmat i b)
  constructor <;> intro h b x
  · have hbx := h b x
    rw [hfn b] at hbx
    simp_rw [coords_table2Section] at hbx
    rwa [mvfderiv_triple_comp (F := fun p₀ q₀ r₀ ↦ mat p₀ q₀ r₀ i b)
      (hp.mdifferentiableAt (by simp)) (hq.mdifferentiableAt (by simp))
      (hr.mdifferentiableAt (by simp)) (hderiv i b (p x) (q x) (r x))] at hbx
  · rw [hfn b]
    simp_rw [coords_table2Section]
    rw [mvfderiv_triple_comp (F := fun p₀ q₀ r₀ ↦ mat p₀ q₀ r₀ i b)
      (hp.mdifferentiableAt (by simp)) (hq.mdifferentiableAt (by simp))
      (hr.mdifferentiableAt (by simp)) (hderiv i b (p x) (q x) (r x))]
    exact h b x

/-- Derive `[ξ_a, V_i] = 0` on `M` from pointwise PDEs for `(p, q, r)` and a pure algebraic
matrix identity. -/
theorem commute_table2Section_of_pde [FiniteDimensional ℝ E] (P : PreKLA I M) (p q r : M → ℝ)
    (hp : ContMDiff I 𝓘(ℝ, ℝ) ∞ p) (hq : ContMDiff I 𝓘(ℝ, ℝ) ∞ q)
    (hr : ContMDiff I 𝓘(ℝ, ℝ) ∞ r)
    (mat mp mq mr : ℝ → ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (hmat : ∀ i b, ContDiff ℝ ∞ (fun t : ℝ × ℝ × ℝ ↦ mat t.1 t.2.1 t.2.2 i b))
    (hderiv : ∀ i b p₀ q₀ r₀,
      HasFDerivAt (fun t : ℝ × ℝ × ℝ ↦ mat t.1 t.2.1 t.2.2 i b)
        (tripleLinear (mp p₀ q₀ r₀ i b) (mq p₀ q₀ r₀ i b) (mr p₀ q₀ r₀ i b)) (p₀, q₀, r₀))
    (xp xq xr : Fin 3 → ℝ → ℝ → ℝ → ℝ)
    (hp_pde : ∀ a x, mvfderiv I p x (P.ξ a x) = xp a (p x) (q x) (r x))
    (hq_pde : ∀ a x, mvfderiv I q x (P.ξ a x) = xq a (p x) (q x) (r x))
    (hr_pde : ∀ a x, mvfderiv I r x (P.ξ a x) = xr a (p x) (q x) (r x))
    (halg : ∀ p₀ q₀ r₀ a i b,
      mp p₀ q₀ r₀ i b * xp a p₀ q₀ r₀ + mq p₀ q₀ r₀ i b * xq a p₀ q₀ r₀ +
        mr p₀ q₀ r₀ i b * xr a p₀ q₀ r₀ =
        -∑ c : Fin 3, P.structConst a c b * mat p₀ q₀ r₀ i c)
    (a i : Fin 3) (x : M) :
    mlieBracket I (P.ξ a) (table2Section P p q r hp hq hr mat hmat i) x = 0 :=
  ((commute_table2Section_iff P p q r hp hq hr mat mp mq mr hmat hderiv a i).mpr fun b y ↦ by
    rw [hp_pde a y, hq_pde a y, hr_pde a y]
    exact halg (p y) (q y) (r y) a i b) x

/-- Pointwise-equation `InvariantFrame P` builder from `commute_table2Section_iff` (handles cases
where some of `p, q, r` do not appear in `mat`). -/
def table2InvariantFrameAlg [FiniteDimensional ℝ E] (P : PreKLA I M) (p q r : M → ℝ)
    (hp : ContMDiff I 𝓘(ℝ, ℝ) ∞ p) (hq : ContMDiff I 𝓘(ℝ, ℝ) ∞ q)
    (hr : ContMDiff I 𝓘(ℝ, ℝ) ∞ r)
    (mat mp mq mr : ℝ → ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (hmat : ∀ i b, ContDiff ℝ ∞ (fun t : ℝ × ℝ × ℝ ↦ mat t.1 t.2.1 t.2.2 i b))
    (hdet : ∀ p₀ q₀ r₀, IsUnit (mat p₀ q₀ r₀).det)
    (hderiv : ∀ i b p₀ q₀ r₀,
      HasFDerivAt (fun t : ℝ × ℝ × ℝ ↦ mat t.1 t.2.1 t.2.2 i b)
        (tripleLinear (mp p₀ q₀ r₀ i b) (mq p₀ q₀ r₀ i b) (mr p₀ q₀ r₀ i b)) (p₀, q₀, r₀))
    (halg : ∀ a i b x,
      mp (p x) (q x) (r x) i b * mvfderiv I p x (P.ξ a x) +
        mq (p x) (q x) (r x) i b * mvfderiv I q x (P.ξ a x) +
        mr (p x) (q x) (r x) i b * mvfderiv I r x (P.ξ a x) =
        -∑ c : Fin 3, P.structConst a c b * mat (p x) (q x) (r x) i c) :
    InvariantFrame P where
  X := table2Section P p q r hp hq hr mat hmat
  commute a i x :=
    ((commute_table2Section_iff P p q r hp hq hr mat mp mq mr hmat hderiv a i).mpr
      (halg a i)) x
  frameAt x := table2BasisAt P (mat (p x) (q x) (r x)) (hdet (p x) (q x) (r x)) x
  frameAt_apply x i := (table2BasisAt_apply P (mat (p x) (q x) (r x))
    (hdet (p x) (q x) (r x)) x i).trans (table2Section_apply P p q r hp hq hr mat hmat i x).symm

@[simp, grind =] theorem table2InvariantFrameAlg_X [FiniteDimensional ℝ E] (P : PreKLA I M)
    (p q r : M → ℝ) (hp : ContMDiff I 𝓘(ℝ, ℝ) ∞ p) (hq : ContMDiff I 𝓘(ℝ, ℝ) ∞ q)
    (hr : ContMDiff I 𝓘(ℝ, ℝ) ∞ r)
    (mat mp mq mr : ℝ → ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (hmat : ∀ i b, ContDiff ℝ ∞ (fun t : ℝ × ℝ × ℝ ↦ mat t.1 t.2.1 t.2.2 i b))
    (hdet : ∀ p₀ q₀ r₀, IsUnit (mat p₀ q₀ r₀).det)
    (hderiv : ∀ i b p₀ q₀ r₀,
      HasFDerivAt (fun t : ℝ × ℝ × ℝ ↦ mat t.1 t.2.1 t.2.2 i b)
        (tripleLinear (mp p₀ q₀ r₀ i b) (mq p₀ q₀ r₀ i b) (mr p₀ q₀ r₀ i b)) (p₀, q₀, r₀))
    (halg : ∀ a i b x,
      mp (p x) (q x) (r x) i b * mvfderiv I p x (P.ξ a x) +
        mq (p x) (q x) (r x) i b * mvfderiv I q x (P.ξ a x) +
        mr (p x) (q x) (r x) i b * mvfderiv I r x (P.ξ a x) =
        -∑ c : Fin 3, P.structConst a c b * mat (p x) (q x) (r x) i c) (i : Fin 3) :
    (table2InvariantFrameAlg P p q r hp hq hr mat mp mq mr hmat hdet hderiv halg).X i =
      table2Section P p q r hp hq hr mat hmat i := by rfl

/-- Generic `InvariantFrame P` builder for any Table 1 matrix `mat` satisfying the PDE system. -/
def table2InvariantFrame [FiniteDimensional ℝ E] (P : PreKLA I M) (p q r : M → ℝ)
    (hp : ContMDiff I 𝓘(ℝ, ℝ) ∞ p) (hq : ContMDiff I 𝓘(ℝ, ℝ) ∞ q)
    (hr : ContMDiff I 𝓘(ℝ, ℝ) ∞ r)
    (mat mp mq mr : ℝ → ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (hmat : ∀ i b, ContDiff ℝ ∞ (fun t : ℝ × ℝ × ℝ ↦ mat t.1 t.2.1 t.2.2 i b))
    (hdet : ∀ p₀ q₀ r₀, IsUnit (mat p₀ q₀ r₀).det)
    (hderiv : ∀ i b p₀ q₀ r₀,
      HasFDerivAt (fun t : ℝ × ℝ × ℝ ↦ mat t.1 t.2.1 t.2.2 i b)
        (tripleLinear (mp p₀ q₀ r₀ i b) (mq p₀ q₀ r₀ i b) (mr p₀ q₀ r₀ i b)) (p₀, q₀, r₀))
    (xp xq xr : Fin 3 → ℝ → ℝ → ℝ → ℝ)
    (hp_pde : ∀ a x, mvfderiv I p x (P.ξ a x) = xp a (p x) (q x) (r x))
    (hq_pde : ∀ a x, mvfderiv I q x (P.ξ a x) = xq a (p x) (q x) (r x))
    (hr_pde : ∀ a x, mvfderiv I r x (P.ξ a x) = xr a (p x) (q x) (r x))
    (halg : ∀ p₀ q₀ r₀ a i b,
      mp p₀ q₀ r₀ i b * xp a p₀ q₀ r₀ + mq p₀ q₀ r₀ i b * xq a p₀ q₀ r₀ +
        mr p₀ q₀ r₀ i b * xr a p₀ q₀ r₀ =
        -∑ c : Fin 3, P.structConst a c b * mat p₀ q₀ r₀ i c) :
    InvariantFrame P :=
  table2InvariantFrameAlg P p q r hp hq hr mat mp mq mr hmat hdet hderiv fun a i b x ↦ by
    rw [hp_pde a x, hq_pde a x, hr_pde a x]; exact halg (p x) (q x) (r x) a i b

@[simp, grind =] theorem table2InvariantFrame_X [FiniteDimensional ℝ E] (P : PreKLA I M)
    (p q r : M → ℝ) (hp : ContMDiff I 𝓘(ℝ, ℝ) ∞ p) (hq : ContMDiff I 𝓘(ℝ, ℝ) ∞ q)
    (hr : ContMDiff I 𝓘(ℝ, ℝ) ∞ r)
    (mat mp mq mr : ℝ → ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (hmat : ∀ i b, ContDiff ℝ ∞ (fun t : ℝ × ℝ × ℝ ↦ mat t.1 t.2.1 t.2.2 i b))
    (hdet : ∀ p₀ q₀ r₀, IsUnit (mat p₀ q₀ r₀).det)
    (hderiv : ∀ i b p₀ q₀ r₀,
      HasFDerivAt (fun t : ℝ × ℝ × ℝ ↦ mat t.1 t.2.1 t.2.2 i b)
        (tripleLinear (mp p₀ q₀ r₀ i b) (mq p₀ q₀ r₀ i b) (mr p₀ q₀ r₀ i b)) (p₀, q₀, r₀))
    (xp xq xr : Fin 3 → ℝ → ℝ → ℝ → ℝ)
    (hp_pde : ∀ a x, mvfderiv I p x (P.ξ a x) = xp a (p x) (q x) (r x))
    (hq_pde : ∀ a x, mvfderiv I q x (P.ξ a x) = xq a (p x) (q x) (r x))
    (hr_pde : ∀ a x, mvfderiv I r x (P.ξ a x) = xr a (p x) (q x) (r x))
    (halg : ∀ p₀ q₀ r₀ a i b,
      mp p₀ q₀ r₀ i b * xp a p₀ q₀ r₀ + mq p₀ q₀ r₀ i b * xq a p₀ q₀ r₀ +
        mr p₀ q₀ r₀ i b * xr a p₀ q₀ r₀ =
        -∑ c : Fin 3, P.structConst a c b * mat p₀ q₀ r₀ i c) (i : Fin 3) :
    (table2InvariantFrame P p q r hp hq hr mat mp mq mr hmat hdet hderiv
      xp xq xr hp_pde hq_pde hr_pde halg).X i =
      table2Section P p q r hp hq hr mat hmat i := by
  rw [table2InvariantFrame, table2InvariantFrameAlg_X]

/-- Normalization of `table2Section` at a point `x₀` where `p x₀ = q x₀ = r x₀ = 0` when
`mat 0 0 0 = 1`. -/
theorem table2Section_normalized (P : PreKLA I M) (p q r : M → ℝ)
    (hp : ContMDiff I 𝓘(ℝ, ℝ) ∞ p) (hq : ContMDiff I 𝓘(ℝ, ℝ) ∞ q)
    (hr : ContMDiff I 𝓘(ℝ, ℝ) ∞ r)
    (mat : ℝ → ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (hmat : ∀ i b, ContDiff ℝ ∞ (fun t : ℝ × ℝ × ℝ ↦ mat t.1 t.2.1 t.2.2 i b))
    (h0 : mat 0 0 0 = 1) {x₀ : M} (hp0 : p x₀ = 0) (hq0 : q x₀ = 0) (hr0 : r x₀ = 0)
    (i : Fin 3) :
    table2Section P p q r hp hq hr mat hmat i x₀ = P.ξ i x₀ := by
  rw [table2Section_apply, hp0, hq0, hr0, h0]
  simp [Matrix.one_apply]

/-- Bracket-commutator identity for directional derivatives along pre-KLA generators:
`∑ c, C_{ab}^c ξ_c(u)(x) = ξ_a(ξ_b(u))(x) - ξ_b(ξ_a(u))(x)`. -/
theorem mvfderiv_mlieBracket_preKLA [CompleteSpace E] (P : PreKLA I M) {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (a b : Fin 3) (x : M) :
    ∑ c : Fin 3, P.structConst a b c * mvfderiv I u x (P.ξ c x) =
      mvfderiv I (fun y ↦ mvfderiv I u y (P.ξ b y)) x (P.ξ a x) -
        mvfderiv I (fun y ↦ mvfderiv I u y (P.ξ a y)) x (P.ξ b x) := by
  let _ : IsManifold I (minSmoothness ℝ 2) M :=
    IsManifold.of_le (m := minSmoothness ℝ 2) (n := ∞) (by simp)
  have hc := mvfderiv_mlieBracket (hu.contMDiffAt (x := x))
    (show minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) by simp)
    ((P.ξ a).contMDiff.mdifferentiableAt (by simp))
    ((P.ξ b).contMDiff.mdifferentiableAt (by simp))
  rw [P.bracket_eq a b x, map_sum] at hc
  simp_rw [map_smul, smul_eq_mul] at hc
  exact hc

end Table2Master

end Papers.arxiv_2408_04938

end
