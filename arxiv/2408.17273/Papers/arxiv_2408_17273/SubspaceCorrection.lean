module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Bressan, Massimiliano Martinelli,
   Giancarlo Sangalli, "Overlapping subspaces and singular systems with application to
   Isogeometric Analysis", arXiv:2408.17273, https://arxiv.org/abs/2408.17273v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_17273.Defs

import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Successive Subspace Correction and Symmetric Gauss-Seidel Preconditioners

Formalizes Section 4 (lines 570–617) of Andrea Bressan, Massimiliano Martinelli, and Giancarlo
Sangalli, *Overlapping subspaces and singular systems with application to Isogeometric Analysis*
(`arXiv:2408.17273v1`, `DD28_arXiv.tex`).

## Main declarations

* `Papers.arxiv_2408_17273.extendedLocalPrecond`, `Papers.arxiv_2408_17273.localPrecondOp`,
  `Papers.arxiv_2408_17273.extendedLocalPrecondOp`: block-diagonal extension $\underline{B}_i$
  and local preconditioned operators $T_i = S \underline{B}_i S^* A$,
  $\underline{T}_i = \underline{B}_i \underline{A}$.
* `Papers.arxiv_2408_17273.seqOpProd`, `Papers.arxiv_2408_17273.sscAlgStep`,
  `Papers.arxiv_2408_17273.sscAlgLoop`, `Papers.arxiv_2408_17273.extendedSscPrecond`,
  `Papers.arxiv_2408_17273.sscAlgLoop_eq`, `Papers.arxiv_2408_17273.extendedSscPrecondOp`,
  `Papers.arxiv_2408_17273.sscPrecond`, `Papers.arxiv_2408_17273.id_sub_extendedSscPrecondOp`,
  `Papers.arxiv_2408_17273.id_sub_sscPrecond_comp`: block-Gauss-Seidel loop, closed-form SSC,
  and multiplicative Schwarz error-propagation product identities.
* `Papers.arxiv_2408_17273.forwardSscPrecond`, `Papers.arxiv_2408_17273.backwardSscPrecond`,
  `Papers.arxiv_2408_17273.localSubspaceOp`, `Papers.arxiv_2408_17273.extendedDiagOp`,
  `Papers.arxiv_2408_17273.exactLocalSolver`, `Papers.arxiv_2408_17273.symmGaussSeidelPrecond`,
  `Papers.arxiv_2408_17273.symmTwoSweepSscPrecond`: forward, backward, and symmetric
  Gauss-Seidel SSC preconditioners with adjoint duality, bijectivity, coercivity, and
  exact-local-solver two-sweep equivalence.

## Source correspondence

* `DD28_arXiv.tex` (`arXiv:2408.17273v1`), Section 4:
  * `\label{eq:wBi}` (lines 573–585): `extendedLocalPrecond`, `localPrecondOp`,
    `extendedLocalPrecondOp`, `inducedPrecond_extendedLocalPrecond`, `localPrecondOp_comp_sumOp`.
  * `\label{eq:wB-SSC}` (lines 585–609): `seqOpProd`, `sscAlgStep`, `sscAlgLoop`,
    `extendedSscPrecond`, `sscAlgLoop_eq`, `extendedSscPrecondOp`, `sscPrecond`,
    `extendedSscPrecondOp_eq_sum`, `id_sub_extendedSscPrecondOp`, `id_sub_sscPrecond_comp`.
  * Lines 611–616: `forwardSscPrecond`, `backwardSscPrecond`, `localSubspaceOp`, `extendedDiagOp`,
    `exactLocalSolver`, `dual_pairing_forwardSscPrecond_eq_backwardSscPrecond`,
    `bijective_forwardSscPrecond`, `bijective_backwardSscPrecond`, `symmGaussSeidelPrecond`,
    `symmTwoSweepSscPrecond`, `isDualSelfAdjoint_symmGaussSeidelPrecond`,
    `isDualSelfAdjoint_symmTwoSweepSscPrecond`, `isDualCoercive_symmGaussSeidelPrecond`,
    `symmGaussSeidelPrecond_exactLocalSolver_eq_symmTwoSweepSscPrecond`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_17273

private theorem comp_sum_linear {E₁ E₂ E₃ α : Type*} [AddCommGroup E₁] [Module ℝ E₁]
    [AddCommGroup E₂] [Module ℝ E₂] [AddCommGroup E₃] [Module ℝ E₃] (s : Finset α)
    (f : E₂ →ₗ[ℝ] E₃) (g : α → E₁ →ₗ[ℝ] E₂) : f ∘ₗ (∑ a ∈ s, g a) = ∑ a ∈ s, f ∘ₗ g a := by
  apply LinearMap.ext; intro x; simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
private theorem sum_comp_linear {E₁ E₂ E₃ α : Type*} [AddCommGroup E₁] [Module ℝ E₁]
    [AddCommGroup E₂] [Module ℝ E₂] [AddCommGroup E₃] [Module ℝ E₃] (s : Finset α)
    (g : α → E₂ →ₗ[ℝ] E₃) (f : E₁ →ₗ[ℝ] E₂) : (∑ a ∈ s, g a) ∘ₗ f = ∑ a ∈ s, g a ∘ₗ f := by
  apply LinearMap.ext; intro x; simp only [LinearMap.comp_apply, LinearMap.sum_apply]

/-! ### 1. Local Preconditioners and Block-Diagonal Extensions -/

section LocalExtension
variable {ι V : Type*} [AddCommGroup V] [Module ℝ V] (V_i : ι → Submodule ℝ V)
variable (B_loc : ∀ i : ι, Module.Dual ℝ ↥(V_i i) →ₗ[ℝ] ↥(V_i i))
/-- Block-diagonal extension $\underline{B}_i : \underline{V}^* \to \underline{V}$ of $B_i$. -/
noncomputable def extendedLocalPrecond (i : ι) :
    Module.Dual ℝ (ExtendedSpace V_i) →ₗ[ℝ] ExtendedSpace V_i :=
  subspaceEmbed V_i i ∘ₗ B_loc i ∘ₗ (subspaceEmbed V_i i).dualMap
theorem extendedLocalPrecond_def (i : ι) : extendedLocalPrecond V_i B_loc i =
    subspaceEmbed V_i i ∘ₗ B_loc i ∘ₗ (subspaceEmbed V_i i).dualMap := rfl
@[simp, grind =] theorem extendedLocalPrecond_apply_same (i : ι)
    (wg : Module.Dual ℝ (ExtendedSpace V_i)) :
    extendedLocalPrecond V_i B_loc i wg i = B_loc i (wg ∘ₗ subspaceEmbed V_i i) := by
  rw [extendedLocalPrecond_def]; simp only [LinearMap.comp_apply, subspaceEmbed_apply_same]; rfl
theorem extendedLocalPrecond_apply_ne {i j : ι} (hij : j ≠ i)
    (wg : Module.Dual ℝ (ExtendedSpace V_i)) : extendedLocalPrecond V_i B_loc i wg j = 0 := by
  rw [extendedLocalPrecond_def, LinearMap.comp_apply, LinearMap.comp_apply]
  exact subspaceEmbed_apply_ne V_i hij _
/-- Dual self-adjointness of $B_i : V_i^* \to V_i$ transfers to $\underline{B}_i$. -/
theorem isDualSelfAdjoint_extendedLocalPrecond (i : ι) (hB : IsDualSelfAdjoint (B_loc i)) :
    IsDualSelfAdjoint (extendedLocalPrecond V_i B_loc i) := by
  rw [isDualSelfAdjoint_def] at hB ⊢; intro wg wh
  simpa [extendedLocalPrecond_def, LinearMap.comp_apply] using
    hB ((subspaceEmbed V_i i).dualMap wg) ((subspaceEmbed V_i i).dualMap wh)
end LocalExtension

section LocalPreconditionedOperators
variable {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℝ V] (V_i : ι → Submodule ℝ V)
variable (A : V →ₗ[ℝ] Module.Dual ℝ V) (B_loc : ∀ i : ι, Module.Dual ℝ ↥(V_i i) →ₗ[ℝ] ↥(V_i i))
@[simp, grind =] theorem inducedPrecond_extendedLocalPrecond (i : ι) :
    inducedPrecond V_i (extendedLocalPrecond V_i B_loc i) =
      (V_i i).subtype ∘ₗ B_loc i ∘ₗ (V_i i).subtype.dualMap := by
  rw [inducedPrecond_def, extendedLocalPrecond_def]; apply LinearMap.ext; intro f
  have hd : (subspaceEmbed V_i i).dualMap ((sumOp V_i).dualMap f) = (V_i i).subtype.dualMap f := by
    ext v; simp
  simp [LinearMap.comp_apply, hd]
/-- Local preconditioned operator $T_i := S \underline{B}_i S^* A : V \to V$ on $V$. -/
noncomputable def localPrecondOp (i : ι) : Module.End ℝ V :=
  precondOp V_i A (extendedLocalPrecond V_i B_loc i)
theorem localPrecondOp_def (i : ι) :
    localPrecondOp V_i A B_loc i = precondOp V_i A (extendedLocalPrecond V_i B_loc i) := rfl
/-- Local preconditioned operator $\underline{T}_i := \underline{B}_i \underline{A}$. -/
noncomputable def extendedLocalPrecondOp (i : ι) : Module.End ℝ (ExtendedSpace V_i) :=
  extendedPrecondOp V_i A (extendedLocalPrecond V_i B_loc i)
theorem extendedLocalPrecondOp_def (i : ι) :
    extendedLocalPrecondOp V_i A B_loc i = extendedLocalPrecond V_i B_loc i ∘ₗ extendedOp V_i A :=
  extendedPrecondOp_def V_i A (extendedLocalPrecond V_i B_loc i)
/-- Intertwining identity $T_i S = S \underline{T}_i$ for local preconditioned operators. -/
theorem localPrecondOp_comp_sumOp (i : ι) :
    localPrecondOp V_i A B_loc i ∘ₗ sumOp V_i = sumOp V_i ∘ₗ extendedLocalPrecondOp V_i A B_loc i :=
  precondOp_comp_sumOp V_i A (extendedLocalPrecond V_i B_loc i)
end LocalPreconditionedOperators

/-! ### 2. Sequential Operator Product, Block-Gauss-Seidel Loop, and Closed-Form SSC -/

section SequentialProduct
variable {E E' : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']
/-- Ordered sequential composition product $\prod_{\ell = 0}^{r - 1} F_\ell =
F_{r - 1} \circ \dots \circ F_0$ of linear endomorphisms, applying $F_0$ first. -/
def seqOpProd : ∀ (r : ℕ), (Fin r → Module.End ℝ E) → Module.End ℝ E
  | 0, _ => LinearMap.id
  | r + 1, F => F (Fin.last r) ∘ₗ seqOpProd r (fun j ↦ F j.castSucc)
@[simp, grind =] theorem seqOpProd_zero (F : Fin 0 → Module.End ℝ E) :
    seqOpProd 0 F = LinearMap.id := rfl
@[simp, grind =] theorem seqOpProd_succ (r : ℕ) (F : Fin (r + 1) → Module.End ℝ E) :
    seqOpProd (r + 1) F = F (Fin.last r) ∘ₗ seqOpProd r (fun j ↦ F j.castSucc) := rfl
private theorem seqOpProd_succ_right (r : ℕ) (F : Fin (r + 1) → Module.End ℝ E) :
    seqOpProd (r + 1) F = seqOpProd r (fun j ↦ F j.succ) ∘ₗ F 0 := by
  induction r with
  | zero => apply LinearMap.ext; intro x; simp [Fin.last]
  | succ r ih =>
    rw [seqOpProd_succ, ih (fun j ↦ F j.castSucc), seqOpProd_succ]
    have hlast : F (Fin.last (r + 1)) = F (Fin.last r).succ := by rw [Fin.succ_last]
    have hmid : (fun j : Fin r ↦ F j.succ.castSucc) = fun j : Fin r ↦ F j.castSucc.succ :=
      funext fun j ↦ by rw [Fin.succ_castSucc]
    rw [hlast, hmid, LinearMap.comp_assoc]; rfl
private theorem seqOpProd_comp (r : ℕ) (F : Fin r → Module.End ℝ E) (G : Fin r → Module.End ℝ E')
    (Φ : E →ₗ[ℝ] E') (h : ∀ j : Fin r, G j ∘ₗ Φ = Φ ∘ₗ F j) :
    seqOpProd r G ∘ₗ Φ = Φ ∘ₗ seqOpProd r F := by
  induction r with
  | zero => apply LinearMap.ext; intro _; rfl
  | succ r ih =>
    rw [seqOpProd_succ, seqOpProd_succ, LinearMap.comp_assoc,
      ih (fun j ↦ F j.castSucc) (fun j ↦ G j.castSucc) (fun j ↦ h j.castSucc),
      ← LinearMap.comp_assoc, h (Fin.last r), LinearMap.comp_assoc]
private theorem id_sub_sum_comp_seqOpProd (r : ℕ) (G : Fin r → Module.End ℝ E) :
    LinearMap.id - (∑ j : Fin r, G j ∘ₗ seqOpProd j.val
      (fun l : Fin j.val ↦ LinearMap.id - G ⟨l.val, l.isLt.trans j.isLt⟩)) =
      seqOpProd r (fun j : Fin r ↦ LinearMap.id - G j) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.sum_univ_castSucc]
    have hsum : (∑ j : Fin r, G j.castSucc ∘ₗ seqOpProd j.castSucc.val (fun l : Fin j.castSucc.val ↦
        LinearMap.id - G ⟨l.val, l.isLt.trans j.castSucc.isLt⟩)) =
        ∑ j : Fin r, G j.castSucc ∘ₗ seqOpProd j.val (fun l : Fin j.val ↦
          LinearMap.id - G (⟨l.val, l.isLt.trans j.isLt⟩ : Fin r).castSucc) := rfl
    rw [hsum, sub_add_eq_sub_sub, ih (fun j : Fin r ↦ G j.castSucc), seqOpProd_succ]
    apply LinearMap.ext; intro x
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply]; rfl
end SequentialProduct

section SuccessiveSubspaceCorrection
variable {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℝ V] (V_i : ι → Submodule ℝ V)
variable (A : V →ₗ[ℝ] Module.Dual ℝ V) (B_loc : ∀ i : ι, Module.Dual ℝ ↥(V_i i) →ₗ[ℝ] ↥(V_i i))
/-- Single iteration step of the inexact block-Gauss-Seidel algorithm at subspace index $i$. -/
noncomputable def sscAlgStep (state : ExtendedSpace V_i × Module.Dual ℝ (ExtendedSpace V_i))
    (i : ι) : ExtendedSpace V_i × Module.Dual ℝ (ExtendedSpace V_i) :=
  let wt := extendedLocalPrecond V_i B_loc i state.2
  (state.1 + wt, state.2 - extendedOp V_i A wt)
theorem sscAlgStep_def (state : ExtendedSpace V_i × Module.Dual ℝ (ExtendedSpace V_i)) (i : ι) :
    sscAlgStep V_i A B_loc state i = (state.1 + extendedLocalPrecond V_i B_loc i state.2,
      state.2 - extendedOp V_i A (extendedLocalPrecond V_i B_loc i state.2)) := rfl
/-- Full $r$-step inexact block-Gauss-Seidel loop starting at $(0, \underline{v}_0)$. -/
noncomputable def sscAlgLoop : ∀ (r : ℕ), (Fin r → ι) → Module.Dual ℝ (ExtendedSpace V_i) →
    ExtendedSpace V_i × Module.Dual ℝ (ExtendedSpace V_i)
  | 0, _, wv₀ => (0, wv₀)
  | r + 1, seq, wv₀ =>
    sscAlgStep V_i A B_loc (sscAlgLoop r (fun j ↦ seq j.castSucc) wv₀) (seq (Fin.last r))
@[simp, grind =] theorem sscAlgLoop_zero (seq : Fin 0 → ι)
    (wv₀ : Module.Dual ℝ (ExtendedSpace V_i)) : sscAlgLoop V_i A B_loc 0 seq wv₀ = (0, wv₀) := rfl
@[simp, grind =] theorem sscAlgLoop_succ (r : ℕ) (seq : Fin (r + 1) → ι)
    (wv₀ : Module.Dual ℝ (ExtendedSpace V_i)) : sscAlgLoop V_i A B_loc (r + 1) seq wv₀ =
      sscAlgStep V_i A B_loc (sscAlgLoop V_i A B_loc r (fun j ↦ seq j.castSucc) wv₀)
        (seq (Fin.last r)) := rfl
/-- Closed-form successive subspace correction preconditioner $\underline{B}_{\mathrm{ssc}}$. -/
noncomputable def extendedSscPrecond {r : ℕ} (seq : Fin r → ι) :
    Module.Dual ℝ (ExtendedSpace V_i) →ₗ[ℝ] ExtendedSpace V_i :=
  ∑ j : Fin r, extendedLocalPrecond V_i B_loc (seq j) ∘ₗ seqOpProd j.val (fun l : Fin j.val ↦
    LinearMap.id - extendedOp V_i A ∘ₗ
      extendedLocalPrecond V_i B_loc (seq ⟨l.val, l.isLt.trans j.isLt⟩))
theorem extendedSscPrecond_def {r : ℕ} (seq : Fin r → ι) : extendedSscPrecond V_i A B_loc seq =
    ∑ j : Fin r, extendedLocalPrecond V_i B_loc (seq j) ∘ₗ seqOpProd j.val (fun l : Fin j.val ↦
      LinearMap.id - extendedOp V_i A ∘ₗ
        extendedLocalPrecond V_i B_loc (seq ⟨l.val, l.isLt.trans j.isLt⟩)) := rfl
@[simp, grind =] theorem extendedSscPrecond_zero (seq : Fin 0 → ι) :
    extendedSscPrecond V_i A B_loc seq = 0 := by simp [extendedSscPrecond_def]
private theorem extendedSscPrecond_succ_last {r : ℕ} (seq : Fin (r + 1) → ι) :
    extendedSscPrecond V_i A B_loc seq =
      extendedSscPrecond V_i A B_loc (fun j : Fin r ↦ seq j.castSucc) +
        extendedLocalPrecond V_i B_loc (seq (Fin.last r)) ∘ₗ seqOpProd r (fun l : Fin r ↦
          LinearMap.id - extendedOp V_i A ∘ₗ extendedLocalPrecond V_i B_loc (seq l.castSucc)) := by
  rw [extendedSscPrecond_def, Fin.sum_univ_castSucc, extendedSscPrecond_def]; rfl
/-- Exact agreement between `sscAlgLoop` and `extendedSscPrecond` with its residual product. -/
theorem sscAlgLoop_eq (r : ℕ) (seq : Fin r → ι) (wv₀ : Module.Dual ℝ (ExtendedSpace V_i)) :
    (sscAlgLoop V_i A B_loc r seq wv₀).1 = extendedSscPrecond V_i A B_loc seq wv₀ ∧
      (sscAlgLoop V_i A B_loc r seq wv₀).2 = seqOpProd r
        (fun l ↦ LinearMap.id - extendedOp V_i A ∘ₗ
          extendedLocalPrecond V_i B_loc (seq l)) wv₀ := by
  induction r with
  | zero => simp
  | succ r ih =>
    obtain ⟨ih1, ih2⟩ := ih (fun j ↦ seq j.castSucc)
    rw [sscAlgLoop_succ, sscAlgStep_def, ih1, ih2, extendedSscPrecond_succ_last, seqOpProd_succ]
    exact ⟨by simp only [LinearMap.add_apply, LinearMap.comp_apply],
      by simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply]⟩
private theorem id_sub_extendedOp_comp_extendedSscPrecond {r : ℕ} (seq : Fin r → ι) :
    LinearMap.id - extendedOp V_i A ∘ₗ extendedSscPrecond V_i A B_loc seq = seqOpProd r
      (fun j ↦ LinearMap.id - extendedOp V_i A ∘ₗ extendedLocalPrecond V_i B_loc (seq j)) := by
  rw [extendedSscPrecond_def, comp_sum_linear]
  simpa only [LinearMap.comp_assoc] using id_sub_sum_comp_seqOpProd r
    (fun j : Fin r ↦ extendedOp V_i A ∘ₗ extendedLocalPrecond V_i B_loc (seq j))
private theorem extendedSscPrecond_succ_first {r : ℕ} (seq : Fin (r + 1) → ι) :
    extendedSscPrecond V_i A B_loc seq = extendedLocalPrecond V_i B_loc (seq 0) +
      extendedSscPrecond V_i A B_loc (fun j : Fin r ↦ seq j.succ) ∘ₗ
        (LinearMap.id - extendedOp V_i A ∘ₗ extendedLocalPrecond V_i B_loc (seq 0)) := by
  rw [extendedSscPrecond_def, Fin.sum_univ_succ, extendedSscPrecond_def, sum_comp_linear]
  simp only [Fin.val_zero, seqOpProd_zero, LinearMap.comp_id]; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hprod : seqOpProd j.succ.val (fun l : Fin j.succ.val ↦ LinearMap.id - extendedOp V_i A ∘ₗ
      extendedLocalPrecond V_i B_loc (seq ⟨l.val, l.isLt.trans j.succ.isLt⟩)) =
      seqOpProd j.val (fun l : Fin j.val ↦ LinearMap.id - extendedOp V_i A ∘ₗ
        extendedLocalPrecond V_i B_loc (seq (⟨l.val, l.isLt.trans j.isLt⟩ : Fin r).succ)) ∘ₗ
        (LinearMap.id - extendedOp V_i A ∘ₗ extendedLocalPrecond V_i B_loc (seq 0)) :=
    seqOpProd_succ_right j.val _
  rw [hprod, LinearMap.comp_assoc]
/-- Extended SSC preconditioned operator $\underline{T}_{\mathrm{ssc}} :=
\underline{B}_{\mathrm{ssc}} \underline{A}$. -/
noncomputable def extendedSscPrecondOp {r : ℕ} (seq : Fin r → ι) :
    Module.End ℝ (ExtendedSpace V_i) :=
  extendedPrecondOp V_i A (extendedSscPrecond V_i A B_loc seq)
theorem extendedSscPrecondOp_def {r : ℕ} (seq : Fin r → ι) :
    extendedSscPrecondOp V_i A B_loc seq = extendedSscPrecond V_i A B_loc seq ∘ₗ extendedOp V_i A :=
  extendedPrecondOp_def V_i A (extendedSscPrecond V_i A B_loc seq)
/-- Multiplicative Schwarz preconditioner
$B_{\mathrm{ssc}} := S \underline{B}_{\mathrm{ssc}} S^*$. -/
noncomputable def sscPrecond {r : ℕ} (seq : Fin r → ι) : Module.Dual ℝ V →ₗ[ℝ] V :=
  inducedPrecond V_i (extendedSscPrecond V_i A B_loc seq)
theorem sscPrecond_def {r : ℕ} (seq : Fin r → ι) : sscPrecond V_i A B_loc seq =
    sumOp V_i ∘ₗ extendedSscPrecond V_i A B_loc seq ∘ₗ (sumOp V_i).dualMap :=
  inducedPrecond_def V_i (extendedSscPrecond V_i A B_loc seq)
/-- Closed-form sum expansion $\underline{T}_{\mathrm{ssc}} = \sum_{j = 0}^{r - 1}
\underline{T}_{i_j} \prod_{\ell = 0}^{j - 1} (\mathrm{id} - \underline{T}_{i_\ell})$. -/
theorem extendedSscPrecondOp_eq_sum {r : ℕ} (seq : Fin r → ι) :
    extendedSscPrecondOp V_i A B_loc seq =
      ∑ j : Fin r, extendedLocalPrecondOp V_i A B_loc (seq j) ∘ₗ seqOpProd j.val (fun l ↦
        LinearMap.id - extendedLocalPrecondOp V_i A B_loc (seq ⟨l.val, l.isLt.trans j.isLt⟩)) := by
  rw [extendedSscPrecondOp_def, extendedSscPrecond_def, sum_comp_linear]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hinter := seqOpProd_comp j.val
    (fun l ↦ LinearMap.id - extendedLocalPrecondOp V_i A B_loc (seq ⟨l.val, l.isLt.trans j.isLt⟩))
    (fun l ↦ LinearMap.id - extendedOp V_i A ∘ₗ
      extendedLocalPrecond V_i B_loc (seq ⟨l.val, l.isLt.trans j.isLt⟩))
    (extendedOp V_i A) (fun _ ↦ by ext wu wv; simp [extendedLocalPrecondOp_def])
  rw [LinearMap.comp_assoc, hinter, ← LinearMap.comp_assoc, ← extendedLocalPrecondOp_def]
/-- Multiplicative Schwarz error-propagation identity on $\underline{V}$. -/
theorem id_sub_extendedSscPrecondOp {r : ℕ} (seq : Fin r → ι) :
    LinearMap.id - extendedSscPrecondOp V_i A B_loc seq =
      seqOpProd r (fun j ↦ LinearMap.id - extendedLocalPrecondOp V_i A B_loc (seq j)) := by
  rw [extendedSscPrecondOp_eq_sum]
  exact id_sub_sum_comp_seqOpProd r (fun j ↦ extendedLocalPrecondOp V_i A B_loc (seq j))
/-- Multiplicative Schwarz error-propagation identity on $V$. -/
theorem id_sub_sscPrecond_comp {r : ℕ} (seq : Fin r → ι) :
    LinearMap.id - sscPrecond V_i A B_loc seq ∘ₗ A =
      seqOpProd r (fun j ↦ LinearMap.id - localPrecondOp V_i A B_loc (seq j)) := by
  have hsum : sscPrecond V_i A B_loc seq ∘ₗ A =
      ∑ j : Fin r, localPrecondOp V_i A B_loc (seq j) ∘ₗ seqOpProd j.val (fun l ↦
        LinearMap.id - localPrecondOp V_i A B_loc (seq ⟨l.val, l.isLt.trans j.isLt⟩)) := by
    rw [sscPrecond_def, extendedSscPrecond_def, sum_comp_linear, comp_sum_linear, sum_comp_linear]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hinter := seqOpProd_comp j.val
      (fun l ↦ LinearMap.id - localPrecondOp V_i A B_loc (seq ⟨l.val, l.isLt.trans j.isLt⟩))
      (fun l ↦ LinearMap.id - extendedOp V_i A ∘ₗ
        extendedLocalPrecond V_i B_loc (seq ⟨l.val, l.isLt.trans j.isLt⟩))
      ((sumOp V_i).dualMap ∘ₗ A) (fun _ ↦ by
        ext u wv; simp [localPrecondOp_def, precondOp_def, inducedPrecond_def, extendedOp_def])
    simp only [LinearMap.comp_assoc, hinter, localPrecondOp_def, precondOp_def, inducedPrecond_def]
  rw [hsum]; exact id_sub_sum_comp_seqOpProd r (fun j ↦ localPrecondOp V_i A B_loc (seq j))
end SuccessiveSubspaceCorrection

/-! ### 3. Subspace Restrictions, Diagonal Blocks, and Exact Local Solvers -/

section SubspaceRestrictionsAndDiagonal
variable {ι V : Type*} [AddCommGroup V] [Module ℝ V] (V_i : ι → Submodule ℝ V)
/-- Galerkin restriction $A_{ii} := \iota_i^* A \iota_i : V_i \to V_i^*$ of $A$ to $V_i$. -/
def localSubspaceOp (A : V →ₗ[ℝ] Module.Dual ℝ V) (i : ι) :
    ↥(V_i i) →ₗ[ℝ] Module.Dual ℝ ↥(V_i i) := (V_i i).subtype.dualMap ∘ₗ A ∘ₗ (V_i i).subtype
theorem localSubspaceOp_def (A : V →ₗ[ℝ] Module.Dual ℝ V) (i : ι) :
    localSubspaceOp V_i A i = (V_i i).subtype.dualMap ∘ₗ A ∘ₗ (V_i i).subtype := rfl
@[simp, grind =] theorem localSubspaceOp_apply_apply (A : V →ₗ[ℝ] Module.Dual ℝ V) (i : ι)
    (u v : ↥(V_i i)) : localSubspaceOp V_i A i u v = A (u : V) (v : V) := rfl
theorem isPrimalSelfAdjoint_localSubspaceOp {A : V →ₗ[ℝ] Module.Dual ℝ V}
    (hA : IsPrimalSelfAdjoint A) (i : ι) : IsPrimalSelfAdjoint (localSubspaceOp V_i A i) := by
  rw [isPrimalSelfAdjoint_def] at hA ⊢; exact fun u v ↦ hA (u : V) (v : V)
theorem isPrimalCoercive_localSubspaceOp {A : V →ₗ[ℝ] Module.Dual ℝ V}
    (hA : IsPrimalCoercive A) (i : ι) : IsPrimalCoercive (localSubspaceOp V_i A i) := by
  rw [isPrimalCoercive_def] at hA ⊢; exact fun v hv ↦ hA (v : V) (Submodule.coe_eq_zero.not.mpr hv)
theorem bijective_localSubspaceOp [FiniteDimensional ℝ V] {A : V →ₗ[ℝ] Module.Dual ℝ V}
    (hApos : IsPrimalCoercive A) (i : ι) : Function.Bijective (localSubspaceOp V_i A i) :=
  bijective_of_isPrimalCoercive (isPrimalCoercive_localSubspaceOp V_i hApos i)
/-- Exact local solver $B_i = A_{ii}^{-1} : V_i^* \to V_i$ associated with coercive $A$. -/
noncomputable def exactLocalSolver [FiniteDimensional ℝ V] (A : V →ₗ[ℝ] Module.Dual ℝ V)
    (hApos : IsPrimalCoercive A) (i : ι) : Module.Dual ℝ ↥(V_i i) →ₗ[ℝ] ↥(V_i i) :=
  (LinearEquiv.ofBijective (localSubspaceOp V_i A i)
    (bijective_localSubspaceOp V_i hApos i)).symm.toLinearMap
@[simp, grind =] theorem localSubspaceOp_exactLocalSolver_apply [FiniteDimensional ℝ V]
    (A : V →ₗ[ℝ] Module.Dual ℝ V) (hApos : IsPrimalCoercive A) (i : ι)
    (g : Module.Dual ℝ ↥(V_i i)) : localSubspaceOp V_i A i (exactLocalSolver V_i A hApos i g) = g :=
  LinearEquiv.apply_symm_apply
    (LinearEquiv.ofBijective (localSubspaceOp V_i A i) (bijective_localSubspaceOp V_i hApos i)) g
theorem bijective_exactLocalSolver [FiniteDimensional ℝ V] (A : V →ₗ[ℝ] Module.Dual ℝ V)
    (hApos : IsPrimalCoercive A) (i : ι) : Function.Bijective (exactLocalSolver V_i A hApos i) :=
  (LinearEquiv.ofBijective (localSubspaceOp V_i A i)
    (bijective_localSubspaceOp V_i hApos i)).symm.bijective
theorem isDualSelfAdjoint_exactLocalSolver [FiniteDimensional ℝ V] {A : V →ₗ[ℝ] Module.Dual ℝ V}
    (hAsym : IsPrimalSelfAdjoint A) (hApos : IsPrimalCoercive A) (i : ι) :
    IsDualSelfAdjoint (exactLocalSolver V_i A hApos i) := by
  rw [isDualSelfAdjoint_def]; intro g h
  simpa only [localSubspaceOp_exactLocalSolver_apply] using
    isPrimalSelfAdjoint_localSubspaceOp V_i hAsym i
      (exactLocalSolver V_i A hApos i h) (exactLocalSolver V_i A hApos i g)

variable [Fintype ι]
/-- Block-diagonal operator $\underline{D} := \mathrm{diag}(A_{ii})_{i \in \iota}$. -/
def extendedDiagOp (A : V →ₗ[ℝ] Module.Dual ℝ V) :
    ExtendedSpace V_i →ₗ[ℝ] Module.Dual ℝ (ExtendedSpace V_i) :=
  ∑ i : ι, (subspaceProj V_i i).dualMap ∘ₗ localSubspaceOp V_i A i ∘ₗ subspaceProj V_i i
theorem extendedDiagOp_def (A : V →ₗ[ℝ] Module.Dual ℝ V) : extendedDiagOp V_i A =
    ∑ i : ι, (subspaceProj V_i i).dualMap ∘ₗ localSubspaceOp V_i A i ∘ₗ subspaceProj V_i i := rfl
@[simp, grind =] theorem extendedDiagOp_apply_apply (A : V →ₗ[ℝ] Module.Dual ℝ V)
    (wu wv : ExtendedSpace V_i) :
    extendedDiagOp V_i A wu wv = ∑ i : ι, A (wu i : V) (wv i : V) := by simp [extendedDiagOp_def]
theorem isPrimalSelfAdjoint_extendedDiagOp {A : V →ₗ[ℝ] Module.Dual ℝ V}
    (hA : IsPrimalSelfAdjoint A) : IsPrimalSelfAdjoint (extendedDiagOp V_i A) := by
  rw [isPrimalSelfAdjoint_def] at hA ⊢; intro wu wv; simp only [extendedDiagOp_apply_apply]
  exact Finset.sum_congr rfl fun i _ ↦ hA (wu i : V) (wv i : V)
/-- Primal coercivity of $A$ implies strict positivity of $\underline{D}$ on $\underline{V}$. -/
theorem isPrimalCoercive_extendedDiagOp {A : V →ₗ[ℝ] Module.Dual ℝ V}
    (hA : IsPrimalCoercive A) : IsPrimalCoercive (extendedDiagOp V_i A) := by
  rw [isPrimalCoercive_def]; intro wv hwv; rw [extendedDiagOp_apply_apply]
  have hex : ∃ i : ι, wv i ≠ 0 := by
    by_contra h; push Not at h; exact hwv (WithLp.ofLp_injective 2 (funext h))
  obtain ⟨i₀, hi₀⟩ := hex
  exact Finset.sum_pos' (fun i _ ↦ hA.apply_self_nonneg (wv i : V))
    ⟨i₀, Finset.mem_univ i₀, isPrimalCoercive_localSubspaceOp V_i hA i₀ (wv i₀) hi₀⟩
private theorem extendedDiagOp_apply_subspaceEmbed (A : V →ₗ[ℝ] Module.Dual ℝ V)
    (wu : ExtendedSpace V_i) (k : ι) (v : ↥(V_i k)) :
    extendedDiagOp V_i A wu (subspaceEmbed V_i k v) = A (wu k : V) (v : V) := by
  rw [extendedDiagOp_apply_apply, Finset.sum_eq_single k, subspaceEmbed_apply_same]
  · intro i _ hik; rw [subspaceEmbed_apply_ne V_i hik, ZeroMemClass.coe_zero, map_zero]
  · exact fun hk ↦ False.elim (hk (Finset.mem_univ k))
private theorem extendedDiagOp_subspaceEmbed_apply (A : V →ₗ[ℝ] Module.Dual ℝ V)
    (k : ι) (u : ↥(V_i k)) (wv : ExtendedSpace V_i) :
    extendedDiagOp V_i A (subspaceEmbed V_i k u) wv = A (u : V) (wv k : V) := by
  rw [extendedDiagOp_apply_apply, Finset.sum_eq_single k, subspaceEmbed_apply_same]
  · intro i _ hik
    rw [subspaceEmbed_apply_ne V_i hik, ZeroMemClass.coe_zero, map_zero, LinearMap.zero_apply]
  · exact fun hk ↦ False.elim (hk (Finset.mem_univ k))
end SubspaceRestrictionsAndDiagonal

/-! ### 4. Forward, Backward, and Symmetric Gauss-Seidel SSC -/

section GeneralSequenceDualityAndInjectivity
variable {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℝ V]
private theorem dual_pairing_twoSweep {V_i : ι → Submodule ℝ V} {A : V →ₗ[ℝ] Module.Dual ℝ V}
    (hA : IsPrimalSelfAdjoint A)
    {P₁ P₂ Q₁ Q₂ : Module.Dual ℝ (ExtendedSpace V_i) →ₗ[ℝ] ExtendedSpace V_i}
    (h₁ : ∀ wg wh : Module.Dual ℝ (ExtendedSpace V_i), wg (P₁ wh) = wh (Q₁ wg))
    (h₂ : ∀ wg wh : Module.Dual ℝ (ExtendedSpace V_i), wg (P₂ wh) = wh (Q₂ wg))
    (wg wh : Module.Dual ℝ (ExtendedSpace V_i)) :
    wg ((P₁ + P₂ - P₂ ∘ₗ extendedOp V_i A ∘ₗ P₁) wh) =
      wh ((Q₂ + Q₁ - Q₁ ∘ₗ extendedOp V_i A ∘ₗ Q₂) wg) := by
  have hwA := isPrimalSelfAdjoint_extendedOp V_i hA; rw [isPrimalSelfAdjoint_def] at hwA
  have hmid : wg (P₂ (extendedOp V_i A (P₁ wh))) = wh (Q₁ (extendedOp V_i A (Q₂ wg))) := by
    rw [h₂ wg (extendedOp V_i A (P₁ wh)), hwA (P₁ wh) (Q₂ wg), h₁ (extendedOp V_i A (Q₂ wg)) wh]
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, map_sub, map_add]
  linarith [h₁ wg wh, h₂ wg wh]
private theorem dual_pairing_extendedSscPrecond_rev {V_i : ι → Submodule ℝ V}
    {A : V →ₗ[ℝ] Module.Dual ℝ V} (hA : IsPrimalSelfAdjoint A)
    {B_loc : ∀ i : ι, Module.Dual ℝ ↥(V_i i) →ₗ[ℝ] ↥(V_i i)}
    (hB : ∀ i : ι, IsDualSelfAdjoint (B_loc i)) {r : ℕ} (seq : Fin r → ι)
    (wg wh : Module.Dual ℝ (ExtendedSpace V_i)) :
    wg (extendedSscPrecond V_i A B_loc seq wh) =
      wh (extendedSscPrecond V_i A B_loc (seq ∘ Fin.rev) wg) := by
  induction r generalizing wg wh with
  | zero => simp
  | succ r ih =>
    rw [extendedSscPrecond_succ_last, ← id_sub_extendedOp_comp_extendedSscPrecond,
      extendedSscPrecond_succ_first (seq := seq ∘ Fin.rev)]
    have h0 : (seq ∘ Fin.rev) (0 : Fin (r + 1)) = seq (Fin.last r) := by simp
    have hsucc : (fun j : Fin r ↦ (seq ∘ Fin.rev) j.succ) =
        (fun j : Fin r ↦ seq j.castSucc) ∘ Fin.rev := by funext j; simp [Fin.rev_succ]
    rw [h0, hsucc, LinearMap.comp_sub, LinearMap.comp_id, ← add_sub_assoc,
      LinearMap.comp_sub, LinearMap.comp_id, ← add_sub_assoc]
    have hs := isDualSelfAdjoint_extendedLocalPrecond V_i B_loc (seq (Fin.last r))
      (hB (seq (Fin.last r)))
    rw [isDualSelfAdjoint_def] at hs
    exact dual_pairing_twoSweep hA (ih (fun j ↦ seq j.castSucc)) (fun wg' wh' ↦ hs wh' wg') wg wh
private theorem extendedSscPrecond_apply_seq_of_injective (V_i : ι → Submodule ℝ V)
    (A : V →ₗ[ℝ] Module.Dual ℝ V) (B_loc : ∀ i : ι, Module.Dual ℝ ↥(V_i i) →ₗ[ℝ] ↥(V_i i))
    {r : ℕ} {seq : Fin r → ι} (hseq : Function.Injective seq) (m : Fin r)
    (wg : Module.Dual ℝ (ExtendedSpace V_i)) :
    extendedSscPrecond V_i A B_loc seq wg (seq m) = B_loc (seq m)
      ((seqOpProd m.val (fun l : Fin m.val ↦ LinearMap.id - extendedOp V_i A ∘ₗ
        extendedLocalPrecond V_i B_loc (seq ⟨l.val, l.isLt.trans m.isLt⟩)) wg) ∘ₗ
        subspaceEmbed V_i (seq m)) := by
  rw [← subspaceProj_apply, extendedSscPrecond_def, LinearMap.sum_apply, map_sum,
    Finset.sum_eq_single m, subspaceProj_apply, LinearMap.comp_apply,
    extendedLocalPrecond_apply_same]
  · intro j _ hjm; rw [subspaceProj_apply, LinearMap.comp_apply]
    exact extendedLocalPrecond_apply_ne V_i B_loc (fun h ↦ hjm (hseq h).symm) _
  · exact fun hm ↦ False.elim (hm (Finset.mem_univ m))
private theorem comp_subspaceEmbed_eq_zero_of_extendedSscPrecond_eq_zero
    {V_i : ι → Submodule ℝ V} {A : V →ₗ[ℝ] Module.Dual ℝ V}
    {B_loc : ∀ i : ι, Module.Dual ℝ ↥(V_i i) →ₗ[ℝ] ↥(V_i i)}
    (hB : ∀ i : ι, Function.Injective (B_loc i)) :
    ∀ {r : ℕ} {seq : Fin r → ι}, Function.Injective seq →
      ∀ {wg : Module.Dual ℝ (ExtendedSpace V_i)}, extendedSscPrecond V_i A B_loc seq wg = 0 →
        ∀ j : Fin r, wg ∘ₗ subspaceEmbed V_i (seq j) = 0
  | 0, _, _, _, _, j => Fin.elim0 j
  | r + 1, seq, hseq, wg, hwg, j => by
    have h0 := extendedSscPrecond_apply_seq_of_injective V_i A B_loc hseq 0 wg
    rw [hwg, show seqOpProd (0 : Fin (r + 1)).val _ = LinearMap.id from rfl,
      LinearMap.id_apply, ← subspaceProj_apply, map_zero] at h0
    have hg0 : wg ∘ₗ subspaceEmbed V_i (seq 0) = 0 := hB (seq 0) (by rw [← h0, map_zero])
    have hwB0 : extendedLocalPrecond V_i B_loc (seq 0) wg = 0 := by
      rw [extendedLocalPrecond_def, LinearMap.comp_apply, LinearMap.comp_apply]
      have hd : (subspaceEmbed V_i (seq 0)).dualMap wg = 0 := hg0; rw [hd, map_zero, map_zero]
    rw [extendedSscPrecond_succ_first] at hwg
    have hrest : extendedSscPrecond V_i A B_loc (fun k : Fin r ↦ seq k.succ) wg = 0 := by
      simpa only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
        LinearMap.id_apply, hwB0, map_zero, sub_zero, zero_add] using hwg
    exact Fin.cases hg0 (fun k ↦ comp_subspaceEmbed_eq_zero_of_extendedSscPrecond_eq_zero hB
      (hseq.comp (Fin.succ_injective r)) hrest k) j
private theorem bijective_extendedSscPrecond_of_bijective_seq [FiniteDimensional ℝ V]
    {V_i : ι → Submodule ℝ V} (A : V →ₗ[ℝ] Module.Dual ℝ V)
    {B_loc : ∀ i : ι, Module.Dual ℝ ↥(V_i i) →ₗ[ℝ] ↥(V_i i)}
    (hB : ∀ i : ι, Function.Bijective (B_loc i)) {r : ℕ} {seq : Fin r → ι}
    (hseq : Function.Bijective seq) : Function.Bijective (extendedSscPrecond V_i A B_loc seq) := by
  classical
  have hinj : Function.Injective (extendedSscPrecond V_i A B_loc seq) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro wg hwg
    have h0 := comp_subspaceEmbed_eq_zero_of_extendedSscPrecond_eq_zero (fun i ↦ (hB i).1) hseq.1
      (LinearMap.mem_ker.mp hwg)
    apply (extendedDualEquiv V_i).injective; ext i v; obtain ⟨j, rfl⟩ := hseq.2 i
    simpa using LinearMap.congr_fun (h0 j) v
  have _ : FiniteDimensional ℝ (ExtendedSpace V_i) :=
    LinearEquiv.finiteDimensional (WithLp.linearEquiv 2 ℝ (∀ i : ι, ↥(V_i i))).symm
  have hfin : Module.finrank ℝ (Module.Dual ℝ (ExtendedSpace V_i)) =
      Module.finrank ℝ (ExtendedSpace V_i) :=
    (Module.Basis.ofVectorSpace ℝ (ExtendedSpace V_i)).toDualEquiv.finrank_eq.symm
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩
private theorem extendedSscPrecond_apply_ne (V_i : ι → Submodule ℝ V)
    (A : V →ₗ[ℝ] Module.Dual ℝ V) (B_loc : ∀ i : ι, Module.Dual ℝ ↥(V_i i) →ₗ[ℝ] ↥(V_i i))
    {r : ℕ} {seq : Fin r → ι} {k : ι} (hk : ∀ j : Fin r, seq j ≠ k)
    (wg : Module.Dual ℝ (ExtendedSpace V_i)) : extendedSscPrecond V_i A B_loc seq wg k = 0 := by
  rw [← subspaceProj_apply, extendedSscPrecond_def, LinearMap.sum_apply, map_sum]
  exact Finset.sum_eq_zero fun j _ ↦ extendedLocalPrecond_apply_ne V_i B_loc (hk j).symm _
private theorem extendedSscPrecond_dualMap_subspaceProj_eq_zero (V_i : ι → Submodule ℝ V)
    (A : V →ₗ[ℝ] Module.Dual ℝ V) (B_loc : ∀ i : ι, Module.Dual ℝ ↥(V_i i) →ₗ[ℝ] ↥(V_i i)) :
    ∀ {r : ℕ} {seq : Fin r → ι} {k : ι}, (∀ j : Fin r, seq j ≠ k) →
      ∀ g : Module.Dual ℝ ↥(V_i k),
        extendedSscPrecond V_i A B_loc seq ((subspaceProj V_i k).dualMap g) = 0
  | 0, _, _, _, _ => by simp
  | r + 1, seq, k, hk, g => by
    have hb0 : extendedLocalPrecond V_i B_loc (seq 0) ((subspaceProj V_i k).dualMap g) = 0 := by
      have hd : (subspaceEmbed V_i (seq 0)).dualMap ((subspaceProj V_i k).dualMap g) = 0 := by
        ext v; simp [subspaceEmbed_apply_ne V_i (hk 0).symm v]
      rw [extendedLocalPrecond_def, LinearMap.comp_apply, LinearMap.comp_apply, hd,
        map_zero, map_zero]
    rw [extendedSscPrecond_succ_first]; simp only [LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.sub_apply, LinearMap.id_apply, hb0, map_zero, sub_zero, zero_add]
    exact extendedSscPrecond_dualMap_subspaceProj_eq_zero V_i A B_loc (fun j ↦ hk j.succ) g
private theorem extendedSscPrecond_rev_comp_diag_comp_exact [FiniteDimensional ℝ V]
    (V_i : ι → Submodule ℝ V) (A : V →ₗ[ℝ] Module.Dual ℝ V) (hApos : IsPrimalCoercive A) :
    ∀ {r : ℕ} {seq : Fin r → ι}, Function.Injective seq →
      extendedSscPrecond V_i A (exactLocalSolver V_i A hApos) (seq ∘ Fin.rev) ∘ₗ
        extendedDiagOp V_i A ∘ₗ extendedSscPrecond V_i A (exactLocalSolver V_i A hApos) seq =
      extendedSscPrecond V_i A (exactLocalSolver V_i A hApos) seq +
        extendedSscPrecond V_i A (exactLocalSolver V_i A hApos) (seq ∘ Fin.rev) -
        extendedSscPrecond V_i A (exactLocalSolver V_i A hApos) (seq ∘ Fin.rev) ∘ₗ
          extendedOp V_i A ∘ₗ extendedSscPrecond V_i A (exactLocalSolver V_i A hApos) seq
  | 0, _, _ => by simp
  | r + 1, seq, hseq => by
    set B_ex := exactLocalSolver V_i A hApos; set k := seq (Fin.last r)
    set seq' : Fin r → ι := fun j ↦ seq j.castSucc
    have hk : ∀ j : Fin r, seq' j ≠ k := fun j h ↦ ne_of_lt (Fin.castSucc_lt_last j) (hseq h)
    have h0 : (seq ∘ Fin.rev) (0 : Fin (r + 1)) = k := by simp [k]
    have hsucc : (fun j : Fin r ↦ (seq ∘ Fin.rev) j.succ) = seq' ∘ Fin.rev := by
      funext j; simp [seq', Fin.rev_succ]
    set Bk := extendedLocalPrecond V_i B_ex k
    have hBk_def : Bk = subspaceEmbed V_i k ∘ₗ B_ex k ∘ₗ (subspaceEmbed V_i k).dualMap := rfl
    set F := extendedSscPrecond V_i A B_ex seq'
    set R := extendedSscPrecond V_i A B_ex (seq' ∘ Fin.rev)
    have hDBk (wg) : extendedDiagOp V_i A (Bk wg) =
        (subspaceProj V_i k).dualMap ((subspaceEmbed V_i k).dualMap wg) := by
      ext wv; rw [hBk_def, LinearMap.comp_apply, LinearMap.comp_apply,
        extendedDiagOp_subspaceEmbed_apply, ← localSubspaceOp_apply_apply,
        localSubspaceOp_exactLocalSolver_apply]; rfl
    have hBkDF : Bk ∘ₗ (extendedDiagOp V_i A ∘ₗ F) = 0 := LinearMap.ext fun wg ↦ by
      have hd : (subspaceEmbed V_i k).dualMap (extendedDiagOp V_i A (F wg)) = 0 := by
        ext v; rw [LinearMap.dualMap_apply, LinearMap.zero_apply,
          extendedDiagOp_apply_subspaceEmbed, extendedSscPrecond_apply_ne V_i A B_ex hk wg,
          ZeroMemClass.coe_zero, map_zero, LinearMap.zero_apply]
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hBk_def]
      simp only [LinearMap.comp_apply, hd, map_zero, LinearMap.zero_apply]
    have hRDBk : R ∘ₗ (extendedDiagOp V_i A ∘ₗ Bk) = 0 := LinearMap.ext fun wg ↦ by
      simpa only [R, LinearMap.comp_apply, hDBk, LinearMap.zero_apply] using
        extendedSscPrecond_dualMap_subspaceProj_eq_zero V_i A B_ex
          (seq := seq' ∘ Fin.rev) (fun j ↦ hk j.rev) _
    have hBkDBk : Bk ∘ₗ (extendedDiagOp V_i A ∘ₗ Bk) = Bk := LinearMap.ext fun wg ↦ by
      have hd : (subspaceEmbed V_i k).dualMap
          ((subspaceProj V_i k).dualMap ((subspaceEmbed V_i k).dualMap wg)) =
          (subspaceEmbed V_i k).dualMap wg := by ext v; simp
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hDBk]
      nth_rw 1 [hBk_def]; simp only [LinearMap.comp_apply, hd]; rfl
    have hBkwABk : Bk ∘ₗ (extendedOp V_i A ∘ₗ Bk) = Bk := LinearMap.ext fun wg ↦ by
      have hd : (subspaceEmbed V_i k).dualMap (extendedOp V_i A (Bk wg)) =
          (subspaceEmbed V_i k).dualMap wg := by
        ext v; rw [hBk_def]; dsimp only [B_ex]
        simp only [LinearMap.comp_apply, LinearMap.dualMap_apply, extendedOp_apply_apply,
          sumOp_subspaceEmbed, ← localSubspaceOp_apply_apply,
          localSubspaceOp_exactLocalSolver_apply]
      rw [LinearMap.comp_apply, LinearMap.comp_apply]
      nth_rw 1 [hBk_def]; simp only [LinearMap.comp_apply, hd]; rfl
    have ih : R ∘ₗ (extendedDiagOp V_i A ∘ₗ F) = F + R - R ∘ₗ (extendedOp V_i A ∘ₗ F) :=
      extendedSscPrecond_rev_comp_diag_comp_exact V_i A hApos (hseq.comp (Fin.castSucc_injective r))
    rw [extendedSscPrecond_succ_last (seq := seq),
      ← id_sub_extendedOp_comp_extendedSscPrecond V_i A B_ex seq',
      extendedSscPrecond_succ_first (seq := seq ∘ Fin.rev), h0, hsucc]
    change (Bk + R ∘ₗ (LinearMap.id - extendedOp V_i A ∘ₗ Bk)) ∘ₗ
        (extendedDiagOp V_i A ∘ₗ (F + Bk ∘ₗ (LinearMap.id - extendedOp V_i A ∘ₗ F))) =
      F + Bk ∘ₗ (LinearMap.id - extendedOp V_i A ∘ₗ F) +
        (Bk + R ∘ₗ (LinearMap.id - extendedOp V_i A ∘ₗ Bk)) -
        (Bk + R ∘ₗ (LinearMap.id - extendedOp V_i A ∘ₗ Bk)) ∘ₗ
          (extendedOp V_i A ∘ₗ (F + Bk ∘ₗ (LinearMap.id - extendedOp V_i A ∘ₗ F)))
    simp only [LinearMap.comp_add, LinearMap.add_comp, LinearMap.comp_sub, LinearMap.sub_comp,
      LinearMap.comp_id, ← LinearMap.comp_assoc]
    simp only [LinearMap.comp_assoc, hBkDF, hRDBk, hBkDBk, hBkwABk, ih,
      LinearMap.zero_comp, LinearMap.comp_zero]; abel
end GeneralSequenceDualityAndInjectivity

section ForwardBackwardSymmetricGaussSeidel
variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V] (V_i : Fin n → Submodule ℝ V)
section Defs
variable (A : V →ₗ[ℝ] Module.Dual ℝ V) (B_loc : ∀ i : Fin n, Module.Dual ℝ ↥(V_i i) →ₗ[ℝ] ↥(V_i i))
/-- Forward SSC preconditioner $\underline{B}_{\mathrm{ssc}}^{\mathrm{forw}}$ (`seq = id`). -/
noncomputable def forwardSscPrecond :
    Module.Dual ℝ (ExtendedSpace V_i) →ₗ[ℝ] ExtendedSpace V_i :=
  extendedSscPrecond V_i A B_loc (id : Fin n → Fin n)
theorem forwardSscPrecond_def :
    forwardSscPrecond V_i A B_loc = extendedSscPrecond V_i A B_loc (id : Fin n → Fin n) := rfl
/-- Backward SSC preconditioner $\underline{B}_{\mathrm{ssc}}^{\mathrm{back}}$ (`seq = Fin.rev`). -/
noncomputable def backwardSscPrecond :
    Module.Dual ℝ (ExtendedSpace V_i) →ₗ[ℝ] ExtendedSpace V_i :=
  extendedSscPrecond V_i A B_loc (Fin.rev : Fin n → Fin n)
theorem backwardSscPrecond_def :
    backwardSscPrecond V_i A B_loc = extendedSscPrecond V_i A B_loc (Fin.rev : Fin n → Fin n) := rfl
/-- Symmetric Gauss-Seidel preconditioner $\underline{B}_{\mathrm{ssc}}^{\mathrm{back}} \circ
\underline{D} \circ \underline{B}_{\mathrm{ssc}}^{\mathrm{forw}}$. -/
noncomputable def symmGaussSeidelPrecond :
    Module.Dual ℝ (ExtendedSpace V_i) →ₗ[ℝ] ExtendedSpace V_i :=
  backwardSscPrecond V_i A B_loc ∘ₗ extendedDiagOp V_i A ∘ₗ forwardSscPrecond V_i A B_loc
theorem symmGaussSeidelPrecond_def : symmGaussSeidelPrecond V_i A B_loc =
    backwardSscPrecond V_i A B_loc ∘ₗ extendedDiagOp V_i A ∘ₗ forwardSscPrecond V_i A B_loc := rfl
/-- Two-sweep symmetrized SSC preconditioner $\underline{B}_{\mathrm{ssc}}^{\mathrm{forw}} +
\underline{B}_{\mathrm{ssc}}^{\mathrm{back}} - \underline{B}_{\mathrm{ssc}}^{\mathrm{back}}
\underline{A} \underline{B}_{\mathrm{ssc}}^{\mathrm{forw}}$. -/
noncomputable def symmTwoSweepSscPrecond :
    Module.Dual ℝ (ExtendedSpace V_i) →ₗ[ℝ] ExtendedSpace V_i :=
  forwardSscPrecond V_i A B_loc + backwardSscPrecond V_i A B_loc -
    backwardSscPrecond V_i A B_loc ∘ₗ extendedOp V_i A ∘ₗ forwardSscPrecond V_i A B_loc
theorem symmTwoSweepSscPrecond_def : symmTwoSweepSscPrecond V_i A B_loc =
    forwardSscPrecond V_i A B_loc + backwardSscPrecond V_i A B_loc -
      backwardSscPrecond V_i A B_loc ∘ₗ extendedOp V_i A ∘ₗ forwardSscPrecond V_i A B_loc := rfl
end Defs

/-- Adjoint duality between forward and backward SSC sweeps under canonical duality. -/
theorem dual_pairing_forwardSscPrecond_eq_backwardSscPrecond {A : V →ₗ[ℝ] Module.Dual ℝ V}
    (hA : IsPrimalSelfAdjoint A) {B_loc : ∀ i : Fin n, Module.Dual ℝ ↥(V_i i) →ₗ[ℝ] ↥(V_i i)}
    (hB : ∀ i : Fin n, IsDualSelfAdjoint (B_loc i))
    (wg wh : Module.Dual ℝ (ExtendedSpace V_i)) :
    wg (forwardSscPrecond V_i A B_loc wh) = wh (backwardSscPrecond V_i A B_loc wg) :=
  dual_pairing_extendedSscPrecond_rev hA hB id wg wh
/-- Block-triangular bijectivity of `forwardSscPrecond` on finite-dimensional spaces. -/
theorem bijective_forwardSscPrecond [FiniteDimensional ℝ V] (A : V →ₗ[ℝ] Module.Dual ℝ V)
    {B_loc : ∀ i : Fin n, Module.Dual ℝ ↥(V_i i) →ₗ[ℝ] ↥(V_i i)}
    (hB : ∀ i : Fin n, Function.Bijective (B_loc i)) :
    Function.Bijective (forwardSscPrecond V_i A B_loc) :=
  bijective_extendedSscPrecond_of_bijective_seq A hB Function.bijective_id
/-- Block-triangular bijectivity of `backwardSscPrecond` on finite-dimensional spaces. -/
theorem bijective_backwardSscPrecond [FiniteDimensional ℝ V] (A : V →ₗ[ℝ] Module.Dual ℝ V)
    {B_loc : ∀ i : Fin n, Module.Dual ℝ ↥(V_i i) →ₗ[ℝ] ↥(V_i i)}
    (hB : ∀ i : Fin n, Function.Bijective (B_loc i)) :
    Function.Bijective (backwardSscPrecond V_i A B_loc) :=
  bijective_extendedSscPrecond_of_bijective_seq A hB Fin.revPerm.bijective
/-- Dual self-adjointness of `symmGaussSeidelPrecond`. -/
theorem isDualSelfAdjoint_symmGaussSeidelPrecond {A : V →ₗ[ℝ] Module.Dual ℝ V}
    (hA : IsPrimalSelfAdjoint A) {B_loc : ∀ i : Fin n, Module.Dual ℝ ↥(V_i i) →ₗ[ℝ] ↥(V_i i)}
    (hB : ∀ i : Fin n, IsDualSelfAdjoint (B_loc i)) :
    IsDualSelfAdjoint (symmGaussSeidelPrecond V_i A B_loc) := by
  rw [isDualSelfAdjoint_def]; intro wg wh
  have hD := isPrimalSelfAdjoint_extendedDiagOp V_i hA; rw [isPrimalSelfAdjoint_def] at hD
  simp only [symmGaussSeidelPrecond_def, LinearMap.comp_apply]
  rw [← dual_pairing_forwardSscPrecond_eq_backwardSscPrecond V_i hA hB
      (extendedDiagOp V_i A (forwardSscPrecond V_i A B_loc wg)) wh,
    hD (forwardSscPrecond V_i A B_loc wg) (forwardSscPrecond V_i A B_loc wh),
    dual_pairing_forwardSscPrecond_eq_backwardSscPrecond V_i hA hB
      (extendedDiagOp V_i A (forwardSscPrecond V_i A B_loc wh)) wg]
/-- Dual self-adjointness of `symmTwoSweepSscPrecond`. -/
theorem isDualSelfAdjoint_symmTwoSweepSscPrecond {A : V →ₗ[ℝ] Module.Dual ℝ V}
    (hA : IsPrimalSelfAdjoint A) {B_loc : ∀ i : Fin n, Module.Dual ℝ ↥(V_i i) →ₗ[ℝ] ↥(V_i i)}
    (hB : ∀ i : Fin n, IsDualSelfAdjoint (B_loc i)) :
    IsDualSelfAdjoint (symmTwoSweepSscPrecond V_i A B_loc) := by
  rw [isDualSelfAdjoint_def]; intro wg wh
  have hpair := dual_pairing_twoSweep hA
    (dual_pairing_forwardSscPrecond_eq_backwardSscPrecond V_i hA hB)
    (fun wg' wh' ↦ (dual_pairing_forwardSscPrecond_eq_backwardSscPrecond V_i hA hB wh' wg').symm)
    wh wg
  rw [symmTwoSweepSscPrecond_def]
  simpa only [add_comm (backwardSscPrecond V_i A B_loc) (forwardSscPrecond V_i A B_loc),
    LinearMap.comp_assoc] using hpair
/-- Dual coercivity of `symmGaussSeidelPrecond` on finite-dimensional spaces. -/
theorem isDualCoercive_symmGaussSeidelPrecond [FiniteDimensional ℝ V]
    {A : V →ₗ[ℝ] Module.Dual ℝ V} (hAsym : IsPrimalSelfAdjoint A) (hApos : IsPrimalCoercive A)
    {B_loc : ∀ i : Fin n, Module.Dual ℝ ↥(V_i i) →ₗ[ℝ] ↥(V_i i)}
    (hBsym : ∀ i : Fin n, IsDualSelfAdjoint (B_loc i))
    (hBbij : ∀ i : Fin n, Function.Bijective (B_loc i)) :
    IsDualCoercive (symmGaussSeidelPrecond V_i A B_loc) := by
  rw [isDualCoercive_def]; intro wg hwg
  simp only [symmGaussSeidelPrecond_def, LinearMap.comp_apply]
  rw [← dual_pairing_forwardSscPrecond_eq_backwardSscPrecond V_i hAsym hBsym
      (extendedDiagOp V_i A (forwardSscPrecond V_i A B_loc wg)) wg]
  have hfw : forwardSscPrecond V_i A B_loc wg ≠ 0 := fun h0 ↦
    hwg ((bijective_forwardSscPrecond V_i A hBbij).1 (by rw [h0, map_zero]))
  exact isPrimalCoercive_extendedDiagOp V_i hApos (forwardSscPrecond V_i A B_loc wg) hfw
/-- With exact local solvers, `symmGaussSeidelPrecond` is dual-self-adjoint and dual-coercive. -/
theorem isDualSelfAdjoint_and_coercive_symmGaussSeidelPrecond_exactLocalSolver
    [FiniteDimensional ℝ V] {A : V →ₗ[ℝ] Module.Dual ℝ V}
    (hAsym : IsPrimalSelfAdjoint A) (hApos : IsPrimalCoercive A) :
    IsDualSelfAdjoint (symmGaussSeidelPrecond V_i A (exactLocalSolver V_i A hApos)) ∧
      IsDualCoercive (symmGaussSeidelPrecond V_i A (exactLocalSolver V_i A hApos)) :=
  ⟨isDualSelfAdjoint_symmGaussSeidelPrecond V_i hAsym
      (isDualSelfAdjoint_exactLocalSolver V_i hAsym hApos),
    isDualCoercive_symmGaussSeidelPrecond V_i hAsym hApos
      (isDualSelfAdjoint_exactLocalSolver V_i hAsym hApos)
      (bijective_exactLocalSolver V_i A hApos)⟩
/-- With exact local solvers, `symmGaussSeidelPrecond` equals `symmTwoSweepSscPrecond`. -/
theorem symmGaussSeidelPrecond_exactLocalSolver_eq_symmTwoSweepSscPrecond [FiniteDimensional ℝ V]
    (A : V →ₗ[ℝ] Module.Dual ℝ V) (hApos : IsPrimalCoercive A) :
    symmGaussSeidelPrecond V_i A (exactLocalSolver V_i A hApos) =
      symmTwoSweepSscPrecond V_i A (exactLocalSolver V_i A hApos) := by
  have h := extendedSscPrecond_rev_comp_diag_comp_exact V_i A hApos
    (Function.injective_id (α := Fin n))
  rw [Function.id_comp] at h
  rw [symmGaussSeidelPrecond_def, symmTwoSweepSscPrecond_def,
    forwardSscPrecond_def, backwardSscPrecond_def]
  exact h
end ForwardBackwardSymmetricGaussSeidel

end Papers.arxiv_2408_17273
