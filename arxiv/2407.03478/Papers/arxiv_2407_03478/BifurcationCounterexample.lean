module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah Stevenson, "Periodic Gravity-Capillary
   Roll Wave Solutions to the Inclined Viscous Shallow Water Equations in Two Dimensions",
   arXiv:2407.03478, https://arxiv.org/abs/2407.03478, DOI: https://doi.org/10.1137/24m1674406.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Papers.arxiv_2407_03478.MultiparameterBifurcation

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Order.SupIndep
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Real $\ell^2$ Counterexample for Unclosed-Complement Multiparameter Bifurcation

Constructs an explicit smooth map $f : \mathbb{R}^1 \times \ell^2(\mathbb{N}, \mathbb{R}) \to
\ell^2(\mathbb{N}, \mathbb{R})$, an unclosed algebraic complement $Z = \ker \varphi$ of
$E_\star = \mathbb{R} e_0$, and a compact set $K = \{e_0, -e_0\} \subseteq A_\star$ showing that
omitting the hypothesis `IsClosed (Z : Set X)` from `multiparameterBifurcation` makes the
combined existence-and-local-uniqueness statement false (`arXiv:2407.03478`).

## Main declarations

- `Papers.arxiv_2407_03478.lp2`, `Papers.arxiv_2407_03478.ceE0`,
  `Papers.arxiv_2407_03478.ceE1`, `Papers.arxiv_2407_03478.ceEval0`,
  `Papers.arxiv_2407_03478.ceL`, `Papers.arxiv_2407_03478.ceS`,
  `Papers.arxiv_2407_03478.ceF`, `Papers.arxiv_2407_03478.ceF_def`,
  `Papers.arxiv_2407_03478.ceW`, `Papers.arxiv_2407_03478.cePhi`,
  `Papers.arxiv_2407_03478.ceZ`, `Papers.arxiv_2407_03478.ceK`,
  `Papers.arxiv_2407_03478.counterexample_not_conclusion`,
  `Papers.arxiv_2407_03478.multiparameterBifurcation_without_isClosed_false`.

## Source correspondence & errata

Demonstrates why `IsClosed (Z : Set X)` is required in
`Papers.arxiv_2407_03478.multiparameterBifurcation` (repaired erratum for
`\label{theorem on multiparameter bifurcation}` in `2_draft.tex`,
`arXiv:2407.03478`).
-/

public section

noncomputable section

namespace Papers.arxiv_2407_03478

open Filter Topology
open scoped ContDiff

/-- The ambient real Banach space $\ell^2(\mathbb{N}, \mathbb{R})$ for the counterexample. -/
abbrev lp2 : Type := lp (fun _ : ℕ ↦ ℝ) 2

/-- The $0$-th standard basis vector $e_0 \in \ell^2(\mathbb{N}, \mathbb{R})$. -/
def ceE0 : lp2 := lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 1

/-- The $1$-st standard basis vector $e_1 \in \ell^2(\mathbb{N}, \mathbb{R})$. -/
def ceE1 : lp2 := lp.single (E := fun _ : ℕ ↦ ℝ) 2 1 1

/-- Continuous coordinate-$0$ evaluation functional on $\ell^2(\mathbb{N}, \mathbb{R})$. -/
def ceEval0 : lp2 →L[ℝ] ℝ := lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 0

/-- The projection $L x = x - x_0 e_0$ on $\ell^2(\mathbb{N}, \mathbb{R})$. -/
def ceL : lp2 →L[ℝ] lp2 := ContinuousLinearMap.id ℝ lp2 - ceEval0.smulRight ceE0

private def ceSSeq (y : lp2) (k : ℕ) : ℝ := if k < 2 then 0 else y (k - 1)

private lemma ceS_sum_le (y : lp2) (s : Finset ℕ) :
    ∑ i ∈ s, ‖ceSSeq y i‖ ^ (2 : ENNReal).toReal ≤ ‖y‖ ^ (2 : ℝ) := by
  have h0 : ∑ i ∈ s.filter (· < 2), ‖ceSSeq y i‖ ^ (2 : ENNReal).toReal = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by simp [ceSSeq, (Finset.mem_filter.mp hi).2]
  have hge : ∑ i ∈ s.filter (fun k ↦ ¬ k < 2), ‖ceSSeq y i‖ ^ (2 : ENNReal).toReal =
      ∑ i ∈ s.filter (fun k ↦ ¬ k < 2), ‖y (i - 1)‖ ^ (2 : ℝ) :=
    Finset.sum_congr rfl fun i hi ↦ by simp [ceSSeq, (Finset.mem_filter.mp hi).2]
  have hinj : ∀ a ∈ s.filter (fun k ↦ ¬ k < 2), ∀ b ∈ s.filter (fun k ↦ ¬ k < 2),
      a - 1 = b - 1 → a = b := fun a ha b hb _ ↦ by
    have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2; omega
  rw [← Finset.sum_filter_add_sum_filter_not s (· < 2), h0, zero_add, hge,
    ← Finset.sum_image (f := fun j ↦ ‖y j‖ ^ (2 : ℝ)) hinj]
  simpa using lp.sum_rpow_le_norm_rpow (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) y
    ((s.filter (fun k ↦ ¬ k < 2)).image (· - 1))

private lemma ceS_memℓp (y : lp2) : Memℓp (ceSSeq y) 2 :=
  memℓp_gen' (C := ‖y‖ ^ (2 : ℝ)) fun s ↦ ceS_sum_le y s

/-- The shifted tail operator $S : \ell^2 \to_L \ell^2$ given by $(S y)_0 = (S y)_1 = 0$ and
$(S y)_{k+2} = y_{k+1}$. -/
def ceS : lp2 →L[ℝ] lp2 :=
  LinearMap.mkContinuous
    { toFun := fun y ↦ ⟨ceSSeq y, ceS_memℓp y⟩
      map_add' := fun x y ↦ by
        ext k; simp only [lp.coeFn_add, Pi.add_apply, ceSSeq]; split_ifs <;> simp
      map_smul' := fun r x ↦ by
        ext k; simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ceSSeq]; split_ifs <;> simp }
    1 (fun y ↦ by
      rw [one_mul]; exact lp.norm_le_of_forall_sum_le
        (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) (norm_nonneg y) (ceS_sum_le y))

@[simp] private lemma ceE0_apply (k : ℕ) : ceE0 k = if k = 0 then 1 else 0 := by
  simp only [ceE0, lp.single_apply, Pi.single_apply]
@[simp] private lemma ceE1_apply (k : ℕ) : ceE1 k = if k = 1 then 1 else 0 := by
  simp only [ceE1, lp.single_apply, Pi.single_apply]
@[simp] private lemma ceEval0_apply (x : lp2) : ceEval0 x = x 0 := by rfl
@[simp] private lemma ceL_apply (x : lp2) (k : ℕ) : ceL x k = if k = 0 then 0 else x k := by
  simp only [ceL, sub_apply, ContinuousLinearMap.coe_id', id_eq,
    ContinuousLinearMap.smulRight_apply, ceEval0_apply, lp.coeFn_sub, Pi.sub_apply,
    lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ceE0_apply]
  split_ifs with hk <;> [subst hk; skip] <;> ring
@[simp] private lemma ceS_zero (y : lp2) : ceS y 0 = 0 := by simp [ceS, ceSSeq]
@[simp] private lemma ceS_one (y : lp2) : ceS y 1 = 0 := by simp [ceS, ceSSeq]
@[simp] private lemma ceS_succ_succ (y : lp2) (k : ℕ) : ceS y (k + 2) = y (k + 1) := by
  change ceSSeq y (k + 2) = y (k + 1); simp [ceSSeq, show ¬ (k + 2 < 2) by omega]

/-- The smooth counterexample map $f : \mathbb{R}^1 \times \ell^2 \to \ell^2$ given by
$f(\lambda, x) = (\lambda_0 x_0) e_0 + L x - x_0^2 e_1 - \frac{1}{2} x_0 S(L x)$. -/
def ceF (p : EuclideanSpace ℝ (Fin 1) × lp2) : lp2 :=
  (p.1 0 * p.2 0) • ceE0 + ceL p.2 - (p.2 0 ^ 2) • ceE1 - ((1 / 2 : ℝ) * p.2 0) • ceS (ceL p.2)

/-- Definitional unfolding of `ceF`. -/
theorem ceF_def (p : EuclideanSpace ℝ (Fin 1) × lp2) :
    ceF p = (p.1 0 * p.2 0) • ceE0 + ceL p.2 - (p.2 0 ^ 2) • ceE1 -
      ((1 / 2 : ℝ) * p.2 0) • ceS (ceL p.2) := by
  rfl

private lemma ceF_contDiff : ContDiff ℝ ∞ ceF :=
  ((((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.comp contDiff_fst).mul
    (ceEval0.contDiff.comp contDiff_snd)).smul contDiff_const).add
      (ceL.contDiff.comp contDiff_snd)).sub
    (((ceEval0.contDiff.comp contDiff_snd).pow 2).smul contDiff_const)).sub
    ((contDiff_const.mul (ceEval0.contDiff.comp contDiff_snd)).smul
      ((ceS.comp ceL).contDiff.comp contDiff_snd))

private lemma ceF_triv (lam : EuclideanSpace ℝ (Fin 1)) : ceF (lam, 0) = 0 := by simp [ceF]

private lemma ceF_fderivX (lam : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ ceF (lam, 0) ∘L ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 1)) lp2 =
      (lam 0 • ceEval0.smulRight ceE0) + ceL := by
  have h1 := (lam 0 • ceEval0.smulRight ceE0).hasFDerivAt (x := (0 : lp2))
  have h3 := ((ceEval0.hasFDerivAt (x := (0 : lp2))).pow 2).smul_const ceE1
  have h4 := ((ceEval0.hasFDerivAt (x := (0 : lp2))).const_smul (1 / 2 : ℝ)).smul
    ((ceS.comp ceL).hasFDerivAt (x := (0 : lp2)))
  have hinr : HasFDerivAt (fun x : lp2 ↦ (lam, x))
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 1)) lp2) 0 :=
    ((hasFDerivAt_const lam (0 : lp2)).prodMk (hasFDerivAt_id (0 : lp2))).congr_fderiv
      (by ext <;> simp)
  exact (((ceF_contDiff.differentiable (by simp) (lam, 0)).hasFDerivAt).comp 0 hinr).unique
    (((((h1.add ceL.hasFDerivAt).sub h3).sub h4).congr_fderiv
      (by ext x; simp)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ by simp [ceF, ceEval0_apply, mul_smul]))

private lemma ceF_fderivX_zero :
    fderiv ℝ ceF ((0 : EuclideanSpace ℝ (Fin 1)), 0) ∘L
      ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 1)) lp2 = ceL := by
  simpa using ceF_fderivX 0

private lemma ceL_ker_eq : LinearMap.ker (ceL : lp2 →ₗ[ℝ] lp2) = ℝ ∙ ceE0 := by
  ext x; simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Submodule.mem_span_singleton]
  refine ⟨fun hx ↦ ⟨x 0, ?_⟩, fun ⟨c, hc⟩ ↦ ?_⟩
  · ext k; have hxk := congrArg (fun y : lp2 ↦ y k) hx
    simp only [ceL_apply, lp.coeFn_zero, Pi.zero_apply] at hxk
    simp only [lp.coeFn_smul, Pi.smul_apply, ceE0_apply, smul_eq_mul]
    split_ifs with hk; · subst hk; ring
    · simpa [hk] using hxk.symm
  · subst hc; ext k; simp only [ceL_apply, lp.coeFn_smul, Pi.smul_apply, ceE0_apply, smul_eq_mul,
      lp.coeFn_zero, Pi.zero_apply]; split_ifs <;> ring

private lemma ceL_range_eq :
    LinearMap.range (ceL : lp2 →ₗ[ℝ] lp2) = LinearMap.ker (ceEval0 : lp2 →ₗ[ℝ] ℝ) := by
  ext y; simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, LinearMap.mem_ker,
    ceEval0_apply]
  refine ⟨fun ⟨x, hx⟩ ↦ by subst hx; simp, fun hy0 ↦ ⟨y, ?_⟩⟩
  ext k; simp only [ceL_apply]; split_ifs with hk; · subst hk; exact hy0.symm
  · rfl

private lemma ceE0_norm : ‖ceE0‖ = 1 := by
  simp [ceE0, lp.norm_single (E := fun _ : ℕ ↦ ℝ) (by norm_num : (0 : ENNReal) < 2) 0 (1 : ℝ)]
private lemma ceE0_ne_zero : ceE0 ≠ 0 := fun h ↦ by
  have := congrArg norm h; rw [ceE0_norm, norm_zero] at this; norm_num at this

private lemma ceF_d12_eq :
    (fun lam : EuclideanSpace ℝ (Fin 1) ↦ fderiv ℝ ceF (lam, 0) (0, ceE0)) =
      ⇑((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).smulRight ceE0) := by
  funext lam
  have hLe0 : ceL ceE0 = 0 :=
    LinearMap.mem_ker.mp (ceL_ker_eq ▸ Submodule.mem_span_singleton_self _)
  simpa only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.inr_apply,
    add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ceEval0_apply, hLe0, add_zero,
    ceE0_apply, ↓reduceIte, one_smul, PiLp.proj_apply] using
    congrArg (fun T : lp2 →L[ℝ] lp2 ↦ T ceE0) (ceF_fderivX lam)

private lemma ceF_d12_e0 :
    fderiv ℝ (fun lam ↦ fderiv ℝ ceF (lam, 0) (0, ceE0)) 0
      (EuclideanSpace.single 0 1) = ceE0 := by
  rw [ceF_d12_eq, ContinuousLinearMap.fderiv]; simp [EuclideanSpace.single]

private lemma ceSmul_mem_bifurcationTransverseSet {c : ℝ} (hc : c ≠ 0) :
    c • ceE0 ∈ bifurcationTransverseSet ceF (0 : EuclideanSpace ℝ (Fin 1)) := by
  rw [mem_bifurcationTransverseSet_iff, ceF_fderivX_zero]
  have hd12 : ∀ j : Fin 1, fderiv ℝ (fun lam ↦ fderiv ℝ ceF (lam, 0) (0, c • ceE0)) 0
      (EuclideanSpace.single j 1) = c • ceE0 := fun j ↦ by
    obtain rfl : j = 0 := Subsingleton.elim j 0
    have hdiff : DifferentiableAt ℝ (fun lam ↦ fderiv ℝ ceF (lam, 0) (0, ceE0)) 0 :=
      ceF_d12_eq ▸ ContinuousLinearMap.differentiableAt _
    have hfun : (fun lam : EuclideanSpace ℝ (Fin 1) ↦ fderiv ℝ ceF (lam, 0) (0, c • ceE0)) =
        c • fun lam ↦ fderiv ℝ ceF (lam, 0) (0, ceE0) := funext fun lam ↦ by
      rw [show ((0 : EuclideanSpace ℝ (Fin 1)), c • ceE0) =
        c • ((0 : EuclideanSpace ℝ (Fin 1)), ceE0) by ext <;> simp, map_smul]; rfl
    rw [hfun, (hdiff.hasFDerivAt.const_smul c).fderiv, smul_apply, ceF_d12_e0]
  have hspan : (⨆ j : Fin 1, Submodule.span ℝ
      {fderiv ℝ (fun lam ↦ fderiv ℝ ceF (lam, 0) (0, c • ceE0)) 0
        (EuclideanSpace.single j 1)}) = ℝ ∙ ceE0 := by
    rw [iSup_unique, Fin.default_eq_zero, hd12 0, Submodule.span_singleton_smul_eq hc.isUnit]
  have hker : c • ceE0 ∈ (LinearMap.ker (ceL : lp2 →ₗ[ℝ] lp2) : Set lp2) := by
    rw [SetLike.mem_coe, ceL_ker_eq]; exact Submodule.smul_mem _ c
      (Submodule.mem_span_singleton_self _)
  refine ⟨hker, smul_ne_zero hc ceE0_ne_zero, ?_, iSupIndep_subsingleton _⟩
  rw [ceL_range_eq, hspan, isCompl_iff, Submodule.disjoint_def, codisjoint_iff, eq_top_iff]
  refine ⟨fun y hy0 hyS ↦ ?_, fun y _ ↦ ?_⟩
  · rcases Submodule.mem_span_singleton.mp hyS with ⟨a, rfl⟩
    have h0 := LinearMap.mem_ker.mp hy0
    simp only [ContinuousLinearMap.coe_coe, map_smul, ceEval0_apply, ceE0_apply, ↓reduceIte,
      smul_eq_mul, mul_one] at h0
    exact h0 ▸ zero_smul ℝ ceE0
  · rw [← show ceL y + (y 0 • ceE0) = y by
      ext k; simp only [lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
        ceE0_apply, ceL_apply]; split_ifs with hk <;> [subst hk; skip] <;> ring]
    exact Submodule.add_mem_sup (by simp [LinearMap.mem_ker])
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

/-- Compact set $K = \{e_0, -e_0\} \subseteq A_\star$ covering the unit sphere of $E_\star$. -/
def ceK : Set lp2 := {ceE0, -ceE0}

private lemma ceK_subset : ceK ⊆ bifurcationTransverseSet ceF (0 : EuclideanSpace ℝ (Fin 1)) := by
  rintro v (rfl | rfl)
  · simpa using ceSmul_mem_bifurcationTransverseSet one_ne_zero
  · simpa using ceSmul_mem_bifurcationTransverseSet (neg_ne_zero.mpr one_ne_zero)
private lemma ceK_compact : IsCompact ceK := isCompact_singleton.insert ceE0
private lemma ceK_nonempty : ceK.Nonempty := ⟨ceE0, Set.mem_insert _ _⟩

private lemma ceSphere_subset_ceK :
    {v ∈ (LinearMap.ker ((fderiv ℝ ceF ((0 : EuclideanSpace ℝ (Fin 1)), 0) ∘L
        ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 1)) lp2 : lp2 →L[ℝ] lp2) :
        lp2 →ₗ[ℝ] lp2) : Set lp2) | ‖v‖ = 1} ⊆ ceK := by
  rintro v ⟨hvE, hv1⟩
  rw [ceF_fderivX_zero, SetLike.mem_coe, ceL_ker_eq, Submodule.mem_span_singleton] at hvE
  rcases hvE with ⟨c, rfl⟩
  rw [norm_smul, ceE0_norm, mul_one, Real.norm_eq_abs, abs_eq zero_le_one] at hv1
  rcases hv1 with rfl | rfl
  · exact Set.mem_insert_iff.mpr (Or.inl (one_smul ℝ ceE0))
  · exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr (neg_one_smul ℝ ceE0)))

private def ceWSeq (m k : ℕ) : ℝ :=
  if k = 0 then (1 : ℝ) / (m + 1 : ℝ)
  else ((1 : ℝ) / (m + 1 : ℝ)) ^ 2 * ((1 : ℝ) / (2 * (m + 1 : ℝ))) ^ (k - 1)

private lemma ceW_ratio_sq_le (m : ℕ) : ((1 : ℝ) / (2 * (m + 1 : ℝ))) ^ 2 ≤ 1 / 4 := by
  have hm1 : (1 : ℝ) ≤ m + 1 := by exact_mod_cast Nat.succ_pos m
  have hle : (1 : ℝ) / (2 * (m + 1 : ℝ)) ≤ 1 / 2 :=
    div_le_div_of_nonneg_left zero_le_one zero_lt_two (by linarith)
  nlinarith [show (0 : ℝ) ≤ 1 / (2 * (m + 1 : ℝ)) by positivity]

private lemma ceW_memℓp (m : ℕ) : Memℓp (ceWSeq m) 2 := by
  have htail : Summable (fun k' : ℕ ↦ ‖ceWSeq m (k' + 1)‖ ^ (2 : ℝ)) := by
    rw [show (fun k' : ℕ ↦ ‖ceWSeq m (k' + 1)‖ ^ (2 : ℝ)) = fun k' : ℕ ↦
        (((1 : ℝ) / (m + 1 : ℝ)) ^ 4) * (((1 : ℝ) / (2 * (m + 1 : ℝ))) ^ 2) ^ k' from
      funext fun k' ↦ by
        simp only [ceWSeq, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
          Real.norm_eq_abs, Real.rpow_two, sq_abs]; ring]
    exact (summable_geometric_of_lt_one (by positivity)
      ((ceW_ratio_sq_le m).trans_lt (by norm_num))).mul_left _
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal), ← summable_nat_add_iff 1]
  simpa using htail

/-- Sequence of nontrivial zero solutions $w_m \in \ell^2(\mathbb{N}, \mathbb{R})$ satisfying
$f(0, w_m) = 0$, $w_m \neq 0$, and $w_m \to 0$. -/
def ceW (m : ℕ) : lp2 := ⟨ceWSeq m, ceW_memℓp m⟩

@[simp] private lemma ceW_zero (m : ℕ) : ceW m 0 = 1 / (m + 1 : ℝ) := by simp [ceW, ceWSeq]
@[simp] private lemma ceW_succ (m k' : ℕ) :
    ceW m (k' + 1) = ((1 : ℝ) / (m + 1 : ℝ)) ^ 2 * ((1 : ℝ) / (2 * (m + 1 : ℝ))) ^ k' := by
  simp [ceW, ceWSeq]

private lemma ceF_zero_ceW (m : ℕ) : ceF (0, ceW m) = 0 := by
  ext k; simp only [ceF, PiLp.zero_apply, zero_mul, zero_smul, zero_add, lp.coeFn_sub,
    Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.coeFn_zero, Pi.zero_apply]
  rcases k with _ | _ | k'
  · simp [ceW_zero]
  · simp [ceW_zero, ceW_succ]
  · have hk1 : k' + 2 ≠ 1 := by omega
    simp only [ceL_apply, Nat.succ_ne_zero, ↓reduceIte, ceW_succ, ceE1_apply, hk1,
      mul_zero, sub_zero, ceS_succ_succ, ceW_zero, one_div, mul_inv_rev]; rw [pow_succ]; ring

private lemma ceW_ne_zero (m : ℕ) : ceW m ≠ 0 := fun h ↦ by
  have := congrArg (fun x : lp2 ↦ x 0) h
  simp only [ceW_zero, lp.coeFn_zero, Pi.zero_apply, one_div, inv_eq_zero] at this
  linarith [show (0 : ℝ) < m + 1 by positivity]

private lemma ceW_norm_le (m : ℕ) : ‖ceW m‖ ≤ 2 / (m + 1 : ℝ) := by
  refine lp.norm_le_of_forall_sum_le (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
    (by positivity) fun s ↦ ?_
  have hsumm : Summable (fun i : ℕ ↦ ‖ceW m i‖ ^ (2 : ℝ)) := by
    simpa only [ENNReal.toReal_ofNat] using
      (lp.memℓp (ceW m)).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
  have hgeom : ∑' k' : ℕ, ‖ceW m (k' + 1)‖ ^ (2 : ℝ) =
      ((1 : ℝ) / (m + 1 : ℝ)) ^ 4 * (1 - ((1 : ℝ) / (2 * (m + 1 : ℝ))) ^ 2)⁻¹ := by
    rw [show (fun k' : ℕ ↦ ‖ceW m (k' + 1)‖ ^ (2 : ℝ)) = fun k' : ℕ ↦
        ((1 : ℝ) / (m + 1 : ℝ)) ^ 4 * (((1 : ℝ) / (2 * (m + 1 : ℝ))) ^ 2) ^ k' from
      funext fun k' ↦ by simp only [ceW_succ, Real.norm_eq_abs, Real.rpow_two, sq_abs]; ring,
      tsum_mul_left, tsum_geometric_of_lt_one (by positivity)
        ((ceW_ratio_sq_le m).trans_lt (by norm_num))]
  have hinv : (1 - ((1 : ℝ) / (2 * (m + 1 : ℝ))) ^ 2)⁻¹ ≤ 4 / 3 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith [ceW_ratio_sq_le m])]; linarith [ceW_ratio_sq_le m]
  have hpow4 : ((1 : ℝ) / (m + 1 : ℝ)) ^ 4 ≤ ((1 : ℝ) / (m + 1 : ℝ)) ^ 2 := by
    have : ((1 : ℝ) / (m + 1 : ℝ)) ^ 2 ≤ 1 := by
      have ha_le : (1 : ℝ) / (m + 1 : ℝ) ≤ 1 :=
        div_le_one_of_le₀ (by exact_mod_cast Nat.succ_pos m) (by positivity)
      nlinarith [show (0 : ℝ) ≤ 1 / (m + 1 : ℝ) by positivity]
    nlinarith [sq_nonneg ((1 : ℝ) / (m + 1 : ℝ))]
  have h1 := mul_le_mul hpow4 hinv (inv_nonneg.mpr (by linarith [ceW_ratio_sq_le m]))
    (by positivity)
  have hterm1 : ‖ceW m 0‖ ^ (2 : ℝ) = ((1 : ℝ) / (m + 1 : ℝ)) ^ 2 := by
    rw [Real.rpow_two, ceW_zero, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h2 : (2 / (m + 1 : ℝ)) ^ (2 : ENNReal).toReal = 4 * ((1 : ℝ) / (m + 1 : ℝ)) ^ 2 := by
    rw [ENNReal.toReal_ofNat, Real.rpow_two]; ring
  have hsle : ∑ i ∈ s, ‖ceW m i‖ ^ (2 : ENNReal).toReal ≤ ∑' i : ℕ, ‖ceW m i‖ ^ (2 : ℝ) := by
    simpa only [ENNReal.toReal_ofNat] using hsumm.sum_le_tsum s fun _ _ ↦ by positivity
  refine hsle.trans ?_
  rw [hsumm.tsum_eq_zero_add, hterm1, hgeom]; linarith [h1, h2, sq_nonneg ((1 : ℝ) / (m + 1 : ℝ))]

private lemma tendsto_ceW_zero : Tendsto ceW atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) ceW_norm_le ?_
  simpa only [mul_one_div, mul_zero] using
    tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat (a := (2 : ℝ))

private abbrev ceFamily (x : Option ℕ) : lp2 := Option.elim x ceE0 ceW

private lemma ceFamily_linearIndependent : LinearIndependent ℝ ceFamily := by
  rw [linearIndependent_iff']; intro s c hsum i hi
  let t : Finset ℕ := s.biUnion fun x ↦ match x with | none => ∅ | some m => {m}
  let c' : Option ℕ → ℝ := fun x ↦ if x ∈ s then c x else 0
  have hsub : s ⊆ insert none (t.image some) := by
    rintro (_ | m) hx; · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨m, Finset.mem_biUnion.mpr ⟨some m, hx, Finset.mem_singleton_self m⟩, rfl⟩)
  have hsplit : c' none • ceE0 + ∑ m ∈ t, c' (some m) • ceW m = 0 := by
    have hsum_ins : ∑ x ∈ insert none (t.image some), c' x • ceFamily x = 0 := by
      rw [← Finset.sum_subset hsub (fun x _ hxs ↦ by simp [c', hxs])]
      calc ∑ x ∈ s, c' x • ceFamily x = ∑ x ∈ s, c x • ceFamily x :=
            Finset.sum_congr rfl fun x hx ↦ by simp [c', hx]
        _ = 0 := hsum
    rw [Finset.sum_insert (by simp), Finset.sum_image (by simp)] at hsum_ins; simpa using hsum_ins
  let enum : Fin t.card ≃ t := t.equivFin.symm
  let r : Fin t.card → ℝ := fun j ↦ 1 / (2 * ((enum j : ℕ) + 1 : ℝ))
  let d : Fin t.card → ℝ := fun j ↦ c' (some (enum j : ℕ)) * (1 / ((enum j : ℕ) + 1 : ℝ)) ^ 2
  have hr_inj : Function.Injective r := fun j₁ j₂ hj ↦ by
    have hmul := inv_injective (by simpa [r, one_div] using hj :
      (2 * ((enum j₁ : ℕ) + 1 : ℝ))⁻¹ = (2 * ((enum j₂ : ℕ) + 1 : ℝ))⁻¹)
    exact enum.injective (Subtype.ext (by exact_mod_cast (by linarith :
      ((enum j₁ : ℕ) : ℝ) = ((enum j₂ : ℕ) : ℝ))))
  have hd_sum : ∀ k : Fin t.card, ∑ j : Fin t.card, d j * r j ^ (k : ℕ) = 0 := fun k ↦ by
    have heval := congrArg (fun x : lp2 ↦ x (k.1 + 1)) hsplit
    have hsum_t : ∑ m ∈ t, c' (some m) • ceW m =
        ∑ j : Fin t.card, c' (some (enum j : ℕ)) • ceW (enum j : ℕ) := by
      rw [← Finset.sum_coe_sort t (fun m ↦ c' (some m) • ceW m)]
      exact (Equiv.sum_comp enum fun m ↦ c' (some (m : ℕ)) • ceW (m : ℕ)).symm
    have heval_sum : (∑ j : Fin t.card, c' (some (enum j : ℕ)) • ceW (enum j : ℕ)) (k.1 + 1) =
        ∑ j : Fin t.card, (c' (some (enum j : ℕ)) • ceW (enum j : ℕ)) (k.1 + 1) :=
      map_sum (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 (k.1 + 1) : lp2 →+ ℝ) _ _
    rw [hsum_t] at heval
    simp only [lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, ceE0_apply,
      Nat.succ_ne_zero, ↓reduceIte, smul_eq_mul, mul_zero, zero_add, heval_sum, ceW_succ,
      lp.coeFn_zero, Pi.zero_apply] at heval
    simpa only [d, r, mul_assoc] using heval
  have hd0 : d = 0 := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hr_inj hd_sum
  have hc'_some : ∀ m ∈ t, c' (some m) = 0 := fun m hm ↦ by
    have hj := congrFun hd0 (enum.symm ⟨m, hm⟩)
    simp only [d, congrArg Subtype.val (enum.apply_symm_apply ⟨m, hm⟩), Pi.zero_apply] at hj
    exact (mul_eq_zero.mp hj).resolve_right (by positivity)
  have hc'_none : c' none = 0 := by
    rw [Finset.sum_eq_zero (fun m hm ↦ by simp [hc'_some m hm]), add_zero] at hsplit
    exact (smul_eq_zero.mp hsplit).resolve_right ceE0_ne_zero
  rcases i with _ | m
  · simpa [c', hi] using hc'_none
  · simpa [c', hi] using
      hc'_some m (Finset.mem_biUnion.mpr ⟨some m, hi, Finset.mem_singleton_self m⟩)

private lemma ceFamily_indep : LinearIndepOn ℝ id (Set.range ceFamily) :=
  (linearIndepOn_id_range_iff ceFamily_linearIndependent.injective).mpr ceFamily_linearIndependent

/-- Linear functional $\varphi : \ell^2 \to_{\mathbb{R}} \mathbb{R}$ constructed via
`Module.Basis.extend` satisfying $\varphi(e_0) = 1$ and $\varphi(w_m) = m + 1$. -/
def cePhi : lp2 →ₗ[ℝ] ℝ := by
  classical
  exact (Module.Basis.extend ceFamily_indep).constr ℝ fun idx ↦
    if (idx : lp2) = ceE0 then (1 : ℝ)
    else if h : ∃ m : ℕ, (idx : lp2) = ceW m then (h.choose + 1 : ℝ) else 0

private lemma cePhi_ceE0 : cePhi ceE0 = 1 := by
  classical
  have hmem : ceE0 ∈ ceFamily_indep.extend (Set.subset_univ _) :=
    ceFamily_indep.subset_extend (Set.subset_univ _) ⟨none, rfl⟩
  have hval : (Module.Basis.extend ceFamily_indep) ⟨ceE0, hmem⟩ = ceE0 := by
    simp
  rw [← hval]
  dsimp only [cePhi]
  rw [Module.Basis.constr_basis]
  simp

private lemma cePhi_ceW (m : ℕ) : cePhi (ceW m) = (m + 1 : ℝ) := by
  classical
  have hne : ceW m ≠ ceE0 := fun h ↦ by
    cases ceFamily_linearIndependent.injective (show ceFamily (some m) = ceFamily none from h)
  have hex : ∃ k : ℕ, ceW m = ceW k := ⟨m, rfl⟩
  have hcho : hex.choose = m := Option.some.inj (ceFamily_linearIndependent.injective
    (show ceFamily (some hex.choose) = ceFamily (some m) from hex.choose_spec.symm))
  have hmem : ceW m ∈ ceFamily_indep.extend (Set.subset_univ _) :=
    ceFamily_indep.subset_extend (Set.subset_univ _) ⟨some m, rfl⟩
  have hval : (Module.Basis.extend ceFamily_indep) ⟨ceW m, hmem⟩ = ceW m := by
    simp
  rw [← hval]
  dsimp only [cePhi]
  rw [Module.Basis.constr_basis,
    ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hne), dite_eq_left_of_eq_true (eq_true hex), hcho]

/-- The unclosed algebraic complement $Z = \ker \varphi \subset \ell^2(\mathbb{N}, \mathbb{R})$
of $E_\star = \mathbb{R} e_0$. -/
def ceZ : Submodule ℝ lp2 := LinearMap.ker cePhi

private lemma ceZ_isCompl :
    IsCompl (LinearMap.ker ((fderiv ℝ ceF ((0 : EuclideanSpace ℝ (Fin 1)), 0) ∘L
      ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 1)) lp2 : lp2 →L[ℝ] lp2) :
      lp2 →ₗ[ℝ] lp2)) ceZ := by
  rw [ceF_fderivX_zero, ceL_ker_eq, isCompl_iff, Submodule.disjoint_def, codisjoint_iff,
    eq_top_iff]
  refine ⟨fun x hxE hxZ ↦ ?_, fun x _ ↦ ?_⟩
  · rcases Submodule.mem_span_singleton.mp hxE with ⟨c, rfl⟩
    have h0 := LinearMap.mem_ker.mp hxZ
    rw [map_smul, cePhi_ceE0, smul_eq_mul, mul_one] at h0; subst h0; simp
  · rw [← show (cePhi x • ceE0) + (x - cePhi x • ceE0) = x by abel]
    refine Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)) ?_
    rw [ceZ, LinearMap.mem_ker, map_sub, map_smul, cePhi_ceE0, smul_eq_mul, mul_one, sub_self]

/-- On the explicit $\ell^2$ counterexample `(ceF, ceZ, ceK)`, the conclusion of the
unclosed-complement multiparameter bifurcation theorem fails. -/
theorem counterexample_not_conclusion :
    ¬ (∃ ε > (0 : ℝ), ∃ r > (0 : ℝ), ∃ Ω : Set (ℝ × lp2),
      IsOpen Ω ∧ Set.Icc (-ε) ε ×ˢ ceK ⊆ Ω ∧
      ∃ Λ : ℝ × lp2 → EuclideanSpace ℝ (Fin 1), ∃ W : ℝ × lp2 → lp2,
        ContDiffOn ℝ ∞ Λ Ω ∧ ContDiffOn ℝ ∞ W Ω ∧
        (∀ v ∈ ceK, Λ (0, v) = 0 ∧ W (0, v) = 0) ∧
        (∀ α ∈ Set.Icc (-ε) ε, ∀ v ∈ ceK,
          Λ (α, v) ∈ Metric.ball 0 r ∧ W (α, v) ∈ (ceZ : Set lp2) ∩ Metric.ball 0 r ∧
          ((0 : EuclideanSpace ℝ (Fin 1)) + Λ (α, v), α • (v + W (α, v))) ∈ Set.univ ∧
          ceF ((0 : EuclideanSpace ℝ (Fin 1)) + Λ (α, v), α • (v + W (α, v))) = 0) ∧
        (∀ α ∈ Set.Icc (-ε) ε, α ≠ 0 → ∀ v ∈ ceK,
          ∀ lam ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) r,
          ∀ z ∈ (ceZ : Set lp2) ∩ Metric.ball 0 r,
          ((0 : EuclideanSpace ℝ (Fin 1)) + lam, α • (v + z)) ∈ Set.univ →
          ceF ((0 : EuclideanSpace ℝ (Fin 1)) + lam, α • (v + z)) = 0 →
          lam = Λ (α, v) ∧ z = W (α, v)) ∧
        ({v ∈ (LinearMap.ker ((fderiv ℝ ceF ((0 : EuclideanSpace ℝ (Fin 1)), 0) ∘L
            ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 1)) lp2 : lp2 →L[ℝ] lp2) :
            lp2 →ₗ[ℝ] lp2) : Set lp2) | ‖v‖ = 1} ⊆ ceK →
          ∃ U₁, IsOpen U₁ ∧ ((0 : EuclideanSpace ℝ (Fin 1)), (0 : lp2)) ∈ U₁ ∧ U₁ ⊆ Set.univ ∧
            ∀ p ∈ U₁, ceF p = 0 ↔ p.2 = 0 ∨ ∃ α ∈ Set.Icc (-ε) ε, ∃ v ∈ ceK,
              p = ((0 : EuclideanSpace ℝ (Fin 1)) + Λ (α, v), α • (v + W (α, v))))) := by
  rintro ⟨ε, _, _, _, Ω, _, _, Λ, W, _, _, _, hpart1, _, hpart3⟩
  obtain ⟨U₁, hU₁_open, hU₁_mem, _, hU₁_iff⟩ := hpart3 ceSphere_subset_ceK
  have htend : Tendsto (fun m : ℕ ↦ ((0 : EuclideanSpace ℝ (Fin 1)), ceW m)) atTop
      (𝓝 ((0 : EuclideanSpace ℝ (Fin 1)), (0 : lp2))) := by
    rw [nhds_prod_eq]
    exact (tendsto_const_nhds (x := (0 : EuclideanSpace ℝ (Fin 1)))).prodMk tendsto_ceW_zero
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (htend.eventually (hU₁_open.mem_nhds hU₁_mem))
  let m : ℕ := max M₀ (Nat.ceil ε)
  rcases (hU₁_iff _ (hM₀ m (le_max_left _ _))).mp (ceF_zero_ceW m) with
    hzero | ⟨α, hα, v, hvK, hpeq⟩
  · exact ceW_ne_zero m hzero
  · have hweq : ceW m = α • (v + W (α, v)) := congrArg Prod.snd hpeq
    have hphiW : cePhi (W (α, v)) = 0 := LinearMap.mem_ker.mp (hpart1 α hα v hvK).2.1.1
    have hphiv : |cePhi v| = 1 := by rcases hvK with rfl | rfl <;> simp [cePhi_ceE0]
    have hphi_eq : (m + 1 : ℝ) = α * cePhi v := by
      rw [← cePhi_ceW m, hweq, map_smul, map_add, smul_eq_mul, hphiW, add_zero]
    have habs : (m + 1 : ℝ) = |α| := by
      rw [← abs_of_nonneg (by positivity : (0 : ℝ) ≤ m + 1), hphi_eq, abs_mul, hphiv, mul_one]
    have hceil : ε ≤ m := (Nat.le_ceil ε).trans (by exact_mod_cast le_max_right M₀ (Nat.ceil ε))
    linarith [abs_le.mpr hα]

/-- **Disproof of the unclosed-complement multiparameter bifurcation statement**: removing the
closedness hypothesis `IsClosed (Z : Set X)` from `multiparameterBifurcation` yields a false
universal statement even for smooth maps between separable real Hilbert spaces. -/
theorem multiparameterBifurcation_without_isClosed_false :
    ¬ (∀ {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
      {n : ℕ}, 0 < n → ∀ {U : Set (EuclideanSpace ℝ (Fin n) × X)}, IsOpen U →
      ∀ {f : EuclideanSpace ℝ (Fin n) × X → Y}, ContDiffOn ℝ ∞ f U →
      ∀ {lamStar : EuclideanSpace ℝ (Fin n)}, (lamStar, (0 : X)) ∈ U →
      (∀ lam, (lamStar + lam, (0 : X)) ∈ U → f (lamStar + lam, 0) = 0) →
      IsClosed (LinearMap.range ((fderiv ℝ f (lamStar, 0) ∘L
        ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) X : X →L[ℝ] Y) :
        X →ₗ[ℝ] Y) : Set Y) →
      Module.finrank ℝ (LinearMap.ker ((fderiv ℝ f (lamStar, 0) ∘L
        ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) X : X →L[ℝ] Y) :
        X →ₗ[ℝ] Y)) = n →
      Module.finrank ℝ (Y ⧸ LinearMap.range ((fderiv ℝ f (lamStar, 0) ∘L
        ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) X : X →L[ℝ] Y) :
        X →ₗ[ℝ] Y)) = n →
      (bifurcationTransverseSet f lamStar).Nonempty →
      ∀ {Z : Submodule ℝ X}, IsCompl (LinearMap.ker ((fderiv ℝ f (lamStar, 0) ∘L
        ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) X : X →L[ℝ] Y) : X →ₗ[ℝ] Y)) Z →
      ∀ {K : Set X}, K ⊆ bifurcationTransverseSet f lamStar → IsCompact K → K.Nonempty →
      ∃ ε > (0 : ℝ), ∃ r > (0 : ℝ), ∃ Ω : Set (ℝ × X),
        IsOpen Ω ∧ Set.Icc (-ε) ε ×ˢ K ⊆ Ω ∧
        ∃ Λ : ℝ × X → EuclideanSpace ℝ (Fin n), ∃ W : ℝ × X → X,
          ContDiffOn ℝ ∞ Λ Ω ∧ ContDiffOn ℝ ∞ W Ω ∧
          (∀ v ∈ K, Λ (0, v) = 0 ∧ W (0, v) = 0) ∧
          (∀ α ∈ Set.Icc (-ε) ε, ∀ v ∈ K,
            Λ (α, v) ∈ Metric.ball 0 r ∧ W (α, v) ∈ (Z : Set X) ∩ Metric.ball 0 r ∧
            (lamStar + Λ (α, v), α • (v + W (α, v))) ∈ U ∧
            f (lamStar + Λ (α, v), α • (v + W (α, v))) = 0) ∧
          (∀ α ∈ Set.Icc (-ε) ε, α ≠ 0 → ∀ v ∈ K,
            ∀ lam ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
            ∀ z ∈ (Z : Set X) ∩ Metric.ball 0 r,
            (lamStar + lam, α • (v + z)) ∈ U → f (lamStar + lam, α • (v + z)) = 0 →
            lam = Λ (α, v) ∧ z = W (α, v)) ∧
          ({v ∈ (LinearMap.ker ((fderiv ℝ f (lamStar, 0) ∘L
              ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) X : X →L[ℝ] Y) :
              X →ₗ[ℝ] Y) : Set X) | ‖v‖ = 1} ⊆ K →
            ∃ U₁, IsOpen U₁ ∧ (lamStar, (0 : X)) ∈ U₁ ∧ U₁ ⊆ U ∧
              ∀ p ∈ U₁, f p = 0 ↔ p.2 = 0 ∨ ∃ α ∈ Set.Icc (-ε) ε, ∃ v ∈ K,
                p = (lamStar + Λ (α, v), α • (v + W (α, v))))) := by
  intro H
  have hF_closed : IsClosed (LinearMap.range ((fderiv ℝ ceF ((0 : EuclideanSpace ℝ (Fin 1)), 0) ∘L
      ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 1)) lp2 : lp2 →L[ℝ] lp2) :
      lp2 →ₗ[ℝ] lp2) : Set lp2) := by
    rw [ceF_fderivX_zero, ceL_range_eq]; exact ceEval0.isClosed_ker
  have hE_dim : Module.finrank ℝ (LinearMap.ker ((fderiv ℝ ceF
      ((0 : EuclideanSpace ℝ (Fin 1)), 0) ∘L
      ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 1)) lp2 : lp2 →L[ℝ] lp2) :
      lp2 →ₗ[ℝ] lp2)) = 1 := by
    rw [ceF_fderivX_zero, ceL_ker_eq]; exact finrank_span_singleton ceE0_ne_zero
  have hF_codim : Module.finrank ℝ (lp2 ⧸ LinearMap.range ((fderiv ℝ ceF
      ((0 : EuclideanSpace ℝ (Fin 1)), 0) ∘L
      ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 1)) lp2 : lp2 →L[ℝ] lp2) :
      lp2 →ₗ[ℝ] lp2)) = 1 := by
    rw [ceF_fderivX_zero, ceL_range_eq]
    have hsurj : Function.Surjective (ceEval0 : lp2 →ₗ[ℝ] ℝ) := fun c ↦ ⟨c • ceE0, by simp⟩
    exact (LinearMap.quotKerEquivOfSurjective (ceEval0 : lp2 →ₗ[ℝ] ℝ) hsurj).finrank_eq.trans
      (Module.finrank_self ℝ)
  exact counterexample_not_conclusion (H (X := lp2) (Y := lp2) (n := 1) Nat.zero_lt_one
    isOpen_univ ceF_contDiff.contDiffOn (lamStar := 0) (Set.mem_univ _)
    (fun lam _ ↦ ceF_triv (0 + lam)) hF_closed hE_dim hF_codim
    ⟨ceE0, by simpa using ceSmul_mem_bifurcationTransverseSet one_ne_zero⟩
    ceZ_isCompl ceK_subset ceK_compact ceK_nonempty)

end Papers.arxiv_2407_03478

end
