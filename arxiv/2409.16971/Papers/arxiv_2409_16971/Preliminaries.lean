module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongcun Song, Zimeng Wang, Xiaoming Yuan,
   Hangrui Yue, "A Single-Loop Stochastic Proximal Quasi-Newton Method for Large-Scale Nonsmooth
   Convex Optimization", arXiv:2409.16971, https://arxiv.org/abs/2409.16971 (Journal of Machine
   Learning Research, 2026). Original paper copyright (c) 2026 the author(s), licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.WeightedNorm
public import PaperLib.Optimization.FirstOrder.StrongSmooth
public import PaperLib.Optimization.FirstOrder.VariableMetricProx
public import PaperLib.Optimization.NonlinearProgramming.SecondOrder
public import Mathlib.Analysis.Matrix.Order

import PaperLib.Analysis.Matrix.Loewner.Kantorovich
import PaperLib.Optimization.FirstOrder.ConvexGradient
import PaperLib.Optimization.FirstOrder.ProximalGradient
import PaperLib.Optimization.FirstOrder.LimitedMemoryBFGS
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Preliminaries and Bounded-Hessian Structural Foundations (arXiv:2409.16971)

Section 2 and Section 4.1 (Assumption 4.1) from Song, Wang, Yuan, and Yue, *A Single-Loop
Stochastic Proximal Quasi-Newton Method for Large-Scale Nonsmooth Convex Optimization*
(`arXiv:2409.16971v3`, bundled source `arxiv.tex`).

## Main declarations

* `Papers.arxiv_2409_16971.avgObj`, `avgGrad`, `subsampleObj`, `subsampleGrad`,
  `compositeObj`, `scaledProx`, `proxQuasiNewtonModel`,
  `isMinOn_proxQuasiNewtonModel_iff_eq_scaledProx`,
  `isMinOn_proxGradModel_iff_eq_proximalMap`, `scaledProx_one_eq_proximalMap`,
  `scaledProx_mem_subdifferential`, `apply_scaledProx_ne_top`, `apply_scaledProx_ne_bot`,
  `gradient_avgObj_eq`, `gradient_subsampleObj_eq`, `hessianMatrix_subsampleObj`,
  `weightedNorm_scaledProx_sub_sq_le_inner`, `weightedNorm_scaledProx_sub_le`,
  `norm_inv_toEuclideanLin_le_of_loewner`, `norm_scaledProx_sub_le_sqrt_of_loewner`,
  `norm_scaledProx_sub_le_of_loewner`, `bregman_ge_div_two_mul_norm_grad_sub_sq`,
  `neg_avgGrad_mem_subdifferential_of_isMinOn`, `avg_norm_grad_sub_sq_le`,
  `proximal_quasi_newton_descent`, `weightedNorm_sub_star_sq_le`, `neg_two_mul_inner_delta_le`,
  `HasBoundedSubsampleHessian`, `hasBoundedSubsampleHessian_iff_forall_comp`,
  `existsUnique_isMinOn_compositeObj`, `strongConvexOn_comp`,
  `hasLipschitzGrad_comp`, `strongConvexOn_avg`, `hasLipschitzGrad_avg`, `le_of_nontrivial`,
  `existsUnique_isMinOn_avg`, `curvature_bounds`, `dotProduct_mulVec_pos`.

## Source correspondence (`arxiv.tex`)

* Section 2, Eq. (2.4), Eq. (2.1), Lemma 2.1, Lemma 2.2: items up to
  `proximal_quasi_newton_descent`.
* Section 4.1 (Assumption 4.1, Theorem 4.4 Eq. (4.6)–Eq. (4.8)):
  `weightedNorm_sub_star_sq_le`, `neg_two_mul_inner_delta_le`, `HasBoundedSubsampleHessian`,
  `existsUnique_isMinOn_compositeObj`, and consequences.
-/

public section

noncomputable section

open Filter PaperLib.Optimization.FirstOrder Set Topology
open scoped Finset Gradient InnerProductSpace Matrix MatrixOrder NNReal RealInnerProductSpace

namespace Papers.arxiv_2409_16971

/-! ### 1. Finite-Sum, Subsampled, and Composite Objectives and Scaled Proximal Operator -/

section ObjectivesAndProx

variable {n : ℕ} {ι : Type*}

/-- Finite-sum average objective `f(x) = n⁻¹ * ∑ i : Fin n, f_comp i x`. -/
@[expose]
def avgObj (f_comp : Fin n → EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, f_comp i x
theorem avgObj_def (f_comp : Fin n → EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    avgObj f_comp x = (n : ℝ)⁻¹ * ∑ i : Fin n, f_comp i x := rfl

/-- Finite-sum average gradient `g(x) = n⁻¹ • ∑ i : Fin n, g_comp i x`. -/
@[expose]
def avgGrad (g_comp : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι := (n : ℝ)⁻¹ • ∑ i : Fin n, g_comp i x
theorem avgGrad_def (g_comp : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ ι) : avgGrad g_comp x = (n : ℝ)⁻¹ • ∑ i : Fin n, g_comp i x := rfl

/-- Subsampled empirical objective `f_S(x) = (#S)⁻¹ * ∑ i ∈ S, f_comp i x`. -/
@[expose]
def subsampleObj (f_comp : Fin n → EuclideanSpace ℝ ι → ℝ) (S : Finset (Fin n))
    (x : EuclideanSpace ℝ ι) : ℝ := (#S : ℝ)⁻¹ * ∑ i ∈ S, f_comp i x
theorem subsampleObj_def (f_comp : Fin n → EuclideanSpace ℝ ι → ℝ) (S : Finset (Fin n))
    (x : EuclideanSpace ℝ ι) : subsampleObj f_comp S x = (#S : ℝ)⁻¹ * ∑ i ∈ S, f_comp i x := rfl
@[simp, grind =] theorem subsampleObj_singleton (f_comp : Fin n → EuclideanSpace ℝ ι → ℝ)
    (i : Fin n) (x : EuclideanSpace ℝ ι) : subsampleObj f_comp {i} x = f_comp i x := by
  simp [subsampleObj_def]
@[simp, grind =] theorem subsampleObj_univ (f_comp : Fin n → EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) : subsampleObj f_comp Finset.univ x = avgObj f_comp x := by
  simp [subsampleObj_def, avgObj_def]

/-- Subsampled empirical gradient `g_S(x) = (#S)⁻¹ • ∑ i ∈ S, g_comp i x`. -/
@[expose]
def subsampleGrad (g_comp : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (S : Finset (Fin n)) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (#S : ℝ)⁻¹ • ∑ i ∈ S, g_comp i x
theorem subsampleGrad_def (g_comp : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (S : Finset (Fin n)) (x : EuclideanSpace ℝ ι) :
    subsampleGrad g_comp S x = (#S : ℝ)⁻¹ • ∑ i ∈ S, g_comp i x := rfl
@[simp, grind =] theorem subsampleGrad_singleton
    (g_comp : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (i : Fin n)
    (x : EuclideanSpace ℝ ι) : subsampleGrad g_comp {i} x = g_comp i x := by
  simp [subsampleGrad_def]
@[simp, grind =] theorem subsampleGrad_univ
    (g_comp : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) :
    subsampleGrad g_comp Finset.univ x = avgGrad g_comp x := by
  simp [subsampleGrad_def, avgGrad_def]

/-- Extended-real composite objective `F(x) = (f x : EReal) + h x`. -/
@[expose]
def compositeObj (f : EuclideanSpace ℝ ι → ℝ) (h : EuclideanSpace ℝ ι → EReal)
    (x : EuclideanSpace ℝ ι) : EReal := (f x : EReal) + h x
theorem compositeObj_def (f : EuclideanSpace ℝ ι → ℝ) (h : EuclideanSpace ℝ ι → EReal)
    (x : EuclideanSpace ℝ ι) : compositeObj f h x = (f x : EReal) + h x := rfl
@[simp, grind =] theorem compositeObj_eq_bot_iff {f : EuclideanSpace ℝ ι → ℝ}
    {h : EuclideanSpace ℝ ι → EReal} {x : EuclideanSpace ℝ ι} :
    compositeObj f h x = ⊥ ↔ h x = ⊥ := by
  rw [compositeObj_def, EReal.add_eq_bot_iff]; simp [EReal.coe_ne_bot]
@[simp, grind =] theorem compositeObj_eq_top_iff {f : EuclideanSpace ℝ ι → ℝ}
    {h : EuclideanSpace ℝ ι → EReal} {x : EuclideanSpace ℝ ι} :
    compositeObj f h x = ⊤ ↔ h x = ⊤ := by
  rw [compositeObj_def]; refine ⟨fun htop ↦ ?_, fun hx ↦ by rw [hx, EReal.coe_add_top]⟩
  rcases eq_or_ne (h x) ⊤ with hx | hx; · exact hx
  rcases eq_or_ne (h x) ⊥ with hb | hb
  · rw [hb, EReal.add_bot] at htop; exact absurd htop (by simp)
  · rw [← EReal.coe_toReal hx hb, ← EReal.coe_add] at htop; exact absurd htop (EReal.coe_ne_top _)

/-- Real representative `(compositeObj f h x).toReal = f x + (h x).toReal` on `h x ≠ ⊥, ⊤`. -/
theorem compositeObj_toReal {f : EuclideanSpace ℝ ι → ℝ} {h : EuclideanSpace ℝ ι → EReal}
    {x : EuclideanSpace ℝ ι} (hbot : h x ≠ ⊥) (htop : h x ≠ ⊤) :
    (compositeObj f h x).toReal = f x + (h x).toReal := by
  conv_lhs => rw [compositeObj_def, ← EReal.coe_toReal htop hbot, ← EReal.coe_add, EReal.toReal_coe]

end ObjectivesAndProx

section ScaledProxDefs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma inner_toEuclideanLin_eq_dotProduct' (M : Matrix ι ι ℝ)
    (x y : EuclideanSpace ℝ ι) :
    ⟪x, M.toEuclideanLin y⟫_ℝ = x.ofLp ⬝ᵥ (M *ᵥ y.ofLp) := by
  simp only [PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, RCLike.inner_apply,
    conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

omit [Fintype ι] in
private lemma isHermitian_smul_one' (c : ℝ) : (c • (1 : Matrix ι ι ℝ)).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (by simp [Matrix.IsSymm])

private lemma inner_toEuclideanLin_comm' {M : Matrix ι ι ℝ} (hM : M.IsHermitian)
    (x y : EuclideanSpace ℝ ι) :
    ⟪x, M.toEuclideanLin y⟫_ℝ = ⟪M.toEuclideanLin x, y⟫_ℝ := by
  rw [inner_toEuclideanLin_eq_dotProduct', real_inner_comm, inner_toEuclideanLin_eq_dotProduct',
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM.isSymm.eq, dotProduct_comm]

private lemma weightedNorm_smul_sq' {c : ℝ} (hc : 0 ≤ c) {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    (x : EuclideanSpace ℝ ι) :
    Matrix.weightedNorm (c • M) x ^ 2 = c * Matrix.weightedNorm M x ^ 2 := by
  rw [Matrix.weightedNorm_sq_of_posSemidef (hM.smul hc),
    Matrix.weightedNorm_sq_of_posSemidef hM, map_smul, LinearMap.smul_apply,
    real_inner_smul_right]

private lemma weightedNorm_sub_sq' {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    (a b : EuclideanSpace ℝ ι) :
    Matrix.weightedNorm M (a - b) ^ 2 =
      Matrix.weightedNorm M a ^ 2 - 2 * ⟪M.toEuclideanLin a, b⟫_ℝ +
        Matrix.weightedNorm M b ^ 2 := by
  rw [Matrix.weightedNorm_sq_of_posSemidef hM, Matrix.weightedNorm_sq_of_posSemidef hM,
    Matrix.weightedNorm_sq_of_posSemidef hM, map_sub, inner_sub_left, inner_sub_right,
    inner_sub_right, inner_toEuclideanLin_comm' hM.isHermitian a b,
    real_inner_comm b (M.toEuclideanLin a)]
  ring

private lemma le_iff_forall_inner_toEuclideanLin_le' {M N : Matrix ι ι ℝ} (hM : M.IsHermitian)
    (hN : N.IsHermitian) :
    M ≤ N ↔ ∀ x : EuclideanSpace ℝ ι, ⟪x, M.toEuclideanLin x⟫_ℝ ≤ ⟪x, N.toEuclideanLin x⟫_ℝ := by
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, hnn⟩ x ↦ ?_, fun h ↦ ⟨hN.sub hM, fun v ↦ ?_⟩⟩
  · have hq := hnn x.ofLp
    simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] at hq
    rwa [inner_toEuclideanLin_eq_dotProduct', inner_toEuclideanLin_eq_dotProduct']
  · have hq := h (WithLp.toLp 2 v)
    rw [inner_toEuclideanLin_eq_dotProduct', inner_toEuclideanLin_eq_dotProduct',
      WithLp.ofLp_toLp] at hq
    simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg]
    exact hq

private lemma smul_one_le_iff_weightedNorm_sq' {c : ℝ} {M : Matrix ι ι ℝ} (hM : M.PosSemidef) :
    c • (1 : Matrix ι ι ℝ) ≤ M ↔
      ∀ x : EuclideanSpace ℝ ι, c * ‖x‖ ^ 2 ≤ Matrix.weightedNorm M x ^ 2 := by
  rw [le_iff_forall_inner_toEuclideanLin_le' (isHermitian_smul_one' c) hM.isHermitian]
  refine forall_congr' fun x ↦ ?_
  rw [Matrix.weightedNorm_sq_of_posSemidef hM, map_smul, LinearMap.smul_apply,
    real_inner_smul_right, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply,
    real_inner_self_eq_norm_sq]

private lemma le_smul_one_iff_weightedNorm_sq' {c : ℝ} {M : Matrix ι ι ℝ} (hM : M.PosSemidef) :
    M ≤ c • (1 : Matrix ι ι ℝ) ↔
      ∀ x : EuclideanSpace ℝ ι, Matrix.weightedNorm M x ^ 2 ≤ c * ‖x‖ ^ 2 := by
  rw [le_iff_forall_inner_toEuclideanLin_le' hM.isHermitian (isHermitian_smul_one' c)]
  refine forall_congr' fun x ↦ ?_
  rw [Matrix.weightedNorm_sq_of_posSemidef hM, map_smul, LinearMap.smul_apply,
    real_inner_smul_right, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply,
    real_inner_self_eq_norm_sq]

/-- The `B`-scaled proximal operator `prox_{η, h}^B(x) = argmin_z { h(z) + (2η)⁻¹ ‖z - x‖_B^2 }`,
implemented via `TauCeti.variableMetricProx (η⁻¹ • B) h x`. -/
@[expose]
def scaledProx (B : Matrix ι ι ℝ) (η : ℝ) (h : EuclideanSpace ℝ ι → EReal)
    (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι := TauCeti.variableMetricProx (η⁻¹ • B) h x

theorem scaledProx_def (B : Matrix ι ι ℝ) (η : ℝ) (h : EuclideanSpace ℝ ι → EReal)
    (x : EuclideanSpace ℝ ι) : scaledProx B η h x = TauCeti.variableMetricProx (η⁻¹ • B) h x := rfl

private lemma variableMetricProxSet_smul_one_eq_moreauYosidaResolvent
    (h : EuclideanSpace ℝ ι → EReal) {η : ℝ} (hη : 0 < η) (x : EuclideanSpace ℝ ι) :
    TauCeti.variableMetricProxSet (η⁻¹ • (1 : Matrix ι ι ℝ)) h x =
      TauCeti.moreauYosidaResolvent h η.toNNReal x := by
  ext z; rw [TauCeti.mem_variableMetricProxSet_iff,
    TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
  refine forall_congr' fun w ↦ ?_
  have hpen (u : EuclideanSpace ℝ ι) :
      ((edist x u ^ 2 / (2 * (η.toNNReal : NNReal)) : ENNReal) : EReal) =
        (((1 / 2 : ℝ) *
          Matrix.weightedNorm (η⁻¹ • (1 : Matrix ι ι ℝ)) (u - x) ^ 2 : ℝ) : EReal) := by
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div (Real.toNNReal_pos.2 hη), dist_eq_norm,
      norm_sub_rev, Real.coe_toNNReal η hη.le, weightedNorm_smul_sq'
        (inv_nonneg.2 hη.le) Matrix.PosDef.one.posSemidef, Matrix.weightedNorm_one]
    congr 1; ring
  simp only [TauCeti.variableMetricProxObj_def, hpen]

/-- Identity-metric reduction: for `0 < η` and proper `h` with convex real epigraph,
`scaledProx 1 η h` agrees with `TauCeti.proximalMap h η.toNNReal`. -/
theorem scaledProx_one_eq_proximalMap {h : EuclideanSpace ℝ ι → EReal}
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | h p.1 ≤ p.2})
    {η : ℝ} (hη : 0 < η) (x : EuclideanSpace ℝ ι) :
    scaledProx (1 : Matrix ι ι ℝ) η h x = TauCeti.proximalMap h η.toNNReal x := by
  by_cases hne : (TauCeti.moreauYosidaResolvent h η.toNNReal x).Nonempty
  · have hmem₁ : scaledProx (1 : Matrix ι ι ℝ) η h x ∈
        TauCeti.moreauYosidaResolvent h η.toNNReal x := by
      rw [← variableMetricProxSet_smul_one_eq_moreauYosidaResolvent h hη x, scaledProx_def]
      exact TauCeti.variableMetricProx_mem_of_nonempty
        (by rwa [variableMetricProxSet_smul_one_eq_moreauYosidaResolvent h hη x])
    exact TauCeti.subsingleton_moreauYosidaResolvent hh_prop hh_conv (Real.toNNReal_pos.2 hη) x
      hmem₁ (TauCeti.proximalMap_mem_of_nonempty hne)
  · have hne' : ¬ (TauCeti.variableMetricProxSet (η⁻¹ • (1 : Matrix ι ι ℝ)) h x).Nonempty := by
      rwa [variableMetricProxSet_smul_one_eq_moreauYosidaResolvent h hη x]
    rw [scaledProx_def, TauCeti.variableMetricProx_def, TauCeti.proximalMap_def]
    simp only [hne', hne, ↓reduceDIte]

/-- Subdifferential characterization of `scaledProx`: for `B.PosDef`, `0 < η`, and proper l.s.c.
`h` with convex epigraph, `(η⁻¹ • B).toEuclideanLin (x - scaledProx B η h x)` lies in
`TauCeti.subdifferential (innerₗ _) h (scaledProx B η h x)`. -/
theorem scaledProx_mem_subdifferential {B : Matrix ι ι ℝ} (hB : B.PosDef) {η : ℝ} (hη : 0 < η)
    {h : EuclideanSpace ℝ ι → EReal} (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) (x : EuclideanSpace ℝ ι) :
    (η⁻¹ • B).toEuclideanLin (x - scaledProx B η h x) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) h (scaledProx B η h x) := by
  rw [scaledProx_def]; exact TauCeti.toEuclideanLin_sub_variableMetricProx_mem_subdifferential
    (hB.smul (inv_pos.2 hη)) hh_prop hh_conv hh_lsc x

/-- Under `B.PosDef`, `0 < η`, and proper convex l.s.c. hypotheses on `h`, `h (scaledProx B η h x)`
never takes the value `⊤`. -/
theorem apply_scaledProx_ne_top {B : Matrix ι ι ℝ} (hB : B.PosDef) {η : ℝ} (hη : 0 < η)
    {h : EuclideanSpace ℝ ι → EReal} (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) (x : EuclideanSpace ℝ ι) : h (scaledProx B η h x) ≠ ⊤ :=
  TauCeti.ne_top_of_mem_subdifferential (innerₗ (EuclideanSpace ℝ ι))
    (scaledProx_mem_subdifferential hB hη hh_prop hh_conv hh_lsc x)

/-- For any proper functional `h`, `h (scaledProx B η h x)` never takes the value `⊥`. -/
theorem apply_scaledProx_ne_bot (B : Matrix ι ι ℝ) (η : ℝ)
    {h : EuclideanSpace ℝ ι → EReal} (hh_prop : TauCeti.IsProper h) (x : EuclideanSpace ℝ ι) :
    h (scaledProx B η h x) ≠ ⊥ := hh_prop.ne_bot _

/-- The proximal quasi-Newton subproblem objective (Eq. (3.1))
`x ↦ ⟪v, x - x_k⟫ + (1 / (2 η)) ‖x - x_k‖_B² + h(x)`. -/
@[expose]
def proxQuasiNewtonModel (B : Matrix ι ι ℝ) (η : ℝ) (v x_k : EuclideanSpace ℝ ι)
    (h : EuclideanSpace ℝ ι → EReal) (x : EuclideanSpace ℝ ι) : EReal :=
  ((⟪v, x - x_k⟫_ℝ + (1 / (2 * η)) * Matrix.weightedNorm B (x - x_k) ^ 2 : ℝ) : EReal) + h x

theorem proxQuasiNewtonModel_def (B : Matrix ι ι ℝ) (η : ℝ) (v x_k : EuclideanSpace ℝ ι)
    (h : EuclideanSpace ℝ ι → EReal) (x : EuclideanSpace ℝ ι) :
    proxQuasiNewtonModel B η v x_k h x =
      ((⟪v, x - x_k⟫_ℝ + (1 / (2 * η)) * Matrix.weightedNorm B (x - x_k) ^ 2 : ℝ) : EReal) +
        h x := rfl

/-- Exact equivalence in Eq. (3.1): for `B.PosDef`, `0 < η`, and proper convex l.s.c.
`h`, `z` globally minimizes `proxQuasiNewtonModel B η v x_k h` iff
`z = scaledProx B η h (x_k - η • B⁻¹ v)`. -/
theorem isMinOn_proxQuasiNewtonModel_iff_eq_scaledProx {B : Matrix ι ι ℝ} (hB : B.PosDef)
    {η : ℝ} (hη : 0 < η) {h : EuclideanSpace ℝ ι → EReal} (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) (v x_k z : EuclideanSpace ℝ ι) :
    IsMinOn (proxQuasiNewtonModel B η v x_k h) Set.univ z ↔
      z = scaledProx B η h (x_k - η • B⁻¹.toEuclideanLin v) := by
  set u := x_k - η • B⁻¹.toEuclideanLin v
  set c : ℝ := (η / 2) * ⟪v, B⁻¹.toEuclideanLin v⟫_ℝ
  have hM : (η⁻¹ • B).PosDef := hB.smul (inv_pos.2 hη)
  have hBBinv : B.toEuclideanLin (B⁻¹.toEuclideanLin v) = v := by
    rw [← Matrix.mul_toEuclideanLin_apply,
      Matrix.mul_nonsing_inv B ((Matrix.isUnit_iff_isUnit_det B).mp hB.isUnit)]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
  have hobj (w : EuclideanSpace ℝ ι) :
      TauCeti.variableMetricProxObj (η⁻¹ • B) h u w =
        proxQuasiNewtonModel B η v x_k h w + (c : EReal) := by
    have hreal : (1 / 2 : ℝ) * Matrix.weightedNorm (η⁻¹ • B) (w - u) ^ 2 =
        ⟪v, w - x_k⟫_ℝ + (1 / (2 * η)) * Matrix.weightedNorm B (w - x_k) ^ 2 + c := by
      rw [weightedNorm_smul_sq' (inv_pos.2 hη).le hB.posSemidef,
        show w - u = (w - x_k) + η • B⁻¹.toEuclideanLin v by dsimp only [u]; abel,
        Matrix.weightedNorm_sq_of_posSemidef hB.posSemidef, map_add, map_smul, hBBinv,
        inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, ← Matrix.weightedNorm_sq_of_posSemidef hB.posSemidef (w - x_k),
        inner_toEuclideanLin_comm' hB.isHermitian (B⁻¹.toEuclideanLin v) (w - x_k), hBBinv,
        real_inner_smul_left, real_inner_smul_right, real_inner_comm (w - x_k) v,
        real_inner_comm v (B⁻¹.toEuclideanLin v)]
      dsimp only [c]
      field_simp [hη.ne']
      ring
    rw [TauCeti.variableMetricProxObj_def, proxQuasiNewtonModel_def, hreal, EReal.coe_add,
      ← add_assoc, add_comm (h w)]
  have hmem_iff : z = scaledProx B η h u ↔ z ∈ TauCeti.variableMetricProxSet (η⁻¹ • B) h u := by
    rw [scaledProx_def]
    exact ⟨fun hz ↦ hz ▸ TauCeti.variableMetricProx_mem_variableMetricProxSet hM hh_prop hh_conv
      hh_lsc u, TauCeti.eq_variableMetricProx_of_mem_variableMetricProxSet hM hh_prop hh_conv
      hh_lsc⟩
  rw [hmem_iff, TauCeti.mem_variableMetricProxSet_iff, isMinOn_univ_iff]
  refine forall_congr' fun w ↦ ?_
  rw [hobj z, hobj w]
  refine ⟨fun hle ↦ add_le_add hle le_rfl, fun hle ↦ ?_⟩
  have hsub : proxQuasiNewtonModel B η v x_k h z + (c : EReal) + ((-c : ℝ) : EReal) ≤
      proxQuasiNewtonModel B η v x_k h w + (c : EReal) + ((-c : ℝ) : EReal) :=
    add_le_add hle le_rfl
  have hcancel (t : EReal) : t + (c : EReal) + ((-c : ℝ) : EReal) = t := by
    rw [add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero]
  rwa [hcancel, hcancel] at hsub

/-- Identity-metric specialization (`B = 1`) recovering Eq. (1.2) = Eq. (1.3):
`z` globally minimizes `proxQuasiNewtonModel 1 η v x_k h` iff
`z = TauCeti.proximalMap h η.toNNReal (x_k - η • v)`. -/
theorem isMinOn_proxGradModel_iff_eq_proximalMap {η : ℝ} (hη : 0 < η)
    {h : EuclideanSpace ℝ ι → EReal} (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) (v x_k z : EuclideanSpace ℝ ι) :
    IsMinOn (proxQuasiNewtonModel (1 : Matrix ι ι ℝ) η v x_k h) Set.univ z ↔
      z = TauCeti.proximalMap h η.toNNReal (x_k - η • v) := by
  rw [isMinOn_proxQuasiNewtonModel_iff_eq_scaledProx Matrix.PosDef.one hη hh_prop hh_conv hh_lsc,
    scaledProx_one_eq_proximalMap hh_prop hh_conv hη]
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]

end ScaledProxDefs

/-! ### 2. Nonexpansiveness of `scaledProx` and Loewner Matrix Bounds -/

section Nonexpansiveness

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma inner_toEuclideanLin_le_weightedNorm_mul {B : Matrix ι ι ℝ} (hB : B.PosDef)
    (a b : EuclideanSpace ℝ ι) :
    ⟪a, B.toEuclideanLin b⟫_ℝ ≤ Matrix.weightedNorm B a * Matrix.weightedNorm B b := by
  by_cases hb : Matrix.weightedNorm B b = 0
  · rw [(Matrix.weightedNorm_eq_zero_iff_of_posDef hB).1 hb, map_zero, inner_zero_right,
      Matrix.weightedNorm_zero, mul_zero]
  · have hb_pos : 0 < Matrix.weightedNorm B b ^ 2 :=
      sq_pos_of_pos (lt_of_le_of_ne (Matrix.weightedNorm_nonneg B b) (Ne.symm hb))
    let t : ℝ := ⟪a, B.toEuclideanLin b⟫_ℝ / Matrix.weightedNorm B b ^ 2
    have hnn := sq_nonneg (Matrix.weightedNorm B (a - t • b))
    rw [weightedNorm_sub_sq' hB.posSemidef, Matrix.weightedNorm_smul,
      mul_pow, sq_abs, real_inner_smul_right,
      ← inner_toEuclideanLin_comm' hB.isHermitian] at hnn
    have hmul := (mul_le_mul_of_nonneg_left hnn hb_pos.le).trans_eq' (mul_zero _)
    rw [show Matrix.weightedNorm B b ^ 2 * (Matrix.weightedNorm B a ^ 2 -
        2 * (t * ⟪a, B.toEuclideanLin b⟫_ℝ) + t ^ 2 * Matrix.weightedNorm B b ^ 2) =
        Matrix.weightedNorm B a ^ 2 * Matrix.weightedNorm B b ^ 2 -
          ⟪a, B.toEuclideanLin b⟫_ℝ ^ 2 by dsimp only [t]; field_simp [hb_pos.ne']; ring] at hmul
    exact (Real.le_sqrt_of_sq_le (by
      linarith [show (Matrix.weightedNorm B a * Matrix.weightedNorm B b) ^ 2 =
        Matrix.weightedNorm B a ^ 2 * Matrix.weightedNorm B b ^ 2 by ring])).trans_eq
      (Real.sqrt_sq (mul_nonneg (Matrix.weightedNorm_nonneg _ _) (Matrix.weightedNorm_nonneg _ _)))

/-- Firm nonexpansiveness of `scaledProx` in the `B`-inner product. -/
theorem weightedNorm_scaledProx_sub_sq_le_inner {B : Matrix ι ι ℝ} (hB : B.PosDef)
    {η : ℝ} (hη : 0 < η) {h : EuclideanSpace ℝ ι → EReal} (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) (x y : EuclideanSpace ℝ ι) :
    Matrix.weightedNorm B (scaledProx B η h x - scaledProx B η h y) ^ 2 ≤
      ⟪scaledProx B η h x - scaledProx B η h y, B.toEuclideanLin (x - y)⟫_ℝ := by
  set px := scaledProx B η h x; set py := scaledProx B η h y
  have hmono := TauCeti.apply_le_apply_of_mem_subdifferential (innerₗ (EuclideanSpace ℝ ι))
    (scaledProx_mem_subdifferential hB hη hh_prop hh_conv hh_lsc y)
    (scaledProx_mem_subdifferential hB hη hh_prop hh_conv hh_lsc x)
  simp only [innerₗ_apply_apply, map_smul, LinearMap.smul_apply, smul_eq_mul] at hmono
  have hsub := sub_nonneg.2 hmono; rw [← mul_sub] at hsub
  have hle := nonneg_of_mul_nonneg_right hsub (inv_pos.2 hη)
  rw [← inner_sub_right, ← map_sub, show (x - px) - (y - py) = (x - y) - (px - py) by abel,
    map_sub, inner_sub_right, ← Matrix.weightedNorm_sq_of_posSemidef hB.posSemidef (px - py)]
    at hle
  linarith

/-- Nonexpansiveness of `scaledProx` in the `B`-norm. -/
theorem weightedNorm_scaledProx_sub_le {B : Matrix ι ι ℝ} (hB : B.PosDef) {η : ℝ} (hη : 0 < η)
    {h : EuclideanSpace ℝ ι → EReal} (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) (x y : EuclideanSpace ℝ ι) :
    Matrix.weightedNorm B (scaledProx B η h x - scaledProx B η h y) ≤
      Matrix.weightedNorm B (x - y) := by
  set px := scaledProx B η h x; set py := scaledProx B η h y
  have hcs := (weightedNorm_scaledProx_sub_sq_le_inner hB hη hh_prop hh_conv hh_lsc x y).trans
    (inner_toEuclideanLin_le_weightedNorm_mul hB (px - py) (x - y))
  by_cases h0 : Matrix.weightedNorm B (px - py) = 0
  · rw [h0]; exact Matrix.weightedNorm_nonneg B (x - y)
  · exact le_of_mul_le_mul_left (by simpa only [sq] using hcs)
      (lt_of_le_of_ne (Matrix.weightedNorm_nonneg B (px - py)) (Ne.symm h0))

/-- Operator-norm bound for `B⁻¹`: if `0 < m₁` and `m₁ • 1 ≤ B`, then
`‖B⁻¹.toEuclideanLin v‖ ≤ m₁⁻¹ * ‖v‖`. -/
theorem norm_inv_toEuclideanLin_le_of_loewner {m₁ : ℝ} {B : Matrix ι ι ℝ} (hm₁ : 0 < m₁)
    (hm₁B : m₁ • (1 : Matrix ι ι ℝ) ≤ B) (v : EuclideanSpace ℝ ι) :
    ‖B⁻¹.toEuclideanLin v‖ ≤ m₁⁻¹ * ‖v‖ := by
  have hB := Matrix.posDef_of_smul_one_le hm₁ hm₁B
  set w := B⁻¹.toEuclideanLin v
  have hBw : B.toEuclideanLin w = v := by
    rw [← Matrix.mul_toEuclideanLin_apply,
      Matrix.mul_nonsing_inv B ((Matrix.isUnit_iff_isUnit_det B).mp hB.isUnit)]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
  have hlo := (smul_one_le_iff_weightedNorm_sq' hB.posSemidef).1 hm₁B w
  rw [Matrix.weightedNorm_sq_of_posSemidef hB.posSemidef, hBw] at hlo
  have hcs := hlo.trans (real_inner_le_norm w v)
  by_cases hw : ‖w‖ = 0
  · rw [hw]; positivity
  · have hmul := le_of_mul_le_mul_right
      (by simpa only [sq, ← mul_assoc, mul_comm ‖w‖ ‖v‖] using hcs)
      (lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw))
    exact (le_inv_mul_iff₀ hm₁).2 (by linarith)

omit [Fintype ι] in
private lemma le_of_smul_one_le_of_le_smul_one [Finite ι] [Nonempty ι] {m₁ m₂ : ℝ}
    {B : Matrix ι ι ℝ} (hB : B.PosSemidef) (hm₁B : m₁ • (1 : Matrix ι ι ℝ) ≤ B)
    (hBm₂ : B ≤ m₂ • (1 : Matrix ι ι ℝ)) : m₁ ≤ m₂ := by
  have := Fintype.ofFinite ι; obtain ⟨i₀⟩ := ‹Nonempty ι›
  let e : EuclideanSpace ℝ ι := EuclideanSpace.single i₀ (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
  have h1 := (smul_one_le_iff_weightedNorm_sq' hB).1 hm₁B e
  have h2 := (le_smul_one_iff_weightedNorm_sq' hB).1 hBm₂ e
  rw [he, one_pow, mul_one] at h1 h2; exact h1.trans h2

/-- Euclidean Lipschitz bound for `scaledProx` with square-root condition number:
under `0 < m₁`, `m₁ • 1 ≤ B`, and `B ≤ m₂ • 1`,
`‖scaledProx B η h x - scaledProx B η h y‖ ≤ Real.sqrt (m₂ / m₁) * ‖x - y‖`. -/
theorem norm_scaledProx_sub_le_sqrt_of_loewner {m₁ m₂ η : ℝ} {B : Matrix ι ι ℝ} (hm₁ : 0 < m₁)
    (hm₁B : m₁ • (1 : Matrix ι ι ℝ) ≤ B) (hBm₂ : B ≤ m₂ • (1 : Matrix ι ι ℝ))
    (hη : 0 < η) {h : EuclideanSpace ℝ ι → EReal} (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) (x y : EuclideanSpace ℝ ι) :
    ‖scaledProx B η h x - scaledProx B η h y‖ ≤ Real.sqrt (m₂ / m₁) * ‖x - y‖ := by
  by_cases hne : Nonempty ι
  · have hB := Matrix.posDef_of_smul_one_le hm₁ hm₁B
    have hm₁₂ := le_of_smul_one_le_of_le_smul_one hB.posSemidef hm₁B hBm₂
    have hsq := pow_le_pow_left₀ (Matrix.weightedNorm_nonneg _ _)
      (weightedNorm_scaledProx_sub_le hB hη hh_prop hh_conv hh_lsc x y) 2
    have hlo := (smul_one_le_iff_weightedNorm_sq' hB.posSemidef).1 hm₁B
      (scaledProx B η h x - scaledProx B η h y)
    have hhi := (le_smul_one_iff_weightedNorm_sq' hB.posSemidef).1 hBm₂ (x - y)
    have hsqrt_le := Real.le_sqrt_of_sq_le (show ‖scaledProx B η h x - scaledProx B η h y‖ ^ 2 ≤
        (m₂ / m₁) * ‖x - y‖ ^ 2 by rw [div_mul_eq_mul_div, le_div_iff₀' hm₁]; linarith)
    rwa [Real.sqrt_mul (div_nonneg (hm₁.le.trans hm₁₂) hm₁.le),
      Real.sqrt_sq (norm_nonneg _)] at hsqrt_le
  · have : IsEmpty ι := not_nonempty_iff.1 hne
    rw [Subsingleton.elim x y, Subsingleton.elim (scaledProx B η h y) (scaledProx B η h y)]; simp

/-- Euclidean Lipschitz bound for `scaledProx` with condition number `m₂ / m₁`:
under `0 < m₁`, `m₁ • 1 ≤ B`, and `B ≤ m₂ • 1`,
`‖scaledProx B η h x - scaledProx B η h y‖ ≤ (m₂ / m₁) * ‖x - y‖`. -/
theorem norm_scaledProx_sub_le_of_loewner {m₁ m₂ η : ℝ} {B : Matrix ι ι ℝ} (hm₁ : 0 < m₁)
    (hm₁B : m₁ • (1 : Matrix ι ι ℝ) ≤ B) (hBm₂ : B ≤ m₂ • (1 : Matrix ι ι ℝ))
    (hη : 0 < η) {h : EuclideanSpace ℝ ι → EReal} (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) (x y : EuclideanSpace ℝ ι) :
    ‖scaledProx B η h x - scaledProx B η h y‖ ≤ (m₂ / m₁) * ‖x - y‖ := by
  by_cases hne : Nonempty ι
  · have hB := Matrix.posDef_of_smul_one_le hm₁ hm₁B
    have hratio := (one_le_div hm₁).2 (le_of_smul_one_le_of_le_smul_one hB.posSemidef hm₁B hBm₂)
    have hsqrt : Real.sqrt (m₂ / m₁) ≤ m₂ / m₁ := (Real.sqrt_le_iff).2 ⟨by positivity, by nlinarith⟩
    exact (norm_scaledProx_sub_le_sqrt_of_loewner hm₁ hm₁B hBm₂ hη hh_prop hh_conv hh_lsc x y).trans
      (mul_le_mul_of_nonneg_right hsqrt (norm_nonneg _))
  · have : IsEmpty ι := not_nonempty_iff.1 hne
    rw [Subsingleton.elim x y, Subsingleton.elim (scaledProx B η h y) (scaledProx B η h y)]; simp

end Nonexpansiveness

/-! ### 3. Co-Coercivity (`eq: cvx-L`) and Lemma 2.1 (`lem: pre_bv`) -/

section CocoercivityAndLemma21

/-- Bregman cocoercivity lower bound: if `0 < L`, `f` is convex on `Set.univ`, and
`TauCeti.HasLipschitzGrad L f g`, then
`1 / (2 * L) * ‖g y - g x‖ ^ 2 ≤ f y - f x - ⟪g x, y - x⟫_ℝ`. -/
theorem bregman_ge_div_two_mul_norm_grad_sub_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L : ℝ} {f : E → ℝ} {g : E → E} (hL : 0 < L)
    (hf : ConvexOn ℝ Set.univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g) (x y : E) :
    1 / (2 * L) * ‖g y - g x‖ ^ 2 ≤ f y - f x - ⟪g x, y - x⟫_ℝ :=
  TauCeti.div_two_mul_norm_grad_sub_sq_le_bregman hL hf hsmooth.hasFDerivAt
    hsmooth.apply_le_add_inner_add_div_norm_sq x y

private lemma toDual_eq_innerSL_euclid {ι : Type*} [Fintype ι] (v : EuclideanSpace ℝ ι) :
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) v = innerSL ℝ v := by ext w; simp

private lemma convexOn_avgObj {n : ℕ} {ι : Type*}
    {f_comp : Fin n → EuclideanSpace ℝ ι → ℝ} (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f_comp i)) :
    ConvexOn ℝ Set.univ (avgObj f_comp) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩; simp only [avgObj_def, smul_eq_mul]
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n)))
    fun i _ ↦ (hf_conv i).2 (mem_univ x) (mem_univ y) ha hb hab
  simp only [smul_eq_mul] at hsum
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  linarith [mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 (Nat.cast_nonneg n))]

private lemma hasFDerivAt_avgObj {n : ℕ} {ι : Type*} [Fintype ι]
    {f_comp : Fin n → EuclideanSpace ℝ ι → ℝ}
    {g_comp : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hf_deriv : ∀ i x, HasFDerivAt (f_comp i) (innerSL ℝ (g_comp i x)) x)
    (x : EuclideanSpace ℝ ι) : HasFDerivAt (avgObj f_comp) (innerSL ℝ (avgGrad g_comp x)) x := by
  have hsum : HasFDerivAt (fun z ↦ ∑ i ∈ (Finset.univ : Finset (Fin n)), f_comp i z)
      (∑ i ∈ (Finset.univ : Finset (Fin n)), innerSL ℝ (g_comp i x)) x :=
    HasFDerivAt.fun_sum fun i _ ↦ hf_deriv i x
  refine (hsum.const_smul (n : ℝ)⁻¹).congr_fderiv ?_
  ext v; simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply, innerSL_apply_apply,
    avgGrad_def, real_inner_smul_left, smul_eq_mul]; rw [sum_inner]

/-- Fréchet gradient of `avgObj f_comp` equals `avgGrad` of the component gradients when each
component is differentiable at `x`. -/
theorem gradient_avgObj_eq {n : ℕ} {ι : Type*} [Fintype ι]
    {f_comp : Fin n → EuclideanSpace ℝ ι → ℝ}
    (hf_diff : ∀ i x, DifferentiableAt ℝ (f_comp i) x) (x : EuclideanSpace ℝ ι) :
    gradient (avgObj f_comp) x = avgGrad (fun i z ↦ gradient (f_comp i) z) x := by
  have hd := hasFDerivAt_avgObj (g_comp := fun i z ↦ gradient (f_comp i) z) (fun i z ↦ by
    simpa only [toDual_eq_innerSL_euclid] using (hf_diff i z).hasGradientAt.hasFDerivAt) x
  exact (hasGradientAt_iff_hasFDerivAt.2 (by rwa [toDual_eq_innerSL_euclid])).gradient

/-- Fréchet gradient of `subsampleObj f_comp S` equals `subsampleGrad` of the component gradients
when each component in `S` is differentiable at `x`. -/
theorem gradient_subsampleObj_eq {n : ℕ} {ι : Type*} [Fintype ι]
    {f_comp : Fin n → EuclideanSpace ℝ ι → ℝ} (S : Finset (Fin n)) {x : EuclideanSpace ℝ ι}
    (hf_diff : ∀ i ∈ S, DifferentiableAt ℝ (f_comp i) x) :
    gradient (subsampleObj f_comp S) x =
      subsampleGrad (fun i z ↦ gradient (f_comp i) z) S x := by
  have hsum : HasFDerivAt (fun z ↦ ∑ i ∈ S, f_comp i z)
      (∑ i ∈ S, innerSL ℝ (gradient (f_comp i) x)) x :=
    HasFDerivAt.fun_sum fun i hi ↦ by
      simpa only [toDual_eq_innerSL_euclid] using (hf_diff i hi).hasGradientAt.hasFDerivAt
  have hd : HasFDerivAt (subsampleObj f_comp S)
      (innerSL ℝ (subsampleGrad (fun i z ↦ gradient (f_comp i) z) S x)) x := by
    refine (hsum.const_smul (#S : ℝ)⁻¹).congr_fderiv ?_
    ext v
    simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply, innerSL_apply_apply,
      subsampleGrad_def, real_inner_smul_left, smul_eq_mul]
    rw [sum_inner]
  exact (hasGradientAt_iff_hasFDerivAt.2 (by rwa [toDual_eq_innerSL_euclid])).gradient

/-- First-order optimality at a global minimizer `xStar` of `compositeObj (avgObj f_comp) h`:
`-(avgGrad g_comp xStar) ∈ TauCeti.subdifferential (innerₗ _) h xStar`. -/
theorem neg_avgGrad_mem_subdifferential_of_isMinOn {n : ℕ} {ι : Type*} [Fintype ι]
    {L : ℝ} {f_comp : Fin n → EuclideanSpace ℝ ι → ℝ}
    {g_comp : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f_comp i))
    (hf_smooth : ∀ i, TauCeti.HasLipschitzGrad L (f_comp i) (g_comp i))
    {h : EuclideanSpace ℝ ι → EReal} (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | h p.1 ≤ p.2})
    {xStar : EuclideanSpace ℝ ι}
    (hmin : IsMinOn (compositeObj (avgObj f_comp) h) Set.univ xStar) :
    -(avgGrad g_comp xStar) ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) h xStar := by
  refine (TauCeti.neg_mem_subdifferential_iff_forall_erealCompositeObj_le hh_prop hh_conv
    (convexOn_avgObj hf_conv)
    (hasFDerivAt_avgObj fun i z ↦ (hf_smooth i).hasFDerivAt z) xStar).2 fun z ↦ ?_
  change compositeObj (avgObj f_comp) h xStar ≤ compositeObj (avgObj f_comp) h z
  exact hmin (mem_univ z)

/-- Component-gradient variance bound at a global minimizer `xStar` of
`compositeObj (avgObj f_comp) h` when every component is convex and `L`-smooth. -/
theorem avg_norm_grad_sub_sq_le {n : ℕ} [NeZero n] {ι : Type*} [Fintype ι]
    {L : ℝ} (hL : 0 < L) {f_comp : Fin n → EuclideanSpace ℝ ι → ℝ}
    {g_comp : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f_comp i))
    (hf_smooth : ∀ i, TauCeti.HasLipschitzGrad L (f_comp i) (g_comp i))
    {h : EuclideanSpace ℝ ι → EReal} (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | h p.1 ≤ p.2})
    {xStar : EuclideanSpace ℝ ι}
    (hmin : IsMinOn (compositeObj (avgObj f_comp) h) Set.univ xStar)
    {x : EuclideanSpace ℝ ι} (hx : h x ≠ ⊤) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g_comp i x - g_comp i xStar‖ ^ 2 ≤
      2 * L * ((compositeObj (avgObj f_comp) h x).toReal -
        (compositeObj (avgObj f_comp) h xStar).toReal) := by
  have hsub := neg_avgGrad_mem_subdifferential_of_isMinOn hf_conv hf_smooth hh_prop hh_conv hmin
  have hh_ineq := TauCeti.toReal_add_le_toReal_of_mem_subdifferential
    (innerₗ (EuclideanSpace ℝ ι)) hsub hx
  rw [innerₗ_apply_apply, inner_neg_right, real_inner_comm] at hh_ineq
  have havg : 1 / (2 * L) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖g_comp i x - g_comp i xStar‖ ^ 2) ≤
      avgObj f_comp x - avgObj f_comp xStar - ⟪avgGrad g_comp xStar, x - xStar⟫_ℝ := by
    have hmul := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n)))
      fun i _ ↦ bregman_ge_div_two_mul_norm_grad_sub_sq hL (hf_conv i) (hf_smooth i) xStar x)
      (inv_nonneg.2 (Nat.cast_pos.2 (NeZero.pos n)).le)
    simp only [← Finset.mul_sum, Finset.sum_sub_distrib, avgObj_def, avgGrad_def,
      real_inner_smul_left] at hmul ⊢; rw [sum_inner]; nlinarith
  have htoReal_x := compositeObj_toReal (f := avgObj f_comp) (hh_prop.ne_bot x) hx
  have htoReal_star := compositeObj_toReal (f := avgObj f_comp) (hh_prop.ne_bot xStar)
    (TauCeti.ne_top_of_mem_subdifferential (innerₗ (EuclideanSpace ℝ ι)) hsub)
  have h2L : 0 < 2 * L := by positivity
  simpa only [← mul_assoc, mul_one_div_cancel h2L.ne', one_mul] using
    mul_le_mul_of_nonneg_left (by linarith :
      1 / (2 * L) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖g_comp i x - g_comp i xStar‖ ^ 2) ≤
        (compositeObj (avgObj f_comp) h x).toReal -
          (compositeObj (avgObj f_comp) h xStar).toReal) h2L.le

end CocoercivityAndLemma21

/-! ### 4. Key Proximal Quasi-Newton Lemma (`lem: key lem`) and Lyapunov Bounds -/

section KeyLemmaAndLyapunov

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Fundamental descent inequality for a variable-metric proximal quasi-Newton step
`xPlus := scaledProx B η h (x - η • B⁻¹ v)` with composite gradient mapping
`g := η⁻¹ • (x - xPlus)` and gradient error `Δ := v - grad_f x`. -/
theorem proximal_quasi_newton_descent
    {f : EuclideanSpace ℝ ι → ℝ} {grad_f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {μ L η : ℝ} {B : Matrix ι ι ℝ} {h : EuclideanSpace ℝ ι → EReal}
    (hf_sc : StrongConvexOn Set.univ μ f) (hf_sm : TauCeti.HasLipschitzGrad L f grad_f)
    (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) (hη : 0 < η) (hB : B.PosDef)
    (x v y : EuclideanSpace ℝ ι) (hy : h y ≠ ⊤) :
    let xPlus := scaledProx B η h (x - η • B⁻¹.toEuclideanLin v)
    let g := η⁻¹ • (x - xPlus)
    let Δ := v - grad_f x
    (compositeObj f h xPlus).toReal + ⟪g, B.toEuclideanLin (y - x)⟫_ℝ + ⟪Δ, xPlus - y⟫_ℝ +
        η * Matrix.weightedNorm B g ^ 2 - (L * η ^ 2 / 2) * ‖g‖ ^ 2 +
        (μ / 2) * ‖y - x‖ ^ 2 ≤ (compositeObj f h y).toReal := by
  dsimp only
  set xPlus := scaledProx B η h (x - η • B⁻¹.toEuclideanLin v)
  set g := η⁻¹ • (x - xPlus); set Δ := v - grad_f x
  have hBBinv : B.toEuclideanLin (B⁻¹.toEuclideanLin v) = v := by
    rw [← Matrix.mul_toEuclideanLin_apply,
      Matrix.mul_nonsing_inv B ((Matrix.isUnit_iff_isUnit_det B).mp hB.isUnit)]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
  have hξ_raw := scaledProx_mem_subdifferential hB hη hh_prop hh_conv hh_lsc
    (x - η • B⁻¹.toEuclideanLin v)
  rw [show (η⁻¹ • B).toEuclideanLin (x - η • B⁻¹.toEuclideanLin v - xPlus) =
      B.toEuclideanLin g - v by
    have hA : η⁻¹ • B.toEuclideanLin (x - xPlus) = B.toEuclideanLin g := by rw [← map_smul]
    have hC : η⁻¹ • B.toEuclideanLin (η • B⁻¹.toEuclideanLin v) = v := by
      rw [map_smul, smul_smul, inv_mul_cancel₀ hη.ne', one_smul, hBBinv]
    rw [show x - η • B⁻¹.toEuclideanLin v - xPlus = (x - xPlus) - η • B⁻¹.toEuclideanLin v by abel,
      map_smul, LinearMap.smul_apply, map_sub, smul_sub, hA, hC]] at hξ_raw
  have hh_ineq := TauCeti.toReal_add_le_toReal_of_mem_subdifferential
    (innerₗ (EuclideanSpace ℝ ι)) hξ_raw hy
  change (h xPlus).toReal + innerₗ (EuclideanSpace ℝ ι) (y - xPlus) (B.toEuclideanLin g - v) ≤
    (h y).toReal at hh_ineq
  rw [innerₗ_apply_apply, real_inner_comm] at hh_ineq
  have hf_sc_ineq := hf_sc.add_inner_add_half_le_of_hasFDerivAt (hf_sm.hasFDerivAt x) y
  have hf_sm_ineq := hf_sm.apply_le_add_inner_add_div_norm_sq x xPlus
  have hL_term : L / 2 * ‖xPlus - x‖ ^ 2 = (L * η ^ 2 / 2) * ‖g‖ ^ 2 := by
    rw [show xPlus - x = -(η • g) by simp only [g, smul_inv_smul₀ hη.ne', neg_sub],
      norm_neg, norm_smul, Real.norm_of_nonneg hη.le, mul_pow]; ring
  have hgrad_split : ⟪grad_f x, y - x⟫_ℝ - ⟪grad_f x, xPlus - x⟫_ℝ = ⟪grad_f x, y - xPlus⟫_ℝ := by
    rw [← inner_sub_right, show (y - x) - (xPlus - x) = y - xPlus by abel]
  have hsub_split : ⟪B.toEuclideanLin g - v, y - xPlus⟫_ℝ + ⟪grad_f x, y - xPlus⟫_ℝ =
      ⟪B.toEuclideanLin g, y - x⟫_ℝ + ⟪B.toEuclideanLin g, x - xPlus⟫_ℝ + ⟪Δ, xPlus - y⟫_ℝ := by
    have h1 : ⟪B.toEuclideanLin g - v, y - xPlus⟫_ℝ + ⟪grad_f x, y - xPlus⟫_ℝ =
        ⟪B.toEuclideanLin g, y - xPlus⟫_ℝ + ⟪Δ, xPlus - y⟫_ℝ := by
      rw [inner_sub_left, show xPlus - y = -(y - xPlus) by abel, inner_neg_right,
        show Δ = v - grad_f x from rfl, inner_sub_left]; ring
    rw [h1, show y - xPlus = (y - x) + (x - xPlus) by abel, inner_add_right]
  have hBcomm := (inner_toEuclideanLin_comm' hB.isHermitian g (y - x)).symm
  have hBg : ⟪B.toEuclideanLin g, x - xPlus⟫_ℝ = η * Matrix.weightedNorm B g ^ 2 := by
    rw [show x - xPlus = η • g from (smul_inv_smul₀ hη.ne' (x - xPlus)).symm,
      real_inner_smul_right, real_inner_comm, Matrix.weightedNorm_sq_of_posSemidef hB.posSemidef]
  have htoReal_xPlus := compositeObj_toReal (f := f) (hh_prop.ne_bot xPlus)
    (TauCeti.ne_top_of_mem_subdifferential (innerₗ (EuclideanSpace ℝ ι)) hξ_raw)
  have htoReal_y := compositeObj_toReal (f := f) (hh_prop.ne_bot y) hy
  linarith

/-- Deterministic one-step Lyapunov inequality under Loewner bounds `m₁ • 1 ≤ B ≤ m₂ • 1` and
stepsize `η ≤ m₁ / L`. -/
theorem weightedNorm_sub_star_sq_le
    {f : EuclideanSpace ℝ ι → ℝ} {grad_f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {μ L m₁ m₂ η : ℝ} {B : Matrix ι ι ℝ} {h : EuclideanSpace ℝ ι → EReal}
    (hμ : 0 ≤ μ) (hL : 0 < L)
    (hf_sc : StrongConvexOn Set.univ μ f) (hf_sm : TauCeti.HasLipschitzGrad L f grad_f)
    (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h)
    (hm₁ : 0 < m₁) (hm₁B : m₁ • (1 : Matrix ι ι ℝ) ≤ B) (hBm₂ : B ≤ m₂ • (1 : Matrix ι ι ℝ))
    (hη : 0 < η) (hηL : η ≤ m₁ / L) (x v xStar : EuclideanSpace ℝ ι) (hxStar : h xStar ≠ ⊤) :
    let xPlus := scaledProx B η h (x - η • B⁻¹.toEuclideanLin v)
    let Δ := v - grad_f x
    Matrix.weightedNorm B (xPlus - xStar) ^ 2 ≤
      (1 - μ * η / m₂) * Matrix.weightedNorm B (x - xStar) ^ 2 +
        2 * η * ((compositeObj f h xStar).toReal - (compositeObj f h xPlus).toReal) -
        2 * η * ⟪Δ, xPlus - xStar⟫_ℝ := by
  dsimp only
  by_cases hne : Nonempty ι
  · have hB := Matrix.posDef_of_smul_one_le hm₁ hm₁B
    have hm₂ := hm₁.trans_le (le_of_smul_one_le_of_le_smul_one hB.posSemidef hm₁B hBm₂)
    set xPlus := scaledProx B η h (x - η • B⁻¹.toEuclideanLin v)
    set g := η⁻¹ • (x - xPlus); set Δ := v - grad_f x
    have hdesc := proximal_quasi_newton_descent hf_sc hf_sm hh_prop hh_conv hh_lsc hη hB
      x v xStar hxStar
    change (compositeObj f h xPlus).toReal + ⟪g, B.toEuclideanLin (xStar - x)⟫_ℝ +
        ⟪Δ, xPlus - xStar⟫_ℝ + η * Matrix.weightedNorm B g ^ 2 -
        (L * η ^ 2 / 2) * ‖g‖ ^ 2 + (μ / 2) * ‖xStar - x‖ ^ 2 ≤
      (compositeObj f h xStar).toReal at hdesc
    have hexp : Matrix.weightedNorm B (xPlus - xStar) ^ 2 = Matrix.weightedNorm B (x - xStar) ^ 2 +
        2 * η * ⟪g, B.toEuclideanLin (xStar - x)⟫_ℝ + η ^ 2 * Matrix.weightedNorm B g ^ 2 := by
      rw [show xPlus - xStar = (x - xStar) - η • g by
          rw [← (smul_inv_smul₀ hη.ne' (x - xPlus)).symm]; abel,
        weightedNorm_sub_sq' hB.posSemidef, Matrix.weightedNorm_smul,
        abs_of_pos hη, mul_pow, real_inner_smul_right, show ⟪B.toEuclideanLin (x - xStar), g⟫_ℝ =
          -⟪g, B.toEuclideanLin (xStar - x)⟫_ℝ by
          rw [real_inner_comm, show x - xStar = -(xStar - x) by abel, map_neg, inner_neg_right]]
      ring
    have hmul := mul_le_mul_of_nonneg_left hdesc (by positivity : (0 : ℝ) ≤ 2 * η)
    have hterm_g : L * η ^ 3 * ‖g‖ ^ 2 ≤ η ^ 2 * Matrix.weightedNorm B g ^ 2 := by
      have hlo_g := (smul_one_le_iff_weightedNorm_sq' hB.posSemidef).1 hm₁B g
      nlinarith [mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right
        (by linarith [(le_div_iff₀ hL).1 hηL] : L * η ≤ m₁) (sq_nonneg ‖g‖)).trans hlo_g)
        (sq_nonneg η)]
    have hterm_x :
        μ * η / m₂ * Matrix.weightedNorm B (x - xStar) ^ 2 ≤ μ * η * ‖xStar - x‖ ^ 2 := by
      have hhi := (le_smul_one_iff_weightedNorm_sq' hB.posSemidef).1
        hBm₂ (x - xStar)
      rw [norm_sub_rev xStar x]
      have hmul' := mul_le_mul_of_nonneg_left ((div_le_iff₀ hm₂).2 (by linarith :
        Matrix.weightedNorm B (x - xStar) ^ 2 ≤ ‖x - xStar‖ ^ 2 * m₂)) (mul_nonneg hμ hη.le)
      linarith [show μ * η * (Matrix.weightedNorm B (x - xStar) ^ 2 / m₂) =
        μ * η / m₂ * Matrix.weightedNorm B (x - xStar) ^ 2 by ring]
    rw [hexp]; linarith
  · have : IsEmpty ι := not_nonempty_iff.1 hne
    rw [Subsingleton.elim (scaledProx B η h (x - η • B⁻¹.toEuclideanLin v)) xStar,
      Subsingleton.elim x xStar, Subsingleton.elim v (grad_f xStar)]; simp

/-- Deterministic gradient-error split bound: for
`xBar := scaledProx B η h (x - η • B⁻¹.toEuclideanLin (grad_f x))` and `Δ := v - grad_f x`,
`(-2 : ℝ) * η * ⟪Δ, xPlus - xStar⟫_ℝ ≤ (2 * Real.sqrt m₂ / (m₁ * Real.sqrt m₁)) * η ^ 2 * ‖Δ‖ ^ 2 -
2 * η * ⟪Δ, xBar - xStar⟫_ℝ`. -/
theorem neg_two_mul_inner_delta_le {grad_f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {m₁ m₂ η : ℝ} {B : Matrix ι ι ℝ} {h : EuclideanSpace ℝ ι → EReal}
    (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h)
    (hm₁ : 0 < m₁) (hm₁B : m₁ • (1 : Matrix ι ι ℝ) ≤ B) (hBm₂ : B ≤ m₂ • (1 : Matrix ι ι ℝ))
    (hη : 0 < η) (x v xStar : EuclideanSpace ℝ ι) :
    let xPlus := scaledProx B η h (x - η • B⁻¹.toEuclideanLin v)
    let xBar := scaledProx B η h (x - η • B⁻¹.toEuclideanLin (grad_f x))
    let Δ := v - grad_f x
    (-2 : ℝ) * η * ⟪Δ, xPlus - xStar⟫_ℝ ≤
      (2 * Real.sqrt m₂ / (m₁ * Real.sqrt m₁)) * η ^ 2 * ‖Δ‖ ^ 2 -
        2 * η * ⟪Δ, xBar - xStar⟫_ℝ := by
  dsimp only
  by_cases hne : Nonempty ι
  · have hB := Matrix.posDef_of_smul_one_le hm₁ hm₁B
    set xPlus := scaledProx B η h (x - η • B⁻¹.toEuclideanLin v)
    set xBar := scaledProx B η h (x - η • B⁻¹.toEuclideanLin (grad_f x))
    set Δ := v - grad_f x
    have hsplit : ⟪Δ, xPlus - xStar⟫_ℝ = ⟪Δ, xPlus - xBar⟫_ℝ + ⟪Δ, xBar - xStar⟫_ℝ := by
      rw [← inner_add_right, show (xPlus - xBar) + (xBar - xStar) = xPlus - xStar by abel]
    have hprox := norm_scaledProx_sub_le_sqrt_of_loewner hm₁ hm₁B hBm₂ hη hh_prop hh_conv hh_lsc
      (x - η • B⁻¹.toEuclideanLin v) (x - η • B⁻¹.toEuclideanLin (grad_f x))
    rw [show (x - η • B⁻¹.toEuclideanLin v) - (x - η • B⁻¹.toEuclideanLin (grad_f x)) =
      -(η • B⁻¹.toEuclideanLin Δ) by simp only [Δ, map_sub, smul_sub]; abel,
      norm_neg, norm_smul, Real.norm_of_nonneg hη.le] at hprox
    have hm₂_nn : 0 ≤ m₂ :=
      hm₁.le.trans (le_of_smul_one_le_of_le_smul_one hB.posSemidef hm₁B hBm₂)
    have hsqrt_div : Real.sqrt (m₂ / m₁) * m₁⁻¹ = Real.sqrt m₂ / (m₁ * Real.sqrt m₁) := by
      rw [Real.sqrt_div hm₂_nn]
      field_simp [hm₁.ne', (Real.sqrt_pos.2 hm₁).ne']
    have hx_bound : ‖xPlus - xBar‖ ≤ (Real.sqrt m₂ / (m₁ * Real.sqrt m₁)) * η * ‖Δ‖ := by
      calc ‖xPlus - xBar‖
          ≤ Real.sqrt (m₂ / m₁) * (η * ‖B⁻¹.toEuclideanLin Δ‖) := hprox
        _ ≤ Real.sqrt (m₂ / m₁) * (η * (m₁⁻¹ * ‖Δ‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (norm_inv_toEuclideanLin_le_of_loewner hm₁ hm₁B Δ) hη.le) (Real.sqrt_nonneg _)
        _ = (Real.sqrt m₂ / (m₁ * Real.sqrt m₁)) * η * ‖Δ‖ := by
            rw [← hsqrt_div]; ring
    have h2η := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left hx_bound (norm_nonneg _)).trans_eq (by ring))) :
      -⟪Δ, xPlus - xBar⟫_ℝ ≤ (Real.sqrt m₂ / (m₁ * Real.sqrt m₁)) * η * ‖Δ‖ ^ 2)
      (by positivity : (0 : ℝ) ≤ 2 * η)
    rw [hsplit]; linarith [show 2 * η * ((Real.sqrt m₂ / (m₁ * Real.sqrt m₁)) * η * ‖Δ‖ ^ 2) =
      (2 * Real.sqrt m₂ / (m₁ * Real.sqrt m₁)) * η ^ 2 * ‖Δ‖ ^ 2 by ring]
  · have : IsEmpty ι := not_nonempty_iff.1 hne; rw [Subsingleton.elim v (grad_f x)]; simp

end KeyLemmaAndLyapunov

/-! ### 5. Assumption 4.1 (`ass: fh`) and Its Structural Consequences -/

section Assumption41

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Uniform subsampled Hessian bounds: each component `f_comp i` is twice continuously
differentiable on `EuclideanSpace ℝ ι`, and every nonempty subsampled Hessian satisfies uniform
Loewner bounds `μ • 1 ≤ ∇² f_S(x) ≤ L • 1` with `0 < μ` and `0 < L`. -/
@[expose]
def HasBoundedSubsampleHessian (f_comp : Fin n → EuclideanSpace ℝ ι → ℝ) (μ L : ℝ) : Prop :=
  0 < μ ∧ 0 < L ∧ (∀ i, ContDiff ℝ 2 (f_comp i)) ∧
    ∀ (S : Finset (Fin n)), S.Nonempty → ∀ x,
      (μ • (1 : Matrix ι ι ℝ)) ≤ Optimization.hessianMatrix (subsampleObj f_comp S) x ∧
      Optimization.hessianMatrix (subsampleObj f_comp S) x ≤ (L • (1 : Matrix ι ι ℝ))

theorem hasBoundedSubsampleHessian_def (f_comp : Fin n → EuclideanSpace ℝ ι → ℝ) (μ L : ℝ) :
    HasBoundedSubsampleHessian f_comp μ L =
      (0 < μ ∧ 0 < L ∧ (∀ i, ContDiff ℝ 2 (f_comp i)) ∧
        ∀ (S : Finset (Fin n)), S.Nonempty → ∀ x,
          (μ • (1 : Matrix ι ι ℝ)) ≤ Optimization.hessianMatrix (subsampleObj f_comp S) x ∧
          Optimization.hessianMatrix (subsampleObj f_comp S) x ≤ (L • (1 : Matrix ι ι ℝ))) := rfl

@[simp, grind =] theorem hasBoundedSubsampleHessian_iff
    {f_comp : Fin n → EuclideanSpace ℝ ι → ℝ} {μ L : ℝ} :
    HasBoundedSubsampleHessian f_comp μ L ↔
      0 < μ ∧ 0 < L ∧ (∀ i, ContDiff ℝ 2 (f_comp i)) ∧
        ∀ (S : Finset (Fin n)), S.Nonempty → ∀ x,
          (μ • (1 : Matrix ι ι ℝ)) ≤ Optimization.hessianMatrix (subsampleObj f_comp S) x ∧
          Optimization.hessianMatrix (subsampleObj f_comp S) x ≤ (L • (1 : Matrix ι ι ℝ)) :=
  Iff.rfl

private lemma norm_toEuclideanLin_le_of_loewner_bounds {H : Matrix ι ι ℝ} {μ L : ℝ} (hμ : 0 < μ)
    (hL : 0 ≤ L) (hlo : μ • (1 : Matrix ι ι ℝ) ≤ H) (hhi : H ≤ L • (1 : Matrix ι ι ℝ))
    (u : EuclideanSpace ℝ ι) : ‖H.toEuclideanLin u‖ ≤ L * ‖u‖ := by
  by_cases hu : u.ofLp = 0
  · have hu0 : u = 0 := by ext i; exact congr_fun hu i
    simp [hu0]
  · have hH_pd := Matrix.posDef_of_smul_one_le hμ hlo
    have hcb := Optimization.curvature_bounds_of_loewner hμ hH_pd.isHermitian.isSymm hlo hhi hu
    have hnorm_sq : ‖H.toEuclideanLin u‖ ^ 2 = (H *ᵥ u.ofLp) ⬝ᵥ (H *ᵥ u.ofLp) := by
      rw [show H.toEuclideanLin u = WithLp.toLp 2 (H *ᵥ u.ofLp) from rfl,
        ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
      simp [star_trivial]
    have hdot : (H *ᵥ u.ofLp) ⬝ᵥ u.ofLp = ⟪H.toEuclideanLin u, u⟫_ℝ := by
      rw [dotProduct_comm, real_inner_comm, inner_toEuclideanLin_eq_dotProduct']
    have hsq : ‖H.toEuclideanLin u‖ ^ 2 ≤ L * (‖H.toEuclideanLin u‖ * ‖u‖) := by
      rw [hnorm_sq]
      exact hcb.2.1.trans (mul_le_mul_of_nonneg_left
        (hdot.symm ▸ real_inner_le_norm (H.toEuclideanLin u) u) hL)
    by_cases h0 : ‖H.toEuclideanLin u‖ = 0
    · rw [h0]; positivity
    · exact le_of_mul_le_mul_left (by nlinarith) (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))

private lemma strongConvexOn_univ_of_hessian_lower {φ : EuclideanSpace ℝ ι → ℝ} {μ : ℝ}
    (hφ : ContDiff ℝ 2 φ) (hlo : ∀ z, μ • (1 : Matrix ι ι ℝ) ≤ Optimization.hessianMatrix φ z) :
    StrongConvexOn Set.univ μ φ := by
  have hdiff1 := hφ.differentiable (by norm_num)
  have hdiff2 := (hφ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  let v : EuclideanSpace ℝ ι := y - x; let γ : ℝ → EuclideanSpace ℝ ι := fun t ↦ x + t • v
  have hγ (t : ℝ) : HasDerivAt γ v t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x
  have hge (t : ℝ) (_ : t ∈ (Set.univ : Set ℝ)) :
      μ * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ φ) (γ t) v v := by
    have hsymm : (Optimization.hessianMatrix φ (γ t)).IsHermitian :=
      Matrix.isHermitian_iff_isSymm.mpr (Optimization.hessianMatrix_isSymm hφ.contDiffAt)
    have hquad := (le_iff_forall_inner_toEuclideanLin_le' (isHermitian_smul_one' μ) hsymm).1
      (hlo (γ t)) v
    simp only [map_smul, LinearMap.smul_apply, inner_smul_right, Matrix.toEuclideanLin,
      Matrix.toLpLin_one, LinearMap.id_apply, real_inner_self_eq_norm_sq] at hquad
    rw [Optimization.fderiv_fderiv_eq_dotProduct_mulVec]
    exact hquad.trans_eq
      (inner_toEuclideanLin_eq_dotProduct' (Optimization.hessianMatrix φ (γ t)) v v)
  have hpt := (strongConvexOn_of_deriv2_ge convex_univ
    (fun t _ ↦ (hdiff1 (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ t))
    (fun t _ ↦ by
      simpa [Function.comp_def] using (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt
        t ((hdiff2 (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ t))) hge).2
    (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ)) ha hb hab
  simp only [Function.comp_apply, smul_eq_mul, zero_sub, norm_neg, norm_one, one_pow, mul_one,
    show γ 0 = x by simp [γ], show γ 1 = y by simp [γ, v],
    show γ (a * 0 + b) = a • x + b • y by
      simp only [γ, mul_zero, zero_add, v]; rw [show a = 1 - b by linarith]; module] at hpt
  rw [norm_sub_rev y x, show μ * ‖x - y‖ ^ 2 / 2 = μ / 2 * ‖x - y‖ ^ 2 by ring] at hpt
  simpa only [smul_eq_mul] using hpt

private lemma hasLipschitzGrad_of_hessian_bounds {φ : EuclideanSpace ℝ ι → ℝ} {μ L : ℝ}
    (hφ : ContDiff ℝ 2 φ) (hμ : 0 < μ) (hL : 0 < L)
    (hlo : ∀ z, μ • (1 : Matrix ι ι ℝ) ≤ Optimization.hessianMatrix φ z)
    (hhi : ∀ z, Optimization.hessianMatrix φ z ≤ L • (1 : Matrix ι ι ℝ)) :
    TauCeti.HasLipschitzGrad L φ (gradient φ) := by
  have hdiff1 := hφ.differentiable (by norm_num)
  have hdiff2 := (hφ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  let toDualInv := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm.toContinuousLinearMap
  have hgrad_diff : Differentiable ℝ (gradient φ) := by
    rw [show gradient φ = toDualInv ∘ fderiv ℝ φ from funext fun _ ↦ rfl]
    exact toDualInv.differentiable.comp hdiff2
  refine ⟨hL.le, fun x ↦ ?_, fun x y ↦ ?_⟩
  · simpa only [toDual_eq_innerSL_euclid] using (hdiff1 x).hasGradientAt.hasFDerivAt
  · have hbound (z : EuclideanSpace ℝ ι) : ‖fderiv ℝ (gradient φ) z‖ ≤ L := by
      let H := Optimization.hessianMatrix φ z
      have hH_pd := Matrix.posDef_of_smul_one_le hμ (hlo z)
      have hfderiv_eq (u : EuclideanSpace ℝ ι) :
          fderiv ℝ (gradient φ) z u = H.toEuclideanLin u := by
        refine ext_inner_right ℝ fun w ↦ ?_
        have hd_comp := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).toContinuousLinearMap
          |>.hasFDerivAt.comp z (hgrad_diff z).hasFDerivAt
        rw [show (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).toContinuousLinearMap ∘
            gradient φ = fderiv ℝ φ from funext fun p ↦ by ext q; simp [gradient]] at hd_comp
        have hpair : ⟪fderiv ℝ (gradient φ) z u, w⟫_ℝ = fderiv ℝ (fderiv ℝ φ) z u w := by
          simpa [ContinuousLinearMap.comp_apply] using
            DFunLike.congr_fun (DFunLike.congr_fun hd_comp.fderiv.symm u) w
        rw [hpair, Optimization.fderiv_fderiv_eq_dotProduct_mulVec,
          ← inner_toEuclideanLin_eq_dotProduct' H u w,
          inner_toEuclideanLin_comm' hH_pd.isHermitian u w]
      refine ContinuousLinearMap.opNorm_le_bound _ hL.le fun u ↦ ?_
      rw [hfderiv_eq u]
      exact norm_toEuclideanLin_le_of_loewner_bounds hμ hL.le (hlo z) (hhi z) u
    simpa only [norm_sub_rev (gradient φ x) (gradient φ y), norm_sub_rev x y] using
      convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hgrad_diff z)
        (fun z _ ↦ hbound z) (mem_univ x) (mem_univ y)

omit [DecidableEq ι] in
/-- Existence and uniqueness of the global minimizer of `compositeObj f h` when `f` is continuous
and `μ`-strongly convex (`0 < μ`) and `h` is proper, l.s.c., with convex real epigraph. -/
theorem existsUnique_isMinOn_compositeObj {f : EuclideanSpace ℝ ι → ℝ}
    {h : EuclideanSpace ℝ ι → EReal} {μ : ℝ} (hμ : 0 < μ)
    (hf_sc : StrongConvexOn Set.univ μ f) (hf_cont : Continuous f) (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) :
    ∃! xStar : EuclideanSpace ℝ ι, IsMinOn (compositeObj f h) Set.univ xStar := by
  classical
  let g : EuclideanSpace ℝ ι → ℝ := fun x ↦ f x - μ / 2 * ‖x‖ ^ 2
  let φ : EuclideanSpace ℝ ι → EReal := fun x ↦ (g x : EReal) + h x
  have hφ_prop : TauCeti.IsProper φ := TauCeti.isProper_iff.2
    ⟨fun x hbot ↦ (EReal.add_eq_bot_iff.1 hbot).elim (EReal.coe_ne_bot _) (hh_prop.ne_bot x),
      let ⟨x₀, hx₀⟩ := hh_prop.exists_ne_top; ⟨x₀, EReal.add_ne_top (EReal.coe_ne_top _) hx₀⟩⟩
  have hφ_conv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | φ p.1 ≤ p.2} := by
    have hsplit (p : EuclideanSpace ℝ ι × ℝ) (hp : φ p.1 ≤ p.2) :
        h p.1 ≠ ⊤ ∧ g p.1 + (h p.1).toReal ≤ p.2 := by
      have ht : h p.1 ≠ ⊤ := fun htop ↦ by
        simp only [φ, htop, EReal.coe_add_top, top_le_iff] at hp; exact EReal.coe_ne_top _ hp
      refine ⟨ht, ?_⟩; dsimp only [φ] at hp
      rwa [← EReal.coe_toReal ht (hh_prop.ne_bot p.1), ← EReal.coe_add, EReal.coe_le_coe_iff] at hp
    intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul] at hp₁ hp₂ ⊢
    obtain ⟨ht₁, hr₁⟩ := hsplit p₁ hp₁; obtain ⟨ht₂, hr₂⟩ := hsplit p₂ hp₂
    have hg_comb := (strongConvexOn_iff_convex.1 hf_sc).2 (mem_univ p₁.1) (mem_univ p₂.1) ha hb hab
    simp only [smul_eq_mul] at hg_comb
    calc φ (a • p₁.1 + b • p₂.1)
        ≤ (g (a • p₁.1 + b • p₂.1) : EReal) +
            ((a * (h p₁.1).toReal + b * (h p₂.1).toReal : ℝ) : EReal) :=
          add_le_add le_rfl (TauCeti.le_coe_of_convex_epigraph hh_conv ht₁ ht₂ ha hb hab)
      _ = ((g (a • p₁.1 + b • p₂.1) +
            (a * (h p₁.1).toReal + b * (h p₂.1).toReal) : ℝ) : EReal) := (EReal.coe_add _ _).symm
      _ ≤ ((a * p₁.2 + b * p₂.2 : ℝ) : EReal) :=
          EReal.coe_le_coe_iff.2 (by dsimp only [g] at hr₁ hr₂ ⊢; nlinarith)
  have hobj_eq (x : EuclideanSpace ℝ ι) :
      TauCeti.variableMetricProxObj (μ • (1 : Matrix ι ι ℝ)) φ 0 x = compositeObj f h x := by
    rw [TauCeti.variableMetricProxObj_def, sub_zero, weightedNorm_smul_sq'
      hμ.le Matrix.PosDef.one.posSemidef, Matrix.weightedNorm_one]
    simp only [φ, g]
    rw [add_right_comm, ← EReal.coe_add]
    congr 2
    ring
  have hmem_iff (x : EuclideanSpace ℝ ι) :
      x ∈ TauCeti.variableMetricProxSet (μ • (1 : Matrix ι ι ℝ)) φ 0 ↔
        IsMinOn (compositeObj f h) Set.univ x := by
    rw [TauCeti.mem_variableMetricProxSet_iff, isMinOn_univ_iff]; simp only [hobj_eq]
  obtain ⟨xStar, hxStar, huniq⟩ := TauCeti.existsUnique_mem_variableMetricProxSet
    (Matrix.PosDef.one.smul hμ) hφ_prop hφ_conv
    ((continuous_coe_real_ereal.comp (hf_cont.sub (continuous_const.mul
      (continuous_norm.pow 2)))).lowerSemicontinuous.add' hh_lsc fun x ↦
      EReal.continuousAt_add (.inr (hh_prop.ne_bot x)) (.inl (EReal.coe_ne_bot (g x)))) 0
  exact ⟨xStar, (hmem_iff xStar).1 hxStar, fun y hy ↦ huniq y ((hmem_iff y).2 hy)⟩

namespace HasBoundedSubsampleHessian

theorem mu_pos {f_comp : Fin n → EuclideanSpace ℝ ι → ℝ} {μ L : ℝ}
    (h : HasBoundedSubsampleHessian f_comp μ L) : 0 < μ := h.1
theorem L_pos {f_comp : Fin n → EuclideanSpace ℝ ι → ℝ} {μ L : ℝ}
    (h : HasBoundedSubsampleHessian f_comp μ L) : 0 < L := h.2.1
theorem contDiff {f_comp : Fin n → EuclideanSpace ℝ ι → ℝ} {μ L : ℝ}
    (h : HasBoundedSubsampleHessian f_comp μ L) (i : Fin n) : ContDiff ℝ 2 (f_comp i) := h.2.2.1 i
theorem hessian_lower {f_comp : Fin n → EuclideanSpace ℝ ι → ℝ} {μ L : ℝ}
    (h : HasBoundedSubsampleHessian f_comp μ L) {S : Finset (Fin n)} (hS : S.Nonempty)
    (x : EuclideanSpace ℝ ι) :
    (μ • (1 : Matrix ι ι ℝ)) ≤ Optimization.hessianMatrix (subsampleObj f_comp S) x :=
  (h.2.2.2 S hS x).1
theorem hessian_upper {f_comp : Fin n → EuclideanSpace ℝ ι → ℝ} {μ L : ℝ}
    (h : HasBoundedSubsampleHessian f_comp μ L) {S : Finset (Fin n)} (hS : S.Nonempty)
    (x : EuclideanSpace ℝ ι) :
    Optimization.hessianMatrix (subsampleObj f_comp S) x ≤ (L • (1 : Matrix ι ι ℝ)) :=
  (h.2.2.2 S hS x).2

/-- Every subsampled objective `subsampleObj f_comp S` is `C²` under
`HasBoundedSubsampleHessian`. -/
theorem contDiff_subsample {f_comp : Fin n → EuclideanSpace ℝ ι → ℝ} {μ L : ℝ}
    (h : HasBoundedSubsampleHessian f_comp μ L) (S : Finset (Fin n)) :
    ContDiff ℝ 2 (subsampleObj f_comp S) := by
  classical
  have hsum : ContDiff ℝ 2 (fun x ↦ ∑ i ∈ S, f_comp i x) := by
    induction S using Finset.induction_on with
    | empty => simpa using contDiff_const
    | @insert a s has ih =>
      rw [show (fun x ↦ ∑ i ∈ insert a s, f_comp i x) =
        fun x ↦ f_comp a x + ∑ i ∈ s, f_comp i x from funext fun x ↦ Finset.sum_insert has]
      exact (h.contDiff a).add ih
  have hsmul := hsum.const_smul (#S : ℝ)⁻¹
  rwa [show subsampleObj f_comp S = fun x ↦ (#S : ℝ)⁻¹ • ∑ i ∈ S, f_comp i x
    from funext fun _ ↦ rfl]

/-- The average objective `avgObj f_comp` is `C²` under `HasBoundedSubsampleHessian`. -/
theorem contDiff_avg {f_comp : Fin n → EuclideanSpace ℝ ι → ℝ} {μ L : ℝ}
    (h : HasBoundedSubsampleHessian f_comp μ L) : ContDiff ℝ 2 (avgObj f_comp) := by
  rw [show avgObj f_comp = subsampleObj f_comp Finset.univ from
    funext fun x ↦ (subsampleObj_univ f_comp x).symm]
  exact h.contDiff_subsample Finset.univ

/-- Under `HasBoundedSubsampleHessian`, each component `f_comp i` is `μ`-strongly convex on
`Set.univ`. -/
theorem strongConvexOn_comp {f_comp : Fin n → EuclideanSpace ℝ ι → ℝ} {μ L : ℝ}
    (h : HasBoundedSubsampleHessian f_comp μ L) (i : Fin n) :
    StrongConvexOn Set.univ μ (f_comp i) :=
  strongConvexOn_univ_of_hessian_lower (h.contDiff i) fun z ↦ by
    rw [show f_comp i = subsampleObj f_comp {i} from
      funext fun w ↦ (subsampleObj_singleton f_comp i w).symm]
    exact h.hessian_lower (Finset.singleton_nonempty i) z

/-- Under `HasBoundedSubsampleHessian`, each component `f_comp i` has `L`-Lipschitz gradient
`gradient (f_comp i)`. -/
theorem hasLipschitzGrad_comp {f_comp : Fin n → EuclideanSpace ℝ ι → ℝ} {μ L : ℝ}
    (h : HasBoundedSubsampleHessian f_comp μ L) (i : Fin n) :
    TauCeti.HasLipschitzGrad L (f_comp i) (gradient (f_comp i)) := by
  have heq : f_comp i = subsampleObj f_comp {i} :=
    funext fun w ↦ (subsampleObj_singleton f_comp i w).symm
  exact hasLipschitzGrad_of_hessian_bounds (h.contDiff i) h.mu_pos h.L_pos
    (fun z ↦ heq ▸ h.hessian_lower (Finset.singleton_nonempty i) z)
    (fun z ↦ heq ▸ h.hessian_upper (Finset.singleton_nonempty i) z)

/-- Under `HasBoundedSubsampleHessian` with `[NeZero n]`, `avgObj f_comp` is `μ`-strongly convex
on `Set.univ`. -/
theorem strongConvexOn_avg [NeZero n] {f_comp : Fin n → EuclideanSpace ℝ ι → ℝ} {μ L : ℝ}
    (h : HasBoundedSubsampleHessian f_comp μ L) : StrongConvexOn Set.univ μ (avgObj f_comp) :=
  strongConvexOn_univ_of_hessian_lower h.contDiff_avg fun z ↦ by
    rw [show avgObj f_comp = subsampleObj f_comp Finset.univ from
      funext fun w ↦ (subsampleObj_univ f_comp w).symm]
    exact h.hessian_lower Finset.univ_nonempty z

/-- Under `HasBoundedSubsampleHessian` with `[NeZero n]`, `avgObj f_comp` has `L`-Lipschitz
gradient `gradient (avgObj f_comp)`. -/
theorem hasLipschitzGrad_avg [NeZero n] {f_comp : Fin n → EuclideanSpace ℝ ι → ℝ} {μ L : ℝ}
    (h : HasBoundedSubsampleHessian f_comp μ L) :
    TauCeti.HasLipschitzGrad L (avgObj f_comp) (gradient (avgObj f_comp)) := by
  have heq : avgObj f_comp = subsampleObj f_comp Finset.univ :=
    funext fun w ↦ (subsampleObj_univ f_comp w).symm
  exact hasLipschitzGrad_of_hessian_bounds h.contDiff_avg h.mu_pos h.L_pos
    (fun z ↦ heq ▸ h.hessian_lower Finset.univ_nonempty z)
    (fun z ↦ heq ▸ h.hessian_upper Finset.univ_nonempty z)

/-- Under `HasBoundedSubsampleHessian` with `[NeZero n]` and `[Nonempty ι]`, `μ ≤ L`. -/
theorem le_of_nontrivial [NeZero n] [Nonempty ι]
    {f_comp : Fin n → EuclideanSpace ℝ ι → ℝ} {μ L : ℝ}
    (h : HasBoundedSubsampleHessian f_comp μ L) : μ ≤ L :=
  h.strongConvexOn_avg.le_of_hasLipschitzGrad h.hasLipschitzGrad_avg

/-- Under `HasBoundedSubsampleHessian` with `[NeZero n]`, `compositeObj (avgObj f_comp) hreg`
admits a unique global minimizer for any proper l.s.c. `hreg` with convex real epigraph. -/
theorem existsUnique_isMinOn_avg [NeZero n] {f_comp : Fin n → EuclideanSpace ℝ ι → ℝ}
    {μ L : ℝ} (h : HasBoundedSubsampleHessian f_comp μ L)
    {hreg : EuclideanSpace ℝ ι → EReal} (hh_prop : TauCeti.IsProper hreg)
    (hh_conv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | hreg p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous hreg) :
    ∃! xStar : EuclideanSpace ℝ ι, IsMinOn (compositeObj (avgObj f_comp) hreg) Set.univ xStar :=
  existsUnique_isMinOn_compositeObj h.mu_pos h.strongConvexOn_avg
    h.contDiff_avg.continuous hh_prop hh_conv hh_lsc

/-- Curvature bounds for subsampled Hessian-vector products under `HasBoundedSubsampleHessian`:
for nonempty `S`, `x`, and `s : ι → ℝ`,
`y := Optimization.hessianMatrix (subsampleObj f_comp S) x *ᵥ s` satisfies
`μ * (s ⬝ᵥ s) ≤ y ⬝ᵥ s` and `y ⬝ᵥ y ≤ L * (y ⬝ᵥ s)`. -/
theorem curvature_bounds {f_comp : Fin n → EuclideanSpace ℝ ι → ℝ} {μ L : ℝ}
    (h : HasBoundedSubsampleHessian f_comp μ L) {S : Finset (Fin n)} (hS : S.Nonempty)
    (x : EuclideanSpace ℝ ι) (s : ι → ℝ) :
    let y := Optimization.hessianMatrix (subsampleObj f_comp S) x *ᵥ s
    μ * (s ⬝ᵥ s) ≤ y ⬝ᵥ s ∧ y ⬝ᵥ y ≤ L * (y ⬝ᵥ s) := by
  dsimp only
  by_cases hs : s = 0
  · simp [hs]
  · have hH_pd := Matrix.posDef_of_smul_one_le h.mu_pos (h.hessian_lower hS x)
    have hcb := Optimization.curvature_bounds_of_loewner h.mu_pos hH_pd.isHermitian.isSymm
      (h.hessian_lower hS x) (h.hessian_upper hS x) hs
    exact ⟨hcb.1, hcb.2.1⟩

/-- Strict positivity of `y ⬝ᵥ s` for nonzero `s` under `HasBoundedSubsampleHessian`. -/
theorem dotProduct_mulVec_pos {f_comp : Fin n → EuclideanSpace ℝ ι → ℝ} {μ L : ℝ}
    (h : HasBoundedSubsampleHessian f_comp μ L) {S : Finset (Fin n)} (hS : S.Nonempty)
    (x : EuclideanSpace ℝ ι) {s : ι → ℝ} (hs : s ≠ 0) :
    0 < (Optimization.hessianMatrix (subsampleObj f_comp S) x *ᵥ s) ⬝ᵥ s := by
  have hss : 0 < s ⬝ᵥ s := by
    have hpos : 0 < ‖WithLp.toLp 2 s‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.2 fun h0 ↦ hs (congrArg WithLp.ofLp h0))
    rwa [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
      WithLp.ofLp_toLp, star_trivial] at hpos
  exact lt_of_lt_of_le (mul_pos h.mu_pos hss) (h.curvature_bounds hS x s).1

end HasBoundedSubsampleHessian

/-- Linearity of `Optimization.hessianMatrix` over subsampled averages `subsampleObj`. -/
theorem hessianMatrix_subsampleObj {f_comp : Fin n → EuclideanSpace ℝ ι → ℝ}
    (hC2 : ∀ i : Fin n, ContDiff ℝ 2 (f_comp i)) (S : Finset (Fin n))
    (x : EuclideanSpace ℝ ι) :
    Optimization.hessianMatrix (subsampleObj f_comp S) x =
      (#S : ℝ)⁻¹ • ∑ i ∈ S, Optimization.hessianMatrix (f_comp i) x := by
  have hdiff1 : ∀ i : Fin n, ∀ y, DifferentiableAt ℝ (f_comp i) y :=
    fun i y ↦ (hC2 i).differentiable (by norm_num) y
  have hdiff2 : ∀ i : Fin n, DifferentiableAt ℝ (fderiv ℝ (f_comp i)) x :=
    fun i ↦ ((hC2 i).contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hfderiv1 : fderiv ℝ (subsampleObj f_comp S) =
      fun y ↦ (#S : ℝ)⁻¹ • ∑ i ∈ S, fderiv ℝ (f_comp i) y := by
    ext y v
    have hsum : HasFDerivAt (fun z ↦ ∑ i ∈ S, f_comp i z) (∑ i ∈ S, fderiv ℝ (f_comp i) y) y :=
      HasFDerivAt.fun_sum fun i _ ↦ (hdiff1 i y).hasFDerivAt
    have hsm := hsum.const_smul (#S : ℝ)⁻¹
    have hEq : subsampleObj f_comp S = (#S : ℝ)⁻¹ • fun z ↦ ∑ i ∈ S, f_comp i z :=
      funext fun _ ↦ rfl
    rw [hEq, hsm.fderiv]
  have hfderiv2 : fderiv ℝ (fderiv ℝ (subsampleObj f_comp S)) x =
      (#S : ℝ)⁻¹ • ∑ i ∈ S, fderiv ℝ (fderiv ℝ (f_comp i)) x := by
    rw [hfderiv1]
    have hsum : HasFDerivAt (fun y ↦ ∑ i ∈ S, fderiv ℝ (f_comp i) y)
        (∑ i ∈ S, fderiv ℝ (fderiv ℝ (f_comp i)) x) x :=
      HasFDerivAt.fun_sum fun i _ ↦ (hdiff2 i).hasFDerivAt
    exact (hsum.const_smul (#S : ℝ)⁻¹).fderiv
  ext j k
  simp only [Optimization.hessianMatrix_apply, hfderiv2, Matrix.smul_apply, Matrix.sum_apply,
    smul_apply, sum_apply, smul_eq_mul]

/-- Equivalence between Assumption 4.1 (`HasBoundedSubsampleHessian` on all nonempty subsamples)
and componentwise Loewner Hessian bounds `μ • 1 ≤ ∇² f_i(x) ≤ L • 1`. -/
theorem hasBoundedSubsampleHessian_iff_forall_comp {f_comp : Fin n → EuclideanSpace ℝ ι → ℝ}
    {μ L : ℝ} :
    HasBoundedSubsampleHessian f_comp μ L ↔
      0 < μ ∧ 0 < L ∧ (∀ i, ContDiff ℝ 2 (f_comp i)) ∧
        ∀ i x, (μ • (1 : Matrix ι ι ℝ)) ≤ Optimization.hessianMatrix (f_comp i) x ∧
          Optimization.hessianMatrix (f_comp i) x ≤ (L • (1 : Matrix ι ι ℝ)) := by
  refine ⟨fun h ↦ ⟨h.mu_pos, h.L_pos, h.contDiff, fun i x ↦ ?_⟩,
    fun ⟨hμ, hL, hC2, hcomp⟩ ↦ ⟨hμ, hL, hC2, fun S hS x ↦ ?_⟩⟩
  · have heq : f_comp i = subsampleObj f_comp {i} :=
      funext fun w ↦ (subsampleObj_singleton f_comp i w).symm
    exact heq ▸ ⟨h.hessian_lower (Finset.singleton_nonempty i) x,
      h.hessian_upper (Finset.singleton_nonempty i) x⟩
  · rw [hessianMatrix_subsampleObj hC2 S x]
    have hcard : (0 : ℝ) < (#S : ℝ) := Nat.cast_pos.2 hS.card_pos
    have hinv_nn : 0 ≤ (#S : ℝ)⁻¹ := inv_nonneg.2 hcard.le
    constructor
    · have hsum : (#S : ℝ) • (μ • (1 : Matrix ι ι ℝ)) ≤
          ∑ i ∈ S, Optimization.hessianMatrix (f_comp i) x := by
        rw [show (#S : ℝ) • (μ • (1 : Matrix ι ι ℝ)) =
            ∑ _i ∈ S, μ • (1 : Matrix ι ι ℝ) by rw [Finset.sum_const, Nat.cast_smul_eq_nsmul]]
        exact Finset.sum_le_sum fun i _ ↦ (hcomp i x).1
      have hsm : (#S : ℝ)⁻¹ • ((#S : ℝ) • (μ • (1 : Matrix ι ι ℝ))) ≤
          (#S : ℝ)⁻¹ • ∑ i ∈ S, Optimization.hessianMatrix (f_comp i) x := by
        rw [Matrix.le_iff, ← smul_sub]
        exact (Matrix.le_iff.1 hsum).smul hinv_nn
      rwa [smul_smul, inv_mul_cancel₀ hcard.ne', one_smul] at hsm
    · have hsum : ∑ i ∈ S, Optimization.hessianMatrix (f_comp i) x ≤
          (#S : ℝ) • (L • (1 : Matrix ι ι ℝ)) := by
        rw [show (#S : ℝ) • (L • (1 : Matrix ι ι ℝ)) =
            ∑ _i ∈ S, L • (1 : Matrix ι ι ℝ) by rw [Finset.sum_const, Nat.cast_smul_eq_nsmul]]
        exact Finset.sum_le_sum fun i _ ↦ (hcomp i x).2
      have hsm : (#S : ℝ)⁻¹ • ∑ i ∈ S, Optimization.hessianMatrix (f_comp i) x ≤
          (#S : ℝ)⁻¹ • ((#S : ℝ) • (L • (1 : Matrix ι ι ℝ))) := by
        rw [Matrix.le_iff, ← smul_sub]
        exact (Matrix.le_iff.1 hsum).smul hinv_nn
      rwa [smul_smul, inv_mul_cancel₀ hcard.ne', one_smul] at hsm

end Assumption41

end Papers.arxiv_2409_16971
