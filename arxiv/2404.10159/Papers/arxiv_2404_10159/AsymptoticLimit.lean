module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cory D. Hauck, Qiwei Sheng, Yulong Xing,
   "New Asymptotic Preserving, Hybrid Discontinuous Galerkin Methods the Radiation Transport
   Equation with Isotropic Scattering and Diffusive Scaling", arXiv:2404.10159,
   https://arxiv.org/abs/2404.10159. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2404_10159.AsymptoticFluxBounds
public import Papers.arxiv_2404_10159.ReducedGeometryDiffusion
public import Papers.arxiv_2404_10159.UniformCubeMesh

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Asymptotic Limit (Theorem 3.1) and Degree Condition (Corollary 3.2)

Formalizes the asymptotic limit theorem and corollary of Section 3.1 of `arXiv:2404.10159v1` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Limiting mixed diffusion system**: `IsDiffLimitSolution` (`\eqref{eq:rte_diff_lim}`) and
   uniqueness `isDiffLimitSolution_unique`.
2. **Theorem 3.1 (`th:asym_lim`)**: full diffusive limit convergence `existsUnique_asympLimit`
   and general well-posedness `existsUnique_diffLimitSolution`.
3. **Corollary 3.2**: necessity of $k_0 \ge 1$ (`corollary_k0_ge_one`).
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped Matrix Real RealInnerProductSpace Topology

namespace Papers.arxiv_2404_10159

local notation "T3" => UnitAddTorus (Fin 3)

/-! ### Section 3: Limit System, Theorem 3.1 (`th:asym_lim`), and Corollary 3.2 -/

section AsymptoticLimitTheorem

/-- Limiting mixed diffusion system `\eqref{eq:rte_diff_lim}` on
$(C_0 \cap V^{h,k_0}) \times [V^{h,k_1}]^3$. -/
def IsDiffLimitSolution (T : PeriodicPolyhedralPartition) (kind : PolyElementKind)
    (k₀ k₁ : ℕ) (σ_t σ_a : T3 → ℝ) (f : T3 → S2 → ℝ)
    (φ₀ : continuousPeriodicSubmodule T kind k₀) (J₀ : Fin 3 → BrokenPoly T kind k₁) : Prop :=
  (∀ v₀ : continuousPeriodicSubmodule T kind k₀,
    ∑ K : T.Cell,
      (-(∑ i : Fin 3, ∫ x in T.cellOpen K,
          ((J₀ i).cellPoly K : E3 → ℝ) x *
            ((partialDerivBroken i v₀.1).cellPoly K : E3 → ℝ) x) +
        ∫ x in T.cellOpen K,
          σ_a (toUnitAddTorus x) * (φ₀.1.cellPoly K : E3 → ℝ) x *
            (v₀.1.cellPoly K : E3 → ℝ) x) =
      (4 * Real.pi) * ∑ K : T.Cell, ∫ x in T.cellOpen K,
        angularAvg (f (toUnitAddTorus x)) * (v₀.1.cellPoly K : E3 → ℝ) x) ∧
  (∀ v₁ : Fin 3 → BrokenPoly T kind k₁,
    ∑ K : T.Cell,
      ((1 / 3 : ℝ) * (∑ i : Fin 3, ∫ x in T.cellOpen K,
          ((partialDerivBroken i φ₀.1).cellPoly K : E3 → ℝ) x *
            ((v₁ i).cellPoly K : E3 → ℝ) x) +
        ∫ x in T.cellOpen K,
          σ_t (toUnitAddTorus x) *
            ∑ i : Fin 3, ((J₀ i).cellPoly K : E3 → ℝ) x * ((v₁ i).cellPoly K : E3 → ℝ) x) = 0)

lemma isDiffLimitSolution_iff {T : PeriodicPolyhedralPartition} {kind : PolyElementKind}
    {k₀ k₁ : ℕ} {σ_t σ_a : T3 → ℝ} {f : T3 → S2 → ℝ}
    {φ₀ : continuousPeriodicSubmodule T kind k₀} {J₀ : Fin 3 → BrokenPoly T kind k₁} :
    IsDiffLimitSolution T kind k₀ k₁ σ_t σ_a f φ₀ J₀ ↔
      (∀ v₀ : continuousPeriodicSubmodule T kind k₀,
        ∑ K : T.Cell,
          (-(∑ i : Fin 3, ∫ x in T.cellOpen K, ((J₀ i).cellPoly K : E3 → ℝ) x *
              ((partialDerivBroken i v₀.1).cellPoly K : E3 → ℝ) x) +
            ∫ x in T.cellOpen K, σ_a (toUnitAddTorus x) * (φ₀.1.cellPoly K : E3 → ℝ) x *
              (v₀.1.cellPoly K : E3 → ℝ) x) =
          (4 * Real.pi) * ∑ K : T.Cell, ∫ x in T.cellOpen K,
            angularAvg (f (toUnitAddTorus x)) * (v₀.1.cellPoly K : E3 → ℝ) x) ∧
      (∀ v₁ : Fin 3 → BrokenPoly T kind k₁,
        ∑ K : T.Cell,
          ((1 / 3 : ℝ) * (∑ i : Fin 3, ∫ x in T.cellOpen K,
              ((partialDerivBroken i φ₀.1).cellPoly K : E3 → ℝ) x *
                ((v₁ i).cellPoly K : E3 → ℝ) x) +
            ∫ x in T.cellOpen K, σ_t (toUnitAddTorus x) *
              ∑ i : Fin 3, ((J₀ i).cellPoly K : E3 → ℝ) x * ((v₁ i).cellPoly K : E3 → ℝ) x) =
          0) :=
  Iff.rfl

private lemma integrableOn_cellPoly_mul_aux {T : PeriodicPolyhedralPartition}
    {kind : PolyElementKind} {kA kB : ℕ} (K : T.Cell) (A : BrokenPoly T kind kA)
    (B : BrokenPoly T kind kB) :
    IntegrableOn (fun x : E3 ↦ (A.cellPoly K : E3 → ℝ) x * (B.cellPoly K : E3 → ℝ) x)
      (T.cellOpen K) volume :=
  integrableOn_cellOpen_of_continuous K
    ((contDiff_of_mem_localPolySpace (A.cellPoly K).2).continuous.mul
      (contDiff_of_mem_localPolySpace (B.cellPoly K).2).continuous)

private lemma integrableOn_sigma_cellPoly_mul_aux {T : PeriodicPolyhedralPartition}
    {kind : PolyElementKind} {kA kB : ℕ} (K : T.Cell) {σ : T3 → ℝ} (hσ : MemLp σ ⊤ volume)
    (A : BrokenPoly T kind kA) (B : BrokenPoly T kind kB) :
    IntegrableOn (fun x : E3 ↦
      σ (toUnitAddTorus x) * (A.cellPoly K : E3 → ℝ) x * (B.cellPoly K : E3 → ℝ) x)
      (T.cellOpen K) volume := by
  simpa only [mul_assoc] using integrableOn_sigma_comp_toUnitAddTorus_mul K hσ
    (contDiff_of_mem_localPolySpace (A.cellPoly K).2).continuous
    (contDiff_of_mem_localPolySpace (B.cellPoly K).2).continuous

private lemma eq_zero_of_setIntegral_sigma_mul_sq_eq_zero {T : PeriodicPolyhedralPartition}
    {kind : PolyElementKind} {k : ℕ} {σ : T3 → ℝ} (hσ_top : MemLp σ ⊤ volume)
    (hσ_pos : ∀ᵐ y : T3 ∂volume, 0 < σ y) (v : BrokenPoly T kind k)
    (hzero : ∀ K : T.Cell,
      ∫ x in T.cellOpen K, σ (toUnitAddTorus x) * ((v.cellPoly K : E3 → ℝ) x) ^ 2 = 0) :
    v = 0 := by
  ext K x
  have hc := (contDiff_of_mem_localPolySpace (v.cellPoly K).2).continuous
  have hint : IntegrableOn
      (fun y : E3 ↦ σ (toUnitAddTorus y) * ((v.cellPoly K : E3 → ℝ) y) ^ 2)
      (T.cellOpen K) volume := by
    simpa [sq, mul_assoc] using integrableOn_sigma_comp_toUnitAddTorus_mul K hσ_top hc hc
  have hae_nn : ∀ᵐ y : E3 ∂(volume.restrict (T.cellOpen K)),
      0 ≤ σ (toUnitAddTorus y) * ((v.cellPoly K : E3 → ℝ) y) ^ 2 := by
    filter_upwards [ae_cellOpen_of_ae_torus K hσ_pos] with y hy
    exact mul_nonneg hy.le (sq_nonneg _)
  have hae_v : ∀ᵐ y : E3 ∂(volume.restrict (T.cellOpen K)), (v.cellPoly K : E3 → ℝ) y = 0 := by
    filter_upwards [ae_cellOpen_of_ae_torus K hσ_pos,
      (setIntegral_eq_zero_iff_of_nonneg_ae hae_nn hint).mp (hzero K)] with y hy_pos hy0
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hy0).resolve_left hy_pos.ne')
  have hvan : ∀ y ∈ T.cellOpen K, (v.cellPoly K : E3 → ℝ) y = 0 := by
    intro y hy; by_contra hne
    have hpos : 0 < volume (T.cellOpen K ∩ {z | (v.cellPoly K : E3 → ℝ) z ≠ 0}) :=
      ((T.isOpen_cellOpen K).inter (isOpen_ne.preimage hc)).measure_pos volume ⟨y, hy, hne⟩
    rw [ae_iff, Measure.restrict_apply' (T.measurableSet_cellOpen K), Set.inter_comm] at hae_v
    exact hpos.ne' hae_v
  exact congrFun (eq_zero_of_eqOn_open_of_mem_localPolySpace (v.cellPoly K).2
    (T.isOpen_cellOpen K) (T.cellOpen_nonempty' K) hvan) x

private lemma vec_eq_zero_of_setIntegral_sigma_sum_sq_eq_zero {T : PeriodicPolyhedralPartition}
    {kind : PolyElementKind} {k : ℕ} {σ : T3 → ℝ} (hσ_top : MemLp σ ⊤ volume)
    (hσ_pos : ∀ᵐ y : T3 ∂volume, 0 < σ y) (J : Fin 3 → BrokenPoly T kind k)
    (hzero : ∀ K : T.Cell, ∫ x in T.cellOpen K,
      σ (toUnitAddTorus x) * ∑ i : Fin 3, ((J i).cellPoly K : E3 → ℝ) x ^ 2 = 0) :
    J = 0 := by
  ext i : 1
  refine eq_zero_of_setIntegral_sigma_mul_sq_eq_zero hσ_top hσ_pos (J i) fun K ↦ ?_
  have hsplit : ∫ x in T.cellOpen K,
      σ (toUnitAddTorus x) * ∑ i' : Fin 3, ((J i').cellPoly K : E3 → ℝ) x ^ 2 =
      ∑ i' : Fin 3, ∫ x in T.cellOpen K,
        σ (toUnitAddTorus x) * ((J i').cellPoly K : E3 → ℝ) x ^ 2 := by
    simp_rw [Finset.mul_sum]
    exact integral_finsetSum Finset.univ fun i' _ ↦ by
      simpa only [IntegrableOn, sq, mul_assoc] using
        integrableOn_sigma_cellPoly_mul_aux K hσ_top (J i') (J i')
  have hJsum := hzero K
  rw [hsplit] at hJsum
  exact (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦ integral_nonneg_of_ae (by
    filter_upwards [ae_cellOpen_of_ae_torus K hσ_pos] with x hx
    exact mul_nonneg hx.le (sq_nonneg _))).mp hJsum i (Finset.mem_univ i)

private def diffFormA_lm {T : PeriodicPolyhedralPartition} {kind : PolyElementKind}
    {k₀ k₁ : ℕ} {σ_a : T3 → ℝ} (hσ_a : MemLp σ_a ⊤ volume) (v₀ : BrokenPoly T kind k₀) :
    BrokenPoly T kind k₀ × (Fin 3 → BrokenPoly T kind k₁) →ₗ[ℝ] ℝ where
  toFun p := ∑ K : T.Cell,
    (-(∑ i : Fin 3, ∫ x in T.cellOpen K, ((p.2 i).cellPoly K : E3 → ℝ) x *
        ((partialDerivBroken i v₀).cellPoly K : E3 → ℝ) x) +
      ∫ x in T.cellOpen K, σ_a (toUnitAddTorus x) * (p.1.cellPoly K : E3 → ℝ) x *
        (v₀.cellPoly K : E3 → ℝ) x)
  map_add' p₁ p₂ := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun K _ ↦ ?_
    have h1 : (∑ i : Fin 3, ∫ x in T.cellOpen K, (((p₁ + p₂).2 i).cellPoly K : E3 → ℝ) x *
        ((partialDerivBroken i v₀).cellPoly K : E3 → ℝ) x) =
        (∑ i : Fin 3, ∫ x in T.cellOpen K, ((p₁.2 i).cellPoly K : E3 → ℝ) x *
          ((partialDerivBroken i v₀).cellPoly K : E3 → ℝ) x) +
        (∑ i : Fin 3, ∫ x in T.cellOpen K, ((p₂.2 i).cellPoly K : E3 → ℝ) x *
          ((partialDerivBroken i v₀).cellPoly K : E3 → ℝ) x) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← integral_add (integrableOn_cellPoly_mul_aux K (p₁.2 i) _)
        (integrableOn_cellPoly_mul_aux K (p₂.2 i) _)]
      exact setIntegral_congr_fun (T.measurableSet_cellOpen K) fun x _ ↦ by
        simp only [Prod.snd_add, Pi.add_apply, cellPoly_add, Submodule.coe_add]; ring
    have h2 : (∫ x in T.cellOpen K, σ_a (toUnitAddTorus x) *
        (((p₁ + p₂).1).cellPoly K : E3 → ℝ) x * (v₀.cellPoly K : E3 → ℝ) x) =
        (∫ x in T.cellOpen K, σ_a (toUnitAddTorus x) *
          (p₁.1.cellPoly K : E3 → ℝ) x * (v₀.cellPoly K : E3 → ℝ) x) +
        (∫ x in T.cellOpen K, σ_a (toUnitAddTorus x) *
          (p₂.1.cellPoly K : E3 → ℝ) x * (v₀.cellPoly K : E3 → ℝ) x) := by
      rw [← integral_add (integrableOn_sigma_cellPoly_mul_aux K hσ_a p₁.1 v₀)
        (integrableOn_sigma_cellPoly_mul_aux K hσ_a p₂.1 v₀)]
      exact setIntegral_congr_fun (T.measurableSet_cellOpen K) fun x _ ↦ by
        simp only [Prod.fst_add, cellPoly_add, Submodule.coe_add, Pi.add_apply]; ring
    rw [h1, h2]; ring
  map_smul' c p := by
    simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    have h1 : (∑ i : Fin 3, ∫ x in T.cellOpen K, (((c • p).2 i).cellPoly K : E3 → ℝ) x *
        ((partialDerivBroken i v₀).cellPoly K : E3 → ℝ) x) =
        c * ∑ i : Fin 3, ∫ x in T.cellOpen K, ((p.2 i).cellPoly K : E3 → ℝ) x *
          ((partialDerivBroken i v₀).cellPoly K : E3 → ℝ) x := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← integral_const_mul]
      exact setIntegral_congr_fun (T.measurableSet_cellOpen K) fun x _ ↦ by
        simp only [Prod.smul_snd, Pi.smul_apply, cellPoly_smul,
          Submodule.coe_smul_of_tower, smul_eq_mul]; ring
    have h2 : (∫ x in T.cellOpen K, σ_a (toUnitAddTorus x) *
        (((c • p).1).cellPoly K : E3 → ℝ) x * (v₀.cellPoly K : E3 → ℝ) x) =
        c * ∫ x in T.cellOpen K, σ_a (toUnitAddTorus x) *
          (p.1.cellPoly K : E3 → ℝ) x * (v₀.cellPoly K : E3 → ℝ) x := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun (T.measurableSet_cellOpen K) fun x _ ↦ by
        simp only [Prod.smul_fst, cellPoly_smul, Submodule.coe_smul_of_tower,
          Pi.smul_apply, smul_eq_mul]; ring
    rw [h1, h2]; ring

private def diffFormB_react_lm {T : PeriodicPolyhedralPartition} {kind : PolyElementKind}
    {k₁ : ℕ} {σ_t : T3 → ℝ} (hσ_t : MemLp σ_t ⊤ volume) (v₁ : Fin 3 → BrokenPoly T kind k₁) :
    (Fin 3 → BrokenPoly T kind k₁) →ₗ[ℝ] ℝ where
  toFun J := ∑ K : T.Cell, ∫ x in T.cellOpen K, σ_t (toUnitAddTorus x) *
    ∑ i : Fin 3, ((J i).cellPoly K : E3 → ℝ) x * ((v₁ i).cellPoly K : E3 → ℝ) x
  map_add' J₁ J₂ := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun K _ ↦ ?_
    have hint (B : Fin 3 → BrokenPoly T kind k₁) :
        IntegrableOn (fun x ↦ σ_t (toUnitAddTorus x) *
          ∑ i : Fin 3, ((B i).cellPoly K : E3 → ℝ) x * ((v₁ i).cellPoly K : E3 → ℝ) x)
          (T.cellOpen K) volume := by
      simp_rw [Finset.mul_sum]
      exact integrable_finsetSum Finset.univ fun i _ ↦ by
        simpa only [IntegrableOn, mul_assoc] using
          integrableOn_sigma_cellPoly_mul_aux K hσ_t (B i) (v₁ i)
    rw [← integral_add (hint J₁) (hint J₂)]
    refine setIntegral_congr_fun (T.measurableSet_cellOpen K) fun x _ ↦ ?_
    rw [← mul_add, ← Finset.sum_add_distrib]
    exact congrArg (σ_t (toUnitAddTorus x) * ·) (Finset.sum_congr rfl fun i _ ↦ by
      simp only [Pi.add_apply, cellPoly_add, Submodule.coe_add]; ring)
  map_smul' c J := by
    simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (T.measurableSet_cellOpen K) fun x _ ↦ ?_
    simp only [Pi.smul_apply, cellPoly_smul, Submodule.coe_smul_of_tower, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring

private def diffFormB_grad_lm {T : PeriodicPolyhedralPartition} {kind : PolyElementKind}
    {k₀ k₁ : ℕ} (v₁ : Fin 3 → BrokenPoly T kind k₁) : BrokenPoly T kind k₀ →ₗ[ℝ] ℝ where
  toFun φ := ∑ K : T.Cell, (1 / 3 : ℝ) * ∑ i : Fin 3, ∫ x in T.cellOpen K,
    ((partialDerivBroken i φ).cellPoly K : E3 → ℝ) x * ((v₁ i).cellPoly K : E3 → ℝ) x
  map_add' φ₁ φ₂ := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun K _ ↦ ?_
    rw [← mul_add, ← Finset.sum_add_distrib]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← integral_add (integrableOn_cellPoly_mul_aux K _ (v₁ i))
      (integrableOn_cellPoly_mul_aux K _ (v₁ i))]
    exact setIntegral_congr_fun (T.measurableSet_cellOpen K) fun x _ ↦ by
      simp only [map_add, cellPoly_add, Submodule.coe_add, Pi.add_apply]; ring
  map_smul' c φ := by
    simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun K _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : ∫ x in T.cellOpen K,
        ((partialDerivBroken i (c • φ)).cellPoly K : E3 → ℝ) x *
          ((v₁ i).cellPoly K : E3 → ℝ) x =
        c * ∫ x in T.cellOpen K,
          ((partialDerivBroken i φ).cellPoly K : E3 → ℝ) x *
            ((v₁ i).cellPoly K : E3 → ℝ) x := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun (T.measurableSet_cellOpen K) fun x _ ↦ by
        simp only [map_smul, cellPoly_smul, Submodule.coe_smul_of_tower, Pi.smul_apply,
          smul_eq_mul]; ring
    rw [hi]; ring

/-- Uniqueness of solutions to `IsDiffLimitSolution` whenever
$\sigma_{\mathrm{t}}, \sigma_{\mathrm{a}} \in L^\infty(\mathbb{T}^3)$ are positive a.e. -/
theorem isDiffLimitSolution_unique {T : PeriodicPolyhedralPartition} {kind : PolyElementKind}
    {k₀ k₁ : ℕ} {σ_t σ_a : T3 → ℝ} {f : T3 → S2 → ℝ}
    (hσ_t : MemLp σ_t ⊤ volume) (hσ_a : MemLp σ_a ⊤ volume)
    (hσ_t_pos : ∀ᵐ y : T3 ∂volume, 0 < σ_t y) (hσ_a_pos : ∀ᵐ y : T3 ∂volume, 0 < σ_a y)
    {φ₁ φ₂ : continuousPeriodicSubmodule T kind k₀} {J₁ J₂ : Fin 3 → BrokenPoly T kind k₁}
    (h₁ : IsDiffLimitSolution T kind k₀ k₁ σ_t σ_a f φ₁ J₁)
    (h₂ : IsDiffLimitSolution T kind k₀ k₁ σ_t σ_a f φ₂ J₂) :
    φ₁ = φ₂ ∧ J₁ = J₂ := by
  let φ : continuousPeriodicSubmodule T kind k₀ := φ₁ - φ₂
  let J : Fin 3 → BrokenPoly T kind k₁ := fun i ↦ J₁ i - J₂ i
  have ha_rew : diffFormA_lm hσ_a φ.1 (φ.1, J) = 0 := by
    have hs := (diffFormA_lm (k₁ := k₁) hσ_a φ.1).map_sub (φ₁.1, J₁) (φ₂.1, J₂)
    have ha := congrArg₂ (· - ·) (h₁.1 φ) (h₂.1 φ)
    rw [sub_self] at ha
    change diffFormA_lm hσ_a φ.1 (φ₁.1, J₁) - diffFormA_lm hσ_a φ.1 (φ₂.1, J₂) = 0 at ha
    exact hs.trans ha
  have hb_rew : diffFormB_grad_lm J φ.1 + diffFormB_react_lm hσ_t J J = 0 := by
    have hg := (diffFormB_grad_lm (T := T) (kind := kind) (k₀ := k₀) J).map_sub φ₁.1 φ₂.1
    have hr := (diffFormB_react_lm hσ_t J).map_sub J₁ J₂
    have hb := congrArg₂ (· - ·) (h₁.2 J) (h₂.2 J)
    rw [sub_zero] at hb
    have hsum1 : diffFormB_grad_lm J φ₁.1 + diffFormB_react_lm hσ_t J J₁ =
        ∑ K : T.Cell, ((1 / 3 : ℝ) * (∑ i : Fin 3, ∫ x in T.cellOpen K,
          ((partialDerivBroken i φ₁.1).cellPoly K : E3 → ℝ) x *
            ((J i).cellPoly K : E3 → ℝ) x) +
          ∫ x in T.cellOpen K, σ_t (toUnitAddTorus x) * ∑ i : Fin 3,
            ((J₁ i).cellPoly K : E3 → ℝ) x * ((J i).cellPoly K : E3 → ℝ) x) :=
      (Finset.sum_add_distrib).symm
    have hsum2 : diffFormB_grad_lm J φ₂.1 + diffFormB_react_lm hσ_t J J₂ =
        ∑ K : T.Cell, ((1 / 3 : ℝ) * (∑ i : Fin 3, ∫ x in T.cellOpen K,
          ((partialDerivBroken i φ₂.1).cellPoly K : E3 → ℝ) x *
            ((J i).cellPoly K : E3 → ℝ) x) +
          ∫ x in T.cellOpen K, σ_t (toUnitAddTorus x) * ∑ i : Fin 3,
            ((J₂ i).cellPoly K : E3 → ℝ) x * ((J i).cellPoly K : E3 → ℝ) x) :=
      (Finset.sum_add_distrib).symm
    change (diffFormB_grad_lm J φ.1) + (diffFormB_react_lm hσ_t J J) = 0
    rw [show φ.1 = φ₁.1 - φ₂.1 from rfl, hg]
    change (diffFormB_grad_lm J φ₁.1 - diffFormB_grad_lm J φ₂.1) +
      diffFormB_react_lm hσ_t J (J₁ - J₂) = 0
    rw [hr]; linarith [hsum1, hsum2, hb]
  have hcancel (K : T.Cell) (i : Fin 3) :
      ∫ x in T.cellOpen K, ((J i).cellPoly K : E3 → ℝ) x *
          ((partialDerivBroken i φ.1).cellPoly K : E3 → ℝ) x =
        ∫ x in T.cellOpen K, ((partialDerivBroken i φ.1).cellPoly K : E3 → ℝ) x *
          ((J i).cellPoly K : E3 → ℝ) x :=
    setIntegral_congr_fun (T.measurableSet_cellOpen K) fun _ _ ↦ mul_comm _ _
  have hcomb : (1 / 3 : ℝ) * diffFormA_lm hσ_a φ.1 (φ.1, J) +
      (diffFormB_grad_lm J φ.1 + diffFormB_react_lm hσ_t J J) =
      ∑ K : T.Cell, ((1 / 3 : ℝ) * (∫ x in T.cellOpen K,
          σ_a (toUnitAddTorus x) * (φ.1.cellPoly K : E3 → ℝ) x ^ 2) +
        (∫ x in T.cellOpen K, σ_t (toUnitAddTorus x) *
          ∑ i : Fin 3, ((J i).cellPoly K : E3 → ℝ) x ^ 2)) := by
    simp only [diffFormA_lm, diffFormB_grad_lm, diffFormB_react_lm, LinearMap.coe_mk,
      AddHom.coe_mk]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    have hsq1 : ∫ x in T.cellOpen K, σ_a (toUnitAddTorus x) * (φ.1.cellPoly K : E3 → ℝ) x *
        (φ.1.cellPoly K : E3 → ℝ) x =
        ∫ x in T.cellOpen K, σ_a (toUnitAddTorus x) * (φ.1.cellPoly K : E3 → ℝ) x ^ 2 :=
      setIntegral_congr_fun (T.measurableSet_cellOpen K) fun _ _ ↦ by ring
    have hsq2 : ∫ x in T.cellOpen K, σ_t (toUnitAddTorus x) * ∑ i : Fin 3,
        ((J i).cellPoly K : E3 → ℝ) x * ((J i).cellPoly K : E3 → ℝ) x =
        ∫ x in T.cellOpen K, σ_t (toUnitAddTorus x) *
          ∑ i : Fin 3, ((J i).cellPoly K : E3 → ℝ) x ^ 2 :=
      setIntegral_congr_fun (T.measurableSet_cellOpen K) fun x _ ↦ congrArg _
        (Finset.sum_congr rfl fun i _ ↦ by ring)
    rw [hsq1, hsq2]; simp_rw [hcancel K]; ring
  have hsum_pos : ∑ K : T.Cell, ((1 / 3 : ℝ) * (∫ x in T.cellOpen K,
      σ_a (toUnitAddTorus x) * (φ.1.cellPoly K : E3 → ℝ) x ^ 2) +
      (∫ x in T.cellOpen K, σ_t (toUnitAddTorus x) *
        ∑ i : Fin 3, ((J i).cellPoly K : E3 → ℝ) x ^ 2)) = 0 := by
    rw [← hcomb, ha_rew, hb_rew]; norm_num
  have hK_nn (K : T.Cell) :
      0 ≤ (1 / 3 : ℝ) * (∫ x in T.cellOpen K,
        σ_a (toUnitAddTorus x) * (φ.1.cellPoly K : E3 → ℝ) x ^ 2) ∧
      0 ≤ ∫ x in T.cellOpen K,
        σ_t (toUnitAddTorus x) * ∑ i : Fin 3, ((J i).cellPoly K : E3 → ℝ) x ^ 2 :=
    ⟨mul_nonneg (by norm_num) (integral_nonneg_of_ae (by
      filter_upwards [ae_cellOpen_of_ae_torus K hσ_a_pos] with x hx
      exact mul_nonneg hx.le (sq_nonneg _))),
     integral_nonneg_of_ae (by
      filter_upwards [ae_cellOpen_of_ae_torus K hσ_t_pos] with x hx
      exact mul_nonneg hx.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))⟩
  have hK0 := (Finset.sum_eq_zero_iff_of_nonneg fun K _ ↦
    add_nonneg (hK_nn K).1 (hK_nn K).2).mp hsum_pos
  have hφ0 : φ.1 = 0 := eq_zero_of_setIntegral_sigma_mul_sq_eq_zero hσ_a hσ_a_pos φ.1 fun K ↦ by
    linarith [hK0 K (Finset.mem_univ K), (hK_nn K).1, (hK_nn K).2]
  have hJ0 : J = 0 := vec_eq_zero_of_setIntegral_sigma_sum_sq_eq_zero hσ_t hσ_t_pos J fun K ↦ by
    linarith [hK0 K (Finset.mem_univ K), (hK_nn K).1, (hK_nn K).2]
  exact ⟨Subtype.ext (sub_eq_zero.mp hφ0), funext fun i ↦ sub_eq_zero.mp (congrFun hJ0 i)⟩

private lemma prelimit_eq_a {T : PeriodicPolyhedralPartition} {kind : PolyElementKind}
    {N : ℕ} (hN : 1 ≤ N) {kDeg : ℕ → ℕ} {ε : ℝ} {σ_t σ_a : T3 → ℝ} {f : T3 → S2 → ℝ}
    (h : RTEStandingAssumptions ε σ_t σ_a f)
    (D : Fin 3 → Matrix (Fin (pnDim N)) (Fin (pnDim N)) ℝ)
    (hD_psd : ∀ i : Fin 3, (D i).PosSemidef)
    (v₀ : continuousPeriodicSubmodule T kind (kDeg 0)) :
    let u := dgSolution T kind N kDeg h D hD_psd
    ∑ K : T.Cell,
      (-(∑ i : Fin 3, ∫ x in T.cellOpen K,
          ((currentVecDG hN ε u i).cellPoly K : E3 → ℝ) x *
            ((partialDerivBroken i v₀.1).cellPoly K : E3 → ℝ) x) +
        ∫ x in T.cellOpen K,
          σ_a (toUnitAddTorus x) * ((scalarFluxDG u).cellPoly K : E3 → ℝ) x *
            (v₀.1.cellPoly K : E3 → ℝ) x) =
      (4 * Real.pi) * ∑ K : T.Cell, ∫ x in T.cellOpen K,
        angularAvg (f (toUnitAddTorus x)) * (v₀.1.cellPoly K : E3 → ℝ) x := by
  intro u
  let w0 : BrokenPoly T kind (kDeg (modeDeg (0 : Fin (pnDim N)))) :=
    liftBrokenPoly (le_of_eq (congrArg kDeg (modeDeg_zero N)).symm) v₀.1
  let w : BrokenPNPoly T kind N kDeg := ε⁻¹ • BrokenPNPoly.single 0 w0
  have heq := dgBilinear_dgSolution_eq T kind N kDeg h D hD_psd w
  rw [dgBilinear_apply, dgRhs_apply] at heq
  have hfacet :
      ∑ K : T.Cell, ∑ j : T.facetIdx K, ∫ x in T.facet K j,
        upwindFlux N D (T.normal K j) (u.facetAvgVec K j x) (u.facetJumpVec K j x) ⬝ᵥ
          w.traceMinusVec K j x ∂μHE[2] = 0 := by
    let G : Fin 1 → ∀ K : T.Cell, T.facetIdx K → E3 → ℝ := fun _ K j x ↦
      ε⁻¹ * upwindFlux N D (T.normal K j) (u.facetAvgVec K j x) (u.facetJumpVec K j x) 0
    have hG_cont : ∀ (_ : Fin 1) K j, Continuous (G 0 K j) := fun _ K j ↦ by
      simp only [G, upwindFlux_apply, Matrix.mulVec, dotProduct]
      refine continuous_const.mul ((continuous_finsetSum _ fun i _ ↦ continuous_const.mul
        (continuous_finsetSum _ fun b _ ↦ continuous_const.mul ?_)).sub
        (continuous_finsetSum _ fun i _ ↦ continuous_const.mul
          (continuous_finsetSum _ fun b _ ↦ continuous_const.mul ?_)))
      · simpa only [BrokenPNPoly.facetAvgVec_apply] using continuous_facetAvg (u.comp b) K j
      · simpa only [BrokenPNPoly.facetJumpVec_apply] using continuous_facetJump (u.comp b) K j
    have hG_anti : ∀ (_ : Fin 1) K j, ∀ x ∈ T.facet K j,
        G 0 (T.partner K j).1 (T.partner K j).2 (x + intShiftE3 (T.shift K j)) = -G 0 K j x := by
      intro _ K j x _; dsimp only [G]
      simp only [upwindFlux_apply, Matrix.mulVec, dotProduct, BrokenPNPoly.facetAvgVec_apply,
        BrokenPNPoly.facetJumpVec_apply, facetAvg_partner, facetJump_partner, T.normal_partner K j,
        PiLp.neg_apply, abs_neg, neg_mul, Finset.sum_neg_distrib, mul_neg]; ring
    have hv0_jmp : ∀ (_ : Fin 1) K j, ∀ x ∈ T.facet K j, facetJump v₀.1 K j x = 0 :=
      fun _ K j x hx ↦ (isContinuousPeriodic_iff_facetJump_eq_zero v₀.1).mp
        (mem_continuousPeriodicSubmodule_iff.mp v₀.2) K j x hx
    rw [← sum_facet_continuous_vanishing (fun _ : Fin 1 ↦ v₀.1) hv0_jmp G hG_cont hG_anti]
    refine Finset.sum_congr rfl fun K _ ↦ Finset.sum_congr rfl fun j _ ↦
      setIntegral_congr_fun (T.measurableSet_facet K j) fun x _ ↦ ?_
    simp only [dotProduct, Fintype.sum_unique, G, w, BrokenPNPoly.traceMinusVec_apply,
      comp_smul, traceMinus_smul]
    rw [Finset.sum_eq_single 0]
    · simp only [BrokenPNPoly.comp_single_self, w0, traceMinus_liftBrokenPoly]; ring
    · intro a _ ha; simp [BrokenPNPoly.comp_single_of_ne ha]
    · intro h0; exact absurd (Finset.mem_univ 0) h0
  have hgrad :
      ∑ K : T.Cell, ∑ i : Fin 3,
        ∫ x in T.cellOpen K, (fluxMat N i).mulVec (u.evalVec K x) ⬝ᵥ w.partialDerivVec i K x =
      (Real.sqrt (4 * Real.pi))⁻¹ * ∑ K : T.Cell, ∑ i : Fin 3,
        ∫ x in T.cellOpen K, ((currentVecDG hN ε u i).cellPoly K : E3 → ℝ) x *
          ((partialDerivBroken i v₀.1).cellPoly K : E3 → ℝ) x := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun K _ ↦ ?_
    have hcell (x : E3) :
        ∑ i : Fin 3, (fluxMat N i).mulVec (u.evalVec K x) ⬝ᵥ w.partialDerivVec i K x =
          (Real.sqrt (4 * Real.pi))⁻¹ * ∑ i : Fin 3,
            ((currentVecDG hN ε u i).cellPoly K : E3 → ℝ) x *
              ((partialDerivBroken i v₀.1).cellPoly K : E3 → ℝ) x := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [dotProduct]; rw [Finset.sum_eq_single 0]
      · have hderiv : w.partialDerivVec i K x 0 =
            ε⁻¹ * ((partialDerivBroken i v₀.1).cellPoly K : E3 → ℝ) x := by
          simp only [w, BrokenPNPoly.partialDerivVec_apply, comp_smul,
            BrokenPNPoly.comp_single_self, map_smul, cellPoly_smul,
            Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, w0,
            partialDerivBroken_liftBrokenPoly_apply]
        have hflux_l1 : (fluxMat N i).mulVec (u.evalVec K x) 0 =
            ∑ m : Fin 3, fluxMat N i 0 (l1Idx N hN m) *
              ((u.comp (l1Idx N hN m)).cellPoly K : E3 → ℝ) x := by
          simp only [Matrix.mulVec, dotProduct, BrokenPNPoly.evalVec_apply]
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.image (l1Idx N hN) Finset.univ))]
          · exact Finset.sum_image fun m₁ _ m₂ _ h ↦ l1Idx_injective hN h
          · intro b _ hb
            have hdeg : modeDeg b ≠ 1 := fun h1 ↦ by
              obtain ⟨m, rfl⟩ := eq_l1Idx_of_modeDeg_eq_one hN h1
              exact hb (Finset.mem_image_of_mem _ (Finset.mem_univ m))
            rw [fluxMat_block_tridiag i (by rw [modeDeg_zero]; omega), zero_mul]
        have hu_l1 (m : Fin 3) : ((u.comp (l1Idx N hN m)).cellPoly K : E3 → ℝ) x =
            Real.sqrt (3 / (4 * Real.pi)) * ε *
              (permMatPᵀ *ᵥ fun i' ↦ ((currentVecDG hN ε u i').cellPoly K : E3 → ℝ) x) m :=
          comp_l1Idx_eq_mul_permMatP_transpose_currentVecDG hN h.eps_pos.ne' u m K x
        rw [hderiv, hflux_l1]
        simp_rw [hu_l1, show ∀ m : Fin 3,
          fluxMat N i 0 (l1Idx N hN m) * (Real.sqrt (3 / (4 * Real.pi)) * ε *
            (permMatPᵀ *ᵥ fun i' ↦ ((currentVecDG hN ε u i').cellPoly K : E3 → ℝ) x) m) =
          (Real.sqrt (3 / (4 * Real.pi)) * ε) * (fluxMat N i 0 (l1Idx N hN m) *
            (permMatPᵀ *ᵥ fun i' ↦ ((currentVecDG hN ε u i').cellPoly K : E3 → ℝ) x) m)
          by intro m; ring, ← Finset.mul_sum, sum_fluxMat_zero_l1_mul_permMatP_transpose hN i]
        have hconst : Real.sqrt (3 / (4 * Real.pi)) * (Real.sqrt 3)⁻¹ =
            (Real.sqrt (4 * Real.pi))⁻¹ := by
          have h3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
          have h4pi : Real.sqrt (4 * Real.pi) ≠ 0 :=
            (Real.sqrt_pos.mpr (mul_pos (by norm_num) Real.pi_pos)).ne'
          rw [Real.sqrt_div (by positivity)]; field_simp [h3, h4pi]
        have hε_ne := h.eps_pos.ne'
        calc Real.sqrt (3 / (4 * Real.pi)) * ε *
              ((Real.sqrt 3)⁻¹ * ((currentVecDG hN ε u i).cellPoly K : E3 → ℝ) x) *
              (ε⁻¹ * ((partialDerivBroken i v₀.1).cellPoly K : E3 → ℝ) x)
            = (Real.sqrt (3 / (4 * Real.pi)) * (Real.sqrt 3)⁻¹) * (ε * ε⁻¹) *
                (((currentVecDG hN ε u i).cellPoly K : E3 → ℝ) x *
                ((partialDerivBroken i v₀.1).cellPoly K : E3 → ℝ) x) := by ring
          _ = _ := by rw [hconst, mul_inv_cancel₀ hε_ne, mul_one]
      · intro b _ hb; simp [w, hb]
      · intro h0; exact absurd (Finset.mem_univ 0) h0
    have hint_L (i : Fin 3) : IntegrableOn (fun x ↦
        (fluxMat N i).mulVec (u.evalVec K x) ⬝ᵥ w.partialDerivVec i K x) (T.cellOpen K) volume :=
      integrableOn_cellOpen_of_continuous K (by
        simp only [dotProduct, Matrix.mulVec, BrokenPNPoly.evalVec_apply,
          BrokenPNPoly.partialDerivVec_apply]
        refine continuous_finsetSum _ fun a _ ↦ (continuous_finsetSum _ fun b _ ↦ ?_).mul ?_
        · exact continuous_const.mul
            (contDiff_of_mem_localPolySpace ((u.comp b).cellPoly K).2).continuous
        · exact (contDiff_of_mem_localPolySpace
            ((partialDerivBroken i (w.comp a)).cellPoly K).2).continuous)
    rw [← integral_finsetSum Finset.univ fun i _ ↦ hint_L i,
      setIntegral_congr_fun (T.measurableSet_cellOpen K) fun x _ ↦ hcell x,
      integral_const_mul, ← integral_finsetSum Finset.univ fun i _ ↦
        integrableOn_cellPoly_mul_aux K (currentVecDG hN ε u i) (partialDerivBroken i v₀.1)]
  have h4pi : Real.sqrt (4 * Real.pi) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos (by norm_num) Real.pi_pos)).ne'
  have hreact :
      ∑ K : T.Cell, ∫ x in T.cellOpen K,
        (matQ N ε (σ_t (toUnitAddTorus x)) (σ_a (toUnitAddTorus x))).mulVec (u.evalVec K x) ⬝ᵥ
          w.evalVec K x =
      (Real.sqrt (4 * Real.pi))⁻¹ * ∑ K : T.Cell, ∫ x in T.cellOpen K,
        σ_a (toUnitAddTorus x) * ((scalarFluxDG u).cellPoly K : E3 → ℝ) x *
          (v₀.1.cellPoly K : E3 → ℝ) x := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun K _ ↦ ?_; rw [← integral_const_mul]
    refine setIntegral_congr_fun (T.measurableSet_cellOpen K) fun x _ ↦ ?_
    simp only [dotProduct, Matrix.mulVec_diagonal, matQ_eq_diagonal]
    rw [Finset.sum_eq_single 0]
    · simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, ↓reduceIte, BrokenPNPoly.evalVec_apply,
        w, comp_smul, BrokenPNPoly.comp_single_self, cellPoly_smul, Submodule.coe_smul_of_tower,
        Pi.smul_apply, smul_eq_mul, w0, cellPoly_liftBrokenPoly_apply, cellPoly_scalarFluxDG_apply]
      have hε_ne := h.eps_pos.ne'; field_simp [h4pi, hε_ne]
    · intro b _ hb; simp [w, hb]
    · intro h0; exact absurd (Finset.mem_univ 0) h0
  have hrhs_eq :
      ε * ∑ K : T.Cell, ∫ x in T.cellOpen K,
        (fun a ↦ pnMomentF N f a (toUnitAddTorus x)) ⬝ᵥ w.evalVec K x =
      Real.sqrt (4 * Real.pi) * ∑ K : T.Cell, ∫ x in T.cellOpen K,
        angularAvg (f (toUnitAddTorus x)) * (v₀.1.cellPoly K : E3 → ℝ) x := by
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun K _ ↦ ?_
    rw [← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun (T.measurableSet_cellOpen K) fun x _ ↦ ?_
    simp only [dotProduct]; rw [Finset.sum_eq_single 0]
    · simp only [pnMomentF_zero, w, BrokenPNPoly.evalVec_apply, comp_smul,
        BrokenPNPoly.comp_single_self, cellPoly_smul, Submodule.coe_smul_of_tower, Pi.smul_apply,
        smul_eq_mul, w0, cellPoly_liftBrokenPoly_apply]
      have hε_ne := h.eps_pos.ne'; field_simp [hε_ne]
    · intro b _ hb; simp [w, hb]
    · intro h0; exact absurd (Finset.mem_univ 0) h0
  rw [hfacet, zero_sub, hgrad, hreact, hrhs_eq] at heq
  have hmul := congrArg (fun z ↦ Real.sqrt (4 * Real.pi) * z) heq
  have hsq : Real.sqrt (4 * Real.pi) * Real.sqrt (4 * Real.pi) = 4 * Real.pi :=
    Real.mul_self_sqrt (by positivity)
  rw [mul_add, mul_neg, ← mul_assoc, ← mul_assoc, ← mul_assoc,
    mul_inv_cancel₀ h4pi, one_mul, one_mul, hsq] at hmul
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]; exact hmul

private def testVecL1 {T : PeriodicPolyhedralPartition} {kind : PolyElementKind}
    {N : ℕ} (hN : 1 ≤ N) {kDeg : ℕ → ℕ} (v₁ : Fin 3 → BrokenPoly T kind (kDeg 1)) :
    BrokenPNPoly T kind N kDeg :=
  ∑ m : Fin 3, BrokenPNPoly.single (l1Idx N hN m)
    (liftBrokenPoly (le_of_eq (congrArg kDeg (modeDeg_l1Idx hN m)).symm)
      (∑ p : Fin 3, permMatP p m • v₁ p))

private lemma comp_testVecL1_l1Idx {T : PeriodicPolyhedralPartition} {kind : PolyElementKind}
    {N : ℕ} (hN : 1 ≤ N) {kDeg : ℕ → ℕ} (v₁ : Fin 3 → BrokenPoly T kind (kDeg 1)) (m : Fin 3) :
    (testVecL1 hN v₁).comp (l1Idx N hN m) =
      liftBrokenPoly (le_of_eq (congrArg kDeg (modeDeg_l1Idx hN m)).symm)
        (∑ p : Fin 3, permMatP p m • v₁ p) := by
  simp only [testVecL1, comp_sum_eq]
  rw [Finset.sum_eq_single m]
  · simp
  · intro m' _ hm'; exact BrokenPNPoly.comp_single_of_ne ((l1Idx_injective hN).ne hm'.symm) _
  · intro hm; exact absurd (Finset.mem_univ m) hm

private lemma comp_testVecL1_of_ne {T : PeriodicPolyhedralPartition} {kind : PolyElementKind}
    {N : ℕ} (hN : 1 ≤ N) {kDeg : ℕ → ℕ} (v₁ : Fin 3 → BrokenPoly T kind (kDeg 1))
    {a : Fin (pnDim N)} (ha : ∀ m : Fin 3, a ≠ l1Idx N hN m) :
    (testVecL1 hN v₁).comp a = 0 := by
  simp only [testVecL1, comp_sum_eq]
  exact Finset.sum_eq_zero fun m _ ↦ BrokenPNPoly.comp_single_of_ne (ha m) _

private lemma permMatP_bilinear_sum (A B : Fin 3 → ℝ) :
    ∑ m : Fin 3, (∑ i : Fin 3, permMatPᵀ m i * A i) * (∑ p : Fin 3, permMatP p m * B p) =
      ∑ i : Fin 3, A i * B i := by
  have h1 (m : Fin 3) : ∑ i : Fin 3, permMatPᵀ m i * A i = (permMatPᵀ *ᵥ A) m := rfl
  have h2 (m : Fin 3) : ∑ p : Fin 3, permMatP p m * B p = (permMatPᵀ *ᵥ B) m := by
    simp [Matrix.mulVec, dotProduct]
  simp_rw [h1, h2, permMatP_transpose_mulVec_coord, Fin.sum_univ_three]; simp; ring

private lemma sum_fin3_swap (f : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    (∑ i : Fin 3, ∑ m : Fin 3, ∑ p : Fin 3, f i m p) =
      ∑ p : Fin 3, ∑ i : Fin 3, ∑ m : Fin 3, f i m p := by
  simp only [Fin.sum_univ_three]; ring

private lemma prelimit_eq_b_operator (T : PeriodicPolyhedralPartition) (kind : PolyElementKind)
    {N : ℕ} (hN : 1 ≤ N) (kDeg : ℕ → ℕ)
    (D : Fin 3 → Matrix (Fin (pnDim N)) (Fin (pnDim N)) ℝ)
    (v₁ : Fin 3 → BrokenPoly T kind (kDeg 1)) :
    let w₁ : BrokenPNPoly T kind N kDeg := testVecL1 hN v₁
    ∃ F_fg : BrokenPNPoly T kind N kDeg →L[ℝ] ℝ,
      (∀ {ε : ℝ} {σ_t σ_a : T3 → ℝ} {f : T3 → S2 → ℝ}
        (h : RTEStandingAssumptions ε σ_t σ_a f)
        (hD_psd : ∀ i : Fin 3, (D i).PosSemidef),
        let u := dgSolution T kind N kDeg h D hD_psd
        Real.sqrt (4 * Real.pi / 3) * F_fg u +
          ∑ K : T.Cell, ∫ x in T.cellOpen K, σ_t (toUnitAddTorus x) *
            ∑ i : Fin 3, ((currentVecDG hN ε u i).cellPoly K : E3 → ℝ) x *
              ((v₁ i).cellPoly K : E3 → ℝ) x =
          Real.sqrt (4 * Real.pi / 3) * dgRhs T kind N kDeg ε f h.source_memLp_two w₁) ∧
      (∀ u0 : BrokenPNPoly T kind N kDeg,
        (∀ a : Fin (pnDim N), a ≠ 0 → u0.comp a = 0) →
        IsContinuousPeriodic (scalarFluxDG u0) →
        Real.sqrt (4 * Real.pi / 3) * F_fg u0 =
          ∑ K : T.Cell, (1 / 3 : ℝ) * ∑ i : Fin 3, ∫ x in T.cellOpen K,
            ((partialDerivBroken i (scalarFluxDG u0)).cellPoly K : E3 → ℝ) x *
              ((v₁ i).cellPoly K : E3 → ℝ) x) := by
  intro w₁
  have hw_m (m : Fin 3) : w₁.comp (l1Idx N hN m) =
      liftBrokenPoly (le_of_eq (congrArg kDeg (modeDeg_l1Idx hN m)).symm)
        (∑ p : Fin 3, permMatP p m • v₁ p) :=
    comp_testVecL1_l1Idx hN v₁ m
  have hw_ne (a : Fin (pnDim N)) (ha : a ∉ Finset.image (l1Idx N hN) Finset.univ) :
      w₁.comp a = 0 :=
    comp_testVecL1_of_ne hN v₁ fun m h ↦ ha (Finset.mem_image.mpr ⟨m, Finset.mem_univ m, h.symm⟩)
  let F_fg : BrokenPNPoly T kind N kDeg →L[ℝ] ℝ :=
    (dgBilinear T kind N kDeg 1 0 0 MemLp.zero MemLp.zero D).flip w₁
  have hF_fg (z : BrokenPNPoly T kind N kDeg) :
      F_fg z =
        (∑ K : T.Cell, ∑ j : T.facetIdx K, ∫ x in T.facet K j,
          upwindFlux N D (T.normal K j) (z.facetAvgVec K j x) (z.facetJumpVec K j x) ⬝ᵥ
            w₁.traceMinusVec K j x ∂μHE[2]) -
        (∑ K : T.Cell, ∑ i : Fin 3, ∫ x in T.cellOpen K,
          (fluxMat N i).mulVec (z.evalVec K x) ⬝ᵥ w₁.partialDerivVec i K x) := by
    dsimp [F_fg]; rw [dgBilinear_apply]; simp [matQ_eq_diagonal]
  refine ⟨F_fg, fun {ε} {σ_t σ_a} {f} h hD_psd ↦ ?_, fun u0 hu0 hper ↦ ?_⟩
  · intro u
    have heq := dgBilinear_dgSolution_eq T kind N kDeg h D hD_psd w₁
    rw [dgBilinear_apply, ← hF_fg u] at heq
    have hreact :
        ∑ K : T.Cell, ∫ x in T.cellOpen K,
          (matQ N ε (σ_t (toUnitAddTorus x)) (σ_a (toUnitAddTorus x))).mulVec (u.evalVec K x) ⬝ᵥ
            w₁.evalVec K x =
        Real.sqrt (3 / (4 * Real.pi)) * ∑ K : T.Cell, ∫ x in T.cellOpen K,
          σ_t (toUnitAddTorus x) * ∑ i : Fin 3, ((currentVecDG hN ε u i).cellPoly K : E3 → ℝ) x *
            ((v₁ i).cellPoly K : E3 → ℝ) x := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun K _ ↦ ?_; rw [← integral_const_mul]
      refine setIntegral_congr_fun (T.measurableSet_cellOpen K) fun x _ ↦ ?_
      simp only [dotProduct, Matrix.mulVec_diagonal, matQ_eq_diagonal, BrokenPNPoly.evalVec_apply]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.image (l1Idx N hN) Finset.univ))]
      · rw [Finset.sum_image fun m₁ _ m₂ _ hm ↦ l1Idx_injective hN hm]
        have hterm (m : Fin 3) :
            (if (l1Idx N hN m).1 = 0 then ε * σ_a (toUnitAddTorus x)
              else σ_t (toUnitAddTorus x) / ε) *
              ((u.comp (l1Idx N hN m)).cellPoly K : E3 → ℝ) x *
              ((w₁.comp (l1Idx N hN m)).cellPoly K : E3 → ℝ) x =
            (σ_t (toUnitAddTorus x) * Real.sqrt (3 / (4 * Real.pi))) *
              ((∑ i : Fin 3, permMatPᵀ m i * ((currentVecDG hN ε u i).cellPoly K : E3 → ℝ) x) *
                (∑ p : Fin 3, permMatP p m * ((v₁ p).cellPoly K : E3 → ℝ) x)) := by
          have hne0 : (l1Idx N hN m).1 ≠ 0 := fun h0 ↦ l1Idx_ne_zero hN m (Fin.ext h0)
          rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hne0),
            comp_l1Idx_eq_mul_permMatP_transpose_currentVecDG hN h.eps_pos.ne' u m K x,
            hw_m m, cellPoly_liftBrokenPoly_apply, cellPoly_sum]
          simp only [cellPoly_smul, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul]
          have hε_ne := h.eps_pos.ne'; field_simp [hε_ne]
        simp_rw [hterm, ← Finset.mul_sum, permMatP_bilinear_sum]; ring
      · intro a _ ha; simp [hw_ne a ha]
    have hprod : Real.sqrt (4 * Real.pi / 3) * Real.sqrt (3 / (4 * Real.pi)) = 1 := by
      rw [← Real.sqrt_mul (by positivity)]
      have hpi := Real.pi_ne_zero
      rw [show 4 * Real.pi / 3 * (3 / (4 * Real.pi)) = 1 by field_simp [hpi], Real.sqrt_one]
    rw [hreact] at heq
    have hmul' := congrArg (fun z ↦ Real.sqrt (4 * Real.pi / 3) * z) heq
    rw [mul_add, ← mul_assoc, hprod, one_mul] at hmul'; exact hmul'
  · have hjmp0 : ∀ K j, ∀ x ∈ T.facet K j, facetJump (u0.comp 0) K j x = 0 := by
      rw [← isContinuousPeriodic_iff_facetJump_eq_zero, ← isContinuousPeriodic_liftBrokenPoly_iff
        (le_of_eq (congrArg kDeg (modeDeg_zero N)))]
      rwa [← mem_continuousPeriodicSubmodule_iff,
        ← (continuousPeriodicSubmodule T kind (kDeg 0)).smul_mem_iff
          (Real.sqrt_pos.mpr (mul_pos (by norm_num : (0 : ℝ) < 4) Real.pi_pos)).ne',
        mem_continuousPeriodicSubmodule_iff, ← scalarFluxDG_def]
    have hfacet_u0 :
        ∑ K : T.Cell, ∑ j : T.facetIdx K, ∫ x in T.facet K j,
          upwindFlux N D (T.normal K j) (u0.facetAvgVec K j x) (u0.facetJumpVec K j x) ⬝ᵥ
            w₁.traceMinusVec K j x ∂μHE[2] =
        ∑ K : T.Cell, ∑ i : Fin 3, ∑ m : Fin 3, fluxMat N i (l1Idx N hN m) 0 *
          ∑ j : T.facetIdx K, (T.normal K j) i * ∫ x in T.facet K j,
            traceMinus (u0.comp 0) K j x * traceMinus (w₁.comp (l1Idx N hN m)) K j x ∂μHE[2] := by
      have hfac_eq (K : T.Cell) (j : T.facetIdx K) :
          ∫ x in T.facet K j,
            upwindFlux N D (T.normal K j) (u0.facetAvgVec K j x) (u0.facetJumpVec K j x) ⬝ᵥ
              w₁.traceMinusVec K j x ∂μHE[2] =
          ∑ i : Fin 3, (T.normal K j) i * ∑ m : Fin 3, fluxMat N i (l1Idx N hN m) 0 *
            ∫ x in T.facet K j, traceMinus (u0.comp 0) K j x *
              traceMinus (w₁.comp (l1Idx N hN m)) K j x ∂μHE[2] := by
        have hint (i m : Fin 3) : IntegrableOn (fun x ↦ (T.normal K j) i *
            (fluxMat N i (l1Idx N hN m) 0 * (traceMinus (u0.comp 0) K j x *
              traceMinus (w₁.comp (l1Idx N hN m)) K j x))) (T.facet K j) μHE[2] :=
          integrableOn_facet_of_continuous K j (continuous_const.mul (continuous_const.mul
            ((continuous_traceMinus (u0.comp 0) K j).mul
              (continuous_traceMinus (w₁.comp (l1Idx N hN m)) K j))))
        have hpt : Set.EqOn
            (fun x ↦ upwindFlux N D (T.normal K j) (u0.facetAvgVec K j x)
              (u0.facetJumpVec K j x) ⬝ᵥ w₁.traceMinusVec K j x)
            (fun x ↦ ∑ i : Fin 3, ∑ m : Fin 3, (T.normal K j) i *
              (fluxMat N i (l1Idx N hN m) 0 *
                (traceMinus (u0.comp 0) K j x * traceMinus (w₁.comp (l1Idx N hN m)) K j x)))
            (T.facet K j) := fun x hx ↦ by
          have hjvec : u0.facetJumpVec K j x = 0 := by
            ext a; by_cases ha : a = 0
            · subst ha; simp [hjmp0 K j x hx]
            · simp [hu0 a ha]
          have havg0 (b : Fin (pnDim N)) : u0.facetAvgVec K j x b =
              if b = 0 then traceMinus (u0.comp 0) K j x else 0 := by
            by_cases hb : b = 0
            · subst hb
              have hpm : tracePlus (u0.comp 0) K j x = traceMinus (u0.comp 0) K j x :=
                sub_eq_zero.mp (by simpa [facetJump_def] using hjmp0 K j x hx)
              simp [facetAvg_def, hpm]; ring
            · simp [hb, facetAvg_def, hu0 b hb]
          simp only [dotProduct, upwindFlux_apply, hjvec, Pi.zero_apply, Matrix.mulVec,
            mul_zero, Finset.sum_const_zero, sub_zero]
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.image (l1Idx N hN) Finset.univ))]
          · rw [Finset.sum_image fun m₁ _ m₂ _ hm ↦ l1Idx_injective hN hm, Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [Finset.sum_eq_single 0]
            · simp only [havg0 0, ↓reduceIte, BrokenPNPoly.traceMinusVec_apply]; ring
            · intro b _ hb; rw [havg0 b, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hb), mul_zero]
            · intro h0; exact absurd (Finset.mem_univ 0) h0
          · intro a _ ha; simp [hw_ne a ha]
        rw [setIntegral_congr_fun (T.measurableSet_facet K j) hpt,
          integral_finsetSum Finset.univ fun i _ ↦
            integrable_finsetSum Finset.univ fun m _ ↦ hint i m]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_finsetSum Finset.univ fun m _ ↦ hint i m, Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ ↦ by rw [integral_const_mul, integral_const_mul]
      simp_rw [hfac_eq]; refine Finset.sum_congr rfl fun K _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hgrad_u0 :
        ∑ K : T.Cell, ∑ i : Fin 3, ∫ x in T.cellOpen K,
          (fluxMat N i).mulVec (u0.evalVec K x) ⬝ᵥ w₁.partialDerivVec i K x =
        ∑ K : T.Cell, ∑ i : Fin 3, ∑ m : Fin 3, fluxMat N i (l1Idx N hN m) 0 *
          ∫ x in T.cellOpen K, ((u0.comp 0).cellPoly K : E3 → ℝ) x *
            ((partialDerivBroken i (w₁.comp (l1Idx N hN m))).cellPoly K : E3 → ℝ) x := by
      refine Finset.sum_congr rfl fun K _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      have hint (m : Fin 3) : IntegrableOn (fun x ↦ fluxMat N i (l1Idx N hN m) 0 *
          (((u0.comp 0).cellPoly K : E3 → ℝ) x *
            ((partialDerivBroken i (w₁.comp (l1Idx N hN m))).cellPoly K : E3 → ℝ) x))
          (T.cellOpen K) volume :=
        (integrableOn_cellPoly_mul_aux K (u0.comp 0)
          (partialDerivBroken i (w₁.comp (l1Idx N hN m)))).const_mul _
      have hpt : (fun x ↦ (fluxMat N i).mulVec (u0.evalVec K x) ⬝ᵥ w₁.partialDerivVec i K x) =
          fun x ↦ ∑ m : Fin 3, fluxMat N i (l1Idx N hN m) 0 *
            (((u0.comp 0).cellPoly K : E3 → ℝ) x *
              ((partialDerivBroken i (w₁.comp (l1Idx N hN m))).cellPoly K : E3 → ℝ) x) := by
        ext x; simp only [dotProduct, Matrix.mulVec, BrokenPNPoly.evalVec_apply,
          BrokenPNPoly.partialDerivVec_apply]
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.image (l1Idx N hN) Finset.univ))]
        · rw [Finset.sum_image fun m₁ _ m₂ _ hm ↦ l1Idx_injective hN hm]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Finset.sum_eq_single 0]
          · ring
          · intro b _ hb; simp [hu0 b hb]
          · intro h0; exact absurd (Finset.mem_univ 0) h0
        · intro a _ ha; simp [hw_ne a ha]
      rw [hpt, integral_finsetSum Finset.univ fun m _ ↦ hint m]
      exact Finset.sum_congr rfl fun m _ ↦ integral_const_mul _ _
    have hflm_val : F_fg u0 = ∑ K : T.Cell, ∑ i : Fin 3, ∑ m : Fin 3, fluxMat N i (l1Idx N hN m) 0 *
        ∫ x in T.cellOpen K, ((partialDerivBroken i (u0.comp 0)).cellPoly K : E3 → ℝ) x *
          ((w₁.comp (l1Idx N hN m)).cellPoly K : E3 → ℝ) x := by
      rw [hF_fg u0, hfacet_u0, hgrad_u0, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun K _ ↦ ?_
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← mul_sub]; congr 1
      have hibp := T.setIntegral_cell_mul_fderiv_apply K
        ((contDiff_of_mem_localPolySpace ((u0.comp 0).cellPoly K).2).of_le (by simp))
        ((contDiff_of_mem_localPolySpace
          ((w₁.comp (l1Idx N hN m)).cellPoly K).2).of_le (by simp))
        (EuclideanSpace.single i 1)
      have hinner (j : T.facetIdx K) :
          ⟪EuclideanSpace.single i (1 : ℝ), T.normal K j⟫ = (T.normal K j) i := by
        simp [EuclideanSpace.inner_single_left]
      simp_rw [hinner] at hibp
      simp only [traceMinus_def, cellPoly_partialDerivBroken_apply]; linarith
    rw [hflm_val, Finset.mul_sum]; refine Finset.sum_congr rfl fun K _ ↦ ?_
    let I_ip (i p : Fin 3) : ℝ := ∫ x in T.cellOpen K,
      ((partialDerivBroken i (u0.comp 0)).cellPoly K : E3 → ℝ) x * ((v₁ p).cellPoly K : E3 → ℝ) x
    have hw_int (i m : Fin 3) :
        ∫ x in T.cellOpen K, ((partialDerivBroken i (u0.comp 0)).cellPoly K : E3 → ℝ) x *
          ((w₁.comp (l1Idx N hN m)).cellPoly K : E3 → ℝ) x =
        ∑ p : Fin 3, permMatP p m * I_ip i p := by
      have hpt : (fun x ↦ ((partialDerivBroken i (u0.comp 0)).cellPoly K : E3 → ℝ) x *
          ((w₁.comp (l1Idx N hN m)).cellPoly K : E3 → ℝ) x) = fun x ↦ ∑ p : Fin 3, permMatP p m *
            (((partialDerivBroken i (u0.comp 0)).cellPoly K : E3 → ℝ) x *
              ((v₁ p).cellPoly K : E3 → ℝ) x) := by
        ext x; rw [hw_m m, cellPoly_liftBrokenPoly_apply, cellPoly_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        simp only [cellPoly_smul, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul]; ring
      rw [hpt, integral_finsetSum Finset.univ fun p _ ↦
        (integrableOn_cellPoly_mul_aux K (partialDerivBroken i (u0.comp 0)) (v₁ p)).const_mul _]
      exact Finset.sum_congr rfl fun p _ ↦ integral_const_mul _ _
    have hsum_K :
        ∑ i : Fin 3, ∑ m : Fin 3, fluxMat N i (l1Idx N hN m) 0 *
          ∫ x in T.cellOpen K, ((partialDerivBroken i (u0.comp 0)).cellPoly K : E3 → ℝ) x *
            ((w₁.comp (l1Idx N hN m)).cellPoly K : E3 → ℝ) x =
        (Real.sqrt 3)⁻¹ * ∑ p : Fin 3, I_ip p p := by
      simp_rw [hw_int, Finset.mul_sum]; rw [sum_fin3_swap]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have halign :
          (∑ i : Fin 3, ∑ m : Fin 3, fluxMat N i (l1Idx N hN m) 0 * (permMatP p m * I_ip i p)) =
          ∑ i : Fin 3, ∑ m : Fin 3, permMatP p m * fluxMat N i (l1Idx N hN m) 0 * I_ip i p :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
      rw [halign, sum_permMatP_mul_fluxMat_l1_zero hN p (fun i ↦ I_ip i p)]
    have hscale : Real.sqrt (4 * Real.pi / 3) * (Real.sqrt 3)⁻¹ =
        (1 / 3 : ℝ) * Real.sqrt (4 * Real.pi) := by
      have h3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num)]
      have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      field_simp [h3]; nlinarith [hsq]
    have hderiv_s (p : Fin 3) :
        Real.sqrt (4 * Real.pi) * I_ip p p =
          ∫ x in T.cellOpen K, ((partialDerivBroken p (scalarFluxDG u0)).cellPoly K : E3 → ℝ) x *
            ((v₁ p).cellPoly K : E3 → ℝ) x := by
      dsimp only [I_ip]; rw [← integral_const_mul]
      refine setIntegral_congr_fun (T.measurableSet_cellOpen K) fun x _ ↦ ?_
      rw [scalarFluxDG_def, map_smul, cellPoly_smul, Submodule.coe_smul_of_tower, Pi.smul_apply,
        smul_eq_mul, partialDerivBroken_liftBrokenPoly_apply]; ring
    rw [hsum_K, ← mul_assoc, hscale, mul_assoc, Finset.mul_sum]
    exact congrArg ((1 / 3 : ℝ) * ·) (Finset.sum_congr rfl fun p _ ↦ hderiv_s p)

/-- **Theorem 3.1 (`th:asym_lim`)**: for $N \ge 1$ under `RTEStandingAssumptions`, there exists
a unique solution $(\phi^{0,h}, \mathbf{J}^{0,h}) \in (C_0 \cap V^{h,k_0}) \times [V^{h,k_1}]^3$
to `IsDiffLimitSolution`, and the full DG scalar flux and current converge to it as
$\varepsilon \to 0^+$. -/
theorem existsUnique_asympLimit (T : PeriodicPolyhedralPartition) (kind : PolyElementKind)
    {N : ℕ} (hN : 1 ≤ N) (kDeg : ℕ → ℕ) {ε₀ : ℝ} {σ_t σ_a : T3 → ℝ}
    {f : T3 → S2 → ℝ} (h₀ : RTEStandingAssumptions ε₀ σ_t σ_a f) :
    ∃! p : continuousPeriodicSubmodule T kind (kDeg 0) ×
        (Fin 3 → BrokenPoly T kind (kDeg 1)),
      IsDiffLimitSolution T kind (kDeg 0) (kDeg 1) σ_t σ_a f p.1 p.2 ∧
      Tendsto (fun ε ↦ scalarFluxDG
        (dgSolutionEps T kind N kDeg h₀ (absFluxMat N) (absFluxMat_posSemidef N) ε))
        (𝓝[>] 0) (𝓝 p.1.1) ∧
      Tendsto (fun ε ↦ currentVecDG hN ε
        (dgSolutionEps T kind N kDeg h₀ (absFluxMat N) (absFluxMat_posSemidef N) ε))
        (𝓝[>] 0) (𝓝 p.2) := by
  let uEps := dgSolutionEps T kind N kDeg h₀ (absFluxMat N) (absFluxMat_posSemidef N)
  let JEps : ℝ → Fin 3 → BrokenPoly T kind (kDeg 1) := fun ε ↦ currentVecDG hN ε (uEps ε)
  let G : ℝ → BrokenPNPoly T kind N kDeg × (Fin 3 → BrokenPoly T kind (kDeg 1)) :=
    fun ε ↦ (uEps ε, JEps ε)
  obtain ⟨C_u, _, hbd_u⟩ := uniform_l2_bound_dgSolution T kind N kDeg h₀
    (absFluxMat N) (absFluxMat_posSemidef N)
  obtain ⟨C_J, _, hbd_J⟩ := uniform_bound_currentVecDG T kind hN kDeg h₀
    (absFluxMat N) (absFluxMat_posSemidef N)
  let K_ball : Set (BrokenPNPoly T kind N kDeg × (Fin 3 → BrokenPoly T kind (kDeg 1))) :=
    closedBall 0 C_u ×ˢ closedBall 0 C_J
  have hK_cpt : IsCompact K_ball := (isCompact_closedBall 0 C_u).prod (isCompact_closedBall 0 C_J)
  have hIoc : Set.Ioc 0 ε₀ ∈ 𝓝[>] (0 : ℝ) :=
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iic_mem_nhds h₀.eps_pos))
  have hG_mem : ∀ᶠ ε in 𝓝[>] (0 : ℝ), G ε ∈ K_ball := by
    filter_upwards [hIoc] with ε ⟨hε1, hε2⟩
    refine ⟨mem_closedBall_zero_iff.mpr ?_, mem_closedBall_zero_iff.mpr ?_⟩
    · dsimp only [G, uEps]; rw [dgSolutionEps_eq_of_mem h₀ _ _ hε1 hε2]; exact hbd_u hε1 hε2
    · dsimp only [G, JEps, uEps]; rw [dgSolutionEps_eq_of_mem h₀ _ _ hε1 hε2]; exact hbd_J hε1 hε2
  let sfLM : BrokenPNPoly T kind N kDeg →ₗ[ℝ] BrokenPoly T kind (kDeg 0) :=
    { toFun := scalarFluxDG, map_add' := scalarFluxDG_add, map_smul' := scalarFluxDG_smul }
  have hclust_sol : ∀ {u' : BrokenPNPoly T kind N kDeg}
      {J' : Fin 3 → BrokenPoly T kind (kDeg 1)},
      ClusterPt (u', J') (Filter.map G (𝓝[>] 0)) →
      ∃ φ' : continuousPeriodicSubmodule T kind (kDeg 0),
        φ'.1 = scalarFluxDG u' ∧ (∀ a : Fin (pnDim N), a ≠ 0 → u'.comp a = 0) ∧
        IsDiffLimitSolution T kind (kDeg 0) (kDeg 1) σ_t σ_a f φ' J' := by
    intro u' J' hc
    obtain ⟨hu'_comp, hper_u'⟩ :=
      isContinuousPeriodic_of_cluster hN h₀
        (clusterPt_comp_of_continuous (f := Prod.fst) hc continuous_fst)
    have hφ'_mem : scalarFluxDG u' ∈ continuousPeriodicSubmodule T kind (kDeg 0) := by
      rw [scalarFluxDG_def]
      exact (continuousPeriodicSubmodule T kind (kDeg 0)).smul_mem _
        (mem_continuousPeriodicSubmodule_iff.mpr hper_u')
    refine ⟨⟨scalarFluxDG u', hφ'_mem⟩, rfl, hu'_comp, fun v₀ ↦ ?_, fun v₁ ↦ ?_⟩
    · let L_a : BrokenPNPoly T kind N kDeg × (Fin 3 → BrokenPoly T kind (kDeg 1)) →ₗ[ℝ] ℝ :=
        (diffFormA_lm h₀.sigmaA_memLp_top v₀.1).comp (sfLM.prodMap LinearMap.id)
      let rhs_a : ℝ := (4 * Real.pi) * ∑ K : T.Cell, ∫ x in T.cellOpen K,
        angularAvg (f (toUnitAddTorus x)) * (v₀.1.cellPoly K : E3 → ℝ) x
      have ht_a : Tendsto (fun ε ↦ L_a (G ε)) (𝓝[>] 0) (𝓝 rhs_a) :=
        tendsto_const_nhds.congr' (by
          filter_upwards [hIoc] with ε ⟨hε1, hε2⟩
          have hpre := prelimit_eq_a hN (h₀.of_le hε1 hε2) (absFluxMat N)
            (absFluxMat_posSemidef N) v₀
          dsimp only [L_a, G, JEps, uEps, sfLM, diffFormA_lm]
          rw [dgSolutionEps_eq_of_mem h₀ _ _ hε1 hε2]; exact hpre.symm)
      have hc_a := clusterPt_comp_of_continuous hc (LinearMap.continuous_of_finiteDimensional L_a)
      exact eq_of_nhds_neBot (hc_a.neBot.mono (inf_le_inf_left _ ht_a))
    · obtain ⟨F_fg, hF_eps, hF_u0⟩ :=
        prelimit_eq_b_operator T kind hN kDeg (absFluxMat N) v₁
      let S_lm := diffFormB_react_lm h₀.sigmaT_memLp_top v₁
      let L_b : BrokenPNPoly T kind N kDeg × (Fin 3 → BrokenPoly T kind (kDeg 1)) → ℝ :=
        fun p ↦ Real.sqrt (4 * Real.pi / 3) * F_fg p.1 + S_lm p.2
      have hL_cont : Continuous L_b :=
        (continuous_const.mul (F_fg.continuous.comp continuous_fst)).add
          ((LinearMap.continuous_of_finiteDimensional S_lm).comp continuous_snd)
      let c_rhs : ℝ := Real.sqrt (4 * Real.pi / 3) * ∑ K : T.Cell, ∫ x in T.cellOpen K,
        (fun a ↦ pnMomentF N f a (toUnitAddTorus x)) ⬝ᵥ (testVecL1 hN v₁).evalVec K x
      have ht_b : Tendsto (fun ε ↦ L_b (G ε)) (𝓝[>] 0) (𝓝 0) := by
        have h0 : Tendsto (fun ε : ℝ ↦ ε * c_rhs) (𝓝[>] 0) (𝓝 0) := by
          simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).mul_const
            c_rhs
        refine h0.congr' ?_
        filter_upwards [hIoc] with ε ⟨hε1, hε2⟩
        have h1 := hF_eps (h₀.of_le hε1 hε2) (absFluxMat_posSemidef N)
        dsimp only at h1; rw [dgRhs_apply] at h1
        dsimp only [L_b, G, JEps, uEps, S_lm, diffFormB_react_lm, c_rhs]
        simp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [dgSolutionEps_eq_of_mem h₀ _ _ hε1 hε2, h1]; ring
      have hc_b := clusterPt_comp_of_continuous hc hL_cont
      have h0 := eq_of_nhds_neBot (hc_b.neBot.mono (inf_le_inf_left _ ht_b))
      dsimp [L_b, S_lm, diffFormB_react_lm] at h0
      rw [hF_u0 u' hu'_comp (mem_continuousPeriodicSubmodule_iff.mp hφ'_mem)] at h0
      rwa [← Finset.sum_add_distrib] at h0
  obtain ⟨⟨u0, J0⟩, _, hclust0⟩ :=
    hK_cpt.exists_clusterPt (Filter.le_principal_iff.mpr (mem_map.mpr hG_mem))
  obtain ⟨φ0, hφ0_eq, hu0_comp, hsol0⟩ := hclust_sol hclust0
  have hG_tendsto : Tendsto G (𝓝[>] 0) (𝓝 (u0, J0)) := by
    refine hK_cpt.tendsto_nhds_of_unique_mapClusterPt hG_mem fun ⟨u', J'⟩ _ hclust' ↦ ?_
    obtain ⟨φ', hφ'_eq, hu'_comp, hsol'⟩ := hclust_sol hclust'
    obtain ⟨hφ_eq, hJ_eq⟩ := isDiffLimitSolution_unique h₀.sigmaT_memLp_top h₀.sigmaA_memLp_top
      h₀.sigmaT_pos_ae h₀.sigmaA_pos_ae hsol' hsol0
    have hsf_eq : scalarFluxDG u' = scalarFluxDG u0 := by
      rw [← hφ'_eq, ← hφ0_eq]; exact congrArg Subtype.val hφ_eq
    have hu_eq : u' = u0 := by
      ext a K x; by_cases ha : a = 0
      · subst ha; rw [comp_zero_eq_inv_sqrt_mul_scalarFluxDG u',
          comp_zero_eq_inv_sqrt_mul_scalarFluxDG u0, hsf_eq]
      · simp [hu'_comp a ha, hu0_comp a ha]
    exact Prod.ext hu_eq hJ_eq
  refine ⟨⟨φ0, J0⟩, ⟨hsol0, ?_, ?_⟩, fun ⟨φ', J'⟩ ⟨hsol', _, _⟩ ↦ ?_⟩
  · have ht := (((LinearMap.continuous_of_finiteDimensional sfLM).comp
        continuous_fst).continuousAt.tendsto).comp hG_tendsto
    dsimp only; rw [hφ0_eq]; exact ht
  · simpa only [Function.comp_def, G] using
      continuous_snd.continuousAt.tendsto.comp hG_tendsto
  · obtain ⟨hφ, hJ⟩ := isDiffLimitSolution_unique h₀.sigmaT_memLp_top h₀.sigmaA_memLp_top
      h₀.sigmaT_pos_ae h₀.sigmaA_pos_ae hsol' hsol0
    exact Prod.ext hφ hJ

/-- Well-posedness of the limiting mixed diffusion system `IsDiffLimitSolution` for any
polynomial degrees $k_0, k_1 \in \mathbb{N}$ when $\sigma_{\mathrm{t}}, \sigma_{\mathrm{a}} \in
L^\infty(\mathbb{T}^3)$ are uniformly bounded below by positive constants and
$f \in L^2(\mathbb{T}^3 \times \mathbb{S}^2)$. -/
theorem existsUnique_diffLimitSolution (T : PeriodicPolyhedralPartition) (kind : PolyElementKind)
    (k₀ k₁ : ℕ) {σ_t σ_a : T3 → ℝ} {f : T3 → S2 → ℝ}
    (hσ_t : MemLp σ_t ⊤ volume) (hσ_a : MemLp σ_a ⊤ volume)
    (hσ_t_pos : ∃ σt_min > (0 : ℝ), ∀ᵐ y : T3 ∂volume, σt_min ≤ σ_t y)
    (hσ_a_pos : ∃ σa_min > (0 : ℝ), ∀ᵐ y : T3 ∂volume, σa_min ≤ σ_a y)
    (hf : MemLp (Function.uncurry f) 2 (volume.prod sphereMeas)) :
    ∃! p : continuousPeriodicSubmodule T kind k₀ × (Fin 3 → BrokenPoly T kind k₁),
      IsDiffLimitSolution T kind k₀ k₁ σ_t σ_a f p.1 p.2 := by
  obtain ⟨σt_min, ht_pos, ht_ae⟩ := hσ_t_pos
  obtain ⟨σa_min, ha_pos, ha_ae⟩ := hσ_a_pos
  let Ma : ℝ := (eLpNormEssSup σ_a volume).toReal + 1
  have ha_top : eLpNormEssSup σ_a volume ≠ ⊤ := by
    rw [← eLpNorm_exponent_top hσ_a.aestronglyMeasurable]; exact hσ_a.eLpNorm_lt_top.ne
  have hMa_pos : 0 < Ma := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg one_pos
  have hσa_le : ∀ᵐ y : T3 ∂volume, σ_a y ≤ Ma := by
    filter_upwards [eNorm_ae_le_eLpNormEssSup σ_a volume] with y hy
    have hnorm : |σ_a y| ≤ (eLpNormEssSup σ_a volume).toReal := by
      have htr := ENNReal.toReal_mono ha_top hy
      rwa [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] at htr
    exact (le_abs_self _).trans (by dsimp [Ma]; linarith)
  let ε₀ : ℝ := min (1 / 2) (Real.sqrt (σt_min / (2 * Ma)))
  have hε₀_pos : 0 < ε₀ := lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity))
  have hσs_ae : ∀ᵐ y : T3 ∂volume, σt_min / 2 ≤ sigmaScattEps σ_t σ_a ε₀ y := by
    have hε_sq : ε₀ ^ 2 ≤ σt_min / (2 * Ma) := by
      calc ε₀ ^ 2 ≤ (Real.sqrt (σt_min / (2 * Ma))) ^ 2 :=
            sq_le_sq' (by linarith [hε₀_pos, Real.sqrt_nonneg (σt_min / (2 * Ma))])
              (min_le_right _ _)
        _ = σt_min / (2 * Ma) := Real.sq_sqrt (by positivity)
    filter_upwards [ht_ae, ha_ae, hσa_le] with y hty hay hya
    simp only [sigmaScattEps_apply]
    have hmul : ε₀ ^ 2 * σ_a y ≤ (σt_min / (2 * Ma)) * Ma :=
      mul_le_mul hε_sq hya (ha_pos.le.trans hay) (by positivity)
    have hdiv : (σt_min / (2 * Ma)) * Ma = σt_min / 2 := by field_simp [hMa_pos.ne']
    linarith
  let hstand₀ : RTEStandingAssumptions ε₀ σ_t σ_a f :=
    { eps_pos := hε₀_pos
      eps_lt_one := (min_le_left _ _).trans_lt (by norm_num)
      sigmaT_memLp_top := hσ_t
      sigmaA_memLp_top := hσ_a
      sigmaS_pos_bound := ⟨σt_min / 2, by positivity, hσs_ae⟩
      sigmaA_pos_bound := ⟨σa_min, ha_pos, ha_ae⟩
      source_memLp_two := hf }
  let kDeg : ℕ → ℕ := fun ℓ ↦ if ℓ = 0 then k₀ else k₁
  obtain ⟨⟨φ₀, J₀⟩, ⟨hsol, _, _⟩, _⟩ := existsUnique_asympLimit T kind le_rfl kDeg hstand₀
  refine ⟨⟨φ₀, J₀⟩, hsol, fun ⟨φ', J'⟩ hsol' ↦ ?_⟩
  obtain ⟨hφ, hJ⟩ := isDiffLimitSolution_unique hσ_t hσ_a
    (ht_ae.mono fun _ hx ↦ ht_pos.trans_le hx) (ha_ae.mono fun _ hx ↦ ha_pos.trans_le hx)
    hsol' hsol
  exact Prod.ext hφ hJ

private def k0ModeCor : Fin 3 → ℤ := fun i ↦ if i = 0 then 1 else 0
private def cosModeCor (x : T3) : ℝ := (UnitAddTorus.mFourier (-k0ModeCor) x).re
private def sinModeCor (x : T3) : ℝ := (UnitAddTorus.mFourier (-k0ModeCor) x).im

private lemma cosModeCor_add_toUnitAddTorus (x : T3) (h : E3) :
    cosModeCor (x + toUnitAddTorus h) =
      cosModeCor x * Real.cos (2 * Real.pi * h 0) +
        sinModeCor x * Real.sin (2 * Real.pi * h 0) ∧
    sinModeCor (x + toUnitAddTorus h) =
      sinModeCor x * Real.cos (2 * Real.pi * h 0) -
        cosModeCor x * Real.sin (2 * Real.pi * h 0) := by
  have hmF : UnitAddTorus.mFourier (-k0ModeCor) (x + toUnitAddTorus h) =
      UnitAddTorus.mFourier (-k0ModeCor) x *
        UnitAddTorus.mFourier (-k0ModeCor) (toUnitAddTorus h) := by
    simp [UnitAddTorus.mFourier, AddCircle.toCircle_add, Finset.prod_mul_distrib]
  rw [MeasureTheory.mFourier_neg_toUnitAddTorus] at hmF
  have hinner : inner ℝ (intModeToEuclid k0ModeCor) h = h 0 := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      MeasureTheory.intModeToEuclid_apply, k0ModeCor]
  rw [hinner] at hmF
  have hexp : Complex.exp (-2 * Real.pi * Complex.I * (h 0 : ℂ)) =
      (Real.cos (2 * Real.pi * h 0) : ℂ) - (Real.sin (2 * Real.pi * h 0) : ℂ) * Complex.I := by
    rw [show (-2 : ℂ) * Real.pi * Complex.I * (h 0 : ℂ) =
      (-(2 * Real.pi * h 0 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    push_cast; ring
  rw [hexp] at hmF
  have hre := congrArg Complex.re hmF; have him := congrArg Complex.im hmF
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero] at hre him
  exact ⟨by simpa [cosModeCor, sinModeCor] using hre,
    by simpa [cosModeCor, sinModeCor, sub_eq_neg_add] using him⟩

private lemma cosModeCor_zero : cosModeCor 0 = 1 := by simp [cosModeCor, UnitAddTorus.mFourier]
private lemma sinModeCor_zero : sinModeCor 0 = 0 := by simp [sinModeCor, UnitAddTorus.mFourier]

private lemma cosModeCor_sq_add_sinModeCor_sq (x : T3) :
    cosModeCor x ^ 2 + sinModeCor x ^ 2 = 1 := by
  obtain ⟨h, rfl⟩ := isQuotientMap_toUnitAddTorus.surjective x
  have hadd := cosModeCor_add_toUnitAddTorus 0 h
  rw [zero_add, cosModeCor_zero, sinModeCor_zero] at hadd
  rw [hadd.1, hadd.2]; simp [Real.cos_sq_add_sin_sq]

private lemma torusFDeriv_cos_add_sin (x : T3) (i : Fin 3) :
    torusFDeriv cosModeCor x (EuclideanSpace.single i 1) =
      (if i = 0 then 2 * Real.pi * sinModeCor x else 0) ∧
    torusFDeriv sinModeCor x (EuclideanSpace.single i 1) =
      (if i = 0 then -(2 * Real.pi * cosModeCor x) else 0) := by
  have hcos_at : HasDerivAt (fun t : ℝ ↦ Real.cos (2 * Real.pi * t)) 0 0 := by
    have h1 := (Real.hasDerivAt_cos (2 * Real.pi * 0)).comp 0
      ((hasDerivAt_id (0 : ℝ)).const_mul (2 * Real.pi))
    exact h1.congr_deriv (by simp)
  have hsin_at : HasDerivAt (fun t : ℝ ↦ Real.sin (2 * Real.pi * t)) (2 * Real.pi) 0 := by
    have h1 := (Real.hasDerivAt_sin (2 * Real.pi * 0)).comp 0
      ((hasDerivAt_id (0 : ℝ)).const_mul (2 * Real.pi))
    exact h1.congr_deriv (by simp)
  have hc : HasFDerivAt (fun h : E3 ↦ cosModeCor (x + toUnitAddTorus h))
      ((2 * Real.pi * sinModeCor x) • (EuclideanSpace.proj (𝕜 := ℝ) 0)) 0 := by
    have h1d : HasDerivAt (fun t : ℝ ↦ cosModeCor x * Real.cos (2 * Real.pi * t) +
        sinModeCor x * Real.sin (2 * Real.pi * t)) (2 * Real.pi * sinModeCor x) 0 := by
      convert (hcos_at.const_mul (cosModeCor x)).add (hsin_at.const_mul (sinModeCor x)) using 1
      ring
    have hfun : (fun h : E3 ↦ cosModeCor (x + toUnitAddTorus h)) =
        (fun t : ℝ ↦ cosModeCor x * Real.cos (2 * Real.pi * t) +
          sinModeCor x * Real.sin (2 * Real.pi * t)) ∘ (EuclideanSpace.proj (𝕜 := ℝ) 0) :=
      funext fun h ↦ (cosModeCor_add_toUnitAddTorus x h).1
    rw [hfun]; exact h1d.comp_hasFDerivAt 0 ((EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt)
  have hs : HasFDerivAt (fun h : E3 ↦ sinModeCor (x + toUnitAddTorus h))
      ((-(2 * Real.pi * cosModeCor x)) • (EuclideanSpace.proj (𝕜 := ℝ) 0)) 0 := by
    have h1d : HasDerivAt (fun t : ℝ ↦ sinModeCor x * Real.cos (2 * Real.pi * t) -
        cosModeCor x * Real.sin (2 * Real.pi * t)) (-(2 * Real.pi * cosModeCor x)) 0 := by
      convert (hcos_at.const_mul (sinModeCor x)).sub (hsin_at.const_mul (cosModeCor x)) using 1
      ring
    have hfun : (fun h : E3 ↦ sinModeCor (x + toUnitAddTorus h)) =
        (fun t : ℝ ↦ sinModeCor x * Real.cos (2 * Real.pi * t) -
          cosModeCor x * Real.sin (2 * Real.pi * t)) ∘ (EuclideanSpace.proj (𝕜 := ℝ) 0) :=
      funext fun h ↦ (cosModeCor_add_toUnitAddTorus x h).2
    rw [hfun]; exact h1d.comp_hasFDerivAt 0 ((EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt)
  rw [MeasureTheory.torusFDeriv_def, MeasureTheory.torusFDeriv_def, hc.fderiv, hs.fderiv]
  fin_cases i <;> simp

private lemma repairedDiffusionOp_two_add_cosModeCor (x : T3) :
    repairedDiffusionOp (fun _ ↦ 1) (fun _ ↦ 1) (fun y ↦ 2 + cosModeCor y) x =
      (1 + 4 * Real.pi ^ 2 / 3) * cosModeCor x + 2 := by
  rw [repairedDiffusionOp_def, Fin.sum_univ_three]
  have hf_eq (y : T3) (i : Fin 3) :
      torusFDeriv (fun z ↦ 2 + cosModeCor z) y (EuclideanSpace.single i 1) =
        torusFDeriv cosModeCor y (EuclideanSpace.single i 1) := by
    rw [MeasureTheory.torusFDeriv_def, MeasureTheory.torusFDeriv_def]
    exact congrArg (fun L : E3 →L[ℝ] ℝ ↦ L _) (fderiv_const_add (2 : ℝ))
  have hd0 : torusFDeriv (fun y ↦ (1 / (3 * (1 : ℝ))) *
      torusFDeriv (fun z ↦ 2 + cosModeCor z) y (EuclideanSpace.single 0 1))
      x (EuclideanSpace.single 0 1) = -(4 * Real.pi ^ 2 / 3 * cosModeCor x) := by
    have hfun : (fun y ↦ (1 / (3 * (1 : ℝ))) *
        torusFDeriv (fun z ↦ 2 + cosModeCor z) y (EuclideanSpace.single 0 1)) =
        fun y ↦ (2 * Real.pi / 3) * sinModeCor y := by
      ext y; rw [hf_eq y 0, (torusFDeriv_cos_add_sin y 0).1]; simp; ring
    rw [hfun, MeasureTheory.torusFDeriv_def]
    have hsin_d : DifferentiableAt ℝ (fun h : E3 ↦ sinModeCor (x + toUnitAddTorus h)) 0 := by
      have hfun2 : (fun h : E3 ↦ sinModeCor (x + toUnitAddTorus h)) =
          (fun t : ℝ ↦ sinModeCor x * Real.cos (2 * Real.pi * t) -
            cosModeCor x * Real.sin (2 * Real.pi * t)) ∘ (EuclideanSpace.proj (𝕜 := ℝ) 0) :=
        funext fun h ↦ (cosModeCor_add_toUnitAddTorus x h).2
      rw [hfun2]
      exact (((Real.differentiable_cos.comp (differentiable_id.const_mul _)).const_mul _).sub
        ((Real.differentiable_sin.comp (differentiable_id.const_mul _)).const_mul _)).comp
        (EuclideanSpace.proj (𝕜 := ℝ) 0).differentiable 0
    have hsm : (fun h : E3 ↦ (2 * Real.pi / 3) * sinModeCor (x + toUnitAddTorus h)) =
        (2 * Real.pi / 3) • (fun h : E3 ↦ sinModeCor (x + toUnitAddTorus h)) := rfl
    rw [hsm, fderiv_const_smul hsin_d]
    change (2 * Real.pi / 3) * torusFDeriv sinModeCor x (EuclideanSpace.single 0 1) = _
    rw [(torusFDeriv_cos_add_sin x 0).2]; simp; ring
  have hd12 (i : Fin 3) (hi : i ≠ 0) : torusFDeriv (fun y ↦ (1 / (3 * (1 : ℝ))) *
      torusFDeriv (fun z ↦ 2 + cosModeCor z) y (EuclideanSpace.single i 1))
      x (EuclideanSpace.single i 1) = 0 := by
    have hfun : ∀ y, (1 / (3 * (1 : ℝ))) *
        torusFDeriv (fun z ↦ 2 + cosModeCor z) y (EuclideanSpace.single i 1) = 0 := fun y ↦ by
      rw [hf_eq y i, (torusFDeriv_cos_add_sin y i).1, ite_eq_right_iff.mpr (fun h ↦ absurd h hi),
        mul_zero]
    simp_rw [hfun, MeasureTheory.torusFDeriv_def]; simp
  rw [hd0, hd12 1 (by decide), hd12 2 (by decide)]; ring

/-- **Corollary 3.2**: when $k_0 = 0$, every function in $C_0 \cap V^{h,0}$ is globally
constant, forcing $\mathbf{J}^{0,h} = \mathbf{0}$ and an $\mathcal{O}(1)$ mesh-independent
error on smooth diffusion benchmarks, whereas for every $k_0 \ge 1$ the continuous periodic
space $C_0 \cap V^{h,k_0}$ on a concrete uniform cube mesh contains non-constant elements. -/
theorem corollary_k0_ge_one :
    (∀ (T : PeriodicPolyhedralPartition) (kind : PolyElementKind) (kDeg : ℕ → ℕ),
      kDeg 0 = 0 →
      (∀ φ₀ : continuousPeriodicSubmodule T kind (kDeg 0),
        ∃ c : ℝ, (∀ K x, (φ₀.1.cellPoly K : E3 → ℝ) x = c) ∧
          ∀ y : T3, evalContinuous φ₀ y = c) ∧
      (∀ {σ_t σ_a : T3 → ℝ} {f : T3 → S2 → ℝ},
        MemLp σ_t ⊤ volume → (∀ᵐ y : T3 ∂volume, 0 < σ_t y) →
        ∀ {k₁ : ℕ} {φ₀ : continuousPeriodicSubmodule T kind (kDeg 0)}
          {J₀ : Fin 3 → BrokenPoly T kind k₁},
          IsDiffLimitSolution T kind (kDeg 0) k₁ σ_t σ_a f φ₀ J₀ → J₀ = 0)) ∧
    (∃ (σ_t σ_a : T3 → ℝ) (f : T3 → S2 → ℝ) (φ_diff : T3 → ℝ)
      (h₀ : RTEStandingAssumptions (1 / 2) σ_t σ_a f),
      (∀ x, repairedDiffusionOp σ_t σ_a φ_diff x = 4 * Real.pi * angularAvg (f x)) ∧
      ∀ (T : PeriodicPolyhedralPartition) (kind : PolyElementKind) {N : ℕ} (hN : 1 ≤ N)
        (kDeg : ℕ → ℕ), kDeg 0 = 0 →
        ∃ φ₀ : continuousPeriodicSubmodule T kind (kDeg 0),
          Tendsto (fun ε ↦ scalarFluxDG
            (dgSolutionEps T kind N kDeg h₀ (absFluxMat N) (absFluxMat_posSemidef N) ε))
            (𝓝[>] 0) (𝓝 φ₀.1) ∧
          Tendsto (fun ε ↦ currentVecDG hN ε
            (dgSolutionEps T kind N kDeg h₀ (absFluxMat N) (absFluxMat_posSemidef N) ε))
            (𝓝[>] 0) (𝓝 0) ∧
          (¬ ∀ x : T3,
            repairedDiffusionOp σ_t σ_a (evalContinuous φ₀) x = 4 * Real.pi * angularAvg (f x)) ∧
          (1 / 2 : ℝ) ≤ ∫ x : T3, (evalContinuous φ₀ x - φ_diff x) ^ 2) ∧
    (∀ (k₀ : ℕ) (hk₀ : 1 ≤ k₀),
      periodicHatBrokenPoly k₀ hk₀ ∈
        continuousPeriodicSubmodule (uniformCubePartition 2 (by norm_num)) .rectangular k₀ ∧
      ¬ ∃ c : ℝ, ∀ K x,
        ((periodicHatBrokenPoly k₀ hk₀).cellPoly K : E3 → ℝ) x = c) := by
  have hpart1 :
      ∀ (T : PeriodicPolyhedralPartition) (kind : PolyElementKind) (kDeg : ℕ → ℕ),
        kDeg 0 = 0 →
        (∀ φ₀ : continuousPeriodicSubmodule T kind (kDeg 0),
          ∃ c : ℝ, (∀ K x, (φ₀.1.cellPoly K : E3 → ℝ) x = c) ∧
            ∀ y : T3, evalContinuous φ₀ y = c) ∧
        (∀ {σ_t σ_a : T3 → ℝ} {f : T3 → S2 → ℝ},
          MemLp σ_t ⊤ volume → (∀ᵐ y : T3 ∂volume, 0 < σ_t y) →
          ∀ {k₁ : ℕ} {φ₀ : continuousPeriodicSubmodule T kind (kDeg 0)}
            {J₀ : Fin 3 → BrokenPoly T kind k₁},
            IsDiffLimitSolution T kind (kDeg 0) k₁ σ_t σ_a f φ₀ J₀ → J₀ = 0) := by
    intro T kind kDeg hk0
    have hconst : ∀ φ₀ : continuousPeriodicSubmodule T kind (kDeg 0),
        ∃ c : ℝ, (∀ K x, (φ₀.1.cellPoly K : E3 → ℝ) x = c) ∧
          ∀ y : T3, evalContinuous φ₀ y = c := by
      intro φ₀
      let v0 : BrokenPoly T kind 0 := liftBrokenPoly (le_of_eq hk0) φ₀.1
      obtain ⟨c, hc⟩ := exists_eq_const_of_isContinuousPeriodic_zero v0
        ((isContinuousPeriodic_liftBrokenPoly_iff (le_of_eq hk0) φ₀.1).mpr
          (mem_continuousPeriodicSubmodule_iff.mp φ₀.2))
      refine ⟨c, fun K x ↦ by simpa [v0, cellPoly_liftBrokenPoly_apply] using hc K x, fun y ↦ ?_⟩
      obtain ⟨x₀, rfl⟩ := isQuotientMap_toUnitAddTorus.surjective y
      let z : Fin 3 → ℤ := fun j ↦ ⌊x₀ j⌋
      have hx_cube : x₀ - intShiftE3 z ∈ unitCubeClosed := by
        rw [mem_unitCubeClosed_iff]; intro j; simp only [PiLp.sub_apply, intShiftE3_apply, z]
        exact ⟨sub_nonneg.mpr (Int.floor_le (x₀ j)), by linarith [Int.lt_floor_add_one (x₀ j)]⟩
      rw [T.cover_cellClosed, Set.mem_iUnion] at hx_cube; obtain ⟨K, hKC⟩ := hx_cube
      have htor : toUnitAddTorus (x₀ - intShiftE3 z) = toUnitAddTorus x₀ := by
        rw [sub_eq_add_neg, ← intShiftE3_neg, toUnitAddTorus_add_intShiftE3]
      rw [← htor, evalContinuous_toUnitAddTorus_eq_cellPoly φ₀ hKC]
      simpa [v0, cellPoly_liftBrokenPoly_apply] using hc K (x₀ - intShiftE3 z)
    refine ⟨hconst, fun {σ_t σ_a} {f} hσ_t hσ_t_pos {k₁} {φ₀} {J₀} hsol ↦ ?_⟩
    have hderiv0 (i : Fin 3) : partialDerivBroken i φ₀.1 = 0 := by
      ext K x
      have heq := partialDerivBroken_liftBrokenPoly_apply (le_of_eq hk0) i φ₀.1 K x
      rw [partialDerivBroken_zero_eq_zero] at heq; exact heq.symm
    have hb := hsol.2 J₀
    simp_rw [hderiv0, cellPoly_zero, Submodule.coe_zero, Pi.zero_apply, zero_mul, integral_zero,
      Finset.sum_const_zero, mul_zero, zero_add] at hb
    have hnn (K : T.Cell) : 0 ≤ ∫ x in T.cellOpen K,
        σ_t (toUnitAddTorus x) * ∑ i : Fin 3, ((J₀ i).cellPoly K : E3 → ℝ) x ^ 2 :=
      integral_nonneg_of_ae (by
        filter_upwards [ae_cellOpen_of_ae_torus K hσ_t_pos] with x hx
        exact mul_nonneg hx.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    have hb_sq : ∑ K : T.Cell, ∫ x in T.cellOpen K,
        σ_t (toUnitAddTorus x) * ∑ i : Fin 3, ((J₀ i).cellPoly K : E3 → ℝ) x ^ 2 = 0 := by
      convert hb using 2; exact setIntegral_congr_fun (T.measurableSet_cellOpen _) fun x _ ↦ by
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ sq _
    have hK0 := (Finset.sum_eq_zero_iff_of_nonneg fun K _ ↦ hnn K).mp hb_sq
    exact vec_eq_zero_of_setIntegral_sigma_sum_sq_eq_zero hσ_t hσ_t_pos J₀
      fun K ↦ hK0 K (Finset.mem_univ K)
  refine ⟨hpart1, ?_, fun k₀ hk₀ ↦ ?_⟩
  · let σ_t : T3 → ℝ := fun _ ↦ 1; let σ_a : T3 → ℝ := fun _ ↦ 1
    let φ_diff : T3 → ℝ := fun x ↦ 2 + cosModeCor x
    let g_src : T3 → ℝ := fun x ↦ (4 * Real.pi)⁻¹ * ((1 + 4 * Real.pi ^ 2 / 3) * cosModeCor x + 2)
    let f : T3 → S2 → ℝ := fun x _ ↦ g_src x
    have hcos_cont : Continuous cosModeCor :=
      Complex.continuous_re.comp (UnitAddTorus.mFourier (-k0ModeCor)).continuous
    have _ : IsFiniteMeasure sphereMeas := isFiniteMeasure_sphereMeas
    have hf_cont : Continuous (Function.uncurry f) :=
      (continuous_const.mul ((continuous_const.mul hcos_cont).add continuous_const)).comp
        continuous_fst
    let h₀ : RTEStandingAssumptions (1 / 2) σ_t σ_a f :=
      { eps_pos := by norm_num, eps_lt_one := by norm_num
        sigmaT_memLp_top := memLp_const _, sigmaA_memLp_top := memLp_const _
        sigmaS_pos_bound := ⟨3 / 4, by norm_num, Filter.Eventually.of_forall fun _ ↦ by
          simp [sigmaScattEps_apply, σ_t, σ_a]; norm_num⟩
        sigmaA_pos_bound := ⟨1, by norm_num, Filter.Eventually.of_forall fun _ ↦ le_rfl⟩
        source_memLp_two :=
          hf_cont.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _) }
    have hpde : ∀ x, repairedDiffusionOp σ_t σ_a φ_diff x = 4 * Real.pi * angularAvg (f x) :=
      fun x ↦ by rw [repairedDiffusionOp_two_add_cosModeCor x, angularAvg_const]
                 have hpi : 4 * Real.pi ≠ 0 := by positivity
                 dsimp [f, g_src]; field_simp [hpi]
    have hint_cos : ∫ x : T3, cosModeCor x = 0 := by
      let τ : T3 := toUnitAddTorus (WithLp.toLp 2 ![1 / 2, 0, 0])
      have hshift : ∀ x : T3, cosModeCor (x + τ) = -cosModeCor x := fun x ↦ by
        have h := (cosModeCor_add_toUnitAddTorus x (WithLp.toLp 2 ![1 / 2, 0, 0])).1
        simp only [Matrix.cons_val_zero, show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring,
          Real.cos_pi, Real.sin_pi, mul_zero, add_zero] at h
        simpa [τ] using by linarith
      have hi : ∫ x : T3, cosModeCor x = -∫ x : T3, cosModeCor x := by
        calc ∫ x : T3, cosModeCor x = ∫ x : T3, cosModeCor (x + τ) :=
              (integral_add_right_eq_self cosModeCor τ).symm
          _ = ∫ x : T3, -cosModeCor x := integral_congr_ae (Eventually.of_forall hshift)
          _ = -∫ x : T3, cosModeCor x := integral_neg _
      linarith
    have hint_cos_sq : ∫ x : T3, cosModeCor x ^ 2 = 1 / 2 := by
      let δ : T3 := toUnitAddTorus (WithLp.toLp 2 ![1 / 4, 0, 0])
      have hshift : ∀ x : T3, cosModeCor (x + δ) ^ 2 = sinModeCor x ^ 2 := fun x ↦ by
        have h := (cosModeCor_add_toUnitAddTorus x (WithLp.toLp 2 ![1 / 4, 0, 0])).1
        simp only [Matrix.cons_val_zero, show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring,
          Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, mul_one, zero_add] at h
        dsimp [δ]; rw [h]
      have hcs : ∫ x : T3, cosModeCor x ^ 2 = ∫ x : T3, sinModeCor x ^ 2 := by
        calc ∫ x : T3, cosModeCor x ^ 2 = ∫ x : T3, cosModeCor (x + δ) ^ 2 :=
              (integral_add_right_eq_self (fun y ↦ cosModeCor y ^ 2) δ).symm
          _ = ∫ x : T3, sinModeCor x ^ 2 := integral_congr_ae (Eventually.of_forall hshift)
      have hc_int : Integrable (fun x : T3 ↦ cosModeCor x ^ 2) volume :=
        (hcos_cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hs_int : Integrable (fun x : T3 ↦ sinModeCor x ^ 2) volume :=
        ((Complex.continuous_im.comp (UnitAddTorus.mFourier (-k0ModeCor)).continuous).pow
          2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hsum : (∫ x : T3, cosModeCor x ^ 2) + ∫ x : T3, sinModeCor x ^ 2 = 1 := by
        rw [← integral_add hc_int hs_int]
        simpa only [cosModeCor_sq_add_sinModeCor_sq] using (by simp : (∫ _ : T3, (1 : ℝ)) = 1)
      linarith
    refine ⟨σ_t, σ_a, f, φ_diff, h₀, hpde, fun T kind {N} hN kDeg hk0 ↦ ?_⟩
    obtain ⟨⟨φ₀, J₀⟩, ⟨hsol, ht_φ, ht_J⟩, _⟩ := existsUnique_asympLimit T kind hN kDeg h₀
    have hJ0 : J₀ = 0 := (hpart1 T kind kDeg hk0).2 h₀.sigmaT_memLp_top h₀.sigmaT_pos_ae hsol
    obtain ⟨c, _, hc_eval⟩ := (hpart1 T kind kDeg hk0).1 φ₀
    refine ⟨φ₀, ht_φ, hJ0 ▸ ht_J, ?_, ?_⟩
    · intro hsolve
      have hconst_op (x : T3) : repairedDiffusionOp σ_t σ_a (evalContinuous φ₀) x = c := by
        have hfun : (evalContinuous φ₀ : T3 → ℝ) = fun _ ↦ c := funext hc_eval
        rw [hfun, repairedDiffusionOp_def]
        have hzero (y : T3) (i : Fin 3) :
            torusFDeriv (fun _ : T3 ↦ c) y (EuclideanSpace.single i 1) = 0 := by
          rw [MeasureTheory.torusFDeriv_def]; simp
        simp_rw [hzero, mul_zero, MeasureTheory.torusFDeriv_def]; simp [σ_a]
      have hx0 := hsolve 0
      have hx1 := hsolve (toUnitAddTorus (WithLp.toLp 2 ![1 / 2, 0, 0]))
      rw [hconst_op, ← hpde 0, repairedDiffusionOp_two_add_cosModeCor 0, cosModeCor_zero] at hx0
      have hcos_half : cosModeCor (toUnitAddTorus (WithLp.toLp 2 ![1 / 2, 0, 0])) = -1 := by
        have h := (cosModeCor_add_toUnitAddTorus 0 (WithLp.toLp 2 ![1 / 2, 0, 0])).1
        simp only [zero_add, cosModeCor_zero, sinModeCor_zero, Matrix.cons_val_zero,
          show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.cos_pi, Real.sin_pi] at h
        linarith
      rw [hconst_op, ← hpde _, repairedDiffusionOp_two_add_cosModeCor _, hcos_half] at hx1
      have hpi : 0 < Real.pi := Real.pi_pos; nlinarith
    · have hexp : (fun x : T3 ↦ (evalContinuous φ₀ x - φ_diff x) ^ 2) =
          fun x ↦ (c - 2) ^ 2 - (2 * (c - 2)) * cosModeCor x + cosModeCor x ^ 2 := by
        ext x; rw [hc_eval x]; dsimp [φ_diff]; ring
      have hi1 : Integrable (fun x : T3 ↦ (c - 2) ^ 2 - (2 * (c - 2)) * cosModeCor x) volume :=
        (continuous_const.sub (continuous_const.mul hcos_cont)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hi2 : Integrable (fun x : T3 ↦ cosModeCor x ^ 2) volume :=
        (hcos_cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hci : Integrable cosModeCor volume :=
        hcos_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [hexp, integral_add hi1 hi2, integral_sub (integrable_const ((c - 2) ^ 2))
        (hci.const_mul (2 * (c - 2))), integral_const, smul_eq_mul, integral_const_mul,
        hint_cos, hint_cos_sq]
      have hvol : (volume : Measure T3).real Set.univ = 1 := by simp [Measure.real_def]
      rw [hvol]; nlinarith [sq_nonneg (c - 2)]
  · refine ⟨?_, periodicHatBrokenPoly_nonconst hk₀⟩
    rw [mem_continuousPeriodicSubmodule_iff, isContinuousPeriodic_iff_facetJump_eq_zero]
    exact fun K i x hx ↦ periodicHatBrokenPoly_facetJump_eq_zero hk₀ K i hx

end AsymptoticLimitTheorem

end Papers.arxiv_2404_10159
