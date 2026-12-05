module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chiranjib Mukherjee, Konstantin Recke,
   "Coarse embeddability, $L^1$-compression and Percolations on General Graphs",
   arXiv:2406.04222, https://arxiv.org/abs/2406.04222. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_04222.Defs

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Instances.ENNReal.Lemmas
import TauCeti.Analysis.PositiveDefinite.Kernel.Kolmogorov
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow

/-!
# Hilbert-Space Kernels, Finite $L^1$ Embeddings, and Coarse Embeddability

Hilbert-space and Schoenberg characterizations of conditionally negative definite kernels,
conditional negative definiteness of $L^p$ norm powers for $p \in (1, 2]$, isometric embedding of
square roots of conditionally negative definite kernels on finite sets into $L^1$ via rotational
invariance on Euclidean balls, the geodesic-walk union bound for general bond percolation, and
the kernel characterization of Hilbert coarse embeddability for connected graphs in
`arXiv:2406.04222v4`, proved under standard Lean axioms.

## Main declarations
- `isCondNegDefKernel_norm_sub_sq`, `isCondNegDefKernel_iff_hilbert`,
  `isCondNegDefKernel_iff_schoenberg`, `isCondNegDefKernel_lp_norm_rpow`,
  `exists_isL1Kernel_sqrt_of_finite`.
- `twoPointFun_ge_one_sub_dist_mul`, `abs_one_sub_twoPointFun_lt_of_dist_le`,
  `graphAdmitsHilbertCoarseEmbedding_of_posDef_family`, `graphAdmitsHilbertCoarseEmbedding_tfae`,
  `graphAdmitsHilbertCoarseEmbedding_iff_cnd`,
  `graphAdmitsHilbertCoarseEmbedding_iff_posDef_variation`.

## Source correspondence
- `General_percolation.tex` (`20 October, 2026`):
  - `\label{equ-CND-HS}`, `\label{equ-Schoenberg}`: `isCondNegDefKernel_iff_hilbert`,
    `isCondNegDefKernel_iff_schoenberg`.
  - `\label{lemma-RS}` (finite half-space $L^1$ step): `exists_isL1Kernel_sqrt_of_finite`.
  - `\label{rem-Lp}` ($L^p$ norm rpow CND, $p \in (1, 2]$): `isCondNegDefKernel_lp_norm_rpow`.
  - `\label{statement coarse}` and Hilbert/PD TFAE in `\label{section-proofs}`:
    `twoPointFun_ge_one_sub_dist_mul`, `abs_one_sub_twoPointFun_lt_of_dist_le`,
    `graphAdmitsHilbertCoarseEmbedding_tfae`, `graphAdmitsHilbertCoarseEmbedding_iff_cnd`,
    `graphAdmitsHilbertCoarseEmbedding_iff_posDef_variation`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ComplexOrder ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2406_04222

universe u w

/-! ### 1. Hilbert-Space and Schoenberg Characterizations of CND Kernels -/

section HilbertAndSchoenberg

/-- Squared Hilbert-space distance $(x, y) \mapsto \|f(x) - f(y)\|^2$ defines a conditionally
negative definite kernel for any map $f : X \to H$ into a real inner product space. -/
theorem isCondNegDefKernel_norm_sub_sq {X : Type u} {H : Type w} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f : X → H) :
    IsCondNegDefKernel (fun x y : X ↦ ‖f x - f y‖ ^ 2) := by
  rw [isCondNegDefKernel_iff_tauCeti]
  exact ⟨fun _ _ ↦ sq_nonneg _, fun _ ↦ by simp, TauCeti.isConditionallyNegDef_norm_sub_sq.comp f⟩

private lemma posSemidef_gromovKernel {X : Type u} {k : X → X → ℝ}
    (hk : IsCondNegDefKernel k) (x₀ : X) :
    Matrix.PosSemidef (fun x y : X ↦ (1 / 2 : ℝ) * (k x x₀ + k y x₀ - k x y)) := by
  let K : X → X → ℝ := fun x y ↦ (1 / 2 : ℝ) * (k x x₀ + k y x₀ - k x y)
  rw [TauCeti.posSemidef_iff_finite_sum]
  refine ⟨fun x y ↦ by dsimp [K]; simp only [star_trivial, starRingEnd_apply, hk.symm y x]; ring,
    fun {ι : Type} _ v c ↦ ?_⟩
  classical
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let n : ℕ := Fintype.card ι
  let v' : Fin (n + 1) → X := Fin.cons x₀ (fun i ↦ v (e i))
  let c' : Fin (n + 1) → ℝ := Fin.cons (-∑ i : Fin n, c (e i)) (fun i ↦ c (e i))
  have hc' : ∑ p : Fin (n + 1), c' p = 0 := by
    rw [Fin.sum_univ_succ]; simp [c']
  have hneg : ∑ p : Fin (n + 1), ∑ q : Fin (n + 1), c' p * c' q * k (v' p) (v' q) ≤ 0 :=
    hk.isConditionallyNegDef.fin_sum_nonpos v' hc'
  have hexp : ∑ p : Fin (n + 1), ∑ q : Fin (n + 1), c' p * c' q * k (v' p) (v' q) =
      -2 * ∑ i : Fin n, ∑ j : Fin n, c (e i) * K (v (e i)) (v (e j)) * c (e j) := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, v', c', hk.diag_zero x₀, mul_zero,
      zero_add]
    have h1 : ∑ j : Fin n, (-∑ i : Fin n, c (e i)) * c (e j) * k x₀ (v (e j)) =
        ∑ i : Fin n, ∑ j : Fin n, -(c (e i) * c (e j) * k (v (e j)) x₀) := by
      calc ∑ j : Fin n, (-∑ i : Fin n, c (e i)) * c (e j) * k x₀ (v (e j))
          = ∑ j : Fin n, ∑ i : Fin n, -(c (e i) * c (e j) * k (v (e j)) x₀) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hk.symm x₀ (v (e j)), neg_mul, neg_mul, Finset.sum_mul, Finset.sum_mul,
              Finset.sum_neg_distrib]
        _ = ∑ i : Fin n, ∑ j : Fin n, -(c (e i) * c (e j) * k (v (e j)) x₀) := Finset.sum_comm
    have h2 : ∑ i : Fin n, (c (e i) * (-∑ j : Fin n, c (e j)) * k (v (e i)) x₀ +
          ∑ j : Fin n, c (e i) * c (e j) * k (v (e i)) (v (e j))) =
        ∑ i : Fin n, ∑ j : Fin n,
          (-(c (e i) * c (e j) * k (v (e i)) x₀) + c (e i) * c (e j) * k (v (e i)) (v (e j))) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h2a : c (e i) * (-∑ j : Fin n, c (e j)) * k (v (e i)) x₀ =
          ∑ j : Fin n, -(c (e i) * c (e j) * k (v (e i)) x₀) := by
        rw [mul_neg, neg_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_neg_distrib]
      rw [h2a, ← Finset.sum_add_distrib]
    rw [h1, h2, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp [K]; ring
  rw [hexp] at hneg
  have hfin : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, c (e i) * K (v (e i)) (v (e j)) * c (e j) := by
    linarith
  refine hfin.trans_eq (Fintype.sum_equiv e _
    (fun i ↦ ∑ j, star (c i) * K (v i) (v j) * c j) fun i ↦ ?_)
  exact Fintype.sum_equiv e _ (fun j ↦ c (e i) * K (v (e i)) (v j) * c j) fun j ↦ by simp

/-- Hilbert-space characterization of conditionally negative definite kernels: $k : X \times X \to
\mathbb{R}$ satisfies `IsCondNegDefKernel k` if and only if $k(x, y) = \|f(x) - f(y)\|_H^2$ for
some real Hilbert space $H$ in `Type u` and map $f : X \to H$. -/
theorem isCondNegDefKernel_iff_hilbert {X : Type u} {k : X → X → ℝ} :
    IsCondNegDefKernel k ↔
      ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
        (f : X → H), ∀ x y : X, k x y = ‖f x - f y‖ ^ 2 := by
  refine ⟨fun hk ↦ ?_, fun ⟨H, _, _, _, f, hfk⟩ ↦ ?_⟩
  · by_cases hX : Nonempty X
    · obtain ⟨x₀⟩ := hX
      have hK := posSemidef_gromovKernel hk x₀
      refine ⟨Matrix.PosSemidef.KolmogorovSpace hK, inferInstance, inferInstance, inferInstance,
        Matrix.PosSemidef.kolmogorovFeature hK, fun x y ↦ ?_⟩
      rw [Matrix.PosSemidef.norm_kolmogorovFeature_sub_sq]
      simp only [RCLike.re_to_real, hk.diag_zero x, hk.diag_zero y]; ring
    · rw [not_nonempty_iff] at hX
      exact ⟨EuclideanSpace ℝ PEmpty.{u + 1}, inferInstance, inferInstance, inferInstance,
        isEmptyElim, fun x ↦ isEmptyElim x⟩
  · rw [show k = fun x y : X ↦ ‖f x - f y‖ ^ 2 by ext x y; exact hfk x y]
    exact isCondNegDefKernel_norm_sub_sq f

/-- Schoenberg's characterization of conditionally negative definite kernels:
`IsCondNegDefKernel k` holds if and only if $k$ is nonnegative, vanishes on the diagonal, and
$(x, y) \mapsto \exp(-\lambda k(x, y))$ is positive definite for every $\lambda \ge 0$. -/
theorem isCondNegDefKernel_iff_schoenberg {X : Type u} {k : X → X → ℝ} :
    IsCondNegDefKernel k ↔
      (∀ x y : X, 0 ≤ k x y) ∧ (∀ x : X, k x x = 0) ∧
        ∀ lam : ℝ, 0 ≤ lam → IsPosDefKernel (fun x y : X ↦ Real.exp (-(lam * k x y))) := by
  rw [isCondNegDefKernel_iff_tauCeti, TauCeti.isConditionallyNegDef_iff_posSemidef_real_exp_nonneg]
  simp_rw [isPosDefKernel_iff_posSemidef]

private lemma lp_norm_rpow_eq_integral {Y : Type w} [MeasurableSpace Y] (ν : Measure Y) {p : ℝ}
    (hp0 : 0 < p) (u v : Lp ℝ (ENNReal.ofReal p) ν) :
    Integrable (fun y ↦ ‖(u : Y → ℝ) y - (v : Y → ℝ) y‖ ^ p) ν ∧
      ‖u - v‖ ^ p = ∫ y, ‖(u : Y → ℝ) y - (v : Y → ℝ) y‖ ^ p ∂ν := by
  let q : ℝ≥0∞ := ENNReal.ofReal p
  have hq0 : q ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hqtop : q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hqto : q.toReal = p := ENNReal.toReal_ofReal hp0.le
  have hsub_ae : ((u - v : Lp ℝ q ν) : Y → ℝ) =ᵐ[ν] fun y ↦ (u : Y → ℝ) y - (v : Y → ℝ) y :=
    Lp.coeFn_sub u v
  have hmem : MemLp (fun y ↦ (u : Y → ℝ) y - (v : Y → ℝ) y) q ν :=
    (Lp.memLp (u - v)).ae_eq hsub_ae
  have hmem1 : MemLp (fun y ↦ ‖(u : Y → ℝ) y - (v : Y → ℝ) y‖ ^ p) 1 ν := by
    have hdiv := hmem.norm_rpow_div q
    rwa [hqto, ENNReal.div_self hq0 hqtop] at hdiv
  have hint : Integrable (fun y ↦ ‖(u : Y → ℝ) y - (v : Y → ℝ) y‖ ^ p) ν :=
    memLp_one_iff_integrable.mp hmem1
  refine ⟨hint, ?_⟩
  rw [Lp.norm_def, eLpNorm_congr_ae hsub_ae, ENNReal.toReal_rpow]
  have hae_meas : AEMeasurable (fun y ↦ (‖(u : Y → ℝ) y - (v : Y → ℝ) y‖ₑ : ℝ≥0∞)) ν :=
    hmem.aestronglyMeasurable.eNorm
  have hlint : eLpNorm (fun y ↦ (u : Y → ℝ) y - (v : Y → ℝ) y) q ν ^ p =
      ∫⁻ y, (‖(u : Y → ℝ) y - (v : Y → ℝ) y‖ₑ : ℝ≥0∞) ^ p ∂ν := by
    have hraw := TauCeti.eLpNorm_rpow_eq_lintegral (p := q) hq0 hqtop hae_meas
    rwa [hqto, eLpNorm_eNorm _ hmem.aestronglyMeasurable] at hraw
  rw [hlint, integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
    hint.aestronglyMeasurable]
  congr 1
  refine lintegral_congr fun y ↦ ?_
  rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le, ofReal_norm]

/-- For $1 < p \le 2$ and any map $f : X \to L^p(\nu)$, the kernel
$(x, y) \mapsto \|f(x) - f(y)\|_{L^p(\nu)}^p$ is conditionally negative definite. -/
theorem isCondNegDefKernel_lp_norm_rpow {X : Type u} {Y : Type w} [MeasurableSpace Y]
    (ν : Measure Y) {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (f : X → Lp ℝ (ENNReal.ofReal p) ν) :
    IsCondNegDefKernel (fun x y : X ↦ ‖f x - f y‖ ^ p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp1.le⟩
  rw [isCondNegDefKernel_iff]
  refine ⟨fun x y ↦ Real.rpow_nonneg (norm_nonneg (f x - f y)) p,
    fun _ ↦ by simp [Real.zero_rpow hp0.ne'],
    fun x y ↦ by rw [norm_sub_rev], fun n x a ha ↦ ?_⟩
  have hpair := fun i j : Fin n ↦ lp_norm_rpow_eq_integral ν hp0 (f (x i)) (f (x j))
  have hrow : ∀ i : Fin n, ∑ j, a i * a j * ‖f (x i) - f (x j)‖ ^ p =
      ∫ y, (∑ j, a i * a j * ‖(f (x i) : Y → ℝ) y - (f (x j) : Y → ℝ) y‖ ^ p) ∂ν := fun i ↦ by
    simp_rw [(hpair i _).2, ← integral_const_mul]
    exact (integral_finsetSum _ fun j _ ↦ (hpair i j).1.const_mul (a i * a j)).symm
  have hsum_eq : ∑ i, ∑ j, a i * a j * ‖f (x i) - f (x j)‖ ^ p =
      ∫ y, (∑ i, ∑ j, a i * a j * ‖(f (x i) : Y → ℝ) y - (f (x j) : Y → ℝ) y‖ ^ p) ∂ν := by
    simp_rw [hrow]
    exact (integral_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ (hpair i j).1.const_mul (a i * a j)).symm
  rw [hsum_eq]
  exact integral_nonpos fun y ↦
    (TauCeti.isConditionallyNegDef_norm_sub_rpow (V := ℝ) hp0 hp2).fin_sum_nonpos
      (fun i ↦ (f (x i) : Y → ℝ) y) ha

end HilbertAndSchoenberg

/-! ### 2. Finite-Dimensional Hilbert-to-$L^1$ Isometric Embedding -/

section FiniteSqrtL1

private lemma exists_linearIsometryEquiv_map_unit {d : ℕ} (hd : 0 < d)
    {w : EuclideanSpace ℝ (Fin d)} (hw : ‖w‖ = 1) :
    ∃ T : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
      T (EuclideanSpace.single ⟨0, hd⟩ 1) = w := by
  let i₀ : Fin d := ⟨0, hd⟩
  let s : Set (Fin d) := {i₀}
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = Fintype.card (Fin d) :=
    finrank_euclideanSpace
  have horth : Orthonormal ℝ (s.domRestrict fun _ : Fin d ↦ w) := by
    rw [orthonormal_iff_ite]
    intro a b
    have hab : a = b := Subtype.ext (a.2.trans b.2.symm)
    subst hab
    simp [hw]
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq hcard horth
  let b₀ : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
    EuclideanSpace.basisFun (Fin d) ℝ
  refine ⟨b₀.repr.trans b.repr.symm, ?_⟩
  have hb₀ : b₀ i₀ = EuclideanSpace.single i₀ 1 := by simp [b₀]
  rw [← hb₀, LinearIsometryEquiv.trans_apply, b₀.repr_self, b.repr_symm_single]
  simpa using hb i₀ (Set.mem_singleton i₀)

private lemma euclidean_unitBall_proj_pos {d : ℕ} (hd : 0 < d) :
    0 < ∫ u in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
      |⟪EuclideanSpace.single ⟨0, hd⟩ 1, u⟫| ∂volume := by
  let E := EuclideanSpace ℝ (Fin d)
  let e₀ : E := EuclideanSpace.single ⟨0, hd⟩ 1
  have he₀ : ‖e₀‖ = 1 := by
    have hb : (EuclideanSpace.basisFun (Fin d) ℝ) ⟨0, hd⟩ = e₀ := by simp [e₀]
    rw [← hb]
    exact (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 ⟨0, hd⟩
  let B : Set E := Metric.closedBall (0 : E) 1
  let U : Set E := Metric.ball ((1 / 2 : ℝ) • e₀) (1 / 4)
  have hUB : U ⊆ B := fun u hu ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hu
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖u‖ = ‖(u - (1 / 2 : ℝ) • e₀) + (1 / 2 : ℝ) • e₀‖ := by abel_nf
      _ ≤ ‖u - (1 / 2 : ℝ) • e₀‖ + ‖(1 / 2 : ℝ) • e₀‖ := norm_add_le _ _
      _ ≤ 1 / 4 + 1 / 2 := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), he₀, mul_one]; linarith
      _ ≤ 1 := by norm_num
  have hlow : ∀ u ∈ U, (1 / 4 : ℝ) ≤ |⟪e₀, u⟫| := fun u hu ↦ by
    rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hu
    have hsplit : ⟪e₀, u⟫ = ⟪e₀, (1 / 2 : ℝ) • e₀⟫ + ⟪e₀, u - (1 / 2 : ℝ) • e₀⟫ := by
      rw [← inner_add_right, add_sub_cancel]
    have h1 : ⟪e₀, (1 / 2 : ℝ) • e₀⟫ = 1 / 2 := by
      rw [inner_smul_right, real_inner_self_eq_norm_sq, he₀]; norm_num
    have h2 : |⟪e₀, u - (1 / 2 : ℝ) • e₀⟫| ≤ 1 / 4 :=
      (abs_real_inner_le_norm e₀ _).trans (by rw [he₀, one_mul, norm_sub_rev]; exact hu.le)
    have hge : (1 / 4 : ℝ) ≤ ⟪e₀, u⟫ := by linarith [(abs_le.mp h2).1]
    exact hge.trans (le_abs_self _)
  have hintB : IntegrableOn (fun u : E ↦ |⟪e₀, u⟫|) B volume :=
    ((continuous_const.inner continuous_id).abs.continuousOn).integrableOn_compact
      (isCompact_closedBall (0 : E) 1)
  have hBU_lt : volume U < ⊤ :=
    (measure_mono hUB).trans_lt (isCompact_closedBall (0 : E) 1).measure_lt_top
  have hU_pos : 0 < (volume : Measure E).real U :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume ((1 / 2 : ℝ) • e₀) (by norm_num)).ne'
      hBU_lt.ne
  calc (0 : ℝ) < (volume : Measure E).real U * (1 / 4) := by positivity
    _ = ∫ _ in U, (1 / 4 : ℝ) ∂volume := by simp [smul_eq_mul]
    _ ≤ ∫ u in U, |⟪e₀, u⟫| ∂volume :=
      setIntegral_mono_on (integrableOn_const hBU_lt.ne) (hintB.mono_set hUB) measurableSet_ball
        hlow
    _ ≤ ∫ u in B, |⟪e₀, u⟫| ∂volume :=
      setIntegral_mono_set hintB (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
        (Filter.Eventually.of_forall hUB)

private lemma euclidean_unitBall_proj_eq {d : ℕ} (hd : 0 < d) (v : EuclideanSpace ℝ (Fin d)) :
    (∫ u in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, |⟪v, u⟫| ∂volume) =
      (∫ u in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
        |⟪EuclideanSpace.single ⟨0, hd⟩ 1, u⟫| ∂volume) * ‖v‖ := by
  let E := EuclideanSpace ℝ (Fin d)
  let e₀ : E := EuclideanSpace.single ⟨0, hd⟩ 1
  let B : Set E := Metric.closedBall (0 : E) 1
  by_cases hv : v = 0
  · subst hv; simp
  · have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    let w : E := ‖v‖⁻¹ • v
    have hw : ‖w‖ = 1 := by rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hnv]
    obtain ⟨T, hTe₀⟩ := exists_linearIsometryEquiv_map_unit hd hw
    have hTB : T ⁻¹' B = B := by
      ext u; simp [B, Metric.mem_closedBall, dist_zero_right]
    have hmpB : MeasurePreserving T (volume.restrict B) (volume.restrict B) := by
      refine ⟨T.continuous.measurable, ?_⟩
      ext S hS
      rw [Measure.map_apply T.continuous.measurable hS,
        Measure.restrict_apply (T.continuous.measurable hS), Measure.restrict_apply hS,
        ← T.measurePreserving.measure_preimage
          (hS.inter measurableSet_closedBall).nullMeasurableSet,
        Set.preimage_inter, hTB]
    have hrot : ∫ u in B, |⟪w, u⟫| ∂volume = ∫ u in B, |⟪e₀, u⟫| ∂volume := by
      rw [← hmpB.integral_comp T.toHomeomorph.measurableEmbedding (fun u ↦ |⟪w, u⟫|)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
      dsimp only
      rw [← hTe₀, T.inner_map_map]
    have hv_eq : v = ‖v‖ • w := by simp [w, smul_smul, mul_inv_cancel₀ hnv]
    have hscale : (fun u : E ↦ |⟪v, u⟫|) = fun u : E ↦ ‖v‖ * |⟪w, u⟫| := by
      ext u
      conv_lhs => rw [hv_eq]
      rw [real_inner_smul_left, abs_mul, abs_of_nonneg (norm_nonneg v)]
    rw [hscale, integral_const_mul, hrot, mul_comm]

/-- On any finite type $F$, the square root $(x, y) \mapsto \sqrt{k(x, y)}$ of a conditionally
negative definite kernel $k : F \times F \to \mathbb{R}$ is an $L^1$-kernel. -/
theorem exists_isL1Kernel_sqrt_of_finite {F : Type u} [Finite F] {k : F → F → ℝ}
    (hk : IsCondNegDefKernel k) : IsL1Kernel (fun x y : F ↦ Real.sqrt (k x y)) := by
  obtain ⟨H, _, _, _, f, hfk⟩ := isCondNegDefKernel_iff_hilbert.mp hk
  let W : Submodule ℝ H := Submodule.span ℝ (Set.range f)
  have hfd : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range f)
  let d : ℕ := Module.finrank ℝ W
  let iso : W ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) := (stdOrthonormalBasis ℝ W).repr
  let px (x : F) : W := ⟨f x, Submodule.subset_span ⟨x, rfl⟩⟩
  let g : F → EuclideanSpace ℝ (Fin d) := fun x ↦ iso (px x)
  have hgk : ∀ x y : F, Real.sqrt (k x y) = ‖g x - g y‖ := fun x y ↦ by
    rw [hfk x y, Real.sqrt_sq (norm_nonneg _)]
    have hsub : g x - g y = iso (px x - px y) := (map_sub iso (px x) (px y)).symm
    rw [hsub, iso.norm_map, ← Submodule.norm_coe]
    rfl
  by_cases hd0 : d = 0
  · refine IsL1Kernel.of_lp (0 : Measure Unit) (fun _ ↦ 0) fun x y ↦ ?_
    have hge : g x = g y := by
      ext i
      exact Fin.elim0 (hd0 ▸ i)
    rw [hgk x y, hge, sub_self, norm_zero, sub_self, norm_zero]
  · have hd : 0 < d := Nat.pos_of_ne_zero hd0
    let E := EuclideanSpace ℝ (Fin d)
    let B : Set E := Metric.closedBall (0 : E) 1
    let μB : Measure E := (volume : Measure E).restrict B
    let c : ℝ := ∫ u in B, |⟪EuclideanSpace.single ⟨0, hd⟩ 1, u⟫| ∂volume
    have hc : 0 < c := euclidean_unitBall_proj_pos hd
    let ν : Measure E := ENNReal.ofReal c⁻¹ • μB
    have hint_lin : ∀ v : E, Integrable (fun u : E ↦ ⟪v, u⟫) ν := fun v ↦ by
      have hiB : Integrable (fun u : E ↦ ⟪v, u⟫) μB :=
        ((continuous_const.inner continuous_id).continuousOn).integrableOn_compact
          (isCompact_closedBall (0 : E) 1)
      exact hiB.smul_measure ENNReal.ofReal_ne_top
    let φ : F → Lp ℝ 1 ν := fun x ↦ (memLp_one_iff_integrable.mpr (hint_lin (g x))).toLp _
    refine IsL1Kernel.of_lp ν φ fun x y ↦ ?_
    rw [hgk x y]
    have hsub_ae : ((φ x - φ y : Lp ℝ 1 ν) : E → ℝ) =ᵐ[ν] fun u : E ↦ ⟪g x - g y, u⟫ := by
      refine (Lp.coeFn_sub (φ x) (φ y)).trans ?_
      filter_upwards [MemLp.coeFn_toLp (memLp_one_iff_integrable.mpr (hint_lin (g x))),
        MemLp.coeFn_toLp (memLp_one_iff_integrable.mpr (hint_lin (g y)))] with u hux huy
      dsimp only [φ]
      rw [Pi.sub_apply, hux, huy, inner_sub_left]
    have hnorm_lp : ‖φ x - φ y‖ = ∫ u, |⟪g x - g y, u⟫| ∂ν := by
      have haesm := (hint_lin (g x - g y)).aestronglyMeasurable
      rw [Lp.norm_def, eLpNorm_congr_ae hsub_ae, eLpNorm_one_eq_lintegral_eNorm haesm,
        ← integral_norm_eq_lintegral_eNorm haesm]
      simp [Real.norm_eq_abs]
    rw [hnorm_lp, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hc.le),
      smul_eq_mul, euclidean_unitBall_proj_eq hd (g x - g y), inv_mul_cancel_left₀ hc.ne']

end FiniteSqrtL1

/-! ### 3. Geodesic Union Bound and Kernel Equivalences for Hilbert Coarse Embeddability -/

section CoarseEmbeddabilityKernels

private lemma measureReal_compl_bondConnEvent_le_walk_length {V : Type u} [Countable V]
    (G : SimpleGraph V) (P : Measure (G.edgeSet → Bool)) [IsProbabilityMeasure P] {q : ℝ}
    (hmarg : HasMarginalsGe G P (1 - q)) :
    ∀ {u v : V} (w : G.Walk u v), P.real (G.bondConnEvent u v)ᶜ ≤ (w.length : ℝ) * q
  | u, _, .nil => by simp [bondConnEvent_self]
  | u, v, .cons (v := z) hadj w' => by
    let e : G.edgeSet := ⟨s(u, z), G.mem_edgeSet.mpr hadj⟩
    have hsub : (G.bondConnEvent u v)ᶜ ⊆ (edgeOpenEvent G e)ᶜ ∪ (G.bondConnEvent z v)ᶜ := by
      intro ω hω
      by_cases he : ω ∈ edgeOpenEvent G e
      · by_cases hzv : ω ∈ G.bondConnEvent z v
        · exact False.elim (hω ((G.mem_bondConnEvent u v ω).mpr
            (((G.mem_bondConnEvent u z ω).mp
              (edgeOpenEvent_subset_bondConnEvent G (G.mem_edgeSet.mpr hadj) he)).trans
              ((G.mem_bondConnEvent z v ω).mp hzv))))
        · exact Or.inr hzv
      · exact Or.inl he
    have he_le : P.real (edgeOpenEvent G e)ᶜ ≤ q := by
      rw [measureReal_compl (measurableSet_edgeOpenEvent G e), probReal_univ]
      linarith [hasMarginalsGe_iff.mp hmarg e]
    have hstep : P.real (G.bondConnEvent u v)ᶜ ≤
        P.real (edgeOpenEvent G e)ᶜ + P.real (G.bondConnEvent z v)ᶜ :=
      (measureReal_mono hsub).trans (measureReal_union_le _ _)
    have hih := measureReal_compl_bondConnEvent_le_walk_length G P hmarg w'
    rw [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    linarith

/-- Geodesic-walk union bound for general bond percolation: if every edge marginal is at least
$1 - q$, then $\tau(u, v) \ge 1 - d_G(u, v) q$ for all $u, v \in V$. -/
theorem twoPointFun_ge_one_sub_dist_mul {V : Type u} [Countable V] (G : SimpleGraph V)
    (hG : G.Connected) (P : Measure (G.edgeSet → Bool)) [IsProbabilityMeasure P] {q : ℝ}
    (hmarg : HasMarginalsGe G P (1 - q)) (u v : V) :
    1 - (G.dist u v : ℝ) * q ≤ twoPointFun G P u v := by
  have hcompl := measureReal_compl_bondConnEvent_le_walk_length G P hmarg (hG.geodesicWalk u v)
  rw [hG.geodesicWalk_length u v, measureReal_compl (G.measurableSet_bondConnEvent u v),
    probReal_univ] at hcompl
  rw [twoPointFun_def]
  linarith

/-- $(R, \varepsilon)$-variation of the two-point function from edge marginals $\ge 1 - q$: when
$0 \le q$ and $R q < \varepsilon$, $d_G(u, v) \le R$ implies $|1 - \tau(u, v)| < \varepsilon$. -/
theorem abs_one_sub_twoPointFun_lt_of_dist_le {V : Type u} [Countable V] (G : SimpleGraph V)
    (hG : G.Connected) (P : Measure (G.edgeSet → Bool)) [IsProbabilityMeasure P] {q R ε : ℝ}
    (hq : 0 ≤ q) (hmarg : HasMarginalsGe G P (1 - q)) (hRε : R * q < ε) {u v : V}
    (huv : (G.dist u v : ℝ) ≤ R) : |1 - twoPointFun G P u v| < ε := by
  have hle1 : twoPointFun G P u v ≤ 1 := twoPointFun_le_one G P u v
  have hlow : 1 - (G.dist u v : ℝ) * q ≤ twoPointFun G P u v :=
    twoPointFun_ge_one_sub_dist_mul G hG P hmarg u v
  rw [abs_of_nonneg (by linarith)]
  calc 1 - twoPointFun G P u v ≤ (G.dist u v : ℝ) * q := by linarith
    _ ≤ R * q := mul_le_mul_of_nonneg_right huv hq
    _ < ε := hRε

private lemma exists_cnd_of_posDef_family {V : Type u} (G : SimpleGraph V)
    (hFam : ∀ (R ε : ℝ), 0 < R → 0 < ε → ∃ k : V → V → ℝ,
      IsNormalizedKernel k ∧ IsPosDefKernel k ∧
        (∃ r₀ : ℝ, ∀ u v : V, r₀ < (G.dist u v : ℝ) → k u v < 1 / 2) ∧
        (∀ u v : V, (G.dist u v : ℝ) ≤ R → |1 - k u v| < ε)) :
    ∃ (k : V → V → ℝ) (ρ₁ ρ₂ : ℝ → ℝ),
      IsCondNegDefKernel k ∧ Monotone ρ₁ ∧ Monotone ρ₂ ∧
        Filter.Tendsto ρ₁ Filter.atTop Filter.atTop ∧
        ∀ u v : V, ρ₁ (G.dist u v) ≤ k u v ∧ k u v ≤ ρ₂ (G.dist u v) := by
  have hex : ∀ n : ℕ, ∃ (kn : V → V → ℝ) (rn : ℝ),
      IsNormalizedKernel kn ∧ IsPosDefKernel kn ∧
        (∀ u v : V, rn < (G.dist u v : ℝ) → kn u v < 1 / 2) ∧
        (∀ u v : V, (G.dist u v : ℝ) ≤ (n + 1 : ℝ) → |1 - kn u v| < (1 / 2 : ℝ) ^ (n + 1)) := by
    intro n
    obtain ⟨kn, hnorm, hpd, ⟨rn, hrn⟩, hvar⟩ :=
      hFam (n + 1 : ℝ) ((1 / 2 : ℝ) ^ (n + 1)) (by positivity) (by positivity)
    exact ⟨kn, rn, hnorm, hpd, hrn, hvar⟩
  choose k_seq r_raw hk_norm hk_pd hk_decay hk_var using hex
  let R : ℕ → ℝ := fun n ↦ Nat.rec (max 1 (r_raw 0))
    (fun m prev ↦ max (max (m + 2 : ℝ) (prev + 1)) (r_raw (m + 1))) n
  have hR_raw : ∀ n : ℕ, r_raw n ≤ R n := by
    intro n; cases n with
    | zero => exact le_max_right _ _
    | succ m => exact le_max_right _ _
  have hR_nat : ∀ n : ℕ, (n + 1 : ℝ) ≤ R n := by
    intro n; cases n with
    | zero => push_cast; exact (zero_add (1 : ℝ)).trans_le (le_max_left 1 (r_raw 0))
    | succ m =>
      have h1 : (m + 2 : ℝ) ≤ R (m + 1) := (le_max_left _ _).trans (le_max_left _ _)
      push_cast; linarith
  have hR_mono : Monotone R := monotone_nat_of_le_succ fun n ↦ by
    have hstep : R n + 1 ≤ R (n + 1) := (le_max_right _ _).trans (le_max_left _ _)
    linarith
  let g_seq (n : ℕ) (u v : V) : ℝ := 1 - k_seq n u v
  have hg_bounds : ∀ n u v, 0 ≤ g_seq n u v ∧ g_seq n u v ≤ 2 := fun n u v ↦ by
    have habs := abs_le.mp ((hk_pd n).abs_le_one_of_isNormalized (hk_norm n) u v)
    exact ⟨by dsimp [g_seq]; linarith, by dsimp [g_seq]; linarith⟩
  have hg_cnd : ∀ n, IsCondNegDefKernel (g_seq n) := fun n ↦ by
    rw [isCondNegDefKernel_iff_tauCeti]
    refine ⟨fun u v ↦ (hg_bounds n u v).1,
      fun u ↦ by simp [g_seq, isNormalizedKernel_iff.mp (hk_norm n) u], ?_⟩
    have hpsdC := isPosDefKernel_iff_posSemidef_complex.mp (hk_pd n)
    exact TauCeti.isConditionallyNegDef_const_sub_re hpsdC 1
  have hgeom_sum : Summable (fun m : ℕ ↦ (1 / 2 : ℝ) ^ (m + 1)) :=
    (summable_geometric_two).mul_right (1 / 2) |>.congr fun m ↦ by ring
  have hgeom_tsum : ∑' m : ℕ, (1 / 2 : ℝ) ^ (m + 1) = 1 := by
    have h := tsum_geometric_two
    have hshift : (fun m : ℕ ↦ (1 / 2 : ℝ) ^ (m + 1)) =
        fun m : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m := by
      ext m; ring
    rw [hshift, tsum_mul_left, h]; norm_num
  have hg_sum : ∀ u v : V, Summable (fun n ↦ g_seq n u v) ∧
      (∑' n : ℕ, g_seq n u v) ≤ 2 * (G.dist u v : ℝ) + 1 := fun u v ↦ by
    let d : ℕ := G.dist u v
    have htail_le : ∀ m : ℕ, g_seq (m + d) u v ≤ (1 / 2 : ℝ) ^ (m + 1) := fun m ↦ by
      have hd_le : (G.dist u v : ℝ) ≤ ((m + d : ℕ) + 1 : ℝ) := by
        exact_mod_cast (by omega : d ≤ m + d + 1)
      have hlt := (abs_lt.mp (hk_var (m + d) u v hd_le)).2
      have hpow : (1 / 2 : ℝ) ^ (m + d + 1) ≤ (1 / 2 : ℝ) ^ (m + 1) :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
      exact hlt.le.trans hpow
    have htail_sum : Summable (fun m : ℕ ↦ g_seq (m + d) u v) :=
      Summable.of_nonneg_of_le (fun m ↦ (hg_bounds (m + d) u v).1) htail_le hgeom_sum
    have hfull_sum : Summable (fun n : ℕ ↦ g_seq n u v) := (summable_nat_add_iff d).mp htail_sum
    refine ⟨hfull_sum, ?_⟩
    rw [← hfull_sum.sum_add_tsum_nat_add d]
    have hfin_le : ∑ i ∈ Finset.range d, g_seq i u v ≤ 2 * (d : ℝ) := by
      calc ∑ i ∈ Finset.range d, g_seq i u v
          ≤ ∑ _ ∈ Finset.range d, (2 : ℝ) := Finset.sum_le_sum fun i _ ↦ (hg_bounds i u v).2
        _ = 2 * (d : ℝ) := by simp [mul_comm]
    have htail_tsum_le : (∑' m : ℕ, g_seq (m + d) u v) ≤ 1 :=
      (htail_sum.tsum_le_tsum htail_le hgeom_sum).trans_eq hgeom_tsum
    linarith
  let k (u v : V) : ℝ := ∑' n : ℕ, g_seq n u v
  have hk_cnd : IsCondNegDefKernel k := by
    rw [isCondNegDefKernel_iff]
    refine ⟨fun u v ↦ tsum_nonneg fun n ↦ (hg_bounds n u v).1,
      fun u ↦ by simp [k, (hg_cnd _).diag_zero u],
      fun u v ↦ tsum_congr fun n ↦ (hg_cnd n).symm u v,
      fun m x a ha ↦ ?_⟩
    have hterm_sum : ∀ i j : Fin m, Summable (fun n : ℕ ↦ a i * a j * g_seq n (x i) (x j)) :=
      fun i j ↦ (hg_sum (x i) (x j)).1.mul_left (a i * a j)
    have hrow : ∀ i : Fin m, ∑ j, ∑' n : ℕ, a i * a j * g_seq n (x i) (x j) =
        ∑' n : ℕ, ∑ j, a i * a j * g_seq n (x i) (x j) :=
      fun i ↦ (Summable.tsum_finsetSum fun j _ ↦ hterm_sum i j).symm
    have hswap : ∑ i, ∑ j, a i * a j * k (x i) (x j) =
        ∑' n : ℕ, ∑ i, ∑ j, a i * a j * g_seq n (x i) (x j) := by
      simp_rw [k, ← tsum_mul_left, hrow]
      exact (Summable.tsum_finsetSum fun i _ ↦ summable_sum fun j _ ↦ hterm_sum i j).symm
    rw [hswap]
    have hneg_tsum : 0 ≤ ∑' n : ℕ, -(∑ i, ∑ j, a i * a j * g_seq n (x i) (x j)) :=
      tsum_nonneg fun n ↦ neg_nonneg.mpr ((hg_cnd n).isConditionallyNegDef.fin_sum_nonpos x ha)
    rw [tsum_neg] at hneg_tsum
    linarith
  let S_idx (t : ℝ) : Finset ℕ :=
    @Finset.filter ℕ (fun n ↦ R n < t) (Classical.decPred _) (Finset.range ⌈max 0 t⌉₊)
  let ρ₁ (t : ℝ) : ℝ := (1 / 2 : ℝ) * ((S_idx t).card : ℝ)
  let ρ₂ (t : ℝ) : ℝ := 2 * max 0 t + 1
  have hρ₁_mono : Monotone ρ₁ := fun t₁ t₂ ht ↦ by
    dsimp [ρ₁]
    gcongr
    intro n hn
    simp only [S_idx, Finset.mem_filter, Finset.mem_range] at hn ⊢
    exact ⟨hn.1.trans_le (Nat.ceil_mono (max_le_max le_rfl ht)), hn.2.trans_le ht⟩
  have hρ₂_mono : Monotone ρ₂ := fun t₁ t₂ ht ↦ by
    dsimp [ρ₂]; linarith [max_le_max (le_refl (0 : ℝ)) ht]
  have hρ₁_tend : Tendsto ρ₁ atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro B
    let M : ℕ := ⌈max 0 (2 * B)⌉₊
    refine ⟨R M + 1, fun t ht ↦ ?_⟩
    have hsub : Finset.range M ⊆ S_idx t := by
      intro n hn
      rw [Finset.mem_range] at hn
      have hRn : R n < t := (hR_mono hn.le).trans_lt (by linarith)
      have hn_lt : n < ⌈max 0 t⌉₊ := by
        have hcast : ((n + 1 : ℕ) : ℝ) ≤ (⌈max 0 t⌉₊ : ℝ) := by
          push_cast
          exact (hR_nat n).trans (hRn.le.trans ((le_max_right 0 t).trans (Nat.le_ceil _)))
        exact_mod_cast hcast
      exact (@Finset.mem_filter ℕ (fun n ↦ R n < t) (Classical.decPred _) _ _).mpr
        ⟨Finset.mem_range.mpr hn_lt, hRn⟩
    have hcard : (M : ℝ) ≤ ((S_idx t).card : ℝ) := by
      exact_mod_cast (Finset.card_range M ▸ Finset.card_le_card hsub)
    have hBM : 2 * B ≤ (M : ℝ) := (le_max_right 0 (2 * B)).trans (Nat.le_ceil _)
    dsimp [ρ₁]
    linarith
  refine ⟨k, ρ₁, ρ₂, hk_cnd, hρ₁_mono, hρ₂_mono, hρ₁_tend, fun u v ↦ ⟨?_, ?_⟩⟩
  · have hterm_ge : ∀ n ∈ S_idx (G.dist u v), (1 / 2 : ℝ) ≤ g_seq n u v := fun n hn ↦ by
      have hRn : R n < (G.dist u v : ℝ) :=
        ((@Finset.mem_filter ℕ _ (Classical.decPred _) _ _).mp hn).2
      have hlt : k_seq n u v < 1 / 2 := hk_decay n u v ((hR_raw n).trans_lt hRn)
      dsimp [g_seq]; linarith
    calc ρ₁ (G.dist u v)
        = ∑ _ ∈ S_idx (G.dist u v), (1 / 2 : ℝ) := by simp [ρ₁, mul_comm]
      _ ≤ ∑ n ∈ S_idx (G.dist u v), g_seq n u v := Finset.sum_le_sum hterm_ge
      _ ≤ k u v :=
        (hg_sum u v).1.sum_le_tsum (S_idx (G.dist u v)) (fun n _ ↦ (hg_bounds n u v).1)
  · have hmax : max 0 (G.dist u v : ℝ) = (G.dist u v : ℝ) := max_eq_right (Nat.cast_nonneg _)
    dsimp [ρ₂]
    rw [hmax]
    exact (hg_sum u v).2

private lemma graphAdmitsHilbertCoarseEmbedding_iff_cnd_aux {V : Type u} (G : SimpleGraph V)
    (hG : G.Connected) :
    GraphAdmitsHilbertCoarseEmbedding G hG ↔
      ∃ (k : V → V → ℝ) (ρ₁ ρ₂ : ℝ → ℝ),
        IsCondNegDefKernel k ∧ Monotone ρ₁ ∧ Monotone ρ₂ ∧
          Filter.Tendsto ρ₁ Filter.atTop Filter.atTop ∧
          ∀ u v : V, ρ₁ (G.dist u v) ≤ k u v ∧ k u v ≤ ρ₂ (G.dist u v) := by
  rw [graphAdmitsHilbertCoarseEmbedding_def,
    @admitsHilbertCoarseEmbedding_iff_control V hG.metricSpace.toPseudoMetricSpace]
  refine ⟨fun ⟨H, nH, iH, cH, f, ρ₁, ρ₂, hρ₁, hρ₂, _, ht, hb⟩ ↦ ?_,
    fun ⟨k, ρ₁, ρ₂, hk, hρ₁, hρ₂, ht, hb⟩ ↦ ?_⟩
  · let k : V → V → ℝ := fun u v ↦ ‖f u - f v‖ ^ 2
    let ρ₁' : ℝ → ℝ := fun t ↦ max 0 (ρ₁ t) ^ 2
    let ρ₂' : ℝ → ℝ := fun t ↦ max 0 (ρ₂ t) ^ 2
    have hρ₁' : Monotone ρ₁' := fun a b hab ↦
      pow_le_pow_left₀ (le_max_left 0 _) (max_le_max le_rfl (hρ₁ hab)) 2
    have hρ₂' : Monotone ρ₂' := fun a b hab ↦
      pow_le_pow_left₀ (le_max_left 0 _) (max_le_max le_rfl (hρ₂ hab)) 2
    have ht' : Tendsto ρ₁' atTop atTop := by
      rw [Filter.tendsto_atTop_atTop] at ht ⊢
      intro B
      obtain ⟨r₀, hr₀⟩ := ht (Real.sqrt (max 0 B))
      refine ⟨r₀, fun t ht_ge ↦ ?_⟩
      have h1 : Real.sqrt (max 0 B) ≤ max 0 (ρ₁ t) :=
        (hr₀ t ht_ge).trans (le_max_right 0 (ρ₁ t))
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rw [Real.sq_sqrt (le_max_left 0 B)] at hsq
      exact (le_max_right 0 B).trans hsq
    refine ⟨k, ρ₁', ρ₂', isCondNegDefKernel_norm_sub_sq f, hρ₁', hρ₂', ht', fun u v ↦ ?_⟩
    have huv := hb u v
    change ρ₁ (G.dist u v : ℝ) ≤ ‖f u - f v‖ ∧ ‖f u - f v‖ ≤ ρ₂ (G.dist u v : ℝ) at huv
    exact ⟨pow_le_pow_left₀ (le_max_left 0 _) (max_le (norm_nonneg _) huv.1) 2,
      pow_le_pow_left₀ (norm_nonneg _) (huv.2.trans (le_max_right 0 _)) 2⟩
  · obtain ⟨H, nH, iH, cH, f, hfk⟩ := isCondNegDefKernel_iff_hilbert.mp hk
    let ρ₁' : ℝ → ℝ := fun t ↦ Real.sqrt (ρ₁ t)
    let ρ₂' : ℝ → ℝ := fun t ↦ Real.sqrt (max 0 (ρ₂ t))
    have ht' : Tendsto ρ₁' atTop atTop := by
      rw [Filter.tendsto_atTop_atTop] at ht ⊢
      intro B
      obtain ⟨r₀, hr₀⟩ := ht (max 0 B ^ 2)
      refine ⟨r₀, fun t ht_ge ↦ ?_⟩
      calc B ≤ max 0 B := le_max_right 0 B
        _ = Real.sqrt (max 0 B ^ 2) := (Real.sqrt_sq (le_max_left 0 B)).symm
        _ ≤ Real.sqrt (ρ₁ t) := Real.sqrt_le_sqrt (hr₀ t ht_ge)
    refine ⟨H, nH, iH, cH, f, ρ₁', ρ₂', fun _ _ hab ↦ Real.sqrt_le_sqrt (hρ₁ hab),
      fun _ _ hab ↦ Real.sqrt_le_sqrt (max_le_max le_rfl (hρ₂ hab)),
      fun _ _ ↦ Real.sqrt_nonneg _, ht', fun u v ↦ ?_⟩
    change ρ₁' (G.dist u v : ℝ) ≤ ‖f u - f v‖ ∧ ‖f u - f v‖ ≤ ρ₂' (G.dist u v : ℝ)
    have hnorm : Real.sqrt (k u v) = ‖f u - f v‖ := by
      rw [hfk u v, Real.sqrt_sq (norm_nonneg _)]
    exact ⟨(Real.sqrt_le_sqrt (hb u v).1).trans_eq hnorm,
      hnorm.symm.trans_le (Real.sqrt_le_sqrt ((hb u v).2.trans (le_max_right 0 _)))⟩

/-- Sufficient condition for `GraphAdmitsHilbertCoarseEmbedding` from normalized positive definite
kernels with $(R, \varepsilon)$-variation and $< 1/2$ decay beyond a large radius. -/
theorem graphAdmitsHilbertCoarseEmbedding_of_posDef_family {V : Type u} (G : SimpleGraph V)
    (hG : G.Connected)
    (hFam : ∀ (R ε : ℝ), 0 < R → 0 < ε → ∃ k : V → V → ℝ,
      IsNormalizedKernel k ∧ IsPosDefKernel k ∧
        (∃ r₀ : ℝ, ∀ u v : V, r₀ < (G.dist u v : ℝ) → k u v < 1 / 2) ∧
        (∀ u v : V, (G.dist u v : ℝ) ≤ R → |1 - k u v| < ε)) :
    GraphAdmitsHilbertCoarseEmbedding G hG :=
  (graphAdmitsHilbertCoarseEmbedding_iff_cnd_aux G hG).mpr (exists_cnd_of_posDef_family G hFam)

/-- Three-way kernel characterization of Hilbert coarse embeddability for a connected graph $G$:
coarse embeddability into a Hilbert space, existence of a conditionally negative definite kernel
with proper lower and upper metric controls, and existence of normalized positive definite kernels
with $(R, \varepsilon)$-variation that tend to zero off tubes are all equivalent. -/
theorem graphAdmitsHilbertCoarseEmbedding_tfae {V : Type u} (G : SimpleGraph V)
    (hG : G.Connected) :
    [GraphAdmitsHilbertCoarseEmbedding G hG,
      ∃ (k : V → V → ℝ) (ρ₁ ρ₂ : ℝ → ℝ),
        IsCondNegDefKernel k ∧ Monotone ρ₁ ∧ Monotone ρ₂ ∧
          Filter.Tendsto ρ₁ Filter.atTop Filter.atTop ∧
          ∀ u v : V, ρ₁ (G.dist u v) ≤ k u v ∧ k u v ≤ ρ₂ (G.dist u v),
      ∀ R > 0, ∀ ε > 0, ∃ k : V → V → ℝ,
        IsNormalizedKernel k ∧ IsPosDefKernel k ∧
          Filter.Tendsto
            (fun r : ℝ ↦ sSup {x : ℝ | ∃ u v : V, r ≤ (G.dist u v : ℝ) ∧ x = k u v})
            Filter.atTop (𝓝 0) ∧
          ∀ u v : V, (G.dist u v : ℝ) ≤ R → |1 - k u v| < ε].TFAE := by
  tfae_have 1 ↔ 2 := graphAdmitsHilbertCoarseEmbedding_iff_cnd_aux G hG
  tfae_have 2 → 3 := by
    rintro ⟨k, ρ₁, ρ₂, hk, hρ₁, hρ₂, ht, hb⟩ R hR ε hε
    let M : ℝ := max 1 (ρ₂ R)
    have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
    let lam : ℝ := ε / (2 * M)
    have hlam : 0 < lam := div_pos hε (by positivity)
    let k_lam : V → V → ℝ := fun u v ↦ Real.exp (-(lam * k u v))
    have hnorm : IsNormalizedKernel k_lam := isNormalizedKernel_iff.mpr fun u ↦ by
      simp [k_lam, hk.diag_zero u]
    have hpd : IsPosDefKernel k_lam :=
      (isCondNegDefKernel_iff_schoenberg.mp hk).2.2 lam hlam.le
    let S (r : ℝ) : Set ℝ := {x : ℝ | ∃ u v : V, r ≤ (G.dist u v : ℝ) ∧ x = k_lam u v}
    have hS0 : ∀ r : ℝ, 0 ≤ sSup (S r) := fun r ↦
      Real.sSup_nonneg (by rintro x ⟨u, v, _, rfl⟩; exact (Real.exp_pos _).le)
    have hSle : ∀ r : ℝ, sSup (S r) ≤ Real.exp (-(lam * max 0 (ρ₁ r))) := fun r ↦
      Real.sSup_le (by
        rintro x ⟨u, v, hruv, rfl⟩
        have hkuv : max 0 (ρ₁ r) ≤ k u v :=
          max_le (hk.nonneg u v) ((hρ₁ hruv).trans (hb u v).1)
        exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hkuv hlam.le)))
        (Real.exp_pos _).le
    have hupp_tend : Tendsto (fun r : ℝ ↦ Real.exp (-(lam * max 0 (ρ₁ r)))) atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      rw [Filter.tendsto_atTop_atBot]
      intro B
      obtain ⟨r₀, hr₀⟩ := Filter.tendsto_atTop_atTop.mp ht ((-B) / lam)
      refine ⟨r₀, fun r hr ↦ ?_⟩
      have h1 : (-B) / lam ≤ max 0 (ρ₁ r) := (hr₀ r hr).trans (le_max_right 0 (ρ₁ r))
      have h2 : -B ≤ lam * max 0 (ρ₁ r) := (div_le_iff₀' hlam).mp h1
      linarith
    have hStend : Tendsto (fun r : ℝ ↦ sSup (S r)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupp_tend hS0 hSle
    refine ⟨k_lam, hnorm, hpd, hStend, fun u v huv ↦ ?_⟩
    have hkuv0 : 0 ≤ lam * k u v := mul_nonneg hlam.le (hk.nonneg u v)
    have hexp_le1 : k_lam u v ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hexp_low : 1 - lam * k u v ≤ k_lam u v := by
      have h := Real.add_one_le_exp (-(lam * k u v))
      dsimp [k_lam]; linarith
    have hkM : k u v ≤ M := ((hb u v).2.trans (hρ₂ huv)).trans (le_max_right 1 _)
    rw [abs_of_nonneg (by linarith)]
    calc 1 - k_lam u v
        ≤ lam * k u v := by linarith
      _ ≤ lam * M := mul_le_mul_of_nonneg_left hkM hlam.le
      _ = ε / 2 := by dsimp [lam]; field_simp [hM.ne']
      _ < ε := half_lt_self hε
  tfae_have 3 → 1 := by
    intro h3
    refine graphAdmitsHilbertCoarseEmbedding_of_posDef_family G hG fun R ε hR hε ↦ ?_
    obtain ⟨k, hnorm, hpd, htend, hvar⟩ := h3 R hR ε hε
    obtain ⟨r₀, hr₀⟩ := (tendsto_order.mp htend).2 (1 / 2) (by norm_num) |> eventually_atTop.mp
    refine ⟨k, hnorm, hpd, ⟨r₀, fun u v huv ↦ ?_⟩, hvar⟩
    let S_uv : Set ℝ :=
      {x : ℝ | ∃ u' v' : V, (G.dist u v : ℝ) ≤ (G.dist u' v' : ℝ) ∧ x = k u' v'}
    have hbdd : BddAbove S_uv := ⟨1, by
      rintro x ⟨u', v', _, rfl⟩
      exact (le_abs_self _).trans (hpd.abs_le_one_of_isNormalized hnorm u' v')⟩
    exact (le_csSup hbdd ⟨u, v, le_rfl, rfl⟩).trans_lt (hr₀ (G.dist u v : ℝ) huv.le)
  tfae_finish

/-- Equivalence between `GraphAdmitsHilbertCoarseEmbedding` and the existence of a conditionally
negative definite kernel with monotone lower and upper metric controls. -/
theorem graphAdmitsHilbertCoarseEmbedding_iff_cnd {V : Type u} (G : SimpleGraph V)
    (hG : G.Connected) :
    GraphAdmitsHilbertCoarseEmbedding G hG ↔
      ∃ (k : V → V → ℝ) (ρ₁ ρ₂ : ℝ → ℝ),
        IsCondNegDefKernel k ∧ Monotone ρ₁ ∧ Monotone ρ₂ ∧
          Filter.Tendsto ρ₁ Filter.atTop Filter.atTop ∧
          ∀ u v : V, ρ₁ (G.dist u v) ≤ k u v ∧ k u v ≤ ρ₂ (G.dist u v) :=
  graphAdmitsHilbertCoarseEmbedding_iff_cnd_aux G hG

/-- Equivalence between `GraphAdmitsHilbertCoarseEmbedding` and the existence of normalized
positive definite kernels with $(R, \varepsilon)$-variation tending to zero off tubes. -/
theorem graphAdmitsHilbertCoarseEmbedding_iff_posDef_variation {V : Type u} (G : SimpleGraph V)
    (hG : G.Connected) :
    GraphAdmitsHilbertCoarseEmbedding G hG ↔
      ∀ R > 0, ∀ ε > 0, ∃ k : V → V → ℝ,
        IsNormalizedKernel k ∧ IsPosDefKernel k ∧
          Filter.Tendsto
            (fun r : ℝ ↦ sSup {x : ℝ | ∃ u v : V, r ≤ (G.dist u v : ℝ) ∧ x = k u v})
            Filter.atTop (𝓝 0) ∧
          ∀ u v : V, (G.dist u v : ℝ) ≤ R → |1 - k u v| < ε :=
  (graphAdmitsHilbertCoarseEmbedding_tfae G hG).out 1 3

/-- Nonnegative control-function form of `graphAdmitsHilbertCoarseEmbedding_iff_cnd`: extracts a
conditionally negative definite kernel $k$ and monotone nonnegative controls $\rho_1, \rho_2 \ge 0$
with $\rho_1(t) \to \infty$ as $t \to \infty$. -/
theorem GraphAdmitsHilbertCoarseEmbedding.exists_cnd_nonneg {V : Type u} {G : SimpleGraph V}
    {hG : G.Connected} (hEmb : GraphAdmitsHilbertCoarseEmbedding G hG) :
    ∃ (k : V → V → ℝ) (ρ₁ ρ₂ : ℝ → ℝ),
      IsCondNegDefKernel k ∧ Monotone ρ₁ ∧ Monotone ρ₂ ∧ (∀ t, 0 ≤ ρ₁ t) ∧ (∀ t, 0 ≤ ρ₂ t) ∧
        Filter.Tendsto ρ₁ Filter.atTop Filter.atTop ∧
        ∀ u v : V, ρ₁ (G.dist u v) ≤ k u v ∧ k u v ≤ ρ₂ (G.dist u v) := by
  obtain ⟨k, ρ₁, ρ₂, hk, hρ₁, hρ₂, ht, hb⟩ :=
    (graphAdmitsHilbertCoarseEmbedding_iff_cnd G hG).mp hEmb
  refine ⟨k, fun t ↦ max 0 (ρ₁ t), fun t ↦ max 0 (ρ₂ t), hk,
    fun _ _ hab ↦ max_le_max le_rfl (hρ₁ hab), fun _ _ hab ↦ max_le_max le_rfl (hρ₂ hab),
    fun _ ↦ le_max_left 0 _, fun _ ↦ le_max_left 0 _,
    Filter.tendsto_atTop_mono (fun _ ↦ le_max_right 0 _) ht,
    fun u v ↦ ⟨max_le (hk.nonneg u v) (hb u v).1, (hb u v).2.trans (le_max_right 0 _)⟩⟩

end CoarseEmbeddabilityKernels

end Papers.arxiv_2406_04222
