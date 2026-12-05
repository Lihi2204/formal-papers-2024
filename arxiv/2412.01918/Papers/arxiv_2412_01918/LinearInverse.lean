module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph W. Jerome, "Linear Reduction and
   Homotopy Control for Steady Drift-Diffusion Systems in Narrow Convex Domains",
   arXiv:2412.01918 (v1), https://arxiv.org/abs/2412.01918. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ConvexPolyhedronSobolev.FacetRegularity
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Papers.arxiv_2412_01918.LinearInverseBounds
public import Papers.arxiv_2412_01918.ZeroParamAndLinearInverse

import PaperLib.Analysis.Convolution.TemporalMultiplier
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Linearized Invertibility on Narrow Convex Domains (`Proposition 3.4`)

This module formalizes the sharp linearized invertibility proof for Section 3.5 (`Proposition 3.4`)
of Joseph W. Jerome, *Linear Reduction and Homotopy Control for Steady Drift-Diffusion Systems in
Narrow Convex Domains* (`arXiv:2412.01918v1`), under standard Lean axioms (see
`LinearInverseCounterexample` for the counterexample to the uniform bound $M = 2$):

* `linearInverseNormBound` and `linearInverseWidthThreshold`: the sharp data-dependent uniform
  inverse norm bound $M = 2 \max(\|(-\Delta_D)^{-1}\|_{L^2 \to W^{2,2}}, \frac{3}{2 d_n},
  \frac{3}{2 d_p})$ and positive width threshold $d_1(R) > 0$.
* `driftDiffusionFhCLE`, `driftDiffusionFhCLE_apply`, and `norm_driftDiffusionFhCLE_symm_le`:
  invertibility of $F_h(h, \lambda)$ for $\|h\|_{\mathcal{H}} \le R$, $\lambda \in [0, 1]$, and
  $0 < d \le d_1(R)$ via Neumann inversion (`ContinuousLinearMap.oneSubCLE`) around the diagonal
  Laplacian operator, together with the uniform inverse bound
  $\|(F_h(h, \lambda))^{-1}\| \le M$.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace NNReal Real Topology

namespace Papers.arxiv_2412_01918

/-! ### Section 3: Contractive Perturbation and Invertibility of $F_h$ (`Proposition 3.4`) -/

section LinearizedInvertibility

private instance instFactOneLeFourLI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

private lemma holderTriple_two_two_one_LI : ENNReal.HolderTriple 2 2 1 := ⟨by
  change ((2 : ℝ≥0) : ℝ≥0∞)⁻¹ + ((2 : ℝ≥0) : ℝ≥0∞)⁻¹ = ((1 : ℝ≥0) : ℝ≥0∞)⁻¹
  rw [← ENNReal.coe_inv (by positivity), ← ENNReal.coe_inv (by positivity),
    ← ENNReal.coe_add, ENNReal.coe_inj]
  norm_num⟩

private lemma holderTriple_four_four_two_LI : ENNReal.HolderTriple 4 4 2 := ⟨by
  change ((4 : ℝ≥0) : ℝ≥0∞)⁻¹ + ((4 : ℝ≥0) : ℝ≥0∞)⁻¹ = ((2 : ℝ≥0) : ℝ≥0∞)⁻¹
  rw [← ENNReal.coe_inv (by positivity), ← ENNReal.coe_inv (by positivity),
    ← ENNReal.coe_add, ENNReal.coe_inj]
  norm_num⟩

private lemma integrable_inner_of_memLp_LI {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f g : α → E}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x ↦ ⟪f x, g x⟫_ℝ) μ :=
  have : ENNReal.HolderTriple 2 2 1 := holderTriple_two_two_one_LI
  (hf.norm.integrable_mul hg.norm).mono'
    (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)

private lemma setIntegral_abs_mul_le_l2_LI {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ x, |f x| * |g x| ∂μ ≤ (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal := by
  have : ENNReal.HolderTriple 2 2 1 := holderTriple_two_two_one_LI
  have hmul := eLpNorm_smul_le_mul_eLpNorm hf.aestronglyMeasurable hg.aestronglyMeasurable
    (hpqr := holderTriple_two_two_one_LI)
  have hint : Integrable (fun x ↦ |f x| * |g x|) μ := hf.norm.integrable_mul hg.norm
  have hof : ENNReal.ofReal (∫ x, |f x| * |g x| ∂μ) = ∫⁻ x, ‖(f • g) x‖ₑ ∂μ := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun _ ↦ by positivity)]
    refine lintegral_congr fun x ↦ ?_
    change ENNReal.ofReal (|f x| * |g x|) = ‖f x * g x‖ₑ
    rw [← ofReal_norm, Real.norm_eq_abs, abs_mul]
  have hle_enn : ENNReal.ofReal (∫ x, |f x| * |g x| ∂μ) ≤ eLpNorm f 2 μ * eLpNorm g 2 μ := by
    rw [hof,
      ← eLpNorm_one_eq_lintegral_eNorm (hf.aestronglyMeasurable.smul hg.aestronglyMeasurable)]
    exact hmul
  have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top) hle_enn
  rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ by positivity), ENNReal.toReal_mul] at hto

private noncomputable def linearInverseDiagCLE {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (P : DriftDiffusionParams N Omega) :
    DriftDiffusionState N Omega ≃L[ℝ] DriftDiffusionCodomain N Omega :=
  let E₁ := convexDirichletLaplacianCLE hN hne hbdd hconv
  let L₀ := dirichletLaplacianCLEOfBounded hN hbdd
  { toFun := fun h' ↦ (E₁ h'.1, P.d_n • L₀ h'.2.1, P.d_p • L₀ h'.2.2)
    invFun := fun g ↦ (E₁.symm g.1, L₀.symm (P.d_n⁻¹ • g.2.1), L₀.symm (P.d_p⁻¹ • g.2.2))
    map_add' := fun x y ↦ Prod.ext (E₁.map_add x.1 y.1) (Prod.ext
      ((congrArg (P.d_n • ·) (L₀.map_add x.2.1 y.2.1)).trans
        (smul_add P.d_n (L₀ x.2.1) (L₀ y.2.1)))
      ((congrArg (P.d_p • ·) (L₀.map_add x.2.2 y.2.2)).trans
        (smul_add P.d_p (L₀ x.2.2) (L₀ y.2.2))))
    map_smul' := fun r x ↦ Prod.ext (E₁.map_smul r x.1) (Prod.ext
      ((congrArg (P.d_n • ·) (L₀.map_smul r x.2.1)).trans
        (smul_comm P.d_n r (L₀ x.2.1)))
      ((congrArg (P.d_p • ·) (L₀.map_smul r x.2.2)).trans
        (smul_comm P.d_p r (L₀ x.2.2))))
    left_inv := fun x ↦ Prod.ext (E₁.symm_apply_apply x.1) (Prod.ext
      ((congrArg (fun z ↦ L₀.symm z)
        ((mul_smul P.d_n⁻¹ P.d_n (L₀ x.2.1)).symm.trans
          ((congrArg (· • L₀ x.2.1) (inv_mul_cancel₀ P.hd_n.ne')).trans
            (one_smul ℝ (L₀ x.2.1))))).trans (L₀.symm_apply_apply x.2.1))
      ((congrArg (fun z ↦ L₀.symm z)
        ((mul_smul P.d_p⁻¹ P.d_p (L₀ x.2.2)).symm.trans
          ((congrArg (· • L₀ x.2.2) (inv_mul_cancel₀ P.hd_p.ne')).trans
            (one_smul ℝ (L₀ x.2.2))))).trans (L₀.symm_apply_apply x.2.2)))
    right_inv := fun g ↦ Prod.ext (E₁.apply_symm_apply g.1) (Prod.ext
      ((congrArg (P.d_n • ·) (L₀.apply_symm_apply (P.d_n⁻¹ • g.2.1))).trans
        ((mul_smul P.d_n P.d_n⁻¹ g.2.1).symm.trans
          ((congrArg (· • g.2.1) (mul_inv_cancel₀ P.hd_n.ne')).trans (one_smul ℝ g.2.1))))
      ((congrArg (P.d_p • ·) (L₀.apply_symm_apply (P.d_p⁻¹ • g.2.2))).trans
        ((mul_smul P.d_p P.d_p⁻¹ g.2.2).symm.trans
          ((congrArg (· • g.2.2) (mul_inv_cancel₀ P.hd_p.ne')).trans (one_smul ℝ g.2.2)))))
    continuous_toFun :=
      (E₁.continuous.comp continuous_fst).prodMk
        (((continuous_const_smul P.d_n).comp (L₀.continuous.comp
          (continuous_fst.comp continuous_snd))).prodMk
          ((continuous_const_smul P.d_p).comp (L₀.continuous.comp
            (continuous_snd.comp continuous_snd))))
    continuous_invFun :=
      (E₁.symm.continuous.comp continuous_fst).prodMk
        ((L₀.symm.continuous.comp ((continuous_const_smul P.d_n⁻¹).comp
          (continuous_fst.comp continuous_snd))).prodMk
          (L₀.symm.continuous.comp ((continuous_const_smul P.d_p⁻¹).comp
            (continuous_snd.comp continuous_snd)))) }

private lemma linearInverseDiagCLE_fst {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (P : DriftDiffusionParams N Omega) (h' : DriftDiffusionState N Omega) :
    (linearInverseDiagCLE hN hne hbdd hconv P h').1 =
      -wkpLaplacian (h'.1 : TauCeti.Wkp volume Omega 2 2) :=
  convexDirichletLaplacianCLE_apply hN hne hbdd hconv h'.1

private lemma real_inner_smul_left_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : ℝ) (v w : E) : c * ⟪v, w⟫_ℝ = ⟪c • v, w⟫_ℝ := by
  rw [inner_smul_left, RCLike.conj_to_real]

private lemma linearInverseDiagCLE_snd_fst {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (P : DriftDiffusionParams N Omega) (h' : DriftDiffusionState N Omega)
    (φ : TauCeti.W1p0 volume Omega 2) :
    (linearInverseDiagCLE hN hne hbdd hconv P h').2.1 φ =
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
        ⟪P.d_n • TauCeti.W1p.gradient (h'.2.1 : TauCeti.W1p volume Omega 2) x,
          TauCeti.W1p.gradient (φ : TauCeti.W1p volume Omega 2) x⟫_ℝ := by
  have hact : (linearInverseDiagCLE hN hne hbdd hconv P h').2.1 φ =
      P.d_n * dirichletLaplacianCLEOfBounded hN hbdd h'.2.1 φ := rfl
  refine (hact.trans ((congrArg (P.d_n * ·)
    (dirichletLaplacianCLEOfBounded_apply hN hbdd h'.2.1 φ)).trans
    (integral_const_mul P.d_n _).symm)).trans ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  exact real_inner_smul_left_eq P.d_n _ _

private lemma linearInverseDiagCLE_snd_snd {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (P : DriftDiffusionParams N Omega) (h' : DriftDiffusionState N Omega)
    (ψ : TauCeti.W1p0 volume Omega 2) :
    (linearInverseDiagCLE hN hne hbdd hconv P h').2.2 ψ =
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
        ⟪P.d_p • TauCeti.W1p.gradient (h'.2.2 : TauCeti.W1p volume Omega 2) x,
          TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Omega 2) x⟫_ℝ := by
  have hact : (linearInverseDiagCLE hN hne hbdd hconv P h').2.2 ψ =
      P.d_p * dirichletLaplacianCLEOfBounded hN hbdd h'.2.2 ψ := rfl
  refine (hact.trans ((congrArg (P.d_p * ·)
    (dirichletLaplacianCLEOfBounded_apply hN hbdd h'.2.2 ψ)).trans
    (integral_const_mul P.d_p _).symm)).trans ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  exact real_inner_smul_left_eq P.d_p _ _

private lemma norm_inv_smul_dual_apply_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : StrongDual ℝ E →L[ℝ] F) {M c : ℝ} (hT : ‖T‖ ≤ M) (hc : 0 < c) (hM : 0 ≤ M)
    (x : StrongDual ℝ E) :
    ‖T (c⁻¹ • x)‖ ≤ (M / c) * ‖x‖ := by
  have hns : ‖c⁻¹ • x‖ = c⁻¹ * ‖x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hc.le)]
  calc ‖T (c⁻¹ • x)‖ ≤ ‖T‖ * ‖c⁻¹ • x‖ := T.le_opNorm _
    _ ≤ M * (c⁻¹ * ‖x‖) := mul_le_mul hT hns.le (norm_nonneg _) hM
    _ = (M / c) * ‖x‖ := by rw [div_eq_mul_inv]; ring

private lemma norm_linearInverseDiagCLE_symm_components_le {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (P : DriftDiffusionParams N Omega) {d : ℝ}
    (hwidth : HasDomainWidth (Omega : Set (EuclideanSpace ℝ (Fin N))) d)
    (hd : d ≤ 1) (g : DriftDiffusionCodomain N Omega) :
    ‖((linearInverseDiagCLE hN hne hbdd hconv P).symm g).1‖ ≤
        ‖((convexDirichletLaplacianCLE hN hne hbdd hconv).symm :
          Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) →L[ℝ]
          TauCeti.PDE.DirichletW2p.ZeroTraceW2p volume Omega 2)‖ * ‖g.1‖ ∧
      ‖((linearInverseDiagCLE hN hne hbdd hconv P).symm g).2.1‖ ≤
        ((3 / 2) / P.d_n) * ‖g.2.1‖ ∧
      ‖((linearInverseDiagCLE hN hne hbdd hconv P).symm g).2.2‖ ≤
        ((3 / 2) / P.d_p) * ‖g.2.2‖ := by
  have hL₀ : ‖((dirichletLaplacianCLEOfBounded hN hbdd).symm :
      StrongDual ℝ (TauCeti.W1p0 volume Omega 2) →L[ℝ] TauCeti.W1p0 volume Omega 2)‖ ≤ 3 / 2 :=
    norm_dirichletLaplacianCLEOfBounded_symm_le hN hbdd hwidth hd
  have h1 : ((linearInverseDiagCLE hN hne hbdd hconv P).symm g).1 =
      (convexDirichletLaplacianCLE hN hne hbdd hconv).symm g.1 := rfl
  have h2 : ((linearInverseDiagCLE hN hne hbdd hconv P).symm g).2.1 =
      (dirichletLaplacianCLEOfBounded hN hbdd).symm (P.d_n⁻¹ • g.2.1) := rfl
  have h3 : ((linearInverseDiagCLE hN hne hbdd hconv P).symm g).2.2 =
      (dirichletLaplacianCLEOfBounded hN hbdd).symm (P.d_p⁻¹ • g.2.2) := rfl
  refine ⟨?_, ?_, ?_⟩
  · exact (congrArg norm h1).trans_le (((convexDirichletLaplacianCLE hN hne hbdd hconv).symm :
      Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) →L[ℝ]
      TauCeti.PDE.DirichletW2p.ZeroTraceW2p volume Omega 2).le_opNorm g.1)
  · exact (congrArg norm h2).trans_le (norm_inv_smul_dual_apply_le
      ((dirichletLaplacianCLEOfBounded hN hbdd).symm :
        StrongDual ℝ (TauCeti.W1p0 volume Omega 2) →L[ℝ] TauCeti.W1p0 volume Omega 2)
      hL₀ P.hd_n (by norm_num) g.2.1)
  · exact (congrArg norm h3).trans_le (norm_inv_smul_dual_apply_le
      ((dirichletLaplacianCLEOfBounded hN hbdd).symm :
        StrongDual ℝ (TauCeti.W1p0 volume Omega 2) →L[ℝ] TauCeti.W1p0 volume Omega 2)
      hL₀ P.hd_p (by norm_num) g.2.2)

/-- Sharp data-dependent uniform inverse operator norm bound
$$M = 2 \max\left(\|(-\Delta_D)^{-1}\|_{L^2 \to W^{2,2}}, \frac{3}{2 d_n}, \frac{3}{2 d_p}\right)$$
for $F_h(h, \lambda)^{-1}$ on narrow convex domains (`Proposition 3.4`, repaired). -/
def linearInverseNormBound {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (P : DriftDiffusionParams N Omega) : ℝ :=
  2 * max ‖((convexDirichletLaplacianCLE hN hne hbdd hconv).symm :
      Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) →L[ℝ]
      TauCeti.PDE.DirichletW2p.ZeroTraceW2p volume Omega 2)‖
    (max ((3 / 2) / P.d_n) ((3 / 2) / P.d_p))

/-- Positivity of `linearInverseNormBound`. -/
theorem linearInverseNormBound_pos {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (P : DriftDiffusionParams N Omega) :
    0 < linearInverseNormBound hN hne hbdd hconv P := by
  dsimp only [linearInverseNormBound]
  have h1 : 0 < (3 / 2) / P.d_n := div_pos (by norm_num) P.hd_n
  have h2 : 0 < max ((3 / 2) / P.d_n) ((3 / 2) / P.d_p) := lt_max_of_lt_left h1
  exact mul_pos (by norm_num) (lt_max_of_lt_right h2)

/-- Explicit bound `linearInverseNormBound ≤ 4` on any narrow orthogonal box `polyhedronBox a b`
of width `d ≤ 1` when `P.d_n ≥ 1` and `P.d_p ≥ 1`. -/
theorem linearInverseNormBound_polyhedronBox_le_four {N : ℕ} (hN : N = 2 ∨ N = 3)
    {a b : Fin N → ℝ} (hab : ∀ m : Fin N, a m < b m) {d : ℝ}
    (hwidth : HasDomainWidth (TauCeti.polyhedronBox a b : Set (EuclideanSpace ℝ (Fin N))) d)
    (hd : d ≤ 1) (P : DriftDiffusionParams N (TauCeti.polyhedronBox a b))
    (hd_n : 1 ≤ P.d_n) (hd_p : 1 ≤ P.d_p) :
    linearInverseNormBound hN (TauCeti.nonempty_polyhedronBox hab)
      (TauCeti.isBounded_polyhedronBox a b) (convex_polyhedronBox a b) P ≤ 4 := by
  dsimp only [linearInverseNormBound]
  have hbox := norm_convexDirichletLaplacianCLE_symm_polyhedronBox_le hN hab hwidth hd
  have hn : (3 / 2) / P.d_n ≤ 2 :=
    (div_le_div_of_nonneg_left (by norm_num) one_pos hd_n).trans (by norm_num)
  have hp : (3 / 2) / P.d_p ≤ 2 :=
    (div_le_div_of_nonneg_left (by norm_num) one_pos hd_p).trans (by norm_num)
  have hmax : max _ (max ((3 / 2) / P.d_n) ((3 / 2) / P.d_p)) ≤ 2 :=
    max_le hbox (max_le hn hp)
  linarith

private noncomputable def linearInverseOffDiagScale {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (P : DriftDiffusionParams N Omega) (R : ℝ) : ℝ :=
  let C₆ := Classical.choose (exists_h10_l6_bound hN hne hbdd hconv)
  let C_v4 := Classical.choose (exists_h1_l4_bound hN hbdd hconv)
  let C_g4 := Classical.choose (exists_grad_wkp2_l4_bound hN hbdd hconv)
  let C_Δ := ‖wkpLaplacianL N Omega‖
  let K₂ := ((3 / 2) / P.d_n) * P.c_n * C₆ ^ ((3 : ℝ) / 4) *
    (C_g4 * (max R 0 + ‖P.a_u‖) + (C_g4 + C_Δ * C_v4) * (max R 0 + ‖P.a_n‖))
  let K₃ := ((3 / 2) / P.d_p) * P.c_p * C₆ ^ ((3 : ℝ) / 4) *
    (C_g4 * (max R 0 + ‖P.a_u‖) + (C_g4 + C_Δ * C_v4) * (max R 0 + ‖P.a_p‖))
  max K₂ K₃

private lemma linearInverseOffDiagScale_nonneg {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (P : DriftDiffusionParams N Omega) (R : ℝ) :
    0 ≤ linearInverseOffDiagScale hN hne hbdd hconv P R := by
  dsimp only [linearInverseOffDiagScale]
  have hC6 := (Classical.choose_spec (exists_h10_l6_bound hN hne hbdd hconv)).1.le
  have hCv4 := (Classical.choose_spec (exists_h1_l4_bound hN hbdd hconv)).1.le
  have hCg4 := (Classical.choose_spec (exists_grad_wkp2_l4_bound hN hbdd hconv)).1.le
  have hdn := P.hd_n.le
  have hcn := P.hc_n.le
  exact le_max_of_le_left (by positivity)

/-- Explicit positive domain width threshold $d_1(R) > 0$ from `Proposition 3.4` ensuring that
$F_h(h, \lambda)$ is a continuous linear isomorphism on $\mathcal{H} \to \mathcal{G}$ with
uniform inverse norm bound `linearInverseNormBound` whenever `0 < d ≤ d₁(R)` and
`‖h‖ ≤ R`, `λ ∈ [0, 1]`. -/
def linearInverseWidthThreshold {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (P : DriftDiffusionParams N Omega) (R : ℝ) : ℝ :=
  let C₁ := ‖((convexDirichletLaplacianCLE hN hne hbdd hconv).symm :
    Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) →L[ℝ]
    TauCeti.PDE.DirichletW2p.ZeroTraceW2p volume Omega 2)‖
  let K₂₃ := linearInverseOffDiagScale hN hne hbdd hconv P R
  min 1 (min (Real.sqrt 2 / (4 * max 1 C₁)) (Real.sqrt 2 * (1 / (2 * max 1 K₂₃)) ^ 4))

/-- Positivity of `linearInverseWidthThreshold`. -/
theorem linearInverseWidthThreshold_pos {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (P : DriftDiffusionParams N Omega) (R : ℝ) :
    0 < linearInverseWidthThreshold hN hne hbdd hconv P R := by
  dsimp only [linearInverseWidthThreshold]
  have h1 : 0 < max 1 ‖((convexDirichletLaplacianCLE hN hne hbdd hconv).symm :
      Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) →L[ℝ]
      TauCeti.PDE.DirichletW2p.ZeroTraceW2p volume Omega 2)‖ := lt_max_of_lt_left one_pos
  have h2 : 0 < max 1 (linearInverseOffDiagScale hN hne hbdd hconv P R) :=
    lt_max_of_lt_left one_pos
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  exact lt_min one_pos
    (lt_min (div_pos hs (by positivity)) (mul_pos hs (pow_pos (by positivity) 4)))

/-- Antitonicity of `linearInverseWidthThreshold` in the ball radius `R`. -/
theorem linearInverseWidthThreshold_anti_radius {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (P : DriftDiffusionParams N Omega) {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) :
    linearInverseWidthThreshold hN hne hbdd hconv P R₂ ≤
      linearInverseWidthThreshold hN hne hbdd hconv P R₁ := by
  dsimp only [linearInverseWidthThreshold]
  have hscale : linearInverseOffDiagScale hN hne hbdd hconv P R₁ ≤
      linearInverseOffDiagScale hN hne hbdd hconv P R₂ := by
    dsimp only [linearInverseOffDiagScale]
    have hC6 := (Classical.choose_spec (exists_h10_l6_bound hN hne hbdd hconv)).1.le
    have hCv4 := (Classical.choose_spec (exists_h1_l4_bound hN hbdd hconv)).1.le
    have hCg4 := (Classical.choose_spec (exists_grad_wkp2_l4_bound hN hbdd hconv)).1.le
    have hdn := P.hd_n.le
    have hdp := P.hd_p.le
    have hcn := P.hc_n.le
    have hcp := P.hc_p.le
    have hmax : max R₁ 0 ≤ max R₂ 0 := max_le_max hR le_rfl
    gcongr
  have h1 : (1 : ℝ) ≤ max 1 (linearInverseOffDiagScale hN hne hbdd hconv P R₁) := le_max_left _ _
  have h2 : max 1 (linearInverseOffDiagScale hN hne hbdd hconv P R₁) ≤
      max 1 (linearInverseOffDiagScale hN hne hbdd hconv P R₂) := max_le_max le_rfl hscale
  have hpow : (1 / (2 * max 1 (linearInverseOffDiagScale hN hne hbdd hconv P R₂))) ^ 4 ≤
      (1 / (2 * max 1 (linearInverseOffDiagScale hN hne hbdd hconv P R₁))) ^ 4 := by
    gcongr
  exact min_le_min le_rfl (min_le_min le_rfl (mul_le_mul_of_nonneg_left hpow (Real.sqrt_nonneg 2)))

private lemma norm_offDiag_comp1_le {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (P : DriftDiffusionParams N Omega) (h : DriftDiffusionState N Omega)
    {lam d R : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    (hwidth : HasDomainWidth (Omega : Set (EuclideanSpace ℝ (Fin N))) d)
    (hd : d ≤ linearInverseWidthThreshold hN hne hbdd hconv P R)
    (h' : DriftDiffusionState N Omega) :
    ‖((linearInverseDiagCLE hN hne hbdd hconv P).symm
        (linearInverseDiagCLE hN hne hbdd hconv P h' -
          driftDiffusionFh hN hbdd hconv P h lam h')).1‖ ≤ (1 / 2) * ‖h'‖ := by
  have : NeZero N := ⟨by omega⟩
  have hd_pos : 0 < d := (hasDomainWidth_def _ _).1 hwidth |>.1
  have hd_one : d ≤ 1 := hd.trans (min_le_left _ _)
  have hcomp := (norm_linearInverseDiagCLE_symm_components_le hN hne hbdd hconv P hwidth hd_one
    (linearInverseDiagCLE hN hne hbdd hconv P h' -
      driftDiffusionFh hN hbdd hconv P h lam h')).1
  have hdiff1 :
      (linearInverseDiagCLE hN hne hbdd hconv P h' -
        driftDiffusionFh hN hbdd hconv P h lam h').1 =
      -(lam • (TauCeti.W1p.value (h'.2.1 : TauCeti.W1p volume Omega 2) -
        TauCeti.W1p.value (h'.2.2 : TauCeti.W1p volume Omega 2))) := by
    have hsub :
        (linearInverseDiagCLE hN hne hbdd hconv P h' -
          driftDiffusionFh hN hbdd hconv P h lam h').1 =
        (linearInverseDiagCLE hN hne hbdd hconv P h').1 -
          (driftDiffusionFh hN hbdd hconv P h lam h').1 := rfl
    have hA := linearInverseDiagCLE_fst hN hne hbdd hconv P h'
    have hB := driftDiffusionFh_fst_apply hN hbdd hconv P h lam h'
    refine (hsub.trans (congrArg₂ HSub.hSub hA hB)).trans ?_
    abel
  have hσ_le : ‖TauCeti.W1p.value (h'.2.1 : TauCeti.W1p volume Omega 2)‖ ≤
      (d / Real.sqrt 2) * ‖h'‖ :=
    (poincare_l2_le_width_div_sqrt_two hwidth h'.2.1).trans
      (mul_le_mul_of_nonneg_left
        ((TauCeti.W1p.norm_gradient_le _).trans
          ((le_max_left _ _).trans (le_max_right _ _)))
        (by positivity))
  have hτ_le : ‖TauCeti.W1p.value (h'.2.2 : TauCeti.W1p volume Omega 2)‖ ≤
      (d / Real.sqrt 2) * ‖h'‖ :=
    (poincare_l2_le_width_div_sqrt_two hwidth h'.2.2).trans
      (mul_le_mul_of_nonneg_left
        ((TauCeti.W1p.norm_gradient_le _).trans
          ((le_max_right _ _).trans (le_max_right _ _)))
        (by positivity))
  have hlam_abs : |lam| ≤ 1 := abs_le.2 ⟨by linarith [hlam.1], hlam.2⟩
  have hnorm_g1 :
      ‖(linearInverseDiagCLE hN hne hbdd hconv P h' -
          driftDiffusionFh hN hbdd hconv P h lam h').1‖ ≤
        (2 * d / Real.sqrt 2) * ‖h'‖ := by
    rw [hdiff1, norm_neg, norm_smul, Real.norm_eq_abs]
    calc |lam| * ‖TauCeti.W1p.value (h'.2.1 : TauCeti.W1p volume Omega 2) -
            TauCeti.W1p.value (h'.2.2 : TauCeti.W1p volume Omega 2)‖
        ≤ 1 * (‖TauCeti.W1p.value (h'.2.1 : TauCeti.W1p volume Omega 2)‖ +
            ‖TauCeti.W1p.value (h'.2.2 : TauCeti.W1p volume Omega 2)‖) :=
          mul_le_mul hlam_abs (norm_sub_le _ _) (norm_nonneg _) zero_le_one
      _ ≤ (d / Real.sqrt 2) * ‖h'‖ + (d / Real.sqrt 2) * ‖h'‖ := by linarith
      _ = (2 * d / Real.sqrt 2) * ‖h'‖ := by ring
  let C₁ := ‖((convexDirichletLaplacianCLE hN hne hbdd hconv).symm :
      Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) →L[ℝ]
      TauCeti.PDE.DirichletW2p.ZeroTraceW2p volume Omega 2)‖
  have hd_le1 : d ≤ Real.sqrt 2 / (4 * max 1 C₁) :=
    hd.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hC1_le : C₁ ≤ max 1 C₁ := le_max_right _ _
  have hm_pos : 0 < max 1 C₁ := lt_max_of_lt_left one_pos
  have hconst : C₁ * (2 * d / Real.sqrt 2) ≤ 1 / 2 := by
    have hs_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    rw [le_div_iff₀ (by positivity)] at hd_le1
    have h2 : 2 * d / Real.sqrt 2 ≤ 1 / (2 * max 1 C₁) := by
      rw [div_le_div_iff₀ hs_pos (by positivity)]
      calc 2 * d * (2 * max 1 C₁) = d * (4 * max 1 C₁) := by ring
        _ ≤ 1 * Real.sqrt 2 := by linarith
    calc C₁ * (2 * d / Real.sqrt 2)
        ≤ max 1 C₁ * (1 / (2 * max 1 C₁)) :=
          mul_le_mul hC1_le h2 (by positivity) hm_pos.le
      _ = 1 / 2 := by field_simp [hm_pos.ne']
  calc ‖((linearInverseDiagCLE hN hne hbdd hconv P).symm
          (linearInverseDiagCLE hN hne hbdd hconv P h' -
            driftDiffusionFh hN hbdd hconv P h lam h')).1‖
      ≤ C₁ * ‖(linearInverseDiagCLE hN hne hbdd hconv P h' -
          driftDiffusionFh hN hbdd hconv P h lam h').1‖ := hcomp
    _ ≤ C₁ * ((2 * d / Real.sqrt 2) * ‖h'‖) :=
        mul_le_mul_of_nonneg_left hnorm_g1 (norm_nonneg _)
    _ = (C₁ * (2 * d / Real.sqrt 2)) * ‖h'‖ := by ring
    _ ≤ (1 / 2) * ‖h'‖ := mul_le_mul_of_nonneg_right hconst (norm_nonneg h')

private lemma real_inner_mul_smul_left {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c a : ℝ) (v w : E) : ⟪(c * a) • v, w⟫_ℝ = c * ⟪a • v, w⟫_ℝ := by
  rw [mul_smul, inner_smul_left, RCLike.conj_to_real]

private lemma toReal_eLpNorm_norm_two {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (f : Lp E 2 μ) :
    (eLpNorm (fun x ↦ ‖f x‖) 2 μ).toReal = ‖f‖ := by
  rw [eLpNorm_norm f (Lp.aestronglyMeasurable f), ← Lp.norm_def]

private lemma abs_setIntegral_drift_offdiag_term1_le {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    {c d B_u N_h' : ℝ} (hc : 0 < c)
    (hwidth : HasDomainWidth (Omega : Set (EuclideanSpace ℝ (Fin N))) d)
    {u : TauCeti.Wkp volume Omega 2 2} (hu_le : ‖u‖ ≤ B_u)
    (σ' φ : TauCeti.W1p0 volume Omega 2) (hσ' : ‖σ'‖ ≤ N_h') (hNh' : 0 ≤ N_h') :
    |∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
        ⟪(c * TauCeti.W1p.value (σ' : TauCeti.W1p volume Omega 2) x) •
            TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x,
          TauCeti.W1p.gradient (φ : TauCeti.W1p volume Omega 2) x⟫_ℝ| ≤
      (d / Real.sqrt 2) ^ ((1 : ℝ) / 4) * c *
        (Classical.choose (exists_h10_l6_bound hN hne hbdd hconv)) ^ ((3 : ℝ) / 4) *
        (Classical.choose (exists_grad_wkp2_l4_bound hN hbdd hconv) * B_u) * N_h' * ‖φ‖ := by
  have hBu_nn : 0 ≤ B_u := (norm_nonneg u).trans hu_le
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))
  let C₆ := Classical.choose (exists_h10_l6_bound hN hne hbdd hconv)
  have hC6_spec := Classical.choose_spec (exists_h10_l6_bound hN hne hbdd hconv)
  let C_g4 := Classical.choose (exists_grad_wkp2_l4_bound hN hbdd hconv)
  have hCg4_spec := Classical.choose_spec (exists_grad_wkp2_l4_bound hN hbdd hconv)
  have hCg4_nn : 0 ≤ C_g4 := hCg4_spec.1.le
  have hC6_nn : 0 ≤ C₆ := hC6_spec.1.le
  have hd_pos : 0 < d := (hasDomainWidth_def _ _).1 hwidth |>.1
  have : ENNReal.HolderTriple 4 4 2 := holderTriple_four_four_two_LI
  have hmem1 : MemLp (fun x ↦ (c * TauCeti.W1p.value (σ' : TauCeti.W1p volume Omega 2) x) •
      TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x) 2 μ :=
    ((memLp_value_l4_of_convex hN hbdd hconv _).const_mul c).smul
      (memLp_grad_wkp2_l4 hN hbdd hconv u)
  have hint1 : Integrable (fun x ↦ ⟪(c * TauCeti.W1p.value (σ' : TauCeti.W1p volume Omega 2) x) •
      TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x,
      TauCeti.W1p.gradient (φ : TauCeti.W1p volume Omega 2) x⟫_ℝ) μ :=
    integrable_inner_of_memLp_LI hmem1 (Lp.memLp _)
  have hcs := setIntegral_abs_mul_le_l2_LI hmem1.norm
    (Lp.memLp (TauCeti.W1p.gradient (φ : TauCeti.W1p volume Omega 2))).norm
  have h4 : (eLpNorm (fun x ↦
      ‖(c * TauCeti.W1p.value (σ' : TauCeti.W1p volume Omega 2) x) •
        TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x‖) 2 μ).toReal ≤
      c * ((d / Real.sqrt 2) ^ ((1 : ℝ) / 4) * C₆ ^ ((3 : ℝ) / 4) * ‖σ'‖) *
        (C_g4 * ‖u‖) := by
    have hmul := eLpNorm_smul_le_mul_eLpNorm
      ((memLp_value_l4_of_convex hN hbdd hconv
        (σ' : TauCeti.W1p volume Omega 2)).aestronglyMeasurable.const_mul c)
      (memLp_grad_wkp2_l4 hN hbdd hconv u).aestronglyMeasurable
      (hpqr := holderTriple_four_four_two_LI)
    rw [eLpNorm_norm _ hmem1.aestronglyMeasurable]
    have hne1 :
        eLpNorm (fun x ↦ c * TauCeti.W1p.value (σ' : TauCeti.W1p volume Omega 2) x) 4 μ ≠ ⊤ :=
      ((memLp_value_l4_of_convex hN hbdd hconv
        (σ' : TauCeti.W1p volume Omega 2)).const_mul c).eLpNorm_ne_top
    have hne2 : eLpNorm (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u)) 4 μ ≠ ⊤ :=
      (memLp_grad_wkp2_l4 hN hbdd hconv u).eLpNorm_ne_top
    have hto :=
      (ENNReal.toReal_mono (ENNReal.mul_ne_top hne1 hne2) hmul).trans_eq ENNReal.toReal_mul
    have hsc : eLpNorm (fun x ↦ c * TauCeti.W1p.value (σ' : TauCeti.W1p volume Omega 2) x) 4 μ =
        ‖c‖ₑ * eLpNorm (TauCeti.W1p.value (σ' : TauCeti.W1p volume Omega 2)) 4 μ :=
      eLpNorm_const_smul c (TauCeti.W1p.value (σ' : TauCeti.W1p volume Omega 2) : _ → ℝ) 4 μ
    rw [hsc, ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs,
      ENNReal.toReal_ofReal (abs_nonneg c), abs_of_pos hc] at hto
    have hσ_l4 := h10_value_l4_width_le hN hbdd hconv hwidth hC6_spec.1 hC6_spec.2 σ'
    have hu_l4 := hCg4_spec.2 u
    have hp1 : c * (eLpNorm (TauCeti.W1p.value (σ' : TauCeti.W1p volume Omega 2)) 4 μ).toReal ≤
        c * ((d / Real.sqrt 2) ^ ((1 : ℝ) / 4) * C₆ ^ ((3 : ℝ) / 4) * ‖σ'‖) :=
      mul_le_mul_of_nonneg_left hσ_l4 hc.le
    exact hto.trans (mul_le_mul hp1 hu_l4 ENNReal.toReal_nonneg (by positivity))
  have hnorm_φ : (eLpNorm (fun x ↦
      ‖TauCeti.W1p.gradient (φ : TauCeti.W1p volume Omega 2) x‖) 2 μ).toReal ≤ ‖φ‖ :=
    (toReal_eLpNorm_norm_two (TauCeti.W1p.gradient (φ : TauCeti.W1p volume Omega 2))).le.trans
      (TauCeti.W1p.norm_gradient_le _)
  have h_abs : |∫ x in (Omega : Set _),
      ⟪(c * TauCeti.W1p.value (σ' : TauCeti.W1p volume Omega 2) x) •
          TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x,
        TauCeti.W1p.gradient (φ : TauCeti.W1p volume Omega 2) x⟫_ℝ| ≤
      (eLpNorm (fun x ↦ ‖(c * TauCeti.W1p.value (σ' : TauCeti.W1p volume Omega 2) x) •
          TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x‖) 2 μ).toReal *
        (eLpNorm (fun x ↦
          ‖TauCeti.W1p.gradient (φ : TauCeti.W1p volume Omega 2) x‖) 2 μ).toReal := by
    have hint_norm : Integrable (fun x ↦
        ‖(c * TauCeti.W1p.value (σ' : TauCeti.W1p volume Omega 2) x) •
            TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x‖ *
          ‖TauCeti.W1p.gradient (φ : TauCeti.W1p volume Omega 2) x‖) μ := by
      have : ENNReal.HolderTriple 2 2 1 := holderTriple_two_two_one_LI
      exact hmem1.norm.integrable_mul (Lp.memLp _).norm
    have heq_abs : ∫ x in (Omega : Set _),
        |‖(c * TauCeti.W1p.value (σ' : TauCeti.W1p volume Omega 2) x) •
            TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x‖| *
          |‖TauCeti.W1p.gradient (φ : TauCeti.W1p volume Omega 2) x‖| =
        ∫ x in (Omega : Set _),
          ‖(c * TauCeti.W1p.value (σ' : TauCeti.W1p volume Omega 2) x) •
              TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x‖ *
            ‖TauCeti.W1p.gradient (φ : TauCeti.W1p volume Omega 2) x‖ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      simp only [abs_norm]
    exact (abs_integral_le_integral_abs).trans
      ((integral_mono hint1.norm hint_norm fun x ↦ abs_real_inner_le_norm _ _).trans
        (heq_abs ▸ hcs))
  have hstep : |∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
      ⟪(c * TauCeti.W1p.value (σ' : TauCeti.W1p volume Omega 2) x) •
          TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x,
        TauCeti.W1p.gradient (φ : TauCeti.W1p volume Omega 2) x⟫_ℝ| ≤
      (c * ((d / Real.sqrt 2) ^ ((1 : ℝ) / 4) * C₆ ^ ((3 : ℝ) / 4) * ‖σ'‖) *
        (C_g4 * ‖u‖)) * ‖φ‖ :=
    h_abs.trans (mul_le_mul h4 hnorm_φ ENNReal.toReal_nonneg (by positivity))
  refine hstep.trans ?_
  calc (c * ((d / Real.sqrt 2) ^ ((1 : ℝ) / 4) * C₆ ^ ((3 : ℝ) / 4) * ‖σ'‖) *
          (C_g4 * ‖u‖)) * ‖φ‖
      ≤ (c * ((d / Real.sqrt 2) ^ ((1 : ℝ) / 4) * C₆ ^ ((3 : ℝ) / 4) * N_h') *
          (C_g4 * B_u)) * ‖φ‖ := by
        gcongr
    _ = (d / Real.sqrt 2) ^ ((1 : ℝ) / 4) * c * C₆ ^ ((3 : ℝ) / 4) *
          (C_g4 * B_u) * N_h' * ‖φ‖ := by ring

private lemma abs_setIntegral_drift_offdiag_term2_le {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    {c d B_n N_h' : ℝ} (hc : 0 < c)
    (hwidth : HasDomainWidth (Omega : Set (EuclideanSpace ℝ (Fin N))) d)
    {n : TauCeti.W1p volume Omega 2} (hn_le : ‖n‖ ≤ B_n)
    (ρ' : TauCeti.Wkp volume Omega 2 2) (φ : TauCeti.W1p0 volume Omega 2)
    (hρ' : ‖ρ'‖ ≤ N_h') :
    |∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
        ⟪(c * TauCeti.W1p.value n x) • TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 ρ') x,
          TauCeti.W1p.gradient (φ : TauCeti.W1p volume Omega 2) x⟫_ℝ| ≤
      (d / Real.sqrt 2) ^ ((1 : ℝ) / 4) * c *
        (Classical.choose (exists_h10_l6_bound hN hne hbdd hconv)) ^ ((3 : ℝ) / 4) *
        ((Classical.choose (exists_grad_wkp2_l4_bound hN hbdd hconv) +
          ‖wkpLaplacianL N Omega‖ * Classical.choose (exists_h1_l4_bound hN hbdd hconv)) *
          B_n) * N_h' * ‖φ‖ := by
  have hBn_nn : 0 ≤ B_n := (norm_nonneg n).trans hn_le
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))
  let C₆ := Classical.choose (exists_h10_l6_bound hN hne hbdd hconv)
  have hC6_spec := Classical.choose_spec (exists_h10_l6_bound hN hne hbdd hconv)
  let C_v4 := Classical.choose (exists_h1_l4_bound hN hbdd hconv)
  have hCv4_spec := Classical.choose_spec (exists_h1_l4_bound hN hbdd hconv)
  let C_g4 := Classical.choose (exists_grad_wkp2_l4_bound hN hbdd hconv)
  have hCg4_spec := Classical.choose_spec (exists_grad_wkp2_l4_bound hN hbdd hconv)
  have hCv4_nn : 0 ≤ C_v4 := hCv4_spec.1.le
  have hCg4_nn : 0 ≤ C_g4 := hCg4_spec.1.le
  have hC6_nn : 0 ≤ C₆ := hC6_spec.1.le
  have hd_pos : 0 < d := (hasDomainWidth_def _ _).1 hwidth |>.1
  have hpull : ∫ x in (Omega : Set _),
      ⟪(c * TauCeti.W1p.value n x) •
          TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 ρ') x,
        TauCeti.W1p.gradient (φ : TauCeti.W1p volume Omega 2) x⟫_ℝ =
      c * ∫ x in (Omega : Set _),
        ⟪TauCeti.W1p.value n x • TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 ρ') x,
          TauCeti.W1p.gradient (φ : TauCeti.W1p volume Omega 2) x⟫_ℝ :=
    (integral_congr_ae (Filter.Eventually.of_forall fun x ↦
      real_inner_mul_smul_left c (TauCeti.W1p.value n x)
        (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 ρ') x)
        (TauCeti.W1p.gradient (φ : TauCeti.W1p volume Omega 2) x))).trans
      (integral_const_mul c (fun x ↦
        ⟪TauCeti.W1p.value n x • TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 ρ') x,
          TauCeti.W1p.gradient (φ : TauCeti.W1p volume Omega 2) x⟫_ℝ))
  let I₀ : ℝ := ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
    ⟪TauCeti.W1p.value n x • TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 ρ') x,
      TauCeti.W1p.gradient (φ : TauCeti.W1p volume Omega 2) x⟫_ℝ
  let J₀ : ℝ := ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
    (⟪TauCeti.W1p.gradient n x,
        TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 ρ') x⟫_ℝ +
      wkpLaplacian ρ' x * TauCeti.W1p.value n x) *
    TauCeti.W1p.value (φ : TauCeti.W1p volume Omega 2) x
  have hI₀ : I₀ = -J₀ :=
    setIntegral_inner_value_smul_grad_wkp2_grad_w1p0 hN hbdd hconv n ρ' φ
  have habs_eq : |∫ x in (Omega : Set _),
      ⟪(c * TauCeti.W1p.value n x) •
          TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 ρ') x,
        TauCeti.W1p.gradient (φ : TauCeti.W1p volume Omega 2) x⟫_ℝ| = c * |J₀| := by
    calc _ = |c * I₀| := congrArg abs hpull
      _ = |c| * |I₀| := abs_mul c I₀
      _ = c * |I₀| := congrArg (· * |I₀|) (abs_of_pos hc)
      _ = c * |-J₀| := congrArg (c * |·|) hI₀
      _ = c * |J₀| := congrArg (c * ·) (abs_neg J₀)
  have hbd : |J₀| ≤ (‖TauCeti.W1p.gradient n‖ *
        (eLpNorm (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 ρ')) 4 μ).toReal +
      ‖wkpLaplacian ρ'‖ * (eLpNorm (TauCeti.W1p.value n) 4 μ).toReal) *
      (eLpNorm (TauCeti.W1p.value (φ : TauCeti.W1p volume Omega 2)) 4 μ).toReal :=
    (abs_setIntegral_div_prod_mul_le hN hbdd hconv n ρ'
      (φ : TauCeti.W1p volume Omega 2)).2
  have hφ_l4 := h10_value_l4_width_le hN hbdd hconv hwidth hC6_spec.1 hC6_spec.2 φ
  have hgn : ‖TauCeti.W1p.gradient n‖ ≤ B_n := (TauCeti.W1p.norm_gradient_le n).trans hn_le
  have hvn : (eLpNorm (TauCeti.W1p.value n) 4 μ).toReal ≤ C_v4 * B_n :=
    (hCv4_spec.2 n).trans (mul_le_mul_of_nonneg_left hn_le hCv4_nn)
  have hgr : (eLpNorm (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 ρ')) 4 μ).toReal ≤
      C_g4 * N_h' :=
    (hCg4_spec.2 ρ').trans (mul_le_mul_of_nonneg_left hρ' hCg4_nn)
  have hlap : ‖wkpLaplacian ρ'‖ ≤ ‖wkpLaplacianL N Omega‖ * N_h' :=
    (norm_wkpLaplacian_le ρ').trans (mul_le_mul_of_nonneg_left hρ' (norm_nonneg _))
  have hNh'_nn : 0 ≤ N_h' := (norm_nonneg ρ').trans hρ'
  have hK_le : ‖TauCeti.W1p.gradient n‖ *
        (eLpNorm (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 ρ')) 4 μ).toReal +
        ‖wkpLaplacian ρ'‖ * (eLpNorm (TauCeti.W1p.value n) 4 μ).toReal ≤
      (C_g4 + ‖wkpLaplacianL N Omega‖ * C_v4) * B_n * N_h' := by
    have h1 : ‖TauCeti.W1p.gradient n‖ *
          (eLpNorm (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 ρ')) 4 μ).toReal ≤
        B_n * (C_g4 * N_h') :=
      mul_le_mul hgn hgr ENNReal.toReal_nonneg (by positivity)
    have h2 : ‖wkpLaplacian ρ'‖ * (eLpNorm (TauCeti.W1p.value n) 4 μ).toReal ≤
        (‖wkpLaplacianL N Omega‖ * N_h') * (C_v4 * B_n) :=
      mul_le_mul hlap hvn ENNReal.toReal_nonneg (by positivity)
    linarith [show B_n * (C_g4 * N_h') +
        (‖wkpLaplacianL N Omega‖ * N_h') * (C_v4 * B_n) =
        (C_g4 + ‖wkpLaplacianL N Omega‖ * C_v4) * B_n * N_h' by ring]
  calc _ = c * |J₀| := habs_eq
    _ ≤ c * (((C_g4 + ‖wkpLaplacianL N Omega‖ * C_v4) * B_n * N_h') *
          ((d / Real.sqrt 2) ^ ((1 : ℝ) / 4) * C₆ ^ ((3 : ℝ) / 4) * ‖φ‖)) :=
        mul_le_mul_of_nonneg_left (hbd.trans (mul_le_mul hK_le hφ_l4 ENNReal.toReal_nonneg
          (by positivity))) hc.le
    _ = (d / Real.sqrt 2) ^ ((1 : ℝ) / 4) * c * C₆ ^ ((3 : ℝ) / 4) *
          ((C_g4 + ‖wkpLaplacianL N Omega‖ * C_v4) * B_n) * N_h' * ‖φ‖ := by
        ring

private lemma abs_setIntegral_drift_offdiag_le {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    {c d B_u B_n N_h' : ℝ} (hc : 0 < c)
    (hwidth : HasDomainWidth (Omega : Set (EuclideanSpace ℝ (Fin N))) d)
    {u : TauCeti.Wkp volume Omega 2 2} {n : TauCeti.W1p volume Omega 2}
    (hu_le : ‖u‖ ≤ B_u) (hn_le : ‖n‖ ≤ B_n)
    (ρ' : TauCeti.Wkp volume Omega 2 2) (σ' φ : TauCeti.W1p0 volume Omega 2)
    (hρ' : ‖ρ'‖ ≤ N_h') (hσ' : ‖σ'‖ ≤ N_h') (hNh' : 0 ≤ N_h') :
    ∀ sgn : ℝ, |sgn| = 1 →
    |∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
        ⟪sgn • ((c * TauCeti.W1p.value (σ' : TauCeti.W1p volume Omega 2) x) •
            TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x +
          (c * TauCeti.W1p.value n x) •
            TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 ρ') x),
          TauCeti.W1p.gradient (φ : TauCeti.W1p volume Omega 2) x⟫_ℝ| ≤
      (d / Real.sqrt 2) ^ ((1 : ℝ) / 4) * c *
        (Classical.choose (exists_h10_l6_bound hN hne hbdd hconv)) ^ ((3 : ℝ) / 4) *
        (Classical.choose (exists_grad_wkp2_l4_bound hN hbdd hconv) * B_u +
          (Classical.choose (exists_grad_wkp2_l4_bound hN hbdd hconv) +
            ‖wkpLaplacianL N Omega‖ * Classical.choose (exists_h1_l4_bound hN hbdd hconv)) *
            B_n) * N_h' * ‖φ‖ := by
  intro sgn hsgn
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))
  have : ENNReal.HolderTriple 4 4 2 := holderTriple_four_four_two_LI
  have hmem1 : MemLp (fun x ↦ (c * TauCeti.W1p.value (σ' : TauCeti.W1p volume Omega 2) x) •
      TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x) 2 μ :=
    ((memLp_value_l4_of_convex hN hbdd hconv _).const_mul c).smul
      (memLp_grad_wkp2_l4 hN hbdd hconv u)
  have hmem2 : MemLp (fun x ↦ (c * TauCeti.W1p.value n x) •
      TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 ρ') x) 2 μ :=
    ((memLp_value_l4_of_convex hN hbdd hconv n).const_mul c).smul
      (memLp_grad_wkp2_l4 hN hbdd hconv ρ')
  have hint1 : Integrable (fun x ↦ ⟪(c * TauCeti.W1p.value (σ' : TauCeti.W1p volume Omega 2) x) •
      TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x,
      TauCeti.W1p.gradient (φ : TauCeti.W1p volume Omega 2) x⟫_ℝ) μ :=
    integrable_inner_of_memLp_LI hmem1 (Lp.memLp _)
  have hint2 : Integrable (fun x ↦ ⟪(c * TauCeti.W1p.value n x) •
      TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 ρ') x,
      TauCeti.W1p.gradient (φ : TauCeti.W1p volume Omega 2) x⟫_ℝ) μ :=
    integrable_inner_of_memLp_LI hmem2 (Lp.memLp _)
  let I₁ := ∫ x in (Omega : Set _),
    ⟪(c * TauCeti.W1p.value (σ' : TauCeti.W1p volume Omega 2) x) •
        TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x,
      TauCeti.W1p.gradient (φ : TauCeti.W1p volume Omega 2) x⟫_ℝ
  let I₂ := ∫ x in (Omega : Set _),
    ⟪(c * TauCeti.W1p.value n x) •
        TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 ρ') x,
      TauCeti.W1p.gradient (φ : TauCeti.W1p volume Omega 2) x⟫_ℝ
  have heq : ∫ x in (Omega : Set _),
      ⟪sgn • ((c * TauCeti.W1p.value (σ' : TauCeti.W1p volume Omega 2) x) •
          TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x +
        (c * TauCeti.W1p.value n x) •
          TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 ρ') x),
        TauCeti.W1p.gradient (φ : TauCeti.W1p volume Omega 2) x⟫_ℝ = sgn * (I₁ + I₂) := by
    dsimp only [I₁, I₂]
    rw [← integral_add hint1 hint2, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [inner_smul_left, RCLike.conj_to_real, inner_add_left]
  have hsplit : |∫ x in (Omega : Set _),
      ⟪sgn • ((c * TauCeti.W1p.value (σ' : TauCeti.W1p volume Omega 2) x) •
          TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x +
        (c * TauCeti.W1p.value n x) •
          TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 ρ') x),
        TauCeti.W1p.gradient (φ : TauCeti.W1p volume Omega 2) x⟫_ℝ| ≤ |I₁| + |I₂| := by
    calc _ = |sgn * (I₁ + I₂)| := congrArg abs heq
      _ = |sgn| * |I₁ + I₂| := abs_mul sgn (I₁ + I₂)
      _ = 1 * |I₁ + I₂| := congrArg (· * |I₁ + I₂|) hsgn
      _ = |I₁ + I₂| := one_mul |I₁ + I₂|
      _ ≤ |I₁| + |I₂| := abs_add_le I₁ I₂
  have hb1 := abs_setIntegral_drift_offdiag_term1_le hN hne hbdd hconv hc hwidth hu_le σ' φ
    hσ' hNh'
  have hb2 := abs_setIntegral_drift_offdiag_term2_le hN hne hbdd hconv hc hwidth hn_le ρ' φ hρ'
  exact hsplit.trans ((add_le_add hb1 hb2).trans_eq (by ring))

private lemma rpow_quarter_width_scale_le {d M : ℝ} (hd_nn : 0 ≤ d) (hM : 0 < M)
    (hd : d ≤ Real.sqrt 2 * (1 / (2 * M)) ^ 4) :
    (d / Real.sqrt 2) ^ ((1 : ℝ) / 4) ≤ 1 / (2 * M) := by
  have hdiv : d / Real.sqrt 2 ≤ (1 / (2 * M)) ^ 4 :=
    (div_le_iff₀ (Real.sqrt_pos.2 (by norm_num))).2 (by linarith)
  have h1 : 0 ≤ d / Real.sqrt 2 := by positivity
  have h2 : 0 ≤ 1 / (2 * M) := by positivity
  calc (d / Real.sqrt 2) ^ ((1 : ℝ) / 4)
      ≤ ((1 / (2 * M)) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) :=
        Real.rpow_le_rpow h1 hdiv (by norm_num)
    _ = ((1 / (2 * M)) ^ ((4 : ℕ) : ℝ)) ^ ((1 : ℝ) / 4) :=
        congrArg (· ^ ((1 : ℝ) / 4)) (Real.rpow_natCast _ 4).symm
    _ = 1 / (2 * M) := by
        rw [← Real.rpow_mul h2]
        norm_num

private lemma diff_diag_snd_fst_eval {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (P : DriftDiffusionParams N Omega) (h : DriftDiffusionState N Omega) (lam : ℝ)
    (h' : DriftDiffusionState N Omega) (φ : TauCeti.W1p0 volume Omega 2) :
    (linearInverseDiagCLE hN hne hbdd hconv P h' -
        driftDiffusionFh hN hbdd hconv P h lam h').2.1 φ =
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
        ⟪(1 : ℝ) • ((P.c_n * TauCeti.W1p.value (h'.2.1 : TauCeti.W1p volume Omega 2) x) •
            TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1
              ((h.1 : TauCeti.Wkp volume Omega 2 2) + P.a_u)) x +
          (P.c_n * TauCeti.W1p.value ((h.2.1 : TauCeti.W1p volume Omega 2) + P.a_n) x) •
            TauCeti.W1p.gradient
              (TauCeti.Wkp.firstOrder 1 (h'.1 : TauCeti.Wkp volume Omega 2 2)) x),
          TauCeti.W1p.gradient (φ : TauCeti.W1p volume Omega 2) x⟫_ℝ := by
  have hsub : (linearInverseDiagCLE hN hne hbdd hconv P h' -
      driftDiffusionFh hN hbdd hconv P h lam h').2.1 φ =
      (linearInverseDiagCLE hN hne hbdd hconv P h').2.1 φ -
        (driftDiffusionFh hN hbdd hconv P h lam h').2.1 φ := rfl
  have hA := linearInverseDiagCLE_snd_fst hN hne hbdd hconv P h' φ
  have hB := driftDiffusionFh_snd_fst_apply hN hbdd hconv P h lam h' φ
  refine (hsub.trans (congrArg₂ HSub.hSub hA hB)).trans ?_
  have : ENNReal.HolderTriple 4 4 2 := holderTriple_four_four_two_LI
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))
  let u : TauCeti.Wkp volume Omega 2 2 := (h.1 : TauCeti.Wkp volume Omega 2 2) + P.a_u
  let n : TauCeti.W1p volume Omega 2 := (h.2.1 : TauCeti.W1p volume Omega 2) + P.a_n
  have hi_a : Integrable (fun x ↦
      ⟪P.d_n • TauCeti.W1p.gradient (h'.2.1 : TauCeti.W1p volume Omega 2) x,
        TauCeti.W1p.gradient (φ : TauCeti.W1p volume Omega 2) x⟫_ℝ) μ :=
    integrable_inner_of_memLp_LI ((Lp.memLp _).const_smul P.d_n) (Lp.memLp _)
  have hm_b1 : MemLp (fun x ↦
      (P.c_n * TauCeti.W1p.value (h'.2.1 : TauCeti.W1p volume Omega 2) x) •
        TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x) 2 μ :=
    ((memLp_value_l4_of_convex hN hbdd hconv _).const_mul P.c_n).smul
      (memLp_grad_wkp2_l4 hN hbdd hconv u)
  have hm_b2 : MemLp (fun x ↦ (P.c_n * TauCeti.W1p.value n x) •
      TauCeti.W1p.gradient
        (TauCeti.Wkp.firstOrder 1 (h'.1 : TauCeti.Wkp volume Omega 2 2)) x) 2 μ :=
    ((memLp_value_l4_of_convex hN hbdd hconv n).const_mul P.c_n).smul
      (memLp_grad_wkp2_l4 hN hbdd hconv _)
  have hi_b : Integrable (fun x ↦
      ⟪P.d_n • TauCeti.W1p.gradient (h'.2.1 : TauCeti.W1p volume Omega 2) x -
        (P.c_n * TauCeti.W1p.value (h'.2.1 : TauCeti.W1p volume Omega 2) x) •
          TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x -
        (P.c_n * TauCeti.W1p.value n x) •
          TauCeti.W1p.gradient
            (TauCeti.Wkp.firstOrder 1 (h'.1 : TauCeti.Wkp volume Omega 2 2)) x,
        TauCeti.W1p.gradient (φ : TauCeti.W1p volume Omega 2) x⟫_ℝ) μ :=
    integrable_inner_of_memLp_LI (((Lp.memLp _).const_smul P.d_n).sub hm_b1 |>.sub hm_b2)
      (Lp.memLp _)
  rw [← integral_sub hi_a hi_b]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [← inner_sub_left, one_smul]
  congr 1; abel

private lemma diff_diag_snd_fst_norm_le {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (P : DriftDiffusionParams N Omega) (h : DriftDiffusionState N Omega)
    (lam : ℝ) {d R : ℝ} (hh : ‖h‖ ≤ R)
    (hwidth : HasDomainWidth (Omega : Set (EuclideanSpace ℝ (Fin N))) d)
    (h' : DriftDiffusionState N Omega) :
    ‖(linearInverseDiagCLE hN hne hbdd hconv P h' -
        driftDiffusionFh hN hbdd hconv P h lam h').2.1‖ ≤
      (d / Real.sqrt 2) ^ ((1 : ℝ) / 4) * P.c_n *
        (Classical.choose (exists_h10_l6_bound hN hne hbdd hconv)) ^ ((3 : ℝ) / 4) *
        (Classical.choose (exists_grad_wkp2_l4_bound hN hbdd hconv) * (max R 0 + ‖P.a_u‖) +
          (Classical.choose (exists_grad_wkp2_l4_bound hN hbdd hconv) +
            ‖wkpLaplacianL N Omega‖ * Classical.choose (exists_h1_l4_bound hN hbdd hconv)) *
            (max R 0 + ‖P.a_n‖)) * ‖h'‖ := by
  have hd_pos : 0 < d := (hasDomainWidth_def _ _).1 hwidth |>.1
  let u : TauCeti.Wkp volume Omega 2 2 := (h.1 : TauCeti.Wkp volume Omega 2 2) + P.a_u
  let n : TauCeti.W1p volume Omega 2 := (h.2.1 : TauCeti.W1p volume Omega 2) + P.a_n
  have hu_le : ‖u‖ ≤ max R 0 + ‖P.a_u‖ :=
    (norm_add_le _ _).trans
      (add_le_add (((le_max_left ‖h.1‖ ‖h.2‖).trans hh).trans (le_max_left _ _)) le_rfl)
  have hn_le : ‖n‖ ≤ max R 0 + ‖P.a_n‖ :=
    (norm_add_le _ _).trans (add_le_add
      ((((le_max_left ‖h.2.1‖ ‖h.2.2‖).trans (le_max_right ‖h.1‖ ‖h.2‖)).trans hh).trans
        (le_max_left _ _)) le_rfl)
  have hρ' : ‖(h'.1 : TauCeti.Wkp volume Omega 2 2)‖ ≤ ‖h'‖ := le_max_left _ _
  have hσ' : ‖h'.2.1‖ ≤ ‖h'‖ := (le_max_left _ _).trans (le_max_right _ _)
  refine ContinuousLinearMap.opNorm_le_bound _ ?_ fun φ ↦ ?_
  · have hC6_nn := (Classical.choose_spec (exists_h10_l6_bound hN hne hbdd hconv)).1.le
    have hCg4_nn := (Classical.choose_spec (exists_grad_wkp2_l4_bound hN hbdd hconv)).1.le
    have hCv4_nn := (Classical.choose_spec (exists_h1_l4_bound hN hbdd hconv)).1.le
    have hcn_nn := P.hc_n.le
    have hR_nn : 0 ≤ max R 0 := le_max_right R 0
    have hAu_nn : 0 ≤ ‖P.a_u‖ := norm_nonneg _
    have hAn_nn : 0 ≤ ‖P.a_n‖ := norm_nonneg _
    have hΔ_nn : 0 ≤ ‖wkpLaplacianL N Omega‖ := norm_nonneg _
    positivity
  · rw [Real.norm_eq_abs, diff_diag_snd_fst_eval hN hne hbdd hconv P h lam h' φ]
    exact abs_setIntegral_drift_offdiag_le hN hne hbdd hconv P.hc_n hwidth hu_le hn_le
      (h'.1 : TauCeti.Wkp volume Omega 2 2) h'.2.1 φ hρ' hσ' (norm_nonneg h') 1 (by simp)

private lemma norm_offDiag_comp2_le {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (P : DriftDiffusionParams N Omega) (h : DriftDiffusionState N Omega)
    {lam d R : ℝ} (hh : ‖h‖ ≤ R)
    (hwidth : HasDomainWidth (Omega : Set (EuclideanSpace ℝ (Fin N))) d)
    (hd : d ≤ linearInverseWidthThreshold hN hne hbdd hconv P R)
    (h' : DriftDiffusionState N Omega) :
    ‖((linearInverseDiagCLE hN hne hbdd hconv P).symm
        (linearInverseDiagCLE hN hne hbdd hconv P h' -
          driftDiffusionFh hN hbdd hconv P h lam h')).2.1‖ ≤ (1 / 2) * ‖h'‖ := by
  have hd_pos : 0 < d := (hasDomainWidth_def _ _).1 hwidth |>.1
  have hd_one : d ≤ 1 := hd.trans (min_le_left _ _)
  have hcomp := (norm_linearInverseDiagCLE_symm_components_le hN hne hbdd hconv P hwidth hd_one
    (linearInverseDiagCLE hN hne hbdd hconv P h' -
      driftDiffusionFh hN hbdd hconv P h lam h')).2.1
  have hdiff2 := diff_diag_snd_fst_norm_le hN hne hbdd hconv P h lam hh hwidth h'
  let K₂₃ := linearInverseOffDiagScale hN hne hbdd hconv P R
  have hd_le2 : d ≤ Real.sqrt 2 * (1 / (2 * max 1 K₂₃)) ^ 4 :=
    hd.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hC6_nn := (Classical.choose_spec (exists_h10_l6_bound hN hne hbdd hconv)).1.le
  have hCg4_nn := (Classical.choose_spec (exists_grad_wkp2_l4_bound hN hbdd hconv)).1.le
  have hCv4_nn := (Classical.choose_spec (exists_h1_l4_bound hN hbdd hconv)).1.le
  have hcn_nn := P.hc_n.le
  have hdn_nn := P.hd_n.le
  have hR_nn : 0 ≤ max R 0 := le_max_right R 0
  have hAu_nn : 0 ≤ ‖P.a_u‖ := norm_nonneg _
  have hAn_nn : 0 ≤ ‖P.a_n‖ := norm_nonneg _
  have hΔ_nn : 0 ≤ ‖wkpLaplacianL N Omega‖ := norm_nonneg _
  have hK_eq : ((3 / 2) / P.d_n) * (P.c_n *
        (Classical.choose (exists_h10_l6_bound hN hne hbdd hconv)) ^ ((3 : ℝ) / 4) *
        (Classical.choose (exists_grad_wkp2_l4_bound hN hbdd hconv) * (max R 0 + ‖P.a_u‖) +
          (Classical.choose (exists_grad_wkp2_l4_bound hN hbdd hconv) +
            ‖wkpLaplacianL N Omega‖ * Classical.choose (exists_h1_l4_bound hN hbdd hconv)) *
            (max R 0 + ‖P.a_n‖))) =
      ((3 / 2) / P.d_n) * P.c_n *
        (Classical.choose (exists_h10_l6_bound hN hne hbdd hconv)) ^ ((3 : ℝ) / 4) *
        (Classical.choose (exists_grad_wkp2_l4_bound hN hbdd hconv) * (max R 0 + ‖P.a_u‖) +
          (Classical.choose (exists_grad_wkp2_l4_bound hN hbdd hconv) +
            ‖wkpLaplacianL N Omega‖ * Classical.choose (exists_h1_l4_bound hN hbdd hconv)) *
            (max R 0 + ‖P.a_n‖)) := by ring
  have hK_le : _ ≤ max 1 K₂₃ :=
    hK_eq.le.trans ((le_max_left _ _).trans (le_max_right 1 K₂₃))
  have hm_pos : 0 < max 1 K₂₃ := lt_max_of_lt_left one_pos
  have hdr_le := rpow_quarter_width_scale_le hd_pos.le hm_pos hd_le2
  have hconst : (d / Real.sqrt 2) ^ ((1 : ℝ) / 4) *
      (((3 / 2) / P.d_n) * (P.c_n *
        (Classical.choose (exists_h10_l6_bound hN hne hbdd hconv)) ^ ((3 : ℝ) / 4) *
        (Classical.choose (exists_grad_wkp2_l4_bound hN hbdd hconv) * (max R 0 + ‖P.a_u‖) +
          (Classical.choose (exists_grad_wkp2_l4_bound hN hbdd hconv) +
            ‖wkpLaplacianL N Omega‖ * Classical.choose (exists_h1_l4_bound hN hbdd hconv)) *
            (max R 0 + ‖P.a_n‖)))) ≤ 1 / 2 := by
    have hK_nn : 0 ≤ ((3 / 2) / P.d_n) * (P.c_n *
        (Classical.choose (exists_h10_l6_bound hN hne hbdd hconv)) ^ ((3 : ℝ) / 4) *
        (Classical.choose (exists_grad_wkp2_l4_bound hN hbdd hconv) * (max R 0 + ‖P.a_u‖) +
          (Classical.choose (exists_grad_wkp2_l4_bound hN hbdd hconv) +
            ‖wkpLaplacianL N Omega‖ * Classical.choose (exists_h1_l4_bound hN hbdd hconv)) *
            (max R 0 + ‖P.a_n‖))) := by positivity
    have hM_nn : 0 ≤ 1 / (2 * max 1 K₂₃) := by positivity
    calc _ ≤ (1 / (2 * max 1 K₂₃)) * max 1 K₂₃ :=
          mul_le_mul hdr_le hK_le hK_nn hM_nn
      _ = 1 / 2 := by field_simp [hm_pos.ne']
  calc ‖((linearInverseDiagCLE hN hne hbdd hconv P).symm
          (linearInverseDiagCLE hN hne hbdd hconv P h' -
            driftDiffusionFh hN hbdd hconv P h lam h')).2.1‖
      ≤ ((3 / 2) / P.d_n) * ‖(linearInverseDiagCLE hN hne hbdd hconv P h' -
          driftDiffusionFh hN hbdd hconv P h lam h').2.1‖ := hcomp
    _ ≤ ((3 / 2) / P.d_n) * ((d / Real.sqrt 2) ^ ((1 : ℝ) / 4) * P.c_n *
          (Classical.choose (exists_h10_l6_bound hN hne hbdd hconv)) ^ ((3 : ℝ) / 4) *
          (Classical.choose (exists_grad_wkp2_l4_bound hN hbdd hconv) * (max R 0 + ‖P.a_u‖) +
            (Classical.choose (exists_grad_wkp2_l4_bound hN hbdd hconv) +
              ‖wkpLaplacianL N Omega‖ * Classical.choose (exists_h1_l4_bound hN hbdd hconv)) *
              (max R 0 + ‖P.a_n‖)) * ‖h'‖) :=
        mul_le_mul_of_nonneg_left hdiff2 (by positivity)
    _ = ((d / Real.sqrt 2) ^ ((1 : ℝ) / 4) * (((3 / 2) / P.d_n) * (P.c_n *
          (Classical.choose (exists_h10_l6_bound hN hne hbdd hconv)) ^ ((3 : ℝ) / 4) *
          (Classical.choose (exists_grad_wkp2_l4_bound hN hbdd hconv) * (max R 0 + ‖P.a_u‖) +
            (Classical.choose (exists_grad_wkp2_l4_bound hN hbdd hconv) +
              ‖wkpLaplacianL N Omega‖ * Classical.choose (exists_h1_l4_bound hN hbdd hconv)) *
              (max R 0 + ‖P.a_n‖))))) * ‖h'‖ := by ring
    _ ≤ (1 / 2) * ‖h'‖ := mul_le_mul_of_nonneg_right hconst (norm_nonneg h')

private lemma diff_diag_snd_snd_eval {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (P : DriftDiffusionParams N Omega) (h : DriftDiffusionState N Omega) (lam : ℝ)
    (h' : DriftDiffusionState N Omega) (ψ : TauCeti.W1p0 volume Omega 2) :
    (linearInverseDiagCLE hN hne hbdd hconv P h' -
        driftDiffusionFh hN hbdd hconv P h lam h').2.2 ψ =
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
        ⟪(-1 : ℝ) • ((P.c_p * TauCeti.W1p.value (h'.2.2 : TauCeti.W1p volume Omega 2) x) •
            TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1
              ((h.1 : TauCeti.Wkp volume Omega 2 2) + P.a_u)) x +
          (P.c_p * TauCeti.W1p.value ((h.2.2 : TauCeti.W1p volume Omega 2) + P.a_p) x) •
            TauCeti.W1p.gradient
              (TauCeti.Wkp.firstOrder 1 (h'.1 : TauCeti.Wkp volume Omega 2 2)) x),
          TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Omega 2) x⟫_ℝ := by
  have hsub : (linearInverseDiagCLE hN hne hbdd hconv P h' -
      driftDiffusionFh hN hbdd hconv P h lam h').2.2 ψ =
      (linearInverseDiagCLE hN hne hbdd hconv P h').2.2 ψ -
        (driftDiffusionFh hN hbdd hconv P h lam h').2.2 ψ := rfl
  have hA := linearInverseDiagCLE_snd_snd hN hne hbdd hconv P h' ψ
  have hB := driftDiffusionFh_snd_snd_apply hN hbdd hconv P h lam h' ψ
  refine (hsub.trans (congrArg₂ HSub.hSub hA hB)).trans ?_
  have : ENNReal.HolderTriple 4 4 2 := holderTriple_four_four_two_LI
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))
  let u : TauCeti.Wkp volume Omega 2 2 := (h.1 : TauCeti.Wkp volume Omega 2 2) + P.a_u
  let p : TauCeti.W1p volume Omega 2 := (h.2.2 : TauCeti.W1p volume Omega 2) + P.a_p
  have hi_a : Integrable (fun x ↦
      ⟪P.d_p • TauCeti.W1p.gradient (h'.2.2 : TauCeti.W1p volume Omega 2) x,
        TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Omega 2) x⟫_ℝ) μ :=
    integrable_inner_of_memLp_LI ((Lp.memLp _).const_smul P.d_p) (Lp.memLp _)
  have hm_b1 : MemLp (fun x ↦
      (P.c_p * TauCeti.W1p.value (h'.2.2 : TauCeti.W1p volume Omega 2) x) •
        TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x) 2 μ :=
    ((memLp_value_l4_of_convex hN hbdd hconv _).const_mul P.c_p).smul
      (memLp_grad_wkp2_l4 hN hbdd hconv u)
  have hm_b2 : MemLp (fun x ↦ (P.c_p * TauCeti.W1p.value p x) •
      TauCeti.W1p.gradient
        (TauCeti.Wkp.firstOrder 1 (h'.1 : TauCeti.Wkp volume Omega 2 2)) x) 2 μ :=
    ((memLp_value_l4_of_convex hN hbdd hconv p).const_mul P.c_p).smul
      (memLp_grad_wkp2_l4 hN hbdd hconv _)
  have hi_b : Integrable (fun x ↦
      ⟪P.d_p • TauCeti.W1p.gradient (h'.2.2 : TauCeti.W1p volume Omega 2) x +
        (P.c_p * TauCeti.W1p.value (h'.2.2 : TauCeti.W1p volume Omega 2) x) •
          TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x +
        (P.c_p * TauCeti.W1p.value p x) •
          TauCeti.W1p.gradient
            (TauCeti.Wkp.firstOrder 1 (h'.1 : TauCeti.Wkp volume Omega 2 2)) x,
        TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Omega 2) x⟫_ℝ) μ :=
    integrable_inner_of_memLp_LI (((Lp.memLp _).const_smul P.d_p).add hm_b1 |>.add hm_b2)
      (Lp.memLp _)
  rw [← integral_sub hi_a hi_b]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [← inner_sub_left, neg_smul, one_smul]
  congr 1; abel

private lemma diff_diag_snd_snd_norm_le {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (P : DriftDiffusionParams N Omega) (h : DriftDiffusionState N Omega)
    (lam : ℝ) {d R : ℝ} (hh : ‖h‖ ≤ R)
    (hwidth : HasDomainWidth (Omega : Set (EuclideanSpace ℝ (Fin N))) d)
    (h' : DriftDiffusionState N Omega) :
    ‖(linearInverseDiagCLE hN hne hbdd hconv P h' -
        driftDiffusionFh hN hbdd hconv P h lam h').2.2‖ ≤
      (d / Real.sqrt 2) ^ ((1 : ℝ) / 4) * P.c_p *
        (Classical.choose (exists_h10_l6_bound hN hne hbdd hconv)) ^ ((3 : ℝ) / 4) *
        (Classical.choose (exists_grad_wkp2_l4_bound hN hbdd hconv) * (max R 0 + ‖P.a_u‖) +
          (Classical.choose (exists_grad_wkp2_l4_bound hN hbdd hconv) +
            ‖wkpLaplacianL N Omega‖ * Classical.choose (exists_h1_l4_bound hN hbdd hconv)) *
            (max R 0 + ‖P.a_p‖)) * ‖h'‖ := by
  have hd_pos : 0 < d := (hasDomainWidth_def _ _).1 hwidth |>.1
  let u : TauCeti.Wkp volume Omega 2 2 := (h.1 : TauCeti.Wkp volume Omega 2 2) + P.a_u
  let p : TauCeti.W1p volume Omega 2 := (h.2.2 : TauCeti.W1p volume Omega 2) + P.a_p
  have hu_le : ‖u‖ ≤ max R 0 + ‖P.a_u‖ :=
    (norm_add_le _ _).trans
      (add_le_add (((le_max_left ‖h.1‖ ‖h.2‖).trans hh).trans (le_max_left _ _)) le_rfl)
  have hp_le : ‖p‖ ≤ max R 0 + ‖P.a_p‖ :=
    (norm_add_le _ _).trans (add_le_add
      ((((le_max_right ‖h.2.1‖ ‖h.2.2‖).trans (le_max_right ‖h.1‖ ‖h.2‖)).trans hh).trans
        (le_max_left _ _)) le_rfl)
  have hρ' : ‖(h'.1 : TauCeti.Wkp volume Omega 2 2)‖ ≤ ‖h'‖ := le_max_left _ _
  have hτ' : ‖h'.2.2‖ ≤ ‖h'‖ := (le_max_right _ _).trans (le_max_right _ _)
  refine ContinuousLinearMap.opNorm_le_bound _ ?_ fun ψ ↦ ?_
  · have hC6_nn := (Classical.choose_spec (exists_h10_l6_bound hN hne hbdd hconv)).1.le
    have hCg4_nn := (Classical.choose_spec (exists_grad_wkp2_l4_bound hN hbdd hconv)).1.le
    have hCv4_nn := (Classical.choose_spec (exists_h1_l4_bound hN hbdd hconv)).1.le
    have hcp_nn := P.hc_p.le
    have hR_nn : 0 ≤ max R 0 := le_max_right R 0
    have hAu_nn : 0 ≤ ‖P.a_u‖ := norm_nonneg _
    have hAp_nn : 0 ≤ ‖P.a_p‖ := norm_nonneg _
    have hΔ_nn : 0 ≤ ‖wkpLaplacianL N Omega‖ := norm_nonneg _
    positivity
  · rw [Real.norm_eq_abs, diff_diag_snd_snd_eval hN hne hbdd hconv P h lam h' ψ]
    exact abs_setIntegral_drift_offdiag_le hN hne hbdd hconv P.hc_p hwidth hu_le hp_le
      (h'.1 : TauCeti.Wkp volume Omega 2 2) h'.2.2 ψ hρ' hτ' (norm_nonneg h') (-1) (by simp)

private lemma norm_offDiag_comp3_le {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (P : DriftDiffusionParams N Omega) (h : DriftDiffusionState N Omega)
    {lam d R : ℝ} (hh : ‖h‖ ≤ R)
    (hwidth : HasDomainWidth (Omega : Set (EuclideanSpace ℝ (Fin N))) d)
    (hd : d ≤ linearInverseWidthThreshold hN hne hbdd hconv P R)
    (h' : DriftDiffusionState N Omega) :
    ‖((linearInverseDiagCLE hN hne hbdd hconv P).symm
        (linearInverseDiagCLE hN hne hbdd hconv P h' -
          driftDiffusionFh hN hbdd hconv P h lam h')).2.2‖ ≤ (1 / 2) * ‖h'‖ := by
  have hd_pos : 0 < d := (hasDomainWidth_def _ _).1 hwidth |>.1
  have hd_one : d ≤ 1 := hd.trans (min_le_left _ _)
  have hcomp := (norm_linearInverseDiagCLE_symm_components_le hN hne hbdd hconv P hwidth hd_one
    (linearInverseDiagCLE hN hne hbdd hconv P h' -
      driftDiffusionFh hN hbdd hconv P h lam h')).2.2
  have hdiff3 := diff_diag_snd_snd_norm_le hN hne hbdd hconv P h lam hh hwidth h'
  let K₂₃ := linearInverseOffDiagScale hN hne hbdd hconv P R
  have hd_le2 : d ≤ Real.sqrt 2 * (1 / (2 * max 1 K₂₃)) ^ 4 :=
    hd.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hC6_nn := (Classical.choose_spec (exists_h10_l6_bound hN hne hbdd hconv)).1.le
  have hCg4_nn := (Classical.choose_spec (exists_grad_wkp2_l4_bound hN hbdd hconv)).1.le
  have hCv4_nn := (Classical.choose_spec (exists_h1_l4_bound hN hbdd hconv)).1.le
  have hcp_nn := P.hc_p.le
  have hdp_nn := P.hd_p.le
  have hR_nn : 0 ≤ max R 0 := le_max_right R 0
  have hAu_nn : 0 ≤ ‖P.a_u‖ := norm_nonneg _
  have hAn_nn : 0 ≤ ‖P.a_p‖ := norm_nonneg _
  have hΔ_nn : 0 ≤ ‖wkpLaplacianL N Omega‖ := norm_nonneg _
  have hK_eq : ((3 / 2) / P.d_p) * (P.c_p *
        (Classical.choose (exists_h10_l6_bound hN hne hbdd hconv)) ^ ((3 : ℝ) / 4) *
        (Classical.choose (exists_grad_wkp2_l4_bound hN hbdd hconv) * (max R 0 + ‖P.a_u‖) +
          (Classical.choose (exists_grad_wkp2_l4_bound hN hbdd hconv) +
            ‖wkpLaplacianL N Omega‖ * Classical.choose (exists_h1_l4_bound hN hbdd hconv)) *
            (max R 0 + ‖P.a_p‖))) =
      ((3 / 2) / P.d_p) * P.c_p *
        (Classical.choose (exists_h10_l6_bound hN hne hbdd hconv)) ^ ((3 : ℝ) / 4) *
        (Classical.choose (exists_grad_wkp2_l4_bound hN hbdd hconv) * (max R 0 + ‖P.a_u‖) +
          (Classical.choose (exists_grad_wkp2_l4_bound hN hbdd hconv) +
            ‖wkpLaplacianL N Omega‖ * Classical.choose (exists_h1_l4_bound hN hbdd hconv)) *
            (max R 0 + ‖P.a_p‖)) := by ring
  have hK_le : _ ≤ max 1 K₂₃ :=
    hK_eq.le.trans ((le_max_right _ _).trans (le_max_right 1 K₂₃))
  have hm_pos : 0 < max 1 K₂₃ := lt_max_of_lt_left one_pos
  have hdr_le := rpow_quarter_width_scale_le hd_pos.le hm_pos hd_le2
  have hconst : (d / Real.sqrt 2) ^ ((1 : ℝ) / 4) *
      (((3 / 2) / P.d_p) * (P.c_p *
        (Classical.choose (exists_h10_l6_bound hN hne hbdd hconv)) ^ ((3 : ℝ) / 4) *
        (Classical.choose (exists_grad_wkp2_l4_bound hN hbdd hconv) * (max R 0 + ‖P.a_u‖) +
          (Classical.choose (exists_grad_wkp2_l4_bound hN hbdd hconv) +
            ‖wkpLaplacianL N Omega‖ * Classical.choose (exists_h1_l4_bound hN hbdd hconv)) *
            (max R 0 + ‖P.a_p‖)))) ≤ 1 / 2 := by
    have hK_nn : 0 ≤ ((3 / 2) / P.d_p) * (P.c_p *
        (Classical.choose (exists_h10_l6_bound hN hne hbdd hconv)) ^ ((3 : ℝ) / 4) *
        (Classical.choose (exists_grad_wkp2_l4_bound hN hbdd hconv) * (max R 0 + ‖P.a_u‖) +
          (Classical.choose (exists_grad_wkp2_l4_bound hN hbdd hconv) +
            ‖wkpLaplacianL N Omega‖ * Classical.choose (exists_h1_l4_bound hN hbdd hconv)) *
            (max R 0 + ‖P.a_p‖))) := by positivity
    have hM_nn : 0 ≤ 1 / (2 * max 1 K₂₃) := by positivity
    calc _ ≤ (1 / (2 * max 1 K₂₃)) * max 1 K₂₃ :=
          mul_le_mul hdr_le hK_le hK_nn hM_nn
      _ = 1 / 2 := by field_simp [hm_pos.ne']
  calc ‖((linearInverseDiagCLE hN hne hbdd hconv P).symm
          (linearInverseDiagCLE hN hne hbdd hconv P h' -
            driftDiffusionFh hN hbdd hconv P h lam h')).2.2‖
      ≤ ((3 / 2) / P.d_p) * ‖(linearInverseDiagCLE hN hne hbdd hconv P h' -
          driftDiffusionFh hN hbdd hconv P h lam h').2.2‖ := hcomp
    _ ≤ ((3 / 2) / P.d_p) * ((d / Real.sqrt 2) ^ ((1 : ℝ) / 4) * P.c_p *
          (Classical.choose (exists_h10_l6_bound hN hne hbdd hconv)) ^ ((3 : ℝ) / 4) *
          (Classical.choose (exists_grad_wkp2_l4_bound hN hbdd hconv) * (max R 0 + ‖P.a_u‖) +
            (Classical.choose (exists_grad_wkp2_l4_bound hN hbdd hconv) +
              ‖wkpLaplacianL N Omega‖ * Classical.choose (exists_h1_l4_bound hN hbdd hconv)) *
              (max R 0 + ‖P.a_p‖)) * ‖h'‖) :=
        mul_le_mul_of_nonneg_left hdiff3 (by positivity)
    _ = ((d / Real.sqrt 2) ^ ((1 : ℝ) / 4) * (((3 / 2) / P.d_p) * (P.c_p *
          (Classical.choose (exists_h10_l6_bound hN hne hbdd hconv)) ^ ((3 : ℝ) / 4) *
          (Classical.choose (exists_grad_wkp2_l4_bound hN hbdd hconv) * (max R 0 + ‖P.a_u‖) +
            (Classical.choose (exists_grad_wkp2_l4_bound hN hbdd hconv) +
              ‖wkpLaplacianL N Omega‖ * Classical.choose (exists_h1_l4_bound hN hbdd hconv)) *
              (max R 0 + ‖P.a_p‖))))) * ‖h'‖ := by ring
    _ ≤ (1 / 2) * ‖h'‖ := mul_le_mul_of_nonneg_right hconst (norm_nonneg h')

private noncomputable def linearInversePerturbCLM {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (P : DriftDiffusionParams N Omega) (h : DriftDiffusionState N Omega) (lam : ℝ) :
    DriftDiffusionState N Omega →L[ℝ] DriftDiffusionState N Omega :=
  ((linearInverseDiagCLE hN hne hbdd hconv P).symm :
      DriftDiffusionCodomain N Omega →L[ℝ] DriftDiffusionState N Omega).comp
    ((linearInverseDiagCLE hN hne hbdd hconv P :
        DriftDiffusionState N Omega →L[ℝ] DriftDiffusionCodomain N Omega) -
      driftDiffusionFh hN hbdd hconv P h lam)

private lemma norm_linearInversePerturbCLM_le_half {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (P : DriftDiffusionParams N Omega) (h : DriftDiffusionState N Omega)
    {lam d R : ℝ} (hh : ‖h‖ ≤ R) (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    (hwidth : HasDomainWidth (Omega : Set (EuclideanSpace ℝ (Fin N))) d)
    (hd : d ≤ linearInverseWidthThreshold hN hne hbdd hconv P R) :
    ‖linearInversePerturbCLM hN hne hbdd hconv P h lam‖ ≤ 1 / 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun h' ↦ ?_
  change ‖((linearInverseDiagCLE hN hne hbdd hconv P).symm
      (linearInverseDiagCLE hN hne hbdd hconv P h' -
        driftDiffusionFh hN hbdd hconv P h lam h'))‖ ≤ (1 / 2) * ‖h'‖
  exact max_le
    (norm_offDiag_comp1_le hN hne hbdd hconv P h hlam hwidth hd h')
    (max_le
      (norm_offDiag_comp2_le hN hne hbdd hconv P h hh hwidth hd h')
      (norm_offDiag_comp3_le hN hne hbdd hconv P h hh hwidth hd h'))

private lemma linearInversePerturbCLM_apply {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (P : DriftDiffusionParams N Omega) (h : DriftDiffusionState N Omega) (lam : ℝ)
    (h' : DriftDiffusionState N Omega) :
    linearInversePerturbCLM hN hne hbdd hconv P h lam h' =
      (linearInverseDiagCLE hN hne hbdd hconv P).symm
        (linearInverseDiagCLE hN hne hbdd hconv P h' -
          driftDiffusionFh hN hbdd hconv P h lam h') :=
  rfl

private lemma linearInversePerturbCLM_norm_lt_one {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (P : DriftDiffusionParams N Omega) (h : DriftDiffusionState N Omega)
    {lam d R : ℝ} (hh : ‖h‖ ≤ R) (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    (hwidth : HasDomainWidth (Omega : Set (EuclideanSpace ℝ (Fin N))) d)
    (hd : d ≤ linearInverseWidthThreshold hN hne hbdd hconv P R) :
    ‖linearInversePerturbCLM hN hne hbdd hconv P h lam‖ < 1 :=
  (norm_linearInversePerturbCLM_le_half hN hne hbdd hconv P h hh hlam hwidth hd).trans_lt
    (by norm_num)

private noncomputable def clmOneSubTransCLE {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (G : E →L[ℝ] E) (hG : ‖G‖ < 1) (D : E ≃L[ℝ] F) :
    E ≃L[ℝ] F :=
  (ContinuousLinearMap.oneSubCLE (𝕜 := ℝ) (X := E) G hG).trans D

private lemma clm_oneSubCLE_trans_apply_eq {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (G : E →L[ℝ] E) (hG : ‖G‖ < 1) (D : E ≃L[ℝ] F) (x : E) :
    clmOneSubTransCLE G hG D x = D (x - G x) :=
  congrArg D (ContinuousLinearMap.oneSubCLE_apply (𝕜 := ℝ) (X := E) G hG x)

private lemma clm_oneSubCLE_trans_symm_opNorm_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (G : E →L[ℝ] E) (hG : ‖G‖ < 1) (hG_half : ‖G‖ ≤ 1 / 2)
    (D : E ≃L[ℝ] F) {M₁ : ℝ} (hD : ‖(D.symm : F →L[ℝ] E)‖ ≤ M₁) :
    ‖((clmOneSubTransCLE G hG D).symm : F →L[ℝ] E)‖ ≤ 2 * M₁ := by
  have honeSub : ‖((ContinuousLinearMap.oneSubCLE (𝕜 := ℝ) (X := E) G hG).symm :
      E →L[ℝ] E)‖ ≤ 2 :=
    (ContinuousLinearMap.norm_oneSubCLE_symm_le (𝕜 := ℝ) (X := E) G hG).trans
      ((inv_anti₀ (by linarith) (sub_le_sub_left hG_half 1)).trans_eq (by norm_num))
  have hcoe : ((clmOneSubTransCLE G hG D).symm : F →L[ℝ] E) =
      ((ContinuousLinearMap.oneSubCLE (𝕜 := ℝ) (X := E) G hG).symm : E →L[ℝ] E).comp
        (D.symm : F →L[ℝ] E) :=
    ContinuousLinearMap.ext fun _ ↦ rfl
  calc ‖((clmOneSubTransCLE G hG D).symm : F →L[ℝ] E)‖
      = ‖((ContinuousLinearMap.oneSubCLE (𝕜 := ℝ) (X := E) G hG).symm : E →L[ℝ] E).comp
          (D.symm : F →L[ℝ] E)‖ := congrArg norm hcoe
    _ ≤ ‖((ContinuousLinearMap.oneSubCLE (𝕜 := ℝ) (X := E) G hG).symm : E →L[ℝ] E)‖ *
          ‖(D.symm : F →L[ℝ] E)‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 2 * M₁ := mul_le_mul honeSub hD (norm_nonneg _) (by norm_num)

/-- Linearized invertibility (`Proposition 3.4`): for `‖h‖ ≤ R`, `lam ∈ [0, 1]`, and domain
width `0 < d ≤ linearInverseWidthThreshold hN hne hbdd hconv P R`, `F_h(h, λ)` is a
continuous linear equivalence `driftDiffusionFhCLE : ℋ ≃L[ℝ] 𝒢`. -/
def driftDiffusionFhCLE {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (P : DriftDiffusionParams N Omega) (h : DriftDiffusionState N Omega)
    {lam d R : ℝ} (hh : ‖h‖ ≤ R) (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    (hwidth : HasDomainWidth (Omega : Set (EuclideanSpace ℝ (Fin N))) d)
    (hd : d ≤ linearInverseWidthThreshold hN hne hbdd hconv P R) :
    DriftDiffusionState N Omega ≃L[ℝ] DriftDiffusionCodomain N Omega :=
  clmOneSubTransCLE (E := DriftDiffusionState N Omega) (F := DriftDiffusionCodomain N Omega)
    (linearInversePerturbCLM hN hne hbdd hconv P h lam)
    (linearInversePerturbCLM_norm_lt_one hN hne hbdd hconv P h hh hlam hwidth hd)
    (linearInverseDiagCLE hN hne hbdd hconv P)

/-- Exact evaluation formula `(driftDiffusionFhCLE ... h') = driftDiffusionFh ... h lam h'`
(`Proposition 3.4`). -/
theorem driftDiffusionFhCLE_apply {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (P : DriftDiffusionParams N Omega) (h : DriftDiffusionState N Omega)
    {lam d R : ℝ} (hh : ‖h‖ ≤ R) (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    (hwidth : HasDomainWidth (Omega : Set (EuclideanSpace ℝ (Fin N))) d)
    (hd : d ≤ linearInverseWidthThreshold hN hne hbdd hconv P R)
    (h' : DriftDiffusionState N Omega) :
    driftDiffusionFhCLE hN hne hbdd hconv P h hh hlam hwidth hd h' =
      driftDiffusionFh hN hbdd hconv P h lam h' := by
  let D := linearInverseDiagCLE hN hne hbdd hconv P
  let G := linearInversePerturbCLM hN hne hbdd hconv P h lam
  have hG : ‖G‖ < 1 :=
    linearInversePerturbCLM_norm_lt_one hN hne hbdd hconv P h hh hlam hwidth hd
  calc driftDiffusionFhCLE hN hne hbdd hconv P h hh hlam hwidth hd h'
      = D (h' - G h') := clm_oneSubCLE_trans_apply_eq
          (E := DriftDiffusionState N Omega) (F := DriftDiffusionCodomain N Omega) G hG D h'
    _ = D h' - D (G h') := D.map_sub h' (G h')
    _ = D h' - D (D.symm (D h' - driftDiffusionFh hN hbdd hconv P h lam h')) :=
        congrArg (fun z ↦ D h' - D z)
          (linearInversePerturbCLM_apply hN hne hbdd hconv P h lam h')
    _ = D h' - (D h' - driftDiffusionFh hN hbdd hconv P h lam h') :=
        congrArg (D h' - ·) (D.apply_symm_apply _)
    _ = driftDiffusionFh hN hbdd hconv P h lam h' := sub_sub_cancel _ _

/-- Uniform operator-norm bound `‖(driftDiffusionFhCLE ...).symm‖ ≤ linearInverseNormBound`
(`Proposition 3.4` sharp repair). -/
theorem norm_driftDiffusionFhCLE_symm_le {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (P : DriftDiffusionParams N Omega) (h : DriftDiffusionState N Omega)
    {lam d R : ℝ} (hh : ‖h‖ ≤ R) (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    (hwidth : HasDomainWidth (Omega : Set (EuclideanSpace ℝ (Fin N))) d)
    (hd : d ≤ linearInverseWidthThreshold hN hne hbdd hconv P R) :
    ‖((driftDiffusionFhCLE hN hne hbdd hconv P h hh hlam hwidth hd).symm :
        DriftDiffusionCodomain N Omega →L[ℝ] DriftDiffusionState N Omega)‖ ≤
      linearInverseNormBound hN hne hbdd hconv P := by
  have hd_one : d ≤ 1 := hd.trans (min_le_left _ _)
  let D := linearInverseDiagCLE hN hne hbdd hconv P
  let G := linearInversePerturbCLM hN hne hbdd hconv P h lam
  have hG_half : ‖G‖ ≤ 1 / 2 :=
    norm_linearInversePerturbCLM_le_half hN hne hbdd hconv P h hh hlam hwidth hd
  have hG_lt : ‖G‖ < 1 :=
    linearInversePerturbCLM_norm_lt_one hN hne hbdd hconv P h hh hlam hwidth hd
  have hD0 : ‖(D.symm : DriftDiffusionCodomain N Omega →L[ℝ] DriftDiffusionState N Omega)‖ ≤
      linearInverseNormBound hN hne hbdd hconv P / 2 := by
    have hM1_nn : 0 ≤ linearInverseNormBound hN hne hbdd hconv P / 2 :=
      div_nonneg (linearInverseNormBound_pos hN hne hbdd hconv P).le (by norm_num)
    refine ContinuousLinearMap.opNorm_le_bound _ hM1_nn fun g ↦ ?_
    have hcomp := norm_linearInverseDiagCLE_symm_components_le hN hne hbdd hconv P hwidth hd_one g
    have hg1 : ‖g.1‖ ≤ ‖g‖ := le_max_left _ _
    have hg2 : ‖g.2.1‖ ≤ ‖g‖ := (le_max_left _ _).trans (le_max_right _ _)
    have hg3 : ‖g.2.2‖ ≤ ‖g‖ := (le_max_right _ _).trans (le_max_right _ _)
    let M₁ := linearInverseNormBound hN hne hbdd hconv P / 2
    have hM1_eq : M₁ = max ‖((convexDirichletLaplacianCLE hN hne hbdd hconv).symm :
        Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) →L[ℝ]
        TauCeti.PDE.DirichletW2p.ZeroTraceW2p volume Omega 2)‖
        (max ((3 / 2) / P.d_n) ((3 / 2) / P.d_p)) := by
      dsimp only [M₁, linearInverseNormBound]; ring
    have hC1_le : ‖((convexDirichletLaplacianCLE hN hne hbdd hconv).symm :
        Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) →L[ℝ]
        TauCeti.PDE.DirichletW2p.ZeroTraceW2p volume Omega 2)‖ ≤ M₁ :=
      (le_max_left _ _).trans_eq hM1_eq.symm
    have hn_le : (3 / 2) / P.d_n ≤ M₁ :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans_eq hM1_eq.symm
    have hp_le : (3 / 2) / P.d_p ≤ M₁ :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans_eq hM1_eq.symm
    have h1 : ‖(D.symm g).1‖ ≤ M₁ * ‖g‖ :=
      hcomp.1.trans (mul_le_mul hC1_le hg1 (norm_nonneg _) hM1_nn)
    have h2 : ‖(D.symm g).2.1‖ ≤ M₁ * ‖g‖ :=
      hcomp.2.1.trans (mul_le_mul hn_le hg2 (norm_nonneg _) hM1_nn)
    have h3 : ‖(D.symm g).2.2‖ ≤ M₁ * ‖g‖ :=
      hcomp.2.2.trans (mul_le_mul hp_le hg3 (norm_nonneg _) hM1_nn)
    exact max_le h1 (max_le h2 h3)
  have hmain := clm_oneSubCLE_trans_symm_opNorm_le
    (E := DriftDiffusionState N Omega) (F := DriftDiffusionCodomain N Omega)
    G hG_lt hG_half D hD0
  refine hmain.trans_eq (by ring)

/-- Parameter-shrinking helper for fixed domain `Omega` and boundary/diffusion data: once
`d ≤ 1`, `d ≤ √2 / (4 * max 1 ‖(-Δ_D)^{-1}‖)`, and `d ≤ √2 / 16`, choosing `c_n, c_p`
sufficiently small yields `d ≤ linearInverseWidthThreshold ... R`. -/
theorem exists_pos_coeff_le_linearInverseWidthThreshold {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    {d_n d_p : ℝ} (hd_n : 0 < d_n) (hd_p : 0 < d_p)
    (D : Lp ℝ ∞ (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))))
    (a_u : TauCeti.Wkp volume Omega 2 2)
    (a_n a_p : TauCeti.W1p volume Omega 2) (R d : ℝ)
    (hd_one : d ≤ 1) (hd_sixteenth : d ≤ Real.sqrt 2 / 16)
    (hd_comp1 : d ≤ Real.sqrt 2 / (4 * max 1
      ‖((convexDirichletLaplacianCLE hN hne hbdd hconv).symm :
        Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) →L[ℝ]
        TauCeti.PDE.DirichletW2p.ZeroTraceW2p volume Omega 2)‖)) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (c_n c_p : ℝ) (hc_n : 0 < c_n) (hc_p : 0 < c_p),
      c_n ≤ c₀ → c_p ≤ c₀ →
        d ≤ linearInverseWidthThreshold hN hne hbdd hconv
          ⟨d_n, c_n, d_p, c_p, hd_n, hc_n, hd_p, hc_p, D, a_u, a_n, a_p⟩ R := by
  let C₆ := Classical.choose (exists_h10_l6_bound hN hne hbdd hconv)
  let C_v4 := Classical.choose (exists_h1_l4_bound hN hbdd hconv)
  let C_g4 := Classical.choose (exists_grad_wkp2_l4_bound hN hbdd hconv)
  let C_Δ := ‖wkpLaplacianL N Omega‖
  have hC6_nn := (Classical.choose_spec (exists_h10_l6_bound hN hne hbdd hconv)).1.le
  have hCv4_nn := (Classical.choose_spec (exists_h1_l4_bound hN hbdd hconv)).1.le
  have hCg4_nn := (Classical.choose_spec (exists_grad_wkp2_l4_bound hN hbdd hconv)).1.le
  have hR_nn : 0 ≤ max R 0 := le_max_right R 0
  have hAu_nn : 0 ≤ ‖a_u‖ := norm_nonneg _
  have hAn_nn : 0 ≤ ‖a_n‖ := norm_nonneg _
  have hAp_nn : 0 ≤ ‖a_p‖ := norm_nonneg _
  have hΔ_nn : 0 ≤ C_Δ := norm_nonneg _
  let B₂ := ((3 / 2) / d_n) * C₆ ^ ((3 : ℝ) / 4) *
    (C_g4 * (max R 0 + ‖a_u‖) + (C_g4 + C_Δ * C_v4) * (max R 0 + ‖a_n‖))
  let B₃ := ((3 / 2) / d_p) * C₆ ^ ((3 : ℝ) / 4) *
    (C_g4 * (max R 0 + ‖a_u‖) + (C_g4 + C_Δ * C_v4) * (max R 0 + ‖a_p‖))
  have hB₂_nn : 0 ≤ B₂ := by dsimp only [B₂]; positivity
  have hB₃_nn : 0 ≤ B₃ := by dsimp only [B₃]; positivity
  let B := max 1 (max B₂ B₃)
  have hB_pos : 0 < B := lt_max_of_lt_left one_pos
  refine ⟨1 / B, div_pos one_pos hB_pos, fun c_n c_p hc_n hc_p hcn_le hcp_le ↦ ?_⟩
  let P : DriftDiffusionParams N Omega :=
    ⟨d_n, c_n, d_p, c_p, hd_n, hc_n, hd_p, hc_p, D, a_u, a_n, a_p⟩
  have hK₂ : ((3 / 2) / P.d_n) * P.c_n * C₆ ^ ((3 : ℝ) / 4) *
      (C_g4 * (max R 0 + ‖P.a_u‖) + (C_g4 + C_Δ * C_v4) * (max R 0 + ‖P.a_n‖)) ≤ 1 := by
    have heq : ((3 / 2) / P.d_n) * P.c_n * C₆ ^ ((3 : ℝ) / 4) *
        (C_g4 * (max R 0 + ‖P.a_u‖) + (C_g4 + C_Δ * C_v4) * (max R 0 + ‖P.a_n‖)) =
        P.c_n * B₂ := by
      dsimp only [B₂, P]; ring
    rw [heq]
    calc P.c_n * B₂ ≤ (1 / B) * B := mul_le_mul hcn_le
          ((le_max_left B₂ B₃).trans (le_max_right 1 _)) hB₂_nn (by positivity)
      _ = 1 := one_div_mul_cancel hB_pos.ne'
  have hK₃ : ((3 / 2) / P.d_p) * P.c_p * C₆ ^ ((3 : ℝ) / 4) *
      (C_g4 * (max R 0 + ‖P.a_u‖) + (C_g4 + C_Δ * C_v4) * (max R 0 + ‖P.a_p‖)) ≤ 1 := by
    have heq : ((3 / 2) / P.d_p) * P.c_p * C₆ ^ ((3 : ℝ) / 4) *
        (C_g4 * (max R 0 + ‖P.a_u‖) + (C_g4 + C_Δ * C_v4) * (max R 0 + ‖P.a_p‖)) =
        P.c_p * B₃ := by
      dsimp only [B₃, P]; ring
    rw [heq]
    calc P.c_p * B₃ ≤ (1 / B) * B := mul_le_mul hcp_le
          ((le_max_right B₂ B₃).trans (le_max_right 1 _)) hB₃_nn (by positivity)
      _ = 1 := one_div_mul_cancel hB_pos.ne'
  have hK₂₃ : linearInverseOffDiagScale hN hne hbdd hconv P R ≤ 1 := max_le hK₂ hK₃
  have hmax1 : max 1 (linearInverseOffDiagScale hN hne hbdd hconv P R) = 1 := max_eq_left hK₂₃
  refine le_min hd_one (le_min hd_comp1 ?_)
  rw [hmax1]
  have hd_four : Real.sqrt 2 * (1 / (2 * 1)) ^ 4 = Real.sqrt 2 / 16 := by ring
  rw [hd_four]
  exact hd_sixteenth

end LinearizedInvertibility

end Papers.arxiv_2412_01918

