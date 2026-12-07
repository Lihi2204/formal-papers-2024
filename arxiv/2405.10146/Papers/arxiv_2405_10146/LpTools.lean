module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arne Bouillon, Toon Ingelaere, Giovanni
   Samaey, "Single-ensemble multilevel Monte Carlo for discrete ensemble Kalman methods",
   arXiv:2405.10146 (2024), https://arxiv.org/abs/2405.10146. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4
   (licensed under Apache-2.0); no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.MonteCarlo.LpError
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Notation, $L^p$ / $L^{\ge 2}$ Calculus, Loewner Inequalities, and Asymptotics

Formalization of Section 2 (Properties 1–4, Loewner matrix inequalities, and asymptotic
domination/equivalence relations) of Arne Bouillon, Toon Ingelaere, and Giovanni Samaey,
*Single-ensemble multilevel Monte Carlo for discrete ensemble Kalman methods*
(`arXiv:2405.10146v2`, `ms.tex`).

## Main declarations

* `MemLpGeTwo` ($L^{\ge 2}(P)$ membership for all $p \ge 2$), with
  `memLpGeTwo_def`, `memLpGeTwo_iff`, and closure under
  constants, linear combinations, finite sums, norm domination, measure-preserving pullbacks,
  bounded bilinear maps, pairs/projections, Euclidean coordinates, matrix entries, matrix-vector
  products, and matrix products.
* `rvLpNorm` ($\|u\|_p = (\mathbb{E}[\|u\|^p])^{1/p}$), with
  `rvLpNorm_def`, `rvLpNorm_nonneg`, `rvLpNorm_eq_toReal_eLpNorm`,
  algebraic homogeneity/triangle inequalities, measure-preserving invariance, Lyapunov exponent
  monotonicity `rvLpNorm_le_of_le`, and product/coordinate bounds.
* **Property 1 (Generalized Hölder)**: `rvLpNorm_bilin_le_of_holder`,
  `rvLpNorm_bilin_le_two_mul`, and specializations for scalar multiplication,
  scalar-vector action, `Matrix.mulVec` on `EuclideanSpace`, and `Matrix.mul` under
  `Matrix.Norms.L2Operator`.
* **Property 2 (Norm ordering)**: `norm_integral_le_integral_norm`,
  `integral_norm_le_rvLpNorm`, `norm_integral_le_rvLpNorm`.
* **Property 3 ($L^p$ monotonicity)**: `memLp_of_ae_norm_le`,
  `rvLpNorm_le_of_ae_norm_le`, `rvLpNorm_le_of_norm_le`.
* **Property 4 (Marcinkiewicz–Zygmund inequality)**:
  `rvLpNorm_sampleMean_le_of_iIndepFun_mean_zero_real`,
  `rvLpNorm_sampleMean_le_of_iIndepFun_mean_zero_euc`,
  `rvLpNorm_sampleMean_le_of_iIndepFun_mean_zero_matrix`, and the
  `EuclideanSpace ℝ (Fin 2)` Rademacher non-vacuity and sharpness witness
  `exists_sharp_rvLpNorm_sampleMean_euc`.
* **Loewner matrix inequalities**: `posDef_of_smul_one_le`,
  `posDef_of_posDef_le`, `exists_pos_smul_one_le_of_posDef`,
  `l2_opNorm_le_of_nonneg_of_le`, `l2_opNorm_inv_le_of_smul_one_le`,
  `l2_opNorm_inv_one_add_le`, `l2_opNorm_inv_sub_inv_le`,
  `l2_opNorm_inv_one_add_sub_inv_one_add_le`,
  `posDef_mul_mul_transpose_add_of_posDef`,
  `l2_opNorm_inv_mul_add_le_of_smul_one_le`,
  `l2_opNorm_inv_mul_add_sub_inv_mul_add_le`.
* **Asymptotic relations**: `AsymptoticLe` ($\lesssim$) and
  `AsymptoticEquiv` ($\eqsim$) with algebraic, order, and filter calculus.

## Source correspondence

Anchored to `ms.tex`, Section 2:
* $L^p$ / $L^{\ge 2}$ spaces: `rvLpNorm`, `MemLpGeTwo`.
* Property 1 (`ms.tex:155`, Generalized Hölder): `rvLpNorm_bilin_le_of_holder`,
  `rvLpNorm_bilin_le_two_mul`, `rvLpNorm_mul_le_of_holder`,
  `rvLpNorm_mul_le_two_mul`, `rvLpNorm_smul_le_of_holder`,
  `rvLpNorm_smul_le_two_mul`, `rvLpNorm_matrixMulVec_le_of_holder`,
  `rvLpNorm_matrixMulVec_le_two_mul`, `rvLpNorm_matrixMul_le_of_holder`,
  `rvLpNorm_matrixMul_le_two_mul`.
* Property 2 (`ms.tex:159`, Norm ordering): `norm_integral_le_integral_norm`,
  `integral_norm_le_rvLpNorm`, `norm_integral_le_rvLpNorm`.
* Property 3 (`ms.tex:163`, $L^p$ monotonicity): `memLp_of_ae_norm_le`,
  `rvLpNorm_le_of_ae_norm_le`, `rvLpNorm_le_of_norm_le`.
* Property 4 (`ms.tex:167`, Marcinkiewicz–Zygmund):
  `rvLpNorm_sampleMean_le_of_iIndepFun_mean_zero_real`,
  `rvLpNorm_sampleMean_le_of_iIndepFun_mean_zero_euc`,
  `rvLpNorm_sampleMean_le_of_iIndepFun_mean_zero_matrix`,
  `exists_sharp_rvLpNorm_sampleMean_euc`.
* Loewner matrix order ($A \succ 0$, $A \succeq 0$, $A \succ B$, $A \succeq B$) and inverse
  operator-norm stability: `MatrixOrder` / `Matrix.PosDef` / `Matrix.PosSemidef` bridge theorems
  listed above.
* Asymptotic relations ($f \lesssim g$, $f \eqsim g$): `AsymptoticLe`,
  `AsymptoticEquiv` and `asymptoticLe_*` / `asymptoticEquiv_*`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory Set
open scoped ENNReal Matrix Topology

namespace Papers.arxiv_2405_10146

open ProbabilityTheory

/-! ### The $L^{\ge 2}$ space of random variables -/

section MemLpGeTwo

variable {Ω E E₁ E₂ E₃ : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Membership in $L^{\ge 2}(\Omega, E) = \bigcap_{p \ge 2} L^p(\Omega, E)$, meaning that `u`
belongs to `MeasureTheory.MemLp u (ENNReal.ofReal p) P` for every real exponent `p ≥ 2`. -/
@[expose] def MemLpGeTwo [NormedAddCommGroup E] (P : Measure Ω) (u : Ω → E) : Prop :=
  ∀ p : ℝ, 2 ≤ p → MemLp u (ENNReal.ofReal p) P

/-- Definitional expansion of `MemLpGeTwo`. -/
theorem memLpGeTwo_def [NormedAddCommGroup E] (P : Measure Ω) (u : Ω → E) :
    MemLpGeTwo P u = ∀ p : ℝ, 2 ≤ p → MemLp u (ENNReal.ofReal p) P :=
  rfl

/-- Equivalence characterization of `MemLpGeTwo`. -/
@[grind =]
theorem memLpGeTwo_iff [NormedAddCommGroup E] {P : Measure Ω} {u : Ω → E} :
    MemLpGeTwo P u ↔ ∀ p : ℝ, 2 ≤ p → MemLp u (ENNReal.ofReal p) P :=
  Iff.rfl

variable [NormedAddCommGroup E] [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
  [NormedAddCommGroup E₃]

/-- Extract `MeasureTheory.MemLp` at any exponent `p ≥ 2` from `MemLpGeTwo`. -/
theorem MemLpGeTwo.memLp {u : Ω → E} (hu : MemLpGeTwo P u) (p : ℝ) (hp : 2 ≤ p) :
    MemLp u (ENNReal.ofReal p) P :=
  hu p hp

/-- On a finite measure space, `MemLpGeTwo` implies `MeasureTheory.MemLp` at every exponent
`p ≥ 1`. -/
theorem MemLpGeTwo.memLp_of_one_le [IsFiniteMeasure P] {u : Ω → E} (hu : MemLpGeTwo P u)
    (p : ℝ) (_hp : 1 ≤ p) : MemLp u (ENNReal.ofReal p) P := by
  by_cases hp2 : 2 ≤ p
  · exact hu.memLp p hp2
  · exact (hu.memLp 2 le_rfl).mono_exponent (ENNReal.ofReal_le_ofReal (le_of_not_ge hp2))

/-- Every random variable in `MemLpGeTwo` is almost everywhere strongly measurable. -/
theorem MemLpGeTwo.aestronglyMeasurable {u : Ω → E} (hu : MemLpGeTwo P u) :
    AEStronglyMeasurable u P :=
  (hu.memLp 2 le_rfl).aestronglyMeasurable

/-- Every random variable in `MemLpGeTwo` is almost everywhere measurable when `E` is Borel. -/
theorem MemLpGeTwo.aemeasurable [MeasurableSpace E] [BorelSpace E] {u : Ω → E}
    (hu : MemLpGeTwo P u) : AEMeasurable u P :=
  hu.aestronglyMeasurable.aemeasurable

/-- On a finite measure space, every random variable in `MemLpGeTwo` is Bochner integrable. -/
theorem MemLpGeTwo.integrable [IsFiniteMeasure P] {u : Ω → E} (hu : MemLpGeTwo P u) :
    Integrable u P :=
  (hu.memLp_of_one_le 1 le_rfl).integrable (by simp)

/-- Congruence of `MemLpGeTwo` under almost-everywhere equality. -/
theorem MemLpGeTwo.congr_ae {u v : Ω → E} (hu : MemLpGeTwo P u) (h : u =ᵐ[P] v) :
    MemLpGeTwo P v :=
  fun p hp ↦ (hu.memLp p hp).ae_eq h

/-- Constant functions belong to `MemLpGeTwo` on any finite measure space. -/
theorem MemLpGeTwo.const [IsFiniteMeasure P] (c : E) :
    MemLpGeTwo P (fun _ ↦ c) :=
  fun _ _ ↦ memLp_const c

/-- The zero function belongs to `MemLpGeTwo`. -/
theorem MemLpGeTwo.zero : MemLpGeTwo P (0 : Ω → E) :=
  fun _ _ ↦ MemLp.zero

/-- `MemLpGeTwo` is closed under pointwise addition. -/
theorem MemLpGeTwo.add {u v : Ω → E} (hu : MemLpGeTwo P u) (hv : MemLpGeTwo P v) :
    MemLpGeTwo P (fun ω ↦ u ω + v ω) :=
  fun p hp ↦ (hu.memLp p hp).add (hv.memLp p hp)

/-- `MemLpGeTwo` is closed under pointwise subtraction. -/
theorem MemLpGeTwo.sub {u v : Ω → E} (hu : MemLpGeTwo P u) (hv : MemLpGeTwo P v) :
    MemLpGeTwo P (fun ω ↦ u ω - v ω) :=
  fun p hp ↦ (hu.memLp p hp).sub (hv.memLp p hp)

/-- `MemLpGeTwo` is closed under pointwise negation. -/
theorem MemLpGeTwo.neg {u : Ω → E} (hu : MemLpGeTwo P u) : MemLpGeTwo P (fun ω ↦ -u ω) :=
  fun p hp ↦ (hu.memLp p hp).neg

/-- `MemLpGeTwo` is closed under scalar multiplication by a bounded scalar action. -/
theorem MemLpGeTwo.smul {𝕜 : Type*} [NormedRing 𝕜] [MulActionWithZero 𝕜 E] [IsBoundedSMul 𝕜 E]
    (c : 𝕜) {u : Ω → E} (hu : MemLpGeTwo P u) : MemLpGeTwo P (fun ω ↦ c • u ω) :=
  fun p hp ↦ (hu.memLp p hp).const_smul c

/-- `MemLpGeTwo` is closed under finite sums. -/
theorem MemLpGeTwo.sum {ι : Type*} (s : Finset ι) {u : ι → Ω → E}
    (hu : ∀ i ∈ s, MemLpGeTwo P (u i)) : MemLpGeTwo P (fun ω ↦ ∑ i ∈ s, u i ω) :=
  fun p hp ↦ memLp_finsetSum s fun i hi ↦ (hu i hi).memLp p hp

/-- Pointwise norm of a variable in `MemLpGeTwo` also belongs to `MemLpGeTwo`. -/
theorem MemLpGeTwo.norm {u : Ω → E} (hu : MemLpGeTwo P u) : MemLpGeTwo P (fun ω ↦ ‖u ω‖) :=
  fun p hp ↦ (hu.memLp p hp).norm

/-- Almost-everywhere norm domination transfers `MemLpGeTwo` between normed spaces. -/
theorem MemLpGeTwo.of_ae_norm_le {u : Ω → E₁} {v : Ω → E₂} (hv : MemLpGeTwo P v)
    (hu : AEStronglyMeasurable u P) (h : ∀ᵐ ω ∂P, ‖u ω‖ ≤ ‖v ω‖) : MemLpGeTwo P u :=
  fun p hp ↦ (hv.memLp p hp).of_le hu h

/-- Everywhere norm domination transfers `MemLpGeTwo` between normed spaces. -/
theorem MemLpGeTwo.of_norm_le {u : Ω → E₁} {v : Ω → E₂} (hv : MemLpGeTwo P v)
    (hu : AEStronglyMeasurable u P) (h : ∀ ω, ‖u ω‖ ≤ ‖v ω‖) : MemLpGeTwo P u :=
  hv.of_ae_norm_le hu (Eventually.of_forall h)

/-- Pulling back along a measure-preserving map preserves `MemLpGeTwo`. -/
theorem MemLpGeTwo.comp_measurePreserving {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {f : Ω → Ω'} {u : Ω' → E} (hu : MemLpGeTwo P' u) (hf : MeasurePreserving f P P') :
    MemLpGeTwo P (u ∘ f) :=
  fun p hp ↦ (hu.memLp p hp).comp_measurePreserving hf

private lemma holderTriple_ofReal {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hpqr : 1 / p = 1 / q + 1 / r) :
    ENNReal.HolderTriple (ENNReal.ofReal q) (ENNReal.ofReal r) (ENNReal.ofReal p) where
  inv_add_inv_eq_inv := by
    rw [← ENNReal.ofReal_inv_of_pos hq, ← ENNReal.ofReal_inv_of_pos hr,
      ← ENNReal.ofReal_inv_of_pos hp, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    simpa only [one_div] using hpqr.symm

/-- `MemLpGeTwo` is closed under bounded real-bilinear maps. -/
theorem MemLpGeTwo.bilin [NormedSpace ℝ E₁] [NormedSpace ℝ E₂] [NormedSpace ℝ E₃]
    (B : E₁ →L[ℝ] E₂ →L[ℝ] E₃) {u : Ω → E₁} {v : Ω → E₂}
    (hu : MemLpGeTwo P u) (hv : MemLpGeTwo P v) : MemLpGeTwo P (fun ω ↦ B (u ω) (v ω)) := by
  intro p hp
  have hp0 : 0 < p := by linarith
  have h2p : 2 ≤ 2 * p := by linarith
  have htriple : ENNReal.HolderTriple (ENNReal.ofReal (2 * p)) (ENNReal.ofReal (2 * p))
      (ENNReal.ofReal p) :=
    holderTriple_ofReal hp0 (by linarith) (by linarith) (by ring)
  exact (hu.memLp (2 * p) h2p).of_bilin (fun x y ↦ B x y) ‖B‖₊ (hv.memLp (2 * p) h2p)
    B.continuous₂ (Eventually.of_forall fun ω ↦ by
      simpa only [← NNReal.coe_le_coe, NNReal.coe_mul, coe_nnNorm] using
        B.le_opNorm₂ (u ω) (v ω))

/-- `MemLpGeTwo` is closed under real scalar multiplication of random variables. -/
theorem MemLpGeTwo.mul {u v : Ω → ℝ} (hu : MemLpGeTwo P u) (hv : MemLpGeTwo P v) :
    MemLpGeTwo P (fun ω ↦ u ω * v ω) :=
  hu.bilin (ContinuousLinearMap.mul ℝ ℝ) hv

/-- `MemLpGeTwo` is closed under pointwise scalar-vector multiplication of random variables. -/
theorem MemLpGeTwo.smul_rv [NormedSpace ℝ E] {c : Ω → ℝ} {v : Ω → E}
    (hc : MemLpGeTwo P c) (hv : MemLpGeTwo P v) : MemLpGeTwo P (fun ω ↦ c ω • v ω) :=
  hc.bilin (ContinuousLinearMap.lsmul ℝ ℝ) hv

/-- `MemLpGeTwo` is closed under pairing in product spaces. -/
theorem MemLpGeTwo.prod {u : Ω → E₁} {v : Ω → E₂} (hu : MemLpGeTwo P u)
    (hv : MemLpGeTwo P v) : MemLpGeTwo P (fun ω ↦ (u ω, v ω)) := by
  intro p hp
  have hnorm : MemLp (fun ω ↦ ‖u ω‖ + ‖v ω‖) (ENNReal.ofReal p) P :=
    (hu.memLp p hp).norm.add (hv.memLp p hp).norm
  refine hnorm.of_le (hu.aestronglyMeasurable.prodMk hv.aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Prod.norm_def, Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)

/-- First coordinate projection preserves `MemLpGeTwo`. -/
theorem MemLpGeTwo.fst {w : Ω → E₁ × E₂} (hw : MemLpGeTwo P w) :
    MemLpGeTwo P (fun ω ↦ (w ω).1) :=
  hw.of_norm_le (continuous_fst.comp_aestronglyMeasurable hw.aestronglyMeasurable) fun _ ↦
    le_max_left _ _

/-- Second coordinate projection preserves `MemLpGeTwo`. -/
theorem MemLpGeTwo.snd {w : Ω → E₁ × E₂} (hw : MemLpGeTwo P w) :
    MemLpGeTwo P (fun ω ↦ (w ω).2) :=
  hw.of_norm_le (continuous_snd.comp_aestronglyMeasurable hw.aestronglyMeasurable) fun _ ↦
    le_max_right _ _

/-- Coordinate evaluation of a `EuclideanSpace ℝ (Fin d)`-valued variable preserves `MemLpGeTwo`.
-/
theorem MemLpGeTwo.eval {d : ℕ} {u : Ω → EuclideanSpace ℝ (Fin d)} (hu : MemLpGeTwo P u)
    (i : Fin d) : MemLpGeTwo P (fun ω ↦ u ω i) :=
  hu.of_norm_le
    ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp_aestronglyMeasurable
      hu.aestronglyMeasurable)
    fun ω ↦ PiLp.norm_apply_le (u ω) i

section MatrixHelpers

open scoped Matrix.Norms.L2Operator

private noncomputable def matrixEntryCLM (m n : ℕ) (i : Fin m) (j : Fin n) :
    Matrix (Fin m) (Fin n) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    fun M ↦ by
      change ‖M i j‖ ≤ 1 * ‖M‖
      rw [one_mul]
      exact Matrix.norm_apply_le_l2_opNorm M i j

private noncomputable def matrixMulVecCLM (m n : ℕ) :
    Matrix (Fin m) (Fin n) ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearMap.mkContinuous₂
    { toFun := fun A ↦ Matrix.toEuclideanLin A
      map_add' := fun A B ↦ map_add Matrix.toEuclideanLin A B
      map_smul' := fun c A ↦ map_smul Matrix.toEuclideanLin c A }
    1
    fun A x ↦ by
      change ‖(EuclideanSpace.equiv (Fin m) ℝ).symm (A *ᵥ x)‖ ≤ 1 * ‖A‖ * ‖x‖
      rw [one_mul]
      exact Matrix.l2_opNorm_mulVec A x

private lemma opNorm_matrixMulVecCLM_le_one (m n : ℕ) : ‖matrixMulVecCLM m n‖ ≤ 1 :=
  LinearMap.mkContinuous₂_norm_le _ zero_le_one _

private noncomputable def matrixMulCLM (m n k : ℕ) :
    Matrix (Fin m) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin k) ℝ →L[ℝ]
      Matrix (Fin m) (Fin k) ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun A ↦
        { toFun := fun B ↦ A * B
          map_add' := fun B C ↦ Matrix.mul_add A B C
          map_smul' := fun c B ↦ Matrix.mul_smul A c B }
      map_add' := fun A B ↦ by ext i j; simp [Matrix.add_mul]
      map_smul' := fun c A ↦ by ext i j; simp [Matrix.smul_mul] }
    1
    fun A B ↦ by
      change ‖A * B‖ ≤ 1 * ‖A‖ * ‖B‖
      rw [one_mul]
      exact Matrix.l2_opNorm_mul A B

private lemma opNorm_matrixMulCLM_le_one (m n k : ℕ) : ‖matrixMulCLM m n k‖ ≤ 1 :=
  LinearMap.mkContinuous₂_norm_le _ zero_le_one _

/-- Entry evaluation of a `Matrix (Fin m) (Fin n) ℝ`-valued random variable (equipped with
`Matrix.Norms.L2Operator`) preserves `MemLpGeTwo`. -/
theorem MemLpGeTwo.matrixEntry {m n : ℕ} {u : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hu : MemLpGeTwo P u) (i : Fin m) (j : Fin n) : MemLpGeTwo P (fun ω ↦ u ω i j) :=
  hu.of_norm_le
    ((matrixEntryCLM m n i j).continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable)
    fun ω ↦ Matrix.norm_apply_le_l2_opNorm (u ω) i j

/-- Matrix-vector multiplication preserves `MemLpGeTwo` under `Matrix.Norms.L2Operator`. -/
theorem MemLpGeTwo.matrixMulVec {m n : ℕ} {A : Ω → Matrix (Fin m) (Fin n) ℝ}
    {x : Ω → EuclideanSpace ℝ (Fin n)} (hA : MemLpGeTwo P A) (hx : MemLpGeTwo P x) :
    MemLpGeTwo P (fun ω ↦ WithLp.toLp 2 (A ω *ᵥ (x ω).ofLp)) :=
  hA.bilin (matrixMulVecCLM m n) hx

/-- Matrix multiplication preserves `MemLpGeTwo` under `Matrix.Norms.L2Operator`. -/
theorem MemLpGeTwo.matrixMul {m n k : ℕ} {A : Ω → Matrix (Fin m) (Fin n) ℝ}
    {B : Ω → Matrix (Fin n) (Fin k) ℝ} (hA : MemLpGeTwo P A) (hB : MemLpGeTwo P B) :
    MemLpGeTwo P (fun ω ↦ A ω * B ω) :=
  hA.bilin (matrixMulCLM m n k) hB

end MatrixHelpers

end MemLpGeTwo

/-! ### Random variable $L^p$ norms (`rvLpNorm`) -/

section RvLpNorm

variable {Ω E E₁ E₂ : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The $L^p$ norm $\|u\|_p = (\mathbb{E}[\|u\|^p])^{1/p}$ of a random variable `u : Ω → E`. -/
@[expose] noncomputable def rvLpNorm [NormedAddCommGroup E] (P : Measure Ω) (p : ℝ) (u : Ω → E) :
    ℝ :=
  (∫ ω, ‖u ω‖ ^ p ∂P) ^ (1 / p)

/-- Definitional expansion of `rvLpNorm`. -/
theorem rvLpNorm_def [NormedAddCommGroup E] (P : Measure Ω) (p : ℝ) (u : Ω → E) :
    rvLpNorm P p u = (∫ ω, ‖u ω‖ ^ p ∂P) ^ (1 / p) :=
  rfl

/-- `rvLpNorm` is always nonnegative. -/
@[simp]
theorem rvLpNorm_nonneg [NormedAddCommGroup E] (P : Measure Ω) (p : ℝ) (u : Ω → E) :
    0 ≤ rvLpNorm P p u :=
  Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p) _

variable [NormedAddCommGroup E] [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]

/-- For `p > 0` and an a.e. strongly measurable random variable `u`, `rvLpNorm P p u` agrees with
the real-valued Mathlib `eLpNorm`. -/
theorem rvLpNorm_eq_toReal_eLpNorm {p : ℝ} (hp : 0 < p) {u : Ω → E}
    (hu : AEStronglyMeasurable u P) :
    rvLpNorm P p u = (eLpNorm u (ENNReal.ofReal p) P).toReal := by
  rw [rvLpNorm_def, toReal_eLpNorm,
    lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top hu,
    ENNReal.toReal_ofReal hp.le, one_div]

/-- On a probability space, `rvLpNorm` of a constant random variable for `p > 0` equals the norm
of the constant. -/
@[simp]
theorem rvLpNorm_const [IsProbabilityMeasure P] {p : ℝ} (hp : 0 < p) (c : E) :
    rvLpNorm P p (fun _ : Ω ↦ c) = ‖c‖ := by
  rw [rvLpNorm_def, integral_const, probReal_univ, one_smul,
    ← Real.rpow_mul (norm_nonneg c), mul_one_div_cancel hp.ne', Real.rpow_one]

/-- For `p > 0`, `rvLpNorm` of the zero function vanishes. -/
@[simp]
theorem rvLpNorm_zero {p : ℝ} (hp : 0 < p) : rvLpNorm P p (0 : Ω → E) = 0 := by
  simp [rvLpNorm_def, hp.ne']

/-- For `p > 0`, `rvLpNorm` of `fun _ ↦ 0` vanishes. -/
@[simp]
theorem rvLpNorm_fun_zero {p : ℝ} (hp : 0 < p) :
    rvLpNorm P p (fun _ : Ω ↦ (0 : E)) = 0 :=
  rvLpNorm_zero hp

/-- `rvLpNorm` is invariant under negation. -/
@[simp]
theorem rvLpNorm_neg (P : Measure Ω) (p : ℝ) (u : Ω → E) :
    rvLpNorm P p (-u) = rvLpNorm P p u := by
  simp [rvLpNorm_def]

/-- `rvLpNorm` of `fun ω ↦ ‖u ω‖` equals `rvLpNorm P p u`. -/
@[simp]
theorem rvLpNorm_norm (P : Measure Ω) (p : ℝ) (u : Ω → E) :
    rvLpNorm P p (fun ω ↦ ‖u ω‖) = rvLpNorm P p u := by
  simp [rvLpNorm_def]

/-- Positive homogeneity of `rvLpNorm` for `p > 0`. -/
theorem rvLpNorm_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    {p : ℝ} (hp : 0 < p) (c : 𝕜) (u : Ω → E) :
    rvLpNorm P p (fun ω ↦ c • u ω) = ‖c‖ * rvLpNorm P p u := by
  by_cases hc : c = 0
  · subst hc; simp [rvLpNorm_def, hp.ne']
  rw [rvLpNorm_def, show (fun ω ↦ ‖c • u ω‖ ^ p) = fun ω ↦ ‖c‖ ^ p * ‖u ω‖ ^ p by
    ext ω; rw [norm_smul, Real.mul_rpow (norm_nonneg c) (norm_nonneg (u ω))],
    integral_const_mul,
    Real.mul_rpow (Real.rpow_nonneg (norm_nonneg c) p)
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p),
    ← Real.rpow_mul (norm_nonneg c), mul_one_div_cancel hp.ne', Real.rpow_one, rvLpNorm_def]

/-- Minkowski triangle inequality for `rvLpNorm` at exponent `p ≥ 1`. -/
theorem rvLpNorm_add_le {p : ℝ} (hp : 1 ≤ p) {u v : Ω → E}
    (hu : MemLp u (ENNReal.ofReal p) P) (hv : MemLp v (ENNReal.ofReal p) P) :
    rvLpNorm P p (fun ω ↦ u ω + v ω) ≤ rvLpNorm P p u + rvLpNorm P p v := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have h1p : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hp
  change rvLpNorm P p (u + v) ≤ rvLpNorm P p u + rvLpNorm P p v
  rw [rvLpNorm_eq_toReal_eLpNorm hp0 (hu.aestronglyMeasurable.add hv.aestronglyMeasurable),
    rvLpNorm_eq_toReal_eLpNorm hp0 hu.aestronglyMeasurable,
    rvLpNorm_eq_toReal_eLpNorm hp0 hv.aestronglyMeasurable,
    toReal_eLpNorm, toReal_eLpNorm, toReal_eLpNorm]
  exact lpNorm_add_le hu h1p

/-- Subtraction triangle inequality for `rvLpNorm` at exponent `p ≥ 1`. -/
theorem rvLpNorm_sub_le {p : ℝ} (hp : 1 ≤ p) {u v : Ω → E}
    (hu : MemLp u (ENNReal.ofReal p) P) (hv : MemLp v (ENNReal.ofReal p) P) :
    rvLpNorm P p (fun ω ↦ u ω - v ω) ≤ rvLpNorm P p u + rvLpNorm P p v := by
  rw [show (fun ω ↦ u ω - v ω) = fun ω ↦ u ω + (-v) ω from funext fun ω ↦ sub_eq_add_neg _ _]
  simpa only [← rvLpNorm_neg P p v] using rvLpNorm_add_le hp hu hv.neg

/-- Finite-sum triangle inequality for `rvLpNorm` at exponent `p ≥ 1`. -/
theorem rvLpNorm_sum_le {ι : Type*} (s : Finset ι) {p : ℝ} (hp : 1 ≤ p) {u : ι → Ω → E}
    (hu : ∀ i ∈ s, MemLp (u i) (ENNReal.ofReal p) P) :
    rvLpNorm P p (fun ω ↦ ∑ i ∈ s, u i ω) ≤ ∑ i ∈ s, rvLpNorm P p (u i) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have h1p : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hp
  have hsum : AEStronglyMeasurable (fun ω ↦ ∑ i ∈ s, u i ω) P :=
    (memLp_finsetSum s hu).aestronglyMeasurable
  rw [rvLpNorm_eq_toReal_eLpNorm hp0 hsum, toReal_eLpNorm]
  have hrw : ∀ i ∈ s, rvLpNorm P p (u i) = lpNorm (u i) (ENNReal.ofReal p) P := fun i hi ↦ by
    rw [rvLpNorm_eq_toReal_eLpNorm hp0 (hu i hi).aestronglyMeasurable, toReal_eLpNorm]
  rw [Finset.sum_congr rfl hrw]
  simpa only [← Finset.sum_fn] using lpNorm_sum_le hu h1p

/-- `rvLpNorm` is invariant under almost-everywhere equality. -/
theorem rvLpNorm_congr_ae {p : ℝ} {u v : Ω → E} (h : u =ᵐ[P] v) :
    rvLpNorm P p u = rvLpNorm P p v := by
  rw [rvLpNorm_def, rvLpNorm_def]
  congr 1
  exact integral_congr_ae (h.mono fun _ hω ↦ by dsimp only; rw [hω])

/-- Pulling back along a measure-preserving map preserves `rvLpNorm`. -/
theorem rvLpNorm_comp_measurePreserving {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {f : Ω → Ω'} {p : ℝ} {u : Ω' → E} (hu : AEStronglyMeasurable u P')
    (hf : MeasurePreserving f P P') :
    rvLpNorm P p (u ∘ f) = rvLpNorm P' p u := by
  rw [rvLpNorm_def, rvLpNorm_def]
  have hint : AEStronglyMeasurable (fun x ↦ ‖u x‖ ^ p) P' :=
    (hu.norm.aemeasurable.pow_const p).aestronglyMeasurable
  rw [← hf.map_eq, integral_map hf.aemeasurable (hf.map_eq.symm ▸ hint)]
  rfl

/-- Lyapunov monotonicity of `rvLpNorm` on a probability space for `0 < p ≤ q`. -/
theorem rvLpNorm_le_of_le [IsProbabilityMeasure P] {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    {u : Ω → E} (hu : MemLp u (ENNReal.ofReal q) P) : rvLpNorm P p u ≤ rvLpNorm P q u :=
  rpow_integral_norm_rpow_le_of_le hp hpq hu

/-- On a finite measure space, `rvLpNorm P p u = 0` for `p > 0` iff `u =ᵐ[P] 0` (when
`u ∈ L^p(P)`). -/
theorem rvLpNorm_eq_zero_iff {p : ℝ} (hp : 0 < p) {u : Ω → E}
    (hu : MemLp u (ENNReal.ofReal p) P) : rvLpNorm P p u = 0 ↔ u =ᵐ[P] 0 := by
  rw [rvLpNorm_eq_toReal_eLpNorm hp hu.aestronglyMeasurable, toReal_eLpNorm]
  exact lpNorm_eq_zero hu (ENNReal.ofReal_pos.mpr hp).ne'

end RvLpNorm

/-! ### Properties 1–3: Generalized Hölder, Norm Ordering, and Monotonicity -/

section PropertiesOneToThree

variable {Ω E E₁ E₂ E₃ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [NormedAddCommGroup E] [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
  [NormedAddCommGroup E₃]

/-- **Property 3 (Monotonicity of $L^p$ membership)**: if `u` is a.e. strongly measurable,
`v ∈ L^p(P)`, and `‖u ω‖ ≤ ‖v ω‖` almost everywhere, then `u ∈ L^p(P)`. -/
theorem memLp_of_ae_norm_le {p : ℝ≥0∞} {u : Ω → E₁} {v : Ω → E₂}
    (hu : AEStronglyMeasurable u P) (hv : MemLp v p P) (h : ∀ᵐ ω ∂P, ‖u ω‖ ≤ ‖v ω‖) :
    MemLp u p P :=
  hv.of_le hu h

/-- **Property 3 (Monotonicity of the $p$-norm, a.e. form)**: for `p > 0`, if `u` is a.e.
strongly measurable, `v ∈ L^p(P)`, and `‖u ω‖ ≤ ‖v ω‖` almost everywhere, then
`rvLpNorm P p u ≤ rvLpNorm P p v`. -/
theorem rvLpNorm_le_of_ae_norm_le {p : ℝ} (hp : 0 < p) {u : Ω → E₁} {v : Ω → E₂}
    (hu : AEStronglyMeasurable u P) (hv : MemLp v (ENNReal.ofReal p) P)
    (h : ∀ᵐ ω ∂P, ‖u ω‖ ≤ ‖v ω‖) : rvLpNorm P p u ≤ rvLpNorm P p v := by
  rw [rvLpNorm_eq_toReal_eLpNorm hp hu, rvLpNorm_eq_toReal_eLpNorm hp hv.aestronglyMeasurable]
  exact ENNReal.toReal_mono hv.eLpNorm_ne_top (eLpNorm_mono_ae hu h)

/-- **Property 3 (Monotonicity of the $p$-norm, pointwise form)**: for `p > 0`, if `u` is a.e.
strongly measurable, `v ∈ L^p(P)`, and `‖u ω‖ ≤ ‖v ω‖` for all `ω`, then
`rvLpNorm P p u ≤ rvLpNorm P p v`. -/
theorem rvLpNorm_le_of_norm_le {p : ℝ} (hp : 0 < p) {u : Ω → E₁} {v : Ω → E₂}
    (hu : AEStronglyMeasurable u P) (hv : MemLp v (ENNReal.ofReal p) P)
    (h : ∀ ω, ‖u ω‖ ≤ ‖v ω‖) : rvLpNorm P p u ≤ rvLpNorm P p v :=
  rvLpNorm_le_of_ae_norm_le hp hu hv (Eventually.of_forall h)

/-- Product-tuple $L^p$ bound: for `p ≥ 1` and `u, v ∈ L^p(P)`,
`rvLpNorm P p (fun ω ↦ (u ω, v ω)) ≤ rvLpNorm P p u + rvLpNorm P p v`. -/
theorem rvLpNorm_prod_le_add {p : ℝ} (hp : 1 ≤ p) {u : Ω → E₁} {v : Ω → E₂}
    (hu : MemLp u (ENNReal.ofReal p) P) (hv : MemLp v (ENNReal.ofReal p) P) :
    rvLpNorm P p (fun ω ↦ (u ω, v ω)) ≤ rvLpNorm P p u + rvLpNorm P p v := by
  have hnorm : MemLp (fun ω ↦ ‖u ω‖ + ‖v ω‖) (ENNReal.ofReal p) P := hu.norm.add hv.norm
  have hle := rvLpNorm_le_of_norm_le (zero_lt_one.trans_le hp)
    (hu.aestronglyMeasurable.prodMk hv.aestronglyMeasurable) hnorm fun ω ↦ by
      rw [Prod.norm_def, Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)
  have hadd := rvLpNorm_add_le hp hu.norm hv.norm
  simpa only [rvLpNorm_norm] using hle.trans hadd

/-- First projection bound for product-valued random variables. -/
theorem rvLpNorm_fst_le_prod {p : ℝ} (hp : 0 < p) {w : Ω → E₁ × E₂}
    (hw : MemLp w (ENNReal.ofReal p) P) :
    rvLpNorm P p (fun ω ↦ (w ω).1) ≤ rvLpNorm P p w :=
  rvLpNorm_le_of_norm_le hp (continuous_fst.comp_aestronglyMeasurable hw.aestronglyMeasurable) hw
    fun _ ↦ le_max_left _ _

/-- Second projection bound for product-valued random variables. -/
theorem rvLpNorm_snd_le_prod {p : ℝ} (hp : 0 < p) {w : Ω → E₁ × E₂}
    (hw : MemLp w (ENNReal.ofReal p) P) :
    rvLpNorm P p (fun ω ↦ (w ω).2) ≤ rvLpNorm P p w :=
  rvLpNorm_le_of_norm_le hp (continuous_snd.comp_aestronglyMeasurable hw.aestronglyMeasurable) hw
    fun _ ↦ le_max_right _ _

/-- Coordinatewise $L^p$ bound on `EuclideanSpace ℝ (Fin d)`. -/
theorem rvLpNorm_eval_le {d : ℕ} {p : ℝ} (hp : 0 < p) {u : Ω → EuclideanSpace ℝ (Fin d)}
    (hu : MemLp u (ENNReal.ofReal p) P) (i : Fin d) :
    rvLpNorm P p (fun ω ↦ u ω i) ≤ rvLpNorm P p u :=
  rvLpNorm_le_of_norm_le hp
    ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp_aestronglyMeasurable
      hu.aestronglyMeasurable)
    hu fun ω ↦ PiLp.norm_apply_le (u ω) i

section Holder

variable [NormedSpace ℝ E₁] [NormedSpace ℝ E₂] [NormedSpace ℝ E₃]

/-- `MeasureTheory.MemLp` closure under bounded real-bilinear maps and Hölder triples
`1 / p = 1 / q + 1 / r`. -/
theorem memLp_bilin_of_holder (B : E₁ →L[ℝ] E₂ →L[ℝ] E₃) {p q r : ℝ} (hp : 0 < p)
    (hq : 0 < q) (hr : 0 < r) (hpqr : 1 / p = 1 / q + 1 / r) {u : Ω → E₁} {v : Ω → E₂}
    (hu : MemLp u (ENNReal.ofReal q) P) (hv : MemLp v (ENNReal.ofReal r) P) :
    MemLp (fun ω ↦ B (u ω) (v ω)) (ENNReal.ofReal p) P := by
  have : ENNReal.HolderTriple (ENNReal.ofReal q) (ENNReal.ofReal r) (ENNReal.ofReal p) :=
    holderTriple_ofReal hp hq hr hpqr
  exact hu.of_bilin (fun x y ↦ B x y) ‖B‖₊ hv B.continuous₂ (Eventually.of_forall fun ω ↦ by
    simpa only [← NNReal.coe_le_coe, NNReal.coe_mul, coe_nnNorm] using B.le_opNorm₂ (u ω) (v ω))

/-- **Property 1 (Generalized Hölder's inequality)**: for any bounded bilinear map `B`, positive
exponents `1 / p = 1 / q + 1 / r`, `u ∈ L^q(P)`, and `v ∈ L^r(P)`,
`rvLpNorm P p (fun ω ↦ B (u ω) (v ω)) ≤ ‖B‖ * rvLpNorm P q u * rvLpNorm P r v`. -/
theorem rvLpNorm_bilin_le_of_holder (B : E₁ →L[ℝ] E₂ →L[ℝ] E₃) {p q r : ℝ} (hp : 0 < p)
    (hq : 0 < q) (hr : 0 < r) (hpqr : 1 / p = 1 / q + 1 / r) {u : Ω → E₁} {v : Ω → E₂}
    (hu : MemLp u (ENNReal.ofReal q) P) (hv : MemLp v (ENNReal.ofReal r) P) :
    rvLpNorm P p (fun ω ↦ B (u ω) (v ω)) ≤ ‖B‖ * rvLpNorm P q u * rvLpNorm P r v := by
  have htriple : ENNReal.HolderTriple (ENNReal.ofReal q) (ENNReal.ofReal r) (ENNReal.ofReal p) :=
    holderTriple_ofReal hp hq hr hpqr
  have hmem := memLp_bilin_of_holder B hp hq hr hpqr hu hv
  have he := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (p := ENNReal.ofReal q)
    (q := ENNReal.ofReal r) (r := ENNReal.ofReal p) (fun x y ↦ B x y) ‖B‖₊ B.continuous₂
    hu.aestronglyMeasurable hv.aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ B.le_opNorm₂ (u ω) (v ω))
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hu.eLpNorm_ne_top) hv.eLpNorm_ne_top)
    he
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, coe_nnNorm] at hreal
  simpa only [rvLpNorm_eq_toReal_eLpNorm hp hmem.aestronglyMeasurable,
    rvLpNorm_eq_toReal_eLpNorm hq hu.aestronglyMeasurable,
    rvLpNorm_eq_toReal_eLpNorm hr hv.aestronglyMeasurable] using hreal

/-- **Property 1 (Symmetric generalized Hölder's inequality)**: for any bounded bilinear map `B`,
`p > 0`, `u ∈ L^{2p}(P)`, and `v ∈ L^{2p}(P)`,
`rvLpNorm P p (fun ω ↦ B (u ω) (v ω)) ≤ ‖B‖ * rvLpNorm P (2 * p) u * rvLpNorm P (2 * p) v`. -/
theorem rvLpNorm_bilin_le_two_mul (B : E₁ →L[ℝ] E₂ →L[ℝ] E₃) {p : ℝ} (hp : 0 < p)
    {u : Ω → E₁} {v : Ω → E₂} (hu : MemLp u (ENNReal.ofReal (2 * p)) P)
    (hv : MemLp v (ENNReal.ofReal (2 * p)) P) :
    rvLpNorm P p (fun ω ↦ B (u ω) (v ω)) ≤
      ‖B‖ * rvLpNorm P (2 * p) u * rvLpNorm P (2 * p) v :=
  rvLpNorm_bilin_le_of_holder B hp (by linarith) (by linarith) (by ring) hu hv

private lemma rvLpNorm_bilin_le_one_helper (B : E₁ →L[ℝ] E₂ →L[ℝ] E₃) (hB : ‖B‖ ≤ 1)
    {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hpqr : 1 / p = 1 / q + 1 / r)
    {u : Ω → E₁} {v : Ω → E₂} (hu : MemLp u (ENNReal.ofReal q) P)
    (hv : MemLp v (ENNReal.ofReal r) P) :
    rvLpNorm P p (fun ω ↦ B (u ω) (v ω)) ≤ rvLpNorm P q u * rvLpNorm P r v := by
  have h := rvLpNorm_bilin_le_of_holder B hp hq hr hpqr hu hv
  have h1 : ‖B‖ * rvLpNorm P q u ≤ 1 * rvLpNorm P q u :=
    mul_le_mul_of_nonneg_right hB (rvLpNorm_nonneg P q u)
  rw [one_mul] at h1
  exact h.trans (mul_le_mul_of_nonneg_right h1 (rvLpNorm_nonneg P r v))

/-- Generalized Hölder's inequality for scalar multiplication `u ω * v ω`. -/
theorem rvLpNorm_mul_le_of_holder {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hpqr : 1 / p = 1 / q + 1 / r) {u v : Ω → ℝ}
    (hu : MemLp u (ENNReal.ofReal q) P) (hv : MemLp v (ENNReal.ofReal r) P) :
    rvLpNorm P p (fun ω ↦ u ω * v ω) ≤ rvLpNorm P q u * rvLpNorm P r v :=
  rvLpNorm_bilin_le_one_helper (ContinuousLinearMap.mul ℝ ℝ)
    (ContinuousLinearMap.opNorm_mul_le ℝ ℝ) hp hq hr hpqr hu hv

/-- Symmetric generalized Hölder's inequality for scalar multiplication `u ω * v ω`. -/
theorem rvLpNorm_mul_le_two_mul {p : ℝ} (hp : 0 < p) {u v : Ω → ℝ}
    (hu : MemLp u (ENNReal.ofReal (2 * p)) P) (hv : MemLp v (ENNReal.ofReal (2 * p)) P) :
    rvLpNorm P p (fun ω ↦ u ω * v ω) ≤ rvLpNorm P (2 * p) u * rvLpNorm P (2 * p) v :=
  rvLpNorm_mul_le_of_holder hp (by linarith) (by linarith) (by ring) hu hv

/-- Generalized Hölder's inequality for scalar-vector multiplication `c ω • v ω`. -/
theorem rvLpNorm_smul_le_of_holder [NormedSpace ℝ E] {p q r : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < r) (hpqr : 1 / p = 1 / q + 1 / r) {c : Ω → ℝ} {v : Ω → E}
    (hc : MemLp c (ENNReal.ofReal q) P) (hv : MemLp v (ENNReal.ofReal r) P) :
    rvLpNorm P p (fun ω ↦ c ω • v ω) ≤ rvLpNorm P q c * rvLpNorm P r v :=
  rvLpNorm_bilin_le_one_helper (ContinuousLinearMap.lsmul ℝ ℝ)
    ContinuousLinearMap.opNorm_lsmul_le hp hq hr hpqr hc hv

/-- Symmetric generalized Hölder's inequality for scalar-vector multiplication `c ω • v ω`. -/
theorem rvLpNorm_smul_le_two_mul [NormedSpace ℝ E] {p : ℝ} (hp : 0 < p) {c : Ω → ℝ} {v : Ω → E}
    (hc : MemLp c (ENNReal.ofReal (2 * p)) P) (hv : MemLp v (ENNReal.ofReal (2 * p)) P) :
    rvLpNorm P p (fun ω ↦ c ω • v ω) ≤ rvLpNorm P (2 * p) c * rvLpNorm P (2 * p) v :=
  rvLpNorm_smul_le_of_holder hp (by linarith) (by linarith) (by ring) hc hv

section MatrixHolder

open scoped Matrix.Norms.L2Operator

/-- Entrywise $L^p$ bound on `Matrix (Fin m) (Fin n) ℝ` under `Matrix.Norms.L2Operator`. -/
theorem rvLpNorm_matrixEntry_le {m n : ℕ} {p : ℝ} (hp : 0 < p)
    {A : Ω → Matrix (Fin m) (Fin n) ℝ} (hA : MemLp A (ENNReal.ofReal p) P)
    (i : Fin m) (j : Fin n) :
    rvLpNorm P p (fun ω ↦ A ω i j) ≤ rvLpNorm P p A :=
  rvLpNorm_le_of_norm_le hp
    ((matrixEntryCLM m n i j).continuous.comp_aestronglyMeasurable hA.aestronglyMeasurable) hA
    fun ω ↦ Matrix.norm_apply_le_l2_opNorm (A ω) i j

/-- Generalized Hölder's inequality for `Matrix.mulVec` on `EuclideanSpace` under
`Matrix.Norms.L2Operator`. -/
theorem rvLpNorm_matrixMulVec_le_of_holder {m n : ℕ} {p q r : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < r) (hpqr : 1 / p = 1 / q + 1 / r) {A : Ω → Matrix (Fin m) (Fin n) ℝ}
    {x : Ω → EuclideanSpace ℝ (Fin n)} (hA : MemLp A (ENNReal.ofReal q) P)
    (hx : MemLp x (ENNReal.ofReal r) P) :
    rvLpNorm P p (fun ω ↦ WithLp.toLp 2 (A ω *ᵥ (x ω).ofLp)) ≤
      rvLpNorm P q A * rvLpNorm P r x :=
  rvLpNorm_bilin_le_one_helper (matrixMulVecCLM m n) (opNorm_matrixMulVecCLM_le_one m n)
    hp hq hr hpqr hA hx

/-- Symmetric generalized Hölder's inequality for `Matrix.mulVec` on `EuclideanSpace` under
`Matrix.Norms.L2Operator`. -/
theorem rvLpNorm_matrixMulVec_le_two_mul {m n : ℕ} {p : ℝ} (hp : 0 < p)
    {A : Ω → Matrix (Fin m) (Fin n) ℝ} {x : Ω → EuclideanSpace ℝ (Fin n)}
    (hA : MemLp A (ENNReal.ofReal (2 * p)) P) (hx : MemLp x (ENNReal.ofReal (2 * p)) P) :
    rvLpNorm P p (fun ω ↦ WithLp.toLp 2 (A ω *ᵥ (x ω).ofLp)) ≤
      rvLpNorm P (2 * p) A * rvLpNorm P (2 * p) x :=
  rvLpNorm_matrixMulVec_le_of_holder hp (by linarith) (by linarith) (by ring) hA hx

/-- Generalized Hölder's inequality for `Matrix.mul` under `Matrix.Norms.L2Operator`. -/
theorem rvLpNorm_matrixMul_le_of_holder {m n k : ℕ} {p q r : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < r) (hpqr : 1 / p = 1 / q + 1 / r) {A : Ω → Matrix (Fin m) (Fin n) ℝ}
    {B : Ω → Matrix (Fin n) (Fin k) ℝ} (hA : MemLp A (ENNReal.ofReal q) P)
    (hB : MemLp B (ENNReal.ofReal r) P) :
    rvLpNorm P p (fun ω ↦ A ω * B ω) ≤ rvLpNorm P q A * rvLpNorm P r B :=
  rvLpNorm_bilin_le_one_helper (matrixMulCLM m n k) (opNorm_matrixMulCLM_le_one m n k)
    hp hq hr hpqr hA hB

/-- Symmetric generalized Hölder's inequality for `Matrix.mul` under `Matrix.Norms.L2Operator`. -/
theorem rvLpNorm_matrixMul_le_two_mul {m n k : ℕ} {p : ℝ} (hp : 0 < p)
    {A : Ω → Matrix (Fin m) (Fin n) ℝ} {B : Ω → Matrix (Fin n) (Fin k) ℝ}
    (hA : MemLp A (ENNReal.ofReal (2 * p)) P) (hB : MemLp B (ENNReal.ofReal (2 * p)) P) :
    rvLpNorm P p (fun ω ↦ A ω * B ω) ≤ rvLpNorm P (2 * p) A * rvLpNorm P (2 * p) B :=
  rvLpNorm_matrixMul_le_of_holder hp (by linarith) (by linarith) (by ring) hA hB

end MatrixHolder

end Holder

section NormOrdering

/-- **Property 2 (First inequality)**: norm of the Bochner expectation is bounded by the
expectation of the norm. -/
theorem norm_integral_le_integral_norm [NormedSpace ℝ E] (u : Ω → E) :
    ‖∫ ω, u ω ∂P‖ ≤ ∫ ω, ‖u ω‖ ∂P :=
  MeasureTheory.norm_integral_le_integral_norm u

/-- **Property 2 (Second inequality)**: for `1 ≤ p` and `u ∈ L^p(P)` on a probability space,
$\mathbb{E}[\|u\|] \le \|u\|_p$. -/
theorem integral_norm_le_rvLpNorm [IsProbabilityMeasure P] {p : ℝ} (hp : 1 ≤ p) {u : Ω → E}
    (hu : MemLp u (ENNReal.ofReal p) P) : ∫ ω, ‖u ω‖ ∂P ≤ rvLpNorm P p u := by
  have h1 : ∫ ω, ‖u ω‖ ∂P = rvLpNorm P 1 u := by
    rw [rvLpNorm_def, one_div, inv_one, Real.rpow_one]
    congr 1 with ω
    exact (Real.rpow_one ‖u ω‖).symm
  rw [h1]
  exact rvLpNorm_le_of_le zero_lt_one hp hu

/-- **Property 2 (Combined norm ordering)**: for `1 ≤ p` and `u ∈ L^p(P)` on a probability space,
$\|\mathbb{E}[u]\| \le \|u\|_p$. -/
theorem norm_integral_le_rvLpNorm [NormedSpace ℝ E] [IsProbabilityMeasure P] {p : ℝ}
    (hp : 1 ≤ p) {u : Ω → E} (hu : MemLp u (ENNReal.ofReal p) P) :
    ‖∫ ω, u ω ∂P‖ ≤ rvLpNorm P p u :=
  (norm_integral_le_integral_norm u).trans (integral_norm_le_rvLpNorm hp hu)

end NormOrdering

end PropertiesOneToThree

/-! ### Property 4: Marcinkiewicz–Zygmund Inequality and Witness -/

section MarcinkiewiczZygmund

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Property 4 (Marcinkiewicz–Zygmund inequality, real case)**: for `p ≥ 2`, `J > 0`, and
mutually independent zero-mean real random variables `(u j)_{j : Fin J}` in `L^{\ge 2}(P)` with
`rvLpNorm P p (u j) ≤ C`,
`rvLpNorm P p (fun ω ↦ (J : ℝ)⁻¹ * ∑ j : Fin J, u j ω) ≤ √(p - 1) * (J : ℝ) ^ (-(1 / 2 : ℝ)) * C`.
-/
theorem rvLpNorm_sampleMean_le_of_iIndepFun_mean_zero_real [IsProbabilityMeasure P]
    {J : ℕ} (hJ : 0 < J) {u : Fin J → Ω → ℝ} {p C : ℝ} (hp : 2 ≤ p)
    (hu : ∀ j, MemLpGeTwo P (u j)) (hindep : iIndepFun u P)
    (hmean : ∀ j, ∫ ω, u j ω ∂P = 0) (hbound : ∀ j, rvLpNorm P p (u j) ≤ C) :
    rvLpNorm P p (fun ω ↦ (J : ℝ)⁻¹ * ∑ j : Fin J, u j ω) ≤
      √(p - 1) * (J : ℝ) ^ (-(1 / 2 : ℝ)) * C := by
  have hp0 : 0 < p := by linarith
  have hJpos : (0 : ℝ) < J := Nat.cast_pos.mpr hJ
  have hC : 0 ≤ C := (rvLpNorm_nonneg P p (u ⟨0, hJ⟩)).trans (hbound ⟨0, hJ⟩)
  have hu_Lp : ∀ j, MemLp (u j) (ENNReal.ofReal p) P := fun j ↦ (hu j).memLp p hp
  have hrio := rpow_integral_abs_sum_le_of_iIndepFun_mean_zero hp hu_Lp hindep hmean
  have hsum_le : ∑ j : Fin J, (∫ ω, |u j ω| ^ p ∂P) ^ (2 / p) ≤ (J : ℝ) * C ^ 2 := by
    have hterm : ∀ j : Fin J, (∫ ω, |u j ω| ^ p ∂P) ^ (2 / p) ≤ C ^ 2 := fun j ↦ by
      have hnn : 0 ≤ ∫ ω, |u j ω| ^ p ∂P :=
        integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p
      rw [show (2 : ℝ) / p = (1 / p) * 2 by ring, Real.rpow_mul hnn, Real.rpow_two]
      exact pow_le_pow_left₀ (Real.rpow_nonneg hnn _)
        (by simpa only [rvLpNorm_def, Real.norm_eq_abs] using hbound j) 2
    simpa using Finset.sum_le_sum fun (j : Fin J) (_ : j ∈ Finset.univ) ↦ hterm j
  have hsum_rpow : (∑ j : Fin J, (∫ ω, |u j ω| ^ p ∂P) ^ (2 / p)) ^ (1 / 2 : ℝ) ≤
      (J : ℝ) ^ (1 / 2 : ℝ) * C := by
    have hnn : 0 ≤ ∑ j : Fin J, (∫ ω, |u j ω| ^ p ∂P) ^ (2 / p) :=
      Finset.sum_nonneg fun _ _ ↦
        Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p) _
    calc (∑ j : Fin J, (∫ ω, |u j ω| ^ p ∂P) ^ (2 / p)) ^ (1 / 2 : ℝ)
        ≤ ((J : ℝ) * C ^ 2) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow hnn hsum_le (by positivity)
      _ = (J : ℝ) ^ (1 / 2 : ℝ) * C := by
          rw [Real.mul_rpow hJpos.le (sq_nonneg C), ← Real.rpow_natCast,
            ← Real.rpow_mul hC]
          norm_num [hC]
  have hJpow : (J : ℝ)⁻¹ * (J : ℝ) ^ (1 / 2 : ℝ) = (J : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hJpos]
    norm_num
  have hmean_norm : rvLpNorm P p (fun ω ↦ (J : ℝ)⁻¹ * ∑ j : Fin J, u j ω) =
      (J : ℝ)⁻¹ * (∫ ω, |∑ j : Fin J, u j ω| ^ p ∂P) ^ (1 / p) := by
    have hs := rvLpNorm_smul (P := P) hp0 (J : ℝ)⁻¹ (fun ω ↦ ∑ j : Fin J, u j ω)
    simpa only [smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hJpos), rvLpNorm_def]
      using hs
  rw [hmean_norm]
  calc (J : ℝ)⁻¹ * (∫ ω, |∑ j : Fin J, u j ω| ^ p ∂P) ^ (1 / p)
      ≤ (J : ℝ)⁻¹ * (√(p - 1) * (∑ j : Fin J, (∫ ω, |u j ω| ^ p ∂P) ^ (2 / p)) ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hrio (inv_nonneg.mpr hJpos.le)
    _ ≤ (J : ℝ)⁻¹ * (√(p - 1) * ((J : ℝ) ^ (1 / 2 : ℝ) * C)) := by gcongr
    _ = √(p - 1) * (J : ℝ) ^ (-(1 / 2 : ℝ)) * C := by rw [← hJpow]; ring

private lemma euclideanSpace_norm_le_sum_abs {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ≤ ∑ i : Fin d, |x i| := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, ?_⟩
  simpa only [Real.norm_eq_abs, sq_abs] using
    Finset.sum_sq_le_sq_sum_of_nonneg fun (i : Fin d) _ ↦ abs_nonneg (x i)

/-- **Property 4 (Marcinkiewicz–Zygmund inequality on `EuclideanSpace ℝ (Fin d)`)**: for `p ≥ 2`,
`J > 0`, and mutually independent zero-mean vectors `(u j)_{j : Fin J}` in `L^{\ge 2}(P)` with
`rvLpNorm P p (u j) ≤ C`,
`rvLpNorm P p (fun ω ↦ (J : ℝ)⁻¹ • ∑ j : Fin J, u j ω) ≤
  (max (d : ℝ) 1) * √(p - 1) * (J : ℝ) ^ (-(1 / 2 : ℝ)) * C`. -/
theorem rvLpNorm_sampleMean_le_of_iIndepFun_mean_zero_euc [IsProbabilityMeasure P]
    {d J : ℕ} (hJ : 0 < J) {u : Fin J → Ω → EuclideanSpace ℝ (Fin d)} {p C : ℝ} (hp : 2 ≤ p)
    (hu : ∀ j, MemLpGeTwo P (u j)) (hindep : iIndepFun u P)
    (hmean : ∀ j, ∫ ω, u j ω ∂P = 0) (hbound : ∀ j, rvLpNorm P p (u j) ≤ C) :
    rvLpNorm P p (fun ω ↦ (J : ℝ)⁻¹ • ∑ j : Fin J, u j ω) ≤
      max (d : ℝ) 1 * √(p - 1) * (J : ℝ) ^ (-(1 / 2 : ℝ)) * C := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have hC : 0 ≤ C := (rvLpNorm_nonneg P p (u ⟨0, hJ⟩)).trans (hbound ⟨0, hJ⟩)
  have hJpow_nn : 0 ≤ (J : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg J) _
  let S : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ (J : ℝ)⁻¹ • ∑ j : Fin J, u j ω
  have hS_Lp : MemLp S (ENNReal.ofReal p) P :=
    ((MemLpGeTwo.sum Finset.univ fun j _ ↦ hu j).smul (J : ℝ)⁻¹).memLp p hp
  have hcoord_Lp : ∀ i : Fin d, MemLp (fun ω ↦ S ω i) (ENNReal.ofReal p) P := fun i ↦
    ((MemLpGeTwo.sum Finset.univ fun j _ ↦ hu j).smul (J : ℝ)⁻¹).eval i |>.memLp p hp
  have hsum_Lp : MemLp (fun ω ↦ ∑ i : Fin d, ‖S ω i‖) (ENNReal.ofReal p) P :=
    memLp_finsetSum Finset.univ fun i _ ↦ (hcoord_Lp i).norm
  have hpt : rvLpNorm P p S ≤ ∑ i : Fin d, rvLpNorm P p (fun ω ↦ S ω i) := by
    have h1 := rvLpNorm_le_of_norm_le hp0 hS_Lp.aestronglyMeasurable hsum_Lp fun ω ↦ by
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
      simpa only [Real.norm_eq_abs] using euclideanSpace_norm_le_sum_abs (S ω)
    have h2 := rvLpNorm_sum_le (Finset.univ : Finset (Fin d)) hp1 fun i _ ↦ (hcoord_Lp i).norm
    simpa only [rvLpNorm_norm] using h1.trans h2
  have hcoord_bound : ∀ i : Fin d,
      rvLpNorm P p (fun ω ↦ S ω i) ≤ √(p - 1) * (J : ℝ) ^ (-(1 / 2 : ℝ)) * C := by
    intro i
    have hS_coord : (fun ω ↦ S ω i) = fun ω ↦ (J : ℝ)⁻¹ * ∑ j : Fin J, u j ω i := by
      ext ω; simp [S, Finset.sum_apply]
    rw [hS_coord]
    refine rvLpNorm_sampleMean_le_of_iIndepFun_mean_zero_real hJ hp
      (fun j ↦ (hu j).eval i)
      (hindep.comp (fun _ x ↦ x i) fun _ ↦ (PiLp.continuous_apply 2 _ i).measurable)
      (fun j ↦ ?_)
      (fun j ↦ (rvLpNorm_eval_le hp0 ((hu j).memLp p hp) i).trans (hbound j))
    have hproj := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).integral_comp_comm
      (hu j).integrable
    simpa only [Function.comp_def, EuclideanSpace.coe_proj, hmean j, map_zero] using hproj
  calc rvLpNorm P p S
      ≤ ∑ _i : Fin d, (√(p - 1) * (J : ℝ) ^ (-(1 / 2 : ℝ)) * C) :=
        hpt.trans (Finset.sum_le_sum fun i _ ↦ hcoord_bound i)
    _ = (d : ℝ) * (√(p - 1) * (J : ℝ) ^ (-(1 / 2 : ℝ)) * C) := by simp
    _ ≤ max (d : ℝ) 1 * √(p - 1) * (J : ℝ) ^ (-(1 / 2 : ℝ)) * C := by
        calc (d : ℝ) * (√(p - 1) * (J : ℝ) ^ (-(1 / 2 : ℝ)) * C)
            ≤ max (d : ℝ) 1 * (√(p - 1) * (J : ℝ) ^ (-(1 / 2 : ℝ)) * C) :=
              mul_le_mul_of_nonneg_right (le_max_left (d : ℝ) 1) (by positivity)
          _ = max (d : ℝ) 1 * √(p - 1) * (J : ℝ) ^ (-(1 / 2 : ℝ)) * C := by ring

section MatrixMZ

open scoped Matrix.Norms.L2Operator

/-- Entrywise $\ell^1$ upper bound for the `L2Operator` norm on `Matrix (Fin m) (Fin n) ℝ`:
$\|M\| \le \sum_{i,j} \|M_{ij}\|$. -/
theorem l2_opNorm_le_sum_norm_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    ‖M‖ ≤ ∑ i : Fin m, ∑ j : Fin n, ‖M i j‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun x ↦ ?_
  have h1 : ‖((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) M) x‖ ≤
      ∑ i : Fin m, |((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) M) x i| :=
    euclideanSpace_norm_le_sum_abs _
  have h2 : ∀ i : Fin m,
      |((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) M) x i| ≤
        (∑ j : Fin n, ‖M i j‖) * ‖x‖ := fun i ↦ by
    change |(M *ᵥ x.ofLp) i| ≤ (∑ j : Fin n, ‖M i j‖) * ‖x‖
    rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
    calc |∑ j : Fin n, M i j * x j|
        ≤ ∑ j : Fin n, |M i j * x j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin n, ‖M i j‖ * ‖x j‖ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [abs_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ ∑ j : Fin n, ‖M i j‖ * ‖x‖ :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x j) (norm_nonneg _)
  calc ‖((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) M) x‖
      ≤ ∑ i : Fin m, (∑ j : Fin n, ‖M i j‖) * ‖x‖ :=
        h1.trans (Finset.sum_le_sum fun i _ ↦ h2 i)
    _ = (∑ i : Fin m, ∑ j : Fin n, ‖M i j‖) * ‖x‖ := by rw [Finset.sum_mul]

/-- **Property 4 (Marcinkiewicz–Zygmund inequality on `Matrix (Fin m) (Fin n) ℝ`)**: for `p ≥ 2`,
`J > 0`, and mutually independent zero-mean matrices `(u j)_{j : Fin J}` in `L^{\ge 2}(P)` (under
`Matrix.Norms.L2Operator`) with `rvLpNorm P p (u j) ≤ C`,
`rvLpNorm P p (fun ω ↦ (J : ℝ)⁻¹ • ∑ j : Fin J, u j ω) ≤
  max ((m * n : ℕ) : ℝ) 1 * √(p - 1) * (J : ℝ) ^ (-(1 / 2 : ℝ)) * C`. -/
theorem rvLpNorm_sampleMean_le_of_iIndepFun_mean_zero_matrix [IsProbabilityMeasure P]
    {m n J : ℕ} (hJ : 0 < J) {u : Fin J → Ω → Matrix (Fin m) (Fin n) ℝ} {p C : ℝ} (hp : 2 ≤ p)
    (hu : ∀ j, MemLpGeTwo P (u j)) (hindep : iIndepFun u P)
    (hmean : ∀ j, ∫ ω, u j ω ∂P = 0) (hbound : ∀ j, rvLpNorm P p (u j) ≤ C) :
    rvLpNorm P p (fun ω ↦ (J : ℝ)⁻¹ • ∑ j : Fin J, u j ω) ≤
      max ((m * n : ℕ) : ℝ) 1 * √(p - 1) * (J : ℝ) ^ (-(1 / 2 : ℝ)) * C := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have hC : 0 ≤ C := (rvLpNorm_nonneg P p (u ⟨0, hJ⟩)).trans (hbound ⟨0, hJ⟩)
  have hJpow_nn : 0 ≤ (J : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg J) _
  let S : Ω → Matrix (Fin m) (Fin n) ℝ := fun ω ↦ (J : ℝ)⁻¹ • ∑ j : Fin J, u j ω
  have hS_Lp : MemLp S (ENNReal.ofReal p) P :=
    ((MemLpGeTwo.sum Finset.univ fun j _ ↦ hu j).smul (J : ℝ)⁻¹).memLp p hp
  have hentry_Lp : ∀ i j', MemLp (fun ω ↦ S ω i j') (ENNReal.ofReal p) P := fun i j' ↦
    ((MemLpGeTwo.sum Finset.univ fun j _ ↦ hu j).smul (J : ℝ)⁻¹).matrixEntry i j' |>.memLp p hp
  have hrow_Lp : ∀ i : Fin m, MemLp (fun ω ↦ ∑ j' : Fin n, ‖S ω i j'‖) (ENNReal.ofReal p) P :=
    fun i ↦ memLp_finsetSum Finset.univ fun j' _ ↦ (hentry_Lp i j').norm
  have htot_Lp : MemLp (fun ω ↦ ∑ i : Fin m, ∑ j' : Fin n, ‖S ω i j'‖)
      (ENNReal.ofReal p) P :=
    memLp_finsetSum Finset.univ fun i _ ↦ hrow_Lp i
  have hpt : rvLpNorm P p S ≤ ∑ i : Fin m, ∑ j' : Fin n, rvLpNorm P p (fun ω ↦ S ω i j') := by
    have h1 := rvLpNorm_le_of_norm_le hp0 hS_Lp.aestronglyMeasurable htot_Lp fun ω ↦ by
      calc ‖S ω‖ ≤ ∑ i : Fin m, ∑ j' : Fin n, ‖S ω i j'‖ := l2_opNorm_le_sum_norm_apply (S ω)
        _ = ‖∑ i : Fin m, ∑ j' : Fin n, ‖S ω i j'‖‖ :=
            (Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦
              Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).symm
    have h2 : rvLpNorm P p (fun ω ↦ ∑ i : Fin m, ∑ j' : Fin n, ‖S ω i j'‖) ≤
        ∑ i : Fin m, rvLpNorm P p (fun ω ↦ ∑ j' : Fin n, ‖S ω i j'‖) :=
      rvLpNorm_sum_le (Finset.univ : Finset (Fin m)) hp1 fun i _ ↦ hrow_Lp i
    have h3 : ∀ i : Fin m, rvLpNorm P p (fun ω ↦ ∑ j' : Fin n, ‖S ω i j'‖) ≤
        ∑ j' : Fin n, rvLpNorm P p (fun ω ↦ S ω i j') := fun i ↦ by
      have h := rvLpNorm_sum_le (Finset.univ : Finset (Fin n)) hp1
        fun j' _ ↦ (hentry_Lp i j').norm
      simpa only [rvLpNorm_norm] using h
    exact h1.trans (h2.trans (Finset.sum_le_sum fun i _ ↦ h3 i))
  have hentry_bound : ∀ (i : Fin m) (j' : Fin n),
      rvLpNorm P p (fun ω ↦ S ω i j') ≤ √(p - 1) * (J : ℝ) ^ (-(1 / 2 : ℝ)) * C := by
    intro i j'
    have hS_entry : (fun ω ↦ S ω i j') = fun ω ↦ (J : ℝ)⁻¹ * ∑ j : Fin J, u j ω i j' := by
      ext ω; simp [S, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    rw [hS_entry]
    refine rvLpNorm_sampleMean_le_of_iIndepFun_mean_zero_real hJ hp
      (fun j ↦ (hu j).matrixEntry i j')
      (hindep.comp (fun _ M ↦ M i j') fun _ ↦ (matrixEntryCLM m n i j').continuous.measurable)
      (fun j ↦ ?_)
      (fun j ↦ (rvLpNorm_matrixEntry_le hp0 ((hu j).memLp p hp) i j').trans (hbound j))
    have hproj := (matrixEntryCLM m n i j').integral_comp_comm (hu j).integrable
    change ∫ ω, (matrixEntryCLM m n i j') (u j ω) ∂P = 0
    simpa only [Function.comp_def, hmean j, map_zero] using hproj
  calc rvLpNorm P p S
      ≤ ∑ _i : Fin m, ∑ _j' : Fin n, (√(p - 1) * (J : ℝ) ^ (-(1 / 2 : ℝ)) * C) :=
        hpt.trans (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j' _ ↦ hentry_bound i j')
    _ = ((m * n : ℕ) : ℝ) * (√(p - 1) * (J : ℝ) ^ (-(1 / 2 : ℝ)) * C) := by
        simp [Nat.cast_mul]; ring
    _ ≤ max ((m * n : ℕ) : ℝ) 1 * √(p - 1) * (J : ℝ) ^ (-(1 / 2 : ℝ)) * C := by
        calc ((m * n : ℕ) : ℝ) * (√(p - 1) * (J : ℝ) ^ (-(1 / 2 : ℝ)) * C)
            ≤ max ((m * n : ℕ) : ℝ) 1 * (√(p - 1) * (J : ℝ) ^ (-(1 / 2 : ℝ)) * C) :=
              mul_le_mul_of_nonneg_right (le_max_left ((m * n : ℕ) : ℝ) 1) (by positivity)
          _ = max ((m * n : ℕ) : ℝ) 1 * √(p - 1) * (J : ℝ) ^ (-(1 / 2 : ℝ)) * C := by ring

end MatrixMZ

/-- Non-vacuity and sharpness witness for the Euclidean Marcinkiewicz–Zygmund inequality on
`EuclideanSpace ℝ (Fin 2)` under the symmetric Rademacher product measure on `Fin 2 → Bool`:
the two coordinatewise-active variables `u j ω = WithLp.toLp 2 (fun _ ↦ ±1)` satisfy every
hypothesis of `rvLpNorm_sampleMean_le_of_iIndepFun_mean_zero_euc` and achieve
positive sample-mean $L^2$ norm `1 = √(2 - 1) * (2 : ℝ) ^ (-(1 / 2 : ℝ)) * √2`. -/
theorem exists_sharp_rvLpNorm_sampleMean_euc :
    ∃ (P : Measure (Fin 2 → Bool)) (_ : IsProbabilityMeasure P)
      (u : Fin 2 → (Fin 2 → Bool) → EuclideanSpace ℝ (Fin 2)),
      (∀ j, MemLpGeTwo P (u j)) ∧ iIndepFun u P ∧ (∀ j, ∫ ω, u j ω ∂P = 0) ∧
      (∀ j, rvLpNorm P 2 (u j) = √2) ∧
      rvLpNorm P 2 (fun ω ↦ (2 : ℝ)⁻¹ • ∑ j : Fin 2, u j ω) = 1 ∧
      0 < rvLpNorm P 2 (fun ω ↦ (2 : ℝ)⁻¹ • ∑ j : Fin 2, u j ω) ∧
      rvLpNorm P 2 (fun ω ↦ (2 : ℝ)⁻¹ • ∑ j : Fin 2, u j ω) ≤
        max (2 : ℝ) 1 * √((2 : ℝ) - 1) * (2 : ℝ) ^ (-(1 / 2 : ℝ)) * √2 := by
  let pHalf : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  let μ0 : Measure Bool := bernoulliMeasure true false pHalf
  let P : Measure (Fin 2 → Bool) := Measure.pi (fun _ : Fin 2 ↦ μ0)
  let r : Bool → ℝ := fun b ↦ if b then 1 else -1
  let v : Bool → EuclideanSpace ℝ (Fin 2) := fun b ↦ WithLp.toLp 2 (fun _ : Fin 2 ↦ r b)
  let u : Fin 2 → (Fin 2 → Bool) → EuclideanSpace ℝ (Fin 2) := fun j ω ↦ v (ω j)
  have hu_meas : ∀ j : Fin 2, Measurable (u j) := fun j ↦
    (measurable_of_finite v).comp (measurable_pi_apply j)
  have hu_norm : ∀ (j : Fin 2) (ω : Fin 2 → Bool), ‖u j ω‖ = √2 := fun j ω ↦ by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have hsq : ∀ i : Fin 2, ‖u j ω i‖ ^ 2 = 1 := fun i ↦ by
      cases h : ω j <;> simp [u, v, r, h]
    simp_rw [hsq]
    norm_num
  have hu_Lp : ∀ j : Fin 2, MemLpGeTwo P (u j) := fun j p _ ↦
    MemLp.of_bound (hu_meas j).aestronglyMeasurable (√2)
      (Eventually.of_forall fun ω ↦ (hu_norm j ω).le)
  have hindep : iIndepFun u P :=
    iIndepFun_pi (μ := fun _ : Fin 2 ↦ μ0) (X := fun _ b ↦ v b)
      (fun _ ↦ (measurable_of_finite v).aemeasurable)
  have hmean : ∀ j : Fin 2, ∫ ω, u j ω ∂P = 0 := fun j ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin 2 ↦ μ0) j
    rw [show ∫ ω, u j ω ∂P = ∫ b, v b ∂μ0 by
      rw [← hmp.map_eq, integral_map (measurable_pi_apply j).aemeasurable
        (measurable_of_finite v).aestronglyMeasurable]]
    rw [integral_bernoulliMeasure]
    ext i
    simp [v, r, pHalf]
    norm_num
  have hnorm2 : ∀ j : Fin 2, rvLpNorm P 2 (u j) = √2 := fun j ↦ by
    rw [rvLpNorm_def, show (fun ω ↦ ‖u j ω‖ ^ (2 : ℝ)) = fun _ ↦ (2 : ℝ) by
      ext ω; rw [hu_norm j ω, Real.rpow_two, Real.sq_sqrt (by norm_num)],
      integral_const, probReal_univ, one_smul]
    rw [← Real.sqrt_eq_rpow]
  have hcross : ∫ ω, r (ω 0) * r (ω 1) ∂P = 0 := by
    have hind_r : iIndepFun (fun j ω ↦ r (ω j)) P :=
      hindep.comp (fun _ x ↦ x 0) fun _ ↦ (PiLp.continuous_apply 2 _ 0).measurable
    have hm_r : ∀ j : Fin 2, ∫ ω, r (ω j) ∂P = 0 := fun j ↦ by
      have hproj := (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).integral_comp_comm
        (hu_Lp j).integrable
      simpa only [Function.comp_def, EuclideanSpace.coe_proj, u, v, WithLp.ofLp_toLp,
        hmean j, map_zero] using hproj
    have h := (hind_r.indepFun (by decide : (0 : Fin 2) ≠ 1)).integral_fun_comp_mul_comp
      ((measurable_of_finite r).comp (measurable_pi_apply 0)).aemeasurable
      ((measurable_of_finite r).comp (measurable_pi_apply 1)).aemeasurable
      (f := id) (g := id) aestronglyMeasurable_id aestronglyMeasurable_id
    dsimp only [id_eq] at h
    rw [h, hm_r 0, hm_r 1, mul_zero]
  have hsample : rvLpNorm P 2 (fun ω ↦ (2 : ℝ)⁻¹ • ∑ j : Fin 2, u j ω) = 1 := by
    have hsq_mean : (fun ω ↦ ‖(2 : ℝ)⁻¹ • ∑ j : Fin 2, u j ω‖ ^ (2 : ℝ)) =
        fun ω ↦ 1 + r (ω 0) * r (ω 1) := by
      ext ω
      rw [Real.rpow_two, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      have hr0 : r (ω 0) ^ 2 = 1 := by cases h : ω 0 <;> simp [r]
      have hr1 : r (ω 1) ^ 2 = 1 := by cases h : ω 1 <;> simp [r]
      simp only [Fin.sum_univ_two, PiLp.add_apply, u, v]
      linarith [hr0, hr1]
    rw [rvLpNorm_def, hsq_mean,
      integral_add (integrable_const (1 : ℝ)) Integrable.of_finite,
      integral_const, probReal_univ, smul_eq_mul, mul_one, hcross]
    norm_num
  have hmz := rvLpNorm_sampleMean_le_of_iIndepFun_mean_zero_euc (P := P) (J := 2) (by decide)
    (u := u) (p := 2) (C := √2) le_rfl hu_Lp hindep hmean fun j ↦ (hnorm2 j).le
  refine ⟨P, inferInstance, u, hu_Lp, hindep, hmean, hnorm2, hsample, ?_, hmz⟩
  rw [hsample]; exact zero_lt_one

end MarcinkiewiczZygmund

/-! ### Loewner Matrix Order and Resolvent/Operator-Norm Inequalities -/

section LoewnerOrder

open scoped MatrixOrder Matrix.Norms.L2Operator

/-- A real matrix satisfying `μ • 1 ≤ A` in the Loewner order with `μ > 0` is positive definite.
-/
theorem posDef_of_smul_one_le {n : Type*} [DecidableEq n] {μ : ℝ} (hμ : 0 < μ)
    {A : Matrix n n ℝ} (hA : μ • (1 : Matrix n n ℝ) ≤ A) : A.PosDef := by
  have hsub : (A - μ • (1 : Matrix n n ℝ)).PosSemidef := Matrix.le_iff.mp hA
  have hdiag : (μ • (1 : Matrix n n ℝ)).PosDef := by
    rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.posDef_diagonal_iff]
    intro _; simpa using hμ
  simpa only [add_sub_cancel] using hdiag.add_posSemidef hsub

/-- Positive definiteness is upward-closed in the Loewner order. -/
theorem posDef_of_posDef_le {n : Type*} {A B : Matrix n n ℝ} (hA : A.PosDef) (hAB : A ≤ B) :
    B.PosDef := by
  simpa only [add_sub_cancel] using hA.add_posSemidef (Matrix.le_iff.mp hAB)

/-- Every real positive-definite matrix on a nonempty finite index type admits a uniform positive
lower Loewner bound `μ • 1 ≤ A` (witnessed by its smallest eigenvalue). -/
theorem exists_pos_smul_one_le_of_posDef {n : Type*} [Finite n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.PosDef) :
    ∃ μ : ℝ, 0 < μ ∧ μ • (1 : Matrix n n ℝ) ≤ A := by
  have := Fintype.ofFinite n
  let μ : ℝ := Finset.univ.inf' Finset.univ_nonempty hA.isHermitian.eigenvalues
  have hμ_pos : 0 < μ := by
    obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hA.isHermitian.eigenvalues
    dsimp only [μ]
    rw [hi₀]
    exact hA.eigenvalues_pos i₀
  refine ⟨μ, hμ_pos, ?_⟩
  rw [Matrix.le_iff]
  let U := hA.isHermitian.eigenvectorUnitary
  have hU_unit : IsUnit (U : Matrix n n ℝ) := Unitary.isUnit_coe
  have hspec : A = (U : Matrix n n ℝ) * Matrix.diagonal hA.isHermitian.eigenvalues *
      star (U : Matrix n n ℝ) := by
    have hs := hA.isHermitian.spectral_theorem
    simpa only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp,
      Matrix.star_eq_conjTranspose] using hs
  have hdiag : μ • (1 : Matrix n n ℝ) = Matrix.diagonal (fun _ ↦ μ) := by
    ext i j; simp [Matrix.diagonal, Matrix.one_apply]
  have hmul_id : (U : Matrix n n ℝ) * Matrix.diagonal (fun _ ↦ μ) * star (U : Matrix n n ℝ) =
      Matrix.diagonal (fun _ ↦ μ) := by
    rw [← hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, ← Unitary.coe_star,
      Unitary.coe_mul_star_self]
  have hdiff : A - μ • (1 : Matrix n n ℝ) = (U : Matrix n n ℝ) *
      Matrix.diagonal (fun i ↦ hA.isHermitian.eigenvalues i - μ) * star (U : Matrix n n ℝ) := by
    rw [hdiag]; nth_rw 1 [hspec, ← hmul_id]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.diagonal_sub]
  rw [hdiff, Matrix.IsUnit.posSemidef_star_right_conjugate_iff hU_unit,
    Matrix.posSemidef_diagonal_iff]
  exact fun i ↦ sub_nonneg.mpr (Finset.inf'_le _ (Finset.mem_univ i))

/-- If `P` is positive semidefinite and `Γ` is positive definite, then `H * P * Hᵀ + Γ` is
positive definite. -/
theorem posDef_mul_mul_transpose_add_of_posDef {n m : Type*} [Fintype m]
    (H : Matrix n m ℝ) {P : Matrix m m ℝ} {Γ : Matrix n n ℝ} (hP : P.PosSemidef) (hΓ : Γ.PosDef) :
    (H * P * Hᵀ + Γ).PosDef :=
  Matrix.PosDef.posSemidef_add (hP.mul_mul_conjTranspose_same H) hΓ

section FiniteLoewner

variable {n m : Type*} [Fintype n] [DecidableEq n]

/-- Operator-norm monotonicity on the positive-semidefinite cone: if `0 ≤ A` and `A ≤ B` in the
Loewner order, then `‖A‖ ≤ ‖B‖` in the `ℓ²` operator norm. -/
theorem l2_opNorm_le_of_nonneg_of_le {A B : Matrix n n ℝ} (hA : 0 ≤ A) (hAB : A ≤ B) :
    ‖A‖ ≤ ‖B‖ := by
  have hA_psd : A.PosSemidef := Matrix.nonneg_iff_posSemidef.mp hA
  have hnorm_eig : ‖A‖ = ‖hA_psd.isHermitian.eigenvalues‖ := by
    conv_lhs => rw [hA_psd.isHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply,
      ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
      Matrix.l2_opNorm_diagonal]
    simp only [RCLike.ofReal_real_eq_id, Function.id_comp]
  rw [hnorm_eig, pi_norm_le_iff_of_nonneg (norm_nonneg B)]
  intro i
  let v : EuclideanSpace ℝ n := hA_psd.isHermitian.eigenvectorBasis i
  have hv_norm : ‖v‖ = 1 := hA_psd.isHermitian.eigenvectorBasis.orthonormal.1 i
  have heig : hA_psd.isHermitian.eigenvalues i = v.ofLp ⬝ᵥ (A *ᵥ v.ofLp) := by
    simpa only [RCLike.re_to_real, star_trivial] using hA_psd.isHermitian.eigenvalues_eq i
  have hB_le : v.ofLp ⬝ᵥ (B *ᵥ v.ofLp) ≤ ‖B‖ := by
    let w : EuclideanSpace ℝ n := (EuclideanSpace.equiv n ℝ).symm (B *ᵥ v.ofLp)
    have hinner : v.ofLp ⬝ᵥ (B *ᵥ v.ofLp) = @inner ℝ _ _ v w := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, w]
      exact dotProduct_comm _ _
    have hcs := (real_inner_le_norm v w).trans
      (mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mulVec B v) (norm_nonneg v))
    simpa only [hv_norm, one_mul, mul_one, hinner] using hcs
  have hAB_le : v.ofLp ⬝ᵥ (A *ᵥ v.ofLp) ≤ v.ofLp ⬝ᵥ (B *ᵥ v.ofLp) := by
    have hsub : 0 ≤ v.ofLp ⬝ᵥ ((B - A) *ᵥ v.ofLp) :=
      (Matrix.le_iff.mp hAB).dotProduct_mulVec_nonneg v.ofLp
    simpa only [Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] using hsub
  rw [Real.norm_of_nonneg (hA_psd.eigenvalues_nonneg i)]
  exact heig ▸ hAB_le.trans hB_le

/-- If `μ • 1 ≤ A` in the Loewner order with `μ > 0`, then `‖A⁻¹‖ ≤ μ⁻¹` in the `ℓ²` operator
norm. -/
theorem l2_opNorm_inv_le_of_smul_one_le {μ : ℝ} (hμ : 0 < μ) {A : Matrix n n ℝ}
    (hA : μ • (1 : Matrix n n ℝ) ≤ A) : ‖A⁻¹‖ ≤ μ⁻¹ := by
  have hA_pd : A.PosDef := posDef_of_smul_one_le hμ hA
  have hsub_psd : (A - μ • (1 : Matrix n n ℝ)).PosSemidef := Matrix.le_iff.mp hA
  have hinv_cancel : A * A⁻¹ = 1 :=
    Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA_pd.isUnit)
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hμ.le) fun y ↦ ?_
  let v : EuclideanSpace ℝ n := (EuclideanSpace.equiv n ℝ).symm (A⁻¹ *ᵥ y.ofLp)
  have hv_norm : ‖((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) A⁻¹) y‖ = ‖v‖ :=
    rfl
  rw [hv_norm]
  by_cases hv0 : ‖v‖ = 0
  · rw [hv0]; positivity
  have hAv : A *ᵥ v.ofLp = y.ofLp := by
    change A *ᵥ (A⁻¹ *ᵥ y.ofLp) = y.ofLp
    rw [Matrix.mulVec_mulVec, hinv_cancel, Matrix.one_mulVec]
  have hpsd_v : 0 ≤ v.ofLp ⬝ᵥ ((A - μ • (1 : Matrix n n ℝ)) *ᵥ v.ofLp) := by
    simpa only [star_trivial] using hsub_psd.dotProduct_mulVec_nonneg v.ofLp
  have hquad : μ * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ y.ofLp := by
    have hdot_v : v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
      calc v.ofLp ⬝ᵥ v.ofLp = ∑ i, (v i) ^ 2 := by simp [dotProduct, sq]
        _ = ‖v‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq v).symm
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hAv, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, hdot_v, sub_nonneg] at hpsd_v
    exact hpsd_v
  have hcs : v.ofLp ⬝ᵥ y.ofLp ≤ ‖v‖ * ‖y‖ := by
    have hinner : v.ofLp ⬝ᵥ y.ofLp = @inner ℝ _ _ v y := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      exact dotProduct_comm _ _
    rw [hinner]
    exact real_inner_le_norm v y
  have hmul : μ * ‖v‖ ≤ ‖y‖ :=
    le_of_mul_le_mul_right (by linarith [hquad.trans hcs])
      (lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0))
  rw [inv_mul_eq_div, le_div_iff₀ hμ, mul_comm]
  exact hmul

/-- For any positive-semidefinite matrix `0 ≤ A`, `‖(1 + A)⁻¹‖ ≤ 1` in the `ℓ²` operator norm. -/
theorem l2_opNorm_inv_one_add_le {A : Matrix n n ℝ} (hA : 0 ≤ A) :
    ‖((1 : Matrix n n ℝ) + A)⁻¹‖ ≤ 1 := by
  have hle : (1 : ℝ) • (1 : Matrix n n ℝ) ≤ 1 + A := by
    rw [one_smul, Matrix.le_iff, add_sub_cancel_left]
    exact Matrix.nonneg_iff_posSemidef.mp hA
  simpa only [inv_one] using l2_opNorm_inv_le_of_smul_one_le zero_lt_one hle

/-- Lipschitz stability of matrix inversion on `{A | μ • 1 ≤ A}` (`μ > 0`) in the `ℓ²` operator
norm: `‖A⁻¹ - B⁻¹‖ ≤ μ⁻¹ ^ 2 * ‖A - B‖`. -/
theorem l2_opNorm_inv_sub_inv_le {μ : ℝ} (hμ : 0 < μ) {A B : Matrix n n ℝ}
    (hA : μ • (1 : Matrix n n ℝ) ≤ A) (hB : μ • (1 : Matrix n n ℝ) ≤ B) :
    ‖A⁻¹ - B⁻¹‖ ≤ μ⁻¹ ^ 2 * ‖A - B‖ := by
  have hA_det : IsUnit A.det :=
    (Matrix.isUnit_iff_isUnit_det A).mp (posDef_of_smul_one_le hμ hA).isUnit
  have hB_det : IsUnit B.det :=
    (Matrix.isUnit_iff_isUnit_det B).mp (posDef_of_smul_one_le hμ hB).isUnit
  have hid : A⁻¹ - B⁻¹ = A⁻¹ * (B - A) * B⁻¹ := by
    have hmul : A * (A⁻¹ - B⁻¹) * B = B - A := by
      rw [Matrix.mul_sub, Matrix.mul_nonsing_inv A hA_det, Matrix.sub_mul, Matrix.one_mul,
        Matrix.mul_assoc, Matrix.nonsing_inv_mul B hB_det, Matrix.mul_one]
    calc A⁻¹ - B⁻¹ = (A⁻¹ * A) * (A⁻¹ - B⁻¹) * (B * B⁻¹) := by
          rw [Matrix.nonsing_inv_mul A hA_det, Matrix.mul_nonsing_inv B hB_det,
            Matrix.one_mul, Matrix.mul_one]
      _ = A⁻¹ * (A * (A⁻¹ - B⁻¹) * B) * B⁻¹ := by simp only [Matrix.mul_assoc]
      _ = A⁻¹ * (B - A) * B⁻¹ := by rw [hmul]
  have hAinv := l2_opNorm_inv_le_of_smul_one_le hμ hA
  have hBinv := l2_opNorm_inv_le_of_smul_one_le hμ hB
  rw [hid]
  calc ‖A⁻¹ * (B - A) * B⁻¹‖
      ≤ ‖A⁻¹ * (B - A)‖ * ‖B⁻¹‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖A⁻¹‖ * ‖B - A‖) * ‖B⁻¹‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ (μ⁻¹ * ‖B - A‖) * μ⁻¹ := by
        have h1 : ‖A⁻¹‖ * ‖B - A‖ ≤ μ⁻¹ * ‖B - A‖ :=
          mul_le_mul_of_nonneg_right hAinv (norm_nonneg _)
        exact mul_le_mul h1 hBinv (norm_nonneg _)
          (mul_nonneg (inv_nonneg.mpr hμ.le) (norm_nonneg _))
    _ = μ⁻¹ ^ 2 * ‖A - B‖ := by rw [norm_sub_rev B A]; ring

/-- Non-expansiveness of `A ↦ (1 + A)⁻¹` on positive-semidefinite matrices in the `ℓ²` operator
norm. -/
theorem l2_opNorm_inv_one_add_sub_inv_one_add_le {A B : Matrix n n ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ‖((1 : Matrix n n ℝ) + A)⁻¹ - ((1 : Matrix n n ℝ) + B)⁻¹‖ ≤ ‖A - B‖ := by
  have hA1 : (1 : ℝ) • (1 : Matrix n n ℝ) ≤ 1 + A := by
    rw [one_smul, Matrix.le_iff, add_sub_cancel_left]
    exact Matrix.nonneg_iff_posSemidef.mp hA
  have hB1 : (1 : ℝ) • (1 : Matrix n n ℝ) ≤ 1 + B := by
    rw [one_smul, Matrix.le_iff, add_sub_cancel_left]
    exact Matrix.nonneg_iff_posSemidef.mp hB
  simpa only [inv_one, one_pow, one_mul, add_sub_add_left_eq_sub] using
    l2_opNorm_inv_sub_inv_le zero_lt_one hA1 hB1

/-- Operator-norm bound `‖(H * P * Hᵀ + Γ)⁻¹‖ ≤ μ⁻¹` for positive-semidefinite `P` and
`μ • 1 ≤ Γ` (`μ > 0`). -/
theorem l2_opNorm_inv_mul_add_le_of_smul_one_le [Fintype m] (H : Matrix n m ℝ)
    {P : Matrix m m ℝ} {Γ : Matrix n n ℝ} {μ : ℝ} (hP : P.PosSemidef) (hμ : 0 < μ)
    (hΓ : μ • (1 : Matrix n n ℝ) ≤ Γ) :
    ‖(H * P * Hᵀ + Γ)⁻¹‖ ≤ μ⁻¹ := by
  have hle : μ • (1 : Matrix n n ℝ) ≤ H * P * Hᵀ + Γ :=
    hΓ.trans (by
      rw [Matrix.le_iff, add_sub_cancel_right]
      exact hP.mul_mul_conjTranspose_same H)
  exact l2_opNorm_inv_le_of_smul_one_le hμ hle

/-- Lipschitz bound for Kalman-gain denominator inverses: for positive-semidefinite `P₁, P₂` and
`μ • 1 ≤ Γ` (`μ > 0`),
`‖(H * P₁ * Hᵀ + Γ)⁻¹ - (H * P₂ * Hᵀ + Γ)⁻¹‖ ≤ μ⁻¹ ^ 2 * ‖H‖ ^ 2 * ‖P₁ - P₂‖`. -/
theorem l2_opNorm_inv_mul_add_sub_inv_mul_add_le [Fintype m] [DecidableEq m] (H : Matrix n m ℝ)
    {P₁ P₂ : Matrix m m ℝ} {Γ : Matrix n n ℝ} {μ : ℝ} (hP₁ : P₁.PosSemidef)
    (hP₂ : P₂.PosSemidef) (hμ : 0 < μ) (hΓ : μ • (1 : Matrix n n ℝ) ≤ Γ) :
    ‖(H * P₁ * Hᵀ + Γ)⁻¹ - (H * P₂ * Hᵀ + Γ)⁻¹‖ ≤ μ⁻¹ ^ 2 * ‖H‖ ^ 2 * ‖P₁ - P₂‖ := by
  have h1 : μ • (1 : Matrix n n ℝ) ≤ H * P₁ * Hᵀ + Γ :=
    hΓ.trans (by rw [Matrix.le_iff, add_sub_cancel_right]; exact hP₁.mul_mul_conjTranspose_same H)
  have h2 : μ • (1 : Matrix n n ℝ) ≤ H * P₂ * Hᵀ + Γ :=
    hΓ.trans (by rw [Matrix.le_iff, add_sub_cancel_right]; exact hP₂.mul_mul_conjTranspose_same H)
  have hinv := l2_opNorm_inv_sub_inv_le hμ h1 h2
  have hdiff : (H * P₁ * Hᵀ + Γ) - (H * P₂ * Hᵀ + Γ) = H * (P₁ - P₂) * Hᵀ := by
    rw [add_sub_add_right_eq_sub, ← Matrix.sub_mul, ← Matrix.mul_sub]
  have hHT : ‖Hᵀ‖ = ‖H‖ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.l2_opNorm_conjTranspose H
  have hnorm_diff : ‖(H * P₁ * Hᵀ + Γ) - (H * P₂ * Hᵀ + Γ)‖ ≤ ‖H‖ ^ 2 * ‖P₁ - P₂‖ := by
    rw [hdiff]
    calc ‖H * (P₁ - P₂) * Hᵀ‖
        ≤ ‖H * (P₁ - P₂)‖ * ‖Hᵀ‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖H‖ * ‖P₁ - P₂‖) * ‖H‖ := by
          rw [hHT]
          exact mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ = ‖H‖ ^ 2 * ‖P₁ - P₂‖ := by ring
  calc ‖(H * P₁ * Hᵀ + Γ)⁻¹ - (H * P₂ * Hᵀ + Γ)⁻¹‖
      ≤ μ⁻¹ ^ 2 * ‖(H * P₁ * Hᵀ + Γ) - (H * P₂ * Hᵀ + Γ)‖ := hinv
    _ ≤ μ⁻¹ ^ 2 * (‖H‖ ^ 2 * ‖P₁ - P₂‖) :=
        mul_le_mul_of_nonneg_left hnorm_diff (sq_nonneg _)
    _ = μ⁻¹ ^ 2 * ‖H‖ ^ 2 * ‖P₁ - P₂‖ := by ring

end FiniteLoewner

end LoewnerOrder

/-! ### Asymptotic Domination ($\lesssim$) and Equivalence ($\eqsim$) -/

section Asymptotics

/-- Asymptotic domination $f(\varepsilon) \lesssim g(\varepsilon)$ as $\varepsilon \to 0^+$: there
exist $\varepsilon_0 > 0$ and $c > 0$ such that $f(\varepsilon) \le c\,g(\varepsilon)$ for all
$0 < \varepsilon \le \varepsilon_0$. -/
@[expose] def AsymptoticLe (f g : ℝ → ℝ) : Prop :=
  ∃ ε₀ > 0, ∃ c > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → f ε ≤ c * g ε

/-- Asymptotic equivalence $f(\varepsilon) \eqsim g(\varepsilon)$ as $\varepsilon \to 0^+$:
$f \lesssim g$ and $g \lesssim f$. -/
@[expose] def AsymptoticEquiv (f g : ℝ → ℝ) : Prop :=
  AsymptoticLe f g ∧ AsymptoticLe g f

/-- Definitional expansion of `AsymptoticLe`. -/
theorem asymptoticLe_def (f g : ℝ → ℝ) :
    AsymptoticLe f g = ∃ ε₀ > 0, ∃ c > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → f ε ≤ c * g ε := rfl

/-- Equivalence characterization of `AsymptoticLe`. -/
@[grind =]
theorem asymptoticLe_iff {f g : ℝ → ℝ} :
    AsymptoticLe f g ↔ ∃ ε₀ > 0, ∃ c > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → f ε ≤ c * g ε := Iff.rfl

/-- Definitional expansion of `AsymptoticEquiv`. -/
theorem asymptoticEquiv_def (f g : ℝ → ℝ) :
    AsymptoticEquiv f g = (AsymptoticLe f g ∧ AsymptoticLe g f) := rfl

/-- Equivalence characterization of `AsymptoticEquiv`. -/
@[grind =]
theorem asymptoticEquiv_iff {f g : ℝ → ℝ} :
    AsymptoticEquiv f g ↔ AsymptoticLe f g ∧ AsymptoticLe g f := Iff.rfl

/-- Reflexivity of `AsymptoticLe`. -/
theorem asymptoticLe_refl (f : ℝ → ℝ) : AsymptoticLe f f :=
  ⟨1, zero_lt_one, 1, zero_lt_one, fun ε _ _ ↦ by rw [one_mul]⟩

/-- Transitivity of `AsymptoticLe`. -/
theorem asymptoticLe_trans {f g h : ℝ → ℝ} (hfg : AsymptoticLe f g) (hgh : AsymptoticLe g h) :
    AsymptoticLe f h := by
  rcases hfg with ⟨ε₁, hε₁, c₁, hc₁, H₁⟩
  rcases hgh with ⟨ε₂, hε₂, c₂, hc₂, H₂⟩
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, c₁ * c₂, mul_pos hc₁ hc₂, fun ε hε hε_le ↦ ?_⟩
  have h1 := H₁ ε hε (hε_le.trans (min_le_left _ _))
  have h2 := H₂ ε hε (hε_le.trans (min_le_right _ _))
  calc f ε ≤ c₁ * g ε := h1
    _ ≤ c₁ * (c₂ * h ε) := mul_le_mul_of_nonneg_left h2 hc₁.le
    _ = (c₁ * c₂) * h ε := by ring

/-- Closure of `AsymptoticLe` under addition on the left against a common bound `g`. -/
theorem asymptoticLe_add {f₁ f₂ g : ℝ → ℝ} (h₁ : AsymptoticLe f₁ g) (h₂ : AsymptoticLe f₂ g) :
    AsymptoticLe (fun ε ↦ f₁ ε + f₂ ε) g := by
  rcases h₁ with ⟨ε₁, hε₁, c₁, hc₁, H₁⟩; rcases h₂ with ⟨ε₂, hε₂, c₂, hc₂, H₂⟩
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, c₁ + c₂, add_pos hc₁ hc₂, fun ε hε hε_le ↦ ?_⟩
  linarith [H₁ ε hε (hε_le.trans (min_le_left _ _)), H₂ ε hε (hε_le.trans (min_le_right _ _))]

/-- Pairwise additivity of `AsymptoticLe` for nonnegative upper bounds. -/
theorem asymptoticLe_add_add {f₁ f₂ g₁ g₂ : ℝ → ℝ} (h₁ : AsymptoticLe f₁ g₁)
    (h₂ : AsymptoticLe f₂ g₂) (hg₁ : ∃ δ > 0, ∀ ε, 0 < ε → ε ≤ δ → 0 ≤ g₁ ε)
    (hg₂ : ∃ δ > 0, ∀ ε, 0 < ε → ε ≤ δ → 0 ≤ g₂ ε) :
    AsymptoticLe (fun ε ↦ f₁ ε + f₂ ε) (fun ε ↦ g₁ ε + g₂ ε) := by
  rcases h₁ with ⟨ε₁, hε₁, c₁, hc₁, H₁⟩; rcases h₂ with ⟨ε₂, hε₂, c₂, hc₂, H₂⟩
  rcases hg₁ with ⟨δ₁, hδ₁, G₁⟩; rcases hg₂ with ⟨δ₂, hδ₂, G₂⟩
  refine ⟨min (min ε₁ ε₂) (min δ₁ δ₂), lt_min (lt_min hε₁ hε₂) (lt_min hδ₁ hδ₂),
    max c₁ c₂, lt_max_of_lt_left hc₁, fun ε hε hε_le ↦ ?_⟩
  have h1 := H₁ ε hε (hε_le.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have h2 := H₂ ε hε (hε_le.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hg1 := G₁ ε hε (hε_le.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hg2 := G₂ ε hε (hε_le.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hc1 : c₁ * g₁ ε ≤ max c₁ c₂ * g₁ ε := mul_le_mul_of_nonneg_right (le_max_left _ _) hg1
  have hc2 : c₂ * g₂ ε ≤ max c₁ c₂ * g₂ ε := mul_le_mul_of_nonneg_right (le_max_right _ _) hg2
  linarith

/-- Left scalar multiplication by a positive constant preserves `AsymptoticLe`. -/
theorem asymptoticLe_const_mul {a : ℝ} (ha : 0 < a) {f g : ℝ → ℝ} (h : AsymptoticLe f g) :
    AsymptoticLe (fun ε ↦ a * f ε) g := by
  rcases h with ⟨ε₀, hε₀, c, hc, H⟩
  exact ⟨ε₀, hε₀, a * c, mul_pos ha hc, fun ε hε hle ↦ by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (H ε hε hle) ha.le⟩

/-- Right scalar multiplication by a positive constant preserves `AsymptoticLe`. -/
theorem asymptoticLe_mul_const {a : ℝ} (ha : 0 < a) {f g : ℝ → ℝ} (h : AsymptoticLe f g) :
    AsymptoticLe (fun ε ↦ f ε * a) g := by
  simpa only [mul_comm] using asymptoticLe_const_mul ha h

/-- Scaling the right-hand side by a positive constant preserves `AsymptoticLe`. -/
theorem asymptoticLe_le_const_mul {a : ℝ} (ha : 0 < a) {f g : ℝ → ℝ} (h : AsymptoticLe f g) :
    AsymptoticLe f (fun ε ↦ a * g ε) := by
  rcases h with ⟨ε₀, hε₀, c, hc, H⟩
  refine ⟨ε₀, hε₀, c / a, div_pos hc ha, fun ε hε hle ↦ ?_⟩
  calc f ε ≤ c * g ε := H ε hε hle
    _ = (c / a) * (a * g ε) := by field_simp [ha.ne']

/-- Scaling both sides by the same nonnegative constant preserves `AsymptoticLe`. -/
theorem asymptoticLe_const_mul_both {a : ℝ} (ha : 0 ≤ a) {f g : ℝ → ℝ} (h : AsymptoticLe f g) :
    AsymptoticLe (fun ε ↦ a * f ε) (fun ε ↦ a * g ε) := by
  rcases h with ⟨ε₀, hε₀, c, hc, H⟩
  refine ⟨ε₀, hε₀, c, hc, fun ε hε hle ↦ ?_⟩
  calc a * f ε ≤ a * (c * g ε) := mul_le_mul_of_nonneg_left (H ε hε hle) ha
    _ = c * (a * g ε) := by ring

/-- Pointwise multiplication of two nonnegative `AsymptoticLe` bounds. -/
theorem asymptoticLe_mul {f₁ f₂ g₁ g₂ : ℝ → ℝ} (h₁ : AsymptoticLe f₁ g₁)
    (h₂ : AsymptoticLe f₂ g₂) (hf₁ : ∃ δ > 0, ∀ ε, 0 < ε → ε ≤ δ → 0 ≤ f₁ ε)
    (hg₂ : ∃ δ > 0, ∀ ε, 0 < ε → ε ≤ δ → 0 ≤ g₂ ε) :
    AsymptoticLe (fun ε ↦ f₁ ε * f₂ ε) (fun ε ↦ g₁ ε * g₂ ε) := by
  rcases h₁ with ⟨ε₁, hε₁, c₁, hc₁, H₁⟩; rcases h₂ with ⟨ε₂, hε₂, c₂, hc₂, H₂⟩
  rcases hf₁ with ⟨δ₁, hδ₁, F₁⟩; rcases hg₂ with ⟨δ₂, hδ₂, G₂⟩
  refine ⟨min (min ε₁ ε₂) (min δ₁ δ₂), lt_min (lt_min hε₁ hε₂) (lt_min hδ₁ hδ₂),
    c₁ * c₂, mul_pos hc₁ hc₂, fun ε hε hε_le ↦ ?_⟩
  have h1 := H₁ ε hε (hε_le.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have h2 := H₂ ε hε (hε_le.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hf := F₁ ε hε (hε_le.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hg := G₂ ε hε (hε_le.trans ((min_le_right _ _).trans (min_le_right _ _)))
  calc f₁ ε * f₂ ε ≤ f₁ ε * (c₂ * g₂ ε) := mul_le_mul_of_nonneg_left h2 hf
    _ = c₂ * (f₁ ε * g₂ ε) := by ring
    _ ≤ c₂ * ((c₁ * g₁ ε) * g₂ ε) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hg) hc₂.le
    _ = (c₁ * c₂) * (g₁ ε * g₂ ε) := by ring

/-- Natural-number powers preserve `AsymptoticLe` for nonnegative functions. -/
theorem asymptoticLe_pow {f g : ℝ → ℝ} (h : AsymptoticLe f g)
    (hf : ∃ δ > 0, ∀ ε, 0 < ε → ε ≤ δ → 0 ≤ f ε) (k : ℕ) :
    AsymptoticLe (fun ε ↦ f ε ^ k) (fun ε ↦ g ε ^ k) := by
  rcases h with ⟨ε₀, hε₀, c, hc, H⟩; rcases hf with ⟨δ, hδ, F⟩
  refine ⟨min ε₀ δ, lt_min hε₀ hδ, c ^ k, pow_pos hc k, fun ε hε hle ↦ ?_⟩
  calc f ε ^ k ≤ (c * g ε) ^ k :=
        pow_le_pow_left₀ (F ε hε (hle.trans (min_le_right _ _)))
          (H ε hε (hle.trans (min_le_left _ _))) k
    _ = c ^ k * g ε ^ k := mul_pow c (g ε) k

/-- A pointwise inequality valid in a right-hand punctured neighborhood of `0` implies
`AsymptoticLe`. -/
theorem asymptoticLe_of_eventually_le {f g : ℝ → ℝ} (h : ∀ᶠ ε in 𝓝[>] 0, f ε ≤ g ε) :
    AsymptoticLe f g := by
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h
  rcases h with ⟨δ, hδ, H⟩
  refine ⟨δ / 2, half_pos hδ, 1, zero_lt_one, fun ε hε hε_le ↦ ?_⟩
  simpa only [one_mul] using H (by rw [Real.dist_eq, sub_zero, abs_of_pos hε]; linarith) hε

/-- A global inequality on `(0, ∞)` implies `AsymptoticLe`. -/
theorem asymptoticLe_of_forall_le {f g : ℝ → ℝ} (h : ∀ ε, 0 < ε → f ε ≤ g ε) :
    AsymptoticLe f g :=
  ⟨1, zero_lt_one, 1, zero_lt_one, fun ε hε _ ↦ by simpa only [one_mul] using h ε hε⟩

/-- Filter characterization of `AsymptoticLe`: `f ≲ g` iff there exists `c > 0` such that
`f ε ≤ c * g ε` eventually in `𝓝[>] 0`. -/
theorem asymptoticLe_iff_eventually {f g : ℝ → ℝ} :
    AsymptoticLe f g ↔ ∃ c > 0, ∀ᶠ ε in 𝓝[>] 0, f ε ≤ c * g ε := by
  constructor
  · rintro ⟨ε₀, hε₀, c, hc, H⟩
    refine ⟨c, hc, ?_⟩
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨ε₀, hε₀, fun ε hdist hε ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos hε] at hdist
    exact H ε hε hdist.le
  · rintro ⟨c, hc, H⟩
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at H
    rcases H with ⟨δ, hδ, H⟩
    refine ⟨δ / 2, half_pos hδ, c, hc, fun ε hε hε_le ↦
      H (by rw [Real.dist_eq, sub_zero, abs_of_pos hε]; linarith) hε⟩

/-- Reflexivity of `AsymptoticEquiv`. -/
theorem asymptoticEquiv_refl (f : ℝ → ℝ) : AsymptoticEquiv f f :=
  ⟨asymptoticLe_refl f, asymptoticLe_refl f⟩

/-- Symmetry of `AsymptoticEquiv`. -/
theorem asymptoticEquiv_symm {f g : ℝ → ℝ} (h : AsymptoticEquiv f g) : AsymptoticEquiv g f :=
  ⟨h.2, h.1⟩

/-- Transitivity of `AsymptoticEquiv`. -/
theorem asymptoticEquiv_trans {f g h : ℝ → ℝ} (hfg : AsymptoticEquiv f g)
    (hgh : AsymptoticEquiv g h) : AsymptoticEquiv f h :=
  ⟨asymptoticLe_trans hfg.1 hgh.1, asymptoticLe_trans hgh.2 hfg.2⟩

/-- Left scaling by a positive constant preserves `AsymptoticEquiv`. -/
theorem asymptoticEquiv_const_mul {a : ℝ} (ha : 0 < a) {f g : ℝ → ℝ}
    (h : AsymptoticEquiv f g) : AsymptoticEquiv (fun ε ↦ a * f ε) g :=
  ⟨asymptoticLe_const_mul ha h.1, asymptoticLe_le_const_mul ha h.2⟩

/-- Right scaling by a positive constant preserves `AsymptoticEquiv`. -/
theorem asymptoticEquiv_mul_const {a : ℝ} (ha : 0 < a) {f g : ℝ → ℝ}
    (h : AsymptoticEquiv f g) : AsymptoticEquiv (fun ε ↦ f ε * a) g := by
  simpa only [mul_comm] using asymptoticEquiv_const_mul ha h

/-- Multiplication preserves `AsymptoticEquiv` for functions that are eventually nonnegative. -/
theorem asymptoticEquiv_mul {f₁ f₂ g₁ g₂ : ℝ → ℝ} (h₁ : AsymptoticEquiv f₁ g₁)
    (h₂ : AsymptoticEquiv f₂ g₂) (hf₁ : ∃ δ > 0, ∀ ε, 0 < ε → ε ≤ δ → 0 ≤ f₁ ε)
    (hf₂ : ∃ δ > 0, ∀ ε, 0 < ε → ε ≤ δ → 0 ≤ f₂ ε)
    (hg₁ : ∃ δ > 0, ∀ ε, 0 < ε → ε ≤ δ → 0 ≤ g₁ ε)
    (hg₂ : ∃ δ > 0, ∀ ε, 0 < ε → ε ≤ δ → 0 ≤ g₂ ε) :
    AsymptoticEquiv (fun ε ↦ f₁ ε * f₂ ε) (fun ε ↦ g₁ ε * g₂ ε) :=
  ⟨asymptoticLe_mul h₁.1 h₂.1 hf₁ hg₂, asymptoticLe_mul h₁.2 h₂.2 hg₁ hf₂⟩

end Asymptotics

end Papers.arxiv_2405_10146
