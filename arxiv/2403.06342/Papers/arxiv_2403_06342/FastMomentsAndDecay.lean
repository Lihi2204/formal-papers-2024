module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaemin Oh, Seung Yeon Cho, Seok-Bae Yun,
   Eunbyung Park, Youngjoon Hong, "Separable Physics-Informed Neural Networks for Solving the
   BGK Model of the Boltzmann Equation", arXiv:2403.06342, https://arxiv.org/abs/2403.06342,
   DOI: https://doi.org/10.1137/24m1668809. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import Papers.arxiv_2403_06342.BGKModel
public import Papers.arxiv_2403_06342.SeparableApproximation
public import PaperLib.NumericalAnalysis.Approximation.Trapezoidal
public import PaperLib.NumericalAnalysis.Approximation.RelativeL2Error
public import PaperLib.Analysis.NonlinearKineticDecoupling.BoltzmannCollision
public import PaperLib.NumericalAnalysis.NeuralNetwork.SigmoidUniversal
import PaperLib.Analysis.NonlinearKineticDecoupling.PenroseStability
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Prod
/-!
# Fast Moment Evaluation, Gaussian Decay Modulation, and Relative Loss

Formalization of Sections 3.1.2, 3.2.2, 3.2.3, 4, and 4.1 of
`main.tex` (`arXiv:2403.06342`, standard Lean axioms):
fast separable moment integration (`eq:separable_integral`, tensor/trapezoidal factorizations,
`3 * N ≤ N ^ 3`), Gaussian decay modulation (`eq:gaussian`, `eq:l2`, smoothness, uniform bounds
and global integrability for bounded activations, compact uniform & `L²` UAT), stop-gradient
relative loss (`eq:relative_loss`), Section 4 metrics, and the 1D smooth Maxwellian witness.
-/
public section
open MeasureTheory Real NeuralNetwork
open scoped BigOperators ENNReal NNReal
namespace Papers.arxiv_2403_06342
/-! ### Part 1: Fast Evaluation of Macroscopic Moments (`eq:separable_integral`) -/
section FastMoments
/-- Time coordinate index in `Fin (1 + d + 3)` for a `(1 + d + 3)`-dimensional SPINN. -/
def timeIdx (d : ℕ) : Fin (1 + d + 3) := Fin.castAdd 3 (Fin.castAdd d 0)
lemma timeIdx_def (d : ℕ) : timeIdx d = Fin.castAdd 3 (Fin.castAdd d 0) := by rfl
@[simp, grind =] lemma timeIdx_val (d : ℕ) : (timeIdx d).1 = 0 := by rfl
/-- Spatial coordinate index `1 + p` in `Fin (1 + d + 3)` for `p : Fin d`. -/
def spaceIdx (d : ℕ) (p : Fin d) : Fin (1 + d + 3) := Fin.castAdd 3 (Fin.natAdd 1 p)
lemma spaceIdx_def (d : ℕ) (p : Fin d) : spaceIdx d p = Fin.castAdd 3 (Fin.natAdd 1 p) := by rfl
@[simp, grind =] lemma spaceIdx_val (d : ℕ) (p : Fin d) : (spaceIdx d p).1 = 1 + p.1 := by rfl
lemma spaceIdx_injective (d : ℕ) : Function.Injective (spaceIdx d) :=
  (Fin.castAdd_injective (1 + d) 3).comp (Fin.natAdd_injective d 1)
/-- Velocity coordinate index `1 + d + k` in `Fin (1 + d + 3)` for `k : Fin 3`. -/
def velIdx (d : ℕ) (k : Fin 3) : Fin (1 + d + 3) := Fin.natAdd (1 + d) k
lemma velIdx_def (d : ℕ) (k : Fin 3) : velIdx d k = Fin.natAdd (1 + d) k := by rfl
@[simp, grind =] lemma velIdx_val (d : ℕ) (k : Fin 3) : (velIdx d k).1 = 1 + d + k.1 := by rfl
lemma velIdx_injective (d : ℕ) : Function.Injective (velIdx d) := Fin.natAdd_injective 3 (1 + d)
/-- Time-space-velocity evaluation of a `(1 + d + 3)`-dimensional SPINN at `(t, x, v)`. -/
def spinnTimeSpaceVelEval {d r : ℕ} (a : ℝ → ℝ) (S : SeparableANN (1 + d + 3) r)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  S.eval a (Fin.addCases (Fin.addCases (fun _ : Fin 1 ↦ t) x.ofLp) v.ofLp)
lemma spinnTimeSpaceVelEval_def {d r : ℕ} (a : ℝ → ℝ) (S : SeparableANN (1 + d + 3) r) :
    spinnTimeSpaceVelEval a S = fun t x v ↦
      S.eval a (Fin.addCases (Fin.addCases (fun _ : Fin 1 ↦ t) x.ofLp) v.ofLp) := by rfl
@[simp, grind =] lemma spinnTimeSpaceVelEval_apply {d r : ℕ} (a : ℝ → ℝ)
    (S : SeparableANN (1 + d + 3) r) (t : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin 3)) : spinnTimeSpaceVelEval a S t x v =
      S.eval a (Fin.addCases (Fin.addCases (fun _ : Fin 1 ↦ t) x.ofLp) v.ofLp) := by rfl
/-- Sum-of-products factorization of `spinnTimeSpaceVelEval a S t x v` over time, space, and
velocity axes. -/
theorem spinnTimeSpaceVelEval_eq_sum_prod {d r : ℕ} (a : ℝ → ℝ) (S : SeparableANN (1 + d + 3) r)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin 3)) :
    spinnTimeSpaceVelEval a S t x v = ∑ j : Fin r, S.coordEval a (timeIdx d) j t *
      (∏ p : Fin d, S.coordEval a (spaceIdx d p) j (x p)) *
      (∏ k : Fin 3, S.coordEval a (velIdx d k) j (v k)) := by
  rw [spinnTimeSpaceVelEval_apply, SeparableANN.eval_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fin.prod_univ_add, Fin.prod_univ_add, Fin.prod_univ_one]
  simp [timeIdx_def, spaceIdx_def, velIdx_def, mul_assoc]
/-- If `a` is `ContDiff ℝ m`, then `(t, x, v) ↦ spinnTimeSpaceVelEval a S t x v` is
`ContDiff ℝ m`. -/
theorem contDiff_spinnTimeSpaceVelEval {d r : ℕ} {m : WithTop ℕ∞} {a : ℝ → ℝ}
    (ha : ContDiff ℝ m a) (S : SeparableANN (1 + d + 3) r) :
    ContDiff ℝ m (fun p : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 3) ↦
      spinnTimeSpaceVelEval a S p.1 p.2.1 p.2.2) := by
  simp only [spinnTimeSpaceVelEval_apply]
  refine (S.contDiff_eval ha).comp (contDiff_pi.mpr <| Fin.addCases (Fin.addCases (fun _ ↦ by
    simpa [Fin.addCases_left] using contDiff_fst) fun q ↦ by
      have hq : ContDiff ℝ m (fun p : ℝ × EuclideanSpace ℝ (Fin d) ×
          EuclideanSpace ℝ (Fin 3) ↦ p.2.1 q) := (PiLp.proj (p := 2) (𝕜 := ℝ)
            (fun _ : Fin d ↦ ℝ) q).contDiff.comp (contDiff_fst.comp contDiff_snd)
      simpa [Fin.addCases_left, Fin.addCases_right] using hq) fun k ↦ by
    have hk : ContDiff ℝ m (fun p : ℝ × EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin 3) ↦ p.2.2 k) := (PiLp.proj (p := 2) (𝕜 := ℝ)
          (fun _ : Fin 3 ↦ ℝ) k).contDiff.comp (contDiff_snd.comp contDiff_snd)
    simpa [Fin.addCases_right] using hk)
private lemma velocityMoment_sum_prod_eq {r : ℕ} (c : Fin r → ℝ) (g : Fin r → Fin 3 → ℝ → ℝ)
    (i₀ i₁ i₂ : ℕ)
    (hint : ∀ j k, Integrable (fun s : ℝ ↦ g j k s * s ^ (![i₀, i₁, i₂] k)) volume) :
    velocityMoment i₀ i₁ i₂ (fun v ↦ ∑ j : Fin r, c j * ∏ k : Fin 3, g j k (v k)) =
      ∑ j : Fin r, c j * ∏ k : Fin 3, ∫ s : ℝ, g j k s * s ^ (![i₀, i₁, i₂] k) := by
  rw [velocityMoment_apply]
  have heq : (fun v : EuclideanSpace ℝ (Fin 3) ↦
      (∑ j : Fin r, c j * ∏ k : Fin 3, g j k (v k)) * (v 0) ^ i₀ * (v 1) ^ i₁ * (v 2) ^ i₂) =
      fun v ↦ ∑ j : Fin r, c j * ∏ k : Fin 3, g j k (v k) * (v k) ^ (![i₀, i₁, i₂] k) := by
    ext v; simp only [Finset.sum_mul, Finset.prod_mul_distrib, Fin.prod_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, show ![i₀, i₁, i₂] 2 = i₂ from rfl]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hint_j : ∀ j : Fin r, Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦
      c j * ∏ k : Fin 3, g j k (v k) * (v k) ^ (![i₀, i₁, i₂] k)) volume := fun j ↦
    ((PiLp.volume_preserving_ofLp (Fin 3)).integrable_comp_of_integrable
      (by rw [MeasureTheory.volume_pi]; exact Integrable.fin_nat_prod (hint j))).const_mul _
  rw [heq, integral_finsetSum _ fun j _ ↦ hint_j j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [integral_const_mul]; congr 1
  let F : (Fin 3 → ℝ) → ℝ := fun w ↦ ∏ k : Fin 3, g j k (w k) * (w k) ^ (![i₀, i₁, i₂] k)
  rw [show (∫ v : EuclideanSpace ℝ (Fin 3), ∏ k : Fin 3,
      g j k (v.ofLp k) * (v.ofLp k) ^ (![i₀, i₁, i₂] k)) =
      ∫ v : EuclideanSpace ℝ (Fin 3), F v.ofLp from rfl,
    (PiLp.volume_preserving_ofLp (Fin 3)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding F]
  exact integral_fin_nat_prod_volume_eq_prod (fun k s ↦ g j k s * s ^ (![i₀, i₁, i₂] k))
/-- **Continuous Fubini factorization (`eq:separable_integral`)** for SPINN velocity moments. -/
theorem velocityMoment_spinnTimeSpaceVelEval_eq_sum_prod {d r : ℕ} (a : ℝ → ℝ)
    (S : SeparableANN (1 + d + 3) r) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (i₀ i₁ i₂ : ℕ)
    (hint : ∀ j : Fin r, ∀ k : Fin 3,
      Integrable (fun s : ℝ ↦ S.coordEval a (velIdx d k) j s * s ^ (![i₀, i₁, i₂] k)) volume) :
    velocityMoment i₀ i₁ i₂ (spinnTimeSpaceVelEval a S t x) = ∑ j : Fin r,
      S.coordEval a (timeIdx d) j t * (∏ p : Fin d, S.coordEval a (spaceIdx d p) j (x p)) *
        ∏ k : Fin 3, ∫ s : ℝ, S.coordEval a (velIdx d k) j s * s ^ (![i₀, i₁, i₂] k) := by
  rw [funext (spinnTimeSpaceVelEval_eq_sum_prod a S t x)]
  exact velocityMoment_sum_prod_eq _ _ i₀ i₁ i₂ hint
/-- Separable rank-`r` factorization of `macroscopicDensity (spinnTimeSpaceVelEval a S t x)`. -/
theorem macroscopicDensity_spinnTimeSpaceVelEval_eq {d r : ℕ} (a : ℝ → ℝ)
    (S : SeparableANN (1 + d + 3) r) (t : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (hint : ∀ j : Fin r, ∀ k : Fin 3,
      Integrable (fun s : ℝ ↦ S.coordEval a (velIdx d k) j s) volume) :
    macroscopicDensity (spinnTimeSpaceVelEval a S t x) = ∑ j : Fin r,
      S.coordEval a (timeIdx d) j t * (∏ p : Fin d, S.coordEval a (spaceIdx d p) j (x p)) *
        ∏ k : Fin 3, ∫ s : ℝ, S.coordEval a (velIdx d k) j s := by
  rw [← velocityMoment_zero_zero_zero]
  have hk0 : ∀ k : Fin 3, ![0, 0, 0] k = 0 := fun k ↦ by fin_cases k <;> rfl
  simpa [hk0] using velocityMoment_spinnTimeSpaceVelEval_eq_sum_prod a S t x 0 0 0
    fun j k ↦ by simpa [hk0 k] using hint j k
/-- **Discrete tensor-product quadrature factorization** for 3D velocity moments of a SPINN. -/
theorem tensorProdQuadrature_spinn_eq {d r N : ℕ} (a : ℝ → ℝ)
    (S : SeparableANN (1 + d + 3) r) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (i₀ i₁ i₂ : ℕ)
    (pts : Fin 3 → Fin N → ℝ) (wts : Fin 3 → Fin N → ℝ) :
    ∑ q₀ : Fin N, ∑ q₁ : Fin N, ∑ q₂ : Fin N, (wts 0 q₀ * wts 1 q₁ * wts 2 q₂) *
      (spinnTimeSpaceVelEval a S t x (WithLp.toLp 2 ![pts 0 q₀, pts 1 q₁, pts 2 q₂]) *
        (pts 0 q₀) ^ i₀ * (pts 1 q₁) ^ i₁ * (pts 2 q₂) ^ i₂) =
      ∑ j : Fin r, S.coordEval a (timeIdx d) j t *
        (∏ p : Fin d, S.coordEval a (spaceIdx d p) j (x p)) * ∏ k : Fin 3, ∑ q : Fin N,
          wts k q * (S.coordEval a (velIdx d k) j (pts k q) * (pts k q) ^ (![i₀, i₁, i₂] k)) := by
  symm
  let c : Fin r → ℝ := fun j ↦
    S.coordEval a (timeIdx d) j t * ∏ p : Fin d, S.coordEval a (spaceIdx d p) j (x p)
  let f : Fin r → Fin 3 → Fin N → ℝ := fun j k q ↦
    wts k q * (S.coordEval a (velIdx d k) j (pts k q) * (pts k q) ^ (![i₀, i₁, i₂] k))
  have hrhs : (∑ j : Fin r, c j * ∏ k : Fin 3, ∑ q : Fin N, f j k q) = ∑ j : Fin r, ∑ q₀ : Fin N,
      ∑ q₁ : Fin N, ∑ q₂ : Fin N, c j * (f j 0 q₀ * f j 1 q₁ * f j 2 q₂) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fin.prod_univ_three, Finset.sum_mul]
    simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hrhs, Finset.sum_comm]; refine Finset.sum_congr rfl fun q₀ _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q₂ _ ↦ ?_
  simp only [spinnTimeSpaceVelEval_eq_sum_prod, Finset.sum_mul, Finset.mul_sum,
    Fin.prod_univ_three]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [c, f, Matrix.cons_val_zero, Matrix.cons_val_one, show ![i₀, i₁, i₂] 2 = i₂ from rfl,
    show ![pts 0 q₀, pts 1 q₁, pts 2 q₂] 2 = pts 2 q₂ from rfl]; ring
/-- 3D iterated composite trapezoidal quadrature over `[a₀, b₀] × [a₁, b₁] × [a₂, b₂]`. -/
noncomputable def trapezoidal3D (F : ℝ → ℝ → ℝ → ℝ) (a₀ b₀ a₁ b₁ a₂ b₂ : ℝ) (n : ℕ) : ℝ :=
  intervalIntegral.compositeTrapezoidal (fun v₀ ↦ intervalIntegral.compositeTrapezoidal
    (fun v₁ ↦ intervalIntegral.compositeTrapezoidal (fun v₂ ↦ F v₀ v₁ v₂) a₂ b₂ n) a₁ b₁ n)
    a₀ b₀ n
lemma trapezoidal3D_def : trapezoidal3D = fun F a₀ b₀ a₁ b₁ a₂ b₂ n ↦
    intervalIntegral.compositeTrapezoidal (fun v₀ ↦ intervalIntegral.compositeTrapezoidal
      (fun v₁ ↦ intervalIntegral.compositeTrapezoidal (fun v₂ ↦ F v₀ v₁ v₂) a₂ b₂ n) a₁ b₁ n)
      a₀ b₀ n := by rfl
@[simp, grind =] lemma trapezoidal3D_apply (F : ℝ → ℝ → ℝ → ℝ) (a₀ b₀ a₁ b₁ a₂ b₂ : ℝ) (n : ℕ) :
    trapezoidal3D F a₀ b₀ a₁ b₁ a₂ b₂ n = intervalIntegral.compositeTrapezoidal (fun v₀ ↦
      intervalIntegral.compositeTrapezoidal (fun v₁ ↦ intervalIntegral.compositeTrapezoidal
        (fun v₂ ↦ F v₀ v₁ v₂) a₂ b₂ n) a₁ b₁ n) a₀ b₀ n := by rfl
lemma compositeTrapezoidal_finset_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ)
    (a b : ℝ) (n : ℕ) : intervalIntegral.compositeTrapezoidal (fun x ↦ ∑ j ∈ s, g j x) a b n =
      ∑ j ∈ s, intervalIntegral.compositeTrapezoidal (g j) a b n := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [Pi.zero_def] using intervalIntegral.compositeTrapezoidal_zero a b n
  | insert j s hj ih => simp [Finset.sum_insert hj, intervalIntegral.compositeTrapezoidal_add, ih]
/-- **3D composite trapezoidal factorization** into rank-`r` products of 1D rules. -/
theorem compositeTrapezoidal_3D_factorized {d r : ℕ} (a : ℝ → ℝ)
    (S : SeparableANN (1 + d + 3) r) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (i₀ i₁ i₂ : ℕ)
    (a₀ b₀ a₁ b₁ a₂ b₂ : ℝ) (n : ℕ) :
    trapezoidal3D (fun v₀ v₁ v₂ ↦ spinnTimeSpaceVelEval a S t x
        (WithLp.toLp 2 ![v₀, v₁, v₂]) * v₀ ^ i₀ * v₁ ^ i₁ * v₂ ^ i₂) a₀ b₀ a₁ b₁ a₂ b₂ n =
      ∑ j : Fin r, S.coordEval a (timeIdx d) j t *
        (∏ p : Fin d, S.coordEval a (spaceIdx d p) j (x p)) *
        ∏ k : Fin 3, intervalIntegral.compositeTrapezoidal
          (fun s ↦ S.coordEval a (velIdx d k) j s * s ^ (![i₀, i₁, i₂] k))
          (![a₀, a₁, a₂] k) (![b₀, b₁, b₂] k) n := by
  let g : Fin r → Fin 3 → ℝ → ℝ := fun j k s ↦
    S.coordEval a (velIdx d k) j s * s ^ (![i₀, i₁, i₂] k)
  let c : Fin r → ℝ := fun j ↦
    S.coordEval a (timeIdx d) j t * (∏ p : Fin d, S.coordEval a (spaceIdx d p) j (x p))
  have hf : ∀ v₀ v₁ v₂ : ℝ, spinnTimeSpaceVelEval a S t x (WithLp.toLp 2 ![v₀, v₁, v₂]) *
      v₀ ^ i₀ * v₁ ^ i₁ * v₂ ^ i₂ = ∑ j : Fin r, (c j * g j 0 v₀ * g j 1 v₁) * g j 2 v₂ := by
    intro v₀ v₁ v₂; rw [spinnTimeSpaceVelEval_eq_sum_prod, Finset.sum_mul, Finset.sum_mul,
      Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Fin.prod_univ_three]
    simp only [c, g, Matrix.cons_val_zero, Matrix.cons_val_one,
      show ![i₀, i₁, i₂] 2 = i₂ from rfl, show ![v₀, v₁, v₂] 2 = v₂ from rfl]; ring
  rw [trapezoidal3D_apply]; simp_rw [hf, compositeTrapezoidal_finset_sum,
    intervalIntegral.compositeTrapezoidal_smul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hin : ∀ v₀ : ℝ, intervalIntegral.compositeTrapezoidal (fun v₁ ↦ c j * g j 0 v₀ * g j 1 v₁ *
      intervalIntegral.compositeTrapezoidal (g j 2) a₂ b₂ n) a₁ b₁ n =
      (c j * intervalIntegral.compositeTrapezoidal (g j 1) a₁ b₁ n *
        intervalIntegral.compositeTrapezoidal (g j 2) a₂ b₂ n) * g j 0 v₀ := fun v₀ ↦ by
    have hfn : (fun v₁ ↦ c j * g j 0 v₀ * g j 1 v₁ *
        intervalIntegral.compositeTrapezoidal (g j 2) a₂ b₂ n) = fun v₁ ↦
        (c j * g j 0 v₀ * intervalIntegral.compositeTrapezoidal (g j 2) a₂ b₂ n) * g j 1 v₁ :=
      funext fun _ ↦ by ring
    rw [hfn, intervalIntegral.compositeTrapezoidal_smul]; ring
  simp_rw [hin, intervalIntegral.compositeTrapezoidal_smul, Fin.prod_univ_three]
  simp only [g, c, Matrix.cons_val_zero, Matrix.cons_val_one, show ![i₀, i₁, i₂] 2 = i₂ from rfl,
    show ![a₀, a₁, a₂] 2 = a₂ from rfl, show ![b₀, b₁, b₂] 2 = b₂ from rfl]; ring
/-- For `2 ≤ N`, linear axis evaluation count `3 * N` is bounded by full-grid count `N ^ 3`. -/
theorem separable_eval_count_le {N : ℕ} (hN : 2 ≤ N) : 3 * N ≤ N ^ 3 :=
  (Nat.mul_le_mul_right N (by nlinarith : 3 ≤ N * N)).trans_eq (by ring)
/-- For rank `R` and `2 ≤ N`, separable complexity `3 * R * N` is bounded by `R * N ^ 3`. -/
theorem separable_op_count_le (R : ℕ) {N : ℕ} (hN : 2 ≤ N) : 3 * R * N ≤ R * N ^ 3 :=
  (by ring : 3 * R * N = R * (3 * N)).trans_le <|
    Nat.mul_le_mul_left R (separable_eval_count_le hN)
end FastMoments

/-! ### Part 2: Gaussian Decay Modulation (`eq:gaussian`, `eq:l2`) -/
section GaussianDecay
/-- Univariate Gaussian decay factor `exp (-τ^2 * (v - μ)^2 / 2)` (`eq:gaussian`). -/
noncomputable def gaussianDecayFactor (τ μ v : ℝ) : ℝ := Real.exp (-τ ^ 2 * (v - μ) ^ 2 / 2)
lemma gaussianDecayFactor_def (τ μ : ℝ) :
    gaussianDecayFactor τ μ = fun v ↦ Real.exp (-τ ^ 2 * (v - μ) ^ 2 / 2) := by rfl
@[simp, grind =] lemma gaussianDecayFactor_apply (τ μ v : ℝ) :
    gaussianDecayFactor τ μ v = Real.exp (-τ ^ 2 * (v - μ) ^ 2 / 2) := by rfl
lemma gaussianDecayFactor_pos (τ μ v : ℝ) : 0 < gaussianDecayFactor τ μ v := by
  rw [gaussianDecayFactor_apply]; positivity
lemma gaussianDecayFactor_le_one (τ μ v : ℝ) : gaussianDecayFactor τ μ v ≤ 1 := by
  rw [gaussianDecayFactor_apply, Real.exp_le_one_iff]; nlinarith [sq_nonneg τ, sq_nonneg (v - μ)]
lemma contDiff_gaussianDecayFactor {m : WithTop ℕ∞} (τ μ : ℝ) :
    ContDiff ℝ m (gaussianDecayFactor τ μ) := by
  rw [gaussianDecayFactor_def]; exact Real.contDiff_exp.comp
    ((contDiff_const.mul ((contDiff_id.sub contDiff_const).pow 2)).div_const 2)
/-- Standard 1D normal density expressed in terms of `gaussianDecayFactor 1 0`. -/
theorem standardGaussian_eq_gaussianDecayFactor (v : ℝ) :
    (Real.sqrt (2 * Real.pi))⁻¹ * gaussianDecayFactor 1 0 v =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-v ^ 2 / 2) := by simp [gaussianDecayFactor_apply]
/-- The 1D `standardMaxwellian 1` equals `(√(2π))⁻¹ * gaussianDecayFactor 1 0`. -/
theorem standardMaxwellian_one_eq_gaussianDecayFactor (v : ℝ) :
    standardMaxwellian 1 (WithLp.toLp 2 ![v]) =
      (Real.sqrt (2 * Real.pi))⁻¹ * gaussianDecayFactor 1 0 v := by
  rw [standardMaxwellian_apply, globalMaxwellian_apply, gaussianDecayFactor_apply]
  have hnorm : ‖WithLp.toLp 2 ![v] - (0 : EuclideanSpace ℝ (Fin 1))‖ ^ 2 = v ^ 2 := by
    rw [sub_zero, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]; simp
  have hpow : (2 * Real.pi * 1) ^ (-((1 : ℕ) : ℝ) / 2) = (Real.sqrt (2 * Real.pi))⁻¹ := by
    rw [mul_one, Nat.cast_one, show -(1 : ℝ) / 2 = -(1 / 2) by ring,
      Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2 * Real.pi), ← Real.sqrt_eq_rpow]
  rw [hnorm, hpow]; simp
/-- Gaussian-modulated time-space-velocity SPINN evaluation (`eq:gaussian`). -/
noncomputable def gaussianModulatedSpinnEval {d r : ℕ} (a : ℝ → ℝ)
    (S : SeparableANN (1 + d + 3) r) (τ : ℝ) (μ : Fin 3 → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ j : Fin r, S.coordEval a (timeIdx d) j t * (∏ p : Fin d, S.coordEval a (spaceIdx d p) j
    (x p)) * ∏ k : Fin 3, S.coordEval a (velIdx d k) j (v k) * gaussianDecayFactor τ (μ k) (v k)
lemma gaussianModulatedSpinnEval_def {d r : ℕ} (a : ℝ → ℝ) (S : SeparableANN (1 + d + 3) r)
    (τ : ℝ) (μ : Fin 3 → ℝ) : gaussianModulatedSpinnEval a S τ μ = fun t x v ↦ ∑ j : Fin r,
      S.coordEval a (timeIdx d) j t * (∏ p : Fin d, S.coordEval a (spaceIdx d p) j (x p)) *
        ∏ k : Fin 3, S.coordEval a (velIdx d k) j (v k) * gaussianDecayFactor τ (μ k) (v k) := by
  rfl
@[grind =] lemma gaussianModulatedSpinnEval_apply {d r : ℕ} (a : ℝ → ℝ)
    (S : SeparableANN (1 + d + 3) r) (τ : ℝ) (μ : Fin 3 → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin 3)) :
    gaussianModulatedSpinnEval a S τ μ t x v = ∑ j : Fin r, S.coordEval a (timeIdx d) j t *
      (∏ p : Fin d, S.coordEval a (spaceIdx d p) j (x p)) * ∏ k : Fin 3,
        S.coordEval a (velIdx d k) j (v k) * gaussianDecayFactor τ (μ k) (v k) := by rfl
lemma gaussianModulatedSpinnEval_eq_mul_prod {d r : ℕ} (a : ℝ → ℝ)
    (S : SeparableANN (1 + d + 3) r) (τ : ℝ) (μ : Fin 3 → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin 3)) :
    gaussianModulatedSpinnEval a S τ μ t x v =
      spinnTimeSpaceVelEval a S t x v * ∏ k : Fin 3, gaussianDecayFactor τ (μ k) (v k) := by
  rw [gaussianModulatedSpinnEval_apply, spinnTimeSpaceVelEval_eq_sum_prod, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Finset.prod_mul_distrib]; ring
/-- Time-independent phase-space Gaussian-modulated SPINN evaluation on `ℝ^d × ℝ^3`. -/
noncomputable def gaussianModulatedProdEval {d r : ℕ} (a : ℝ → ℝ) (S : SeparableANN (d + 3) r)
    (τ : ℝ) (μ : Fin 3 → ℝ) (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ j : Fin r, (∏ i : Fin d, S.coordEval a (Fin.castAdd 3 i) j (p.1 i)) * ∏ k : Fin 3,
    S.coordEval a (Fin.natAdd d k) j (p.2 k) * gaussianDecayFactor τ (μ k) (p.2 k)
lemma gaussianModulatedProdEval_def {d r : ℕ} (a : ℝ → ℝ) (S : SeparableANN (d + 3) r)
    (τ : ℝ) (μ : Fin 3 → ℝ) : gaussianModulatedProdEval a S τ μ = fun p ↦ ∑ j : Fin r,
      (∏ i : Fin d, S.coordEval a (Fin.castAdd 3 i) j (p.1 i)) * ∏ k : Fin 3,
        S.coordEval a (Fin.natAdd d k) j (p.2 k) * gaussianDecayFactor τ (μ k) (p.2 k) := by rfl
@[grind =] lemma gaussianModulatedProdEval_apply {d r : ℕ} (a : ℝ → ℝ)
    (S : SeparableANN (d + 3) r) (τ : ℝ) (μ : Fin 3 → ℝ)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 3)) :
    gaussianModulatedProdEval a S τ μ p = ∑ j : Fin r,
      (∏ i : Fin d, S.coordEval a (Fin.castAdd 3 i) j (p.1 i)) * ∏ k : Fin 3,
        S.coordEval a (Fin.natAdd d k) j (p.2 k) * gaussianDecayFactor τ (μ k) (p.2 k) := by rfl
lemma gaussianModulatedProdEval_eq_mul_prod {d r : ℕ} (a : ℝ → ℝ) (S : SeparableANN (d + 3) r)
    (τ : ℝ) (μ : Fin 3 → ℝ) (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 3)) :
    gaussianModulatedProdEval a S τ μ p =
      spinnProdEval a S p * ∏ k : Fin 3, gaussianDecayFactor τ (μ k) (p.2 k) := by
  rcases p with ⟨x, v⟩; rw [gaussianModulatedProdEval_apply, spinnProdEval_eq_sum_prod,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Finset.prod_mul_distrib, mul_assoc]
/-- If `a` is `ContDiff ℝ m`, then `(t, x, v) ↦ gaussianModulatedSpinnEval a S τ μ t x v` is
`ContDiff ℝ m`. -/
theorem contDiff_gaussianModulatedSpinnEval {d r : ℕ} {m : WithTop ℕ∞} {a : ℝ → ℝ}
    (ha : ContDiff ℝ m a) (S : SeparableANN (1 + d + 3) r) (τ : ℝ) (μ : Fin 3 → ℝ) :
    ContDiff ℝ m (fun p : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 3) ↦
      gaussianModulatedSpinnEval a S τ μ p.1 p.2.1 p.2.2) := by
  have hgk : ∀ k : Fin 3, ContDiff ℝ m (fun p : ℝ × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin 3) ↦ gaussianDecayFactor τ (μ k) (p.2.2 k)) := fun k ↦
    (contDiff_gaussianDecayFactor τ (μ k)).comp
      ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) k).contDiff.comp
        (contDiff_snd.comp contDiff_snd))
  rw [show (fun p : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 3) ↦
      gaussianModulatedSpinnEval a S τ μ p.1 p.2.1 p.2.2) = fun p ↦
      spinnTimeSpaceVelEval a S p.1 p.2.1 p.2.2 * (gaussianDecayFactor τ (μ 0) (p.2.2 0) *
        gaussianDecayFactor τ (μ 1) (p.2.2 1) * gaussianDecayFactor τ (μ 2) (p.2.2 2))
    from funext fun p ↦ by rw [gaussianModulatedSpinnEval_eq_mul_prod, Fin.prod_univ_three]]
  exact (contDiff_spinnTimeSpaceVelEval ha S).mul (((hgk 0).mul (hgk 1)).mul (hgk 2))
/-- If `a` is continuous, then `gaussianModulatedProdEval a S τ μ` is continuous. -/
theorem continuous_gaussianModulatedProdEval {d r : ℕ} {a : ℝ → ℝ} (ha : Continuous a)
    (S : SeparableANN (d + 3) r) (τ : ℝ) (μ : Fin 3 → ℝ) :
    Continuous (gaussianModulatedProdEval a S τ μ) := by
  rw [funext (gaussianModulatedProdEval_eq_mul_prod a S τ μ)]
  exact (continuous_spinnProdEval ha S).mul (continuous_finsetProd Finset.univ fun k _ ↦
    (contDiff_gaussianDecayFactor (m := 1) τ (μ k)).continuous.comp
      ((continuous_apply k).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd)))
/-- **Preservation of `eq:separable_integral` under Gaussian decay modulation**. -/
theorem velocityMoment_gaussianModulatedSpinnEval_eq {d r : ℕ} (a : ℝ → ℝ)
    (S : SeparableANN (1 + d + 3) r) (τ : ℝ) (μ : Fin 3 → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i₀ i₁ i₂ : ℕ)
    (hint : ∀ j : Fin r, ∀ k : Fin 3, Integrable (fun s : ℝ ↦
      (S.coordEval a (velIdx d k) j s * gaussianDecayFactor τ (μ k) s) *
        s ^ (![i₀, i₁, i₂] k)) volume) :
    velocityMoment i₀ i₁ i₂ (gaussianModulatedSpinnEval a S τ μ t x) =
      ∑ j : Fin r, S.coordEval a (timeIdx d) j t *
        (∏ p : Fin d, S.coordEval a (spaceIdx d p) j (x p)) * ∏ k : Fin 3, ∫ s : ℝ,
          (S.coordEval a (velIdx d k) j s * gaussianDecayFactor τ (μ k) s) *
            s ^ (![i₀, i₁, i₂] k) := by
  rw [funext (gaussianModulatedSpinnEval_apply a S τ μ t x)]
  exact velocityMoment_sum_prod_eq _ _ i₀ i₁ i₂ hint
private lemma abs_tanh_le_one (z : ℝ) : |Real.tanh z| ≤ 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos z),
    div_le_one (Real.cosh_pos z)]
  nlinarith [Real.cosh_sq_sub_sinh_sq z, abs_nonneg (Real.sinh z),
    abs_mul_abs_self (Real.sinh z), Real.cosh_pos z, sq_abs (Real.sinh z)]
private lemma annChain_exists_bound_of_bounded_act {a : ℝ → ℝ} (ha : ∃ M : ℝ, ∀ z, |a z| ≤ M) :
    ∀ {m n : ℕ} (c : ANNChain m n), 2 ≤ c.length → ∃ C : ℝ, 0 ≤ C ∧ ∀ x i, |c.realize a x i| ≤ C
  | _, _, .single _, hc => by simp at hc
  | _, n, .cons (k := k) head (.single L), _ => by
    obtain ⟨M, hM⟩ := ha; have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
    let b : Fin n → ℝ := fun i ↦ (∑ j : Fin k, |L.weight i j| * M) + |L.bias i|
    have hb0 : ∀ i : Fin n, 0 ≤ b i := fun i ↦ add_nonneg (Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (abs_nonneg _) hM0) (abs_nonneg (L.bias i))
    refine ⟨∑ i : Fin n, b i, Finset.sum_nonneg fun i _ ↦ hb0 i, fun x i ↦ ?_⟩
    simp only [ANNChain.realize_cons, ANNChain.realize_single, AffineLayer.eval_apply,
      Matrix.mulVec, dotProduct, multidimAct_apply]
    exact ((abs_add_le _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hM _) (abs_nonneg _))) le_rfl)).trans
      (Finset.single_le_sum (fun i' _ ↦ hb0 i') (Finset.mem_univ i))
  | _, _, .cons head (.cons L₂ tail), _ => by
    obtain ⟨C, hC0, hC⟩ := annChain_exists_bound_of_bounded_act ha (.cons L₂ tail)
      (by simp [ANNChain.length_cons]; have := tail.one_le_length; omega)
    exact ⟨C, hC0, fun x i ↦ hC (multidimAct a (head.eval x)) i⟩
/-- Uniform bound on `Φ.realize a` when the activation `a` is globally bounded and
`2 ≤ Φ.length`. -/
theorem ann_exists_bound_realize_of_bounded_act {a : ℝ → ℝ} (ha : ∃ M : ℝ, ∀ z, |a z| ≤ M)
    (Φ : ANN) (hΦ : 2 ≤ Φ.length) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x i, |Φ.realize a x i| ≤ C :=
  annChain_exists_bound_of_bounded_act ha Φ.chain hΦ
/-- Uniform bound on `S.coordEval a` when `a` is globally bounded and
`∀ i, 2 ≤ (S.body i).length`. -/
theorem separableANN_exists_bound_coordEval_of_bounded_act {d r : ℕ} {a : ℝ → ℝ}
    (ha : ∃ M : ℝ, ∀ z, |a z| ≤ M) (S : SeparableANN d r) (hlen : ∀ i, 2 ≤ (S.body i).length) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i j s, |S.coordEval a i j s| ≤ C := by
  choose Ci hCi0 hCi using fun i : Fin d ↦
    ann_exists_bound_realize_of_bounded_act ha (S.body i) (hlen i)
  refine ⟨∑ i : Fin d, Ci i, Finset.sum_nonneg fun i _ ↦ hCi0 i, fun i j s ↦ ?_⟩
  rw [SeparableANN.coordEval_def, ANN.realizeAt_apply]
  exact (hCi i _ _).trans (Finset.single_le_sum (fun i' _ ↦ hCi0 i') (Finset.mem_univ i))
/-- Product of univariate Gaussian decay factors equals the centered isotropic Gaussian
exponential. -/
theorem prod_gaussianDecayFactor_eq (τ : ℝ) (μ : Fin 3 → ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    (∏ k : Fin 3, gaussianDecayFactor τ (μ k) (v k)) =
      Real.exp (-τ ^ 2 * ‖v - WithLp.toLp 2 μ‖ ^ 2 / 2) := by
  simp only [gaussianDecayFactor_apply, ← Real.exp_sum]; congr 1
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [PiLp.sub_apply, Fin.sum_univ_three, ← Finset.sum_div, ← Finset.mul_sum]
/-- Centered Gaussian upper bound on `|gaussianModulatedSpinnEval a S τ μ t x v|` for bounded
`a` and `∀ i, 2 ≤ (S.body i).length`. -/
theorem abs_gaussianModulatedSpinnEval_le_centered {d r : ℕ} {a : ℝ → ℝ}
    (ha : ∃ M : ℝ, ∀ z, |a z| ≤ M) (S : SeparableANN (1 + d + 3) r)
    (hlen : ∀ i, 2 ≤ (S.body i).length) (τ : ℝ) (μ : Fin 3 → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t x v, |gaussianModulatedSpinnEval a S τ μ t x v| ≤
        C * Real.exp (-τ ^ 2 * ‖v - WithLp.toLp 2 μ‖ ^ 2 / 2) := by
  obtain ⟨B, _, hB⟩ := separableANN_exists_bound_coordEval_of_bounded_act ha S hlen
  refine ⟨(r : ℝ) * B ^ (1 + d + 3), by positivity, fun t x v ↦ ?_⟩
  rw [gaussianModulatedSpinnEval_eq_mul_prod, prod_gaussianDecayFactor_eq, abs_mul,
    abs_of_pos (Real.exp_pos _)]; refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  rw [spinnTimeSpaceVelEval_apply, SeparableANN.eval_def]
  exact ((Finset.abs_sum_le_sum_abs _ _).trans <|
    Finset.sum_le_sum (g := fun _ ↦ B ^ (1 + d + 3)) fun j _ ↦ by
      rw [Finset.abs_prod]
      exact (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ hB i j _).trans_eq
        (by simp)).trans_eq (by simp)
/-- Origin-centered Gaussian upper bound on `|gaussianModulatedSpinnEval a S τ μ t x v|` for
bounded `a` and `∀ i, 2 ≤ (S.body i).length`. -/
theorem abs_gaussianModulatedSpinnEval_le {d r : ℕ} {a : ℝ → ℝ}
    (ha : ∃ M : ℝ, ∀ z, |a z| ≤ M) (S : SeparableANN (1 + d + 3) r)
    (hlen : ∀ i, 2 ≤ (S.body i).length) (τ : ℝ) (μ : Fin 3 → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t x v,
      |gaussianModulatedSpinnEval a S τ μ t x v| ≤ C * Real.exp (-τ ^ 2 * ‖v‖ ^ 2 / 4) := by
  obtain ⟨C₀, hC₀, hbound⟩ := abs_gaussianModulatedSpinnEval_le_centered ha S hlen τ μ
  refine ⟨C₀ * Real.exp (τ ^ 2 * ‖WithLp.toLp 2 μ‖ ^ 2 / 2), by positivity, fun t x v ↦ ?_⟩
  have htri : ‖v‖ ≤ ‖v - WithLp.toLp 2 μ‖ + ‖WithLp.toLp 2 μ‖ := by
    simpa [sub_add_cancel] using norm_add_le (v - WithLp.toLp 2 μ) (WithLp.toLp 2 μ)
  have hsq : ‖v‖ ^ 2 ≤ 2 * ‖v - WithLp.toLp 2 μ‖ ^ 2 + 2 * ‖WithLp.toLp 2 μ‖ ^ 2 := by
    nlinarith [sq_nonneg (‖v - WithLp.toLp 2 μ‖ - ‖WithLp.toLp 2 μ‖), norm_nonneg v]
  have hexp : Real.exp (-τ ^ 2 * ‖v - WithLp.toLp 2 μ‖ ^ 2 / 2) ≤
      Real.exp (τ ^ 2 * ‖WithLp.toLp 2 μ‖ ^ 2 / 2) * Real.exp (-τ ^ 2 * ‖v‖ ^ 2 / 4) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg τ])
  exact (hbound t x v).trans ((mul_le_mul_of_nonneg_left hexp hC₀).trans_eq (by ring))
private lemma continuous_gaussianModulatedSpinnEval_vel {d r : ℕ} {a : ℝ → ℝ}
    (ha : Continuous a) (S : SeparableANN (1 + d + 3) r) (τ : ℝ) (μ : Fin 3 → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Continuous (gaussianModulatedSpinnEval a S τ μ t x) := by
  rw [funext (gaussianModulatedSpinnEval_apply a S τ μ t x)]
  exact continuous_finsetSum Finset.univ fun j _ ↦ continuous_const.mul
    (continuous_finsetProd Finset.univ fun k _ ↦ (((continuous_apply j).comp ((S.body
      (velIdx d k)).continuous_realizeAt ha (S.body_inDim _) (S.body_outDim _))).comp
      (continuous_pi fun _ ↦ PiLp.continuous_apply 2 _ k)).mul ((contDiff_gaussianDecayFactor
        (m := 1) τ (μ k)).continuous.comp (PiLp.continuous_apply 2 _ k)))
private lemma integrable_exp_neg_sq_dom {F : EuclideanSpace ℝ (Fin 3) → ℝ} (hF : Continuous F)
    (C : ℝ) {c : ℝ} (hc : 0 < c) (p : ℝ)
    (hle : ∀ v, ‖F v‖ ≤ C * ((1 + ‖v‖ ^ 2) ^ p * Real.exp (-c * ‖v‖ ^ 2))) :
    Integrable F volume :=
  ((integrable_rpow_norm_rexp_neg_mul_sq (d := 3) hc p).const_mul C).mono'
    hF.aestronglyMeasurable (.of_forall hle)
/-- Global $L^1(\mathbb{R}^3_v)$ integrability of `gaussianModulatedSpinnEval a S τ μ t x` for
continuous bounded `a`, `τ ≠ 0`, and `∀ i, 2 ≤ (S.body i).length`. -/
theorem gaussianModulatedSpinnEval_integrable {d r : ℕ} {a : ℝ → ℝ} (ha_cont : Continuous a)
    (ha_bdd : ∃ M : ℝ, ∀ z, |a z| ≤ M) (S : SeparableANN (1 + d + 3) r)
    (hlen : ∀ i, 2 ≤ (S.body i).length) {τ : ℝ} (hτ : τ ≠ 0) (μ : Fin 3 → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (gaussianModulatedSpinnEval a S τ μ t x) volume := by
  obtain ⟨C, _, hle⟩ := abs_gaussianModulatedSpinnEval_le ha_bdd S hlen τ μ
  exact integrable_exp_neg_sq_dom (continuous_gaussianModulatedSpinnEval_vel ha_cont S τ μ t x) C
    (by positivity : 0 < τ ^ 2 / 4) 0 fun v ↦ by
      simpa [Real.rpow_zero, Real.norm_eq_abs, show -(τ ^ 2 / 4) * ‖v‖ ^ 2 = -τ ^ 2 * ‖v‖ ^ 2 / 4
        by ring] using hle t x v
/-- Global $L^2(\mathbb{R}^3_v)$ integrability of `(gaussianModulatedSpinnEval a S τ μ t x v) ^ 2`
for continuous bounded `a`, `τ ≠ 0`, and `∀ i, 2 ≤ (S.body i).length`. -/
theorem gaussianModulatedSpinnEval_integrable_sq {d r : ℕ} {a : ℝ → ℝ} (ha_cont : Continuous a)
    (ha_bdd : ∃ M : ℝ, ∀ z, |a z| ≤ M) (S : SeparableANN (1 + d + 3) r)
    (hlen : ∀ i, 2 ≤ (S.body i).length) {τ : ℝ} (hτ : τ ≠ 0) (μ : Fin 3 → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun v ↦ gaussianModulatedSpinnEval a S τ μ t x v ^ 2) volume := by
  obtain ⟨C, _, hle⟩ := abs_gaussianModulatedSpinnEval_le ha_bdd S hlen τ μ
  refine integrable_exp_neg_sq_dom ((continuous_gaussianModulatedSpinnEval_vel ha_cont S τ μ t
    x).pow 2) (C ^ 2) (by positivity : 0 < τ ^ 2 / 2) 0 fun v ↦ ?_
  have hsq : gaussianModulatedSpinnEval a S τ μ t x v ^ 2 ≤
      (C * Real.exp (-τ ^ 2 * ‖v‖ ^ 2 / 4)) ^ 2 :=
    sq_abs (gaussianModulatedSpinnEval a S τ μ t x v) ▸
      pow_le_pow_left₀ (abs_nonneg _) (hle t x v) 2
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.rpow_zero, one_mul]
  refine hsq.trans_eq ?_; rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
/-- Global integrability of `bgkWeight v * gaussianModulatedSpinnEval a S τ μ t x v` over
$\mathbb{R}^3_v$ for continuous bounded `a`, `τ ≠ 0`, and `∀ i, 2 ≤ (S.body i).length`. -/
theorem gaussianModulatedSpinnEval_integrable_bgkWeight {d r : ℕ} {a : ℝ → ℝ}
    (ha_cont : Continuous a) (ha_bdd : ∃ M : ℝ, ∀ z, |a z| ≤ M) (S : SeparableANN (1 + d + 3) r)
    (hlen : ∀ i, 2 ≤ (S.body i).length) {τ : ℝ} (hτ : τ ≠ 0) (μ : Fin 3 → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun v ↦ bgkWeight v * gaussianModulatedSpinnEval a S τ μ t x v) volume := by
  obtain ⟨C, _, hle⟩ := abs_gaussianModulatedSpinnEval_le ha_bdd S hlen τ μ
  refine integrable_exp_neg_sq_dom (continuous_bgkWeight.mul
    (continuous_gaussianModulatedSpinnEval_vel ha_cont S τ μ t x)) C
    (by positivity : 0 < τ ^ 2 / 4) 1 fun v ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (bgkWeight_pos v), bgkWeight_apply, Real.rpow_one,
    show -(τ ^ 2 / 4) * ‖v‖ ^ 2 = -τ ^ 2 * ‖v‖ ^ 2 / 4 by ring]
  exact (mul_le_mul_of_nonneg_left (hle t x v) (by positivity)).trans_eq (by ring)
/-- Joint $L^1$, $L^2$, and `bgkWeight`-weighted integrability over $\mathbb{R}^3_v$ for standard
activations `Real.sigmoid`, `Real.tanh`, and `fun z ↦ Real.sin (w₀ * z)`. -/
theorem gaussianModulatedSpinnEval_integrable_standard_acts {d r : ℕ}
    (S : SeparableANN (1 + d + 3) r) (hlen : ∀ i, 2 ≤ (S.body i).length) {τ : ℝ} (hτ : τ ≠ 0)
    (μ : Fin 3 → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (w₀ : ℝ) :
    ∀ a ∈ ({Real.sigmoid, Real.tanh, fun z ↦ Real.sin (w₀ * z)} : Set (ℝ → ℝ)),
      Integrable (gaussianModulatedSpinnEval a S τ μ t x) volume ∧
      Integrable (fun v ↦ gaussianModulatedSpinnEval a S τ μ t x v ^ 2) volume ∧
      Integrable (fun v ↦ bgkWeight v * gaussianModulatedSpinnEval a S τ μ t x v) volume := by
  have hrun : ∀ {a : ℝ → ℝ}, Continuous a → (∃ M : ℝ, ∀ z, |a z| ≤ M) →
      Integrable (gaussianModulatedSpinnEval a S τ μ t x) volume ∧
      Integrable (fun v ↦ gaussianModulatedSpinnEval a S τ μ t x v ^ 2) volume ∧
      Integrable (fun v ↦ bgkWeight v * gaussianModulatedSpinnEval a S τ μ t x v) volume :=
    fun hc hb ↦ ⟨gaussianModulatedSpinnEval_integrable hc hb S hlen hτ μ t x,
      gaussianModulatedSpinnEval_integrable_sq hc hb S hlen hτ μ t x,
      gaussianModulatedSpinnEval_integrable_bgkWeight hc hb S hlen hτ μ t x⟩
  rintro a (rfl | rfl | rfl)
  · exact hrun (contDiff_sigmoid' (k := 1)).continuous
      ⟨1, fun z ↦ (abs_of_pos (Real.sigmoid_pos z)).symm ▸ Real.sigmoid_le_one z⟩
  · exact hrun (contDiff_tanh (k := 1)).continuous ⟨1, abs_tanh_le_one⟩
  · exact hrun (Real.continuous_sin.comp (continuous_const.mul continuous_id))
      ⟨1, fun z ↦ Real.abs_sin_le_one (w₀ * z)⟩
private lemma integrable_pow_mul_gaussianDecayFactor {τ : ℝ} (hτ : τ ≠ 0) (μ : ℝ) (m : ℕ) :
    Integrable (fun s : ℝ ↦ |s| ^ m * gaussianDecayFactor τ μ s) volume := by
  have h1d := ((PiLp.volume_preserving_toLp (Fin 1)).comp
    (volume_preserving_funUnique (Fin 1) ℝ).symm).integrable_comp_of_integrable
      (integrable_rpow_norm_rexp_neg_mul_sq (d := 1) (a := τ ^ 2 / 4) (by positivity) m)
  refine (h1d.const_mul (Real.exp (τ ^ 2 * μ ^ 2 / 2))).mono'
    ((continuous_abs.pow m).mul (contDiff_gaussianDecayFactor (m := 1) τ
      μ).continuous).aestronglyMeasurable (.of_forall fun s ↦ ?_)
  have hnorm : ‖WithLp.toLp 2 (uniqueElim s : Fin 1 → ℝ)‖ ^ 2 = s ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]; simp
  have hs1 : |s| ^ m ≤ (1 + s ^ 2) ^ m := pow_le_pow_left₀ (abs_nonneg s)
    (by nlinarith [sq_nonneg (|s| - 1 / 2), sq_abs s]) m
  have hgauss : gaussianDecayFactor τ μ s ≤
      Real.exp (τ ^ 2 * μ ^ 2 / 2) * Real.exp (-(τ ^ 2 / 4) * s ^ 2) := by
    rw [gaussianDecayFactor_apply, ← Real.exp_add]; exact Real.exp_le_exp.mpr
      (by have hsq : s ^ 2 ≤ 2 * (s - μ) ^ 2 + 2 * μ ^ 2 := by nlinarith [sq_nonneg (s - 2 * μ)]
          nlinarith [sq_nonneg τ])
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg s) m)
    (gaussianDecayFactor_pos τ μ s).le)]
  refine (mul_le_mul hs1 hgauss (gaussianDecayFactor_pos τ μ s).le (by positivity)).trans_eq ?_
  simp only [Function.comp_apply, MeasurableEquiv.funUnique_symm_apply, hnorm, Real.rpow_natCast]
  ring
/-- Unconditional separable factorization of velocity moments of
`gaussianModulatedSpinnEval a S τ μ t x` for continuous bounded `a`, `τ ≠ 0`, and
`∀ i, 2 ≤ (S.body i).length`. -/
theorem velocityMoment_gaussianModulatedSpinnEval_eq_of_bounded {d r : ℕ} {a : ℝ → ℝ}
    (ha_cont : Continuous a) (ha_bdd : ∃ M : ℝ, ∀ z, |a z| ≤ M)
    (S : SeparableANN (1 + d + 3) r) (hlen : ∀ i, 2 ≤ (S.body i).length) {τ : ℝ}
    (hτ : τ ≠ 0) (μ : Fin 3 → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (i₀ i₁ i₂ : ℕ) :
    velocityMoment i₀ i₁ i₂ (gaussianModulatedSpinnEval a S τ μ t x) =
      ∑ j : Fin r, S.coordEval a (timeIdx d) j t *
        (∏ p : Fin d, S.coordEval a (spaceIdx d p) j (x p)) * ∏ k : Fin 3, ∫ s : ℝ,
          (S.coordEval a (velIdx d k) j s * gaussianDecayFactor τ (μ k) s) *
            s ^ (![i₀, i₁, i₂] k) := by
  refine velocityMoment_gaussianModulatedSpinnEval_eq a S τ μ t x i₀ i₁ i₂ fun j k ↦ ?_
  obtain ⟨B, _, hB⟩ := separableANN_exists_bound_coordEval_of_bounded_act ha_bdd S hlen
  have hcont : Continuous (fun s : ℝ ↦ (S.coordEval a (velIdx d k) j s *
      gaussianDecayFactor τ (μ k) s) * s ^ (![i₀, i₁, i₂] k)) :=
    ((((continuous_apply j).comp ((S.body (velIdx d k)).continuous_realizeAt ha_cont
      (S.body_inDim _) (S.body_outDim _))).comp (continuous_pi fun _ ↦ continuous_id)).mul
      (contDiff_gaussianDecayFactor (m := 1) τ (μ k)).continuous).mul (continuous_pow _)
  refine ((integrable_pow_mul_gaussianDecayFactor hτ (μ k) (![i₀, i₁, i₂] k)).const_mul B).mono'
    hcont.aestronglyMeasurable (.of_forall fun s ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (gaussianDecayFactor_pos τ (μ k) s), abs_pow]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hB (velIdx d k) j s)
    (gaussianDecayFactor_pos τ (μ k) s).le) (pow_nonneg (abs_nonneg s) _)).trans_eq (by ring)
private lemma prod_gaussianDecayFactor_pos (τ : ℝ) (μ : Fin 3 → ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) : 0 < ∏ k : Fin 3, gaussianDecayFactor τ (μ k) (v k) :=
  Finset.prod_pos fun k _ ↦ gaussianDecayFactor_pos τ (μ k) (v k)
private lemma prod_gaussianDecayFactor_le_one (τ : ℝ) (μ : Fin 3 → ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) : (∏ k : Fin 3, gaussianDecayFactor τ (μ k) (v k)) ≤ 1 :=
  (Finset.prod_le_prod₀ (fun k _ ↦ (gaussianDecayFactor_pos τ (μ k) (v k)).le)
    fun k _ ↦ gaussianDecayFactor_le_one τ (μ k) (v k)).trans_eq Finset.prod_const_one
/-- **Gaussian-Modulated Compact Uniform UAT** on `Ω ×ˢ C`. -/
theorem gaussianModulated_universal_approx_compact_prod {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {C : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : IsCompact Ω) (hC : IsCompact C) (τ : ℝ) (μ : Fin 3 → ℝ)
    {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 3) → ℝ}
    (hg : ContinuousOn g (Ω ×ˢ C)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (r : ℕ) (S : SeparableANN (d + 3) r), (∀ i, (S.body i).length = 2) ∧
      ∀ p ∈ Ω ×ˢ C, |gaussianModulatedProdEval Real.sigmoid S τ μ p - g p| < ε := by
  let G : EuclideanSpace ℝ (Fin 3) → ℝ := fun v ↦ ∏ k : Fin 3, gaussianDecayFactor τ (μ k) (v k)
  have hG_cont : Continuous G := continuous_finsetProd Finset.univ fun k _ ↦
    (contDiff_gaussianDecayFactor (m := 1) τ (μ k)).continuous.comp (PiLp.continuous_apply 2 _ k)
  let φ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 3) → ℝ := fun p ↦ g p / G p.2
  have hφ : ContinuousOn φ (Ω ×ˢ C) := hg.div (hG_cont.comp continuous_snd).continuousOn
    fun p _ ↦ (prod_gaussianDecayFactor_pos τ μ p.2).ne'
  obtain ⟨r, S, hlen, happrox⟩ :=
    spinn_universal_approx_compact_prod (Nat.add_pos_right d (by norm_num : 0 < 3)) hΩ hC hφ hε
  refine ⟨r, S, hlen, fun p hp ↦ ?_⟩
  have hGpos := prod_gaussianDecayFactor_pos τ μ p.2
  rw [gaussianModulatedProdEval_eq_mul_prod,
    show spinnProdEval Real.sigmoid S p * G p.2 - g p = (spinnProdEval Real.sigmoid S p - φ p) *
      G p.2 from by dsimp only [φ]; rw [sub_mul, div_mul_cancel₀ _ hGpos.ne'], abs_mul,
    abs_of_pos hGpos]
  exact (mul_lt_mul_of_pos_right (happrox p hp) hGpos).trans_le
    ((mul_le_mul_of_nonneg_left (prod_gaussianDecayFactor_le_one τ μ p.2) hε.le).trans_eq
      (mul_one ε))
/-- **Gaussian-Modulated $L^2(\Omega \times C)$ UAT** on `Ω ×ˢ C`. -/
theorem gaussianModulated_universal_approx_L2_prod {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {C : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : IsCompact Ω) (hC : IsCompact C) (τ : ℝ) (μ : Fin 3 → ℝ)
    {f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ω ×ˢ C))) {ε : ℝ} (hε : 0 < ε) :
    ∃ (r : ℕ) (S : SeparableANN (d + 3) r), (∀ i, (S.body i).length = 2) ∧
      eLpNorm (fun p ↦ f p - gaussianModulatedProdEval Real.sigmoid S τ μ p) 2
        (volume.restrict (Ω ×ˢ C)) < ENNReal.ofReal ε ∧
      Real.sqrt (∫ p in Ω ×ˢ C,
        (f p - gaussianModulatedProdEval Real.sigmoid S τ μ p) ^ 2) < ε := by
  let μ₀ := volume.restrict (Ω ×ˢ C)
  let G : EuclideanSpace ℝ (Fin 3) → ℝ := fun v ↦ ∏ k : Fin 3, gaussianDecayFactor τ (μ k) (v k)
  have hG_cont : Continuous G := continuous_finsetProd Finset.univ fun k _ ↦
    (contDiff_gaussianDecayFactor (m := 1) τ (μ k)).continuous.comp (PiLp.continuous_apply 2 _ k)
  have hinv_cont : Continuous (fun v ↦ (G v)⁻¹) :=
    hG_cont.inv₀ fun v ↦ (prod_gaussianDecayFactor_pos τ μ v).ne'
  obtain ⟨B, hB⟩ := hC.exists_bound_of_continuousOn hinv_cont.continuousOn
  let φ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 3) → ℝ := fun p ↦ f p * (G p.2)⁻¹
  have hφ : MemLp φ 2 μ₀ := hf.of_le_mul (hf.aestronglyMeasurable.mul
    (hinv_cont.comp continuous_snd).aestronglyMeasurable) <|
    ae_restrict_of_forall_mem (hΩ.prod hC).isClosed.measurableSet fun p hp ↦ by
      rw [Real.norm_eq_abs, abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hB p.2 hp.2)
        (norm_nonneg (f p))
  obtain ⟨r, S, hlen, heLp, hsqrt⟩ := spinn_universal_approx_L2_prod
    (Nat.add_pos_right d (by norm_num : 0 < 3)) hΩ hC hφ hε
  have hD_aesm : AEStronglyMeasurable (fun p ↦
      f p - gaussianModulatedProdEval Real.sigmoid S τ μ p) μ₀ :=
    hf.aestronglyMeasurable.sub (continuous_gaussianModulatedProdEval
      (contDiff_sigmoid' (k := 1)).continuous S τ μ).aestronglyMeasurable
  have hpt : ∀ p, ‖f p - gaussianModulatedProdEval Real.sigmoid S τ μ p‖ ≤
      ‖φ p - spinnProdEval Real.sigmoid S p‖ := fun p ↦ by
    have hGpos := prod_gaussianDecayFactor_pos τ μ p.2
    rw [gaussianModulatedProdEval_eq_mul_prod, show f p - spinnProdEval Real.sigmoid S p * G p.2 =
      (φ p - spinnProdEval Real.sigmoid S p) * G p.2 from by
        dsimp only [φ]; rw [sub_mul, mul_assoc, inv_mul_cancel₀ hGpos.ne', mul_one],
      Real.norm_eq_abs, abs_mul, abs_of_pos hGpos]
    exact mul_le_of_le_one_right (abs_nonneg _) (prod_gaussianDecayFactor_le_one τ μ p.2)
  have hlt : eLpNorm (fun p ↦ f p - gaussianModulatedProdEval Real.sigmoid S τ μ p) 2 μ₀ <
      ENNReal.ofReal ε := (eLpNorm_mono_ae hD_aesm (.of_forall hpt)).trans_lt heLp
  have : IsFiniteMeasure μ₀ := ⟨by
    simpa [μ₀, Measure.restrict_apply_univ] using (hΩ.prod hC).measure_lt_top⟩
  have hS_cont := continuous_spinnProdEval (contDiff_sigmoid' (k := 1)).continuous S
  obtain ⟨M, hM⟩ := (hΩ.prod hC).exists_bound_of_continuousOn hS_cont.continuousOn
  have hdiff_mem : MemLp (fun p ↦ φ p - spinnProdEval Real.sigmoid S p) 2 μ₀ :=
    hφ.sub (MemLp.of_bound hS_cont.aestronglyMeasurable M
      (ae_restrict_of_forall_mem (hΩ.prod hC).isClosed.measurableSet hM))
  refine ⟨r, S, hlen, hlt, (Real.sqrt_le_sqrt <| integral_mono_of_nonneg
    (.of_forall fun _ ↦ sq_nonneg _) hdiff_mem.integrable_sq (.of_forall fun p ↦ by
      simpa [Real.norm_eq_abs] using pow_le_pow_left₀ (norm_nonneg _) (hpt p) 2)).trans_lt hsqrt⟩
/-- Toy regression MSE loss $\mathcal{L}_{\mathrm{MSE}}$ (`eq:l2`, line 478) on `(-10, 10)`. -/
noncomputable def gaussianToyMseLoss (gθ : ℝ → ℝ) : ℝ := (1 / 20 : ℝ) *
  ∫ v in (-10 : ℝ)..10, (gθ v - (Real.sqrt (2 * Real.pi))⁻¹ * gaussianDecayFactor 1 0 v) ^ 2
lemma gaussianToyMseLoss_def : gaussianToyMseLoss = fun gθ ↦ (1 / 20 : ℝ) * ∫ v in (-10 : ℝ)..10,
    (gθ v - (Real.sqrt (2 * Real.pi))⁻¹ * gaussianDecayFactor 1 0 v) ^ 2 := by rfl
@[grind =] lemma gaussianToyMseLoss_apply (gθ : ℝ → ℝ) : gaussianToyMseLoss gθ = (1 / 20 : ℝ) *
    ∫ v in (-10 : ℝ)..10,
      (gθ v - (Real.sqrt (2 * Real.pi))⁻¹ * gaussianDecayFactor 1 0 v) ^ 2 := by rfl
lemma gaussianToyMseLoss_nonneg (gθ : ℝ → ℝ) : 0 ≤ gaussianToyMseLoss gθ :=
  mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _)
/-- Zero-loss characterization of `gaussianToyMseLoss` as a.e. equality on `Set.Ioc (-10) 10`. -/
theorem gaussianToyMseLoss_eq_zero_iff_ae {gθ : ℝ → ℝ} (hint : IntervalIntegrable (fun v ↦
      (gθ v - (Real.sqrt (2 * Real.pi))⁻¹ * gaussianDecayFactor 1 0 v) ^ 2) volume (-10) 10) :
    gaussianToyMseLoss gθ = 0 ↔ ∀ᵐ v ∂volume.restrict (Set.Ioc (-10 : ℝ) 10),
      gθ v = (Real.sqrt (2 * Real.pi))⁻¹ * gaussianDecayFactor 1 0 v := by
  rw [gaussianToyMseLoss_apply, mul_eq_zero, or_iff_right (by norm_num),
    intervalIntegral.integral_of_le (by norm_num : (-10 : ℝ) ≤ 10),
    integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint.1]
  exact ⟨fun hae ↦ hae.mono fun _ hv ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp hv),
    fun hae ↦ hae.mono fun _ hv ↦ by simp [hv]⟩
/-- Pointwise zero-loss characterization of `gaussianToyMseLoss` on `Set.Icc (-10) 10` for
functions continuous on `Set.Icc (-10) 10`. -/
theorem gaussianToyMseLoss_eq_zero_iff_continuousOn {gθ : ℝ → ℝ}
    (hgθ : ContinuousOn gθ (Set.Icc (-10 : ℝ) 10)) :
    gaussianToyMseLoss gθ = 0 ↔ ∀ v ∈ Set.Icc (-10 : ℝ) 10,
      gθ v = (Real.sqrt (2 * Real.pi))⁻¹ * gaussianDecayFactor 1 0 v := by
  let target : ℝ → ℝ := fun v ↦ (Real.sqrt (2 * Real.pi))⁻¹ * gaussianDecayFactor 1 0 v
  have htc : Continuous target :=
    continuous_const.mul (contDiff_gaussianDecayFactor (m := 1) 1 0).continuous
  rw [gaussianToyMseLoss_eq_zero_iff_ae
    (((hgθ.sub htc.continuousOn).pow 2).intervalIntegrable_of_Icc (by norm_num))]
  refine ⟨fun hae ↦ ?_, fun h ↦
    ae_restrict_of_forall_mem measurableSet_Ioc fun v hv ↦ h v (Set.Ioc_subset_Icc_self hv)⟩
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc] at hae
  exact Measure.eqOn_of_ae_eq hae hgθ htc.continuousOn
    (by rw [interior_Icc, closure_Ioo (by norm_num)])
end GaussianDecay
/-! ### Part 3: Relative Loss (`eq:relative_loss`), Section 4 Metrics, and 1D Smooth Witness -/
section RelativeLossAndSection4
/-- Stop-gradient inverse-scale weight $w(z) = 1 / (\lvert f_\theta(z) \rvert + \epsilon)$. -/
noncomputable def relativeStopGradWeight {Z : Type*} (eps : ℝ) (fθ : Z → ℝ) (z : Z) : ℝ :=
  1 / (|fθ z| + eps)
lemma relativeStopGradWeight_def {Z : Type*} (eps : ℝ) (fθ : Z → ℝ) :
    relativeStopGradWeight eps fθ = fun z ↦ 1 / (|fθ z| + eps) := by rfl
@[simp, grind =] lemma relativeStopGradWeight_apply {Z : Type*} (eps : ℝ) (fθ : Z → ℝ) (z : Z) :
    relativeStopGradWeight eps fθ z = 1 / (|fθ z| + eps) := by rfl
lemma relativeStopGradWeight_pos {Z : Type*} {eps : ℝ} (heps : 0 < eps) (fθ : Z → ℝ) (z : Z) :
    0 < relativeStopGradWeight eps fθ z := (relativeStopGradWeight_apply eps fθ z).symm ▸
  div_pos zero_lt_one (add_pos_of_nonneg_of_pos (abs_nonneg _) heps)
lemma relativeStopGradWeight_le_inv {Z : Type*} {eps : ℝ} (heps : 0 < eps) (fθ : Z → ℝ) (z : Z) :
    relativeStopGradWeight eps fθ z ≤ 1 / eps := (relativeStopGradWeight_apply eps fθ z).symm ▸
  one_div_le_one_div_of_le heps (le_add_of_nonneg_left (abs_nonneg _))
/-- Antitonicity of `relativeStopGradWeight eps fθ` in `|fθ z|` for `0 < eps`. -/
theorem relativeStopGradWeight_anti {Z : Type*} {eps : ℝ} (heps : 0 < eps) (fθ : Z → ℝ)
    {z₁ z₂ : Z} (h : |fθ z₁| ≤ |fθ z₂|) :
    relativeStopGradWeight eps fθ z₂ ≤ relativeStopGradWeight eps fθ z₁ := by
  rw [relativeStopGradWeight_apply, relativeStopGradWeight_apply]
  exact one_div_le_one_div_of_le (add_pos_of_nonneg_of_pos (abs_nonneg _) heps) (by linarith)
/-- Relative weighted $L^2$ loss (`eq:relative_loss`). -/
noncomputable def relativeWeightedLoss {Z U : Type*} [MeasurableSpace Z] (μ : Measure Z)
    (w N : U → Z → ℝ) (θ : U) : ℝ := ∫ z, (w θ z * N θ z) ^ 2 ∂μ
lemma relativeWeightedLoss_def {Z U : Type*} [MeasurableSpace Z] (μ : Measure Z)
    (w N : U → Z → ℝ) : relativeWeightedLoss μ w N = fun θ ↦ ∫ z, (w θ z * N θ z) ^ 2 ∂μ := by rfl
@[simp, grind =] lemma relativeWeightedLoss_apply {Z U : Type*} [MeasurableSpace Z]
    (μ : Measure Z) (w N : U → Z → ℝ) (θ : U) :
    relativeWeightedLoss μ w N θ = ∫ z, (w θ z * N θ z) ^ 2 ∂μ := by rfl
/-- Identification of `relativeWeightedLoss` with the `p = 2` weighted `pinnLpComponentLoss`. -/
theorem relativeWeightedLoss_eq_pinnLpComponentLoss {Z U : Type*} [MeasurableSpace Z]
    (μ : Measure Z) (w N : U → Z → ℝ) (θ : U) :
    relativeWeightedLoss μ w N θ = pinnLpComponentLoss μ 2 (fun u z ↦ w u z * N u z) θ := by
  rw [relativeWeightedLoss_apply, pinnLpComponentLoss_apply]
  exact integral_congr_ae (.of_forall fun z ↦ by
    dsimp only; rw [Real.norm_eq_abs, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      sq_abs])
lemma relativeWeightedLoss_nonneg {Z U : Type*} [MeasurableSpace Z] (μ : Measure Z)
    (w N : U → Z → ℝ) (θ : U) : 0 ≤ relativeWeightedLoss μ w N θ := by
  rw [relativeWeightedLoss_apply]; exact integral_nonneg fun _ ↦ sq_nonneg _
/-- `relativeWeightedLoss` vanishes when `N θ z = 0` holds `μ`-almost everywhere. -/
theorem relativeWeightedLoss_eq_zero_of_ae_zero {Z U : Type*} [MeasurableSpace Z]
    (μ : Measure Z) (w N : U → Z → ℝ) (θ : U) (hzero : ∀ᵐ z ∂μ, N θ z = 0) :
    relativeWeightedLoss μ w N θ = 0 := by
  have hae : (fun z ↦ (w θ z * N θ z) ^ 2) =ᵐ[μ] fun _ ↦ 0 := hzero.mono fun z hz ↦ by simp [hz]
  rw [relativeWeightedLoss_apply, integral_congr_ae hae, integral_zero]
/-- For `Integrable (fun z ↦ (w θ z * N θ z) ^ 2) μ` and `μ`-a.e. nonzero weights `w θ`,
`relativeWeightedLoss` vanishes iff `N θ = 0` `μ`-a.e. -/
theorem relativeWeightedLoss_eq_zero_iff {Z U : Type*} [MeasurableSpace Z]
    (μ : Measure Z) (w N : U → Z → ℝ) (θ : U)
    (hint : Integrable (fun z ↦ (w θ z * N θ z) ^ 2) μ) (hw : ∀ᵐ z ∂μ, w θ z ≠ 0) :
    relativeWeightedLoss μ w N θ = 0 ↔ ∀ᵐ z ∂μ, N θ z = 0 := by
  rw [relativeWeightedLoss_apply, integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint]
  refine ⟨fun hae ↦ ?_, fun hae ↦ by filter_upwards [hae] with z hz; simp [hz]⟩
  filter_upwards [hae, hw] with z hz hzw
  exact (mul_eq_zero.mp (sq_eq_zero_iff.mp hz)).resolve_left hzw
/-- For `0 < eps` and integrable squared residual, the stop-gradient relative weighted loss
vanishes iff `N θ = 0` `μ`-a.e. -/
theorem relativeWeightedLoss_stopGrad_eq_zero_iff {Z U : Type*} [MeasurableSpace Z]
    (μ : Measure Z) {eps : ℝ} (heps : 0 < eps) (fθ N : U → Z → ℝ) (θ : U)
    (hint : Integrable (fun z ↦ (relativeStopGradWeight eps (fθ θ) z * N θ z) ^ 2) μ) :
    relativeWeightedLoss μ (fun u z ↦ relativeStopGradWeight eps (fθ u) z) N θ = 0 ↔
      ∀ᵐ z ∂μ, N θ z = 0 :=
  relativeWeightedLoss_eq_zero_iff μ (fun u z ↦ relativeStopGradWeight eps (fθ u) z) N θ hint
    (.of_forall fun z ↦ (relativeStopGradWeight_pos heps (fθ θ) z).ne')
/-- Regularized velocity relative $L^2$ grid error
$\Vert u_{\mathrm{true}} - u_{\mathrm{pred}}\Vert_2 / (\Vert u_{\mathrm{true}}\Vert_2 + 1)$, which
remains well-defined when $u_{\mathrm{true}} = 0$. -/
noncomputable def paperVelocityRelL2Error {ι : Type*} [Fintype ι] (uTrue uPred : ι → ℝ) : ℝ :=
  NumericalAnalysis.l2GridNorm (uTrue - uPred) / (NumericalAnalysis.l2GridNorm uTrue + 1)
lemma paperVelocityRelL2Error_def {ι : Type*} [Fintype ι] :
    (paperVelocityRelL2Error : (ι → ℝ) → (ι → ℝ) → ℝ) = fun uTrue uPred ↦
      NumericalAnalysis.l2GridNorm (uTrue - uPred) /
        (NumericalAnalysis.l2GridNorm uTrue + 1) := by rfl
@[simp, grind =] lemma paperVelocityRelL2Error_apply {ι : Type*} [Fintype ι]
    (uTrue uPred : ι → ℝ) : paperVelocityRelL2Error uTrue uPred =
      NumericalAnalysis.l2GridNorm (uTrue - uPred) /
        (NumericalAnalysis.l2GridNorm uTrue + 1) := by rfl
lemma paperVelocityRelL2Error_nonneg {ι : Type*} [Fintype ι] (uTrue uPred : ι → ℝ) :
    0 ≤ paperVelocityRelL2Error uTrue uPred := div_nonneg (NumericalAnalysis.l2GridNorm_nonneg _)
      (by linarith [NumericalAnalysis.l2GridNorm_nonneg uTrue])
@[grind =] lemma paperVelocityRelL2Error_self {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    paperVelocityRelL2Error u u = 0 := by simp [paperVelocityRelL2Error_apply]
lemma paperVelocityRelL2Error_zero_true {ι : Type*} [Fintype ι] (uPred : ι → ℝ) :
    paperVelocityRelL2Error (0 : ι → ℝ) uPred = NumericalAnalysis.l2GridNorm uPred := by
  simp [paperVelocityRelL2Error_apply]
/-- `paperVelocityRelL2Error uTrue uPred = 0` holds iff `uPred = uTrue`. -/
theorem paperVelocityRelL2Error_eq_zero_iff {ι : Type*} [Fintype ι] (uTrue uPred : ι → ℝ) :
    paperVelocityRelL2Error uTrue uPred = 0 ↔ uPred = uTrue := by
  have hden : 0 < NumericalAnalysis.l2GridNorm uTrue + 1 := by
    linarith [NumericalAnalysis.l2GridNorm_nonneg uTrue]
  rw [paperVelocityRelL2Error_apply, div_eq_zero_iff, or_iff_left hden.ne',
    NumericalAnalysis.l2GridNorm_eq_zero_iff, sub_eq_zero, eq_comm]
/-- When `uTrue ≠ 0`, `paperVelocityRelL2Error uTrue uPred` is bounded above by
`NumericalAnalysis.relativeL2Error uTrue uPred`. -/
theorem paperVelocityRelL2Error_le_relativeL2Error {ι : Type*} [Fintype ι]
    {uTrue : ι → ℝ} (hu : uTrue ≠ 0) (uPred : ι → ℝ) :
    paperVelocityRelL2Error uTrue uPred ≤ NumericalAnalysis.relativeL2Error uTrue uPred := by
  have hpos := (NumericalAnalysis.l2GridNorm_pos_iff uTrue).mpr hu
  rw [paperVelocityRelL2Error_apply, NumericalAnalysis.relativeL2Error_def]
  exact div_le_div_of_nonneg_left (NumericalAnalysis.l2GridNorm_nonneg _) hpos (by linarith)
/-- Macroscopic relative $L^2$ grid error, equal to `NumericalAnalysis.relativeL2Error`. -/
noncomputable def macroscopicRelL2Error {ι : Type*} [Fintype ι] (uTrue uPred : ι → ℝ) : ℝ :=
  NumericalAnalysis.relativeL2Error uTrue uPred
lemma macroscopicRelL2Error_def {ι : Type*} [Fintype ι] (uTrue uPred : ι → ℝ) :
    macroscopicRelL2Error uTrue uPred = NumericalAnalysis.relativeL2Error uTrue uPred := by rfl
@[simp, grind =] lemma macroscopicRelL2Error_apply {ι : Type*} [Fintype ι] (uTrue uPred : ι → ℝ) :
    macroscopicRelL2Error uTrue uPred = NumericalAnalysis.relativeL2Error uTrue uPred := by rfl
/-- Smooth 1D initial density profile `1 + 0.5 * Real.sin (2 * Real.pi * x 0)`. -/
noncomputable def smooth1DRho0 (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  1 + 0.5 * Real.sin (2 * Real.pi * x 0)
lemma smooth1DRho0_def : smooth1DRho0 = fun x ↦ 1 + 0.5 * Real.sin (2 * Real.pi * x 0) := by rfl
@[simp, grind =] lemma smooth1DRho0_apply (x : EuclideanSpace ℝ (Fin 1)) :
    smooth1DRho0 x = 1 + 0.5 * Real.sin (2 * Real.pi * x 0) := by rfl
/-- Smooth 1D initial temperature profile `1 + 0.5 * Real.sin (2 * Real.pi * x 0 + 0.2)`. -/
noncomputable def smooth1DT0 (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  1 + 0.5 * Real.sin (2 * Real.pi * x 0 + 0.2)
lemma smooth1DT0_def : smooth1DT0 = fun x ↦ 1 + 0.5 * Real.sin (2 * Real.pi * x 0 + 0.2) := by rfl
@[simp, grind =] lemma smooth1DT0_apply (x : EuclideanSpace ℝ (Fin 1)) :
    smooth1DT0 x = 1 + 0.5 * Real.sin (2 * Real.pi * x 0 + 0.2) := by rfl
/-- Smooth 1D initial Maxwellian `globalMaxwellian (smooth1DRho0 x) 0 (smooth1DT0 x) v`. -/
noncomputable def smooth1DF0 (x : EuclideanSpace ℝ (Fin 1)) (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  globalMaxwellian (smooth1DRho0 x) 0 (smooth1DT0 x) v
lemma smooth1DF0_def :
    smooth1DF0 = fun x v ↦ globalMaxwellian (smooth1DRho0 x) 0 (smooth1DT0 x) v := by rfl
@[grind =] lemma smooth1DF0_apply (x : EuclideanSpace ℝ (Fin 1)) (v : EuclideanSpace ℝ (Fin 3)) :
    smooth1DF0 x v = globalMaxwellian (smooth1DRho0 x) 0 (smooth1DT0 x) v := by rfl
lemma smooth1DRho0_bounds (x : EuclideanSpace ℝ (Fin 1)) :
    0.5 ≤ smooth1DRho0 x ∧ smooth1DRho0 x ≤ 1.5 := by
  rw [smooth1DRho0_apply]; exact ⟨by linarith [Real.neg_one_le_sin (2 * Real.pi * x 0)],
    by linarith [Real.sin_le_one (2 * Real.pi * x 0)]⟩
lemma smooth1DT0_bounds (x : EuclideanSpace ℝ (Fin 1)) :
    0.5 ≤ smooth1DT0 x ∧ smooth1DT0 x ≤ 1.5 := by
  rw [smooth1DT0_apply]; exact ⟨by linarith [Real.neg_one_le_sin (2 * Real.pi * x 0 + 0.2)],
    by linarith [Real.sin_le_one (2 * Real.pi * x 0 + 0.2)]⟩
lemma smooth1DRho0_pos (x : EuclideanSpace ℝ (Fin 1)) : 0 < smooth1DRho0 x := by
  linarith [(smooth1DRho0_bounds x).1]
lemma smooth1DT0_pos (x : EuclideanSpace ℝ (Fin 1)) : 0 < smooth1DT0 x := by
  linarith [(smooth1DT0_bounds x).1]
lemma smooth1DF0_pos (x : EuclideanSpace ℝ (Fin 1)) (v : EuclideanSpace ℝ (Fin 3)) :
    0 < smooth1DF0 x v := globalMaxwellian_pos (smooth1DRho0_pos x) (smooth1DT0_pos x) 0 v
/-- The macroscopic density of `smooth1DF0 x` recovers `smooth1DRho0 x`. -/
theorem macroscopicDensity_smooth1DF0 (x : EuclideanSpace ℝ (Fin 1)) :
    macroscopicDensity (smooth1DF0 x) = smooth1DRho0 x :=
  macroscopicDensity_globalMaxwellian (smooth1DRho0 x) 0 (smooth1DT0_pos x)
/-- The macroscopic velocity of `smooth1DF0 x` vanishes identically. -/
theorem macroscopicVelocity_smooth1DF0 (x : EuclideanSpace ℝ (Fin 1)) :
    macroscopicVelocity (smooth1DF0 x) = 0 :=
  macroscopicVelocity_globalMaxwellian (smooth1DRho0_pos x).ne' 0 (smooth1DT0_pos x)
/-- The macroscopic temperature of `smooth1DF0 x` recovers `smooth1DT0 x`. -/
theorem macroscopicTemperature_smooth1DF0 (x : EuclideanSpace ℝ (Fin 1)) :
    macroscopicTemperature (smooth1DF0 x) = smooth1DT0 x :=
  macroscopicTemperature_globalMaxwellian (smooth1DRho0_pos x).ne' 0 (smooth1DT0_pos x)
private lemma continuous_smooth1DRho0 : Continuous smooth1DRho0 := continuous_const.add
  (continuous_const.mul (Real.continuous_sin.comp
    (continuous_const.mul (PiLp.continuous_apply 2 _ 0))))
private lemma continuous_smooth1DT0 : Continuous smooth1DT0 := continuous_const.add
  (continuous_const.mul (Real.continuous_sin.comp
    ((continuous_const.mul (PiLp.continuous_apply 2 _ 0)).add continuous_const)))
private lemma smooth1DOmega_finiteMeasure : IsFiniteMeasure (volume.restrict
    {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Ioo (-0.5 : ℝ) 0.5}) := ⟨by
  rw [Measure.restrict_apply_univ]
  refine (measure_mono fun x hx ↦ ?_).trans_lt (measure_closedBall_lt_top (x := 0) (r := 1))
  have hsq : ‖x‖ ^ 2 = (x 0) ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
  have hnorm : ‖x‖ = |x 0| := by nlinarith [norm_nonneg x, abs_nonneg (x 0), sq_abs (x 0)]
  rw [Metric.mem_closedBall, dist_zero_right, hnorm, abs_le]
  constructor <;> linarith [hx.1, hx.2]⟩
/-- Finite $L^2((-0.5, 0.5) \times \mathbb{R}^3)$ energy of `smooth1DF0`. -/
theorem smooth1DF0_memLp_two : MemLp (Function.uncurry smooth1DF0) 2
    (volume.restrict ({x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Ioo (-0.5 : ℝ) 0.5} ×ˢ
      (Set.univ : Set (EuclideanSpace ℝ (Fin 3))))) := by
  let Ω : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Ioo (-0.5 : ℝ) 0.5}
  let C : ℝ := 1.5 * (2 * Real.pi * 0.5) ^ (-(3 : ℝ) / 2)
  have hcont_f : Continuous (Function.uncurry smooth1DF0) :=
    ((continuous_smooth1DRho0.comp continuous_fst).mul
      ((continuous_const.mul (continuous_smooth1DT0.comp continuous_fst)).rpow_const fun p ↦
        Or.inl (mul_pos (mul_pos two_pos Real.pi_pos) (smooth1DT0_pos p.1)).ne')).mul
      (Real.continuous_exp.comp (((continuous_snd.sub continuous_const).norm.pow 2).neg.div
        (continuous_const.mul (continuous_smooth1DT0.comp continuous_fst)) fun p ↦
          (mul_pos two_pos (smooth1DT0_pos p.1)).ne'))
  have : IsFiniteMeasure (volume.restrict Ω) := smooth1DOmega_finiteMeasure
  have hdom : Integrable (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3) ↦
      C ^ 2 * ((1 + ‖p.2‖ ^ 2) ^ (0 : ℝ) * Real.exp (-(2 / 3 : ℝ) * ‖p.2‖ ^ 2)))
      (volume.restrict (Ω ×ˢ Set.univ)) := by
    change Integrable _ ((volume.prod volume).restrict (Ω ×ˢ Set.univ))
    rw [← Measure.prod_restrict, Measure.restrict_univ]
    simpa using (integrable_const (1 : ℝ)).mul_prod
      ((integrable_rpow_norm_rexp_neg_mul_sq (d := 3) (a := 2 / 3) (by positivity) 0).const_mul _)
  refine (memLp_two_iff_integrable_sq hcont_f.aestronglyMeasurable).mpr
    (hdom.mono' (hcont_f.pow 2).aestronglyMeasurable (.of_forall fun p ↦ ?_))
  have hρ := smooth1DRho0_bounds p.1; have hT := smooth1DT0_bounds p.1
  have hle : smooth1DF0 p.1 p.2 ≤ C * Real.exp (-‖p.2‖ ^ 2 / 3) := by
    rw [smooth1DF0_apply, globalMaxwellian_apply, sub_zero]
    exact mul_le_mul (mul_le_mul hρ.2 (by
      rw [show -((3 : ℕ) : ℝ) / 2 = -(3 : ℝ) / 2 by norm_num]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [Real.pi_pos])
        (by norm_num)) (Real.rpow_nonneg (mul_nonneg (mul_nonneg two_pos.le Real.pi_pos.le)
        (smooth1DT0_pos p.1).le) _) (by positivity)) (Real.exp_le_exp.mpr (by
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos two_pos (smooth1DT0_pos p.1))
        (by linarith))) (Real.exp_pos _).le (by positivity)
  have h2 := pow_le_pow_left₀ (smooth1DF0_pos p.1 p.2).le hle 2
  rw [mul_pow, ← Real.exp_nat_mul] at h2; rw [Real.norm_of_nonneg (sq_nonneg _)]
  simpa [Function.uncurry, Real.rpow_zero,
    show (2 : ℝ) * (-‖p.2‖ ^ 2 / 3) = -(2 / 3 : ℝ) * ‖p.2‖ ^ 2 by ring] using h2
/-- Finite $L^2((-0.5, 0.5))$ norm of the `(1 + ‖v‖²)`-weighted velocity moment of
`smooth1DF0`. -/
theorem smooth1DF0_bgkWeight_memLp_two :
    MemLp (fun x : EuclideanSpace ℝ (Fin 1) ↦ ∫ v, bgkWeight v * smooth1DF0 x v) 2
      (volume.restrict {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Ioo (-0.5 : ℝ) 0.5}) := by
  have : IsFiniteMeasure (volume.restrict
      {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Ioo (-0.5 : ℝ) 0.5}) :=
    smooth1DOmega_finiteMeasure
  rw [show (fun x : EuclideanSpace ℝ (Fin 1) ↦ ∫ v, bgkWeight v * smooth1DF0 x v) =
      fun x ↦ smooth1DRho0 x * (1 + 3 * smooth1DT0 x) from funext fun x ↦ by
    rw [show (fun v ↦ bgkWeight v * smooth1DF0 x v) = fun v ↦ globalMaxwellian (smooth1DRho0 x) 0
        (smooth1DT0 x) v + ‖v‖ ^ 2 * globalMaxwellian (smooth1DRho0 x) 0 (smooth1DT0 x) v
        from funext fun v ↦ by rw [bgkWeight_apply, smooth1DF0_apply]; ring,
      integral_add (integrable_globalMaxwellian _ 0 (smooth1DT0_pos x))
        (integrable_norm_sq_globalMaxwellian _ 0 (smooth1DT0_pos x)),
      integral_globalMaxwellian _ 0 (smooth1DT0_pos x),
      integral_norm_sq_globalMaxwellian_three _ 0 (smooth1DT0_pos x)]
    simp only [norm_zero, zero_pow two_ne_zero, add_zero]; ring]
  refine MemLp.of_bound (continuous_smooth1DRho0.mul (continuous_const.add
    (continuous_const.mul continuous_smooth1DT0))).aestronglyMeasurable 8.25
    (.of_forall fun x ↦ ?_)
  have hρ := smooth1DRho0_bounds x; have hT := smooth1DT0_bounds x
  rw [Real.norm_of_nonneg (mul_nonneg (smooth1DRho0_pos x).le (by linarith))]; nlinarith
end RelativeLossAndSection4
end Papers.arxiv_2403_06342
