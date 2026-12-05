module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yekun Ke, Xiaoyu Li, Yingyu Liang, Zhenmei
   Shi, Zhao Song, "Advancing the Understanding of Fixed Point Iterations in Deep Neural
   Networks: A Detailed Analytical Study", arXiv:2410.11279 (v1),
   https://arxiv.org/abs/2410.11279. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import Papers.arxiv_2410_11279.BanachTools

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Looped Neural Networks and Fixed-Point Theorems

Formalizes the looped neural network architecture, single-layer Fréchet derivative, multi-region
fixed-point convergence theorem, and perturbed fixed-point robustness results from Section 3.3
(`3_preli.tex`) and Section 4 (`4_main_res.tex`) of `arXiv:2410.11279v1`.

## Main declarations

- `Papers.«arxiv-2410.11279».loopLayer`, `Papers.«arxiv-2410.11279».loopedNN`:
  single-layer map `x ↦ g (W *ᵥ x + b)` and `L`-layer looped neural network iteration, with
  `loopLayer_eq_affineLayer`, `continuous_loopLayer`, `loopedNN_add`, and `continuous_loopedNN`.
- `Papers.«arxiv-2410.11279».loopLayerFDeriv`, `Papers.«arxiv-2410.11279».hasFDerivAt_loopLayer`,
  `Papers.«arxiv-2410.11279».loopLayerFDeriv_single_apply`:
  Fréchet derivative of a single looped layer and its action on standard basis vectors.
- `Papers.«arxiv-2410.11279».general_loopedNN_fixedPoints`,
  `Papers.«arxiv-2410.11279».general_loopedNN_fixedPoints_of_differentiable`,
  `Papers.«arxiv-2410.11279».general_loopedNN_fixedPoints_witness`:
  existence, distinctness, local attraction, and geometric convergence rates of `m` fixed points
  on disjoint invariant regions, together with a 2D non-degenerate witness.
- `Papers.«arxiv-2410.11279».perturbed_contraction_error_bounds`,
  `Papers.«arxiv-2410.11279».robust_scalar_banach_fixed_point`,
  `Papers.«arxiv-2410.11279».loopedNN_box_contraction_and_perturbation`:
  one-step and uniform error bounds for bounded additive perturbations of contractive maps and
  box-invariant looped neural networks.

## Source correspondence

- `\label{def:loop_nn}` (`3_preli.tex`): `loopLayer`, `loopLayer_eq_affineLayer`,
  `continuous_loopLayer`, `loopedNN`, `loopedNN_add`, `continuous_loopedNN`.
- Single-layer Jacobian calculation (`4_main_res.tex`): `loopLayerFDeriv`,
  `hasFDerivAt_loopLayer`, `loopLayerFDeriv_single_apply`.
- `\label{thm:general_theorem}` (`4_main_res.tex`): `general_loopedNN_fixedPoints`,
  `general_loopedNN_fixedPoints_of_differentiable`, `general_loopedNN_fixedPoints_witness`.
- `\label{thm:robust_fix_point_thm_sca}` (`4_main_res.tex`): `perturbed_contraction_error_bounds`,
  `robust_scalar_banach_fixed_point`, `loopedNN_box_contraction_and_perturbation`.
-/

open Filter Function Metric Set
open scoped NNReal Topology

@[expose] public section

namespace Papers.arxiv_2410_11279

/-! ### Looped Neural Network Architecture -/

section LoopedNNDef

/-- Single layer `x ↦ g (W *ᵥ x + b)` of a looped neural network, applying `g` coordinatewise
after the affine transformation `(W, b)`. -/
def loopLayer {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ) (g : ℝ → ℝ)
    (x : Fin d → ℝ) : Fin d → ℝ :=
  NeuralNetwork.multidimAct g (W.mulVec x + b)

lemma loopLayer_def {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ) (g : ℝ → ℝ)
    (x : Fin d → ℝ) :
    loopLayer W b g x = NeuralNetwork.multidimAct g (W.mulVec x + b) :=
  rfl

@[simp, grind =]
lemma loopLayer_apply {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ) (g : ℝ → ℝ)
    (x : Fin d → ℝ) (j : Fin d) :
    loopLayer W b g x j = g ((W.mulVec x) j + b j) :=
  rfl

lemma loopLayer_eq_affineLayer {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ)
    (g : ℝ → ℝ) (x : Fin d → ℝ) :
    loopLayer W b g x =
      NeuralNetwork.multidimAct g ((NeuralNetwork.AffineLayer.mk W b).eval x) :=
  rfl

/-- A single looped layer `loopLayer W b g` is continuous whenever `g` is continuous. -/
theorem continuous_loopLayer {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ)
    {g : ℝ → ℝ} (hg : Continuous g) :
    Continuous (loopLayer W b g) := by
  change Continuous (NeuralNetwork.multidimAct g ∘ (NeuralNetwork.AffineLayer.mk W b).eval)
  exact (NeuralNetwork.continuous_multidimAct hg).comp
    (NeuralNetwork.AffineLayer.mk W b).continuous_eval

/-- `L`-layer looped neural network obtained by iterating `loopLayer W b g` `L` times from
initial state `x₀`. -/
def loopedNN {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ) (g : ℝ → ℝ)
    (L : ℕ) (x₀ : Fin d → ℝ) : Fin d → ℝ :=
  (loopLayer W b g)^[L] x₀

lemma loopedNN_def {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ) (g : ℝ → ℝ)
    (L : ℕ) (x₀ : Fin d → ℝ) :
    loopedNN W b g L x₀ = (loopLayer W b g)^[L] x₀ :=
  rfl

@[simp, grind =]
lemma loopedNN_zero {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ) (g : ℝ → ℝ)
    (x₀ : Fin d → ℝ) :
    loopedNN W b g 0 x₀ = x₀ :=
  rfl

@[simp, grind =]
lemma loopedNN_succ {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ) (g : ℝ → ℝ)
    (L : ℕ) (x₀ : Fin d → ℝ) :
    loopedNN W b g (L + 1) x₀ = loopLayer W b g (loopedNN W b g L x₀) :=
  Function.iterate_succ_apply' (loopLayer W b g) L x₀

lemma loopedNN_one {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ) (g : ℝ → ℝ)
    (x₀ : Fin d → ℝ) :
    loopedNN W b g 1 x₀ = loopLayer W b g x₀ :=
  rfl

lemma loopedNN_add {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ) (g : ℝ → ℝ)
    (L₁ L₂ : ℕ) (x₀ : Fin d → ℝ) :
    loopedNN W b g (L₁ + L₂) x₀ = loopedNN W b g L₁ (loopedNN W b g L₂ x₀) :=
  Function.iterate_add_apply (loopLayer W b g) L₁ L₂ x₀

/-- An `L`-layer looped neural network `loopedNN W b g L` is continuous whenever `g` is
continuous. -/
theorem continuous_loopedNN {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ)
    {g : ℝ → ℝ} (hg : Continuous g) (L : ℕ) :
    Continuous (loopedNN W b g L) :=
  (continuous_loopLayer W b hg).iterate L

end LoopedNNDef

/-! ### Fréchet Derivative of a Single Looped Layer -/

section LoopedLayerDeriv

/-- Fréchet derivative of `loopLayer W b g` at `x` with respect to `x`, given `g' : ℝ → ℝ`. -/
def loopLayerFDeriv {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ)
    (g' : ℝ → ℝ) (x : Fin d → ℝ) : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
  ContinuousLinearMap.pi fun j : Fin d ↦
    g' ((W.mulVec x) j + b j) •
      ∑ k : Fin d, W j k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) k

lemma loopLayerFDeriv_apply {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ)
    (g' : ℝ → ℝ) (x v : Fin d → ℝ) (j : Fin d) :
    (loopLayerFDeriv W b g' x v) j = g' ((W.mulVec x) j + b j) * (W.mulVec v) j := by
  simp [loopLayerFDeriv, Matrix.mulVec, dotProduct, Finset.mul_sum]

@[simp, grind =]
lemma loopLayerFDeriv_single_apply {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ)
    (g' : ℝ → ℝ) (x : Fin d → ℝ) (j k : Fin d) :
    (loopLayerFDeriv W b g' x (Pi.single k 1)) j = g' ((W.mulVec x) j + b j) * W j k := by
  simp [loopLayerFDeriv_apply, Matrix.mulVec_single]

/-- Fréchet differentiability of `loopLayer W b g` at `x` when `g` has derivative `g'`. -/
theorem hasFDerivAt_loopLayer {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ)
    {g g' : ℝ → ℝ} (hg : ∀ z : ℝ, HasDerivAt g (g' z) z) (x : Fin d → ℝ) :
    HasFDerivAt (loopLayer W b g) (loopLayerFDeriv W b g' x) x := by
  change HasFDerivAt (fun v j ↦ loopLayer W b g v j)
    (ContinuousLinearMap.pi fun j : Fin d ↦
      g' ((W.mulVec x) j + b j) •
        ∑ k : Fin d, W j k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) k) x
  rw [hasFDerivAt_pi]
  intro j
  let rowL : (Fin d → ℝ) →L[ℝ] ℝ :=
    ∑ k : Fin d, W j k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) k
  have hrow : ∀ v : Fin d → ℝ, rowL v + b j = (W.mulVec v) j + b j := by
    intro v
    simp [rowL, Matrix.mulVec, dotProduct]
  have haff : HasFDerivAt (fun v : Fin d → ℝ ↦ (W.mulVec v) j + b j) rowL x := by
    simpa only [hrow] using rowL.hasFDerivAt.add_const (b j)
  have hcomp := (hg ((W.mulVec x) j + b j)).hasFDerivAt.comp x haff
  have hderivEq : (ContinuousLinearMap.toSpanSingleton ℝ (g' ((W.mulVec x) j + b j))).comp rowL =
      g' ((W.mulVec x) j + b j) • rowL := by
    ext v
    simp [mul_comm]
  rw [hderivEq] at hcomp
  simpa only [Function.comp_def, loopLayer_apply] using hcomp

end LoopedLayerDeriv

/-! ### General Fixed-Point Theorem for Looped Neural Networks -/

section GeneralTheorem

/-- General multi-fixed-point theorem for looped neural networks: on `m` pairwise disjoint
nonempty closed convex invariant regions `D i ⊆ ℝ^d` where the Jacobian row $\ell_1$-norms of
`loopLayer W b g` are bounded by `K i ∈ [0, 1)`, there exist `m` distinct fixed points `p i ∈ D i`
with local geometric convergence of `loopedNN W b g L x₀` at rate `K i ^ L`. -/
theorem general_loopedNN_fixedPoints {d m : ℕ}
    (W : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ)
    {g g' : ℝ → ℝ} (hg : ∀ z : ℝ, HasDerivAt g (g' z) z)
    (D : Fin m → Set (Fin d → ℝ))
    (hDisj : Pairwise fun i₁ i₂ ↦ Disjoint (D i₁) (D i₂))
    (hDne : ∀ i, (D i).Nonempty) (hDcl : ∀ i, IsClosed (D i))
    (hDconv : ∀ i, Convex ℝ (D i))
    (hMap : ∀ i, MapsTo (loopLayer W b g) (D i) (D i))
    (K : Fin m → ℝ) (hK : ∀ i, K i ∈ Ico (0 : ℝ) 1)
    (hBound : ∀ i, ∀ x ∈ D i, ∀ j : Fin d,
      |g' ((W.mulVec x) j + b j)| * (∑ k : Fin d, |W j k|) ≤ K i) :
    ∃ p : Fin m → Fin d → ℝ,
      (∀ i, IsFixedPtOn (D i) (loopLayer W b g) (p i)) ∧
      Pairwise (fun i₁ i₂ ↦ p i₁ ≠ p i₂) ∧
      ∀ i, ∃ ε > (0 : ℝ), ∃ c > (0 : ℝ), ∀ x₀ ∈ D i, ‖x₀ - p i‖ ≤ ε →
        Tendsto (fun L ↦ loopedNN W b g L x₀) atTop (𝓝 (p i)) ∧
        ∀ L : ℕ, 2 ≤ L → ‖loopedNN W b g L x₀ - p i‖ ≤ K i ^ L * (c * ε) := by
  have hfWithin : ∀ i x, x ∈ D i →
      HasFDerivWithinAt (loopLayer W b g) (loopLayerFDeriv W b g' x) (D i) x :=
    fun _ x _ ↦ (hasFDerivAt_loopLayer W b hg x).hasFDerivWithinAt
  have hRowSum : ∀ i, ∀ x ∈ D i, ∀ j : Fin d,
      ∑ k : Fin d, |(loopLayerFDeriv W b g' x (Pi.single k 1)) j| ≤ K i := by
    intro i x hx j
    calc ∑ k : Fin d, |(loopLayerFDeriv W b g' x (Pi.single k 1)) j|
        = ∑ k : Fin d, |g' ((W.mulVec x) j + b j) * W j k| := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [loopLayerFDeriv_single_apply]
      _ = ∑ k : Fin d, |g' ((W.mulVec x) j + b j)| * |W j k| := by
            refine Finset.sum_congr rfl fun k _ ↦ abs_mul _ _
      _ = |g' ((W.mulVec x) j + b j)| * ∑ k : Fin d, |W j k| := by
            rw [← Finset.mul_sum]
      _ ≤ K i := hBound i x hx j
  have hBanach : ∀ i, (∃! q, IsFixedPtOn (D i) (loopLayer W b g) q) ∧
      ∀ q, IsFixedPtOn (D i) (loopLayer W b g) q → ∀ x₀ ∈ D i,
        (∀ L : ℕ, (loopLayer W b g)^[L] x₀ ∈ D i) ∧
        Tendsto (fun L ↦ (loopLayer W b g)^[L] x₀) atTop (𝓝 q) ∧
        (∀ L : ℕ, ‖(loopLayer W b g)^[L] x₀ - q‖ ≤
          K i ^ L / (1 - K i) * ‖loopLayer W b g x₀ - x₀‖) ∧
        (∀ L : ℕ, 1 ≤ L → ‖(loopLayer W b g)^[L] x₀ - q‖ ≤
          K i / (1 - K i) * ‖(loopLayer W b g)^[L] x₀ - (loopLayer W b g)^[L - 1] x₀‖) ∧
        (∀ L : ℕ, 1 ≤ L → ‖(loopLayer W b g)^[L] x₀ - q‖ ≤
          K i * ‖(loopLayer W b g)^[L - 1] x₀ - q‖) :=
    fun i ↦ vector_banach_fixed_point (hDne i) (hDcl i) (hDconv i)
      (hfWithin i) (hMap i) (hK i).1 (hK i).2 (hRowSum i)
  let p : Fin m → Fin d → ℝ := fun i ↦ (hBanach i).1.exists.choose
  have hpFix : ∀ i, IsFixedPtOn (D i) (loopLayer W b g) (p i) :=
    fun i ↦ (hBanach i).1.exists.choose_spec
  refine ⟨p, hpFix, fun i₁ i₂ hne heq ↦ ?_, fun i ↦ ?_⟩
  · exact Set.disjoint_left.mp (hDisj hne) (hpFix i₁).mem (heq ▸ (hpFix i₂).mem)
  · have h1K : 0 < 1 - K i := sub_pos.mpr (hK i).2
    refine ⟨1, zero_lt_one, 2 / (1 - K i), div_pos two_pos h1K, fun x₀ hx₀ hx₀_le ↦ ?_⟩
    obtain ⟨_, hTendsto, hApriori, _, hStep⟩ := (hBanach i).2 (p i) (hpFix i) x₀ hx₀
    refine ⟨hTendsto, fun L _ ↦ ?_⟩
    have h1 : ‖loopLayer W b g x₀ - p i‖ ≤ K i * ‖x₀ - p i‖ := by
      simpa using hStep 1 le_rfl
    have hKmul : K i * ‖x₀ - p i‖ ≤ 1 * 1 :=
      mul_le_mul (le_of_lt (hK i).2) hx₀_le (norm_nonneg _) zero_le_one
    have hdiff : ‖loopLayer W b g x₀ - x₀‖ ≤ 2 * 1 := by
      calc ‖loopLayer W b g x₀ - x₀‖
          = ‖(loopLayer W b g x₀ - p i) + (p i - x₀)‖ := by abel_nf
        _ ≤ ‖loopLayer W b g x₀ - p i‖ + ‖p i - x₀‖ := norm_add_le _ _
        _ = ‖loopLayer W b g x₀ - p i‖ + ‖x₀ - p i‖ := by rw [norm_sub_rev (p i) x₀]
        _ ≤ K i * ‖x₀ - p i‖ + ‖x₀ - p i‖ := add_le_add_left h1 _
        _ ≤ 2 * 1 := by linarith
    calc ‖loopedNN W b g L x₀ - p i‖
        ≤ K i ^ L / (1 - K i) * ‖loopLayer W b g x₀ - x₀‖ := hApriori L
      _ ≤ K i ^ L / (1 - K i) * (2 * 1) :=
          mul_le_mul_of_nonneg_left hdiff (div_nonneg (pow_nonneg (hK i).1 L) h1K.le)
      _ = K i ^ L * (2 / (1 - K i) * 1) := by ring

/-- Differentiable activation corollary of `general_loopedNN_fixedPoints` using `deriv g`. -/
theorem general_loopedNN_fixedPoints_of_differentiable {d m : ℕ}
    (W : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ)
    {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    (D : Fin m → Set (Fin d → ℝ))
    (hDisj : Pairwise fun i₁ i₂ ↦ Disjoint (D i₁) (D i₂))
    (hDne : ∀ i, (D i).Nonempty) (hDcl : ∀ i, IsClosed (D i))
    (hDconv : ∀ i, Convex ℝ (D i))
    (hMap : ∀ i, MapsTo (loopLayer W b g) (D i) (D i))
    (K : Fin m → ℝ) (hK : ∀ i, K i ∈ Ico (0 : ℝ) 1)
    (hBound : ∀ i, ∀ x ∈ D i, ∀ j : Fin d,
      |deriv g ((W.mulVec x) j + b j)| * (∑ k : Fin d, |W j k|) ≤ K i) :
    ∃ p : Fin m → Fin d → ℝ,
      (∀ i, IsFixedPtOn (D i) (loopLayer W b g) (p i)) ∧
      Pairwise (fun i₁ i₂ ↦ p i₁ ≠ p i₂) ∧
      ∀ i, ∃ ε > (0 : ℝ), ∃ c > (0 : ℝ), ∀ x₀ ∈ D i, ‖x₀ - p i‖ ≤ ε →
        Tendsto (fun L ↦ loopedNN W b g L x₀) atTop (𝓝 (p i)) ∧
        ∀ L : ℕ, 2 ≤ L → ‖loopedNN W b g L x₀ - p i‖ ≤ K i ^ L * (c * ε) :=
  general_loopedNN_fixedPoints W b (fun z ↦ (hg z).hasDerivAt) D hDisj hDne hDcl hDconv hMap K
    hK hBound

end GeneralTheorem

/-! ### Perturbed Contractions and Robust Banach Fixed-Point Theorems -/

section RobustFixedPoint

/-- Error bounds for a perturbed contractive iteration `seq (t + 1) = f (seq t) + h (seq t)` in a
normed additive commutative group, with `‖h x‖ ≤ 1 / m` and invariance `f x + h x ∈ D`. -/
theorem perturbed_contraction_error_bounds {V : Type*} [NormedAddCommGroup V]
    {D : Set V} {K : ℝ} {f : V → V} {p : V}
    (hfCon : IsContractiveOn D K f) (hp : IsFixedPtOn D f p)
    {h : V → V} {m : ℝ} (hm : 0 < m)
    (hhBound : ∀ x ∈ D, ‖h x‖ ≤ 1 / m) (hhMap : ∀ x ∈ D, f x + h x ∈ D)
    {x₀ : V} (hx₀ : x₀ ∈ D) {seq : ℕ → V} (hseq₀ : seq 0 = x₀)
    (hseqSucc : ∀ t : ℕ, seq (t + 1) = f (seq t) + h (seq t)) :
    (∀ t : ℕ, seq t ∈ D) ∧
    (∀ t : ℕ, 1 ≤ t → ‖seq t - p‖ ≤ K * ‖seq (t - 1) - p‖ + 1 / m) ∧
    (∀ t : ℕ, ‖seq t - p‖ ≤ K ^ t * ‖x₀ - p‖ + 1 / ((1 - K) * m)) := by
  have hMem : ∀ t : ℕ, seq t ∈ D := by
    intro t
    induction t with
    | zero => simpa only [hseq₀] using hx₀
    | succ t ih => simpa only [hseqSucc t] using hhMap (seq t) ih
  have hStep : ∀ t : ℕ, 1 ≤ t → ‖seq t - p‖ ≤ K * ‖seq (t - 1) - p‖ + 1 / m := by
    intro t ht
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' ht
    rw [Nat.add_sub_cancel, hseqSucc s]
    calc ‖f (seq s) + h (seq s) - p‖
        = ‖(f (seq s) - f p) + h (seq s)‖ := by rw [hp.eq]; abel_nf
      _ ≤ ‖f (seq s) - f p‖ + ‖h (seq s)‖ := norm_add_le _ _
      _ ≤ K * ‖seq s - p‖ + 1 / m :=
          add_le_add (hfCon.norm_sub_le (hMem s) hp.mem) (hhBound (seq s) (hMem s))
  have h1K : 0 < 1 - K := sub_pos.mpr hfCon.lt_one
  have hGeom : ∀ t : ℕ, ‖seq t - p‖ ≤ K ^ t * ‖x₀ - p‖ + 1 / ((1 - K) * m) := by
    intro t
    induction t with
    | zero =>
      rw [hseq₀, pow_zero, one_mul]
      have hnonneg : 0 ≤ 1 / ((1 - K) * m) := div_nonneg zero_le_one (mul_pos h1K hm).le
      linarith
    | succ t ih =>
      have h1 : ‖seq (t + 1) - p‖ ≤ K * ‖seq t - p‖ + 1 / m := by
        simpa only [Nat.add_sub_cancel] using hStep (t + 1) (Nat.succ_pos t)
      have h2 : K * ‖seq t - p‖ ≤ K * (K ^ t * ‖x₀ - p‖ + 1 / ((1 - K) * m)) :=
        mul_le_mul_of_nonneg_left ih hfCon.nonneg
      have halg : K * (K ^ t * ‖x₀ - p‖ + 1 / ((1 - K) * m)) + 1 / m =
          K ^ (t + 1) * ‖x₀ - p‖ + 1 / ((1 - K) * m) := by
        have h1Kne : 1 - K ≠ 0 := h1K.ne'
        have hmne : m ≠ 0 := hm.ne'
        field_simp
        ring
      linarith
  exact ⟨hMem, hStep, hGeom⟩

/-- Robust scalar Banach fixed-point theorem on a nonempty closed convex set `D ⊆ ℝ`: for
`|f'(x)| ≤ K ≤ 19 / 20` and bounded perturbation `|h(x)| ≤ 1 / m` preserving `D`, `f` has a
unique fixed point `p ∈ D` and the perturbed iterates satisfy `|seq t - p| ≤ K ^ t * |x₀ - p| +
20 / m`. -/
theorem robust_scalar_banach_fixed_point {D : Set ℝ}
    (hDne : D.Nonempty) (hDcl : IsClosed D) (hDconv : Convex ℝ D)
    {f f' : ℝ → ℝ} (hf : ∀ x ∈ D, HasDerivWithinAt f (f' x) D x) (hfMap : MapsTo f D D)
    {K : ℝ} (hK₀ : 0 ≤ K) (hK95 : K ≤ 19 / 20) (hBound : ∀ x ∈ D, |f' x| ≤ K)
    {h : ℝ → ℝ} {m : ℝ} (hm : 0 < m)
    (hhBound : ∀ x ∈ D, |h x| ≤ 1 / m) (hhMap : ∀ x ∈ D, f x + h x ∈ D) :
    (∃! p, IsFixedPtOn D f p) ∧
      ∀ p, IsFixedPtOn D f p → ∀ x₀ ∈ D, ∀ seq : ℕ → ℝ,
        seq 0 = x₀ → (∀ t : ℕ, seq (t + 1) = f (seq t) + h (seq t)) →
        (∀ t : ℕ, seq t ∈ D) ∧
        (∀ t : ℕ, 1 ≤ t → |seq t - p| ≤ K * |seq (t - 1) - p| + 1 / m) ∧
        (∀ t : ℕ, |seq t - p| ≤ K ^ t * |x₀ - p| + 20 / m) := by
  have hK₁ : K < 1 := lt_of_le_of_lt hK95 (by norm_num)
  have hUniq : ∃! p, IsFixedPtOn D f p :=
    (scalar_banach_fixed_point hDne hDcl hDconv hf hfMap hK₁ hBound).1
  have hfCon : IsContractiveOn D K f := by
    rw [isContractiveOn_iff]
    refine ⟨hK₀, hK₁, fun x hx y hy ↦ ?_⟩
    simpa only [Real.norm_eq_abs] using
      hDconv.norm_image_sub_le_of_norm_hasDerivWithin_le hf
        (fun z hz ↦ by simpa only [Real.norm_eq_abs] using hBound z hz) hy hx
  refine ⟨hUniq, fun p hp x₀ hx₀ seq hseq₀ hseqSucc ↦ ?_⟩
  have hhNorm : ∀ x ∈ D, ‖h x‖ ≤ 1 / m := by
    simpa only [Real.norm_eq_abs] using hhBound
  obtain ⟨hMem, hStep, hGeom⟩ :=
    perturbed_contraction_error_bounds hfCon hp hm hhNorm hhMap hx₀ hseq₀ hseqSucc
  refine ⟨hMem, ?_, fun t ↦ ?_⟩
  · simpa only [Real.norm_eq_abs] using hStep
  · have ht : |seq t - p| ≤ K ^ t * |x₀ - p| + 1 / ((1 - K) * m) := by
      simpa only [Real.norm_eq_abs] using hGeom t
    have hm20_pos : (0 : ℝ) < m / 20 := by positivity
    have hm20_le : m / 20 ≤ (1 - K) * m := by nlinarith
    have hdiv : 1 / ((1 - K) * m) ≤ 20 / m := by
      calc 1 / ((1 - K) * m)
          ≤ 1 / (m / 20) := one_div_le_one_div_of_le hm20_pos hm20_le
        _ = 20 / m := by ring
    linarith

/-- Box-domain contraction and perturbation helper for looped neural networks: on a closed
product box `B = Set.pi univ (fun j ↦ Icc (lo j) (hi j))` with `lo j ≤ hi j`, gives the unique
fixed point `p ∈ B`, unperturbed convergence and rates for `loopedNN W b g L x₀`, and the
`ℓ^∞` perturbed error bound `‖seq t - p‖ ≤ K ^ t * ‖x₀ - p‖ + 20 / m`. -/
theorem loopedNN_box_contraction_and_perturbation {d : ℕ}
    (W : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ)
    {g g' : ℝ → ℝ} (hg : ∀ z : ℝ, HasDerivAt g (g' z) z)
    (lo hi : Fin d → ℝ) (hlohi : ∀ j : Fin d, lo j ≤ hi j)
    (hMap : MapsTo (loopLayer W b g)
      (Set.pi univ fun j : Fin d ↦ Icc (lo j) (hi j))
      (Set.pi univ fun j : Fin d ↦ Icc (lo j) (hi j)))
    {K : ℝ} (hK₀ : 0 ≤ K) (hK95 : K ≤ 19 / 20)
    (hBound : ∀ x ∈ Set.pi univ (fun j : Fin d ↦ Icc (lo j) (hi j)), ∀ j : Fin d,
      |g' ((W.mulVec x) j + b j)| * (∑ k : Fin d, |W j k|) ≤ K)
    {h : (Fin d → ℝ) → (Fin d → ℝ)} {m : ℝ} (hm : 0 < m)
    (hhBound : ∀ x ∈ Set.pi univ (fun j : Fin d ↦ Icc (lo j) (hi j)), ‖h x‖ ≤ 1 / m)
    (hhMap : ∀ x ∈ Set.pi univ (fun j : Fin d ↦ Icc (lo j) (hi j)),
      loopLayer W b g x + h x ∈ Set.pi univ (fun j : Fin d ↦ Icc (lo j) (hi j))) :
    (∃! p, IsFixedPtOn (Set.pi univ fun j : Fin d ↦ Icc (lo j) (hi j)) (loopLayer W b g) p) ∧
      ∀ p, IsFixedPtOn (Set.pi univ fun j : Fin d ↦ Icc (lo j) (hi j)) (loopLayer W b g) p →
        ∀ x₀ ∈ Set.pi univ (fun j : Fin d ↦ Icc (lo j) (hi j)),
          (∀ L : ℕ, loopedNN W b g L x₀ ∈ Set.pi univ (fun j : Fin d ↦ Icc (lo j) (hi j))) ∧
          Tendsto (fun L ↦ loopedNN W b g L x₀) atTop (𝓝 p) ∧
          (∀ L : ℕ, ‖loopedNN W b g L x₀ - p‖ ≤
            K ^ L / (1 - K) * ‖loopLayer W b g x₀ - x₀‖) ∧
          (∀ L : ℕ, 1 ≤ L → ‖loopedNN W b g L x₀ - p‖ ≤
            K / (1 - K) * ‖loopedNN W b g L x₀ - loopedNN W b g (L - 1) x₀‖) ∧
          (∀ L : ℕ, 1 ≤ L → ‖loopedNN W b g L x₀ - p‖ ≤
            K * ‖loopedNN W b g (L - 1) x₀ - p‖) ∧
          ∀ seq : ℕ → Fin d → ℝ, seq 0 = x₀ →
            (∀ t : ℕ, seq (t + 1) = loopLayer W b g (seq t) + h (seq t)) →
            (∀ t : ℕ, seq t ∈ Set.pi univ (fun j : Fin d ↦ Icc (lo j) (hi j))) ∧
            (∀ t : ℕ, 1 ≤ t → ‖seq t - p‖ ≤ K * ‖seq (t - 1) - p‖ + 1 / m) ∧
            (∀ t : ℕ, ‖seq t - p‖ ≤ K ^ t * ‖x₀ - p‖ + 20 / m) := by
  let B : Set (Fin d → ℝ) := Set.pi univ fun j : Fin d ↦ Icc (lo j) (hi j)
  change (∃! p, IsFixedPtOn B (loopLayer W b g) p) ∧
    ∀ p, IsFixedPtOn B (loopLayer W b g) p → ∀ x₀ ∈ B,
      (∀ L : ℕ, loopedNN W b g L x₀ ∈ B) ∧
      Tendsto (fun L ↦ loopedNN W b g L x₀) atTop (𝓝 p) ∧
      (∀ L : ℕ, ‖loopedNN W b g L x₀ - p‖ ≤ K ^ L / (1 - K) * ‖loopLayer W b g x₀ - x₀‖) ∧
      (∀ L : ℕ, 1 ≤ L → ‖loopedNN W b g L x₀ - p‖ ≤
        K / (1 - K) * ‖loopedNN W b g L x₀ - loopedNN W b g (L - 1) x₀‖) ∧
      (∀ L : ℕ, 1 ≤ L → ‖loopedNN W b g L x₀ - p‖ ≤ K * ‖loopedNN W b g (L - 1) x₀ - p‖) ∧
      ∀ seq : ℕ → Fin d → ℝ, seq 0 = x₀ →
        (∀ t : ℕ, seq (t + 1) = loopLayer W b g (seq t) + h (seq t)) →
        (∀ t : ℕ, seq t ∈ B) ∧
        (∀ t : ℕ, 1 ≤ t → ‖seq t - p‖ ≤ K * ‖seq (t - 1) - p‖ + 1 / m) ∧
        (∀ t : ℕ, ‖seq t - p‖ ≤ K ^ t * ‖x₀ - p‖ + 20 / m)
  have hBne : B.Nonempty := ⟨lo, fun j _ ↦ left_mem_Icc.mpr (hlohi j)⟩
  have hBcl : IsClosed B := isClosed_set_pi fun j _ ↦ isClosed_Icc
  have hBconv : Convex ℝ B := convex_pi fun j _ ↦ convex_Icc (lo j) (hi j)
  have hK₁ : K < 1 := lt_of_le_of_lt hK95 (by norm_num)
  have hfWithin : ∀ x ∈ B,
      HasFDerivWithinAt (loopLayer W b g) (loopLayerFDeriv W b g' x) B x :=
    fun x _ ↦ (hasFDerivAt_loopLayer W b hg x).hasFDerivWithinAt
  have hRowSum : ∀ x ∈ B, ∀ j : Fin d,
      ∑ k : Fin d, |(loopLayerFDeriv W b g' x (Pi.single k 1)) j| ≤ K := by
    intro x hx j
    calc ∑ k : Fin d, |(loopLayerFDeriv W b g' x (Pi.single k 1)) j|
        = ∑ k : Fin d, |g' ((W.mulVec x) j + b j) * W j k| := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [loopLayerFDeriv_single_apply]
      _ = ∑ k : Fin d, |g' ((W.mulVec x) j + b j)| * |W j k| := by
            refine Finset.sum_congr rfl fun k _ ↦ abs_mul _ _
      _ = |g' ((W.mulVec x) j + b j)| * ∑ k : Fin d, |W j k| := by
            rw [← Finset.mul_sum]
      _ ≤ K := hBound x hx j
  have hfCon : IsContractiveOn B K (loopLayer W b g) :=
    vector_isContractiveOn_of_row_sum_le hBconv hfWithin hK₀ hK₁ hRowSum
  obtain ⟨hUniq, hVec⟩ :=
    vector_banach_fixed_point hBne hBcl hBconv hfWithin hMap hK₀ hK₁ hRowSum
  refine ⟨hUniq, fun p hp x₀ hx₀ ↦ ?_⟩
  obtain ⟨hMem, hTendsto, hApriori, hApost, hStep⟩ := hVec p hp x₀ hx₀
  refine ⟨hMem, hTendsto, hApriori, hApost, hStep, fun seq hseq₀ hseqSucc ↦ ?_⟩
  obtain ⟨hSeqMem, hSeqStep, hSeqGeom⟩ :=
    perturbed_contraction_error_bounds hfCon hp hm hhBound hhMap hx₀ hseq₀ hseqSucc
  refine ⟨hSeqMem, hSeqStep, fun t ↦ ?_⟩
  have hm20_pos : (0 : ℝ) < m / 20 := by positivity
  have hm20_le : m / 20 ≤ (1 - K) * m := by nlinarith
  have hdiv : 1 / ((1 - K) * m) ≤ 20 / m := by
    calc 1 / ((1 - K) * m)
        ≤ 1 / (m / 20) := one_div_le_one_div_of_le hm20_pos hm20_le
      _ = 20 / m := by ring
  linarith [hSeqGeom t]

end RobustFixedPoint

/-! ### Non-Degenerate Two-Dimensional Witness -/

section Witness

private lemma cubic_pos_box_bounds {z : ℝ} (hz₁ : 13 / 10 ≤ z) (hz₂ : z ≤ 33 / 20) :
    13 / 10 ≤ (6 * z - z ^ 3) / 4 ∧ (6 * z - z ^ 3) / 4 ≤ 3 / 2 ∧
      |(6 - 3 * z ^ 2) / 4| ≤ 3 / 5 := by
  let u : ℝ := z - 7 / 5
  have hu_eq : u = z - 7 / 5 := rfl
  have hu_lo : -(1 / 10 : ℝ) ≤ u := by linarith
  have hu_hi : u ≤ 1 / 4 := by linarith
  have hu_abs : |u| ≤ 1 / 4 := abs_le.mpr ⟨by linarith, hu_hi⟩
  have hu_sq : u ^ 2 ≤ 1 / 16 := by nlinarith
  have hu_cube_abs : |u ^ 3| ≤ 1 / 64 := by
    calc |u ^ 3| = |u ^ 2 * u| := by ring_nf
      _ = |u ^ 2| * |u| := abs_mul _ _
      _ = u ^ 2 * |u| := by rw [abs_sq]
      _ ≤ (1 / 16) * (1 / 4) := mul_le_mul hu_sq hu_abs (abs_nonneg u) (by norm_num)
      _ = 1 / 64 := by ring
  have hu_cube : -(1 / 64 : ℝ) ≤ u ^ 3 ∧ u ^ 3 ≤ 1 / 64 := abs_le.mp hu_cube_abs
  have hexpand : 6 * z - z ^ 3 =
      707 / 125 + (3 / 25) * u - (21 / 5) * u ^ 2 - u ^ 3 := by
    rw [hu_eq]
    ring
  have hu_lin_lo : -(3 / 100 : ℝ) ≤ (3 / 25) * u := by linarith
  have hu_lin_hi : (3 / 25) * u ≤ 3 / 100 := by linarith
  have hu_quad_lo : -(21 / 80 : ℝ) ≤ -(21 / 5) * u ^ 2 := by linarith
  have hu_quad_hi : -(21 / 5 : ℝ) * u ^ 2 ≤ 0 := by nlinarith [sq_nonneg u]
  refine ⟨?_, ?_, ?_⟩
  · linarith [hu_cube.2]
  · linarith [hu_cube.1]
  · rw [abs_le]
    have hz_sq_lo : (13 / 10 : ℝ) ^ 2 ≤ z ^ 2 := by nlinarith
    have hz_sq_hi : z ^ 2 ≤ (33 / 20 : ℝ) ^ 2 := by nlinarith
    constructor <;> linarith

/-- Concrete non-degenerate two-dimensional witness (`d = 2`, `m = 2`) with nonzero off-diagonal
weights and nonzero bias inhabiting `general_loopedNN_fixedPoints`. -/
theorem general_loopedNN_fixedPoints_witness :
    ∃ (W : Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ) (g : ℝ → ℝ)
      (D : Fin 2 → Set (Fin 2 → ℝ)) (K : Fin 2 → ℝ),
      W 0 1 ≠ 0 ∧ W 1 0 ≠ 0 ∧ b 0 ≠ 0 ∧ b 1 ≠ 0 ∧
      Differentiable ℝ g ∧
      (Pairwise fun i₁ i₂ ↦ Disjoint (D i₁) (D i₂)) ∧
      (∀ i, (D i).Nonempty) ∧ (∀ i, IsClosed (D i)) ∧ (∀ i, Convex ℝ (D i)) ∧
      (∀ i, MapsTo (loopLayer W b g) (D i) (D i)) ∧
      (∀ i, K i ∈ Ico (0 : ℝ) 1) ∧
      (∀ i, ∀ x ∈ D i, ∀ j : Fin 2,
        |deriv g ((W.mulVec x) j + b j)| * (∑ k : Fin 2, |W j k|) ≤ K i) ∧
      (∃ p : Fin 2 → Fin 2 → ℝ,
        (∀ i, IsFixedPtOn (D i) (loopLayer W b g) (p i)) ∧
        Pairwise (fun i₁ i₂ ↦ p i₁ ≠ p i₂) ∧
        ∀ i, ∃ ε > (0 : ℝ), ∃ c > (0 : ℝ), ∀ x₀ ∈ D i, ‖x₀ - p i‖ ≤ ε →
          Tendsto (fun L ↦ loopedNN W b g L x₀) atTop (𝓝 (p i)) ∧
          ∀ L : ℕ, 2 ≤ L → ‖loopedNN W b g L x₀ - p i‖ ≤ K i ^ L * (c * ε)) := by
  let W : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1 / 16; 1 / 16, 1]
  let b : Fin 2 → ℝ := ![1 / 64, -1 / 64]
  let g : ℝ → ℝ := fun z ↦ (6 * z - z ^ 3) / 4
  let g' : ℝ → ℝ := fun z ↦ (6 - 3 * z ^ 2) / 4
  let D : Fin 2 → Set (Fin 2 → ℝ) :=
    ![Set.pi univ fun _ : Fin 2 ↦ Icc (13 / 10 : ℝ) (3 / 2),
      Set.pi univ fun _ : Fin 2 ↦ Icc (-3 / 2 : ℝ) (-13 / 10)]
  let K : Fin 2 → ℝ := fun _ ↦ 3 / 4
  have hgDeriv : ∀ z : ℝ, HasDerivAt g (g' z) z := by
    intro z
    simpa [g, g'] using (((hasDerivAt_id z).const_mul 6).sub (hasDerivAt_pow 3 z)).div_const 4
  have hgDiff : Differentiable ℝ g := fun z ↦ (hgDeriv z).differentiableAt
  have hDisj : Pairwise fun i₁ i₂ ↦ Disjoint (D i₁) (D i₂) := by
    intro i₁ i₂ hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    fin_cases i₁ <;> fin_cases i₂
    · exact hne rfl
    · have h1 : (13 / 10 : ℝ) ≤ x 0 := (hx₁ 0 (mem_univ 0)).1
      have h2 : x 0 ≤ -(13 / 10 : ℝ) := by linarith [(hx₂ 0 (mem_univ 0)).2]
      linarith
    · have h1 : x 0 ≤ -(13 / 10 : ℝ) := by linarith [(hx₁ 0 (mem_univ 0)).2]
      have h2 : (13 / 10 : ℝ) ≤ x 0 := (hx₂ 0 (mem_univ 0)).1
      linarith
    · exact hne rfl
  have hDne : ∀ i, (D i).Nonempty := by
    intro i
    fin_cases i
    · exact ⟨fun _ ↦ 7 / 5, fun j _ ↦ ⟨by norm_num, by norm_num⟩⟩
    · exact ⟨fun _ ↦ -(7 / 5), fun j _ ↦ ⟨by norm_num, by norm_num⟩⟩
  have hDcl : ∀ i, IsClosed (D i) := by
    intro i
    fin_cases i <;> exact isClosed_set_pi fun _ _ ↦ isClosed_Icc
  have hDconv : ∀ i, Convex ℝ (D i) := by
    intro i
    fin_cases i <;> exact convex_pi fun _ _ ↦ convex_Icc _ _
  have hmul0 : ∀ x : Fin 2 → ℝ, (W.mulVec x) 0 + b 0 = x 0 + (1 / 16) * x 1 + 1 / 64 := by
    intro x
    simp [W, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hmul1 : ∀ x : Fin 2 → ℝ, (W.mulVec x) 1 + b 1 = (1 / 16) * x 0 + x 1 - 1 / 64 := by
    intro x
    simp [W, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  have hz0 : ∀ x ∈ D 0, ∀ j : Fin 2,
      (13 / 10 : ℝ) ≤ (W.mulVec x) j + b j ∧ (W.mulVec x) j + b j ≤ 33 / 20 := by
    intro x hx j
    have hx0 := hx 0 (mem_univ 0)
    have hx1 := hx 1 (mem_univ 1)
    fin_cases j <;> dsimp
    · rw [hmul0]
      constructor <;> linarith [hx0.1, hx0.2, hx1.1, hx1.2]
    · rw [hmul1]
      constructor <;> linarith [hx0.1, hx0.2, hx1.1, hx1.2]
  have hz1 : ∀ x ∈ D 1, ∀ j : Fin 2,
      (13 / 10 : ℝ) ≤ -((W.mulVec x) j + b j) ∧ -((W.mulVec x) j + b j) ≤ 33 / 20 := by
    intro x hx j
    have hx0 := hx 0 (mem_univ 0)
    have hx1 := hx 1 (mem_univ 1)
    fin_cases j <;> dsimp
    · rw [hmul0]
      constructor <;> linarith [hx0.1, hx0.2, hx1.1, hx1.2]
    · rw [hmul1]
      constructor <;> linarith [hx0.1, hx0.2, hx1.1, hx1.2]
  have hMap : ∀ i, MapsTo (loopLayer W b g) (D i) (D i) := by
    intro i x hx
    fin_cases i
    · intro j _
      obtain ⟨hlo, hhi, _⟩ := cubic_pos_box_bounds (hz0 x hx j).1 (hz0 x hx j).2
      exact ⟨hlo, hhi⟩
    · intro j _
      obtain ⟨hlo, hhi, _⟩ := cubic_pos_box_bounds (hz1 x hx j).1 (hz1 x hx j).2
      have hsym : g ((W.mulVec x) j + b j) = -g (-((W.mulVec x) j + b j)) := by
        dsimp [g]
        ring
      rw [loopLayer_apply, hsym]
      dsimp only [g] at hlo hhi ⊢
      exact ⟨by linarith, by linarith⟩
  have hK : ∀ i, K i ∈ Ico (0 : ℝ) 1 := fun _ ↦ ⟨by norm_num, by norm_num⟩
  have hRowW : ∀ j : Fin 2, ∑ k : Fin 2, |W j k| = 17 / 16 := by
    intro j
    fin_cases j <;> simp [W, Fin.sum_univ_two] <;> norm_num
  have hBound : ∀ i, ∀ x ∈ D i, ∀ j : Fin 2,
      |deriv g ((W.mulVec x) j + b j)| * (∑ k : Fin 2, |W j k|) ≤ K i := by
    intro i x hx j
    rw [(hgDeriv ((W.mulVec x) j + b j)).deriv, hRowW j]
    have hd : |g' ((W.mulVec x) j + b j)| ≤ 3 / 5 := by
      fin_cases i
      · exact (cubic_pos_box_bounds (hz0 x hx j).1 (hz0 x hx j).2).2.2
      · have hsym : g' ((W.mulVec x) j + b j) = g' (-((W.mulVec x) j + b j)) := by
          dsimp [g']
          ring
        rw [hsym]
        exact (cubic_pos_box_bounds (hz1 x hx j).1 (hz1 x hx j).2).2.2
    have hmul : |g' ((W.mulVec x) j + b j)| * (17 / 16) ≤ (3 / 5) * (17 / 16) :=
      mul_le_mul_of_nonneg_right hd (by norm_num)
    exact le_trans hmul (by norm_num [K])
  have hFix :=
    general_loopedNN_fixedPoints_of_differentiable W b hgDiff D hDisj hDne hDcl hDconv hMap K
      hK hBound
  refine ⟨W, b, g, D, K, ?_, ?_, ?_, ?_, hgDiff, hDisj, hDne, hDcl, hDconv, hMap, hK,
    hBound, hFix⟩
  · norm_num [W]
  · norm_num [W]
  · norm_num [b]
  · norm_num [b]

end Witness

end Papers.arxiv_2410_11279
