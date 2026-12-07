module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco J. Aragón-Artacho, Weiwei Cai,
   Yair Censor, Aviv Gibali, Chongyuan Shui, and David Torregrosa-Belén, "Approaches to iterative
   algorithms for solving nonlinear equations with an application in tomographic absorption
   spectroscopy", arXiv:2405.08635 (v1), https://arxiv.org/abs/2405.08635v1. Original paper
   copyright (c) 2024 the author(s) (supplied notice: (c) 2022 Communications in Optimization
   Theory), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors or copyright holders is implied.
   See README.md. -/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2405_08635.DescentPairs
public import Papers.arxiv_2405_08635.FixedPoint
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Tomographic Absorption Spectroscopy and Boltzmann Descent Pairs

This module formalizes the physical modeling, discretized inverse problems, and descent-pair
verification for multi-spectral Tomographic Absorption Spectroscopy (TAS) in Sections 4.1–4.3 of
Aragón-Artacho, Cai, Censor, Gibali, Shui, and Torregrosa-Belén, *Approaches to iterative
algorithms for solving nonlinear equations with an application in tomographic absorption
spectroscopy* (`arXiv:2405.08635v1`):

1. **Beer–Lambert law and discretized forward model**: logarithmic absorbance
   `beerLambertAbsorbance`, path integral `beerLambertIntegral` (`beerLambertIntegral_const`),
   pixelwise absorption `pixelAbsorptionOp`, and tomographic projection `tasForwardOp`.
2. **Nonlinear TAS, two-stage linear TAS, and Nonlinear Fitting (NF)**: coupled least-squares
   objective `nonlinearTasObj`, two-stage equivalence (`tasForwardOp_eq_of_two_stage`,
   `two_stage_iff_tasForwardOp_eq_of_injective`), and NF trust-region model and step acceptance
   (`nfQuadModel`, `nfPixelStep`, `nfPixelStep_sq_sub_le`).
3. **Positive orthant and Boltzmann/Arrhenius operators**: `positiveOrthant`, temperature factor
   `boltzmannBetaTilde`, diagonal-linear operator `boltzmannBeta`, and pivot-normalized ratio
   `boltzmannRatio` (`ratioOp_boltzmannBetaTilde_eq_boltzmannRatio`).
4. **Exact gradients, repaired descent theorems, and multi-wavelength identifiability**: exact
   derivatives and gradients for `tasTempObj` and `tasConcObj`, sharp descent-direction and
   `IsRatioDescentFamilyOn` theorems on $\mathbb{R}_{++}^M$, boundary counterexamples, two-color
   identifiability (`eq_of_isNonlinearSystemSol_boltzmannBeta`), and an intended-domain DPA
   benchmark (`exists_multispectral_tas_dpa_benchmark_fin2_fin3`).

## Main declarations

- `Papers.arxiv_2405_08635.beerLambertAbsorbance`, `Papers.arxiv_2405_08635.beerLambertIntegral`,
  `Papers.arxiv_2405_08635.pixelAbsorptionOp`, `Papers.arxiv_2405_08635.tasForwardOp`,
  `Papers.arxiv_2405_08635.nonlinearTasObj`, `Papers.arxiv_2405_08635.nfQuadModel`,
  `Papers.arxiv_2405_08635.nfPixelStep`
- `Papers.arxiv_2405_08635.positiveOrthant`, `Papers.arxiv_2405_08635.boltzmannBetaTilde`,
  `Papers.arxiv_2405_08635.boltzmannBeta`, `Papers.arxiv_2405_08635.boltzmannRatio`,
  `Papers.arxiv_2405_08635.isDiagLinearSecond_boltzmannBeta`,
  `Papers.arxiv_2405_08635.ratioOp_boltzmannBetaTilde_eq_boltzmannRatio`
- `Papers.arxiv_2405_08635.tasTempResidual`, `Papers.arxiv_2405_08635.tasTempObj`,
  `Papers.arxiv_2405_08635.gradient_tasTempObj`,
  `Papers.arxiv_2405_08635.isDescentDirection_tasTempObj`,
  `Papers.arxiv_2405_08635.isDescentPairOn_boltzmannRatio`
- `Papers.arxiv_2405_08635.not_isDescentDirection_tasTempObj_at_solution_fin2`,
  `Papers.arxiv_2405_08635.not_isDescentDirection_tasTempObj_of_tied_min_fin2`,
  `Papers.arxiv_2405_08635.boltzmannRatio_deriv_ne_double_prefactor`
- `Papers.arxiv_2405_08635.tasConcResidual`, `Papers.arxiv_2405_08635.tasConcObj`,
  `Papers.arxiv_2405_08635.gradient_tasConcObj`,
  `Papers.arxiv_2405_08635.isDescentDirection_tasConcObj`,
  `Papers.arxiv_2405_08635.isRatioDescentFamilyOn_boltzmannBeta`,
  `Papers.arxiv_2405_08635.not_isDescentDirection_tasConcObj_at_solution_fin2`
- `Papers.arxiv_2405_08635.eq_of_isNonlinearSystemSol_boltzmannBeta`,
  `Papers.arxiv_2405_08635.exists_multispectral_tas_dpa_benchmark_fin2_fin3`

## Source correspondence

- `COT_tem-_Rev_AFP_110524.tex` (`arXiv:2405.08635v1`), Sections 4.1–4.3 (lines 592–926):
  - Eqs. (4.1)–(4.2) (lines 613, 653):
    `beerLambertAbsorbance`, `beerLambertAbsorbance_pos_of_lt`, `beerLambertAbsorbance_self`,
    `exp_neg_beerLambertAbsorbance`, `beerLambertIntegral`, `beerLambertIntegral_const`.
  - Eqs. (4.3)–(4.5) (lines 668–708):
    `pixelAbsorptionOp`, `tasForwardOp`, `tasForwardOp_apply`,
    `forall_beam_sum_eq_iff_tasForwardOp_eq`.
  - Eq. (4.6) (line 724): `nonlinearTasObj`, `nonlinearTasObj_nonneg`,
    `nonlinearTasObj_eq_zero_iff`, `isMin_nonlinearTasObj_of_sol`.
  - Eq. (4.7) (line 754) and Algorithm 3 (lines 788–802):
    `tasForwardOp_eq_of_two_stage`, `two_stage_iff_tasForwardOp_eq_of_injective`, `nfQuadModel`,
    `nfQuadModel_le_zero_of_isMinOn`, `nfPixelStep`, `nfPixelStep_sq_sub_le`.
  - Eqs. (4.8)–(4.12) (Remark 2, lines 822–860):
    `positiveOrthant`, `positiveOrthant_subset_nonzeroVec`, `isOpen_positiveOrthant`,
    `boltzmannBetaTilde`, `boltzmannBeta`, `boltzmannBeta_eq_pixelAbsorptionOp`, `boltzmannRatio`,
    `boltzmannBetaTilde_mem_positiveOrthant`, `boltzmannBeta_mem_positiveOrthant`,
    `boltzmannRatio_mem_positiveOrthant`, `isDiagLinearSecond_boltzmannBeta`,
    `ratioOp_boltzmannBetaTilde_eq_boltzmannRatio`.
  - Lemma 4.1 (Eqs. (4.13)–(4.17), lines 865–898):
    `tasTempResidual`, `tasTempObj`, `deriv_boltzmannRatio_scalar`,
    `lineDeriv_boltzmannRatio_coord`, `differentiableAt_tasTempObj`, `gradient_tasTempObj`,
    `inner_gradient_tasTempObj`, `isDescentDirection_tasTempObj`, `isDescentPairOn_boltzmannRatio`,
    `not_isDescentDirection_tasTempObj_at_solution_fin2`,
    `not_isDescentDirection_tasTempObj_of_tied_min_fin2`,
    `boltzmannRatio_deriv_ne_double_prefactor`.
  - Lemma 4.2 (Eqs. (4.18)–(4.21), lines 899–923): `tasConcResidual`, `tasConcObj`,
    `differentiableAt_tasConcObj`, `gradient_tasConcObj`, `inner_gradient_tasConcObj`,
    `isDescentDirection_tasConcObj`, `isDescentDirection_tasConcObj_boltzmannBetaTilde`,
    `isDescentPair_diagLin_of_mem_positiveOrthant`, `isRatioDescentFamilyOn_boltzmannBeta`,
    `not_isDescentDirection_tasConcObj_at_solution_fin2`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2405_08635

/-! ### Beer–Lambert Law and Discretized Tomographic Forward Model -/

section BeerLambertAndForwardModel

/-- Logarithmic Beer–Lambert absorbance $\ln(I_0 / I_t)$ for incident/transmitted intensities. -/
@[expose]
noncomputable def beerLambertAbsorbance (I0 It : ℝ) : ℝ := Real.log (I0 / It)

/-- Function-level definitional equality for `beerLambertAbsorbance`. -/
theorem beerLambertAbsorbance_def : beerLambertAbsorbance = fun I0 It ↦ Real.log (I0 / It) := rfl

@[simp, grind =] theorem beerLambertAbsorbance_apply (I0 It : ℝ) :
    beerLambertAbsorbance I0 It = Real.log (I0 / It) := rfl

/-- When $0 < I_t < I_0$, the Beer–Lambert absorbance is strictly positive. -/
theorem beerLambertAbsorbance_pos_of_lt {I0 It : ℝ} (hIt : 0 < It) (hlt : It < I0) :
    0 < beerLambertAbsorbance I0 It := by
  rw [beerLambertAbsorbance_apply]; exact Real.log_pos ((one_lt_div hIt).mpr hlt)

/-- Zero attenuation ($I_t = I_0 > 0$) yields zero Beer–Lambert absorbance. -/
theorem beerLambertAbsorbance_self {I0 : ℝ} (hI0 : 0 < I0) : beerLambertAbsorbance I0 I0 = 0 := by
  rw [beerLambertAbsorbance_apply, div_self hI0.ne', Real.log_one]

/-- Exponential attenuation identity $\exp(-b) = I_t / I_0$ for $I_0, I_t > 0$. -/
theorem exp_neg_beerLambertAbsorbance {I0 It : ℝ} (hI0 : 0 < I0) (hIt : 0 < It) :
    Real.exp (-beerLambertAbsorbance I0 It) = It / I0 := by
  rw [beerLambertAbsorbance_apply, Real.exp_neg, Real.exp_log (div_pos hI0 hIt), inv_div]

/-- Continuous Beer–Lambert line-of-sight integral $\int_0^L P S(x(s)) y(s)\,ds$. -/
@[expose]
noncomputable def beerLambertIntegral (P : ℝ) (S : ℝ → ℝ) (x y : ℝ → ℝ) (L : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..L, P * S (x s) * y s

/-- Function-level definitional equality for `beerLambertIntegral`. -/
theorem beerLambertIntegral_def (P : ℝ) (S : ℝ → ℝ) (x y : ℝ → ℝ) :
    beerLambertIntegral P S x y = fun L ↦ ∫ s in (0 : ℝ)..L, P * S (x s) * y s := rfl

@[simp, grind =] theorem beerLambertIntegral_apply (P : ℝ) (S : ℝ → ℝ) (x y : ℝ → ℝ) (L : ℝ) :
    beerLambertIntegral P S x y L = ∫ s in (0 : ℝ)..L, P * S (x s) * y s := rfl

/-- On a spatially homogeneous segment $(x_0, y_0)$, `beerLambertIntegral` equals
$P S(x_0) y_0 L$. -/
theorem beerLambertIntegral_const (P : ℝ) (S : ℝ → ℝ) (x₀ y₀ L : ℝ) :
    beerLambertIntegral P S (fun _ ↦ x₀) (fun _ ↦ y₀) L = P * S x₀ * y₀ * L := by
  rw [beerLambertIntegral_apply, intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring

/-- Pixelwise absorption coefficient operator evaluating $\alpha_k(x_j, y_j)$ at each pixel $j$. -/
@[expose]
def pixelAbsorptionOp {M W : ℕ} (α : Fin W → ℝ × ℝ → ℝ) (k : Fin W)
    (p : EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M)) : EuclideanSpace ℝ (Fin M) :=
  (WithLp.equiv 2 (Fin M → ℝ)).symm fun j ↦ α k (p.1 j, p.2 j)

/-- Definitional equality for `pixelAbsorptionOp`. -/
theorem pixelAbsorptionOp_def {M W : ℕ} (α : Fin W → ℝ × ℝ → ℝ) (k : Fin W)
    (p : EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M)) :
    pixelAbsorptionOp α k p = (WithLp.equiv 2 (Fin M → ℝ)).symm fun j ↦ α k (p.1 j, p.2 j) := rfl

@[simp, grind =] theorem pixelAbsorptionOp_apply {M W : ℕ} (α : Fin W → ℝ × ℝ → ℝ) (k : Fin W)
    (p : EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M)) (j : Fin M) :
    pixelAbsorptionOp α k p j = α k (p.1 j, p.2 j) := rfl

/-- Discretized TAS forward operator $L \alpha_k(x, y) \in \mathbb{R}^N$ via chord-length matrix
$L \in \mathbb{R}^{N \times M}$. -/
@[expose]
noncomputable def tasForwardOp {M N W : ℕ} (L : Matrix (Fin N) (Fin M) ℝ)
    (α : Fin W → ℝ × ℝ → ℝ) (k : Fin W)
    (p : EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M)) : EuclideanSpace ℝ (Fin N) :=
  Matrix.toEuclideanLin L (pixelAbsorptionOp α k p)

/-- Definitional equality for `tasForwardOp`. -/
theorem tasForwardOp_def {M N W : ℕ} (L : Matrix (Fin N) (Fin M) ℝ) (α : Fin W → ℝ × ℝ → ℝ)
    (k : Fin W) (p : EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M)) :
    tasForwardOp L α k p = Matrix.toEuclideanLin L (pixelAbsorptionOp α k p) := rfl

/-- Beamwise evaluation of `tasForwardOp`: $(L \alpha_k(x, y))_i = \sum_j L_{i,j} \alpha_k(x_j,
y_j)$. -/
@[simp, grind =] theorem tasForwardOp_apply {M N W : ℕ} (L : Matrix (Fin N) (Fin M) ℝ)
    (α : Fin W → ℝ × ℝ → ℝ) (k : Fin W)
    (p : EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M)) (i : Fin N) :
    tasForwardOp L α k p i = ∑ j, L i j * α k (p.1 j, p.2 j) := by
  simp [tasForwardOp, Matrix.mulVec, dotProduct]

/-- Equivalence between the scalar beam sums $b_i^k = \sum_j \alpha_k(x_j, y_j) L_{i,j}$ and the
vector system $b^k = L \alpha_k(x, y)$ on $\mathbb{R}^N$. -/
theorem forall_beam_sum_eq_iff_tasForwardOp_eq {M N W : ℕ} {L : Matrix (Fin N) (Fin M) ℝ}
    {α : Fin W → ℝ × ℝ → ℝ} {b : Fin W → EuclideanSpace ℝ (Fin N)}
    {x y : EuclideanSpace ℝ (Fin M)} :
    (∀ k i, b k i = ∑ j, α k (x j, y j) * L i j) ↔ ∀ k, tasForwardOp L α k (x, y) = b k := by
  refine forall_congr' fun k ↦ ?_
  rw [PiLp.ext_iff]; refine forall_congr' fun i ↦ ?_
  rw [tasForwardOp_apply, eq_comm]
  have hsum : (∑ j, α k (x j, y j) * L i j) = ∑ j, L i j * α k ((x, y).1 j, (x, y).2 j) :=
    Finset.sum_congr rfl fun j _ ↦ mul_comm (α k (x j, y j)) (L i j)
  rw [hsum]

end BeerLambertAndForwardModel

/-! ### Nonlinear TAS Objective, Two-Stage Linear TAS, and Nonlinear Fitting Step -/

section NonlinearAndLinearTAS

/-- Coupled least-squares objective $\frac{1}{2} \sum_k \|b^k - L \alpha_k(x, y)\|^2$ of nonlinear
TAS. -/
@[expose]
noncomputable def nonlinearTasObj {M N W : ℕ} (L : Matrix (Fin N) (Fin M) ℝ)
    (α : Fin W → ℝ × ℝ → ℝ) (b : Fin W → EuclideanSpace ℝ (Fin N))
    (p : EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M)) : ℝ :=
  (1 / 2 : ℝ) * ∑ k, ‖b k - tasForwardOp L α k p‖ ^ 2

/-- Function-level definitional equality for `nonlinearTasObj`. -/
theorem nonlinearTasObj_def {M N W : ℕ} (L : Matrix (Fin N) (Fin M) ℝ)
    (α : Fin W → ℝ × ℝ → ℝ) (b : Fin W → EuclideanSpace ℝ (Fin N)) :
    nonlinearTasObj L α b = fun p ↦ (1 / 2 : ℝ) * ∑ k, ‖b k - tasForwardOp L α k p‖ ^ 2 := rfl

@[simp, grind =] theorem nonlinearTasObj_apply {M N W : ℕ} (L : Matrix (Fin N) (Fin M) ℝ)
    (α : Fin W → ℝ × ℝ → ℝ) (b : Fin W → EuclideanSpace ℝ (Fin N))
    (p : EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M)) :
    nonlinearTasObj L α b p = (1 / 2 : ℝ) * ∑ k, ‖b k - tasForwardOp L α k p‖ ^ 2 := rfl

/-- Nonnegativity of `nonlinearTasObj`. -/
theorem nonlinearTasObj_nonneg {M N W : ℕ} (L : Matrix (Fin N) (Fin M) ℝ)
    (α : Fin W → ℝ × ℝ → ℝ) (b : Fin W → EuclideanSpace ℝ (Fin N))
    (p : EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M)) :
    0 ≤ nonlinearTasObj L α b p := by
  rw [nonlinearTasObj_apply]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- `nonlinearTasObj` vanishes at $p$ if and only if $L \alpha_k(p) = b^k$ for all $k$. -/
theorem nonlinearTasObj_eq_zero_iff {M N W : ℕ} {L : Matrix (Fin N) (Fin M) ℝ}
    {α : Fin W → ℝ × ℝ → ℝ} {b : Fin W → EuclideanSpace ℝ (Fin N)}
    {p : EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M)} :
    nonlinearTasObj L α b p = 0 ↔ ∀ k, tasForwardOp L α k p = b k := by
  rw [nonlinearTasObj_apply, mul_eq_zero, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  have hhalf : (1 / 2 : ℝ) ≠ 0 := by norm_num
  simp only [hhalf, false_or, Finset.mem_univ, forall_true_left, sq_eq_zero_iff, norm_eq_zero,
    sub_eq_zero]
  exact forall_congr' fun _ ↦ eq_comm

/-- Every exact solution $p^*$ of $L \alpha_k(p^*) = b^k$ minimizes `nonlinearTasObj` on any subset
$U \subseteq \mathbb{R}^M \times \mathbb{R}^M$. -/
theorem isMin_nonlinearTasObj_of_sol {M N W : ℕ} {L : Matrix (Fin N) (Fin M) ℝ}
    {α : Fin W → ℝ × ℝ → ℝ} {b : Fin W → EuclideanSpace ℝ (Fin N)}
    {pStar : EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M)}
    (U : Set (EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M)))
    (hsol : ∀ k, tasForwardOp L α k pStar = b k) :
    IsMinOn (nonlinearTasObj L α b) U pStar := fun p _ ↦ by
  rw [nonlinearTasObj_eq_zero_iff.mpr hsol]; exact nonlinearTasObj_nonneg L α b p

/-- Soundness of the two-stage linear TAS reduction: if $L a^k = b^k$ and $(x, y)$ solves
$\alpha_k(x, y) = a^k$ for all $k$, then $(x, y)$ solves $L \alpha_k(x, y) = b^k$. -/
theorem tasForwardOp_eq_of_two_stage {M N W : ℕ} {L : Matrix (Fin N) (Fin M) ℝ}
    {α : Fin W → ℝ × ℝ → ℝ} {a : Fin W → EuclideanSpace ℝ (Fin M)}
    {b : Fin W → EuclideanSpace ℝ (Fin N)} {x y : EuclideanSpace ℝ (Fin M)}
    (ha : ∀ k, Matrix.toEuclideanLin L (a k) = b k)
    (hxy : IsNonlinearSystemSol (pixelAbsorptionOp α) a x y) :
    ∀ k, tasForwardOp L α k (x, y) = b k := fun k ↦ by
  rw [tasForwardOp_def, isNonlinearSystemSol_iff.mp hxy k, ha k]

/-- Exact equivalence of the two-stage linear TAS reduction when $L$ is injective. -/
theorem two_stage_iff_tasForwardOp_eq_of_injective {M N W : ℕ} {L : Matrix (Fin N) (Fin M) ℝ}
    {α : Fin W → ℝ × ℝ → ℝ} {a : Fin W → EuclideanSpace ℝ (Fin M)}
    {b : Fin W → EuclideanSpace ℝ (Fin N)} {x y : EuclideanSpace ℝ (Fin M)}
    (hL : Function.Injective (Matrix.toEuclideanLin L))
    (ha : ∀ k, Matrix.toEuclideanLin L (a k) = b k) :
    IsNonlinearSystemSol (pixelAbsorptionOp α) a x y ↔ ∀ k, tasForwardOp L α k (x, y) = b k :=
  ⟨tasForwardOp_eq_of_two_stage ha, fun h ↦ isNonlinearSystemSol_iff.mpr fun k ↦ hL <| by
    rw [← tasForwardOp_def, h k, ha k]⟩

/-- Local quadratic trust-region model $\frac{1}{2} \langle s, H s \rangle + \langle g, s \rangle$
of the pixelwise Nonlinear Fitting (NF) method. -/
@[expose]
noncomputable def nfQuadModel (g : EuclideanSpace ℝ (Fin 2)) (H : Matrix (Fin 2) (Fin 2) ℝ)
    (s : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * inner ℝ s (Matrix.toEuclideanLin H s) + inner ℝ g s

/-- Function-level definitional equality for `nfQuadModel`. -/
theorem nfQuadModel_def (g : EuclideanSpace ℝ (Fin 2)) (H : Matrix (Fin 2) (Fin 2) ℝ) :
    nfQuadModel g H =
      fun s ↦ (1 / 2 : ℝ) * inner ℝ s (Matrix.toEuclideanLin H s) + inner ℝ g s := rfl

@[simp, grind =] theorem nfQuadModel_apply (g : EuclideanSpace ℝ (Fin 2))
    (H : Matrix (Fin 2) (Fin 2) ℝ) (s : EuclideanSpace ℝ (Fin 2)) :
    nfQuadModel g H s =
      (1 / 2 : ℝ) * inner ℝ s (Matrix.toEuclideanLin H s) + inner ℝ g s := rfl

/-- Any minimizer $s^*$ of `nfQuadModel g H` on $\{s \mid \|s\| \le \delta\}$ ($\delta \ge 0$)
satisfies $\mathrm{nfQuadModel}\,g\,H\,s^* \le 0$. -/
theorem nfQuadModel_le_zero_of_isMinOn {g : EuclideanSpace ℝ (Fin 2)}
    {H : Matrix (Fin 2) (Fin 2) ℝ} {δ : ℝ} {sStar : EuclideanSpace ℝ (Fin 2)}
    (hδ : 0 ≤ δ) (hmin : IsMinOn (nfQuadModel g H) {s | ‖s‖ ≤ δ} sStar) :
    nfQuadModel g H sStar ≤ 0 := by
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ {s : EuclideanSpace ℝ (Fin 2) | ‖s‖ ≤ δ} := by
    simpa only [Set.mem_ofPred_eq, norm_zero] using hδ
  simpa only [nfQuadModel_apply, map_zero, inner_zero_left, inner_zero_right, mul_zero,
    add_zero] using isMinOn_iff.mp hmin 0 h0

/-- Pixelwise NF step-acceptance update accepting $(x_j + s_0, y_j + s_1)$ iff it strictly reduces
$(a_j^k - \alpha_k(\cdot))^2$. -/
@[expose]
noncomputable def nfPixelStep (αk : ℝ × ℝ → ℝ) (ajk : ℝ) (p : ℝ × ℝ)
    (s : EuclideanSpace ℝ (Fin 2)) : ℝ × ℝ :=
  if (ajk - αk (p.1 + s 0, p.2 + s 1)) ^ 2 < (ajk - αk p) ^ 2 then (p.1 + s 0, p.2 + s 1) else p

/-- Definitional equality for `nfPixelStep`. -/
theorem nfPixelStep_def (αk : ℝ × ℝ → ℝ) (ajk : ℝ) (p : ℝ × ℝ) (s : EuclideanSpace ℝ (Fin 2)) :
    nfPixelStep αk ajk p s =
      if (ajk - αk (p.1 + s 0, p.2 + s 1)) ^ 2 < (ajk - αk p) ^ 2 then
        (p.1 + s 0, p.2 + s 1)
      else p := rfl

@[simp, grind =] theorem nfPixelStep_zero (αk : ℝ × ℝ → ℝ) (ajk : ℝ) (p : ℝ × ℝ) :
    nfPixelStep αk ajk p 0 = p := by simp [nfPixelStep]

/-- Every pixelwise NF update monotonically non-increases $(a_j^k - \alpha_k(\cdot))^2$. -/
theorem nfPixelStep_sq_sub_le (αk : ℝ × ℝ → ℝ) (ajk : ℝ) (p : ℝ × ℝ)
    (s : EuclideanSpace ℝ (Fin 2)) :
    (ajk - αk (nfPixelStep αk ajk p s)) ^ 2 ≤ (ajk - αk p) ^ 2 := by
  rw [nfPixelStep_def]; split_ifs with h
  · exact h.le
  · exact le_rfl

end NonlinearAndLinearTAS

/-! ### Positive Orthant and Boltzmann/Arrhenius TAS Operators -/

section BoltzmannOperators

/-- The strictly positive orthant $\mathbb{R}_{++}^M = \{x \mid \forall j,\, 0 < x_j\}$ of
`EuclideanSpace ℝ (Fin M)`. -/
@[expose]
def positiveOrthant (M : ℕ) : Set (EuclideanSpace ℝ (Fin M)) := {x | ∀ j, 0 < x j}

/-- Definitional characterization of `positiveOrthant`. -/
theorem positiveOrthant_def (M : ℕ) : positiveOrthant M = {x | ∀ j, 0 < x j} := rfl

@[simp, grind =] theorem mem_positiveOrthant_iff {M : ℕ} {x : EuclideanSpace ℝ (Fin M)} :
    x ∈ positiveOrthant M ↔ ∀ j, 0 < x j := Iff.rfl

/-- Inclusion $\mathbb{R}_{++}^M \subseteq \mathbb{R}_{\neq 0}^M$. -/
theorem positiveOrthant_subset_nonzeroVec (M : ℕ) : positiveOrthant M ⊆ nonzeroVec M :=
  fun _ hx ↦ mem_nonzeroVec_iff.mpr fun j ↦ (mem_positiveOrthant_iff.mp hx j).ne'

/-- The positive orthant $\mathbb{R}_{++}^M$ is open in `EuclideanSpace ℝ (Fin M)`. -/
theorem isOpen_positiveOrthant (M : ℕ) : IsOpen (positiveOrthant M) := by
  have heq : positiveOrthant M = ⋂ j : Fin M, {x : EuclideanSpace ℝ (Fin M) | 0 < x j} := by
    ext x; simp only [mem_positiveOrthant_iff, mem_iInter, Set.mem_ofPred_eq]
  rw [heq]
  exact isOpen_iInter_of_finite fun j ↦
    isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ ↦ ℝ) j)

/-- Boltzmann/Arrhenius temperature-dependent absorption factor
$(\widetilde{\beta}_k(x))_j = P S_k \exp(-E_k (x_j^{-1} - T_0^{-1}))$. -/
@[expose]
noncomputable def boltzmannBetaTilde {M W : ℕ} (P : ℝ) (S E : Fin W → ℝ) (T0 : ℝ)
    (k : Fin W) (x : EuclideanSpace ℝ (Fin M)) : EuclideanSpace ℝ (Fin M) :=
  (WithLp.equiv 2 (Fin M → ℝ)).symm fun j ↦ P * S k * Real.exp (-E k * ((x j)⁻¹ - T0⁻¹))

/-- Definitional equality for `boltzmannBetaTilde`. -/
theorem boltzmannBetaTilde_def {M W : ℕ} (P : ℝ) (S E : Fin W → ℝ) (T0 : ℝ)
    (k : Fin W) (x : EuclideanSpace ℝ (Fin M)) :
    boltzmannBetaTilde P S E T0 k x =
      (WithLp.equiv 2 (Fin M → ℝ)).symm fun j ↦
        P * S k * Real.exp (-E k * ((x j)⁻¹ - T0⁻¹)) := rfl

@[simp, grind =] theorem boltzmannBetaTilde_apply {M W : ℕ} (P : ℝ) (S E : Fin W → ℝ) (T0 : ℝ)
    (k : Fin W) (x : EuclideanSpace ℝ (Fin M)) (j : Fin M) :
    boltzmannBetaTilde P S E T0 k x j = P * S k * Real.exp (-E k * ((x j)⁻¹ - T0⁻¹)) := rfl

/-- When $P > 0$ and $S_k > 0$, `boltzmannBetaTilde P S E T0 k x` lies in $\mathbb{R}_{++}^M$. -/
theorem boltzmannBetaTilde_mem_positiveOrthant {M W : ℕ} {P : ℝ} {S : Fin W → ℝ}
    (E : Fin W → ℝ) (T0 : ℝ) {k : Fin W} (hP : 0 < P) (hSk : 0 < S k)
    (x : EuclideanSpace ℝ (Fin M)) :
    boltzmannBetaTilde P S E T0 k x ∈ positiveOrthant M :=
  mem_positiveOrthant_iff.mpr fun j ↦ by
    rw [boltzmannBetaTilde_apply]; exact mul_pos (mul_pos hP hSk) (Real.exp_pos _)

/-- Coupled Boltzmann/Arrhenius TAS absorption operator
$\beta_k(x, y) = \mathrm{diag}(\widetilde{\beta}_k(x)) y$. -/
@[expose]
noncomputable def boltzmannBeta {M W : ℕ} (P : ℝ) (S E : Fin W → ℝ) (T0 : ℝ) (k : Fin W)
    (p : EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M)) : EuclideanSpace ℝ (Fin M) :=
  diagLin (boltzmannBetaTilde P S E T0 k p.1) p.2

/-- Definitional equality for `boltzmannBeta`. -/
theorem boltzmannBeta_def {M W : ℕ} (P : ℝ) (S E : Fin W → ℝ) (T0 : ℝ) (k : Fin W)
    (p : EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M)) :
    boltzmannBeta P S E T0 k p = diagLin (boltzmannBetaTilde P S E T0 k p.1) p.2 := rfl

@[simp, grind =] theorem boltzmannBeta_apply {M W : ℕ} (P : ℝ) (S E : Fin W → ℝ) (T0 : ℝ)
    (k : Fin W) (p : EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M)) (j : Fin M) :
    boltzmannBeta P S E T0 k p j =
      P * S k * Real.exp (-E k * ((p.1 j)⁻¹ - T0⁻¹)) * p.2 j := by
  rw [boltzmannBeta_def, diagLin_apply, boltzmannBetaTilde_apply]

/-- Compatibility with `pixelAbsorptionOp` for the scalar Boltzmann absorption law. -/
theorem boltzmannBeta_eq_pixelAbsorptionOp {M W : ℕ} (P : ℝ) (S E : Fin W → ℝ) (T0 : ℝ)
    (k : Fin W) (p : EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M)) :
    boltzmannBeta P S E T0 k p =
      pixelAbsorptionOp (fun q z ↦ P * S q * Real.exp (-E q * (z.1⁻¹ - T0⁻¹)) * z.2) k p := by
  ext j; rw [boltzmannBeta_apply, pixelAbsorptionOp_apply]

/-- When $P > 0$, $S_k > 0$, and $y \in \mathbb{R}_{++}^M$, `boltzmannBeta P S E T0 k (x, y)` lies
in $\mathbb{R}_{++}^M$. -/
theorem boltzmannBeta_mem_positiveOrthant {M W : ℕ} {P : ℝ} {S : Fin W → ℝ}
    (E : Fin W → ℝ) (T0 : ℝ) {k : Fin W} (x : EuclideanSpace ℝ (Fin M))
    {y : EuclideanSpace ℝ (Fin M)} (hP : 0 < P) (hSk : 0 < S k) (hy : y ∈ positiveOrthant M) :
    boltzmannBeta P S E T0 k (x, y) ∈ positiveOrthant M :=
  mem_positiveOrthant_iff.mpr fun j ↦ by
    rw [boltzmannBeta_apply]
    exact mul_pos (mul_pos (mul_pos hP hSk) (Real.exp_pos _)) (mem_positiveOrthant_iff.mp hy j)

/-- For $P > 0$ and $S_k > 0$, the Boltzmann/Arrhenius family on $\mathbb{R}^M$ satisfies
`IsDiagLinearSecond`. -/
theorem isDiagLinearSecond_boltzmannBeta (M : ℕ) {W : ℕ} {P : ℝ} {S : Fin W → ℝ}
    (E : Fin W → ℝ) (T0 : ℝ) (hP : 0 < P) (hS : ∀ k, 0 < S k) :
    IsDiagLinearSecond (boltzmannBeta (M := M) P S E T0) (boltzmannBetaTilde P S E T0) :=
  isDiagLinearSecond_iff.mpr
    ⟨fun k x ↦
      positiveOrthant_subset_nonzeroVec M (boltzmannBetaTilde_mem_positiveOrthant E T0 hP (hS k) x),
      fun k x y ↦ boltzmannBeta_def P S E T0 k (x, y)⟩

/-- Pivot-normalized Boltzmann ratio operator
$(f_k(x))_j = \frac{S_k}{S_t} \exp(-(E_k - E_t)(x_j^{-1} - T_0^{-1}))$. -/
@[expose]
noncomputable def boltzmannRatio {M W : ℕ} (S E : Fin W → ℝ) (T0 : ℝ) (t k : Fin W)
    (x : EuclideanSpace ℝ (Fin M)) : EuclideanSpace ℝ (Fin M) :=
  (WithLp.equiv 2 (Fin M → ℝ)).symm fun j ↦
    (S k / S t) * Real.exp (-(E k - E t) * ((x j)⁻¹ - T0⁻¹))

/-- Definitional equality for `boltzmannRatio`. -/
theorem boltzmannRatio_def {M W : ℕ} (S E : Fin W → ℝ) (T0 : ℝ) (t k : Fin W)
    (x : EuclideanSpace ℝ (Fin M)) :
    boltzmannRatio S E T0 t k x =
      (WithLp.equiv 2 (Fin M → ℝ)).symm fun j ↦
        (S k / S t) * Real.exp (-(E k - E t) * ((x j)⁻¹ - T0⁻¹)) := rfl

@[simp, grind =] theorem boltzmannRatio_apply {M W : ℕ} (S E : Fin W → ℝ) (T0 : ℝ) (t k : Fin W)
    (x : EuclideanSpace ℝ (Fin M)) (j : Fin M) :
    boltzmannRatio S E T0 t k x j =
      (S k / S t) * Real.exp (-(E k - E t) * ((x j)⁻¹ - T0⁻¹)) := rfl

/-- When $S_k > 0$ and $S_t > 0$, `boltzmannRatio S E T0 t k x` lies in $\mathbb{R}_{++}^M$. -/
theorem boltzmannRatio_mem_positiveOrthant {M W : ℕ} {S : Fin W → ℝ}
    (E : Fin W → ℝ) (T0 : ℝ) {t k : Fin W} (hSk : 0 < S k) (hSt : 0 < S t)
    (x : EuclideanSpace ℝ (Fin M)) :
    boltzmannRatio S E T0 t k x ∈ positiveOrthant M :=
  mem_positiveOrthant_iff.mpr fun j ↦ by
    rw [boltzmannRatio_apply]; exact mul_pos (div_pos hSk hSt) (Real.exp_pos _)

/-- Physical ratio cancellation: for $P > 0$ and $S_t > 0$, `ratioOp (boltzmannBetaTilde P S E T0)
t k` coincides identically with `boltzmannRatio S E T0 t k`, canceling pressure $P$. -/
theorem ratioOp_boltzmannBetaTilde_eq_boltzmannRatio {M W : ℕ} {P : ℝ} {S : Fin W → ℝ}
    (E : Fin W → ℝ) (T0 : ℝ) {t : Fin W} (k : Fin W) (hP : 0 < P) (hSt : 0 < S t)
    (x : EuclideanSpace ℝ (Fin M)) :
    ratioOp (boltzmannBetaTilde P S E T0) t k x = boltzmannRatio S E T0 t k x := by
  have hβt : boltzmannBetaTilde P S E T0 t x ∈ nonzeroVec M :=
    positiveOrthant_subset_nonzeroVec M (boltzmannBetaTilde_mem_positiveOrthant E T0 hP hSt x)
  ext j
  rw [ratioOp_apply_of_mem_nonzeroVec k hβt, boltzmannBetaTilde_apply, boltzmannBetaTilde_apply,
    boltzmannRatio_apply]
  have hexp : -(E k - E t) * ((x j)⁻¹ - T0⁻¹) =
      -E k * ((x j)⁻¹ - T0⁻¹) - (-E t * ((x j)⁻¹ - T0⁻¹)) := by ring
  rw [hexp, Real.exp_sub]
  have hPne : P ≠ 0 := hP.ne'
  have hStne : S t ≠ 0 := hSt.ne'
  have hexpne : Real.exp (-E t * ((x j)⁻¹ - T0⁻¹)) ≠ 0 := (Real.exp_pos _).ne'
  field_simp [hPne, hStne, hexpne]

end BoltzmannOperators

/-! ### Coordinatewise Residual Least-Squares Gradient Calculus and Helpers -/

section Helpers

private lemma hasGradientAt_coordwise_residualLeastSquares {M : ℕ}
    {φ : Fin M → ℝ → ℝ} {f : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M)}
    (hf : ∀ z j, f z j = φ j (z j)) (u x : EuclideanSpace ℝ (Fin M))
    {c : Fin M → ℝ} (hc : ∀ j, HasDerivAt (φ j) (c j) (x j)) :
    HasGradientAt (residualLeastSquares f u)
      (-diagLin ((WithLp.equiv 2 (Fin M → ℝ)).symm c) (u - f x)) x := by
  have hfun : residualLeastSquares f u =
      fun z ↦ ∑ j : Fin M, (1 / 2 : ℝ) * (u j - φ j (z j)) ^ 2 := by
    ext z; rw [residualLeastSquares_apply, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [PiLp.sub_apply, hf z j]
  rw [hfun, hasGradientAt_iff_hasFDerivAt]
  have hterm : ∀ j : Fin M,
      HasFDerivAt (fun z : EuclideanSpace ℝ (Fin M) ↦ (1 / 2 : ℝ) * (u j - φ j (z j)) ^ 2)
        ((-c j * (u j - f x j)) •
          (EuclideanSpace.proj j : StrongDual ℝ (EuclideanSpace ℝ (Fin M)))) x := fun j ↦ by
    have hsub : HasDerivAt (fun ξ : ℝ ↦ (u j : ℝ) - φ j ξ) (-c j) (x j) := by
      simpa only [zero_sub] using (hasDerivAt_const (x j) (u j : ℝ)).fun_sub (hc j)
    have hsq : HasDerivAt (fun ξ : ℝ ↦ ((u j : ℝ) - φ j ξ) ^ 2)
        (-c j * (u j - φ j (x j)) + (u j - φ j (x j)) * (-c j)) (x j) := by
      simpa only [sq] using hsub.fun_mul hsub
    have h1d : HasDerivAt (fun ξ : ℝ ↦ (1 / 2 : ℝ) * (u j - φ j ξ) ^ 2)
        (-c j * (u j - f x j)) (x j) := by
      convert hsq.const_mul (1 / 2 : ℝ) using 1; rw [hf x j]; ring
    exact show HasFDerivAt
        ((fun ξ : ℝ ↦ (1 / 2 : ℝ) * (u j - φ j ξ) ^ 2) ∘
          (EuclideanSpace.proj j : StrongDual ℝ (EuclideanSpace ℝ (Fin M)))) _ x from
      h1d.comp_hasFDerivAt x
        (EuclideanSpace.proj j : StrongDual ℝ (EuclideanSpace ℝ (Fin M))).hasFDerivAt
  convert HasFDerivAt.fun_sum (fun j _ ↦ hterm j) using 1
  ext v
  rw [InnerProductSpace.toDual_apply_apply, FunLike.coe_sum, Finset.sum_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, PiLp.neg_apply, diagLin_apply, PiLp.sub_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  change v j * -(c j * (u j - f x j)) = -c j * (u j - f x j) * v j; ring

private lemma inner_neg_diagLin_eq {M : ℕ} (w v : EuclideanSpace ℝ (Fin M)) :
    inner ℝ (-diagLin w v) v = -∑ j, w j * (v j) ^ 2 := by
  rw [inner_neg_left, PiLp.inner_apply]; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, diagLin_apply]; ring

private lemma sum_weighted_sq_pos_of_ne_zero {M : ℕ} {w v : EuclideanSpace ℝ (Fin M)}
    (hw : w ∈ positiveOrthant M) (hv : v ≠ 0) : 0 < ∑ j, w j * (v j) ^ 2 := by
  have hex : ∃ j₀ : Fin M, v j₀ ≠ 0 := by by_contra h; push Not at h; exact hv (PiLp.ext h)
  obtain ⟨j₀, hj₀⟩ := hex
  exact Finset.sum_pos'
    (fun j _ ↦ mul_nonneg (mem_positiveOrthant_iff.mp hw j).le (sq_nonneg _))
    ⟨j₀, Finset.mem_univ j₀, mul_pos (mem_positiveOrthant_iff.mp hw j₀) (sq_pos_of_ne_zero hj₀)⟩

private def vec2 (c₀ c₁ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![c₀, c₁]

@[simp] private lemma vec2_zero (c₀ c₁ : ℝ) : vec2 c₀ c₁ 0 = c₀ := rfl
@[simp] private lemma vec2_one (c₀ c₁ : ℝ) : vec2 c₀ c₁ 1 = c₁ := rfl

private lemma vec2_mem_positiveOrthant {c₀ c₁ : ℝ} (h₀ : 0 < c₀) (h₁ : 0 < c₁) :
    vec2 c₀ c₁ ∈ positiveOrthant 2 := by
  rw [mem_positiveOrthant_iff]; intro j; fin_cases j
  · exact h₀
  · exact h₁

end Helpers

/-! ### Temperature Ratio Objective, Exact Derivatives, and Repaired Descent Theorem -/

section TemperatureDescent

/-- Temperature-step residual vector $v^k(\bar{x}) = \mathrm{diag}(a^t)^{-1} a^k - f_k(\bar{x})$. -/
@[expose]
noncomputable def tasTempResidual {M W : ℕ} (a : Fin W → EuclideanSpace ℝ (Fin M))
    (S E : Fin W → ℝ) (T0 : ℝ) (t k : Fin W)
    (xBar : EuclideanSpace ℝ (Fin M)) : EuclideanSpace ℝ (Fin M) :=
  ratioTarget a t k - boltzmannRatio S E T0 t k xBar

/-- Definitional equality for `tasTempResidual`. -/
theorem tasTempResidual_def {M W : ℕ} (a : Fin W → EuclideanSpace ℝ (Fin M))
    (S E : Fin W → ℝ) (T0 : ℝ) (t k : Fin W) (xBar : EuclideanSpace ℝ (Fin M)) :
    tasTempResidual a S E T0 t k xBar = ratioTarget a t k - boltzmannRatio S E T0 t k xBar := rfl

@[simp, grind =] theorem tasTempResidual_apply {M W : ℕ} (a : Fin W → EuclideanSpace ℝ (Fin M))
    (S E : Fin W → ℝ) (T0 : ℝ) (t k : Fin W) (xBar : EuclideanSpace ℝ (Fin M)) (j : Fin M) :
    tasTempResidual a S E T0 t k xBar j =
      ratioTarget a t k j - boltzmannRatio S E T0 t k xBar j := rfl

/-- Temperature ratio least-squares objective
$g_k(x) = \frac{1}{2} \|f_k(x) - \mathrm{diag}(a^t)^{-1} a^k\|^2$. -/
@[expose]
noncomputable def tasTempObj {M W : ℕ} (a : Fin W → EuclideanSpace ℝ (Fin M))
    (S E : Fin W → ℝ) (T0 : ℝ) (t k : Fin W) (x : EuclideanSpace ℝ (Fin M)) : ℝ :=
  residualLeastSquares (boltzmannRatio S E T0 t k) (ratioTarget a t k) x

/-- Function-level definitional equality for `tasTempObj`. -/
theorem tasTempObj_def {M W : ℕ} (a : Fin W → EuclideanSpace ℝ (Fin M))
    (S E : Fin W → ℝ) (T0 : ℝ) (t k : Fin W) :
    tasTempObj a S E T0 t k =
      residualLeastSquares (boltzmannRatio S E T0 t k) (ratioTarget a t k) := rfl

@[simp, grind =] theorem tasTempObj_apply {M W : ℕ} (a : Fin W → EuclideanSpace ℝ (Fin M))
    (S E : Fin W → ℝ) (T0 : ℝ) (t k : Fin W) (x : EuclideanSpace ℝ (Fin M)) :
    tasTempObj a S E T0 t k x =
      (1 / 2 : ℝ) * ‖boltzmannRatio S E T0 t k x - ratioTarget a t k‖ ^ 2 :=
  residualLeastSquares_eq_norm_sub_comm _ _ x

private lemma hasDerivAt_boltzmannRatio_scalar {M W : ℕ} (S E : Fin W → ℝ) (T0 : ℝ)
    (t k : Fin W) {xBar : EuclideanSpace ℝ (Fin M)} (hx : xBar ∈ positiveOrthant M) (j : Fin M) :
    HasDerivAt (fun ξ : ℝ ↦ (S k / S t) * Real.exp (-(E k - E t) * (ξ⁻¹ - T0⁻¹)))
      ((E k - E t) * boltzmannRatio S E T0 t k xBar j / (xBar j) ^ 2) (xBar j) := by
  have hxj : (xBar j : ℝ) ≠ 0 := (mem_positiveOrthant_iff.mp hx j).ne'
  have hlin := ((hasDerivAt_inv hxj).sub_const T0⁻¹).const_mul (-(E k - E t))
  convert hlin.exp.const_mul (S k / S t) using 1
  rw [boltzmannRatio_apply]; ring

/-- Exact one-dimensional derivative of the $j$-th scalar Boltzmann ratio component at
$\bar{x}_j > 0$: equals $(E_k - E_t) (f_k(\bar{x}))_j / \bar{x}_j^2$, carrying a single $S_k / S_t$
factor inside $(f_k(\bar{x}))_j$. -/
theorem deriv_boltzmannRatio_scalar {M W : ℕ} (S E : Fin W → ℝ) (T0 : ℝ) (t k : Fin W)
    {xBar : EuclideanSpace ℝ (Fin M)} (hx : xBar ∈ positiveOrthant M) (j : Fin M) :
    deriv (fun ξ : ℝ ↦ (S k / S t) * Real.exp (-(E k - E t) * (ξ⁻¹ - T0⁻¹))) (xBar j) =
      (E k - E t) * boltzmannRatio S E T0 t k xBar j / (xBar j) ^ 2 :=
  (hasDerivAt_boltzmannRatio_scalar S E T0 t k hx j).deriv

/-- Exact coordinate directional derivative $\frac{\partial (f_k(\bar{x}))_j}{\partial x_\ell}$
for $\bar{x} \in \mathbb{R}_{++}^M$. -/
theorem lineDeriv_boltzmannRatio_coord {M W : ℕ} (S E : Fin W → ℝ) (T0 : ℝ) (t k : Fin W)
    {xBar : EuclideanSpace ℝ (Fin M)} (hx : xBar ∈ positiveOrthant M) (j ℓ : Fin M) :
    lineDeriv ℝ (fun x ↦ boltzmannRatio S E T0 t k x j) xBar (EuclideanSpace.single ℓ 1) =
      if ℓ = j then (E k - E t) * boltzmannRatio S E T0 t k xBar j / (xBar j) ^ 2 else 0 := by
  have hfderiv : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin M) ↦ boltzmannRatio S E T0 t k x j)
      (((E k - E t) * boltzmannRatio S E T0 t k xBar j / (xBar j) ^ 2) •
        (EuclideanSpace.proj j : StrongDual ℝ (EuclideanSpace ℝ (Fin M)))) xBar :=
    show HasFDerivAt
        ((fun ξ : ℝ ↦ (S k / S t) * Real.exp (-(E k - E t) * (ξ⁻¹ - T0⁻¹))) ∘
          (EuclideanSpace.proj j : StrongDual ℝ (EuclideanSpace ℝ (Fin M)))) _ xBar from
      (hasDerivAt_boltzmannRatio_scalar S E T0 t k hx j).comp_hasFDerivAt xBar
        (EuclideanSpace.proj j : StrongDual ℝ (EuclideanSpace ℝ (Fin M))).hasFDerivAt
  rw [(hfderiv.hasLineDerivAt (EuclideanSpace.single ℓ 1)).lineDeriv, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul]
  change ((E k - E t) * boltzmannRatio S E T0 t k xBar j / (xBar j) ^ 2) *
      (EuclideanSpace.single ℓ (1 : ℝ) : EuclideanSpace ℝ (Fin M)) j = _
  rw [PiLp.single_apply]
  by_cases hℓj : ℓ = j
  · subst hℓj; simp
  · simp [hℓj, Ne.symm hℓj]

private lemma hasGradientAt_residualLeastSquares_boltzmannRatio {M W : ℕ}
    (S E : Fin W → ℝ) (T0 : ℝ) (t k : Fin W) (u : EuclideanSpace ℝ (Fin M))
    {xBar : EuclideanSpace ℝ (Fin M)} (hx : xBar ∈ positiveOrthant M) :
    HasGradientAt (residualLeastSquares (boltzmannRatio S E T0 t k) u)
      (-(E k - E t) • diagLin
        ((WithLp.equiv 2 (Fin M → ℝ)).symm fun j ↦
          boltzmannRatio S E T0 t k xBar j / (xBar j) ^ 2)
        (u - boltzmannRatio S E T0 t k xBar)) xBar := by
  convert hasGradientAt_coordwise_residualLeastSquares
    (f := boltzmannRatio S E T0 t k) (fun z j ↦ boltzmannRatio_apply S E T0 t k z j) u xBar
    (fun j ↦ hasDerivAt_boltzmannRatio_scalar S E T0 t k hx j) using 1
  ext j; simp only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, diagLin_apply]
  change -(E k - E t) * ((boltzmannRatio S E T0 t k xBar j / (xBar j) ^ 2) *
      (u - boltzmannRatio S E T0 t k xBar) j) =
    -(((E k - E t) * boltzmannRatio S E T0 t k xBar j / (xBar j) ^ 2) *
      (u - boltzmannRatio S E T0 t k xBar) j)
  ring

/-- Fréchet differentiability of `tasTempObj` at every $\bar{x} \in \mathbb{R}_{++}^M$. -/
theorem differentiableAt_tasTempObj {M W : ℕ} (a : Fin W → EuclideanSpace ℝ (Fin M))
    (S E : Fin W → ℝ) (T0 : ℝ) (t k : Fin W) {xBar : EuclideanSpace ℝ (Fin M)}
    (hx : xBar ∈ positiveOrthant M) :
    DifferentiableAt ℝ (tasTempObj a S E T0 t k) xBar := by
  rw [tasTempObj_def]
  exact (hasGradientAt_residualLeastSquares_boltzmannRatio S E T0 t k
    (ratioTarget a t k) hx).differentiableAt

/-- Exact Euclidean gradient of `tasTempObj` at $\bar{x} \in \mathbb{R}_{++}^M$. -/
theorem gradient_tasTempObj {M W : ℕ} (a : Fin W → EuclideanSpace ℝ (Fin M))
    (S E : Fin W → ℝ) (T0 : ℝ) (t k : Fin W) {xBar : EuclideanSpace ℝ (Fin M)}
    (hx : xBar ∈ positiveOrthant M) :
    gradient (tasTempObj a S E T0 t k) xBar =
      -(E k - E t) • diagLin
        ((WithLp.equiv 2 (Fin M → ℝ)).symm fun j ↦
          boltzmannRatio S E T0 t k xBar j / (xBar j) ^ 2)
        (tasTempResidual a S E T0 t k xBar) := by
  rw [tasTempObj_def, tasTempResidual_def]
  exact (hasGradientAt_residualLeastSquares_boltzmannRatio S E T0 t k
    (ratioTarget a t k) hx).gradient

/-- Exact directional inner product $\langle \nabla g_k(\bar{x}), v^k(\bar{x}) \rangle$ for
$\bar{x} \in \mathbb{R}_{++}^M$. -/
theorem inner_gradient_tasTempObj {M W : ℕ} (a : Fin W → EuclideanSpace ℝ (Fin M))
    (S E : Fin W → ℝ) (T0 : ℝ) (t k : Fin W) {xBar : EuclideanSpace ℝ (Fin M)}
    (hx : xBar ∈ positiveOrthant M) :
    inner ℝ (gradient (tasTempObj a S E T0 t k) xBar) (tasTempResidual a S E T0 t k xBar) =
      -(E k - E t) * ∑ j, (boltzmannRatio S E T0 t k xBar j / (xBar j) ^ 2) *
        (tasTempResidual a S E T0 t k xBar j) ^ 2 := by
  rw [gradient_tasTempObj a S E T0 t k hx, neg_smul, ← smul_neg, real_inner_smul_left,
    inner_neg_diagLin_eq]
  ring_nf; rfl

private lemma isDescentDirection_residualLeastSquares_boltzmannRatio {M W : ℕ}
    {S E : Fin W → ℝ} (T0 : ℝ) {t k : Fin W} {u xBar : EuclideanSpace ℝ (Fin M)}
    (hx : xBar ∈ positiveOrthant M) (hSk : 0 < S k) (hSt : 0 < S t) (hE : E t < E k)
    (hv : u - boltzmannRatio S E T0 t k xBar ≠ 0) :
    IsDescentDirection (residualLeastSquares (boltzmannRatio S E T0 t k) u) xBar
      (u - boltzmannRatio S E T0 t k xBar) := by
  have hgrad := hasGradientAt_residualLeastSquares_boltzmannRatio S E T0 t k u hx
  rw [isDescentDirection_iff]; refine ⟨hgrad.differentiableAt, ?_⟩
  rw [hgrad.gradient, neg_smul, ← smul_neg, real_inner_smul_left, inner_neg_diagLin_eq]
  set d : EuclideanSpace ℝ (Fin M) :=
    (WithLp.equiv 2 (Fin M → ℝ)).symm fun j ↦ boltzmannRatio S E T0 t k xBar j / (xBar j) ^ 2
  have hd : d ∈ positiveOrthant M := mem_positiveOrthant_iff.mpr fun j ↦
    div_pos (mem_positiveOrthant_iff.mp (boltzmannRatio_mem_positiveOrthant E T0 hSk hSt xBar) j)
      (sq_pos_of_pos (mem_positiveOrthant_iff.mp hx j))
  linarith [mul_pos (sub_pos.mpr hE) (sum_weighted_sq_pos_of_ne_zero hd hv)]

/-- Sharp descent-direction property for `tasTempObj`: when $\bar{x} \in \mathbb{R}_{++}^M$,
$S_k > 0$, $S_t > 0$, $E_t < E_k$, and $v^k(\bar{x}) \neq 0$, $v^k(\bar{x})$ is a strict descent
direction for `tasTempObj` at $\bar{x}$. -/
theorem isDescentDirection_tasTempObj {M W : ℕ} (a : Fin W → EuclideanSpace ℝ (Fin M))
    {S E : Fin W → ℝ} (T0 : ℝ) {t k : Fin W} {xBar : EuclideanSpace ℝ (Fin M)}
    (hx : xBar ∈ positiveOrthant M) (hSk : 0 < S k) (hSt : 0 < S t) (hE : E t < E k)
    (hv : tasTempResidual a S E T0 t k xBar ≠ 0) :
    IsDescentDirection (tasTempObj a S E T0 t k) xBar (tasTempResidual a S E T0 t k xBar) := by
  rw [tasTempObj_def, tasTempResidual_def] at *
  exact isDescentDirection_residualLeastSquares_boltzmannRatio T0 hx hSk hSt hE hv

/-- For $S_k > 0$, $S_t > 0$, and $E_t < E_k$, `boltzmannRatio S E T0 t k` and any target vector
$u \in \mathbb{R}^M$ form a descent pair on $\mathbb{R}_{++}^M$. -/
theorem isDescentPairOn_boltzmannRatio {M W : ℕ} {S E : Fin W → ℝ} (T0 : ℝ) {t k : Fin W}
    (hSk : 0 < S k) (hSt : 0 < S t) (hE : E t < E k) (u : EuclideanSpace ℝ (Fin M)) :
    IsDescentPairOn (positiveOrthant M) (boltzmannRatio S E T0 t k) u :=
  isDescentPairOn_iff.mpr
    ⟨fun _ hx ↦
      (hasGradientAt_residualLeastSquares_boltzmannRatio S E T0 t k u hx).differentiableAt,
      fun _ hx hne ↦ isDescentDirection_residualLeastSquares_boltzmannRatio T0 hx hSk hSt hE
        (sub_ne_zero.mpr hne.symm)⟩

/-- At an exact solution $\bar{x} = x^* \in \mathbb{R}_{++}^2$ of a non-degenerate $2$-pixel,
$2$-wavelength Boltzmann TAS system with $E_0 < E_1$, $v^1(x^*) = 0$ is not a descent direction for
`tasTempObj` at $x^*$. -/
theorem not_isDescentDirection_tasTempObj_at_solution_fin2 :
    ∃ (P T0 : ℝ) (S E : Fin 2 → ℝ) (xStar yStar : EuclideanSpace ℝ (Fin 2))
      (a : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      0 < P ∧ 0 < T0 ∧ (∀ k, 0 < S k) ∧ E 0 < E 1 ∧
      xStar ∈ positiveOrthant 2 ∧ yStar ∈ positiveOrthant 2 ∧ (∀ k, a k ∈ positiveOrthant 2) ∧
      IsNonlinearSystemSol (boltzmannBeta P S E T0) a xStar yStar ∧
      ¬ IsDescentDirection (tasTempObj a S E T0 0 1) xStar
        (tasTempResidual a S E T0 0 1 xStar) := by
  let S : Fin 2 → ℝ := ![1, 2]; let E : Fin 2 → ℝ := ![100, 200]
  let xStar := vec2 1000 1500; let yStar := vec2 (1 / 20) (3 / 25)
  let a : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun k ↦ boltzmannBeta 1 S E 300 k (xStar, yStar)
  have hP : (0 : ℝ) < 1 := by norm_num
  have hS : ∀ k, 0 < S k := by intro k; fin_cases k <;> norm_num [S]
  have hxStar : xStar ∈ positiveOrthant 2 := vec2_mem_positiveOrthant (by norm_num) (by norm_num)
  have hyStar : yStar ∈ positiveOrthant 2 := vec2_mem_positiveOrthant (by norm_num) (by norm_num)
  have ha : ∀ k, a k ∈ positiveOrthant 2 :=
    fun k ↦ boltzmannBeta_mem_positiveOrthant E 300 xStar hP (hS k) hyStar
  have hsol : IsNonlinearSystemSol (boltzmannBeta 1 S E 300) a xStar yStar :=
    isNonlinearSystemSol_iff.mpr fun _ ↦ rfl
  refine ⟨1, 300, S, E, xStar, yStar, a, hP, by norm_num, hS, by norm_num [E],
    hxStar, hyStar, ha, hsol, ?_⟩
  have hβ := isDiagLinearSecond_boltzmannBeta 2 E 300 hP hS
  have hat : a 0 ∈ nonzeroVec 2 := positiveOrthant_subset_nonzeroVec 2 (ha 0)
  have hratio := (exists_sol_iff_forall_ratioOp_eq hβ hat xStar).mp
    ⟨yStar, isNonlinearSystemSol_iff.mp hsol⟩ 1 (by decide)
  rw [ratioOp_boltzmannBetaTilde_eq_boltzmannRatio E 300 1 hP (hS 0)] at hratio
  have hv0 : tasTempResidual a S E 300 0 1 xStar = 0 := by
    rw [tasTempResidual_def, hratio, sub_self]
  rw [hv0]; exact not_isDescentDirection_zero _ _

/-- When $E_0 = \min\{E_0, E_1\}$ holds with $E_0 = E_1 = 100$, there exist $\bar{x} \in
\mathbb{R}_{++}^2$ and $a^0, a^1 \in \mathbb{R}_{++}^2$ with $v^1(\bar{x}) \neq 0$ for which
$v^1(\bar{x})$ is not a descent direction for `tasTempObj`. -/
theorem not_isDescentDirection_tasTempObj_of_tied_min_fin2 :
    ∃ (T0 : ℝ) (S E : Fin 2 → ℝ) (xBar : EuclideanSpace ℝ (Fin 2))
      (a : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      0 < T0 ∧ (∀ k, 0 < S k) ∧ (∀ k, E 0 ≤ E k) ∧
      xBar ∈ positiveOrthant 2 ∧ (∀ k, a k ∈ positiveOrthant 2) ∧
      tasTempResidual a S E T0 0 1 xBar ≠ 0 ∧
      ¬ IsDescentDirection (tasTempObj a S E T0 0 1) xBar
        (tasTempResidual a S E T0 0 1 xBar) := by
  let S : Fin 2 → ℝ := ![1, 2]; let E : Fin 2 → ℝ := ![100, 100]
  let xBar := vec2 1000 1500; let a : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![vec2 1 1, vec2 3 3]
  have hxBar : xBar ∈ positiveOrthant 2 := vec2_mem_positiveOrthant (by norm_num) (by norm_num)
  have ha : ∀ k, a k ∈ positiveOrthant 2 := by
    intro k; fin_cases k <;> exact vec2_mem_positiveOrthant (by norm_num) (by norm_num)
  have hv_ne : tasTempResidual a S E 300 0 1 xBar ≠ 0 := by
    intro h0
    have hcoord := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    have ha0 : a 0 ∈ nonzeroVec 2 := positiveOrthant_subset_nonzeroVec 2 (ha 0)
    rw [tasTempResidual_apply, ratioTarget_apply_of_mem_nonzeroVec 1 ha0,
      boltzmannRatio_apply] at hcoord
    norm_num [a, S, E, PiLp.zero_apply] at hcoord
  refine ⟨300, S, E, xBar, a, by norm_num, by intro k; fin_cases k <;> norm_num [S],
    by intro k; fin_cases k <;> norm_num [E], hxBar, ha, hv_ne, ?_⟩
  rw [isDescentDirection_iff, not_and]; intro _
  rw [inner_gradient_tasTempObj a S E 300 0 1 hxBar]; norm_num [E]

/-- Concrete witness showing that the derivative of $(f_1(x))_0$ does not carry a duplicate
$S_1 / S_0$ factor outside $(f_1(\bar{x}))_0$. -/
theorem boltzmannRatio_deriv_ne_double_prefactor :
    ∃ (T0 : ℝ) (S E : Fin 2 → ℝ) (xBar : EuclideanSpace ℝ (Fin 2)),
      0 < T0 ∧ (∀ k, 0 < S k) ∧ E 0 < E 1 ∧ xBar ∈ positiveOrthant 2 ∧
      deriv (fun ξ : ℝ ↦ (S 1 / S 0) * Real.exp (-(E 1 - E 0) * (ξ⁻¹ - T0⁻¹))) (xBar 0) ≠
        (S 1 / S 0) * (E 1 - E 0) * boltzmannRatio S E T0 0 1 xBar 0 / (xBar 0) ^ 2 := by
  let S : Fin 2 → ℝ := ![1, 2]; let E : Fin 2 → ℝ := ![0, 1]; let xBar := vec2 1 2
  have hxBar : xBar ∈ positiveOrthant 2 := vec2_mem_positiveOrthant (by norm_num) (by norm_num)
  refine ⟨1, S, E, xBar, by norm_num,
    by intro k; fin_cases k <;> norm_num [S], by norm_num [E], hxBar, ?_⟩
  rw [deriv_boltzmannRatio_scalar S E 1 0 1 hxBar 0, boltzmannRatio_apply]
  norm_num [S, E, xBar]

end TemperatureDescent

/-! ### Concentration Objective, Repaired Descent Theorem, and Multi-Wavelength Benchmark -/

section ConcentrationDescentAndBenchmark

/-- Concentration-step residual vector
$w^k(\bar{x}, \bar{y}) = a^k - \mathrm{diag}(\widetilde{\beta}_k(\bar{x})) \bar{y}$. -/
@[expose]
noncomputable def tasConcResidual {M W : ℕ}
    (βTilde : Fin W → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (a : Fin W → EuclideanSpace ℝ (Fin M)) (k : Fin W)
    (xBar yBar : EuclideanSpace ℝ (Fin M)) : EuclideanSpace ℝ (Fin M) :=
  a k - diagLin (βTilde k xBar) yBar

/-- Definitional equality for `tasConcResidual`. -/
theorem tasConcResidual_def {M W : ℕ}
    (βTilde : Fin W → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (a : Fin W → EuclideanSpace ℝ (Fin M)) (k : Fin W) (xBar yBar : EuclideanSpace ℝ (Fin M)) :
    tasConcResidual βTilde a k xBar yBar = a k - diagLin (βTilde k xBar) yBar := rfl

@[simp, grind =] theorem tasConcResidual_apply {M W : ℕ}
    (βTilde : Fin W → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (a : Fin W → EuclideanSpace ℝ (Fin M)) (k : Fin W)
    (xBar yBar : EuclideanSpace ℝ (Fin M)) (j : Fin M) :
    tasConcResidual βTilde a k xBar yBar j = a k j - βTilde k xBar j * yBar j := by
  rw [tasConcResidual_def, PiLp.sub_apply, diagLin_apply]

/-- Concentration least-squares objective
$h_k(y) = \frac{1}{2} \|a^k - \mathrm{diag}(\widetilde{\beta}_k(\bar{x})) y\|^2$ at fixed
$\bar{x}$. -/
@[expose]
noncomputable def tasConcObj {M W : ℕ}
    (βTilde : Fin W → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (a : Fin W → EuclideanSpace ℝ (Fin M)) (k : Fin W)
    (xBar y : EuclideanSpace ℝ (Fin M)) : ℝ :=
  residualLeastSquares (fun z ↦ diagLin (βTilde k xBar) z) (a k) y

/-- Function-level definitional equality for `tasConcObj`. -/
theorem tasConcObj_def {M W : ℕ}
    (βTilde : Fin W → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (a : Fin W → EuclideanSpace ℝ (Fin M)) (k : Fin W) (xBar : EuclideanSpace ℝ (Fin M)) :
    tasConcObj βTilde a k xBar = residualLeastSquares (fun z ↦ diagLin (βTilde k xBar) z) (a k) :=
  rfl

@[simp, grind =] theorem tasConcObj_apply {M W : ℕ}
    (βTilde : Fin W → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (a : Fin W → EuclideanSpace ℝ (Fin M)) (k : Fin W)
    (xBar y : EuclideanSpace ℝ (Fin M)) :
    tasConcObj βTilde a k xBar y = (1 / 2 : ℝ) * ‖a k - diagLin (βTilde k xBar) y‖ ^ 2 :=
  residualLeastSquares_apply _ _ y

private lemma hasGradientAt_residualLeastSquares_diagLin {M : ℕ}
    (u b yBar : EuclideanSpace ℝ (Fin M)) :
    HasGradientAt (residualLeastSquares (fun z ↦ diagLin u z) b)
      (-diagLin u (b - diagLin u yBar)) yBar := by
  have hgrad := hasGradientAt_coordwise_residualLeastSquares
    (φ := fun j (ξ : ℝ) ↦ (u j : ℝ) * ξ) (f := fun z ↦ diagLin u z)
    (fun z j ↦ diagLin_apply u z j) b yBar
    (fun j ↦ by
      have hid : HasDerivAt (fun ξ : ℝ ↦ ξ) 1 (yBar j) := hasDerivAt_id (yBar j)
      simpa only [mul_one] using hid.const_mul (u j : ℝ))
  have hu : (WithLp.equiv 2 (Fin M → ℝ)).symm (fun j ↦ u j) = u := by ext j; rfl
  rwa [hu] at hgrad

/-- Fréchet differentiability of `tasConcObj` at every $\bar{y} \in \mathbb{R}^M$. -/
theorem differentiableAt_tasConcObj {M W : ℕ}
    (βTilde : Fin W → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (a : Fin W → EuclideanSpace ℝ (Fin M)) (k : Fin W) (xBar yBar : EuclideanSpace ℝ (Fin M)) :
    DifferentiableAt ℝ (tasConcObj βTilde a k xBar) yBar := by
  rw [tasConcObj_def]
  exact (hasGradientAt_residualLeastSquares_diagLin (βTilde k xBar) (a k) yBar).differentiableAt

/-- Exact Euclidean gradient of `tasConcObj` at $\bar{y} \in \mathbb{R}^M$:
$\nabla h_k(\bar{y}) = -\mathrm{diag}(\widetilde{\beta}_k(\bar{x}))\,w^k(\bar{x}, \bar{y})$. -/
theorem gradient_tasConcObj {M W : ℕ}
    (βTilde : Fin W → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (a : Fin W → EuclideanSpace ℝ (Fin M)) (k : Fin W) (xBar yBar : EuclideanSpace ℝ (Fin M)) :
    gradient (tasConcObj βTilde a k xBar) yBar =
      -diagLin (βTilde k xBar) (tasConcResidual βTilde a k xBar yBar) := by
  rw [tasConcObj_def, tasConcResidual_def]
  exact (hasGradientAt_residualLeastSquares_diagLin (βTilde k xBar) (a k) yBar).gradient

/-- Exact directional inner product $\langle \nabla h_k(\bar{y}), w^k(\bar{x}, \bar{y}) \rangle$. -/
theorem inner_gradient_tasConcObj {M W : ℕ}
    (βTilde : Fin W → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (a : Fin W → EuclideanSpace ℝ (Fin M)) (k : Fin W) (xBar yBar : EuclideanSpace ℝ (Fin M)) :
    inner ℝ (gradient (tasConcObj βTilde a k xBar) yBar)
        (tasConcResidual βTilde a k xBar yBar) =
      -∑ j, βTilde k xBar j * (tasConcResidual βTilde a k xBar yBar j) ^ 2 := by
  rw [gradient_tasConcObj, inner_neg_diagLin_eq]

/-- For every $u \in \mathbb{R}_{++}^M$ and $b \in \mathbb{R}^M$, $y \mapsto \mathrm{diag}(u) y$
and $b$ form a global descent pair on $\mathbb{R}^M$. -/
theorem isDescentPair_diagLin_of_mem_positiveOrthant {M : ℕ} {u : EuclideanSpace ℝ (Fin M)}
    (hu : u ∈ positiveOrthant M) (b : EuclideanSpace ℝ (Fin M)) :
    IsDescentPair (fun y ↦ diagLin u y) b := by
  rw [isDescentPair_iff]
  refine ⟨fun y ↦ (hasGradientAt_residualLeastSquares_diagLin u b y).differentiableAt,
    fun y hne ↦ ?_⟩
  have hgrad := hasGradientAt_residualLeastSquares_diagLin u b y
  rw [isDescentDirection_iff]; refine ⟨hgrad.differentiableAt, ?_⟩
  rw [hgrad.gradient, inner_neg_diagLin_eq]
  exact neg_lt_zero.mpr (sum_weighted_sq_pos_of_ne_zero hu (sub_ne_zero.mpr hne.symm))

/-- Sharp descent-direction property for `tasConcObj`: when
$\widetilde{\beta}_k(\bar{x}) \in \mathbb{R}_{++}^M$ and $w^k(\bar{x}, \bar{y}) \neq 0$,
$w^k(\bar{x}, \bar{y})$ is a strict descent direction for `tasConcObj` at $\bar{y}$. -/
theorem isDescentDirection_tasConcObj {M W : ℕ}
    {βTilde : Fin W → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M)}
    (a : Fin W → EuclideanSpace ℝ (Fin M)) {k : Fin W} {xBar yBar : EuclideanSpace ℝ (Fin M)}
    (hβ : βTilde k xBar ∈ positiveOrthant M) (hw : tasConcResidual βTilde a k xBar yBar ≠ 0) :
    IsDescentDirection (tasConcObj βTilde a k xBar) yBar
      (tasConcResidual βTilde a k xBar yBar) := by
  have hp := isDescentPair_iff.mp (isDescentPair_diagLin_of_mem_positiveOrthant hβ (a k))
  rw [tasConcObj_def, tasConcResidual_def] at *
  exact hp.2 yBar (fun heq ↦ hw (sub_eq_zero.mpr heq.symm))

/-- Specialization of `isDescentDirection_tasConcObj` to `boltzmannBetaTilde`. -/
theorem isDescentDirection_tasConcObj_boltzmannBetaTilde {M W : ℕ}
    (a : Fin W → EuclideanSpace ℝ (Fin M)) {P : ℝ} {S : Fin W → ℝ} (E : Fin W → ℝ) (T0 : ℝ)
    {k : Fin W} (xBar : EuclideanSpace ℝ (Fin M)) {yBar : EuclideanSpace ℝ (Fin M)}
    (hP : 0 < P) (hSk : 0 < S k)
    (hw : tasConcResidual (boltzmannBetaTilde P S E T0) a k xBar yBar ≠ 0) :
    IsDescentDirection (tasConcObj (boltzmannBetaTilde P S E T0) a k xBar) yBar
      (tasConcResidual (boltzmannBetaTilde P S E T0) a k xBar yBar) :=
  isDescentDirection_tasConcObj a (boltzmannBetaTilde_mem_positiveOrthant E T0 hP hSk xBar) hw

/-- Verification of `IsRatioDescentFamilyOn` on $\mathbb{R}_{++}^M$ for the Boltzmann/Arrhenius TAS
system when $P > 0$, $S_k > 0$ for all $k$, $a^t \in \mathbb{R}_{\neq 0}^M$, and $E_t < E_k$ for all
$k \neq t$. -/
theorem isRatioDescentFamilyOn_boltzmannBeta {M W : ℕ} {P : ℝ} {S E : Fin W → ℝ} (T0 : ℝ)
    {a : Fin W → EuclideanSpace ℝ (Fin M)} {t : Fin W}
    (hP : 0 < P) (hS : ∀ k, 0 < S k) (hat : a t ∈ nonzeroVec M) (hE : ∀ k, k ≠ t → E t < E k) :
    IsRatioDescentFamilyOn (positiveOrthant M)
      (boltzmannBeta P S E T0) (boltzmannBetaTilde P S E T0) a t := by
  rw [isRatioDescentFamilyOn_iff]
  refine ⟨hat, fun k hkt ↦ ?_, fun x _ k ↦ ?_⟩
  · have hfun : ratioOp (boltzmannBetaTilde (M := M) P S E T0) t k = boltzmannRatio S E T0 t k :=
      funext (ratioOp_boltzmannBetaTilde_eq_boltzmannRatio E T0 k hP (hS t))
    rw [hfun]; exact isDescentPairOn_boltzmannRatio T0 (hS k) (hS t) (hE k hkt) (ratioTarget a t k)
  · have hfun : (fun y ↦ boltzmannBeta P S E T0 k (x, y)) =
        fun y ↦ diagLin (boltzmannBetaTilde P S E T0 k x) y :=
      funext fun y ↦ boltzmannBeta_def P S E T0 k (x, y)
    rw [hfun]
    have hglob := isDescentPair_iff.mp (isDescentPair_diagLin_of_mem_positiveOrthant
      (boltzmannBetaTilde_mem_positiveOrthant E T0 hP (hS k) x) (a k))
    exact isDescentPairOn_iff.mpr ⟨fun y _ ↦ hglob.1 y, fun y _ hne ↦ hglob.2 y hne⟩

/-- At an exact solution $(x^*, y^*) \in \mathbb{R}_{++}^2 \times \mathbb{R}_{++}^2$ of a
non-degenerate $2$-pixel, $2$-wavelength Boltzmann TAS system, $w^k(x^*, y^*) = 0$ is not a descent
direction for `tasConcObj` at $y^*$. -/
theorem not_isDescentDirection_tasConcObj_at_solution_fin2 :
    ∃ (P T0 : ℝ) (S E : Fin 2 → ℝ) (xStar yStar : EuclideanSpace ℝ (Fin 2))
      (a : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      0 < P ∧ 0 < T0 ∧ (∀ k, 0 < S k) ∧
      xStar ∈ positiveOrthant 2 ∧ yStar ∈ positiveOrthant 2 ∧ (∀ k, a k ∈ positiveOrthant 2) ∧
      IsNonlinearSystemSol (boltzmannBeta P S E T0) a xStar yStar ∧
      ∀ k, ¬ IsDescentDirection (tasConcObj (boltzmannBetaTilde P S E T0) a k xStar) yStar
        (tasConcResidual (boltzmannBetaTilde P S E T0) a k xStar yStar) := by
  let S : Fin 2 → ℝ := ![1, 2]; let E : Fin 2 → ℝ := ![100, 200]
  let xStar := vec2 1000 1500; let yStar := vec2 (1 / 20) (3 / 25)
  let a : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun k ↦ boltzmannBeta 1 S E 300 k (xStar, yStar)
  have hP : (0 : ℝ) < 1 := by norm_num
  have hS : ∀ k, 0 < S k := by intro k; fin_cases k <;> norm_num [S]
  have hxStar : xStar ∈ positiveOrthant 2 := vec2_mem_positiveOrthant (by norm_num) (by norm_num)
  have hyStar : yStar ∈ positiveOrthant 2 := vec2_mem_positiveOrthant (by norm_num) (by norm_num)
  refine ⟨1, 300, S, E, xStar, yStar, a, hP, by norm_num, hS, hxStar, hyStar,
    fun k ↦ boltzmannBeta_mem_positiveOrthant E 300 xStar hP (hS k) hyStar,
    isNonlinearSystemSol_iff.mpr fun _ ↦ rfl, fun k ↦ ?_⟩
  have hw0 : tasConcResidual (boltzmannBetaTilde 1 S E 300) a k xStar yStar = 0 := by
    rw [tasConcResidual_def]; exact sub_self (a k)
  rw [hw0]; exact not_isDescentDirection_zero _ _

/-- Spectroscopic two-wavelength identifiability: if $P > 0$, $S_t > 0$, $S_k > 0$, $E_k \neq E_t$,
and $a^t \in \mathbb{R}_{\neq 0}^M$, then any two solutions $(x, y)$ and $(x^*, y^*)$ of
`IsNonlinearSystemSol (boltzmannBeta P S E T0) a` coincide. -/
theorem eq_of_isNonlinearSystemSol_boltzmannBeta {M W : ℕ} {P : ℝ} {S E : Fin W → ℝ} {T0 : ℝ}
    {a : Fin W → EuclideanSpace ℝ (Fin M)} {t k : Fin W}
    {x y xStar yStar : EuclideanSpace ℝ (Fin M)}
    (hP : 0 < P) (hSt : 0 < S t) (hSk : 0 < S k) (hE : E k ≠ E t) (hat : a t ∈ nonzeroVec M)
    (hsol : IsNonlinearSystemSol (boltzmannBeta P S E T0) a x y)
    (hsolStar : IsNonlinearSystemSol (boltzmannBeta P S E T0) a xStar yStar) :
    x = xStar ∧ y = yStar := by
  have hrat : ∀ {z w : EuclideanSpace ℝ (Fin M)},
      IsNonlinearSystemSol (boltzmannBeta P S E T0) a z w →
      ∀ j, boltzmannRatio S E T0 t k z j = a k j / a t j := fun {z w} hz j ↦ by
    have hatj : a t j ≠ 0 := mem_nonzeroVec_iff.mp hat j
    have ht : boltzmannBetaTilde P S E T0 t z j * w j = a t j := by
      simpa only [boltzmannBeta_def, diagLin_apply] using
        congr_arg (fun v : EuclideanSpace ℝ (Fin M) ↦ v j) (isNonlinearSystemSol_iff.mp hz t)
    have hk : boltzmannBetaTilde P S E T0 k z j * w j = a k j := by
      simpa only [boltzmannBeta_def, diagLin_apply] using
        congr_arg (fun v : EuclideanSpace ℝ (Fin M) ↦ v j) (isNonlinearSystemSol_iff.mp hz k)
    have hw_ne : w j ≠ 0 := fun h0 ↦ hatj (by rw [← ht, h0, mul_zero])
    have hβt := boltzmannBetaTilde_mem_positiveOrthant E T0 hP hSt z
    have hβt_ne : boltzmannBetaTilde P S E T0 t z j ≠ 0 := (mem_positiveOrthant_iff.mp hβt j).ne'
    have hrop := congr_arg (fun v : EuclideanSpace ℝ (Fin M) ↦ v j)
      (ratioOp_boltzmannBetaTilde_eq_boltzmannRatio E T0 k hP hSt z)
    rw [← hrop, ratioOp_apply_of_mem_nonzeroVec k (positiveOrthant_subset_nonzeroVec M hβt),
      ← ht, ← hk]
    field_simp [hβt_ne, hw_ne]
  have hx_eq : x = xStar := by
    ext j
    have hrat_eq : boltzmannRatio S E T0 t k x j = boltzmannRatio S E T0 t k xStar j :=
      (hrat hsol j).trans (hrat hsolStar j).symm
    rw [boltzmannRatio_apply, boltzmannRatio_apply] at hrat_eq
    have harg_eq := Real.exp_injective (mul_left_cancel₀ (div_pos hSk hSt).ne' hrat_eq)
    have hinv_sub := mul_left_cancel₀ (neg_ne_zero.mpr (sub_ne_zero.mpr hE)) harg_eq
    exact inv_inj.mp (by linarith)
  refine ⟨hx_eq, ?_⟩
  ext j
  have ht1 : boltzmannBetaTilde P S E T0 t xStar j * y j = a t j := by
    simpa only [hx_eq, boltzmannBeta_def, diagLin_apply] using
      congr_arg (fun v : EuclideanSpace ℝ (Fin M) ↦ v j) (isNonlinearSystemSol_iff.mp hsol t)
  have ht2 : boltzmannBetaTilde P S E T0 t xStar j * yStar j = a t j := by
    simpa only [boltzmannBeta_def, diagLin_apply] using
      congr_arg (fun v : EuclideanSpace ℝ (Fin M) ↦ v j) (isNonlinearSystemSol_iff.mp hsolStar t)
  have hβt_ne : boltzmannBetaTilde P S E T0 t xStar j ≠ 0 :=
    (mem_positiveOrthant_iff.mp (boltzmannBetaTilde_mem_positiveOrthant E T0 hP hSt xStar) j).ne'
  exact mul_left_cancel₀ hβt_ne (ht1.trans ht2.symm)

/-- Joint intended-domain multi-wavelength TAS benchmark on $M = 2$ pixels and $W = 3$ wavelengths:
all $a^k = \beta_k(x^*, y^*) \in \mathbb{R}_{++}^2$ with inhomogeneous $x^*, y^*$; both
`IsDiagLinearSecond` and `IsRatioDescentFamilyOn (positiveOrthant 2)` hold; $(x^*, y^*)$ is the
unique solution in $\mathbb{R}_{++}^2 \times \mathbb{R}^2$; and `dpaIter` fixes $(x^*, y^*)$ and
converges in $y$ from any $y^0$ when initialized at $x^*$ with $\lambda_y$ in the nonempty
contraction interval. -/
theorem exists_multispectral_tas_dpa_benchmark_fin2_fin3 :
    ∃ (P T0 : ℝ) (S E : Fin 3 → ℝ) (xStar yStar : EuclideanSpace ℝ (Fin 2))
      (a : Fin 3 → EuclideanSpace ℝ (Fin 2)),
      0 < P ∧ 0 < T0 ∧ xStar ∈ positiveOrthant 2 ∧ xStar 0 ≠ xStar 1 ∧
      yStar ∈ positiveOrthant 2 ∧ yStar 0 ≠ yStar 1 ∧ (∀ k, a k ∈ positiveOrthant 2) ∧
      IsDiagLinearSecond (boltzmannBeta (M := 2) P S E T0) (boltzmannBetaTilde P S E T0) ∧
      IsRatioDescentFamilyOn (positiveOrthant 2)
        (boltzmannBeta P S E T0) (boltzmannBetaTilde P S E T0) a 0 ∧
      (∀ x ∈ positiveOrthant 2, ∀ y : EuclideanSpace ℝ (Fin 2),
        IsNonlinearSystemSol (boltzmannBeta P S E T0) a x y ↔ x = xStar ∧ y = yStar) ∧
      (∀ lamX lamY ℓ,
        dpaIter (boltzmannBeta P S E T0) (boltzmannBetaTilde P S E T0) a 0 lamX lamY
          (xStar, yStar) ℓ = (xStar, yStar)) ∧
      (∃ lamY > 0, ∀ q j,
        0 < lamY * boltzmannBetaTilde P S E T0 q xStar j ∧
          lamY * boltzmannBetaTilde P S E T0 q xStar j < 2) ∧
      (∀ lamX lamY,
        (∀ q j, 0 < lamY * boltzmannBetaTilde P S E T0 q xStar j ∧
          lamY * boltzmannBetaTilde P S E T0 q xStar j < 2) →
        ∀ y₀ : EuclideanSpace ℝ (Fin 2),
          Tendsto (fun ℓ ↦
            (dpaIter (boltzmannBeta P S E T0) (boltzmannBetaTilde P S E T0) a 0 lamX lamY
              (xStar, y₀) ℓ).2) atTop (𝓝 yStar)) := by
  let S : Fin 3 → ℝ := ![1, 2, 3]; let E : Fin 3 → ℝ := ![100, 300, 600]
  let xStar := vec2 1000 1500; let yStar := vec2 (1 / 20) (3 / 25)
  let a : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun k ↦ boltzmannBeta 1 S E 296 k (xStar, yStar)
  have hP : (0 : ℝ) < 1 := by norm_num
  have hS : ∀ k, 0 < S k := by intro k; fin_cases k <;> norm_num [S]
  have hE : ∀ k, k ≠ (0 : Fin 3) → E 0 < E k := by
    intro k hk; fin_cases k
    · exact False.elim (hk rfl)
    · norm_num [E]
    · norm_num [E]
  have hxStar : xStar ∈ positiveOrthant 2 := vec2_mem_positiveOrthant (by norm_num) (by norm_num)
  have hyStar : yStar ∈ positiveOrthant 2 := vec2_mem_positiveOrthant (by norm_num) (by norm_num)
  have ha : ∀ k, a k ∈ positiveOrthant 2 :=
    fun k ↦ boltzmannBeta_mem_positiveOrthant E 296 xStar hP (hS k) hyStar
  have ha0 : a 0 ∈ nonzeroVec 2 := positiveOrthant_subset_nonzeroVec 2 (ha 0)
  have hβ := isDiagLinearSecond_boltzmannBeta 2 E 296 hP hS
  have hdesc := isRatioDescentFamilyOn_boltzmannBeta 296 hP hS ha0 hE
  have hsolStar : IsNonlinearSystemSol (boltzmannBeta 1 S E 296) a xStar yStar :=
    isNonlinearSystemSol_iff.mpr fun _ ↦ rfl
  refine ⟨1, 296, S, E, xStar, yStar, a, hP, by norm_num, hxStar, by norm_num [xStar], hyStar,
    by norm_num [yStar], ha, hβ, hdesc, ?_, ?_, ?_, ?_⟩
  · intro x _ y
    exact ⟨fun hsol ↦ eq_of_isNonlinearSystemSol_boltzmannBeta hP (hS 0) (hS 1)
      (by norm_num [E] : E 1 ≠ E 0) ha0 hsol hsolStar, fun ⟨hx, hy⟩ ↦ hx ▸ hy ▸ hsolStar⟩
  · intro lamX lamY ℓ
    exact dpaIter_fixed_of_sol hβ ha0 (isNonlinearSystemSol_iff.mp hsolStar) ℓ
  · let denom : ℝ := 1 + ∑ q : Fin 3, ∑ j : Fin 2, boltzmannBetaTilde 1 S E 296 q xStar j
    have hβpos : ∀ q j, 0 < boltzmannBetaTilde 1 S E 296 q xStar j := fun q j ↦
      mem_positiveOrthant_iff.mp (boltzmannBetaTilde_mem_positiveOrthant E 296 hP (hS q) xStar) j
    have hsum_nonneg : 0 ≤ ∑ q : Fin 3, ∑ j : Fin 2, boltzmannBetaTilde 1 S E 296 q xStar j :=
      Finset.sum_nonneg fun q _ ↦ Finset.sum_nonneg fun j _ ↦ (hβpos q j).le
    have hdenom_pos : 0 < denom := by linarith
    refine ⟨denom⁻¹, inv_pos.mpr hdenom_pos,
      fun q j ↦ ⟨mul_pos (inv_pos.mpr hdenom_pos) (hβpos q j), ?_⟩⟩
    have hle1 : boltzmannBetaTilde 1 S E 296 q xStar j ≤
        ∑ j' : Fin 2, boltzmannBetaTilde 1 S E 296 q xStar j' :=
      Finset.single_le_sum (fun j' _ ↦ (hβpos q j').le) (Finset.mem_univ j)
    have hle2 : ∑ j' : Fin 2, boltzmannBetaTilde 1 S E 296 q xStar j' ≤
        ∑ q' : Fin 3, ∑ j' : Fin 2, boltzmannBetaTilde 1 S E 296 q' xStar j' :=
      Finset.single_le_sum (fun q' _ ↦ Finset.sum_nonneg fun j' _ ↦ (hβpos q' j').le)
        (Finset.mem_univ q)
    have hlt_one : denom⁻¹ * boltzmannBetaTilde 1 S E 296 q xStar j < 1 := by
      rw [inv_mul_lt_iff₀ hdenom_pos, mul_one]; linarith
    linarith
  · intro lamX lamY hlamY y₀
    exact tendsto_dpaIter_snd_of_sol_fst hβ ha0 (isNonlinearSystemSol_iff.mp hsolStar) hlamY y₀

end ConcentrationDescentAndBenchmark

end Papers.arxiv_2405_08635
