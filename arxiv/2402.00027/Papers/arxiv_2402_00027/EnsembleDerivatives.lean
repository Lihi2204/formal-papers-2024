module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Wacker, "Perspectives on locally
   weighted ensemble Kalman methods", arXiv:2402.00027, https://arxiv.org/abs/2402.00027.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_00027.FramesAndRiemannian

/-!
# Ensemble-Based Approximate First and Second Derivatives

First- and second-order ensemble-based frame-dependent approximate derivatives $D_\kappa A(x)$ and
$D^2_\kappa A(x)$, exactness on continuous linear maps, centering equivalence replacing
$\mu_A^\kappa(x)$ by $A(\mu^\kappa(x))$, the exact iterated-derivative identity
$M_2(f, g) = D_\kappa (z \mapsto D_\kappa A(z)[f])(x)[g]$, the algebraic relation
$M_1 = 2 M_0 - M_2$, conditional symmetry $M_1 = M_0 = M_2$ when $M_1 = M_2$, and a concrete
counterexample in $\mathbb{R}^2$ demonstrating $M_1 \ne M_2$ for finite ensembles.

## Main declarations

* `Papers.arxiv_2402_00027.weightedApproxDeriv`: ensemble-based first-order approximate
  derivative $D_\kappa A(x) = C_{A,u}^\kappa(x) \circ C_{u,u}^\kappa(x)^{-1}$.
* `Papers.arxiv_2402_00027.weightedApproxDeriv_linear`: exact recovery $D_\kappa L(x) = L$ for
  every continuous linear map $L$.
* `Papers.arxiv_2402_00027.weightedApproxDeriv_apply_eq_sub_at_mean`: equivalent representation
  of $D_\kappa A(x)[f]$ centered at $A(\mu^\kappa(x))$.
* `Papers.arxiv_2402_00027.weightedSecondApproxDeriv`,
  `Papers.arxiv_2402_00027.weightedSecondApproxDerivSymm`,
  `Papers.arxiv_2402_00027.weightedSecondApproxDerivSwap`: ensemble-based second-order
  approximate derivative $M_1 = D^2_\kappa A(x)[f, g]$ and its symmetrized/index-swapped variants
  $M_0$ and $M_2$.
* `Papers.arxiv_2402_00027.weightedSecondApproxDerivSwap_eq_iterated`: exact iterated-derivative
  identity $M_2(f, g) = D_\kappa(z \mapsto D_\kappa A(z)[f])(x)[g]$.
* `Papers.arxiv_2402_00027.weightedSecondApproxDeriv_eq_symm_of_eq_swap`,
  `Papers.arxiv_2402_00027.weightedSecondApproxDeriv_comm_of_eq_swap`: equality
  $D^2_\kappa A(x)[f, g] = M_0 = M_2$ and bilinear symmetry in $(f, g)$ whenever $M_1 = M_2$.
* `Papers.arxiv_2402_00027.weightedSecondApproxDeriv_linear_eq_zero`: vanishing of both
  $M_1 = D^2_\kappa L(x)[f, g]$ and $M_2$ on any continuous linear map $L$.
* `Papers.arxiv_2402_00027.exists_weightedSecondApproxDeriv_ne_swap`: concrete 4-particle
  counterexample on $\mathbb{R}^2$ where $M_1(f, g) = 1/22$, $M_0(f, g) = 1/44$, and
  $M_2(f, g) = D_\kappa(z \mapsto D_\kappa A(z)[f])(x)[g] = 0$.

## Source correspondence

Corresponds to `article_v4.tex` (`arXiv:2402.00027v3`):
* Section 3.1 (`def:frame_dep_gradient`, `lem:symmetrised`, lines 306–415): `weightedApproxDeriv`,
  `weightedApproxDeriv_linear`, `weightedApproxDeriv_apply_eq_sub_at_mean`,
  `weightedSecondApproxDeriv`, `weightedSecondApproxDerivSymm`,
  `weightedSecondApproxDerivSwap`, `weightedSecondApproxDeriv_eq_two_mul_symm_sub_swap`,
  `weightedSecondApproxDerivSwap_eq_comm`, `weightedSecondApproxDerivSwap_eq_iterated`,
  `weightedSecondApproxDeriv_eq_symm_of_eq_swap`,
  `weightedSecondApproxDeriv_comm_of_eq_swap`, `weightedSecondApproxDeriv_linear_eq_zero`,
  `exists_weightedSecondApproxDeriv_ne_swap`.

## Formalization notes

* In Section 3.1 (`\label{lem:symmetrised}`, `article_v4.tex`, lines 347–415), expanding the
  iterated ensemble derivative $D_\kappa(z \mapsto D_\kappa A(z)[f])(x)[g]$ via frame
  reconstruction yields the index-swapped sum $M_2(f, g) = D^2_\kappa A(x)[g, f]$
  (`weightedSecondApproxDerivSwap_eq_iterated`), not $M_1(f, g) = D^2_\kappa A(x)[f, g]$ (the
  proof in `article_v4.tex` swaps the summation indices $(i, j)$ inside the inner products
  without swapping them in $(D_\kappa A(u^{(i)}) - D_\kappa A(\mu^\kappa(x)))[\varphi^{(j)}]$).
  On a finite ensemble with nonlinear $A$ and spatially varying weights, both claims of
  `\label{lem:symmetrised}` fail in general (`exists_weightedSecondApproxDeriv_ne_swap`, where
  $(\kappa, u)$ satisfies the normalization, strict positivity, and frame conditions at every
  $z \in \mathbb{R}^2$, yet $M_1 = 1/22$, $M_0 = 1/44$, and
  $M_2 = D_\kappa(z \mapsto D_\kappa A(z)[f])(x)[g] = 0$), whereas $M_1 = M_0 = M_2$ and symmetry
  $D^2_\kappa A(x)[f, g] = D^2_\kappa A(x)[g, f]$ hold whenever $M_1 = M_2$
  (`weightedSecondApproxDeriv_eq_symm_of_eq_swap`, `weightedSecondApproxDeriv_comm_of_eq_swap`, and
  on continuous linear maps by `weightedSecondApproxDeriv_linear_eq_zero`).
-/

@[expose] public section
noncomputable section

open scoped InnerProductSpace

namespace Papers.arxiv_2402_00027

/-! ### Ensemble-Based First-Order Approximate Derivative -/

section FirstDerivative

variable {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [Fintype ι]

/-- Ensemble-based first-order approximate derivative
`D_κ A(x) = C_{A,u}^κ(x) ∘ C_{u,u}^κ(x)⁻¹ : E →L[ℝ] F`. -/
def weightedApproxDeriv (κ : ι → E → ℝ) (u : ι → E) (A : E → F) (x : E) : E →L[ℝ] F :=
  (weightedFeatureParamCovOp κ u A x).comp (Ring.inverse (weightedCovOp κ u x))

/-- Definitional equation for `weightedApproxDeriv`. -/
theorem weightedApproxDeriv_def (κ : ι → E → ℝ) (u : ι → E) (A : E → F) (x : E) :
    weightedApproxDeriv κ u A x =
      (weightedFeatureParamCovOp κ u A x).comp (Ring.inverse (weightedCovOp κ u x)) := rfl

@[simp, grind =]
theorem weightedApproxDeriv_apply (κ : ι → E → ℝ) (u : ι → E) (A : E → F) (x f : E) :
    weightedApproxDeriv κ u A x f =
      ∑ i, κ i x • ⟪u i - weightedMean κ u x, Ring.inverse (weightedCovOp κ u x) f⟫_ℝ •
        (A (u i) - weightedFeatureMean κ A u x) := by
  simp [weightedApproxDeriv_def]

/-- Equivalent representation of `D_κ A(x)[f]` with `μ_A^κ(x)` replaced by `A(μ^κ(x))` whenever
the particle weights sum to `1` at `x`. -/
theorem weightedApproxDeriv_apply_eq_sub_at_mean {κ : ι → E → ℝ} {x : E}
    (hsum : ∑ i, κ i x = 1) (u : ι → E) (A : E → F) (f : E) :
    weightedApproxDeriv κ u A x f =
      ∑ i, κ i x • ⟪u i - weightedMean κ u x, Ring.inverse (weightedCovOp κ u x) f⟫_ℝ •
        (A (u i) - A (weightedMean κ u x)) := by
  rw [weightedApproxDeriv_def, ContinuousLinearMap.comp_apply]
  exact weightedFeatureParamCovOp_apply_eq_sub_const hsum u A (A (weightedMean κ u x))
    (Ring.inverse (weightedCovOp κ u x) f)

/-- For a continuous linear operator `L : E →L[ℝ] F`, the ensemble-based derivative `D_κ L(x)`
recovers `L` identically whenever the weights are nonnegative, sum to `1`, and the ensemble forms a
frame at `x`. -/
theorem weightedApproxDeriv_linear [CompleteSpace E] {κ : ι → E → ℝ} {x : E} {u : ι → E}
    (hsum : ∑ i, κ i x = 1) (hnonneg : ∀ i, 0 ≤ κ i x)
    (hframe : FiniteFrame.IsFrame ℝ (fun i ↦ weightedFrameVec κ u i x))
    (L : E →L[ℝ] F) :
    weightedApproxDeriv κ u L x = L := by
  ext f
  rw [weightedApproxDeriv_apply_eq_sub_at_mean hsum u L f]
  have hlin : ∀ i,
      κ i x • ⟪u i - weightedMean κ u x, Ring.inverse (weightedCovOp κ u x) f⟫_ℝ •
        (L (u i) - L (weightedMean κ u x)) =
      L (κ i x • ⟪u i - weightedMean κ u x, Ring.inverse (weightedCovOp κ u x) f⟫_ℝ •
        (u i - weightedMean κ u x)) := by
    intro i
    rw [← map_sub, map_smul, map_smul]
  simp_rw [hlin, ← map_sum, weightedFrame_reconstruct hnonneg hframe f]

end FirstDerivative

/-! ### Ensemble-Based Second-Order Approximate Derivative and Symmetry -/

section SecondDerivative

variable {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [Fintype ι]

/-- Ensemble-based second-order approximate derivative `D^2_κ A(x)[f, g]`. -/
def weightedSecondApproxDeriv (κ : ι → E → ℝ) (u : ι → E) (A : E → F) (x f g : E) : F :=
  ∑ i, ∑ j,
    (κ i x * κ j x *
      ⟪u i - weightedMean κ u x, Ring.inverse (weightedCovOp κ u x) f⟫_ℝ *
      ⟪u j - weightedMean κ u x, Ring.inverse (weightedCovOp κ u x) g⟫_ℝ) •
    (weightedApproxDeriv κ u A (u i) (u j - weightedMean κ u x) -
      weightedApproxDeriv κ u A (weightedMean κ u x) (u j - weightedMean κ u x))

/-- Definitional equation for `weightedSecondApproxDeriv`. -/
theorem weightedSecondApproxDeriv_def (κ : ι → E → ℝ) (u : ι → E) (A : E → F) (x f g : E) :
    weightedSecondApproxDeriv κ u A x f g =
      ∑ i, ∑ j,
        (κ i x * κ j x *
          ⟪u i - weightedMean κ u x, Ring.inverse (weightedCovOp κ u x) f⟫_ℝ *
          ⟪u j - weightedMean κ u x, Ring.inverse (weightedCovOp κ u x) g⟫_ℝ) •
        (weightedApproxDeriv κ u A (u i) (u j - weightedMean κ u x) -
          weightedApproxDeriv κ u A (weightedMean κ u x) (u j - weightedMean κ u x)) := rfl

/-- Symmetrized variant `M_0` of the second-order ensemble derivative. -/
def weightedSecondApproxDerivSymm (κ : ι → E → ℝ) (u : ι → E) (A : E → F) (x f g : E) : F :=
  ∑ i, ∑ j,
    (κ i x * κ j x *
      ⟪u i - weightedMean κ u x, Ring.inverse (weightedCovOp κ u x) f⟫_ℝ *
      ⟪u j - weightedMean κ u x, Ring.inverse (weightedCovOp κ u x) g⟫_ℝ) •
    ((1 / 2 : ℝ) • (weightedApproxDeriv κ u A (u j) (u i - weightedMean κ u x) -
        weightedApproxDeriv κ u A (weightedMean κ u x) (u i - weightedMean κ u x)) +
      (1 / 2 : ℝ) • (weightedApproxDeriv κ u A (u i) (u j - weightedMean κ u x) -
        weightedApproxDeriv κ u A (weightedMean κ u x) (u j - weightedMean κ u x)))

/-- Index-swapped variant `M_2` of the second-order ensemble derivative. -/
def weightedSecondApproxDerivSwap (κ : ι → E → ℝ) (u : ι → E) (A : E → F) (x f g : E) : F :=
  ∑ i, ∑ j,
    (κ i x * κ j x *
      ⟪u i - weightedMean κ u x, Ring.inverse (weightedCovOp κ u x) f⟫_ℝ *
      ⟪u j - weightedMean κ u x, Ring.inverse (weightedCovOp κ u x) g⟫_ℝ) •
    (weightedApproxDeriv κ u A (u j) (u i - weightedMean κ u x) -
      weightedApproxDeriv κ u A (weightedMean κ u x) (u i - weightedMean κ u x))

/-- Algebraic identity `M_1 = 2 • M_0 - M_2` relating `weightedSecondApproxDeriv`,
`weightedSecondApproxDerivSymm`, and `weightedSecondApproxDerivSwap`. -/
theorem weightedSecondApproxDeriv_eq_two_mul_symm_sub_swap (κ : ι → E → ℝ) (u : ι → E)
    (A : E → F) (x f g : E) :
    weightedSecondApproxDeriv κ u A x f g =
      (2 : ℝ) • weightedSecondApproxDerivSymm κ u A x f g -
        weightedSecondApproxDerivSwap κ u A x f g := by
  simp only [weightedSecondApproxDeriv_def, weightedSecondApproxDerivSymm,
    weightedSecondApproxDerivSwap, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_smul]
  set c := κ i x * κ j x *
    ⟪u i - weightedMean κ u x, Ring.inverse (weightedCovOp κ u x) f⟫_ℝ *
    ⟪u j - weightedMean κ u x, Ring.inverse (weightedCovOp κ u x) g⟫_ℝ
  set a := weightedApproxDeriv κ u A (u j) (u i - weightedMean κ u x) -
    weightedApproxDeriv κ u A (weightedMean κ u x) (u i - weightedMean κ u x)
  set b := weightedApproxDeriv κ u A (u i) (u j - weightedMean κ u x) -
    weightedApproxDeriv κ u A (weightedMean κ u x) (u j - weightedMean κ u x)
  rw [smul_add, smul_smul, smul_smul]
  have h1 : (2 * c) * (1 / 2 : ℝ) = c := by ring
  rw [h1, add_sub_right_comm, sub_self, zero_add]

/-- Re-indexing `M_2` by swapping `(i, j)` shows `M_2(f, g) = D^2_κ A(x)[g, f]`. -/
theorem weightedSecondApproxDerivSwap_eq_comm (κ : ι → E → ℝ) (u : ι → E) (A : E → F)
    (x f g : E) :
    weightedSecondApproxDerivSwap κ u A x f g = weightedSecondApproxDeriv κ u A x g f := by
  simp only [weightedSecondApproxDerivSwap, weightedSecondApproxDeriv_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  ring

/-- Equality `D^2_κ A(x)[f, g] = M_0` with the symmetrized second-order derivative whenever
`M_1 = M_2`. -/
theorem weightedSecondApproxDeriv_eq_symm_of_eq_swap (κ : ι → E → ℝ) (u : ι → E)
    (A : E → F) (x f g : E)
    (hswap : weightedSecondApproxDeriv κ u A x f g = weightedSecondApproxDerivSwap κ u A x f g) :
    weightedSecondApproxDeriv κ u A x f g = weightedSecondApproxDerivSymm κ u A x f g := by
  have hrel := weightedSecondApproxDeriv_eq_two_mul_symm_sub_swap κ u A x f g
  rw [← hswap] at hrel
  have h2 : (2 : ℝ) • weightedSecondApproxDeriv κ u A x f g =
      (2 : ℝ) • weightedSecondApproxDerivSymm κ u A x f g := by
    calc (2 : ℝ) • weightedSecondApproxDeriv κ u A x f g
        = weightedSecondApproxDeriv κ u A x f g + weightedSecondApproxDeriv κ u A x f g :=
          two_smul ℝ _
      _ = ((2 : ℝ) • weightedSecondApproxDerivSymm κ u A x f g -
            weightedSecondApproxDeriv κ u A x f g) +
          weightedSecondApproxDeriv κ u A x f g := by nth_rw 1 [hrel]
      _ = (2 : ℝ) • weightedSecondApproxDerivSymm κ u A x f g := sub_add_cancel _ _
  exact smul_right_injective F (by norm_num : (2 : ℝ) ≠ 0) h2

/-- Bilinear symmetry `D^2_κ A(x)[f, g] = D^2_κ A(x)[g, f]` whenever `M_1 = M_2`. -/
theorem weightedSecondApproxDeriv_comm_of_eq_swap (κ : ι → E → ℝ) (u : ι → E)
    (A : E → F) (x f g : E)
    (hswap : weightedSecondApproxDeriv κ u A x f g = weightedSecondApproxDerivSwap κ u A x f g) :
    weightedSecondApproxDeriv κ u A x f g = weightedSecondApproxDeriv κ u A x g f := by
  rw [hswap, weightedSecondApproxDerivSwap_eq_comm]

section CompleteBase

variable [CompleteSpace E]

/-- Exact iterated first-derivative formula:
`M_2(f, g) = D_κ (z ↦ D_κ A(z)[f])(x)[g]`. -/
theorem weightedSecondApproxDerivSwap_eq_iterated {κ : ι → E → ℝ} {x : E} {u : ι → E}
    (hsum : ∑ i, κ i x = 1) (hnonneg : ∀ i, 0 ≤ κ i x)
    (hframe : FiniteFrame.IsFrame ℝ (fun i ↦ weightedFrameVec κ u i x))
    (A : E → F) (f g : E) :
    weightedSecondApproxDerivSwap κ u A x f g =
      weightedApproxDeriv κ u (fun z ↦ weightedApproxDeriv κ u A z f) x g := by
  rw [weightedApproxDeriv_apply_eq_sub_at_mean hsum u (fun z ↦ weightedApproxDeriv κ u A z f) g,
    weightedSecondApproxDerivSwap, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hf_rec := weightedFrame_reconstruct hnonneg hframe f
  have hdiff : weightedApproxDeriv κ u A (u j) f -
      weightedApproxDeriv κ u A (weightedMean κ u x) f =
      ∑ i, (κ i x * ⟪u i - weightedMean κ u x, Ring.inverse (weightedCovOp κ u x) f⟫_ℝ) •
        (weightedApproxDeriv κ u A (u j) (u i - weightedMean κ u x) -
          weightedApproxDeriv κ u A (weightedMean κ u x) (u i - weightedMean κ u x)) := by
    calc weightedApproxDeriv κ u A (u j) f -
          weightedApproxDeriv κ u A (weightedMean κ u x) f
        = weightedApproxDeriv κ u A (u j)
            (∑ i, κ i x • ⟪u i - weightedMean κ u x, Ring.inverse (weightedCovOp κ u x) f⟫_ℝ •
              (u i - weightedMean κ u x)) -
          weightedApproxDeriv κ u A (weightedMean κ u x)
            (∑ i, κ i x • ⟪u i - weightedMean κ u x, Ring.inverse (weightedCovOp κ u x) f⟫_ℝ •
              (u i - weightedMean κ u x)) := by
            conv_lhs => rw [← hf_rec]
      _ = ∑ i, (κ i x * ⟪u i - weightedMean κ u x, Ring.inverse (weightedCovOp κ u x) f⟫_ℝ) •
            (weightedApproxDeriv κ u A (u j) (u i - weightedMean κ u x) -
              weightedApproxDeriv κ u A (weightedMean κ u x) (u i - weightedMean κ u x)) := by
          simp only [map_sum, map_smul, ← Finset.sum_sub_distrib, ← smul_sub, smul_smul]
  rw [hdiff, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul, smul_smul]
  congr 1
  ring

/-- Iterated first-derivative formula with swapped directions:
`D^2_κ A(x)[f, g] = D_κ (z ↦ D_κ A(z)[g])(x)[f]`. -/
theorem weightedSecondApproxDeriv_eq_iterated_comm {κ : ι → E → ℝ} {x : E} {u : ι → E}
    (hsum : ∑ i, κ i x = 1) (hnonneg : ∀ i, 0 ≤ κ i x)
    (hframe : FiniteFrame.IsFrame ℝ (fun i ↦ weightedFrameVec κ u i x))
    (A : E → F) (f g : E) :
    weightedSecondApproxDeriv κ u A x f g =
      weightedApproxDeriv κ u (fun z ↦ weightedApproxDeriv κ u A z g) x f := by
  rw [← weightedSecondApproxDerivSwap_eq_comm]
  exact weightedSecondApproxDerivSwap_eq_iterated hsum hnonneg hframe A g f

/-- For any continuous linear map `L : E →L[ℝ] F` and locally weighted frame `(κ, u)` on `E`,
both the second-order ensemble derivative `D^2_κ L(x)[f, g]` and its index-swapped variant vanish
identically, witnessing `hswap` in `weightedSecondApproxDeriv_eq_symm_of_eq_swap` and
`weightedSecondApproxDeriv_comm_of_eq_swap`. -/
theorem weightedSecondApproxDeriv_linear_eq_zero {κ : ι → E → ℝ} {u : ι → E}
    (hsum : ∀ z, ∑ i, κ i z = 1) (hnonneg : ∀ i z, 0 ≤ κ i z)
    (hframe : ∀ z, FiniteFrame.IsFrame ℝ (fun i ↦ weightedFrameVec κ u i z))
    (L : E →L[ℝ] F) (x f g : E) :
    weightedSecondApproxDeriv κ u L x f g = 0 ∧
      weightedSecondApproxDeriv κ u L x f g = weightedSecondApproxDerivSwap κ u L x f g := by
  have hzero : ∀ a b : E, weightedSecondApproxDeriv κ u L x a b = 0 := by
    intro a b
    have hL : ∀ z, weightedApproxDeriv κ u L z = L := fun z ↦
      weightedApproxDeriv_linear (hsum z) (fun i ↦ hnonneg i z) (hframe z) L
    simp only [weightedSecondApproxDeriv_def, hL, sub_self, smul_zero, Finset.sum_const_zero]
  refine ⟨hzero f g, ?_⟩
  rw [hzero f g, weightedSecondApproxDerivSwap_eq_comm, hzero g f]

end CompleteBase

end SecondDerivative

/-! ### Finite-Ensemble Counterexample to Unconditional Index-Swap Symmetry -/

section Counterexample

private abbrev Vec2 := EuclideanSpace ℝ (Fin 2)

private abbrev ceVec (a b : ℝ) : Vec2 :=
  WithLp.toLp 2 ![a, b]

private lemma ceVec_norm_sq (a b : ℝ) : ‖ceVec a b‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
  simp

private lemma ceVec_ext {v w : Vec2} (h0 : v 0 = w 0) (h1 : v 1 = w 1) : v = w := by
  ext i
  fin_cases i <;> assumption

private def ceU : Fin 4 → Vec2
  | 0 => ceVec 1 1
  | 1 => ceVec (-1) 1
  | 2 => ceVec 1 (-1)
  | 3 => ceVec (-1) (-1)

private noncomputable def ceKappa : Fin 4 → Vec2 → ℝ
  | 0, z => if z = ceU 0 then 1 / 2 else 1 / 4
  | 1, z => if z = ceU 0 then 1 / 4 else 1 / 4
  | 2, z => if z = ceU 0 then 1 / 8 else 1 / 4
  | 3, z => if z = ceU 0 then 1 / 8 else 1 / 4

private noncomputable def ceA (z : Vec2) : ℝ :=
  if z = ceU 0 then 1 else 0

private lemma ceU_injective : Function.Injective ceU := by
  intro i j h
  have h0 := congr_arg (fun v : Vec2 ↦ v 0) h
  have h1 := congr_arg (fun v : Vec2 ↦ v 1) h
  fin_cases i <;> fin_cases j <;> simp [ceU] at h0 h1 ⊢ <;> linarith

private lemma zero_ne_ceU0 : (0 : Vec2) ≠ ceU 0 := by
  intro h
  have h0 := congr_arg (fun v : Vec2 ↦ v 0) h
  simp [ceU] at h0

private lemma ceMean_of_ne {z : Vec2} (hz : z ≠ ceU 0) :
    weightedMean ceKappa ceU z = 0 := by
  have hz' : z ≠ ceVec 1 1 := hz
  apply ceVec_ext
  · simp [weightedMean_apply, ceKappa, hz', ceU, Fin.sum_univ_four]
  · simp [weightedMean_apply, ceKappa, hz', ceU, Fin.sum_univ_four]

private lemma ceMean_u0 : weightedMean ceKappa ceU (ceU 0) = ceVec (1 / 4) (1 / 2) := by
  apply ceVec_ext
  · simp [weightedMean_apply, ceKappa, ceU, Fin.sum_univ_four]
    norm_num
  · simp [weightedMean_apply, ceKappa, ceU, Fin.sum_univ_four]
    norm_num

private lemma ceCovOp_of_ne {z : Vec2} (hz : z ≠ ceU 0) :
    weightedCovOp ceKappa ceU z = 1 := by
  ext v i
  have hμ := ceMean_of_ne hz
  fin_cases i <;>
    · simp only [weightedCovOp_apply, hμ, sub_zero, one_apply_eq_self, Fin.sum_univ_four,
        ceKappa, hz, ↓reduceIte]
      simp [ceU, PiLp.inner_apply, Fin.sum_univ_two]
      ring

private noncomputable def ceCovInvU0 : Vec2 →L[ℝ] Vec2 where
  toLinearMap :=
    { toFun := fun v ↦ ceVec ((12 / 11 : ℝ) * v 0 + (-2 / 11 : ℝ) * v 1)
        ((-2 / 11 : ℝ) * v 0 + (15 / 11 : ℝ) * v 1)
      map_add' := fun v w ↦ by
        apply ceVec_ext <;> simp <;> ring
      map_smul' := fun c v ↦ by
        apply ceVec_ext <;> simp <;> ring }
  cont := by fun_prop

private lemma ceCovOp_u0_inv :
    Ring.inverse (weightedCovOp ceKappa ceU (ceU 0)) = ceCovInvU0 := by
  have hmul1 : weightedCovOp ceKappa ceU (ceU 0) * ceCovInvU0 = 1 := by
    ext v i
    fin_cases i <;>
      · simp only [mul_apply_eq_comp, weightedCovOp_apply, ceMean_u0, one_apply_eq_self,
          Fin.sum_univ_four, ceKappa, ↓reduceIte]
        simp [ceU, ceCovInvU0, PiLp.inner_apply, Fin.sum_univ_two]
        ring
  have hmul2 : ceCovInvU0 * weightedCovOp ceKappa ceU (ceU 0) = 1 := by
    ext v i
    fin_cases i <;>
      · simp only [mul_apply_eq_comp, weightedCovOp_apply, ceMean_u0, one_apply_eq_self,
          Fin.sum_univ_four, ceKappa, ↓reduceIte]
        simp [ceU, ceCovInvU0, PiLp.inner_apply, Fin.sum_univ_two]
        ring
  let u : (Vec2 →L[ℝ] Vec2)ˣ := ⟨weightedCovOp ceKappa ceU (ceU 0), ceCovInvU0, hmul1, hmul2⟩
  change Ring.inverse (u : Vec2 →L[ℝ] Vec2) = ceCovInvU0
  rw [Ring.inverse_unit]
  rfl

private lemma ceApproxDeriv_of_ne {z : Vec2} (hz : z ≠ ceU 0) (v : Vec2) :
    weightedApproxDeriv ceKappa ceU ceA z v = (1 / 4 : ℝ) * (v 0 + v 1) := by
  have hsum : ∑ i : Fin 4, ceKappa i z = 1 := by
    simp [Fin.sum_univ_four, ceKappa, hz]; norm_num
  rw [weightedApproxDeriv_apply_eq_sub_at_mean hsum ceU ceA v,
    ceCovOp_of_ne hz, Ring.inverse_one, ceMean_of_ne hz]
  simp only [sub_zero, one_apply_eq_self, Fin.sum_univ_four, ceKappa, hz, ↓reduceIte,
    ceA, ceU_injective.eq_iff]
  simp [ceU, PiLp.inner_apply, Fin.sum_univ_two]
  ring

private lemma ceApproxDeriv_u0 (v : Vec2) :
    weightedApproxDeriv ceKappa ceU ceA (ceU 0) v =
      (4 / 11 : ℝ) * v 0 + (3 / 11 : ℝ) * v 1 := by
  have hsum : ∑ i : Fin 4, ceKappa i (ceU 0) = 1 := by
    simp [Fin.sum_univ_four, ceKappa]; norm_num
  rw [weightedApproxDeriv_apply_eq_sub_at_mean hsum ceU ceA v, ceCovOp_u0_inv, ceMean_u0]
  simp only [Fin.sum_univ_four, ceKappa, ↓reduceIte, ceA, ceU_injective.eq_iff]
  simp [ceCovInvU0, ceU, PiLp.inner_apply, Fin.sum_univ_two]
  ring

private lemma ceIsFrame (z : Vec2) :
    FiniteFrame.IsFrame ℝ (fun i ↦ weightedFrameVec ceKappa ceU i z) := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  rw [FiniteFrame.isFrame_iff_span_range_eq_top, eq_top_iff, ← e.toBasis.span_eq,
    Submodule.span_le]
  have hmem : ∀ i : Fin 4,
      ceU i - weightedMean ceKappa ceU z ∈
        Submodule.span ℝ (Set.range fun k ↦ weightedFrameVec ceKappa ceU k z) := by
    intro i
    have hpos : 0 < ceKappa i z := by
      fin_cases i <;> by_cases hz : z = ceU 0 <;> simp [ceKappa, hz]
    have hsq : Real.sqrt (ceKappa i z) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
    have heq : ceU i - weightedMean ceKappa ceU z =
        (Real.sqrt (ceKappa i z))⁻¹ • weightedFrameVec ceKappa ceU i z := by
      rw [weightedFrameVec_apply, smul_smul, inv_mul_cancel₀ hsq, one_smul]
    rw [heq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  rintro _ ⟨j, rfl⟩
  change e j ∈ Submodule.span ℝ (Set.range fun k ↦ weightedFrameVec ceKappa ceU k z)
  fin_cases j
  · change e 0 ∈ Submodule.span ℝ (Set.range fun k ↦ weightedFrameVec ceKappa ceU k z)
    have he0 : e 0 = (1 / 2 : ℝ) •
        ((ceU 0 - weightedMean ceKappa ceU z) - (ceU 1 - weightedMean ceKappa ceU z)) := by
      apply ceVec_ext <;> simp [e, EuclideanSpace.basisFun_apply, ceU]; norm_num
    rw [he0]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (hmem 0) (hmem 1))
  · change e 1 ∈ Submodule.span ℝ (Set.range fun k ↦ weightedFrameVec ceKappa ceU k z)
    have he1 : e 1 = (1 / 2 : ℝ) •
        ((ceU 0 - weightedMean ceKappa ceU z) - (ceU 2 - weightedMean ceKappa ceU z)) := by
      apply ceVec_ext <;> simp [e, EuclideanSpace.basisFun_apply, ceU]; norm_num
    rw [he1]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (hmem 0) (hmem 2))

/-- Counterexample refuting both claims of Lemma `\label{lem:symmetrised}` (`article_v4.tex`,
lines 347–415) under all standing hypotheses everywhere on `ℝ²`: `κ` sums to `1` and is strictly
positive at every `z`, the locally weighted ensemble forms a finite frame at every `z`, yet at
`x = 0`, `M_1 = 1 / 22`, `M_0 = 1 / 44`, and `M_2 = D_κ (z ↦ D_κ A(z)[f])(x)[g] = 0`, so
`M_1 ≠ M_2`, `M_1 ≠ M_0`, and `D^2_κ A(x)[f, g] ≠ D_κ (z ↦ D_κ A(z)[f])(x)[g]`. -/
theorem exists_weightedSecondApproxDeriv_ne_swap :
    ∃ (κ : Fin 4 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (u : Fin 4 → EuclideanSpace ℝ (Fin 2))
      (A : EuclideanSpace ℝ (Fin 2) → ℝ)
      (x f g : EuclideanSpace ℝ (Fin 2)),
      (∀ z, ∑ i, κ i z = 1) ∧
      (∀ i z, 0 < κ i z) ∧
      (∀ z, FiniteFrame.IsFrame ℝ (fun i ↦ weightedFrameVec κ u i z)) ∧
      weightedSecondApproxDeriv κ u A x f g ≠ weightedSecondApproxDerivSwap κ u A x f g ∧
      weightedSecondApproxDeriv κ u A x f g ≠ weightedSecondApproxDerivSymm κ u A x f g ∧
      weightedSecondApproxDeriv κ u A x f g ≠
        weightedApproxDeriv κ u (fun z ↦ weightedApproxDeriv κ u A z f) x g := by
  have hsum : ∀ z, ∑ i : Fin 4, ceKappa i z = 1 := fun z ↦ by
    by_cases hz : z = ceU 0 <;> simp [Fin.sum_univ_four, ceKappa, hz] <;> norm_num
  have hpos : ∀ i (z : Vec2), 0 < ceKappa i z := fun i z ↦ by
    fin_cases i <;> by_cases hz : z = ceU 0 <;> simp [ceKappa, hz]
  have hframe : ∀ z, FiniteFrame.IsFrame ℝ (fun i ↦ weightedFrameVec ceKappa ceU i z) := ceIsFrame
  have h0 := zero_ne_ceU0
  have h1 : ceU 1 ≠ ceU 0 := ceU_injective.ne (by decide)
  have h2 : ceU 2 ≠ ceU 0 := ceU_injective.ne (by decide)
  have h3 : ceU 3 ≠ ceU 0 := ceU_injective.ne (by decide)
  have hM1 : weightedSecondApproxDeriv ceKappa ceU ceA 0 (ceVec 1 1) (ceVec 1 (-1)) =
      1 / 22 := by
    simp only [weightedSecondApproxDeriv_def, Fin.sum_univ_four, ceMean_of_ne h0, sub_zero,
      ceCovOp_of_ne h0, Ring.inverse_one, one_apply_eq_self, ceKappa, h0, ↓reduceIte,
      ceApproxDeriv_u0, ceApproxDeriv_of_ne h0, ceApproxDeriv_of_ne h1,
      ceApproxDeriv_of_ne h2, ceApproxDeriv_of_ne h3]
    simp [ceU, ceVec_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
    norm_num
  have hM2 : weightedSecondApproxDerivSwap ceKappa ceU ceA 0 (ceVec 1 1) (ceVec 1 (-1)) = 0 := by
    simp only [weightedSecondApproxDerivSwap, Fin.sum_univ_four, ceMean_of_ne h0, sub_zero,
      ceCovOp_of_ne h0, Ring.inverse_one, one_apply_eq_self, ceKappa, h0, ↓reduceIte,
      ceApproxDeriv_u0, ceApproxDeriv_of_ne h0, ceApproxDeriv_of_ne h1,
      ceApproxDeriv_of_ne h2, ceApproxDeriv_of_ne h3]
    simp [ceU, ceVec_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
  have hM0 : weightedSecondApproxDerivSymm ceKappa ceU ceA 0 (ceVec 1 1) (ceVec 1 (-1)) =
      1 / 44 := by
    simp only [weightedSecondApproxDerivSymm, Fin.sum_univ_four, ceMean_of_ne h0, sub_zero,
      ceCovOp_of_ne h0, Ring.inverse_one, one_apply_eq_self, ceKappa, h0, ↓reduceIte,
      ceApproxDeriv_u0, ceApproxDeriv_of_ne h0, ceApproxDeriv_of_ne h1,
      ceApproxDeriv_of_ne h2, ceApproxDeriv_of_ne h3]
    simp [ceU, ceVec_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
    norm_num
  have hne2 : weightedSecondApproxDeriv ceKappa ceU ceA 0 (ceVec 1 1) (ceVec 1 (-1)) ≠
      weightedSecondApproxDerivSwap ceKappa ceU ceA 0 (ceVec 1 1) (ceVec 1 (-1)) := by
    rw [hM1, hM2]; norm_num
  have hne0 : weightedSecondApproxDeriv ceKappa ceU ceA 0 (ceVec 1 1) (ceVec 1 (-1)) ≠
      weightedSecondApproxDerivSymm ceKappa ceU ceA 0 (ceVec 1 1) (ceVec 1 (-1)) := by
    rw [hM1, hM0]; norm_num
  have hneIter : weightedSecondApproxDeriv ceKappa ceU ceA 0 (ceVec 1 1) (ceVec 1 (-1)) ≠
      weightedApproxDeriv ceKappa ceU
        (fun z ↦ weightedApproxDeriv ceKappa ceU ceA z (ceVec 1 1)) 0 (ceVec 1 (-1)) := by
    rw [← weightedSecondApproxDerivSwap_eq_iterated (hsum 0) (fun i ↦ (hpos i 0).le) (hframe 0)]
    exact hne2
  exact ⟨ceKappa, ceU, ceA, 0, ceVec 1 1, ceVec 1 (-1), hsum, hpos, hframe, hne2, hne0, hneIter⟩

end Counterexample

end Papers.arxiv_2402_00027
