module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yizhou Liu, "Complex fractal trainability
   boundary can arise from trivial non-convexity", arXiv:2406.13971 (v1),
   https://arxiv.org/abs/2406.13971v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Gradient Descent Dynamics, Perturbed Quadratic Losses, and Boundary Grids

Core definitions and first-order calculus for Yizhou Liu,
*Complex fractal trainability boundary can arise from trivial non-convexity* (`arXiv:2406.13971v1`).

## Main declarations

- `Papers.arxiv_2406_13971.gdStep`, `gdIter`: discrete gradient descent step and trajectory.
- `Papers.arxiv_2406_13971.IsBoundedTraj`, `isFiniteHorizonDivergent`: asymptotic and
  finite-horizon trajectory boundedness/divergence predicates.
- `Papers.arxiv_2406_13971.gridPoint`, `boundarySegments`, `boundarySegmentCount`: coarse-grained
  learning-rate grid and boundary segment set `B_N`.
- `Papers.arxiv_2406_13971.quadLoss`, `additiveLoss`, `multiplicativeLoss`,
  `twoCosineAdditiveLoss`: 1D quadratic and cosine-perturbed objective functions.
- `Papers.arxiv_2406_13971.quadLossNd`, `additiveLossNd`, `multiplicativeLossNd`:
  high-dimensional quadratic and cosine-perturbed objective functions on
  `EuclideanSpace ℝ (Fin d)`.
- `Papers.arxiv_2406_13971.additiveRoughness`, `multiplicativeRoughness`:
  renormalization-invariant roughness parameters `θ₊ = ε / λ²` and `θ_× = ε`.

## Source correspondence

- Equation (1) (`main.tex:53`): `gdStep`, `gdIter`.
- Equations (2)–(3) (`main.tex:67, 71`): `quadLoss`, `additiveLoss`, `multiplicativeLoss`.
- Equation (4) & Figure 1 (`main.tex:76-80, 170-172`): `gridPoint`, `boundarySegments`,
  `boundarySegmentCount`.
- Equations (7)–(8) (`main.tex:108, 122`): `additiveRoughness`, `multiplicativeRoughness`.
- Equations (9)–(11) (`main.tex:130, 139, 143`): `twoCosineAdditiveLoss`, `additiveLossNd`,
  `multiplicativeLossNd`.

## Formalization Notes

None in this module.
-/

namespace Papers.arxiv_2406_13971

public section

section Dynamics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- One step of gradient descent on objective `f` with learning rate `s`. -/
@[expose]
noncomputable def gdStep (f : E → ℝ) (s : ℝ) (x : E) : E :=
  x - s • gradient f x

@[simp]
theorem gdStep_apply (f : E → ℝ) (s : ℝ) (x : E) :
    gdStep f s x = x - s • gradient f x :=
  rfl

theorem gdStep_real_apply (f : ℝ → ℝ) (s x : ℝ) :
    gdStep f s x = x - s * deriv f x := by
  simp [gdStep, gradient_eq_deriv', smul_eq_mul]

/-- The `k`-th iterate of gradient descent on `f` with learning rate `s` starting from `x₀`. -/
@[expose]
noncomputable def gdIter (f : E → ℝ) (s : ℝ) (x₀ : E) : ℕ → E
  | 0 => x₀
  | k + 1 => gdStep f s (gdIter f s x₀ k)

@[simp]
theorem gdIter_zero (f : E → ℝ) (s : ℝ) (x₀ : E) :
    gdIter f s x₀ 0 = x₀ :=
  rfl

@[simp]
theorem gdIter_succ (f : E → ℝ) (s : ℝ) (x₀ : E) (k : ℕ) :
    gdIter f s x₀ (k + 1) = gdStep f s (gdIter f s x₀ k) :=
  rfl

theorem gdIter_eq_iterate (f : E → ℝ) (s : ℝ) (x₀ : E) (k : ℕ) :
    gdIter f s x₀ k = (gdStep f s)^[k] x₀ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [gdIter_succ, Function.iterate_succ_apply', ih]

/-- A gradient descent trajectory is bounded when the set of iterates is norm-bounded. -/
def IsBoundedTraj (f : E → ℝ) (s : ℝ) (x₀ : E) : Prop :=
  Bornology.IsBounded (Set.range (gdIter f s x₀))

theorem isBoundedTraj_iff_exists_norm_le (f : E → ℝ) (s : ℝ) (x₀ : E) :
    IsBoundedTraj f s x₀ ↔ ∃ M : ℝ, ∀ k : ℕ, ‖gdIter f s x₀ k‖ ≤ M := by
  rw [IsBoundedTraj, isBounded_iff_forall_norm_le]
  simp

/-- Finite-horizon divergence criterion: the sum of loss values over `K` steps exceeds `B`. -/
noncomputable def isFiniteHorizonDivergent (f : E → ℝ) (s : ℝ) (x₀ : E) (K : ℕ) (B : ℝ) : Prop :=
  B < ∑ k ∈ Finset.range K, f (gdIter f s x₀ k)

theorem isFiniteHorizonDivergent_iff (f : E → ℝ) (s : ℝ) (x₀ : E) (K : ℕ) (B : ℝ) :
    isFiniteHorizonDivergent f s x₀ K B ↔ B < ∑ k ∈ Finset.range K, f (gdIter f s x₀ k) :=
  Iff.rfl

end Dynamics

section BoundaryGrid

/-- The `j`-th grid point on `[sMin, sMax]` subdivided into `N` equal segments. -/
@[expose]
noncomputable def gridPoint (sMin sMax : ℝ) (N j : ℕ) : ℝ :=
  sMin + (j : ℝ) * ((sMax - sMin) / (N : ℝ))

@[simp]
theorem gridPoint_apply (sMin sMax : ℝ) (N j : ℕ) :
    gridPoint sMin sMax N j = sMin + (j : ℝ) * ((sMax - sMin) / (N : ℝ)) :=
  rfl

theorem gridPoint_zero (sMin sMax : ℝ) (N : ℕ) :
    gridPoint sMin sMax N 0 = sMin := by
  simp [gridPoint]

theorem gridPoint_self (sMin sMax : ℝ) {N : ℕ} (hN : N ≠ 0) :
    gridPoint sMin sMax N N = sMax := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  simp only [gridPoint]
  field_simp [hN']
  ring

theorem gridPoint_mono {sMin sMax : ℝ} (hs : sMin ≤ sMax) (N : ℕ) {i j : ℕ} (hij : i ≤ j) :
    gridPoint sMin sMax N i ≤ gridPoint sMin sMax N j := by
  simp only [gridPoint]
  have hstep : 0 ≤ (sMax - sMin) / (N : ℝ) := div_nonneg (sub_nonneg.mpr hs) (Nat.cast_nonneg N)
  have hij' : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
  linarith [mul_le_mul_of_nonneg_right hij' hstep]

/-- Coarse-grained boundary segment set `B_N` of segment indices `j ∈ {0, ..., N - 1}` whose
endpoints have opposite truth values under divergence predicate `D`. -/
noncomputable def boundarySegments (D : ℝ → Prop) (sMin sMax : ℝ) (N : ℕ) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter fun j ↦
    ¬(D (gridPoint sMin sMax N j.1) ↔ D (gridPoint sMin sMax N (j.1 + 1)))

/-- Cardinality `|B_N|` of the coarse-grained boundary segment set. -/
@[expose]
noncomputable def boundarySegmentCount (D : ℝ → Prop) (sMin sMax : ℝ) (N : ℕ) : ℕ :=
  (boundarySegments D sMin sMax N).card

theorem boundarySegmentCount_apply (D : ℝ → Prop) (sMin sMax : ℝ) (N : ℕ) :
    boundarySegmentCount D sMin sMax N = (boundarySegments D sMin sMax N).card :=
  rfl

theorem mem_boundarySegments_iff {D : ℝ → Prop} {sMin sMax : ℝ} {N : ℕ} {j : Fin N} :
    j ∈ boundarySegments D sMin sMax N ↔
      ¬(D (gridPoint sMin sMax N j.1) ↔ D (gridPoint sMin sMax N (j.1 + 1))) := by
  classical
  simp [boundarySegments]

theorem boundarySegmentCount_congr {D₁ D₂ : ℝ → Prop} (h : ∀ s, D₁ s ↔ D₂ s)
    (sMin sMax : ℝ) (N : ℕ) :
    boundarySegmentCount D₁ sMin sMax N = boundarySegmentCount D₂ sMin sMax N := by
  classical
  simp only [boundarySegmentCount, boundarySegments]
  congr 1
  ext j
  simp [h]

end BoundaryGrid

section LossDefinitions

/-- Unperturbed quadratic loss `f₀(x) = x²`. -/
@[expose]
def quadLoss (x : ℝ) : ℝ :=
  x ^ 2

@[simp]
theorem quadLoss_apply (x : ℝ) : quadLoss x = x ^ 2 :=
  rfl

theorem quadLoss_def : quadLoss = fun x ↦ x ^ 2 :=
  rfl

/-- Additive cosine-perturbed quadratic loss `f₊(x) = x² + ε cos(2π x / λ)`. -/
@[expose]
noncomputable def additiveLoss (ε lam x : ℝ) : ℝ :=
  x ^ 2 + ε * Real.cos (2 * Real.pi * x / lam)

@[simp]
theorem additiveLoss_apply (ε lam x : ℝ) :
    additiveLoss ε lam x = x ^ 2 + ε * Real.cos (2 * Real.pi * x / lam) :=
  rfl

theorem additiveLoss_def (ε lam : ℝ) :
    additiveLoss ε lam = fun x ↦ x ^ 2 + ε * Real.cos (2 * Real.pi * x / lam) :=
  rfl

/-- Multiplicative cosine-perturbed quadratic loss `f_×(x) = x² (1 + ε cos(2π x / λ))`. -/
@[expose]
noncomputable def multiplicativeLoss (ε lam x : ℝ) : ℝ :=
  x ^ 2 * (1 + ε * Real.cos (2 * Real.pi * x / lam))

@[simp]
theorem multiplicativeLoss_apply (ε lam x : ℝ) :
    multiplicativeLoss ε lam x = x ^ 2 * (1 + ε * Real.cos (2 * Real.pi * x / lam)) :=
  rfl

theorem multiplicativeLoss_def (ε lam : ℝ) :
    multiplicativeLoss ε lam = fun x ↦ x ^ 2 * (1 + ε * Real.cos (2 * Real.pi * x / lam)) :=
  rfl

/-- Two-frequency additive cosine-perturbed quadratic loss. -/
@[expose]
noncomputable def twoCosineAdditiveLoss (ε₁ lam₁ ε₂ lam₂ x : ℝ) : ℝ :=
  x ^ 2 + ε₁ * Real.cos (2 * Real.pi * x / lam₁) + ε₂ * Real.cos (2 * Real.pi * x / lam₂)

@[simp]
theorem twoCosineAdditiveLoss_apply (ε₁ lam₁ ε₂ lam₂ x : ℝ) :
    twoCosineAdditiveLoss ε₁ lam₁ ε₂ lam₂ x =
      x ^ 2 + ε₁ * Real.cos (2 * Real.pi * x / lam₁) + ε₂ * Real.cos (2 * Real.pi * x / lam₂) :=
  rfl

theorem twoCosineAdditiveLoss_def (ε₁ lam₁ ε₂ lam₂ : ℝ) :
    twoCosineAdditiveLoss ε₁ lam₁ ε₂ lam₂ =
      fun x ↦ x ^ 2 + ε₁ * Real.cos (2 * Real.pi * x / lam₁) +
        ε₂ * Real.cos (2 * Real.pi * x / lam₂) :=
  rfl

/-- `d`-dimensional quadratic loss `∑ i, x_i²` on `EuclideanSpace ℝ (Fin d)`. -/
@[expose]
def quadLossNd {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, x i ^ 2

@[simp]
theorem quadLossNd_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    quadLossNd x = ∑ i : Fin d, x i ^ 2 :=
  rfl

theorem quadLossNd_def (d : ℕ) :
    (quadLossNd : EuclideanSpace ℝ (Fin d) → ℝ) = fun x ↦ ∑ i : Fin d, x i ^ 2 :=
  rfl

/-- `d`-dimensional additive cosine-perturbed loss `∑ i, x_i² + ε ∑ i, cos(2π x_i / λ)`. -/
@[expose]
noncomputable def additiveLossNd {d : ℕ} (ε lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∑ i : Fin d, x i ^ 2) + ε * ∑ i : Fin d, Real.cos (2 * Real.pi * x i / lam)

@[simp]
theorem additiveLossNd_apply {d : ℕ} (ε lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    additiveLossNd ε lam x =
      (∑ i : Fin d, x i ^ 2) + ε * ∑ i : Fin d, Real.cos (2 * Real.pi * x i / lam) :=
  rfl

theorem additiveLossNd_def (d : ℕ) (ε lam : ℝ) :
    (additiveLossNd ε lam : EuclideanSpace ℝ (Fin d) → ℝ) =
      fun x ↦ (∑ i : Fin d, x i ^ 2) + ε * ∑ i : Fin d, Real.cos (2 * Real.pi * x i / lam) :=
  rfl

/-- `d`-dimensional multiplicative cosine-perturbed loss
`(1 + ε ∑ i, cos(2π x_i / λ)) ∑ i, x_i²`. -/
@[expose]
noncomputable def multiplicativeLossNd {d : ℕ} (ε lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 + ε * ∑ i : Fin d, Real.cos (2 * Real.pi * x i / lam)) * ∑ i : Fin d, x i ^ 2

@[simp]
theorem multiplicativeLossNd_apply {d : ℕ} (ε lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    multiplicativeLossNd ε lam x =
      (1 + ε * ∑ i : Fin d, Real.cos (2 * Real.pi * x i / lam)) * ∑ i : Fin d, x i ^ 2 :=
  rfl

theorem multiplicativeLossNd_def (d : ℕ) (ε lam : ℝ) :
    (multiplicativeLossNd ε lam : EuclideanSpace ℝ (Fin d) → ℝ) =
      fun x ↦ (1 + ε * ∑ i : Fin d, Real.cos (2 * Real.pi * x i / lam)) * ∑ i : Fin d, x i ^ 2 :=
  rfl

/-- Roughness `θ₊ = ε / λ²` of the additive cosine perturbation. -/
@[expose]
noncomputable def additiveRoughness (ε lam : ℝ) : ℝ :=
  ε / lam ^ 2

@[simp]
theorem additiveRoughness_apply (ε lam : ℝ) :
    additiveRoughness ε lam = ε / lam ^ 2 :=
  rfl

/-- Roughness `θ_× = ε` of the multiplicative cosine perturbation. -/
@[expose]
def multiplicativeRoughness (ε : ℝ) : ℝ :=
  ε

@[simp]
theorem multiplicativeRoughness_apply (ε : ℝ) :
    multiplicativeRoughness ε = ε :=
  rfl

end LossDefinitions

section FirstOrderCalculus

theorem hasDerivAt_quadLoss (x : ℝ) :
    HasDerivAt quadLoss (2 * x) x := by
  convert (hasDerivAt_id x).mul (hasDerivAt_id x) using 1
  · ext y
    simp [quadLoss_apply, sq]
  · simp
    ring

theorem deriv_quadLoss (x : ℝ) :
    deriv quadLoss x = 2 * x :=
  (hasDerivAt_quadLoss x).deriv

theorem differentiable_quadLoss :
    Differentiable ℝ quadLoss :=
  fun x ↦ (hasDerivAt_quadLoss x).differentiableAt

private theorem hasDerivAt_cos_scaled (lam x : ℝ) :
    HasDerivAt (fun t ↦ Real.cos (2 * Real.pi * t / lam))
      (-Real.sin (2 * Real.pi * x / lam) * (2 * Real.pi / lam)) x := by
  have harg : HasDerivAt (fun t ↦ 2 * Real.pi * t / lam) (2 * Real.pi / lam) x := by
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      ((hasDerivAt_id x).const_mul (2 * Real.pi / lam))
  exact (Real.hasDerivAt_cos (2 * Real.pi * x / lam)).comp x harg

theorem hasDerivAt_additiveLoss (ε lam x : ℝ) :
    HasDerivAt (additiveLoss ε lam)
      (2 * x - 2 * Real.pi * ε / lam * Real.sin (2 * Real.pi * x / lam)) x := by
  have h1 := hasDerivAt_quadLoss x
  have h2 := (hasDerivAt_cos_scaled lam x).const_mul ε
  convert h1.add h2 using 1
  · ext y
    simp [additiveLoss_apply]
  · ring

theorem deriv_additiveLoss (ε lam x : ℝ) :
    deriv (additiveLoss ε lam) x =
      2 * x - 2 * Real.pi * ε / lam * Real.sin (2 * Real.pi * x / lam) :=
  (hasDerivAt_additiveLoss ε lam x).deriv

theorem differentiable_additiveLoss (ε lam : ℝ) :
    Differentiable ℝ (additiveLoss ε lam) :=
  fun x ↦ (hasDerivAt_additiveLoss ε lam x).differentiableAt

theorem hasDerivAt_multiplicativeLoss (ε lam x : ℝ) :
    HasDerivAt (multiplicativeLoss ε lam)
      (2 * x * (1 + ε * Real.cos (2 * Real.pi * x / lam)) -
        2 * Real.pi * ε * x ^ 2 / lam * Real.sin (2 * Real.pi * x / lam)) x := by
  have h1 := hasDerivAt_quadLoss x
  have h2 := ((hasDerivAt_cos_scaled lam x).const_mul ε).const_add 1
  convert h1.mul h2 using 1
  · ext y
    simp [multiplicativeLoss_apply]
  · simp only [quadLoss_apply]
    ring

theorem deriv_multiplicativeLoss (ε lam x : ℝ) :
    deriv (multiplicativeLoss ε lam) x =
      2 * x * (1 + ε * Real.cos (2 * Real.pi * x / lam)) -
        2 * Real.pi * ε * x ^ 2 / lam * Real.sin (2 * Real.pi * x / lam) :=
  (hasDerivAt_multiplicativeLoss ε lam x).deriv

theorem differentiable_multiplicativeLoss (ε lam : ℝ) :
    Differentiable ℝ (multiplicativeLoss ε lam) :=
  fun x ↦ (hasDerivAt_multiplicativeLoss ε lam x).differentiableAt

theorem hasDerivAt_twoCosineAdditiveLoss (ε₁ lam₁ ε₂ lam₂ x : ℝ) :
    HasDerivAt (twoCosineAdditiveLoss ε₁ lam₁ ε₂ lam₂)
      (2 * x - 2 * Real.pi * ε₁ / lam₁ * Real.sin (2 * Real.pi * x / lam₁) -
        2 * Real.pi * ε₂ / lam₂ * Real.sin (2 * Real.pi * x / lam₂)) x := by
  have h1 := hasDerivAt_quadLoss x
  have h2 := (hasDerivAt_cos_scaled lam₁ x).const_mul ε₁
  have h3 := (hasDerivAt_cos_scaled lam₂ x).const_mul ε₂
  convert (h1.add h2).add h3 using 1
  · ext y
    simp [twoCosineAdditiveLoss_apply]
  · ring

theorem deriv_twoCosineAdditiveLoss (ε₁ lam₁ ε₂ lam₂ x : ℝ) :
    deriv (twoCosineAdditiveLoss ε₁ lam₁ ε₂ lam₂) x =
      2 * x - 2 * Real.pi * ε₁ / lam₁ * Real.sin (2 * Real.pi * x / lam₁) -
        2 * Real.pi * ε₂ / lam₂ * Real.sin (2 * Real.pi * x / lam₂) :=
  (hasDerivAt_twoCosineAdditiveLoss ε₁ lam₁ ε₂ lam₂ x).deriv

theorem differentiable_twoCosineAdditiveLoss (ε₁ lam₁ ε₂ lam₂ : ℝ) :
    Differentiable ℝ (twoCosineAdditiveLoss ε₁ lam₁ ε₂ lam₂) :=
  fun x ↦ (hasDerivAt_twoCosineAdditiveLoss ε₁ lam₁ ε₂ lam₂ x).differentiableAt

private theorem hasFDerivAt_coord {d : ℕ} (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y i)
      (EuclideanSpace.proj (𝕜 := ℝ) i) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt

private theorem hasFDerivAt_sum_sq {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin d, y i ^ 2)
      (∑ i : Fin d, (2 * x i) • EuclideanSpace.proj (𝕜 := ℝ) i) x := by
  have h : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y i ^ 2)
        ((2 * x i) • EuclideanSpace.proj (𝕜 := ℝ) i) x := by
    intro i _
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x i) (x i) := by
      simpa [quadLoss_def] using hasDerivAt_quadLoss (x i)
    exact hsq.comp_hasFDerivAt x (hasFDerivAt_coord i x)
  convert HasFDerivAt.sum h using 1
  ext y
  simp

private theorem hasFDerivAt_sum_cos {d : ℕ} (lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin d, Real.cos (2 * Real.pi * y i / lam))
      (∑ i : Fin d, (-Real.sin (2 * Real.pi * x i / lam) * (2 * Real.pi / lam)) •
        EuclideanSpace.proj (𝕜 := ℝ) i) x := by
  have h : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.cos (2 * Real.pi * y i / lam))
        ((-Real.sin (2 * Real.pi * x i / lam) * (2 * Real.pi / lam)) •
          EuclideanSpace.proj (𝕜 := ℝ) i) x := by
    intro i _
    exact (hasDerivAt_cos_scaled lam (x i)).comp_hasFDerivAt x (hasFDerivAt_coord i x)
  convert HasFDerivAt.sum h using 1
  ext y
  simp

theorem differentiable_quadLossNd (d : ℕ) :
    Differentiable ℝ (quadLossNd : EuclideanSpace ℝ (Fin d) → ℝ) :=
  fun x ↦ (hasFDerivAt_sum_sq x).differentiableAt

theorem differentiable_additiveLossNd (d : ℕ) (ε lam : ℝ) :
    Differentiable ℝ (additiveLossNd ε lam : EuclideanSpace ℝ (Fin d) → ℝ) := by
  intro x
  exact ((hasFDerivAt_sum_sq x).add ((hasFDerivAt_sum_cos lam x).const_mul ε)).differentiableAt

theorem differentiable_multiplicativeLossNd (d : ℕ) (ε lam : ℝ) :
    Differentiable ℝ (multiplicativeLossNd ε lam : EuclideanSpace ℝ (Fin d) → ℝ) := by
  intro x
  have h1 := ((hasFDerivAt_sum_cos lam x).const_mul ε).const_add 1
  have h2 := hasFDerivAt_sum_sq x
  exact (h1.mul h2).differentiableAt

end FirstOrderCalculus

end

end Papers.arxiv_2406_13971
