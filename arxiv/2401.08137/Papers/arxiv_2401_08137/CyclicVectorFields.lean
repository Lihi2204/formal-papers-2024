module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengmeng Gao, Dun Zhou, "Dynamics of a
   class of time-period strongly 2-cooperative system: Integer-valued Lyapunov function and
   embedding property of limit sets", arXiv:2401.08137, https://arxiv.org/abs/2401.08137, DOI:
   https://doi.org/10.1016/j.jde.2025.01.004. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08137.CyclicSignHelpers
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Convex.Basic

/-!
# Cyclic Feedback Vector Fields and Coordinate Partial Derivatives

This module formalizes coordinate partial derivatives, Jacobian matrices, and the cyclic
feedback differential system hypotheses (1.3)–(1.8)
from Section 1 of Gao–Zhou (`main.tex` L147–201):

1. **Coordinate partial derivatives and Jacobian matrices**:
   `partialDeriv` and `jacobianMatrix` evaluate spatial partial derivatives via `fderiv ℝ`,
   with `jacobianMatrix_mulVec` equating `(jacobianMatrix f t x).mulVec v` to `L v` whenever
   `HasFDerivAt (f t) L x`, and `partialDeriv_eq_deriv_line` equating it to directional `deriv`.
2. **Cyclic feedback vector fields and reduced canonical form**:
   `IsCyclicFeedbackField Ω T δ f` formalizes $T$-periodic $C^1$ cyclic feedback vector fields on
   an open nonempty convex domain $\Omega \subseteq \mathbb{R}^n$, and
   `IsSimpleCyclicFeedbackField Ω T Δ f` specializes to the canonical sign signature
   `simpleSign Δ = (Δ, 1, …, 1)` with $\Delta \in \{1, -1\}$.
3. **Nontriviality witnesses**:
   explicit linear cyclic feedback field witness on `Fin 4 → ℝ` and negative witness (`0`).

## Main declarations

- `Papers.arxiv_2401_08137.partialDeriv`, `Papers.arxiv_2401_08137.jacobianMatrix`,
  `Papers.arxiv_2401_08137.hasFDerivAt_partialDeriv`,
  `Papers.arxiv_2401_08137.jacobianMatrix_mulVec`.
- `Papers.arxiv_2401_08137.IsCyclicFeedbackField`, `Papers.arxiv_2401_08137.simpleSign`,
  `Papers.arxiv_2401_08137.IsSimpleCyclicFeedbackField`,
  `Papers.arxiv_2401_08137.differentiableAt_of_contDiffOn_uncurry`.

## Source correspondence

Corresponds to `main.tex` (Section 1, L147–201):
Equations (1.3), (1.4), and (1.8) (see `README.md` `## Formalization Notes` regarding the
superdiagonal index range in (1.4)).
-/

public section

namespace Papers.arxiv_2401_08137

open Filter Function Matrix Set Topology

section PartialDeriv

/-- Spatial partial derivative `∂(f t · i)/∂x_j` at `(t, x)` computed via the Fréchet derivative
`fderiv ℝ` along the `j`-th standard basis vector `Pi.single j 1`. -/
noncomputable def partialDeriv {n : ℕ} (f : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (t : ℝ) (x : Fin n → ℝ) (i j : Fin n) : ℝ :=
  fderiv ℝ (fun y : Fin n → ℝ ↦ f t y i) x (Pi.single j 1)

/-- Defining equality for `partialDeriv`. -/
theorem partialDeriv_def {n : ℕ} (f : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (t : ℝ) (x : Fin n → ℝ) (i j : Fin n) :
    partialDeriv f t x i j = fderiv ℝ (fun y : Fin n → ℝ ↦ f t y i) x (Pi.single j 1) := (rfl)

/-- Spatial Jacobian matrix of `f t` at `x`, with `(i, j)` entry `partialDeriv f t x i j`. -/
noncomputable def jacobianMatrix {n : ℕ} (f : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (t : ℝ) (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ partialDeriv f t x i j

/-- Defining equality for `jacobianMatrix`. -/
theorem jacobianMatrix_def {n : ℕ} (f : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (t : ℝ) (x : Fin n → ℝ) :
    jacobianMatrix f t x = Matrix.of fun i j ↦ partialDeriv f t x i j := (rfl)

@[simp, grind =]
theorem jacobianMatrix_apply {n : ℕ} (f : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (t : ℝ) (x : Fin n → ℝ) (i j : Fin n) :
    jacobianMatrix f t x i j = partialDeriv f t x i j := (rfl)

/-- If `f t` has Fréchet derivative `L` at `x`, then `partialDeriv f t x i j = L (Pi.single j 1) i`.
-/
theorem hasFDerivAt_partialDeriv {n : ℕ} {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    {t : ℝ} {x : Fin n → ℝ} {L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)}
    (hf : HasFDerivAt (f t) L x) (i j : Fin n) :
    partialDeriv f t x i j = L (Pi.single j 1) i := by
  have hi : HasFDerivAt (fun y : Fin n → ℝ ↦ f t y i)
      ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ ↦ ℝ) i).comp L) x :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ ↦ ℝ) i).hasFDerivAt.comp x hf
  rw [partialDeriv_def, hi.fderiv]
  rfl

/-- If `f t` has Fréchet derivative `L` at `x`, then multiplying `jacobianMatrix f t x` by any
vector `v` reproduces `L v`. -/
theorem jacobianMatrix_mulVec {n : ℕ} {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    {t : ℝ} {x : Fin n → ℝ} {L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)}
    (hf : HasFDerivAt (f t) L x) (v : Fin n → ℝ) :
    (jacobianMatrix f t x).mulVec v = L v := by
  ext i
  have hv : v = ∑ j : Fin n, v j • Pi.single j (1 : ℝ) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    (jacobianMatrix f t x).mulVec v i
        = ∑ j : Fin n, partialDeriv f t x i j * v j := by
          simp [Matrix.mulVec, dotProduct]
    _ = ∑ j : Fin n, v j * L (Pi.single j 1) i := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hasFDerivAt_partialDeriv hf i j, mul_comm]
    _ = (∑ j : Fin n, v j • L (Pi.single j 1)) i := by
          simp [Finset.sum_apply]
    _ = L (∑ j : Fin n, v j • Pi.single j 1) i := by
          rw [map_sum]
          simp [Finset.sum_apply, map_smul]
    _ = L v i := by rw [← hv]

/-- Coordinatewise form of `jacobianMatrix_mulVec`: if `HasFDerivAt (f t) L x`,
then `L v i = ∑ j, partialDeriv f t x i j * v j`. -/
theorem hasFDerivAt_apply_eq_sum_partialDeriv {n : ℕ} {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    {t : ℝ} {x : Fin n → ℝ} {L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)}
    (hf : HasFDerivAt (f t) L x) (v : Fin n → ℝ) (i : Fin n) :
    L v i = ∑ j : Fin n, partialDeriv f t x i j * v j := by
  have h := congrFun (jacobianMatrix_mulVec hf v) i
  simpa [Matrix.mulVec, dotProduct] using h.symm

/-- If `f t · i` has Fréchet derivative `ℓ` at `x`, then
`partialDeriv f t x i j = ℓ (Pi.single j 1)`. -/
theorem partialDeriv_eq_of_hasFDerivAt_coord {n : ℕ} {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    {t : ℝ} {x : Fin n → ℝ} {i : Fin n} {ℓ : (Fin n → ℝ) →L[ℝ] ℝ}
    (h : HasFDerivAt (fun y : Fin n → ℝ ↦ f t y i) ℓ x) (j : Fin n) :
    partialDeriv f t x i j = ℓ (Pi.single j 1) := by
  rw [partialDeriv_def, h.fderiv]

/-- Evaluating the spatial partial derivative via the one-variable derivative along the `j`-th
coordinate line `s ↦ x + s • Pi.single j 1`. -/
theorem partialDeriv_eq_deriv_line {n : ℕ} {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    {t : ℝ} {x : Fin n → ℝ} {i : Fin n}
    (hd : DifferentiableAt ℝ (fun y : Fin n → ℝ ↦ f t y i) x) (j : Fin n) :
    partialDeriv f t x i j =
      deriv (fun s : ℝ ↦ f t (x + s • Pi.single j 1) i) 0 := by
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • Pi.single j (1 : ℝ)) (Pi.single j 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j (1 : ℝ))).const_add x
  have hcomp : HasDerivAt (fun s : ℝ ↦ f t (x + s • Pi.single j 1) i)
      (fderiv ℝ (fun y : Fin n → ℝ ↦ f t y i) x (Pi.single j 1)) 0 := by
    have h0 : x + (0 : ℝ) • Pi.single j (1 : ℝ) = x := by simp
    have hfd : HasFDerivAt (fun y : Fin n → ℝ ↦ f t y i)
        (fderiv ℝ (fun y : Fin n → ℝ ↦ f t y i) x) (x + (0 : ℝ) • Pi.single j (1 : ℝ)) := by
      simpa [h0] using hd.hasFDerivAt
    exact hfd.comp_hasDerivAt 0 hline
  rw [partialDeriv_def, hcomp.deriv]

/-- Spatial partial derivative of a constant-in-space function is zero. -/
@[simp]
theorem partialDeriv_const {n : ℕ} (c : ℝ → Fin n → ℝ) (t : ℝ) (x : Fin n → ℝ) (i j : Fin n) :
    partialDeriv (fun s _ ↦ c s) t x i j = 0 := by
  simp [partialDeriv_def]

end PartialDeriv

section CyclicFeedbackDefs

/-- A $T$-periodic $C^1$ vector field `f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)` on an open nonempty
convex domain `Ω ⊆ ℝⁿ` is a cyclic feedback field with sign signature `δ : Fin n → ℝ` if:
- `0 < T` and `f (t + T) x = f t x` for all `t` and `x ∈ Ω`,
- `δ i ∈ {1, -1}` for all `i`,
- `f` is `C¹` on `ℝ × Ω`,
- `∂f_i/∂x_j = 0` whenever `j ∉ {i, cyclicPrev i, cyclicNext i}`,
- `δ i * ∂f_i/∂x_{cyclicPrev i} > 0` for all `i`,
- `δ (cyclicNext i) * ∂f_i/∂x_{cyclicNext i} ≥ 0` for all `i`. -/
def IsCyclicFeedbackField {n : ℕ} [NeZero n] (Ω : Set (Fin n → ℝ)) (T : ℝ)
    (δ : Fin n → ℝ) (f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
  0 < T ∧
  IsOpen Ω ∧ Convex ℝ Ω ∧ Ω.Nonempty ∧
  (∀ i : Fin n, δ i = 1 ∨ δ i = -1) ∧
  ContDiffOn ℝ 1 (Function.uncurry f) (Set.univ ×ˢ Ω) ∧
  (∀ t : ℝ, ∀ x ∈ Ω, f (t + T) x = f t x) ∧
  (∀ t : ℝ, ∀ x ∈ Ω, ∀ i j : Fin n,
    j ≠ i → j ≠ ODE.cyclicPrev i → j ≠ ODE.cyclicNext i →
      partialDeriv f t x i j = 0) ∧
  (∀ t : ℝ, ∀ x ∈ Ω, ∀ i : Fin n,
    0 < δ i * partialDeriv f t x i (ODE.cyclicPrev i)) ∧
  (∀ t : ℝ, ∀ x ∈ Ω, ∀ i : Fin n,
    0 ≤ δ (ODE.cyclicNext i) * partialDeriv f t x i (ODE.cyclicNext i))

/-- Defining equality for `IsCyclicFeedbackField`. -/
theorem isCyclicFeedbackField_def {n : ℕ} [NeZero n] (Ω : Set (Fin n → ℝ)) (T : ℝ)
    (δ : Fin n → ℝ) (f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) :
    IsCyclicFeedbackField Ω T δ f =
      (0 < T ∧
      IsOpen Ω ∧ Convex ℝ Ω ∧ Ω.Nonempty ∧
      (∀ i : Fin n, δ i = 1 ∨ δ i = -1) ∧
      ContDiffOn ℝ 1 (Function.uncurry f) (Set.univ ×ˢ Ω) ∧
      (∀ t : ℝ, ∀ x ∈ Ω, f (t + T) x = f t x) ∧
      (∀ t : ℝ, ∀ x ∈ Ω, ∀ i j : Fin n,
        j ≠ i → j ≠ ODE.cyclicPrev i → j ≠ ODE.cyclicNext i →
          partialDeriv f t x i j = 0) ∧
      (∀ t : ℝ, ∀ x ∈ Ω, ∀ i : Fin n,
        0 < δ i * partialDeriv f t x i (ODE.cyclicPrev i)) ∧
      (∀ t : ℝ, ∀ x ∈ Ω, ∀ i : Fin n,
        0 ≤ δ (ODE.cyclicNext i) * partialDeriv f t x i (ODE.cyclicNext i))) := (rfl)

@[simp, grind =]
theorem isCyclicFeedbackField_iff {n : ℕ} [NeZero n] {Ω : Set (Fin n → ℝ)} {T : ℝ}
    {δ : Fin n → ℝ} {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)} :
    IsCyclicFeedbackField Ω T δ f ↔
      (0 < T ∧
      IsOpen Ω ∧ Convex ℝ Ω ∧ Ω.Nonempty ∧
      (∀ i : Fin n, δ i = 1 ∨ δ i = -1) ∧
      ContDiffOn ℝ 1 (Function.uncurry f) (Set.univ ×ˢ Ω) ∧
      (∀ t : ℝ, ∀ x ∈ Ω, f (t + T) x = f t x) ∧
      (∀ t : ℝ, ∀ x ∈ Ω, ∀ i j : Fin n,
        j ≠ i → j ≠ ODE.cyclicPrev i → j ≠ ODE.cyclicNext i →
          partialDeriv f t x i j = 0) ∧
      (∀ t : ℝ, ∀ x ∈ Ω, ∀ i : Fin n,
        0 < δ i * partialDeriv f t x i (ODE.cyclicPrev i)) ∧
      (∀ t : ℝ, ∀ x ∈ Ω, ∀ i : Fin n,
        0 ≤ δ (ODE.cyclicNext i) * partialDeriv f t x i (ODE.cyclicNext i))) := Iff.rfl

/-- Canonical reduced sign signature `(Δ, 1, …, 1)` on `Fin n`. -/
def simpleSign {n : ℕ} (Δ : ℝ) (i : Fin n) : ℝ :=
  if i.val = 0 then Δ else 1

/-- Defining equality for `simpleSign`. -/
theorem simpleSign_def {n : ℕ} (Δ : ℝ) (i : Fin n) :
    simpleSign Δ i = if i.val = 0 then Δ else 1 := (rfl)

@[simp, grind =]
theorem simpleSign_zero {n : ℕ} [NeZero n] (Δ : ℝ) :
    simpleSign Δ (0 : Fin n) = Δ := by
  simp [simpleSign_def]

@[simp, grind =]
theorem simpleSign_of_ne_zero {n : ℕ} (Δ : ℝ) {i : Fin n} (hi : i.val ≠ 0) :
    simpleSign Δ i = 1 := by
  simp [simpleSign_def, hi]

@[simp]
theorem simpleSign_neg_one_eq_feedbackSign {n : ℕ} (i : Fin n) :
    simpleSign (-1) i = feedbackSign i := by
  rw [simpleSign_def, feedbackSign_def]

/-- A vector field `f` is a reduced (simple) cyclic feedback field with overall feedback sign
`Δ ∈ {1, -1}` if it satisfies `IsCyclicFeedbackField` for the canonical signature
`simpleSign Δ = (Δ, 1, …, 1)`. When `Δ = 1` the system has positive cyclic feedback; when
`Δ = -1` it has negative cyclic feedback (strongly `2`-cooperative). -/
def IsSimpleCyclicFeedbackField {n : ℕ} [NeZero n] (Ω : Set (Fin n → ℝ)) (T Δ : ℝ)
    (f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
  (Δ = 1 ∨ Δ = -1) ∧ IsCyclicFeedbackField Ω T (simpleSign Δ) f

/-- Defining equality for `IsSimpleCyclicFeedbackField`. -/
theorem isSimpleCyclicFeedbackField_def {n : ℕ} [NeZero n] (Ω : Set (Fin n → ℝ)) (T Δ : ℝ)
    (f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) :
    IsSimpleCyclicFeedbackField Ω T Δ f =
      ((Δ = 1 ∨ Δ = -1) ∧ IsCyclicFeedbackField Ω T (simpleSign Δ) f) := (rfl)

@[simp, grind =]
theorem isSimpleCyclicFeedbackField_iff {n : ℕ} [NeZero n] {Ω : Set (Fin n → ℝ)} {T Δ : ℝ}
    {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)} :
    IsSimpleCyclicFeedbackField Ω T Δ f ↔
      (Δ = 1 ∨ Δ = -1) ∧ IsCyclicFeedbackField Ω T (simpleSign Δ) f := Iff.rfl

/-- Spatial slice of a `C¹` function on `ℝ × Ω` is `C¹` on `Ω`, hence differentiable at every
`x ∈ Ω`. -/
theorem differentiableAt_of_contDiffOn_uncurry {n : ℕ} {Ω : Set (Fin n → ℝ)}
    {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)} (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ 1 (Function.uncurry f) (Set.univ ×ˢ Ω)) (t : ℝ) {x : Fin n → ℝ}
    (hx : x ∈ Ω) :
    DifferentiableAt ℝ (f t) x := by
  have hopen : IsOpen (Set.univ ×ˢ Ω) := (isOpen_univ : IsOpen (Set.univ : Set ℝ)).prod hΩ
  have hmem : (t, x) ∈ Set.univ ×ˢ Ω := ⟨Set.mem_univ t, hx⟩
  have hdiff_prod : DifferentiableAt ℝ (Function.uncurry f) (t, x) :=
    (hf.differentiableOn one_ne_zero).differentiableAt (hopen.mem_nhds hmem)
  have hpair : DifferentiableAt ℝ (fun y : Fin n → ℝ ↦ (t, y)) x :=
    (differentiableAt_const t).prodMk differentiableAt_id
  exact hdiff_prod.comp x hpair

end CyclicFeedbackDefs

section Witnesses

private def unitCyclicLinearField : ℝ → (Fin 4 → ℝ) → (Fin 4 → ℝ) :=
  fun _ x i ↦ simpleSign (-1) i * x (ODE.cyclicPrev i)

private lemma partialDeriv_unitCyclicLinearField (t : ℝ) (x : Fin 4 → ℝ) (i j : Fin 4) :
    partialDeriv unitCyclicLinearField t x i j =
      if j = ODE.cyclicPrev i then simpleSign (-1) i else 0 := by
  let p := ContinuousLinearMap.proj (R := ℝ) (ι := Fin 4) (φ := fun _ ↦ ℝ)
    (ODE.cyclicPrev i)
  have hfd : HasFDerivAt (fun y : Fin 4 → ℝ ↦ unitCyclicLinearField t y i)
      (simpleSign (-1) i • p) x :=
    p.hasFDerivAt.const_mul (simpleSign (-1) i)
  rw [partialDeriv_eq_of_hasFDerivAt_coord hfd j]
  by_cases hj : j = ODE.cyclicPrev i
  · subst hj; simp [p]
  · simp [p, hj]

/-- Positive witness on `Fin 4 → ℝ`: the linear negative cyclic shift field
`x ↦ (simpleSign (-1) i * x (cyclicPrev i))` satisfies `IsSimpleCyclicFeedbackField` and
`IsCyclicFeedbackField` on `Set.univ`. -/
theorem exists_isSimpleCyclicFeedbackField_linear_witness :
    ∃ f : ℝ → (Fin 4 → ℝ) → (Fin 4 → ℝ),
      IsSimpleCyclicFeedbackField (Set.univ : Set (Fin 4 → ℝ)) 1 (-1) f ∧
      IsCyclicFeedbackField (Set.univ : Set (Fin 4 → ℝ)) 1 (simpleSign (-1)) f := by
  refine ⟨unitCyclicLinearField, ?_, ?_⟩
  all_goals
    have hcyc : IsCyclicFeedbackField (Set.univ : Set (Fin 4 → ℝ)) 1 (simpleSign (-1))
        unitCyclicLinearField := by
      refine isCyclicFeedbackField_iff.mpr
        ⟨one_pos, isOpen_univ, convex_univ, Set.univ_nonempty, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i; fin_cases i <;> simp [simpleSign_def]
      · refine ContDiff.contDiffOn ?_
        rw [contDiff_pi]; intro i
        have hcoord : ContDiff ℝ 1 (fun p : ℝ × (Fin 4 → ℝ) ↦ p.2 (ODE.cyclicPrev i)) := by
          exact (contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) (ODE.cyclicPrev i)).comp contDiff_snd
        exact contDiff_const.mul hcoord
      · intro _ _ _; rfl
      · intro t x _ i j _ hprev _
        rw [partialDeriv_unitCyclicLinearField]; simp [hprev]
      · intro t x _ i
        rw [partialDeriv_unitCyclicLinearField]
        fin_cases i <;> simp [simpleSign_def]
      · intro t x _ i
        rw [partialDeriv_unitCyclicLinearField]
        have hne : ODE.cyclicNext i ≠ ODE.cyclicPrev i := cyclicNext_ne_cyclicPrev (by decide) i
        simp [hne]
    first | exact isSimpleCyclicFeedbackField_iff.mpr ⟨Or.inr rfl, hcyc⟩ | exact hcyc

/-- Negative witness on `Fin 4 → ℝ`: the zero vector field fails both
`IsCyclicFeedbackField` and `IsSimpleCyclicFeedbackField` on `Set.univ`. -/
theorem exists_not_isCyclicFeedbackField_linear_witness :
    ∃ f : ℝ → (Fin 4 → ℝ) → (Fin 4 → ℝ),
      (∀ δ : Fin 4 → ℝ, ¬ IsCyclicFeedbackField (Set.univ : Set (Fin 4 → ℝ)) 1 δ f) ∧
      (∀ Δ : ℝ, ¬ IsSimpleCyclicFeedbackField (Set.univ : Set (Fin 4 → ℝ)) 1 Δ f) := by
  refine ⟨fun _ _ _ ↦ 0, ?_, ?_⟩
  · intro δ h
    rcases isCyclicFeedbackField_iff.mp h with ⟨_, _, _, _, _, _, _, _, hprev, _⟩
    have h0 := hprev 0 0 (Set.mem_univ _) 0
    simp at h0
  · intro Δ h
    rcases isCyclicFeedbackField_iff.mp (isSimpleCyclicFeedbackField_iff.mp h).2 with
      ⟨_, _, _, _, _, _, _, _, hprev, _⟩
    have h0 := hprev 0 0 (Set.mem_univ _) 0
    simp at h0

end Witnesses

end Papers.arxiv_2401_08137
