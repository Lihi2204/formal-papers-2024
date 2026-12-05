module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abraham Bobadilla Osses, Mauricio Godoy
   Molina, "Left-invariant distributions and metric Hamiltonians on ${\rm SL}(n,{\mathbb R})$
   induced by its Killing form", arXiv:2410.15478, https://arxiv.org/abs/2410.15478. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_15478.Distribution

/-!
# Metric Quadratic Hamiltonians and Coordinate Carriers on `SL(n, ℝ)`

Shared definitions and basic evaluation lemmas for Section 4 of Bobadilla
Osses and Godoy Molina, *Left-invariant distributions and metric Hamiltonians on
$\mathrm{SL}(n, \mathbb{R})$ induced by its Killing form* (`arXiv:2410.15478v1`), under standard
Lean axioms:

* `frameMetricHamiltonian`: general metric quadratic Hamiltonian on `CotangentBundle` associated
  to a local/global frame and inverse metric matrix (`\eqref{eq:Hamnonorth}`).
* `slVecFieldX`, `slVecFieldY`, `slVecFieldZ`: left-invariant generating vector fields on
  `SL(n, ℝ)` associated to `vecX`, `vecY`, `vecZ`.
* `matPlus`, `matMinus`, `matZCol`: explicit matrix-column descriptions `\eqref{eq:XY}` and
  `\eqref{eq:Z}`.
* `slMetricHamiltonian`, `slMetricHamiltonianZ`: intrinsic metric quadratic Hamiltonians
  `\eqref{eq:Ham}` and `\mathscr{H}_{\mathcal{I}}^Z` on `T^* SL(n, ℝ)`.
* `matrixDualCLM`, `slCotangentRestrict`: Euclidean matrix covector pairing and restriction from
  ambient matrix covectors to `T^* SL(n, ℝ)`.
* `coordHamiltonian`, `coordHamiltonianZ`: coordinate metric quadratic Hamiltonians
  `\eqref{eq:Hamcoord}` and `\mathscr{H}_{\mathcal{I}}^Z` on `Matrix (Fin n) (Fin n) ℝ`.
* `partialMatA`, `partialMatLambda`, `coordHamiltonianSystem`: genuine Fréchet partial derivatives
  with respect to matrix and covector coordinates, and the canonical ODE system `\eqref{eq:Hamsys}`.

## Main declarations

* `Papers.arxiv_2410_15478.frameMetricHamiltonian`
* `Papers.arxiv_2410_15478.slVecFieldX`, `slVecFieldY`, `slVecFieldZ`
* `Papers.arxiv_2410_15478.matPlus`, `matMinus`, `matZCol`
* `Papers.arxiv_2410_15478.slMetricHamiltonian`, `slMetricHamiltonianZ`
* `Papers.arxiv_2410_15478.matrixDualCLM`, `slCotangentRestrict`
* `Papers.arxiv_2410_15478.coordHamiltonian`, `coordHamiltonianZ`
* `Papers.arxiv_2410_15478.partialMatA`, `partialMatLambda`, `coordHamiltonianSystem`

## Source correspondence

* `main.tex` (`arXiv:2410.15478v1`), Subsection `\label{ssec:bg}`
  (line 127) and Section `\label{sec:ham}` (lines 373–479).

## Formalization Notes

* Line 404 of `main.tex` defines `A_l = A (E_{l,l} - E_{n-1,n-1})`, which equals `-A Z_l` since
  `Z_l = e_l - e_{n-1} = E_{n-1,n-1} - E_{l,l}` in Corollary 3.2 (line 223); because the
  Hamiltonian is quadratic in `P_{Z_k} P_{Z_l}`, the two minus signs cancel in
  `\eqref{eq:Hamcoord}`.
-/

public section

namespace Papers.arxiv_2410_15478

open LieAlgebra.SpecialLinear Matrix Matrix.SpecialLinearGroup Manifold TauCeti
open scoped ContDiff Manifold Matrix.Norms.Operator

attribute [local instance] Matrix.linftyOpTopologicalSpace
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-! ## 1. General frame metric Hamiltonian and left-invariant vector fields -/

/-- General **metric quadratic Hamiltonian** on `T^* M` associated to a family of vector fields
`V : ι → (x : M) → T_x M` and inverse Gram matrix `gInv : M → Matrix ι ι ℝ`:
`H(q; λ) = (1 / 2) ∑_{i, j} g^{ij}(q) P_{V_i}(q; λ) P_{V_j}(q; λ)`. -/
noncomputable def frameMetricHamiltonian {E H M ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [Fintype ι]
    (V : ι → (x : M) → TangentSpace I x) (gInv : M → Matrix ι ι ℝ)
    (z : CotangentBundle I M) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, gInv z.proj i j * momentumFun (V i) z * momentumFun (V j) z

theorem frameMetricHamiltonian_def {E H M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [Fintype ι] (V : ι → (x : M) → TangentSpace I x) (gInv : M → Matrix ι ι ℝ) :
    frameMetricHamiltonian V gInv = fun z : CotangentBundle I M ↦
      (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι,
        gInv z.proj i j * momentumFun (V i) z * momentumFun (V j) z := by
  rfl

@[simp, grind =]
theorem frameMetricHamiltonian_apply {E H M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [Fintype ι] (V : ι → (x : M) → TangentSpace I x) (gInv : M → Matrix ι ι ℝ)
    (z : CotangentBundle I M) :
    frameMetricHamiltonian V gInv z =
      (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι,
        gInv z.proj i j * momentumFun (V i) z * momentumFun (V j) z := by
  rfl

/-- Left-invariant vector field `𝒳_r` on `SL(n, ℝ)` generated by `vecX r`. -/
noncomputable def slVecFieldX (n : ℕ) (r : Fin (n * (n - 1) / 2))
    (x : SpecialLinearGroup (Fin n) ℝ) : TangentSpace 𝓘(ℝ, Model (Fin n) ℝ) x :=
  mulInvariantVectorField ((groupLieAlgebraEquivSl n).symm (vecX r)) x

theorem slVecFieldX_def (n : ℕ) (r : Fin (n * (n - 1) / 2)) :
    slVecFieldX n r =
      mulInvariantVectorField ((groupLieAlgebraEquivSl n).symm (vecX r)) := by rfl

@[simp, grind =]
theorem slVecFieldX_apply (n : ℕ) (r : Fin (n * (n - 1) / 2))
    (x : SpecialLinearGroup (Fin n) ℝ) :
    slVecFieldX n r x =
      mulInvariantVectorField ((groupLieAlgebraEquivSl n).symm (vecX r)) x := by rfl

/-- Left-invariant vector field `𝒴_r` on `SL(n, ℝ)` generated by `vecY r`. -/
noncomputable def slVecFieldY (n : ℕ) (r : Fin (n * (n - 1) / 2))
    (x : SpecialLinearGroup (Fin n) ℝ) : TangentSpace 𝓘(ℝ, Model (Fin n) ℝ) x :=
  mulInvariantVectorField ((groupLieAlgebraEquivSl n).symm (vecY r)) x

theorem slVecFieldY_def (n : ℕ) (r : Fin (n * (n - 1) / 2)) :
    slVecFieldY n r =
      mulInvariantVectorField ((groupLieAlgebraEquivSl n).symm (vecY r)) := by rfl

@[simp, grind =]
theorem slVecFieldY_apply (n : ℕ) (r : Fin (n * (n - 1) / 2))
    (x : SpecialLinearGroup (Fin n) ℝ) :
    slVecFieldY n r x =
      mulInvariantVectorField ((groupLieAlgebraEquivSl n).symm (vecY r)) x := by rfl

/-- Left-invariant vector field `𝒵_l` on `SL(n, ℝ)` generated by `vecZ hn l`. -/
noncomputable def slVecFieldZ (n : ℕ) (hn : 2 ≤ n) (l : Fin (n - 2))
    (x : SpecialLinearGroup (Fin n) ℝ) : TangentSpace 𝓘(ℝ, Model (Fin n) ℝ) x :=
  mulInvariantVectorField ((groupLieAlgebraEquivSl n).symm (vecZ hn l)) x

theorem slVecFieldZ_def (n : ℕ) (hn : 2 ≤ n) (l : Fin (n - 2)) :
    slVecFieldZ n hn l =
      mulInvariantVectorField ((groupLieAlgebraEquivSl n).symm (vecZ hn l)) := by rfl

@[simp, grind =]
theorem slVecFieldZ_apply (n : ℕ) (hn : 2 ≤ n) (l : Fin (n - 2))
    (x : SpecialLinearGroup (Fin n) ℝ) :
    slVecFieldZ n hn l x =
      mulInvariantVectorField ((groupLieAlgebraEquivSl n).symm (vecZ hn l)) x := by rfl

/-- Explicit column-swapped matrix `A^+_{p,q} = A * (E_{p,q} + E_{q,p})`. -/
def matPlus {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (p q : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  A * (Matrix.single p q 1 + Matrix.single q p 1)

theorem matPlus_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (p q : Fin n) :
    matPlus A p q = A * (Matrix.single p q 1 + Matrix.single q p 1) := by rfl

/-- Explicit signed column-swapped matrix `A^-_{p,q} = A * (E_{p,q} - E_{q,p})`. -/
def matMinus {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (p q : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  A * (Matrix.single p q 1 - Matrix.single q p 1)

theorem matMinus_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (p q : Fin n) :
    matMinus A p q = A * (Matrix.single p q 1 - Matrix.single q p 1) := by rfl

/-- Explicit two-column matrix `A_l = A * (E_{l,l} - E_{n-2,n-2})` (0-indexed `Fin n`). -/
def matZCol {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (l : Fin (n - 2)) :
    Matrix (Fin n) (Fin n) ℝ :=
  A * (Matrix.single ⟨l.1, by have := l.2; omega⟩ ⟨l.1, by have := l.2; omega⟩ 1 -
    Matrix.single ⟨n - 2, by have := l.2; omega⟩ ⟨n - 2, by have := l.2; omega⟩ 1)

theorem matZCol_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (l : Fin (n - 2)) :
    matZCol A l =
      A * (Matrix.single ⟨l.1, by have := l.2; omega⟩ ⟨l.1, by have := l.2; omega⟩ 1 -
        Matrix.single ⟨n - 2, by have := l.2; omega⟩ ⟨n - 2, by have := l.2; omega⟩ 1) := by
  rfl

/-! ## 2. Intrinsic metric quadratic Hamiltonians on `T^* SL(n, ℝ)` -/

/-- Inverse-matrix entry `p^{k, l}` of `P_{#I}⁻¹` indexed directly by `k, l : α`:
`m / (m + 1)` on the diagonal and `-1 / (m + 1)` off the diagonal. -/
noncomputable def pInvWeight {α : Type*} [DecidableEq α] (m : ℕ) (k l : α) : ℝ :=
  if k = l then (m : ℝ) / ((m : ℝ) + 1) else -1 / ((m : ℝ) + 1)

theorem pInvWeight_def {α : Type*} [DecidableEq α] (m : ℕ) (k l : α) :
    pInvWeight m k l = if k = l then (m : ℝ) / ((m : ℝ) + 1) else -1 / ((m : ℝ) + 1) := by rfl

@[simp, grind =]
theorem pInvWeight_apply {α : Type*} [DecidableEq α] (m : ℕ) (k l : α) :
    pInvWeight m k l = if k = l then (m : ℝ) / ((m : ℝ) + 1) else -1 / ((m : ℝ) + 1) := by rfl

/-- Intrinsic metric quadratic Hamiltonian `ℋ_I : T^* SL(n, ℝ) → ℝ` induced by `slAmbientMetric`
on `slDistribution n hn I`. -/
noncomputable def slMetricHamiltonian (n : ℕ) (hn : 2 ≤ n) (I : Finset (Fin (n - 2)))
    (z : CotangentBundle 𝓘(ℝ, Model (Fin n) ℝ) (SpecialLinearGroup (Fin n) ℝ)) : ℝ :=
  (1 / 4 : ℝ) * (∑ r : Fin (n * (n - 1) / 2),
      (momentumFun (slVecFieldX n r) z ^ 2 - momentumFun (slVecFieldY n r) z ^ 2)) +
    (1 / 2 : ℝ) * ∑ k ∈ I, ∑ l ∈ I,
      pInvWeight I.card k l * momentumFun (slVecFieldZ n hn k) z *
        momentumFun (slVecFieldZ n hn l) z

theorem slMetricHamiltonian_def (n : ℕ) (hn : 2 ≤ n) (I : Finset (Fin (n - 2))) :
    slMetricHamiltonian n hn I = fun z ↦
      (1 / 4 : ℝ) * (∑ r : Fin (n * (n - 1) / 2),
          (momentumFun (slVecFieldX n r) z ^ 2 - momentumFun (slVecFieldY n r) z ^ 2)) +
        (1 / 2 : ℝ) * ∑ k ∈ I, ∑ l ∈ I,
          pInvWeight I.card k l * momentumFun (slVecFieldZ n hn k) z *
            momentumFun (slVecFieldZ n hn l) z := by
  rfl

@[simp, grind =]
theorem slMetricHamiltonian_apply (n : ℕ) (hn : 2 ≤ n) (I : Finset (Fin (n - 2)))
    (z : CotangentBundle 𝓘(ℝ, Model (Fin n) ℝ) (SpecialLinearGroup (Fin n) ℝ)) :
    slMetricHamiltonian n hn I z =
      (1 / 4 : ℝ) * (∑ r : Fin (n * (n - 1) / 2),
          (momentumFun (slVecFieldX n r) z ^ 2 - momentumFun (slVecFieldY n r) z ^ 2)) +
        (1 / 2 : ℝ) * ∑ k ∈ I, ∑ l ∈ I,
          pInvWeight I.card k l * momentumFun (slVecFieldZ n hn k) z *
            momentumFun (slVecFieldZ n hn l) z := by
  rfl

/-- Intrinsic `Z`-sector quadratic Hamiltonian `ℋ_I^Z = ℋ_I - ℋ_∅` on `T^* SL(n, ℝ)`. -/
noncomputable def slMetricHamiltonianZ (n : ℕ) (hn : 2 ≤ n) (I : Finset (Fin (n - 2)))
    (z : CotangentBundle 𝓘(ℝ, Model (Fin n) ℝ) (SpecialLinearGroup (Fin n) ℝ)) : ℝ :=
  slMetricHamiltonian n hn I z - slMetricHamiltonian n hn ∅ z

theorem slMetricHamiltonianZ_def (n : ℕ) (hn : 2 ≤ n) (I : Finset (Fin (n - 2))) :
    slMetricHamiltonianZ n hn I =
      fun z ↦ slMetricHamiltonian n hn I z - slMetricHamiltonian n hn ∅ z := by rfl

@[simp, grind =]
theorem slMetricHamiltonianZ_apply (n : ℕ) (hn : 2 ≤ n) (I : Finset (Fin (n - 2)))
    (z : CotangentBundle 𝓘(ℝ, Model (Fin n) ℝ) (SpecialLinearGroup (Fin n) ℝ)) :
    slMetricHamiltonianZ n hn I z =
      slMetricHamiltonian n hn I z - slMetricHamiltonian n hn ∅ z := by rfl

/-! ## 3. Euclidean matrix covectors and coordinate Hamiltonians -/

/-- Continuous linear functional `V ↦ ∑ i, ∑ j, Λ i j * V i j` on `Matrix (Fin n) (Fin n) ℝ`
determined by an ambient covector matrix `Λ = (λ_{i,j})`. -/
noncomputable def matrixDualCLM (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] (Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Λ ↦ LinearMap.toContinuousLinearMap
        { toFun := fun V ↦ ∑ i : Fin n, ∑ j : Fin n, Λ i j * V i j
          map_add' := fun U V ↦ by simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun c V ↦ by
            simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring }
      map_add' := fun Λ₁ Λ₂ ↦ by
        ext V; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c Λ ↦ by
        ext V
        simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, smul_apply,
          LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring }

@[simp, grind =]
theorem matrixDualCLM_apply (n : ℕ) (Λ V : Matrix (Fin n) (Fin n) ℝ) :
    matrixDualCLM n Λ V = ∑ i : Fin n, ∑ j : Fin n, Λ i j * V i j := by rfl

/-- Pullback of an ambient covector matrix `Λ : Matrix (Fin n) (Fin n) ℝ` at `A : SL(n, ℝ)` along
the differential of the matrix inclusion `SL(n, ℝ) ↪ Matrix (Fin n) (Fin n) ℝ` to an element of
`CotangentBundle 𝓘(ℝ, Model (Fin n) ℝ) (SpecialLinearGroup (Fin n) ℝ)`. -/
noncomputable def slCotangentRestrict (n : ℕ) (A : SpecialLinearGroup (Fin n) ℝ)
    (Λ : Matrix (Fin n) (Fin n) ℝ) :
    CotangentBundle 𝓘(ℝ, Model (Fin n) ℝ) (SpecialLinearGroup (Fin n) ℝ) :=
  Bundle.TotalSpace.mk' (Model (Fin n) ℝ →L[ℝ] ℝ) A
    ((matrixDualCLM n Λ).comp
      (mfderiv 𝓘(ℝ, Model (Fin n) ℝ) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ)
        (fun B : SpecialLinearGroup (Fin n) ℝ ↦ (B : Matrix (Fin n) (Fin n) ℝ)) A))

theorem slCotangentRestrict_def (n : ℕ) (A : SpecialLinearGroup (Fin n) ℝ)
    (Λ : Matrix (Fin n) (Fin n) ℝ) :
    slCotangentRestrict n A Λ =
      Bundle.TotalSpace.mk' (Model (Fin n) ℝ →L[ℝ] ℝ) A
        ((matrixDualCLM n Λ).comp
          (mfderiv 𝓘(ℝ, Model (Fin n) ℝ) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ)
            (fun B : SpecialLinearGroup (Fin n) ℝ ↦ (B : Matrix (Fin n) (Fin n) ℝ)) A)) := by
  rfl

@[simp]
theorem slCotangentRestrict_proj (n : ℕ) (A : SpecialLinearGroup (Fin n) ℝ)
    (Λ : Matrix (Fin n) (Fin n) ℝ) :
    (slCotangentRestrict n A Λ).proj = A := by rfl

@[simp]
theorem slCotangentRestrict_snd_apply (n : ℕ) (A : SpecialLinearGroup (Fin n) ℝ)
    (Λ : Matrix (Fin n) (Fin n) ℝ) (v : TangentSpace 𝓘(ℝ, Model (Fin n) ℝ) A) :
    (slCotangentRestrict n A Λ).2 v =
      matrixDualCLM n Λ
        (mfderiv 𝓘(ℝ, Model (Fin n) ℝ) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ)
          (fun B : SpecialLinearGroup (Fin n) ℝ ↦ (B : Matrix (Fin n) (Fin n) ℝ)) A v) := by
  rfl

/-- Explicit Euclidean coordinate metric quadratic Hamiltonian `ℋ_I(a; λ)` on
`Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ`. -/
noncomputable def coordHamiltonian (n : ℕ) (I : Finset (Fin (n - 2)))
    (a Λ : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∑ p : Fin n, ∑ q ∈ Finset.univ.erase p,
      ∑ i : Fin n, ∑ j : Fin n, a i p * a j q * Λ j p * Λ i q) +
    (1 / 2 : ℝ) * ∑ k ∈ I, ∑ l ∈ I, ∑ i : Fin n, ∑ j : Fin n,
      pInvWeight I.card k l *
        (a i ⟨k.1, by have := k.2; omega⟩ * Λ i ⟨k.1, by have := k.2; omega⟩ -
          a i ⟨n - 2, by have := k.2; omega⟩ * Λ i ⟨n - 2, by have := k.2; omega⟩) *
        (a j ⟨l.1, by have := l.2; omega⟩ * Λ j ⟨l.1, by have := l.2; omega⟩ -
          a j ⟨n - 2, by have := l.2; omega⟩ * Λ j ⟨n - 2, by have := l.2; omega⟩)

theorem coordHamiltonian_def (n : ℕ) (I : Finset (Fin (n - 2))) :
    coordHamiltonian n I = fun a Λ ↦
      (1 / 2 : ℝ) * (∑ p : Fin n, ∑ q ∈ Finset.univ.erase p,
          ∑ i : Fin n, ∑ j : Fin n, a i p * a j q * Λ j p * Λ i q) +
        (1 / 2 : ℝ) * ∑ k ∈ I, ∑ l ∈ I, ∑ i : Fin n, ∑ j : Fin n,
          pInvWeight I.card k l *
            (a i ⟨k.1, by have := k.2; omega⟩ * Λ i ⟨k.1, by have := k.2; omega⟩ -
              a i ⟨n - 2, by have := k.2; omega⟩ * Λ i ⟨n - 2, by have := k.2; omega⟩) *
            (a j ⟨l.1, by have := l.2; omega⟩ * Λ j ⟨l.1, by have := l.2; omega⟩ -
              a j ⟨n - 2, by have := l.2; omega⟩ * Λ j ⟨n - 2, by have := l.2; omega⟩) := by
  rfl

@[simp, grind =]
theorem coordHamiltonian_apply (n : ℕ) (I : Finset (Fin (n - 2)))
    (a Λ : Matrix (Fin n) (Fin n) ℝ) :
    coordHamiltonian n I a Λ =
      (1 / 2 : ℝ) * (∑ p : Fin n, ∑ q ∈ Finset.univ.erase p,
          ∑ i : Fin n, ∑ j : Fin n, a i p * a j q * Λ j p * Λ i q) +
        (1 / 2 : ℝ) * ∑ k ∈ I, ∑ l ∈ I, ∑ i : Fin n, ∑ j : Fin n,
          pInvWeight I.card k l *
            (a i ⟨k.1, by have := k.2; omega⟩ * Λ i ⟨k.1, by have := k.2; omega⟩ -
              a i ⟨n - 2, by have := k.2; omega⟩ * Λ i ⟨n - 2, by have := k.2; omega⟩) *
            (a j ⟨l.1, by have := l.2; omega⟩ * Λ j ⟨l.1, by have := l.2; omega⟩ -
              a j ⟨n - 2, by have := l.2; omega⟩ * Λ j ⟨n - 2, by have := l.2; omega⟩) := by
  rfl

/-- Coordinate `Z`-sector quadratic Hamiltonian `ℋ_I^Z(a; λ) = ℋ_I(a; λ) - ℋ_∅(a; λ)`. -/
noncomputable def coordHamiltonianZ (n : ℕ) (I : Finset (Fin (n - 2)))
    (a Λ : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  coordHamiltonian n I a Λ - coordHamiltonian n ∅ a Λ

theorem coordHamiltonianZ_def (n : ℕ) (I : Finset (Fin (n - 2))) :
    coordHamiltonianZ n I = fun a Λ ↦ coordHamiltonian n I a Λ - coordHamiltonian n ∅ a Λ := by
  rfl

@[simp, grind =]
theorem coordHamiltonianZ_apply (n : ℕ) (I : Finset (Fin (n - 2)))
    (a Λ : Matrix (Fin n) (Fin n) ℝ) :
    coordHamiltonianZ n I a Λ = coordHamiltonian n I a Λ - coordHamiltonian n ∅ a Λ := by
  rfl

/-- Partial Fréchet derivative `∂F / ∂a_{s, t}` at `(a, Λ)` along `E_{s, t}`. -/
noncomputable def partialMatA {n : ℕ}
    (F : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → ℝ)
    (a Λ : Matrix (Fin n) (Fin n) ℝ) (s t : Fin n) : ℝ :=
  fderiv ℝ (fun a' ↦ F a' Λ) a (Matrix.single s t 1)

theorem partialMatA_def {n : ℕ}
    (F : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → ℝ)
    (a Λ : Matrix (Fin n) (Fin n) ℝ) (s t : Fin n) :
    partialMatA F a Λ s t = fderiv ℝ (fun a' ↦ F a' Λ) a (Matrix.single s t 1) := by rfl

/-- Partial Fréchet derivative `∂F / ∂λ_{s, t}` at `(a, Λ)` along `E_{s, t}`. -/
noncomputable def partialMatLambda {n : ℕ}
    (F : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → ℝ)
    (a Λ : Matrix (Fin n) (Fin n) ℝ) (s t : Fin n) : ℝ :=
  fderiv ℝ (fun Λ' ↦ F a Λ') Λ (Matrix.single s t 1)

theorem partialMatLambda_def {n : ℕ}
    (F : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → ℝ)
    (a Λ : Matrix (Fin n) (Fin n) ℝ) (s t : Fin n) :
    partialMatLambda F a Λ s t = fderiv ℝ (fun Λ' ↦ F a Λ') Λ (Matrix.single s t 1) := by rfl

/-- The coordinate Hamiltonian ODE system `\eqref{eq:Hamsys}` for `coordHamiltonian n I` with
initial condition `(a₀, Λ₀)` at `t = 0`. -/
def coordHamiltonianSystem (n : ℕ) (I : Finset (Fin (n - 2)))
    (a Λ : ℝ → Matrix (Fin n) (Fin n) ℝ) (a₀ Λ₀ : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ t : ℝ, ∀ i j : Fin n,
      HasDerivAt (fun s ↦ a s i j) (partialMatLambda (coordHamiltonian n I) (a t) (Λ t) i j) t) ∧
    (∀ t : ℝ, ∀ i j : Fin n,
      HasDerivAt (fun s ↦ Λ s i j) (-partialMatA (coordHamiltonian n I) (a t) (Λ t) i j) t) ∧
    a 0 = a₀ ∧ Λ 0 = Λ₀

theorem coordHamiltonianSystem_iff (n : ℕ) (I : Finset (Fin (n - 2)))
    (a Λ : ℝ → Matrix (Fin n) (Fin n) ℝ) (a₀ Λ₀ : Matrix (Fin n) (Fin n) ℝ) :
    coordHamiltonianSystem n I a Λ a₀ Λ₀ ↔
      (∀ t : ℝ, ∀ i j : Fin n,
        HasDerivAt (fun s ↦ a s i j)
          (partialMatLambda (coordHamiltonian n I) (a t) (Λ t) i j) t) ∧
      (∀ t : ℝ, ∀ i j : Fin n,
        HasDerivAt (fun s ↦ Λ s i j)
          (-partialMatA (coordHamiltonian n I) (a t) (Λ t) i j) t) ∧
      a 0 = a₀ ∧ Λ 0 = Λ₀ := by
  rfl

end Papers.arxiv_2410_15478
