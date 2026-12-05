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

public import Papers.arxiv_2410_15478.HamiltonianDefs
public import TauCeti.Analysis.Calculus.FDeriv.Prod
public import TauCeti.Geometry.Symplectic.Cotangent.StrongDual
public import TauCeti.Geometry.Symplectic.Hamiltonian.Basic

/-!
# Commuting Quadratic Metric Hamiltonians on `SL(n, ℝ)`

Formalization of Subsection 4.2 (`Commuting Hamiltonians`, lines 466–557, Theorem 4.3
`\eqref{eq:Hamcomm}`) of Abraham Bobadilla Osses and Mauricio Godoy Molina, *Left-invariant
distributions and metric Hamiltonians on $\mathrm{SL}(n, \mathbb{R})$ induced by its Killing form*
(`arXiv:2410.15478v1`), under standard Lean axioms:

1. **Smoothness and decomposition of `coordHamiltonian` and `coordHamiltonianZ`**:
   `C^∞` regularity (`ContDiff ℝ ∞`), Fréchet differentiability, explicit `Z`-sector sum formula
   `coordHamiltonianZ_eq_sum`, and additivity of `partialMatA` / `partialMatLambda`.
2. **Explicit partial derivative formulas (`\eqref{eq:DHemptyDa}`–`\eqref{eq:DHZDalpha}`)**:
   repaired partial derivatives `partialMatA_coordHamiltonian_empty` and
   `partialMatLambda_coordHamiltonian_empty` of `ℋ_∅`, explicit `n = 2` counterexamples
   `partialMatA_coordHamiltonian_empty_two_ne_literal` and
   `partialMatLambda_coordHamiltonian_empty_two_ne_literal` to the literal uncollapsed outer
   double sums in lines 486 and 489, common factors `factorFt` and `factorF` (lines 518 and 522),
   and piecewise partial derivatives `partialMatA_coordHamiltonianZ` and
   `partialMatLambda_coordHamiltonianZ` of `ℋ_I^Z`.
3. **Poisson commutativity (`\eqref{eq:Hamcomm}`, Theorem 4.3)**:
   vanishing of the `⋆` and `⋄` sector sums via `s ↔ i` index exchange, coordinate Poisson
   commutativity `{ℋ_∅, ℋ_I^Z} = 0` (`coordPoissonBracket_coordHamiltonian_empty_coordHamiltonianZ`)
   and `{ℋ_∅, ℋ_I} = 0`, continuous linear equivalence `matrixDualEquiv`, Hamiltonian vector field
   and Poisson bracket formulas for `strongDualCotangentSymplecticForm`, and symplectic Poisson
   commutativity on `Matrix (Fin n) (Fin n) ℝ × StrongDual ℝ (Matrix (Fin n) (Fin n) ℝ)`.

## Main declarations

* `Papers.arxiv_2410_15478.contDiff_coordHamiltonian`, `contDiff_coordHamiltonianZ`,
  `coordHamiltonianZ_eq_sum`
* `Papers.arxiv_2410_15478.partialMatA_coordHamiltonian_empty`,
  `partialMatLambda_coordHamiltonian_empty`, `partialMatA_coordHamiltonian_empty_two_ne_literal`,
  `partialMatLambda_coordHamiltonian_empty_two_ne_literal`
* `Papers.arxiv_2410_15478.factorFt`, `factorF`, `partialMatA_coordHamiltonianZ`,
  `partialMatLambda_coordHamiltonianZ`
* `Papers.arxiv_2410_15478.coordPoissonBracket`,
  `coordPoissonBracket_coordHamiltonian_empty_coordHamiltonianZ`,
  `coordPoissonBracket_coordHamiltonian_empty_coordHamiltonian`
* `Papers.arxiv_2410_15478.matrixDualEquiv`, `hamiltonianVectorField_strongDualCotangent_matrix`,
  `poissonBracket_strongDualCotangent_eq_coordPoissonBracket`

## Source correspondence

* `main.tex` (`arXiv:2410.15478v1`), Subsection 4.2
  (`Commuting Hamiltonians`, lines 466–557): `coordHamiltonianZ_eq_sum`,
  `partialMatA_coordHamiltonian_empty`, `partialMatLambda_coordHamiltonian_empty`,
  `partialMatA_coordHamiltonianZ`, `partialMatLambda_coordHamiltonianZ`, `factorFt`, `factorF`,
  `star_sum_coordHamiltonian_eq_zero`, `diamond_sum_coordHamiltonian_eq_zero`,
  `coordPoissonBracket_coordHamiltonian_empty_coordHamiltonianZ`,
  `poissonBracket_strongDualCotangent_coordHamiltonian_empty_coordHamiltonianZ`.

## Formalization Notes

* In `main.tex` lines 486 (`\eqref{eq:DHemptyDa}`) and 489 (`\eqref{eq:DHemptyDalpha}`), the
  displayed partial derivatives of `ℋ_∅` retain the outer double sum `∑_{p ≠ q}` after setting
  `p = t` or `q = t` via Kronecker deltas (`partialMatA_coordHamiltonian_empty_two_ne_literal`,
  `partialMatLambda_coordHamiltonian_empty_two_ne_literal`). Collapsing the delta-pinned index
  yields the single sum over `q ≠ t` (`partialMatA_coordHamiltonian_empty`,
  `partialMatLambda_coordHamiltonian_empty`), under which the `s ↔ i` cancellation holds.
-/

public section

namespace Papers.arxiv_2410_15478

open Matrix TauCeti
open scoped ContDiff Matrix.Norms.Operator

attribute [local instance] Matrix.linftyOpTopologicalSpace

/-! ## 1. Matrix entry CLMs, smoothness, and `Z`-sector decomposition -/

private noncomputable def matrixEntryCLM (n : ℕ) (i j : Fin n) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
  (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap
@[simp]
private theorem matrixEntryCLM_apply (n : ℕ) (i j : Fin n) (M : Matrix (Fin n) (Fin n) ℝ) :
    matrixEntryCLM n i j M = M i j := by rfl
private theorem hasFDerivAt_matrixEntry (n : ℕ) (i j : Fin n) (M : Matrix (Fin n) (Fin n) ℝ) :
    HasFDerivAt (fun M' : Matrix (Fin n) (Fin n) ℝ ↦ M' i j) (matrixEntryCLM n i j) M :=
  (matrixEntryCLM n i j).hasFDerivAt
private theorem contDiff_matrixEntry_fst (n : ℕ) (i j : Fin n) :
    ContDiff ℝ ∞ (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦ p.1 i j) :=
  (matrixEntryCLM n i j).contDiff.comp contDiff_fst
private theorem contDiff_matrixEntry_snd (n : ℕ) (i j : Fin n) :
    ContDiff ℝ ∞ (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦ p.2 i j) :=
  (matrixEntryCLM n i j).contDiff.comp contDiff_snd

private theorem matrix_eq_sum_single {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    M = ∑ i : Fin n, ∑ j : Fin n, M i j • Matrix.single i j (1 : ℝ) := by
  ext i j; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro l _ hlj; have h0 : Matrix.single i l (1 : ℝ) i j = 0 := by simp [hlj]
      rw [h0, mul_zero]
    · simp
  · intro k _ hki; refine Finset.sum_eq_zero fun l _ ↦ ?_
    have h0 : Matrix.single k l (1 : ℝ) i j = 0 := by simp [hki]
    rw [h0, mul_zero]
  · simp

private theorem sum_univ_erase_comm {α M : Type*} [Fintype α] [DecidableEq α] [AddCommMonoid M]
    (f : α → α → M) :
    (∑ p : α, ∑ q ∈ Finset.univ.erase p, f p q) = ∑ q : α, ∑ p ∈ Finset.univ.erase q, f p q := by
  have h1 : ∀ p : α, (∑ q ∈ Finset.univ.erase p, f p q) =
      ∑ q : α, if q ≠ p then f p q else 0 := fun p ↦ by
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (Finset.ext fun q ↦ ⟨fun h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ q,
      (Finset.mem_erase.mp h).1⟩, fun h ↦ Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp h).2,
      Finset.mem_univ q⟩⟩) fun _ _ ↦ rfl
  have h2 : ∀ q : α, (∑ p ∈ Finset.univ.erase q, f p q) =
      ∑ p : α, if q ≠ p then f p q else 0 := fun q ↦ by
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (Finset.ext fun p ↦ ⟨fun h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ p,
      (Finset.mem_erase.mp h).1.symm⟩, fun h ↦ Finset.mem_erase.mpr
      ⟨(Finset.mem_filter.mp h).2.symm, Finset.mem_univ p⟩⟩) fun _ _ ↦ rfl
  simp_rw [h1, h2]; exact Finset.sum_comm

private theorem pInvWeight_comm {α : Type*} [DecidableEq α] (m : ℕ) (k l : α) :
    pInvWeight m k l = pInvWeight m l k := by
  rw [pInvWeight_apply, pInvWeight_apply]; by_cases h : k = l
  · subst h; rfl
  · rw [ite_eq_right_iff.mpr fun hkl ↦ False.elim (h hkl),
      ite_eq_right_iff.mpr fun hlk ↦ False.elim (h hlk.symm)]

/-- Explicit `Z`-sector sum formula for `coordHamiltonianZ n I a Λ` (`main.tex` line 470). -/
theorem coordHamiltonianZ_eq_sum (n : ℕ) (I : Finset (Fin (n - 2)))
    (a Λ : Matrix (Fin n) (Fin n) ℝ) :
    coordHamiltonianZ n I a Λ =
      (1 / 2 : ℝ) * ∑ k ∈ I, ∑ l ∈ I, ∑ i : Fin n, ∑ j : Fin n, pInvWeight I.card k l *
        (a i ⟨k.1, by have := k.2; omega⟩ * Λ i ⟨k.1, by have := k.2; omega⟩ -
          a i ⟨n - 2, by have := k.2; omega⟩ * Λ i ⟨n - 2, by have := k.2; omega⟩) *
        (a j ⟨l.1, by have := l.2; omega⟩ * Λ j ⟨l.1, by have := l.2; omega⟩ -
          a j ⟨n - 2, by have := l.2; omega⟩ * Λ j ⟨n - 2, by have := l.2; omega⟩) := by
  simp [coordHamiltonianZ_apply, coordHamiltonian_apply]

/-- Decomposition `ℋ_I(a; λ) = ℋ_∅(a; λ) + ℋ_I^Z(a; λ)`. -/
theorem coordHamiltonian_eq_empty_add_Z (n : ℕ) (I : Finset (Fin (n - 2)))
    (a Λ : Matrix (Fin n) (Fin n) ℝ) :
    coordHamiltonian n I a Λ = coordHamiltonian n ∅ a Λ + coordHamiltonianZ n I a Λ := by
  simp [coordHamiltonianZ_apply]

/-- Joint `C^∞` smoothness of the coordinate metric Hamiltonian `coordHamiltonian n I`. -/
theorem contDiff_coordHamiltonian (n : ℕ) (I : Finset (Fin (n - 2))) :
    ContDiff ℝ ∞ (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦
      coordHamiltonian n I p.1 p.2) := by
  simp_rw [coordHamiltonian_apply]
  refine (contDiff_const.mul ?_).add (contDiff_const.mul ?_)
  · exact ContDiff.sum fun p _ ↦ ContDiff.sum fun q _ ↦ ContDiff.sum fun i _ ↦
      ContDiff.sum fun j _ ↦ (((contDiff_matrixEntry_fst n i p).mul
        (contDiff_matrixEntry_fst n j q)).mul (contDiff_matrixEntry_snd n j p)).mul
          (contDiff_matrixEntry_snd n i q)
  · exact ContDiff.sum fun k _ ↦ ContDiff.sum fun l _ ↦ ContDiff.sum fun i _ ↦
      ContDiff.sum fun j _ ↦ (contDiff_const.mul
        (((contDiff_matrixEntry_fst n i ⟨k.1, by have := k.2; omega⟩).mul
            (contDiff_matrixEntry_snd n i ⟨k.1, by have := k.2; omega⟩)).sub
          ((contDiff_matrixEntry_fst n i ⟨n - 2, by have := k.2; omega⟩).mul
            (contDiff_matrixEntry_snd n i ⟨n - 2, by have := k.2; omega⟩)))).mul
        (((contDiff_matrixEntry_fst n j ⟨l.1, by have := l.2; omega⟩).mul
            (contDiff_matrixEntry_snd n j ⟨l.1, by have := l.2; omega⟩)).sub
          ((contDiff_matrixEntry_fst n j ⟨n - 2, by have := l.2; omega⟩).mul
            (contDiff_matrixEntry_snd n j ⟨n - 2, by have := l.2; omega⟩)))

/-- Joint `C^∞` smoothness of the `Z`-sector coordinate Hamiltonian `coordHamiltonianZ n I`. -/
theorem contDiff_coordHamiltonianZ (n : ℕ) (I : Finset (Fin (n - 2))) :
    ContDiff ℝ ∞ (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦
      coordHamiltonianZ n I p.1 p.2) := by
  simp_rw [coordHamiltonianZ_apply]
  exact (contDiff_coordHamiltonian n I).sub (contDiff_coordHamiltonian n ∅)

/-- Joint Fréchet differentiability of `coordHamiltonian n I`. -/
theorem differentiable_coordHamiltonian (n : ℕ) (I : Finset (Fin (n - 2))) :
    Differentiable ℝ (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦
      coordHamiltonian n I p.1 p.2) :=
  (contDiff_coordHamiltonian n I).differentiable (by simp)

/-- Joint Fréchet differentiability of `coordHamiltonianZ n I`. -/
theorem differentiable_coordHamiltonianZ (n : ℕ) (I : Finset (Fin (n - 2))) :
    Differentiable ℝ (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦
      coordHamiltonianZ n I p.1 p.2) :=
  (contDiff_coordHamiltonianZ n I).differentiable (by simp)

/-- Partial Fréchet differentiability of `coordHamiltonian n I` in `a`. -/
theorem differentiable_coordHamiltonian_left (n : ℕ) (I : Finset (Fin (n - 2)))
    (Λ : Matrix (Fin n) (Fin n) ℝ) : Differentiable ℝ (fun a ↦ coordHamiltonian n I a Λ) :=
  (differentiable_coordHamiltonian n I).comp (differentiable_id.prodMk (differentiable_const Λ))

/-- Partial Fréchet differentiability of `coordHamiltonian n I` in `Λ`. -/
theorem differentiable_coordHamiltonian_right (n : ℕ) (I : Finset (Fin (n - 2)))
    (a : Matrix (Fin n) (Fin n) ℝ) : Differentiable ℝ (fun Λ ↦ coordHamiltonian n I a Λ) :=
  (differentiable_coordHamiltonian n I).comp ((differentiable_const a).prodMk differentiable_id)

/-- Partial Fréchet differentiability of `coordHamiltonianZ n I` in `a`. -/
theorem differentiable_coordHamiltonianZ_left (n : ℕ) (I : Finset (Fin (n - 2)))
    (Λ : Matrix (Fin n) (Fin n) ℝ) : Differentiable ℝ (fun a ↦ coordHamiltonianZ n I a Λ) :=
  (differentiable_coordHamiltonianZ n I).comp (differentiable_id.prodMk (differentiable_const Λ))

/-- Partial Fréchet differentiability of `coordHamiltonianZ n I` in `Λ`. -/
theorem differentiable_coordHamiltonianZ_right (n : ℕ) (I : Finset (Fin (n - 2)))
    (a : Matrix (Fin n) (Fin n) ℝ) : Differentiable ℝ (fun Λ ↦ coordHamiltonianZ n I a Λ) :=
  (differentiable_coordHamiltonianZ n I).comp ((differentiable_const a).prodMk differentiable_id)

/-- Additivity of `partialMatA` across `coordHamiltonian n I = coordHamiltonian n ∅ + ...`. -/
theorem partialMatA_coordHamiltonian_eq_add (n : ℕ) (I : Finset (Fin (n - 2)))
    (a Λ : Matrix (Fin n) (Fin n) ℝ) (s t : Fin n) :
    partialMatA (coordHamiltonian n I) a Λ s t =
      partialMatA (coordHamiltonian n ∅) a Λ s t + partialMatA (coordHamiltonianZ n I) a Λ s t := by
  rw [partialMatA_def, partialMatA_def, partialMatA_def]
  have hfun : (fun a' ↦ coordHamiltonian n I a' Λ) =
      (fun a' ↦ coordHamiltonian n ∅ a' Λ) + (fun a' ↦ coordHamiltonianZ n I a' Λ) := by
    ext a'; exact coordHamiltonian_eq_empty_add_Z n I a' Λ
  rw [hfun, fderiv_add (differentiable_coordHamiltonian_left n ∅ Λ a)
    (differentiable_coordHamiltonianZ_left n I Λ a)]; rfl

/-- Additivity of `partialMatLambda` across `coordHamiltonian n I = coordHamiltonian n ∅ + ...`. -/
theorem partialMatLambda_coordHamiltonian_eq_add (n : ℕ) (I : Finset (Fin (n - 2)))
    (a Λ : Matrix (Fin n) (Fin n) ℝ) (s t : Fin n) :
    partialMatLambda (coordHamiltonian n I) a Λ s t =
      partialMatLambda (coordHamiltonian n ∅) a Λ s t +
        partialMatLambda (coordHamiltonianZ n I) a Λ s t := by
  rw [partialMatLambda_def, partialMatLambda_def, partialMatLambda_def]
  have hfun : (fun Λ' ↦ coordHamiltonian n I a Λ') =
      (fun Λ' ↦ coordHamiltonian n ∅ a Λ') + (fun Λ' ↦ coordHamiltonianZ n I a Λ') := by
    ext Λ'; exact coordHamiltonian_eq_empty_add_Z n I a Λ'
  rw [hfun, fderiv_add (differentiable_coordHamiltonian_right n ∅ a Λ)
    (differentiable_coordHamiltonianZ_right n I a Λ)]; rfl

/-! ## 2. Explicit partial derivatives of `coordHamiltonian n ∅` and `coordHamiltonianZ n I` -/

/-- Repaired partial derivative `∂ℋ_∅ / ∂a_{s, t}` (`\eqref{eq:DHemptyDa}`, `main.tex` line 486
with the delta-pinned outer index collapsed). -/
theorem partialMatA_coordHamiltonian_empty (n : ℕ) (a Λ : Matrix (Fin n) (Fin n) ℝ)
    (s t : Fin n) :
    partialMatA (coordHamiltonian n ∅) a Λ s t =
      ∑ q ∈ Finset.univ.erase t, ∑ i : Fin n, a i q * Λ s q * Λ i t := by
  have hd : HasFDerivAt (fun a' : Matrix (Fin n) (Fin n) ℝ ↦ coordHamiltonian n ∅ a' Λ)
      ((1 / 2 : ℝ) • ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p, ∑ i : Fin n, ∑ j : Fin n,
        (Λ j p * Λ i q) • (a i p • matrixEntryCLM n j q + a j q • matrixEntryCLM n i p)) a := by
    have hfun : (fun a' : Matrix (Fin n) (Fin n) ℝ ↦ coordHamiltonian n ∅ a' Λ) =
        ((1 / 2 : ℝ) • ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p, ∑ i : Fin n, ∑ j : Fin n,
          fun a' : Matrix (Fin n) (Fin n) ℝ ↦ (Λ j p * Λ i q) * (a' i p * a' j q)) := by
      ext a'; simp only [coordHamiltonian_apply, Finset.sum_empty, mul_zero, add_zero,
        Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      congr 1; refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hfun]
    refine HasFDerivAt.const_smul (HasFDerivAt.sum fun p _ ↦ HasFDerivAt.sum fun q _ ↦
      HasFDerivAt.sum fun i _ ↦ HasFDerivAt.sum fun j _ ↦ ?_) (1 / 2 : ℝ)
    exact HasFDerivAt.const_mul
      ((hasFDerivAt_matrixEntry n i p a).mul (hasFDerivAt_matrixEntry n j q a)) (Λ j p * Λ i q)
  rw [partialMatA_def, hd.fderiv]
  simp only [smul_apply, sum_apply, add_apply, matrixEntryCLM_apply, smul_eq_mul]
  simp_rw [mul_add, Finset.sum_add_distrib]
  have h1 : (∑ p : Fin n, ∑ q ∈ Finset.univ.erase p, ∑ i : Fin n, ∑ j : Fin n,
      (Λ j p * Λ i q) * (a i p * Matrix.single s t (1 : ℝ) j q)) =
        ∑ q ∈ Finset.univ.erase t, ∑ i : Fin n, a i q * Λ s q * Λ i t := by
    rw [sum_univ_erase_comm, Finset.sum_eq_single t]
    · refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single s]
      · simp only [Matrix.single_apply_same]; ring
      · intro j _ hjs; simp [hjs.symm]
      · simp
    · intro q _ hqt; exact Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun i _ ↦
        Finset.sum_eq_zero fun j _ ↦ by simp [hqt.symm]
    · simp
  have h2 : (∑ p : Fin n, ∑ q ∈ Finset.univ.erase p, ∑ i : Fin n, ∑ j : Fin n,
      (Λ j p * Λ i q) * (a j q * Matrix.single s t (1 : ℝ) i p)) =
        ∑ q ∈ Finset.univ.erase t, ∑ i : Fin n, a i q * Λ s q * Λ i t := by
    rw [Finset.sum_eq_single t]
    · refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Finset.sum_eq_single s]
      · refine Finset.sum_congr rfl fun j _ ↦ by simp only [Matrix.single_apply_same]; ring
      · intro i _ his; exact Finset.sum_eq_zero fun j _ ↦ by simp [his.symm]
      · simp
    · intro p _ hpt; exact Finset.sum_eq_zero fun q _ ↦ Finset.sum_eq_zero fun i _ ↦
        Finset.sum_eq_zero fun j _ ↦ by simp [hpt.symm]
    · simp
  rw [h1, h2]; ring

/-- Repaired partial derivative `∂ℋ_∅ / ∂λ_{s, t}` (`\eqref{eq:DHemptyDalpha}`, `main.tex` line 489
with the delta-pinned outer index collapsed). -/
theorem partialMatLambda_coordHamiltonian_empty (n : ℕ) (a Λ : Matrix (Fin n) (Fin n) ℝ)
    (s t : Fin n) :
    partialMatLambda (coordHamiltonian n ∅) a Λ s t =
      ∑ q ∈ Finset.univ.erase t, ∑ i : Fin n, a i t * a s q * Λ i q := by
  have hsymm : (fun Λ' : Matrix (Fin n) (Fin n) ℝ ↦ coordHamiltonian n ∅ a Λ') =
      fun Λ' ↦ coordHamiltonian n ∅ Λ' a := by
    ext Λ'; simp only [coordHamiltonian_apply, Finset.sum_empty, mul_zero, add_zero]
    congr 1; rw [sum_univ_erase_comm]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [partialMatLambda_def, hsymm, ← partialMatA_def, partialMatA_coordHamiltonian_empty]
  exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- Explicit `n = 2` counterexample showing that the literal uncollapsed double sum printed in
`main.tex` line 486 (`\eqref{eq:DHemptyDa}`) disagrees with `∂ℋ_∅ / ∂a_{0, 0}` at
`a = !![1, 1; 0, 1] ∈ SL(2, ℝ)` and `Λ = !![1, 1; 0, 1]`. -/
theorem partialMatA_coordHamiltonian_empty_two_ne_literal :
    let a : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
    let Λ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
    partialMatA (coordHamiltonian 2 ∅) a Λ 0 0 ≠
      (1 / 2 : ℝ) * ∑ p : Fin 2, ∑ q ∈ Finset.univ.erase p, ∑ i : Fin 2,
        (a i q * Λ 0 q + a i p * Λ 0 p) * Λ i 0 := by
  intro a Λ; rw [partialMatA_coordHamiltonian_empty]; simp [a, Λ, Fin.sum_univ_two]; norm_num

/-- Explicit `n = 2` counterexample showing that the literal uncollapsed double sum printed in
`main.tex` line 489 (`\eqref{eq:DHemptyDalpha}`) disagrees with `∂ℋ_∅ / ∂λ_{0, 0}` at
`a = !![1, 1; 0, 1] ∈ SL(2, ℝ)` and `Λ = !![1, 1; 0, 1]`. -/
theorem partialMatLambda_coordHamiltonian_empty_two_ne_literal :
    let a : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
    let Λ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
    partialMatLambda (coordHamiltonian 2 ∅) a Λ 0 0 ≠
      (1 / 2 : ℝ) * ∑ p : Fin 2, ∑ q ∈ Finset.univ.erase p, ∑ i : Fin 2,
        a i 0 * (a 0 q * Λ i q + a 0 p * Λ i p) := by
  intro a Λ; rw [partialMatLambda_coordHamiltonian_empty]; simp [a, Λ, Fin.sum_univ_two]; norm_num

/-- Common factor `F_t(a; λ)` in `∂ℋ_I^Z / ∂a_{s, t}` and `∂ℋ_I^Z / ∂λ_{s, t}` for `t ∈ I`
(`main.tex` line 518). -/
noncomputable def factorFt (n : ℕ) (I : Finset (Fin (n - 2))) (t : Fin (n - 2))
    (a Λ : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ l ∈ I, ∑ j : Fin n, pInvWeight I.card t l *
    (a j ⟨l.1, by have := l.2; omega⟩ * Λ j ⟨l.1, by have := l.2; omega⟩ -
      a j ⟨n - 2, by have := l.2; omega⟩ * Λ j ⟨n - 2, by have := l.2; omega⟩)

theorem factorFt_def (n : ℕ) (I : Finset (Fin (n - 2))) (t : Fin (n - 2)) :
    factorFt n I t = fun a Λ ↦ (1 / 2 : ℝ) * ∑ l ∈ I, ∑ j : Fin n, pInvWeight I.card t l *
      (a j ⟨l.1, by have := l.2; omega⟩ * Λ j ⟨l.1, by have := l.2; omega⟩ -
        a j ⟨n - 2, by have := l.2; omega⟩ * Λ j ⟨n - 2, by have := l.2; omega⟩) := by rfl

@[simp, grind =]
theorem factorFt_apply (n : ℕ) (I : Finset (Fin (n - 2))) (t : Fin (n - 2))
    (a Λ : Matrix (Fin n) (Fin n) ℝ) :
    factorFt n I t a Λ = (1 / 2 : ℝ) * ∑ l ∈ I, ∑ j : Fin n, pInvWeight I.card t l *
      (a j ⟨l.1, by have := l.2; omega⟩ * Λ j ⟨l.1, by have := l.2; omega⟩ -
        a j ⟨n - 2, by have := l.2; omega⟩ * Λ j ⟨n - 2, by have := l.2; omega⟩) := by rfl

/-- Common factor `F(a; λ)` in `∂ℋ_I^Z / ∂a_{s, n-2}` and `∂ℋ_I^Z / ∂λ_{s, n-2}` (`main.tex`
line 522, 0-indexed `n - 2`). -/
noncomputable def factorF (n : ℕ) (I : Finset (Fin (n - 2)))
    (a Λ : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (1 / 4 : ℝ) * ∑ k ∈ I, ∑ l ∈ I, ∑ j : Fin n, pInvWeight I.card k l *
    (2 * a j ⟨n - 2, by have := k.2; omega⟩ * Λ j ⟨n - 2, by have := k.2; omega⟩ -
      a j ⟨k.1, by have := k.2; omega⟩ * Λ j ⟨k.1, by have := k.2; omega⟩ -
      a j ⟨l.1, by have := l.2; omega⟩ * Λ j ⟨l.1, by have := l.2; omega⟩)

theorem factorF_def (n : ℕ) (I : Finset (Fin (n - 2))) :
    factorF n I = fun a Λ ↦ (1 / 4 : ℝ) * ∑ k ∈ I, ∑ l ∈ I, ∑ j : Fin n, pInvWeight I.card k l *
      (2 * a j ⟨n - 2, by have := k.2; omega⟩ * Λ j ⟨n - 2, by have := k.2; omega⟩ -
        a j ⟨k.1, by have := k.2; omega⟩ * Λ j ⟨k.1, by have := k.2; omega⟩ -
        a j ⟨l.1, by have := l.2; omega⟩ * Λ j ⟨l.1, by have := l.2; omega⟩) := by rfl

@[simp, grind =]
theorem factorF_apply (n : ℕ) (I : Finset (Fin (n - 2))) (a Λ : Matrix (Fin n) (Fin n) ℝ) :
    factorF n I a Λ = (1 / 4 : ℝ) * ∑ k ∈ I, ∑ l ∈ I, ∑ j : Fin n, pInvWeight I.card k l *
      (2 * a j ⟨n - 2, by have := k.2; omega⟩ * Λ j ⟨n - 2, by have := k.2; omega⟩ -
        a j ⟨k.1, by have := k.2; omega⟩ * Λ j ⟨k.1, by have := k.2; omega⟩ -
        a j ⟨l.1, by have := l.2; omega⟩ * Λ j ⟨l.1, by have := l.2; omega⟩) := by rfl

private theorem zSectorRowSum_single {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ)
    (s t : Fin n) (k : Fin (n - 2)) :
    (∑ i : Fin n, (Matrix.single s t (1 : ℝ) i ⟨k.1, by have := k.2; omega⟩ *
          c i ⟨k.1, by have := k.2; omega⟩ -
        Matrix.single s t (1 : ℝ) i ⟨n - 2, by have := k.2; omega⟩ *
          c i ⟨n - 2, by have := k.2; omega⟩)) =
      if t.1 = k.1 then c s t else if t.1 = n - 2 then -c s t else 0 := by
  rw [Finset.sum_eq_single s]
  · split_ifs with htk htn
    · have heq1 : (⟨k.1, by have := k.2; omega⟩ : Fin n) = t := Fin.ext htk.symm
      have hne2 : t ≠ ⟨n - 2, by have := k.2; omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; have := k.2; omega
      have h0 : Matrix.single s t (1 : ℝ) s ⟨n - 2, by have := k.2; omega⟩ = 0 := by simp [hne2]
      rw [heq1, h0]; simp
    · have hne1 : t ≠ ⟨k.1, by have := k.2; omega⟩ := fun h ↦ htk (congrArg Fin.val h)
      have heq2 : (⟨n - 2, by have := k.2; omega⟩ : Fin n) = t := Fin.ext htn.symm
      have h0 : Matrix.single s t (1 : ℝ) s ⟨k.1, by have := k.2; omega⟩ = 0 := by simp [hne1]
      rw [h0, heq2]; simp
    · have h01 : Matrix.single s t (1 : ℝ) s ⟨k.1, by have := k.2; omega⟩ = 0 := by
        simp [show t ≠ ⟨k.1, by have := k.2; omega⟩ from fun h ↦ htk (congrArg Fin.val h)]
      have h02 : Matrix.single s t (1 : ℝ) s ⟨n - 2, by have := k.2; omega⟩ = 0 := by
        simp [show t ≠ ⟨n - 2, by have := k.2; omega⟩ from fun h ↦ htn (congrArg Fin.val h)]
      rw [h01, h02]; ring
  · intro i _ his
    have h0 : ∀ q : Fin n, Matrix.single s t (1 : ℝ) i q = 0 := fun q ↦ by simp [his.symm]
    rw [h0, h0]; ring
  · simp

/-- Piecewise formula `\eqref{eq:DHZDa}` (`main.tex` lines 492–495) for `∂ℋ_I^Z / ∂a_{s, t}`. -/
theorem partialMatA_coordHamiltonianZ (n : ℕ) (I : Finset (Fin (n - 2)))
    (a Λ : Matrix (Fin n) (Fin n) ℝ) (s t : Fin n) :
    partialMatA (coordHamiltonianZ n I) a Λ s t =
      if ht : t.1 < n - 2 then
        if ⟨t.1, ht⟩ ∈ I then 2 * Λ s t * factorFt n I ⟨t.1, ht⟩ a Λ else 0
      else if t.1 = n - 2 then 2 * Λ s t * factorF n I a Λ else 0 := by
  let g (k : Fin (n - 2)) (a' : Matrix (Fin n) (Fin n) ℝ) : ℝ := ∑ i : Fin n,
    (a' i ⟨k.1, by have := k.2; omega⟩ * Λ i ⟨k.1, by have := k.2; omega⟩ -
      a' i ⟨n - 2, by have := k.2; omega⟩ * Λ i ⟨n - 2, by have := k.2; omega⟩)
  let dg (k : Fin (n - 2)) : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ := ∑ i : Fin n,
    (Λ i ⟨k.1, by have := k.2; omega⟩ • matrixEntryCLM n i ⟨k.1, by have := k.2; omega⟩ -
      Λ i ⟨n - 2, by have := k.2; omega⟩ • matrixEntryCLM n i ⟨n - 2, by have := k.2; omega⟩)
  have hdg : ∀ k : Fin (n - 2), HasFDerivAt (g k) (dg k) a := fun k ↦ by
    have hg : g k = ∑ i : Fin n, fun a' : Matrix (Fin n) (Fin n) ℝ ↦
        a' i ⟨k.1, by have := k.2; omega⟩ * Λ i ⟨k.1, by have := k.2; omega⟩ -
          a' i ⟨n - 2, by have := k.2; omega⟩ * Λ i ⟨n - 2, by have := k.2; omega⟩ := by
      ext a'; simp [g]
    rw [hg]
    exact HasFDerivAt.sum fun i _ ↦
      ((hasFDerivAt_matrixEntry n i ⟨k.1, by have := k.2; omega⟩ a).mul_const _).sub
        ((hasFDerivAt_matrixEntry n i ⟨n - 2, by have := k.2; omega⟩ a).mul_const _)
  have hd : HasFDerivAt (fun a' : Matrix (Fin n) (Fin n) ℝ ↦ coordHamiltonianZ n I a' Λ)
      ((1 / 2 : ℝ) • ∑ k ∈ I, ∑ l ∈ I,
        pInvWeight I.card k l • (g k a • dg l + g l a • dg k)) a := by
    have hfun : (fun a' : Matrix (Fin n) (Fin n) ℝ ↦ coordHamiltonianZ n I a' Λ) =
        ((1 / 2 : ℝ) • ∑ k ∈ I, ∑ l ∈ I,
          fun a' : Matrix (Fin n) (Fin n) ℝ ↦ pInvWeight I.card k l * (g k a' * g l a')) := by
      ext a'; rw [coordHamiltonianZ_eq_sum]
      simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      dsimp only [g]
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hfun]
    refine HasFDerivAt.const_smul (HasFDerivAt.sum fun k _ ↦ HasFDerivAt.sum fun l _ ↦ ?_) _
    exact HasFDerivAt.const_mul ((hdg k).mul (hdg l)) (pInvWeight I.card k l)
  have hdg_app : ∀ k : Fin (n - 2), dg k (Matrix.single s t 1) =
      if t.1 = k.1 then Λ s t else if t.1 = n - 2 then -Λ s t else 0 := fun k ↦ by
    rw [← zSectorRowSum_single Λ s t k]
    simp only [dg, sum_apply, sub_apply, smul_apply, matrixEntryCLM_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [partialMatA_def, hd.fderiv]
  simp only [smul_apply, sum_apply, add_apply, hdg_app, smul_eq_mul]
  by_cases ht : t.1 < n - 2
  · rw [dite_eq_left_of_eq_true (eq_true ht)]
    have hk_iff : ∀ k : Fin (n - 2), (t.1 = k.1) ↔ k = ⟨t.1, ht⟩ := fun k ↦
      ⟨fun h ↦ Fin.ext h.symm, fun h ↦ by cases h; rfl⟩
    have htn : t.1 ≠ n - 2 := by omega
    simp_rw [hk_iff, ite_eq_right_iff.mpr fun h : t.1 = n - 2 ↦ False.elim (htn h)]
    by_cases htI : (⟨t.1, ht⟩ : Fin (n - 2)) ∈ I
    · rw [ite_eq_left_of_eq_true _ _ (eq_true htI)]
      simp_rw [mul_add, Finset.sum_add_distrib]
      have hs1 : (∑ k ∈ I, ∑ l ∈ I, pInvWeight I.card k l *
          (g k a * (if l = ⟨t.1, ht⟩ then Λ s t else 0))) =
            Λ s t * ∑ k ∈ I, pInvWeight I.card ⟨t.1, ht⟩ k * g k a := by
        rw [Finset.sum_comm, Finset.sum_eq_single ⟨t.1, ht⟩, Finset.mul_sum]
        · refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [pInvWeight_comm I.card k ⟨t.1, ht⟩, ite_eq_left_of_eq_true _ _ (eq_true rfl)]; ring
        · intro l _ hl; exact Finset.sum_eq_zero fun k _ ↦ by simp [hl]
        · exact fun h ↦ False.elim (h htI)
      have hs2 : (∑ k ∈ I, ∑ l ∈ I, pInvWeight I.card k l *
          (g l a * (if k = ⟨t.1, ht⟩ then Λ s t else 0))) =
            Λ s t * ∑ l ∈ I, pInvWeight I.card ⟨t.1, ht⟩ l * g l a := by
        rw [Finset.sum_eq_single ⟨t.1, ht⟩, Finset.mul_sum]
        · refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]; ring
        · intro k _ hk; exact Finset.sum_eq_zero fun l _ ↦ by simp [hk]
        · exact fun h ↦ False.elim (h htI)
      rw [hs1, hs2, factorFt_apply]
      have hfactor : (∑ l ∈ I, pInvWeight I.card ⟨t.1, ht⟩ l * g l a) =
          ∑ l ∈ I, ∑ j : Fin n, pInvWeight I.card ⟨t.1, ht⟩ l *
            (a j ⟨l.1, by have := l.2; omega⟩ * Λ j ⟨l.1, by have := l.2; omega⟩ -
              a j ⟨n - 2, by have := l.2; omega⟩ * Λ j ⟨n - 2, by have := l.2; omega⟩) :=
        Finset.sum_congr rfl fun l _ ↦ Finset.mul_sum _ _ _
      rw [hfactor]; ring
    · rw [ite_eq_right_of_eq_false _ _ (eq_false htI)]
      have h0 : (∑ k ∈ I, ∑ l ∈ I, pInvWeight I.card k l *
          (g k a * (if l = ⟨t.1, ht⟩ then Λ s t else 0) +
            g l a * (if k = ⟨t.1, ht⟩ then Λ s t else 0))) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun l hl ↦ by
          simp [show k ≠ ⟨t.1, ht⟩ from fun h ↦ htI (h ▸ hk),
            show l ≠ ⟨t.1, ht⟩ from fun h ↦ htI (h ▸ hl)]
      rw [h0, mul_zero]
  · rw [dite_eq_right_of_eq_false (eq_false ht)]
    have htk : ∀ k : Fin (n - 2), t.1 ≠ k.1 := fun k ↦ by have := k.2; omega
    simp_rw [ite_eq_right_iff.mpr fun h ↦ False.elim (htk _ h)]
    by_cases htn2 : t.1 = n - 2
    · simp_rw [ite_eq_left_of_eq_true _ _ (eq_true htn2), factorF_apply]
      have hsum : (∑ k ∈ I, ∑ l ∈ I, pInvWeight I.card k l * (g k a * -Λ s t + g l a * -Λ s t)) =
          Λ s t * ∑ k ∈ I, ∑ l ∈ I, ∑ j : Fin n, pInvWeight I.card k l *
            (2 * a j ⟨n - 2, by have := k.2; omega⟩ * Λ j ⟨n - 2, by have := k.2; omega⟩ -
              a j ⟨k.1, by have := k.2; omega⟩ * Λ j ⟨k.1, by have := k.2; omega⟩ -
              a j ⟨l.1, by have := l.2; omega⟩ * Λ j ⟨l.1, by have := l.2; omega⟩) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
        simp only [g, mul_add, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have heq_n2 : (⟨n - 2, by have := l.2; omega⟩ : Fin n) =
            ⟨n - 2, by have := k.2; omega⟩ := rfl
        rw [heq_n2]; ring
      rw [hsum]; ring
    · simp_rw [ite_eq_right_of_eq_false _ _ (eq_false htn2)]; simp

/-- Piecewise formula `\eqref{eq:DHZDalpha}` (`main.tex` lines 498–500) for `∂ℋ_I^Z / ∂λ_{s, t}`. -/
theorem partialMatLambda_coordHamiltonianZ (n : ℕ) (I : Finset (Fin (n - 2)))
    (a Λ : Matrix (Fin n) (Fin n) ℝ) (s t : Fin n) :
    partialMatLambda (coordHamiltonianZ n I) a Λ s t =
      if ht : t.1 < n - 2 then
        if ⟨t.1, ht⟩ ∈ I then 2 * a s t * factorFt n I ⟨t.1, ht⟩ a Λ else 0
      else if t.1 = n - 2 then 2 * a s t * factorF n I a Λ else 0 := by
  have hsymm : (fun Λ' : Matrix (Fin n) (Fin n) ℝ ↦ coordHamiltonianZ n I a Λ') =
      fun Λ' ↦ coordHamiltonianZ n I Λ' a := by
    ext Λ'; simp only [coordHamiltonianZ_eq_sum]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hFt : ∀ t0 : Fin (n - 2), factorFt n I t0 Λ a = factorFt n I t0 a Λ := fun t0 ↦ by
    simp only [factorFt_apply]; congr 1
    exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hF : factorF n I Λ a = factorF n I a Λ := by
    simp only [factorF_apply]; congr 1
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦
      Finset.sum_congr rfl fun j _ ↦ by ring
  rw [partialMatLambda_def, hsymm, ← partialMatA_def, partialMatA_coordHamiltonianZ]
  by_cases ht : t.1 < n - 2
  · rw [dite_eq_left_of_eq_true (eq_true ht), dite_eq_left_of_eq_true (eq_true ht), hFt]
  · rw [dite_eq_right_of_eq_false (eq_false ht), dite_eq_right_of_eq_false (eq_false ht), hF]

/-! ## 3. Coordinate and Euclidean symplectic Poisson commutativity (Theorem 4.3) -/

/-- Canonical Euclidean Poisson bracket `\eqref{eq:Hamcomm}` on pairs of `n × n` real matrices. -/
noncomputable def coordPoissonBracket {n : ℕ}
    (F G : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → ℝ)
    (a Λ : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ s : Fin n, ∑ t : Fin n,
    (partialMatA F a Λ s t * partialMatLambda G a Λ s t -
      partialMatLambda F a Λ s t * partialMatA G a Λ s t)

theorem coordPoissonBracket_def {n : ℕ}
    (F G : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → ℝ) :
    coordPoissonBracket F G = fun a Λ ↦ ∑ s : Fin n, ∑ t : Fin n,
      (partialMatA F a Λ s t * partialMatLambda G a Λ s t -
        partialMatLambda F a Λ s t * partialMatA G a Λ s t) := by rfl

@[simp, grind =]
theorem coordPoissonBracket_apply {n : ℕ}
    (F G : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → ℝ)
    (a Λ : Matrix (Fin n) (Fin n) ℝ) :
    coordPoissonBracket F G a Λ = ∑ s : Fin n, ∑ t : Fin n,
      (partialMatA F a Λ s t * partialMatLambda G a Λ s t -
        partialMatLambda F a Λ s t * partialMatA G a Λ s t) := by rfl

/-- Column-wise `s ↔ i` index-exchange cancellation identity underlying both `⋆` and `⋄` in
`main.tex` lines 532–543. -/
theorem column_bracket_coordHamiltonian_empty_eq_zero (n : ℕ)
    (a Λ : Matrix (Fin n) (Fin n) ℝ) (t : Fin n) :
    ∑ s : Fin n, (partialMatA (coordHamiltonian n ∅) a Λ s t * a s t -
      partialMatLambda (coordHamiltonian n ∅) a Λ s t * Λ s t) = 0 := by
  simp_rw [partialMatA_coordHamiltonian_empty, partialMatLambda_coordHamiltonian_empty,
    Finset.sum_mul, Finset.sum_sub_distrib]
  have hswap :
      (∑ s : Fin n, ∑ q ∈ Finset.univ.erase t, ∑ i : Fin n, a i t * a s q * Λ i q * Λ s t) =
        ∑ s : Fin n, ∑ q ∈ Finset.univ.erase t, ∑ i : Fin n, a i q * Λ s q * Λ i t * a s t := by
    rw [Finset.sum_comm, eq_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hswap, sub_self]

private theorem column_poissonBracket_empty_Z_eq_zero (n : ℕ) (I : Finset (Fin (n - 2)))
    (a Λ : Matrix (Fin n) (Fin n) ℝ) (t : Fin n) :
    ∑ s : Fin n, (partialMatA (coordHamiltonian n ∅) a Λ s t *
        partialMatLambda (coordHamiltonianZ n I) a Λ s t -
      partialMatLambda (coordHamiltonian n ∅) a Λ s t *
        partialMatA (coordHamiltonianZ n I) a Λ s t) = 0 := by
  have hfactor : ∃ c : ℝ, ∀ s : Fin n,
      partialMatA (coordHamiltonian n ∅) a Λ s t *
          partialMatLambda (coordHamiltonianZ n I) a Λ s t -
        partialMatLambda (coordHamiltonian n ∅) a Λ s t *
          partialMatA (coordHamiltonianZ n I) a Λ s t =
        c * (partialMatA (coordHamiltonian n ∅) a Λ s t * a s t -
          partialMatLambda (coordHamiltonian n ∅) a Λ s t * Λ s t) := by
    by_cases ht : t.1 < n - 2
    · by_cases htI : (⟨t.1, ht⟩ : Fin (n - 2)) ∈ I
      · refine ⟨2 * factorFt n I ⟨t.1, ht⟩ a Λ, fun s ↦ ?_⟩
        rw [partialMatA_coordHamiltonianZ, partialMatLambda_coordHamiltonianZ,
          dite_eq_left_of_eq_true (eq_true ht), dite_eq_left_of_eq_true (eq_true ht),
          ite_eq_left_of_eq_true _ _ (eq_true htI), ite_eq_left_of_eq_true _ _ (eq_true htI)]; ring
      · refine ⟨0, fun s ↦ ?_⟩
        rw [partialMatA_coordHamiltonianZ, partialMatLambda_coordHamiltonianZ,
          dite_eq_left_of_eq_true (eq_true ht), dite_eq_left_of_eq_true (eq_true ht),
          ite_eq_right_of_eq_false _ _ (eq_false htI),
          ite_eq_right_of_eq_false _ _ (eq_false htI)]; ring
    · by_cases htn2 : t.1 = n - 2
      · refine ⟨2 * factorF n I a Λ, fun s ↦ ?_⟩
        rw [partialMatA_coordHamiltonianZ, partialMatLambda_coordHamiltonianZ,
          dite_eq_right_of_eq_false (eq_false ht), dite_eq_right_of_eq_false (eq_false ht),
          ite_eq_left_of_eq_true _ _ (eq_true htn2),
          ite_eq_left_of_eq_true _ _ (eq_true htn2)]; ring
      · refine ⟨0, fun s ↦ ?_⟩
        rw [partialMatA_coordHamiltonianZ, partialMatLambda_coordHamiltonianZ,
          dite_eq_right_of_eq_false (eq_false ht), dite_eq_right_of_eq_false (eq_false ht),
          ite_eq_right_of_eq_false _ _ (eq_false htn2),
          ite_eq_right_of_eq_false _ _ (eq_false htn2)]; ring
  rcases hfactor with ⟨c, hc⟩
  simp_rw [hc, ← Finset.mul_sum, column_bracket_coordHamiltonian_empty_eq_zero, mul_zero]

/-- Vanishing of the `⋆` sum over `t ∈ I` (`main.tex` lines 528 and 532–536). -/
theorem star_sum_coordHamiltonian_eq_zero (n : ℕ) (I : Finset (Fin (n - 2)))
    (a Λ : Matrix (Fin n) (Fin n) ℝ) :
    ∑ s : Fin n, ∑ t ∈ I,
      (partialMatA (coordHamiltonian n ∅) a Λ s ⟨t.1, by have := t.2; omega⟩ *
          partialMatLambda (coordHamiltonianZ n I) a Λ s ⟨t.1, by have := t.2; omega⟩ -
        partialMatLambda (coordHamiltonian n ∅) a Λ s ⟨t.1, by have := t.2; omega⟩ *
          partialMatA (coordHamiltonianZ n I) a Λ s ⟨t.1, by have := t.2; omega⟩) = 0 := by
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun t _ ↦ column_poissonBracket_empty_Z_eq_zero n I a Λ _

/-- Vanishing of the `⋄` sum at column `n - 2` (`main.tex` lines 529 and 538–543, 0-indexed). -/
theorem diamond_sum_coordHamiltonian_eq_zero (n : ℕ) (hn : 2 ≤ n) (I : Finset (Fin (n - 2)))
    (a Λ : Matrix (Fin n) (Fin n) ℝ) :
    ∑ s : Fin n, (partialMatA (coordHamiltonian n ∅) a Λ s ⟨n - 2, by omega⟩ *
        partialMatLambda (coordHamiltonianZ n I) a Λ s ⟨n - 2, by omega⟩ -
      partialMatLambda (coordHamiltonian n ∅) a Λ s ⟨n - 2, by omega⟩ *
        partialMatA (coordHamiltonianZ n I) a Λ s ⟨n - 2, by omega⟩) = 0 :=
  column_poissonBracket_empty_Z_eq_zero n I a Λ ⟨n - 2, by omega⟩

/-- **Theorem 4.3 in coordinates** (`\eqref{eq:Hamcomm}`, `main.tex` lines 474–479):
`coordHamiltonian n ∅` and `coordHamiltonianZ n I` Poisson-commute identically on
`Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ` for every `n : ℕ` and `I`. -/
theorem coordPoissonBracket_coordHamiltonian_empty_coordHamiltonianZ (n : ℕ)
    (I : Finset (Fin (n - 2))) (a Λ : Matrix (Fin n) (Fin n) ℝ) :
    coordPoissonBracket (coordHamiltonian n ∅) (coordHamiltonianZ n I) a Λ = 0 := by
  rw [coordPoissonBracket_apply, Finset.sum_comm]
  exact Finset.sum_eq_zero fun t _ ↦ column_poissonBracket_empty_Z_eq_zero n I a Λ t

/-- Corollary in coordinates: `coordHamiltonian n ∅` and `coordHamiltonian n I` Poisson-commute. -/
theorem coordPoissonBracket_coordHamiltonian_empty_coordHamiltonian (n : ℕ)
    (I : Finset (Fin (n - 2))) (a Λ : Matrix (Fin n) (Fin n) ℝ) :
    coordPoissonBracket (coordHamiltonian n ∅) (coordHamiltonian n I) a Λ = 0 := by
  rw [coordPoissonBracket_apply]
  simp_rw [partialMatA_coordHamiltonian_eq_add n I, partialMatLambda_coordHamiltonian_eq_add n I]
  have hlin : ∀ s t : Fin n,
      partialMatA (coordHamiltonian n ∅) a Λ s t *
          (partialMatLambda (coordHamiltonian n ∅) a Λ s t +
            partialMatLambda (coordHamiltonianZ n I) a Λ s t) -
        partialMatLambda (coordHamiltonian n ∅) a Λ s t *
          (partialMatA (coordHamiltonian n ∅) a Λ s t +
            partialMatA (coordHamiltonianZ n I) a Λ s t) =
      partialMatA (coordHamiltonian n ∅) a Λ s t *
          partialMatLambda (coordHamiltonianZ n I) a Λ s t -
        partialMatLambda (coordHamiltonian n ∅) a Λ s t *
          partialMatA (coordHamiltonianZ n I) a Λ s t := fun _ _ ↦ by ring
  simp_rw [hlin, ← coordPoissonBracket_apply]
  exact coordPoissonBracket_coordHamiltonian_empty_coordHamiltonianZ n I a Λ

/-! ## 4. Continuous dual identification and `strongDualCotangentSymplecticForm` bridge -/

/-- Continuous linear equivalence between covector matrices `Λ : Matrix (Fin n) (Fin n) ℝ` and the
continuous dual `Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ` via `matrixDualCLM n`. -/
noncomputable def matrixDualEquiv (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ ≃L[ℝ] (Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toLinearMap := (matrixDualCLM n).toLinearMap
      invFun := fun α ↦ Matrix.of fun i j ↦ α (Matrix.single i j 1)
      left_inv := fun Λ ↦ by
        ext i j; change matrixDualCLM n Λ (Matrix.single i j 1) = Λ i j
        rw [matrixDualCLM_apply, Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single j]
          · simp
          · intro l _ hlj; have h0 : Matrix.single i j (1 : ℝ) i l = 0 := by simp [hlj.symm]
            rw [h0, mul_zero]
          · simp
        · intro k _ hki; refine Finset.sum_eq_zero fun l _ ↦ ?_
          have h0 : Matrix.single i j (1 : ℝ) k l = 0 := by simp [hki.symm]
          rw [h0, mul_zero]
        · simp
      right_inv := fun α ↦ by
        ext V; change matrixDualCLM n (Matrix.of fun i j ↦ α (Matrix.single i j 1)) V = α V
        rw [matrixDualCLM_apply]; conv_rhs => rw [matrix_eq_sum_single V]
        simp only [Matrix.of_apply, map_sum, map_smul, smul_eq_mul]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _ }

@[simp]
theorem matrixDualEquiv_apply (n : ℕ) (Λ V : Matrix (Fin n) (Fin n) ℝ) :
    matrixDualEquiv n Λ V = matrixDualCLM n Λ V := by rfl

@[simp]
theorem matrixDualEquiv_symm_apply (n : ℕ)
    (α : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ) (i j : Fin n) :
    (matrixDualEquiv n).symm α i j = α (Matrix.single i j 1) := by rfl

private theorem matrix_fderiv_apply_eq_sum {n : ℕ} {g : Matrix (Fin n) (Fin n) ℝ → ℝ}
    {M : Matrix (Fin n) (Fin n) ℝ} (V : Matrix (Fin n) (Fin n) ℝ) :
    fderiv ℝ g M V = ∑ s : Fin n, ∑ t : Fin n, V s t * fderiv ℝ g M (Matrix.single s t 1) := by
  conv_lhs => rw [matrix_eq_sum_single V]; simp only [map_sum, map_smul, smul_eq_mul]

/-- Explicit Hamiltonian vector field on `Matrix (Fin n) (Fin n) ℝ × StrongDual ℝ ...` with respect
to `strongDualCotangentSymplecticForm` for any differentiable coordinate Hamiltonian `F`. -/
theorem hamiltonianVectorField_strongDualCotangent_matrix {n : ℕ}
    {F : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → ℝ}
    (hF : Differentiable ℝ
      (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦ F p.1 p.2))
    (z : Matrix (Fin n) (Fin n) ℝ × StrongDual ℝ (Matrix (Fin n) (Fin n) ℝ)) :
    (strongDualCotangentSymplecticForm (V := Matrix (Fin n) (Fin n) ℝ)).hamiltonianVectorField
        (fun p ↦ F p.1 ((matrixDualEquiv n).symm p.2)) z =
      (Matrix.of (partialMatLambda F z.1 ((matrixDualEquiv n).symm z.2)),
        matrixDualCLM n (-Matrix.of (partialMatA F z.1 ((matrixDualEquiv n).symm z.2)))) := by
  let H : Matrix (Fin n) (Fin n) ℝ × StrongDual ℝ (Matrix (Fin n) (Fin n) ℝ) → ℝ :=
    fun p ↦ F p.1 ((matrixDualEquiv n).symm p.2)
  have hH : DifferentiableAt ℝ H z := (hF.comp (differentiable_fst.prodMk
    ((matrixDualEquiv n).symm.differentiable.comp differentiable_snd))).differentiableAt
  symm; rw [SymplecticForm.eq_hamiltonianVectorField_iff]; intro v
  rw [strongDualCotangentSymplecticForm_apply,
    TauCeti.fderiv_apply_eq_fderiv_slice_left_add_fderiv_slice_right hH v]
  have hleft : fderiv ℝ (fun x ↦ H (x, z.2)) z.1 v.1 = ∑ s : Fin n, ∑ t : Fin n,
      v.1 s t * partialMatA F z.1 ((matrixDualEquiv n).symm z.2) s t := by
    rw [matrix_fderiv_apply_eq_sum]
    exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ by rw [partialMatA_def]
  have hright : fderiv ℝ (fun y ↦ H (z.1, y)) z.2 v.2 = ∑ s : Fin n, ∑ t : Fin n,
      v.2 (Matrix.single s t 1) * partialMatLambda F z.1 ((matrixDualEquiv n).symm z.2) s t := by
    have hcomp : (fun y : StrongDual ℝ (Matrix (Fin n) (Fin n) ℝ) ↦ H (z.1, y)) =
        (fun Λ ↦ F z.1 Λ) ∘ (matrixDualEquiv n).symm := rfl
    have hFz : DifferentiableAt ℝ (fun Λ ↦ F z.1 Λ) ((matrixDualEquiv n).symm z.2) :=
      (hF.comp ((differentiable_const z.1).prodMk differentiable_id)).differentiableAt
    rw [hcomp, fderiv_comp z.2 hFz (matrixDualEquiv n).symm.differentiableAt,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.fderiv,
      ContinuousLinearEquiv.coe_coe, matrix_fderiv_apply_eq_sum ((matrixDualEquiv n).symm v.2)]
    exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ by
      rw [matrixDualEquiv_symm_apply, partialMatLambda_def]
  have hv2 : v.2 (Matrix.of (partialMatLambda F z.1 ((matrixDualEquiv n).symm z.2))) =
      ∑ s : Fin n, ∑ t : Fin n,
        v.2 (Matrix.single s t 1) * partialMatLambda F z.1 ((matrixDualEquiv n).symm z.2) s t := by
    conv_lhs => rw [matrix_eq_sum_single
      (Matrix.of (partialMatLambda F z.1 ((matrixDualEquiv n).symm z.2)))]
    simp only [Matrix.of_apply, map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ mul_comm _ _
  rw [hleft, hright, hv2, matrixDualCLM_apply]
  simp only [Matrix.neg_apply, Matrix.of_apply, neg_mul, Finset.sum_neg_distrib, sub_neg_eq_add]
  rw [add_comm]; congr 1
  exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ mul_comm _ _

/-- Symplectic Poisson bracket on `Matrix (Fin n) (Fin n) ℝ × StrongDual ℝ (Matrix (Fin n) ...)`
coincides identically (including sign) with `coordPoissonBracket F G`. -/
theorem poissonBracket_strongDualCotangent_eq_coordPoissonBracket {n : ℕ}
    {F G : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → ℝ}
    (hF : Differentiable ℝ
      (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦ F p.1 p.2))
    (hG : Differentiable ℝ
      (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦ G p.1 p.2))
    (z : Matrix (Fin n) (Fin n) ℝ × StrongDual ℝ (Matrix (Fin n) (Fin n) ℝ)) :
    (strongDualCotangentSymplecticForm (V := Matrix (Fin n) (Fin n) ℝ)).poissonBracket
        (fun p ↦ F p.1 ((matrixDualEquiv n).symm p.2))
        (fun p ↦ G p.1 ((matrixDualEquiv n).symm p.2)) z =
      coordPoissonBracket F G z.1 ((matrixDualEquiv n).symm z.2) := by
  rw [SymplecticForm.poissonBracket_def,
    hamiltonianVectorField_strongDualCotangent_matrix hF z,
    hamiltonianVectorField_strongDualCotangent_matrix hG z,
    strongDualCotangentSymplecticForm_apply, matrixDualCLM_apply, matrixDualCLM_apply,
    coordPoissonBracket_apply]
  simp only [Matrix.neg_apply, Matrix.of_apply, neg_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ by ring

/-- **Theorem 4.3 on the normed cotangent model**: `coordHamiltonian n ∅` and
`coordHamiltonianZ n I` Poisson-commute with respect to `strongDualCotangentSymplecticForm` on
`Matrix (Fin n) (Fin n) ℝ × StrongDual ℝ (Matrix (Fin n) (Fin n) ℝ)`. -/
theorem poissonBracket_strongDualCotangent_coordHamiltonian_empty_coordHamiltonianZ (n : ℕ)
    (I : Finset (Fin (n - 2)))
    (z : Matrix (Fin n) (Fin n) ℝ × StrongDual ℝ (Matrix (Fin n) (Fin n) ℝ)) :
    (strongDualCotangentSymplecticForm (V := Matrix (Fin n) (Fin n) ℝ)).poissonBracket
        (fun p ↦ coordHamiltonian n ∅ p.1 ((matrixDualEquiv n).symm p.2))
        (fun p ↦ coordHamiltonianZ n I p.1 ((matrixDualEquiv n).symm p.2)) z = 0 := by
  rw [poissonBracket_strongDualCotangent_eq_coordPoissonBracket
    (differentiable_coordHamiltonian n ∅) (differentiable_coordHamiltonianZ n I) z]
  exact coordPoissonBracket_coordHamiltonian_empty_coordHamiltonianZ n I z.1
    ((matrixDualEquiv n).symm z.2)

/-- Corollary on the normed cotangent model: `coordHamiltonian n ∅` and `coordHamiltonian n I`
Poisson-commute with respect to `strongDualCotangentSymplecticForm`. -/
theorem poissonBracket_strongDualCotangent_coordHamiltonian_empty_coordHamiltonian (n : ℕ)
    (I : Finset (Fin (n - 2)))
    (z : Matrix (Fin n) (Fin n) ℝ × StrongDual ℝ (Matrix (Fin n) (Fin n) ℝ)) :
    (strongDualCotangentSymplecticForm (V := Matrix (Fin n) (Fin n) ℝ)).poissonBracket
        (fun p ↦ coordHamiltonian n ∅ p.1 ((matrixDualEquiv n).symm p.2))
        (fun p ↦ coordHamiltonian n I p.1 ((matrixDualEquiv n).symm p.2)) z = 0 := by
  rw [poissonBracket_strongDualCotangent_eq_coordPoissonBracket
    (differentiable_coordHamiltonian n ∅) (differentiable_coordHamiltonian n I) z]
  exact coordPoissonBracket_coordHamiltonian_empty_coordHamiltonian n I z.1
    ((matrixDualEquiv n).symm z.2)

end Papers.arxiv_2410_15478
