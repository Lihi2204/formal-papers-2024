module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaclav Voracek, Tomas Werner, "Convergence
   of Some Convex Message Passing Algorithms to a Fixed Point", arXiv:2403.07004 (v2),
   https://arxiv.org/abs/2403.07004. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_07004.Defs
public import Papers.arxiv_2403_07004.AffineConvergence
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 2 Examples and Message-Free Equivalence

Formalizes the concrete examples and message-free equivalence remark from Section 2 of
Voracek and Werner (`arXiv:2403.07004v2`):

- Example at line 221: failure of sign consistency (`eq:N-scons`) for
  $\max\{x_1, -x_1, x_1 + x_2\}$ and restoration after removing $x_1 + x_2$.
- Example `ex:nonunique` (`eq:nonunique`, Figure `fig:max_aff`): non-unique coordinate minimizers
  for $f(x_1, x_2) = \max\{x_1, x_2, -x_1 - x_2\}$ starting from $(1, 1)$, where the first
  coordinate step leaves $f$ unchanged at $1$ and the second reduces $f$ to $1/4$.
- Remark `rem:msgfree`: equivalence between variable updates in $x$ and message-free offset
  updates in $b' = Ax + b$.
- Example `ex:divergence` (`eq:example_divergence`) and its bounded-below extension
  $f' = \max\{f, 0\}$: unbounded decrease of $Ax^{(t)} + b$ by $(1, 1, 1, 1)$ per sweep when
  energy lower-boundedness does not hold.
- Example at line 387: $f' = \max\{f, 0\}$ is bounded below by $0$, yet Algorithm 1 still diverges.

## Main declarations

- `Papers.arxiv_2403_07004.not_signConsistent_exampleLine221`,
  `signConsistent_exampleLine221_reduced`: sign-consistency reduction example.
- `Papers.arxiv_2403_07004.nonuniqueExample_step0`, `nonuniqueExample_obj_step0_eq`,
  `nonuniqueExample_sweep`, `nonuniqueExample_obj_sweep_lt`: Example `ex:nonunique`.
- `Papers.arxiv_2403_07004.msgFree_affineValue_zero`, `msgFree_coordStep_residual`,
  `msgFree_coordSweep_residual`: Remark `rem:msgfree`.
- `Papers.arxiv_2403_07004.divergenceExample_sweep_zero`, `divergenceExample_iter_eq`,
  `not_isEnergyBounded_divergenceExample`, `boundedBelowDivergence_obj_nonneg`,
  `boundedBelowDivergence_iter_eq`: Example `ex:divergence` and bounded-below extension.

## Source correspondence

- `main.tex` (`arXiv:2403.07004v2`, Section 2):
  lines 221–223, Example `\ref{ex:nonunique}` (`\ref{eq:nonunique}`, Figure `\ref{fig:max_aff}`),
  Remark `\ref{rem:msgfree}`, Example `\ref{ex:divergence}` (`\ref{eq:example_divergence}`),
  and line 387.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2403_07004

open scoped Matrix

private lemma sup'_eq_singleton {α : Type*} {S : Finset α} (hS : S.Nonempty) (a : α)
    (h : S = {a}) (f : α → ℝ) : S.sup' hS f = f a := by
  subst h; simp

private lemma sup'_eq_pair {α : Type*} [DecidableEq α] {S : Finset α} (hS : S.Nonempty)
    (a b : α) (h : S = {a, b}) (f : α → ℝ) : S.sup' hS f = max (f a) (f b) := by
  subst h; simp [Finset.sup'_insert]

private lemma sup'_eq_triple {α : Type*} [DecidableEq α] {S : Finset α} (hS : S.Nonempty)
    (a b c : α) (h : S = {a, b, c}) (f : α → ℝ) :
    S.sup' hS f = max (f a) (max (f b) (f c)) := by
  subst h; simp [Finset.sup'_insert]

private lemma sup'_map_eq {α β : Type*} (S : Finset α) (hS : S.Nonempty) (T : Finset β)
    (hT : T.Nonempty) (e : α ↪ β) (hST : T = S.map e) (f : β → ℝ) (g : α → ℝ)
    (hfg : ∀ a, f (e a) = g a) : T.sup' hT f = S.sup' hS g := by
  subst hST
  rw [Finset.sup'_map]
  exact Finset.sup'_congr hS rfl fun a _ ↦ hfg a

private lemma sup'_add_const_eq {α : Type*} {S : Finset α} (hS : S.Nonempty)
    (f : α → ℝ) (c : ℝ) : S.sup' hS (fun i ↦ f i + c) = S.sup' hS f + c := by
  apply le_antisymm
  · refine Finset.sup'_le hS _ fun i hi ↦ add_le_add_left (Finset.le_sup' f hi) c
  · obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_mem_eq_sup' hS f
    rw [hmax]
    exact Finset.le_sup' (fun i ↦ f i + c) hi₀

public section

/-! ### Sign-Consistency Reduction Example (`main.tex`, lines 221–223) -/

/-- Matrix for `f(x₁, x₂) = max {x₁, -x₁, x₁ + x₂}` (`main.tex`, line 221). -/
def exampleLine221NonSCMatrix : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 1
    | 1, 0 => -1
    | 2, 0 => 1
    | 2, 1 => 1
    | _, _ => 0

/-- `max {x₁, -x₁, x₁ + x₂}` fails `SignConsistent` in column `x₂` (`j = 1`). -/
theorem not_signConsistent_exampleLine221 : ¬ SignConsistent exampleLine221NonSCMatrix := by
  intro hsc
  rw [signConsistent_def] at hsc
  rcases (hsc 1).1 with ⟨i, hi⟩
  fin_cases i <;> simp [exampleLine221NonSCMatrix] at hi
  norm_num at hi

/-- Reduced `2 × 1` matrix for `max {x₁, -x₁}` after omitting `x₁ + x₂` and variable `x₂`. -/
def exampleLine221ReducedMatrix : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i.1 = 0 then 1 else -1

/-- Removing `x₁ + x₂` and inactive `x₂` yields a sign-consistent system (`main.tex`, line 223). -/
theorem signConsistent_exampleLine221_reduced : SignConsistent exampleLine221ReducedMatrix := by
  rw [signConsistent_def]
  intro j
  fin_cases j
  refine ⟨⟨1, by simp [exampleLine221ReducedMatrix]⟩, ⟨0, by simp [exampleLine221ReducedMatrix]⟩⟩

/-! ### Non-Unique Minimizer Example (`ex:nonunique`, `eq:nonunique`, `fig:max_aff`) -/

/-- Matrix for `f(x₁, x₂) = max {x₁, x₂, -x₁ - x₂}` (`eq:nonunique`). -/
def nonuniqueExampleMatrix : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 1
    | 1, 1 => 1
    | 2, 0 => -1
    | 2, 1 => -1
    | _, _ => 0

/-- `nonuniqueExampleMatrix` satisfies `SignConsistent`. -/
theorem signConsistent_nonuniqueExample : SignConsistent nonuniqueExampleMatrix := by
  rw [signConsistent_def]
  intro j
  fin_cases j
  · refine ⟨⟨2, by simp [nonuniqueExampleMatrix]⟩, ⟨0, by simp [nonuniqueExampleMatrix]⟩⟩
  · refine ⟨⟨2, by simp [nonuniqueExampleMatrix]⟩, ⟨1, by simp [nonuniqueExampleMatrix]⟩⟩

/-- Starting from `(1, 1)`, updating `x₁` moves to `(-1/2, 1)` (`ex:nonunique`, line 277). -/
theorem nonuniqueExample_step0 :
    coordStep nonuniqueExampleMatrix 0 0 ![1, 1] = ![-1 / 2, 1] := by
  have hfp : IsCoordFixedPointAt nonuniqueExampleMatrix 0
      (Function.update (![1, 1] : Fin 2 → ℝ) 0 (-1 / 2)) 0 := by
    rw [isCoordFixedPointAt_def, negSlopeMax_eq_sup' signConsistent_nonuniqueExample,
      posSlopeMax_eq_sup' signConsistent_nonuniqueExample]
    have hneg : negSlopeFinset nonuniqueExampleMatrix 0 = {2} := by
      ext i; fin_cases i <;> simp [nonuniqueExampleMatrix]
    have hpos : posSlopeFinset nonuniqueExampleMatrix 0 = {0} := by
      ext i; fin_cases i <;> simp [nonuniqueExampleMatrix]
    rw [sup'_eq_singleton _ 2 hneg, sup'_eq_singleton _ 0 hpos]
    simp only [affineValue_apply, Fin.sum_univ_two, Pi.zero_apply, add_zero,
      nonuniqueExampleMatrix, Matrix.of_apply, Function.update_apply]
    norm_num
  have hmin := coordMin_eq_of_isCoordFixedPointAt signConsistent_nonuniqueExample 0 ![1, 1] 0 hfp
  rw [coordStep_def, ← hmin]
  ext i
  fin_cases i <;> simp

/-- The first update leaves `f(1, 1) = f(-1/2, 1) = 1` unchanged (`main.tex`, line 278). -/
theorem nonuniqueExample_obj_step0_eq :
    maxAffineObj nonuniqueExampleMatrix 0 (coordStep nonuniqueExampleMatrix 0 0 ![1, 1]) =
      maxAffineObj nonuniqueExampleMatrix 0 ![1, 1] := by
  rw [nonuniqueExample_step0]
  have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by
    ext i; fin_cases i <;> simp
  rw [maxAffineObj_def, maxAffineObj_def, sup'_eq_triple _ 0 1 2 huniv,
    sup'_eq_triple _ 0 1 2 huniv]
  simp only [affineValue_apply, Fin.sum_univ_two, Pi.zero_apply, add_zero,
    nonuniqueExampleMatrix, Matrix.of_apply]
  norm_num

/-- Completing the sweep from `(1, 1)` updates `x₂` to `1/4`, yielding `(-1/2, 1/4)`. -/
theorem nonuniqueExample_sweep :
    coordSweep nonuniqueExampleMatrix 0 ![1, 1] = ![-1 / 2, 1 / 4] := by
  have hstep1 : coordStep nonuniqueExampleMatrix 0 1 ![-1 / 2, 1] = ![-1 / 2, 1 / 4] := by
    have hfp : IsCoordFixedPointAt nonuniqueExampleMatrix 0
        (Function.update (![-1 / 2, 1] : Fin 2 → ℝ) 1 (1 / 4)) 1 := by
      rw [isCoordFixedPointAt_def, negSlopeMax_eq_sup' signConsistent_nonuniqueExample,
        posSlopeMax_eq_sup' signConsistent_nonuniqueExample]
      have hneg : negSlopeFinset nonuniqueExampleMatrix 1 = {2} := by
        ext i; fin_cases i <;> simp [nonuniqueExampleMatrix]
      have hpos : posSlopeFinset nonuniqueExampleMatrix 1 = {1} := by
        ext i; fin_cases i <;> simp [nonuniqueExampleMatrix]
      rw [sup'_eq_singleton _ 2 hneg, sup'_eq_singleton _ 1 hpos]
      simp only [affineValue_apply, Fin.sum_univ_two, Pi.zero_apply, add_zero,
        nonuniqueExampleMatrix, Matrix.of_apply, Function.update_apply]
      norm_num
    have hmin :=
      coordMin_eq_of_isCoordFixedPointAt signConsistent_nonuniqueExample 0 ![-1 / 2, 1] 1 hfp
    rw [coordStep_def, ← hmin]
    ext i
    fin_cases i <;> simp
  rw [coordSweep_def, coordSweepPrefix_succ, coordSweepPrefix_succ, coordSweepPrefix_zero]
  change coordStep nonuniqueExampleMatrix 0 1 (coordStep nonuniqueExampleMatrix 0 0 ![1, 1]) = _
  rw [nonuniqueExample_step0, hstep1]

/-- After one full sweep from `(1, 1)`, the objective strictly decreases from `1` to `1/4`. -/
theorem nonuniqueExample_obj_sweep_lt :
    maxAffineObj nonuniqueExampleMatrix 0 (coordSweep nonuniqueExampleMatrix 0 ![1, 1]) <
      maxAffineObj nonuniqueExampleMatrix 0 ![1, 1] := by
  rw [nonuniqueExample_sweep]
  have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by
    ext i; fin_cases i <;> simp
  rw [maxAffineObj_def, maxAffineObj_def, sup'_eq_triple _ 0 1 2 huniv,
    sup'_eq_triple _ 0 1 2 huniv]
  simp only [affineValue_apply, Fin.sum_univ_two, Pi.zero_apply, add_zero,
    nonuniqueExampleMatrix, Matrix.of_apply]
  norm_num

/-! ### Message-Free Offset Representation (`rem:msgfree`, `main.tex`, lines 324–329) -/

/-- Shifting offsets to `b' = A *ᵥ x + b` and resetting `x ↦ 0` preserves every affine component. -/
theorem msgFree_affineValue_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (x : Fin n → ℝ) :
    affineValue A (A *ᵥ x + b) 0 = affineValue A b x := by
  ext i
  simp [affineValue_apply, Matrix.mulVec, dotProduct]

/-- Updating `x` at coordinate `j` produces the same residual `A *ᵥ x' + b` as shifting
offsets to `b' = A *ᵥ x + b` and updating from `0`. -/
theorem msgFree_coordStep_residual {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : SignConsistent A) (b : Fin m → ℝ) (x : Fin n → ℝ) (j : Fin n) :
    A *ᵥ coordStep A (A *ᵥ x + b) j 0 + (A *ᵥ x + b) = A *ᵥ coordStep A b j x + b := by
  have hshift : ∀ t : ℝ,
      IsCoordFixedPointAt A (A *ᵥ x + b) (Function.update 0 j t) j ↔
        IsCoordFixedPointAt A b (Function.update x j (x j + t)) j := by
    intro t
    have haff : ∀ i : Fin m,
        affineValue A (A *ᵥ x + b) (Function.update 0 j t) i =
          affineValue A b (Function.update x j (x j + t)) i := by
      intro i
      simp only [affineValue_apply, Pi.add_apply, Matrix.mulVec, dotProduct,
        Function.update_apply, Pi.zero_apply]
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun k : Fin n ↦ A i k * (if k = j then t else 0)) (Finset.mem_univ j)
      have hsplit2 := Finset.add_sum_erase Finset.univ
        (fun k : Fin n ↦ A i k * (if k = j then x j + t else x k)) (Finset.mem_univ j)
      have hsplit3 := Finset.add_sum_erase Finset.univ
        (fun k : Fin n ↦ A i k * x k) (Finset.mem_univ j)
      have her1 : ∑ k ∈ Finset.univ.erase j, A i k * (if k = j then t else 0) = 0 := by
        apply Finset.sum_eq_zero; intro k hk
        simp [(Finset.mem_erase.mp hk).1]
      have her2 : ∑ k ∈ Finset.univ.erase j, A i k * (if k = j then x j + t else x k) =
          ∑ k ∈ Finset.univ.erase j, A i k * x k := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        simp [(Finset.mem_erase.mp hk).1]
      rw [← hsplit, ← hsplit2, ← hsplit3, her1, her2]
      simp only [↓reduceIte]
      ring
    simp only [isCoordFixedPointAt_def, negSlopeMax_eq_sup' hA, posSlopeMax_eq_sup' hA]
    simp_rw [haff]
  have hspec0 := coordMin_spec hA (A *ᵥ x + b) 0 j
  rw [coordStep_def] at hspec0
  have hmin_eq : x j + coordMin A (A *ᵥ x + b) 0 j = coordMin A b x j :=
    coordMin_eq_of_isCoordFixedPointAt hA b x j ((hshift _).mp hspec0)
  ext i
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, coordStep_def,
    Function.update_apply, Pi.zero_apply]
  have h1 := Finset.add_sum_erase Finset.univ
    (fun k : Fin n ↦ A i k * (if k = j then coordMin A (A *ᵥ x + b) 0 j else 0))
    (Finset.mem_univ j)
  have h2 := Finset.add_sum_erase Finset.univ
    (fun k : Fin n ↦ A i k * (if k = j then coordMin A b x j else x k)) (Finset.mem_univ j)
  have h3 := Finset.add_sum_erase Finset.univ
    (fun k : Fin n ↦ A i k * x k) (Finset.mem_univ j)
  have her1 : ∑ k ∈ Finset.univ.erase j,
      A i k * (if k = j then coordMin A (A *ᵥ x + b) 0 j else 0) = 0 := by
    apply Finset.sum_eq_zero; intro k hk; simp [(Finset.mem_erase.mp hk).1]
  have her2 : ∑ k ∈ Finset.univ.erase j,
      A i k * (if k = j then coordMin A b x j else x k) =
      ∑ k ∈ Finset.univ.erase j, A i k * x k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_; simp [(Finset.mem_erase.mp hk).1]
  rw [← h1, ← h2, ← h3, her1, her2]
  simp only [↓reduceIte, ← hmin_eq]
  ring

/-- Message-free sweep equivalence (`rem:msgfree`): sweeping from `0` with offsets `A *ᵥ x + b`
produces the exact same affine vector `A *ᵥ x' + b` as sweeping `x` with offsets `b`. -/
theorem msgFree_coordSweep_residual {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : SignConsistent A) (b : Fin m → ℝ) (x : Fin n → ℝ) :
    A *ᵥ coordSweep A (A *ᵥ x + b) 0 + (A *ᵥ x + b) = A *ᵥ coordSweep A b x + b := by
  have hpref : ∀ (k : ℕ) (hk : k ≤ n),
      A *ᵥ coordSweepPrefix A (A *ᵥ x + b) k hk 0 + (A *ᵥ x + b) =
        A *ᵥ coordSweepPrefix A b k hk x + b := by
    intro k hk
    induction k with
    | zero =>
      simp only [coordSweepPrefix_zero]
      ext i; simp [Matrix.mulVec, dotProduct]
    | succ k ih =>
      simp only [coordSweepPrefix_succ]
      rw [← msgFree_coordStep_residual hA (A *ᵥ x + b) _ ⟨k, hk⟩,
        ← msgFree_coordStep_residual hA b _ ⟨k, hk⟩, ih (Nat.le_of_lt hk)]
  rw [coordSweep_def, coordSweep_def]
  exact hpref n le_rfl

/-! ### Unbounded Divergence Examples (`ex:divergence`, `eq:example_divergence`, line 387) -/

/-- Matrix for `f(x₁, x₂, x₃) = max {x₁ - x₂ - x₃, x₁ + 4, x₁ + x₂ + x₃, -x₁ + x₂ + 2}`. -/
def divergenceExampleMatrix : Matrix (Fin 4) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 1
    | 0, 1 => -1
    | 0, 2 => -1
    | 1, 0 => 1
    | 2, 0 => 1
    | 2, 1 => 1
    | 2, 2 => 1
    | 3, 0 => -1
    | 3, 1 => 1
    | _, _ => 0

/-- Offset vector `(0, 4, 0, 2)` for Example `ex:divergence`. -/
def divergenceExampleOffset : Fin 4 → ℝ := ![0, 4, 0, 2]

/-- `divergenceExampleMatrix` satisfies `SignConsistent`. -/
theorem signConsistent_divergenceExample : SignConsistent divergenceExampleMatrix := by
  rw [signConsistent_def]
  intro j
  fin_cases j
  · refine ⟨⟨3, by simp [divergenceExampleMatrix]⟩, ⟨0, by simp [divergenceExampleMatrix]⟩⟩
  · refine ⟨⟨0, by simp [divergenceExampleMatrix]⟩, ⟨2, by simp [divergenceExampleMatrix]⟩⟩
  · refine ⟨⟨0, by simp [divergenceExampleMatrix]⟩, ⟨2, by simp [divergenceExampleMatrix]⟩⟩

/-- One outer sweep of Algorithm 1 on `ex:divergence` from `(0, 0, 0)` yields `(-1, -2, 2)`. -/
theorem divergenceExample_sweep_zero :
    coordSweep divergenceExampleMatrix divergenceExampleOffset ![0, 0, 0] = ![-1, -2, 2] := by
  have h0 : coordStep divergenceExampleMatrix divergenceExampleOffset 0 ![0, 0, 0] =
      ![-1, 0, 0] := by
    have hfp : IsCoordFixedPointAt divergenceExampleMatrix divergenceExampleOffset
        (Function.update (![0, 0, 0] : Fin 3 → ℝ) 0 (-1)) 0 := by
      rw [isCoordFixedPointAt_def, negSlopeMax_eq_sup' signConsistent_divergenceExample,
        posSlopeMax_eq_sup' signConsistent_divergenceExample]
      have hneg : negSlopeFinset divergenceExampleMatrix 0 = {3} := by
        ext i; fin_cases i <;> simp [divergenceExampleMatrix]
      have hpos : posSlopeFinset divergenceExampleMatrix 0 = {0, 1, 2} := by
        ext i; fin_cases i <;> simp [divergenceExampleMatrix]
      rw [sup'_eq_singleton _ 3 hneg, sup'_eq_triple _ 0 1 2 hpos]
      simp only [affineValue_apply, Fin.sum_univ_three, divergenceExampleMatrix,
        divergenceExampleOffset, Matrix.of_apply, Function.update_apply]
      norm_num
    have hmin := coordMin_eq_of_isCoordFixedPointAt signConsistent_divergenceExample
      divergenceExampleOffset ![0, 0, 0] 0 hfp
    rw [coordStep_def, ← hmin]
    ext i; fin_cases i <;> simp
  have h1 : coordStep divergenceExampleMatrix divergenceExampleOffset 1 ![-1, 0, 0] =
      ![-1, -2, 0] := by
    have hfp : IsCoordFixedPointAt divergenceExampleMatrix divergenceExampleOffset
        (Function.update (![-1, 0, 0] : Fin 3 → ℝ) 1 (-2)) 1 := by
      rw [isCoordFixedPointAt_def, negSlopeMax_eq_sup' signConsistent_divergenceExample,
        posSlopeMax_eq_sup' signConsistent_divergenceExample]
      have hneg : negSlopeFinset divergenceExampleMatrix 1 = {0} := by
        ext i; fin_cases i <;> simp [divergenceExampleMatrix]
      have hpos : posSlopeFinset divergenceExampleMatrix 1 = {2, 3} := by
        ext i; fin_cases i <;> simp [divergenceExampleMatrix]
      rw [sup'_eq_singleton _ 0 hneg, sup'_eq_pair _ 2 3 hpos]
      simp only [affineValue_apply, Fin.sum_univ_three, divergenceExampleMatrix,
        divergenceExampleOffset, Matrix.of_apply, Function.update_apply]
      norm_num
    have hmin := coordMin_eq_of_isCoordFixedPointAt signConsistent_divergenceExample
      divergenceExampleOffset ![-1, 0, 0] 1 hfp
    rw [coordStep_def, ← hmin]
    ext i; fin_cases i <;> simp
  have h2 : coordStep divergenceExampleMatrix divergenceExampleOffset 2 ![-1, -2, 0] =
      ![-1, -2, 2] := by
    have hfp : IsCoordFixedPointAt divergenceExampleMatrix divergenceExampleOffset
        (Function.update (![-1, -2, 0] : Fin 3 → ℝ) 2 2) 2 := by
      rw [isCoordFixedPointAt_def, negSlopeMax_eq_sup' signConsistent_divergenceExample,
        posSlopeMax_eq_sup' signConsistent_divergenceExample]
      have hneg : negSlopeFinset divergenceExampleMatrix 2 = {0} := by
        ext i; fin_cases i <;> simp [divergenceExampleMatrix]
      have hpos : posSlopeFinset divergenceExampleMatrix 2 = {2} := by
        ext i; fin_cases i <;> simp [divergenceExampleMatrix]
      rw [sup'_eq_singleton _ 0 hneg, sup'_eq_singleton _ 2 hpos]
      simp only [affineValue_apply, Fin.sum_univ_three, divergenceExampleMatrix,
        divergenceExampleOffset, Matrix.of_apply, Function.update_apply]
      norm_num
    have hmin := coordMin_eq_of_isCoordFixedPointAt signConsistent_divergenceExample
      divergenceExampleOffset ![-1, -2, 0] 2 hfp
    rw [coordStep_def, ← hmin]
    ext i; fin_cases i <;> simp
  rw [coordSweep_def, coordSweepPrefix_succ, coordSweepPrefix_succ, coordSweepPrefix_succ,
    coordSweepPrefix_zero]
  change coordStep divergenceExampleMatrix divergenceExampleOffset 2
    (coordStep divergenceExampleMatrix divergenceExampleOffset 1
      (coordStep divergenceExampleMatrix divergenceExampleOffset 0 ![0, 0, 0])) = _
  rw [h0, h1, h2]

/-- After `t` sweeps on `ex:divergence` from `(0, 0, 0)`, the iterate is `(-t, -2t, 2t)` and
every affine component decreases by `t`. -/
theorem divergenceExample_iter_eq (t : ℕ) :
    coordDescentIter divergenceExampleMatrix divergenceExampleOffset ![0, 0, 0] t =
      ![-(t : ℝ), -2 * (t : ℝ), 2 * (t : ℝ)] := by
  have hshift : ∀ (u : Fin 3 → ℝ) (c : ℝ),
      coordSweep divergenceExampleMatrix (divergenceExampleOffset + fun _ ↦ c) u =
        coordSweep divergenceExampleMatrix divergenceExampleOffset u := by
    intro u c
    have hstep : ∀ (j : Fin 3) (v : Fin 3 → ℝ),
        coordStep divergenceExampleMatrix (divergenceExampleOffset + fun _ ↦ c) j v =
          coordStep divergenceExampleMatrix divergenceExampleOffset j v := by
      intro j v
      have hfp : IsCoordFixedPointAt divergenceExampleMatrix
          (divergenceExampleOffset + fun _ ↦ c)
          (Function.update v j
            (coordMin divergenceExampleMatrix divergenceExampleOffset v j)) j := by
        have h0 := coordMin_spec signConsistent_divergenceExample divergenceExampleOffset v j
        rw [coordStep_def] at h0
        simp only [isCoordFixedPointAt_def, negSlopeMax_eq_sup' signConsistent_divergenceExample,
          posSlopeMax_eq_sup' signConsistent_divergenceExample] at h0 ⊢
        have haff : ∀ i : Fin 4,
            affineValue divergenceExampleMatrix (divergenceExampleOffset + fun _ ↦ c)
              (Function.update v j
                (coordMin divergenceExampleMatrix divergenceExampleOffset v j)) i =
            affineValue divergenceExampleMatrix divergenceExampleOffset
              (Function.update v j
                (coordMin divergenceExampleMatrix divergenceExampleOffset v j)) i + c := by
          intro i; simp [affineValue_apply]; ring
        simp_rw [haff]
        rw [sup'_add_const_eq, sup'_add_const_eq, h0]
      have hmin := coordMin_eq_of_isCoordFixedPointAt signConsistent_divergenceExample
        (divergenceExampleOffset + fun _ ↦ c) v j hfp
      rw [coordStep_def, coordStep_def, ← hmin]
    rw [coordSweep_def, coordSweep_def, coordSweepPrefix_succ, coordSweepPrefix_succ,
      coordSweepPrefix_succ, coordSweepPrefix_zero, coordSweepPrefix_succ, coordSweepPrefix_succ,
      coordSweepPrefix_succ, coordSweepPrefix_zero]
    rw [hstep, hstep, hstep]
  have hzero : (![0, 0, 0] : Fin 3 → ℝ) = 0 := by
    ext i; fin_cases i <;> simp
  induction t with
  | zero =>
    rw [coordDescentIter_zero]
    ext i; fin_cases i <;> simp
  | succ t ih =>
    rw [coordDescentIter_succ, ih]
    have hmul : divergenceExampleMatrix *ᵥ (![-(t : ℝ), -2 * (t : ℝ), 2 * (t : ℝ)] : Fin 3 → ℝ) +
        divergenceExampleOffset = divergenceExampleOffset + fun _ ↦ -(t : ℝ) := by
      ext i; fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, divergenceExampleMatrix,
          divergenceExampleOffset] <;> ring
    have hmsg := msgFree_coordSweep_residual signConsistent_divergenceExample
      divergenceExampleOffset (![-(t : ℝ), -2 * (t : ℝ), 2 * (t : ℝ)] : Fin 3 → ℝ)
    rw [hmul, hshift, ← hzero, divergenceExample_sweep_zero] at hmsg
    have h0_res : divergenceExampleMatrix *ᵥ (![-1, -2, 2] : Fin 3 → ℝ) +
        divergenceExampleOffset = divergenceExampleOffset + fun _ ↦ (-1 : ℝ) := by
      ext i; fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, divergenceExampleMatrix,
          divergenceExampleOffset] <;> norm_num
    rw [← add_assoc, h0_res] at hmsg
    let z := coordSweep divergenceExampleMatrix divergenceExampleOffset
      (![-(t : ℝ), -2 * (t : ℝ), 2 * (t : ℝ)] : Fin 3 → ℝ)
    have hdiff : ∀ i : Fin 4,
        (divergenceExampleMatrix *ᵥ z + divergenceExampleOffset) i =
        (divergenceExampleMatrix *ᵥ
          (![-((t + 1 : ℕ) : ℝ), -2 * ((t + 1 : ℕ) : ℝ), 2 * ((t + 1 : ℕ) : ℝ)] : Fin 3 → ℝ) +
          divergenceExampleOffset) i := by
      intro i
      change (divergenceExampleMatrix *ᵥ coordSweep divergenceExampleMatrix divergenceExampleOffset
        (![-(t : ℝ), -2 * (t : ℝ), 2 * (t : ℝ)] : Fin 3 → ℝ) + divergenceExampleOffset) i = _
      rw [← congr_fun hmsg i]
      fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, divergenceExampleMatrix,
          divergenceExampleOffset] <;> ring
    have he1 := hdiff 1
    have he2 := hdiff 2
    have he3 := hdiff 3
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      divergenceExampleMatrix, divergenceExampleOffset, Matrix.of_apply] at he1 he2 he3
    norm_num at he1 he2 he3
    change z = _
    ext i; fin_cases i <;> (simp; linarith)

/-- On `ex:divergence`, the lexicographic energy diverges to `-∞` (`¬ IsEnergyBounded`). -/
theorem not_isEnergyBounded_divergenceExample :
    ¬ IsEnergyBounded divergenceExampleMatrix divergenceExampleOffset ![0, 0, 0] := by
  rw [isEnergyBounded_def]
  push Not
  intro B
  let k : ℝ := 1 + maxSlope divergenceExampleMatrix / minNonzeroSlope divergenceExampleMatrix
  have hk_gt1 : 1 < k := by
    have hc := minNonzeroSlope_pos divergenceExampleMatrix
    have hle := minNonzeroSlope_le_maxSlope signConsistent_divergenceExample
    dsimp [k]; rw [lt_add_iff_pos_right]; exact div_pos (lt_of_lt_of_le hc hle) hc
  have hsum_pos : 0 < ∑ i : Fin 4, k ^ ((i : ℕ) + 1) := by
    refine Finset.sum_pos (fun i _ ↦ pow_pos (lt_trans zero_lt_one hk_gt1) _) Finset.univ_nonempty
  obtain ⟨t, ht⟩ := exists_nat_gt ((4 * ∑ i : Fin 4, k ^ ((i : ℕ) + 1) - B) /
    (∑ i : Fin 4, k ^ ((i : ℕ) + 1)))
  refine ⟨t, ?_⟩
  rw [divergenceExample_iter_eq]
  have hval : ∀ i : Fin 4,
      (divergenceExampleMatrix *ᵥ (![-(t : ℝ), -2 * (t : ℝ), 2 * (t : ℝ)] : Fin 3 → ℝ) +
        divergenceExampleOffset) i ≤ 4 - (t : ℝ) := by
    intro i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, divergenceExampleMatrix,
        divergenceExampleOffset]; linarith
  have hub : lexExpEnergy k
      (divergenceExampleMatrix *ᵥ (![-(t : ℝ), -2 * (t : ℝ), 2 * (t : ℝ)] : Fin 3 → ℝ) +
        divergenceExampleOffset) ≤
      (4 - (t : ℝ)) * ∑ i : Fin 4, k ^ ((i : ℕ) + 1) := by
    rw [lexExpEnergy_def]
    refine Finset.sup'_le _ _ fun σ _ ↦ ?_
    rw [lexExpEnergyPerm_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hval (σ i))
      (pow_nonneg (le_of_lt (lt_trans zero_lt_one hk_gt1)) _)
  rw [sub_mul] at hub
  have ht_mul : 4 * (∑ i : Fin 4, k ^ ((i : ℕ) + 1)) - B <
      (t : ℝ) * (∑ i : Fin 4, k ^ ((i : ℕ) + 1)) :=
    (div_lt_iff₀ hsum_pos).mp ht
  dsimp only [k] at hub ht_mul
  linarith [hub, ht_mul]

/-- Matrix for `f'(x₁, x₂, x₃) = max {f(x₁, x₂, x₃), 0}` (`main.tex`, line 387), appending an
all-zero 5th row to `divergenceExampleMatrix`. -/
def boundedBelowDivergenceMatrix : Matrix (Fin 5) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if h : i.1 < 4 then divergenceExampleMatrix ⟨i.1, h⟩ j else 0

/-- Offset vector `(0, 4, 0, 2, 0)` for `f'(x₁, x₂, x₃) = max {f(x₁, x₂, x₃), 0}`. -/
def boundedBelowDivergenceOffset : Fin 5 → ℝ := ![0, 4, 0, 2, 0]

/-- `boundedBelowDivergenceMatrix` still satisfies `SignConsistent`. -/
theorem signConsistent_boundedBelowDivergence : SignConsistent boundedBelowDivergenceMatrix := by
  have hsc := signConsistent_divergenceExample
  rw [signConsistent_def] at hsc ⊢
  intro j
  rcases (hsc j).1 with ⟨i1, hi1⟩
  rcases (hsc j).2 with ⟨i2, hi2⟩
  refine ⟨⟨⟨i1.1, Nat.lt_succ_of_lt i1.isLt⟩, ?_⟩, ⟨⟨i2.1, Nat.lt_succ_of_lt i2.isLt⟩, ?_⟩⟩
  · simp [boundedBelowDivergenceMatrix, i1.isLt, hi1]
  · simp [boundedBelowDivergenceMatrix, i2.isLt, hi2]

/-- `f'(x) = max {f(x), 0}` is bounded below by `0` everywhere (`main.tex`, line 387). -/
theorem boundedBelowDivergence_obj_nonneg (x : Fin 3 → ℝ) :
    0 ≤ maxAffineObj boundedBelowDivergenceMatrix boundedBelowDivergenceOffset x := by
  have h4 :=
    affineValue_le_maxAffineObj boundedBelowDivergenceMatrix boundedBelowDivergenceOffset x 4
  have hz : affineValue boundedBelowDivergenceMatrix boundedBelowDivergenceOffset x 4 = 0 := by
    simp [affineValue_apply, boundedBelowDivergenceMatrix, boundedBelowDivergenceOffset]
  linarith

/-- Because the 5th row has zero slope in every variable, Algorithm 1 produces the exact same
diverging iterates `(-t, -2t, 2t)` on `f'` as on `f` (`main.tex`, line 387). -/
theorem boundedBelowDivergence_iter_eq (t : ℕ) :
    coordDescentIter boundedBelowDivergenceMatrix boundedBelowDivergenceOffset ![0, 0, 0] t =
      ![-(t : ℝ), -2 * (t : ℝ), 2 * (t : ℝ)] := by
  have hstep_eq : ∀ (j : Fin 3) (v : Fin 3 → ℝ),
      coordStep boundedBelowDivergenceMatrix boundedBelowDivergenceOffset j v =
        coordStep divergenceExampleMatrix divergenceExampleOffset j v := by
    intro j v
    have hfp : IsCoordFixedPointAt boundedBelowDivergenceMatrix boundedBelowDivergenceOffset
        (Function.update v j (coordMin divergenceExampleMatrix divergenceExampleOffset v j)) j := by
      have h0 := coordMin_spec signConsistent_divergenceExample divergenceExampleOffset v j
      rw [coordStep_def] at h0
      simp only [isCoordFixedPointAt_def, negSlopeMax_eq_sup' signConsistent_boundedBelowDivergence,
        posSlopeMax_eq_sup' signConsistent_boundedBelowDivergence,
        negSlopeMax_eq_sup' signConsistent_divergenceExample,
        posSlopeMax_eq_sup' signConsistent_divergenceExample] at h0 ⊢
      let emb : Fin 4 ↪ Fin 5 :=
        ⟨fun i : Fin 4 ↦ ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩, fun a b h ↦ by
          ext; exact Fin.mk.inj h⟩
      have hneg : negSlopeFinset boundedBelowDivergenceMatrix j =
          (negSlopeFinset divergenceExampleMatrix j).map emb := by
        ext i
        simp only [mem_negSlopeFinset, Finset.mem_map]
        constructor
        · intro hi
          by_cases hlt : i.1 < 4
          · refine ⟨⟨i.1, hlt⟩, ?_, by ext; rfl⟩
            simpa [boundedBelowDivergenceMatrix, hlt] using hi
          · simp [boundedBelowDivergenceMatrix, hlt] at hi
        · rintro ⟨a, ha, rfl⟩
          change (if h : a.1 < 4 then divergenceExampleMatrix ⟨a.1, h⟩ j else 0) < 0
          simp [a.isLt, ha]
      have hpos : posSlopeFinset boundedBelowDivergenceMatrix j =
          (posSlopeFinset divergenceExampleMatrix j).map emb := by
        ext i
        simp only [mem_posSlopeFinset, Finset.mem_map]
        constructor
        · intro hi
          by_cases hlt : i.1 < 4
          · refine ⟨⟨i.1, hlt⟩, ?_, by ext; rfl⟩
            simpa [boundedBelowDivergenceMatrix, hlt] using hi
          · simp [boundedBelowDivergenceMatrix, hlt] at hi
        · rintro ⟨a, ha, rfl⟩
          change 0 < (if h : a.1 < 4 then divergenceExampleMatrix ⟨a.1, h⟩ j else 0)
          simp [a.isLt, ha]
      have haff : ∀ i : Fin 4,
          affineValue boundedBelowDivergenceMatrix boundedBelowDivergenceOffset
            (Function.update v j
              (coordMin divergenceExampleMatrix divergenceExampleOffset v j)) (emb i) =
          affineValue divergenceExampleMatrix divergenceExampleOffset
            (Function.update v j
              (coordMin divergenceExampleMatrix divergenceExampleOffset v j)) i := by
        intro i
        change affineValue boundedBelowDivergenceMatrix boundedBelowDivergenceOffset
          (Function.update v j (coordMin divergenceExampleMatrix divergenceExampleOffset v j))
          ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩ = _
        fin_cases i <;>
          simp [affineValue_apply, Fin.sum_univ_three, boundedBelowDivergenceMatrix,
            boundedBelowDivergenceOffset, divergenceExampleMatrix, divergenceExampleOffset]
      have hsup_neg := sup'_map_eq _
        (signConsistent_divergenceExample.negSlopeFinset_nonempty j) _
        (signConsistent_boundedBelowDivergence.negSlopeFinset_nonempty j) emb hneg _ _ haff
      have hsup_pos := sup'_map_eq _
        (signConsistent_divergenceExample.posSlopeFinset_nonempty j) _
        (signConsistent_boundedBelowDivergence.posSlopeFinset_nonempty j) emb hpos _ _ haff
      rw [hsup_neg, hsup_pos, h0]
    have hmin := coordMin_eq_of_isCoordFixedPointAt signConsistent_boundedBelowDivergence
      boundedBelowDivergenceOffset v j hfp
    simp [coordStep_def, ← hmin]
  have hsweep_eq : ∀ v : Fin 3 → ℝ,
      coordSweep boundedBelowDivergenceMatrix boundedBelowDivergenceOffset v =
        coordSweep divergenceExampleMatrix divergenceExampleOffset v := by
    intro v
    rw [coordSweep_def, coordSweep_def, coordSweepPrefix_succ, coordSweepPrefix_succ,
      coordSweepPrefix_succ, coordSweepPrefix_zero, coordSweepPrefix_succ, coordSweepPrefix_succ,
      coordSweepPrefix_succ, coordSweepPrefix_zero]
    rw [hstep_eq, hstep_eq, hstep_eq]
  have hiter : ∀ s : ℕ,
      coordDescentIter boundedBelowDivergenceMatrix boundedBelowDivergenceOffset ![0, 0, 0] s =
        coordDescentIter divergenceExampleMatrix divergenceExampleOffset ![0, 0, 0] s := by
    intro s
    induction s with
    | zero => rw [coordDescentIter_zero, coordDescentIter_zero]
    | succ s ih => rw [coordDescentIter_succ, coordDescentIter_succ, ih, hsweep_eq]
  rw [hiter, divergenceExample_iter_eq]

end

end Papers.arxiv_2403_07004
