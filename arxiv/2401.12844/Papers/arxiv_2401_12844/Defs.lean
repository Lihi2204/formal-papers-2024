module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jochem Hoogendijk, Ivan Kryven, Camillo
   Schenone, "Gelation and localization in multicomponent coagulation with multiplicative kernel
   through branching processes", arXiv:2401.12844 (v1), https://arxiv.org/abs/2401.12844.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import PaperLib.LinearAlgebra.Matrix.PerronReducible

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Multicomponent Smoluchowski Coagulation: Definitions and Reduced System

Foundational definitions and global well-posedness of the reduced multicomponent Smoluchowski
coagulation system with multiplicative bilinear kernel $K(\mathbf{k}, \mathbf{l}) =
\mathbf{k}^T A \mathbf{l}$, monodisperse initial data, generating functions, the associated
multidimensional inviscid Burgers-type PDE, critical gelation time via the Perron–Frobenius root,
and the localization rate function.

## Main declarations

* `Papers.«arxiv-2401.12844».clusterSize`, `Papers.«arxiv-2401.12844».clusterBox`: total cluster
  size $\lvert \mathbf{n} \rvert = \sum_i n_i$ and finite sub-cluster index boxes.
* `Papers.«arxiv-2401.12844».coagKernel`: bilinear multiplicative coagulation kernel
  $K(\mathbf{k}, \mathbf{l}) = \mathbf{k}^T A \mathbf{l}$.
* `Papers.«arxiv-2401.12844».monodisperseInit`, `Papers.«arxiv-2401.12844».totalMassVec`:
  monodisperse initial distribution concentrated on standard basis vectors and total mass vector.
* `Papers.«arxiv-2401.12844».IsSmoluchowskiSolution`,
  `Papers.«arxiv-2401.12844».IsReducedSmoluchowskiSolution`,
  `Papers.«arxiv-2401.12844».IsGelationTime`: full and reduced multicomponent Smoluchowski
  equations and gelation time predicate with uniqueness.
* `Papers.«arxiv-2401.12844».coagGF`, `Papers.«arxiv-2401.12844».coagGFVec`,
  `Papers.«arxiv-2401.12844».SolvesCoagulationPDE`,
  `Papers.«arxiv-2401.12844».criticalGelationTime`,
  `Papers.«arxiv-2401.12844».localizationRate`, `Papers.«arxiv-2401.12844».probSimplex`:
  generating function transforms, PDE predicate, Perron-root critical gelation time, and
  localization rate function on the probability simplex.
* `Papers.«arxiv-2401.12844».reducedSmoluchowskiSol`,
  `Papers.«arxiv-2401.12844».isReducedSmoluchowskiSolution_reducedSmoluchowskiSol`,
  `Papers.«arxiv-2401.12844».eq_reducedSmoluchowskiSol`: global existence, nonnegativity,
  continuity, and uniqueness of solutions to the reduced multicomponent Smoluchowski equation.

## Source correspondence

Corresponds to `multicomponent_smoluchowski_through_pde.tex`
(`arXiv:2401.12844v1`), Section 1 (Eq. (1.2)) and Section 2
(Eq. (2.2), Eq. (2.3), Eq. (2.4), Eq. (2.5), and Corollary 2.6).
-/

public section

noncomputable section

open Filter MeasureTheory Real
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2401_12844

/-! ### 1. Multi-index Sizes, Sub-cluster Boxes, and Coagulation Kernel -/

section BasicDefs

/-- Total cluster size $\lvert \mathbf{n} \rvert = \sum_{i=1}^m n_i$ for
$\mathbf{n} \in \mathbb{N}_0^m$. -/
def clusterSize {m : ℕ} (n : Fin m → ℕ) : ℕ :=
  ∑ i : Fin m, n i

theorem clusterSize_def {m : ℕ} (n : Fin m → ℕ) :
    clusterSize n = ∑ i : Fin m, n i := (rfl)

theorem clusterSize_apply {m : ℕ} (n : Fin m → ℕ) :
    clusterSize n = ∑ i : Fin m, n i := (rfl)

@[simp]
theorem clusterSize_zero {m : ℕ} : clusterSize (0 : Fin m → ℕ) = 0 := by
  simp [clusterSize_apply]

@[simp]
theorem clusterSize_single {m : ℕ} [DecidableEq (Fin m)] (i : Fin m) (c : ℕ) :
    clusterSize (Pi.single i c) = c := by
  simp [clusterSize_apply]

theorem clusterSize_eq_zero_iff {m : ℕ} {n : Fin m → ℕ} :
    clusterSize n = 0 ↔ n = 0 := by
  simp [clusterSize_apply, funext_iff]

theorem clusterSize_add {m : ℕ} (k l : Fin m → ℕ) :
    clusterSize (k + l) = clusterSize k + clusterSize l := by
  simp [clusterSize_apply, Finset.sum_add_distrib]

/-- Finite box of multi-indices $\mathbf{k} \in \mathbb{N}_0^m$ bounded componentwise by
$\mathbf{n}$. -/
def clusterBox {m : ℕ} (n : Fin m → ℕ) : Finset (Fin m → ℕ) :=
  Fintype.piFinset fun i ↦ Finset.range (n i + 1)

theorem clusterBox_def {m : ℕ} (n : Fin m → ℕ) :
    clusterBox n = Fintype.piFinset fun i ↦ Finset.range (n i + 1) := (rfl)

@[simp]
theorem mem_clusterBox_iff {m : ℕ} {n k : Fin m → ℕ} :
    k ∈ clusterBox n ↔ ∀ i : Fin m, k i ≤ n i := by
  simp [clusterBox_def]

theorem add_sub_of_mem_clusterBox {m : ℕ} {n k : Fin m → ℕ} (hk : k ∈ clusterBox n) :
    k + (n - k) = n := by
  ext i
  exact Nat.add_sub_of_le (mem_clusterBox_iff.mp hk i)

theorem sub_add_of_mem_clusterBox {m : ℕ} {n k : Fin m → ℕ} (hk : k ∈ clusterBox n) :
    (n - k) + k = n := by
  rw [add_comm]
  exact add_sub_of_mem_clusterBox hk

theorem sub_mem_clusterBox {m : ℕ} {n k : Fin m → ℕ} (_hk : k ∈ clusterBox n) :
    n - k ∈ clusterBox n := by
  rw [mem_clusterBox_iff]
  intro i
  exact Nat.sub_le (n i) (k i)

theorem clusterSize_lt_of_mem_clusterBox {m : ℕ} {n k : Fin m → ℕ}
    (hk : k ∈ clusterBox n) (hne : k ≠ n) :
    clusterSize k < clusterSize n := by
  have hle : ∀ i : Fin m, k i ≤ n i := mem_clusterBox_iff.mp hk
  have hex : ∃ i : Fin m, k i < n i := by
    by_contra! hall
    exact hne (funext fun i ↦ le_antisymm (hle i) (hall i))
  exact Finset.sum_lt_sum (fun i _ ↦ hle i) (let ⟨i, hi⟩ := hex; ⟨i, Finset.mem_univ i, hi⟩)

theorem clusterSize_sub_lt_of_mem_clusterBox {m : ℕ} {n k : Fin m → ℕ}
    (hk : k ∈ clusterBox n) (hk0 : k ≠ 0) :
    clusterSize (n - k) < clusterSize n := by
  refine clusterSize_lt_of_mem_clusterBox (sub_mem_clusterBox hk) ?_
  intro hsub
  apply hk0
  have hadd := add_sub_of_mem_clusterBox hk
  rw [hsub] at hadd
  ext i
  have hle : k i ≤ n i := mem_clusterBox_iff.mp hk i
  have hi := congr_fun hadd i
  simp only [Pi.add_apply] at hi
  have h0 : (0 : Fin m → ℕ) i = 0 := rfl
  omega

/-- Bilinear multiplicative coagulation kernel $K(\mathbf{k}, \mathbf{l}) =
\mathbf{k}^T A \mathbf{l}$ associated with an $m \times m$ matrix $A$. -/
def coagKernel {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (k l : Fin m → ℕ) : ℝ :=
  dotProduct (fun i ↦ (k i : ℝ)) (A *ᵥ fun j ↦ (l j : ℝ))

theorem coagKernel_def {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (k l : Fin m → ℕ) :
    coagKernel A k l = dotProduct (fun i ↦ (k i : ℝ)) (A *ᵥ fun j ↦ (l j : ℝ)) := (rfl)

theorem coagKernel_apply {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (k l : Fin m → ℕ) :
    coagKernel A k l = ∑ i : Fin m, ∑ j : Fin m, (k i : ℝ) * A i j * (l j : ℝ) := by
  simp [coagKernel_def, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]

@[simp]
theorem coagKernel_zero_left {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (l : Fin m → ℕ) :
    coagKernel A 0 l = 0 := by
  simp [coagKernel_apply]

@[simp]
theorem coagKernel_zero_right {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (k : Fin m → ℕ) :
    coagKernel A k 0 = 0 := by
  simp [coagKernel_apply]

theorem coagKernel_nonneg {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (k l : Fin m → ℕ) :
    0 ≤ coagKernel A k l := by
  rw [coagKernel_apply]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hA i j)) (Nat.cast_nonneg _)

theorem coagKernel_symm {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsSymm) (k l : Fin m → ℕ) :
    coagKernel A k l = coagKernel A l k := by
  rw [coagKernel_apply, coagKernel_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hA.apply i j]
  ring

@[simp]
theorem coagKernel_single_left {m : ℕ} [DecidableEq (Fin m)]
    (A : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) (l : Fin m → ℕ) :
    coagKernel A (Pi.single i 1) l = ∑ j : Fin m, A i j * (l j : ℝ) := by
  rw [coagKernel_apply, Finset.sum_eq_single i]
  · simp
  · intro i' _ hi'
    simp [Pi.single_eq_of_ne hi']
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

@[simp]
theorem coagKernel_single_right {m : ℕ} [DecidableEq (Fin m)]
    (A : Matrix (Fin m) (Fin m) ℝ) (k : Fin m → ℕ) (j : Fin m) :
    coagKernel A k (Pi.single j 1) = ∑ i : Fin m, (k i : ℝ) * A i j := by
  rw [coagKernel_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single j]
  · simp
  · intro j' _ hj'
    simp [Pi.single_eq_of_ne hj']
  · intro hj
    exact (hj (Finset.mem_univ j)).elim

/-- Monodisperse initial distribution concentrated on the unit basis vectors $\mathbf{e}_i$
with weights $p_i$. -/
def monodisperseInit {m : ℕ} [DecidableEq (Fin m)] (p : Fin m → ℝ) (n : Fin m → ℕ) : ℝ :=
  ∑ i : Fin m, if n = Pi.single i 1 then p i else 0

theorem monodisperseInit_def {m : ℕ} [DecidableEq (Fin m)] (p : Fin m → ℝ) (n : Fin m → ℕ) :
    monodisperseInit p n = ∑ i : Fin m, if n = Pi.single i 1 then p i else 0 := (rfl)

@[simp]
theorem monodisperseInit_single {m : ℕ} [DecidableEq (Fin m)] (p : Fin m → ℝ) (i : Fin m) :
    monodisperseInit p (Pi.single i (1 : ℕ)) = p i := by
  rw [monodisperseInit_def, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have hne : (Pi.single i (1 : ℕ) : Fin m → ℕ) ≠ Pi.single j 1 := by
      intro heq
      have := congr_fun heq i
      simp [Pi.single_eq_of_ne hji.symm] at this
    simp [hne]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

theorem monodisperseInit_of_ne {m : ℕ} [DecidableEq (Fin m)] {p : Fin m → ℝ}
    {n : Fin m → ℕ} (hn : ∀ i : Fin m, n ≠ Pi.single (i : Fin m) (1 : ℕ)) :
    monodisperseInit p n = 0 := by
  rw [monodisperseInit_def]
  exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun h ↦ (hn i h).elim

@[simp]
theorem monodisperseInit_zero {m : ℕ} [DecidableEq (Fin m)] (p : Fin m → ℝ) :
    monodisperseInit p 0 = 0 := by
  refine monodisperseInit_of_ne fun i heq ↦ ?_
  have := congr_fun heq i
  simp at this

theorem monodisperseInit_nonneg {m : ℕ} [DecidableEq (Fin m)] {p : Fin m → ℝ}
    (hp : ∀ i, 0 ≤ p i) (n : Fin m → ℕ) :
    0 ≤ monodisperseInit p n := by
  rw [monodisperseInit_def]
  exact Finset.sum_nonneg fun i _ ↦ by split_ifs <;> [exact hp i; exact le_rfl]

/-- Total mass vector $(\mathbf{m}(w))_i = \sum_{\mathbf{n} \in \mathbb{N}_0^m} n_i w_{\mathbf{n}}$
for $i \in \{0, \ldots, m-1\}$. -/
def totalMassVec {m : ℕ} (w : (Fin m → ℕ) → ℝ) (i : Fin m) : ℝ :=
  ∑' n : Fin m → ℕ, (n i : ℝ) * w n

theorem totalMassVec_def {m : ℕ} (w : (Fin m → ℕ) → ℝ) (i : Fin m) :
    totalMassVec w i = ∑' n : Fin m → ℕ, (n i : ℝ) * w n := (rfl)

theorem totalMassVec_apply {m : ℕ} (w : (Fin m → ℕ) → ℝ) (i : Fin m) :
    totalMassVec w i = ∑' n : Fin m → ℕ, (n i : ℝ) * w n := (rfl)

@[simp]
theorem totalMassVec_monodisperseInit {m : ℕ} [DecidableEq (Fin m)]
    (p : Fin m → ℝ) (i : Fin m) :
    totalMassVec (monodisperseInit p) i = p i := by
  rw [totalMassVec_apply, tsum_eq_single (Pi.single i (1 : ℕ))]
  · simp
  · intro n hn
    by_cases hex : ∃ j : Fin m, n = Pi.single j (1 : ℕ)
    · obtain ⟨j, rfl⟩ := hex
      have hji : j ≠ i := fun h ↦ hn (h ▸ rfl)
      simp [hji]
    · push Not at hex
      rw [monodisperseInit_of_ne hex, mul_zero]

/-! ### 2. Full and Reduced Smoluchowski Equations, Gelation, PDE, and Localization Rate -/

/-- Solution predicate for the full multicomponent Smoluchowski coagulation equation on $[0, T)$. -/
def IsSmoluchowskiSolution {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (w₀ : (Fin m → ℕ) → ℝ) (w : ℝ → (Fin m → ℕ) → ℝ) (T : ℝ) : Prop :=
  (∀ n, w 0 n = w₀ n) ∧
  (∀ n t, t ∈ Set.Ico 0 T →
    Summable (fun k : Fin m → ℕ ↦ coagKernel A n k * w t n * w t k)) ∧
  (∀ n t, t ∈ Set.Ico 0 T →
    HasDerivWithinAt (fun s ↦ w s n)
      ((1 / 2 : ℝ) * (∑ k ∈ clusterBox n,
        coagKernel A k (n - k) * w t k * w t (n - k)) -
        ∑' k : Fin m → ℕ, coagKernel A n k * w t n * w t k)
      (Set.Ico 0 T) t)

theorem isSmoluchowskiSolution_def {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (w₀ : (Fin m → ℕ) → ℝ) (w : ℝ → (Fin m → ℕ) → ℝ) (T : ℝ) :
    IsSmoluchowskiSolution A w₀ w T ↔
      (∀ n, w 0 n = w₀ n) ∧
      (∀ n t, t ∈ Set.Ico 0 T →
        Summable (fun k : Fin m → ℕ ↦ coagKernel A n k * w t n * w t k)) ∧
      (∀ n t, t ∈ Set.Ico 0 T →
        HasDerivWithinAt (fun s ↦ w s n)
          ((1 / 2 : ℝ) * (∑ k ∈ clusterBox n,
            coagKernel A k (n - k) * w t k * w t (n - k)) -
            ∑' k : Fin m → ℕ, coagKernel A n k * w t n * w t k)
          (Set.Ico 0 T) t) := (Iff.rfl)

theorem isSmoluchowskiSolution_iff {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (w₀ : (Fin m → ℕ) → ℝ) (w : ℝ → (Fin m → ℕ) → ℝ) (T : ℝ) :
    IsSmoluchowskiSolution A w₀ w T ↔
      (∀ n, w 0 n = w₀ n) ∧
      (∀ n t, t ∈ Set.Ico 0 T →
        Summable (fun k : Fin m → ℕ ↦ coagKernel A n k * w t n * w t k)) ∧
      (∀ n t, t ∈ Set.Ico 0 T →
        HasDerivWithinAt (fun s ↦ w s n)
          ((1 / 2 : ℝ) * (∑ k ∈ clusterBox n,
            coagKernel A k (n - k) * w t k * w t (n - k)) -
            ∑' k : Fin m → ℕ, coagKernel A n k * w t n * w t k)
          (Set.Ico 0 T) t) := (Iff.rfl)

/-- Global solution predicate for the full multicomponent Smoluchowski equation on $[0, \infty)$. -/
def IsGlobalSmoluchowskiSolution {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (w₀ : (Fin m → ℕ) → ℝ) (w : ℝ → (Fin m → ℕ) → ℝ) : Prop :=
  (∀ n, w 0 n = w₀ n) ∧
  (∀ n t, 0 ≤ t →
    Summable (fun k : Fin m → ℕ ↦ coagKernel A n k * w t n * w t k)) ∧
  (∀ n t, 0 ≤ t →
    HasDerivWithinAt (fun s ↦ w s n)
      ((1 / 2 : ℝ) * (∑ k ∈ clusterBox n,
        coagKernel A k (n - k) * w t k * w t (n - k)) -
        ∑' k : Fin m → ℕ, coagKernel A n k * w t n * w t k)
      (Set.Ici 0) t)

theorem isGlobalSmoluchowskiSolution_def {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (w₀ : (Fin m → ℕ) → ℝ) (w : ℝ → (Fin m → ℕ) → ℝ) :
    IsGlobalSmoluchowskiSolution A w₀ w ↔
      (∀ n, w 0 n = w₀ n) ∧
      (∀ n t, 0 ≤ t →
        Summable (fun k : Fin m → ℕ ↦ coagKernel A n k * w t n * w t k)) ∧
      (∀ n t, 0 ≤ t →
        HasDerivWithinAt (fun s ↦ w s n)
          ((1 / 2 : ℝ) * (∑ k ∈ clusterBox n,
            coagKernel A k (n - k) * w t k * w t (n - k)) -
            ∑' k : Fin m → ℕ, coagKernel A n k * w t n * w t k)
          (Set.Ici 0) t) := (Iff.rfl)

theorem IsGlobalSmoluchowskiSolution.to_isSmoluchowskiSolution {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} {w₀ : (Fin m → ℕ) → ℝ} {w : ℝ → (Fin m → ℕ) → ℝ}
    (hw : IsGlobalSmoluchowskiSolution A w₀ w) (T : ℝ) :
    IsSmoluchowskiSolution A w₀ w T :=
  ⟨hw.1, fun n t ht ↦ hw.2.1 n t ht.1,
    fun n t ht ↦ (hw.2.2 n t ht.1).mono Set.Ico_subset_Ici_self⟩

/-- Solution predicate for the reduced multicomponent Smoluchowski equation on $[0, T)$. -/
def IsReducedSmoluchowskiSolution {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (w₀ : (Fin m → ℕ) → ℝ) (w : ℝ → (Fin m → ℕ) → ℝ) (T : ℝ) : Prop :=
  (∀ n, w 0 n = w₀ n) ∧
  (∀ n t, t ∈ Set.Ico 0 T →
    HasDerivWithinAt (fun s ↦ w s n)
      ((1 / 2 : ℝ) * (∑ k ∈ clusterBox n,
        coagKernel A k (n - k) * w t k * w t (n - k)) -
        dotProduct (fun i ↦ (n i : ℝ)) (A *ᵥ totalMassVec w₀) * w t n)
      (Set.Ico 0 T) t)

theorem isReducedSmoluchowskiSolution_def {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (w₀ : (Fin m → ℕ) → ℝ) (w : ℝ → (Fin m → ℕ) → ℝ) (T : ℝ) :
    IsReducedSmoluchowskiSolution A w₀ w T ↔
      (∀ n, w 0 n = w₀ n) ∧
      (∀ n t, t ∈ Set.Ico 0 T →
        HasDerivWithinAt (fun s ↦ w s n)
          ((1 / 2 : ℝ) * (∑ k ∈ clusterBox n,
            coagKernel A k (n - k) * w t k * w t (n - k)) -
            dotProduct (fun i ↦ (n i : ℝ)) (A *ᵥ totalMassVec w₀) * w t n)
          (Set.Ico 0 T) t) := (Iff.rfl)

theorem isReducedSmoluchowskiSolution_iff {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (w₀ : (Fin m → ℕ) → ℝ) (w : ℝ → (Fin m → ℕ) → ℝ) (T : ℝ) :
    IsReducedSmoluchowskiSolution A w₀ w T ↔
      (∀ n, w 0 n = w₀ n) ∧
      (∀ n t, t ∈ Set.Ico 0 T →
        HasDerivWithinAt (fun s ↦ w s n)
          ((1 / 2 : ℝ) * (∑ k ∈ clusterBox n,
            coagKernel A k (n - k) * w t k * w t (n - k)) -
            dotProduct (fun i ↦ (n i : ℝ)) (A *ᵥ totalMassVec w₀) * w t n)
          (Set.Ico 0 T) t) := (Iff.rfl)

/-- Global solution predicate for the reduced multicomponent Smoluchowski equation on $[0, \infty)$.
-/
def IsGlobalReducedSmoluchowskiSolution {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (w₀ : (Fin m → ℕ) → ℝ) (w : ℝ → (Fin m → ℕ) → ℝ) : Prop :=
  (∀ n, w 0 n = w₀ n) ∧
  (∀ n t, 0 ≤ t →
    HasDerivWithinAt (fun s ↦ w s n)
      ((1 / 2 : ℝ) * (∑ k ∈ clusterBox n,
        coagKernel A k (n - k) * w t k * w t (n - k)) -
        dotProduct (fun i ↦ (n i : ℝ)) (A *ᵥ totalMassVec w₀) * w t n)
      (Set.Ici 0) t)

theorem isGlobalReducedSmoluchowskiSolution_def {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (w₀ : (Fin m → ℕ) → ℝ) (w : ℝ → (Fin m → ℕ) → ℝ) :
    IsGlobalReducedSmoluchowskiSolution A w₀ w ↔
      (∀ n, w 0 n = w₀ n) ∧
      (∀ n t, 0 ≤ t →
        HasDerivWithinAt (fun s ↦ w s n)
          ((1 / 2 : ℝ) * (∑ k ∈ clusterBox n,
            coagKernel A k (n - k) * w t k * w t (n - k)) -
            dotProduct (fun i ↦ (n i : ℝ)) (A *ᵥ totalMassVec w₀) * w t n)
          (Set.Ici 0) t) := (Iff.rfl)

theorem IsGlobalReducedSmoluchowskiSolution.to_isReducedSmoluchowskiSolution {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} {w₀ : (Fin m → ℕ) → ℝ} {w : ℝ → (Fin m → ℕ) → ℝ}
    (hw : IsGlobalReducedSmoluchowskiSolution A w₀ w) (T : ℝ) :
    IsReducedSmoluchowskiSolution A w₀ w T :=
  ⟨hw.1, fun n t ht ↦ (hw.2 n t ht.1).mono Set.Ico_subset_Ici_self⟩

/-- Gelation time predicate: $T_c \in (0, \infty)$ is the threshold time up to which the total
mass vector $\mathbf{m}(t)$ equals $\mathbf{m}(0)$ on $[0, T_c)$ and strictly drops below
$\mathbf{m}(0)$ in at least one component for every $t > T_c$. -/
def IsGelationTime {m : ℕ} (w : ℝ → (Fin m → ℕ) → ℝ) (T_c : ℝ) : Prop :=
  0 < T_c ∧
  (∀ t ≥ 0, ∀ i : Fin m, Summable (fun n : Fin m → ℕ ↦ (n i : ℝ) * w t n)) ∧
  (∀ t ∈ Set.Ico 0 T_c, ∀ i : Fin m, totalMassVec (w t) i = totalMassVec (w 0) i) ∧
  (∀ t > T_c, ∃ i : Fin m, totalMassVec (w t) i < totalMassVec (w 0) i)

theorem isGelationTime_def {m : ℕ} (w : ℝ → (Fin m → ℕ) → ℝ) (T_c : ℝ) :
    IsGelationTime w T_c ↔
      0 < T_c ∧
      (∀ t ≥ 0, ∀ i : Fin m, Summable (fun n : Fin m → ℕ ↦ (n i : ℝ) * w t n)) ∧
      (∀ t ∈ Set.Ico 0 T_c, ∀ i : Fin m, totalMassVec (w t) i = totalMassVec (w 0) i) ∧
      (∀ t > T_c, ∃ i : Fin m, totalMassVec (w t) i < totalMassVec (w 0) i) := (Iff.rfl)

theorem isGelationTime_iff {m : ℕ} (w : ℝ → (Fin m → ℕ) → ℝ) (T_c : ℝ) :
    IsGelationTime w T_c ↔
      0 < T_c ∧
      (∀ t ≥ 0, ∀ i : Fin m, Summable (fun n : Fin m → ℕ ↦ (n i : ℝ) * w t n)) ∧
      (∀ t ∈ Set.Ico 0 T_c, ∀ i : Fin m, totalMassVec (w t) i = totalMassVec (w 0) i) ∧
      (∀ t > T_c, ∃ i : Fin m, totalMassVec (w t) i < totalMassVec (w 0) i) := (Iff.rfl)

/-- Uniqueness of the gelation time of a cluster-size trajectory. -/
theorem IsGelationTime.unique {m : ℕ} {w : ℝ → (Fin m → ℕ) → ℝ} {T₁ T₂ : ℝ}
    (h₁ : IsGelationTime w T₁) (h₂ : IsGelationTime w T₂) : T₁ = T₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmid_gt : T₁ < (T₁ + T₂) / 2 := by linarith
    have hmid_mem : (T₁ + T₂) / 2 ∈ Set.Ico 0 T₂ := ⟨by linarith [h₁.1], by linarith⟩
    obtain ⟨i, hi⟩ := h₁.2.2.2 ((T₁ + T₂) / 2) hmid_gt
    exact hi.ne (h₂.2.2.1 ((T₁ + T₂) / 2) hmid_mem i)
  · have hmid_gt : T₂ < (T₁ + T₂) / 2 := by linarith
    have hmid_mem : (T₁ + T₂) / 2 ∈ Set.Ico 0 T₁ := ⟨by linarith [h₂.1], by linarith⟩
    obtain ⟨i, hi⟩ := h₂.2.2.2 ((T₁ + T₂) / 2) hmid_gt
    exact hi.ne (h₁.2.2.1 ((T₁ + T₂) / 2) hmid_mem i)

/-- Critical gelation time $T_c = \rho(A P)^{-1}$ given by the reciprocal of the Perron–Frobenius
spectral radius of $A P$, where $P = \mathrm{diag}(p_1, \ldots, p_m)$. -/
def criticalGelationTime {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (p : Fin m → ℝ) : ℝ :=
  (Matrix.perronRoot (A * Matrix.diagonal p))⁻¹

theorem criticalGelationTime_def {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (p : Fin m → ℝ) :
    criticalGelationTime A p = (Matrix.perronRoot (A * Matrix.diagonal p))⁻¹ := (rfl)

theorem criticalGelationTime_apply {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (p : Fin m → ℝ) :
    criticalGelationTime A p = (Matrix.perronRoot (A * Matrix.diagonal p))⁻¹ := (rfl)

/-- Multivariate generating function $U(t, \mathbf{x}) = \sum_{\mathbf{n} \in \mathbb{N}_0^m}
w_{\mathbf{n}}(t) e^{-\mathbf{x} \cdot \mathbf{n}}$. -/
def coagGF {m : ℕ} (w : ℝ → (Fin m → ℕ) → ℝ) (t : ℝ) (x : Fin m → ℝ) : ℝ :=
  ∑' n : Fin m → ℕ, w t n * Real.exp (-dotProduct x fun i ↦ (n i : ℝ))

theorem coagGF_def {m : ℕ} (w : ℝ → (Fin m → ℕ) → ℝ) (t : ℝ) (x : Fin m → ℝ) :
    coagGF w t x = ∑' n : Fin m → ℕ, w t n * Real.exp (-dotProduct x fun i ↦ (n i : ℝ)) := (rfl)

theorem coagGF_apply {m : ℕ} (w : ℝ → (Fin m → ℕ) → ℝ) (t : ℝ) (x : Fin m → ℝ) :
    coagGF w t x = ∑' n : Fin m → ℕ, w t n * Real.exp (-dotProduct x fun i ↦ (n i : ℝ)) := (rfl)

/-- Negative spatial gradient $\mathbf{u}(t, \mathbf{x}) = -\nabla_{\mathbf{x}} U(t, \mathbf{x})
= \sum_{\mathbf{n} \in \mathbb{N}_0^m} \mathbf{n} w_{\mathbf{n}}(t)
e^{-\mathbf{x} \cdot \mathbf{n}}$. -/
def coagGFVec {m : ℕ} (w : ℝ → (Fin m → ℕ) → ℝ) (t : ℝ) (x : Fin m → ℝ) (i : Fin m) : ℝ :=
  ∑' n : Fin m → ℕ, (n i : ℝ) * w t n * Real.exp (-dotProduct x fun j ↦ (n j : ℝ))

theorem coagGFVec_def {m : ℕ} (w : ℝ → (Fin m → ℕ) → ℝ) (t : ℝ) (x : Fin m → ℝ) (i : Fin m) :
    coagGFVec w t x i =
      ∑' n : Fin m → ℕ, (n i : ℝ) * w t n * Real.exp (-dotProduct x fun j ↦ (n j : ℝ)) := (rfl)

theorem coagGFVec_apply {m : ℕ} (w : ℝ → (Fin m → ℕ) → ℝ) (t : ℝ) (x : Fin m → ℝ) (i : Fin m) :
    coagGFVec w t x i =
      ∑' n : Fin m → ℕ, (n i : ℝ) * w t n * Real.exp (-dotProduct x fun j ↦ (n j : ℝ)) := (rfl)

@[simp]
theorem coagGFVec_zero_spatial {m : ℕ} (w : ℝ → (Fin m → ℕ) → ℝ) (t : ℝ) (i : Fin m) :
    coagGFVec w t 0 i = totalMassVec (w t) i := by
  simp [coagGFVec_apply, totalMassVec_apply]

/-- Multidimensional inviscid Burgers-type PDE
$\partial_t \mathbf{u}(t, \mathbf{x}) = -(\nabla \mathbf{u}(t, \mathbf{x}))
A (\mathbf{u}(t, \mathbf{x}) - \mathbf{m}(t))$ on a domain
$S \subseteq \mathbb{R} \times \mathbb{R}^m$. -/
def SolvesCoagulationPDE {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (mVec : ℝ → Fin m → ℝ) (u : ℝ → (Fin m → ℝ) → Fin m → ℝ)
    (S : Set (ℝ × (Fin m → ℝ))) : Prop :=
  ∀ p ∈ S, ∃ (du_dt : Fin m → ℝ) (du_dx : Fin m → (Fin m → ℝ) →L[ℝ] ℝ),
    (∀ i : Fin m, HasDerivAt (fun s ↦ u s p.2 i) (du_dt i) p.1) ∧
    (∀ i : Fin m, HasFDerivAt (fun y ↦ u p.1 y i) (du_dx i) p.2) ∧
    (∀ i : Fin m, du_dt i = - ∑ j : Fin m, ∑ l : Fin m,
      du_dx i (Pi.single j 1) * A j l * (u p.1 p.2 l - mVec p.1 l))

theorem solvesCoagulationPDE_def {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (mVec : ℝ → Fin m → ℝ) (u : ℝ → (Fin m → ℝ) → Fin m → ℝ)
    (S : Set (ℝ × (Fin m → ℝ))) :
    SolvesCoagulationPDE A mVec u S ↔
      ∀ p ∈ S, ∃ (du_dt : Fin m → ℝ) (du_dx : Fin m → (Fin m → ℝ) →L[ℝ] ℝ),
        (∀ i : Fin m, HasDerivAt (fun s ↦ u s p.2 i) (du_dt i) p.1) ∧
        (∀ i : Fin m, HasFDerivAt (fun y ↦ u p.1 y i) (du_dx i) p.2) ∧
        (∀ i : Fin m, du_dt i = - ∑ j : Fin m, ∑ l : Fin m,
          du_dx i (Pi.single j 1) * A j l * (u p.1 p.2 l - mVec p.1 l)) := (Iff.rfl)

theorem solvesCoagulationPDE_iff {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (mVec : ℝ → Fin m → ℝ) (u : ℝ → (Fin m → ℝ) → Fin m → ℝ)
    (S : Set (ℝ × (Fin m → ℝ))) :
    SolvesCoagulationPDE A mVec u S ↔
      ∀ p ∈ S, ∃ (du_dt : Fin m → ℝ) (du_dx : Fin m → (Fin m → ℝ) →L[ℝ] ℝ),
        (∀ i : Fin m, HasDerivAt (fun s ↦ u s p.2 i) (du_dt i) p.1) ∧
        (∀ i : Fin m, HasFDerivAt (fun y ↦ u p.1 y i) (du_dx i) p.2) ∧
        (∀ i : Fin m, du_dt i = - ∑ j : Fin m, ∑ l : Fin m,
          du_dx i (Pi.single j 1) * A j l * (u p.1 p.2 l - mVec p.1 l)) := (Iff.rfl)

/-- Closed probability simplex $\Delta_m = \{\boldsymbol{\rho} \in \mathbb{R}^m :
\rho_l \ge 0,\ \sum_{l=1}^m \rho_l = 1\}$. -/
def probSimplex (m : ℕ) : Set (Fin m → ℝ) :=
  {ρ | (∀ l : Fin m, 0 ≤ ρ l) ∧ ∑ l : Fin m, ρ l = 1}

theorem probSimplex_def (m : ℕ) :
    probSimplex m = {ρ | (∀ l : Fin m, 0 ≤ ρ l) ∧ ∑ l : Fin m, ρ l = 1} := (rfl)

theorem mem_probSimplex_iff {m : ℕ} {ρ : Fin m → ℝ} :
    ρ ∈ probSimplex m ↔ (∀ l : Fin m, 0 ≤ ρ l) ∧ ∑ l : Fin m, ρ l = 1 := (Iff.rfl)

/-- Open probability simplex $\{\boldsymbol{\rho} \in \mathbb{R}^m :
\rho_l > 0,\ \sum_{l=1}^m \rho_l = 1\}$. -/
def posProbSimplex (m : ℕ) : Set (Fin m → ℝ) :=
  {ρ | (∀ l : Fin m, 0 < ρ l) ∧ ∑ l : Fin m, ρ l = 1}

theorem posProbSimplex_def (m : ℕ) :
    posProbSimplex m = {ρ | (∀ l : Fin m, 0 < ρ l) ∧ ∑ l : Fin m, ρ l = 1} := (rfl)

theorem mem_posProbSimplex_iff {m : ℕ} {ρ : Fin m → ℝ} :
    ρ ∈ posProbSimplex m ↔ (∀ l : Fin m, 0 < ρ l) ∧ ∑ l : Fin m, ρ l = 1 := (Iff.rfl)

theorem posProbSimplex_subset_probSimplex (m : ℕ) :
    posProbSimplex m ⊆ probSimplex m :=
  fun _ h ↦ ⟨fun l ↦ (h.1 l).le, h.2⟩

/-- Localization rate function
$\Gamma(\boldsymbol{\rho}) = \sum_{l=1}^m
\bigl(\rho_l \log(\rho_l / (t ((A P)^T \boldsymbol{\rho})_l)) +
t ((A P)^T \boldsymbol{\rho})_l\bigr) - 1$, where
$((A P)^T \boldsymbol{\rho})_l = \sum_{k=1}^m \rho_k A_{kl} p_l$ (and equals
$(P A \boldsymbol{\rho})_l = p_l (A \boldsymbol{\rho})_l$ when $A$ is symmetric). -/
def localizationRate {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (p : Fin m → ℝ)
    (t : ℝ) (ρ : Fin m → ℝ) : ℝ :=
  ∑ l : Fin m,
    (ρ l * Real.log (ρ l / (t * ((A * Matrix.diagonal p)ᵀ *ᵥ ρ) l)) +
      t * ((A * Matrix.diagonal p)ᵀ *ᵥ ρ) l) - 1

theorem localizationRate_def {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (p : Fin m → ℝ)
    (t : ℝ) (ρ : Fin m → ℝ) :
    localizationRate A p t ρ =
      ∑ l : Fin m,
        (ρ l * Real.log (ρ l / (t * ((A * Matrix.diagonal p)ᵀ *ᵥ ρ) l)) +
          t * ((A * Matrix.diagonal p)ᵀ *ᵥ ρ) l) - 1 := (rfl)

theorem localizationRate_apply {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (p : Fin m → ℝ)
    (t : ℝ) (ρ : Fin m → ℝ) :
    localizationRate A p t ρ =
      ∑ l : Fin m,
        (ρ l * Real.log (ρ l / (t * ((A * Matrix.diagonal p)ᵀ *ᵥ ρ) l)) +
          t * ((A * Matrix.diagonal p)ᵀ *ᵥ ρ) l) - 1 := (rfl)

theorem localizationRate_eq_sum_colRate {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (p : Fin m → ℝ)
    (t : ℝ) (ρ : Fin m → ℝ) :
    localizationRate A p t ρ =
      ∑ l : Fin m,
        (ρ l * Real.log (ρ l / (t * ∑ k : Fin m, ρ k * A k l * p l)) +
          t * ∑ k : Fin m, ρ k * A k l * p l) - 1 := by
  rw [localizationRate_def]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hcol : ((A * Matrix.diagonal p)ᵀ *ᵥ ρ) l = ∑ k : Fin m, ρ k * A k l * p l := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.mul_diagonal]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hcol]

end BasicDefs

/-! ### 3. Global Well-Posedness of the Reduced Multicomponent Smoluchowski System -/

section ReducedWellPosedness

private lemma scalarLinearODE_hasDerivAt {c w₀ : ℝ} {g : ℝ → ℝ} (hg : Continuous g) (t : ℝ) :
    HasDerivAt
      (fun s ↦ Real.exp (-c * s) * (w₀ + ∫ τ in (0 : ℝ)..s, Real.exp (c * τ) * g τ))
      (g t - c * (Real.exp (-c * t) * (w₀ + ∫ τ in (0 : ℝ)..t, Real.exp (c * τ) * g τ))) t := by
  have hcont : Continuous (fun τ : ℝ ↦ Real.exp (c * τ) * g τ) :=
    (continuous_exp.comp (continuous_const.mul continuous_id)).mul hg
  have hint : HasDerivAt (fun s ↦ ∫ τ in (0 : ℝ)..s, Real.exp (c * τ) * g τ)
      (Real.exp (c * t) * g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
      hcont.stronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt
  have hsum : HasDerivAt (fun s ↦ w₀ + ∫ τ in (0 : ℝ)..s, Real.exp (c * τ) * g τ)
      (Real.exp (c * t) * g t) t := by
    simpa using hint.const_add w₀
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-c * s)) (Real.exp (-c * t) * (-c)) t := by
    simpa using (hasDerivAt_id t |>.const_mul (-c)).exp
  have hmul := hexp.mul hsum
  have hcancel : Real.exp (-c * t) * Real.exp (c * t) = 1 := by
    rw [← Real.exp_add]
    simp
  have harith :
      Real.exp (-c * t) * -c * (w₀ + ∫ τ in (0 : ℝ)..t, Real.exp (c * τ) * g τ) +
        Real.exp (-c * t) * (Real.exp (c * t) * g t) =
        g t - c * (Real.exp (-c * t) * (w₀ + ∫ τ in (0 : ℝ)..t, Real.exp (c * τ) * g τ)) := by
    calc
      Real.exp (-c * t) * -c * (w₀ + ∫ τ in (0 : ℝ)..t, Real.exp (c * τ) * g τ) +
          Real.exp (-c * t) * (Real.exp (c * t) * g t)
        = (Real.exp (-c * t) * Real.exp (c * t)) * g t -
            c * (Real.exp (-c * t) * (w₀ + ∫ τ in (0 : ℝ)..t, Real.exp (c * τ) * g τ)) := by ring
      _ = g t - c * (Real.exp (-c * t) * (w₀ + ∫ τ in (0 : ℝ)..t, Real.exp (c * τ) * g τ)) := by
          rw [hcancel, one_mul]
  rwa [harith] at hmul

private lemma scalarLinearODE_unique_Ico {c w₀ T : ℝ} {g u v : ℝ → ℝ}
    (hu0 : u 0 = w₀) (hv0 : v 0 = w₀)
    (hu : ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt u (g t - c * u t) (Set.Ico 0 T) t)
    (hv : ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt v (g t - c * v t) (Set.Ico 0 T) t)
    {t : ℝ} (ht : t ∈ Set.Ico 0 T) : u t = v t := by
  have hderiv : ∀ s ∈ Set.Ico 0 T,
      HasDerivWithinAt (fun τ ↦ Real.exp (c * τ) * (u τ - v τ)) 0 (Set.Ico 0 T) s := by
    intro s hs
    have hexp : HasDerivWithinAt (fun τ : ℝ ↦ Real.exp (c * τ))
        (Real.exp (c * s) * c) (Set.Ico 0 T) s := by
      simpa using ((hasDerivAt_id s).const_mul c).exp.hasDerivWithinAt
    have hdiff : HasDerivWithinAt (fun τ ↦ u τ - v τ)
        ((g s - c * u s) - (g s - c * v s)) (Set.Ico 0 T) s :=
      (hu s hs).sub (hv s hs)
    convert hexp.mul hdiff using 1
    ring
  have hconst : (fun τ ↦ Real.exp (c * τ) * (u τ - v τ)) t =
      (fun τ ↦ Real.exp (c * τ) * (u τ - v τ)) 0 :=
    (convex_Ico 0 T).is_const_of_fderivWithin_eq_zero
      (fun s hs ↦ (hderiv s hs).differentiableWithinAt)
      (fun s hs ↦ by
        rw [(hderiv s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ico 0 T s hs)]
        ext
        simp)
      ht ⟨le_rfl, ht.1.trans_lt ht.2⟩
  simp only [mul_zero, hu0, hv0, sub_self] at hconst
  rcases mul_eq_zero.mp hconst with h0 | huv
  · exact absurd h0 (Real.exp_pos _).ne'
  · exact sub_eq_zero.mp huv

private noncomputable def reducedSolAux {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (w₀ : (Fin m → ℕ) → ℝ) : ℕ → (Fin m → ℕ) → ℝ → ℝ
  | 0, _, _ => 0
  | N + 1, n, t =>
      if clusterSize n ≤ N then
        if n = 0 then w₀ 0
        else
          let c := dotProduct (fun i ↦ (n i : ℝ)) (A *ᵥ totalMassVec w₀)
          let g := fun s : ℝ ↦ (1 / 2 : ℝ) * ∑ k ∈ clusterBox n,
            if k = 0 ∨ k = n then 0
            else coagKernel A k (n - k) * reducedSolAux A w₀ N k s *
              reducedSolAux A w₀ N (n - k) s
          Real.exp (-c * t) * (w₀ n + ∫ τ in (0 : ℝ)..t, Real.exp (c * τ) * g τ)
      else 0

private lemma reducedSolAux_congr {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (w₀ : (Fin m → ℕ) → ℝ) :
    ∀ {N M : ℕ} {n : Fin m → ℕ} {t : ℝ},
      clusterSize n < N → N ≤ M → reducedSolAux A w₀ N n t = reducedSolAux A w₀ M n t
  | 0, _, _, _, hn0, _ => by omega
  | N + 1, M + 1, n, t, hnN, hNM => by
      have hleN : clusterSize n ≤ N := Nat.lt_succ_iff.mp hnN
      have hleM : clusterSize n ≤ M := hleN.trans (Nat.lt_succ_iff.mp hNM)
      simp only [reducedSolAux, hleN, ↓reduceIte, hleM]
      split_ifs with hn0
      · rfl
      · congr 2
        refine intervalIntegral.integral_congr fun τ _ ↦ ?_
        congr 2
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        split_ifs with hkn
        · rfl
        · push Not at hkn
          have hk_lt : clusterSize k < N :=
            (clusterSize_lt_of_mem_clusterBox hk hkn.2).trans_le hleN
          have hsub_lt : clusterSize (n - k) < N :=
            (clusterSize_sub_lt_of_mem_clusterBox hk hkn.1).trans_le hleN
          rw [reducedSolAux_congr A w₀ hk_lt (Nat.le_of_succ_le_succ hNM),
            reducedSolAux_congr A w₀ hsub_lt (Nat.le_of_succ_le_succ hNM)]
  | N + 1, 0, _, _, _, hNM => by omega

private lemma continuous_reducedSolAux {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (w₀ : (Fin m → ℕ) → ℝ) :
    ∀ (N : ℕ) (n : Fin m → ℕ), Continuous (reducedSolAux A w₀ N n)
  | 0, _ => continuous_const
  | N + 1, n => by
      rw [show reducedSolAux A w₀ (N + 1) n = fun t ↦
        if clusterSize n ≤ N then
          if n = 0 then w₀ 0
          else
            let c := dotProduct (fun i ↦ (n i : ℝ)) (A *ᵥ totalMassVec w₀)
            let g := fun s : ℝ ↦ (1 / 2 : ℝ) * ∑ k ∈ clusterBox n,
              if k = 0 ∨ k = n then 0
              else coagKernel A k (n - k) * reducedSolAux A w₀ N k s *
                reducedSolAux A w₀ N (n - k) s
            Real.exp (-c * t) * (w₀ n + ∫ τ in (0 : ℝ)..t, Real.exp (c * τ) * g τ)
        else 0 from rfl]
      split_ifs with hle hn0
      · exact continuous_const
      · set c := dotProduct (fun i ↦ (n i : ℝ)) (A *ᵥ totalMassVec w₀)
        set g : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * ∑ k ∈ clusterBox n,
          if k = 0 ∨ k = n then 0
          else coagKernel A k (n - k) * reducedSolAux A w₀ N k s *
            reducedSolAux A w₀ N (n - k) s
        have hterm : ∀ k ∈ clusterBox n, Continuous (fun s ↦
            if k = 0 ∨ k = n then 0
            else coagKernel A k (n - k) * reducedSolAux A w₀ N k s *
              reducedSolAux A w₀ N (n - k) s) := by
          intro k _
          split_ifs
          · exact continuous_const
          · exact (continuous_const.mul (continuous_reducedSolAux A w₀ N k)).mul
              (continuous_reducedSolAux A w₀ N (n - k))
        have hg : Continuous g := by
          dsimp only [g]
          fun_prop (disch := assumption)
        have hcont : Continuous (fun τ : ℝ ↦ Real.exp (c * τ) * g τ) :=
          (continuous_exp.comp (continuous_const.mul continuous_id)).mul hg
        exact (continuous_exp.comp (continuous_const.mul continuous_id)).mul
          (continuous_const.add (intervalIntegral.continuous_primitive
            (fun a b ↦ hcont.intervalIntegrable a b) 0))
      · exact continuous_const

/-- Global solution $w_{\mathbf{n}}(t)$ of the reduced multicomponent Smoluchowski coagulation
equation on $\mathbb{R} \times \mathbb{N}_0^m$ with initial distribution $w_0$. -/
def reducedSmoluchowskiSol {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (w₀ : (Fin m → ℕ) → ℝ) (t : ℝ) (n : Fin m → ℕ) : ℝ :=
  reducedSolAux A w₀ (clusterSize n + 1) n t

private lemma reducedSmoluchowskiSol_eq_aux {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (w₀ : (Fin m → ℕ) → ℝ) {N : ℕ} {n : Fin m → ℕ} (hn : clusterSize n < N) (t : ℝ) :
    reducedSmoluchowskiSol A w₀ t n = reducedSolAux A w₀ N n t :=
  reducedSolAux_congr A w₀ (Nat.lt_succ_self (clusterSize n)) hn

@[simp]
theorem reducedSmoluchowskiSol_zero_time {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (w₀ : (Fin m → ℕ) → ℝ) (n : Fin m → ℕ) :
    reducedSmoluchowskiSol A w₀ 0 n = w₀ n := by
  simp only [reducedSmoluchowskiSol, reducedSolAux, le_rfl, ↓reduceIte]
  split_ifs with hn0
  · rw [hn0]
  · simp

@[simp]
theorem reducedSmoluchowskiSol_zero_cluster {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (w₀ : (Fin m → ℕ) → ℝ) (t : ℝ) :
    reducedSmoluchowskiSol A w₀ t 0 = w₀ 0 := by
  simp [reducedSmoluchowskiSol, reducedSolAux]

theorem continuous_reducedSmoluchowskiSol {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (w₀ : (Fin m → ℕ) → ℝ) (n : Fin m → ℕ) :
    Continuous (fun t ↦ reducedSmoluchowskiSol A w₀ t n) :=
  continuous_reducedSolAux A w₀ (clusterSize n + 1) n

private lemma hasDerivAt_reducedSmoluchowskiSol_aux {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (w₀ : (Fin m → ℕ) → ℝ) (n : Fin m → ℕ) (t : ℝ) :
    HasDerivAt (fun s ↦ reducedSmoluchowskiSol A w₀ s n)
      ((1 / 2 : ℝ) * (∑ k ∈ clusterBox n,
        coagKernel A k (n - k) * reducedSmoluchowskiSol A w₀ t k *
          reducedSmoluchowskiSol A w₀ t (n - k)) -
        dotProduct (fun i ↦ (n i : ℝ)) (A *ᵥ totalMassVec w₀) *
          reducedSmoluchowskiSol A w₀ t n) t := by
  by_cases hn0 : n = 0
  · subst hn0
    have hfn : (fun s ↦ reducedSmoluchowskiSol A w₀ s 0) = fun _ ↦ w₀ 0 :=
      funext (reducedSmoluchowskiSol_zero_cluster A w₀)
    rw [hfn]
    have hsum : (∑ k ∈ clusterBox (0 : Fin m → ℕ),
        coagKernel A k (0 - k) * reducedSmoluchowskiSol A w₀ t k *
          reducedSmoluchowskiSol A w₀ t (0 - k)) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk0 : k = 0 := funext fun i ↦ Nat.eq_zero_of_le_zero (mem_clusterBox_iff.mp hk i)
      simp [hk0]
    rw [hsum]
    simpa using hasDerivAt_const t (w₀ 0)
  · set N := clusterSize n
    set c := dotProduct (fun i ↦ (n i : ℝ)) (A *ᵥ totalMassVec w₀)
    set g : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * ∑ k ∈ clusterBox n,
      if k = 0 ∨ k = n then 0
      else coagKernel A k (n - k) * reducedSolAux A w₀ N k s *
        reducedSolAux A w₀ N (n - k) s
    have hterm : ∀ k ∈ clusterBox n, Continuous (fun s ↦
        if k = 0 ∨ k = n then 0
        else coagKernel A k (n - k) * reducedSolAux A w₀ N k s *
          reducedSolAux A w₀ N (n - k) s) := by
      intro k _
      split_ifs
      · exact continuous_const
      · exact (continuous_const.mul (continuous_reducedSolAux A w₀ N k)).mul
          (continuous_reducedSolAux A w₀ N (n - k))
    have hg_cont : Continuous g := by
      dsimp only [g]
      fun_prop (disch := assumption)
    have hfn : (fun s ↦ reducedSmoluchowskiSol A w₀ s n) =
        fun s ↦ Real.exp (-c * s) * (w₀ n + ∫ τ in (0 : ℝ)..s, Real.exp (c * τ) * g τ) := by
      ext s
      dsimp only [reducedSmoluchowskiSol, reducedSolAux, c, g]
      rw [ite_eq_left_iff.mpr (fun h ↦ (h (le_rfl : clusterSize n ≤ N)).elim),
        ite_eq_right_iff.mpr (fun h ↦ (hn0 h).elim)]
    have hg_eq : g t = (1 / 2 : ℝ) * ∑ k ∈ clusterBox n,
        coagKernel A k (n - k) * reducedSmoluchowskiSol A w₀ t k *
          reducedSmoluchowskiSol A w₀ t (n - k) := by
      dsimp only [g]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      split_ifs with hkn
      · rcases hkn with rfl | rfl
        · simp
        · simp [coagKernel_apply]
      · push Not at hkn
        rw [reducedSmoluchowskiSol_eq_aux A w₀ (clusterSize_lt_of_mem_clusterBox hk hkn.2),
          reducedSmoluchowskiSol_eq_aux A w₀ (clusterSize_sub_lt_of_mem_clusterBox hk hkn.1)]
    have hred_eq : reducedSmoluchowskiSol A w₀ t n =
        Real.exp (-c * t) * (w₀ n + ∫ τ in (0 : ℝ)..t, Real.exp (c * τ) * g τ) :=
      congr_fun hfn t
    rw [hfn, ← hg_eq, hred_eq]
    exact scalarLinearODE_hasDerivAt hg_cont t

theorem hasDerivAt_reducedSmoluchowskiSol {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (w₀ : (Fin m → ℕ) → ℝ) (n : Fin m → ℕ) (t : ℝ) :
    HasDerivAt (fun s ↦ reducedSmoluchowskiSol A w₀ s n)
      ((1 / 2 : ℝ) * (∑ k ∈ clusterBox n,
        coagKernel A k (n - k) * reducedSmoluchowskiSol A w₀ t k *
          reducedSmoluchowskiSol A w₀ t (n - k)) -
        dotProduct (fun i ↦ (n i : ℝ)) (A *ᵥ totalMassVec w₀) *
          reducedSmoluchowskiSol A w₀ t n) t :=
  hasDerivAt_reducedSmoluchowskiSol_aux A w₀ n t

/-- Global reduced Smoluchowski solution theorem on $[0, \infty)$. -/
theorem isGlobalReducedSmoluchowskiSolution_reducedSmoluchowskiSol {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (w₀ : (Fin m → ℕ) → ℝ) :
    IsGlobalReducedSmoluchowskiSolution A w₀ (reducedSmoluchowskiSol A w₀) :=
  ⟨fun n ↦ reducedSmoluchowskiSol_zero_time A w₀ n,
    fun n t _ ↦ (hasDerivAt_reducedSmoluchowskiSol A w₀ n t).hasDerivWithinAt⟩

/-- Reduced Smoluchowski solution theorem on every interval $[0, T)$. -/
theorem isReducedSmoluchowskiSolution_reducedSmoluchowskiSol {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (w₀ : (Fin m → ℕ) → ℝ) (T : ℝ) :
    IsReducedSmoluchowskiSolution A w₀ (reducedSmoluchowskiSol A w₀) T :=
  (isGlobalReducedSmoluchowskiSolution_reducedSmoluchowskiSol A w₀).to_isReducedSmoluchowskiSolution
    T

private lemma reducedSolAux_nonneg {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {w₀ : (Fin m → ℕ) → ℝ} (hw₀ : ∀ n, 0 ≤ w₀ n) :
    ∀ (N : ℕ) (k : Fin m → ℕ) (s : ℝ), 0 ≤ s → 0 ≤ reducedSolAux A w₀ N k s
  | 0, _, _, _ => by simp [reducedSolAux]
  | N + 1, k, s, hs => by
      simp only [reducedSolAux]
      split_ifs with hk hn0
      · exact hw₀ 0
      · set c := dotProduct (fun i ↦ (k i : ℝ)) (A *ᵥ totalMassVec w₀)
        set g : ℝ → ℝ := fun τ ↦ (1 / 2 : ℝ) * ∑ r ∈ clusterBox k,
          if r = 0 ∨ r = k then 0
          else coagKernel A r (k - r) * reducedSolAux A w₀ N r τ *
            reducedSolAux A w₀ N (k - r) τ
        have hg_nonneg : ∀ τ ∈ Set.Icc (0 : ℝ) s, 0 ≤ Real.exp (c * τ) * g τ := by
          intro τ hτ
          refine mul_nonneg (Real.exp_pos _).le (mul_nonneg (by positivity)
            (Finset.sum_nonneg fun r _ ↦ ?_))
          split_ifs
          · exact le_rfl
          · exact mul_nonneg
              (mul_nonneg (coagKernel_nonneg hA _ _) (reducedSolAux_nonneg hA hw₀ N r τ hτ.1))
              (reducedSolAux_nonneg hA hw₀ N (k - r) τ hτ.1)
        exact mul_nonneg (Real.exp_pos _).le
          (add_nonneg (hw₀ k) (intervalIntegral.integral_nonneg hs hg_nonneg))
      · exact le_rfl

/-- Nonnegativity of `reducedSmoluchowskiSol` for $t \ge 0$ when $A$ and $w_0$ are entrywise
nonnegative. -/
theorem reducedSmoluchowskiSol_nonneg {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {w₀ : (Fin m → ℕ) → ℝ} (hw₀ : ∀ n, 0 ≤ w₀ n)
    {t : ℝ} (ht : 0 ≤ t) (n : Fin m → ℕ) :
    0 ≤ reducedSmoluchowskiSol A w₀ t n :=
  reducedSolAux_nonneg hA hw₀ (clusterSize n + 1) n t ht

/-- Uniqueness of solutions to the reduced multicomponent Smoluchowski equation on $[0, T)$. -/
theorem eq_reducedSmoluchowskiSol_of_Ico {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    {w₀ : (Fin m → ℕ) → ℝ} {w : ℝ → (Fin m → ℕ) → ℝ} {T : ℝ}
    (hw : IsReducedSmoluchowskiSolution A w₀ w T)
    (n : Fin m → ℕ) {t : ℝ} (ht : t ∈ Set.Ico 0 T) :
    w t n = reducedSmoluchowskiSol A w₀ t n := by
  suffices h : ∀ (N : ℕ) (k : Fin m → ℕ), clusterSize k ≤ N →
      ∀ s ∈ Set.Ico 0 T, w s k = reducedSmoluchowskiSol A w₀ s k from
    h (clusterSize n) n le_rfl t ht
  intro N
  induction N with
  | zero =>
    intro k hk s hs
    have hk0 : k = 0 := clusterSize_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hk)
    subst hk0
    set c := dotProduct (fun i ↦ ((0 : Fin m → ℕ) i : ℝ)) (A *ᵥ totalMassVec w₀)
    have hsum_w : ∀ τ ∈ Set.Ico 0 T,
        (∑ r ∈ clusterBox (0 : Fin m → ℕ),
          coagKernel A r (0 - r) * w τ r * w τ (0 - r)) = 0 := by
      intro τ _
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hr0 : r = 0 := funext fun i ↦ Nat.eq_zero_of_le_zero (mem_clusterBox_iff.mp hr i)
      simp [hr0]
    have hsum_ref : ∀ τ ∈ Set.Ico 0 T,
        (∑ r ∈ clusterBox (0 : Fin m → ℕ),
          coagKernel A r (0 - r) * reducedSmoluchowskiSol A w₀ τ r *
            reducedSmoluchowskiSol A w₀ τ (0 - r)) = 0 := by
      intro τ _
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hr0 : r = 0 := funext fun i ↦ Nat.eq_zero_of_le_zero (mem_clusterBox_iff.mp hr i)
      simp [hr0]
    refine scalarLinearODE_unique_Ico (c := c) (w₀ := w₀ 0) (g := fun _ ↦ 0)
      (u := fun τ ↦ w τ 0) (v := fun τ ↦ reducedSmoluchowskiSol A w₀ τ 0)
      (hw.1 0) (reducedSmoluchowskiSol_zero_time A w₀ 0) ?_ ?_ hs
    · intro τ hτ
      have hd := hw.2 0 τ hτ
      rwa [hsum_w τ hτ, mul_zero, zero_sub, ← zero_sub] at hd
    · intro τ hτ
      have hd := (hasDerivAt_reducedSmoluchowskiSol A w₀ 0 τ).hasDerivWithinAt
        (s := Set.Ico 0 T)
      rwa [hsum_ref τ hτ, mul_zero, zero_sub, ← zero_sub] at hd
  | succ N ih =>
    intro k hk s hs
    set c := dotProduct (fun i ↦ (k i : ℝ)) (A *ᵥ totalMassVec w₀)
    set g : ℝ → ℝ := fun τ ↦ (1 / 2 : ℝ) * ∑ r ∈ clusterBox k,
      if r = 0 ∨ r = k then 0
      else coagKernel A r (k - r) * reducedSmoluchowskiSol A w₀ τ r *
        reducedSmoluchowskiSol A w₀ τ (k - r)
    have hsum_w : ∀ τ ∈ Set.Ico 0 T,
        (1 / 2 : ℝ) * (∑ r ∈ clusterBox k, coagKernel A r (k - r) * w τ r * w τ (k - r)) =
          g τ := by
      intro τ hτ
      congr 1
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      split_ifs with hrk
      · rcases hrk with rfl | rfl
        · simp
        · simp [coagKernel_apply]
      · push Not at hrk
        have hr_le : clusterSize r ≤ N :=
          Nat.lt_succ_iff.mp ((clusterSize_lt_of_mem_clusterBox hr hrk.2).trans_le hk)
        have hsub_le : clusterSize (k - r) ≤ N :=
          Nat.lt_succ_iff.mp ((clusterSize_sub_lt_of_mem_clusterBox hr hrk.1).trans_le hk)
        rw [ih r hr_le τ hτ, ih (k - r) hsub_le τ hτ]
    have hsum_ref : ∀ τ : ℝ,
        (1 / 2 : ℝ) * (∑ r ∈ clusterBox k, coagKernel A r (k - r) *
          reducedSmoluchowskiSol A w₀ τ r * reducedSmoluchowskiSol A w₀ τ (k - r)) = g τ := by
      intro τ
      congr 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      split_ifs with hrk
      · rcases hrk with rfl | rfl
        · simp
        · simp [coagKernel_apply]
      · rfl
    refine scalarLinearODE_unique_Ico (c := c) (w₀ := w₀ k) (g := g)
      (u := fun τ ↦ w τ k) (v := fun τ ↦ reducedSmoluchowskiSol A w₀ τ k)
      (hw.1 k) (reducedSmoluchowskiSol_zero_time A w₀ k) ?_ ?_ hs
    · intro τ hτ
      have hd := hw.2 k τ hτ
      rwa [hsum_w τ hτ] at hd
    · intro τ _
      have hd := (hasDerivAt_reducedSmoluchowskiSol A w₀ k τ).hasDerivWithinAt
        (s := Set.Ico 0 T)
      rwa [hsum_ref τ] at hd

/-- Global uniqueness of solutions to the reduced multicomponent Smoluchowski equation on
$[0, \infty)$. -/
theorem eq_reducedSmoluchowskiSol {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    {w₀ : (Fin m → ℕ) → ℝ} {w : ℝ → (Fin m → ℕ) → ℝ}
    (hw : IsGlobalReducedSmoluchowskiSolution A w₀ w)
    {t : ℝ} (ht : 0 ≤ t) (n : Fin m → ℕ) :
    w t n = reducedSmoluchowskiSol A w₀ t n :=
  eq_reducedSmoluchowskiSol_of_Ico (hw.to_isReducedSmoluchowskiSolution (t + 1)) n
    ⟨ht, lt_add_one t⟩

end ReducedWellPosedness

end Papers.arxiv_2401_12844
