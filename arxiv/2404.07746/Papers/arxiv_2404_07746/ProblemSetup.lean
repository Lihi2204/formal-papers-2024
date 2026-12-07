module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Cordiano, Bart De Schutter,
   "Scenario Reduction with Guarantees for Stochastic Optimal Control of Linear Systems",
   arXiv:2404.07746v1, https://arxiv.org/abs/2404.07746. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.ChanceConstrained.Partition
public import PaperLib.Optimization.Control.InvariantSet
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Data.Finset.Max

/-!
# Problem Setup and Lifted Horizon Dynamics (`arXiv:2404.07746v1`, Section II)

Formalizes the notation, discrete-time stochastic linear optimal control problem, discrete
scenario assumption, and compact lifted horizon representation from Section II of Cordiano and
De Schutter (`arXiv:2404.07746v1`, `root.tex:153-236`).

## Main declarations

- `Papers.arxiv_2404_07746.pontryaginDiff`: Pontryagin difference $A \ominus B$ of sets in an
  additive commutative group, with inclusion `(pontryaginDiff A B) + B ⊆ A`.
- `Papers.arxiv_2404_07746.l1Norm` and `Papers.arxiv_2404_07746.matrixL1Norm`: vector $\ell_1$
  norm and induced matrix $\ell_1$ norm, with submultiplicativity `l1Norm_mulVec_le`.
- `Papers.arxiv_2404_07746.liftedStateMat`, `liftedInputMat`, `liftedDisturbanceMat`: the
  prediction matrices $\mathbf{F}, \mathbf{G}, \mathbf{\Gamma}$ over horizon $N$, proved
  equivalent to `Matrix.disturbanceTrajectory` in `liftedTrajectory_eq_disturbanceTrajectory`.
- `Papers.arxiv_2404_07746.liftedCost`, `feasibleInputSet`, `optimalCost`: compact scenario
  cost $J(x_t, \mathbf{u}_t, \tilde{\mathbb{P}})$, chance-constrained feasible set
  $\mathcal{F}(x_t, \tilde{\mathbb{P}})$ (bridged to `ChanceConstrained.IsWeightedJCCFeasible`),
  and optimal value $J^\star(x_t, \tilde{\mathbb{P}})$.

## Source correspondence

- Section II-A (`Notation`, `root.tex:155-157`): Pontryagin difference $A \ominus B$, Minkowski
  sum $A \oplus B$, $\ell_1$-norm $\|\cdot\|_1$, and block-diagonal matrices.
- Section II-B (`Problem statement`, `root.tex:158-236`): Eq. (1) (`root.tex:160`),
  Eqs. (2)–(4) (`root.tex:165-172`), Assumption 1 (`root.tex:177`), problem (5a)–(5e)
  (`root.tex:183-192`), lifted vectors Eq. (6) (`root.tex:201`), lifted dynamics Eq. (13)
  (`root.tex:214`), polytopic sets $\mathcal{X}_N, \mathcal{U}_N$, and compact formulation
  Eqs. (14)–(16) (`root.tex:221-234`).

## Formalization Notes

None for Section II.
-/

public section

namespace Papers.arxiv_2404_07746

open scoped Pointwise

/-! ### 1. Pontryagin difference and Minkowski sum -/

section Pontryagin

variable {E : Type*} [AddCommGroup E]

/-- Pontryagin (Minkowski) difference $A \ominus B = \{x \in E : \forall b \in B,\, x + b \in A\}$,
written `A ⊖ B` in Section II-A of `arXiv:2404.07746v1` (`root.tex:156`). -/
def pontryaginDiff (A B : Set E) : Set E :=
  {x : E | ∀ b ∈ B, x + b ∈ A}

/-- Definitional unfolding for `pontryaginDiff`. -/
theorem pontryaginDiff_def (A B : Set E) :
    pontryaginDiff A B = {x : E | ∀ b ∈ B, x + b ∈ A} := by rfl

@[simp]
lemma mem_pontryaginDiff_iff {A B : Set E} {x : E} :
    x ∈ pontryaginDiff A B ↔ ∀ b ∈ B, x + b ∈ A := Iff.rfl

/-- Fundamental Pontryagin inclusion $(A \ominus B) \oplus B \subseteq A$ used in the proof of
Theorem 1 (Eq. (21), `root.tex:327-336`). -/
theorem pontryaginDiff_add_subset (A B : Set E) :
    pontryaginDiff A B + B ⊆ A := by
  rintro _ ⟨x, hx, b, hb, rfl⟩
  exact hx b hb

/-- Elementwise form of $(A \ominus B) \oplus B \subseteq A$: if $x \in A \ominus B$ and $b \in B$,
then $x + b \in A$. -/
lemma add_mem_of_mem_pontryaginDiff {A B : Set E} {x b : E}
    (hx : x ∈ pontryaginDiff A B) (hb : b ∈ B) : x + b ∈ A :=
  hx b hb

@[simp]
lemma pontryaginDiff_empty (A : Set E) : pontryaginDiff A ∅ = Set.univ := by
  ext x; simp

end Pontryagin

/-! ### 2. Vector and induced matrix $\ell_1$ norms -/

section L1Norm

/-- Vector $\ell_1$-norm $\|v\|_1 = \sum_{i \in \iota} |v_i|$ on finite-dimensional real coordinate
spaces `ι → ℝ`. -/
def l1Norm {ι : Type*} [Fintype ι] (v : ι → ℝ) : ℝ :=
  ∑ i : ι, |v i|

/-- Definitional unfolding for `l1Norm`. -/
theorem l1Norm_def {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    l1Norm v = ∑ i : ι, |v i| := by rfl

@[simp]
lemma l1Norm_zero {ι : Type*} [Fintype ι] : l1Norm (0 : ι → ℝ) = 0 := by
  simp [l1Norm]

lemma l1Norm_nonneg {ι : Type*} [Fintype ι] (v : ι → ℝ) : 0 ≤ l1Norm v :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

theorem l1Norm_neg {ι : Type*} [Fintype ι] (v : ι → ℝ) : l1Norm (-v) = l1Norm v := by
  simp [l1Norm, abs_neg]

theorem l1Norm_smul {ι : Type*} [Fintype ι] (c : ℝ) (v : ι → ℝ) :
    l1Norm (c • v) = |c| * l1Norm v := by
  simp [l1Norm, abs_mul, Finset.mul_sum]

theorem l1Norm_add_le {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    l1Norm (u + v) ≤ l1Norm u + l1Norm v := by
  simp only [l1Norm, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ abs_add_le (u i) (v i)

theorem l1Norm_sub_le {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    l1Norm (u - v) ≤ l1Norm u + l1Norm v := by
  simpa [sub_eq_add_neg, l1Norm_neg] using l1Norm_add_le u (-v)

theorem abs_l1Norm_sub_le {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    |l1Norm u - l1Norm v| ≤ l1Norm (u - v) := by
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have h := l1Norm_add_le (v - u) u
    have hneg : l1Norm (v - u) = l1Norm (u - v) := by rw [← l1Norm_neg, neg_sub]
    rw [sub_add_cancel, hneg] at h
    exact neg_le_sub_iff_le_add.mpr (by simpa [add_comm] using h)
  · have h := l1Norm_add_le (u - v) v
    rw [sub_add_cancel] at h
    exact sub_le_iff_le_add.mpr (by simpa [add_comm] using h)

/-- Induced matrix $\ell_1$-norm $\|M\|_1 = \max_j \sum_i |M_{i, j}|$ (maximum absolute column
sum) for nonempty column index type `β`. -/
def matrixL1Norm {α β : Type*} [Fintype α] [Fintype β] [Nonempty β]
    (M : Matrix α β ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun j : β ↦ ∑ i : α, |M i j|

/-- Definitional unfolding for `matrixL1Norm`. -/
theorem matrixL1Norm_def {α β : Type*} [Fintype α] [Fintype β] [Nonempty β]
    (M : Matrix α β ℝ) :
    matrixL1Norm M = Finset.univ.sup' Finset.univ_nonempty fun j : β ↦ ∑ i : α, |M i j| := by rfl

lemma matrixL1Norm_nonneg {α β : Type*} [Fintype α] [Fintype β] [Nonempty β]
    (M : Matrix α β ℝ) : 0 ≤ matrixL1Norm M := by
  obtain ⟨j₀⟩ := ‹Nonempty β›
  exact le_trans (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (Finset.le_sup' (fun j : β ↦ ∑ i : α, |M i j|) (Finset.mem_univ j₀))

lemma col_l1Norm_le_matrixL1Norm {α β : Type*} [Fintype α] [Fintype β] [Nonempty β]
    (M : Matrix α β ℝ) (j : β) :
    ∑ i : α, |M i j| ≤ matrixL1Norm M :=
  Finset.le_sup' (fun c : β ↦ ∑ i : α, |M i c|) (Finset.mem_univ j)

/-- Submultiplicative bound $\|M v\|_1 \le \|M\|_1 \|v\|_1$ used in Remark 3
(Eq. (36), `root.tex:394-398`). -/
theorem l1Norm_mulVec_le {α β : Type*} [Fintype α] [Fintype β] [Nonempty β]
    (M : Matrix α β ℝ) (v : β → ℝ) :
    l1Norm (Matrix.mulVec M v) ≤ matrixL1Norm M * l1Norm v := by
  calc
    l1Norm (Matrix.mulVec M v) = ∑ i : α, |∑ j : β, M i j * v j| := by
      simp [l1Norm, Matrix.mulVec, dotProduct]
    _ ≤ ∑ i : α, ∑ j : β, |M i j| * |v j| := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simpa [abs_mul] using Finset.abs_sum_le_sum_abs (fun j ↦ M i j * v j) Finset.univ
    _ = ∑ j : β, (∑ i : α, |M i j|) * |v j| := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_mul]
    _ ≤ ∑ j : β, matrixL1Norm M * |v j| := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      exact mul_le_mul_of_nonneg_right (col_l1Norm_le_matrixL1Norm M j) (abs_nonneg _)
    _ = matrixL1Norm M * l1Norm v := by
      rw [← Finset.mul_sum, l1Norm]

end L1Norm

/-! ### 3. Stacked horizon vectors, prediction matrices, and lifted dynamics -/

section LiftedDynamics

variable {R : Type*}

/-- Stack a finite horizon sequence `z : Fin N → (ι → R)` into a single column vector over
`Fin N × ι` (corresponding to Eq. (6), `root.tex:201`). -/
def stackHorizon {N : ℕ} {ι : Type*} (z : Fin N → (ι → R)) : Fin N × ι → R :=
  fun p ↦ z p.1 p.2

/-- Unstack a lifted horizon vector `v : Fin N × ι → R` back into a step-indexed trajectory
`Fin N → (ι → R)`. -/
def unstackHorizon {N : ℕ} {ι : Type*} (v : Fin N × ι → R) : Fin N → (ι → R) :=
  fun k i ↦ v (k, i)

@[simp]
lemma stackHorizon_apply {N : ℕ} {ι : Type*} (z : Fin N → (ι → R)) (k : Fin N) (i : ι) :
    stackHorizon z (k, i) = z k i := by rfl

@[simp]
lemma unstackHorizon_apply {N : ℕ} {ι : Type*} (v : Fin N × ι → R) (k : Fin N) (i : ι) :
    unstackHorizon v k i = v (k, i) := by rfl

@[simp]
lemma unstackHorizon_stackHorizon {N : ℕ} {ι : Type*} (z : Fin N → (ι → R)) :
    unstackHorizon (stackHorizon z) = z := by rfl

@[simp]
lemma stackHorizon_unstackHorizon {N : ℕ} {ι : Type*} (v : Fin N × ι → R) :
    stackHorizon (unstackHorizon v) = v := by rfl

/-- The $\ell_1$-norm of a stacked horizon vector equals the sum of step-wise $\ell_1$-norms
(connecting Eq. (5a), `root.tex:185`, with Eq. (15), `root.tex:226`). -/
theorem l1Norm_stackHorizon {N : ℕ} {ι : Type*} [Fintype ι] (z : Fin N → (ι → ℝ)) :
    l1Norm (stackHorizon z) = ∑ k : Fin N, l1Norm (z k) := by
  simp only [l1Norm, Fintype.sum_prod_type, stackHorizon_apply]

variable [CommRing R]

/-- Lifted state transition matrix $\mathbf{F}$ over horizon $N$, whose $(k, r)$ block is
$A^{k+1}$ (Eq. (13), `root.tex:214`). -/
def liftedStateMat {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (N : ℕ) :
    Matrix (Fin N × Fin n) (Fin n) R :=
  Matrix.of fun p c ↦ (A ^ (p.1.val + 1)) p.2 c

/-- Definitional unfolding for `liftedStateMat`. -/
theorem liftedStateMat_def {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (N : ℕ) :
    liftedStateMat A N = Matrix.of fun p c ↦ (A ^ (p.1.val + 1)) p.2 c := by rfl

/-- Lifted input prediction matrix $\mathbf{G}$ over horizon $N$, whose $(k, r)$ block is
$A^{k - r} B$ for $r \le k$ and $0$ otherwise (Eq. (13), `root.tex:214`). -/
def liftedInputMat {n m : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (B : Matrix (Fin n) (Fin m) R) (N : ℕ) :
    Matrix (Fin N × Fin n) (Fin N × Fin m) R :=
  Matrix.of fun p q ↦
    if q.1.val ≤ p.1.val then ((A ^ (p.1.val - q.1.val)) * B) p.2 q.2 else 0

/-- Definitional unfolding for `liftedInputMat`. -/
theorem liftedInputMat_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (B : Matrix (Fin n) (Fin m) R) (N : ℕ) :
    liftedInputMat A B N =
      Matrix.of fun p q ↦
        if q.1.val ≤ p.1.val then ((A ^ (p.1.val - q.1.val)) * B) p.2 q.2 else 0 := by rfl

/-- Lifted disturbance prediction matrix $\mathbf{\Gamma}$ over horizon $N$, whose $(k, r)$ block
is $A^{k - r}$ for $r \le k$ and $0$ otherwise (Eq. (13), `root.tex:214`). -/
def liftedDisturbanceMat {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (N : ℕ) :
    Matrix (Fin N × Fin n) (Fin N × Fin n) R :=
  Matrix.of fun p q ↦
    if q.1.val ≤ p.1.val then (A ^ (p.1.val - q.1.val)) p.2 q.2 else 0

/-- Definitional unfolding for `liftedDisturbanceMat`. -/
theorem liftedDisturbanceMat_def {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (N : ℕ) :
    liftedDisturbanceMat A N =
      Matrix.of fun p q ↦
        if q.1.val ≤ p.1.val then (A ^ (p.1.val - q.1.val)) p.2 q.2 else 0 := by rfl

private lemma fin_sum_ite_le {α : Type*} [AddCommMonoid α] (N k : ℕ) (hk : k < N)
    (f : ℕ → α) :
    (∑ r : Fin N, if r.val ≤ k then f r.val else 0) =
      ∑ r ∈ Finset.range (k + 1), f r := by
  rw [Finset.sum_fin_eq_sum_range]
  have hsub : Finset.range (k + 1) ⊆ Finset.range N :=
    Finset.range_mono (Nat.succ_le_of_lt hk)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hrN : r < N := lt_of_le_of_lt hrk hk
    simp [hrN, hrk]
  · intro r _ hr
    have hrk : ¬ r ≤ k := fun h ↦ hr (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
    simp [hrk]

/-- **Lifted horizon trajectory identity** (Eq. (13), `root.tex:214`): stacking the states
$x_{t+1}, \dots, x_{t+N}$ generated by `Matrix.disturbanceTrajectory A B 1 x_t u η` equals
$\mathbf{F} x_t + \mathbf{G} \mathbf{u}_t + \mathbf{\Gamma} \boldsymbol{\eta}_t$. -/
theorem liftedTrajectory_eq_disturbanceTrajectory {n m N : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (B : Matrix (Fin n) (Fin m) R)
    (x₀ : Fin n → R) (u : ℕ → Fin m → R) (η : ℕ → Fin n → R) :
    stackHorizon (fun k : Fin N ↦
        Matrix.disturbanceTrajectory A B 1 x₀ u η (k.val + 1)) =
      Matrix.mulVec (liftedStateMat A N) x₀ +
        Matrix.mulVec (liftedInputMat A B N) (stackHorizon (fun k : Fin N ↦ u k.val)) +
        Matrix.mulVec (liftedDisturbanceMat A N) (stackHorizon (fun k : Fin N ↦ η k.val)) := by
  classical
  ext ⟨k, i⟩
  rw [stackHorizon_apply, Matrix.disturbanceTrajectory_eq_pow_add_sum]
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, stackHorizon_apply]
  have hF : (∑ c : Fin n, liftedStateMat A N (k, i) c * x₀ c) =
      (Matrix.mulVec (A ^ (k.val + 1)) x₀) i := by
    simp [liftedStateMat, Matrix.mulVec, dotProduct]
  have hG : (∑ r : Fin N, ∑ c : Fin m,
      liftedInputMat A B N (k, i) (r, c) * u r.val c) =
      ∑ r ∈ Finset.range (k.val + 1),
        (Matrix.mulVec (A ^ (k.val - r)) (Matrix.mulVec B (u r))) i := by
    have hinner : ∀ r : Fin N,
        (∑ c : Fin m, liftedInputMat A B N (k, i) (r, c) * u r.val c) =
          if r.val ≤ k.val then
            (Matrix.mulVec (A ^ (k.val - r.val)) (Matrix.mulVec B (u r.val))) i
          else 0 := by
      intro r
      by_cases hr : r ≤ k
      · have hr' : r.val ≤ k.val := hr
        rw [Matrix.mulVec_mulVec]
        simp only [liftedInputMat, Matrix.of_apply, hr', ↓reduceIte, Matrix.mulVec, dotProduct]
      · have hr' : ¬ r.val ≤ k.val := hr
        simp only [liftedInputMat, Matrix.of_apply, hr', ↓reduceIte, zero_mul,
          Finset.sum_const_zero]
    simp_rw [hinner]
    exact fin_sum_ite_le N k.val k.isLt
      (fun r ↦ (Matrix.mulVec (A ^ (k.val - r)) (Matrix.mulVec B (u r))) i)
  have hGamma : (∑ r : Fin N, ∑ c : Fin n,
      liftedDisturbanceMat A N (k, i) (r, c) * η r.val c) =
      ∑ r ∈ Finset.range (k.val + 1),
        (Matrix.mulVec (A ^ (k.val - r))
          (Matrix.mulVec (1 : Matrix (Fin n) (Fin n) R) (η r))) i := by
    have hinner : ∀ r : Fin N,
        (∑ c : Fin n, liftedDisturbanceMat A N (k, i) (r, c) * η r.val c) =
          if r.val ≤ k.val then
            (Matrix.mulVec (A ^ (k.val - r.val)) (Matrix.mulVec 1 (η r.val))) i
          else 0 := by
      intro r
      by_cases hr : r ≤ k
      · have hr' : r.val ≤ k.val := hr
        rw [Matrix.one_mulVec]
        simp only [liftedDisturbanceMat, Matrix.of_apply, hr', ↓reduceIte, Matrix.mulVec,
          dotProduct]
      · have hr' : ¬ r.val ≤ k.val := hr
        simp only [liftedDisturbanceMat, Matrix.of_apply, hr', ↓reduceIte, zero_mul,
          Finset.sum_const_zero]
    simp_rw [hinner]
    exact fin_sum_ite_le N k.val k.isLt
      (fun r ↦ (Matrix.mulVec (A ^ (k.val - r)) (Matrix.mulVec 1 (η r))) i)
  rw [hF, hG, hGamma, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Matrix.mulVec_add, Pi.add_apply]
  simp

/-- Trajectory predictor induced by a stacked control vector `uVec : Fin N × Fin m → R` and
stacked scenario realization `etaVec : Fin N × Fin n → R` from initial state `x₀ : Fin n → R`:
$\mathbf{x}(x_0, \mathbf{u}, \boldsymbol{\eta}) = \mathbf{F} x_0 + \mathbf{G} \mathbf{u} +
\mathbf{\Gamma} \boldsymbol{\eta}$ (Eq. (13), `root.tex:214`). -/
def predictedHorizonState {n m N : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (B : Matrix (Fin n) (Fin m) R)
    (x₀ : Fin n → R) (uVec : Fin N × Fin m → R) (etaVec : Fin N × Fin n → R) :
    Fin N × Fin n → R :=
  Matrix.mulVec (liftedStateMat A N) x₀ +
    Matrix.mulVec (liftedInputMat A B N) uVec +
    Matrix.mulVec (liftedDisturbanceMat A N) etaVec

/-- Definitional unfolding for `predictedHorizonState`. -/
theorem predictedHorizonState_def {n m N : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (B : Matrix (Fin n) (Fin m) R)
    (x₀ : Fin n → R) (uVec : Fin N × Fin m → R) (etaVec : Fin N × Fin n → R) :
    predictedHorizonState A B x₀ uVec etaVec =
      Matrix.mulVec (liftedStateMat A N) x₀ +
        Matrix.mulVec (liftedInputMat A B N) uVec +
        Matrix.mulVec (liftedDisturbanceMat A N) etaVec := by rfl

/-- Difference of two predicted trajectories sharing the same initial state $x_0$ and control
input $\mathbf{u}$ equals $\mathbf{\Gamma}(\boldsymbol{\eta}_1 - \boldsymbol{\eta}_2)$. -/
theorem predictedHorizonState_sub {n m N : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (B : Matrix (Fin n) (Fin m) R)
    (x₀ : Fin n → R) (uVec : Fin N × Fin m → R)
    (eta₁ eta₂ : Fin N × Fin n → R) :
    predictedHorizonState A B x₀ uVec eta₁ - predictedHorizonState A B x₀ uVec eta₂ =
      Matrix.mulVec (liftedDisturbanceMat A N) (eta₁ - eta₂) := by
  simp only [predictedHorizonState, add_sub_add_left_eq_sub, Matrix.mulVec_sub]

end LiftedDynamics

/-! ### 4. Polytopic constraints, cost function, and chance-constrained feasible set -/

section ProblemFormulation

/-- Polytopic set $\{x \in \mathbb{R}^\iota : H x \le h\}$ (Eqs. (3)–(4), `root.tex:170-173`). -/
def polytopeSet {ι κ : Type*} [Fintype ι] (H : Matrix κ ι ℝ) (h : κ → ℝ) : Set (ι → ℝ) :=
  {x : ι → ℝ | ∀ i : κ, Matrix.mulVec H x i ≤ h i}

@[simp]
lemma mem_polytopeSet_iff {ι κ : Type*} [Fintype ι] {H : Matrix κ ι ℝ} {h : κ → ℝ}
    {x : ι → ℝ} :
    x ∈ polytopeSet H h ↔ ∀ i : κ, Matrix.mulVec H x i ≤ h i := Iff.rfl

/-- Block-diagonal horizon constraint matrix $\mathbf{H} = \mathrm{diag}(H, \dots, H)$ over $N$
steps (`root.tex:218`). -/
def liftedPolytopeMat {d q : ℕ}
    (H : Matrix (Fin q) (Fin d) ℝ) (N : ℕ) :
    Matrix (Fin N × Fin q) (Fin N × Fin d) ℝ :=
  Matrix.of fun p r ↦ if p.1 = r.1 then H p.2 r.2 else 0

/-- Definitional unfolding for `liftedPolytopeMat`. -/
theorem liftedPolytopeMat_def {d q : ℕ}
    (H : Matrix (Fin q) (Fin d) ℝ) (N : ℕ) :
    liftedPolytopeMat H N =
      Matrix.of fun p r ↦ if p.1 = r.1 then H p.2 r.2 else 0 := by rfl

/-- Stacked horizon constraint vector $\mathbf{h} = [h^\top, \dots, h^\top]^\top$ over $N$
steps. -/
def liftedPolytopeVec {q : ℕ} (h : Fin q → ℝ) (N : ℕ) : Fin N × Fin q → ℝ :=
  fun p ↦ h p.2

/-- Definitional unfolding for `liftedPolytopeVec`. -/
theorem liftedPolytopeVec_def {q : ℕ} (h : Fin q → ℝ) (N : ℕ) :
    liftedPolytopeVec h N = fun p ↦ h p.2 := by rfl

/-- Membership in the lifted horizon polytope $\mathcal{X}_N = \{\mathbf{x} : \mathbf{H}_x
\mathbf{x} \le \mathbf{h}_x\}$ holds iff each step $k$ belongs to
$\mathcal{X} = \{x : H_x x \le h_x\}$. -/
theorem stackHorizon_mem_liftedPolytope_iff {d q N : ℕ}
    {H : Matrix (Fin q) (Fin d) ℝ} {h : Fin q → ℝ} (z : Fin N → (Fin d → ℝ)) :
    stackHorizon z ∈ polytopeSet (liftedPolytopeMat H N) (liftedPolytopeVec h N) ↔
      ∀ k : Fin N, z k ∈ polytopeSet H h := by
  simp only [mem_polytopeSet_iff, liftedPolytopeVec, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, liftedPolytopeMat, Matrix.of_apply, stackHorizon_apply,
    ite_mul, zero_mul]
  constructor
  · intro hz k i
    have hk := hz (k, i)
    rw [Finset.sum_comm] at hk
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hk
    exact hk
  · intro hz ⟨k, i⟩
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    exact hz k i

/-- Scenario-based optimal control objective $J(x_t, \mathbf{u}_t, \tilde{\mathbb{P}}) =
\sum_{j=1}^{\tilde{M}} \tilde{p}^{(j)} (\|\tilde{\mathbf{x}}^{(j)}_t\|_1 + \|\mathbf{u}_t\|_1)$
(Eq. (15), `root.tex:226`). -/
def liftedCost {n m N M : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (p : Fin M → ℝ) (eta : Fin M → (Fin N × Fin n → ℝ))
    (x₀ : Fin n → ℝ) (uVec : Fin N × Fin m → ℝ) : ℝ :=
  ∑ j : Fin M, p j * (l1Norm (predictedHorizonState A B x₀ uVec (eta j)) + l1Norm uVec)

/-- Definitional unfolding for `liftedCost`. -/
theorem liftedCost_def {n m N M : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (p : Fin M → ℝ) (eta : Fin M → (Fin N × Fin n → ℝ))
    (x₀ : Fin n → ℝ) (uVec : Fin N × Fin m → ℝ) :
    liftedCost A B p eta x₀ uVec =
      ∑ j : Fin M,
        p j * (l1Norm (predictedHorizonState A B x₀ uVec (eta j)) + l1Norm uVec) := by rfl

lemma liftedCost_nonneg {n m N M : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {p : Fin M → ℝ} (hp : ∀ j, 0 ≤ p j) (eta : Fin M → (Fin N × Fin n → ℝ))
    (x₀ : Fin n → ℝ) (uVec : Fin N × Fin m → ℝ) :
    0 ≤ liftedCost A B p eta x₀ uVec := by
  refine Finset.sum_nonneg fun j _ ↦ ?_
  exact mul_nonneg (hp j) (add_nonneg (l1Norm_nonneg _) (l1Norm_nonneg _))

/-- Simplified form of `liftedCost` when $\sum_{j=1}^M p^{(j)} = 1$: the control cost
$\|\mathbf{u}_t\|_1$ factors out of the expectation. -/
theorem liftedCost_eq_sum_state_add_input {n m N M : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {p : Fin M → ℝ} (hsum : ∑ j : Fin M, p j = 1)
    (eta : Fin M → (Fin N × Fin n → ℝ)) (x₀ : Fin n → ℝ) (uVec : Fin N × Fin m → ℝ) :
    liftedCost A B p eta x₀ uVec =
      (∑ j : Fin M,
        p j * l1Norm (predictedHorizonState A B x₀ uVec (eta j))) + l1Norm uVec := by
  simp only [liftedCost, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul]

/-- Chance-constrained feasible input set $\mathcal{F}(x_t, \tilde{\mathbb{P}})$
(Eq. (16), `root.tex:229-234`): $\mathbf{u}_t \in \mathcal{U}_N$ and $\sum_{j=1}^{\tilde{M}}
\tilde{p}^{(j)} \mathbf{1}_{\tilde{\mathbf{x}}^{(j)}_t \in \mathcal{X}_N} \ge 1 - \varepsilon$. -/
def feasibleInputSet {n m N M : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (X_N : Set (Fin N × Fin n → ℝ)) (U_N : Set (Fin N × Fin m → ℝ))
    (p : Fin M → ℝ) (eta : Fin M → (Fin N × Fin n → ℝ))
    (ε : ℝ) (x₀ : Fin n → ℝ) : Set (Fin N × Fin m → ℝ) :=
  {uVec : Fin N × Fin m → ℝ |
    uVec ∈ U_N ∧
      1 - ε ≤ ∑ j : Fin M, p j * Set.indicator X_N (fun _ ↦ (1 : ℝ))
        (predictedHorizonState A B x₀ uVec (eta j))}

@[simp]
lemma mem_feasibleInputSet_iff {n m N M : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {X_N : Set (Fin N × Fin n → ℝ)} {U_N : Set (Fin N × Fin m → ℝ)}
    {p : Fin M → ℝ} {eta : Fin M → (Fin N × Fin n → ℝ)}
    {ε : ℝ} {x₀ : Fin n → ℝ} {uVec : Fin N × Fin m → ℝ} :
    uVec ∈ feasibleInputSet A B X_N U_N p eta ε x₀ ↔
      uVec ∈ U_N ∧
        1 - ε ≤ ∑ j : Fin M, p j * Set.indicator X_N (fun _ ↦ (1 : ℝ))
          (predictedHorizonState A B x₀ uVec (eta j)) := Iff.rfl

/-- Bridge connecting `feasibleInputSet` directly to the canonical `PaperLib` joint
chance-constrained feasibility predicate `ChanceConstrained.IsWeightedJCCFeasible`. -/
theorem mem_feasibleInputSet_iff_isWeightedJCCFeasible {n m N M : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {X_N : Set (Fin N × Fin n → ℝ)} {U_N : Set (Fin N × Fin m → ℝ)}
    {p : Fin M → ℝ} {eta : Fin M → (Fin N × Fin n → ℝ)}
    {ε : ℝ} {x₀ : Fin n → ℝ} {uVec : Fin N × Fin m → ℝ} :
    uVec ∈ feasibleInputSet A B X_N U_N p eta ε x₀ ↔
      ChanceConstrained.IsWeightedJCCFeasible U_N
        (fun j : Fin M ↦ {u | predictedHorizonState A B x₀ u (eta j) ∈ X_N}) p ε uVec := by
  classical
  rw [mem_feasibleInputSet_iff, ChanceConstrained.isWeightedJCCFeasible_iff]
  refine and_congr_right fun _ ↦ ?_
  have hsum :
      (∑ j : Fin M, p j * Set.indicator X_N (fun _ ↦ (1 : ℝ))
        (predictedHorizonState A B x₀ uVec (eta j))) =
      ∑ j ∈ ChanceConstrained.feasibleScenarios
        (fun j : Fin M ↦ {u | predictedHorizonState A B x₀ u (eta j) ∈ X_N}) uVec, p j := by
    rw [← Finset.sum_subset (Finset.subset_univ _)]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [ChanceConstrained.mem_feasibleScenarios_iff, Set.mem_ofPred_eq] at hj
      simp [Set.indicator_of_mem hj]
    · intro j _ hj
      rw [ChanceConstrained.mem_feasibleScenarios_iff, Set.mem_ofPred_eq] at hj
      simp [Set.indicator_of_notMem hj]
  rw [hsum]

/-- Optimal cost $J^\star(x_t, \tilde{\mathbb{P}}) = \inf_{\mathbf{u} \in \mathcal{F}(x_t,
\tilde{\mathbb{P}})} J(x_t, \mathbf{u}, \tilde{\mathbb{P}})$ (Eqs. (14) and (25),
`root.tex:221,352`). -/
noncomputable def optimalCost {n m N M : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (X_N : Set (Fin N × Fin n → ℝ)) (U_N : Set (Fin N × Fin m → ℝ))
    (p : Fin M → ℝ) (eta : Fin M → (Fin N × Fin n → ℝ))
    (ε : ℝ) (x₀ : Fin n → ℝ) : ℝ :=
  sInf (liftedCost A B p eta x₀ '' feasibleInputSet A B X_N U_N p eta ε x₀)

/-- Definitional unfolding for `optimalCost`. -/
theorem optimalCost_def {n m N M : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (X_N : Set (Fin N × Fin n → ℝ)) (U_N : Set (Fin N × Fin m → ℝ))
    (p : Fin M → ℝ) (eta : Fin M → (Fin N × Fin n → ℝ))
    (ε : ℝ) (x₀ : Fin n → ℝ) :
    optimalCost A B X_N U_N p eta ε x₀ =
      sInf (liftedCost A B p eta x₀ '' feasibleInputSet A B X_N U_N p eta ε x₀) := by rfl

lemma optimalCost_le_of_mem {n m N M : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (X_N : Set (Fin N × Fin n → ℝ)) (U_N : Set (Fin N × Fin m → ℝ))
    {p : Fin M → ℝ} (hp : ∀ j, 0 ≤ p j) (eta : Fin M → (Fin N × Fin n → ℝ))
    (ε : ℝ) (x₀ : Fin n → ℝ) {uVec : Fin N × Fin m → ℝ}
    (hu : uVec ∈ feasibleInputSet A B X_N U_N p eta ε x₀) :
    optimalCost A B X_N U_N p eta ε x₀ ≤ liftedCost A B p eta x₀ uVec := by
  refine csInf_le ⟨0, ?_⟩ ⟨uVec, hu, rfl⟩
  rintro _ ⟨v, _, rfl⟩
  exact liftedCost_nonneg A B hp eta x₀ v

end ProblemFormulation

end Papers.arxiv_2404_07746

end
