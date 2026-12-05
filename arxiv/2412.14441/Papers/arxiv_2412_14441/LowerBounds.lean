module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin F. Stout, "Fine-Grained Computation
   in 3-Space: Matrix Multiplication and Graph Problems", arXiv:2412.14441,
   https://arxiv.org/abs/2412.14441. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_14441.MeshModel
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Information-Propagation and Work-Volume Lower Bounds in 2-Space and 3-Space

This module proves the lower bounds in Section 3 (`sec:2dmult`, `sec:3dmult`) of Quentin F. Stout,
"Fine-Grained Computation in 3-Space: Matrix Multiplication and Graph Problems"
(`arXiv:2412.14441`):

1. **Gentleman's 2-D lower bound** (Section 3.1): multiplying `n × n` matrices over any nontrivial
   semiring on a 2-D mesh of any size (with at most one entry of `A` and one entry of `B` per
   processor) requires `4 * T + 1 ≥ n` (`Ω(n)` time).
2. **Gentleman's 3-D lower bound** (Section 3.2, optimality of Theorem 2): multiplying `n × n`
   matrices over any nontrivial semiring on a 3-D mesh of any size requires `(4 * T + 1)^3 ≥ n^2`
   (`Ω(n^{2/3})` time).
3. **Linear-speedup and universal 3-space lower bounds for general `(⊕, ⊗)` matrix multiplication**
   (optimality of Theorem 1): any polymorphic algebraic 3-D mesh algorithm computing general
   `(⊕, ⊗)` `n × n` matrix multiplication with per-processor multiplication budget `opBudget`
   satisfies both `n^3 ≤ opBudget * T * L^3` (`Ω(n^{3-α})` on a mesh of size `Θ(n^α)`) and
   `n^3 ≤ opBudget * T * (8 * T + 1)^3` (`Ω(n^{3/4})` on a 3-D mesh of *any* size `L`).

## Main results

* `Papers.arxiv_2412_14441.gentleman_lower_bound_2D`
* `Papers.arxiv_2412_14441.gentleman_lower_bound_3D`
* `Papers.arxiv_2412_14441.generalMatMul_linear_speedup_lower_bound_3D`
* `Papers.arxiv_2412_14441.generalMatMul_universal_lower_bound_3D`
-/

public section

namespace Papers.arxiv_2412_14441

/-! ### Gentleman's Communication Lower Bounds in 2-D and 3-D -/

private def basisMat {R : Type*} [Zero R] [One R] {n : ℕ} (a b : Fin n) :
    Matrix (Fin n) (Fin n) R :=
  fun i j => if i = a ∧ j = b then 1 else 0

private theorem basisMat_mul_apply {R : Type*} [Semiring R] {n : ℕ} (i k j : Fin n) :
    (basisMat (R := R) i k * basisMat (R := R) k j) i j = 1 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single k]
  · simp [basisMat]
  · intro b _ hb
    simp [basisMat, hb]
  · intro hk
    exact False.elim (hk (Finset.mem_univ k))

/-- **Gentleman's 2-D Lower Bound** (`arXiv:2412.14441`, Section 3.1):
any synchronous 2-D mesh algorithm of arbitrary side length `L` and arbitrary local state `State`
that computes `n × n` matrix multiplication over a nontrivial semiring `R` — with each entry of `A`
stored at a distinct processor (`Function.Injective posA`) and each entry of `B` stored at a
distinct processor (`Function.Injective posB`), without duplicating entries across processors —
requires `n ≤ 4 * P.steps + 1`. -/
theorem gentleman_lower_bound_2D {L n : ℕ} {State R : Type*} [Semiring R] [Nontrivial R]
    (P : Mesh2D L State)
    (posA posB posC : Fin n × Fin n → Coord2D L)
    (hposA : Function.Injective posA)
    (init : Matrix (Fin n) (Fin n) R → Matrix (Fin n) (Fin n) R → Coord2D L → State)
    (hinitA : ∀ A₁ A₂ B q, (∀ i k, posA (i, k) = q → A₁ i k = A₂ i k) →
      init A₁ B q = init A₂ B q)
    (hinitB : ∀ A B₁ B₂ q, (∀ k j, posB (k, j) = q → B₁ k j = B₂ k j) →
      init A B₁ q = init A B₂ q)
    (read : State → R)
    (hcorrect : ∀ A B i j, read (P.run (init A B) (posC (i, j))) = (A * B) i j) :
    n ≤ 4 * P.steps + 1 := by
  by_cases hn : n = 0
  · subst hn; omega
  have hpos : 0 < n := Nat.pos_of_ne_zero hn
  have hdistA : ∀ i k j : Fin n, dist2D (posC (i, j)) (posA (i, k)) ≤ P.steps := by
    intro i k j
    by_contra hgt
    have hagree : ∀ q, dist2D (posC (i, j)) q ≤ P.steps →
        init (0 : Matrix (Fin n) (Fin n) R) (basisMat k j) q =
        init (basisMat i k) (basisMat k j) q := by
      intro q hq
      apply hinitA
      intro i' k' hposEq
      have hne : (i', k') ≠ (i, k) := by
        intro heq
        rw [heq] at hposEq
        exact hgt (hposEq ▸ hq)
      simp only [Matrix.zero_apply, basisMat]
      split
      · next h => exact False.elim (hne (Prod.ext h.1 h.2))
      · rfl
    have heq := mesh2D_lightCone P.trans P.steps (posC (i, j)) hagree
    have h0 := hcorrect 0 (basisMat k j) i j
    have h1 := hcorrect (basisMat i k) (basisMat k j) i j
    rw [Matrix.zero_mul, Matrix.zero_apply] at h0
    rw [basisMat_mul_apply (R := R)] at h1
    change read (Mesh2D.runSteps P.trans P.steps (init 0 (basisMat k j)) (posC (i, j))) = 0 at h0
    change read (Mesh2D.runSteps P.trans P.steps (init (basisMat i k) (basisMat k j))
      (posC (i, j))) = 1 at h1
    rw [heq] at h0
    exact zero_ne_one (h0.symm.trans h1)
  have hdistB : ∀ i k j : Fin n, dist2D (posC (i, j)) (posB (k, j)) ≤ P.steps := by
    intro i k j
    by_contra hgt
    have hagree : ∀ q, dist2D (posC (i, j)) q ≤ P.steps →
        init (basisMat i k) (0 : Matrix (Fin n) (Fin n) R) q =
        init (basisMat i k) (basisMat k j) q := by
      intro q hq
      apply hinitB
      intro k' j' hposEq
      have hne : (k', j') ≠ (k, j) := by
        intro heq
        rw [heq] at hposEq
        exact hgt (hposEq ▸ hq)
      simp only [Matrix.zero_apply, basisMat]
      split
      · next h => exact False.elim (hne (Prod.ext h.1 h.2))
      · rfl
    have heq := mesh2D_lightCone P.trans P.steps (posC (i, j)) hagree
    have h0 := hcorrect (basisMat i k) 0 i j
    have h1 := hcorrect (basisMat i k) (basisMat k j) i j
    rw [Matrix.mul_zero, Matrix.zero_apply] at h0
    rw [basisMat_mul_apply] at h1
    change read (Mesh2D.runSteps P.trans P.steps (init (basisMat i k) 0) (posC (i, j))) = 0 at h0
    change read (Mesh2D.runSteps P.trans P.steps (init (basisMat i k) (basisMat k j))
      (posC (i, j))) = 1 at h1
    rw [heq] at h0
    exact zero_ne_one (h0.symm.trans h1)
  let i₀ : Fin n := ⟨0, hpos⟩
  have hball : Finset.univ.image posA ⊆
      Finset.univ.filter fun q : Coord2D L => dist2D (posB (i₀, i₀)) q ≤ 2 * P.steps := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨⟨i, k⟩, -, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have h1 := hdistB i i₀ i₀
    have h2 := hdistA i k i₀
    have htri := dist2D_triangle (posB (i₀, i₀)) (posC (i, i₀)) (posA (i, k))
    rw [dist2D_comm (posB (i₀, i₀)) (posC (i, i₀))] at htri
    omega
  have hcard : n ^ 2 ≤ (4 * P.steps + 1) ^ 2 := by
    calc
      n ^ 2 = (Finset.univ : Finset (Fin n × Fin n)).card := by simp [sq]
      _ = (Finset.univ.image posA).card := (Finset.card_image_of_injective _ hposA).symm
      _ ≤ (Finset.univ.filter fun q : Coord2D L => dist2D (posB (i₀, i₀)) q ≤ 2 * P.steps).card :=
          Finset.card_le_card hball
      _ ≤ (2 * (2 * P.steps) + 1) ^ 2 := card_ball2D_le _ _
      _ = (4 * P.steps + 1) ^ 2 := by ring
  nlinarith

/-- **Gentleman's 3-D Lower Bound** (`arXiv:2412.14441`, Section 3.2 / optimality of Theorem 2):
any synchronous 3-D mesh algorithm of arbitrary side length `L` and arbitrary local state `State`
that computes `n × n` matrix multiplication over a nontrivial semiring `R` — with each entry of `A`
stored at a distinct processor without duplication — requires `n ^ 2 ≤ (4 * P.steps + 1) ^ 3`,
hence `P.steps = Ω(n^{2/3})` over 3-D meshes of any size. -/
theorem gentleman_lower_bound_3D {L n : ℕ} {State R : Type*} [Semiring R] [Nontrivial R]
    (P : Mesh3D L State)
    (posA posB posC : Fin n × Fin n → Coord3D L)
    (hposA : Function.Injective posA)
    (init : Matrix (Fin n) (Fin n) R → Matrix (Fin n) (Fin n) R → Coord3D L → State)
    (hinitA : ∀ A₁ A₂ B q, (∀ i k, posA (i, k) = q → A₁ i k = A₂ i k) →
      init A₁ B q = init A₂ B q)
    (hinitB : ∀ A B₁ B₂ q, (∀ k j, posB (k, j) = q → B₁ k j = B₂ k j) →
      init A B₁ q = init A B₂ q)
    (read : State → R)
    (hcorrect : ∀ A B i j, read (P.run (init A B) (posC (i, j))) = (A * B) i j) :
    n ^ 2 ≤ (4 * P.steps + 1) ^ 3 := by
  by_cases hn : n = 0
  · subst hn; simp
  have hpos : 0 < n := Nat.pos_of_ne_zero hn
  have hdistA : ∀ i k j : Fin n, dist3D (posC (i, j)) (posA (i, k)) ≤ P.steps := by
    intro i k j
    by_contra hgt
    have hagree : ∀ q, dist3D (posC (i, j)) q ≤ P.steps →
        init (0 : Matrix (Fin n) (Fin n) R) (basisMat k j) q =
        init (basisMat i k) (basisMat k j) q := by
      intro q hq
      apply hinitA
      intro i' k' hposEq
      have hne : (i', k') ≠ (i, k) := by
        intro heq
        rw [heq] at hposEq
        exact hgt (hposEq ▸ hq)
      simp only [Matrix.zero_apply, basisMat]
      split
      · next h => exact False.elim (hne (Prod.ext h.1 h.2))
      · rfl
    have heq := mesh3D_lightCone P.trans P.steps (posC (i, j)) hagree
    have h0 := hcorrect 0 (basisMat k j) i j
    have h1 := hcorrect (basisMat i k) (basisMat k j) i j
    rw [Matrix.zero_mul, Matrix.zero_apply] at h0
    rw [basisMat_mul_apply (R := R)] at h1
    change read (Mesh3D.runSteps P.trans P.steps (init 0 (basisMat k j)) (posC (i, j))) = 0 at h0
    change read (Mesh3D.runSteps P.trans P.steps (init (basisMat i k) (basisMat k j))
      (posC (i, j))) = 1 at h1
    rw [heq] at h0
    exact zero_ne_one (h0.symm.trans h1)
  have hdistB : ∀ i k j : Fin n, dist3D (posC (i, j)) (posB (k, j)) ≤ P.steps := by
    intro i k j
    by_contra hgt
    have hagree : ∀ q, dist3D (posC (i, j)) q ≤ P.steps →
        init (basisMat i k) (0 : Matrix (Fin n) (Fin n) R) q =
        init (basisMat i k) (basisMat k j) q := by
      intro q hq
      apply hinitB
      intro k' j' hposEq
      have hne : (k', j') ≠ (k, j) := by
        intro heq
        rw [heq] at hposEq
        exact hgt (hposEq ▸ hq)
      simp only [Matrix.zero_apply, basisMat]
      split
      · next h => exact False.elim (hne (Prod.ext h.1 h.2))
      · rfl
    have heq := mesh3D_lightCone P.trans P.steps (posC (i, j)) hagree
    have h0 := hcorrect (basisMat i k) 0 i j
    have h1 := hcorrect (basisMat i k) (basisMat k j) i j
    rw [Matrix.mul_zero, Matrix.zero_apply] at h0
    rw [basisMat_mul_apply] at h1
    change read (Mesh3D.runSteps P.trans P.steps (init (basisMat i k) 0) (posC (i, j))) = 0 at h0
    change read (Mesh3D.runSteps P.trans P.steps (init (basisMat i k) (basisMat k j))
      (posC (i, j))) = 1 at h1
    rw [heq] at h0
    exact zero_ne_one (h0.symm.trans h1)
  let i₀ : Fin n := ⟨0, hpos⟩
  have hball : Finset.univ.image posA ⊆
      Finset.univ.filter fun q : Coord3D L => dist3D (posB (i₀, i₀)) q ≤ 2 * P.steps := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨⟨i, k⟩, -, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have h1 := hdistB i i₀ i₀
    have h2 := hdistA i k i₀
    have htri := dist3D_triangle (posB (i₀, i₀)) (posC (i, i₀)) (posA (i, k))
    rw [dist3D_comm (posB (i₀, i₀)) (posC (i, i₀))] at htri
    omega
  calc
    n ^ 2 = (Finset.univ : Finset (Fin n × Fin n)).card := by simp [sq]
    _ = (Finset.univ.image posA).card := (Finset.card_image_of_injective _ hposA).symm
    _ ≤ (Finset.univ.filter fun q : Coord3D L => dist3D (posB (i₀, i₀)) q ≤ 2 * P.steps).card :=
        Finset.card_le_card hball
    _ ≤ (2 * (2 * P.steps) + 1) ^ 3 := card_ball3D_le _ _
    _ = (4 * P.steps + 1) ^ 3 := by ring

/-- Real-valued corollary of Gentleman's 3-D lower bound: `(n : ℝ) ^ (2/3) ≤ 4 * T + 1`. -/
theorem gentleman_lower_bound_3D_rpow {n T : ℕ} (h : n ^ 2 ≤ (4 * T + 1) ^ 3) :
    (n : ℝ) ^ ((2 : ℝ) / 3) ≤ 4 * (T : ℝ) + 1 := by
  have hR : ((n : ℝ) ^ 2) ≤ (4 * (T : ℝ) + 1) ^ 3 := by exact_mod_cast h
  have hnn : (0 : ℝ) ≤ 4 * (T : ℝ) + 1 := by positivity
  calc
    (n : ℝ) ^ ((2 : ℝ) / 3) = ((n : ℝ) ^ (2 : ℕ)) ^ ((1 : ℝ) / 3) := by
      rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg n)]
      norm_num
    _ ≤ ((4 * (T : ℝ) + 1) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) :=
      Real.rpow_le_rpow (by positivity) hR (by positivity)
    _ = 4 * (T : ℝ) + 1 := by
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hnn]
      norm_num

/-! ### General `(⊕, ⊗)` Matrix Multiplication Lower Bounds (Linear Speedup & `Ω(n^{3/4})`) -/

/-- Free trace algebra for general `(⊕, ⊗)` matrix multiplication: each `⊗` creates at most one
product triple `(i, k, j)` from `atomA i k` and `atomB k j`, while `⊕` is associative union. -/
private inductive TraceElem (n : ℕ) : Type
  | atomA (i k : Fin n)
  | atomB (k j : Fin n)
  | bag (S : Finset (Fin n × Fin n × Fin n))
  deriving DecidableEq

private def traceToSet {n : ℕ} : TraceElem n → Finset (Fin n × Fin n × Fin n)
  | .atomA _ _ => ∅
  | .atomB _ _ => ∅
  | .bag S => S

private def traceAdd {n : ℕ} (x y : TraceElem n) : TraceElem n :=
  .bag (traceToSet x ∪ traceToSet y)

private def traceMul {n : ℕ} : TraceElem n → TraceElem n → TraceElem n
  | .atomA i k, .atomB k' j => if k = k' then .bag {(i, k, j)} else .bag ∅
  | _, _ => .bag ∅

private theorem traceAdd_assoc {n : ℕ} (x y z : TraceElem n) :
    traceAdd (traceAdd x y) z = traceAdd x (traceAdd y z) := by
  simp [traceAdd, traceToSet, Finset.union_assoc]

private theorem mem_traceToSet_foldOpt {n : ℕ} (i j : Fin n) :
    ∀ {m : ℕ} (hm : 0 < m) (f : Fin m → Fin n) (k : Fin m),
      (i, f k, j) ∈ traceToSet
        ((foldOpt traceAdd (fun idx : Fin m =>
          some (traceMul (TraceElem.atomA i (f idx)) (TraceElem.atomB (f idx) j)))).get
            (foldOpt_eq_some_of_pos traceAdd hm _))
  | 0, hm, _, _ => by omega
  | 1, _, f, k => by
    have hk : k = ⟨0, by omega⟩ := Subsingleton.elim k _
    subst hk
    simp [foldOpt_one, traceMul, traceToSet]
  | m + 2, _, f, k => by
    have hpos : 0 < m + 1 := Nat.succ_pos m
    have hprev := foldOpt_eq_some_of_pos traceAdd hpos
      (fun idx : Fin (m + 1) =>
        traceMul (TraceElem.atomA i (f idx.castSucc)) (TraceElem.atomB (f idx.castSucc) j))
    cases hval : foldOpt traceAdd
        (fun idx : Fin (m + 1) =>
          some (traceMul (TraceElem.atomA i (f idx.castSucc))
            (TraceElem.atomB (f idx.castSucc) j))) with
    | none => simp [hval] at hprev
    | some v =>
      have hstep : foldOpt traceAdd (fun idx : Fin (m + 2) =>
          some (traceMul (TraceElem.atomA i (f idx)) (TraceElem.atomB (f idx) j))) =
          some (traceAdd v (traceMul (TraceElem.atomA i (f (Fin.last (m + 1))))
            (TraceElem.atomB (f (Fin.last (m + 1))) j))) := by
        rw [foldOpt_succ, hval]; rfl
      simp only [hstep, Option.get_some, traceAdd, traceToSet, Finset.mem_union]
      refine Fin.lastCases ?_ ?_ k
      · right
        simp [traceMul]
      · intro k'
        left
        have ih := mem_traceToSet_foldOpt i j hpos (fun idx => f idx.castSucc) k'
        simp only [hval, Option.get_some] at ih
        exact ih

/-- Canonical initial configuration for an `AlgebraicMesh3D` holding matrices `A` and `B`
at locations `posA`, `posB` in registers `regA`, `regB` (with all other registers empty). -/
@[expose] noncomputable def initAlgMat {L R n : ℕ} {α : Type*}
    (posA posB : Fin n × Fin n → Coord3D L) (regA regB : Fin R)
    (A B : Matrix (Fin n) (Fin n) α) : Coord3D L → Fin R → Option α :=
  fun p r =>
    if r = regA then
      if h : ∃ ik : Fin n × Fin n, posA ik = p then
        let ik := Classical.choose h
        some (A ik.1 ik.2)
      else none
    else if r = regB then
      if h : ∃ kj : Fin n × Fin n, posB kj = p then
        let kj := Classical.choose h
        some (B kj.1 kj.2)
      else none
    else none

/-- Reading register `regA` at `posA (i, k)` recovers `some (A i k)` when `posA` is injective. -/
theorem initAlgMat_regA {L R n : ℕ} {α : Type*} {posA posB : Fin n × Fin n → Coord3D L}
    (hinj : Function.Injective posA) (regA regB : Fin R)
    (A B : Matrix (Fin n) (Fin n) α) (i k : Fin n) :
    initAlgMat posA posB regA regB A B (posA (i, k)) regA = some (A i k) := by
  have hex : ∃ ik : Fin n × Fin n, posA ik = posA (i, k) := ⟨(i, k), rfl⟩
  simp only [initAlgMat, ite_true, hex, dite_true]
  rw [hinj (Classical.choose_spec hex)]

/-- Reading register `regB` at `posB (k, j)` recovers `some (B k j)` when `posB` is injective
and `regB ≠ regA`. -/
theorem initAlgMat_regB {L R n : ℕ} {α : Type*} {posA posB : Fin n × Fin n → Coord3D L}
    (hinj : Function.Injective posB) {regA regB : Fin R} (hne : regB ≠ regA)
    (A B : Matrix (Fin n) (Fin n) α) (k j : Fin n) :
    initAlgMat posA posB regA regB A B (posB (k, j)) regB = some (B k j) := by
  have hex : ∃ kj : Fin n × Fin n, posB kj = posB (k, j) := ⟨(k, j), rfl⟩
  simp only [initAlgMat, hne, ite_false, ite_true, hex, dite_true]
  rw [hinj (Classical.choose_spec hex)]

/-- Predicates describing a valid single-copy initial loading of `A` and `B` for `AlgebraicMesh3D`:
every initial register containing `some (A i k)` sits at `posA (i, k)`, and every initial register
containing `some (B k j)` sits at `posB (k, j)`. -/
def IsSingleCopyInit {L R n : ℕ} (posA posB : Fin n × Fin n → Coord3D L)
    (init : ∀ {α : Type}, Matrix (Fin n) (Fin n) α → Matrix (Fin n) (Fin n) α →
      Coord3D L → Fin R → Option α) : Prop :=
  ∀ (p : Coord3D L) (r : Fin R),
    match init (fun i k => TraceElem.atomA i k) (fun k j => TraceElem.atomB k j) p r with
    | none => True
    | some (.atomA i k) => posA (i, k) = p
    | some (.atomB k j) => posB (k, j) = p
    | some (.bag S) => S = ∅

/-- `initAlgMat` satisfies `IsSingleCopyInit` whenever `posA` and `posB` are injective and
`regA ≠ regB`. -/
theorem isSingleCopyInit_initAlgMat {L R n : ℕ}
    (posA posB : Fin n × Fin n → Coord3D L) (regA regB : Fin R) :
    IsSingleCopyInit posA posB (fun A B => initAlgMat posA posB regA regB A B) := by
  intro p r
  simp only [initAlgMat]
  by_cases hrA : r = regA
  · simp only [hrA, ite_true]
    by_cases h : ∃ ik : Fin n × Fin n, posA ik = p
    · simp only [h, dite_true]
      exact Classical.choose_spec h
    · simp [h]
  · simp only [hrA, ite_false]
    by_cases hrB : r = regB
    · simp only [hrB, ite_true]
      by_cases h : ∃ kj : Fin n × Fin n, posB kj = p
      · simp only [h, dite_true]
        exact Classical.choose_spec h
      · simp [h]
    · simp [hrB]

/-- Exact provenance invariant for `AlgebraicMesh3D` evaluated on the free trace algebra. -/
private theorem algebraicMesh3D_trace_provenance {L R opBudget n : ℕ}
    (P : AlgebraicMesh3D L R opBudget)
    (posA posB : Fin n × Fin n → Coord3D L)
    (initCfg : Coord3D L → Fin R → Option (TraceElem n))
    (hinit : ∀ p r, match initCfg p r with
      | none => True
      | some (.atomA i k) => posA (i, k) = p
      | some (.atomB k j) => posB (k, j) = p
      | some (.bag S) => S = ∅) :
    ∀ (t : ℕ) (p : Coord3D L) (r : Fin R),
      let state := Mesh3D.runSteps (P.toMesh3D traceAdd traceMul).trans t initCfg
      (∀ i k, state p r = some (.atomA i k) → dist3D (posA (i, k)) p ≤ t) ∧
      (∀ k j, state p r = some (.atomB k j) → dist3D (posB (k, j)) p ≤ t) ∧
      (∀ S i k j, state p r = some (.bag S) → (i, k, j) ∈ S →
        ∃ (t' : Fin t) (q : Coord3D L) (r' : Fin R),
          (P.prog t'.val q r').isMul = true ∧
          Mesh3D.runSteps (P.toMesh3D traceAdd traceMul).trans (t'.val + 1) initCfg q r' =
            some (.bag {(i, k, j)}) ∧
          dist3D (posA (i, k)) q ≤ t'.val + 1 ∧
          dist3D (posB (k, j)) q ≤ t'.val + 1 ∧
          dist3D q p ≤ t - (t'.val + 1)) := by
  intro t
  induction t with
  | zero =>
    intro p r
    have hi := hinit p r
    refine ⟨?_, ?_, ?_⟩
    · intro i k h
      simp only [Mesh3D.runSteps_zero] at h
      rw [h] at hi
      simp [hi]
    · intro k j h
      simp only [Mesh3D.runSteps_zero] at h
      rw [h] at hi
      simp [hi]
    · intro S i k j h hmem
      simp only [Mesh3D.runSteps_zero] at h
      rw [h] at hi
      subst hi
      simp at hmem
  | succ t ih =>
    intro p r
    set st := Mesh3D.runSteps (P.toMesh3D traceAdd traceMul).trans t initCfg
    set nbr : Dir3D → Option (Fin R → Option (TraceElem n)) := fun d => (neighbor3D p d).map st
    have hsrcA : ∀ (src : SrcLoc Dir3D R) (i k : Fin n),
        evalSrc (st p) nbr src = some (.atomA i k) → dist3D (posA (i, k)) p ≤ t + 1 := by
      intro src i k hs
      cases src with
      | none => simp at hs
      | self r₀ =>
        have h := (ih p r₀).1 i k hs
        omega
      | nbr d r₀ =>
        simp only [evalSrc_nbr, nbr] at hs
        cases hd : neighbor3D p d with
        | none => simp [hd] at hs
        | some q =>
          simp only [hd, Option.map_some, Option.bind_some] at hs
          have h := (ih q r₀).1 i k hs
          have h1 := dist3D_of_neighbor3D hd
          have htri := dist3D_triangle (posA (i, k)) q p
          rw [dist3D_comm q p] at htri
          omega
    have hsrcB : ∀ (src : SrcLoc Dir3D R) (k j : Fin n),
        evalSrc (st p) nbr src = some (.atomB k j) → dist3D (posB (k, j)) p ≤ t + 1 := by
      intro src k j hs
      cases src with
      | none => simp at hs
      | self r₀ =>
        have h := (ih p r₀).2.1 k j hs
        omega
      | nbr d r₀ =>
        simp only [evalSrc_nbr, nbr] at hs
        cases hd : neighbor3D p d with
        | none => simp [hd] at hs
        | some q =>
          simp only [hd, Option.map_some, Option.bind_some] at hs
          have h := (ih q r₀).2.1 k j hs
          have h1 := dist3D_of_neighbor3D hd
          have htri := dist3D_triangle (posB (k, j)) q p
          rw [dist3D_comm q p] at htri
          omega
    have hsrcBag : ∀ (src : SrcLoc Dir3D R) (S : Finset (Fin n × Fin n × Fin n)) (i k j : Fin n),
        evalSrc (st p) nbr src = some (.bag S) → (i, k, j) ∈ S →
        ∃ (t' : Fin (t + 1)) (q : Coord3D L) (r' : Fin R),
          (P.prog t'.val q r').isMul = true ∧
          Mesh3D.runSteps (P.toMesh3D traceAdd traceMul).trans (t'.val + 1) initCfg q r' =
            some (.bag {(i, k, j)}) ∧
          dist3D (posA (i, k)) q ≤ t'.val + 1 ∧
          dist3D (posB (k, j)) q ≤ t'.val + 1 ∧
          dist3D q p ≤ t + 1 - (t'.val + 1) := by
      intro src S i k j hs hmem
      cases src with
      | none => simp at hs
      | self r₀ =>
        obtain ⟨t', q, r', hm, hev, hA, hB, hD⟩ := (ih p r₀).2.2 S i k j hs hmem
        exact ⟨t'.castSucc, q, r', hm, hev, hA, hB, by simp; omega⟩
      | nbr d r₀ =>
        simp only [evalSrc_nbr, nbr] at hs
        cases hd : neighbor3D p d with
        | none => simp [hd] at hs
        | some p' =>
          simp only [hd, Option.map_some, Option.bind_some] at hs
          obtain ⟨t', q, r', hm, hev, hA, hB, hD⟩ := (ih p' r₀).2.2 S i k j hs hmem
          have h1 := dist3D_of_neighbor3D hd
          have htri := dist3D_triangle q p' p
          rw [dist3D_comm p' p] at htri
          exact ⟨t'.castSucc, q, r', hm, hev, hA, hB, by simp; omega⟩
    have hstepEq : Mesh3D.runSteps (P.toMesh3D traceAdd traceMul).trans (t + 1) initCfg p r =
        evalAlgOp traceAdd traceMul (st p) nbr (P.prog t p r) := by
      simp [Mesh3D.runSteps_succ, Mesh3D.step_apply, AlgebraicMesh3D.trans_toMesh3D, st, nbr]
    dsimp only
    cases hop : P.prog t p r with
    | load src =>
      rw [hstepEq, hop]
      simp only [evalAlgOp_load]
      exact ⟨hsrcA src, hsrcB src, hsrcBag src⟩
    | add s₁ s₂ =>
      rw [hstepEq, hop]
      simp only [evalAlgOp_add]
      cases hs₁ : evalSrc (st p) nbr s₁ with
      | none => exact ⟨hsrcA s₂, hsrcB s₂, hsrcBag s₂⟩
      | some v₁ =>
        cases hs₂ : evalSrc (st p) nbr s₂ with
        | none =>
          refine ⟨fun i k h => hsrcA s₁ i k (hs₁.trans h),
            fun k j h => hsrcB s₁ k j (hs₁.trans h),
            fun S i k j h hm => hsrcBag s₁ S i k j (hs₁.trans h) hm⟩
        | some v₂ =>
          refine ⟨fun i k h => by simp [traceAdd] at h,
            fun k j h => by simp [traceAdd] at h, ?_⟩
          intro S i k j h hmem
          simp only [traceAdd, Option.some.injEq, TraceElem.bag.injEq] at h
          rw [← h, Finset.mem_union] at hmem
          rcases hmem with h1 | h2
          · cases v₁ with
            | atomA _ _ => simp [traceToSet] at h1
            | atomB _ _ => simp [traceToSet] at h1
            | bag S₁ => exact hsrcBag s₁ S₁ i k j hs₁ h1
          · cases v₂ with
            | atomA _ _ => simp [traceToSet] at h2
            | atomB _ _ => simp [traceToSet] at h2
            | bag S₂ => exact hsrcBag s₂ S₂ i k j hs₂ h2
    | mul s₁ s₂ =>
      have hstep' : Mesh3D.runSteps (P.toMesh3D traceAdd traceMul).trans (t + 1) initCfg p r =
          evalAlgOp traceAdd traceMul (st p) nbr (.mul s₁ s₂) := by rw [hstepEq, hop]
      cases hs₁ : evalSrc (st p) nbr s₁ with
      | none =>
        rw [hstep']
        simp [hs₁]
      | some v₁ =>
        cases hs₂ : evalSrc (st p) nbr s₂ with
        | none =>
          rw [hstep']
          simp [hs₁, hs₂]
        | some v₂ =>
          cases v₁ with
          | atomA i₁ k₁ =>
            cases v₂ with
            | atomB k₂ j₂ =>
              by_cases hk : k₁ = k₂
              · subst hk
                have hval : Mesh3D.runSteps (P.toMesh3D traceAdd traceMul).trans (t + 1)
                    initCfg p r = some (.bag {(i₁, k₁, j₂)}) := by
                  rw [hstep']
                  simp [hs₁, hs₂, traceMul]
                rw [hval]
                refine ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h), ?_⟩
                intro S i k j h hmem
                simp only [Option.some.injEq, TraceElem.bag.injEq] at h
                rw [← h, Finset.mem_singleton] at hmem
                rcases Prod.mk.inj hmem with ⟨rfl, hkj⟩
                rcases Prod.mk.inj hkj with ⟨rfl, rfl⟩
                exact ⟨Fin.last t, p, r, by simp [hop], hval,
                  hsrcA s₁ i k hs₁, hsrcB s₂ k j hs₂, by simp⟩
              · rw [hstep']
                simp only [evalAlgOp_mul, hs₁, hs₂, traceMul, hk, ite_false]
                exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h),
                  fun S _ _ _ h hmem => by cases h; exact absurd hmem (Finset.notMem_empty _)⟩
            | atomA _ _ =>
              rw [hstep']
              simp only [evalAlgOp_mul, hs₁, hs₂, traceMul]
              exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h),
                fun S _ _ _ h hmem => by cases h; exact absurd hmem (Finset.notMem_empty _)⟩
            | bag _ =>
              rw [hstep']
              simp only [evalAlgOp_mul, hs₁, hs₂, traceMul]
              exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h),
                fun S _ _ _ h hmem => by cases h; exact absurd hmem (Finset.notMem_empty _)⟩
          | atomB _ _ =>
            rw [hstep']
            simp only [evalAlgOp_mul, hs₁, hs₂, traceMul]
            exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h),
              fun S _ _ _ h hmem => by cases h; exact absurd hmem (Finset.notMem_empty _)⟩
          | bag _ =>
            rw [hstep']
            simp only [evalAlgOp_mul, hs₁, hs₂, traceMul]
            exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h),
              fun S _ _ _ h hmem => by cases h; exact absurd hmem (Finset.notMem_empty _)⟩

/-- Helper extraction: from a correct polymorphic general `(⊕, ⊗)` matrix multiplication program,
every triple `(i, k, j)` has a unique creation event `(t', q, r')` with tight light-cone bounds. -/
private theorem exists_mul_event_of_correct {L R opBudget n : ℕ} (hn : 0 < n)
    (P : AlgebraicMesh3D L R opBudget)
    (posA posB posC : Fin n × Fin n → Coord3D L) (regOut : Fin R)
    (init : ∀ {α : Type}, Matrix (Fin n) (Fin n) α → Matrix (Fin n) (Fin n) α →
      Coord3D L → Fin R → Option α)
    (hinit : IsSingleCopyInit posA posB init)
    (hcorrect : ∀ (α : Type) (opAdd opMul : α → α → α),
      (∀ a b c, opAdd (opAdd a b) c = opAdd a (opAdd b c)) →
      ∀ (A B : Matrix (Fin n) (Fin n) α) (i j : Fin n),
        (P.toMesh3D opAdd opMul).run (init A B) (posC (i, j)) regOut =
          generalMatMulOpt opAdd opMul A B i j) :
    let initCfg := init (fun i k => TraceElem.atomA i k) (fun k j => TraceElem.atomB k j)
    ∀ i k j : Fin n,
      ∃ (t' : Fin P.steps) (q : Coord3D L) (r' : Fin R),
        (P.prog t'.val q r').isMul = true ∧
        Mesh3D.runSteps (P.toMesh3D traceAdd traceMul).trans (t'.val + 1) initCfg q r' =
          some (.bag {(i, k, j)}) ∧
        dist3D (posA (i, k)) q ≤ t'.val + 1 ∧
        dist3D (posB (k, j)) q ≤ t'.val + 1 ∧
        dist3D q (posC (i, j)) ≤ P.steps - (t'.val + 1) := by
  intro initCfg i k j
  have hrun := hcorrect (TraceElem n) traceAdd traceMul traceAdd_assoc
    (fun i k => TraceElem.atomA i k) (fun k j => TraceElem.atomB k j) i j
  let A₀ : Matrix (Fin n) (Fin n) (TraceElem n) := fun i k => TraceElem.atomA i k
  let B₀ : Matrix (Fin n) (Fin n) (TraceElem n) := fun k j => TraceElem.atomB k j
  change (P.toMesh3D traceAdd traceMul).run (init A₀ B₀) (posC (i, j)) regOut =
    generalMatMulOpt traceAdd traceMul A₀ B₀ i j at hrun
  rw [generalMatMulOpt_eq_some_generalMatMul traceAdd traceMul hn] at hrun
  have hmem := mem_traceToSet_foldOpt i j hn id k
  cases hres : generalMatMul traceAdd traceMul hn A₀ B₀ i j with
  | atomA _ _ =>
    change (i, k, j) ∈ traceToSet (generalMatMul traceAdd traceMul hn A₀ B₀ i j) at hmem
    rw [hres] at hmem
    simp [traceToSet] at hmem
  | atomB _ _ =>
    change (i, k, j) ∈ traceToSet (generalMatMul traceAdd traceMul hn A₀ B₀ i j) at hmem
    rw [hres] at hmem
    simp [traceToSet] at hmem
  | bag S =>
    change (i, k, j) ∈ traceToSet (generalMatMul traceAdd traceMul hn A₀ B₀ i j) at hmem
    rw [hres] at hmem hrun
    rw [Mesh3D.run_eq_runSteps, AlgebraicMesh3D.steps_toMesh3D] at hrun
    exact (algebraicMesh3D_trace_provenance P posA posB initCfg hinit P.steps (posC (i, j))
      regOut).2.2 S i k j hrun hmem

/-- **Linear-Speedup Lower Bound for General Matrix Multiplication in 3-Space**
(`arXiv:2412.14441`, Theorem 1 proof): any polymorphic `AlgebraicMesh3D` algorithm on an
`L × L × L` mesh computing general `(⊕, ⊗)` multiplication of `n × n` matrices requires
`n ^ 3 ≤ P.steps * L ^ 3 * opBudget` (so on a mesh of size `Θ(n^α)`, `T = Ω(n^{3 - α})`). -/
theorem generalMatMul_linear_speedup_lower_bound_3D {L R opBudget n : ℕ}
    (P : AlgebraicMesh3D L R opBudget)
    (posA posB posC : Fin n × Fin n → Coord3D L) (regOut : Fin R)
    (init : ∀ {α : Type}, Matrix (Fin n) (Fin n) α → Matrix (Fin n) (Fin n) α →
      Coord3D L → Fin R → Option α)
    (hinit : IsSingleCopyInit posA posB init)
    (hcorrect : ∀ (α : Type) (opAdd opMul : α → α → α),
      (∀ a b c, opAdd (opAdd a b) c = opAdd a (opAdd b c)) →
      ∀ (A B : Matrix (Fin n) (Fin n) α) (i j : Fin n),
        (P.toMesh3D opAdd opMul).run (init A B) (posC (i, j)) regOut =
          generalMatMulOpt opAdd opMul A B i j) :
    n ^ 3 ≤ P.steps * L ^ 3 * opBudget := by
  by_cases hn : n = 0
  · subst hn; simp
  have hpos : 0 < n := Nat.pos_of_ne_zero hn
  have hev := exists_mul_event_of_correct hpos P posA posB posC regOut init hinit hcorrect
  choose tEvt qEvt rEvt hmul hval _ _ _ using fun x : Fin n × Fin n × Fin n =>
    hev x.1 x.2.1 x.2.2
  let f : Fin n × Fin n × Fin n → Fin P.steps × Coord3D L × Fin R :=
    fun x => (tEvt x, qEvt x, rEvt x)
  have hinj : Function.Injective f := by
    intro x y hxy
    have ht : tEvt x = tEvt y := congrArg Prod.fst hxy
    have hq : qEvt x = qEvt y := congrArg (fun z => z.2.1) hxy
    have hr : rEvt x = rEvt y := congrArg (fun z => z.2.2) hxy
    have hvx := hval x
    have hvy := hval y
    rw [ht, hq, hr] at hvx
    have hsing : ({(x.1, x.2.1, x.2.2)} : Finset _) = {(y.1, y.2.1, y.2.2)} := by
      have := hvx.symm.trans hvy
      simpa only [Option.some.injEq, TraceElem.bag.injEq] using this
    exact Finset.singleton_injective hsing
  let S : Finset (Fin P.steps × Coord3D L × Fin R) :=
    Finset.univ.filter fun e => (P.prog e.1.val e.2.1 e.2.2).isMul = true
  have hsub : Finset.univ.image f ⊆ S := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨x, -, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmul x⟩
  have hcardS : S.card ≤ P.steps * L ^ 3 * opBudget := by
    have hEq : S = (Finset.univ : Finset (Fin P.steps × Coord3D L)).biUnion fun tq =>
        (Finset.univ.filter fun r : Fin R => (P.prog tq.1.val tq.2 r).isMul = true).map
          ⟨fun r => (tq.1, tq.2, r), fun _ _ h => by injection h with _ h2; injection h2⟩ := by
      ext ⟨t, q, r⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_map]
      constructor
      · intro h; exact ⟨(t, q), r, h, rfl⟩
      · rintro ⟨⟨t', q'⟩, r', h, heq⟩
        dsimp only [Function.Embedding.coeFn_mk] at heq
        injection heq with ht hqr
        injection hqr with hq hr
        subst ht hq hr
        exact h
    rw [hEq]
    calc
      ((Finset.univ : Finset (Fin P.steps × Coord3D L)).biUnion _).card
          ≤ ∑ tq : Fin P.steps × Coord3D L,
              ((Finset.univ.filter fun r : Fin R =>
                (P.prog tq.1.val tq.2 r).isMul = true).map _).card := Finset.card_biUnion_le
      _ = ∑ tq : Fin P.steps × Coord3D L,
            (Finset.univ.filter fun r : Fin R => (P.prog tq.1.val tq.2 r).isMul = true).card := by
          simp
      _ ≤ ∑ _tq : Fin P.steps × Coord3D L, opBudget :=
          Finset.sum_le_sum fun tq _ => P.mul_budget tq.1.val tq.2
      _ = P.steps * L ^ 3 * opBudget := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            smul_eq_mul]
          ring
  calc
    n ^ 3 = (Finset.univ : Finset (Fin n × Fin n × Fin n)).card := by
      simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]; ring
    _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ S.card := Finset.card_le_card hsub
    _ ≤ P.steps * L ^ 3 * opBudget := hcardS

/-- **Universal `Ω(n^{3/4})` Lower Bound for General Matrix Multiplication in 3-Space**
(`arXiv:2412.14441`, Theorem 1 optimality): on a 3-D mesh of *any* size `L` (even arbitrarily
large), any polymorphic `AlgebraicMesh3D` algorithm computing general `(⊕, ⊗)` multiplication of
`n × n` matrices satisfies `n ^ 3 ≤ P.steps * (8 * P.steps + 1) ^ 3 * opBudget`, hence
`P.steps = Ω(n^{3/4})`. -/
theorem generalMatMul_universal_lower_bound_3D {L R opBudget n : ℕ}
    (P : AlgebraicMesh3D L R opBudget)
    (posA posB posC : Fin n × Fin n → Coord3D L) (regOut : Fin R)
    (init : ∀ {α : Type}, Matrix (Fin n) (Fin n) α → Matrix (Fin n) (Fin n) α →
      Coord3D L → Fin R → Option α)
    (hinit : IsSingleCopyInit posA posB init)
    (hcorrect : ∀ (α : Type) (opAdd opMul : α → α → α),
      (∀ a b c, opAdd (opAdd a b) c = opAdd a (opAdd b c)) →
      ∀ (A B : Matrix (Fin n) (Fin n) α) (i j : Fin n),
        (P.toMesh3D opAdd opMul).run (init A B) (posC (i, j)) regOut =
          generalMatMulOpt opAdd opMul A B i j) :
    n ^ 3 ≤ P.steps * (8 * P.steps + 1) ^ 3 * opBudget := by
  by_cases hn : n = 0
  · subst hn; simp
  have hpos : 0 < n := Nat.pos_of_ne_zero hn
  have hev := exists_mul_event_of_correct hpos P posA posB posC regOut init hinit hcorrect
  choose tEvt qEvt rEvt hmul hval hdA hdB hdC using fun x : Fin n × Fin n × Fin n =>
    hev x.1 x.2.1 x.2.2
  let i₀ : Fin n := ⟨0, hpos⟩
  let B4 : Finset (Coord3D L) :=
    Finset.univ.filter fun q : Coord3D L => dist3D (posC (i₀, i₀)) q ≤ 4 * P.steps
  have hqMem : ∀ x : Fin n × Fin n × Fin n, qEvt x ∈ B4 := by
    intro ⟨i, k, j⟩
    simp only [B4, Finset.mem_filter, Finset.mem_univ, true_and]
    have h1 : dist3D (posC (i₀, i₀)) (posB (k, i₀)) ≤ P.steps := by
      have ha := hdB (i₀, k, i₀)
      have hc := hdC (i₀, k, i₀)
      dsimp only at ha hc
      have ht := (tEvt (i₀, k, i₀)).isLt
      have htri := dist3D_triangle (posC (i₀, i₀)) (qEvt (i₀, k, i₀)) (posB (k, i₀))
      rw [dist3D_comm (posC (i₀, i₀)) (qEvt (i₀, k, i₀)),
        dist3D_comm (qEvt (i₀, k, i₀)) (posB (k, i₀))] at htri
      omega
    have h2 : dist3D (posB (k, i₀)) (posA (i, k)) ≤ 2 * P.steps := by
      have ha := hdA (i, k, i₀)
      have hb := hdB (i, k, i₀)
      dsimp only at ha hb
      have ht := (tEvt (i, k, i₀)).isLt
      have htri := dist3D_triangle (posB (k, i₀)) (qEvt (i, k, i₀)) (posA (i, k))
      rw [dist3D_comm (qEvt (i, k, i₀)) (posA (i, k))] at htri
      omega
    have h3 : dist3D (posA (i, k)) (qEvt (i, k, j)) ≤ P.steps := by
      have ha := hdA (i, k, j)
      dsimp only at ha
      have ht := (tEvt (i, k, j)).isLt
      omega
    have htri1 := dist3D_triangle (posC (i₀, i₀)) (posB (k, i₀)) (posA (i, k))
    have htri2 := dist3D_triangle (posC (i₀, i₀)) (posA (i, k)) (qEvt (i, k, j))
    omega
  let f : Fin n × Fin n × Fin n → Fin P.steps × Coord3D L × Fin R :=
    fun x => (tEvt x, qEvt x, rEvt x)
  have hinj : Function.Injective f := by
    intro x y hxy
    have ht : tEvt x = tEvt y := congrArg Prod.fst hxy
    have hq : qEvt x = qEvt y := congrArg (fun z => z.2.1) hxy
    have hr : rEvt x = rEvt y := congrArg (fun z => z.2.2) hxy
    have hvx := hval x
    have hvy := hval y
    rw [ht, hq, hr] at hvx
    have hsing : ({(x.1, x.2.1, x.2.2)} : Finset _) = {(y.1, y.2.1, y.2.2)} := by
      have := hvx.symm.trans hvy
      simpa only [Option.some.injEq, TraceElem.bag.injEq] using this
    exact Finset.singleton_injective hsing
  let S : Finset (Fin P.steps × Coord3D L × Fin R) :=
    ((Finset.univ : Finset (Fin P.steps)) ×ˢ B4).biUnion fun tq =>
      (Finset.univ.filter fun r : Fin R => (P.prog tq.1.val tq.2 r).isMul = true).map
        ⟨fun r => (tq.1, tq.2, r), fun _ _ h => by injection h with _ h2; injection h2⟩
  have hsub : Finset.univ.image f ⊆ S := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨x, -, rfl⟩
    refine Finset.mem_biUnion.mpr ⟨(tEvt x, qEvt x),
      Finset.mem_product.mpr ⟨Finset.mem_univ _, hqMem x⟩, ?_⟩
    exact Finset.mem_map.mpr ⟨rEvt x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmul x⟩, rfl⟩
  have hcardB4 : B4.card ≤ (8 * P.steps + 1) ^ 3 := by
    calc
      B4.card ≤ (2 * (4 * P.steps) + 1) ^ 3 := card_ball3D_le _ _
      _ = (8 * P.steps + 1) ^ 3 := by ring
  have hcardS : S.card ≤ P.steps * (8 * P.steps + 1) ^ 3 * opBudget := by
    calc
      S.card ≤ ∑ tq ∈ (Finset.univ : Finset (Fin P.steps)) ×ˢ B4,
          ((Finset.univ.filter fun r : Fin R =>
            (P.prog tq.1.val tq.2 r).isMul = true).map _).card := Finset.card_biUnion_le
      _ = ∑ tq ∈ (Finset.univ : Finset (Fin P.steps)) ×ˢ B4,
            (Finset.univ.filter fun r : Fin R => (P.prog tq.1.val tq.2 r).isMul = true).card := by
          simp
      _ ≤ ∑ _tq ∈ (Finset.univ : Finset (Fin P.steps)) ×ˢ B4, opBudget :=
          Finset.sum_le_sum fun tq _ => P.mul_budget tq.1.val tq.2
      _ = P.steps * B4.card * opBudget := by
          simp [Finset.card_product]
      _ ≤ P.steps * (8 * P.steps + 1) ^ 3 * opBudget := by
          exact Nat.mul_le_mul_right opBudget (Nat.mul_le_mul_left P.steps hcardB4)
  calc
    n ^ 3 = (Finset.univ : Finset (Fin n × Fin n × Fin n)).card := by
      simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]; ring
    _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ S.card := Finset.card_le_card hsub
    _ ≤ P.steps * (8 * P.steps + 1) ^ 3 * opBudget := hcardS

/-- Real-valued corollary of the universal 3-space general matrix multiplication lower bound:
for `n ≥ 1` and `opBudget ≥ 1`, `P.steps ≥ (729 * opBudget)^(-1/4) * n^(3/4)`. -/
theorem generalMatMul_universal_lower_bound_3D_rpow {n T opBudget : ℕ}
    (hn : 1 ≤ n) (hop : 1 ≤ opBudget) (h : n ^ 3 ≤ T * (8 * T + 1) ^ 3 * opBudget) :
    ((729 * (opBudget : ℝ)) ^ (-(1 : ℝ) / 4)) * (n : ℝ) ^ ((3 : ℝ) / 4) ≤ T := by
  have hTpos : 1 ≤ T := by
    by_contra h0
    have hT0 : T = 0 := by omega
    subst hT0
    simp only [zero_mul] at h
    have : 1 ≤ n ^ 3 := Nat.one_le_pow 3 n hn
    omega
  have hbound : n ^ 3 ≤ 729 * opBudget * T ^ 4 := by
    have h8 : 8 * T + 1 ≤ 9 * T := by omega
    have h83 : (8 * T + 1) ^ 3 ≤ (9 * T) ^ 3 := Nat.pow_le_pow_left h8 3
    calc
      n ^ 3 ≤ T * (8 * T + 1) ^ 3 * opBudget := h
      _ ≤ T * (9 * T) ^ 3 * opBudget :=
          Nat.mul_le_mul_right opBudget (Nat.mul_le_mul_left T h83)
      _ = 729 * opBudget * T ^ 4 := by ring
  have hR : (n : ℝ) ^ 3 ≤ (729 * (opBudget : ℝ)) * (T : ℝ) ^ 4 := by exact_mod_cast hbound
  have hcpos : (0 : ℝ) < 729 * (opBudget : ℝ) := by positivity
  have hdiv : (n : ℝ) ^ 3 / (729 * (opBudget : ℝ)) ≤ (T : ℝ) ^ 4 :=
    (div_le_iff₀ hcpos).mpr (by linarith)
  have h4 := Real.rpow_le_rpow (by positivity) hdiv (show (0 : ℝ) ≤ 1 / 4 by norm_num)
  have hT4 : ((T : ℝ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) = (T : ℝ) := by
    rw [← Real.rpow_natCast (T : ℝ) 4, ← Real.rpow_mul (Nat.cast_nonneg T)]
    norm_num
  rw [hT4, Real.div_rpow (by positivity) hcpos.le, div_eq_mul_inv, mul_comm,
    ← Real.rpow_neg hcpos.le, ← Real.rpow_natCast (n : ℝ) 3,
    ← Real.rpow_mul (Nat.cast_nonneg n)] at h4
  have h34 : ((3 : ℕ) : ℝ) * ((1 : ℝ) / 4) = (3 : ℝ) / 4 := by norm_num
  have hneg : -((1 : ℝ) / 4) = -(1 : ℝ) / 4 := by ring
  rw [h34, hneg] at h4
  exact h4

end Papers.arxiv_2412_14441
