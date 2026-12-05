module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lauren Conger, Yiheng Lin, Adam Wierman,
   Eric Mazumdar, "Characterizing Controllability and Observability for Systems with Locality,
   Communication, and Actuation Constraints", arXiv:2403.18956,
   https://arxiv.org/abs/2403.18956. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.DiagonalSparsity.SparsityGraph
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Vec

/-!
# Vectorization, Row Selectors, and Networked Support Constraints

This module formalizes the Kronecker vectorization lift $\hat{M}$, single-entry-per-row selector
matrices $S_x, S_u$, and the three networked system-level constraint families from Lauren Conger,
Yiheng Lin, Adam Wierman, and Eric Mazumdar, *Characterizing Controllability and Observability for
Systems with Locality, Communication, and Actuation Constraints* (`arXiv:2403.18956v1`):

1. **Vectorization lift and row selectors**: `hatMul` ($\hat{M} = I_n \otimes M$) with
   `hatMul_mulVec_vec` ($\hat{M} \vec{X} = \overrightarrow{M X}$), the single-nonzero-column
   predicate `IsRowSelector`, canonical selector matrices `selectorMatrix R`, closure under
   `Matrix.fromRows`, and `selectorMatrix_mulVec_eq_zero_iff`.
2. **Dynamics graph and networked constraint families**: binary $\{0, 1\}$-support indicators
   `supportIndicator`, absolute-value transpose `absTranspose` ($|B^\top|$), dynamics adjacency
   matrix `dynamicsAdjMatrix` ($\mathcal{G}$), directed geodesic distance `influenceDist`
   ($\mathrm{dist}_{\mathcal{G}}$), actuation delay `actuationDelaySupport`, communication speed
   `commSpeedStateSupport` and `commSpeedInputSupport`, and $r$-hop locality
   `localitySupportIndicator`, `localityStateSupport`, and `localityInputSupport`, together with
   `IsRowSelector` witnesses for each selector matrix.

## Main declarations

- `hatMul`, `hatMul_def`, `hatMul_apply`, `hatMul_mulVec_vec`.
- `IsRowSelector`, `isRowSelector_iff`, `isRowSelector_zero`, `isRowSelector_fromRows`,
  `selectorMatrix`, `selectorMatrix_def`, `selectorMatrix_apply`, `isRowSelector_selectorMatrix`,
  `selectorMatrix_mulVec_apply`, `selectorMatrix_mulVec_eq_zero_iff`.
- `supportIndicator`, `supportIndicator_def`, `supportIndicator_apply_eq_zero_iff`,
  `absTranspose`, `absTranspose_def`, `absTranspose_apply`, `dynamicsAdjMatrix`,
  `dynamicsAdjMatrix_def`, `dynamicsAdjMatrix_apply_ne_zero_iff`, `influenceDist`,
  `influenceDist_def`, `dynamicsAdjMatrix_pow_ne_zero_iff_hasDirectedWalkOfLength`,
  `influenceDist_le_iff_exists_dynamicsAdjMatrix_pow_ne_zero`,
  `influenceDist_le_of_dynamicsAdjMatrix_pow_ne_zero`.
- `actuationDelaySupport`, `actuationDelaySupport_def`, `mem_actuationDelaySupport`,
  `commSpeedStateSupport`, `commSpeedStateSupport_def`, `mem_commSpeedStateSupport`,
  `mem_commSpeedStateSupport_of_lt_influenceDist`, `commSpeedInputSupport`,
  `commSpeedInputSupport_def`, `mem_commSpeedInputSupport`, `mem_commSpeedInputSupport_iff`,
  `localitySupportIndicator`, `localitySupportIndicator_def`, `localitySupportIndicator_apply`,
  `localityStateSupport`, `localityStateSupport_def`, `mem_localityStateSupport`,
  `localityInputSupport`, `localityInputSupport_def`, `mem_localityInputSupport`,
  `mem_localityInputSupport_iff_absTranspose_mul_eq_zero`,
  `isRowSelector_selectorMatrix_actuationDelay`, `isRowSelector_selectorMatrix_commSpeedState`,
  `isRowSelector_selectorMatrix_commSpeedInput`, `isRowSelector_selectorMatrix_localityState`,
  `isRowSelector_selectorMatrix_localityInput`.

## Source correspondence

Formalizes `output.tex` (`arXiv:2403.18956v1`):
- Section 1 (Notation) and Section 2.2: `hatMul`, `hatMul_mulVec_vec`,
  `IsRowSelector`, `selectorMatrix`, `selectorMatrix_mulVec_eq_zero_iff`, `supportIndicator`,
  `absTranspose`.
- Section 3: `dynamicsAdjMatrix`, `influenceDist`,
  `actuationDelaySupport`, `commSpeedStateSupport`, `commSpeedInputSupport`,
  `localitySupportIndicator`, `localityStateSupport`, `localityInputSupport`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_18956

open Matrix

/-! ### Kronecker vectorization lift and single-entry-per-row selector matrices -/

section VectorizationAndSelectors

open scoped Kronecker in
/-- Kronecker lift $\hat{M} = I_n \otimes M$ representing left multiplication under `Matrix.vec`. -/
noncomputable def hatMul {p m : Type*} (M : Matrix p m ℝ) (n : Type*) [DecidableEq n] :
    Matrix (n × p) (n × m) ℝ := 1 ⊗ₖ M

open scoped Kronecker in
/-- Defining Kronecker formula for `hatMul`. -/
theorem hatMul_def {p m : Type*} (M : Matrix p m ℝ) (n : Type*) [DecidableEq n] :
    hatMul M n = (1 : Matrix n n ℝ) ⊗ₖ M := rfl

@[simp, grind =]
theorem hatMul_apply {p m : Type*} (M : Matrix p m ℝ) (n : Type*) [DecidableEq n]
    (ir : n × p) (jc : n × m) :
    hatMul M n ir jc = if ir.1 = jc.1 then M ir.2 jc.2 else 0 := by
  simp [hatMul_def, kroneckerMap_apply, Matrix.one_apply]

/-- Vectorization identity $\hat{M} \vec{X} = \overrightarrow{M X}$ for `hatMul`. -/
@[simp]
theorem hatMul_mulVec_vec {p m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix p m ℝ) (X : Matrix m n ℝ) :
    hatMul M n *ᵥ Matrix.vec X = Matrix.vec (M * X) :=
  (Matrix.vec_mul_eq_mulVec M X).symm

/-- Predicate stating that every row of $S$ has at most one nonzero column entry. -/
def IsRowSelector {r idx : Type*} (S : Matrix r idx ℝ) : Prop :=
  ∀ k : r, ∃ c : idx, ∀ j : idx, j ≠ c → S k j = 0

/-- Defining characterization of `IsRowSelector`. -/
theorem isRowSelector_iff {r idx : Type*} {S : Matrix r idx ℝ} :
    IsRowSelector S ↔ ∀ k : r, ∃ c : idx, ∀ j : idx, j ≠ c → S k j = 0 := Iff.rfl

/-- Over a nonempty column index type, the zero matrix satisfies `IsRowSelector`. -/
@[simp]
theorem isRowSelector_zero {r idx : Type*} [Nonempty idx] :
    IsRowSelector (0 : Matrix r idx ℝ) :=
  fun _ ↦ ⟨Classical.arbitrary idx, fun _ _ ↦ rfl⟩

/-- Vertically stacking two `IsRowSelector` matrices preserves `IsRowSelector`. -/
theorem isRowSelector_fromRows {r₁ r₂ idx : Type*} {S₁ : Matrix r₁ idx ℝ}
    {S₂ : Matrix r₂ idx ℝ} (h₁ : IsRowSelector S₁) (h₂ : IsRowSelector S₂) :
    IsRowSelector (Matrix.fromRows S₁ S₂) := by
  rintro (k₁ | k₂)
  · obtain ⟨c, hc⟩ := h₁ k₁
    exact ⟨c, fun j hj ↦ by simpa using hc j hj⟩
  · obtain ⟨c, hc⟩ := h₂ k₂
    exact ⟨c, fun j hj ↦ by simpa using hc j hj⟩

/-- Canonical binary row-selector matrix indexed by a finite set $R$ of constrained coordinates. -/
def selectorMatrix {idx : Type*} [DecidableEq idx] (R : Finset idx) : Matrix R idx ℝ :=
  Matrix.of fun r j ↦ if j = r.1 then 1 else 0

/-- Defining formula for `selectorMatrix`. -/
theorem selectorMatrix_def {idx : Type*} [DecidableEq idx] (R : Finset idx) :
    selectorMatrix R = Matrix.of fun r j ↦ if j = r.1 then 1 else 0 := rfl

@[simp, grind =]
theorem selectorMatrix_apply {idx : Type*} [DecidableEq idx] (R : Finset idx) (r : R) (j : idx) :
    selectorMatrix R r j = if j = r.1 then 1 else 0 := rfl

/-- Every `selectorMatrix R` satisfies `IsRowSelector`. -/
theorem isRowSelector_selectorMatrix {idx : Type*} [DecidableEq idx] (R : Finset idx) :
    IsRowSelector (selectorMatrix R) :=
  fun r ↦ ⟨r.1, fun j hj ↦ by simp [hj]⟩

@[simp, grind =]
theorem selectorMatrix_mulVec_apply {idx : Type*} [Fintype idx] [DecidableEq idx]
    (R : Finset idx) (v : idx → ℝ) (r : R) :
    (selectorMatrix R *ᵥ v) r = v r.1 := by simp [mulVec, dotProduct]

/-- `selectorMatrix R *ᵥ v = 0` holds iff $v$ vanishes on every coordinate in $R$. -/
@[simp]
theorem selectorMatrix_mulVec_eq_zero_iff {idx : Type*} [Fintype idx] [DecidableEq idx]
    (R : Finset idx) (v : idx → ℝ) :
    selectorMatrix R *ᵥ v = 0 ↔ ∀ c ∈ R, v c = 0 :=
  ⟨fun h c hc ↦ by simpa using congrFun h ⟨c, hc⟩, fun h ↦ by ext r; simpa using h r.1 r.2⟩

end VectorizationAndSelectors

/-! ### Networked constraint families: actuation delay, communication speed, and locality -/

section NetworkConstraints
variable {N_x N_u : ℕ}

/-- Binary $\{0, 1\}$-support indicator matrix $\mathrm{supp}(M)$. -/
noncomputable def supportIndicator {m n : Type*} (M : Matrix m n ℝ) : Matrix m n ℝ := by
  classical exact Matrix.of fun i j ↦ if M i j ≠ 0 then 1 else 0

/-- Defining formula for `supportIndicator`. -/
theorem supportIndicator_def {m n : Type*} (M : Matrix m n ℝ) :
    supportIndicator M = by classical exact Matrix.of fun i j ↦ if M i j ≠ 0 then 1 else 0 := rfl

@[simp, grind =]
theorem supportIndicator_apply_eq_zero_iff {m n : Type*} (M : Matrix m n ℝ) (i : m) (j : n) :
    supportIndicator M i j = 0 ↔ M i j = 0 := by classical simp [supportIndicator]

private theorem supportIndicator_apply_nonneg {m n : Type*} (M : Matrix m n ℝ) (i : m) (j : n) :
    0 ≤ supportIndicator M i j := by
  classical simp only [supportIndicator, of_apply]; split_ifs <;> norm_num

/-- Entrywise absolute-value transpose $|B^\top|$ with $(a, k)$-entry $|B_{k, a}|$. -/
def absTranspose {m n : Type*} (B : Matrix m n ℝ) : Matrix n m ℝ :=
  Matrix.of fun a k ↦ |B k a|

/-- Defining formula for `absTranspose`. -/
theorem absTranspose_def {m n : Type*} (B : Matrix m n ℝ) :
    absTranspose B = Matrix.of fun a k ↦ |B k a| := rfl

@[simp, grind =]
theorem absTranspose_apply {m n : Type*} (B : Matrix m n ℝ) (a : n) (k : m) :
    absTranspose B a k = |B k a| := rfl

/-- Binary $\{0, 1\}$-adjacency matrix $\mathcal{G}$ of the state dynamics matrix $A$. -/
noncomputable def dynamicsAdjMatrix (A : Matrix (Fin N_x) (Fin N_x) ℝ) :
    Matrix (Fin N_x) (Fin N_x) ℝ := by
  classical exact Matrix.of fun i j ↦ if A i j ≠ 0 then 1 else 0

/-- Defining formula for `dynamicsAdjMatrix`. -/
theorem dynamicsAdjMatrix_def (A : Matrix (Fin N_x) (Fin N_x) ℝ) :
    dynamicsAdjMatrix A =
      by classical exact Matrix.of fun i j ↦ if A i j ≠ 0 then 1 else 0 := rfl

@[simp, grind =]
theorem dynamicsAdjMatrix_apply_ne_zero_iff (A : Matrix (Fin N_x) (Fin N_x) ℝ) (i j : Fin N_x) :
    dynamicsAdjMatrix A i j ≠ 0 ↔ A i j ≠ 0 := by classical simp [dynamicsAdjMatrix]

private theorem dynamicsAdjMatrix_apply_nonneg (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (i j : Fin N_x) : 0 ≤ dynamicsAdjMatrix A i j := by
  classical simp only [dynamicsAdjMatrix, of_apply]; split_ifs <;> norm_num

private theorem dynamicsAdjMatrix_pow_nonneg (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (m : ℕ) (i j : Fin N_x) : 0 ≤ (dynamicsAdjMatrix A ^ m) i j := by
  induction m generalizing i j with
  | zero => rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ m ih =>
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_nonneg fun w _ ↦ mul_nonneg (dynamicsAdjMatrix_apply_nonneg A i w) (ih w j)

/-- Entry $(j, i)$ of $\mathcal{G}^m$ is nonzero iff $A^\top$ admits a directed walk of length $m$
from $i$ to $j$. -/
theorem dynamicsAdjMatrix_pow_ne_zero_iff_hasDirectedWalkOfLength
    (A : Matrix (Fin N_x) (Fin N_x) ℝ) (m : ℕ) (i j : Fin N_x) :
    (dynamicsAdjMatrix A ^ m) j i ≠ 0 ↔ Aᵀ.HasDirectedWalkOfLength m i j := by
  induction m generalizing i j with
  | zero => rw [pow_zero, hasDirectedWalkOfLength_zero_iff, Matrix.one_apply]; simp [eq_comm]
  | succ m ih =>
    rw [pow_succ', Matrix.mul_apply, hasDirectedWalkOfLength_succ_iff, ne_eq,
      Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦
        mul_nonneg (dynamicsAdjMatrix_apply_nonneg A j w) (dynamicsAdjMatrix_pow_nonneg A m w i)]
    push Not
    refine ⟨fun ⟨w, _, hw⟩ ↦ ?_, fun ⟨w, hw, hAw⟩ ↦ ⟨w, Finset.mem_univ w, ?_⟩⟩
    · rcases mul_ne_zero_iff.mp hw with ⟨hGw, hpm⟩
      exact ⟨w, (ih i w).mp hpm, (dynamicsAdjMatrix_apply_ne_zero_iff A j w).mp hGw⟩
    · exact mul_ne_zero ((dynamicsAdjMatrix_apply_ne_zero_iff A j w).mpr hAw) ((ih i w).mpr hw)

/-- Directed state-influence distance $\mathrm{dist}_{\mathcal{G}}(i, j) \in \mathbb{N} \cup
\{\infty\}$ from state $i$ to state $j$, defined as `Aᵀ.geodesicDist i j`. -/
noncomputable def influenceDist (A : Matrix (Fin N_x) (Fin N_x) ℝ) (i j : Fin N_x) : ℕ∞ :=
  Aᵀ.geodesicDist i j

/-- Defining formula for `influenceDist`. -/
theorem influenceDist_def (A : Matrix (Fin N_x) (Fin N_x) ℝ) (i j : Fin N_x) :
    influenceDist A i j = Aᵀ.geodesicDist i j := rfl

/-- `influenceDist A i j ≤ d` holds iff $(\mathcal{G}^m)_{j, i} \ne 0$ for some $m \le d$. -/
theorem influenceDist_le_iff_exists_dynamicsAdjMatrix_pow_ne_zero
    (A : Matrix (Fin N_x) (Fin N_x) ℝ) (d : ℕ) (i j : Fin N_x) :
    influenceDist A i j ≤ (d : ℕ∞) ↔ ∃ m ≤ d, (dynamicsAdjMatrix A ^ m) j i ≠ 0 := by
  rw [influenceDist_def, geodesicDist_le_coe_iff]
  exact exists_congr fun m ↦ and_congr_right fun _ ↦
    (dynamicsAdjMatrix_pow_ne_zero_iff_hasDirectedWalkOfLength A m i j).symm

/-- Any nonzero entry `(dynamicsAdjMatrix A ^ m) j i ≠ 0` bounds `influenceDist A i j ≤ m`. -/
theorem influenceDist_le_of_dynamicsAdjMatrix_pow_ne_zero
    (A : Matrix (Fin N_x) (Fin N_x) ℝ) {m : ℕ} {i j : Fin N_x}
    (hm : (dynamicsAdjMatrix A ^ m) j i ≠ 0) :
    influenceDist A i j ≤ (m : ℕ∞) :=
  (influenceDist_le_iff_exists_dynamicsAdjMatrix_pow_ne_zero A m i j).mpr ⟨m, le_rfl, hm⟩

/-- Zero-support index set on $\vec{\phi}_u$ enforcing a $\tau$-step actuation delay
($t < \tau$). -/
def actuationDelaySupport (N_x N_u T τ : ℕ) : Finset (Fin N_x × (Fin T × Fin N_u)) :=
  Finset.univ.filter fun ita ↦ ita.2.1.1 < τ

/-- Defining formula for `actuationDelaySupport`. -/
theorem actuationDelaySupport_def (N_x N_u T τ : ℕ) :
    actuationDelaySupport N_x N_u T τ = Finset.univ.filter fun ita ↦ ita.2.1.1 < τ := rfl

@[simp, grind =]
theorem mem_actuationDelaySupport {T τ : ℕ} {ita : Fin N_x × (Fin T × Fin N_u)} :
    ita ∈ actuationDelaySupport N_x N_u T τ ↔ ita.2.1.1 < τ := by simp [actuationDelaySupport]

/-- Zero-support index set on $\vec{\phi}_x$ for communication speed $v$. -/
noncomputable def commSpeedStateSupport (A : Matrix (Fin N_x) (Fin N_x) ℝ) (T : ℕ) (v : ℝ) :
    Finset (Fin N_x × (Fin T × Fin N_x)) := by
  classical
  exact Finset.univ.filter fun itj ↦
    (dynamicsAdjMatrix A ^ ⌊v * (itj.2.1.1 : ℝ)⌋₊) itj.2.2 itj.1 = 0

/-- Defining formula for `commSpeedStateSupport`. -/
theorem commSpeedStateSupport_def (A : Matrix (Fin N_x) (Fin N_x) ℝ) (T : ℕ) (v : ℝ) :
    commSpeedStateSupport A T v = by
      classical
      exact Finset.univ.filter fun itj ↦
        (dynamicsAdjMatrix A ^ ⌊v * (itj.2.1.1 : ℝ)⌋₊) itj.2.2 itj.1 = 0 := rfl

@[simp, grind =]
theorem mem_commSpeedStateSupport {A : Matrix (Fin N_x) (Fin N_x) ℝ} {T : ℕ} {v : ℝ}
    {itj : Fin N_x × (Fin T × Fin N_x)} :
    itj ∈ commSpeedStateSupport A T v ↔
      (dynamicsAdjMatrix A ^ ⌊v * (itj.2.1.1 : ℝ)⌋₊) itj.2.2 itj.1 = 0 := by
  classical simp [commSpeedStateSupport]

/-- Whenever `⌊v * t⌋₊ < influenceDist A i j`, coordinate `(i, (t, j))` lies in
`commSpeedStateSupport A T v`. -/
theorem mem_commSpeedStateSupport_of_lt_influenceDist {A : Matrix (Fin N_x) (Fin N_x) ℝ}
    {T : ℕ} {v : ℝ} {itj : Fin N_x × (Fin T × Fin N_x)}
    (hlt : (⌊v * (itj.2.1.1 : ℝ)⌋₊ : ℕ∞) < influenceDist A itj.1 itj.2.2) :
    itj ∈ commSpeedStateSupport A T v := by
  rw [mem_commSpeedStateSupport]
  by_contra hne
  exact absurd (influenceDist_le_of_dynamicsAdjMatrix_pow_ne_zero A hne) (not_le.mpr hlt)

/-- Zero-support index set on $\vec{\phi}_u$ for communication speed $v$, defined by
$(|B^\top| \mathrm{supp}(\mathcal{G}^{\lfloor v t \rfloor}))_{a, i} = 0$. -/
noncomputable def commSpeedInputSupport (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (B : Matrix (Fin N_x) (Fin N_u) ℝ) (T : ℕ) (v : ℝ) :
    Finset (Fin N_x × (Fin T × Fin N_u)) := by
  classical
  exact Finset.univ.filter fun ita ↦
    (absTranspose B * supportIndicator (dynamicsAdjMatrix A ^ ⌊v * (ita.2.1.1 : ℝ)⌋₊))
      ita.2.2 ita.1 = 0

/-- Defining formula for `commSpeedInputSupport`. -/
theorem commSpeedInputSupport_def (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (B : Matrix (Fin N_x) (Fin N_u) ℝ) (T : ℕ) (v : ℝ) :
    commSpeedInputSupport A B T v = by
      classical
      exact Finset.univ.filter fun ita ↦
        (absTranspose B * supportIndicator (dynamicsAdjMatrix A ^ ⌊v * (ita.2.1.1 : ℝ)⌋₊))
          ita.2.2 ita.1 = 0 := rfl

/-- Matrix-product membership criterion for `commSpeedInputSupport`. -/
theorem mem_commSpeedInputSupport {A : Matrix (Fin N_x) (Fin N_x) ℝ}
    {B : Matrix (Fin N_x) (Fin N_u) ℝ} {T : ℕ} {v : ℝ} {ita : Fin N_x × (Fin T × Fin N_u)} :
    ita ∈ commSpeedInputSupport A B T v ↔
      (absTranspose B * supportIndicator (dynamicsAdjMatrix A ^ ⌊v * (ita.2.1.1 : ℝ)⌋₊))
        ita.2.2 ita.1 = 0 := by
  classical simp [commSpeedInputSupport]

/-- Pointwise actuation characterization of `commSpeedInputSupport`. -/
@[simp, grind =]
theorem mem_commSpeedInputSupport_iff {A : Matrix (Fin N_x) (Fin N_x) ℝ}
    {B : Matrix (Fin N_x) (Fin N_u) ℝ} {T : ℕ} {v : ℝ} {ita : Fin N_x × (Fin T × Fin N_u)} :
    ita ∈ commSpeedInputSupport A B T v ↔
      ∀ k : Fin N_x,
        (dynamicsAdjMatrix A ^ ⌊v * (ita.2.1.1 : ℝ)⌋₊) k ita.1 ≠ 0 → B k ita.2.2 = 0 := by
  rw [mem_commSpeedInputSupport, Matrix.mul_apply,
    Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      mul_nonneg (by rw [absTranspose_apply]; exact abs_nonneg _)
        (supportIndicator_apply_nonneg _ k ita.1)]
  refine forall_congr' fun k ↦ ?_
  simp only [Finset.mem_univ, forall_true_left, absTranspose_apply, mul_eq_zero, abs_eq_zero,
    supportIndicator_apply_eq_zero_iff]
  tauto

/-- Binary $\{0, 1\}$-indicator matrix of radius-$r$ state locality ($\mathrm{dist}_{\mathcal{G}}(i,
k) \le r$). -/
noncomputable def localitySupportIndicator (A : Matrix (Fin N_x) (Fin N_x) ℝ) (r : ℕ) :
    Matrix (Fin N_x) (Fin N_x) ℝ := by
  classical exact Matrix.of fun k i ↦ if influenceDist A i k ≤ (r : ℕ∞) then 1 else 0

/-- Defining formula for `localitySupportIndicator`. -/
theorem localitySupportIndicator_def (A : Matrix (Fin N_x) (Fin N_x) ℝ) (r : ℕ) :
    localitySupportIndicator A r = by
      classical exact Matrix.of fun k i ↦ if influenceDist A i k ≤ (r : ℕ∞) then 1 else 0 := rfl

@[simp, grind =]
theorem localitySupportIndicator_apply (A : Matrix (Fin N_x) (Fin N_x) ℝ) (r : ℕ)
    (k i : Fin N_x) :
    localitySupportIndicator A r k i = if influenceDist A i k ≤ (r : ℕ∞) then 1 else 0 := by
  classical rfl

/-- Zero-support index set on $\vec{\phi}_x$ enforcing radius-$r$ locality. -/
noncomputable def localityStateSupport (A : Matrix (Fin N_x) (Fin N_x) ℝ) (T r : ℕ) :
    Finset (Fin N_x × (Fin T × Fin N_x)) := by
  classical exact Finset.univ.filter fun itj ↦ (r : ℕ∞) < influenceDist A itj.1 itj.2.2

/-- Defining formula for `localityStateSupport`. -/
theorem localityStateSupport_def (A : Matrix (Fin N_x) (Fin N_x) ℝ) (T r : ℕ) :
    localityStateSupport A T r = by
      classical exact Finset.univ.filter fun itj ↦ (r : ℕ∞) < influenceDist A itj.1 itj.2.2 := rfl

@[simp, grind =]
theorem mem_localityStateSupport {A : Matrix (Fin N_x) (Fin N_x) ℝ} {T r : ℕ}
    {itj : Fin N_x × (Fin T × Fin N_x)} :
    itj ∈ localityStateSupport A T r ↔ (r : ℕ∞) < influenceDist A itj.1 itj.2.2 := by
  classical simp [localityStateSupport]

/-- Zero-support index set on $\vec{\phi}_u$ enforcing radius-$r$ locality. -/
noncomputable def localityInputSupport (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (B : Matrix (Fin N_x) (Fin N_u) ℝ) (T r : ℕ) : Finset (Fin N_x × (Fin T × Fin N_u)) := by
  classical
  exact Finset.univ.filter fun ita ↦
    ∀ k : Fin N_x, influenceDist A ita.1 k ≤ (r : ℕ∞) → B k ita.2.2 = 0

/-- Defining formula for `localityInputSupport`. -/
theorem localityInputSupport_def (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (B : Matrix (Fin N_x) (Fin N_u) ℝ) (T r : ℕ) :
    localityInputSupport A B T r = by
      classical
      exact Finset.univ.filter fun ita ↦
        ∀ k : Fin N_x, influenceDist A ita.1 k ≤ (r : ℕ∞) → B k ita.2.2 = 0 := rfl

@[simp, grind =]
theorem mem_localityInputSupport {A : Matrix (Fin N_x) (Fin N_x) ℝ}
    {B : Matrix (Fin N_x) (Fin N_u) ℝ} {T r : ℕ} {ita : Fin N_x × (Fin T × Fin N_u)} :
    ita ∈ localityInputSupport A B T r ↔
      ∀ k : Fin N_x, influenceDist A ita.1 k ≤ (r : ℕ∞) → B k ita.2.2 = 0 := by
  classical simp [localityInputSupport]

/-- Equivalence of `localityInputSupport` with $(|B^\top| \mathrm{supp}(\phi_x))_{a, i} = 0$. -/
theorem mem_localityInputSupport_iff_absTranspose_mul_eq_zero {A : Matrix (Fin N_x) (Fin N_x) ℝ}
    {B : Matrix (Fin N_x) (Fin N_u) ℝ} {T r : ℕ} {ita : Fin N_x × (Fin T × Fin N_u)} :
    ita ∈ localityInputSupport A B T r ↔
      (absTranspose B * localitySupportIndicator A r) ita.2.2 ita.1 = 0 := by
  classical
  rw [mem_localityInputSupport, Matrix.mul_apply,
    Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ by
      simp only [absTranspose_apply, localitySupportIndicator_apply]
      refine mul_nonneg (abs_nonneg _) ?_; split_ifs <;> norm_num]
  refine forall_congr' fun k ↦ ?_
  simp only [Finset.mem_univ, forall_true_left, absTranspose_apply, localitySupportIndicator_apply,
    mul_eq_zero, abs_eq_zero, ite_eq_right_iff, one_ne_zero, imp_false, not_le]
  exact ⟨fun h ↦ by_cases (fun hk ↦ Or.inl (h hk)) (fun hk ↦ Or.inr (not_le.mp hk)),
    fun h hk ↦ h.elim id fun hgt ↦ (not_lt_of_ge hk hgt).elim⟩

/-- The actuation-delay selector matrix satisfies `IsRowSelector`. -/
theorem isRowSelector_selectorMatrix_actuationDelay (N_x N_u T τ : ℕ) :
    IsRowSelector (selectorMatrix (actuationDelaySupport N_x N_u T τ)) :=
  isRowSelector_selectorMatrix _

/-- The communication-speed state selector matrix satisfies `IsRowSelector`. -/
theorem isRowSelector_selectorMatrix_commSpeedState (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (T : ℕ) (v : ℝ) :
    IsRowSelector (selectorMatrix (commSpeedStateSupport A T v)) :=
  isRowSelector_selectorMatrix _

/-- The communication-speed input selector matrix satisfies `IsRowSelector`. -/
theorem isRowSelector_selectorMatrix_commSpeedInput (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (B : Matrix (Fin N_x) (Fin N_u) ℝ) (T : ℕ) (v : ℝ) :
    IsRowSelector (selectorMatrix (commSpeedInputSupport A B T v)) :=
  isRowSelector_selectorMatrix _

/-- The locality state selector matrix satisfies `IsRowSelector`. -/
theorem isRowSelector_selectorMatrix_localityState (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (T r : ℕ) :
    IsRowSelector (selectorMatrix (localityStateSupport A T r)) :=
  isRowSelector_selectorMatrix _

/-- The locality input selector matrix satisfies `IsRowSelector`. -/
theorem isRowSelector_selectorMatrix_localityInput (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (B : Matrix (Fin N_x) (Fin N_u) ℝ) (T r : ℕ) :
    IsRowSelector (selectorMatrix (localityInputSupport A B T r)) :=
  isRowSelector_selectorMatrix _

end NetworkConstraints

end Papers.arxiv_2403_18956
