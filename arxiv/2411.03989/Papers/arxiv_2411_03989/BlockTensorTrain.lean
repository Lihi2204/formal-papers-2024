module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harbir Antil, Sergey Dolgov, Akwum Onwunta,
   "Tensor train solution to uncertain optimization problems with shared sparsity penalty",
   arXiv:2411.03989, https://arxiv.org/abs/2411.03989. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_03989.TensorTrainQuadrature

/-!
# Block Tensor Train, Functional Block TT, and Semi-Discrete Block TT

Formalization of Block TT, Functional Block TT, and Semi-Discrete Block TT from Harbir Antil,
Sergey Dolgov, and Akwum Onwunta, *Tensor train solution to uncertain optimization problems with
shared sparsity penalty* (`arXiv:2411.03989`, `2025-09-17` staged revision), proved under standard
Lean axioms.

## Main declarations

- **Block TT & Functional Block TT**: `BlockTT`, `BlockTT.sliceAtSpatial`,
  `BlockTT.eval_eq_sum_prefix_blockCore_suffix`, `BlockTT.blockTTExpectation_eq_sum_prod`,
  `BlockTT.add`, `BlockTT.fBlockTTEval`, `BlockTT.fBlockTTEval_pts_of_lagrange`.
- **Semi-Discrete Block TT**: `SemiDiscreteBlockTT`, `SemiDiscreteBlockTT.ofRankOne`,
  `SemiDiscreteBlockTT.mapLeft`, `SemiDiscreteBlockTT.add`, `SemiDiscreteBlockTT.stack3`,
  `SemiDiscreteBlockTT.sampleToBlockTT`, `SemiDiscreteBlockTT.admitsTTWithRanks_sampleToBlockTT`.

## Source correspondence

- `sparsity2.tex` (`arXiv:2411.03989`, `2025-09-17` staged revision)
  lines 641–676 (`\eqref{eq:btt}`, `\eqref{eq:ftt}`), 741–746 (`\eqref{eq:bttk}`), and 1480–1495
  (`\eqref{eq:btt3}`): `BlockTT`, `BlockTT.fBlockTTEval`, `SemiDiscreteBlockTT`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_03989

open TensorTrain
open scoped Matrix

/-! ### 1. Block TT and Functional Block TT (`\eqref{eq:btt}`, `\eqref{eq:ftt}`) -/

/-- A `d`-mode **Block TT** decomposition with spatial index `i : Fin n_x` placed at mode `k`. -/
@[ext]
structure BlockTT (d : ℕ) (n : Fin d → ℕ) (r : Fin (d + 1) → ℕ) (n_x : ℕ) (k : Fin d)
    (R : Type*) where
  /-- Standard three-way TT cores at modes `p ≠ k`. -/
  cores : (p : Fin d) → p ≠ k → Fin (r p.castSucc) → Fin (n p) → Fin (r p.succ) → R
  /-- Four-way block core at mode `k` carrying spatial index `i : Fin n_x`. -/
  blockCore : Fin (r k.castSucc) → Fin n_x → Fin (n k) → Fin (r k.succ) → R

namespace BlockTT
section Basic
variable {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {n_x : ℕ} {k : Fin d} {R : Type*}

section Slices
variable (B : BlockTT d n r n_x k R)
/-- Freezing `i : Fin n_x` in a `BlockTT` yields a scalar `TTDecomposition`. -/
def sliceAtSpatial (i : Fin n_x) : TTDecomposition d n r R where
  cores p α s β := if h : p = k then B.blockCore (h ▸ α) i (h ▸ s) (h ▸ β) else B.cores p h α s β
@[simp, grind =] theorem sliceAtSpatial_cores_self (i : Fin n_x) (α : Fin (r k.castSucc))
    (s : Fin (n k)) (β : Fin (r k.succ)) :
    (B.sliceAtSpatial i).cores k α s β = B.blockCore α i s β := by simp [sliceAtSpatial]
@[simp, grind =] theorem sliceAtSpatial_cores_ne (i : Fin n_x) {p : Fin d} (hp : p ≠ k)
    (α : Fin (r p.castSucc)) (s : Fin (n p)) (β : Fin (r p.succ)) :
    (B.sliceAtSpatial i).cores p α s β = B.cores p hp α s β := by simp [sliceAtSpatial, hp]
/-- Bond-matrix slice of `B.blockCore` at spatial index `i` and mode index `s : Fin (n k)`. -/
def blockCoreSlice (i : Fin n_x) (s : Fin (n k)) :
    Matrix (Fin (r ⟨k.1, Nat.lt_succ_of_le k.2.le⟩))
      (Fin (r ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩)) R := Matrix.of fun α β ↦ B.blockCore α i s β
theorem blockCoreSlice_def (i : Fin n_x) (s : Fin (n k)) :
    B.blockCoreSlice i s = Matrix.of fun α β ↦ B.blockCore α i s β := by rfl
@[simp, grind =] theorem blockCoreSlice_apply (i : Fin n_x) (s : Fin (n k))
    (α : Fin (r ⟨k.1, Nat.lt_succ_of_le k.2.le⟩)) (β : Fin (r ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩)) :
    B.blockCoreSlice i s α β = B.blockCore α i s β := by rfl
@[simp, grind =] theorem slice_sliceAtSpatial_self (i : Fin n_x) (s : Fin (n k)) :
    (B.sliceAtSpatial i).slice k s = B.blockCoreSlice i s := by
  ext α β; rw [TTDecomposition.slice_apply, sliceAtSpatial_cores_self, blockCoreSlice_apply]
end Slices

/-- Spatial-independent `TTDecomposition` sharing `B.cores` at `p ≠ k` with zero at `p = k`. -/
def skeletonTT [Zero R] (B : BlockTT d n r n_x k R) : TTDecomposition d n r R where
  cores p α s β := if h : p = k then 0 else B.cores p h α s β
@[simp, grind =] theorem skeletonTT_cores_self [Zero R] (B : BlockTT d n r n_x k R)
    (α : Fin (r k.castSucc)) (s : Fin (n k)) (β : Fin (r k.succ)) :
    B.skeletonTT.cores k α s β = 0 := by simp [skeletonTT]
@[simp, grind =] theorem skeletonTT_cores_ne [Zero R] (B : BlockTT d n r n_x k R) {p : Fin d}
    (hp : p ≠ k) (α : Fin (r p.castSucc)) (s : Fin (n p)) (β : Fin (r p.succ)) :
    B.skeletonTT.cores p α s β = B.cores p hp α s β := by simp [skeletonTT, hp]

section FirstCore
variable [NeZero d]
  (firstCore : Fin n_x → Fin (n ⟨0, NeZero.pos d⟩) →
    Fin (r ⟨1, Nat.succ_lt_succ (NeZero.pos d)⟩) → R)
  (tailCores : (p : Fin d) → p.1 ≠ 0 → Fin (r p.castSucc) → Fin (n p) → Fin (r p.succ) → R)
/-- Construct a `BlockTT` with the spatial block core placed at the first mode `k = 0`. -/
def ofFirstCore : BlockTT d n r n_x ⟨0, NeZero.pos d⟩ R where
  cores p hp := tailCores p (fun h0 ↦ hp (Fin.ext h0))
  blockCore _ i j β := firstCore i j (Fin.cast (congr_arg r (Fin.ext rfl)) β)
@[simp, grind =] theorem ofFirstCore_cores (p : Fin d) (hp : p ≠ ⟨0, NeZero.pos d⟩)
    (α : Fin (r p.castSucc)) (s : Fin (n p)) (β : Fin (r p.succ)) :
    (ofFirstCore firstCore tailCores).cores p hp α s β =
      tailCores p (fun h0 ↦ hp (Fin.ext h0)) α s β := by rfl
@[simp, grind =] theorem ofFirstCore_blockCore
    (α : Fin (r (⟨0, NeZero.pos d⟩ : Fin d).castSucc)) (i : Fin n_x)
    (j : Fin (n ⟨0, NeZero.pos d⟩)) (β : Fin (r (⟨0, NeZero.pos d⟩ : Fin d).succ)) :
    (ofFirstCore firstCore tailCores).blockCore α i j β =
      firstCore i j (Fin.cast (congr_arg r (Fin.ext rfl)) β) := by rfl
end FirstCore

section Semiring
variable [Semiring R] (B : BlockTT d n r n_x k R)
/-- Prefix matrix chain up to `m ≤ k.1` is independent of `i` and agrees with `B.skeletonTT`. -/
theorem prefixMat_sliceAtSpatial_eq (i : Fin n_x) (m : ℕ) (hm : m ≤ k.1)
    (idx : (p : Fin d) → Fin (n p)) :
    (B.sliceAtSpatial i).prefixMat m (hm.trans k.2.le) idx =
      B.skeletonTT.prefixMat m (hm.trans k.2.le) idx := by
  induction m with
  | zero => rw [TTDecomposition.prefixMat_zero, TTDecomposition.prefixMat_zero]
  | succ m ih =>
    have hne : (⟨m, by omega⟩ : Fin d) ≠ k :=
      fun h ↦ by have := congr_arg Fin.val h; dsimp at this; omega
    rw [TTDecomposition.prefixMat_succ, TTDecomposition.prefixMat_succ, ih (Nat.le_of_succ_le hm)]
    congr 1; ext α β; rw [TTDecomposition.slice_apply, TTDecomposition.slice_apply,
      sliceAtSpatial_cores_ne B i hne, skeletonTT_cores_ne B hne]
/-- Suffix matrix chain from `m ≥ k.1 + 1` is independent of `i` and agrees with `B.skeletonTT`. -/
theorem suffixMat_sliceAtSpatial_eq (i : Fin n_x) (m : ℕ) (hkm : k.1 + 1 ≤ m) (hm : m ≤ d)
    (idx : (p : Fin d) → Fin (n p)) :
    (B.sliceAtSpatial i).suffixMat m hm idx = B.skeletonTT.suffixMat m hm idx := by
  refine suffix_induction (fun m' hm' ↦ k.1 + 1 ≤ m' →
      (B.sliceAtSpatial i).suffixMat m' hm' idx = B.skeletonTT.suffixMat m' hm' idx)
    (fun _ ↦ by rw [TTDecomposition.suffixMat_last, TTDecomposition.suffixMat_last])
    (fun m' hlt ih hkm' ↦ ?_) m hm hkm
  have hne : (⟨m', hlt⟩ : Fin d) ≠ k :=
    fun h ↦ by have := congr_arg Fin.val h; dsimp at this; omega
  rw [TTDecomposition.suffixMat_eq_slice_mul _ m' hlt,
    TTDecomposition.suffixMat_eq_slice_mul _ m' hlt, ih (Nat.le_succ_of_le hkm')]
  congr 1; ext α β; rw [TTDecomposition.slice_apply, TTDecomposition.slice_apply,
    sliceAtSpatial_cores_ne B i hne, skeletonTT_cores_ne B hne]

variable [NeZero (r 0)] [NeZero (r (Fin.last d))]
/-- Evaluation of a `BlockTT` at spatial index `i` and multi-index `idx`. -/
def eval (i : Fin n_x) (idx : (p : Fin d) → Fin (n p)) : R := (B.sliceAtSpatial i).eval idx
theorem eval_def : B.eval = fun i idx ↦ (B.sliceAtSpatial i).eval idx := by rfl
@[simp, grind =] theorem eval_apply (i : Fin n_x) (idx : (p : Fin d) → Fin (n p)) :
    B.eval i idx = (B.sliceAtSpatial i).eval idx := by rfl
/-- Matrix-chain factorization of `B.eval i idx` isolating `B.blockCoreSlice`. -/
theorem eval_eq_prefixMat_mul_blockCoreSlice_mul_suffixMat (i : Fin n_x)
    (idx : (p : Fin d) → Fin (n p)) : B.eval i idx =
      (B.skeletonTT.prefixMat k.1 k.2.le idx * B.blockCoreSlice i (idx k) *
          B.skeletonTT.suffixMat (k.1 + 1) k.2 idx)
        ⟨0, NeZero.pos (r 0)⟩ ⟨0, NeZero.pos (r (Fin.last d))⟩ := by
  rw [eval_apply, TTDecomposition.eval_def,
    ← (B.sliceAtSpatial i).prefixMat_mul_slice_mul_suffixMat k idx,
    prefixMat_sliceAtSpatial_eq B i k.1 le_rfl idx,
    suffixMat_sliceAtSpatial_eq B i (k.1 + 1) le_rfl k.2 idx, slice_sliceAtSpatial_self]
/-- Double-sum expansion of `B.eval i idx` isolating `B.blockCore` at mode `k`. -/
theorem eval_eq_sum_prefix_blockCore_suffix (i : Fin n_x) (idx : (p : Fin d) → Fin (n p)) :
    B.eval i idx = ∑ α : Fin (r k.castSucc), ∑ β : Fin (r k.succ),
      B.skeletonTT.prefixMat k.1 k.2.le idx ⟨0, NeZero.pos (r 0)⟩ α *
        B.blockCore α i (idx k) β *
          B.skeletonTT.suffixMat (k.1 + 1) k.2 idx β ⟨0, NeZero.pos (r (Fin.last d))⟩ := by
  rw [eval_apply, (B.sliceAtSpatial i).eval_eq_sum_prefix_slice_suffix k idx]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
  rw [prefixMat_sliceAtSpatial_eq B i k.1 le_rfl idx,
    suffixMat_sliceAtSpatial_eq B i (k.1 + 1) le_rfl k.2 idx, sliceAtSpatial_cores_self]
/-- Spatial expectation vector `i ↦ ttExpectation (B.sliceAtSpatial i) w` of a `BlockTT`. -/
def blockTTExpectation (w : (p : Fin d) → Fin (n p) → R) (i : Fin n_x) : R :=
  ttExpectation (B.sliceAtSpatial i) w
theorem blockTTExpectation_def (w : (p : Fin d) → Fin (n p) → R) :
    B.blockTTExpectation w = fun i ↦ ttExpectation (B.sliceAtSpatial i) w := by rfl
@[simp, grind =] theorem blockTTExpectation_apply (w : (p : Fin d) → Fin (n p) → R) (i : Fin n_x) :
    B.blockTTExpectation w i = ttExpectation (B.sliceAtSpatial i) w := by rfl
/-- Every spatial slice `B.eval i` of a `BlockTT` with unit boundary ranks admits TT ranks `r`. -/
theorem admitsTTWithRanks_sliceAtSpatial (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1) (i : Fin n_x) :
    AdmitsTTWithRanks r (B.eval i) :=
  (admitsTTWithRanks_iff_eval r (B.eval i)).mpr ⟨hr0, hrd, B.sliceAtSpatial i, rfl⟩
end Semiring

/-- `B.blockTTExpectation w i` equals the full tensor-product quadrature sum of `B.eval i`. -/
theorem blockTTExpectation_eq_sum_prod [CommSemiring R] [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (B : BlockTT d n r n_x k R) (w : (p : Fin d) → Fin (n p) → R) (i : Fin n_x) :
    B.blockTTExpectation w i =
      ∑ idx : (p : Fin d) → Fin (n p), (∏ p : Fin d, w p (idx p)) * B.eval i idx := by
  rw [blockTTExpectation_apply, ttExpectation_eq_sum_prod]; rfl

section BlockAdd
variable {r₁ r₂ : Fin (d + 1) → ℕ} (B₁ : BlockTT d n r₁ n_x k R) (B₂ : BlockTT d n r₂ n_x k R)
  (hr10 : r₁ 0 = 1) (hr1d : r₁ (Fin.last d) = 1) (hr20 : r₂ 0 = 1) (hr2d : r₂ (Fin.last d) = 1)
/-- Direct sum of two `BlockTT` decompositions with unit boundary ranks (`sumRank r₁ r₂`). -/
def add [AddZeroClass R] : BlockTT d n (sumRank r₁ r₂) n_x k R where
  cores p hp α s β :=
    (match ttBondLeft r₁ r₂ hr10 hr1d p.castSucc α, ttBondLeft r₁ r₂ hr10 hr1d p.succ β with
      | some α₁, some β₁ => B₁.cores p hp α₁ s β₁ | _, _ => 0) +
    (match ttBondRight r₁ r₂ hr20 hr2d p.castSucc α, ttBondRight r₁ r₂ hr20 hr2d p.succ β with
      | some α₂, some β₂ => B₂.cores p hp α₂ s β₂ | _, _ => 0)
  blockCore α i s β :=
    (match ttBondLeft r₁ r₂ hr10 hr1d k.castSucc α, ttBondLeft r₁ r₂ hr10 hr1d k.succ β with
      | some α₁, some β₁ => B₁.blockCore α₁ i s β₁ | _, _ => 0) +
    (match ttBondRight r₁ r₂ hr20 hr2d k.castSucc α, ttBondRight r₁ r₂ hr20 hr2d k.succ β with
      | some α₂, some β₂ => B₂.blockCore α₂ i s β₂ | _, _ => 0)
theorem add_cores [AddZeroClass R] (p : Fin d) (hp : p ≠ k) (α : Fin (sumRank r₁ r₂ p.castSucc))
    (s : Fin (n p)) (β : Fin (sumRank r₁ r₂ p.succ)) :
    (B₁.add B₂ hr10 hr1d hr20 hr2d).cores p hp α s β =
      (match ttBondLeft r₁ r₂ hr10 hr1d p.castSucc α, ttBondLeft r₁ r₂ hr10 hr1d p.succ β with
        | some α₁, some β₁ => B₁.cores p hp α₁ s β₁ | _, _ => 0) +
      (match ttBondRight r₁ r₂ hr20 hr2d p.castSucc α, ttBondRight r₁ r₂ hr20 hr2d p.succ β with
        | some α₂, some β₂ => B₂.cores p hp α₂ s β₂ | _, _ => 0) := by rfl
theorem add_blockCore [AddZeroClass R] (α : Fin (sumRank r₁ r₂ k.castSucc)) (i : Fin n_x)
    (s : Fin (n k)) (β : Fin (sumRank r₁ r₂ k.succ)) :
    (B₁.add B₂ hr10 hr1d hr20 hr2d).blockCore α i s β =
      (match ttBondLeft r₁ r₂ hr10 hr1d k.castSucc α, ttBondLeft r₁ r₂ hr10 hr1d k.succ β with
        | some α₁, some β₁ => B₁.blockCore α₁ i s β₁ | _, _ => 0) +
      (match ttBondRight r₁ r₂ hr20 hr2d k.castSucc α, ttBondRight r₁ r₂ hr20 hr2d k.succ β with
        | some α₂, some β₂ => B₂.blockCore α₂ i s β₂ | _, _ => 0) := by rfl
/-- Evaluating `B₁.add B₂` recovers `B₁.eval + B₂.eval` pointwise. -/
theorem eval_add [Semiring R] [NeZero (r₁ 0)] [NeZero (r₁ (Fin.last d))] [NeZero (r₂ 0)]
    [NeZero (r₂ (Fin.last d))] : (B₁.add B₂ hr10 hr1d hr20 hr2d).eval = B₁.eval + B₂.eval := by
  ext i idx
  have h := congr_fun (eval_add_of_cores (B₁.sliceAtSpatial i) (B₂.sliceAtSpatial i)
    ((B₁.add B₂ hr10 hr1d hr20 hr2d).sliceAtSpatial i) hr10 hr1d hr20 hr2d
    (Nat.zero_lt_of_lt k.2) fun p α s β ↦ by
      by_cases hpk : p = k
      · subst hpk; simp only [sliceAtSpatial_cores_self, add_blockCore]
        cases ttBondLeft r₁ r₂ hr10 hr1d _ α <;> cases ttBondLeft r₁ r₂ hr10 hr1d _ β <;>
          cases ttBondRight r₁ r₂ hr20 hr2d _ α <;>
          cases ttBondRight r₁ r₂ hr20 hr2d _ β <;> rfl
      · simp only [sliceAtSpatial_cores_ne _ _ hpk, add_cores]
        cases ttBondLeft r₁ r₂ hr10 hr1d _ α <;> cases ttBondLeft r₁ r₂ hr10 hr1d _ β <;>
          cases ttBondRight r₁ r₂ hr20 hr2d _ α <;>
          cases ttBondRight r₁ r₂ hr20 hr2d _ β <;> rfl) idx
  simpa only [eval_apply, Pi.add_apply] using h
end BlockAdd
end Basic

section FunctionalBlockTT
variable {d : ℕ} {X : Fin d → Type*} {X_x : Type*} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
  {n_x : ℕ} {k : Fin d} {R : Type*}

section Contract
variable [Semiring R] (B : BlockTT d n r n_x k R)
/-- Contract the spatial index of `B` against `c : Fin n_x → R` into a `TTDecomposition`. -/
def contractSpatial (c : Fin n_x → R) : TTDecomposition d n r R where
  cores p α s β :=
    if h : p = k then ∑ i : Fin n_x, c i * B.blockCore (h ▸ α) i (h ▸ s) (h ▸ β)
    else B.cores p h α s β
@[simp, grind =] theorem contractSpatial_cores_self (c : Fin n_x → R) (α : Fin (r k.castSucc))
    (s : Fin (n k)) (β : Fin (r k.succ)) :
    (B.contractSpatial c).cores k α s β = ∑ i : Fin n_x, c i * B.blockCore α i s β := by
  simp [contractSpatial]
@[simp, grind =] theorem contractSpatial_cores_ne (c : Fin n_x → R) {p : Fin d} (hp : p ≠ k)
    (α : Fin (r p.castSucc)) (s : Fin (n p)) (β : Fin (r p.succ)) :
    (B.contractSpatial c).cores p α s β = B.cores p hp α s β := by simp [contractSpatial, hp]
private lemma fttPrefixMat_contractSpatial_eq (Φ : (p : Fin d) → Fin (n p) → X p → R)
    (c : Fin n_x → R) (m : ℕ) (hm : m ≤ k.1) (ξ : (p : Fin d) → X p) :
    fttPrefixMat Φ (B.contractSpatial c) m (hm.trans k.2.le) ξ =
      fttPrefixMat Φ B.skeletonTT m (hm.trans k.2.le) ξ := by
  induction m with
  | zero => rw [fttPrefixMat_zero, fttPrefixMat_zero]
  | succ m ih =>
    have hne : (⟨m, by omega⟩ : Fin d) ≠ k :=
      fun h ↦ by have := congr_arg Fin.val h; dsimp at this; omega
    rw [fttPrefixMat_succ, fttPrefixMat_succ, ih (Nat.le_of_succ_le hm)]
    congr 1; ext α β; rw [fttCoreSlice_apply, fttCoreSlice_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [contractSpatial_cores_ne B c hne, B.skeletonTT_cores_ne hne]
private lemma fttSuffixMat_contractSpatial_eq (Φ : (p : Fin d) → Fin (n p) → X p → R)
    (c : Fin n_x → R) (m : ℕ) (hkm : k.1 + 1 ≤ m) (hm : m ≤ d) (ξ : (p : Fin d) → X p) :
    fttSuffixMat Φ (B.contractSpatial c) m hm ξ = fttSuffixMat Φ B.skeletonTT m hm ξ := by
  refine suffix_induction (fun m' hm' ↦ k.1 + 1 ≤ m' →
      fttSuffixMat Φ (B.contractSpatial c) m' hm' ξ = fttSuffixMat Φ B.skeletonTT m' hm' ξ)
    (fun _ ↦ by rw [fttSuffixMat_last, fttSuffixMat_last]) (fun m' hlt ih hkm' ↦ ?_) m hm hkm
  have hne : (⟨m', hlt⟩ : Fin d) ≠ k :=
    fun h ↦ by have := congr_arg Fin.val h; dsimp at this; omega
  rw [fttSuffixMat_of_lt Φ _ m' hlt, fttSuffixMat_of_lt Φ _ m' hlt, ih (Nat.le_succ_of_le hkm')]
  congr 1; ext α β; rw [fttCoreSlice_apply, fttCoreSlice_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [contractSpatial_cores_ne B c hne, B.skeletonTT_cores_ne hne]
end Contract

section Interp
variable (ψ : Fin n_x → X_x → R) (Φ : (p : Fin d) → Fin (n p) → X p → R)
  (B : BlockTT d n r n_x k R)
/-- Functional Block TT core matrix slice at mode `k` evaluated at `(x, ξ_k)`. -/
def fBlockTTCoreSlice [Semiring R] (x : X_x) (ξ_k : X k) :
    Matrix (Fin (r ⟨k.1, Nat.lt_succ_of_le k.2.le⟩))
      (Fin (r ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩)) R :=
  fttCoreSlice Φ (B.contractSpatial fun i ↦ ψ i x) k ξ_k
theorem fBlockTTCoreSlice_def [Semiring R] (x : X_x) (ξ_k : X k) :
    B.fBlockTTCoreSlice ψ Φ x ξ_k =
      fttCoreSlice Φ (B.contractSpatial fun i ↦ ψ i x) k ξ_k := by rfl
/-- Entrywise expansion of `BlockTT.fBlockTTCoreSlice` over spatial and stochastic basis indices. -/
@[simp, grind =] theorem fBlockTTCoreSlice_apply [CommSemiring R] (x : X_x) (ξ_k : X k)
    (α : Fin (r ⟨k.1, Nat.lt_succ_of_le k.2.le⟩)) (β : Fin (r ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩)) :
    B.fBlockTTCoreSlice ψ Φ x ξ_k α β =
      ∑ i : Fin n_x, ∑ j : Fin (n k), ψ i x * B.blockCore α i j β * Φ k j ξ_k := by
  rw [fBlockTTCoreSlice_def, fttCoreSlice_apply]
  simp_rw [contractSpatial_cores_self, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
/-- Functional Block TT evaluation `u_h(x, ξ)`. -/
def fBlockTTEval [Semiring R] [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (x : X_x) (ξ : (p : Fin d) → X p) : R := fttEval Φ (B.contractSpatial fun i ↦ ψ i x) ξ
theorem fBlockTTEval_def [Semiring R] [NeZero (r 0)] [NeZero (r (Fin.last d))] :
    B.fBlockTTEval ψ Φ = fun x ξ ↦ fttEval Φ (B.contractSpatial fun i ↦ ψ i x) ξ := by rfl
@[simp, grind =] theorem fBlockTTEval_apply [Semiring R] [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (x : X_x) (ξ : (p : Fin d) → X p) :
    B.fBlockTTEval ψ Φ x ξ = fttEval Φ (B.contractSpatial fun i ↦ ψ i x) ξ := by rfl
/-- Prefix–blockCore–suffix factorization of `BlockTT.fBlockTTEval`. -/
theorem fBlockTTEval_eq_prefix_core_suffix [Semiring R] [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (x : X_x) (ξ : (p : Fin d) → X p) : B.fBlockTTEval ψ Φ x ξ =
      (fttPrefixMat Φ B.skeletonTT k.1 k.2.le ξ * B.fBlockTTCoreSlice ψ Φ x (ξ k) *
          fttSuffixMat Φ B.skeletonTT (k.1 + 1) k.2 ξ)
        ⟨0, NeZero.pos (r 0)⟩ ⟨0, NeZero.pos (r (Fin.last d))⟩ := by
  rw [fBlockTTEval_apply, fttEval_eq_prefix_core_suffix,
    fttPrefixMat_contractSpatial_eq B Φ _ k.1 le_rfl ξ,
    fttSuffixMat_contractSpatial_eq B Φ _ (k.1 + 1) le_rfl k.2 ξ, fBlockTTCoreSlice_def]
/-- Spatial expansion of `BlockTT.fBlockTTEval` in terms of `fttEval` on `B.sliceAtSpatial i`. -/
theorem fBlockTTEval_eq_sum_spatial [CommSemiring R] [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (x : X_x) (ξ : (p : Fin d) → X p) :
    B.fBlockTTEval ψ Φ x ξ = ∑ i : Fin n_x, ψ i x * fttEval Φ (B.sliceAtSpatial i) ξ := by
  rw [fBlockTTEval_eq_prefix_core_suffix]
  have hslice : B.fBlockTTCoreSlice ψ Φ x (ξ k) =
      ∑ i : Fin n_x, ψ i x • fttCoreSlice Φ (B.sliceAtSpatial i) k (ξ k) := by
    ext α β; simp only [fBlockTTCoreSlice_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      fttCoreSlice_apply, sliceAtSpatial_cores_self, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hslice, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]; congr 1
  rw [fttEval_eq_prefix_core_suffix Φ (B.sliceAtSpatial i) k ξ]
  have hEq : B.contractSpatial (fun j ↦ if j = i then (1 : R) else 0) = B.sliceAtSpatial i := by
    ext p α s β; by_cases hp : p = k
    · subst hp; simp
    · simp [hp]
  rw [← hEq, fttPrefixMat_contractSpatial_eq B Φ _ k.1 le_rfl ξ,
    fttSuffixMat_contractSpatial_eq B Φ _ (k.1 + 1) le_rfl k.2 ξ]
/-- Full tensor-product basis expansion of `BlockTT.fBlockTTEval`. -/
theorem fBlockTTEval_eq_sum_eval_mul_prod [CommSemiring R] [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (x : X_x) (ξ : (p : Fin d) → X p) :
    B.fBlockTTEval ψ Φ x ξ = ∑ i : Fin n_x, ∑ idx : (p : Fin d) → Fin (n p),
      ψ i x * B.eval i idx * ∏ p : Fin d, Φ p (idx p) (ξ p) := by
  rw [fBlockTTEval_eq_sum_spatial]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [fttEval_eq_sum_eval_mul_prod, Finset.mul_sum]
  exact Finset.sum_congr rfl fun idx _ ↦ by rw [eval_apply]; ring
/-- Lagrange collocation identity for `BlockTT.fBlockTTEval` at stochastic nodes `pts`. -/
theorem fBlockTTEval_pts_of_lagrange [CommSemiring R] [NeZero (r 0)] [NeZero (r (Fin.last d))]
    {pts : (p : Fin d) → Fin (n p) → X p}
    (hlag : ∀ (p : Fin d) (j s : Fin (n p)), Φ p s (pts p j) = if j = s then 1 else 0)
    (x : X_x) (idx : (p : Fin d) → Fin (n p)) :
    B.fBlockTTEval ψ Φ x (fun p ↦ pts p (idx p)) = ∑ i : Fin n_x, ψ i x * B.eval i idx := by
  rw [fBlockTTEval_eq_sum_spatial]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [fttEval_pts_of_lagrange Φ (B.sliceAtSpatial i) hlag idx, eval_apply]
end Interp
end FunctionalBlockTT
end BlockTT

/-! ### 2. Semi-discrete Block TT (`\eqref{eq:btt3}`, lines 668–676, 1480–1591) -/

/-- A `d`-mode **semi-discrete Block TT** decomposition for `d ≥ 1` (`[NeZero d]`), representing
`u^{(1)}(ξ_0) * u^{(2)}(ξ_1) * ⋯ * u^{(d)}(ξ_{d-1})` with spatial dimension `m`. -/
@[ext]
structure SemiDiscreteBlockTT (d m : ℕ) [NeZero d] (X : Fin d → Type*)
    (r : Fin (d + 1) → ℕ) (R : Type*) where
  /-- First functional block core `u^{(1)}(ξ_0) ∈ R^{m × r_1}`. -/
  firstCore : X ⟨0, NeZero.pos d⟩ →
    Matrix (Fin m) (Fin (r ⟨1, Nat.succ_lt_succ (NeZero.pos d)⟩)) R
  /-- Scalar-mode functional cores `u^{(p+1)}(ξ_p) ∈ R^{r_p × r_{p+1}}` for `p ≠ 0`. -/
  tailCores : (p : Fin d) → p.1 ≠ 0 → X p →
    Matrix (Fin (r ⟨p.1, Nat.lt_succ_of_le p.2.le⟩)) (Fin (r ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩)) R

namespace SemiDiscreteBlockTT
theorem lastIdx_pos {d : ℕ} [NeZero d] {r : Fin (d + 1) → ℕ} [NeZero (r (Fin.last d))] :
    0 < r ⟨d - 1 + 1, by have := NeZero.pos d; omega⟩ := by
  rw [show (⟨d - 1 + 1, by have := NeZero.pos d; omega⟩ : Fin (d + 1)) = Fin.last d from
    Fin.ext (by dsimp; have := NeZero.pos d; omega)]; exact NeZero.pos (r (Fin.last d))

section CoreOps
variable {d m : ℕ} [NeZero d] {X : Fin d → Type*} {r : Fin (d + 1) → ℕ} {R : Type*}
/-- Prefix product of the tail cores `u^{(2)}(ξ_1) * ⋯ * u^{(k+1)}(ξ_k)` for `k ≤ d - 1`. -/
def tailPrefixMat [Semiring R] (U : SemiDiscreteBlockTT d m X r R) :
    (k : ℕ) → (hk : k ≤ d - 1) → ((p : Fin d) → X p) →
      Matrix (Fin (r ⟨1, Nat.succ_lt_succ (NeZero.pos d)⟩))
        (Fin (r ⟨k + 1, by have := NeZero.pos d; omega⟩)) R
  | 0, _, _ => 1
  | k + 1, hk, ξ => U.tailPrefixMat k (Nat.le_of_succ_le hk) ξ *
      U.tailCores ⟨k + 1, by have := NeZero.pos d; omega⟩ (Nat.succ_ne_zero k)
        (ξ ⟨k + 1, by have := NeZero.pos d; omega⟩)

section EvalOps
variable [Semiring R] (U : SemiDiscreteBlockTT d m X r R)
@[simp, grind =] theorem tailPrefixMat_zero (h0 : 0 ≤ d - 1) (ξ : (p : Fin d) → X p) :
    U.tailPrefixMat 0 h0 ξ = 1 := by rfl
@[simp, grind =] theorem tailPrefixMat_succ (k : ℕ) (hk : k + 1 ≤ d - 1) (ξ : (p : Fin d) → X p) :
    U.tailPrefixMat (k + 1) hk ξ = U.tailPrefixMat k (Nat.le_of_succ_le hk) ξ *
      U.tailCores ⟨k + 1, by have := NeZero.pos d; omega⟩ (Nat.succ_ne_zero k)
        (ξ ⟨k + 1, by have := NeZero.pos d; omega⟩) := by rfl
/-- Vector-valued evaluation of a semi-discrete Block TT. -/
def eval [NeZero (r (Fin.last d))] (ξ : (p : Fin d) → X p) : Fin m → R :=
  fun i ↦ (U.firstCore (ξ ⟨0, NeZero.pos d⟩) * U.tailPrefixMat (d - 1) le_rfl ξ) i ⟨0, lastIdx_pos⟩
theorem eval_def [NeZero (r (Fin.last d))] : U.eval = fun ξ i ↦
    (U.firstCore (ξ ⟨0, NeZero.pos d⟩) * U.tailPrefixMat (d - 1) le_rfl ξ) i
      ⟨0, lastIdx_pos⟩ := by rfl
theorem eval_apply [NeZero (r (Fin.last d))] (ξ : (p : Fin d) → X p) (i : Fin m) :
    U.eval ξ i = (U.firstCore (ξ ⟨0, NeZero.pos d⟩) * U.tailPrefixMat (d - 1) le_rfl ξ) i
      ⟨0, lastIdx_pos⟩ := by rfl
end EvalOps

section RankOne
variable (v : X ⟨0, NeZero.pos d⟩ → Fin m → R) (f : (p : Fin d) → X p → R)
/-- Rank-1 semi-discrete Block TT representing `ξ ↦ (∏_{p ≠ 0} f p (ξ p)) • v (ξ 0)`. -/
def ofRankOne : SemiDiscreteBlockTT d m X (fun _ ↦ 1) R where
  firstCore x₀ := Matrix.of fun i _ ↦ v x₀ i
  tailCores p _ x_p := Matrix.of fun _ _ ↦ f p x_p
@[simp, grind =] theorem ofRankOne_firstCore (x₀ : X ⟨0, NeZero.pos d⟩) (i : Fin m) (β : Fin 1) :
    (ofRankOne v f).firstCore x₀ i β = v x₀ i := by rfl
@[simp, grind =] theorem ofRankOne_tailCores (p : Fin d) (hp : p.1 ≠ 0) (x_p : X p) (α β : Fin 1) :
    (ofRankOne v f).tailCores p hp x_p α β = f p x_p := by rfl
/-- Evaluation of `SemiDiscreteBlockTT.ofRankOne` reproduces `(∏_{p ≠ 0} f p (ξ p)) • v (ξ 0)`. -/
theorem eval_ofRankOne [CommSemiring R] (ξ : (p : Fin d) → X p) : (ofRankOne v f).eval ξ =
    (∏ p ∈ Finset.univ.erase ⟨0, NeZero.pos d⟩, f p (ξ p)) • v (ξ ⟨0, NeZero.pos d⟩) := by
  have htail : ∀ (k : ℕ) (hk : k ≤ d - 1), (ofRankOne v f).tailPrefixMat k hk ξ 0 0 =
      ∏ p ∈ Finset.univ.filter (fun p : Fin d ↦ 1 ≤ p.1 ∧ p.1 ≤ k), f p (ξ p) := by
    intro k hk; induction k with
    | zero =>
      rw [tailPrefixMat_zero, Matrix.one_apply_eq]
      have hEmp : Finset.univ.filter (fun p : Fin d ↦ 1 ≤ p.1 ∧ p.1 ≤ 0) = ∅ := by
        ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false]; omega
      rw [hEmp, Finset.prod_empty]
    | succ k ih =>
      have hfilt : Finset.univ.filter (fun p : Fin d ↦ 1 ≤ p.1 ∧ p.1 ≤ k + 1) =
          insert ⟨k + 1, by have := NeZero.pos d; omega⟩
            (Finset.univ.filter (fun p : Fin d ↦ 1 ≤ p.1 ∧ p.1 ≤ k)) := by
        ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      have hnot : (⟨k + 1, by have := NeZero.pos d; omega⟩ : Fin d) ∉
          Finset.univ.filter (fun p : Fin d ↦ 1 ≤ p.1 ∧ p.1 ≤ k) := by simp
      rw [tailPrefixMat_succ, Matrix.mul_apply, Fin.sum_univ_one, ih (Nat.le_of_succ_le hk),
        ofRankOne_tailCores, hfilt, Finset.prod_insert hnot, mul_comm]
  ext i; rw [eval_apply, Matrix.mul_apply, Fin.sum_univ_one]
  change (ofRankOne v f).firstCore (ξ ⟨0, NeZero.pos d⟩) i 0 *
      (ofRankOne v f).tailPrefixMat (d - 1) le_rfl ξ 0 0 = _
  rw [ofRankOne_firstCore, htail (d - 1) le_rfl]
  have heq : Finset.univ.filter (fun p : Fin d ↦ 1 ≤ p.1 ∧ p.1 ≤ d - 1) =
      Finset.univ.erase ⟨0, NeZero.pos d⟩ := by
    rcases d with _ | d'
    · exact absurd rfl (NeZero.ne 0)
    · ext p; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true,
        Fin.ext_iff, ne_eq, Nat.add_sub_cancel]; have := p.2; omega
  rw [heq, Pi.smul_apply, smul_eq_mul, mul_comm]
end RankOne

section MapLeft
variable [Semiring R] {m' : ℕ} (M : X ⟨0, NeZero.pos d⟩ → Matrix (Fin m') (Fin m) R)
  (U : SemiDiscreteBlockTT d m X r R)
/-- Left spatial matrix action `M(ξ_0) * u(ξ)` preserves the exact TT ranks `r`. -/
def mapLeft : SemiDiscreteBlockTT d m' X r R where
  firstCore x₀ := M x₀ * U.firstCore x₀
  tailCores := U.tailCores
@[simp, grind =] theorem mapLeft_firstCore (x₀ : X ⟨0, NeZero.pos d⟩) :
    (U.mapLeft M).firstCore x₀ = M x₀ * U.firstCore x₀ := by rfl
@[simp, grind =] theorem mapLeft_tailCores (p : Fin d) (hp : p.1 ≠ 0) (x_p : X p) :
    (U.mapLeft M).tailCores p hp x_p = U.tailCores p hp x_p := by rfl
private lemma tailPrefixMat_mapLeft (k : ℕ) (hk : k ≤ d - 1) (ξ : (p : Fin d) → X p) :
    (U.mapLeft M).tailPrefixMat k hk ξ = U.tailPrefixMat k hk ξ := by
  induction k with
  | zero => rw [tailPrefixMat_zero, tailPrefixMat_zero]
  | succ k ih => rw [tailPrefixMat_succ, tailPrefixMat_succ, ih (Nat.le_of_succ_le hk),
      mapLeft_tailCores]
/-- Evaluating `U.mapLeft M` at `ξ` equals `(M (ξ 0)) *ᵥ U.eval ξ`. -/
theorem eval_mapLeft [NeZero (r (Fin.last d))] (ξ : (p : Fin d) → X p) :
    (U.mapLeft M).eval ξ = M (ξ ⟨0, NeZero.pos d⟩) *ᵥ U.eval ξ := by
  ext i; rw [eval_apply, mapLeft_firstCore, tailPrefixMat_mapLeft, Matrix.mul_assoc]
  simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [eval_apply, Matrix.mul_apply]
end MapLeft
end CoreOps

section BondProj
variable {d : ℕ} (r₁ r₂ : Fin (d + 1) → ℕ)
/-- Left-summand bond index projection for semi-discrete Block TT direct sums (`k > 0`). -/
def sdBondLeft (hr1d : r₁ (Fin.last d) = 1) (k : Fin (d + 1)) (_hk0 : k.1 ≠ 0)
    (x : Fin (sumRank r₁ r₂ k)) : Option (Fin (r₁ k)) :=
  if hd : k.1 = d then some ⟨0, by rw [show k = Fin.last d from Fin.ext hd, hr1d]; omega⟩
  else if hx : x.1 < r₁ k then some ⟨x.1, hx⟩ else none
theorem sdBondLeft_apply (hr1d : r₁ (Fin.last d) = 1) (k : Fin (d + 1)) (hk0 : k.1 ≠ 0)
    (x : Fin (sumRank r₁ r₂ k)) : sdBondLeft r₁ r₂ hr1d k hk0 x =
      if hd : k.1 = d then some ⟨0, by rw [show k = Fin.last d from Fin.ext hd, hr1d]; omega⟩
      else if hx : x.1 < r₁ k then some ⟨x.1, hx⟩ else none := by rfl
@[simp, grind =] theorem sdBondLeft_last (hr1d : r₁ (Fin.last d) = 1) {k : Fin (d + 1)}
    (hk0 : k.1 ≠ 0) (hkd : k.1 = d) (x : Fin (sumRank r₁ r₂ k)) : sdBondLeft r₁ r₂ hr1d k hk0 x =
      some ⟨0, by rw [show k = Fin.last d from Fin.ext hkd, hr1d]; omega⟩ := by
  simp [sdBondLeft_apply, hkd]
@[simp, grind =] theorem sdBondLeft_interior_lt (hr1d : r₁ (Fin.last d) = 1) {k : Fin (d + 1)}
    (hk0 : k.1 ≠ 0) (hkd : k.1 ≠ d) {x : Fin (sumRank r₁ r₂ k)} (hx : x.1 < r₁ k) :
    sdBondLeft r₁ r₂ hr1d k hk0 x = some ⟨x.1, hx⟩ := by simp [sdBondLeft_apply, hkd, hx]
@[simp, grind =] theorem sdBondLeft_interior_ge (hr1d : r₁ (Fin.last d) = 1) {k : Fin (d + 1)}
    (hk0 : k.1 ≠ 0) (hkd : k.1 ≠ d) {x : Fin (sumRank r₁ r₂ k)} (hx : r₁ k ≤ x.1) :
    sdBondLeft r₁ r₂ hr1d k hk0 x = none := by simp [sdBondLeft_apply, hkd, Nat.not_lt_of_ge hx]
/-- Right-summand bond index projection for semi-discrete Block TT direct sums (`k > 0`). -/
def sdBondRight (hr2d : r₂ (Fin.last d) = 1) (k : Fin (d + 1)) (hk0 : k.1 ≠ 0)
    (x : Fin (sumRank r₁ r₂ k)) : Option (Fin (r₂ k)) :=
  if hd : k.1 = d then some ⟨0, by rw [show k = Fin.last d from Fin.ext hd, hr2d]; omega⟩
  else if hx : x.1 < r₁ k then none
  else some ⟨x.1 - r₁ k, by have := sumRank_interior r₁ r₂ hk0 hd; have := x.2; omega⟩
theorem sdBondRight_apply (hr2d : r₂ (Fin.last d) = 1) (k : Fin (d + 1)) (hk0 : k.1 ≠ 0)
    (x : Fin (sumRank r₁ r₂ k)) : sdBondRight r₁ r₂ hr2d k hk0 x =
      if hd : k.1 = d then some ⟨0, by rw [show k = Fin.last d from Fin.ext hd, hr2d]; omega⟩
      else if hx : x.1 < r₁ k then none
      else some ⟨x.1 - r₁ k, by have := sumRank_interior r₁ r₂ hk0 hd; have := x.2; omega⟩ := by rfl
@[simp, grind =] theorem sdBondRight_last (hr2d : r₂ (Fin.last d) = 1) {k : Fin (d + 1)}
    (hk0 : k.1 ≠ 0) (hkd : k.1 = d) (x : Fin (sumRank r₁ r₂ k)) : sdBondRight r₁ r₂ hr2d k hk0 x =
      some ⟨0, by rw [show k = Fin.last d from Fin.ext hkd, hr2d]; omega⟩ := by
  simp [sdBondRight_apply, hkd]
@[simp, grind =] theorem sdBondRight_interior_lt (hr2d : r₂ (Fin.last d) = 1) {k : Fin (d + 1)}
    (hk0 : k.1 ≠ 0) (hkd : k.1 ≠ d) {x : Fin (sumRank r₁ r₂ k)} (hx : x.1 < r₁ k) :
    sdBondRight r₁ r₂ hr2d k hk0 x = none := by simp [sdBondRight_apply, hkd, hx]
@[simp, grind =] theorem sdBondRight_interior_ge (hr2d : r₂ (Fin.last d) = 1) {k : Fin (d + 1)}
    (hk0 : k.1 ≠ 0) (hkd : k.1 ≠ d) {x : Fin (sumRank r₁ r₂ k)} (hx : r₁ k ≤ x.1) :
    sdBondRight r₁ r₂ hr2d k hk0 x =
      some ⟨x.1 - r₁ k, by have := sumRank_interior r₁ r₂ hk0 hkd; have := x.2; omega⟩ := by
  simp [sdBondRight_apply, hkd, Nat.not_lt_of_ge hx]
end BondProj

section AddAndStack
variable {d m : ℕ} [NeZero d] {X : Fin d → Type*} {R : Type*}

section Add
variable {r₁ r₂ : Fin (d + 1) → ℕ} (U₁ : SemiDiscreteBlockTT d m X r₁ R)
  (U₂ : SemiDiscreteBlockTT d m X r₂ R) (hr1d : r₁ (Fin.last d) = 1) (hr2d : r₂ (Fin.last d) = 1)
/-- Direct sum of two semi-discrete Block TT decompositions (`sumRank r₁ r₂`). -/
def add [AddZeroClass R] : SemiDiscreteBlockTT d m X (sumRank r₁ r₂) R where
  firstCore x₀ := Matrix.of fun i β ↦
    (match sdBondLeft r₁ r₂ hr1d ⟨1, Nat.succ_lt_succ (NeZero.pos d)⟩ one_ne_zero β with
      | some β₁ => U₁.firstCore x₀ i β₁ | none => 0) +
    (match sdBondRight r₁ r₂ hr2d ⟨1, Nat.succ_lt_succ (NeZero.pos d)⟩ one_ne_zero β with
      | some β₂ => U₂.firstCore x₀ i β₂ | none => 0)
  tailCores p hp x_p := Matrix.of fun α β ↦
    (match sdBondLeft r₁ r₂ hr1d ⟨p.1, Nat.lt_succ_of_le p.2.le⟩ hp α,
        sdBondLeft r₁ r₂ hr1d ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩ (Nat.succ_ne_zero p.1) β with
      | some α₁, some β₁ => U₁.tailCores p hp x_p α₁ β₁ | _, _ => 0) +
    (match sdBondRight r₁ r₂ hr2d ⟨p.1, Nat.lt_succ_of_le p.2.le⟩ hp α,
        sdBondRight r₁ r₂ hr2d ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩ (Nat.succ_ne_zero p.1) β with
      | some α₂, some β₂ => U₂.tailCores p hp x_p α₂ β₂ | _, _ => 0)
theorem add_firstCore [AddZeroClass R] (x₀ : X ⟨0, NeZero.pos d⟩) (i : Fin m)
    (β : Fin (sumRank r₁ r₂ ⟨1, Nat.succ_lt_succ (NeZero.pos d)⟩)) :
    (U₁.add U₂ hr1d hr2d).firstCore x₀ i β =
      (match sdBondLeft r₁ r₂ hr1d ⟨1, Nat.succ_lt_succ (NeZero.pos d)⟩ one_ne_zero β with
        | some β₁ => U₁.firstCore x₀ i β₁ | none => 0) +
      (match sdBondRight r₁ r₂ hr2d ⟨1, Nat.succ_lt_succ (NeZero.pos d)⟩ one_ne_zero β with
        | some β₂ => U₂.firstCore x₀ i β₂ | none => 0) := by rfl
theorem add_tailCores [AddZeroClass R] (p : Fin d) (hp : p.1 ≠ 0) (x_p : X p)
    (α : Fin (sumRank r₁ r₂ ⟨p.1, Nat.lt_succ_of_le p.2.le⟩))
    (β : Fin (sumRank r₁ r₂ ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩)) :
    (U₁.add U₂ hr1d hr2d).tailCores p hp x_p α β =
      (match sdBondLeft r₁ r₂ hr1d ⟨p.1, Nat.lt_succ_of_le p.2.le⟩ hp α,
          sdBondLeft r₁ r₂ hr1d ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩ (Nat.succ_ne_zero p.1) β with
        | some α₁, some β₁ => U₁.tailCores p hp x_p α₁ β₁ | _, _ => 0) +
      (match sdBondRight r₁ r₂ hr2d ⟨p.1, Nat.lt_succ_of_le p.2.le⟩ hp α,
          sdBondRight r₁ r₂ hr2d ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩ (Nat.succ_ne_zero p.1) β with
        | some α₂, some β₂ => U₂.tailCores p hp x_p α₂ β₂ | _, _ => 0) := by rfl

/-- Evaluating `U₁.add U₂` yields `U₁.eval + U₂.eval` pointwise. -/
theorem eval_add [Semiring R] [NeZero (r₁ (Fin.last d))] [NeZero (r₂ (Fin.last d))] :
    (U₁.add U₂ hr1d hr2d).eval = U₁.eval + U₂.eval := by
  let U := U₁.add U₂ hr1d hr2d
  ext ξ i; rw [Pi.add_apply, Pi.add_apply]
  let x₀ := ξ ⟨0, NeZero.pos d⟩
  have hpref : ∀ (k : ℕ) (hk : k ≤ d - 1)
      (β : Fin (sumRank r₁ r₂ ⟨k + 1, by have := NeZero.pos d; omega⟩)),
      (U.firstCore x₀ * U.tailPrefixMat k hk ξ) i β =
        (match sdBondLeft r₁ r₂ hr1d ⟨k + 1, by have := NeZero.pos d; omega⟩
            (Nat.succ_ne_zero k) β with
          | some β₁ => (U₁.firstCore x₀ * U₁.tailPrefixMat k hk ξ) i β₁ | none => 0) +
        (match sdBondRight r₁ r₂ hr2d ⟨k + 1, by have := NeZero.pos d; omega⟩
            (Nat.succ_ne_zero k) β with
          | some β₂ => (U₂.firstCore x₀ * U₂.tailPrefixMat k hk ξ) i β₂ | none => 0) := by
    intro k; induction k with
    | zero =>
      intro hk β; rw [tailPrefixMat_zero, Matrix.mul_one, add_firstCore]
      congr 1 <;> [cases sdBondLeft r₁ r₂ hr1d _ _ β; cases sdBondRight r₁ r₂ hr2d _ _ β] <;>
        simp [Matrix.mul_one]
    | succ k ih =>
      intro hk β
      let p : Fin d := ⟨k + 1, by have := NeZero.pos d; omega⟩
      let km : Fin (d + 1) := ⟨p.1, Nat.lt_succ_of_le p.2.le⟩
      let km1 : Fin (d + 1) := ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩
      have hkd : km.1 ≠ d := by dsimp [km, p]; omega
      have hrsum : sumRank r₁ r₂ km = r₁ km + r₂ km :=
        sumRank_interior r₁ r₂ (k := km) (Nat.succ_ne_zero k) hkd
      have hLi (α₁ : Fin (r₁ km)) :
          sdBondLeft r₁ r₂ hr1d km (Nat.succ_ne_zero k)
              ((finCongr hrsum).symm (Fin.castAdd (r₂ km) α₁)) = some α₁ ∧
            sdBondRight r₁ r₂ hr2d km (Nat.succ_ne_zero k)
              ((finCongr hrsum).symm (Fin.castAdd (r₂ km) α₁)) = none := by
        have hlt : ((finCongr hrsum).symm (Fin.castAdd (r₂ km) α₁)).1 < r₁ km := by simp [α₁.2]
        exact ⟨by simpa using sdBondLeft_interior_lt r₁ r₂ hr1d (Nat.succ_ne_zero k) hkd hlt,
          sdBondRight_interior_lt r₁ r₂ hr2d (Nat.succ_ne_zero k) hkd hlt⟩
      have hRi (α₂ : Fin (r₂ km)) :
          sdBondLeft r₁ r₂ hr1d km (Nat.succ_ne_zero k)
              ((finCongr hrsum).symm (Fin.natAdd (r₁ km) α₂)) = none ∧
            sdBondRight r₁ r₂ hr2d km (Nat.succ_ne_zero k)
              ((finCongr hrsum).symm (Fin.natAdd (r₁ km) α₂)) = some α₂ := by
        have hge : r₁ km ≤ ((finCongr hrsum).symm (Fin.natAdd (r₁ km) α₂)).1 := by simp
        exact ⟨sdBondLeft_interior_ge r₁ r₂ hr1d (Nat.succ_ne_zero k) hkd hge,
          by simpa using sdBondRight_interior_ge r₁ r₂ hr2d (Nat.succ_ne_zero k) hkd hge⟩
      rw [tailPrefixMat_succ, ← Matrix.mul_assoc, Matrix.mul_apply,
        ← (finCongr hrsum).symm.sum_comp, Fin.sum_univ_add]
      congr 1
      · cases hL : sdBondLeft r₁ r₂ hr1d km1 (Nat.succ_ne_zero p.1) β with
        | none =>
          exact Finset.sum_eq_zero fun α₁ _ ↦ by
            rw [add_tailCores, (hLi α₁).1, (hLi α₁).2, hL, add_zero, mul_zero]
        | some β₁ =>
          dsimp only; rw [tailPrefixMat_succ, ← Matrix.mul_assoc, Matrix.mul_apply]
          exact Finset.sum_congr rfl fun α₁ _ ↦ by
            rw [ih (Nat.le_of_succ_le hk), add_tailCores, (hLi α₁).1, (hLi α₁).2, hL,
              add_zero, add_zero]
      · cases hR : sdBondRight r₁ r₂ hr2d km1 (Nat.succ_ne_zero p.1) β with
        | none =>
          exact Finset.sum_eq_zero fun α₂ _ ↦ by
            rw [add_tailCores, (hRi α₂).1, (hRi α₂).2, hR, zero_add, mul_zero]
        | some β₂ =>
          dsimp only; rw [tailPrefixMat_succ, ← Matrix.mul_assoc, Matrix.mul_apply]
          exact Finset.sum_congr rfl fun α₂ _ ↦ by
            rw [ih (Nat.le_of_succ_le hk), add_tailCores, (hRi α₂).1, (hRi α₂).2, hR,
              zero_add, zero_add]
  have hkd : (⟨d - 1 + 1, by have := NeZero.pos d; omega⟩ : Fin (d + 1)).1 = d := by
    dsimp; have := NeZero.pos d; omega
  rw [eval_apply, eval_apply, eval_apply, hpref (d - 1) le_rfl,
    sdBondLeft_last r₁ r₂ hr1d (Nat.succ_ne_zero _) hkd,
    sdBondRight_last r₁ r₂ hr2d (Nat.succ_ne_zero _) hkd]
end Add

/-- Vertical stacking of three matrices `M₁, M₂, M₃` sharing domain `Fin m`. -/
def stack3Mat {m₁ m₂ m₃ m : ℕ} (M₁ : Matrix (Fin m₁) (Fin m) R) (M₂ : Matrix (Fin m₂) (Fin m) R)
    (M₃ : Matrix (Fin m₃) (Fin m) R) : Matrix (Fin (m₁ + m₂ + m₃)) (Fin m) R :=
  Matrix.of fun i j ↦
    if h1 : i.1 < m₁ then M₁ ⟨i.1, h1⟩ j
    else if h2 : i.1 < m₁ + m₂ then M₂ ⟨i.1 - m₁, by omega⟩ j
    else M₃ ⟨i.1 - (m₁ + m₂), by omega⟩ j
theorem stack3Mat_apply {m₁ m₂ m₃ m : ℕ} (M₁ : Matrix (Fin m₁) (Fin m) R)
    (M₂ : Matrix (Fin m₂) (Fin m) R) (M₃ : Matrix (Fin m₃) (Fin m) R)
    (i : Fin (m₁ + m₂ + m₃)) (j : Fin m) : stack3Mat M₁ M₂ M₃ i j =
      if h1 : i.1 < m₁ then M₁ ⟨i.1, h1⟩ j
      else if h2 : i.1 < m₁ + m₂ then M₂ ⟨i.1 - m₁, by omega⟩ j
      else M₃ ⟨i.1 - (m₁ + m₂), by omega⟩ j := by rfl

section Stack3
variable [Semiring R] {r : Fin (d + 1) → ℕ} {m₁ m₂ m₃ : ℕ} (U : SemiDiscreteBlockTT d m X r R)
  (M₁ : X ⟨0, NeZero.pos d⟩ → Matrix (Fin m₁) (Fin m) R)
  (M₂ : X ⟨0, NeZero.pos d⟩ → Matrix (Fin m₂) (Fin m) R)
  (M₃ : X ⟨0, NeZero.pos d⟩ → Matrix (Fin m₃) (Fin m) R)
/-- Stacked semi-discrete Block TT `[M₁(ξ_0) u(ξ), M₂(ξ_0) u(ξ), M₃(ξ_0) u(ξ)]` sharing cores
`2..d` with the exact same TT ranks `r`. -/
def stack3 : SemiDiscreteBlockTT d (m₁ + m₂ + m₃) X r R :=
  U.mapLeft fun x₀ ↦ stack3Mat (M₁ x₀) (M₂ x₀) (M₃ x₀)
theorem stack3_def : U.stack3 M₁ M₂ M₃ = U.mapLeft fun x₀ ↦ stack3Mat (M₁ x₀) (M₂ x₀) (M₃ x₀) := by
  rfl
/-- First block of `(U.stack3 M₁ M₂ M₃).eval ξ` equals `(M₁ (ξ 0)) *ᵥ U.eval ξ`. -/
@[simp, grind =] theorem eval_stack3_left [NeZero (r (Fin.last d))]
    (ξ : (p : Fin d) → X p) (i : Fin m₁) :
    (U.stack3 M₁ M₂ M₃).eval ξ (Fin.castAdd m₃ (Fin.castAdd m₂ i)) =
      (M₁ (ξ ⟨0, NeZero.pos d⟩) *ᵥ U.eval ξ) i := by
  rw [stack3_def, eval_mapLeft, Matrix.mulVec, Matrix.mulVec]
  simp only [dotProduct, stack3Mat_apply, Fin.val_castAdd, i.2, ↓reduceDIte]
/-- Middle block of `(U.stack3 M₁ M₂ M₃).eval ξ` equals `(M₂ (ξ 0)) *ᵥ U.eval ξ`. -/
@[simp, grind =] theorem eval_stack3_mid [NeZero (r (Fin.last d))]
    (ξ : (p : Fin d) → X p) (i : Fin m₂) :
    (U.stack3 M₁ M₂ M₃).eval ξ (Fin.castAdd m₃ (Fin.natAdd m₁ i)) =
      (M₂ (ξ ⟨0, NeZero.pos d⟩) *ᵥ U.eval ξ) i := by
  rw [stack3_def, eval_mapLeft, Matrix.mulVec, Matrix.mulVec]
  have h1 : ¬ (m₁ + i.1 < m₁) := by omega
  have h2 : m₁ + i.1 < m₁ + m₂ := by omega
  simp only [dotProduct, stack3Mat_apply, Fin.val_castAdd, Fin.val_natAdd, h1, h2, ↓reduceDIte,
    Nat.add_sub_cancel_left]
/-- Third block of `(U.stack3 M₁ M₂ M₃).eval ξ` equals `(M₃ (ξ 0)) *ᵥ U.eval ξ`. -/
@[simp, grind =] theorem eval_stack3_right [NeZero (r (Fin.last d))]
    (ξ : (p : Fin d) → X p) (i : Fin m₃) :
    (U.stack3 M₁ M₂ M₃).eval ξ (Fin.natAdd (m₁ + m₂) i) =
      (M₃ (ξ ⟨0, NeZero.pos d⟩) *ᵥ U.eval ξ) i := by
  rw [stack3_def, eval_mapLeft, Matrix.mulVec, Matrix.mulVec]
  have h1 : ¬ (m₁ + m₂ + i.1 < m₁) := by omega
  have h2 : ¬ (m₁ + m₂ + i.1 < m₁ + m₂) := by omega
  simp only [dotProduct, stack3Mat_apply, Fin.val_natAdd, h1, h2, ↓reduceDIte,
    Nat.add_sub_cancel_left]
end Stack3

section Sample
variable {r : Fin (d + 1) → ℕ} {n : Fin d → ℕ} (U : SemiDiscreteBlockTT d m X r R)
  (pts : (p : Fin d) → Fin (n p) → X p)
/-- Sampling a `SemiDiscreteBlockTT` on a Cartesian grid `pts` produces a `BlockTT` at mode `0`. -/
def sampleToBlockTT : BlockTT d n r m ⟨0, NeZero.pos d⟩ R :=
  BlockTT.ofFirstCore (fun i j β ↦ U.firstCore (pts ⟨0, NeZero.pos d⟩ j) i β)
    (fun p hp α j β ↦ U.tailCores p hp (pts p j) α β)
theorem sampleToBlockTT_def : U.sampleToBlockTT pts =
    BlockTT.ofFirstCore (fun i j β ↦ U.firstCore (pts ⟨0, NeZero.pos d⟩ j) i β)
      (fun p hp α j β ↦ U.tailCores p hp (pts p j) α β) := by rfl
/-- Evaluating `U.sampleToBlockTT pts` recovers `U.eval (fun p ↦ pts p (idx p)) i`. -/
@[simp, grind =] theorem eval_sampleToBlockTT [Semiring R] [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (i : Fin m) (idx : (p : Fin d) → Fin (n p)) :
    (U.sampleToBlockTT pts).eval i idx = U.eval (fun p ↦ pts p (idx p)) i := by
  let B := U.sampleToBlockTT pts
  have h0 : 0 < r ⟨0, Nat.zero_lt_succ d⟩ := NeZero.pos (r 0)
  have hpref : ∀ (k : ℕ) (hk : k ≤ d - 1)
      (β : Fin (r ⟨k + 1, by have := NeZero.pos d; omega⟩)),
      (B.sliceAtSpatial i).prefixMat (k + 1) (by have := NeZero.pos d; omega) idx ⟨0, h0⟩ β =
        (U.firstCore (pts ⟨0, NeZero.pos d⟩ (idx ⟨0, NeZero.pos d⟩)) *
          U.tailPrefixMat k hk (fun p ↦ pts p (idx p))) i β := by
    intro k hk; induction k with
    | zero =>
      intro β; rw [TTDecomposition.prefixMat_succ, TTDecomposition.prefixMat_zero, Matrix.one_mul,
        tailPrefixMat_zero, Matrix.mul_one, TTDecomposition.slice_apply,
        B.sliceAtSpatial_cores_self]
      dsimp only [B]; rw [sampleToBlockTT_def, BlockTT.ofFirstCore_blockCore]; rfl
    | succ k ih =>
      intro β; rw [TTDecomposition.prefixMat_succ, Matrix.mul_apply, tailPrefixMat_succ,
        ← Matrix.mul_assoc, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      have hne : (⟨k + 1, by have := NeZero.pos d; omega⟩ : Fin d) ≠ ⟨0, NeZero.pos d⟩ :=
        fun h ↦ by have := congr_arg Fin.val h; dsimp at this; omega
      rw [ih (Nat.le_of_succ_le hk), TTDecomposition.slice_apply, B.sliceAtSpatial_cores_ne i hne]
      dsimp only [B]; rw [sampleToBlockTT_def, BlockTT.ofFirstCore_cores]
  rw [BlockTT.eval_apply, TTDecomposition.eval_def, eval_apply]; rcases d with _ | d'
  · exact absurd rfl (NeZero.ne 0)
  · exact hpref d' le_rfl ⟨0, NeZero.pos (r (Fin.last (d' + 1)))⟩
/-- Sampling any `SemiDiscreteBlockTT` with unit boundary ranks `r 0 = r d = 1` on a Cartesian
grid yields a tensor admitting TT bond ranks `r` at every spatial index. -/
theorem admitsTTWithRanks_sampleToBlockTT [Semiring R] [NeZero (r (Fin.last d))]
    (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1) (i : Fin m) :
    AdmitsTTWithRanks r (fun idx ↦ U.eval (fun p ↦ pts p (idx p)) i) := by
  have : NeZero (r 0) := ⟨by omega⟩
  have h := (U.sampleToBlockTT pts).admitsTTWithRanks_sliceAtSpatial hr0 hrd i
  rwa [show (U.sampleToBlockTT pts).eval i = fun idx ↦ U.eval (fun p ↦ pts p (idx p)) i from
    funext (U.eval_sampleToBlockTT pts i)] at h
end Sample
end AddAndStack
end SemiDiscreteBlockTT

/-! ### 3. Concrete `d = 2` non-vacuity witness -/

/-- Concrete `d = 2` non-vacuity witness for `SemiDiscreteBlockTT.add` and `stack3`. -/
theorem exists_semiDiscreteBlockTT_stack3_d2_witness :
    ∃ (U : SemiDiscreteBlockTT 2 2 (fun _ ↦ ℝ) (sumRank (fun _ ↦ 1) (fun _ ↦ 1)) ℝ)
      (M₁ M₂ M₃ : ℝ → Matrix (Fin 2) (Fin 2) ℝ),
      (∀ ξ : Fin 2 → ℝ, U.eval ξ = ![1 + ξ 0 * ξ 1, ξ 1]) ∧
      (∀ (ξ : Fin 2 → ℝ) (i : Fin 2),
        (U.stack3 M₁ M₂ M₃).eval ξ (Fin.castAdd 2 (Fin.castAdd 2 i)) = (M₁ (ξ 0) *ᵥ U.eval ξ) i ∧
        (U.stack3 M₁ M₂ M₃).eval ξ (Fin.castAdd 2 (Fin.natAdd 2 i)) = (M₂ (ξ 0) *ᵥ U.eval ξ) i ∧
        (U.stack3 M₁ M₂ M₃).eval ξ (Fin.natAdd (2 + 2) i) = (M₃ (ξ 0) *ᵥ U.eval ξ) i) := by
  let U₁ : SemiDiscreteBlockTT 2 2 (fun _ ↦ ℝ) (fun _ ↦ 1) ℝ :=
    SemiDiscreteBlockTT.ofRankOne (fun _ ↦ ![1, 0]) (fun _ _ ↦ 1)
  let U₂ : SemiDiscreteBlockTT 2 2 (fun _ ↦ ℝ) (fun _ ↦ 1) ℝ :=
    SemiDiscreteBlockTT.ofRankOne (fun x₀ ↦ ![x₀, 1]) (fun _ x₁ ↦ x₁)
  have herase : (Finset.univ.erase (⟨0, Nat.zero_lt_succ 1⟩ : Fin 2)) = {1} := by
    ext p; fin_cases p <;> simp
  refine ⟨U₁.add U₂ rfl rfl, fun x₀ ↦ Matrix.of fun i j ↦ if i = j then 2 + x₀ else 0,
    fun _ ↦ 1, fun _ ↦ Matrix.of fun i j ↦ if i ≠ j then 1 else 0, fun ξ ↦ ?_,
    fun ξ i ↦ ⟨by rw [SemiDiscreteBlockTT.eval_stack3_left]; rfl,
      by rw [SemiDiscreteBlockTT.eval_stack3_mid], by rw [SemiDiscreteBlockTT.eval_stack3_right]⟩⟩
  rw [U₁.eval_add U₂ rfl rfl, Pi.add_apply, SemiDiscreteBlockTT.eval_ofRankOne,
    SemiDiscreteBlockTT.eval_ofRankOne, herase, Finset.prod_singleton, Finset.prod_singleton]
  ext i; fin_cases i <;> simp; ring

end Papers.arxiv_2411_03989
