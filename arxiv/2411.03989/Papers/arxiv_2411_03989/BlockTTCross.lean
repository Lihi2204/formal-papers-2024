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

public import Papers.arxiv_2411_03989.BlockTensorTrain
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares

/-!
# Alternating TT-Cross, Block TT-Cross, and Block-Core SVD Rank Truncation

Formalization of alternating TT-Cross, Block TT-Cross, and 4-way block-core SVD rank truncation in
Section 3.2 of Harbir Antil, Sergey Dolgov, and Akwum Onwunta, *Tensor train solution to uncertain
optimization problems with shared sparsity penalty* (`arXiv:2411.03989`, `2025-09-17` staged
revision), proved under standard Lean axioms.

## Main declarations
- **TT-Cross & Block TT-Cross frames**: `ttCrossLeft`, `ttCrossRight`, `ttCrossFrame`,
  `ttCrossFrame_mulVec_core_eq_eval`, `isUnit_ttCrossFrame_of_cartesian`, `selectLeftSet`,
  `ttCrossExpandLeft_maxvolCoeff_mul`, `selectRightSet`, `ttCrossExpandRight_maxvolCoeff_mul`,
  `blockTTCrossFrame`, `blockTTCrossFrame_mulVec_eq_eval`,
  `existsUnique_blockTTCrossFrame_mulVec_of_cartesian`.
- **Block-core SVD truncation**: `reshapeBlockCoreLeft`, `truncateBlockCoreSVD`,
  `frobenius_norm_sub_truncateBlockCoreSVD_le_of_rank_le`, `BlockCoreSVDWithinTol`,
  `BlockSweepWithinTol`, `reshapeBlockCoreRight`, `truncateBlockCoreRightSVD`.

## Source correspondence
- `sparsity2.tex` (`arXiv:2411.03989`, `2025-09-17` staged revision)
  lines 680–764 (`\eqref{eq:ttinterp}`–`\eqref{eq:bttk}`): `ttCrossFrame`,
  `isUnit_ttCrossFrame_of_cartesian`, `ttCrossExpandLeft_maxvolCoeff_mul`, `blockTTCrossFrame`,
  `truncateBlockCoreSVD`, `truncateBlockCoreRightSVD`, `BlockSweepWithinTol`.

## Formalization Notes
None.
-/

public section
namespace Papers.arxiv_2411_03989
open TensorTrain
open scoped Matrix Kronecker

/-! ### 1. Scalar TT-Cross frame and core linearity -/

section TTCrossFrame
variable {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {R : Type*}

section FrameDefs
variable {ι : Type*} (T : TTDecomposition d n r R) (k : Fin d) (J : ι → (p : Fin d) → Fin (n p))
/-- Left TT-Cross interface matrix evaluating the `< k` prefix matrix product along `J`. -/
def ttCrossLeft [Semiring R] [NeZero (r 0)] : Matrix ι (Fin (r k.castSucc)) R :=
  Matrix.of fun t α ↦ T.prefixMat k.1 k.2.le (J t) ⟨0, NeZero.pos (r 0)⟩ α
theorem ttCrossLeft_def [Semiring R] [NeZero (r 0)] : ttCrossLeft T k J =
    Matrix.of fun t α ↦ T.prefixMat k.1 k.2.le (J t) ⟨0, NeZero.pos (r 0)⟩ α := by rfl
@[simp, grind =] theorem ttCrossLeft_apply [Semiring R] [NeZero (r 0)] (t : ι)
    (α : Fin (r k.castSucc)) :
    ttCrossLeft T k J t α = T.prefixMat k.1 k.2.le (J t) ⟨0, NeZero.pos (r 0)⟩ α := by rfl
/-- Right TT-Cross interface matrix evaluating the `> k` suffix matrix product along `J`. -/
def ttCrossRight [Semiring R] [NeZero (r (Fin.last d))] : Matrix ι (Fin (r k.succ)) R :=
  Matrix.of fun t β ↦ T.suffixMat (k.1 + 1) k.2 (J t) β ⟨0, NeZero.pos (r (Fin.last d))⟩
theorem ttCrossRight_def [Semiring R] [NeZero (r (Fin.last d))] : ttCrossRight T k J =
    Matrix.of fun t β ↦ T.suffixMat (k.1 + 1) k.2 (J t) β ⟨0, NeZero.pos (r (Fin.last d))⟩ := by
  rfl
@[simp, grind =] theorem ttCrossRight_apply [Semiring R] [NeZero (r (Fin.last d))] (t : ι)
    (β : Fin (r k.succ)) : ttCrossRight T k J t β =
      T.suffixMat (k.1 + 1) k.2 (J t) β ⟨0, NeZero.pos (r (Fin.last d))⟩ := by rfl
/-- Full TT-Cross linear interpolation frame coupling the `< k` prefix interface, Kronecker delta
at mode `k`, and `> k` suffix interface. -/
def ttCrossFrame [Semiring R] [NeZero (r 0)] [NeZero (r (Fin.last d))] :
    Matrix ι ((Fin (r k.castSucc) × Fin (n k)) × Fin (r k.succ)) R :=
  Matrix.of fun t x ↦
    ttCrossLeft T k J t x.1.1 * (if x.1.2 = J t k then 1 else 0) * ttCrossRight T k J t x.2
theorem ttCrossFrame_def [Semiring R] [NeZero (r 0)] [NeZero (r (Fin.last d))] :
    ttCrossFrame T k J = Matrix.of fun t x ↦
      ttCrossLeft T k J t x.1.1 * (if x.1.2 = J t k then 1 else 0) *
        ttCrossRight T k J t x.2 := by rfl
@[simp, grind =] theorem ttCrossFrame_apply [Semiring R] [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (t : ι) (x : (Fin (r k.castSucc) × Fin (n k)) × Fin (r k.succ)) : ttCrossFrame T k J t x =
      ttCrossLeft T k J t x.1.1 * (if x.1.2 = J t k then 1 else 0) *
        ttCrossRight T k J t x.2 := by rfl
end FrameDefs

/-- Vectorized `k`-th TT core indexed by `((α, j), β)` to match `ttCrossFrame`. -/
def ttCrossCoreVec (T : TTDecomposition d n r R) (k : Fin d) :
    ((Fin (r k.castSucc) × Fin (n k)) × Fin (r k.succ)) → R := fun x ↦ T.cores k x.1.1 x.1.2 x.2
theorem ttCrossCoreVec_def (T : TTDecomposition d n r R) (k : Fin d) :
    ttCrossCoreVec T k = fun x ↦ T.cores k x.1.1 x.1.2 x.2 := by rfl
@[simp, grind =] theorem ttCrossCoreVec_apply (T : TTDecomposition d n r R) (k : Fin d)
    (x : (Fin (r k.castSucc) × Fin (n k)) × Fin (r k.succ)) :
    ttCrossCoreVec T k x = T.cores k x.1.1 x.1.2 x.2 := by rfl
/-- **TT-Cross linear core equation**: multiplying `ttCrossFrame T k J` by the vectorized `k`-th
core evaluates `T` at every multi-index `J t`. -/
theorem ttCrossFrame_mulVec_core_eq_eval {ι : Type*} [CommSemiring R] [NeZero (r 0)]
    [NeZero (r (Fin.last d))] (T : TTDecomposition d n r R) (k : Fin d)
    (J : ι → (p : Fin d) → Fin (n p)) :
    ttCrossFrame T k J *ᵥ ttCrossCoreVec T k = fun t ↦ T.eval (J t) := by
  ext t
  simp only [Matrix.mulVec, dotProduct, ttCrossFrame_apply, ttCrossCoreVec_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_congr rfl fun α _ ↦ Finset.sum_comm]
  have hinner : ∀ α : Fin (r k.castSucc),
      (∑ β : Fin (r k.succ), ∑ j : Fin (n k),
        ttCrossLeft T k J t α * (if j = J t k then 1 else 0) * ttCrossRight T k J t β *
          T.cores k α j β) =
      ∑ β : Fin (r k.succ),
        ttCrossLeft T k J t α * T.cores k α (J t k) β * ttCrossRight T k J t β := by
    intro α; refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [Finset.sum_eq_single (J t k) (fun j _ hj ↦ by simp [hj])
      (fun h ↦ False.elim (h (Finset.mem_univ _)))]
    simp only [↓reduceIte, mul_one]; ring
  simp_rw [hinner]; rw [T.eval_eq_sum_prefix_slice_suffix k (J t)]; rfl
/-- Pointwise TT interpolation on `J` is equivalent to the linear system
`ttCrossFrame T k J *ᵥ ttCrossCoreVec T k = fun t ↦ F (J t)`. -/
theorem ttCross_interp_iff_mulVec_eq {ι : Type*} [CommSemiring R] [NeZero (r 0)]
    [NeZero (r (Fin.last d))] (T : TTDecomposition d n r R) (k : Fin d)
    (J : ι → (p : Fin d) → Fin (n p)) (F : ((p : Fin d) → Fin (n p)) → R) :
    (∀ t : ι, T.eval (J t) = F (J t)) ↔
      ttCrossFrame T k J *ᵥ ttCrossCoreVec T k = fun t ↦ F (J t) := by
  rw [ttCrossFrame_mulVec_core_eq_eval, funext_iff]
end TTCrossFrame

/-! ### 2. Cartesian index sets and Kronecker invertibility (`\eqref{eq:set-kron}`) -/

section TTCrossCartesian
variable {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {R : Type*}

section TupleMat
variable [Semiring R] (T : TTDecomposition d n r R)
/-- Prefix matrix chain evaluated directly on a `< m` prefix index tuple. -/
def prefixTupleMat : (m : ℕ) → (hm : m ≤ d) → ((q : {q : Fin d // q.1 < m}) → Fin (n q.1)) →
    Matrix (Fin (r ⟨0, Nat.zero_lt_succ d⟩)) (Fin (r ⟨m, Nat.lt_succ_of_le hm⟩)) R
  | 0, _, _ => 1
  | m + 1, hm, u =>
      prefixTupleMat m (Nat.le_of_succ_le hm) (fun q ↦ u ⟨q.1, Nat.lt_succ_of_lt q.2⟩) *
        T.slice ⟨m, hm⟩ (u ⟨⟨m, hm⟩, Nat.lt_succ_self m⟩)
/-- Suffix matrix chain evaluated directly on a `≥ m` suffix index tuple. -/
def suffixTupleMat (m : ℕ) (hm : m ≤ d) (v : (q : {q : Fin d // m ≤ q.1}) → Fin (n q.1)) :
    Matrix (Fin (r ⟨m, Nat.lt_succ_of_le hm⟩)) (Fin (r ⟨d, Nat.lt_succ_self d⟩)) R :=
  if hlt : m < d then
    T.slice ⟨m, hlt⟩ (v ⟨⟨m, hlt⟩, le_rfl⟩) *
      suffixTupleMat (m + 1) hlt (fun q ↦ v ⟨q.1, Nat.le_of_lt q.2⟩)
  else Matrix.of fun α β ↦ if α.1 = β.1 then 1 else 0
termination_by d - m
decreasing_by omega
@[simp, grind =] theorem prefixTupleMat_zero (h0 : 0 ≤ d)
    (u : (q : {q : Fin d // q.1 < 0}) → Fin (n q.1)) : prefixTupleMat T 0 h0 u = 1 := by rfl
@[simp, grind =] theorem prefixTupleMat_succ (m : ℕ) (hm : m + 1 ≤ d)
    (u : (q : {q : Fin d // q.1 < m + 1}) → Fin (n q.1)) : prefixTupleMat T (m + 1) hm u =
      prefixTupleMat T m (Nat.le_of_succ_le hm) (fun q ↦ u ⟨q.1, Nat.lt_succ_of_lt q.2⟩) *
        T.slice ⟨m, hm⟩ (u ⟨⟨m, hm⟩, Nat.lt_succ_self m⟩) := by rfl
@[simp, grind =] theorem suffixTupleMat_last (v : (q : {q : Fin d // d ≤ q.1}) → Fin (n q.1)) :
    suffixTupleMat T d le_rfl v = 1 := by
  rw [suffixTupleMat]; ext α β; simp [Matrix.one_apply, Fin.ext_iff]
theorem suffixTupleMat_of_lt (m : ℕ) (hm : m < d) (v : (q : {q : Fin d // m ≤ q.1}) → Fin (n q.1)) :
    suffixTupleMat T m hm.le v = T.slice ⟨m, hm⟩ (v ⟨⟨m, hm⟩, le_rfl⟩) *
      suffixTupleMat T (m + 1) hm (fun q ↦ v ⟨q.1, Nat.le_of_lt q.2⟩) := by
  rw [suffixTupleMat]; simp [hm]
private lemma prefixTupleMat_eq_prefixMat (m : ℕ) (hm : m ≤ d) (idx : (p : Fin d) → Fin (n p)) :
    prefixTupleMat T m hm (fun q ↦ idx q.1) = T.prefixMat m hm idx := by
  induction m with
  | zero => rw [prefixTupleMat_zero, TTDecomposition.prefixMat_zero]
  | succ m ih =>
    rw [prefixTupleMat_succ, TTDecomposition.prefixMat_succ, ih (Nat.le_of_succ_le hm)]
private lemma suffixTupleMat_eq_suffixMat (m : ℕ) (hm : m ≤ d) (idx : (p : Fin d) → Fin (n p)) :
    suffixTupleMat T m hm (fun q ↦ idx q.1) = T.suffixMat m hm idx := by
  refine suffix_induction
    (fun m hm ↦ suffixTupleMat T m hm (fun q ↦ idx q.1) = T.suffixMat m hm idx)
    (by rw [suffixTupleMat_last, TTDecomposition.suffixMat_last]) (fun m hlt ih ↦ ?_) m hm
  rw [suffixTupleMat_of_lt T m hlt, TTDecomposition.suffixMat_eq_slice_mul T m hlt, ih]
end TupleMat

/-- Splice a `< k` prefix tuple `u`, a mode-`k` index `j`, and a `> k` suffix tuple `v` into a
full multi-index `(p : Fin d) → Fin (n p)`. -/
def spliceTriple (k : Fin d) (u : (q : {q : Fin d // q.1 < k.1}) → Fin (n q.1))
    (j : Fin (n k)) (v : (q : {q : Fin d // k.1 + 1 ≤ q.1}) → Fin (n q.1)) (p : Fin d) :
    Fin (n p) :=
  if hlt : p.1 < k.1 then u ⟨p, hlt⟩
  else if hgt : k.1 + 1 ≤ p.1 then v ⟨p, hgt⟩
  else Fin.cast (congr_arg n (Fin.ext (by omega))) j
theorem spliceTriple_apply (k : Fin d) (u : (q : {q : Fin d // q.1 < k.1}) → Fin (n q.1))
    (j : Fin (n k)) (v : (q : {q : Fin d // k.1 + 1 ≤ q.1}) → Fin (n q.1)) (p : Fin d) :
    spliceTriple k u j v p =
      if hlt : p.1 < k.1 then u ⟨p, hlt⟩
      else if hgt : k.1 + 1 ≤ p.1 then v ⟨p, hgt⟩
      else Fin.cast (congr_arg n (Fin.ext (by omega))) j := by rfl
@[simp, grind =] theorem spliceTriple_self (k : Fin d)
    (u : (q : {q : Fin d // q.1 < k.1}) → Fin (n q.1)) (j : Fin (n k))
    (v : (q : {q : Fin d // k.1 + 1 ≤ q.1}) → Fin (n q.1)) :
    spliceTriple k u j v k = j := by simp [spliceTriple_apply]

section PrefixSuffixInterfaces
variable [Semiring R] (T : TTDecomposition d n r R) (m : Fin (d + 1))
/-- Left interface matrix constructed solely from prefix tuples `J_L`. -/
def ttCrossLeftPrefix {ι_L : Type*} [NeZero (r 0)]
    (J_L : ι_L → (q : {q : Fin d // q.1 < m.1}) → Fin (n q.1)) : Matrix ι_L (Fin (r m)) R :=
  Matrix.of fun t α ↦ prefixTupleMat T m.1 (Nat.lt_succ_iff.mp m.2) (J_L t)
    ⟨0, NeZero.pos (r 0)⟩ (Fin.cast (congr_arg r (Fin.ext rfl)) α)
theorem ttCrossLeftPrefix_def {ι_L : Type*} [NeZero (r 0)]
    (J_L : ι_L → (q : {q : Fin d // q.1 < m.1}) → Fin (n q.1)) :
    ttCrossLeftPrefix T m J_L = Matrix.of fun t α ↦
      prefixTupleMat T m.1 (Nat.lt_succ_iff.mp m.2) (J_L t)
        ⟨0, NeZero.pos (r 0)⟩ (Fin.cast (congr_arg r (Fin.ext rfl)) α) := by rfl
@[simp, grind =] theorem ttCrossLeftPrefix_apply {ι_L : Type*} [NeZero (r 0)]
    (J_L : ι_L → (q : {q : Fin d // q.1 < m.1}) → Fin (n q.1)) (t : ι_L) (α : Fin (r m)) :
    ttCrossLeftPrefix T m J_L t α = prefixTupleMat T m.1 (Nat.lt_succ_iff.mp m.2) (J_L t)
      ⟨0, NeZero.pos (r 0)⟩ (Fin.cast (congr_arg r (Fin.ext rfl)) α) := by rfl
/-- Right interface matrix (bond-by-tuple orientation) constructed solely from suffix tuples
`J_R`. -/
def ttCrossRightSuffix {ι_R : Type*} [NeZero (r (Fin.last d))]
    (J_R : ι_R → (q : {q : Fin d // m.1 ≤ q.1}) → Fin (n q.1)) : Matrix (Fin (r m)) ι_R R :=
  Matrix.of fun β t ↦ suffixTupleMat T m.1 (Nat.lt_succ_iff.mp m.2) (J_R t)
    (Fin.cast (congr_arg r (Fin.ext rfl)) β) ⟨0, NeZero.pos (r (Fin.last d))⟩
theorem ttCrossRightSuffix_def {ι_R : Type*} [NeZero (r (Fin.last d))]
    (J_R : ι_R → (q : {q : Fin d // m.1 ≤ q.1}) → Fin (n q.1)) :
    ttCrossRightSuffix T m J_R = Matrix.of fun β t ↦
      suffixTupleMat T m.1 (Nat.lt_succ_iff.mp m.2) (J_R t)
        (Fin.cast (congr_arg r (Fin.ext rfl)) β) ⟨0, NeZero.pos (r (Fin.last d))⟩ := by rfl
@[simp, grind =] theorem ttCrossRightSuffix_apply {ι_R : Type*} [NeZero (r (Fin.last d))]
    (J_R : ι_R → (q : {q : Fin d // m.1 ≤ q.1}) → Fin (n q.1)) (β : Fin (r m)) (t : ι_R) :
    ttCrossRightSuffix T m J_R β t = suffixTupleMat T m.1 (Nat.lt_succ_iff.mp m.2) (J_R t)
      (Fin.cast (congr_arg r (Fin.ext rfl)) β) ⟨0, NeZero.pos (r (Fin.last d))⟩ := by rfl
end PrefixSuffixInterfaces

/-- **Cartesian Kronecker factorization of the TT-Cross frame**: on a Cartesian cross set
`J_L × [n k] × J_R`, `ttCrossFrame` factors as `(F^{<k} ⊗ₖ 1) ⊗ₖ (F^{>k})ᵀ`. -/
theorem ttCrossFrame_cartesian_eq_kronecker {ι_L ι_R : Type*} [Semiring R] [NeZero (r 0)]
    [NeZero (r (Fin.last d))] (T : TTDecomposition d n r R) (k : Fin d)
    (J_L : ι_L → (q : {q : Fin d // q.1 < k.1}) → Fin (n q.1))
    (J_R : ι_R → (q : {q : Fin d // k.1 + 1 ≤ q.1}) → Fin (n q.1)) :
    ttCrossFrame T k (fun ((t_L, j_k), t_R) ↦ spliceTriple k (J_L t_L) j_k (J_R t_R)) =
      (ttCrossLeftPrefix T k.castSucc J_L ⊗ₖ (1 : Matrix (Fin (n k)) (Fin (n k)) R)) ⊗ₖ
        (ttCrossRightSuffix T k.succ J_R)ᵀ := by
  ext ⟨⟨t_L, j_k⟩, t_R⟩ ⟨⟨α, j'⟩, β⟩
  simp only [ttCrossFrame_apply, Matrix.kronecker_apply, Matrix.transpose_apply,
    ttCrossLeft_apply, ttCrossRight_apply, ttCrossLeftPrefix_apply, ttCrossRightSuffix_apply,
    spliceTriple_self, Matrix.one_apply]
  have hL : T.prefixMat k.1 k.2.le (spliceTriple k (J_L t_L) j_k (J_R t_R)) =
      prefixTupleMat T k.1 k.2.le (J_L t_L) := by
    rw [← prefixTupleMat_eq_prefixMat]; congr 1; funext q; simp [spliceTriple_apply, q.2]
  have hR : T.suffixMat (k.1 + 1) k.2 (spliceTriple k (J_L t_L) j_k (J_R t_R)) =
      suffixTupleMat T (k.1 + 1) k.2 (J_R t_R) := by
    rw [← suffixTupleMat_eq_suffixMat]; congr 1; funext q
    have hnot : ¬ (q.1.1 < k.1) := by have := q.2; omega
    simp [spliceTriple_apply, hnot, q.2]
  rw [hL, hR]; by_cases hj : j_k = j' <;> simp [hj, eq_comm]

private lemma isUnit_transpose {m R : Type*} [Fintype m] [DecidableEq m] [CommSemiring R]
    {A : Matrix m m R} (hA : IsUnit A) : IsUnit Aᵀ := by
  obtain ⟨u, rfl⟩ := hA
  exact ⟨⟨u.valᵀ, u.invᵀ, by rw [← Matrix.transpose_mul, Units.inv_val, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, Units.val_inv, Matrix.transpose_one]⟩, rfl⟩
private lemma isUnit_kronecker {m₁ m₂ R : Type*} [Fintype m₁] [Fintype m₂] [DecidableEq m₁]
    [DecidableEq m₂] [CommSemiring R] {A : Matrix m₁ m₁ R} {B : Matrix m₂ m₂ R}
    (hA : IsUnit A) (hB : IsUnit B) : IsUnit (A ⊗ₖ B) := by
  obtain ⟨uA, rfl⟩ := hA; obtain ⟨uB, rfl⟩ := hB
  exact ⟨⟨uA.val ⊗ₖ uB.val, uA.inv ⊗ₖ uB.inv,
    by rw [← Matrix.mul_kronecker_mul, Units.val_inv, Units.val_inv, Matrix.one_kronecker_one],
    by rw [← Matrix.mul_kronecker_mul, Units.inv_val, Units.inv_val, Matrix.one_kronecker_one]⟩,
    rfl⟩

section CartesianUnits
variable [CommSemiring R] [NeZero (r 0)] [NeZero (r (Fin.last d))] (T : TTDecomposition d n r R)
  (k : Fin d) (J_L : Fin (r k.castSucc) → (q : {q : Fin d // q.1 < k.1}) → Fin (n q.1))
  (J_R : Fin (r k.succ) → (q : {q : Fin d // k.1 + 1 ≤ q.1}) → Fin (n q.1))
/-- **Cartesian invertibility of the TT-Cross frame**: if the left and right interface matrices
are units, then `ttCrossFrame` is a unit. -/
theorem isUnit_ttCrossFrame_of_cartesian (hL : IsUnit (ttCrossLeftPrefix T k.castSucc J_L))
    (hR : IsUnit (ttCrossRightSuffix T k.succ J_R)) :
    IsUnit (ttCrossFrame T k (fun ((t_L, j_k), t_R) ↦ spliceTriple k (J_L t_L) j_k (J_R t_R))) := by
  rw [ttCrossFrame_cartesian_eq_kronecker]
  exact isUnit_kronecker (isUnit_kronecker hL isUnit_one) (isUnit_transpose hR)
/-- Unique solvability of the `k`-th TT-Cross core linear system on a Cartesian cross set whenever
the left and right interface matrices are invertible. -/
theorem existsUnique_ttCrossFrame_mulVec_of_cartesian
    (hL : IsUnit (ttCrossLeftPrefix T k.castSucc J_L))
    (hR : IsUnit (ttCrossRightSuffix T k.succ J_R))
    (rhs : ((Fin (r k.castSucc) × Fin (n k)) × Fin (r k.succ)) → R) :
    ∃! core : ((Fin (r k.castSucc) × Fin (n k)) × Fin (r k.succ)) → R,
      ttCrossFrame T k (fun ((t_L, j_k), t_R) ↦ spliceTriple k (J_L t_L) j_k (J_R t_R)) *ᵥ
        core = rhs := by
  obtain ⟨u, hu⟩ := isUnit_ttCrossFrame_of_cartesian T k J_L J_R hL hR; rw [← hu]
  refine ⟨u.inv *ᵥ rhs,
    by dsimp only; rw [Matrix.mulVec_mulVec, Units.val_inv, Matrix.one_mulVec], fun x hx ↦ ?_⟩
  have h1 := congr_arg (u.inv *ᵥ ·) hx
  rwa [Matrix.mulVec_mulVec, Units.inv_val, Matrix.one_mulVec] at h1
end CartesianUnits
end TTCrossCartesian

/-! ### 3. Nested updates and `maxvol` submatrices (`\eqref{eq:nest}`–`\eqref{eq:set-sel}`) -/

section TTCrossNested
variable {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {R : Type*}

/-- Append mode-`k` index `j` to a `< k` prefix tuple `u` to form a `< k + 1` prefix tuple. -/
def appendPrefixTuple (k : Fin d) (u : (q : {q : Fin d // q.1 < k.1}) → Fin (n q.1))
    (j : Fin (n k)) (q : {q : Fin d // q.1 < k.1 + 1}) : Fin (n q.1) :=
  if h : q.1.1 < k.1 then u ⟨q.1, h⟩
  else Fin.cast (congr_arg n (Fin.ext (Nat.le_antisymm (Nat.le_of_not_lt h)
    (Nat.lt_succ_iff.mp q.2)))) j
theorem appendPrefixTuple_apply (k : Fin d) (u : (q : {q : Fin d // q.1 < k.1}) → Fin (n q.1))
    (j : Fin (n k)) (q : {q : Fin d // q.1 < k.1 + 1}) : appendPrefixTuple k u j q =
      if h : q.1.1 < k.1 then u ⟨q.1, h⟩
      else Fin.cast (congr_arg n (Fin.ext (Nat.le_antisymm (Nat.le_of_not_lt h)
        (Nat.lt_succ_iff.mp q.2)))) j := by rfl
/-- Selected nested left index set obtained by indexing `J_L × [n k]` along `P`. -/
def selectLeftSet {ι_L ι'_L : Type*} (k : Fin d)
    (J_L : ι_L → (q : {q : Fin d // q.1 < k.1}) → Fin (n q.1)) (P : ι'_L → ι_L × Fin (n k)) :
    ι'_L → (q : {q : Fin d // q.1 < k.1 + 1}) → Fin (n q.1) :=
  fun p ↦ appendPrefixTuple k (J_L (P p).1) (P p).2
theorem selectLeftSet_def {ι_L ι'_L : Type*} (k : Fin d)
    (J_L : ι_L → (q : {q : Fin d // q.1 < k.1}) → Fin (n q.1)) (P : ι'_L → ι_L × Fin (n k)) :
    selectLeftSet k J_L P = fun p ↦ appendPrefixTuple k (J_L (P p).1) (P p).2 := by rfl
@[simp, grind =] theorem selectLeftSet_apply {ι_L ι'_L : Type*} (k : Fin d)
    (J_L : ι_L → (q : {q : Fin d // q.1 < k.1}) → Fin (n q.1)) (P : ι'_L → ι_L × Fin (n k))
    (p : ι'_L) (q : {q : Fin d // q.1 < k.1 + 1}) :
    selectLeftSet k J_L P p q = appendPrefixTuple k (J_L (P p).1) (P p).2 q := by rfl
/-- Expanded left interface matrix contracting `F_L` with the `k`-th core of `T`. -/
def ttCrossExpandLeft {ι_L : Type*} [Semiring R] (T : TTDecomposition d n r R) (k : Fin d)
    (F_L : Matrix ι_L (Fin (r k.castSucc)) R) : Matrix (ι_L × Fin (n k)) (Fin (r k.succ)) R :=
  Matrix.of fun p s_k ↦ ∑ t : Fin (r k.castSucc), F_L p.1 t * T.cores k t p.2 s_k
theorem ttCrossExpandLeft_def {ι_L : Type*} [Semiring R] (T : TTDecomposition d n r R) (k : Fin d)
    (F_L : Matrix ι_L (Fin (r k.castSucc)) R) : ttCrossExpandLeft T k F_L =
      Matrix.of fun p s_k ↦ ∑ t : Fin (r k.castSucc), F_L p.1 t * T.cores k t p.2 s_k := by rfl
@[simp, grind =] theorem ttCrossExpandLeft_apply {ι_L : Type*} [Semiring R]
    (T : TTDecomposition d n r R) (k : Fin d) (F_L : Matrix ι_L (Fin (r k.castSucc)) R)
    (p : ι_L × Fin (n k)) (s_k : Fin (r k.succ)) :
    ttCrossExpandLeft T k F_L p s_k = ∑ t : Fin (r k.castSucc), F_L p.1 t * T.cores k t p.2 s_k :=
  by rfl
/-- **Nested left interface identity**: extracting rows `P` of `ttCrossExpandLeft` yields the next
left interface matrix `ttCrossLeftPrefix T k.succ (selectLeftSet k J_L P)`. -/
theorem ttCrossExpandLeft_submatrix_eq {ι_L ι'_L : Type*} [Semiring R] [NeZero (r 0)]
    (T : TTDecomposition d n r R) (k : Fin d)
    (J_L : ι_L → (q : {q : Fin d // q.1 < k.1}) → Fin (n q.1)) (P : ι'_L → ι_L × Fin (n k)) :
    (ttCrossExpandLeft T k (ttCrossLeftPrefix T k.castSucc J_L)).submatrix P id =
      ttCrossLeftPrefix T k.succ (selectLeftSet k J_L P) := by
  ext p s_k
  simp only [Matrix.submatrix_apply, id_eq, ttCrossExpandLeft_apply, ttCrossLeftPrefix_apply,
    Fin.val_succ, prefixTupleMat_succ, Matrix.mul_apply, TTDecomposition.slice_apply]
  have h1 : (fun q : {q : Fin d // q.1 < k.1} ↦
      selectLeftSet k J_L P p ⟨q.1, Nat.lt_succ_of_lt q.2⟩) = J_L (P p).1 :=
    funext fun q ↦ by simp [selectLeftSet_apply, appendPrefixTuple_apply, q.2]
  rw [h1]; refine Finset.sum_congr rfl fun t _ ↦ ?_
  have h2 : selectLeftSet k J_L P p ⟨⟨k.1, Nat.lt_succ_iff.mp k.succ.2⟩, Nat.lt_succ_self k.1⟩ =
      (P p).2 := by simp [selectLeftSet_apply, appendPrefixTuple_apply]
  rw [h2]; rfl
/-- Maximum-volume (`maxvol`) reconstruction identity on the expanded left interface matrix. -/
theorem ttCrossExpandLeft_maxvolCoeff_mul {ι_L : Type*} [CommRing R] [NeZero (r 0)]
    (T : TTDecomposition d n r R) (k : Fin d)
    (J_L : ι_L → (q : {q : Fin d // q.1 < k.1}) → Fin (n q.1))
    (P : Fin (r k.succ) → ι_L × Fin (n k))
    (hdet : IsUnit (ttCrossLeftPrefix T k.succ (selectLeftSet k J_L P)).det) :
    Matrix.maxvolCoeff (ttCrossExpandLeft T k (ttCrossLeftPrefix T k.castSucc J_L)) P *
        ttCrossLeftPrefix T k.succ (selectLeftSet k J_L P) =
      ttCrossExpandLeft T k (ttCrossLeftPrefix T k.castSucc J_L) := by
  rw [← ttCrossExpandLeft_submatrix_eq T k J_L P] at hdet ⊢
  exact Matrix.maxvolCoeff_mul_submatrix _ P hdet

/-- Prepend mode-`k` index `j` to a `> k` suffix tuple `v` to form a `≥ k` suffix tuple. -/
def prependSuffixTuple (k : Fin d) (j : Fin (n k))
    (v : (q : {q : Fin d // k.1 + 1 ≤ q.1}) → Fin (n q.1))
    (q : {q : Fin d // k.1 ≤ q.1}) : Fin (n q.1) :=
  if h : k.1 + 1 ≤ q.1.1 then v ⟨q.1, h⟩
  else Fin.cast (congr_arg n (Fin.ext (Nat.le_antisymm q.2
    (Nat.lt_succ_iff.mp (Nat.lt_of_not_le h))))) j
theorem prependSuffixTuple_apply (k : Fin d) (j : Fin (n k))
    (v : (q : {q : Fin d // k.1 + 1 ≤ q.1}) → Fin (n q.1)) (q : {q : Fin d // k.1 ≤ q.1}) :
    prependSuffixTuple k j v q =
      if h : k.1 + 1 ≤ q.1.1 then v ⟨q.1, h⟩
      else Fin.cast (congr_arg n (Fin.ext (Nat.le_antisymm q.2
        (Nat.lt_succ_iff.mp (Nat.lt_of_not_le h))))) j := by rfl
/-- Selected nested right index set obtained by indexing `[n k] × J_R` along `P`. -/
def selectRightSet {ι_R ι'_R : Type*} (k : Fin d)
    (J_R : ι_R → (q : {q : Fin d // k.1 + 1 ≤ q.1}) → Fin (n q.1)) (P : ι'_R → Fin (n k) × ι_R) :
    ι'_R → (q : {q : Fin d // k.1 ≤ q.1}) → Fin (n q.1) :=
  fun p ↦ prependSuffixTuple k (P p).1 (J_R (P p).2)
theorem selectRightSet_def {ι_R ι'_R : Type*} (k : Fin d)
    (J_R : ι_R → (q : {q : Fin d // k.1 + 1 ≤ q.1}) → Fin (n q.1)) (P : ι'_R → Fin (n k) × ι_R) :
    selectRightSet k J_R P = fun p ↦ prependSuffixTuple k (P p).1 (J_R (P p).2) := by rfl
@[simp, grind =] theorem selectRightSet_apply {ι_R ι'_R : Type*} (k : Fin d)
    (J_R : ι_R → (q : {q : Fin d // k.1 + 1 ≤ q.1}) → Fin (n q.1)) (P : ι'_R → Fin (n k) × ι_R)
    (p : ι'_R) (q : {q : Fin d // k.1 ≤ q.1}) :
    selectRightSet k J_R P p q = prependSuffixTuple k (P p).1 (J_R (P p).2) q := by rfl
/-- Expanded right interface matrix contracting the `k`-th core of `T` with `F_R`. -/
def ttCrossExpandRight {ι_R : Type*} [Semiring R] (T : TTDecomposition d n r R) (k : Fin d)
    (F_R : Matrix (Fin (r k.succ)) ι_R R) : Matrix (Fin (n k) × ι_R) (Fin (r k.castSucc)) R :=
  Matrix.of fun p s_prev ↦ ∑ t : Fin (r k.succ), T.cores k s_prev p.1 t * F_R t p.2
theorem ttCrossExpandRight_def {ι_R : Type*} [Semiring R] (T : TTDecomposition d n r R) (k : Fin d)
    (F_R : Matrix (Fin (r k.succ)) ι_R R) : ttCrossExpandRight T k F_R =
      Matrix.of fun p s_prev ↦ ∑ t : Fin (r k.succ), T.cores k s_prev p.1 t * F_R t p.2 := by rfl
@[simp, grind =] theorem ttCrossExpandRight_apply {ι_R : Type*} [Semiring R]
    (T : TTDecomposition d n r R) (k : Fin d) (F_R : Matrix (Fin (r k.succ)) ι_R R)
    (p : Fin (n k) × ι_R) (s_prev : Fin (r k.castSucc)) :
    ttCrossExpandRight T k F_R p s_prev =
      ∑ t : Fin (r k.succ), T.cores k s_prev p.1 t * F_R t p.2 := by rfl
/-- **Nested right interface identity**: transposing rows `P` of `ttCrossExpandRight` yields the
previous right interface matrix `ttCrossRightSuffix T k.castSucc (selectRightSet k J_R P)`. -/
theorem transpose_ttCrossExpandRight_submatrix_eq {ι_R ι'_R : Type*} [Semiring R]
    [NeZero (r (Fin.last d))] (T : TTDecomposition d n r R) (k : Fin d)
    (J_R : ι_R → (q : {q : Fin d // k.1 + 1 ≤ q.1}) → Fin (n q.1)) (P : ι'_R → Fin (n k) × ι_R) :
    ((ttCrossExpandRight T k (ttCrossRightSuffix T k.succ J_R)).submatrix P id)ᵀ =
      ttCrossRightSuffix T k.castSucc (selectRightSet k J_R P) := by
  ext s_prev p
  simp only [Matrix.transpose_apply, Matrix.submatrix_apply, id_eq, ttCrossExpandRight_apply,
    ttCrossRightSuffix_apply, Fin.val_castSucc, suffixTupleMat_of_lt T k.1 k.2,
    Matrix.mul_apply, TTDecomposition.slice_apply]
  have h2 : (fun q : {q : Fin d // k.1 + 1 ≤ q.1} ↦
      selectRightSet k J_R P p ⟨q.1, Nat.le_of_lt q.2⟩) = J_R (P p).2 :=
    funext fun q ↦ by simp [selectRightSet_apply, prependSuffixTuple_apply, q.2]
  rw [h2]; refine Finset.sum_congr rfl fun t _ ↦ ?_
  have h1 : selectRightSet k J_R P p ⟨⟨k.1, k.2⟩, le_rfl⟩ = (P p).1 := by
    simp [selectRightSet_apply, prependSuffixTuple_apply]
  rw [h1]; rfl
/-- Maximum-volume (`maxvol`) reconstruction identity on the expanded right interface matrix. -/
theorem ttCrossExpandRight_maxvolCoeff_mul {ι_R : Type*} [CommRing R] [NeZero (r (Fin.last d))]
    (T : TTDecomposition d n r R) (k : Fin d)
    (J_R : ι_R → (q : {q : Fin d // k.1 + 1 ≤ q.1}) → Fin (n q.1))
    (P : Fin (r k.castSucc) → Fin (n k) × ι_R)
    (hdet : IsUnit (ttCrossRightSuffix T k.castSucc (selectRightSet k J_R P)).det) :
    Matrix.maxvolCoeff (ttCrossExpandRight T k (ttCrossRightSuffix T k.succ J_R)) P *
        (ttCrossRightSuffix T k.castSucc (selectRightSet k J_R P))ᵀ =
      ttCrossExpandRight T k (ttCrossRightSuffix T k.succ J_R) := by
  rw [← transpose_ttCrossExpandRight_submatrix_eq T k J_R P] at hdet ⊢
  rw [Matrix.det_transpose] at hdet; rw [Matrix.transpose_transpose]
  exact Matrix.maxvolCoeff_mul_submatrix _ P hdet
end TTCrossNested

/-! ### 4. Block TT-Cross shared frame and multi-spatial recovery (`\eqref{eq:bttk}`, line 751) -/

section BlockTTCross
variable {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {n_x : ℕ} {k : Fin d} {R : Type*}
  (B : BlockTT d n r n_x k R)
/-- Shared TT-Cross interpolation frame for a `BlockTT`, built from `B.skeletonTT` and therefore
independent of the spatial index `i : Fin n_x`. -/
def blockTTCrossFrame {ι : Type*} [Semiring R] [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (J : ι → (p : Fin d) → Fin (n p)) :
    Matrix ι ((Fin (r k.castSucc) × Fin (n k)) × Fin (r k.succ)) R :=
  ttCrossFrame B.skeletonTT k J
theorem blockTTCrossFrame_def {ι : Type*} [Semiring R] [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (J : ι → (p : Fin d) → Fin (n p)) : blockTTCrossFrame B J = ttCrossFrame B.skeletonTT k J := by
  rfl
@[simp, grind =] theorem blockTTCrossFrame_apply {ι : Type*} [Semiring R] [NeZero (r 0)]
    [NeZero (r (Fin.last d))] (J : ι → (p : Fin d) → Fin (n p)) (t : ι)
    (x : (Fin (r k.castSucc) × Fin (n k)) × Fin (r k.succ)) :
    blockTTCrossFrame B J t x = ttCrossFrame B.skeletonTT k J t x := by rfl
/-- Vectorized slice of the 4-way block core `B.blockCore` at spatial index `i : Fin n_x`. -/
def blockTTCrossCoreVec (i : Fin n_x) :
    ((Fin (r k.castSucc) × Fin (n k)) × Fin (r k.succ)) → R := fun x ↦ B.blockCore x.1.1 i x.1.2 x.2
theorem blockTTCrossCoreVec_def (i : Fin n_x) :
    blockTTCrossCoreVec B i = fun x ↦ B.blockCore x.1.1 i x.1.2 x.2 := by rfl
@[simp, grind =] theorem blockTTCrossCoreVec_apply (i : Fin n_x)
    (x : (Fin (r k.castSucc) × Fin (n k)) × Fin (r k.succ)) :
    blockTTCrossCoreVec B i x = B.blockCore x.1.1 i x.1.2 x.2 := by rfl
/-- Because all cores `p ≠ k` are shared across `i : Fin n_x`, `blockTTCrossFrame B J` coincides
with the scalar `ttCrossFrame` of every spatial slice `B.sliceAtSpatial i`. -/
theorem blockTTCrossFrame_eq_ttCrossFrame_sliceAtSpatial {ι : Type*} [Semiring R] [NeZero (r 0)]
    [NeZero (r (Fin.last d))] (J : ι → (p : Fin d) → Fin (n p)) (i : Fin n_x) :
    blockTTCrossFrame B J = ttCrossFrame (B.sliceAtSpatial i) k J := by
  ext t x
  simp only [blockTTCrossFrame_apply, ttCrossFrame_apply, ttCrossLeft_apply, ttCrossRight_apply,
    B.prefixMat_sliceAtSpatial_eq i k.1 le_rfl (J t),
    B.suffixMat_sliceAtSpatial_eq i (k.1 + 1) le_rfl k.2 (J t)]
/-- **Block TT-Cross linearity**: the single shared frame `blockTTCrossFrame B J` maps each
spatial slice `blockTTCrossCoreVec B i` to `(fun t ↦ B.eval i (J t))`. -/
theorem blockTTCrossFrame_mulVec_eq_eval {ι : Type*} [CommSemiring R] [NeZero (r 0)]
    [NeZero (r (Fin.last d))] (J : ι → (p : Fin d) → Fin (n p)) (i : Fin n_x) :
    blockTTCrossFrame B J *ᵥ blockTTCrossCoreVec B i = fun t ↦ B.eval i (J t) := by
  have hvec : blockTTCrossCoreVec B i = ttCrossCoreVec (B.sliceAtSpatial i) k := by
    ext x; simp [blockTTCrossCoreVec_apply, ttCrossCoreVec_apply]
  rw [blockTTCrossFrame_eq_ttCrossFrame_sliceAtSpatial B J i, hvec,
    ttCrossFrame_mulVec_core_eq_eval]
  ext t; rw [BlockTT.eval_apply]
/-- Cartesian invertibility of the shared Block TT-Cross frame. -/
theorem isUnit_blockTTCrossFrame_of_cartesian [CommSemiring R] [NeZero (r 0)]
    [NeZero (r (Fin.last d))]
    (J_L : Fin (r k.castSucc) → (q : {q : Fin d // q.1 < k.1}) → Fin (n q.1))
    (J_R : Fin (r k.succ) → (q : {q : Fin d // k.1 + 1 ≤ q.1}) → Fin (n q.1))
    (hL : IsUnit (ttCrossLeftPrefix B.skeletonTT k.castSucc J_L))
    (hR : IsUnit (ttCrossRightSuffix B.skeletonTT k.succ J_R)) :
    IsUnit (blockTTCrossFrame B
      (fun ((t_L, j_k), t_R) ↦ spliceTriple k (J_L t_L) j_k (J_R t_R))) :=
  isUnit_ttCrossFrame_of_cartesian B.skeletonTT k J_L J_R hL hR
/-- **Unique simultaneous recovery of the 4-way block core**: when the shared left and right
interfaces are invertible, solving the Block TT-Cross linear equations across all `i : Fin n_x`
uniquely determines every entry of the 4-way block core `U_hat`. -/
theorem existsUnique_blockTTCrossFrame_mulVec_of_cartesian [CommSemiring R] [NeZero (r 0)]
    [NeZero (r (Fin.last d))]
    (J_L : Fin (r k.castSucc) → (q : {q : Fin d // q.1 < k.1}) → Fin (n q.1))
    (J_R : Fin (r k.succ) → (q : {q : Fin d // k.1 + 1 ≤ q.1}) → Fin (n q.1))
    (hL : IsUnit (ttCrossLeftPrefix B.skeletonTT k.castSucc J_L))
    (hR : IsUnit (ttCrossRightSuffix B.skeletonTT k.succ J_R))
    (rhs : Fin n_x → ((Fin (r k.castSucc) × Fin (n k)) × Fin (r k.succ)) → R) :
    ∃! U_hat : Fin (r k.castSucc) → Fin n_x → Fin (n k) → Fin (r k.succ) → R,
      ∀ i : Fin n_x,
        blockTTCrossFrame B
            (fun ((t_L, j_k), t_R) ↦ spliceTriple k (J_L t_L) j_k (J_R t_R)) *ᵥ
          (fun x ↦ U_hat x.1.1 i x.1.2 x.2) = rhs i := by
  obtain ⟨u, hu⟩ := isUnit_blockTTCrossFrame_of_cartesian B J_L J_R hL hR
  rw [← hu]
  refine ⟨fun α i j β ↦ (u.inv *ᵥ rhs i) ((α, j), β), fun i ↦ ?_, fun U_hat' hU ↦ ?_⟩
  · change u.val *ᵥ (u.inv *ᵥ rhs i) = rhs i
    rw [Matrix.mulVec_mulVec, Units.val_inv, Matrix.one_mulVec]
  · funext α i j β; have hi := congr_arg (u.inv *ᵥ ·) (hU i)
    rw [Matrix.mulVec_mulVec, Units.inv_val, Matrix.one_mulVec] at hi
    exact congr_fun hi ((α, j), β)
end BlockTTCross

/-! ### 5. 4-way block-core reshaping and truncated SVD rank reduction (lines 754–763) -/

section BlockCoreSVD
open scoped Matrix.Norms.Frobenius
variable {r_prev n_x n_k r_next : ℕ}
/-- Reshape a 4-way block core `U_hat : Fin r_prev → Fin n_x → Fin n_k → Fin r_next → R` into an
`(r_prev × n_k) × (r_next × n_x)` matrix via `(α, i, j, β) ↦ ((α, j), (β, i))`. -/
def reshapeBlockCoreLeft {R : Type*} (U_hat : Fin r_prev → Fin n_x → Fin n_k → Fin r_next → R) :
    Matrix (Fin r_prev × Fin n_k) (Fin r_next × Fin n_x) R :=
  Matrix.of fun p q ↦ U_hat p.1 q.2 p.2 q.1
theorem reshapeBlockCoreLeft_def {R : Type*}
    (U_hat : Fin r_prev → Fin n_x → Fin n_k → Fin r_next → R) :
    reshapeBlockCoreLeft U_hat = Matrix.of fun p q ↦ U_hat p.1 q.2 p.2 q.1 := by rfl
@[simp, grind =] theorem reshapeBlockCoreLeft_apply {R : Type*}
    (U_hat : Fin r_prev → Fin n_x → Fin n_k → Fin r_next → R)
    (p : Fin r_prev × Fin n_k) (q : Fin r_next × Fin n_x) :
    reshapeBlockCoreLeft U_hat p q = U_hat p.1 q.2 p.2 q.1 := by rfl
/-- Bijection between 4-way block cores `Fin r_prev → Fin n_x → Fin n_k → Fin r_next → ℝ` and
matrices `Matrix (Fin r_prev × Fin n_k) (Fin r_next × Fin n_x) ℝ`. -/
def reshapeBlockCoreLeftEquiv (r_prev n_x n_k r_next : ℕ) :
    (Fin r_prev → Fin n_x → Fin n_k → Fin r_next → ℝ) ≃
      Matrix (Fin r_prev × Fin n_k) (Fin r_next × Fin n_x) ℝ where
  toFun := reshapeBlockCoreLeft
  invFun M α i j β := M (α, j) (β, i)
  left_inv _ := rfl
  right_inv M := by ext; rfl
@[simp, grind =] theorem reshapeBlockCoreLeftEquiv_apply
    (U_hat : Fin r_prev → Fin n_x → Fin n_k → Fin r_next → ℝ) :
    reshapeBlockCoreLeftEquiv r_prev n_x n_k r_next U_hat = reshapeBlockCoreLeft U_hat := by rfl
@[simp, grind =] theorem reshapeBlockCoreLeftEquiv_symm_apply
    (M : Matrix (Fin r_prev × Fin n_k) (Fin r_next × Fin n_x) ℝ)
    (α : Fin r_prev) (i : Fin n_x) (j : Fin n_k) (β : Fin r_next) :
    (reshapeBlockCoreLeftEquiv r_prev n_x n_k r_next).symm M α i j β = M (α, j) (β, i) := by rfl
/-- Bijection reshaping a left singular factor `Matrix (Fin r_prev × Fin n_k) (Fin r_tilde) R`
back into a three-way TT core `Fin r_prev → Fin n_k → Fin r_tilde → R` for forward sweeps. -/
def reshapeLeftFactorToCoreEquiv (r_prev n_k r_tilde : ℕ) (R : Type*) :
    Matrix (Fin r_prev × Fin n_k) (Fin r_tilde) R ≃ (Fin r_prev → Fin n_k → Fin r_tilde → R) where
  toFun U α j γ := U (α, j) γ
  invFun C := Matrix.of fun p γ ↦ C p.1 p.2 γ
  left_inv U := by ext; rfl
  right_inv _ := rfl
@[simp, grind =] theorem reshapeLeftFactorToCoreEquiv_apply {r_tilde : ℕ} {R : Type*}
    (U : Matrix (Fin r_prev × Fin n_k) (Fin r_tilde) R)
    (α : Fin r_prev) (j : Fin n_k) (γ : Fin r_tilde) :
    reshapeLeftFactorToCoreEquiv r_prev n_k r_tilde R U α j γ = U (α, j) γ := by rfl

section Truncation
variable (U_hat : Fin r_prev → Fin n_x → Fin n_k → Fin r_next → ℝ)
/-- Rank-`r_tilde` truncated SVD of the reshaped 4-way block core `reshapeBlockCoreLeft U_hat`. -/
noncomputable def truncateBlockCoreSVD (r_tilde : ℕ) :
    Matrix (Fin r_prev × Fin n_k) (Fin r_next × Fin n_x) ℝ :=
  (reshapeBlockCoreLeft U_hat).truncatedSVD r_tilde
theorem truncateBlockCoreSVD_def (r_tilde : ℕ) :
    truncateBlockCoreSVD U_hat r_tilde = (reshapeBlockCoreLeft U_hat).truncatedSVD r_tilde := by rfl
@[simp, grind =] theorem truncateBlockCoreSVD_zero : truncateBlockCoreSVD U_hat 0 = 0 := by
  rw [truncateBlockCoreSVD_def, Matrix.truncatedSVD_zero]
/-- The truncated SVD of the reshaped block core has matrix rank at most `r_tilde`. -/
theorem rank_truncateBlockCoreSVD_le (r_tilde : ℕ) :
    (truncateBlockCoreSVD U_hat r_tilde).rank ≤ r_tilde := by
  rw [truncateBlockCoreSVD_def]; exact (reshapeBlockCoreLeft U_hat).rank_truncatedSVD_le r_tilde
/-- Simultaneously, the rank of `truncateBlockCoreSVD U_hat r_tilde` is bounded by
`min r_tilde (min (r_prev * n_k) (r_next * n_x))`. -/
theorem rank_truncateBlockCoreSVD_le_min (r_tilde : ℕ) :
    (truncateBlockCoreSVD U_hat r_tilde).rank ≤
      min r_tilde (min (r_prev * n_k) (r_next * n_x)) := by
  refine le_min (rank_truncateBlockCoreSVD_le U_hat r_tilde) (le_min ?_ ?_)
  · simpa [Fintype.card_prod, Fintype.card_fin] using
      Matrix.rank_le_card_height (truncateBlockCoreSVD U_hat r_tilde)
  · simpa [Fintype.card_prod, Fintype.card_fin] using
      Matrix.rank_le_card_width (truncateBlockCoreSVD U_hat r_tilde)
/-- Exact squared Frobenius truncation error of `truncateBlockCoreSVD` as the tail sum of squared
singular values from index `r_tilde` onward. -/
theorem frobenius_norm_sub_truncateBlockCoreSVD_sq (r_tilde : ℕ) :
    ‖reshapeBlockCoreLeft U_hat - truncateBlockCoreSVD U_hat r_tilde‖ ^ 2 =
      ∑ j ∈ Finset.univ.filter
          (fun j : Fin (min (Fintype.card (Fin r_next × Fin n_x))
            (Fintype.card (Fin r_prev × Fin n_k))) ↦ r_tilde ≤ (j : ℕ)),
        ((Matrix.toEuclideanLin (reshapeBlockCoreLeft U_hat)).singularValues j) ^ 2 := by
  rw [truncateBlockCoreSVD_def]
  exact (reshapeBlockCoreLeft U_hat).frobenius_norm_sub_truncatedSVD_sq r_tilde
/-- **Eckart–Young Frobenius optimality for block-core truncation**: `truncateBlockCoreSVD`
minimizes the Frobenius approximation error among all matrices `B` of rank at most `r_tilde`. -/
theorem frobenius_norm_sub_truncateBlockCoreSVD_le_of_rank_le {r_tilde : ℕ}
    {B : Matrix (Fin r_prev × Fin n_k) (Fin r_next × Fin n_x) ℝ} (hB : B.rank ≤ r_tilde) :
    ‖reshapeBlockCoreLeft U_hat - truncateBlockCoreSVD U_hat r_tilde‖ ≤
      ‖reshapeBlockCoreLeft U_hat - B‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sub_truncateBlockCoreSVD_sq]
  exact (reshapeBlockCoreLeft U_hat).sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le hB
/-- Relative Frobenius error threshold predicate
`‖reshapeBlockCoreLeft U_hat - truncateBlockCoreSVD U_hat r_tilde‖ ≤`
`δ * ‖reshapeBlockCoreLeft U_hat‖` for adaptive TT-rank selection. -/
def BlockCoreSVDWithinTol (δ : ℝ) (r_tilde : ℕ) : Prop :=
  ‖reshapeBlockCoreLeft U_hat - truncateBlockCoreSVD U_hat r_tilde‖ ≤
    δ * ‖reshapeBlockCoreLeft U_hat‖
theorem blockCoreSVDWithinTol_def (δ : ℝ) (r_tilde : ℕ) : BlockCoreSVDWithinTol U_hat δ r_tilde ↔
    ‖reshapeBlockCoreLeft U_hat - truncateBlockCoreSVD U_hat r_tilde‖ ≤
      δ * ‖reshapeBlockCoreLeft U_hat‖ := by rfl
end Truncation

@[simp, grind =] theorem blockCoreSVDWithinTol_iff
    {U_hat : Fin r_prev → Fin n_x → Fin n_k → Fin r_next → ℝ} {δ : ℝ} {r_tilde : ℕ} :
    BlockCoreSVDWithinTol U_hat δ r_tilde ↔
      ‖reshapeBlockCoreLeft U_hat - truncateBlockCoreSVD U_hat r_tilde‖ ≤
        δ * ‖reshapeBlockCoreLeft U_hat‖ := by rfl
/-- If any matrix `B` of rank `≤ r_tilde` satisfies the relative Frobenius bound `δ`, then
`truncateBlockCoreSVD U_hat r_tilde` also satisfies `BlockCoreSVDWithinTol U_hat δ r_tilde`. -/
theorem blockCoreSVDWithinTol_of_rank_le
    (U_hat : Fin r_prev → Fin n_x → Fin n_k → Fin r_next → ℝ) {δ : ℝ} {r_tilde : ℕ}
    {B : Matrix (Fin r_prev × Fin n_k) (Fin r_next × Fin n_x) ℝ} (hB : B.rank ≤ r_tilde)
    (htol : ‖reshapeBlockCoreLeft U_hat - B‖ ≤ δ * ‖reshapeBlockCoreLeft U_hat‖) :
    BlockCoreSVDWithinTol U_hat δ r_tilde :=
  (frobenius_norm_sub_truncateBlockCoreSVD_le_of_rank_le U_hat hB).trans htol
/-- For every `0 ≤ δ`, there exists an adaptive rank
`r_tilde ≤ min (r_prev * n_k) (r_next * n_x)` meeting the relative Frobenius threshold `δ`. -/
theorem exists_le_min_blockCoreSVDWithinTol
    (U_hat : Fin r_prev → Fin n_x → Fin n_k → Fin r_next → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ r_tilde ≤ min (r_prev * n_k) (r_next * n_x), BlockCoreSVDWithinTol U_hat δ r_tilde := by
  refine ⟨min (r_prev * n_k) (r_next * n_x), le_rfl, ?_⟩
  rw [blockCoreSVDWithinTol_iff]
  have hsq : ‖reshapeBlockCoreLeft U_hat -
      truncateBlockCoreSVD U_hat (min (r_prev * n_k) (r_next * n_x))‖ ^ 2 = 0 := by
    rw [frobenius_norm_sub_truncateBlockCoreSVD_sq]; refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjge := (Finset.mem_filter.mp hj).2
    have hjlt : (j : ℕ) < min (r_prev * n_k) (r_next * n_x) := by
      have hcard : min (Fintype.card (Fin r_next × Fin n_x))
          (Fintype.card (Fin r_prev × Fin n_k)) = min (r_prev * n_k) (r_next * n_x) := by
        simp [Fintype.card_prod, Fintype.card_fin, min_comm]
      exact hcard ▸ j.2
    omega
  rw [sq_eq_zero_iff.mp hsq]; exact mul_nonneg hδ (norm_nonneg _)
/-- Sweep-wide stopping criterion requiring the relative Frobenius difference between consecutive
block cores `U_curr k` and `U_prev k` to be at most `δ` at every mode `k : Fin d`. -/
def BlockSweepWithinTol {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (U_curr U_prev : (k : Fin d) → Fin (r k.castSucc) → Fin n_x → Fin (n k) → Fin (r k.succ) → ℝ)
    (δ : ℝ) : Prop :=
  ∀ k : Fin d, ‖reshapeBlockCoreLeft (U_curr k) - reshapeBlockCoreLeft (U_prev k)‖ ≤
    δ * ‖reshapeBlockCoreLeft (U_curr k)‖
theorem blockSweepWithinTol_def {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (U_curr U_prev : (k : Fin d) → Fin (r k.castSucc) → Fin n_x → Fin (n k) → Fin (r k.succ) → ℝ)
    (δ : ℝ) : BlockSweepWithinTol U_curr U_prev δ ↔ ∀ k : Fin d,
      ‖reshapeBlockCoreLeft (U_curr k) - reshapeBlockCoreLeft (U_prev k)‖ ≤
        δ * ‖reshapeBlockCoreLeft (U_curr k)‖ := by rfl
@[simp, grind =] theorem blockSweepWithinTol_iff {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    {U_curr U_prev : (k : Fin d) → Fin (r k.castSucc) → Fin n_x → Fin (n k) → Fin (r k.succ) → ℝ}
    {δ : ℝ} : BlockSweepWithinTol U_curr U_prev δ ↔ ∀ k : Fin d,
      ‖reshapeBlockCoreLeft (U_curr k) - reshapeBlockCoreLeft (U_prev k)‖ ≤
        δ * ‖reshapeBlockCoreLeft (U_curr k)‖ := by rfl

/-- Backward-sweep unfolding grouping `(α, i) : Fin r_prev × Fin n_x` as rows and
`(j, β) : Fin n_k × Fin r_next` as columns for step `k → k - 1`. -/
def reshapeBlockCoreRight {R : Type*} (U_hat : Fin r_prev → Fin n_x → Fin n_k → Fin r_next → R) :
    Matrix (Fin r_prev × Fin n_x) (Fin n_k × Fin r_next) R :=
  Matrix.of fun p q ↦ U_hat p.1 p.2 q.1 q.2
theorem reshapeBlockCoreRight_def {R : Type*}
    (U_hat : Fin r_prev → Fin n_x → Fin n_k → Fin r_next → R) :
    reshapeBlockCoreRight U_hat = Matrix.of fun p q ↦ U_hat p.1 p.2 q.1 q.2 := by rfl
@[simp, grind =] theorem reshapeBlockCoreRight_apply {R : Type*}
    (U_hat : Fin r_prev → Fin n_x → Fin n_k → Fin r_next → R)
    (p : Fin r_prev × Fin n_x) (q : Fin n_k × Fin r_next) :
    reshapeBlockCoreRight U_hat p q = U_hat p.1 p.2 q.1 q.2 := by rfl

/-- Bijection reshaping a right singular factor `Matrix (Fin r_tilde) (Fin n_k × Fin r_next) R`
into a 3-way TT core `Fin r_tilde → Fin n_k → Fin r_next → R` for backward sweeps `k → k - 1`. -/
def reshapeRightFactorToCoreEquiv (r_tilde n_k r_next : ℕ) (R : Type*) :
    Matrix (Fin r_tilde) (Fin n_k × Fin r_next) R ≃ (Fin r_tilde → Fin n_k → Fin r_next → R) where
  toFun VT γ j β := VT γ (j, β)
  invFun C := Matrix.of fun γ q ↦ C γ q.1 q.2
  left_inv VT := by ext; rfl
  right_inv _ := rfl
@[simp, grind =] theorem reshapeRightFactorToCoreEquiv_apply {r_tilde : ℕ} {R : Type*}
    (VT : Matrix (Fin r_tilde) (Fin n_k × Fin r_next) R)
    (γ : Fin r_tilde) (j : Fin n_k) (β : Fin r_next) :
    reshapeRightFactorToCoreEquiv r_tilde n_k r_next R VT γ j β = VT γ (j, β) := by rfl

/-- Rank-`r_tilde` truncated SVD of `reshapeBlockCoreRight U_hat` for backward sweeps `k → k - 1`.
-/
noncomputable def truncateBlockCoreRightSVD
    (U_hat : Fin r_prev → Fin n_x → Fin n_k → Fin r_next → ℝ) (r_tilde : ℕ) :
    Matrix (Fin r_prev × Fin n_x) (Fin n_k × Fin r_next) ℝ :=
  (reshapeBlockCoreRight U_hat).truncatedSVD r_tilde
theorem truncateBlockCoreRightSVD_def
    (U_hat : Fin r_prev → Fin n_x → Fin n_k → Fin r_next → ℝ) (r_tilde : ℕ) :
    truncateBlockCoreRightSVD U_hat r_tilde =
      (reshapeBlockCoreRight U_hat).truncatedSVD r_tilde := by rfl
theorem rank_truncateBlockCoreRightSVD_le
    (U_hat : Fin r_prev → Fin n_x → Fin n_k → Fin r_next → ℝ) (r_tilde : ℕ) :
    (truncateBlockCoreRightSVD U_hat r_tilde).rank ≤ r_tilde := by
  rw [truncateBlockCoreRightSVD_def]; exact (reshapeBlockCoreRight U_hat).rank_truncatedSVD_le _
end BlockCoreSVD

/-! ### 6. Concrete `d = 2` non-vacuity witness -/

section Witnesses

/-- Concrete `d = 2`, rank-2 real TT and `n_x = 2` Block TT witness with a nontrivial non-identity
left interface matrix of determinant `1`, jointly verifying `ttCrossFrame_mulVec_core_eq_eval`,
Cartesian invertibility, `blockTTCrossFrame_mulVec_eq_eval`, `rank_truncateBlockCoreSVD_le`, and
`ttExpectation_eq_sum_prod`. -/
theorem exists_ttExpectation_and_cross_d2_witness :
    ∃ (T : TTDecomposition 2 (fun _ ↦ 2) (sumRank (fun _ ↦ 1) (fun _ ↦ 1)) ℝ)
      (B : BlockTT 2 (fun _ ↦ 2) (sumRank (fun _ ↦ 1) (fun _ ↦ 1)) 2 1 ℝ)
      (w : (p : Fin 2) → Fin 2 → ℝ)
      (J_L : Fin (sumRank (fun _ ↦ 1) (fun _ ↦ 1) (1 : Fin 2).castSucc) →
        (q : {q : Fin 2 // q.1 < 1}) → Fin 2)
      (J_R : Fin (sumRank (fun _ ↦ 1) (fun _ ↦ 1) (1 : Fin 2).succ) →
        (q : {q : Fin 2 // 2 ≤ q.1}) → Fin 2),
      ttCrossLeftPrefix T (1 : Fin 2).castSucc J_L ≠ 1 ∧
      (ttCrossLeftPrefix T (1 : Fin 2).castSucc J_L).det = 1 ∧
      IsUnit (ttCrossLeftPrefix T (1 : Fin 2).castSucc J_L) ∧
      IsUnit (ttCrossRightSuffix T (1 : Fin 2).succ J_R) ∧
      IsUnit (ttCrossFrame T 1 (fun ((t_L, j_1), t_R) ↦ spliceTriple 1 (J_L t_L) j_1 (J_R t_R))) ∧
      IsUnit (blockTTCrossFrame B
        (fun ((t_L, j_1), t_R) ↦ spliceTriple 1 (J_L t_L) j_1 (J_R t_R))) ∧
      ttCrossFrame T 1 (fun ((t_L, j_1), t_R) ↦ spliceTriple 1 (J_L t_L) j_1 (J_R t_R)) *ᵥ
        ttCrossCoreVec T 1 =
        (fun t ↦ T.eval (spliceTriple 1 (J_L t.1.1) t.1.2 (J_R t.2))) ∧
      (∀ i : Fin 2,
        blockTTCrossFrame B (fun ((t_L, j_1), t_R) ↦ spliceTriple 1 (J_L t_L) j_1 (J_R t_R)) *ᵥ
          blockTTCrossCoreVec B i =
          (fun t ↦ B.eval i (spliceTriple 1 (J_L t.1.1) t.1.2 (J_R t.2)))) ∧
      reshapeBlockCoreLeft B.blockCore ≠ 0 ∧
      (truncateBlockCoreSVD B.blockCore 1).rank ≤ 1 ∧
      ttExpectation T w =
        ∑ idx : (p : Fin 2) → Fin 2, (∏ p : Fin 2, w p (idx p)) * T.eval idx := by
  let r := sumRank (fun _ : Fin 3 ↦ 1) (fun _ ↦ 1)
  have hr1 : r (1 : Fin 2).castSucc = 2 := by
    change sumRank _ _ ⟨1, by decide⟩ = 2; rw [sumRank_interior] <;> decide
  have hr2 : r (Fin.last 2) = 1 := sumRank_last _ _
  let T : TTDecomposition 2 (fun _ ↦ 2) r ℝ :=
    { cores := fun p α j β ↦ if p = 0 then (if j = 0 then (if β.1 = 0 then 1 else 0) else 1)
        else (if α.1 = 0 then (if j = 0 then 1 else 2) else (if j = 0 then 0 else 1)) }
  let B : BlockTT 2 (fun _ ↦ 2) r 2 1 ℝ :=
    { cores := fun p _ α j β ↦ T.cores p α j β
      blockCore := fun α i j _ ↦ if i = 0 then T.cores 1 α j ⟨0, NeZero.pos (r (Fin.last 2))⟩
        else (α.1 + j.1 + 1 : ℝ) }
  let w : (p : Fin 2) → Fin 2 → ℝ := fun _ j ↦ if j = 0 then 1 / 3 else 2 / 3
  let J_L : Fin (r (1 : Fin 2).castSucc) → (q : {q : Fin 2 // q.1 < 1}) → Fin 2 :=
    fun t _ ↦ ⟨t.1, by have := t.2; omega⟩
  let J_R : Fin (r (1 : Fin 2).succ) → (q : {q : Fin 2 // 2 ≤ q.1}) → Fin 2 :=
    fun _ q ↦ absurd q.2 (by omega)
  let eL : Fin 2 ≃ Fin (r (1 : Fin 2).castSucc) := finCongr hr1.symm
  let F_L := (ttCrossLeftPrefix T (1 : Fin 2).castSucc J_L).reindex eL.symm eL.symm
  have hFL_eq : F_L =
      Matrix.of fun t α : Fin 2 ↦ if t = 0 then (if α = 0 then (1 : ℝ) else 0) else 1 := by
    ext t α; simp only [F_L, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      ttCrossLeftPrefix_apply, Fin.val_castSucc, Fin.val_one, prefixTupleMat_succ,
      prefixTupleMat_zero, Matrix.one_mul, TTDecomposition.slice_apply]
    fin_cases t <;> fin_cases α <;> simp [T, J_L, eL, finCongr]
  have hFL_ne : ttCrossLeftPrefix T (1 : Fin 2).castSucc J_L ≠ 1 := fun h ↦ by
    have h10 : F_L 1 0 = 0 := by
      simpa [F_L, Matrix.one_apply] using
        congr_fun (congr_fun (congr_arg (Matrix.reindex eL.symm eL.symm) h) 1) 0
    rw [hFL_eq] at h10; norm_num at h10
  have hFL_det : (ttCrossLeftPrefix T (1 : Fin 2).castSucc J_L).det = 1 := by
    rw [← Matrix.det_reindex_self eL.symm]; change F_L.det = 1
    rw [hFL_eq, Matrix.det_fin_two]; norm_num
  have hFL_unit : IsUnit (ttCrossLeftPrefix T (1 : Fin 2).castSucc J_L) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [hFL_det]; exact isUnit_one)
  have hlast : ∀ x : Fin (r (1 : Fin 2).succ), x = ⟨0, NeZero.pos (r (Fin.last 2))⟩ := fun x ↦
    Fin.ext (by have hx := x.2; change x.1 < r (Fin.last 2) at hx; rw [hr2] at hx; dsimp; omega)
  have hFR_unit : IsUnit (ttCrossRightSuffix T (1 : Fin 2).succ J_R) := by
    rw [show ttCrossRightSuffix T (1 : Fin 2).succ J_R = 1 from by
      ext β t; rw [hlast β, hlast t]; simp [ttCrossRightSuffix_apply]]; exact isUnit_one
  have hBL : ttCrossLeftPrefix B.skeletonTT (1 : Fin 2).castSucc J_L =
      ttCrossLeftPrefix T (1 : Fin 2).castSucc J_L := by
    ext t α; simp only [ttCrossLeftPrefix_apply, Fin.val_castSucc, Fin.val_one, prefixTupleMat_succ,
      prefixTupleMat_zero, Matrix.one_mul, TTDecomposition.slice_apply]
    exact B.skeletonTT_cores_ne (by decide) _ _ _
  have hBR : ttCrossRightSuffix B.skeletonTT (1 : Fin 2).succ J_R =
      ttCrossRightSuffix T (1 : Fin 2).succ J_R := by
    ext β t; rw [hlast β, hlast t]; simp [ttCrossRightSuffix_apply]
  have hU_ne : reshapeBlockCoreLeft B.blockCore ≠ 0 := fun h0 ↦ by
    have hval := congr_fun (congr_fun h0 (⟨0, by rw [hr1]; omega⟩, 0))
      (⟨0, NeZero.pos (r (Fin.last 2))⟩, 1)
    simp [B, reshapeBlockCoreLeft_apply] at hval
  exact ⟨T, B, w, J_L, J_R, hFL_ne, hFL_det, hFL_unit, hFR_unit,
    isUnit_ttCrossFrame_of_cartesian T 1 J_L J_R hFL_unit hFR_unit,
    isUnit_blockTTCrossFrame_of_cartesian B J_L J_R (hBL ▸ hFL_unit) (hBR ▸ hFR_unit),
    ttCrossFrame_mulVec_core_eq_eval T 1 _, fun i ↦ blockTTCrossFrame_mulVec_eq_eval B _ i,
    hU_ne, rank_truncateBlockCoreSVD_le B.blockCore 1, ttExpectation_eq_sum_prod T w⟩
end Witnesses

end Papers.arxiv_2411_03989
