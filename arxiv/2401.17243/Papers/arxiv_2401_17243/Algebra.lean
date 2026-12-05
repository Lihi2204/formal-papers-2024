module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Ting Chen, "Stochastic motions of the
   two-dimensional many-body delta-Bose gas, IV: Transformations of relative motions",
   arXiv:2401.17243v2, https://arxiv.org/abs/2401.17243v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Linear-Algebraic and Combinatorial Core for Relative-Motion Transformations (`arXiv:2401.17243`)

Linear-algebraic and combinatorial core of Yu-Ting Chen, *Stochastic motions of the two-dimensional
many-body delta-Bose gas, IV: Transformations of relative motions*
(`SDBG4_arXiv_v2.tex`), formalized under standard Lean axioms over
`Mathlib`:

1. **Pair index set $\mathcal{E}_N$ (`PairIdx`, `pairVec`)**: ordered pairs `(hi, lo)` with
   `lo < hi` in `Fin N`, cardinality `N.choose 2`, adjacent pairs (`adj`, `adjOfNat`), `oplus`,
   `ofNe`, incidence vectors `pairVec` ($\sigma(\mathbf{i})$), dot products, and support.
2. **Difference-consistency (`IsDiffConsistent`, `telescopingExtend`, `deltaSpace`)**:
   closure, telescoping along adjacent pairs, `telescopingExtendLM`, `deltaSpace N d = ⊤`.
3. **Transformation matrices (`qMatrix`, `mMatrix`, `diffCenterMatrix`, `diffCenterInvMatrix`)**:
   $\mathsf{Q}, \mathsf{M}, \mathsf{R}, \mathsf{R}^{-1}$, factorizations, two-sided inverses,
   `relDiffMap`, non-injectivity / non-surjectivity, and `diffCenterEquiv` via `invVec`.
4. **Drift conversion (`lemma_dc`, `sub_div_sqrtTwo_particleDriftSum`,
   `sum_skew_erase_eq_zero`)**: difference-consistency of $\sigma$-coupled sums and drift
   conversion between particle and relative-motion coordinates.

## Main declarations

* `PairIdx`, `card_pairIdx`, `PairIdx.adj`, `PairIdx.adj_injective`, `PairIdx.adjOfNat`,
  `PairIdx.oplus`, `PairIdx.ofNe`, `pairVec`, `sum_pairVec`, `dotProduct_pairVec_self`,
  `pairVec_oplus`, `pairVec_ofNe_right`, `dotProduct_pairVec_ofNe_cases`,
  `support_dotProduct_pairVec`.
* `IsDiffConsistent`, `isDiffConsistent_of_two`, `isDiffConsistent_relDiff`,
  `isDiffConsistent_telescoping`, `telescopingExtend`, `telescopingExtendLM`,
  `deltaSpace`, `deltaSpace_eq_top`, `deltaSpaceEquiv`.
* `qMatrix`, `mMatrix`, `diffCenterMatrix`, `diffCenterInvMatrix`, `qMatrix_mul_mMatrix`,
  `mMatrix_mul_qMatrix`, `diffCenterMatrix_mul_diffCenterInvMatrix`,
  `diffCenterInvMatrix_mul_diffCenterMatrix`.
* `relDiffMap`, `mem_range_relDiffMap_iff`, `relDiffMap_not_injective`,
  `relDiffMap_not_surjective`, `relDiffMap_three_card_and_not_bijective`,
  `card_lt_card_pairIdx_of_four_le`, `invVec`, `relDiff_invVec_of_isDiffConsistent`,
  `eq_invVec_iff`, `diffCenterEquiv`.
* `lemma_dc`, `sub_div_sqrtTwo_particleDriftSum`, `sum_skew_erase_eq_zero`.

## Source correspondence

* `SDBG4_arXiv_v2.tex`: `\label{prob:RM}` `(1°)`, `\label{def:dc}`,
  `\label{defeq:dc}`, `\label{eq:telescoping}`, `\label{prop:RM}` `(1°)`, `\label{def:R}`,
  `\label{def:Rinv}`, `\label{def:Q}`, `\label{def:Qinv}`, `\label{MD}`, `\label{eq:com}`,
  `\label{summands:ij1}`, `\label{eq:dc1}`--`\label{eq:dc5}`, `\label{lem:dc}`.

-/

@[expose] public section

namespace Papers.arxiv_2401_17243

open Matrix

private lemma sum_fin_erase_two {N : ℕ} {V : Type*} [AddCommMonoid V] (a b : Fin N)
    (hab : a ≠ b) (f : Fin N → V) (hf : ∀ k, k ≠ a → k ≠ b → f k = 0) :
    ∑ k : Fin N, f k = f a + f b := by
  have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase (Finset.univ.erase a) _ hb,
    Finset.sum_eq_zero fun k hk ↦
      hf k (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Finset.mem_erase.mp hk).1,
    add_zero]

private lemma sum_fin_congr {a b : ℕ} (h : a = b) {V : Type*} [AddCommMonoid V]
    (f : Fin a → V) (g : Fin b → V) (hfg : ∀ (k : Fin a) (k' : Fin b), k.1 = k'.1 → f k = g k') :
    ∑ k : Fin a, f k = ∑ k : Fin b, g k := by
  subst h; exact Finset.sum_congr rfl fun k _ ↦ hfg k k rfl

private lemma sum_matrix_smul_mul {N : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A B : Matrix (Fin N) (Fin N) ℝ) (v : Fin N → V) (m : Fin N) :
    ∑ i : Fin N, A m i • ∑ j : Fin N, B i j • v j = ∑ j : Fin N, (A * B) m j • v j := by
  simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_smul, Matrix.mul_apply]

section PairIdx

/-- Ordered index pairs `(hi, lo)` with `lo < hi` in `Fin N`, modeling $\mathcal{E}_N$. -/
@[ext]
structure PairIdx (N : ℕ) where
  /-- Upper particle index of the pair. -/
  hi : Fin N
  /-- Lower particle index of the pair. -/
  lo : Fin N
  /-- Strict ordering `lo < hi`. -/
  lo_lt_hi : lo < hi
  deriving DecidableEq

/-- The type `PairIdx N` is finite via the bijection with `Σ hi : Fin N, Fin hi.1`. -/
instance (N : ℕ) : Fintype (PairIdx N) :=
  Fintype.ofEquiv (Σ hi : Fin N, Fin hi.1)
    { toFun := fun p ↦ ⟨p.1, ⟨p.2.1, p.2.2.trans p.1.isLt⟩, p.2.2⟩
      invFun := fun i ↦ ⟨i.hi, ⟨i.lo.1, i.lo_lt_hi⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }

/-- The cardinality of `PairIdx N` is `N.choose 2`. -/
@[simp] theorem card_pairIdx (N : ℕ) : Fintype.card (PairIdx N) = N.choose 2 := by
  rw [Fintype.card_congr (show PairIdx N ≃ Σ hi : Fin N, Fin hi.1 from
    { toFun := fun i ↦ ⟨i.hi, ⟨i.lo.1, i.lo_lt_hi⟩⟩
      invFun := fun p ↦ ⟨p.1, ⟨p.2.1, p.2.2.trans p.1.isLt⟩, p.2.2⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }),
    Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ k) N, Finset.sum_range_id, Nat.choose_two_right]

/-- The `k`-th adjacent pair `(k + 1, k)` in `PairIdx N`, indexed by `k : Fin (N - 1)`. -/
def PairIdx.adj {N : ℕ} (k : Fin (N - 1)) : PairIdx N :=
  ⟨⟨k.1 + 1, by omega⟩, ⟨k.1, by omega⟩, Fin.lt_def.mpr (Nat.lt_succ_self k.1)⟩

@[simp] theorem PairIdx.adj_hi {N : ℕ} (k : Fin (N - 1)) :
    (PairIdx.adj k).hi = ⟨k.1 + 1, by omega⟩ := rfl
@[simp] theorem PairIdx.adj_lo {N : ℕ} (k : Fin (N - 1)) :
    (PairIdx.adj k).lo = ⟨k.1, by omega⟩ := rfl

/-- The adjacent-pair map `PairIdx.adj` is injective. -/
theorem PairIdx.adj_injective {N : ℕ} : Function.Injective (PairIdx.adj (N := N)) :=
  fun _ _ h ↦ Fin.ext (congrArg (fun p ↦ p.lo.1) h)

/-- Adjacent pair `(k + 1, k)` in `PairIdx N` built from `k : ℕ` with `k + 1 < N`. -/
def PairIdx.adjOfNat {N : ℕ} (k : ℕ) (hk : k + 1 < N) : PairIdx N :=
  ⟨⟨k + 1, hk⟩, ⟨k, Nat.lt_of_succ_lt hk⟩, Fin.lt_def.mpr (Nat.lt_succ_self k)⟩

@[simp] theorem PairIdx.adjOfNat_hi {N : ℕ} (k : ℕ) (hk : k + 1 < N) :
    (PairIdx.adjOfNat k hk).hi = ⟨k + 1, hk⟩ := rfl
@[simp] theorem PairIdx.adjOfNat_lo {N : ℕ} (k : ℕ) (hk : k + 1 < N) :
    (PairIdx.adjOfNat k hk).lo = ⟨k, Nat.lt_of_succ_lt hk⟩ := rfl

/-- `PairIdx.adjOfNat` agrees with `PairIdx.adj`. -/
theorem PairIdx.adjOfNat_eq_adj {N : ℕ} (k : ℕ) (hk : k + 1 < N) :
    PairIdx.adjOfNat k hk = PairIdx.adj ⟨k, Nat.lt_sub_of_add_lt hk⟩ := rfl

/-- Concatenation `i ⊕ j = (i.hi, j.lo)` of pairs `i, j : PairIdx N` with `i.lo = j.hi`. -/
def PairIdx.oplus {N : ℕ} (i j : PairIdx N) (h : i.lo = j.hi) : PairIdx N :=
  ⟨i.hi, j.lo, j.lo_lt_hi.trans (h ▸ i.lo_lt_hi)⟩

@[simp] theorem PairIdx.oplus_hi {N : ℕ} (i j : PairIdx N) (h : i.lo = j.hi) :
    (i.oplus j h).hi = i.hi := rfl
@[simp] theorem PairIdx.oplus_lo {N : ℕ} (i j : PairIdx N) (h : i.lo = j.hi) :
    (i.oplus j h).lo = j.lo := rfl

/-- Ordered pair `(max i j, min i j)` in `PairIdx N` for distinct indices `i ≠ j`. -/
def PairIdx.ofNe {N : ℕ} {i j : Fin N} (hij : i ≠ j) : PairIdx N :=
  ⟨max i j, min i j, by rcases lt_or_gt_of_ne hij with h | h <;> simp [h, h.le]⟩

@[simp] theorem PairIdx.ofNe_hi {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    (PairIdx.ofNe hij).hi = max i j := rfl
@[simp] theorem PairIdx.ofNe_lo {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    (PairIdx.ofNe hij).lo = min i j := rfl

/-- `PairIdx.ofNe` is symmetric in the two indices. -/
theorem PairIdx.ofNe_symm {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    PairIdx.ofNe hij = PairIdx.ofNe hij.symm := by ext <;> simp [max_comm, min_comm]

@[simp] theorem PairIdx.ofNe_pair {N : ℕ} (i : PairIdx N) : PairIdx.ofNe i.lo_lt_hi.ne' = i := by
  ext <;> simp [max_eq_left i.lo_lt_hi.le, min_eq_right i.lo_lt_hi.le]
@[simp] theorem PairIdx.ofNe_lo_ne_hi {N : ℕ} (i : PairIdx N) : PairIdx.ofNe i.lo_lt_hi.ne = i := by
  rw [PairIdx.ofNe_symm, PairIdx.ofNe_pair]

private lemma ofNe_eq_iff {N : ℕ} {a b : Fin N} (hab : a ≠ b) (j : PairIdx N) :
    PairIdx.ofNe hab = j ↔ (a = j.hi ∧ b = j.lo) ∨ (a = j.lo ∧ b = j.hi) := by
  constructor
  · intro heq
    have hhi : max a b = j.hi := congrArg PairIdx.hi heq
    have hlo : min a b = j.lo := congrArg PairIdx.lo heq
    rcases lt_or_gt_of_ne hab with h | h
    · rw [max_eq_right h.le] at hhi; rw [min_eq_left h.le] at hlo; exact Or.inr ⟨hlo, hhi⟩
    · rw [max_eq_left h.le] at hhi; rw [min_eq_right h.le] at hlo; exact Or.inl ⟨hhi, hlo⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩); exacts [PairIdx.ofNe_pair j, PairIdx.ofNe_lo_ne_hi j]

/-- Incidence vector $\sigma(i) \in \{-1, 0, 1\}^N$ of `i : PairIdx N`. -/
def pairVec {N : ℕ} (i : PairIdx N) : Fin N → ℝ :=
  fun k ↦ if k = i.hi then 1 else if k = i.lo then -1 else 0

/-- Defining formula for `pairVec`. -/
theorem pairVec_def {N : ℕ} (i : PairIdx N) :
    pairVec i = fun k ↦ if k = i.hi then 1 else if k = i.lo then -1 else 0 := rfl

@[simp] theorem pairVec_hi {N : ℕ} (i : PairIdx N) : pairVec i i.hi = 1 := by simp [pairVec]
@[simp] theorem pairVec_lo {N : ℕ} (i : PairIdx N) : pairVec i i.lo = -1 := by
  simp [pairVec, i.lo_lt_hi.ne]
@[simp] theorem pairVec_of_ne {N : ℕ} (i : PairIdx N) {k : Fin N}
    (hk1 : k ≠ i.hi) (hk2 : k ≠ i.lo) : pairVec i k = 0 := by simp [pairVec, hk1, hk2]

private lemma pairVec_ofNe_apply {N : ℕ} {a b : Fin N} (hab : a ≠ b) (x : Fin N) :
    pairVec (PairIdx.ofNe hab) x =
      if a < b then (if x = b then 1 else if x = a then -1 else 0)
      else (if x = a then 1 else if x = b then -1 else 0) := by
  rw [pairVec_def]
  rcases lt_or_gt_of_ne hab with h | h <;> simp [h, h.le, h.not_gt]

/-- The entries of `pairVec i` sum to zero. -/
theorem sum_pairVec {N : ℕ} (i : PairIdx N) : ∑ k, pairVec i k = 0 := by
  rw [sum_fin_erase_two i.hi i.lo i.lo_lt_hi.ne' _ (fun _ h1 h2 ↦ pairVec_of_ne i h1 h2)]; simp

/-- The dot product `pairVec i ⬝ᵥ pairVec j` equals `pairVec j i.hi - pairVec j i.lo`. -/
theorem dotProduct_pairVec_eq {N : ℕ} (i j : PairIdx N) :
    dotProduct (pairVec i) (pairVec j) = pairVec j i.hi - pairVec j i.lo := by
  rw [dotProduct, sum_fin_erase_two i.hi i.lo i.lo_lt_hi.ne' _
    (fun k h1 h2 ↦ by rw [pairVec_of_ne i h1 h2, zero_mul])]
  simp [sub_eq_add_neg]

/-- The self dot product of `pairVec i` is `2`. -/
@[simp] theorem dotProduct_pairVec_self {N : ℕ} (i : PairIdx N) :
    dotProduct (pairVec i) (pairVec i) = 2 := by
  rw [dotProduct_pairVec_eq, pairVec_hi, pairVec_lo]; norm_num

/-- Additivity of `pairVec` under pair concatenation `PairIdx.oplus`. -/
theorem pairVec_oplus {N : ℕ} (i j : PairIdx N) (h : i.lo = j.hi) :
    pairVec i + pairVec j = pairVec (i.oplus j h) := by
  ext k; simp only [Pi.add_apply, pairVec, PairIdx.oplus_hi, PairIdx.oplus_lo]
  have h1 := j.lo_lt_hi; have h2 := i.lo_lt_hi; split_ifs <;> simp_all <;> omega

/-- Value of `pairVec (PairIdx.ofNe hjk)` at its right argument `k`. -/
theorem pairVec_ofNe_right {N : ℕ} (k j : Fin N) (hjk : j ≠ k) :
    pairVec (PairIdx.ofNe hjk) k = if j < k then 1 else -1 := by
  rw [pairVec_ofNe_apply]; by_cases h : j < k <;> simp [h, hjk.symm]

/-- Explicit case values of `dotProduct (pairVec i) (pairVec (PairIdx.ofNe _))` matching the four
off-diagonal overlapping cases of the drift conversion. -/
theorem dotProduct_pairVec_ofNe_cases {N : ℕ} (i : PairIdx N) :
    (∀ {j₁ : Fin N} (h : i.hi < j₁),
      dotProduct (pairVec i) (pairVec (PairIdx.ofNe h.ne)) = -1) ∧
    (∀ {j₁ : Fin N} (h : j₁ < i.hi), j₁ ≠ i.lo →
      dotProduct (pairVec i) (pairVec (PairIdx.ofNe h.ne')) = 1) ∧
    (∀ {j₂ : Fin N} (h : i.lo < j₂), j₂ ≠ i.hi →
      dotProduct (pairVec i) (pairVec (PairIdx.ofNe h.ne)) = 1) ∧
    (∀ {j₂ : Fin N} (h : j₂ < i.lo),
      dotProduct (pairVec i) (pairVec (PairIdx.ofNe h.ne')) = -1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j₁ h; rw [dotProduct_pairVec_eq, pairVec_ofNe_apply, pairVec_ofNe_apply]
    simp [h, h.ne, i.lo_lt_hi.ne, (i.lo_lt_hi.trans h).ne]
  · intro j₁ h hne; rw [dotProduct_pairVec_eq, pairVec_ofNe_apply, pairVec_ofNe_apply]
    simp [h.not_gt, i.lo_lt_hi.ne, hne.symm]
  · intro j₂ h hne; rw [dotProduct_pairVec_eq, pairVec_ofNe_apply, pairVec_ofNe_apply]
    simp [h, h.ne, hne.symm, i.lo_lt_hi.ne']
  · intro j₂ h; rw [dotProduct_pairVec_eq, pairVec_ofNe_apply, pairVec_ofNe_apply]
    simp [h.not_gt, i.lo_lt_hi.ne', (h.trans i.lo_lt_hi).ne']

/-- Characterization of when `dotProduct (pairVec i) (pairVec j) ≠ 0`. -/
theorem dotProduct_pairVec_ne_zero_iff {N : ℕ} (i j : PairIdx N) :
    dotProduct (pairVec i) (pairVec j) ≠ 0 ↔
      j.hi = i.hi ∨ j.lo = i.hi ∨ j.hi = i.lo ∨ j.lo = i.lo := by
  rw [dotProduct_pairVec_eq]
  have hi := i.lo_lt_hi; have hj := j.lo_lt_hi
  by_cases h1 : i.hi = j.hi
  · simp [h1, pairVec, (hi.trans_eq h1).ne]; split_ifs <;> norm_num
  · by_cases h2 : i.hi = j.lo
    · simp [h2, pairVec, (hi.trans_eq h2 |>.trans hj).ne, (hi.trans_eq h2).ne, hj.ne]
    · by_cases h3 : i.lo = j.hi
      · simp [h3, pairVec_of_ne j h1 h2]
      · by_cases h4 : i.lo = j.lo
        · simp [h4, pairVec_of_ne j h1 h2]
        · simp [pairVec_of_ne j h1 h2, pairVec_of_ne j h3 h4, Ne.symm h1, Ne.symm h2,
            Ne.symm h3, Ne.symm h4]

/-- Support of `j ↦ dotProduct (pairVec i) (pairVec j)` decomposed into `{i}` together with the
pairs different from `i` that share `i.hi` or `i.lo`. -/
theorem support_dotProduct_pairVec {N : ℕ} (i : PairIdx N) :
    {j : PairIdx N | dotProduct (pairVec i) (pairVec j) ≠ 0} =
      {i} ∪ {j : PairIdx N | j ≠ i ∧ (j.hi = i.hi ∨ j.lo = i.hi)} ∪
        {j : PairIdx N | j ≠ i ∧ (j.hi = i.lo ∨ j.lo = i.lo)} := by
  ext j; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff,
    dotProduct_pairVec_ne_zero_iff]
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj, or_assoc]

/-- Support of `j ↦ dotProduct (pairVec i) (pairVec j)` via `PairIdx.ofNe` images. -/
theorem support_dotProduct_pairVec_eq_image {N : ℕ} (i : PairIdx N) :
    {j : PairIdx N | dotProduct (pairVec i) (pairVec j) ≠ 0} =
      {i} ∪ Set.range (fun j₁ : {x : Fin N // x ≠ i.hi} ↦ PairIdx.ofNe j₁.2.symm) ∪
        Set.range (fun j₂ : {x : Fin N // x ≠ i.lo} ↦ PairIdx.ofNe j₂.2.symm) := by
  ext j; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff, Set.mem_range,
    dotProduct_pairVec_ne_zero_iff]
  constructor
  · rintro (h | h | h | h)
    · exact Or.inl (Or.inr ⟨⟨j.lo, (j.lo_lt_hi.trans_eq h).ne⟩,
        (ofNe_eq_iff _ j).mpr (Or.inl ⟨h.symm, rfl⟩)⟩)
    · exact Or.inl (Or.inr ⟨⟨j.hi, (h.symm.trans_lt j.lo_lt_hi).ne'⟩,
        (ofNe_eq_iff _ j).mpr (Or.inr ⟨h.symm, rfl⟩)⟩)
    · exact Or.inr ⟨⟨j.lo, (j.lo_lt_hi.trans_eq h).ne⟩,
        (ofNe_eq_iff _ j).mpr (Or.inl ⟨h.symm, rfl⟩)⟩
    · exact Or.inr ⟨⟨j.hi, (h.symm.trans_lt j.lo_lt_hi).ne'⟩,
        (ofNe_eq_iff _ j).mpr (Or.inr ⟨h.symm, rfl⟩)⟩
  · rintro ((rfl | ⟨⟨x, hx⟩, heq⟩) | ⟨⟨x, hx⟩, heq⟩)
    · exact Or.inl rfl
    · rcases (ofNe_eq_iff _ j).mp heq with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
    · rcases (ofNe_eq_iff _ j).mp heq with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]

end PairIdx

section DiffConsistency

/-- A family `z : PairIdx N → V` is difference-consistent if `z i + z j = z (i.oplus j h)`. -/
def IsDiffConsistent {N : ℕ} {V : Type*} [Add V] (z : PairIdx N → V) : Prop :=
  ∀ (i j : PairIdx N) (h : i.lo = j.hi), z i + z j = z (i.oplus j h)

/-- Defining characterization of `IsDiffConsistent`. -/
theorem isDiffConsistent_def {N : ℕ} {V : Type*} [Add V] (z : PairIdx N → V) :
    IsDiffConsistent z ↔
      ∀ (i j : PairIdx N) (h : i.lo = j.hi), z i + z j = z (i.oplus j h) := Iff.rfl

@[simp, grind =] theorem isDiffConsistent_iff {N : ℕ} {V : Type*} [Add V] (z : PairIdx N → V) :
    IsDiffConsistent z ↔
      ∀ (i j : PairIdx N) (h : i.lo = j.hi), z i + z j = z (i.oplus j h) := Iff.rfl

/-- The zero family is difference-consistent. -/
theorem IsDiffConsistent.zero {N : ℕ} {V : Type*} [AddZeroClass V] :
    IsDiffConsistent (0 : PairIdx N → V) := fun _ _ _ ↦ by simp

/-- The pointwise sum of two difference-consistent families is difference-consistent. -/
theorem IsDiffConsistent.add {N : ℕ} {V : Type*} [AddCommSemigroup V] {u v : PairIdx N → V}
    (hu : IsDiffConsistent u) (hv : IsDiffConsistent v) : IsDiffConsistent (u + v) :=
  fun i j h ↦ by simp only [Pi.add_apply]; rw [add_add_add_comm, hu i j h, hv i j h]

/-- The pointwise negation of a difference-consistent family is difference-consistent. -/
theorem IsDiffConsistent.neg {N : ℕ} {V : Type*} [AddCommGroup V] {u : PairIdx N → V}
    (hu : IsDiffConsistent u) : IsDiffConsistent (-u) :=
  fun i j h ↦ by simp only [Pi.neg_apply]; rw [← neg_add, hu i j h]

/-- The pointwise difference of two difference-consistent families is difference-consistent. -/
theorem IsDiffConsistent.sub {N : ℕ} {V : Type*} [AddCommGroup V] {u v : PairIdx N → V}
    (hu : IsDiffConsistent u) (hv : IsDiffConsistent v) : IsDiffConsistent (u - v) := by
  rw [sub_eq_add_neg]; exact hu.add hv.neg

/-- Scalar multiples of a difference-consistent family are difference-consistent. -/
theorem IsDiffConsistent.smul {N : ℕ} {R V : Type*} [AddZeroClass V] [DistribSMul R V]
    (c : R) {u : PairIdx N → V} (hu : IsDiffConsistent u) : IsDiffConsistent (c • u) :=
  fun i j h ↦ by simp only [Pi.smul_apply, ← smul_add, hu i j h]

/-- Finite sums of difference-consistent families are difference-consistent. -/
theorem IsDiffConsistent.sum {N : ℕ} {ι V : Type*} [AddCommMonoid V] (s : Finset ι)
    {f : ι → PairIdx N → V} (hf : ∀ a ∈ s, IsDiffConsistent (f a)) :
    IsDiffConsistent (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma isDiffConsistent_pair_eq_sum_fin {N : ℕ} {V : Type*} [AddCommMonoid V]
    {z : PairIdx N → V} (hz : IsDiffConsistent z) :
    ∀ (m : ℕ) (a b : Fin N) (hab : a < b) (_ : b.1 - a.1 = m), z ⟨b, a, hab⟩ = ∑ k : Fin m,
      z (PairIdx.adjOfNat (a.1 + k.1) (by have := b.isLt; have := k.isLt; omega))
  | 0, a, b, hab, _ => by exfalso; have : a.1 < b.1 := hab; omega
  | 1, a, b, hab, hm => by
      have hb_lt := b.isLt; have hba : b.1 = a.1 + 1 := by have : a.1 < b.1 := hab; omega
      have hp : (⟨b, a, hab⟩ : PairIdx N) = PairIdx.adjOfNat a.1 (by omega) := by ext <;> simp [hba]
      rw [Fin.sum_univ_one, hp]; simp
  | n + 2, a, b, hab, hm => by
      have hb_lt := b.isLt; let mid : Fin N := ⟨a.1 + (n + 1), by omega⟩
      have ha_mid : a < mid := Fin.lt_def.mpr (by simp [mid])
      have hmid_b : mid < b := Fin.lt_def.mpr (by simp [mid]; omega)
      have hp_hi : (⟨b, mid, hmid_b⟩ : PairIdx N) =
          PairIdx.adjOfNat (a.1 + (n + 1)) (by omega) := by ext <;> simp [mid]; omega
      have hplus : (⟨b, mid, hmid_b⟩ : PairIdx N).oplus ⟨mid, a, ha_mid⟩ rfl =
          ⟨b, a, hab⟩ := by ext <;> simp
      rw [← hplus, ← hz ⟨b, mid, hmid_b⟩ ⟨mid, a, ha_mid⟩ rfl, hp_hi,
        isDiffConsistent_pair_eq_sum_fin hz (n + 1) a mid ha_mid (by simp [mid])]
      conv_rhs => rw [Fin.sum_univ_castSucc]
      rw [add_comm]; congr 1

/-- Telescoping representation of a difference-consistent family along adjacent pairs. -/
theorem isDiffConsistent_telescoping {N : ℕ} {V : Type*} [AddCommMonoid V]
    {z : PairIdx N → V} (hz : IsDiffConsistent z) (i : PairIdx N) :
    z i = ∑ k : Fin (i.hi.1 - i.lo.1),
      z (PairIdx.adjOfNat (i.lo.1 + k.1) (by have := i.hi.isLt; have := k.isLt; omega)) := by
  have hi : i = ⟨i.hi, i.lo, i.lo_lt_hi⟩ := by ext <;> rfl
  conv_lhs => rw [hi]
  exact isDiffConsistent_pair_eq_sum_fin hz (i.hi.1 - i.lo.1) i.lo i.hi i.lo_lt_hi rfl

/-- Telescoping representation of a difference-consistent family over `Finset.Ico i.lo.1 i.hi.1`. -/
theorem isDiffConsistent_telescoping_Ico {N : ℕ} {V : Type*} [AddCommMonoid V]
    {z : PairIdx N → V} (hz : IsDiffConsistent z) (i : PairIdx N) :
    z i = ∑ k : {x : ℕ // x ∈ Finset.Ico i.lo.1 i.hi.1}, z (PairIdx.adjOfNat k.1
      (by have := (Finset.mem_Ico.mp k.2).2; have := i.hi.isLt; omega)) := by
  rw [isDiffConsistent_telescoping hz i]; symm
  refine Finset.sum_bij (fun k _ ↦ ⟨k.1 - i.lo.1, by have hk := Finset.mem_Ico.mp k.2; omega⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun x _ y _ h ↦ Subtype.ext (by
      have hx := Finset.mem_Ico.mp x.2; have hy := Finset.mem_Ico.mp y.2
      have hv := Fin.mk.inj h; omega))
    (fun b _ ↦ ⟨⟨i.lo.1 + b.1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩, Finset.mem_univ _,
      Fin.ext (by dsimp; omega)⟩)
    (fun x _ ↦ by
      have hx := Finset.mem_Ico.mp x.2
      exact congrArg z (PairIdx.ext (Fin.ext (by simp; omega)) (Fin.ext (by simp; omega))))

/-- Telescoping extension of `v : Fin (N - 1) → V` to `PairIdx N → V`. -/
def telescopingExtend {N : ℕ} {V : Type*} [AddCommMonoid V]
    (v : Fin (N - 1) → V) (i : PairIdx N) : V :=
  ∑ k : Fin (i.hi.1 - i.lo.1), v ⟨i.lo.1 + k.1, by have := i.hi.isLt; have := k.isLt; omega⟩

/-- Defining formula for `telescopingExtend`. -/
theorem telescopingExtend_def {N : ℕ} {V : Type*} [AddCommMonoid V]
    (v : Fin (N - 1) → V) (i : PairIdx N) : telescopingExtend v i =
      ∑ k : Fin (i.hi.1 - i.lo.1),
        v ⟨i.lo.1 + k.1, by have := i.hi.isLt; have := k.isLt; omega⟩ := rfl

@[simp] theorem telescopingExtend_adj {N : ℕ} {V : Type*} [AddCommMonoid V]
    (v : Fin (N - 1) → V) (k : Fin (N - 1)) : telescopingExtend v (PairIdx.adj k) = v k := by
  rw [telescopingExtend_def]
  rw [sum_fin_congr (by simp : (PairIdx.adj k).hi.1 - (PairIdx.adj k).lo.1 = 1) _
    (fun _ : Fin 1 ↦ v k) (fun a b _ ↦ congrArg v (Fin.ext (by simp; have := b.isLt; omega))),
    Fin.sum_univ_one]

/-- `telescopingExtend v` is difference-consistent for every `v : Fin (N - 1) → V`. -/
theorem isDiffConsistent_telescopingExtend {N : ℕ} {V : Type*} [AddCommMonoid V]
    (v : Fin (N - 1) → V) : IsDiffConsistent (telescopingExtend v) := by
  intro i j h; rw [telescopingExtend_def, telescopingExtend_def, telescopingExtend_def]
  have hlo_j := j.lo_lt_hi; have hlo_i := i.lo_lt_hi
  have h_eq : j.hi.1 = i.lo.1 := congrArg Fin.val h.symm
  have hlen : (i.oplus j h).hi.1 - (i.oplus j h).lo.1 = (j.hi.1 - j.lo.1) + (i.hi.1 - i.lo.1) := by
    simp; omega
  let f : Fin ((j.hi.1 - j.lo.1) + (i.hi.1 - i.lo.1)) → V :=
    fun t ↦ v ⟨(i.oplus j h).lo.1 + t.1, by have := i.hi.isLt; have := t.isLt; simp at *; omega⟩
  rw [sum_fin_congr hlen _ f (fun a b hab ↦ congrArg v (Fin.ext (by simp [hab]))),
    Fin.sum_univ_add, add_comm]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ congrArg v (Fin.ext (by simp; omega))

/-- A difference-consistent family is recovered by `telescopingExtend` on adjacent pairs. -/
theorem eq_telescopingExtend_of_isDiffConsistent {N : ℕ} {V : Type*} [AddCommMonoid V]
    {z : PairIdx N → V} (hz : IsDiffConsistent z) :
    z = telescopingExtend (fun k ↦ z (PairIdx.adj k)) := by
  ext i; rw [isDiffConsistent_telescoping hz i, telescopingExtend_def]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [PairIdx.adjOfNat_eq_adj]

/-- The `R`-linear map sending `v : Fin (N - 1) → V` to `telescopingExtend v`. -/
def telescopingExtendLM (N : ℕ) (R V : Type*) [Semiring R] [AddCommMonoid V] [Module R V] :
    (Fin (N - 1) → V) →ₗ[R] (PairIdx N → V) where
  toFun := telescopingExtend
  map_add' _ _ := by ext; simp [telescopingExtend_def, Finset.sum_add_distrib]
  map_smul' _ _ := by ext; simp [telescopingExtend_def, Finset.smul_sum]

@[simp] theorem telescopingExtendLM_apply (N : ℕ) (R V : Type*) [Semiring R] [AddCommMonoid V]
    [Module R V] (v : Fin (N - 1) → V) :
    telescopingExtendLM N R V v = telescopingExtend v := rfl

/-- The subspace $\delta E^N$ of adjacent-pair restrictions of difference-consistent families. -/
def deltaSpace (N d : ℕ) : Submodule ℝ (Fin (N - 1) → EuclideanSpace ℝ (Fin d)) where
  carrier := {v | ∃ z : PairIdx N → EuclideanSpace ℝ (Fin d),
    IsDiffConsistent z ∧ ∀ k : Fin (N - 1), z (PairIdx.adj k) = v k}
  add_mem' := fun ⟨zu, hzu, hu⟩ ⟨zv, hzv, hv⟩ ↦
    ⟨zu + zv, hzu.add hzv, fun k ↦ by simp [hu k, hv k]⟩
  zero_mem' := ⟨0, IsDiffConsistent.zero, fun _ ↦ rfl⟩
  smul_mem' := fun c _ ⟨zu, hzu, hu⟩ ↦ ⟨c • zu, hzu.smul c, fun k ↦ by simp [hu k]⟩

/-- Defining membership characterization of `deltaSpace`. -/
theorem deltaSpace_def (N d : ℕ) (v : Fin (N - 1) → EuclideanSpace ℝ (Fin d)) :
    v ∈ deltaSpace N d ↔ ∃ z : PairIdx N → EuclideanSpace ℝ (Fin d),
      IsDiffConsistent z ∧ ∀ k : Fin (N - 1), z (PairIdx.adj k) = v k := Iff.rfl

/-- Membership characterization of `deltaSpace N d`. -/
theorem mem_deltaSpace_iff (N d : ℕ) (v : Fin (N - 1) → EuclideanSpace ℝ (Fin d)) :
    v ∈ deltaSpace N d ↔ ∃ z : PairIdx N → EuclideanSpace ℝ (Fin d),
      IsDiffConsistent z ∧ ∀ k : Fin (N - 1), z (PairIdx.adj k) = v k := Iff.rfl

/-- Every adjacent-pair tuple lies in `deltaSpace N d` via `telescopingExtend`. -/
@[simp] theorem deltaSpace_eq_top (N d : ℕ) : deltaSpace N d = ⊤ := by
  rw [Submodule.eq_top_iff']
  exact fun v ↦ ⟨telescopingExtend v, isDiffConsistent_telescopingExtend v, telescopingExtend_adj v⟩

/-- Linear isomorphism between `deltaSpace N d` and `Fin (N - 1) → EuclideanSpace ℝ (Fin d)`. -/
noncomputable def deltaSpaceEquiv (N d : ℕ) :
    deltaSpace N d ≃ₗ[ℝ] (Fin (N - 1) → EuclideanSpace ℝ (Fin d)) where
  toFun x := x.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := ⟨v, ⟨telescopingExtend v, isDiffConsistent_telescopingExtend v,
    telescopingExtend_adj v⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := rfl

@[simp] theorem deltaSpaceEquiv_apply (N d : ℕ) (x : deltaSpace N d) :
    deltaSpaceEquiv N d x = x.1 := rfl
@[simp] theorem deltaSpaceEquiv_symm_apply (N d : ℕ) (v : Fin (N - 1) → EuclideanSpace ℝ (Fin d)) :
    ((deltaSpaceEquiv N d).symm v : Fin (N - 1) → EuclideanSpace ℝ (Fin d)) = v := rfl

/-- For `N ≤ 2`, every family `z : PairIdx N → V` is vacuously difference-consistent. -/
theorem isDiffConsistent_of_two {N : ℕ} (hN : N ≤ 2) {V : Type*} [Add V] (z : PairIdx N → V) :
    IsDiffConsistent z := by
  intro i j h
  exfalso
  have hi := i.lo_lt_hi
  have hj := j.lo_lt_hi
  have hlt := i.hi.isLt
  have hval : j.hi.1 = i.lo.1 := congrArg Fin.val h.symm
  omega

/-- Normalized pairwise differences `(Real.sqrt 2)⁻¹ • (z i.hi - z i.lo)` are
difference-consistent. -/
theorem isDiffConsistent_relDiff {N : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (z : Fin N → V) :
    IsDiffConsistent (fun i : PairIdx N ↦ (Real.sqrt 2)⁻¹ • (z i.hi - z i.lo)) := by
  intro i j h; simp [← smul_add, h]

end DiffConsistency

section Matrices

/-- The $N \times N$ unnormalized difference-and-sum matrix $\mathsf{Q}$. -/
def qMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if i.1 + 1 = N then 1 else if j.1 = i.1 then -1 else if j.1 = i.1 + 1 then 1 else 0

/-- Defining entry formula for `qMatrix`. -/
theorem qMatrix_def (N : ℕ) (i j : Fin N) :
    qMatrix N i j =
      if i.1 + 1 = N then 1 else if j.1 = i.1 then -1 else if j.1 = i.1 + 1 then 1 else 0 := rfl

@[simp] theorem qMatrix_apply_last_row {N : ℕ} {i j : Fin N} (hi : i.1 + 1 = N) :
    qMatrix N i j = 1 := by simp [qMatrix, hi]
@[simp] theorem qMatrix_apply_diag {N : ℕ} {i : Fin N} (hi : i.1 + 1 < N) :
    qMatrix N i i = -1 := by simp [qMatrix, hi.ne]
@[simp] theorem qMatrix_apply_superdiag {N : ℕ} {i j : Fin N} (hi : i.1 + 1 < N)
    (hj : j.1 = i.1 + 1) : qMatrix N i j = 1 := by simp [qMatrix, hi.ne, hj]
@[simp] theorem qMatrix_apply_of_ne {N : ℕ} {i j : Fin N} (hi : i.1 + 1 < N) (hj1 : j.1 ≠ i.1)
    (hj2 : j.1 ≠ i.1 + 1) : qMatrix N i j = 0 := by simp [qMatrix, hi.ne, hj1, hj2]

/-- The $N \times N$ inverse matrix $\mathsf{M} = \mathsf{Q}^{-1}$. -/
noncomputable def mMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if j.1 + 1 = N then (1 : ℝ) / N
    else if i.1 ≤ j.1 then -((N : ℝ) - (j.1 + 1)) / N else ((j.1 : ℝ) + 1) / N

/-- Defining entry formula for `mMatrix`. -/
theorem mMatrix_def (N : ℕ) (i j : Fin N) :
    mMatrix N i j =
      if j.1 + 1 = N then (1 : ℝ) / N
      else if i.1 ≤ j.1 then -((N : ℝ) - (j.1 + 1)) / N else ((j.1 : ℝ) + 1) / N := rfl

@[simp] theorem mMatrix_apply_last_col {N : ℕ} {i j : Fin N} (hj : j.1 + 1 = N) :
    mMatrix N i j = (1 : ℝ) / N := by simp [mMatrix, hj]
@[simp] theorem mMatrix_apply_le {N : ℕ} {i j : Fin N} (hj : j.1 + 1 < N) (hij : i ≤ j) :
    mMatrix N i j = -((N : ℝ) - (j.1 + 1)) / N := by simp [mMatrix, hj.ne, hij]
@[simp] theorem mMatrix_apply_gt {N : ℕ} {i j : Fin N} (hj : j.1 + 1 < N) (hij : j < i) :
    mMatrix N i j = ((j.1 : ℝ) + 1) / N := by simp [mMatrix, hj.ne, not_le.mpr hij]

/-- The $N \times N$ relative-difference and center-of-mass transformation matrix $\mathsf{R}$. -/
noncomputable def diffCenterMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if i.1 + 1 = N then (1 : ℝ) / N
    else if j.1 = i.1 then -(Real.sqrt 2)⁻¹ else if j.1 = i.1 + 1 then (Real.sqrt 2)⁻¹ else 0

/-- Defining entry formula for `diffCenterMatrix`. -/
theorem diffCenterMatrix_def (N : ℕ) (i j : Fin N) :
    diffCenterMatrix N i j =
      if i.1 + 1 = N then (1 : ℝ) / N
      else if j.1 = i.1 then -(Real.sqrt 2)⁻¹
      else if j.1 = i.1 + 1 then (Real.sqrt 2)⁻¹ else 0 := rfl

@[simp] theorem diffCenterMatrix_apply_last_row {N : ℕ} {i j : Fin N} (hi : i.1 + 1 = N) :
    diffCenterMatrix N i j = (1 : ℝ) / N := by simp [diffCenterMatrix, hi]
@[simp] theorem diffCenterMatrix_apply_diag {N : ℕ} {i : Fin N} (hi : i.1 + 1 < N) :
    diffCenterMatrix N i i = -(Real.sqrt 2)⁻¹ := by simp [diffCenterMatrix, hi.ne]
@[simp] theorem diffCenterMatrix_apply_superdiag {N : ℕ} {i j : Fin N} (hi : i.1 + 1 < N)
    (hj : j.1 = i.1 + 1) : diffCenterMatrix N i j = (Real.sqrt 2)⁻¹ := by
  simp [diffCenterMatrix, hi.ne, hj]
@[simp] theorem diffCenterMatrix_apply_of_ne {N : ℕ} {i j : Fin N} (hi : i.1 + 1 < N)
    (hj1 : j.1 ≠ i.1) (hj2 : j.1 ≠ i.1 + 1) : diffCenterMatrix N i j = 0 := by
  simp [diffCenterMatrix, hi.ne, hj1, hj2]

/-- The $N \times N$ explicit inverse matrix $\mathsf{R}^{-1}$. -/
noncomputable def diffCenterInvMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if j.1 + 1 = N then 1
    else if i.1 ≤ j.1 then -Real.sqrt 2 * ((N : ℝ) - (j.1 + 1)) / N
    else Real.sqrt 2 * ((j.1 : ℝ) + 1) / N

/-- Defining entry formula for `diffCenterInvMatrix`. -/
theorem diffCenterInvMatrix_def (N : ℕ) (i j : Fin N) :
    diffCenterInvMatrix N i j =
      if j.1 + 1 = N then 1
      else if i.1 ≤ j.1 then -Real.sqrt 2 * ((N : ℝ) - (j.1 + 1)) / N
      else Real.sqrt 2 * ((j.1 : ℝ) + 1) / N := rfl

@[simp] theorem diffCenterInvMatrix_apply_last_col {N : ℕ} {i j : Fin N} (hj : j.1 + 1 = N) :
    diffCenterInvMatrix N i j = 1 := by simp [diffCenterInvMatrix, hj]
@[simp] theorem diffCenterInvMatrix_apply_le {N : ℕ} {i j : Fin N} (hj : j.1 + 1 < N)
    (hij : i ≤ j) : diffCenterInvMatrix N i j = -Real.sqrt 2 * ((N : ℝ) - (j.1 + 1)) / N := by
  simp [diffCenterInvMatrix, hj.ne, hij]
@[simp] theorem diffCenterInvMatrix_apply_gt {N : ℕ} {i j : Fin N} (hj : j.1 + 1 < N)
    (hij : j < i) : diffCenterInvMatrix N i j = Real.sqrt 2 * ((j.1 : ℝ) + 1) / N := by
  simp [diffCenterInvMatrix, hj.ne, not_le.mpr hij]

/-- The matrix identity $\mathsf{Q} \mathsf{M} = I_N$ verified across all five index cases. -/
theorem qMatrix_mul_mMatrix (N : ℕ) : qMatrix N * mMatrix N = 1 := by
  ext i j
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr i.pos.ne'
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hi : i.1 + 1 = N
  · rw [Finset.sum_congr rfl fun k _ ↦ by rw [qMatrix_apply_last_row hi, one_mul]]
    by_cases hj : j.1 + 1 = N
    · simp [Fin.ext (by omega : i.1 = j.1), hj, hN]
    · have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
      have hj_lt : j.1 + 1 < N := by have := j.isLt; omega
      have hlen : (j.1 + 1) + (N - (j.1 + 1)) = N := by omega
      rw [← sum_fin_congr hlen (fun k : Fin ((j.1 + 1) + (N - (j.1 + 1))) ↦
          mMatrix N ⟨k.1, by omega⟩ j) (fun k : Fin N ↦ mMatrix N k j)
          (fun a b hab ↦ congrArg (fun r ↦ mMatrix N r j) (Fin.ext hab)), Fin.sum_univ_add]
      have hs1 : ∀ k : Fin (j.1 + 1), mMatrix N ⟨(Fin.castAdd (N - (j.1 + 1)) k).1, by omega⟩ j =
          -((N : ℝ) - (j.1 + 1)) / N :=
        fun k ↦ mMatrix_apply_le hj_lt (Fin.le_def.mpr (by simp; have := k.isLt; omega))
      have hs2 : ∀ k : Fin (N - (j.1 + 1)), mMatrix N ⟨(Fin.natAdd (j.1 + 1) k).1, by omega⟩ j =
          ((j.1 : ℝ) + 1) / N := fun k ↦ mMatrix_apply_gt hj_lt (Fin.lt_def.mpr (by simp; omega))
      simp_rw [hs1, hs2]; simp [hij, Nat.cast_sub (by omega : j.1 + 1 ≤ N), Nat.cast_add]; ring
  · have hi_lt : i.1 + 1 < N := by have := i.isLt; omega
    let i1 : Fin N := ⟨i.1 + 1, hi_lt⟩
    rw [sum_fin_erase_two i i1 (Fin.ne_of_val_ne (by simp [i1])) _
      (fun k hk1 hk2 ↦ by rw [qMatrix_apply_of_ne hi_lt (Fin.val_ne_of_ne hk1)
        (Fin.val_ne_of_ne hk2), zero_mul]),
      qMatrix_apply_diag hi_lt, qMatrix_apply_superdiag hi_lt (by simp [i1]), neg_one_mul, one_mul]
    by_cases hj : j.1 + 1 = N
    · simp [Fin.ne_of_val_ne (by omega : i.1 ≠ j.1), hj]
    · have hj_lt : j.1 + 1 < N := by have := j.isLt; omega
      rcases lt_trichotomy i.1 j.1 with hij_lt | hij_eq | hij_gt
      · simp [Fin.ne_of_lt hij_lt, hj_lt, Fin.le_def.mpr hij_lt.le,
          Fin.le_def.mpr (by simp [i1]; omega : i1.1 ≤ j.1)]
      · have hij : i = j := Fin.ext hij_eq
        have hlt : j < i1 := Fin.lt_def.mpr (by simp [i1, hij_eq])
        simp only [hij, ite_true, mMatrix_apply_le hj_lt le_rfl, mMatrix_apply_gt hj_lt hlt]
        field_simp; ring
      · simp [Fin.ne_of_gt hij_gt, hj_lt, Fin.lt_def.mpr hij_gt,
          Fin.lt_def.mpr (by simp [i1]; omega : j.1 < i1.1)]

/-- The matrix identity $\mathsf{M} \mathsf{Q} = I_N$. -/
theorem mMatrix_mul_qMatrix (N : ℕ) : mMatrix N * qMatrix N = 1 :=
  mul_eq_one_comm.mp (qMatrix_mul_mMatrix N)

/-- Factorization of `diffCenterMatrix N` as `diagonal d * qMatrix N`. -/
theorem diffCenterMatrix_eq_diagonal_mul_qMatrix (N : ℕ) :
    diffCenterMatrix N = Matrix.diagonal
      (fun i : Fin N ↦ if i.1 + 1 = N then (1 : ℝ) / N else (Real.sqrt 2)⁻¹) * qMatrix N := by
  ext i j; rw [Matrix.diagonal_mul, diffCenterMatrix_def, qMatrix_def]; split_ifs <;> ring

/-- Factorization of `diffCenterInvMatrix N` as `mMatrix N * diagonal d`. -/
theorem diffCenterInvMatrix_eq_mMatrix_mul_diagonal (N : ℕ) :
    diffCenterInvMatrix N = mMatrix N *
      Matrix.diagonal (fun j : Fin N ↦ if j.1 + 1 = N then (N : ℝ) else Real.sqrt 2) := by
  ext i j; rw [Matrix.mul_diagonal, diffCenterInvMatrix_def, mMatrix_def]
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.pos.ne'
  split_ifs <;> field_simp

/-- The matrix identity $\mathsf{R} \mathsf{R}^{-1} = I_N$. -/
theorem diffCenterMatrix_mul_diffCenterInvMatrix (N : ℕ) :
    diffCenterMatrix N * diffCenterInvMatrix N = 1 := by
  rw [diffCenterMatrix_eq_diagonal_mul_qMatrix, diffCenterInvMatrix_eq_mMatrix_mul_diagonal,
    Matrix.mul_assoc, ← Matrix.mul_assoc (qMatrix N) (mMatrix N), qMatrix_mul_mMatrix,
    Matrix.one_mul, Matrix.diagonal_mul_diagonal]
  ext i j; rw [Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with hij _
  · simp [Nat.cast_ne_zero.mpr i.pos.ne']
  · simp
  · rfl

/-- The matrix identity $\mathsf{R}^{-1} \mathsf{R} = I_N$. -/
theorem diffCenterInvMatrix_mul_diffCenterMatrix (N : ℕ) :
    diffCenterInvMatrix N * diffCenterMatrix N = 1 :=
  mul_eq_one_comm.mp (diffCenterMatrix_mul_diffCenterInvMatrix N)

end Matrices

section LinearTransform

/-- The linear map taking `N` particle positions to normalized relative differences. -/
noncomputable def relDiffMap (N d : ℕ) :
    (Fin N → EuclideanSpace ℝ (Fin d)) →ₗ[ℝ] (PairIdx N → EuclideanSpace ℝ (Fin d)) where
  toFun z i := (Real.sqrt 2)⁻¹ • (z i.hi - z i.lo)
  map_add' _ _ := by ext i : 1; simp [smul_add, add_sub_add_comm]
  map_smul' c _ := by ext i : 1; simp [smul_sub, smul_comm c]

@[simp] theorem relDiffMap_apply (N d : ℕ) (z : Fin N → EuclideanSpace ℝ (Fin d))
    (i : PairIdx N) : relDiffMap N d z i = (Real.sqrt 2)⁻¹ • (z i.hi - z i.lo) := rfl

/-- A pair-indexed family lies in the range of `relDiffMap N d` iff it is difference-consistent. -/
theorem mem_range_relDiffMap_iff {N d : ℕ} (zRel : PairIdx N → EuclideanSpace ℝ (Fin d)) :
    zRel ∈ Set.range (relDiffMap N d) ↔ IsDiffConsistent zRel := by
  constructor
  · rintro ⟨z, rfl⟩ i j h; simp [relDiffMap_apply, ← smul_add, h]
  · intro hz
    refine ⟨fun a : Fin N ↦ Real.sqrt 2 • ∑ k : Fin a.1,
        zRel (PairIdx.adj ⟨k.1, by have := a.isLt; have := k.isLt; omega⟩), ?_⟩
    ext i : 1
    rw [relDiffMap_apply, ← smul_sub, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    have hhi : i.hi.1 = i.lo.1 + (i.hi.1 - i.lo.1) := by have := i.lo_lt_hi; omega
    let g : Fin (i.lo.1 + (i.hi.1 - i.lo.1)) → EuclideanSpace ℝ (Fin d) :=
      fun k ↦ zRel (PairIdx.adj ⟨k.1, by have := i.hi.isLt; have := k.isLt; omega⟩)
    have hsplit : ∑ k : Fin i.hi.1,
          zRel (PairIdx.adj ⟨k.1, by have := i.hi.isLt; have := k.isLt; omega⟩) =
        ∑ k : Fin i.lo.1, zRel (PairIdx.adj ⟨k.1, by have := i.lo.isLt; have := k.isLt; omega⟩) +
        ∑ k : Fin (i.hi.1 - i.lo.1),
          zRel (PairIdx.adjOfNat (i.lo.1 + k.1) (by have := i.hi.isLt; have := k.isLt; omega)) := by
      rw [sum_fin_congr hhi _ g (fun a b hab ↦ by congr 1; ext <;> simp [hab]), Fin.sum_univ_add]
      congr 1
    rw [hsplit, add_sub_cancel_left, ← isDiffConsistent_telescoping hz i]

/-- For `1 ≤ N` and `1 ≤ d`, `relDiffMap N d` has nontrivial kernel. -/
theorem relDiffMap_not_injective {N d : ℕ} (hN : 1 ≤ N) (hd : 1 ≤ d) :
    LinearMap.ker (relDiffMap N d) ≠ ⊥ := by
  intro hker
  let z : Fin N → EuclideanSpace ℝ (Fin d) := fun _ ↦ EuclideanSpace.single ⟨0, hd⟩ 1
  have hz_ker : z ∈ LinearMap.ker (relDiffMap N d) := by rw [LinearMap.mem_ker]; ext i : 1; simp [z]
  rw [hker, Submodule.mem_bot] at hz_ker
  have h0 : z ⟨0, hN⟩ ⟨0, hd⟩ = 0 := by rw [hz_ker]; rfl
  simp [z] at h0

/-- For `3 ≤ N` and `1 ≤ d`, `relDiffMap N d` is not surjective. -/
theorem relDiffMap_not_surjective {N d : ℕ} (hN : 3 ≤ N) (hd : 1 ≤ d) :
    LinearMap.range (relDiffMap N d) ≠ ⊤ := by
  intro hrange
  let zRel : PairIdx N → EuclideanSpace ℝ (Fin d) := fun _ ↦ EuclideanSpace.single ⟨0, hd⟩ 1
  have hmem : zRel ∈ Set.range (relDiffMap N d) := by
    change zRel ∈ (LinearMap.range (relDiffMap N d) : Set _); rw [hrange]; trivial
  have h10 := (mem_range_relDiffMap_iff zRel).mp hmem
    (PairIdx.adjOfNat 1 hN) (PairIdx.adjOfNat 0 (by omega)) rfl
  simpa [zRel] using congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, hd⟩) h10

/-- When `N = 3`, `PairIdx 3` has cardinality `3`, while `relDiffMap 3 d` fails to be bijective
whenever `1 ≤ d`. -/
theorem relDiffMap_three_card_and_not_bijective {d : ℕ} (hd : 1 ≤ d) :
    Fintype.card (PairIdx 3) = 3 ∧ ¬ Function.Bijective (relDiffMap 3 d) :=
  ⟨by simp, fun hbij ↦ relDiffMap_not_surjective (N := 3) le_rfl hd
    (LinearMap.range_eq_top.mpr hbij.2)⟩

/-- For `4 ≤ N`, the system `relDiffMap` has strictly more pair equations than particles. -/
theorem card_lt_card_pairIdx_of_four_le {N : ℕ} (hN : 4 ≤ N) :
    N < Fintype.card (PairIdx N) := by
  rw [card_pairIdx, Nat.choose_two_right, ← Nat.succ_le_iff]
  refine (Nat.le_div_iff_mul_le (by norm_num)).mpr ?_
  have h3 : 3 ≤ N - 1 := by omega
  nlinarith

/-- Reconstruction of `N` vectors in `V` from `N - 1` normalized adjacent differences `u` and a
mean vector `s` via $\mathsf{R}^{-1}$. -/
noncomputable def invVec {N : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (u : Fin (N - 1) → V) (s : V) (i : Fin N) : V :=
  (∑ k : Fin (N - 1), diffCenterInvMatrix N i ⟨k.1, by have := k.isLt; omega⟩ • u k) + s

/-- Defining evaluation formula for `invVec`. -/
theorem invVec_apply {N : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (u : Fin (N - 1) → V) (s : V) (i : Fin N) :
    invVec u s i =
      (∑ k : Fin (N - 1), diffCenterInvMatrix N i ⟨k.1, by have := k.isLt; omega⟩ • u k) + s :=
  rfl

private lemma invVec_eq_sum_diffCenterInvMatrix {N : ℕ} (hN : 1 ≤ N) {V : Type*}
    [AddCommGroup V] [Module ℝ V] (u : Fin (N - 1) → V) (s : V) (i : Fin N) :
    invVec u s i = ∑ j : Fin N, diffCenterInvMatrix N i j •
      (if h : j.1 < N - 1 then u ⟨j.1, h⟩ else s) := by
  have hN1 : (N - 1) + 1 = N := by omega
  let f : Fin ((N - 1) + 1) → V := fun j ↦ diffCenterInvMatrix N i ⟨j.1, by omega⟩ •
    (if h : j.1 < N - 1 then u ⟨j.1, h⟩ else s)
  have hcast : ∑ j : Fin ((N - 1) + 1), f j = ∑ j : Fin N, diffCenterInvMatrix N i j •
      (if h : j.1 < N - 1 then u ⟨j.1, h⟩ else s) :=
    sum_fin_congr hN1 f _ (fun a b hab ↦ by
      dsimp only [f]; congr 1
      · exact congrArg (diffCenterInvMatrix N i) (Fin.ext hab)
      · split_ifs <;> first | (exfalso; omega) | (congr 1; exact Fin.ext hab) | rfl)
  rw [invVec_apply, ← hcast, Fin.sum_univ_castSucc]
  congr 1
  · exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [f]; simp [k.isLt]
  · dsimp only [f]; simp only [Fin.val_last]
    split_ifs with hc
    · exfalso; omega
    · rw [diffCenterInvMatrix_apply_last_col (j := ⟨N - 1, by omega⟩) (by simp; omega), one_smul]

private lemma sum_diffCenterMatrix_smul_invVec {N : ℕ} (hN : 1 ≤ N) {V : Type*}
    [AddCommGroup V] [Module ℝ V] (u : Fin (N - 1) → V) (s : V) (m : Fin N) :
    ∑ i : Fin N, diffCenterMatrix N m i • invVec u s i =
      if h : m.1 < N - 1 then u ⟨m.1, h⟩ else s := by
  simp_rw [invVec_eq_sum_diffCenterInvMatrix hN u s, sum_matrix_smul_mul,
    diffCenterMatrix_mul_diffCenterInvMatrix, Matrix.one_apply, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private lemma sum_diffCenterMatrix_row_eq_relDiff {N : ℕ} {V : Type*} [AddCommGroup V]
    [Module ℝ V] (x : Fin N → V) {m : Fin N} (hm : m.1 + 1 < N) :
    ∑ i : Fin N, diffCenterMatrix N m i • x i = (Real.sqrt 2)⁻¹ • (x ⟨m.1 + 1, hm⟩ - x m) := by
  let m1 : Fin N := ⟨m.1 + 1, hm⟩
  rw [sum_fin_erase_two m m1 (Fin.ne_of_val_ne (by simp [m1])) _
    (fun i hi1 hi2 ↦ by rw [diffCenterMatrix_apply_of_ne hm (Fin.val_ne_of_ne hi1)
      (Fin.val_ne_of_ne hi2), zero_smul]),
    diffCenterMatrix_apply_diag hm, diffCenterMatrix_apply_superdiag hm (by simp [m1]),
    neg_smul, smul_sub]
  abel

/-- Taking normalized adjacent differences of `invVec u s` recovers `u`. -/
theorem relDiff_invVec {N : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (u : Fin (N - 1) → V) (s : V) (k : Fin (N - 1)) :
    (Real.sqrt 2)⁻¹ • (invVec u s ⟨k.1 + 1, by have := k.isLt; omega⟩ -
      invVec u s ⟨k.1, by have := k.isLt; omega⟩) = u k := by
  have hN : 1 ≤ N := by have := k.isLt; omega
  let m : Fin N := ⟨k.1, by have := k.isLt; omega⟩
  have hm : m.1 + 1 < N := by simp [m]; have := k.isLt; omega
  change (Real.sqrt 2)⁻¹ • (invVec u s ⟨m.1 + 1, hm⟩ - invVec u s m) = u k
  rw [← sum_diffCenterMatrix_row_eq_relDiff (invVec u s) hm,
    sum_diffCenterMatrix_smul_invVec hN u s m]; simp [m, k.isLt]

/-- The mean of `invVec u s` recovers `s` whenever `1 ≤ N`. -/
theorem mean_invVec {N : ℕ} (hN : 1 ≤ N) {V : Type*} [AddCommGroup V] [Module ℝ V]
    (u : Fin (N - 1) → V) (s : V) : (N : ℝ)⁻¹ • ∑ i : Fin N, invVec u s i = s := by
  let last : Fin N := ⟨N - 1, by omega⟩
  have hcalc : ∑ i : Fin N, diffCenterMatrix N last i • invVec u s i =
      (N : ℝ)⁻¹ • ∑ i : Fin N, invVec u s i := by
    simp_rw [diffCenterMatrix_apply_last_row (by simp [last]; omega : last.1 + 1 = N), one_div,
      Finset.smul_sum]
  rw [← hcalc, sum_diffCenterMatrix_smul_invVec hN u s last]; simp [last]

/-- Any `z : Fin N → V` (`1 ≤ N`) is recovered by `invVec` from adjacent differences and mean. -/
theorem invVec_relDiff_mean {N : ℕ} (hN : 1 ≤ N) {V : Type*} [AddCommGroup V] [Module ℝ V]
    (z : Fin N → V) :
    invVec (fun k : Fin (N - 1) ↦ (Real.sqrt 2)⁻¹ •
      (z ⟨k.1 + 1, by have := k.isLt; omega⟩ - z ⟨k.1, by have := k.isLt; omega⟩))
      ((N : ℝ)⁻¹ • ∑ i : Fin N, z i) = z := by
  ext i; rw [invVec_eq_sum_diffCenterInvMatrix hN]
  have hrow : ∀ j : Fin N,
      (if h : j.1 < N - 1 then (Real.sqrt 2)⁻¹ • (z ⟨j.1 + 1, by omega⟩ - z ⟨j.1, by omega⟩)
        else (N : ℝ)⁻¹ • ∑ r : Fin N, z r) = ∑ r : Fin N, diffCenterMatrix N j r • z r := by
    intro j; split_ifs with hj
    · exact (sum_diffCenterMatrix_row_eq_relDiff z (by omega)).symm
    · simp [diffCenterMatrix_apply_last_row (by have := j.isLt; omega : j.1 + 1 = N), one_div,
        Finset.smul_sum]
  simp_rw [hrow, sum_matrix_smul_mul, diffCenterInvMatrix_mul_diffCenterMatrix, Matrix.one_apply,
    ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- Taking normalized pairwise differences of `invVec (fun k ↦ zRel (PairIdx.adj k)) s`
recovers a difference-consistent family `zRel` on every `i : PairIdx N`. -/
theorem relDiff_invVec_of_isDiffConsistent {N : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    {zRel : PairIdx N → V} (hz : IsDiffConsistent zRel) (s : V) (i : PairIdx N) :
    (Real.sqrt 2)⁻¹ • (invVec (fun k : Fin (N - 1) ↦ zRel (PairIdx.adj k)) s i.hi -
      invVec (fun k : Fin (N - 1) ↦ zRel (PairIdx.adj k)) s i.lo) = zRel i := by
  have h1 : (fun j : PairIdx N ↦ (Real.sqrt 2)⁻¹ •
      (invVec (fun k : Fin (N - 1) ↦ zRel (PairIdx.adj k)) s j.hi -
        invVec (fun k : Fin (N - 1) ↦ zRel (PairIdx.adj k)) s j.lo)) =
      telescopingExtend (fun k ↦ zRel (PairIdx.adj k)) := by
    rw [eq_telescopingExtend_of_isDiffConsistent (isDiffConsistent_relDiff _)]
    congr 1; funext k; exact relDiff_invVec _ s k
  exact congrFun (h1.trans (eq_telescopingExtend_of_isDiffConsistent hz).symm) i

/-- A vector `z : Fin N → V` (`1 ≤ N`) equals `invVec u s` iff its normalized adjacent
differences equal `u` and its mean equals `s`. -/
theorem eq_invVec_iff {N : ℕ} (hN : 1 ≤ N) {V : Type*} [AddCommGroup V] [Module ℝ V]
    (z : Fin N → V) (u : Fin (N - 1) → V) (s : V) :
    z = invVec u s ↔
      (∀ k : Fin (N - 1), (Real.sqrt 2)⁻¹ •
        (z ⟨k.1 + 1, by have := k.isLt; omega⟩ - z ⟨k.1, by have := k.isLt; omega⟩) = u k) ∧
        (N : ℝ)⁻¹ • ∑ i : Fin N, z i = s := by
  constructor
  · rintro rfl; exact ⟨relDiff_invVec u s, mean_invVec hN u s⟩
  · rintro ⟨hu, hs⟩
    rw [← invVec_relDiff_mean hN z, show (fun k : Fin (N - 1) ↦ (Real.sqrt 2)⁻¹ •
      (z ⟨k.1 + 1, by have := k.isLt; omega⟩ -
        z ⟨k.1, by have := k.isLt; omega⟩)) = u from funext hu, hs]

/-- Linear isomorphism $(\mathbb{R}^d)^N \simeq \delta E^N \times \mathbb{R}^d$ via $\mathsf{R}$. -/
noncomputable def diffCenterEquiv {N : ℕ} (hN : 2 ≤ N) (d : ℕ) :
    (Fin N → EuclideanSpace ℝ (Fin d)) ≃ₗ[ℝ] (deltaSpace N d × EuclideanSpace ℝ (Fin d)) where
  toFun z :=
    (⟨fun k : Fin (N - 1) ↦ (Real.sqrt 2)⁻¹ •
        (z ⟨k.1 + 1, by have := k.isLt; omega⟩ - z ⟨k.1, by have := k.isLt; omega⟩),
      ⟨relDiffMap N d z, (mem_range_relDiffMap_iff _).mp ⟨z, rfl⟩, fun _ ↦ rfl⟩⟩,
      (N : ℝ)⁻¹ • ∑ i : Fin N, z i)
  map_add' _ _ := by ext <;> simp [smul_add, add_sub_add_comm, Finset.sum_add_distrib]
  map_smul' c _ := by ext <;> simp [smul_sub, smul_comm c, Finset.smul_sum]
  invFun p := invVec p.1.1 p.2
  left_inv z := invVec_relDiff_mean (by omega) z
  right_inv p := Prod.ext (Subtype.ext (funext (relDiff_invVec p.1.1 p.2)))
    (mean_invVec (by omega) p.1.1 p.2)

@[simp] theorem diffCenterEquiv_apply_fst_apply {N : ℕ} (hN : 2 ≤ N) (d : ℕ)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (k : Fin (N - 1)) :
    (diffCenterEquiv hN d z).1.1 k = (Real.sqrt 2)⁻¹ •
      (z ⟨k.1 + 1, by have := k.isLt; omega⟩ - z ⟨k.1, by have := k.isLt; omega⟩) := rfl
@[simp] theorem diffCenterEquiv_apply_snd {N : ℕ} (hN : 2 ≤ N) (d : ℕ)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) :
    (diffCenterEquiv hN d z).2 = (N : ℝ)⁻¹ • ∑ i : Fin N, z i := rfl
@[simp] theorem diffCenterEquiv_symm_apply {N : ℕ} (hN : 2 ≤ N) (d : ℕ)
    (p : deltaSpace N d × EuclideanSpace ℝ (Fin d)) :
    (diffCenterEquiv hN d).symm p = invVec p.1.1 p.2 := rfl

end LinearTransform

section DriftConversion

/-- For `p : PairIdx N → V`, `i ↦ - ∑ j, (pairVec i ⬝ᵥ pairVec j) • p j` is diff-consistent. -/
theorem lemma_dc {N : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V] (p : PairIdx N → V) :
    IsDiffConsistent (fun i ↦ - ∑ j : PairIdx N, (dotProduct (pairVec i) (pairVec j)) • p j) := by
  intro i j h; rw [← neg_add, ← Finset.sum_add_distrib]
  exact congrArg Neg.neg
    (Finset.sum_congr rfl fun k _ ↦ by rw [← add_smul, ← add_dotProduct, pairVec_oplus i j h])

private lemma sum_pairVec_mul_skew {N : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (J : Fin N → Fin N → V) (hJ : ∀ u v, u ≠ v → J v u = -J u v) (u : Fin N) :
    (∑ j : PairIdx N, pairVec j u • J j.hi j.lo) = ∑ v ∈ Finset.univ.erase u, J u v := by
  let S : Finset (PairIdx N) := Finset.univ.filter (fun j ↦ j.hi = u ∨ j.lo = u)
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun j _ hj ↦ by
    have hj' : j.hi ≠ u ∧ j.lo ≠ u := by simpa [S, not_or] using hj
    rw [pairVec_of_ne j hj'.1.symm hj'.2.symm, zero_smul])]
  symm
  refine Finset.sum_bij (fun v hv ↦ PairIdx.ofNe (Finset.ne_of_mem_erase hv).symm)
    (fun v hv ↦ ?_) (fun v₁ _ v₂ _ heq ↦ ?_) (fun j hj ↦ ?_) (fun v hv ↦ ?_)
  · simp only [S, Finset.mem_filter, Finset.mem_univ, PairIdx.ofNe_hi, PairIdx.ofNe_lo, true_and]
    rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hv).symm with h | h
    · exact Or.inr (min_eq_left h.le)
    · exact Or.inl (max_eq_left h.le)
  · have hmax : max u v₁ = max u v₂ := congrArg PairIdx.hi heq
    have hmin : min u v₁ = min u v₂ := congrArg PairIdx.lo heq
    simp only [max_def, min_def] at hmax hmin
    split_ifs at hmax hmin <;> simp only [Fin.ext_iff] at hmax hmin ⊢ <;> omega
  · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rcases hj with hhi | hlo
    · exact ⟨j.lo, Finset.mem_erase.mpr ⟨(j.lo_lt_hi.trans_eq hhi).ne, Finset.mem_univ _⟩,
        (ofNe_eq_iff _ j).mpr (Or.inl ⟨hhi.symm, rfl⟩)⟩
    · exact ⟨j.hi, Finset.mem_erase.mpr ⟨(hlo.symm.trans_lt j.lo_lt_hi).ne', Finset.mem_univ _⟩,
        (ofNe_eq_iff _ j).mpr (Or.inr ⟨hlo.symm, rfl⟩)⟩
  · have huv : u ≠ v := (Finset.ne_of_mem_erase hv).symm
    rcases lt_or_gt_of_ne huv with h | h
    · have hhi : (PairIdx.ofNe huv).hi = v := by simp [max_eq_right h.le]
      have hlo : (PairIdx.ofNe huv).lo = u := by simp [min_eq_left h.le]
      rw [show pairVec (PairIdx.ofNe huv) u = -1 by rw [pairVec_def, hhi, hlo]; simp [h.ne],
        hhi, hlo, neg_one_smul, hJ u v huv, neg_neg]
    · have hhi : (PairIdx.ofNe huv).hi = u := by simp [max_eq_left h.le]
      have hlo : (PairIdx.ofNe huv).lo = v := by simp [min_eq_right h.le]
      rw [show pairVec (PairIdx.ofNe huv) u = 1 by rw [pairVec_def, hhi]; simp, hhi, hlo, one_smul]

/-- Exact drift conversion between particle skew-symmetric sums and $\sigma$-coupled pair sums. -/
theorem sub_div_sqrtTwo_particleDriftSum {N : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (J : Fin N → Fin N → V) (hJ : ∀ u v, u ≠ v → J v u = -J u v) (i : PairIdx N) :
    (Real.sqrt 2)⁻¹ • ((- ∑ j₁ ∈ Finset.univ.erase i.hi, J i.hi j₁) -
        (- ∑ j₂ ∈ Finset.univ.erase i.lo, J i.lo j₂)) = - ∑ j : PairIdx N,
      (dotProduct (pairVec i) (pairVec j)) • ((Real.sqrt 2)⁻¹ • J j.hi j.lo) := by
  rw [← sum_pairVec_mul_skew J hJ i.hi, ← sum_pairVec_mul_skew J hJ i.lo]
  have hunscaled : (- ∑ j : PairIdx N, pairVec j i.hi • J j.hi j.lo) -
      (- ∑ j : PairIdx N, pairVec j i.lo • J j.hi j.lo) =
      - ∑ j : PairIdx N, (dotProduct (pairVec i) (pairVec j)) • J j.hi j.lo := by
    rw [sub_neg_eq_add, neg_add_eq_sub, ← neg_sub, ← Finset.sum_sub_distrib]
    exact congrArg Neg.neg
      (Finset.sum_congr rfl fun j _ ↦ by rw [← sub_smul, ← dotProduct_pairVec_eq])
  rw [hunscaled, smul_neg, Finset.smul_sum]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun j _ ↦ smul_comm _ _ _)

/-- Specialization of `sub_div_sqrtTwo_particleDriftSum` to symmetric weights `a u v = a v u`. -/
theorem sub_div_sqrtTwo_symmDriftSum {N : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (a : Fin N → Fin N → ℝ) (ha : ∀ u v, u ≠ v → a u v = a v u) (z : Fin N → V) (i : PairIdx N) :
    (Real.sqrt 2)⁻¹ • ((- ∑ j₁ ∈ Finset.univ.erase i.hi, a i.hi j₁ • (z i.hi - z j₁)) -
        (- ∑ j₂ ∈ Finset.univ.erase i.lo, a i.lo j₂ • (z i.lo - z j₂))) = - ∑ j : PairIdx N,
      (dotProduct (pairVec i) (pairVec j)) •
        (a j.hi j.lo • ((Real.sqrt 2)⁻¹ • (z j.hi - z j.lo))) := by
  have hJ : ∀ u v : Fin N, u ≠ v → a v u • (z v - z u) = -(a u v • (z u - z v)) :=
    fun u v huv ↦ by rw [ha u v huv, ← smul_neg, neg_sub]
  simpa only [smul_comm (Real.sqrt 2)⁻¹] using
    sub_div_sqrtTwo_particleDriftSum (fun u v ↦ a u v • (z u - z v)) hJ i

/-- Double sums of skew-symmetric off-diagonal interactions vanish identically. -/
theorem sum_skew_erase_eq_zero {N : ℕ} {V : Type*} [AddCommGroup V]
    (J : Fin N → Fin N → V) (hJ : ∀ u v, u ≠ v → J v u = -J u v) :
    (∑ k : Fin N, ∑ j ∈ Finset.univ.erase k, J k j) = 0 := by
  let S := (Finset.univ : Finset (Fin N × Fin N))
  let ltSet := S.filter (fun p ↦ p.1 < p.2)
  let gtSet := S.filter (fun p ↦ p.2 < p.1)
  have hsum : (∑ k : Fin N, ∑ j ∈ Finset.univ.erase k, J k j) =
      ∑ p ∈ S.filter (fun p ↦ p.1 ≠ p.2), J p.1 p.2 := by
    have hrow : ∀ k : Fin N, (∑ j ∈ Finset.univ.erase k, J k j) =
        ∑ j : Fin N, (if k ≠ j then J k j else 0) := fun k ↦ by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      exact Finset.sum_congr (by ext j; simp [ne_comm]) (fun _ _ ↦ rfl)
    simp_rw [hrow, ← Finset.sum_product']; rw [Finset.sum_filter]; simp [S]
  have hpart : S.filter (fun p ↦ p.1 ≠ p.2) = ltSet ∪ gtSet := by
    ext ⟨a, b⟩; simp only [S, ltSet, gtSet, Finset.mem_filter, Finset.mem_univ, Finset.mem_union,
      true_and, ne_iff_lt_or_gt]
  have hdisj : Disjoint ltSet gtSet := Finset.disjoint_left.mpr fun ⟨a, b⟩ h1 h2 ↦ by
    simp only [ltSet, gtSet, Finset.mem_filter, Finset.mem_univ, true_and, S] at h1 h2
    exact lt_asymm h1 h2
  have hgt : ∑ p ∈ gtSet, J p.1 p.2 = ∑ p ∈ ltSet, J p.2 p.1 :=
    Finset.sum_bij (fun p _ ↦ (p.2, p.1)) (fun p hp ↦ by simpa [ltSet, gtSet, S] using hp)
      (fun _ _ _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      (fun q hq ↦ ⟨(q.2, q.1), by simpa [ltSet, gtSet, S] using hq, rfl⟩) (fun _ _ ↦ rfl)
  rw [hsum, hpart, Finset.sum_union hdisj, hgt, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun p hp ↦ by
    rw [hJ p.1 p.2 (Finset.mem_filter.mp hp).2.ne, add_neg_cancel]

end DriftConversion

end Papers.arxiv_2401_17243
