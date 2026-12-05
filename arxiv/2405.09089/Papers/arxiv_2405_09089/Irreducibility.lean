module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: ['Hideto Nakashima'], "An example of
   homogeneous cones whose basic relative invariant has maximal degree", arXiv:2405.09089 (v1),
   https://arxiv.org/abs/2405.09089. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_09089.ConeProperties
public import Papers.arxiv_2405_09089.PolyDefs
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Sort

/-!
# Irreducibility of Ishi Homogeneous Cones

This module characterizes irreducibility of the homogeneous cone `S.cone` associated with an
Ishi system `S : IshiSystem r` (`0 < r`) via connectedness of its block adjacency graph
`S.blockGraph` (Nakashima, arXiv:2405.09089v1, Section 2), using standard Lean axioms only:

1. The block adjacency graph `IshiSystem.blockGraph` on `Fin r` with an edge between `j` and `k`
   when the off-diagonal space `V_{kj}` (or `V_{jk}`) has positive dimension.
2. The diagonal basis elements `IshiSystem.diagBasisElem`, closure characterization
   `mem_closure_cone_iff` (`x ∈ closure S.cone ↔ x.1.PosSemidef`), and the extreme-ray property
   of `S.diagBasisElem i` in `closure S.cone`.
3. The equivalence `IshiSystem.isIrreducibleHomogeneousCone_iff_connected`: `S.cone` is an
   irreducible homogeneous cone if and only if `S.blockGraph` is connected.
4. Corollaries for strictly positive off-diagonal dimensions and rank-3 irreducible cones.
-/

public section

namespace Papers.arxiv_2405_09089

open Matrix
open scoped BigOperators Matrix

namespace IshiSystem

variable {r : ℕ} (S : IshiSystem r)

/-! ### Section 1: Block Adjacency Graph -/

/-- The block adjacency graph of an Ishi system `S`: two blocks `j, k : Fin r` are adjacent
iff the corresponding off-diagonal subspace has positive dimension. -/
def blockGraph : SimpleGraph (Fin r) where
  Adj j k := (∃ h : j < k, 0 < S.dim k j h) ∨ (∃ h : k < j, 0 < S.dim j k h)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact lt_irrefl _ h⟩

/-- Adjacency characterization for `S.blockGraph`. -/
@[simp]
theorem blockGraph_adj_iff (j k : Fin r) :
    S.blockGraph.Adj j k ↔
      (∃ h : j < k, 0 < S.dim k j h) ∨ (∃ h : k < j, 0 < S.dim j k h) := by
  rfl

/-- Adjacency in `S.blockGraph` for `j < k`. -/
theorem blockGraph_adj_of_lt {j k : Fin r} (hjk : j < k) :
    S.blockGraph.Adj j k ↔ 0 < S.dim k j hjk := by
  rw [blockGraph_adj_iff]
  constructor
  · rintro (⟨_, hpos⟩ | ⟨hkj, _⟩)
    · exact hpos
    · exact (lt_asymm hjk hkj).elim
  · exact fun hpos => Or.inl ⟨hjk, hpos⟩

/-- Adjacency in `S.blockGraph` for `k < j`. -/
theorem blockGraph_adj_of_gt {j k : Fin r} (hkj : k < j) :
    S.blockGraph.Adj j k ↔ 0 < S.dim j k hkj := by
  rw [SimpleGraph.adj_comm, S.blockGraph_adj_of_lt hkj]

/-! ### Section 2: Diagonal Basis Elements, Cone Closure, and Extreme Rays -/

/-- The `i`-th diagonal basis element `E_i = diag(0, ..., I_{n_i}, ..., 0)` in `S.ambientSpace`. -/
def diagBasisElem (i : Fin r) : S.ambientSpace :=
  S.diagElem (Pi.single i 1)

/-- Definitional expansion of `S.diagBasisElem`. -/
theorem diagBasisElem_def (i : Fin r) :
    S.diagBasisElem i = S.diagElem (Pi.single i 1) := by
  rfl

/-- Diagonal entries of `S.diagBasisElem i`. -/
@[simp]
theorem diagVal_diagBasisElem (i j : Fin r) :
    S.diagVal (S.diagBasisElem i) j = if j = i then 1 else 0 := by
  rw [diagBasisElem_def, S.diagVal_diagElem, Pi.single_apply]

/-- Off-diagonal blocks of `S.diagBasisElem i` vanish. -/
@[simp]
theorem offBlock_diagBasisElem (i : Fin r) {k j : Fin r} (hjk : j < k) :
    S.offBlock (S.diagBasisElem i) hjk = 0 := by
  exact S.offBlock_diagElem (Pi.single i 1) hjk

/-- The diagonal basis elements are nonzero. -/
theorem diagBasisElem_ne_zero (i : Fin r) : S.diagBasisElem i ≠ 0 := by
  intro h0
  have h1 := congrArg (fun x => S.diagVal x i) h0
  simp at h1

private theorem diagVal_finset_sum {ι : Type*} (s : Finset ι) (f : ι → S.ambientSpace)
    (i : Fin r) : S.diagVal (∑ a ∈ s, f a) i = ∑ a ∈ s, S.diagVal (f a) i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem offBlock_finset_sum {ι : Type*} (s : Finset ι) (f : ι → S.ambientSpace)
    {k j : Fin r} (hjk : j < k) :
    S.offBlock (∑ a ∈ s, f a) hjk = ∑ a ∈ s, S.offBlock (f a) hjk := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- The diagonal basis elements sum to `S.idElem`. -/
theorem sum_diagBasisElem : ∑ i : Fin r, S.diagBasisElem i = S.idElem := by
  apply S.ambientSpace_ext
  · intro j
    rw [S.diagVal_finset_sum]
    simp
  · intro k j hjk
    rw [S.offBlock_finset_sum]
    simp

/-- An element of `S.ambientSpace` lies in `closure S.cone` iff its matrix is positive
semidefinite. -/
theorem mem_closure_cone_iff {x : S.ambientSpace} :
    x ∈ closure S.cone ↔ x.1.PosSemidef := by
  constructor
  · intro hx
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun w => ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      exact (S.mem_ambientSpace_iff.mp x.2).1
    · let f : S.ambientSpace →ₗ[ℝ] ℝ :=
        { toFun := fun y => w ⬝ᵥ y.1 *ᵥ w
          map_add' := fun y₁ y₂ => by
            change w ⬝ᵥ (y₁.1 + y₂.1) *ᵥ w = w ⬝ᵥ y₁.1 *ᵥ w + w ⬝ᵥ y₂.1 *ᵥ w
            rw [Matrix.add_mulVec, dotProduct_add]
          map_smul' := fun c y => by
            change w ⬝ᵥ (c • y.1) *ᵥ w = c * (w ⬝ᵥ y.1 *ᵥ w)
            rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] }
      have hclosed : IsClosed {y : S.ambientSpace | 0 ≤ f y} :=
        isClosed_le continuous_const f.continuous_of_finiteDimensional
      have hsub : S.cone ⊆ {y : S.ambientSpace | 0 ≤ f y} := by
        intro y hy
        simpa [f, star_trivial] using (S.mem_cone_iff.mp hy).posSemidef.dotProduct_mulVec_nonneg w
      simpa [f, star_trivial] using closure_minimal hsub hclosed hx
  · intro hx
    let seq : ℕ → S.ambientSpace := fun m => x + (1 / ((m : ℝ) + 1)) • S.idElem
    have hmem : ∀ m : ℕ, seq m ∈ S.cone := by
      intro m
      rw [mem_cone_iff, Matrix.posDef_iff_dotProduct_mulVec]
      have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      have hid : ((1 / ((m : ℝ) + 1)) • S.idElem.1).PosDef := by
        rw [S.coe_idElem]
        exact Matrix.PosDef.one.smul hpos
      refine ⟨hx.isHermitian.add hid.isHermitian, fun w hw => ?_⟩
      have h1 : 0 ≤ star w ⬝ᵥ x.1 *ᵥ w := hx.dotProduct_mulVec_nonneg w
      have h2 : 0 < star w ⬝ᵥ ((1 / ((m : ℝ) + 1)) • S.idElem.1) *ᵥ w :=
        hid.dotProduct_mulVec_pos hw
      change 0 < star w ⬝ᵥ (x.1 + (1 / ((m : ℝ) + 1)) • S.idElem.1) *ᵥ w
      rw [Matrix.add_mulVec, dotProduct_add]
      linarith
    have htend : Filter.Tendsto seq Filter.atTop (nhds x) := by
      have h0 : Filter.Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [seq] using tendsto_const_nhds (x := x).add (h0.smul tendsto_const_nhds)
    exact mem_closure_of_tendsto htend (Filter.Eventually.of_forall hmem)

/-- Every diagonal basis element lies in `closure S.cone`. -/
theorem diagBasisElem_mem_closure_cone (i : Fin r) : S.diagBasisElem i ∈ closure S.cone := by
  rw [S.mem_closure_cone_iff]
  have hdiag : (S.diagBasisElem i).1 =
      Matrix.diagonal (fun idx : S.BlockIdx => if idx.1 = i then (1 : ℝ) else 0) := by
    apply matrix_ext_blockMat
    intro k j
    rcases lt_trichotomy j k with hjk | rfl | hkj
    · have h0 : blockMat (S.diagBasisElem i).1 k j = 0 := by
        rw [← S.coe_offBlock _ hjk, S.offBlock_diagBasisElem i hjk]; rfl
      rw [h0]
      ext a b
      have hne : (⟨k, a⟩ : S.BlockIdx) ≠ ⟨j, b⟩ := by simp [ne_of_gt hjk]
      simp [blockMat_apply, Matrix.diagonal_apply_ne _ hne]
    · rw [S.blockMat_diag_eq (S.diagBasisElem i) j, S.diagVal_diagBasisElem]
      ext a b
      by_cases hab : a = b
      · subst hab; simp [blockMat_apply]
      · simp [blockMat_apply, hab]
    · rw [S.blockMat_upper_eq (S.diagBasisElem i) hkj, S.offBlock_diagBasisElem i hkj]
      ext a b
      have hne : (⟨k, a⟩ : S.BlockIdx) ≠ ⟨j, b⟩ := by simp [ne_of_lt hkj]
      simp [blockMat_apply, Matrix.diagonal_apply_ne _ hne]
  rw [hdiag, Matrix.posSemidef_diagonal_iff]
  intro idx
  split_ifs <;> norm_num

private theorem posSemidef_entry_eq_zero_of_diag_eq_zero
    {M : Matrix S.BlockIdx S.BlockIdx ℝ} (hM : M.PosSemidef) {a : S.BlockIdx}
    (ha : M a a = 0) (b : S.BlockIdx) :
    M a b = 0 := by
  have hsym : M b a = M a b := by
    have h1 := hM.isHermitian
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h1
    simpa [Matrix.transpose_apply] using congrFun (congrFun h1 a) b
  by_contra hne
  let t : ℝ := -(M b b + 1) / (2 * M a b)
  let w : S.BlockIdx → ℝ := t • Pi.single a 1 + Pi.single b 1
  have hnn : 0 ≤ w ⬝ᵥ M *ᵥ w := by
    simpa [star_trivial] using hM.dotProduct_mulVec_nonneg w
  have hexp : w ⬝ᵥ M *ᵥ w = 2 * t * M a b + M b b := by
    dsimp only [w]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct, add_dotProduct,
      smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul]
    simp only [dotProduct, Matrix.mulVec, Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      smul_eq_mul, ha, hsym]
    ring
  have hval : 2 * t * M a b + M b b = -1 := by
    dsimp only [t]
    field_simp [hne]
    ring
  linarith

private theorem diagVal_nonneg_of_mem_closure_cone {u : S.ambientSpace}
    (hu : u ∈ closure S.cone) (j : Fin r) : 0 ≤ S.diagVal u j := by
  have hpsd := S.mem_closure_cone_iff.mp hu
  have hnn := hpsd.dotProduct_mulVec_nonneg (Pi.single ⟨j, ⟨0, S.hn j⟩⟩ 1)
  simpa [star_trivial, S.diagVal_def, blockMat_apply, dotProduct, Matrix.mulVec,
    Pi.single_apply] using hnn

/-- Extreme-ray property of `S.diagBasisElem i` in `closure S.cone`: if `u, v ∈ closure S.cone`
satisfy `u + v = c • S.diagBasisElem i`, then `u = S.diagVal u i • S.diagBasisElem i`. -/
theorem eq_smul_diagBasisElem_of_add_eq {i : Fin r} {u v : S.ambientSpace} {c : ℝ}
    (hu : u ∈ closure S.cone) (hv : v ∈ closure S.cone)
    (hsum : u + v = c • S.diagBasisElem i) :
    u = S.diagVal u i • S.diagBasisElem i := by
  have hu_psd : u.1.PosSemidef := S.mem_closure_cone_iff.mp hu
  have hdiag_zero : ∀ j : Fin r, j ≠ i → S.diagVal u j = 0 := by
    intro j hji
    have hu_nn : 0 ≤ S.diagVal u j := S.diagVal_nonneg_of_mem_closure_cone hu j
    have hv_nn : 0 ≤ S.diagVal v j := S.diagVal_nonneg_of_mem_closure_cone hv j
    have hadd : S.diagVal u j + S.diagVal v j = 0 := by
      have h1 := congrArg (fun x => S.diagVal x j) hsum
      simpa [hji] using h1
    linarith
  apply S.ambientSpace_ext
  · intro j
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji, hdiag_zero j hji]
  · intro k j hjk
    rw [S.offBlock_smul, S.offBlock_diagBasisElem, smul_zero]
    apply Subtype.ext
    ext a b
    rw [S.coe_offBlock, blockMat_apply]
    change u.1 ⟨k, a⟩ ⟨j, b⟩ = 0
    by_cases hki : k = i
    · have hji : j ≠ i := by rw [← hki]; exact ne_of_lt hjk
      have hjj : u.1 ⟨j, b⟩ ⟨j, b⟩ = 0 := by
        have hb := S.blockMat_diag_eq u j
        have hpt := congrFun (congrFun hb b) b
        simpa [blockMat_apply, hdiag_zero j hji] using hpt
      have h0 := S.posSemidef_entry_eq_zero_of_diag_eq_zero hu_psd hjj ⟨k, a⟩
      have hsym := (S.mem_ambientSpace_iff.mp u.2).1
      have hpt := congrFun (congrFun hsym ⟨k, a⟩) ⟨j, b⟩
      simpa [Matrix.transpose_apply, h0] using hpt.symm
    · have hkk : u.1 ⟨k, a⟩ ⟨k, a⟩ = 0 := by
        have hb := S.blockMat_diag_eq u k
        have hpt := congrFun (congrFun hb a) a
        simpa [blockMat_apply, hdiag_zero k hki] using hpt
      exact S.posSemidef_entry_eq_zero_of_diag_eq_zero hu_psd hkk ⟨j, b⟩

/-! ### Section 3: Connectedness Implies Irreducibility -/

private theorem dotProduct_self_nonneg {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    0 ≤ v ⬝ᵥ v := by
  simp only [dotProduct]
  exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

private def singleOffBlock {k j : Fin r} (hjk : j < k) (X : S.space k j hjk) : S.ambientSpace :=
  S.mkAmbient 0 fun {k' j'} h' =>
    if hk : k' = k then
      if hj : j' = j then hk ▸ hj ▸ X else 0
    else 0

private theorem diagVal_singleOffBlock {k j : Fin r} (hjk : j < k) (X : S.space k j hjk)
    (i : Fin r) : S.diagVal (S.singleOffBlock hjk X) i = 0 := by
  simp [singleOffBlock]

private theorem offBlock_singleOffBlock_self {k j : Fin r} (hjk : j < k) (X : S.space k j hjk) :
    S.offBlock (S.singleOffBlock hjk X) hjk = X := by
  simp [singleOffBlock]

private theorem offBlock_singleOffBlock_ne {k j : Fin r} (hjk : j < k) (X : S.space k j hjk)
    {k' j' : Fin r} (h' : j' < k') (hne : k' ≠ k ∨ j' ≠ j) :
    S.offBlock (S.singleOffBlock hjk X) h' = 0 := by
  simp only [singleOffBlock, offBlock_mkAmbient]
  rcases hne with hk | hj
  · simp [hk]
  · simp [hj]

private theorem singleOffBlock_neg {k j : Fin r} (hjk : j < k) (X : S.space k j hjk) :
    S.singleOffBlock hjk (-X) = -S.singleOffBlock hjk X := by
  apply S.ambientSpace_ext
  · intro i; simp [diagVal_singleOffBlock]
  · intro k' j' h'
    by_cases hk : k' = k
    · by_cases hj : j' = j
      · subst hk; subst hj
        rw [S.offBlock_neg, S.offBlock_singleOffBlock_self, S.offBlock_singleOffBlock_self]
      · rw [S.offBlock_neg, S.offBlock_singleOffBlock_ne hjk _ h' (Or.inr hj),
          S.offBlock_singleOffBlock_ne hjk _ h' (Or.inr hj), neg_zero]
    · rw [S.offBlock_neg, S.offBlock_singleOffBlock_ne hjk _ h' (Or.inl hk),
        S.offBlock_singleOffBlock_ne hjk _ h' (Or.inl hk), neg_zero]

private theorem pairBlock_mem_closure_cone {k j : Fin r} (hjk : j < k) (X : S.space k j hjk)
    (hX : S.blockInner hjk X X = 1) :
    S.diagBasisElem j + S.diagBasisElem k + S.singleOffBlock hjk X ∈ closure S.cone := by
  set P : S.ambientSpace := S.diagBasisElem j + S.diagBasisElem k + S.singleOffBlock hjk X
  rw [S.mem_closure_cone_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun w => ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (S.mem_ambientSpace_iff.mp P.2).1
  · rw [star_trivial]
    let u : ∀ i : Fin r, Fin (S.n i) → ℝ := fun i a => w ⟨i, a⟩
    have hjk_ne : j ≠ k := ne_of_lt hjk
    have hkj_ne : k ≠ j := ne_of_gt hjk
    have hP_entry : ∀ (p q : Fin r),
        u p ⬝ᵥ blockMat P.1 p q *ᵥ u q =
          if p = j ∧ q = j then u j ⬝ᵥ u j
          else if p = k ∧ q = k then u k ⬝ᵥ u k
          else if p = k ∧ q = j then u k ⬝ᵥ X.1 *ᵥ u j
          else if p = j ∧ q = k then u j ⬝ᵥ X.1ᵀ *ᵥ u k
          else 0 := by
      intro p q
      rcases lt_trichotomy q p with hqp | rfl | hpq
      · have hblk : blockMat P.1 p q = (S.offBlock P hqp).1 := (S.coe_offBlock P hqp).symm
        rw [hblk]
        have hpq_ne : p ≠ q := ne_of_gt hqp
        have hnot_jj : ¬ (p = j ∧ q = j) := fun ⟨h1, h2⟩ => hpq_ne (h1.trans h2.symm)
        by_cases hp : p = k
        · by_cases hq : q = j
          · subst hp; subst hq
            have hoff : S.offBlock P hqp = X := by simp [P, offBlock_singleOffBlock_self]
            rw [hoff]; simp [hkj_ne, hjk_ne]
          · have hoff : S.offBlock P hqp = 0 := by
              simp [P, S.offBlock_singleOffBlock_ne hjk X hqp (Or.inr hq)]
            have hqk : q ≠ k := fun h => hpq_ne (hp.trans h.symm)
            rw [hoff]; simp [hp, hq, hqk, hkj_ne]
        · have hoff : S.offBlock P hqp = 0 := by
            simp [P, S.offBlock_singleOffBlock_ne hjk X hqp (Or.inl hp)]
          rw [hoff]
          have hnot_jk : ¬ (p = j ∧ q = k) := fun ⟨h1, h2⟩ => by
            subst h1; subst h2; exact lt_asymm hjk hqp
          simp [hnot_jj, hp, hnot_jk]
      · rw [S.blockMat_diag_eq P q]
        by_cases hqj : q = j
        · subst hqj
          have hd : S.diagVal P q = 1 := by simp [P, hjk_ne, diagVal_singleOffBlock]
          simp [hd]
        · by_cases hqk : q = k
          · subst hqk
            have hd : S.diagVal P q = 1 := by simp [P, hkj_ne, diagVal_singleOffBlock]
            simp [hd, hqj]
          · have hd : S.diagVal P q = 0 := by simp [P, hqj, hqk, diagVal_singleOffBlock]
            simp [hd, hqj, hqk]
      · rw [S.blockMat_upper_eq P hpq]
        have hpq_ne : p ≠ q := ne_of_lt hpq
        have hnot_jj : ¬ (p = j ∧ q = j) := fun ⟨h1, h2⟩ => hpq_ne (h1.trans h2.symm)
        by_cases hq : q = k
        · by_cases hp : p = j
          · subst hq; subst hp
            have hoff : S.offBlock P hpq = X := by simp [P, offBlock_singleOffBlock_self]
            rw [hoff]; simp [hjk_ne, hkj_ne]
          · have hoff : S.offBlock P hpq = 0 := by
              simp [P, S.offBlock_singleOffBlock_ne hjk X hpq (Or.inr hp)]
            have hpk : p ≠ k := fun h => hpq_ne (h.trans hq.symm)
            rw [hoff]; simp [hp, hq, hpk, hkj_ne]
        · have hoff : S.offBlock P hpq = 0 := by
            simp [P, S.offBlock_singleOffBlock_ne hjk X hpq (Or.inl hq)]
          rw [hoff]
          have hnot_kj : ¬ (p = k ∧ q = j) := fun ⟨h1, h2⟩ => by
            subst h1; subst h2; exact lt_asymm hjk hpq
          simp [hnot_jj, hq, hnot_kj]
    have hquad : w ⬝ᵥ P.1 *ᵥ w =
        u j ⬝ᵥ u j + u k ⬝ᵥ u k + 2 * (u k ⬝ᵥ X.1 *ᵥ u j) := by
      have hdecomp : w ⬝ᵥ P.1 *ᵥ w = ∑ p : Fin r, ∑ q : Fin r, u p ⬝ᵥ blockMat P.1 p q *ᵥ u q := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        rw [Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun p _ => ?_
        have hinner : ∑ a : Fin (S.n p), ∑ idx : S.BlockIdx, w ⟨p, a⟩ * (P.1 ⟨p, a⟩ idx * w idx) =
            ∑ a : Fin (S.n p), ∑ q : Fin r, ∑ b : Fin (S.n q),
              w ⟨p, a⟩ * (P.1 ⟨p, a⟩ ⟨q, b⟩ * w ⟨q, b⟩) :=
          Finset.sum_congr rfl fun a _ => Fintype.sum_sigma _
        rw [hinner, Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun a _ =>
          Finset.sum_congr rfl fun b _ => ?_
        simp [u, blockMat_apply]
      rw [hdecomp]
      simp_rw [hP_entry]
      have hsum_pair :
          ∑ p : Fin r, ∑ q : Fin r,
            (if p = j ∧ q = j then u j ⬝ᵥ u j
             else if p = k ∧ q = k then u k ⬝ᵥ u k
             else if p = k ∧ q = j then u k ⬝ᵥ X.1 *ᵥ u j
             else if p = j ∧ q = k then u j ⬝ᵥ X.1ᵀ *ᵥ u k
             else 0) =
            u j ⬝ᵥ u j + u j ⬝ᵥ X.1ᵀ *ᵥ u k + (u k ⬝ᵥ X.1 *ᵥ u j + u k ⬝ᵥ u k) := by
        rw [Finset.sum_eq_add j k hjk_ne]
        · congr 1
          · rw [Finset.sum_eq_add j k hjk_ne]
            · simp [hjk_ne, hkj_ne]
            · intro q _ hq; simp [hq.1, hq.2, hjk_ne]
            · intro hj; exact absurd (Finset.mem_univ j) hj
            · intro hk; exact absurd (Finset.mem_univ k) hk
          · rw [Finset.sum_eq_add j k hjk_ne]
            · simp [hkj_ne, hjk_ne]
            · intro q _ hq; simp [hq.1, hq.2, hkj_ne]
            · intro hj; exact absurd (Finset.mem_univ j) hj
            · intro hk; exact absurd (Finset.mem_univ k) hk
        · intro p _ hp
          exact Finset.sum_eq_zero fun q _ => by simp [hp.1, hp.2]
        · intro hj; exact absurd (Finset.mem_univ j) hj
        · intro hk; exact absurd (Finset.mem_univ k) hk
      rw [hsum_pair]
      have htrans : u j ⬝ᵥ X.1ᵀ *ᵥ u k = u k ⬝ᵥ X.1 *ᵥ u j := by
        rw [dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
      rw [htrans]
      ring
    let v : Fin (S.n k) → ℝ := X.1 *ᵥ u j
    have hXX : X.1 * X.1ᵀ = 1 := by
      have h1 := S.mul_transpose_self_eq hjk X
      rwa [hX, one_smul] at h1
    have hdot1 : u j ⬝ᵥ X.1ᵀ *ᵥ v = v ⬝ᵥ v := by
      rw [dotProduct_mulVec, Matrix.vecMul_transpose]
    have hdot2 : (X.1ᵀ *ᵥ v) ⬝ᵥ (X.1ᵀ *ᵥ v) = v ⬝ᵥ v := by
      rw [dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, hXX, Matrix.one_mulVec]
    have hsum_sq :
        (u k + v) ⬝ᵥ (u k + v) + (u j - X.1ᵀ *ᵥ v) ⬝ᵥ (u j - X.1ᵀ *ᵥ v) =
          u j ⬝ᵥ u j + u k ⬝ᵥ u k + 2 * (u k ⬝ᵥ v) := by
      rw [dotProduct_add, add_dotProduct, add_dotProduct, dotProduct_sub, sub_dotProduct,
        sub_dotProduct, dotProduct_comm v (u k), dotProduct_comm (X.1ᵀ *ᵥ v) (u j), hdot1, hdot2]
      ring
    rw [hquad, ← hsum_sq]
    exact add_nonneg (dotProduct_self_nonneg _) (dotProduct_self_nonneg _)

private theorem zero_not_mem_of_isOpenRegularConvexCone {V : Type*}
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [ContinuousSMul ℝ V]
    {Ω : Set V} (hΩ : IsOpenRegularConvexCone Ω) (hnt : Nontrivial V) :
    (0 : V) ∉ Ω := by
  have hΩ' := isOpenRegularConvexCone_iff.mp hΩ
  intro h0
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hopen : IsOpen ((fun t : ℝ => t • v) ⁻¹' Ω) :=
    hΩ'.1.preimage (continuous_id.smul continuous_const)
  have h0mem : (0 : ℝ) ∈ (fun t : ℝ => t • v) ⁻¹' Ω := by simpa using h0
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen 0 h0mem
  have hpos_mem : (δ / 2) • v ∈ Ω := by
    apply hball
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hδ)]
    linarith
  have hneg_mem : (-(δ / 2)) • v ∈ Ω := by
    apply hball
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hδ)]
    linarith
  have hline : ∀ t : ℝ, (0 : V) + t • v ∈ Ω := by
    intro t
    rw [zero_add]
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · have hc : 0 < (-t) / (δ / 2) := div_pos (neg_pos.mpr ht) (half_pos hδ)
      have hsm := hΩ'.2.2.2.1 _ hc _ hneg_mem
      have heq : ((-t) / (δ / 2)) * (-(δ / 2)) = t := by field_simp [ne_of_gt (half_pos hδ)]
      rwa [smul_smul, heq] at hsm
    · simpa using h0
    · have hc : 0 < t / (δ / 2) := div_pos ht (half_pos hδ)
      have hsm := hΩ'.2.2.2.1 _ hc _ hpos_mem
      have heq : (t / (δ / 2)) * (δ / 2) = t := by field_simp [ne_of_gt (half_pos hδ)]
      rwa [smul_smul, heq] at hsm
  exact hv (containsNoLine_iff.mp hΩ'.2.2.2.2 0 v hline)

private theorem projection_mem_closure_cone {V₁ V₂ : Submodule ℝ S.ambientSpace}
    {Ω₁ : Set V₁} {Ω₂ : Set V₂} (hcompl : IsCompl V₁ V₂) (hΩ₂ : IsHomogeneousCone Ω₂)
    (hEq : S.cone = {x | ∃ (x₁ : V₁) (x₂ : V₂), x₁ ∈ Ω₁ ∧ x₂ ∈ Ω₂ ∧
      (x₁ : S.ambientSpace) + (x₂ : S.ambientSpace) = x})
    {u : S.ambientSpace} (hu : u ∈ closure S.cone) :
    V₁.projection V₂ hcompl u ∈ closure S.cone := by
  have hΩ₂_reg := isOpenRegularConvexCone_iff.mp (isHomogeneousCone_iff.mp hΩ₂).1
  have hcont : Continuous (V₁.projection V₂ hcompl) :=
    (V₁.projection V₂ hcompl).continuous_of_finiteDimensional
  have hsub : S.cone ⊆ (V₁.projection V₂ hcompl) ⁻¹' closure S.cone := by
    intro x hx
    rw [hEq] at hx
    obtain ⟨x₁, x₂, hx₁, hx₂, hsum⟩ := hx
    have hpx : V₁.projection V₂ hcompl x = (x₁ : S.ambientSpace) := by
      rw [← hsum, map_add, ← Submodule.coe_projectionOnto_apply,
        Submodule.projectionOnto_apply_left, ← Submodule.coe_projectionOnto_apply,
        Submodule.projectionOnto_apply_right]
      simp
    change V₁.projection V₂ hcompl x ∈ closure S.cone
    rw [hpx]
    let seq : ℕ → S.ambientSpace := fun m =>
      (x₁ : S.ambientSpace) + (1 / ((m : ℝ) + 1)) • (x₂ : S.ambientSpace)
    have hseq_mem : ∀ m : ℕ, seq m ∈ S.cone := by
      intro m
      rw [hEq]
      exact ⟨x₁, (1 / ((m : ℝ) + 1)) • x₂, hx₁, hΩ₂_reg.2.2.2.1 _ (by positivity) _ hx₂, rfl⟩
    have htend : Filter.Tendsto seq Filter.atTop (nhds (x₁ : S.ambientSpace)) := by
      have h0 : Filter.Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [seq] using
        tendsto_const_nhds (x := (x₁ : S.ambientSpace)).add (h0.smul tendsto_const_nhds)
    exact mem_closure_of_tendsto htend (Filter.Eventually.of_forall hseq_mem)
  exact closure_minimal hsub (isClosed_closure.preimage hcont) hu

private theorem not_split_pair_of_pos_dim {V₁ V₂ : Submodule ℝ S.ambientSpace}
    (hcompl : IsCompl V₁ V₂)
    (hp₁_cl : ∀ u ∈ closure S.cone, V₁.projection V₂ hcompl u ∈ closure S.cone)
    (hp₂_cl : ∀ u ∈ closure S.cone, V₂.projection V₁ hcompl.symm u ∈ closure S.cone)
    {j k : Fin r} (hjk : j < k) (hpos : 0 < S.dim k j hjk)
    (hj : S.diagBasisElem j ∈ V₁) (hk : S.diagBasisElem k ∈ V₂) : False := by
  let p₁ := V₁.projection V₂ hcompl
  let p₂ := V₂.projection V₁ hcompl.symm
  have hp₁_j : p₁ (S.diagBasisElem j) = S.diagBasisElem j := by
    dsimp only [p₁]
    rw [← Submodule.coe_projectionOnto_apply, Submodule.projectionOnto_apply_of_mem_left hcompl hj]
  have hp₁_k : p₁ (S.diagBasisElem k) = 0 := by
    dsimp only [p₁]
    rw [← Submodule.coe_projectionOnto_apply, Submodule.projectionOnto_apply_of_mem_right hcompl hk]
    rfl
  have hp₂_j : p₂ (S.diagBasisElem j) = 0 := by
    dsimp only [p₂]
    rw [← Submodule.coe_projectionOnto_apply,
      Submodule.projectionOnto_apply_of_mem_right hcompl.symm hj]
    rfl
  have hp₂_k : p₂ (S.diagBasisElem k) = S.diagBasisElem k := by
    dsimp only [p₂]
    rw [← Submodule.coe_projectionOnto_apply,
      Submodule.projectionOnto_apply_of_mem_left hcompl.symm hk]
  have hnt : Nontrivial (S.space k j hjk) :=
    Module.nontrivial_of_finrank_pos (by simpa [S.dim_def] using hpos)
  obtain ⟨X₀, hX₀⟩ := exists_ne (0 : S.space k j hjk)
  have hc_pos : 0 < S.blockInner hjk X₀ X₀ :=
    lt_of_le_of_ne (S.blockInner_self_nonneg hjk X₀)
      (Ne.symm (mt (S.blockInner_self_eq_zero_iff hjk X₀).mp hX₀))
  let X : S.space k j hjk := (Real.sqrt (S.blockInner hjk X₀ X₀))⁻¹ • X₀
  have hX_inner : S.blockInner hjk X X = 1 := by
    dsimp only [X]
    rw [S.blockInner_smul_left, S.blockInner_smul_right]
    have hsq := Real.mul_self_sqrt hc_pos.le
    have hne : Real.sqrt (S.blockInner hjk X₀ X₀) ≠ 0 := (Real.sqrt_pos.mpr hc_pos).ne'
    field_simp [hne]
    linarith
  have hX_ne : X ≠ 0 := by
    intro h0
    have := S.blockInner_zero_left hjk (0 : S.space k j hjk)
    rw [h0] at hX_inner; linarith
  have hnegX_inner : S.blockInner hjk (-X) (-X) = 1 := by
    have hneg : -X = (-1 : ℝ) • X := (neg_one_smul ℝ X).symm
    rw [hneg, S.blockInner_smul_left, S.blockInner_smul_right, hX_inner]; ring
  have hPpos := S.pairBlock_mem_closure_cone hjk X hX_inner
  have hPneg : S.diagBasisElem j + S.diagBasisElem k - S.singleOffBlock hjk X ∈
      closure S.cone := by
    have h1 := S.pairBlock_mem_closure_cone hjk (-X) hnegX_inner
    rwa [S.singleOffBlock_neg, ← sub_eq_add_neg] at h1
  let m₁ := p₁ (S.singleOffBlock hjk X)
  let m₂ := p₂ (S.singleOffBlock hjk X)
  have h1pos : S.diagBasisElem j + m₁ ∈ closure S.cone := by
    have h := hp₁_cl _ hPpos
    rwa [map_add, map_add, hp₁_j, hp₁_k, add_zero] at h
  have h1neg : S.diagBasisElem j - m₁ ∈ closure S.cone := by
    have h := hp₁_cl _ hPneg
    rwa [map_sub, map_add, hp₁_j, hp₁_k, add_zero] at h
  have hm1 := S.eq_smul_diagBasisElem_of_add_eq h1pos h1neg
    (by rw [two_smul]; abel : (S.diagBasisElem j + m₁) + (S.diagBasisElem j - m₁) =
      (2 : ℝ) • S.diagBasisElem j)
  have h2pos : S.diagBasisElem k + m₂ ∈ closure S.cone := by
    have h := hp₂_cl _ hPpos
    rwa [map_add, map_add, hp₂_j, hp₂_k, zero_add] at h
  have h2neg : S.diagBasisElem k - m₂ ∈ closure S.cone := by
    have h := hp₂_cl _ hPneg
    rwa [map_sub, map_add, hp₂_j, hp₂_k, zero_add] at h
  have hm2 := S.eq_smul_diagBasisElem_of_add_eq h2pos h2neg
    (by rw [two_smul]; abel : (S.diagBasisElem k + m₂) + (S.diagBasisElem k - m₂) =
      (2 : ℝ) • S.diagBasisElem k)
  have hoff1 : S.offBlock m₁ hjk = 0 := by
    have h := congrArg (fun z => S.offBlock z hjk) hm1
    simpa using h
  have hoff2 : S.offBlock m₂ hjk = 0 := by
    have h := congrArg (fun z => S.offBlock z hjk) hm2
    simpa using h
  have hX0 : X = 0 := by
    calc X = S.offBlock (S.singleOffBlock hjk X) hjk := (S.offBlock_singleOffBlock_self hjk X).symm
      _ = S.offBlock (m₁ + m₂) hjk := by
        rw [Submodule.projection_add_projection_eq_self hcompl]
      _ = S.offBlock m₁ hjk + S.offBlock m₂ hjk := S.offBlock_add m₁ m₂ hjk
      _ = 0 := by rw [hoff1, hoff2, add_zero]
  exact hX_ne hX0

private theorem contra_of_all_diagBasisElem_mem {V₁ V₂ : Submodule ℝ S.ambientSpace}
    {Ω₁ : Set V₁} {Ω₂ : Set V₂} (hV₂ : V₂ ≠ ⊥) (hcompl : IsCompl V₁ V₂)
    (hΩ₂ : IsHomogeneousCone Ω₂)
    (hEq : S.cone = {x | ∃ (x₁ : V₁) (x₂ : V₂), x₁ ∈ Ω₁ ∧ x₂ ∈ Ω₂ ∧
      (x₁ : S.ambientSpace) + (x₂ : S.ambientSpace) = x})
    (hall : ∀ j : Fin r, S.diagBasisElem j ∈ V₁) : False := by
  have hid₁ : S.idElem ∈ V₁ := by
    rw [← S.sum_diagBasisElem]
    exact V₁.sum_mem fun j _ => hall j
  have hid_mem : S.idElem ∈ S.cone := S.idElem_mem_cone
  rw [hEq] at hid_mem
  obtain ⟨x₁, x₂, _, hx₂, hsum_id⟩ := hid_mem
  have hx₂_in₁ : (x₂ : S.ambientSpace) ∈ V₁ := by
    have hsub : (x₂ : S.ambientSpace) = S.idElem - (x₁ : S.ambientSpace) := by rw [← hsum_id]; abel
    rw [hsub]
    exact V₁.sub_mem hid₁ x₁.2
  have hx₂_zero : x₂ = 0 := by
    apply Subtype.ext
    have hmem : (x₂ : S.ambientSpace) ∈ V₁ ⊓ V₂ := ⟨hx₂_in₁, x₂.2⟩
    rwa [hcompl.inf_eq_bot, Submodule.mem_bot] at hmem
  rw [hx₂_zero] at hx₂
  exact zero_not_mem_of_isOpenRegularConvexCone (isHomogeneousCone_iff.mp hΩ₂).1
    (Submodule.nontrivial_iff_ne_bot.mpr hV₂) hx₂

/-- If the block adjacency graph `S.blockGraph` is connected (and `0 < r`), then `S.cone` is an
irreducible homogeneous cone. -/
theorem isIrreducibleHomogeneousCone_of_connected (hr : 0 < r) (hconn : S.blockGraph.Connected) :
    IsIrreducibleHomogeneousCone S.cone := by
  rw [isIrreducibleHomogeneousCone_iff]
  refine ⟨S.isHomogeneousCone_cone hr, ?_⟩
  rintro ⟨V₁, V₂, Ω₁, Ω₂, hV₁, hV₂, hcompl, hΩ₁, hΩ₂, hEq⟩
  have hEq_symm : S.cone = {x | ∃ (x₂ : V₂) (x₁ : V₁), x₂ ∈ Ω₂ ∧ x₁ ∈ Ω₁ ∧
      (x₂ : S.ambientSpace) + (x₁ : S.ambientSpace) = x} := by
    rw [hEq]; ext x; constructor
    · rintro ⟨x₁, x₂, h1, h2, hsum⟩; exact ⟨x₂, x₁, h2, h1, by rw [add_comm, hsum]⟩
    · rintro ⟨x₂, x₁, h2, h1, hsum⟩; exact ⟨x₁, x₂, h1, h2, by rw [add_comm, hsum]⟩
  have hp₁_cl : ∀ u ∈ closure S.cone, V₁.projection V₂ hcompl u ∈ closure S.cone :=
    fun _ hu => S.projection_mem_closure_cone hcompl hΩ₂ hEq hu
  have hp₂_cl : ∀ u ∈ closure S.cone, V₂.projection V₁ hcompl.symm u ∈ closure S.cone :=
    fun _ hu => S.projection_mem_closure_cone hcompl.symm hΩ₁ hEq_symm hu
  have hE_or : ∀ i : Fin r, S.diagBasisElem i ∈ V₁ ∨ S.diagBasisElem i ∈ V₂ := by
    intro i
    have hEcl := S.diagBasisElem_mem_closure_cone i
    have hadd := Submodule.projection_add_projection_eq_self hcompl (S.diagBasisElem i)
    have hu := S.eq_smul_diagBasisElem_of_add_eq (hp₁_cl _ hEcl) (hp₂_cl _ hEcl)
      (by rw [hadd, one_smul])
    have hv := S.eq_smul_diagBasisElem_of_add_eq (hp₂_cl _ hEcl) (hp₁_cl _ hEcl)
      (by rw [add_comm, hadd, one_smul])
    have hsum1 : S.diagVal (V₁.projection V₂ hcompl (S.diagBasisElem i)) i +
        S.diagVal (V₂.projection V₁ hcompl.symm (S.diagBasisElem i)) i = 1 := by
      simpa using congrArg (fun x => S.diagVal x i) hadd
    by_cases hc1 : S.diagVal (V₁.projection V₂ hcompl (S.diagBasisElem i)) i = 0
    · have hc2 : S.diagVal (V₂.projection V₁ hcompl.symm (S.diagBasisElem i)) i = 1 := by linarith
      rw [hc2, one_smul] at hv
      have hmem2 : V₂.projection V₁ hcompl.symm (S.diagBasisElem i) ∈ V₂ :=
        (V₂.projectionOnto V₁ hcompl.symm (S.diagBasisElem i)).2
      exact Or.inr (hv ▸ hmem2)
    · left
      have hmem1 : V₁.projection V₂ hcompl (S.diagBasisElem i) ∈ V₁ :=
        (V₁.projectionOnto V₂ hcompl (S.diagBasisElem i)).2
      have hsm := V₁.smul_mem (S.diagVal (V₁.projection V₂ hcompl (S.diagBasisElem i)) i)⁻¹
        (hu ▸ hmem1)
      rwa [smul_smul, inv_mul_cancel₀ hc1, one_smul] at hsm
  have hE_not_both : ∀ i : Fin r, ¬ (S.diagBasisElem i ∈ V₁ ∧ S.diagBasisElem i ∈ V₂) := by
    intro i ⟨h1, h2⟩
    have hmem : S.diagBasisElem i ∈ V₁ ⊓ V₂ := ⟨h1, h2⟩
    rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hmem
    exact S.diagBasisElem_ne_zero i hmem
  have hstep_lt : ∀ {j k : Fin r} (hjk : j < k), 0 < S.dim k j hjk →
      (S.diagBasisElem j ∈ V₁ ↔ S.diagBasisElem k ∈ V₁) := by
    intro j k hjk hpos
    constructor
    · intro hj1
      rcases hE_or k with hk1 | hk2
      · exact hk1
      · exact (S.not_split_pair_of_pos_dim hcompl hp₁_cl hp₂_cl hjk hpos hj1 hk2).elim
    · intro hk1
      rcases hE_or j with hj1 | hj2
      · exact hj1
      · exact (S.not_split_pair_of_pos_dim hcompl.symm hp₂_cl hp₁_cl hjk hpos hj2 hk1).elim
  have hreach : ∀ {j k : Fin r}, S.blockGraph.Reachable j k →
      (S.diagBasisElem j ∈ V₁ ↔ S.diagBasisElem k ∈ V₁) := by
    intro j k ⟨w⟩
    induction w with
    | nil => rfl
    | @cons u v _ hadj _ ih =>
      have hs : S.diagBasisElem u ∈ V₁ ↔ S.diagBasisElem v ∈ V₁ := by
        rcases hadj with ⟨hjk, hpos⟩ | ⟨hkj, hpos⟩
        · exact hstep_lt hjk hpos
        · exact (hstep_lt hkj hpos).symm
      exact hs.trans ih
  let i₀ : Fin r := ⟨0, hr⟩
  rcases hE_or i₀ with hi₀ | hi₀
  · exact S.contra_of_all_diagBasisElem_mem hV₂ hcompl hΩ₂ hEq fun j =>
      (hreach (hconn i₀ j)).mp hi₀
  · exact S.contra_of_all_diagBasisElem_mem hV₁ hcompl.symm hΩ₁ hEq_symm fun j => by
      rcases hE_or j with hj1 | hj2
      · exact (hE_not_both i₀ ⟨(hreach (hconn i₀ j)).mpr hj1, hi₀⟩).elim
      · exact hj2

/-! ### Section 4: Irreducibility Implies Connectedness -/

section ConnectedOfIrreducible

private def restrict (C : Finset (Fin r)) : IshiSystem C.card where
  n i := S.n (C.orderEmbOfFin rfl i)
  hn i := S.hn (C.orderEmbOfFin rfl i)
  space k j hjk :=
    S.space (C.orderEmbOfFin rfl k) (C.orderEmbOfFin rfl j)
      ((C.orderEmbOfFin rfl).strictMono hjk)
  v1 := fun {_ _ _} hij hjk {_ _} hX hY =>
    S.v1 ((C.orderEmbOfFin rfl).strictMono hij) ((C.orderEmbOfFin rfl).strictMono hjk) hX hY
  v2 := fun {_ _ _} hij hjk {_ _} hX hY =>
    S.v2 ((C.orderEmbOfFin rfl).strictMono hij) ((C.orderEmbOfFin rfl).strictMono hjk) hX hY
  v3 := fun {_ _} hjk {_} hX => S.v3 ((C.orderEmbOfFin rfl).strictMono hjk) hX

private def embedIdx (C : Finset (Fin r)) (p : (S.restrict C).BlockIdx) : S.BlockIdx :=
  ⟨C.orderEmbOfFin rfl p.1, p.2⟩

private theorem embedIdx_injective (C : Finset (Fin r)) : Function.Injective (S.embedIdx C) := by
  rintro ⟨i₁, a₁⟩ ⟨i₂, a₂⟩ h
  have hi' : i₁ = i₂ := (C.orderEmbOfFin rfl).injective (congrArg Sigma.fst h)
  subst hi'
  have ha : a₁ = a₂ := eq_of_heq (Sigma.mk.inj_iff.mp h).2
  subst ha
  rfl

private theorem embedIdx_fst_mem (C : Finset (Fin r)) (p : (S.restrict C).BlockIdx) :
    (S.embedIdx C p).1 ∈ C :=
  Finset.orderEmbOfFin_mem C rfl p.1

private def embedMat (C : Finset (Fin r))
    (M : Matrix (S.restrict C).BlockIdx (S.restrict C).BlockIdx ℝ) :
    Matrix S.BlockIdx S.BlockIdx ℝ :=
  fun idx₁ idx₂ =>
    ∑ p₁ : (S.restrict C).BlockIdx, ∑ p₂ : (S.restrict C).BlockIdx,
      if S.embedIdx C p₁ = idx₁ ∧ S.embedIdx C p₂ = idx₂ then M p₁ p₂ else 0

private theorem embedMat_apply_embedIdx (C : Finset (Fin r))
    (M : Matrix (S.restrict C).BlockIdx (S.restrict C).BlockIdx ℝ)
    (p₁ p₂ : (S.restrict C).BlockIdx) :
    S.embedMat C M (S.embedIdx C p₁) (S.embedIdx C p₂) = M p₁ p₂ := by
  dsimp only [embedMat]
  rw [Finset.sum_eq_single p₁]
  · rw [Finset.sum_eq_single p₂]
    · simp
    · intro q₂ _ hq₂
      have hne : S.embedIdx C q₂ ≠ S.embedIdx C p₂ := fun h => hq₂ (S.embedIdx_injective C h)
      simp [hne]
    · intro hp₂; exact absurd (Finset.mem_univ p₂) hp₂
  · intro q₁ _ hq₁
    refine Finset.sum_eq_zero fun q₂ _ => ?_
    have hne : S.embedIdx C q₁ ≠ S.embedIdx C p₁ := fun h => hq₁ (S.embedIdx_injective C h)
    simp [hne]
  · intro hp₁; exact absurd (Finset.mem_univ p₁) hp₁

private theorem embedMat_apply_of_not_mem_left (C : Finset (Fin r))
    (M : Matrix (S.restrict C).BlockIdx (S.restrict C).BlockIdx ℝ)
    {idx₁ idx₂ : S.BlockIdx} (h₁ : idx₁.1 ∉ C) :
    S.embedMat C M idx₁ idx₂ = 0 := by
  dsimp only [embedMat]
  refine Finset.sum_eq_zero fun p₁ _ => Finset.sum_eq_zero fun p₂ _ => ?_
  have hne : S.embedIdx C p₁ ≠ idx₁ := fun h => h₁ (h ▸ S.embedIdx_fst_mem C p₁)
  simp [hne]

private theorem embedMat_apply_of_not_mem_right (C : Finset (Fin r))
    (M : Matrix (S.restrict C).BlockIdx (S.restrict C).BlockIdx ℝ)
    {idx₁ idx₂ : S.BlockIdx} (h₂ : idx₂.1 ∉ C) :
    S.embedMat C M idx₁ idx₂ = 0 := by
  dsimp only [embedMat]
  refine Finset.sum_eq_zero fun p₁ _ => Finset.sum_eq_zero fun p₂ _ => ?_
  have hne : S.embedIdx C p₂ ≠ idx₂ := fun h => h₂ (h ▸ S.embedIdx_fst_mem C p₂)
  simp [hne]

private theorem embedMat_transpose (C : Finset (Fin r))
    (M : Matrix (S.restrict C).BlockIdx (S.restrict C).BlockIdx ℝ) :
    (S.embedMat C M)ᵀ = S.embedMat C Mᵀ := by
  ext idx₁ idx₂
  simp only [Matrix.transpose_apply, embedMat]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => ?_
  by_cases h1 : S.embedIdx C p₁ = idx₁ <;> by_cases h2 : S.embedIdx C p₂ = idx₂ <;> simp [h1, h2]

private theorem dotProduct_embedMat_mulVec (C : Finset (Fin r))
    (M : Matrix (S.restrict C).BlockIdx (S.restrict C).BlockIdx ℝ) (w : S.BlockIdx → ℝ) :
    w ⬝ᵥ S.embedMat C M *ᵥ w = (w ∘ S.embedIdx C) ⬝ᵥ M *ᵥ (w ∘ S.embedIdx C) := by
  let g : S.BlockIdx → S.BlockIdx → (S.restrict C).BlockIdx → (S.restrict C).BlockIdx → ℝ :=
    fun idx₁ idx₂ p₁ p₂ =>
      if S.embedIdx C p₁ = idx₁ ∧ S.embedIdx C p₂ = idx₂ then w idx₁ * (M p₁ p₂ * w idx₂) else 0
  have h1 : w ⬝ᵥ S.embedMat C M *ᵥ w =
      ∑ idx₁ : S.BlockIdx, ∑ idx₂ : S.BlockIdx,
        ∑ p₁ : (S.restrict C).BlockIdx, ∑ p₂ : (S.restrict C).BlockIdx, g idx₁ idx₂ p₁ p₂ := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, embedMat]
    refine Finset.sum_congr rfl fun idx₁ _ => Finset.sum_congr rfl fun idx₂ _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p₁ _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p₂ _ => ?_
    dsimp only [g]
    split_ifs <;> ring
  have h2 : ∑ idx₁ : S.BlockIdx, ∑ idx₂ : S.BlockIdx,
        ∑ p₁ : (S.restrict C).BlockIdx, ∑ p₂ : (S.restrict C).BlockIdx, g idx₁ idx₂ p₁ p₂ =
      ∑ p₁ : (S.restrict C).BlockIdx, ∑ p₂ : (S.restrict C).BlockIdx,
        ∑ idx₁ : S.BlockIdx, ∑ idx₂ : S.BlockIdx, g idx₁ idx₂ p₁ p₂ := by
    calc
      ∑ idx₁, ∑ idx₂, ∑ p₁, ∑ p₂, g idx₁ idx₂ p₁ p₂
          = ∑ idx₁, ∑ p₁, ∑ idx₂, ∑ p₂, g idx₁ idx₂ p₁ p₂ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ p₁, ∑ idx₁, ∑ idx₂, ∑ p₂, g idx₁ idx₂ p₁ p₂ := Finset.sum_comm
      _ = ∑ p₁, ∑ idx₁, ∑ p₂, ∑ idx₂, g idx₁ idx₂ p₁ p₂ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ p₁, ∑ p₂, ∑ idx₁, ∑ idx₂, g idx₁ idx₂ p₁ p₂ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [h1, h2]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Function.comp_apply]
  refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => ?_
  rw [Finset.sum_eq_single (S.embedIdx C p₁)]
  · rw [Finset.sum_eq_single (S.embedIdx C p₂)]
    · simp [g]
    · intro idx₂ _ hne; simp [g, Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro idx₁ _ hne
    exact Finset.sum_eq_zero fun idx₂ _ => by simp [g, Ne.symm hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem exists_orderEmb_eq {C : Finset (Fin r)} {i : Fin r} (hi : i ∈ C) :
    ∃ i' : Fin C.card, C.orderEmbOfFin rfl i' = i := by
  have hmem : i ∈ Set.range (C.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]; exact hi
  exact hmem

private def embedAmbient (C : Finset (Fin r)) :
    (S.restrict C).ambientSpace →ₗ[ℝ] S.ambientSpace where
  toFun x := ⟨S.embedMat C x.1, by
    rw [S.mem_ambientSpace_iff]
    refine ⟨by rw [S.embedMat_transpose, ((S.restrict C).mem_ambientSpace_iff.mp x.2).1],
      fun i => ?_, fun k j hjk => ?_⟩
    · by_cases hi : i ∈ C
      · obtain ⟨i', rfl⟩ := exists_orderEmb_eq hi
        refine ⟨(S.restrict C).diagVal x i', ?_⟩
        ext a b
        have h1 : blockMat (S.embedMat C x.1) (C.orderEmbOfFin rfl i') (C.orderEmbOfFin rfl i')
            a b = blockMat x.1 i' i' a b :=
          (blockMat_apply (S.embedMat C x.1) _ _ a b).trans
            ((S.embedMat_apply_embedIdx C x.1 ⟨i', a⟩ ⟨i', b⟩).trans
              (blockMat_apply x.1 i' i' a b).symm)
        rw [h1, (S.restrict C).blockMat_diag_eq x i']
        rfl
      · refine ⟨0, ?_⟩
        ext a b
        simpa [blockMat_apply] using S.embedMat_apply_of_not_mem_left C x.1
          (idx₁ := ⟨i, a⟩) (idx₂ := ⟨i, b⟩) hi
    · by_cases hk : k ∈ C
      · by_cases hj : j ∈ C
        · obtain ⟨k', rfl⟩ := exists_orderEmb_eq hk
          obtain ⟨j', rfl⟩ := exists_orderEmb_eq hj
          have hj'k' : j' < k' := (C.orderEmbOfFin rfl).lt_iff_lt.mp hjk
          have hblk : blockMat (S.embedMat C x.1) (C.orderEmbOfFin rfl k')
              (C.orderEmbOfFin rfl j') = blockMat x.1 k' j' := by
            ext a b
            exact (blockMat_apply (S.embedMat C x.1) _ _ a b).trans
              ((S.embedMat_apply_embedIdx C x.1 ⟨k', a⟩ ⟨j', b⟩).trans
                (blockMat_apply x.1 k' j' a b).symm)
          rw [hblk]
          exact ((S.restrict C).mem_ambientSpace_iff.mp x.2).2.2 k' j' hj'k'
        · have hblk : blockMat (S.embedMat C x.1) k j = 0 := by
            ext a b
            rw [blockMat_apply]
            exact S.embedMat_apply_of_not_mem_right C x.1 (idx₁ := ⟨k, a⟩) (idx₂ := ⟨j, b⟩) hj
          rw [hblk]
          exact (S.space k j hjk).zero_mem
      · have hblk : blockMat (S.embedMat C x.1) k j = 0 := by
          ext a b
          rw [blockMat_apply]
          exact S.embedMat_apply_of_not_mem_left C x.1 (idx₁ := ⟨k, a⟩) (idx₂ := ⟨j, b⟩) hk
        rw [hblk]
        exact (S.space k j hjk).zero_mem⟩
  map_add' x y := by
    apply Subtype.ext
    ext idx₁ idx₂
    simp only [Submodule.coe_add, Matrix.add_apply, embedMat, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => ?_
    split_ifs <;> simp
  map_smul' c x := by
    apply Subtype.ext
    ext idx₁ idx₂
    simp only [SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, embedMat,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => ?_
    split_ifs <;> simp

private theorem embedAmbient_injective (C : Finset (Fin r)) :
    Function.Injective (S.embedAmbient C) := by
  intro x y hxy
  apply Subtype.ext
  ext p₁ p₂
  have h1 := congrFun (congrFun (congrArg Subtype.val hxy) (S.embedIdx C p₁)) (S.embedIdx C p₂)
  simpa [embedAmbient, S.embedMat_apply_embedIdx] using h1

private def restrictAmbient (C : Finset (Fin r)) (x : S.ambientSpace) :
    (S.restrict C).ambientSpace :=
  ⟨x.1.submatrix (S.embedIdx C) (S.embedIdx C), by
    rw [(S.restrict C).mem_ambientSpace_iff]
    refine ⟨?_, fun i' => ?_, fun k' j' hjk' => ?_⟩
    · ext p₁ p₂
      simpa [Matrix.transpose_apply, Matrix.submatrix_apply] using
        congrFun (congrFun (S.mem_ambientSpace_iff.mp x.2).1 (S.embedIdx C p₁)) (S.embedIdx C p₂)
    · refine ⟨S.diagVal x (C.orderEmbOfFin rfl i'), ?_⟩
      ext a b
      have h := congrFun (congrFun (S.blockMat_diag_eq x (C.orderEmbOfFin rfl i')) a) b
      exact (blockMat_apply _ _ _ _ _).trans
        ((Matrix.submatrix_apply x.1 (S.embedIdx C) (S.embedIdx C) ⟨i', a⟩ ⟨i', b⟩).trans
          ((blockMat_apply x.1 (C.orderEmbOfFin rfl i') (C.orderEmbOfFin rfl i') a b).symm.trans
            h))
    · have hblk : blockMat (x.1.submatrix (S.embedIdx C) (S.embedIdx C)) k' j' =
          blockMat x.1 (C.orderEmbOfFin rfl k') (C.orderEmbOfFin rfl j') := by
        ext a b
        exact (blockMat_apply _ _ _ _ _).trans
          ((Matrix.submatrix_apply x.1 (S.embedIdx C) (S.embedIdx C) ⟨k', a⟩ ⟨j', b⟩).trans
            (blockMat_apply x.1 (C.orderEmbOfFin rfl k') (C.orderEmbOfFin rfl j') a b).symm)
      rw [hblk]
      exact (S.mem_ambientSpace_iff.mp x.2).2.2 (C.orderEmbOfFin rfl k')
        (C.orderEmbOfFin rfl j') ((C.orderEmbOfFin rfl).strictMono hjk')⟩

end ConnectedOfIrreducible

/-- If `S.cone` is an irreducible homogeneous cone (with `0 < r`), then the block adjacency
graph `S.blockGraph` is connected. -/
theorem connected_of_isIrreducibleHomogeneousCone (hr : 0 < r)
    (hirr : IsIrreducibleHomogeneousCone S.cone) : S.blockGraph.Connected := by
  classical
  have _ : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  by_contra hnotconn
  have hnotpre : ¬ S.blockGraph.Preconnected := fun h => hnotconn ⟨h⟩
  let i₀ : Fin r := ⟨0, hr⟩
  let A : Finset (Fin r) := Finset.univ.filter fun j => S.blockGraph.Reachable i₀ j
  let B : Finset (Fin r) := Finset.univ.filter fun j => ¬ S.blockGraph.Reachable i₀ j
  have hA_pos : 0 < A.card := Finset.card_pos.mpr ⟨i₀, by simp [A]⟩
  have hB_pos : 0 < B.card := by
    refine Finset.card_pos.mpr ?_
    by_contra hBe
    rw [Finset.not_nonempty_iff_eq_empty] at hBe
    apply hnotpre
    intro u v
    have hreach_all : ∀ w : Fin r, S.blockGraph.Reachable i₀ w := fun w => by
      by_contra hnw
      have hmem : w ∈ B := by simp [B, hnw]
      rw [hBe] at hmem
      exact Finset.notMem_empty w hmem
    exact (hreach_all u).symm.trans (hreach_all v)
  have hmem_iff : ∀ j : Fin r, j ∈ A ↔ j ∉ B := fun j => by simp [A, B]
  have hno_cross : ∀ {k j : Fin r} (hjk : j < k), (j ∈ A ∧ k ∈ B) ∨ (j ∈ B ∧ k ∈ A) →
      S.space k j hjk = ⊥ := by
    intro k j hjk hsplit
    have hdim0 : S.dim k j hjk = 0 := by
      by_contra hpos
      have hadj : S.blockGraph.Adj j k := (S.blockGraph_adj_of_lt hjk).mpr (Nat.pos_of_ne_zero hpos)
      rcases hsplit with ⟨hjA, hkB⟩ | ⟨hjB, hkA⟩
      · exact (Finset.mem_filter.mp hkB).2 ((Finset.mem_filter.mp hjA).2.trans hadj.reachable)
      · exact (Finset.mem_filter.mp hjB).2 ((Finset.mem_filter.mp hkA).2.trans hadj.symm.reachable)
    rw [S.dim_def] at hdim0
    exact Submodule.finrank_eq_zero.mp hdim0
  have hcross_entry : ∀ (x : S.ambientSpace) (k j : Fin r),
      (k ∈ A ∧ j ∈ B) ∨ (k ∈ B ∧ j ∈ A) → ∀ a b, x.1 ⟨k, a⟩ ⟨j, b⟩ = 0 := by
    intro x k j hsplit a b
    rcases lt_trichotomy j k with hjk | rfl | hkj
    · have hmem := (S.mem_ambientSpace_iff.mp x.2).2.2 k j hjk
      have hsplit' : (j ∈ A ∧ k ∈ B) ∨ (j ∈ B ∧ k ∈ A) := by
        rcases hsplit with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr ⟨h2, h1⟩
        · exact Or.inl ⟨h2, h1⟩
      rw [hno_cross hjk hsplit', Submodule.mem_bot] at hmem
      exact (blockMat_apply x.1 k j a b).symm.trans (congrFun (congrFun hmem a) b)
    · rcases hsplit with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ((hmem_iff j).mp ‹j ∈ A› ‹j ∈ B›).elim
    · have hmem := (S.mem_ambientSpace_iff.mp x.2).2.2 j k hkj
      rw [hno_cross hkj hsplit, Submodule.mem_bot] at hmem
      have hsym := congrFun (congrFun (S.mem_ambientSpace_iff.mp x.2).1 ⟨k, a⟩) ⟨j, b⟩
      have h0 : x.1 ⟨j, b⟩ ⟨k, a⟩ = 0 :=
        (blockMat_apply x.1 j k b a).symm.trans (congrFun (congrFun hmem b) a)
      simpa [Matrix.transpose_apply, h0] using hsym.symm
  let VA : Submodule ℝ S.ambientSpace := LinearMap.range (S.embedAmbient A)
  let VB : Submodule ℝ S.ambientSpace := LinearMap.range (S.embedAmbient B)
  let eA : (S.restrict A).ambientSpace ≃ₗ[ℝ] VA :=
    LinearEquiv.ofInjective (S.embedAmbient A) (S.embedAmbient_injective A)
  let eB : (S.restrict B).ambientSpace ≃ₗ[ℝ] VB :=
    LinearEquiv.ofInjective (S.embedAmbient B) (S.embedAmbient_injective B)
  have hne_bot : ∀ (C : Finset (Fin r)), 0 < C.card →
      LinearMap.range (S.embedAmbient C) ≠ ⊥ := by
    intro C hC hbot
    have hmem : S.embedAmbient C (S.restrict C).idElem ∈ LinearMap.range (S.embedAmbient C) :=
      ⟨_, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    have h0 : (S.restrict C).idElem = 0 := S.embedAmbient_injective C (by simpa using hmem)
    have h1 := congrArg (fun z => (S.restrict C).diagVal z ⟨0, hC⟩) h0
    simp at h1
  have hdecomp : ∀ x : S.ambientSpace,
      S.embedAmbient A (S.restrictAmbient A x) + S.embedAmbient B (S.restrictAmbient B x) = x := by
    intro x
    apply Subtype.ext
    ext ⟨k, a⟩ ⟨j, b⟩
    change S.embedMat A (S.restrictAmbient A x).1 ⟨k, a⟩ ⟨j, b⟩ +
        S.embedMat B (S.restrictAmbient B x).1 ⟨k, a⟩ ⟨j, b⟩ = x.1 ⟨k, a⟩ ⟨j, b⟩
    by_cases hkA : k ∈ A
    · rw [S.embedMat_apply_of_not_mem_left B _ ((hmem_iff k).mp hkA), add_zero]
      by_cases hjA : j ∈ A
      · obtain ⟨k', rfl⟩ := exists_orderEmb_eq hkA
        obtain ⟨j', rfl⟩ := exists_orderEmb_eq hjA
        exact S.embedMat_apply_embedIdx A _ ⟨k', a⟩ ⟨j', b⟩
      · rw [S.embedMat_apply_of_not_mem_right A _ hjA]
        exact (hcross_entry x k j (Or.inl ⟨hkA, by simpa [hmem_iff] using hjA⟩) a b).symm
    · have hkB : k ∈ B := by simpa [hmem_iff] using hkA
      rw [S.embedMat_apply_of_not_mem_left A _ hkA, zero_add]
      by_cases hjB : j ∈ B
      · obtain ⟨k', rfl⟩ := exists_orderEmb_eq hkB
        obtain ⟨j', rfl⟩ := exists_orderEmb_eq hjB
        exact S.embedMat_apply_embedIdx B _ ⟨k', a⟩ ⟨j', b⟩
      · rw [S.embedMat_apply_of_not_mem_right B _ hjB]
        exact (hcross_entry x k j (Or.inr ⟨hkB, (hmem_iff j).mpr hjB⟩) a b).symm
  have hcompl : IsCompl VA VB := by
    refine ⟨?_, ?_⟩
    · rw [disjoint_iff, eq_bot_iff]
      rintro z ⟨⟨xA, rfl⟩, ⟨xB, hAB⟩⟩
      rw [Submodule.mem_bot]
      have hxA0 : xA = 0 := by
        apply Subtype.ext
        ext p₁ p₂
        have hpt := congrFun (congrFun (congrArg Subtype.val hAB) (S.embedIdx A p₁))
          (S.embedIdx A p₂)
        have hnotB : (S.embedIdx A p₁).1 ∉ B := (hmem_iff _).mp (S.embedIdx_fst_mem A p₁)
        have h0 := S.embedMat_apply_of_not_mem_left B xB.1 (idx₂ := S.embedIdx A p₂) hnotB
        change S.embedMat B xB.1 (S.embedIdx A p₁) (S.embedIdx A p₂) =
          S.embedMat A xA.1 (S.embedIdx A p₁) (S.embedIdx A p₂) at hpt
        rw [h0, S.embedMat_apply_embedIdx] at hpt
        exact hpt.symm
      rw [hxA0, map_zero]
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      rw [Submodule.mem_sup]
      exact ⟨_, ⟨S.restrictAmbient A x, rfl⟩, _, ⟨S.restrictAmbient B x, rfl⟩, hdecomp x⟩
  have hcone_eq : S.cone =
      {x | ∃ (x₁ : VA) (x₂ : VB), x₁ ∈ eA '' (S.restrict A).cone ∧
        x₂ ∈ eB '' (S.restrict B).cone ∧ (x₁ : S.ambientSpace) + (x₂ : S.ambientSpace) = x} := by
    ext x
    constructor
    · intro hx
      have hpd : x.1.PosDef := S.mem_cone_iff.mp hx
      exact ⟨eA (S.restrictAmbient A x), eB (S.restrictAmbient B x),
        ⟨_, ((S.restrict A).mem_cone_iff).mpr (hpd.submatrix (S.embedIdx_injective A)), rfl⟩,
        ⟨_, ((S.restrict B).mem_cone_iff).mpr (hpd.submatrix (S.embedIdx_injective B)), rfl⟩,
        hdecomp x⟩
    · rintro ⟨_, _, ⟨xA, hxA, rfl⟩, ⟨xB, hxB, rfl⟩, rfl⟩
      rw [S.mem_cone_iff, Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨?_, fun w hw => ?_⟩
      · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
        exact (S.mem_ambientSpace_iff.mp
          (((eA xA : VA) : S.ambientSpace) + ((eB xB : VB) : S.ambientSpace)).2).1
      · rw [star_trivial]
        have hquad : w ⬝ᵥ (((eA xA : VA) : S.ambientSpace) + ((eB xB : VB) : S.ambientSpace)).1 *ᵥ
            w = (w ∘ S.embedIdx A) ⬝ᵥ xA.1 *ᵥ (w ∘ S.embedIdx A) +
              (w ∘ S.embedIdx B) ⬝ᵥ xB.1 *ᵥ (w ∘ S.embedIdx B) := by
          change w ⬝ᵥ (S.embedMat A xA.1 + S.embedMat B xB.1) *ᵥ w = _
          rw [Matrix.add_mulVec, dotProduct_add, S.dotProduct_embedMat_mulVec A,
            S.dotProduct_embedMat_mulVec B]
        rw [hquad]
        have hA_pd : xA.1.PosDef := (S.restrict A).mem_cone_iff.mp hxA
        have hB_pd : xB.1.PosDef := (S.restrict B).mem_cone_iff.mp hxB
        have hA_nn : 0 ≤ (w ∘ S.embedIdx A) ⬝ᵥ xA.1 *ᵥ (w ∘ S.embedIdx A) := by
          simpa [star_trivial] using hA_pd.posSemidef.dotProduct_mulVec_nonneg (w ∘ S.embedIdx A)
        have hB_nn : 0 ≤ (w ∘ S.embedIdx B) ⬝ᵥ xB.1 *ᵥ (w ∘ S.embedIdx B) := by
          simpa [star_trivial] using hB_pd.posSemidef.dotProduct_mulVec_nonneg (w ∘ S.embedIdx B)
        by_cases hwA : w ∘ S.embedIdx A = 0
        · have hwB : w ∘ S.embedIdx B ≠ 0 := by
            intro h0
            apply hw
            ext ⟨i, a⟩
            by_cases hiA : i ∈ A
            · obtain ⟨i', rfl⟩ := exists_orderEmb_eq hiA
              exact congrFun hwA ⟨i', a⟩
            · obtain ⟨i', rfl⟩ := exists_orderEmb_eq (by simpa [hmem_iff] using hiA : i ∈ B)
              exact congrFun h0 ⟨i', a⟩
          have hB_pos : 0 < (w ∘ S.embedIdx B) ⬝ᵥ xB.1 *ᵥ (w ∘ S.embedIdx B) := by
            simpa [star_trivial] using hB_pd.dotProduct_mulVec_pos hwB
          linarith
        · have hA_pos : 0 < (w ∘ S.embedIdx A) ⬝ᵥ xA.1 *ᵥ (w ∘ S.embedIdx A) := by
            simpa [star_trivial] using hA_pd.dotProduct_mulVec_pos hwA
          linarith
  have hhomA : IsHomogeneousCone (eA '' (S.restrict A).cone) :=
    ((S.restrict A).isHomogeneousCone_cone hA_pos).of_linearEquiv eA
  have hhomB : IsHomogeneousCone (eB '' (S.restrict B).cone) :=
    ((S.restrict B).isHomogeneousCone_cone hB_pos).of_linearEquiv eB
  exact (isIrreducibleHomogeneousCone_iff.mp hirr).2
    ⟨VA, VB, eA '' (S.restrict A).cone, eB '' (S.restrict B).cone,
      hne_bot A hA_pos, hne_bot B hB_pos, hcompl, hhomA, hhomB, hcone_eq⟩

/-! ### Section 5: Main Characterization and Corollaries -/

/-- An Ishi homogeneous cone `S.cone` (`0 < r`) is irreducible if and only if its block
adjacency graph `S.blockGraph` is connected. -/
theorem isIrreducibleHomogeneousCone_iff_connected (hr : 0 < r) :
    IsIrreducibleHomogeneousCone S.cone ↔ S.blockGraph.Connected :=
  ⟨S.connected_of_isIrreducibleHomogeneousCone hr,
    S.isIrreducibleHomogeneousCone_of_connected hr⟩

/-- If every off-diagonal block subspace has positive dimension (and `0 < r`), then `S.cone` is
an irreducible homogeneous cone. -/
theorem isIrreducibleHomogeneousCone_of_pos_dim (hr : 0 < r)
    (hpos : ∀ k j (hjk : j < k), 0 < S.dim k j hjk) :
    IsIrreducibleHomogeneousCone S.cone := by
  have _ : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  rw [S.isIrreducibleHomogeneousCone_iff_connected hr]
  refine ⟨fun j k => ?_⟩
  rcases lt_trichotomy j k with hjk | rfl | hkj
  · exact ((S.blockGraph_adj_of_lt hjk).mpr (hpos k j hjk)).reachable
  · exact SimpleGraph.Reachable.refl j
  · exact ((S.blockGraph_adj_of_gt hkj).mpr (hpos j k hkj)).reachable

/-- For an irreducible homogeneous cone of rank `3`, at most one of the three off-diagonal
dimensions `d₂₁, d₃₁, d₃₂` can vanish (equivalently, at least two are strictly positive). -/
theorem rank3_at_most_one_zero_of_irreducible (S : IshiSystem 3)
    (hirr : IsIrreducibleHomogeneousCone S.cone) :
    (0 < S.dim 1 0 (by decide) ∧ 0 < S.dim 2 0 (by decide)) ∨
    (0 < S.dim 1 0 (by decide) ∧ 0 < S.dim 2 1 (by decide)) ∨
    (0 < S.dim 2 0 (by decide) ∧ 0 < S.dim 2 1 (by decide)) := by
  have hconn := S.connected_of_isIrreducibleHomogeneousCone (by decide) hirr
  have hdeg : ∀ v : Fin 3, ∃ w : Fin 3, S.blockGraph.Adj v w := by
    intro v
    obtain ⟨u, huv⟩ : ∃ u : Fin 3, v ≠ u := by
      fin_cases v
      · exact ⟨1, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
    obtain ⟨walk⟩ := hconn v u
    cases walk with
    | nil => exact (huv rfl).elim
    | @cons _ w _ hadj _ => exact ⟨w, hadj⟩
  have h0 : 0 < S.dim 1 0 (by decide) ∨ 0 < S.dim 2 0 (by decide) := by
    obtain ⟨w, hw⟩ := hdeg 0
    fin_cases w
    · exact (S.blockGraph.loopless.irrefl 0 hw).elim
    · exact Or.inl ((S.blockGraph_adj_of_lt (by decide : (0 : Fin 3) < 1)).mp hw)
    · exact Or.inr ((S.blockGraph_adj_of_lt (by decide : (0 : Fin 3) < 2)).mp hw)
  have h1 : 0 < S.dim 1 0 (by decide) ∨ 0 < S.dim 2 1 (by decide) := by
    obtain ⟨w, hw⟩ := hdeg 1
    fin_cases w
    · exact Or.inl ((S.blockGraph_adj_of_gt (by decide : (0 : Fin 3) < 1)).mp hw)
    · exact (S.blockGraph.loopless.irrefl 1 hw).elim
    · exact Or.inr ((S.blockGraph_adj_of_lt (by decide : (1 : Fin 3) < 2)).mp hw)
  have h2 : 0 < S.dim 2 0 (by decide) ∨ 0 < S.dim 2 1 (by decide) := by
    obtain ⟨w, hw⟩ := hdeg 2
    fin_cases w
    · exact Or.inl ((S.blockGraph_adj_of_gt (by decide : (0 : Fin 3) < 2)).mp hw)
    · exact Or.inr ((S.blockGraph_adj_of_gt (by decide : (1 : Fin 3) < 2)).mp hw)
    · exact (S.blockGraph.loopless.irrefl 2 hw).elim
  rcases h0 with h10 | h20
  · rcases h2 with h20' | h21
    · exact Or.inl ⟨h10, h20'⟩
    · exact Or.inr (Or.inl ⟨h10, h21⟩)
  · rcases h1 with h10 | h21
    · exact Or.inl ⟨h10, h20⟩
    · exact Or.inr (Or.inr ⟨h20, h21⟩)

end IshiSystem

end Papers.arxiv_2405_09089
