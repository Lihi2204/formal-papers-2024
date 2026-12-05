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

public import Papers.arxiv_2405_09089.BasicInvariants
public import Papers.arxiv_2405_09089.NakashimaAlg

/-!
# Column-`0` Orthogonal Gram-Schmidt Filtration for Nakashima's Degree Algorithm

This module develops the inductive `S.tail` compatibility of `nakashimaL`, `nakashimaEps`, and
`nakashimaSigma`, together with the column-`0` block Gram-Schmidt filtration on an Ishi system
`S : IshiSystem (r + 1)` that realizes the intermediate integer quantities `nakashimaL` as exact
`ℝ`-vector-space dimensions (`Module.finrank`) of orthogonal complements in `V_{m+1, 0}`.
-/

public section

namespace Papers.arxiv_2405_09089

open Matrix
open scoped BigOperators Matrix

namespace IshiSystem

/-! ### Section 1: Compatibility of Nakashima's Combinatorial Data with `S.tail` -/

section TailCombinatorics

private lemma ite_true {α : Sort*} {c : Prop} [Decidable c] (hc : c) {a b : α} :
    (if c then a else b) = a := by
  simp [hc]

private lemma ite_false {α : Sort*} {c : Prop} [Decidable c] (hc : ¬ c) {a b : α} :
    (if c then a else b) = b := by
  simp [hc]

private lemma dite_true {α : Sort*} {c : Prop} [Decidable c] (hc : c)
    {t : c → α} {e : ¬ c → α} : dite c t e = t hc := by
  simp [hc]

private lemma dite_false {α : Sort*} {c : Prop} [Decidable c] (hc : ¬ c)
    {t : c → α} {e : ¬ c → α} : dite c t e = e hc := by
  simp [hc]

variable {r : ℕ} (S : IshiSystem (r + 1))

/-- Structure constants of `S.tail` match the trailing block of `S.dimMat`. -/
theorem tail_dimMat (k j : Fin r) :
    S.tail.dimMat k j = S.dimMat k.succ j.succ := by
  by_cases hjk : j < k
  · have hjk' : j.succ < k.succ := Fin.succ_lt_succ_iff.mpr hjk
    rw [S.tail.dimMat_of_lt hjk, S.dimMat_of_lt hjk', S.tail.dim_def, S.dim_def]
    exact (S.tailSpaceEquiv hjk).symm.finrank_eq
  · have hkj : k ≤ j := not_lt.mp hjk
    have hkj' : k.succ ≤ j.succ := Fin.succ_le_succ_iff.mpr hkj
    rw [S.tail.dimMat_of_le hkj, S.dimMat_of_le hkj']

/-- Stepwise shift identity comparing `nakashimaL` on `S.tail.dimMat` and `S.dimMat`. -/
theorem nakashimaL_tail (i m : Fin r) (step : ℕ) :
    nakashimaL S.tail.dimMat i step m = nakashimaL S.dimMat i.succ (step + 1) m.succ := by
  induction step generalizing m with
  | zero =>
    rw [nakashimaL_zero, nakashimaL_eq_of_le S.dimMat i.succ (Nat.succ_pos i.1) m.succ]
    simp [Fin.succ_lt_succ_iff, S.tail_dimMat]
  | succ s ih =>
    rw [nakashimaL_succ, nakashimaL_succ]
    by_cases h : i.1 < s + 1 ∧ s + 1 < r
    · have h' : (i.succ).1 < (s + 1) + 1 ∧ (s + 1) + 1 < r + 1 :=
        ⟨Nat.succ_lt_succ h.1, Nat.succ_lt_succ h.2⟩
      let k : Fin r := ⟨s + 1, h.2⟩
      rw [dite_true h, dite_true h']
      change (if 0 < nakashimaL S.tail.dimMat i s k then
          nakashimaL S.tail.dimMat i s m -
            (if k < m then (S.tail.dimMat m k : ℤ) else 0)
        else nakashimaL S.tail.dimMat i s m) =
        (if 0 < nakashimaL S.dimMat i.succ (s + 1) k.succ then
          nakashimaL S.dimMat i.succ (s + 1) m.succ -
            (if k.succ < m.succ then (S.dimMat m.succ k.succ : ℤ) else 0)
        else nakashimaL S.dimMat i.succ (s + 1) m.succ)
      rw [← ih k, ← ih m, S.tail_dimMat m k]
      simp only [Fin.succ_lt_succ_iff]
    · have h' : ¬ ((i.succ).1 < (s + 1) + 1 ∧ (s + 1) + 1 < r + 1) := by
        rintro ⟨h1, h2⟩
        exact h ⟨Nat.lt_of_succ_lt_succ h1, Nat.lt_of_succ_lt_succ h2⟩
      rw [dite_false h, dite_false h', ih m]

/-- Trailing-block compatibility of `nakashimaEps`. -/
theorem nakashimaEps_tail (j i : Fin r) :
    nakashimaEps S.tail.dimMat j i = nakashimaEps S.dimMat j.succ i.succ := by
  by_cases hij : i < j
  · have hij' : i.succ < j.succ := Fin.succ_lt_succ_iff.mpr hij
    have hr_gt : 1 < r := by
      have : i.1 < j.1 := hij
      omega
    have hr_eq : (r - 1) + 1 = (r + 1) - 1 := by omega
    rw [nakashimaEps_def, nakashimaEps_def, S.nakashimaL_tail i j (r - 1), hr_eq]
    simp [hij, hij']
  · have hji : j ≤ i := not_lt.mp hij
    have hji' : j.succ ≤ i.succ := Fin.succ_le_succ_iff.mpr hji
    rw [nakashimaEps_eq_zero_of_le _ hji, nakashimaEps_eq_zero_of_le _ hji']

/-- Trailing submatrix of `nakashimaSigma S.dimMat` equals `nakashimaSigma S.tail.dimMat`. -/
theorem nakashimaSigma_tail_succ_succ (j k : Fin r) :
    nakashimaSigma S.dimMat j.succ k.succ = nakashimaSigma S.tail.dimMat j k := by
  let σ' : Matrix (Fin r) (Fin r) ℕ := fun a b => nakashimaSigma S.dimMat a.succ b.succ
  have hEq : σ' = nakashimaSigma S.tail.dimMat := by
    apply nakashimaSigma_eq_of_recurrence S.tail.dimMat
    · intro a
      exact nakashimaSigma_diag S.dimMat a.succ
    · intro a b hab
      exact nakashimaSigma_eq_zero_of_lt S.dimMat (Fin.succ_lt_succ_iff.mpr hab)
    · intro a b hba
      dsimp only [σ']
      rw [nakashimaSigma_recurrence S.dimMat (Fin.succ_lt_succ_iff.mpr hba)]
      symm
      refine Finset.sum_nbij Fin.succ ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact ⟨Fin.succ_le_succ_iff.mpr hi.1, Fin.succ_lt_succ_iff.mpr hi.2⟩
      · intro i₁ _ i₂ _ h12
        exact Fin.succ_injective _ h12
      · intro i' hi'
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi'
        cases i' using Fin.cases with
        | zero =>
          exfalso
          exact Nat.not_lt_zero _ (lt_of_lt_of_le (Fin.succ_pos b) hi'.1)
        | succ i =>
          refine ⟨i, ?_, rfl⟩
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨Fin.succ_le_succ_iff.mp hi'.1, Fin.succ_lt_succ_iff.mp hi'.2⟩
      · intro i _
        rw [S.nakashimaEps_tail a i]
  exact congrFun (congrFun hEq j) k

/-- Column-`0` identity expressing `nakashimaSigma S.dimMat k.succ 0` via `S.tail`. -/
theorem nakashimaSigma_succ_zero_eq_sum (k : Fin r) :
    nakashimaSigma S.dimMat k.succ 0 =
      ∑ m : Fin r, nakashimaSigma S.tail.dimMat k m * nakashimaEps S.dimMat m.succ 0 := by
  have hstrong : ∀ n (a : Fin r), a.1 = n →
      nakashimaSigma S.dimMat a.succ 0 =
        ∑ m : Fin r, nakashimaSigma S.tail.dimMat a m * nakashimaEps S.dimMat m.succ 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro a han
      rw [nakashimaSigma_recurrence S.dimMat (Fin.succ_pos a)]
      have hsplitL :
          ∑ i' ∈ Finset.univ.filter (fun i' : Fin (r + 1) => 0 ≤ i' ∧ i' < a.succ),
              nakashimaEps S.dimMat a.succ i' * nakashimaSigma S.dimMat i' 0 =
            nakashimaEps S.dimMat a.succ 0 +
              ∑ j ∈ Finset.univ.filter (fun j : Fin r => j < a),
                nakashimaEps S.tail.dimMat a j * nakashimaSigma S.dimMat j.succ 0 := by
        have hset : Finset.univ.filter (fun i' : Fin (r + 1) => 0 ≤ i' ∧ i' < a.succ) =
            insert 0 ((Finset.univ.filter (fun j : Fin r => j < a)).map
              ⟨Fin.succ, Fin.succ_injective _⟩) := by
          ext i'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.zero_le, Finset.mem_insert,
            Finset.mem_map, Function.Embedding.coeFn_mk]
          cases i' using Fin.cases with
          | zero => simp [Fin.succ_pos]
          | succ j => simp [Fin.succ_ne_zero, Fin.succ_lt_succ_iff]
        have hnotmem : (0 : Fin (r + 1)) ∉
            (Finset.univ.filter (fun j : Fin r => j < a)).map
              ⟨Fin.succ, Fin.succ_injective _⟩ := by
          simp [Fin.succ_ne_zero]
        rw [hset, Finset.sum_insert hnotmem, nakashimaSigma_diag, mul_one, Finset.sum_map]
        congr 1
        exact Finset.sum_congr rfl fun j _ => by
          dsimp only [Function.Embedding.coeFn_mk]
          rw [S.nakashimaEps_tail a j]
      rw [hsplitL]
      have hL_ih :
          ∑ j ∈ Finset.univ.filter (fun j : Fin r => j < a),
              nakashimaEps S.tail.dimMat a j * nakashimaSigma S.dimMat j.succ 0 =
            ∑ j ∈ Finset.univ.filter (fun j : Fin r => j < a),
              ∑ m ∈ Finset.univ.filter (fun m : Fin r => m < a),
                nakashimaEps S.tail.dimMat a j *
                  (nakashimaSigma S.tail.dimMat j m * nakashimaEps S.dimMat m.succ 0) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have hjn : j.1 < n := by omega
        rw [ih j.1 hjn j rfl, Finset.mul_sum]
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) ?_
        intro m _ hm
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hm
        have hjm : j < m := lt_of_lt_of_le hj hm
        rw [nakashimaSigma_eq_zero_of_lt _ hjm, zero_mul, mul_zero]
      rw [hL_ih]
      have hsplitR :
          ∑ m : Fin r, nakashimaSigma S.tail.dimMat a m * nakashimaEps S.dimMat m.succ 0 =
            nakashimaEps S.dimMat a.succ 0 +
              ∑ m ∈ Finset.univ.filter (fun m : Fin r => m < a),
                nakashimaSigma S.tail.dimMat a m * nakashimaEps S.dimMat m.succ 0 := by
        have hsub :
            ∑ m : Fin r, nakashimaSigma S.tail.dimMat a m * nakashimaEps S.dimMat m.succ 0 =
              ∑ m ∈ insert a (Finset.univ.filter (fun m : Fin r => m < a)),
                nakashimaSigma S.tail.dimMat a m * nakashimaEps S.dimMat m.succ 0 := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) ?_
          intro m _ hm
          simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
            not_or, not_lt] at hm
          have ham : a < m := lt_of_le_of_ne hm.2 (Ne.symm hm.1)
          rw [nakashimaSigma_eq_zero_of_lt _ ham, zero_mul]
        have hnotmem : a ∉ Finset.univ.filter (fun m : Fin r => m < a) := by simp
        rw [hsub, Finset.sum_insert hnotmem, nakashimaSigma_diag, one_mul]
      rw [hsplitR]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m hm => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
      rw [nakashimaSigma_recurrence S.tail.dimMat hm, Finset.sum_mul]
      have hsub_j :
          Finset.univ.filter (fun j : Fin r => m ≤ j ∧ j < a) ⊆
            Finset.univ.filter (fun j : Fin r => j < a) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact hj.2
      refine (Finset.sum_subset hsub_j ?_).symm.trans ?_
      · intro j hj hjm
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hjm
        have hlt : j < m := not_le.mp fun hle => hjm ⟨hle, hj⟩
        rw [nakashimaSigma_eq_zero_of_lt _ hlt, zero_mul, mul_zero]
      · exact Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm
  exact hstrong k.1 k rfl

end TailCombinatorics

/-! ### Section 2: Column-`0` Orthogonal Gram-Schmidt Filtration -/

section ColZeroGramSchmidt

variable {r : ℕ} (S : IshiSystem (r + 1))

/-- Type of column-`0` off-diagonal block vectors on `S : IshiSystem (r + 1)`. -/
abbrev ColZeroVec : Type :=
  ∀ m : Fin r, S.space m.succ 0 (Fin.succ_pos m)

/-- Right multiplication `X ↦ X * Eᵀ` sending `V_{m+1, 0}` into `V_{m+1, p+1}` (`p < m`). -/
noncomputable def mulRightTMap {p m : Fin r} (E : S.space p.succ 0 (Fin.succ_pos p))
    (hpm : p < m) :
    S.space m.succ 0 (Fin.succ_pos m) →ₗ[ℝ]
      S.space m.succ p.succ (Fin.succ_lt_succ_iff.mpr hpm) where
  toFun X := ⟨X.1 * E.1ᵀ,
    S.v2 (Fin.succ_pos p) (Fin.succ_lt_succ_iff.mpr hpm) X.2 E.2⟩
  map_add' X Y := by apply Subtype.ext; simp [Matrix.add_mul]
  map_smul' c X := by apply Subtype.ext; simp [Matrix.smul_mul]

/-- Matrix value of `S.mulRightTMap`. -/
@[simp]
theorem coe_mulRightTMap {p m : Fin r} (E : S.space p.succ 0 (Fin.succ_pos p))
    (hpm : p < m) (X : S.space m.succ 0 (Fin.succ_pos m)) :
    (S.mulRightTMap E hpm X).1 = X.1 * E.1ᵀ := by
  rfl

/-- Right multiplication `W ↦ W * E` sending `V_{m+1, p+1}` into `V_{m+1, 0}` (`p < m`). -/
noncomputable def mulRightMap {p m : Fin r} (E : S.space p.succ 0 (Fin.succ_pos p))
    (hpm : p < m) :
    S.space m.succ p.succ (Fin.succ_lt_succ_iff.mpr hpm) →ₗ[ℝ]
      S.space m.succ 0 (Fin.succ_pos m) where
  toFun W := ⟨W.1 * E.1,
    S.v1 (Fin.succ_pos p) (Fin.succ_lt_succ_iff.mpr hpm) W.2 E.2⟩
  map_add' W₁ W₂ := by apply Subtype.ext; simp [Matrix.add_mul]
  map_smul' c W := by apply Subtype.ext; simp [Matrix.smul_mul]

/-- Matrix value of `S.mulRightMap`. -/
@[simp]
theorem coe_mulRightMap {p m : Fin r} (E : S.space p.succ 0 (Fin.succ_pos p))
    (hpm : p < m) (W : S.space m.succ p.succ (Fin.succ_lt_succ_iff.mpr hpm)) :
    (S.mulRightMap E hpm W).1 = W.1 * E.1 := by
  rfl

/-- Normalization of `w ∈ V_{q+1, 0}` with respect to `S.blockInner`. -/
noncomputable def gsNormed {q : Fin r} (w : S.space q.succ 0 (Fin.succ_pos q)) :
    S.space q.succ 0 (Fin.succ_pos q) :=
  if S.blockInner (Fin.succ_pos q) w w = 0 then 0
  else (Real.sqrt (S.blockInner (Fin.succ_pos q) w w))⁻¹ • w

private lemma gsNormed_eq_zero_iff {q : Fin r} (w : S.space q.succ 0 (Fin.succ_pos q)) :
    S.gsNormed w = 0 ↔ w = 0 := by
  dsimp only [gsNormed]
  by_cases hw : w = 0
  · subst hw; simp
  · have hpos : 0 < S.blockInner (Fin.succ_pos q) w w :=
      lt_of_le_of_ne (S.blockInner_self_nonneg _ w)
        (Ne.symm ((S.blockInner_self_eq_zero_iff _ w).not.mpr hw))
    have hne : S.blockInner (Fin.succ_pos q) w w ≠ 0 := ne_of_gt hpos
    have hsqrt : (Real.sqrt (S.blockInner (Fin.succ_pos q) w w))⁻¹ ≠ 0 :=
      inv_ne_zero (Real.sqrt_ne_zero'.mpr hpos)
    simp [hne, hsqrt, hw]

private lemma mul_transpose_gsNormed {q : Fin r} {w : S.space q.succ 0 (Fin.succ_pos q)}
    (hw : w ≠ 0) :
    (S.gsNormed w).1 * (S.gsNormed w).1ᵀ = 1 := by
  have hpos : 0 < S.blockInner (Fin.succ_pos q) w w :=
    lt_of_le_of_ne (S.blockInner_self_nonneg _ w)
      (Ne.symm ((S.blockInner_self_eq_zero_iff _ w).not.mpr hw))
  have hne : S.blockInner (Fin.succ_pos q) w w ≠ 0 := ne_of_gt hpos
  dsimp only [gsNormed]
  rw [ite_false hne]
  simp only [SetLike.val_smul, Matrix.smul_mul, Matrix.transpose_smul, Matrix.mul_smul, smul_smul,
    S.mul_transpose_self_eq (Fin.succ_pos q) w]
  have hsq : Real.sqrt (S.blockInner (Fin.succ_pos q) w w) *
      Real.sqrt (S.blockInner (Fin.succ_pos q) w w) = S.blockInner (Fin.succ_pos q) w w :=
    Real.mul_self_sqrt hpos.le
  rw [← mul_assoc, ← mul_inv, hsq, inv_mul_cancel₀ hne, one_smul]

private lemma blockInner_gsNormed_self {q : Fin r} {w : S.space q.succ 0 (Fin.succ_pos q)}
    (hw : w ≠ 0) :
    S.blockInner (Fin.succ_pos q) (S.gsNormed w) (S.gsNormed w) = 1 := by
  have h1 := S.mul_transpose_self_eq (Fin.succ_pos q) (S.gsNormed w)
  rw [S.mul_transpose_gsNormed hw] at h1
  have hpt := congrFun (congrFun h1 ⟨0, S.hn q.succ⟩) ⟨0, S.hn q.succ⟩
  simpa using hpt.symm

private lemma eq_sqrt_smul_gsNormed {q : Fin r} (w : S.space q.succ 0 (Fin.succ_pos q)) :
    w = Real.sqrt (S.blockInner (Fin.succ_pos q) w w) • S.gsNormed w := by
  dsimp only [gsNormed]
  by_cases h0 : S.blockInner (Fin.succ_pos q) w w = 0
  · rw [ite_true h0, smul_zero, (S.blockInner_self_eq_zero_iff _ w).mp h0]
  · have hpos : 0 < S.blockInner (Fin.succ_pos q) w w :=
      lt_of_le_of_ne (S.blockInner_self_nonneg _ w) (Ne.symm h0)
    rw [ite_false h0, smul_smul, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr hpos), one_smul]

/-- Iterative Gram-Schmidt elimination along column `0`. -/
noncomputable def gsStep (v : S.ColZeroVec) : ℕ → S.ColZeroVec
  | 0 => v
  | s + 1 =>
    let prev := gsStep v s
    fun m =>
      if hs : s < m.1 then
        let p : Fin r := ⟨s, lt_trans hs m.2⟩
        let hpm : p < m := hs
        let e := S.gsNormed (prev p)
        prev m - S.mulRightMap e hpm (S.mulRightTMap e hpm (prev m))
      else prev m

/-- Stabilized diagonal Gram-Schmidt vector at row `q`. -/
noncomputable def gsDiag (v : S.ColZeroVec) (q : Fin r) : S.space q.succ 0 (Fin.succ_pos q) :=
  S.gsStep v q.1 q

/-- Normalized Gram-Schmidt unit vector at row `q`. -/
noncomputable def gsUnit (v : S.ColZeroVec) (q : Fin r) : S.space q.succ 0 (Fin.succ_pos q) :=
  S.gsNormed (S.gsDiag v q)

/-- `S.gsUnit v q = 0` iff `S.gsDiag v q = 0`. -/
theorem gsUnit_eq_zero_iff (v : S.ColZeroVec) (q : Fin r) :
    S.gsUnit v q = 0 ↔ S.gsDiag v q = 0 :=
  S.gsNormed_eq_zero_iff (S.gsDiag v q)

/-- Nonzero diagonal Gram-Schmidt vectors normalize to orthogonal isometries `E * Eᵀ = 1`. -/
theorem mul_transpose_gsUnit {v : S.ColZeroVec} {q : Fin r} (hq : S.gsDiag v q ≠ 0) :
    (S.gsUnit v q).1 * (S.gsUnit v q).1ᵀ = 1 :=
  S.mul_transpose_gsNormed hq

/-- Nonzero diagonal Gram-Schmidt vectors normalize to unit block-norm. -/
theorem blockInner_gsUnit_self {v : S.ColZeroVec} {q : Fin r} (hq : S.gsDiag v q ≠ 0) :
    S.blockInner (Fin.succ_pos q) (S.gsUnit v q) (S.gsUnit v q) = 1 :=
  S.blockInner_gsNormed_self hq

/-- Polar decomposition of `S.gsDiag v q` along `S.gsUnit v q`. -/
theorem gsDiag_eq_sqrt_smul_gsUnit (v : S.ColZeroVec) (q : Fin r) :
    S.gsDiag v q =
      Real.sqrt (S.blockInner (Fin.succ_pos q) (S.gsDiag v q) (S.gsDiag v q)) • S.gsUnit v q :=
  S.eq_sqrt_smul_gsNormed (S.gsDiag v q)

/-- Stabilization of `S.gsStep v s m` once `m.1 ≤ s`. -/
theorem gsStep_eq_of_le (v : S.ColZeroVec) (m : Fin r) {s : ℕ} (hms : m.1 ≤ s) :
    S.gsStep v s m = S.gsDiag v m := by
  induction s with
  | zero =>
    have hm0 : m.1 = 0 := by omega
    dsimp only [gsDiag]
    rw [hm0]
  | succ t ih =>
    by_cases hmt : m.1 ≤ t
    · dsimp only [gsStep]
      have hnot : ¬ t < m.1 := not_lt.mpr hmt
      rw [dite_false hnot]
      exact ih hmt
    · have hmeq : m.1 = t + 1 := by omega
      dsimp only [gsDiag]
      rw [hmeq]

private lemma gsStep_congr_prefix {v₁ v₂ : S.ColZeroVec} {s : ℕ} {m : Fin r}
    (hp : ∀ p : Fin r, p.1 < s → v₁ p = v₂ p) (hm : v₁ m = v₂ m) :
    S.gsStep v₁ s m = S.gsStep v₂ s m := by
  induction s generalizing m with
  | zero => exact hm
  | succ t ih =>
    dsimp only [gsStep]
    by_cases ht : t < m.1
    · let p : Fin r := ⟨t, lt_trans ht m.2⟩
      have hprev_m : S.gsStep v₁ t m = S.gsStep v₂ t m :=
        ih (fun q hq => hp q (Nat.lt_succ_of_lt hq)) hm
      have hprev_p : S.gsStep v₁ t p = S.gsStep v₂ t p :=
        ih (fun q hq => hp q (Nat.lt_succ_of_lt hq)) (hp p (Nat.lt_succ_self t))
      simp only [ht, ↓reduceDIte, p, hprev_m, hprev_p]
    · simp only [ht, ↓reduceDIte]
      exact ih (fun q hq => hp q (Nat.lt_succ_of_lt hq)) hm

private lemma gsDiag_congr_le {v₁ v₂ : S.ColZeroVec} {q : Fin r}
    (h : ∀ p : Fin r, p ≤ q → v₁ p = v₂ p) :
    S.gsDiag v₁ q = S.gsDiag v₂ q :=
  S.gsStep_congr_prefix (fun p hp => h p (le_of_lt hp)) (h q (le_refl q))

private lemma gsStep_orth_props (v : S.ColZeroVec) :
    ∀ s : ℕ,
      (∀ p₁ p₂ : Fin r, p₁ < p₂ → p₂.1 < s → (S.gsUnit v p₂).1 * (S.gsUnit v p₁).1ᵀ = 0) ∧
      (∀ p m : Fin r, p.1 < s → p < m → (S.gsStep v s m).1 * (S.gsUnit v p).1ᵀ = 0)
  | 0 => ⟨fun _ _ _ h => (Nat.not_lt_zero _ h).elim, fun _ _ h => (Nat.not_lt_zero _ h).elim⟩
  | s + 1 => by
    obtain ⟨ih_unit, ih_step⟩ := gsStep_orth_props v s
    have h_unit' : ∀ p₁ p₂ : Fin r, p₁ < p₂ → p₂.1 < s + 1 →
        (S.gsUnit v p₂).1 * (S.gsUnit v p₁).1ᵀ = 0 := by
      intro p₁ p₂ hp12 hp2s
      by_cases hlt : p₂.1 < s
      · exact ih_unit p₁ p₂ hp12 hlt
      · have hp2_eq : p₂.1 = s := by omega
        have hp1_lt : p₁.1 < s := by
          have : p₁.1 < p₂.1 := hp12
          omega
        have hdiag_orth : (S.gsDiag v p₂).1 * (S.gsUnit v p₁).1ᵀ = 0 := by
          dsimp only [gsDiag]
          rw [hp2_eq]
          exact ih_step p₁ p₂ hp1_lt hp12
        have hu2 : S.gsUnit v p₂ = S.gsNormed (S.gsDiag v p₂) := rfl
        rw [hu2]
        dsimp only [gsNormed]
        split_ifs
        · simp
        · rw [SetLike.val_smul, Matrix.smul_mul, hdiag_orth, smul_zero]
    refine ⟨h_unit', fun p m hps hpm => ?_⟩
    dsimp only [gsStep]
    by_cases hsm : s < m.1
    · let q : Fin r := ⟨s, lt_trans hsm m.2⟩
      have hprev_q : S.gsStep v s q = S.gsDiag v q := S.gsStep_eq_of_le v q (le_refl s)
      simp only [hsm, ↓reduceDIte]
      change ((S.gsStep v s m).1 -
          (((S.gsStep v s m).1 * (S.gsNormed (S.gsStep v s q)).1ᵀ) *
            (S.gsNormed (S.gsStep v s q)).1)) * (S.gsUnit v p).1ᵀ = 0
      rw [hprev_q]
      change ((S.gsStep v s m).1 -
          (((S.gsStep v s m).1 * (S.gsUnit v q).1ᵀ) * (S.gsUnit v q).1)) *
        (S.gsUnit v p).1ᵀ = 0
      rw [Matrix.sub_mul, Matrix.mul_assoc]
      by_cases hpq : p = q
      · rw [hpq]
        by_cases h0 : S.gsDiag v q = 0
        · have hu0 : S.gsUnit v q = 0 := (S.gsNormed_eq_zero_iff _).mpr h0
          simp [hu0]
        · have hu1 : (S.gsUnit v q).1 * (S.gsUnit v q).1ᵀ = 1 := S.mul_transpose_gsUnit h0
          rw [hu1, Matrix.mul_one, sub_self]
      · have hp_lt_s : p.1 < s := by
          have hne : p.1 ≠ s := fun heq => hpq (Fin.ext heq)
          omega
        have hp_lt_q : p < q := hp_lt_s
        rw [ih_step p m hp_lt_s hpm, h_unit' p q hp_lt_q (Nat.lt_succ_self s), Matrix.mul_zero,
          sub_zero]
    · simp only [hsm, ↓reduceDIte]
      have hp_lt_s : p.1 < s := by
        have : p.1 < m.1 := hpm
        omega
      exact ih_step p m hp_lt_s hpm

/-- Mutual block-orthogonality of distinct normalized Gram-Schmidt vectors `S.gsUnit v p`. -/
theorem gsUnit_mul_transpose_eq_zero_of_ne (v : S.ColZeroVec) {p₁ p₂ : Fin r}
    (hne : p₁ ≠ p₂) :
    (S.gsUnit v p₁).1 * (S.gsUnit v p₂).1ᵀ = 0 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h := (S.gsStep_orth_props v r).1 p₁ p₂ hlt p₂.2
    have hT := congrArg Matrix.transpose h
    simpa [Matrix.transpose_mul, Matrix.transpose_transpose] using hT
  · exact (S.gsStep_orth_props v r).1 p₂ p₁ hgt p₁.2

/-- Single orthogonal projection term onto `S.gsUnit v p` inside `V_{m+1, 0}`. -/
noncomputable def gsProjTerm (v : S.ColZeroVec) (m p : Fin r) :
    S.space m.succ 0 (Fin.succ_pos m) :=
  if hpm : p < m then
    S.mulRightMap (S.gsUnit v p) hpm (S.mulRightTMap (S.gsUnit v p) hpm (v m))
  else 0

/-- Evaluation of `S.gsProjTerm v m p` when `p < m`. -/
theorem gsProjTerm_of_lt (v : S.ColZeroVec) {m p : Fin r} (hpm : p < m) :
    S.gsProjTerm v m p =
      S.mulRightMap (S.gsUnit v p) hpm (S.mulRightTMap (S.gsUnit v p) hpm (v m)) := by
  dsimp only [gsProjTerm]
  exact dite_true hpm

/-- Non-recursive expansion of `S.gsStep v s m` as `v m` minus orthogonal projection terms. -/
theorem gsStep_eq_sub_sum (v : S.ColZeroVec) (s : ℕ) (m : Fin r) :
    S.gsStep v s m =
      v m - ∑ p ∈ Finset.univ.filter (fun p : Fin r => p.1 < s ∧ p < m), S.gsProjTerm v m p := by
  induction s with
  | zero =>
    have hempty : Finset.univ.filter (fun p : Fin r => p.1 < 0 ∧ p < m) = ∅ := by
      ext p; simp
    dsimp only [gsStep]
    rw [hempty, Finset.sum_empty, sub_zero]
  | succ t ih =>
    dsimp only [gsStep]
    by_cases htm : t < m.1
    · let q : Fin r := ⟨t, lt_trans htm m.2⟩
      have hqm : q < m := htm
      have hprev_q : S.gsStep v t q = S.gsDiag v q := S.gsStep_eq_of_le v q (le_refl t)
      simp only [htm, ↓reduceDIte]
      change S.gsStep v t m -
        S.mulRightMap (S.gsNormed (S.gsStep v t q)) hqm
          (S.mulRightTMap (S.gsNormed (S.gsStep v t q)) hqm (S.gsStep v t m)) = _
      rw [hprev_q]
      change S.gsStep v t m -
        S.mulRightMap (S.gsUnit v q) hqm (S.mulRightTMap (S.gsUnit v q) hqm (S.gsStep v t m)) = _
      have hkill : S.mulRightTMap (S.gsUnit v q) hqm (S.gsStep v t m) =
          S.mulRightTMap (S.gsUnit v q) hqm (v m) := by
        rw [ih, map_sub, map_sum]
        have hsum0 : ∑ p ∈ Finset.univ.filter (fun p : Fin r => p.1 < t ∧ p < m),
            S.mulRightTMap (S.gsUnit v q) hqm (S.gsProjTerm v m p) = 0 := by
          refine Finset.sum_eq_zero fun p hp => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          have hpq : p ≠ q := fun heq => Nat.ne_of_lt hp.1 (congrArg Fin.val heq)
          dsimp only [gsProjTerm]
          rw [dite_true hp.2]
          apply Subtype.ext
          change (((v m).1 * (S.gsUnit v p).1ᵀ) * (S.gsUnit v p).1) * (S.gsUnit v q).1ᵀ = 0
          rw [Matrix.mul_assoc, S.gsUnit_mul_transpose_eq_zero_of_ne v hpq, Matrix.mul_zero]
        rw [hsum0, sub_zero]
      have hfilter :
          Finset.univ.filter (fun p : Fin r => p.1 < t + 1 ∧ p < m) =
            insert q (Finset.univ.filter (fun p : Fin r => p.1 < t ∧ p < m)) := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        constructor
        · rintro ⟨hpt, hpm⟩
          by_cases h : p.1 = t
          · exact Or.inl h
          · exact Or.inr ⟨by omega, hpm⟩
        · rintro (h | ⟨hpt, hpm⟩)
          · have hq_val : q.1 = t := rfl
            rw [hq_val] at h
            exact ⟨by omega, show p.1 < m.1 by omega⟩
          · exact ⟨by omega, hpm⟩
      have hnotmem : q ∉ Finset.univ.filter (fun p : Fin r => p.1 < t ∧ p < m) := by simp [q]
      rw [hkill, ih, hfilter, Finset.sum_insert hnotmem, S.gsProjTerm_of_lt v hqm]
      abel
    · simp only [htm, ↓reduceDIte]
      have hfilter :
          Finset.univ.filter (fun p : Fin r => p.1 < t + 1 ∧ p < m) =
            Finset.univ.filter (fun p : Fin r => p.1 < t ∧ p < m) := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hpt, hpm⟩
          have : p.1 < m.1 := hpm
          exact ⟨by omega, hpm⟩
        · rintro ⟨hpt, hpm⟩
          exact ⟨by omega, hpm⟩
      rw [hfilter, ih]

/-- Subspace of `V_{m+1, 0}` orthogonal to `{gsUnit v p | p.1 < s ∧ p < m}`. -/
noncomputable def orthSubspace (v : S.ColZeroVec) (s : ℕ) (m : Fin r) :
    Submodule ℝ (S.space m.succ 0 (Fin.succ_pos m)) where
  carrier := {X | ∀ p : Fin r, p.1 < s → p < m → X.1 * (S.gsUnit v p).1ᵀ = 0}
  zero_mem' _ _ _ := by simp
  add_mem' {X Y} hX hY p hps hpm := by
    rw [Submodule.coe_add, Matrix.add_mul, hX p hps hpm, hY p hps hpm, add_zero]
  smul_mem' c {X} hX p hps hpm := by
    rw [SetLike.val_smul, Matrix.smul_mul, hX p hps hpm, smul_zero]

/-- Index type of active column-`0` Gram-Schmidt directions below `m` at stage `s`. -/
abbrev ActiveIdx (v : S.ColZeroVec) (s : ℕ) (m : Fin r) : Type :=
  {p : Fin r // p < m ∧ p.1 < s ∧ S.gsDiag v p ≠ 0}

/-- Direct-sum decomposition of `V_{m+1, 0}` into `orthSubspace v s m` and active blocks
`V_{m+1, p+1}`. -/
noncomputable def orthDecompEquiv (v : S.ColZeroVec) (s : ℕ) (m : Fin r) :
    S.space m.succ 0 (Fin.succ_pos m) ≃ₗ[ℝ]
      S.orthSubspace v s m ×
        (∀ p : S.ActiveIdx v s m,
          S.space m.succ p.1.succ (Fin.succ_lt_succ_iff.mpr p.2.1)) := by
  classical
  refine
    { toFun := fun X =>
        (⟨X - ∑ p : S.ActiveIdx v s m,
            S.mulRightMap (S.gsUnit v p.1) p.2.1 (S.mulRightTMap (S.gsUnit v p.1) p.2.1 X),
          fun q hqs hqm => by
            by_cases hq0 : S.gsDiag v q = 0
            · have hu0 : S.gsUnit v q = 0 := (S.gsNormed_eq_zero_iff _).mpr hq0
              simp [hu0]
            · let qIdx : S.ActiveIdx v s m := ⟨q, hqm, hqs, hq0⟩
              rw [Submodule.coe_sub, Submodule.coe_sum, Matrix.sub_mul, Matrix.sum_mul,
                Finset.sum_eq_single qIdx]
              · change X.1 * (S.gsUnit v q).1ᵀ -
                    ((X.1 * (S.gsUnit v q).1ᵀ) * (S.gsUnit v q).1) * (S.gsUnit v q).1ᵀ = 0
                rw [Matrix.mul_assoc, S.mul_transpose_gsUnit hq0, Matrix.mul_one, sub_self]
              · intro p _ hpne
                have hpq : p.1 ≠ q := fun heq => hpne (Subtype.ext heq)
                change (((X.1 * (S.gsUnit v p.1).1ᵀ) * (S.gsUnit v p.1).1) *
                    (S.gsUnit v q).1ᵀ) = 0
                rw [Matrix.mul_assoc, S.gsUnit_mul_transpose_eq_zero_of_ne v hpq, Matrix.mul_zero]
              · intro habs; exact absurd (Finset.mem_univ qIdx) habs⟩,
        fun p => S.mulRightTMap (S.gsUnit v p.1) p.2.1 X)
      invFun := fun yf =>
        yf.1.1 + ∑ p : S.ActiveIdx v s m, S.mulRightMap (S.gsUnit v p.1) p.2.1 (yf.2 p)
      left_inv := fun X => sub_add_cancel _ _
      right_inv := fun ⟨Y, f⟩ => by
        have hT : ∀ p : S.ActiveIdx v s m,
            S.mulRightTMap (S.gsUnit v p.1) p.2.1
              (Y.1 + ∑ p' : S.ActiveIdx v s m, S.mulRightMap (S.gsUnit v p'.1) p'.2.1 (f p')) =
              f p := by
          intro p
          rw [map_add, map_sum]
          have hY0 : S.mulRightTMap (S.gsUnit v p.1) p.2.1 Y.1 = 0 := by
            apply Subtype.ext
            exact Y.2 p.1 p.2.2.1 p.2.1
          rw [hY0, zero_add, Finset.sum_eq_single p]
          · apply Subtype.ext
            change ((f p).1 * (S.gsUnit v p.1).1) * (S.gsUnit v p.1).1ᵀ = (f p).1
            rw [Matrix.mul_assoc, S.mul_transpose_gsUnit p.2.2.2, Matrix.mul_one]
          · intro p' _ hp'
            have hne : p'.1 ≠ p.1 := fun heq => hp' (Subtype.ext heq)
            apply Subtype.ext
            change ((f p').1 * (S.gsUnit v p'.1).1) * (S.gsUnit v p.1).1ᵀ = 0
            rw [Matrix.mul_assoc, S.gsUnit_mul_transpose_eq_zero_of_ne v hne, Matrix.mul_zero]
          · intro habs; exact absurd (Finset.mem_univ p) habs
        refine Prod.ext (Subtype.ext ?_) (funext fun p => hT p)
        change Y.1 + ∑ p : S.ActiveIdx v s m, S.mulRightMap (S.gsUnit v p.1) p.2.1 (f p) -
            ∑ p : S.ActiveIdx v s m,
              S.mulRightMap (S.gsUnit v p.1) p.2.1
                (S.mulRightTMap (S.gsUnit v p.1) p.2.1
                  (Y.1 + ∑ p' : S.ActiveIdx v s m,
                    S.mulRightMap (S.gsUnit v p'.1) p'.2.1 (f p'))) = Y.1
        simp_rw [hT]
        exact add_sub_cancel_right _ _
      map_add' := fun X₁ X₂ => by
        refine Prod.ext (Subtype.ext ?_) (funext fun p => map_add _ X₁ X₂)
        change (X₁ + X₂) - ∑ p : S.ActiveIdx v s m,
            S.mulRightMap (S.gsUnit v p.1) p.2.1
              (S.mulRightTMap (S.gsUnit v p.1) p.2.1 (X₁ + X₂)) =
          (X₁ - ∑ p : S.ActiveIdx v s m,
            S.mulRightMap (S.gsUnit v p.1) p.2.1 (S.mulRightTMap (S.gsUnit v p.1) p.2.1 X₁)) +
          (X₂ - ∑ p : S.ActiveIdx v s m,
            S.mulRightMap (S.gsUnit v p.1) p.2.1 (S.mulRightTMap (S.gsUnit v p.1) p.2.1 X₂))
        simp only [map_add, Finset.sum_add_distrib]
        abel
      map_smul' := fun c X => by
        refine Prod.ext (Subtype.ext ?_) (funext fun p => map_smul _ c X)
        change c • X - ∑ p : S.ActiveIdx v s m,
            S.mulRightMap (S.gsUnit v p.1) p.2.1
              (S.mulRightTMap (S.gsUnit v p.1) p.2.1 (c • X)) =
          c • (X - ∑ p : S.ActiveIdx v s m,
            S.mulRightMap (S.gsUnit v p.1) p.2.1 (S.mulRightTMap (S.gsUnit v p.1) p.2.1 X))
        simp only [map_smul, smul_sub, Finset.smul_sum] }

private lemma finrank_orthSubspace_add (v : S.ColZeroVec) (s : ℕ) (m : Fin r) :
    Module.finrank ℝ (S.orthSubspace v s m) +
      ∑ p ∈ Finset.univ.filter (fun p : Fin r => p.1 < s ∧ p < m ∧ S.gsDiag v p ≠ 0),
        S.dimMat m.succ p.succ =
      S.dimMat m.succ 0 := by
  classical
  have heq := (S.orthDecompEquiv v s m).finrank_eq
  rw [Module.finrank_prod, Module.finrank_pi_fintype] at heq
  rw [S.dimMat_of_lt (Fin.succ_pos m), S.dim_def, heq]
  congr 1
  symm
  refine Finset.sum_nbij Subtype.val ?_ ?_ ?_ ?_
  · intro p _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨p.2.2.1, p.2.1, p.2.2.2⟩
  · intro p₁ _ p₂ _ h12
    exact Subtype.ext h12
  · intro q hq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    exact ⟨⟨q, hq.2.1, hq.1, hq.2.2⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
  · intro p _
    rw [S.dimMat_of_lt (Fin.succ_lt_succ_iff.mpr p.2.1), S.dim_def]

/-- Exact equality `(finrank ℝ (orthSubspace v s m) : ℤ) = nakashimaL S.dimMat 0 s m.succ`
whenever `v` is generic on rows `< s`. -/
theorem finrank_orthSubspace_eq_nakashimaL (v : S.ColZeroVec) (s : ℕ) (m : Fin r)
    (hv : ∀ p : Fin r, p.1 < s → (S.gsDiag v p ≠ 0 ↔ nakashimaEps S.dimMat p.succ 0 = 1)) :
    (Module.finrank ℝ (S.orthSubspace v s m) : ℤ) = nakashimaL S.dimMat 0 s m.succ := by
  classical
  have hsum := S.finrank_orthSubspace_add v s m
  rw [nakashimaL_eq_sub_sum S.dimMat (Fin.succ_pos m) s]
  have hmatch :
      (∑ p ∈ Finset.univ.filter (fun p : Fin r => p.1 < s ∧ p < m ∧ S.gsDiag v p ≠ 0),
          S.dimMat m.succ p.succ : ℤ) =
        ∑ k' ∈ Finset.univ.filter (fun k' : Fin (r + 1) => 0 < k' ∧ k' < m.succ ∧ k'.1 ≤ s),
          (nakashimaEps S.dimMat k' 0 : ℤ) * (S.dimMat m.succ k' : ℤ) := by
    have h1 :
        (∑ p ∈ Finset.univ.filter (fun p : Fin r => p.1 < s ∧ p < m ∧ S.gsDiag v p ≠ 0),
            S.dimMat m.succ p.succ : ℤ) =
          ∑ p ∈ Finset.univ.filter (fun p : Fin r => p.1 < s ∧ p < m),
            (nakashimaEps S.dimMat p.succ 0 : ℤ) * (S.dimMat m.succ p.succ : ℤ) := by
      have hsub : Finset.univ.filter (fun p : Fin r => p.1 < s ∧ p < m ∧ S.gsDiag v p ≠ 0) ⊆
          Finset.univ.filter (fun p : Fin r => p.1 < s ∧ p < m) := by
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact ⟨hp.1, hp.2.1⟩
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun p hp => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rw [(hv p hp.1).mp hp.2.2]
        simp
      · intro p hp hnot
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hnot
        have hzero : S.gsDiag v p = 0 := by
          by_contra hne
          exact hnot ⟨hp.1, hp.2, hne⟩
        have heps0 : nakashimaEps S.dimMat p.succ 0 = 0 := by
          have hle := nakashimaEps_le_one S.dimMat p.succ 0
          have hn1 : nakashimaEps S.dimMat p.succ 0 ≠ 1 :=
            fun h1 => ((hv p hp.1).mpr h1) hzero
          omega
        rw [heps0]; simp
    rw [h1]
    refine Finset.sum_nbij Fin.succ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨Fin.succ_pos p, Fin.succ_lt_succ_iff.mpr hp.2, Nat.succ_le_of_lt hp.1⟩
    · intro p₁ _ p₂ _ h12
      exact Fin.succ_injective _ h12
    · intro k' hk'
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk'
      cases k' using Fin.cases with
      | zero => exact (lt_irrefl 0 hk'.1).elim
      | succ p =>
        refine ⟨p, ?_, rfl⟩
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨Nat.lt_of_succ_le hk'.2.2, Fin.succ_lt_succ_iff.mp hk'.2.1⟩
    · intro _ _; rfl
  have hcast : (Module.finrank ℝ (S.orthSubspace v s m) : ℤ) +
      (∑ p ∈ Finset.univ.filter (fun p : Fin r => p.1 < s ∧ p < m ∧ S.gsDiag v p ≠ 0),
        S.dimMat m.succ p.succ : ℤ) = (S.dimMat m.succ 0 : ℤ) := by
    exact_mod_cast hsum
  linarith

/-- Predicate for generic column-`0` vectors matching all active steps of Nakashima's algorithm. -/
@[expose] def IsGenericColZero (v : S.ColZeroVec) : Prop :=
  ∀ q : Fin r, (S.gsDiag v q ≠ 0 ↔ nakashimaEps S.dimMat q.succ 0 = 1)

/-- Existence of a perturbation within coordinate distance `< ε` of any `v₀` satisfying
`IsGenericColZero`. -/
theorem exists_genericColZero_near (v₀ : S.ColZeroVec) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : S.ColZeroVec, S.IsGenericColZero v ∧
      ∀ (q : Fin r) (ν : Fin (S.dim q.succ 0 (Fin.succ_pos q))),
        |(S.offBasis (Fin.succ_pos q)).repr (v q) ν -
          (S.offBasis (Fin.succ_pos q)).repr (v₀ q) ν| < ε := by
  have hstep : ∀ s : ℕ, s ≤ r →
      ∃ v : S.ColZeroVec,
        (∀ p : Fin r, p.1 < s → (S.gsDiag v p ≠ 0 ↔ nakashimaEps S.dimMat p.succ 0 = 1)) ∧
        (∀ p : Fin r, s ≤ p.1 → v p = v₀ p) ∧
        (∀ (p : Fin r) (ν : Fin (S.dim p.succ 0 (Fin.succ_pos p))),
          |(S.offBasis (Fin.succ_pos p)).repr (v p) ν -
            (S.offBasis (Fin.succ_pos p)).repr (v₀ p) ν| < ε) := by
    intro s hs
    induction s with
    | zero =>
      exact ⟨v₀, fun _ hp => (Nat.not_lt_zero _ hp).elim, fun _ _ => rfl,
        fun _ _ => by simp [hε]⟩
    | succ t ih =>
      obtain ⟨v, hv_gen, hv_eq, hv_close⟩ := ih (Nat.le_of_succ_le hs)
      let q : Fin r := ⟨t, hs⟩
      have hfin := S.finrank_orthSubspace_eq_nakashimaL v t q hv_gen
      have hstab' : nakashimaL S.dimMat 0 ((r + 1) - 1) q.succ = nakashimaL S.dimMat 0 t q.succ :=
        nakashimaL_final_eq_pred S.dimMat (Fin.succ_pos q)
      have hdiag_mem : S.gsDiag v q ∈ S.orthSubspace v t q :=
        fun p hpt hpq => (S.gsStep_orth_props v t).2 p q hpt hpq
      by_cases heps : nakashimaEps S.dimMat q.succ 0 = 1
      · have hl_pos : 0 < nakashimaL S.dimMat 0 t q.succ := by
          have := (nakashimaEps_eq_one_iff S.dimMat q.succ 0).mp heps |>.2
          rwa [hstab'] at this
        have hfr_pos : 0 < Module.finrank ℝ (S.orthSubspace v t q) := by omega
        by_cases hcur : S.gsDiag v q ≠ 0
        · refine ⟨v, ?_, fun p hp => hv_eq p (Nat.le_of_succ_le hp), hv_close⟩
          intro p hpt1
          by_cases hpt : p.1 < t
          · exact hv_gen p hpt
          · have hpq : p = q := Fin.ext (show p.1 = t by omega)
            subst hpq
            exact ⟨fun _ => heps, fun _ => hcur⟩
        · rw [not_ne_iff] at hcur
          have hne_bot : S.orthSubspace v t q ≠ ⊥ := by
            intro hbot
            rw [hbot, finrank_bot] at hfr_pos
            exact lt_irrefl 0 hfr_pos
          obtain ⟨u, hu_mem, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
          let uUnit := S.gsNormed u
          have huUnit_ne : uUnit ≠ 0 := (S.gsNormed_eq_zero_iff u).not.mpr hu_ne
          have huUnit_mem : uUnit ∈ S.orthSubspace v t q := by
            dsimp only [uUnit, gsNormed]
            split_ifs with h0
            · exact (S.orthSubspace v t q).zero_mem
            · exact (S.orthSubspace v t q).smul_mem _ hu_mem
          have huUnit_norm : S.blockInner (Fin.succ_pos q) uUnit uUnit = 1 :=
            S.blockInner_gsNormed_self hu_ne
          let v' : S.ColZeroVec := fun m =>
            if hmq : m = q then hmq ▸ (v q + (ε / 2) • uUnit) else v m
          have hv'_lt : ∀ p : Fin r, p < q → v' p = v p := fun p hp => dite_false (ne_of_lt hp)
          have hgs_lt : ∀ p : Fin r, p < q → S.gsDiag v' p = S.gsDiag v p := fun p hp =>
            S.gsDiag_congr_le fun p' hp' => hv'_lt p' (lt_of_le_of_lt hp' hp)
          have hunit_lt : ∀ p : Fin r, p < q → S.gsUnit v' p = S.gsUnit v p := fun p hp => by
            dsimp only [gsUnit]; rw [hgs_lt p hp]
          have hgs_q : S.gsDiag v' q = (ε / 2) • uUnit := by
            dsimp only [gsDiag]
            rw [S.gsStep_eq_sub_sum v' t q]
            have hcur_eq := S.gsStep_eq_sub_sum v t q
            change S.gsDiag v q = _ at hcur_eq
            have hv'q : v' q = v q + (ε / 2) • uUnit := dite_true rfl
            have hsum_eq :
                ∑ p ∈ Finset.univ.filter (fun p : Fin r => p.1 < t ∧ p < q),
                    S.gsProjTerm v' q p =
                  ∑ p ∈ Finset.univ.filter (fun p : Fin r => p.1 < t ∧ p < q),
                    S.gsProjTerm v q p := by
              refine Finset.sum_congr rfl fun p hp => ?_
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
              dsimp only [gsProjTerm]
              rw [dite_true hp.2, dite_true hp.2, hunit_lt p hp.2, hv'q, map_add, map_smul]
              have hu0 : S.mulRightTMap (S.gsUnit v p) hp.2 uUnit = 0 := by
                apply Subtype.ext
                exact huUnit_mem p hp.1 hp.2
              rw [hu0, smul_zero, add_zero]
            rw [hv'q, hsum_eq]
            have h0 : v q - ∑ p ∈ Finset.univ.filter (fun p : Fin r => p.1 < t ∧ p < q),
                S.gsProjTerm v q p = 0 := hcur_eq.symm.trans hcur
            calc v q + (ε / 2) • uUnit -
                  ∑ p ∈ Finset.univ.filter (fun p : Fin r => p.1 < t ∧ p < q),
                    S.gsProjTerm v q p
                = (v q - ∑ p ∈ Finset.univ.filter (fun p : Fin r => p.1 < t ∧ p < q),
                    S.gsProjTerm v q p) + (ε / 2) • uUnit := by abel
              _ = (ε / 2) • uUnit := by rw [h0, zero_add]
          have hgs_q_ne : S.gsDiag v' q ≠ 0 := by
            rw [hgs_q]
            exact smul_ne_zero (ne_of_gt (half_pos hε)) huUnit_ne
          refine ⟨v', ?_, ?_, ?_⟩
          · intro p hpt1
            by_cases hpt : p.1 < t
            · rw [hgs_lt p hpt]
              exact hv_gen p hpt
            · have hpq : p = q := Fin.ext (show p.1 = t by omega)
              subst hpq
              exact ⟨fun _ => heps, fun _ => hgs_q_ne⟩
          · intro p hp
            have hne : p ≠ q := fun heq => by
              have : p.1 = t := congrArg Fin.val heq
              omega
            dsimp only [v']
            rw [dite_false hne]
            exact hv_eq p (Nat.le_of_succ_le hp)
          · intro p ν
            by_cases hpq : p = q
            · subst hpq
              have hvq0 : v q = v₀ q := hv_eq q (le_refl t)
              have hv'q : v' q = v q + (ε / 2) • uUnit := dite_true rfl
              rw [hv'q, hvq0, map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply,
                smul_eq_mul, add_sub_cancel_left, abs_mul, abs_of_pos (half_pos hε)]
              have hsq_le : ((S.offBasis (Fin.succ_pos q)).repr uUnit ν) ^ 2 ≤ 1 := by
                rw [← huUnit_norm, S.blockInner_self_eq_sum_repr_sq]
                exact Finset.single_le_sum (fun μ _ => sq_nonneg _) (Finset.mem_univ ν)
              have habs_le : |(S.offBasis (Fin.succ_pos q)).repr uUnit ν| ≤ 1 :=
                abs_le_one_iff_mul_self_le_one.mpr (by simpa [sq] using hsq_le)
              calc (ε / 2) * |(S.offBasis (Fin.succ_pos q)).repr uUnit ν|
                  ≤ (ε / 2) * 1 := mul_le_mul_of_nonneg_left habs_le (half_pos hε).le
                _ < ε := by linarith
            · dsimp only [v']
              rw [dite_false hpq]
              exact hv_close p ν
      · have heps0 : nakashimaEps S.dimMat q.succ 0 = 0 := by
          have := nakashimaEps_le_one S.dimMat q.succ 0
          omega
        have hl_le : nakashimaL S.dimMat 0 t q.succ ≤ 0 := by
          by_contra hgt
          have hpos : 0 < nakashimaL S.dimMat 0 t q.succ := not_le.mp hgt
          have h1 : nakashimaEps S.dimMat q.succ 0 = 1 :=
            (nakashimaEps_eq_one_iff S.dimMat q.succ 0).mpr ⟨Fin.succ_pos q, by rwa [hstab']⟩
          exact heps h1
        have hfr0 : Module.finrank ℝ (S.orthSubspace v t q) = 0 := by omega
        have hbot : S.orthSubspace v t q = ⊥ := Submodule.finrank_eq_zero.mp hfr0
        have hcur0 : S.gsDiag v q = 0 := by
          have : (⟨S.gsDiag v q, hdiag_mem⟩ : S.orthSubspace v t q) = 0 := by
            have hmem : S.gsDiag v q ∈ (⊥ : Submodule ℝ _) := hbot ▸ hdiag_mem
            exact Subtype.ext ((Submodule.mem_bot ℝ).mp hmem)
          exact congrArg Subtype.val this
        refine ⟨v, ?_, fun p hp => hv_eq p (Nat.le_of_succ_le hp), hv_close⟩
        intro p hpt1
        by_cases hpt : p.1 < t
        · exact hv_gen p hpt
        · have hpq : p = q := Fin.ext (show p.1 = t by omega)
          subst hpq
          rw [hcur0, heps0]
          simp
  obtain ⟨v, hv_gen, _, hv_close⟩ := hstep r (le_refl r)
  exact ⟨v, fun q => hv_gen q q.2, hv_close⟩

/-- Existence of a generic column-`0` vector on every `S : IshiSystem (r + 1)`. -/
theorem exists_isGenericColZero : ∃ v : S.ColZeroVec, S.IsGenericColZero v := by
  obtain ⟨v, hv, _⟩ := S.exists_genericColZero_near (fun _ => 0) zero_lt_one
  exact ⟨v, hv⟩

end ColZeroGramSchmidt

end IshiSystem

end Papers.arxiv_2405_09089
