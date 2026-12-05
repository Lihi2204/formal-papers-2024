module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaehyun Koo, "An Optimal MPC Algorithm for
   Subunit-Monge Matrix Multiplication, with Applications to LIS", arXiv:2404.13486,
   https://arxiv.org/abs/2404.13486, DOI: https://doi.org/10.1145/3626183.3659974. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_13486.BatchedSubPermMPC

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# LIS Binary Merge-Tree State Algebra and Child-Lifting Identities

This module defines the canonical level-`d` `BlockPartition n` (`lisLevelPart`), slot-to-position
bijection (`lisLevelPos`), per-block sub-permutation family (`lisLevelBlockMat`), 3-word
distributed level state (`lisLevelState`), and level-`(d + 1)` relabeled state
(`lisRelabeledState`) for the bottom-up binary-tree semi-local LIS merge (`\label{thm:main_lis}`,
`main.tex:231-234, 247-250, 676-681`). It proves the pure algebraic bridge linking
`lisRelabeledState` to `batchedBlockBoxdotProto` and `lisLevelMat_succ`.

## Main definitions

- `pequivCast`: transport of a square sub-permutation along a dimension equality.
- `lisLevelOrder`, `lisLevelPart`, `lisLevelPos`, `lisLevelBlockMat`, `lisLevelState`:
  canonical level-`d` partition, slot bijection, per-block matrix family, and 3-word state.
- `lisStepPerm`, `lisRelabeledCol`, `lisRelabeledState`: level-`(d + 1)` slot transition and
  relabeled 4-word state.
- `lisChildEmb`, `lisChildLiftL`, `lisChildLiftR`: child-bucket order embeddings and lifted
  sub-permutations inside each parent bucket.

## Main results

- `lisLevelPos_globalIdx`, `lisLevelPart_sizes_pos`: exact alignment between `lisLevelPart`,
  `lisLevelPos`, and `lisLevelEmb`, plus nonemptiness of all active buckets.
- `lisLevelBlockMat_succ_eq_boxdot`, `lisRelabeledCol_eq_child_cols`: exact algebraic bridge to
  `batchedBlockBoxdotProto` and `lisLevelMat_succ`.
-/

public section

namespace Papers.arxiv_2404_13486

section WVec5Getters

/-- Coordinate `0` of `wvec5` via `getD`. -/
theorem wvec5_getD_0 {w : ℕ} (a b c d e z : Fin (2 ^ w)) :
    (wvec5 a b c d e).toList.getD 0 z = a := by rw [wvec5_toList]; rfl

/-- Coordinate `1` of `wvec5` via `getD`. -/
theorem wvec5_getD_1 {w : ℕ} (a b c d e z : Fin (2 ^ w)) :
    (wvec5 a b c d e).toList.getD 1 z = b := by rw [wvec5_toList]; rfl

/-- Coordinate `2` of `wvec5` via `getD`. -/
theorem wvec5_getD_2 {w : ℕ} (a b c d e z : Fin (2 ^ w)) :
    (wvec5 a b c d e).toList.getD 2 z = c := by rw [wvec5_toList]; rfl

/-- Coordinate `3` of `wvec5` via `getD`. -/
theorem wvec5_getD_3 {w : ℕ} (a b c d e z : Fin (2 ^ w)) :
    (wvec5 a b c d e).toList.getD 3 z = d := by rw [wvec5_toList]; rfl

/-- Coordinate `4` of `wvec5` via `getD`. -/
theorem wvec5_getD_4 {w : ℕ} (a b c d e z : Fin (2 ^ w)) :
    (wvec5 a b c d e).toList.getD 4 z = e := by rw [wvec5_toList]; rfl

end WVec5Getters

section LISTreeStateAlgebra

/-- Transport a square sub-permutation `Fin a ≃. Fin a` along an equality `h : a = b`. -/
def pequivCast {a b : ℕ} (h : a = b) (F : Fin a ≃. Fin a) : Fin b ≃. Fin b :=
  (finCongr h).symm.toPEquiv.trans (F.trans (finCongr h).toPEquiv)

/-- Evaluation formula for `pequivCast`. -/
theorem pequivCast_apply {a b : ℕ} (h : a = b) (F : Fin a ≃. Fin a) (r : Fin b) :
    pequivCast h F r = (F ⟨r.val, h.symm ▸ r.isLt⟩).map fun c ↦ ⟨c.val, h ▸ c.isLt⟩ := by
  subst h; unfold pequivCast
  change ((finCongr rfl).symm.toPEquiv r).bind (fun y ↦ (F y).bind (finCongr rfl).toPEquiv) = _
  simp only [finCongr_refl, Equiv.refl_symm, Equiv.toPEquiv_apply, Equiv.refl_apply,
    Option.bind_some]
  cases F r <;> rfl

/-- `pequivCast` commutes with `boxdot`. -/
theorem pequivCast_boxdot {a b : ℕ} (h : a = b) (F G : Fin a ≃. Fin a) :
    boxdot (pequivCast h F) (pequivCast h G) = pequivCast h (boxdot F G) := by
  subst h
  have h1 : ∀ H : Fin a ≃. Fin a, pequivCast rfl H = H := fun H ↦ by
    ext r c; rw [pequivCast_apply]; cases H r <;> simp
  rw [h1, h1, h1]

/-- Concatenation of all level-`d` value-bucket position lists in bucket order. -/
def lisLevelOrder {n : ℕ} (π : Equiv.Perm (Fin n)) (d : ℕ) : List (Fin n) :=
  (List.finRange (lisBucketCount n d)).flatMap fun t ↦ lisLevelPosList π d t.val

/-- Every position `r : Fin n` has bucket index `(π r).val / 2 ^ d < lisBucketCount n d`. -/
theorem lisBucket_lt {n : ℕ} (π : Equiv.Perm (Fin n)) (d : ℕ) (r : Fin n) :
    (π r).val / 2 ^ d < lisBucketCount n d := by
  have hn : n ≠ 0 := Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) r.isLt)
  rw [lisBucketCount_eq]
  simp only [hn, ↓reduceIte]
  have hle : (π r).val ≤ n - 1 := by have := (π r).isLt; omega
  exact Nat.lt_succ_of_le (Nat.div_le_div_right hle)

/-- Exact permutation, length, `Nodup`, and strict `(bucket, pos)` monotonicity of
`lisLevelOrder π d`. -/
theorem lisLevelOrder_spec {n : ℕ} (π : Equiv.Perm (Fin n)) (d : ℕ) :
    (lisLevelOrder π d).Perm (List.finRange n) ∧
    (lisLevelOrder π d).length = n ∧
    (lisLevelOrder π d).Nodup ∧
    (lisLevelOrder π d).Pairwise fun r₁ r₂ ↦
      (π r₁).val / 2 ^ d < (π r₂).val / 2 ^ d ∨
        ((π r₁).val / 2 ^ d = (π r₂).val / 2 ^ d ∧ r₁ < r₂) := by
  have hpw : (lisLevelOrder π d).Pairwise fun r₁ r₂ ↦
      (π r₁).val / 2 ^ d < (π r₂).val / 2 ^ d ∨
        ((π r₁).val / 2 ^ d = (π r₂).val / 2 ^ d ∧ r₁ < r₂) := by
    unfold lisLevelOrder
    have hfr : (List.finRange (lisBucketCount n d)).Pairwise (· < ·) :=
      List.pairwise_iff_getElem.mpr fun a b _ _ hab ↦ by simpa using hab
    have haux : ∀ l : List (Fin (lisBucketCount n d)), l.Pairwise (· < ·) →
        (l.flatMap fun t ↦ lisLevelPosList π d t.val).Pairwise fun r₁ r₂ ↦
          (π r₁).val / 2 ^ d < (π r₂).val / 2 ^ d ∨
            ((π r₁).val / 2 ^ d = (π r₂).val / 2 ^ d ∧ r₁ < r₂) := by
      intro l hl
      induction l with
      | nil => simp
      | cons t tl ih =>
        rw [List.pairwise_cons] at hl
        rw [List.flatMap_cons, List.pairwise_append]
        refine ⟨(lisLevelPosList_pairwise_lt π d t.val).imp_of_mem fun {r₁ r₂} hr₁ hr₂ hlt ↦
          Or.inr ⟨?_, hlt⟩, ih hl.2, ?_⟩
        · rw [(mem_lisLevelPosList_div_iff π d t.val r₁).mp hr₁,
            (mem_lisLevelPosList_div_iff π d t.val r₂).mp hr₂]
        · intro r₁ hr₁ r₂ hr₂
          have h1 := (mem_lisLevelPosList_div_iff π d t.val r₁).mp hr₁
          rw [List.mem_flatMap] at hr₂
          rcases hr₂ with ⟨t', ht', hr₂'⟩
          have h2 := (mem_lisLevelPosList_div_iff π d t'.val r₂).mp hr₂'
          exact Or.inl (by rw [h1, h2]; exact hl.1 t' ht')
    exact haux _ hfr
  have hnd : (lisLevelOrder π d).Nodup := hpw.imp fun h hEq ↦ by
    subst hEq; rcases h with hlt | ⟨_, hlt⟩ <;> exact lt_irrefl _ hlt
  have hperm : (lisLevelOrder π d).Perm (List.finRange n) := by
    refine (List.perm_ext_iff_of_nodup hnd (List.nodup_finRange n)).mpr fun r ↦ ?_
    constructor
    · intro _; exact List.mem_finRange r
    · intro _
      unfold lisLevelOrder
      rw [List.mem_flatMap]
      refine ⟨⟨(π r).val / 2 ^ d, lisBucket_lt π d r⟩, List.mem_finRange _, ?_⟩
      exact (mem_lisLevelPosList_div_iff π d _ r).mpr rfl
  exact ⟨hperm, hperm.length_eq.trans List.length_finRange, hnd, hpw⟩

/-- Canonical level-`d` `BlockPartition n` whose blocks are the value buckets
`t = 0, …, lisBucketCount n d - 1`. -/
def lisLevelPart {n : ℕ} (π : Equiv.Perm (Fin n)) (d : ℕ) : BlockPartition n where
  sizes := (List.finRange (lisBucketCount n d)).map fun t ↦ (lisLevelPosList π d t.val).length
  hsum := by
    rw [← List.length_flatMap]
    exact (lisLevelOrder_spec π d).2.1

/-- Number of blocks in `lisLevelPart π d`. -/
theorem lisLevelPart_sizes_length {n : ℕ} (π : Equiv.Perm (Fin n)) (d : ℕ) :
    (lisLevelPart π d).sizes.length = lisBucketCount n d := by
  simp [lisLevelPart]

/-- Size of block `t` in `lisLevelPart π d`. -/
theorem lisLevelPart_sizes_getElem {n : ℕ} (π : Equiv.Perm (Fin n)) (d : ℕ)
    (t : Fin (lisLevelPart π d).sizes.length) :
    (lisLevelPart π d).sizes[t.val]'t.isLt = (lisLevelPosList π d t.val).length := by
  simp [lisLevelPart]

/-- Every bucket `t < lisBucketCount n d` is nonempty (`1 ≤ sizes[t]`). -/
theorem lisLevelPart_sizes_pos {n : ℕ} (π : Equiv.Perm (Fin n)) (d : ℕ)
    (t : Fin (lisLevelPart π d).sizes.length) :
    1 ≤ (lisLevelPart π d).sizes[t.val]'t.isLt := by
  rw [lisLevelPart_sizes_getElem]
  have ht : t.val < lisBucketCount n d := by simpa [lisLevelPart_sizes_length] using t.isLt
  have hn : n ≠ 0 := by
    intro h0; subst h0; rw [lisBucketCount_eq] at ht; simp at ht
  rw [lisBucketCount_eq] at ht
  simp only [hn, ↓reduceIte] at ht
  have hmul : t.val * 2 ^ d < n := by
    have h1 : t.val ≤ (n - 1) / 2 ^ d := by omega
    have h2 : t.val * 2 ^ d ≤ ((n - 1) / 2 ^ d) * 2 ^ d := Nat.mul_le_mul_right _ h1
    have h3 : ((n - 1) / 2 ^ d) * 2 ^ d ≤ n - 1 := by
      rw [mul_comm]; exact Nat.mul_div_le (n - 1) (2 ^ d)
    omega
  let v : Fin n := ⟨t.val * 2 ^ d, hmul⟩
  have hmem : π.symm v ∈ lisLevelPosList π d t.val := by
    rw [mem_lisLevelPosList_div_iff]
    simp only [Equiv.apply_symm_apply, v]
    exact Nat.mul_div_cancel t.val (Nat.two_pow_pos d)
  exact List.length_pos_of_mem hmem

/-- `blockStart` of any nonempty-block `BlockPartition n` equals `(P.sizes.take t.val).sum`. -/
theorem blockPartition_blockStart_eq_sum_take {n : ℕ} (P : BlockPartition n)
    (hpos : ∀ t : Fin P.sizes.length, 1 ≤ P.sizes[t.val]'t.isLt)
    (t : Fin P.sizes.length) :
    P.blockStart t = (P.sizes.take t.val).sum := by
  have hstep : ∀ k : ℕ, (hk : k < P.sizes.length) →
      P.blockStart ⟨k, hk⟩ = (P.sizes.take k).sum := by
    intro k
    induction k with
    | zero =>
      intro hk
      simp only [List.take_zero, List.sum_nil]
      have hn : 0 < n := by
        have h1 := P.blockStart_add_size_le ⟨0, hk⟩
        have h2 := hpos ⟨0, hk⟩
        omega
      let x0 : Fin n := ⟨0, hn⟩
      have h0 : P.blockStart (P.blockOf x0) ≤ 0 := (P.blockOf_spec x0).1
      have ht0 : P.blockOf x0 = ⟨0, hk⟩ := by
        by_contra hne
        have hlt : (⟨0, hk⟩ : Fin P.sizes.length) < P.blockOf x0 := by
          change 0 < (P.blockOf x0).val
          have : (P.blockOf x0).val ≠ 0 := fun h ↦ hne (Fin.ext h)
          omega
        have h1 := P.blockStart_add_le_of_lt hlt
        have h2 := hpos ⟨0, hk⟩
        omega
      rw [ht0] at h0; omega
    | succ k ih =>
      intro hk
      have hk' : k < P.sizes.length := by omega
      have htk : P.sizes.take (k + 1) = P.sizes.take k ++ [P.sizes[k]'hk'] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hk', Option.toList_some]
      rw [htk, List.sum_append, List.sum_singleton, ← ih hk']
      have hle := P.blockStart_add_le_of_lt
        (show (⟨k, hk'⟩ : Fin P.sizes.length) < ⟨k + 1, hk⟩ from Nat.lt_succ_self k)
      dsimp only at hle
      have hlt_n : P.blockStart ⟨k, hk'⟩ + P.sizes[k]'hk' < n := by
        have h1 := P.blockStart_add_size_le ⟨k + 1, hk⟩
        have h2 := hpos ⟨k + 1, hk⟩
        dsimp only at h1 h2; omega
      let x : Fin n := ⟨P.blockStart ⟨k, hk'⟩ + P.sizes[k]'hk', hlt_n⟩
      have hx1 : P.blockStart (P.blockOf x) ≤ P.blockStart ⟨k, hk'⟩ + P.sizes[k]'hk' :=
        (P.blockOf_spec x).1
      have hx2 : P.blockStart ⟨k, hk'⟩ + P.sizes[k]'hk' <
          P.blockStart (P.blockOf x) + P.sizes[(P.blockOf x).val] := (P.blockOf_spec x).2.1
      have hge : k + 1 ≤ (P.blockOf x).val := by
        by_contra hlt'
        have hle_k : (P.blockOf x).val ≤ k := by omega
        rcases eq_or_lt_of_le hle_k with heq | hstrict
        · have htEq : P.blockOf x = ⟨k, hk'⟩ := Fin.ext heq
          have hst : P.blockStart (P.blockOf x) = P.blockStart ⟨k, hk'⟩ :=
            congrArg P.blockStart htEq
          have hsz : P.sizes[(P.blockOf x).val] = P.sizes[k]'hk' := by simp [heq]
          omega
        · have h1 := P.blockStart_add_le_of_lt
            (show P.blockOf x < ⟨k, hk'⟩ from hstrict)
          omega
      rcases eq_or_lt_of_le hge with heq | hstrict
      · have htEq : P.blockOf x = ⟨k + 1, hk⟩ := Fin.ext heq.symm
        have hst : P.blockStart (P.blockOf x) = P.blockStart ⟨k + 1, hk⟩ :=
          congrArg P.blockStart htEq
        omega
      · have h1 := P.blockStart_add_le_of_lt
          (show (⟨k + 1, hk⟩ : Fin P.sizes.length) < P.blockOf x from hstrict)
        have h2 := hpos ⟨k + 1, hk⟩
        dsimp only at h1 h2; omega
  exact hstep t.val t.isLt

/-- Slot-to-position bijection `Fin n ≃ Fin n` at level `d`: sends global slot `x` to the `x`-th
position in `lisLevelOrder π d`. -/
noncomputable def lisLevelPos {n : ℕ} (π : Equiv.Perm (Fin n)) (d : ℕ) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective
    (fun x : Fin n ↦ (lisLevelOrder π d)[x.val]'((lisLevelOrder_spec π d).2.1.symm ▸ x.isLt))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun _ _ hxy ↦ Fin.ext <|
      (List.Nodup.getElem_inj_iff (lisLevelOrder_spec π d).2.2.1).mp hxy, rfl⟩)

/-- Value of `lisLevelPos π d x`. -/
theorem lisLevelPos_apply {n : ℕ} (π : Equiv.Perm (Fin n)) (d : ℕ) (x : Fin n) :
    lisLevelPos π d x =
      (lisLevelOrder π d)[x.val]'((lisLevelOrder_spec π d).2.1.symm ▸ x.isLt) := by
  unfold lisLevelPos; rfl

private lemma getElem_flatMap_finRange {α : Type} {k : ℕ} (f : Fin k → List α)
    (t : Fin k) (r : ℕ) (hr : r < (f t).length) :
    let off := (((List.finRange k).map fun u ↦ (f u).length).take t.val).sum
    ∀ hlt : off + r < ((List.finRange k).flatMap f).length,
      ((List.finRange k).flatMap f)[off + r]'hlt = (f t)[r]'hr := by
  intro off hlt
  have hfr : List.finRange k =
      (List.finRange k).take t.val ++ t :: (List.finRange k).drop (t.val + 1) := by
    have hsp := List.take_append_drop t.val (List.finRange k)
    have hdrop : (List.finRange k).drop t.val =
        (List.finRange k)[t.val]'(by simp) :: (List.finRange k).drop (t.val + 1) :=
      List.drop_eq_getElem_cons (by simp)
    have hget : (List.finRange k)[t.val]'(by simp) = t := Fin.ext (by simp)
    rw [hget] at hdrop
    rw [← hdrop, hsp]
  have hoff : (((List.finRange k).take t.val).flatMap f).length = off := by
    rw [List.length_flatMap, List.map_take]
  have hEq : (List.finRange k).flatMap f =
      ((List.finRange k).take t.val).flatMap f ++
        (f t ++ ((List.finRange k).drop (t.val + 1)).flatMap f) := by
    conv_lhs => rw [hfr]
    rw [List.flatMap_append, List.flatMap_cons]
  have h1 : ((List.finRange k).flatMap f)[off + r]'hlt =
      (((List.finRange k).take t.val).flatMap f ++
        (f t ++ ((List.finRange k).drop (t.val + 1)).flatMap f))[off + r]'(hEq ▸ hlt) := by
    congr 1
  rw [h1, List.getElem_append_right (by omega),
    List.getElem_append_left (by omega)]
  congr 1; omega

/-- At block `t` and local offset `r`, `lisLevelPos π d` equals `lisLevelEmb π d t.val`. -/
theorem lisLevelPos_globalIdx {n : ℕ} (π : Equiv.Perm (Fin n)) (d : ℕ)
    (t : Fin (lisLevelPart π d).sizes.length)
    (r : Fin ((lisLevelPart π d).sizes[t.val]'t.isLt)) :
    lisLevelPos π d ((lisLevelPart π d).globalIdx t r) =
      lisLevelEmb π d t.val
        ⟨r.val, by rw [← lisLevelPart_sizes_getElem π d t]; exact r.isLt⟩ := by
  rw [lisLevelPos_apply, lisLevelEmb_apply]
  let tB : Fin (lisBucketCount n d) :=
    ⟨t.val, by rw [← lisLevelPart_sizes_length π d]; exact t.isLt⟩
  have hr : r.val < (lisLevelPosList π d tB.val).length := by
    change r.val < (lisLevelPosList π d t.val).length
    rw [← lisLevelPart_sizes_getElem π d t]; exact r.isLt
  have hoff : (((List.finRange (lisBucketCount n d)).map
      fun u ↦ (lisLevelPosList π d u.val).length).take tB.val).sum =
      (lisLevelPart π d).blockStart t :=
    (blockPartition_blockStart_eq_sum_take (lisLevelPart π d)
      (lisLevelPart_sizes_pos π d) t).symm
  have hlt : (((List.finRange (lisBucketCount n d)).map
      fun u ↦ (lisLevelPosList π d u.val).length).take tB.val).sum + r.val <
      ((List.finRange (lisBucketCount n d)).flatMap fun u ↦ lisLevelPosList π d u.val).length := by
    rw [hoff, ← BlockPartition.globalIdx_val]
    change ((lisLevelPart π d).globalIdx t r).val < (lisLevelOrder π d).length
    rw [(lisLevelOrder_spec π d).2.1]
    exact ((lisLevelPart π d).globalIdx t r).isLt
  have hget := getElem_flatMap_finRange
    (fun u : Fin (lisBucketCount n d) ↦ lisLevelPosList π d u.val) tB r.val hr hlt
  have hidx : ((lisLevelPart π d).globalIdx t r).val =
      (((List.finRange (lisBucketCount n d)).map
        fun u ↦ (lisLevelPosList π d u.val).length).take tB.val).sum + r.val := by
    rw [hoff, BlockPartition.globalIdx_val]
  simpa only [lisLevelOrder, hidx] using hget

/-- The value bucket of `lisLevelPos π d x` equals `((lisLevelPart π d).blockOf x).val`. -/
theorem lisLevelPos_bucket_eq {n : ℕ} (π : Equiv.Perm (Fin n)) (d : ℕ) (x : Fin n) :
    (π (lisLevelPos π d x)).val / 2 ^ d = ((lisLevelPart π d).blockOf x).val := by
  have hx := ((lisLevelPart π d).blockOf_spec x).2.2
  conv_lhs => rw [← hx, lisLevelPos_globalIdx]
  have hmem : lisLevelEmb π d ((lisLevelPart π d).blockOf x).val
      ⟨((lisLevelPart π d).localIdx x).val,
        by rw [← lisLevelPart_sizes_getElem π d]; exact ((lisLevelPart π d).localIdx x).isLt⟩ ∈
      lisLevelPosList π d ((lisLevelPart π d).blockOf x).val := by
    rw [lisLevelEmb_apply]; exact List.getElem_mem _
  exact (mem_lisLevelPosList_div_iff π d ((lisLevelPart π d).blockOf x).val _).mp hmem

/-- Strict `(bucket, origPos)` monotonicity of `lisLevelPos π d`. -/
theorem lisLevelPos_strictMono_key {n : ℕ} (π : Equiv.Perm (Fin n)) (d : ℕ) {x₁ x₂ : Fin n}
    (hlt : x₁ < x₂) :
    (π (lisLevelPos π d x₁)).val / 2 ^ d < (π (lisLevelPos π d x₂)).val / 2 ^ d ∨
      ((π (lisLevelPos π d x₁)).val / 2 ^ d = (π (lisLevelPos π d x₂)).val / 2 ^ d ∧
        lisLevelPos π d x₁ < lisLevelPos π d x₂) :=
  List.pairwise_iff_getElem.mp (lisLevelOrder_spec π d).2.2.2 x₁.val x₂.val _ _ hlt

/-- Per-block sub-permutation family `lisLevelBlockMat π d` on `lisLevelPart π d`. -/
def lisLevelBlockMat {n : ℕ} (π : Equiv.Perm (Fin n)) (d : ℕ)
    (t : Fin (lisLevelPart π d).sizes.length) :
    Fin ((lisLevelPart π d).sizes[t.val]'t.isLt) ≃.
      Fin ((lisLevelPart π d).sizes[t.val]'t.isLt) :=
  pequivCast (lisLevelPart_sizes_getElem π d t).symm (lisLevelMat π d t.val)

/-- Evaluation formula for `lisLevelBlockMat`. -/
theorem lisLevelBlockMat_eq {n : ℕ} (π : Equiv.Perm (Fin n)) (d : ℕ)
    (t : Fin (lisLevelPart π d).sizes.length) :
    lisLevelBlockMat π d t =
      pequivCast (lisLevelPart_sizes_getElem π d t).symm (lisLevelMat π d t.val) := by
  unfold lisLevelBlockMat; rfl

/-- 3-word distributed state per slot `x : Fin n` at level `d`:
`(origPos, bucketIdx, globalMatCol)`. -/
noncomputable def lisLevelState {n : ℕ} (π : Equiv.Perm (Fin n)) (d w : ℕ) (x : Fin n) :
    WVec w 3 :=
  wvec3 (encodeNatWord w (lisLevelPos π d x).val)
    (encodeNatWord w ((π (lisLevelPos π d x)).val / 2 ^ d))
    (encodeNatWord w (blockSubPermCol (lisLevelPart π d) (lisLevelBlockMat π d) x))

/-- Evaluation formula for `lisLevelState`. -/
theorem lisLevelState_eq {n : ℕ} (π : Equiv.Perm (Fin n)) (d w : ℕ) (x : Fin n) :
    lisLevelState π d w x =
      wvec3 (encodeNatWord w (lisLevelPos π d x).val)
        (encodeNatWord w ((π (lisLevelPos π d x)).val / 2 ^ d))
        (encodeNatWord w (blockSubPermCol (lisLevelPart π d) (lisLevelBlockMat π d) x)) := by
  unfold lisLevelState; rfl

/-- Level-`(d + 1)` to level-`d` slot correspondence bijection: `lisStepPerm π d newX = oldX`. -/
noncomputable def lisStepPerm {n : ℕ} (π : Equiv.Perm (Fin n)) (d : ℕ) : Equiv.Perm (Fin n) :=
  (lisLevelPos π (d + 1)).trans (lisLevelPos π d).symm

/-- `lisLevelPos π d (lisStepPerm π d newX) = lisLevelPos π (d + 1) newX`. -/
theorem lisLevelPos_stepPerm {n : ℕ} (π : Equiv.Perm (Fin n)) (d : ℕ) (newX : Fin n) :
    lisLevelPos π d (lisStepPerm π d newX) = lisLevelPos π (d + 1) newX := by
  simp [lisStepPerm]

/-- Relabeled global column index at level `d + 1` slot `newX` obtained by mapping the level-`d`
column pointer `oldCol < n` through `(lisStepPerm π d).symm`. -/
noncomputable def lisRelabeledCol {n : ℕ} (π : Equiv.Perm (Fin n)) (d : ℕ) (newX : Fin n) : ℕ :=
  let oldCol := blockSubPermCol (lisLevelPart π d) (lisLevelBlockMat π d) (lisStepPerm π d newX)
  if h : oldCol < n then ((lisStepPerm π d).symm ⟨oldCol, h⟩).val else n

/-- Evaluation formula for `lisRelabeledCol`. -/
theorem lisRelabeledCol_eq {n : ℕ} (π : Equiv.Perm (Fin n)) (d : ℕ) (newX : Fin n) :
    lisRelabeledCol π d newX =
      let oldCol := blockSubPermCol (lisLevelPart π d) (lisLevelBlockMat π d) (lisStepPerm π d newX)
      if h : oldCol < n then ((lisStepPerm π d).symm ⟨oldCol, h⟩).val else n := by
  unfold lisRelabeledCol; rfl

/-- `lisRelabeledCol π d newX ≤ n`. -/
theorem lisRelabeledCol_le {n : ℕ} (π : Equiv.Perm (Fin n)) (d : ℕ) (newX : Fin n) :
    lisRelabeledCol π d newX ≤ n := by
  unfold lisRelabeledCol
  dsimp only []
  split_ifs with h
  · exact le_of_lt ((lisStepPerm π d).symm ⟨_, h⟩).isLt
  · exact le_rfl

/-- 4-word distributed state after Phase A (re-ordering and column relabeling):
`(newBlk, origPos, parity, relabeledCol)`. -/
noncomputable def lisRelabeledState {n : ℕ} (π : Equiv.Perm (Fin n)) (d w : ℕ) (newX : Fin n) :
    WVec w 4 :=
  wvec4 (encodeNatWord w ((π (lisLevelPos π (d + 1) newX)).val / 2 ^ (d + 1)))
    (encodeNatWord w (lisLevelPos π (d + 1) newX).val)
    (encodeNatWord w (((π (lisLevelPos π (d + 1) newX)).val / 2 ^ d) % 2))
    (encodeNatWord w (lisRelabeledCol π d newX))

/-- Evaluation formula for `lisRelabeledState`. -/
theorem lisRelabeledState_eq {n : ℕ} (π : Equiv.Perm (Fin n)) (d w : ℕ) (newX : Fin n) :
    lisRelabeledState π d w newX =
      wvec4 (encodeNatWord w ((π (lisLevelPos π (d + 1) newX)).val / 2 ^ (d + 1)))
        (encodeNatWord w (lisLevelPos π (d + 1) newX).val)
        (encodeNatWord w (((π (lisLevelPos π (d + 1) newX)).val / 2 ^ d) % 2))
        (encodeNatWord w (lisRelabeledCol π d newX)) := by
  unfold lisRelabeledState; rfl

/-- Canonical order embedding of child bucket `2 * t + bit` (`bit ∈ {0, 1}`) into parent bucket
`t` at level `d + 1`. -/
noncomputable def lisChildEmb {n : ℕ} (π : Equiv.Perm (Fin n)) (d : ℕ)
    (t : Fin (lisLevelPart π (d + 1)).sizes.length) (bit : ℕ) (hbit : bit < 2) :
    Fin (lisLevelPosList π d (2 * t.val + bit)).length ↪o
      Fin (lisLevelPosList π (d + 1) t.val).length :=
  have hblk : ∀ i : Fin (lisLevelPosList π d (2 * t.val + bit)).length,
      (lisLevelPart π (d + 1)).blockOf ((lisLevelPos π (d + 1)).symm
        (lisLevelEmb π d (2 * t.val + bit) i)) = t := fun i ↦ by
    apply Fin.ext
    rw [← lisLevelPos_bucket_eq, Equiv.apply_symm_apply]
    have hmem : lisLevelEmb π d (2 * t.val + bit) i ∈ lisLevelPosList π d (2 * t.val + bit) := by
      rw [lisLevelEmb_apply]; exact List.getElem_mem i.isLt
    have hdiv := (mem_lisLevelPosList_div_iff π d (2 * t.val + bit) _).mp hmem
    rw [pow_succ, ← Nat.div_div_eq_div_mul, hdiv]
    omega
  have hjLt : ∀ i : Fin (lisLevelPosList π d (2 * t.val + bit)).length,
      let x := (lisLevelPos π (d + 1)).symm (lisLevelEmb π d (2 * t.val + bit) i)
      ((lisLevelPart π (d + 1)).localIdx x).val < (lisLevelPosList π (d + 1) t.val).length :=
    fun i ↦ by
      let x := (lisLevelPos π (d + 1)).symm (lisLevelEmb π d (2 * t.val + bit) i)
      have h1 := ((lisLevelPart π (d + 1)).localIdx x).isLt
      have hsz : (lisLevelPart π (d + 1)).sizes[((lisLevelPart π (d + 1)).blockOf x).val] =
          (lisLevelPosList π (d + 1) t.val).length := by
        rw [lisLevelPart_sizes_getElem, hblk i]
      exact hsz ▸ h1
  have hcomp : ∀ i : Fin (lisLevelPosList π d (2 * t.val + bit)).length,
      let x := (lisLevelPos π (d + 1)).symm (lisLevelEmb π d (2 * t.val + bit) i)
      lisLevelEmb π (d + 1) t.val ⟨((lisLevelPart π (d + 1)).localIdx x).val, hjLt i⟩ =
        lisLevelEmb π d (2 * t.val + bit) i := fun i ↦ by
    intro x
    have hx := ((lisLevelPart π (d + 1)).blockOf_spec x).2.2
    have hgl := lisLevelPos_globalIdx π (d + 1) ((lisLevelPart π (d + 1)).blockOf x)
      ((lisLevelPart π (d + 1)).localIdx x)
    rw [hx] at hgl
    have hcast : ∀ (t' : Fin (lisLevelPart π (d + 1)).sizes.length) (ht : t' = t)
        (k : ℕ) (hk1 : k < (lisLevelPosList π (d + 1) t'.val).length)
        (hk2 : k < (lisLevelPosList π (d + 1) t.val).length),
        lisLevelEmb π (d + 1) t'.val ⟨k, hk1⟩ = lisLevelEmb π (d + 1) t.val ⟨k, hk2⟩ := by
      intro t' ht k _ _; subst ht; rfl
    have hk1 : ((lisLevelPart π (d + 1)).localIdx x).val <
        (lisLevelPosList π (d + 1) ((lisLevelPart π (d + 1)).blockOf x).val).length := by
      rw [← lisLevelPart_sizes_getElem π (d + 1)]; exact ((lisLevelPart π (d + 1)).localIdx x).isLt
    rw [← hcast _ (hblk i) ((lisLevelPart π (d + 1)).localIdx x).val hk1 (hjLt i), ← hgl]
    simp [x]
  OrderEmbedding.ofStrictMono
    (fun i ↦
      let x := (lisLevelPos π (d + 1)).symm (lisLevelEmb π d (2 * t.val + bit) i)
      ⟨((lisLevelPart π (d + 1)).localIdx x).val, hjLt i⟩)
    (fun i₁ i₂ hlt ↦ by
      have h1 := (lisLevelEmb π d (2 * t.val + bit)).strictMono hlt
      rw [← hcomp i₁, ← hcomp i₂] at h1
      exact (lisLevelEmb π (d + 1) t.val).lt_iff_lt.mp h1)

/-- Composition property of `lisChildEmb`: `lisLevelEmb (d + 1) t (lisChildEmb i) =
lisLevelEmb d (2 * t + bit) i`. -/
theorem lisChildEmb_comp {n : ℕ} (π : Equiv.Perm (Fin n)) (d : ℕ)
    (t : Fin (lisLevelPart π (d + 1)).sizes.length) (bit : ℕ) (hbit : bit < 2)
    (i : Fin (lisLevelPosList π d (2 * t.val + bit)).length) :
    lisLevelEmb π (d + 1) t.val (lisChildEmb π d t bit hbit i) =
      lisLevelEmb π d (2 * t.val + bit) i := by
  let x := (lisLevelPos π (d + 1)).symm (lisLevelEmb π d (2 * t.val + bit) i)
  have hblk : (lisLevelPart π (d + 1)).blockOf x = t := by
    apply Fin.ext; rw [← lisLevelPos_bucket_eq]; simp only [x, Equiv.apply_symm_apply]
    have hmem : lisLevelEmb π d (2 * t.val + bit) i ∈ lisLevelPosList π d (2 * t.val + bit) := by
      rw [lisLevelEmb_apply]; exact List.getElem_mem i.isLt
    have hdiv := (mem_lisLevelPosList_div_iff π d (2 * t.val + bit) _).mp hmem
    rw [pow_succ, ← Nat.div_div_eq_div_mul, hdiv]; omega
  have hx := ((lisLevelPart π (d + 1)).blockOf_spec x).2.2
  have hgl := lisLevelPos_globalIdx π (d + 1) ((lisLevelPart π (d + 1)).blockOf x)
    ((lisLevelPart π (d + 1)).localIdx x)
  rw [hx] at hgl
  have hcast : ∀ (t' : Fin (lisLevelPart π (d + 1)).sizes.length) (ht : t' = t)
      (k : ℕ) (hk1 : k < (lisLevelPosList π (d + 1) t'.val).length)
      (hk2 : k < (lisLevelPosList π (d + 1) t.val).length),
      lisLevelEmb π (d + 1) t'.val ⟨k, hk1⟩ = lisLevelEmb π (d + 1) t.val ⟨k, hk2⟩ := by
    intro t' ht k _ _; subst ht; rfl
  have hk1 : ((lisLevelPart π (d + 1)).localIdx x).val <
      (lisLevelPosList π (d + 1) ((lisLevelPart π (d + 1)).blockOf x).val).length := by
    rw [← lisLevelPart_sizes_getElem π (d + 1)]; exact ((lisLevelPart π (d + 1)).localIdx x).isLt
  have hk2 : ((lisLevelPart π (d + 1)).localIdx x).val <
      (lisLevelPosList π (d + 1) t.val).length := by
    simpa only [hblk] using hk1
  change lisLevelEmb π (d + 1) t.val ⟨((lisLevelPart π (d + 1)).localIdx x).val, hk2⟩ = _
  rw [← hcast _ hblk ((lisLevelPart π (d + 1)).localIdx x).val hk1 hk2, ← hgl]; simp [x]

/-- Left-child lifted sub-permutation on block `t` of `lisLevelPart π (d + 1)`. -/
noncomputable def lisChildLiftL {n : ℕ} (π : Equiv.Perm (Fin n)) (d : ℕ)
    (t : Fin (lisLevelPart π (d + 1)).sizes.length) :
    Fin ((lisLevelPart π (d + 1)).sizes[t.val]'t.isLt) ≃.
      Fin ((lisLevelPart π (d + 1)).sizes[t.val]'t.isLt) :=
  pequivCast (lisLevelPart_sizes_getElem π (d + 1) t).symm
    (liftSubPerm (lisChildEmb π d t 0 (by decide)) (lisLevelMat π d (2 * t.val)))

/-- Right-child lifted sub-permutation on block `t` of `lisLevelPart π (d + 1)`. -/
noncomputable def lisChildLiftR {n : ℕ} (π : Equiv.Perm (Fin n)) (d : ℕ)
    (t : Fin (lisLevelPart π (d + 1)).sizes.length) :
    Fin ((lisLevelPart π (d + 1)).sizes[t.val]'t.isLt) ≃.
      Fin ((lisLevelPart π (d + 1)).sizes[t.val]'t.isLt) :=
  pequivCast (lisLevelPart_sizes_getElem π (d + 1) t).symm
    (liftSubPerm (lisChildEmb π d t 1 (by decide)) (lisLevelMat π d (2 * t.val + 1)))

/-- **Inductive block-matrix merge**: `boxdot (lisChildLiftL π d t) (lisChildLiftR π d t)` equals
`lisLevelBlockMat π (d + 1) t`. -/
theorem lisLevelBlockMat_succ_eq_boxdot {n : ℕ} (π : Equiv.Perm (Fin n)) (d : ℕ)
    (t : Fin (lisLevelPart π (d + 1)).sizes.length) :
    boxdot (lisChildLiftL π d t) (lisChildLiftR π d t) = lisLevelBlockMat π (d + 1) t := by
  unfold lisChildLiftL lisChildLiftR lisLevelBlockMat
  rw [pequivCast_boxdot]
  congr 1
  exact (lisLevelMat_succ π d t.val
    (lisChildEmb π d t 0 (by decide)) (lisChildEmb π d t 1 (by decide))
    (fun i ↦ lisChildEmb_comp π d t 0 (by decide) i)
    (fun j ↦ lisChildEmb_comp π d t 1 (by decide) j)).symm

private lemma blockSubPermCol_lisChildLift {n : ℕ} (π : Equiv.Perm (Fin n)) (d : ℕ)
    (bit : ℕ) (hbit : bit < 2) (newX : Fin n) :
    let lift : ∀ t : Fin (lisLevelPart π (d + 1)).sizes.length,
        Fin ((lisLevelPart π (d + 1)).sizes[t.val]'t.isLt) ≃.
          Fin ((lisLevelPart π (d + 1)).sizes[t.val]'t.isLt) := fun t ↦
      pequivCast (lisLevelPart_sizes_getElem π (d + 1) t).symm
        (liftSubPerm (lisChildEmb π d t bit hbit) (lisLevelMat π d (2 * t.val + bit)))
    blockSubPermCol (lisLevelPart π (d + 1)) lift newX =
      if ((π (lisLevelPos π (d + 1) newX)).val / 2 ^ d) % 2 = bit then
        lisRelabeledCol π d newX
      else newX.val := by
  intro lift
  let P1 := lisLevelPart π (d + 1)
  let P0 := lisLevelPart π d
  let t := P1.blockOf newX
  let r := P1.localIdx newX
  have hnewX : P1.globalIdx t r = newX := (P1.blockOf_spec newX).2.2
  have hnewBlk : (π (lisLevelPos π (d + 1) newX)).val / 2 ^ (d + 1) = t.val :=
    lisLevelPos_bucket_eq π (d + 1) newX
  let oldX := lisStepPerm π d newX
  let t0 := P0.blockOf oldX
  let r0 := P0.localIdx oldX
  have holdX : P0.globalIdx t0 r0 = oldX := (P0.blockOf_spec oldX).2.2
  have ht0_val : t0.val = (π (lisLevelPos π (d + 1) newX)).val / 2 ^ d := by
    have h1 := lisLevelPos_bucket_eq π d oldX
    rw [lisLevelPos_stepPerm] at h1; exact h1.symm
  have hdiv2 : t0.val / 2 = t.val := by
    rw [ht0_val, Nat.div_div_eq_div_mul, ← pow_succ]; exact hnewBlk
  let r' : Fin (lisLevelPosList π (d + 1) t.val).length :=
    ⟨r.val, by rw [← lisLevelPart_sizes_getElem π (d + 1) t]; exact r.isLt⟩
  have hpos_eq : lisLevelEmb π (d + 1) t.val r' = lisLevelPos π (d + 1) newX := by
    have hgl := lisLevelPos_globalIdx π (d + 1) t r
    rw [hnewX] at hgl; exact hgl.symm
  conv_lhs => rw [← hnewX, blockSubPermCol_globalIdx]
  dsimp only [lift]
  rw [pequivCast_apply]
  by_cases hpar : ((π (lisLevelPos π (d + 1) newX)).val / 2 ^ d) % 2 = bit
  · simp only [hpar, ↓reduceIte]
    have ht0_eq : t0.val = 2 * t.val + bit := by omega
    let i : Fin (lisLevelPosList π d (2 * t.val + bit)).length :=
      ⟨r0.val, by rw [← ht0_eq, ← lisLevelPart_sizes_getElem]; exact r0.isLt⟩
    have hi_emb : lisLevelEmb π d (2 * t.val + bit) i = lisLevelPos π (d + 1) newX := by
      have hgl := lisLevelPos_globalIdx π d t0 r0
      rw [holdX, lisLevelPos_stepPerm] at hgl
      have hcast : ∀ (k : ℕ) (hk : t0.val = k) (j : ℕ)
          (hj1 : j < (lisLevelPosList π d t0.val).length)
          (hj2 : j < (lisLevelPosList π d k).length),
          lisLevelEmb π d t0.val ⟨j, hj1⟩ = lisLevelEmb π d k ⟨j, hj2⟩ := by
        intro k hk j _ _; subst hk; rfl
      have hr0' : r0.val < (lisLevelPosList π d t0.val).length := by
        rw [← lisLevelPart_sizes_getElem]; exact r0.isLt
      rw [← hcast _ ht0_eq r0.val hr0' i.isLt, ← hgl]
    have hr'_eq : lisChildEmb π d t bit hbit i = r' :=
      (lisLevelEmb π (d + 1) t.val).injective
        ((lisChildEmb_comp π d t bit hbit i).trans (hi_emb.trans hpos_eq.symm))
    change Option.elim ((liftSubPerm (lisChildEmb π d t bit hbit)
        (lisLevelMat π d (2 * t.val + bit)) r').map _) n _ = _
    rw [← hr'_eq, liftSubPerm_in]
    unfold lisRelabeledCol
    have holdCol : blockSubPermCol P0 (lisLevelBlockMat π d) oldX =
        Option.elim (lisLevelMat π d (2 * t.val + bit) i) n fun j ↦
          (P0.globalIdx t0 ⟨j.val, by
            rw [lisLevelPart_sizes_getElem, ht0_eq]; exact j.isLt⟩).val := by
      rw [← holdX, blockSubPermCol_globalIdx]
      unfold lisLevelBlockMat
      rw [pequivCast_apply]
      have hcastM : ∀ (k : ℕ) (hk : t0.val = k) (j : ℕ)
          (hj1 : j < (lisLevelPosList π d t0.val).length)
          (hj2 : j < (lisLevelPosList π d k).length),
          Option.elim ((lisLevelMat π d t0.val ⟨j, hj1⟩).map
              fun c ↦ (⟨c.val, by rw [lisLevelPart_sizes_getElem]; exact c.isLt⟩ :
                Fin (P0.sizes[t0.val]'t0.isLt))) n
            (fun c ↦ (P0.globalIdx t0 c).val) =
          Option.elim (lisLevelMat π d k ⟨j, hj2⟩) n fun c ↦
            (P0.globalIdx t0 ⟨c.val, by
              rw [lisLevelPart_sizes_getElem, hk]; exact c.isLt⟩).val := by
        intro k hk j hj1 hj2; subst hk
        cases lisLevelMat π d t0.val ⟨j, hj1⟩ <;> rfl
      exact hcastM _ ht0_eq r0.val _ i.isLt
    change _ = if h : blockSubPermCol P0 (lisLevelBlockMat π d) oldX < n then
      ((lisStepPerm π d).symm ⟨blockSubPermCol P0 (lisLevelBlockMat π d) oldX, h⟩).val else n
    rw [holdCol]
    cases hM : lisLevelMat π d (2 * t.val + bit) i with
    | none => simp
    | some j =>
      simp only [Option.map_some, Option.elim_some]
      have hlt : (P0.globalIdx t0 ⟨j.val, by
          rw [lisLevelPart_sizes_getElem, ht0_eq]; exact j.isLt⟩).val < n :=
        (P0.globalIdx t0 _).isLt
      simp only [hlt, ↓reduceDIte]
      have hstep : (lisStepPerm π d).symm
          (P0.globalIdx t0 ⟨j.val, by rw [lisLevelPart_sizes_getElem, ht0_eq]; exact j.isLt⟩) =
          P1.globalIdx t ⟨(lisChildEmb π d t bit hbit j).val, by
            rw [lisLevelPart_sizes_getElem]; exact (lisChildEmb π d t bit hbit j).isLt⟩ := by
        apply (lisLevelPos π (d + 1)).injective
        rw [← lisLevelPos_stepPerm, Equiv.apply_symm_apply, lisLevelPos_globalIdx,
          lisLevelPos_globalIdx, lisChildEmb_comp]
        have hcast : ∀ (k : ℕ) (hk : t0.val = k) (jj : ℕ)
            (hj1 : jj < (lisLevelPosList π d t0.val).length)
            (hj2 : jj < (lisLevelPosList π d k).length),
            lisLevelEmb π d t0.val ⟨jj, hj1⟩ = lisLevelEmb π d k ⟨jj, hj2⟩ := by
          intro k hk jj _ _; subst hk; rfl
        exact hcast _ ht0_eq j.val _ j.isLt
      exact (congrArg Fin.val hstep).symm
  · simp only [hpar, ↓reduceIte]
    have hnot : r' ∉ Set.range (lisChildEmb π d t bit hbit) := by
      rintro ⟨i, hi⟩
      have h1 := lisChildEmb_comp π d t bit hbit i
      rw [hi, hpos_eq] at h1
      have hmem : lisLevelPos π (d + 1) newX ∈ lisLevelPosList π d (2 * t.val + bit) := by
        rw [h1, lisLevelEmb_apply]; exact List.getElem_mem i.isLt
      have hdiv := (mem_lisLevelPosList_div_iff π d (2 * t.val + bit) _).mp hmem
      omega
    change Option.elim ((liftSubPerm (lisChildEmb π d t bit hbit)
        (lisLevelMat π d (2 * t.val + bit)) r').map _) n _ = newX.val
    rw [liftSubPerm_out _ _ r' hnot]
    simp only [Option.map_some, Option.elim_some]
    exact congrArg Fin.val hnewX

/-- Exact correspondence between `lisRelabeledCol` and the left/right lifted child columns
`lisChildLiftL` and `lisChildLiftR` on `lisLevelPart π (d + 1)`. -/
theorem lisRelabeledCol_eq_child_cols {n : ℕ} (π : Equiv.Perm (Fin n)) (d : ℕ) (newX : Fin n) :
    let parity := ((π (lisLevelPos π (d + 1) newX)).val / 2 ^ d) % 2
    blockSubPermCol (lisLevelPart π (d + 1)) (lisChildLiftL π d) newX =
      (if parity = 0 then lisRelabeledCol π d newX else newX.val) ∧
    blockSubPermCol (lisLevelPart π (d + 1)) (lisChildLiftR π d) newX =
      (if parity = 1 then lisRelabeledCol π d newX else newX.val) := by
  refine ⟨?_, ?_⟩
  · exact blockSubPermCol_lisChildLift π d 0 (by decide) newX
  · exact blockSubPermCol_lisChildLift π d 1 (by decide) newX

end LISTreeStateAlgebra

end Papers.arxiv_2404_13486
