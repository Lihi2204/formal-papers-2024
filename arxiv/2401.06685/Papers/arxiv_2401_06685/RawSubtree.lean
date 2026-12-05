module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tung Nguyen, Alex Scott, Paul Seymour, "A
   counterexample to the coarse Menger conjecture", arXiv:2401.06685,
   https://arxiv.org/abs/2401.06685. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_06685.RawGraph

/-!
# Recursive Subtree Embeddings `G_{k - d} ↪g G_k` for `arxiv-2401.06685`

This module constructs and analyzes the recursive subtree embeddings of
`SimpleGraph.rawCounterGraph` for the inductive disjoint-paths theorem (`\label{counterbetter}`):

1. **Subtree embedding `rawSubtreeEmbed`**:
   embeds `rawCounterGraph (k - d)` as the copy of `G_{k - d}` rooted at internal tree vertex
   `(d, p)` inside `rawCounterGraph k` (`d ≤ k - 2`), with `@[simp]` specializations at `d = 1`
   mapping to the left and right children `rawA1`, `rawA2` and middle boundary `rawQ1`, `rawQ2`.
2. **Exact boundary cut `rawSubtreeEmbed_adj_outside`**:
   classifies every edge exiting `Set.range (rawSubtreeEmbed k d hd p)`: an inside vertex
   adjacent to an outside vertex must belong to `{rawRoot, rawS1, rawS2, rawT1, rawT2}`, with
   exact uniqueness of the outside endpoint and horizontal boundary guards `0 < p.1`,
   `p.1 + 1 < 2 ^ d`.
3. **Non-vacuity witness**:
   concrete boundary-cut witness at `k = 3, d = 1`.

## Main declarations

* `SimpleGraph.rawSubtreeEmbed`, `SimpleGraph.rawSubtreeEmbed_apply`,
  `SimpleGraph.rawSubtreeEmbed_mem_Z_iff`, `SimpleGraph.rawSubtreeEmbed_root`.
* `SimpleGraph.rawSubtreeEmbed_left_root`, `SimpleGraph.rawSubtreeEmbed_right_root`,
  `SimpleGraph.rawSubtreeEmbed_left_s1`, `SimpleGraph.rawSubtreeEmbed_left_s2`,
  `SimpleGraph.rawSubtreeEmbed_left_t1`, `SimpleGraph.rawSubtreeEmbed_left_t2`,
  `SimpleGraph.rawSubtreeEmbed_right_s1`, `SimpleGraph.rawSubtreeEmbed_right_s2`,
  `SimpleGraph.rawSubtreeEmbed_right_t1`, `SimpleGraph.rawSubtreeEmbed_right_t2`.
* `SimpleGraph.rawSubtreeEmbed_adj_outside`.
* `SimpleGraph.rawSubtreeEmbed_witness_three`.

## Source correspondence

Corresponds to Section 2 of `main.tex` (lines 327–330 and
495–507): recursive copies of `G_h` inside `G_k` at non-leaf tree vertices `v`, applied at
`h = k - 1` (roots `a₁, a₂`) and at arbitrary depth `h = k - d - 1` (root `c`).
-/

@[expose] public section

namespace Papers.arxiv_2401_06685

open SimpleGraph

/-! ### 1. Subtree Embeddings `G_{k - d} ↪g G_k` -/

section SubtreeEmbedding

/-- Graph embedding of the depth-`(k - d)` copy `G_{k - d}` at internal vertex `(d, p)` into
`rawCounterGraph k` (`d ≤ k - 2`). -/
def rawSubtreeEmbed (k d : ℕ) (hd : d ≤ k - 2) (p : Fin (2 ^ d)) :
    rawCounterGraph (k - d) ↪g rawCounterGraph k :=
  let f : RawCounterVertex (k - d) → RawCounterVertex k
    | Sum.inl ⟨e, q⟩ =>
      Sum.inl ⟨⟨d + e.1, by omega⟩, ⟨2 ^ e.1 * p.1 + q.1, by
        have hp : p.1 + 1 ≤ 2 ^ d := p.isLt
        have hq : q.1 < 2 ^ e.1 := q.isLt
        have hmul : 2 ^ e.1 * (p.1 + 1) ≤ 2 ^ (d + e.1) := by
          rw [Nat.pow_add, Nat.mul_comm (2 ^ d)]
          exact Nat.mul_le_mul_left _ hp
        have heq : 2 ^ e.1 * (p.1 + 1) = 2 ^ e.1 * p.1 + 2 ^ e.1 := Nat.mul_succ _ _
        dsimp only; omega⟩⟩
    | Sum.inr z =>
      Sum.inr ⟨2 ^ (k - d - 1) * p.1 + z.1, by
        have hp : p.1 + 1 ≤ 2 ^ d := p.isLt
        have hz : z.1 < 2 ^ (k - d - 1) + 2 := z.isLt
        have hmul : 2 ^ (k - d - 1) * (p.1 + 1) ≤ 2 ^ (k - 1) := by
          have hk1 : d + (k - d - 1) = k - 1 := by omega
          rw [← hk1, Nat.pow_add, Nat.mul_comm (2 ^ d)]
          exact Nat.mul_le_mul_left _ hp
        have heq : 2 ^ (k - d - 1) * (p.1 + 1) = 2 ^ (k - d - 1) * p.1 + 2 ^ (k - d - 1) :=
          Nat.mul_succ _ _
        omega⟩
  { toFun := f
    inj' := fun x y hxy ↦ by
      rcases x with ⟨⟨ex, hex⟩, ⟨qx, hqx⟩⟩ | ⟨zx, hzx⟩ <;>
        rcases y with ⟨⟨ey, hey⟩, ⟨qy, hqy⟩⟩ | ⟨zy, hzy⟩
      · dsimp only [f] at hxy
        have hinj := Sum.inl.inj hxy
        have hde : d + ex = d + ey := Fin.mk.inj (Sigma.ext_iff.mp hinj).1
        have hex_eq : ex = ey := by omega
        subst hex_eq
        have hq_sum : 2 ^ ex * p.1 + qx = 2 ^ ex * p.1 + qy := by
          simpa using Fin.mk.inj (eq_of_heq (Sigma.ext_iff.mp hinj).2)
        exact congrArg Sum.inl (Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega))))
      · dsimp only [f] at hxy; cases hxy
      · dsimp only [f] at hxy; cases hxy
      · dsimp only [f] at hxy
        have hz_sum := Fin.mk.inj (Sum.inr.inj hxy)
        exact congrArg Sum.inr (Fin.ext (by dsimp only; omega))
    map_rel_iff' := fun {x y} ↦ by
      have hpow_step : ∀ e : ℕ, 2 ^ (e + 1) = 2 * 2 ^ e := fun e ↦ by
        rw [Nat.pow_succ, Nat.mul_comm]
      have hpow_leaf : ∀ e : ℕ, e + 2 = k - d → 2 ^ (k - d - 1) = 2 * 2 ^ e := fun e he ↦ by
        have hk : k - d - 1 = e + 1 := by omega
        rw [hk, Nat.pow_succ, Nat.mul_comm]
      change (rawCounterGraph k).Adj (f x) (f y) ↔ (rawCounterGraph (k - d)).Adj x y
      rcases x with ⟨⟨ex, hex⟩, ⟨qx, hqx⟩⟩ | ⟨zx, hzx⟩ <;>
        rcases y with ⟨⟨ey, hey⟩, ⟨qy, hqy⟩⟩ | ⟨zy, hzy⟩
      · dsimp only [f]
        rw [rawCounterGraph_adj_inl_inl, rawCounterGraph_adj_inl_inl]
        dsimp only
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · have hye : ey = ex + 1 := by omega
            subst hye
            rw [hpow_step, Nat.mul_assoc] at h2
            exact Or.inl ⟨rfl, by omega⟩
          · have hxe : ex = ey + 1 := by omega
            subst hxe
            rw [hpow_step, Nat.mul_assoc] at h2
            exact Or.inr ⟨rfl, by omega⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · have hye : ey = ex + 1 := h1
            subst hye
            rw [hpow_step, Nat.mul_assoc]
            exact Or.inl ⟨by omega, by omega⟩
          · have hxe : ex = ey + 1 := h1
            subst hxe
            rw [hpow_step, Nat.mul_assoc]
            exact Or.inr ⟨by omega, by omega⟩
      · dsimp only [f]
        rw [rawCounterGraph_adj_inl_inr, rawCounterGraph_adj_inl_inr]
        dsimp only
        constructor
        · rintro ⟨h1, h2⟩
          have h1' : ex + 2 = k - d := by omega
          rw [hpow_leaf ex h1', Nat.mul_assoc] at h2
          exact ⟨h1', by omega⟩
        · rintro ⟨h1, h2⟩
          rw [hpow_leaf ex h1, Nat.mul_assoc]
          exact ⟨by omega, by omega⟩
      · dsimp only [f]
        rw [rawCounterGraph_adj_inr_inl, rawCounterGraph_adj_inr_inl]
        dsimp only
        constructor
        · rintro ⟨h1, h2⟩
          have h1' : ey + 2 = k - d := by omega
          rw [hpow_leaf ey h1', Nat.mul_assoc] at h2
          exact ⟨h1', by omega⟩
        · rintro ⟨h1, h2⟩
          rw [hpow_leaf ey h1, Nat.mul_assoc]
          exact ⟨by omega, by omega⟩
      · dsimp only [f]
        rw [rawCounterGraph_adj_inr_inr, rawCounterGraph_adj_inr_inr]
        dsimp only
        omega }

/-- Evaluative formula for `SimpleGraph.rawSubtreeEmbed`. -/
lemma rawSubtreeEmbed_apply (k d : ℕ) (hd : d ≤ k - 2) (p : Fin (2 ^ d))
    (x : RawCounterVertex (k - d)) :
    rawSubtreeEmbed k d hd p x = match x with
      | Sum.inl ⟨e, q⟩ =>
        Sum.inl ⟨⟨d + e.1, by omega⟩, ⟨2 ^ e.1 * p.1 + q.1, by
          have hp : p.1 + 1 ≤ 2 ^ d := p.isLt
          have hq : q.1 < 2 ^ e.1 := q.isLt
          have hmul : 2 ^ e.1 * (p.1 + 1) ≤ 2 ^ (d + e.1) := by
            rw [Nat.pow_add, Nat.mul_comm (2 ^ d)]
            exact Nat.mul_le_mul_left _ hp
          have heq : 2 ^ e.1 * (p.1 + 1) = 2 ^ e.1 * p.1 + 2 ^ e.1 := Nat.mul_succ _ _
          dsimp only; omega⟩⟩
      | Sum.inr z =>
        Sum.inr ⟨2 ^ (k - d - 1) * p.1 + z.1, by
          have hp : p.1 + 1 ≤ 2 ^ d := p.isLt
          have hz : z.1 < 2 ^ (k - d - 1) + 2 := z.isLt
          have hmul : 2 ^ (k - d - 1) * (p.1 + 1) ≤ 2 ^ (k - 1) := by
            have hk1 : d + (k - d - 1) = k - 1 := by omega
            rw [← hk1, Nat.pow_add, Nat.mul_comm (2 ^ d)]
            exact Nat.mul_le_mul_left _ hp
          have heq : 2 ^ (k - d - 1) * (p.1 + 1) = 2 ^ (k - d - 1) * p.1 + 2 ^ (k - d - 1) :=
            Nat.mul_succ _ _
          omega⟩ := by
  rcases x with ⟨e, q⟩ | z <;> rfl

@[simp] lemma rawSubtreeEmbed_mem_Z_iff (k d : ℕ) (hd : d ≤ k - 2) (p : Fin (2 ^ d))
    (x : RawCounterVertex (k - d)) :
    rawSubtreeEmbed k d hd p x ∈ rawCounterZ k ↔ x ∈ rawCounterZ (k - d) := by
  rcases x with ⟨e, q⟩ | z <;> simp [rawSubtreeEmbed_apply]

/-- The subtree embedding sends the root of `G_{k - d}` to `(d, p)` in `G_k`. -/
lemma rawSubtreeEmbed_root (k d : ℕ) (hk : 2 ≤ k) (hd : d ≤ k - 2) (p : Fin (2 ^ d)) :
    rawSubtreeEmbed k d hd p (rawRoot (k - d) (by omega)) =
      Sum.inl ⟨⟨d, by omega⟩, p⟩ := by
  rw [rawRoot_def, rawSubtreeEmbed_apply]
  apply congrArg Sum.inl
  refine Sigma.ext (Fin.ext (by simp)) (heq_of_eq (Fin.ext ?_))
  dsimp only; simp

@[simp] lemma rawSubtreeEmbed_left_root {k : ℕ} (hk : 3 ≤ k) :
    rawSubtreeEmbed k 1 (by omega) 0 (rawRoot (k - 1) (by omega)) = rawA1 k hk := by
  rw [rawSubtreeEmbed_root k 1 (by omega) (by omega), rawA1_def]
  rfl

@[simp] lemma rawSubtreeEmbed_right_root {k : ℕ} (hk : 3 ≤ k) :
    rawSubtreeEmbed k 1 (by omega) 1 (rawRoot (k - 1) (by omega)) = rawA2 k hk := by
  rw [rawSubtreeEmbed_root k 1 (by omega) (by omega), rawA2_def]
  rfl

@[simp] lemma rawSubtreeEmbed_left_s1 {k : ℕ} (hk : 3 ≤ k) :
    rawSubtreeEmbed k 1 (by omega) 0 (rawS1 (k - 1)) = rawS1 k := by
  rw [rawS1_def, rawSubtreeEmbed_apply, rawS1_def]
  exact congrArg Sum.inr (Fin.ext (by simp))

@[simp] lemma rawSubtreeEmbed_left_s2 {k : ℕ} (hk : 3 ≤ k) :
    rawSubtreeEmbed k 1 (by omega) 0 (rawS2 (k - 1)) = rawS2 k := by
  rw [rawS2_def, rawSubtreeEmbed_apply, rawS2_def]
  exact congrArg Sum.inr (Fin.ext (by simp))

@[simp] lemma rawSubtreeEmbed_left_t1 {k : ℕ} (hk : 3 ≤ k) :
    rawSubtreeEmbed k 1 (by omega) 0 (rawT1 (k - 1)) = rawQ1 k := by
  rw [rawT1_def, rawSubtreeEmbed_apply, rawQ1_def]
  apply congrArg Sum.inr; refine Fin.ext ?_
  have hkd : k - 1 - 1 = k - 2 := by omega
  dsimp only; rw [hkd]; simp

@[simp] lemma rawSubtreeEmbed_left_t2 {k : ℕ} (hk : 3 ≤ k) :
    rawSubtreeEmbed k 1 (by omega) 0 (rawT2 (k - 1)) = rawQ2 k := by
  rw [rawT2_def, rawSubtreeEmbed_apply, rawQ2_def]
  apply congrArg Sum.inr; refine Fin.ext ?_
  have hkd : k - 1 - 1 = k - 2 := by omega
  dsimp only; rw [hkd]; simp

@[simp] lemma rawSubtreeEmbed_right_s1 {k : ℕ} (hk : 3 ≤ k) :
    rawSubtreeEmbed k 1 (by omega) 1 (rawS1 (k - 1)) = rawQ1 k := by
  rw [rawS1_def, rawSubtreeEmbed_apply, rawQ1_def]
  apply congrArg Sum.inr; refine Fin.ext ?_
  have hkd : k - 1 - 1 = k - 2 := by omega
  dsimp only; rw [hkd]; simp

@[simp] lemma rawSubtreeEmbed_right_s2 {k : ℕ} (hk : 3 ≤ k) :
    rawSubtreeEmbed k 1 (by omega) 1 (rawS2 (k - 1)) = rawQ2 k := by
  rw [rawS2_def, rawSubtreeEmbed_apply, rawQ2_def]
  apply congrArg Sum.inr; refine Fin.ext ?_
  have hkd : k - 1 - 1 = k - 2 := by omega
  dsimp only; rw [hkd]; simp

@[simp] lemma rawSubtreeEmbed_right_t1 {k : ℕ} (hk : 3 ≤ k) :
    rawSubtreeEmbed k 1 (by omega) 1 (rawT1 (k - 1)) = rawT1 k := by
  rw [rawT1_def, rawSubtreeEmbed_apply, rawT1_def]
  apply congrArg Sum.inr; refine Fin.ext ?_
  have hpow : 2 ^ (k - 1) = 2 ^ (k - 2) + 2 ^ (k - 2) := by
    have hk1 : k - 1 = (k - 2) + 1 := by omega
    rw [hk1, Nat.pow_succ, Nat.mul_two]
  have hkd : k - 1 - 1 = k - 2 := by omega
  dsimp only; rw [hkd]; change 2 ^ (k - 2) * (1 : Fin (2 ^ 1)).1 + 2 ^ (k - 2) = 2 ^ (k - 1)
  have h1 : (1 : Fin (2 ^ 1)).1 = 1 := rfl
  rw [h1]; omega

@[simp] lemma rawSubtreeEmbed_right_t2 {k : ℕ} (hk : 3 ≤ k) :
    rawSubtreeEmbed k 1 (by omega) 1 (rawT2 (k - 1)) = rawT2 k := by
  rw [rawT2_def, rawSubtreeEmbed_apply, rawT2_def]
  apply congrArg Sum.inr; refine Fin.ext ?_
  have hpow : 2 ^ (k - 1) = 2 ^ (k - 2) + 2 ^ (k - 2) := by
    have hk1 : k - 1 = (k - 2) + 1 := by omega
    rw [hk1, Nat.pow_succ, Nat.mul_two]
  have hkd : k - 1 - 1 = k - 2 := by omega
  dsimp only; rw [hkd]; change 2 ^ (k - 2) * (1 : Fin (2 ^ 1)).1 + (2 ^ (k - 2) + 1) =
    2 ^ (k - 1) + 1
  have h1 : (1 : Fin (2 ^ 1)).1 = 1 := rfl
  rw [h1]; omega

end SubtreeEmbedding

/-! ### 2. Exact Boundary Cut Characterization and Witness -/

section BoundaryCut

private lemma mem_range_rawSubtreeEmbed_inl {k d : ℕ} (hd : d ≤ k - 2) (p : Fin (2 ^ d))
    {v : RawTreeVertex k} :
    Sum.inl v ∈ Set.range (rawSubtreeEmbed k d hd p) ↔
      d ≤ v.1.1 ∧ 2 ^ (v.1.1 - d) * p.1 ≤ v.2.1 ∧
        v.2.1 < 2 ^ (v.1.1 - d) * p.1 + 2 ^ (v.1.1 - d) := by
  rcases v with ⟨⟨dv, hdv⟩, ⟨jv, hjv⟩⟩
  dsimp only
  constructor
  · rintro ⟨x, hx⟩
    rcases x with ⟨⟨e, he⟩, ⟨q, hq⟩⟩ | z
    · rw [rawSubtreeEmbed_apply] at hx
      have h_sig := Sum.inl.inj hx
      have hde : d + e = dv := Fin.mk.inj (Sigma.ext_iff.mp h_sig).1
      subst hde
      have hqv : 2 ^ e * p.1 + q = jv := by
        simpa using Fin.mk.inj (eq_of_heq (Sigma.ext_iff.mp h_sig).2)
      have he_eq : d + e - d = e := by omega
      dsimp only at hq ⊢
      rw [he_eq]
      exact ⟨by omega, by omega, by omega⟩
    · rw [rawSubtreeEmbed_apply] at hx; cases hx
  · rintro ⟨hdv_ge, hlo, hhi⟩
    let e : ℕ := dv - d
    have he_lt : e < k - d - 1 := by omega
    let q : ℕ := jv - 2 ^ e * p.1
    have hq_lt : q < 2 ^ e := by dsimp only [q, e]; omega
    refine ⟨Sum.inl ⟨⟨e, he_lt⟩, ⟨q, hq_lt⟩⟩, ?_⟩
    rw [rawSubtreeEmbed_apply]
    have hde : d + e = dv := by dsimp only [e]; omega
    apply congrArg Sum.inl
    refine Sigma.ext (Fin.ext hde) ?_
    refine Fin.heq_ext_iff (congrArg (2 ^ ·) hde) |>.mpr ?_
    dsimp only [e, q]
    omega

private lemma mem_range_rawSubtreeEmbed_inr {k d : ℕ} (hd : d ≤ k - 2) (p : Fin (2 ^ d))
    {z : Fin (2 ^ (k - 1) + 2)} :
    Sum.inr z ∈ Set.range (rawSubtreeEmbed k d hd p) ↔
      2 ^ (k - d - 1) * p.1 ≤ z.1 ∧ z.1 ≤ 2 ^ (k - d - 1) * p.1 + 2 ^ (k - d - 1) + 1 := by
  constructor
  · rintro ⟨x, hx⟩
    rcases x with ⟨e, q⟩ | ⟨z', hz'⟩
    · rw [rawSubtreeEmbed_apply] at hx; cases hx
    · rw [rawSubtreeEmbed_apply] at hx
      have hze : 2 ^ (k - d - 1) * p.1 + z' = z.1 := Fin.mk.inj (Sum.inr.inj hx)
      have hz'_le : z' ≤ 2 ^ (k - d - 1) + 1 := by omega
      omega
  · rintro ⟨hlo, hhi⟩
    let z' : ℕ := z.1 - 2 ^ (k - d - 1) * p.1
    have hz'_lt : z' < 2 ^ (k - d - 1) + 2 := by dsimp only [z']; omega
    refine ⟨Sum.inr ⟨z', hz'_lt⟩, ?_⟩
    rw [rawSubtreeEmbed_apply]
    exact congrArg Sum.inr (Fin.ext (by dsimp only [z']; omega))

private lemma rawSubtreeEmbed_adj_outside_inl_inl {k d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ k - 2)
    (p : Fin (2 ^ d)) {e : Fin (k - d - 1)} {q : Fin (2 ^ e.1)}
    {dy : Fin (k - 1)} {jy : Fin (2 ^ dy.1)}
    (hy : (Sum.inl ⟨dy, jy⟩ : RawCounterVertex k) ∉ Set.range (rawSubtreeEmbed k d hd2 p))
    (hadj : (rawCounterGraph k).Adj (rawSubtreeEmbed k d hd2 p (.inl ⟨e, q⟩)) (.inl ⟨dy, jy⟩)) :
    Sum.inl ⟨e, q⟩ = rawRoot (k - d) (by omega) ∧
      (Sum.inl ⟨dy, jy⟩ : RawCounterVertex k) = Sum.inl ⟨⟨d - 1, by omega⟩, ⟨p.1 / 2, by
        have hp := p.isLt
        have hpow : 2 ^ d = 2 * 2 ^ (d - 1) := by
          have hd' : d = (d - 1) + 1 := by omega
          conv_lhs => rw [hd', Nat.pow_succ, Nat.mul_comm]
        dsimp only; omega⟩⟩ := by
  rw [rawSubtreeEmbed_apply, rawCounterGraph_adj_inl_inl] at hadj
  rcases e with ⟨e, he⟩
  rcases q with ⟨q, hq⟩
  rcases dy with ⟨dy, hdy⟩
  rcases jy with ⟨jy, hjy⟩
  dsimp only at hadj hjy hq
  rcases hadj with ⟨_, hchild⟩ | ⟨_, hpar⟩
  · exfalso
    apply hy
    rw [mem_range_rawSubtreeEmbed_inl]
    have hdy_eq : dy = d + (e + 1) := by omega
    subst hdy_eq
    dsimp only
    rw [Nat.add_sub_cancel_left, Nat.pow_succ, Nat.mul_comm (2 ^ e) 2, Nat.mul_assoc]
    omega
  · by_cases he0 : e = 0
    · have hdy_eq : dy = d - 1 := by omega
      subst hdy_eq
      refine ⟨?_, ?_⟩
      · subst he0
        have hq0 : q = 0 := by have hq' : q < 2 ^ 0 := hq; omega
        subst hq0; rw [rawRoot_def]
      · apply congrArg Sum.inl
        have hq0 : q = 0 := by subst he0; have hq' : q < 2 ^ 0 := hq; omega
        have hjy_eq : jy = p.1 / 2 := by
          subst he0 hq0
          have hp2 : 2 ^ 0 * p.1 + 0 = p.1 := by simp
          omega
        exact Sigma.ext rfl (heq_of_eq (Fin.ext hjy_eq))
    · exfalso
      apply hy
      rw [mem_range_rawSubtreeEmbed_inl]
      have hdy_sub : dy - d = e - 1 := by omega
      have he_pow : 2 ^ e = 2 * 2 ^ (dy - d) := by
        have he1 : e = (dy - d) + 1 := by omega
        rw [he1, Nat.pow_succ, Nat.mul_comm]
      rw [he_pow, Nat.mul_assoc] at hpar
      dsimp only
      omega

private lemma rawSubtreeEmbed_adj_outside_inr_inl {k d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ k - 2)
    (p : Fin (2 ^ d)) {z : Fin (2 ^ (k - d - 1) + 2)}
    {dy : Fin (k - 1)} {jy : Fin (2 ^ dy.1)}
    (hy : (Sum.inl ⟨dy, jy⟩ : RawCounterVertex k) ∉ Set.range (rawSubtreeEmbed k d hd2 p))
    (hadj : (rawCounterGraph k).Adj (rawSubtreeEmbed k d hd2 p (.inr z)) (.inl ⟨dy, jy⟩)) :
    (Sum.inr z = rawS2 (k - d) ∧ 0 < p.1 ∧
        (Sum.inl ⟨dy, jy⟩ : RawCounterVertex k) = Sum.inl ⟨⟨k - 2, by omega⟩,
          ⟨2 ^ (k - d - 2) * p.1 - 1, by
            dsimp only
            have hk2 : d + (k - d - 2) = k - 2 := by omega
            rw [← hk2, Nat.pow_add, Nat.mul_comm (2 ^ d)]
            have hm : 2 ^ (k - d - 2) * p.1 < 2 ^ (k - d - 2) * 2 ^ d :=
              Nat.mul_lt_mul_of_pos_left p.isLt (Nat.two_pow_pos _)
            omega⟩⟩) ∨
      (Sum.inr z = rawT1 (k - d) ∧ ∃ hp : p.1 + 1 < 2 ^ d,
        (Sum.inl ⟨dy, jy⟩ : RawCounterVertex k) = Sum.inl ⟨⟨k - 2, by omega⟩,
          ⟨2 ^ (k - d - 2) * (p.1 + 1), by
            dsimp only
            have hk2 : d + (k - d - 2) = k - 2 := by omega
            rw [← hk2, Nat.pow_add, Nat.mul_comm (2 ^ d)]
            exact Nat.mul_lt_mul_of_pos_left hp (Nat.two_pow_pos _)⟩⟩) := by
  rw [rawSubtreeEmbed_apply, rawCounterGraph_adj_inr_inl] at hadj
  rcases z with ⟨z, hz⟩
  rcases dy with ⟨dy, hdy⟩
  rcases jy with ⟨jy, hjy⟩
  dsimp only at hadj hjy
  rcases hadj with ⟨_, hjy_eq⟩
  have hdy_eq : dy = k - 2 := by omega
  subst hdy_eq
  have hkd_pow : 2 ^ (k - d - 1) = 2 * 2 ^ (k - d - 2) := by
    have h1 : k - d - 1 = (k - d - 2) + 1 := by omega
    rw [h1, Nat.pow_succ, Nat.mul_comm]
  have hdy_sub : k - 2 - d = k - d - 2 := by omega
  have hin_y : ¬ (2 ^ (k - d - 2) * p.1 ≤ jy ∧
      jy < 2 ^ (k - d - 2) * p.1 + 2 ^ (k - d - 2)) := by
    intro hbound
    apply hy
    rw [mem_range_rawSubtreeEmbed_inl]
    dsimp only
    rw [hdy_sub]
    exact ⟨by omega, hbound.1, hbound.2⟩
  rw [hkd_pow, Nat.mul_assoc] at hjy_eq
  rcases hjy_eq with hleft | hright
  · have hz_ge : 2 ^ (k - d - 1) ≤ z := by
      by_contra hlt
      apply hin_y
      rw [hkd_pow] at hlt
      omega
    have hz_eq : z = 2 ^ (k - d - 1) := by
      have hz' : z < 2 ^ (k - d - 1) + 2 := hz
      rw [hkd_pow] at hz_ge hz'
      omega
    have hjy_val : jy = 2 ^ (k - d - 2) * (p.1 + 1) := by
      rw [hz_eq, hkd_pow] at hleft
      rw [Nat.mul_succ]; omega
    have hp_lt : p.1 + 1 < 2 ^ d := by
      have hk2 : d + (k - d - 2) = k - 2 := by omega
      have hpow2 : 2 ^ (k - 2) = 2 ^ (k - d - 2) * 2 ^ d := by
        rw [← hk2, Nat.pow_add, Nat.mul_comm (2 ^ d)]
      have hjy_lt : jy < 2 ^ (k - d - 2) * 2 ^ d := hpow2 ▸ hjy
      rw [hjy_val] at hjy_lt
      exact (Nat.mul_lt_mul_left (Nat.two_pow_pos _)).mp hjy_lt
    refine Or.inr ⟨?_, hp_lt, ?_⟩
    · rw [rawT1_def]; exact congrArg Sum.inr (Fin.ext hz_eq)
    · exact congrArg Sum.inl (Sigma.ext rfl (heq_of_eq (Fin.ext hjy_val)))
  · have hz1 : z = 1 := by
      by_contra hne
      have hz' : z < 2 * 2 ^ (k - d - 2) + 2 := hkd_pow ▸ hz
      apply hin_y
      omega
    have hjy_val : jy + 1 = 2 ^ (k - d - 2) * p.1 := by
      rw [hz1] at hright; omega
    have hp_pos : 0 < p.1 := by
      by_contra hp0
      have hp0' : p.1 = 0 := by omega
      rw [hp0', Nat.mul_zero] at hjy_val
      omega
    refine Or.inl ⟨?_, hp_pos, ?_⟩
    · rw [rawS2_def]; exact congrArg Sum.inr (Fin.ext hz1)
    · exact congrArg Sum.inl (Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega))))

private lemma rawSubtreeEmbed_adj_outside_inr_inr {k d : ℕ} (hd2 : d ≤ k - 2)
    (p : Fin (2 ^ d)) {z : Fin (2 ^ (k - d - 1) + 2)} {zy : Fin (2 ^ (k - 1) + 2)}
    (hy : (Sum.inr zy : RawCounterVertex k) ∉ Set.range (rawSubtreeEmbed k d hd2 p))
    (hadj : (rawCounterGraph k).Adj (rawSubtreeEmbed k d hd2 p (.inr z)) (.inr zy)) :
    (Sum.inr z = rawS1 (k - d) ∧ 0 < p.1 ∧
        (Sum.inr zy : RawCounterVertex k) = Sum.inr ⟨2 ^ (k - d - 1) * p.1 - 1, by
          have hp := p.isLt
          have hmul : 2 ^ (k - d - 1) * p.1 < 2 ^ (k - 1) := by
            have hk1 : d + (k - d - 1) = k - 1 := by omega
            rw [← hk1, Nat.pow_add, Nat.mul_comm (2 ^ d)]
            exact Nat.mul_lt_mul_of_pos_left hp (Nat.two_pow_pos _)
          omega⟩) ∨
      (Sum.inr z = rawT2 (k - d) ∧ ∃ hp : p.1 + 1 < 2 ^ d,
        (Sum.inr zy : RawCounterVertex k) = Sum.inr ⟨2 ^ (k - d - 1) * (p.1 + 1) + 2, by
          have hk1 : d + (k - d - 1) = k - 1 := by omega
          have hmul : 2 ^ (k - d - 1) * (p.1 + 1) < 2 ^ (k - 1) := by
            rw [← hk1, Nat.pow_add, Nat.mul_comm (2 ^ d)]
            exact Nat.mul_lt_mul_of_pos_left hp (Nat.two_pow_pos _)
          omega⟩) := by
  rw [rawSubtreeEmbed_apply, rawCounterGraph_adj_inr_inr] at hadj
  rcases z with ⟨z, hz⟩
  rcases zy with ⟨zy, hzy⟩
  dsimp only at hadj
  have hnot : ¬ (2 ^ (k - d - 1) * p.1 ≤ zy ∧
      zy ≤ 2 ^ (k - d - 1) * p.1 + 2 ^ (k - d - 1) + 1) := fun h ↦
    hy ((mem_range_rawSubtreeEmbed_inr hd2 p).mpr h)
  rcases hadj with hinc | hdec
  · have hz_eq : z = 2 ^ (k - d - 1) + 1 := by have hz' := hz; omega
    have hzy_val : zy = 2 ^ (k - d - 1) * (p.1 + 1) + 2 := by
      rw [hz_eq] at hinc; rw [Nat.mul_succ]; omega
    have hp_lt : p.1 + 1 < 2 ^ d := by
      have hk1 : d + (k - d - 1) = k - 1 := by omega
      have hpow1 : 2 ^ (k - 1) = 2 ^ (k - d - 1) * 2 ^ d := by
        rw [← hk1, Nat.pow_add, Nat.mul_comm (2 ^ d)]
      have hzy_lt : zy < 2 ^ (k - d - 1) * 2 ^ d + 2 := hpow1 ▸ hzy
      rw [hzy_val] at hzy_lt
      exact (Nat.mul_lt_mul_left (Nat.two_pow_pos (k - d - 1))).mp (by omega)
    refine Or.inr ⟨?_, hp_lt, ?_⟩
    · rw [rawT2_def]; exact congrArg Sum.inr (Fin.ext hz_eq)
    · exact congrArg Sum.inr (Fin.ext (by dsimp only; exact hzy_val))
  · have hz_eq : z = 0 := by omega
    have hp_pos : 0 < p.1 := by
      by_contra hp0
      have hp0' : p.1 = 0 := by omega
      rw [hz_eq, hp0', Nat.mul_zero] at hdec
      omega
    refine Or.inl ⟨?_, hp_pos, ?_⟩
    · rw [rawS1_def]; exact congrArg Sum.inr (Fin.ext hz_eq)
    · exact congrArg Sum.inr (Fin.ext (by dsimp only; omega))

/-- Exact boundary characterization for edges exiting the embedded copy `G_{k - d}` at `(d, p)`
(`1 ≤ d ≤ k - 2`). Every vertex `x` inside `G_{k - d}` adjacent to a vertex `y` outside
`G_{k - d}` must be one of `{rawRoot, rawS1, rawS2, rawT1, rawT2}`, with the exact unique
outside neighbor described for each case. -/
theorem rawSubtreeEmbed_adj_outside {k d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ k - 2)
    (p : Fin (2 ^ d)) {x : RawCounterVertex (k - d)} {y : RawCounterVertex k}
    (hy : y ∉ Set.range (rawSubtreeEmbed k d hd2 p))
    (hadj : (rawCounterGraph k).Adj (rawSubtreeEmbed k d hd2 p x) y) :
    (x = rawRoot (k - d) (by omega) ∧
        y = Sum.inl ⟨⟨d - 1, by omega⟩, ⟨p.1 / 2, by
          have hp := p.isLt
          have hpow : 2 ^ d = 2 * 2 ^ (d - 1) := by
            have hd' : d = (d - 1) + 1 := by omega
            conv_lhs => rw [hd', Nat.pow_succ, Nat.mul_comm]
          dsimp only; omega⟩⟩) ∨
      (x = rawS1 (k - d) ∧ 0 < p.1 ∧
        y = Sum.inr ⟨2 ^ (k - d - 1) * p.1 - 1, by
          have hp := p.isLt
          have hmul : 2 ^ (k - d - 1) * p.1 < 2 ^ (k - 1) := by
            have hk1 : d + (k - d - 1) = k - 1 := by omega
            rw [← hk1, Nat.pow_add, Nat.mul_comm (2 ^ d)]
            exact Nat.mul_lt_mul_of_pos_left hp (Nat.two_pow_pos _)
          omega⟩) ∨
      (x = rawS2 (k - d) ∧ 0 < p.1 ∧
        y = Sum.inl ⟨⟨k - 2, by omega⟩, ⟨2 ^ (k - d - 2) * p.1 - 1, by
          dsimp only
          have hk2 : d + (k - d - 2) = k - 2 := by omega
          rw [← hk2, Nat.pow_add, Nat.mul_comm (2 ^ d)]
          have hm : 2 ^ (k - d - 2) * p.1 < 2 ^ (k - d - 2) * 2 ^ d :=
            Nat.mul_lt_mul_of_pos_left p.isLt (Nat.two_pow_pos _)
          omega⟩⟩) ∨
      (x = rawT1 (k - d) ∧ ∃ hp : p.1 + 1 < 2 ^ d,
        y = Sum.inl ⟨⟨k - 2, by omega⟩, ⟨2 ^ (k - d - 2) * (p.1 + 1), by
          dsimp only
          have hk2 : d + (k - d - 2) = k - 2 := by omega
          rw [← hk2, Nat.pow_add, Nat.mul_comm (2 ^ d)]
          exact Nat.mul_lt_mul_of_pos_left hp (Nat.two_pow_pos _)⟩⟩) ∨
      (x = rawT2 (k - d) ∧ ∃ hp : p.1 + 1 < 2 ^ d,
        y = Sum.inr ⟨2 ^ (k - d - 1) * (p.1 + 1) + 2, by
          have hk1 : d + (k - d - 1) = k - 1 := by omega
          have hmul : 2 ^ (k - d - 1) * (p.1 + 1) < 2 ^ (k - 1) := by
            rw [← hk1, Nat.pow_add, Nat.mul_comm (2 ^ d)]
            exact Nat.mul_lt_mul_of_pos_left hp (Nat.two_pow_pos _)
          omega⟩) := by
  rcases x with ⟨e, q⟩ | z <;> rcases y with ⟨dy, jy⟩ | ⟨zy, hzy⟩
  · exact Or.inl (rawSubtreeEmbed_adj_outside_inl_inl hd1 hd2 p hy hadj)
  · rw [rawSubtreeEmbed_apply, rawCounterGraph_adj_inl_inr] at hadj
    exfalso; apply hy
    rw [mem_range_rawSubtreeEmbed_inr]
    rcases e with ⟨e, he⟩
    rcases q with ⟨q, hq⟩
    have hk1 : k - d - 1 = e + 1 := by dsimp only at hadj; omega
    have he_pow : 2 ^ (k - d - 1) = 2 * 2 ^ e := by rw [hk1, Nat.pow_succ, Nat.mul_comm]
    rw [he_pow, Nat.mul_assoc]
    have hq' : q < 2 ^ e := hq
    dsimp only at hadj ⊢
    omega
  · rcases rawSubtreeEmbed_adj_outside_inr_inl hd1 hd2 p hy hadj with h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · rcases rawSubtreeEmbed_adj_outside_inr_inr hd2 p hy hadj with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

/-- Concrete witness of `rawSubtreeEmbed_adj_outside` at `k = 3, d = 1`: `rawRoot 2` inside the
left subtree is adjacent to `rawRoot 3` outside it. -/
theorem rawSubtreeEmbed_witness_three :
    rawRoot 3 (by decide) ∉ Set.range (rawSubtreeEmbed 3 1 (by decide) 0) ∧
      (rawCounterGraph 3).Adj
        (rawSubtreeEmbed 3 1 (by decide) 0 (rawRoot 2 (by decide)))
        (rawRoot 3 (by decide)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx⟩
    rcases x with ⟨⟨e, he⟩, q⟩ | z
    · rw [rawSubtreeEmbed_apply, rawRoot_def] at hx
      have := Fin.mk.inj (Sigma.ext_iff.mp (Sum.inl.inj hx)).1
      dsimp only at this; omega
    · rw [rawSubtreeEmbed_apply, rawRoot_def] at hx; cases hx
  · rw [rawSubtreeEmbed_left_root (by decide)]
    exact (rawCounterGraph_adj_root_a1 (by decide)).symm

end BoundaryCut

end Papers.arxiv_2401_06685
