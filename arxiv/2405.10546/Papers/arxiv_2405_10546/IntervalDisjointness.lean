module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: MIT Hardness Group, Erik D. Demaine, Lilly
   Hall, Hayashi Layers, Ricardo Ruiz, Naveen Venkat, "You Can't Solve These Super Mario Bros.
   Levels: Undecidable Mario Games", arXiv:2405.10546, https://arxiv.org/abs/2405.10546, DOI:
   https://doi.org/10.1016/j.tcs.2025.115549. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_10546.IntervalReduction

/-!
# Vertex Disjointness & Index Helpers for `Inc[a,b]-DecNZ[c,d]-PZ`

This helper module records injectivity and disjointness lemmas for the vertex IDs and block
indices produced by `compileDecNZPZToInterval`, used in the soundness proof for Theorem 2.5.
-/

public section

namespace Papers.arxiv_2405_10546

section IntervalDisjointness

theorem ivStepIn_eq_iff {a b c d st k pos₁ pos₂ : ℕ}
    (h : ivStepIn a b c d st k pos₁ = ivStepIn a b c d st k pos₂) : pos₁ = pos₂ := by
  simp only [ivStepIn_eq, ivOddId_eq] at h
  split_ifs at h <;> omega

theorem ivStepIn_lt_st {a b c d pos : ℕ}
    (hp : pos < a * c * d + b * c * d + (a * b * d + a * b * c)) :
    (if pos = 0 then 10
     else if pos = a * c * d + b * c * d then 11
     else 20 + 12 * (pos - 1) + 4) <
      20 + 12 * (a * c * d + b * c * d + (a * b * d + a * b * c)) := by
  split_ifs <;> omega

theorem ivOddId_ivStepIn_inj {a b c d : ℕ} {k₁ k₂ pos₁ pos₂ : ℕ}
    (hp₁ : pos₁ < a * c * d + b * c * d + (a * b * d + a * b * c))
    (hp₂ : pos₂ < a * c * d + b * c * d + (a * b * d + a * b * c))
    (h : ivStepIn a b c d (20 + 12 * (a * c * d + b * c * d + (a * b * d + a * b * c)))
      k₁ pos₁ =
      ivStepIn a b c d (20 + 12 * (a * c * d + b * c * d + (a * b * d + a * b * c)))
      k₂ pos₂) :
    k₁ = k₂ ∧ pos₁ = pos₂ := by
  let M := a * c * d + b * c * d + (a * b * d + a * b * c)
  let st := 20 + 12 * M
  have hk : k₁ = k₂ := by
    have h1 : ivStepIn a b c d st k₁ pos₁ =
        ivOddId st k₁ (if pos₁ = 0 then 10 else if pos₁ = a * c * d + b * c * d then 11
          else 20 + 12 * (pos₁ - 1) + 4) := by
      rw [ivStepIn_eq]; dsimp only; split_ifs <;> rfl
    have h2 : ivStepIn a b c d st k₂ pos₂ =
        ivOddId st k₂ (if pos₂ = 0 then 10 else if pos₂ = a * c * d + b * c * d then 11
          else 20 + 12 * (pos₂ - 1) + 4) := by
      rw [ivStepIn_eq]; dsimp only; split_ifs <;> rfl
    rw [h1, h2] at h
    exact (ivOddId_inj (ivStepIn_lt_st hp₁) (ivStepIn_lt_st hp₂) h).1
  subst hk
  exact ⟨rfl, ivStepIn_eq_iff h⟩

theorem ivStepIn_ne_core {a b c d st k₁ k₂ pos idx : ℕ}
    (hp : pos < a * c * d + b * c * d + (a * b * d + a * b * c))
    (hidx1 : idx ≠ 10) (hidx2 : idx ≠ 11) (hidx_lt : idx < 20)
    (hst : st = 20 + 12 * (a * c * d + b * c * d + (a * b * d + a * b * c))) :
    ivStepIn a b c d st k₁ pos ≠ ivOddId st k₂ idx := by
  subst hst
  intro h
  have h1 : ivStepIn a b c d (20 + 12 * (a * c * d + b * c * d + (a * b * d + a * b * c)))
      k₁ pos =
      ivOddId (20 + 12 * (a * c * d + b * c * d + (a * b * d + a * b * c))) k₁
        (if pos = 0 then 10 else if pos = a * c * d + b * c * d then 11
          else 20 + 12 * (pos - 1) + 4) := by
    rw [ivStepIn_eq]; dsimp only; split_ifs <;> rfl
  rw [h1] at h
  have hinj := (ivOddId_inj (ivStepIn_lt_st hp) (by omega) h).2
  split_ifs at hinj <;> omega

theorem ivStepIn_ne_stepOff {a b c d st k₁ k₂ pos₁ pos₂ off : ℕ}
    (hp₁ : pos₁ < a * c * d + b * c * d + (a * b * d + a * b * c))
    (hp₂ : pos₂ < a * c * d + b * c * d + (a * b * d + a * b * c))
    (hoff : off < 12) (hne4 : off ≠ 4)
    (hst : st = 20 + 12 * (a * c * d + b * c * d + (a * b * d + a * b * c))) :
    ivStepIn a b c d st k₁ pos₁ ≠ ivOddId st k₂ (20 + 12 * pos₂ + off) := by
  subst hst
  intro h
  have h1 : ivStepIn a b c d (20 + 12 * (a * c * d + b * c * d + (a * b * d + a * b * c)))
      k₁ pos₁ =
      ivOddId (20 + 12 * (a * c * d + b * c * d + (a * b * d + a * b * c))) k₁
        (if pos₁ = 0 then 10 else if pos₁ = a * c * d + b * c * d then 11
          else 20 + 12 * (pos₁ - 1) + 4) := by
    rw [ivStepIn_eq]; dsimp only; split_ifs <;> rfl
  rw [h1] at h
  have hinj := (ivOddId_inj (ivStepIn_lt_st hp₁) (by omega) h).2
  split_ifs at hinj <;> omega

theorem ivStepIn_ne_two_mul {a b c d st k pos w : ℕ} :
    ivStepIn a b c d st k pos ≠ 2 * w := by
  rw [ivStepIn_eq]; dsimp only; split_ifs <;> exact ivOddId_ne_two_mul _ _ _ _

theorem ivStepShared_one_lt {a b c d st k pos : ℕ} :
    (ivStepShared a b c d st k pos).1 = ivOddId st k 0 ∨
    (ivStepShared a b c d st k pos).1 = ivOddId st k 6 ∨
    (ivStepShared a b c d st k pos).1 = ivOddId st k 2 ∨
    (ivStepShared a b c d st k pos).1 = ivOddId st k 8 := by
  rw [ivStepShared_eq]; dsimp only; split_ifs <;> simp

theorem ivStepShared_two_lt {a b c d st k pos : ℕ} :
    (ivStepShared a b c d st k pos).2 = ivOddId st k 1 ∨
    (ivStepShared a b c d st k pos).2 = ivOddId st k 7 ∨
    (ivStepShared a b c d st k pos).2 = ivOddId st k 3 ∨
    (ivStepShared a b c d st k pos).2 = ivOddId st k 9 := by
  rw [ivStepShared_eq]; dsimp only; split_ifs <;> simp

theorem ivStepShared_ne_core {a b c d st k₁ k₂ pos idx : ℕ}
    (hm : 10 ≤ idx ∧ idx < 20)
    (hst : st = 20 + 12 * (a * c * d + b * c * d + (a * b * d + a * b * c))) :
    (ivStepShared a b c d st k₁ pos).1 ≠ ivOddId st k₂ idx ∧
    (ivStepShared a b c d st k₁ pos).2 ≠ ivOddId st k₂ idx := by
  subst hst
  constructor <;> intro h
  · rcases ivStepShared_one_lt (a := a) (b := b) (c := c) (d := d) (st := 20 + 12 *
        (a * c * d + b * c * d + (a * b * d + a * b * c))) (k := k₁) (pos := pos) with
      h0 | h0 | h0 | h0 <;>
    · rw [h0] at h; have := (ivOddId_inj (by omega) (by omega) h).2; omega
  · rcases ivStepShared_two_lt (a := a) (b := b) (c := c) (d := d) (st := 20 + 12 *
        (a * c * d + b * c * d + (a * b * d + a * b * c))) (k := k₁) (pos := pos) with
      h0 | h0 | h0 | h0 <;>
    · rw [h0] at h; have := (ivOddId_inj (by omega) (by omega) h).2; omega

theorem ivStepShared_ne_stepOff {a b c d st k₁ k₂ pos₁ pos₂ off : ℕ}
    (hp₂ : pos₂ < a * c * d + b * c * d + (a * b * d + a * b * c)) (hoff : off < 12)
    (hst : st = 20 + 12 * (a * c * d + b * c * d + (a * b * d + a * b * c))) :
    (ivStepShared a b c d st k₁ pos₁).1 ≠ ivOddId st k₂ (20 + 12 * pos₂ + off) ∧
    (ivStepShared a b c d st k₁ pos₁).2 ≠ ivOddId st k₂ (20 + 12 * pos₂ + off) := by
  subst hst
  constructor <;> intro h
  · rcases ivStepShared_one_lt (a := a) (b := b) (c := c) (d := d) (st := 20 + 12 *
        (a * c * d + b * c * d + (a * b * d + a * b * c))) (k := k₁) (pos := pos₁) with
      h0 | h0 | h0 | h0 <;>
    · rw [h0] at h; have := (ivOddId_inj (by omega) (by omega) h).2; omega
  · rcases ivStepShared_two_lt (a := a) (b := b) (c := c) (d := d) (st := 20 + 12 *
        (a * c * d + b * c * d + (a * b * d + a * b * c))) (k := k₁) (pos := pos₁) with
      h0 | h0 | h0 | h0 <;>
    · rw [h0] at h; have := (ivOddId_inj (by omega) (by omega) h).2; omega

theorem ivStepShared_one_ne_two {a b c d st k₁ k₂ pos₁ pos₂ : ℕ}
    (hst : st = 20 + 12 * (a * c * d + b * c * d + (a * b * d + a * b * c))) :
    (ivStepShared a b c d st k₁ pos₁).1 ≠ (ivStepShared a b c d st k₂ pos₂).2 := by
  subst hst
  intro h
  rcases ivStepShared_one_lt (a := a) (b := b) (c := c) (d := d) (st := 20 + 12 *
      (a * c * d + b * c * d + (a * b * d + a * b * c))) (k := k₁) (pos := pos₁) with
    h1 | h1 | h1 | h1 <;>
  rcases ivStepShared_two_lt (a := a) (b := b) (c := c) (d := d) (st := 20 + 12 *
      (a * c * d + b * c * d + (a * b * d + a * b * c))) (k := k₂) (pos := pos₂) with
    h2 | h2 | h2 | h2 <;>
  · rw [h1, h2] at h; have := (ivOddId_inj (by omega) (by omega) h).2; omega

theorem ivStepShared_one_ne_ivStepIn {a b c d st k₁ k₂ pos₁ pos₂ : ℕ}
    (hp₂ : pos₂ < a * c * d + b * c * d + (a * b * d + a * b * c))
    (hst : st = 20 + 12 * (a * c * d + b * c * d + (a * b * d + a * b * c))) :
    (ivStepShared a b c d st k₁ pos₁).1 ≠ ivStepIn a b c d st k₂ pos₂ := by
  intro h
  rcases ivStepShared_one_lt (a := a) (b := b) (c := c) (d := d)
      (st := st) (k := k₁) (pos := pos₁) with h1 | h1 | h1 | h1 <;>
  · rw [h1] at h
    exact absurd h.symm (ivStepIn_ne_core hp₂ (by omega) (by omega) (by omega) hst)

theorem ivStepShared_two_ne_ivStepIn {a b c d st k₁ k₂ pos₁ pos₂ : ℕ}
    (hp₂ : pos₂ < a * c * d + b * c * d + (a * b * d + a * b * c))
    (hst : st = 20 + 12 * (a * c * d + b * c * d + (a * b * d + a * b * c))) :
    (ivStepShared a b c d st k₁ pos₁).2 ≠ ivStepIn a b c d st k₂ pos₂ := by
  intro h
  rcases ivStepShared_two_lt (a := a) (b := b) (c := c) (d := d)
      (st := st) (k := k₁) (pos := pos₁) with h1 | h1 | h1 | h1 <;>
  · rw [h1] at h
    exact absurd h.symm (ivStepIn_ne_core hp₂ (by omega) (by omega) (by omega) hst)

theorem ivStepEdge_ne_two_mul {a b c d : ℕ} {k pos u v w : ℕ}
    (hm : (u, v) ∈ mkIvStepEdges a b c d
      (20 + 12 * (a * c * d + b * c * d + (a * b * d + a * b * c))) k pos) :
    u ≠ 2 * w ∧ v ≠ 2 * w := by
  rw [mkIvStepEdges_eq] at hm; dsimp only at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨ivOddId_ne_two_mul _ _ _ _, ivStepIn_ne_two_mul⟩
  · exact ⟨ivOddId_ne_two_mul _ _ _ _, ivOddId_ne_two_mul _ _ _ _⟩
  · exact ⟨by rw [ivStepShared_eq]; dsimp only; split_ifs <;> exact ivOddId_ne_two_mul _ _ _ _,
      ivOddId_ne_two_mul _ _ _ _⟩
  · exact ⟨ivOddId_ne_two_mul _ _ _ _, ivOddId_ne_two_mul _ _ _ _⟩
  · exact ⟨ivOddId_ne_two_mul _ _ _ _, ivOddId_ne_two_mul _ _ _ _⟩

theorem ivStepShared_one_not_in_edges {a b c d : ℕ} {k₁ k₂ pos₁ pos₂ u v : ℕ}
    (hp₂ : pos₂ < a * c * d + b * c * d + (a * b * d + a * b * c))
    (hm : (u, v) ∈ mkIvStepEdges a b c d
      (20 + 12 * (a * c * d + b * c * d + (a * b * d + a * b * c))) k₂ pos₂) :
    (ivStepShared a b c d
      (20 + 12 * (a * c * d + b * c * d + (a * b * d + a * b * c))) k₁ pos₁).1 ≠ u ∧
    (ivStepShared a b c d
      (20 + 12 * (a * c * d + b * c * d + (a * b * d + a * b * c))) k₁ pos₁).1 ≠ v := by
  rw [mkIvStepEdges_eq] at hm; dsimp only at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨(ivStepShared_ne_stepOff (off := 0) hp₂ (by omega) rfl).1,
      ivStepShared_one_ne_ivStepIn hp₂ rfl⟩
  · exact ⟨(ivStepShared_ne_stepOff (off := 0) hp₂ (by omega) rfl).1,
      (ivStepShared_ne_stepOff (off := 5) hp₂ (by omega) rfl).1⟩
  · exact ⟨ivStepShared_one_ne_two rfl,
      (ivStepShared_ne_stepOff (off := 1) hp₂ (by omega) rfl).1⟩
  · exact ⟨(ivStepShared_ne_stepOff (off := 2) hp₂ (by omega) rfl).1,
      (ivStepShared_ne_stepOff (off := 8) hp₂ (by omega) rfl).1⟩
  · exact ⟨(ivStepShared_ne_stepOff (off := 2) hp₂ (by omega) rfl).1,
      (ivStepShared_ne_stepOff (off := 3) hp₂ (by omega) rfl).1⟩

theorem iv_not_in_stepEdges_of_k4 {a b c d : ℕ} {k₁ k₂ pos₂ u v : ℕ}
    (hp₂ : pos₂ < a * c * d + b * c * d + (a * b * d + a * b * c))
    (hm : (u, v) ∈ mkIvStepEdges a b c d
      (20 + 12 * (a * c * d + b * c * d + (a * b * d + a * b * c))) k₂ pos₂) :
    ivOddId (20 + 12 * (a * c * d + b * c * d + (a * b * d + a * b * c))) k₁ 4 ≠ u ∧
    ivOddId (20 + 12 * (a * c * d + b * c * d + (a * b * d + a * b * c))) k₁ 4 ≠ v := by
  let M := a * c * d + b * c * d + (a * b * d + a * b * c)
  let st := 20 + 12 * M
  have hne_sIn : ∀ p2 < M, ivOddId st k₁ 4 ≠ ivStepIn a b c d st k₂ p2 :=
    fun _ hp2 h => absurd h.symm (ivStepIn_ne_core hp2 (by omega) (by omega) (by omega) rfl)
  have hne_off : ∀ off < 12, ivOddId st k₁ 4 ≠ ivOddId st k₂ (20 + 12 * pos₂ + off) := by
    intro off hoff h
    have := (ivOddId_inj (by omega) (by omega) h).2; omega
  have hne_sh2 : ivOddId st k₁ 4 ≠ (ivStepShared a b c d st k₂ pos₂).2 := by
    intro h
    rcases ivStepShared_two_lt (a := a) (b := b) (c := c) (d := d)
        (st := st) (k := k₂) (pos := pos₂) with h2 | h2 | h2 | h2 <;>
    · rw [h2] at h; have := (ivOddId_inj (by omega) (by omega) h).2; omega
  rw [mkIvStepEdges_eq] at hm; dsimp only at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hne_off 0 (by omega), hne_sIn pos₂ hp₂⟩
  · exact ⟨hne_off 0 (by omega), hne_off 5 (by omega)⟩
  · exact ⟨hne_sh2, hne_off 1 (by omega)⟩
  · exact ⟨hne_off 2 (by omega), hne_off 8 (by omega)⟩
  · exact ⟨hne_off 2 (by omega), hne_off 3 (by omega)⟩

theorem blk_add_ne {blk j off₁ k off₂ : ℕ}
    (ho₁ : off₁ < blk) (ho₂ : off₂ < blk) (hne : j ≠ k ∨ off₁ ≠ off₂) :
    blk * j + off₁ ≠ blk * k + off₂ := by
  intro h
  rcases hne with hjk | ho
  · have h1 : (blk * j + off₁) / blk = j := by
      rw [Nat.mul_add_div (by omega : 0 < blk), Nat.div_eq_of_lt ho₁, Nat.add_zero]
    have h2 : (blk * k + off₂) / blk = k := by
      rw [Nat.mul_add_div (by omega : 0 < blk), Nat.div_eq_of_lt ho₂, Nat.add_zero]
    exact hjk (by rw [← h1, h, h2])
  · rcases eq_or_ne j k with rfl | hjk
    · omega
    · have h1 : (blk * j + off₁) / blk = j := by
        rw [Nat.mul_add_div (by omega : 0 < blk), Nat.div_eq_of_lt ho₁, Nat.add_zero]
      have h2 : (blk * k + off₂) / blk = k := by
        rw [Nat.mul_add_div (by omega : 0 < blk), Nat.div_eq_of_lt ho₂, Nat.add_zero]
      exact hjk (by rw [← h1, h, h2])

end IntervalDisjointness

end Papers.arxiv_2405_10546
