module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Natalia Cardona-Tobón, Anja Sturm, Jan M. Swart, "A min-max random game on a graph that is not a
tree", arXiv:2409.02660v1, https://arxiv.org/abs/2409.02660v1. Original paper copyright (c) 2024 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2409_02660.ToomCycle

/-!
# Depth-Expansion of Toom Cycles

Formalizes the depth-$n \to n + 1$ walk-expansion step in the proof of Theorem `T:Toom` from
Section 2.4 of Cardona-Tobón–Sturm–Swart (`arXiv:2409.02660`, `minmax.tex` L1103–1105):

1. **Alice-turn boundary expansion** (`expandAlice_weakToomCycle`): replacing each boundary
   outcome $v \in \partial G_0$ by `[lift v, next v, lift v]` yields a weak Toom cycle in $G_1$
   whose boundary outcomes are images under `next`.
2. **Bob-turn boundary expansion** (`expandBob_weakToomCycle`): replacing each boundary outcome
   $v \in \partial G_0$ by `[lift v, b₀ v, lift v, b₁ v, lift v]` yields a weak Toom cycle in
   $G_1$ whose boundary outcomes lie among `b₀ v` and `b₁ v`.

## Main declarations

- `Papers.arxiv_2409_02660.expandAlice_weakToomCycle`
- `Papers.arxiv_2409_02660.expandBob_weakToomCycle`

## Source correspondence

- `minmax.tex` §2.4, proof of Theorem `T:Toom` (L1103–1105).

## Formalization Notes

None in this module.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2409_02660

/-! ### Block-Flattening Index Arithmetic -/

section BlockSplit

private def splitIdx {W : Type*} : List (List W) → ℕ → ℕ × ℕ
  | [], j => (0, j)
  | b :: bs, j =>
    if j < b.length then (0, j)
    else let p := splitIdx bs (j - b.length); (p.1 + 1, p.2)

private lemma splitIdx_cons_lt {W : Type*} (b : List W) (bs : List (List W)) {j : ℕ}
    (hb : j < b.length) : splitIdx (b :: bs) j = (0, j) := by
  dsimp only [splitIdx]; split_ifs; rfl

private lemma splitIdx_cons_ge {W : Type*} (b : List W) (bs : List (List W)) {j : ℕ}
    (hb : ¬ j < b.length) :
    splitIdx (b :: bs) j =
      ((splitIdx bs (j - b.length)).1 + 1, (splitIdx bs (j - b.length)).2) := by
  dsimp only [splitIdx]; split_ifs; rfl

private lemma splitIdx_lt {W : Type*} (bs : List (List W)) (j : ℕ)
    (hj : j < bs.flatten.length) :
    ∃ h1 : (splitIdx bs j).1 < bs.length,
      (splitIdx bs j).2 < (bs[(splitIdx bs j).1]'h1).length := by
  induction bs generalizing j with
  | nil => simp at hj
  | cons b bs ih =>
    simp only [List.flatten_cons, List.length_append] at hj
    by_cases hb : j < b.length
    · simp only [splitIdx_cons_lt _ _ hb]
      exact ⟨Nat.zero_lt_succ _, hb⟩
    · simp only [splitIdx_cons_ge _ _ hb]
      obtain ⟨h1, h2⟩ := ih (j - b.length) (by omega)
      exact ⟨Nat.succ_lt_succ h1, h2⟩

private lemma flatten_getElem_eq_of_splitIdx {W : Type*} (bs : List (List W)) {j k r : ℕ}
    (hj : j < bs.flatten.length) (hS : splitIdx bs j = (k, r)) :
    ∃ (hk : k < bs.length) (hr : r < (bs[k]'hk).length),
      bs.flatten[j]'hj = (bs[k]'hk)[r]'hr := by
  induction bs generalizing j k r with
  | nil => simp at hj
  | cons b bs ih =>
    simp only [List.flatten_cons, List.length_append] at hj
    by_cases hb : j < b.length
    · rw [splitIdx_cons_lt _ _ hb] at hS
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hS
      exact ⟨Nat.zero_lt_succ _, hb, List.getElem_append_left hb⟩
    · rw [splitIdx_cons_ge _ _ hb] at hS
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hS
      obtain ⟨hk', hr', hEq⟩ := ih (j := j - b.length) (by omega) rfl
      refine ⟨Nat.succ_lt_succ hk', hr', ?_⟩
      have hApp : (b ++ bs.flatten)[j]'(by simp only [List.length_append]; omega) =
          bs.flatten[j - b.length] :=
        List.getElem_append_right (by omega)
      simpa only [List.flatten_cons, List.getElem_cons_succ] using hApp.trans hEq

private lemma splitIdx_strictMono {W : Type*} (bs : List (List W)) {j₁ j₂ : ℕ}
    (hj : j₁ < j₂) :
    (splitIdx bs j₁).1 < (splitIdx bs j₂).1 ∨
      ((splitIdx bs j₁).1 = (splitIdx bs j₂).1 ∧ (splitIdx bs j₁).2 < (splitIdx bs j₂).2) := by
  induction bs generalizing j₁ j₂ with
  | nil => right; exact ⟨rfl, hj⟩
  | cons b bs ih =>
    dsimp only [splitIdx]
    split_ifs with h1 h2 h2
    · right; exact ⟨rfl, hj⟩
    · left; exact Nat.zero_lt_succ _
    · omega
    · rcases ih (by omega : j₁ - b.length < j₂ - b.length) with hl | ⟨heq, hr⟩
      · left; exact Nat.succ_lt_succ hl
      · right; exact ⟨congrArg Nat.succ heq, hr⟩

private lemma splitIdx_succ_of_lt {W : Type*} (bs : List (List W)) {j k r : ℕ}
    (hj : j < bs.flatten.length) (hS : splitIdx bs j = (k, r))
    (hk : k < bs.length) (hr : r + 1 < (bs[k]'hk).length) :
    splitIdx bs (j + 1) = (k, r + 1) := by
  induction bs generalizing j k r with
  | nil => simp at hj
  | cons b bs ih =>
    simp only [List.flatten_cons, List.length_append] at hj
    by_cases hb : j < b.length
    · rw [splitIdx_cons_lt _ _ hb] at hS
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hS
      simp only [List.getElem_cons_zero] at hr
      rw [splitIdx_cons_lt _ _ hr]
    · rw [splitIdx_cons_ge _ _ hb] at hS
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hS
      simp only [List.getElem_cons_succ] at hr
      have hNotLt : ¬ j + 1 < b.length := by omega
      rw [splitIdx_cons_ge _ _ hNotLt, show j + 1 - b.length = j - b.length + 1 by omega,
        ih (j := j - b.length) (by omega) rfl (Nat.lt_of_succ_lt_succ hk) hr]

private lemma splitIdx_succ_of_eq {W : Type*} (bs : List (List W)) {j k r : ℕ}
    (hj : j < bs.flatten.length) (hPos : ∀ b ∈ bs, 0 < b.length)
    (hS : splitIdx bs j = (k, r)) (hk : k + 1 < bs.length)
    (hr : r + 1 = (bs[k]'(Nat.lt_of_succ_lt hk)).length) :
    splitIdx bs (j + 1) = (k + 1, 0) := by
  induction bs generalizing j k r with
  | nil => simp at hj
  | cons b bs ih =>
    simp only [List.flatten_cons, List.length_append] at hj
    have hbsPos : ∀ x ∈ bs, 0 < x.length := fun x hx ↦ hPos x (List.mem_cons_of_mem b hx)
    by_cases hb : j < b.length
    · rw [splitIdx_cons_lt _ _ hb] at hS
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hS
      simp only [List.getElem_cons_zero] at hr
      have hNotLt : ¬ j + 1 < b.length := by omega
      rw [splitIdx_cons_ge _ _ hNotLt, show j + 1 - b.length = 0 by omega]
      rcases bs with _ | ⟨b', bs'⟩
      · simp at hk
      · have hb'Pos := hbsPos b' List.mem_cons_self
        rw [splitIdx_cons_lt _ _ hb'Pos]
    · rw [splitIdx_cons_ge _ _ hb] at hS
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hS
      simp only [List.getElem_cons_succ] at hr
      have hNotLt : ¬ j + 1 < b.length := by omega
      rw [splitIdx_cons_ge _ _ hNotLt, show j + 1 - b.length = j - b.length + 1 by omega,
        ih (j := j - b.length) (by omega) hbsPos rfl (Nat.lt_of_succ_lt_succ hk) hr]

private lemma splitIdx_zero {W : Type*} (bs : List (List W)) (h0 : 0 < bs.flatten.length)
    (hPos : ∀ b ∈ bs, 0 < b.length) :
    splitIdx bs 0 = (0, 0) := by
  rcases bs with _ | ⟨b, bs⟩
  · simp at h0
  · exact splitIdx_cons_lt b bs (hPos b List.mem_cons_self)

private lemma splitIdx_last {W : Type*} (bs : List (List W)) (h0 : 0 < bs.flatten.length)
    (hPos : ∀ b ∈ bs, 0 < b.length) :
    splitIdx bs (bs.flatten.length - 1) =
      (bs.length - 1, (bs[bs.length - 1]'(by
        rcases bs with _ | ⟨_, _⟩
        · simp at h0
        · simp)).length - 1) := by
  induction bs with
  | nil => simp at h0
  | cons b bs ih =>
    rcases bs with _ | ⟨b', bs'⟩
    · have hbPos := hPos b List.mem_cons_self
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.length_cons,
        List.length_nil, Nat.add_sub_cancel, List.getElem_cons_zero]
      exact splitIdx_cons_lt b [] (by omega)
    · have hb'Pos : 0 < (b' :: bs').flatten.length := by
        simp only [List.flatten_cons, List.length_append]
        have := hPos b' (List.mem_cons_of_mem b List.mem_cons_self)
        omega
      have hTail := ih hb'Pos (fun x hx ↦ hPos x (List.mem_cons_of_mem b hx))
      have hb'Len : 0 < b'.length + bs'.flatten.length := by
        simpa only [List.flatten_cons, List.length_append] using hb'Pos
      have hNotLt : ¬ (b :: b' :: bs').flatten.length - 1 < b.length := by
        simp only [List.flatten_cons, List.length_append]; omega
      have hSub : (b :: b' :: bs').flatten.length - 1 - b.length =
          (b' :: bs').flatten.length - 1 := by
        simp only [List.flatten_cons, List.length_append]; omega
      rw [splitIdx_cons_ge b (b' :: bs') hNotLt, hSub, hTail]
      rfl

end BlockSplit

/-! ### Shared Block-Expansion Infrastructure -/

section SharedBlock

private lemma block_getElem_eq {V₀ V₁ : Type*} (ψ : List V₀) (block : V₀ → List V₁)
    {j k r : ℕ} (hj : j < (ψ.map block).flatten.length)
    (hS : splitIdx (ψ.map block) j = (k, r)) (hk : k < ψ.length)
    (hr : r < (block (ψ[k]'hk)).length) :
    (ψ.map block).flatten[j]'hj = (block (ψ[k]'hk))[r]'hr := by
  obtain ⟨hk', hr', hEq⟩ := flatten_getElem_eq_of_splitIdx (ψ.map block) hj hS
  have hMap : (ψ.map block)[k]'hk' = block (ψ[k]'hk) := List.getElem_map ..
  rw [hEq]; simp only [hMap]

private lemma block_flatten_pos {V₀ V₁ : Type*} (ψ : List V₀) (hLen : 0 < ψ.length)
    (block : V₀ → List V₁) (hPos : ∀ v, 0 < (block v).length) :
    0 < (ψ.map block).flatten.length := by
  rcases ψ with _ | ⟨v₀, vs⟩
  · simp at hLen
  · simp only [List.map_cons, List.flatten_cons, List.length_append]
    have := hPos v₀; omega

private lemma block_len_ge_three {V₀ V₁ : Type*} (ψ : List V₀) (hLen : 3 ≤ ψ.length)
    (block : V₀ → List V₁) (hPos : ∀ v, 0 < (block v).length)
    (hFirstLen : (block (ψ[0]'(by omega))).length = 1) :
    3 ≤ (ψ.map block).flatten.length := by
  have hBsPos : ∀ b ∈ ψ.map block, 0 < b.length := fun b hb ↦ by
    rcases List.mem_map.mp hb with ⟨v, _, rfl⟩; exact hPos v
  have hFlattenPos : 0 < (ψ.map block).flatten.length := block_flatten_pos ψ (by omega) block hPos
  have hS0 := splitIdx_zero (ψ.map block) hFlattenPos hBsPos
  have hSL := splitIdx_last (ψ.map block) hFlattenPos hBsPos
  have hBsLen : (ψ.map block).length = ψ.length := List.length_map _
  have hBs0 : ((ψ.map block)[0]'(by omega)).length = 1 := by
    rw [List.getElem_map]; exact hFirstLen
  have hLt0L : 0 < (ψ.map block).flatten.length - 1 := by
    by_contra hLe
    have h0L : (ψ.map block).flatten.length - 1 = 0 := by omega
    rw [h0L, hS0] at hSL
    have : (ψ.map block).length - 1 = 0 := congrArg Prod.fst hSL.symm
    omega
  by_contra hLt3
  have hEq2 : (ψ.map block).flatten.length = 2 := by omega
  have hS1 : splitIdx (ψ.map block) 1 = ((ψ.map block).length - 1,
      ((ψ.map block)[(ψ.map block).length - 1]'(by omega)).length - 1) := by
    have := hSL; rw [hEq2] at this; exact this
  have hSucc0 : splitIdx (ψ.map block) 1 = (1, 0) :=
    splitIdx_succ_of_eq (ψ.map block) hFlattenPos hBsPos hS0 (by omega) (by rw [hBs0])
  rw [hSucc0] at hS1
  have : 1 = (ψ.map block).length - 1 := congrArg Prod.fst hS1
  omega

private lemma block_head_eq {V₀ V₁ : Type*} {G₀ : GameGraph V₀} {bc₀ : V₀ → ℕ × ℕ}
    {G₁ : GameGraph V₁} (lift : V₀ → V₁) (hRoot : lift G₀.root = G₁.root)
    {ψ : List V₀} (hψ : IsWeakToomCycle G₀ bc₀ ψ)
    (block : V₀ → List V₁) (hPos : ∀ v, 0 < (block v).length)
    (hFirst : ∀ (v : V₀) (h : 0 < (block v).length), (block v)[0] = lift v)
    (h0 : 0 < (ψ.map block).flatten.length) :
    (ψ.map block).flatten[0] = G₁.root := by
  have hLen₀ := hψ.len_ge
  have hBsPos : ∀ b ∈ ψ.map block, 0 < b.length := fun b hb ↦ by
    rcases List.mem_map.mp hb with ⟨v, _, rfl⟩; exact hPos v
  have hS0 := splitIdx_zero (ψ.map block) h0 hBsPos
  rw [block_getElem_eq ψ block h0 hS0 (by omega) (hPos _), hFirst _ (hPos _),
    hψ.head_eq (by omega), hRoot]

private lemma block_last_eq {V₀ V₁ : Type*} {G₀ : GameGraph V₀} {bc₀ : V₀ → ℕ × ℕ}
    {G₁ : GameGraph V₁} (lift : V₀ → V₁) (hRoot : lift G₀.root = G₁.root)
    {ψ : List V₀} (hψ : IsWeakToomCycle G₀ bc₀ ψ)
    (block : V₀ → List V₁) (hPos : ∀ v, 0 < (block v).length)
    (hLast : ∀ (v : V₀) (h : (block v).length - 1 < (block v).length),
      (block v)[(block v).length - 1] = lift v)
    (hL : (ψ.map block).flatten.length - 1 < (ψ.map block).flatten.length) :
    (ψ.map block).flatten[(ψ.map block).flatten.length - 1] = G₁.root := by
  have hLen₀ := hψ.len_ge
  have hFlattenPos : 0 < (ψ.map block).flatten.length := by omega
  have hBsLen : (ψ.map block).length = ψ.length := List.length_map _
  have hBsPos : ∀ b ∈ ψ.map block, 0 < b.length := fun b hb ↦ by
    rcases List.mem_map.mp hb with ⟨v, _, rfl⟩; exact hPos v
  have hSL := splitIdx_last (ψ.map block) hFlattenPos hBsPos
  have hkLast : (ψ.map block).length - 1 < ψ.length := by omega
  have hMap : (ψ.map block)[(ψ.map block).length - 1]'(by omega) =
      block (ψ[(ψ.map block).length - 1]'hkLast) := List.getElem_map ..
  have hSL' : splitIdx (ψ.map block) ((ψ.map block).flatten.length - 1) =
      ((ψ.map block).length - 1, (block (ψ[(ψ.map block).length - 1]'hkLast)).length - 1) := by
    rw [hSL]; simp only [hMap]
  have hrLt : (block (ψ[(ψ.map block).length - 1]'hkLast)).length - 1 <
      (block (ψ[(ψ.map block).length - 1]'hkLast)).length := by
    have := hPos (ψ[(ψ.map block).length - 1]'hkLast); omega
  rw [block_getElem_eq ψ block hL hSL' hkLast hrLt, hLast _ hrLt]
  have hEqV : ψ[(ψ.map block).length - 1]'hkLast = ψ[ψ.length - 1]'(by omega) := by
    congr 1; omega
  rw [hEqV, hψ.last_eq (by omega), hRoot]

private lemma splitIdx_fst_add_one_lt {W : Type*} (bs : List (List W))
    (hPos : ∀ b ∈ bs, 0 < b.length) {j : ℕ} (hj : j + 1 < bs.flatten.length)
    (hr : (splitIdx bs j).2 + 1 = (bs[(splitIdx bs j).1]'(splitIdx_lt bs j (by omega)).1).length) :
    (splitIdx bs j).1 + 1 < bs.length := by
  have hFlattenPos : 0 < bs.flatten.length := by omega
  have hLt := splitIdx_lt bs j (by omega)
  have hFstLt : (splitIdx bs j).1 < bs.length := hLt.1
  by_contra hGe
  have hLastIdx : (splitIdx bs j).1 = bs.length - 1 := by omega
  have hLastBs := splitIdx_last bs hFlattenPos hPos
  have hJ : j < bs.flatten.length - 1 := by omega
  rcases splitIdx_strictMono bs hJ with hl | ⟨_, hrl⟩
  · rw [hLastBs] at hl; dsimp only at hl; omega
  · rw [hLastBs] at hrl; dsimp only at hrl
    have hBsLastLt : bs.length - 1 < bs.length := by omega
    have hLenEq : (bs[(splitIdx bs j).1]'hFstLt).length = (bs[bs.length - 1]'hBsLastLt).length :=
      by simp only [hLastIdx]
    omega

private lemma block_inter_getElem {V₀ V₁ : Type*} {G₀ : GameGraph V₀} {bc₀ : V₀ → ℕ × ℕ}
    {G₁ : GameGraph V₁} {bc₁ : V₁ → ℕ × ℕ}
    (lift : V₀ → V₁)
    (hAdj : ∀ u w : V₀, G₁.graph.Adj (lift u) (lift w) ↔ G₀.graph.Adj u w)
    (hTurn : ∀ u : V₀, G₁.turn (lift u) = G₀.turn u)
    (hBC : ∀ u : V₀, bc₁ (lift u) = bc₀ u)
    {ψ : List V₀} (_ : IsWeakToomCycle G₀ bc₀ ψ)
    (block : V₀ → List V₁) (hPos : ∀ v, 0 < (block v).length)
    (hFirst : ∀ (v : V₀) (h : 0 < (block v).length), (block v)[0] = lift v)
    (hLast : ∀ (v : V₀) (h : (block v).length - 1 < (block v).length),
      (block v)[(block v).length - 1] = lift v)
    {j : ℕ} (hj : j + 1 < (ψ.map block).flatten.length)
    (hr : (splitIdx (ψ.map block) j).2 + 1 =
      ((ψ.map block)[(splitIdx (ψ.map block) j).1]'(splitIdx_lt _ j (by omega)).1).length) :
    ∃ hk : (splitIdx (ψ.map block) j).1 + 1 < ψ.length,
      (ψ.map block).flatten[j]'(by omega) =
        lift (ψ[(splitIdx (ψ.map block) j).1]'(by omega)) ∧
      (ψ.map block).flatten[j + 1]'hj =
        lift (ψ[(splitIdx (ψ.map block) j).1 + 1]'hk) ∧
      walkStep G₁ bc₁ (ψ.map block).flatten j =
        walkStep G₀ bc₀ ψ (splitIdx (ψ.map block) j).1 := by
  have hBsLen : (ψ.map block).length = ψ.length := List.length_map _
  have hBsPos : ∀ b ∈ ψ.map block, 0 < b.length := fun b hb ↦ by
    rcases List.mem_map.mp hb with ⟨v, _, rfl⟩; exact hPos v
  have hLt := splitIdx_lt (ψ.map block) j (by omega)
  have hkLt : (splitIdx (ψ.map block) j).1 + 1 < (ψ.map block).length :=
    splitIdx_fst_add_one_lt (ψ.map block) hBsPos hj hr
  have hk : (splitIdx (ψ.map block) j).1 + 1 < ψ.length := by omega
  have hSucc := splitIdx_succ_of_eq (ψ.map block) (by omega) hBsPos rfl hkLt hr
  have hk0 : (splitIdx (ψ.map block) j).1 < ψ.length := by omega
  have hkB1 : (ψ.map block)[(splitIdx (ψ.map block) j).1]'hLt.1 =
      block (ψ[(splitIdx (ψ.map block) j).1]'hk0) := List.getElem_map ..
  have hLastIdx : (splitIdx (ψ.map block) j).2 =
      (block (ψ[(splitIdx (ψ.map block) j).1]'hk0)).length - 1 := by rw [← hkB1]; omega
  have hS1 : splitIdx (ψ.map block) j =
      ((splitIdx (ψ.map block) j).1, (block (ψ[(splitIdx (ψ.map block) j).1]'hk0)).length - 1) :=
    Prod.ext rfl hLastIdx
  have hrLt : (block (ψ[(splitIdx (ψ.map block) j).1]'hk0)).length - 1 <
      (block (ψ[(splitIdx (ψ.map block) j).1]'hk0)).length := by
    have := hPos (ψ[(splitIdx (ψ.map block) j).1]'hk0); omega
  have hV1 : (ψ.map block).flatten[j]'(by omega) =
      lift (ψ[(splitIdx (ψ.map block) j).1]'hk0) := by
    rw [block_getElem_eq ψ block (by omega) hS1 hk0 hrLt, hLast _ hrLt]
  have hV2 : (ψ.map block).flatten[j + 1]'hj =
      lift (ψ[(splitIdx (ψ.map block) j).1 + 1]'hk) := by
    rw [block_getElem_eq ψ block hj hSucc hk (hPos _), hFirst _ (hPos _)]
  refine ⟨hk, hV1, hV2, walkStep_eq_of_adj_eq hj hk ?_⟩
  rw [hV1, hV2]
  exact toomStepOfEdge_lift lift hAdj hTurn hBC _ _

private lemma block_predSplit_zero {V₀ V₁ : Type*} (ψ : List V₀) (_ : 0 < ψ.length)
    (block : V₀ → List V₁) (hPos : ∀ v, 0 < (block v).length)
    {j : ℕ} (hj0 : 0 < j) (hj : j < (ψ.map block).flatten.length)
    (hr0 : (splitIdx (ψ.map block) j).2 = 0) :
    0 < (splitIdx (ψ.map block) j).1 ∧
      (splitIdx (ψ.map block) (j - 1)).1 = (splitIdx (ψ.map block) j).1 - 1 ∧
      (splitIdx (ψ.map block) (j - 1)).2 + 1 =
        ((ψ.map block)[(splitIdx (ψ.map block) (j - 1)).1]'
          (splitIdx_lt _ _ (by omega)).1).length := by
  have hBsPos : ∀ b ∈ ψ.map block, 0 < b.length := fun b hb ↦ by
    rcases List.mem_map.mp hb with ⟨v, _, rfl⟩; exact hPos v
  have hj1Lt : j - 1 < (ψ.map block).flatten.length := by omega
  have hj1 : j - 1 + 1 = j := by omega
  have hPrevLt := splitIdx_lt (ψ.map block) (j - 1) hj1Lt
  by_cases hrPrev :
      (splitIdx (ψ.map block) (j - 1)).2 + 1 <
        ((ψ.map block)[(splitIdx (ψ.map block) (j - 1)).1]'hPrevLt.1).length
  · have hS := splitIdx_succ_of_lt (ψ.map block) hj1Lt rfl hPrevLt.1 hrPrev
    rw [hj1] at hS
    have hContr : (splitIdx (ψ.map block) j).2 = (splitIdx (ψ.map block) (j - 1)).2 + 1 := by
      rw [hS]
    omega
  · have hrEq :
        (splitIdx (ψ.map block) (j - 1)).2 + 1 =
          ((ψ.map block)[(splitIdx (ψ.map block) (j - 1)).1]'hPrevLt.1).length := by
      have := hPrevLt.2; omega
    have hkPrevLt : (splitIdx (ψ.map block) (j - 1)).1 + 1 < (ψ.map block).length :=
      splitIdx_fst_add_one_lt (ψ.map block) hBsPos (by omega) hrEq
    have hS := splitIdx_succ_of_eq (ψ.map block) hj1Lt hBsPos rfl hkPrevLt hrEq
    rw [hj1] at hS
    have hkEq : (splitIdx (ψ.map block) j).1 = (splitIdx (ψ.map block) (j - 1)).1 + 1 := by
      rw [hS]
    exact ⟨by omega, by omega, hrEq⟩

private lemma block_predSplit_pos {V₀ V₁ : Type*} (ψ : List V₀) (_ : 0 < ψ.length)
    (block : V₀ → List V₁) (hPos : ∀ v, 0 < (block v).length)
    {j : ℕ} (hj0 : 0 < j) (hj : j < (ψ.map block).flatten.length)
    (hrPos : 0 < (splitIdx (ψ.map block) j).2) :
    splitIdx (ψ.map block) (j - 1) =
      ((splitIdx (ψ.map block) j).1, (splitIdx (ψ.map block) j).2 - 1) := by
  have hBsPos : ∀ b ∈ ψ.map block, 0 < b.length := fun b hb ↦ by
    rcases List.mem_map.mp hb with ⟨v, _, rfl⟩; exact hPos v
  have hj1Lt : j - 1 < (ψ.map block).flatten.length := by omega
  have hj1 : j - 1 + 1 = j := by omega
  have hPrevLt := splitIdx_lt (ψ.map block) (j - 1) hj1Lt
  by_cases hrPrev :
      (splitIdx (ψ.map block) (j - 1)).2 + 1 <
        ((ψ.map block)[(splitIdx (ψ.map block) (j - 1)).1]'hPrevLt.1).length
  · have hS := splitIdx_succ_of_lt (ψ.map block) hj1Lt rfl hPrevLt.1 hrPrev
    rw [hj1] at hS
    have hkEq : (splitIdx (ψ.map block) j).1 = (splitIdx (ψ.map block) (j - 1)).1 := by rw [hS]
    have hrEq : (splitIdx (ψ.map block) j).2 = (splitIdx (ψ.map block) (j - 1)).2 + 1 := by
      rw [hS]
    exact Prod.ext hkEq.symm (by omega)
  · have hrEq :
        (splitIdx (ψ.map block) (j - 1)).2 + 1 =
          ((ψ.map block)[(splitIdx (ψ.map block) (j - 1)).1]'hPrevLt.1).length := by
      have := hPrevLt.2; omega
    have hkPrevLt : (splitIdx (ψ.map block) (j - 1)).1 + 1 < (ψ.map block).length :=
      splitIdx_fst_add_one_lt (ψ.map block) hBsPos (by omega) hrEq
    have hS := splitIdx_succ_of_eq (ψ.map block) hj1Lt hBsPos rfl hkPrevLt hrEq
    rw [hj1] at hS
    have hZero : (splitIdx (ψ.map block) j).2 = 0 := by rw [hS]
    omega

private lemma block_visitKindAt_not_boundary {V₀ V₁ : Type*} {G₀ : GameGraph V₀} {bc₀ : V₀ → ℕ × ℕ}
    {G₁ : GameGraph V₁} {bc₁ : V₁ → ℕ × ℕ}
    (lift : V₀ → V₁)
    (hAdj : ∀ u w : V₀, G₁.graph.Adj (lift u) (lift w) ↔ G₀.graph.Adj u w)
    (hTurn : ∀ u : V₀, G₁.turn (lift u) = G₀.turn u)
    (hBC : ∀ u : V₀, bc₁ (lift u) = bc₀ u)
    {ψ : List V₀} (hψ : IsWeakToomCycle G₀ bc₀ ψ)
    (block : V₀ → List V₁) (hPos : ∀ v, 0 < (block v).length)
    (hFirst : ∀ (v : V₀) (h : 0 < (block v).length), (block v)[0] = lift v)
    (hLast : ∀ (v : V₀) (h : (block v).length - 1 < (block v).length),
      (block v)[(block v).length - 1] = lift v)
    (hNotB : ∀ v ∉ G₀.boundary, block v = [lift v])
    {j : ℕ} (hj : j < (ψ.map block).flatten.length)
    (hk : (splitIdx (ψ.map block) j).1 < ψ.length)
    (hNB : ψ[(splitIdx (ψ.map block) j).1]'hk ∉ G₀.boundary) :
    (splitIdx (ψ.map block) j).2 = 0 ∧
      visitKindAt G₁ bc₁ (ψ.map block).flatten j =
        visitKindAt G₀ bc₀ ψ (splitIdx (ψ.map block) j).1 := by
  have hLen₀ := hψ.len_ge
  have hBsLen : (ψ.map block).length = ψ.length := List.length_map _
  have hBsPos : ∀ b ∈ ψ.map block, 0 < b.length := fun b hb ↦ by
    rcases List.mem_map.mp hb with ⟨v, _, rfl⟩; exact hPos v
  have hFlattenPos : 0 < (ψ.map block).flatten.length := block_flatten_pos ψ (by omega) block hPos
  have hBsGet : (ψ.map block)[(splitIdx (ψ.map block) j).1]'(by omega) =
      block (ψ[(splitIdx (ψ.map block) j).1]'hk) := List.getElem_map ..
  have hLen1 : ((ψ.map block)[(splitIdx (ψ.map block) j).1]'(by omega)).length = 1 := by
    rw [hBsGet, hNotB _ hNB]; rfl
  have hr0 : (splitIdx (ψ.map block) j).2 = 0 := by
    have := (splitIdx_lt (ψ.map block) j hj).2; omega
  refine ⟨hr0, ?_⟩
  by_cases hj0 : j = 0
  · subst hj0
    have hS0 := splitIdx_zero (ψ.map block) hFlattenPos hBsPos
    have hk0 : (splitIdx (ψ.map block) 0).1 = 0 := by rw [hS0]
    simp only [hk0, visitKindAt_zero]
  · have hjPos : 0 < j := Nat.pos_of_ne_zero hj0
    have ⟨hkPos, hkPred, hrPred⟩ :=
      block_predSplit_zero ψ (by omega) block hPos hjPos hj hr0
    by_cases hjL : j + 1 = (ψ.map block).flatten.length
    · have hSL := splitIdx_last (ψ.map block) hFlattenPos hBsPos
      have hjEq : j = (ψ.map block).flatten.length - 1 := by omega
      have hkEq : (splitIdx (ψ.map block) j).1 = (ψ.map block).length - 1 := by rw [hjEq, hSL]
      have hkLast : (splitIdx (ψ.map block) j).1 = ψ.length - 1 := by omega
      have hFirstLen : (block (ψ[0]'(by omega))).length = 1 := by
        rw [hNotB]
        · rfl
        · rw [hψ.head_eq (by omega)]
          exact G₀.not_mem_boundary_iff_mem_interior.mpr hψ.root_interior
      have hLenGe := block_len_ge_three ψ hLen₀ block hPos hFirstLen
      rw [hkLast, hjEq, visitKindAt_last G₁ bc₁ (by omega), visitKindAt_last G₀ bc₀ (by omega)]
    · have hjLt : j + 1 < (ψ.map block).flatten.length := by omega
      have hNext := block_inter_getElem lift hAdj hTurn hBC hψ block hPos hFirst hLast hjLt
        (by rw [hr0, hLen1])
      have hPrev := block_inter_getElem lift hAdj hTurn hBC hψ block hPos hFirst hLast
        (j := j - 1) (by omega) hrPred
      have hkNotLast : (splitIdx (ψ.map block) j).1 + 1 ≠ ψ.length := by have := hNext.1; omega
      refine visitKindAt_eq_of_step_eq (by omega) (by omega) ?_ ?_
      · rw [hPrev.2.2.2, hkPred]
      · exact hNext.2.2.2

private lemma block_visit_order {V₀ V₁ : Type*} {G₀ : GameGraph V₀} {bc₀ : V₀ → ℕ × ℕ}
    {G₁ : GameGraph V₁} {bc₁ : V₁ → ℕ × ℕ}
    (lift : V₀ → V₁) (hLiftInj : Function.Injective lift)
    (hAdj : ∀ u w : V₀, G₁.graph.Adj (lift u) (lift w) ↔ G₀.graph.Adj u w)
    (hTurn : ∀ u : V₀, G₁.turn (lift u) = G₀.turn u)
    (hBC : ∀ u : V₀, bc₁ (lift u) = bc₀ u)
    {ψ : ToomCycle G₀ bc₀}
    (block : V₀ → List V₁) (hPos : ∀ v, 0 < (block v).length)
    (hFirst : ∀ (v : V₀) (h : 0 < (block v).length), (block v)[0] = lift v)
    (hLast : ∀ (v : V₀) (h : (block v).length - 1 < (block v).length),
      (block v)[(block v).length - 1] = lift v)
    (hNotB : ∀ v ∉ G₀.boundary, block v = [lift v])
    (hVisitLift : ∀ (j : ℕ) (hj : j < (ψ.vertices.map block).flatten.length) {s : VisitKind}
      (hk : (splitIdx (ψ.vertices.map block) j).1 < ψ.vertices.length),
      ψ.vertices[(splitIdx (ψ.vertices.map block) j).1]'hk ∈ G₀.boundary →
      visitKindAt G₁ bc₁ (ψ.vertices.map block).flatten j = some s →
      (ψ.vertices.map block).flatten[j]'hj =
        lift (ψ.vertices[(splitIdx (ψ.vertices.map block) j).1]'hk))
    (hBoundaryOrd : ∀ (j₁ j₂ : ℕ) (_ : j₁ < (ψ.vertices.map block).flatten.length)
      (_ : j₂ < (ψ.vertices.map block).flatten.length) {s₁ s₂ : VisitKind}
      (hk₁ : (splitIdx (ψ.vertices.map block) j₁).1 < ψ.vertices.length)
      (_ : (splitIdx (ψ.vertices.map block) j₂).1 < ψ.vertices.length),
      ψ.vertices[(splitIdx (ψ.vertices.map block) j₁).1]'hk₁ ∈ G₀.boundary →
      (splitIdx (ψ.vertices.map block) j₁).1 = (splitIdx (ψ.vertices.map block) j₂).1 →
      visitKindAt G₁ bc₁ (ψ.vertices.map block).flatten j₁ = some s₁ →
      visitKindAt G₁ bc₁ (ψ.vertices.map block).flatten j₂ = some s₂ →
      s₁ ≤ s₂ →
      (splitIdx (ψ.vertices.map block) j₁).2 ≤ (splitIdx (ψ.vertices.map block) j₂).2)
    {i j : ℕ} (hi : i < (ψ.vertices.map block).flatten.length)
    (hj : j < (ψ.vertices.map block).flatten.length) {si sj : VisitKind}
    (hvi : visitKindAt G₁ bc₁ (ψ.vertices.map block).flatten i = some si)
    (hvj : visitKindAt G₁ bc₁ (ψ.vertices.map block).flatten j = some sj)
    (hle : si ≤ sj)
    (hVertEq : (ψ.vertices.map block).flatten[i] = (ψ.vertices.map block).flatten[j]) :
    i ≤ j := by
  have hLenGe₀ := ψ.isToomCycle.len_ge
  have hBsLen : (ψ.vertices.map block).length = ψ.vertices.length := List.length_map _
  have hk₁ : (splitIdx (ψ.vertices.map block) i).1 < ψ.vertices.length := by
    rw [← hBsLen]; exact (splitIdx_lt (ψ.vertices.map block) i hi).1
  have hk₂ : (splitIdx (ψ.vertices.map block) j).1 < ψ.vertices.length := by
    rw [← hBsLen]; exact (splitIdx_lt (ψ.vertices.map block) j hj).1
  have hRootNotB : G₀.root ∉ G₀.boundary :=
    G₀.not_mem_boundary_iff_mem_interior.mpr ψ.isToomCycle.root_interior
  have hExtract : ∀ (p : ℕ) (hp : p < (ψ.vertices.map block).flatten.length) {sp : VisitKind}
      (hkp : (splitIdx (ψ.vertices.map block) p).1 < ψ.vertices.length),
      visitKindAt G₁ bc₁ (ψ.vertices.map block).flatten p = some sp →
      (ψ.vertices.map block).flatten[p]'hp =
        lift (ψ.vertices[(splitIdx (ψ.vertices.map block) p).1]'hkp) := by
    intro p hp sp hkp hvp
    by_cases hB : ψ.vertices[(splitIdx (ψ.vertices.map block) p).1]'hkp ∈ G₀.boundary
    · exact hVisitLift p hp hkp hB hvp
    · have hr0 := (block_visitKindAt_not_boundary lift hAdj hTurn hBC
        ψ.isToomCycle.toIsWeakToomCycle block hPos hFirst hLast hNotB hp hkp hB).1
      rw [block_getElem_eq ψ.vertices block (r := 0) hp (Prod.ext rfl hr0) hkp (hPos _),
        hFirst _ (hPos _)]
  have hv1Eq := hExtract i hi hk₁ hvi
  have hv2Eq := hExtract j hj hk₂ hvj
  have hVerEq0 : ψ.vertices[(splitIdx (ψ.vertices.map block) i).1]'hk₁ =
      ψ.vertices[(splitIdx (ψ.vertices.map block) j).1]'hk₂ :=
    hLiftInj (hv1Eq.symm.trans (hVertEq.trans hv2Eq))
  by_cases hb₁ : ψ.vertices[(splitIdx (ψ.vertices.map block) i).1]'hk₁ ∈ G₀.boundary
  · have hb₂ : ψ.vertices[(splitIdx (ψ.vertices.map block) j).1]'hk₂ ∈ G₀.boundary :=
      hVerEq0 ▸ hb₁
    have hk1Pos : 0 < (splitIdx (ψ.vertices.map block) i).1 := by
      by_contra hLe; have h0 : (splitIdx (ψ.vertices.map block) i).1 = 0 := by omega
      have hV0 : ψ.vertices[0]'(by omega) =
          ψ.vertices[(splitIdx (ψ.vertices.map block) i).1]'hk₁ := by congr 1; exact h0.symm
      have : ψ.vertices[0]'(by omega) ∈ G₀.boundary := hV0 ▸ hb₁
      rw [ψ.isToomCycle.head_eq (by omega)] at this; exact hRootNotB this
    have hk1Last : (splitIdx (ψ.vertices.map block) i).1 + 1 < ψ.vertices.length := by
      by_contra hGe; have hEnd : (splitIdx (ψ.vertices.map block) i).1 = ψ.vertices.length - 1 := by
        omega
      have hVL : ψ.vertices[ψ.vertices.length - 1]'(by omega) =
          ψ.vertices[(splitIdx (ψ.vertices.map block) i).1]'hk₁ := by congr 1; exact hEnd.symm
      have : ψ.vertices[ψ.vertices.length - 1]'(by omega) ∈ G₀.boundary := hVL ▸ hb₁
      rw [ψ.isToomCycle.last_eq (by omega)] at this; exact hRootNotB this
    have hk2Pos : 0 < (splitIdx (ψ.vertices.map block) j).1 := by
      by_contra hLe; have h0 : (splitIdx (ψ.vertices.map block) j).1 = 0 := by omega
      have hV0 : ψ.vertices[0]'(by omega) =
          ψ.vertices[(splitIdx (ψ.vertices.map block) j).1]'hk₂ := by congr 1; exact h0.symm
      have : ψ.vertices[0]'(by omega) ∈ G₀.boundary := hV0 ▸ hb₂
      rw [ψ.isToomCycle.head_eq (by omega)] at this; exact hRootNotB this
    have hk2Last : (splitIdx (ψ.vertices.map block) j).1 + 1 < ψ.vertices.length := by
      by_contra hGe; have hEnd : (splitIdx (ψ.vertices.map block) j).1 = ψ.vertices.length - 1 := by
        omega
      have hVL : ψ.vertices[ψ.vertices.length - 1]'(by omega) =
          ψ.vertices[(splitIdx (ψ.vertices.map block) j).1]'hk₂ := by congr 1; exact hEnd.symm
      have : ψ.vertices[ψ.vertices.length - 1]'(by omega) ∈ G₀.boundary := hVL ▸ hb₂
      rw [ψ.isToomCycle.last_eq (by omega)] at this; exact hRootNotB this
    have hNone1 := (ψ.isToomCycle.visitKindAt_eq_none_iff_mem_boundary hk₁).mpr
      ⟨hk1Pos, hk1Last, hb₁⟩
    have hNone2 := (ψ.isToomCycle.visitKindAt_eq_none_iff_mem_boundary hk₂).mpr
      ⟨hk2Pos, hk2Last, hb₂⟩
    have hkEq : (splitIdx (ψ.vertices.map block) i).1 = (splitIdx (ψ.vertices.map block) j).1 :=
      ψ.isToomCycle.peak_inj hk1Pos hk1Last hk2Pos hk2Last hNone1 hNone2 hVerEq0
    have hRle := hBoundaryOrd i j hi hj hk₁ hk₂ hb₁ hkEq hvi hvj hle
    by_contra hGt; push Not at hGt
    rcases splitIdx_strictMono (ψ.vertices.map block) hGt with hl | ⟨_, hr⟩
    · exact absurd hkEq hl.ne'
    · exact absurd hRle (not_le_of_gt hr)
  · have hb₂ : ψ.vertices[(splitIdx (ψ.vertices.map block) j).1]'hk₂ ∉ G₀.boundary :=
      fun h ↦ hb₁ (hVerEq0 ▸ h)
    have hInfo1 := block_visitKindAt_not_boundary lift hAdj hTurn hBC
      ψ.isToomCycle.toIsWeakToomCycle block hPos hFirst hLast hNotB hi hk₁ hb₁
    have hInfo2 := block_visitKindAt_not_boundary lift hAdj hTurn hBC
      ψ.isToomCycle.toIsWeakToomCycle block hPos hFirst hLast hNotB hj hk₂ hb₂
    have hkLe : (splitIdx (ψ.vertices.map block) i).1 ≤ (splitIdx (ψ.vertices.map block) j).1 :=
      ψ.isToomCycle.visit_order hk₁ hk₂ (hInfo1.2 ▸ hvi) (hInfo2.2 ▸ hvj) hle hVerEq0
    by_contra hGt; push Not at hGt
    rcases splitIdx_strictMono (ψ.vertices.map block) hGt with hl | ⟨_, hr⟩
    · exact absurd hkLe (not_le_of_gt hl)
    · rw [hInfo1.1, hInfo2.1] at hr; exact Nat.lt_irrefl 0 hr

private lemma stepBndPrev_of_turn {V₀ : Type*} {G₀ : GameGraph V₀} {bc₀ : V₀ → ℕ × ℕ}
    (ψ : ToomCycle G₀ bc₀) {p : Player}
    (hPrevTurn : ∀ {u v : V₀}, v ∈ G₀.boundary → G₀.graph.Adj u v → G₀.turn u = p)
    {k : ℕ} (hk0 : 0 < k) (hk : k + 1 < ψ.vertices.length)
    (hb : ψ.vertices[k]'(by omega) ∈ G₀.boundary) :
    match p with
    | .alice => walkStep G₀ bc₀ ψ.vertices (k - 1) = .su
    | .bob => walkStep G₀ bc₀ ψ.vertices (k - 1) = .ru ∨
        walkStep G₀ bc₀ ψ.vertices (k - 1) = .lu := by
  classical
  have hRb := (ψ.isToomCycle.rules k hk0 hk).2 hb
  have hUp := (ToomStep.isUp_of_ruleBoundary hRb).1
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (ψ.isToomCycle.step_valid (k - 1) (by omega))
  have hw := walkStep_eq_of_toomStepOfEdge G₀ bc₀ (by omega) hs
  have hIdx : ψ.vertices[k - 1 + 1]'(by omega) = ψ.vertices[k]'(by omega) := by congr 1; omega
  rw [hIdx] at hs
  have hAdjU := (isUp_iff_adj_of_toomStepOfEdge hs).1.mp (hw ▸ hUp)
  have hT := hPrevTurn hb hAdjU
  cases p
  · have hTs := toomStepOfEdge_of_adj_alice (bobCoord := bc₀) hAdjU hT
    rw [hs] at hTs; cases hTs; exact hw
  · by_cases hbc :
        bc₀ (ψ.vertices[k]'(by omega)) = gridStep (bc₀ (ψ.vertices[k - 1]'(by omega))) 0
    · have hTs := toomStepOfEdge_of_adj_bob_zero hAdjU hT hbc
      rw [hs] at hTs; cases hTs; exact Or.inl hw
    · have hTs := toomStepOfEdge_of_adj_bob_one hAdjU hT hbc
      rw [hs] at hTs; cases hTs; exact Or.inr hw

private lemma stepBndNext_of_turn {V₀ : Type*} {G₀ : GameGraph V₀} [IsGameGraph G₀]
    {bc₀ : V₀ → ℕ × ℕ} (ψ : ToomCycle G₀ bc₀) {p : Player}
    (hPrevTurn : ∀ {u v : V₀}, v ∈ G₀.boundary → G₀.graph.Adj u v → G₀.turn u = p)
    {k : ℕ} (hk0 : 0 < k) (hk : k + 1 < ψ.vertices.length)
    (hb : ψ.vertices[k]'(by omega) ∈ G₀.boundary) :
    match p with
    | .alice => walkStep G₀ bc₀ ψ.vertices k = .sd
    | .bob => walkStep G₀ bc₀ ψ.vertices k = .rd ∨ walkStep G₀ bc₀ ψ.vertices k = .ld := by
  classical
  have hRb := (ψ.isToomCycle.rules k hk0 hk).2 hb
  have hDown := (ToomStep.isUp_of_ruleBoundary hRb).2
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (ψ.isToomCycle.step_valid k hk)
  have hw := walkStep_eq_of_toomStepOfEdge G₀ bc₀ hk hs
  have hAdjD := (isUp_iff_adj_of_toomStepOfEdge hs).2.mp (hw ▸ hDown)
  have hT := hPrevTurn hb hAdjD.2
  cases p
  · have hTs := toomStepOfEdge_of_rev_alice (bobCoord := bc₀) hAdjD.2 hT
    rw [hs] at hTs; cases hTs; exact hw
  · by_cases hbc :
        bc₀ (ψ.vertices[k]'(by omega)) = gridStep (bc₀ (ψ.vertices[k + 1]'(by omega))) 0
    · have hTs := toomStepOfEdge_of_rev_bob_zero hAdjD.2 hT hbc
      rw [hs] at hTs; cases hTs; exact Or.inr hw
    · have hTs := toomStepOfEdge_of_rev_bob_one hAdjD.2 hT hbc
      rw [hs] at hTs; cases hTs; exact Or.inl hw

private lemma block_first_step {V₀ V₁ : Type*} {G₀ : GameGraph V₀} {bc₀ : V₀ → ℕ × ℕ}
    {G₁ : GameGraph V₁} {bc₁ : V₁ → ℕ × ℕ}
    (lift : V₀ → V₁)
    (hAdj : ∀ u w : V₀, G₁.graph.Adj (lift u) (lift w) ↔ G₀.graph.Adj u w)
    (hTurn : ∀ u : V₀, G₁.turn (lift u) = G₀.turn u)
    (hBC : ∀ u : V₀, bc₁ (lift u) = bc₀ u)
    {ψ : List V₀} (hψ : IsWeakToomCycle G₀ bc₀ ψ)
    (block : V₀ → List V₁) (hPos : ∀ v, 0 < (block v).length)
    (hFirst : ∀ (v : V₀) (_ : 0 < (block v).length), (block v)[0] = lift v)
    (hLast : ∀ (v : V₀) (_ : (block v).length - 1 < (block v).length),
      (block v)[(block v).length - 1] = lift v)
    (hFirstLen : (block (ψ[0]'(by have := hψ.len_ge; omega))).length = 1) :
    walkStep G₁ bc₁ (ψ.map block).flatten 0 = .su ∨
      walkStep G₁ bc₁ (ψ.map block).flatten 0 = .ru := by
  have hLen₀ := hψ.len_ge
  have hBsLen : (ψ.map block).length = ψ.length := List.length_map _
  have hBsPos : ∀ b ∈ ψ.map block, 0 < b.length := fun b hb ↦ by
    rcases List.mem_map.mp hb with ⟨v, _, rfl⟩; exact hPos v
  have hFlattenPos := block_flatten_pos ψ (by omega) block hPos
  have hLenGe := block_len_ge_three ψ hLen₀ block hPos hFirstLen
  have hS0 := splitIdx_zero (ψ.map block) hFlattenPos hBsPos
  have hBs0Len : ((ψ.map block)[0]'(by omega)).length = 1 := by
    rw [List.getElem_map]; exact hFirstLen
  have hNext := block_inter_getElem lift hAdj hTurn hBC hψ block hPos hFirst hLast (j := 0)
    (by omega) (by
      have hk0 : (splitIdx (ψ.map block) 0).1 = 0 := by rw [hS0]
      have hr0 : (splitIdx (ψ.map block) 0).2 = 0 := by rw [hS0]
      simp only [hk0, hr0, hBs0Len])
  have hk0 : (splitIdx (ψ.map block) 0).1 = 0 := by rw [hS0]
  rw [hNext.2.2.2, hk0]
  exact hψ.first_step

private lemma block_last_step {V₀ V₁ : Type*} {G₀ : GameGraph V₀} {bc₀ : V₀ → ℕ × ℕ}
    {G₁ : GameGraph V₁} {bc₁ : V₁ → ℕ × ℕ}
    (lift : V₀ → V₁)
    (hAdj : ∀ u w : V₀, G₁.graph.Adj (lift u) (lift w) ↔ G₀.graph.Adj u w)
    (hTurn : ∀ u : V₀, G₁.turn (lift u) = G₀.turn u)
    (hBC : ∀ u : V₀, bc₁ (lift u) = bc₀ u)
    {ψ : List V₀} (hψ : IsWeakToomCycle G₀ bc₀ ψ)
    (block : V₀ → List V₁) (hPos : ∀ v, 0 < (block v).length)
    (hFirst : ∀ (v : V₀) (_ : 0 < (block v).length), (block v)[0] = lift v)
    (hLast : ∀ (v : V₀) (_ : (block v).length - 1 < (block v).length),
      (block v)[(block v).length - 1] = lift v)
    (hFirstLen : (block (ψ[0]'(by have := hψ.len_ge; omega))).length = 1)
    (hLastLen : (block (ψ[ψ.length - 1]'(by have := hψ.len_ge; omega))).length = 1) :
    walkStep G₁ bc₁ (ψ.map block).flatten ((ψ.map block).flatten.length - 2) = .sd ∨
      walkStep G₁ bc₁ (ψ.map block).flatten ((ψ.map block).flatten.length - 2) = .rd := by
  have hLen₀ := hψ.len_ge
  have hBsLen : (ψ.map block).length = ψ.length := List.length_map _
  have hBsPos : ∀ b ∈ ψ.map block, 0 < b.length := fun b hb ↦ by
    rcases List.mem_map.mp hb with ⟨v, _, rfl⟩; exact hPos v
  have hFlattenPos := block_flatten_pos ψ (by omega) block hPos
  have hLenGe := block_len_ge_three ψ hLen₀ block hPos hFirstLen
  have hSL := splitIdx_last (ψ.map block) hFlattenPos hBsPos
  have hkLast : (splitIdx (ψ.map block) ((ψ.map block).flatten.length - 1)).1 =
      (ψ.map block).length - 1 := by rw [hSL]
  have hMapLast : (ψ.map block)[(ψ.map block).length - 1]'(by omega) =
      block (ψ[ψ.length - 1]'(by omega)) := by
    simp only [List.getElem_map]; congr 2; omega
  have hrEnd : (splitIdx (ψ.map block) ((ψ.map block).flatten.length - 1)).2 = 0 := by
    rw [hSL]; dsimp only; rw [hMapLast, hLastLen]
  have ⟨_, hkPred, hrPred⟩ :=
    block_predSplit_zero ψ (by omega) block hPos (by omega) (by omega) hrEnd
  have hPrev := block_inter_getElem lift hAdj hTurn hBC hψ block hPos hFirst hLast
    (j := (ψ.map block).flatten.length - 2) (by omega) hrPred
  have hkPred' : (splitIdx (ψ.map block) ((ψ.map block).flatten.length - 2)).1 =
      (splitIdx (ψ.map block) ((ψ.map block).flatten.length - 1)).1 - 1 := by
    simpa only [Nat.sub_sub] using hkPred
  have hkEq : (splitIdx (ψ.map block) ((ψ.map block).flatten.length - 2)).1 = ψ.length - 2 := by
    rw [hkPred', hkLast, hBsLen]; omega
  rw [hPrev.2.2.2, hkEq]
  exact hψ.last_step

private lemma block_rules_not_boundary {V₀ V₁ : Type*} {G₀ : GameGraph V₀} {bc₀ : V₀ → ℕ × ℕ}
    {G₁ : GameGraph V₁} {bc₁ : V₁ → ℕ × ℕ}
    (lift : V₀ → V₁)
    (hAdj : ∀ u w : V₀, G₁.graph.Adj (lift u) (lift w) ↔ G₀.graph.Adj u w)
    (hTurn : ∀ u : V₀, G₁.turn (lift u) = G₀.turn u)
    (hBC : ∀ u : V₀, bc₁ (lift u) = bc₀ u)
    {ψ : List V₀} (hψ : IsWeakToomCycle G₀ bc₀ ψ)
    (block : V₀ → List V₁) (hPos : ∀ v, 0 < (block v).length)
    (hFirst : ∀ (v : V₀) (_ : 0 < (block v).length), (block v)[0] = lift v)
    (hLast : ∀ (v : V₀) (_ : (block v).length - 1 < (block v).length),
      (block v)[(block v).length - 1] = lift v)
    (hNotB : ∀ v ∉ G₀.boundary, block v = [lift v])
    {j : ℕ} (hj0 : 0 < j) (hj : j + 1 < (ψ.map block).flatten.length)
    (hk : (splitIdx (ψ.map block) j).1 < ψ.length)
    (hNB : ψ[(splitIdx (ψ.map block) j).1]'hk ∉ G₀.boundary) :
    ((ψ.map block).flatten[j]'(by omega) ∈ G₁.interior →
      (walkStep G₁ bc₁ (ψ.map block).flatten (j - 1)).ruleInterior
        (walkStep G₁ bc₁ (ψ.map block).flatten j) = true) ∧
    ((ψ.map block).flatten[j]'(by omega) ∈ G₁.boundary →
      (walkStep G₁ bc₁ (ψ.map block).flatten (j - 1)).ruleBoundary
        (walkStep G₁ bc₁ (ψ.map block).flatten j) = true) := by
  have hLen₀ := hψ.len_ge
  have hBsLen : (ψ.map block).length = ψ.length := List.length_map _
  have hLt := splitIdx_lt (ψ.map block) j (by omega)
  have hBlkEq := hNotB _ hNB
  have hLen1 : ((ψ.map block)[(splitIdx (ψ.map block) j).1]'hLt.1).length = 1 := by
    rw [List.getElem_map, hBlkEq]; rfl
  have hBlkLen1 : (block (ψ[(splitIdx (ψ.map block) j).1]'hk)).length = 1 := by
    rw [hBlkEq]; rfl
  have hr0 : (splitIdx (ψ.map block) j).2 = 0 := by have := hLt.2; omega
  have hS0 : splitIdx (ψ.map block) j = ((splitIdx (ψ.map block) j).1, 0) := Prod.ext rfl hr0
  have ⟨hkPos, hkPred, hrPred⟩ :=
    block_predSplit_zero ψ (by omega) block hPos hj0 (by omega) hr0
  have hPrev := (block_inter_getElem lift hAdj hTurn hBC hψ block hPos hFirst hLast
    (j := j - 1) (by omega) hrPred).2.2.2
  rw [hkPred] at hPrev
  have hNext := block_inter_getElem lift hAdj hTurn hBC hψ block hPos hFirst hLast hj
    (by rw [hr0, hLen1])
  have hVert : (ψ.map block).flatten[j]'(by omega) =
      lift (ψ[(splitIdx (ψ.map block) j).1]'hk) := by
    rw [block_getElem_eq ψ block (r := 0) (by omega) hS0 hk (by rw [hBlkLen1]; omega)]
    simp only [hBlkEq, List.getElem_cons_zero]
  have hInt0 : ψ[(splitIdx (ψ.map block) j).1]'hk ∈ G₀.interior :=
    G₀.not_mem_boundary_iff_mem_interior.mp hNB
  have hInt1 : (ψ.map block).flatten[j]'(by omega) ∈ G₁.interior := by
    obtain ⟨u, hu⟩ := hInt0
    exact ⟨lift u, hVert ▸ (hAdj _ u).mpr hu⟩
  refine ⟨fun _ ↦ ?_, fun hBad ↦ absurd hBad (G₁.not_mem_boundary_iff_mem_interior.mpr hInt1)⟩
  rw [hPrev, hNext.2.2.2]
  exact (hψ.rules _ hkPos hNext.1).1 hInt0

private lemma block_bnd_idx_bounds {V₀ V₁ : Type*} {G₀ : GameGraph V₀} {bc₀ : V₀ → ℕ × ℕ}
    {ψ : List V₀} (hψ : IsWeakToomCycle G₀ bc₀ ψ)
    (block : V₀ → List V₁) (hPos : ∀ v, 0 < (block v).length)
    {j : ℕ} (hj : j < (ψ.map block).flatten.length)
    (hk : (splitIdx (ψ.map block) j).1 < ψ.length)
    (hB : ψ[(splitIdx (ψ.map block) j).1]'hk ∈ G₀.boundary) :
    0 < (splitIdx (ψ.map block) j).1 ∧ (splitIdx (ψ.map block) j).1 + 1 < ψ.length ∧
      0 < j ∧ j + 1 < (ψ.map block).flatten.length := by
  have hLen := hψ.len_ge
  have hBsLen : (ψ.map block).length = ψ.length := List.length_map _
  have hBsPos : ∀ b ∈ ψ.map block, 0 < b.length := fun b hb ↦ by
    rcases List.mem_map.mp hb with ⟨v, _, rfl⟩; exact hPos v
  have hRootNB := G₀.not_mem_boundary_iff_mem_interior.mpr hψ.root_interior
  have hk0 : 0 < (splitIdx (ψ.map block) j).1 := by
    by_contra hLe; have h0 : (splitIdx (ψ.map block) j).1 = 0 := by omega
    have hV0 : ψ[0]'(by omega) = ψ[(splitIdx (ψ.map block) j).1]'hk := by congr 1; exact h0.symm
    rw [hψ.head_eq (by omega)] at hV0; exact hRootNB (hV0 ▸ hB)
  have hkLast : (splitIdx (ψ.map block) j).1 + 1 < ψ.length := by
    by_contra hGe; have hEnd : (splitIdx (ψ.map block) j).1 = ψ.length - 1 := by omega
    have hVL : ψ[ψ.length - 1]'(by omega) = ψ[(splitIdx (ψ.map block) j).1]'hk := by
      congr 1; exact hEnd.symm
    rw [hψ.last_eq (by omega)] at hVL; exact hRootNB (hVL ▸ hB)
  have hj0 : j ≠ 0 := fun hjZ ↦ by
    rw [hjZ, splitIdx_zero (ψ.map block) (by omega) hBsPos] at hk0; omega
  have hjL : j + 1 ≠ (ψ.map block).flatten.length := fun hjEnd ↦ by
    have hSL := splitIdx_last (ψ.map block) (by omega) hBsPos
    have hEq : (splitIdx (ψ.map block) j).1 = (ψ.map block).length - 1 := by
      rw [show j = (ψ.map block).flatten.length - 1 by omega, hSL]
    omega
  exact ⟨hk0, hkLast, Nat.pos_of_ne_zero hj0, by omega⟩

end SharedBlock

/-! ### Depth-Expansion Theorems -/

section DepthExpansion

/-- Expands a `ToomCycle` at depth $n$ across an Alice-move boundary layer, replacing each
boundary vertex `v` by `[lift v, next v, lift v]`. -/
theorem expandAlice_weakToomCycle {V₀ V₁ : Type*} {G₀ : GameGraph V₀} [IsGameGraph G₀]
    {bc₀ : V₀ → ℕ × ℕ} {G₁ : GameGraph V₁} {bc₁ : V₁ → ℕ × ℕ} [IsGameGraph G₁]
    (lift next : V₀ → V₁) (hLiftInj : Function.Injective lift)
    (hAdj : ∀ u w : V₀, G₁.graph.Adj (lift u) (lift w) ↔ G₀.graph.Adj u w)
    (hTurn : ∀ u : V₀, G₁.turn (lift u) = G₀.turn u)
    (hBC : ∀ u : V₀, bc₁ (lift u) = bc₀ u)
    (hRoot : lift G₀.root = G₁.root)
    (hPrevTurn : ∀ {u v : V₀}, v ∈ G₀.boundary → G₀.graph.Adj u v → G₀.turn u = .bob)
    (hStep : ∀ v ∈ G₀.boundary, lift v ∈ G₁.interior ∧ G₁.turn (lift v) = .alice ∧
      next v ∈ G₁.boundary ∧ G₁.graph.Adj (lift v) (next v))
    (ψ : ToomCycle G₀ bc₀) :
    let block : V₀ → List V₁ := fun v ↦
      @ite (List V₁) (v ∈ G₀.boundary) (Classical.propDecidable _)
        [lift v, next v, lift v] [lift v]
    let ψ' : List V₁ := (ψ.vertices.map block).flatten
    IsWeakToomCycle G₁ bc₁ ψ' ∧
      ∀ w ∈ ψ', w ∈ G₁.boundary → ∃ v ∈ ψ.vertices, v ∈ G₀.boundary ∧ w = next v := by
  classical
  intro block
  change IsWeakToomCycle G₁ bc₁ (ψ.vertices.map block).flatten ∧
    ∀ w ∈ (ψ.vertices.map block).flatten, w ∈ G₁.boundary →
      ∃ v ∈ ψ.vertices, v ∈ G₀.boundary ∧ w = next v
  have hLenGe₀ : 3 ≤ ψ.vertices.length := ψ.isToomCycle.len_ge
  have hBsLen : (ψ.vertices.map block).length = ψ.vertices.length := List.length_map _
  have hBsGet : ∀ (k : ℕ) (hk : k < ψ.vertices.length),
      (ψ.vertices.map block)[k]'(by omega) = block (ψ.vertices[k]) :=
    fun k hk ↦ List.getElem_map ..
  have hBlkB : ∀ {v : V₀}, v ∈ G₀.boundary → block v = [lift v, next v, lift v] :=
    fun hv ↦ by dsimp only [block]; split_ifs; rfl
  have hBlkNB : ∀ {v : V₀}, v ∉ G₀.boundary → block v = [lift v] :=
    fun hv ↦ by dsimp only [block]; split_ifs; rfl
  have hPos : ∀ v : V₀, 0 < (block v).length := fun v ↦ by
    by_cases hv : v ∈ G₀.boundary <;> simp [hBlkB, hBlkNB, hv]
  have hBlockFirst : ∀ (v : V₀) (_ : 0 < (block v).length), (block v)[0] = lift v := fun v _ ↦ by
    by_cases hv : v ∈ G₀.boundary
    · simp only [hBlkB hv, List.getElem_cons_zero]
    · simp only [hBlkNB hv, List.getElem_cons_zero]
  have hBlockLast : ∀ (v : V₀) (_ : (block v).length - 1 < (block v).length),
      (block v)[(block v).length - 1] = lift v := fun v _ ↦ by
    by_cases hv : v ∈ G₀.boundary
    · simp only [hBlkB hv, List.length_cons, List.length_nil]; rfl
    · simp only [hBlkNB hv, List.length_cons, List.length_nil]; rfl
  have hNotB : ∀ v ∉ G₀.boundary, block v = [lift v] := fun v hv ↦ hBlkNB hv
  have hRootNotB₀ : G₀.root ∉ G₀.boundary :=
    G₀.not_mem_boundary_iff_mem_interior.mpr ψ.isToomCycle.root_interior
  have hFirstLen : (block (ψ.vertices[0]'(by omega))).length = 1 := by
    rw [hBlkNB (ψ.isToomCycle.head_eq (by omega) ▸ hRootNotB₀)]; rfl
  have hLastNotB : ψ.vertices[ψ.vertices.length - 1]'(by omega) ∉ G₀.boundary := by
    rw [ψ.isToomCycle.last_eq (by omega)]; exact hRootNotB₀
  have hLenGe : 3 ≤ (ψ.vertices.map block).flatten.length :=
    block_len_ge_three ψ.vertices hLenGe₀ block hPos hFirstLen
  have hBndGet : ∀ {p k r : ℕ} (hp : p < (ψ.vertices.map block).flatten.length)
      (hk : k < ψ.vertices.length) (hb : ψ.vertices[k]'hk ∈ G₀.boundary)
      (hS : splitIdx (ψ.vertices.map block) p = (k, r)),
      (r = 0 → (ψ.vertices.map block).flatten[p]'hp = lift (ψ.vertices[k]'hk)) ∧
      (r = 1 → (ψ.vertices.map block).flatten[p]'hp = next (ψ.vertices[k]'hk)) ∧
      (r = 2 → (ψ.vertices.map block).flatten[p]'hp = lift (ψ.vertices[k]'hk)) := by
    intro p k r hp hk hb hS
    have hBlkEq := hBlkB hb
    have hL3 : (block (ψ.vertices[k]'hk)).length = 3 := by rw [hBlkEq]; rfl
    refine ⟨?_, ?_, ?_⟩ <;> intro hr <;> subst hr <;>
      · rw [block_getElem_eq ψ.vertices block hp hS hk (by rw [hL3]; omega)]
        simp only [hBlkEq, List.getElem_cons_succ, List.getElem_cons_zero]
  have hIntraStep : ∀ (k : ℕ) (hk : k + 1 < ψ.vertices.length)
      (hb : ψ.vertices[k]'(by omega) ∈ G₀.boundary)
      (j : ℕ) (hj : j + 1 < (ψ.vertices.map block).flatten.length),
      (splitIdx (ψ.vertices.map block) j = (k, 0) →
        walkStep G₁ bc₁ (ψ.vertices.map block).flatten j = .su) ∧
      (splitIdx (ψ.vertices.map block) j = (k, 1) →
        walkStep G₁ bc₁ (ψ.vertices.map block).flatten j = .sd) := by
    intro k hk hb j hj
    obtain ⟨_, hTurnA, _, hAdjNxt⟩ := hStep _ hb
    have hkB := hBsGet k (by omega)
    have hBlkLen3 : (block (ψ.vertices[k]'(by omega))).length = 3 := by rw [hBlkB hb]; rfl
    have hSucc : ∀ r : ℕ, r < 2 → splitIdx (ψ.vertices.map block) j = (k, r) →
        splitIdx (ψ.vertices.map block) (j + 1) = (k, r + 1) := fun r hr hS ↦ by
      refine splitIdx_succ_of_lt (ψ.vertices.map block) (by omega) hS (by omega) ?_
      rw [hkB, hBlkLen3]; omega
    constructor
    · intro hS0
      have hV1 := (hBndGet (by omega) (by omega) hb hS0).1 rfl
      have hV2 := (hBndGet hj (by omega) hb (hSucc 0 (by omega) hS0)).2.1 rfl
      refine walkStep_eq_of_toomStepOfEdge G₁ bc₁ hj ?_
      rw [hV1, hV2]; exact toomStepOfEdge_of_adj_alice hAdjNxt hTurnA
    · intro hS1
      have hV1 := (hBndGet (by omega) (by omega) hb hS1).2.1 rfl
      have hV2 := (hBndGet hj (by omega) hb (hSucc 1 (by omega) hS1)).2.2 rfl
      refine walkStep_eq_of_toomStepOfEdge G₁ bc₁ hj ?_
      rw [hV1, hV2]; exact toomStepOfEdge_of_rev_alice hAdjNxt hTurnA
  have hVisitInt : ∀ (j : ℕ) (hj : j < (ψ.vertices.map block).flatten.length)
      (hk : (splitIdx (ψ.vertices.map block) j).1 < ψ.vertices.length),
      ψ.vertices[(splitIdx (ψ.vertices.map block) j).1]'hk ∈ G₀.boundary →
      (0 < (splitIdx (ψ.vertices.map block) j).1 ∧
        (splitIdx (ψ.vertices.map block) j).1 + 1 < ψ.vertices.length) ∧
      ((splitIdx (ψ.vertices.map block) j).2 = 0 →
        visitKindAt G₁ bc₁ (ψ.vertices.map block).flatten j = some .up) ∧
      ((splitIdx (ψ.vertices.map block) j).2 = 1 →
        visitKindAt G₁ bc₁ (ψ.vertices.map block).flatten j = none) ∧
      ((splitIdx (ψ.vertices.map block) j).2 = 2 →
        visitKindAt G₁ bc₁ (ψ.vertices.map block).flatten j = some .down) := by
    intro j hj hk hB
    obtain ⟨hk0, hkLast, hjPos, hjLt⟩ :=
      block_bnd_idx_bounds ψ.isToomCycle.toIsWeakToomCycle block hPos hj hk hB
    have hkB := hBsGet (splitIdx (ψ.vertices.map block) j).1 hk
    have hBlkEq := hBlkB hB
    have hLen3 : ((ψ.vertices.map block)[(splitIdx (ψ.vertices.map block) j).1]'(by omega)).length
        = 3 := by
      rw [hkB, hBlkEq]; rfl
    refine ⟨⟨hk0, hkLast⟩, fun hr0 ↦ ?_, fun hr1 ↦ ?_, fun hr2 ↦ ?_⟩
    · have ⟨_, hkPred, hrPred⟩ :=
        block_predSplit_zero ψ.vertices (by omega) block hPos hjPos hj hr0
      have hPrev := block_inter_getElem lift hAdj hTurn hBC ψ.isToomCycle.toIsWeakToomCycle
        block hPos hBlockFirst hBlockLast (j := j - 1) (by omega) hrPred
      have hPrevStep :
          walkStep G₁ bc₁ (ψ.vertices.map block).flatten (j - 1) =
            walkStep G₀ bc₀ ψ.vertices ((splitIdx (ψ.vertices.map block) j).1 - 1) := by
        rw [hPrev.2.2.2, hkPred]
      have hCurrStep := (hIntraStep _ hkLast hB j hjLt).1 (Prod.ext rfl hr0)
      rw [visitKindAt_interior_eq_some_up_iff G₁ bc₁ hjPos hjLt, hPrevStep, hCurrStep]
      refine ⟨?_, rfl⟩
      rcases stepBndPrev_of_turn ψ hPrevTurn hk0 hkLast hB with h | h <;> rw [h] <;> rfl
    · have hPred := block_predSplit_pos ψ.vertices (by omega) block hPos hjPos hj (by omega)
      have hPrevEq : splitIdx (ψ.vertices.map block) (j - 1) =
          ((splitIdx (ψ.vertices.map block) j).1, 0) := by
        rw [hPred, hr1]
      have hPrevStep := (hIntraStep _ hkLast hB (j - 1) (by omega)).1 hPrevEq
      have hCurrStep := (hIntraStep _ hkLast hB j hjLt).2 (Prod.ext rfl hr1)
      rw [visitKindAt_interior_eq_none_iff G₁ bc₁ hjPos hjLt, hPrevStep, hCurrStep]
      exact ⟨rfl, rfl⟩
    · have hPred := block_predSplit_pos ψ.vertices (by omega) block hPos hjPos hj (by omega)
      have hPrevEq : splitIdx (ψ.vertices.map block) (j - 1) =
          ((splitIdx (ψ.vertices.map block) j).1, 1) := by
        rw [hPred, hr2]
      have hPrevStep := (hIntraStep _ hkLast hB (j - 1) (by omega)).2 hPrevEq
      have hCurr := block_inter_getElem lift hAdj hTurn hBC ψ.isToomCycle.toIsWeakToomCycle
        block hPos hBlockFirst hBlockLast hjLt (by rw [hr2, hLen3])
      rw [visitKindAt_interior_eq_some_down_iff G₁ bc₁ hjPos hjLt, hPrevStep, hCurr.2.2.2]
      refine ⟨rfl, ?_⟩
      rcases stepBndNext_of_turn ψ hPrevTurn hk0 hkLast hB with h | h <;> rw [h] <;> rfl
  refine ⟨⟨hLenGe,
      fun h0 ↦ block_head_eq lift hRoot ψ.isToomCycle.toIsWeakToomCycle block hPos hBlockFirst h0,
      fun hL ↦ block_last_eq lift hRoot ψ.isToomCycle.toIsWeakToomCycle block hPos hBlockLast hL,
      fun j hj ↦ ?_, ?_, ?_, fun j hj0 hj ↦ ?_, ?_⟩, fun w hw hwb ↦ ?_⟩
  · have hLt := splitIdx_lt (ψ.vertices.map block) j (by omega)
    have hk : (splitIdx (ψ.vertices.map block) j).1 < ψ.vertices.length := by
      have := hLt.1; omega
    have hkB := hBsGet (splitIdx (ψ.vertices.map block) j).1 hk
    by_cases hrEq : (splitIdx (ψ.vertices.map block) j).2 + 1 =
        ((ψ.vertices.map block)[(splitIdx (ψ.vertices.map block) j).1]'hLt.1).length
    · have hInt := block_inter_getElem lift hAdj hTurn hBC ψ.isToomCycle.toIsWeakToomCycle
        block hPos hBlockFirst hBlockLast hj hrEq
      rw [hInt.2.1, hInt.2.2.1, toomStepOfEdge_lift lift hAdj hTurn hBC]
      exact ψ.isToomCycle.step_valid _ hInt.1
    · have hB : ψ.vertices[(splitIdx (ψ.vertices.map block) j).1]'hk ∈ G₀.boundary := by
        by_contra hNotB'
        have hLen1 :
            ((ψ.vertices.map block)[(splitIdx (ψ.vertices.map block) j).1]'hLt.1).length = 1 := by
          rw [hkB, hBlkNB hNotB']; rfl
        have := hLt.2; omega
      have hLen3 :
          ((ψ.vertices.map block)[(splitIdx (ψ.vertices.map block) j).1]'hLt.1).length = 3 := by
        rw [hkB, hBlkB hB]; rfl
      have hrLt : (splitIdx (ψ.vertices.map block) j).2 + 1 <
          ((ψ.vertices.map block)[(splitIdx (ψ.vertices.map block) j).1]'hLt.1).length := by
        have := hLt.2; omega
      have hSucc := splitIdx_succ_of_lt (ψ.vertices.map block) (by omega) rfl hLt.1 hrLt
      obtain ⟨_, hTurnA, _, hAdjNxt⟩ := hStep _ hB
      have hr01 : (splitIdx (ψ.vertices.map block) j).2 = 0 ∨
          (splitIdx (ψ.vertices.map block) j).2 = 1 := by have := hLt.2; omega
      rcases hr01 with hr0 | hr1
      · have hS0 : splitIdx (ψ.vertices.map block) j =
            ((splitIdx (ψ.vertices.map block) j).1, 0) := Prod.ext rfl hr0
        have hSc : splitIdx (ψ.vertices.map block) (j + 1) =
            ((splitIdx (ψ.vertices.map block) j).1, 1) := by rw [hSucc, hr0]
        rw [(hBndGet (by omega) hk hB hS0).1 rfl, (hBndGet hj hk hB hSc).2.1 rfl,
          toomStepOfEdge_of_adj_alice hAdjNxt hTurnA]; rfl
      · have hS1 : splitIdx (ψ.vertices.map block) j =
            ((splitIdx (ψ.vertices.map block) j).1, 1) := Prod.ext rfl hr1
        have hSc : splitIdx (ψ.vertices.map block) (j + 1) =
            ((splitIdx (ψ.vertices.map block) j).1, 2) := by rw [hSucc, hr1]
        rw [(hBndGet (by omega) hk hB hS1).2.1 rfl, (hBndGet hj hk hB hSc).2.2 rfl,
          toomStepOfEdge_of_rev_alice hAdjNxt hTurnA]; rfl
  · exact block_first_step lift hAdj hTurn hBC ψ.isToomCycle.toIsWeakToomCycle block hPos
      hBlockFirst hBlockLast hFirstLen
  · exact block_last_step lift hAdj hTurn hBC ψ.isToomCycle.toIsWeakToomCycle block hPos
      hBlockFirst hBlockLast hFirstLen (by rw [hBlkNB hLastNotB]; rfl)
  · have hLt := splitIdx_lt (ψ.vertices.map block) j (by omega)
    have hk : (splitIdx (ψ.vertices.map block) j).1 < ψ.vertices.length := by
      have := hLt.1; omega
    have hkB := hBsGet (splitIdx (ψ.vertices.map block) j).1 hk
    by_cases hB : ψ.vertices[(splitIdx (ψ.vertices.map block) j).1]'hk ∈ G₀.boundary
    · have hInfo := hVisitInt j (by omega) hk hB
      have hLen3 :
          ((ψ.vertices.map block)[(splitIdx (ψ.vertices.map block) j).1]'hLt.1).length = 3 := by
        rw [hkB, hBlkB hB]; rfl
      obtain ⟨hIntLift, _, hNextB, _⟩ := hStep _ hB
      have hr012 : (splitIdx (ψ.vertices.map block) j).2 = 0 ∨
          (splitIdx (ψ.vertices.map block) j).2 = 1 ∨
          (splitIdx (ψ.vertices.map block) j).2 = 2 := by
        have := hLt.2; rw [hLen3] at this; omega
      rcases hr012 with hr0 | hr1 | hr2
      · have hS0 : splitIdx (ψ.vertices.map block) j =
            ((splitIdx (ψ.vertices.map block) j).1, 0) := Prod.ext rfl hr0
        have hVert := (hBndGet (by omega) hk hB hS0).1 rfl
        have ⟨_, hkPred, hrPred⟩ :=
          block_predSplit_zero ψ.vertices (by omega) block hPos hj0 (by omega) hr0
        have hPrev := (block_inter_getElem lift hAdj hTurn hBC ψ.isToomCycle.toIsWeakToomCycle
          block hPos hBlockFirst hBlockLast (j := j - 1) (by omega) hrPred).2.2.2
        rw [hkPred] at hPrev
        have hCurr := (hIntraStep _ hInfo.1.2 hB j hj).1 hS0
        refine ⟨fun _ ↦ ?_, fun hBad ↦ absurd hBad
          (G₁.not_mem_boundary_iff_mem_interior.mpr (hVert ▸ hIntLift))⟩
        rw [hPrev, hCurr]
        rcases stepBndPrev_of_turn ψ hPrevTurn hInfo.1.1 hInfo.1.2 hB with h | h <;> rw [h] <;> rfl
      · have hS1 : splitIdx (ψ.vertices.map block) j =
            ((splitIdx (ψ.vertices.map block) j).1, 1) := Prod.ext rfl hr1
        have hVert := (hBndGet (by omega) hk hB hS1).2.1 rfl
        have hPred := block_predSplit_pos ψ.vertices (by omega) block hPos hj0 (by omega) (by omega)
        have hPrev := (hIntraStep _ hInfo.1.2 hB (j - 1) (by omega)).1 (by rw [hPred, hr1])
        have hCurr := (hIntraStep _ hInfo.1.2 hB j hj).2 hS1
        refine ⟨fun hBad ↦ absurd (hVert ▸ hNextB)
          (G₁.not_mem_boundary_iff_mem_interior.mpr hBad), fun _ ↦ ?_⟩
        rw [hPrev, hCurr]; rfl
      · have hS2 : splitIdx (ψ.vertices.map block) j =
            ((splitIdx (ψ.vertices.map block) j).1, 2) := Prod.ext rfl hr2
        have hVert := (hBndGet (by omega) hk hB hS2).2.2 rfl
        have hPred := block_predSplit_pos ψ.vertices (by omega) block hPos hj0 (by omega) (by omega)
        have hPrev := (hIntraStep _ hInfo.1.2 hB (j - 1) (by omega)).2 (by rw [hPred, hr2])
        have hCurr := (block_inter_getElem lift hAdj hTurn hBC ψ.isToomCycle.toIsWeakToomCycle
          block hPos hBlockFirst hBlockLast hj (by rw [hr2, hLen3])).2.2.2
        refine ⟨fun _ ↦ ?_, fun hBad ↦ absurd hBad
          (G₁.not_mem_boundary_iff_mem_interior.mpr (hVert ▸ hIntLift))⟩
        rw [hPrev, hCurr]
        rcases stepBndNext_of_turn ψ hPrevTurn hInfo.1.1 hInfo.1.2 hB with h | h <;> rw [h] <;> rfl
    · exact block_rules_not_boundary lift hAdj hTurn hBC ψ.isToomCycle.toIsWeakToomCycle
        block hPos hBlockFirst hBlockLast hNotB hj0 hj hk hB
  · intro i j hi hj si sj hvi hvj hle hVertEq
    refine block_visit_order lift hLiftInj hAdj hTurn hBC block hPos hBlockFirst hBlockLast hNotB
      (fun p hp sp hkp hB hvp ↦ ?_)
      (fun j₁ j₂ hj₁ hj₂ s₁ s₂ hk₁ hk₂ hB hkEq hv1 hv2 hle' ↦ ?_)
      hi hj hvi hvj hle hVertEq
    · have hrLt : (splitIdx (ψ.vertices.map block) p).2 < 3 := by
        have := (splitIdx_lt (ψ.vertices.map block) p hp).2
        rw [hBsGet _ hkp, hBlkB hB] at this; exact this
      have hInfo := hVisitInt p hp hkp hB
      have hrNe1 : (splitIdx (ψ.vertices.map block) p).2 ≠ 1 := fun h1 ↦ by
        rw [hInfo.2.2.1 h1] at hvp; cases hvp
      rcases (show (splitIdx (ψ.vertices.map block) p).2 = 0 ∨
          (splitIdx (ψ.vertices.map block) p).2 = 2 by omega) with hr0 | hr2
      · exact (hBndGet (r := 0) hp hkp hB (Prod.ext rfl hr0)).1 rfl
      · exact (hBndGet (r := 2) hp hkp hB (Prod.ext rfl hr2)).2.2 rfl
    · have hInfo1 := hVisitInt j₁ hj₁ hk₁ hB
      have hB2 : ψ.vertices[(splitIdx (ψ.vertices.map block) j₂).1]'hk₂ ∈ G₀.boundary := by
        have hV : ψ.vertices[(splitIdx (ψ.vertices.map block) j₂).1]'hk₂ =
            ψ.vertices[(splitIdx (ψ.vertices.map block) j₁).1]'hk₁ := by
          congr 1; exact hkEq.symm
        exact hV ▸ hB
      have hInfo2 := hVisitInt j₂ hj₂ hk₂ hB2
      have hLt1 : (splitIdx (ψ.vertices.map block) j₁).2 < 3 := by
        have := (splitIdx_lt (ψ.vertices.map block) j₁ hj₁).2
        rw [hBsGet _ hk₁, hBlkB hB] at this; exact this
      have hLt2 : (splitIdx (ψ.vertices.map block) j₂).2 < 3 := by
        have := (splitIdx_lt (ψ.vertices.map block) j₂ hj₂).2
        rw [hBsGet _ hk₂, hBlkB hB2] at this; exact this
      have hr1 : (splitIdx (ψ.vertices.map block) j₁).2 = 0 ∨
          (splitIdx (ψ.vertices.map block) j₁).2 = 2 := by
        by_contra h1; have : (splitIdx (ψ.vertices.map block) j₁).2 = 1 := by omega
        rw [hInfo1.2.2.1 this] at hv1; cases hv1
      have hr2 : (splitIdx (ψ.vertices.map block) j₂).2 = 0 ∨
          (splitIdx (ψ.vertices.map block) j₂).2 = 2 := by
        by_contra h2; have : (splitIdx (ψ.vertices.map block) j₂).2 = 1 := by omega
        rw [hInfo2.2.2.1 this] at hv2; cases hv2
      rcases hr1 with r1z | r1t <;> rcases hr2 with r2z | r2t <;> try omega
      have hs1 : s₁ = .down := Option.some.inj (hInfo1.2.2.2 r1t ▸ hv1).symm
      have hs2 : s₂ = .up := Option.some.inj (hInfo2.2.1 r2z ▸ hv2).symm
      subst hs1 hs2; simp [VisitKind.le_iff_rank_le] at hle'
  · rcases List.mem_flatten.mp hw with ⟨b, hb, hwb'⟩
    rcases List.mem_map.mp hb with ⟨v, hvMem, rfl⟩
    dsimp only [block] at hwb'
    split_ifs at hwb' with hvB
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hwb'
      rcases hwb' with rfl | rfl | rfl
      · exact absurd hwb (G₁.not_mem_boundary_iff_mem_interior.mpr (hStep v hvB).1)
      · exact ⟨v, hvMem, hvB, rfl⟩
      · exact absurd hwb (G₁.not_mem_boundary_iff_mem_interior.mpr (hStep v hvB).1)
    · simp only [List.mem_singleton] at hwb'
      subst hwb'
      obtain ⟨u, hu⟩ := G₀.not_mem_boundary_iff_mem_interior.mp hvB
      exact absurd hwb (G₁.not_mem_boundary_iff_mem_interior.mpr ⟨lift u, (hAdj v u).mpr hu⟩)

/-- Expands a `ToomCycle` at depth $n$ across a Bob-move boundary layer, replacing each boundary
vertex `v` by `[lift v, b₀ v, lift v, b₁ v, lift v]`. -/
theorem expandBob_weakToomCycle {V₀ V₁ : Type*} {G₀ : GameGraph V₀} [IsGameGraph G₀]
    {bc₀ : V₀ → ℕ × ℕ} {G₁ : GameGraph V₁} {bc₁ : V₁ → ℕ × ℕ} [IsGameGraph G₁]
    (lift b₀ b₁ : V₀ → V₁) (hLiftInj : Function.Injective lift)
    (hAdj : ∀ u w : V₀, G₁.graph.Adj (lift u) (lift w) ↔ G₀.graph.Adj u w)
    (hTurn : ∀ u : V₀, G₁.turn (lift u) = G₀.turn u)
    (hBC : ∀ u : V₀, bc₁ (lift u) = bc₀ u)
    (hRoot : lift G₀.root = G₁.root)
    (hPrevTurn : ∀ {u v : V₀}, v ∈ G₀.boundary → G₀.graph.Adj u v → G₀.turn u = .alice)
    (hStep : ∀ v ∈ G₀.boundary, lift v ∈ G₁.interior ∧ G₁.turn (lift v) = .bob ∧
      b₀ v ∈ G₁.boundary ∧ b₁ v ∈ G₁.boundary ∧
      G₁.graph.Adj (lift v) (b₀ v) ∧ G₁.graph.Adj (lift v) (b₁ v) ∧
      bc₁ (b₀ v) = gridStep (bc₀ v) 0 ∧ bc₁ (b₁ v) ≠ gridStep (bc₀ v) 0)
    (ψ : ToomCycle G₀ bc₀) :
    let block : V₀ → List V₁ := fun v ↦
      @ite (List V₁) (v ∈ G₀.boundary) (Classical.propDecidable _)
        [lift v, b₀ v, lift v, b₁ v, lift v] [lift v]
    let ψ' : List V₁ := (ψ.vertices.map block).flatten
    IsWeakToomCycle G₁ bc₁ ψ' ∧
      ∀ w ∈ ψ', w ∈ G₁.boundary → ∃ v ∈ ψ.vertices, v ∈ G₀.boundary ∧ (w = b₀ v ∨ w = b₁ v) := by
  classical
  intro block
  change IsWeakToomCycle G₁ bc₁ (ψ.vertices.map block).flatten ∧
    ∀ w ∈ (ψ.vertices.map block).flatten, w ∈ G₁.boundary →
      ∃ v ∈ ψ.vertices, v ∈ G₀.boundary ∧ (w = b₀ v ∨ w = b₁ v)
  have hLenGe₀ : 3 ≤ ψ.vertices.length := ψ.isToomCycle.len_ge
  have hBsLen : (ψ.vertices.map block).length = ψ.vertices.length := List.length_map _
  have hBsGet : ∀ (k : ℕ) (hk : k < ψ.vertices.length),
      (ψ.vertices.map block)[k]'(by omega) = block (ψ.vertices[k]) :=
    fun k hk ↦ List.getElem_map ..
  have hBlkB : ∀ {v : V₀}, v ∈ G₀.boundary →
      block v = [lift v, b₀ v, lift v, b₁ v, lift v] :=
    fun hv ↦ by dsimp only [block]; split_ifs; rfl
  have hBlkNB : ∀ {v : V₀}, v ∉ G₀.boundary → block v = [lift v] :=
    fun hv ↦ by dsimp only [block]; split_ifs; rfl
  have hPos : ∀ v : V₀, 0 < (block v).length := fun v ↦ by
    by_cases hv : v ∈ G₀.boundary <;> simp [hBlkB, hBlkNB, hv]
  have hBlockFirst : ∀ (v : V₀) (_ : 0 < (block v).length), (block v)[0] = lift v := fun v _ ↦ by
    by_cases hv : v ∈ G₀.boundary
    · simp only [hBlkB hv, List.getElem_cons_zero]
    · simp only [hBlkNB hv, List.getElem_cons_zero]
  have hBlockLast : ∀ (v : V₀) (_ : (block v).length - 1 < (block v).length),
      (block v)[(block v).length - 1] = lift v := fun v _ ↦ by
    by_cases hv : v ∈ G₀.boundary
    · simp only [hBlkB hv, List.length_cons, List.length_nil]; rfl
    · simp only [hBlkNB hv, List.length_cons, List.length_nil]; rfl
  have hNotB : ∀ v ∉ G₀.boundary, block v = [lift v] := fun v hv ↦ hBlkNB hv
  have hRootNotB₀ : G₀.root ∉ G₀.boundary :=
    G₀.not_mem_boundary_iff_mem_interior.mpr ψ.isToomCycle.root_interior
  have hFirstLen : (block (ψ.vertices[0]'(by omega))).length = 1 := by
    rw [hBlkNB (ψ.isToomCycle.head_eq (by omega) ▸ hRootNotB₀)]; rfl
  have hLastNotB : ψ.vertices[ψ.vertices.length - 1]'(by omega) ∉ G₀.boundary := by
    rw [ψ.isToomCycle.last_eq (by omega)]; exact hRootNotB₀
  have hLenGe : 3 ≤ (ψ.vertices.map block).flatten.length :=
    block_len_ge_three ψ.vertices hLenGe₀ block hPos hFirstLen
  have hBndGet : ∀ {p k r : ℕ} (hp : p < (ψ.vertices.map block).flatten.length)
      (hk : k < ψ.vertices.length) (hb : ψ.vertices[k]'hk ∈ G₀.boundary)
      (hS : splitIdx (ψ.vertices.map block) p = (k, r)),
      (r = 0 → (ψ.vertices.map block).flatten[p]'hp = lift (ψ.vertices[k]'hk)) ∧
      (r = 1 → (ψ.vertices.map block).flatten[p]'hp = b₀ (ψ.vertices[k]'hk)) ∧
      (r = 2 → (ψ.vertices.map block).flatten[p]'hp = lift (ψ.vertices[k]'hk)) ∧
      (r = 3 → (ψ.vertices.map block).flatten[p]'hp = b₁ (ψ.vertices[k]'hk)) ∧
      (r = 4 → (ψ.vertices.map block).flatten[p]'hp = lift (ψ.vertices[k]'hk)) := by
    intro p k r hp hk hb hS
    have hBlkEq := hBlkB hb
    have hL5 : (block (ψ.vertices[k]'hk)).length = 5 := by rw [hBlkEq]; rfl
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro hr <;> subst hr <;>
      · rw [block_getElem_eq ψ.vertices block hp hS hk (by rw [hL5]; omega)]
        simp only [hBlkEq, List.getElem_cons_succ, List.getElem_cons_zero]
  have hIntraStep : ∀ (k : ℕ) (hk : k + 1 < ψ.vertices.length)
      (hb : ψ.vertices[k]'(by omega) ∈ G₀.boundary)
      (j : ℕ) (hj : j + 1 < (ψ.vertices.map block).flatten.length),
      (splitIdx (ψ.vertices.map block) j = (k, 0) →
        walkStep G₁ bc₁ (ψ.vertices.map block).flatten j = .ru) ∧
      (splitIdx (ψ.vertices.map block) j = (k, 1) →
        walkStep G₁ bc₁ (ψ.vertices.map block).flatten j = .ld) ∧
      (splitIdx (ψ.vertices.map block) j = (k, 2) →
        walkStep G₁ bc₁ (ψ.vertices.map block).flatten j = .lu) ∧
      (splitIdx (ψ.vertices.map block) j = (k, 3) →
        walkStep G₁ bc₁ (ψ.vertices.map block).flatten j = .rd) := by
    intro k hk hb j hj
    obtain ⟨_, hTurnB, _, _, hAdj0, hAdj1, hBc0, hBc1⟩ := hStep _ hb
    have hkB := hBsGet k (by omega)
    have hBlkLen5 : (block (ψ.vertices[k]'(by omega))).length = 5 := by rw [hBlkB hb]; rfl
    have hSucc : ∀ r : ℕ, r < 4 → splitIdx (ψ.vertices.map block) j = (k, r) →
        splitIdx (ψ.vertices.map block) (j + 1) = (k, r + 1) := fun r hr hS ↦ by
      refine splitIdx_succ_of_lt (ψ.vertices.map block) (by omega) hS (by omega) ?_
      rw [hkB, hBlkLen5]; omega
    refine ⟨fun hS0 ↦ ?_, fun hS1 ↦ ?_, fun hS2 ↦ ?_, fun hS3 ↦ ?_⟩
    · have hV1 := (hBndGet (by omega) (by omega) hb hS0).1 rfl
      have hV2 := (hBndGet hj (by omega) hb (hSucc 0 (by omega) hS0)).2.1 rfl
      refine walkStep_eq_of_toomStepOfEdge G₁ bc₁ hj ?_
      rw [hV1, hV2]; exact toomStepOfEdge_of_adj_bob_zero hAdj0 hTurnB (hBC _ ▸ hBc0)
    · have hV1 := (hBndGet (by omega) (by omega) hb hS1).2.1 rfl
      have hV2 := (hBndGet hj (by omega) hb (hSucc 1 (by omega) hS1)).2.2.1 rfl
      refine walkStep_eq_of_toomStepOfEdge G₁ bc₁ hj ?_
      rw [hV1, hV2]; exact toomStepOfEdge_of_rev_bob_zero hAdj0 hTurnB (hBC _ ▸ hBc0)
    · have hV1 := (hBndGet (by omega) (by omega) hb hS2).2.2.1 rfl
      have hV2 := (hBndGet hj (by omega) hb (hSucc 2 (by omega) hS2)).2.2.2.1 rfl
      refine walkStep_eq_of_toomStepOfEdge G₁ bc₁ hj ?_
      rw [hV1, hV2]; exact toomStepOfEdge_of_adj_bob_one hAdj1 hTurnB (hBC _ ▸ hBc1)
    · have hV1 := (hBndGet (by omega) (by omega) hb hS3).2.2.2.1 rfl
      have hV2 := (hBndGet hj (by omega) hb (hSucc 3 (by omega) hS3)).2.2.2.2 rfl
      refine walkStep_eq_of_toomStepOfEdge G₁ bc₁ hj ?_
      rw [hV1, hV2]; exact toomStepOfEdge_of_rev_bob_one hAdj1 hTurnB (hBC _ ▸ hBc1)
  have hVisitInt : ∀ (j : ℕ) (hj : j < (ψ.vertices.map block).flatten.length)
      (hk : (splitIdx (ψ.vertices.map block) j).1 < ψ.vertices.length),
      ψ.vertices[(splitIdx (ψ.vertices.map block) j).1]'hk ∈ G₀.boundary →
      (0 < (splitIdx (ψ.vertices.map block) j).1 ∧
        (splitIdx (ψ.vertices.map block) j).1 + 1 < ψ.vertices.length) ∧
      ((splitIdx (ψ.vertices.map block) j).2 = 0 →
        visitKindAt G₁ bc₁ (ψ.vertices.map block).flatten j = some .up) ∧
      ((splitIdx (ψ.vertices.map block) j).2 = 1 →
        visitKindAt G₁ bc₁ (ψ.vertices.map block).flatten j = none) ∧
      ((splitIdx (ψ.vertices.map block) j).2 = 2 →
        visitKindAt G₁ bc₁ (ψ.vertices.map block).flatten j = some .circ) ∧
      ((splitIdx (ψ.vertices.map block) j).2 = 3 →
        visitKindAt G₁ bc₁ (ψ.vertices.map block).flatten j = none) ∧
      ((splitIdx (ψ.vertices.map block) j).2 = 4 →
        visitKindAt G₁ bc₁ (ψ.vertices.map block).flatten j = some .down) := by
    intro j hj hk hB
    obtain ⟨hk0, hkLast, hjPos, hjLt⟩ :=
      block_bnd_idx_bounds ψ.isToomCycle.toIsWeakToomCycle block hPos hj hk hB
    have hkB := hBsGet (splitIdx (ψ.vertices.map block) j).1 hk
    have hLen5 : ((ψ.vertices.map block)[(splitIdx (ψ.vertices.map block) j).1]'(by omega)).length
        = 5 := by rw [hkB, hBlkB hB]; rfl
    refine ⟨⟨hk0, hkLast⟩, fun hr0 ↦ ?_, fun hr1 ↦ ?_, fun hr2 ↦ ?_, fun hr3 ↦ ?_,
      fun hr4 ↦ ?_⟩
    · have ⟨_, hkPred, hrPred⟩ :=
        block_predSplit_zero ψ.vertices (by omega) block hPos hjPos hj hr0
      have hPrev := block_inter_getElem lift hAdj hTurn hBC ψ.isToomCycle.toIsWeakToomCycle
        block hPos hBlockFirst hBlockLast (j := j - 1) (by omega) hrPred
      have hPrevStep :
          walkStep G₁ bc₁ (ψ.vertices.map block).flatten (j - 1) =
            walkStep G₀ bc₀ ψ.vertices ((splitIdx (ψ.vertices.map block) j).1 - 1) := by
        rw [hPrev.2.2.2, hkPred]
      have hCurr := (hIntraStep _ hkLast hB j hjLt).1 (Prod.ext rfl hr0)
      rw [visitKindAt_interior_eq_some_up_iff G₁ bc₁ hjPos hjLt, hPrevStep, hCurr,
        stepBndPrev_of_turn ψ hPrevTurn hk0 hkLast hB]
      exact ⟨rfl, rfl⟩
    · have hPred := block_predSplit_pos ψ.vertices (by omega) block hPos hjPos hj (by omega)
      have hPrevEq : splitIdx (ψ.vertices.map block) (j - 1) =
          ((splitIdx (ψ.vertices.map block) j).1, 0) := by rw [hPred, hr1]
      have hPrev := (hIntraStep _ hkLast hB (j - 1) (by omega)).1 hPrevEq
      have hCurr := (hIntraStep _ hkLast hB j hjLt).2.1 (Prod.ext rfl hr1)
      rw [visitKindAt_interior_eq_none_iff G₁ bc₁ hjPos hjLt, hPrev, hCurr]
      exact ⟨rfl, rfl⟩
    · have hPred := block_predSplit_pos ψ.vertices (by omega) block hPos hjPos hj (by omega)
      have hPrevEq : splitIdx (ψ.vertices.map block) (j - 1) =
          ((splitIdx (ψ.vertices.map block) j).1, 1) := by rw [hPred, hr2]
      have hPrev := (hIntraStep _ hkLast hB (j - 1) (by omega)).2.1 hPrevEq
      have hCurr := (hIntraStep _ hkLast hB j hjLt).2.2.1 (Prod.ext rfl hr2)
      rw [visitKindAt_interior_eq_some_circ_iff G₁ bc₁ hjPos hjLt, hPrev, hCurr]
      exact ⟨rfl, rfl⟩
    · have hPred := block_predSplit_pos ψ.vertices (by omega) block hPos hjPos hj (by omega)
      have hPrevEq : splitIdx (ψ.vertices.map block) (j - 1) =
          ((splitIdx (ψ.vertices.map block) j).1, 2) := by rw [hPred, hr3]
      have hPrev := (hIntraStep _ hkLast hB (j - 1) (by omega)).2.2.1 hPrevEq
      have hCurr := (hIntraStep _ hkLast hB j hjLt).2.2.2 (Prod.ext rfl hr3)
      rw [visitKindAt_interior_eq_none_iff G₁ bc₁ hjPos hjLt, hPrev, hCurr]
      exact ⟨rfl, rfl⟩
    · have hPred := block_predSplit_pos ψ.vertices (by omega) block hPos hjPos hj (by omega)
      have hPrevEq : splitIdx (ψ.vertices.map block) (j - 1) =
          ((splitIdx (ψ.vertices.map block) j).1, 3) := by rw [hPred, hr4]
      have hPrev := (hIntraStep _ hkLast hB (j - 1) (by omega)).2.2.2 hPrevEq
      have hCurr := (block_inter_getElem lift hAdj hTurn hBC ψ.isToomCycle.toIsWeakToomCycle
        block hPos hBlockFirst hBlockLast hjLt (by rw [hr4, hLen5])).2.2.2
      rw [visitKindAt_interior_eq_some_down_iff G₁ bc₁ hjPos hjLt, hPrev, hCurr,
        stepBndNext_of_turn ψ hPrevTurn hk0 hkLast hB]
      exact ⟨rfl, rfl⟩
  refine ⟨⟨hLenGe,
      fun h0 ↦ block_head_eq lift hRoot ψ.isToomCycle.toIsWeakToomCycle block hPos hBlockFirst h0,
      fun hL ↦ block_last_eq lift hRoot ψ.isToomCycle.toIsWeakToomCycle block hPos hBlockLast hL,
      fun j hj ↦ ?_, ?_, ?_, fun j hj0 hj ↦ ?_, ?_⟩, fun w hw hwb ↦ ?_⟩
  · have hLt := splitIdx_lt (ψ.vertices.map block) j (by omega)
    have hk : (splitIdx (ψ.vertices.map block) j).1 < ψ.vertices.length := by
      have := hLt.1; omega
    have hkB := hBsGet (splitIdx (ψ.vertices.map block) j).1 hk
    by_cases hrEq : (splitIdx (ψ.vertices.map block) j).2 + 1 =
        ((ψ.vertices.map block)[(splitIdx (ψ.vertices.map block) j).1]'hLt.1).length
    · have hInt := block_inter_getElem lift hAdj hTurn hBC ψ.isToomCycle.toIsWeakToomCycle
        block hPos hBlockFirst hBlockLast hj hrEq
      rw [hInt.2.1, hInt.2.2.1, toomStepOfEdge_lift lift hAdj hTurn hBC]
      exact ψ.isToomCycle.step_valid _ hInt.1
    · have hB : ψ.vertices[(splitIdx (ψ.vertices.map block) j).1]'hk ∈ G₀.boundary := by
        by_contra hNotB'
        have hLen1 :
            ((ψ.vertices.map block)[(splitIdx (ψ.vertices.map block) j).1]'hLt.1).length = 1 := by
          rw [hkB, hBlkNB hNotB']; rfl
        have := hLt.2; omega
      have hLen5 :
          ((ψ.vertices.map block)[(splitIdx (ψ.vertices.map block) j).1]'hLt.1).length = 5 := by
        rw [hkB, hBlkB hB]; rfl
      have hrLt : (splitIdx (ψ.vertices.map block) j).2 + 1 <
          ((ψ.vertices.map block)[(splitIdx (ψ.vertices.map block) j).1]'hLt.1).length := by
        have := hLt.2; omega
      have hSucc := splitIdx_succ_of_lt (ψ.vertices.map block) (by omega) rfl hLt.1 hrLt
      obtain ⟨_, hTurnB, _, _, hAdj0, hAdj1, hBc0, hBc1⟩ := hStep _ hB
      have hrCases : (splitIdx (ψ.vertices.map block) j).2 = 0 ∨
          (splitIdx (ψ.vertices.map block) j).2 = 1 ∨
          (splitIdx (ψ.vertices.map block) j).2 = 2 ∨
          (splitIdx (ψ.vertices.map block) j).2 = 3 := by have := hLt.2; omega
      rcases hrCases with hr0 | hr1 | hr2 | hr3
      · have hS0 : splitIdx (ψ.vertices.map block) j =
            ((splitIdx (ψ.vertices.map block) j).1, 0) := Prod.ext rfl hr0
        have hSc : splitIdx (ψ.vertices.map block) (j + 1) =
            ((splitIdx (ψ.vertices.map block) j).1, 1) := by rw [hSucc, hr0]
        rw [(hBndGet (by omega) hk hB hS0).1 rfl, (hBndGet hj hk hB hSc).2.1 rfl,
          toomStepOfEdge_of_adj_bob_zero hAdj0 hTurnB (hBC _ ▸ hBc0)]; rfl
      · have hS1 : splitIdx (ψ.vertices.map block) j =
            ((splitIdx (ψ.vertices.map block) j).1, 1) := Prod.ext rfl hr1
        have hSc : splitIdx (ψ.vertices.map block) (j + 1) =
            ((splitIdx (ψ.vertices.map block) j).1, 2) := by rw [hSucc, hr1]
        rw [(hBndGet (by omega) hk hB hS1).2.1 rfl, (hBndGet hj hk hB hSc).2.2.1 rfl,
          toomStepOfEdge_of_rev_bob_zero hAdj0 hTurnB (hBC _ ▸ hBc0)]; rfl
      · have hS2 : splitIdx (ψ.vertices.map block) j =
            ((splitIdx (ψ.vertices.map block) j).1, 2) := Prod.ext rfl hr2
        have hSc : splitIdx (ψ.vertices.map block) (j + 1) =
            ((splitIdx (ψ.vertices.map block) j).1, 3) := by rw [hSucc, hr2]
        rw [(hBndGet (by omega) hk hB hS2).2.2.1 rfl, (hBndGet hj hk hB hSc).2.2.2.1 rfl,
          toomStepOfEdge_of_adj_bob_one hAdj1 hTurnB (hBC _ ▸ hBc1)]; rfl
      · have hS3 : splitIdx (ψ.vertices.map block) j =
            ((splitIdx (ψ.vertices.map block) j).1, 3) := Prod.ext rfl hr3
        have hSc : splitIdx (ψ.vertices.map block) (j + 1) =
            ((splitIdx (ψ.vertices.map block) j).1, 4) := by rw [hSucc, hr3]
        rw [(hBndGet (by omega) hk hB hS3).2.2.2.1 rfl, (hBndGet hj hk hB hSc).2.2.2.2 rfl,
          toomStepOfEdge_of_rev_bob_one hAdj1 hTurnB (hBC _ ▸ hBc1)]; rfl
  · exact block_first_step lift hAdj hTurn hBC ψ.isToomCycle.toIsWeakToomCycle block hPos
      hBlockFirst hBlockLast hFirstLen
  · exact block_last_step lift hAdj hTurn hBC ψ.isToomCycle.toIsWeakToomCycle block hPos
      hBlockFirst hBlockLast hFirstLen (by rw [hBlkNB hLastNotB]; rfl)
  · have hLt := splitIdx_lt (ψ.vertices.map block) j (by omega)
    have hk : (splitIdx (ψ.vertices.map block) j).1 < ψ.vertices.length := by
      have := hLt.1; omega
    have hkB := hBsGet (splitIdx (ψ.vertices.map block) j).1 hk
    by_cases hB : ψ.vertices[(splitIdx (ψ.vertices.map block) j).1]'hk ∈ G₀.boundary
    · have hInfo := hVisitInt j (by omega) hk hB
      have hLen5 :
          ((ψ.vertices.map block)[(splitIdx (ψ.vertices.map block) j).1]'hLt.1).length = 5 := by
        rw [hkB, hBlkB hB]; rfl
      obtain ⟨hIntLift, _, hb0B, hb1B, _⟩ := hStep _ hB
      have hrCases : (splitIdx (ψ.vertices.map block) j).2 = 0 ∨
          (splitIdx (ψ.vertices.map block) j).2 = 1 ∨
          (splitIdx (ψ.vertices.map block) j).2 = 2 ∨
          (splitIdx (ψ.vertices.map block) j).2 = 3 ∨
          (splitIdx (ψ.vertices.map block) j).2 = 4 := by
        have := hLt.2; rw [hLen5] at this; omega
      rcases hrCases with hr0 | hr1 | hr2 | hr3 | hr4
      · have hS0 : splitIdx (ψ.vertices.map block) j =
            ((splitIdx (ψ.vertices.map block) j).1, 0) := Prod.ext rfl hr0
        have hVert := (hBndGet (by omega) hk hB hS0).1 rfl
        have ⟨_, hkPred, hrPred⟩ :=
          block_predSplit_zero ψ.vertices (by omega) block hPos hj0 (by omega) hr0
        have hPrev := (block_inter_getElem lift hAdj hTurn hBC ψ.isToomCycle.toIsWeakToomCycle
          block hPos hBlockFirst hBlockLast (j := j - 1) (by omega) hrPred).2.2.2
        rw [hkPred] at hPrev
        have hCurr := (hIntraStep _ hInfo.1.2 hB j hj).1 hS0
        refine ⟨fun _ ↦ ?_, fun hBad ↦ absurd hBad
          (G₁.not_mem_boundary_iff_mem_interior.mpr (hVert ▸ hIntLift))⟩
        rw [hPrev, hCurr, stepBndPrev_of_turn ψ hPrevTurn hInfo.1.1 hInfo.1.2 hB]; rfl
      · have hS1 : splitIdx (ψ.vertices.map block) j =
            ((splitIdx (ψ.vertices.map block) j).1, 1) := Prod.ext rfl hr1
        have hVert := (hBndGet (by omega) hk hB hS1).2.1 rfl
        have hPred := block_predSplit_pos ψ.vertices (by omega) block hPos hj0 (by omega) (by omega)
        have hPrev := (hIntraStep _ hInfo.1.2 hB (j - 1) (by omega)).1 (by rw [hPred, hr1])
        have hCurr := (hIntraStep _ hInfo.1.2 hB j hj).2.1 hS1
        refine ⟨fun hBad ↦ absurd (hVert ▸ hb0B)
          (G₁.not_mem_boundary_iff_mem_interior.mpr hBad), fun _ ↦ ?_⟩
        rw [hPrev, hCurr]; rfl
      · have hS2 : splitIdx (ψ.vertices.map block) j =
            ((splitIdx (ψ.vertices.map block) j).1, 2) := Prod.ext rfl hr2
        have hVert := (hBndGet (by omega) hk hB hS2).2.2.1 rfl
        have hPred := block_predSplit_pos ψ.vertices (by omega) block hPos hj0 (by omega) (by omega)
        have hPrev := (hIntraStep _ hInfo.1.2 hB (j - 1) (by omega)).2.1 (by rw [hPred, hr2])
        have hCurr := (hIntraStep _ hInfo.1.2 hB j hj).2.2.1 hS2
        refine ⟨fun _ ↦ ?_, fun hBad ↦ absurd hBad
          (G₁.not_mem_boundary_iff_mem_interior.mpr (hVert ▸ hIntLift))⟩
        rw [hPrev, hCurr]; rfl
      · have hS3 : splitIdx (ψ.vertices.map block) j =
            ((splitIdx (ψ.vertices.map block) j).1, 3) := Prod.ext rfl hr3
        have hVert := (hBndGet (by omega) hk hB hS3).2.2.2.1 rfl
        have hPred := block_predSplit_pos ψ.vertices (by omega) block hPos hj0 (by omega) (by omega)
        have hPrev := (hIntraStep _ hInfo.1.2 hB (j - 1) (by omega)).2.2.1 (by rw [hPred, hr3])
        have hCurr := (hIntraStep _ hInfo.1.2 hB j hj).2.2.2 hS3
        refine ⟨fun hBad ↦ absurd (hVert ▸ hb1B)
          (G₁.not_mem_boundary_iff_mem_interior.mpr hBad), fun _ ↦ ?_⟩
        rw [hPrev, hCurr]; rfl
      · have hS4 : splitIdx (ψ.vertices.map block) j =
            ((splitIdx (ψ.vertices.map block) j).1, 4) := Prod.ext rfl hr4
        have hVert := (hBndGet (by omega) hk hB hS4).2.2.2.2 rfl
        have hPred := block_predSplit_pos ψ.vertices (by omega) block hPos hj0 (by omega) (by omega)
        have hPrev := (hIntraStep _ hInfo.1.2 hB (j - 1) (by omega)).2.2.2 (by rw [hPred, hr4])
        have hCurr := (block_inter_getElem lift hAdj hTurn hBC ψ.isToomCycle.toIsWeakToomCycle
          block hPos hBlockFirst hBlockLast hj (by rw [hr4, hLen5])).2.2.2
        refine ⟨fun _ ↦ ?_, fun hBad ↦ absurd hBad
          (G₁.not_mem_boundary_iff_mem_interior.mpr (hVert ▸ hIntLift))⟩
        rw [hPrev, hCurr, stepBndNext_of_turn ψ hPrevTurn hInfo.1.1 hInfo.1.2 hB]; rfl
    · exact block_rules_not_boundary lift hAdj hTurn hBC ψ.isToomCycle.toIsWeakToomCycle
        block hPos hBlockFirst hBlockLast hNotB hj0 hj hk hB
  · intro i j hi hj si sj hvi hvj hle hVertEq
    refine block_visit_order lift hLiftInj hAdj hTurn hBC block hPos hBlockFirst hBlockLast hNotB
      (fun p hp sp hkp hB hvp ↦ ?_)
      (fun j₁ j₂ hj₁ hj₂ s₁ s₂ hk₁ hk₂ hB hkEq hv1 hv2 hle' ↦ ?_)
      hi hj hvi hvj hle hVertEq
    · have hrLt : (splitIdx (ψ.vertices.map block) p).2 < 5 := by
        have := (splitIdx_lt (ψ.vertices.map block) p hp).2
        rw [hBsGet _ hkp, hBlkB hB] at this; exact this
      have hInfo := hVisitInt p hp hkp hB
      have hrNe1 : (splitIdx (ψ.vertices.map block) p).2 ≠ 1 := fun h1 ↦ by
        rw [hInfo.2.2.1 h1] at hvp; cases hvp
      have hrNe3 : (splitIdx (ψ.vertices.map block) p).2 ≠ 3 := fun h3 ↦ by
        rw [hInfo.2.2.2.2.1 h3] at hvp; cases hvp
      rcases (show (splitIdx (ψ.vertices.map block) p).2 = 0 ∨
          (splitIdx (ψ.vertices.map block) p).2 = 2 ∨
          (splitIdx (ψ.vertices.map block) p).2 = 4 by omega) with hr0 | hr2 | hr4
      · exact (hBndGet (r := 0) hp hkp hB (Prod.ext rfl hr0)).1 rfl
      · exact (hBndGet (r := 2) hp hkp hB (Prod.ext rfl hr2)).2.2.1 rfl
      · exact (hBndGet (r := 4) hp hkp hB (Prod.ext rfl hr4)).2.2.2.2 rfl
    · have hInfo1 := hVisitInt j₁ hj₁ hk₁ hB
      have hB2 : ψ.vertices[(splitIdx (ψ.vertices.map block) j₂).1]'hk₂ ∈ G₀.boundary := by
        have hV : ψ.vertices[(splitIdx (ψ.vertices.map block) j₂).1]'hk₂ =
            ψ.vertices[(splitIdx (ψ.vertices.map block) j₁).1]'hk₁ := by
          congr 1; exact hkEq.symm
        exact hV ▸ hB
      have hInfo2 := hVisitInt j₂ hj₂ hk₂ hB2
      have hLt1 : (splitIdx (ψ.vertices.map block) j₁).2 < 5 := by
        have := (splitIdx_lt (ψ.vertices.map block) j₁ hj₁).2
        rw [hBsGet _ hk₁, hBlkB hB] at this; exact this
      have hLt2 : (splitIdx (ψ.vertices.map block) j₂).2 < 5 := by
        have := (splitIdx_lt (ψ.vertices.map block) j₂ hj₂).2
        rw [hBsGet _ hk₂, hBlkB hB2] at this; exact this
      have hr1 : (splitIdx (ψ.vertices.map block) j₁).2 = 0 ∨
          (splitIdx (ψ.vertices.map block) j₁).2 = 2 ∨
          (splitIdx (ψ.vertices.map block) j₁).2 = 4 := by
        by_contra h1
        have h13 : (splitIdx (ψ.vertices.map block) j₁).2 = 1 ∨
            (splitIdx (ψ.vertices.map block) j₁).2 = 3 := by omega
        rcases h13 with h1' | h3'
        · rw [hInfo1.2.2.1 h1'] at hv1; cases hv1
        · rw [hInfo1.2.2.2.2.1 h3'] at hv1; cases hv1
      have hr2 : (splitIdx (ψ.vertices.map block) j₂).2 = 0 ∨
          (splitIdx (ψ.vertices.map block) j₂).2 = 2 ∨
          (splitIdx (ψ.vertices.map block) j₂).2 = 4 := by
        by_contra h2
        have h23 : (splitIdx (ψ.vertices.map block) j₂).2 = 1 ∨
            (splitIdx (ψ.vertices.map block) j₂).2 = 3 := by omega
        rcases h23 with h1' | h3'
        · rw [hInfo2.2.2.1 h1'] at hv2; cases hv2
        · rw [hInfo2.2.2.2.2.1 h3'] at hv2; cases hv2
      rcases hr1 with r1z | r1t | r1f <;> rcases hr2 with r2z | r2t | r2f <;> try omega
      · have hs1 : s₁ = .circ := Option.some.inj (hInfo1.2.2.2.1 r1t ▸ hv1).symm
        have hs2 : s₂ = .up := Option.some.inj (hInfo2.2.1 r2z ▸ hv2).symm
        subst hs1 hs2; simp [VisitKind.le_iff_rank_le] at hle'
      · have hs1 : s₁ = .down := Option.some.inj (hInfo1.2.2.2.2.2 r1f ▸ hv1).symm
        have hs2 : s₂ = .up := Option.some.inj (hInfo2.2.1 r2z ▸ hv2).symm
        subst hs1 hs2; simp [VisitKind.le_iff_rank_le] at hle'
      · have hs1 : s₁ = .down := Option.some.inj (hInfo1.2.2.2.2.2 r1f ▸ hv1).symm
        have hs2 : s₂ = .circ := Option.some.inj (hInfo2.2.2.2.1 r2t ▸ hv2).symm
        subst hs1 hs2; simp [VisitKind.le_iff_rank_le] at hle'
  · rcases List.mem_flatten.mp hw with ⟨b, hb, hwb'⟩
    rcases List.mem_map.mp hb with ⟨v, hvMem, rfl⟩
    dsimp only [block] at hwb'
    split_ifs at hwb' with hvB
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hwb'
      rcases hwb' with rfl | rfl | rfl | rfl | rfl
      · exact absurd hwb (G₁.not_mem_boundary_iff_mem_interior.mpr (hStep v hvB).1)
      · exact ⟨v, hvMem, hvB, Or.inl rfl⟩
      · exact absurd hwb (G₁.not_mem_boundary_iff_mem_interior.mpr (hStep v hvB).1)
      · exact ⟨v, hvMem, hvB, Or.inr rfl⟩
      · exact absurd hwb (G₁.not_mem_boundary_iff_mem_interior.mpr (hStep v hvB).1)
    · simp only [List.mem_singleton] at hwb'
      subst hwb'
      obtain ⟨u, hu⟩ := G₀.not_mem_boundary_iff_mem_interior.mp hvB
      exact absurd hwb (G₁.not_mem_boundary_iff_mem_interior.mpr ⟨lift u, (hAdj v u).mpr hu⟩)

end DepthExpansion

end Papers.arxiv_2409_02660
