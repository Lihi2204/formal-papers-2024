module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zejun Huang and Zhenhua Lyu, "Extremal
   digraphs containing at most $t$ paths of length 2 with the same endpoints", arXiv:2406.16101
   (v1), https://arxiv.org/abs/2406.16101v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv-2406.16101/README.md.
-/

public import Papers.arxiv_2406_16101.Defs

/-!
# Lower-Bound Extremal Digraph Families for Parallel Two-Path-Free Digraphs

This module constructs the three explicit $P_{t+1, 2}$-free loopless digraph families $D_1, D_2,
D_3$ from Section 2 (`\label{lemma03}`) of Zejun Huang and Zhenhua Lyu, *Extremal digraphs
containing at most $t$ paths of length 2 with the same endpoints* (`arXiv:2406.16101v1`), proves
that each family is loopless, `multiTwoPath (t + 1)`-free, and attains exact arc count
`phiBound n t`, and deduces the sharp lower bound `phiBound n t ≤ extremalNumber n (multiTwoPath
(t + 1))`.

### Boundary note
In the source paper, the bound `n ≥ t + 6` is stated alongside the constructions
$D_1, D_2, D_3$, although the internal predecessor step in $D_2$ and $D_3$ uses `t ≤ u₂ =
⌊(n - t - 1) / 2⌋` (for $D_2$) and `t ≤ u₂ = ⌊(n - t) / 2⌋` (for $D_3$), which holds universally
across all parities whenever `3 * t + 1 ≤ n` (and in particular for `t = 2`, `8 ≤ n`, as well as
under `mainThreshold n t`).

## Main declarations

- `Papers.arxiv_2406_16101.D1Vertex`, `Papers.arxiv_2406_16101.lowerFamilyD1`,
  `Papers.arxiv_2406_16101.isLoopless_lowerFamilyD1`,
  `Papers.arxiv_2406_16101.isFree_multiTwoPath_lowerFamilyD1`,
  `Papers.arxiv_2406_16101.arcCount_lowerFamilyD1`
- `Papers.arxiv_2406_16101.D2Vertex`, `Papers.arxiv_2406_16101.lowerFamilyD2`,
  `Papers.arxiv_2406_16101.isLoopless_lowerFamilyD2`,
  `Papers.arxiv_2406_16101.isFree_multiTwoPath_lowerFamilyD2`,
  `Papers.arxiv_2406_16101.arcCount_lowerFamilyD2`
- `Papers.arxiv_2406_16101.D3Vertex`, `Papers.arxiv_2406_16101.lowerFamilyD3`,
  `Papers.arxiv_2406_16101.isLoopless_lowerFamilyD3`,
  `Papers.arxiv_2406_16101.isFree_multiTwoPath_lowerFamilyD3`,
  `Papers.arxiv_2406_16101.arcCount_lowerFamilyD3`
- `Papers.arxiv_2406_16101.phiBound_le_extremalNumber_of_ge`,
  `Papers.arxiv_2406_16101.phiBound_le_extremalNumber_of_two`,
  `Papers.arxiv_2406_16101.phiBound_le_extremalNumber_of_mainThreshold`

## Source correspondence

- `pk20240623.tex` (`arXiv:2406.16101v1`):
  - Section 2, Lemma 3 (`\label{lemma03}`, Eq. (2.2) `\label{equ666}`, lines 186–225), constructions
    $D_1, D_2, D_3$ and lower bound `ex(n, P_{t+1, 2}) ≥ \phi(n, t)`:
    `Papers.arxiv_2406_16101.lowerFamilyD1`, `Papers.arxiv_2406_16101.lowerFamilyD2`,
    `lowerFamilyD3`, `phiBound_le_extremalNumber_of_ge`,
    `Papers.arxiv_2406_16101.phiBound_le_extremalNumber_of_two`,
    `Papers.arxiv_2406_16101.phiBound_le_extremalNumber_of_mainThreshold`
    (see `Papers/arxiv_2406_16101/README.md` for the small-order boundary analysis).
-/

public section

open Digraph Finset

namespace Papers.arxiv_2406_16101

/-! ### Section 1: Cyclic Predecessor, Two-Cycle, and Sum-Partition Counting Helpers -/

section CombinatorialHelpers

private def cycPred (u t c i j : ℕ) : Prop :=
  ∃ s : Fin t, j = (i + s.val + c) % u

private instance (u t c i j : ℕ) : Decidable (cycPred u t c i j) :=
  inferInstanceAs (Decidable (∃ s : Fin t, j = (i + s.val + c) % u))

private lemma cycPred_inj_right {u t c i : ℕ} (htu : t ≤ u) :
    Function.Injective fun s : Fin t ↦ (⟨(i + s.val + c) % u,
      Nat.mod_lt _ (lt_of_lt_of_le (Nat.zero_lt_of_lt s.isLt) htu)⟩ : Fin u) := by
  intro s₁ s₂ h
  have hmod : (i + s₁.val + c) ≡ (i + s₂.val + c) [MOD u] :=
    congrArg Fin.val h
  have hmod1 : s₁.val + (i + c) ≡ s₂.val + (i + c) [MOD u] := by
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hmod
  have hmod2 : s₁.val ≡ s₂.val [MOD u] := Nat.ModEq.add_right_cancel' (i + c) hmod1
  have hval : s₁.val = s₂.val := by
    rw [Nat.ModEq, Nat.mod_eq_of_lt (lt_of_lt_of_le s₁.isLt htu),
      Nat.mod_eq_of_lt (lt_of_lt_of_le s₂.isLt htu)] at hmod2
    exact hmod2
  exact Fin.ext hval

private lemma card_filter_cycPred_right (u t c i : ℕ) (htu : t ≤ u) :
    #{j : Fin u | cycPred u t c i j.val} = t := by
  have hbij : #(Finset.univ : Finset (Fin t)) =
      #{j : Fin u | cycPred u t c i j.val} :=
    Finset.card_bij
      (fun (s : Fin t) _ ↦ (⟨(i + s.val + c) % u,
        Nat.mod_lt _ (lt_of_lt_of_le (Nat.zero_lt_of_lt s.isLt) htu)⟩ : Fin u))
      (fun s _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, rfl⟩)
      (fun _ _ _ _ h ↦ cycPred_inj_right htu h)
      (fun j hj ↦ by
        obtain ⟨s, hs⟩ := (Finset.mem_filter.mp hj).2
        exact ⟨s, Finset.mem_univ _, Fin.ext hs.symm⟩)
  rw [← hbij, Finset.card_univ, Fintype.card_fin]

private lemma cycPred_left_card_le (u₁ u₂ t c : ℕ) (hu : u₁ ≤ u₂) (j : Fin u₂) :
    #{i : Fin u₁ | cycPred u₂ t c i.val j.val} ≤ t := by
  classical
  let S := Finset.univ.filter fun i : Fin u₁ ↦ cycPred u₂ t c i.val j.val
  have hchoose : ∀ i ∈ S, ∃ s : Fin t, j.val = (i.val + s.val + c) % u₂ :=
    fun _ hi ↦ (Finset.mem_filter.mp hi).2
  let f : S → Fin t := fun i ↦ (hchoose i.1 i.2).choose
  have hinj : Function.Injective f := by
    intro i₁ i₂ hfeq
    have h₁ := (hchoose i₁.1 i₁.2).choose_spec
    have h₂ := (hchoose i₂.1 i₂.2).choose_spec
    have hs_eq : (hchoose i₁.1 i₁.2).choose = (hchoose i₂.1 i₂.2).choose := hfeq
    rw [hs_eq] at h₁
    have hm : (i₁.1.val + ((hchoose i₂.1 i₂.2).choose.val + c)) % u₂ =
        (i₂.1.val + ((hchoose i₂.1 i₂.2).choose.val + c)) % u₂ := by
      simpa [Nat.add_assoc] using h₁.symm.trans h₂
    have hmod' : i₁.1.val ≡ i₂.1.val [MOD u₂] :=
      Nat.ModEq.add_right_cancel' ((hchoose i₂.1 i₂.2).choose.val + c) hm
    have hval : i₁.1.val = i₂.1.val := by
      rw [Nat.ModEq, Nat.mod_eq_of_lt (lt_of_lt_of_le i₁.1.isLt hu),
        Nat.mod_eq_of_lt (lt_of_lt_of_le i₂.1.isLt hu)] at hmod'
      exact hmod'
    exact Subtype.ext (Fin.ext hval)
  calc
    #S = Fintype.card S := (Fintype.card_coe S).symm
    _ ≤ Fintype.card (Fin t) := Fintype.card_le_of_injective f hinj
    _ = t := Fintype.card_fin t

private lemma cycPred_left_card_zero_le {u₂ t : ℕ} (ht : 1 ≤ t) :
    #{i : Fin (u₂ - 1) | cycPred u₂ t 1 i.val 0} ≤ t - 1 := by
  classical
  let S := Finset.univ.filter fun i : Fin (u₂ - 1) ↦ cycPred u₂ t 1 i.val 0
  let T : Finset (Fin t) := Finset.univ.filter fun s : Fin t ↦ s.val ≠ 0
  have hTcard : #T = t - 1 := by
    have hs : T = Finset.univ \ ({⟨0, ht⟩} : Finset (Fin t)) := by
      ext s; simp [T, Fin.ext_iff]
    rw [hs, Finset.card_sdiff_of_subset (by simp), Finset.card_univ, Fintype.card_fin,
      Finset.card_singleton]
  have hchoose : ∀ i ∈ S, ∃ s : Fin t, 0 = (i.val + s.val + 1) % u₂ :=
    fun _ hi ↦ (Finset.mem_filter.mp hi).2
  let f : S → T := fun i ↦ ⟨(hchoose i.1 i.2).choose, by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro hs0
    have hspec := (hchoose i.1 i.2).choose_spec
    rw [hs0, add_zero] at hspec
    have hlt : i.1.val + 1 < u₂ := by omega
    rw [Nat.mod_eq_of_lt hlt] at hspec
    omega⟩
  have hinj : Function.Injective f := by
    intro i₁ i₂ hfeq
    have h₁ := (hchoose i₁.1 i₁.2).choose_spec
    have h₂ := (hchoose i₂.1 i₂.2).choose_spec
    have hs_eq : (hchoose i₁.1 i₁.2).choose = (hchoose i₂.1 i₂.2).choose :=
      congrArg Subtype.val hfeq
    rw [hs_eq] at h₁
    have hm : (i₁.1.val + ((hchoose i₂.1 i₂.2).choose.val + 1)) % u₂ =
        (i₂.1.val + ((hchoose i₂.1 i₂.2).choose.val + 1)) % u₂ := by
      simpa [Nat.add_assoc] using h₁.symm.trans h₂
    have hmod' : i₁.1.val ≡ i₂.1.val [MOD u₂] :=
      Nat.ModEq.add_right_cancel' ((hchoose i₂.1 i₂.2).choose.val + 1) hm
    have hval : i₁.1.val = i₂.1.val := by
      rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega : i₁.1.val < u₂),
        Nat.mod_eq_of_lt (by omega : i₂.1.val < u₂)] at hmod'
      exact hmod'
    exact Subtype.ext (Fin.ext hval)
  calc
    #S = Fintype.card S := (Fintype.card_coe S).symm
    _ ≤ Fintype.card T := Fintype.card_le_of_injective f hinj
    _ = #T := Fintype.card_coe T
    _ = t - 1 := hTcard

private def twoCycleIdx (k : ℕ) : ℕ :=
  if k % 2 = 0 then k + 1 else k - 1

private lemma twoCycleIdx_def (k : ℕ) :
    twoCycleIdx k = if k % 2 = 0 then k + 1 else k - 1 := rfl

private lemma twoCycleIdx_ne (k : ℕ) : twoCycleIdx k ≠ k := by
  rw [twoCycleIdx_def]; split_ifs <;> omega

private lemma twoCycleIdx_involutive (k : ℕ) : twoCycleIdx (twoCycleIdx k) = k := by
  rw [twoCycleIdx_def (twoCycleIdx k)]; rw [twoCycleIdx_def k]; split_ifs <;> omega

private lemma twoCycleIdx_lt {n : ℕ} (hn : n % 2 = 0) {k : ℕ} (hk : k < n) :
    twoCycleIdx k < n := by
  rw [twoCycleIdx_def]; split_ifs <;> omega

private lemma card_filter_twoCycleIdx {n : ℕ} (hn : n % 2 = 0) (i : Fin n) :
    #{j : Fin n | j.val = twoCycleIdx i.val} = 1 := by
  have hfilt : (Finset.univ.filter fun j : Fin n ↦ j.val = twoCycleIdx i.val) =
      {⟨twoCycleIdx i.val, twoCycleIdx_lt hn i.isLt⟩} := by
    ext j; simp [Fin.ext_iff]
  rw [hfilt, Finset.card_singleton]

private lemma card_filter_twoCycleIdx_left {n : ℕ} (hn : n % 2 = 0) (j : Fin n) :
    #{i : Fin n | j.val = twoCycleIdx i.val} = 1 := by
  have hfilt : (Finset.univ.filter fun i : Fin n ↦ j.val = twoCycleIdx i.val) =
      Finset.univ.filter fun i : Fin n ↦ i.val = twoCycleIdx j.val := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ by rw [h, twoCycleIdx_involutive], fun h ↦ by rw [h, twoCycleIdx_involutive]⟩
  rw [hfilt]
  exact card_filter_twoCycleIdx hn j

private lemma card_filter_twoCycleIdx_eq_le {n : ℕ} (p : Fin n → Prop) [DecidablePred p]
    {k : ℕ} (hp : ∀ i, p i → i.val = k) :
    #{i : Fin n | p i} ≤ 1 := by
  classical
  refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
  exact Fin.ext ((hp a (Finset.mem_filter.mp ha).2).trans (hp b (Finset.mem_filter.mp hb).2).symm)

private lemma card_filter_eq_card_sum4 {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Fintype δ] (p : α ⊕ β ⊕ γ ⊕ δ → Prop) [DecidablePred p] :
    #{w | p w} =
      #{a : α | p (.inl a)} + #{b : β | p (.inr (.inl b))} +
      #{c : γ | p (.inr (.inr (.inl c)))} + #{d : δ | p (.inr (.inr (.inr d)))} := by
  classical
  simp only [Finset.card_filter, Fintype.sum_sum_type]
  omega

private lemma card_filter_eq_card_sum6 {α β γ δ ε ζ : Type*} [Fintype α] [Fintype β]
    [Fintype γ] [Fintype δ] [Fintype ε] [Fintype ζ]
    (p : α ⊕ β ⊕ γ ⊕ δ ⊕ ε ⊕ ζ → Prop) [DecidablePred p] :
    #{w | p w} =
      #{a : α | p (.inl a)} + #{b : β | p (.inr (.inl b))} +
      #{c : γ | p (.inr (.inr (.inl c)))} + #{d : δ | p (.inr (.inr (.inr (.inl d))))} +
      #{e : ε | p (.inr (.inr (.inr (.inr (.inl e)))))} +
      #{f : ζ | p (.inr (.inr (.inr (.inr (.inr f)))))} := by
  classical
  simp only [Finset.card_filter, Fintype.sum_sum_type]
  omega

private lemma card_filter_false_eq_zero {α : Type*} [Fintype α] : #{_x : α | False} = 0 := by simp

private lemma card_filter_ne_two_le {α : Type*} [Fintype α] (a b : α) (hab : a ≠ b)
    (p : α → Prop) [DecidablePred p] (hp : ∀ x, p x → x ≠ a ∧ x ≠ b) :
    #{x : α | p x} ≤ Fintype.card α - 2 := by
  classical
  have hsub : (Finset.univ.filter p) ⊆ Finset.univ \ {a, b} := by
    intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hne := hp x hx
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, by simp [hne.1, hne.2]⟩
  calc #{x : α | p x} ≤ #(Finset.univ \ {a, b} : Finset α) := Finset.card_le_card hsub
    _ = Fintype.card α - 2 := by
      rw [Finset.card_sdiff_of_subset (by simp), Finset.card_univ, Finset.card_pair hab]

private lemma card_filter_eq_singleton_le {α : Type*} [Fintype α] (a : α) (p : α → Prop)
    [DecidablePred p] (hp : ∀ x, p x → x = a) : #{x : α | p x} ≤ 1 := by
  classical
  have hsub : (Finset.univ.filter p) ⊆ {a} := fun x hx ↦
    Finset.mem_singleton.mpr (hp x (Finset.mem_filter.mp hx).2)
  exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton a)

private lemma card_filter_ne_self_le {α : Type*} [Fintype α] (a : α)
    (p : α → Prop) [DecidablePred p] (hp : ∀ x, p x → x ≠ a) :
    #{x : α | p x} ≤ Fintype.card α - 1 := by
  classical
  have hsub : (Finset.univ.filter p) ⊆ Finset.univ \ {a} := by
    intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.notMem_singleton.mpr (hp x hx)⟩
  calc #{x : α | p x} ≤ #(Finset.univ \ {a} : Finset α) := Finset.card_le_card hsub
    _ = Fintype.card α - 1 := by
      rw [Finset.card_sdiff_of_subset (by simp), Finset.card_univ, Finset.card_singleton]

private lemma card_filter_ne_self_eq {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    #{x : α | x ≠ a} = Fintype.card α - 1 := by
  have hs : (Finset.univ.filter fun x : α ↦ x ≠ a) = Finset.univ \ {a} := by ext x; simp
  rw [hs, Finset.card_sdiff_of_subset (by simp), Finset.card_univ, Finset.card_singleton]

private lemma card_filter_true_eq {α : Type*} [Fintype α] : #{_x : α | True} = Fintype.card α := by
  simp

private lemma card_filter_unit_le (p : Unit → Prop) [DecidablePred p] :
    #{u : Unit | p u} ≤ 1 :=
  (Finset.card_filter_le Finset.univ p).trans_eq (by simp)

private lemma card_filter_fin_le {m : ℕ} (p : Fin m → Prop) [DecidablePred p] :
    #{c : Fin m | p c} ≤ m :=
  (Finset.card_filter_le Finset.univ p).trans_eq (Fintype.card_fin m)

private lemma card_filter_fin_ne_self_le {m : ℕ} (k₀ : Fin m) (p : Fin m → Prop)
    [DecidablePred p] (hp : ∀ c, p c → c ≠ k₀) :
    #{c : Fin m | p c} ≤ m - 1 := by
  simpa [Fintype.card_fin] using card_filter_ne_self_le k₀ p hp

private lemma card_filter_fin_ne_two_le {m : ℕ} (k₁ k₂ : Fin m) (hne : k₁ ≠ k₂)
    (p : Fin m → Prop) [DecidablePred p] (hp : ∀ c, p c → c ≠ k₁ ∧ c ≠ k₂) :
    #{c : Fin m | p c} ≤ m - 2 := by
  simpa [Fintype.card_fin] using card_filter_ne_two_le k₁ k₂ hne p hp

private lemma card_filter_eq_zero_of_not {α : Type*} [Fintype α] (p : α → Prop)
    [DecidablePred p] (hp : ∀ z, ¬ p z) :
    #{z : α | p z} ≤ 0 := by
  have hemp : (Finset.univ.filter p) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro z hz; exact hp z (Finset.mem_filter.mp hz).2
  rw [hemp, Finset.card_empty]

end CombinatorialHelpers

/-! ### Section 2: Extremal Family $D_1$ -/

section FamilyD1

/-- Vertex type `Fin u₁ ⊕ Fin u₂ ⊕ Fin t ⊕ Unit` of the extremal lower-bound family $D_1$,
partitioned into $U_1, U_2, U_3, U_4$. -/
abbrev D1Vertex (u₁ u₂ t : ℕ) : Type := Fin u₁ ⊕ Fin u₂ ⊕ Fin t ⊕ Unit

/-- Constructor for vertices in part $U_1$ of `D1Vertex`. -/
abbrev d1U1 {u₁ u₂ t : ℕ} (i : Fin u₁) : D1Vertex u₁ u₂ t := .inl i
/-- Constructor for vertices in part $U_2$ of `D1Vertex`. -/
abbrev d1U2 {u₁ u₂ t : ℕ} (j : Fin u₂) : D1Vertex u₁ u₂ t := .inr (.inl j)
/-- Constructor for vertices in part $U_3$ of `D1Vertex`. -/
abbrev d1U3 {u₁ u₂ t : ℕ} (k : Fin t) : D1Vertex u₁ u₂ t := .inr (.inr (.inl k))
/-- Constructor for the unique vertex in part $U_4$ of `D1Vertex`. -/
abbrev d1U4 {u₁ u₂ t : ℕ} : D1Vertex u₁ u₂ t := .inr (.inr (.inr ()))

/-- Cardinality of `D1Vertex u₁ u₂ t` equals `u₁ + u₂ + t + 1`. -/
theorem card_d1Vertex (u₁ u₂ t : ℕ) :
    Fintype.card (D1Vertex u₁ u₂ t) = u₁ + u₂ + t + 1 := by
  simp [D1Vertex]; omega

/-- Adjacency relation for the extremal digraph family $D_1$ with part sizes
`u₁ = ⌊(n - t) / 2⌋`, `u₂ = ⌊(n - t - 1) / 2⌋`, `t`, and `1`. -/
def lowerFamilyD1 (n t : ℕ) :
    Digraph (D1Vertex ((n - t) / 2) ((n - t - 1) / 2) t) where
  Adj x y :=
    match x, y with
    | .inl _, .inr _ => True
    | .inr (.inl j), .inl i =>
        i.val < (n - t - 1) / 2 ∧ cycPred ((n - t - 1) / 2) t 0 i.val j.val
    | .inr (.inr (.inl _)), .inl i => i.val = (n - t - 1) / 2
    | .inr (.inr (.inl _)), .inr (.inl _) => True
    | .inr (.inr (.inl k)), .inr (.inr (.inl k')) => k ≠ k'
    | .inr (.inr (.inl _)), .inr (.inr (.inr _)) => True
    | .inr (.inr (.inr _)), .inr (.inr (.inl _)) => True
    | _, _ => False

/-- Definitional unfolding of `Digraph.TwoPathTuran.lowerFamilyD1`. -/
lemma lowerFamilyD1_def (n t : ℕ) :
    lowerFamilyD1 n t =
      ⟨fun x y ↦
        match x, y with
        | .inl _, .inr _ => True
        | .inr (.inl j), .inl i =>
            i.val < (n - t - 1) / 2 ∧ ∃ s : Fin t, j.val = (i.val + s.val + 0) % ((n - t - 1) / 2)
        | .inr (.inr (.inl _)), .inl i => i.val = (n - t - 1) / 2
        | .inr (.inr (.inl _)), .inr (.inl _) => True
        | .inr (.inr (.inl k)), .inr (.inr (.inl k')) => k ≠ k'
        | .inr (.inr (.inl _)), .inr (.inr (.inr _)) => True
        | .inr (.inr (.inr _)), .inr (.inr (.inl _)) => True
        | _, _ => False⟩ := by
  ext x y; rcases x with i | j | k | ⟨⟩ <;> rcases y with i' | j' | k' | ⟨⟩ <;> rfl

/-- Explicit adjacency characterization of `Digraph.TwoPathTuran.lowerFamilyD1`. -/
@[simp, grind =] theorem lowerFamilyD1_adj_iff (n t : ℕ)
    (x y : D1Vertex ((n - t) / 2) ((n - t - 1) / 2) t) :
    (lowerFamilyD1 n t).Adj x y ↔
      match x, y with
      | .inl _, .inr _ => True
      | .inr (.inl j), .inl i =>
          i.val < (n - t - 1) / 2 ∧ ∃ s : Fin t, j.val = (i.val + s.val + 0) % ((n - t - 1) / 2)
      | .inr (.inr (.inl _)), .inl i => i.val = (n - t - 1) / 2
      | .inr (.inr (.inl _)), .inr (.inl _) => True
      | .inr (.inr (.inl k)), .inr (.inr (.inl k')) => k ≠ k'
      | .inr (.inr (.inl _)), .inr (.inr (.inr _)) => True
      | .inr (.inr (.inr _)), .inr (.inr (.inl _)) => True
      | _, _ => False := by
  rcases x with i | j | k | ⟨⟩ <;> rcases y with i' | j' | k' | ⟨⟩ <;> rfl

private instance (n t : ℕ) : DecidableRel (lowerFamilyD1 n t).Adj := by
  intro x y
  rcases x with i | j | k | ⟨⟩ <;> rcases y with i' | j' | k' | ⟨⟩ <;>
    dsimp [lowerFamilyD1] <;> infer_instance

private lemma d1_adj_u1_u1 {n t : ℕ} (i i' : Fin ((n - t) / 2)) :
    (lowerFamilyD1 n t).Adj (.inl i) (.inl i') ↔ False := .rfl
private lemma d1_adj_u2_u1 {n t : ℕ} (j : Fin ((n - t - 1) / 2))
    (i : Fin ((n - t) / 2)) :
    (lowerFamilyD1 n t).Adj (.inr (.inl j)) (.inl i) ↔
      i.val < (n - t - 1) / 2 ∧ cycPred ((n - t - 1) / 2) t 0 i.val j.val := .rfl
private lemma d1_adj_u2_u2 {n t : ℕ} (j j' : Fin ((n - t - 1) / 2)) :
    (lowerFamilyD1 n t).Adj (.inr (.inl j)) (.inr (.inl j')) ↔ False := .rfl
private lemma d1_adj_u2_u3 {n t : ℕ} (j : Fin ((n - t - 1) / 2)) (k : Fin t) :
    (lowerFamilyD1 n t).Adj (.inr (.inl j)) (.inr (.inr (.inl k))) ↔ False := .rfl
private lemma d1_adj_u2_u4 {n t : ℕ} (j : Fin ((n - t - 1) / 2)) (u : Unit) :
    (lowerFamilyD1 n t).Adj (.inr (.inl j)) (.inr (.inr (.inr u))) ↔ False := .rfl
private lemma d1_adj_u3_u1 {n t : ℕ} (k : Fin t) (i : Fin ((n - t) / 2)) :
    (lowerFamilyD1 n t).Adj (.inr (.inr (.inl k))) (.inl i) ↔ i.val = (n - t - 1) / 2 := .rfl
private lemma d1_adj_u4_u1 {n t : ℕ} (u : Unit) (i : Fin ((n - t) / 2)) :
    (lowerFamilyD1 n t).Adj (.inr (.inr (.inr u))) (.inl i) ↔ False := .rfl

/-- Every digraph in `lowerFamilyD1 n t` is loopless. -/
theorem isLoopless_lowerFamilyD1 (n t : ℕ) : (lowerFamilyD1 n t).IsLoopless := by
  intro x
  rcases x with i | j | k | ⟨⟩ <;> simp [lowerFamilyD1]

private lemma d1_out_u2_le {n t : ℕ} (ht : 1 ≤ t) (htu : t ≤ (n - t - 1) / 2)
    (j : Fin ((n - t - 1) / 2)) :
    #{y : D1Vertex ((n - t) / 2) ((n - t - 1) / 2) t | (lowerFamilyD1 n t).Adj (.inr (.inl j)) y}
      ≤ t := by
  let u₁ := (n - t) / 2
  let u₂ := (n - t - 1) / 2
  have hu2_pos : 0 < u₂ := lt_of_lt_of_le ht htu
  rw [card_filter_eq_card_sum4]
  simp only [d1_adj_u2_u1, d1_adj_u2_u2, d1_adj_u2_u3, d1_adj_u2_u4, card_filter_false_eq_zero,
    add_zero]
  let S : Finset (Fin u₁) :=
    Finset.univ.filter fun i ↦ i.val < u₂ ∧ cycPred u₂ t 0 i.val j.val
  let T : Finset (Fin u₂) := Finset.univ.filter fun i : Fin u₂ ↦ cycPred u₂ t 0 i.val j.val
  have hle : #S ≤ #T := by
    refine Finset.card_le_card_of_injOn
      (fun i ↦ if h : i.val < u₂ then ⟨i.val, h⟩ else ⟨0, hu2_pos⟩)
      (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ heq ↦ ?_)
    · have hi' : i.val < u₂ ∧ cycPred u₂ t 0 i.val j.val := (Finset.mem_filter.mp hi).2
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      simpa [hi'.1] using hi'.2
    · have h1 : i₁.val < u₂ := (Finset.mem_filter.mp hi₁).2.1
      have h2 : i₂.val < u₂ := (Finset.mem_filter.mp hi₂).2.1
      have hval : i₁.val = i₂.val := by
        have := congrArg Fin.val heq
        simpa [h1, h2] using this
      exact Fin.ext hval
  exact hle.trans (cycPred_left_card_le u₂ u₂ t 0 le_rfl j)

private lemma d1_in_u1_eq {n t : ℕ} (htu : t ≤ (n - t - 1) / 2)
    (i : Fin ((n - t) / 2)) :
    #{x : D1Vertex ((n - t) / 2) ((n - t - 1) / 2) t | (lowerFamilyD1 n t).Adj x (.inl i)} = t := by
  let u₁ := (n - t) / 2
  let u₂ := (n - t - 1) / 2
  rw [card_filter_eq_card_sum4]
  simp only [d1_adj_u1_u1, d1_adj_u2_u1, d1_adj_u3_u1, d1_adj_u4_u1,
    card_filter_false_eq_zero, zero_add, add_zero]
  by_cases hi : i.val < u₂
  · have h2 : #{j : Fin u₂ | i.val < u₂ ∧ cycPred u₂ t 0 i.val j.val} = t := by
      have heq : #{j : Fin u₂ | i.val < u₂ ∧ cycPred u₂ t 0 i.val j.val} =
          #{j : Fin u₂ | cycPred u₂ t 0 i.val j.val} := by
        congr 1; ext j; simp [hi]
      rw [heq]
      exact card_filter_cycPred_right u₂ t 0 i.val htu
    have h3 : #{_k : Fin t | i.val = u₂} = 0 := by
      have hemp : (Finset.univ.filter fun _k : Fin t ↦ i.val = u₂) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro _ hk
        have h := (Finset.mem_filter.mp hk).2
        omega
      rw [hemp, Finset.card_empty]
    change #{j : Fin u₂ | i.val < u₂ ∧ cycPred u₂ t 0 i.val j.val} +
        #{_k : Fin t | i.val = u₂} = t
    rw [h2, h3, add_zero]
  · have hieq : i.val = u₂ := by omega
    have h2 : #{j : Fin u₂ | i.val < u₂ ∧ cycPred u₂ t 0 i.val j.val} = 0 := by
      have hemp : (Finset.univ.filter fun j : Fin u₂ ↦
          i.val < u₂ ∧ cycPred u₂ t 0 i.val j.val) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro _ hj
        exact hi (Finset.mem_filter.mp hj).2.1
      rw [hemp, Finset.card_empty]
    have h3 : #{_k : Fin t | i.val = u₂} = t := by
      have hall : (Finset.univ.filter fun _k : Fin t ↦ i.val = u₂) = Finset.univ := by
        ext k; simp [hieq]
      rw [hall, Finset.card_univ, Fintype.card_fin]
    change #{j : Fin u₂ | i.val < u₂ ∧ cycPred u₂ t 0 i.val j.val} +
        #{_k : Fin t | i.val = u₂} = t
    rw [h2, h3, zero_add]

/-- For `2 ≤ t` and `t ≤ (n - t - 1) / 2`, `lowerFamilyD1 n t` is `multiTwoPath (t + 1)`-free. -/
theorem isFree_multiTwoPath_lowerFamilyD1 {n t : ℕ} (ht : 2 ≤ t) (htu : t ≤ (n - t - 1) / 2) :
    (multiTwoPath (t + 1)).IsFree (lowerFamilyD1 n t) := by
  rw [isFree_multiTwoPath_iff_card_filter (isLoopless_lowerFamilyD1 n t)]
  intro x y hne
  let u₁ := (n - t) / 2
  let u₂ := (n - t - 1) / 2
  suffices hle : #{w : D1Vertex u₁ u₂ t |
      (lowerFamilyD1 n t).Adj x w ∧ (lowerFamilyD1 n t).Adj w y} ≤ t by
    exact Nat.lt_succ_of_le hle
  have hle_out : ∀ {a b : D1Vertex u₁ u₂ t},
      #{w | (lowerFamilyD1 n t).Adj a w ∧ (lowerFamilyD1 n t).Adj w b} ≤
        #{w | (lowerFamilyD1 n t).Adj a w} :=
    fun {a b} ↦ Finset.card_le_card fun _ hw ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢; exact hw.1
  have hle_in : ∀ {a b : D1Vertex u₁ u₂ t},
      #{w | (lowerFamilyD1 n t).Adj a w ∧ (lowerFamilyD1 n t).Adj w b} ≤
        #{w | (lowerFamilyD1 n t).Adj w b} :=
    fun {a b} ↦ Finset.card_le_card fun _ hw ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢; exact hw.2
  have hle_u2 : ∀ j (b : D1Vertex u₁ u₂ t),
      #{w | (lowerFamilyD1 n t).Adj (.inr (.inl j)) w ∧ (lowerFamilyD1 n t).Adj w b} ≤ t :=
    fun j b ↦ hle_out.trans (d1_out_u2_le (by omega) htu j)
  have hle_u3_u1 : #{iw : Fin u₁ | iw.val = u₂} ≤ 1 := by
    by_cases hlt : u₂ < u₁
    · exact card_filter_eq_singleton_le ⟨u₂, hlt⟩ _ fun iw hiw ↦ Fin.ext hiw
    · have hemp : (Finset.univ.filter fun iw : Fin u₁ ↦ iw.val = u₂) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro iw hiw
        exact hlt ((Finset.mem_filter.mp hiw).2 ▸ iw.isLt)
      rw [hemp, Finset.card_empty]; omega
  rcases y with i' | j' | k' | ⟨⟩
  · exact hle_in.trans_eq (d1_in_u1_eq htu i')
  · rcases x with i | j | k | ⟨⟩
    · rw [card_filter_eq_card_sum4]; dsimp [lowerFamilyD1]; simp
    · exact hle_u2 j (.inr (.inl j'))
    · rw [card_filter_eq_card_sum4]
      dsimp [lowerFamilyD1]
      simp only [and_true, and_false, card_filter_false_eq_zero, add_zero]
      have h3 : #{c : Fin t | k ≠ c} ≤ t - 1 := by
        simpa [Fintype.card_fin] using
          card_filter_ne_self_le k (fun c : Fin t ↦ k ≠ c) fun _ hc ↦ hc.symm
      change #{a : Fin u₁ | a.val = u₂} + #{c : Fin t | k ≠ c} ≤ t
      exact (Nat.add_le_add hle_u3_u1 h3).trans (by omega)
    · rw [card_filter_eq_card_sum4]; dsimp [lowerFamilyD1]; simp
  · rcases x with i | j | k | ⟨⟩
    · rw [card_filter_eq_card_sum4]
      dsimp [lowerFamilyD1]; simp [card_filter_ne_self_eq]; omega
    · exact hle_u2 j (.inr (.inr (.inl k')))
    · have hk_ne : k ≠ k' := fun heq ↦ hne (congrArg d1U3 heq)
      rw [card_filter_eq_card_sum4]
      dsimp [lowerFamilyD1]
      simp only [and_true, and_false, card_filter_false_eq_zero, add_zero,
        card_filter_true_eq, Fintype.card_unit]
      have h3 : #{c : Fin t | k ≠ c ∧ c ≠ k'} ≤ t - 2 := by
        simpa [Fintype.card_fin] using
          card_filter_ne_two_le k k' hk_ne (fun c : Fin t ↦ k ≠ c ∧ c ≠ k')
            fun _ h ↦ ⟨h.1.symm, h.2⟩
      change #{a : Fin u₁ | a.val = u₂} + #{c : Fin t | k ≠ c ∧ c ≠ k'} + 1 ≤ t
      exact (Nat.add_le_add_right (Nat.add_le_add hle_u3_u1 h3) 1).trans (by omega)
    · rw [card_filter_eq_card_sum4]
      dsimp [lowerFamilyD1]; simp [card_filter_ne_self_eq]
  · rcases x with i | j | k | ⟨⟩
    · rw [card_filter_eq_card_sum4]; dsimp [lowerFamilyD1]; simp
    · exact hle_u2 j (.inr (.inr (.inr ())))
    · rw [card_filter_eq_card_sum4]
      dsimp [lowerFamilyD1]
      simp only [and_true, and_false, card_filter_false_eq_zero, add_zero]
      have h3 : #{c : Fin t | k ≠ c} ≤ t - 1 := by
        simpa [Fintype.card_fin] using
          card_filter_ne_self_le k (fun c : Fin t ↦ k ≠ c) fun _ hc ↦ hc.symm
      change #{a : Fin u₁ | a.val = u₂} + #{c : Fin t | k ≠ c} ≤ t
      exact (Nat.add_le_add hle_u3_u1 h3).trans (by omega)
    · exact (hne rfl).elim

/-- For `1 ≤ t`, `t ≤ n`, and `t ≤ (n - t - 1) / 2`, `lowerFamilyD1 n t` has `turanBoundG n t - 1`
arcs. -/
theorem arcCount_lowerFamilyD1 {n t : ℕ} (ht : 1 ≤ t) (htn : t ≤ n) (htu : t ≤ (n - t - 1) / 2) :
    (lowerFamilyD1 n t).arcCount = turanBoundG n t - 1 := by
  let u₁ := (n - t) / 2; let u₂ := (n - t - 1) / 2
  have hn_eq : u₁ + u₂ + t + 1 = n := by omega
  have hceil : u₂ + t + 1 = (n + t + 1) / 2 := by omega
  have hsum_in : (lowerFamilyD1 n t).arcCount =
      (∑ i : Fin u₁, (lowerFamilyD1 n t).inDegree (.inl i)) +
      (∑ j : Fin u₂, (lowerFamilyD1 n t).inDegree (.inr (.inl j))) +
      (∑ k : Fin t, (lowerFamilyD1 n t).inDegree (.inr (.inr (.inl k)))) +
      (lowerFamilyD1 n t).inDegree (.inr (.inr (.inr ()))) := by
    rw [← (lowerFamilyD1 n t).sum_inDegree_eq_arcCount, Fintype.sum_sum_type,
      Fintype.sum_sum_type, Fintype.sum_sum_type]
    have hunit : ∑ x : Unit, (lowerFamilyD1 n t).inDegree (.inr (.inr (.inr x))) =
        (lowerFamilyD1 n t).inDegree (.inr (.inr (.inr ()))) := by simp
    rw [hunit]; change _ + (_ + (_ + _)) = _; ring
  have hU1 : ∀ i : Fin u₁, (lowerFamilyD1 n t).inDegree (.inl i) = t := fun i ↦ by
    rw [(lowerFamilyD1 n t).inDegree_eq_card_filter]; exact d1_in_u1_eq htu i
  have hU2 : ∀ j : Fin u₂, (lowerFamilyD1 n t).inDegree (.inr (.inl j)) = u₁ + t := fun j ↦ by
    rw [(lowerFamilyD1 n t).inDegree_eq_card_filter, card_filter_eq_card_sum4]
    dsimp [lowerFamilyD1]; simp; rfl
  have hU3 : ∀ k : Fin t, (lowerFamilyD1 n t).inDegree (.inr (.inr (.inl k))) = u₁ + t := fun k ↦ by
    rw [(lowerFamilyD1 n t).inDegree_eq_card_filter, card_filter_eq_card_sum4]
    dsimp [lowerFamilyD1]; simp [card_filter_ne_self_eq]; omega
  have hU4 : (lowerFamilyD1 n t).inDegree (.inr (.inr (.inr ()))) = u₁ + t := by
    rw [(lowerFamilyD1 n t).inDegree_eq_card_filter, card_filter_eq_card_sum4]
    dsimp [lowerFamilyD1]; simp; rfl
  rw [hsum_in]
  simp only [Finset.sum_congr rfl fun i _ ↦ hU1 i, Finset.sum_congr rfl fun j _ ↦ hU2 j,
    Finset.sum_congr rfl fun k _ ↦ hU3 k, hU4, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  rw [turanBoundG_def, Nat.add_sub_cancel]
  change u₁ * t + u₂ * (u₁ + t) + t * (u₁ + t) + (u₁ + t) =
    (n + t + 1) / 2 * ((n - t) / 2) + t * n
  rw [← hceil, show (n - t) / 2 = u₁ from rfl, ← hn_eq]; ring

end FamilyD1

/-! ### Section 3: Extremal Family $D_2$ -/

section FamilyD2

/-- Vertex type `Fin u₁ ⊕ Fin u₂ ⊕ Fin (t - 2) ⊕ Unit ⊕ Unit ⊕ Fin 2` of the extremal lower-bound
family $D_2$, partitioned into $U_1, U_2, U_3, U_4, U_5, U_6$. -/
abbrev D2Vertex (u₁ u₂ t : ℕ) : Type :=
  Fin u₁ ⊕ Fin u₂ ⊕ Fin (t - 2) ⊕ Unit ⊕ Unit ⊕ Fin 2

/-- Constructor for vertices in part $U_1$ of `D2Vertex`. -/
abbrev d2U1 {u₁ u₂ t : ℕ} (i : Fin u₁) : D2Vertex u₁ u₂ t := .inl i
/-- Constructor for vertices in part $U_2$ of `D2Vertex`. -/
abbrev d2U2 {u₁ u₂ t : ℕ} (j : Fin u₂) : D2Vertex u₁ u₂ t := .inr (.inl j)
/-- Constructor for vertices in part $U_3$ of `D2Vertex`. -/
abbrev d2U3 {u₁ u₂ t : ℕ} (k : Fin (t - 2)) : D2Vertex u₁ u₂ t := .inr (.inr (.inl k))
/-- Constructor for the unique vertex in part $U_4$ of `D2Vertex`. -/
abbrev d2U4 {u₁ u₂ t : ℕ} : D2Vertex u₁ u₂ t := .inr (.inr (.inr (.inl ())))
/-- Constructor for the unique vertex in part $U_5$ of `D2Vertex`. -/
abbrev d2U5 {u₁ u₂ t : ℕ} : D2Vertex u₁ u₂ t := .inr (.inr (.inr (.inr (.inl ()))))
/-- Constructor for vertices in part $U_6$ of `D2Vertex`. -/
abbrev d2U6 {u₁ u₂ t : ℕ} (l : Fin 2) : D2Vertex u₁ u₂ t := .inr (.inr (.inr (.inr (.inr l))))

/-- For `2 ≤ t`, the cardinality of `D2Vertex u₁ u₂ t` equals `u₁ + u₂ + t + 2`. -/
theorem card_d2Vertex {u₁ u₂ t : ℕ} (ht : 2 ≤ t) :
    Fintype.card (D2Vertex u₁ u₂ t) = u₁ + u₂ + t + 2 := by
  simp only [D2Vertex, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
  omega

/-- Adjacency relation for the extremal digraph family $D_2$ with part sizes
`u₁ = ⌊(n - t) / 2⌋ - 1`, `u₂ = ⌊(n - t - 1) / 2⌋`, `t - 2`, `1`, `1`, and `2`. -/
def lowerFamilyD2 (n t : ℕ) :
    Digraph (D2Vertex ((n - t) / 2 - 1) ((n - t - 1) / 2) t) where
  Adj x y :=
    match x, y with
    | .inl i, .inl i' => i'.val = twoCycleIdx i.val
    | .inl _, .inr (.inl _) | .inl _, .inr (.inr (.inl _))
    | .inl _, .inr (.inr (.inr (.inr (.inr _)))) => True
    | .inr (.inl j), .inl i => cycPred ((n - t - 1) / 2) t 0 i.val j.val
    | .inr (.inl j), .inr (.inl j') => j'.val = twoCycleIdx j.val
    | .inr (.inr (.inl k)), .inr (.inr (.inl k')) => k ≠ k'
    | .inr (.inr (.inl _)), .inr _ => True
    | .inr (.inr (.inr (.inl _))), .inr (.inr (.inr (.inl _))) => False
    | .inr (.inr (.inr (.inl _))), .inr _ => True
    | .inr (.inr (.inr (.inr (.inl _)))), .inr (.inr (.inr (.inr (.inl _)))) => False
    | .inr (.inr (.inr (.inr (.inl _)))), .inr _ => True
    | .inr (.inr (.inr (.inr (.inr l)))), .inr (.inr (.inr (.inr (.inr l')))) => l ≠ l'
    | .inr (.inr (.inr (.inr (.inr _)))), .inr (.inr _) => True
    | _, _ => False

/-- Definitional unfolding of `Digraph.TwoPathTuran.lowerFamilyD2`. -/
lemma lowerFamilyD2_def (n t : ℕ) :
    lowerFamilyD2 n t =
      ⟨fun x y ↦
        match x, y with
        | .inl i, .inl i' => i'.val = if i.val % 2 = 0 then i.val + 1 else i.val - 1
        | .inl _, .inr (.inl _) | .inl _, .inr (.inr (.inl _))
        | .inl _, .inr (.inr (.inr (.inr (.inr _)))) => True
        | .inr (.inl j), .inl i => ∃ s : Fin t, j.val = (i.val + s.val + 0) % ((n - t - 1) / 2)
        | .inr (.inl j), .inr (.inl j') => j'.val = if j.val % 2 = 0 then j.val + 1 else j.val - 1
        | .inr (.inr (.inl k)), .inr (.inr (.inl k')) => k ≠ k'
        | .inr (.inr (.inl _)), .inr _ => True
        | .inr (.inr (.inr (.inl _))), .inr (.inr (.inr (.inl _))) => False
        | .inr (.inr (.inr (.inl _))), .inr _ => True
        | .inr (.inr (.inr (.inr (.inl _)))), .inr (.inr (.inr (.inr (.inl _)))) => False
        | .inr (.inr (.inr (.inr (.inl _)))), .inr _ => True
        | .inr (.inr (.inr (.inr (.inr l)))), .inr (.inr (.inr (.inr (.inr l')))) => l ≠ l'
        | .inr (.inr (.inr (.inr (.inr _)))), .inr (.inr _) => True
        | _, _ => False⟩ := by
  ext x y
  rcases x with i | j | k | ⟨⟩ | ⟨⟩ | l <;> rcases y with i' | j' | k' | ⟨⟩ | ⟨⟩ | l' <;> rfl

/-- Explicit adjacency characterization of `Digraph.TwoPathTuran.lowerFamilyD2`. -/
@[simp, grind =] theorem lowerFamilyD2_adj_iff (n t : ℕ)
    (x y : D2Vertex ((n - t) / 2 - 1) ((n - t - 1) / 2) t) :
    (lowerFamilyD2 n t).Adj x y ↔
      match x, y with
      | .inl i, .inl i' => i'.val = if i.val % 2 = 0 then i.val + 1 else i.val - 1
      | .inl _, .inr (.inl _) | .inl _, .inr (.inr (.inl _))
      | .inl _, .inr (.inr (.inr (.inr (.inr _)))) => True
      | .inr (.inl j), .inl i => ∃ s : Fin t, j.val = (i.val + s.val + 0) % ((n - t - 1) / 2)
      | .inr (.inl j), .inr (.inl j') => j'.val = if j.val % 2 = 0 then j.val + 1 else j.val - 1
      | .inr (.inr (.inl k)), .inr (.inr (.inl k')) => k ≠ k'
      | .inr (.inr (.inl _)), .inr _ => True
      | .inr (.inr (.inr (.inl _))), .inr (.inr (.inr (.inl _))) => False
      | .inr (.inr (.inr (.inl _))), .inr _ => True
      | .inr (.inr (.inr (.inr (.inl _)))), .inr (.inr (.inr (.inr (.inl _)))) => False
      | .inr (.inr (.inr (.inr (.inl _)))), .inr _ => True
      | .inr (.inr (.inr (.inr (.inr l)))), .inr (.inr (.inr (.inr (.inr l')))) => l ≠ l'
      | .inr (.inr (.inr (.inr (.inr _)))), .inr (.inr _) => True
      | _, _ => False := by
  rcases x with i | j | k | ⟨⟩ | ⟨⟩ | l <;> rcases y with i' | j' | k' | ⟨⟩ | ⟨⟩ | l' <;> rfl

private instance (n t : ℕ) : DecidableRel (lowerFamilyD2 n t).Adj := by
  intro x y
  rcases x with i | j | k | ⟨⟩ | ⟨⟩ | l <;> rcases y with i' | j' | k' | ⟨⟩ | ⟨⟩ | l' <;>
    dsimp [lowerFamilyD2] <;> infer_instance

private lemma d2_adj_u1_u1 {n t : ℕ} (i i' : Fin ((n - t) / 2 - 1)) :
    (lowerFamilyD2 n t).Adj (.inl i) (.inl i') ↔ i'.val = twoCycleIdx i.val := .rfl

/-- Every digraph in `lowerFamilyD2 n t` is loopless. -/
theorem isLoopless_lowerFamilyD2 (n t : ℕ) : (lowerFamilyD2 n t).IsLoopless := by
  intro x
  rcases x with i | j | k | ⟨⟩ | ⟨⟩ | l <;>
    dsimp [lowerFamilyD2] <;> simp [(twoCycleIdx_ne _).symm]

private lemma sum6_le_of_bounds {α β γ δ ε ζ : Type*} [Fintype α] [Fintype β]
    [Fintype γ] [Fintype δ] [Fintype ε] [Fintype ζ]
    (p : α ⊕ β ⊕ γ ⊕ δ ⊕ ε ⊕ ζ → Prop) [DecidablePred p]
    {b₁ b₂ b₃ b₄ b₅ b₆ B : ℕ}
    (h1 : #{a : α | p (.inl a)} ≤ b₁)
    (h2 : #{b : β | p (.inr (.inl b))} ≤ b₂)
    (h3 : #{c : γ | p (.inr (.inr (.inl c)))} ≤ b₃)
    (h4 : #{d : δ | p (.inr (.inr (.inr (.inl d))))} ≤ b₄)
    (h5 : #{e : ε | p (.inr (.inr (.inr (.inr (.inl e)))))} ≤ b₅)
    (h6 : #{f : ζ | p (.inr (.inr (.inr (.inr (.inr f)))))} ≤ b₆)
    (hs : b₁ + b₂ + b₃ + b₄ + b₅ + b₆ ≤ B) :
    #{w | p w} ≤ B := by
  rw [card_filter_eq_card_sum6]
  omega

private lemma d2_twoCycle_inter_empty {n : ℕ} {a b : Fin n} (hne : a ≠ b) :
    #{w : Fin n | w.val = twoCycleIdx a.val ∧ b.val = twoCycleIdx w.val} = 0 := by
  have hemp : (Finset.univ.filter fun w : Fin n ↦
      w.val = twoCycleIdx a.val ∧ b.val = twoCycleIdx w.val) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro w hw
    have h := (Finset.mem_filter.mp hw).2
    have h2 := h.2
    rw [h.1, twoCycleIdx_involutive] at h2
    exact hne (Fin.ext h2.symm)
  rw [hemp, Finset.card_empty]

private lemma card_twoStep_lowerFamilyD2_u2_left {n t : ℕ} (ht : 2 ≤ t)
    (j : Fin ((n - t - 1) / 2)) (b : D2Vertex ((n - t) / 2 - 1) ((n - t - 1) / 2) t)
    (hne : d2U2 j ≠ b) :
    #{w : D2Vertex ((n - t) / 2 - 1) ((n - t - 1) / 2) t |
      (lowerFamilyD2 n t).Adj (d2U2 j) w ∧ (lowerFamilyD2 n t).Adj w b} ≤ t := by
  let u₁ := (n - t) / 2 - 1
  let u₂ := (n - t - 1) / 2
  have hu12 : u₁ ≤ u₂ := by omega
  rcases b with i' | j' | k' | ⟨⟩ | ⟨⟩ | l'
  · refine sum6_le_of_bounds _ (b₁ := 1) (b₂ := 1) (b₃ := 0) (b₄ := 0) (b₅ := 0) (b₆ := 0)
      (card_filter_twoCycleIdx_eq_le (k := twoCycleIdx i'.val) _ fun a ha ↦ by
        have h := (d2_adj_u1_u1 a i').mp ha.2; rw [h, twoCycleIdx_involutive])
      (card_filter_twoCycleIdx_eq_le (k := twoCycleIdx j.val) _ fun c hc ↦ hc.1)
      (by dsimp [lowerFamilyD2]; simp) (by dsimp [lowerFamilyD2]; simp)
      (by dsimp [lowerFamilyD2]; simp) (by dsimp [lowerFamilyD2]; simp) (by omega)
  · have hjne : j ≠ j' := fun heq ↦ hne (congrArg d2U2 heq)
    refine sum6_le_of_bounds _ (b₁ := t) (b₂ := 0) (b₃ := 0) (b₄ := 0) (b₅ := 0) (b₆ := 0)
      ((Finset.card_le_card fun a ha ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢; exact ha.1).trans
        (cycPred_left_card_le u₁ u₂ t 0 hu12 j))
      (by
        have heq : #{b : Fin u₂ | (lowerFamilyD2 n t).Adj (d2U2 j) (.inr (.inl b)) ∧
            (lowerFamilyD2 n t).Adj (.inr (.inl b)) (.inr (.inl j'))} =
            #{b : Fin u₂ | b.val = twoCycleIdx j.val ∧ j'.val = twoCycleIdx b.val} := rfl
        rw [heq]; exact (d2_twoCycle_inter_empty hjne).le)
      (by dsimp [lowerFamilyD2]; simp) (by dsimp [lowerFamilyD2]; simp)
      (by dsimp [lowerFamilyD2]; simp) (by dsimp [lowerFamilyD2]; simp) (by omega)
  all_goals
    refine sum6_le_of_bounds _ (b₁ := t) (b₂ := 0) (b₃ := 0) (b₄ := 0) (b₅ := 0) (b₆ := 0)
      ((Finset.card_le_card fun a ha ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢; exact ha.1).trans
        (cycPred_left_card_le u₁ u₂ t 0 hu12 j))
      (by dsimp [lowerFamilyD2]; simp) (by dsimp [lowerFamilyD2]; simp)
      (by dsimp [lowerFamilyD2]; simp) (by dsimp [lowerFamilyD2]; simp)
      (by dsimp [lowerFamilyD2]; simp) (by omega)

private lemma card_twoStep_lowerFamilyD2_u1_right {n t : ℕ} (ht : 2 ≤ t)
    (htu : t ≤ (n - t - 1) / 2)
    (a : D2Vertex ((n - t) / 2 - 1) ((n - t - 1) / 2) t) (i' : Fin ((n - t) / 2 - 1))
    (hne : a ≠ d2U1 i') :
    #{w : D2Vertex ((n - t) / 2 - 1) ((n - t - 1) / 2) t |
      (lowerFamilyD2 n t).Adj a w ∧ (lowerFamilyD2 n t).Adj w (d2U1 i')} ≤ t := by
  let u₁ := (n - t) / 2 - 1
  let u₂ := (n - t - 1) / 2
  rcases a with i | j | k | ⟨⟩ | ⟨⟩ | l
  · have hine : i ≠ i' := fun heq ↦ hne (congrArg d2U1 heq)
    refine sum6_le_of_bounds _ (b₁ := 0) (b₂ := t) (b₃ := 0) (b₄ := 0) (b₅ := 0) (b₆ := 0)
      (by
        have heq : #{a : Fin u₁ | (lowerFamilyD2 n t).Adj (.inl i) (.inl a) ∧
            (lowerFamilyD2 n t).Adj (.inl a) (.inl i')} =
            #{a : Fin u₁ | a.val = twoCycleIdx i.val ∧ i'.val = twoCycleIdx a.val} := rfl
        rw [heq]; exact (d2_twoCycle_inter_empty hine).le)
      ((Finset.card_le_card fun b hb ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢; exact hb.2).trans_eq
        (card_filter_cycPred_right u₂ t 0 i'.val htu))
      (by dsimp [lowerFamilyD2]; simp) (by dsimp [lowerFamilyD2]; simp)
      (by dsimp [lowerFamilyD2]; simp) (by dsimp [lowerFamilyD2]; simp) (by omega)
  · exact card_twoStep_lowerFamilyD2_u2_left ht j (d2U1 i') hne
  all_goals
    refine sum6_le_of_bounds _ (b₁ := 0) (b₂ := t) (b₃ := 0) (b₄ := 0) (b₅ := 0) (b₆ := 0)
      (by dsimp [lowerFamilyD2]; simp)
      ((Finset.card_le_card fun b hb ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢; exact hb.2).trans_eq
        (card_filter_cycPred_right u₂ t 0 i'.val htu))
      (by dsimp [lowerFamilyD2]; simp) (by dsimp [lowerFamilyD2]; simp)
      (by dsimp [lowerFamilyD2]; simp) (by dsimp [lowerFamilyD2]; simp) (by omega)

private lemma card_twoStep_lowerFamilyD2_u2_u3_right {n t : ℕ} (ht : 2 ≤ t)
    (x : D2Vertex ((n - t) / 2 - 1) ((n - t - 1) / 2) t)
    (y : Fin ((n - t - 1) / 2) ⊕ Fin (t - 2))
    (hne : x ≠ match y with | .inl j' => d2U2 j' | .inr k' => d2U3 k') :
    #{w : D2Vertex ((n - t) / 2 - 1) ((n - t - 1) / 2) t |
      (lowerFamilyD2 n t).Adj x w ∧
      (lowerFamilyD2 n t).Adj w (match y with | .inl j' => d2U2 j' | .inr k' => d2U3 k')} ≤ t := by
  rcases y with j' | k'
  · rcases x with i | j | k | ⟨⟩ | ⟨⟩ | l
    · refine sum6_le_of_bounds _
        (card_filter_twoCycleIdx_eq_le (k := twoCycleIdx i.val) _ fun _ ha ↦ ha.1)
        (card_filter_twoCycleIdx_eq_le (k := twoCycleIdx j'.val) _ fun b hb ↦ by
          have h := hb.2; dsimp [lowerFamilyD2] at h; rw [h, twoCycleIdx_involutive])
        (card_filter_fin_le _) (card_filter_eq_zero_of_not _ fun _ h ↦ h.1)
        (card_filter_eq_zero_of_not _ fun _ h ↦ h.1)
        (card_filter_eq_zero_of_not _ fun _ h ↦ h.2) (by omega)
    · exact card_twoStep_lowerFamilyD2_u2_left ht j (d2U2 j') hne
    · refine sum6_le_of_bounds _
        (card_filter_eq_zero_of_not _ fun _ h ↦ h.1)
        (card_filter_twoCycleIdx_eq_le (k := twoCycleIdx j'.val) _ fun b hb ↦ by
          have h := hb.2; dsimp [lowerFamilyD2] at h; rw [h, twoCycleIdx_involutive])
        (card_filter_fin_ne_self_le k _ fun _ h ↦ h.1.symm)
        (card_filter_unit_le _) (card_filter_unit_le _)
        (card_filter_eq_zero_of_not _ fun _ h ↦ h.2) (by have := k.isLt; omega)
    · refine sum6_le_of_bounds _
        (card_filter_eq_zero_of_not _ fun _ h ↦ h.1)
        (card_filter_twoCycleIdx_eq_le (k := twoCycleIdx j'.val) _ fun b hb ↦ by
          have h := hb.2; dsimp [lowerFamilyD2] at h; rw [h, twoCycleIdx_involutive])
        (card_filter_fin_le _) (card_filter_eq_zero_of_not _ fun _ h ↦ h.1)
        (card_filter_unit_le _) (card_filter_eq_zero_of_not _ fun _ h ↦ h.2) (by omega)
    · refine sum6_le_of_bounds _
        (card_filter_eq_zero_of_not _ fun _ h ↦ h.1)
        (card_filter_twoCycleIdx_eq_le (k := twoCycleIdx j'.val) _ fun b hb ↦ by
          have h := hb.2; dsimp [lowerFamilyD2] at h; rw [h, twoCycleIdx_involutive])
        (card_filter_fin_le _) (card_filter_unit_le _)
        (card_filter_eq_zero_of_not _ fun _ h ↦ h.1)
        (card_filter_eq_zero_of_not _ fun _ h ↦ h.2) (by omega)
    · refine sum6_le_of_bounds _
        (card_filter_eq_zero_of_not _ fun _ h ↦ h.1) (card_filter_eq_zero_of_not _ fun _ h ↦ h.1)
        (card_filter_fin_le _) (card_filter_unit_le _) (card_filter_unit_le _)
        (card_filter_eq_zero_of_not _ fun _ h ↦ h.2) (by omega)
  · rcases x with i | j | k | ⟨⟩ | ⟨⟩ | l
    · refine sum6_le_of_bounds _
        (card_filter_twoCycleIdx_eq_le (k := twoCycleIdx i.val) _ fun _ ha ↦ ha.1)
        (card_filter_eq_zero_of_not _ fun _ h ↦ h.2)
        (card_filter_fin_ne_self_le k' _ fun _ h ↦ h.2)
        (card_filter_eq_zero_of_not _ fun _ h ↦ h.1) (card_filter_eq_zero_of_not _ fun _ h ↦ h.1)
        (card_filter_fin_le _) (by have := k'.isLt; omega)
    · exact card_twoStep_lowerFamilyD2_u2_left ht j (d2U3 k') hne
    · have hkne : k ≠ k' := fun heq ↦ hne (congrArg d2U3 heq)
      have ht4 : 4 ≤ t := by
        have hlt1 : k.val < t - 2 := k.isLt; have hlt2 : k'.val < t - 2 := k'.isLt
        have : k.val ≠ k'.val := fun h ↦ hkne (Fin.ext h)
        omega
      refine sum6_le_of_bounds _
        (card_filter_eq_zero_of_not _ fun _ h ↦ h.1) (card_filter_eq_zero_of_not _ fun _ h ↦ h.2)
        (card_filter_fin_ne_two_le k k' hkne _ fun _ h ↦ ⟨h.1.symm, h.2⟩)
        (card_filter_unit_le _) (card_filter_unit_le _) (card_filter_fin_le _) (by omega)
    · refine sum6_le_of_bounds _
        (card_filter_eq_zero_of_not _ fun _ h ↦ h.1) (card_filter_eq_zero_of_not _ fun _ h ↦ h.2)
        (card_filter_fin_ne_self_le k' _ fun _ h ↦ h.2)
        (card_filter_eq_zero_of_not _ fun _ h ↦ h.1) (card_filter_unit_le _)
        (card_filter_fin_le _) (by have := k'.isLt; omega)
    · refine sum6_le_of_bounds _
        (card_filter_eq_zero_of_not _ fun _ h ↦ h.1) (card_filter_eq_zero_of_not _ fun _ h ↦ h.2)
        (card_filter_fin_ne_self_le k' _ fun _ h ↦ h.2)
        (card_filter_unit_le _) (card_filter_eq_zero_of_not _ fun _ h ↦ h.1)
        (card_filter_fin_le _) (by have := k'.isLt; omega)
    · refine sum6_le_of_bounds _
        (card_filter_eq_zero_of_not _ fun _ h ↦ h.1) (card_filter_eq_zero_of_not _ fun _ h ↦ h.2)
        (card_filter_fin_ne_self_le k' _ fun _ h ↦ h.2)
        (card_filter_unit_le _) (card_filter_unit_le _)
        (card_filter_fin_ne_self_le l _ fun _ h ↦ h.1.symm) (by have := k'.isLt; omega)

/-- For `2 ≤ t` and `t ≤ (n - t - 1) / 2`, `lowerFamilyD2 n t` is `multiTwoPath (t + 1)`-free. -/
theorem isFree_multiTwoPath_lowerFamilyD2 {n t : ℕ} (ht : 2 ≤ t)
    (htu : t ≤ (n - t - 1) / 2) :
    (multiTwoPath (t + 1)).IsFree (lowerFamilyD2 n t) := by
  rw [isFree_multiTwoPath_iff_card_filter (isLoopless_lowerFamilyD2 n t)]
  intro x y hne
  suffices hle : #{w : D2Vertex ((n - t) / 2 - 1) ((n - t - 1) / 2) t |
      (lowerFamilyD2 n t).Adj x w ∧ (lowerFamilyD2 n t).Adj w y} ≤ t by
    exact Nat.lt_succ_of_le hle
  rcases y with i' | j' | k' | ⟨⟩ | ⟨⟩ | l'
  · exact card_twoStep_lowerFamilyD2_u1_right ht htu x i' hne
  · exact card_twoStep_lowerFamilyD2_u2_u3_right ht x (.inl j') hne
  · exact card_twoStep_lowerFamilyD2_u2_u3_right ht x (.inr k') hne
  · rcases x with i | j | k | ⟨⟩ | ⟨⟩ | l
    · refine sum6_le_of_bounds _
        (card_filter_eq_zero_of_not _ fun _ h ↦ h.2) (card_filter_eq_zero_of_not _ fun _ h ↦ h.2)
        (card_filter_fin_le _) (card_filter_eq_zero_of_not _ fun _ h ↦ h.1)
        (card_filter_eq_zero_of_not _ fun _ h ↦ h.1) (card_filter_fin_le _) (by omega)
    · exact card_twoStep_lowerFamilyD2_u2_left ht j d2U4 hne
    · refine sum6_le_of_bounds _
        (card_filter_eq_zero_of_not _ fun _ h ↦ h.2) (card_filter_eq_zero_of_not _ fun _ h ↦ h.2)
        (card_filter_fin_ne_self_le k _ fun _ h ↦ h.1.symm)
        (card_filter_eq_zero_of_not _ fun _ h ↦ h.2) (card_filter_unit_le _)
        (card_filter_fin_le _) (by have := k.isLt; omega)
    · exact (hne rfl).elim
    · refine sum6_le_of_bounds _
        (card_filter_eq_zero_of_not _ fun _ h ↦ h.2) (card_filter_eq_zero_of_not _ fun _ h ↦ h.2)
        (card_filter_fin_le _) (card_filter_eq_zero_of_not _ fun _ h ↦ h.2)
        (card_filter_eq_zero_of_not _ fun _ h ↦ h.1) (card_filter_fin_le _) (by omega)
    · refine sum6_le_of_bounds _
        (card_filter_eq_zero_of_not _ fun _ h ↦ h.2) (card_filter_eq_zero_of_not _ fun _ h ↦ h.2)
        (card_filter_fin_le _) (card_filter_eq_zero_of_not _ fun _ h ↦ h.2)
        (card_filter_unit_le _) (card_filter_fin_ne_self_le l _ fun _ h ↦ h.1.symm) (by omega)
  · rcases x with i | j | k | ⟨⟩ | ⟨⟩ | l
    · refine sum6_le_of_bounds _
        (card_filter_eq_zero_of_not _ fun _ h ↦ h.2) (card_filter_eq_zero_of_not _ fun _ h ↦ h.2)
        (card_filter_fin_le _) (card_filter_eq_zero_of_not _ fun _ h ↦ h.1)
        (card_filter_eq_zero_of_not _ fun _ h ↦ h.1) (card_filter_fin_le _) (by omega)
    · exact card_twoStep_lowerFamilyD2_u2_left ht j d2U5 hne
    · refine sum6_le_of_bounds _
        (card_filter_eq_zero_of_not _ fun _ h ↦ h.2) (card_filter_eq_zero_of_not _ fun _ h ↦ h.2)
        (card_filter_fin_ne_self_le k _ fun _ h ↦ h.1.symm)
        (card_filter_unit_le _) (card_filter_eq_zero_of_not _ fun _ h ↦ h.2)
        (card_filter_fin_le _) (by have := k.isLt; omega)
    · refine sum6_le_of_bounds _
        (card_filter_eq_zero_of_not _ fun _ h ↦ h.2) (card_filter_eq_zero_of_not _ fun _ h ↦ h.2)
        (card_filter_fin_le _) (card_filter_eq_zero_of_not _ fun _ h ↦ h.1)
        (card_filter_eq_zero_of_not _ fun _ h ↦ h.2) (card_filter_fin_le _) (by omega)
    · exact (hne rfl).elim
    · refine sum6_le_of_bounds _
        (card_filter_eq_zero_of_not _ fun _ h ↦ h.2) (card_filter_eq_zero_of_not _ fun _ h ↦ h.2)
        (card_filter_fin_le _) (card_filter_unit_le _)
        (card_filter_eq_zero_of_not _ fun _ h ↦ h.2)
        (card_filter_fin_ne_self_le l _ fun _ h ↦ h.1.symm) (by omega)
  · rcases x with i | j | k | ⟨⟩ | ⟨⟩ | l
    · refine sum6_le_of_bounds _
        (card_filter_twoCycleIdx_eq_le (k := twoCycleIdx i.val) _ fun _ ha ↦ ha.1)
        (card_filter_eq_zero_of_not _ fun _ h ↦ h.2) (card_filter_fin_le _)
        (card_filter_eq_zero_of_not _ fun _ h ↦ h.1) (card_filter_eq_zero_of_not _ fun _ h ↦ h.1)
        (card_filter_fin_ne_self_le l' _ fun _ h ↦ h.2) (by omega)
    · exact card_twoStep_lowerFamilyD2_u2_left ht j (d2U6 l') hne
    · refine sum6_le_of_bounds _
        (card_filter_eq_zero_of_not _ fun _ h ↦ h.1) (card_filter_eq_zero_of_not _ fun _ h ↦ h.2)
        (card_filter_fin_ne_self_le k _ fun _ h ↦ h.1.symm)
        (card_filter_unit_le _) (card_filter_unit_le _)
        (card_filter_fin_ne_self_le l' _ fun _ h ↦ h.2) (by have := k.isLt; omega)
    · refine sum6_le_of_bounds _
        (card_filter_eq_zero_of_not _ fun _ h ↦ h.1) (card_filter_eq_zero_of_not _ fun _ h ↦ h.2)
        (card_filter_fin_le _) (card_filter_eq_zero_of_not _ fun _ h ↦ h.1)
        (card_filter_unit_le _) (card_filter_fin_ne_self_le l' _ fun _ h ↦ h.2) (by omega)
    · refine sum6_le_of_bounds _
        (card_filter_eq_zero_of_not _ fun _ h ↦ h.1) (card_filter_eq_zero_of_not _ fun _ h ↦ h.2)
        (card_filter_fin_le _) (card_filter_unit_le _)
        (card_filter_eq_zero_of_not _ fun _ h ↦ h.1)
        (card_filter_fin_ne_self_le l' _ fun _ h ↦ h.2) (by omega)
    · have hlne : l ≠ l' := fun heq ↦ hne (congrArg d2U6 heq)
      refine sum6_le_of_bounds _
        (card_filter_eq_zero_of_not _ fun _ h ↦ h.1) (card_filter_eq_zero_of_not _ fun _ h ↦ h.2)
        (card_filter_fin_le _) (card_filter_unit_le _) (card_filter_unit_le _)
        (card_filter_fin_ne_two_le l l' hlne _ fun _ h ↦ ⟨h.1.symm, h.2⟩) (by omega)

/-- For `2 ≤ t`, `((n - t) / 2) % 2 = 1`, `((n - t - 1) / 2) % 2 = 0`, and
`t ≤ (n - t - 1) / 2`, `lowerFamilyD2 n t` has `turanBoundG n t` arcs. -/
theorem arcCount_lowerFamilyD2 {n t : ℕ} (ht : 2 ≤ t)
    (hq1 : ((n - t) / 2) % 2 = 1) (hq2 : ((n - t - 1) / 2) % 2 = 0)
    (htu : t ≤ (n - t - 1) / 2) :
    (lowerFamilyD2 n t).arcCount = turanBoundG n t := by
  let u₁ := (n - t) / 2 - 1; let u₂ := (n - t - 1) / 2
  have hu1_even : u₁ % 2 = 0 := by omega
  have hu2_even : u₂ % 2 = 0 := hq2
  have hu1_eq_u2 : u₁ = u₂ := by omega
  have hn_eq : 2 * u₁ + 2 + t = n := by omega
  have hq_val : (n - t) / 2 = u₁ + 1 := by omega
  have hceil : (n + t + 1) / 2 = u₁ + t + 1 := by omega
  have hsum_in : (lowerFamilyD2 n t).arcCount =
      (∑ i : Fin u₁, (lowerFamilyD2 n t).inDegree (.inl i)) +
      (∑ j : Fin u₂, (lowerFamilyD2 n t).inDegree (.inr (.inl j))) +
      (∑ k : Fin (t - 2), (lowerFamilyD2 n t).inDegree (.inr (.inr (.inl k)))) +
      (lowerFamilyD2 n t).inDegree d2U4 + (lowerFamilyD2 n t).inDegree d2U5 +
      (∑ l : Fin 2, (lowerFamilyD2 n t).inDegree (.inr (.inr (.inr (.inr (.inr l)))))) := by
    rw [← (lowerFamilyD2 n t).sum_inDegree_eq_arcCount, Fintype.sum_sum_type,
      Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have h4 : ∑ x : Unit, (lowerFamilyD2 n t).inDegree (.inr (.inr (.inr (.inl x)))) =
        (lowerFamilyD2 n t).inDegree d2U4 := by simp [d2U4]
    have h5 : ∑ x : Unit, (lowerFamilyD2 n t).inDegree (.inr (.inr (.inr (.inr (.inl x))))) =
        (lowerFamilyD2 n t).inDegree d2U5 := by simp [d2U5]
    rw [h4, h5]; change _ + (_ + (_ + (_ + (_ + _)))) = _; ring
  have hU1 : ∀ i : Fin u₁, (lowerFamilyD2 n t).inDegree (.inl i) = t + 1 := fun i ↦ by
    rw [(lowerFamilyD2 n t).inDegree_eq_card_filter, card_filter_eq_card_sum6]
    dsimp [lowerFamilyD2]; simp only [card_filter_false_eq_zero, add_zero]
    rw [card_filter_twoCycleIdx_left hu1_even i, card_filter_cycPred_right u₂ t 0 i.val htu]; omega
  have hU2 : ∀ j : Fin u₂, (lowerFamilyD2 n t).inDegree (.inr (.inl j)) = u₁ + t + 1 := fun j ↦ by
    rw [(lowerFamilyD2 n t).inDegree_eq_card_filter, card_filter_eq_card_sum6]
    dsimp [lowerFamilyD2]
    simp only [card_filter_false_eq_zero, add_zero, card_filter_true_eq, Fintype.card_fin,
      Fintype.card_unit]
    rw [card_filter_twoCycleIdx_left hu2_even j]; omega
  have hU3 : ∀ k : Fin (t - 2),
      (lowerFamilyD2 n t).inDegree (.inr (.inr (.inl k))) = u₁ + t + 1 := fun k ↦ by
    rw [(lowerFamilyD2 n t).inDegree_eq_card_filter, card_filter_eq_card_sum6]
    dsimp [lowerFamilyD2]
    simp only [card_filter_false_eq_zero, add_zero, card_filter_true_eq, Fintype.card_fin,
      Fintype.card_unit, card_filter_ne_self_eq]
    have ht3 : 3 ≤ t := by have := k.isLt; omega
    change u₁ + 0 + (t - 2 - 1) + 1 + 1 + 2 = u₁ + t + 1; omega
  have hU4 : (lowerFamilyD2 n t).inDegree d2U4 = t + 1 := by
    rw [(lowerFamilyD2 n t).inDegree_eq_card_filter, card_filter_eq_card_sum6]
    dsimp [lowerFamilyD2, d2U4]
    simp only [card_filter_false_eq_zero, zero_add, add_zero, card_filter_true_eq,
      Fintype.card_fin, Fintype.card_unit]; omega
  have hU5 : (lowerFamilyD2 n t).inDegree d2U5 = t + 1 := by
    rw [(lowerFamilyD2 n t).inDegree_eq_card_filter, card_filter_eq_card_sum6]
    dsimp [lowerFamilyD2, d2U5]
    simp only [card_filter_false_eq_zero, zero_add, add_zero, card_filter_true_eq,
      Fintype.card_fin, Fintype.card_unit]; omega
  have hU6 : ∀ l : Fin 2,
      (lowerFamilyD2 n t).inDegree (.inr (.inr (.inr (.inr (.inr l))))) = u₁ + t + 1 := fun l ↦ by
    rw [(lowerFamilyD2 n t).inDegree_eq_card_filter, card_filter_eq_card_sum6]
    dsimp [lowerFamilyD2]
    simp only [card_filter_false_eq_zero, add_zero, card_filter_true_eq,
      Fintype.card_fin, Fintype.card_unit, card_filter_ne_self_eq]; omega
  rw [hsum_in]
  simp only [Finset.sum_congr rfl fun i _ ↦ hU1 i, Finset.sum_congr rfl fun j _ ↦ hU2 j,
    Finset.sum_congr rfl fun k _ ↦ hU3 k, hU4, hU5, Finset.sum_congr rfl fun l _ ↦ hU6 l,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [turanBoundG_def]
  change u₁ * (t + 1) + u₂ * (u₁ + t + 1) + (t - 2) * (u₁ + t + 1) + (t + 1) + (t + 1) +
      2 * (u₁ + t + 1) = (n + t + 1) / 2 * ((n - t) / 2) + t * n + 1
  rw [hceil, hq_val, ← hn_eq, ← hu1_eq_u2]
  have hid : (t - 2) * (u₁ + t + 1) + 2 * (u₁ + t + 1) = t * (u₁ + t + 1) := by zify [ht]; ring
  rw [show u₁ * (t + 1) + u₁ * (u₁ + t + 1) + (t - 2) * (u₁ + t + 1) + (t + 1) + (t + 1) +
      2 * (u₁ + t + 1) =
      u₁ * (t + 1) + u₁ * (u₁ + t + 1) + ((t - 2) * (u₁ + t + 1) + 2 * (u₁ + t + 1)) +
        (t + 1) + (t + 1) by ring, hid]
  ring

end FamilyD2

/-! ### Section 4: Extremal Family $D_3$ -/

section FamilyD3

/-- Vertex type `Fin u₁ ⊕ Fin u₂ ⊕ Fin (t - 1) ⊕ Unit ⊕ Unit ⊕ Unit` of the extremal lower-bound
family $D_3$, partitioned into $U_1, U_2, U_3, U_4, U_5, U_6$. -/
abbrev D3Vertex (u₁ u₂ t : ℕ) : Type :=
  Fin u₁ ⊕ Fin u₂ ⊕ Fin (t - 1) ⊕ Unit ⊕ Unit ⊕ Unit

/-- Constructor for vertices in part $U_1$ of `D3Vertex`. -/
abbrev d3U1 {u₁ u₂ t : ℕ} (i : Fin u₁) : D3Vertex u₁ u₂ t := .inl i
/-- Constructor for vertices in part $U_2$ of `D3Vertex`. -/
abbrev d3U2 {u₁ u₂ t : ℕ} (j : Fin u₂) : D3Vertex u₁ u₂ t := .inr (.inl j)
/-- Constructor for vertices in part $U_3$ of `D3Vertex`. -/
abbrev d3U3 {u₁ u₂ t : ℕ} (k : Fin (t - 1)) : D3Vertex u₁ u₂ t := .inr (.inr (.inl k))
/-- Constructor for the unique vertex in part $U_4$ of `D3Vertex`. -/
abbrev d3U4 {u₁ u₂ t : ℕ} : D3Vertex u₁ u₂ t := .inr (.inr (.inr (.inl ())))
/-- Constructor for the unique vertex in part $U_5$ of `D3Vertex`. -/
abbrev d3U5 {u₁ u₂ t : ℕ} : D3Vertex u₁ u₂ t := .inr (.inr (.inr (.inr (.inl ()))))
/-- Constructor for the unique vertex in part $U_6$ of `D3Vertex`. -/
abbrev d3U6 {u₁ u₂ t : ℕ} : D3Vertex u₁ u₂ t := .inr (.inr (.inr (.inr (.inr ()))))

/-- For `1 ≤ t`, the cardinality of `D3Vertex u₁ u₂ t` equals `u₁ + u₂ + t + 2`. -/
theorem card_d3Vertex {u₁ u₂ t : ℕ} (ht : 1 ≤ t) :
    Fintype.card (D3Vertex u₁ u₂ t) = u₁ + u₂ + t + 2 := by
  simp only [D3Vertex, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
  omega

/-- Adjacency relation for the extremal digraph family $D_3$ with part sizes
`u₁ = ⌊(n - t) / 2⌋ - 1`, `u₂ = ⌊(n - t) / 2⌋`, `t - 1`, `1`, `1`, and `1`. -/
def lowerFamilyD3 (n t : ℕ) :
    Digraph (D3Vertex ((n - t) / 2 - 1) ((n - t) / 2) t) where
  Adj x y :=
    match x, y with
    | .inl i, .inl i' => i'.val = twoCycleIdx i.val
    | .inl _, .inr (.inl _) | .inl _, .inr (.inr (.inl _))
    | .inl _, .inr (.inr (.inr (.inr (.inl _)))) => True
    | .inr (.inl j), .inl i => cycPred ((n - t) / 2) t 1 i.val j.val
    | .inr (.inl j), .inr (.inr (.inr (.inl _))) => j.val = 0
    | .inr (.inr (.inl k)), .inr (.inr (.inl k')) => k ≠ k'
    | .inr (.inr (.inl _)), .inr _ => True
    | .inr (.inr (.inr (.inl _))), .inr (.inr (.inr (.inl _))) => False
    | .inr (.inr (.inr (.inl _))), .inr _ => True
    | .inr (.inr (.inr (.inr (.inl _)))), .inr (.inr (.inl _))
    | .inr (.inr (.inr (.inr (.inl _)))), .inr (.inr (.inr (.inr (.inr _)))) => True
    | .inr (.inr (.inr (.inr (.inr _)))), .inr (.inr (.inr (.inr (.inr _)))) => False
    | .inr (.inr (.inr (.inr (.inr _)))), .inr _ => True
    | _, _ => False

/-- Definitional unfolding of `Digraph.TwoPathTuran.lowerFamilyD3`. -/
lemma lowerFamilyD3_def (n t : ℕ) :
    lowerFamilyD3 n t =
      ⟨fun x y ↦
        match x, y with
        | .inl i, .inl i' => i'.val = if i.val % 2 = 0 then i.val + 1 else i.val - 1
        | .inl _, .inr (.inl _) | .inl _, .inr (.inr (.inl _))
        | .inl _, .inr (.inr (.inr (.inr (.inl _)))) => True
        | .inr (.inl j), .inl i => ∃ s : Fin t, j.val = (i.val + s.val + 1) % ((n - t) / 2)
        | .inr (.inl j), .inr (.inr (.inr (.inl _))) => j.val = 0
        | .inr (.inr (.inl k)), .inr (.inr (.inl k')) => k ≠ k'
        | .inr (.inr (.inl _)), .inr _ => True
        | .inr (.inr (.inr (.inl _))), .inr (.inr (.inr (.inl _))) => False
        | .inr (.inr (.inr (.inl _))), .inr _ => True
        | .inr (.inr (.inr (.inr (.inl _)))), .inr (.inr (.inl _))
        | .inr (.inr (.inr (.inr (.inl _)))), .inr (.inr (.inr (.inr (.inr _)))) => True
        | .inr (.inr (.inr (.inr (.inr _)))), .inr (.inr (.inr (.inr (.inr _)))) => False
        | .inr (.inr (.inr (.inr (.inr _)))), .inr _ => True
        | _, _ => False⟩ := by
  ext x y
  rcases x with i | j | k | ⟨⟩ | ⟨⟩ | ⟨⟩ <;> rcases y with i' | j' | k' | ⟨⟩ | ⟨⟩ | ⟨⟩ <;> rfl

/-- Explicit adjacency characterization of `Digraph.TwoPathTuran.lowerFamilyD3`. -/
@[simp, grind =] theorem lowerFamilyD3_adj_iff (n t : ℕ)
    (x y : D3Vertex ((n - t) / 2 - 1) ((n - t) / 2) t) :
    (lowerFamilyD3 n t).Adj x y ↔
      match x, y with
      | .inl i, .inl i' => i'.val = if i.val % 2 = 0 then i.val + 1 else i.val - 1
      | .inl _, .inr (.inl _) | .inl _, .inr (.inr (.inl _))
      | .inl _, .inr (.inr (.inr (.inr (.inl _)))) => True
      | .inr (.inl j), .inl i => ∃ s : Fin t, j.val = (i.val + s.val + 1) % ((n - t) / 2)
      | .inr (.inl j), .inr (.inr (.inr (.inl _))) => j.val = 0
      | .inr (.inr (.inl k)), .inr (.inr (.inl k')) => k ≠ k'
      | .inr (.inr (.inl _)), .inr _ => True
      | .inr (.inr (.inr (.inl _))), .inr (.inr (.inr (.inl _))) => False
      | .inr (.inr (.inr (.inl _))), .inr _ => True
      | .inr (.inr (.inr (.inr (.inl _)))), .inr (.inr (.inl _))
      | .inr (.inr (.inr (.inr (.inl _)))), .inr (.inr (.inr (.inr (.inr _)))) => True
      | .inr (.inr (.inr (.inr (.inr _)))), .inr (.inr (.inr (.inr (.inr _)))) => False
      | .inr (.inr (.inr (.inr (.inr _)))), .inr _ => True
      | _, _ => False := by
  rcases x with i | j | k | ⟨⟩ | ⟨⟩ | ⟨⟩ <;> rcases y with i' | j' | k' | ⟨⟩ | ⟨⟩ | ⟨⟩ <;> rfl

private instance (n t : ℕ) : DecidableRel (lowerFamilyD3 n t).Adj := by
  intro x y
  rcases x with i | j | k | ⟨⟩ | ⟨⟩ | ⟨⟩ <;> rcases y with i' | j' | k' | ⟨⟩ | ⟨⟩ | ⟨⟩ <;>
    dsimp [lowerFamilyD3] <;> infer_instance

private lemma d3_adj_u1_u1 {n t : ℕ} (i i' : Fin ((n - t) / 2 - 1)) :
    (lowerFamilyD3 n t).Adj (.inl i) (.inl i') ↔ i'.val = twoCycleIdx i.val := .rfl

/-- Every digraph in `lowerFamilyD3 n t` is loopless. -/
theorem isLoopless_lowerFamilyD3 (n t : ℕ) : (lowerFamilyD3 n t).IsLoopless := by
  intro x
  rcases x with i | j | k | ⟨⟩ | ⟨⟩ | ⟨⟩ <;>
    dsimp [lowerFamilyD3] <;> simp [(twoCycleIdx_ne _).symm]

private lemma card_out_lowerFamilyD3_u2_le {n t : ℕ} (ht : 2 ≤ t) (j : Fin ((n - t) / 2)) :
    #{w : D3Vertex ((n - t) / 2 - 1) ((n - t) / 2) t |
      (lowerFamilyD3 n t).Adj (.inr (.inl j)) w} ≤ t := by
  let u₁ := (n - t) / 2 - 1
  let u₂ := (n - t) / 2
  have hu12 : u₁ ≤ u₂ := by omega
  by_cases hj0 : j.val = 0
  · refine sum6_le_of_bounds _ (b₁ := t - 1) (b₂ := 0) (b₃ := 0) (b₄ := 1) (b₅ := 0) (b₆ := 0)
      (by
        have heq : #{a : Fin u₁ | (lowerFamilyD3 n t).Adj (.inr (.inl j)) (.inl a)} =
            #{a : Fin (u₂ - 1) | cycPred u₂ t 1 a.val 0} := by
          congr 1; ext a; dsimp [lowerFamilyD3, u₁, u₂]; simp [hj0]
        rw [heq]
        exact cycPred_left_card_zero_le (u₂ := u₂) (t := t) (by omega))
      (by dsimp [lowerFamilyD3]; simp) (by dsimp [lowerFamilyD3]; simp) (card_filter_unit_le _)
      (by dsimp [lowerFamilyD3]; simp) (by dsimp [lowerFamilyD3]; simp) (by omega)
  · refine sum6_le_of_bounds _ (b₁ := t) (b₂ := 0) (b₃ := 0) (b₄ := 0) (b₅ := 0) (b₆ := 0)
      (cycPred_left_card_le u₁ u₂ t 1 hu12 j)
      (by dsimp [lowerFamilyD3]; simp) (by dsimp [lowerFamilyD3]; simp)
      (by dsimp [lowerFamilyD3]; simp [hj0]) (by dsimp [lowerFamilyD3]; simp)
      (by dsimp [lowerFamilyD3]; simp) (by omega)

private lemma card_twoStep_lowerFamilyD3_u1_right {n t : ℕ} (ht : 2 ≤ t)
    (htu : t ≤ (n - t) / 2)
    (a : D3Vertex ((n - t) / 2 - 1) ((n - t) / 2) t) (i' : Fin ((n - t) / 2 - 1))
    (hne : a ≠ d3U1 i') :
    #{w : D3Vertex ((n - t) / 2 - 1) ((n - t) / 2) t |
      (lowerFamilyD3 n t).Adj a w ∧ (lowerFamilyD3 n t).Adj w (d3U1 i')} ≤ t := by
  let u₁ := (n - t) / 2 - 1
  let u₂ := (n - t) / 2
  have hle_out : ∀ {x b : D3Vertex u₁ u₂ t},
      #{w | (lowerFamilyD3 n t).Adj x w ∧ (lowerFamilyD3 n t).Adj w b} ≤
        #{w | (lowerFamilyD3 n t).Adj x w} :=
    fun {x b} ↦ Finset.card_le_card fun _ hw ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢; exact hw.1
  rcases a with i | j | k | ⟨⟩ | ⟨⟩ | ⟨⟩
  · have hine : i ≠ i' := fun heq ↦ hne (congrArg d3U1 heq)
    refine sum6_le_of_bounds _ (b₁ := 0) (b₂ := t) (b₃ := 0) (b₄ := 0) (b₅ := 0) (b₆ := 0)
      (by
        have hemp : (Finset.univ.filter fun a : Fin u₁ ↦
            (lowerFamilyD3 n t).Adj (.inl i) (.inl a) ∧
            (lowerFamilyD3 n t).Adj (.inl a) (.inl i')) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro a ha
          have ha' := (Finset.mem_filter.mp ha).2
          have h1 := (d3_adj_u1_u1 i a).mp ha'.1
          have h2 := (d3_adj_u1_u1 a i').mp ha'.2
          rw [h1, twoCycleIdx_involutive] at h2
          exact hine (Fin.ext h2.symm)
        rw [hemp, Finset.card_empty])
      ((Finset.card_le_card fun b hb ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢; exact hb.2).trans_eq
        (card_filter_cycPred_right u₂ t 1 i'.val htu))
      (by dsimp [lowerFamilyD3]; simp) (by dsimp [lowerFamilyD3]; simp)
      (by dsimp [lowerFamilyD3]; simp) (by dsimp [lowerFamilyD3]; simp) (by omega)
  · exact hle_out.trans (card_out_lowerFamilyD3_u2_le ht j)
  all_goals
    refine sum6_le_of_bounds _ (b₁ := 0) (b₂ := t) (b₃ := 0) (b₄ := 0) (b₅ := 0) (b₆ := 0)
      (by dsimp [lowerFamilyD3]; simp)
      ((Finset.card_le_card fun b hb ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢; exact hb.2).trans_eq
        (card_filter_cycPred_right u₂ t 1 i'.val htu))
      (by dsimp [lowerFamilyD3]; simp) (by dsimp [lowerFamilyD3]; simp)
      (by dsimp [lowerFamilyD3]; simp) (by dsimp [lowerFamilyD3]; simp) (by omega)

private lemma card_twoStep_lowerFamilyD3_u2_u3_right {n t : ℕ} (ht : 2 ≤ t)
    (x : D3Vertex ((n - t) / 2 - 1) ((n - t) / 2) t)
    (y : Fin ((n - t) / 2) ⊕ Fin (t - 1))
    (hne : x ≠ match y with | .inl j' => d3U2 j' | .inr k' => d3U3 k') :
    #{w : D3Vertex ((n - t) / 2 - 1) ((n - t) / 2) t |
      (lowerFamilyD3 n t).Adj x w ∧
      (lowerFamilyD3 n t).Adj w (match y with | .inl j' => d3U2 j' | .inr k' => d3U3 k')} ≤ t := by
  have hle_out : ∀ {a b : D3Vertex ((n - t) / 2 - 1) ((n - t) / 2) t},
      #{w | (lowerFamilyD3 n t).Adj a w ∧ (lowerFamilyD3 n t).Adj w b} ≤
        #{w | (lowerFamilyD3 n t).Adj a w} :=
    fun {a b} ↦ Finset.card_le_card fun _ hw ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢; exact hw.1
  rcases y with j' | k'
  · rcases x with i | j | k | ⟨⟩ | ⟨⟩ | ⟨⟩
    · refine sum6_le_of_bounds _
        (card_filter_twoCycleIdx_eq_le (k := twoCycleIdx i.val) _ fun _ ha ↦ ha.1)
        (card_filter_eq_zero_of_not _ fun _ h ↦ h.2) (card_filter_fin_le _)
        (card_filter_eq_zero_of_not _ fun _ h ↦ h.1) (card_filter_eq_zero_of_not _ fun _ h ↦ h.2)
        (card_filter_eq_zero_of_not _ fun _ h ↦ h.1) (by omega)
    · exact hle_out.trans (card_out_lowerFamilyD3_u2_le ht j)
    · refine sum6_le_of_bounds _
        (card_filter_eq_zero_of_not _ fun _ h ↦ h.1) (card_filter_eq_zero_of_not _ fun _ h ↦ h.2)
        (card_filter_fin_ne_self_le k _ fun _ h ↦ h.1.symm)
        (card_filter_unit_le _) (card_filter_eq_zero_of_not _ fun _ h ↦ h.2)
        (card_filter_unit_le _) (by omega)
    · refine sum6_le_of_bounds _
        (card_filter_eq_zero_of_not _ fun _ h ↦ h.1) (card_filter_eq_zero_of_not _ fun _ h ↦ h.2)
        (card_filter_fin_le _) (card_filter_eq_zero_of_not _ fun _ h ↦ h.1)
        (card_filter_eq_zero_of_not _ fun _ h ↦ h.2) (card_filter_unit_le _) (by omega)
    · refine sum6_le_of_bounds _
        (card_filter_eq_zero_of_not _ fun _ h ↦ h.1) (card_filter_eq_zero_of_not _ fun _ h ↦ h.2)
        (card_filter_fin_le _) (card_filter_eq_zero_of_not _ fun _ h ↦ h.1)
        (card_filter_eq_zero_of_not _ fun _ h ↦ h.1) (card_filter_unit_le _) (by omega)
    · refine sum6_le_of_bounds _
        (card_filter_eq_zero_of_not _ fun _ h ↦ h.1) (card_filter_eq_zero_of_not _ fun _ h ↦ h.2)
        (card_filter_fin_le _) (card_filter_unit_le _)
        (card_filter_eq_zero_of_not _ fun _ h ↦ h.2)
        (card_filter_eq_zero_of_not _ fun _ h ↦ h.1) (by omega)
  · rcases x with i | j | k | ⟨⟩ | ⟨⟩ | ⟨⟩
    · refine sum6_le_of_bounds _
        (card_filter_twoCycleIdx_eq_le (k := twoCycleIdx i.val) _ fun _ ha ↦ ha.1)
        (card_filter_eq_zero_of_not _ fun _ h ↦ h.2)
        (card_filter_fin_ne_self_le k' _ fun _ h ↦ h.2)
        (card_filter_eq_zero_of_not _ fun _ h ↦ h.1) (card_filter_unit_le _)
        (card_filter_eq_zero_of_not _ fun _ h ↦ h.1) (by omega)
    · exact hle_out.trans (card_out_lowerFamilyD3_u2_le ht j)
    · have hkne : k ≠ k' := fun heq ↦ hne (congrArg d3U3 heq)
      refine sum6_le_of_bounds _
        (card_filter_eq_zero_of_not _ fun _ h ↦ h.1) (card_filter_eq_zero_of_not _ fun _ h ↦ h.2)
        (card_filter_fin_ne_two_le k k' hkne _ fun _ h ↦ ⟨h.1.symm, h.2⟩)
        (card_filter_unit_le _) (card_filter_unit_le _) (card_filter_unit_le _) (by
          have h1 : k.val < t - 1 := k.isLt; have h2 : k'.val < t - 1 := k'.isLt
          have : k.val ≠ k'.val := fun h ↦ hkne (Fin.ext h)
          omega)
    · refine sum6_le_of_bounds _
        (card_filter_eq_zero_of_not _ fun _ h ↦ h.1) (card_filter_eq_zero_of_not _ fun _ h ↦ h.2)
        (card_filter_fin_ne_self_le k' _ fun _ h ↦ h.2)
        (card_filter_eq_zero_of_not _ fun _ h ↦ h.1) (card_filter_unit_le _)
        (card_filter_unit_le _) (by omega)
    · refine sum6_le_of_bounds _
        (card_filter_eq_zero_of_not _ fun _ h ↦ h.1) (card_filter_eq_zero_of_not _ fun _ h ↦ h.2)
        (card_filter_fin_ne_self_le k' _ fun _ h ↦ h.2)
        (card_filter_eq_zero_of_not _ fun _ h ↦ h.1) (card_filter_eq_zero_of_not _ fun _ h ↦ h.1)
        (card_filter_unit_le _) (by omega)
    · refine sum6_le_of_bounds _
        (card_filter_eq_zero_of_not _ fun _ h ↦ h.1) (card_filter_eq_zero_of_not _ fun _ h ↦ h.2)
        (card_filter_fin_ne_self_le k' _ fun _ h ↦ h.2)
        (card_filter_unit_le _) (card_filter_unit_le _)
        (card_filter_eq_zero_of_not _ fun _ h ↦ h.1) (by omega)

/-- For `2 ≤ t` and `t ≤ (n - t) / 2`, `lowerFamilyD3 n t` is `multiTwoPath (t + 1)`-free. -/
theorem isFree_multiTwoPath_lowerFamilyD3 {n t : ℕ} (ht : 2 ≤ t)
    (htu : t ≤ (n - t) / 2) :
    (multiTwoPath (t + 1)).IsFree (lowerFamilyD3 n t) := by
  rw [isFree_multiTwoPath_iff_card_filter (isLoopless_lowerFamilyD3 n t)]
  intro x y hne
  let u₁ := (n - t) / 2 - 1
  let u₂ := (n - t) / 2
  have hu2_pos : 0 < u₂ := by omega
  suffices hle : #{w : D3Vertex u₁ u₂ t |
      (lowerFamilyD3 n t).Adj x w ∧ (lowerFamilyD3 n t).Adj w y} ≤ t by
    exact Nat.lt_succ_of_le hle
  have hle_out : ∀ {a b : D3Vertex u₁ u₂ t},
      #{w | (lowerFamilyD3 n t).Adj a w ∧ (lowerFamilyD3 n t).Adj w b} ≤
        #{w | (lowerFamilyD3 n t).Adj a w} :=
    fun {a b} ↦ Finset.card_le_card fun _ hw ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢; exact hw.1
  have hb_u2_eq0 : ∀ (p : Fin u₂ → Prop) [DecidablePred p],
      (∀ b, p b → b.val = 0) → #{b : Fin u₂ | p b} ≤ 1 :=
    fun p _ hp ↦ card_filter_eq_singleton_le ⟨0, hu2_pos⟩ p fun b hb ↦ Fin.ext (hp b hb)
  rcases y with i' | j' | k' | ⟨⟩ | ⟨⟩ | ⟨⟩
  · exact card_twoStep_lowerFamilyD3_u1_right ht htu x i' hne
  · exact card_twoStep_lowerFamilyD3_u2_u3_right ht x (.inl j') hne
  · exact card_twoStep_lowerFamilyD3_u2_u3_right ht x (.inr k') hne
  · rcases x with i | j | k | ⟨⟩ | ⟨⟩ | ⟨⟩
    · refine sum6_le_of_bounds _
        (card_filter_eq_zero_of_not _ fun _ h ↦ h.2) (hb_u2_eq0 _ fun _ h ↦ h.2)
        (card_filter_fin_le _) (card_filter_eq_zero_of_not _ fun _ h ↦ h.1)
        (card_filter_eq_zero_of_not _ fun _ h ↦ h.2)
        (card_filter_eq_zero_of_not _ fun _ h ↦ h.1) (by omega)
    · exact hle_out.trans (card_out_lowerFamilyD3_u2_le ht j)
    · refine sum6_le_of_bounds _
        (card_filter_eq_zero_of_not _ fun _ h ↦ h.2) (hb_u2_eq0 _ fun _ h ↦ h.2)
        (card_filter_fin_ne_self_le k _ fun _ h ↦ h.1.symm)
        (card_filter_eq_zero_of_not _ fun _ h ↦ h.2) (card_filter_eq_zero_of_not _ fun _ h ↦ h.2)
        (card_filter_unit_le _) (by omega)
    · exact (hne rfl).elim
    · refine sum6_le_of_bounds _
        (card_filter_eq_zero_of_not _ fun _ h ↦ h.1) (card_filter_eq_zero_of_not _ fun _ h ↦ h.1)
        (card_filter_fin_le _) (card_filter_eq_zero_of_not _ fun _ h ↦ h.1)
        (card_filter_eq_zero_of_not _ fun _ h ↦ h.1) (card_filter_unit_le _) (by omega)
    · refine sum6_le_of_bounds _
        (card_filter_eq_zero_of_not _ fun _ h ↦ h.1) (hb_u2_eq0 _ fun _ h ↦ h.2)
        (card_filter_fin_le _) (card_filter_eq_zero_of_not _ fun _ h ↦ h.2)
        (card_filter_eq_zero_of_not _ fun _ h ↦ h.2)
        (card_filter_eq_zero_of_not _ fun _ h ↦ h.1) (by omega)
  · rcases x with i | j | k | ⟨⟩ | ⟨⟩ | ⟨⟩
    · refine sum6_le_of_bounds _
        (card_filter_twoCycleIdx_eq_le (k := twoCycleIdx i.val) _ fun _ ha ↦ ha.1)
        (card_filter_eq_zero_of_not _ fun _ h ↦ h.2) (card_filter_fin_le _)
        (card_filter_eq_zero_of_not _ fun _ h ↦ h.1) (card_filter_eq_zero_of_not _ fun _ h ↦ h.2)
        (card_filter_eq_zero_of_not _ fun _ h ↦ h.1) (by omega)
    · exact hle_out.trans (card_out_lowerFamilyD3_u2_le ht j)
    · refine sum6_le_of_bounds _
        (card_filter_eq_zero_of_not _ fun _ h ↦ h.1) (card_filter_eq_zero_of_not _ fun _ h ↦ h.2)
        (card_filter_fin_ne_self_le k _ fun _ h ↦ h.1.symm)
        (card_filter_unit_le _) (card_filter_eq_zero_of_not _ fun _ h ↦ h.2)
        (card_filter_unit_le _) (by omega)
    · refine sum6_le_of_bounds _
        (card_filter_eq_zero_of_not _ fun _ h ↦ h.1) (card_filter_eq_zero_of_not _ fun _ h ↦ h.2)
        (card_filter_fin_le _) (card_filter_eq_zero_of_not _ fun _ h ↦ h.1)
        (card_filter_eq_zero_of_not _ fun _ h ↦ h.2) (card_filter_unit_le _) (by omega)
    · exact (hne rfl).elim
    · refine sum6_le_of_bounds _
        (card_filter_eq_zero_of_not _ fun _ h ↦ h.1) (card_filter_eq_zero_of_not _ fun _ h ↦ h.2)
        (card_filter_fin_le _) (card_filter_unit_le _)
        (card_filter_eq_zero_of_not _ fun _ h ↦ h.2)
        (card_filter_eq_zero_of_not _ fun _ h ↦ h.1) (by omega)
  · rcases x with i | j | k | ⟨⟩ | ⟨⟩ | ⟨⟩
    · refine sum6_le_of_bounds _
        (card_filter_eq_zero_of_not _ fun _ h ↦ h.2) (card_filter_eq_zero_of_not _ fun _ h ↦ h.2)
        (card_filter_fin_le _) (card_filter_eq_zero_of_not _ fun _ h ↦ h.1)
        (card_filter_unit_le _) (card_filter_eq_zero_of_not _ fun _ h ↦ h.1) (by omega)
    · exact hle_out.trans (card_out_lowerFamilyD3_u2_le ht j)
    · refine sum6_le_of_bounds _
        (card_filter_eq_zero_of_not _ fun _ h ↦ h.2) (card_filter_eq_zero_of_not _ fun _ h ↦ h.2)
        (card_filter_fin_ne_self_le k _ fun _ h ↦ h.1.symm)
        (card_filter_unit_le _) (card_filter_unit_le _)
        (card_filter_eq_zero_of_not _ fun _ h ↦ h.2) (by omega)
    · refine sum6_le_of_bounds _
        (card_filter_eq_zero_of_not _ fun _ h ↦ h.2) (card_filter_eq_zero_of_not _ fun _ h ↦ h.2)
        (card_filter_fin_le _) (card_filter_eq_zero_of_not _ fun _ h ↦ h.1)
        (card_filter_unit_le _) (card_filter_eq_zero_of_not _ fun _ h ↦ h.2) (by omega)
    · refine sum6_le_of_bounds _
        (card_filter_eq_zero_of_not _ fun _ h ↦ h.1) (card_filter_eq_zero_of_not _ fun _ h ↦ h.1)
        (card_filter_fin_le _) (card_filter_eq_zero_of_not _ fun _ h ↦ h.1)
        (card_filter_eq_zero_of_not _ fun _ h ↦ h.1)
        (card_filter_eq_zero_of_not _ fun _ h ↦ h.2) (by omega)
    · exact (hne rfl).elim

/-- For `2 ≤ t`, `((n - t) / 2) % 2 = 1`, `((n - t - 1) / 2) % 2 = 1`, and
`t ≤ (n - t) / 2`, `lowerFamilyD3 n t` has `turanBoundG n t` arcs. -/
theorem arcCount_lowerFamilyD3 {n t : ℕ} (ht : 2 ≤ t)
    (hq1 : ((n - t) / 2) % 2 = 1) (hq2 : ((n - t - 1) / 2) % 2 = 1)
    (htu : t ≤ (n - t) / 2) :
    (lowerFamilyD3 n t).arcCount = turanBoundG n t := by
  let u₁ := (n - t) / 2 - 1; let u₂ := (n - t) / 2
  have hu1_even : u₁ % 2 = 0 := by omega
  have hu2_eq : u₂ = u₁ + 1 := by omega
  have hu2_pos : 0 < u₂ := by omega
  have hn_eq : 2 * u₂ + 1 + t = n := by omega
  have hceil : (n + t + 1) / 2 = u₁ + t + 2 := by omega
  have hsum_in : (lowerFamilyD3 n t).arcCount =
      (∑ i : Fin u₁, (lowerFamilyD3 n t).inDegree (.inl i)) +
      (∑ j : Fin u₂, (lowerFamilyD3 n t).inDegree (.inr (.inl j))) +
      (∑ k : Fin (t - 1), (lowerFamilyD3 n t).inDegree (.inr (.inr (.inl k)))) +
      (lowerFamilyD3 n t).inDegree d3U4 + (lowerFamilyD3 n t).inDegree d3U5 +
      (lowerFamilyD3 n t).inDegree d3U6 := by
    rw [← (lowerFamilyD3 n t).sum_inDegree_eq_arcCount, Fintype.sum_sum_type,
      Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have h4 : ∑ x : Unit, (lowerFamilyD3 n t).inDegree (.inr (.inr (.inr (.inl x)))) =
        (lowerFamilyD3 n t).inDegree d3U4 := by simp [d3U4]
    have h5 : ∑ x : Unit, (lowerFamilyD3 n t).inDegree (.inr (.inr (.inr (.inr (.inl x))))) =
        (lowerFamilyD3 n t).inDegree d3U5 := by simp [d3U5]
    have h6 : ∑ x : Unit, (lowerFamilyD3 n t).inDegree (.inr (.inr (.inr (.inr (.inr x))))) =
        (lowerFamilyD3 n t).inDegree d3U6 := by simp [d3U6]
    rw [h4, h5, h6]; change _ + (_ + (_ + (_ + (_ + _)))) = _; ring
  have hU1 : ∀ i : Fin u₁, (lowerFamilyD3 n t).inDegree (.inl i) = t + 1 := fun i ↦ by
    rw [(lowerFamilyD3 n t).inDegree_eq_card_filter, card_filter_eq_card_sum6]
    dsimp [lowerFamilyD3]; simp only [card_filter_false_eq_zero, add_zero]
    rw [card_filter_twoCycleIdx_left hu1_even i, card_filter_cycPred_right u₂ t 1 i.val htu]; omega
  have hU2 : ∀ j : Fin u₂, (lowerFamilyD3 n t).inDegree (.inr (.inl j)) = u₁ + t + 1 := fun j ↦ by
    rw [(lowerFamilyD3 n t).inDegree_eq_card_filter, card_filter_eq_card_sum6]
    dsimp [lowerFamilyD3]
    simp only [card_filter_false_eq_zero, add_zero, card_filter_true_eq, Fintype.card_fin,
      Fintype.card_unit]; omega
  have hU3 : ∀ k : Fin (t - 1),
      (lowerFamilyD3 n t).inDegree (.inr (.inr (.inl k))) = u₁ + t + 1 := fun k ↦ by
    rw [(lowerFamilyD3 n t).inDegree_eq_card_filter, card_filter_eq_card_sum6]
    dsimp [lowerFamilyD3]
    simp only [card_filter_false_eq_zero, add_zero, card_filter_true_eq, Fintype.card_fin,
      Fintype.card_unit, card_filter_ne_self_eq]; omega
  have hU4 : (lowerFamilyD3 n t).inDegree d3U4 = t + 1 := by
    rw [(lowerFamilyD3 n t).inDegree_eq_card_filter, card_filter_eq_card_sum6]
    dsimp [lowerFamilyD3, d3U4]
    simp only [card_filter_false_eq_zero, zero_add, add_zero, card_filter_true_eq,
      Fintype.card_fin, Fintype.card_unit]
    have h2 : #{b : Fin u₂ | b.val = 0} = 1 := by
      have hfilt : (Finset.univ.filter fun b : Fin u₂ ↦ b.val = 0) = {⟨0, hu2_pos⟩} := by
        ext b; simp [Fin.ext_iff]
      rw [hfilt, Finset.card_singleton]
    change #{b : Fin u₂ | b.val = 0} + (t - 1) + 1 = t + 1; rw [h2]; omega
  have hU5 : (lowerFamilyD3 n t).inDegree d3U5 = u₁ + t + 1 := by
    rw [(lowerFamilyD3 n t).inDegree_eq_card_filter, card_filter_eq_card_sum6]
    dsimp [lowerFamilyD3, d3U5]
    simp only [card_filter_false_eq_zero, add_zero, card_filter_true_eq, Fintype.card_fin,
      Fintype.card_unit]; omega
  have hU6 : (lowerFamilyD3 n t).inDegree d3U6 = t + 1 := by
    rw [(lowerFamilyD3 n t).inDegree_eq_card_filter, card_filter_eq_card_sum6]
    dsimp [lowerFamilyD3, d3U6]
    simp only [card_filter_false_eq_zero, zero_add, add_zero, card_filter_true_eq,
      Fintype.card_fin, Fintype.card_unit]; omega
  rw [hsum_in]
  simp only [Finset.sum_congr rfl fun i _ ↦ hU1 i, Finset.sum_congr rfl fun j _ ↦ hU2 j,
    Finset.sum_congr rfl fun k _ ↦ hU3 k, hU4, hU5, hU6, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  rw [turanBoundG_def]
  change u₁ * (t + 1) + u₂ * (u₁ + t + 1) + (t - 1) * (u₁ + t + 1) + (t + 1) + (u₁ + t + 1) +
      (t + 1) = (n + t + 1) / 2 * ((n - t) / 2) + t * n + 1
  rw [hceil, show (n - t) / 2 = u₂ from rfl, ← hn_eq, hu2_eq]
  have hid : (t - 1) * (u₁ + t + 1) + (u₁ + t + 1) = t * (u₁ + t + 1) := by
    have ht1 : 1 ≤ t := by omega
    zify [ht1]; ring
  have hsum_eq : u₁ * (t + 1) + (u₁ + 1) * (u₁ + t + 1) + (t - 1) * (u₁ + t + 1) + (t + 1) +
      (u₁ + t + 1) + (t + 1) =
      u₁ * (t + 1) + (u₁ + 1) * (u₁ + t + 1) + ((t - 1) * (u₁ + t + 1) + (u₁ + t + 1)) +
        (t + 1) + (t + 1) := by ring
  rw [hsum_eq, hid]; ring

end FamilyD3

/-! ### Section 5: Lower-Bound Turán Theorems -/

section LowerBoundTheorems

/-- Sharp lower bound for `extremalNumber n (multiTwoPath (t + 1))`: for `2 ≤ t` and
`3 * t + 1 ≤ n`, `phiBound n t ≤ extremalNumber n (multiTwoPath (t + 1))`. -/
theorem phiBound_le_extremalNumber_of_ge {n t : ℕ} (ht : 2 ≤ t) (hn : 3 * t + 1 ≤ n) :
    phiBound n t ≤ extremalNumber n (multiTwoPath (t + 1)) := by
  have htn : t ≤ n := by omega
  rcases Nat.mod_two_eq_zero_or_one ((n - t) / 2) with hq0 | hq1
  · have htu : t ≤ (n - t - 1) / 2 := by omega
    have hcard : Fintype.card (D1Vertex ((n - t) / 2) ((n - t - 1) / 2) t) = n := by
      rw [card_d1Vertex]; omega
    have harc := arcCount_lowerFamilyD1 (by omega) htn htu
    have hfree := isFree_multiTwoPath_lowerFamilyD1 ht htu
    have hle := arcCount_le_extremalNumber (isLoopless_lowerFamilyD1 n t) hfree
    rw [phiBound_of_mod_eq_zero hq0, ← harc]
    simpa [hcard] using hle
  · rcases Nat.mod_two_eq_zero_or_one ((n - t - 1) / 2) with hq2_0 | hq2_1
    · have htu : t ≤ (n - t - 1) / 2 := by omega
      have hcard : Fintype.card (D2Vertex ((n - t) / 2 - 1) ((n - t - 1) / 2) t) = n := by
        rw [card_d2Vertex ht]; omega
      have harc := arcCount_lowerFamilyD2 ht hq1 hq2_0 htu
      have hfree := isFree_multiTwoPath_lowerFamilyD2 ht htu
      have hle := arcCount_le_extremalNumber (isLoopless_lowerFamilyD2 n t) hfree
      rw [phiBound_of_mod_eq_one hq1, ← harc]
      simpa [hcard] using hle
    · have htu : t ≤ (n - t) / 2 := by omega
      have hcard : Fintype.card (D3Vertex ((n - t) / 2 - 1) ((n - t) / 2) t) = n := by
        rw [card_d3Vertex (by omega)]; omega
      have harc := arcCount_lowerFamilyD3 ht hq1 hq2_1 htu
      have hfree := isFree_multiTwoPath_lowerFamilyD3 ht htu
      have hle := arcCount_le_extremalNumber (isLoopless_lowerFamilyD3 n t) hfree
      rw [phiBound_of_mod_eq_one hq1, ← harc]
      simpa [hcard] using hle

/-- Lower bound for `t = 2`: for every `n ≥ 8`,
`phiBound n 2 ≤ extremalNumber n (multiTwoPath 3)`. -/
theorem phiBound_le_extremalNumber_of_two {n : ℕ} (hn : 8 ≤ n) :
    phiBound n 2 ≤ extremalNumber n (multiTwoPath 3) :=
  phiBound_le_extremalNumber_of_ge le_rfl (by omega)

/-- Lower bound under `mainThreshold n t`: for every `t ≥ 2` and `mainThreshold n t`,
`phiBound n t ≤ extremalNumber n (multiTwoPath (t + 1))`. -/
theorem phiBound_le_extremalNumber_of_mainThreshold {n t : ℕ} (ht : 2 ≤ t)
    (hm : mainThreshold n t) :
    phiBound n t ≤ extremalNumber n (multiTwoPath (t + 1)) := by
  have h2 := hm.2
  have hn : 3 * t + 1 ≤ n := by nlinarith
  exact phiBound_le_extremalNumber_of_ge ht hn

end LowerBoundTheorems

end Papers.arxiv_2406_16101
