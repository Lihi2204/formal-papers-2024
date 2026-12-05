module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihyun Kang, Michael Missethan, Dominik
   Schmid, "Bootstrap Percolation on the High-Dimensional Hamming Graph", arXiv:2406.13341,
   https://arxiv.org/abs/2406.13341v1, DOI: https://doi.org/10.1137/24m1670937. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_13341.UpperOverlap

/-!
# Upper Bound on Sequence Overlaps

Formalizes the remaining upper-bound estimates in Section 5 of Kang, Missethan, and Schmid
(*Bootstrap percolation on the high-dimensional Hamming graph*, `arXiv:2406.13341v1`):

- `seqTrunc`, `extPairSet`, `extSet`, and `extNum` (`eq:def:extension`)
- `card_extPairSet_le`, `card_extSet_le`, and `lem_bound_seqoverlap_extensions`
  (`\label{lem:bound:seqoverlap:extensions}`, `eq:bound:seqoverlap:auxiliary`)
- `prod_D_seq_le` (`eq:Dj`)
- `lem_bound_seqoverlap` (`\label{lem:bound:seqoverlap}`, `eq:bound:seqoverlap`)

## Notes on `prod_D_seq_le`
For `k = 2` and even `n`, the final ratio `C_{ℓ*} / C_{ℓ*-1}` equals `2 / 3 < 1`, so `D_{ℓ*}`
can exceed `3^6 * C_{ℓ*}` while satisfying `D_{ℓ*} ≤ 3^7 * C_{ℓ*}`. Accordingly, `prod_D_seq_le`
and `lem_bound_seqoverlap` use the universally valid explicit constant `3 ^ 44`.
-/

public section

namespace Papers.arxiv_2406_13341

open Finset Function
open scoped BigOperators

section TruncAndExtensions

/-- Prefix truncation of a sequence `Fin (l + 1) → V` to `Fin (m + 1) → V` for `m ≤ l`. -/
def seqTrunc {V : Type*} {m l : ℕ} (hml : m ≤ l) (v : Fin (l + 1) → V) : Fin (m + 1) → V :=
  fun j ↦ v ⟨j.1, Nat.lt_succ_of_le (Nat.le_trans (Nat.lt_succ_iff.mp j.isLt) hml)⟩

theorem seqTrunc_def {V : Type*} {m l : ℕ} (hml : m ≤ l) (v : Fin (l + 1) → V) :
    seqTrunc hml v = fun j ↦
      v ⟨j.1, Nat.lt_succ_of_le (Nat.le_trans (Nat.lt_succ_iff.mp j.isLt) hml)⟩ := by
  unfold seqTrunc; rfl

@[simp]
theorem seqTrunc_apply {V : Type*} {m l : ℕ} (hml : m ≤ l) (v : Fin (l + 1) → V)
    (j : Fin (m + 1)) :
    seqTrunc hml v j =
      v ⟨j.1, Nat.lt_succ_of_le (Nat.le_trans (Nat.lt_succ_iff.mp j.isLt) hml)⟩ := by
  unfold seqTrunc; rfl

theorem seqTrunc_self {V : Type*} {m : ℕ} (hmm : m ≤ m) (v : Fin (m + 1) → V) :
    seqTrunc hmm v = v := by
  ext j; simp

theorem seqTrunc_trans {V : Type*} {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (v : Fin (c + 1) → V) :
    seqTrunc hab (seqTrunc hbc v) = seqTrunc (hab.trans hbc) v := by
  ext j; simp

theorem seqTrunc_eq_iff {V : Type*} {m l : ℕ} (hml : m ≤ l) {v' : Fin (l + 1) → V}
    {v : Fin (m + 1) → V} :
    seqTrunc hml v' = v ↔
      ∀ (j : ℕ) (hjm : j < m + 1) (hjl : j < l + 1), v' ⟨j, hjl⟩ = v ⟨j, hjm⟩ := by
  refine ⟨fun h j hjm _ ↦ by simpa [seqTrunc_apply] using congrFun h ⟨j, hjm⟩, fun h ↦ ?_⟩
  ext j; exact h j.1 j.isLt _

theorem seqTrunc_add_one_eq_snoc {V : Type*} {r l : ℕ} (hrl : r + 1 ≤ l)
    (v : Fin (l + 1) → V) :
    seqTrunc hrl v =
      Fin.snoc (seqTrunc (Nat.le_trans (Nat.le_succ r) hrl) v)
        (v ⟨r + 1, Nat.lt_succ_of_le hrl⟩) := by
  ext j
  refine Fin.lastCases ?_ ?_ j
  · simp [Fin.snoc_last]
  · intro t; simp [Fin.snoc_castSucc]

theorem seqTrunc_mem_seqSpanSet {n k m l : ℕ} (hml : m ≤ l)
    {v : Fin (l + 1) → (Fin n → Fin k)} (hv : v ∈ seqSpanSet n k l) :
    seqTrunc hml v ∈ seqSpanSet n k m := by
  rw [mem_seqSpanSet] at hv ⊢
  rw [seqTrunc_def]
  exact hv.trunc hml

theorem seqVertices_seqTrunc {V : Type*} [DecidableEq V] {m l : ℕ} (hml : m ≤ l)
    (v : Fin (l + 1) → V) :
    seqVertices (seqTrunc hml v) = seqPrefix v (m + 1) := by
  ext x
  simp only [mem_seqVertices, mem_seqPrefix, seqTrunc_apply]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨⟨j.1, by omega⟩, j.isLt, hj⟩, fun ⟨j, hjr, hj⟩ ↦ ⟨⟨j.1, hjr⟩, hj⟩⟩

theorem seqPrefix_seqTrunc {V : Type*} [DecidableEq V] {m l r : ℕ} (hml : m ≤ l)
    (hr : r ≤ m + 1) (v : Fin (l + 1) → V) :
    seqPrefix (seqTrunc hml v) r = seqPrefix v r := by
  ext x
  simp only [mem_seqPrefix, seqTrunc_apply]
  exact ⟨fun ⟨j, hjr, hj⟩ ↦ ⟨⟨j.1, by omega⟩, hjr, hj⟩,
    fun ⟨j, hjr, hj⟩ ↦ ⟨⟨j.1, lt_of_lt_of_le hjr hr⟩, hjr, hj⟩⟩

private theorem seqVertices_eq_seqPrefix_succ {V : Type*} [DecidableEq V] {l : ℕ}
    (v : Fin (l + 1) → V) : seqVertices v = seqPrefix v (l + 1) := by
  ext x; simp only [mem_seqVertices, mem_seqPrefix]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨j, j.isLt, hj⟩, fun ⟨j, _, hj⟩ ↦ ⟨j, hj⟩⟩

/-- Ordered pairs of sequentially spanning sequences of length `l` extending `(v, w)` of
length `m` and intersecting in `i + s` vertices (`eq:def:extension`). -/
noncomputable def extPairSet (n k m l i s : ℕ) (hml : m ≤ l)
    (v w : Fin (m + 1) → (Fin n → Fin k)) :
    Finset ((Fin (l + 1) → (Fin n → Fin k)) × (Fin (l + 1) → (Fin n → Fin k))) :=
  (seqSpanSet n k l ×ˢ seqSpanSet n k l).filter fun p ↦
    seqTrunc hml p.1 = v ∧ seqTrunc hml p.2 = w ∧
      (seqVertices p.1 ∩ seqVertices p.2).card = i + s

theorem extPairSet_def (n k m l i s : ℕ) (hml : m ≤ l)
    (v w : Fin (m + 1) → (Fin n → Fin k)) :
    extPairSet n k m l i s hml v w =
      (seqSpanSet n k l ×ˢ seqSpanSet n k l).filter fun p ↦
        seqTrunc hml p.1 = v ∧ seqTrunc hml p.2 = w ∧
          (seqVertices p.1 ∩ seqVertices p.2).card = i + s := by
  unfold extPairSet; rfl

@[simp]
theorem mem_extPairSet {n k m l i s : ℕ} {hml : m ≤ l}
    {v w : Fin (m + 1) → (Fin n → Fin k)}
    {p : (Fin (l + 1) → (Fin n → Fin k)) × (Fin (l + 1) → (Fin n → Fin k))} :
    p ∈ extPairSet n k m l i s hml v w ↔
      p.1 ∈ seqSpanSet n k l ∧ p.2 ∈ seqSpanSet n k l ∧
        seqTrunc hml p.1 = v ∧ seqTrunc hml p.2 = w ∧
        (seqVertices p.1 ∩ seqVertices p.2).card = i + s := by
  simp [extPairSet_def, and_assoc]

/-- Unordered extension set `\mathcal{E}(\bar v_m, \bar w_m, l, i, s)` (`eq:def:extension`). -/
noncomputable def extSet (n k m l i s : ℕ) (hml : m ≤ l)
    (v w : Fin (m + 1) → (Fin n → Fin k)) :
    Finset (Sym2 (Fin (l + 1) → (Fin n → Fin k))) :=
  (seqOverlapSet n k l (i + s)).filter fun q ↦ q.map (seqTrunc hml) = s(v, w)

theorem extSet_def (n k m l i s : ℕ) (hml : m ≤ l)
    (v w : Fin (m + 1) → (Fin n → Fin k)) :
    extSet n k m l i s hml v w =
      (seqOverlapSet n k l (i + s)).filter fun q ↦ q.map (seqTrunc hml) = s(v, w) := by
  unfold extSet; rfl

@[simp]
theorem mem_extSet {n k m l i s : ℕ} {hml : m ≤ l}
    {v w : Fin (m + 1) → (Fin n → Fin k)}
    {q : Sym2 (Fin (l + 1) → (Fin n → Fin k))} :
    q ∈ extSet n k m l i s hml v w ↔
      q ∈ seqOverlapSet n k l (i + s) ∧ q.map (seqTrunc hml) = s(v, w) := by
  simp [extSet_def]

theorem extSet_symm (n k m l i s : ℕ) (hml : m ≤ l)
    (v w : Fin (m + 1) → (Fin n → Fin k)) :
    extSet n k m l i s hml v w = extSet n k m l i s hml w v := by
  simp only [extSet_def, Sym2.eq_swap]

theorem card_extSet_le_card_extPairSet (n k m l i s : ℕ) (hml : m ≤ l)
    (v w : Fin (m + 1) → (Fin n → Fin k)) :
    (extSet n k m l i s hml v w).card ≤ (extPairSet n k m l i s hml v w).card := by
  have hsub : extSet n k m l i s hml v w ⊆
      (extPairSet n k m l i s hml v w).image (fun p ↦ s(p.1, p.2)) := by
    intro q hq
    induction q using Sym2.ind with
    | _ v' w' =>
      rw [mem_extSet, mem_seqOverlapSet, Sym2.map_mk, Sym2.eq_iff] at hq
      rcases hq with ⟨⟨hv', hw', hcard⟩, ⟨hv_eq, hw_eq⟩ | ⟨hv_eq, hw_eq⟩⟩
      · exact Finset.mem_image.mpr
          ⟨(v', w'), mem_extPairSet.mpr ⟨hv', hw', hv_eq, hw_eq, hcard⟩, rfl⟩
      · refine Finset.mem_image.mpr ⟨(w', v'), mem_extPairSet.mpr ⟨hw', hv', hw_eq, hv_eq, ?_⟩,
          Sym2.eq_swap⟩
        rwa [Finset.inter_comm]
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- Maximum number of extensions `E(m, i, s)` over all pairs in `seqOverlapSet n k m i`. -/
noncomputable def extNum (n k m l i s : ℕ) (hml : m ≤ l) : ℕ :=
  (seqOverlapSet n k m i).sup
    (Sym2.lift ⟨fun v w ↦ (extSet n k m l i s hml v w).card,
      fun v w ↦ by dsimp only; rw [extSet_symm]⟩)

theorem extNum_def (n k m l i s : ℕ) (hml : m ≤ l) :
    extNum n k m l i s hml =
      (seqOverlapSet n k m i).sup
        (Sym2.lift ⟨fun v w ↦ (extSet n k m l i s hml v w).card,
          fun v w ↦ by dsimp only; rw [extSet_symm]⟩) := by
  unfold extNum; rfl

theorem card_extSet_le_extNum {n k m l i s : ℕ} {hml : m ≤ l}
    {v w : Fin (m + 1) → (Fin n → Fin k)} (hvw : s(v, w) ∈ seqOverlapSet n k m i) :
    (extSet n k m l i s hml v w).card ≤ extNum n k m l i s hml := by
  rw [extNum_def]
  exact Finset.le_sup (f := Sym2.lift ⟨fun v w ↦ (extSet n k m l i s hml v w).card,
    fun v w ↦ by dsimp only; rw [extSet_symm]⟩) hvw

end TruncAndExtensions

section ExtensionBound

private theorem prod_Icc_split {M : Type*} [CommMonoid M] {a b c : ℕ} (hab : a ≤ b + 1)
    (hbc : b ≤ c) (f : ℕ → M) :
    ∏ j ∈ Finset.Icc a c, f j =
      (∏ j ∈ Finset.Icc a b, f j) * (∏ j ∈ Finset.Icc (b + 1) c, f j) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hbc; clear hbc
  induction t with
  | zero =>
    rw [add_zero, Finset.Icc_eq_empty (by omega : ¬ b + 1 ≤ b), Finset.prod_empty, mul_one]
  | succ t ih =>
    rw [← add_assoc, Finset.prod_Icc_succ_top (by omega),
      Finset.prod_Icc_succ_top (by omega), ih, mul_assoc]

private theorem prod_Icc_succ_bot {M : Type*} [CommMonoid M] {a b : ℕ} (h : a ≤ b)
    (f : ℕ → M) :
    ∏ j ∈ Finset.Icc a b, f j = f a * ∏ j ∈ Finset.Icc (a + 1) b, f j := by
  rw [prod_Icc_split (Nat.le_succ a) h, Finset.Icc_self, Finset.prod_singleton]

private theorem prod_Icc_pred_top {M : Type*} [CommMonoid M] {a b : ℕ} (ha : a ≤ b)
    (hb : 1 ≤ b) (f : ℕ → M) :
    ∏ j ∈ Finset.Icc a b, f j = (∏ j ∈ Finset.Icc a (b - 1), f j) * f b := by
  have h := Finset.prod_Icc_succ_top (by omega : a ≤ (b - 1) + 1) f
  rwa [Nat.sub_add_cancel hb] at h

private theorem card_prefix_ext_trunc {n k m r : ℕ} (hk : 2 ≤ k) (hmr : m ≤ r)
    (hr : r ≤ lCrit n) {v : Fin (m + 1) → (Fin n → Fin k)} (hv : v ∈ seqSpanSet n k m) :
    ((seqSpanSet n k r).filter fun u ↦ seqTrunc hmr u = v).card =
      ∏ t ∈ Finset.Icc (m + 1) r, seqSpanConst n k t := by
  have heq : ((seqSpanSet n k r).filter fun u ↦ seqTrunc hmr u = v) =
      ((seqSpanSet n k r).filter fun u ↦
        ∀ (j : ℕ) (hjm : j < m + 1) (hjr : j < r + 1), u ⟨j, hjr⟩ = v ⟨j, hjm⟩) := by
    ext u; simp only [Finset.mem_filter, seqTrunc_eq_iff hmr]
  rw [heq, card_seqSpan_prefix_extensions hk hmr hr hv]

private theorem seqPrefix_zero_eq_empty {V : Type*} [DecidableEq V] {l : ℕ}
    (v : Fin (l + 1) → V) : seqPrefix v 0 = ∅ := by
  ext x; simp [mem_seqPrefix]

private theorem seqPrefix_succ {V : Type*} [DecidableEq V] {l : ℕ} (v : Fin (l + 1) → V)
    {r : ℕ} (hr : r < l + 1) :
    seqPrefix v (r + 1) = seqPrefix v r ∪ {v ⟨r, hr⟩} := by
  ext x; simp only [mem_seqPrefix, Finset.mem_union, Finset.mem_singleton]
  refine ⟨?_, ?_⟩
  · rintro ⟨j, hj, rfl⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | heq
    · exact Or.inl ⟨j, hlt, rfl⟩
    · exact Or.inr (congrArg v (Fin.ext heq))
  · rintro (⟨j, hj, rfl⟩ | rfl)
    · exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
    · exact ⟨⟨r, hr⟩, Nat.lt_succ_self r, rfl⟩

private theorem not_mem_seqVertices_of_snoc_inj {V : Type*} [DecidableEq V] {r : ℕ}
    {v₀ : Fin (r + 1) → V} {x : V} (hsnoc : Injective (Fin.snoc v₀ x)) :
    x ∉ seqVertices v₀ := by
  intro hx
  obtain ⟨j, hj⟩ := mem_seqVertices.mp hx
  have h1 : (Fin.snoc v₀ x : Fin (r + 2) → V) j.castSucc =
      (Fin.snoc v₀ x : Fin (r + 2) → V) (Fin.last (r + 1)) := by
    rw [Fin.snoc_castSucc, Fin.snoc_last, hj]
  exact Fin.castSucc_ne_last j (hsnoc h1)

private theorem card_inter_prefix_succ_le {V : Type*} [DecidableEq V] {A B : Finset V}
    {x y : V} : ((A ∪ {x}) ∩ (B ∪ {y})).card ≤ (A ∩ B).card + 2 := by
  have hsub : (A ∪ {x}) ∩ (B ∪ {y}) ⊆ (A ∩ B) ∪ {x, y} := by
    intro z hz
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      at hz ⊢
    rcases hz with ⟨hzA | rfl, hzB | rfl⟩
    · exact Or.inl ⟨hzA, hzB⟩
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inl rfl)
  calc ((A ∪ {x}) ∩ (B ∪ {y})).card
      ≤ ((A ∩ B) ∪ {x, y}).card := Finset.card_le_card hsub
    _ ≤ (A ∩ B).card + ({x, y} : Finset V).card := Finset.card_union_le _ _
    _ ≤ (A ∩ B).card + 2 := Nat.add_le_add_left Finset.card_le_two _

private theorem card_inter_prefix_mono {V : Type*} [DecidableEq V] {l : ℕ}
    (v w : Fin (l + 1) → V) {a b : ℕ} (hab : a ≤ b) :
    (seqPrefix v a ∩ seqPrefix w a).card ≤ (seqPrefix v b ∩ seqPrefix w b).card := by
  refine Finset.card_le_card (Finset.inter_subset_inter ?_ ?_)
  · intro x hx; obtain ⟨j, hj, rfl⟩ := mem_seqPrefix.mp hx
    exact mem_seqPrefix.mpr ⟨j, lt_of_lt_of_le hj hab, rfl⟩
  · intro x hx; obtain ⟨j, hj, rfl⟩ := mem_seqPrefix.mp hx
    exact mem_seqPrefix.mpr ⟨j, lt_of_lt_of_le hj hab, rfl⟩

private theorem step1_pair_mem {V : Type*} [DecidableEq V] {A B : Finset V} {x y : V}
    (hxA : x ∉ A) (hyB : y ∉ B)
    (hne : ((A ∪ {x}) ∩ (B ∪ {y})).card ≠ (A ∩ B).card) :
    x ∈ B \ A ∨ y ∈ A \ B ∨ x = y := by
  by_contra hnot; push Not at hnot
  rcases hnot with ⟨hxBA, hyAB, hxy⟩
  have hxB : x ∉ B := fun h ↦ hxBA (Finset.mem_sdiff.mpr ⟨h, hxA⟩)
  have hyA : y ∉ A := fun h ↦ hyAB (Finset.mem_sdiff.mpr ⟨h, hyB⟩)
  have heq : (A ∪ {x}) ∩ (B ∪ {y}) = A ∩ B := by
    ext z; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_singleton]
    refine ⟨?_, fun ⟨hzA, hzB⟩ ↦ ⟨Or.inl hzA, Or.inl hzB⟩⟩
    rintro ⟨hzA | rfl, hzB | rfl⟩
    · exact ⟨hzA, hzB⟩
    · exact (hyA hzA).elim
    · exact (hxB hzB).elim
    · exact (hxy rfl).elim
  exact hne (congrArg Finset.card heq)

private theorem mem_of_inter_union_card_add_two {V : Type*} [DecidableEq V]
    {A B : Finset V} {x y : V}
    (hcard : ((A ∪ {x}) ∩ (B ∪ {y})).card = (A ∩ B).card + 2) : x ∈ B := by
  by_contra hxB
  have hsub : (A ∪ {x}) ∩ (B ∪ {y}) ⊆ (A ∩ B) ∪ {y} := by
    intro z hz
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_singleton] at hz ⊢
    rcases hz with ⟨hzA | rfl, hzB | rfl⟩
    · exact Or.inl ⟨hzA, hzB⟩
    · exact Or.inr rfl
    · exact (hxB hzB).elim
    · exact Or.inr rfl
  have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le (A ∩ B) {y})
  rw [Finset.card_singleton] at hle; omega

private theorem step2_pair_mem {V : Type*} [DecidableEq V] {A B : Finset V} {x y : V}
    (hxA : x ∉ A) (hyB : y ∉ B)
    (hcard : ((A ∪ {x}) ∩ (B ∪ {y})).card = (A ∩ B).card + 2) :
    x ∈ B \ A ∧ y ∈ A \ B := by
  have hxB : x ∈ B := mem_of_inter_union_card_add_two hcard
  have hcard' : ((B ∪ {y}) ∩ (A ∪ {x})).card = (B ∩ A).card + 2 := by
    rw [Finset.inter_comm, Finset.inter_comm B A, hcard]
  have hyA : y ∈ A := mem_of_inter_union_card_add_two hcard'
  exact ⟨Finset.mem_sdiff.mpr ⟨hxB, hxA⟩, Finset.mem_sdiff.mpr ⟨hyA, hyB⟩⟩

private theorem prod_C_sq_le_prod_D_sq {n k a b : ℕ} (ha : 1 ≤ a) (hb : b ≤ lCrit n) :
    ∏ t ∈ Finset.Icc a b, (seqSpanConst n k t : ℝ) ^ 2 ≤
      ∏ t ∈ Finset.Icc a b, D_seq n k t ^ 2 := by
  refine Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _) fun t ht ↦ ?_
  rw [Finset.mem_Icc] at ht
  exact pow_le_pow_left₀ (Nat.cast_nonneg _)
    (seqSpanConst_le_D_seq (le_trans ha ht.1) (le_trans ht.2 hb)) 2

private theorem card_sdiff_eq_sub {n k r i : ℕ} {v0 w0 : Fin (r + 1) → (Fin n → Fin k)}
    (hv0 : v0 ∈ seqSpanSet n k r) (hw0 : w0 ∈ seqSpanSet n k r)
    (hinter : (seqVertices v0 ∩ seqVertices w0).card = i) :
    (seqVertices w0 \ seqVertices v0).card = r + 1 - i ∧
      (seqVertices v0 \ seqVertices w0).card = r + 1 - i := by
  have hA := card_seqVertices_of_isSeqSpanningSeq (mem_seqSpanSet.mp hv0)
  have hB := card_seqVertices_of_isSeqSpanningSeq (mem_seqSpanSet.mp hw0)
  have h1 := Finset.card_sdiff_add_card_inter (seqVertices w0) (seqVertices v0)
  have h2 := Finset.card_sdiff_add_card_inter (seqVertices v0) (seqVertices w0)
  rw [Finset.inter_comm, hinter, hB] at h1
  rw [hinter, hA] at h2
  omega

private theorem extPairSet_step_le {n k m l i s i' s' r : ℕ} (hk : 2 ≤ k)
    (hml : m ≤ l) (hmr : m ≤ r) (hrl : r + 1 ≤ l) (hl : l ≤ lCrit n) (his : i' + s' = i + s)
    {v w : Fin (m + 1) → (Fin n → Fin k)}
    (hv : v ∈ seqSpanSet n k m) (hw : w ∈ seqSpanSet n k m)
    (Step : (Fin (r + 1) → (Fin n → Fin k)) × (Fin (r + 1) → (Fin n → Fin k)) →
      Finset ((Fin n → Fin k) × (Fin n → Fin k)))
    {M : ℕ}
    (hStep_card : ∀ v0 ∈ seqSpanSet n k r, ∀ w0 ∈ seqSpanSet n k r,
      (seqVertices v0 ∩ seqVertices w0).card = i → (Step (v0, w0)).card ≤ M)
    (hStep_mem : ∀ p ∈ extPairSet n k m l i s hml v w,
      (seqPrefix p.1 (r + 1) ∩ seqPrefix p.2 (r + 1)).card = i →
      (seqPrefix p.1 (r + 2) ∩ seqPrefix p.2 (r + 2)).card = i' →
      (p.1 ⟨r + 1, by omega⟩, p.2 ⟨r + 1, by omega⟩) ∈
        Step (seqTrunc (by omega : r ≤ l) p.1, seqTrunc (by omega : r ≤ l) p.2))
    (hStep_valid : ∀ v0 ∈ seqSpanSet n k r, ∀ w0 ∈ seqSpanSet n k r, ∀ xy ∈ Step (v0, w0),
      Fin.snoc v0 xy.1 ∈ seqSpanSet n k (r + 1) ∧
      Fin.snoc w0 xy.2 ∈ seqSpanSet n k (r + 1) ∧
      (seqVertices (Fin.snoc v0 xy.1) ∩ seqVertices (Fin.snoc w0 xy.2)).card = i')
    {B : ℝ} (hB0 : 0 ≤ B)
    (hIH : ∀ v1 ∈ seqSpanSet n k (r + 1), ∀ w1 ∈ seqSpanSet n k (r + 1),
      (seqVertices v1 ∩ seqVertices w1).card = i' →
      ((extPairSet n k (r + 1) l i' s' hrl v1 w1).card : ℝ) ≤ B) :
    (((extPairSet n k m l i s hml v w).filter fun p ↦
        (seqPrefix p.1 (r + 1) ∩ seqPrefix p.2 (r + 1)).card = i ∧
        (seqPrefix p.1 (r + 2) ∩ seqPrefix p.2 (r + 2)).card = i').card : ℝ) ≤
      (∏ t ∈ Finset.Icc (m + 1) r, (seqSpanConst n k t : ℝ) ^ 2) * (M : ℝ) * B := by
  classical
  let Pv := (seqSpanSet n k r).filter fun u ↦ seqTrunc hmr u = v
  let Pw := (seqSpanSet n k r).filter fun u ↦ seqTrunc hmr u = w
  let Good := (Pv ×ˢ Pw).filter fun vw ↦ (seqVertices vw.1 ∩ seqVertices vw.2).card = i
  let T := Good.sigma fun vw ↦ (Step vw).sigma fun xy ↦
    extPairSet n k (r + 1) l i' s' hrl (Fin.snoc vw.1 xy.1) (Fin.snoc vw.2 xy.2)
  let S := (extPairSet n k m l i s hml v w).filter fun p ↦
    (seqPrefix p.1 (r + 1) ∩ seqPrefix p.2 (r + 1)).card = i ∧
    (seqPrefix p.1 (r + 2) ∩ seqPrefix p.2 (r + 2)).card = i'
  have hr_crit : r ≤ lCrit n := by omega
  have hr_le : r ≤ l := by omega
  have hS_le_T : S.card ≤ T.card := by
    let f : ((Fin (l + 1) → (Fin n → Fin k)) × (Fin (l + 1) → (Fin n → Fin k))) →
        Sigma (fun _ : (Fin (r + 1) → (Fin n → Fin k)) × (Fin (r + 1) → (Fin n → Fin k)) ↦
          Sigma fun _ : (Fin n → Fin k) × (Fin n → Fin k) ↦
            (Fin (l + 1) → (Fin n → Fin k)) × (Fin (l + 1) → (Fin n → Fin k))) :=
      fun p ↦ ⟨(seqTrunc hr_le p.1, seqTrunc hr_le p.2),
        (p.1 ⟨r + 1, by omega⟩, p.2 ⟨r + 1, by omega⟩), p⟩
    refine Finset.card_le_card_of_injOn f ?_ (fun _ _ _ _ h ↦ congrArg (fun x ↦ x.2.2) h)
    intro p hp
    simp only [S, Finset.mem_coe, Finset.mem_filter] at hp
    rcases hp with ⟨hp_ext, hpref1, hpref2⟩
    rcases mem_extPairSet.mp hp_ext with ⟨hp1, hp2, ht1, ht2, _⟩
    let v0 := seqTrunc hr_le p.1; let w0 := seqTrunc hr_le p.2
    have hvw_good : (v0, w0) ∈ Good := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr
        ⟨seqTrunc_mem_seqSpanSet hr_le hp1, (seqTrunc_trans hmr hr_le p.1).trans ht1⟩,
       Finset.mem_filter.mpr
        ⟨seqTrunc_mem_seqSpanSet hr_le hp2, (seqTrunc_trans hmr hr_le p.2).trans ht2⟩⟩,
      by rwa [seqVertices_seqTrunc, seqVertices_seqTrunc]⟩
    have hsnoc1 := (seqTrunc_add_one_eq_snoc hrl p.1).symm
    have hsnoc2 := (seqTrunc_add_one_eq_snoc hrl p.2).symm
    have hp_next : p ∈ extPairSet n k (r + 1) l i' s' hrl
        (Fin.snoc v0 (p.1 ⟨r + 1, by omega⟩)) (Fin.snoc w0 (p.2 ⟨r + 1, by omega⟩)) :=
      mem_extPairSet.mpr ⟨hp1, hp2, hsnoc1.symm, hsnoc2.symm, by omega⟩
    exact Finset.mem_coe.mpr (Finset.mem_sigma.mpr ⟨hvw_good,
      Finset.mem_sigma.mpr ⟨hStep_mem p hp_ext hpref1 hpref2, hp_next⟩⟩)
  have hT_bound : (T.card : ℝ) ≤ (Good.card : ℝ) * (M : ℝ) * B := by
    calc (T.card : ℝ)
        = ∑ vw ∈ Good, ∑ xy ∈ Step vw, ((extPairSet n k (r + 1) l i' s' hrl
              (Fin.snoc vw.1 xy.1) (Fin.snoc vw.2 xy.2)).card : ℝ) := by
          simp only [T, Finset.card_sigma, Nat.cast_sum]
      _ ≤ ∑ vw ∈ Good, ∑ _xy ∈ Step vw, B := by
          refine Finset.sum_le_sum fun vw hvw ↦ Finset.sum_le_sum fun xy hxy ↦ ?_
          rw [Finset.mem_filter, Finset.mem_product] at hvw
          obtain ⟨hv1, hw1, hcard1⟩ := hStep_valid vw.1 (Finset.mem_filter.mp hvw.1.1).1
            vw.2 (Finset.mem_filter.mp hvw.1.2).1 xy hxy
          exact hIH _ hv1 _ hw1 hcard1
      _ = ∑ vw ∈ Good, ((Step vw).card : ℝ) * B :=
          Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ _vw ∈ Good, (M : ℝ) * B := by
          refine Finset.sum_le_sum fun vw hvw ↦ ?_
          rw [Finset.mem_filter, Finset.mem_product] at hvw
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
            (hStep_card vw.1 (Finset.mem_filter.mp hvw.1.1).1
              vw.2 (Finset.mem_filter.mp hvw.1.2).1 hvw.2)) hB0
      _ = (Good.card : ℝ) * (M : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hGood_bound : (Good.card : ℝ) ≤
      ∏ t ∈ Finset.Icc (m + 1) r, (seqSpanConst n k t : ℝ) ^ 2 := by
    have h1 : Good.card ≤ Pv.card * Pw.card :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_product Pv Pw)
    calc (Good.card : ℝ) ≤ ((Pv.card * Pw.card : ℕ) : ℝ) := Nat.cast_le.mpr h1
      _ = (∏ t ∈ Finset.Icc (m + 1) r, (seqSpanConst n k t : ℝ)) ^ 2 := by
          rw [card_prefix_ext_trunc hk hmr hr_crit hv, card_prefix_ext_trunc hk hmr hr_crit hw,
            sq]; push_cast; rfl
      _ = _ := (Finset.prod_pow _ 2 _).symm
  calc (S.card : ℝ) ≤ (Good.card : ℝ) * ((M : ℝ) * B) :=
        (Nat.cast_le.mpr hS_le_T).trans (by linarith only [hT_bound])
    _ ≤ (∏ t ∈ Finset.Icc (m + 1) r, (seqSpanConst n k t : ℝ) ^ 2) * ((M : ℝ) * B) :=
        mul_le_mul_of_nonneg_right hGood_bound (mul_nonneg (Nat.cast_nonneg _) hB0)
    _ = _ := by ring

private theorem prod_D_split_step {n k m r l : ℕ} (hmr : m ≤ r) (hrl : r + 1 ≤ l) :
    ∏ t ∈ Finset.Icc (m + 1) l, D_seq n k t ^ 2 =
      (∏ t ∈ Finset.Icc (m + 1) r, D_seq n k t ^ 2) * D_seq n k (r + 1) ^ 2 *
        ∏ t ∈ Finset.Icc (r + 2) l, D_seq n k t ^ 2 := by
  have h1 := prod_Icc_split (by omega : m + 1 ≤ r + 1) (by omega : r ≤ l)
    (fun t ↦ D_seq n k t ^ 2)
  have h2 := prod_Icc_succ_bot hrl (fun t ↦ D_seq n k t ^ 2)
  rw [h1, h2, show r + 1 + 1 = r + 2 by omega]; ring

private theorem step_snoc_data {n k m l i s r i' : ℕ} (hml : m ≤ l) (hrl : r + 1 ≤ l)
    {v w : Fin (m + 1) → (Fin n → Fin k)}
    {p : (Fin (l + 1) → (Fin n → Fin k)) × (Fin (l + 1) → (Fin n → Fin k))}
    (hp : p ∈ extPairSet n k m l i s hml v w)
    (hpref1 : (seqPrefix p.1 (r + 1) ∩ seqPrefix p.2 (r + 1)).card = i)
    (hpref2 : (seqPrefix p.1 (r + 2) ∩ seqPrefix p.2 (r + 2)).card = i') :
    Fin.snoc (seqTrunc (by omega : r ≤ l) p.1) (p.1 ⟨r + 1, by omega⟩) ∈
      seqSpanSet n k (r + 1) ∧
    Fin.snoc (seqTrunc (by omega : r ≤ l) p.2) (p.2 ⟨r + 1, by omega⟩) ∈
      seqSpanSet n k (r + 1) ∧
    (seqVertices (seqTrunc (by omega : r ≤ l) p.1) ∩
      seqVertices (seqTrunc (by omega : r ≤ l) p.2)).card = i ∧
    (seqVertices (Fin.snoc (seqTrunc (by omega : r ≤ l) p.1) (p.1 ⟨r + 1, by omega⟩)) ∩
      seqVertices (Fin.snoc (seqTrunc (by omega : r ≤ l) p.2)
        (p.2 ⟨r + 1, by omega⟩))).card = i' ∧
    p.1 ⟨r + 1, by omega⟩ ∉ seqVertices (seqTrunc (by omega : r ≤ l) p.1) ∧
    p.2 ⟨r + 1, by omega⟩ ∉ seqVertices (seqTrunc (by omega : r ≤ l) p.2) := by
  have hpm := mem_extPairSet.mp hp
  have h1 : Fin.snoc (seqTrunc (by omega : r ≤ l) p.1) (p.1 ⟨r + 1, by omega⟩) =
      seqTrunc hrl p.1 := (seqTrunc_add_one_eq_snoc hrl p.1).symm
  have h2 : Fin.snoc (seqTrunc (by omega : r ≤ l) p.2) (p.2 ⟨r + 1, by omega⟩) =
      seqTrunc hrl p.2 := (seqTrunc_add_one_eq_snoc hrl p.2).symm
  have hs1 : Fin.snoc (seqTrunc (by omega : r ≤ l) p.1) (p.1 ⟨r + 1, by omega⟩) ∈
      seqSpanSet n k (r + 1) := by rw [h1]; exact seqTrunc_mem_seqSpanSet hrl hpm.1
  have hs2 : Fin.snoc (seqTrunc (by omega : r ≤ l) p.2) (p.2 ⟨r + 1, by omega⟩) ∈
      seqSpanSet n k (r + 1) := by rw [h2]; exact seqTrunc_mem_seqSpanSet hrl hpm.2.1
  refine ⟨hs1, hs2, by rwa [seqVertices_seqTrunc, seqVertices_seqTrunc],
    by rwa [h1, h2, seqVertices_seqTrunc, seqVertices_seqTrunc],
    not_mem_seqVertices_of_snoc_inj (mem_seqSpanSet.mp hs1).injective,
    not_mem_seqVertices_of_snoc_inj (mem_seqSpanSet.mp hs2).injective⟩

private theorem extPairSet_step1_bound {n k m l i s r : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k)
    (hml : m ≤ l) (hmr : m ≤ r) (hrl : r + 1 ≤ l) (hl : l ≤ lCrit n)
    (him : i ≤ m + 1) (hs : 1 ≤ s) {v w : Fin (m + 1) → (Fin n → Fin k)}
    (hv : v ∈ seqSpanSet n k m) (hw : w ∈ seqSpanSet n k m)
    (ih : ∀ (m' i' : ℕ) (hm' : m' ≤ l), i' ≤ m' + 1 →
      ∀ v' ∈ seqSpanSet n k m', ∀ w' ∈ seqSpanSet n k m',
        (seqVertices v' ∩ seqVertices w').card = i' →
        ((extPairSet n k m' l i' (s - 1) hm' v' w').card : ℝ) ≤
          (8 : ℝ) ^ (s - 1) * (∏ t ∈ Finset.Icc (m' + 1) l, D_seq n k t ^ 2) *
            Psi n k m' i' (s - 1)) :
    (((extPairSet n k m l i s hml v w).filter fun p ↦
        (seqPrefix p.1 (r + 1) ∩ seqPrefix p.2 (r + 1)).card = i ∧
        (seqPrefix p.1 (r + 2) ∩ seqPrefix p.2 (r + 2)).card = i + 1).card : ℝ) ≤
      (8 : ℝ) ^ (s - 1) * (∏ t ∈ Finset.Icc (m + 1) l, D_seq n k t ^ 2) *
        (((2 * (r + 1 + 1 - i) : ℕ) : ℝ) * Psi n k (r + 1) (i + 1) (s - 1) /
          D_seq n k (r + 1)) := by
  classical
  let extOne := fun u : Fin (r + 1) → (Fin n → Fin k) ↦
    (Finset.univ : Finset (Fin n → Fin k)).filter fun x ↦ Fin.snoc u x ∈ seqSpanSet n k (r + 1)
  let Step := fun vw : (Fin (r + 1) → (Fin n → Fin k)) × (Fin (r + 1) → (Fin n → Fin k)) ↦
    (((seqVertices vw.2 \ seqVertices vw.1) ×ˢ extOne vw.2) ∪
      (extOne vw.1 ×ˢ (seqVertices vw.1 \ seqVertices vw.2)) ∪
      ((extOne vw.1).image fun x ↦ (x, x))).filter fun xy ↦
        Fin.snoc vw.1 xy.1 ∈ seqSpanSet n k (r + 1) ∧
        Fin.snoc vw.2 xy.2 ∈ seqSpanSet n k (r + 1) ∧
        (seqVertices (Fin.snoc vw.1 xy.1) ∩ seqVertices (Fin.snoc vw.2 xy.2)).card = i + 1
  have hrl_crit : r + 1 ≤ lCrit n := by omega
  let B : ℝ := (8 : ℝ) ^ (s - 1) * (∏ t ∈ Finset.Icc (r + 2) l, D_seq n k t ^ 2) *
    Psi n k (r + 1) (i + 1) (s - 1)
  have hB0 : 0 ≤ B :=
    mul_nonneg (mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _))
      (Psi_nonneg n k (r + 1) (i + 1) (s - 1))
  have hstep := extPairSet_step_le (i := i) (s := s) (i' := i + 1) (s' := s - 1)
    hk hml hmr hrl hl (by omega) hv hw Step (M := 2 * (r + 1 + 1 - i) * seqSpanConst n k (r + 1))
    ?_ ?_ ?_ hB0
    (fun v1 hv1 w1 hw1 h1 ↦ ih (r + 1) (i + 1) hrl (by omega) v1 hv1 w1 hw1 h1)
  · have hC_le :=
      prod_C_sq_le_prod_D_sq (n := n) (k := k) (by omega : 1 ≤ m + 1) (by omega : r ≤ lCrit n)
    have hDr_pos : 0 < D_seq n k (r + 1) := D_seq_pos hn hk (r + 1)
    have hCr_le := seqSpanConst_le_D_seq (n := n) (k := k) (by omega : 1 ≤ r + 1) hrl_crit
    have hD_prod :
        (∏ t ∈ Finset.Icc (m + 1) r, D_seq n k t ^ 2) * (seqSpanConst n k (r + 1) : ℝ) *
          (∏ t ∈ Finset.Icc (r + 2) l, D_seq n k t ^ 2) ≤
        (∏ t ∈ Finset.Icc (m + 1) l, D_seq n k t ^ 2) / D_seq n k (r + 1) := by
      rw [prod_D_split_step hmr hrl, le_div_iff₀ hDr_pos]
      have h0 : 0 ≤ (∏ t ∈ Finset.Icc (m + 1) r, D_seq n k t ^ 2) *
          ∏ t ∈ Finset.Icc (r + 2) l, D_seq n k t ^ 2 := by positivity
      have hsq : (seqSpanConst n k (r + 1) : ℝ) * D_seq n k (r + 1) ≤ D_seq n k (r + 1) ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_right hCr_le hDr_pos.le
      nlinarith only [h0, hsq]
    have hpsi0 : 0 ≤ (8 : ℝ) ^ (s - 1) * ((2 * (r + 1 + 1 - i) : ℕ) : ℝ) *
        Psi n k (r + 1) (i + 1) (s - 1) :=
      mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _))
        (Psi_nonneg n k (r + 1) (i + 1) (s - 1))
    calc _ ≤ (∏ t ∈ Finset.Icc (m + 1) r, D_seq n k t ^ 2) *
            ((2 * (r + 1 + 1 - i) * seqSpanConst n k (r + 1) : ℕ) : ℝ) * B :=
          hstep.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hC_le (Nat.cast_nonneg _)) hB0)
      _ = (8 : ℝ) ^ (s - 1) * ((2 * (r + 1 + 1 - i) : ℕ) : ℝ) * Psi n k (r + 1) (i + 1) (s - 1) *
            ((∏ t ∈ Finset.Icc (m + 1) r, D_seq n k t ^ 2) * (seqSpanConst n k (r + 1) : ℝ) *
              ∏ t ∈ Finset.Icc (r + 2) l, D_seq n k t ^ 2) := by
          dsimp only [B]; push_cast; ring
      _ ≤ (8 : ℝ) ^ (s - 1) * ((2 * (r + 1 + 1 - i) : ℕ) : ℝ) * Psi n k (r + 1) (i + 1) (s - 1) *
            ((∏ t ∈ Finset.Icc (m + 1) l, D_seq n k t ^ 2) / D_seq n k (r + 1)) :=
          mul_le_mul_of_nonneg_left hD_prod hpsi0
      _ = _ := by ring
  · intro v0 hv0 w0 hw0 hinter
    obtain ⟨hsd1, hsd2⟩ := card_sdiff_eq_sub hv0 hw0 hinter
    have he1 := card_seqSpan_extensions hk hrl_crit hv0
    have he2 := card_seqSpan_extensions hk hrl_crit hw0
    have hcard_le : (Step (v0, w0)).card ≤
        ((seqVertices w0 \ seqVertices v0) ×ˢ extOne w0).card +
          (extOne v0 ×ˢ (seqVertices v0 \ seqVertices w0)).card +
          ((extOne v0).image fun x ↦ (x, x)).card :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    rw [Finset.card_product, Finset.card_product, hsd1, hsd2, he1, he2] at hcard_le
    have himg : ((extOne v0).image fun x ↦ (x, x)).card ≤ seqSpanConst n k (r + 1) :=
      Finset.card_image_le.trans_eq he1
    have hle : 2 * (r + 1 - i) + 1 ≤ 2 * (r + 1 + 1 - i) := by omega
    nlinarith only [hcard_le, himg, hle]
  · intro p hp hpref1 hpref2
    obtain ⟨hs1, hs2, hinter_vw, hsnoc_i, hxA, hyB⟩ := step_snoc_data hml hrl hp hpref1 hpref2
    have hne_i : ((seqVertices (seqTrunc (by omega : r ≤ l) p.1) ∪ {p.1 ⟨r + 1, by omega⟩}) ∩
        (seqVertices (seqTrunc (by omega : r ≤ l) p.2) ∪ {p.2 ⟨r + 1, by omega⟩})).card ≠
        (seqVertices (seqTrunc (by omega : r ≤ l) p.1) ∩
          seqVertices (seqTrunc (by omega : r ≤ l) p.2)).card := by
      rw [← seqVertices_snoc, ← seqVertices_snoc, hsnoc_i, hinter_vw]; omega
    refine Finset.mem_filter.mpr ⟨?_, hs1, hs2, hsnoc_i⟩
    rcases step1_pair_mem hxA hyB hne_i with h1 | h2 | h3
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_product.mpr
        ⟨h1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs2⟩⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs1⟩, h2⟩))
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨p.1 ⟨r + 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs1⟩, Prod.ext rfl h3⟩)
  · intro _ _ _ _ xy hxy; exact (Finset.mem_filter.mp hxy).2

private theorem extPairSet_step2_bound {n k m l i s r : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k)
    (hml : m ≤ l) (hmr : m ≤ r) (hrl : r + 1 ≤ l) (hl : l ≤ lCrit n)
    (him : i ≤ m + 1) (hs2 : 2 ≤ s) {v w : Fin (m + 1) → (Fin n → Fin k)}
    (hv : v ∈ seqSpanSet n k m) (hw : w ∈ seqSpanSet n k m)
    (ih : ∀ (m' i' : ℕ) (hm' : m' ≤ l), i' ≤ m' + 1 →
      ∀ v' ∈ seqSpanSet n k m', ∀ w' ∈ seqSpanSet n k m',
        (seqVertices v' ∩ seqVertices w').card = i' →
        ((extPairSet n k m' l i' (s - 2) hm' v' w').card : ℝ) ≤
          (8 : ℝ) ^ (s - 2) * (∏ t ∈ Finset.Icc (m' + 1) l, D_seq n k t ^ 2) *
            Psi n k m' i' (s - 2)) :
    (((extPairSet n k m l i s hml v w).filter fun p ↦
        (seqPrefix p.1 (r + 1) ∩ seqPrefix p.2 (r + 1)).card = i ∧
        (seqPrefix p.1 (r + 2) ∩ seqPrefix p.2 (r + 2)).card = i + 2).card : ℝ) ≤
      (8 : ℝ) ^ (s - 1) * (∏ t ∈ Finset.Icc (m + 1) l, D_seq n k t ^ 2) *
        ((((r + 1 : ℕ) : ℝ) - (i : ℝ)) ^ 2 * Psi n k (r + 1) (i + 2) (s - 2) /
          (8 * D_seq n k (r + 1) ^ 2)) := by
  classical
  let Step := fun vw : (Fin (r + 1) → (Fin n → Fin k)) × (Fin (r + 1) → (Fin n → Fin k)) ↦
    ((seqVertices vw.2 \ seqVertices vw.1) ×ˢ (seqVertices vw.1 \ seqVertices vw.2)).filter
      fun xy ↦
        Fin.snoc vw.1 xy.1 ∈ seqSpanSet n k (r + 1) ∧
        Fin.snoc vw.2 xy.2 ∈ seqSpanSet n k (r + 1) ∧
        (seqVertices (Fin.snoc vw.1 xy.1) ∩ seqVertices (Fin.snoc vw.2 xy.2)).card = i + 2
  let B : ℝ := (8 : ℝ) ^ (s - 2) * (∏ t ∈ Finset.Icc (r + 2) l, D_seq n k t ^ 2) *
    Psi n k (r + 1) (i + 2) (s - 2)
  have hB0 : 0 ≤ B :=
    mul_nonneg (mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _))
      (Psi_nonneg n k (r + 1) (i + 2) (s - 2))
  have hstep := extPairSet_step_le (i := i) (s := s) (i' := i + 2) (s' := s - 2)
    hk hml hmr hrl hl (by omega) hv hw Step (M := (r + 1 - i) ^ 2) ?_ ?_ ?_ hB0 ?_
  · have hC_le :=
      prod_C_sq_le_prod_D_sq (n := n) (k := k) (by omega : 1 ≤ m + 1) (by omega : r ≤ lCrit n)
    have hDr_pos : 0 < D_seq n k (r + 1) := D_seq_pos hn hk (r + 1)
    have hD_prod : (∏ t ∈ Finset.Icc (m + 1) r, D_seq n k t ^ 2) *
        (∏ t ∈ Finset.Icc (r + 2) l, D_seq n k t ^ 2) =
        (∏ t ∈ Finset.Icc (m + 1) l, D_seq n k t ^ 2) / D_seq n k (r + 1) ^ 2 := by
      rw [prod_D_split_step hmr hrl]; field_simp [hDr_pos.ne']
    have h8_pow : (8 : ℝ) ^ (s - 2) = (8 : ℝ) ^ (s - 1) / 8 := by
      rw [show s - 1 = (s - 2) + 1 by omega, pow_succ]; ring
    calc _ ≤ (∏ t ∈ Finset.Icc (m + 1) r, D_seq n k t ^ 2) *
            (((r + 1 - i) ^ 2 : ℕ) : ℝ) * B :=
          hstep.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hC_le (Nat.cast_nonneg _)) hB0)
      _ = (8 : ℝ) ^ (s - 2) *
            ((∏ t ∈ Finset.Icc (m + 1) r, D_seq n k t ^ 2) *
              ∏ t ∈ Finset.Icc (r + 2) l, D_seq n k t ^ 2) *
            ((((r + 1 : ℕ) : ℝ) - (i : ℝ)) ^ 2 * Psi n k (r + 1) (i + 2) (s - 2)) := by
          dsimp only [B]; push_cast [Nat.cast_sub (by omega : i ≤ r + 1)]; ring
      _ = _ := by rw [hD_prod, h8_pow]; ring
  · intro v0 hv0 w0 hw0 hinter
    obtain ⟨hsd1, hsd2⟩ := card_sdiff_eq_sub hv0 hw0 hinter
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq
      (by rw [Finset.card_product, hsd1, hsd2, sq])
  · intro p hp hpref1 hpref2
    obtain ⟨hs1, hs2, hinter_vw, hsnoc_i, hxA, hyB⟩ := step_snoc_data hml hrl hp hpref1 hpref2
    have hcard_un : ((seqVertices (seqTrunc (by omega : r ≤ l) p.1) ∪ {p.1 ⟨r + 1, by omega⟩}) ∩
        (seqVertices (seqTrunc (by omega : r ≤ l) p.2) ∪ {p.2 ⟨r + 1, by omega⟩})).card =
        (seqVertices (seqTrunc (by omega : r ≤ l) p.1) ∩
          seqVertices (seqTrunc (by omega : r ≤ l) p.2)).card + 2 := by
      rw [← seqVertices_snoc, ← seqVertices_snoc, hsnoc_i, hinter_vw]
    obtain ⟨hxBA, hyAB⟩ := step2_pair_mem hxA hyB hcard_un
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxBA, hyAB⟩, hs1, hs2, hsnoc_i⟩
  · intro _ _ _ _ xy hxy; exact (Finset.mem_filter.mp hxy).2
  · intro v1 hv1 w1 hw1 hcard1
    have hcard_le : i + 2 ≤ (seqVertices v1).card := by
      rw [← hcard1]; exact Finset.card_le_card Finset.inter_subset_left
    rw [card_seqVertices_of_isSeqSpanningSeq (mem_seqSpanSet.mp hv1)] at hcard_le
    exact ih (r + 1) (i + 2) hrl hcard_le v1 hv1 w1 hw1 hcard1

/-- Uniform bound on ordered overlap extensions `extPairSet`
(`\label{lem:bound:seqoverlap:extensions}` part (b)). -/
theorem card_extPairSet_le {n k m l i s : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k)
    (hml : m ≤ l) (hl : l ≤ lCrit n) (him : i ≤ m + 1)
    {v w : Fin (m + 1) → (Fin n → Fin k)}
    (hv : v ∈ seqSpanSet n k m) (hw : w ∈ seqSpanSet n k m)
    (hinter : (seqVertices v ∩ seqVertices w).card = i) :
    ((extPairSet n k m l i s hml v w).card : ℝ) ≤
      (8 : ℝ) ^ s * (∏ j ∈ Finset.Icc (m + 1) l, D_seq n k j ^ 2) * Psi n k m i s := by
  induction s using Nat.strong_induction_on generalizing m i with
  | ind s ih =>
    rcases eq_or_ne s 0 with rfl | hs0
    · rw [pow_zero, one_mul, Psi_zero, mul_one]
      let Pv := (seqSpanSet n k l).filter fun v' ↦ seqTrunc hml v' = v
      let Pw := (seqSpanSet n k l).filter fun w' ↦ seqTrunc hml w' = w
      have hsub : extPairSet n k m l i 0 hml v w ⊆ Pv ×ˢ Pw := by
        intro p hp; rw [mem_extPairSet] at hp
        exact Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨hp.1, hp.2.2.1⟩, Finset.mem_filter.mpr ⟨hp.2.1, hp.2.2.2.1⟩⟩
      have hle : ((extPairSet n k m l i 0 hml v w).card : ℝ) ≤
          ∏ j ∈ Finset.Icc (m + 1) l, (seqSpanConst n k j : ℝ) ^ 2 := by
        calc ((extPairSet n k m l i 0 hml v w).card : ℝ)
            ≤ ((Pv.card * Pw.card : ℕ) : ℝ) :=
              Nat.cast_le.mpr ((Finset.card_le_card hsub).trans_eq (Finset.card_product Pv Pw))
          _ = (∏ j ∈ Finset.Icc (m + 1) l, (seqSpanConst n k j : ℝ)) ^ 2 := by
              rw [card_prefix_ext_trunc hk hml hl hv, card_prefix_ext_trunc hk hml hl hw, sq]
              push_cast; rfl
          _ = _ := (Finset.prod_pow _ 2 _).symm
      exact hle.trans (prod_C_sq_le_prod_D_sq (by omega) hl)
    · have hs1 : 1 ≤ s := Nat.pos_of_ne_zero hs0
      have hD0 : 0 ≤ ∏ j ∈ Finset.Icc (m + 1) l, D_seq n k j ^ 2 :=
        Finset.prod_nonneg fun _ _ ↦ sq_nonneg _
      rcases eq_or_lt_of_le hml with rfl | hmlt
      · have hempty : extPairSet n k m m i s hml v w = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro p hp; rw [mem_extPairSet] at hp
          have hp1 := hp.2.2.1; have hp2 := hp.2.2.2.1
          rw [seqTrunc_self] at hp1 hp2; rw [hp1, hp2, hinter] at hp; omega
        rw [hempty, Finset.card_empty, Nat.cast_zero]
        exact mul_nonneg (mul_nonneg (by positivity) hD0) (Psi_nonneg n k m i s)
      · let S1 := fun r : ℕ ↦ (extPairSet n k m l i s hml v w).filter fun p ↦
          (seqPrefix p.1 (r + 1) ∩ seqPrefix p.2 (r + 1)).card = i ∧
          (seqPrefix p.1 (r + 2) ∩ seqPrefix p.2 (r + 2)).card = i + 1
        let S2 := fun r : ℕ ↦ (extPairSet n k m l i s hml v w).filter fun p ↦
          (seqPrefix p.1 (r + 1) ∩ seqPrefix p.2 (r + 1)).card = i ∧
          (seqPrefix p.1 (r + 2) ∩ seqPrefix p.2 (r + 2)).card = i + 2
        have hcover : extPairSet n k m l i s hml v w ⊆
            (Finset.Icc m (l - 1)).biUnion S1 ∪
              (if 2 ≤ s then (Finset.Icc m (l - 1)).biUnion S2 else ∅) := by
          intro p hp
          rcases mem_extPairSet.mp hp with ⟨_, _, ht1, ht2, hcard_is⟩
          let J := (Finset.Icc (m + 1) l).filter fun j ↦
            i < (seqPrefix p.1 (j + 1) ∩ seqPrefix p.2 (j + 1)).card
          have hlJ : l ∈ J := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, ?_⟩
            rw [← seqVertices_eq_seqPrefix_succ p.1, ← seqVertices_eq_seqPrefix_succ p.2,
              hcard_is]; omega
          let jstar := J.min' ⟨l, hlJ⟩
          have hj_mem := Finset.min'_mem J ⟨l, hlJ⟩
          rw [Finset.mem_filter, Finset.mem_Icc] at hj_mem
          rcases hj_mem with ⟨⟨hj_low, hj_high⟩, hj_gt⟩
          let r := jstar - 1
          have hr_mem : r ∈ Finset.Icc m (l - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          have hpref_m : (seqPrefix p.1 (m + 1) ∩ seqPrefix p.2 (m + 1)).card = i := by
            rw [← seqVertices_seqTrunc hml p.1, ← seqVertices_seqTrunc hml p.2, ht1, ht2, hinter]
          have hpref_r : (seqPrefix p.1 (r + 1) ∩ seqPrefix p.2 (r + 1)).card = i := by
            apply le_antisymm
            · by_cases hrm : r = m
              · rw [hrm, hpref_m]
              · have hrJ : r ∉ J := fun h ↦ absurd (Finset.min'_le J r h) (by omega)
                rw [Finset.mem_filter, Finset.mem_Icc, not_and] at hrJ
                have hr_le := hrJ ⟨by omega, by omega⟩; omega
            · rw [← hpref_m]; exact card_inter_prefix_mono p.1 p.2 (by omega)
          have hstep2 : (seqPrefix p.1 (r + 2) ∩ seqPrefix p.2 (r + 2)).card ≤
              (seqPrefix p.1 (r + 1) ∩ seqPrefix p.2 (r + 1)).card + 2 := by
            rw [seqPrefix_succ p.1 (by omega), seqPrefix_succ p.2 (by omega)]
            exact card_inter_prefix_succ_le
          rw [hpref_r] at hstep2; rw [show jstar + 1 = r + 2 by omega] at hj_gt
          rcases Nat.lt_or_eq_of_le hstep2 with hlt2 | heq2
          · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
              ⟨r, hr_mem, Finset.mem_filter.mpr ⟨hp, hpref_r, by omega⟩⟩)
          · have hle_is : (seqPrefix p.1 (r + 2) ∩ seqPrefix p.2 (r + 2)).card ≤ i + s := by
              rw [← hcard_is, seqVertices_eq_seqPrefix_succ p.1,
                seqVertices_eq_seqPrefix_succ p.2]
              exact card_inter_prefix_mono p.1 p.2 (by omega)
            have hs2 : 2 ≤ s := by omega
            refine Finset.mem_union_right _ ?_
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd hs2 h)]
            exact Finset.mem_biUnion.mpr ⟨r, hr_mem, Finset.mem_filter.mpr ⟨hp, hpref_r, heq2⟩⟩
        have hcard_split : ((extPairSet n k m l i s hml v w).card : ℝ) ≤
            (∑ r ∈ Finset.Icc m (l - 1), ((S1 r).card : ℝ)) +
              (if 2 ≤ s then ∑ r ∈ Finset.Icc m (l - 1), ((S2 r).card : ℝ) else 0) := by
          have hnat := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
          have h1 : ((Finset.Icc m (l - 1)).biUnion S1).card ≤
              ∑ r ∈ Finset.Icc m (l - 1), (S1 r).card := Finset.card_biUnion_le
          by_cases hs2 : 2 ≤ s
          · have h2 : ((Finset.Icc m (l - 1)).biUnion S2).card ≤
                ∑ r ∈ Finset.Icc m (l - 1), (S2 r).card := Finset.card_biUnion_le
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd hs2 h)] at hnat ⊢
            exact_mod_cast hnat.trans (Nat.add_le_add h1 h2)
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hs2)] at hnat ⊢
            rw [Finset.card_empty, add_zero] at hnat; exact_mod_cast hnat.trans h1
        have hsum1 : ∑ r ∈ Finset.Icc m (l - 1), ((S1 r).card : ℝ) ≤
            (8 : ℝ) ^ (s - 1) * (∏ t ∈ Finset.Icc (m + 1) l, D_seq n k t ^ 2) *
              ∑ r ∈ Finset.Icc m (l - 1),
                (((2 * (r + 1 + 1 - i) : ℕ) : ℝ) * Psi n k (r + 1) (i + 1) (s - 1) /
                  D_seq n k (r + 1)) := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun r hr ↦ ?_
          rw [Finset.mem_Icc] at hr
          exact extPairSet_step1_bound hn hk hml hr.1 (by omega) hl him hs1 hv hw
            (fun _ _ hm' him' _ hv' _ hw' hi'' ↦
              ih (s - 1) (by omega) hm' him' hv' hw' hi'')
        have hsum2 : (if 2 ≤ s then ∑ r ∈ Finset.Icc m (l - 1), ((S2 r).card : ℝ) else 0) ≤
            (8 : ℝ) ^ (s - 1) * (∏ t ∈ Finset.Icc (m + 1) l, D_seq n k t ^ 2) *
              ∑ r ∈ Finset.Icc m (l - 1), (if 2 ≤ s then
                  (((r + 1 : ℕ) : ℝ) - (i : ℝ)) ^ 2 * Psi n k (r + 1) (i + 2) (s - 2) /
                    (8 * D_seq n k (r + 1) ^ 2) else 0) := by
          by_cases hs2 : 2 ≤ s
          · simp only [ite_eq_left_iff.mpr (fun h ↦ absurd hs2 h)]; rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun r hr ↦ ?_; rw [Finset.mem_Icc] at hr
            exact extPairSet_step2_bound hn hk hml hr.1 (by omega) hl him hs2 hv hw
              (fun _ _ hm' him' _ hv' _ hw' hi'' ↦
                ih (s - 2) (by omega) hm' him' hv' hw' hi'')
          · simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hs2), Finset.sum_const_zero,
              mul_zero, le_refl]
        have hshift :
            (∑ r ∈ Finset.Icc m (l - 1),
              (((2 * (r + 1 + 1 - i) : ℕ) : ℝ) * Psi n k (r + 1) (i + 1) (s - 1) /
                D_seq n k (r + 1) +
                if 2 ≤ s then (((r + 1 : ℕ) : ℝ) - (i : ℝ)) ^ 2 *
                  Psi n k (r + 1) (i + 2) (s - 2) / (8 * D_seq n k (r + 1) ^ 2) else 0)) =
            ∑ j ∈ Finset.Icc (m + 1) l,
              (((2 * (j + 1 - i) : ℕ) : ℝ) * Psi n k j (i + 1) (s - 1) / D_seq n k j +
                if 2 ≤ s then
                  ((j - i : ℝ) ^ 2 * Psi n k j (i + 2) (s - 2) / (8 * D_seq n k j ^ 2))
                else 0) := by
          refine Finset.sum_bij (fun r _ ↦ r + 1) ?_ ?_ ?_ ?_
          · intro r hr; rw [Finset.mem_Icc] at hr ⊢; omega
          · intro _ _ _ _ h; omega
          · intro j hj; rw [Finset.mem_Icc] at hj
            exact ⟨j - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro _ _; rfl
        have haux := lem_bound_auxfunc_b hn hk him hs1 (l := l)
        calc ((extPairSet n k m l i s hml v w).card : ℝ)
            ≤ (8 : ℝ) ^ (s - 1) * (∏ t ∈ Finset.Icc (m + 1) l, D_seq n k t ^ 2) *
                ∑ j ∈ Finset.Icc (m + 1) l,
                  (((2 * (j + 1 - i) : ℕ) : ℝ) * Psi n k j (i + 1) (s - 1) / D_seq n k j +
                    if 2 ≤ s then
                      ((j - i : ℝ) ^ 2 * Psi n k j (i + 2) (s - 2) / (8 * D_seq n k j ^ 2))
                    else 0) := by
              rw [← hshift, Finset.sum_add_distrib]; linarith
          _ ≤ (8 : ℝ) ^ (s - 1) * (∏ t ∈ Finset.Icc (m + 1) l, D_seq n k t ^ 2) *
                (8 * Psi n k m i s) :=
              mul_le_mul_of_nonneg_left haux (mul_nonneg (by positivity) hD0)
          _ = (8 : ℝ) ^ s * (∏ t ∈ Finset.Icc (m + 1) l, D_seq n k t ^ 2) * Psi n k m i s := by
              rw [show s = (s - 1) + 1 by omega, pow_succ]
              simp only [Nat.add_sub_cancel]; ring

theorem card_extSet_le {n k m l i s : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k)
    (hml : m ≤ l) (hl : l ≤ lCrit n) (him : i ≤ m + 1)
    {v w : Fin (m + 1) → (Fin n → Fin k)}
    (hv : v ∈ seqSpanSet n k m) (hw : w ∈ seqSpanSet n k m)
    (hinter : (seqVertices v ∩ seqVertices w).card = i) :
    ((extSet n k m l i s hml v w).card : ℝ) ≤
      (8 : ℝ) ^ s * (∏ j ∈ Finset.Icc (m + 1) l, D_seq n k j ^ 2) * Psi n k m i s :=
  (Nat.cast_le.mpr (card_extSet_le_card_extPairSet n k m l i s hml v w)).trans
    (card_extPairSet_le hn hk hml hl him hv hw hinter)

/-- **Lemma (`\label{lem:bound:seqoverlap:extensions}` (b))**: uniform upper bound on `E(m, i, s)`
(`eq:bound:seqoverlap:auxiliary`). Part (a) is `seqSpanConst_le_D_seq` in `UpperOverlap`. -/
theorem lem_bound_seqoverlap_extensions {n k m l i s : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k)
    (hml : m ≤ l) (hl : l ≤ lCrit n) (him : i ≤ m + 1) :
    (extNum n k m l i s hml : ℝ) ≤
      (8 : ℝ) ^ s * (∏ j ∈ Finset.Icc (m + 1) l, D_seq n k j ^ 2) * Psi n k m i s := by
  let f : Sym2 (Fin (m + 1) → (Fin n → Fin k)) → ℕ :=
    Sym2.lift ⟨fun v w ↦ (extSet n k m l i s hml v w).card,
      fun v w ↦ by dsimp only; rw [extSet_symm]⟩
  have hRHS0 : 0 ≤ (8 : ℝ) ^ s * (∏ j ∈ Finset.Icc (m + 1) l, D_seq n k j ^ 2) * Psi n k m i s :=
    mul_nonneg (mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _))
      (Psi_nonneg n k m i s)
  rw [extNum_def]; change (((seqOverlapSet n k m i).sup f : ℕ) : ℝ) ≤ _
  rcases (seqOverlapSet n k m i).eq_empty_or_nonempty with hemp | hne
  · rw [hemp, Finset.sup_empty, bot_eq_zero, Nat.cast_zero]; exact hRHS0
  · obtain ⟨q, hq_mem, hq_sup⟩ := Finset.exists_mem_eq_sup (seqOverlapSet n k m i) hne f
    rw [hq_sup]; induction q using Sym2.ind with
    | _ v w => rw [mem_seqOverlapSet] at hq_mem
               exact card_extSet_le hn hk hml hl him hq_mem.1 hq_mem.2.1 hq_mem.2.2

end ExtensionBound

section ProdDSeqBound

private theorem seqSpanConst_step_identities {n k j : ℕ} (hj1 : 1 ≤ j)
    (hj2 : j + 1 ≤ lCrit n) :
    2 * seqSpanConst n k j =
      (n - 2 * j + 2) * (n - 2 * j + 1) * ((k - 1) ^ 2 * k ^ (2 * j - 2)) ∧
    2 * seqSpanConst n k (j + 1) =
      (n - 2 * j) * (n - 2 * j - 1) * k ^ 2 * ((k - 1) ^ 2 * k ^ (2 * j - 2)) := by
  have h2j : 2 * j + 2 ≤ n := by rw [lCrit_def] at hj2; omega
  rw [seqSpanConst_def, seqSpanConst_def]
  have hc1 : Nat.choose (n + 2 - 2 * j) 2 * 2 = (n - 2 * j + 2) * (n - 2 * j + 1) := by
    rw [show n + 2 - 2 * j = n - 2 * j + 2 by omega, Nat.choose_two_right]
    exact Nat.div_mul_cancel (Nat.even_mul_pred_self (n - 2 * j + 2)).two_dvd
  have hc2 : Nat.choose (n + 2 - 2 * (j + 1)) 2 * 2 = (n - 2 * j) * (n - 2 * j - 1) := by
    rw [show n + 2 - 2 * (j + 1) = n - 2 * j by omega, Nat.choose_two_right]
    exact Nat.div_mul_cancel (Nat.even_mul_pred_self (n - 2 * j)).two_dvd
  have hk_pow : k ^ (2 * (j + 1) - 2) = k ^ (2 * j - 2) * k ^ 2 := by
    rw [← pow_add, show 2 * (j + 1) - 2 = (2 * j - 2) + 2 by omega]
  refine ⟨by rw [show 2 * (Nat.choose (n + 2 - 2 * j) 2 * (k - 1) ^ 2 * k ^ (2 * j - 2)) =
        (Nat.choose (n + 2 - 2 * j) 2 * 2) * ((k - 1) ^ 2 * k ^ (2 * j - 2)) by ring, hc1],
    by rw [show 2 * (Nat.choose (n + 2 - 2 * (j + 1)) 2 * (k - 1) ^ 2 * k ^ (2 * (j + 1) - 2)) =
        (Nat.choose (n + 2 - 2 * (j + 1)) 2 * 2) * k ^ (2 * (j + 1) - 2) *
          (k - 1) ^ 2 by ring, hc2, hk_pow]; ring⟩

private theorem seqSpanConst_mul_le_mul_succ {n k j a b : ℕ} (hk : 2 ≤ k) (hj1 : 1 ≤ j)
    (hj2 : j + 1 ≤ lCrit n)
    (hr : a * ((n - 2 * j + 2) * (n - 2 * j + 1)) ≤
      4 * b * ((n - 2 * j) * (n - 2 * j - 1))) :
    a * seqSpanConst n k j ≤ b * seqSpanConst n k (j + 1) := by
  obtain ⟨h1, h2⟩ := seqSpanConst_step_identities (n := n) hj1 hj2
  have hk2 : 4 ≤ k ^ 2 := by nlinarith
  have hmul : 2 * (a * seqSpanConst n k j) ≤ 2 * (b * seqSpanConst n k (j + 1)) := by
    rw [show 2 * (a * seqSpanConst n k j) = a * (2 * seqSpanConst n k j) by ring,
      show 2 * (b * seqSpanConst n k (j + 1)) = b * (2 * seqSpanConst n k (j + 1)) by ring,
      h1, h2]
    calc a * ((n - 2 * j + 2) * (n - 2 * j + 1) * ((k - 1) ^ 2 * k ^ (2 * j - 2)))
        = a * ((n - 2 * j + 2) * (n - 2 * j + 1)) * ((k - 1) ^ 2 * k ^ (2 * j - 2)) := by ring
      _ ≤ 4 * b * ((n - 2 * j) * (n - 2 * j - 1)) * ((k - 1) ^ 2 * k ^ (2 * j - 2)) :=
          Nat.mul_le_mul_right _ hr
      _ = b * ((n - 2 * j) * (n - 2 * j - 1) * 4 * ((k - 1) ^ 2 * k ^ (2 * j - 2))) := by ring
      _ ≤ b * ((n - 2 * j) * (n - 2 * j - 1) * k ^ 2 * ((k - 1) ^ 2 * k ^ (2 * j - 2))) := by
          gcongr
  omega

private theorem seqSpanConst_le_two_mul_succ {n k j : ℕ} (hk : 2 ≤ k) (hj1 : 1 ≤ j)
    (hj2 : j + 1 ≤ lCrit n) : seqSpanConst n k j ≤ 2 * seqSpanConst n k (j + 1) := by
  have h2j : 2 * j + 2 ≤ n := by rw [lCrit_def] at hj2; omega
  have hr : 1 * ((n - 2 * j + 2) * (n - 2 * j + 1)) ≤
      4 * 2 * ((n - 2 * j) * (n - 2 * j - 1)) := by
    have hr2 : 2 ≤ n - 2 * j := by omega
    zify [show 1 ≤ n - 2 * j by omega] at hr2 ⊢; nlinarith
  simpa using seqSpanConst_mul_le_mul_succ hk hj1 hj2 hr

private theorem seqSpanConst_le_succ {n k j : ℕ} (hk : 2 ≤ k) (hj1 : 1 ≤ j)
    (hj2 : j + 2 ≤ lCrit n) : seqSpanConst n k j ≤ seqSpanConst n k (j + 1) := by
  have h2j : 2 * j + 4 ≤ n := by rw [lCrit_def] at hj2; omega
  have hr : 1 * ((n - 2 * j + 2) * (n - 2 * j + 1)) ≤
      4 * 1 * ((n - 2 * j) * (n - 2 * j - 1)) := by
    have hr4 : 4 ≤ n - 2 * j := by omega
    zify [show 1 ≤ n - 2 * j by omega] at hr4 ⊢; nlinarith
  simpa using seqSpanConst_mul_le_mul_succ hk hj1 (by omega) hr

private theorem three_mul_seqSpanConst_le_succ {n k j : ℕ} (hk : 2 ≤ k) (hj1 : 1 ≤ j)
    (hj7 : j + 7 ≤ lCrit n) : 3 * seqSpanConst n k j ≤ seqSpanConst n k (j + 1) := by
  have h2j : 2 * j + 14 ≤ n := by rw [lCrit_def] at hj7; omega
  have hr : 3 * ((n - 2 * j + 2) * (n - 2 * j + 1)) ≤
      4 * 1 * ((n - 2 * j) * (n - 2 * j - 1)) := by
    have hr14 : 14 ≤ n - 2 * j := by omega
    zify [show 1 ≤ n - 2 * j by omega] at hr14 ⊢; nlinarith
  simpa using seqSpanConst_mul_le_mul_succ hk hj1 (by omega) hr

private theorem D_seq_eq_of_le_j0 {n k j : ℕ} (hk : 2 ≤ k) (hj1 : 1 ≤ j)
    (hj0 : j ≤ max 1 (lCrit n - 6)) : D_seq n k j = (seqSpanConst n k j : ℝ) := by
  rcases le_or_gt (lCrit n) 6 with h6 | h7
  · have hj_eq : j = 1 := by omega
    rw [hj_eq, D_seq_one]
  · have h6 : j + 6 ≤ lCrit n := by omega
    induction j with
    | zero => omega
    | succ r ih =>
      cases r with
      | zero => rw [D_seq_one]
      | succ r =>
        have hih := ih (by omega) (by omega) (by omega)
        have hratio : 3 * (seqSpanConst n k (r + 1) : ℝ) ≤ (seqSpanConst n k (r + 2) : ℝ) := by
          exact_mod_cast
            three_mul_seqSpanConst_le_succ hk (by omega) (by omega : r + 1 + 7 ≤ lCrit n)
        rw [D_seq_add_two, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : r + 2 ≤ lCrit n) h),
          hih, max_eq_left hratio]

private theorem D_seq_le_three_pow_of_lt_lCrit {n k t : ℕ} (hk : 2 ≤ k)
    (ht : max 1 (lCrit n - 6) + t < lCrit n) :
    D_seq n k (max 1 (lCrit n - 6) + t) ≤
      (3 : ℝ) ^ t * (seqSpanConst n k (max 1 (lCrit n - 6) + t) : ℝ) := by
  let j0 := max 1 (lCrit n - 6)
  change D_seq n k (j0 + t) ≤ (3 : ℝ) ^ t * (seqSpanConst n k (j0 + t) : ℝ)
  induction t with
  | zero => rw [add_zero, pow_zero, one_mul]; exact (D_seq_eq_of_le_j0 hk (by omega) le_rfl).le
  | succ t ih =>
    have hprev := ih (by omega)
    have hstep : (seqSpanConst n k (j0 + t) : ℝ) ≤ (seqSpanConst n k (j0 + t + 1) : ℝ) := by
      exact_mod_cast seqSpanConst_le_succ hk (by omega) (by omega : j0 + t + 2 ≤ lCrit n)
    have hrhs_ge : (seqSpanConst n k (j0 + t + 1) : ℝ) ≤
        (3 : ℝ) ^ (t + 1) * (seqSpanConst n k (j0 + t + 1) : ℝ) :=
      le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_pow₀ (by norm_num))
    have hD : D_seq n k (j0 + (t + 1)) =
        max (seqSpanConst n k (j0 + t + 1) : ℝ) (3 * D_seq n k (j0 + t)) := by
      have hj01 : 1 ≤ j0 := le_max_left _ _
      rw [show j0 + (t + 1) = (j0 + t - 1) + 2 by omega, D_seq_add_two,
        ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : j0 + t - 1 + 2 ≤ lCrit n) h),
        show j0 + t - 1 + 2 = j0 + t + 1 by omega, show j0 + t - 1 + 1 = j0 + t by omega]
    rw [hD]; refine max_le hrhs_ge ?_
    calc 3 * D_seq n k (j0 + t)
        ≤ 3 * ((3 : ℝ) ^ t * (seqSpanConst n k (j0 + t) : ℝ)) := by linarith
      _ = (3 : ℝ) ^ (t + 1) * (seqSpanConst n k (j0 + t) : ℝ) := by rw [pow_succ']; ring
      _ ≤ (3 : ℝ) ^ (t + 1) * (seqSpanConst n k (j0 + t + 1) : ℝ) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)

private theorem D_seq_lCrit_le {n k : ℕ} (hk : 2 ≤ k) (hgt : max 1 (lCrit n - 6) < lCrit n) :
    D_seq n k (lCrit n) ≤ (3 : ℝ) ^ 7 * (seqSpanConst n k (lCrit n) : ℝ) := by
  let j0 := max 1 (lCrit n - 6); have h1 : 1 ≤ j0 := le_max_left _ _
  let p := lCrit n - 1; let t := p - j0
  have hpt : j0 + t = p := by omega
  have hD_p : D_seq n k p ≤ (3 : ℝ) ^ 5 * (seqSpanConst n k p : ℝ) := by
    have hp := D_seq_le_three_pow_of_lt_lCrit hk (by rw [hpt]; omega)
    rw [hpt] at hp
    exact hp.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega))
      (Nat.cast_nonneg _))
  have hC_p : (seqSpanConst n k p : ℝ) ≤ 2 * (seqSpanConst n k (lCrit n) : ℝ) := by
    have hnat := seqSpanConst_le_two_mul_succ hk (by omega : 1 ≤ p) (by omega : p + 1 ≤ lCrit n)
    rw [show p + 1 = lCrit n by omega] at hnat; exact_mod_cast hnat
  have hD_crit : D_seq n k (lCrit n) =
      max (seqSpanConst n k (lCrit n) : ℝ) (3 * D_seq n k p) := by
    have h2 : 2 ≤ lCrit n := by omega
    rw [show lCrit n = (lCrit n - 2) + 2 by omega, D_seq_add_two,
      ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : lCrit n - 2 + 2 ≤ lCrit n) h),
      show lCrit n - 2 + 2 = lCrit n by omega, show lCrit n - 2 + 1 = p by omega]
  rw [hD_crit]; refine max_le (le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num)) ?_
  calc 3 * D_seq n k p
      ≤ 3 * ((3 : ℝ) ^ 5 * (seqSpanConst n k p : ℝ)) := by linarith only [hD_p]
    _ ≤ 3 * ((3 : ℝ) ^ 5 * (2 * (seqSpanConst n k (lCrit n) : ℝ))) := by linarith only [hC_p]
    _ ≤ (3 : ℝ) ^ 7 * (seqSpanConst n k (lCrit n) : ℝ) := by
        linarith only [show (0 : ℝ) ≤ (seqSpanConst n k (lCrit n) : ℝ) by positivity]

/-- Product bound comparing `D_seq` against `seqSpanConst`
(`eq:Dj`, universal `3^44` constant). -/
theorem prod_D_seq_le {n k l : ℕ} (hk : 2 ≤ k) (hl : l ≤ lCrit n) :
    ∏ j ∈ Finset.Icc 1 l, D_seq n k j ^ 2 ≤
      (3 : ℝ) ^ 44 * ∏ j ∈ Finset.Icc 1 l, (seqSpanConst n k j : ℝ) ^ 2 := by
  let j0 := max 1 (lCrit n - 6)
  have hj0_1 : 1 ≤ j0 := le_max_left _ _
  rcases le_or_gt l j0 with hlj0 | hj0l
  · have heq : ∏ j ∈ Finset.Icc 1 l, D_seq n k j ^ 2 =
        ∏ j ∈ Finset.Icc 1 l, (seqSpanConst n k j : ℝ) ^ 2 :=
      Finset.prod_congr rfl fun j hj ↦ by
        rw [Finset.mem_Icc] at hj; rw [D_seq_eq_of_le_j0 hk hj.1 (hj.2.trans hlj0)]
    rw [heq]; exact le_mul_of_one_le_left (by positivity) (by norm_num)
  · let m1 := min l (lCrit n - 1)
    have h2 : j0 ≤ m1 := by omega
    have h4 : m1 ≤ l := min_le_left _ _
    have hpart1 : ∏ j ∈ Finset.Icc 1 j0, D_seq n k j ^ 2 =
        ∏ j ∈ Finset.Icc 1 j0, (seqSpanConst n k j : ℝ) ^ 2 :=
      Finset.prod_congr rfl fun j hj ↦ by
        rw [Finset.mem_Icc] at hj; rw [D_seq_eq_of_le_j0 hk hj.1 hj.2]
    have hpart2 : ∏ j ∈ Finset.Icc (j0 + 1) m1, D_seq n k j ^ 2 ≤
        (3 : ℝ) ^ 30 * ∏ j ∈ Finset.Icc (j0 + 1) m1, (seqSpanConst n k j : ℝ) ^ 2 := by
      have hterm : ∏ j ∈ Finset.Icc (j0 + 1) m1, D_seq n k j ^ 2 ≤
          ∏ j ∈ Finset.Icc (j0 + 1) m1,
            ((3 : ℝ) ^ (2 * (j - j0)) * (seqSpanConst n k j : ℝ) ^ 2) := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _) fun j hj ↦ ?_
        rw [Finset.mem_Icc] at hj
        have hD := D_seq_le_three_pow_of_lt_lCrit hk
          (by rw [show j0 + (j - j0) = j by omega]; omega)
        rw [show j0 + (j - j0) = j by omega] at hD
        calc D_seq n k j ^ 2 ≤ ((3 : ℝ) ^ (j - j0) * (seqSpanConst n k j : ℝ)) ^ 2 :=
              pow_le_pow_left₀ (D_seq_nonneg n k j) hD 2
          _ = (3 : ℝ) ^ (2 * (j - j0)) * (seqSpanConst n k j : ℝ) ^ 2 := by
              rw [mul_pow, ← pow_mul, mul_comm (j - j0) 2]
      have h30 : ∏ j ∈ Finset.Icc (j0 + 1) m1, (3 : ℝ) ^ (2 * (j - j0)) ≤ (3 : ℝ) ^ 30 := by
        have hinj : ∏ j ∈ Finset.Icc (j0 + 1) m1, (3 : ℝ) ^ (2 * (j - j0)) =
            ∏ t ∈ Finset.Icc 1 (m1 - j0), (3 : ℝ) ^ (2 * t) := by
          refine Finset.prod_bij (fun j _ ↦ j - j0) ?_ ?_ ?_ ?_
          · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
          · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_Icc] at hj₁ hj₂; omega
          · intro t ht; rw [Finset.mem_Icc] at ht
            exact ⟨j0 + t, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro _ _; rfl
        rw [hinj]; have hle5 : m1 - j0 ≤ 5 := by omega
        interval_cases (m1 - j0) <;> norm_num [Finset.prod_Icc_succ_top]
      calc ∏ j ∈ Finset.Icc (j0 + 1) m1, D_seq n k j ^ 2
          ≤ (∏ j ∈ Finset.Icc (j0 + 1) m1, (3 : ℝ) ^ (2 * (j - j0))) *
              ∏ j ∈ Finset.Icc (j0 + 1) m1, (seqSpanConst n k j : ℝ) ^ 2 :=
            hterm.trans_eq Finset.prod_mul_distrib
        _ ≤ _ := by gcongr
    have hpart3 : ∏ j ∈ Finset.Icc (m1 + 1) l, D_seq n k j ^ 2 ≤
        (3 : ℝ) ^ 14 * ∏ j ∈ Finset.Icc (m1 + 1) l, (seqSpanConst n k j : ℝ) ^ 2 := by
      rcases eq_or_lt_of_le hl with rfl | hlt
      · have hm1 : m1 = lCrit n - 1 := by omega
        rw [hm1, show lCrit n - 1 + 1 = lCrit n by omega, Finset.Icc_self,
          Finset.prod_singleton, Finset.prod_singleton]
        calc D_seq n k (lCrit n) ^ 2
            ≤ ((3 : ℝ) ^ 7 * (seqSpanConst n k (lCrit n) : ℝ)) ^ 2 :=
              pow_le_pow_left₀ (D_seq_nonneg n k (lCrit n)) (D_seq_lCrit_le hk (by omega)) 2
          _ = (3 : ℝ) ^ 14 * (seqSpanConst n k (lCrit n) : ℝ) ^ 2 := by ring
      · have hm1 : m1 = l := by omega
        rw [hm1, Finset.Icc_eq_empty (by omega), Finset.prod_empty, Finset.prod_empty, mul_one]
        norm_num
    have hP1 : 0 ≤ ∏ j ∈ Finset.Icc 1 j0, (seqSpanConst n k j : ℝ) ^ 2 := by positivity
    have hP2 : 0 ≤ ∏ j ∈ Finset.Icc (j0 + 1) m1, D_seq n k j ^ 2 := by positivity
    have hP3 : 0 ≤ ∏ j ∈ Finset.Icc (m1 + 1) l, (seqSpanConst n k j : ℝ) ^ 2 := by positivity
    rw [prod_Icc_split (by omega) h4 (fun j ↦ D_seq n k j ^ 2),
      prod_Icc_split (by omega) h2 (fun j ↦ D_seq n k j ^ 2),
      prod_Icc_split (by omega) h4 (fun j ↦ (seqSpanConst n k j : ℝ) ^ 2),
      prod_Icc_split (by omega) h2 (fun j ↦ (seqSpanConst n k j : ℝ) ^ 2), hpart1]
    calc _ ≤ (∏ j ∈ Finset.Icc 1 j0, (seqSpanConst n k j : ℝ) ^ 2) *
            ((3 : ℝ) ^ 30 * ∏ j ∈ Finset.Icc (j0 + 1) m1, (seqSpanConst n k j : ℝ) ^ 2) *
            ((3 : ℝ) ^ 14 * ∏ j ∈ Finset.Icc (m1 + 1) l, (seqSpanConst n k j : ℝ) ^ 2) := by
          gcongr
      _ = _ := by ring

end ProdDSeqBound

section OverlapBound

private theorem Psi_zero_one (n k s : ℕ) :
    Psi n k 0 1 s = ∏ j ∈ Finset.Icc 1 s, (D_seq n k j)⁻¹ := by
  rcases eq_or_ne s 0 with rfl | hs0
  · rw [Psi_zero, Finset.Icc_eq_empty (by omega), Finset.prod_empty]
  · rw [Psi_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hs0),
      ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : 2 * (0 + 1 - 1) < s) h),
      show 2 * 0 + 1 - 1 = 0 by omega, Finset.Icc_eq_empty (by omega : ¬ 0 + 1 ≤ 0),
      Finset.prod_empty, one_mul, show 2 * 0 + 2 - 1 = 1 by omega, show s + 1 - 1 = s by omega]

private theorem Psi_one_two_div {n k s : ℕ} :
    Psi n k 1 2 s / D_seq n k 1 = ∏ j ∈ Finset.Icc 1 (s + 1), (D_seq n k j)⁻¹ := by
  rw [prod_Icc_succ_bot (by omega : 1 ≤ s + 1), show 1 + 1 = 2 by omega, div_eq_mul_inv,
    mul_comm (Psi n k 1 2 s)]
  congr 1
  rcases eq_or_ne s 0 with rfl | hs0
  · rw [Psi_zero, Finset.Icc_eq_empty (by omega), Finset.prod_empty]
  · rw [Psi_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hs0),
      ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : 2 * (1 + 1 - 2) < s) h),
      show 2 * 1 + 1 - 2 = 1 by omega, Finset.Icc_eq_empty (by omega : ¬ 1 + 1 ≤ 1),
      Finset.prod_empty, one_mul, show 2 * 1 + 2 - 2 = 2 by omega,
      show s + 2 - 1 = s + 1 by omega]

private theorem card_biUnion_extSet_le {n k m l d s : ℕ} (hml : m ≤ l) :
    (((seqOverlapLastIndexSet n k m d).biUnion
      (Sym2.lift ⟨fun v w ↦ extSet n k m l d s hml v w,
        fun v w ↦ by dsimp only; rw [extSet_symm]⟩)).card : ℝ) ≤
      ((seqOverlapLastIndexSet n k m d).card : ℝ) * (extNum n k m l d s hml : ℝ) := by
  exact_mod_cast Finset.card_biUnion_le.trans
    ((Finset.sum_le_sum (g := fun _ ↦ extNum n k m l d s hml) fun q hq ↦ by
      induction q using Sym2.ind with
      | _ v w =>
        rw [Sym2.lift_mk]
        rw [mem_seqOverlapLastIndexSet] at hq
        exact card_extSet_le_extNum (mem_seqOverlapSet.mpr ⟨hq.1, hq.2.1, hq.2.2.1⟩)).trans_eq
      (by rw [Finset.sum_const, smul_eq_mul]))

private theorem card_seqOverlapSet_split {n k l i : ℕ} (hi1 : 1 ≤ i) :
    ((seqOverlapSet n k l i).card : ℝ) ≤
      (∑ m ∈ Finset.Icc 0 l,
        (if hml : m ≤ l then
          ((seqOverlapLastIndexSet n k m 1).card : ℝ) * (extNum n k m l 1 (i - 1) hml : ℝ)
        else 0)) +
      (if 2 ≤ i then
        ∑ m ∈ Finset.Icc 1 l,
          (if hml : m ≤ l then
            ((seqOverlapLastIndexSet n k m 2).card : ℝ) * (extNum n k m l 2 (i - 2) hml : ℝ)
          else 0)
      else 0) := by
  classical
  let term1 : ℕ → Finset (Sym2 (Fin (l + 1) → (Fin n → Fin k))) := fun m ↦
    if hml : m ≤ l then
      (seqOverlapLastIndexSet n k m 1).biUnion
        (Sym2.lift ⟨fun v w ↦ extSet n k m l 1 (i - 1) hml v w,
          fun v w ↦ by dsimp only; rw [extSet_symm]⟩)
    else ∅
  let term2 : ℕ → Finset (Sym2 (Fin (l + 1) → (Fin n → Fin k))) := fun m ↦
    if 2 ≤ i then
      if hml : m ≤ l then
        (seqOverlapLastIndexSet n k m 2).biUnion
          (Sym2.lift ⟨fun v w ↦ extSet n k m l 2 (i - 2) hml v w,
            fun v w ↦ by dsimp only; rw [extSet_symm]⟩)
      else ∅
    else ∅
  have hcover : seqOverlapSet n k l i ⊆
      (Finset.Icc 0 l).biUnion term1 ∪ (Finset.Icc 1 l).biUnion term2 := by
    intro q hq
    induction q using Sym2.ind with
    | _ v' w' =>
      rw [mem_seqOverlapSet] at hq
      rcases hq with ⟨hv', hw', hcard_i⟩
      let M := (Finset.Icc 0 l).filter fun r ↦
        ¬ Disjoint (seqPrefix v' (r + 1)) (seqPrefix w' (r + 1))
      have hlM : l ∈ M := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le l, le_rfl⟩, ?_⟩
        rw [← seqVertices_eq_seqPrefix_succ v', ← seqVertices_eq_seqPrefix_succ w']
        exact Finset.not_disjoint_iff_nonempty_inter.mpr (Finset.card_pos.mp (by omega))
      let m := M.min' ⟨l, hlM⟩
      have hm_mem := Finset.min'_mem M ⟨l, hlM⟩
      rw [Finset.mem_filter, Finset.mem_Icc] at hm_mem
      rcases hm_mem with ⟨⟨_, hml⟩, hnd⟩
      let v := seqTrunc hml v'; let w := seqTrunc hml w'
      have hv_span : v ∈ seqSpanSet n k m := seqTrunc_mem_seqSpanSet hml hv'
      have hw_span : w ∈ seqSpanSet n k m := seqTrunc_mem_seqSpanSet hml hw'
      have hdisj : Disjoint (seqPrefix v m) (seqPrefix w m) := by
        rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
        · rw [hm0, seqPrefix_zero_eq_empty]; exact Finset.disjoint_empty_left _
        · let r := m - 1
          have hrM : r ∉ M := fun h ↦ absurd (Finset.min'_le M r h) (by omega)
          rw [Finset.mem_filter, Finset.mem_Icc, not_and] at hrM
          have hd := not_not.mp (hrM ⟨Nat.zero_le r, by omega⟩)
          have hm_eq : m = r + 1 := by omega
          dsimp only [v, w]
          rw [seqPrefix_seqTrunc hml (Nat.le_succ m) v',
            seqPrefix_seqTrunc hml (Nat.le_succ m) w', hm_eq]
          exact hd
      have hv_vert : seqVertices v = seqPrefix v' (m + 1) := seqVertices_seqTrunc hml v'
      have hw_vert : seqVertices w = seqPrefix w' (m + 1) := seqVertices_seqTrunc hml w'
      have hj_pos : 1 ≤ (seqVertices v ∩ seqVertices w).card := by
        rw [hv_vert, hw_vert]
        exact Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp hnd)
      have hj_le2 : (seqVertices v ∩ seqVertices w).card ≤ 2 := by
        have hsub : seqVertices v ∩ seqVertices w ⊆ {v (Fin.last m), w (Fin.last m)} := by
          intro z hz
          rw [Finset.mem_inter, seqVertices_eq_seqPrefix_union_last,
            seqVertices_eq_seqPrefix_union_last, Finset.mem_union, Finset.mem_union,
            Finset.mem_singleton, Finset.mem_singleton] at hz
          rw [Finset.mem_insert, Finset.mem_singleton]
          rcases hz with ⟨hzv | hzv_last, hzw | hzw_last⟩
          · exact (Finset.disjoint_left.mp hdisj hzv hzw).elim
          · exact Or.inr hzw_last
          · exact Or.inl hzv_last
          · exact Or.inl hzv_last
        exact (Finset.card_le_card hsub).trans Finset.card_le_two
      have hj_le_i : (seqVertices v ∩ seqVertices w).card ≤ i := by
        rw [← hcard_i, hv_vert, hw_vert]
        refine Finset.card_le_card (Finset.inter_subset_inter ?_ ?_)
        · intro x hx; obtain ⟨t, _, rfl⟩ := mem_seqPrefix.mp hx
          exact mem_seqVertices.mpr ⟨t, rfl⟩
        · intro x hx; obtain ⟨t, _, rfl⟩ := mem_seqPrefix.mp hx
          exact mem_seqVertices.mpr ⟨t, rfl⟩
      have hvw_mem :
          s(v, w) ∈ seqOverlapLastIndexSet n k m (seqVertices v ∩ seqVertices w).card :=
        mem_seqOverlapLastIndexSet.mpr ⟨hv_span, hw_span, rfl, hdisj⟩
      have hmap : s(v', w').map (seqTrunc hml) = s(v, w) := Sym2.map_mk _ _ _
      rcases (show (seqVertices v ∩ seqVertices w).card = 1 ∨
          (seqVertices v ∩ seqVertices w).card = 2 by omega) with hj1 | hj2
      · rw [hj1] at hvw_mem
        refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr
          ⟨m, Finset.mem_Icc.mpr ⟨Nat.zero_le m, hml⟩, ?_⟩)
        dsimp only [term1]; split_ifs with h_no
        · refine Finset.mem_biUnion.mpr ⟨s(v, w), hvw_mem, ?_⟩
          rw [Sym2.lift_mk, mem_extSet, mem_seqOverlapSet]; exact ⟨⟨hv', hw', by omega⟩, hmap⟩
        · exact absurd hml h_no
      · have hi2 : 2 ≤ i := by omega
        rw [hj2] at hvw_mem
        have hm1 : 1 ≤ m := by
          by_contra hm0
          have hv_card := card_seqVertices_of_isSeqSpanningSeq (mem_seqSpanSet.mp hv_span)
          have hc : (seqVertices v ∩ seqVertices w).card ≤ m + 1 := by
            rw [← hv_card]; exact Finset.card_le_card Finset.inter_subset_left
          omega
        refine Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm1, hml⟩, ?_⟩)
        dsimp only [term2]; split_ifs
        refine Finset.mem_biUnion.mpr ⟨s(v, w), hvw_mem, ?_⟩
        rw [Sym2.lift_mk, mem_extSet, mem_seqOverlapSet]; exact ⟨⟨hv', hw', by omega⟩, hmap⟩
  have hterm1 : ∀ m : ℕ, ((term1 m).card : ℝ) ≤ if hml : m ≤ l then
      ((seqOverlapLastIndexSet n k m 1).card : ℝ) * (extNum n k m l 1 (i - 1) hml : ℝ) else 0 :=
    fun m ↦ by
      dsimp only [term1]; split_ifs with hml
      · exact card_biUnion_extSet_le hml
      · simp
  have hterm2 : ∀ m : ℕ, ((term2 m).card : ℝ) ≤ if 2 ≤ i then if hml : m ≤ l then
      ((seqOverlapLastIndexSet n k m 2).card : ℝ) * (extNum n k m l 2 (i - 2) hml : ℝ)
      else 0 else 0 := fun m ↦ by
    dsimp only [term2]; split_ifs with _ hml
    · exact card_biUnion_extSet_le hml
    · simp
    · simp
  have hreal : ((seqOverlapSet n k l i).card : ℝ) ≤
      (∑ m ∈ Finset.Icc 0 l, ((term1 m).card : ℝ)) +
        ∑ m ∈ Finset.Icc 1 l, ((term2 m).card : ℝ) := by
    exact_mod_cast ((Finset.card_le_card hcover).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le)))
  refine hreal.trans (add_le_add (Finset.sum_le_sum fun m _ ↦ hterm1 m) ?_)
  by_cases hi2 : 2 ≤ i
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi2 h)]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    simpa [ite_eq_left_iff.mpr (fun h ↦ absurd hi2 h)] using hterm2 m
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi2)]
    exact (Finset.sum_eq_zero fun m _ ↦ by
      dsimp only [term2]; simp [ite_eq_right_iff.mpr (fun h ↦ absurd h hi2)]).le

private theorem overlap_sum1_le {n k l i : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) (hl : l ≤ lCrit n) :
    (∑ m ∈ Finset.Icc 0 l,
      (if hml : m ≤ l then
        ((seqOverlapLastIndexSet n k m 1).card : ℝ) * (extNum n k m l 1 (i - 1) hml : ℝ)
      else 0)) ≤
      (8 : ℝ) ^ (i - 1) * (k : ℝ) ^ n * (∏ j ∈ Finset.Icc 1 l, D_seq n k j ^ 2) *
        (2 * ((l : ℝ) + 1) ^ 3 * ∏ j ∈ Finset.Icc 1 (i - 1), (D_seq n k j)⁻¹) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) ^ n := pow_pos (by positivity) n
  have hterm : ∀ m ∈ Finset.Icc 0 l,
      (if hml : m ≤ l then
        ((seqOverlapLastIndexSet n k m 1).card : ℝ) * (extNum n k m l 1 (i - 1) hml : ℝ)
      else 0) ≤
      (8 : ℝ) ^ (i - 1) * (k : ℝ) ^ n * (∏ j ∈ Finset.Icc 1 l, D_seq n k j ^ 2) *
        (2 * ((l : ℝ) + 1) ^ 2 * ∏ j ∈ Finset.Icc 1 (i - 1), (D_seq n k j)⁻¹) := by
    intro m hm; rw [Finset.mem_Icc] at hm; simp only [hm.2, ↓reduceDIte]
    have hY := lem_bound_seqoverlaplastindex_a (n := n) (k := k) (m := m) hk
    have hE := lem_bound_seqoverlap_extensions (n := n) (k := k) (m := m) (l := l)
      (i := 1) (s := i - 1) hn hk hm.2 hl (by omega)
    have hPsi : Psi n k m 1 (i - 1) ≤ ∏ j ∈ Finset.Icc 1 (i - 1), (D_seq n k j)⁻¹ := by
      rw [← Psi_zero_one n k (i - 1)]; exact Psi_antitone hn hk (by omega) (Nat.zero_le m)
    have hcard : ((seqSpanSet n k m).card : ℝ) =
        (k : ℝ) ^ n * ∏ j ∈ Finset.Icc 1 m, (seqSpanConst n k j : ℝ) := by
      exact_mod_cast card_seqSpanSet_eq_mul_prod hk (hm.2.trans hl)
    have hsm : ((seqSpanSet n k m).card : ℝ) ^ 2 / (k : ℝ) ^ n *
        ∏ j ∈ Finset.Icc (m + 1) l, D_seq n k j ^ 2 ≤
        (k : ℝ) ^ n * ∏ j ∈ Finset.Icc 1 l, D_seq n k j ^ 2 := by
      rw [hcard, mul_pow, sq ((k : ℝ) ^ n), mul_assoc, mul_div_cancel_left₀ _ hk_pos.ne',
        ← Finset.prod_pow, prod_Icc_split (by omega : 1 ≤ m + 1) hm.2 (fun j ↦ D_seq n k j ^ 2)]
      have h1 := prod_C_sq_le_prod_D_sq (n := n) (k := k) le_rfl (hm.2.trans hl)
      have h2 : 0 ≤ ∏ j ∈ Finset.Icc (m + 1) l, D_seq n k j ^ 2 := by positivity
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hk_pos.le) h2).trans_eq
        (by ring)
    have hm_le : (m : ℝ) + 1 ≤ ((l : ℝ) + 1) ^ 2 := by
      have h1 : (m : ℝ) + 1 ≤ (l : ℝ) + 1 := by exact_mod_cast (by omega : m + 1 ≤ l + 1)
      have h2 : (1 : ℝ) ≤ (l : ℝ) + 1 := by exact_mod_cast (by omega : 1 ≤ l + 1)
      nlinarith only [h1, h2]
    have hE0 : 0 ≤ (extNum n k m l 1 (i - 1) hm.2 : ℝ) := Nat.cast_nonneg _
    have hpsi0 := Psi_nonneg n k m 1 (i - 1)
    have hprod_inv0 : 0 ≤ ∏ j ∈ Finset.Icc 1 (i - 1), (D_seq n k j)⁻¹ :=
      Finset.prod_nonneg fun j _ ↦ inv_nonneg.mpr (D_seq_nonneg n k j)
    have hD_prod_0 : 0 ≤ ∏ j ∈ Finset.Icc 1 l, D_seq n k j ^ 2 := by positivity
    calc ((seqOverlapLastIndexSet n k m 1).card : ℝ) * (extNum n k m l 1 (i - 1) hm.2 : ℝ)
        ≤ ((2 * (m + 1) : ℝ) / (k : ℝ) ^ n * ((seqSpanSet n k m).card : ℝ) ^ 2) *
            ((8 : ℝ) ^ (i - 1) * (∏ j ∈ Finset.Icc (m + 1) l, D_seq n k j ^ 2) *
              Psi n k m 1 (i - 1)) := by gcongr
      _ = (8 : ℝ) ^ (i - 1) * (2 * ((m : ℝ) + 1)) *
            (((seqSpanSet n k m).card : ℝ) ^ 2 / (k : ℝ) ^ n *
              ∏ j ∈ Finset.Icc (m + 1) l, D_seq n k j ^ 2) * Psi n k m 1 (i - 1) := by ring
      _ ≤ (8 : ℝ) ^ (i - 1) * (2 * ((m : ℝ) + 1)) *
            ((k : ℝ) ^ n * ∏ j ∈ Finset.Icc 1 l, D_seq n k j ^ 2) *
            ∏ j ∈ Finset.Icc 1 (i - 1), (D_seq n k j)⁻¹ := by
          have h0 : 0 ≤ (8 : ℝ) ^ (i - 1) * (2 * ((m : ℝ) + 1)) := by positivity
          gcongr
      _ ≤ (8 : ℝ) ^ (i - 1) * (2 * ((l : ℝ) + 1) ^ 2) *
            ((k : ℝ) ^ n * ∏ j ∈ Finset.Icc 1 l, D_seq n k j ^ 2) *
            ∏ j ∈ Finset.Icc 1 (i - 1), (D_seq n k j)⁻¹ := by gcongr
      _ = _ := by ring
  refine (Finset.sum_le_sum hterm).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, tsub_zero]; push_cast; ring

private theorem overlap_sum2_le {n k l i : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) (hl : l ≤ lCrit n) :
    (if 2 ≤ i then
      ∑ m ∈ Finset.Icc 1 l,
        (if hml : m ≤ l then
          ((seqOverlapLastIndexSet n k m 2).card : ℝ) * (extNum n k m l 2 (i - 2) hml : ℝ)
        else 0)
    else 0) ≤
      (8 : ℝ) ^ (i - 1) * (k : ℝ) ^ n * (∏ j ∈ Finset.Icc 1 l, D_seq n k j ^ 2) *
        (2 * ((l : ℝ) + 1) ^ 3 * ∏ j ∈ Finset.Icc 1 (i - 1), (D_seq n k j)⁻¹) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) ^ n := pow_pos (by positivity) n
  have hprod_inv0 : 0 ≤ ∏ j ∈ Finset.Icc 1 (i - 1), (D_seq n k j)⁻¹ :=
    Finset.prod_nonneg fun j _ ↦ inv_nonneg.mpr (D_seq_nonneg n k j)
  by_cases hi2 : 2 ≤ i
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi2 h)]
    have hterm : ∀ m ∈ Finset.Icc 1 l,
        (if hml : m ≤ l then
          ((seqOverlapLastIndexSet n k m 2).card : ℝ) * (extNum n k m l 2 (i - 2) hml : ℝ)
        else 0) ≤
        (8 : ℝ) ^ (i - 1) * (k : ℝ) ^ n * (∏ j ∈ Finset.Icc 1 l, D_seq n k j ^ 2) *
          (((l : ℝ) + 1) ^ 2 * ∏ j ∈ Finset.Icc 1 (i - 1), (D_seq n k j)⁻¹) := by
      intro m hm; rw [Finset.mem_Icc] at hm; simp only [hm.2, ↓reduceDIte]
      have hY := lem_bound_seqoverlaplastindex_b (n := n) (k := k) (m := m) hk
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm.1 h)] at hY
      have hE := lem_bound_seqoverlap_extensions (n := n) (k := k) (m := m) (l := l)
        (i := 2) (s := i - 2) hn hk hm.2 hl (by omega)
      have hPsi : Psi n k m 2 (i - 2) ≤ Psi n k 1 2 (i - 2) :=
        Psi_antitone hn hk (by omega) hm.1
      have hPsi_div : Psi n k m 2 (i - 2) / D_seq n k m ≤
          ∏ j ∈ Finset.Icc 1 (i - 1), (D_seq n k j)⁻¹ :=
        (div_le_div₀ (Psi_nonneg n k 1 2 (i - 2)) hPsi (D_seq_pos hn hk 1)
          (D_seq_mono n k le_rfl hm.1)).trans_eq
          (by rw [Psi_one_two_div, show i - 2 + 1 = i - 1 by omega])
      have hCm_pos : 0 < (seqSpanConst n k m : ℝ) := by
        exact_mod_cast seqSpanConst_pos hk (hm.2.trans hl)
      have hDm_pos : 0 < D_seq n k m := D_seq_pos hn hk m
      have hcard : ((seqSpanSet n k m).card : ℝ) =
          (k : ℝ) ^ n * ∏ j ∈ Finset.Icc 1 m, (seqSpanConst n k j : ℝ) := by
        exact_mod_cast card_seqSpanSet_eq_mul_prod hk (hm.2.trans hl)
      have hsm : ((seqSpanSet n k m).card : ℝ) ^ 2 / ((seqSpanConst n k m : ℝ) * (k : ℝ) ^ n) *
          ∏ j ∈ Finset.Icc (m + 1) l, D_seq n k j ^ 2 ≤
          (k : ℝ) ^ n * (∏ j ∈ Finset.Icc 1 l, D_seq n k j ^ 2) / D_seq n k m := by
        rw [hcard, prod_Icc_pred_top hm.1 hm.1 (fun j ↦ (seqSpanConst n k j : ℝ)), mul_pow,
          mul_pow, ← Finset.prod_pow]
        have heq : ((k : ℝ) ^ n) ^ 2 *
              ((∏ j ∈ Finset.Icc 1 (m - 1), (seqSpanConst n k j : ℝ) ^ 2) *
                (seqSpanConst n k m : ℝ) ^ 2) /
              ((seqSpanConst n k m : ℝ) * (k : ℝ) ^ n) =
            (k : ℝ) ^ n * (∏ j ∈ Finset.Icc 1 (m - 1), (seqSpanConst n k j : ℝ) ^ 2) *
              (seqSpanConst n k m : ℝ) := by field_simp [hk_pos.ne', hCm_pos.ne']
        have h1 := prod_C_sq_le_prod_D_sq (n := n) (k := k) le_rfl (by omega : m - 1 ≤ lCrit n)
        have h2 := seqSpanConst_le_D_seq (n := n) (k := k) hm.1 (hm.2.trans hl)
        have hP0 : 0 ≤ ∏ j ∈ Finset.Icc 1 (m - 1), (seqSpanConst n k j : ℝ) ^ 2 := by positivity
        have hS0 : 0 ≤ ∏ j ∈ Finset.Icc (m + 1) l, D_seq n k j ^ 2 := by positivity
        rw [heq, prod_Icc_split (by omega : 1 ≤ m + 1) hm.2 (fun j ↦ D_seq n k j ^ 2),
          prod_Icc_pred_top hm.1 hm.1 (fun j ↦ D_seq n k j ^ 2)]
        have hmul : (k : ℝ) ^ n * (∏ j ∈ Finset.Icc 1 (m - 1), (seqSpanConst n k j : ℝ) ^ 2) *
              (seqSpanConst n k m : ℝ) ≤
            (k : ℝ) ^ n * (∏ j ∈ Finset.Icc 1 (m - 1), D_seq n k j ^ 2) * D_seq n k m := by gcongr
        exact (mul_le_mul_of_nonneg_right hmul hS0).trans_eq (by field_simp [hDm_pos.ne'])
      have h8_pow : (8 : ℝ) ^ (i - 2) ≤ (8 : ℝ) ^ (i - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hm_le : (m : ℝ) * ((m : ℝ) + 1) ≤ ((l : ℝ) + 1) ^ 2 := by
        have h1 : (m : ℝ) ≤ (l : ℝ) + 1 := by exact_mod_cast (by omega : m ≤ l + 1)
        have h2 : (m : ℝ) + 1 ≤ (l : ℝ) + 1 := by exact_mod_cast (by omega : m + 1 ≤ l + 1)
        nlinarith only [h1, h2, Nat.cast_nonneg (α := ℝ) m]
      have hE0 : 0 ≤ (extNum n k m l 2 (i - 2) hm.2 : ℝ) := Nat.cast_nonneg _
      have hpsi0 := Psi_nonneg n k m 2 (i - 2)
      have hm0 : 0 ≤ (m : ℝ) * ((m : ℝ) + 1) := by positivity
      have hD_prod_0 : 0 ≤ ∏ j ∈ Finset.Icc 1 l, D_seq n k j ^ 2 := by positivity
      calc ((seqOverlapLastIndexSet n k m 2).card : ℝ) * (extNum n k m l 2 (i - 2) hm.2 : ℝ)
          ≤ (((m * (m + 1) : ℝ) / ((seqSpanConst n k m : ℝ) * (k : ℝ) ^ n)) *
                ((seqSpanSet n k m).card : ℝ) ^ 2) *
              ((8 : ℝ) ^ (i - 2) * (∏ j ∈ Finset.Icc (m + 1) l, D_seq n k j ^ 2) *
                Psi n k m 2 (i - 2)) := by gcongr
        _ = (8 : ℝ) ^ (i - 2) * ((m : ℝ) * ((m : ℝ) + 1)) *
              (((seqSpanSet n k m).card : ℝ) ^ 2 / ((seqSpanConst n k m : ℝ) * (k : ℝ) ^ n) *
                ∏ j ∈ Finset.Icc (m + 1) l, D_seq n k j ^ 2) * Psi n k m 2 (i - 2) := by ring
        _ ≤ (8 : ℝ) ^ (i - 1) * ((l : ℝ) + 1) ^ 2 *
              ((k : ℝ) ^ n * (∏ j ∈ Finset.Icc 1 l, D_seq n k j ^ 2) / D_seq n k m) *
              Psi n k m 2 (i - 2) := by
            have hA : (8 : ℝ) ^ (i - 2) * ((m : ℝ) * ((m : ℝ) + 1)) ≤
                (8 : ℝ) ^ (i - 1) * ((l : ℝ) + 1) ^ 2 := by gcongr
            have hB : 0 ≤ (8 : ℝ) ^ (i - 2) * ((m : ℝ) * ((m : ℝ) + 1)) := by positivity
            have hC : 0 ≤ ((seqSpanSet n k m).card : ℝ) ^ 2 /
                ((seqSpanConst n k m : ℝ) * (k : ℝ) ^ n) *
                ∏ j ∈ Finset.Icc (m + 1) l, D_seq n k j ^ 2 := by positivity
            gcongr
        _ = (8 : ℝ) ^ (i - 1) * (k : ℝ) ^ n * (∏ j ∈ Finset.Icc 1 l, D_seq n k j ^ 2) *
              ((l : ℝ) + 1) ^ 2 * (Psi n k m 2 (i - 2) / D_seq n k m) := by ring
        _ ≤ _ := by
            have h0 : 0 ≤ (8 : ℝ) ^ (i - 1) * (k : ℝ) ^ n *
                (∏ j ∈ Finset.Icc 1 l, D_seq n k j ^ 2) * ((l : ℝ) + 1) ^ 2 := by positivity
            exact (mul_le_mul_of_nonneg_left hPsi_div h0).trans_eq (by ring)
    have hcard_Icc : ((Finset.Icc 1 l).card : ℝ) ≤ 2 * ((l : ℝ) + 1) := by
      rw [Nat.card_Icc]; exact_mod_cast (by omega : l + 1 - 1 ≤ 2 * (l + 1))
    have hB0 : 0 ≤ (8 : ℝ) ^ (i - 1) * (k : ℝ) ^ n * (∏ j ∈ Finset.Icc 1 l, D_seq n k j ^ 2) *
        (((l : ℝ) + 1) ^ 2 * ∏ j ∈ Finset.Icc 1 (i - 1), (D_seq n k j)⁻¹) := by positivity
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hcard_Icc hB0).trans_eq (by ring)
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi2)]; positivity

/-- **Lemma (`\label{lem:bound:seqoverlap}`, `eq:bound:seqoverlap`)**: upper bound on the number
of pairs of sequentially spanning sequences of length `l` overlapping in `i` vertices, with
explicit universal constant `3 ^ 44`. -/
theorem lem_bound_seqoverlap {n k l i : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k)
    (hl : l ≤ lCrit n) (hi1 : 1 ≤ i) (hil : i ≤ l + 1) :
    ((seqOverlapSet n k l i).card : ℝ) ≤
      (3 : ℝ) ^ 44 * (8 : ℝ) ^ i * ((l : ℝ) + 1) ^ 3 *
        ((seqSpanSet n k l).card : ℝ) ^ 2 / ((seqSpanSet n k (i - 1)).card : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) ^ n := pow_pos (by positivity) n
  have hC_pos : ∀ j : ℕ, j ≤ lCrit n → (0 : ℝ) < (seqSpanConst n k j : ℝ) := fun j hj ↦ by
    exact_mod_cast seqSpanConst_pos hk hj
  have h4 : (8 : ℝ) ^ (i - 1) * 4 ≤ (8 : ℝ) ^ i := by
    rw [show i = (i - 1) + 1 by omega, pow_succ, Nat.add_sub_cancel]
    linarith [show (0 : ℝ) ≤ (8 : ℝ) ^ (i - 1) by positivity]
  have hcomb : ((seqOverlapSet n k l i).card : ℝ) ≤
      (8 : ℝ) ^ i * ((l : ℝ) + 1) ^ 3 * (k : ℝ) ^ n *
        ((∏ j ∈ Finset.Icc 1 l, D_seq n k j ^ 2) *
          ∏ j ∈ Finset.Icc 1 (i - 1), (D_seq n k j)⁻¹) := by
    have hprod_inv0 : 0 ≤ ∏ j ∈ Finset.Icc 1 (i - 1), (D_seq n k j)⁻¹ :=
      Finset.prod_nonneg fun j _ ↦ inv_nonneg.mpr (D_seq_nonneg n k j)
    have hrest0 : 0 ≤ ((l : ℝ) + 1) ^ 3 * (k : ℝ) ^ n * (∏ j ∈ Finset.Icc 1 l, D_seq n k j ^ 2) *
        ∏ j ∈ Finset.Icc 1 (i - 1), (D_seq n k j)⁻¹ := by positivity
    calc ((seqOverlapSet n k l i).card : ℝ)
        ≤ _ := (card_seqOverlapSet_split hi1).trans
          (add_le_add (overlap_sum1_le hn hk hl) (overlap_sum2_le hn hk hl))
      _ = ((8 : ℝ) ^ (i - 1) * 4) * (((l : ℝ) + 1) ^ 3 * (k : ℝ) ^ n *
            (∏ j ∈ Finset.Icc 1 l, D_seq n k j ^ 2) *
            ∏ j ∈ Finset.Icc 1 (i - 1), (D_seq n k j)⁻¹) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right h4 hrest0).trans_eq (by ring)
  have hC_prod_pos : 0 < ∏ j ∈ Finset.Icc 1 (i - 1), (seqSpanConst n k j : ℝ) :=
    Finset.prod_pos fun j hj ↦ hC_pos j (by rw [Finset.mem_Icc] at hj; omega)
  have hD_ratio :
      (∏ j ∈ Finset.Icc 1 l, D_seq n k j ^ 2) * ∏ j ∈ Finset.Icc 1 (i - 1), (D_seq n k j)⁻¹ ≤
        (3 : ℝ) ^ 44 * (∏ j ∈ Finset.Icc 1 l, (seqSpanConst n k j : ℝ) ^ 2) /
          ∏ j ∈ Finset.Icc 1 (i - 1), (seqSpanConst n k j : ℝ) := by
    have hsp1 : ∏ j ∈ Finset.Icc 1 l, D_seq n k j ^ 2 =
        (∏ j ∈ Finset.Icc 1 (i - 1), D_seq n k j ^ 2) *
          ∏ j ∈ Finset.Icc i l, D_seq n k j ^ 2 := by
      rw [prod_Icc_split (by omega : 1 ≤ (i - 1) + 1) (by omega : i - 1 ≤ l),
        show (i - 1) + 1 = i by omega]
    have hcancel : (∏ j ∈ Finset.Icc 1 (i - 1), D_seq n k j ^ 2) *
          ∏ j ∈ Finset.Icc 1 (i - 1), (D_seq n k j)⁻¹ = ∏ j ∈ Finset.Icc 1 (i - 1), D_seq n k j :=
      (Finset.prod_mul_distrib).symm.trans (Finset.prod_congr rfl fun j _ ↦ by
        field_simp [(D_seq_pos hn hk j).ne'])
    have hprod_le : ∏ j ∈ Finset.Icc 1 (i - 1), D_seq n k j ≤
        (∏ j ∈ Finset.Icc 1 (i - 1), D_seq n k j ^ 2) /
          ∏ j ∈ Finset.Icc 1 (i - 1), (seqSpanConst n k j : ℝ) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_le_prod₀ (fun j _ ↦ D_seq_nonneg n k j) fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj; rw [le_div_iff₀ (hC_pos j (by omega)), sq]
      exact mul_le_mul_of_nonneg_left (seqSpanConst_le_D_seq hj.1 (by omega))
        (D_seq_nonneg n k j)
    have h0 : 0 ≤ ∏ j ∈ Finset.Icc i l, D_seq n k j ^ 2 := by positivity
    have hstep1 : (∏ j ∈ Finset.Icc 1 l, D_seq n k j ^ 2) *
          ∏ j ∈ Finset.Icc 1 (i - 1), (D_seq n k j)⁻¹ ≤
        (∏ j ∈ Finset.Icc 1 l, D_seq n k j ^ 2) /
          ∏ j ∈ Finset.Icc 1 (i - 1), (seqSpanConst n k j : ℝ) := by
      rw [hsp1, mul_right_comm, hcancel]
      exact (mul_le_mul_of_nonneg_right hprod_le h0).trans_eq (by rw [div_mul_eq_mul_div, ← hsp1])
    exact hstep1.trans ((div_le_div_of_nonneg_right (prod_D_seq_le hk hl)
      hC_prod_pos.le).trans_eq (by ring))
  have hSl : ((seqSpanSet n k l).card : ℝ) = (k : ℝ) ^ n *
      ∏ j ∈ Finset.Icc 1 l, (seqSpanConst n k j : ℝ) := by
    exact_mod_cast card_seqSpanSet_eq_mul_prod hk hl
  have hSi : ((seqSpanSet n k (i - 1)).card : ℝ) = (k : ℝ) ^ n *
      ∏ j ∈ Finset.Icc 1 (i - 1), (seqSpanConst n k j : ℝ) := by
    exact_mod_cast card_seqSpanSet_eq_mul_prod hk (by omega : i - 1 ≤ lCrit n)
  calc ((seqOverlapSet n k l i).card : ℝ)
      ≤ _ := hcomb.trans (mul_le_mul_of_nonneg_left hD_ratio (by positivity))
    _ = _ := by
        rw [hSl, hSi, mul_pow, ← Finset.prod_pow]; field_simp [hk_pos.ne', hC_prod_pos.ne']

end OverlapBound

end Papers.arxiv_2406_13341
