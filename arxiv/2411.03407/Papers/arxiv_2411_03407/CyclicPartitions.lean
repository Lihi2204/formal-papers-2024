module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jannik Irmai, Lucas Fabian Naumann, Bjoern
   Andres, "Chorded cycle facets of the clique partitioning polytope", arXiv:2411.03407 (v3),
   https://arxiv.org/abs/2411.03407. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_03407.CycleEquality

/-!
# Cyclic Interval Partitions and Difference Vectors

Construction and properties of the cyclic-interval vertex partitions $\varphi(i, a)$, the merged
partitions $\varphi(i, \overline{a})$, and the difference vectors $\psi(i, a)$ used in the
sufficiency proof of Theorem `thm:main-theorem`:

- **Block indexing on lists**: `blockStart`, `listBlockIdx`, `listBlockIdx_lt_length`,
  `blockStart_listBlockIdx_le`, `lt_blockStart_listBlockIdx_add`, `listBlockIdx_eq_of_mem`.
- **Cyclic-interval partitions**: `cyclicOffset`, `cyclicBlock`, `cyclicPartition`,
  `mergedCyclicPartition`, `zmodEdge`, `mem_cyclicBlock_iff`, `card_cyclicBlock`,
  `disjoint_cyclicBlock`.
- **Equality-attaining partitions**: `qChordedCycle_dotProduct_cyclicPartition`,
  `qChordedCycle_dotProduct_mergedCyclicPartition`, and `qChordedCycle_dotProduct_oneLong`.
- **Difference-vector summation formula**: `dotProduct_mergedCyclicPartition_sub`, showing that
  $b^\top (\varphi(i, \overline{a}) - \varphi(i, a))$ equals the sum of $b_{\{u, v\}}$ over
  $u$ in the first merged block and $v$ in the second merged block.

## Source correspondence

- `sections/chorded-cycles.tex` (`arXiv:2411.03407v3`, Section 4,
  lines 160–176, 221–226, and 253–258): $kq$-feasible tuples, partitions $\varphi(i, a)$ and
  $\varphi(i, \overline{a})$, and difference vectors $\psi(i, a)$.
-/

@[expose] public section

open Finset Set

namespace Papers.arxiv_2411_03407

/-! ### 1. Block decomposition of a natural number by a list of block sizes -/

section BlockIndex

/-- Starting offset of the `r`-th block in a list `sizes` of block lengths. -/
def blockStart (sizes : List ℕ) (r : ℕ) : ℕ := (sizes.take r).sum

/-- Starting offset of block `0` is `0`. -/
@[simp] theorem blockStart_zero (sizes : List ℕ) : blockStart sizes 0 = 0 := rfl

/-- Starting offset of block `r + 1` is `blockStart sizes r + sizes[r]`. -/
theorem blockStart_succ : ∀ (sizes : List ℕ) {r : ℕ} (hr : r < sizes.length),
    blockStart sizes (r + 1) = blockStart sizes r + sizes[r]
  | [], r, hr => by simp at hr
  | s :: rest, 0, _ => by simp [blockStart]
  | s :: rest, r + 1, hr => by
    simp only [List.length_cons, Nat.add_lt_add_iff_right] at hr
    have hih := blockStart_succ rest hr
    simp only [blockStart, List.take_succ_cons, List.sum_cons, List.getElem_cons_succ] at hih ⊢
    omega

/-- Monotonicity of `blockStart`. -/
theorem blockStart_le_of_le {sizes : List ℕ} {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    blockStart sizes r₁ ≤ blockStart sizes r₂ := by
  induction r₂, h using Nat.le_induction with
  | base => exact le_rfl
  | succ r' _ ih =>
    by_cases hr' : r' < sizes.length
    · rw [blockStart_succ sizes hr']; omega
    · have h1 : sizes.length ≤ r' := by omega
      have h2 : sizes.length ≤ r' + 1 := by omega
      simpa only [blockStart, List.take_of_length_le h1, List.take_of_length_le h2] using ih

/-- Every prefix sum `blockStart sizes r + sizes[r]` is bounded by `sizes.sum`. -/
theorem blockStart_add_le_sum {sizes : List ℕ} {r : ℕ} (hr : r < sizes.length) :
    blockStart sizes r + sizes[r] ≤ sizes.sum := by
  rw [← blockStart_succ sizes hr]
  have h := blockStart_le_of_le (sizes := sizes) (by omega : r + 1 ≤ sizes.length)
  simpa only [blockStart, List.take_length] using h

/-- Index of the block containing `t : ℕ` in a list `sizes` of block lengths. -/
def listBlockIdx : List ℕ → ℕ → ℕ
  | [], _ => 0
  | s :: rest, t => if t < s then 0 else listBlockIdx rest (t - s) + 1

/-- For `t < sizes.sum`, `listBlockIdx sizes t < sizes.length`. -/
theorem listBlockIdx_lt_length : ∀ (sizes : List ℕ) {t : ℕ}, t < sizes.sum →
    listBlockIdx sizes t < sizes.length
  | [], t, ht => by simp at ht
  | s :: rest, t, ht => by
    simp only [List.sum_cons] at ht
    by_cases hts : t < s
    · simp [listBlockIdx, hts]
    · have hih := listBlockIdx_lt_length rest (by omega : t - s < rest.sum)
      simp [listBlockIdx, hts, hih]

/-- Lower bound `blockStart sizes (listBlockIdx sizes t) ≤ t` for `t < sizes.sum`. -/
theorem blockStart_listBlockIdx_le : ∀ (sizes : List ℕ) {t : ℕ}, t < sizes.sum →
    blockStart sizes (listBlockIdx sizes t) ≤ t
  | [], t, ht => by simp at ht
  | s :: rest, t, ht => by
    simp only [List.sum_cons] at ht
    by_cases hts : t < s
    · simp [listBlockIdx, hts]
    · have hih := blockStart_listBlockIdx_le rest (by omega : t - s < rest.sum)
      simp only [blockStart] at hih
      simp only [listBlockIdx, hts, ↓reduceIte, blockStart, List.take_succ_cons, List.sum_cons]
      omega

/-- Upper bound `t < blockStart sizes (listBlockIdx sizes t) + sizes[listBlockIdx sizes t]` for
`t < sizes.sum`. -/
theorem lt_blockStart_listBlockIdx_add : ∀ (sizes : List ℕ) {t : ℕ} (ht : t < sizes.sum),
    t < blockStart sizes (listBlockIdx sizes t) +
      sizes[listBlockIdx sizes t]'(listBlockIdx_lt_length sizes ht)
  | [], t, ht => by simp at ht
  | s :: rest, t, ht => by
    simp only [List.sum_cons] at ht
    by_cases hts : t < s
    · simp [listBlockIdx, hts]
    · have hih := lt_blockStart_listBlockIdx_add rest (by omega : t - s < rest.sum)
      simp only [blockStart] at hih
      simp only [listBlockIdx, hts, ↓reduceIte, blockStart, List.take_succ_cons, List.sum_cons,
        List.getElem_cons_succ]
      omega

/-- Uniqueness characterization of `listBlockIdx sizes t`. -/
theorem listBlockIdx_eq_of_mem : ∀ (sizes : List ℕ) {r t : ℕ} (hr : r < sizes.length),
    blockStart sizes r ≤ t → t < blockStart sizes r + sizes[r] →
    listBlockIdx sizes t = r
  | [], r, _, hr, _, _ => by simp at hr
  | s :: rest, 0, t, _, _, hhi => by
    simp only [blockStart_zero, List.getElem_cons_zero, zero_add] at hhi
    simp [listBlockIdx, hhi]
  | s :: rest, r + 1, t, hr, hlo, hhi => by
    simp only [List.length_cons, Nat.add_lt_add_iff_right] at hr
    simp only [blockStart, List.take_succ_cons, List.sum_cons, List.getElem_cons_succ] at hlo hhi
    have hns : ¬ t < s := by omega
    simp only [listBlockIdx, hns, ↓reduceIte, Nat.add_right_cancel_iff]
    exact listBlockIdx_eq_of_mem rest hr (by simp only [blockStart]; omega)
      (by simp only [blockStart]; omega)

end BlockIndex

/-! ### 2. Cyclic-interval partitions $\varphi(i, a)$ and $\varphi(i, \overline{a})$ -/

section CyclicPartitions

/-- Totalized undirected edge `{zmodFin hk u, zmodFin hk v}` for `u, v : ZMod k` ($k \ge 2$). -/
def zmodEdge {k : ℕ} (hk : 2 ≤ k) (u v : ZMod k) : CompleteEdge k :=
  if h : u ≠ v then
    edgePair (zmodFin hk u) (zmodFin hk v) (fun heq ↦ h ((zmodFin hk).injective heq))
  else
    edgePair ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff])

/-- On distinct elements `u ≠ v` of $\mathbb{Z}_k$, `zmodEdge hk u v` is `edgePair`. -/
@[simp] theorem zmodEdge_of_ne {k : ℕ} (hk : 2 ≤ k) {u v : ZMod k} (h : u ≠ v) :
    zmodEdge hk u v =
      edgePair (zmodFin hk u) (zmodFin hk v) (fun heq ↦ h ((zmodFin hk).injective heq)) :=
  dite_eq_left h

/-- Symmetry of `zmodEdge`. -/
theorem zmodEdge_symm {k : ℕ} (hk : 2 ≤ k) (u v : ZMod k) :
    zmodEdge hk u v = zmodEdge hk v u := by
  by_cases huv : u = v
  · subst huv; rfl
  · rw [zmodEdge_of_ne hk huv, zmodEdge_of_ne hk (Ne.symm huv), edgePair_symm]

/-- Relating `zmodEdge hk i (i + p)` to `chordEdge hk i p hp`. -/
theorem zmodEdge_add {k : ℕ} (hk : 2 ≤ k) (i p : ZMod k) (hp : p ≠ 0) :
    zmodEdge hk i (i + p) = chordEdge hk i p hp := by
  rw [zmodEdge_of_ne hk (fun h ↦ hp (add_eq_left.mp h.symm)), chordEdge_def]

/-- Cyclic offset of vertex `v : Fin k` relative to starting vertex `i₀ : ZMod k`. -/
def cyclicOffset {k : ℕ} (hk : 2 ≤ k) (i₀ : ZMod k) (v : Fin k) : ℕ :=
  ((zmodFin hk).symm v - i₀).val

/-- For $k \ge 2$, `cyclicOffset hk i₀ v < k`. -/
theorem cyclicOffset_lt {k : ℕ} (hk : 2 ≤ k) (i₀ : ZMod k) (v : Fin k) :
    cyclicOffset hk i₀ v < k := by
  let _ : NeZero k := ⟨by omega⟩
  exact ZMod.val_lt _

/-- Evaluation of `cyclicOffset` on `zmodFin hk (i₀ + t)` for `t < k`. -/
@[simp] theorem cyclicOffset_add_natCast {k : ℕ} (hk : 2 ≤ k) (i₀ : ZMod k)
    {t : ℕ} (ht : t < k) :
    cyclicOffset hk i₀ (zmodFin hk (i₀ + (t : ZMod k))) = t := by
  let _ : NeZero k := ⟨by omega⟩
  dsimp only [cyclicOffset]
  rw [zmodFin_symm_apply_self, add_sub_cancel_left, ZMod.val_natCast_of_lt ht]

/-- Recovering `(zmodFin hk).symm v` from `cyclicOffset hk i₀ v`. -/
@[simp] theorem add_natCast_cyclicOffset {k : ℕ} (hk : 2 ≤ k) (i₀ : ZMod k) (v : Fin k) :
    i₀ + (cyclicOffset hk i₀ v : ZMod k) = (zmodFin hk).symm v := by
  let _ : NeZero k := ⟨by omega⟩
  dsimp [cyclicOffset]
  rw [ZMod.natCast_zmod_val, add_sub_cancel]

/-- The `r`-th cyclic block $\{i_0 + \mathrm{start}_r, \dots, i_0 + \mathrm{start}_r + s_r - 1\}$
in $\mathbb{Z}_k$. -/
def cyclicBlock {k : ℕ} (hk : 2 ≤ k) (i₀ : ZMod k) (sizes : List ℕ) (r : ℕ) :
    Finset (ZMod k) :=
  let _ : NeZero k := ⟨by omega⟩
  (Finset.range sizes[r]!).image fun d : ℕ ↦ i₀ + ((blockStart sizes r + d : ℕ) : ZMod k)

/-- Explicit element characterization for `cyclicBlock`. -/
theorem mem_cyclicBlock_exists {k : ℕ} (hk : 2 ≤ k) (i₀ : ZMod k) (sizes : List ℕ)
    {r : ℕ} (hr : r < sizes.length) {x : ZMod k} :
    x ∈ cyclicBlock hk i₀ sizes r ↔
      ∃ d < sizes[r], x = i₀ + ((blockStart sizes r + d : ℕ) : ZMod k) := by
  let _ : NeZero k := ⟨by omega⟩
  have hget : sizes[r]! = sizes[r] := getElem!_pos sizes r hr
  dsimp [cyclicBlock]
  rw [hget, Finset.mem_image]
  constructor
  · rintro ⟨d, hd, rfl⟩
    exact ⟨d, Finset.mem_range.mp hd, rfl⟩
  · rintro ⟨d, hd, rfl⟩
    exact ⟨d, Finset.mem_range.mpr hd, rfl⟩

/-- Membership in `cyclicBlock hk i₀ sizes r` via `listBlockIdx`. -/
theorem mem_cyclicBlock_iff {k : ℕ} (hk : 2 ≤ k) (i₀ : ZMod k) {sizes : List ℕ}
    (hsum : sizes.sum = k) {r : ℕ} (hr : r < sizes.length) (x : ZMod k) :
    x ∈ cyclicBlock hk i₀ sizes r ↔ listBlockIdx sizes (x - i₀).val = r := by
  let _ : NeZero k := ⟨by omega⟩
  have hsum_le : blockStart sizes r + sizes[r] ≤ k := hsum ▸ blockStart_add_le_sum hr
  rw [mem_cyclicBlock_exists hk i₀ sizes hr]
  constructor
  · rintro ⟨d, hd, rfl⟩
    rw [add_sub_cancel_left, ZMod.val_natCast_of_lt (by omega)]
    exact listBlockIdx_eq_of_mem sizes hr (Nat.le_add_right _ d) (by omega)
  · intro hidx
    have hlt : (x - i₀).val < sizes.sum := hsum.symm ▸ ZMod.val_lt (x - i₀)
    have hlo := blockStart_listBlockIdx_le sizes hlt
    have hhi := lt_blockStart_listBlockIdx_add sizes hlt
    simp only [hidx] at hlo hhi
    refine ⟨(x - i₀).val - blockStart sizes r, by omega, ?_⟩
    rw [Nat.add_sub_cancel' hlo, ZMod.natCast_zmod_val, add_sub_cancel]

/-- Cardinality of `cyclicBlock hk i₀ sizes r`. -/
theorem card_cyclicBlock {k : ℕ} (hk : 2 ≤ k) (i₀ : ZMod k) {sizes : List ℕ}
    (hsum : sizes.sum = k) {r : ℕ} (hr : r < sizes.length) :
    (cyclicBlock hk i₀ sizes r).card = sizes[r] := by
  let _ : NeZero k := ⟨by omega⟩
  have hget : sizes[r]! = sizes[r] := getElem!_pos sizes r hr
  have hsum_le : blockStart sizes r + sizes[r] ≤ k := hsum ▸ blockStart_add_le_sum hr
  dsimp [cyclicBlock]
  rw [hget, Finset.card_image_of_injOn, Finset.card_range]
  intro d₁ hd₁ d₂ hd₂ heq
  rw [Finset.mem_coe, Finset.mem_range] at hd₁ hd₂
  have hval := congrArg ZMod.val (add_left_cancel heq)
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
  omega

/-- Distinct indices $r_1 \ne r_2$ yield disjoint cyclic blocks. -/
theorem disjoint_cyclicBlock {k : ℕ} (hk : 2 ≤ k) (i₀ : ZMod k) {sizes : List ℕ}
    (hsum : sizes.sum = k) {r₁ r₂ : ℕ} (hr₁ : r₁ < sizes.length) (hr₂ : r₂ < sizes.length)
    (hne : r₁ ≠ r₂) :
    Disjoint (cyclicBlock hk i₀ sizes r₁) (cyclicBlock hk i₀ sizes r₂) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rw [mem_cyclicBlock_iff hk i₀ hsum hr₁] at hx₁
  rw [mem_cyclicBlock_iff hk i₀ hsum hr₂] at hx₂
  exact hne (hx₁.symm.trans hx₂)

/-- The cyclic-interval vertex partition $\varphi(i_0, a)$ of $V_k$ with block sizes `sizes`. -/
noncomputable def cyclicPartition {k : ℕ} (hk : 2 ≤ k) (i₀ : ZMod k) (sizes : List ℕ) :
    Finpartition (Finset.univ : Finset (Fin k)) := by
  classical
  exact Finpartition.ofSetoid (Setoid.ker fun v : Fin k ↦ listBlockIdx sizes (cyclicOffset hk i₀ v))

/-- Characterization of `inSamePart` for `cyclicPartition`. -/
@[simp] theorem inSamePart_cyclicPartition {k : ℕ} (hk : 2 ≤ k) (i₀ : ZMod k) (sizes : List ℕ)
    (u v : Fin k) :
    inSamePart (cyclicPartition hk i₀ sizes) u v ↔
      listBlockIdx sizes (cyclicOffset hk i₀ u) = listBlockIdx sizes (cyclicOffset hk i₀ v) := by
  classical
  rw [inSamePart_iff_part_eq,
    ← (cyclicPartition hk i₀ sizes).mem_part_iff_part_eq_part
      (Finset.mem_univ u) (Finset.mem_univ v)]
  dsimp [cyclicPartition]
  rw [Finpartition.mem_part_ofSetoid_iff_rel]
  exact eq_comm

/-- Block index map identifying block `r₂` with `r₁`. -/
def mergeBlockIdx (r₁ r₂ r : ℕ) : ℕ := if r = r₂ then r₁ else r

/-- The merged cyclic-interval partition $\varphi(i_0, \overline{a})$ obtained from
`cyclicPartition` by joining blocks `r₁` and `r₂`. -/
noncomputable def mergedCyclicPartition {k : ℕ} (hk : 2 ≤ k) (i₀ : ZMod k)
    (sizes : List ℕ) (r₁ r₂ : ℕ) :
    Finpartition (Finset.univ : Finset (Fin k)) := by
  classical
  exact Finpartition.ofSetoid
    (Setoid.ker fun v : Fin k ↦ mergeBlockIdx r₁ r₂ (listBlockIdx sizes (cyclicOffset hk i₀ v)))

/-- Characterization of `inSamePart` for `mergedCyclicPartition`. -/
@[simp] theorem inSamePart_mergedCyclicPartition {k : ℕ} (hk : 2 ≤ k) (i₀ : ZMod k)
    (sizes : List ℕ) (r₁ r₂ : ℕ) (u v : Fin k) :
    inSamePart (mergedCyclicPartition hk i₀ sizes r₁ r₂) u v ↔
      mergeBlockIdx r₁ r₂ (listBlockIdx sizes (cyclicOffset hk i₀ u)) =
        mergeBlockIdx r₁ r₂ (listBlockIdx sizes (cyclicOffset hk i₀ v)) := by
  classical
  rw [inSamePart_iff_part_eq,
    ← (mergedCyclicPartition hk i₀ sizes r₁ r₂).mem_part_iff_part_eq_part
      (Finset.mem_univ u) (Finset.mem_univ v)]
  dsimp [mergedCyclicPartition]
  rw [Finpartition.mem_part_ofSetoid_iff_rel]
  exact eq_comm

/-! ### 3. Induced cycle partitions and equality in the $q$-chorded $k$-cycle inequality -/

private lemma cyclicBlock_eq_part_of_graph {k : ℕ} [NeZero k] (hk : 2 ≤ k) (i₀ : ZMod k)
    {sizes : List ℕ} (hsum : sizes.sum = k) (hpos : ∀ s ∈ sizes, 1 ≤ s)
    {P : Finpartition (Finset.univ : Finset (Fin k))}
    (hadj_iff : ∀ x y : ZMod k,
      (cyclePartitionGraph hk P).Adj x y ↔
        (y = x + 1 ∨ x = y + 1) ∧
          listBlockIdx sizes (x - i₀).val = listBlockIdx sizes (y - i₀).val)
    {r : ℕ} (hr : r < sizes.length) :
    ∃ x ∈ cyclicBlock hk i₀ sizes r,
      (inducedCyclePartition hk P).part x = cyclicBlock hk i₀ sizes r := by
  have hsr : 1 ≤ sizes[r] := hpos sizes[r] (List.getElem_mem hr)
  have hsum_le : blockStart sizes r + sizes[r] ≤ k := hsum ▸ blockStart_add_le_sum hr
  let x₀ : ZMod k := i₀ + (blockStart sizes r : ZMod k)
  have hx₀ : x₀ ∈ cyclicBlock hk i₀ sizes r := by
    rw [mem_cyclicBlock_iff hk i₀ hsum hr]
    simp only [x₀, add_sub_cancel_left,
      ZMod.val_natCast_of_lt (by omega : blockStart sizes r < k)]
    exact listBlockIdx_eq_of_mem sizes hr le_rfl (by omega)
  refine ⟨x₀, hx₀, ?_⟩
  have hreach_mem : ∀ d < sizes[r],
      (cyclePartitionGraph hk P).Reachable x₀ (x₀ + (d : ZMod k)) := by
    intro d hd
    induction d with
    | zero => simp
    | succ d ih =>
      refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ((hadj_iff _ _).mpr ?_))
      refine ⟨Or.inl (by push_cast; ring), ?_⟩
      have ht1 : ((x₀ + (d : ZMod k)) - i₀).val = blockStart sizes r + d := by
        have heq : (x₀ + (d : ZMod k)) - i₀ = ((blockStart sizes r + d : ℕ) : ZMod k) := by
          dsimp [x₀]; push_cast; ring
        rw [heq, ZMod.val_natCast_of_lt (by omega)]
      have ht2 : ((x₀ + ((d + 1 : ℕ) : ZMod k)) - i₀).val = blockStart sizes r + (d + 1) := by
        have heq : (x₀ + ((d + 1 : ℕ) : ZMod k)) - i₀ =
            ((blockStart sizes r + (d + 1) : ℕ) : ZMod k) := by
          dsimp [x₀]; push_cast; ring
        rw [heq, ZMod.val_natCast_of_lt (by omega)]
      rw [ht1, ht2,
        listBlockIdx_eq_of_mem sizes hr (by omega) (by omega),
        listBlockIdx_eq_of_mem sizes hr (by omega) (by omega)]
  have hclosed : ∀ u v : ZMod k,
      u ∈ cyclicBlock hk i₀ sizes r → (cyclePartitionGraph hk P).Adj u v →
      v ∈ cyclicBlock hk i₀ sizes r := by
    intro u v hu hadj
    rw [mem_cyclicBlock_iff hk i₀ hsum hr] at hu ⊢
    exact ((hadj_iff u v).mp hadj).2.symm.trans hu
  have hwalk : ∀ {u v : ZMod k},
      (cyclePartitionGraph hk P).Walk u v →
      u ∈ cyclicBlock hk i₀ sizes r → v ∈ cyclicBlock hk i₀ sizes r := by
    intro u v w hu; induction w with
    | nil => exact hu
    | @cons u v _ huv _ ih => exact ih (hclosed u v hu huv)
  ext y
  rw [mem_part_inducedCyclePartition_iff]
  refine ⟨fun hreach ↦ by obtain ⟨w⟩ := hreach; exact hwalk w hx₀, fun hy ↦ ?_⟩
  obtain ⟨d, hd, rfl⟩ := (mem_cyclicBlock_exists hk i₀ sizes hr).mp hy
  have heq : i₀ + ((blockStart sizes r + d : ℕ) : ZMod k) = x₀ + (d : ZMod k) := by
    dsimp [x₀]; push_cast; ring
  rw [heq]
  exact hreach_mem d hd

private lemma inducedCyclePartition_parts_of_graph {k : ℕ} [NeZero k] (hk : 2 ≤ k) (i₀ : ZMod k)
    {sizes : List ℕ} (hsum : sizes.sum = k) (hpos : ∀ s ∈ sizes, 1 ≤ s)
    {P : Finpartition (Finset.univ : Finset (Fin k))}
    (hadj_iff : ∀ x y : ZMod k,
      (cyclePartitionGraph hk P).Adj x y ↔
        (y = x + 1 ∨ x = y + 1) ∧
          listBlockIdx sizes (x - i₀).val = listBlockIdx sizes (y - i₀).val) :
    (inducedCyclePartition hk P).parts =
      (Finset.range sizes.length).image (cyclicBlock hk i₀ sizes) := by
  ext U
  rw [Finset.mem_image]
  constructor
  · intro hU
    obtain ⟨x, hx⟩ := (inducedCyclePartition hk P).nonempty_of_mem_parts hU
    have hlt : (x - i₀).val < sizes.sum := hsum.symm ▸ ZMod.val_lt (x - i₀)
    let r := listBlockIdx sizes (x - i₀).val
    have hr : r < sizes.length := listBlockIdx_lt_length sizes hlt
    obtain ⟨x₀, hx₀, hpart⟩ := cyclicBlock_eq_part_of_graph hk i₀ hsum hpos hadj_iff hr
    have hxB : x ∈ cyclicBlock hk i₀ sizes r := (mem_cyclicBlock_iff hk i₀ hsum hr x).mpr rfl
    have hpart_x : (inducedCyclePartition hk P).part x = cyclicBlock hk i₀ sizes r := by
      rw [← hpart]
      exact (inducedCyclePartition hk P).part_eq_of_mem
        ((inducedCyclePartition hk P).part_mem.mpr (Finset.mem_univ x₀)) (hpart ▸ hxB)
    exact ⟨r, Finset.mem_range.mpr hr,
      hpart_x.symm.trans ((inducedCyclePartition hk P).part_eq_of_mem hU hx)⟩
  · rintro ⟨r, hr, rfl⟩
    rw [Finset.mem_range] at hr
    obtain ⟨x₀, _, hpart⟩ := cyclicBlock_eq_part_of_graph hk i₀ hsum hpos hadj_iff hr
    exact hpart ▸ (inducedCyclePartition hk P).part_mem.mpr (Finset.mem_univ x₀)

private lemma card_parts_of_graph {k : ℕ} [NeZero k] (hk : 2 ≤ k) (i₀ : ZMod k)
    {sizes : List ℕ} (hsum : sizes.sum = k) (hpos : ∀ s ∈ sizes, 1 ≤ s)
    {P : Finpartition (Finset.univ : Finset (Fin k))}
    (hadj_iff : ∀ x y : ZMod k,
      (cyclePartitionGraph hk P).Adj x y ↔
        (y = x + 1 ∨ x = y + 1) ∧
          listBlockIdx sizes (x - i₀).val = listBlockIdx sizes (y - i₀).val) :
    (inducedCyclePartition hk P).parts.card = sizes.length := by
  rw [inducedCyclePartition_parts_of_graph hk i₀ hsum hpos hadj_iff,
    Finset.card_image_of_injOn, Finset.card_range]
  intro r₁ hr₁ r₂ hr₂ heq
  rw [Finset.mem_coe, Finset.mem_range] at hr₁ hr₂
  by_contra hne
  have hdisj := disjoint_cyclicBlock hk i₀ hsum hr₁ hr₂ hne
  rw [heq, Finset.disjoint_self_iff_empty] at hdisj
  have hcard := card_cyclicBlock hk i₀ hsum hr₂
  rw [hdisj, Finset.card_empty] at hcard
  have hpos₂ := hpos sizes[r₂] (List.getElem_mem hr₂)
  omega

private lemma cyclePartitionGraph_adj_cyclicPartition {k : ℕ} (hk : 2 ≤ k) (i₀ : ZMod k)
    (sizes : List ℕ) (x y : ZMod k) :
    (cyclePartitionGraph hk (cyclicPartition hk i₀ sizes)).Adj x y ↔
      (y = x + 1 ∨ x = y + 1) ∧
        listBlockIdx sizes (x - i₀).val = listBlockIdx sizes (y - i₀).val := by
  rw [cyclePartitionGraph_adj, inSamePart_cyclicPartition]
  simp only [cyclicOffset, zmodFin_symm_apply_self]

/-- For an unmerged cyclic partition `cyclicPartition hk i₀ sizes` with `sizes.length = ⌈k / q⌉`
and all `s ∈ sizes` satisfying `1 ≤ s ≤ q`, `CycleEqCondA` holds and the $q$-chorded $k$-cycle
inequality is attained at equality. -/
theorem qChordedCycle_dotProduct_cyclicPartition {k q : ℕ} (hq2 : 2 ≤ q) (hqk : 2 * q ≤ k)
    (i₀ : ZMod k) {sizes : List ℕ} (hsum : sizes.sum = k) (hpos : ∀ s ∈ sizes, 1 ≤ s)
    (hle : ∀ s ∈ sizes, s ≤ q) (hlen : sizes.length = Nat.ceil ((k : ℝ) / (q : ℝ))) :
    qChordedCycleVec k q hq2 hqk ⬝ᵥ partitionVec (cyclicPartition (by omega : 2 ≤ k) i₀ sizes) =
      qChordedCycleRHS k q := by
  let _ : NeZero k := ⟨by omega⟩
  let hk : 2 ≤ k := by omega
  let P := cyclicPartition hk i₀ sizes
  have hadj := cyclePartitionGraph_adj_cyclicPartition hk i₀ sizes
  rw [qChordedCycle_eq_iff]
  left
  refine ⟨card_parts_of_graph hk i₀ hsum hpos hadj |>.trans hlen, fun U hU ↦ ?_, ?_⟩
  · rw [inducedCyclePartition_parts_of_graph hk i₀ hsum hpos hadj, Finset.mem_image] at hU
    obtain ⟨r, hr, rfl⟩ := hU
    rw [Finset.mem_range] at hr
    rw [card_cyclicBlock hk i₀ hsum hr]
    exact hle sizes[r] (List.getElem_mem hr)
  · intro V hV U₁ hU₁ U₂ hU₂ hne hsub₁ hsub₂
    rw [inducedCyclePartition_parts_of_graph hk i₀ hsum hpos hadj, Finset.mem_image] at hU₁ hU₂
    obtain ⟨r₁, hr₁, rfl⟩ := hU₁
    obtain ⟨r₂, hr₂, rfl⟩ := hU₂
    rw [Finset.mem_range] at hr₁ hr₂
    have hpos₁ : 0 < (cyclicBlock hk i₀ sizes r₁).card := by
      rw [card_cyclicBlock hk i₀ hsum hr₁]; exact hpos sizes[r₁] (List.getElem_mem hr₁)
    have hpos₂ : 0 < (cyclicBlock hk i₀ sizes r₂).card := by
      rw [card_cyclicBlock hk i₀ hsum hr₂]; exact hpos sizes[r₂] (List.getElem_mem hr₂)
    obtain ⟨x₁, hx₁⟩ := Finset.card_pos.mp hpos₁
    obtain ⟨x₂, hx₂⟩ := Finset.card_pos.mp hpos₂
    obtain ⟨v₁, hv₁, hvx₁⟩ := Finset.mem_image.mp (hsub₁ hx₁)
    obtain ⟨v₂, hv₂, hvx₂⟩ := Finset.mem_image.mp (hsub₂ hx₂)
    have hsame : inSamePart P v₁ v₂ := ⟨V, hV, hv₁, hv₂⟩
    rw [inSamePart_cyclicPartition] at hsame
    have h1 : cyclicOffset hk i₀ v₁ = (x₁ - i₀).val := congrArg (fun z ↦ (z - i₀).val) hvx₁
    have h2 : cyclicOffset hk i₀ v₂ = (x₂ - i₀).val := congrArg (fun z ↦ (z - i₀).val) hvx₂
    rw [mem_cyclicBlock_iff hk i₀ hsum hr₁] at hx₁
    rw [mem_cyclicBlock_iff hk i₀ hsum hr₂] at hx₂
    rw [h1, h2, hx₁, hx₂] at hsame
    exact False.elim (hne (congrArg (cyclicBlock hk i₀ sizes) hsame))

/-- Equality characterization for `mergeBlockIdx r₁ r₂` when `r₁ < r₂`. -/
theorem mergeBlockIdx_eq_iff {r₁ r₂ a b : ℕ} (hr12 : r₁ < r₂) :
    mergeBlockIdx r₁ r₂ a = mergeBlockIdx r₁ r₂ b ↔
      a = b ∨ (a = r₁ ∧ b = r₂) ∨ (a = r₂ ∧ b = r₁) := by
  dsimp [mergeBlockIdx]
  split_ifs <;> refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

/-- For a merged partition `mergedCyclicPartition hk i₀ sizes r₁ r₂` where `r₁ < r₂ < sizes.length`,
`sizes.length = ⌈k / q⌉`, all `s ∈ sizes` satisfy `1 ≤ s ≤ q`, and both cyclic gaps between
blocks `r₁` and `r₂` have size `≥ q`, `CycleEqCondA` holds and equality is attained. -/
theorem qChordedCycle_dotProduct_mergedCyclicPartition {k q : ℕ} (hq2 : 2 ≤ q) (hqk : 2 * q ≤ k)
    (i₀ : ZMod k) {sizes : List ℕ} (hsum : sizes.sum = k) (hpos : ∀ s ∈ sizes, 1 ≤ s)
    (hle : ∀ s ∈ sizes, s ≤ q) (hlen : sizes.length = Nat.ceil ((k : ℝ) / (q : ℝ)))
    {r₁ r₂ : ℕ} (hr12 : r₁ < r₂) (hr2 : r₂ < sizes.length)
    (hgap_fwd : q ≤ blockStart sizes r₂ - (blockStart sizes r₁ + sizes[r₁]))
    (hgap_bwd : q ≤ k - (blockStart sizes r₂ + sizes[r₂]) + blockStart sizes r₁) :
    qChordedCycleVec k q hq2 hqk ⬝ᵥ
        partitionVec (mergedCyclicPartition (by omega : 2 ≤ k) i₀ sizes r₁ r₂) =
      qChordedCycleRHS k q := by
  let _ : NeZero k := ⟨by omega⟩
  let hk : 2 ≤ k := by omega
  let P := mergedCyclicPartition hk i₀ sizes r₁ r₂
  have hr1 : r₁ < sizes.length := hr12.trans hr2
  have hsum_r2 : blockStart sizes r₂ + sizes[r₂] ≤ k := hsum ▸ blockStart_add_le_sum hr2
  have hsum_r1 : blockStart sizes r₁ + sizes[r₁] ≤ blockStart sizes r₂ := by
    have := blockStart_le_of_le (sizes := sizes) (by omega : r₁ + 1 ≤ r₂)
    rwa [blockStart_succ sizes hr1] at this
  have hno_adj : ∀ x y : ZMod k, (y = x + 1 ∨ x = y + 1) →
      ¬ (listBlockIdx sizes (x - i₀).val = r₁ ∧ listBlockIdx sizes (y - i₀).val = r₂) := by
    intro x y hxy ⟨hx, hy⟩
    rw [← mem_cyclicBlock_iff hk i₀ hsum hr1] at hx
    rw [← mem_cyclicBlock_iff hk i₀ hsum hr2] at hy
    obtain ⟨d₁, hd₁, rfl⟩ := (mem_cyclicBlock_exists hk i₀ sizes hr1).mp hx
    obtain ⟨d₂, hd₂, rfl⟩ := (mem_cyclicBlock_exists hk i₀ sizes hr2).mp hy
    let a := blockStart sizes r₁ + d₁
    let b := blockStart sizes r₂ + d₂
    have hval1 : (1 : ZMod k).val = 1 := by
      simpa using ZMod.val_natCast_of_lt (by omega : 1 < k)
    rcases hxy with heq | heq
    · have hsub : ((b - a : ℕ) : ZMod k) = 1 := by
        rw [Nat.cast_sub (by omega)]
        calc ((b : ZMod k) - (a : ZMod k))
            = (i₀ + ((b : ℕ) : ZMod k)) - (i₀ + ((a : ℕ) : ZMod k)) := by ring
          _ = 1 := by rw [heq]; ring
      have hval := congrArg ZMod.val hsub
      rw [ZMod.val_natCast_of_lt (by omega), hval1] at hval
      omega
    · have hsub : ((k - (b - a) : ℕ) : ZMod k) = 1 := by
        rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, Nat.cast_sub (by omega)]
        calc -((b : ZMod k) - (a : ZMod k))
            = (i₀ + ((a : ℕ) : ZMod k)) - (i₀ + ((b : ℕ) : ZMod k)) := by ring
          _ = 1 := by rw [heq]; ring
      have hval := congrArg ZMod.val hsub
      rw [ZMod.val_natCast_of_lt (by omega), hval1] at hval
      omega
  have hadj : ∀ x y : ZMod k,
      (cyclePartitionGraph hk P).Adj x y ↔
        (y = x + 1 ∨ x = y + 1) ∧
          listBlockIdx sizes (x - i₀).val = listBlockIdx sizes (y - i₀).val := fun x y ↦ by
    dsimp only [P]
    rw [cyclePartitionGraph_adj, inSamePart_mergedCyclicPartition]
    simp only [cyclicOffset, zmodFin_symm_apply_self, mergeBlockIdx_eq_iff hr12]
    refine and_congr_right fun hxy ↦ ⟨fun h ↦ ?_, fun h ↦ Or.inl h⟩
    rcases h with h | h | h
    · exact h
    · exact False.elim (hno_adj x y hxy h)
    · exact False.elim (hno_adj y x hxy.symm ⟨h.2, h.1⟩)
  rw [qChordedCycle_eq_iff]
  left
  refine ⟨card_parts_of_graph hk i₀ hsum hpos hadj |>.trans hlen, fun U hU ↦ ?_, ?_⟩
  · rw [inducedCyclePartition_parts_of_graph hk i₀ hsum hpos hadj, Finset.mem_image] at hU
    obtain ⟨r, hr, rfl⟩ := hU
    rw [Finset.mem_range] at hr
    rw [card_cyclicBlock hk i₀ hsum hr]
    exact hle sizes[r] (List.getElem_mem hr)
  · intro V hV U₁ hU₁ U₂ hU₂ hne hsub₁ hsub₂ x hx₁ y hy₂
    rw [inducedCyclePartition_parts_of_graph hk i₀ hsum hpos hadj, Finset.mem_image] at hU₁ hU₂
    obtain ⟨s₁, hs₁, rfl⟩ := hU₁
    obtain ⟨s₂, hs₂, rfl⟩ := hU₂
    rw [Finset.mem_range] at hs₁ hs₂
    have hs_ne : s₁ ≠ s₂ := fun h ↦ hne (congrArg (cyclicBlock hk i₀ sizes) h)
    obtain ⟨v₁, hv₁, hvx₁⟩ := Finset.mem_image.mp (hsub₁ hx₁)
    obtain ⟨v₂, hv₂, hvy₂⟩ := Finset.mem_image.mp (hsub₂ hy₂)
    have hsame : inSamePart P v₁ v₂ := ⟨V, hV, hv₁, hv₂⟩
    rw [inSamePart_mergedCyclicPartition] at hsame
    have h1 : cyclicOffset hk i₀ v₁ = (x - i₀).val := congrArg (fun z ↦ (z - i₀).val) hvx₁
    have h2 : cyclicOffset hk i₀ v₂ = (y - i₀).val := congrArg (fun z ↦ (z - i₀).val) hvy₂
    rw [h1, h2, (mem_cyclicBlock_iff hk i₀ hsum hs₁ x).mp hx₁,
      (mem_cyclicBlock_iff hk i₀ hsum hs₂ y).mp hy₂, mergeBlockIdx_eq_iff hr12] at hsame
    have hpair : (s₁ = r₁ ∧ s₂ = r₂) ∨ (s₁ = r₂ ∧ s₂ = r₁) := by
      rcases hsame with h | h | h
      · exact False.elim (hs_ne h)
      · exact Or.inl h
      · exact Or.inr h
    rcases hpair with ⟨hs₁_eq, hs₂_eq⟩ | ⟨hs₁_eq, hs₂_eq⟩
    · rw [hs₁_eq] at hx₁
      rw [hs₂_eq] at hy₂
      obtain ⟨d₁, hd₁, rfl⟩ := (mem_cyclicBlock_exists hk i₀ sizes hr1).mp hx₁
      obtain ⟨d₂, hd₂, rfl⟩ := (mem_cyclicBlock_exists hk i₀ sizes hr2).mp hy₂
      let a := blockStart sizes r₁ + d₁
      let b := blockStart sizes r₂ + d₂
      have hsub : (i₀ + ((a : ℕ) : ZMod k)) - (i₀ + ((b : ℕ) : ZMod k)) =
          ((k - (b - a) : ℕ) : ZMod k) := by
        rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, Nat.cast_sub (by omega)]
        ring
      change q < ((i₀ + ((a : ℕ) : ZMod k)) - (i₀ + ((b : ℕ) : ZMod k))).val
      rw [hsub, ZMod.val_natCast_of_lt (by omega)]
      omega
    · rw [hs₁_eq] at hx₁
      rw [hs₂_eq] at hy₂
      obtain ⟨d₂, hd₂, rfl⟩ := (mem_cyclicBlock_exists hk i₀ sizes hr2).mp hx₁
      obtain ⟨d₁, hd₁, rfl⟩ := (mem_cyclicBlock_exists hk i₀ sizes hr1).mp hy₂
      let a := blockStart sizes r₁ + d₁
      let b := blockStart sizes r₂ + d₂
      have hsub : (i₀ + ((b : ℕ) : ZMod k)) - (i₀ + ((a : ℕ) : ZMod k)) =
          ((b - a : ℕ) : ZMod k) := by
        rw [Nat.cast_sub (by omega)]
        ring
      change q < ((i₀ + ((b : ℕ) : ZMod k)) - (i₀ + ((a : ℕ) : ZMod k))).val
      rw [hsub, ZMod.val_natCast_of_lt (by omega)]
      omega

/-- For $k = m q + 1$ ($m \ge 2$), the partition with one block of size $q + 1$ and $m - 1$ blocks
of size $q$ satisfies `CycleEqCondB` and attains equality in the $q$-chorded $k$-cycle
inequality. -/
theorem qChordedCycle_dotProduct_oneLong {k q m : ℕ} (hq2 : 2 ≤ q) (hm2 : 2 ≤ m)
    (hk_eq : k = m * q + 1) (i₀ : ZMod k) :
    let hqk : 2 * q ≤ k := by nlinarith
    let sizes : List ℕ := (q + 1) :: List.replicate (m - 1) q
    qChordedCycleVec k q hq2 hqk ⬝ᵥ partitionVec (cyclicPartition (by omega : 2 ≤ k) i₀ sizes) =
      qChordedCycleRHS k q := by
  intro hqk sizes
  let _ : NeZero k := ⟨by omega⟩
  let hk : 2 ≤ k := by omega
  let P := cyclicPartition hk i₀ sizes
  have hsum : sizes.sum = k := by
    simp only [sizes, List.sum_cons, List.sum_replicate, smul_eq_mul]
    have hmul : (m - 1) * q + q = m * q := by
      calc (m - 1) * q + q = (m - 1 + 1) * q := by ring
        _ = m * q := by rw [Nat.sub_add_cancel (by omega)]
    omega
  have hpos : ∀ s ∈ sizes, 1 ≤ s := by
    intro s hs
    simp only [sizes, List.mem_cons, List.mem_replicate] at hs
    rcases hs with rfl | ⟨_, rfl⟩ <;> omega
  have hadj := cyclePartitionGraph_adj_cyclicPartition hk i₀ sizes
  have hL : Nat.ceil ((k : ℝ) / (q : ℝ)) = m + 1 := by
    rw [Nat.ceil_eq_iff (by omega : m + 1 ≠ 0)]
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    refine ⟨?_, ?_⟩
    · rw [lt_div_iff₀ hq_pos]
      have hm_sub : m + 1 - 1 = m := by omega
      rw [hm_sub]
      exact_mod_cast (by omega : m * q < k)
    · rw [div_le_iff₀ hq_pos]
      have h2 : ((m + 1 : ℕ) : ℝ) * (q : ℝ) = ((m * q + q : ℕ) : ℝ) := by push_cast; ring
      rw [h2]
      exact_mod_cast (by omega : k ≤ m * q + q)
  have hlen : sizes.length = m := by simp [sizes]; omega
  rw [qChordedCycle_eq_iff]
  right
  refine ⟨by rw [card_parts_of_graph hk i₀ hsum hpos hadj, hlen, hL]; omega,
    cyclicBlock hk i₀ sizes 0, ?_, ?_, ?_⟩
  · rw [inducedCyclePartition_parts_of_graph hk i₀ hsum hpos hadj]
    exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
  · rw [card_cyclicBlock hk i₀ hsum (by omega)]
    rfl
  · intro U' hU' hne'
    rw [inducedCyclePartition_parts_of_graph hk i₀ hsum hpos hadj, Finset.mem_image] at hU'
    obtain ⟨r, hr, rfl⟩ := hU'
    rw [Finset.mem_range] at hr
    have hr0 : r ≠ 0 := fun h0 ↦ hne' (by rw [h0])
    obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr0
    rw [card_cyclicBlock hk i₀ hsum hr]
    simp [sizes, List.getElem_replicate]

/-- Difference-vector summation identity: for $r_1 < r_2 < \mathrm{sizes.length}$, the dot
product of $b$ with $\varphi(i_0, \overline{a}) - \varphi(i_0, a)$ equals the sum of
`b (zmodEdge hk u v)` over $u \in B_{r_1}$ and $v \in B_{r_2}$. -/
theorem dotProduct_mergedCyclicPartition_sub {k : ℕ} (hk : 2 ≤ k) (i₀ : ZMod k)
    {sizes : List ℕ} (hsum : sizes.sum = k)
    {r₁ r₂ : ℕ} (hr12 : r₁ < r₂) (hr2 : r₂ < sizes.length)
    (b : CompleteEdge k → ℝ) :
    b ⬝ᵥ (partitionVec (mergedCyclicPartition hk i₀ sizes r₁ r₂) -
        partitionVec (cyclicPartition hk i₀ sizes)) =
      ∑ u ∈ cyclicBlock hk i₀ sizes r₁, ∑ v ∈ cyclicBlock hk i₀ sizes r₂,
        b (zmodEdge hk u v) := by
  classical
  let _ : NeZero k := ⟨by omega⟩
  have hr1 : r₁ < sizes.length := hr12.trans hr2
  have hdisj : Disjoint (cyclicBlock hk i₀ sizes r₁) (cyclicBlock hk i₀ sizes r₂) :=
    disjoint_cyclicBlock hk i₀ hsum hr1 hr2 hr12.ne
  have huv_ne : ∀ {u v : ZMod k},
      u ∈ cyclicBlock hk i₀ sizes r₁ → v ∈ cyclicBlock hk i₀ sizes r₂ → u ≠ v :=
    fun hu hv h ↦ Finset.disjoint_left.mp hdisj hu (by rw [h]; exact hv)
  let B₁ := cyclicBlock hk i₀ sizes r₁
  let B₂ := cyclicBlock hk i₀ sizes r₂
  have hmem₁ : ∀ v : Fin k, (zmodFin hk).symm v ∈ B₁ ↔
      listBlockIdx sizes (cyclicOffset hk i₀ v) = r₁ := fun v ↦ by
    rw [mem_cyclicBlock_iff hk i₀ hsum hr1]; rfl
  have hmem₂ : ∀ v : Fin k, (zmodFin hk).symm v ∈ B₂ ↔
      listBlockIdx sizes (cyclicOffset hk i₀ v) = r₂ := fun v ↦ by
    rw [mem_cyclicBlock_iff hk i₀ hsum hr2]; rfl
  let f : ZMod k × ZMod k → CompleteEdge k := fun p ↦ zmodEdge hk p.1 p.2
  have hinj : Set.InjOn f (B₁ ×ˢ B₂ : Finset (ZMod k × ZMod k)) := by
    rintro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ heq
    rw [Finset.mem_coe, Finset.mem_product] at h₁ h₂
    dsimp only [f] at heq
    rw [zmodEdge_of_ne hk (huv_ne h₁.1 h₁.2), zmodEdge_of_ne hk (huv_ne h₂.1 h₂.2),
      edgePair_eq_iff] at heq
    rcases heq with ⟨hu, hv⟩ | ⟨huv, _⟩
    · exact Prod.ext ((zmodFin hk).injective hu) ((zmodFin hk).injective hv)
    · exact False.elim (Finset.disjoint_left.mp hdisj h₁.1
        (by rw [(zmodFin hk).injective huv]; exact h₂.2))
  have hcoord : ∀ e : CompleteEdge k,
      (partitionVec (mergedCyclicPartition hk i₀ sizes r₁ r₂) -
        partitionVec (cyclicPartition hk i₀ sizes)) e =
        if e ∈ (B₁ ×ˢ B₂).image f then 1 else 0 := by
    intro e
    induction e using CompleteEdge.ind with
    | h u v huv =>
      simp only [Pi.sub_apply, partitionVec_edgePair, inSamePart_mergedCyclicPartition,
        inSamePart_cyclicPartition, mergeBlockIdx_eq_iff hr12]
      have himg : edgePair u v huv ∈ (B₁ ×ˢ B₂).image f ↔
          (listBlockIdx sizes (cyclicOffset hk i₀ u) = r₁ ∧
            listBlockIdx sizes (cyclicOffset hk i₀ v) = r₂) ∨
          (listBlockIdx sizes (cyclicOffset hk i₀ u) = r₂ ∧
            listBlockIdx sizes (cyclicOffset hk i₀ v) = r₁) := by
        rw [← hmem₁ u, ← hmem₂ v, ← hmem₂ u, ← hmem₁ v, Finset.mem_image]
        constructor
        · rintro ⟨⟨a, b⟩, hab, heq⟩
          rw [Finset.mem_product] at hab
          dsimp only [f] at heq
          rw [zmodEdge_of_ne hk (huv_ne hab.1 hab.2), edgePair_eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hab.1, hab.2]
        · rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
          · refine ⟨((zmodFin hk).symm u, (zmodFin hk).symm v),
              Finset.mem_product.mpr ⟨hu, hv⟩, ?_⟩
            dsimp only [f]
            rw [zmodEdge_of_ne hk (huv_ne hu hv), edgePair_eq_iff]
            exact Or.inl ⟨zmodFin_apply_symm hk u, zmodFin_apply_symm hk v⟩
          · refine ⟨((zmodFin hk).symm v, (zmodFin hk).symm u),
              Finset.mem_product.mpr ⟨hv, hu⟩, ?_⟩
            dsimp only [f]
            rw [zmodEdge_of_ne hk (huv_ne hv hu), edgePair_eq_iff]
            exact Or.inr ⟨zmodFin_apply_symm hk v, zmodFin_apply_symm hk u⟩
      by_cases heq : listBlockIdx sizes (cyclicOffset hk i₀ u) =
          listBlockIdx sizes (cyclicOffset hk i₀ v)
      · have hnot : ¬ ((listBlockIdx sizes (cyclicOffset hk i₀ u) = r₁ ∧
            listBlockIdx sizes (cyclicOffset hk i₀ v) = r₂) ∨
            (listBlockIdx sizes (cyclicOffset hk i₀ u) = r₂ ∧
            listBlockIdx sizes (cyclicOffset hk i₀ v) = r₁)) := by
          rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> omega
        have hnot_mem : edgePair u v huv ∉ (B₁ ×ˢ B₂).image f := mt himg.mp hnot
        simp [heq, hnot_mem]
      · by_cases hpair : (listBlockIdx sizes (cyclicOffset hk i₀ u) = r₁ ∧
            listBlockIdx sizes (cyclicOffset hk i₀ v) = r₂) ∨
            (listBlockIdx sizes (cyclicOffset hk i₀ u) = r₂ ∧
            listBlockIdx sizes (cyclicOffset hk i₀ v) = r₁)
        · have hmem : edgePair u v huv ∈ (B₁ ×ˢ B₂).image f := himg.mpr hpair
          simp [heq, hpair, hmem]
        · have hnot_mem : edgePair u v huv ∉ (B₁ ×ˢ B₂).image f := mt himg.mp hpair
          simp [heq, hpair, hnot_mem]
  simp_rw [dotProduct, hcoord, mul_ite, mul_one, mul_zero, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [Finset.sum_image hinj, Finset.sum_product]

end CyclicPartitions

end Papers.arxiv_2411_03407
