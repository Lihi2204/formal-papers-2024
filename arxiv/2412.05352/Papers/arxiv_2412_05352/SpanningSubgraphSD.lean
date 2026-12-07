module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuping Gao, Songling Shan, Guanghui Wang,
   "Vertex‐Distinguishing and Sum‐Distinguishing Edge Coloring of Regular Graphs",
   arXiv:2412.05352v2, https://arxiv.org/abs/2412.05352, DOI: https://doi.org/10.1002/jgt.70049.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.HajnalSzemeredi
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Hajnal–Szemerédi Interface and Spanning Star/Subdivided-Star Subgraph Claim

Formalization under standard Lean axioms of Theorem 2.2 (`\label{thm-equitable}`) and the Section 3
Claim (`arxiv.tex:489–622`) of Gao, Shan, and Wang (`arXiv:2412.05352v2`):

1. **Hajnal–Szemerédi equitable vertex `k`-coloring (`\label{thm-equitable}`)**: every finite simple
   graph `G` with `G.maxDegree + 1 ≤ k` admits a proper `[1, k]`-valued vertex coloring whose color
   classes differ in cardinality by at most `1`.
2. **Spanning star / subdivided-star subgraph `Q ≤ G` (`arxiv.tex:489–622`)**: every `d`-regular
   graph `G` on `n = 2 * m = 3 * q + r` vertices (`m ≥ 6`, `d ≥ 2n / 3`, `q = n / 3`, `r = n % 3`)
   admits a spanning subgraph `Q ≤ G` of maximum degree at most `3` together with a vertex bijection
   `(v_i, u_i, x_i)_{i ∈ Fin q}` plus `y_q` (when `r ≥ 1`) and `z_q` (when `r = 2`) decomposing `Q`
   into `q` copies of `K_{1,2}` (`r = 0`), `q - 1` copies of `K_{1,2}` and one `K_{1,3}` (`r = 1`),
   or `q - 1` copies of `K_{1,2}` and one once-subdivided `K_{1,3}` (`r = 2`).

## Main declarations

- `Papers.«arxiv-2412.05352».exists_equitable_vertex_kColoring`: Theorem 2.2
  (`\label{thm-equitable}`).
- `Papers.«arxiv-2412.05352».SDVertex`, `Papers.«arxiv-2412.05352».SDEdge`,
  `Papers.«arxiv-2412.05352».sdIncFinset`, `Papers.«arxiv-2412.05352».SDSpanningForest`: explicit
  vertex, edge, and incidence parameterization of `Q ≤ G`.
- `Papers.«arxiv-2412.05352».two_mul_div_three_add_mod_le_degree` and
  `Papers.«arxiv-2412.05352».exists_sd_spanning_subgraph`: Section 3 Claim constructing `Q ≤ G`.

## Source correspondence

- `arxiv.tex`, Theorem 2.2 (`\label{thm-equitable}`, lines 215–222)
  and Section 3 Claim (lines 489–622).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2412_05352

universe u

open Finset Set SimpleGraph

/-! ### 1. Hajnal–Szemerédi `[1, k]` Equitable Vertex Coloring -/

/-- Hajnal–Szemerédi equitable vertex coloring theorem: for any finite simple graph `G` and any
integer `k ≥ G.maxDegree + 1`, `G` admits a proper vertex coloring `c : V → ℕ` taking values in
`Set.Icc 1 k` whose color classes `V_i = {v | c v = i}` differ in cardinality by at most `1`
(hence have sizes between `⌊|V| / k⌋` and `⌈|V| / k⌉`). -/
theorem exists_equitable_vertex_kColoring {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : G.maxDegree + 1 ≤ k) :
    ∃ c : V → ℕ,
      (∀ v : V, c v ∈ Set.Icc 1 k) ∧
      (∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v) ∧
      (∀ i ∈ Set.Icc 1 k, ∀ j ∈ Set.Icc 1 k,
        (Finset.univ.filter fun v ↦ c v = i).card ≤
          (Finset.univ.filter fun v ↦ c v = j).card + 1) ∧
      (∀ i ∈ Set.Icc 1 k,
        Fintype.card V / k ≤ (Finset.univ.filter fun v ↦ c v = i).card ∧
          (Finset.univ.filter fun v ↦ c v = i).card ≤ (Fintype.card V + k - 1) / k) := by
  have hk_lt : G.maxDegree < k := Nat.lt_of_succ_le hk
  have hk1 : 1 ≤ k := le_trans (Nat.le_add_left 1 G.maxDegree) hk
  obtain ⟨φ, hφ⟩ := equitablyColorable_iff_isEquitableColoring.mp
    (equitablyColorable_of_maxDegree_lt (G := G) hk_lt)
  let c : V → ℕ := fun v ↦ (φ v).1 + 1
  have hfib (idx : Fin k) :
      (Finset.univ.filter fun v ↦ c v = idx.1 + 1) = φ.fiber idx := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Coloring.mem_fiber, c]
    exact ⟨fun h ↦ Fin.ext (Nat.add_right_cancel h), fun h ↦ congrArg (· + 1) (congrArg Fin.val h)⟩
  refine ⟨c,
    fun v ↦ ⟨Nat.le_add_left 1 (φ v).1, Nat.succ_le_of_lt (φ v).isLt⟩,
    fun u v hadj heq ↦ φ.valid hadj (Fin.ext (Nat.add_right_cancel heq)),
    fun i hi j hj ↦ ?_, fun i hi ↦ ?_⟩
  · let ia : Fin k := ⟨i - 1, Nat.sub_one_lt_of_le hi.1 hi.2⟩
    let jb : Fin k := ⟨j - 1, Nat.sub_one_lt_of_le hj.1 hj.2⟩
    rw [← Nat.sub_add_cancel hi.1, ← Nat.sub_add_cancel hj.1, hfib ia, hfib jb]
    exact hφ ia jb
  · let ia : Fin k := ⟨i - 1, Nat.sub_one_lt_of_le hi.1 hi.2⟩
    rw [← Nat.sub_add_cancel hi.1, hfib ia]
    exact ⟨hφ.div_le_card_fiber hk1 ia, hφ.card_fiber_le_ceil_div hk1 ia⟩

/-! ### 2. Vertex and Edge Index Types for the Spanning Star Forest `Q` -/

/-- Canonical `3 * q + r`-element vertex label type for the spanning star / subdivided-star forest
`Q`: `v i`, `u i`, `x i` for `i : Fin q` (`1`-indexed `i.1 + 1 ∈ [1, q]`), plus `extra ⟨0, _⟩`
(`y_q` when `r ≥ 1`) and `extra ⟨1, _⟩` (`z_q` when `r = 2`). -/
inductive SDVertex (q r : ℕ) : Type
  | v (i : Fin q) | u (i : Fin q) | x (i : Fin q) | extra (t : Fin r)

/-- Equivalence between `(Fin q ⊕ Fin q ⊕ Fin q) ⊕ Fin r` and `SDVertex q r`. -/
def sdVertexSumEquiv (q r : ℕ) : ((Fin q ⊕ Fin q ⊕ Fin q) ⊕ Fin r) ≃ SDVertex q r where
  toFun
    | Sum.inl (Sum.inl i) => .v i | Sum.inl (Sum.inr (Sum.inl i)) => .u i
    | Sum.inl (Sum.inr (Sum.inr i)) => .x i | Sum.inr t => .extra t
  invFun
    | .v i => Sum.inl (Sum.inl i) | .u i => Sum.inl (Sum.inr (Sum.inl i))
    | .x i => Sum.inl (Sum.inr (Sum.inr i)) | .extra t => Sum.inr t
  left_inv x := by rcases x with ((i | (i | i)) | t) <;> rfl
  right_inv y := by cases y <;> rfl

/-- Decidable equality on `SDVertex q r`. -/
instance instDecidableEqSDVertex (q r : ℕ) : DecidableEq (SDVertex q r) :=
  fun a b ↦ decidable_of_iff ((sdVertexSumEquiv q r).symm a = (sdVertexSumEquiv q r).symm b)
    (sdVertexSumEquiv q r).symm.injective.eq_iff

/-- Finite type instance on `SDVertex q r`. -/
instance instFintypeSDVertex (q r : ℕ) : Fintype (SDVertex q r) :=
  Fintype.ofEquiv _ (sdVertexSumEquiv q r)

/-- The model vertex type `SDVertex q r` has cardinality `3 * q + r`. -/
theorem card_sdVertex (q r : ℕ) : Fintype.card (SDVertex q r) = 3 * q + r := by
  rw [Fintype.card_congr (sdVertexSumEquiv q r).symm]
  simp only [Fintype.card_sum, Fintype.card_fin]; omega

/-- Canonical `2 * q + r`-element edge label type for the spanning star / subdivided-star forest
`Q`: `vu i` (`v_i u_i`), `vx i` (`v_i x_i`) for `i : Fin q`, plus `extra ⟨0, _⟩` (`v_q y_q` when
`r ≥ 1`) and `extra ⟨1, _⟩` (`y_q z_q` when `r = 2`). -/
inductive SDEdge (q r : ℕ) : Type
  | vu (i : Fin q) | vx (i : Fin q) | extra (t : Fin r)

/-- Equivalence between `(Fin q ⊕ Fin q) ⊕ Fin r` and `SDEdge q r`. -/
def sdEdgeSumEquiv (q r : ℕ) : ((Fin q ⊕ Fin q) ⊕ Fin r) ≃ SDEdge q r where
  toFun
    | Sum.inl (Sum.inl i) => .vu i | Sum.inl (Sum.inr i) => .vx i | Sum.inr t => .extra t
  invFun
    | .vu i => Sum.inl (Sum.inl i) | .vx i => Sum.inl (Sum.inr i) | .extra t => Sum.inr t
  left_inv x := by rcases x with ((i | i) | t) <;> rfl
  right_inv y := by cases y <;> rfl

/-- Decidable equality on `SDEdge q r`. -/
instance instDecidableEqSDEdge (q r : ℕ) : DecidableEq (SDEdge q r) :=
  fun a b ↦ decidable_of_iff ((sdEdgeSumEquiv q r).symm a = (sdEdgeSumEquiv q r).symm b)
    (sdEdgeSumEquiv q r).symm.injective.eq_iff

/-- Finite type instance on `SDEdge q r`. -/
instance instFintypeSDEdge (q r : ℕ) : Fintype (SDEdge q r) :=
  Fintype.ofEquiv _ (sdEdgeSumEquiv q r)

/-- The model edge type `SDEdge q r` has cardinality `2 * q + r`. -/
theorem card_sdEdge (q r : ℕ) : Fintype.card (SDEdge q r) = 2 * q + r := by
  rw [Fintype.card_congr (sdEdgeSumEquiv q r).symm]; simp only [Fintype.card_sum, Fintype.card_fin]
  omega

/-- First endpoint in `SDVertex q r` of a model edge `a : SDEdge q r`. -/
def sdEnd₁ {q r : ℕ} (hq : 1 ≤ q) : SDEdge q r → SDVertex q r
  | .vu i => .v i
  | .vx i => .v i
  | .extra t =>
      if t.1 = 0 then .v ⟨q - 1, by omega⟩ else .extra ⟨0, Nat.zero_lt_of_lt t.isLt⟩

/-- Second endpoint in `SDVertex q r` of a model edge `a : SDEdge q r`. -/
def sdEnd₂ {q r : ℕ} : SDEdge q r → SDVertex q r
  | .vu i => .u i | .vx i => .x i | .extra t => .extra t

@[simp] theorem sdEnd₁_vu {q r : ℕ} (hq : 1 ≤ q) (i : Fin q) :
    sdEnd₁ (r := r) hq (.vu i) = .v i := (rfl)
@[simp] theorem sdEnd₁_vx {q r : ℕ} (hq : 1 ≤ q) (i : Fin q) :
    sdEnd₁ (r := r) hq (.vx i) = .v i := (rfl)
@[simp] theorem sdEnd₁_extra {q r : ℕ} (hq : 1 ≤ q) (t : Fin r) :
    sdEnd₁ hq (.extra t) =
      if t.1 = 0 then .v ⟨q - 1, by omega⟩ else .extra ⟨0, Nat.zero_lt_of_lt t.isLt⟩ := (rfl)
@[simp] theorem sdEnd₂_vu {q r : ℕ} (i : Fin q) : sdEnd₂ (r := r) (.vu i) = .u i := (rfl)
@[simp] theorem sdEnd₂_vx {q r : ℕ} (i : Fin q) : sdEnd₂ (r := r) (.vx i) = .x i := (rfl)
@[simp] theorem sdEnd₂_extra {q r : ℕ} (t : Fin r) : sdEnd₂ (q := q) (.extra t) = .extra t := (rfl)

/-- Unordered vertex pair in `Sym2 (SDVertex q r)` associated to `a : SDEdge q r`. -/
def sdEdgeSym2 {q r : ℕ} (hq : 1 ≤ q) (a : SDEdge q r) : Sym2 (SDVertex q r) :=
  s(sdEnd₁ hq a, sdEnd₂ a)

@[simp] theorem sdEdgeSym2_apply {q r : ℕ} (hq : 1 ≤ q) (a : SDEdge q r) :
    sdEdgeSym2 hq a = s(sdEnd₁ hq a, sdEnd₂ a) := (rfl)

/-- Every model edge `a : SDEdge q r` has distinct endpoints in `SDVertex q r`. -/
theorem sdEnd₁_ne_sdEnd₂ {q r : ℕ} (hq : 1 ≤ q) (a : SDEdge q r) :
    sdEnd₁ hq a ≠ sdEnd₂ a := by
  cases a with
  | vu _ | vx _ => simp
  | extra t =>
    simp only [sdEnd₁_extra, sdEnd₂_extra]; split_ifs with h0
    · simp
    · exact fun h ↦ h0 (congrArg Fin.val (SDVertex.extra.inj h)).symm

/-- Distinct model edges in `SDEdge q r` induce distinct unordered vertex pairs. -/
theorem injective_sdEdgeSym2 {q r : ℕ} (hq : 1 ≤ q) :
    Function.Injective (sdEdgeSym2 (r := r) hq) := by
  intro a b hab
  simp only [sdEdgeSym2_apply, Sym2.eq_iff] at hab
  rcases a with i | i | t₁ <;> rcases b with j | j | t₂
  · rcases hab with ⟨h1, _⟩ | ⟨h1, _⟩; · exact congrArg SDEdge.vu (SDVertex.v.inj h1)
    · cases h1
  · rcases hab with ⟨_, h2⟩ | ⟨h1, _⟩; · cases h2
    · cases h1
  · simp only [sdEnd₁_vu, sdEnd₂_vu, sdEnd₁_extra, sdEnd₂_extra] at hab; split_ifs at hab
    · rcases hab with ⟨_, h2⟩ | ⟨h1, _⟩; · cases h2
      · cases h1
    · rcases hab with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
  · rcases hab with ⟨_, h2⟩ | ⟨h1, _⟩; · cases h2
    · cases h1
  · rcases hab with ⟨h1, _⟩ | ⟨h1, _⟩; · exact congrArg SDEdge.vx (SDVertex.v.inj h1)
    · cases h1
  · simp only [sdEnd₁_vx, sdEnd₂_vx, sdEnd₁_extra, sdEnd₂_extra] at hab; split_ifs at hab
    · rcases hab with ⟨_, h2⟩ | ⟨h1, _⟩; · cases h2
      · cases h1
    · rcases hab with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
  · simp only [sdEnd₁_vu, sdEnd₂_vu, sdEnd₁_extra, sdEnd₂_extra] at hab; split_ifs at hab
    · rcases hab with ⟨_, h2⟩ | ⟨_, h2⟩ <;> cases h2
    · rcases hab with ⟨h1, _⟩ | ⟨_, h2⟩; · cases h1
      · cases h2
  · simp only [sdEnd₁_vx, sdEnd₂_vx, sdEnd₁_extra, sdEnd₂_extra] at hab; split_ifs at hab
    · rcases hab with ⟨_, h2⟩ | ⟨_, h2⟩ <;> cases h2
    · rcases hab with ⟨h1, _⟩ | ⟨_, h2⟩; · cases h1
      · cases h2
  · simp only [sdEnd₁_extra, sdEnd₂_extra] at hab
    by_cases h1 : t₁.1 = 0 <;> by_cases h2 : t₂.1 = 0
    · exact congrArg SDEdge.extra (Fin.ext (h1.trans h2.symm))
    · simp only [h1, h2, ↓reduceIte] at hab; rcases hab with ⟨ha, _⟩ | ⟨ha, _⟩ <;> cases ha
    · simp only [h1, h2, ↓reduceIte] at hab; rcases hab with ⟨ha, _⟩ | ⟨_, hb⟩; · cases ha
      · cases hb
    · simp only [h1, h2, ↓reduceIte] at hab; rcases hab with ⟨_, hb⟩ | ⟨ha, _⟩
      · exact congrArg SDEdge.extra (SDVertex.extra.inj hb)
      · exact False.elim (h2 (congrArg Fin.val (SDVertex.extra.inj ha)).symm)

/-- Explicit finset of incident model edges at each `p : SDVertex q r`. -/
def sdIncFinset {q r : ℕ} : SDVertex q r → Finset (SDEdge q r)
  | .v i =>
      if h : 1 ≤ r ∧ i.1 = q - 1 then {.vu i, .vx i, .extra ⟨0, h.1⟩} else {.vu i, .vx i}
  | .u i => {.vu i}
  | .x i => {.vx i}
  | .extra t =>
      if h : t.1 = 0 ∧ 2 ≤ r then {.extra ⟨0, by omega⟩, .extra ⟨1, h.2⟩} else {.extra t}

@[simp] theorem sdIncFinset_v {q r : ℕ} (i : Fin q) :
    sdIncFinset (r := r) (.v i) =
      if h : 1 ≤ r ∧ i.1 = q - 1 then {.vu i, .vx i, .extra ⟨0, h.1⟩} else {.vu i, .vx i} := (rfl)
@[simp] theorem sdIncFinset_u {q r : ℕ} (i : Fin q) :
    sdIncFinset (r := r) (.u i) = {.vu i} := (rfl)
@[simp] theorem sdIncFinset_x {q r : ℕ} (i : Fin q) :
    sdIncFinset (r := r) (.x i) = {.vx i} := (rfl)
@[simp] theorem sdIncFinset_extra {q r : ℕ} (t : Fin r) :
    sdIncFinset (q := q) (.extra t) =
      if h : t.1 = 0 ∧ 2 ≤ r then {.extra ⟨0, by omega⟩, .extra ⟨1, h.2⟩} else {.extra t} := (rfl)

/-- For `1 ≤ q` and `r < 3`, the set of model edges incident to `p` equals `sdIncFinset p`. -/
theorem filter_mem_sdEdgeSym2_eq_sdIncFinset {q r : ℕ} (hq : 1 ≤ q) (hr : r < 3)
    (p : SDVertex q r) :
    (Finset.univ.filter fun a : SDEdge q r ↦ p ∈ sdEdgeSym2 hq a) = sdIncFinset p := by
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, sdEdgeSym2_apply, Sym2.mem_iff]
  rcases p with i | i | i | t
  · simp only [sdIncFinset_v]
    rcases a with j | j | t0
    · split_ifs <;> simp [SDVertex.v.injEq, eq_comm]
    · split_ifs <;> simp [SDVertex.v.injEq, eq_comm]
    · simp only [sdEnd₁_extra, sdEnd₂_extra]
      by_cases ht0 : t0.1 = 0
      · have hr1 : 1 ≤ r := by have := t0.isLt; omega
        have ht0_eq : t0 = ⟨0, hr1⟩ := Fin.ext ht0
        subst ht0_eq; simp only [↓reduceIte]
        by_cases hi : i.1 = q - 1
        · have hcond : 1 ≤ r ∧ i.1 = q - 1 := ⟨hr1, hi⟩
          have hi_eq : i = ⟨q - 1, by omega⟩ := Fin.ext hi
          simp [hcond, hi_eq]
        · have hcond : ¬ (1 ≤ r ∧ i.1 = q - 1) := fun h ↦ hi h.2
          have hi_ne : i ≠ ⟨q - 1, by omega⟩ := fun h ↦ hi (congrArg Fin.val h)
          simp [hcond, hi_ne]
      · simp only [ht0, ↓reduceIte]
        split_ifs with hcond
        · have hne : (⟨0, hcond.1⟩ : Fin r) ≠ t0 := fun h ↦ ht0 (congrArg Fin.val h).symm
          simp [hne.symm]
        · simp
  · rcases a with j | j | t0
    · simp [SDVertex.u.injEq, eq_comm]
    · simp
    · simp only [sdEnd₁_extra, sdEnd₂_extra, sdIncFinset_u, Finset.mem_singleton, reduceCtorEq]
      split_ifs <;> simp
  · rcases a with j | j | t0
    · simp
    · simp [SDVertex.x.injEq, eq_comm]
    · simp only [sdEnd₁_extra, sdEnd₂_extra, sdIncFinset_x, Finset.mem_singleton, reduceCtorEq]
      split_ifs <;> simp
  · simp only [sdIncFinset_extra]
    rcases a with j | j | t0
    · split_ifs <;> simp
    · split_ifs <;> simp
    · simp only [sdEnd₁_extra, sdEnd₂_extra]
      have ht_lt : t.1 < 3 := lt_trans t.isLt hr
      have ht0_lt : t0.1 < 3 := lt_trans t0.isLt hr
      split_ifs with h0 hcond hcond
      · simp [Fin.ext_iff, hcond.1, h0]
      · simp only [Finset.mem_singleton, SDEdge.extra.injEq]
        by_cases ht : t.1 = 0
        · have hr1 : r = 1 := by have := t.isLt; omega
          simp [show t0 = t from Fin.ext (by omega)]
        · have hne : t0 ≠ t := fun h ↦ ht (h ▸ h0)
          simp [hne, hne.symm]
      · have ht0_1 : t0.1 = 1 := by omega
        simp [Fin.ext_iff, hcond.1, ht0_1]
      · have ht : t.1 ≠ 0 := fun h ↦ hcond ⟨h, by omega⟩
        simp [SDVertex.extra.injEq, Fin.ext_iff, ht, eq_comm]

/-- Every model vertex `p : SDVertex q r` is incident to at most `3` edges in `SDEdge q r` when
`r < 3`. -/
theorem card_filter_mem_sdEdgeSym2_le_three {q r : ℕ} (hq : 1 ≤ q) (hr : r < 3)
    (p : SDVertex q r) :
    (Finset.univ.filter fun a : SDEdge q r ↦ p ∈ sdEdgeSym2 hq a).card ≤ 3 := by
  rw [filter_mem_sdEdgeSym2_eq_sdIncFinset hq hr p]
  rcases p with i | i | i | t
  · simp only [sdIncFinset_v]; split_ifs
    · exact (Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)
    · exact (Finset.card_insert_le _ _).trans (by simp)
  · simp
  · simp
  · simp only [sdIncFinset_extra]; split_ifs
    · exact (Finset.card_insert_le _ _).trans (by simp)
    · simp

/-! ### 3. Section 3 Claim: Constructing the Spanning Subgraph `Q ≤ G` via `Gᶜ` -/

/-- Spanning star / subdivided-star forest subgraph `Q ≤ G` together with its vertex bijection
`equiv : SDVertex q r ≃ V` decomposing `Q` into `K_{1,2}` components plus at most one `K_{1,3}`
(`r = 1`) or once-subdivided `K_{1,3}` (`r = 2`). -/
structure SDSpanningForest {V : Type u} (G : SimpleGraph V) (q r : ℕ) where
  /-- Positivity of the number of base components `q`. -/
  hq : 1 ≤ q
  /-- Remainder `r` modulo `3` satisfies `r < 3`. -/
  hr : r < 3
  /-- Bijection from the vertex label type `SDVertex q r` onto `V`. -/
  equiv : SDVertex q r ≃ V
  /-- Spanning star / subdivided-star forest subgraph `Q ≤ G`. -/
  Q : SimpleGraph V
  /-- Inclusion of `Q` as a spanning subgraph of `G`. -/
  le : Q ≤ G
  /-- Exact characterization of the edges of `Q` via `SDEdge q r` under `equiv`. -/
  adj_iff : ∀ w₁ w₂ : V, Q.Adj w₁ w₂ ↔
    ∃ a : SDEdge q r, s(equiv (sdEnd₁ hq a), equiv (sdEnd₂ a)) = s(w₁, w₂)

/-- Vertex `v_i` (`i : Fin q`, `1`-indexed `[1, q]`) of `SDSpanningForest`. -/
def SDSpanningForest.v {V : Type u} {G : SimpleGraph V} {q r : ℕ} (D : SDSpanningForest G q r)
    (i : Fin q) : V := D.equiv (.v i)
/-- Vertex `u_i` (`i : Fin q`, `1`-indexed `[1, q]`) of `SDSpanningForest`. -/
def SDSpanningForest.u {V : Type u} {G : SimpleGraph V} {q r : ℕ} (D : SDSpanningForest G q r)
    (i : Fin q) : V := D.equiv (.u i)
/-- Vertex `x_i` (`i : Fin q`, `1`-indexed `[1, q]`) of `SDSpanningForest`. -/
def SDSpanningForest.x {V : Type u} {G : SimpleGraph V} {q r : ℕ} (D : SDSpanningForest G q r)
    (i : Fin q) : V := D.equiv (.x i)
/-- Extra vertex `y_q` (`1 ≤ r`) of `SDSpanningForest`. -/
def SDSpanningForest.yq {V : Type u} {G : SimpleGraph V} {q r : ℕ} (D : SDSpanningForest G q r)
    (hr1 : 1 ≤ r) : V := D.equiv (.extra ⟨0, hr1⟩)
/-- Extra vertex `z_q` (`2 ≤ r`) of `SDSpanningForest`. -/
def SDSpanningForest.zq {V : Type u} {G : SimpleGraph V} {q r : ℕ} (D : SDSpanningForest G q r)
    (hr2 : 2 ≤ r) : V := D.equiv (.extra ⟨1, hr2⟩)

@[simp] theorem SDSpanningForest.v_apply {V : Type u} {G : SimpleGraph V} {q r : ℕ}
    (D : SDSpanningForest G q r) (i : Fin q) : D.v i = D.equiv (.v i) := (rfl)
@[simp] theorem SDSpanningForest.u_apply {V : Type u} {G : SimpleGraph V} {q r : ℕ}
    (D : SDSpanningForest G q r) (i : Fin q) : D.u i = D.equiv (.u i) := (rfl)
@[simp] theorem SDSpanningForest.x_apply {V : Type u} {G : SimpleGraph V} {q r : ℕ}
    (D : SDSpanningForest G q r) (i : Fin q) : D.x i = D.equiv (.x i) := (rfl)
@[simp] theorem SDSpanningForest.yq_apply {V : Type u} {G : SimpleGraph V} {q r : ℕ}
    (D : SDSpanningForest G q r) (hr1 : 1 ≤ r) : D.yq hr1 = D.equiv (.extra ⟨0, hr1⟩) := (rfl)
@[simp] theorem SDSpanningForest.zq_apply {V : Type u} {G : SimpleGraph V} {q r : ℕ}
    (D : SDSpanningForest G q r) (hr2 : 2 ≤ r) : D.zq hr2 = D.equiv (.extra ⟨1, hr2⟩) := (rfl)

/-- Every edge index `a : SDEdge q r` gives an edge of `D.Q`. -/
theorem SDSpanningForest.adj_Q_of_edge {V : Type u} {G : SimpleGraph V} {q r : ℕ}
    (D : SDSpanningForest G q r) (a : SDEdge q r) :
    D.Q.Adj (D.equiv (sdEnd₁ D.hq a)) (D.equiv (sdEnd₂ a)) := (D.adj_iff _ _).mpr ⟨a, rfl⟩

/-- Every edge index `a : SDEdge q r` gives an edge of the ambient graph `G`. -/
theorem SDSpanningForest.adj_G_of_edge {V : Type u} {G : SimpleGraph V} {q r : ℕ}
    (D : SDSpanningForest G q r) (a : SDEdge q r) :
    G.Adj (D.equiv (sdEnd₁ D.hq a)) (D.equiv (sdEnd₂ a)) := D.le (D.adj_Q_of_edge a)

/-- Integer ceiling consequence `2 * ((2 * m) / 3) + (2 * m) % 3 ≤ d` when `2 * (2 * m) / 3 ≤ d`. -/
theorem two_mul_div_three_add_mod_le_degree {m d : ℕ}
    (hd : (2 : ℝ) * (2 * m : ℝ) / 3 ≤ (d : ℝ)) : 2 * ((2 * m) / 3) + (2 * m) % 3 ≤ d := by
  have hnat : 4 * m ≤ 3 * d := by exact_mod_cast (show (4 * m : ℝ) ≤ (3 * d : ℝ) by linarith)
  omega

private lemma exists_unique_one_of_sum_eq_one {k : ℕ} {f : Fin k → ℕ}
    (hsum : ∑ i : Fin k, f i = 1) : ∃ i₀ : Fin k, f i₀ = 1 ∧ ∀ j : Fin k, j ≠ i₀ → f j = 0 := by
  have hex : ∃ i₀ : Fin k, f i₀ ≠ 0 := by
    by_contra hall; push Not at hall
    have : ∑ i : Fin k, f i = 0 := Finset.sum_eq_zero fun i _ ↦ hall i; omega
  obtain ⟨i₀, hi₀⟩ := hex
  have hpair (j : Fin k) (hj : j ≠ i₀) : f i₀ + f j ≤ 1 := by
    have hle := Finset.sum_le_sum_of_subset (Finset.subset_univ ({i₀, j} : Finset (Fin k))) (f := f)
    rwa [Finset.sum_pair hj.symm, hsum] at hle
  have hi₀_le := Finset.single_le_sum (fun i _ ↦ Nat.zero_le (f i)) (Finset.mem_univ i₀)
  exact ⟨i₀, by omega, fun j hj ↦ by have := hpair j hj; omega⟩

private lemma adj_of_isIndepSet_compl {V : Type u} {G : SimpleGraph V} {S : Finset V}
    (hS : Gᶜ.IsIndepSet (S : Set V)) {x y : V} (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) :
    G.Adj x y := by by_contra hna; exact hS hx hy hne ((G.compl_adj x y).mpr ⟨hne, hna⟩)

private def mkSDSpanningForest {V : Type u} {G : SimpleGraph V} {q r : ℕ} (hq : 1 ≤ q) (hr : r < 3)
    (equiv : SDVertex q r ≃ V) (hadj : ∀ a, G.Adj (equiv (sdEnd₁ hq a)) (equiv (sdEnd₂ a))) :
    SDSpanningForest G q r where
  hq := hq; hr := hr; equiv := equiv
  Q := {
    Adj w₁ w₂ := ∃ a : SDEdge q r, s(equiv (sdEnd₁ hq a), equiv (sdEnd₂ a)) = s(w₁, w₂)
    symm := ⟨fun _ _ ⟨a, ha⟩ ↦ ⟨a, ha.trans Sym2.eq_swap⟩⟩
    loopless := ⟨fun _ ⟨a, ha⟩ ↦ by
      rcases Sym2.eq_iff.mp ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        exact sdEnd₁_ne_sdEnd₂ hq a (equiv.injective (h1.trans h2.symm))⟩ }
  le := fun {_ _} ⟨a, ha⟩ ↦ by
    rcases Sym2.eq_iff.mp ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; · exact hadj a
    · exact (hadj a).symm
  adj_iff := fun _ _ ↦ Iff.rfl

/-- Every `d`-regular graph `G` on `2 * m` vertices (`6 ≤ m`, `2 * (2 * m) / 3 ≤ d`) admits a
spanning star / subdivided-star forest `SDSpanningForest G ((2 * m) / 3) ((2 * m) % 3)`. -/
theorem exists_sd_spanning_subgraph {V : Type u} [Fintype V]
    {m d : ℕ} (hcardV : Fintype.card V = 2 * m) (hm : 6 ≤ m)
    (hd : (2 : ℝ) * (2 * m : ℝ) / 3 ≤ (d : ℝ))
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree d) :
    Nonempty (SDSpanningForest G ((2 * m) / 3) ((2 * m) % 3)) := by
  classical
  let q : ℕ := (2 * m) / 3
  let r : ℕ := (2 * m) % 3
  have hqr : 3 * q + r = 2 * m := Nat.div_add_mod (2 * m) 3
  have hr_lt : r < 3 := Nat.mod_lt (2 * m) (by decide)
  have hq_ge : 4 ≤ q := by omega
  have hq1 : 1 ≤ q := by omega
  have hd_lb : 2 * q + r ≤ d := two_mul_div_three_add_mod_le_degree hd
  have hd_lt : d < 2 * m := by
    obtain ⟨v₀⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have hlt := G.degree_lt_card_verts v₀; rwa [hreg v₀, hcardV] at hlt
  have hmaxCompl : Gᶜ.maxDegree ≤ q - 1 :=
    Gᶜ.maxDegree_le_of_forall_degree_le (q - 1) fun v ↦ by
      have hdeg := G.degree_compl v; rw [hcardV, hreg v] at hdeg; omega
  by_cases hr2 : r ≤ 1
  · obtain ⟨S, hdisj, hbiU, hind, _, hdiv_le, hle_ceil⟩ :=
      exists_equitable_indepSet_partition_of_maxDegree_lt (G := Gᶜ) (k := q) (by omega)
    have hsumS : ∑ i : Fin q, (S i).card = 3 * q + r := by
      have hc := congrArg Finset.card hbiU
      rw [Finset.card_biUnion (fun i _ j _ hij ↦ hdisj (Set.mem_univ i) (Set.mem_univ j) hij),
        Finset.card_univ, hcardV, ← hqr] at hc; exact hc
    by_cases hr0 : r = 0
    · have hcard3 (i : Fin q) : (S i).card = 3 := by
        have h1 := hdiv_le i; have h2 := hle_ceil i; rw [hcardV, ← hqr, hr0] at h1 h2
        have hq_pos : 0 < q := by omega
        have hd1 : (3 * q + 0) / q = 3 := by
          rw [add_zero, mul_comm]; exact Nat.mul_div_right 3 hq_pos
        have hd2 : (3 * q + 0 + q - 1) / q = 3 := by
          have : 3 * q + 0 + q - 1 = q * 3 + (q - 1) := by omega
          rw [this, Nat.mul_add_div hq_pos, Nat.div_eq_of_lt (by omega)]
        omega
      let eS (i : Fin q) : Fin 3 ≃ S i :=
        (Fintype.equivOfCardEq (by rw [Fintype.card_coe, hcard3 i, Fintype.card_fin])).symm
      let f : SDVertex q r → V := fun p ↦ match p with
        | .v i => (eS i 0).1 | .u i => (eS i 1).1 | .x i => (eS i 2).1
        | .extra t => False.elim (by have := t.isLt; omega)
      have hf_mem (i : Fin q) : f (.v i) ∈ S i ∧ f (.u i) ∈ S i ∧ f (.x i) ∈ S i :=
        ⟨(eS i 0).2, (eS i 1).2, (eS i 2).2⟩
      have hf_inj : Function.Injective f := by
        intro a b hab
        have hmem_eq {i j : Fin q} (hi : f a ∈ S i) (hj : f b ∈ S j) : i = j := by
          by_contra hij
          exact Finset.disjoint_left.mp (hdisj (Set.mem_univ i) (Set.mem_univ j) hij) hi (hab ▸ hj)
        rcases a with i | i | i | t <;> try exact False.elim (by have := t.isLt; omega)
        all_goals
          rcases b with j | j | j | tb <;> try exact False.elim (by have := tb.isLt; omega)
        all_goals
          have hij : i = j := hmem_eq
            (by first | exact (hf_mem i).1 | exact (hf_mem i).2.1 | exact (hf_mem i).2.2)
            (by first | exact (hf_mem j).1 | exact (hf_mem j).2.1 | exact (hf_mem j).2.2)
          subst hij; have he : (_ : Fin 3) = _ := (eS i).injective (Subtype.ext hab)
          first | rfl | exact False.elim (by cases he)
      let eqv : SDVertex q r ≃ V := Equiv.ofBijective f
        ((Fintype.bijective_iff_injective_and_card f).mpr
          ⟨hf_inj, by rw [card_sdVertex, hqr, hcardV]⟩)
      refine ⟨mkSDSpanningForest hq1 hr_lt eqv fun a ↦ ?_⟩
      rcases a with i | i | t
      · exact adj_of_isIndepSet_compl (hind i) (eS i 0).2 (eS i 1).2 fun h ↦ by
          cases (eS i).injective (Subtype.ext h)
      · exact adj_of_isIndepSet_compl (hind i) (eS i 0).2 (eS i 2).2 fun h ↦ by
          cases (eS i).injective (Subtype.ext h)
      · exact False.elim (by have := t.isLt; omega)
    · have hr1 : r = 1 := by omega
      have hbounds (i : Fin q) : 3 ≤ (S i).card ∧ (S i).card ≤ 4 := by
        have h1 := hdiv_le i; have h2 := hle_ceil i; rw [hcardV, ← hqr, hr1] at h1 h2
        have hq_pos : 0 < q := by omega
        have hd1 : (3 * q + 1) / q = 3 := by
          have : 3 * q + 1 = q * 3 + 1 := by omega
          rw [this, Nat.mul_add_div hq_pos, Nat.div_eq_of_lt (by omega)]
        have hd2 : (3 * q + 1 + q - 1) / q = 4 := by
          have : 3 * q + 1 + q - 1 = 4 * q := by omega
          rw [this, mul_comm]; exact Nat.mul_div_right 4 hq_pos
        omega
      have hsum_diff : ∑ i : Fin q, ((S i).card - 3) = 1 := by
        have hadd : ∑ i : Fin q, (((S i).card - 3) + 3) = 3 * q + 1 := by
          rw [Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hbounds i).1, hsumS, hr1]
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul] at hadd; omega
      obtain ⟨i₀, hi₀, hrest⟩ := exists_unique_one_of_sum_eq_one hsum_diff
      let lastQ : Fin q := ⟨q - 1, by omega⟩
      let σ : Fin q ≃ Fin q := Equiv.swap lastQ i₀
      let S' : Fin q → Finset V := fun i ↦ S (σ i)
      have hS'_last : (S' lastQ).card = 4 := by
        have := (hbounds i₀).1; dsimp [S', σ]; rw [Equiv.swap_apply_left]; omega
      have hS'_lt (i : Fin q) (hi : i ≠ lastQ) : (S' i).card = 3 := by
        have hne : σ i ≠ i₀ := fun h ↦
          hi (σ.injective (h.trans (Equiv.swap_apply_left lastQ i₀).symm))
        have := (hbounds (σ i)).1; have := hrest (σ i) hne; dsimp [S']; omega
      let eLast : Fin 4 ≃ S' lastQ :=
        (Fintype.equivOfCardEq (by rw [Fintype.card_coe, hS'_last, Fintype.card_fin])).symm
      let eOth (i : {j : Fin q // j ≠ lastQ}) : Fin 3 ≃ S' i.1 :=
        (Fintype.equivOfCardEq (by rw [Fintype.card_coe, hS'_lt i.1 i.2, Fintype.card_fin])).symm
      let f : SDVertex q r → V := fun p ↦ match p with
        | .v i => if hi : i = lastQ then (eLast 0).1 else (eOth ⟨i, hi⟩ 0).1
        | .u i => if hi : i = lastQ then (eLast 1).1 else (eOth ⟨i, hi⟩ 1).1
        | .x i => if hi : i = lastQ then (eLast 2).1 else (eOth ⟨i, hi⟩ 2).1
        | .extra _ => (eLast 3).1
      let hidx : SDVertex q r → Fin q := fun p ↦ match p with
        | .v i | .u i | .x i => i | .extra _ => lastQ
      have hf_in (p : SDVertex q r) : f p ∈ S' (hidx p) := by
        rcases p with i | i | i | _
        · dsimp [f, hidx]; split_ifs with hi; · exact hi ▸ (eLast 0).2
          · exact (eOth ⟨i, hi⟩ 0).2
        · dsimp [f, hidx]; split_ifs with hi; · exact hi ▸ (eLast 1).2
          · exact (eOth ⟨i, hi⟩ 1).2
        · dsimp [f, hidx]; split_ifs with hi; · exact hi ▸ (eLast 2).2
          · exact (eOth ⟨i, hi⟩ 2).2
        · exact (eLast 3).2
      have hf_inj : Function.Injective f := by
        intro a b hab
        have hidx_eq : hidx a = hidx b := by
          by_contra hij
          exact Finset.disjoint_left.mp
            (hdisj (Set.mem_univ _) (Set.mem_univ _) (σ.injective.ne hij)) (hf_in a) (hab ▸ hf_in b)
        by_cases hL : hidx a = lastQ
        · have hLb : hidx b = lastQ := hidx_eq.symm.trans hL
          rcases a with i | i | i | ta <;> rcases b with j | j | j | tb
          all_goals
            dsimp only [hidx] at hL hLb; (try subst hL); (try subst hLb)
            dsimp only [f] at hab; simp only [↓reduceDIte] at hab
            first
              | rfl
              | (have he := eLast.injective (Subtype.ext hab); cases he)
              | exact congrArg SDVertex.extra
                  (Fin.ext (by have := ta.isLt; have := tb.isLt; omega))
        · have hLb : hidx b ≠ lastQ := hidx_eq ▸ hL
          rcases a with i | i | i | _ <;> try exact False.elim (hL rfl)
          all_goals rcases b with j | j | j | _ <;> try exact False.elim (hLb rfl)
          all_goals
            dsimp only [hidx] at hidx_eq hL; subst hidx_eq
            dsimp only [f] at hab; simp only [hL, ↓reduceDIte] at hab
            first | rfl | (have he := (eOth ⟨i, hL⟩).injective (Subtype.ext hab); cases he)
      let eqv : SDVertex q r ≃ V := Equiv.ofBijective f
        ((Fintype.bijective_iff_injective_and_card f).mpr
          ⟨hf_inj, by rw [card_sdVertex, hqr, hcardV]⟩)
      refine ⟨mkSDSpanningForest hq1 hr_lt eqv fun a ↦ ?_⟩
      have hind' (i : Fin q) : Gᶜ.IsIndepSet (S' i : Set V) := hind (σ i)
      rcases a with i | i | t
      · exact adj_of_isIndepSet_compl (hind' i) (hf_in (.v i)) (hf_in (.u i))
          (eqv.injective.ne (sdEnd₁_ne_sdEnd₂ hq1 (.vu i)))
      · exact adj_of_isIndepSet_compl (hind' i) (hf_in (.v i)) (hf_in (.x i))
          (eqv.injective.ne (sdEnd₁_ne_sdEnd₂ hq1 (.vx i)))
      · have ht0 : t.1 = 0 := by have := t.isLt; omega
        have h1 : eqv (sdEnd₁ hq1 (.extra t)) ∈ S' lastQ := by
          change f (sdEnd₁ hq1 (.extra t)) ∈ S' lastQ
          simp only [sdEnd₁_extra, ht0, ↓reduceIte]; exact hf_in (.v lastQ)
        exact adj_of_isIndepSet_compl (hind' lastQ) h1 (hf_in (.extra t))
          (eqv.injective.ne (sdEnd₁_ne_sdEnd₂ hq1 (.extra t)))
  · have hr_eq : r = 2 := by omega
    obtain ⟨S, hdisj, hbiU, hind, _, hdiv_le, hle_ceil⟩ :=
      exists_equitable_indepSet_partition_of_maxDegree_lt (G := Gᶜ) (k := q + 1) (by omega)
    have hsumS : ∑ j : Fin (q + 1), (S j).card = 3 * q + 2 := by
      have hc := congrArg Finset.card hbiU
      rw [Finset.card_biUnion (fun i _ j _ hij ↦ hdisj (Set.mem_univ i) (Set.mem_univ j) hij),
        Finset.card_univ, hcardV, ← hqr, hr_eq] at hc; exact hc
    have hbounds (j : Fin (q + 1)) : 2 ≤ (S j).card ∧ (S j).card ≤ 3 := by
      have h1 := hdiv_le j; have h2 := hle_ceil j; rw [hcardV, ← hqr, hr_eq] at h1 h2
      have hq1_pos : 0 < q + 1 := by omega
      have hd1 : (3 * q + 2) / (q + 1) = 2 := by
        have : 3 * q + 2 = (q + 1) * 2 + q := by omega
        rw [this, Nat.mul_add_div hq1_pos, Nat.div_eq_of_lt (by omega)]
      have hd2 : (3 * q + 2 + (q + 1) - 1) / (q + 1) = 3 := by
        have : 3 * q + 2 + (q + 1) - 1 = (q + 1) * 3 + (q - 1) := by omega
        rw [this, Nat.mul_add_div hq1_pos, Nat.div_eq_of_lt (by omega)]
      omega
    have hsum_diff : ∑ j : Fin (q + 1), (3 - (S j).card) = 1 := by
      have hadd : ∑ j : Fin (q + 1), ((3 - (S j).card) + (S j).card) = 3 * (q + 1) := by
        rw [Finset.sum_congr rfl fun j _ ↦ Nat.sub_add_cancel (hbounds j).2, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
      rw [Finset.sum_add_distrib, hsumS] at hadd; omega
    obtain ⟨j₀, hj₀, hrest⟩ := exists_unique_one_of_sum_eq_one hsum_diff
    have hSj₀ : (S j₀).card = 2 := by have := (hbounds j₀).1; omega
    have hSj_oth (j : Fin (q + 1)) (hj : j ≠ j₀) : (S j).card = 3 := by
      have := (hbounds j).2; have := hrest j hj; omega
    let ePair : Fin 2 ≃ S j₀ :=
      (Fintype.equivOfCardEq (by rw [Fintype.card_coe, hSj₀, Fintype.card_fin])).symm
    let yq : V := (ePair 0).1
    let zq : V := (ePair 1).1
    have hyq_out : ∃ w₀ ∈ G.neighborFinset yq, w₀ ∉ S j₀ := by
      by_contra hsub; push Not at hsub
      have hsub' : G.neighborFinset yq ⊆ (S j₀).erase yq := fun w hw ↦
        Finset.mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset yq w).mp hw)).symm, hsub w hw⟩
      have hcard_nb := Finset.card_le_card hsub'
      rw [G.card_neighborFinset_eq_degree, hreg yq, Finset.card_erase_of_mem (ePair 0).2,
        hSj₀] at hcard_nb; omega
    obtain ⟨w₀, hw₀_nb, hw₀_not⟩ := hyq_out
    have hadj_yqw₀ : G.Adj w₀ yq := ((G.mem_neighborFinset yq w₀).mp hw₀_nb).symm
    obtain ⟨j₁, _, hw₀_Sj₁⟩ := Finset.mem_biUnion.mp (hbiU ▸ Finset.mem_univ w₀)
    have hj₁_ne : j₁ ≠ j₀ := fun h ↦ hw₀_not (h ▸ hw₀_Sj₁)
    have hcard_sub : Fintype.card {j : Fin (q + 1) // j ≠ j₀} = Fintype.card (Fin q) := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_fin]
      have : Fintype.card {x : Fin (q + 1) // x = j₀} = 1 := Fintype.card_unique; omega
    let τ₀ : Fin q ≃ {j : Fin (q + 1) // j ≠ j₀} := (Fintype.equivOfCardEq hcard_sub).symm
    let lastQ : Fin q := ⟨q - 1, by omega⟩
    let τ : Fin q ≃ {j : Fin (q + 1) // j ≠ j₀} :=
      (Equiv.swap lastQ (τ₀.symm ⟨j₁, hj₁_ne⟩)).trans τ₀
    have hτ_last : (τ lastQ).1 = j₁ := by simp [τ, Equiv.swap_apply_left]
    have herase_card : ((S j₁).erase w₀).card = 2 := by
      rw [Finset.card_erase_of_mem hw₀_Sj₁, hSj_oth j₁ hj₁_ne]
    let eRem : Fin 2 ≃ (S j₁).erase w₀ :=
      (Fintype.equivOfCardEq (by rw [Fintype.card_coe, herase_card, Fintype.card_fin])).symm
    let eTri (i : {i : Fin q // i ≠ lastQ}) : Fin 3 ≃ S (τ i.1).1 :=
      (Fintype.equivOfCardEq (by
        rw [Fintype.card_coe, hSj_oth (τ i.1).1 (τ i.1).2, Fintype.card_fin])).symm
    let f : SDVertex q r → V := fun p ↦ match p with
      | .v i => if hi : i = lastQ then w₀ else (eTri ⟨i, hi⟩ 0).1
      | .u i => if hi : i = lastQ then (eRem 0).1 else (eTri ⟨i, hi⟩ 1).1
      | .x i => if hi : i = lastQ then (eRem 1).1 else (eTri ⟨i, hi⟩ 2).1
      | .extra t => if t.1 = 0 then yq else zq
    let hfibIdx : SDVertex q r → Fin (q + 1) := fun p ↦ match p with
      | .v i | .u i | .x i => (τ i).1 | .extra _ => j₀
    have hf_in (p : SDVertex q r) : f p ∈ S (hfibIdx p) := by
      rcases p with i | i | i | _ <;> dsimp only [f, hfibIdx] <;> split_ifs with hi
      · subst hi; rw [hτ_last]; exact hw₀_Sj₁
      · exact (eTri ⟨i, hi⟩ 0).2
      · subst hi; rw [hτ_last]; exact Finset.mem_of_mem_erase (eRem 0).2
      · exact (eTri ⟨i, hi⟩ 1).2
      · subst hi; rw [hτ_last]; exact Finset.mem_of_mem_erase (eRem 1).2
      · exact (eTri ⟨i, hi⟩ 2).2
      · exact (ePair 0).2
      · exact (ePair 1).2
    have hf_inj : Function.Injective f := by
      intro a b hab
      have hfib_eq : hfibIdx a = hfibIdx b := by
        by_contra hne
        exact Finset.disjoint_left.mp (hdisj (Set.mem_univ _) (Set.mem_univ _) hne)
          (hf_in a) (hab ▸ hf_in b)
      by_cases ha_ex : ∃ t, a = .extra t
      · obtain ⟨ta, rfl⟩ := ha_ex
        rcases b with j | j | j | tb <;> try exact False.elim ((τ j).2 hfib_eq.symm)
        dsimp only [f] at hab
        have hta : ta.1 < 2 := by have := ta.isLt; omega
        have htb : tb.1 < 2 := by have := tb.isLt; omega
        by_cases h1 : ta.1 = 0 <;> by_cases h2 : tb.1 = 0
        · exact congrArg SDVertex.extra (Fin.ext (by omega))
        · simp only [h1, h2, ↓reduceIte] at hab; cases ePair.injective (Subtype.ext hab)
        · simp only [h1, h2, ↓reduceIte] at hab; cases ePair.injective (Subtype.ext hab)
        · exact congrArg SDVertex.extra (Fin.ext (by omega))
      · rcases a with i | i | i | ta <;> try exact False.elim (ha_ex ⟨ta, rfl⟩)
        all_goals rcases b with j | j | j | _ <;> try exact False.elim ((τ i).2 hfib_eq)
        all_goals
          have hij : i = j := τ.injective (Subtype.ext hfib_eq); subst hij
          by_cases hi : i = lastQ
          · dsimp only [f] at hab; simp only [hi, ↓reduceDIte] at hab
            first
              | rfl
              | exact False.elim ((Finset.ne_of_mem_erase (eRem 0).2) hab.symm)
              | exact False.elim ((Finset.ne_of_mem_erase (eRem 1).2) hab.symm)
              | exact False.elim ((Finset.ne_of_mem_erase (eRem 0).2) hab)
              | exact False.elim ((Finset.ne_of_mem_erase (eRem 1).2) hab)
              | cases eRem.injective (Subtype.ext hab)
          · dsimp only [f] at hab; simp only [hi, ↓reduceDIte] at hab
            first | rfl | cases (eTri ⟨i, hi⟩).injective (Subtype.ext hab)
    let eqv : SDVertex q r ≃ V := Equiv.ofBijective f
      ((Fintype.bijective_iff_injective_and_card f).mpr
        ⟨hf_inj, by rw [card_sdVertex, hqr, hcardV]⟩)
    refine ⟨mkSDSpanningForest hq1 hr_lt eqv fun a ↦ ?_⟩
    rcases a with i | i | t
    · exact adj_of_isIndepSet_compl (hind (τ i).1) (hf_in (.v i)) (hf_in (.u i))
        (eqv.injective.ne (sdEnd₁_ne_sdEnd₂ hq1 (.vu i)))
    · exact adj_of_isIndepSet_compl (hind (τ i).1) (hf_in (.v i)) (hf_in (.x i))
        (eqv.injective.ne (sdEnd₁_ne_sdEnd₂ hq1 (.vx i)))
    · change G.Adj (f (sdEnd₁ hq1 (.extra t))) (f (.extra t))
      by_cases ht0 : t.1 = 0
      · simp only [sdEnd₁_extra, ht0, ↓reduceIte]
        have hv : f (.v ⟨q - 1, by omega⟩) = w₀ := by
          change (if hi : (⟨q - 1, _⟩ : Fin q) = lastQ then w₀ else _) = w₀; simp [lastQ]
        have hy : f (.extra t) = yq := by simp [f, ht0]
        rw [hv, hy]; exact hadj_yqw₀
      · simp only [sdEnd₁_extra, ht0, ↓reduceIte]
        have hne : f (.extra ⟨0, Nat.zero_lt_of_lt t.isLt⟩) ≠ f (.extra t) :=
          hf_inj.ne fun h ↦ ht0 (congrArg Fin.val (SDVertex.extra.inj h)).symm
        exact adj_of_isIndepSet_compl (hind j₀)
          (hf_in (.extra ⟨0, Nat.zero_lt_of_lt t.isLt⟩)) (hf_in (.extra t)) hne

end Papers.arxiv_2412_05352
