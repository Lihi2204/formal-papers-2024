module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Berkholz, Moritz Lichter, Harry
   Vinall-Smeeth, "Supercritical Size-Width Tree-Like Resolution Trade-Offs for Graph
   Isomorphism", arXiv:2407.17947, https://arxiv.org/abs/2407.17947. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17947.CompressedCopsRobber
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


/-!
# Cylindrical Grids, Periodic Compressions, and Size Bounds

This module formalizes the base cylindrical grid construction and its periodic compression from
Section 6.1 and Appendix D of Christoph Berkholz, Moritz Lichter, and Harry Vinall-Smeeth,
*Supercritical Size-Width Tree-Like Resolution Trade-Offs for Graph Isomorphism*
(`arXiv:2407.17947`), including unconditional proofs of the cited lemmas from
Grohe–Lichter–Neuen–Schweitzer (FOCS 2023):

- Elementary construction of `k` pairwise coprime integers `p₁, ..., pₖ ∈ [w/2, w]` also coprime
  to `f(k) = 4k` for all sufficiently large `w`.
- The lexicographically ordered cylindrical grid `cylGrid k L` on `GridPos k L`, exact vertex
  degrees (`3` on boundary columns, `4` on interior columns), and explicit column-independent
  neighbor-index tables `GridDir` / `interiorDirIdx` on interior vertices.
- The half-period cylindrical grid compression `gridComp P` (`≡^t` on interior length `J / 2` with
  `f(k) = 4k` singleton columns at each end, matching Appendix D) and `isCompression_gridComp`.
- **Lemma `lem:compression-size`**: exact base-class count, `Θ(w^{t + 1})` compressed CFI order,
  color class size `8`, and no connected twins.

## Main definitions

- `Papers.arxiv_2407_17947.GridPos`, `Papers.arxiv_2407_17947.cylGrid`
- `Papers.arxiv_2407_17947.GridDir`, `Papers.arxiv_2407_17947.interiorDirIdx`
- `Papers.arxiv_2407_17947.GridCompParams`, `Papers.arxiv_2407_17947.gridComp`

## Main results

- `Papers.arxiv_2407_17947.exists_pairwise_coprime_in_half_interval`
- `Papers.arxiv_2407_17947.isCompression_gridComp`
- `Papers.arxiv_2407_17947.card_compCFI_gridComp_bounds`,
  `Papers.arxiv_2407_17947.compCFI_gridComp_colorClassSize` (Lemma `lem:compression-size`)
-/

public section

namespace Papers.arxiv_2407_17947

/-! ### Pairwise coprime integers in `[w/2, w]` -/

section CoprimeBlock

/-- Elementary construction of `k` pairwise coprime integers in `[w/2, w]` (also coprime to
`4 * k` and at least `4 * k`) for all `w ≥ 4 * k ^ 2 * (4 * k)!`. -/
theorem exists_pairwise_coprime_in_half_interval {k w : ℕ} (hk : 3 ≤ k)
    (hw : 4 * k ^ 2 * (4 * k).factorial ≤ w) :
    ∃ p : Fin k → ℕ,
      (∀ i, w ≤ 2 * p i ∧ p i ≤ w) ∧
      (∀ i, 4 * k ≤ p i) ∧
      (∀ i, Nat.Coprime (4 * k) (p i)) ∧
      (∀ i j, i ≠ j → Nat.Coprime (p i) (p j)) := by
  let Q := (4 * k).factorial
  have hQpos : 0 < Q := Nat.factorial_pos (4 * k)
  have hQ_ge : 4 * k ≤ Q := Nat.self_le_factorial (4 * k)
  let D := 2 * k * Q
  have hDpos : 0 < D := by positivity
  let m := (w - 1) / D
  have hm_ge : 2 * k - 1 ≤ m := by
    have h1 : (2 * k - 1) * D ≤ w - 1 := by
      have hmul : 2 * k * D = 4 * k ^ 2 * Q := by ring
      have hle_w : 4 * k ^ 2 * Q ≤ w := hw
      have hD2 : 2 ≤ D := by
        have : 1 ≤ Q := hQpos
        nlinarith
      have hsub : (2 * k - 1) * D + D = 2 * k * D := by
        cases h2k : 2 * k with
        | zero => omega
        | succ n => simp [Nat.add_mul]
      omega
    exact (Nat.le_div_iff_mul_le hDpos).2 h1
  have hm_pos : 1 ≤ m := by omega
  let p : Fin k → ℕ := fun i ↦ (k + i.val + 1) * m * Q + 1
  refine ⟨p, ?_, ?_, ?_, ?_⟩
  · intro i
    have hi : i.val + 1 ≤ k := i.isLt
    have hup : p i ≤ w := by
      have h1 : (k + i.val + 1) * m * Q ≤ 2 * k * m * Q := by
        have : k + i.val + 1 ≤ 2 * k := by omega
        exact Nat.mul_le_mul_right Q (Nat.mul_le_mul_right m this)
      have h2 : 2 * k * m * Q = m * D := by ring
      have h3 : m * D ≤ w - 1 := Nat.div_mul_le_self (w - 1) D
      have hw1 : 1 ≤ w := by
        have hle_w : 4 * k ^ 2 * Q ≤ w := hw
        have hpos : 0 < 4 * k ^ 2 * Q := by positivity
        omega
      dsimp [p]
      omega
    have hlo : w ≤ 2 * p i := by
      have hlt : w - 1 < (m + 1) * D := by
        have := Nat.lt_mul_div_succ (w - 1) hDpos
        rwa [mul_comm] at this
      have hD_eq : (m + 1) * D = 2 * k * m * Q + 2 * k * Q := by ring
      have h2m : 2 * k * Q ≤ 2 * m * Q := by
        have hkm : k ≤ m := by omega
        nlinarith
      have hpi_ge : (k + 1) * m * Q + 1 ≤ p i := by
        dsimp [p]
        have : k + 1 ≤ k + i.val + 1 := by omega
        have := Nat.mul_le_mul_right Q (Nat.mul_le_mul_right m this)
        omega
      have h2pi : 2 * k * m * Q + 2 * m * Q + 2 ≤ 2 * p i := by nlinarith
      omega
    exact ⟨hlo, hup⟩
  · intro i
    dsimp [p]
    have h1 : 1 ≤ (k + i.val + 1) * m := by nlinarith
    have h2 : Q ≤ (k + i.val + 1) * m * Q := Nat.le_mul_of_pos_left Q h1
    omega
  · intro i
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨q, hqprime, hqdvd⟩ := Nat.exists_prime_and_dvd hne
    have hq1 : q ∣ 4 * k := hqdvd.trans (Nat.gcd_dvd_left _ _)
    have hq2 : q ∣ p i := hqdvd.trans (Nat.gcd_dvd_right _ _)
    have hqQ : q ∣ Q := hq1.trans (Nat.dvd_factorial (by omega) le_rfl)
    have hqmul : q ∣ (k + i.val + 1) * m * Q := dvd_mul_of_dvd_right hqQ _
    have hqone : q ∣ 1 := (Nat.dvd_add_right hqmul).1 hq2
    exact hqprime.not_dvd_one hqone
  · intro i j hij
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨q, hqprime, hqdvd⟩ := Nat.exists_prime_and_dvd hne
    have hqi : q ∣ p i := hqdvd.trans (Nat.gcd_dvd_left _ _)
    have hqj : q ∣ p j := hqdvd.trans (Nat.gcd_dvd_right _ _)
    have hq_not_mQ : ¬ (q ∣ m * Q) := fun h ↦ by
      have hqmul : q ∣ (k + i.val + 1) * m * Q := by
        rw [mul_assoc]; exact dvd_mul_of_dvd_right h _
      exact hqprime.not_dvd_one ((Nat.dvd_add_right hqmul).1 hqi)
    have hcase : ∀ a b : Fin k, a.val < b.val → q ∣ p a → q ∣ p b → False := by
      intro a b hab hqa hqb
      have hdiff : p b - p a = (b.val - a.val) * (m * Q) := by
        dsimp [p]
        rw [Nat.add_sub_add_right, mul_assoc, mul_assoc, ← Nat.sub_mul]
        congr 1
        omega
      have hqdiff : q ∣ (b.val - a.val) * (m * Q) := hdiff ▸ Nat.dvd_sub hqb hqa
      rcases hqprime.dvd_mul.1 hqdiff with hqba | hqmQ
      · have hpos : 0 < b.val - a.val := by omega
        have hle : b.val - a.val ≤ 4 * k := by omega
        have hqQ : q ∣ Q := hqba.trans (Nat.dvd_factorial hpos hle)
        exact hq_not_mQ (dvd_mul_of_dvd_right hqQ m)
      · exact hq_not_mQ hqmQ
    rcases lt_or_gt_of_ne (fun h ↦ hij (Fin.ext h)) with hlt | hgt
    · exact hcase i j hlt hqi hqj
    · exact hcase j i hgt hqj hqi

end CoprimeBlock

/-! ### Cylindrical grids and lexicographic neighbor order -/

section CylindricalGridDef

/-- Vertex `(row, col)` of the `k × L` cylindrical grid, endowed with the lexicographic linear
order (row-major, matching Section 6.1 of `arXiv:2407.17947`). -/
@[ext]
structure GridPos (k L : ℕ) where
  /-- Row index in `Fin k` (interpreted cyclically modulo `k`). -/
  row : Fin k
  /-- Column index in `Fin L`. -/
  col : Fin L
  deriving DecidableEq

/-- `GridPos k L` is finite. -/
instance fintypeGridPos (k L : ℕ) : Fintype (GridPos k L) :=
  Fintype.ofEquiv (Fin k × Fin L)
    { toFun := fun p ↦ ⟨p.1, p.2⟩
      invFun := fun u ↦ (u.row, u.col)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- Cardinality of `GridPos k L`. -/
theorem card_gridPos (k L : ℕ) : Fintype.card (GridPos k L) = k * L := by
  have heq : GridPos k L ≃ Fin k × Fin L :=
    { toFun := fun u ↦ (u.row, u.col)
      invFun := fun p ↦ ⟨p.1, p.2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Fintype.card_congr heq, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- Lexicographic linear order on `GridPos k L`: row first, then column. -/
instance linearOrderGridPos (k L : ℕ) : LinearOrder (GridPos k L) :=
  LinearOrder.lift' (fun u : GridPos k L ↦ toLex (u.row, u.col))
    (fun a b h ↦ by
      have h' : (a.row, a.col) = (b.row, b.col) := h
      exact GridPos.ext (congrArg Prod.fst h') (congrArg Prod.snd h'))

/-- Strict lexicographic comparison on `GridPos k L`. -/
theorem gridPos_lt_iff {k L : ℕ} (u v : GridPos k L) :
    u < v ↔ u.row < v.row ∨ (u.row = v.row ∧ u.col < v.col) := by
  change toLex (u.row, u.col) < toLex (v.row, v.col) ↔ _
  exact Prod.Lex.lt_iff

/-- Row index one step cyclically down (`(i + 1) mod k`). -/
def rowDown {k : ℕ} (hk : 0 < k) (i : Fin k) : Fin k :=
  ⟨(i.val + 1) % k, Nat.mod_lt _ hk⟩

/-- Value of `rowDown`. -/
theorem rowDown_val {k : ℕ} (hk : 0 < k) (i : Fin k) :
    (rowDown hk i).val = (i.val + 1) % k := by
  rw [rowDown]

/-- Row index one step cyclically up (`(i + k - 1) mod k`). -/
def rowUp {k : ℕ} (hk : 0 < k) (i : Fin k) : Fin k :=
  ⟨(i.val + k - 1) % k, Nat.mod_lt _ hk⟩

/-- Value of `rowUp`. -/
theorem rowUp_val {k : ℕ} (hk : 0 < k) (i : Fin k) :
    (rowUp hk i).val = (i.val + k - 1) % k := by
  rw [rowUp]

/-- `rowUp` is the left inverse of `rowDown`. -/
theorem rowUp_rowDown {k : ℕ} (hk : 0 < k) (i : Fin k) :
    rowUp hk (rowDown hk i) = i := by
  ext
  simp only [rowUp, rowDown]
  by_cases hi : i.val + 1 < k
  · rw [Nat.mod_eq_of_lt hi]
    have : i.val + 1 + k - 1 = i.val + k := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  · have hik : i.val + 1 = k := by omega
    rw [hik, Nat.mod_self]
    have : 0 + k - 1 = i.val := by omega
    rw [this, Nat.mod_eq_of_lt i.isLt]

/-- `rowDown` is the left inverse of `rowUp`. -/
theorem rowDown_rowUp {k : ℕ} (hk : 0 < k) (i : Fin k) :
    rowDown hk (rowUp hk i) = i := by
  ext
  simp only [rowUp, rowDown]
  by_cases hi : i.val = 0
  · have h1 : 0 + k - 1 = k - 1 := by omega
    rw [hi, h1, Nat.mod_eq_of_lt (by omega : k - 1 < k)]
    have h2 : k - 1 + 1 = k := by omega
    rw [h2, Nat.mod_self]
  · have h1 : i.val + k - 1 = (i.val - 1) + k := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.val - 1 < k)]
    have h2 : i.val - 1 + 1 = i.val := by omega
    rw [h2, Nat.mod_eq_of_lt i.isLt]

/-- For `k ≥ 3`, `rowUp`, `i`, and `rowDown` are pairwise distinct. -/
theorem rowUp_ne_self {k : ℕ} (hk : 3 ≤ k) (i : Fin k) :
    rowUp (by omega) i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  simp only [rowUp] at hv
  by_cases hi : i.val = 0
  · rw [hi] at hv
    have hmod : (0 + k - 1) % k = k - 1 := by
      have h0 : 0 + k - 1 = k - 1 := by omega
      rw [h0]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hmod] at hv; omega
  · have hi_lt := i.isLt
    have hmod : (i.val + k - 1) % k = i.val - 1 := by
      have h1 : i.val + k - 1 = (i.val - 1) + k := by omega
      have hlt : i.val - 1 < k := by omega
      calc (i.val + k - 1) % k = (i.val - 1 + k) % k := by rw [h1]
        _ = (i.val - 1) % k := Nat.add_mod_right _ _
        _ = i.val - 1 := Nat.mod_eq_of_lt hlt
    rw [hmod] at hv; omega

/-- For `k ≥ 3`, `rowDown i ≠ i`. -/
theorem rowDown_ne_self {k : ℕ} (hk : 3 ≤ k) (i : Fin k) :
    rowDown (by omega) i ≠ i := by
  intro h
  have := congrArg (rowUp (by omega)) h
  rw [rowUp_rowDown] at this
  exact rowUp_ne_self hk i this.symm

/-- For `k ≥ 3`, `rowUp i ≠ rowDown i`. -/
theorem rowUp_ne_rowDown {k : ℕ} (hk : 3 ≤ k) (i : Fin k) :
    rowUp (by omega) i ≠ rowDown (by omega) i := by
  intro h
  have hv := congrArg Fin.val h
  simp only [rowUp, rowDown] at hv
  by_cases h0 : i.val = 0
  · rw [h0] at hv
    rw [Nat.mod_eq_of_lt (by omega : 0 + k - 1 < k), Nat.mod_eq_of_lt (by omega : 0 + 1 < k)] at hv
    omega
  · by_cases hk1 : i.val + 1 = k
    · have h1 : (i.val + k - 1) % k = i.val - 1 := by
        have : i.val + k - 1 = (i.val - 1) + k := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1, hk1, Nat.mod_self] at hv
      omega
    · have h1 : (i.val + k - 1) % k = i.val - 1 := by
        have : i.val + k - 1 = (i.val - 1) + k := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1, Nat.mod_eq_of_lt (by omega : i.val + 1 < k)] at hv
      omega

/-- The `k × L` cylindrical grid graph `cylGrid k L` (for `k ≥ 3`): rows are connected in a
vertical `k`-cycle and columns form horizontal paths of length `L`. -/
def cylGrid (k L : ℕ) : SimpleGraph (GridPos k L) where
  Adj u v :=
    (u.row = v.row ∧ (u.col.val + 1 = v.col.val ∨ v.col.val + 1 = u.col.val)) ∨
    (u.col = v.col ∧ u.row ≠ v.row ∧
      ((u.row.val + 1) % k = v.row.val ∨ (v.row.val + 1) % k = u.row.val))
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨hr, hc⟩ | ⟨hc, hne, hr⟩
    · exact Or.inl ⟨hr.symm, hc.symm⟩
    · exact Or.inr ⟨hc.symm, hne.symm, hr.symm⟩⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨_, hc⟩ | ⟨_, hne, _⟩
    · omega
    · exact hne rfl⟩

/-- Characterization of adjacency in `cylGrid k L`. -/
theorem cylGrid_adj_iff {k L : ℕ} (u v : GridPos k L) :
    (cylGrid k L).Adj u v ↔
      (u.row = v.row ∧ (u.col.val + 1 = v.col.val ∨ v.col.val + 1 = u.col.val)) ∨
      (u.col = v.col ∧ u.row ≠ v.row ∧
        ((u.row.val + 1) % k = v.row.val ∨ (v.row.val + 1) % k = u.row.val)) :=
  Iff.rfl

/-- Adjacency in `cylGrid k L` is decidable. -/
instance decidableRelCylGrid (k L : ℕ) : DecidableRel (cylGrid k L).Adj :=
  fun u v ↦ decidable_of_iff _ (cylGrid_adj_iff u v).symm

/-- Vertical adjacency characterization in terms of `rowDown` and `rowUp`. -/
theorem cylGrid_vert_adj_iff {k L : ℕ} (hk : 3 ≤ k) (u v : GridPos k L) (hc : u.col = v.col) :
    (cylGrid k L).Adj u v ↔ v.row = rowDown (by omega) u.row ∨ v.row = rowUp (by omega) u.row := by
  rw [cylGrid_adj_iff]
  constructor
  · rintro (⟨_, h⟩ | ⟨_, _, h1 | h2⟩)
    · rw [hc] at h; omega
    · left; exact Fin.ext h1.symm
    · right
      have hdown : rowDown (by omega) v.row = u.row := Fin.ext h2
      have := congrArg (rowUp (by omega)) hdown
      rw [rowUp_rowDown] at this
      exact this
  · rintro (h | h)
    · right
      refine ⟨hc, ?_, Or.inl ?_⟩
      · rw [h]; exact (rowDown_ne_self hk u.row).symm
      · exact (congrArg Fin.val h).symm
    · right
      refine ⟨hc, ?_, Or.inr ?_⟩
      · rw [h]; exact (rowUp_ne_self hk u.row).symm
      · have hdown := congrArg (rowDown (by omega)) h
        rw [rowDown_rowUp] at hdown
        exact congrArg Fin.val hdown

/-- The four cardinal directions on the cylindrical grid. -/
inductive GridDir : Type
  /-- Left horizontal neighbor `(i, j - 1)`. -/
  | left
  /-- Right horizontal neighbor `(i, j + 1)`. -/
  | right
  /-- Cyclic upward vertical neighbor `((i - 1) mod k, j)`. -/
  | up
  /-- Cyclic downward vertical neighbor `((i + 1) mod k, j)`. -/
  | down
  deriving DecidableEq

/-- Exact lexicographic neighbor index of direction `d` at an interior vertex `(i, j)`
(`0 < j < L - 1`) of `cylGrid k L` for `k ≥ 3`. Depends ONLY on `k`, `i`, and `d`, NOT on `j`. -/
def interiorDirIdx (k : ℕ) (i : Fin k) (d : GridDir) : ℕ :=
  if i.val = 0 then
    match d with | .left => 0 | .right => 1 | .down => 2 | .up => 3
  else if i.val + 1 = k then
    match d with | .down => 0 | .up => 1 | .left => 2 | .right => 3
  else
    match d with | .up => 0 | .left => 1 | .right => 2 | .down => 3

/-- At any interior vertex `u` (`0 < u.col.val < L - 1`), the four distinct neighbors are
`left, right, up, down`. -/
theorem cylGrid_neighborFinset_interior {k L : ℕ} (hk : 3 ≤ k) (u : GridPos k L)
    (hlo : 0 < u.col.val) (hhi : u.col.val + 1 < L) :
    (cylGrid k L).neighborFinset u =
      {⟨u.row, ⟨u.col.val - 1, by omega⟩⟩,
       ⟨u.row, ⟨u.col.val + 1, hhi⟩⟩,
       ⟨rowUp (by omega) u.row, u.col⟩,
       ⟨rowDown (by omega) u.row, u.col⟩} := by
  ext v
  simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hadj
    rcases (cylGrid_adj_iff u v).1 hadj with ⟨hr, hc | hc⟩ | ⟨hc, _, _⟩
    · right; left; exact GridPos.ext hr.symm (Fin.ext hc.symm)
    · left; exact GridPos.ext hr.symm (Fin.ext (by dsimp; omega))
    · have hv := (cylGrid_vert_adj_iff hk u v hc).1 hadj
      rcases hv with hd | hu
      · right; right; right; exact GridPos.ext hd hc.symm
      · right; right; left; exact GridPos.ext hu hc.symm
  · rintro (rfl | rfl | rfl | rfl)
    · exact (cylGrid_adj_iff _ _).2 (Or.inl ⟨rfl, Or.inr (by dsimp; omega)⟩)
    · exact (cylGrid_adj_iff _ _).2 (Or.inl ⟨rfl, Or.inl rfl⟩)
    · exact (cylGrid_vert_adj_iff hk u ⟨rowUp (by omega) u.row, u.col⟩ rfl).2 (Or.inr rfl)
    · exact (cylGrid_vert_adj_iff hk u ⟨rowDown (by omega) u.row, u.col⟩ rfl).2 (Or.inl rfl)

/-- Every interior vertex (`0 < col < L - 1`) of `cylGrid k L` (`k ≥ 3`) has degree `4`. -/
theorem cylGrid_degree_interior {k L : ℕ} (hk : 3 ≤ k) (u : GridPos k L)
    (hlo : 0 < u.col.val) (hhi : u.col.val + 1 < L) :
    (cylGrid k L).degree u = 4 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, cylGrid_neighborFinset_interior hk u hlo hhi]
  have h12 : (⟨u.row, ⟨u.col.val - 1, by omega⟩⟩ : GridPos k L) ≠ ⟨u.row, ⟨u.col.val + 1, hhi⟩⟩ :=
    fun h ↦ by have := congrArg (fun x : GridPos k L ↦ x.col.val) h; dsimp at this; omega
  have h13 : (⟨u.row, ⟨u.col.val - 1, by omega⟩⟩ : GridPos k L) ≠
      ⟨rowUp (by omega) u.row, u.col⟩ :=
    fun h ↦ rowUp_ne_self hk u.row (congrArg GridPos.row h).symm
  have h14 : (⟨u.row, ⟨u.col.val - 1, by omega⟩⟩ : GridPos k L) ≠
      ⟨rowDown (by omega) u.row, u.col⟩ :=
    fun h ↦ rowDown_ne_self hk u.row (congrArg GridPos.row h).symm
  have h23 : (⟨u.row, ⟨u.col.val + 1, hhi⟩⟩ : GridPos k L) ≠ ⟨rowUp (by omega) u.row, u.col⟩ :=
    fun h ↦ rowUp_ne_self hk u.row (congrArg GridPos.row h).symm
  have h24 : (⟨u.row, ⟨u.col.val + 1, hhi⟩⟩ : GridPos k L) ≠ ⟨rowDown (by omega) u.row, u.col⟩ :=
    fun h ↦ rowDown_ne_self hk u.row (congrArg GridPos.row h).symm
  have h34 : (⟨rowUp (by omega) u.row, u.col⟩ : GridPos k L) ≠
      ⟨rowDown (by omega) u.row, u.col⟩ :=
    fun h ↦ rowUp_ne_rowDown hk u.row (congrArg GridPos.row h)
  simp [h12, h13, h14, h23, h24, h34]

/-- Neighbor finset at column `0` (`L ≥ 2, k ≥ 3`). -/
theorem cylGrid_neighborFinset_col0 {k L : ℕ} (hk : 3 ≤ k) (hL : 2 ≤ L) (u : GridPos k L)
    (h0 : u.col.val = 0) :
    (cylGrid k L).neighborFinset u =
      {⟨u.row, ⟨1, by omega⟩⟩,
       ⟨rowUp (by omega) u.row, u.col⟩,
       ⟨rowDown (by omega) u.row, u.col⟩} := by
  ext v
  simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hadj
    rcases (cylGrid_adj_iff u v).1 hadj with ⟨hr, hc | hc⟩ | ⟨hc, _, _⟩
    · left; exact GridPos.ext hr.symm (Fin.ext (by dsimp; omega))
    · omega
    · rcases (cylGrid_vert_adj_iff hk u v hc).1 hadj with hd | hu
      · right; right; exact GridPos.ext hd hc.symm
      · right; left; exact GridPos.ext hu hc.symm
  · rintro (rfl | rfl | rfl)
    · exact (cylGrid_adj_iff _ _).2 (Or.inl ⟨rfl, Or.inl (by dsimp; omega)⟩)
    · exact (cylGrid_vert_adj_iff hk u ⟨rowUp (by omega) u.row, u.col⟩ rfl).2 (Or.inr rfl)
    · exact (cylGrid_vert_adj_iff hk u ⟨rowDown (by omega) u.row, u.col⟩ rfl).2 (Or.inl rfl)

/-- Every vertex at column `0` has degree `3` (for `k ≥ 3, L ≥ 2`). -/
theorem cylGrid_degree_col0 {k L : ℕ} (hk : 3 ≤ k) (hL : 2 ≤ L) (u : GridPos k L)
    (h0 : u.col.val = 0) : (cylGrid k L).degree u = 3 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, cylGrid_neighborFinset_col0 hk hL u h0]
  have h12 : (⟨u.row, ⟨1, by omega⟩⟩ : GridPos k L) ≠ ⟨rowUp (by omega) u.row, u.col⟩ :=
    fun h ↦ rowUp_ne_self hk u.row (congrArg GridPos.row h).symm
  have h13 : (⟨u.row, ⟨1, by omega⟩⟩ : GridPos k L) ≠ ⟨rowDown (by omega) u.row, u.col⟩ :=
    fun h ↦ rowDown_ne_self hk u.row (congrArg GridPos.row h).symm
  have h23 : (⟨rowUp (by omega) u.row, u.col⟩ : GridPos k L) ≠
      ⟨rowDown (by omega) u.row, u.col⟩ :=
    fun h ↦ rowUp_ne_rowDown hk u.row (congrArg GridPos.row h)
  simp [h12, h13, h23]

/-- Neighbor finset at the last column `L - 1` (`L ≥ 2, k ≥ 3`). -/
theorem cylGrid_neighborFinset_colLast {k L : ℕ} (hk : 3 ≤ k) (hL : 2 ≤ L) (u : GridPos k L)
    (hlast : u.col.val + 1 = L) :
    (cylGrid k L).neighborFinset u =
      {⟨u.row, ⟨L - 2, by omega⟩⟩,
       ⟨rowUp (by omega) u.row, u.col⟩,
       ⟨rowDown (by omega) u.row, u.col⟩} := by
  ext v
  simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hadj
    rcases (cylGrid_adj_iff u v).1 hadj with ⟨hr, hc | hc⟩ | ⟨hc, _, _⟩
    · omega
    · left; exact GridPos.ext hr.symm (Fin.ext (by dsimp; omega))
    · rcases (cylGrid_vert_adj_iff hk u v hc).1 hadj with hd | hu
      · right; right; exact GridPos.ext hd hc.symm
      · right; left; exact GridPos.ext hu hc.symm
  · rintro (rfl | rfl | rfl)
    · exact (cylGrid_adj_iff _ _).2 (Or.inl ⟨rfl, Or.inr (by dsimp; omega)⟩)
    · exact (cylGrid_vert_adj_iff hk u ⟨rowUp (by omega) u.row, u.col⟩ rfl).2 (Or.inr rfl)
    · exact (cylGrid_vert_adj_iff hk u ⟨rowDown (by omega) u.row, u.col⟩ rfl).2 (Or.inl rfl)

/-- Every vertex at the last column `L - 1` has degree `3` (for `k ≥ 3, L ≥ 2`). -/
theorem cylGrid_degree_colLast {k L : ℕ} (hk : 3 ≤ k) (hL : 2 ≤ L) (u : GridPos k L)
    (hlast : u.col.val + 1 = L) : (cylGrid k L).degree u = 3 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, cylGrid_neighborFinset_colLast hk hL u hlast]
  have h12 : (⟨u.row, ⟨L - 2, by omega⟩⟩ : GridPos k L) ≠ ⟨rowUp (by omega) u.row, u.col⟩ :=
    fun h ↦ rowUp_ne_self hk u.row (congrArg GridPos.row h).symm
  have h13 : (⟨u.row, ⟨L - 2, by omega⟩⟩ : GridPos k L) ≠ ⟨rowDown (by omega) u.row, u.col⟩ :=
    fun h ↦ rowDown_ne_self hk u.row (congrArg GridPos.row h).symm
  have h23 : (⟨rowUp (by omega) u.row, u.col⟩ : GridPos k L) ≠
      ⟨rowDown (by omega) u.row, u.col⟩ :=
    fun h ↦ rowUp_ne_rowDown hk u.row (congrArg GridPos.row h)
  simp [h12, h13, h23]

/-- Every vertex of `cylGrid k L` (`k ≥ 3, L ≥ 2`) has degree in `[3, 4]`. -/
theorem cylGrid_degree_bounds {k L : ℕ} (hk : 3 ≤ k) (hL : 2 ≤ L) (u : GridPos k L) :
    3 ≤ (cylGrid k L).degree u ∧ (cylGrid k L).degree u ≤ 4 := by
  by_cases h0 : u.col.val = 0
  · rw [cylGrid_degree_col0 hk hL u h0]; omega
  · by_cases hlast : u.col.val + 1 = L
    · rw [cylGrid_degree_colLast hk hL u hlast]; omega
    · rw [cylGrid_degree_interior hk u (by omega) (by omega)]; omega

/-- Four strictly ordered neighbors of a degree-`4` vertex have `neighborIdx` equal to
`0, 1, 2, 3`. -/
private theorem neighborIdx_of_four {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u a b c d : V}
    (hdeg : G.degree u = 4) (ha : G.Adj u a) (hb : G.Adj u b) (hc : G.Adj u c) (hd : G.Adj u d)
    (hab : a < b) (hbc : b < c) (hcd : c < d) :
    neighborIdx G u a = 0 ∧ neighborIdx G u b = 1 ∧
    neighborIdx G u c = 2 ∧ neighborIdx G u d = 3 := by
  have h01 := neighborIdx_lt_of_lt G ha hab
  have h12 := neighborIdx_lt_of_lt G hb hbc
  have h23 := neighborIdx_lt_of_lt G hc hcd
  have h34 := hdeg ▸ neighborIdx_lt_degree G hd
  omega

/-- Exact `neighborIdx` table at every interior vertex (`0 < u.col.val < L - 1`) of
`cylGrid k L`. -/
theorem neighborIdx_cylGrid_interior {k L : ℕ} (hk : 3 ≤ k) (u : GridPos k L)
    (hlo : 0 < u.col.val) (hhi : u.col.val + 1 < L) :
    neighborIdx (cylGrid k L) u ⟨u.row, ⟨u.col.val - 1, by omega⟩⟩ =
      interiorDirIdx k u.row .left ∧
    neighborIdx (cylGrid k L) u ⟨u.row, ⟨u.col.val + 1, hhi⟩⟩ =
      interiorDirIdx k u.row .right ∧
    neighborIdx (cylGrid k L) u ⟨rowUp (by omega) u.row, u.col⟩ =
      interiorDirIdx k u.row .up ∧
    neighborIdx (cylGrid k L) u ⟨rowDown (by omega) u.row, u.col⟩ =
      interiorDirIdx k u.row .down := by
  let vL : GridPos k L := ⟨u.row, ⟨u.col.val - 1, by omega⟩⟩
  let vR : GridPos k L := ⟨u.row, ⟨u.col.val + 1, hhi⟩⟩
  let vU : GridPos k L := ⟨rowUp (by omega) u.row, u.col⟩
  let vD : GridPos k L := ⟨rowDown (by omega) u.row, u.col⟩
  have hdeg : (cylGrid k L).degree u = 4 := cylGrid_degree_interior hk u hlo hhi
  have haL : (cylGrid k L).Adj u vL :=
    (cylGrid_adj_iff u vL).2 (Or.inl ⟨rfl, Or.inr (by dsimp [vL]; omega)⟩)
  have haR : (cylGrid k L).Adj u vR :=
    (cylGrid_adj_iff u vR).2 (Or.inl ⟨rfl, Or.inl rfl⟩)
  have haU : (cylGrid k L).Adj u vU :=
    (cylGrid_vert_adj_iff hk u vU rfl).2 (Or.inr rfl)
  have haD : (cylGrid k L).Adj u vD :=
    (cylGrid_vert_adj_iff hk u vD rfl).2 (Or.inl rfl)
  have hLR : vL < vR :=
    (gridPos_lt_iff vL vR).2 (Or.inr ⟨rfl, by change u.col.val - 1 < u.col.val + 1; omega⟩)
  unfold interiorDirIdx
  by_cases h0 : u.row.val = 0
  · simp only [h0, ↓reduceIte]
    have hRD : vR < vD := (gridPos_lt_iff vR vD).2 (Or.inl (by
      change u.row.val < (u.row.val + 1) % k
      rw [h0, Nat.mod_eq_of_lt (by omega)]; omega))
    have hDU : vD < vU := (gridPos_lt_iff vD vU).2 (Or.inl (by
      change (u.row.val + 1) % k < (u.row.val + k - 1) % k
      rw [h0, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega))
    obtain ⟨c0, c1, c2, c3⟩ := neighborIdx_of_four (cylGrid k L) hdeg haL haR haD haU hLR hRD hDU
    exact ⟨c0, c1, c3, c2⟩
  · simp only [h0, ↓reduceIte]
    by_cases hlast : u.row.val + 1 = k
    · simp only [hlast, ↓reduceIte]
      have hDU : vD < vU := (gridPos_lt_iff vD vU).2 (Or.inl (by
        change (u.row.val + 1) % k < (u.row.val + k - 1) % k
        rw [hlast, Nat.mod_self]
        have : u.row.val + k - 1 = (u.row.val - 1) + k := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega))
      have hUL : vU < vL := (gridPos_lt_iff vU vL).2 (Or.inl (by
        change (u.row.val + k - 1) % k < u.row.val
        have : u.row.val + k - 1 = (u.row.val - 1) + k := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega))
      obtain ⟨c0, c1, c2, c3⟩ := neighborIdx_of_four (cylGrid k L) hdeg haD haU haL haR hDU hUL hLR
      exact ⟨c2, c3, c1, c0⟩
    · simp only [hlast, ↓reduceIte]
      have hUL : vU < vL := (gridPos_lt_iff vU vL).2 (Or.inl (by
        change (u.row.val + k - 1) % k < u.row.val
        have : u.row.val + k - 1 = (u.row.val - 1) + k := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega))
      have hRD : vR < vD := (gridPos_lt_iff vR vD).2 (Or.inl (by
        change u.row.val < (u.row.val + 1) % k
        rw [Nat.mod_eq_of_lt (by omega)]
        omega))
      obtain ⟨c0, c1, c2, c3⟩ := neighborIdx_of_four (cylGrid k L) hdeg haU haL haR haD hUL hLR hRD
      exact ⟨c1, c2, c0, c3⟩

/-- `interiorDirIdx k i` is injective on `GridDir`. -/
theorem interiorDirIdx_injective {k : ℕ} (i : Fin k) :
    Function.Injective (interiorDirIdx k i) := by
  intro d₁ d₂ h
  unfold interiorDirIdx at h
  split_ifs at h <;> cases d₁ <;> cases d₂ <;> simp_all

/-- Every index `< 4` is achieved by some `GridDir` under `interiorDirIdx k i`. -/
theorem exists_gridDir_interiorDirIdx_eq {k : ℕ} (i : Fin k) {idx : ℕ} (hidx : idx < 4) :
    ∃ d : GridDir, interiorDirIdx k i d = idx := by
  unfold interiorDirIdx
  split_ifs
  · match idx, hidx with
    | 0, _ => exact ⟨.left, rfl⟩
    | 1, _ => exact ⟨.right, rfl⟩
    | 2, _ => exact ⟨.down, rfl⟩
    | 3, _ => exact ⟨.up, rfl⟩
  · match idx, hidx with
    | 0, _ => exact ⟨.down, rfl⟩
    | 1, _ => exact ⟨.up, rfl⟩
    | 2, _ => exact ⟨.left, rfl⟩
    | 3, _ => exact ⟨.right, rfl⟩
  · match idx, hidx with
    | 0, _ => exact ⟨.up, rfl⟩
    | 1, _ => exact ⟨.left, rfl⟩
    | 2, _ => exact ⟨.right, rfl⟩
    | 3, _ => exact ⟨.down, rfl⟩

end CylindricalGridDef

/-! ### Periodic compression `gridComp` and Lemma `lem:compression-size` -/

section GridCompression

/-- Parameters for the compressed cylindrical grid construction (`arXiv:2407.17947`, Section 6.1
and Appendix D). -/
structure GridCompParams (k t : ℕ) where
  /-- Height `k ≥ 3`. -/
  hk : 3 ≤ k
  /-- Compression width parameter `1 ≤ t ≤ k - 1`. -/
  ht1 : 1 ≤ t
  /-- Upper bound `t ≤ k - 1`. -/
  htk : t ≤ k - 1
  /-- Pairwise coprime integers `p_0, ..., p_{k-1}` (also coprime to `4k` and `≥ 4k`). -/
  p : Fin k → ℕ
  /-- Each `p_i ≥ 4k`. -/
  hp_ge : ∀ i, 4 * k ≤ p i
  /-- Each `p_i` is coprime to `f(k) = 4k`. -/
  hp_cop_f : ∀ i, Nat.Coprime (4 * k) (p i)
  /-- `p_0, ..., p_{k-1}` are pairwise coprime. -/
  hp_cop : ∀ i j, i ≠ j → Nat.Coprime (p i) (p j)

namespace GridCompParams

variable {k t : ℕ} (P : GridCompParams k t)

/-- End length `f(k) = 4k`. -/
def fLen : ℕ := 0 * P.p ⟨0, by have := P.hk; omega⟩ + 4 * k

/-- Unfolding `fLen` to `4 * k`. -/
@[simp] theorem fLen_eq : P.fLen = 4 * k := by simp [fLen]

/-- Period of row `i`: `P_i = 4k * ∏_{s=0}^{t} p_{(i + s) mod k}`. -/
def rowPeriod (i : Fin k) : ℕ :=
  4 * k * ∏ s : Fin (t + 1), P.p ⟨(i.val + s.val) % k, Nat.mod_lt _ (by have := P.hk; omega)⟩

/-- Formula for `rowPeriod`. -/
theorem rowPeriod_eq (i : Fin k) :
    P.rowPeriod i =
      4 * k * ∏ s : Fin (t + 1),
        P.p ⟨(i.val + s.val) % k, Nat.mod_lt _ (by have := P.hk; omega)⟩ := by
  rw [rowPeriod]

/-- Full torus period `J = 4k * ∏_{s=0}^{k-1} p_s`. -/
def fullPeriod : ℕ :=
  4 * k * ∏ s : Fin k, P.p s

/-- Formula for `fullPeriod`. -/
theorem fullPeriod_eq : P.fullPeriod = 4 * k * ∏ s : Fin k, P.p s := by
  rw [fullPeriod]

/-- Interior length `L_int = J / 2` (exact half-period, matching Appendix D). -/
def intLen : ℕ := P.fullPeriod / 2

/-- Formula for `intLen`. -/
theorem intLen_eq : P.intLen = P.fullPeriod / 2 := by
  rw [intLen]

/-- Total length of the cylindrical grid: `L = 2 f(k) + L_int = 8k + J / 2`. -/
def totalLen : ℕ := 2 * P.fLen + P.intLen

/-- Formula for `totalLen`. -/
theorem totalLen_eq : P.totalLen = 2 * P.fLen + P.intLen := by
  rw [totalLen]

/-- `rowPeriod i ≥ 4k ≥ 12`. -/
theorem fLen_le_rowPeriod (i : Fin k) : P.fLen ≤ P.rowPeriod i := by
  have hprod : 1 ≤ ∏ s : Fin (t + 1),
      P.p ⟨(i.val + s.val) % k, Nat.mod_lt _ (by have := P.hk; omega)⟩ :=
    Finset.one_le_prod fun s _ ↦ by
      have := P.hp_ge ⟨(i.val + s.val) % k, Nat.mod_lt _ (by have := P.hk; omega)⟩
      have := P.hk; omega
  calc P.fLen = 4 * k * 1 := by simp [fLen]
    _ ≤ 4 * k * ∏ s : Fin (t + 1),
        P.p ⟨(i.val + s.val) % k, Nat.mod_lt _ (by have := P.hk; omega)⟩ :=
      Nat.mul_le_mul_left (4 * k) hprod

/-- `rowPeriod i` is positive (`≥ 12`). -/
theorem twelve_le_rowPeriod (i : Fin k) : 12 ≤ P.rowPeriod i := by
  have h1 := P.fLen_le_rowPeriod i
  have h2 := P.hk
  rw [P.fLen_eq] at h1
  omega

/-- `2 * intLen = fullPeriod` (since `4k` is even). -/
theorem two_mul_intLen : 2 * P.intLen = P.fullPeriod := by
  unfold intLen fullPeriod
  have h2 : 2 ∣ 4 * k * ∏ s : Fin k, P.p s := by
    refine ⟨2 * k * ∏ s : Fin k, P.p s, ?_⟩
    ring
  exact Nat.mul_div_cancel' h2

/-- `rowPeriod i` divides `fullPeriod`. -/
theorem rowPeriod_dvd_fullPeriod (i : Fin k) : P.rowPeriod i ∣ P.fullPeriod := by
  unfold rowPeriod fullPeriod
  apply Nat.mul_dvd_mul_left
  let shift : Fin (t + 1) → Fin k := fun s ↦
    ⟨(i.val + s.val) % k, Nat.mod_lt _ (by have := P.hk; omega)⟩
  have hinj : Function.Injective shift := by
    intro a b hab
    have hv := congrArg Fin.val hab
    simp only [shift] at hv
    have hi_lt := i.isLt
    have ha : a.val < k := by have := P.htk; omega
    have hb : b.val < k := by have := P.htk; omega
    have h1 : (i.val + a.val) % k = (i.val + b.val) % k := hv
    have hsub : ∀ x y : ℕ, x < k → y < k → (i.val + x) % k = (i.val + y) % k → x = y := by
      intro x y hx hy hmod
      by_cases hix : i.val + x < k <;> by_cases hiy : i.val + y < k
      · rw [Nat.mod_eq_of_lt hix, Nat.mod_eq_of_lt hiy] at hmod; omega
      · have hlt : i.val + y - k < k := by omega
        have heq : i.val + y = (i.val + y - k) + k := by omega
        have hmy : (i.val + y) % k = i.val + y - k := by
          calc (i.val + y) % k = ((i.val + y - k) + k) % k := congrArg (· % k) heq
            _ = (i.val + y - k) % k := Nat.add_mod_right _ _
            _ = i.val + y - k := Nat.mod_eq_of_lt hlt
        rw [Nat.mod_eq_of_lt hix, hmy] at hmod; omega
      · have hlt : i.val + x - k < k := by omega
        have heq : i.val + x = (i.val + x - k) + k := by omega
        have hmx : (i.val + x) % k = i.val + x - k := by
          calc (i.val + x) % k = ((i.val + x - k) + k) % k := congrArg (· % k) heq
            _ = (i.val + x - k) % k := Nat.add_mod_right _ _
            _ = i.val + x - k := Nat.mod_eq_of_lt hlt
        rw [hmx, Nat.mod_eq_of_lt hiy] at hmod; omega
      · have hltx : i.val + x - k < k := by omega
        have heqx : i.val + x = (i.val + x - k) + k := by omega
        have hx' : (i.val + x) % k = i.val + x - k := by
          calc (i.val + x) % k = ((i.val + x - k) + k) % k := congrArg (· % k) heqx
            _ = (i.val + x - k) % k := Nat.add_mod_right _ _
            _ = i.val + x - k := Nat.mod_eq_of_lt hltx
        have hlty : i.val + y - k < k := by omega
        have heqy : i.val + y = (i.val + y - k) + k := by omega
        have hy' : (i.val + y) % k = i.val + y - k := by
          calc (i.val + y) % k = ((i.val + y - k) + k) % k := congrArg (· % k) heqy
            _ = (i.val + y - k) % k := Nat.add_mod_right _ _
            _ = i.val + y - k := Nat.mod_eq_of_lt hlty
        rw [hx', hy'] at hmod; omega
    exact Fin.ext (hsub a.val b.val ha hb h1)
  have hprod_eq : (∏ s : Fin (t + 1), P.p (shift s)) =
      ∏ r ∈ Finset.univ.image shift, P.p r := by
    rw [Finset.prod_image (fun a _ b _ h ↦ hinj h)]
  rw [hprod_eq]
  exact Finset.prod_dvd_prod_of_subset _ _ P.p (Finset.subset_univ _)

/-- `intLen ≥ 2 * k * (4k) ^ k ≥ 24`. -/
theorem intLen_ge : 2 * k * (4 * k) ^ k ≤ P.intLen := by
  have h2 := P.two_mul_intLen
  have hprod : (4 * k) ^ k ≤ ∏ s : Fin k, P.p s := by
    calc (4 * k) ^ k = ∏ _s : Fin k, (4 * k) := by simp
      _ ≤ ∏ s : Fin k, P.p s := Finset.prod_le_prod fun s _ ↦ P.hp_ge s
  have hfull : 4 * k * (4 * k) ^ k ≤ P.fullPeriod := Nat.mul_le_mul_left (4 * k) hprod
  have h4 : 4 * k * (4 * k) ^ k = 2 * (2 * k * (4 * k) ^ k) := by ring
  omega

/-- `2 ≤ totalLen`. -/
theorem two_le_totalLen : 2 ≤ P.totalLen := by
  have := P.hk
  rw [totalLen, P.fLen_eq]
  omega

/-- Column `j` is in the left end (`0 ≤ j < fLen`). -/
def isLeftEnd (j : Fin P.totalLen) : Prop := j.val < P.fLen

/-- Characterization of `isLeftEnd`. -/
theorem isLeftEnd_iff (j : Fin P.totalLen) : P.isLeftEnd j ↔ j.val < P.fLen :=
  Iff.rfl

/-- Column `j` is in the compressed interior (`fLen ≤ j < fLen + intLen`). -/
def isInterior (j : Fin P.totalLen) : Prop := P.fLen ≤ j.val ∧ j.val < P.fLen + P.intLen

/-- Column `j` is in the right end (`fLen + intLen ≤ j < totalLen`). -/
def isRightEnd (j : Fin P.totalLen) : Prop := P.fLen + P.intLen ≤ j.val

/-- Characterization of `isRightEnd`. -/
theorem isRightEnd_iff (j : Fin P.totalLen) : P.isRightEnd j ↔ P.fLen + P.intLen ≤ j.val :=
  Iff.rfl

/-- Characterization of `isInterior`. -/
theorem isInterior_iff (j : Fin P.totalLen) :
    P.isInterior j ↔ P.fLen ≤ j.val ∧ j.val < P.fLen + P.intLen :=
  Iff.rfl

instance decidableIsInterior (j : Fin P.totalLen) : Decidable (P.isInterior j) :=
  decidable_of_iff _ (P.isInterior_iff j).symm

/-- Every interior column satisfies `0 < j.val` and `j.val + 1 < totalLen`. -/
theorem interior_col_bounds {j : Fin P.totalLen} (hj : P.isInterior j) :
    0 < j.val ∧ j.val + 1 < P.totalLen := by
  have hk := P.hk
  have htot : P.totalLen = 2 * (4 * k) + P.intLen := by rw [totalLen, P.fLen_eq]
  rw [P.isInterior_iff, P.fLen_eq] at hj
  omega

/-- The periodic compression relation `≡^t` on `cylGrid k P.totalLen`:
vertices in the left and right ends form singleton classes; interior vertices in the same row `i`
are equivalent iff their column indices are congruent modulo `P.rowPeriod i`. -/
def gridComp (u v : GridPos k P.totalLen) : Prop :=
  u = v ∨
  (u.row = v.row ∧ P.isInterior u.col ∧ P.isInterior v.col ∧
    u.col.val % P.rowPeriod u.row = v.col.val % P.rowPeriod u.row)

/-- Characterization of `gridComp`. -/
theorem gridComp_iff (u v : GridPos k P.totalLen) :
    P.gridComp u v ↔
      u = v ∨
      (u.row = v.row ∧ P.isInterior u.col ∧ P.isInterior v.col ∧
        u.col.val % P.rowPeriod u.row = v.col.val % P.rowPeriod u.row) :=
  Iff.rfl

/-- `gridComp P` is decidable. -/
instance decidableRelGridComp : DecidableRel P.gridComp :=
  fun u v ↦ decidable_of_iff _ (P.gridComp_iff u v).symm

/-- Symmetry of `gridComp`. -/
theorem gridComp_symm {u v : GridPos k P.totalLen} (h : P.gridComp u v) : P.gridComp v u := by
  rcases h with rfl | ⟨hr, hu, hv, hmod⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨hr.symm, hv, hu, by rw [← hr]; exact hmod.symm⟩

/-- `gridComp P` is a valid graph compression of `cylGrid k P.totalLen` (`arXiv:2407.17947`,
Section 6.1 & Appendix D). -/
theorem isCompression_gridComp : IsCompression (cylGrid k P.totalLen) P.gridComp where
  equiv :=
    ⟨fun _ ↦ Or.inl rfl,
     fun h ↦ by
       rcases h with rfl | ⟨hr, hu, hv, hmod⟩
       · exact Or.inl rfl
       · exact Or.inr ⟨hr.symm, hv, hu, by rw [← hr]; exact hmod.symm⟩,
     fun h₁ h₂ ↦ by
       rcases h₁ with rfl | ⟨hr₁, hu, hv, hm₁⟩
       · exact h₂
       · rcases h₂ with rfl | ⟨hr₂, _, hw, hm₂⟩
         · exact Or.inr ⟨hr₁, hu, hv, hm₁⟩
         · exact Or.inr ⟨hr₁.trans hr₂, hu, hw, by rw [hr₁] at hm₁; rw [hr₁]; exact hm₁.trans hm₂⟩⟩
  nonadj := by
    intro u v huv hadj
    rcases huv with rfl | ⟨hr, _, _, hmod⟩
    · exact (cylGrid k P.totalLen).loopless.irrefl u hadj
    · rcases (cylGrid_adj_iff u v).1 hadj with ⟨_, hc | hc⟩ | ⟨_, hne, _⟩
      · have hP := P.twelve_le_rowPeriod u.row
        have h1 : (u.col.val + 1) % P.rowPeriod u.row = u.col.val % P.rowPeriod u.row := by
          rw [hc, hmod]
        have hlt : u.col.val % P.rowPeriod u.row < P.rowPeriod u.row :=
          Nat.mod_lt _ (by omega)
        by_cases hwrap : u.col.val % P.rowPeriod u.row + 1 < P.rowPeriod u.row
        · rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < P.rowPeriod u.row),
            Nat.mod_eq_of_lt hwrap] at h1
          omega
        · have heq : u.col.val % P.rowPeriod u.row + 1 = P.rowPeriod u.row := by omega
          rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < P.rowPeriod u.row), heq,
            Nat.mod_self] at h1
          omega
      · have hP := P.twelve_le_rowPeriod u.row
        have h1 : (v.col.val + 1) % P.rowPeriod u.row = v.col.val % P.rowPeriod u.row := by
          rw [hc, ← hmod]
        have hlt : v.col.val % P.rowPeriod u.row < P.rowPeriod u.row :=
          Nat.mod_lt _ (by omega)
        by_cases hwrap : v.col.val % P.rowPeriod u.row + 1 < P.rowPeriod u.row
        · rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < P.rowPeriod u.row),
            Nat.mod_eq_of_lt hwrap] at h1
          omega
        · have heq : v.col.val % P.rowPeriod u.row + 1 = P.rowPeriod u.row := by omega
          rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < P.rowPeriod u.row), heq,
            Nat.mod_self] at h1
          omega
      · exact hne hr
  deg_eq := by
    intro u v huv
    rcases huv with rfl | ⟨_, hu, hv, _⟩
    · rfl
    · have ⟨hu1, hu2⟩ := P.interior_col_bounds hu
      have ⟨hv1, hv2⟩ := P.interior_col_bounds hv
      rw [cylGrid_degree_interior P.hk u hu1 hu2, cylGrid_degree_interior P.hk v hv1 hv2]
  neighborIdx_eq := by
    intro u u' v v' huv hu'v' huu' hvv'
    -- If `v = v'` and `u = u'`, trivial!
    -- If `v` is NOT interior, `hvv'` forces `v = v'`; check `u = u'` too!
    by_cases hvint : P.isInterior v.col
    · have hv'int : P.isInterior v'.col := by
        rcases hvv' with rfl | ⟨_, _, hv', _⟩
        · exact hvint
        · exact hv'
      have hvr : v.row = v'.row := by
        rcases hvv' with rfl | ⟨hr, _, _, _⟩ <;> [rfl; exact hr]
      have hur : u.row = u'.row := by
        rcases huu' with rfl | ⟨hr, _, _, _⟩ <;> [rfl; exact hr]
      have ⟨hv1, hv2⟩ := P.interior_col_bounds hvint
      have ⟨hv'1, hv'2⟩ := P.interior_col_bounds hv'int
      have htab := neighborIdx_cylGrid_interior P.hk v hv1 hv2
      have htab' := neighborIdx_cylGrid_interior P.hk v' hv'1 hv'2
      have hvu : (cylGrid k P.totalLen).Adj v u := (cylGrid k P.totalLen).symm.symm _ _ huv
      have hv'u' : (cylGrid k P.totalLen).Adj v' u' := (cylGrid k P.totalLen).symm.symm _ _ hu'v'
      have hu_mem := (cylGrid_neighborFinset_interior P.hk v hv1 hv2) ▸
        ((SimpleGraph.mem_neighborFinset _ v u).2 hvu)
      have hu'_mem := (cylGrid_neighborFinset_interior P.hk v' hv'1 hv'2) ▸
        ((SimpleGraph.mem_neighborFinset _ v' u').2 hv'u')
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu_mem hu'_mem
      -- Helper: same row horizontal direction cannot flip from `left` to `right`
      have hno_flip : ∀ (a a' b b' : GridPos k P.totalLen),
          P.gridComp a a' → P.gridComp b b' →
          a.row = b.row → a.col.val + 1 = b.col.val → b'.col.val + 1 = a'.col.val → False := by
        intro a a' b b' ha hb hr hab hba'
        rcases hb with rfl | ⟨hrb, hbi, hb'i, hb_mod⟩
        · rcases ha with rfl | ⟨_, hai, ha'i, ha_mod⟩
          · omega
          · have hP := P.twelve_le_rowPeriod a.row
            have h2 : (a.col.val + 2) % P.rowPeriod a.row = a.col.val % P.rowPeriod a.row := by
              have : a.col.val + 2 = a'.col.val := by omega
              rw [this, ha_mod]
            have hlt : a.col.val % P.rowPeriod a.row < P.rowPeriod a.row :=
              Nat.mod_lt _ (by omega)
            by_cases hwrap : a.col.val % P.rowPeriod a.row + 2 < P.rowPeriod a.row
            · rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 2 < P.rowPeriod a.row),
                Nat.mod_eq_of_lt hwrap] at h2
              omega
            · have : a.col.val % P.rowPeriod a.row + 2 - P.rowPeriod a.row < P.rowPeriod a.row := by
                omega
              have heq : a.col.val % P.rowPeriod a.row + 2 =
                  (a.col.val % P.rowPeriod a.row + 2 - P.rowPeriod a.row) + P.rowPeriod a.row := by
                omega
              rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 2 < P.rowPeriod a.row), heq,
                Nat.add_mod_right, Nat.mod_eq_of_lt this] at h2
              omega
        · rcases ha with rfl | ⟨_, _, _, ha_mod⟩
          · have hP := P.twelve_le_rowPeriod b.row
            have h2 : (b'.col.val + 2) % P.rowPeriod b.row = b'.col.val % P.rowPeriod b.row := by
              have : b'.col.val + 2 = b.col.val := by omega
              rw [this, hb_mod]
            have hlt : b'.col.val % P.rowPeriod b.row < P.rowPeriod b.row :=
              Nat.mod_lt _ (by omega)
            by_cases hwrap : b'.col.val % P.rowPeriod b.row + 2 < P.rowPeriod b.row
            · rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 2 < P.rowPeriod b.row),
                Nat.mod_eq_of_lt hwrap] at h2
              omega
            · have hlt2 :
                  b'.col.val % P.rowPeriod b.row + 2 - P.rowPeriod b.row < P.rowPeriod b.row := by
                omega
              have heq : b'.col.val % P.rowPeriod b.row + 2 =
                  (b'.col.val % P.rowPeriod b.row + 2 - P.rowPeriod b.row) + P.rowPeriod b.row := by
                omega
              rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 2 < P.rowPeriod b.row), heq,
                Nat.add_mod_right, Nat.mod_eq_of_lt hlt2] at h2
              omega
          · have hP := P.twelve_le_rowPeriod a.row
            rw [← hr] at hb_mod
            have h1 : (a.col.val + 1) % P.rowPeriod a.row = b'.col.val % P.rowPeriod a.row := by
              rw [hab]; exact hb_mod
            have h2 : (b'.col.val + 1) % P.rowPeriod a.row = a.col.val % P.rowPeriod a.row := by
              rw [hba']; exact ha_mod.symm
            have h3 : (a.col.val + 2) % P.rowPeriod a.row = a.col.val % P.rowPeriod a.row := by
              calc (a.col.val + 2) % P.rowPeriod a.row
                  = ((a.col.val + 1) % P.rowPeriod a.row + 1) % P.rowPeriod a.row := by
                    rw [show a.col.val + 2 = (a.col.val + 1) + 1 by omega, Nat.mod_add_mod]
                _ = (b'.col.val % P.rowPeriod a.row + 1) % P.rowPeriod a.row := by rw [h1]
                _ = (b'.col.val + 1) % P.rowPeriod a.row := Nat.mod_add_mod _ _ _
                _ = a.col.val % P.rowPeriod a.row := h2
            have hlt : a.col.val % P.rowPeriod a.row < P.rowPeriod a.row :=
              Nat.mod_lt _ (by omega)
            by_cases hwrap : a.col.val % P.rowPeriod a.row + 2 < P.rowPeriod a.row
            · rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 2 < P.rowPeriod a.row),
                Nat.mod_eq_of_lt hwrap] at h3
              omega
            · have hlt2 :
                  a.col.val % P.rowPeriod a.row + 2 - P.rowPeriod a.row < P.rowPeriod a.row := by
                omega
              have heq : a.col.val % P.rowPeriod a.row + 2 =
                  (a.col.val % P.rowPeriod a.row + 2 - P.rowPeriod a.row) + P.rowPeriod a.row := by
                omega
              rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 2 < P.rowPeriod a.row), heq,
                Nat.add_mod_right, Nat.mod_eq_of_lt hlt2] at h3
              omega
      rcases hu_mem with rfl | rfl | rfl | rfl <;> rcases hu'_mem with rfl | rfl | rfl | rfl
      · rw [htab.1, htab'.1, hvr]
      · exact absurd (hno_flip _ _ _ _ huu' hvv' rfl (by dsimp; omega) (by dsimp)) False.elim
      · exact absurd (hur.symm.trans hvr) (rowUp_ne_self P.hk v'.row)
      · exact absurd (hur.symm.trans hvr) (rowDown_ne_self P.hk v'.row)
      · exact absurd (hno_flip _ _ _ _ (P.gridComp_symm huu') (P.gridComp_symm hvv')
          rfl (by dsimp; omega) (by dsimp)) False.elim
      · rw [htab.2.1, htab'.2.1, hvr]
      · exact absurd (hur.symm.trans hvr) (rowUp_ne_self P.hk v'.row)
      · exact absurd (hur.symm.trans hvr) (rowDown_ne_self P.hk v'.row)
      · exact absurd (hur.trans hvr.symm) (rowUp_ne_self P.hk v.row)
      · exact absurd (hur.trans hvr.symm) (rowUp_ne_self P.hk v.row)
      · rw [htab.2.2.1, htab'.2.2.1, hvr]
      · rw [hvr] at hur; exact absurd hur (rowUp_ne_rowDown P.hk v'.row)
      · exact absurd (hur.trans hvr.symm) (rowDown_ne_self P.hk v.row)
      · exact absurd (hur.trans hvr.symm) (rowDown_ne_self P.hk v.row)
      · rw [hvr] at hur; exact absurd hur.symm (rowUp_ne_rowDown P.hk v'.row)
      · rw [htab.2.2.2, htab'.2.2.2, hvr]
    · -- `v` is NOT interior, so `v = v'`!
      have hv_eq : v = v' := by
        rcases hvv' with rfl | ⟨_, hvi, _, _⟩
        · rfl
        · exact absurd hvi hvint
      subst hv_eq
      have hu_eq : u = u' := by
        rcases huu' with rfl | ⟨hur, hui, hu'i, hmod⟩
        · rfl
        · -- Both `u` and `u'` are adjacent to non-interior `v` AND both are interior!
          -- So `u` and `u'` have the same row and `|u.col - u'.col| ≤ 2 < 12 ≤ P_i`!
          have h1 : (cylGrid k P.totalLen).Adj v u := (cylGrid k P.totalLen).symm.symm _ _ huv
          have h2 : (cylGrid k P.totalLen).Adj v u' := (cylGrid k P.totalLen).symm.symm _ _ hu'v'
          have hcol_ne : u.col ≠ v.col := fun h ↦ hvint (h ▸ hui)
          have hcol_ne' : u'.col ≠ v.col := fun h ↦ hvint (h ▸ hu'i)
          have hdist : u.col.val + 1 = v.col.val ∨ v.col.val + 1 = u.col.val := by
            rcases (cylGrid_adj_iff v u).1 h1 with ⟨_, h⟩ | ⟨hc, _, _⟩
            · exact h.symm
            · exact absurd hc.symm hcol_ne
          have hdist' : u'.col.val + 1 = v.col.val ∨ v.col.val + 1 = u'.col.val := by
            rcases (cylGrid_adj_iff v u').1 h2 with ⟨_, h⟩ | ⟨hc, _, _⟩
            · exact h.symm
            · exact absurd hc.symm hcol_ne'
          -- Since `v` is NOT interior and `u, u'` ARE interior, both must be on the SAME side of
          -- `v`!
          unfold isInterior at hvint hui hu'i
          have hce : u.col.val = u'.col.val := by omega
          exact GridPos.ext hur (Fin.ext hce)
      subst hu_eq
      rfl
where
  isCompression_gridComp_symm_aux {a b : GridPos k P.totalLen} (h : P.gridComp a b) :
      P.gridComp b a := by
    rcases h with rfl | ⟨hr, ha, hb, hm⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hr.symm, hb, ha, by rw [← hr]; exact hm.symm⟩

/-- Exact cardinality of `BaseClass (cylGrid k P.totalLen) P.isCompression_gridComp`:
each row `i` contributes `2 * fLen + min (P.rowPeriod i) P.intLen` equivalence classes. -/
theorem card_baseClass_gridComp
    [Fintype (BaseClass (cylGrid k P.totalLen) P.isCompression_gridComp)] :
    Fintype.card (BaseClass (cylGrid k P.totalLen) P.isCompression_gridComp) =
      ∑ i : Fin k, (2 * P.fLen + min (P.rowPeriod i) P.intLen) := by
  classical
  -- Biject `BaseClass` with `Σ i : Fin k, Fin (2 * P.fLen + min (P.rowPeriod i) P.intLen)`
  -- by sending each class to its canonical representative column index:
  -- LeftEnd `0..fLen-1`, Interior `fLen .. fLen + min P_i intLen - 1`, RightEnd `...`!
  let repCol (i : Fin k) (j : Fin P.totalLen) : Fin (2 * P.fLen + min (P.rowPeriod i) P.intLen) :=
    if hjL : j.val < P.fLen then
      ⟨j.val, by omega⟩
    else if hjI : j.val < P.fLen + P.intLen then
      let off := (j.val - P.fLen) % P.rowPeriod i
      have hoff : off < min (P.rowPeriod i) P.intLen := by
        apply lt_min
        · exact Nat.mod_lt _ (by have := P.twelve_le_rowPeriod i; omega)
        · exact lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
      ⟨P.fLen + off, by omega⟩
    else
      ⟨P.fLen + min (P.rowPeriod i) P.intLen + (j.val - (P.fLen + P.intLen)), by
        have := j.isLt; unfold totalLen at this; omega⟩
  have hmod_shift : ∀ (i : Fin k) (a b : ℕ), P.fLen ≤ a → P.fLen ≤ b →
      (a % P.rowPeriod i = b % P.rowPeriod i ↔
        (a - P.fLen) % P.rowPeriod i = (b - P.fLen) % P.rowPeriod i) := by
    intro i a b ha hb
    have hPpos : 0 < P.rowPeriod i := by have := P.twelve_le_rowPeriod i; omega
    have ha' : a = (a - P.fLen) + P.fLen := by omega
    have hb' : b = (b - P.fLen) + P.fLen := by omega
    constructor
    · intro h
      have h1 : ((a - P.fLen) + P.fLen) % P.rowPeriod i =
          ((b - P.fLen) + P.fLen) % P.rowPeriod i := by rw [← ha', ← hb', h]
      -- Subtract `P.fLen` modulo `P.rowPeriod i` via `(x + P.fLen + (P_i - fLen % P_i)) % P_i`
      have hsub : ∀ x : ℕ, (x + P.fLen + (P.rowPeriod i - P.fLen % P.rowPeriod i)) %
          P.rowPeriod i = x % P.rowPeriod i := by
        intro x
        have hfl := Nat.mod_lt P.fLen hPpos
        calc (x + P.fLen + (P.rowPeriod i - P.fLen % P.rowPeriod i)) % P.rowPeriod i
            = (x + (P.fLen + (P.rowPeriod i - P.fLen % P.rowPeriod i))) % P.rowPeriod i := by
              rw [add_assoc]
          _ = (x + (P.fLen + (P.rowPeriod i - P.fLen % P.rowPeriod i)) % P.rowPeriod i) %
                P.rowPeriod i := (Nat.add_mod_mod _ _ _).symm
          _ = (x + (P.fLen % P.rowPeriod i + (P.rowPeriod i - P.fLen % P.rowPeriod i)) %
                P.rowPeriod i) % P.rowPeriod i := by rw [Nat.mod_add_mod]
          _ = (x + P.rowPeriod i % P.rowPeriod i) % P.rowPeriod i := by
              rw [Nat.add_sub_of_le (le_of_lt hfl)]
          _ = x % P.rowPeriod i := by simp
      calc (a - P.fLen) % P.rowPeriod i
          = ((a - P.fLen) + P.fLen + (P.rowPeriod i - P.fLen % P.rowPeriod i)) %
              P.rowPeriod i := (hsub _).symm
        _ = (((a - P.fLen) + P.fLen) % P.rowPeriod i +
              (P.rowPeriod i - P.fLen % P.rowPeriod i)) % P.rowPeriod i := by
              rw [Nat.mod_add_mod]
        _ = (((b - P.fLen) + P.fLen) % P.rowPeriod i +
              (P.rowPeriod i - P.fLen % P.rowPeriod i)) % P.rowPeriod i := by rw [h1]
        _ = ((b - P.fLen) + P.fLen + (P.rowPeriod i - P.fLen % P.rowPeriod i)) %
              P.rowPeriod i := Nat.mod_add_mod _ _ _
        _ = (b - P.fLen) % P.rowPeriod i := hsub _
    · intro h
      rw [ha', hb', Nat.add_mod, h, ← Nat.add_mod]
  let toSig : BaseClass (cylGrid k P.totalLen) P.isCompression_gridComp →
      Σ i : Fin k, Fin (2 * P.fLen + min (P.rowPeriod i) P.intLen) :=
    Quotient.lift (fun u ↦ ⟨u.row, repCol u.row u.col⟩) (by
      intro u v huv
      have huv' : P.gridComp u v := (baseSetoid_rel_iff P.isCompression_gridComp).1 huv
      rcases huv' with rfl | ⟨hr, hu, hv, hmod⟩
      · rfl
      · cases u with
        | mk ur uc =>
          cases v with
          | mk vr vc =>
            dsimp at hr hu hv hmod
            subst hr
            congr 1
            apply Fin.ext
            unfold isInterior at hu hv
            have h1 : ¬ uc.val < P.fLen := by omega
            have h2 : ¬ vc.val < P.fLen := by omega
            simp only [repCol, h1, h2, hu.2, hv.2, ↓reduceDIte]
            congr 1
            exact (hmod_shift ur uc.val vc.val hu.1 hv.1).1 hmod)
  let fromSig : (Σ i : Fin k, Fin (2 * P.fLen + min (P.rowPeriod i) P.intLen)) →
      BaseClass (cylGrid k P.totalLen) P.isCompression_gridComp :=
    fun ⟨i, idx⟩ ↦
      if h1 : idx.val < P.fLen then
        Quotient.mk _ ⟨i, ⟨idx.val, by unfold totalLen; omega⟩⟩
      else if h2 : idx.val < P.fLen + min (P.rowPeriod i) P.intLen then
        Quotient.mk _ ⟨i, ⟨idx.val, by unfold totalLen; omega⟩⟩
      else
        Quotient.mk _ ⟨i, ⟨P.fLen + P.intLen + (idx.val - (P.fLen + min (P.rowPeriod i) P.intLen)),
          by have := idx.isLt; unfold totalLen; omega⟩⟩
  have hEquiv : BaseClass (cylGrid k P.totalLen) P.isCompression_gridComp ≃
      Σ i : Fin k, Fin (2 * P.fLen + min (P.rowPeriod i) P.intLen) :=
    { toFun := toSig
      invFun := fromSig
      left_inv := fun q ↦ by
        induction q using Quotient.ind with
        | _ u =>
          dsimp [toSig, fromSig]
          by_cases h1 : u.col.val < P.fLen
          · simp only [repCol, h1, ↓reduceDIte]
          · by_cases h2 : u.col.val < P.fLen + P.intLen
            · have hoff : (u.col.val - P.fLen) % P.rowPeriod u.row <
                  min (P.rowPeriod u.row) P.intLen :=
                lt_min (Nat.mod_lt _ (by have := P.twelve_le_rowPeriod u.row; omega))
                  (lt_of_le_of_lt (Nat.mod_le _ _) (by omega))
              have hnot1 : ¬ P.fLen + (u.col.val - P.fLen) % P.rowPeriod u.row < P.fLen := by omega
              have hlt2 : P.fLen + (u.col.val - P.fLen) % P.rowPeriod u.row <
                  P.fLen + min (P.rowPeriod u.row) P.intLen := by omega
              simp only [repCol, h1, h2, ↓reduceDIte, hnot1, hlt2]
              rw [baseClass_eq_iff]
              right
              refine ⟨rfl, ⟨by dsimp; omega, by dsimp; omega⟩, ⟨by omega, h2⟩, ?_⟩
              refine (hmod_shift u.row _ u.col.val (by dsimp; omega) (by omega)).2 ?_
              simp only [Nat.add_sub_cancel_left, Nat.mod_mod]
            · have hnot1 : ¬ P.fLen + min (P.rowPeriod u.row) P.intLen +
                  (u.col.val - (P.fLen + P.intLen)) < P.fLen := by omega
              have hnot2 : ¬ P.fLen + min (P.rowPeriod u.row) P.intLen +
                  (u.col.val - (P.fLen + P.intLen)) <
                  P.fLen + min (P.rowPeriod u.row) P.intLen := by omega
              simp only [repCol, h1, h2, ↓reduceDIte, hnot1, hnot2]
              rw [baseClass_eq_iff]
              left
              exact GridPos.ext rfl (Fin.ext (by dsimp; omega))
      right_inv := fun ⟨i, idx⟩ ↦ by
        dsimp [toSig, fromSig]
        by_cases h1 : idx.val < P.fLen
        · simp only [h1, ↓reduceDIte, Quotient.lift_mk, repCol]
        · by_cases h2 : idx.val < P.fLen + min (P.rowPeriod i) P.intLen
          · have h2' : idx.val < P.fLen + P.intLen := by omega
            simp only [h1, h2, ↓reduceDIte, Quotient.lift_mk, repCol, h2']
            congr 1
            apply Fin.ext
            dsimp
            have hlt : idx.val - P.fLen < P.rowPeriod i := by omega
            rw [Nat.mod_eq_of_lt hlt]
            omega
          · have hn1 : ¬ P.fLen + P.intLen + (idx.val - (P.fLen + min (P.rowPeriod i) P.intLen)) <
                P.fLen := by omega
            have hn2 : ¬ P.fLen + P.intLen + (idx.val - (P.fLen + min (P.rowPeriod i) P.intLen)) <
                P.fLen + P.intLen := by omega
            simp only [h1, h2, ↓reduceDIte, Quotient.lift_mk, repCol, hn1, hn2]
            congr 1
            apply Fin.ext
            dsimp
            omega }
  rw [Fintype.card_congr hEquiv, Fintype.card_sigma]
  simp

/-- **Lemma `lem:compression-size` (order bounds)** (`arXiv:2407.17947`, Section 6.1):
if `w ≤ 2 * P.p i` and `P.p i ≤ w` for all `i`, then `compCFI` has order `Θ(w^{t + 1})`
(with explicit positive constants depending only on `k` and `t`). -/
theorem card_compCFI_gridComp_bounds {w : ℕ}
    (hp : ∀ i, w ≤ 2 * P.p i ∧ P.p i ≤ w)
    [Fintype (CompCFIVertex (cylGrid k P.totalLen) P.isCompression_gridComp)] :
    k * (4 * k * (w / 2) ^ (t + 1)) * 2 ≤
      Fintype.card (CompCFIVertex (cylGrid k P.totalLen) P.isCompression_gridComp) ∧
    Fintype.card (CompCFIVertex (cylGrid k P.totalLen) P.isCompression_gridComp) ≤
      8 * k * (2 * (4 * k) + 4 * k * w ^ (t + 1)) := by
  have : Fintype (BaseClass (cylGrid k P.totalLen) P.isCompression_gridComp) :=
    Fintype.ofFinite _
  have hdeg : ∀ u : GridPos k P.totalLen,
      3 ≤ (cylGrid k P.totalLen).degree u ∧ (cylGrid k P.totalLen).degree u ≤ 4 :=
    cylGrid_degree_bounds P.hk P.two_le_totalLen
  obtain ⟨hlo, hhi⟩ := card_compCFIVertex_bounds P.isCompression_gridComp (by decide : 1 ≤ 3) hdeg
  rw [P.card_baseClass_gridComp] at hlo hhi
  have hrow_lo : ∀ i : Fin k, 4 * k * (w / 2) ^ (t + 1) ≤ 2 * min (P.rowPeriod i) P.intLen := by
    intro i
    have hP_lo : 4 * k * (w / 2) ^ (t + 1) ≤ P.rowPeriod i := by
      unfold rowPeriod
      apply Nat.mul_le_mul_left
      calc (w / 2) ^ (t + 1) = ∏ _s : Fin (t + 1), (w / 2) := by simp
        _ ≤ ∏ s : Fin (t + 1),
            P.p ⟨(i.val + s.val) % k, Nat.mod_lt _ (by have := P.hk; omega)⟩ :=
          Finset.prod_le_prod fun s _ ↦ by
            have := (hp ⟨(i.val + s.val) % k, Nat.mod_lt _ (by have := P.hk; omega)⟩).1
            omega
    have hI_lo : 4 * k * (w / 2) ^ (t + 1) ≤ 2 * P.intLen := by
      rw [P.two_mul_intLen]
      have hfull_pos : 0 < P.fullPeriod := by
        have h2 := P.two_mul_intLen
        have hi := P.intLen_ge
        have hk := P.hk
        have hpow : 0 < (4 * k) ^ k := pow_pos (by omega) k
        nlinarith
      exact hP_lo.trans (Nat.le_of_dvd hfull_pos (P.rowPeriod_dvd_fullPeriod i))
    by_cases hle : P.rowPeriod i ≤ P.intLen
    · rw [min_eq_left hle]; omega
    · rw [min_eq_right (le_of_not_ge hle)]; exact hI_lo
  have hrow_hi : ∀ i : Fin k,
      2 * P.fLen + min (P.rowPeriod i) P.intLen ≤ 2 * (4 * k) + 4 * k * w ^ (t + 1) := by
    intro i
    have hP_hi : P.rowPeriod i ≤ 4 * k * w ^ (t + 1) := by
      unfold rowPeriod
      apply Nat.mul_le_mul_left
      calc ∏ s : Fin (t + 1), P.p ⟨(i.val + s.val) % k, _⟩
          ≤ ∏ _s : Fin (t + 1), w := Finset.prod_le_prod fun s _ ↦ (hp _).2
        _ = w ^ (t + 1) := by simp
    have hmin : min (P.rowPeriod i) P.intLen ≤ 4 * k * w ^ (t + 1) :=
      (min_le_left _ _).trans hP_hi
    rw [P.fLen_eq]
    omega
  constructor
  · have hsum_lo : k * (4 * k * (w / 2) ^ (t + 1)) ≤
        ∑ i : Fin k, (2 * (2 * P.fLen + min (P.rowPeriod i) P.intLen)) := by
      calc k * (4 * k * (w / 2) ^ (t + 1))
          = ∑ _i : Fin k, (4 * k * (w / 2) ^ (t + 1)) := by simp
        _ ≤ ∑ i : Fin k, (2 * (2 * P.fLen + min (P.rowPeriod i) P.intLen)) :=
          Finset.sum_le_sum fun i _ ↦ by have := hrow_lo i; omega
    have hmul2 : ∑ i : Fin k, (2 * (2 * P.fLen + min (P.rowPeriod i) P.intLen)) =
        2 * ∑ i : Fin k, (2 * P.fLen + min (P.rowPeriod i) P.intLen) := by
      rw [Finset.mul_sum]
    rw [hmul2] at hsum_lo
    have hpow : 2 ^ (3 - 1) = 4 := by decide
    rw [hpow] at hlo
    omega
  · have hsum_hi : ∑ i : Fin k, (2 * P.fLen + min (P.rowPeriod i) P.intLen) ≤
        k * (2 * (4 * k) + 4 * k * w ^ (t + 1)) := by
      calc ∑ i : Fin k, (2 * P.fLen + min (P.rowPeriod i) P.intLen)
          ≤ ∑ _i : Fin k, (2 * (4 * k) + 4 * k * w ^ (t + 1)) :=
            Finset.sum_le_sum fun i _ ↦ hrow_hi i
        _ = k * (2 * (4 * k) + 4 * k * w ^ (t + 1)) := by simp
    have hpow : 2 ^ (4 - 1) = 8 := by decide
    rw [hpow] at hhi
    nlinarith

/-- **Lemma `lem:compression-size` (color class size)** (`arXiv:2407.17947`, Section 6.1):
every `compCFI` over `cylGrid k P.totalLen` and `gridComp P` has color class size exactly `8`. -/
theorem compCFI_gridComp_colorClassSize (f : Sym2 (GridPos k P.totalLen) → Bool)
    [Fintype (CompCFIVertex (cylGrid k P.totalLen) P.isCompression_gridComp)] :
    (compCFI (cylGrid k P.totalLen) f P.isCompression_gridComp).colorClassSize = 8 := by
  let Gc := compCFI (cylGrid k P.totalLen) f P.isCompression_gridComp
  apply le_antisymm
  · apply ColoredGraph.colorClassSize_le
    intro c
    by_cases hne : (Gc.colorClass c).Nonempty
    · obtain ⟨q, hq⟩ := hne
      induction q using Quotient.ind with
      | _ x =>
        have hc : Gc.color (cfiQuot P.isCompression_gridComp x) = c :=
          (ColoredGraph.mem_colorClass Gc).1 hq
        rw [← hc, card_compCFI_colorClass f P.isCompression_gridComp x
          (by have := (cylGrid_degree_bounds P.hk P.two_le_totalLen x.origin).1; omega)]
        have hd4 := (cylGrid_degree_bounds P.hk P.two_le_totalLen x.origin).2
        calc 2 ^ ((cylGrid k P.totalLen).degree x.origin - 1)
            ≤ 2 ^ (4 - 1) := Nat.pow_le_pow_right (by decide) (by omega)
          _ = 8 := by decide
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne]; simp
  · -- Witness an interior vertex `⟨0, 1⟩` of degree `4`, whose color class has size `2^3 = 8`!
    have hlt1 : 1 < P.totalLen := by have := P.two_le_totalLen; omega
    have hlt2 : 1 + 1 < P.totalLen := by have := P.hk; rw [totalLen, P.fLen_eq]; omega
    let u₀ : GridPos k P.totalLen := ⟨⟨0, by have := P.hk; omega⟩, ⟨1, hlt1⟩⟩
    let x₀ : CFIVertex (cylGrid k P.totalLen) := ⟨u₀, ∅, Finset.empty_subset _, ⟨0, rfl⟩⟩
    have hdeg4 : (cylGrid k P.totalLen).degree u₀ = 4 :=
      cylGrid_degree_interior P.hk u₀ (by dsimp [u₀]; omega) hlt2
    have hcard : (Gc.colorClass (Gc.color (cfiQuot P.isCompression_gridComp x₀))).card = 8 := by
      rw [card_compCFI_colorClass f P.isCompression_gridComp x₀ (by dsimp [x₀]; omega)]
      simp [x₀, hdeg4]
    rw [← hcard]
    exact Gc.card_colorClass_le_colorClassSize _

/-- Every compressed CFI graph over `cylGrid k P.totalLen` has no connected twins. -/
theorem compCFI_gridComp_noConnectedTwins (f : Sym2 (GridPos k P.totalLen) → Bool) :
    (compCFI (cylGrid k P.totalLen) f P.isCompression_gridComp).NoConnectedTwins :=
  compCFI_noConnectedTwins P.isCompression_gridComp fun u ↦
    (cylGrid_degree_bounds P.hk P.two_le_totalLen u).1

end GridCompParams

end GridCompression

end Papers.arxiv_2407_17947
