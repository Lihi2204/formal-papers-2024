module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mustafa Ismail Ozkaraca, "The Fibonacci
   Space-Filling Curve", arXiv:2406.05583 (v1), https://arxiv.org/abs/2406.05583v1. Original
   paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_05583.Supertiles

/-!
# Fibonacci Grid Coordinates, Hamiltonian Bijection, and Supertile Order

Formalization of the combinatorial grid structure of `ω^k(p)`, exact cell-to-offset alignment,
Hamiltonian grid bijectivity, tile counts and `Nodup`, and the concrete Remark order
`A₄⁻ ≲ B₁⁺ ≲ D₄⁺ ≲ C₁⁻` in `ω(A₁⁺)` from Section 2.2 of `arXiv:2406.05583v1`
(*The Fibonacci Space-Filling Curve*).

## Main declarations

* `Papers.arxiv_2406_05583.gridCols`, `gridRows`, `omegaGridList`, `omegaList_length`,
  `omegaList_length_A`.
* `Papers.arxiv_2406_05583.omegaGridList_fst_lt`, `omegaGridList_snd_lt`, `omegaList_grid_ox`,
  `omegaList_grid_oy`, `tileOfEntry_support_grid`.
* `Papers.arxiv_2406_05583.mem_omegaGridList_iff`, `gridCoord`, `gridCoord_bijective`,
  `gridCoordEquiv`, `omegaList_tiles_nodup`, `supertilePatch_card`, `supertilePatch_card_A`.
* `Papers.arxiv_2406_05583.supertileOrder_A1p_example`.

## Source correspondence

* `main.tex` (`arXiv:2406.05583v1`):
  - Remark order in `ω(A₁⁺)` (`main.tex:2709-2718`): `supertileOrder_A1p_example`.
  - Fibonacci `F_{k+2} × F_{k+2}` partition counts (`main.tex:2841`): `supertilePatch_card_A`,
    `gridCoordEquiv`, `omegaList_tiles_nodup`.

## Formalization Notes

None in this module (`main.tex:2716` already uses `D₄⁺` in Remark).
-/

public section

namespace Papers.arxiv_2406_05583

open EuclideanGeometry Metric Set
open scoped Pointwise

/-! ### 0. Internal GoldenCoord, FibLabel2, FibWord1, and List helpers -/

private lemma gc_phi_ne_zero : GoldenCoord.phi ≠ 0 :=
  fun h ↦ Real.goldenRatio_pos.ne' (by simpa using congrArg GoldenCoord.toReal h)

private lemma gc_zero_add (x : GoldenCoord) : 0 + x = x :=
  GoldenCoord.toReal_injective (by simp)

private lemma gc_add_zero (x : GoldenCoord) : x + 0 = x :=
  GoldenCoord.toReal_injective (by simp)

private lemma gc_add_assoc (x y z : GoldenCoord) : (x + y) + z = x + (y + z) :=
  GoldenCoord.toReal_injective (by simp [add_assoc])

private lemma gc_phi_mulPhiPow (k : ℕ) :
    GoldenCoord.phi.mulPhiPow k = GoldenCoord.phiPow (k + 1) := by
  apply GoldenCoord.toReal_injective
  simp [GoldenCoord.toReal_mulPhiPow, pow_succ']

private lemma gc_zero_mulPhiPow (k : ℕ) : (0 : GoldenCoord).mulPhiPow k = 0 :=
  GoldenCoord.toReal_injective (by simp)

private lemma fibWidth1_eq_phi_iff {c : FibLabel1} :
    fibWidth1 c = Real.goldenRatio ↔ c = .A := by
  cases c
  · simp
  · simp only [fibWidth1_B, reduceCtorEq, iff_false]
    exact Real.one_lt_goldenRatio.ne

private lemma fibWidth1_eq_one_iff {c : FibLabel1} :
    fibWidth1 c = 1 ↔ c = .B := by
  cases c
  · simp only [fibWidth1_A, reduceCtorEq, iff_false]
    exact Real.one_lt_goldenRatio.ne'
  · simp

@[simp] theorem fibLabel2EquivProd_A : fibLabel2EquivProd .A = (.A, .A) := by
  ext
  · exact fibWidth1_eq_phi_iff.mp (by simpa using (fibWidth2G_toReal_eq_fibWidth1 .A).symm)
  · exact fibWidth1_eq_phi_iff.mp (by simpa using (fibHeight2G_toReal_eq_fibWidth1 .A).symm)

@[simp] theorem fibLabel2EquivProd_B : fibLabel2EquivProd .B = (.A, .B) := by
  ext
  · exact fibWidth1_eq_phi_iff.mp (by simpa using (fibWidth2G_toReal_eq_fibWidth1 .B).symm)
  · exact fibWidth1_eq_one_iff.mp (by simpa using (fibHeight2G_toReal_eq_fibWidth1 .B).symm)

@[simp] theorem fibLabel2EquivProd_C : fibLabel2EquivProd .C = (.B, .A) := by
  ext
  · exact fibWidth1_eq_one_iff.mp (by simpa using (fibWidth2G_toReal_eq_fibWidth1 .C).symm)
  · exact fibWidth1_eq_phi_iff.mp (by simpa using (fibHeight2G_toReal_eq_fibWidth1 .C).symm)

@[simp] theorem fibLabel2EquivProd_D : fibLabel2EquivProd .D = (.B, .B) := by
  ext
  · exact fibWidth1_eq_one_iff.mp (by simpa using (fibWidth2G_toReal_eq_fibWidth1 .D).symm)
  · exact fibWidth1_eq_one_iff.mp (by simpa using (fibHeight2G_toReal_eq_fibWidth1 .D).symm)

private lemma fibGridOffsetsG_append_left (w₁ w₂ : List FibLabel1) {i : ℕ}
    (hi : i ≤ w₁.length) :
    (fibGridOffsetsG (w₁ ++ w₂))[i]'(by rw [fibGridOffsetsG_length, List.length_append]; omega) =
      (fibGridOffsetsG w₁)[i]'(by rw [fibGridOffsetsG_length]; omega) := by
  induction w₁ generalizing i with
  | nil =>
    have hi0 : i = 0 := by simpa using hi
    subst hi0
    simp [fibGridOffsetsG_zero]
  | cons c cs ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.cons_append, fibGridOffsetsG_cons, List.getElem_cons_succ, List.getElem_map]
      rw [ih (by simpa using hi)]

private lemma fibGridOffsetsG_append_right (w₁ w₂ : List FibLabel1) {j : ℕ}
    (hj : j ≤ w₂.length) :
    (fibGridOffsetsG (w₁ ++ w₂))[w₁.length + j]'(by
        rw [fibGridOffsetsG_length, List.length_append]; omega) =
      totalWidthG w₁ + (fibGridOffsetsG w₂)[j]'(by rw [fibGridOffsetsG_length]; omega) := by
  induction w₁ with
  | nil => simp [gc_zero_add]
  | cons c cs ih =>
    simp only [List.cons_append, List.length_cons, Nat.add_right_comm, fibGridOffsetsG_cons,
      List.getElem_cons_succ, List.getElem_map, totalWidthG_cons]
    rw [ih, gc_add_assoc]

private lemma exists_flatMap_getElem {α β γ : Type*} (L : List α)
    (F : α → List β) (G : α → List γ) (hlen : ∀ a ∈ L, (F a).length = (G a).length)
    (i : ℕ) (hi : i < (L.flatMap F).length) (hi' : i < (L.flatMap G).length) :
    ∃ a, ∃ ha : a ∈ L, ∃ (j : ℕ), ∃ (hj : j < (F a).length),
      (L.flatMap F)[i]'hi = (F a)[j]'hj ∧
        (L.flatMap G)[i]'hi' = (G a)[j]'(hlen a ha ▸ hj) := by
  induction L generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    have hxlen : (F x).length = (G x).length := hlen x (by simp)
    by_cases hix : i < (F x).length
    · refine ⟨x, by simp, i, hix, ?_, ?_⟩
      · simp only [List.flatMap_cons]; exact List.getElem_append_left hix
      · simp only [List.flatMap_cons]; exact List.getElem_append_left (hxlen ▸ hix)
    · have hiR : i - (F x).length < (xs.flatMap F).length := by
        simp only [List.flatMap_cons, List.length_append] at hi; omega
      have hiR' : i - (F x).length < (xs.flatMap G).length := by
        simp only [List.flatMap_cons, List.length_append] at hi'; omega
      obtain ⟨a, ha, j, hj, hF, hG⟩ :=
        ih (fun a ha ↦ hlen a (by simp [ha])) (i - (F x).length) hiR hiR'
      refine ⟨a, by simp [ha], j, hj, ?_, ?_⟩
      · simp only [List.flatMap_cons]
        rw [List.getElem_append_right (by omega)]; exact hF
      · simp only [List.flatMap_cons]
        have hlenG : (G x).length ≤ i := by rw [← hxlen]; omega
        rw [List.getElem_append_right hlenG]
        have heqIdx : i - (G x).length = i - (F x).length := by rw [hxlen]
        simpa only [heqIdx] using hG

private lemma getElem_list_idx_congr {α : Type*} {l₁ l₂ : List α} (hl : l₁ = l₂)
    {i j : ℕ} (hij : i = j) (hi : i < l₁.length) (hj : j < l₂.length) :
    l₁[i]'hi = l₂[j]'hj := by subst hl hij; rfl

/-! ### 1. Grid dimensions and `omegaGridList` -/

/-- Number of columns in the `k`-supertile grid of color `c : FibLabel2`. -/
def gridCols (k : ℕ) (c : FibLabel2) : ℕ :=
  (fibWord1 k (fibLabel2EquivProd c).1).length

theorem gridCols_def (k : ℕ) (c : FibLabel2) :
    gridCols k c = (fibWord1 k (fibLabel2EquivProd c).1).length := by rfl

/-- Number of rows in the `k`-supertile grid of color `c : FibLabel2`. -/
def gridRows (k : ℕ) (c : FibLabel2) : ℕ :=
  (fibWord1 k (fibLabel2EquivProd c).2).length

theorem gridRows_def (k : ℕ) (c : FibLabel2) :
    gridRows k c = (fibWord1 k (fibLabel2EquivProd c).2).length := by rfl

@[simp] theorem gridCols_A (k : ℕ) : gridCols k .A = Nat.fib (k + 2) := by
  simp [gridCols, fibWord1_length_A]

@[simp] theorem gridCols_B (k : ℕ) : gridCols k .B = Nat.fib (k + 2) := by
  simp [gridCols, fibWord1_length_A]

@[simp] theorem gridCols_C (k : ℕ) : gridCols k .C = Nat.fib (k + 1) := by
  simp [gridCols, fibWord1_length_B]

@[simp] theorem gridCols_D (k : ℕ) : gridCols k .D = Nat.fib (k + 1) := by
  simp [gridCols, fibWord1_length_B]

@[simp] theorem gridRows_A (k : ℕ) : gridRows k .A = Nat.fib (k + 2) := by
  simp [gridRows, fibWord1_length_A]

@[simp] theorem gridRows_B (k : ℕ) : gridRows k .B = Nat.fib (k + 1) := by
  simp [gridRows, fibWord1_length_B]

@[simp] theorem gridRows_C (k : ℕ) : gridRows k .C = Nat.fib (k + 2) := by
  simp [gridRows, fibWord1_length_A]

@[simp] theorem gridRows_D (k : ℕ) : gridRows k .D = Nat.fib (k + 1) := by
  simp [gridRows, fibWord1_length_B]

theorem gridCols_pos (k : ℕ) (c : FibLabel2) : 0 < gridCols k c := by
  cases c <;> simp only [gridCols_A, gridCols_B, gridCols_C, gridCols_D] <;>
    exact Nat.fib_pos.mpr (by omega)

theorem gridRows_pos (k : ℕ) (c : FibLabel2) : 0 < gridRows k c := by
  cases c <;> simp only [gridRows_A, gridRows_B, gridRows_C, gridRows_D] <;>
    exact Nat.fib_pos.mpr (by omega)

/-- Grid offset (`0` or `F_{k+2}`) corresponding to child shift `0` or `φ`. -/
def childGridOffset (k : ℕ) (x : GoldenCoord) : ℕ :=
  if x = 0 then 0 else Nat.fib (k + 2)

theorem childGridOffset_def (k : ℕ) (x : GoldenCoord) :
    childGridOffset k x = if x = 0 then 0 else Nat.fib (k + 2) := by rfl

@[simp] theorem childGridOffset_zero (k : ℕ) : childGridOffset k 0 = 0 := by
  simp [childGridOffset]

@[simp] theorem childGridOffset_phi (k : ℕ) :
    childGridOffset k GoldenCoord.phi = Nat.fib (k + 2) := by
  simp [childGridOffset, gc_phi_ne_zero]

/-- Integer grid coordinates `(u, v)` along the decoration traversal of `ω^k(p)`. -/
def omegaGridList : ℕ → Proto24 → List (ℕ × ℕ)
  | 0, _ => [(0, 0)]
  | k + 1, p => (omegaChildren p).flatMap fun c ↦
      (omegaGridList k c.1).map fun uv ↦
        (childGridOffset k c.2.1 + uv.1, childGridOffset k c.2.2 + uv.2)

@[simp] theorem omegaGridList_zero (p : Proto24) : omegaGridList 0 p = [(0, 0)] := by rfl

theorem omegaGridList_succ (k : ℕ) (p : Proto24) :
    omegaGridList (k + 1) p = (omegaChildren p).flatMap fun c ↦
      (omegaGridList k c.1).map fun uv ↦
        (childGridOffset k c.2.1 + uv.1, childGridOffset k c.2.2 + uv.2) := by
  rfl

theorem omegaGridList_nonempty (k : ℕ) (p : Proto24) : omegaGridList k p ≠ [] := by
  induction k generalizing p with
  | zero => simp [omegaGridList_zero]
  | succ k ih =>
    simp only [omegaGridList_succ, ne_eq, List.flatMap_eq_nil_iff, not_forall]
    let h := (omegaChildren p).head (omegaChildren_nonempty p)
    exact ⟨h, List.head_mem _, fun hm ↦ ih h.1 (List.map_eq_nil_iff.mp hm)⟩

theorem omegaGridList_length (k : ℕ) (p : Proto24) :
    (omegaGridList k p).length = (omegaList k p).length := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    simp only [omegaGridList_succ, omegaList_succ, List.length_flatMap]
    congr 1; refine List.map_congr_left fun c _ ↦ ?_
    simp [ih c.1]

/-- Exact tile count of `ω^k(p)` in terms of grid column and row Fibonacci counts. -/
theorem omegaList_length (k : ℕ) (p : Proto24) :
    (omegaList k p).length = gridCols k (psiColor p) * gridRows k (psiColor p) := by
  induction k generalizing p with
  | zero => cases psiColor p <;> simp
  | succ k ih =>
    rw [omegaList_succ]
    have hch : ((omegaChildren p).map fun c ↦ (omegaList k c.1).length).sum =
        gridCols (k + 1) (psiColor p) * gridRows (k + 1) (psiColor p) := by
      cases p <;>
        simp only [omegaChildren_def, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          ih, psiColor_def, gridCols_A, gridCols_B, gridCols_C, gridCols_D,
          gridRows_A, gridRows_B, gridRows_C, gridRows_D,
          Nat.fib_add_two (n := k + 1), Nat.fib_add_two (n := k)] <;>
        ring
    simpa [List.length_flatMap, List.map_map, Function.comp_def] using hch

theorem omegaList_length_A {p : Proto24} (hp : psiColor p = .A) (k : ℕ) :
    (omegaList k p).length = Nat.fib (k + 2) ^ 2 := by
  rw [omegaList_length, hp, gridCols_A, gridRows_A, sq]

private lemma child_match_x_A (p : Proto24) (hp : psiColor p = .A) {q : Proto24}
    {ox oy : GoldenCoord} (hq : (q, ox, oy) ∈ omegaChildren p) :
    ((fibLabel2EquivProd (psiColor q)).1 = .A ∧ ox = 0) ∨
      ((fibLabel2EquivProd (psiColor q)).1 = .B ∧ ox = GoldenCoord.phi) := by
  cases p <;> simp only [psiColor_def] at hp <;> first | contradiction |
    (simp only [omegaChildren_def, List.mem_cons, List.not_mem_nil, or_false] at hq;
     rcases hq with h | h | h | h <;> rcases h with ⟨rfl, rfl, rfl⟩ <;>
       simp [psiColor_def])

private lemma child_match_y_A (p : Proto24) (hp : psiColor p = .A) {q : Proto24}
    {ox oy : GoldenCoord} (hq : (q, ox, oy) ∈ omegaChildren p) :
    ((fibLabel2EquivProd (psiColor q)).2 = .A ∧ oy = 0) ∨
      ((fibLabel2EquivProd (psiColor q)).2 = .B ∧ oy = GoldenCoord.phi) := by
  cases p <;> simp only [psiColor_def] at hp <;> first | contradiction |
    (simp only [omegaChildren_def, List.mem_cons, List.not_mem_nil, or_false] at hq;
     rcases hq with h | h | h | h <;> rcases h with ⟨rfl, rfl, rfl⟩ <;>
       simp [psiColor_def])

private lemma child_match_B (p : Proto24) (hp : psiColor p = .B) {q : Proto24}
    {ox oy : GoldenCoord} (hq : (q, ox, oy) ∈ omegaChildren p) :
    oy = 0 ∧ (fibLabel2EquivProd (psiColor q)).2 = .A ∧
      (((fibLabel2EquivProd (psiColor q)).1 = .A ∧ ox = 0) ∨
        ((fibLabel2EquivProd (psiColor q)).1 = .B ∧ ox = GoldenCoord.phi)) := by
  cases p <;> simp only [psiColor_def] at hp <;> first | contradiction |
    (simp only [omegaChildren_def, List.mem_cons, List.not_mem_nil, or_false] at hq;
     rcases hq with h | h <;> rcases h with ⟨rfl, rfl, rfl⟩ <;>
       simp [psiColor_def])

private lemma child_match_C (p : Proto24) (hp : psiColor p = .C) {q : Proto24}
    {ox oy : GoldenCoord} (hq : (q, ox, oy) ∈ omegaChildren p) :
    ox = 0 ∧ (fibLabel2EquivProd (psiColor q)).1 = .A ∧
      (((fibLabel2EquivProd (psiColor q)).2 = .A ∧ oy = 0) ∨
        ((fibLabel2EquivProd (psiColor q)).2 = .B ∧ oy = GoldenCoord.phi)) := by
  cases p <;> simp only [psiColor_def] at hp <;> first | contradiction |
    (simp only [omegaChildren_def, List.mem_cons, List.not_mem_nil, or_false] at hq;
     rcases hq with h | h <;> rcases h with ⟨rfl, rfl, rfl⟩ <;>
       simp [psiColor_def])

private lemma child_match_D (p : Proto24) (hp : psiColor p = .D) {q : Proto24}
    {ox oy : GoldenCoord} (hq : (q, ox, oy) ∈ omegaChildren p) :
    ox = 0 ∧ oy = 0 ∧ psiColor q = .A := by
  cases p <;> simp only [psiColor_def] at hp <;> first | contradiction |
    (simp only [omegaChildren_def, List.mem_cons, List.not_mem_nil, or_false] at hq;
     rcases hq with ⟨rfl, rfl, rfl⟩; simp [psiColor_def])

private lemma word1_grid_step_A (k : ℕ) (c₁ : FibLabel1) {u : ℕ} {x₀ : GoldenCoord}
    (hmatch : (c₁ = .A ∧ x₀ = 0) ∨ (c₁ = .B ∧ x₀ = GoldenCoord.phi))
    (hu : u < (fibWord1 k c₁).length) (cx : GoldenCoord)
    (hcx : cx = (fibGridOffsets1 k c₁)[u]'(by
      rw [fibGridOffsets1_def, fibGridOffsetsG_length]; omega))
    (l : FibLabel1) (hl : (fibWord1 k c₁)[u]'hu = l) :
    ∃ (hu' : childGridOffset k x₀ + u < (fibWord1 (k + 1) .A).length),
      x₀.mulPhiPow k + cx =
        (fibGridOffsets1 (k + 1) .A)[childGridOffset k x₀ + u]'(by
          rw [fibGridOffsets1_def, fibGridOffsetsG_length]; omega) ∧
      (fibWord1 (k + 1) .A)[childGridOffset k x₀ + u]'hu' = l := by
  rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hu' : childGridOffset k 0 + u < (fibWord1 (k + 1) .A).length := by
      simp only [childGridOffset_zero, zero_add, fibWord1_succ_A, List.length_append]; omega
    refine ⟨hu', ?_, ?_⟩
    · simp only [childGridOffset_zero, zero_add]
      rw [gc_zero_mulPhiPow, gc_zero_add, hcx]
      have happ := fibGridOffsetsG_append_left (fibWord1 k .A) (fibWord1 k .B) (i := u) (by omega)
      simp only [fibGridOffsets1_def]
      refine happ.symm.trans (getElem_list_idx_congr
        (congrArg fibGridOffsetsG (fibWord1_succ_A k).symm) rfl _ _)
    · simp only [childGridOffset_zero, zero_add]
      simp_rw [fibWord1_succ_A]
      rw [List.getElem_append_left hu, hl]
  · have hlenA : (fibWord1 k .A).length = Nat.fib (k + 2) := fibWord1_length_A k
    have hu' : childGridOffset k GoldenCoord.phi + u < (fibWord1 (k + 1) .A).length := by
      simp only [childGridOffset_phi, fibWord1_succ_A, List.length_append, hlenA]; omega
    refine ⟨hu', ?_, ?_⟩
    · simp only [childGridOffset_phi]
      rw [gc_phi_mulPhiPow, hcx]
      have happ := fibGridOffsetsG_append_right (fibWord1 k .A) (fibWord1 k .B) (j := u) (by omega)
      rw [totalWidthG_fibWord1_A] at happ
      simp only [fibGridOffsets1_def]
      refine happ.symm.trans (getElem_list_idx_congr
        (congrArg fibGridOffsetsG (fibWord1_succ_A k).symm) (congrArg (· + u) hlenA) _ _)
    · simp only [childGridOffset_phi]
      simp_rw [fibWord1_succ_A]
      simp only [← hlenA]
      rw [List.getElem_append_right (by omega)]
      simpa [Nat.add_sub_cancel_left] using hl

private lemma word1_grid_step_B (k : ℕ) (u : ℕ) (hu : u < (fibWord1 k .A).length)
    (cx : GoldenCoord)
    (hcx : cx = (fibGridOffsets1 k .A)[u]'(by
      rw [fibGridOffsets1_def, fibGridOffsetsG_length]; omega))
    (l : FibLabel1) (hl : (fibWord1 k .A)[u]'hu = l) :
    ∃ (hu' : childGridOffset k 0 + u < (fibWord1 (k + 1) .B).length),
      (0 : GoldenCoord).mulPhiPow k + cx =
        (fibGridOffsets1 (k + 1) .B)[childGridOffset k 0 + u]'(by
          rw [fibGridOffsets1_def, fibGridOffsetsG_length]; omega) ∧
      (fibWord1 (k + 1) .B)[childGridOffset k 0 + u]'hu' = l := by
  have hu' : childGridOffset k 0 + u < (fibWord1 (k + 1) .B).length := by
    simp only [childGridOffset_zero, zero_add, fibWord1_succ_B]; exact hu
  refine ⟨hu', ?_, ?_⟩
  · simp only [childGridOffset_zero, zero_add]
    rw [gc_zero_mulPhiPow, gc_zero_add, hcx]
    simp only [fibGridOffsets1_def]
    exact getElem_list_idx_congr (congrArg fibGridOffsetsG (fibWord1_succ_B k).symm) rfl _ _
  · simp only [childGridOffset_zero, zero_add]
    simp_rw [fibWord1_succ_B]
    exact hl

private lemma omegaList_grid_spec_aux (k : ℕ) (p : Proto24) (i : ℕ)
    (hi : i < (omegaList k p).length) :
    let e := (omegaList k p)[i]
    let uv := (omegaGridList k p)[i]'((omegaGridList_length k p).symm ▸ hi)
    let c1 := (fibLabel2EquivProd (psiColor p)).1
    let c2 := (fibLabel2EquivProd (psiColor p)).2
    ∃ (hu : uv.1 < gridCols k (psiColor p)) (hv : uv.2 < gridRows k (psiColor p)),
      e.2.1 = (fibGridOffsets1 k c1)[uv.1]'(by
        rw [fibGridOffsets1_def, fibGridOffsetsG_length]; exact Nat.lt_succ_of_lt hu) ∧
      e.2.2 = (fibGridOffsets1 k c2)[uv.2]'(by
        rw [fibGridOffsets1_def, fibGridOffsetsG_length]; exact Nat.lt_succ_of_lt hv) ∧
      (fibWord1 k c1)[uv.1]'hu = (fibLabel2EquivProd (psiColor e.1)).1 ∧
      (fibWord1 k c2)[uv.2]'hv = (fibLabel2EquivProd (psiColor e.1)).2 := by
  induction k generalizing p i with
  | zero =>
    have hi0 : i = 0 := by
      simp only [omegaList_zero, List.length_singleton, Nat.lt_one_iff] at hi; exact hi
    subst hi0
    refine ⟨by simp [omegaGridList_zero, gridCols_pos],
      by simp [omegaGridList_zero, gridRows_pos], ?_, ?_, ?_, ?_⟩
    · simp [omegaList_zero, omegaGridList_zero, fibGridOffsets1_def]
    · simp [omegaList_zero, omegaGridList_zero, fibGridOffsets1_def]
    · cases hp : psiColor p <;> simp [hp, omegaList_zero, omegaGridList_zero]
    · cases hp : psiColor p <;> simp [hp, omegaList_zero, omegaGridList_zero]
  | succ k ih =>
    let F : Proto24 × GoldenCoord × GoldenCoord → List (Proto24 × GoldenCoord × GoldenCoord) :=
      fun c ↦ (omegaList k c.1).map fun y ↦
        (y.1, c.2.1.mulPhiPow k + y.2.1, c.2.2.mulPhiPow k + y.2.2)
    let G : Proto24 × GoldenCoord × GoldenCoord → List (ℕ × ℕ) :=
      fun c ↦ (omegaGridList k c.1).map fun uv ↦
        (childGridOffset k c.2.1 + uv.1, childGridOffset k c.2.2 + uv.2)
    have hlen : ∀ c ∈ omegaChildren p, (F c).length = (G c).length := by
      intro c _; simp [F, G, omegaGridList_length]
    have hiF : i < ((omegaChildren p).flatMap F).length := by simpa [omegaList_succ, F] using hi
    have hiG_len : i < (omegaGridList (k + 1) p).length :=
      (omegaGridList_length (k + 1) p).symm ▸ hi
    have hiG : i < ((omegaChildren p).flatMap G).length := by
      simpa [omegaGridList_succ, G] using hiG_len
    obtain ⟨c, hc, j, hj, hFeq, hGeq⟩ :=
      exists_flatMap_getElem (omegaChildren p) F G hlen i hiF hiG
    have hj_len : j < (omegaList k c.1).length := by simpa [F] using hj
    obtain ⟨hu_sub, hv_sub, hox_sub, hoy_sub, hwx_sub, hwy_sub⟩ := ih c.1 j hj_len
    have heq_e : (omegaList (k + 1) p)[i] = (F c)[j]'hj := by
      simp only [omegaList_succ]; exact hFeq
    have heq_uv : (omegaGridList (k + 1) p)[i]'hiG_len =
        (G c)[j]'(hlen c hc ▸ hj) := hGeq
    simp only [heq_e, heq_uv, F, G, List.getElem_map]
    rcases c with ⟨q, ox, oy⟩
    dsimp only at hc hj_len hu_sub hv_sub hox_sub hoy_sub hwx_sub hwy_sub ⊢
    cases hp : psiColor p
    · have hmx := child_match_x_A p hp hc
      have hmy := child_match_y_A p hp hc
      obtain ⟨hu', hox', hwx'⟩ := word1_grid_step_A k _ hmx hu_sub _ hox_sub _ hwx_sub
      obtain ⟨hv', hoy', hwy'⟩ := word1_grid_step_A k _ hmy hv_sub _ hoy_sub _ hwy_sub
      simp only [fibLabel2EquivProd_A, gridCols, gridRows]
      exact ⟨hu', hv', hox', hoy', hwx', hwy'⟩
    · obtain ⟨rfl, hcy, hmx⟩ := child_match_B p hp hc
      obtain ⟨hu', hox', hwx'⟩ := word1_grid_step_A k _ hmx hu_sub _ hox_sub _ hwx_sub
      obtain ⟨hv', hoy', hwy'⟩ :=
        word1_grid_step_B k _ (by simpa [gridRows, hcy] using hv_sub) _
          (by simpa [hcy] using hoy_sub) _ (by simpa [hcy] using hwy_sub)
      simp only [fibLabel2EquivProd_B, gridCols, gridRows]
      exact ⟨hu', hv', hox', hoy', hwx', hwy'⟩
    · obtain ⟨rfl, hcx, hmy⟩ := child_match_C p hp hc
      obtain ⟨hu', hox', hwx'⟩ :=
        word1_grid_step_B k _ (by simpa [gridCols, hcx] using hu_sub) _
          (by simpa [hcx] using hox_sub) _ (by simpa [hcx] using hwx_sub)
      obtain ⟨hv', hoy', hwy'⟩ := word1_grid_step_A k _ hmy hv_sub _ hoy_sub _ hwy_sub
      simp only [fibLabel2EquivProd_C, gridCols, gridRows]
      exact ⟨hu', hv', hox', hoy', hwx', hwy'⟩
    · obtain ⟨rfl, rfl, hqA⟩ := child_match_D p hp hc
      obtain ⟨hu', hox', hwx'⟩ :=
        word1_grid_step_B k _ (by simpa [gridCols, hqA] using hu_sub) _
          (by simpa [hqA] using hox_sub) _ (by simpa [hqA] using hwx_sub)
      obtain ⟨hv', hoy', hwy'⟩ :=
        word1_grid_step_B k _ (by simpa [gridRows, hqA] using hv_sub) _
          (by simpa [hqA] using hoy_sub) _ (by simpa [hqA] using hwy_sub)
      simp only [fibLabel2EquivProd_D, gridCols, gridRows]
      exact ⟨hu', hv', hox', hoy', hwx', hwy'⟩

theorem omegaGridList_fst_lt (k : ℕ) (p : Proto24) {i : ℕ} (hi : i < (omegaList k p).length) :
    ((omegaGridList k p)[i]'((omegaGridList_length k p).symm ▸ hi)).1 < gridCols k (psiColor p) :=
  (omegaList_grid_spec_aux k p i hi).1

theorem omegaGridList_snd_lt (k : ℕ) (p : Proto24) {i : ℕ} (hi : i < (omegaList k p).length) :
    ((omegaGridList k p)[i]'((omegaGridList_length k p).symm ▸ hi)).2 < gridRows k (psiColor p) :=
  (omegaList_grid_spec_aux k p i hi).2.1

theorem omegaList_grid_ox (k : ℕ) (p : Proto24) {i : ℕ} (hi : i < (omegaList k p).length) :
    (omegaList k p)[i].2.1 =
      (fibGridOffsets1 k (fibLabel2EquivProd (psiColor p)).1)[
        ((omegaGridList k p)[i]'((omegaGridList_length k p).symm ▸ hi)).1]'(by
          rw [fibGridOffsets1_def, fibGridOffsetsG_length]
          exact Nat.lt_succ_of_lt (omegaGridList_fst_lt k p hi)) :=
  (omegaList_grid_spec_aux k p i hi).2.2.1

theorem omegaList_grid_oy (k : ℕ) (p : Proto24) {i : ℕ} (hi : i < (omegaList k p).length) :
    (omegaList k p)[i].2.2 =
      (fibGridOffsets1 k (fibLabel2EquivProd (psiColor p)).2)[
        ((omegaGridList k p)[i]'((omegaGridList_length k p).symm ▸ hi)).2]'(by
          rw [fibGridOffsets1_def, fibGridOffsetsG_length]
          exact Nat.lt_succ_of_lt (omegaGridList_snd_lt k p hi)) :=
  (omegaList_grid_spec_aux k p i hi).2.2.2.1

/-- Support of `tileOfEntry (omegaList k p)[i]` equals the exact Fibonacci grid cell
`[x_u, x_{u+1}] × [y_v, y_{v+1}]`. -/
theorem tileOfEntry_support_grid (k : ℕ) (p : Proto24) {i : ℕ} (hi : i < (omegaList k p).length) :
    let u := ((omegaGridList k p)[i]'((omegaGridList_length k p).symm ▸ hi)).1
    let v := ((omegaGridList k p)[i]'((omegaGridList_length k p).symm ▸ hi)).2
    let c1 := (fibLabel2EquivProd (psiColor p)).1
    let c2 := (fibLabel2EquivProd (psiColor p)).2
    have hu : u + 1 < (fibGridOffsets1 k c1).length := by
      rw [fibGridOffsets1_def, fibGridOffsetsG_length]
      exact Nat.succ_lt_succ (by simpa [gridCols] using omegaGridList_fst_lt k p hi)
    have hv : v + 1 < (fibGridOffsets1 k c2).length := by
      rw [fibGridOffsets1_def, fibGridOffsetsG_length]
      exact Nat.succ_lt_succ (by simpa [gridRows] using omegaGridList_snd_lt k p hi)
    (tileOfEntry (omegaList k p)[i]).support =
      boxSet
        (vec2 ((fibGridOffsets1 k c1)[u]'(by omega)).toReal
          ((fibGridOffsets1 k c2)[v]'(by omega)).toReal)
        (vec2 ((fibGridOffsets1 k c1)[u + 1]'hu).toReal
          ((fibGridOffsets1 k c2)[v + 1]'hv).toReal) := by
  obtain ⟨hu_spec, hv_spec, hox, hoy, hwx, hwy⟩ := omegaList_grid_spec_aux k p i hi
  dsimp only
  set u := ((omegaGridList k p)[i]'((omegaGridList_length k p).symm ▸ hi)).1
  set v := ((omegaGridList k p)[i]'((omegaGridList_length k p).symm ▸ hi)).2
  set c1 := (fibLabel2EquivProd (psiColor p)).1
  set c2 := (fibLabel2EquivProd (psiColor p)).2
  have hu' : u < (fibWord1 k c1).length := by simpa [gridCols] using hu_spec
  have hv' : v < (fibWord1 k c2).length := by simpa [gridRows] using hv_spec
  rw [tileOfEntry_def, protoTile_translate_support, hox, hoy,
    fibWidth2G_toReal_eq_fibWidth1, fibHeight2G_toReal_eq_fibWidth1, ← hwx, ← hwy]
  have hx_succ := fibGridOffsetsG_succ (fibWord1 k c1) u hu'
  have hy_succ := fibGridOffsetsG_succ (fibWord1 k c2) v hv'
  have hxw : ((fibGridOffsets1 k c1)[u]'(by
      rw [fibGridOffsets1_def, fibGridOffsetsG_length]; omega)).toReal +
      fibWidth1 (fibWord1 k c1)[u] =
      ((fibGridOffsets1 k c1)[u + 1]'(by
        rw [fibGridOffsets1_def, fibGridOffsetsG_length]; omega)).toReal := by
    have hx' : (fibGridOffsets1 k c1)[u + 1]'(by
        rw [fibGridOffsets1_def, fibGridOffsetsG_length]; omega) =
        (fibGridOffsets1 k c1)[u]'(by
          rw [fibGridOffsets1_def, fibGridOffsetsG_length]; omega) +
          fibWidth1G (fibWord1 k c1)[u] := by
      simpa only [fibGridOffsets1_def] using hx_succ
    rw [hx', GoldenCoord.toReal_add]
    cases (fibWord1 k c1)[u] <;> simp
  have hyw : ((fibGridOffsets1 k c2)[v]'(by
      rw [fibGridOffsets1_def, fibGridOffsetsG_length]; omega)).toReal +
      fibWidth1 (fibWord1 k c2)[v] =
      ((fibGridOffsets1 k c2)[v + 1]'(by
        rw [fibGridOffsets1_def, fibGridOffsetsG_length]; omega)).toReal := by
    have hy' : (fibGridOffsets1 k c2)[v + 1]'(by
        rw [fibGridOffsets1_def, fibGridOffsetsG_length]; omega) =
        (fibGridOffsets1 k c2)[v]'(by
          rw [fibGridOffsets1_def, fibGridOffsetsG_length]; omega) +
          fibWidth1G (fibWord1 k c2)[v] := by
      simpa only [fibGridOffsets1_def] using hy_succ
    rw [hy', GoldenCoord.toReal_add]
    cases (fibWord1 k c2)[v] <;> simp
  exact congrArg (boxSet _) (congrArg₂ vec2 hxw hyw)

/-! ### 2. Hamiltonian grid bijection, `Nodup`, card, and Remark order -/

private lemma omegaChildren_has_A (p : Proto24) (hp : psiColor p = .A) :
    (∃ q, (q, 0, 0) ∈ omegaChildren p ∧ psiColor q = .A) ∧
      (∃ q, (q, 0, GoldenCoord.phi) ∈ omegaChildren p ∧ psiColor q = .B) ∧
      (∃ q, (q, GoldenCoord.phi, 0) ∈ omegaChildren p ∧ psiColor q = .C) ∧
      (∃ q, (q, GoldenCoord.phi, GoldenCoord.phi) ∈ omegaChildren p ∧ psiColor q = .D) := by
  cases p <;> simp only [psiColor_def] at hp <;> first | contradiction |
    (simp [omegaChildren_def, psiColor_def, gc_phi_ne_zero, gc_phi_ne_zero.symm])

private lemma omegaChildren_has_B (p : Proto24) (hp : psiColor p = .B) :
    (∃ q, (q, 0, 0) ∈ omegaChildren p ∧ psiColor q = .A) ∧
      (∃ q, (q, GoldenCoord.phi, 0) ∈ omegaChildren p ∧ psiColor q = .C) := by
  cases p <;> simp only [psiColor_def] at hp <;> first | contradiction |
    (simp [omegaChildren_def, psiColor_def, gc_phi_ne_zero, gc_phi_ne_zero.symm])

private lemma omegaChildren_has_C (p : Proto24) (hp : psiColor p = .C) :
    (∃ q, (q, 0, 0) ∈ omegaChildren p ∧ psiColor q = .A) ∧
      (∃ q, (q, 0, GoldenCoord.phi) ∈ omegaChildren p ∧ psiColor q = .B) := by
  cases p <;> simp only [psiColor_def] at hp <;> first | contradiction |
    (simp [omegaChildren_def, psiColor_def, gc_phi_ne_zero, gc_phi_ne_zero.symm])

private lemma omegaChildren_has_D (p : Proto24) (hp : psiColor p = .D) :
    ∃ q, (q, 0, 0) ∈ omegaChildren p ∧ psiColor q = .A := by
  cases p <;> simp only [psiColor_def] at hp <;> first | contradiction |
    (simp [omegaChildren_def, psiColor_def])

/-- Every grid cell `(u, v)` with `u < gridCols k (psiColor p)` and `v < gridRows k (psiColor p)`
is visited by `omegaGridList k p`. -/
theorem mem_omegaGridList_iff (k : ℕ) (p : Proto24) (u v : ℕ) :
    (u, v) ∈ omegaGridList k p ↔ u < gridCols k (psiColor p) ∧ v < gridRows k (psiColor p) := by
  constructor
  · intro huv
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp huv
    have hi' : i < (omegaList k p).length := omegaGridList_length k p ▸ hi
    have heq' : (omegaGridList k p)[i]'((omegaGridList_length k p).symm ▸ hi') = (u, v) := heq
    have hf := omegaGridList_fst_lt k p hi'
    have hs := omegaGridList_snd_lt k p hi'
    rw [heq'] at hf hs
    exact ⟨hf, hs⟩
  · rintro ⟨hu, hv⟩
    induction k generalizing p u v with
    | zero =>
      have h1 : gridCols 0 (psiColor p) = 1 := by cases psiColor p <;> simp
      have h2 : gridRows 0 (psiColor p) = 1 := by cases psiColor p <;> simp
      have hu0 : u = 0 := by omega
      have hv0 : v = 0 := by omega
      subst hu0; subst hv0; simp [omegaGridList_zero]
    | succ k ih =>
      have hfib : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
      rw [omegaGridList_succ, List.mem_flatMap]
      cases hp : psiColor p
      · simp only [hp, gridCols_A, gridRows_A, hfib] at hu hv
        obtain ⟨⟨qA, hmA, hcA⟩, ⟨qB, hmB, hcB⟩, ⟨qC, hmC, hcC⟩, ⟨qD, hmD, hcD⟩⟩ :=
          omegaChildren_has_A p hp
        by_cases hux : u < Nat.fib (k + 2) <;> by_cases hvy : v < Nat.fib (k + 2)
        · refine ⟨(qA, 0, 0), hmA, List.mem_map.mpr ⟨(u, v),
            ih qA u v (by simpa [hcA, gridCols_A] using hux)
              (by simpa [hcA, gridRows_A] using hvy), by simp⟩⟩
        · refine ⟨(qB, 0, GoldenCoord.phi), hmB, List.mem_map.mpr ⟨(u, v - Nat.fib (k + 2)),
            ih qB u (v - Nat.fib (k + 2)) (by simpa [hcB, gridCols_B] using hux)
              (by simp only [hcB, gridRows_B]; omega), ?_⟩⟩
          ext <;> simp; omega
        · refine ⟨(qC, GoldenCoord.phi, 0), hmC, List.mem_map.mpr ⟨(u - Nat.fib (k + 2), v),
            ih qC (u - Nat.fib (k + 2)) v (by simp only [hcC, gridCols_C]; omega)
              (by simpa [hcC, gridRows_C] using hvy), ?_⟩⟩
          ext <;> simp; omega
        · refine ⟨(qD, GoldenCoord.phi, GoldenCoord.phi), hmD,
            List.mem_map.mpr ⟨(u - Nat.fib (k + 2), v - Nat.fib (k + 2)),
              ih qD (u - Nat.fib (k + 2)) (v - Nat.fib (k + 2))
                (by simp only [hcD, gridCols_D]; omega)
                (by simp only [hcD, gridRows_D]; omega), ?_⟩⟩
          ext <;> simp <;> omega
      · simp only [hp, gridCols_B, gridRows_B, hfib] at hu hv
        obtain ⟨⟨qA, hmA, hcA⟩, ⟨qC, hmC, hcC⟩⟩ := omegaChildren_has_B p hp
        by_cases hux : u < Nat.fib (k + 2)
        · refine ⟨(qA, 0, 0), hmA, List.mem_map.mpr ⟨(u, v),
            ih qA u v (by simpa [hcA, gridCols_A] using hux)
              (by simpa [hcA, gridRows_A] using hv), by simp⟩⟩
        · refine ⟨(qC, GoldenCoord.phi, 0), hmC, List.mem_map.mpr ⟨(u - Nat.fib (k + 2), v),
            ih qC (u - Nat.fib (k + 2)) v (by simp only [hcC, gridCols_C]; omega)
              (by simpa [hcC, gridRows_C] using hv), ?_⟩⟩
          ext <;> simp; omega
      · simp only [hp, gridCols_C, gridRows_C, hfib] at hu hv
        obtain ⟨⟨qA, hmA, hcA⟩, ⟨qB, hmB, hcB⟩⟩ := omegaChildren_has_C p hp
        by_cases hvy : v < Nat.fib (k + 2)
        · refine ⟨(qA, 0, 0), hmA, List.mem_map.mpr ⟨(u, v),
            ih qA u v (by simpa [hcA, gridCols_A] using hu)
              (by simpa [hcA, gridRows_A] using hvy), by simp⟩⟩
        · refine ⟨(qB, 0, GoldenCoord.phi), hmB, List.mem_map.mpr ⟨(u, v - Nat.fib (k + 2)),
            ih qB u (v - Nat.fib (k + 2)) (by simpa [hcB, gridCols_B] using hu)
              (by simp only [hcB, gridRows_B]; omega), ?_⟩⟩
          ext <;> simp; omega
      · simp only [hp, gridCols_D, gridRows_D] at hu hv
        obtain ⟨qA, hmA, hcA⟩ := omegaChildren_has_D p hp
        refine ⟨(qA, 0, 0), hmA, List.mem_map.mpr ⟨(u, v),
          ih qA u v (by simpa [hcA, gridCols_A] using hu)
            (by simpa [hcA, gridRows_A] using hv), by simp⟩⟩

/-- Grid-cell coordinate `(u_i, v_i)` of the `i`-th tile in `ω^k(p)`. -/
def gridCoord (k : ℕ) (p : Proto24) (i : Fin (omegaList k p).length) :
    Fin (gridCols k (psiColor p)) × Fin (gridRows k (psiColor p)) :=
  (⟨((omegaGridList k p)[i.1]'((omegaGridList_length k p).symm ▸ i.2)).1,
    omegaGridList_fst_lt k p i.2⟩,
   ⟨((omegaGridList k p)[i.1]'((omegaGridList_length k p).symm ▸ i.2)).2,
    omegaGridList_snd_lt k p i.2⟩)

theorem gridCoord_fst (k : ℕ) (p : Proto24) (i : Fin (omegaList k p).length) :
    (gridCoord k p i).1.1 =
      ((omegaGridList k p)[i.1]'((omegaGridList_length k p).symm ▸ i.2)).1 := by rfl

theorem gridCoord_snd (k : ℕ) (p : Proto24) (i : Fin (omegaList k p).length) :
    (gridCoord k p i).2.1 =
      ((omegaGridList k p)[i.1]'((omegaGridList_length k p).symm ▸ i.2)).2 := by rfl

/-- `gridCoord k p` is a bijection between traversal indices and grid cells. -/
theorem gridCoord_bijective (k : ℕ) (p : Proto24) : Function.Bijective (gridCoord k p) := by
  refine (Fintype.bijective_iff_surjective_and_card (gridCoord k p)).mpr ⟨?_, ?_⟩
  · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp ((mem_omegaGridList_iff k p u v).mpr ⟨hu, hv⟩)
    refine ⟨⟨i, omegaGridList_length k p ▸ hi⟩, ?_⟩
    exact Prod.ext (Fin.ext (by simp [gridCoord, heq])) (Fin.ext (by simp [gridCoord, heq]))
  · simp [omegaList_length]

/-- Hamiltonian grid bijection
`Fin (Nat.fib (k + 2) ^ 2) ≃ Fin (Nat.fib (k + 2)) × Fin (Nat.fib (k + 2))` for any `A`-tile. -/
noncomputable def gridCoordEquiv (k : ℕ) (p : Proto24) (hp : psiColor p = .A) :
    Fin (Nat.fib (k + 2) ^ 2) ≃ Fin (Nat.fib (k + 2)) × Fin (Nat.fib (k + 2)) :=
  (Fin.castOrderIso (omegaList_length_A hp k).symm).toEquiv.trans
    ((Equiv.ofBijective (gridCoord k p) (gridCoord_bijective k p)).trans
      (Equiv.prodCongr (Fin.castOrderIso (by simp [hp])).toEquiv
        (Fin.castOrderIso (by simp [hp])).toEquiv))

/-- The mapped tile list `(omegaList k p).map tileOfEntry` has no duplicate tiles. -/
theorem omegaList_tiles_nodup (k : ℕ) (p : Proto24) :
    ((omegaList k p).map tileOfEntry).Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro i j heq
  have hi : i.1 < (omegaList k p).length := by simpa using i.2
  have hj : j.1 < (omegaList k p).length := by simpa using j.2
  have hsupp := congrArg EuclideanTile.support heq
  simp only [List.getElem_map] at hsupp
  rw [tileOfEntry_support_grid k p hi, tileOfEntry_support_grid k p hj] at hsupp
  set ui := ((omegaGridList k p)[i.1]'((omegaGridList_length k p).symm ▸ hi)).1
  set vi := ((omegaGridList k p)[i.1]'((omegaGridList_length k p).symm ▸ hi)).2
  set uj := ((omegaGridList k p)[j.1]'((omegaGridList_length k p).symm ▸ hj)).1
  set vj := ((omegaGridList k p)[j.1]'((omegaGridList_length k p).symm ▸ hj)).2
  set c1 := (fibLabel2EquivProd (psiColor p)).1
  set c2 := (fibLabel2EquivProd (psiColor p)).2
  have hui : ui + 1 < (fibGridOffsets1 k c1).length := by
    rw [fibGridOffsets1_def, fibGridOffsetsG_length]
    exact Nat.succ_lt_succ (by simpa [gridCols] using omegaGridList_fst_lt k p hi)
  have hvi : vi + 1 < (fibGridOffsets1 k c2).length := by
    rw [fibGridOffsets1_def, fibGridOffsetsG_length]
    exact Nat.succ_lt_succ (by simpa [gridRows] using omegaGridList_snd_lt k p hi)
  have huj : uj + 1 < (fibGridOffsets1 k c1).length := by
    rw [fibGridOffsets1_def, fibGridOffsetsG_length]
    exact Nat.succ_lt_succ (by simpa [gridCols] using omegaGridList_fst_lt k p hj)
  have hvj : vj + 1 < (fibGridOffsets1 k c2).length := by
    rw [fibGridOffsets1_def, fibGridOffsetsG_length]
    exact Nat.succ_lt_succ (by simpa [gridRows] using omegaGridList_snd_lt k p hj)
  have hlt_xi : ((fibGridOffsets1 k c1)[ui]'(by omega)).toReal <
      ((fibGridOffsets1 k c1)[ui + 1]'hui).toReal := by
    simpa only [fibGridOffsets1_def] using
      fibGridOffsetsG_strictMono (fibWord1 k c1) (by simpa [fibGridOffsets1_def] using hui)
        (Nat.lt_succ_self _)
  have hlt_yi : ((fibGridOffsets1 k c2)[vi]'(by omega)).toReal <
      ((fibGridOffsets1 k c2)[vi + 1]'hvi).toReal := by
    simpa only [fibGridOffsets1_def] using
      fibGridOffsetsG_strictMono (fibWord1 k c2) (by simpa [fibGridOffsets1_def] using hvi)
        (Nat.lt_succ_self _)
  have hlt_xj : ((fibGridOffsets1 k c1)[uj]'(by omega)).toReal <
      ((fibGridOffsets1 k c1)[uj + 1]'huj).toReal := by
    simpa only [fibGridOffsets1_def] using
      fibGridOffsetsG_strictMono (fibWord1 k c1) (by simpa [fibGridOffsets1_def] using huj)
        (Nat.lt_succ_self _)
  have hlt_yj : ((fibGridOffsets1 k c2)[vj]'(by omega)).toReal <
      ((fibGridOffsets1 k c2)[vj + 1]'hvj).toReal := by
    simpa only [fibGridOffsets1_def] using
      fibGridOffsetsG_strictMono (fibWord1 k c2) (by simpa [fibGridOffsets1_def] using hvj)
        (Nat.lt_succ_self _)
  have hpi : pt2 ((fibGridOffsets1 k c1)[ui]'(by omega)).toReal
      ((fibGridOffsets1 k c2)[vi]'(by omega)).toReal ∈
      boxSet (vec2 ((fibGridOffsets1 k c1)[uj]'(by omega)).toReal
        ((fibGridOffsets1 k c2)[vj]'(by omega)).toReal)
        (vec2 ((fibGridOffsets1 k c1)[uj + 1]'huj).toReal
        ((fibGridOffsets1 k c2)[vj + 1]'hvj).toReal) := by
    rw [← hsupp, mem_boxSet_vec2_iff, pt2_apply_zero, pt2_apply_one]
    exact ⟨le_rfl, hlt_xi.le, le_rfl, hlt_yi.le⟩
  have hpj : pt2 ((fibGridOffsets1 k c1)[uj]'(by omega)).toReal
      ((fibGridOffsets1 k c2)[vj]'(by omega)).toReal ∈
      boxSet (vec2 ((fibGridOffsets1 k c1)[ui]'(by omega)).toReal
        ((fibGridOffsets1 k c2)[vi]'(by omega)).toReal)
        (vec2 ((fibGridOffsets1 k c1)[ui + 1]'hui).toReal
        ((fibGridOffsets1 k c2)[vi + 1]'hvi).toReal) := by
    rw [hsupp, mem_boxSet_vec2_iff, pt2_apply_zero, pt2_apply_one]
    exact ⟨le_rfl, hlt_xj.le, le_rfl, hlt_yj.le⟩
  rw [mem_boxSet_vec2_iff, pt2_apply_zero, pt2_apply_one] at hpi hpj
  have hx_eq : ((fibGridOffsets1 k c1)[ui]'(by omega)).toReal =
      ((fibGridOffsets1 k c1)[uj]'(by omega)).toReal := le_antisymm hpj.1 hpi.1
  have hy_eq : ((fibGridOffsets1 k c2)[vi]'(by omega)).toReal =
      ((fibGridOffsets1 k c2)[vj]'(by omega)).toReal := le_antisymm hpj.2.2.1 hpi.2.2.1
  have hu_eq : ui = uj := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact absurd hx_eq (ne_of_lt (by
        simpa only [fibGridOffsets1_def] using
          fibGridOffsetsG_strictMono (fibWord1 k c1) (by rw [← fibGridOffsets1_def]; omega) hlt))
    · exact absurd hx_eq.symm (ne_of_lt (by
        simpa only [fibGridOffsets1_def] using
          fibGridOffsetsG_strictMono (fibWord1 k c1) (by rw [← fibGridOffsets1_def]; omega) hlt))
  have hv_eq : vi = vj := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact absurd hy_eq (ne_of_lt (by
        simpa only [fibGridOffsets1_def] using
          fibGridOffsetsG_strictMono (fibWord1 k c2) (by rw [← fibGridOffsets1_def]; omega) hlt))
    · exact absurd hy_eq.symm (ne_of_lt (by
        simpa only [fibGridOffsets1_def] using
          fibGridOffsetsG_strictMono (fibWord1 k c2) (by rw [← fibGridOffsets1_def]; omega) hlt))
  have hgc : gridCoord k p ⟨i.1, hi⟩ = gridCoord k p ⟨j.1, hj⟩ := by
    exact Prod.ext (Fin.ext (by simp [gridCoord, ui, uj, hu_eq]))
      (Fin.ext (by simp [gridCoord, vi, vj, hv_eq]))
  have hij := (gridCoord_bijective k p).1 hgc
  exact Fin.ext (congrArg (Fin.val : Fin (omegaList k p).length → ℕ) hij)

/-- Exact tile count of `(omegaSub.supertilePatch k (protoTile p)).tiles`. -/
theorem supertilePatch_card (k : ℕ) (p : Proto24) :
    (omegaSub.supertilePatch k (protoTile p)).tiles.card =
      gridCols k (psiColor p) * gridRows k (psiColor p) := by
  classical
  rw [← omegaList_toFinset_tiles k p, List.toFinset_card_of_nodup (omegaList_tiles_nodup k p),
    List.length_map, omegaList_length]

theorem supertilePatch_card_A (k : ℕ) {p : Proto24} (hp : psiColor p = .A) :
    (omegaSub.supertilePatch k (protoTile p)).tiles.card = Nat.fib (k + 2) ^ 2 := by
  rw [supertilePatch_card, hp, gridCols_A, gridRows_A, sq]

/-- Remark (`main.tex:2709-2718`): in `ω(A₁⁺)`, the decoration traversal induces the strict total
order `A₄⁻ ≲ B₁⁺ ≲ D₄⁺ ≲ C₁⁻`. -/
theorem supertileOrder_A1p_example :
    ∃ t₁ t₂ t₃ t₄ : ↥(omegaSub.supertilePatch 1 (protoTile .A1p)).tiles,
      t₁.1.label = .A4m ∧ t₂.1.label = .B1p ∧ t₃.1.label = .D4p ∧ t₄.1.label = .C1m ∧
      (supertileOrder 1 .A1p).lt t₁ t₂ ∧
      (supertileOrder 1 .A1p).lt t₂ t₃ ∧
      (supertileOrder 1 .A1p).lt t₃ t₄ := by
  have hlist : omegaList 1 .A1p =
      [(.A4m, 0, 0), (.B1p, 0, GoldenCoord.phi),
       (.D4p, GoldenCoord.phi, GoldenCoord.phi), (.C1m, GoldenCoord.phi, 0)] := by
    simp only [omegaList_succ, omegaList_zero, omegaChildren_def, List.flatMap_cons,
      List.flatMap_nil, List.map_cons, List.map_nil, GoldenCoord.mulPhiPow_zero, gc_add_zero,
      List.cons_append, List.nil_append]
  have hmem : ∀ x ∈ omegaList 1 .A1p,
      tileOfEntry x ∈ (omegaSub.supertilePatch 1 (protoTile .A1p)).tiles :=
    fun x hx ↦ (mem_omegaList_tiles_iff 1 .A1p _).mp (List.mem_map.mpr ⟨x, hx, rfl⟩)
  let t₁ : ↥(omegaSub.supertilePatch 1 (protoTile .A1p)).tiles :=
    ⟨tileOfEntry (.A4m, 0, 0), hmem _ (by rw [hlist]; simp)⟩
  let t₂ : ↥(omegaSub.supertilePatch 1 (protoTile .A1p)).tiles :=
    ⟨tileOfEntry (.B1p, 0, GoldenCoord.phi), hmem _ (by rw [hlist]; simp)⟩
  let t₃ : ↥(omegaSub.supertilePatch 1 (protoTile .A1p)).tiles :=
    ⟨tileOfEntry (.D4p, GoldenCoord.phi, GoldenCoord.phi), hmem _ (by rw [hlist]; simp)⟩
  let t₄ : ↥(omegaSub.supertilePatch 1 (protoTile .A1p)).tiles :=
    ⟨tileOfEntry (.C1m, GoldenCoord.phi, 0), hmem _ (by rw [hlist]; simp)⟩
  have hnodup := omegaList_tiles_nodup 1 .A1p
  have hmap : (omegaList 1 .A1p).map tileOfEntry = [t₁.1, t₂.1, t₃.1, t₄.1] := by
    rw [hlist]; rfl
  have hidx1 : supertileIdx 1 .A1p t₁ = 0 :=
    supertileIdx_getElem 1 .A1p hnodup (i := 0) (by rw [hmap]; simp) t₁ (by simp [hmap])
  have hidx2 : supertileIdx 1 .A1p t₂ = 1 :=
    supertileIdx_getElem 1 .A1p hnodup (i := 1) (by rw [hmap]; simp) t₂ (by simp [hmap])
  have hidx3 : supertileIdx 1 .A1p t₃ = 2 :=
    supertileIdx_getElem 1 .A1p hnodup (i := 2) (by rw [hmap]; simp) t₃ (by simp [hmap])
  have hidx4 : supertileIdx 1 .A1p t₄ = 3 :=
    supertileIdx_getElem 1 .A1p hnodup (i := 3) (by rw [hmap]; simp) t₄ (by simp [hmap])
  refine ⟨t₁, t₂, t₃, t₄, by simp [t₁, tileOfEntry_def], by simp [t₂, tileOfEntry_def],
    by simp [t₃, tileOfEntry_def], by simp [t₄, tileOfEntry_def], ?_, ?_, ?_⟩
  · rw [supertileOrder_lt_iff, hidx1, hidx2]; omega
  · rw [supertileOrder_lt_iff, hidx2, hidx3]; omega
  · rw [supertileOrder_lt_iff, hidx3, hidx4]; omega

end Papers.arxiv_2406_05583
