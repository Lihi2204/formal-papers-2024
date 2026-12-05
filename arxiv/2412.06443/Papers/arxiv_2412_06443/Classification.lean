module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Olimov Umrbek, "Description of fixed points of an infinite dimensional operator",
arXiv:2412.06443 (v1), https://arxiv.org/abs/2412.06443. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2412_06443.OffDiagonal

import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Classification of Fixed Points: Lemma 4, Theorem 1, and Errata Witnesses (`arXiv:2412.06443`)

Formalization of Lemma 4 (complete fixed-point description of the two-dimensional operator `W`
on all seven parameter regions `A_{i,j}`) and Theorem 1 (complete fixed-point description of the
infinite-dimensional operator `F` on `l¹₊` when `L₁ = L₂ = L`), together with:
- Concrete intended-domain non-vacuity witnesses (`PosL1` parameter sequences with `L₁ = L₂ = L`
  realizing the maximal seven-fixed-point regime `A_{3,4}` directly inside Theorem 1), and
- Compiling Lean counterexamples verifying every discrepancy documented in
  `README.md#formalization-notes`.

## Main declarations

- `twoDimFixSet`: the full fixed-point set `{z ∈ PosQuad | twoDimOperator θ L L z = z}` of `W`.
- `infFixSet`: the full fixed-point set `{x : PosL1 | infOperator hθ lam x = x}` of `F`.
- `lemma4_regionA10`, `lemma4_regionA12`, `lemma4_regionA22`, `lemma4_regionA14`,
  `lemma4_regionA32`, `lemma4_regionA24`, `lemma4_regionA34`: all seven cases of Lemma 4,
  establishing exact fixed-point sets and strict distinctness (1, 3, 4, 5, 5, 6, and 7 fixed
  points, respectively).
- `theorem1_regionA10`, `theorem1_regionA12`, `theorem1_regionA22`, `theorem1_regionA14`,
  `theorem1_regionA32`, `theorem1_regionA24`, `theorem1_regionA34`: all seven cases of Theorem 1,
  establishing the exact fixed-point set `Fix(F)` in `PosL1` with explicit coordinates
  `P₁, ..., P₇` and pairwise distinctness.
- `geometricPosL1`, `witness_regionA34_seven_fixed_points`,
  `witness_infOperator_seven_fixed_points`: concrete intended-domain family of parameter sequences
  `λ ∈ l¹₊` with `L₁ = L₂ = L` and direct instantiation of Theorem 1 on `A_{3,4}` at `θ = 22.5`,
  `L = 157`.
- `erratum1_printed_x1_x2_not_fixed`, `erratum2_endpoint_two_diag_fixed_points`,
  `erratum3_parabola_boundary_mem_regionA12`: machine-checked counterexamples on genuine carriers
  for the three discrepancies in `README.md#formalization-notes`.

## Source correspondence

- Section 3, Lemma 4 (items 1–7): `lemma4_regionA10`–`lemma4_regionA34`.
- Section 3, Theorem 1 (cases `A_{1,0}`–`A_{3,4}`): `theorem1_regionA10`–`theorem1_regionA34`.
-/

open Set

namespace Papers.arxiv_2412_06443

public section

/-- The set of all positive fixed points of the symmetric two-dimensional operator `W`
in `PosQuad`. -/
def twoDimFixSet (θ L : ℝ) : Set (ℝ × ℝ) :=
  { z : ℝ × ℝ | z ∈ PosQuad ∧ twoDimOperator θ L L z = z }

@[simp, grind =]
theorem mem_twoDimFixSet_iff {θ L : ℝ} {z : ℝ × ℝ} :
    z ∈ twoDimFixSet θ L ↔ z ∈ PosQuad ∧ twoDimOperator θ L L z = z := by
  rfl

/-- The set of all fixed points of the infinite-dimensional operator `F` in `PosL1`. -/
def infFixSet {θ : ℝ} (hθ : 0 < θ) (lam : PosL1) : Set PosL1 :=
  { x : PosL1 | infOperator hθ lam x = x }

@[simp, grind =]
theorem mem_infFixSet_iff {θ : ℝ} (hθ : 0 < θ) (lam x : PosL1) :
    x ∈ infFixSet hθ lam ↔ infOperator hθ lam x = x := by
  rfl

/-- Decomposition of `twoDimFixSet θ L` into diagonal fixed points `(x, x)` with
`x ∈ diagFixSet θ L` and off-diagonal fixed points `offDiagFixSet θ L`. -/
theorem twoDimFixSet_eq_diag_union_offDiag (θ L : ℝ) :
    twoDimFixSet θ L = (fun x ↦ (x, x)) '' diagFixSet θ L ∪ offDiagFixSet θ L := by
  ext ⟨x, y⟩
  simp only [mem_twoDimFixSet_iff, mem_union, mem_image, mem_diagFixSet_iff,
    mem_offDiagFixSet_iff, mem_posQuad_iff]
  constructor
  · rintro ⟨⟨hx, hy⟩, hfix⟩
    by_cases hxy : x = y
    · subst hxy
      left
      refine ⟨x, ⟨hx, ?_⟩, rfl⟩
      have h := congrArg Prod.fst hfix
      rw [twoDimOperator_diag] at h
      exact h
    · right
      exact ⟨⟨hx, hy⟩, hxy, hfix⟩
  · rintro (⟨a, ⟨ha, hfix⟩, heq⟩ | ⟨hpos, _, hfix⟩)
    · cases heq
      refine ⟨⟨ha, ha⟩, ?_⟩
      rw [twoDimOperator_diag, hfix]
    · exact ⟨hpos, hfix⟩

/-- Diagonal fixed points and off-diagonal fixed points are disjoint. -/
theorem disjoint_diag_offDiagFixSet (θ L : ℝ) :
    Disjoint ((fun x ↦ (x, x)) '' diagFixSet θ L) (offDiagFixSet θ L) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, _, rfl⟩ hmem
  exact ((mem_offDiagFixSet_iff).mp hmem).2.1 rfl

/-! ### Reusable helpers for pairwise distinctness and lifting -/

private theorem pairwise_append {α : Type*} {m n : ℕ} (a : Fin m → α) (b : Fin n → α)
    (ha : Pairwise (fun i j ↦ a i ≠ a j)) (hb : Pairwise (fun i j ↦ b i ≠ b j))
    (hab : ∀ i j, a i ≠ b j) :
    Pairwise (fun i j : Fin (m + n) ↦ Fin.append a b i ≠ Fin.append a b j) := by
  intro i j hij
  rcases Fin.addCases (m := m) (n := n)
      (motive := fun k ↦ (∃ i₁ : Fin m, k = Fin.castAdd n i₁) ∨
        (∃ i₂ : Fin n, k = Fin.natAdd m i₂))
      (fun i₁ ↦ Or.inl ⟨i₁, rfl⟩) (fun i₂ ↦ Or.inr ⟨i₂, rfl⟩) i with ⟨i₁, rfl⟩ | ⟨i₂, rfl⟩ <;>
    rcases Fin.addCases (m := m) (n := n)
      (motive := fun k ↦ (∃ j₁ : Fin m, k = Fin.castAdd n j₁) ∨
        (∃ j₂ : Fin n, k = Fin.natAdd m j₂))
      (fun j₁ ↦ Or.inl ⟨j₁, rfl⟩) (fun j₂ ↦ Or.inr ⟨j₂, rfl⟩) j with ⟨j₁, rfl⟩ | ⟨j₂, rfl⟩
  · simp only [Fin.append_left]
    exact ha (fun h ↦ hij (by rw [h]))
  · simp only [Fin.append_left, Fin.append_right]
    exact hab i₁ j₂
  · simp only [Fin.append_right, Fin.append_left]
    exact (hab j₁ i₂).symm
  · simp only [Fin.append_right]
    exact hb (fun h ↦ hij (by rw [h]))

private theorem pairwise_of_eq_fun {α : Type*} {n : ℕ} {f g : Fin n → α} (hfg : ∀ i, f i = g i)
    (hg : Pairwise (fun i j ↦ g i ≠ g j)) : Pairwise (fun i j ↦ f i ≠ f j) :=
  fun i j hij ↦ by dsimp only; rw [hfg i, hfg j]; exact hg hij

private theorem pairwise_diag_pair {x₁ x₂ : ℝ} (h12 : x₁ < x₂) :
    Pairwise (fun i j : Fin 2 ↦ ![(x₁, x₁), (x₂, x₂)] i ≠ ![(x₁, x₁), (x₂, x₂)] j) := by
  intro i j hij heq
  have hfst := congrArg Prod.fst heq
  fin_cases i <;> fin_cases j <;> simp_all [ne_of_lt h12, ne_of_gt h12]

private theorem pairwise_diag_triple {x₁ x₂ x₃ : ℝ} (h12 : x₁ < x₂) (h23 : x₂ < x₃) :
    Pairwise (fun i j : Fin 3 ↦
      ![(x₁, x₁), (x₂, x₂), (x₃, x₃)] i ≠ ![(x₁, x₁), (x₂, x₂), (x₃, x₃)] j) := by
  have h13 : x₁ < x₃ := lt_trans h12 h23
  intro i j hij heq
  have hfst := congrArg Prod.fst heq
  fin_cases i <;> fin_cases j <;>
    simp_all [ne_of_lt h12, ne_of_gt h12, ne_of_lt h23, ne_of_gt h23, ne_of_lt h13, ne_of_gt h13]

private theorem pairwise_pair {α : Type*} {a b : α} (hab : a ≠ b) :
    Pairwise (fun i j : Fin 2 ↦ ![a, b] i ≠ ![a, b] j) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | simp [hab, hab.symm]

private theorem diag_ne_offDiag {θ L : ℝ} {x : ℝ} {q : ℝ × ℝ}
    (hx : x ∈ diagFixSet θ L) (hq : q ∈ offDiagFixSet θ L) : (x, x) ≠ q :=
  fun h ↦ Set.disjoint_left.mp (disjoint_diag_offDiagFixSet θ L) ⟨x, hx, rfl⟩
    (by dsimp only; rw [h]; exact hq)

private theorem pos_of_mem_diagFixSet {θ L x : ℝ} (hx : x ∈ diagFixSet θ L) : 0 < x :=
  ((mem_diagFixSet_iff).mp hx).1

/-! ### Complete two-dimensional fixed-point classification (all seven parameter regions) -/

/-- Two-dimensional fixed-point set on `A_{1,0}`: `Fix(W) = {(x₁*, x₁*)}` with `x₁* > 0`. -/
theorem lemma4_regionA10 {θ L : ℝ} (hp : (θ, L) ∈ regionA10) :
    ∃ x₁ : ℝ, 0 < x₁ ∧ twoDimFixSet θ L = {(x₁, x₁)} := by
  obtain ⟨⟨hθ, hL⟩, hdiag_r, hoff_r⟩ := regionA10_regimes hp
  obtain ⟨x₁, hx₁⟩ := diagFixSet_eq_singleton hθ hL hdiag_r
  have hoff : offDiagFixSet θ L = ∅ := offDiagFixSet_eq_empty hθ hL hoff_r
  have hx₁_pos : 0 < x₁ := pos_of_mem_diagFixSet (by rw [hx₁]; exact mem_singleton x₁)
  refine ⟨x₁, hx₁_pos, ?_⟩
  rw [twoDimFixSet_eq_diag_union_offDiag, hx₁, hoff, image_singleton, union_empty]

/-- Two-dimensional fixed-point set on `A_{1,2}`: `Fix(W) = {(x₁*, x₁*), p₁, p₂}` with `x₁* > 0`
and 3 pairwise distinct fixed points. -/
theorem lemma4_regionA12 {θ L : ℝ} (hp : (θ, L) ∈ regionA12) :
    ∃ x₁ : ℝ, 0 < x₁ ∧
      Pairwise (fun i j : Fin 3 ↦
        ![(x₁, x₁), offDiagP₁ θ L, offDiagP₂ θ L] i ≠
        ![(x₁, x₁), offDiagP₁ θ L, offDiagP₂ θ L] j) ∧
      twoDimFixSet θ L = {(x₁, x₁), offDiagP₁ θ L, offDiagP₂ θ L} := by
  obtain ⟨⟨hθ, hL⟩, hdiag_r, hoff_r⟩ := regionA12_regimes hp
  obtain ⟨x₁, hx₁⟩ := diagFixSet_eq_singleton hθ hL hdiag_r
  obtain ⟨hne12, hoff⟩ := offDiagFixSet_eq_pair hθ hL hoff_r
  have hx₁_mem : x₁ ∈ diagFixSet θ L := by rw [hx₁]; exact mem_singleton _
  refine ⟨x₁, pos_of_mem_diagFixSet hx₁_mem, ?_, ?_⟩
  · refine pairwise_of_eq_fun (g := Fin.append ![(x₁, x₁)] ![offDiagP₁ θ L, offDiagP₂ θ L])
      (fun i ↦ by fin_cases i <;> rfl) ?_
    refine pairwise_append _ _ (fun i j hij ↦ absurd (Subsingleton.elim i j) hij)
      (pairwise_pair hne12) (fun i j ↦ ?_)
    fin_cases i; fin_cases j
    · exact diag_ne_offDiag hx₁_mem (by rw [hoff]; simp)
    · exact diag_ne_offDiag hx₁_mem (by rw [hoff]; simp)
  · rw [twoDimFixSet_eq_diag_union_offDiag, hx₁, hoff, image_singleton, singleton_union]

/-- Two-dimensional fixed-point set on `A_{2,2}`: `Fix(W) = {(x₁*, x₁*), (x₂*, x₂*), p₁, p₂}`
with `0 < x₁* < x₂*` and 4 pairwise distinct fixed points. -/
theorem lemma4_regionA22 {θ L : ℝ} (hp : (θ, L) ∈ regionA22) :
    ∃ x₁ x₂ : ℝ, 0 < x₁ ∧ x₁ < x₂ ∧
      Pairwise (fun i j : Fin 4 ↦
        ![(x₁, x₁), (x₂, x₂), offDiagP₁ θ L, offDiagP₂ θ L] i ≠
        ![(x₁, x₁), (x₂, x₂), offDiagP₁ θ L, offDiagP₂ θ L] j) ∧
      twoDimFixSet θ L = {(x₁, x₁), (x₂, x₂), offDiagP₁ θ L, offDiagP₂ θ L} := by
  obtain ⟨⟨h17, hL⟩, hdiag_r, hoff_r⟩ := regionA22_regimes hp
  obtain ⟨x₁, x₂, hx₁₂, hdiag_eq⟩ := diagFixSet_eq_pair h17 hdiag_r
  obtain ⟨hne12, hoff⟩ := offDiagFixSet_eq_pair (by linarith) hL hoff_r
  have hx₁_mem : x₁ ∈ diagFixSet θ L := by rw [hdiag_eq]; simp
  have hx₂_mem : x₂ ∈ diagFixSet θ L := by rw [hdiag_eq]; simp
  refine ⟨x₁, x₂, pos_of_mem_diagFixSet hx₁_mem, hx₁₂, ?_, ?_⟩
  · refine pairwise_of_eq_fun
      (g := Fin.append ![(x₁, x₁), (x₂, x₂)] ![offDiagP₁ θ L, offDiagP₂ θ L])
      (fun i ↦ by fin_cases i <;> rfl) ?_
    refine pairwise_append _ _ (pairwise_diag_pair hx₁₂) (pairwise_pair hne12) (fun i j ↦ ?_)
    fin_cases i <;> fin_cases j <;>
      first
        | exact diag_ne_offDiag hx₁_mem (by rw [hoff]; simp)
        | exact diag_ne_offDiag hx₂_mem (by rw [hoff]; simp)
  · rw [twoDimFixSet_eq_diag_union_offDiag, hdiag_eq, hoff, image_pair]
    ext z; simp; tauto

/-- Two-dimensional fixed-point set on `A_{1,4}`: `Fix(W) = {(x₁*, x₁*), p₁, p₂, p₃, p₄}`
with `x₁* > 0` and 5 pairwise distinct fixed points. -/
theorem lemma4_regionA14 {θ L : ℝ} (hp : (θ, L) ∈ regionA14) :
    ∃ x₁ : ℝ, 0 < x₁ ∧
      Pairwise (fun i j : Fin 5 ↦
        ![(x₁, x₁), offDiagP₁ θ L, offDiagP₂ θ L, offDiagP₃ θ L, offDiagP₄ θ L] i ≠
        ![(x₁, x₁), offDiagP₁ θ L, offDiagP₂ θ L, offDiagP₃ θ L, offDiagP₄ θ L] j) ∧
      twoDimFixSet θ L =
        {(x₁, x₁), offDiagP₁ θ L, offDiagP₂ θ L, offDiagP₃ θ L, offDiagP₄ θ L} := by
  obtain ⟨⟨hθ, hL⟩, hdiag_r, ⟨h5, hQ, hP⟩⟩ := regionA14_regimes hp
  obtain ⟨x₁, hx₁⟩ := diagFixSet_eq_singleton hθ hL hdiag_r
  obtain ⟨hpair4, hoff⟩ := offDiagFixSet_eq_quad h5 hQ hP
  have hx₁_mem : x₁ ∈ diagFixSet θ L := by rw [hx₁]; exact mem_singleton _
  refine ⟨x₁, pos_of_mem_diagFixSet hx₁_mem, ?_, ?_⟩
  · refine pairwise_of_eq_fun
      (g := Fin.append ![(x₁, x₁)] ![offDiagP₁ θ L, offDiagP₂ θ L, offDiagP₃ θ L, offDiagP₄ θ L])
      (fun i ↦ by fin_cases i <;> rfl) ?_
    refine pairwise_append _ _ (fun i j hij ↦ absurd (Subsingleton.elim i j) hij) hpair4
      (fun i j ↦ ?_)
    fin_cases i; fin_cases j <;> exact diag_ne_offDiag hx₁_mem (by rw [hoff]; simp)
  · rw [twoDimFixSet_eq_diag_union_offDiag, hx₁, hoff, image_singleton, singleton_union]

/-- Two-dimensional fixed-point set on `A_{3,2}`:
`Fix(W) = {(x₁*, x₁*), (x₂*, x₂*), (x₃*, x₃*), p₁, p₂}` with `0 < x₁* < x₂* < x₃*` and 5 pairwise
distinct fixed points. -/
theorem lemma4_regionA32 {θ L : ℝ} (hp : (θ, L) ∈ regionA32) :
    ∃ x₁ x₂ x₃ : ℝ, 0 < x₁ ∧ x₁ < x₂ ∧ x₂ < x₃ ∧
      Pairwise (fun i j : Fin 5 ↦
        ![(x₁, x₁), (x₂, x₂), (x₃, x₃), offDiagP₁ θ L, offDiagP₂ θ L] i ≠
        ![(x₁, x₁), (x₂, x₂), (x₃, x₃), offDiagP₁ θ L, offDiagP₂ θ L] j) ∧
      twoDimFixSet θ L = {(x₁, x₁), (x₂, x₂), (x₃, x₃), offDiagP₁ θ L, offDiagP₂ θ L} := by
  obtain ⟨⟨h17, hL⟩, ⟨hL1, hL2⟩, hoff_r⟩ := regionA32_regimes hp
  obtain ⟨x₁, x₂, x₃, hx₁₂, hx₂₃, hdiag_eq⟩ := diagFixSet_eq_triple_of_mem_Ioo h17 hL1 hL2
  obtain ⟨hne12, hoff⟩ := offDiagFixSet_eq_pair (by linarith) hL hoff_r
  have hx₁_mem : x₁ ∈ diagFixSet θ L := by rw [hdiag_eq]; simp
  have hx₂_mem : x₂ ∈ diagFixSet θ L := by rw [hdiag_eq]; simp
  have hx₃_mem : x₃ ∈ diagFixSet θ L := by rw [hdiag_eq]; simp
  refine ⟨x₁, x₂, x₃, pos_of_mem_diagFixSet hx₁_mem, hx₁₂, hx₂₃, ?_, ?_⟩
  · refine pairwise_of_eq_fun
      (g := Fin.append ![(x₁, x₁), (x₂, x₂), (x₃, x₃)] ![offDiagP₁ θ L, offDiagP₂ θ L])
      (fun i ↦ by fin_cases i <;> rfl) ?_
    refine pairwise_append _ _ (pairwise_diag_triple hx₁₂ hx₂₃) (pairwise_pair hne12) (fun i j ↦ ?_)
    fin_cases i <;> fin_cases j <;>
      first
        | exact diag_ne_offDiag hx₁_mem (by rw [hoff]; simp)
        | exact diag_ne_offDiag hx₂_mem (by rw [hoff]; simp)
        | exact diag_ne_offDiag hx₃_mem (by rw [hoff]; simp)
  · rw [twoDimFixSet_eq_diag_union_offDiag, hdiag_eq, hoff]
    ext z; simp [image_insert_eq]; tauto

/-- Two-dimensional fixed-point set on `A_{2,4}`:
`Fix(W) = {(x₁*, x₁*), (x₂*, x₂*), p₁, p₂, p₃, p₄}` with `0 < x₁* < x₂*` and 6 pairwise distinct
fixed points. -/
theorem lemma4_regionA24 {θ L : ℝ} (hp : (θ, L) ∈ regionA24) :
    ∃ x₁ x₂ : ℝ, 0 < x₁ ∧ x₁ < x₂ ∧
      Pairwise (fun i j : Fin 6 ↦
        ![(x₁, x₁), (x₂, x₂), offDiagP₁ θ L, offDiagP₂ θ L, offDiagP₃ θ L, offDiagP₄ θ L] i ≠
        ![(x₁, x₁), (x₂, x₂), offDiagP₁ θ L, offDiagP₂ θ L, offDiagP₃ θ L, offDiagP₄ θ L] j) ∧
      twoDimFixSet θ L =
        {(x₁, x₁), (x₂, x₂), offDiagP₁ θ L, offDiagP₂ θ L, offDiagP₃ θ L, offDiagP₄ θ L} := by
  obtain ⟨⟨h17, _⟩, hL1, ⟨h5, hQ, hP⟩⟩ := regionA24_regimes hp
  obtain ⟨x₁, x₂, hx₁₂, hdiag_eq⟩ := diagFixSet_eq_pair h17 (Or.inl hL1)
  obtain ⟨hpair4, hoff⟩ := offDiagFixSet_eq_quad h5 hQ hP
  have hx₁_mem : x₁ ∈ diagFixSet θ L := by rw [hdiag_eq]; simp
  have hx₂_mem : x₂ ∈ diagFixSet θ L := by rw [hdiag_eq]; simp
  refine ⟨x₁, x₂, pos_of_mem_diagFixSet hx₁_mem, hx₁₂, ?_, ?_⟩
  · refine pairwise_of_eq_fun
      (g := Fin.append ![(x₁, x₁), (x₂, x₂)]
        ![offDiagP₁ θ L, offDiagP₂ θ L, offDiagP₃ θ L, offDiagP₄ θ L])
      (fun i ↦ by fin_cases i <;> rfl) ?_
    refine pairwise_append _ _ (pairwise_diag_pair hx₁₂) hpair4 (fun i j ↦ ?_)
    fin_cases i <;> fin_cases j <;>
      first
        | exact diag_ne_offDiag hx₁_mem (by rw [hoff]; simp)
        | exact diag_ne_offDiag hx₂_mem (by rw [hoff]; simp)
  · rw [twoDimFixSet_eq_diag_union_offDiag, hdiag_eq, hoff, image_pair]
    ext z; simp; tauto

/-- Two-dimensional fixed-point set on `A_{3,4}`:
`Fix(W) = {(x₁*, x₁*), (x₂*, x₂*), (x₃*, x₃*), p₁, p₂, p₃, p₄}` with `0 < x₁* < x₂* < x₃*` and 7
pairwise distinct fixed points. -/
theorem lemma4_regionA34 {θ L : ℝ} (hp : (θ, L) ∈ regionA34) :
    ∃ x₁ x₂ x₃ : ℝ, 0 < x₁ ∧ x₁ < x₂ ∧ x₂ < x₃ ∧
      Pairwise (fun i j : Fin 7 ↦
        ![(x₁, x₁), (x₂, x₂), (x₃, x₃),
          offDiagP₁ θ L, offDiagP₂ θ L, offDiagP₃ θ L, offDiagP₄ θ L] i ≠
        ![(x₁, x₁), (x₂, x₂), (x₃, x₃),
          offDiagP₁ θ L, offDiagP₂ θ L, offDiagP₃ θ L, offDiagP₄ θ L] j) ∧
      twoDimFixSet θ L =
        {(x₁, x₁), (x₂, x₂), (x₃, x₃),
          offDiagP₁ θ L, offDiagP₂ θ L, offDiagP₃ θ L, offDiagP₄ θ L} := by
  obtain ⟨⟨h17, _⟩, ⟨hL1, hL2⟩, ⟨h5, hQ, hP⟩⟩ := regionA34_regimes hp
  obtain ⟨x₁, x₂, x₃, hx₁₂, hx₂₃, hdiag_eq⟩ := diagFixSet_eq_triple_of_mem_Ioo h17 hL1 hL2
  obtain ⟨hpair4, hoff⟩ := offDiagFixSet_eq_quad h5 hQ hP
  have hx₁_mem : x₁ ∈ diagFixSet θ L := by rw [hdiag_eq]; simp
  have hx₂_mem : x₂ ∈ diagFixSet θ L := by rw [hdiag_eq]; simp
  have hx₃_mem : x₃ ∈ diagFixSet θ L := by rw [hdiag_eq]; simp
  refine ⟨x₁, x₂, x₃, pos_of_mem_diagFixSet hx₁_mem, hx₁₂, hx₂₃, ?_, ?_⟩
  · refine pairwise_of_eq_fun
      (g := Fin.append ![(x₁, x₁), (x₂, x₂), (x₃, x₃)]
        ![offDiagP₁ θ L, offDiagP₂ θ L, offDiagP₃ θ L, offDiagP₄ θ L])
      (fun i ↦ by fin_cases i <;> rfl) ?_
    refine pairwise_append _ _ (pairwise_diag_triple hx₁₂ hx₂₃) hpair4 (fun i j ↦ ?_)
    fin_cases i <;> fin_cases j <;>
      first
        | exact diag_ne_offDiag hx₁_mem (by rw [hoff]; simp)
        | exact diag_ne_offDiag hx₂_mem (by rw [hoff]; simp)
        | exact diag_ne_offDiag hx₃_mem (by rw [hoff]; simp)
  · rw [twoDimFixSet_eq_diag_union_offDiag, hdiag_eq, hoff]
    ext z; simp [image_insert_eq]; tauto

/-! ### Lifting the seven cases to the infinite-dimensional operator `F` on `l¹₊` -/

private theorem infFixSet_eq_image_lift {θ : ℝ} (hθ : 0 < θ) (lam : PosL1)
    (hsym : lam.oddSum = lam.evenSum) :
    infFixSet hθ lam =
      { x : PosL1 | ∃ (z : ℝ × ℝ) (hz : z ∈ PosQuad),
          z ∈ twoDimFixSet θ lam.oddSum ∧ x = liftFromTwoDim lam z hz } := by
  ext x
  rw [mem_infFixSet_iff, mem_fixedPoints_infOperator_iff]
  simp only [mem_ofPred_eq, mem_twoDimFixSet_iff, hsym]
  constructor
  · rintro ⟨z, hz, hfix, rfl⟩
    exact ⟨z, hz, ⟨hz, hfix⟩, rfl⟩
  · rintro ⟨z, hz, ⟨_, hfix⟩, rfl⟩
    exact ⟨z, hz, hfix, rfl⟩

/-- Injectivity of `liftFromTwoDim lam` on `PosQuad`. -/
theorem liftFromTwoDim_injective (lam : PosL1) {z₁ z₂ : ℝ × ℝ}
    (hz₁ : z₁ ∈ PosQuad) (hz₂ : z₂ ∈ PosQuad)
    (h : liftFromTwoDim lam z₁ hz₁ = liftFromTwoDim lam z₂ hz₂) : z₁ = z₂ := by
  have h1 := congrArg evenOddSums h
  simpa using h1

/-- Explicit coordinate formula for a lifted diagonal fixed point `P_i`:
`P_i(k) = lam_k * (x / lam.oddSum)` for every `k : ℕ` when `lam.oddSum = lam.evenSum`. -/
theorem liftFromTwoDim_diag_apply (lam : PosL1) (hsym : lam.oddSum = lam.evenSum)
    {x : ℝ} (hx : 0 < x) (k : ℕ) :
    (liftFromTwoDim lam (x, x) ((mem_posQuad_iff).mpr ⟨hx, hx⟩)).1 k =
      lam.1 k * (x / lam.oddSum) := by
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · exact liftFromTwoDim_two_mul lam (x, x) ((mem_posQuad_iff).mpr ⟨hx, hx⟩) j
  · rw [liftFromTwoDim_two_mul_add_one, ← hsym]

private theorem lift_mem_infFixSet_iff {θ : ℝ} (hθ : 0 < θ) (lam : PosL1)
    (hsym : lam.oddSum = lam.evenSum) (x : PosL1) :
    x ∈ infFixSet hθ lam ↔
      ∃ (z : ℝ × ℝ) (hz : z ∈ PosQuad),
        z ∈ twoDimFixSet θ lam.oddSum ∧ x = liftFromTwoDim lam z hz := by
  rw [infFixSet_eq_image_lift hθ lam hsym]
  rfl

private theorem posQuad_of_mem_twoDimFixSet {θ L : ℝ} {z : ℝ × ℝ} {S : Set (ℝ × ℝ)}
    (hW : twoDimFixSet θ L = S) (hz : z ∈ S) : z ∈ PosQuad :=
  ((mem_twoDimFixSet_iff).mp (by rw [hW]; exact hz)).1

private theorem lift_eq_of_eq {lam : PosL1} {z w : ℝ × ℝ} {hz : z ∈ PosQuad} {hw : w ∈ PosQuad}
    (h : z = w) : liftFromTwoDim lam z hz = liftFromTwoDim lam w hw := by
  subst h; rfl

private theorem pairwise_of_evenOddSums {n : ℕ} (P : Fin n → PosL1) (v : Fin n → ℝ × ℝ)
    (heq : ∀ i, evenOddSums (P i) = v i) (hpair : Pairwise (fun i j ↦ v i ≠ v j)) :
    Pairwise (fun i j ↦ P i ≠ P j) :=
  fun i j hij hP ↦ hpair hij (by rw [← heq i, ← heq j, hP])

private theorem infFixSet_eq_of_twoDimFixSet_eq_range {θ : ℝ} (hθ : 0 < θ) (lam : PosL1)
    (hsym : lam.oddSum = lam.evenSum) {n : ℕ} (v : Fin n → ℝ × ℝ) (hv : ∀ i, v i ∈ PosQuad)
    (hW : twoDimFixSet θ lam.oddSum = Set.range v) (P : Fin n → PosL1)
    (hP : ∀ i, P i = liftFromTwoDim lam (v i) (hv i)) :
    infFixSet hθ lam = Set.range P := by
  ext x
  rw [lift_mem_infFixSet_iff hθ lam hsym, mem_range]
  constructor
  · rintro ⟨z, hz, hzW, rfl⟩
    rw [hW, mem_range] at hzW
    obtain ⟨i, hi⟩ := hzW
    exact ⟨i, by rw [hP i]; exact lift_eq_of_eq hi⟩
  · rintro ⟨i, rfl⟩
    exact ⟨v i, hv i, by rw [hW]; exact ⟨i, rfl⟩, hP i⟩

private theorem range_vec_eq_insert_three {α : Type*} (a b c : α) :
    Set.range ![a, b, c] = {a, b, c} := by
  ext x; simp only [mem_range, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩; fin_cases i <;> simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

private theorem range_vec_eq_insert_four {α : Type*} (a b c d : α) :
    Set.range ![a, b, c, d] = {a, b, c, d} := by
  ext x; simp only [mem_range, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩; fin_cases i <;> simp
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩

private theorem range_vec_eq_insert_five {α : Type*} (a b c d e : α) :
    Set.range ![a, b, c, d, e] = {a, b, c, d, e} := by
  ext x; simp only [mem_range, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩; fin_cases i <;> simp
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩

private theorem range_vec_eq_insert_six {α : Type*} (a b c d e f : α) :
    Set.range ![a, b, c, d, e, f] = {a, b, c, d, e, f} := by
  ext x; simp only [mem_range, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩; fin_cases i <;> simp
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨5, rfl⟩

private theorem range_vec_eq_insert_seven {α : Type*} (a b c d e f g : α) :
    Set.range ![a, b, c, d, e, f, g] = {a, b, c, d, e, f, g} := by
  ext x; simp only [mem_range, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩; fin_cases i <;> simp
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨5, rfl⟩
    · exact ⟨6, rfl⟩

/-- Infinite-dimensional fixed-point set on `A_{1,0}`: for `L₁ = L₂ = L` with
`(θ, L) ∈ A_{1,0}`, `Fix(F) = {P₁}` with `P₁ = ((x₁*/L) λ₁, (x₁*/L) λ₂, ...)`. -/
theorem theorem1_regionA10 {θ : ℝ} (hθ : 0 < θ) (lam : PosL1)
    (hsym : lam.oddSum = lam.evenSum) (hp : (θ, lam.oddSum) ∈ regionA10) :
    ∃ (x₁ : ℝ) (hx₁ : 0 < x₁),
      infFixSet hθ lam = {liftFromTwoDim lam (x₁, x₁) ((mem_posQuad_iff).mpr ⟨hx₁, hx₁⟩)} := by
  obtain ⟨x₁, hx₁, hW⟩ := lemma4_regionA10 hp
  refine ⟨x₁, hx₁, ?_⟩
  ext x
  rw [lift_mem_infFixSet_iff hθ lam hsym, mem_singleton_iff]
  constructor
  · rintro ⟨z, hz, hzW, rfl⟩
    rw [hW, mem_singleton_iff] at hzW
    exact lift_eq_of_eq hzW
  · rintro rfl
    exact ⟨(x₁, x₁), (mem_posQuad_iff).mpr ⟨hx₁, hx₁⟩, by rw [hW]; exact mem_singleton _, rfl⟩

/-- Infinite-dimensional fixed-point set on `A_{1,2}`: for `L₁ = L₂ = L` with `(θ, L) ∈ A_{1,2}`,
`Fix(F) = {P₁, P₄, P₅}` with 3 pairwise distinct fixed points in `PosL1`. -/
theorem theorem1_regionA12 {θ : ℝ} (hθ : 0 < θ) (lam : PosL1)
    (hsym : lam.oddSum = lam.evenSum) (hp : (θ, lam.oddSum) ∈ regionA12) :
    ∃ (x₁ : ℝ) (hx₁ : 0 < x₁)
      (hp4 : offDiagP₁ θ lam.oddSum ∈ PosQuad) (hp5 : offDiagP₂ θ lam.oddSum ∈ PosQuad),
      let P₁ := liftFromTwoDim lam (x₁, x₁) ((mem_posQuad_iff).mpr ⟨hx₁, hx₁⟩)
      let P₄ := liftFromTwoDim lam (offDiagP₁ θ lam.oddSum) hp4
      let P₅ := liftFromTwoDim lam (offDiagP₂ θ lam.oddSum) hp5
      Pairwise (fun i j : Fin 3 ↦ ![P₁, P₄, P₅] i ≠ ![P₁, P₄, P₅] j) ∧
      infFixSet hθ lam = {P₁, P₄, P₅} := by
  obtain ⟨x₁, hx₁, hpair, hW⟩ := lemma4_regionA12 hp
  have hd1 : (x₁, x₁) ∈ PosQuad := (mem_posQuad_iff).mpr ⟨hx₁, hx₁⟩
  have hp4 := posQuad_of_mem_twoDimFixSet hW (mem_insert_of_mem _ (mem_insert _ _))
  have hp5 := posQuad_of_mem_twoDimFixSet hW
    (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _)))
  let v := ![(x₁, x₁), offDiagP₁ θ lam.oddSum, offDiagP₂ θ lam.oddSum]
  refine ⟨x₁, hx₁, hp4, hp5, ?_, ?_⟩
  · exact pairwise_of_evenOddSums _ v
      (fun i ↦ by fin_cases i <;> exact evenOddSums_liftFromTwoDim _ _ _) hpair
  · rw [← range_vec_eq_insert_three]
    exact infFixSet_eq_of_twoDimFixSet_eq_range hθ lam hsym v
      (fun i ↦ by fin_cases i <;> first | exact hd1 | exact hp4 | exact hp5)
      (by rw [hW, range_vec_eq_insert_three]) _
      (fun i ↦ by fin_cases i <;> rfl)

/-- Infinite-dimensional fixed-point set on `A_{2,2}`: for `L₁ = L₂ = L` with `(θ, L) ∈ A_{2,2}`,
`Fix(F) = {P₁, P₂, P₄, P₅}` with 4 pairwise distinct fixed points in `PosL1`. -/
theorem theorem1_regionA22 {θ : ℝ} (hθ : 0 < θ) (lam : PosL1)
    (hsym : lam.oddSum = lam.evenSum) (hp : (θ, lam.oddSum) ∈ regionA22) :
    ∃ (x₁ x₂ : ℝ) (hx₁ : 0 < x₁) (hx₁₂ : x₁ < x₂)
      (hp4 : offDiagP₁ θ lam.oddSum ∈ PosQuad) (hp5 : offDiagP₂ θ lam.oddSum ∈ PosQuad),
      let P₁ := liftFromTwoDim lam (x₁, x₁) ((mem_posQuad_iff).mpr ⟨hx₁, hx₁⟩)
      let P₂ := liftFromTwoDim lam (x₂, x₂)
        ((mem_posQuad_iff).mpr ⟨lt_trans hx₁ hx₁₂, lt_trans hx₁ hx₁₂⟩)
      let P₄ := liftFromTwoDim lam (offDiagP₁ θ lam.oddSum) hp4
      let P₅ := liftFromTwoDim lam (offDiagP₂ θ lam.oddSum) hp5
      Pairwise (fun i j : Fin 4 ↦ ![P₁, P₂, P₄, P₅] i ≠ ![P₁, P₂, P₄, P₅] j) ∧
      infFixSet hθ lam = {P₁, P₂, P₄, P₅} := by
  obtain ⟨x₁, x₂, hx₁, hx₁₂, hpair, hW⟩ := lemma4_regionA22 hp
  have hd1 : (x₁, x₁) ∈ PosQuad := (mem_posQuad_iff).mpr ⟨hx₁, hx₁⟩
  have hd2 : (x₂, x₂) ∈ PosQuad := (mem_posQuad_iff).mpr ⟨lt_trans hx₁ hx₁₂, lt_trans hx₁ hx₁₂⟩
  have hp4 := posQuad_of_mem_twoDimFixSet hW
    (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_insert _ _)))
  have hp5 := posQuad_of_mem_twoDimFixSet hW
    (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _))))
  let v := ![(x₁, x₁), (x₂, x₂), offDiagP₁ θ lam.oddSum, offDiagP₂ θ lam.oddSum]
  refine ⟨x₁, x₂, hx₁, hx₁₂, hp4, hp5, ?_, ?_⟩
  · exact pairwise_of_evenOddSums _ v
      (fun i ↦ by fin_cases i <;> exact evenOddSums_liftFromTwoDim _ _ _) hpair
  · rw [← range_vec_eq_insert_four]
    exact infFixSet_eq_of_twoDimFixSet_eq_range hθ lam hsym v
      (fun i ↦ by fin_cases i <;> first | exact hd1 | exact hd2 | exact hp4 | exact hp5)
      (by rw [hW, range_vec_eq_insert_four]) _
      (fun i ↦ by fin_cases i <;> rfl)

/-- Infinite-dimensional fixed-point set on `A_{1,4}`: for `L₁ = L₂ = L` with `(θ, L) ∈ A_{1,4}`,
`Fix(F) = {P₁, P₄, P₅, P₆, P₇}` with 5 pairwise distinct fixed points in `PosL1`. -/
theorem theorem1_regionA14 {θ : ℝ} (hθ : 0 < θ) (lam : PosL1)
    (hsym : lam.oddSum = lam.evenSum) (hp : (θ, lam.oddSum) ∈ regionA14) :
    ∃ (x₁ : ℝ) (hx₁ : 0 < x₁)
      (hp4 : offDiagP₁ θ lam.oddSum ∈ PosQuad) (hp5 : offDiagP₂ θ lam.oddSum ∈ PosQuad)
      (hp6 : offDiagP₃ θ lam.oddSum ∈ PosQuad) (hp7 : offDiagP₄ θ lam.oddSum ∈ PosQuad),
      let P₁ := liftFromTwoDim lam (x₁, x₁) ((mem_posQuad_iff).mpr ⟨hx₁, hx₁⟩)
      let P₄ := liftFromTwoDim lam (offDiagP₁ θ lam.oddSum) hp4
      let P₅ := liftFromTwoDim lam (offDiagP₂ θ lam.oddSum) hp5
      let P₆ := liftFromTwoDim lam (offDiagP₃ θ lam.oddSum) hp6
      let P₇ := liftFromTwoDim lam (offDiagP₄ θ lam.oddSum) hp7
      Pairwise (fun i j : Fin 5 ↦ ![P₁, P₄, P₅, P₆, P₇] i ≠ ![P₁, P₄, P₅, P₆, P₇] j) ∧
      infFixSet hθ lam = {P₁, P₄, P₅, P₆, P₇} := by
  obtain ⟨x₁, hx₁, hpair, hW⟩ := lemma4_regionA14 hp
  have hd1 : (x₁, x₁) ∈ PosQuad := (mem_posQuad_iff).mpr ⟨hx₁, hx₁⟩
  have hp4 := posQuad_of_mem_twoDimFixSet hW (mem_insert_of_mem _ (mem_insert _ _))
  have hp5 := posQuad_of_mem_twoDimFixSet hW
    (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_insert _ _)))
  have hp6 := posQuad_of_mem_twoDimFixSet hW
    (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_insert _ _))))
  have hp7 := posQuad_of_mem_twoDimFixSet hW
    (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_insert_of_mem _
      (mem_insert_of_mem _ (mem_singleton _)))))
  let v := ![(x₁, x₁), offDiagP₁ θ lam.oddSum, offDiagP₂ θ lam.oddSum,
    offDiagP₃ θ lam.oddSum, offDiagP₄ θ lam.oddSum]
  refine ⟨x₁, hx₁, hp4, hp5, hp6, hp7, ?_, ?_⟩
  · exact pairwise_of_evenOddSums _ v
      (fun i ↦ by fin_cases i <;> exact evenOddSums_liftFromTwoDim _ _ _) hpair
  · rw [← range_vec_eq_insert_five]
    exact infFixSet_eq_of_twoDimFixSet_eq_range hθ lam hsym v
      (fun i ↦ by fin_cases i <;> first | exact hd1 | exact hp4 | exact hp5 | exact hp6 | exact hp7)
      (by rw [hW, range_vec_eq_insert_five]) _
      (fun i ↦ by fin_cases i <;> rfl)

/-- Infinite-dimensional fixed-point set on `A_{3,2}`: for `L₁ = L₂ = L` with `(θ, L) ∈ A_{3,2}`,
`Fix(F) = {P₁, P₂, P₃, P₄, P₅}` with 5 pairwise distinct fixed points in `PosL1`. -/
theorem theorem1_regionA32 {θ : ℝ} (hθ : 0 < θ) (lam : PosL1)
    (hsym : lam.oddSum = lam.evenSum) (hp : (θ, lam.oddSum) ∈ regionA32) :
    ∃ (x₁ x₂ x₃ : ℝ) (hx₁ : 0 < x₁) (hx₁₂ : x₁ < x₂) (hx₂₃ : x₂ < x₃)
      (hp4 : offDiagP₁ θ lam.oddSum ∈ PosQuad) (hp5 : offDiagP₂ θ lam.oddSum ∈ PosQuad),
      let P₁ := liftFromTwoDim lam (x₁, x₁) ((mem_posQuad_iff).mpr ⟨hx₁, hx₁⟩)
      let P₂ := liftFromTwoDim lam (x₂, x₂)
        ((mem_posQuad_iff).mpr ⟨lt_trans hx₁ hx₁₂, lt_trans hx₁ hx₁₂⟩)
      let P₃ := liftFromTwoDim lam (x₃, x₃)
        ((mem_posQuad_iff).mpr ⟨lt_trans (lt_trans hx₁ hx₁₂) hx₂₃,
          lt_trans (lt_trans hx₁ hx₁₂) hx₂₃⟩)
      let P₄ := liftFromTwoDim lam (offDiagP₁ θ lam.oddSum) hp4
      let P₅ := liftFromTwoDim lam (offDiagP₂ θ lam.oddSum) hp5
      Pairwise (fun i j : Fin 5 ↦ ![P₁, P₂, P₃, P₄, P₅] i ≠ ![P₁, P₂, P₃, P₄, P₅] j) ∧
      infFixSet hθ lam = {P₁, P₂, P₃, P₄, P₅} := by
  obtain ⟨x₁, x₂, x₃, hx₁, hx₁₂, hx₂₃, hpair, hW⟩ := lemma4_regionA32 hp
  have hd1 : (x₁, x₁) ∈ PosQuad := (mem_posQuad_iff).mpr ⟨hx₁, hx₁⟩
  have hd2 : (x₂, x₂) ∈ PosQuad := (mem_posQuad_iff).mpr ⟨lt_trans hx₁ hx₁₂, lt_trans hx₁ hx₁₂⟩
  have hd3 : (x₃, x₃) ∈ PosQuad := (mem_posQuad_iff).mpr
    ⟨lt_trans (lt_trans hx₁ hx₁₂) hx₂₃, lt_trans (lt_trans hx₁ hx₁₂) hx₂₃⟩
  have hp4 := posQuad_of_mem_twoDimFixSet hW
    (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_insert _ _))))
  have hp5 := posQuad_of_mem_twoDimFixSet hW
    (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_insert_of_mem _
      (mem_insert_of_mem _ (mem_singleton _)))))
  let v := ![(x₁, x₁), (x₂, x₂), (x₃, x₃), offDiagP₁ θ lam.oddSum, offDiagP₂ θ lam.oddSum]
  refine ⟨x₁, x₂, x₃, hx₁, hx₁₂, hx₂₃, hp4, hp5, ?_, ?_⟩
  · exact pairwise_of_evenOddSums _ v
      (fun i ↦ by fin_cases i <;> exact evenOddSums_liftFromTwoDim _ _ _) hpair
  · rw [← range_vec_eq_insert_five]
    exact infFixSet_eq_of_twoDimFixSet_eq_range hθ lam hsym v
      (fun i ↦ by fin_cases i <;> first | exact hd1 | exact hd2 | exact hd3 | exact hp4 | exact hp5)
      (by rw [hW, range_vec_eq_insert_five]) _
      (fun i ↦ by fin_cases i <;> rfl)

/-- Infinite-dimensional fixed-point set on `A_{2,4}`: for `L₁ = L₂ = L` with `(θ, L) ∈ A_{2,4}`,
`Fix(F) = {P₁, P₂, P₄, P₅, P₆, P₇}` with 6 pairwise distinct fixed points in `PosL1`. -/
theorem theorem1_regionA24 {θ : ℝ} (hθ : 0 < θ) (lam : PosL1)
    (hsym : lam.oddSum = lam.evenSum) (hp : (θ, lam.oddSum) ∈ regionA24) :
    ∃ (x₁ x₂ : ℝ) (hx₁ : 0 < x₁) (hx₁₂ : x₁ < x₂)
      (hp4 : offDiagP₁ θ lam.oddSum ∈ PosQuad) (hp5 : offDiagP₂ θ lam.oddSum ∈ PosQuad)
      (hp6 : offDiagP₃ θ lam.oddSum ∈ PosQuad) (hp7 : offDiagP₄ θ lam.oddSum ∈ PosQuad),
      let P₁ := liftFromTwoDim lam (x₁, x₁) ((mem_posQuad_iff).mpr ⟨hx₁, hx₁⟩)
      let P₂ := liftFromTwoDim lam (x₂, x₂)
        ((mem_posQuad_iff).mpr ⟨lt_trans hx₁ hx₁₂, lt_trans hx₁ hx₁₂⟩)
      let P₄ := liftFromTwoDim lam (offDiagP₁ θ lam.oddSum) hp4
      let P₅ := liftFromTwoDim lam (offDiagP₂ θ lam.oddSum) hp5
      let P₆ := liftFromTwoDim lam (offDiagP₃ θ lam.oddSum) hp6
      let P₇ := liftFromTwoDim lam (offDiagP₄ θ lam.oddSum) hp7
      Pairwise (fun i j : Fin 6 ↦ ![P₁, P₂, P₄, P₅, P₆, P₇] i ≠ ![P₁, P₂, P₄, P₅, P₆, P₇] j) ∧
      infFixSet hθ lam = {P₁, P₂, P₄, P₅, P₆, P₇} := by
  obtain ⟨x₁, x₂, hx₁, hx₁₂, hpair, hW⟩ := lemma4_regionA24 hp
  have hd1 : (x₁, x₁) ∈ PosQuad := (mem_posQuad_iff).mpr ⟨hx₁, hx₁⟩
  have hd2 : (x₂, x₂) ∈ PosQuad := (mem_posQuad_iff).mpr ⟨lt_trans hx₁ hx₁₂, lt_trans hx₁ hx₁₂⟩
  have hp4 := posQuad_of_mem_twoDimFixSet hW
    (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_insert _ _)))
  have hp5 := posQuad_of_mem_twoDimFixSet hW
    (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_insert _ _))))
  have hp6 := posQuad_of_mem_twoDimFixSet hW
    (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_insert_of_mem _
      (mem_insert_of_mem _ (mem_insert _ _)))))
  have hp7 := posQuad_of_mem_twoDimFixSet hW
    (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_insert_of_mem _
      (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _))))))
  let v := ![(x₁, x₁), (x₂, x₂), offDiagP₁ θ lam.oddSum, offDiagP₂ θ lam.oddSum,
    offDiagP₃ θ lam.oddSum, offDiagP₄ θ lam.oddSum]
  refine ⟨x₁, x₂, hx₁, hx₁₂, hp4, hp5, hp6, hp7, ?_, ?_⟩
  · exact pairwise_of_evenOddSums _ v
      (fun i ↦ by fin_cases i <;> exact evenOddSums_liftFromTwoDim _ _ _) hpair
  · rw [← range_vec_eq_insert_six]
    exact infFixSet_eq_of_twoDimFixSet_eq_range hθ lam hsym v
      (fun i ↦ by
        fin_cases i <;>
          first | exact hd1 | exact hd2 | exact hp4 | exact hp5 | exact hp6 | exact hp7)
      (by rw [hW, range_vec_eq_insert_six]) _
      (fun i ↦ by fin_cases i <;> rfl)

/-- Infinite-dimensional fixed-point set on `A_{3,4}`: for `L₁ = L₂ = L` with `(θ, L) ∈ A_{3,4}`,
`Fix(F) = {P₁, P₂, P₃, P₄, P₅, P₆, P₇}` with 7 pairwise distinct fixed points in `PosL1`. -/
theorem theorem1_regionA34 {θ : ℝ} (hθ : 0 < θ) (lam : PosL1)
    (hsym : lam.oddSum = lam.evenSum) (hp : (θ, lam.oddSum) ∈ regionA34) :
    ∃ (x₁ x₂ x₃ : ℝ) (hx₁ : 0 < x₁) (hx₁₂ : x₁ < x₂) (hx₂₃ : x₂ < x₃)
      (hp4 : offDiagP₁ θ lam.oddSum ∈ PosQuad) (hp5 : offDiagP₂ θ lam.oddSum ∈ PosQuad)
      (hp6 : offDiagP₃ θ lam.oddSum ∈ PosQuad) (hp7 : offDiagP₄ θ lam.oddSum ∈ PosQuad),
      let P₁ := liftFromTwoDim lam (x₁, x₁) ((mem_posQuad_iff).mpr ⟨hx₁, hx₁⟩)
      let P₂ := liftFromTwoDim lam (x₂, x₂)
        ((mem_posQuad_iff).mpr ⟨lt_trans hx₁ hx₁₂, lt_trans hx₁ hx₁₂⟩)
      let P₃ := liftFromTwoDim lam (x₃, x₃)
        ((mem_posQuad_iff).mpr ⟨lt_trans (lt_trans hx₁ hx₁₂) hx₂₃,
          lt_trans (lt_trans hx₁ hx₁₂) hx₂₃⟩)
      let P₄ := liftFromTwoDim lam (offDiagP₁ θ lam.oddSum) hp4
      let P₅ := liftFromTwoDim lam (offDiagP₂ θ lam.oddSum) hp5
      let P₆ := liftFromTwoDim lam (offDiagP₃ θ lam.oddSum) hp6
      let P₇ := liftFromTwoDim lam (offDiagP₄ θ lam.oddSum) hp7
      Pairwise (fun i j : Fin 7 ↦
        ![P₁, P₂, P₃, P₄, P₅, P₆, P₇] i ≠ ![P₁, P₂, P₃, P₄, P₅, P₆, P₇] j) ∧
      infFixSet hθ lam = {P₁, P₂, P₃, P₄, P₅, P₆, P₇} := by
  obtain ⟨x₁, x₂, x₃, hx₁, hx₁₂, hx₂₃, hpair, hW⟩ := lemma4_regionA34 hp
  have hd1 : (x₁, x₁) ∈ PosQuad := (mem_posQuad_iff).mpr ⟨hx₁, hx₁⟩
  have hd2 : (x₂, x₂) ∈ PosQuad := (mem_posQuad_iff).mpr ⟨lt_trans hx₁ hx₁₂, lt_trans hx₁ hx₁₂⟩
  have hd3 : (x₃, x₃) ∈ PosQuad := (mem_posQuad_iff).mpr
    ⟨lt_trans (lt_trans hx₁ hx₁₂) hx₂₃, lt_trans (lt_trans hx₁ hx₁₂) hx₂₃⟩
  have hp4 := posQuad_of_mem_twoDimFixSet hW
    (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_insert _ _))))
  have hp5 := posQuad_of_mem_twoDimFixSet hW
    (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_insert_of_mem _
      (mem_insert_of_mem _ (mem_insert _ _)))))
  have hp6 := posQuad_of_mem_twoDimFixSet hW
    (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_insert_of_mem _
      (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_insert _ _))))))
  have hp7 := posQuad_of_mem_twoDimFixSet hW
    (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_insert_of_mem _
      (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _)))))))
  let v := ![(x₁, x₁), (x₂, x₂), (x₃, x₃), offDiagP₁ θ lam.oddSum, offDiagP₂ θ lam.oddSum,
    offDiagP₃ θ lam.oddSum, offDiagP₄ θ lam.oddSum]
  refine ⟨x₁, x₂, x₃, hx₁, hx₁₂, hx₂₃, hp4, hp5, hp6, hp7, ?_, ?_⟩
  · exact pairwise_of_evenOddSums _ v
      (fun i ↦ by fin_cases i <;> exact evenOddSums_liftFromTwoDim _ _ _) hpair
  · rw [← range_vec_eq_insert_seven]
    exact infFixSet_eq_of_twoDimFixSet_eq_range hθ lam hsym v
      (fun i ↦ by
        fin_cases i <;>
          first | exact hd1 | exact hd2 | exact hd3 |
            exact hp4 | exact hp5 | exact hp6 | exact hp7)
      (by rw [hW, range_vec_eq_insert_seven]) _
      (fun i ↦ by fin_cases i <;> rfl)

/-! ### Intended-domain non-vacuity: concrete `PosL1` sequences realizing the 7-point regime -/

/-- Explicit symmetric geometric sequence in `PosL1`: `λ_{2j} = λ_{2j+1} = L / 2^{j+1}`,
having `oddSum = evenSum = L` for every `L > 0`. -/
noncomputable def geometricPosL1 {L : ℝ} (hL : 0 < L) : PosL1 :=
  PosL1.mkOfSummable
    (fun k ↦ L * (1 / 2 : ℝ) ^ (k / 2 + 1))
    (fun k ↦ mul_pos hL (pow_pos (by norm_num) _))
    (by
      have hgeom : Summable (fun j : ℕ ↦ (L * (1 / 2 : ℝ)) * (1 / 2 : ℝ) ^ j) :=
        summable_geometric_two.mul_left (L * (1 / 2 : ℝ))
      have heven : Summable (fun j : ℕ ↦ L * (1 / 2 : ℝ) ^ ((2 * j) / 2 + 1)) := by
        have hfun : (fun j : ℕ ↦ L * (1 / 2 : ℝ) ^ ((2 * j) / 2 + 1)) =
            fun j : ℕ ↦ (L * (1 / 2 : ℝ)) * (1 / 2 : ℝ) ^ j := by
          ext j; have hd : (2 * j) / 2 = j := by omega
          rw [hd, pow_succ']; ring
        rw [hfun]; exact hgeom
      have hodd : Summable (fun j : ℕ ↦ L * (1 / 2 : ℝ) ^ ((2 * j + 1) / 2 + 1)) := by
        have hfun : (fun j : ℕ ↦ L * (1 / 2 : ℝ) ^ ((2 * j + 1) / 2 + 1)) =
            fun j : ℕ ↦ (L * (1 / 2 : ℝ)) * (1 / 2 : ℝ) ^ j := by
          ext j; have hd : (2 * j + 1) / 2 = j := by omega
          rw [hd, pow_succ']; ring
        rw [hfun]; exact hgeom
      exact Summable.even_add_odd heven hodd)

theorem geometricPosL1_oddSum {L : ℝ} (hL : 0 < L) :
    (geometricPosL1 hL).oddSum = L := by
  rw [PosL1.oddSum_def]
  have h1 : (fun j : ℕ ↦ (geometricPosL1 hL).1 (2 * j)) =
      fun j : ℕ ↦ (L * (1 / 2 : ℝ)) * (1 / 2 : ℝ) ^ j := by
    ext j
    simp only [geometricPosL1, PosL1.mkOfSummable_apply]
    have hdiv : 2 * j / 2 = j := by omega
    rw [hdiv, pow_succ']
    ring
  rw [h1, tsum_mul_left, tsum_geometric_two]
  ring

theorem geometricPosL1_evenSum {L : ℝ} (hL : 0 < L) :
    (geometricPosL1 hL).evenSum = L := by
  rw [PosL1.evenSum_def]
  have h1 : (fun j : ℕ ↦ (geometricPosL1 hL).1 (2 * j + 1)) =
      fun j : ℕ ↦ (L * (1 / 2 : ℝ)) * (1 / 2 : ℝ) ^ j := by
    ext j
    simp only [geometricPosL1, PosL1.mkOfSummable_apply]
    have hdiv : (2 * j + 1) / 2 = j := by omega
    rw [hdiv, pow_succ']
    ring
  rw [h1, tsum_mul_left, tsum_geometric_two]
  ring

theorem geometricPosL1_sym {L : ℝ} (hL : 0 < L) :
    (geometricPosL1 hL).oddSum = (geometricPosL1 hL).evenSum := by
  rw [geometricPosL1_oddSum, geometricPosL1_evenSum]

/-- Concrete parameter pair in the maximal 7-fixed-point regime `A_{3,4}`: `θ = 22.5`, `L = 157`. -/
theorem witness_regionA34_seven_fixed_points :
    ((45 / 2 : ℝ), (157 : ℝ)) ∈ regionA34 := by
  rw [mem_regionA34_iff]
  have hC : thetaCrit < 45 / 2 := by
    rw [thetaCrit_def]
    have hsq : (8 * Real.sqrt 2) ^ 2 < (27 / 2 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hnn : 0 ≤ 8 * Real.sqrt 2 := by positivity
    nlinarith
  have hL1 : lHat₁ (45 / 2) < 157 := by
    rw [lHat₁_def]
    have hrad : (45 / 2 : ℝ) ^ 2 - 18 * (45 / 2) + 17 = 473 / 4 := by norm_num
    rw [hrad]
    have hrt : (10.8 : ℝ) < Real.sqrt (473 / 4) := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  have hP : (157 : ℝ) < (45 / 2 + 3) ^ 2 / 4 := by norm_num
  exact ⟨hC, hL1, hP⟩

/-- Intended-domain witness instantiating `theorem1_regionA34` directly on the infinite-dimensional
sequence `lam = geometricPosL1 (L := 157)` with `θ = 45 / 2`, producing 7 pairwise distinct fixed
points in `PosL1`. -/
theorem witness_infOperator_seven_fixed_points :
    let hθ : (0 : ℝ) < 45 / 2 := by norm_num
    let lam : PosL1 := geometricPosL1 (by norm_num : (0 : ℝ) < 157)
    ∃ P : Fin 7 → PosL1, Pairwise (fun i j ↦ P i ≠ P j) ∧
      infFixSet hθ lam = Set.range P := by
  intro hθ lam
  have hp : ((45 / 2 : ℝ), lam.oddSum) ∈ regionA34 := by
    dsimp only [lam]
    rw [geometricPosL1_oddSum]
    exact witness_regionA34_seven_fixed_points
  obtain ⟨x₁, x₂, x₃, hx₁, hx₁₂, hx₂₃, hp4, hp5, hp6, hp7, hpair, hset⟩ :=
    theorem1_regionA34 hθ lam (geometricPosL1_sym _) hp
  refine ⟨![liftFromTwoDim lam (x₁, x₁) ((mem_posQuad_iff).mpr ⟨hx₁, hx₁⟩),
    liftFromTwoDim lam (x₂, x₂) ((mem_posQuad_iff).mpr ⟨lt_trans hx₁ hx₁₂, lt_trans hx₁ hx₁₂⟩),
    liftFromTwoDim lam (x₃, x₃) ((mem_posQuad_iff).mpr
      ⟨lt_trans (lt_trans hx₁ hx₁₂) hx₂₃, lt_trans (lt_trans hx₁ hx₁₂) hx₂₃⟩),
    liftFromTwoDim lam (offDiagP₁ (45 / 2) lam.oddSum) hp4,
    liftFromTwoDim lam (offDiagP₂ (45 / 2) lam.oddSum) hp5,
    liftFromTwoDim lam (offDiagP₃ (45 / 2) lam.oddSum) hp6,
    liftFromTwoDim lam (offDiagP₄ (45 / 2) lam.oddSum) hp7], hpair, ?_⟩
  rw [hset]
  ext x
  simp only [mem_insert_iff, mem_singleton_iff, mem_range]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨5, rfl⟩
    · exact ⟨6, rfl⟩
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp

/-! ### Machine-checked counterexamples for `README.md#formalization-notes` -/

/-- Counterexample showing that at `θ = 19`, `L = 98` (`(19, 98) ∈ A_{1,4}`), the printed pair
`(x₁, x₂)` with `x₁,₂ = (√L + √(L - 4(θ - 1)) ± √(2L - 4θ + 2√(L² - 4(θ - 1)L))) / 2` is not a
fixed point of `twoDimOperator 19 98 98`. -/
theorem erratum1_printed_x1_x2_not_fixed :
    let θ : ℝ := 19
    let L : ℝ := 98
    let a := Real.sqrt L + Real.sqrt (L - 4 * (θ - 1))
    let b := Real.sqrt (2 * L - 4 * θ + 2 * Real.sqrt (L ^ 2 - 4 * (θ - 1) * L))
    let x₁ := (a + b) / 2
    let x₂ := (a - b) / 2
    twoDimOperator θ L L (x₁, x₂) ≠ (x₁, x₂) := by
  intro θ L a b x₁ x₂ hfix
  have hfst := congrArg Prod.fst hfix
  have hsnd := congrArg Prod.snd hfix
  simp only [twoDimOperator_fst, twoDimOperator_snd] at hfst hsnd
  have hsum : x₁ + x₂ = a := by dsimp [x₁, x₂]; ring
  have hprod : x₁ * x₂ = 1 := by
    have ha2 : a ^ 2 = 2 * L - 4 * θ + 4 + 2 * Real.sqrt (L ^ 2 - 4 * (θ - 1) * L) := by
      dsimp [a, θ, L]
      have hsq1 : Real.sqrt 98 ^ 2 = 98 := Real.sq_sqrt (by norm_num)
      have hsq2 : Real.sqrt (98 - 4 * (19 - 1)) ^ 2 = 26 := by
        have hsub : (98 : ℝ) - 4 * (19 - 1) = 26 := by norm_num
        rw [hsub]; exact Real.sq_sqrt (by norm_num)
      have hmul : Real.sqrt 98 * Real.sqrt (98 - 4 * (19 - 1)) =
          Real.sqrt (98 ^ 2 - 4 * (19 - 1) * 98) := by
        rw [← Real.sqrt_mul (by norm_num)]; congr 1; norm_num
      nlinarith [hsq1, hsq2, hmul]
    have hb2 : b ^ 2 = 2 * L - 4 * θ + 2 * Real.sqrt (L ^ 2 - 4 * (θ - 1) * L) := by
      dsimp [b, θ, L]
      exact Real.sq_sqrt (by positivity)
    dsimp [x₁, x₂]
    nlinarith [ha2, hb2]
  have hs98_lo : (9.8 : ℝ) < Real.sqrt 98 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs98_hi : Real.sqrt 98 < 9.9 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs26_lo : (5.0 : ℝ) < Real.sqrt (98 - 4 * (19 - 1)) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs26_hi : Real.sqrt (98 - 4 * (19 - 1)) < 5.1 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have ha_lo : 14.8 < a := by dsimp [a, θ, L]; linarith
  have ha_hi : a < 15.0 := by dsimp [a, θ, L]; linarith
  have hden : 0 < 1 + θ + x₁ + x₂ := by dsimp [θ]; linarith
  have htotal : x₁ + x₂ = L * ((1 + x₁) ^ 2 + (1 + x₂) ^ 2) / (1 + θ + x₁ + x₂) ^ 2 := by
    have hadd : x₁ + x₂ = L * ((1 + x₁) / (1 + θ + x₁ + x₂)) ^ 2 +
        L * ((1 + x₂) / (1 + θ + x₁ + x₂)) ^ 2 := by linarith
    rw [hadd]
    simp only [div_pow]
    ring
  have hnum_eq : (1 + x₁) ^ 2 + (1 + x₂) ^ 2 = a ^ 2 + 2 * a := by nlinarith [hsum, hprod]
  rw [hsum, hnum_eq] at htotal
  have hden_eq : 1 + θ + x₁ + x₂ = 20 + a := by dsimp [θ]; linarith
  rw [hden_eq] at htotal
  have hmul : a * (20 + a) ^ 2 = 98 * (a ^ 2 + 2 * a) := by
    have hne : (20 + a) ^ 2 ≠ 0 := by positivity
    have h1 := (eq_div_iff hne).mp htotal
    dsimp [L] at h1
    linarith
  nlinarith

/-- Counterexample showing that at `θ = 19` and `L = 125 = lHat₁ 19`, `L` lies outside the open
interval `Ioo (lHat₁ 19) (lHat₂ 19)`, yet `diagMap 19 125` has two distinct positive fixed points
(`5 / 4` and `5`). -/
theorem erratum2_endpoint_two_diag_fixed_points :
    lHat₁ 19 = 125 ∧
      (125 : ℝ) ∉ Ioo (lHat₁ 19) (lHat₂ 19) ∧
      (5 / 4 : ℝ) ∈ diagFixSet 19 125 ∧
      (5 : ℝ) ∈ diagFixSet 19 125 ∧
      (5 / 4 : ℝ) ≠ 5 := by
  have hL1 : lHat₁ 19 = 125 := by
    rw [lHat₁_def]
    have hrad : (19 : ℝ) ^ 2 - 18 * 19 + 17 = 36 := by norm_num
    rw [hrad]
    have h6 : Real.sqrt 36 = 6 := by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num
    rw [h6]; norm_num
  refine ⟨hL1, ?_, ?_, ?_, by norm_num⟩
  · simp [hL1]
  · rw [mem_diagFixSet_iff, diagMap_def]; norm_num
  · rw [mem_diagFixSet_iff, diagMap_def]; norm_num

/-- Counterexample showing that at `θ = 10` and `L = 169 / 4 = (10 + 3)² / 4`, `(10, 169/4)` lies
in `PosQuad` and fails the strict inequality `L > (θ + 3)² / 4`, yet belongs to `regionA12` with
1 diagonal and 2 off-diagonal fixed points. -/
theorem erratum3_parabola_boundary_mem_regionA12 :
    let θ : ℝ := 10
    let L : ℝ := (10 + 3) ^ 2 / 4
    (θ, L) ∈ PosQuad ∧
      ¬ (L > (θ + 3) ^ 2 / 4) ∧
      (θ, L) ∈ regionA12 ∧
      ∃ x₁ : ℝ, 0 < x₁ ∧
        Pairwise (fun i j : Fin 3 ↦
          ![(x₁, x₁), offDiagP₁ θ L, offDiagP₂ θ L] i ≠
          ![(x₁, x₁), offDiagP₁ θ L, offDiagP₂ θ L] j) ∧
        twoDimFixSet θ L = {(x₁, x₁), offDiagP₁ θ L, offDiagP₂ θ L} := by
  intro θ L
  have hmem : (θ, L) ∈ regionA12 :=
    (mem_regionA12_iff).mpr (Or.inr (Or.inl ⟨by norm_num, by norm_num, le_rfl⟩))
  refine ⟨(mem_posQuad_iff).mpr ⟨by norm_num, by norm_num⟩, by norm_num, hmem,
    lemma4_regionA12 hmem⟩

end

end Papers.arxiv_2412_06443
