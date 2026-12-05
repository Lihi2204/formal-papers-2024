module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Miranda, "Cobordism of domes over
   curves", arXiv:2408.02517, https://arxiv.org/abs/2408.02517, DOI:
   https://doi.org/10.1090/proc/17333. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2408_02517/README.md.
-/

public import Papers.arxiv_2408_02517.Defs
public import Papers.arxiv_2408_02517.PolygonScheme
public import Papers.arxiv_2408_02517.PolyhedronIsotropy

/-!
# Combinatorial Triangle Collapse and Restriction on Polyhedron Schemes

This module formalizes the combinatorial collapse of an oriented genus-$m$ graph surface and
sample polyhedron along a boundary triangle, together with the restriction property for
realizations in $\mathbb{E}^S/\mathcal{E}$ and tangent vectors in $T_q(\mathbb{E}^S/\mathcal{E})$,
from Section 3 of Robert Miranda's *Cobordism of Domes
Over Curves* (arXiv:2408.02517).

## Main declarations

* Edge inclusion into the uncollapsed surface: `collapseEdgeIncl` and
  `collapseEdgeIncl_injective`.
* Collapsed graph surface and sample polyhedron: `orientedGraphSurfaceCollapse` and
  `samplePolyhedronCollapse`.
* Restriction of schemes and tangent spaces (`Lemma 3.2`): `collapse_restrict_polyhedronScheme`,
  `collapse_restrict_polyhedronScheme_apply`, `collapse_restrict_polyhedronTangentSpace`,
  `collapse_restrict_polyhedronTangentSpace_apply`, and `unitPrism_collapse_witness`.

## Source correspondence

Corresponds to `dome-cobordism.tex`:
* Section 3 (`lines 231–252`): `collapseEdgeIncl`,
  `collapseEdgeIncl_injective`, `orientedGraphSurfaceCollapse`, `samplePolyhedronCollapse`,
  `collapse_restrict_polyhedronScheme`, `collapse_restrict_polyhedronScheme_apply`,
  `collapse_restrict_polyhedronTangentSpace`, and `collapse_restrict_polyhedronTangentSpace_apply`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2408_02517

/-! ### 1. Combinatorial Triangle Collapse and Restriction -/

section TriangleCollapse

private theorem fin3_nextIdx_ne (k : Fin 3) : nextIdx k ≠ k := by
  fin_cases k <;> decide

private theorem fin3_nextIdx_nextIdx_ne (k : Fin 3) : nextIdx (nextIdx k) ≠ k := by
  fin_cases k <;> decide

private theorem fin3_nextIdx_three (k : Fin 3) : nextIdx (nextIdx (nextIdx k)) = k := by
  fin_cases k <;> rfl

private theorem fin3_sum_eq (f : Fin 3 → ℕ) (k₀ : Fin 3) :
    (∑ k : Fin 3, f k) = f k₀ + f (nextIdx k₀) + f (nextIdx (nextIdx k₀)) := by
  have h0 : nextIdx (0 : Fin 3) = 1 := rfl; have h1 : nextIdx (1 : Fin 3) = 2 := rfl
  have h2 : nextIdx (2 : Fin 3) = 0 := rfl
  fin_cases k₀ <;> simp [Fin.sum_univ_three, h0, h1, h2] <;> omega

private theorem fin_cast_injective {a b : ℕ} (h : a = b) :
    Function.Injective (fun x : Fin a ↦ x.cast h) := fun _ _ hxy ↦
  Fin.ext (congrArg (fun z : Fin b ↦ z.1) hxy)

private def skipOne (n : ℕ) (t : Fin n) (x : Fin (n - 1)) : Fin n :=
  have hn : n = (n - 1) + 1 := by have := t.2; omega
  (Fin.succAbove (t.cast hn) x).cast hn.symm

private theorem skipOne_injective {n : ℕ} (t : Fin n) : Function.Injective (skipOne n t) := by
  intro x y hxy
  unfold skipOne at hxy
  exact Fin.succAbove_right_injective ((fin_cast_injective _) hxy)

private theorem skipOne_ne {n : ℕ} (t : Fin n) (x : Fin (n - 1)) : skipOne n t x ≠ t := by
  intro h
  unfold skipOne at h
  have hn : n = (n - 1) + 1 := by have := t.2; omega
  have h' : Fin.succAbove (t.cast hn) x = t.cast hn :=
    (fin_cast_injective hn.symm) (by simpa using h)
  exact Fin.succAbove_ne (t.cast hn) x h'

private theorem exists_skipOne_eq {n : ℕ} {t y : Fin n} (hy : y ≠ t) :
    ∃ x : Fin (n - 1), skipOne n t x = y := by
  have hn : n = (n - 1) + 1 := by have := t.2; omega
  have hy' : y.cast hn ≠ t.cast hn := fun h ↦ hy ((fin_cast_injective hn) h)
  obtain ⟨x, hx⟩ := Fin.exists_succAbove_eq hy'
  refine ⟨x, ?_⟩
  unfold skipOne
  exact (fin_cast_injective hn) (by simpa using hx)

private theorem sum_skipOne {n : ℕ} {M : Type*} [AddCommMonoid M] (t : Fin n) (f : Fin n → M) :
    (∑ x : Fin (n - 1), f (skipOne n t x)) + f t = ∑ y : Fin n, f y := by
  have hn : n = (n - 1) + 1 := by have := t.2; omega
  let f' : Fin ((n - 1) + 1) → M := fun z ↦ f (z.cast hn.symm)
  have hsum : (∑ x : Fin (n - 1), f' (Fin.succAbove (t.cast hn) x)) + f' (t.cast hn) =
      ∑ z : Fin ((n - 1) + 1), f' z := by
    rw [Fin.sum_univ_succAbove f' (t.cast hn), add_comm]
  have hrhs : (∑ z : Fin ((n - 1) + 1), f' z) = ∑ y : Fin n, f y :=
    Fintype.sum_bijective (fun z : Fin ((n - 1) + 1) ↦ z.cast hn.symm)
      ⟨fin_cast_injective hn.symm, fun y ↦ ⟨y.cast hn, by ext; rfl⟩⟩ _ _ fun _ ↦ rfl
  simpa [f', skipOne, hrhs] using hsum

private theorem two_le_of_ne_fin {n : ℕ} {a b : Fin n} (hab : a ≠ b) : 2 ≤ n := by
  by_contra hlt
  apply hab
  ext
  have ha := a.2
  have hb := b.2
  omega

private def skipTwoPred {k : ℕ} (a b : Fin (k + 2)) (hba : b ≠ a) : Fin (k + 1) :=
  if h : b.1 < a.1 then ⟨b.1, by omega⟩
  else ⟨b.1 - 1, by
    have hne : b.1 ≠ a.1 := fun h1 ↦ hba (Fin.ext h1)
    have hb := b.2; omega⟩

private theorem succAbove_skipTwoPred {k : ℕ} (a b : Fin (k + 2)) (hba : b ≠ a) :
    Fin.succAbove a (skipTwoPred a b hba) = b := by
  have hne : b.1 ≠ a.1 := fun h1 ↦ hba (Fin.ext h1)
  ext
  dsimp only [skipTwoPred]
  split_ifs with hlt
  · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_iff_succ_le.mpr (by
      simp only [Fin.le_iff_val_le_val, Fin.val_succ]; omega))]
    rfl
  · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_castSucc_iff.mpr (by
      change a < (⟨b.1 - 1, _⟩ : Fin (k + 1)).succ
      simp only [Fin.lt_def, Fin.val_succ]; omega))]
    dsimp; omega

private def skipTwo (n : ℕ) (a b : Fin n) (hab : a ≠ b) (x : Fin (n - 2)) : Fin n :=
  have hn : n = (n - 2) + 2 := by have := two_le_of_ne_fin hab; omega
  let a' : Fin ((n - 2) + 2) := a.cast hn
  let b' : Fin ((n - 2) + 2) := b.cast hn
  have hba' : b' ≠ a' := fun h ↦ hab (fin_cast_injective hn h).symm
  (Fin.succAbove a' (Fin.succAbove (skipTwoPred a' b' hba') x)).cast hn.symm

private theorem skipTwo_injective {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    Function.Injective (skipTwo n a b hab) := by
  intro x y hxy
  unfold skipTwo at hxy
  exact Fin.succAbove_right_injective (Fin.succAbove_right_injective ((fin_cast_injective _) hxy))

private theorem skipTwo_ne_left {n : ℕ} {a b : Fin n} (hab : a ≠ b) (x : Fin (n - 2)) :
    skipTwo n a b hab x ≠ a := by
  intro h
  unfold skipTwo at h
  have hn : n = (n - 2) + 2 := by have := two_le_of_ne_fin hab; omega
  let a' : Fin ((n - 2) + 2) := a.cast hn
  let b' : Fin ((n - 2) + 2) := b.cast hn
  have hba' : b' ≠ a' := fun h1 ↦ hab (fin_cast_injective hn h1).symm
  have h1 : (Fin.succAbove a' (Fin.succAbove (skipTwoPred a' b' hba') x)).cast hn.symm =
      a'.cast hn.symm := h
  exact Fin.succAbove_ne a' _ (fin_cast_injective hn.symm h1)

private theorem skipTwo_ne_right {n : ℕ} {a b : Fin n} (hab : a ≠ b) (x : Fin (n - 2)) :
    skipTwo n a b hab x ≠ b := by
  intro h
  unfold skipTwo at h
  have hn : n = (n - 2) + 2 := by have := two_le_of_ne_fin hab; omega
  let a' : Fin ((n - 2) + 2) := a.cast hn
  let b' : Fin ((n - 2) + 2) := b.cast hn
  have hba' : b' ≠ a' := fun h1 ↦ hab (fin_cast_injective hn h1).symm
  have h1 : (Fin.succAbove a' (Fin.succAbove (skipTwoPred a' b' hba') x)).cast hn.symm =
      b'.cast hn.symm := h
  have h' : Fin.succAbove a' (Fin.succAbove (skipTwoPred a' b' hba') x) =
      Fin.succAbove a' (skipTwoPred a' b' hba') :=
    (fin_cast_injective hn.symm h1).trans (succAbove_skipTwoPred a' b' hba').symm
  exact Fin.succAbove_ne _ x (Fin.succAbove_right_injective h')

private theorem exists_skipTwo_eq {n : ℕ} {a b y : Fin n} (hab : a ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) :
    ∃ x : Fin (n - 2), skipTwo n a b hab x = y := by
  have hn : n = (n - 2) + 2 := by have := two_le_of_ne_fin hab; omega
  let a' : Fin ((n - 2) + 2) := a.cast hn
  let b' : Fin ((n - 2) + 2) := b.cast hn
  let y' : Fin ((n - 2) + 2) := y.cast hn
  have hba' : b' ≠ a' := fun h ↦ hab (fin_cast_injective hn h).symm
  have hya' : y' ≠ a' := fun h ↦ hya ((fin_cast_injective hn) h)
  let b₁ : Fin ((n - 2) + 1) := skipTwoPred a' b' hba'
  have hb₁ : Fin.succAbove a' b₁ = b' := succAbove_skipTwoPred a' b' hba'
  obtain ⟨y₁, hy₁⟩ := Fin.exists_succAbove_eq hya'
  have hyb₁ : y₁ ≠ b₁ := by
    intro h
    apply hyb
    apply (fin_cast_injective hn)
    change y' = b'
    rw [← hy₁, ← hb₁, h]
  obtain ⟨x, hx⟩ := Fin.exists_succAbove_eq hyb₁
  refine ⟨x, ?_⟩
  unfold skipTwo
  apply (fin_cast_injective hn)
  change Fin.succAbove a' (Fin.succAbove b₁ x) = y'
  rw [hx, hy₁]

private def skipTwoInv {n : ℕ} {a b : Fin n} (hab : a ≠ b)
    (y : Fin n) (hy : y ≠ a ∧ y ≠ b) : Fin (n - 2) :=
  ((List.finRange (n - 2)).find? (fun x ↦ skipTwo n a b hab x == y)).get
    (List.find?_isSome.mpr (let ⟨x₀, hx₀⟩ := exists_skipTwo_eq hab hy.1 hy.2
      ⟨x₀, List.mem_finRange x₀, by simp [hx₀]⟩))

@[simp]
private theorem skipTwo_skipTwoInv {n : ℕ} {a b : Fin n} (hab : a ≠ b)
    (y : Fin n) (hy : y ≠ a ∧ y ≠ b) :
    skipTwo n a b hab (skipTwoInv hab y hy) = y := by
  have hmem : skipTwoInv hab y hy ∈
      (List.finRange (n - 2)).find? (fun x ↦ skipTwo n a b hab x == y) :=
    Option.get_mem _
  have hsome : (List.finRange (n - 2)).find? (fun x ↦ skipTwo n a b hab x == y) =
      some (skipTwoInv hab y hy) :=
    Option.mem_def.mp hmem
  have hp : (skipTwo n a b hab (skipTwoInv hab y hy) == y) = true :=
    List.find?_some (p := fun x ↦ skipTwo n a b hab x == y) hsome
  exact beq_iff_eq.mp hp

@[simp]
private theorem skipTwoInv_skipTwo {n : ℕ} {a b : Fin n} (hab : a ≠ b)
    (x : Fin (n - 2)) (hx : skipTwo n a b hab x ≠ a ∧ skipTwo n a b hab x ≠ b) :
    skipTwoInv hab (skipTwo n a b hab x) hx = x :=
  skipTwo_injective hab (skipTwo_skipTwoInv hab (skipTwo n a b hab x) hx)

private def replaceAt {α : Type*} (L : List α) (idx : ℕ) (rep : List α) : List α :=
  L.take idx ++ rep ++ L.drop (idx + 1)

private theorem replaceAt_length_pair {α : Type*} (L : List α) {idx : ℕ} (hidx : idx < L.length)
    (a b : α) :
    (replaceAt L idx [a, b]).length = L.length + 1 := by
  unfold replaceAt
  simp only [List.length_append, List.length_take, List.length_cons, List.length_nil,
    List.length_drop]
  omega

private theorem replaceAt_getElem_pair {α : Type*} (L : List α) {idx : ℕ} (hidx : idx < L.length)
    (a b : α) {r : ℕ} (hr : r < (replaceAt L idx [a, b]).length) :
    (replaceAt L idx [a, b])[r] =
      if h1 : r < idx then L[r]'(by omega)
      else if r = idx then a
      else if r = idx + 1 then b
      else L[r - 1]'(by
        have hlen := replaceAt_length_pair L hidx a b
        omega) := by
  have htake_len : (L.take idx).length = idx := List.length_take_of_le (by omega)
  have hrep : replaceAt L idx [a, b] = L.take idx ++ ([a, b] ++ L.drop (idx + 1)) := by
    simp [replaceAt, List.append_assoc]
  have hget_rep : (replaceAt L idx [a, b])[r]'hr =
      (L.take idx ++ ([a, b] ++ L.drop (idx + 1)))[r]'(hrep ▸ hr) := by
    simp only [hrep]
  rw [hget_rep]
  by_cases h1 : r < idx
  · rw [dite_eq_left h1, List.getElem_append_left (by omega)]
    exact List.getElem_take
  · rw [dite_eq_right h1]
    by_cases h2 : r = idx
    · rw [ite_eq_left h2, List.getElem_append_right (by omega)]
      simp [htake_len, h2]
    · rw [ite_eq_right h2]
      by_cases h3 : r = idx + 1
      · rw [ite_eq_left h3, List.getElem_append_right (by omega)]
        simp [htake_len, h3]
      · rw [ite_eq_right h3, List.getElem_append_right (by omega)]
        have hge2 : 2 ≤ r - (L.take idx).length := by omega
        rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_cons, List.length_nil, htake_len, List.getElem_drop]
        congr 1
        omega

private theorem replaceAt_map_pair {α β : Type*} (L : List α) (idx : ℕ) (a b : α) (f : α → β) :
    (replaceAt L idx [a, b]).map f = replaceAt (L.map f) idx [f a, f b] := by
  simp [replaceAt, List.map_append, List.map_take, List.map_drop]

private theorem list_split_at_getElem {α : Type*} (L : List α) {idx : ℕ} (hidx : idx < L.length) :
    L = L.take idx ++ [L[idx]] ++ L.drop (idx + 1) := by
  have hdrop : L.drop idx = L[idx] :: L.drop (idx + 1) := List.drop_eq_getElem_cons hidx
  calc L = L.take idx ++ L.drop idx := (List.take_append_drop idx L).symm
    _ = L.take idx ++ ([L[idx]] ++ L.drop (idx + 1)) := by rw [hdrop]; rfl
    _ = L.take idx ++ [L[idx]] ++ L.drop (idx + 1) := (List.append_assoc _ _ _).symm

private theorem replaceAt_count_pair {α : Type*} [DecidableEq α] (L : List α) {idx : ℕ}
    (hidx : idx < L.length) (a b x : α) (hx : x ≠ L[idx]) :
    (replaceAt L idx [a, b]).count x =
      L.count x + (if a = x then 1 else 0) + (if b = x then 1 else 0) := by
  have hL : L.count x =
      (L.take idx).count x + [L[idx]].count x + (L.drop (idx + 1)).count x := by
    conv_lhs => rw [list_split_at_getElem L hidx]
    simp only [List.count_append]
  have hmid0 : [L[idx]].count x = 0 := by simp [hx.symm]
  have hrep : (replaceAt L idx [a, b]).count x =
      (L.take idx).count x + [a, b].count x + (L.drop (idx + 1)).count x := by
    simp only [replaceAt, List.count_append]
  have hab : [a, b].count x = (if a = x then 1 else 0) + (if b = x then 1 else 0) := by
    simp [List.count_cons]; omega
  omega

private theorem list_map_sum_eq_fin_sum {α : Type*} (L : List α) (f : α → ℝ) :
    (L.map f).sum = ∑ k : Fin L.length, f (L[k]) := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ, ih]
    rfl

private theorem replaceAt_sum_pair {α : Type*} (L : List α) {idx : ℕ} (hidx : idx < L.length)
    (a b : α) (f : α → ℝ) :
    (∑ k : Fin (replaceAt L idx [a, b]).length, f ((replaceAt L idx [a, b])[k])) + f (L[idx]) =
      (∑ k : Fin L.length, f (L[k])) + f a + f b := by
  rw [← list_map_sum_eq_fin_sum, ← list_map_sum_eq_fin_sum]
  have hL : (L.map f).sum =
      ((L.take idx).map f).sum + f (L[idx]) + ((L.drop (idx + 1)).map f).sum := by
    conv_lhs => rw [list_split_at_getElem L hidx]
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero]
  have hrep : ((replaceAt L idx [a, b]).map f).sum =
      ((L.take idx).map f).sum + (f a + f b) + ((L.drop (idx + 1)).map f).sum := by
    simp only [replaceAt, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, add_assoc]
  linarith

private theorem count_map_eq_zero_of_ne {α : Type*} [DecidableEq α] (L : List α) (f : α → α)
    (x : α) (hne : ∀ y ∈ L, f y ≠ x) :
    (L.map f).count x = 0 := by
  rw [List.count_eq_zero, List.mem_map]
  rintro ⟨y, hy, rfl⟩
  exact hne y hy rfl

private theorem count_map_of_inj {α β : Type*} [DecidableEq α] [DecidableEq β]
    (L : List α) (f : α → β) (hf : Function.Injective f) (a : α) :
    (L.map f).count (f a) = L.count a :=
  List.count_map_of_injective L f hf a

private theorem oriented_edge_count_tri_le_one {m : ℕ} (S : OrientedGraphSurface m)
    (e : Fin S.numEdges) :
    (∑ t : Fin S.numTris, ∑ k : Fin 3, if S.tri t k = e then 1 else 0) ≤ 1 := by
  have h := S.oriented_edge_count e; omega

private theorem oriented_edge_count_bdry_le_one {m : ℕ} (S : OrientedGraphSurface m)
    (e : Fin S.numEdges) :
    (∑ i : Fin m, ((S.bdry i).map S.rev).count e) ≤ 1 := by
  have h := S.oriented_edge_count e; omega

private theorem tri_ne_rev_of_bdry_mem {m : ℕ} (S : OrientedGraphSurface m)
    {i₀ : Fin m} {j₀ : Fin (S.bdry i₀).length} (t : Fin S.numTris) (k : Fin 3) :
    S.tri t k ≠ S.rev ((S.bdry i₀)[j₀]) := by
  intro heq
  let g := (S.bdry i₀)[j₀]
  have hbdry_pos : 1 ≤ ((S.bdry i₀).map S.rev).count (S.rev g) := by
    rw [List.one_le_count_iff, List.mem_map]
    exact ⟨g, List.getElem_mem j₀.2, rfl⟩
  have hbdry_sum : 1 ≤ ∑ i : Fin m, ((S.bdry i).map S.rev).count (S.rev g) :=
    le_trans hbdry_pos
      (Finset.single_le_sum (f := fun i : Fin m ↦ ((S.bdry i).map S.rev).count (S.rev g))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀))
  have htri_pos : 1 ≤ ∑ t' : Fin S.numTris, ∑ k' : Fin 3,
      if S.tri t' k' = S.rev g then 1 else 0 := by
    have hk : 1 ≤ ∑ k' : Fin 3, if S.tri t k' = S.rev g then 1 else 0 := by
      refine le_trans ?_
        (Finset.single_le_sum (f := fun k' : Fin 3 ↦ if S.tri t k' = S.rev g then 1 else 0)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k))
      simp [g, heq]
    exact le_trans hk
      (Finset.single_le_sum
        (f := fun t' : Fin S.numTris ↦ ∑ k' : Fin 3, if S.tri t' k' = S.rev g then 1 else 0)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ t))
  have htot := S.oriented_edge_count (S.rev g)
  omega

private theorem bdry_ne_rev_of_tri {m : ℕ} (S : OrientedGraphSurface m)
    (t : Fin S.numTris) (k : Fin 3) (i : Fin m) (j : Fin (S.bdry i).length) :
    (S.bdry i)[j] ≠ S.rev (S.tri t k) := by
  intro heq
  have h := tri_ne_rev_of_bdry_mem (j₀ := j) S t k
  rw [heq, S.rev_rev] at h
  exact h rfl

private theorem tri_ne_of_ne_pair {m : ℕ} (S : OrientedGraphSurface m)
    {t t' : Fin S.numTris} {k k' : Fin 3} (hne : t ≠ t' ∨ k ≠ k') :
    S.tri t k ≠ S.tri t' k' := by
  intro heq
  let e := S.tri t' k'
  let fTri : Fin S.numTris → ℕ := fun t'' ↦ ∑ r : Fin 3, if S.tri t'' r = e then 1 else 0
  have hsum_le : (∑ t'' : Fin S.numTris, fTri t'') ≤ 1 := oriented_edge_count_tri_le_one S e
  by_cases ht : t = t'
  · subst ht
    have hk : k ≠ k' := hne.resolve_left (fun h ↦ h rfl)
    have hk_sum : fTri t ≤ 1 :=
      le_trans (Finset.single_le_sum (f := fTri) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ t))
        hsum_le
    have h1 : (if S.tri t k = e then 1 else 0) = 1 := ite_eq_left heq
    have h2 : (if S.tri t k' = e then 1 else 0) = 1 := ite_eq_left rfl
    have hpair : (if S.tri t k = e then 1 else 0) + (if S.tri t k' = e then 1 else 0) ≤ fTri t := by
      rw [← Finset.sum_pair (f := fun r : Fin 3 ↦ if S.tri t r = e then 1 else 0) hk]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    omega
  · have ht_pair : fTri t + fTri t' ≤ ∑ t'' : Fin S.numTris, fTri t'' := by
      rw [← Finset.sum_pair (f := fTri) ht]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    have h1 : 1 ≤ fTri t := by
      refine le_trans ?_
        (Finset.single_le_sum (f := fun r : Fin 3 ↦ if S.tri t r = e then 1 else 0)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k))
      simp [e, heq]
    have h2 : 1 ≤ fTri t' := by
      refine le_trans ?_
        (Finset.single_le_sum (f := fun r : Fin 3 ↦ if S.tri t' r = e then 1 else 0)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k'))
      simp [e]
    omega

private theorem list_count_eq_card_fin {α : Type*} [DecidableEq α] (L : List α) (x : α) :
    L.count x = (Finset.univ.filter (fun r : Fin L.length ↦ L[r] = x)).card := by
  conv_lhs => rw [List.count_eq_countP, ← @List.ofFn_getElem _ L, List.countP_ofFn]
  simp only [beq_iff_eq]; rfl

private theorem bdry_ne_of_ne_pair {m : ℕ} (S : OrientedGraphSurface m)
    {i i' : Fin m} {j : Fin (S.bdry i).length} {j' : Fin (S.bdry i').length}
    (hne : i ≠ i' ∨ j.1 ≠ j'.1) : (S.bdry i)[j] ≠ (S.bdry i')[j'] := by
  intro heq
  let e := S.rev ((S.bdry i')[j'])
  let fBdry : Fin m → ℕ := fun r ↦ ((S.bdry r).map S.rev).count e
  have hsum_le : (∑ r : Fin m, fBdry r) ≤ 1 := oriented_edge_count_bdry_le_one S e
  have hrev_inj : Function.Injective S.rev := Function.LeftInverse.injective S.rev_rev
  by_cases hi : i = i'
  · subst hi
    have hj : j ≠ j' := fun h ↦ (hne.resolve_left (fun h1 ↦ h1 rfl)) (congrArg Fin.val h)
    have hcount_le : fBdry i ≤ 1 :=
      le_trans (Finset.single_le_sum (f := fBdry) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
        hsum_le
    dsimp only [fBdry] at hcount_le
    rw [count_map_of_inj (S.bdry i) S.rev hrev_inj ((S.bdry i)[j'])] at hcount_le
    have h2 : 2 ≤ (S.bdry i).count ((S.bdry i)[j']) := by
      rw [list_count_eq_card_fin (S.bdry i) ((S.bdry i)[j'])]
      have hsub : ({j, j'} : Finset (Fin (S.bdry i).length)) ⊆
          Finset.univ.filter (fun r : Fin (S.bdry i).length ↦ (S.bdry i)[r] = (S.bdry i)[j']) := by
        intro r hr; rcases Finset.mem_insert.mp hr with rfl | hr'
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
        · rw [Finset.mem_singleton] at hr'; subst hr'; simp
      exact (Finset.card_pair hj).symm.trans_le (Finset.card_le_card hsub)
    omega
  · have hi_pair : fBdry i + fBdry i' ≤ ∑ r : Fin m, fBdry r := by
      rw [← Finset.sum_pair hi]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    have h1 : 1 ≤ fBdry i := by
      dsimp only [fBdry]
      rw [List.one_le_count_iff, List.mem_map]
      exact ⟨(S.bdry i)[j], List.getElem_mem j.2, by simp [e, heq]⟩
    have h2 : 1 ≤ fBdry i' := by
      dsimp only [fBdry]
      rw [List.one_le_count_iff, List.mem_map]
      exact ⟨(S.bdry i')[j'], List.getElem_mem j'.2, rfl⟩
    omega

private theorem collapse_raw_closed {m : ℕ} (S : OrientedGraphSurface m)
    (t : Fin S.numTris) (k₀ : Fin 3) (i₀ : Fin m) (j₀ : Fin (S.bdry i₀).length)
    (hmatch : (S.bdry i₀)[j₀] = S.tri t k₀) :
    let e₁ := S.tri t (nextIdx k₀)
    let e₂ := S.tri t (nextIdx (nextIdx k₀))
    let L' := replaceAt (S.bdry i₀) j₀.1 [S.rev e₂, S.rev e₁]
    ∀ r : Fin L'.length, S.dst (L'[r]) = S.src (L'[nextIdx r]) := by
  intro e₁ e₂ L' r
  let L := S.bdry i₀
  have hL_len_eq : L.length = (S.bdry i₀).length := rfl
  have hj0_lt : j₀.1 < L.length := j₀.2
  have hr_lt : r.1 < L'.length := r.2
  have hLlen : L'.length = L.length + 1 := replaceAt_length_pair L j₀.2 (S.rev e₂) (S.rev e₁)
  have hLidx : ∀ {a b : Fin L.length}, a = b → L[a] = L[b] := fun h ↦ congrArg (L[·]) h
  have hg_src : S.src (S.tri t k₀) = S.dst e₂ := by
    have h := S.tri_closed t (nextIdx (nextIdx k₀))
    rw [fin3_nextIdx_three] at h
    exact h.symm
  have hg_dst : S.dst (S.tri t k₀) = S.src e₁ := S.tri_closed t k₀
  have he12 : S.dst e₁ = S.src e₂ := S.tri_closed t (nextIdx k₀)
  have hget : ∀ (u : ℕ) (hu : u < L'.length),
      L'[u] =
        if h1 : u < j₀.1 then L[u]
        else if h2 : u = j₀.1 then S.rev e₂
        else if h3 : u = j₀.1 + 1 then S.rev e₁
        else L[u - 1]'(by omega) := fun u hu ↦ replaceAt_getElem_pair L j₀.2 _ _ hu
  have hget_lt : ∀ (u : ℕ) (hu : u < j₀.1), L'[u]'(by omega) = L[u]'(by omega) := fun u hu ↦ by
    rw [hget u (by omega)]; exact dite_eq_left hu
  have hget_eq0 : L'[j₀.1]'(by omega) = S.rev e₂ := by
    rw [hget j₀.1 (by omega), dite_eq_right (Nat.lt_irrefl _), dite_eq_left rfl]
  have hget_eq1 : L'[j₀.1 + 1]'(by omega) = S.rev e₁ := by
    rw [hget (j₀.1 + 1) (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
      dite_eq_left rfl]
  have hget_gt : ∀ (u : ℕ) (hu1 : j₀.1 + 1 < u) (hu2 : u < L'.length),
      L'[u]'hu2 = L[u - 1]'(by omega) := fun u hu1 hu2 ↦ by
    rw [hget u hu2, dite_eq_right (by omega), dite_eq_right (by omega),
      dite_eq_right (by omega)]
  have hL_congr : ∀ {a b : ℕ} (ha : a < L.length) (hb : b < L.length),
      a = b → L[a]'ha = L[b]'hb := fun _ _ h ↦ by subst h; rfl
  have hL'_congr : ∀ {a b : ℕ} (ha : a < L'.length) (hb : b < L'.length),
      a = b → L'[a]'ha = L'[b]'hb := fun _ _ h ↦ by subst h; rfl
  by_cases h1 : r.1 < j₀.1
  · have hr1 : L'[r] = L[r.1]'(by omega) := hget_lt r.1 h1
    have hnext_val : (nextIdx r).1 = r.1 + 1 := by
      rw [nextIdx_val, Nat.mod_eq_of_lt (by omega)]
    have hnext_eq : nextIdx ⟨r.1, by omega⟩ = (⟨r.1 + 1, by omega⟩ : Fin L.length) := by
      ext; rw [nextIdx_val]; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]
    have hclosed_r : S.dst (L[r.1]'(by omega)) = S.src (L[r.1 + 1]'(by omega)) := by
      have hc := S.bdry_closed i₀ ⟨r.1, by omega⟩
      rw [hLidx hnext_eq] at hc
      exact hc
    by_cases hnext_lt : r.1 + 1 < j₀.1
    · have hr2 : L'[nextIdx r] = L[r.1 + 1]'(by omega) :=
        (hL'_congr (nextIdx r).2 (by omega) hnext_val).trans (hget_lt (r.1 + 1) hnext_lt)
      rw [hr1, hr2, hclosed_r]
    · have hnext_j0 : (nextIdx r).1 = j₀.1 := by omega
      have hr2 : L'[nextIdx r] = S.rev e₂ :=
        (hL'_congr (nextIdx r).2 (by omega) hnext_j0).trans hget_eq0
      have hr1_j0 : L[r.1 + 1]'(by omega) = (S.bdry i₀)[j₀] :=
        hL_congr (by omega) j₀.2 (by omega)
      rw [hr1, hr2, hclosed_r, hr1_j0, hmatch, S.src_rev, hg_src]
  · by_cases h2 : r.1 = j₀.1
    · have hr1 : L'[r] = S.rev e₂ := (hL'_congr r.2 (by omega) h2).trans hget_eq0
      have hnext_val : (nextIdx r).1 = j₀.1 + 1 := by
        rw [nextIdx_val, Nat.mod_eq_of_lt (by omega)]; omega
      have hr2 : L'[nextIdx r] = S.rev e₁ :=
        (hL'_congr (nextIdx r).2 (by omega) hnext_val).trans hget_eq1
      rw [hr1, hr2, S.dst_rev, S.src_rev, he12]
    · by_cases h3 : r.1 = j₀.1 + 1
      · have hr1 : L'[r] = S.rev e₁ := (hL'_congr r.2 (by omega) h3).trans hget_eq1
        by_cases hlast : j₀.1 + 1 = L.length
        · have hnext_val : (nextIdx r).1 = 0 := by
            rw [nextIdx_val]; have : r.1 + 1 = L'.length := by omega
            rw [this, Nat.mod_self]
          have hclosed_j0 : S.dst (L[j₀]) = S.src (L[nextIdx j₀]) := S.bdry_closed i₀ j₀
          have hnext_j0_val : (nextIdx j₀).1 = 0 := by
            rw [nextIdx_val, hlast, Nat.mod_self]
          by_cases hj0_zero : j₀.1 = 0
          · have hr2 : L'[nextIdx r] = S.rev e₂ :=
              (hL'_congr (nextIdx r).2 (by omega) (by omega)).trans hget_eq0
            have hj0_eq : nextIdx j₀ = j₀ := Fin.ext (by omega)
            rw [hr1, hr2, S.dst_rev, S.src_rev]
            have hg_loop : S.dst (S.tri t k₀) = S.src (S.tri t k₀) := by
              have hc := hclosed_j0
              rw [hLidx hj0_eq] at hc
              change S.dst ((S.bdry i₀)[j₀]) = S.src ((S.bdry i₀)[j₀]) at hc
              rwa [hmatch] at hc
            rw [← hg_dst, hg_loop, hg_src]
          · have hr2 : L'[nextIdx r] = L[0]'(by omega) :=
              (hL'_congr (nextIdx r).2 (by omega) hnext_val).trans (hget_lt 0 (by omega))
            rw [hr1, hr2, S.dst_rev, ← hg_dst, ← hmatch]
            have hc := hclosed_j0
            have hnxt : nextIdx j₀ = (⟨0, by omega⟩ : Fin L.length) := Fin.ext hnext_j0_val
            rw [hLidx hnxt] at hc
            exact hc
        · have hnext_val : (nextIdx r).1 = j₀.1 + 2 := by
            rw [nextIdx_val, Nat.mod_eq_of_lt (by omega)]; omega
          have hr2 : L'[nextIdx r] = L[j₀.1 + 1]'(by omega) :=
            (hL'_congr (nextIdx r).2 (by omega) hnext_val).trans
              ((hget_gt (j₀.1 + 2) (by omega) (by omega)).trans
                (hL_congr (by omega) (by omega) (by omega)))
          have hc := S.bdry_closed i₀ j₀
          have hnxt : nextIdx j₀ = (⟨j₀.1 + 1, by omega⟩ : Fin L.length) := by
            ext; rw [nextIdx_val, Nat.mod_eq_of_lt (by omega)]
          rw [hLidx hnxt] at hc
          rw [hr1, hr2, S.dst_rev, ← hg_dst, ← hmatch]
          exact hc
      · have hgt : j₀.1 + 1 < r.1 := by omega
        have hr1 : L'[r] = L[r.1 - 1]'(by omega) := hget_gt r.1 hgt r.2
        by_cases hlast : r.1 + 1 = L'.length
        · have hnext_val : (nextIdx r).1 = 0 := by
            rw [nextIdx_val, hlast, Nat.mod_self]
          have hc : S.dst (L[(⟨r.1 - 1, by omega⟩ : Fin L.length)]) =
              S.src (L[nextIdx (⟨r.1 - 1, by omega⟩ : Fin L.length)]) :=
            S.bdry_closed i₀ ⟨r.1 - 1, by omega⟩
          have hnxt : nextIdx (⟨r.1 - 1, by omega⟩ : Fin L.length) =
              (⟨0, by omega⟩ : Fin L.length) := by
            ext; dsimp only; rw [nextIdx_val]; have : r.1 - 1 + 1 = L.length := by omega
            rw [this, Nat.mod_self]
          rw [hLidx hnxt] at hc
          by_cases hj0_zero : j₀.1 = 0
          · have hr2 : L'[nextIdx r] = S.rev e₂ :=
              (hL'_congr (nextIdx r).2 (by omega) (by omega)).trans hget_eq0
            have hr2_j0 : L[(⟨0, by omega⟩ : Fin L.length)] = (S.bdry i₀)[j₀] :=
              hL_congr (by omega) j₀.2 hj0_zero.symm
            rw [hr1, hr2]
            exact hc.trans (by rw [hr2_j0, hmatch, S.src_rev, hg_src])
          · have hr2 : L'[nextIdx r] = L[0]'(by omega) :=
              (hL'_congr (nextIdx r).2 (by omega) hnext_val).trans (hget_lt 0 (by omega))
            rw [hr1, hr2]; exact hc
        · have hnext_val : (nextIdx r).1 = r.1 + 1 := by
            rw [nextIdx_val, Nat.mod_eq_of_lt (by omega)]
          have hr2 : L'[nextIdx r] = L[r.1]'(by omega) :=
            (hL'_congr (nextIdx r).2 (by omega) hnext_val).trans
              ((hget_gt (r.1 + 1) (by omega) (by omega)).trans
                (hL_congr (by omega) (by omega) (by omega)))
          have hc : S.dst (L[(⟨r.1 - 1, by omega⟩ : Fin L.length)]) =
              S.src (L[nextIdx (⟨r.1 - 1, by omega⟩ : Fin L.length)]) :=
            S.bdry_closed i₀ ⟨r.1 - 1, by omega⟩
          have hnxt : nextIdx (⟨r.1 - 1, by omega⟩ : Fin L.length) =
              (⟨r.1, by omega⟩ : Fin L.length) :=
            Fin.ext (by rw [nextIdx_val]; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega)
          rw [hLidx hnxt] at hc
          rw [hr1, hr2]; exact hc

/-- Canonical inclusion of the edge set of the collapsed polyhedron (omitting the matched boundary
edge `S.surface.tri t k₀` and its reversal) into `Fin S.surface.numEdges`. -/
def collapseEdgeIncl {m : ℕ}
    (S : SamplePolyhedron m) (t : Fin S.surface.numTris) (k₀ : Fin 3) :
    Fin (S.surface.numEdges - 2) → Fin S.surface.numEdges :=
  skipTwo S.surface.numEdges (S.surface.tri t k₀)
    (S.surface.rev (S.surface.tri t k₀)) (S.surface.rev_ne (S.surface.tri t k₀)).symm

/-- The edge inclusion `collapseEdgeIncl S t k₀` is injective. -/
theorem collapseEdgeIncl_injective {m : ℕ}
    (S : SamplePolyhedron m) (t : Fin S.surface.numTris) (k₀ : Fin 3) :
    Function.Injective (collapseEdgeIncl S t k₀) :=
  skipTwo_injective _

private theorem collapse_oriented_edge_count_aux {m : ℕ} (S : OrientedGraphSurface m)
    (t : Fin S.numTris) (k₀ : Fin 3) (i₀ : Fin m) (j₀ : Fin (S.bdry i₀).length)
    (hmatch : (S.bdry i₀)[j₀] = S.tri t k₀)
    (e : Fin S.numEdges) (heg : e ≠ S.tri t k₀) (herev : e ≠ S.rev (S.tri t k₀)) :
    let e₁ := S.tri t (nextIdx k₀)
    let e₂ := S.tri t (nextIdx (nextIdx k₀))
    let rawBdry : Fin m → List (Fin S.numEdges) := fun i ↦
      if i = i₀ then replaceAt (S.bdry i₀) j₀.1 [S.rev e₂, S.rev e₁] else S.bdry i
    (∑ t' : Fin (S.numTris - 1), ∑ k : Fin 3,
      if S.tri (skipOne S.numTris t t') k = e then 1 else 0) +
      (∑ i : Fin m, ((rawBdry i).map S.rev).count e) = 1 := by
  intro e₁ e₂ rawBdry
  let g := S.tri t k₀
  have htri_sum :
      (∑ t' : Fin (S.numTris - 1), ∑ k : Fin 3,
        if S.tri (skipOne S.numTris t t') k = e then 1 else 0) +
        (∑ k : Fin 3, if S.tri t k = e then 1 else 0) =
      ∑ t_all : Fin S.numTris, ∑ k : Fin 3, if S.tri t_all k = e then 1 else 0 :=
    sum_skipOne t (fun t_all ↦ ∑ k : Fin 3, if S.tri t_all k = e then 1 else 0)
  have hft : (∑ k : Fin 3, if S.tri t k = e then 1 else 0) =
      (if e₁ = e then 1 else 0) + (if e₂ = e then 1 else 0) := by
    rw [fin3_sum_eq (fun k ↦ if S.tri t k = e then 1 else 0) k₀]
    have hg_ne : g ≠ e := heg.symm
    change (if g = e then 1 else 0) + (if e₁ = e then 1 else 0) + (if e₂ = e then 1 else 0) = _
    rw [ite_eq_right hg_ne, zero_add]
  have hbdry_i0 : ((rawBdry i₀).map S.rev).count e =
      ((S.bdry i₀).map S.rev).count e +
        ((if e₂ = e then 1 else 0) + (if e₁ = e then 1 else 0)) := by
    have hmap : (rawBdry i₀).map S.rev =
        replaceAt ((S.bdry i₀).map S.rev) j₀.1 [S.rev (S.rev e₂), S.rev (S.rev e₁)] := by
      simp only [rawBdry, ↓reduceIte, replaceAt_map_pair]
    rw [hmap, S.rev_rev, S.rev_rev]
    have hlen : j₀.1 < ((S.bdry i₀).map S.rev).length := by simp [j₀.2]
    have hget : ((S.bdry i₀).map S.rev)[j₀.1]'hlen = S.rev g := by
      rw [List.getElem_map]; exact congrArg S.rev hmatch
    rw [replaceAt_count_pair _ hlen e₂ e₁ e (by rw [hget]; exact herev), add_assoc]
  have hbdry_sum : (∑ i : Fin m, ((rawBdry i).map S.rev).count e) =
      (∑ i : Fin m, ((S.bdry i).map S.rev).count e) +
        ((if e₁ = e then 1 else 0) + (if e₂ = e then 1 else 0)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hbdry_i0]
    have hrest : ∑ i ∈ Finset.univ.erase i₀, ((rawBdry i).map S.rev).count e =
        ∑ i ∈ Finset.univ.erase i₀, ((S.bdry i).map S.rev).count e := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
      simp [rawBdry, hne]
    rw [hrest]; omega
  have horig := S.oriented_edge_count e
  omega

/-- Collapse of an oriented genus-`m` graph surface `S` at triangle `t` along its `k₀`-th edge
`g = S.tri t k₀`, matching the boundary edge `(S.bdry i₀)[j₀]`. The collapsed surface keeps all
vertices, removes triangle `t` and the oriented edge pair `{g, S.rev g}`, and replaces `g` in
`S.bdry i₀` by `[S.rev e₂, S.rev e₁]` where `e₁, e₂` are the remaining two edges of `t`. -/
def orientedGraphSurfaceCollapse {m : ℕ}
    (S : OrientedGraphSurface m) (t : Fin S.numTris) (k₀ : Fin 3) (i₀ : Fin m)
    (j₀ : Fin (S.bdry i₀).length) (hmatch : (S.bdry i₀)[j₀] = S.tri t k₀) :
    OrientedGraphSurface m :=
  let g := S.tri t k₀
  let e₁ := S.tri t (nextIdx k₀)
  let e₂ := S.tri t (nextIdx (nextIdx k₀))
  let hgrev : g ≠ S.rev g := (S.rev_ne g).symm
  let ι : Fin (S.numEdges - 2) → Fin S.numEdges := skipTwo S.numEdges g (S.rev g) hgrev
  let τ : Fin (S.numTris - 1) → Fin S.numTris := skipOne S.numTris t
  have hι_mem_rev : ∀ e' : Fin (S.numEdges - 2), S.rev (ι e') ≠ g ∧ S.rev (ι e') ≠ S.rev g := by
    intro e'
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h' := congrArg S.rev h; rw [S.rev_rev] at h'; exact skipTwo_ne_right hgrev e' h'
    · exact skipTwo_ne_left hgrev e' (Function.LeftInverse.injective S.rev_rev h)
  have htri_mem : ∀ (t' : Fin (S.numTris - 1)) (k : Fin 3),
      S.tri (τ t') k ≠ g ∧ S.tri (τ t') k ≠ S.rev g := fun t' k ↦
    ⟨tri_ne_of_ne_pair S (Or.inl (skipOne_ne t t')),
      by dsimp only [g]; rw [← hmatch]; exact tri_ne_rev_of_bdry_mem S (τ t') k⟩
  have he1_mem : e₁ ≠ g ∧ e₁ ≠ S.rev g :=
    ⟨tri_ne_of_ne_pair S (Or.inr (fin3_nextIdx_ne k₀)),
      by dsimp only [g]; rw [← hmatch]; exact tri_ne_rev_of_bdry_mem S t (nextIdx k₀)⟩
  have he2_mem : e₂ ≠ g ∧ e₂ ≠ S.rev g :=
    ⟨tri_ne_of_ne_pair S (Or.inr (fin3_nextIdx_nextIdx_ne k₀)),
      by dsimp only [g]; rw [← hmatch]; exact tri_ne_rev_of_bdry_mem S t (nextIdx (nextIdx k₀))⟩
  let rawBdry : Fin m → List (Fin S.numEdges) := fun i ↦
    if i = i₀ then replaceAt (S.bdry i₀) j₀.1 [S.rev e₂, S.rev e₁] else S.bdry i
  have hraw_mem : ∀ i (y : Fin S.numEdges), y ∈ rawBdry i → y ≠ g ∧ y ≠ S.rev g := by
    intro i y hy
    by_cases hi : i = i₀
    · subst i
      simp only [rawBdry, ↓reduceIte] at hy
      obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hy
      rw [replaceAt_getElem_pair (S.bdry i₀) j₀.2 (S.rev e₂) (S.rev e₁) hr]
      split_ifs with h1 h2 h3
      · refine ⟨?_, bdry_ne_rev_of_tri S t k₀ i₀ ⟨r, by omega⟩⟩
        dsimp only [g]; rw [← hmatch]; exact bdry_ne_of_ne_pair (j := ⟨r, by omega⟩) (j' := j₀) S
          (Or.inr (by dsimp; omega))
      · refine ⟨fun h ↦ he2_mem.2 ?_, fun h ↦ he2_mem.1 ?_⟩
        · have h' := congrArg S.rev h; rw [S.rev_rev] at h'; exact h'
        · exact Function.LeftInverse.injective S.rev_rev h
      · refine ⟨fun h ↦ he1_mem.2 ?_, fun h ↦ he1_mem.1 ?_⟩
        · have h' := congrArg S.rev h; rw [S.rev_rev] at h'; exact h'
        · exact Function.LeftInverse.injective S.rev_rev h
      · have hlen := replaceAt_length_pair (S.bdry i₀) j₀.2 (S.rev e₂) (S.rev e₁)
        refine ⟨?_, bdry_ne_rev_of_tri S t k₀ i₀ ⟨r - 1, by omega⟩⟩
        dsimp only [g]; rw [← hmatch]
        exact bdry_ne_of_ne_pair (j := ⟨r - 1, by omega⟩) (j' := j₀) S (Or.inr (by dsimp; omega))
    · simp only [rawBdry, hi, ↓reduceIte] at hy
      obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hy
      refine ⟨?_, bdry_ne_rev_of_tri S t k₀ i ⟨r, hr⟩⟩
      dsimp only [g]; rw [← hmatch]
      exact bdry_ne_of_ne_pair (j := ⟨r, hr⟩) (j' := j₀) S (Or.inl hi)
  let rev' : Fin (S.numEdges - 2) → Fin (S.numEdges - 2) := fun e' ↦
    skipTwoInv hgrev (S.rev (ι e')) (hι_mem_rev e')
  let tri' : Fin (S.numTris - 1) → Fin 3 → Fin (S.numEdges - 2) := fun t' k ↦
    skipTwoInv hgrev (S.tri (τ t') k) (htri_mem t' k)
  let bdry' : Fin m → List (Fin (S.numEdges - 2)) := fun i ↦
    (rawBdry i).pmap (fun y hy ↦ skipTwoInv hgrev y (hraw_mem i y hy)) (fun _ hy ↦ hy)
  have hbdry'_map : ∀ i, (bdry' i).map ι = rawBdry i := fun i ↦ by
    dsimp only [ι, bdry']
    rw [List.map_pmap]
    have hpmap_id : ∀ (p : Fin S.numEdges → Prop) (f : ∀ y, p y → Fin S.numEdges)
        (hf : ∀ y hy, f y hy = y) (l : List (Fin S.numEdges)) (hp : ∀ y ∈ l, p y),
        l.pmap f hp = l := fun p f hf l hp ↦ by
      induction l with
      | nil => rfl
      | cons a as ih => rw [List.pmap_cons, hf, ih]
    exact hpmap_id _ _ (fun y hy ↦ skipTwo_skipTwoInv hgrev y (hraw_mem i y hy)) _ _
  { numVerts := S.numVerts
    numEdges := S.numEdges - 2
    rev := rev'
    rev_rev := fun e' ↦ skipTwo_injective hgrev (by
      dsimp only [ι, rev']; rw [skipTwo_skipTwoInv, skipTwo_skipTwoInv, S.rev_rev])
    rev_ne := fun e' h ↦ S.rev_ne (ι e') (by
      have h' := congrArg ι h; dsimp only [ι, rev'] at h'; rw [skipTwo_skipTwoInv] at h'; exact h')
    src := fun e' ↦ S.src (ι e')
    dst := fun e' ↦ S.dst (ι e')
    src_rev := fun e' ↦ by dsimp only [ι, rev']; rw [skipTwo_skipTwoInv, S.src_rev]
    numTris := S.numTris - 1
    tri := tri'
    tri_closed := fun t' k ↦ by
      dsimp only [ι, tri']; rw [skipTwo_skipTwoInv, skipTwo_skipTwoInv]; exact S.tri_closed (τ t') k
    bdry := bdry'
    bdry_nonempty := fun i h ↦ by
      have hmap := congrArg List.length (hbdry'_map i)
      rw [h, List.map_nil, List.length_nil] at hmap
      by_cases hi : i = i₀
      · subst i; simp only [rawBdry, ↓reduceIte] at hmap
        rw [replaceAt_length_pair (S.bdry i₀) j₀.2] at hmap; omega
      · simp only [rawBdry, hi, ↓reduceIte] at hmap
        exact S.bdry_nonempty i (List.length_eq_zero_iff.mp hmap.symm)
    bdry_closed := fun i r ↦ by
      have hmap := hbdry'_map i
      have hlen : (rawBdry i).length = (bdry' i).length := by rw [← hmap, List.length_map]
      have hget : ∀ u : Fin (bdry' i).length,
          ι ((bdry' i)[u]) = (rawBdry i)[u.1]'(hlen.symm ▸ u.2) := fun u ↦ by
        have h1 : ι ((bdry' i)[u]) = ((bdry' i).map ι)[u.1]'(by simp [u.2]) :=
          (List.getElem_map (f := ι) (i := u.1) (h := by simp [u.2])).symm
        exact h1.trans (by simp [hmap])
      rw [congrArg S.dst (hget r), congrArg S.src (hget (nextIdx r))]
      have hnext : (⟨(nextIdx r).1, hlen.symm ▸ (nextIdx r).2⟩ : Fin (rawBdry i).length) =
          nextIdx ⟨r.1, hlen.symm ▸ r.2⟩ := by ext; simp [nextIdx_val, hlen]
      have hclosed_eq : ∀ (L₁ L₂ : List (Fin S.numEdges)) (hL : L₁ = L₂),
          (∀ u : Fin L₁.length, S.dst (L₁[u]) = S.src (L₁[nextIdx u])) →
          ∀ u : Fin L₂.length, S.dst (L₂[u]) = S.src (L₂[nextIdx u]) := by
        rintro L₁ _ rfl h u; exact h u
      have hclosed_raw : ∀ u : Fin (rawBdry i).length,
          S.dst ((rawBdry i)[u]) = S.src ((rawBdry i)[nextIdx u]) := by
        by_cases hi : i = i₀
        · exact hclosed_eq _ _ (ite_eq_left hi).symm (collapse_raw_closed S t k₀ i₀ j₀ hmatch)
        · exact hclosed_eq _ _ (ite_eq_right hi).symm (S.bdry_closed i)
      have hc := hclosed_raw ⟨r.1, hlen.symm ▸ r.2⟩
      exact hc.trans (congrArg (fun u : Fin (rawBdry i).length ↦ S.src ((rawBdry i)[u])) hnext.symm)
    oriented_edge_count := fun e' ↦ by
      have htri : (∑ t' : Fin (S.numTris - 1), ∑ k : Fin 3, if tri' t' k = e' then 1 else 0) =
          ∑ t' : Fin (S.numTris - 1), ∑ k : Fin 3,
            if S.tri (τ t') k = ι e' then 1 else 0 := by
        refine Finset.sum_congr rfl fun t' _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        have hiff : tri' t' k = e' ↔ S.tri (τ t') k = ι e' :=
          ⟨fun h ↦ by
              have h' := congrArg ι h
              dsimp only [ι, tri'] at h'; rw [skipTwo_skipTwoInv] at h'; exact h',
            fun h ↦ skipTwo_injective hgrev (by
              dsimp only [ι, tri']; rw [skipTwo_skipTwoInv]; exact h)⟩
        simp [hiff]
      have hbdry : (∑ i : Fin m, ((bdry' i).map rev').count e') =
          ∑ i : Fin m, ((rawBdry i).map S.rev).count (ι e') := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← count_map_of_inj ((bdry' i).map rev') ι (skipTwo_injective hgrev) e', List.map_map]
        have hcomp : ι ∘ rev' = S.rev ∘ ι := funext fun x ↦ by
          dsimp only [Function.comp_apply, ι, rev']; exact skipTwo_skipTwoInv _ _ _
        rw [hcomp, ← List.map_map, hbdry'_map i]
      rw [htri, hbdry]
      exact collapse_oriented_edge_count_aux S t k₀ i₀ j₀ hmatch (ι e')
        (skipTwo_ne_left hgrev e') (skipTwo_ne_right hgrev e') }

/-- Collapse of a sample polyhedron `S` at triangle `t` along its `k₀`-th edge matching boundary
edge `(S.surface.bdry i₀)[j₀]`, equipping `orientedGraphSurfaceCollapse` with edge lengths
restricted via `collapseEdgeIncl S t k₀`. -/
def samplePolyhedronCollapse {m : ℕ}
    (S : SamplePolyhedron m) (t : Fin S.surface.numTris) (k₀ : Fin 3) (i₀ : Fin m)
    (j₀ : Fin (S.surface.bdry i₀).length)
    (hmatch : (S.surface.bdry i₀)[j₀] = S.surface.tri t k₀) :
    SamplePolyhedron m where
  surface := orientedGraphSurfaceCollapse S.surface t k₀ i₀ j₀ hmatch
  len e' := S.len (collapseEdgeIncl S t k₀ e')
  len_pos e' := S.len_pos _
  len_rev e' := by
    have hrev : collapseEdgeIncl S t k₀
        ((orientedGraphSurfaceCollapse S.surface t k₀ i₀ j₀ hmatch).rev e') =
          S.surface.rev (collapseEdgeIncl S t k₀ e') := by
      dsimp only [collapseEdgeIncl, orientedGraphSurfaceCollapse]
      exact skipTwo_skipTwoInv _ _ _
    rw [hrev, S.len_rev]
  tri_ineq t' k := by
    have htri : ∀ r : Fin 3,
        collapseEdgeIncl S t k₀
            ((orientedGraphSurfaceCollapse S.surface t k₀ i₀ j₀ hmatch).tri t' r) =
          S.surface.tri (skipOne S.surface.numTris t t') r := fun _ ↦ by
      dsimp only [collapseEdgeIncl, orientedGraphSurfaceCollapse]
      exact skipTwo_skipTwoInv _ _ _
    rw [htri k, htri (nextIdx k), htri (nextIdx (nextIdx k))]
    exact S.tri_ineq (skipOne S.surface.numTris t t') k
  bdry_nondeg i j := by
    let ι := collapseEdgeIncl S t k₀
    let g := S.surface.tri t k₀
    let e₁ := S.surface.tri t (nextIdx k₀)
    let e₂ := S.surface.tri t (nextIdx (nextIdx k₀))
    let rawBdry : Fin m → List (Fin S.surface.numEdges) := fun i' ↦
      if i' = i₀ then replaceAt (S.surface.bdry i₀) j₀.1 [S.surface.rev e₂, S.surface.rev e₁]
      else S.surface.bdry i'
    have hmap :
        ((orientedGraphSurfaceCollapse S.surface t k₀ i₀ j₀ hmatch).bdry i).map ι = rawBdry i := by
      dsimp only [ι, collapseEdgeIncl, orientedGraphSurfaceCollapse]
      rw [List.map_pmap]
      have hpmap_id : ∀ (p : Fin S.surface.numEdges → Prop) (f : ∀ y, p y → Fin S.surface.numEdges)
          (hf : ∀ y hy, f y hy = y) (l : List (Fin S.surface.numEdges)) (hp : ∀ y ∈ l, p y),
          l.pmap f hp = l := fun p f hf l hp ↦ by
        induction l with
        | nil => rfl
        | cons a as ih => rw [List.pmap_cons, hf, ih]
      exact hpmap_id _ _ (fun _ _ ↦ skipTwo_skipTwoInv _ _ _) _ _
    have hlen : (rawBdry i).length =
        ((orientedGraphSurfaceCollapse S.surface t k₀ i₀ j₀ hmatch).bdry i).length := by
      rw [← hmap]; exact List.length_map ι
    have hget :
        ∀ u : Fin ((orientedGraphSurfaceCollapse S.surface t k₀ i₀ j₀ hmatch).bdry i).length,
          ι (((orientedGraphSurfaceCollapse S.surface t k₀ i₀ j₀ hmatch).bdry i)[u]) =
            (rawBdry i)[u.1]'(hlen.symm ▸ u.2) := fun u ↦ by
      have hu : u.1 <
          (((orientedGraphSurfaceCollapse S.surface t k₀ i₀ j₀ hmatch).bdry i).map ι).length :=
        (List.length_map ι).symm ▸ u.2
      have h1 : ι (((orientedGraphSurfaceCollapse S.surface t k₀ i₀ j₀ hmatch).bdry i)[u]) =
          (((orientedGraphSurfaceCollapse S.surface t k₀ i₀ j₀ hmatch).bdry i).map ι)[u.1]'hu :=
        (List.getElem_map (f := ι) (i := u.1) (h := hu)).symm
      exact h1.trans (by simp [hmap])
    have hsum_eq :
        (∑ k : Fin ((orientedGraphSurfaceCollapse S.surface t k₀ i₀ j₀ hmatch).bdry i).length,
          S.len (ι (((orientedGraphSurfaceCollapse S.surface t k₀ i₀ j₀ hmatch).bdry i)[k]))) =
        ∑ k : Fin (rawBdry i).length, S.len ((rawBdry i)[k]) := by
      refine Finset.sum_equiv (finCongr hlen.symm) (fun _ ↦ by simp) fun k _ ↦ ?_
      rw [hget k]; congr 1
    change
      2 * S.len (ι (((orientedGraphSurfaceCollapse S.surface t k₀ i₀ j₀ hmatch).bdry i)[j])) <
      ∑ k : Fin ((orientedGraphSurfaceCollapse S.surface t k₀ i₀ j₀ hmatch).bdry i).length,
        S.len (ι (((orientedGraphSurfaceCollapse S.surface t k₀ i₀ j₀ hmatch).bdry i)[k]))
    rw [hsum_eq, hget j]
    have hsum_congr : ∀ {L₁ L₂ : List (Fin S.surface.numEdges)}, L₁ = L₂ →
        (∑ k : Fin L₁.length, S.len (L₁[k])) = ∑ k : Fin L₂.length, S.len (L₂[k]) := by
      rintro L₁ _ rfl; rfl
    by_cases hi : i = i₀
    · have hraw_eq : rawBdry i =
          replaceAt (S.surface.bdry i₀) j₀.1 [S.surface.rev e₂, S.surface.rev e₁] :=
        ite_eq_left hi
      have hsum_rel :
          (∑ k : Fin (rawBdry i).length, S.len ((rawBdry i)[k])) + S.len g =
            (∑ k : Fin (S.surface.bdry i₀).length, S.len ((S.surface.bdry i₀)[k])) +
              S.len e₂ + S.len e₁ := by
        rw [hsum_congr hraw_eq]
        have hsp := replaceAt_sum_pair (S.surface.bdry i₀) j₀.2
          (S.surface.rev e₂) (S.surface.rev e₁) S.len
        simp only [S.len_rev] at hsp; dsimp only [g]; rw [← hmatch]; exact hsp
      have htri_g : S.len g < S.len e₁ + S.len e₂ := S.tri_ineq t k₀
      have htri_e1 : S.len e₁ < S.len e₂ + S.len g := by
        have h := S.tri_ineq t (nextIdx k₀); rw [fin3_nextIdx_three] at h; exact h
      have htri_e2 : S.len e₂ < S.len g + S.len e₁ := by
        have h := S.tri_ineq t (nextIdx (nextIdx k₀)); rw [fin3_nextIdx_three] at h; exact h
      have hget_raw : (rawBdry i)[j.1]'(hlen.symm ▸ j.2) =
          if h1 : j.1 < j₀.1 then (S.surface.bdry i₀)[j.1]'(by omega)
          else if h2 : j.1 = j₀.1 then S.surface.rev e₂
          else if h3 : j.1 = j₀.1 + 1 then S.surface.rev e₁
          else (S.surface.bdry i₀)[j.1 - 1]'(by
            have hl := replaceAt_length_pair (S.surface.bdry i₀) j₀.2
              (S.surface.rev e₂) (S.surface.rev e₁)
            rw [← hraw_eq] at hl; omega) := by
        simp only [hraw_eq]; exact replaceAt_getElem_pair (S.surface.bdry i₀) j₀.2 _ _ _
      have hlen_g : S.len (S.surface.bdry i₀)[j₀] = S.len g := congrArg S.len hmatch
      have hsum_gt :
          (∑ k : Fin (S.surface.bdry i₀).length, S.len ((S.surface.bdry i₀)[k])) <
            ∑ k : Fin (rawBdry i).length, S.len ((rawBdry i)[k]) := by linarith
      rw [hget_raw]
      split_ifs with h1 h2 h3
      · exact lt_trans (S.bdry_nondeg i₀ ⟨j.1, by omega⟩) hsum_gt
      · rw [S.len_rev]; have hb := S.bdry_nondeg i₀ j₀; have hg_pos := S.len_pos g; linarith
      · rw [S.len_rev]; have hb := S.bdry_nondeg i₀ j₀; have hg_pos := S.len_pos g; linarith
      · have hl := replaceAt_length_pair (S.surface.bdry i₀) j₀.2
          (S.surface.rev e₂) (S.surface.rev e₁)
        rw [← hraw_eq] at hl
        exact lt_trans (S.bdry_nondeg i₀ ⟨j.1 - 1, by omega⟩) hsum_gt
    · have hraw_eq : rawBdry i = S.surface.bdry i := ite_eq_right hi
      rw [hsum_congr hraw_eq]
      have hb := S.bdry_nondeg i ⟨j.1, by rw [← hraw_eq]; exact hlen.symm ▸ j.2⟩
      convert hb using 3; simp [hraw_eq]

private def pushChain {n' n : ℕ} (ι : Fin n' → Fin n) (h' : Fin n' → ℤ) (e : Fin n) : ℤ :=
  ∑ e' : Fin n', if ι e' = e then h' e' else 0

private theorem sum_pushChain_smul {n' n : ℕ} (ι : Fin n' → Fin n) (h' : Fin n' → ℤ)
    (f : Fin n → E3) :
    ∑ e : Fin n, (pushChain ι h' e : ℝ) • f e = ∑ e' : Fin n', (h' e' : ℝ) • f (ι e') := by
  have h1 : ∀ e : Fin n, (pushChain ι h' e : ℝ) • f e =
      ∑ e' : Fin n', if ι e' = e then (h' e' : ℝ) • f e else 0 := fun e ↦ by
    unfold pushChain; rw [Int.cast_sum, Finset.sum_smul]
    exact Finset.sum_congr rfl fun e' _ ↦ by split_ifs <;> simp
  simp_rw [h1]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun e' _ ↦ by simp

private theorem isOneCycle_pushChain {m : ℕ} {S' S : OrientedGraphSurface m}
    (ι : Fin S'.numEdges → Fin S.numEdges)
    (hverts : S'.numVerts = S.numVerts)
    (hsrc : ∀ e', S.src (ι e') = (S'.src e').cast hverts)
    (hdst : ∀ e', S.dst (ι e') = (S'.dst e').cast hverts)
    {h' : Fin S'.numEdges → ℤ} (hh' : S'.IsOneCycle h') :
    S.IsOneCycle (pushChain ι h') := by
  intro v
  let v' : Fin S'.numVerts := v.cast hverts.symm
  have hsum : ∀ (endpt : Fin S.numEdges → Fin S.numVerts)
      (endpt' : Fin S'.numEdges → Fin S'.numVerts),
      (∀ e', endpt (ι e') = (endpt' e').cast hverts) →
      (∑ e : Fin S.numEdges, if endpt e = v then pushChain ι h' e else 0) =
        ∑ e' : Fin S'.numEdges, if endpt' e' = v' then h' e' else 0 := fun endpt endpt' hend ↦ by
    have hinner : ∀ e : Fin S.numEdges,
        (if endpt e = v then pushChain ι h' e else 0) =
          ∑ e' : Fin S'.numEdges, if ι e' = e ∧ endpt e = v then h' e' else 0 := fun e ↦ by
      unfold pushChain
      split_ifs with hv
      · exact Finset.sum_congr rfl fun e' _ ↦ by simp [hv]
      · simp [hv]
    simp_rw [hinner]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e' _ ↦ ?_
    have heq_iff : endpt (ι e') = v ↔ endpt' e' = v' := by
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · rw [hend e'] at h
        have hv1 : (endpt' e').1 = v'.1 := congrArg (fun x : Fin S.numVerts ↦ x.1) h
        exact Fin.ext hv1
      · rw [hend e', h]; exact Fin.ext rfl
    have hsingle : (∑ e : Fin S.numEdges, if ι e' = e ∧ endpt e = v then h' e' else 0) =
        if endpt (ι e') = v then h' e' else 0 := by
      rw [Finset.sum_eq_single (ι e')]
      · simp
      · intro e _ he; simp [he.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsingle]
    by_cases hv : endpt (ι e') = v
    · simp [hv, heq_iff.mp hv]
    · simp [hv, mt heq_iff.mpr hv]
  rw [hsum S.dst S'.dst hdst, hsum S.src S'.src hsrc]
  exact hh' v'

private theorem collapse_rev_incl {m : ℕ} (S : SamplePolyhedron m)
    (t : Fin S.surface.numTris) (k₀ : Fin 3) (i₀ : Fin m)
    (j₀ : Fin (S.surface.bdry i₀).length)
    (hmatch : (S.surface.bdry i₀)[j₀] = S.surface.tri t k₀)
    (e' : Fin (samplePolyhedronCollapse S t k₀ i₀ j₀ hmatch).surface.numEdges) :
    collapseEdgeIncl S t k₀
        ((samplePolyhedronCollapse S t k₀ i₀ j₀ hmatch).surface.rev e') =
      S.surface.rev (collapseEdgeIncl S t k₀ e') := by
  dsimp only [collapseEdgeIncl, samplePolyhedronCollapse, orientedGraphSurfaceCollapse]
  exact skipTwo_skipTwoInv _ _ _

private theorem collapse_tri_incl {m : ℕ} (S : SamplePolyhedron m)
    (t : Fin S.surface.numTris) (k₀ : Fin 3) (i₀ : Fin m)
    (j₀ : Fin (S.surface.bdry i₀).length)
    (hmatch : (S.surface.bdry i₀)[j₀] = S.surface.tri t k₀)
    (t' : Fin (samplePolyhedronCollapse S t k₀ i₀ j₀ hmatch).surface.numTris) (r : Fin 3) :
    collapseEdgeIncl S t k₀
        ((samplePolyhedronCollapse S t k₀ i₀ j₀ hmatch).surface.tri t' r) =
      S.surface.tri (skipOne S.surface.numTris t t') r := by
  dsimp [collapseEdgeIncl, samplePolyhedronCollapse, orientedGraphSurfaceCollapse]
  exact skipTwo_skipTwoInv _ _ _

/-- Restricting a realization `q : PolyhedronScheme S` along `collapseEdgeIncl S t k₀` yields a
realization in `PolyhedronScheme (samplePolyhedronCollapse S t k₀ i₀ j₀ hmatch)`. -/
def collapse_restrict_polyhedronScheme {m : ℕ} (S : SamplePolyhedron m)
    (t : Fin S.surface.numTris) (k₀ : Fin 3) (i₀ : Fin m)
    (j₀ : Fin (S.surface.bdry i₀).length)
    (hmatch : (S.surface.bdry i₀)[j₀] = S.surface.tri t k₀)
    (q : PolyhedronScheme S) :
    PolyhedronScheme (samplePolyhedronCollapse S t k₀ i₀ j₀ hmatch) :=
  let ι := collapseEdgeIncl S t k₀
  ⟨fun e' ↦ q.1 (ι e'), fun e' ↦ q.2.1 (ι e'),
    fun e' ↦ by dsimp only [ι]; rw [collapse_rev_incl S t k₀ i₀ j₀ hmatch e', q.2.2.1 (ι e')],
    fun t' ↦ by
      dsimp only [ι]
      rw [collapse_tri_incl S t k₀ i₀ j₀ hmatch t' 0, collapse_tri_incl S t k₀ i₀ j₀ hmatch t' 1,
        collapse_tri_incl S t k₀ i₀ j₀ hmatch t' 2]
      exact q.2.2.2.1 _,
    fun h' hh' ↦
      (sum_pushChain_smul ι h' q.1).symm.trans (q.2.2.2.2 (pushChain ι h')
        (isOneCycle_pushChain (S' := (samplePolyhedronCollapse S t k₀ i₀ j₀ hmatch).surface)
          (S := S.surface) ι rfl (fun _ ↦ rfl) (fun _ ↦ rfl) hh'))⟩

/-- The collapsed sample polyhedron has `S.surface.numEdges - 2` oriented half-edges. -/
@[simp, grind =]
theorem samplePolyhedronCollapse_numEdges {m : ℕ} (S : SamplePolyhedron m)
    (t : Fin S.surface.numTris) (k₀ : Fin 3) (i₀ : Fin m)
    (j₀ : Fin (S.surface.bdry i₀).length)
    (hmatch : (S.surface.bdry i₀)[j₀] = S.surface.tri t k₀) :
    (samplePolyhedronCollapse S t k₀ i₀ j₀ hmatch).surface.numEdges =
      S.surface.numEdges - 2 := by rfl

/-- Edgewise evaluation of `collapse_restrict_polyhedronScheme` as pullback along
`collapseEdgeIncl`. -/
@[simp, grind =]
theorem collapse_restrict_polyhedronScheme_apply {m : ℕ} (S : SamplePolyhedron m)
    (t : Fin S.surface.numTris) (k₀ : Fin 3) (i₀ : Fin m)
    (j₀ : Fin (S.surface.bdry i₀).length)
    (hmatch : (S.surface.bdry i₀)[j₀] = S.surface.tri t k₀)
    (q : PolyhedronScheme S)
    (e' : Fin (samplePolyhedronCollapse S t k₀ i₀ j₀ hmatch).surface.numEdges) :
    (collapse_restrict_polyhedronScheme S t k₀ i₀ j₀ hmatch q).1 e' =
      q.1 (collapseEdgeIncl S t k₀
        (e'.cast (samplePolyhedronCollapse_numEdges S t k₀ i₀ j₀ hmatch))) := by rfl

/-- Restricting a tangent vector `s : PolyhedronTangentSpace S q` along `collapseEdgeIncl S t k₀`
yields a tangent vector in `PolyhedronTangentSpace (samplePolyhedronCollapse S t k₀ i₀ j₀ hmatch)`
at the restricted realization `collapse_restrict_polyhedronScheme S t k₀ i₀ j₀ hmatch q`. -/
def collapse_restrict_polyhedronTangentSpace {m : ℕ} (S : SamplePolyhedron m)
    (t : Fin S.surface.numTris) (k₀ : Fin 3) (i₀ : Fin m)
    (j₀ : Fin (S.surface.bdry i₀).length)
    (hmatch : (S.surface.bdry i₀)[j₀] = S.surface.tri t k₀)
    (q : PolyhedronScheme S) (s : PolyhedronTangentSpace S q) :
    PolyhedronTangentSpace (samplePolyhedronCollapse S t k₀ i₀ j₀ hmatch)
      (collapse_restrict_polyhedronScheme S t k₀ i₀ j₀ hmatch q) :=
  let ι := collapseEdgeIncl S t k₀
  ⟨fun e' ↦ s.1 (ι e'), fun e' ↦ s.2.1 (ι e'),
    fun e' ↦ by dsimp only [ι]; rw [collapse_rev_incl S t k₀ i₀ j₀ hmatch e', s.2.2.1 (ι e')],
    fun t' ↦ by
      dsimp only [ι]
      rw [collapse_tri_incl S t k₀ i₀ j₀ hmatch t' 0, collapse_tri_incl S t k₀ i₀ j₀ hmatch t' 1,
        collapse_tri_incl S t k₀ i₀ j₀ hmatch t' 2]
      exact s.2.2.2.1 _,
    fun h' hh' ↦
      (sum_pushChain_smul ι h' s.1).symm.trans (s.2.2.2.2 (pushChain ι h')
        (isOneCycle_pushChain (S' := (samplePolyhedronCollapse S t k₀ i₀ j₀ hmatch).surface)
          (S := S.surface) ι rfl (fun _ ↦ rfl) (fun _ ↦ rfl) hh'))⟩

/-- Edgewise evaluation of `collapse_restrict_polyhedronTangentSpace` as pullback along
`collapseEdgeIncl`. -/
@[simp, grind =]
theorem collapse_restrict_polyhedronTangentSpace_apply {m : ℕ} (S : SamplePolyhedron m)
    (t : Fin S.surface.numTris) (k₀ : Fin 3) (i₀ : Fin m)
    (j₀ : Fin (S.surface.bdry i₀).length)
    (hmatch : (S.surface.bdry i₀)[j₀] = S.surface.tri t k₀)
    (q : PolyhedronScheme S) (s : PolyhedronTangentSpace S q)
    (e' : Fin (samplePolyhedronCollapse S t k₀ i₀ j₀ hmatch).surface.numEdges) :
    (collapse_restrict_polyhedronTangentSpace S t k₀ i₀ j₀ hmatch q s).1 e' =
      s.1 (collapseEdgeIncl S t k₀
        (e'.cast (samplePolyhedronCollapse_numEdges S t k₀ i₀ j₀ hmatch))) := by rfl

/-- Concrete non-vacuity witness for triangle collapse on `unitPrismPolyhedron`: collapsing the
bottom triangle along boundary edge $0$ preserves the nonzero tangent vector
`unitPrismTangentVec`. -/
theorem unitPrism_collapse_witness :
    ∃ (t : Fin unitPrismPolyhedron.surface.numTris) (k₀ : Fin 3) (i₀ : Fin 3)
      (j₀ : Fin (unitPrismPolyhedron.surface.bdry i₀).length)
      (hmatch : (unitPrismPolyhedron.surface.bdry i₀)[j₀] = unitPrismPolyhedron.surface.tri t k₀),
      collapse_restrict_polyhedronTangentSpace unitPrismPolyhedron t k₀ i₀ j₀ hmatch
        unitPrismScheme unitPrismTangentVec ≠ 0 := by
  refine ⟨⟨0, by decide⟩, 0, 0, ⟨0, by decide⟩, rfl, fun h0 ↦ ?_⟩
  obtain ⟨e', he'⟩ := exists_skipTwo_eq
    (a := unitPrismPolyhedron.surface.tri ⟨0, by decide⟩ 0)
    (b := unitPrismPolyhedron.surface.rev (unitPrismPolyhedron.surface.tri ⟨0, by decide⟩ 0))
    (y := (⟨5, by decide⟩ : Fin unitPrismPolyhedron.surface.numEdges))
    (unitPrismPolyhedron.surface.rev_ne _).symm (by decide) (by decide)
  have heval :
      (collapse_restrict_polyhedronTangentSpace unitPrismPolyhedron ⟨0, by decide⟩ 0 0
        ⟨0, by decide⟩ rfl unitPrismScheme unitPrismTangentVec).1 e' = 0 := by
    rw [h0]; rfl
  change unitPrismTangentVec.1 (skipTwo _ _ _ _ e') = 0 at heval
  rw [he'] at heval
  exact unitPrismTangentVec_edge5_ne_zero heval

end TriangleCollapse

end Papers.arxiv_2408_02517
