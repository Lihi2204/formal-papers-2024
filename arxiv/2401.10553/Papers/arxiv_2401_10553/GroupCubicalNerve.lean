module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philippe Malbos, Tanguy Massacrier, Georg
   Struth, "Single-set cubical categories and their formalisation with a proof assistant
   (extended version)", arXiv:2401.10553 (v3), https://arxiv.org/abs/2401.10553. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Defs
public import Papers.arxiv_2401_10553.ClassicalCubical

/-!
# Group Cubical Nerve for Arbitrary (Possibly Non-Abelian) Groups

This module constructs the classical cubical $\omega$-category `groupCubicalNerve G` associated
to any universe-polymorphic group `(G : Type u) [Group G]`, whose $n$-cells `NormGroupCube G n`
are basepoint-normalized cube maps `(Fin n → Bool) → G` with `val (fun _ ↦ false) = 1`.

Using left inverse normalization `(a.val (singleBool i0 α))⁻¹ * a.val (insertAt ...)` paired
with left composition multiplication `a.val (singleBool i0 true) * b.val v`, all $15$ axioms of
`ClassCubOmegaCat` hold for arbitrary non-abelian `G` (including `interchange'` for $i \neq j$).
Whenever `G` is non-abelian, `groupCubicalNerve G` refutes the $i = j$ interchange law
omitted from `SSS:DefClassCubCat` (v) (`arXiv:2401.10553v3`, L1688; Erratum 4 in
`ErrataWitnesses.lean` and `README.md#formalization-notes`).

## Main declarations

- `NormGroupCube`: normalized $n$-cube maps `(Fin n → Bool) → G` with `val (fun _ ↦ false) = 1`.
- `groupCubicalNerve`: `ClassCubOmegaCat.{u}` on `NormGroupCube G` for any `[Group G]`.
- `groupCubicalNerve_not_interchange_self`: refutation of $i = j$ interchange whenever
  `∃ x y : G, x * y ≠ y * x`.

## Source correspondence

Supports Erratum 4 for `\label{SSS:DefClassCubCat}` (v) in
`formal_arXiv_ExtendedVersion_V1.tex` (`arXiv:2401.10553v3`, L1688).

## Formalization Notes

See `ErrataWitnesses.lean` and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2401_10553

universe u

/-- Normalized $n$-cube maps `(Fin n → Bool) → G` sending the all-`false` basepoint to `1`. -/
@[ext]
structure NormGroupCube (G : Type u) [Group G] (n : ℕ) : Type u where
  /-- Values at cube vertices $v \in \{0, 1\}^n$. -/
  val : (Fin n → Bool) → G
  /-- Basepoint normalization at $(0, \dots, 0)$. -/
  val_one : val (fun _ ↦ false) = 1

private def gInsertAt {n : ℕ} (i : ℕ) (hi : i < n + 1) (α : Bool) (v : Fin n → Bool)
    (k : Fin (n + 1)) : Bool :=
  if _h1 : k.1 < i then v ⟨k.1, by omega⟩
  else if _h2 : k.1 = i then α
  else v ⟨k.1 - 1, by omega⟩

private def gRemoveAt {n : ℕ} (i : ℕ) (v : Fin (n + 1) → Bool) (k : Fin n) : Bool :=
  if _h : k.1 < i then v ⟨k.1, by omega⟩ else v ⟨k.1 + 1, by omega⟩

private def gSingleBool {n : ℕ} (i : Fin n) (α : Bool) (k : Fin n) : Bool :=
  if k = i then α else false

private lemma ext_gbool_fin {n : ℕ} (v : Fin n → Bool) {a b : ℕ} {ha : a < n} {hb : b < n}
    (h : a = b) : v ⟨a, ha⟩ = v ⟨b, hb⟩ :=
  congrArg v (Fin.ext h)

private lemma gSingleBool_false {n : ℕ} (i : Fin n) :
    gSingleBool i false = (fun _ ↦ false) := by
  ext k; simp [gSingleBool]

private lemma gSingleBool_apply {n : ℕ} (i j : Fin n) (α : Bool) :
    gSingleBool i α j = if j = i then α else false := rfl

private lemma gInsertAt_zero {n : ℕ} (i : ℕ) (hi : i < n + 1) (α : Bool) :
    gInsertAt i hi α (fun _ ↦ false) = gSingleBool ⟨i, hi⟩ α := by
  ext k; simp only [gInsertAt, gSingleBool]
  by_cases h1 : k.1 < i
  · have hne : k ≠ ⟨i, hi⟩ := fun h ↦ by subst h; simp at h1
    simp only [h1, hne, ↓reduceDIte, ↓reduceIte]
  · by_cases h2 : k.1 = i
    · obtain rfl : k = ⟨i, hi⟩ := Fin.ext h2
      simp only [Nat.lt_irrefl, ↓reduceDIte, ↓reduceIte]
    · have hne : k ≠ ⟨i, hi⟩ := fun h ↦ h2 (by rw [h])
      simp only [h1, h2, hne, ↓reduceDIte, ↓reduceIte]

private lemma gRemoveAt_zero {n : ℕ} (i : ℕ) :
    gRemoveAt i (fun _ : Fin (n + 1) ↦ false) = (fun _ ↦ false) := by
  ext k; simp only [gRemoveAt]; split_ifs <;> rfl

private lemma gInsertAt_apply_eq {n : ℕ} (i : ℕ) (hi : i < n + 1) (α : Bool)
    (v : Fin n → Bool) : gInsertAt i hi α v ⟨i, hi⟩ = α := by
  simp only [gInsertAt, Nat.lt_irrefl, ↓reduceDIte]

private lemma gInsertAt_apply_lt {n : ℕ} {i j : ℕ} (hi : i < n + 1) (hji : j < i) (α : Bool)
    (v : Fin n → Bool) : gInsertAt i hi α v ⟨j, by omega⟩ = v ⟨j, by omega⟩ := by
  simp only [gInsertAt, hji, ↓reduceDIte]

private lemma gInsertAt_apply_gt {n : ℕ} {i j : ℕ} (hi : i < n + 1) (hj : j < n + 1)
    (hij : i < j) (α : Bool) (v : Fin n → Bool) :
    gInsertAt i hi α v ⟨j, hj⟩ = v ⟨j - 1, by omega⟩ := by
  have h1 : ¬ (j < i) := by omega
  have h2 : ¬ (j = i) := by omega
  simp only [gInsertAt, h1, h2, ↓reduceDIte]

private lemma gInsertAt_gInsertAt {n : ℕ} (i j : ℕ) (hi : i < n + 1) (hj : j < n + 2)
    (hij : i < j) (α β : Bool) (v : Fin n → Bool) :
    gInsertAt j hj β (gInsertAt i hi α v) =
      gInsertAt i (by omega) α (gInsertAt (j - 1) (by omega) β v) := by
  ext k; simp only [gInsertAt]
  split_ifs <;> first | rfl | omega

private lemma gInsertAt_gRemoveAt_lt {n : ℕ} (i j : ℕ) (hi : i < n + 2) (hj : j < n + 2)
    (hij : i < j) (α : Bool) (v : Fin (n + 1) → Bool) :
    gRemoveAt j (gInsertAt i hi α v) = gInsertAt i (by omega) α (gRemoveAt (j - 1) v) := by
  ext k; have hk := k.isLt; simp only [gInsertAt, gRemoveAt]
  split_ifs <;> first | rfl | omega | exact ext_gbool_fin v (by omega)

private lemma gInsertAt_gRemoveAt_eq {n : ℕ} (i : ℕ) (hi : i < n + 1) (α : Bool)
    (v : Fin n → Bool) : gRemoveAt i (gInsertAt i hi α v) = v := by
  ext k; have hk := k.isLt; simp only [gInsertAt, gRemoveAt]
  split_ifs <;> first | omega | exact ext_gbool_fin v (by omega)

private lemma gInsertAt_gRemoveAt_gt {n : ℕ} (i j : ℕ) (hi : i < n + 2) (_hj : j < n + 1)
    (hji : j < i) (α : Bool) (v : Fin (n + 1) → Bool) :
    gRemoveAt j (gInsertAt i hi α v) = gInsertAt (i - 1) (by omega) α (gRemoveAt j v) := by
  ext k; have hk := k.isLt; simp only [gInsertAt, gRemoveAt]
  split_ifs <;> first | rfl | omega | exact ext_gbool_fin v (by omega)

private lemma gRemoveAt_gRemoveAt {n : ℕ} (i j : ℕ) (hij : i ≤ j) (v : Fin (n + 2) → Bool) :
    gRemoveAt j (gRemoveAt i v) = gRemoveAt i (gRemoveAt (j + 1) v) := by
  ext k; have hk := k.isLt; simp only [gRemoveAt]
  split_ifs <;> first | omega | exact ext_gbool_fin v (by omega)

private lemma gRemoveAt_gInsertAt_of_eq {n : ℕ} (i : Fin (n + 1)) (α : Bool)
    (v : Fin (n + 1) → Bool) (hv : v i = α) :
    gInsertAt i.1 i.2 α (gRemoveAt i.1 v) = v := by
  ext k; have hk := k.isLt; simp only [gInsertAt, gRemoveAt]
  by_cases h1 : k.1 < i.1
  · simp only [h1, ↓reduceDIte]
  · by_cases h2 : k.1 = i.1
    · obtain rfl : k = i := Fin.ext h2
      simp only [Nat.lt_irrefl, ↓reduceDIte, hv]
    · have h3 : ¬ (k.1 - 1 < i.1) := by omega
      simp only [h1, h2, h3, ↓reduceDIte]
      exact ext_gbool_fin v (by omega)

private lemma gRemoveAt_gSingleBool_eq {n : ℕ} (i : Fin (n + 1)) :
    gRemoveAt i.1 (gSingleBool i true) = (fun _ ↦ false) := by
  ext k; have hk := k.isLt; simp only [gRemoveAt, gSingleBool]
  by_cases h1 : k.1 < i.1
  · have hne : (⟨k.1, by omega⟩ : Fin (n + 1)) ≠ i := fun h ↦ by
      have := congrArg Fin.val h; simp at this; omega
    simp only [h1, hne, ↓reduceDIte, ↓reduceIte]
  · have hne : (⟨k.1 + 1, by omega⟩ : Fin (n + 1)) ≠ i := fun h ↦ by
      have := congrArg Fin.val h; simp at this; omega
    simp only [h1, hne, ↓reduceDIte, ↓reduceIte]

private lemma gInsertAt_gRemoveAt_singleBool {n : ℕ} {i0 j0 : Fin (n + 1)} (hne : i0 ≠ j0) :
    gInsertAt i0.1 i0.2 false (gRemoveAt i0.1 (gSingleBool j0 true)) = gSingleBool j0 true ∧
    gInsertAt i0.1 i0.2 true (gRemoveAt i0.1 (gSingleBool j0 true)) =
      (fun k ↦ decide (k = i0 ∨ k = j0)) := by
  have hfalse : gSingleBool j0 true i0 = false := by simp [gSingleBool, hne]
  refine ⟨gRemoveAt_gInsertAt_of_eq i0 false _ hfalse, ?_⟩
  ext k; have hk := k.isLt; have hi := i0.isLt
  simp only [gInsertAt, gRemoveAt, gSingleBool]
  by_cases h1 : k.1 < i0.1
  · have hki : k ≠ i0 := fun h ↦ by subst h; omega
    have hkj : (⟨k.1, by omega⟩ : Fin (n + 1)) = k := Fin.ext rfl
    simp only [h1, hki, hkj, ↓reduceDIte]
    by_cases h : k = j0 <;> simp [h]
  · by_cases h2 : k.1 = i0.1
    · have hki : k = i0 := Fin.ext h2
      simp [hki]
    · have hki : k ≠ i0 := fun h ↦ h2 (by rw [h])
      have hk_pos : 1 ≤ k.1 := by
        have : i0.1 < k.1 := Nat.lt_of_le_of_ne (Nat.le_of_not_lt h1) (Ne.symm h2)
        omega
      have h3 : ¬ (k.1 - 1 < i0.1) := by omega
      have hkj : (⟨k.1 - 1 + 1, by omega⟩ : Fin (n + 1)) = k :=
        Fin.ext (Nat.sub_add_cancel hk_pos)
      simp only [h1, h2, h3, hki, hkj, ↓reduceDIte]
      by_cases h : k = j0 <;> simp [h]

namespace NormGroupCube

/-- Face operation on normalized group cubical nerve cells `NormGroupCube G`. -/
def face (G : Type u) [Group G] {n : ℕ} (i : ℕ) (_hi1 : 1 ≤ i) (hin : i ≤ n + 1) (α : Bool)
    (a : NormGroupCube G (n + 1)) : NormGroupCube G n :=
  let i0 : Fin (n + 1) := ⟨i - 1, by omega⟩
  { val := fun v ↦ (a.val (gSingleBool i0 α))⁻¹ * a.val (gInsertAt (i - 1) (by omega) α v)
    val_one := by rw [gInsertAt_zero, inv_mul_cancel] }

/-- Degeneracy operation on normalized group cubical nerve cells `NormGroupCube G`. -/
def degen (G : Type u) [Group G] {n : ℕ} (i : ℕ) (_hi1 : 1 ≤ i) (_hin : i ≤ n + 1)
    (a : NormGroupCube G n) : NormGroupCube G (n + 1) :=
  { val := fun v ↦ a.val (gRemoveAt (i - 1) v)
    val_one := by rw [gRemoveAt_zero, a.val_one] }

/-- Composition operation on normalized group cubical nerve cells `NormGroupCube G`. -/
def comp (G : Type u) [Group G] {n : ℕ} (i : ℕ) (_hi1 : 1 ≤ i) (hin : i ≤ n + 1)
    (a b : NormGroupCube G (n + 1)) : NormGroupCube G (n + 1) :=
  let i0 : Fin (n + 1) := ⟨i - 1, by omega⟩
  { val := fun v ↦ if v i0 = false then a.val v else a.val (gSingleBool i0 true) * b.val v
    val_one := by simp [a.val_one] }

end NormGroupCube

/-- Canonical classical cubical $\omega$-category `groupCubicalNerve G` associated to any group
`(G : Type u) [Group G]`. -/
@[expose]
def groupCubicalNerve (G : Type u) [Group G] : ClassCubOmegaCat.{u} where
  Cell := NormGroupCube G
  face := NormGroupCube.face G
  degen := NormGroupCube.degen G
  comp i hi1 hin a b _ := NormGroupCube.comp G i hi1 hin a b
  face_comp_false' {n i} hi1 hin {a b} _ := by
    ext v; dsimp [NormGroupCube.face, NormGroupCube.comp]
    have hins : gInsertAt (i - 1) (by omega) false v ⟨i - 1, by omega⟩ = false :=
      gInsertAt_apply_eq (i - 1) (by omega) false v
    have h0 : (gSingleBool (⟨i - 1, by omega⟩ : Fin (n + 1)) false) ⟨i - 1, by omega⟩ =
        false := by
      simp [gSingleBool_apply]
    simp only [hins, h0, ↓reduceIte]
  face_comp_true' {n i} hi1 hin {a b} _ := by
    ext v; dsimp [NormGroupCube.face, NormGroupCube.comp]
    have hins : gInsertAt (i - 1) (by omega) true v ⟨i - 1, by omega⟩ = true :=
      gInsertAt_apply_eq (i - 1) (by omega) true v
    have h0 : (gSingleBool (⟨i - 1, by omega⟩ : Fin (n + 1)) true) ⟨i - 1, by omega⟩ =
        true := by
      simp [gSingleBool_apply]
    simp only [hins, h0, Bool.true_eq_false, ↓reduceIte, mul_inv_rev, mul_assoc,
      inv_mul_cancel_left]
  comp_assoc' {n i} hi1 hin {a b c} _ _ _ _ := by
    ext v; dsimp [NormGroupCube.comp]
    have hs : (gSingleBool (⟨i - 1, by omega⟩ : Fin (n + 1)) true) ⟨i - 1, by omega⟩ = true := by
      simp [gSingleBool_apply]
    by_cases hv : v ⟨i - 1, by omega⟩ = false
    · simp only [hv, ↓reduceIte]
    · have hvt : v ⟨i - 1, by omega⟩ = true := Bool.eq_true_of_not_eq_false hv
      simp only [hvt, hs, Bool.true_eq_false, ↓reduceIte, mul_assoc]
  comp_degen_right' {n i} hi1 hin a _ := by
    ext v; dsimp [NormGroupCube.comp, NormGroupCube.degen, NormGroupCube.face]
    by_cases hv : v ⟨i - 1, by omega⟩ = false
    · simp only [hv, ↓reduceIte]
    · have hvt : v ⟨i - 1, by omega⟩ = true := Bool.eq_true_of_not_eq_false hv
      simp only [hvt, Bool.true_eq_false, ↓reduceIte]
      rw [gRemoveAt_gInsertAt_of_eq ⟨i - 1, by omega⟩ true v hvt, mul_inv_cancel_left]
  degen_comp_left' {n i} hi1 hin a _ := by
    ext v; dsimp [NormGroupCube.comp, NormGroupCube.degen, NormGroupCube.face]
    have hsingle : gRemoveAt (i - 1) (gSingleBool (⟨i - 1, by omega⟩ : Fin (n + 1)) true) =
        (fun _ ↦ false) := gRemoveAt_gSingleBool_eq ⟨i - 1, by omega⟩
    have hsing_val : a.val (gSingleBool (⟨i - 1, by omega⟩ : Fin (n + 1)) false) = 1 := by
      rw [gSingleBool_false, a.val_one]
    by_cases hv : v ⟨i - 1, by omega⟩ = false
    · simp only [hv, ↓reduceIte]
      rw [gRemoveAt_gInsertAt_of_eq (⟨i - 1, by omega⟩ : Fin (n + 1)) false v hv, hsing_val,
        inv_one, one_mul]
    · have hvt : v ⟨i - 1, by omega⟩ = true := Bool.eq_true_of_not_eq_false hv
      simp only [hvt, Bool.true_eq_false, ↓reduceIte]
      rw [hsingle, gInsertAt_zero, hsing_val, inv_one, one_mul, one_mul]
  face_face' {n i j} hi1 hij hjn α β a := by
    ext v; dsimp [NormGroupCube.face]
    have h1 := gInsertAt_gInsertAt (i - 1) (j - 1) (by omega) (by omega) (by omega) α β v
    have h2 : gInsertAt (j - 1) (by omega) β (gSingleBool (⟨i - 1, by omega⟩ : Fin (n + 1)) α) =
        gInsertAt (i - 1) (by omega) α (gSingleBool (⟨j - 1 - 1, by omega⟩ : Fin (n + 1)) β) := by
      rw [← gInsertAt_zero (i - 1) (by omega) α, ← gInsertAt_zero (j - 1 - 1) (by omega) β]
      exact gInsertAt_gInsertAt (i - 1) (j - 1) (by omega) (by omega) (by omega) α β _
    rw [h1, h2]
    simp only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]
  face_comp_lt' {n i j} hi1 hij hjn α {a b} h _ := by
    ext v; dsimp [NormGroupCube.face, NormGroupCube.comp]
    have hs : (gSingleBool (⟨i - 1, by omega⟩ : Fin (n + 2)) α) ⟨j - 1, by omega⟩ = false := by
      have hne : (⟨j - 1, by omega⟩ : Fin (n + 2)) ≠ ⟨i - 1, by omega⟩ := fun h' ↦ by
        have := congrArg Fin.val h'; simp at this; omega
      simp [gSingleBool, hne]
    simp only [hs, ↓reduceIte]
    rw [gInsertAt_apply_gt (i := i - 1) (j := j - 1) (by omega) (by omega) (by omega) α v]
    by_cases hv : v ⟨j - 1 - 1, by omega⟩ = false
    · simp only [hv, ↓reduceIte]
    · have hvt : v ⟨j - 1 - 1, by omega⟩ = true := Bool.eq_true_of_not_eq_false hv
      simp only [hvt, Bool.true_eq_false, ↓reduceIte]
      have hval := congrFun (congrArg NormGroupCube.val h)
        (gSingleBool (⟨i - 1, by omega⟩ : Fin (n + 1)) α)
      dsimp [NormGroupCube.face] at hval
      have hs0 : gInsertAt (j - 1) (by omega) false
          (gSingleBool (⟨i - 1, by omega⟩ : Fin (n + 1)) α) =
          gSingleBool (⟨i - 1, by omega⟩ : Fin (n + 2)) α := by
        rw [← gInsertAt_zero (n := n) (i - 1) (by omega) α,
          ← gInsertAt_zero (n := n + 1) (i - 1) (by omega) α]
        have h' := gInsertAt_gInsertAt (i - 1) (j - 1) (by omega) (by omega) (by omega) α false
          (fun _ : Fin n ↦ false)
        rw [gInsertAt_zero (n := n) (j - 1 - 1) (by omega) false, gSingleBool_false] at h'
        exact h'
      have hs1 : gInsertAt (j - 1) (by omega) true
          (gSingleBool (⟨i - 1, by omega⟩ : Fin (n + 1)) α) =
          gInsertAt (i - 1) (by omega) α
            (gSingleBool (⟨j - 1 - 1, by omega⟩ : Fin (n + 1)) true) := by
        rw [← gInsertAt_zero (i - 1) (by omega) α, ← gInsertAt_zero (j - 1 - 1) (by omega) true]
        exact gInsertAt_gInsertAt (i - 1) (j - 1) (by omega) (by omega) (by omega) α true
          (fun _ : Fin n ↦ false)
      rw [hs0, hs1, gSingleBool_false, b.val_one, inv_one, one_mul] at hval
      have heq := eq_mul_of_inv_mul_eq hval
      rw [heq, mul_assoc, mul_assoc, mul_inv_cancel_left]
  face_comp_gt' {n i j} hj1 hji hin α {a b} h _ := by
    ext v; dsimp [NormGroupCube.face, NormGroupCube.comp]
    have hs : (gSingleBool (⟨i - 1, by omega⟩ : Fin (n + 2)) α) ⟨j - 1, by omega⟩ = false := by
      have hne : (⟨j - 1, by omega⟩ : Fin (n + 2)) ≠ ⟨i - 1, by omega⟩ := fun h' ↦ by
        have := congrArg Fin.val h'; simp at this; omega
      simp [gSingleBool, hne]
    simp only [hs, ↓reduceIte]
    rw [gInsertAt_apply_lt (i := i - 1) (j := j - 1) (by omega) (by omega) α v]
    by_cases hv : v ⟨j - 1, by omega⟩ = false
    · simp only [hv, ↓reduceIte]
    · have hvt : v ⟨j - 1, by omega⟩ = true := Bool.eq_true_of_not_eq_false hv
      simp only [hvt, Bool.true_eq_false, ↓reduceIte]
      have hval := congrFun (congrArg NormGroupCube.val h)
        (gSingleBool (⟨i - 2, by omega⟩ : Fin (n + 1)) α)
      dsimp [NormGroupCube.face] at hval
      have hs0 : gInsertAt (j - 1) (by omega) false
          (gSingleBool (⟨i - 2, by omega⟩ : Fin (n + 1)) α) =
          gSingleBool (⟨i - 1, by omega⟩ : Fin (n + 2)) α := by
        have h_eq : gSingleBool (⟨i - 2, by omega⟩ : Fin (n + 1)) α =
            gInsertAt (i - 1 - 1) (by omega) α (fun _ : Fin n ↦ false) := by
          rw [gInsertAt_zero]; congr 1
        rw [h_eq, ← gInsertAt_zero (n := n + 1) (i - 1) (by omega) α]
        have h' := gInsertAt_gInsertAt (j - 1) (i - 1) (by omega) (by omega) (by omega) false α
          (fun _ : Fin n ↦ false)
        rw [gInsertAt_zero (n := n) (j - 1) (by omega) false, gSingleBool_false] at h'
        exact h'.symm
      have hs1 : gInsertAt (j - 1) (by omega) true
          (gSingleBool (⟨i - 2, by omega⟩ : Fin (n + 1)) α) =
          gInsertAt (i - 1) (by omega) α
            (gSingleBool (⟨j - 1, by omega⟩ : Fin (n + 1)) true) := by
        have h_eq : gSingleBool (⟨i - 2, by omega⟩ : Fin (n + 1)) α =
            gInsertAt (i - 1 - 1) (by omega) α (fun _ : Fin n ↦ false) := by
          rw [gInsertAt_zero]; congr 1
        rw [h_eq, ← gInsertAt_zero (n := n) (j - 1) (by omega) true]
        exact (gInsertAt_gInsertAt (j - 1) (i - 1) (by omega) (by omega) (by omega) true α
          (fun _ : Fin n ↦ false)).symm
      rw [hs0, hs1, gSingleBool_false, b.val_one, inv_one, one_mul] at hval
      have heq := eq_mul_of_inv_mul_eq hval
      rw [heq, mul_assoc, mul_assoc, mul_inv_cancel_left]
  interchange' {n i j} hi1 hin hj1 hjn hij {a b c d} hab _ hac _ _ _ := by
    ext v; dsimp [NormGroupCube.comp]
    have hne : (⟨i - 1, by omega⟩ : Fin (n + 1)) ≠ ⟨j - 1, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; simp at this; exact hij (by omega)
    have hsi : (gSingleBool (⟨j - 1, by omega⟩ : Fin (n + 1)) true) ⟨i - 1, by omega⟩ =
        false := by
      simp [gSingleBool, hne]
    have hsj : (gSingleBool (⟨i - 1, by omega⟩ : Fin (n + 1)) true) ⟨j - 1, by omega⟩ =
        false := by
      simp [gSingleBool, hne.symm]
    by_cases hvj : v ⟨j - 1, by omega⟩ = false <;> by_cases hvi : v ⟨i - 1, by omega⟩ = false
    · simp only [hvj, hvi, ↓reduceIte]
    · have hvit : v ⟨i - 1, by omega⟩ = true := Bool.eq_true_of_not_eq_false hvi
      simp only [hvj, hvit, hsj, Bool.true_eq_false, ↓reduceIte]
    · have hvjt : v ⟨j - 1, by omega⟩ = true := Bool.eq_true_of_not_eq_false hvj
      simp only [hvjt, hvi, hsi, Bool.true_eq_false, ↓reduceIte]
    · have hvjt : v ⟨j - 1, by omega⟩ = true := Bool.eq_true_of_not_eq_false hvj
      have hvit : v ⟨i - 1, by omega⟩ = true := Bool.eq_true_of_not_eq_false hvi
      simp only [hvjt, hvit, hsi, hsj, Bool.true_eq_false, ↓reduceIte]
      have h1 := gInsertAt_gRemoveAt_singleBool hne
      have h2 := gInsertAt_gRemoveAt_singleBool hne.symm
      have hab_val := congrFun (congrArg NormGroupCube.val hab)
        (gRemoveAt (i - 1) (gSingleBool (⟨j - 1, by omega⟩ : Fin (n + 1)) true))
      have hac_val := congrFun (congrArg NormGroupCube.val hac)
        (gRemoveAt (j - 1) (gSingleBool (⟨i - 1, by omega⟩ : Fin (n + 1)) true))
      dsimp [NormGroupCube.face] at hab_val hac_val
      have hor : (fun k : Fin (n + 1) ↦ decide (k = ⟨i - 1, by omega⟩ ∨ k = ⟨j - 1, by omega⟩)) =
          (fun k : Fin (n + 1) ↦ decide (k = ⟨j - 1, by omega⟩ ∨ k = ⟨i - 1, by omega⟩)) := by
        ext k; simp [or_comm]
      rw [h1.1, h1.2, gSingleBool_false, b.val_one, inv_one, one_mul] at hab_val
      rw [h2.1, h2.2, gSingleBool_false, c.val_one, inv_one, one_mul, ← hor] at hac_val
      have hmid : a.val (gSingleBool ⟨j - 1, by omega⟩ true) *
            c.val (gSingleBool ⟨i - 1, by omega⟩ true) =
          a.val (gSingleBool ⟨i - 1, by omega⟩ true) *
            b.val (gSingleBool ⟨j - 1, by omega⟩ true) :=
        (eq_mul_of_inv_mul_eq hac_val).symm.trans (eq_mul_of_inv_mul_eq hab_val)
      rw [← mul_assoc, hmid, mul_assoc]
  face_degen_lt' {n i j} hi1 hij hjn α a := by
    ext v; dsimp [NormGroupCube.face, NormGroupCube.degen]
    have hs : gRemoveAt (j - 1) (gSingleBool (⟨i - 1, by omega⟩ : Fin (n + 2)) α) =
        gSingleBool ⟨i - 1, by omega⟩ α := by
      rw [← gInsertAt_zero (i - 1) (by omega) α,
        gInsertAt_gRemoveAt_lt (i - 1) (j - 1) (by omega) (by omega) (by omega) α,
        gRemoveAt_zero, gInsertAt_zero]
    rw [gInsertAt_gRemoveAt_lt (i - 1) (j - 1) (by omega) (by omega) (by omega) α v, hs]
  face_degen_eq' {n i} hi1 hin α a := by
    ext v; dsimp [NormGroupCube.face, NormGroupCube.degen]
    rw [gInsertAt_gRemoveAt_eq (i - 1) (by omega) α v, ← gInsertAt_zero (i - 1) (by omega) α,
      gInsertAt_gRemoveAt_eq (i - 1) (by omega) α, a.val_one, inv_one, one_mul]
  face_degen_gt' {n i j} hj1 hji hin α a := by
    ext v; dsimp [NormGroupCube.face, NormGroupCube.degen]
    have hs : gRemoveAt (j - 1) (gSingleBool (⟨i - 1, by omega⟩ : Fin (n + 2)) α) =
        gSingleBool ⟨i - 1 - 1, by omega⟩ α := by
      rw [← gInsertAt_zero (i - 1) (by omega) α,
        gInsertAt_gRemoveAt_gt (i - 1) (j - 1) (by omega) (by omega) (by omega) α,
        gRemoveAt_zero, gInsertAt_zero]
    rw [gInsertAt_gRemoveAt_gt (i - 1) (j - 1) (by omega) (by omega) (by omega) α v, hs]
  degen_comp_le' {n i j} hi1 hij hjn {a b} _ _ := by
    ext v; dsimp [NormGroupCube.degen, NormGroupCube.comp]
    have hr : gRemoveAt (i - 1) v ⟨j - 1, by omega⟩ = v ⟨j, by omega⟩ := by
      simp only [gRemoveAt, show ¬ (j - 1 < i - 1) by omega, ↓reduceDIte]
      exact ext_gbool_fin v (by omega)
    have hs : gRemoveAt (i - 1) (gSingleBool (⟨j, by omega⟩ : Fin (n + 2)) true) =
        gSingleBool ⟨j - 1, by omega⟩ true := by
      ext k; have hk := k.isLt; simp only [gRemoveAt, gSingleBool_apply]
      by_cases h1 : k.1 < i - 1
      · have hne1 : (⟨k.1, by omega⟩ : Fin (n + 2)) ≠ ⟨j, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val h; simp at this; omega
        have hne2 : k ≠ ⟨j - 1, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val h; simp at this; omega
        simp only [h1, hne1, hne2, ↓reduceDIte, ↓reduceIte]
      · have heq : (⟨k.1 + 1, by omega⟩ : Fin (n + 2)) = ⟨j, by omega⟩ ↔
            k = ⟨j - 1, by omega⟩ := by
          simp only [Fin.ext_iff]; omega
        simp only [h1, heq, ↓reduceDIte]
    rw [hr, hs]
  degen_comp_gt' {n i j} hj1 hji hin {a b} _ _ := by
    ext v; dsimp [NormGroupCube.degen, NormGroupCube.comp]
    have hr : gRemoveAt (i - 1) v ⟨j - 1, by omega⟩ = v ⟨j - 1, by omega⟩ := by
      simp only [gRemoveAt, show j - 1 < i - 1 by omega, ↓reduceDIte]
    have hs : gRemoveAt (i - 1) (gSingleBool (⟨j - 1, by omega⟩ : Fin (n + 2)) true) =
        gSingleBool ⟨j - 1, by omega⟩ true := by
      ext k; have hk := k.isLt; simp only [gRemoveAt, gSingleBool_apply]
      by_cases h1 : k.1 < i - 1
      · have heq : (⟨k.1, by omega⟩ : Fin (n + 2)) = ⟨j - 1, by omega⟩ ↔
            k = ⟨j - 1, by omega⟩ := by
          simp only [Fin.ext_iff]
        simp only [h1, heq, ↓reduceDIte]
      · have hne1 : (⟨k.1 + 1, by omega⟩ : Fin (n + 2)) ≠ ⟨j - 1, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val h; simp at this; omega
        have hne2 : k ≠ ⟨j - 1, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val h; simp at this; omega
        simp only [h1, hne1, hne2, ↓reduceDIte, ↓reduceIte]
    rw [hr, hs]
  degen_degen' {n i j} hi1 hij hjn a := by
    obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    ext v; dsimp [NormGroupCube.degen]
    exact congrArg a.val (gRemoveAt_gRemoveAt (i - 1) j' (by omega) v)

/-- Any pair of non-commuting elements `x, y : G` produces a refutation of the `i = j`
interchange law on `groupCubicalNerve G`. -/
theorem groupCubicalNerve_not_interchange_self {G : Type u} [Group G] {x y : G}
    (hxy : x * y ≠ y * x) :
    ∃ (a b c d : (groupCubicalNerve G).Cell 1)
      (hab : (groupCubicalNerve G).face 1 (le_refl _) (le_refl _) true a =
        (groupCubicalNerve G).face 1 (le_refl _) (le_refl _) false b)
      (hcd : (groupCubicalNerve G).face 1 (le_refl _) (le_refl _) true c =
        (groupCubicalNerve G).face 1 (le_refl _) (le_refl _) false d)
      (hac : (groupCubicalNerve G).face 1 (le_refl _) (le_refl _) true a =
        (groupCubicalNerve G).face 1 (le_refl _) (le_refl _) false c)
      (hbd : (groupCubicalNerve G).face 1 (le_refl _) (le_refl _) true b =
        (groupCubicalNerve G).face 1 (le_refl _) (le_refl _) false d)
      (hL : (groupCubicalNerve G).face 1 (le_refl _) (le_refl _) true
          ((groupCubicalNerve G).comp 1 (le_refl _) (le_refl _) a b hab) =
        (groupCubicalNerve G).face 1 (le_refl _) (le_refl _) false
          ((groupCubicalNerve G).comp 1 (le_refl _) (le_refl _) c d hcd))
      (hR : (groupCubicalNerve G).face 1 (le_refl _) (le_refl _) true
          ((groupCubicalNerve G).comp 1 (le_refl _) (le_refl _) a c hac) =
        (groupCubicalNerve G).face 1 (le_refl _) (le_refl _) false
          ((groupCubicalNerve G).comp 1 (le_refl _) (le_refl _) b d hbd)),
      (groupCubicalNerve G).comp 1 (le_refl _) (le_refl _)
        ((groupCubicalNerve G).comp 1 (le_refl _) (le_refl _) a b hab)
        ((groupCubicalNerve G).comp 1 (le_refl _) (le_refl _) c d hcd) hL ≠
      (groupCubicalNerve G).comp 1 (le_refl _) (le_refl _)
        ((groupCubicalNerve G).comp 1 (le_refl _) (le_refl _) a c hac)
        ((groupCubicalNerve G).comp 1 (le_refl _) (le_refl _) b d hbd) hR := by
  let a : NormGroupCube G 1 := ⟨fun _ ↦ 1, rfl⟩
  let b : NormGroupCube G 1 := ⟨fun v ↦ if v 0 then x else 1, by simp⟩
  let c : NormGroupCube G 1 := ⟨fun v ↦ if v 0 then y else 1, by simp⟩
  let d : NormGroupCube G 1 := ⟨fun _ ↦ 1, rfl⟩
  have face_eq (u₁ u₂ : (groupCubicalNerve G).Cell 1) (α β : Bool) :
      (groupCubicalNerve G).face 1 (le_refl _) (le_refl _) α u₁ =
        (groupCubicalNerve G).face 1 (le_refl _) (le_refl _) β u₂ := by
    apply NormGroupCube.ext; ext v
    have h0 : v = fun _ ↦ false := Subsingleton.elim _ _
    subst h0
    dsimp [groupCubicalNerve, NormGroupCube.face]
    have hidx : (⟨0, by omega⟩ : Fin 1) = 0 := rfl
    rw [gInsertAt_zero, gInsertAt_zero, hidx, inv_mul_cancel, inv_mul_cancel]
  have hab := face_eq a b true false
  have hcd := face_eq c d true false
  have hac := face_eq a c true false
  have hbd := face_eq b d true false
  have hL := face_eq ((groupCubicalNerve G).comp 1 (le_refl _) (le_refl _) a b hab)
    ((groupCubicalNerve G).comp 1 (le_refl _) (le_refl _) c d hcd) true false
  have hR := face_eq ((groupCubicalNerve G).comp 1 (le_refl _) (le_refl _) a c hac)
    ((groupCubicalNerve G).comp 1 (le_refl _) (le_refl _) b d hbd) true false
  refine ⟨a, b, c, d, hab, hcd, hac, hbd, hL, hR, fun h ↦ hxy ?_⟩
  have hval := congrFun (congrArg NormGroupCube.val h) (fun _ ↦ true)
  dsimp [groupCubicalNerve, NormGroupCube.comp, a, b, c, d, gSingleBool] at hval
  simpa using hval

end Papers.arxiv_2401_10553
