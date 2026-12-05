module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Lages, Pedro Lopes, "On a
   Conjecture by Hayashi on Finite Connected Quandles", arXiv:2405.11660,
   https://arxiv.org/abs/2405.11660, DOI: https://doi.org/10.26493/1855-3974.3529.4e5. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Quandle.Obstructions

/-!
# Foundations, Translation Permutations, and Rehman's Obstructions

Foundational definitions and preliminary results from Lages and Lopes (`arXiv:2405.11660`),
bridging between Mathlib's left-distributive quandle convention (`x ◃ y`) and the right-quandle
convention (`i * j := j ◃ i`), establishing invariance of cycle lengths and injectivity patterns
under connectedness, the permutation-family characterization of quandles, the strict-profile Latin
criterion, Hayashi's conjecture, and Rehman's subquandle generation and $\mathrm{lcm}$
divisibility obstructions.

## Main declarations

- `Papers.«arxiv-2405.11660».rightOp`: right-quandle multiplication `i * j := j ◃ i` on any
  `[Quandle Q]`, with idempotency, unique right-invertibility, and right self-distributivity.
- `Papers.«arxiv-2405.11660».quandleEquivRightOps`: canonical equivalence between `Quandle X`
  and right-quandle binary operations on `X`.
- `Papers.«arxiv-2405.11660».rightTranslation`, `Papers.«arxiv-2405.11660».leftTranslation`,
  `Papers.«arxiv-2405.11660».rightMulGroup`: right and left translations and the right
  multiplication group of a quandle.
- `Papers.«arxiv-2405.11660».connected_rightTranslation_cycleLengths`,
  `Papers.«arxiv-2405.11660».connected_leftTranslation_injectivityPattern`: invariance of cycle
  structure and injectivity pattern across a connected quandle.
- `Papers.«arxiv-2405.11660».equivRightTranslations`: bijection between quandle structures and
  compatible families of permutations `R : X → Equiv.Perm X`.
- `Papers.«arxiv-2405.11660».isLatin_of_strictMono_profile`: strictly increasing profile implies
  a finite connected quandle is Latin.
- `Papers.«arxiv-2405.11660».HayashiConjectureProp`: Hayashi's conjecture for finite connected
  quandles.
- `Papers.«arxiv-2405.11660».rehman_compl_rightFold_eq_univ`,
  `Papers.«arxiv-2405.11660».rehman_eq_top_or_eq_top_of_union`,
  `Papers.«arxiv-2405.11660».zpowFixedPointsSubquandle`,
  `Papers.«arxiv-2405.11660».lcm_dvd_or_dvd_of_union_eq`,
  `Papers.«arxiv-2405.11660».lcm_not_dvd_max_dvd_or_dvd`: Rehman's subquandle generation and
  least-common-multiple obstructions.

## Source correspondence

`hayashi-AMC-rev2.tex` (lines 1–738):
- `\label{def:quandle}`: `rightOp`, `quandleEquivRightOps`.
- `\label{lem:connected}`: `connected_rightTranslation_cycleLengths`,
  `connected_leftTranslation_injectivityPattern`.
- `\label{thm:equivdef}`: `equivRightTranslations`, `quandle_ext_rightTranslation`.
- `\label{thm:latin}`: `isLatin_of_strictMono_profile`.
- `\label{cnj:Hayashi}`: `HayashiConjectureProp`.
- `\label{lem:reh1}`: `rehman_compl_rightFold_eq_univ`.
- `\label{lem:reh2}`: `rehman_eq_top_or_eq_top_of_union`.
- `\label{lem:reh3}`: `zpowFixedPointsSubquandle`.
- `\label{thm:generalization}`: `lcm_dvd_or_dvd_of_union_eq`.
- `\label{cor:quasihayashi}`: `lcm_not_dvd_max_dvd_or_dvd`.

## Formalization notes

None.
-/

@[expose] public section

open scoped Quandles Finset

namespace Papers.arxiv_2405_11660

/-! ### Right-Quandle Operations, Translations, and Connectedness Invariance -/

section QuandleOperations

variable {Q : Type*} [Quandle Q]

/-- Right-quandle multiplication `i * j := j ◃ i` induced by a `Quandle Q` instance. -/
def rightOp (i j : Q) : Q :=
  j ◃ i

/-- Definitional unfolding of `rightOp`. -/
theorem rightOp_def (i j : Q) : rightOp i j = j ◃ i :=
  rfl

/-- Idempotency of right-quandle multiplication: `i * i = i`. -/
@[simp, grind =] theorem rightOp_self (i : Q) : rightOp i i = i :=
  Quandle.fix (x := i)

/-- Unique right-invertibility of `rightOp`: for all `i, j : Q`, there exists a unique `x : Q`
such that `rightOp x j = i`. -/
theorem rightOp_existsUnique_left (i j : Q) : ∃! x : Q, rightOp x j = i := by
  refine ⟨j ◃⁻¹ i, Rack.act_invAct_eq j i, fun x hx ↦ ?_⟩
  exact (Rack.left_cancel j).mp (hx.trans (Rack.act_invAct_eq j i).symm)

/-- Right self-distributivity of `rightOp`:
`rightOp (rightOp i j) k = rightOp (rightOp i k) (rightOp j k)`. -/
theorem rightOp_distrib (i j k : Q) :
    rightOp (rightOp i j) k = rightOp (rightOp i k) (rightOp j k) :=
  Shelf.self_distrib (x := k) (y := j) (z := i)

/-- Right translation permutation `R_i : j ↦ rightOp j i` (`i ◃ j`) on a quandle `Q`. -/
def rightTranslation (i : Q) : Equiv.Perm Q :=
  Rack.rightTrans i

/-- Definitional unfolding of `rightTranslation`. -/
theorem rightTranslation_def (i : Q) : rightTranslation i = Rack.rightTrans i :=
  rfl

/-- Evaluation of `rightTranslation i` at `j : Q`. -/
@[simp, grind =] theorem rightTranslation_apply (i j : Q) :
    rightTranslation i j = rightOp j i :=
  rfl

/-- Evaluation of `(rightTranslation i)⁻¹` at `j : Q`. -/
@[simp, grind =] theorem rightTranslation_inv_apply (i j : Q) :
    (rightTranslation i)⁻¹ j = i ◃⁻¹ j :=
  rfl

/-- Left translation map `L_i : j ↦ rightOp i j` (`j ◃ i`) on a quandle `Q`. -/
def leftTranslation (i : Q) : Q → Q :=
  Shelf.leftTrans i

/-- Definitional unfolding of `leftTranslation`. -/
theorem leftTranslation_def (i : Q) : leftTranslation i = Shelf.leftTrans i :=
  rfl

/-- Evaluation of `leftTranslation i` at `j : Q`. -/
@[simp, grind =] theorem leftTranslation_apply (i j : Q) :
    leftTranslation i j = rightOp i j :=
  rfl

variable (Q) in
/-- The right multiplication group of a quandle `Q`, generated by `{rightTranslation i | i : Q}`
in `Equiv.Perm Q`. -/
def rightMulGroup : Subgroup (Equiv.Perm Q) :=
  Subgroup.closure (Set.range rightTranslation)

/-- Membership of `rightTranslation i` in `rightMulGroup Q`. -/
theorem rightTranslation_mem_rightMulGroup (i : Q) :
    rightTranslation i ∈ rightMulGroup Q :=
  Subgroup.subset_closure ⟨i, rfl⟩

/-- `Rack.IsConnected Q` holds iff `Q` is nonempty and `rightMulGroup Q` acts transitively
on `Q`. -/
theorem isConnected_iff_transitive_rightMulGroup :
    Rack.IsConnected Q ↔
      Nonempty Q ∧ ∀ x y : Q, ∃ g ∈ rightMulGroup Q, g x = y := by
  rw [Rack.isConnected_iff]
  refine and_congr_right fun _ ↦ ?_
  have himg : (rightMulGroup Q : Subgroup (Equiv.Perm Q)) =
      (Rack.innerAutSubgroup Q).map (ShelfEquiv.toPermHom Q) := by
    rw [rightMulGroup, Rack.innerAutSubgroup_def, MonoidHom.map_closure]
    congr 1
    ext σ
    simp only [Set.mem_range, Set.mem_image, exists_exists_eq_and]
    rfl
  constructor
  · intro h x y
    obtain ⟨g, hg⟩ := h x y
    refine ⟨ShelfEquiv.toPermHom Q g.1, ?_, hg⟩
    rw [himg]
    exact Subgroup.mem_map.mpr ⟨g.1, g.2, rfl⟩
  · intro h x y
    obtain ⟨σ, hσ, hσx⟩ := h x y
    rw [himg, Subgroup.mem_map] at hσ
    obtain ⟨g, hg, rfl⟩ := hσ
    exact ⟨⟨g, hg⟩, hσx⟩

end QuandleOperations

/-- Canonical equivalence between `Quandle X` and right-quandle binary operations `op : X → X → X`
satisfying idempotency, unique right-invertibility, and right self-distributivity. -/
noncomputable def quandleEquivRightOps (X : Type*) :
    Quandle X ≃
      { op : X → X → X //
        (∀ i : X, op i i = i) ∧
        (∀ i j : X, ∃! x : X, op x j = i) ∧
        (∀ i j k : X, op (op i j) k = op (op i k) (op j k)) } where
  toFun q :=
    ⟨@rightOp X q,
      fun i ↦ @rightOp_self X q i,
      fun i j ↦ @rightOp_existsUnique_left X q i j,
      fun i j k ↦ @rightOp_distrib X q i j k⟩
  invFun f :=
    { act := fun i j ↦ f.1 j i
      self_distrib := fun {i j k} ↦ f.2.2.2 k j i
      invAct := fun i j ↦ Classical.choose (f.2.2.1 j i).exists
      left_inv := fun i j ↦
        (f.2.2.1 (f.1 j i) i).unique (Classical.choose_spec (f.2.2.1 (f.1 j i) i).exists) rfl
      right_inv := fun i j ↦ Classical.choose_spec (f.2.2.1 j i).exists
      fix := fun {i} ↦ f.2.1 i }
  left_inv _ := Quandle.ext_act rfl
  right_inv _ := Subtype.ext rfl

/-- In a finite connected quandle `Q`, all right translations have the same cycle lengths. -/
theorem connected_rightTranslation_cycleLengths {Q : Type*} [Quandle Q] [Fintype Q]
    [DecidableEq Q] (hconn : Rack.IsConnected Q) (i j : Q) :
    (rightTranslation i).cycleLengths = (rightTranslation j).cycleLengths :=
  hconn.pointCycleLengths_eq i j

/-- In a finite connected quandle `Q`, all left translations have the same injectivity pattern. -/
theorem connected_leftTranslation_injectivityPattern {Q : Type*} [Quandle Q] [Fintype Q]
    [DecidableEq Q] (hconn : Rack.IsConnected Q) (i j : Q) :
    Function.injectivityPattern (leftTranslation i) =
      Function.injectivityPattern (leftTranslation j) :=
  hconn.injectivityPattern_leftTrans_eq i j

/-- Equivalent description of a quandle structure on `X` in terms of its family of right
translations `R : X → Equiv.Perm X` satisfying `R (R i j) = R i * R j * (R i)⁻¹` and
`R i i = i`. -/
def equivRightTranslations (X : Type*) :
    Quandle X ≃
      { R : X → Equiv.Perm X //
        (∀ i j : X, R (R i j) = R i * R j * (R i)⁻¹) ∧ (∀ i : X, R i i = i) } :=
  Quandle.equivRightTrans X

/-- Uniqueness of a quandle structure determined by its family of right translations. -/
theorem quandle_ext_rightTranslation {X : Type*} {q₁ q₂ : Quandle X}
    (h : @rightTranslation X q₁ = @rightTranslation X q₂) : q₁ = q₂ :=
  (equivRightTranslations X).injective (Subtype.ext h)

/-- Any finite connected quandle whose cycle profile is strictly increasing (`1 = ℓ₁ < ⋯ < ℓ_c`)
is a Latin quandle. -/
theorem isLatin_of_strictMono_profile {Q : Type*} [Quandle Q] [Fintype Q] [DecidableEq Q]
    (hconn : Rack.IsConnected Q) (hstrict : (Quandle.profile Q hconn).SortedLT) :
    Shelf.IsLatin Q :=
  Shelf.isLatin_of_strictMono_profile hconn hstrict

/-- **Hayashi's Conjecture**: for every finite connected quandle, the longest entry in its cycle
profile is a multiple of every entry in its profile. -/
def HayashiConjectureProp : Prop :=
  Quandle.HayashiConjecture.{0}

/-- Unfolding of `HayashiConjectureProp` in terms of profile divisibility. -/
theorem hayashiConjectureProp_iff :
    HayashiConjectureProp ↔
      ∀ (Q : Type) [Quandle Q] [Fintype Q] [DecidableEq Q] (hconn : Rack.IsConnected Q),
        ∀ ℓ ∈ Quandle.profile Q hconn,
          ℓ ∣ (Quandle.profile Q hconn).getLast (Quandle.profile_ne_nil hconn) :=
  Quandle.hayashiConjecture_iff_forall_isHayashi.{0}

/-! ### Rehman's Subquandle Generation and LCM Obstructions -/

section RehmanObstructions

/-- **Rehman's Generation Lemma**: if `Y` is a proper subquandle of a finite connected quandle `Q`,
then every element of `Q` can be written as a right-nested product
`((…(y_n * y_{n-1}) * …) * y_2) * y_1` of elements `y_1, …, y_n ∈ Q \ Y` (`n ≥ 1`). -/
theorem rehman_compl_rightFold_eq_univ {Q : Type*} [Quandle Q] [Finite Q]
    (hconn : Rack.IsConnected Q) (Y : Subquandle Q) (hY : Y ≠ ⊤) :
    {x : Q | ∃ (y : Q) (ys : List Q),
      y ∉ Y ∧ (∀ z ∈ ys, z ∉ Y) ∧ x = ys.foldl rightOp y} = Set.univ := by
  have hfold : ∀ (y : Q) (ys : List Q),
      ys.foldl rightOp y = ys.reverse.foldr (· ◃ ·) y := by
    intro y ys
    induction ys generalizing y with
    | nil => rfl
    | cons z zs ih =>
      rw [List.foldl_cons, ih (rightOp y z), List.reverse_cons, List.foldr_concat]
      rfl
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  have hx := (Set.ext_iff.mp (Subquandle.compl_rightFold_eq_univ hconn Y hY) x).mpr trivial
  obtain ⟨y, ys, hy, hys, rfl⟩ := hx
  refine ⟨y, ys.reverse, hy, fun z hz ↦ hys z (List.mem_reverse.mp hz), ?_⟩
  rw [hfold y ys.reverse, List.reverse_reverse]

/-- If a finite connected quandle `Q` is the union of two subquandles `Y` and `Z`, then either
`Y = ⊤` or `Z = ⊤`. -/
theorem rehman_eq_top_or_eq_top_of_union {Q : Type*} [Quandle Q] [Finite Q]
    (hconn : Rack.IsConnected Q) (Y Z : Subquandle Q) (hYZ : (Y : Set Q) ∪ Z = Set.univ) :
    Y = ⊤ ∨ Z = ⊤ :=
  Subquandle.eq_top_or_eq_top_of_union_eq hconn Y Z hYZ

/-- For any element `x` of a quandle `Q` and integer `p : ℤ`, the fixed-point locus
`{y : Q | (rightTranslation x ^ p) y = y}` forms a subquandle of `Q`. -/
def zpowFixedPointsSubquandle {Q : Type*} [Quandle Q] (x : Q) (p : ℤ) : Subquandle Q :=
  Rack.zpowFixedPointsSubrack x p

/-- Membership characterization for `zpowFixedPointsSubquandle x p`. -/
@[simp, grind =] theorem mem_zpowFixedPointsSubquandle {Q : Type*} [Quandle Q]
    {x y : Q} {p : ℤ} :
    y ∈ zpowFixedPointsSubquandle x p ↔ (rightTranslation x ^ p) y = y :=
  Iff.rfl

/-- Least common multiple of a finite list of natural numbers (equal to `1` on the empty list). -/
def listLcm (L : List ℕ) : ℕ :=
  L.foldr Nat.lcm 1

/-- `listLcm [] = 1`. -/
@[simp] theorem listLcm_nil : listLcm [] = 1 :=
  rfl

/-- `listLcm (a :: L) = Nat.lcm a (listLcm L)`. -/
@[simp] theorem listLcm_cons (a : ℕ) (L : List ℕ) :
    listLcm (a :: L) = Nat.lcm a (listLcm L) :=
  rfl

/-- Every element `x ∈ L` divides `listLcm L`. -/
theorem dvd_listLcm {L : List ℕ} {x : ℕ} (hx : x ∈ L) : x ∣ listLcm L := by
  induction L with
  | nil => exact False.elim (List.not_mem_nil hx)
  | cons a L ih =>
    rcases List.mem_cons.mp hx with rfl | hxL
    · exact Nat.dvd_lcm_left x (listLcm L)
    · exact (ih hxL).trans (Nat.dvd_lcm_right a (listLcm L))

/-- If every element `x ∈ L` divides `m`, then `listLcm L ∣ m`. -/
theorem listLcm_dvd {L : List ℕ} {m : ℕ} (hm : ∀ x ∈ L, x ∣ m) : listLcm L ∣ m := by
  induction L with
  | nil => exact one_dvd m
  | cons a L ih =>
    exact Nat.lcm_dvd (hm a List.mem_cons_self)
      (ih (fun x hx ↦ hm x (List.mem_cons_of_mem _ hx)))

/-- `listLcm L` coincides with `L.toFinset.lcm id`. -/
theorem listLcm_eq_finset_lcm (L : List ℕ) : listLcm L = L.toFinset.lcm id := by
  apply Nat.dvd_antisymm
  · exact listLcm_dvd fun x hx ↦ Finset.dvd_lcm (List.mem_toFinset.mpr hx)
  · exact Finset.lcm_dvd fun x hx ↦ dvd_listLcm (List.mem_toFinset.mp hx)

/-- **Rehman's Generalized LCM Obstruction**: if `P` and `S` are subsets of the cycle-length
profile of a finite connected quandle `Q` whose union covers the profile, then either
`P.lcm id ∣ S.lcm id` or `S.lcm id ∣ P.lcm id`. -/
theorem lcm_dvd_or_dvd_of_union_eq {Q : Type*} [Quandle Q] [Fintype Q] [DecidableEq Q]
    (hconn : Rack.IsConnected Q) (P S : Finset ℕ)
    (hPS : P ∪ S = (Quandle.profile Q hconn).toFinset) :
    P.lcm id ∣ S.lcm id ∨ S.lcm id ∣ P.lcm id :=
  Quandle.lcm_dvd_or_dvd_of_union_eq_profile hconn P S hPS

/-- List-based formulation of `lcm_dvd_or_dvd_of_union_eq`. -/
theorem listLcm_dvd_or_dvd_of_union_eq {Q : Type*} [Quandle Q] [Fintype Q] [DecidableEq Q]
    (hconn : Rack.IsConnected Q) (P S : List ℕ)
    (hP : ∀ x ∈ P, x ∈ Quandle.profile Q hconn)
    (hS : ∀ x ∈ S, x ∈ Quandle.profile Q hconn)
    (hPS : ∀ x ∈ Quandle.profile Q hconn, x ∈ P ∨ x ∈ S) :
    listLcm P ∣ listLcm S ∨ listLcm S ∣ listLcm P := by
  rw [listLcm_eq_finset_lcm P, listLcm_eq_finset_lcm S]
  refine lcm_dvd_or_dvd_of_union_eq hconn P.toFinset S.toFinset ?_
  ext x
  simp only [Finset.mem_union, List.mem_toFinset]
  exact ⟨fun hx ↦ hx.elim (hP x) (hS x), hPS x⟩

/-- **Quasi-Hayashi Corollary**: for `ℓ = lcm {ℓ_i | ℓ_i ∤ ℓ_c}` in a finite connected quandle `Q`
with maximum cycle length `ℓ_c`, either `ℓ ∣ ℓ_c` or `ℓ_c ∣ ℓ`. -/
theorem lcm_not_dvd_max_dvd_or_dvd {Q : Type*} [Quandle Q] [Fintype Q] [DecidableEq Q]
    (hconn : Rack.IsConnected Q) :
    let ℓc := (Quandle.profile Q hconn).getLast (Quandle.profile_ne_nil hconn)
    let ℓ := ((Quandle.profile Q hconn).toFinset.filter (fun m ↦ ¬ m ∣ ℓc)).lcm id
    ℓ ∣ ℓc ∨ ℓc ∣ ℓ :=
  Quandle.lcm_not_dvd_max_dvd_or_dvd hconn

end RehmanObstructions

end Papers.arxiv_2405_11660
