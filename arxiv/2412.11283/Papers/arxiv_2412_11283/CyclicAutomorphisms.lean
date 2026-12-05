module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Lotter, Rosa Preiß, "Cyclic
   polytopes through the lens of iterated integrals", arXiv:2412.11283v1,
   https://arxiv.org/abs/2412.11283v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_11283.SignatureRings
public import PaperLib.Geometry.Convex.Polytope.SimplexVolume
public import PaperLib.Geometry.Convex.Polytope.SimplicialDuality
public import PaperLib.Topology.Dimension.GeneralPosition
public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import TauCeti.GroupTheory.Perm.WreathProduct.Basic

import PaperLib.Geometry.Convex.Homothetic
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Vandermonde
import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Extreme
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Data.ZMod.Two
import TauCeti.GroupTheory.Perm.Inversion
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

/-!
# Positive Matrices, Gale's Evenness Criterion, and Cyclic Polytope Automorphisms

Section 3 (`sec:Cnd`, L282–395) of Felix Lotter and Rosa Preiß, *Cyclic polytopes through the
lens of iterated integrals* (`arXiv:2412.11283v1`, Le Matematiche 80(1), 2025, 365–385).

## Main declarations

- `IsPositiveMatrix`, `HasConstMinorSign`, `PositiveMatrices`, `posMatStab`: positive
  `(d + 1) × n` configurations and their permutation stabilizer `C^d_n ≤ S_n`.
- `face_condition_iff_det_sign`, `GaleEvenness`, `galeEvenness_iff_isFacet`,
  `isFacet_iff_exists_galeEvenness`: hyperplane determinant facet criterion (`lmm:face condition`)
  and Gale's evenness criterion (`cor:gale`).
- `CombAut`, `cyclicPolytopeAut`, `combAutEquivCyclicPolytopeAut`,
  `posMatStab_le_cyclicPolytopeAut`, `combAut_of_permPts_isPositiveMatrix`,
  `example_counter_convex`: face-lattice automorphisms (`cor:conv pres is aut`) and `d = 3, n = 6`
  counterexample (`ex:counter convex`).

## Source correspondence

Corresponds to `lotter-preiss.tex` lines 121–128 and 282–378
(`lmm:face condition`, `cor:gale`, `cor:conv pres is aut`, `ex:counter convex`).

## Formalization Notes

None for the results proved here. (See `README.md#formalization-notes` for Sections 3–5.)
-/

public section

namespace Papers.arxiv_2412_11283

open Set
open scoped Pointwise RealInnerProductSpace

private lemma perm_inv_eq_pow_pred {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    σ⁻¹ = σ ^ (orderOf σ - 1) := by
  rw [inv_eq_iff_mul_eq_one, ← pow_succ', Nat.sub_add_cancel (orderOf_pos σ), pow_orderOf_eq_one]

private lemma perm_pres_iff {n : ℕ} {P : Finset (Fin n) → Prop} (σ : Equiv.Perm (Fin n))
    (hP : ∀ I, P I → P (I.image σ)) (I : Finset (Fin n)) : P (I.image σ) ↔ P I := by
  refine ⟨fun h ↦ ?_, hP I⟩
  have hp (k : ℕ) : P ((I.image σ).image (⇑(σ ^ k))) := Nat.rec (by simpa using h) (fun _ ih ↦
    by simpa only [pow_succ', Equiv.Perm.coe_mul, ← Finset.image_image] using hP _ ih) k
  simpa only [← perm_inv_eq_pow_pred, Finset.image_image, ← Equiv.Perm.coe_mul, inv_mul_cancel,
    Equiv.Perm.coe_one, Finset.image_id] using hp (orderOf σ - 1)

private lemma card_univ_sdiff {N : ℕ} (S : Finset (Fin N)) :
    (Finset.univ \ S).card = N - S.card := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]

private lemma card_img {α β : Type*} [DecidableEq β] (I : Finset α) {f : α → β}
    (hf : Function.Injective f) : (I.image f).card = I.card :=
  Finset.card_image_of_injective I hf

private lemma notMem_image_perm {α : Type*} [DecidableEq α] (σ : Equiv.Perm α) (I : Finset α)
    {j : α} (hj : j ∉ I.image σ) : σ⁻¹ j ∉ I :=
  fun h ↦ hj (Finset.mem_image.mpr ⟨_, h, by simp⟩)

private lemma notMem_image_rev {n : ℕ} {I : Finset (Fin n)} {j : Fin n}
    (hj : j ∉ I.image Fin.revPerm) : Fin.revPerm j ∉ I :=
  fun h ↦ hj (Finset.mem_image.mpr ⟨_, h, by simp⟩)

private def blk (n a b : ℕ) : Finset (Fin n) := Finset.univ.filter fun i ↦ a ≤ i.1 ∧ i.1 < b

private lemma mem_blk {n a b : ℕ} {i : Fin n} : i ∈ blk n a b ↔ a ≤ i.1 ∧ i.1 < b := by
  simp [blk]

private lemma card_blk {n a b : ℕ} (hb : b ≤ n) : (blk n a b).card = b - a := by
  rw [show blk n a b = (Finset.Ico a b).attach.image
      fun t ↦ ⟨t.1, lt_of_lt_of_le (Finset.mem_Ico.mp t.2).2 hb⟩ from by
    ext i; simp only [mem_blk, Finset.mem_image, Finset.mem_attach, Subtype.exists,
      Finset.mem_Ico, true_and]
    exact ⟨fun hm ↦ ⟨i.1, hm, Fin.ext rfl⟩, fun ⟨_, hm, hmi⟩ ↦ hmi ▸ hm⟩,
    card_img _ fun _ _ h ↦ Subtype.ext (Fin.mk.inj h), Finset.card_attach, Nat.card_Ico]

private lemma disjoint_blk {n a b c d' : ℕ} (h : b ≤ c) : Disjoint (blk n a b) (blk n c d') :=
  Finset.disjoint_left.mpr fun _ h1 h2 ↦ by rw [mem_blk] at h1 h2; omega

private lemma even_filter_gt_blk {n a b : ℕ} (he : Even (b - a)) (hb : b ≤ n)
    {j : Fin n} (hj : j ∉ blk n a b) : Even ((blk n a b).filter (j < ·)).card := by
  rw [mem_blk, not_and, not_lt] at hj
  rcases Nat.lt_or_ge j.1 a with h | h
  · rw [Finset.filter_true_of_mem fun i hi ↦ Fin.lt_def.mpr (by rw [mem_blk] at hi; omega),
      card_blk hb]; exact he
  · rw [Finset.filter_eq_empty_iff.mpr fun i hi h' ↦ not_le_of_gt (Fin.lt_def.mp h')
      (by rw [mem_blk] at hi; omega), Finset.card_empty]; exact Even.zero

private lemma card_filter_lt_add_gt {n : ℕ} (S : Finset (Fin n)) {x : Fin n} (hx : x ∉ S) :
    (S.filter (· < x)).card + (S.filter (x < ·)).card = S.card := by
  have h := congrArg Finset.card (show S = S.filter (· < x) ∪ S.filter (x < ·) from by
    ext k; simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun hk ↦ (lt_trichotomy k x).elim (fun h ↦ Or.inl ⟨hk, h⟩)
      (fun h ↦ h.elim (fun he ↦ absurd hk (he ▸ hx)) fun h ↦ Or.inr ⟨hk, h⟩),
      fun h ↦ h.elim And.left And.left⟩)
  rw [Finset.card_union_of_disjoint
    (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2)] at h; exact h.symm

private lemma card_filter_gt_rev {n : ℕ} (I : Finset (Fin n)) {j : Fin n}
    (hj : j ∉ I.image Fin.revPerm) :
    ((I.image Fin.revPerm).filter (j < ·)).card + (I.filter (Fin.revPerm j < ·)).card = I.card := by
  rw [show (I.image Fin.revPerm).filter (j < ·) =
      (I.filter (· < Fin.revPerm j)).image Fin.revPerm from by
    ext i; simp only [Finset.mem_filter, Finset.mem_image]
    exact ⟨fun ⟨⟨k, hk, hki⟩, hjk⟩ ↦ ⟨k, ⟨hk, Fin.rev_lt_rev.mp (by simpa [← hki] using hjk)⟩,
      hki⟩, fun ⟨k, ⟨hk, hl⟩, hki⟩ ↦ ⟨⟨k, hk, hki⟩, hki ▸ by simpa using Fin.rev_lt_rev.mpr hl⟩⟩,
    card_img _ Fin.revPerm.injective]; exact card_filter_lt_add_gt I (notMem_image_rev hj)

private lemma card_filter_gt_image_of_strictMono {α β : Type*} [LinearOrder α] [LinearOrder β]
    [DecidableEq β] {f : α → β} (hf : StrictMono f) (S : Finset α) (j : α) :
    ((S.image f).filter (f j < ·)).card = (S.filter (j < ·)).card := by
  classical
  rw [show (S.image f).filter (f j < ·) = (S.filter (j < ·)).image f from by
    ext y; simp only [Finset.mem_filter, Finset.mem_image]
    exact ⟨by rintro ⟨⟨a, ha, rfl⟩, h⟩; exact ⟨a, ⟨ha, hf.lt_iff_lt.mp h⟩, rfl⟩,
      by rintro ⟨a, ⟨ha, h⟩, rfl⟩; exact ⟨⟨a, ha, rfl⟩, hf h⟩⟩, card_img _ hf.injective]

private lemma card_univ_filter_gt {N : ℕ} (y : Fin N) :
    (Finset.univ.filter (y < ·)).card = N - (y.1 + 1) := by
  rw [show Finset.univ.filter (y < ·) = blk N (y.1 + 1) N from by
    ext i; simp only [mem_blk, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]; omega,
    card_blk le_rfl]

private lemma filter_gt_last {n : ℕ} (S : Finset (Fin n)) (hn : 1 ≤ n) :
    S.filter ((⟨n - 1, by omega⟩ : Fin n) < ·) = ∅ :=
  Finset.filter_eq_empty_iff.mpr fun i _ h ↦ not_le_of_gt (Fin.lt_def.mp h) (Nat.le_pred_of_lt i.2)

private lemma filter_gt_zero {n : ℕ} (S : Finset (Fin n)) (hn : 1 ≤ n)
    (h0 : (⟨0, hn⟩ : Fin n) ∉ S) : S.filter ((⟨0, hn⟩ : Fin n) < ·) = S :=
  Finset.filter_true_of_mem fun i hi ↦
    Fin.lt_def.mpr (Nat.pos_of_ne_zero fun h ↦ h0 ((Fin.ext h : i = ⟨0, hn⟩) ▸ hi))

private lemma revPerm_zero {n : ℕ} (hn : 1 ≤ n) :
    Fin.revPerm (⟨0, hn⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext (by simp)

private lemma revPerm_last {n : ℕ} (hn : 1 ≤ n) :
    Fin.revPerm (⟨n - 1, by omega⟩ : Fin n) = ⟨0, hn⟩ := Fin.ext (by simp; omega)

/-! ### 1. Positive matrices and the stabilizer `C^d_n` -/
section PositiveMatrices

/-- `x : Fin n → ℝ^d` is a **positive matrix** if all ordered `(d + 1)`-minors of `[1; x]` > 0. -/
def IsPositiveMatrix {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ f : Fin (d + 1) ↪o Fin n, 0 < (Affine.Simplex.borderedVertexMatrix (x ∘ f)).det

/-- Unfolding characterization of `IsPositiveMatrix`. -/
theorem isPositiveMatrix_iff {d n : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin d)} :
    IsPositiveMatrix x ↔
      ∀ f : Fin (d + 1) ↪o Fin n, 0 < (Affine.Simplex.borderedVertexMatrix (x ∘ f)).det :=
  Iff.rfl

/-- Constant strict nonzero sign of all ordered `(d + 1) × (d + 1)` maximal minors. -/
def HasConstMinorSign {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) : Prop :=
  IsPositiveMatrix x ∨
    ∀ f : Fin (d + 1) ↪o Fin n, (Affine.Simplex.borderedVertexMatrix (x ∘ f)).det < 0

/-- Unfolding characterization of `HasConstMinorSign`. -/
theorem hasConstMinorSign_iff {d n : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin d)} :
    HasConstMinorSign x ↔
      IsPositiveMatrix x ∨
        ∀ f : Fin (d + 1) ↪o Fin n, (Affine.Simplex.borderedVertexMatrix (x ∘ f)).det < 0 :=
  Iff.rfl

/-- The set of positive `(d + 1) × n` configurations in `EuclideanSpace ℝ (Fin d)`. -/
def PositiveMatrices (d n : ℕ) : Set (Fin n → EuclideanSpace ℝ (Fin d)) := {x | IsPositiveMatrix x}

/-- Membership in `PositiveMatrices d n` reduces to `IsPositiveMatrix`. -/
@[simp] theorem mem_positiveMatrices_iff {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    x ∈ PositiveMatrices d n ↔ IsPositiveMatrix x := Iff.rfl

/-- The stabilizer subgroup `C^d_n ≤ S_n` of positive matrices under column permutation. -/
def posMatStab (d n : ℕ) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := {σ | ∀ x : Fin n → EuclideanSpace ℝ (Fin d),
    IsPositiveMatrix x → IsPositiveMatrix (permPts σ x)}
  mul_mem' hσ hτ x hx := by rw [permPts_mul]; exact hσ _ (hτ x hx)
  one_mem' x hx := by simpa using hx
  inv_mem' {σ} hσ x hx := by
    have hp (k : ℕ) : IsPositiveMatrix (permPts (σ ^ k) x) := Nat.rec (by simpa using hx)
      (fun _ ih ↦ by rw [pow_succ', permPts_mul]; exact hσ _ ih) k
    have hinv := hp (orderOf σ - 1); rwa [← perm_inv_eq_pow_pred σ] at hinv

/-- Membership in `posMatStab d n` means preserving `IsPositiveMatrix` under `permPts`. -/
theorem mem_posMatStab_iff {d n : ℕ} {σ : Equiv.Perm (Fin n)} :
    σ ∈ posMatStab d n ↔ ∀ x : Fin n → EuclideanSpace ℝ (Fin d),
      IsPositiveMatrix x → IsPositiveMatrix (permPts σ x) := Iff.rfl

/-- Strictly increasing points along `EuclideanSpace.momentCurve d` form a positive matrix. -/
theorem isPositiveMatrix_momentCurve {d n : ℕ} {t : Fin n → ℝ} (ht : StrictMono t) :
    IsPositiveMatrix (fun i ↦ EuclideanSpace.momentCurve d (t i)) := fun f ↦ by
  rw [show Affine.Simplex.borderedVertexMatrix ((fun i ↦ EuclideanSpace.momentCurve d (t i)) ∘ f) =
      Matrix.transpose (Matrix.vandermonde (t ∘ f)) from by
    ext r c; exact Fin.cases (by simp)
      (fun i ↦ by simp [EuclideanSpace.momentCurve_apply, Matrix.vandermonde_apply]) r,
    Matrix.det_transpose, Matrix.det_vandermonde]
  exact Finset.prod_pos fun _ _ ↦ Finset.prod_pos fun _ hj ↦
    sub_pos.mpr (ht (f.lt_iff_lt.mpr (Finset.mem_Ioi.mp hj)))

/-- `PositiveMatrices d n` is nonempty for all `d` and `n`. -/
theorem nonempty_positiveMatrices (d n : ℕ) : (PositiveMatrices d n).Nonempty :=
  ⟨fun i : Fin n ↦ EuclideanSpace.momentCurve d (i : ℝ),
    isPositiveMatrix_momentCurve fun _ _ h ↦ Nat.cast_lt.mpr h⟩

end PositiveMatrices

/-! ### 2. Hyperplane facet test (`lmm:face condition`) and Gale evenness (`cor:gale`) -/
section GaleEvenness

private lemma image_univ_orderEmbOfFin {n k : ℕ} (I : Finset (Fin n)) (hI : I.card = k) :
    Finset.univ.image (I.orderEmbOfFin hI) = I :=
  Finset.eq_of_subset_of_card_le
    (Finset.image_subset_iff.mpr fun i _ ↦ Finset.orderEmbOfFin_mem I hI i)
    (by rw [card_img _ (I.orderEmbOfFin hI).injective, Finset.card_fin, hI])

private lemma range_orderEmbOfFin {n k : ℕ} (I : Finset (Fin n)) (hI : I.card = k) :
    Set.range (I.orderEmbOfFin hI) = (I : Set (Fin n)) := by
  rw [← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image, image_univ_orderEmbOfFin I hI]

private lemma affineIndep_of_hasConstMinorSign {d n : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin d)}
    (hx : HasConstMinorSign x) (f : Fin (d + 1) ↪o Fin n) : AffineIndependent ℝ (x ∘ f) :=
  (Affine.Simplex.det_borderedVertexMatrix_ne_zero_iff (x ∘ f)).mp
    (hx.elim (fun hp ↦ (hp f).ne') (fun hn ↦ (hn f).ne))

private lemma hasConstMinorSign_unit {d n : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin d)}
    (hx : HasConstMinorSign x) : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ f : Fin (d + 1) ↪o Fin n, 0 < s * (Affine.Simplex.borderedVertexMatrix (x ∘ f)).det :=
  hx.elim (fun hp ↦ ⟨1, Or.inl rfl, fun f ↦ by simpa using hp f⟩)
    (fun hn ↦ ⟨-1, Or.inr rfl, fun f ↦ by simpa using hn f⟩)

private lemma det_snoc_orderEmb_eq {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (f : Fin d ↪o Fin n) {j : Fin n} (hj : j ∉ Set.range f) :
    ∃ f' : Fin (d + 1) ↪o Fin n, Set.range f' = insert j (Set.range f) ∧
      (Affine.Simplex.borderedVertexMatrix (Fin.snoc (x ∘ f) (x j))).det =
        (-1 : ℝ) ^ ((Finset.univ.image f).filter (j < ·)).card *
          (Affine.Simplex.borderedVertexMatrix (x ∘ f')).det := by
  classical
  let I := Finset.univ.image f; let S := insert j I
  have hIc : I.card = d := by rw [card_img _ f.injective, Finset.card_fin]
  have hSc : S.card = d + 1 := by
    rw [Finset.card_insert_of_notMem fun h ↦ hj <| by simpa [I] using h, hIc]
  let f' := S.orderEmbOfFin hSc
  obtain ⟨k₀, hk₀⟩ : j ∈ Set.range f' := by rw [range_orderEmbOfFin S hSc]; simp [S]
  have hfeq : f' ∘ k₀.succAbove = f := (Finset.orderEmbOfFin_unique hIc (fun i ↦
    (Finset.mem_insert.mp (Finset.orderEmbOfFin_mem S hSc _)).elim
      (fun h ↦ absurd (f'.injective (h.trans hk₀.symm)) (k₀.succAbove_ne i)) id)
    (f'.strictMono.comp (Fin.strictMono_succAbove k₀))).trans (Finset.orderEmbOfFin_unique hIc
      (fun _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ _)) f.strictMono).symm
  let σ : Equiv.Perm (Fin (d + 1)) := Fin.revPerm.permCongr k₀.rev.cycleRange.symm
  have hσ (a : Fin (d + 1)) : Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin d))
      (x ∘ f) (x j) a = (x ∘ f') (σ a) := by
    induction a using Fin.lastCases with
    | last => simp [σ, Fin.cycleRange_symm_zero, hk₀]
    | cast i => simpa [σ, Fin.rev_castSucc, Fin.cycleRange_symm_succ, Fin.rev_succAbove] using
        congrArg x (congrFun hfeq i).symm
  have hcnt : (I.filter (j < ·)).card = k₀.rev.1 := by
    rw [show I.filter (j < ·) = (Finset.univ.filter (k₀ < ·)).image f' from by
      ext y; simp only [I, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨fun ⟨⟨i, hi⟩, hy⟩ ↦ ?_, fun ⟨m, hm, hmy⟩ ↦ ?_⟩
      · have hfi : f' (k₀.succAbove i) = f i := congrFun hfeq i
        exact ⟨k₀.succAbove i, f'.lt_iff_lt.mp (by rw [hk₀, hfi, hi]; exact hy), hfi.trans hi⟩
      · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hm.ne'
        exact ⟨⟨i, (congrFun hfeq i).symm.trans hmy⟩, hmy ▸ hk₀ ▸ f'.lt_iff_lt.mpr hm⟩,
      card_img _ f'.injective, card_univ_filter_gt, Fin.val_rev]
  refine ⟨f', by rw [range_orderEmbOfFin S hSc]; ext y; simp [S, I], ?_⟩
  rw [show Affine.Simplex.borderedVertexMatrix (Fin.snoc (x ∘ f) (x j)) =
      (Affine.Simplex.borderedVertexMatrix (x ∘ f')).submatrix id σ from
    by ext r c; exact Fin.cases (by simp) (fun i ↦ by simp [hσ]) r,
    Matrix.det_permute', Equiv.Perm.sign_permCongr, Equiv.Perm.sign_symm,
    Fin.sign_cycleRange, hcnt]; simp

/-- Any configuration with constant strict minor sign and `d + 1 ≤ n` is in general position. -/
theorem inGeneralPosition_of_hasConstMinorSign {d n : ℕ} (hdn : d + 1 ≤ n)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : HasConstMinorSign x) :
    EuclideanSpace.InGeneralPosition x := fun s hs ↦ by
  obtain ⟨u, hsu, huc⟩ := Finset.exists_subset_card_eq (s := Finset.univ \ s)
    (n := d + 1 - s.card) (by rw [card_univ_sdiff]; omega)
  have hTc : (s ∪ u).card = d + 1 := by
    rw [Finset.card_union_of_disjoint (disjoint_sdiff_self_right.mono_right hsu), huc]; omega
  let f := (s ∪ u).orderEmbOfFin hTc
  choose g hg using fun y (hy : y ∈ s ∪ u) ↦
    Set.mem_range.mp (range_orderEmbOfFin (s ∪ u) hTc ▸ Finset.mem_coe.mpr hy)
  let emb : s ↪ Fin (d + 1) := ⟨fun i ↦ g i.1 (Finset.mem_union_left u i.2), fun _ _ h ↦
    Subtype.ext (by have h' := congrArg f h; rwa [hg _ _, hg _ _] at h')⟩
  simpa only [show (x ∘ f) ∘ emb = fun i : s ↦ x i.1 from funext fun _ ↦ congrArg x (hg _ _)]
    using (affineIndep_of_hasConstMinorSign hx f).comp_embedding emb

/-- If `d + 1 ≤ n` and `HasConstMinorSign x`, `convexHull ℝ (Set.range x)` has dimension `d`. -/
theorem affineDim_convexHull_of_hasConstMinorSign {d n : ℕ} (hdn : d + 1 ≤ n)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : HasConstMinorSign x) :
    Convex.affineDim (convexHull ℝ (Set.range x)) = d := by
  let f : Fin (d + 1) ↪o Fin n := OrderEmbedding.ofStrictMono (Fin.castLE hdn) fun _ _ h ↦ h
  have hle : d ≤ Convex.affineDim (convexHull ℝ (Set.range x)) := by
    rw [Convex.affineDim_def, ← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]
    exact (le_of_eq ((affineIndep_of_hasConstMinorSign hx f).finrank_vectorSpan
      (Fintype.card_fin (d + 1))).symm).trans
      (Submodule.finrank_mono (vectorSpan_mono ℝ (Set.range_comp_subset_range f x)))
  have hge : Convex.affineDim (convexHull ℝ (Set.range x)) ≤ d := by
    rw [Convex.affineDim_def]
    exact (Submodule.finrank_le _).trans (le_of_eq (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d)))
  omega

/-- **Hyperplane determinant facet criterion (`lmm:face condition`, L298–308)**. -/
theorem face_condition_iff_det_sign {d n : ℕ} (hd : 1 ≤ d) {x : Fin n → EuclideanSpace ℝ (Fin d)}
    (hdim : Convex.affineDim (convexHull ℝ (Set.range x)) = d) (hx_inj : Function.Injective x)
    (hx_ext : Set.range x ⊆ (convexHull ℝ (Set.range x)).extremePoints ℝ) (f : Fin d ↪o Fin n) :
    Convex.IsFacet (convexHull ℝ (Set.range x)) (convexHull ℝ (Set.range (x ∘ f))) ↔
      ((∀ j : Fin n, j ∉ Set.range f →
          0 < (Affine.Simplex.borderedVertexMatrix (Fin.snoc (x ∘ f) (x j))).det) ∨
        (∀ j : Fin n, j ∉ Set.range f →
          (Affine.Simplex.borderedVertexMatrix (Fin.snoc (x ∘ f) (x j))).det < 0)) :=
  Convex.isFacet_convexHull_range_iff_det_sign hd hdim hx_inj hx_ext f.injective

/-- **Gale's evenness predicate**: `I.card = d` and `# {i ∈ I | j < i}` has constant parity. -/
def GaleEvenness (d n : ℕ) (I : Finset (Fin n)) : Prop :=
  I.card = d ∧ ∀ j₁ ∉ I, ∀ j₂ ∉ I, Even (I.filter (j₁ < ·)).card ↔ Even (I.filter (j₂ < ·)).card

/-- Unfolding characterization of `GaleEvenness d n I`. -/
theorem galeEvenness_iff {d n : ℕ} {I : Finset (Fin n)} : GaleEvenness d n I ↔
    I.card = d ∧ ∀ j₁ ∉ I, ∀ j₂ ∉ I,
      Even (I.filter (j₁ < ·)).card ↔ Even (I.filter (j₂ < ·)).card := Iff.rfl

private lemma neg_one_pow_eq_of_even_iff {a b : ℕ} (h : Even a ↔ Even b) :
    (-1 : ℝ) ^ a = (-1 : ℝ) ^ b := by
  rcases Nat.even_or_odd a with ha | ha <;> [have hb := h.mp ha; have hb :=
    Nat.not_even_iff_odd.mp (mt h.mpr (Nat.not_even_iff_odd.mpr ha))] <;>
    rw [ha.neg_one_pow, hb.neg_one_pow]

private lemma neg_one_pow_sign_iff {a b : ℕ} {r₁ r₂ s : ℝ} (hs : s = 1 ∨ s = -1)
    (hr₁ : 0 < s * r₁) (hr₂ : 0 < s * r₂) :
    ((0 < (-1 : ℝ) ^ a * r₁ ∧ 0 < (-1 : ℝ) ^ b * r₂) ∨
     ((-1 : ℝ) ^ a * r₁ < 0 ∧ (-1 : ℝ) ^ b * r₂ < 0)) → (Even a ↔ Even b) := by
  have heq (k : ℕ) : (-1 : ℝ) ^ k = 1 ∨ (-1 : ℝ) ^ k = -1 :=
    (Nat.even_or_odd k).elim (fun h ↦ Or.inl h.neg_one_pow) (fun h ↦ Or.inr h.neg_one_pow)
  have hiff (k : ℕ) : Even k ↔ (-1 : ℝ) ^ k = 1 := ⟨Even.neg_one_pow, fun h ↦
    (Nat.even_or_odd k).resolve_right fun ho ↦ by rw [ho.neg_one_pow] at h; norm_num at h⟩
  rw [hiff a, hiff b]; rcases hs with rfl | rfl <;> rcases heq a with ha | ha <;>
    rcases heq b with hb | hb <;> rw [ha, hb] <;>
    exact fun h ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp <;> nlinarith

/-- **Gale's evenness criterion (`cor:gale`, L322–328)** for `d`-element index subsets. -/
theorem galeEvenness_iff_isFacet {d n : ℕ} (hd : 1 ≤ d) {x : Fin n → EuclideanSpace ℝ (Fin d)}
    (hdim : Convex.affineDim (convexHull ℝ (Set.range x)) = d) (hx_inj : Function.Injective x)
    (hx_ext : Set.range x ⊆ (convexHull ℝ (Set.range x)).extremePoints ℝ)
    (hx_sign : HasConstMinorSign x) {I : Finset (Fin n)} (hI : I.card = d) :
    Convex.IsFacet (convexHull ℝ (Set.range x)) (convexHull ℝ (x '' (I : Set (Fin n)))) ↔
      GaleEvenness d n I := by
  let f := I.orderEmbOfFin hI
  rw [show x '' (I : Set (Fin n)) = Set.range (x ∘ f) by
      rw [← range_orderEmbOfFin I hI, Set.range_comp],
    face_condition_iff_det_sign hd hdim hx_inj hx_ext f]
  have hr (j : Fin n) : j ∉ Set.range f ↔ j ∉ I := by rw [range_orderEmbOfFin I hI, Finset.mem_coe]
  have hdet (j : Fin n) (hj : j ∉ I) : ∃ f' : Fin (d + 1) ↪o Fin n,
      (Affine.Simplex.borderedVertexMatrix (Fin.snoc (x ∘ f) (x j))).det =
        (-1 : ℝ) ^ (I.filter (j < ·)).card * (Affine.Simplex.borderedVertexMatrix (x ∘ f')).det :=
    let ⟨f', _, hd⟩ := det_snoc_orderEmb_eq x f ((hr j).mpr hj)
    ⟨f', image_univ_orderEmbOfFin I hI ▸ hd⟩
  obtain ⟨s, hs, hs_pos⟩ := hasConstMinorSign_unit hx_sign
  simp only [GaleEvenness, hI, true_and]; refine ⟨fun h j₁ hj₁ j₂ hj₂ ↦ ?_, fun hg ↦ ?_⟩
  · obtain ⟨f₁, hd₁⟩ := hdet j₁ hj₁; obtain ⟨f₂, hd₂⟩ := hdet j₂ hj₂
    exact neg_one_pow_sign_iff hs (hs_pos f₁) (hs_pos f₂)
      (h.elim (fun hp ↦ Or.inl ⟨hd₁ ▸ hp j₁ ((hr j₁).mpr hj₁), hd₂ ▸ hp j₂ ((hr j₂).mpr hj₂)⟩)
        (fun hn ↦ Or.inr ⟨hd₁ ▸ hn j₁ ((hr j₁).mpr hj₁), hd₂ ▸ hn j₂ ((hr j₂).mpr hj₂)⟩))
  · by_cases hne : ∃ j₀ : Fin n, j₀ ∉ I
    · obtain ⟨j₀, hj₀⟩ := hne; let p : ℝ := (-1 : ℝ) ^ (I.filter (j₀ < ·)).card
      have hp_eq : p = 1 ∨ p = -1 :=
        (Nat.even_or_odd _).elim (fun h ↦ Or.inl h.neg_one_pow) (fun h ↦ Or.inr h.neg_one_pow)
      have hmul (j : Fin n) (hj : j ∉ I) :
          0 < s * p * (Affine.Simplex.borderedVertexMatrix (Fin.snoc (x ∘ f) (x j))).det := by
        obtain ⟨f', hd⟩ := hdet j hj; rw [hd, neg_one_pow_eq_of_even_iff (hg j hj j₀ hj₀)]
        rcases hp_eq with hp1 | hp1 <;> rw [hp1] <;> nlinarith [hs_pos f']
      rcases (show s * p = 1 ∨ s * p = -1 by rcases hs with rfl | rfl <;>
          rcases hp_eq with h1 | h1 <;> rw [h1] <;> norm_num) with hsp | hsp
      · exact Or.inl fun j hj ↦ by have := hmul j ((hr j).mp hj); rwa [hsp, one_mul] at this
      · exact Or.inr fun j hj ↦ by have := hmul j ((hr j).mp hj); rw [hsp] at this; linarith
    · push Not at hne; exact Or.inl fun j hj ↦ absurd (hne j) ((hr j).mp hj)

private lemma convexHull_sep_eq_of_isFace {d n : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin d)}
    (hx_ext : Set.range x ⊆ (convexHull ℝ (Set.range x)).extremePoints ℝ)
    {F : Set (EuclideanSpace ℝ (Fin d))} (hF : Convex.IsFace (convexHull ℝ (Set.range x)) F) :
    F = convexHull ℝ (x '' {i : Fin n | x i ∈ F}) := by
  have hPext : (convexHull ℝ (Set.range x)).extremePoints ℝ = Set.range x :=
    Set.Subset.antisymm extremePoints_convexHull_subset hx_ext
  have himg : x '' {i : Fin n | x i ∈ F} = (convexHull ℝ (Set.range x)).extremePoints ℝ ∩ F := by
    ext z; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_inter_iff, hPext, Set.mem_range]
    exact ⟨fun ⟨i, hi, hx⟩ ↦ ⟨⟨i, hx⟩, hx ▸ hi⟩, fun ⟨⟨i, hx⟩, hz⟩ ↦ ⟨i, hx ▸ hz, hx⟩⟩
  exact himg ▸ Convex.IsFace.eq_convexHull_extremePoints ⟨Finset.univ.image x, by classical simp⟩ hF

/-- Complete facet characterization of a cyclic polytope (`cor:gale`). -/
theorem isFacet_iff_exists_galeEvenness {d n : ℕ} (hd : 1 ≤ d)
    {x : Fin n → EuclideanSpace ℝ (Fin d)}
    (hdim : Convex.affineDim (convexHull ℝ (Set.range x)) = d) (hx_inj : Function.Injective x)
    (hx_ext : Set.range x ⊆ (convexHull ℝ (Set.range x)).extremePoints ℝ)
    (hx_sign : HasConstMinorSign x) (F : Set (EuclideanSpace ℝ (Fin d))) :
    Convex.IsFacet (convexHull ℝ (Set.range x)) F ↔
      ∃ I : Finset (Fin n), GaleEvenness d n I ∧ F = convexHull ℝ (x '' (I : Set (Fin n))) := by
  classical
  refine ⟨fun hF ↦ ?_, fun ⟨I, hI, hFeq⟩ ↦
    hFeq ▸ (galeEvenness_iff_isFacet hd hdim hx_inj hx_ext hx_sign hI.1).mpr hI⟩
  let I := Finset.univ.filter (x · ∈ F)
  have hFeq : F = convexHull ℝ (x '' (I : Set (Fin n))) := by
    rw [show (I : Set (Fin n)) = {i | x i ∈ F} from by ext; simp [I]]
    exact convexHull_sep_eq_of_isFace hx_ext hF.isFace
  have hFdim : Convex.affineDim F = d - 1 := by
    have := hF.finrank_vectorSpan; rw [Convex.affineDim_def] at hdim ⊢; omega
  have hIle : d ≤ I.card := by_contra fun hlt ↦ by
    push Not at hlt; rcases I.eq_empty_or_nonempty with hIemp | hIne
    · rw [hIemp, Finset.coe_empty, Set.image_empty, convexHull_empty] at hFeq
      exact hF.nonempty.ne_empty hFeq
    · have hle : Convex.affineDim F ≤ I.card - 1 := by
        let f : I → EuclideanSpace ℝ (Fin d) := fun i ↦ x i.1
        rw [hFeq, Convex.affineDim_def, ← direction_affineSpan, affineSpan_convexHull,
          direction_affineSpan, show x '' (I : Set (Fin n)) = Set.range f by ext z; simp [f]]
        exact finrank_vectorSpan_range_le ℝ f
          (by rw [Fintype.card_coe]; exact (Nat.sub_add_cancel hIne.card_pos).symm)
      have := hIne.card_pos; omega
  have hIge : I.card ≤ d := by_contra fun hlt ↦ by
    push Not at hlt
    obtain ⟨J, hJI, hJc⟩ := Finset.exists_subset_card_eq (by omega : d + 1 ≤ I.card)
    have hle : d ≤ Convex.affineDim F := by
      rw [Convex.affineDim_def]
      exact (le_of_eq ((affineIndep_of_hasConstMinorSign hx_sign
          (J.orderEmbOfFin hJc)).finrank_vectorSpan (Fintype.card_fin (d + 1))).symm).trans
        (Submodule.finrank_mono (vectorSpan_mono ℝ fun _ ⟨a, ha⟩ ↦ ha ▸ hFeq ▸
          subset_convexHull ℝ _ ⟨_, hJI (Finset.orderEmbOfFin_mem J hJc a), rfl⟩))
    omega
  exact ⟨I, (galeEvenness_iff_isFacet hd hdim hx_inj hx_ext hx_sign (le_antisymm hIge hIle)).mp
    (hFeq ▸ hF), hFeq⟩

/-- For `2 ≤ d` and `d + 1 ≤ n`, `HasConstMinorSign x` puts all `x i` in `P.extremePoints ℝ`. -/
theorem range_subset_extremePoints_of_hasConstMinorSign {d n : ℕ} (hd2 : 2 ≤ d) (hdn : d + 1 ≤ n)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : HasConstMinorSign x) :
    Set.range x ⊆ (convexHull ℝ (Set.range x)).extremePoints ℝ := by
  classical
  rintro _ ⟨k, rfl⟩; let z0 : Fin n := ⟨0, by omega⟩
  let I : Finset (Fin n) := if k.1 < d then blk n 0 d else if Even d then
    blk n (k.1 - (d - 1)) (k.1 + 1) else insert z0 (blk n (k.1 - (d - 2)) (k.1 + 1))
  have hkI : k ∈ I := by dsimp [I]; split_ifs <;> simp [mem_blk]; omega
  have hIcard : I.card = d := by
    dsimp [I]; split_ifs <;> [rw [card_blk (by omega)]; rw [card_blk (by omega)];
      rw [Finset.card_insert_of_notMem (by simp [mem_blk, z0]; omega),
        card_blk (by omega)]] <;> omega
  have hIeven : ∀ j ∉ I, Even (I.filter (j < ·)).card := fun j hj ↦ by
    dsimp [I] at hj ⊢; split_ifs at hj ⊢ with h1 h2
    · rw [Finset.filter_eq_empty_iff.mpr fun i hi h ↦ not_lt_of_ge (by
        rw [mem_blk] at hj hi; omega) (Fin.lt_def.mp h), Finset.card_empty]; exact Even.zero
    · exact even_filter_gt_blk (by simpa [show k.1 + 1 - (k.1 - (d - 1)) = d by omega] using h2)
        (by omega) hj
    · rw [show (insert z0 (blk n (k.1 - (d - 2)) (k.1 + 1))).filter (j < ·) =
          (blk n (k.1 - (d - 2)) (k.1 + 1)).filter (j < ·) from by
        ext i; simp only [Finset.mem_filter, Finset.mem_insert, z0]
        exact ⟨fun ⟨hm, hi⟩ ↦ hm.elim (fun h ↦ by subst h; simp only [Fin.lt_def] at hi; omega)
          (⟨·, hi⟩), fun h ↦ ⟨Or.inr h.1, h.2⟩⟩]
      obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp h2
      exact even_filter_gt_blk ((by omega : k.1 + 1 - (k.1 - (d - 2)) = 2 * m) ▸ even_two_mul m)
        (by omega) fun h ↦ hj (Finset.mem_insert_of_mem h)
  let f := I.orderEmbOfFin hIcard
  have hr (j : Fin n) : j ∉ Set.range f ↔ j ∉ I := by
    rw [range_orderEmbOfFin I hIcard, Finset.mem_coe]
  let V := Finset.univ.image x; have hVcoe : (V : Set _) = Set.range x := by ext z; simp [V]
  have haff_f : AffineIndependent ℝ (x ∘ f) := ((inGeneralPosition_of_hasConstMinorSign hdn
    hx).comp_injective f.injective).affineIndependent_of_card_le (by simp)
  obtain ⟨s, hs, hsp⟩ := hasConstMinorSign_unit hx
  have hm {y} (hy : y ∈ V) (hyr : y ∉ Set.range (x ∘ f)) :
      0 < s * (Affine.Simplex.borderedVertexMatrix (Fin.snoc (x ∘ f) y)).det := by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    have hj : j ∉ I := fun h ↦ hyr <| by
      obtain ⟨i, hi⟩ := not_not.mp ((hr j).not.mpr (not_not.mpr h)); exact ⟨i, congrArg x hi⟩
    obtain ⟨g, _, hd⟩ := det_snoc_orderEmb_eq x f ((hr j).mpr hj)
    rw [hd, image_univ_orderEmbOfFin I hIcard, (hIeven j hj).neg_one_pow, one_mul]; exact hsp g
  obtain ⟨u, c, _, hle, hxeq, hylt⟩ := (Convex.strictHalfspace_convexHull_iff_det_sign
    (by omega : 1 ≤ d) haff_f (hVcoe ▸ Set.range_comp_subset_range f x)).mp
    (hs.elim (fun h1 ↦ Or.inl fun y hy hyr ↦ by simpa [h1] using hm hy hyr)
      (fun h1 ↦ Or.inr fun y hy hyr ↦ by have := hm hy hyr; rw [h1] at this; linarith))
  obtain ⟨ik, hik⟩ := not_not.mp ((hr k).not.mpr (not_not.mpr hkI))
  let sim : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) (d - 1) :=
    ⟨x ∘ f ∘ Fin.cast (by omega), haff_f.comp_embedding (Fin.castOrderIso (by omega)).toEmbedding⟩
  have hsc : sim.closedSimplex = convexHull ℝ (Set.range (x ∘ f)) := by
    rw [Affine.Simplex.closedSimplex_def]; congr 1; ext z; simp only [Set.mem_range, sim]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨_, hi⟩, fun ⟨i, hi⟩ ↦ ⟨Fin.cast (by omega) i, hi⟩⟩
  let P := convexHull ℝ (Set.range x); let F := Convex.supportFaceSet P u
  have hF : Convex.IsFace P F := Convex.isFace_supportFaceSet P u
  have hFeq : F = sim.closedSimplex := by
    rw [hsc]; refine Subset.antisymm (fun z hzF ↦ convexHull_mono (by
      rintro w ⟨⟨j, rfl⟩, hwF⟩; by_contra hjnot
      have := hwF.2 (x (f ⟨0, by omega⟩)) (subset_convexHull ℝ _ ⟨f ⟨0, by omega⟩, rfl⟩)
      have h0 : ⟪x (f ⟨0, by omega⟩), u⟫ = c := hxeq ⟨0, by omega⟩
      linarith [hylt (x j) (Finset.mem_image_of_mem _ (Finset.mem_univ j)) hjnot])
        (hF.isExtreme.convexHull_inter_subset Subset.rfl ⟨hzF.1, hzF⟩))
      (convexHull_min (fun _ ⟨i, hi⟩ ↦ hi ▸
        ⟨subset_convexHull ℝ _ ⟨f i, rfl⟩, fun y hy ↦ (hxeq i).symm ▸ hle y (hVcoe ▸ hy)⟩)
        (hF.convex (convex_convexHull ℝ _)))
  exact (hF.extremePoints_eq ▸ (by rw [hFeq, PaperLib.Convex.extremePoints_closedSimplex]; exact
    ⟨Fin.cast (by omega) ik, congrArg x hik⟩ : x k ∈ F.extremePoints ℝ)).1

end GaleEvenness

/-! ### 3. Combinatorial automorphisms (`cor:conv pres is aut` & `ex:counter convex`) -/
section CombAut

/-- Combinatorial automorphism group of a convex set `P` (automorphisms of its face lattice). -/
abbrev CombAut {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (P : Set E) : Type _ :=
  {F : Set E // Convex.IsFace P F} ≃o {F : Set E // Convex.IsFace P F}

/-- Subgroup of `S_n` preserving `GaleEvenness d n`. -/
def cyclicPolytopeAut (d n : ℕ) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := {σ | ∀ I : Finset (Fin n), GaleEvenness d n I → GaleEvenness d n (I.image σ)}
  mul_mem' hσ hτ I hI := by
    simpa only [Equiv.Perm.coe_mul, ← Finset.image_image] using hσ _ (hτ I hI)
  one_mem' I hI := by simpa using hI
  inv_mem' {σ} hσ I hI :=
    (perm_pres_iff σ hσ (I.image ⇑(σ⁻¹))).mp (by simpa [Finset.image_image] using hI)

/-- Membership characterization for `cyclicPolytopeAut d n`. -/
@[simp] theorem mem_cyclicPolytopeAut_iff {d n : ℕ} {σ : Equiv.Perm (Fin n)} :
    σ ∈ cyclicPolytopeAut d n ↔
      ∀ I : Finset (Fin n), GaleEvenness d n I → GaleEvenness d n (I.image σ) := Iff.rfl

/-- Elements of `cyclicPolytopeAut d n` preserve `GaleEvenness d n` in both directions. -/
theorem galeEvenness_image_iff {d n : ℕ} {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ cyclicPolytopeAut d n) (I : Finset (Fin n)) :
    GaleEvenness d n (I.image σ) ↔ GaleEvenness d n I := perm_pres_iff σ hσ I

private lemma eq_sInter_isFacet_of_isFace {d n : ℕ} (hd : 1 ≤ d)
    {x : Fin n → EuclideanSpace ℝ (Fin d)}
    (hdim : Convex.affineDim (convexHull ℝ (Set.range x)) = d)
    {F : Set (EuclideanSpace ℝ (Fin d))} (hF : Convex.IsFace (convexHull ℝ (Set.range x)) F)
    (hFP : F ≠ convexHull ℝ (Set.range x)) :
    ∃ S : Finset (Set (EuclideanSpace ℝ (Fin d))),
      S.Nonempty ∧ (∀ H ∈ S, Convex.IsFacet (convexHull ℝ (Set.range x)) H) ∧ F = ⋂ H ∈ S, H := by
  classical
  let P := convexHull ℝ (Set.range x)
  have hc₀ex : (interior P).Nonempty := by
    have hne : (Set.range x).Nonempty := by_contra fun hemp ↦ by
      rw [Set.not_nonempty_iff_eq_empty.mp hemp, convexHull_empty, Convex.affineDim_empty] at hdim
      omega
    rw [Convex.affineDim_def, ← direction_affineSpan, affineSpan_convexHull] at hdim
    exact interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr
      ((AffineSubspace.direction_eq_top_iff_of_nonempty (hne.mono (subset_affineSpan ℝ _))).mp
        (Submodule.eq_top_of_finrank_eq (hdim.trans finrank_euclideanSpace_fin.symm)))
  obtain ⟨c₀, hc₀⟩ := hc₀ex; let Q := (-c₀) +ᵥ P; let F₀ := (-c₀) +ᵥ F
  have hQpoly : Convex.IsPolytope Q := ⟨Finset.univ.image fun i ↦ -c₀ + x i, by
    rw [show (Finset.univ.image fun i ↦ -c₀ + x i : Set _) = (-c₀) +ᵥ Set.range x from by
      ext z; simp [mem_vadd_set, add_comm], convexHull_vadd]⟩
  have h0Q : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior Q :=
    ((Homeomorph.vadd (-c₀)).image_interior P) ▸ ⟨c₀, hc₀, by simp⟩
  have hF₀face : Convex.IsFace Q F₀ := F.eq_empty_or_nonempty.elim
    (fun he ↦ by simpa [F₀, he] using Convex.isFace_empty Q) fun hFne ↦ by
      obtain ⟨u, hu⟩ := (Convex.isFace_iff_exists_supportFaceSet hFne).mp hF
      rw [show F₀ = (-c₀) +ᵥ Convex.supportFaceSet P u from congrArg ((-c₀) +ᵥ ·) hu,
        ← Convex.supportFaceSet_vadd]; exact Convex.isFace_supportFaceSet Q u
  obtain ⟨hQ'poly, h0Q', hQ''⟩ := Convex.isPolytope_oneSidedPolar_of_zero_mem_interior hQpoly h0Q
  let Q' := InnerProductSpace.oneSidedPolar Q; let F' := Convex.dualFace Q' F₀
  have hF'ne : F'.Nonempty := by_contra fun hemp ↦ by
    have hinv := Convex.dualFace_dualFace_of_zero_mem_interior hQpoly h0Q hF₀face
    rw [show Convex.dualFace Q' F₀ = F' from rfl, Set.not_nonempty_iff_eq_empty.mp hemp,
      Convex.dualFace_empty] at hinv
    exact hFP (by simpa [F₀, Q, vadd_vadd] using (congrArg (c₀ +ᵥ ·) hinv).symm)
  let T := hQ'poly.extremePoints_finite.toFinset.filter (· ∈ F')
  have hTcoe : (T : Set _) = Q'.extremePoints ℝ ∩ F' := by ext z; simp [T, Q']
  have hF'eq : F' = convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin d))) :=
    hTcoe ▸ Convex.IsFace.eq_convexHull_extremePoints hQ'poly
      (Convex.isFace_dualFace_of_isPolytope hQpoly hF₀face)
  have hTne : T.Nonempty := by_contra fun hemp ↦ by
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.coe_empty, convexHull_empty] at hF'eq
    exact hF'ne.ne_empty hF'eq
  have hF₀eq : F₀ = ⋂ w ∈ T, Convex.dualFace Q {w} := by
    rw [← Convex.dualFace_dualFace_of_zero_mem_interior hQpoly h0Q hF₀face,
      show Convex.dualFace Q' F₀ = F' from rfl, hF'eq]
    ext z; simp only [Convex.mem_dualFace_iff, Set.mem_iInter, Set.mem_singleton_iff, forall_eq]
    obtain ⟨w₀, hw₀⟩ := hTne
    refine ⟨fun ⟨hzQ, h⟩ w hw ↦ ⟨hzQ, h w (subset_convexHull ℝ _ hw)⟩, fun h ↦
      ⟨(h w₀ hw₀).1, fun w hw ↦ convexHull_min (t := {y | ⟪y, z⟫ = 1}) (fun y hy ↦ (h y hy).2)
        (fun a (ha : ⟪a, z⟫ = 1) b (hb : ⟪b, z⟫ = 1) r t _ _ hrt ↦ by
          simp only [Set.mem_ofPred_eq, inner_add_left, real_inner_smul_left] at ha hb ⊢
          rw [ha, hb, ← add_mul, hrt, one_mul]) hw⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := ⟨⟨EuclideanSpace.single ⟨0, hd⟩ 1, 0,
    fun h ↦ by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, hd⟩) h⟩⟩
  refine ⟨T.image fun w ↦ c₀ +ᵥ Convex.dualFace Q {w}, hTne.image _, fun H hH ↦ ?_, ?_⟩
  · obtain ⟨w, hwT, rfl⟩ := Finset.mem_image.mp hH
    have hfac := Convex.isFacet_dualFace_singleton_of_mem_extremePoints hQ'poly h0Q'
      (hTcoe ▸ Finset.mem_coe.mpr hwT).1
    rw [hQ''] at hfac; simpa [Q, vadd_vadd] using (Convex.isFacet_vadd c₀ Q _).mpr hfac
  · ext z; simp only [Finset.mem_image, Set.mem_iInter, forall_exists_index, and_imp]
    rw [show z ∈ F ↔ (-c₀) + z ∈ F₀ by simp [F₀, mem_vadd_set, add_comm], hF₀eq]
    simp only [Set.mem_iInter]
    exact ⟨fun hz _ w hw hH ↦ hH ▸ mem_vadd_set.mpr ⟨-c₀ + z, hz w hw, by simp⟩,
      fun h w hw ↦ by obtain ⟨y, hy, hyz⟩ := h _ w hw rfl; simpa [← hyz] using hy⟩

private lemma mem_convexHull_image_iff_mem {d n : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin d)}
    (hx_inj : Function.Injective x)
    (hx_ext : Set.range x ⊆ (convexHull ℝ (Set.range x)).extremePoints ℝ)
    (K : Finset (Fin n)) (i : Fin n) : x i ∈ convexHull ℝ (x '' (K : Set (Fin n))) ↔ i ∈ K := by
  refine ⟨fun hi ↦ ?_, fun hi ↦ subset_convexHull ℝ _ ⟨i, hi, rfl⟩⟩
  have hsub := convexHull_mono (𝕜 := ℝ) (Set.image_subset_range x (K : Set (Fin n)))
  obtain ⟨j, hj, hij⟩ := extremePoints_convexHull_subset
    ⟨hi, fun a ha b hb hab ↦ (hx_ext ⟨i, rfl⟩).2 (hsub ha) (hsub hb) hab⟩
  exact hx_inj hij ▸ hj

private lemma isFacet_iff_maximal_proper_face {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {P F : Set E} (hP : Convex.IsPolytope P)
    (hF : Convex.IsFace P F) (hFne : F.Nonempty) (hFP : F ≠ P) :
    Convex.IsFacet P F ↔ ∀ G : Set E, Convex.IsFace P G → G ≠ P → F ⊆ G → G = F := by
  refine ⟨fun hFac G hG hGP hFG ↦ by_contra fun hGF ↦ ?_, fun hmax ↦ ?_⟩
  · have hGFexp : IsExposed ℝ G F := by
      simpa [Set.inter_eq_left.mpr hFG] using hF.inter_of_subset hG.subset
    have h1 := TauCeti.finrank_vectorSpan_lt_of_disjoint_intrinsicInterior (hF.convex hP.convex)
      hFne hFG (Set.disjoint_left.mpr fun _ hxF hxG ↦
        hGF (hGFexp.eq_of_mem_intrinsicInterior (intrinsicInterior_subset hxF) hxG).symm)
    have h2 := TauCeti.finrank_vectorSpan_lt_of_disjoint_intrinsicInterior (hG.convex hP.convex)
      (hFne.mono hFG) hG.subset (Set.disjoint_left.mpr fun _ hxG hxP ↦
        hGP (hG.eq_of_mem_intrinsicInterior (intrinsicInterior_subset hxG) hxP))
    have := hFac.finrank_vectorSpan; omega
  · obtain ⟨H, hH, hFH⟩ := Convex.exists_isFacet_superset hP hF hFne hFP
    exact (hmax H hH.isFace hH.ne hFH) ▸ hH

private lemma isFace_mapFace_of_cyclicPolytopeAut {d n : ℕ} (hd : 1 ≤ d)
    {x : Fin n → EuclideanSpace ℝ (Fin d)}
    (hdim : Convex.affineDim (convexHull ℝ (Set.range x)) = d) (hx_inj : Function.Injective x)
    (hx_ext : Set.range x ⊆ (convexHull ℝ (Set.range x)).extremePoints ℝ)
    (hx_sign : HasConstMinorSign x) {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ cyclicPolytopeAut d n)
    {F : Set (EuclideanSpace ℝ (Fin d))} (hF : Convex.IsFace (convexHull ℝ (Set.range x)) F) :
    Convex.IsFace (convexHull ℝ (Set.range x))
      (convexHull ℝ (x '' (σ '' {i : Fin n | x i ∈ F}))) := by
  classical
  let P := convexHull ℝ (Set.range x); let idx (G : Set _) := Finset.univ.filter (x · ∈ G)
  rw [show convexHull ℝ (x '' (σ '' {i : Fin n | x i ∈ F})) =
      convexHull ℝ (x '' ((idx F).image σ : Set (Fin n))) from by congr 2; ext z; simp [idx]]
  by_cases hFP : F = P
  · have hI : idx F = Finset.univ := Finset.eq_univ_iff_forall.mpr fun i ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hFP ▸ subset_convexHull ℝ _ ⟨i, rfl⟩⟩
    simpa [hI] using Convex.isFace_self P
  · obtain ⟨S, hSne, hSfac, hFeq⟩ := eq_sInter_isFacet_of_isFace hd hdim hF hFP
    choose J hJG hJH using fun H (hH : H ∈ S) ↦
      (isFacet_iff_exists_galeEvenness hd hdim hx_inj hx_ext hx_sign H).mp (hSfac H hH)
    let H' (H : Set _) (hH : H ∈ S) := convexHull ℝ (x '' ((J H hH).image σ : Set (Fin n)))
    have hH'_fac (H : Set _) (hH : H ∈ S) : Convex.IsFacet P (H' H hH) :=
      (galeEvenness_iff_isFacet hd hdim hx_inj hx_ext hx_sign (hσ _ (hJG H hH)).1).mpr
        (hσ _ (hJG H hH))
    let F' := ⋂ H ∈ S.attach, H' H.1 H.2
    have hind (T : Finset {H // H ∈ S}) (hT : T.Nonempty) :
        Convex.IsFace P (⋂ H ∈ T, H' H.1 H.2) :=
      Finset.Nonempty.cons_induction (fun a ↦ by simpa using (hH'_fac a.1 a.2).isFace)
        (fun a _ _ _ ih ↦ by simpa only [Finset.cons_eq_insert, Finset.set_biInter_insert] using
          (hH'_fac a.1 a.2).isFace.inter ih) hT
    have hF'face : Convex.IsFace P F' :=
      hind S.attach ⟨⟨hSne.choose, hSne.choose_spec⟩, Finset.mem_attach _ _⟩
    have hmem_F' (i : Fin n) : x i ∈ F' ↔ i ∈ (idx F).image σ := by
      simp only [F', Set.mem_iInter, Finset.mem_attach, forall_true_left, Subtype.forall, H',
        mem_convexHull_image_iff_mem hx_inj hx_ext, Finset.mem_image, idx, Finset.mem_filter,
        Finset.mem_univ, true_and]
      have hJH_mem (H : Set _) (hH : H ∈ S) (k : Fin n) : x k ∈ H ↔ k ∈ J H hH := by
        nth_rw 1 [hJH H hH]; exact mem_convexHull_image_iff_mem hx_inj hx_ext _ _
      refine ⟨fun h ↦ ⟨σ⁻¹ i, ?_, by simp⟩, fun ⟨k, hkF, hki⟩ H hH ↦ ?_⟩
      · rw [hFeq, Set.mem_iInter₂]; intro H hH; obtain ⟨k, hkJ, hki⟩ := h H hH
        exact (hJH_mem H hH (σ⁻¹ i)).mpr (by simpa [← hki] using hkJ)
      · rw [hFeq, Set.mem_iInter₂] at hkF; exact ⟨k, (hJH_mem H hH k).mp (hkF H hH), hki⟩
    have hF'eq : F' = convexHull ℝ (x '' ((idx F).image σ : Set (Fin n))) := by
      rw [convexHull_sep_eq_of_isFace hx_ext hF'face]; congr 2; ext k
      simp only [Set.mem_ofPred_eq, hmem_F', Finset.mem_coe]
    exact hF'eq ▸ hF'face

private noncomputable def combAutEquivWithFace {d n : ℕ} (hd : 1 ≤ d)
    {x : Fin n → EuclideanSpace ℝ (Fin d)}
    (hdim : Convex.affineDim (convexHull ℝ (Set.range x)) = d) (hx_inj : Function.Injective x)
    (hx_ext : Set.range x ⊆ (convexHull ℝ (Set.range x)).extremePoints ℝ)
    (hx_sign : HasConstMinorSign x) :
    { e : CombAut (convexHull ℝ (Set.range x)) ≃* cyclicPolytopeAut d n //
      ∀ (φ : CombAut (convexHull ℝ (Set.range x)))
        (F : {F : Set (EuclideanSpace ℝ (Fin d)) //
          Convex.IsFace (convexHull ℝ (Set.range x)) F}),
        (φ F).1 = convexHull ℝ (x '' ((e φ).1 '' {i : Fin n | x i ∈ F.1})) } := by
  classical
  let P := convexHull ℝ (Set.range x)
  have hPpoly : Convex.IsPolytope P := ⟨Finset.univ.image x, by simp [P]⟩
  let idx (F : Set _) := Finset.univ.filter (x · ∈ F)
  have hidx_eq {F : Set _} (hF : Convex.IsFace P F) :
      F = convexHull ℝ (x '' (idx F : Set (Fin n))) := by
    rw [show (idx F : Set (Fin n)) = {i | x i ∈ F} from by ext; simp [idx]]
    exact convexHull_sep_eq_of_isFace hx_ext hF
  let mapFace (σ : Equiv.Perm (Fin n)) (F : Set _) :=
    convexHull ℝ (x '' ((idx F).image σ : Set (Fin n)))
  have hmap_face (σ : Equiv.Perm (Fin n)) (hσ : σ ∈ cyclicPolytopeAut d n) {F : Set _}
      (hF : Convex.IsFace P F) : Convex.IsFace P (mapFace σ F) := by
    simpa [mapFace, idx, Finset.coe_image] using
      isFace_mapFace_of_cyclicPolytopeAut hd hdim hx_inj hx_ext hx_sign hσ hF
  have hidx_map (σ : Equiv.Perm (Fin n)) (F : Set _) : idx (mapFace σ F) = (idx F).image σ := by
    ext i; simp only [idx, Finset.mem_filter, Finset.mem_univ, true_and, mapFace]
    exact mem_convexHull_image_iff_mem hx_inj hx_ext _ _
  have hmap_mul (σ τ : Equiv.Perm (Fin n)) (F : Set _) :
      mapFace (σ * τ) F = mapFace σ (mapFace τ F) := by
    simp only [mapFace, hidx_map, Finset.image_image]; rfl
  have hmap_one {F : Set _} (hF : Convex.IsFace P F) : mapFace 1 F = F := by
    (conv_rhs => rw [hidx_eq hF]); simp [mapFace]
  have hmap_mono (σ : Equiv.Perm (Fin n)) {F₁ F₂ : Set _} (h12 : F₁ ⊆ F₂) :
      mapFace σ F₁ ⊆ mapFace σ F₂ :=
    convexHull_mono (Set.image_mono (Finset.coe_subset.mpr (Finset.image_subset_image fun i hi ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h12 (Finset.mem_filter.mp hi).2⟩)))
  let toComb : cyclicPolytopeAut d n →* CombAut P :=
    { toFun := fun σ ↦
        { toFun := fun F ↦ ⟨mapFace σ.1 F.1, hmap_face σ.1 σ.2 F.2⟩
          invFun := fun F ↦
            ⟨mapFace σ.1⁻¹ F.1, hmap_face σ.1⁻¹ ((cyclicPolytopeAut d n).inv_mem σ.2) F.2⟩
          left_inv := fun F ↦ Subtype.ext (by dsimp; rw [← hmap_mul, inv_mul_cancel, hmap_one F.2])
          right_inv := fun F ↦ Subtype.ext (by dsimp; rw [← hmap_mul, mul_inv_cancel, hmap_one F.2])
          map_rel_iff' := fun {F₁ F₂} ↦ ⟨fun h ↦ by
            have h' := hmap_mono σ.1⁻¹ (show mapFace σ.1 F₁.1 ⊆ mapFace σ.1 F₂.1 from h)
            rwa [← hmap_mul, ← hmap_mul, inv_mul_cancel, hmap_one F₁.2, hmap_one F₂.2] at h',
            hmap_mono σ.1⟩ }
      map_one' := by ext F; simp [hmap_one F.2]
      map_mul' := fun σ τ ↦ by ext F; simp [hmap_mul] }
  let v (i : Fin n) : {F // Convex.IsFace P F} := ⟨{x i},
    (hPpoly.isFace_iff_isExtreme (convex_singleton _)).mpr
      (isExtreme_singleton.mpr (hx_ext ⟨i, rfl⟩))⟩
  let bot : {F // Convex.IsFace P F} := ⟨∅, Convex.isFace_empty P⟩
  let top : {F // Convex.IsFace P F} := ⟨P, Convex.isFace_self P⟩
  have hbij : Function.Bijective toComb := by
    refine ⟨fun σ₁ σ₂ heq ↦ Subtype.ext (Equiv.Perm.ext fun i ↦ ?_), fun φ ↦ ?_⟩
    · have h1 := congrArg (fun φ : CombAut P ↦ (φ (v i)).1) heq
      have hidx_s : idx {x i} = {i} := by ext j; simp [idx, hx_inj.eq_iff]
      change mapFace σ₁.1 {x i} = mapFace σ₂.1 {x i} at h1
      simp only [mapFace, hidx_s, Finset.image_singleton, Finset.coe_singleton, Set.image_singleton,
        convexHull_singleton, Set.singleton_eq_singleton_iff] at h1; exact hx_inj h1
    · have hbot (ψ : CombAut P) : (ψ bot).1 = ∅ := Set.subset_empty_iff.mp (Subtype.mk_le_mk.mp
        ((ψ.le_symm_apply (x := bot) (y := bot)).mp (Subtype.mk_le_mk.mpr (Set.empty_subset _))))
      have hne_pt (ψ : CombAut P) (i : Fin n) : (ψ (v i)).1.Nonempty :=
        Set.nonempty_iff_ne_empty.mpr fun he ↦ Set.singleton_ne_empty (x i)
          (congrArg Subtype.val (ψ.injective (Subtype.ext (he.trans (hbot ψ).symm))))
      have hpt (ψ : CombAut P) (i : Fin n) : ∃ j : Fin n, (ψ (v i)).1 = {x j} := by
        have hIne : (idx (ψ (v i)).1).Nonempty := by_contra fun hemp ↦ by
          have heq := hidx_eq (ψ (v i)).2
          rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.coe_empty, Set.image_empty,
            convexHull_empty] at heq; exact (hne_pt ψ i).ne_empty heq
        obtain ⟨j, hj⟩ := hIne
        have hpre : (ψ.symm (v j)).1 ⊆ {x i} := Subtype.mk_le_mk.mp <| ψ.symm_apply_le.mpr
          (Subtype.mk_le_mk.mpr (Set.singleton_subset_iff.mpr (Finset.mem_filter.mp hj).2))
        obtain ⟨y, hy⟩ := hne_pt ψ.symm j
        have h' := congrArg (fun z ↦ (ψ z).1) (Subtype.ext (Set.Subset.antisymm hpre
          (Set.singleton_subset_iff.mpr ((hpre hy : y = x i) ▸ hy))) : ψ.symm (v j) = v i)
        simp only [OrderIso.apply_symm_apply] at h'; exact ⟨j, h'.symm⟩
      choose f hf using hpt φ; choose g hg using hpt φ.symm
      let σ : Equiv.Perm (Fin n) :=
        { toFun := f, invFun := g
          left_inv := fun i ↦ by
            have h1 := congrArg (fun z ↦ (φ.symm z).1) (Subtype.ext (hf i) : φ (v i) = v (f i))
            rw [OrderIso.symm_apply_apply] at h1
            exact hx_inj (Set.singleton_eq_singleton_iff.mp ((hg (f i)).symm.trans h1.symm))
          right_inv := fun j ↦ by
            have h1 := congrArg (fun z ↦ (φ z).1) (Subtype.ext (hg j) : φ.symm (v j) = v (g j))
            rw [OrderIso.apply_symm_apply] at h1
            exact hx_inj (Set.singleton_eq_singleton_iff.mp ((hf (g j)).symm.trans h1.symm)) }
      have hφ_eq (F : {F // Convex.IsFace P F}) : (φ F).1 = mapFace σ F.1 := by
        have hidx_φ : idx (φ F).1 = (idx F.1).image σ := by
          ext i; simp only [idx, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          have hmem (k : Fin n) (Q : {F // Convex.IsFace P F}) : x k ∈ Q.1 ↔ v k ≤ Q :=
            Set.singleton_subset_iff.symm
          rw [hmem i (φ F), ← φ.symm_apply_le,
            show φ.symm (v i) = v (σ⁻¹ i) from Subtype.ext (hg i), ← hmem (σ⁻¹ i) F]
          exact ⟨fun h ↦ ⟨σ⁻¹ i, h, by simp⟩, fun ⟨k, hk, hki⟩ ↦ by simpa [← hki] using hk⟩
        rw [hidx_eq (φ F).2, hidx_φ]
      have htop : (φ top).1 = P := Set.Subset.antisymm (φ top).2.subset (Subtype.mk_le_mk.mp
        ((φ.symm_apply_le (x := top) (y := top)).mp (Subtype.mk_le_mk.mpr (φ.symm top).2.subset)))
      have hσ_mem : σ ∈ cyclicPolytopeAut d n := fun I hI ↦ by
        have hFac : Convex.IsFacet P (convexHull ℝ (x '' (I : Set (Fin n)))) :=
          (galeEvenness_iff_isFacet hd hdim hx_inj hx_ext hx_sign hI.1).mpr hI
        have hFac' : Convex.IsFacet P (φ ⟨_, hFac.isFace⟩).1 := by
          have hFacMax :=
            (isFacet_iff_maximal_proper_face hPpoly hFac.isFace hFac.nonempty hFac.ne).mp hFac
          have hne : (φ ⟨_, hFac.isFace⟩).1.Nonempty := Set.nonempty_iff_ne_empty.mpr fun he ↦
            hFac.nonempty.ne_empty (congrArg Subtype.val
              (φ.injective (Subtype.ext (he.trans (hbot φ).symm))))
          have hneP : (φ ⟨_, hFac.isFace⟩).1 ≠ P := fun he ↦
            hFac.ne (congrArg Subtype.val (φ.injective (Subtype.ext (he.trans htop.symm))))
          rw [isFacet_iff_maximal_proper_face hPpoly (φ ⟨_, hFac.isFace⟩).2 hne hneP]
          intro G hG hGP hle
          have hGneP : (φ.symm ⟨G, hG⟩).1 ≠ P := fun he ↦ hGP <| by
            simpa [htop] using congrArg (fun z ↦ (φ z).1) (Subtype.ext he : φ.symm ⟨G, hG⟩ = top)
          simpa using congrArg (fun z ↦ (φ z).1) (Subtype.ext (hFacMax _ (φ.symm ⟨G, hG⟩).2
            hGneP (Subtype.mk_le_mk.mp (φ.le_symm_apply.mpr hle))) :
              φ.symm ⟨G, hG⟩ = ⟨_, hFac.isFace⟩)
        have hidx_I : idx (convexHull ℝ (x '' (I : Set (Fin n)))) = I := by
          ext k; simp only [idx, Finset.mem_filter, Finset.mem_univ, true_and]
          exact mem_convexHull_image_iff_mem hx_inj hx_ext _ _
        have hIm : (φ ⟨_, hFac.isFace⟩).1 =
            convexHull ℝ (x '' ((I.image σ : Finset _) : Set _)) := by
          rw [hφ_eq]; simp [mapFace, hidx_I]
        rw [hIm] at hFac'
        exact (galeEvenness_iff_isFacet hd hdim hx_inj hx_ext hx_sign
          (by rw [card_img _ σ.injective, hI.1])).mp hFac'
      exact ⟨⟨σ, hσ_mem⟩, RelIso.ext fun F ↦ Subtype.ext (hφ_eq F).symm⟩
  let g := MulEquiv.ofBijective toComb hbij
  refine ⟨g.symm, fun φ F ↦ ?_⟩
  have hface := congrArg (fun ψ : CombAut P ↦ (ψ F).1) (g.apply_symm_apply φ)
  change mapFace (g.symm φ).1 F.1 = (φ F).1 at hface
  rw [← hface]; dsimp only [mapFace, idx]
  rw [show ((Finset.univ.filter (x · ∈ F.1)).image (g.symm φ).1 : Set (Fin n)) =
      (g.symm φ).1 '' {i : Fin n | x i ∈ F.1} from by ext; simp]

/-- Isomorphism `CombAut P ≃* cyclicPolytopeAut d n` for a cyclic polytope `P`. -/
noncomputable def combAutEquivCyclicPolytopeAut {d n : ℕ} (hd : 1 ≤ d)
    {x : Fin n → EuclideanSpace ℝ (Fin d)}
    (hdim : Convex.affineDim (convexHull ℝ (Set.range x)) = d) (hx_inj : Function.Injective x)
    (hx_ext : Set.range x ⊆ (convexHull ℝ (Set.range x)).extremePoints ℝ)
    (hx_sign : HasConstMinorSign x) :
    CombAut (convexHull ℝ (Set.range x)) ≃* cyclicPolytopeAut d n :=
  (combAutEquivWithFace hd hdim hx_inj hx_ext hx_sign).1

/-- Face-action characterization of `combAutEquivCyclicPolytopeAut`. -/
theorem combAutEquivCyclicPolytopeAut_apply_face {d n : ℕ} (hd : 1 ≤ d)
    {x : Fin n → EuclideanSpace ℝ (Fin d)}
    (hdim : Convex.affineDim (convexHull ℝ (Set.range x)) = d) (hx_inj : Function.Injective x)
    (hx_ext : Set.range x ⊆ (convexHull ℝ (Set.range x)).extremePoints ℝ)
    (hx_sign : HasConstMinorSign x) (φ : CombAut (convexHull ℝ (Set.range x)))
    (F : {F : Set (EuclideanSpace ℝ (Fin d)) //
      Convex.IsFace (convexHull ℝ (Set.range x)) F}) :
    (φ F).1 = convexHull ℝ (x ''
      (((combAutEquivCyclicPolytopeAut hd hdim hx_inj hx_ext hx_sign φ).1) ''
        {i : Fin n | x i ∈ F.1})) :=
  (combAutEquivWithFace hd hdim hx_inj hx_ext hx_sign).2 φ F

/-- `CombAut (convexHull ℝ (Set.range x)) ≃* cyclicPolytopeAut d n` for `IsPositiveMatrix x`. -/
noncomputable def combAutEquivCyclicPolytopeAut_of_isPositiveMatrix {d n : ℕ} (hd : 2 ≤ d)
    (hdn : d + 1 ≤ n) {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : IsPositiveMatrix x) :
    CombAut (convexHull ℝ (Set.range x)) ≃* cyclicPolytopeAut d n :=
  combAutEquivCyclicPolytopeAut (by omega)
    (affineDim_convexHull_of_hasConstMinorSign hdn (Or.inl hx))
    ((inGeneralPosition_of_hasConstMinorSign hdn (Or.inl hx)).injective (by omega))
    (range_subset_extremePoints_of_hasConstMinorSign hd hdn (Or.inl hx)) (Or.inl hx)

/-- Face-action characterization of `combAutEquivCyclicPolytopeAut_of_isPositiveMatrix`. -/
theorem combAutEquivCyclicPolytopeAut_of_isPositiveMatrix_apply_face {d n : ℕ} (hd : 2 ≤ d)
    (hdn : d + 1 ≤ n) {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : IsPositiveMatrix x)
    (φ : CombAut (convexHull ℝ (Set.range x)))
    (F : {F : Set (EuclideanSpace ℝ (Fin d)) //
      Convex.IsFace (convexHull ℝ (Set.range x)) F}) :
    (φ F).1 = convexHull ℝ (x ''
      (((combAutEquivCyclicPolytopeAut_of_isPositiveMatrix hd hdn hx φ).1) ''
        {i : Fin n | x i ∈ F.1})) :=
  combAutEquivCyclicPolytopeAut_apply_face (by omega) _ _ _ _ φ F

/-- If `IsPositiveMatrix x` and `IsPositiveMatrix (permPts σ x)`,
then `σ ∈ cyclicPolytopeAut d n`. -/
theorem cyclicPolytopeAut_of_isPositiveMatrix_permPts {d n : ℕ} {σ : Equiv.Perm (Fin n)}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : IsPositiveMatrix x)
    (hxσ : IsPositiveMatrix (permPts σ x)) : σ ∈ cyclicPolytopeAut d n := by
  rcases eq_or_ne d 0 with rfl | hd0
  · intro I hI; have hI0 := Finset.card_eq_zero.mp hI.1; subst hI0; simpa using hI
  by_cases hnd : n ≤ d
  · intro I hI; have hle : I.card ≤ n := by simpa using I.card_le_univ
    have hIeq : I = Finset.univ :=
      Finset.eq_univ_of_card I (by rw [Fintype.card_fin]; have := hI.1; omega)
    rw [hIeq, Finset.image_univ_of_surjective σ.surjective]; exact hIeq ▸ hI
  have hdn : d + 1 ≤ n := by omega
  rcases eq_or_ne d 1 with rfl | hd1
  · have hst {y : Fin n → EuclideanSpace ℝ (Fin 1)} (hy : IsPositiveMatrix y) :
        StrictMono (fun i : Fin n ↦ y i ⟨0, Nat.one_pos⟩) := fun i j hij ↦ by
      let f : Fin 2 ↪o Fin n := OrderEmbedding.ofStrictMono ![i, j]
        (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all)
      have hp := hy f
      rw [Affine.Simplex.det_borderedVertexMatrix_eq_det_sub, Matrix.det_unique] at hp
      exact sub_pos.mp hp
    have hσinv : StrictMono (⇑σ⁻¹) := fun i j hij ↦ (hst hx).lt_iff_lt.mp <| by
      simpa [permPts_apply] using hst hxσ hij
    have hσm : StrictMono (⇑σ) := fun i j hij ↦ by_contra fun hle ↦
      (lt_or_eq_of_le (not_lt.mp hle)).elim (fun hlt ↦ not_lt_of_gt hij (by simpa using hσinv hlt))
        (fun heq ↦ hij.ne (σ.injective heq.symm))
    rw [show σ = 1 from Equiv.Perm.ext fun i ↦
      le_antisymm (by simpa using hσinv.id_le (σ i)) (hσm.id_le i)]
    exact (cyclicPolytopeAut 1 n).one_mem
  · have hd2 : 2 ≤ d := by omega
    have hdim1 := affineDim_convexHull_of_hasConstMinorSign hdn (Or.inl hx)
    have hx_inj1 := (inGeneralPosition_of_hasConstMinorSign hdn (Or.inl hx)).injective (by omega)
    have hx_ext1 := range_subset_extremePoints_of_hasConstMinorSign hd2 hdn (Or.inl hx)
    have hrange : Set.range (permPts σ x) = Set.range x := by
      ext z; exact ⟨fun ⟨i, hi⟩ ↦ ⟨σ⁻¹ i, by simpa [permPts_apply] using hi⟩,
        fun ⟨i, hi⟩ ↦ ⟨σ i, by simpa [permPts_apply] using hi⟩⟩
    have hx_inj2 : Function.Injective (permPts σ x) := fun i j hij ↦
      σ⁻¹.injective (hx_inj1 (by simpa [permPts_apply] using hij))
    intro I hI
    have hcard : (I.image σ).card = d := by rw [card_img _ σ.injective, hI.1]
    have himg : permPts σ x '' ((I.image σ : Finset (Fin n)) : Set (Fin n)) =
        x '' (I : Set (Fin n)) := by
      ext z; simp only [Set.mem_image, Finset.mem_coe, Finset.mem_image, permPts_apply]
      exact ⟨fun ⟨_, ⟨i, hi, rfl⟩, hz⟩ ↦ ⟨i, hi, by simpa using hz⟩,
        fun ⟨i, hi, hz⟩ ↦ ⟨σ i, ⟨i, hi, rfl⟩, by simpa using hz⟩⟩
    rw [← galeEvenness_iff_isFacet (by omega) (hrange ▸ hdim1) hx_inj2 (hrange ▸ hx_ext1)
      (Or.inl hxσ) hcard, himg, hrange]
    exact (galeEvenness_iff_isFacet (by omega) hdim1 hx_inj1 hx_ext1 (Or.inl hx) hI.1).mpr hI

/-- `C^d_n ≤ cyclicPolytopeAut d n` for all `d` and `n`. -/
theorem posMatStab_le_cyclicPolytopeAut (d n : ℕ) : posMatStab d n ≤ cyclicPolytopeAut d n :=
  fun _ hσ ↦ let ⟨x, hx⟩ := nonempty_positiveMatrices d n
    cyclicPolytopeAut_of_isPositiveMatrix_permPts hx (hσ x hx)

/-- **Corollary (`cor:conv pres is aut`, L331–350)**: any `σ` preserving positivity of `[1; x]`
induces a combinatorial automorphism of the cyclic polytope `P = convexHull ℝ (Set.range x)`. -/
noncomputable def combAut_of_permPts_isPositiveMatrix {d n : ℕ} (hd : 2 ≤ d) (hdn : d + 1 ≤ n)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : IsPositiveMatrix x)
    {σ : Equiv.Perm (Fin n)} (hxσ : IsPositiveMatrix (permPts σ x)) :
    CombAut (convexHull ℝ (Set.range x)) :=
  (combAutEquivCyclicPolytopeAut_of_isPositiveMatrix hd hdn hx).symm
    ⟨σ, cyclicPolytopeAut_of_isPositiveMatrix_permPts hx hxσ⟩

/-- `Fin.revPerm` preserves `GaleEvenness d n` for all `d` and `n`. -/
theorem revPerm_mem_cyclicPolytopeAut (d n : ℕ) : Fin.revPerm ∈ cyclicPolytopeAut d n :=
  fun I hI ↦ ⟨by rw [card_img _ Fin.revPerm.injective, hI.1], fun j₁ hj₁ j₂ hj₂ ↦ by
    have h1 := card_filter_gt_rev I hj₁; have h2 := card_filter_gt_rev I hj₂
    rw [show ((I.image Fin.revPerm).filter (j₁ < ·)).card =
        I.card - (I.filter (Fin.revPerm j₁ < ·)).card by omega,
      show ((I.image Fin.revPerm).filter (j₂ < ·)).card =
        I.card - (I.filter (Fin.revPerm j₂ < ·)).card by omega,
      Nat.even_sub (by omega), Nat.even_sub (by omega)]
    simpa [Fin.revPerm_apply] using hI.2 _ (notMem_image_rev hj₁) _ (notMem_image_rev hj₂)⟩

/-- For odd `d` and `2 ≤ n`, swapping endpoints `0 ↔ ⟨n - 1, _⟩` preserves `GaleEvenness`. -/
theorem swap_zero_last_mem_cyclicPolytopeAut {d n : ℕ} (hd : Odd d) (hn : 2 ≤ n) :
    Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨n - 1, by omega⟩ ∈ cyclicPolytopeAut d n := by
  let z0 : Fin n := ⟨0, by omega⟩; let zn : Fin n := ⟨n - 1, by omega⟩; let sw := Equiv.swap z0 zn
  have hsw {a : Fin n} (h0 : a ≠ z0) (h1 : a ≠ zn) : sw a = a := Equiv.swap_apply_of_ne_of_ne h0 h1
  have hcase (I : Finset (Fin n)) (hI : GaleEvenness d n I) (h0 : z0 ∈ I) (hn' : zn ∉ I) :
      GaleEvenness d n (I.image sw) := by
    refine ⟨by rw [card_img _ sw.injective, hI.1], fun j₁ hj₁ j₂ hj₂ ↦ ?_⟩
    have hodd (j : Fin n) (hj : j ∉ I.image sw) : Odd ((I.image sw).filter (j < ·)).card := by
      have hje : ∀ y ∉ I, Even (I.filter (y < ·)).card := fun y hy ↦ (hI.2 y hy zn hn').mpr <| by
        rw [filter_gt_last I (by omega), Finset.card_empty]; exact Even.zero
      by_cases hj0 : j = z0
      · rw [hj0, filter_gt_zero _ (by omega) (hj0 ▸ hj), card_img _ sw.injective, hI.1]; exact hd
      · have hjI : j ∉ I := fun h ↦ hj (Finset.mem_image.mpr ⟨j, h, hsw hj0
          fun hjn ↦ hj (hjn ▸ Finset.mem_image.mpr ⟨z0, h0, Equiv.swap_apply_left _ _⟩)⟩)
        have hjlt : j < zn := Fin.lt_def.mpr (lt_of_le_of_ne (Nat.le_pred_of_lt j.2) fun hjn ↦
          hj (Fin.ext hjn ▸ Finset.mem_image.mpr ⟨z0, h0, Equiv.swap_apply_left _ _⟩))
        have hflt : (I.image sw).filter (j < ·) = insert zn (I.filter (j < ·)) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_image]
          refine ⟨fun ⟨⟨k, hk, hki⟩, hjk⟩ ↦ ?_, fun h ↦ ?_⟩
          · rcases eq_or_ne k z0 with rfl | hk0
            · exact Or.inl (hki ▸ Equiv.swap_apply_left _ _)
            · rcases eq_or_ne k zn with rfl | hkn; · exact absurd hk hn'
              exact Or.inr ⟨(hki ▸ hsw hk0 hkn) ▸ hk, hjk⟩
          · rcases h with rfl | ⟨hk, hjk⟩
            · exact ⟨⟨z0, h0, Equiv.swap_apply_left _ _⟩, hjlt⟩
            · exact ⟨⟨i, hk, hsw (fun h ↦ by simp [z0, h, Fin.lt_def] at hjk)
                fun h ↦ hn' (h ▸ hk)⟩, hjk⟩
        rw [hflt, Finset.card_insert_of_notMem fun h ↦ hn' (Finset.mem_filter.mp h).1]
        exact (hje j hjI).add_one
    exact ⟨fun he ↦ absurd he (Nat.not_even_iff_odd.mpr (hodd j₁ hj₁)),
      fun he ↦ absurd he (Nat.not_even_iff_odd.mpr (hodd j₂ hj₂))⟩
  intro I hI; by_cases hsame : z0 ∈ I ↔ zn ∈ I
  · have hmem (k : Fin n) (hk : k ∈ I) : sw k ∈ I := by
      rcases eq_or_ne k z0 with rfl | hk0; · simpa [sw] using hsame.mp hk
      rcases eq_or_ne k zn with rfl | hkn; · simpa [sw] using hsame.mpr hk
      rwa [hsw hk0 hkn]
    rwa [show I.image sw = I from by
      ext i; exact ⟨fun h ↦ let ⟨k, hk, hki⟩ := Finset.mem_image.mp h; hki ▸ hmem k hk,
        fun hi ↦ Finset.mem_image.mpr ⟨sw i, hmem i hi, by simp [sw]⟩⟩]
  · by_cases h0 : z0 ∈ I
    · exact hcase I hI h0 fun h ↦ hsame (iff_of_true h0 h)
    · have hzn : zn ∈ I := by_contra fun h ↦ hsame (iff_of_false h0 h)
      have hr0 : Fin.revPerm z0 = zn := revPerm_zero (by omega)
      have hrn : Fin.revPerm zn = z0 := revPerm_last (by omega)
      have hcomm : I.image sw = ((I.image Fin.revPerm).image sw).image Fin.revPerm := by
        simp only [Finset.image_image]; refine Finset.image_congr fun k _ ↦ ?_
        rcases eq_or_ne k z0 with rfl | hk0; · simp [sw, hr0]
        rcases eq_or_ne k zn with rfl | hkn; · simp [sw, hrn]
        have hkr0 : k.rev ≠ z0 := fun h ↦ hkn (Fin.revPerm.injective (h.trans hrn.symm))
        have hkrn : k.rev ≠ zn := fun h ↦ hk0 (Fin.revPerm.injective (h.trans hr0.symm))
        simp only [Function.comp_apply, Fin.revPerm_apply, hsw hk0 hkn, hsw hkr0 hkrn, Fin.rev_rev]
      rw [hcomm]; exact revPerm_mem_cyclicPolytopeAut d n _ (hcase _
        (revPerm_mem_cyclicPolytopeAut d n I hI) (Finset.mem_image.mpr ⟨zn, hzn, hrn⟩) fun h ↦
          h0 <| by obtain ⟨k, hk, hkr⟩ := Finset.mem_image.mp h
                   exact (Fin.revPerm.injective (hkr.trans hr0.symm)) ▸ hk)

/-- **Counterexample (`ex:counter convex`, L354–378)**: for `d = 3, n = 6`, `Equiv.swap 0 5`
lies in `cyclicPolytopeAut 3 6` yet reverses a `4`-minor sign, so `∉ posMatStab 3 6`. -/
theorem example_counter_convex {x : Fin 6 → EuclideanSpace ℝ (Fin 3)} (hx : IsPositiveMatrix x) :
    Equiv.swap (0 : Fin 6) 5 ∈ cyclicPolytopeAut 3 6 ∧
      (Affine.Simplex.borderedVertexMatrix ![x 5, x 1, x 2, x 3]).det < 0 ∧
      0 < (Affine.Simplex.borderedVertexMatrix ![x 1, x 2, x 3, x 4]).det ∧
      Equiv.swap (0 : Fin 6) 5 ∉ posMatStab 3 6 := by
  let f1 : Fin 4 ↪o Fin 6 := OrderEmbedding.ofStrictMono ![1, 2, 3, 5] (by decide)
  let c : Equiv.Perm (Fin 4) := Equiv.swap 2 3 * Equiv.swap 1 2 * Equiv.swap 0 1
  have hcomp : (![x 5, x 1, x 2, x 3] : Fin 4 → EuclideanSpace ℝ (Fin 3)) = (x ∘ f1) ∘ c := by
    ext i; fin_cases i <;> rfl
  have hmat : Affine.Simplex.borderedVertexMatrix ![x 5, x 1, x 2, x 3] =
      (Affine.Simplex.borderedVertexMatrix (x ∘ f1)).submatrix id c := by
    ext r j; refine Fin.cases (by simp) (fun i ↦ by simp [hcomp]) r
  have hneg : (Affine.Simplex.borderedVertexMatrix ![x 5, x 1, x 2, x 3]).det < 0 := by
    rw [hmat, Matrix.det_permute', show Equiv.Perm.sign c = -1 from by decide]
    simp only [Units.val_neg, Units.val_one, Int.reduceNeg, Int.cast_neg, Int.cast_one,
      Nat.reduceAdd, neg_mul, one_mul, Left.neg_neg_iff]; exact hx f1
  let f2 : Fin 4 ↪o Fin 6 := OrderEmbedding.ofStrictMono ![1, 2, 3, 4] (by decide)
  refine ⟨swap_zero_last_mem_cyclicPolytopeAut (by decide) (by decide), hneg,
    (show (![x 1, x 2, x 3, x 4] : Fin 4 → EuclideanSpace ℝ (Fin 3)) = x ∘ f2 from by
      ext i; fin_cases i <;> rfl) ▸ hx f2, fun hstab ↦ ?_⟩
  let f0 : Fin 4 ↪o Fin 6 := OrderEmbedding.ofStrictMono ![0, 1, 2, 3] (by decide)
  have hbad := hstab x hx f0
  rw [show (permPts (Equiv.swap (0 : Fin 6) 5) x ∘ f0 : Fin 4 → EuclideanSpace ℝ (Fin 3)) =
      ![x 5, x 1, x 2, x 3] from funext fun i ↦ by
        fin_cases i <;> simp [permPts_apply, f0, Equiv.swap_apply_def]] at hbad; linarith

end CombAut

end Papers.arxiv_2412_11283
