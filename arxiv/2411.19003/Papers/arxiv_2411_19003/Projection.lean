module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Mackenzie, Abdallah Saffidine,
   "Refuting the Direct Sum Conjecture for Total Functions in Deterministic Communication
   Complexity", arXiv:2411.19003, https://arxiv.org/abs/2411.19003. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2411_19003.Basic
import CslibFrontier.Probability.Shearer
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extractions, Projections, Balancing, and Product Lemmas

This module formalizes Section 3.3 of `arXiv:2411.19003`:

- Matrix extraction `BoolGame.extract` (`ε(A, R, C)`, Definition 3.8).
- Equipartitioned row selections `IsEquipartition` (Definition `def:Equipartition`).
- `Q`-projections `qProjRows` and `qProjCols` (Definition 3.11) and the Projection Lemma
  (`extract_qProj_subgame`, Lemma `lem:projection`).
- Balancing Lemma (`balancing_lemma`, Lemma `lem:TupleSwap`).
- Product Theorem of Chung–Frankl–Graham–Shearer (`chung_product_theorem`, Theorem `thm:product`,
  derived directly from `Cslib.Finset.card_pow_le_prod_card_image_restrict`) and its grid corollary
  (`grid_product_corollary`, Corollary `cor:product`).
- Product of Projections Lemma (`product_of_projections`, Lemma `lem:NewTupleSet`) and
  Maximum Projection Lemma (`max_projection`, Lemma `lem:NewTupleMax`).
-/

public section

namespace Papers.arxiv_2411_19003

open Finset

/-! ### Matrix Extraction (Definition 3.8) -/

namespace BoolGame

/-- Submatrix extraction `ε(A, R, C)` selecting sorted rows `R` and sorted columns `C` from `A`
(Definition 3.8). -/
@[expose] def extract (A : BoolGame) (R : Finset (Fin A.rows)) (C : Finset (Fin A.cols)) :
    BoolGame where
  rows := R.card
  cols := C.card
  val := fun i j ↦ A.val (R.orderEmbOfFin rfl i) (C.orderEmbOfFin rfl j)

@[simp] theorem extract_rows (A : BoolGame) (R : Finset (Fin A.rows)) (C : Finset (Fin A.cols)) :
    (A.extract R C).rows = R.card := rfl

@[simp] theorem extract_cols (A : BoolGame) (R : Finset (Fin A.rows)) (C : Finset (Fin A.cols)) :
    (A.extract R C).cols = C.card := rfl

@[simp] theorem extract_val (A : BoolGame) (R : Finset (Fin A.rows)) (C : Finset (Fin A.cols))
    (i : Fin R.card) (j : Fin C.card) :
    (A.extract R C).val i j = A.val (R.orderEmbOfFin rfl i) (C.orderEmbOfFin rfl j) := rfl

/-- Transposing an extracted submatrix swaps the row and column selections. -/
theorem extract_transpose (A : BoolGame) (R : Finset (Fin A.rows)) (C : Finset (Fin A.cols)) :
    (A.extract R C).transpose = A.transpose.extract C R := rfl

/-- Any extracted submatrix `ε(A, R, C)` is a subgame of `A`. -/
theorem extract_subgame (A : BoolGame) (R : Finset (Fin A.rows)) (C : Finset (Fin A.cols)) :
    (A.extract R C).Subgame A :=
  ⟨(R.orderEmbOfFin rfl).toEmbedding, (C.orderEmbOfFin rfl).toEmbedding, fun _ _ ↦ rfl⟩

/-- Extracting smaller subsets of rows and columns yields a subgame. -/
theorem extract_subgame_of_subset (A : BoolGame)
    {R' R : Finset (Fin A.rows)} {C' C : Finset (Fin A.cols)}
    (hR : R' ⊆ R) (hC : C' ⊆ C) :
    (A.extract R' C').Subgame (A.extract R C) := by
  have hmemR : ∀ i : Fin R'.card, R'.orderEmbOfFin rfl i ∈ R :=
    fun i ↦ hR (Finset.orderEmbOfFin_mem R' rfl i)
  have hmemC : ∀ j : Fin C'.card, C'.orderEmbOfFin rfl j ∈ C :=
    fun j ↦ hC (Finset.orderEmbOfFin_mem C' rfl j)
  let σ : Fin R'.card ↪ Fin R.card :=
    ⟨fun i ↦ (R.orderIsoOfFin rfl).symm ⟨R'.orderEmbOfFin rfl i, hmemR i⟩, fun i₁ i₂ h ↦ by
      have h1 := congrArg (fun x ↦ (R.orderIsoOfFin rfl x).1) h
      simp only [OrderIso.apply_symm_apply] at h1
      exact (R'.orderEmbOfFin rfl).injective h1⟩
  let τ : Fin C'.card ↪ Fin C.card :=
    ⟨fun j ↦ (C.orderIsoOfFin rfl).symm ⟨C'.orderEmbOfFin rfl j, hmemC j⟩, fun j₁ j₂ h ↦ by
      have h1 := congrArg (fun x ↦ (C.orderIsoOfFin rfl x).1) h
      simp only [OrderIso.apply_symm_apply] at h1
      exact (C'.orderEmbOfFin rfl).injective h1⟩
  refine ⟨σ, τ, fun i j ↦ ?_⟩
  change A.val (R'.orderEmbOfFin rfl i) (C'.orderEmbOfFin rfl j) =
    A.val (R.orderEmbOfFin rfl (σ i)) (C.orderEmbOfFin rfl (τ j))
  have hσ : R.orderEmbOfFin rfl (σ i) = R'.orderEmbOfFin rfl i := by
    change ((R.orderIsoOfFin rfl) ((R.orderIsoOfFin rfl).symm ⟨_, hmemR i⟩)).1 = _
    rw [OrderIso.apply_symm_apply]
  have hτ : C.orderEmbOfFin rfl (τ j) = C'.orderEmbOfFin rfl j := by
    change ((C.orderIsoOfFin rfl) ((C.orderIsoOfFin rfl).symm ⟨_, hmemC j⟩)).1 = _
    rw [OrderIso.apply_symm_apply]
  rw [hσ, hτ]

/-- Extracting all rows and all columns recovers the original game up to index equivalence. -/
theorem extract_univ_subgame (A : BoolGame) :
    A.Subgame (A.extract Finset.univ Finset.univ) := by
  let σ : Fin A.rows ↪ Fin (Finset.univ : Finset (Fin A.rows)).card :=
    ⟨fun i ↦ (Finset.univ.orderIsoOfFin rfl).symm ⟨i, mem_univ i⟩, fun i₁ i₂ h ↦ by
      have h1 := congrArg (fun x ↦ (Finset.univ.orderIsoOfFin rfl x).1) h
      simp only [OrderIso.apply_symm_apply] at h1
      exact h1⟩
  let τ : Fin A.cols ↪ Fin (Finset.univ : Finset (Fin A.cols)).card :=
    ⟨fun j ↦ (Finset.univ.orderIsoOfFin rfl).symm ⟨j, mem_univ j⟩, fun j₁ j₂ h ↦ by
      have h1 := congrArg (fun x ↦ (Finset.univ.orderIsoOfFin rfl x).1) h
      simp only [OrderIso.apply_symm_apply] at h1
      exact h1⟩
  refine ⟨σ, τ, fun i j ↦ ?_⟩
  change A.val i j =
    A.val (Finset.univ.orderEmbOfFin rfl (σ i)) (Finset.univ.orderEmbOfFin rfl (τ j))
  have hσ : Finset.univ.orderEmbOfFin rfl (σ i) = i := by
    change ((Finset.univ.orderIsoOfFin rfl)
      ((Finset.univ.orderIsoOfFin rfl).symm ⟨i, mem_univ i⟩)).1 = i
    rw [OrderIso.apply_symm_apply]
  have hτ : Finset.univ.orderEmbOfFin rfl (τ j) = j := by
    change ((Finset.univ.orderIsoOfFin rfl)
      ((Finset.univ.orderIsoOfFin rfl).symm ⟨j, mem_univ j⟩)).1 = j
    rw [OrderIso.apply_symm_apply]
  rw [hσ, hτ]

end BoolGame

/-! ### Row Blocks and Equipartition (Definition `def:Equipartition`) -/

/-- The `γ`-th block `[m * γ, m * (γ + 1))` of row indices in `Fin (m * p)`. -/
@[expose] def rowBlock (m p : ℕ) (γ : Fin p) : Finset (Fin (m * p)) :=
  Finset.univ.filter fun i ↦ m * γ.val ≤ i.val ∧ i.val < m * (γ.val + 1)

/-- Membership in `rowBlock m p γ` is equivalent to having block coordinate `γ`. -/
theorem mem_rowBlock_iff {m p : ℕ} {γ : Fin p} {i : Fin (m * p)} :
    i ∈ rowBlock m p γ ↔ (rowBlockEquiv m p i).1 = γ := by
  have hm : 0 < m := Nat.pos_of_ne_zero fun h ↦ by
    have := i.isLt; simp [h] at this
  simp only [rowBlock, mem_filter, mem_univ, true_and, Fin.ext_iff, rowBlockEquiv_apply_fst_val]
  constructor
  · intro ⟨hlo, hhi⟩
    have h1 : γ.val ≤ i.val / m := (Nat.le_div_iff_mul_le hm).mpr (mul_comm m γ.val ▸ hlo)
    have h2 : i.val / m < γ.val + 1 :=
      (Nat.div_lt_iff_lt_mul hm).mpr (mul_comm m (γ.val + 1) ▸ hhi)
    omega
  · intro h
    have hdiv := Nat.div_add_mod i.val m
    have hmod := Nat.mod_lt i.val hm
    rw [h] at hdiv
    constructor
    · omega
    · rw [mul_add, mul_one]; omega

/-- Image characterization of `rowBlock m p γ`. -/
theorem rowBlock_eq_image (m p : ℕ) (γ : Fin p) :
    rowBlock m p γ = Finset.univ.image (fun r : Fin m ↦ (rowBlockEquiv m p).symm (γ, r)) := by
  ext i
  rw [mem_rowBlock_iff, mem_image]
  constructor
  · intro h
    refine ⟨(rowBlockEquiv m p i).2, mem_univ _, ?_⟩
    rw [← h]
    exact (rowBlockEquiv m p).symm_apply_apply i
  · rintro ⟨r, -, rfl⟩
    simp

/-- Each row block has cardinality `m`. -/
@[simp] theorem card_rowBlock (m p : ℕ) (γ : Fin p) : #(rowBlock m p γ) = m := by
  rw [rowBlock_eq_image, card_image_of_injective _ (fun r₁ r₂ h ↦ by
    have h1 := (rowBlockEquiv m p).symm.injective h
    exact congrArg Prod.snd h1), card_univ, Fintype.card_fin]

/-- Distinct row blocks are disjoint. -/
theorem rowBlock_disjoint {m p : ℕ} {γ₁ γ₂ : Fin p} (h : γ₁ ≠ γ₂) :
    Disjoint (rowBlock m p γ₁) (rowBlock m p γ₂) := by
  rw [Finset.disjoint_left]
  intro i h₁ h₂
  rw [mem_rowBlock_iff] at h₁ h₂
  exact h (h₁.symm.trans h₂)

/-- The cardinality of any row subset `R` is the sum of its intersections with all blocks. -/
theorem card_eq_sum_rowBlock (m p : ℕ) (R : Finset (Fin (m * p))) :
    #R = ∑ γ : Fin p, #(R ∩ rowBlock m p γ) := by
  have hunion : R = Finset.univ.biUnion fun γ : Fin p ↦ R ∩ rowBlock m p γ := by
    ext i
    simp only [mem_biUnion, mem_univ, true_and, mem_inter, mem_rowBlock_iff]
    exact ⟨fun hi ↦ ⟨(rowBlockEquiv m p i).1, hi, rfl⟩, fun ⟨_, hi, _⟩ ↦ hi⟩
  conv_lhs => rw [hunion]
  rw [card_biUnion]
  intro γ₁ _ γ₂ _ hne
  exact (rowBlock_disjoint hne).mono inter_subset_right inter_subset_right

/-- A row selection `R ⊆ [mp)` is `m, T, p`-equipartitioned (Definition `def:Equipartition`)
if every block `[mγ, m(γ+1))` intersects `R` in exactly `⌈T⌉₊` elements. -/
@[expose] def IsEquipartition (m : ℕ) (T : ℝ) (p : ℕ) (R : Finset (Fin (m * p))) : Prop :=
  ∀ γ : Fin p, #(R ∩ rowBlock m p γ) = ⌈T⌉₊

/-- An `m, T, p`-equipartitioned row selection has cardinality `p * ⌈T⌉₊`. -/
theorem IsEquipartition.card {m p : ℕ} {T : ℝ} {R : Finset (Fin (m * p))}
    (h : IsEquipartition m T p R) :
    #R = p * ⌈T⌉₊ := by
  rw [card_eq_sum_rowBlock]
  have h' : ∀ γ : Fin p, #(R ∩ rowBlock m p γ) = ⌈T⌉₊ := h
  simp only [h', Finset.sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

/-- If every block of `R` contains at least `⌈T⌉₊` rows, then `R` contains an
`m, T, p`-equipartitioned subset. -/
theorem exists_subset_isEquipartition {m p : ℕ} {T : ℝ} {R : Finset (Fin (m * p))}
    (h : ∀ γ : Fin p, ⌈T⌉₊ ≤ #(R ∩ rowBlock m p γ)) :
    ∃ S ⊆ R, IsEquipartition m T p S := by
  have hex : ∀ γ : Fin p, ∃ s ⊆ R ∩ rowBlock m p γ, #s = ⌈T⌉₊ :=
    fun γ ↦ Finset.exists_subset_card_eq (h γ)
  choose f hf_sub hf_card using hex
  refine ⟨Finset.univ.biUnion f, ?_, ?_⟩
  · intro i hi
    rcases mem_biUnion.mp hi with ⟨γ, -, hγ⟩
    exact (mem_inter.mp (hf_sub γ hγ)).1
  · intro γ
    have hinter : (Finset.univ.biUnion f) ∩ rowBlock m p γ = f γ := by
      ext i
      simp only [mem_inter, mem_biUnion, mem_univ, true_and]
      constructor
      · rintro ⟨⟨γ', hγ'⟩, hiγ⟩
        have hiγ' := (mem_inter.mp (hf_sub γ' hγ')).2
        rw [mem_rowBlock_iff] at hiγ hiγ'
        have hEq : γ' = γ := hiγ'.symm.trans hiγ
        exact hEq ▸ hγ'
      · intro hi
        exact ⟨⟨γ, hi⟩, (mem_inter.mp (hf_sub γ hi)).2⟩
    rw [hinter]
    exact hf_card γ

/-! ### Q-Projections and the Projection Lemma (Definition 3.11, Lemma `lem:projection`) -/

/-- Map projecting a base-`n` column index in `Fin (n ^ p)` onto the coordinates in `Q`. -/
@[expose] def qProjColMap (n p : ℕ) (Q : Finset (Fin p)) (c : Fin (n ^ p)) : Fin (n ^ Q.card) :=
  (baseNEquiv n Q.card).symm fun γ ↦ baseNEquiv n p c (Q.orderEmbOfFin rfl γ)

/-- Row component `S` of the `Q`-projection of `(R, C)` (Definition 3.11). -/
@[expose] def qProjRows (m p : ℕ) (Q : Finset (Fin p)) (R : Finset (Fin (m * p))) :
    Finset (Fin (m * Q.card)) :=
  Finset.univ.filter fun x ↦
    (rowBlockEquiv m p).symm
      (Q.orderEmbOfFin rfl (rowBlockEquiv m Q.card x).1, (rowBlockEquiv m Q.card x).2) ∈ R

/-- Column component `D` of the `Q`-projection of `(R, C)` (Definition 3.11). -/
@[expose] def qProjCols (n p : ℕ) (Q : Finset (Fin p)) (C : Finset (Fin (n ^ p))) :
    Finset (Fin (n ^ Q.card)) :=
  if h : Q = ∅ then {⟨0, by simp [h]⟩} else C.image (qProjColMap n p Q)

/-- Coordinate characterization of `qProjColMap` under `baseNEquiv`. -/
theorem baseNEquiv_qProjColMap (n p : ℕ) (Q : Finset (Fin p)) (c : Fin (n ^ p))
    (j : Fin Q.card) :
    baseNEquiv n Q.card (qProjColMap n p Q c) j =
      baseNEquiv n p c (Q.orderEmbOfFin rfl j) := by
  dsimp only [qProjColMap]
  rw [Equiv.apply_symm_apply]

/-- Membership characterization of `qProjRows`. -/
theorem mem_qProjRows_iff {m p : ℕ} {Q : Finset (Fin p)} {R : Finset (Fin (m * p))}
    {x : Fin (m * Q.card)} :
    x ∈ qProjRows m p Q R ↔
      (rowBlockEquiv m p).symm
        (Q.orderEmbOfFin rfl (rowBlockEquiv m Q.card x).1, (rowBlockEquiv m Q.card x).2) ∈ R := by
  simp only [qProjRows, mem_filter, mem_univ, true_and]

/-- For nonempty `Q`, `qProjCols` is the image of `C` under `qProjColMap`. -/
theorem qProjCols_of_nonempty (n p : ℕ) {Q : Finset (Fin p)} (hQ : Q.Nonempty)
    (C : Finset (Fin (n ^ p))) :
    qProjCols n p Q C = C.image (qProjColMap n p Q) := by
  simp only [qProjCols, hQ.ne_empty, ↓reduceDIte]

/-- Each block `γ` of `qProjRows m p Q R` has the same cardinality as block `q_γ` of `R`. -/
theorem card_qProjRows_inter_rowBlock (m p : ℕ) (Q : Finset (Fin p))
    (R : Finset (Fin (m * p))) (γ : Fin Q.card) :
    #(qProjRows m p Q R ∩ rowBlock m Q.card γ) =
      #(R ∩ rowBlock m p (Q.orderEmbOfFin rfl γ)) := by
  let f : Fin (m * Q.card) → Fin (m * p) := fun x ↦
    (rowBlockEquiv m p).symm
      (Q.orderEmbOfFin rfl (rowBlockEquiv m Q.card x).1, (rowBlockEquiv m Q.card x).2)
  refine Finset.card_bij (fun x _ ↦ f x) ?_ ?_ ?_
  · intro x hx
    rcases mem_inter.mp hx with ⟨hxS, hxB⟩
    rw [mem_rowBlock_iff] at hxB
    simp only [qProjRows, mem_filter, mem_univ, true_and] at hxS
    refine mem_inter.mpr ⟨hxS, mem_rowBlock_iff.mpr ?_⟩
    simp [f, hxB]
  · intro x₁ _ x₂ _ h
    have h1 := (rowBlockEquiv m p).symm.injective h
    have hfst := (Q.orderEmbOfFin rfl).injective (congrArg Prod.fst h1)
    have hsnd := congrArg Prod.snd h1
    apply (rowBlockEquiv m Q.card).injective
    exact Prod.ext hfst hsnd
  · intro y hy
    rcases mem_inter.mp hy with ⟨hyR, hyB⟩
    rw [mem_rowBlock_iff] at hyB
    refine ⟨(rowBlockEquiv m Q.card).symm (γ, (rowBlockEquiv m p y).2), ?_, ?_⟩
    · refine mem_inter.mpr ⟨?_, mem_rowBlock_iff.mpr (by simp)⟩
      simp only [qProjRows, mem_filter, mem_univ, true_and, Equiv.apply_symm_apply]
      rw [← hyB]
      simpa using hyR
    · simp only [f, Equiv.apply_symm_apply]
      rw [← hyB]
      exact (rowBlockEquiv m p).symm_apply_apply y

/-- Equipartition is preserved by `qProjRows`. -/
theorem IsEquipartition.qProjRows {m p : ℕ} {T : ℝ} {R : Finset (Fin (m * p))}
    (hR : IsEquipartition m T p R) (Q : Finset (Fin p)) :
    IsEquipartition m T Q.card (qProjRows m p Q R) := fun γ ↦ by
  rw [card_qProjRows_inter_rowBlock]
  exact hR (Q.orderEmbOfFin rfl γ)

/-- Monotonicity of `qProjRows` in `R`. -/
theorem qProjRows_subset_qProjRows {m p : ℕ} (Q : Finset (Fin p))
    {R₁ R₂ : Finset (Fin (m * p))} (h : R₁ ⊆ R₂) :
    qProjRows m p Q R₁ ⊆ qProjRows m p Q R₂ := by
  intro x hx
  simp only [qProjRows, mem_filter, mem_univ, true_and] at hx ⊢
  exact h hx

/-- When `Q` is nonempty, `#(qProjCols n p Q C)` equals the cardinality of the coordinate
restriction `(C.image (baseNEquiv n p)).image Q.restrict`. -/
theorem card_qProjCols_eq_card_restrict {n p : ℕ} {Q : Finset (Fin p)} (hQ : Q.Nonempty)
    (C : Finset (Fin (n ^ p))) :
    #(qProjCols n p Q C) = #((C.image (baseNEquiv n p)).image Q.restrict) := by
  have hne : Q ≠ ∅ := hQ.ne_empty
  simp only [qProjCols, hne, ↓reduceDIte]
  let e : (∀ _ : Q, Fin n) ≃ Fin (n ^ Q.card) :=
    (Equiv.piCongrLeft' (fun _ ↦ Fin n) (Q.orderIsoOfFin rfl).toEquiv.symm).trans
      (baseNEquiv n Q.card).symm
  have hcomp : C.image (qProjColMap n p Q) =
      ((C.image (baseNEquiv n p)).image Q.restrict).image e := by
    rw [Finset.image_image, Finset.image_image]
    refine Finset.image_congr fun c _ ↦ ?_
    simp only [Function.comp_apply, qProjColMap, e, Equiv.trans_apply]
    congr 1
  rw [hcomp, Finset.card_image_of_injective _ e.injective]

/-- Fiber counting bound for `qProjCols`: `#C ≤ #(qProjCols n p Q C) * n ^ (p - Q.card)`. -/
theorem card_le_card_qProjCols_mul (n p : ℕ) (Q : Finset (Fin p)) (C : Finset (Fin (n ^ p))) :
    #C ≤ #(qProjCols n p Q C) * n ^ (p - Q.card) := by
  by_cases hQ : Q = ∅
  · subst hQ
    have hcard : #(qProjCols n p ∅ C) = 1 := by
      simp only [qProjCols, ↓reduceDIte, Finset.card_singleton]
    rw [hcard, card_empty, Nat.sub_zero, one_mul]
    exact (card_le_univ C).trans_eq (by simp)
  · simp only [qProjCols, hQ, ↓reduceDIte]
    have hcard : #C = ∑ d ∈ C.image (qProjColMap n p Q),
        #(C.filter fun c ↦ qProjColMap n p Q c = d) := by
      rw [Finset.card_eq_sum_card_fiberwise (f := qProjColMap n p Q)
        (fun c hc ↦ mem_image_of_mem _ hc)]
    rw [hcard]
    calc ∑ d ∈ C.image (qProjColMap n p Q), #(C.filter fun c ↦ qProjColMap n p Q c = d)
        ≤ ∑ _d ∈ C.image (qProjColMap n p Q), n ^ (p - Q.card) := by
          refine Finset.sum_le_sum fun d _ ↦ ?_
          let Qc : Finset (Fin p) := Qᶜ
          let g : Fin (n ^ p) → (Qc → Fin n) := fun c i ↦ baseNEquiv n p c i.1
          have hinj : Set.InjOn g (C.filter fun c ↦ qProjColMap n p Q c = d) := by
            intro c₁ hc₁ c₂ hc₂ hg
            have h1 := (mem_filter.mp hc₁).2
            have h2 := (mem_filter.mp hc₂).2
            apply (baseNEquiv n p).injective
            funext γ
            by_cases hγ : γ ∈ Q
            · let j := (Q.orderIsoOfFin rfl).symm ⟨γ, hγ⟩
              have hj : Q.orderEmbOfFin rfl j = γ := by
                change ((Q.orderIsoOfFin rfl) j).1 = γ
                simp [j]
              have hq := congrArg (fun x ↦ baseNEquiv n Q.card x j) (h1.trans h2.symm)
              simp only [qProjColMap, Equiv.apply_symm_apply, hj] at hq
              exact hq
            · have hγc : γ ∈ Qc := mem_compl.mpr hγ
              exact congrFun hg ⟨γ, hγc⟩
          calc #(C.filter fun c ↦ qProjColMap n p Q c = d)
              = #((C.filter fun c ↦ qProjColMap n p Q c = d).image g) :=
                (card_image_of_injOn hinj).symm
            _ ≤ Fintype.card (Qc → Fin n) := card_le_univ _
            _ = n ^ #Qc := by simp
            _ = n ^ (p - Q.card) := by
              have hQc : #Qc = p - Q.card := by
                simp [Qc, Finset.card_compl]
              rw [hQc]
      _ = #(C.image (qProjColMap n p Q)) * n ^ (p - Q.card) := by
          rw [Finset.sum_const, smul_eq_mul]

/-- Projection Lemma (Lemma `lem:projection`, `main.tex:1892-1996`):
for any game `A`, positive `p`, row/column selections `R, C`, and nonempty `Q ⊆ Fin p`,
the `Q`-projection `(S, D)` satisfies `ε(A⟨|Q|⟩, S, D) ⊑ ε(A⟨p⟩, R, C)`. -/
theorem extract_qProj_subgame (A : BoolGame) {p : ℕ}
    (R : Finset (Fin (A.rows * p))) (C : Finset (Fin (A.cols ^ p)))
    {Q : Finset (Fin p)} (hQ : Q.Nonempty) :
    ((A.interlace Q.card).extract (qProjRows A.rows p Q R) (qProjCols A.cols p Q C)).Subgame
      ((A.interlace p).extract R C) := by
  classical
  let S := qProjRows A.rows p Q R
  let D := qProjCols A.cols p Q C
  have hQne : Q ≠ ∅ := hQ.ne_empty
  have hD_eq : D = C.image (qProjColMap A.cols p Q) := by simp [D, qProjCols, hQne]
  let σ' : Fin (A.rows * Q.card) → Fin (A.rows * p) := fun x ↦
    (rowBlockEquiv A.rows p).symm
      (Q.orderEmbOfFin rfl (rowBlockEquiv A.rows Q.card x).1, (rowBlockEquiv A.rows Q.card x).2)
  have hσ'_mem : ∀ i : Fin S.card, σ' (S.orderEmbOfFin rfl i) ∈ R := fun i ↦ by
    have hmem := Finset.orderEmbOfFin_mem S rfl i
    simpa [S, qProjRows, σ'] using hmem
  have hσ'_inj : Function.Injective σ' := fun x₁ x₂ h ↦ by
    have h1 := (rowBlockEquiv A.rows p).symm.injective h
    have hfst := (Q.orderEmbOfFin rfl).injective (congrArg Prod.fst h1)
    have hsnd := congrArg Prod.snd h1
    exact (rowBlockEquiv A.rows Q.card).injective (Prod.ext hfst hsnd)
  let σ : Fin S.card ↪ Fin R.card :=
    ⟨fun i ↦ (R.orderIsoOfFin rfl).symm ⟨σ' (S.orderEmbOfFin rfl i), hσ'_mem i⟩, fun i₁ i₂ h ↦ by
      have h1 := congrArg (fun x ↦ (R.orderIsoOfFin rfl x).1) h
      simp only [OrderIso.apply_symm_apply] at h1
      exact (S.orderEmbOfFin rfl).injective (hσ'_inj h1)⟩
  have hpre : ∀ j : Fin D.card, ∃ c ∈ C, qProjColMap A.cols p Q c = D.orderEmbOfFin rfl j := by
    intro j
    have hmem : D.orderEmbOfFin rfl j ∈ C.image (qProjColMap A.cols p Q) :=
      hD_eq ▸ Finset.orderEmbOfFin_mem D rfl j
    exact Finset.mem_image.mp hmem
  choose τ' hτ'_mem hτ'_eq using hpre
  let τ : Fin D.card ↪ Fin C.card :=
    ⟨fun j ↦ (C.orderIsoOfFin rfl).symm ⟨τ' j, hτ'_mem j⟩, fun j₁ j₂ h ↦ by
      have h1 := congrArg (fun x ↦ (C.orderIsoOfFin rfl x).1) h
      simp only [OrderIso.apply_symm_apply] at h1
      have h2 : D.orderEmbOfFin rfl j₁ = D.orderEmbOfFin rfl j₂ := by
        rw [← hτ'_eq j₁, ← hτ'_eq j₂, h1]
      exact (D.orderEmbOfFin rfl).injective h2⟩
  refine ⟨σ, τ, fun i j ↦ ?_⟩
  change (A.interlace Q.card).val (S.orderEmbOfFin rfl i) (D.orderEmbOfFin rfl j) =
    (A.interlace p).val (R.orderEmbOfFin rfl (σ i)) (C.orderEmbOfFin rfl (τ j))
  have hσ_eval : R.orderEmbOfFin rfl (σ i) = σ' (S.orderEmbOfFin rfl i) := by
    change ((R.orderIsoOfFin rfl)
      ((R.orderIsoOfFin rfl).symm ⟨σ' (S.orderEmbOfFin rfl i), hσ'_mem i⟩)).1 = _
    rw [OrderIso.apply_symm_apply]
  have hτ_eval : C.orderEmbOfFin rfl (τ j) = τ' j := by
    change ((C.orderIsoOfFin rfl) ((C.orderIsoOfFin rfl).symm ⟨τ' j, hτ'_mem j⟩)).1 = _
    rw [OrderIso.apply_symm_apply]
  rw [hσ_eval, hτ_eval, BoolGame.interlace_eq_funcInterlace, BoolGame.interlace_eq_funcInterlace]
  simp only [funcInterlace_apply, σ', Equiv.apply_symm_apply]
  have hdig : baseNEquiv A.cols Q.card (D.orderEmbOfFin rfl j)
      (rowBlockEquiv A.rows Q.card (S.orderEmbOfFin rfl i)).1 =
      baseNEquiv A.cols p (τ' j)
      (Q.orderEmbOfFin rfl (rowBlockEquiv A.rows Q.card (S.orderEmbOfFin rfl i)).1) := by
    rw [← hτ'_eq j]
    dsimp only [qProjColMap]
    rw [Equiv.apply_symm_apply]
  rw [hdig]

/-- Order-embedding compatibility with `finCongr` reindexing of a `Finset (Fin m)`. -/
theorem orderEmbOfFin_map_finCongr {m n : ℕ} (h : m = n) (S : Finset (Fin m))
    (i : Fin (S.map (finCongr h).toEmbedding).card) :
    (S.map (finCongr h).toEmbedding).orderEmbOfFin rfl i =
      finCongr h (S.orderEmbOfFin rfl (finCongr (Finset.card_map _) i)) := by
  subst h
  simp

/-- Reindexing an extracted interlaced game along `k₁ = k₂` produces a subgame. -/
theorem extract_interlace_congr (A : BoolGame) {k₁ k₂ : ℕ} (hk : k₁ = k₂)
    (S : Finset (Fin (A.rows * k₁))) (D : Finset (Fin (A.cols ^ k₁))) :
    ((A.interlace k₂).extract
      (S.map (finCongr (by rw [hk] : A.rows * k₁ = A.rows * k₂)).toEmbedding)
      (D.map (finCongr (by rw [hk] : A.cols ^ k₁ = A.cols ^ k₂)).toEmbedding)).Subgame
      ((A.interlace k₁).extract S D) := by
  subst hk
  refine ⟨(finCongr (card_map _)).toEmbedding, (finCongr (card_map _)).toEmbedding, fun i j ↦ ?_⟩
  change (A.interlace k₁).val
    ((S.map (finCongr rfl).toEmbedding).orderEmbOfFin rfl i)
    ((D.map (finCongr rfl).toEmbedding).orderEmbOfFin rfl j) =
    (A.interlace k₁).val
    (S.orderEmbOfFin rfl (finCongr (card_map _) i))
    (D.orderEmbOfFin rfl (finCongr (card_map _) j))
  rw [orderEmbOfFin_map_finCongr rfl S i, orderEmbOfFin_map_finCongr rfl D j]
  rfl

/-! ### Balancing Lemma (Lemma `lem:TupleSwap`, `main.tex:2013-2080`) -/

/-- Balancing Lemma (Lemma `lem:TupleSwap`, `main.tex:2013-2080`):
an unbalanced row selection `R ⊆ [mp)` with `|R| ≥ p T` (`0 ≤ T < m`) contains an
`m, T, l`-equipartitioned subgame with `l = ⌈p (1 - (1 - |R|/(pm))/(1 - T/m))⌉`
and column count `|D| ≥ |C| / n^{p - l}`. -/
theorem balancing_lemma (A : BoolGame) {p : ℕ} (hp : 1 ≤ p)
    (R : Finset (Fin (A.rows * p))) (C : Finset (Fin (A.cols ^ p)))
    {T : ℝ} (hT0 : 0 ≤ T) (hTm : T < (A.rows : ℝ)) :
    let l : ℕ :=
      ⌈(p : ℝ) * (1 - (1 - (#R : ℝ) / ((p : ℝ) * (A.rows : ℝ))) /
        (1 - T / (A.rows : ℝ)))⌉₊
    ∃ (S : Finset (Fin (A.rows * l))) (D : Finset (Fin (A.cols ^ l))),
      (1 ≤ l → IsEquipartition A.rows T l S) ∧
      (#C : ℝ) / ((A.cols : ℝ) ^ (p - l)) ≤ (#D : ℝ) ∧
      ((A.interlace l).extract S D).Subgame ((A.interlace p).extract R C) := by
  classical
  intro l
  have hm_pos : (0 : ℝ) < (A.rows : ℝ) := lt_of_le_of_lt hT0 hTm
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hmT_pos : (0 : ℝ) < (A.rows : ℝ) - T := sub_pos.mpr hTm
  have hexpr_eq :
      (p : ℝ) * (1 - (1 - (#R : ℝ) / ((p : ℝ) * (A.rows : ℝ))) / (1 - T / (A.rows : ℝ))) =
        ((#R : ℝ) - (p : ℝ) * T) / ((A.rows : ℝ) - T) := by
    have h1 : 1 - T / (A.rows : ℝ) = ((A.rows : ℝ) - T) / (A.rows : ℝ) := by field_simp
    have h2 : 1 - (#R : ℝ) / ((p : ℝ) * (A.rows : ℝ)) =
        ((p : ℝ) * (A.rows : ℝ) - (#R : ℝ)) / ((p : ℝ) * (A.rows : ℝ)) := by field_simp
    rw [h1, h2]
    field_simp [hm_pos.ne', hp_pos.ne', hmT_pos.ne']
    ring
  let Q' : Finset (Fin p) :=
    Finset.univ.filter fun γ ↦ (A.rows : ℝ) - T ≤ ((A.rows - #(R ∩ rowBlock A.rows p γ) : ℕ) : ℝ)
  have hmiss : ((#Q' : ℝ) * ((A.rows : ℝ) - T)) ≤ (A.rows : ℝ) * (p : ℝ) - (#R : ℝ) := by
    have hsum_miss : A.rows * p - #R = ∑ γ : Fin p, (A.rows - #(R ∩ rowBlock A.rows p γ)) := by
      have hRle : ∀ γ : Fin p, #(R ∩ rowBlock A.rows p γ) ≤ A.rows := fun γ ↦
        (card_le_card inter_subset_right).trans_eq (card_rowBlock A.rows p γ)
      have htot : #R + ∑ γ : Fin p, (A.rows - #(R ∩ rowBlock A.rows p γ)) = A.rows * p := by
        rw [card_eq_sum_rowBlock A.rows p R, ← Finset.sum_add_distrib]
        have : ∑ γ : Fin p, (#(R ∩ rowBlock A.rows p γ) + (A.rows - #(R ∩ rowBlock A.rows p γ))) =
            ∑ _γ : Fin p, A.rows :=
          Finset.sum_congr rfl fun γ _ ↦ Nat.add_sub_cancel' (hRle γ)
        rw [this, Finset.sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
      omega
    have hRle_mp : #R ≤ A.rows * p := (card_le_univ R).trans_eq (by simp)
    have hcast : (A.rows : ℝ) * (p : ℝ) - (#R : ℝ) =
        ∑ γ : Fin p, ((A.rows - #(R ∩ rowBlock A.rows p γ) : ℕ) : ℝ) := by
      have : ((A.rows * p - #R : ℕ) : ℝ) =
          ∑ γ : Fin p, ((A.rows - #(R ∩ rowBlock A.rows p γ) : ℕ) : ℝ) := by
        exact_mod_cast hsum_miss
      rw [← this, Nat.cast_sub hRle_mp, Nat.cast_mul]
    rw [hcast]
    calc (#Q' : ℝ) * ((A.rows : ℝ) - T)
        = ∑ _γ ∈ Q', ((A.rows : ℝ) - T) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ γ ∈ Q', ((A.rows - #(R ∩ rowBlock A.rows p γ) : ℕ) : ℝ) :=
          Finset.sum_le_sum fun γ hγ ↦ (mem_filter.mp hγ).2
      _ ≤ ∑ γ : Fin p, ((A.rows - #(R ∩ rowBlock A.rows p γ) : ℕ) : ℝ) :=
          Finset.sum_le_univ_sum_of_nonneg fun γ ↦ Nat.cast_nonneg _
  have hQ'_le : #Q' ≤ p := (card_le_univ Q').trans_eq (by simp)
  have hl_le : l ≤ p - #Q' := by
    apply Nat.ceil_le.mpr
    rw [hexpr_eq, Nat.cast_sub hQ'_le, div_le_iff₀ hmT_pos]
    linarith
  obtain ⟨Q, hQ_sub, hQ_card⟩ :=
    Finset.exists_subset_card_eq (s := Finset.univ \ Q') (n := l) (by
      rw [Finset.card_sdiff_of_subset (subset_univ Q'), card_univ, Fintype.card_fin]
      exact hl_le)
  rcases Nat.eq_zero_or_pos l with hl0 | hl_pos
  · by_cases hC : C = ∅
    · refine ⟨∅, ∅, fun h ↦ (by omega), ?_, ?_⟩
      · simp [hC]
      · refine ⟨⟨fun i ↦ (by have := i.isLt; simp [BoolGame.extract] at this : False).elim,
            fun i _ _ ↦ (by have := i.isLt; simp [BoolGame.extract] at this : False).elim⟩,
          ⟨fun j ↦ (by have := j.isLt; simp [BoolGame.extract] at this : False).elim,
            fun j _ _ ↦ (by have := j.isLt; simp [BoolGame.extract] at this : False).elim⟩,
          fun i _ ↦ (by have := i.isLt; simp [BoolGame.extract] at this : False).elim⟩
    · have hCne : C.Nonempty := Finset.nonempty_iff_ne_empty.mpr hC
      refine ⟨∅, {⟨0, by simp [hl0]⟩}, fun h ↦ (by omega), ?_, ?_⟩
      · rw [card_singleton, Nat.cast_one, hl0, Nat.sub_zero]
        by_cases hn0 : A.cols = 0
        · simp [hn0, zero_pow (by omega : p ≠ 0)]
        · have hnp : (0 : ℝ) < (A.cols : ℝ) ^ p := pow_pos (by positivity) p
          rw [div_le_one hnp]
          exact_mod_cast (card_le_univ C).trans_eq (by simp)
      · have hCpos : 0 < C.card := hCne.card_pos
        refine ⟨⟨fun i ↦ (by have := i.isLt; simp [BoolGame.extract] at this : False).elim,
            fun i _ _ ↦ (by have := i.isLt; simp [BoolGame.extract] at this : False).elim⟩,
          ⟨fun _ ↦ ⟨0, hCpos⟩, fun j₁ j₂ _ ↦ by
            have hj1 : j₁.val < 1 := by simpa [BoolGame.extract] using j₁.isLt
            have hj2 : j₂.val < 1 := by simpa [BoolGame.extract] using j₂.isLt
            ext; omega⟩,
          fun i _ ↦ (by have := i.isLt; simp [BoolGame.extract] at this : False).elim⟩
  · have hQ_ne : Q.Nonempty := Finset.card_pos.mp (hQ_card ▸ hl_pos)
    let S' := qProjRows A.rows p Q R
    let D' := qProjCols A.cols p Q C
    have hS'_ge : ∀ γ : Fin Q.card, ⌈T⌉₊ ≤ #(S' ∩ rowBlock A.rows Q.card γ) := by
      intro γ
      rw [card_qProjRows_inter_rowBlock]
      have hmem : Q.orderEmbOfFin rfl γ ∈ Q := Finset.orderEmbOfFin_mem Q rfl γ
      have hnotQ' : Q.orderEmbOfFin rfl γ ∉ Q' := (mem_sdiff.mp (hQ_sub hmem)).2
      have hlt : ((A.rows - #(R ∩ rowBlock A.rows p (Q.orderEmbOfFin rfl γ)) : ℕ) : ℝ) <
          (A.rows : ℝ) - T := by
        have hnot : ¬ ((A.rows : ℝ) - T ≤
            ((A.rows - #(R ∩ rowBlock A.rows p (Q.orderEmbOfFin rfl γ)) : ℕ) : ℝ)) := by
          simpa [Q', mem_filter] using hnotQ'
        linarith
      have hle_m : #(R ∩ rowBlock A.rows p (Q.orderEmbOfFin rfl γ)) ≤ A.rows :=
        (card_le_card inter_subset_right).trans_eq (card_rowBlock A.rows p _)
      rw [Nat.cast_sub hle_m] at hlt
      exact Nat.ceil_le.mpr (by linarith)
    obtain ⟨S_Q, hSQ_sub, hSQ_eq⟩ := exists_subset_isEquipartition hS'_ge
    let eR : Fin (A.rows * Q.card) ≃ Fin (A.rows * l) := finCongr (by rw [hQ_card])
    let eC : Fin (A.cols ^ Q.card) ≃ Fin (A.cols ^ l) := finCongr (by rw [hQ_card])
    refine ⟨S_Q.map eR.toEmbedding, D'.map eC.toEmbedding, ?_, ?_, ?_⟩
    · intro _ γ
      have hEq : (S_Q.map eR.toEmbedding ∩ rowBlock A.rows l γ).card =
          (S_Q ∩ rowBlock A.rows Q.card (finCongr hQ_card.symm γ)).card := by
        refine Finset.card_bij (fun x _ ↦ eR.symm x) ?_ (fun _ _ _ _ h ↦ eR.symm.injective h) ?_
        · intro x hx
          rcases mem_inter.mp hx with ⟨hxS, hxB⟩
          rcases mem_map.mp hxS with ⟨y, hyS, rfl⟩
          refine mem_inter.mpr ⟨by simpa using hyS, ?_⟩
          simp only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply]
          simp only [rowBlock, mem_filter, mem_univ, true_and] at hxB ⊢
          simpa [eR] using hxB
        · intro y hy
          rcases mem_inter.mp hy with ⟨hyS, hyB⟩
          refine ⟨eR y, mem_inter.mpr ⟨mem_map.mpr ⟨y, hyS, rfl⟩, ?_⟩, by simp⟩
          simp only [rowBlock, mem_filter, mem_univ, true_and] at hyB ⊢
          simpa [eR] using hyB
      rw [hEq]
      exact hSQ_eq _
    · rw [card_map]
      have hcol := card_le_card_qProjCols_mul A.cols p Q C
      rw [show p - Q.card = p - l by rw [hQ_card]] at hcol
      by_cases hpow : ((A.cols : ℝ) ^ (p - l)) = 0
      · rw [hpow, div_zero]; exact Nat.cast_nonneg _
      · have hpos : (0 : ℝ) < (A.cols : ℝ) ^ (p - l) :=
          lt_of_le_of_ne (by positivity) (Ne.symm hpow)
        rw [div_le_iff₀ hpos]
        exact_mod_cast hcol
    · have hsub1 : ((A.interlace Q.card).extract S_Q D').Subgame
          ((A.interlace Q.card).extract S' D') :=
        BoolGame.extract_subgame_of_subset _ hSQ_sub Subset.rfl
      have hsub2 : ((A.interlace Q.card).extract S' D').Subgame
          ((A.interlace p).extract R C) :=
        extract_qProj_subgame A R C hQ_ne
      have hsub0 : ((A.interlace l).extract (S_Q.map eR.toEmbedding)
          (D'.map eC.toEmbedding)).Subgame
          ((A.interlace Q.card).extract S_Q D') :=
        extract_interlace_congr A hQ_card S_Q D'
      exact (hsub0.trans hsub1).trans hsub2

/-! ### Product Theorem and Grid Corollary (Theorem `thm:product`, Corollary `cor:product`) -/

/-- Product Theorem of Chung–Frankl–Graham–Shearer (Theorem `thm:product`, `main.tex:2092-2100`):
if every element of a finite universe `U` belongs to at least `k > 0` of `A_1, ..., A_p`, then
`|F|^k ≤ ∏ i, |{X ∩ A_i | X ∈ F}|`. Derived directly from
`Cslib.Finset.card_pow_le_prod_card_image_restrict`. -/
theorem chung_product_theorem {U : Type*} [Finite U] [DecidableEq U]
    {p k : ℕ} (hk : 0 < k) (A : Fin p → Finset U)
    (hcover : ∀ u : U, k ≤ #{i : Fin p | u ∈ A i})
    (F : Finset (Finset U)) :
    #F ^ k ≤ ∏ i : Fin p, #(F.image fun X ↦ X ∩ A i) := by
  let _ := Fintype.ofFinite U
  let ind : Finset U → (U → Bool) := fun X u ↦ decide (u ∈ X)
  have hind_inj : Function.Injective ind := fun X₁ X₂ h ↦ by
    ext u
    have hu := congrFun h u
    simpa [ind] using hu
  let F_ind : Finset (U → Bool) := F.image ind
  have hF_card : #F_ind = #F := Finset.card_image_of_injective F hind_inj
  have hshearer := Cslib.Finset.card_pow_le_prod_card_image_restrict F_ind A hk hcover
  rw [hF_card] at hshearer
  refine hshearer.trans (Finset.prod_le_prod fun i _ ↦ ?_)
  have heq : #(F_ind.image (A i).restrict) = #(F.image fun X ↦ X ∩ A i) := by
    let g : Finset U → (↥(A i) → Bool) := fun Y u ↦ decide (u.1 ∈ Y)
    have hcomp : F_ind.image (A i).restrict = (F.image fun X ↦ X ∩ A i).image g := by
      rw [Finset.image_image, Finset.image_image]
      refine Finset.image_congr fun X _ ↦ ?_
      funext u
      simp [Finset.restrict, ind, g, u.2]
    rw [hcomp]
    refine Finset.card_image_of_injOn fun Y₁ hY₁ Y₂ hY₂ h ↦ ?_
    rcases mem_image.mp hY₁ with ⟨X₁, -, rfl⟩
    rcases mem_image.mp hY₂ with ⟨X₂, -, rfl⟩
    ext u
    simp only [mem_inter]
    by_cases hu : u ∈ A i
    · have hgu := congrFun h ⟨u, hu⟩
      simp only [g, mem_inter, hu, and_true, decide_eq_decide] at hgu
      exact ⟨fun ⟨h1, _⟩ ↦ ⟨hgu.mp h1, hu⟩, fun ⟨h2, _⟩ ↦ ⟨hgu.mpr h2, hu⟩⟩
    · simp [hu]
  exact heq.le

/-- Corollary `cor:product` (`main.tex:2106-2164`): for any collection `F` of subsets of
`Fin n × Fin p` and `1 ≤ l ≤ p`, there exists `Q ⊆ Fin p` of cardinality `l` such that
`|F|^{l/p} ≤ |{X ∩ (Fin n × Q) | X ∈ F}|`. -/
theorem grid_product_corollary {n p l : ℕ} (hl1 : 1 ≤ l) (hlp : l ≤ p)
    (F : Finset (Finset (Fin n × Fin p))) :
    ∃ Q : Finset (Fin p), #Q = l ∧
      (#F : ℝ) ^ ((l : ℝ) / (p : ℝ)) ≤
        (#(F.image fun X ↦ X ∩ (Finset.univ ×ˢ Q)) : ℝ) := by
  have hp : 0 < p := lt_of_lt_of_le hl1 hlp
  let Q_shift : Fin p → Finset (Fin p) := fun i ↦
    (Finset.univ : Finset (Fin l)).image fun j ↦
      ⟨(i.val + j.val) % p, Nat.mod_lt _ hp⟩
  have hQ_card : ∀ i : Fin p, #(Q_shift i) = l := fun i ↦ by
    rw [Finset.card_image_of_injective]
    · simp
    · intro j₁ j₂ h
      have hval : (i.val + j₁.val) % p = (i.val + j₂.val) % p := congrArg Fin.val h
      have h1 : j₁.val < p := lt_of_lt_of_le j₁.isLt hlp
      have h2 : j₂.val < p := lt_of_lt_of_le j₂.isLt hlp
      ext
      by_cases hlt1 : i.val + j₁.val < p <;> by_cases hlt2 : i.val + j₂.val < p
      · rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hval; omega
      · rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_sub_mod (by omega),
          Nat.mod_eq_of_lt (by omega)] at hval; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt hlt2] at hval; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
  let A : Fin p → Finset (Fin n × Fin p) := fun i ↦ Finset.univ ×ˢ Q_shift i
  have hcover : ∀ u : Fin n × Fin p, l ≤ #{i : Fin p | u ∈ A i} := by
    intro u
    let f : Fin l → Fin p := fun j ↦ ⟨(u.2.val + p - j.val) % p, Nat.mod_lt _ hp⟩
    have hf_inj : Function.Injective f := fun j₁ j₂ h ↦ by
      have hval : (u.2.val + p - j₁.val) % p = (u.2.val + p - j₂.val) % p := congrArg Fin.val h
      have h1 : j₁.val < p := lt_of_lt_of_le j₁.isLt hlp
      have h2 : j₂.val < p := lt_of_lt_of_le j₂.isLt hlp
      ext
      by_cases ha : u.2.val + p - j₁.val < p <;> by_cases hb : u.2.val + p - j₂.val < p
      · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hval; omega
      · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_sub_mod (by omega),
          Nat.mod_eq_of_lt (by omega)] at hval; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt hb] at hval; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
    have hsub : (Finset.univ : Finset (Fin l)).image f ⊆
        Finset.univ.filter fun i : Fin p ↦ u ∈ A i := by
      intro i hi
      rcases mem_image.mp hi with ⟨j, -, rfl⟩
      simp only [mem_filter, mem_univ, true_and, A, mem_product, Q_shift, mem_image]
      refine ⟨j, ?_⟩
      ext
      dsimp [f]
      have hj : j.val ≤ p := le_of_lt (lt_of_lt_of_le j.isLt hlp)
      rw [Nat.mod_add_mod, Nat.sub_add_cancel (by omega), Nat.add_mod_right,
        Nat.mod_eq_of_lt u.2.isLt]
    calc l = #((Finset.univ : Finset (Fin l)).image f) := by
            rw [card_image_of_injective _ hf_inj, card_univ, Fintype.card_fin]
      _ ≤ #{i : Fin p | u ∈ A i} := card_le_card hsub
  have hprod := chung_product_theorem (by omega : 0 < l) A hcover F
  have hne : (Finset.univ : Finset (Fin p)).Nonempty :=
    ⟨⟨0, hp⟩, mem_univ _⟩
  obtain ⟨i_max, -, hi_max⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin p))
      (fun i ↦ #(F.image fun X ↦ X ∩ A i)) hne
  refine ⟨Q_shift i_max, hQ_card i_max, ?_⟩
  have hpow_nat : #F ^ l ≤ #(F.image fun X ↦ X ∩ A i_max) ^ p := by
    calc #F ^ l
        ≤ ∏ i : Fin p, #(F.image fun X ↦ X ∩ A i) := hprod
      _ ≤ ∏ _i : Fin p, #(F.image fun X ↦ X ∩ A i_max) :=
          Finset.prod_le_prod fun i _ ↦ hi_max i (mem_univ i)
      _ = #(F.image fun X ↦ X ∩ A i_max) ^ p := by simp
  have hpow_real : (#F : ℝ) ^ (l : ℝ) ≤ (#(F.image fun X ↦ X ∩ A i_max) : ℝ) ^ (p : ℝ) := by
    rw [Real.rpow_natCast, Real.rpow_natCast]
    exact_mod_cast hpow_nat
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hinv : 0 ≤ (1 : ℝ) / (p : ℝ) := by positivity
  have hr := Real.rpow_le_rpow (by positivity) hpow_real hinv
  rw [← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_mul (Nat.cast_nonneg _)] at hr
  have hmul_r : (p : ℝ) * (1 / (p : ℝ)) = 1 := by field_simp [hpR.ne']
  have hmul_l : (l : ℝ) * (1 / (p : ℝ)) = (l : ℝ) / (p : ℝ) := by ring
  rw [hmul_r, hmul_l, Real.rpow_one] at hr
  exact hr

/-! ### Product of Projections & Maximum Projection Lemmas -/

/-- Product of Projections Lemma (Lemma `lem:NewTupleSet`, `main.tex:2170-2251`):
given an `m, T, p`-equipartitioned `R = R₁ ∪ R₂` and columns `C`, there exist `l₁ + l₂ = p`
and projected subgames `(S_i, D_i)` with `|D₁| * |D₂| ≥ |C|` and `S_i` equipartitioned at
`⌈T/2⌉`. -/
theorem product_of_projections (A : BoolGame) {p : ℕ}
    {T : ℝ} {R R₁ R₂ : Finset (Fin (A.rows * p))}
    (hR : IsEquipartition A.rows T p R) (hunion : R = R₁ ∪ R₂)
    (C : Finset (Fin (A.cols ^ p))) :
    ∃ (l₁ l₂ : ℕ)
      (S₁ : Finset (Fin (A.rows * l₁))) (D₁ : Finset (Fin (A.cols ^ l₁)))
      (S₂ : Finset (Fin (A.rows * l₂))) (D₂ : Finset (Fin (A.cols ^ l₂))),
      l₁ + l₂ = p ∧
      #C ≤ #D₁ * #D₂ ∧
      (1 ≤ l₁ → IsEquipartition A.rows (⌈T / 2⌉₊ : ℝ) l₁ S₁ ∧
        ((A.interlace l₁).extract S₁ D₁).Subgame ((A.interlace p).extract R₁ C)) ∧
      (1 ≤ l₂ → IsEquipartition A.rows (⌈T / 2⌉₊ : ℝ) l₂ S₂ ∧
        ((A.interlace l₂).extract S₂ D₂).Subgame ((A.interlace p).extract R₂ C)) ∧
      (∀ h : l₁ = 0, D₁ = {⟨0, by simp [h]⟩}) ∧
      (∀ h : l₂ = 0, D₂ = {⟨0, by simp [h]⟩}) := by
  classical
  let Q₁ : Finset (Fin p) :=
    Finset.univ.filter fun γ ↦ T / 2 ≤ (#(R₁ ∩ rowBlock A.rows p γ) : ℝ)
  let Q₂ : Finset (Fin p) := Finset.univ \ Q₁
  have hQ_sum : Q₁.card + Q₂.card = p := by
    have hdisj : Disjoint Q₁ Q₂ := disjoint_sdiff
    have hun : Q₁ ∪ Q₂ = Finset.univ := union_sdiff_of_subset (subset_univ _)
    rw [← card_union_of_disjoint hdisj, hun, card_univ, Fintype.card_fin]
  let S₁' := qProjRows A.rows p Q₁ R₁
  let D₁ := qProjCols A.cols p Q₁ C
  let S₂' := qProjRows A.rows p Q₂ R₂
  let D₂ := qProjCols A.cols p Q₂ C
  have hS₁'_ge : ∀ γ : Fin Q₁.card, ⌈(⌈T / 2⌉₊ : ℝ)⌉₊ ≤ #(S₁' ∩ rowBlock A.rows Q₁.card γ) := by
    intro γ
    rw [Nat.ceil_natCast, card_qProjRows_inter_rowBlock]
    have hmem : Q₁.orderEmbOfFin rfl γ ∈ Q₁ := Finset.orderEmbOfFin_mem Q₁ rfl γ
    exact Nat.ceil_le.mpr (mem_filter.mp hmem).2
  have hS₂'_ge : ∀ γ : Fin Q₂.card, ⌈(⌈T / 2⌉₊ : ℝ)⌉₊ ≤ #(S₂' ∩ rowBlock A.rows Q₂.card γ) := by
    intro γ
    rw [Nat.ceil_natCast, card_qProjRows_inter_rowBlock]
    have hmem : Q₂.orderEmbOfFin rfl γ ∈ Q₂ := Finset.orderEmbOfFin_mem Q₂ rfl γ
    have hnot : Q₂.orderEmbOfFin rfl γ ∉ Q₁ := (mem_sdiff.mp hmem).2
    have hlt : (#(R₁ ∩ rowBlock A.rows p (Q₂.orderEmbOfFin rfl γ)) : ℝ) < T / 2 := by
      have hnot' : ¬ (T / 2 ≤ (#(R₁ ∩ rowBlock A.rows p (Q₂.orderEmbOfFin rfl γ)) : ℝ)) := by
        simpa [Q₁, mem_filter] using hnot
      linarith
    have htot := hR (Q₂.orderEmbOfFin rfl γ)
    have hsum : #(R ∩ rowBlock A.rows p (Q₂.orderEmbOfFin rfl γ)) ≤
        #(R₁ ∩ rowBlock A.rows p (Q₂.orderEmbOfFin rfl γ)) +
        #(R₂ ∩ rowBlock A.rows p (Q₂.orderEmbOfFin rfl γ)) := by
      rw [hunion, union_inter_distrib_right]
      exact card_union_le _ _
    have hleT : T ≤ (#(R ∩ rowBlock A.rows p (Q₂.orderEmbOfFin rfl γ)) : ℝ) := by
      rw [htot]
      exact Nat.le_ceil T
    have hsumR : (#(R ∩ rowBlock A.rows p (Q₂.orderEmbOfFin rfl γ)) : ℝ) ≤
        (#(R₁ ∩ rowBlock A.rows p (Q₂.orderEmbOfFin rfl γ)) : ℝ) +
        (#(R₂ ∩ rowBlock A.rows p (Q₂.orderEmbOfFin rfl γ)) : ℝ) := by exact_mod_cast hsum
    exact Nat.ceil_le.mpr (by linarith)
  obtain ⟨S₁, hS₁_sub, hS₁_eq⟩ := exists_subset_isEquipartition hS₁'_ge
  obtain ⟨S₂, hS₂_sub, hS₂_eq⟩ := exists_subset_isEquipartition hS₂'_ge
  have hC_le : #C ≤ #D₁ * #D₂ := by
    by_cases hQ₁ : Q₁ = ∅
    · have hQ₂ : Q₂ = Finset.univ := by simp [Q₂, hQ₁]
      have hD₁ : #D₁ = 1 := by simp [D₁, qProjCols, hQ₁]
      rw [hD₁, one_mul]
      have hcol := card_le_card_qProjCols_mul A.cols p Q₂ C
      have hsub0 : p - Q₂.card = 0 := by
        have hcard₂ : Q₂.card = p := by simp [hQ₂]
        omega
      rw [hsub0, pow_zero, mul_one] at hcol
      exact hcol
    · by_cases hQ₂ : Q₂ = ∅
      · have hQ₁_univ : Q₁ = Finset.univ := by
          ext x
          simp only [mem_univ, iff_true]
          by_contra hx
          have : x ∈ Q₂ := mem_sdiff.mpr ⟨mem_univ _, hx⟩
          simp [hQ₂] at this
        have hD₂ : #D₂ = 1 := by simp [D₂, qProjCols, hQ₂]
        rw [hD₂, mul_one]
        have hcol := card_le_card_qProjCols_mul A.cols p Q₁ C
        have hsub0 : p - Q₁.card = 0 := by
          have hcard₁ : Q₁.card = p := by simp [hQ₁_univ]
          omega
        rw [hsub0, pow_zero, mul_one] at hcol
        exact hcol
      · have hQ₁_ne : Q₁.Nonempty := Finset.nonempty_iff_ne_empty.mpr hQ₁
        have hQ₂_ne : Q₂.Nonempty := Finset.nonempty_iff_ne_empty.mpr hQ₂
        rw [card_qProjCols_eq_card_restrict hQ₁_ne, card_qProjCols_eq_card_restrict hQ₂_ne]
        let F := C.image (baseNEquiv A.cols p)
        have hF_card : #F = #C := card_image_of_injective C (baseNEquiv A.cols p).injective
        let Sfun : Fin 2 → Finset (Fin p) := ![Q₁, Q₂]
        have hcov : ∀ γ : Fin p, 1 ≤ #{j : Fin 2 | γ ∈ Sfun j} := fun γ ↦ by
          by_cases hγ : γ ∈ Q₁
          · exact Finset.card_pos.mpr ⟨0, by simp [Sfun, hγ]⟩
          · exact Finset.card_pos.mpr ⟨1, by simp [Sfun, Q₂, hγ]⟩
        have hsh := Cslib.Finset.card_pow_le_prod_card_image_restrict F Sfun Nat.one_pos hcov
        rw [pow_one, Fin.prod_univ_two, hF_card] at hsh
        have hcard_eq : ∀ {Q Q' : Finset (Fin p)} (_ : Q = Q')
            {d₁ : DecidableEq (↥Q → Fin A.cols)} {d₂ : DecidableEq (↥Q' → Fin A.cols)}
            {F₁ F₂ : Finset (Fin p → Fin A.cols)} (_ : F₁ = F₂),
            @Finset.card _ (@Finset.image _ _ d₁ Q.restrict F₁) =
              @Finset.card _ (@Finset.image _ _ d₂ Q'.restrict F₂) := by
          intro Q Q' h d₁ d₂ F₁ F₂ hF
          subst h; subst hF
          cases Subsingleton.elim d₁ d₂
          rfl
        have hF_eq : F = C.image (baseNEquiv A.cols p) := by ext; simp [F]
        have h1 : #(F.image (Sfun 0).restrict) =
            #((C.image (baseNEquiv A.cols p)).image Q₁.restrict) :=
          hcard_eq rfl hF_eq
        have h2 : #(F.image (Sfun 1).restrict) =
            #((C.image (baseNEquiv A.cols p)).image Q₂.restrict) :=
          hcard_eq rfl hF_eq
        rw [h1, h2] at hsh
        exact hsh
  refine ⟨Q₁.card, Q₂.card, S₁, D₁, S₂, D₂, hQ_sum, hC_le, ?_, ?_, ?_, ?_⟩
  · intro hl₁
    refine ⟨hS₁_eq, ?_⟩
    have hQ₁_ne : Q₁.Nonempty := Finset.card_pos.mp hl₁
    exact (BoolGame.extract_subgame_of_subset _ hS₁_sub Subset.rfl).trans
      (extract_qProj_subgame A R₁ C hQ₁_ne)
  · intro hl₂
    refine ⟨hS₂_eq, ?_⟩
    have hQ₂_ne : Q₂.Nonempty := Finset.card_pos.mp hl₂
    exact (BoolGame.extract_subgame_of_subset _ hS₂_sub Subset.rfl).trans
      (extract_qProj_subgame A R₂ C hQ₂_ne)
  · intro h0
    have hQ₁ : Q₁ = ∅ := Finset.card_eq_zero.mp h0
    simp [D₁, qProjCols, hQ₁]
  · intro h0
    have hQ₂ : Q₂ = ∅ := Finset.card_eq_zero.mp h0
    simp [D₂, qProjCols, hQ₂]

/-- Maximum Projection Lemma (Lemma `lem:NewTupleMax`, `main.tex:2254-2344`):
for an `m, T, p`-equipartitioned `R`, columns `C`, and `1 ≤ l ≤ p`, there exists an
`m, T, l`-equipartitioned `S` and `D` with `|D| ≥ |C|^{l/p}` and
`ε(A⟨l⟩, S, D) ⊑ ε(A⟨p⟩, R, C)`. -/
theorem max_projection (A : BoolGame) {p l : ℕ} (hl1 : 1 ≤ l) (hlp : l ≤ p)
    {T : ℝ} {R : Finset (Fin (A.rows * p))} (hR : IsEquipartition A.rows T p R)
    (C : Finset (Fin (A.cols ^ p))) :
    ∃ (S : Finset (Fin (A.rows * l))) (D : Finset (Fin (A.cols ^ l))),
      IsEquipartition A.rows T l S ∧
      (#C : ℝ) ^ ((l : ℝ) / (p : ℝ)) ≤ (#D : ℝ) ∧
      ((A.interlace l).extract S D).Subgame ((A.interlace p).extract R C) := by
  classical
  let f : Fin (A.cols ^ p) → Finset (Fin A.cols × Fin p) := fun c ↦
    Finset.univ.image fun γ : Fin p ↦ (baseNEquiv A.cols p c γ, γ)
  have hf_inj : Function.Injective f := fun c₁ c₂ h ↦ by
    apply (baseNEquiv A.cols p).injective
    funext γ
    have hmem : (baseNEquiv A.cols p c₁ γ, γ) ∈ f c₂ := h ▸ mem_image_of_mem _ (mem_univ γ)
    rcases mem_image.mp hmem with ⟨γ', -, hpair⟩
    have hγ : γ' = γ := congrArg Prod.snd hpair
    subst hγ
    exact (congrArg Prod.fst hpair).symm
  let F : Finset (Finset (Fin A.cols × Fin p)) := C.image f
  have hF_card : #F = #C := card_image_of_injective C hf_inj
  obtain ⟨Q, hQ_card, hQ_bound⟩ := grid_product_corollary hl1 hlp F
  have hQ_ne : Q.Nonempty := Finset.card_pos.mp (hQ_card ▸ hl1)
  let S_Q := qProjRows A.rows p Q R
  let D_Q := qProjCols A.cols p Q C
  have hD_card : #(F.image fun X ↦ X ∩ (Finset.univ ×ˢ Q)) = #D_Q := by
    rw [card_qProjCols_eq_card_restrict hQ_ne]
    let g : (↥Q → Fin A.cols) → Finset (Fin A.cols × Fin p) := fun t ↦
      Finset.univ.image fun γ : Q ↦ (t γ, γ.1)
    have hg_inj : Function.Injective g := fun t₁ t₂ h ↦ by
      funext γ
      have hmem : (t₁ γ, γ.1) ∈ g t₂ := h ▸ mem_image_of_mem _ (mem_univ γ)
      rcases mem_image.mp hmem with ⟨γ', -, hpair⟩
      have hγ : γ' = γ := Subtype.ext (congrArg Prod.snd hpair)
      subst hγ
      exact (congrArg Prod.fst hpair).symm
    have hcomp : (F.image fun X ↦ X ∩ (Finset.univ ×ˢ Q)) =
        ((C.image (baseNEquiv A.cols p)).image Q.restrict).image g := by
      rw [Finset.image_image, Finset.image_image, Finset.image_image]
      refine Finset.image_congr fun c _ ↦ ?_
      ext ⟨b, γ⟩
      simp only [Function.comp_apply, mem_inter, mem_product, mem_univ, true_and, f, g,
        mem_image, Finset.restrict]
      constructor
      · rintro ⟨⟨γ', hpair⟩, hγQ⟩
        have h1 : γ' = γ := congrArg Prod.snd hpair
        have h2 : baseNEquiv A.cols p c γ' = b := congrArg Prod.fst hpair
        subst h1
        exact ⟨⟨γ', hγQ⟩, Prod.ext h2 rfl⟩
      · rintro ⟨⟨γ', hγQ⟩, hpair⟩
        have h1 : γ' = γ := congrArg Prod.snd hpair
        have h2 : baseNEquiv A.cols p c γ' = b := congrArg Prod.fst hpair
        subst h1
        exact ⟨⟨γ', Prod.ext h2 rfl⟩, hγQ⟩
    rw [hcomp, card_image_of_injective _ hg_inj]
  let eR : Fin (A.rows * Q.card) ≃ Fin (A.rows * l) := finCongr (by rw [hQ_card])
  let eC : Fin (A.cols ^ Q.card) ≃ Fin (A.cols ^ l) := finCongr (by rw [hQ_card])
  refine ⟨S_Q.map eR.toEmbedding, D_Q.map eC.toEmbedding, ?_, ?_, ?_⟩
  · intro γ
    have hEq : (S_Q.map eR.toEmbedding ∩ rowBlock A.rows l γ).card =
        (S_Q ∩ rowBlock A.rows Q.card (finCongr hQ_card.symm γ)).card := by
      refine Finset.card_bij (fun x _ ↦ eR.symm x) ?_ (fun _ _ _ _ h ↦ eR.symm.injective h) ?_
      · intro x hx
        rcases mem_inter.mp hx with ⟨hxS, hxB⟩
        rcases mem_map.mp hxS with ⟨y, hyS, rfl⟩
        refine mem_inter.mpr ⟨by simpa using hyS, ?_⟩
        simp only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply]
        simp only [rowBlock, mem_filter, mem_univ, true_and] at hxB ⊢
        simpa [eR] using hxB
      · intro y hy
        rcases mem_inter.mp hy with ⟨hyS, hyB⟩
        refine ⟨eR y, mem_inter.mpr ⟨mem_map.mpr ⟨y, hyS, rfl⟩, ?_⟩, by simp⟩
        simp only [rowBlock, mem_filter, mem_univ, true_and] at hyB ⊢
        simpa [eR] using hyB
    rw [hEq]
    exact hR.qProjRows Q _
  · rw [card_map, ← hD_card, ← hF_card]
    exact hQ_bound
  · exact (extract_interlace_congr A hQ_card S_Q D_Q).trans (extract_qProj_subgame A R C hQ_ne)

end Papers.arxiv_2411_19003
