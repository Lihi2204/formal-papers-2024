module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Borobia, Roberto Canogar, "A
   simplification of the C-realizability criterion for the Nonnegative Inverse Eigenvalue
   Problem for integers", arXiv:2401.07857 (v1), https://arxiv.org/abs/2401.07857v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_07857.StateMoves
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.List.OfFn

/-!
# Move Sequences, Move Laws, and $C^*_{\mathbb{Z},k}$-Realizability

Sequence execution and admissibility/validity predicates (`applyMoves`, `AdmissibleMoveSeq`,
`ValidMoveSeq`, `ValidMoveSeq1To3`), the permanence, dominance, and increasing-decreasing laws
(Subsection 3.1), trajectory last-change decompositions for types 1–3, $C^*_{\mathbb{Z},6}$- and
$C^*_{\mathbb{Z},3}$-realizability (Section 4, Definition 15), and the Section 4 order-sensitivity
benchmark `(1, -1, 1, -1)` vs `(1, 1, -1, -1)` from Borobia and Canogar (`arXiv:2401.07857v1`).

## Main declarations

* `Papers.arxiv_2401_07857.applyMoves`, `Papers.arxiv_2401_07857.AdmissibleMoveSeq`,
  `Papers.arxiv_2401_07857.ValidMoveSeq`, `Papers.arxiv_2401_07857.ValidMoveSeq1To3`
* `Papers.arxiv_2401_07857.StateMove.sameTuple_apply_of_isAdmissible`,
  `Papers.arxiv_2401_07857.sameTuple_applyMoves_of_admissibleMoveSeq`,
  `Papers.arxiv_2401_07857.StateMove.isDominantPos_of_isValid`,
  `Papers.arxiv_2401_07857.isDominantPos_of_validMoveSeq`,
  `Papers.arxiv_2401_07857.not_isDominantPos_of_validMoveSeq`
* `Papers.arxiv_2401_07857.StateMove.entry_le_apply_of_pos`,
  `Papers.arxiv_2401_07857.StateMove.apply_entry_le_of_neg`,
  `Papers.arxiv_2401_07857.type3_not_mem_of_nonneg_entry_of_validMoveSeq1To3_initialState`,
  `Papers.arxiv_2401_07857.exists_decomp_pos_entry_of_validMoveSeq1To3_initialState`,
  `Papers.arxiv_2401_07857.exists_decomp_neg_entry_of_validMoveSeq1To3_initialState`
* `Papers.arxiv_2401_07857.IsCStarZ6RealizableList`,
  `Papers.arxiv_2401_07857.IsCStarZ3RealizableList`,
  `Papers.arxiv_2401_07857.IsCStarZ6Realizable`, `Papers.arxiv_2401_07857.IsCStarZ3Realizable`,
  `Papers.arxiv_2401_07857.sum_nonneg_of_isCStarZ6RealizableList`,
  `Papers.arxiv_2401_07857.isCStarZ3RealizableList_one_neg_one_one_neg_one`,
  `Papers.arxiv_2401_07857.not_isCStarZ6RealizableList_one_one_neg_one_neg_one`

## Source correspondence

* Subsection 3.1:
  `StateMove.sameTuple_apply_of_isAdmissible`, `sameTuple_applyMoves_of_admissibleMoveSeq`,
  `StateMove.isDominantPos_of_isValid`, `isDominantPos_of_validMoveSeq`,
  `StateMove.entry_le_apply_of_pos`, `StateMove.apply_entry_le_of_neg`.
* Section 4 (, Definition 15 & benchmark):
  `IsCStarZ6RealizableList`, `IsCStarZ3RealizableList`, `IsCStarZ6Realizable`,
  `IsCStarZ3Realizable`, `isCStarZ3RealizableList_one_neg_one_one_neg_one`,
  `not_isCStarZ6RealizableList_one_one_neg_one_neg_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_07857

/-! ### 1. Move Sequences: Execution, Admissibility, and Validity -/

/-- Apply a list of moves `ms` from left to right starting from state `Φ`. -/
@[expose] def applyMoves (ms : List StateMove) (Φ : IntTupleState) : IntTupleState :=
  ms.foldl (fun Ψ M ↦ M.apply Ψ) Φ
theorem applyMoves_def (ms : List StateMove) (Φ : IntTupleState) :
    applyMoves ms Φ = ms.foldl (fun Ψ M ↦ M.apply Ψ) Φ := by rfl
@[simp, grind =] theorem applyMoves_nil (Φ : IntTupleState) : applyMoves [] Φ = Φ := by rfl
@[simp, grind =] theorem applyMoves_cons (M : StateMove) (ms : List StateMove)
    (Φ : IntTupleState) : applyMoves (M :: ms) Φ = applyMoves ms (M.apply Φ) := by rfl
@[simp, grind =] theorem applyMoves_append (ms₁ ms₂ : List StateMove) (Φ : IntTupleState) :
    applyMoves (ms₁ ++ ms₂) Φ = applyMoves ms₂ (applyMoves ms₁ Φ) := by
  simp [applyMoves, List.foldl_append]
@[simp, grind =] theorem totalLen_applyMoves (ms : List StateMove) (Φ : IntTupleState) :
    (applyMoves ms Φ).totalLen = Φ.totalLen := by
  induction ms generalizing Φ with | nil => rfl | cons M ms ih => simp [ih]
theorem numTuples_applyMoves_le (ms : List StateMove) (Φ : IntTupleState) :
    (applyMoves ms Φ).numTuples ≤ Φ.numTuples := by
  induction ms generalizing Φ with
  | nil => exact le_rfl
  | cons M ms ih => exact (ih (M.apply Φ)).trans (StateMove.numTuples_apply_le M Φ)

/-- Predicate asserting that applying `ms` starting at `Φ` reaches `Ψ` with every intermediate
step admissible. -/
@[expose] def AdmissibleMoveSeq : IntTupleState → List StateMove → IntTupleState → Prop
  | Φ, [], Ψ => Φ = Ψ
  | Φ, M :: ms, Ψ => M.IsAdmissible Φ ∧ AdmissibleMoveSeq (M.apply Φ) ms Ψ
/-- Decidability of `AdmissibleMoveSeq`. -/
instance instDecidableAdmissibleMoveSeq :
    (Φ : IntTupleState) → (ms : List StateMove) → (Ψ : IntTupleState) →
      Decidable (AdmissibleMoveSeq Φ ms Ψ)
  | Φ, [], Ψ => decidable_of_iff (Φ = Ψ) (by rfl)
  | Φ, M :: ms, Ψ =>
    have := instDecidableAdmissibleMoveSeq (M.apply Φ) ms Ψ
    decidable_of_iff (M.IsAdmissible Φ ∧ AdmissibleMoveSeq (M.apply Φ) ms Ψ) (by rfl)
@[simp, grind =] theorem admissibleMoveSeq_nil (Φ Ψ : IntTupleState) :
    AdmissibleMoveSeq Φ [] Ψ ↔ Φ = Ψ := by rfl
@[simp, grind =] theorem admissibleMoveSeq_cons (Φ : IntTupleState) (M : StateMove)
    (ms : List StateMove) (Ψ : IntTupleState) :
    AdmissibleMoveSeq Φ (M :: ms) Ψ ↔
      M.IsAdmissible Φ ∧ AdmissibleMoveSeq (M.apply Φ) ms Ψ := by rfl
theorem AdmissibleMoveSeq.applyMoves_eq {Φ Ψ : IntTupleState} {ms : List StateMove}
    (h : AdmissibleMoveSeq Φ ms Ψ) : applyMoves ms Φ = Ψ := by
  induction ms generalizing Φ with
  | nil => rw [applyMoves_nil, h]
  | cons M ms ih => exact ih h.2
@[simp, grind =] theorem admissibleMoveSeq_append (Φ : IntTupleState) (ms₁ ms₂ : List StateMove)
    (Ψ : IntTupleState) :
    AdmissibleMoveSeq Φ (ms₁ ++ ms₂) Ψ ↔
      AdmissibleMoveSeq Φ ms₁ (applyMoves ms₁ Φ) ∧
        AdmissibleMoveSeq (applyMoves ms₁ Φ) ms₂ Ψ := by
  induction ms₁ generalizing Φ with | nil => simp | cons M ms₁ ih => simp [ih, and_assoc]
theorem admissibleMoveSeq_append_iff_exists (Φ : IntTupleState) (ms₁ ms₂ : List StateMove)
    (Ψ : IntTupleState) :
    AdmissibleMoveSeq Φ (ms₁ ++ ms₂) Ψ ↔
      ∃ Θ, AdmissibleMoveSeq Φ ms₁ Θ ∧ AdmissibleMoveSeq Θ ms₂ Ψ := by
  rw [admissibleMoveSeq_append]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨applyMoves ms₁ Φ, h₁, h₂⟩,
    fun ⟨Θ, h₁, h₂⟩ ↦ by cases h₁.applyMoves_eq; exact ⟨h₁, h₂⟩⟩
theorem AdmissibleMoveSeq.totalLen_eq {Φ Ψ : IntTupleState} {ms : List StateMove}
    (h : AdmissibleMoveSeq Φ ms Ψ) : Ψ.totalLen = Φ.totalLen := by
  rw [← h.applyMoves_eq, totalLen_applyMoves]
theorem AdmissibleMoveSeq.numTuples_le {Φ Ψ : IntTupleState} {ms : List StateMove}
    (h : AdmissibleMoveSeq Φ ms Ψ) : Ψ.numTuples ≤ Φ.numTuples := by
  rw [← h.applyMoves_eq]; exact numTuples_applyMoves_le ms Φ
theorem AdmissibleMoveSeq.exists_inZnp {Φ Ψ : IntTupleState} {ms : List StateMove} {n p : ℕ}
    (hms : AdmissibleMoveSeq Φ ms Ψ) (hΦ : Φ.InZnp n p) : ∃ q, Ψ.InZnp n q := by
  induction ms generalizing Φ p with
  | nil => cases hms; exact ⟨p, hΦ⟩
  | cons M ms ih =>
    by_cases h1 : M.isType1 <;> exact ih hms.2 (by simpa [h1] using StateMove.inZnp_apply hms.1 hΦ)

/-- Predicate asserting that applying `ms` starting at `Φ` reaches `Ψ` with every intermediate
step valid (for types 1–6). -/
@[expose] def ValidMoveSeq : IntTupleState → List StateMove → IntTupleState → Prop
  | Φ, [], Ψ => Φ = Ψ
  | Φ, M :: ms, Ψ => M.IsValid Φ ∧ ValidMoveSeq (M.apply Φ) ms Ψ
/-- Decidability of `ValidMoveSeq`. -/
instance instDecidableValidMoveSeq :
    (Φ : IntTupleState) → (ms : List StateMove) → (Ψ : IntTupleState) →
      Decidable (ValidMoveSeq Φ ms Ψ)
  | Φ, [], Ψ => decidable_of_iff (Φ = Ψ) (by rfl)
  | Φ, M :: ms, Ψ =>
    have := instDecidableValidMoveSeq (M.apply Φ) ms Ψ
    decidable_of_iff (M.IsValid Φ ∧ ValidMoveSeq (M.apply Φ) ms Ψ) (by rfl)
@[simp, grind =] theorem validMoveSeq_nil (Φ Ψ : IntTupleState) :
    ValidMoveSeq Φ [] Ψ ↔ Φ = Ψ := by rfl
@[simp, grind =] theorem validMoveSeq_cons (Φ : IntTupleState) (M : StateMove)
    (ms : List StateMove) (Ψ : IntTupleState) :
    ValidMoveSeq Φ (M :: ms) Ψ ↔ M.IsValid Φ ∧ ValidMoveSeq (M.apply Φ) ms Ψ := by rfl
theorem ValidMoveSeq.applyMoves_eq {Φ Ψ : IntTupleState} {ms : List StateMove}
    (h : ValidMoveSeq Φ ms Ψ) : applyMoves ms Φ = Ψ := by
  induction ms generalizing Φ with | nil => rw [applyMoves_nil, h] | cons M ms ih => exact ih h.2
@[simp, grind =] theorem validMoveSeq_append (Φ : IntTupleState) (ms₁ ms₂ : List StateMove)
    (Ψ : IntTupleState) :
    ValidMoveSeq Φ (ms₁ ++ ms₂) Ψ ↔
      ValidMoveSeq Φ ms₁ (applyMoves ms₁ Φ) ∧ ValidMoveSeq (applyMoves ms₁ Φ) ms₂ Ψ := by
  induction ms₁ generalizing Φ with | nil => simp | cons M ms₁ ih => simp [ih, and_assoc]
theorem validMoveSeq_append_iff_exists (Φ : IntTupleState) (ms₁ ms₂ : List StateMove)
    (Ψ : IntTupleState) :
    ValidMoveSeq Φ (ms₁ ++ ms₂) Ψ ↔ ∃ Θ, ValidMoveSeq Φ ms₁ Θ ∧ ValidMoveSeq Θ ms₂ Ψ := by
  rw [validMoveSeq_append]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨applyMoves ms₁ Φ, h₁, h₂⟩,
    fun ⟨Θ, h₁, h₂⟩ ↦ by cases h₁.applyMoves_eq; exact ⟨h₁, h₂⟩⟩
/-- Every valid move sequence is an admissible move sequence. -/
theorem admissibleMoveSeq_of_validMoveSeq {Φ Ψ : IntTupleState} {ms : List StateMove}
    (h : ValidMoveSeq Φ ms Ψ) : AdmissibleMoveSeq Φ ms Ψ := by
  induction ms generalizing Φ with
  | nil => exact h
  | cons M ms ih => exact ⟨h.1.isAdmissible, ih h.2⟩
theorem ValidMoveSeq.admissibleMoveSeq {Φ Ψ : IntTupleState} {ms : List StateMove}
    (h : ValidMoveSeq Φ ms Ψ) : AdmissibleMoveSeq Φ ms Ψ := admissibleMoveSeq_of_validMoveSeq h
theorem ValidMoveSeq.totalLen_eq {Φ Ψ : IntTupleState} {ms : List StateMove}
    (h : ValidMoveSeq Φ ms Ψ) : Ψ.totalLen = Φ.totalLen := h.admissibleMoveSeq.totalLen_eq
theorem ValidMoveSeq.numTuples_le {Φ Ψ : IntTupleState} {ms : List StateMove}
    (h : ValidMoveSeq Φ ms Ψ) : Ψ.numTuples ≤ Φ.numTuples := h.admissibleMoveSeq.numTuples_le

/-- Predicate asserting that applying `ms` starting at `Φ` reaches `Ψ` with every intermediate
step of type 1–3 and valid. -/
@[expose] def ValidMoveSeq1To3 : IntTupleState → List StateMove → IntTupleState → Prop
  | Φ, [], Ψ => Φ = Ψ
  | Φ, M :: ms, Ψ => M.isType1To3 ∧ M.IsValid Φ ∧ ValidMoveSeq1To3 (M.apply Φ) ms Ψ
/-- Decidability of `ValidMoveSeq1To3`. -/
instance instDecidableValidMoveSeq1To3 :
    (Φ : IntTupleState) → (ms : List StateMove) → (Ψ : IntTupleState) →
      Decidable (ValidMoveSeq1To3 Φ ms Ψ)
  | Φ, [], Ψ => decidable_of_iff (Φ = Ψ) (by rfl)
  | Φ, M :: ms, Ψ =>
    have := instDecidableValidMoveSeq1To3 (M.apply Φ) ms Ψ
    decidable_of_iff (M.isType1To3 ∧ M.IsValid Φ ∧ ValidMoveSeq1To3 (M.apply Φ) ms Ψ) (by rfl)
@[simp, grind =] theorem validMoveSeq1To3_nil (Φ Ψ : IntTupleState) :
    ValidMoveSeq1To3 Φ [] Ψ ↔ Φ = Ψ := by rfl
@[simp, grind =] theorem validMoveSeq1To3_cons (Φ : IntTupleState) (M : StateMove)
    (ms : List StateMove) (Ψ : IntTupleState) :
    ValidMoveSeq1To3 Φ (M :: ms) Ψ ↔
      M.isType1To3 ∧ M.IsValid Φ ∧ ValidMoveSeq1To3 (M.apply Φ) ms Ψ := by rfl
theorem ValidMoveSeq1To3.applyMoves_eq {Φ Ψ : IntTupleState} {ms : List StateMove}
    (h : ValidMoveSeq1To3 Φ ms Ψ) : applyMoves ms Φ = Ψ := by
  induction ms generalizing Φ with
  | nil => rw [applyMoves_nil, h]
  | cons M ms ih => exact ih h.2.2
@[simp, grind =] theorem validMoveSeq1To3_append (Φ : IntTupleState) (ms₁ ms₂ : List StateMove)
    (Ψ : IntTupleState) :
    ValidMoveSeq1To3 Φ (ms₁ ++ ms₂) Ψ ↔
      ValidMoveSeq1To3 Φ ms₁ (applyMoves ms₁ Φ) ∧
        ValidMoveSeq1To3 (applyMoves ms₁ Φ) ms₂ Ψ := by
  induction ms₁ generalizing Φ with | nil => simp | cons M ms₁ ih => simp [ih, and_assoc]
theorem validMoveSeq1To3_append_iff_exists (Φ : IntTupleState) (ms₁ ms₂ : List StateMove)
    (Ψ : IntTupleState) :
    ValidMoveSeq1To3 Φ (ms₁ ++ ms₂) Ψ ↔
      ∃ Θ, ValidMoveSeq1To3 Φ ms₁ Θ ∧ ValidMoveSeq1To3 Θ ms₂ Ψ := by
  rw [validMoveSeq1To3_append]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨applyMoves ms₁ Φ, h₁, h₂⟩,
    fun ⟨Θ, h₁, h₂⟩ ↦ by cases h₁.applyMoves_eq; exact ⟨h₁, h₂⟩⟩
theorem ValidMoveSeq1To3.validMoveSeq {Φ Ψ : IntTupleState} {ms : List StateMove}
    (h : ValidMoveSeq1To3 Φ ms Ψ) : ValidMoveSeq Φ ms Ψ := by
  induction ms generalizing Φ with | nil => exact h | cons M ms ih => exact ⟨h.2.1, ih h.2.2⟩
theorem ValidMoveSeq1To3.admissibleMoveSeq {Φ Ψ : IntTupleState} {ms : List StateMove}
    (h : ValidMoveSeq1To3 Φ ms Ψ) : AdmissibleMoveSeq Φ ms Ψ := h.validMoveSeq.admissibleMoveSeq
theorem validMoveSeq1To3_iff {Φ Ψ : IntTupleState} {ms : List StateMove} :
    ValidMoveSeq1To3 Φ ms Ψ ↔ ValidMoveSeq Φ ms Ψ ∧ ∀ M ∈ ms, M.isType1To3 := by
  induction ms generalizing Φ with
  | nil => simp
  | cons M ms ih =>
    simp only [validMoveSeq1To3_cons, validMoveSeq_cons, List.mem_cons, forall_eq_or_imp, ih]
    exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨h2, h3⟩, h1, h4⟩, fun ⟨⟨h2, h3⟩, h1, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩
theorem ValidMoveSeq1To3.totalLen_eq {Φ Ψ : IntTupleState} {ms : List StateMove}
    (h : ValidMoveSeq1To3 Φ ms Ψ) : Ψ.totalLen = Φ.totalLen := h.validMoveSeq.totalLen_eq

/-! ### 2. Subsection 3.1: Permanence, Dominance, and Increasing-Decreasing Laws -/

namespace StateMove

/-- **Permanence law (single step).** Any admissible move preserves `SameTuple`. -/
theorem sameTuple_apply_of_isAdmissible {M : StateMove} {Φ : IntTupleState} {i j : ℕ}
    (hM : M.IsAdmissible Φ) (hij : Φ.SameTuple i j) : (M.apply Φ).SameTuple i j := by
  cases M with
  | type1 d => exact (sameTuple_apply_type1_iff hM).mpr ⟨hij.left_lt, hij.right_lt, Or.inl hij⟩
  | type2 _ | type3 _ _ | type4 _ _ | type5 _ _ | type6 _ _ =>
    exact (sameTuple_apply_of_not_isType1 id Φ i j).mpr hij

private theorem isDominantPos_of_pair {Φ : IntTupleState} {i j k : ℕ} {δ : ℤ}
    (hij : i ≠ j) (hst_ij : Φ.SameTuple i j) (hi_dom : Φ.IsDominantPos i) (hδ : δ = -1 ∨ δ = 1)
    (hk' : ((Φ.setEntry i (Φ.entry i + 1)).setEntry j (Φ.entry j + δ)).IsDominantPos k) :
    Φ.IsDominantPos k := by
  set Ψ := (Φ.setEntry i (Φ.entry i + 1)).setEntry j (Φ.entry j + δ)
  have hk : k < Φ.totalLen := by simpa [Ψ] using hk'.lt
  have hent := entry_setEntry_pair hst_ij.left_lt hst_ij.right_lt hij
    (Φ.entry i + 1) (Φ.entry j + δ)
  by_cases hki : k = i
  · exact hki ▸ hi_dom
  · by_cases hkj : k = j
    · subst hkj
      have h1 := hk'.abs_le (by simpa [Ψ] using hst_ij.symm)
      rw [hent, hent] at h1; simp only [↓reduceIte, hki] at h1
      have := hi_dom.le hst_ij; have := hi_dom.nonneg
      have : Φ.entry i + 1 ≤ |Φ.entry i + 1| := le_abs_self _
      have heq : Φ.entry k = Φ.entry i := by rcases hδ with rfl | rfl <;> omega
      rw [IntTupleState.isDominantPos_iff]
      exact ⟨hk, fun x hx ↦ heq ▸ hi_dom.abs_le (hst_ij.trans hx)⟩
    · rw [IntTupleState.isDominantPos_iff]; refine ⟨hk, fun x hx ↦ ?_⟩
      have hk_ent : Ψ.entry k = Φ.entry k := by rw [hent]; simp [hki, hkj]
      have hnot_ki : ¬ Φ.SameTuple k i := fun hki_tup ↦ by
        have h1 := hk'.abs_le (by simpa [Ψ] using hki_tup)
        rw [hent, hk_ent] at h1; simp only [↓reduceIte] at h1
        have := hi_dom.le hki_tup.symm; have := hi_dom.nonneg
        have : Φ.entry i + 1 ≤ |Φ.entry i + 1| := le_abs_self _; omega
      have hnot_kj : ¬ Φ.SameTuple k j := fun hkj' ↦ hnot_ki (hkj'.trans hst_ij.symm)
      have hxi : x ≠ i := fun h ↦ hnot_ki (h ▸ hx)
      have hxj : x ≠ j := fun h ↦ hnot_kj (h ▸ hx)
      have h1 := hk'.abs_le (by simpa [Ψ] using hx)
      rw [hent, hk_ent] at h1; simpa [hxi, hxj] using h1

/-- **Dominance law (single step).** Valid moves cannot create newly dominant positions. -/
theorem isDominantPos_of_isValid {M : StateMove} {Φ : IntTupleState} {k : ℕ}
    (hV : M.IsValid Φ) (hk' : (M.apply Φ).IsDominantPos k) : Φ.IsDominantPos k := by
  have hk : k < Φ.totalLen := by simpa using hk'.lt
  rcases isValid_cases hV with
    ⟨d, rfl, _⟩ | ⟨i, rfl, hi_dom⟩ | ⟨i, j, happ, hij, hst, hi_dom⟩ |
      ⟨i, j, happ, hij, hst, hi_dom⟩
  · rw [IntTupleState.isDominantPos_iff]
    exact ⟨hk, fun x hx ↦ by
      simpa using hk'.abs_le (sameTuple_apply_of_isAdmissible hV.isAdmissible hx)⟩
  · by_cases hki : k = i
    · exact hki ▸ hi_dom
    · rw [IntTupleState.isDominantPos_iff]; refine ⟨hk, fun x hx ↦ ?_⟩
      have hk_ent := entry_apply_type2_of_ne Φ hki
      have hst2 (x : ℕ) : ((type2 i).apply Φ).SameTuple k x ↔ Φ.SameTuple k x :=
        sameTuple_apply_of_not_isType1 (by simp) Φ k x
      have hnot_ki : ¬ Φ.SameTuple k i := fun hki_tup ↦ by
        have h1 := hk'.abs_le ((hst2 i).mpr hki_tup)
        rw [entry_apply_type2_self hi_dom.lt, hk_ent] at h1
        have := hi_dom.le hki_tup.symm; have := hi_dom.nonneg
        have : Φ.entry i + 1 ≤ |Φ.entry i + 1| := le_abs_self _; omega
      have h1 := hk'.abs_le ((hst2 x).mpr hx)
      rwa [entry_apply_type2_of_ne Φ (fun h : x = i ↦ hnot_ki (h ▸ hx)), hk_ent] at h1
  · rw [happ, apply_type3_eq_setEntry hst.left_lt hst.right_lt hij] at hk'
    exact isDominantPos_of_pair hij hst hi_dom (Or.inl rfl) (by simpa [sub_eq_add_neg] using hk')
  · rw [happ, apply_type5_eq_setEntry hst.left_lt hst.right_lt hij] at hk'
    exact isDominantPos_of_pair hij hst hi_dom (Or.inr rfl) hk'

/-- Contrapositive dominance law (single step): a non-dominant position remains non-dominant after
any valid move. -/
theorem not_isDominantPos_apply_of_isValid {M : StateMove} {Φ : IntTupleState} {k : ℕ}
    (hV : M.IsValid Φ) (hk : ¬ Φ.IsDominantPos k) : ¬ (M.apply Φ).IsDominantPos k :=
  fun hk' ↦ hk (isDominantPos_of_isValid hV hk')

/-- **Increasing-decreasing law (positive entries, single step).** Valid moves of types 1, 2, 3, or
6 never decrease strictly positive entries. -/
theorem entry_le_apply_of_pos {M : StateMove} {Φ : IntTupleState} {x : ℕ}
    (hM : M.isType1236) (hV : M.IsValid Φ) (hx : 0 < Φ.entry x) :
    Φ.entry x ≤ (M.apply Φ).entry x := by
  cases M with
  | type1 d => simp
  | type2 i =>
    by_cases hxi : x = i
    · subst hxi; rw [entry_apply_type2_self hV.lt]; omega
    · rw [entry_apply_type2_of_ne Φ hxi]
  | type3 i j =>
    rcases hV with ⟨hij, hst, _, hj0⟩; rw [entry_apply_type3 hst.left_lt hst.right_lt hij]
    have hxj : x ≠ j := fun h ↦ by subst h; omega
    by_cases hxi : x = i <;> simp [hxi, hxj]
  | type4 _ _ | type5 _ _ => exact absurd hM id
  | type6 i j =>
    rcases hV with ⟨hij, hst, _, _⟩
    rw [entry_apply_type6 hst.left_lt hst.right_lt hij]
    by_cases hxi : x = i
    · simp [hxi]
    · by_cases hxj : x = j
      · subst hxj; simp [hxi]
      · simp [hxi, hxj]

/-- **Increasing-decreasing law (negative entries, single step).** Valid moves of types 1, 2, 3, or
6 never increase strictly negative entries. -/
theorem apply_entry_le_of_neg {M : StateMove} {Φ : IntTupleState} {x : ℕ}
    (hM : M.isType1236) (hV : M.IsValid Φ) (hx : Φ.entry x < 0) :
    (M.apply Φ).entry x ≤ Φ.entry x := by
  cases M with
  | type1 d => simp
  | type2 i => have := hV.nonneg; rw [entry_apply_type2_of_ne Φ (fun h ↦ by subst h; omega)]
  | type3 i j =>
    rcases hV with ⟨hij, hst, hi_dom, _⟩
    have := hi_dom.nonneg; have hxi : x ≠ i := fun h ↦ by subst h; omega
    rw [entry_apply_type3 hst.left_lt hst.right_lt hij]
    by_cases hxj : x = j
    · subst hxj; simp [hxi]
    · simp [hxi, hxj]
  | type4 _ _ | type5 _ _ => exact absurd hM id
  | type6 i j =>
    rcases hV with ⟨hij, hst, hi_dom, _⟩; have := hi_dom.nonneg
    rw [entry_apply_type6 hst.left_lt hst.right_lt hij]
    simp [show x ≠ i from fun h ↦ by subst h; omega, show x ≠ j from fun h ↦ by subst h; omega]

theorem entry_le_apply_of_isType1To3_of_ne_type3 {M : StateMove} {Φ : IntTupleState} {j : ℕ}
    (hM : M.isType1To3) (hV : M.IsValid Φ) (hne : ∀ g, M ≠ type3 g j) :
    Φ.entry j ≤ (M.apply Φ).entry j := by
  cases M with
  | type1 d => simp
  | type2 i =>
    by_cases hji : j = i
    · subst hji; rw [entry_apply_type2_self hV.lt]; omega
    · rw [entry_apply_type2_of_ne Φ hji]
  | type3 g k =>
    rcases hV with ⟨hgk, hst, _, _⟩; have hjk : j ≠ k := fun h ↦ hne g (h ▸ rfl)
    rw [entry_apply_type3 hst.left_lt hst.right_lt hgk]
    by_cases hjg : j = g <;> simp [hjg, hjk]
  | type4 _ _ | type5 _ _ | type6 _ _ => exact absurd hM id

end StateMove

/-- **Permanence law (move sequences).** Admissible move sequences preserve `SameTuple`. -/
theorem sameTuple_applyMoves_of_admissibleMoveSeq {Φ Ψ : IntTupleState} {ms : List StateMove}
    {i j : ℕ} (hms : AdmissibleMoveSeq Φ ms Ψ) (hij : Φ.SameTuple i j) : Ψ.SameTuple i j := by
  induction ms generalizing Φ with
  | nil => cases hms; exact hij
  | cons M ms ih => exact ih hms.2 (StateMove.sameTuple_apply_of_isAdmissible hms.1 hij)

/-- **Dominance law (move sequences).** Any position dominant at the end of a valid move sequence
was dominant at the start. -/
theorem isDominantPos_of_validMoveSeq {Φ Ψ : IntTupleState} {ms : List StateMove} {k : ℕ}
    (hms : ValidMoveSeq Φ ms Ψ) (hk : Ψ.IsDominantPos k) : Φ.IsDominantPos k := by
  induction ms generalizing Φ with
  | nil => cases hms; exact hk
  | cons M ms ih => exact StateMove.isDominantPos_of_isValid hms.1 (ih hms.2)

/-- Contrapositive dominance law (move sequences): a non-dominant position cannot become dominant
along a valid move sequence. -/
theorem not_isDominantPos_of_validMoveSeq {Φ Ψ : IntTupleState} {ms : List StateMove} {k : ℕ}
    (hms : ValidMoveSeq Φ ms Ψ) (hk : ¬ Φ.IsDominantPos k) : ¬ Ψ.IsDominantPos k :=
  fun hk' ↦ hk (isDominantPos_of_validMoveSeq hms hk')

/-- **Increasing-decreasing law (positive entries, move sequences).** -/
theorem entry_le_of_validMoveSeq_of_pos {Φ Ψ : IntTupleState} {ms : List StateMove} {x : ℕ}
    (hms : ValidMoveSeq Φ ms Ψ) (htypes : ∀ M ∈ ms, M.isType1236) (hx : 0 < Φ.entry x) :
    Φ.entry x ≤ Ψ.entry x := by
  induction ms generalizing Φ with
  | nil => cases hms; exact le_rfl
  | cons M ms ih =>
    have h1 := StateMove.entry_le_apply_of_pos (htypes M List.mem_cons_self) hms.1 hx
    exact h1.trans
      (ih hms.2 (fun N hN ↦ htypes N (List.mem_cons_of_mem M hN)) (lt_of_lt_of_le hx h1))

/-- **Increasing-decreasing law (negative entries, move sequences).** -/
theorem entry_le_of_validMoveSeq_of_neg {Φ Ψ : IntTupleState} {ms : List StateMove} {x : ℕ}
    (hms : ValidMoveSeq Φ ms Ψ) (htypes : ∀ M ∈ ms, M.isType1236) (hx : Φ.entry x < 0) :
    Ψ.entry x ≤ Φ.entry x := by
  induction ms generalizing Φ with
  | nil => cases hms; exact le_rfl
  | cons M ms ih =>
    have h1 := StateMove.apply_entry_le_of_neg (htypes M List.mem_cons_self) hms.1 hx
    exact (ih hms.2 (fun N hN ↦ htypes N (List.mem_cons_of_mem M hN))
      (lt_of_le_of_lt h1 hx)).trans h1

/-- If a valid sequence of moves of types 1–3 from `initialState n` ends with a nonnegative entry
at `j`, then no move of the form `StateMove.type3 g j` occurs in `ms`. -/
theorem type3_not_mem_of_nonneg_entry_of_validMoveSeq1To3_initialState
    {ms : List StateMove} {n j : ℕ} {Φ : IntTupleState}
    (hms : ValidMoveSeq1To3 (initialState n) ms Φ) (hj : 0 ≤ Φ.entry j) (g : ℕ) :
    StateMove.type3 g j ∉ ms := by
  intro hmem; obtain ⟨ms₁, ms₂, rfl⟩ := List.append_of_mem hmem
  rw [validMoveSeq1To3_append] at hms; simp only [validMoveSeq1To3_cons] at hms
  rcases hms with ⟨_, _, ⟨hgj, hst, _, hj0⟩, hms₂⟩
  set Ψ := applyMoves ms₁ (initialState n)
  have hneg : ((StateMove.type3 g j).apply Ψ).entry j < 0 := by
    rw [StateMove.entry_apply_type3 hst.left_lt hst.right_lt hgj]; simp [hgj.symm]; omega
  have hle := entry_le_of_validMoveSeq_of_neg hms₂.validMoveSeq
    (fun M hM ↦ ((validMoveSeq1To3_iff.mp hms₂).2 M hM).isType1236) hneg
  omega

private theorem list_exists_last_change {α β : Type*} (f : List α → β) :
    ∀ (l : List α), f [] ≠ f l →
      ∃ l₁ x l₂, l = l₁ ++ [x] ++ l₂ ∧ f l₁ ≠ f (l₁ ++ [x]) ∧
        ∀ pfx sfx, l₂ = pfx ++ sfx → f (l₁ ++ [x] ++ pfx) = f l := by
  classical
  intro l; rw [← List.reverse_reverse l]; induction l.reverse with
  | nil => intro h; exact absurd rfl h
  | cons x rev ih =>
    simp only [List.reverse_cons]; intro hne
    by_cases hlast : f rev.reverse = f (rev.reverse ++ [x])
    · obtain ⟨l₁, y, l₂, hEq, hchg, hconst⟩ := ih (fun h0 ↦ hne (h0.trans hlast))
      refine ⟨l₁, y, l₂ ++ [x], by simp [hEq], hchg, fun pfx sfx hsp ↦ ?_⟩
      rcases List.append_eq_append_iff.mp hsp with ⟨c, rfl, hc⟩ | ⟨c, hl₂, _⟩
      · rcases c with _ | ⟨z, zs⟩
        · simpa using (hconst l₂ [] (by simp)).trans hlast
        · simp only [List.cons_append, List.cons.injEq] at hc
          have hzs : zs = [] := (List.append_eq_nil_iff.mp hc.2.symm).1
          subst hzs; obtain ⟨rfl, _⟩ := hc; simp [← List.append_assoc, ← hEq]
      · subst hl₂; exact (hconst pfx c rfl).trans hlast
    · refine ⟨rev.reverse, x, [], by simp, hlast, fun pfx sfx hpfx ↦ ?_⟩
      have : pfx = [] := (List.append_eq_nil_iff.mp hpfx.symm).1; subst this; simp

/-- Trajectory decomposition for a strictly positive final entry along a valid sequence of moves of
types 1–3 from `initialState n`. -/
theorem exists_decomp_pos_entry_of_validMoveSeq1To3_initialState
    {ms : List StateMove} {n j : ℕ} {Φ : IntTupleState}
    (hms : ValidMoveSeq1To3 (initialState n) ms Φ) (hj : 0 < Φ.entry j) :
    (∀ pfx sfx, ms = pfx ++ sfx → 0 ≤ (applyMoves pfx (initialState n)).entry j) ∧
    ∃ ms₁ M ms₂, ms = ms₁ ++ [M] ++ ms₂ ∧
      (M = StateMove.type2 j ∨ ∃ g, M = StateMove.type3 j g) ∧
      (applyMoves ms₁ (initialState n)).entry j + 1 =
        (applyMoves (ms₁ ++ [M]) (initialState n)).entry j ∧
      (∀ pfx sfx, ms₂ = pfx ++ sfx →
        (applyMoves (ms₁ ++ [M] ++ pfx) (initialState n)).entry j = Φ.entry j) := by
  have hno3 := type3_not_mem_of_nonneg_entry_of_validMoveSeq1To3_initialState hms (le_of_lt hj)
  have hall_nonneg : ∀ pfx sfx, ms = pfx ++ sfx →
      0 ≤ (applyMoves pfx (initialState n)).entry j := by
    intro pfx sfx hEq; subst hEq; rw [validMoveSeq1To3_append] at hms
    have hmono : ∀ {b : List StateMove} {Θ Ψ : IntTupleState}, ValidMoveSeq1To3 Θ b Ψ →
        (∀ g, StateMove.type3 g j ∉ b) → Θ.entry j ≤ Ψ.entry j := by
      intro b Θ Ψ hb hnb; induction b generalizing Θ with
      | nil => cases hb; exact le_rfl
      | cons M b ih =>
        exact (StateMove.entry_le_apply_of_isType1To3_of_ne_type3 hb.1 hb.2.1
          (fun g hE ↦ hnb g (hE ▸ List.mem_cons_self))).trans
          (ih hb.2.2 (fun g hm ↦ hnb g (List.mem_cons_of_mem M hm)))
    have h0 := initialState_entry n j
    have := hmono hms.1 (fun g hm ↦ hno3 g (List.mem_append_left _ hm)); omega
  refine ⟨hall_nonneg, ?_⟩
  have hlen : (applyMoves ms (initialState n)).entry j = Φ.entry j := by rw [hms.applyMoves_eq]
  obtain ⟨ms₁, M, ms₂, hEq, hchg, hconst⟩ :=
    list_exists_last_change (fun l ↦ (applyMoves l (initialState n)).entry j) ms
      (by simp; omega)
  have hms' := hms; rw [hEq, validMoveSeq1To3_append, validMoveSeq1To3_append] at hms'
  simp only [validMoveSeq1To3_cons] at hms'; rcases hms' with ⟨⟨_, hM13, hMV, _⟩, _⟩
  simp only [applyMoves_append, applyMoves_cons, applyMoves_nil] at hchg
  set Ψ := applyMoves ms₁ (initialState n)
  have hboth : (M = StateMove.type2 j ∨ ∃ g, M = StateMove.type3 j g) ∧
      Ψ.entry j + 1 = (M.apply Ψ).entry j := by
    cases M with
    | type1 d => simp at hchg
    | type2 i =>
      by_cases hij : j = i
      · subst hij; exact ⟨Or.inl rfl, (StateMove.entry_apply_type2_self hMV.lt).symm⟩
      · exact absurd (StateMove.entry_apply_type2_of_ne Ψ hij).symm hchg
    | type3 i g =>
      rcases hMV with ⟨hig, hst, _, _⟩
      have hjg : j ≠ g := fun h ↦ hno3 i (by subst h; rw [hEq]; simp)
      by_cases hij : j = i
      · subst hij; refine ⟨Or.inr ⟨g, rfl⟩, ?_⟩
        rw [StateMove.entry_apply_type3 hst.left_lt hst.right_lt hig]; simp
      · rw [StateMove.entry_apply_type3 hst.left_lt hst.right_lt hig] at hchg
        simp [hij, hjg] at hchg
    | type4 _ _ | type5 _ _ | type6 _ _ => exact absurd hM13 id
  exact ⟨ms₁, M, ms₂, hEq, hboth.1, by simpa [Ψ] using hboth.2,
    fun pfx sfx hsfx ↦ (hconst pfx sfx hsfx).trans hlen⟩

/-- Trajectory decomposition for a strictly negative final entry along a valid sequence of moves of
types 1–3 from `initialState n`. -/
theorem exists_decomp_neg_entry_of_validMoveSeq1To3_initialState
    {ms : List StateMove} {n j : ℕ} {Φ : IntTupleState}
    (hms : ValidMoveSeq1To3 (initialState n) ms Φ) (hj : Φ.entry j < 0) :
    (∀ pfx sfx, ms = pfx ++ sfx → (applyMoves pfx (initialState n)).entry j ≤ 0) ∧
    ∃ ms₁ g ms₂, ms = ms₁ ++ [StateMove.type3 g j] ++ ms₂ ∧
      (applyMoves ms₁ (initialState n)).entry j - 1 =
        (applyMoves (ms₁ ++ [StateMove.type3 g j]) (initialState n)).entry j ∧
      (applyMoves (ms₁ ++ [StateMove.type3 g j]) (initialState n)).entry j ≤ -1 ∧
      (∀ pfx sfx, ms₂ = pfx ++ sfx →
        (applyMoves (ms₁ ++ [StateMove.type3 g j] ++ pfx) (initialState n)).entry j =
          Φ.entry j) := by
  have hall_nonpos : ∀ pfx sfx, ms = pfx ++ sfx →
      (applyMoves pfx (initialState n)).entry j ≤ 0 := by
    intro pfx sfx hEq; subst hEq; by_contra hpos; push Not at hpos
    rw [validMoveSeq1To3_append] at hms
    have := entry_le_of_validMoveSeq_of_pos hms.2.validMoveSeq
      (fun M hM ↦ ((validMoveSeq1To3_iff.mp hms.2).2 M hM).isType1236) hpos
    omega
  refine ⟨hall_nonpos, ?_⟩
  have hlen : (applyMoves ms (initialState n)).entry j = Φ.entry j := by rw [hms.applyMoves_eq]
  obtain ⟨ms₁, M, ms₂, hEq, hchg, hconst⟩ :=
    list_exists_last_change (fun l ↦ (applyMoves l (initialState n)).entry j) ms
      (by simp; omega)
  have hms' := hms; rw [hEq, validMoveSeq1To3_append, validMoveSeq1To3_append] at hms'
  simp only [validMoveSeq1To3_cons] at hms'
  rcases hms' with ⟨⟨_, hM13, hMV, _⟩, _⟩; have hΨ1_le := hall_nonpos (ms₁ ++ [M]) ms₂ hEq
  simp only [applyMoves_append, applyMoves_cons, applyMoves_nil] at hchg hΨ1_le
  set Ψ := applyMoves ms₁ (initialState n)
  cases M with
  | type1 d => simp at hchg
  | type2 i =>
    by_cases hij : j = i
    · subst hij; have := hMV.nonneg; have := StateMove.entry_apply_type2_self hMV.lt; omega
    · exact absurd (StateMove.entry_apply_type2_of_ne Ψ hij).symm hchg
  | type3 g k =>
    rcases hMV with ⟨hgk, hst, hg_dom, _⟩
    by_cases hjk : j = k
    · subst hjk
      have hdec : ((StateMove.type3 g j).apply Ψ).entry j = Ψ.entry j - 1 := by
        rw [StateMove.entry_apply_type3 hst.left_lt hst.right_lt hgk]; simp [hgk.symm]
      exact ⟨ms₁, g, ms₂, hEq, by simp [Ψ, hdec], by simp [Ψ, hdec]; omega,
        fun pfx sfx hsfx ↦ (hconst pfx sfx hsfx).trans hlen⟩
    · by_cases hjg : j = g
      · subst hjg; have := hg_dom.nonneg
        rw [StateMove.entry_apply_type3 hst.left_lt hst.right_lt hgk] at hΨ1_le
        simp only [↓reduceIte] at hΨ1_le; omega
      · rw [StateMove.entry_apply_type3 hst.left_lt hst.right_lt hgk] at hchg
        simp [hjg, hjk] at hchg
  | type4 _ _ | type5 _ _ | type6 _ _ => exact absurd hM13 id

/-! ### 3. Section 4: $C^*_{\mathbb{Z},6}$- and $C^*_{\mathbb{Z},3}$-Realizability and Benchmark -/

/-- A list `l : List ℤ` is $C^*_{\mathbb{Z},6}$-realizable (Definition 15) if `(l)` can be reached
from `initialState l.length` by valid moves of types 1–6. -/
def IsCStarZ6RealizableList (l : List ℤ) : Prop :=
  ∃ ms : List StateMove, ValidMoveSeq (initialState l.length) ms (singleTupleState l)
theorem isCStarZ6RealizableList_def (l : List ℤ) :
    IsCStarZ6RealizableList l ↔
      ∃ ms : List StateMove, ValidMoveSeq (initialState l.length) ms (singleTupleState l) := by
  rfl
/-- A list `l : List ℤ` is $C^*_{\mathbb{Z},3}$-realizable (Definition 15) if `(l)` can be reached
from `initialState l.length` by valid moves of types 1–3. -/
def IsCStarZ3RealizableList (l : List ℤ) : Prop :=
  ∃ ms : List StateMove, ValidMoveSeq1To3 (initialState l.length) ms (singleTupleState l)
theorem isCStarZ3RealizableList_def (l : List ℤ) :
    IsCStarZ3RealizableList l ↔
      ∃ ms : List StateMove,
        ValidMoveSeq1To3 (initialState l.length) ms (singleTupleState l) := by
  rfl
/-- An integer $n$-tuple `v : Fin n → ℤ` is $C^*_{\mathbb{Z},6}$-realizable if `List.ofFn v` is. -/
def IsCStarZ6Realizable {n : ℕ} (v : Fin n → ℤ) : Prop := IsCStarZ6RealizableList (List.ofFn v)
theorem isCStarZ6Realizable_def {n : ℕ} (v : Fin n → ℤ) :
    IsCStarZ6Realizable v ↔ IsCStarZ6RealizableList (List.ofFn v) := by rfl
/-- An integer $n$-tuple `v : Fin n → ℤ` is $C^*_{\mathbb{Z},3}$-realizable if `List.ofFn v` is. -/
def IsCStarZ3Realizable {n : ℕ} (v : Fin n → ℤ) : Prop := IsCStarZ3RealizableList (List.ofFn v)
theorem isCStarZ3Realizable_def {n : ℕ} (v : Fin n → ℤ) :
    IsCStarZ3Realizable v ↔ IsCStarZ3RealizableList (List.ofFn v) := by rfl
@[simp] theorem not_isCStarZ6RealizableList_nil : ¬ IsCStarZ6RealizableList [] := by
  rintro ⟨ms, hms⟩; have hle := hms.numTuples_le; simp at hle
@[simp] theorem not_isCStarZ3RealizableList_nil : ¬ IsCStarZ3RealizableList [] := by
  rintro ⟨ms, hms⟩; exact not_isCStarZ6RealizableList_nil ⟨ms, hms.validMoveSeq⟩
/-- $C^*_{\mathbb{Z},3}$-realizability implies $C^*_{\mathbb{Z},6}$-realizability for lists. -/
theorem IsCStarZ3RealizableList.isCStarZ6RealizableList {l : List ℤ}
    (h : IsCStarZ3RealizableList l) : IsCStarZ6RealizableList l := by
  obtain ⟨ms, hms⟩ := h; exact ⟨ms, hms.validMoveSeq⟩
/-- $C^*_{\mathbb{Z},3}$-realizability implies $C^*_{\mathbb{Z},6}$-realizability for $n$-tuples. -/
theorem IsCStarZ3Realizable.isCStarZ6Realizable {n : ℕ} {v : Fin n → ℤ}
    (h : IsCStarZ3Realizable v) : IsCStarZ6Realizable v :=
  IsCStarZ3RealizableList.isCStarZ6RealizableList h
theorem ne_nil_of_isCStarZ6RealizableList {l : List ℤ} (h : IsCStarZ6RealizableList l) :
    l ≠ [] := by rintro rfl; exact not_isCStarZ6RealizableList_nil h
theorem ne_nil_of_isCStarZ3RealizableList {l : List ℤ} (h : IsCStarZ3RealizableList l) :
    l ≠ [] := ne_nil_of_isCStarZ6RealizableList h.isCStarZ6RealizableList

private theorem list_sum_set {l : List ℤ} {k : ℕ} (hk : k < l.length) (v : ℤ) :
    (l.set k v).sum = l.sum - l[k] + v := by
  induction l generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    cases k with
    | zero => simp; omega
    | succ k =>
      simp only [List.length_cons] at hk
      simp only [List.set_cons_succ, List.sum_cons, List.getElem_cons_succ,
        ih (k := k) (by omega)]; omega

/-- Every valid move preserves nonnegativity of component-tuple sums. -/
theorem tuple_sum_nonneg_of_isValid {M : StateMove} {Φ : IntTupleState}
    (hV : M.IsValid Φ) (hΦ : ∀ t ∈ Φ.tuples, 0 ≤ t.sum) :
    ∀ t ∈ (M.apply Φ).tuples, 0 ≤ t.sum := by
  have hpair {i j : ℕ} {δ : ℤ} (hij : i ≠ j) (hst : Φ.SameTuple i j) (hδ : 0 ≤ 1 + δ) :
      ∀ t ∈ ((Φ.setEntry i (Φ.entry i + 1)).setEntry j (Φ.entry j + δ)).tuples, 0 ≤ t.sum := by
    let Φ₁ := Φ.setEntry i (Φ.entry i + 1)
    intro t ht; obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem ht
    have hm1 : m < Φ₁.tuples.length := by
      rwa [← IntTupleState.numTuples_def, IntTupleState.numTuples_setEntry,
        IntTupleState.numTuples_def] at hm
    have hm0 : m < Φ.tuples.length := by
      rwa [← IntTupleState.numTuples_def, IntTupleState.numTuples_setEntry,
        IntTupleState.numTuples_def] at hm1
    have hj1 : j < Φ₁.totalLen := by simpa [Φ₁] using hst.right_lt
    rw [IntTupleState.sum_tuple_setEntry hj1 _ hm1,
      IntTupleState.sum_tuple_setEntry hst.left_lt _ hm0]
    have hent_j : Φ₁.entry j = Φ.entry j := IntTupleState.entry_setEntry_of_ne Φ _ hij.symm
    have htup_j : Φ₁.tupleIdx j = Φ.tupleIdx i := by simp [Φ₁, ← hst.tupleIdx_eq]
    have h0 := hΦ _ (List.getElem_mem hm0); rw [hent_j, htup_j]; split_ifs <;> omega
  rcases StateMove.isValid_cases hV with
    ⟨d, rfl, hd⟩ | ⟨i, rfl, hi_dom⟩ | ⟨i, j, happ, hij, hst, _⟩ | ⟨i, j, happ, hij, hst, _⟩
  · intro t ht; rw [StateMove.tuples_apply_type1_of_lt hd] at ht
    simp only [List.mem_append, List.mem_singleton] at ht
    rcases ht with ((ht | rfl) | ht)
    · exact hΦ _ (List.mem_of_mem_take ht)
    · rw [List.sum_append]
      exact add_nonneg (hΦ _ (List.getElem_mem _)) (hΦ _ (List.getElem_mem _))
    · exact hΦ _ (List.mem_of_mem_drop ht)
  · rw [StateMove.apply_type2_eq_setEntry hi_dom.lt]
    intro t ht; obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem ht
    have hm0 : m < Φ.tuples.length := by
      rwa [← IntTupleState.numTuples_def, IntTupleState.numTuples_setEntry,
        IntTupleState.numTuples_def] at hm
    have h0 := hΦ _ (List.getElem_mem hm0)
    rw [IntTupleState.sum_tuple_setEntry hi_dom.lt (Φ.entry i + 1) hm0]; split_ifs <;> omega
  · rw [happ, StateMove.apply_type3_eq_setEntry hst.left_lt hst.right_lt hij]
    simpa [sub_eq_add_neg] using hpair hij hst (by omega)
  · rw [happ, StateMove.apply_type5_eq_setEntry hst.left_lt hst.right_lt hij]
    exact hpair hij hst (by omega)

theorem tuple_sum_nonneg_of_validMoveSeq {Φ Ψ : IntTupleState} {ms : List StateMove}
    (hms : ValidMoveSeq Φ ms Ψ) (hΦ : ∀ t ∈ Φ.tuples, 0 ≤ t.sum) :
    ∀ t ∈ Ψ.tuples, 0 ≤ t.sum := by
  induction ms generalizing Φ with
  | nil => cases hms; exact hΦ
  | cons M ms ih => exact ih hms.2 (tuple_sum_nonneg_of_isValid hms.1 hΦ)
/-- Every component tuple of a state reached from `initialState n` via valid moves has nonnegative
sum. -/
theorem tuple_sum_nonneg_of_validMoveSeq_initialState {ms : List StateMove} {n : ℕ}
    {Ψ : IntTupleState} (hms : ValidMoveSeq (initialState n) ms Ψ) {t : List ℤ}
    (ht : t ∈ Ψ.tuples) : 0 ≤ t.sum := by
  refine tuple_sum_nonneg_of_validMoveSeq hms (fun u hu ↦ ?_) t ht
  rw [initialState_tuples, List.mem_replicate] at hu; rcases hu with ⟨_, rfl⟩; simp
/-- Every $C^*_{\mathbb{Z},6}$-realizable list has nonnegative sum. -/
theorem sum_nonneg_of_isCStarZ6RealizableList {l : List ℤ}
    (h : IsCStarZ6RealizableList l) : 0 ≤ l.sum := by
  obtain ⟨ms, hms⟩ := h; exact tuple_sum_nonneg_of_validMoveSeq_initialState hms (by simp)
/-- Every $C^*_{\mathbb{Z},6}$-realizable $n$-tuple has nonnegative sum. -/
theorem sum_nonneg_of_isCStarZ6Realizable {n : ℕ} {v : Fin n → ℤ}
    (h : IsCStarZ6Realizable v) : 0 ≤ ∑ i : Fin n, v i := by
  have hs := sum_nonneg_of_isCStarZ6RealizableList h; simpa [List.sum_ofFn] using hs

private theorem flatten_sum_pair {Φ : IntTupleState} {i j : ℕ} (hi : i < Φ.totalLen)
    (hj : j < Φ.totalLen) (hij : i ≠ j) (δ : ℤ) :
    ((Φ.flatten.set i (Φ.entry i + 1)).set j (Φ.entry j + δ)).sum = Φ.flatten.sum + 1 + δ := by
  rw [list_sum_set (by simpa [← IntTupleState.totalLen_def] using hj),
    list_sum_set (by simpa [← IntTupleState.totalLen_def] using hi)]
  simp only [List.getElem_set, hij, ↓reduceIte, IntTupleState.entry_eq_getElem hi,
    IntTupleState.entry_eq_getElem hj]; omega
private theorem flatten_sum_le_of_validMoveSeq {Φ Ψ : IntTupleState} {ms : List StateMove}
    (hms : ValidMoveSeq Φ ms Ψ) : Φ.flatten.sum ≤ Ψ.flatten.sum := by
  induction ms generalizing Φ with
  | nil => cases hms; exact le_rfl
  | cons M ms ih =>
    have h1 : Φ.flatten.sum ≤ (M.apply Φ).flatten.sum := by
      rcases StateMove.isValid_cases hms.1 with
        ⟨d, rfl, _⟩ | ⟨i, rfl, hi_dom⟩ | ⟨i, j, happ, hij, hst, _⟩ | ⟨i, j, happ, hij, hst, _⟩
      · simp
      · rw [StateMove.flatten_apply_type2 hi_dom.lt, list_sum_set hi_dom.lt,
          IntTupleState.entry_eq_getElem hi_dom.lt]; omega
      · rw [happ, StateMove.flatten_apply_type3 hst.left_lt hst.right_lt hij]
        have := flatten_sum_pair hst.left_lt hst.right_lt hij (-1)
        simp only [sub_eq_add_neg] at this ⊢; omega
      · rw [happ, StateMove.flatten_apply_type5 hst.left_lt hst.right_lt hij,
          flatten_sum_pair hst.left_lt hst.right_lt hij 1]; omega
    exact h1.trans (ih hms.2)
/-- Section 4 benchmark: `(1, -1, 1, -1)` is $C^*_{\mathbb{Z},3}$-realizable. -/
theorem isCStarZ3RealizableList_one_neg_one_one_neg_one :
    IsCStarZ3RealizableList [1, -1, 1, -1] :=
  ⟨[StateMove.type1 0, StateMove.type3 0 1, StateMove.type1 1,
    StateMove.type3 2 3, StateMove.type1 0], by decide⟩
/-- Section 4 benchmark: `(1, -1, 1, -1)` is $C^*_{\mathbb{Z},6}$-realizable. -/
theorem isCStarZ6RealizableList_one_neg_one_one_neg_one :
    IsCStarZ6RealizableList [1, -1, 1, -1] :=
  isCStarZ3RealizableList_one_neg_one_one_neg_one.isCStarZ6RealizableList

/-- Section 4 benchmark: `(1, 1, -1, -1)` is NOT $C^*_{\mathbb{Z},6}$-realizable. -/
theorem not_isCStarZ6RealizableList_one_one_neg_one_neg_one :
    ¬ IsCStarZ6RealizableList [1, 1, -1, -1] := by
  rintro ⟨ms, hms⟩
  rw [show ([1, 1, -1, -1] : List ℤ).length = 4 from rfl] at hms
  rcases ms.eq_nil_or_concat with rfl | ⟨init, M, rfl⟩
  · simp only [validMoveSeq_nil] at hms
    have hnt := congrArg IntTupleState.numTuples hms; simp at hnt
  rw [List.concat_eq_append, validMoveSeq_append] at hms
  simp only [validMoveSeq_cons, validMoveSeq_nil] at hms
  rcases hms with ⟨hinit, hMV, heq⟩
  set Ψ := applyMoves init (initialState 4)
  have hΨ_len : Ψ.totalLen = 4 := by simp [Ψ]
  have hle1 : 0 ≤ Ψ.flatten.sum := by simpa [Ψ] using flatten_sum_le_of_validMoveSeq hinit
  have hap_sum : (M.apply Ψ).flatten.sum = 0 := by rw [heq]; simp
  rcases StateMove.isValid_cases hMV with
    ⟨d, rfl, hd⟩ | ⟨i, rfl, hi_dom⟩ | ⟨i, j, happ, hij, hst, hi_dom⟩ |
      ⟨i, j, happ, hij, hst, _⟩
  · have hnt_app : ((StateMove.type1 d).apply Ψ).numTuples = 1 := by rw [heq]; simp
    have hnt_step : ((StateMove.type1 d).apply Ψ).numTuples = Ψ.numTuples - 1 := by simp [hd]
    have hΨ_nt : Ψ.numTuples = 2 := by omega
    obtain rfl : d = 0 := by omega
    obtain ⟨q, hΨ_in⟩ := hinit.admissibleMoveSeq.exists_inZnp (initialState_inZnp (by decide))
    have ht₂_sum : ∀ u ∈ Ψ.tuples, 0 ≤ u.sum :=
      fun _ hu ↦ tuple_sum_nonneg_of_validMoveSeq_initialState hinit hu
    have hne_nil : ∀ u ∈ Ψ.tuples, u ≠ [] := fun _ hu ↦ hΨ_in.tuples_ne_nil hu
    rcases hΨ_eq : Ψ with ⟨ts⟩
    rw [hΨ_eq] at hΨ_nt ht₂_sum hne_nil heq hd
    have htup_eq : ((StateMove.type1 0).apply ⟨ts⟩).tuples = [[1, 1, -1, -1]] := by rw [heq]; simp
    rw [StateMove.tuples_apply_type1_of_lt hd] at htup_eq
    rcases ts with _ | ⟨t₁, _ | ⟨t₂, _ | _⟩⟩
    · simp at hΨ_nt
    · simp at hΨ_nt
    · have htup_app : t₁ ++ t₂ = [1, 1, -1, -1] := by simpa using htup_eq
      have ht₁_ne : t₁ ≠ [] := hne_nil t₁ (by simp)
      have ht₂_ne : t₂ ≠ [] := hne_nil t₂ (by simp)
      have ht₂_nonneg : 0 ≤ t₂.sum := ht₂_sum t₂ (by simp)
      rcases t₁ with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨e, xs⟩⟩⟩⟩
      · exact ht₁_ne rfl
      · simp only [List.cons_append, List.nil_append, List.cons.injEq] at htup_app
        rcases htup_app with ⟨_, rfl⟩; simp at ht₂_nonneg
      · simp only [List.cons_append, List.nil_append, List.cons.injEq] at htup_app
        rcases htup_app with ⟨_, _, rfl⟩; simp at ht₂_nonneg
      · simp only [List.cons_append, List.nil_append, List.cons.injEq] at htup_app
        rcases htup_app with ⟨_, _, _, rfl⟩; simp at ht₂_nonneg
      · have hlen := congrArg List.length htup_app
        have := List.length_pos_iff.mpr ht₂_ne
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen; omega
    · simp at hΨ_nt
  · rw [StateMove.flatten_apply_type2 hi_dom.lt, list_sum_set hi_dom.lt,
      IntTupleState.entry_eq_getElem hi_dom.lt] at hap_sum; omega
  · rw [happ] at heq
    have hsz : Ψ.sizes = ([1, 1, -1, -1] : List ℤ).length :: [] := by
      simpa using congrArg IntTupleState.sizes heq
    have hi4 : i < 4 := by simpa [hΨ_len] using hst.left_lt
    have hent_eq (k : ℕ) : ((StateMove.type3 i j).apply Ψ).entry k =
        (singleTupleState [1, 1, -1, -1]).entry k := congrArg (fun S ↦ S.entry k) heq
    set r := if i = 0 then 1 else 0; have hr_lt : r < 4 := by dsimp [r]; split_ifs <;> omega
    have hri : r ≠ i := by dsimp [r]; split_ifs <;> omega
    have hr_end : (singleTupleState [1, 1, -1, -1]).entry r = 1 := by
      dsimp [r]; split_ifs <;> decide
    have hi_end : (singleTupleState [1, 1, -1, -1]).entry i ≤ 1 := by
      have hb : ∀ x ∈ List.range 4, (singleTupleState [1, 1, -1, -1]).entry x ≤ 1 := by decide
      exact hb i (List.mem_range.mpr hi4)
    have hi_val := hent_eq i
    rw [StateMove.entry_apply_type3 hst.left_lt hst.right_lt hij] at hi_val
    simp only [↓reduceIte] at hi_val; have hr_val := hent_eq r
    rw [StateMove.entry_apply_type3 hst.left_lt hst.right_lt hij] at hr_val
    simp only [hri, ↓reduceIte, hr_end] at hr_val
    have hdom_r := hi_dom.le ((IntTupleState.sameTuple_of_sizes_eq hsz i r).mpr
      ((sameTuple_singleTupleState_iff (l := [1, 1, -1, -1])).mpr ⟨hi4, hr_lt⟩))
    by_cases hrj : r = j
    · subst hrj; simp only [↓reduceIte] at hr_val; omega
    · simp only [hrj, ↓reduceIte] at hr_val; omega
  · rw [happ, StateMove.flatten_apply_type5 hst.left_lt hst.right_lt hij,
      flatten_sum_pair hst.left_lt hst.right_lt hij 1] at hap_sum; omega

end Papers.arxiv_2401_07857
