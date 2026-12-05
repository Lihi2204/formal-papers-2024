module

public import Mathlib.LinearAlgebra.Matrix.Echelon.Pivot
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import TauCeti.LinearAlgebra.Matrix.Echelon.RowReduce

/-!
# Row-Echelon Compatibility Helpers

Compatibility lemmas bridging Mathlib's `Matrix.IsRowEchelon` / `Matrix.IsReducedRowEchelon` and
`TauCeti.LinearAlgebra.Matrix.Echelon.RowReduce` for `Papers.arxiv_2407_06559`.
-/

@[expose] public section

/-- Prepend a column vector `v` to a matrix `N` at column index `0`. -/
def Matrix.consCol {α : Type*} {m c : ℕ} (v : Fin m → α) (N : Matrix (Fin m) (Fin c) α) :
    Matrix (Fin m) (Fin (c + 1)) α :=
  Matrix.of fun i j ↦ Fin.cases (v i) (N i) j

/-- Column `0` of `Matrix.consCol v N` is `v`. -/
@[simp] theorem Matrix.consCol_zero {α : Type*} {m c : ℕ} (v : Fin m → α)
    (N : Matrix (Fin m) (Fin c) α) (i : Fin m) :
    Matrix.consCol v N i 0 = v i := rfl

/-- Column `j.succ` of `Matrix.consCol v N` is column `j` of `N`. -/
@[simp] theorem Matrix.consCol_succ {α : Type*} {m c : ℕ} (v : Fin m → α)
    (N : Matrix (Fin m) (Fin c) α) (i : Fin m) (j : Fin c) :
    Matrix.consCol v N i j.succ = N i j := rfl

/-- Every row-echelon matrix with no zero rows has a unique strictly increasing pivot column map. -/
theorem Matrix.IsRowEchelon.existsUnique_strictMono_isLeadingEntry {R : Type*} [Zero R]
    {k n : ℕ} {M : Matrix (Fin k) (Fin n) R} (hM : M.IsRowEchelon) (hM0 : ∀ i, M i ≠ 0) :
    ∃! p : Fin k → Fin n, StrictMono p ∧ ∀ i, M.IsLeadingEntry i (p i) := by
  have hex : ∀ i : Fin k, ∃ c : Fin n, M.IsLeadingEntry i c :=
    fun i ↦ Matrix.row_ne_zero_iff_exists_isLeadingEntry.mp (hM0 i)
  choose p hp using hex
  refine ⟨p, ⟨fun i₁ i₂ hlt ↦ ?_, hp⟩, fun q hq ↦ funext fun i ↦ (hq.2 i).unique (hp i)⟩
  by_contra hle
  exact (hp i₂).2 (hM hlt fun j hj ↦ (hp i₁).1 j (lt_of_lt_of_le hj (le_of_not_gt hle)))

/-- Evaluating a linear combination of rows of an RREF matrix at pivot column `p r` recovers
`α r`. -/
theorem Matrix.IsReducedRowEchelon.sum_smul_apply_of_isLeadingEntry {R : Type*} [Semiring R]
    {k n : ℕ} {M : Matrix (Fin k) (Fin n) R} (hM : M.IsReducedRowEchelon) {p : Fin k → Fin n}
    (hp : ∀ i, M.IsLeadingEntry i (p i)) (α : Fin k → R) (r : Fin k) :
    (∑ i : Fin k, α i • M i) (p r) = α r := by
  rw [Finset.sum_apply, Finset.sum_eq_single r]
  · simp [hM.eq_one (hp r)]
  · intro i _ hne; simp [hM.eq_zero_of_ne_of_isLeadingEntry hne (hp r)]
  · intro h; exact absurd (Finset.mem_univ r) h

/-- The row space of a reduced row-echelon matrix with no zero rows has dimension `k`. -/
theorem Matrix.IsReducedRowEchelon.finrank_span_range {F : Type*} [Field F] {k n : ℕ}
    {M : Matrix (Fin k) (Fin n) F} (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0) :
    Module.finrank F (Submodule.span F (Set.range M)) = k := by
  obtain ⟨p, _, hp⟩ := (hM.isRowEchelon.existsUnique_strictMono_isLeadingEntry hM0).exists
  have hli : LinearIndependent F (fun i ↦ M i) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg r
    have h := congrFun hg (p r)
    simpa [hM.sum_smul_apply_of_isLeadingEntry hp g r] using h
  simpa using finrank_span_eq_card hli

/-- Leading columns of vectors in the row space of an RREF matrix are exactly its pivot columns. -/
theorem Matrix.IsReducedRowEchelon.exists_mem_span_range_leading_iff {F : Type*} [Field F]
    {k n : ℕ} {M : Matrix (Fin k) (Fin n) F} (hM : M.IsReducedRowEchelon) {p : Fin k → Fin n}
    (hp : ∀ i, M.IsLeadingEntry i (p i)) (j : Fin n) :
    (∃ v ∈ Submodule.span F (Set.range M), (∀ c < j, v c = 0) ∧ v j ≠ 0) ↔
      j ∈ Set.range p := by
  constructor
  · rintro ⟨v, hv, hvlt, hvj⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hv
    have hcoeff (i : Fin k) : c i = v (p i) := by
      rw [← hc, hM.sum_smul_apply_of_isLeadingEntry hp c i]
    by_contra hnot
    apply hvj
    rw [← hc, Finset.sum_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul, hcoeff i]
    rcases lt_trichotomy (p i) j with hlt | heq | hgt
    · rw [hvlt (p i) hlt, zero_mul]
    · exact absurd ⟨i, heq⟩ hnot
    · rw [(hp i).1 j hgt, mul_zero]
  · rintro ⟨i, rfl⟩
    exact ⟨M i, Submodule.subset_span ⟨i, rfl⟩, (hp i).1, (hp i).2⟩

/-- Two RREF matrices with no zero rows and the same row space are equal. -/
theorem Matrix.IsReducedRowEchelon.eq_of_span_range_eq {F : Type*} [Field F] {k n : ℕ}
    {M N : Matrix (Fin k) (Fin n) F} (hM : M.IsReducedRowEchelon) (hN : N.IsReducedRowEchelon)
    (hM0 : ∀ i, M i ≠ 0) (hN0 : ∀ i, N i ≠ 0)
    (hspan : Submodule.span F (Set.range M) = Submodule.span F (Set.range N)) : M = N := by
  obtain ⟨p, hp_mono, hp⟩ := (hM.isRowEchelon.existsUnique_strictMono_isLeadingEntry hM0).exists
  obtain ⟨q, hq_mono, hq⟩ := (hN.isRowEchelon.existsUnique_strictMono_isLeadingEntry hN0).exists
  have hrange : Set.range p = Set.range q := Set.ext fun j ↦ by
    rw [← hM.exists_mem_span_range_leading_iff hp j, hspan,
      hN.exists_mem_span_range_leading_iff hq j]
  have hpq : p = q := by
    have haux : ∀ m : ℕ, ∀ (hm : m < k), p ⟨m, hm⟩ = q ⟨m, hm⟩ := fun m ↦
      Nat.strong_induction_on m fun m ih hm ↦ by
        rcases lt_trichotomy (p ⟨m, hm⟩) (q ⟨m, hm⟩) with hlt | heq | hgt
        · obtain ⟨r, hr⟩ := hrange.subset ⟨⟨m, hm⟩, rfl⟩
          have hri : r < ⟨m, hm⟩ := hq_mono.lt_iff_lt.mp (hr.symm ▸ hlt)
          have hpr : p r = q r := ih r.val hri r.isLt
          exact absurd (hp_mono.injective (hpr.trans hr)) hri.ne
        · exact heq
        · obtain ⟨r, hr⟩ := hrange.symm.subset ⟨⟨m, hm⟩, rfl⟩
          have hri : r < ⟨m, hm⟩ := hp_mono.lt_iff_lt.mp (hr.symm ▸ hgt)
          have hqr : p r = q r := ih r.val hri r.isLt
          exact absurd (hq_mono.injective (hqr.symm.trans hr)) hri.ne
    exact funext fun i ↦ haux i.val i.isLt
  subst hpq
  ext i j
  have hmem : M i ∈ Submodule.span F (Set.range N) :=
    hspan ▸ Submodule.subset_span ⟨i, rfl⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hmem
  have hcr (r : Fin k) : c r = M i (p r) := by
    rw [← hc, hN.sum_smul_apply_of_isLeadingEntry hq c r]
  rw [← hc, Finset.sum_apply, Finset.sum_eq_single i]
  · simp [hcr i, hM.eq_one (hp i)]
  · intro r _ hne; simp [hcr r, hM.eq_zero_of_ne_of_isLeadingEntry hne.symm (hp r)]
  · intro h; exact absurd (Finset.mem_univ i) h

namespace Papers.arxiv_2407_06559

/-- Every subspace `X ≤ (Fin n → F)` admits a reduced row-echelon basis matrix with no zero rows. -/
theorem exists_rref_of_subspace {F : Type*} [Field F] {n : ℕ} (X : Submodule F (Fin n → F)) :
    ∃ M : Matrix (Fin (Module.finrank F X)) (Fin n) F,
      M.IsReducedRowEchelon ∧ (∀ i, M i ≠ 0) ∧ Submodule.span F (Set.range M) = X := by
  classical
  let b := Module.finBasis F X
  let L : List (Fin n → F) := List.ofFn fun i ↦ (b i : Fin n → F)
  have hspanL : Submodule.span F {v | v ∈ L} = X := by
    have hset : {v | v ∈ L} = Set.range (fun i ↦ (b i : Fin n → F)) := by
      ext v; simp [L]
    rw [hset]
    have h1 := congrArg (Submodule.map X.subtype) b.span_eq
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp] at h1
    exact h1
  have hR := TauCeti.isReducedRowEchelon_rowReduceMatrix L
  have hR0 : ∀ i, TauCeti.rowReduceMatrix L i ≠ 0 :=
    fun i ↦ (TauCeti.isLeadingEntry_rowReduceMatrix L i).row_ne_zero
  have hspanR : Submodule.span F (Set.range (TauCeti.rowReduceMatrix L)) = X := by
    change Submodule.span F (Set.range (TauCeti.rowReduceMatrix L).row) = X
    rw [TauCeti.range_row_rowReduceMatrix, TauCeti.span_rowReduce, hspanL]
  have hlen : Module.finrank F X = (TauCeti.rowReduce L).length := by
    rw [← hspanR]; exact hR.finrank_span_range hR0
  refine ⟨(TauCeti.rowReduceMatrix L).submatrix (Fin.cast hlen) id, ?_, ?_, ?_⟩
  · exact ⟨fun _ _ hlt _ hz ↦ hR.isRowEchelon (Fin.mk_lt_mk.mpr hlt) hz,
      fun i _ hc ↦ hR.eq_one (i := i.cast hlen) hc,
      fun _ _ _ hlt hc ↦ hR.eq_zero (Fin.mk_lt_mk.mpr hlt) hc⟩
  · exact fun i ↦ hR0 (i.cast hlen)
  · refine Eq.trans ?_ hspanR
    congr 1; ext v
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.cast hlen, hi⟩,
      fun ⟨i, hi⟩ ↦ ⟨i.cast hlen.symm, by rw [← hi]; ext c; simp⟩⟩

end Papers.arxiv_2407_06559
