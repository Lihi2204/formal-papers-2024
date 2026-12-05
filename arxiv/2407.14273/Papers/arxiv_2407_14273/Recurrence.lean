module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kumar Balasubramanian, Krishna Kaipa,
   Himanshi Khurana, "On the cardinality of matrices with prescribed rank and partial trace over
   a finite field", arXiv:2407.14273v2, https://arxiv.org/abs/2407.14273v2. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Papers.arxiv_2407_14273.Basic

/-!
# Recurrences, Gauss Sums, and Square Matrix Partial-Trace Identities (`arXiv:2407.14273`)

Additive character Gauss sums, Section 4 row-step recurrences, Section 3 square-matrix
recurrences, explicit small-corank generating functions, the main closed-form evaluation for
square matrices, and special cases including the Li--Hu full-rank formula over finite fields
(`arXiv:2407.14273`, `cardinality.tex`).

## Main declarations

- `Matrix.sum_addChar_trace_mul`, `Matrix.sum_addChar_units_trace_mul`,
  `Matrix.sum_addChar_units_trace_mul_sq`: additive character Gauss sum for matrices of rank $r$.
- `Matrix.partialTraceCard_succ_left_zero`, `Matrix.partialTraceCard_succ_left_succ`,
  `Matrix.traceDiff_succ_left_succ`, `Matrix.partialTracePoly_succ_left`,
  `Matrix.traceDiffPoly_succ_left`: Section 4 row-step recurrences keeping $k \le m$ fixed.
- `Matrix.partialTracePoly_succ_sq`, `Matrix.partialTracePoly_sq_rec`,
  `Matrix.partialTraceCard_sq_zero_rank`, `Matrix.partialTraceCard_sq_one_rank`,
  `Matrix.partialTraceCard_succ_sq_add_two`, `Matrix.partialTraceCard_sq_rec`,
  `Matrix.partialTraceCard_sq_rec_rat`, `Matrix.traceDiffPoly_succ_sq`,
  `Matrix.traceDiffPoly_sq_rec`: Section 3 square-matrix generating-function and cardinality
  recurrences.
- `Matrix.rankPoly_one_sq`, `Matrix.rankPoly_two_sq`,
  `Matrix.traceDiffPoly_succ_self_eq_mul_rankPoly`, `Matrix.traceDiffPoly_succ_self_eq`,
  `Matrix.traceDiffPoly_succ_succ_self_eq_mul_rankPoly`, `Matrix.traceDiffPoly_succ_succ_self_eq`,
  `Matrix.traceDiffPoly_sq_eq`: small-corank evaluations ($n = k+1, k+2$) and square generating
  function theorem.
- `Matrix.traceDiff_sq_eq`, `Matrix.traceDiff_sq_eq_sum_Icc`,
  `Matrix.partialTraceCard_sq_one_rat`, `Matrix.partialTraceCard_sq_zero_rat`,
  `Matrix.partialTracePoly_sq_one_rat`, `Matrix.partialTracePoly_sq_zero_rat`: main theorem for
  square matrices.
- `Matrix.traceDiff_sq_one`, `Matrix.traceDiff_sq_rank_self`,
  `Matrix.sum_addChar_trace_mul_rank_self`, `Matrix.sum_addChar_units_trace_mul_rank_self`:
  specializations at $k = 1$ and $r = n$ (Li--Hu formula) and character-sum versions.
- `Matrix.traceDiff_three_three_three_one_zmod_three`,
  `Matrix.traceDiff_three_three_two_one_zmod_three`,
  `Matrix.partialTraceCard_three_three_three_one_zmod_three`,
  `Matrix.sum_addChar_units_rank_three_zmod_three`: nontrivial non-vacuity witnesses over
  $\mathbb{F}_3$.

## Source correspondence

- `cardinality.tex`:
  - Section 1 (`\eqref{gauss sum}`, lines 128--130, 150, 437):
    `Matrix.sum_addChar_trace_mul`, `Matrix.sum_addChar_units_trace_mul`,
    `Matrix.sum_addChar_units_trace_mul_sq`.
  - Section 1 (`\label{main theorem}`, lines 138--157):
    `Matrix.traceDiff_sq_eq`, `Matrix.traceDiff_sq_eq_sum_Icc`,
    `Matrix.partialTraceCard_sq_one_rat`, `Matrix.partialTraceCard_sq_zero_rat`,
    `Matrix.partialTracePoly_sq_one_rat`, `Matrix.partialTracePoly_sq_zero_rat`.
  - Section 3 (`\label{recursion}`, `\label{fnkT_recurrence}`, `\eqref{eq:rec_g}`, `\label{g_k+1}`,
    `\label{g_(n,k)}`): `Matrix.partialTraceCard_sq_zero_rank`,
    `Matrix.partialTraceCard_sq_one_rank`, `Matrix.partialTraceCard_succ_sq_add_two`,
    `Matrix.partialTraceCard_sq_rec`, `Matrix.partialTraceCard_sq_rec_rat`,
    `Matrix.partialTracePoly_succ_sq`, `Matrix.partialTracePoly_sq_rec`,
    `Matrix.traceDiffPoly_succ_sq`, `Matrix.traceDiffPoly_sq_rec`, `Matrix.rankPoly_one_sq`,
    `Matrix.rankPoly_two_sq`, `Matrix.traceDiffPoly_succ_self_eq_mul_rankPoly`,
    `Matrix.traceDiffPoly_succ_self_eq`, `Matrix.traceDiffPoly_succ_succ_self_eq_mul_rankPoly`,
    `Matrix.traceDiffPoly_succ_succ_self_eq`, `Matrix.traceDiffPoly_sq_eq`.
  - Section 3 Remarks (`\eqref{g(n,r,1)}`, lines 437--446 Li--Hu formula):
    `Matrix.traceDiff_sq_one`, `Matrix.traceDiff_sq_rank_self`,
    `Matrix.sum_addChar_trace_mul_rank_self`, `Matrix.sum_addChar_units_trace_mul_rank_self`.
  - Section 4 (`\eqref{eq:recursion for fmxn,k}`, `\eqref{eq:recursion for g(mxn,k)}`, lines
    522--535): `Matrix.partialTraceCard_succ_left_zero`, `Matrix.partialTraceCard_succ_left_succ`,
    `Matrix.traceDiff_succ_left_succ`, `Matrix.partialTracePoly_succ_left`,
    `Matrix.traceDiffPoly_succ_left`.

-/

@[expose] public section

namespace Papers.arxiv_2407_14273

open Matrix

section GaussSum

/-- Additive character Gauss sum over rank-$r$ rectangular matrices: for any non-trivial additive
character $\psi : F \to K$ into an integral domain $K$ and any $A \in M_{n \times m}(F)$,
$\sum_{\mathrm{rank}(X) = r} \psi(\mathrm{Tr}(A X)) = g_{m \times n, r, \mathrm{rank}(A)}$. -/
theorem sum_addChar_trace_mul {F K : Type*} [Field F] [Fintype F] [CommRing K] [IsDomain K]
    {ψ : AddChar F K} (hψ : ψ ≠ 1) {m n : ℕ} (A : Matrix (Fin n) (Fin m) F) (r : ℕ) :
    ∑ X ∈ Finset.univ.filter (fun X : Matrix (Fin m) (Fin n) F ↦ X.rank = r),
        ψ (A * X).trace = (traceDiff F m n r A.rank : K) := by
  classical
  let S := Finset.univ.filter (fun X : Matrix (Fin m) (Fin n) F ↦ X.rank = r)
  have hfiber : ∀ α : F, ∑ X ∈ S.filter (fun X ↦ (A * X).trace = α), ψ (A * X).trace =
      (partialTraceCard F m n r A.rank α : K) * ψ α := fun α ↦ by
    have hcard : (S.filter (fun X ↦ (A * X).trace = α)).card =
        partialTraceCard F m n r A.rank α := by
      rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, ← natCard_traceLevelSet A r α,
        traceLevelSet_def]
      exact Nat.card_congr
        ⟨fun X ↦ ⟨X.1, (Finset.mem_filter.mp (Finset.mem_filter.mp X.2).1).2,
            (Finset.mem_filter.mp X.2).2⟩,
          fun X ↦ ⟨X.1, Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, X.2.1⟩, X.2.2⟩⟩,
          fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [Finset.sum_congr rfl (fun X hX ↦ by rw [(Finset.mem_filter.mp hX).2]),
      Finset.sum_const, nsmul_eq_mul, hcard]
  have hsumψ : ∑ α ∈ Finset.univ.erase (0 : F), ψ α = -1 := by
    have h0 := AddChar.sum_eq_zero_of_ne_one hψ
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : F)),
      AddChar.map_zero_eq_one] at h0
    exact eq_neg_of_add_eq_zero_right h0
  rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := Finset.univ)
      (g := fun X ↦ (A * X).trace) (fun _ _ ↦ Finset.mem_univ _),
    Finset.sum_congr rfl (fun α _ ↦ hfiber α),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : F)),
    AddChar.map_zero_eq_one, mul_one,
    Finset.sum_congr rfl (fun α hα ↦ by
      rw [partialTraceCard_eq_one_of_ne_zero m n r A.rank (Finset.ne_of_mem_erase hα)]),
    ← Finset.mul_sum, hsumψ, mul_neg_one, traceDiff_def, Int.cast_sub, Int.cast_natCast,
    Int.cast_natCast]
  ring

private lemma units_compAddChar_ne_one {F : Type*} [AddGroup F] {ψ : AddChar F ℂˣ}
    (hψ : ψ ≠ 1) : (Units.coeHom ℂ).compAddChar ψ ≠ 1 := by
  intro h
  apply hψ
  ext x
  simpa using DFunLike.congr_fun h x

/-- Complex-unit additive character Gauss sum over rank-$r$ rectangular matrices. -/
theorem sum_addChar_units_trace_mul {F : Type*} [Field F] [Fintype F]
    {ψ : AddChar F ℂˣ} (hψ : ψ ≠ 1) {m n : ℕ} (A : Matrix (Fin n) (Fin m) F) (r : ℕ) :
    ∑ X ∈ Finset.univ.filter (fun X : Matrix (Fin m) (Fin n) F ↦ X.rank = r),
        ((ψ (A * X).trace : ℂˣ) : ℂ) = (traceDiff F m n r A.rank : ℂ) :=
  sum_addChar_trace_mul (units_compAddChar_ne_one hψ) A r

/-- Complex-unit additive character Gauss sum over rank-$r$ square matrices. -/
theorem sum_addChar_units_trace_mul_sq {F : Type*} [Field F] [Fintype F]
    {ψ : AddChar F ℂˣ} (hψ : ψ ≠ 1) {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (r : ℕ) :
    ∑ X ∈ Finset.univ.filter (fun X : Matrix (Fin n) (Fin n) F ↦ X.rank = r),
        ((ψ (A * X).trace : ℂˣ) : ℂ) = (traceDiff F n n r A.rank : ℂ) :=
  sum_addChar_units_trace_mul hψ A r

end GaussSum

section RowStepRecurrence

private def snocRow {F : Type*} {m n : ℕ} (B : Matrix (Fin m) (Fin n) F) (w : Fin n → F) :
    Matrix (Fin (m + 1)) (Fin n) F :=
  Matrix.of (Fin.snoc (α := fun _ ↦ Fin n → F) (fun i ↦ B i) w)

private lemma snocRow_castSucc {F : Type*} {m n : ℕ} (B : Matrix (Fin m) (Fin n) F)
    (w : Fin n → F) (i : Fin m) : snocRow B w i.castSucc = B i := by
  simp only [snocRow]; exact @Fin.snoc_castSucc _ (fun _ ↦ Fin n → F) w (fun i ↦ B i) i

private lemma snocRow_last {F : Type*} {m n : ℕ} (B : Matrix (Fin m) (Fin n) F)
    (w : Fin n → F) : snocRow B w (Fin.last m) = w := by
  simp only [snocRow]; exact @Fin.snoc_last _ (fun _ ↦ Fin n → F) w (fun i ↦ B i)

private lemma partialTrace_snocRow {F : Type*} [AddCommMonoid F] {m n k : ℕ} (hkm : k ≤ m)
    (B : Matrix (Fin m) (Fin n) F) (w : Fin n → F) :
    partialTrace k (snocRow B w) = partialTrace k B := by
  rw [partialTrace_eq_sum_range, partialTrace_eq_sum_range,
    show min k (min (m + 1) n) = min k (min m n) by omega]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i < m := lt_of_lt_of_le (lt_of_lt_of_le (Finset.mem_range.mp hi) (min_le_left _ _))
    hkm
  have hmn : i < n := lt_of_lt_of_le (Finset.mem_range.mp hi)
    ((min_le_right _ _).trans (min_le_right _ _))
  rw [dite_eq_left ⟨by omega, hmn⟩, dite_eq_left ⟨hik, hmn⟩]
  exact congrFun (snocRow_castSucc B w ⟨i, hik⟩) ⟨i, hmn⟩

private lemma range_row_snocRow {F : Type*} {m n : ℕ} (B : Matrix (Fin m) (Fin n) F)
    (w : Fin n → F) :
    Set.range (snocRow B w).row = insert w (Set.range B.row) := by
  ext x; simp only [Set.mem_range, Set.mem_insert_iff]
  constructor
  · rintro ⟨i, rfl⟩
    induction i using Fin.lastCases with
    | last => exact Or.inl (funext fun j ↦ congrFun (snocRow_last B w) j)
    | cast i => exact Or.inr ⟨i, funext fun j ↦ congrFun (snocRow_castSucc B w i).symm j⟩
  · rintro (rfl | ⟨i, rfl⟩)
    · exact ⟨Fin.last m, funext fun j ↦ congrFun (snocRow_last B x) j⟩
    · exact ⟨i.castSucc, funext fun j ↦ congrFun (snocRow_castSucc B w i) j⟩

private lemma rank_snocRow_eq_of_mem {F : Type*} [Field F] {m n : ℕ}
    {B : Matrix (Fin m) (Fin n) F} {w : Fin n → F}
    (hw : w ∈ Submodule.span F (Set.range B.row)) : (snocRow B w).rank = B.rank := by
  rw [Matrix.rank_eq_finrank_span_row, range_row_snocRow, Submodule.span_insert,
    sup_eq_right.mpr (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw)),
    B.rank_eq_finrank_span_row]

private lemma rank_snocRow_eq_of_not_mem {F : Type*} [Field F] {m n : ℕ}
    {B : Matrix (Fin m) (Fin n) F} {w : Fin n → F}
    (hw : w ∉ Submodule.span F (Set.range B.row)) : (snocRow B w).rank = B.rank + 1 := by
  let W := Submodule.span F (Set.range B.row)
  have hdisj : Disjoint (F ∙ w) W := Submodule.disjoint_def.mpr fun x hx hxW ↦ by
    rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
    by_cases hc : c = 0
    · simp [hc]
    · exact absurd (by simpa [inv_smul_smul₀ hc] using W.smul_mem c⁻¹ hxW) hw
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (F ∙ w) W
  rw [hdisj.eq_bot, finrank_bot, add_zero,
    finrank_span_singleton (fun h0 : w = 0 ↦ hw (h0 ▸ W.zero_mem)),
    ← B.rank_eq_finrank_span_row, add_comm] at hsum
  rw [Matrix.rank_eq_finrank_span_row, range_row_snocRow, Submodule.span_insert]; exact hsum

private lemma natCard_submodule_span_row {F : Type*} [Field F] [Fintype F] {m n : ℕ}
    (B : Matrix (Fin m) (Fin n) F) :
    Nat.card ↥(Submodule.span F (Set.range B.row)) = Fintype.card F ^ B.rank := by
  rw [Nat.card_congr (Module.finBasis F (Submodule.span F (Set.range B.row))).equivFun.toEquiv,
    Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin,
    ← B.rank_eq_finrank_span_row]

private lemma natCard_notMem_span_row {F : Type*} [Field F] [Fintype F] {m n : ℕ}
    (B : Matrix (Fin m) (Fin n) F) :
    Nat.card { w : Fin n → F // w ∉ Submodule.span F (Set.range B.row) } =
      Fintype.card F ^ n - Fintype.card F ^ B.rank := by
  classical
  have htot : Nat.card { w : Fin n → F // w ∈ Submodule.span F (Set.range B.row) } +
      Nat.card { w : Fin n → F // w ∉ Submodule.span F (Set.range B.row) } =
      Fintype.card F ^ n := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin]
  rw [natCard_submodule_span_row B] at htot; exact Nat.eq_sub_of_add_eq' htot

/-- Row-step boundary identity for `Matrix.partialTraceCard` at rank $0$. -/
theorem partialTraceCard_succ_left_zero (F : Type*) [Field F] (m n k : ℕ) (α : F) :
    partialTraceCard F (m + 1) n 0 k α = partialTraceCard F m n 0 k α := by
  by_cases hα : α = 0
  · subst hα; rw [partialTraceCard_zero_rank_zero, partialTraceCard_zero_rank_zero]
  · rw [partialTraceCard_zero_rank_ne_zero F (m + 1) n k hα,
      partialTraceCard_zero_rank_ne_zero F m n k hα]

/-- Row-step recurrence for `Matrix.partialTraceCard` at positive rank $r + 1$ when $k \le m$. -/
theorem partialTraceCard_succ_left_succ {F : Type*} [Field F] [Fintype F]
    {m n r k : ℕ} (hkm : k ≤ m) (α : F) :
    partialTraceCard F (m + 1) n (r + 1) k α =
      Fintype.card F ^ (r + 1) * partialTraceCard F m n (r + 1) k α +
        (Fintype.card F ^ n - Fintype.card F ^ r) * partialTraceCard F m n r k α := by
  classical
  let e : Matrix (Fin (m + 1)) (Fin n) F ≃ Matrix (Fin m) (Fin n) F × (Fin n → F) :=
    ⟨fun X ↦ (Matrix.of fun i ↦ X i.castSucc, X (Fin.last m)), fun p ↦ snocRow p.1 p.2,
     fun X ↦ by
       ext i j
       induction i using Fin.lastCases with
       | last => exact congrFun (snocRow_last _ _) j
       | cast i => exact congrFun (snocRow_castSucc _ _ i) j,
     fun p ↦ Prod.ext (by ext i j; exact congrFun (snocRow_castSucc p.1 p.2 i) j)
       (snocRow_last p.1 p.2)⟩
  let P : Matrix (Fin m) (Fin n) F × (Fin n → F) → Prop :=
    fun p ↦ (snocRow p.1 p.2).rank = r + 1 ∧ partialTrace k p.1 = α
  let proj : partialTraceRankSet F (m + 1) n (r + 1) k α ≃
      Σ B : Matrix (Fin m) (Fin n) F,
        { w : Fin n → F // (snocRow B w).rank = r + 1 ∧ partialTrace k B = α } :=
    (Equiv.subtypeEquiv e (q := P) fun X ↦ by
      have hx : snocRow (e X).1 (e X).2 = X := e.left_inv X
      have htr : partialTrace k X = partialTrace k (e X).1 := by
        rw [← hx, partialTrace_snocRow hkm]
        exact congrArg (partialTrace k) (congrArg Prod.fst (e.right_inv (e X)).symm)
      simp only [P, htr]; exact ⟨fun h ↦ ⟨hx.symm ▸ h.1, h.2⟩, fun h ↦ ⟨hx ▸ h.1, h.2⟩⟩).trans
      ⟨fun x ↦ ⟨x.1.1, ⟨x.1.2, x.2⟩⟩, fun x ↦ ⟨⟨x.1, x.2.1⟩, x.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hfiber : ∀ B : Matrix (Fin m) (Fin n) F,
      Nat.card { w : Fin n → F // (snocRow B w).rank = r + 1 ∧ partialTrace k B = α } =
      (if B.rank = r + 1 ∧ partialTrace k B = α then Fintype.card F ^ (r + 1) else 0) +
        (if B.rank = r ∧ partialTrace k B = α then
          Fintype.card F ^ n - Fintype.card F ^ r else 0) := fun B ↦ by
    by_cases htr : partialTrace k B = α
    · by_cases hr1 : B.rank = r + 1
      · rw [ite_eq_left ⟨hr1, htr⟩, ite_eq_right (by omega : ¬ (B.rank = r ∧ partialTrace k B = α)),
          add_zero, ← hr1, ← natCard_submodule_span_row B]
        refine Nat.card_congr ⟨fun w ↦ ⟨w.1, by
            by_contra hm; have := rank_snocRow_eq_of_not_mem hm; rw [w.2.1, hr1] at this; omega⟩,
          fun w ↦ ⟨w.1, rank_snocRow_eq_of_mem w.2, htr⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      · by_cases hr0 : B.rank = r
        · rw [ite_eq_right (by omega : ¬ (B.rank = r + 1 ∧ partialTrace k B = α)),
            ite_eq_left ⟨hr0, htr⟩, zero_add, ← hr0, ← natCard_notMem_span_row B]
          refine Nat.card_congr ⟨fun w ↦ ⟨w.1, fun hm ↦ by
              have := rank_snocRow_eq_of_mem hm; rw [w.2.1, hr0] at this; omega⟩,
            fun w ↦ ⟨w.1, by rw [rank_snocRow_eq_of_not_mem w.2, hr0], htr⟩,
            fun _ ↦ rfl, fun _ ↦ rfl⟩
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
          refine @Nat.card_of_isEmpty _ ⟨fun w ↦ ?_⟩
          by_cases hm : w.1 ∈ Submodule.span F (Set.range B.row)
          · exact hr1 ((rank_snocRow_eq_of_mem hm).symm.trans w.2.1)
          · have := rank_snocRow_eq_of_not_mem hm; rw [w.2.1] at this; exact hr0 (by omega)
    · rw [ite_eq_right (fun h ↦ htr h.2), ite_eq_right (fun h ↦ htr h.2), add_zero]
      exact @Nat.card_of_isEmpty _ ⟨fun w ↦ htr w.2.2⟩
  rw [partialTraceCard_def, Nat.card_congr proj, Nat.card_sigma]
  simp_rw [hfiber, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  congr 1 <;>
  · rw [mul_comm, partialTraceCard_def, partialTraceRankSet_def, Nat.card_eq_fintype_card,
      Fintype.card_subtype]

/-- Row-step recurrence for `Matrix.traceDiff` at positive rank $r + 1$ when $k \le m$. -/
theorem traceDiff_succ_left_succ {F : Type*} [Field F] [Fintype F]
    {m n r k : ℕ} (hkm : k ≤ m) :
    traceDiff F (m + 1) n (r + 1) k =
      (Fintype.card F : ℤ) ^ (r + 1) * traceDiff F m n (r + 1) k +
        ((Fintype.card F : ℤ) ^ n - (Fintype.card F : ℤ) ^ r) * traceDiff F m n r k := by
  have h0 := congrArg (Nat.cast : ℕ → ℤ)
    (partialTraceCard_succ_left_succ (F := F) hkm (0 : F) (n := n) (r := r))
  have h1 := congrArg (Nat.cast : ℕ → ℤ)
    (partialTraceCard_succ_left_succ (F := F) hkm (1 : F) (n := n) (r := r))
  rw [traceDiff_def, traceDiff_def, traceDiff_def]
  rcases le_or_gt r n with hrn | hnr
  · simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_sub (Nat.pow_le_pow_right Fintype.card_pos hrn)] at h0 h1
    linarith
  · simp only [partialTraceCard_eq_zero_of_lt_right hnr, mul_zero, add_zero, Nat.cast_zero,
      Nat.cast_mul, Nat.cast_pow] at h0 h1 ⊢
    linarith

private lemma coeff_comp_C_mul_X {R : Type*} [CommRing R] (P : Polynomial R) (a : R) (k : ℕ) :
    (P.comp (Polynomial.C a * Polynomial.X)).coeff k = a ^ k * P.coeff k := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.add_comp, Polynomial.coeff_add, hp, hq, mul_add]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp, mul_pow, ← map_pow, ← mul_assoc, ← Polynomial.C_mul]
    simp only [Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · subst h; ring
    · rw [mul_zero]

private lemma comp_C_mul_X_assoc {R : Type*} [CommRing R] (P : Polynomial R) (a b : R) :
    (P.comp (Polynomial.C a * Polynomial.X)).comp (Polynomial.C b * Polynomial.X) =
      P.comp (Polynomial.C (a * b) * Polynomial.X) := by
  rw [Polynomial.comp_assoc, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
    ← mul_assoc, ← Polynomial.C_mul]

private lemma coeff_C_mul_X_mul {R : Type*} [CommRing R] (c : R) (P : Polynomial R) (k : ℕ) :
    (Polynomial.C c * Polynomial.X * P).coeff k = c * (Polynomial.X * P).coeff k := by
  rw [mul_assoc, Polynomial.coeff_C_mul]

private lemma coeff_C_mul_X_sq_mul {R : Type*} [CommRing R] (c : R) (P : Polynomial R) (k : ℕ) :
    (Polynomial.C c * Polynomial.X ^ 2 * P).coeff k = c * (Polynomial.X ^ 2 * P).coeff k := by
  rw [mul_assoc, Polynomial.coeff_C_mul]

/-- Rectangular row-step polynomial recurrence for `Matrix.partialTracePoly`: for $k \le m$,
$f^{\alpha}_{(m+1) \times n, k}(X) =
(1 - X) f^{\alpha}_{m \times n, k}(|F| X) + |F|^n X f^{\alpha}_{m \times n, k}(X)$. -/
theorem partialTracePoly_succ_left {F : Type*} [Field F] [Fintype F]
    {m n k : ℕ} (hkm : k ≤ m) (α : F) :
    partialTracePoly F (m + 1) n k α =
      (1 - Polynomial.X) *
          (partialTracePoly F m n k α).comp (Polynomial.C (Fintype.card F : ℤ) * Polynomial.X) +
        Polynomial.C ((Fintype.card F : ℤ) ^ n) * Polynomial.X * partialTracePoly F m n k α := by
  ext r
  rw [partialTracePoly_coeff, Polynomial.coeff_add, sub_mul, one_mul, Polynomial.coeff_sub,
    coeff_comp_C_mul_X, coeff_C_mul_X_mul]
  cases r with
  | zero => rw [partialTraceCard_succ_left_zero]; simp [partialTracePoly_coeff]
  | succ s =>
    simp only [Polynomial.coeff_X_mul, partialTracePoly_coeff, coeff_comp_C_mul_X]
    have hrec := congrArg (Nat.cast : ℕ → ℤ)
      (partialTraceCard_succ_left_succ (F := F) (n := n) (r := s) hkm α)
    rcases le_or_gt s n with hsn | hns
    · simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
        Nat.cast_sub (Nat.pow_le_pow_right Fintype.card_pos hsn)] at hrec
      rw [hrec]; ring
    · simp only [partialTraceCard_eq_zero_of_lt_right hns, Nat.cast_mul, Nat.cast_pow,
        Nat.cast_zero, mul_zero, add_zero, sub_zero] at hrec ⊢
      rw [hrec]

/-- Rectangular row-step polynomial recurrence for `Matrix.traceDiffPoly`: for $k \le m$,
$g_{(m+1) \times n, k}(X) =
(1 - X) g_{m \times n, k}(|F| X) + |F|^n X g_{m \times n, k}(X)$. -/
theorem traceDiffPoly_succ_left {F : Type*} [Field F] [Fintype F]
    {m n k : ℕ} (hkm : k ≤ m) :
    traceDiffPoly F (m + 1) n k =
      (1 - Polynomial.X) *
          (traceDiffPoly F m n k).comp (Polynomial.C (Fintype.card F : ℤ) * Polynomial.X) +
        Polynomial.C ((Fintype.card F : ℤ) ^ n) * Polynomial.X * traceDiffPoly F m n k := by
  rw [traceDiffPoly_eq_sub, traceDiffPoly_eq_sub, Polynomial.sub_comp,
    partialTracePoly_succ_left hkm 0, partialTracePoly_succ_left hkm 1]; ring

end RowStepRecurrence

section SquareRecurrence

/-- Square-matrix polynomial recurrence for `Matrix.partialTracePoly`: for $k \le n$,
$f^{\alpha}_{(n+1) \times (n+1), k}(X) = (1 - X)(1 - |F| X) f^{\alpha}_{n \times n, k}(|F|^2 X) +
2 |F|^{n+1} X (1 - X) f^{\alpha}_{n \times n, k}(|F| X) +
|F|^{2n+1} X^2 f^{\alpha}_{n \times n, k}(X)$. -/
theorem partialTracePoly_succ_sq {F : Type*} [Field F] [Fintype F]
    {n k : ℕ} (hkn : k ≤ n) (α : F) :
    partialTracePoly F (n + 1) (n + 1) k α =
      (1 - Polynomial.X) * (1 - Polynomial.C (Fintype.card F : ℤ) * Polynomial.X) *
          (partialTracePoly F n n k α).comp
            (Polynomial.C ((Fintype.card F : ℤ) ^ 2) * Polynomial.X) +
        2 * Polynomial.C ((Fintype.card F : ℤ) ^ (n + 1)) * Polynomial.X * (1 - Polynomial.X) *
          (partialTracePoly F n n k α).comp
            (Polynomial.C (Fintype.card F : ℤ) * Polynomial.X) +
        Polynomial.C ((Fintype.card F : ℤ) ^ (2 * n + 1)) * Polynomial.X ^ 2 *
          partialTracePoly F n n k α := by
  have h1 := partialTracePoly_succ_left (F := F) (n := n + 1) hkn α
  have h0 : partialTracePoly F n (n + 1) k α = (1 - Polynomial.X) *
      (partialTracePoly F n n k α).comp (Polynomial.C (Fintype.card F : ℤ) * Polynomial.X) +
      Polynomial.C ((Fintype.card F : ℤ) ^ n) * Polynomial.X * partialTracePoly F n n k α := by
    rw [partialTracePoly_comm, partialTracePoly_succ_left hkn α]
  have h0comp :
      (partialTracePoly F n (n + 1) k α).comp (Polynomial.C (Fintype.card F : ℤ) * Polynomial.X) =
        (1 - Polynomial.C (Fintype.card F : ℤ) * Polynomial.X) * (partialTracePoly F n n k α).comp
            (Polynomial.C ((Fintype.card F : ℤ) ^ 2) * Polynomial.X) +
          Polynomial.C ((Fintype.card F : ℤ) ^ (n + 1)) * Polynomial.X *
            (partialTracePoly F n n k α).comp
              (Polynomial.C (Fintype.card F : ℤ) * Polynomial.X) := by
    rw [h0, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.mul_comp,
      Polynomial.sub_comp, Polynomial.one_comp, Polynomial.X_comp, Polynomial.C_comp,
      comp_C_mul_X_assoc, ← sq (Fintype.card F : ℤ),
      show Polynomial.C ((Fintype.card F : ℤ) ^ n) *
          (Polynomial.C (Fintype.card F : ℤ) * Polynomial.X) =
          Polynomial.C ((Fintype.card F : ℤ) ^ (n + 1)) * Polynomial.X by
        rw [← mul_assoc, ← Polynomial.C_mul, ← pow_succ]]
  have hpow2 :
      Polynomial.C ((Fintype.card F : ℤ) ^ (n + 1)) * Polynomial.X *
          (Polynomial.C ((Fintype.card F : ℤ) ^ n) * Polynomial.X * partialTracePoly F n n k α) =
        Polynomial.C ((Fintype.card F : ℤ) ^ (2 * n + 1)) * Polynomial.X ^ 2 *
          partialTracePoly F n n k α := by
    rw [show Polynomial.C ((Fintype.card F : ℤ) ^ (n + 1)) * Polynomial.X *
          (Polynomial.C ((Fintype.card F : ℤ) ^ n) * Polynomial.X * partialTracePoly F n n k α) =
        Polynomial.C ((Fintype.card F : ℤ) ^ (n + 1) * (Fintype.card F : ℤ) ^ n) *
          Polynomial.X ^ 2 * partialTracePoly F n n k α by simp only [map_mul]; ring,
      ← pow_add, show n + 1 + n = 2 * n + 1 by omega]
  rw [h1, h0comp, h0, mul_add, mul_add, ← add_assoc, hpow2]; ring

/-- Shifted square-matrix polynomial recurrence for `Matrix.partialTracePoly`: for $k < n$,
$f^{\alpha}_{n \times n, k}(X) = (1 - X)(1 - |F| X) f^{\alpha}_{(n-1) \times (n-1), k}(|F|^2 X) +
2 |F|^n X (1 - X) f^{\alpha}_{(n-1) \times (n-1), k}(|F| X) +
|F|^{2n-1} X^2 f^{\alpha}_{(n-1) \times (n-1), k}(X)$. -/
theorem partialTracePoly_sq_rec {F : Type*} [Field F] [Fintype F]
    {n k : ℕ} (hkn : k < n) (α : F) :
    partialTracePoly F n n k α =
      (1 - Polynomial.X) * (1 - Polynomial.C (Fintype.card F : ℤ) * Polynomial.X) *
          (partialTracePoly F (n - 1) (n - 1) k α).comp
            (Polynomial.C ((Fintype.card F : ℤ) ^ 2) * Polynomial.X) +
        2 * Polynomial.C ((Fintype.card F : ℤ) ^ n) * Polynomial.X * (1 - Polynomial.X) *
          (partialTracePoly F (n - 1) (n - 1) k α).comp
            (Polynomial.C (Fintype.card F : ℤ) * Polynomial.X) +
        Polynomial.C ((Fintype.card F : ℤ) ^ (2 * n - 1)) * Polynomial.X ^ 2 *
          partialTracePoly F (n - 1) (n - 1) k α := by
  cases n with
  | zero => omega
  | succ m =>
    simpa only [Nat.succ_eq_add_one, Nat.add_sub_cancel, show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
      using partialTracePoly_succ_sq (by omega : k ≤ m) α

/-- Square-matrix rank-$0$ boundary recurrence for `Matrix.partialTraceCard`. -/
theorem partialTraceCard_sq_zero_rank (F : Type*) [Field F] (n k : ℕ) (α : F) :
    partialTraceCard F n n 0 k α = partialTraceCard F (n - 1) (n - 1) 0 k α := by
  by_cases hα : α = 0
  · subst hα; rw [partialTraceCard_zero_rank_zero, partialTraceCard_zero_rank_zero]
  · rw [partialTraceCard_zero_rank_ne_zero F n n k hα,
      partialTraceCard_zero_rank_ne_zero F (n - 1) (n - 1) k hα]

private lemma one_sub_mul_one_sub_C_mul_X {R : Type*} [CommRing R] (q : R) :
    (1 - Polynomial.X) * (1 - Polynomial.C q * Polynomial.X) =
      1 - Polynomial.C (1 + q) * Polynomial.X + Polynomial.C q * Polynomial.X ^ 2 := by
  simp only [map_add, map_one]; ring

private lemma two_C_mul_X_mul_one_sub {R : Type*} [CommRing R] (a : R) :
    2 * Polynomial.C a * Polynomial.X * (1 - Polynomial.X) =
      Polynomial.C (2 * a) * Polynomial.X - Polynomial.C (2 * a) * Polynomial.X ^ 2 := by
  simp only [map_mul, map_ofNat]; ring

/-- Square-matrix rank-$1$ recurrence for `Matrix.partialTraceCard` when $k < n$. -/
theorem partialTraceCard_sq_one_rank {F : Type*} [Field F] [Fintype F]
    {n k : ℕ} (hkn : k < n) (α : F) :
    (partialTraceCard F n n 1 k α : ℤ) =
      (partialTraceCard F (n - 1) (n - 1) 1 k α : ℤ) * (Fintype.card F : ℤ) ^ 2 +
        (partialTraceCard F (n - 1) (n - 1) 0 k α : ℤ) *
          (2 * (Fintype.card F : ℤ) ^ n - 1 - (Fintype.card F : ℤ)) := by
  have hc := congrArg (fun P : Polynomial ℤ ↦ P.coeff 1) (partialTracePoly_sq_rec (F := F) hkn α)
  simp only [partialTracePoly_coeff] at hc
  rw [hc, one_sub_mul_one_sub_C_mul_X, two_C_mul_X_mul_one_sub, Polynomial.coeff_add,
    Polynomial.coeff_add, add_mul, sub_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_sub,
    coeff_C_mul_X_mul, coeff_C_mul_X_sq_mul, Polynomial.coeff_X_mul, Polynomial.coeff_X_pow_mul',
    sub_mul, Polynomial.coeff_sub, coeff_C_mul_X_mul, coeff_C_mul_X_sq_mul,
    Polynomial.coeff_X_mul, Polynomial.coeff_X_pow_mul', coeff_C_mul_X_sq_mul,
    Polynomial.coeff_X_pow_mul', coeff_comp_C_mul_X, coeff_comp_C_mul_X, coeff_comp_C_mul_X,
    partialTracePoly_coeff, partialTracePoly_coeff]
  norm_num; ring

private lemma coeff_sq_rec_add_two {q : ℤ} {n r : ℕ} (P : Polynomial ℤ) :
    ((1 - Polynomial.X) * (1 - Polynomial.C q * Polynomial.X) *
          P.comp (Polynomial.C (q ^ 2) * Polynomial.X) +
        2 * Polynomial.C (q ^ (n + 1)) * Polynomial.X * (1 - Polynomial.X) *
          P.comp (Polynomial.C q * Polynomial.X) +
        Polynomial.C (q ^ (2 * n + 1)) * Polynomial.X ^ 2 * P).coeff (r + 2) =
      P.coeff (r + 2) * q ^ (2 * (r + 2)) +
        P.coeff (r + 1) * (2 * q ^ (n + r + 2) - (1 + q) * q ^ (2 * r + 2)) +
        P.coeff r * (q ^ (2 * r + 1) - 2 * q ^ (n + r + 1) + q ^ (2 * n + 1)) := by
  rw [one_sub_mul_one_sub_C_mul_X, two_C_mul_X_mul_one_sub, Polynomial.coeff_add,
    Polynomial.coeff_add, add_mul, sub_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_sub,
    coeff_C_mul_X_mul, coeff_C_mul_X_sq_mul, Polynomial.coeff_X_mul, Polynomial.coeff_X_pow_mul,
    sub_mul, Polynomial.coeff_sub, coeff_C_mul_X_mul, coeff_C_mul_X_sq_mul,
    Polynomial.coeff_X_mul, Polynomial.coeff_X_pow_mul, coeff_C_mul_X_sq_mul,
    Polynomial.coeff_X_pow_mul, coeff_comp_C_mul_X, coeff_comp_C_mul_X, coeff_comp_C_mul_X,
    coeff_comp_C_mul_X, coeff_comp_C_mul_X, ← pow_mul, ← pow_mul, ← pow_mul,
    show 2 * (r + 1) = 2 * r + 2 by omega, pow_succ' q (2 * r),
    show q ^ (n + r + 2) = q ^ (n + 1) * q ^ (r + 1) by
      rw [← pow_add, show n + 1 + (r + 1) = n + r + 2 by omega],
    show q ^ (n + r + 1) = q ^ (n + 1) * q ^ r by
      rw [← pow_add, show n + 1 + r = n + r + 1 by omega]]
  ring

/-- Shifted index-$(r + 2)$ square-matrix recurrence for `Matrix.partialTraceCard` when
$k \le n$ and $r \le n$ (no truncated subtraction). -/
theorem partialTraceCard_succ_sq_add_two {F : Type*} [Field F] [Fintype F]
    {n r k : ℕ} (hkn : k ≤ n) (hrn : r ≤ n) (α : F) :
    (partialTraceCard F (n + 1) (n + 1) (r + 2) k α : ℤ) =
      (partialTraceCard F n n (r + 2) k α : ℤ) * (Fintype.card F : ℤ) ^ (2 * (r + 2)) +
        (partialTraceCard F n n (r + 1) k α : ℤ) * (Fintype.card F : ℤ) ^ (2 * r + 2) *
          (2 * (Fintype.card F : ℤ) ^ (n - r) - 1 - (Fintype.card F : ℤ)) +
        (partialTraceCard F n n r k α : ℤ) * (Fintype.card F : ℤ) ^ (2 * r + 1) *
          ((Fintype.card F : ℤ) ^ (n - r) - 1) ^ 2 := by
  have hc := congrArg (fun P : Polynomial ℤ ↦ P.coeff (r + 2))
    (partialTracePoly_succ_sq (F := F) hkn α)
  rw [partialTracePoly_coeff, coeff_sq_rec_add_two] at hc
  simp only [partialTracePoly_coeff] at hc
  rw [hc]
  set q : ℤ := (Fintype.card F : ℤ)
  have h1 : q ^ (2 * r + 2) * (2 * q ^ (n - r) - 1 - q) =
      2 * q ^ (n + r + 2) - (1 + q) * q ^ (2 * r + 2) := by
    rw [show q ^ (2 * r + 2) * (2 * q ^ (n - r) - 1 - q) =
        2 * (q ^ (2 * r + 2) * q ^ (n - r)) - (1 + q) * q ^ (2 * r + 2) by ring,
      ← pow_add, show 2 * r + 2 + (n - r) = n + r + 2 by omega]
  have h2 : q ^ (2 * r + 1) * (q ^ (n - r) - 1) ^ 2 =
      q ^ (2 * r + 1) - 2 * q ^ (n + r + 1) + q ^ (2 * n + 1) := by
    rw [show q ^ (2 * r + 1) * (q ^ (n - r) - 1) ^ 2 =
        q ^ (2 * r + 1) * (q ^ (n - r)) ^ 2 - 2 * (q ^ (2 * r + 1) * q ^ (n - r)) +
          q ^ (2 * r + 1) by ring,
      ← pow_mul, mul_comm (n - r) 2, ← pow_add, ← pow_add,
      show 2 * r + 1 + 2 * (n - r) = 2 * n + 1 by omega,
      show 2 * r + 1 + (n - r) = n + r + 1 by omega]
    ring
  rw [mul_assoc, h1, mul_assoc _ (q ^ (2 * r + 1)), h2]

/-- Square-matrix three-term cardinality recurrence for $k < n$ and $2 \le r \le n + 1$. -/
theorem partialTraceCard_sq_rec {F : Type*} [Field F] [Fintype F]
    {n r k : ℕ} (hkn : k < n) (hr2 : 2 ≤ r) (hrn : r ≤ n + 1) (α : F) :
    (partialTraceCard F n n r k α : ℤ) =
      (partialTraceCard F (n - 1) (n - 1) r k α : ℤ) * (Fintype.card F : ℤ) ^ (2 * r) +
        (partialTraceCard F (n - 1) (n - 1) (r - 1) k α : ℤ) *
          (Fintype.card F : ℤ) ^ (2 * r - 2) *
          (2 * (Fintype.card F : ℤ) ^ (n + 1 - r) - 1 - (Fintype.card F : ℤ)) +
        (partialTraceCard F (n - 1) (n - 1) (r - 2) k α : ℤ) *
          (Fintype.card F : ℤ) ^ (2 * r - 3) *
          ((Fintype.card F : ℤ) ^ (n + 1 - r) - 1) ^ 2 := by
  cases n with
  | zero => omega
  | succ m =>
    rcases r with _ | _ | t
    · omega
    · omega
    · simpa only [Nat.succ_eq_add_one, Nat.add_sub_cancel,
        show t + 1 + 1 = t + 2 by omega, show t + 2 - 1 = t + 1 by omega,
        show t + 2 - 2 = t by omega, show 2 * (t + 2) - 2 = 2 * t + 2 by omega,
        show 2 * (t + 2) - 3 = 2 * t + 1 by omega,
        show m + 1 + 1 - (t + 2) = m - t by omega] using
        partialTraceCard_succ_sq_add_two (F := F) (by omega : k ≤ m) (by omega : t ≤ m) α

/-- Rational square-matrix three-term cardinality recurrence valid for all $k < n$ and $2 \le r$. -/
theorem partialTraceCard_sq_rec_rat {F : Type*} [Field F] [Fintype F]
    {n r k : ℕ} (hkn : k < n) (hr2 : 2 ≤ r) (α : F) :
    (partialTraceCard F n n r k α : ℚ) =
      (partialTraceCard F (n - 1) (n - 1) r k α : ℚ) * (Fintype.card F : ℚ) ^ (2 * r) +
        (partialTraceCard F (n - 1) (n - 1) (r - 1) k α : ℚ) *
          (Fintype.card F : ℚ) ^ (2 * r - 2) *
          (2 * (Fintype.card F : ℚ) ^ ((n : ℤ) - r + 1) - 1 - (Fintype.card F : ℚ)) +
        (partialTraceCard F (n - 1) (n - 1) (r - 2) k α : ℚ) *
          (Fintype.card F : ℚ) ^ (2 * r - 3) *
          ((Fintype.card F : ℚ) ^ ((n : ℤ) - r + 1) - 1) ^ 2 := by
  rcases le_or_gt r (n + 1) with hrn | hnr
  · have h := congrArg (Int.cast : ℤ → ℚ) (partialTraceCard_sq_rec hkn hr2 hrn α)
    simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
      Int.cast_ofNat, Int.cast_one] at h
    rwa [← show ((n + 1 - r : ℕ) : ℤ) = (n : ℤ) - r + 1 by omega, zpow_natCast]
  · simp [partialTraceCard_eq_zero_of_lt_left (by omega : n < r),
      partialTraceCard_eq_zero_of_lt_left (by omega : n - 1 < r),
      partialTraceCard_eq_zero_of_lt_left (by omega : n - 1 < r - 1),
      partialTraceCard_eq_zero_of_lt_left (by omega : n - 1 < r - 2)]

/-- Square-matrix polynomial recurrence for `Matrix.traceDiffPoly` when $k \le n$. -/
theorem traceDiffPoly_succ_sq {F : Type*} [Field F] [Fintype F]
    {n k : ℕ} (hkn : k ≤ n) :
    traceDiffPoly F (n + 1) (n + 1) k =
      (1 - Polynomial.X) * (1 - Polynomial.C (Fintype.card F : ℤ) * Polynomial.X) *
          (traceDiffPoly F n n k).comp
            (Polynomial.C ((Fintype.card F : ℤ) ^ 2) * Polynomial.X) +
        2 * Polynomial.C ((Fintype.card F : ℤ) ^ (n + 1)) * Polynomial.X * (1 - Polynomial.X) *
          (traceDiffPoly F n n k).comp
            (Polynomial.C (Fintype.card F : ℤ) * Polynomial.X) +
        Polynomial.C ((Fintype.card F : ℤ) ^ (2 * n + 1)) * Polynomial.X ^ 2 *
          traceDiffPoly F n n k := by
  rw [traceDiffPoly_eq_sub, traceDiffPoly_eq_sub, Polynomial.sub_comp, Polynomial.sub_comp,
    partialTracePoly_succ_sq hkn 0, partialTracePoly_succ_sq hkn 1]; ring

/-- Shifted square-matrix polynomial recurrence for `Matrix.traceDiffPoly` when $k < n$. -/
theorem traceDiffPoly_sq_rec {F : Type*} [Field F] [Fintype F]
    {n k : ℕ} (hkn : k < n) :
    traceDiffPoly F n n k =
      (1 - Polynomial.X) * (1 - Polynomial.C (Fintype.card F : ℤ) * Polynomial.X) *
          (traceDiffPoly F (n - 1) (n - 1) k).comp
            (Polynomial.C ((Fintype.card F : ℤ) ^ 2) * Polynomial.X) +
        2 * Polynomial.C ((Fintype.card F : ℤ) ^ n) * Polynomial.X * (1 - Polynomial.X) *
          (traceDiffPoly F (n - 1) (n - 1) k).comp
            (Polynomial.C (Fintype.card F : ℤ) * Polynomial.X) +
        Polynomial.C ((Fintype.card F : ℤ) ^ (2 * n - 1)) * Polynomial.X ^ 2 *
          traceDiffPoly F (n - 1) (n - 1) k := by
  cases n with
  | zero => omega
  | succ m =>
    simpa only [Nat.succ_eq_add_one, Nat.add_sub_cancel, show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
      using traceDiffPoly_succ_sq (F := F) (by omega : k ≤ m)

end SquareRecurrence

section SquareGeneratingFunctionAndMainTheorem

/-- Explicit $1 \times 1$ rank generating polynomial $A_1(X) = 1 + (q - 1) X$ for $q \ge 1$. -/
theorem rankPoly_one_sq {q : ℕ} (hq : 1 ≤ q) :
    rankPoly q 1 1 = 1 + Polynomial.C ((q : ℤ) - 1) * Polynomial.X := by
  rw [rankPoly_def]
  simp only [min_self, Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, rankCount_zero_rank, Nat.cast_one, Polynomial.monomial_zero_left, map_one]
  congr 1
  rw [rankCount_def, qBinom_self, one_mul, one_mul, cardGL_one, Nat.cast_sub hq, Nat.cast_one,
    ← pow_one Polynomial.X, Polynomial.C_mul_X_pow_eq_monomial]

/-- Explicit $2 \times 2$ rank generating polynomial
$A_2(X) = 1 + (q^2 - 1)((q + 1) X + (q^2 - q) X^2)$ for $q \ge 1$. -/
theorem rankPoly_two_sq {q : ℕ} (hq : 1 ≤ q) :
    rankPoly q 2 2 = 1 + Polynomial.C ((q : ℤ) ^ 2 - 1) *
      (Polynomial.C ((q : ℤ) + 1) * Polynomial.X +
        Polynomial.C ((q : ℤ) ^ 2 - (q : ℤ)) * Polynomial.X ^ 2) := by
  rw [rankPoly_def]
  simp only [min_self, Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, rankCount_zero_rank, Nat.cast_one, Polynomial.monomial_zero_left, map_one]
  have hrc1 : (rankCount q 2 2 1 : ℤ) = ((q : ℤ) ^ 2 - 1) * ((q : ℤ) + 1) := by
    rw [rankCount_def, qBinom_one_right, cardGL_one]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      pow_one, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hq]; ring
  have hrc2 : (rankCount q 2 2 2 : ℤ) = ((q : ℤ) ^ 2 - 1) * ((q : ℤ) ^ 2 - (q : ℤ)) := by
    rw [rankCount_def, qBinom_self, one_mul, one_mul, cardGL_def]
    simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul, pow_zero,
      pow_one, Nat.cast_mul, Nat.cast_sub (Nat.one_le_pow 2 q hq),
      Nat.cast_sub (sq q ▸ Nat.le_mul_self q), Nat.cast_pow, Nat.cast_one]
  rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, pow_one, hrc1,
    hrc2]
  simp only [map_mul, map_sub, map_add, map_pow, map_one]; ring

private lemma one_sub_mul_qPochhammer_comp (q : ℤ) (k : ℕ) :
    (1 - Polynomial.X) * (qPochhammerPoly q k).comp (Polynomial.C q * Polynomial.X) =
      qPochhammerPoly q k * (1 - Polynomial.C (q ^ k) * Polynomial.X) := by
  rw [← qPochhammerPoly_succ, qPochhammerPoly_def, qPochhammerPoly_def, Polynomial.prod_comp,
    Finset.prod_range_succ' _ k, mul_comm, pow_zero, Polynomial.C_1, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Polynomial.sub_comp, Polynomial.one_comp, Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.X_comp, ← mul_assoc, ← Polynomial.C_mul, ← pow_succ]

private lemma one_sub_mul_one_sub_qPochhammer_comp (q : ℤ) (k : ℕ) :
    (1 - Polynomial.X) * (1 - Polynomial.C q * Polynomial.X) *
        (qPochhammerPoly q k).comp (Polynomial.C (q ^ 2) * Polynomial.X) =
      qPochhammerPoly q k * (1 - Polynomial.C (q ^ k) * Polynomial.X) *
        (1 - Polynomial.C (q ^ (k + 1)) * Polynomial.X) := by
  have h1 : (qPochhammerPoly q k).comp (Polynomial.C (q ^ 2) * Polynomial.X) =
      ((qPochhammerPoly q k).comp (Polynomial.C q * Polynomial.X)).comp
        (Polynomial.C q * Polynomial.X) := by rw [comp_C_mul_X_assoc, ← sq]
  have h2 : (1 - Polynomial.C q * Polynomial.X) *
        ((qPochhammerPoly q k).comp (Polynomial.C q * Polynomial.X)).comp
          (Polynomial.C q * Polynomial.X) =
      ((1 - Polynomial.X) * (qPochhammerPoly q k).comp (Polynomial.C q * Polynomial.X)).comp
        (Polynomial.C q * Polynomial.X) := by
    rw [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.one_comp, Polynomial.X_comp]
  rw [h1, mul_assoc, h2, one_sub_mul_qPochhammer_comp, Polynomial.mul_comp, Polynomial.sub_comp,
    Polynomial.one_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
    ← mul_assoc (Polynomial.C (q ^ k)), ← Polynomial.C_mul, ← pow_succ,
    ← mul_assoc, one_sub_mul_qPochhammer_comp, mul_assoc]

/-- Square-matrix generating-function theorem: for $k \le n$,
$g_{n \times n, k}(X) = (X; |F|)_k \, A_{(n - k) \times (n - k)}(|F|^k X)$. -/
theorem traceDiffPoly_sq_eq {F : Type*} [Field F] [Fintype F] {n k : ℕ} (hkn : k ≤ n) :
    traceDiffPoly F n n k = qPochhammerPoly (Fintype.card F : ℤ) k *
      (rankPoly (Fintype.card F) (n - k) (n - k)).comp
        (Polynomial.C ((Fintype.card F : ℤ) ^ k) * Polynomial.X) := by
  induction n, hkn using Nat.le_induction with
  | base =>
    rw [Nat.sub_self, rankPoly_zero_left, Polynomial.one_comp, mul_one]
    exact traceDiffPoly_sq_self k
  | succ m hkm ih =>
    rw [traceDiffPoly_succ_sq hkm, ih, Polynomial.mul_comp, Polynomial.mul_comp,
      comp_C_mul_X_assoc, comp_C_mul_X_assoc]
    set q : ℤ := (Fintype.card F : ℤ)
    let R := rankPoly (Fintype.card F) (m - k) (m - k)
    have hs1 : (1 - Polynomial.X) * (1 - Polynomial.C q * Polynomial.X) *
          ((qPochhammerPoly q k).comp (Polynomial.C (q ^ 2) * Polynomial.X) *
            R.comp (Polynomial.C (q ^ k * q ^ 2) * Polynomial.X)) =
        qPochhammerPoly q k * ((1 - Polynomial.C (q ^ k) * Polynomial.X) *
          (1 - Polynomial.C (q ^ (k + 1)) * Polynomial.X) *
            (R.comp (Polynomial.C (q ^ 2) * Polynomial.X)).comp
              (Polynomial.C (q ^ k) * Polynomial.X)) := by
      rw [comp_C_mul_X_assoc, mul_comm (q ^ 2), ← mul_assoc, one_sub_mul_one_sub_qPochhammer_comp]
      ring
    have hs2 : 2 * Polynomial.C (q ^ (m + 1)) * Polynomial.X * (1 - Polynomial.X) *
          ((qPochhammerPoly q k).comp (Polynomial.C q * Polynomial.X) *
            R.comp (Polynomial.C (q ^ k * q) * Polynomial.X)) =
        qPochhammerPoly q k * (2 * Polynomial.C (q ^ (m - k + 1)) *
          (Polynomial.C (q ^ k) * Polynomial.X) * (1 - Polynomial.C (q ^ k) * Polynomial.X) *
            (R.comp (Polynomial.C q * Polynomial.X)).comp
              (Polynomial.C (q ^ k) * Polynomial.X)) := by
      rw [comp_C_mul_X_assoc, mul_comm q (q ^ k),
        show 2 * Polynomial.C (q ^ (m + 1)) * Polynomial.X * (1 - Polynomial.X) *
            ((qPochhammerPoly q k).comp (Polynomial.C q * Polynomial.X) *
              R.comp (Polynomial.C (q ^ k * q) * Polynomial.X)) =
          2 * Polynomial.C (q ^ (m + 1)) * Polynomial.X *
            ((1 - Polynomial.X) * (qPochhammerPoly q k).comp (Polynomial.C q * Polynomial.X)) *
            R.comp (Polynomial.C (q ^ k * q) * Polynomial.X) by ring,
        one_sub_mul_qPochhammer_comp, show Polynomial.C (q ^ (m + 1)) =
          Polynomial.C (q ^ (m - k + 1)) * Polynomial.C (q ^ k) by
        rw [← Polynomial.C_mul, ← pow_add, show m - k + 1 + k = m + 1 by omega]]; ring
    have hs3 : Polynomial.C (q ^ (2 * m + 1)) * Polynomial.X ^ 2 *
          (qPochhammerPoly q k * R.comp (Polynomial.C (q ^ k) * Polynomial.X)) =
        qPochhammerPoly q k * (Polynomial.C (q ^ (2 * (m - k) + 1)) *
          (Polynomial.C (q ^ k) * Polynomial.X) ^ 2 *
            R.comp (Polynomial.C (q ^ k) * Polynomial.X)) := by
      rw [show Polynomial.C (q ^ (2 * m + 1)) =
          Polynomial.C (q ^ (2 * (m - k) + 1)) * Polynomial.C (q ^ k) ^ 2 by
        rw [← Polynomial.C_pow, ← Polynomial.C_mul, ← pow_mul, ← pow_add,
          show 2 * (m - k) + 1 + k * 2 = 2 * m + 1 by omega]]; ring
    rw [hs1, hs2, hs3, ← mul_add, ← mul_add, Nat.succ_sub hkm]
    congr 1
    have hrec := congrArg (fun P : Polynomial ℤ ↦ P.comp (Polynomial.C (q ^ k) * Polynomial.X))
      (rankPoly_succ_sq (q := Fintype.card F) Fintype.card_pos (m - k))
    have h2C : (2 : Polynomial ℤ) = Polynomial.C 2 := rfl
    rw [h2C] at hrec
    simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.one_comp,
      Polynomial.X_comp, Polynomial.C_comp, Polynomial.pow_comp] at hrec
    rw [← h2C, show Polynomial.C q * (Polynomial.C (q ^ k) * Polynomial.X) =
      Polynomial.C (q ^ (k + 1)) * Polynomial.X by
        rw [← mul_assoc, ← Polynomial.C_mul, ← pow_succ']] at hrec
    simpa only [Nat.succ_eq_add_one] using hrec.symm

/-- Product form for $g_{(k+1) \times (k+1), k}(X)$ in terms of `rankPoly`. -/
theorem traceDiffPoly_succ_self_eq_mul_rankPoly {F : Type*} [Field F] [Fintype F] (k : ℕ) :
    traceDiffPoly F (k + 1) (k + 1) k = qPochhammerPoly (Fintype.card F : ℤ) k *
      (rankPoly (Fintype.card F) 1 1).comp
        (Polynomial.C ((Fintype.card F : ℤ) ^ k) * Polynomial.X) := by
  simpa only [Nat.add_sub_cancel_left] using traceDiffPoly_sq_eq (F := F) (by omega : k ≤ k + 1)

/-- Explicit formula for $g_{(k+1) \times (k+1), k}(X)$:
$g_{(k+1) \times (k+1), k}(X) = (X; |F|)_k (1 + (|F| - 1) |F|^k X)$. -/
theorem traceDiffPoly_succ_self_eq {F : Type*} [Field F] [Fintype F] (k : ℕ) :
    traceDiffPoly F (k + 1) (k + 1) k = qPochhammerPoly (Fintype.card F : ℤ) k *
      (1 + Polynomial.C (((Fintype.card F : ℤ) - 1) * (Fintype.card F : ℤ) ^ k) *
        Polynomial.X) := by
  rw [traceDiffPoly_succ_self_eq_mul_rankPoly, rankPoly_one_sq Fintype.card_pos,
    Polynomial.add_comp, Polynomial.one_comp, Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.X_comp, ← mul_assoc, ← Polynomial.C_mul]

/-- Product form for $g_{(k+2) \times (k+2), k}(X)$ in terms of `rankPoly`. -/
theorem traceDiffPoly_succ_succ_self_eq_mul_rankPoly {F : Type*} [Field F] [Fintype F] (k : ℕ) :
    traceDiffPoly F (k + 2) (k + 2) k = qPochhammerPoly (Fintype.card F : ℤ) k *
      (rankPoly (Fintype.card F) 2 2).comp
        (Polynomial.C ((Fintype.card F : ℤ) ^ k) * Polynomial.X) := by
  simpa only [Nat.add_sub_cancel_left] using
    traceDiffPoly_sq_eq (F := F) (by omega : k ≤ k + 2)

/-- Explicit formula for $g_{(k+2) \times (k+2), k}(X)$:
$g_{(k+2) \times (k+2), k}(X) =
(X; |F|)_k (1 + (|F|^2 - 1)((|F| + 1) |F|^k X + (|F|^2 - |F|) |F|^{2k} X^2))$. -/
theorem traceDiffPoly_succ_succ_self_eq {F : Type*} [Field F] [Fintype F] (k : ℕ) :
    traceDiffPoly F (k + 2) (k + 2) k = qPochhammerPoly (Fintype.card F : ℤ) k *
      (1 + Polynomial.C ((Fintype.card F : ℤ) ^ 2 - 1) *
        (Polynomial.C ((Fintype.card F : ℤ) ^ k) * Polynomial.X *
            Polynomial.C ((Fintype.card F : ℤ) + 1) +
          (Polynomial.C ((Fintype.card F : ℤ) ^ k) * Polynomial.X) ^ 2 *
            Polynomial.C ((Fintype.card F : ℤ) ^ 2 - (Fintype.card F : ℤ)))) := by
  rw [traceDiffPoly_succ_succ_self_eq_mul_rankPoly, rankPoly_two_sq Fintype.card_pos,
    Polynomial.add_comp, Polynomial.one_comp, Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.add_comp, Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.C_comp, Polynomial.X_comp, Polynomial.pow_comp, Polynomial.X_comp]
  congr 2; ring

/-- Closed-form alternating sum for `Matrix.traceDiff` on square matrices when $k \le n$. -/
theorem traceDiff_sq_eq {F : Type*} [Field F] [Fintype F] {n r k : ℕ} (hkn : k ≤ n) :
    traceDiff F n n r k = ∑ i ∈ Finset.range (r + 1),
      (-1 : ℤ) ^ i * (Fintype.card F : ℤ) ^ (i.choose 2 + k * (r - i)) *
        qBinom (Fintype.card F : ℤ) k i *
        (rankCount (Fintype.card F) (n - k) (n - k) (r - i) : ℤ) := by
  rw [traceDiff_eq_traceDiffFormula hkn hkn, traceDiffFormula_def]

/-- Restricted-range alternating sum for `Matrix.traceDiff` on square matrices over
$\max(0, r - (n - k)) \le i \le \min(r, k)$ when $k \le n$. -/
theorem traceDiff_sq_eq_sum_Icc {F : Type*} [Field F] [Fintype F] {n r k : ℕ} (hkn : k ≤ n) :
    traceDiff F n n r k = ∑ i ∈ Finset.Icc (r - (n - k)) (min r k),
      (-1 : ℤ) ^ i * (Fintype.card F : ℤ) ^ (i.choose 2 + k * (r - i)) *
        qBinom (Fintype.card F : ℤ) k i *
        (rankCount (Fintype.card F) (n - k) (n - k) (r - i) : ℤ) := by
  rw [traceDiff_eq_sum_Icc_of_le (F := F) hkn (le_refl n), show k + r - n = r - (n - k) by omega]

/-- Main theorem (rational $f^1_{n, r, k}$ formula) for square matrices when $k \le n$. -/
theorem partialTraceCard_sq_one_rat {F : Type*} [Field F] [Fintype F]
    {n r k : ℕ} (hkn : k ≤ n) :
    (partialTraceCard F n n r k 1 : ℚ) =
      ((rankCount (Fintype.card F) n n r : ℤ) -
        ∑ i ∈ Finset.range (r + 1),
          (-1 : ℤ) ^ i * (Fintype.card F : ℤ) ^ (i.choose 2 + k * (r - i)) *
            qBinom (Fintype.card F : ℤ) k i *
            (rankCount (Fintype.card F) (n - k) (n - k) (r - i) : ℤ) : ℚ) /
        (Fintype.card F : ℚ) := by
  rw [partialTraceCard_one_rat, traceDiff_sq_eq hkn]

/-- Main theorem (rational $f^0_{n, r, k}$ formula) for square matrices when $k \le n$. -/
theorem partialTraceCard_sq_zero_rat {F : Type*} [Field F] [Fintype F]
    {n r k : ℕ} (hkn : k ≤ n) :
    (partialTraceCard F n n r k 0 : ℚ) =
      ((rankCount (Fintype.card F) n n r : ℤ) +
        ((Fintype.card F : ℤ) - 1) *
          ∑ i ∈ Finset.range (r + 1),
            (-1 : ℤ) ^ i * (Fintype.card F : ℤ) ^ (i.choose 2 + k * (r - i)) *
              qBinom (Fintype.card F : ℤ) k i *
              (rankCount (Fintype.card F) (n - k) (n - k) (r - i) : ℤ) : ℚ) /
        (Fintype.card F : ℚ) := by
  rw [partialTraceCard_zero_rat, traceDiff_sq_eq hkn]

/-- Main theorem (rational generating polynomial $f^1_{n, k}(X)$) for square matrices when
$k \le n$. -/
theorem partialTracePoly_sq_one_rat {F : Type*} [Field F] [Fintype F]
    {n k : ℕ} (hkn : k ≤ n) :
    (partialTracePoly F n n k 1).map (Int.castRingHom ℚ) =
      Polynomial.C ((Fintype.card F : ℚ)⁻¹) *
        ((rankPoly (Fintype.card F) n n - qPochhammerPoly (Fintype.card F : ℤ) k *
          (rankPoly (Fintype.card F) (n - k) (n - k)).comp
            (Polynomial.C ((Fintype.card F : ℤ) ^ k) * Polynomial.X)).map
          (Int.castRingHom ℚ)) := by
  rw [partialTracePoly_one_rat, traceDiffPoly_sq_eq hkn]

/-- Main theorem (rational generating polynomial $f^0_{n, k}(X)$) for square matrices when
$k \le n$. -/
theorem partialTracePoly_sq_zero_rat {F : Type*} [Field F] [Fintype F]
    {n k : ℕ} (hkn : k ≤ n) :
    (partialTracePoly F n n k 0).map (Int.castRingHom ℚ) =
      Polynomial.C ((Fintype.card F : ℚ)⁻¹) *
        ((rankPoly (Fintype.card F) n n +
          Polynomial.C ((Fintype.card F : ℤ) - 1) *
            (qPochhammerPoly (Fintype.card F : ℤ) k *
              (rankPoly (Fintype.card F) (n - k) (n - k)).comp
                (Polynomial.C ((Fintype.card F : ℤ) ^ k) * Polynomial.X))).map
          (Int.castRingHom ℚ)) := by
  rw [partialTracePoly_zero_rat, traceDiffPoly_sq_eq hkn]

end SquareGeneratingFunctionAndMainTheorem

section SpecialCasesAndWitnesses

/-- Specialization at $k = 1$: for $1 \le n$ and $1 \le r$,
$g_{n, r, 1} = q^r \, \mathrm{rankCount}(q, n - 1, n - 1, r) -
q^{r - 1} \, \mathrm{rankCount}(q, n - 1, n - 1, r - 1)$. -/
theorem traceDiff_sq_one {F : Type*} [Field F] [Fintype F] {n r : ℕ}
    (hn : 1 ≤ n) (hr : 1 ≤ r) :
    traceDiff F n n r 1 =
      (Fintype.card F : ℤ) ^ r * (rankCount (Fintype.card F) (n - 1) (n - 1) r : ℤ) -
        (Fintype.card F : ℤ) ^ (r - 1) *
          (rankCount (Fintype.card F) (n - 1) (n - 1) (r - 1) : ℤ) := by
  cases r with
  | zero => omega
  | succ s =>
    rw [traceDiff_sq_eq hn, Finset.sum_range_succ' _ (s + 1), Finset.sum_range_succ' _ s,
      Finset.sum_eq_zero fun i _ ↦ by
        rw [qBinom_eq_zero_of_lt _ (by omega : 1 < i + 1 + 1), mul_zero, zero_mul],
      zero_add]
    simp only [Nat.sub_zero, one_mul, zero_add, pow_zero, qBinom_zero_right, mul_one,
      Nat.add_sub_cancel, pow_one, qBinom_self, show (1 : ℕ).choose 2 = 0 from rfl,
      show (0 : ℕ).choose 2 = 0 from rfl]
    ring

private lemma choose_two_add_mul_add_choose_two (a b : ℕ) :
    a.choose 2 + a * b + b.choose 2 = (a + b).choose 2 := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega, show (2 : ℕ) = 1 + 1 from rfl,
      Nat.choose_succ_succ', Nat.choose_one_right, Nat.choose_succ_succ', Nat.choose_one_right,
      show (1 + 1 : ℕ) = 2 from rfl]
    have hmul : (a + 1) * b = a * b + b := by ring
    omega

private lemma cardGL_cast_eq_pow_mul_prod {q m : ℕ} (hq : 1 ≤ q) :
    (cardGL q m : ℤ) =
      (q : ℤ) ^ (m.choose 2) * ∏ t ∈ Finset.Icc 1 m, ((q : ℤ) ^ t - 1) := by
  rw [cardGL_def, Nat.cast_prod]
  have hterm : ∀ i ∈ Finset.range m,
      ((q ^ m - q ^ i : ℕ) : ℤ) = (q : ℤ) ^ i * ((q : ℤ) ^ (m - i) - 1) := fun i hi ↦ by
    have him : i < m := Finset.mem_range.mp hi
    rw [Nat.cast_sub (Nat.pow_le_pow_right hq him.le), Nat.cast_pow, Nat.cast_pow, mul_sub,
      mul_one, ← pow_add, Nat.add_sub_of_le him.le]
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    Finset.sum_range_id, ← Nat.choose_two_right]
  congr 1
  exact Finset.prod_bij (fun i _ ↦ m - i)
    (fun _ hi ↦ Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hi; omega))
    (fun _ hi _ hj _ ↦ by
      have hi' := Finset.mem_range.mp hi; have hj' := Finset.mem_range.mp hj; omega)
    (fun t ht ↦ ⟨m - t, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp ht; omega), by
      have := Finset.mem_Icc.mp ht; omega⟩)
    (fun _ _ ↦ rfl)

/-- Li--Hu full-rank formula: for $k \le n$,
$g_{n, n, k} = (-1)^k |F|^{\binom{n}{2}} \prod_{t=1}^{n - k} (|F|^t - 1)$. -/
theorem traceDiff_sq_rank_self {F : Type*} [Field F] [Fintype F] {n k : ℕ} (hkn : k ≤ n) :
    traceDiff F n n n k =
      (-1 : ℤ) ^ k * (Fintype.card F : ℤ) ^ (n.choose 2) *
        ∏ t ∈ Finset.Icc 1 (n - k), ((Fintype.card F : ℤ) ^ t - 1) := by
  rw [traceDiff_sq_eq_sum_Icc hkn, show n - (n - k) = k by omega, show min n k = k by omega,
    Finset.Icc_self, Finset.sum_singleton, qBinom_self, mul_one, rankCount_def, qBinom_self,
    one_mul, one_mul, cardGL_cast_eq_pow_mul_prod Fintype.card_pos,
    ← mul_assoc _ ((Fintype.card F : ℤ) ^ ((n - k).choose 2)),
    mul_assoc ((-1 : ℤ) ^ k), ← pow_add,
    show k.choose 2 + k * (n - k) + (n - k).choose 2 = n.choose 2 by
      have := choose_two_add_mul_add_choose_two k (n - k); rwa [Nat.add_sub_of_le hkn] at this]

/-- Character-sum Li--Hu formula into an arbitrary integral domain $K$: for any non-trivial
additive character $\psi : F \to K$ and $A \in M_n(F)$,
$\sum_{\mathrm{rank}(X) = n} \psi(\mathrm{Tr}(A X)) =
(-1)^{\mathrm{rank}(A)} |F|^{\binom{n}{2}} \prod_{t=1}^{n - \mathrm{rank}(A)} (|F|^t - 1)$. -/
theorem sum_addChar_trace_mul_rank_self {F K : Type*} [Field F] [Fintype F]
    [CommRing K] [IsDomain K] {ψ : AddChar F K} (hψ : ψ ≠ 1)
    {n : ℕ} (A : Matrix (Fin n) (Fin n) F) :
    ∑ X ∈ Finset.univ.filter (fun X : Matrix (Fin n) (Fin n) F ↦ X.rank = n),
        ψ (A * X).trace =
      (-1 : K) ^ A.rank * (Fintype.card F : K) ^ (n.choose 2) *
        ∏ t ∈ Finset.Icc 1 (n - A.rank), ((Fintype.card F : K) ^ t - 1) := by
  rw [sum_addChar_trace_mul hψ A n, traceDiff_sq_rank_self A.rank_le_height]; push_cast; rfl

/-- Complex-unit character-sum Li--Hu formula for $\mathrm{GL}_n(F)$. -/
theorem sum_addChar_units_trace_mul_rank_self {F : Type*} [Field F] [Fintype F]
    {ψ : AddChar F ℂˣ} (hψ : ψ ≠ 1) {n : ℕ} (A : Matrix (Fin n) (Fin n) F) :
    ∑ X ∈ Finset.univ.filter (fun X : Matrix (Fin n) (Fin n) F ↦ X.rank = n),
        ((ψ (A * X).trace : ℂˣ) : ℂ) =
      (-1 : ℂ) ^ A.rank * (Fintype.card F : ℂ) ^ (n.choose 2) *
        ∏ t ∈ Finset.Icc 1 (n - A.rank), ((Fintype.card F : ℂ) ^ t - 1) :=
  sum_addChar_trace_mul_rank_self (units_compAddChar_ne_one hψ) A

/-- Concrete witness over $\mathbb{F}_3$: $g_{3, 3, 1} = -432$. -/
theorem traceDiff_three_three_three_one_zmod_three : traceDiff (ZMod 3) 3 3 3 1 = -432 := by
  rw [traceDiff_sq_rank_self (by omega), ZMod.card]; decide

/-- Concrete witness over $\mathbb{F}_3$: $g_{3, 2, 1} = 336$. -/
theorem traceDiff_three_three_two_one_zmod_three : traceDiff (ZMod 3) 3 3 2 1 = 336 := by
  rw [traceDiff_sq_one (by omega) (by omega), ZMod.card]; decide

/-- Concrete witness over $\mathbb{F}_3$: $f^0_{3, 3, 1} = 3456$ and $f^1_{3, 3, 1} = 3888$. -/
theorem partialTraceCard_three_three_three_one_zmod_three :
    partialTraceCard (ZMod 3) 3 3 3 1 0 = 3456 ∧
      partialTraceCard (ZMod 3) 3 3 3 1 1 = 3888 := by
  have h1 := partialTraceCard_one_mul_card (F := ZMod 3) 3 3 3 1
  have h0 := partialTraceCard_zero_mul_card (F := ZMod 3) 3 3 3 1
  rw [traceDiff_three_three_three_one_zmod_three, ZMod.card,
    show rankCount 3 3 3 3 = 11232 by decide] at h1 h0
  omega

/-- Concrete non-vacuity witness for the complex-unit character-sum formula over $\mathbb{F}_3$
with a $3 \times 3$ rank-$1$ matrix $A$. -/
theorem sum_addChar_units_rank_three_zmod_three :
    ∃ (ψ : AddChar (ZMod 3) ℂˣ) (A : Matrix (Fin 3) (Fin 3) (ZMod 3)),
      ψ ≠ 1 ∧ A.rank = 1 ∧
        (∑ X ∈ Finset.univ.filter (fun X : Matrix (Fin 3) (Fin 3) (ZMod 3) ↦ X.rank = 3),
            ((ψ (A * X).trace : ℂˣ) : ℂ) = -432) ∧
        (∑ X ∈ Finset.univ.filter (fun X : Matrix (Fin 3) (Fin 3) (ZMod 3) ↦ X.rank = 2),
            ((ψ (A * X).trace : ℂˣ) : ℂ) = 336) := by
  let ω : ℂ := (-1 + Complex.I * Real.sqrt 3) / 2
  have hω3 : ω ^ 3 = 1 := by
    have hs : (Complex.I * Real.sqrt 3) ^ 2 = -3 := by
      rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [show ω ^ 3 = ((-1 + 3 * (Complex.I * Real.sqrt 3) - 3 * (Complex.I * Real.sqrt 3) ^ 2 +
        (Complex.I * Real.sqrt 3) ^ 2 * (Complex.I * Real.sqrt 3)) / 8) by simp only [ω]; ring, hs]
    ring
  have hω0 : ω ≠ 0 := fun h0 ↦ by rw [h0, zero_pow (by norm_num)] at hω3; norm_num at hω3
  let ψ : AddChar (ZMod 3) ℂˣ := AddChar.zmodChar 3 (Units.ext hω3 : Units.mk0 ω hω0 ^ 3 = 1)
  have hψ : ψ ≠ 1 := fun h ↦ by
    have h1 := congrArg (fun z : ℂˣ ↦ (z : ℂ).re) (DFunLike.congr_fun h 1)
    have hre : (ψ 1 : ℂ).re = -1 / 2 := by
      simp only [ψ, AddChar.zmodChar_apply, ZMod.val_one, pow_one, Units.val_mk0, ω]; norm_num
    simp only [one_apply, Units.val_one, Complex.one_re, hre] at h1; norm_num at h1
  let A : Matrix (Fin 3) (Fin 3) (ZMod 3) := rankNormalForm (ZMod 3) 3 3 1
  have hA : A.rank = 1 := rankNormalForm_rank (by omega : 1 ≤ min 3 3)
  refine ⟨ψ, A, hψ, hA, ?_, ?_⟩
  · rw [sum_addChar_units_trace_mul_rank_self hψ A, hA, ZMod.card]
    simp [Finset.prod_Icc_succ_top]; norm_num
  · rw [sum_addChar_units_trace_mul_sq hψ A 2, hA]
    exact_mod_cast traceDiff_three_three_two_one_zmod_three

end SpecialCasesAndWitnesses

end Papers.arxiv_2407_14273
