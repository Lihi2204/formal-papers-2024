module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramon Códamo, Plamen Koshlukov, "Specht
   property for the graded identities of the pair $(M_2(D), sl_2(D))$", arXiv:2402.13982,
   https://arxiv.org/abs/2402.13982. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_13982.Basis
public import Papers.arxiv_2402_13982.OrderSeq

/-!
# Monomial Order, Shift Endomorphisms, and Subword Factorization on Basis Elements

Formalization of the second half of Section 3 of `main.tex`
(lines 223–410): multiplicity equivalence between sorted `ℕ`-lists and finitely supported maps
`ℕ →₀ ℕ` (`listCountFinsupp`, `sortedListOfFinsupp`), the canonical bijection `xi : BasisIdx ≃ V`,
the induced linear well-order and subword partial well-order `SubwordBasisIdx` on `BasisIdx`,
monotone shift endomorphisms (`\label{comp}`), strict monotonicity under multiplication and
shifts (`\label{mult}`–`\label{mult4}`), subword factorization (`\label{mult5}`), and witnesses.

## Main declarations

- `GradedPair.listCountFinsupp`, `GradedPair.listCountFinsupp_def`,
  `GradedPair.listCountFinsupp_apply`, `GradedPair.listCountFinsupp_nil`,
  `GradedPair.listCountFinsupp_cons`, `GradedPair.listCountFinsupp_append`,
  `GradedPair.listCountFinsupp_map`, `GradedPair.listCountFinsupp_insertionSort`,
  `GradedPair.sum_listCountFinsupp`, `GradedPair.sortedListOfFinsupp`,
  `GradedPair.sortedListOfFinsupp_def`, `GradedPair.pairwise_sortedListOfFinsupp`,
  `GradedPair.count_sortedListOfFinsupp`, `GradedPair.sortedListOfFinsupp_listCountFinsupp`,
  `GradedPair.listCountFinsupp_sortedListOfFinsupp`, `GradedPair.length_sortedListOfFinsupp`.
- `GradedPair.toSeqThree`, `GradedPair.xi`, `GradedPair.xi_of_isPureY`,
  `GradedPair.xi_of_not_isPureY`, `GradedPair.xi_default`, `GradedPair.xi_symm_inl`,
  `GradedPair.xi_symm_inr`, `GradedPair.xi_injective`, `GradedPair.isPureY_iff_xi_isLeft`,
  `GradedPair.BasisIdx.instDecidableIsPureY`, `GradedPair.BasisIdx.instLinearOrder`,
  `GradedPair.BasisIdx.instWellFoundedLT`, `GradedPair.BasisIdx.le_iff_xi_le`,
  `GradedPair.BasisIdx.lt_iff_xi_lt`, `GradedPair.BasisIdx.default_le`,
  `GradedPair.BasisIdx.pureY_lt_not_pureY`, `GradedPair.BasisIdx.lt_of_pureY_iff`,
  `GradedPair.BasisIdx.lt_of_not_pureY_iff`, `GradedPair.basisIdx_isWellOrder`.
- `GradedPair.subwordBasisIdxLE`, `GradedPair.subwordBasisIdxLE_same_class`,
  `GradedPair.SubwordBasisIdx`, `GradedPair.toSubwordBasisIdx`, `GradedPair.ofSubwordBasisIdx`,
  `GradedPair.SubwordBasisIdx.instPartialOrder`,
  `GradedPair.SubwordBasisIdx.instWellQuasiOrderedLE`, `GradedPair.subwordBasisIdx_pwos_tfae`.
- `GradedPair.shiftBasisIdx`, `GradedPair.shiftBasisIdx1`, `GradedPair.shiftBasisIdx2`,
  `GradedPair.shiftBasisIdx1_comp_shiftBasisIdx2`, `GradedPair.shiftBasisIdx_inj`,
  `GradedPair.shiftFreeHom`, `GradedPair.shiftFreeHom1`, `GradedPair.shiftFreeHom2`,
  `GradedPair.shiftQuotientAlgHom`, `GradedPair.shiftQuotientAlgHom1`,
  `GradedPair.shiftQuotientAlgHom2`, `GradedPair.shiftQuotientAlgHom1_comp_shiftQuotientAlgHom2`,
  `GradedPair.xi_shiftBasisIdx`, `GradedPair.xi_shiftBasisIdx1`, `GradedPair.xi_shiftBasisIdx2`.
- `GradedPair.canonMulIdx_default_left`, `GradedPair.canonMulIdx_default_right`,
  `GradedPair.canonMulIdx_lt_of_pureY_left`, `GradedPair.canonMulIdx_le_of_pureY_left`,
  `GradedPair.basisElem_mul_basisElem_of_pureY_left`, `GradedPair.le_canonMulIdx_of_pureY`,
  `GradedPair.le_canonMulIdx_of_pureZ`, `GradedPair.basisElem_mul_basisElem_of_pureZ_right`,
  `GradedPair.canonMulIdx_comm_of_pureY_right`, `GradedPair.canonMulIdx_lt_of_pureY_right`,
  `GradedPair.canonMulIdx_le_of_pureY_right`, `GradedPair.canonMulIdx_lt_of_pureZ_right`,
  `GradedPair.canonMulIdx_le_of_pureZ_right`, `GradedPair.shiftBasisIdx_strictMono`,
  `GradedPair.shiftBasisIdx1_strictMono`, `GradedPair.shiftBasisIdx2_strictMono`.
- `GradedPair.exists_shift_mul_eq_of_subwordBasisIdxLE`,
  `GradedPair.exists_shiftQuotientAlgHom_mul_eq`,
  `GradedPair.exists_shiftQuotientAlgHom_mul_zList_eq`.
- Witnesses: `GradedPair.basisIdx_order_witness`, `GradedPair.comp_shiftBasisIdx_odd_witness`,
  `GradedPair.mult5_even_zDegree_witness`, `GradedPair.mult5_odd_zDegree_witness`.

## Source correspondence

- `main.tex` `\label{xi}` (lines 227–233), `\label{comp}`
  (lines 223–288), `\label{mult}` (lines 292–313), `\label{mult1}` (lines 315–321),
  `\label{mult2}` (lines 323–329), `\label{mult3}` (lines 331–353), `\label{mult4}`
  (lines 357–382), `\label{mult5}` (lines 384–410).
-/

@[expose] public section

namespace Papers.arxiv_2402_13982

namespace GradedPair

/-! ### 1. Multiplicity `Finsupp` <-> Sorted List -/

section MultiplicityFinsupp

/-- Multiplicity vector `ℕ →₀ ℕ` counting occurrences of each natural number in `l`. -/
noncomputable def listCountFinsupp (l : List ℕ) : ℕ →₀ ℕ :=
  (l.map fun i ↦ Finsupp.single i 1).sum

/-- Definitional unfolding of `GradedPair.listCountFinsupp`. -/
theorem listCountFinsupp_def (l : List ℕ) :
    listCountFinsupp l = (l.map fun i ↦ Finsupp.single i 1).sum := rfl

@[simp, grind =] theorem listCountFinsupp_apply (l : List ℕ) (k : ℕ) :
    listCountFinsupp l k = l.count k := by
  induction l with
  | nil => simp [listCountFinsupp_def]
  | cons a t ih =>
    simp only [listCountFinsupp_def, List.map_cons, List.sum_cons, Finsupp.add_apply,
      Finsupp.single_apply, List.count_cons, beq_iff_eq]
    rw [← listCountFinsupp_def, ih]
    by_cases h : a = k
    · subst h; simp [Nat.add_comm]
    · simp [h]

@[simp] theorem listCountFinsupp_nil : listCountFinsupp [] = 0 := by ext k; simp
@[simp] theorem listCountFinsupp_cons (a : ℕ) (l : List ℕ) :
    listCountFinsupp (a :: l) = Finsupp.single a 1 + listCountFinsupp l := by
  simp [listCountFinsupp_def]
theorem listCountFinsupp_append (l₁ l₂ : List ℕ) :
    listCountFinsupp (l₁ ++ l₂) = listCountFinsupp l₁ + listCountFinsupp l₂ := by
  ext k; simp [List.count_append]
theorem listCountFinsupp_map (φ : ℕ ↪o ℕ) (l : List ℕ) :
    listCountFinsupp (l.map φ) = (listCountFinsupp l).embDomain φ.toEmbedding := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp [listCountFinsupp_cons, ih, Finsupp.embDomain_add, Finsupp.embDomain_single]
@[simp] theorem listCountFinsupp_insertionSort (l : List ℕ) :
    listCountFinsupp (l.insertionSort (· ≤ ·)) = listCountFinsupp l := by
  ext k; simp [(List.perm_insertionSort (· ≤ ·) l).count_eq]

/-- Total sum of `listCountFinsupp l` equals `l.length`. -/
theorem sum_listCountFinsupp (l : List ℕ) :
    (listCountFinsupp l).sum (fun _ m ↦ m) = l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [listCountFinsupp_cons, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.sum_single_index rfl, ih, List.length_cons, Nat.add_comm]

private lemma eq_of_listCountFinsupp_eq_of_pairwise {l₁ l₂ : List ℕ}
    (h₁ : l₁.Pairwise (· ≤ ·)) (h₂ : l₂.Pairwise (· ≤ ·))
    (heq : listCountFinsupp l₁ = listCountFinsupp l₂) : l₁ = l₂ := by
  refine (List.perm_iff_count.mpr fun k ↦ ?_).eq_of_pairwise' h₁ h₂
  simpa only [listCountFinsupp_apply] using DFunLike.congr_fun heq k

/-- Canonical nondecreasing list of natural numbers having multiplicity vector `s : ℕ →₀ ℕ`. -/
noncomputable def sortedListOfFinsupp (s : ℕ →₀ ℕ) : List ℕ :=
  (s.support.sort (· ≤ ·)).flatMap fun k ↦ List.replicate (s k) k

/-- Definitional unfolding of `GradedPair.sortedListOfFinsupp`. -/
theorem sortedListOfFinsupp_def (s : ℕ →₀ ℕ) :
    sortedListOfFinsupp s =
      (s.support.sort (· ≤ ·)).flatMap fun k ↦ List.replicate (s k) k := rfl

@[simp] theorem sortedListOfFinsupp_zero : sortedListOfFinsupp 0 = [] := by
  simp [sortedListOfFinsupp_def]

/-- `sortedListOfFinsupp s` is always nondecreasing (`List.Pairwise (· ≤ ·)`). -/
theorem pairwise_sortedListOfFinsupp (s : ℕ →₀ ℕ) :
    (sortedListOfFinsupp s).Pairwise (· ≤ ·) := by
  rw [sortedListOfFinsupp_def, List.pairwise_flatMap]
  refine ⟨fun k _ ↦ List.pairwise_replicate.mpr (Or.inr le_rfl), ?_⟩
  refine (s.support.pairwise_sort (· ≤ ·)).imp fun {a b} hab x hx y hy ↦ ?_
  rw [List.mem_replicate] at hx hy; exact hx.2 ▸ hy.2 ▸ hab

private lemma count_flatMap_replicate_of_nodup : ∀ (l : List ℕ), l.Nodup →
    ∀ (f : ℕ → ℕ) (k : ℕ),
      (l.flatMap fun m ↦ List.replicate (f m) m).count k = if k ∈ l then f k else 0
  | [], _, _, _ => by simp
  | a :: t, hnodup, f, k => by
    have ha_not : a ∉ t := (List.nodup_cons.mp hnodup).1
    rw [List.flatMap_cons, List.count_append,
      count_flatMap_replicate_of_nodup t (List.nodup_cons.mp hnodup).2 f k, List.count_replicate]
    by_cases hka : k = a
    · subst hka; simp [ha_not]
    · simp [hka, Ne.symm hka]

@[simp] theorem count_sortedListOfFinsupp (s : ℕ →₀ ℕ) (k : ℕ) :
    (sortedListOfFinsupp s).count k = s k := by
  rw [sortedListOfFinsupp_def,
    count_flatMap_replicate_of_nodup _ (s.support.sort_nodup (· ≤ ·)) s k]
  simp only [Finset.mem_sort, Finsupp.mem_support_iff, ne_eq]
  by_cases hk : s k = 0 <;> simp [hk]

@[simp] theorem listCountFinsupp_sortedListOfFinsupp (s : ℕ →₀ ℕ) :
    listCountFinsupp (sortedListOfFinsupp s) = s := by ext k; simp

/-- Recovering a nondecreasing list from its multiplicity vector via `sortedListOfFinsupp`. -/
theorem sortedListOfFinsupp_listCountFinsupp {l : List ℕ} (hl : l.Pairwise (· ≤ ·)) :
    sortedListOfFinsupp (listCountFinsupp l) = l :=
  eq_of_listCountFinsupp_eq_of_pairwise (pairwise_sortedListOfFinsupp _) hl
    (listCountFinsupp_sortedListOfFinsupp _)

/-- Length of `sortedListOfFinsupp s` equals the total multiplicity sum of `s`. -/
theorem length_sortedListOfFinsupp (s : ℕ →₀ ℕ) :
    (sortedListOfFinsupp s).length = s.sum (fun _ m ↦ m) := by
  rw [← sum_listCountFinsupp (sortedListOfFinsupp s), listCountFinsupp_sortedListOfFinsupp]

end MultiplicityFinsupp

/-! ### 2. Bijection `ξ : BasisIdx ≃ OrderSeq.V`, Linear Well-Order, and `SubwordBasisIdx` -/

section XiBijectionAndOrders

/-- Decidability of `BasisIdx.isPureY` inherited from `idx.zOddList = []`. -/
instance BasisIdx.instDecidableIsPureY (idx : BasisIdx) : Decidable idx.isPureY :=
  decidable_of_iff (idx.zOddList = []) BasisIdx.isPureY_iff.symm

/-- Three-coordinate multiplicity sequence `(y, zOdd, zEven)` associated to `idx : BasisIdx`. -/
noncomputable def toSeqThree (idx : BasisIdx) : OrderSeq.TrimmedSeq 3 :=
  OrderSeq.TrimmedSeq.equivFun.symm fun j : Fin 3 ↦
    if j = 0 then listCountFinsupp idx.yList
    else if j = 1 then listCountFinsupp idx.zOddList
    else listCountFinsupp idx.zEvenList

@[simp] theorem seqCoord_toSeqThree_zero (idx : BasisIdx) :
    OrderSeq.seqCoord (toSeqThree idx) 0 = listCountFinsupp idx.yList := by
  rw [toSeqThree, OrderSeq.seqCoord_equivFun_symm]; simp
@[simp] theorem seqCoord_toSeqThree_one (idx : BasisIdx) :
    OrderSeq.seqCoord (toSeqThree idx) 1 = listCountFinsupp idx.zOddList := by
  rw [toSeqThree, OrderSeq.seqCoord_equivFun_symm]; simp
@[simp] theorem seqCoord_toSeqThree_two (idx : BasisIdx) :
    OrderSeq.seqCoord (toSeqThree idx) 2 = listCountFinsupp idx.zEvenList := by
  rw [toSeqThree, OrderSeq.seqCoord_equivFun_symm]; simp
@[simp] theorem seqCoordSum_toSeqThree_zero (idx : BasisIdx) :
    OrderSeq.seqCoordSum (toSeqThree idx) 0 = idx.yList.length := by
  rw [OrderSeq.seqCoordSum_def, seqCoord_toSeqThree_zero, sum_listCountFinsupp]
@[simp] theorem seqCoordSum_toSeqThree_one (idx : BasisIdx) :
    OrderSeq.seqCoordSum (toSeqThree idx) 1 = idx.zOddList.length := by
  rw [OrderSeq.seqCoordSum_def, seqCoord_toSeqThree_one, sum_listCountFinsupp]
@[simp] theorem seqCoordSum_toSeqThree_two (idx : BasisIdx) :
    OrderSeq.seqCoordSum (toSeqThree idx) 2 = idx.zEvenList.length := by
  rw [OrderSeq.seqCoordSum_def, seqCoord_toSeqThree_two, sum_listCountFinsupp]

/-- Any non-pure-`y` basis index maps via `toSeqThree` into `OrderSeq.V2`. -/
theorem inV2_toSeqThree {idx : BasisIdx} (h : ¬ idx.isPureY) :
    OrderSeq.InV2 (toSeqThree idx) := by
  rw [OrderSeq.inV2_iff, seqCoordSum_toSeqThree_one, seqCoordSum_toSeqThree_two]
  exact ⟨List.length_pos_iff.mpr (mt BasisIdx.isPureY_iff.mpr h), idx.zLength_rel⟩

/-- Canonical bijection `\label{xi}` identifying canonical basis indices `BasisIdx` with
`OrderSeq.V = V₁ ⊔ V₂`. -/
noncomputable def xi : BasisIdx ≃ OrderSeq.V where
  toFun idx :=
    if h : idx.isPureY then
      Sum.inlₗ (OrderSeq.toSeqOrder (OrderSeq.toTrimmedSeqOne (listCountFinsupp idx.yList)))
    else Sum.inrₗ (OrderSeq.V2.mk (toSeqThree idx) (inV2_toSeqThree h))
  invFun x := Sum.elim
    (fun u₁ ↦ BasisIdx.mk (sortedListOfFinsupp (OrderSeq.seqCoord (OrderSeq.ofSeqOrder u₁) 0))
      [] [] (pairwise_sortedListOfFinsupp _) .nil .nil (Or.inl rfl))
    (fun u₂ ↦ BasisIdx.mk (sortedListOfFinsupp (OrderSeq.seqCoord u₂.val 0))
      (sortedListOfFinsupp (OrderSeq.seqCoord u₂.val 1))
      (sortedListOfFinsupp (OrderSeq.seqCoord u₂.val 2))
      (pairwise_sortedListOfFinsupp _) (pairwise_sortedListOfFinsupp _)
      (pairwise_sortedListOfFinsupp _)
      (by simpa only [length_sortedListOfFinsupp, ← OrderSeq.seqCoordSum_def] using
        (OrderSeq.inV2_iff.mp u₂.prop).2)) (ofLex x)
  left_inv idx := by
    by_cases h : idx.isPureY
    · dsimp only; rw [dite_eq_left h, ofLex_toLex, Sum.elim_inl]
      simp only [OrderSeq.ofSeqOrder_toSeqOrder, OrderSeq.seqCoord_toTrimmedSeqOne]
      exact BasisIdx.ext (sortedListOfFinsupp_listCountFinsupp idx.yList_pairwise)
        (BasisIdx.isPureY_iff.mp h).symm (idx.zEvenList_eq_nil_of_isPureY h).symm
    · dsimp only; rw [dite_eq_right h, ofLex_toLex, Sum.elim_inr]
      simp only [OrderSeq.V2.val_mk, seqCoord_toSeqThree_zero, seqCoord_toSeqThree_one,
        seqCoord_toSeqThree_two]
      exact BasisIdx.ext (sortedListOfFinsupp_listCountFinsupp idx.yList_pairwise)
        (sortedListOfFinsupp_listCountFinsupp idx.zOddList_pairwise)
        (sortedListOfFinsupp_listCountFinsupp idx.zEvenList_pairwise)
  right_inv x := by
    cases x using Lex.rec with | h sx =>
    cases sx with
    | inl u₁ =>
      dsimp only; rw [ofLex_toLex, Sum.elim_inl]
      have hp : (BasisIdx.mk
          (sortedListOfFinsupp (OrderSeq.seqCoord (OrderSeq.ofSeqOrder u₁) 0)) [] []
          (pairwise_sortedListOfFinsupp _) .nil .nil (Or.inl rfl)).isPureY :=
        BasisIdx.isPureY_iff.mpr rfl
      rw [dite_eq_left hp]; refine congrArg Sum.inlₗ ?_
      rw [BasisIdx.yList_mk, listCountFinsupp_sortedListOfFinsupp,
        OrderSeq.toTrimmedSeqOne_seqCoord, OrderSeq.toSeqOrder_ofSeqOrder]
    | inr u₂ =>
      dsimp only; rw [ofLex_toLex, Sum.elim_inr]
      have hlen : 0 < (sortedListOfFinsupp (OrderSeq.seqCoord u₂.val 1)).length := by
        rw [length_sortedListOfFinsupp, ← OrderSeq.seqCoordSum_def]
        exact (OrderSeq.inV2_iff.mp u₂.prop).1
      have hnot : ¬ (BasisIdx.mk (sortedListOfFinsupp (OrderSeq.seqCoord u₂.val 0))
          (sortedListOfFinsupp (OrderSeq.seqCoord u₂.val 1))
          (sortedListOfFinsupp (OrderSeq.seqCoord u₂.val 2))
          (pairwise_sortedListOfFinsupp _) (pairwise_sortedListOfFinsupp _)
          (pairwise_sortedListOfFinsupp _)
          (by simpa only [length_sortedListOfFinsupp, ← OrderSeq.seqCoordSum_def] using
            (OrderSeq.inV2_iff.mp u₂.prop).2)).isPureY := by
        rw [BasisIdx.isPureY_iff, BasisIdx.zOddList_mk]; exact List.ne_nil_of_length_pos hlen
      rw [dite_eq_right hnot]
      refine congrArg Sum.inrₗ (OrderSeq.V2.ext (OrderSeq.TrimmedSeq.coord_ext fun j ↦ ?_))
      rw [OrderSeq.V2.val_mk]
      fin_cases j
      · change OrderSeq.seqCoord (toSeqThree _) 0 = OrderSeq.seqCoord u₂.val 0
        rw [seqCoord_toSeqThree_zero, BasisIdx.yList_mk, listCountFinsupp_sortedListOfFinsupp]
      · change OrderSeq.seqCoord (toSeqThree _) 1 = OrderSeq.seqCoord u₂.val 1
        rw [seqCoord_toSeqThree_one, BasisIdx.zOddList_mk, listCountFinsupp_sortedListOfFinsupp]
      · change OrderSeq.seqCoord (toSeqThree _) 2 = OrderSeq.seqCoord u₂.val 2
        rw [seqCoord_toSeqThree_two, BasisIdx.zEvenList_mk, listCountFinsupp_sortedListOfFinsupp]

/-- Evaluation of `xi` on a pure-`y` basis index (`idx.isPureY`). -/
theorem xi_of_isPureY {idx : BasisIdx} (h : idx.isPureY) :
    xi idx =
      Sum.inlₗ (OrderSeq.toSeqOrder (OrderSeq.toTrimmedSeqOne (listCountFinsupp idx.yList))) :=
  dite_eq_left h

/-- Evaluation of `xi` on a non-pure-`y` basis index (`¬ idx.isPureY`). -/
theorem xi_of_not_isPureY {idx : BasisIdx} (h : ¬ idx.isPureY) :
    xi idx = Sum.inrₗ (OrderSeq.V2.mk (toSeqThree idx) (inV2_toSeqThree h)) :=
  dite_eq_right h

@[simp] theorem xi_default : xi default = Sum.inlₗ (OrderSeq.toSeqOrder 0) := by
  rw [xi_of_isPureY BasisIdx.isPureY_default, BasisIdx.yList_default, listCountFinsupp_nil]
  have h0 : OrderSeq.toTrimmedSeqOne 0 = 0 := by ext i j; simp
  rw [h0]

@[simp] theorem xi_symm_inl (u₁ : OrderSeq.V1) :
    xi.symm (Sum.inlₗ u₁) =
      BasisIdx.mk (sortedListOfFinsupp (OrderSeq.seqCoord (OrderSeq.ofSeqOrder u₁) 0)) [] []
        (pairwise_sortedListOfFinsupp _) .nil .nil (Or.inl rfl) :=
  BasisIdx.ext rfl rfl rfl

@[simp] theorem xi_symm_inr (u₂ : OrderSeq.V2) :
    xi.symm (Sum.inrₗ u₂) =
      BasisIdx.mk (sortedListOfFinsupp (OrderSeq.seqCoord u₂.val 0))
        (sortedListOfFinsupp (OrderSeq.seqCoord u₂.val 1))
        (sortedListOfFinsupp (OrderSeq.seqCoord u₂.val 2))
        (pairwise_sortedListOfFinsupp _) (pairwise_sortedListOfFinsupp _)
        (pairwise_sortedListOfFinsupp _)
        (by simpa only [length_sortedListOfFinsupp, ← OrderSeq.seqCoordSum_def] using
          (OrderSeq.inV2_iff.mp u₂.prop).2) :=
  BasisIdx.ext rfl rfl rfl

/-- Injectivity of `xi : BasisIdx ≃ OrderSeq.V`. -/
theorem xi_injective : Function.Injective xi := xi.injective

/-- A basis index is pure in `y` if and only if its `xi`-image lies in the `V₁` summand. -/
theorem isPureY_iff_xi_isLeft {idx : BasisIdx} : idx.isPureY ↔ (ofLex (xi idx)).isLeft := by
  by_cases h : idx.isPureY
  · rw [xi_of_isPureY h, ofLex_toLex, Sum.isLeft_inl]; exact iff_of_true h rfl
  · rw [xi_of_not_isPureY h, ofLex_toLex, Sum.isLeft_inr]; exact iff_of_false h Bool.false_ne_true

/-- Linear order on `BasisIdx` lifted from `OrderSeq.V` along `xi`. -/
noncomputable instance BasisIdx.instLinearOrder : LinearOrder BasisIdx :=
  LinearOrder.lift' xi xi.injective

/-- Well-foundedness of `<` on `BasisIdx` pulled back along `xi`. -/
instance BasisIdx.instWellFoundedLT : WellFoundedLT BasisIdx := InvImage.wf xi wellFounded_lt

/-- Order characterization `idx₁ ≤ idx₂ ↔ xi idx₁ ≤ xi idx₂`. -/
theorem BasisIdx.le_iff_xi_le {idx₁ idx₂ : BasisIdx} : idx₁ ≤ idx₂ ↔ xi idx₁ ≤ xi idx₂ := Iff.rfl
/-- Strict order characterization `idx₁ < idx₂ ↔ xi idx₁ < xi idx₂`. -/
theorem BasisIdx.lt_iff_xi_lt {idx₁ idx₂ : BasisIdx} : idx₁ < idx₂ ↔ xi idx₁ < xi idx₂ := Iff.rfl

/-- Pure-`y` basis indices strictly precede non-pure-`y` basis indices (`B₁ < B₂`). -/
theorem BasisIdx.pureY_lt_not_pureY {idx₁ idx₂ : BasisIdx}
    (h₁ : idx₁.isPureY) (h₂ : ¬ idx₂.isPureY) : idx₁ < idx₂ := by
  rw [BasisIdx.lt_iff_xi_lt, xi_of_isPureY h₁, xi_of_not_isPureY h₂]
  exact Sum.Lex.inl_lt_inr _ _

/-- The empty basis index `default` (`1`) is the least element of `BasisIdx`. -/
theorem BasisIdx.default_le (idx : BasisIdx) : default ≤ idx := by
  by_cases h : idx.isPureY
  · rw [BasisIdx.le_iff_xi_le, xi_default, xi_of_isPureY h, Sum.Lex.inl_le_inl_iff]
    refine le_of_not_gt fun hlt ↦ ?_
    rw [OrderSeq.SeqOrder.lt_one_iff] at hlt
    obtain ⟨k, _, hk⟩ := hlt; exact Nat.not_lt_zero _ hk
  · exact le_of_lt (BasisIdx.pureY_lt_not_pureY BasisIdx.isPureY_default h)

/-- Exact `<` characterization on `B₁` (pure-`y` basis indices). -/
theorem BasisIdx.lt_of_pureY_iff {idx₁ idx₂ : BasisIdx}
    (h₁ : idx₁.isPureY) (h₂ : idx₂.isPureY) :
    idx₁ < idx₂ ↔
      toColex (listCountFinsupp idx₁.yList) < toColex (listCountFinsupp idx₂.yList) := by
  rw [BasisIdx.lt_iff_xi_lt, xi_of_isPureY h₁, xi_of_isPureY h₂, Sum.Lex.inl_lt_inl_iff,
    OrderSeq.SeqOrder.lt_one_iff_colex, OrderSeq.seqCoord_toTrimmedSeqOne,
    OrderSeq.seqCoord_toTrimmedSeqOne]

/-- Exact `<` characterization on `B₂` (non-pure-`y` basis indices). -/
theorem BasisIdx.lt_of_not_pureY_iff {idx₁ idx₂ : BasisIdx}
    (h₁ : ¬ idx₁.isPureY) (h₂ : ¬ idx₂.isPureY) :
    idx₁ < idx₂ ↔
      idx₁.zOddList.length + idx₁.zEvenList.length <
          idx₂.zOddList.length + idx₂.zEvenList.length ∨
        (idx₁.zOddList.length + idx₁.zEvenList.length =
            idx₂.zOddList.length + idx₂.zEvenList.length ∧
          toColex (listCountFinsupp idx₁.zEvenList) <
            toColex (listCountFinsupp idx₂.zEvenList)) ∨
        (idx₁.zOddList.length + idx₁.zEvenList.length =
            idx₂.zOddList.length + idx₂.zEvenList.length ∧
          idx₁.zEvenList = idx₂.zEvenList ∧
          toColex (listCountFinsupp idx₁.zOddList) <
            toColex (listCountFinsupp idx₂.zOddList)) ∨
        (idx₁.zOddList.length + idx₁.zEvenList.length =
            idx₂.zOddList.length + idx₂.zEvenList.length ∧
          idx₁.zEvenList = idx₂.zEvenList ∧ idx₁.zOddList = idx₂.zOddList ∧
          toColex (listCountFinsupp idx₁.yList) < toColex (listCountFinsupp idx₂.yList)) := by
  rw [BasisIdx.lt_iff_xi_lt, xi_of_not_isPureY h₁, xi_of_not_isPureY h₂, Sum.Lex.inr_lt_inr_iff,
    OrderSeq.V2.lt_iff, OrderSeq.V2.val_mk, OrderSeq.V2.val_mk, OrderSeq.SeqOrder.lt_three_iff]
  simp only [seqCoordSum_toSeqThree_one, seqCoordSum_toSeqThree_two, seqCoord_toSeqThree_zero,
    seqCoord_toSeqThree_one, seqCoord_toSeqThree_two]
  have heven : listCountFinsupp idx₁.zEvenList = listCountFinsupp idx₂.zEvenList ↔
      idx₁.zEvenList = idx₂.zEvenList :=
    ⟨eq_of_listCountFinsupp_eq_of_pairwise idx₁.zEvenList_pairwise idx₂.zEvenList_pairwise,
      fun h ↦ h ▸ rfl⟩
  have hodd : listCountFinsupp idx₁.zOddList = listCountFinsupp idx₂.zOddList ↔
      idx₁.zOddList = idx₂.zOddList :=
    ⟨eq_of_listCountFinsupp_eq_of_pairwise idx₁.zOddList_pairwise idx₂.zOddList_pairwise,
      fun h ↦ h ▸ rfl⟩
  simp only [heven, hodd]

/-- `(BasisIdx, ≤)` is linearly well ordered. -/
theorem basisIdx_isWellOrder :
    IsWellOrder BasisIdx (· < ·) ∧
      ∀ W : Set BasisIdx, W.Nonempty → ∃ m ∈ W, ∀ x ∈ W, m ≤ x := by
  refine ⟨inferInstance, fun W hW ↦ ?_⟩
  obtain ⟨m, hm⟩ := exists_minimal_of_wellFoundedLT (· ∈ W) hW
  exact ⟨m, hm.prop, fun x hx ↦ le_of_not_gt fun hlt ↦ hm.not_lt hx hlt⟩

/-- Subword partial order `≤'` on `BasisIdx` pulled back along `xi` from `OrderSeq.subwordVLE`. -/
def subwordBasisIdxLE (idx₁ idx₂ : BasisIdx) : Prop := OrderSeq.subwordVLE (xi idx₁) (xi idx₂)

theorem subwordBasisIdxLE_def (idx₁ idx₂ : BasisIdx) :
    subwordBasisIdxLE idx₁ idx₂ ↔ OrderSeq.subwordVLE (xi idx₁) (xi idx₂) := Iff.rfl

/-- Subword comparability forces both basis indices to lie in the same class (`B₁` or `B₂`). -/
theorem subwordBasisIdxLE_same_class {idx₁ idx₂ : BasisIdx} (h : subwordBasisIdxLE idx₁ idx₂) :
    idx₁.isPureY ↔ idx₂.isPureY := by
  rw [subwordBasisIdxLE_def] at h
  by_cases h₁ : idx₁.isPureY <;> by_cases h₂ : idx₂.isPureY
  · exact iff_of_true h₁ h₂
  · exact absurd (xi_of_isPureY h₁ ▸ xi_of_not_isPureY h₂ ▸ h) (OrderSeq.not_subwordVLE_inl_inr _ _)
  · exact absurd (xi_of_not_isPureY h₁ ▸ xi_of_isPureY h₂ ▸ h) (OrderSeq.not_subwordVLE_inr_inl _ _)
  · exact iff_of_false h₁ h₂

/-- Order type alias equipping `BasisIdx` with the subword partial order `subwordBasisIdxLE`. -/
def SubwordBasisIdx : Type := BasisIdx
/-- Canonical equivalence from `BasisIdx` to `GradedPair.SubwordBasisIdx`. -/
def toSubwordBasisIdx : BasisIdx ≃ SubwordBasisIdx := Equiv.refl _
/-- Canonical equivalence from `GradedPair.SubwordBasisIdx` to `BasisIdx`. -/
def ofSubwordBasisIdx : SubwordBasisIdx ≃ BasisIdx := Equiv.refl _

theorem toSubwordBasisIdx_def :
    (toSubwordBasisIdx : BasisIdx ≃ SubwordBasisIdx) = Equiv.refl _ := rfl
theorem ofSubwordBasisIdx_def :
    (ofSubwordBasisIdx : SubwordBasisIdx ≃ BasisIdx) = Equiv.refl _ := rfl
@[simp, grind =] theorem toSubwordBasisIdx_symm_eq :
    toSubwordBasisIdx.symm = ofSubwordBasisIdx := rfl
@[simp, grind =] theorem ofSubwordBasisIdx_symm_eq :
    ofSubwordBasisIdx.symm = toSubwordBasisIdx := rfl
@[simp, grind =] theorem toSubwordBasisIdx_ofSubwordBasisIdx (idx : SubwordBasisIdx) :
    toSubwordBasisIdx (ofSubwordBasisIdx idx) = idx := rfl
@[simp, grind =] theorem ofSubwordBasisIdx_toSubwordBasisIdx (idx : BasisIdx) :
    ofSubwordBasisIdx (toSubwordBasisIdx idx) = idx := rfl
theorem toSubwordBasisIdx_inj {idx₁ idx₂ : BasisIdx} :
    toSubwordBasisIdx idx₁ = toSubwordBasisIdx idx₂ ↔ idx₁ = idx₂ :=
  toSubwordBasisIdx.injective.eq_iff
theorem ofSubwordBasisIdx_inj {idx₁ idx₂ : SubwordBasisIdx} :
    ofSubwordBasisIdx idx₁ = ofSubwordBasisIdx idx₂ ↔ idx₁ = idx₂ :=
  ofSubwordBasisIdx.injective.eq_iff

namespace SubwordBasisIdx

/-- Extensionality for `GradedPair.SubwordBasisIdx`. -/
@[ext] theorem ext {idx₁ idx₂ : SubwordBasisIdx}
    (h : ofSubwordBasisIdx idx₁ = ofSubwordBasisIdx idx₂) : idx₁ = idx₂ := h
/-- Recursor for `GradedPair.SubwordBasisIdx`. -/
@[elab_as_elim, induction_eliminator, cases_eliminator]
protected def rec {motive : SubwordBasisIdx → Sort*}
    (toSubwordBasisIdx : ∀ idx : BasisIdx, motive (toSubwordBasisIdx idx)) :
    ∀ idx : SubwordBasisIdx, motive idx := toSubwordBasisIdx
@[simp] protected theorem «forall» {p : SubwordBasisIdx → Prop} :
    (∀ idx, p idx) ↔ ∀ idx : BasisIdx, p (toSubwordBasisIdx idx) := Iff.rfl
@[simp] protected theorem «exists» {p : SubwordBasisIdx → Prop} :
    (∃ idx, p idx) ↔ ∃ idx : BasisIdx, p (toSubwordBasisIdx idx) := Iff.rfl
/-- `GradedPair.SubwordBasisIdx` inherits `Inhabited` from `BasisIdx`. -/
instance instInhabited : Inhabited SubwordBasisIdx := inferInstanceAs (Inhabited BasisIdx)
/-- `GradedPair.SubwordBasisIdx` inherits `DecidableEq` from `BasisIdx`. -/
instance instDecidableEq : DecidableEq SubwordBasisIdx := inferInstanceAs (DecidableEq BasisIdx)
/-- The subword relation `subwordBasisIdxLE` gives `≤` on `GradedPair.SubwordBasisIdx`. -/
instance instLE : LE SubwordBasisIdx where
  le idx₁ idx₂ := subwordBasisIdxLE (ofSubwordBasisIdx idx₁) (ofSubwordBasisIdx idx₂)
theorem le_def (idx₁ idx₂ : SubwordBasisIdx) :
    (idx₁ ≤ idx₂) = subwordBasisIdxLE (ofSubwordBasisIdx idx₁) (ofSubwordBasisIdx idx₂) := rfl
@[simp, grind =] theorem le_iff {idx₁ idx₂ : SubwordBasisIdx} :
    idx₁ ≤ idx₂ ↔ subwordBasisIdxLE (ofSubwordBasisIdx idx₁) (ofSubwordBasisIdx idx₂) := Iff.rfl
theorem le_iff_subwordV_le {idx₁ idx₂ : SubwordBasisIdx} :
    idx₁ ≤ idx₂ ↔ OrderSeq.toSubwordV (xi (ofSubwordBasisIdx idx₁)) ≤
      OrderSeq.toSubwordV (xi (ofSubwordBasisIdx idx₂)) := Iff.rfl
/-- `GradedPair.SubwordBasisIdx` forms a preorder under `subwordBasisIdxLE`. -/
instance instPreorder : Preorder SubwordBasisIdx where
  le_refl _ := le_iff_subwordV_le.mpr le_rfl
  le_trans _ _ _ h₁₂ h₂₃ :=
    le_iff_subwordV_le.mpr ((le_iff_subwordV_le.mp h₁₂).trans (le_iff_subwordV_le.mp h₂₃))
theorem lt_iff {idx₁ idx₂ : SubwordBasisIdx} :
    idx₁ < idx₂ ↔ subwordBasisIdxLE (ofSubwordBasisIdx idx₁) (ofSubwordBasisIdx idx₂) ∧
      ¬ subwordBasisIdxLE (ofSubwordBasisIdx idx₂) (ofSubwordBasisIdx idx₁) := lt_iff_le_not_ge
/-- `GradedPair.SubwordBasisIdx` forms a partial order under `subwordBasisIdxLE`. -/
instance instPartialOrder : PartialOrder SubwordBasisIdx where
  le_antisymm _ _ h₁₂ h₂₁ := ext (xi_injective (OrderSeq.toSubwordV_inj.mp
    (le_antisymm (le_iff_subwordV_le.mp h₁₂) (le_iff_subwordV_le.mp h₂₁))))
/-- Order embedding of `SubwordBasisIdx` into `OrderSeq.SubwordV`. -/
noncomputable def toSubwordVEmb : SubwordBasisIdx ↪o OrderSeq.SubwordV where
  toFun idx := OrderSeq.toSubwordV (xi (ofSubwordBasisIdx idx))
  inj' _ _ h := ext (xi_injective (OrderSeq.toSubwordV_inj.mp h))
  map_rel_iff' := le_iff_subwordV_le.symm
/-- Higman's PWOS instance on `GradedPair.SubwordBasisIdx`. -/
instance instWellQuasiOrderedLE : WellQuasiOrderedLE SubwordBasisIdx :=
  toSubwordVEmb.wellQuasiOrderedLE

end SubwordBasisIdx

theorem toSubwordBasisIdx_le_toSubwordBasisIdx {idx₁ idx₂ : BasisIdx} :
    toSubwordBasisIdx idx₁ ≤ toSubwordBasisIdx idx₂ ↔ subwordBasisIdxLE idx₁ idx₂ := Iff.rfl

/-- Connection of `(SubwordBasisIdx, ≤')` to the six PWOS characterizations in
`Order.higman_pwos_tfae`. -/
theorem subwordBasisIdx_pwos_tfae :
    List.TFAE
      [ ∀ a : ℕ → SubwordBasisIdx, ∃ φ : ℕ ↪o ℕ, Monotone (a ∘ φ)
      , WellQuasiOrderedLE SubwordBasisIdx
      , ∀ S : ℕ → Set SubwordBasisIdx, (∀ n, IsUpperSet (S n)) → (∀ ⦃m n⦄, m ≤ n → S m ⊆ S n) →
          ∃ N : ℕ, ∀ n ≥ N, S n = S N
      , ∀ S : Set SubwordBasisIdx, S.Nonempty → IsUpperSet S →
          ∃ F : Finset SubwordBasisIdx, (upperClosure (F : Set SubwordBasisIdx) :
            Set SubwordBasisIdx) = S
      , (¬ ∃ a : ℕ → SubwordBasisIdx, StrictAnti a) ∧
          (¬ ∃ a : ℕ → SubwordBasisIdx, Pairwise fun i j ↦ ¬ a i ≤ a j)
      , ∀ S : Set SubwordBasisIdx, S.Nonempty →
          {x : SubwordBasisIdx | Minimal (· ∈ S) x}.Nonempty ∧
            {x : SubwordBasisIdx | Minimal (· ∈ S) x}.Finite ] :=
  Order.higman_pwos_tfae SubwordBasisIdx

end XiBijectionAndOrders

/-! ### 3. Shift Endomorphisms and `\label{comp}` -/

section ShiftEndomorphisms

/-- Monotone index-shift action on `BasisIdx` shifting both `y` and `z` variable indices. -/
def shiftBasisIdx (φ : ℕ ↪o ℕ) (idx : BasisIdx) : BasisIdx :=
  BasisIdx.mk (idx.yList.map φ) (idx.zOddList.map φ) (idx.zEvenList.map φ)
    (List.pairwise_map.mpr (idx.yList_pairwise.imp fun h ↦ φ.monotone h))
    (List.pairwise_map.mpr (idx.zOddList_pairwise.imp fun h ↦ φ.monotone h))
    (List.pairwise_map.mpr (idx.zEvenList_pairwise.imp fun h ↦ φ.monotone h))
    (by simpa [List.length_map] using idx.zLength_rel)

/-- First-factor monotone index-shift action on `BasisIdx` shifting only `y`-indices. -/
def shiftBasisIdx1 (φ : ℕ ↪o ℕ) (idx : BasisIdx) : BasisIdx :=
  BasisIdx.mk (idx.yList.map φ) idx.zOddList idx.zEvenList
    (List.pairwise_map.mpr (idx.yList_pairwise.imp fun h ↦ φ.monotone h))
    idx.zOddList_pairwise idx.zEvenList_pairwise idx.zLength_rel

/-- Second-factor monotone index-shift action on `BasisIdx` shifting only `z`-indices. -/
def shiftBasisIdx2 (φ : ℕ ↪o ℕ) (idx : BasisIdx) : BasisIdx :=
  BasisIdx.mk idx.yList (idx.zOddList.map φ) (idx.zEvenList.map φ) idx.yList_pairwise
    (List.pairwise_map.mpr (idx.zOddList_pairwise.imp fun h ↦ φ.monotone h))
    (List.pairwise_map.mpr (idx.zEvenList_pairwise.imp fun h ↦ φ.monotone h))
    (by simpa [List.length_map] using idx.zLength_rel)

@[simp] theorem shiftBasisIdx_yList (φ : ℕ ↪o ℕ) (idx : BasisIdx) :
    (shiftBasisIdx φ idx).yList = idx.yList.map φ := rfl
@[simp] theorem shiftBasisIdx_zOddList (φ : ℕ ↪o ℕ) (idx : BasisIdx) :
    (shiftBasisIdx φ idx).zOddList = idx.zOddList.map φ := rfl
@[simp] theorem shiftBasisIdx_zEvenList (φ : ℕ ↪o ℕ) (idx : BasisIdx) :
    (shiftBasisIdx φ idx).zEvenList = idx.zEvenList.map φ := rfl
@[simp] theorem shiftBasisIdx1_yList (φ : ℕ ↪o ℕ) (idx : BasisIdx) :
    (shiftBasisIdx1 φ idx).yList = idx.yList.map φ := rfl
@[simp] theorem shiftBasisIdx1_zOddList (φ : ℕ ↪o ℕ) (idx : BasisIdx) :
    (shiftBasisIdx1 φ idx).zOddList = idx.zOddList := rfl
@[simp] theorem shiftBasisIdx1_zEvenList (φ : ℕ ↪o ℕ) (idx : BasisIdx) :
    (shiftBasisIdx1 φ idx).zEvenList = idx.zEvenList := rfl
@[simp] theorem shiftBasisIdx2_yList (φ : ℕ ↪o ℕ) (idx : BasisIdx) :
    (shiftBasisIdx2 φ idx).yList = idx.yList := rfl
@[simp] theorem shiftBasisIdx2_zOddList (φ : ℕ ↪o ℕ) (idx : BasisIdx) :
    (shiftBasisIdx2 φ idx).zOddList = idx.zOddList.map φ := rfl
@[simp] theorem shiftBasisIdx2_zEvenList (φ : ℕ ↪o ℕ) (idx : BasisIdx) :
    (shiftBasisIdx2 φ idx).zEvenList = idx.zEvenList.map φ := rfl
@[simp] theorem shiftBasisIdx_default (φ : ℕ ↪o ℕ) :
    shiftBasisIdx φ default = default := by apply BasisIdx.ext <;> simp
@[simp] theorem shiftBasisIdx1_default (φ : ℕ ↪o ℕ) :
    shiftBasisIdx1 φ default = default := by apply BasisIdx.ext <;> simp
@[simp] theorem shiftBasisIdx2_default (φ : ℕ ↪o ℕ) :
    shiftBasisIdx2 φ default = default := by apply BasisIdx.ext <;> simp

/-- `shiftBasisIdx` factors as the composition `shiftBasisIdx1 ∘ shiftBasisIdx2`. -/
@[simp] theorem shiftBasisIdx1_comp_shiftBasisIdx2 (φ : ℕ ↪o ℕ) (idx : BasisIdx) :
    shiftBasisIdx1 φ (shiftBasisIdx2 φ idx) = shiftBasisIdx φ idx := by
  apply BasisIdx.ext <;> simp
@[simp] theorem shiftBasisIdx2_comp_shiftBasisIdx1 (φ : ℕ ↪o ℕ) (idx : BasisIdx) :
    shiftBasisIdx2 φ (shiftBasisIdx1 φ idx) = shiftBasisIdx φ idx := by
  apply BasisIdx.ext <;> simp

/-- `shiftBasisIdx φ` is injective. -/
theorem shiftBasisIdx_inj (φ : ℕ ↪o ℕ) : Function.Injective (shiftBasisIdx φ) := fun _ _ h ↦
  BasisIdx.ext (List.map_injective_iff.mpr φ.injective (by simpa using congrArg BasisIdx.yList h))
    (List.map_injective_iff.mpr φ.injective (by simpa using congrArg BasisIdx.zOddList h))
    (List.map_injective_iff.mpr φ.injective (by simpa using congrArg BasisIdx.zEvenList h))

theorem shiftBasisIdx1_inj (φ : ℕ ↪o ℕ) : Function.Injective (shiftBasisIdx1 φ) := fun _ _ h ↦
  BasisIdx.ext (List.map_injective_iff.mpr φ.injective (by simpa using congrArg BasisIdx.yList h))
    (by simpa using congrArg BasisIdx.zOddList h) (by simpa using congrArg BasisIdx.zEvenList h)

theorem shiftBasisIdx2_inj (φ : ℕ ↪o ℕ) : Function.Injective (shiftBasisIdx2 φ) := fun _ _ h ↦
  BasisIdx.ext (by simpa using congrArg BasisIdx.yList h)
    (List.map_injective_iff.mpr φ.injective (by simpa using congrArg BasisIdx.zOddList h))
    (List.map_injective_iff.mpr φ.injective (by simpa using congrArg BasisIdx.zEvenList h))

theorem isPureY_shiftBasisIdx (φ : ℕ ↪o ℕ) (idx : BasisIdx) :
    (shiftBasisIdx φ idx).isPureY ↔ idx.isPureY := by simp [BasisIdx.isPureY_iff]
theorem isPureY_shiftBasisIdx1 (φ : ℕ ↪o ℕ) (idx : BasisIdx) :
    (shiftBasisIdx1 φ idx).isPureY ↔ idx.isPureY := by simp [BasisIdx.isPureY_iff]
theorem isPureY_shiftBasisIdx2 (φ : ℕ ↪o ℕ) (idx : BasisIdx) :
    (shiftBasisIdx2 φ idx).isPureY ↔ idx.isPureY := by simp [BasisIdx.isPureY_iff]

/-- Graded pair endomorphism of `(freeGrading D, freeLieSubalgebra D)` mapping `y_i ↦ y_{φ i}`
and `z_j ↦ z_{φ j}`. -/
def shiftFreeHom (D : Type*) [CommRing D] (φ : ℕ ↪o ℕ) :
    GradedPairHom (freeGrading D) (freeGrading D) (freeLieSubalgebra D) (freeLieSubalgebra D) :=
  liftGradedPairHom (freeGrading D) (freeLieSubalgebra D)
    (Sum.elim (fun i ↦ yVar D (φ i)) (fun j ↦ zVar D (φ j)))
    (isGradedWeakValuation_iff.mpr
      ⟨fun i ↦ ⟨yVar_mem_freeGrading D (φ i), yVar_mem_freeLieSubalgebra D (φ i)⟩,
       fun j ↦ ⟨zVar_mem_freeGrading D (φ j), zVar_mem_freeLieSubalgebra D (φ j)⟩⟩)

/-- First-factor graded pair endomorphism mapping `y_i ↦ y_{φ i}` and fixing `z_j`. -/
def shiftFreeHom1 (D : Type*) [CommRing D] (φ : ℕ ↪o ℕ) :
    GradedPairHom (freeGrading D) (freeGrading D) (freeLieSubalgebra D) (freeLieSubalgebra D) :=
  liftGradedPairHom (freeGrading D) (freeLieSubalgebra D)
    (Sum.elim (fun i ↦ yVar D (φ i)) (zVar D))
    (isGradedWeakValuation_iff.mpr
      ⟨fun i ↦ ⟨yVar_mem_freeGrading D (φ i), yVar_mem_freeLieSubalgebra D (φ i)⟩,
       fun j ↦ ⟨zVar_mem_freeGrading D j, zVar_mem_freeLieSubalgebra D j⟩⟩)

/-- Second-factor graded pair endomorphism fixing `y_i` and mapping `z_j ↦ z_{φ j}`. -/
def shiftFreeHom2 (D : Type*) [CommRing D] (φ : ℕ ↪o ℕ) :
    GradedPairHom (freeGrading D) (freeGrading D) (freeLieSubalgebra D) (freeLieSubalgebra D) :=
  liftGradedPairHom (freeGrading D) (freeLieSubalgebra D)
    (Sum.elim (yVar D) (fun j ↦ zVar D (φ j)))
    (isGradedWeakValuation_iff.mpr
      ⟨fun i ↦ ⟨yVar_mem_freeGrading D i, yVar_mem_freeLieSubalgebra D i⟩,
       fun j ↦ ⟨zVar_mem_freeGrading D (φ j), zVar_mem_freeLieSubalgebra D (φ j)⟩⟩)

@[simp] theorem shiftFreeHom_yVar (D : Type*) [CommRing D] (φ : ℕ ↪o ℕ) (i : ℕ) :
    shiftFreeHom D φ (yVar D i) = yVar D (φ i) := by
  rw [shiftFreeHom, liftGradedPairHom_apply, lift_yVar, Sum.elim_inl]
@[simp] theorem shiftFreeHom_zVar (D : Type*) [CommRing D] (φ : ℕ ↪o ℕ) (j : ℕ) :
    shiftFreeHom D φ (zVar D j) = zVar D (φ j) := by
  rw [shiftFreeHom, liftGradedPairHom_apply, lift_zVar, Sum.elim_inr]
@[simp] theorem shiftFreeHom1_yVar (D : Type*) [CommRing D] (φ : ℕ ↪o ℕ) (i : ℕ) :
    shiftFreeHom1 D φ (yVar D i) = yVar D (φ i) := by
  rw [shiftFreeHom1, liftGradedPairHom_apply, lift_yVar, Sum.elim_inl]
@[simp] theorem shiftFreeHom1_zVar (D : Type*) [CommRing D] (φ : ℕ ↪o ℕ) (j : ℕ) :
    shiftFreeHom1 D φ (zVar D j) = zVar D j := by
  rw [shiftFreeHom1, liftGradedPairHom_apply, lift_zVar, Sum.elim_inr]
@[simp] theorem shiftFreeHom2_yVar (D : Type*) [CommRing D] (φ : ℕ ↪o ℕ) (i : ℕ) :
    shiftFreeHom2 D φ (yVar D i) = yVar D i := by
  rw [shiftFreeHom2, liftGradedPairHom_apply, lift_yVar, Sum.elim_inl]
@[simp] theorem shiftFreeHom2_zVar (D : Type*) [CommRing D] (φ : ℕ ↪o ℕ) (j : ℕ) :
    shiftFreeHom2 D φ (zVar D j) = zVar D (φ j) := by
  rw [shiftFreeHom2, liftGradedPairHom_apply, lift_zVar, Sum.elim_inr]

private lemma map_prod_map_var {D F : Type*} [CommRing D]
    [FunLike F (FreeAlgebra D (ℕ ⊕ ℕ)) (FreeAlgebra D (ℕ ⊕ ℕ))]
    [MonoidHomClass F (FreeAlgebra D (ℕ ⊕ ℕ)) (FreeAlgebra D (ℕ ⊕ ℕ))]
    (ψ : F) (g : ℕ → FreeAlgebra D (ℕ ⊕ ℕ)) (f : ℕ → ℕ)
    (hg : ∀ i, ψ (g i) = g (f i)) (l : List ℕ) :
    ψ ((l.map g).prod) = ((l.map f).map g).prod := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.prod_cons, map_mul, hg a, ih]

@[simp] theorem shiftFreeHom_toBasisMonomial (D : Type*) [CommRing D] (φ : ℕ ↪o ℕ)
    (idx : BasisIdx) :
    shiftFreeHom D φ (toBasisMonomial D idx) = toBasisMonomial D (shiftBasisIdx φ idx) := by
  rw [toBasisMonomial_def, toBasisMonomial_def, map_mul,
    map_prod_map_var (shiftFreeHom D φ) (yVar D) φ (shiftFreeHom_yVar D φ),
    map_prod_map_var (shiftFreeHom D φ) (zVar D) φ (shiftFreeHom_zVar D φ), altZList_map]; rfl

@[simp] theorem shiftFreeHom1_toBasisMonomial (D : Type*) [CommRing D] (φ : ℕ ↪o ℕ)
    (idx : BasisIdx) :
    shiftFreeHom1 D φ (toBasisMonomial D idx) = toBasisMonomial D (shiftBasisIdx1 φ idx) := by
  rw [toBasisMonomial_def, toBasisMonomial_def, map_mul,
    map_prod_map_var (shiftFreeHom1 D φ) (yVar D) φ (shiftFreeHom1_yVar D φ),
    map_prod_map_var (shiftFreeHom1 D φ) (zVar D) _root_.id (shiftFreeHom1_zVar D φ)]; simp

@[simp] theorem shiftFreeHom2_toBasisMonomial (D : Type*) [CommRing D] (φ : ℕ ↪o ℕ)
    (idx : BasisIdx) :
    shiftFreeHom2 D φ (toBasisMonomial D idx) = toBasisMonomial D (shiftBasisIdx2 φ idx) := by
  rw [toBasisMonomial_def, toBasisMonomial_def, map_mul,
    map_prod_map_var (shiftFreeHom2 D φ) (yVar D) _root_.id (shiftFreeHom2_yVar D φ),
    map_prod_map_var (shiftFreeHom2 D φ) (zVar D) φ (shiftFreeHom2_zVar D φ), altZList_map]; simp

/-- Quotient endomorphism `φ̃` of `FreeAlgebra D (ℕ ⊕ ℕ) ⧸ (basisIdeal D).asIdeal`
mapping `y_i + I ↦ y_{φ i} + I` and `z_j + I ↦ z_{φ j} + I`. -/
def shiftQuotientAlgHom (D : Type*) [CommRing D] (φ : ℕ ↪o ℕ) :
    (FreeAlgebra D (ℕ ⊕ ℕ) ⧸ (basisIdeal D).asIdeal) →ₐ[D]
      (FreeAlgebra D (ℕ ⊕ ℕ) ⧸ (basisIdeal D).asIdeal) :=
  Ideal.Quotient.liftₐ (basisIdeal D).asIdeal
    ((Ideal.Quotient.mkₐ D (basisIdeal D).asIdeal).comp (shiftFreeHom D φ).toAlgHom)
    (fun _ hf ↦ by
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (TwoSidedIdeal.mem_asIdeal.mpr
        ((basisIdeal_def D ▸ isGradedWeakTIdeal_gradedWeakTIdealSpan
          (basisGenerators D)).map_mem _ (TwoSidedIdeal.mem_asIdeal.mp hf))))

/-- First-factor quotient endomorphism `φ̃₁` mapping `y_i + I ↦ y_{φ i} + I` and fixing
`z_j + I`. -/
def shiftQuotientAlgHom1 (D : Type*) [CommRing D] (φ : ℕ ↪o ℕ) :
    (FreeAlgebra D (ℕ ⊕ ℕ) ⧸ (basisIdeal D).asIdeal) →ₐ[D]
      (FreeAlgebra D (ℕ ⊕ ℕ) ⧸ (basisIdeal D).asIdeal) :=
  Ideal.Quotient.liftₐ (basisIdeal D).asIdeal
    ((Ideal.Quotient.mkₐ D (basisIdeal D).asIdeal).comp (shiftFreeHom1 D φ).toAlgHom)
    (fun _ hf ↦ by
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (TwoSidedIdeal.mem_asIdeal.mpr
        ((basisIdeal_def D ▸ isGradedWeakTIdeal_gradedWeakTIdealSpan
          (basisGenerators D)).map_mem _ (TwoSidedIdeal.mem_asIdeal.mp hf))))

/-- Second-factor quotient endomorphism `φ̃₂` fixing `y_i + I` and mapping
`z_j + I ↦ z_{φ j} + I`. -/
def shiftQuotientAlgHom2 (D : Type*) [CommRing D] (φ : ℕ ↪o ℕ) :
    (FreeAlgebra D (ℕ ⊕ ℕ) ⧸ (basisIdeal D).asIdeal) →ₐ[D]
      (FreeAlgebra D (ℕ ⊕ ℕ) ⧸ (basisIdeal D).asIdeal) :=
  Ideal.Quotient.liftₐ (basisIdeal D).asIdeal
    ((Ideal.Quotient.mkₐ D (basisIdeal D).asIdeal).comp (shiftFreeHom2 D φ).toAlgHom)
    (fun _ hf ↦ by
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (TwoSidedIdeal.mem_asIdeal.mpr
        ((basisIdeal_def D ▸ isGradedWeakTIdeal_gradedWeakTIdealSpan
          (basisGenerators D)).map_mem _ (TwoSidedIdeal.mem_asIdeal.mp hf))))

@[simp] theorem shiftQuotientAlgHom_mk (D : Type*) [CommRing D] (φ : ℕ ↪o ℕ)
    (f : FreeAlgebra D (ℕ ⊕ ℕ)) :
    shiftQuotientAlgHom D φ (Ideal.Quotient.mk (basisIdeal D).asIdeal f) =
      Ideal.Quotient.mk (basisIdeal D).asIdeal (shiftFreeHom D φ f) := rfl
@[simp] theorem shiftQuotientAlgHom1_mk (D : Type*) [CommRing D] (φ : ℕ ↪o ℕ)
    (f : FreeAlgebra D (ℕ ⊕ ℕ)) :
    shiftQuotientAlgHom1 D φ (Ideal.Quotient.mk (basisIdeal D).asIdeal f) =
      Ideal.Quotient.mk (basisIdeal D).asIdeal (shiftFreeHom1 D φ f) := rfl
@[simp] theorem shiftQuotientAlgHom2_mk (D : Type*) [CommRing D] (φ : ℕ ↪o ℕ)
    (f : FreeAlgebra D (ℕ ⊕ ℕ)) :
    shiftQuotientAlgHom2 D φ (Ideal.Quotient.mk (basisIdeal D).asIdeal f) =
      Ideal.Quotient.mk (basisIdeal D).asIdeal (shiftFreeHom2 D φ f) := rfl
@[simp] theorem shiftQuotientAlgHom_basisElem (D : Type*) [CommRing D] (φ : ℕ ↪o ℕ)
    (idx : BasisIdx) :
    shiftQuotientAlgHom D φ (basisElem D idx) = basisElem D (shiftBasisIdx φ idx) := by
  rw [basisElem_def, basisElem_def, shiftQuotientAlgHom_mk, shiftFreeHom_toBasisMonomial]
@[simp] theorem shiftQuotientAlgHom1_basisElem (D : Type*) [CommRing D] (φ : ℕ ↪o ℕ)
    (idx : BasisIdx) :
    shiftQuotientAlgHom1 D φ (basisElem D idx) = basisElem D (shiftBasisIdx1 φ idx) := by
  rw [basisElem_def, basisElem_def, shiftQuotientAlgHom1_mk, shiftFreeHom1_toBasisMonomial]
@[simp] theorem shiftQuotientAlgHom2_basisElem (D : Type*) [CommRing D] (φ : ℕ ↪o ℕ)
    (idx : BasisIdx) :
    shiftQuotientAlgHom2 D φ (basisElem D idx) = basisElem D (shiftBasisIdx2 φ idx) := by
  rw [basisElem_def, basisElem_def, shiftQuotientAlgHom2_mk, shiftFreeHom2_toBasisMonomial]

/-- Factorization `φ̃₁ ∘ φ̃₂ = φ̃` on the quotient algebra. -/
theorem shiftQuotientAlgHom1_comp_shiftQuotientAlgHom2 (D : Type*) [CommRing D] (φ : ℕ ↪o ℕ) :
    (shiftQuotientAlgHom1 D φ).comp (shiftQuotientAlgHom2 D φ) = shiftQuotientAlgHom D φ := by
  ext q; obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
  simp only [AlgHom.comp_apply, shiftQuotientAlgHom2_mk, shiftQuotientAlgHom1_mk,
    shiftQuotientAlgHom_mk]
  have hcomp : (shiftFreeHom1 D φ).comp (shiftFreeHom2 D φ) = shiftFreeHom D φ := by
    refine gradedPairHom_ext (freeGrading D) (freeLieSubalgebra D) fun x ↦ ?_
    cases x with | inl i => simp [← yVar_def] | inr j => simp [← zVar_def]
  exact congrArg (Ideal.Quotient.mk (basisIdeal D).asIdeal)
    (DFunLike.congr_fun (congrArg GradedPairHom.toAlgHom hcomp) f)

private lemma shiftSeq_toTrimmedSeqOne (φ : ℕ ↪o ℕ) (s : ℕ →₀ ℕ) :
    OrderSeq.shiftSeq φ (OrderSeq.toTrimmedSeqOne s) =
      OrderSeq.toTrimmedSeqOne (s.embDomain φ.toEmbedding) := by
  refine OrderSeq.TrimmedSeq.coord_ext fun j ↦ ?_
  rw [OrderSeq.seqCoord_shiftSeq, OrderSeq.seqCoord_toTrimmedSeqOne,
    OrderSeq.seqCoord_toTrimmedSeqOne]

private lemma toSeqThree_shiftBasisIdx1 (φ : ℕ ↪o ℕ) (idx : BasisIdx) :
    toSeqThree (shiftBasisIdx1 φ idx) = OrderSeq.shiftSeq1 3 φ (toSeqThree idx) := by
  refine OrderSeq.TrimmedSeq.coord_ext fun j ↦ ?_
  fin_cases j <;> simp [OrderSeq.seqCoord_shiftSeq1, listCountFinsupp_map]

private lemma toSeqThree_shiftBasisIdx2 (φ : ℕ ↪o ℕ) (idx : BasisIdx) :
    toSeqThree (shiftBasisIdx2 φ idx) = OrderSeq.shiftSeq2 3 φ (toSeqThree idx) := by
  refine OrderSeq.TrimmedSeq.coord_ext fun j ↦ ?_
  fin_cases j <;> simp [OrderSeq.seqCoord_shiftSeq2, listCountFinsupp_map]

private lemma toSeqThree_shiftBasisIdx (φ : ℕ ↪o ℕ) (idx : BasisIdx) :
    toSeqThree (shiftBasisIdx φ idx) = OrderSeq.shiftSeq φ (toSeqThree idx) := by
  rw [← shiftBasisIdx1_comp_shiftBasisIdx2, toSeqThree_shiftBasisIdx1, toSeqThree_shiftBasisIdx2,
    OrderSeq.shiftSeq1_comp_shiftSeq2]

/-- Compatibility `\label{comp}` for the first-factor shift: `ξ(φ₁(idx)) = φ₁(ξ(idx))`. -/
theorem xi_shiftBasisIdx1 (φ : ℕ ↪o ℕ) (idx : BasisIdx) :
    xi (shiftBasisIdx1 φ idx) = OrderSeq.shiftV1 φ (xi idx) := by
  by_cases h : idx.isPureY
  · have h1 : (shiftBasisIdx1 φ idx).isPureY := (isPureY_shiftBasisIdx1 φ idx).mpr h
    rw [xi_of_isPureY h1, xi_of_isPureY h, OrderSeq.shiftV1_inl,
      OrderSeq.shiftSeq1_of_le (by omega : 1 ≤ 2), OrderSeq.ofSeqOrder_toSeqOrder,
      shiftBasisIdx1_yList, listCountFinsupp_map, shiftSeq_toTrimmedSeqOne]
  · have h1 : ¬ (shiftBasisIdx1 φ idx).isPureY := by simpa only [isPureY_shiftBasisIdx1] using h
    rw [xi_of_not_isPureY h1, xi_of_not_isPureY h, OrderSeq.shiftV1_inr]
    refine congrArg Sum.inrₗ (OrderSeq.V2.ext ?_)
    rw [OrderSeq.V2.val_mk, OrderSeq.V2.val_mk, OrderSeq.V2.val_mk, toSeqThree_shiftBasisIdx1]

/-- Compatibility `\label{comp}` for the second-factor shift: `ξ(φ₂(idx)) = φ₂(ξ(idx))`. -/
theorem xi_shiftBasisIdx2 (φ : ℕ ↪o ℕ) (idx : BasisIdx) :
    xi (shiftBasisIdx2 φ idx) = OrderSeq.shiftV2 φ (xi idx) := by
  by_cases h : idx.isPureY
  · have h2 : (shiftBasisIdx2 φ idx).isPureY := (isPureY_shiftBasisIdx2 φ idx).mpr h
    rw [xi_of_isPureY h2, xi_of_isPureY h, OrderSeq.shiftV2_inl,
      OrderSeq.shiftSeq2_of_le (by omega : 1 ≤ 2), OrderSeq.toSeqOrder_ofSeqOrder,
      shiftBasisIdx2_yList]
  · have h2 : ¬ (shiftBasisIdx2 φ idx).isPureY := by simpa only [isPureY_shiftBasisIdx2] using h
    rw [xi_of_not_isPureY h2, xi_of_not_isPureY h, OrderSeq.shiftV2_inr]
    refine congrArg Sum.inrₗ (OrderSeq.V2.ext ?_)
    rw [OrderSeq.V2.val_mk, OrderSeq.V2.val_mk, OrderSeq.V2.val_mk, toSeqThree_shiftBasisIdx2]

/-- Compatibility `\label{comp}` for the diagonal shift: `ξ(φ(idx)) = φ(ξ(idx))`. -/
theorem xi_shiftBasisIdx (φ : ℕ ↪o ℕ) (idx : BasisIdx) :
    xi (shiftBasisIdx φ idx) = OrderSeq.shiftV φ (xi idx) := by
  rw [← shiftBasisIdx1_comp_shiftBasisIdx2, xi_shiftBasisIdx1, xi_shiftBasisIdx2,
    OrderSeq.shiftV1_comp_shiftV2]

end ShiftEndomorphisms

/-! ### 4. Monotonicity and Multiplication `\label{mult}` – `\label{mult4}` -/

section MonotonicityAndMultiplication

private lemma colex_add_lt_add (c : ℕ →₀ ℕ) {a b : ℕ →₀ ℕ}
    (h : toColex a < toColex b) : toColex (a + c) < toColex (b + c) := by
  simp only [Finsupp.Colex.lt_iff, ofColex_toColex] at h ⊢
  obtain ⟨k, hgt, hlt⟩ := h
  exact ⟨k, fun j hj ↦ by simp [hgt j hj], by simpa using Nat.add_lt_add_right hlt (c k)⟩

private lemma canonMulIdx_zOddList_eq_of_pureY_left {idxM : BasisIdx} (hM : idxM.isPureY)
    (idxN : BasisIdx) : (canonMulIdx idxM idxN).zOddList = idxN.zOddList := by
  have heq : idxM.zOddList.length = idxM.zEvenList.length := by
    rw [BasisIdx.isPureY_iff.mp hM, idxM.zEvenList_eq_nil_of_isPureY hM]
  rw [canonMulIdx_zOddList_of_even heq, BasisIdx.isPureY_iff.mp hM, List.nil_append]
  exact (List.perm_insertionSort _ _).eq_of_pairwise' (List.pairwise_insertionSort _ _)
    idxN.zOddList_pairwise

private lemma canonMulIdx_zEvenList_eq_of_pureY_left {idxM : BasisIdx} (hM : idxM.isPureY)
    (idxN : BasisIdx) : (canonMulIdx idxM idxN).zEvenList = idxN.zEvenList := by
  have heq : idxM.zOddList.length = idxM.zEvenList.length := by
    rw [BasisIdx.isPureY_iff.mp hM, idxM.zEvenList_eq_nil_of_isPureY hM]
  rw [canonMulIdx_zEvenList_of_even heq, idxM.zEvenList_eq_nil_of_isPureY hM, List.nil_append]
  exact (List.perm_insertionSort _ _).eq_of_pairwise' (List.pairwise_insertionSort _ _)
    idxN.zEvenList_pairwise

private lemma canonMulIdx_zOddList_eq_of_pureZ_right (idxP : BasisIdx) {idxN : BasisIdx}
    (hN : idxN.isPureY) : (canonMulIdx idxP idxN).zOddList = idxP.zOddList := by
  rcases idxP.zLength_rel with h | h
  · rw [canonMulIdx_zOddList_of_even h, BasisIdx.isPureY_iff.mp hN, List.append_nil]
    exact (List.perm_insertionSort _ _).eq_of_pairwise' (List.pairwise_insertionSort _ _)
      idxP.zOddList_pairwise
  · rw [canonMulIdx_zOddList_of_odd h, idxN.zEvenList_eq_nil_of_isPureY hN, List.append_nil]
    exact (List.perm_insertionSort _ _).eq_of_pairwise' (List.pairwise_insertionSort _ _)
      idxP.zOddList_pairwise

private lemma canonMulIdx_zEvenList_eq_of_pureZ_right (idxP : BasisIdx) {idxN : BasisIdx}
    (hN : idxN.isPureY) : (canonMulIdx idxP idxN).zEvenList = idxP.zEvenList := by
  rcases idxP.zLength_rel with h | h
  · rw [canonMulIdx_zEvenList_of_even h, idxN.zEvenList_eq_nil_of_isPureY hN, List.append_nil]
    exact (List.perm_insertionSort _ _).eq_of_pairwise' (List.pairwise_insertionSort _ _)
      idxP.zEvenList_pairwise
  · rw [canonMulIdx_zEvenList_of_odd h, BasisIdx.isPureY_iff.mp hN, List.append_nil]
    exact (List.perm_insertionSort _ _).eq_of_pairwise' (List.pairwise_insertionSort _ _)
      idxP.zEvenList_pairwise

private lemma listCountFinsupp_canonMulIdx_yList (idx₁ idx₂ : BasisIdx) :
    listCountFinsupp (canonMulIdx idx₁ idx₂).yList =
      listCountFinsupp idx₁.yList + listCountFinsupp idx₂.yList := by ext k; simp

private lemma listCountFinsupp_canonMulIdx_zOdd_even {idx₁ : BasisIdx}
    (h : idx₁.zOddList.length = idx₁.zEvenList.length) (idx₂ : BasisIdx) :
    listCountFinsupp (canonMulIdx idx₁ idx₂).zOddList =
      listCountFinsupp idx₁.zOddList + listCountFinsupp idx₂.zOddList := by
  ext k; simp [canonMulIdx_zOddList_count_of_even h]

private lemma listCountFinsupp_canonMulIdx_zEven_even {idx₁ : BasisIdx}
    (h : idx₁.zOddList.length = idx₁.zEvenList.length) (idx₂ : BasisIdx) :
    listCountFinsupp (canonMulIdx idx₁ idx₂).zEvenList =
      listCountFinsupp idx₁.zEvenList + listCountFinsupp idx₂.zEvenList := by
  ext k; simp [canonMulIdx_zEvenList_count_of_even h]

private lemma listCountFinsupp_canonMulIdx_zOdd_odd {idx₁ : BasisIdx}
    (h : idx₁.zOddList.length = idx₁.zEvenList.length + 1) (idx₂ : BasisIdx) :
    listCountFinsupp (canonMulIdx idx₁ idx₂).zOddList =
      listCountFinsupp idx₁.zOddList + listCountFinsupp idx₂.zEvenList := by
  ext k; simp [canonMulIdx_zOddList_count_of_odd h]

private lemma listCountFinsupp_canonMulIdx_zEven_odd {idx₁ : BasisIdx}
    (h : idx₁.zOddList.length = idx₁.zEvenList.length + 1) (idx₂ : BasisIdx) :
    listCountFinsupp (canonMulIdx idx₁ idx₂).zEvenList =
      listCountFinsupp idx₁.zEvenList + listCountFinsupp idx₂.zOddList := by
  ext k; simp [canonMulIdx_zEvenList_count_of_odd h]

private lemma canonMulIdx_zLen_add (idx₁ idx₂ : BasisIdx) :
    (canonMulIdx idx₁ idx₂).zOddList.length + (canonMulIdx idx₁ idx₂).zEvenList.length =
      (idx₁.zOddList.length + idx₁.zEvenList.length) +
        (idx₂.zOddList.length + idx₂.zEvenList.length) := by
  rcases idx₁.zLength_rel with h | h
  · rw [canonMulIdx_zOddList_of_even h, canonMulIdx_zEvenList_of_even h,
      List.length_insertionSort, List.length_insertionSort, List.length_append, List.length_append]
    omega
  · rw [canonMulIdx_zOddList_of_odd h, canonMulIdx_zEvenList_of_odd h,
      List.length_insertionSort, List.length_insertionSort, List.length_append, List.length_append]
    omega

@[simp] theorem canonMulIdx_default_left (idx : BasisIdx) : canonMulIdx default idx = idx := by
  apply BasisIdx.ext
  · rw [canonMulIdx_yList, BasisIdx.yList_default, List.nil_append]
    exact (List.perm_insertionSort _ _).eq_of_pairwise' (List.pairwise_insertionSort _ _)
      idx.yList_pairwise
  · exact canonMulIdx_zOddList_eq_of_pureY_left BasisIdx.isPureY_default idx
  · exact canonMulIdx_zEvenList_eq_of_pureY_left BasisIdx.isPureY_default idx

@[simp] theorem canonMulIdx_default_right (idx : BasisIdx) : canonMulIdx idx default = idx := by
  apply BasisIdx.ext
  · rw [canonMulIdx_yList, BasisIdx.yList_default, List.append_nil]
    exact (List.perm_insertionSort _ _).eq_of_pairwise' (List.pairwise_insertionSort _ _)
      idx.yList_pairwise
  · exact canonMulIdx_zOddList_eq_of_pureZ_right idx BasisIdx.isPureY_default
  · exact canonMulIdx_zEvenList_eq_of_pureZ_right idx BasisIdx.isPureY_default

/-- Lemma `\label{mult}` (strict): left multiplication by a pure-`y` basis index preserves `<`. -/
theorem canonMulIdx_lt_of_pureY_left {idxM idxN idxN' : BasisIdx} (hM : idxM.isPureY)
    (hN : idxN < idxN') : canonMulIdx idxM idxN < canonMulIdx idxM idxN' := by
  by_cases h1 : idxN.isPureY <;> by_cases h2 : idxN'.isPureY
  · have hm1 : (canonMulIdx idxM idxN).isPureY := canonMulIdx_isPureY_iff.mpr ⟨hM, h1⟩
    have hm2 : (canonMulIdx idxM idxN').isPureY := canonMulIdx_isPureY_iff.mpr ⟨hM, h2⟩
    rw [BasisIdx.lt_of_pureY_iff hm1 hm2, listCountFinsupp_canonMulIdx_yList,
      listCountFinsupp_canonMulIdx_yList, add_comm (listCountFinsupp idxM.yList),
      add_comm (listCountFinsupp idxM.yList)]
    exact colex_add_lt_add _ ((BasisIdx.lt_of_pureY_iff h1 h2).mp hN)
  · exact BasisIdx.pureY_lt_not_pureY (canonMulIdx_isPureY_iff.mpr ⟨hM, h1⟩)
      (mt canonMulIdx_isPureY_iff.mp fun ⟨_, hc⟩ ↦ h2 hc)
  · exact absurd hN (not_lt_of_gt (BasisIdx.pureY_lt_not_pureY h2 h1))
  · have hm1 : ¬ (canonMulIdx idxM idxN).isPureY :=
      mt canonMulIdx_isPureY_iff.mp fun ⟨_, hc⟩ ↦ h1 hc
    have hm2 : ¬ (canonMulIdx idxM idxN').isPureY :=
      mt canonMulIdx_isPureY_iff.mp fun ⟨_, hc⟩ ↦ h2 hc
    rw [BasisIdx.lt_of_not_pureY_iff hm1 hm2, canonMulIdx_zOddList_eq_of_pureY_left hM,
      canonMulIdx_zOddList_eq_of_pureY_left hM, canonMulIdx_zEvenList_eq_of_pureY_left hM,
      canonMulIdx_zEvenList_eq_of_pureY_left hM, listCountFinsupp_canonMulIdx_yList,
      listCountFinsupp_canonMulIdx_yList, add_comm (listCountFinsupp idxM.yList),
      add_comm (listCountFinsupp idxM.yList)]
    rw [BasisIdx.lt_of_not_pureY_iff h1 h2] at hN
    rcases hN with hlen | ⟨hlen, heven⟩ | ⟨hlen, heven, hodd⟩ | ⟨hlen, heven, hodd, hy⟩
    · exact Or.inl hlen
    · exact Or.inr (Or.inl ⟨hlen, heven⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hlen, heven, hodd⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hlen, heven, hodd, colex_add_lt_add _ hy⟩))

/-- Lemma `\label{mult}`: left multiplication by a pure-`y` basis index preserves `≤`. -/
theorem canonMulIdx_le_of_pureY_left {idxM idxN idxN' : BasisIdx} (hM : idxM.isPureY)
    (hN : idxN ≤ idxN') : canonMulIdx idxM idxN ≤ canonMulIdx idxM idxN' := by
  rcases lt_or_eq_of_le hN with hlt | rfl
  · exact le_of_lt (canonMulIdx_lt_of_pureY_left hM hlt)
  · exact le_rfl

/-- Left multiplication by a pure-`y` basis element incurs no sign flip in the quotient algebra. -/
theorem basisElem_mul_basisElem_of_pureY_left (D : Type*) [CommRing D] {idxM : BasisIdx}
    (hM : idxM.isPureY) (idxN : BasisIdx) :
    basisElem D idxM * basisElem D idxN = basisElem D (canonMulIdx idxM idxN) := by
  rw [basisElem_mul_basisElem, canonMulSignExp_eq_zero_of_pureY hM, pow_zero, one_smul]

/-- Lemma `\label{mult1}`: for pure-`y` basis indices `idxM, idxN`, `idxM ≤ canonMulIdx idxM idxN`.
-/
theorem le_canonMulIdx_of_pureY {idxM idxN : BasisIdx} (hM : idxM.isPureY) (hN : idxN.isPureY) :
    idxM ≤ canonMulIdx idxM idxN := by
  have hm : (canonMulIdx idxM idxN).isPureY := canonMulIdx_isPureY_iff.mpr ⟨hM, hN⟩
  refine le_of_not_gt fun hlt ↦ ?_
  simp only [BasisIdx.lt_of_pureY_iff hm hM, Finsupp.Colex.lt_iff, ofColex_toColex] at hlt
  obtain ⟨k, _, hlt_k⟩ := hlt
  rw [listCountFinsupp_canonMulIdx_yList, Finsupp.add_apply] at hlt_k; omega

/-- Lemma `\label{mult2}`: for pure-`z` basis indices `idxM, idxN`, `idxM ≤ canonMulIdx idxM idxN`.
-/
theorem le_canonMulIdx_of_pureZ {idxM idxN : BasisIdx} (hM : idxM.yList = [])
    (hN : idxN.yList = []) : idxM ≤ canonMulIdx idxM idxN := by
  by_cases hpM : idxM.isPureY
  · have hdef : idxM = default :=
      BasisIdx.ext hM (BasisIdx.isPureY_iff.mp hpM) (idxM.zEvenList_eq_nil_of_isPureY hpM)
    rw [hdef]; exact BasisIdx.default_le _
  · by_cases hpN : idxN.isPureY
    · have hdef : idxN = default :=
        BasisIdx.ext hN (BasisIdx.isPureY_iff.mp hpN) (idxN.zEvenList_eq_nil_of_isPureY hpN)
      rw [hdef, canonMulIdx_default_right]
    · have hnot : ¬ (canonMulIdx idxM idxN).isPureY :=
        mt canonMulIdx_isPureY_iff.mp fun ⟨hc, _⟩ ↦ hpM hc
      have hpos : 0 < idxN.zOddList.length :=
        List.length_pos_iff.mpr (mt BasisIdx.isPureY_iff.mpr hpN)
      refine le_of_lt ((BasisIdx.lt_of_not_pureY_iff hpM hnot).mpr (Or.inl ?_))
      rw [canonMulIdx_zLen_add]; omega

/-- Right multiplication by a pure-`z` basis element incurs no sign flip in the quotient algebra. -/
theorem basisElem_mul_basisElem_of_pureZ_right (D : Type*) [CommRing D] (idxM : BasisIdx)
    {idxN : BasisIdx} (hN : idxN.yList = []) :
    basisElem D idxM * basisElem D idxN = basisElem D (canonMulIdx idxM idxN) := by
  rw [basisElem_mul_basisElem, canonMulSignExp_eq_zero_of_pureZ idxM hN, pow_zero, one_smul]

/-- Commutativity of `canonMulIdx` when the right factor is pure in `y`. -/
theorem canonMulIdx_comm_of_pureY_right {idxM : BasisIdx} (hM : idxM.isPureY) (idxP : BasisIdx) :
    canonMulIdx idxP idxM = canonMulIdx idxM idxP := by
  apply BasisIdx.ext
  · rw [canonMulIdx_yList, canonMulIdx_yList]
    exact ((List.perm_insertionSort _ _).trans
      (List.perm_append_comm.trans (List.perm_insertionSort _ _).symm)).eq_of_pairwise'
      (List.pairwise_insertionSort _ _) (List.pairwise_insertionSort _ _)
  · rw [canonMulIdx_zOddList_eq_of_pureZ_right idxP hM,
      canonMulIdx_zOddList_eq_of_pureY_left hM idxP]
  · rw [canonMulIdx_zEvenList_eq_of_pureZ_right idxP hM,
      canonMulIdx_zEvenList_eq_of_pureY_left hM idxP]

/-- Lemma `\label{mult3}`(a) (strict): right multiplication by pure-`y` `idxM` preserves `<`. -/
theorem canonMulIdx_lt_of_pureY_right {idxM idxP idxP' : BasisIdx} (hM : idxM.isPureY)
    (hP : idxP < idxP') : canonMulIdx idxP idxM < canonMulIdx idxP' idxM := by
  rw [canonMulIdx_comm_of_pureY_right hM idxP, canonMulIdx_comm_of_pureY_right hM idxP']
  exact canonMulIdx_lt_of_pureY_left hM hP

/-- Lemma `\label{mult3}`(a): right multiplication by pure-`y` `idxM` preserves `≤`. -/
theorem canonMulIdx_le_of_pureY_right {idxM idxP idxP' : BasisIdx} (hM : idxM.isPureY)
    (hP : idxP ≤ idxP') : canonMulIdx idxP idxM ≤ canonMulIdx idxP' idxM := by
  rcases lt_or_eq_of_le hP with hlt | rfl
  · exact le_of_lt (canonMulIdx_lt_of_pureY_right hM hlt)
  · exact le_rfl

private lemma canonMulIdx_zEvenList_shift {idxP idxP' : BasisIdx}
    (hlen : idxP.zOddList.length + idxP.zEvenList.length =
      idxP'.zOddList.length + idxP'.zEvenList.length)
    (idxN : BasisIdx) :
    ∃ c : ℕ →₀ ℕ,
      listCountFinsupp (canonMulIdx idxP idxN).zEvenList =
        listCountFinsupp idxP.zEvenList + c ∧
      listCountFinsupp (canonMulIdx idxP' idxN).zEvenList =
        listCountFinsupp idxP'.zEvenList + c := by
  rcases idxP.zLength_rel with hp1 | hp1 <;> rcases idxP'.zLength_rel with hp2 | hp2
  · exact ⟨listCountFinsupp idxN.zEvenList,
      listCountFinsupp_canonMulIdx_zEven_even hp1 idxN,
      listCountFinsupp_canonMulIdx_zEven_even hp2 idxN⟩
  · omega
  · omega
  · exact ⟨listCountFinsupp idxN.zOddList,
      listCountFinsupp_canonMulIdx_zEven_odd hp1 idxN,
      listCountFinsupp_canonMulIdx_zEven_odd hp2 idxN⟩

private lemma canonMulIdx_zOddList_shift {idxP idxP' : BasisIdx}
    (hlen : idxP.zOddList.length + idxP.zEvenList.length =
      idxP'.zOddList.length + idxP'.zEvenList.length)
    (idxN : BasisIdx) :
    ∃ c : ℕ →₀ ℕ,
      listCountFinsupp (canonMulIdx idxP idxN).zOddList =
        listCountFinsupp idxP.zOddList + c ∧
      listCountFinsupp (canonMulIdx idxP' idxN).zOddList =
        listCountFinsupp idxP'.zOddList + c := by
  rcases idxP.zLength_rel with hp1 | hp1 <;> rcases idxP'.zLength_rel with hp2 | hp2
  · exact ⟨listCountFinsupp idxN.zOddList,
      listCountFinsupp_canonMulIdx_zOdd_even hp1 idxN,
      listCountFinsupp_canonMulIdx_zOdd_even hp2 idxN⟩
  · omega
  · omega
  · exact ⟨listCountFinsupp idxN.zEvenList,
      listCountFinsupp_canonMulIdx_zOdd_odd hp1 idxN,
      listCountFinsupp_canonMulIdx_zOdd_odd hp2 idxN⟩

/-- Lemma `\label{mult3}`(b) (strict): right multiplication by pure-`z` `idxN` preserves `<`,
across both even and odd `z`-degree parity cases. -/
theorem canonMulIdx_lt_of_pureZ_right {idxN idxP idxP' : BasisIdx} (hN : idxN.yList = [])
    (hP : idxP < idxP') : canonMulIdx idxP idxN < canonMulIdx idxP' idxN := by
  by_cases hpN : idxN.isPureY
  · have hdef : idxN = default :=
      BasisIdx.ext hN (BasisIdx.isPureY_iff.mp hpN) (idxN.zEvenList_eq_nil_of_isPureY hpN)
    simpa only [hdef, canonMulIdx_default_right] using hP
  · have hm1 : ¬ (canonMulIdx idxP idxN).isPureY :=
      mt canonMulIdx_isPureY_iff.mp fun ⟨_, hc⟩ ↦ hpN hc
    have hm2 : ¬ (canonMulIdx idxP' idxN).isPureY :=
      mt canonMulIdx_isPureY_iff.mp fun ⟨_, hc⟩ ↦ hpN hc
    rw [BasisIdx.lt_of_not_pureY_iff hm1 hm2, canonMulIdx_zLen_add, canonMulIdx_zLen_add]
    have hyeq1 :
        listCountFinsupp (canonMulIdx idxP idxN).yList = listCountFinsupp idxP.yList := by
      rw [listCountFinsupp_canonMulIdx_yList, hN, listCountFinsupp_nil, add_zero]
    have hyeq2 :
        listCountFinsupp (canonMulIdx idxP' idxN).yList = listCountFinsupp idxP'.yList := by
      rw [listCountFinsupp_canonMulIdx_yList, hN, listCountFinsupp_nil, add_zero]
    have hm_even : ∀ (hp : idxP.zOddList.length + idxP.zEvenList.length =
          idxP'.zOddList.length + idxP'.zEvenList.length),
        idxP.zEvenList = idxP'.zEvenList →
          (canonMulIdx idxP idxN).zEvenList = (canonMulIdx idxP' idxN).zEvenList := by
      intro hp hev
      obtain ⟨ce, hce1, hce2⟩ := canonMulIdx_zEvenList_shift hp idxN
      exact eq_of_listCountFinsupp_eq_of_pairwise (canonMulIdx idxP idxN).zEvenList_pairwise
        (canonMulIdx idxP' idxN).zEvenList_pairwise (by rw [hce1, hce2, hev])
    have hm_odd : ∀ (hp : idxP.zOddList.length + idxP.zEvenList.length =
          idxP'.zOddList.length + idxP'.zEvenList.length),
        idxP.zOddList = idxP'.zOddList →
          (canonMulIdx idxP idxN).zOddList = (canonMulIdx idxP' idxN).zOddList := by
      intro hp hod
      obtain ⟨co, hco1, hco2⟩ := canonMulIdx_zOddList_shift hp idxN
      exact eq_of_listCountFinsupp_eq_of_pairwise (canonMulIdx idxP idxN).zOddList_pairwise
        (canonMulIdx idxP' idxN).zOddList_pairwise (by rw [hco1, hco2, hod])
    by_cases h1 : idxP.isPureY <;> by_cases h2 : idxP'.isPureY
    · have hlen0 : idxP.zOddList.length + idxP.zEvenList.length =
          idxP'.zOddList.length + idxP'.zEvenList.length := by
        simp only [BasisIdx.isPureY_iff.mp h1, idxP.zEvenList_eq_nil_of_isPureY h1,
          BasisIdx.isPureY_iff.mp h2, idxP'.zEvenList_eq_nil_of_isPureY h2]
      refine Or.inr (Or.inr (Or.inr ⟨by rw [hlen0],
        hm_even hlen0 (by rw [idxP.zEvenList_eq_nil_of_isPureY h1,
          idxP'.zEvenList_eq_nil_of_isPureY h2]),
        hm_odd hlen0 (by rw [BasisIdx.isPureY_iff.mp h1, BasisIdx.isPureY_iff.mp h2]), ?_⟩))
      rw [hyeq1, hyeq2]; exact (BasisIdx.lt_of_pureY_iff h1 h2).mp hP
    · have hpos : 0 < idxP'.zOddList.length :=
        List.length_pos_iff.mpr (mt BasisIdx.isPureY_iff.mpr h2)
      refine Or.inl ?_
      simp only [BasisIdx.isPureY_iff.mp h1, idxP.zEvenList_eq_nil_of_isPureY h1, List.length_nil]
      omega
    · exact absurd hP (not_lt_of_gt (BasisIdx.pureY_lt_not_pureY h2 h1))
    · rw [BasisIdx.lt_of_not_pureY_iff h1 h2] at hP
      rcases hP with hlen | ⟨hlen, heven⟩ | ⟨hlen, heven, hodd⟩ | ⟨hlen, heven, hodd, hy⟩
      · exact Or.inl (by omega)
      · obtain ⟨ce, hce1, hce2⟩ := canonMulIdx_zEvenList_shift hlen idxN
        refine Or.inr (Or.inl ⟨by rw [hlen], ?_⟩)
        rw [hce1, hce2]; exact colex_add_lt_add ce heven
      · obtain ⟨co, hco1, hco2⟩ := canonMulIdx_zOddList_shift hlen idxN
        refine Or.inr (Or.inr (Or.inl ⟨by rw [hlen], hm_even hlen heven, ?_⟩))
        rw [hco1, hco2]; exact colex_add_lt_add co hodd
      · refine Or.inr (Or.inr (Or.inr ⟨by rw [hlen], hm_even hlen heven, hm_odd hlen hodd, ?_⟩))
        rwa [hyeq1, hyeq2]

/-- Lemma `\label{mult3}`(b): right multiplication by pure-`z` `idxN` preserves `≤`. -/
theorem canonMulIdx_le_of_pureZ_right {idxN idxP idxP' : BasisIdx} (hN : idxN.yList = [])
    (hP : idxP ≤ idxP') : canonMulIdx idxP idxN ≤ canonMulIdx idxP' idxN := by
  rcases lt_or_eq_of_le hP with hlt | rfl
  · exact le_of_lt (canonMulIdx_lt_of_pureZ_right hN hlt)
  · exact le_rfl

/-- Lemma `\label{mult4}`(a) (first factor): `shiftBasisIdx1 φ` is strictly monotone. -/
theorem shiftBasisIdx1_strictMono (φ : ℕ ↪o ℕ) : StrictMono (shiftBasisIdx1 φ) := fun _ _ h ↦ by
  rw [BasisIdx.lt_iff_xi_lt, xi_shiftBasisIdx1, xi_shiftBasisIdx1]
  exact OrderSeq.shiftV1_strictMono φ h

/-- Lemma `\label{mult4}`(a) (second factor): `shiftBasisIdx2 φ` is strictly monotone. -/
theorem shiftBasisIdx2_strictMono (φ : ℕ ↪o ℕ) : StrictMono (shiftBasisIdx2 φ) := fun _ _ h ↦ by
  rw [BasisIdx.lt_iff_xi_lt, xi_shiftBasisIdx2, xi_shiftBasisIdx2]
  exact OrderSeq.shiftV2_strictMono φ h

/-- Lemma `\label{mult4}`(b): `shiftBasisIdx φ` is strictly monotone. -/
theorem shiftBasisIdx_strictMono (φ : ℕ ↪o ℕ) : StrictMono (shiftBasisIdx φ) := fun _ _ h ↦ by
  rw [BasisIdx.lt_iff_xi_lt, xi_shiftBasisIdx, xi_shiftBasisIdx]
  exact OrderSeq.shiftV_strictMono φ h

end MonotonicityAndMultiplication

/-! ### 5. Factorization `\label{mult5}` and Witnesses -/

section SubwordFactorizationAndWitnesses

private lemma sub_add_eq_of_le {a b : ℕ →₀ ℕ} (h : a ≤ b) : (b - a) + a = b := by
  ext k; simp only [Finsupp.add_apply, Finsupp.tsub_apply]; exact Nat.sub_add_cancel (h k)

private lemma length_sortedList_sub_add {l₁ l₂ : List ℕ}
    (h : listCountFinsupp l₁ ≤ listCountFinsupp l₂) :
    (sortedListOfFinsupp (listCountFinsupp l₂ - listCountFinsupp l₁)).length + l₁.length =
      l₂.length := by
  rw [length_sortedListOfFinsupp, ← sum_listCountFinsupp l₁, ← sum_listCountFinsupp l₂,
    ← Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), sub_add_eq_of_le h]

private lemma eq_of_listCountFinsupp_add_eq {l₁ l₂ l₃ : List ℕ}
    (h₁ : l₁.Pairwise (· ≤ ·)) (h₂ : l₂.Pairwise (· ≤ ·))
    (hle : listCountFinsupp l₃ ≤ listCountFinsupp l₂)
    (heq : listCountFinsupp l₁ =
      listCountFinsupp l₃ + (listCountFinsupp l₂ - listCountFinsupp l₃)) : l₁ = l₂ :=
  eq_of_listCountFinsupp_eq_of_pairwise h₁ h₂ (by rw [heq, add_comm, sub_add_eq_of_le hle])

/-- Lemma `\label{mult5}` (index form): if `subwordBasisIdxLE idx₁ idx₂`, then there exist a
monotone injection `φ : ℕ ↪o ℕ`, a pure-`y` `idxN`, and a pure-`z` `idxP` such that
`canonMulIdx idxN (canonMulIdx (shiftBasisIdx φ idx₁) idxP) = idx₂`. -/
theorem exists_shift_mul_eq_of_subwordBasisIdxLE {idx₁ idx₂ : BasisIdx}
    (h : subwordBasisIdxLE idx₁ idx₂) :
    ∃ (φ : ℕ ↪o ℕ) (idxN idxP : BasisIdx),
      idxN.isPureY ∧ idxP.yList = [] ∧
        canonMulIdx idxN (canonMulIdx (shiftBasisIdx φ idx₁) idxP) = idx₂ := by
  by_cases h1 : idx₁.isPureY
  · have h2 : idx₂.isPureY := (subwordBasisIdxLE_same_class h).mp h1
    have hv : OrderSeq.subwordSeqLE
        (OrderSeq.toTrimmedSeqOne (listCountFinsupp idx₁.yList))
        (OrderSeq.toTrimmedSeqOne (listCountFinsupp idx₂.yList)) := by
      simpa only [subwordBasisIdxLE_def, xi_of_isPureY h1, xi_of_isPureY h2,
        OrderSeq.subwordVLE_inl_inl, OrderSeq.ofSeqOrder_toSeqOrder] using h
    obtain ⟨φ, hφ⟩ := OrderSeq.subwordSeqLE_iff_exists_le_shiftSeq.mp hv
    have hy_le : listCountFinsupp (shiftBasisIdx φ idx₁).yList ≤ listCountFinsupp idx₂.yList := by
      have h0 := OrderSeq.seqCoord_mono hφ 0
      rwa [OrderSeq.seqCoord_shiftSeq, OrderSeq.seqCoord_toTrimmedSeqOne,
        OrderSeq.seqCoord_toTrimmedSeqOne, ← listCountFinsupp_map, ← shiftBasisIdx_yList] at h0
    let idxN := BasisIdx.mk (sortedListOfFinsupp (listCountFinsupp idx₂.yList -
      listCountFinsupp (shiftBasisIdx φ idx₁).yList)) [] []
      (pairwise_sortedListOfFinsupp _) .nil .nil (Or.inl rfl)
    refine ⟨φ, idxN, default, BasisIdx.isPureY_iff.mpr rfl, rfl, ?_⟩
    rw [canonMulIdx_default_right]
    apply BasisIdx.ext
    · exact eq_of_listCountFinsupp_add_eq (canonMulIdx idxN (shiftBasisIdx φ idx₁)).yList_pairwise
        idx₂.yList_pairwise hy_le (by rw [listCountFinsupp_canonMulIdx_yList, BasisIdx.yList_mk,
          listCountFinsupp_sortedListOfFinsupp, add_comm])
    · rw [canonMulIdx_zOddList_eq_of_pureY_left (BasisIdx.isPureY_iff.mpr rfl),
        shiftBasisIdx_zOddList, BasisIdx.isPureY_iff.mp h1, BasisIdx.isPureY_iff.mp h2,
        List.map_nil]
    · rw [canonMulIdx_zEvenList_eq_of_pureY_left (BasisIdx.isPureY_iff.mpr rfl),
        shiftBasisIdx_zEvenList, idx₁.zEvenList_eq_nil_of_isPureY h1,
        idx₂.zEvenList_eq_nil_of_isPureY h2, List.map_nil]
  · have h2 : ¬ idx₂.isPureY := mt (subwordBasisIdxLE_same_class h).mpr h1
    have hv : OrderSeq.subwordSeqLE (toSeqThree idx₁) (toSeqThree idx₂) := by
      simpa only [subwordBasisIdxLE_def, xi_of_not_isPureY h1, xi_of_not_isPureY h2,
        OrderSeq.subwordVLE_inr_inr, OrderSeq.V2.val_mk] using h
    obtain ⟨φ, hφ⟩ := OrderSeq.subwordSeqLE_iff_exists_le_shiftSeq.mp hv
    rw [← toSeqThree_shiftBasisIdx] at hφ
    have hy_le : listCountFinsupp (shiftBasisIdx φ idx₁).yList ≤ listCountFinsupp idx₂.yList := by
      simpa only [seqCoord_toSeqThree_zero] using OrderSeq.seqCoord_mono hφ 0
    have hodd_le :
        listCountFinsupp (shiftBasisIdx φ idx₁).zOddList ≤ listCountFinsupp idx₂.zOddList := by
      simpa only [seqCoord_toSeqThree_one] using OrderSeq.seqCoord_mono hφ 1
    have heven_le :
        listCountFinsupp (shiftBasisIdx φ idx₁).zEvenList ≤ listCountFinsupp idx₂.zEvenList := by
      simpa only [seqCoord_toSeqThree_two] using OrderSeq.seqCoord_mono hφ 2
    let sY := listCountFinsupp idx₂.yList - listCountFinsupp (shiftBasisIdx φ idx₁).yList
    let sOdd := listCountFinsupp idx₂.zOddList - listCountFinsupp (shiftBasisIdx φ idx₁).zOddList
    let sEven :=
      listCountFinsupp idx₂.zEvenList - listCountFinsupp (shiftBasisIdx φ idx₁).zEvenList
    let idxN := BasisIdx.mk (sortedListOfFinsupp sY) [] []
      (pairwise_sortedListOfFinsupp _) .nil .nil (Or.inl rfl)
    have hN : idxN.isPureY := BasisIdx.isPureY_iff.mpr rfl
    have hlen_odd := length_sortedList_sub_add hodd_le
    have hlen_even := length_sortedList_sub_add heven_le
    change (sortedListOfFinsupp sOdd).length + (shiftBasisIdx φ idx₁).zOddList.length =
      idx₂.zOddList.length at hlen_odd
    change (sortedListOfFinsupp sEven).length + (shiftBasisIdx φ idx₁).zEvenList.length =
      idx₂.zEvenList.length at hlen_even
    have hy_fin : ∀ idxP : BasisIdx, idxP.yList = [] →
        (canonMulIdx idxN (canonMulIdx (shiftBasisIdx φ idx₁) idxP)).yList = idx₂.yList := by
      intro idxP hP
      exact eq_of_listCountFinsupp_add_eq
        (canonMulIdx idxN (canonMulIdx (shiftBasisIdx φ idx₁) idxP)).yList_pairwise
        idx₂.yList_pairwise hy_le (by rw [listCountFinsupp_canonMulIdx_yList,
          listCountFinsupp_canonMulIdx_yList, hP, listCountFinsupp_nil, add_zero, BasisIdx.yList_mk,
          listCountFinsupp_sortedListOfFinsupp, add_comm])
    rcases (shiftBasisIdx φ idx₁).zLength_rel with hp_even | hp_odd
    · let idxP := BasisIdx.mk [] (sortedListOfFinsupp sOdd) (sortedListOfFinsupp sEven) .nil
        (pairwise_sortedListOfFinsupp _) (pairwise_sortedListOfFinsupp _)
        (by rcases idx₂.zLength_rel with h2e | h2o <;> omega)
      refine ⟨φ, idxN, idxP, hN, rfl, BasisIdx.ext (hy_fin idxP rfl) ?_ ?_⟩
      · exact eq_of_listCountFinsupp_add_eq
          (canonMulIdx idxN (canonMulIdx (shiftBasisIdx φ idx₁) idxP)).zOddList_pairwise
          idx₂.zOddList_pairwise hodd_le (by rw [canonMulIdx_zOddList_eq_of_pureY_left hN,
            listCountFinsupp_canonMulIdx_zOdd_even hp_even, BasisIdx.zOddList_mk,
            listCountFinsupp_sortedListOfFinsupp])
      · exact eq_of_listCountFinsupp_add_eq
          (canonMulIdx idxN (canonMulIdx (shiftBasisIdx φ idx₁) idxP)).zEvenList_pairwise
          idx₂.zEvenList_pairwise heven_le (by rw [canonMulIdx_zEvenList_eq_of_pureY_left hN,
            listCountFinsupp_canonMulIdx_zEven_even hp_even, BasisIdx.zEvenList_mk,
            listCountFinsupp_sortedListOfFinsupp])
    · let idxP := BasisIdx.mk [] (sortedListOfFinsupp sEven) (sortedListOfFinsupp sOdd) .nil
        (pairwise_sortedListOfFinsupp _) (pairwise_sortedListOfFinsupp _)
        (by rcases idx₂.zLength_rel with h2e | h2o <;> omega)
      refine ⟨φ, idxN, idxP, hN, rfl, BasisIdx.ext (hy_fin idxP rfl) ?_ ?_⟩
      · exact eq_of_listCountFinsupp_add_eq
          (canonMulIdx idxN (canonMulIdx (shiftBasisIdx φ idx₁) idxP)).zOddList_pairwise
          idx₂.zOddList_pairwise hodd_le (by rw [canonMulIdx_zOddList_eq_of_pureY_left hN,
            listCountFinsupp_canonMulIdx_zOdd_odd hp_odd, BasisIdx.zEvenList_mk,
            listCountFinsupp_sortedListOfFinsupp])
      · exact eq_of_listCountFinsupp_add_eq
          (canonMulIdx idxN (canonMulIdx (shiftBasisIdx φ idx₁) idxP)).zEvenList_pairwise
          idx₂.zEvenList_pairwise heven_le (by rw [canonMulIdx_zEvenList_eq_of_pureY_left hN,
            listCountFinsupp_canonMulIdx_zEven_odd hp_odd, BasisIdx.zOddList_mk,
            listCountFinsupp_sortedListOfFinsupp])

/-- Lemma `\label{mult5}` (quotient form): if `subwordBasisIdxLE idx₁ idx₂`, then there exist
`φ : ℕ ↪o ℕ`, pure-`y` `idxN`, and pure-`z` `idxP` with
`basisElem D idxN * shiftQuotientAlgHom D φ (basisElem D idx₁) * basisElem D idxP =
basisElem D idx₂`. -/
theorem exists_shiftQuotientAlgHom_mul_eq (D : Type*) [CommRing D] {idx₁ idx₂ : BasisIdx}
    (h : subwordBasisIdxLE idx₁ idx₂) :
    ∃ (φ : ℕ ↪o ℕ) (idxN idxP : BasisIdx),
      idxN.isPureY ∧ idxP.yList = [] ∧
        basisElem D idxN * shiftQuotientAlgHom D φ (basisElem D idx₁) * basisElem D idxP =
          basisElem D idx₂ := by
  obtain ⟨φ, idxN, idxP, hN, hP, hmul⟩ := exists_shift_mul_eq_of_subwordBasisIdxLE h
  refine ⟨φ, idxN, idxP, hN, hP, ?_⟩
  rw [mul_assoc, shiftQuotientAlgHom_basisElem,
    basisElem_mul_basisElem_of_pureZ_right D (shiftBasisIdx φ idx₁) hP,
    basisElem_mul_basisElem_of_pureY_left D hN, hmul]

/-- Lemma `\label{mult5}` (pure-`z` list variant): if `subwordBasisIdxLE idx₁ idx₂`, then there
exist `φ : ℕ ↪o ℕ`, pure-`y` `idxN`, and `zs : List ℕ` with
`basisElem D idxN * shiftQuotientAlgHom D φ (basisElem D idx₁) *
(zs.map (Ideal.Quotient.mk (basisIdeal D).asIdeal ∘ zVar D)).prod = basisElem D idx₂`. -/
theorem exists_shiftQuotientAlgHom_mul_zList_eq (D : Type*) [CommRing D] {idx₁ idx₂ : BasisIdx}
    (h : subwordBasisIdxLE idx₁ idx₂) :
    ∃ (φ : ℕ ↪o ℕ) (idxN : BasisIdx) (zs : List ℕ),
      idxN.isPureY ∧
        basisElem D idxN * shiftQuotientAlgHom D φ (basisElem D idx₁) *
            (zs.map (Ideal.Quotient.mk (basisIdeal D).asIdeal ∘ zVar D)).prod =
          basisElem D idx₂ := by
  obtain ⟨φ, idxN, idxP, hN, hP, heq⟩ := exists_shiftQuotientAlgHom_mul_eq D h
  refine ⟨φ, idxN, altZList idxP.zOddList idxP.zEvenList, hN, ?_⟩
  have hP_eq : basisElem D idxP =
      ((altZList idxP.zOddList idxP.zEvenList).map
        (Ideal.Quotient.mk (basisIdeal D).asIdeal ∘ zVar D)).prod := by
    rw [basisElem_def, toBasisMonomial_def, hP, List.map_nil, List.prod_nil, one_mul,
      ← Ideal.Quotient.mkₐ_eq_mk D, map_list_prod, List.map_map]
  rwa [← hP_eq]

/-! ### Witnesses -/

/-- Order witness on `BasisIdx`: `y₂^3 < z₀` (`B₁ < B₂`), and `z₀ < z₀ z₀` inside `B₂`. -/
theorem basisIdx_order_witness :
    BasisIdx.mk [2, 2, 2] [] [] (by decide) .nil .nil (Or.inl rfl) <
        BasisIdx.mk [] [0] [] .nil (by decide) .nil (Or.inr rfl) ∧
      BasisIdx.mk [] [0] [] .nil (by decide) .nil (Or.inr rfl) <
        BasisIdx.mk [] [0] [0] .nil (by decide) (by decide) (Or.inl rfl) := by
  refine ⟨BasisIdx.pureY_lt_not_pureY (BasisIdx.isPureY_iff.mpr rfl)
      (by rw [BasisIdx.isPureY_iff]; decide), ?_⟩
  rw [BasisIdx.lt_of_not_pureY_iff (by rw [BasisIdx.isPureY_iff]; decide)
      (by rw [BasisIdx.isPureY_iff]; decide)]
  left; decide

/-- `\label{comp}` witness on an odd `z`-degree element (`y₀ z₀ z₁ z₂`) under `i ↦ i + 2`. -/
theorem comp_shiftBasisIdx_odd_witness :
    let φ : ℕ ↪o ℕ :=
      OrderEmbedding.ofStrictMono (fun i ↦ i + 2) fun _ _ h ↦ Nat.add_lt_add_right h 2
    let idx := BasisIdx.mk [0] [0, 2] [1] (by decide) (by decide) (by decide) (Or.inr rfl)
    xi (shiftBasisIdx φ idx) = OrderSeq.shiftV φ (xi idx) :=
  xi_shiftBasisIdx _ _

/-- `\label{mult5}` witness in `B₂` (even `z`-degree `z₀ z₁` into odd `z`-degree `y₀ z₁ z₂ z₃`
over `ℤ`). -/
theorem mult5_even_zDegree_witness :
    let φ : ℕ ↪o ℕ :=
      OrderEmbedding.ofStrictMono (fun i ↦ i + 1) fun _ _ h ↦ Nat.add_lt_add_right h 1
    let idx₁ := BasisIdx.mk [] [0] [1] .nil (by decide) (by decide) (Or.inl rfl)
    let idx₂ := BasisIdx.mk [0] [1, 3] [2] (by decide) (by decide) (by decide) (Or.inr rfl)
    let idxN := BasisIdx.mk [0] [] [] (by decide) .nil .nil (Or.inl rfl)
    let idxP := BasisIdx.mk [] [3] [] .nil (by decide) .nil (Or.inr rfl)
    idxN.isPureY ∧ idxP.yList = [] ∧
      basisElem ℤ idxN * shiftQuotientAlgHom ℤ φ (basisElem ℤ idx₁) * basisElem ℤ idxP =
        basisElem ℤ idx₂ := by
  intro φ idx₁ idx₂ idxN idxP
  have hN : idxN.isPureY := BasisIdx.isPureY_iff.mpr rfl
  have hP : idxP.yList = [] := rfl
  have hφ0 : φ 0 = 1 := rfl
  have hφ1 : φ 1 = 2 := rfl
  have hmul : canonMulIdx idxN (canonMulIdx (shiftBasisIdx φ idx₁) idxP) = idx₂ := by
    apply BasisIdx.ext
    · rw [canonMulIdx_yList, canonMulIdx_yList]; simp [idxN, idxP, idx₁, idx₂]
    · rw [canonMulIdx_zOddList_eq_of_pureY_left hN, canonMulIdx_zOddList_of_even (by decide)]
      simp [idxP, idx₁, idx₂, hφ0]
    · rw [canonMulIdx_zEvenList_eq_of_pureY_left hN, canonMulIdx_zEvenList_of_even (by decide)]
      simp [idxP, idx₁, idx₂, hφ1]
  refine ⟨hN, hP, ?_⟩
  rw [mul_assoc, shiftQuotientAlgHom_basisElem,
    basisElem_mul_basisElem_of_pureZ_right ℤ (shiftBasisIdx φ idx₁) hP,
    basisElem_mul_basisElem_of_pureY_left ℤ hN, hmul]

/-- `\label{mult5}` witness in `B₂` (odd `z`-degree `z₀` into even `z`-degree `y₁ z₂ z₃` over `ℤ`,
exercising the odd-degree `zOdd`/`zEven` swap). -/
theorem mult5_odd_zDegree_witness :
    let φ : ℕ ↪o ℕ :=
      OrderEmbedding.ofStrictMono (fun i ↦ i + 2) fun _ _ h ↦ Nat.add_lt_add_right h 2
    let idx₁ := BasisIdx.mk [] [0] [] .nil (by decide) .nil (Or.inr rfl)
    let idx₂ := BasisIdx.mk [1] [2] [3] (by decide) (by decide) (by decide) (Or.inl rfl)
    let idxN := BasisIdx.mk [1] [] [] (by decide) .nil .nil (Or.inl rfl)
    let idxP := BasisIdx.mk [] [3] [] .nil (by decide) .nil (Or.inr rfl)
    idxN.isPureY ∧ idxP.yList = [] ∧
      basisElem ℤ idxN * shiftQuotientAlgHom ℤ φ (basisElem ℤ idx₁) * basisElem ℤ idxP =
        basisElem ℤ idx₂ := by
  intro φ idx₁ idx₂ idxN idxP
  have hN : idxN.isPureY := BasisIdx.isPureY_iff.mpr rfl
  have hP : idxP.yList = [] := rfl
  have hφ0 : φ 0 = 2 := rfl
  have hmul : canonMulIdx idxN (canonMulIdx (shiftBasisIdx φ idx₁) idxP) = idx₂ := by
    apply BasisIdx.ext
    · rw [canonMulIdx_yList, canonMulIdx_yList]; simp [idxN, idxP, idx₁, idx₂]
    · rw [canonMulIdx_zOddList_eq_of_pureY_left hN, canonMulIdx_zOddList_of_odd (by decide)]
      simp [idxP, idx₁, idx₂, hφ0]
    · rw [canonMulIdx_zEvenList_eq_of_pureY_left hN, canonMulIdx_zEvenList_of_odd (by decide)]
      simp [idxP, idx₁, idx₂]
  refine ⟨hN, hP, ?_⟩
  rw [mul_assoc, shiftQuotientAlgHom_basisElem,
    basisElem_mul_basisElem_of_pureZ_right ℤ (shiftBasisIdx φ idx₁) hP,
    basisElem_mul_basisElem_of_pureY_left ℤ hN, hmul]

end SubwordFactorizationAndWitnesses

end GradedPair

end Papers.arxiv_2402_13982
