module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farzan Byramji, Vatsal Jha, Chandrima
   Kayal, Rajat Mittal, "Relations between monotone complexity measures based on decision tree
   complexity", arXiv:2406.07859, https://arxiv.org/abs/2406.07859. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_07859.SparsityDegree
import CslibFrontier.Computability.QueryComplexity.Relations
import Mathlib.Data.Fintype.BigOperators

/-!
# Monotone Separations (`AND_n ∘ OR_2`, GSS `Ω(mbs^{3/2})`) and Non-Vacuity Witnesses

This module formalizes Appendix E of Byramji, Jha, Kayal, and Mittal (`arXiv:2406.07859`):

## Main results

* `andOrTwo`, `sparsity_andOrTwo`, `monotoneCertificate_andOrTwo_le`:
  the function `AND_n ∘ OR_2` with `spar = 3^n` and `MCC ≤ 2`.
* `starExact`, `gssFun`, `gss_fbs_bs_separation` (**Theorem `th: GSS`**),
  `gss_fmbs_mbs_separation`, `exists_fmbs_ge_const_mul_mbs_rpow_three_halves`
  (**Lemma `lem: separation between fmbs and msb`**): explicit Boolean functions with unbounded
  `mbs` and `bs` achieving `(1 / 8) · bs(f)^{3/2} ≤ fbs(f)` and `(1 / 8) · mbs(f)^{3/2} ≤ fmbs(f)`.
* `lift_intro_witness_certificateComplexity`, `sensitivity_deg_witness_quadratic`:
  joint-hypothesis non-vacuity witnesses for `lift_intro` and `s(f)-deg`.
-/

public section

namespace Papers.arxiv_2406_07859

open Finset Cslib Cslib.BitString Cslib.QueryComplexity

/-! ### Appendix E: Exponential Sparsity vs. Constant `MCC` (`AND_n ∘ OR_2`) -/

/-- The Boolean function `AND_n ∘ OR_2` on `n * 2` variables (Appendix E, L1658):
`spar(AND_n ∘ OR_2) = 3^n` while `MCC(AND_n ∘ OR_2) ≤ 2`. -/
def andOrTwo (n : ℕ) : BooleanFunction (n * 2) :=
  blockCompose (andFun n) (orFun 2)

/-- Sparsity of `andOrTwo n` is `3^n` for `1 ≤ n` (`0` for `n = 0`). -/
theorem sparsity_andOrTwo {n : ℕ} (hn : 1 ≤ n) : sparsity (andOrTwo n) = 3 ^ n := by
  classical
  have hcoeff : ∀ W : Block (n * 2),
      monomialCoeff (andOrTwo n) W = ∏ i : Fin n, monomialCoeff (orFun 2) (blockSlice W i) := by
    apply monomialCoeff_eq_of_eq_sum (andOrTwo n)
      (fun W ↦ ∏ i : Fin n, monomialCoeff (orFun 2) (blockSlice W i))
    intro x
    have hprod : bitVal ℝ (andOrTwo n x) =
        ∏ i : Fin n,
          ∑ U : Block 2, monomialCoeff (orFun 2) U * monomial ℝ U (unpackBlocks x i) := by
      have hand : bitVal ℝ (andOrTwo n x) =
          ∏ i : Fin n, bitVal ℝ (orFun 2 (unpackBlocks x i)) := by
        rw [andOrTwo, blockCompose_apply, andFun_apply]
        by_cases hall : ∀ i : Fin n, orFun 2 (unpackBlocks x i) = true
        · rw [decide_eq_true_eq.mpr hall, bitVal_true]
          exact (Finset.prod_eq_one fun i _ ↦ by rw [hall i, bitVal_true]).symm
        · rw [decide_eq_false_iff_not.mpr hall, bitVal_false]
          push Not at hall
          obtain ⟨i, hi⟩ := hall
          have hfalse : orFun 2 (unpackBlocks x i) = false := by
            cases hv : orFun 2 (unpackBlocks x i) <;> simp_all
          exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hfalse])).symm
      rw [hand]
      exact Finset.prod_congr rfl fun i _ ↦ bitVal_eq_sum_monomialCoeff (orFun 2) _
    rw [hprod, Fintype.prod_sum]
    refine Finset.sum_bij (fun D _ ↦ (blockSliceEquiv n 2).symm D)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ (blockSliceEquiv n 2).symm.injective h)
      (fun W _ ↦ ⟨blockSlice W, Finset.mem_univ _, by
        rw [← blockSliceEquiv_apply]; exact (blockSliceEquiv n 2).symm_apply_apply W⟩) ?_
    intro D _
    rw [Finset.prod_mul_distrib]
    have hslice : blockSlice ((blockSliceEquiv n 2).symm D) = D := by
      rw [← blockSliceEquiv_apply, Equiv.apply_symm_apply]
    rw [hslice]
    congr 1
    rw [monomial_apply]
    have hiff : (∀ p ∈ (blockSliceEquiv n 2).symm D, x p = true) ↔
        ∀ i : Fin n, ∀ j ∈ D i, unpackBlocks x i j = true := by
      constructor
      · intro h i j hj
        rw [unpackBlocks_apply]
        apply h (finProdFinEquiv (i, j))
        rw [← mem_blockSlice, hslice]; exact hj
      · intro h p hp
        obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective p
        have hj : j ∈ D i := by rw [← hslice, mem_blockSlice]; exact hp
        simpa [unpackBlocks_apply] using h i j hj
    split_ifs with hp
    · have hall := hiff.mp hp
      refine Finset.prod_eq_one fun i _ ↦ ?_
      rw [monomial_apply]; simpa using hall i
    · have hnot_all : ¬∀ i : Fin n, ∀ j ∈ D i, unpackBlocks x i j = true := fun h ↦ hp (hiff.mpr h)
      push Not at hnot_all
      obtain ⟨i, j, hj, hne⟩ := hnot_all
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [monomial_apply]
      have hnot : ¬∀ j' ∈ D i, unpackBlocks x i j' = true := fun h ↦ hne (h j hj)
      simp [hnot]
  have hsupp_iff : ∀ W : Block (n * 2),
      W ∈ monomialSupport (andOrTwo n) ↔
        ∀ i : Fin n, blockSlice W i ∈ monomialSupport (orFun 2) := by
    intro W
    rw [mem_monomialSupport, hcoeff W, Finset.prod_ne_zero_iff]
    constructor
    · rintro ⟨_, hall⟩ i
      have hnz := hall i (Finset.mem_univ i)
      refine mem_monomialSupport.mpr ⟨?_, hnz⟩
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, monomialCoeff_orFun] at hnz
      simp at hnz
    · intro hall
      refine ⟨?_, fun i _ ↦ (mem_monomialSupport.mp (hall i)).2⟩
      obtain ⟨j, hj⟩ := (mem_monomialSupport.mp (hall ⟨0, hn⟩)).1
      exact ⟨finProdFinEquiv (⟨0, hn⟩, j), mem_blockSlice.mp hj⟩
  have hsp2 : (monomialSupport (orFun 2)).card = 3 := by
    rw [← sparsity_eq_card_monomialSupport, sparsity_orFun]; norm_num
  rw [sparsity_eq_card_monomialSupport]
  have hbij : (monomialSupport (andOrTwo n)).card =
      Fintype.card (Fin n → monomialSupport (orFun 2)) := by
    refine Finset.card_bij (fun W hW i ↦ ⟨blockSlice W i, (hsupp_iff W).mp hW i⟩)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro W₁ _ W₂ _ heq
      apply (blockSliceEquiv n 2).injective
      rw [blockSliceEquiv_apply, blockSliceEquiv_apply]
      funext i
      exact congrArg Subtype.val (congrFun heq i)
    · intro D _
      let W := (blockSliceEquiv n 2).symm fun i ↦ (D i).1
      have hWslice : blockSlice W = fun i ↦ (D i).1 := by
        dsimp only [W]; rw [← blockSliceEquiv_apply, Equiv.apply_symm_apply]
      refine ⟨W, (hsupp_iff W).mpr fun i ↦ by rw [hWslice]; exact (D i).2, ?_⟩
      funext i; apply Subtype.ext; exact congrFun hWslice i
  rw [hbij, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, hsp2]

/-- Monotone certificate complexity of `andOrTwo n` is at most `2` for every `n`. -/
theorem monotoneCertificate_andOrTwo_le (n : ℕ) : monotoneCertificate (andOrTwo n) ≤ 2 := by
  refine monotoneCertificate_le_iff.mpr fun x ↦ ?_
  have hmono : Monotone (andOrTwo n) := fun a b hab ↦ by
    rw [andOrTwo, blockCompose_apply, blockCompose_apply]
    exact monotone_threshold n fun i ↦ monotone_threshold 1 fun j ↦ by
      rw [unpackBlocks_apply, unpackBlocks_apply]; exact hab _
  cases hx : andOrTwo n x
  · have hx' := hx
    rw [andOrTwo, blockCompose_apply, andFun_apply, decide_eq_false_iff_not] at hx'
    push Not at hx'
    obtain ⟨i, hi⟩ := hx'
    have hfalse : orFun 2 (unpackBlocks x i) = false := by
      cases hv : orFun 2 (unpackBlocks x i) <;> simp_all
    rw [orFun_apply, decide_eq_false_iff_not] at hfalse
    push Not at hfalse
    have hx0 : x (finProdFinEquiv (i, 0)) = false := by
      have := hfalse 0
      cases hv : unpackBlocks x i 0 <;> simp_all [unpackBlocks_apply]
    have hx1 : x (finProdFinEquiv (i, 1)) = false := by
      have := hfalse 1
      cases hv : unpackBlocks x i 1 <;> simp_all [unpackBlocks_apply]
    let S : Finset (Fin (n * 2)) := {finProdFinEquiv (i, 0), finProdFinEquiv (i, 1)}
    have hS : IsMonotoneCertificate (andOrTwo n) x S := by
      refine ⟨fun p hp ↦ ?_, fun y _ hy ↦ ?_⟩
      · rcases Finset.mem_insert.mp hp with rfl | hp
        · exact hx0
        · rw [Finset.mem_singleton.mp hp]; exact hx1
      · have hy0 : y (finProdFinEquiv (i, 0)) = false := hy _ (Finset.mem_insert_self _ _)
        have hy1 : y (finProdFinEquiv (i, 1)) = false :=
          hy _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        have hor : orFun 2 (unpackBlocks y i) = false := by
          rw [orFun_apply, decide_eq_false_iff_not]
          rintro ⟨j, hj⟩
          fin_cases j
          · exact Bool.false_ne_true (hy0.symm.trans (by simpa [unpackBlocks_apply] using hj))
          · exact Bool.false_ne_true (hy1.symm.trans (by simpa [unpackBlocks_apply] using hj))
        have hand : andOrTwo n y = false := by
          rw [andOrTwo, blockCompose_apply, andFun_apply, decide_eq_false_iff_not]
          intro hall; exact Bool.false_ne_true (hor.symm.trans (hall i))
        rw [hand, hx]
    calc monotoneCertificateAt (andOrTwo n) x ≤ S.card := monotoneCertificateAt_le hS
      _ ≤ 2 := Finset.card_le_two
  · have hS : IsMonotoneCertificate (andOrTwo n) x ∅ := by
      refine ⟨fun _ h ↦ absurd h (Finset.notMem_empty _), fun y hxy _ ↦ ?_⟩
      have hle := hmono hxy; rw [hx] at hle
      cases hv : andOrTwo n y
      · rw [hv] at hle; exact absurd hle (show ¬(true ≤ false) by decide)
      · exact hx.symm
    exact (monotoneCertificateAt_le hS).trans (by simp)

/-! ### Appendix E: Theorem `th: GSS` and Lemma `lem: separation between fmbs and msb` -/

/-- Edges of the complete graph `K_t`, represented as ordered pairs `(u, v)` with `u < v`. -/
abbrev CompleteEdge (t : ℕ) : Type := {p : Fin t × Fin t // p.1 < p.2}

/-- Number of edges `t * (t - 1) / 2` in the complete graph `K_t`. -/
def edgeCount (t : ℕ) : ℕ := Fintype.card (CompleteEdge t)

/-- Canonical bijection between `Fin (edgeCount t)` and edges of `K_t`. -/
noncomputable def edgeEquiv (t : ℕ) : Fin (edgeCount t) ≃ CompleteEdge t :=
  (Fintype.equivFin (CompleteEdge t)).symm

/-- `2 * edgeCount t = t * (t - 1)`. -/
theorem two_mul_edgeCount (t : ℕ) : 2 * edgeCount t = t * (t - 1) := by
  classical
  let ltSet : Finset (Fin t × Fin t) := Finset.univ.filter fun p ↦ p.1 < p.2
  let gtSet : Finset (Fin t × Fin t) := Finset.univ.filter fun p ↦ p.2 < p.1
  let eqSet : Finset (Fin t × Fin t) := Finset.univ.filter fun p ↦ p.1 = p.2
  have hcard_lt : ltSet.card = edgeCount t := by
    dsimp only [edgeCount, ltSet]
    rw [Fintype.card_subtype]
  have hcard_gt : gtSet.card = ltSet.card := by
    refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
    · intro p hp; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
    · intro p₁ _ p₂ _ heq
      exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
    · intro p hp; exact ⟨(p.2, p.1),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, rfl⟩
  have hcard_eq : eqSet.card = t := by
    have hbij : eqSet.card = (Finset.univ : Finset (Fin t)).card := by
      refine Finset.card_bij (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
      · intro p₁ h₁ p₂ h₂ heq
        have hp1 := (Finset.mem_filter.mp h₁).2
        have hp2 := (Finset.mem_filter.mp h₂).2
        exact Prod.ext heq (hp1.symm.trans (heq.trans hp2))
      · intro v _; exact ⟨(v, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  have hd1 : Disjoint ltSet gtSet := by
    rw [Finset.disjoint_left]; intro p h1 h2
    exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hd2 : Disjoint (ltSet ∪ gtSet) eqSet := by
    rw [Finset.disjoint_left]; intro p h1 h2
    have heq := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h1 with hlt | hgt
    · exact (ne_of_lt (Finset.mem_filter.mp hlt).2) heq
    · exact (ne_of_gt (Finset.mem_filter.mp hgt).2) heq
  have hunion : ltSet ∪ gtSet ∪ eqSet = Finset.univ := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
      ltSet, gtSet, eqSet]
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
  have htot : ltSet.card + gtSet.card + eqSet.card = t * t := by
    rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2, hunion,
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  rw [hcard_gt, hcard_lt, hcard_eq] at htot
  cases t with
  | zero => simp at htot; omega
  | succ t' =>
    have hmul : (t' + 1) * (t' + 1) = (t' + 1) * t' + (t' + 1) := by ring
    simp only [Nat.add_sub_cancel]
    omega

/-- The star of vertex `v` in `K_t`: all edges incident to `v`. -/
noncomputable def starBlock (t : ℕ) (v : Fin t) : Block (edgeCount t) :=
  Finset.univ.filter fun e ↦ (edgeEquiv t e).1.1 = v ∨ (edgeEquiv t e).1.2 = v

/-- The inner GSS graph-star function on `K_t`: evaluates to `true` iff the input support is
exactly the star of some vertex `v : Fin t`. -/
noncomputable def starExact (t : ℕ) : BooleanFunction (edgeCount t) :=
  fun x ↦ decide (∃ v : Fin t, suppCoords x = starBlock t v)

/-- The composed Gilmer–Saks–Srinivasan function `OR_N ∘ starExact_t` on `N * N` variables
(`N = t(t-1)/2`), achieving `fbs = Ω(bs^{3/2})` and `fmbs = Ω(mbs^{3/2})`. -/
noncomputable def gssFun (t : ℕ) : BooleanFunction (edgeCount t * edgeCount t) :=
  blockCompose (orFun (edgeCount t)) (starExact t)

/-- Existence of the unique edge joining two distinct vertices `u ≠ v` in `K_t`. -/
private theorem exists_edge_between {t : ℕ} {u v : Fin t} (huv : u ≠ v) :
    ∃ e : Fin (edgeCount t),
      ∀ w : Fin t, e ∈ starBlock t w ↔ w = u ∨ w = v := by
  rcases lt_or_gt_of_ne huv with hlt | hgt
  · refine ⟨(edgeEquiv t).symm ⟨(u, v), hlt⟩, fun w ↦ ?_⟩
    simp only [starBlock, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
    exact ⟨fun h ↦ h.imp Eq.symm Eq.symm, fun h ↦ h.imp Eq.symm Eq.symm⟩
  · refine ⟨(edgeEquiv t).symm ⟨(v, u), hgt⟩, fun w ↦ ?_⟩
    simp only [starBlock, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
    exact ⟨fun h ↦ (h.imp Eq.symm Eq.symm).symm, fun h ↦ (h.symm).imp Eq.symm Eq.symm⟩

/-- `starExact t (0^N) = false` for `2 ≤ t`. -/
theorem starExact_false {t : ℕ} (ht : 2 ≤ t) : starExact t (fun _ ↦ false) = false := by
  rw [starExact, decide_eq_false_iff_not]
  rintro ⟨v, hv⟩
  have hex_w : ∃ w : Fin t, w ≠ v := by
    by_cases hv0 : v = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, fun h ↦ by
        have := congrArg Fin.val (h.trans hv0); norm_num at this⟩
    · exact ⟨⟨0, by omega⟩, Ne.symm hv0⟩
  obtain ⟨w, hw⟩ := hex_w
  obtain ⟨e, he⟩ := exists_edge_between hw
  have he_in : e ∈ starBlock t v := (he v).mpr (Or.inr rfl)
  rw [← hv, mem_suppCoords] at he_in
  exact Bool.false_ne_true he_in

/-- Fractional block sensitivity lower bound for `starExact t` at `0^N`:
`t / 2 ≤ fbs(starExact t, 0)` for `3 ≤ t`. -/
theorem half_le_fbsAt_starExact_false {t : ℕ} (ht : 3 ≤ t) :
    (t : ℝ) / 2 ≤ fractionalBlockSensitivityAt (starExact t) (fun _ ↦ false) := by
  classical
  have hinj : Function.Injective (starBlock t) := by
    intro u v heq
    by_contra huv
    have hex_w : ∃ w : Fin t, w ≠ u ∧ w ≠ v := by
      have hcard : ({u, v} : Finset (Fin t)).card < (Finset.univ : Finset (Fin t)).card := by
        rw [Finset.card_univ, Fintype.card_fin]
        exact lt_of_le_of_lt Finset.card_le_two (by omega)
      obtain ⟨w, -, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
      exact ⟨w, fun h ↦ hw (by simp [h]), fun h ↦ hw (by simp [h])⟩
    obtain ⟨w, hwu, hwv⟩ := hex_w
    obtain ⟨e, he⟩ := exists_edge_between hwu
    have heu : e ∈ starBlock t u := (he u).mpr (Or.inr rfl)
    rw [heq] at heu
    rcases (he v).mp heu with h1 | h2
    · exact hwv h1.symm
    · exact huv h2.symm
  let b : Block (edgeCount t) → ℝ := fun B ↦ if ∃ v : Fin t, B = starBlock t v then 1 / 2 else 0
  have hb : IsFractionalBlockWeight (starExact t) (fun _ ↦ false) b := by
    refine isFractionalBlockWeight_of_coord_le
      (fun B ↦ by dsimp [b]; split_ifs <;> norm_num)
      (fun B hB ↦ ?_) (fun e ↦ ?_)
    · dsimp [b]; split_ifs with hex
      · exfalso; apply hB
        obtain ⟨v, rfl⟩ := hex
        rw [isSensitiveBlock_iff, starExact_false (by omega)]
        have hsupp : suppCoords (flipBlock (starBlock t v) (fun _ ↦ false)) = starBlock t v := by
          ext e; rw [mem_suppCoords]
          by_cases he : e ∈ starBlock t v
          · simp [he]
          · simp [he]
        have ht_val : starExact t (flipBlock (starBlock t v) (fun _ ↦ false)) = true := by
          rw [starExact, decide_eq_true_eq]; exact ⟨v, hsupp⟩
        rw [ht_val]; decide
      · rfl
    · set u := (edgeEquiv t e).1.1
      set v := (edgeEquiv t e).1.2
      have huv : u ≠ v := ne_of_lt (edgeEquiv t e).2
      have hsub : Finset.univ.filter (fun B : Block (edgeCount t) ↦ e ∈ B ∧ b B ≠ 0) ⊆
          {starBlock t u, starBlock t v} := by
        intro B hB
        obtain ⟨heB, hbnz⟩ := (Finset.mem_filter.mp hB).2
        have hex : ∃ w : Fin t, B = starBlock t w := by
          by_contra hno; apply hbnz; simp [b, hno]
        obtain ⟨w, rfl⟩ := hex
        rcases (Finset.mem_filter.mp heB).2 with h1 | h2
        · exact Finset.mem_insert.mpr (Or.inl (by rw [← h1]))
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (by rw [← h2])))
      have hsub0 : Finset.univ.filter (fun B : Block (edgeCount t) ↦ e ∈ B ∧ b B ≠ 0) ⊆
          Finset.univ.filter (fun B : Block (edgeCount t) ↦ e ∈ B) := fun B hB ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hB).2.1⟩
      calc ∑ B ∈ Finset.univ.filter (fun B : Block (edgeCount t) ↦ e ∈ B), b B
          = ∑ B ∈ Finset.univ.filter (fun B : Block (edgeCount t) ↦ e ∈ B ∧ b B ≠ 0), b B := by
            rw [← Finset.sum_subset hsub0]
            intro B hB hnot
            by_contra hnz
            exact hnot (Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, (Finset.mem_filter.mp hB).2, hnz⟩)
        _ ≤ ∑ B ∈ ({starBlock t u, starBlock t v} : Finset _), b B :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun B _ _ ↦ by
              dsimp [b]; split_ifs <;> norm_num
        _ = b (starBlock t u) + b (starBlock t v) := by
            rw [Finset.sum_insert (by simp [hinj.ne huv]), Finset.sum_singleton]
        _ = 1 := by
            have hu : ∃ w, starBlock t u = starBlock t w := ⟨u, rfl⟩
            have hv : ∃ w, starBlock t v = starBlock t w := ⟨v, rfl⟩
            simp only [b, hu, hv, ↓reduceIte]; norm_num
  have hsum : ∑ B : Block (edgeCount t), b B = (t : ℝ) / 2 := by
    let emb : Fin t ↪ Block (edgeCount t) := ⟨starBlock t, hinj⟩
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
    · rw [Finset.sum_map]
      have hconst : ∀ v : Fin t, b (emb v) = (1 / 2 : ℝ) := fun v ↦ by
        have hv : ∃ w, emb v = starBlock t w := ⟨v, rfl⟩
        simp only [b, hv, ↓reduceIte]
      rw [Finset.sum_congr rfl fun v _ ↦ hconst v, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring
    · intro B _ hBnot
      dsimp [b]; split_ifs with hex
      · exfalso; obtain ⟨v, rfl⟩ := hex
        exact hBnot (Finset.mem_map.mpr ⟨v, Finset.mem_univ _, rfl⟩)
      · rfl
  rw [← hsum]
  exact sum_le_fractionalBlockSensitivityAt hb

/-- `0`-block sensitivity of `starExact t` is at most `3` (four-star pigeonhole argument). -/
theorem blockSensitivityAt_starExact_le_three_of_false {t : ℕ} {x : BitString (edgeCount t)}
    (hx : starExact t x = false) : blockSensitivityAt (starExact t) x ≤ 3 := by
  classical
  have hne : (sensitiveFamilies (starExact t) x).Nonempty :=
    ⟨∅, mem_sensitiveFamilies.mpr ⟨fun _ h ↦ absurd h (Finset.notMem_empty _), by simp⟩⟩
  obtain ⟨F, hFmem, hFcard⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  rw [blockSensitivityAt_eq_sup, hFcard]
  have hF := mem_sensitiveFamilies.mp hFmem
  by_contra hgt
  have h4 : 4 ≤ F.card := by omega
  have hsymm : ∀ B : Block (edgeCount t),
      suppCoords (flipBlock B x) = symmDiff (suppCoords x) B := fun B ↦ by
    ext e
    simp only [mem_suppCoords, Finset.mem_symmDiff]
    by_cases he : e ∈ B
    · rw [flipBlock_apply_of_mem he]
      cases x e <;> simp [he]
    · rw [flipBlock_apply_of_notMem he]
      cases x e <;> simp [he]
  have hv_ex : ∀ B ∈ F, ∃ v : Fin t, suppCoords (flipBlock B x) = starBlock t v := by
    intro B hB
    have hs := hF.1 B hB
    rw [isSensitiveBlock_iff, hx] at hs
    have ht_val : starExact t (flipBlock B x) = true := by
      cases hv : starExact t (flipBlock B x) <;> simp_all
    rwa [starExact, decide_eq_true_eq] at ht_val
  have hB_eq : ∀ B (hB : B ∈ F), B = symmDiff (suppCoords x) (starBlock t (hv_ex B hB).choose) := by
    intro B hB
    have h2 : symmDiff (suppCoords x) B = starBlock t (hv_ex B hB).choose :=
      (hsymm B).symm.trans (hv_ex B hB).choose_spec
    rw [← h2, symmDiff_symmDiff_cancel_left]
  -- Pick 4 distinct blocks in `F`.
  let eF : Fin F.card ≃ F := F.equivFin.symm
  let B₀ := (eF ⟨0, by omega⟩).1
  let B₁ := (eF ⟨1, by omega⟩).1
  let B₂ := (eF ⟨2, by omega⟩).1
  let B₃ := (eF ⟨3, by omega⟩).1
  have hmem0 : B₀ ∈ F := (eF ⟨0, by omega⟩).2
  have hmem1 : B₁ ∈ F := (eF ⟨1, by omega⟩).2
  have hmem2 : B₂ ∈ F := (eF ⟨2, by omega⟩).2
  have hmem3 : B₃ ∈ F := (eF ⟨3, by omega⟩).2
  have hne_idx : ∀ a b : Fin F.card, a ≠ b → (eF a).1 ≠ (eF b).1 := fun a b hab heq ↦
    hab (eF.injective (Subtype.ext heq))
  set v₀ := (hv_ex B₀ hmem0).choose
  set v₁ := (hv_ex B₁ hmem1).choose
  set v₂ := (hv_ex B₂ hmem2).choose
  set v₃ := (hv_ex B₃ hmem3).choose
  have hv_ne : ∀ (a b : Fin F.card) (ha : (eF a).1 ∈ F) (hb : (eF b).1 ∈ F),
      a ≠ b → (hv_ex _ ha).choose ≠ (hv_ex _ hb).choose := fun a b ha hb hab hv_eq ↦ by
    apply hne_idx a b hab
    rw [hB_eq _ ha, hB_eq _ hb, hv_eq]
  have hv01 : v₀ ≠ v₁ :=
    hv_ne ⟨0, by omega⟩ ⟨1, by omega⟩ hmem0 hmem1 (Fin.ne_of_val_ne (by simp))
  have hv02 : v₀ ≠ v₂ :=
    hv_ne ⟨0, by omega⟩ ⟨2, by omega⟩ hmem0 hmem2 (Fin.ne_of_val_ne (by simp))
  have hv03 : v₀ ≠ v₃ :=
    hv_ne ⟨0, by omega⟩ ⟨3, by omega⟩ hmem0 hmem3 (Fin.ne_of_val_ne (by simp))
  have hv12 : v₁ ≠ v₂ :=
    hv_ne ⟨1, by omega⟩ ⟨2, by omega⟩ hmem1 hmem2 (Fin.ne_of_val_ne (by simp))
  have hv13 : v₁ ≠ v₃ :=
    hv_ne ⟨1, by omega⟩ ⟨3, by omega⟩ hmem1 hmem3 (Fin.ne_of_val_ne (by simp))
  obtain ⟨e, he⟩ := exists_edge_between hv01
  have he0 : e ∈ starBlock t v₀ := (he v₀).mpr (Or.inl rfl)
  have he1 : e ∈ starBlock t v₁ := (he v₁).mpr (Or.inr rfl)
  have he2 : e ∉ starBlock t v₂ := fun h ↦ (he v₂).mp h |>.elim hv02.symm hv12.symm
  have he3 : e ∉ starBlock t v₃ := fun h ↦ (he v₃).mp h |>.elim hv03.symm hv13.symm
  by_cases hx_e : e ∈ suppCoords x
  · have h2 : e ∈ B₂ := by
      rw [hB_eq B₂ hmem2, Finset.mem_symmDiff]; exact Or.inl ⟨hx_e, he2⟩
    have h3 : e ∈ B₃ := by
      rw [hB_eq B₃ hmem3, Finset.mem_symmDiff]; exact Or.inl ⟨hx_e, he3⟩
    exact Finset.disjoint_left.mp
      (hF.2 hmem2 hmem3 (hne_idx ⟨2, by omega⟩ ⟨3, by omega⟩ (Fin.ne_of_val_ne (by simp)))) h2 h3
  · have h0 : e ∈ B₀ := by
      rw [hB_eq B₀ hmem0, Finset.mem_symmDiff]; exact Or.inr ⟨he0, hx_e⟩
    have h1 : e ∈ B₁ := by
      rw [hB_eq B₁ hmem1, Finset.mem_symmDiff]; exact Or.inr ⟨he1, hx_e⟩
    exact Finset.disjoint_left.mp
      (hF.2 hmem0 hmem1 (hne_idx ⟨0, by omega⟩ ⟨1, by omega⟩ (Fin.ne_of_val_ne (by simp)))) h0 h1

/-- Upper bound `bs(gssFun t) ≤ 3 * edgeCount t`. -/
theorem blockSensitivity_gssFun_le (t : ℕ) :
    blockSensitivity (gssFun t) ≤ 3 * edgeCount t := by
  classical
  set N := edgeCount t
  refine Finset.sup_le fun x _ ↦ ?_
  by_cases hN0 : N = 0
  · have hle : blockSensitivityAt (gssFun t) x ≤ N * N := by
      have h1 := blockSensitivityAt_le_fractionalBlockSensitivityAt (gssFun t) x
      have h2 := (fractionalBlockSensitivityAt_le_fractionalBlockSensitivity (gssFun t) x).trans
        (fractionalBlockSensitivity_le_card (gssFun t))
      exact_mod_cast h1.trans h2
    have h0 : N * N = 0 := by simp [hN0]
    omega
  have hN_pos : 0 < N := Nat.pos_of_ne_zero hN0
  have hne : (sensitiveFamilies (gssFun t) x).Nonempty :=
    ⟨∅, mem_sensitiveFamilies.mpr ⟨fun _ h ↦ absurd h (Finset.notMem_empty _), by simp⟩⟩
  obtain ⟨F, hFmem, hFcard⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  rw [blockSensitivityAt_eq_sup, hFcard]
  have hF := mem_sensitiveFamilies.mp hFmem
  cases hx : gssFun t x
  · -- `gssFun t x = false`: every inner block has `starExact t (unpackBlocks x i) = false`.
    have hinner : ∀ i : Fin N, starExact t (unpackBlocks x i) = false := by
      rw [gssFun, blockCompose_apply, orFun_apply, decide_eq_false_iff_not] at hx
      push Not at hx
      intro i
      cases hv : starExact t (unpackBlocks x i) <;> simp_all
    have hpick : ∀ W ∈ F, ∃ i : Fin N,
        IsSensitiveBlock (starExact t) (unpackBlocks x i) (blockSlice W i) := by
      intro W hW
      have hs := hF.1 W hW
      rw [isSensitiveBlock_iff, hx, gssFun, blockCompose_apply, orFun_apply] at hs
      have htrue : decide (∃ i : Fin N,
          starExact t (unpackBlocks (flipBlock W x) i) = true) = true := by
        cases hv : decide (∃ i : Fin N,
          starExact t (unpackBlocks (flipBlock W x) i) = true) <;> simp_all
      obtain ⟨i, hi⟩ := decide_eq_true_eq.mp htrue
      refine ⟨i, ?_⟩
      rw [isSensitiveBlock_iff, ← unpackBlocks_flipBlock, hi, hinner i]; decide
    let pick (W : Block (N * N)) : Fin N :=
      if hW : W ∈ F then (hpick W hW).choose else ⟨0, hN_pos⟩
    have hfiber : ∀ i : Fin N, (F.filter fun W ↦ pick W = i).card ≤ 3 := by
      intro i
      let Fi := F.filter fun W ↦ pick W = i
      have hinj : Set.InjOn (fun W ↦ blockSlice W i) (Fi : Set (Block (N * N))) := by
        intro W₁ hW₁ W₂ hW₂ heq
        by_contra hneW
        have hW₁F : W₁ ∈ F := (Finset.mem_filter.mp hW₁).1
        have hpick1 : pick W₁ = i := (Finset.mem_filter.mp hW₁).2
        have hspec1 := (hpick W₁ hW₁F).choose_spec
        simp only [pick, hW₁F, ↓reduceDIte] at hpick1
        rw [hpick1] at hspec1
        obtain ⟨j, hj⟩ := hspec1.nonempty
        have hj1 : finProdFinEquiv (i, j) ∈ W₁ := mem_blockSlice.mp hj
        dsimp only at heq
        have hj2 : finProdFinEquiv (i, j) ∈ W₂ := mem_blockSlice.mp (heq ▸ hj)
        exact Finset.disjoint_left.mp
          (hF.2 hW₁F (Finset.mem_filter.mp hW₂).1 hneW) hj1 hj2
      have hfam_i : IsSensitiveFamily (starExact t) (unpackBlocks x i)
          (Fi.image fun W ↦ blockSlice W i) := by
        refine ⟨fun B hB ↦ ?_, fun B₁ hB₁ B₂ hB₂ hneB ↦ ?_⟩
        · obtain ⟨W, hW, rfl⟩ := Finset.mem_image.mp hB
          have hWF := (Finset.mem_filter.mp hW).1
          have hp := (Finset.mem_filter.mp hW).2
          have hspec := (hpick W hWF).choose_spec
          simp only [pick, hWF, ↓reduceDIte] at hp
          rwa [hp] at hspec
        · obtain ⟨W₁, hW₁, rfl⟩ := Finset.mem_image.mp hB₁
          obtain ⟨W₂, hW₂, rfl⟩ := Finset.mem_image.mp hB₂
          have hneW : W₁ ≠ W₂ := fun heq ↦ hneB (congrArg (fun W ↦ blockSlice W i) heq)
          change Disjoint (blockSlice W₁ i) (blockSlice W₂ i)
          rw [Finset.disjoint_left]
          intro j hj1 hj2
          exact Finset.disjoint_left.mp
            (hF.2 (Finset.mem_filter.mp hW₁).1 (Finset.mem_filter.mp hW₂).1 hneW)
            (mem_blockSlice.mp hj1) (mem_blockSlice.mp hj2)
      calc Fi.card = (Fi.image fun W ↦ blockSlice W i).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ blockSensitivityAt (starExact t) (unpackBlocks x i) :=
            card_le_blockSensitivityAt hfam_i
        _ ≤ 3 := blockSensitivityAt_starExact_le_three_of_false (hinner i)
    calc F.card = ∑ i : Fin N, (F.filter fun W ↦ pick W = i).card :=
          (Finset.card_eq_sum_card_fiberwise (f := pick) (fun _ _ ↦ Finset.mem_univ _))
      _ ≤ ∑ _i : Fin N, 3 := Finset.sum_le_sum fun i _ ↦ hfiber i
      _ = 3 * N := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
          mul_comm]
  · -- `gssFun t x = true`: pick `i₀` with `starExact t (unpackBlocks x i₀) = true`.
    have hx' := hx
    rw [gssFun, blockCompose_apply, orFun_apply, decide_eq_true_eq] at hx'
    obtain ⟨i₀, hi₀⟩ := hx'
    have hslice_sens : ∀ W ∈ F,
        IsSensitiveBlock (starExact t) (unpackBlocks x i₀) (blockSlice W i₀) := by
      intro W hW
      have hs := hF.1 W hW
      rw [isSensitiveBlock_iff, hx, gssFun, blockCompose_apply, orFun_apply] at hs
      have hfalse_W : decide (∃ i : Fin N,
          starExact t (unpackBlocks (flipBlock W x) i) = true) = false := by
        cases hv : decide (∃ i : Fin N,
          starExact t (unpackBlocks (flipBlock W x) i) = true) <;> simp_all
      rw [decide_eq_false_iff_not] at hfalse_W
      push Not at hfalse_W
      rw [isSensitiveBlock_iff, ← unpackBlocks_flipBlock, hi₀]
      exact hfalse_W i₀
    have hinj : Set.InjOn (fun W ↦ blockSlice W i₀) (F : Set (Block (N * N))) := by
      intro W₁ hW₁ W₂ hW₂ heq
      by_contra hneW
      obtain ⟨j, hj⟩ := (hslice_sens W₁ hW₁).nonempty
      dsimp only at heq
      exact Finset.disjoint_left.mp (hF.2 hW₁ hW₂ hneW)
        (mem_blockSlice.mp hj) (mem_blockSlice.mp (heq ▸ hj))
    have hfam : IsSensitiveFamily (starExact t) (unpackBlocks x i₀)
        (F.image fun W ↦ blockSlice W i₀) := by
      refine ⟨fun B hB ↦ ?_, fun B₁ hB₁ B₂ hB₂ hneB ↦ ?_⟩
      · obtain ⟨W, hW, rfl⟩ := Finset.mem_image.mp hB; exact hslice_sens W hW
      · obtain ⟨W₁, hW₁, rfl⟩ := Finset.mem_image.mp hB₁
        obtain ⟨W₂, hW₂, rfl⟩ := Finset.mem_image.mp hB₂
        have hneW : W₁ ≠ W₂ := fun heq ↦ hneB (congrArg (fun W ↦ blockSlice W i₀) heq)
        change Disjoint (blockSlice W₁ i₀) (blockSlice W₂ i₀)
        rw [Finset.disjoint_left]; intro j hj1 hj2
        exact Finset.disjoint_left.mp (hF.2 hW₁ hW₂ hneW)
          (mem_blockSlice.mp hj1) (mem_blockSlice.mp hj2)
    have hle_N : blockSensitivityAt (starExact t) (unpackBlocks x i₀) ≤ N := by
      have h1 :=
        blockSensitivityAt_le_fractionalBlockSensitivityAt (starExact t) (unpackBlocks x i₀)
      have h2 := (fractionalBlockSensitivityAt_le_fractionalBlockSensitivity
        (starExact t) (unpackBlocks x i₀)).trans (fractionalBlockSensitivity_le_card (starExact t))
      exact_mod_cast h1.trans h2
    calc F.card = (F.image fun W ↦ blockSlice W i₀).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ blockSensitivityAt (starExact t) (unpackBlocks x i₀) := card_le_blockSensitivityAt hfam
      _ ≤ N := hle_N
      _ ≤ 3 * N := by omega

/-- Lower bound `edgeCount t ≤ mbs(gssFun t)` for `2 ≤ t`. -/
theorem edgeCount_le_mbs_gssFun {t : ℕ} (ht : 2 ≤ t) :
    edgeCount t ≤ monotoneBlockSensitivity (gssFun t) := by
  classical
  set N := edgeCount t
  have h0_star : starExact t (fun _ ↦ false) = false := starExact_false ht
  have h0_gss : gssFun t (fun _ ↦ false) = false := by
    rw [gssFun, blockCompose_apply, orFun_apply, decide_eq_false_iff_not]
    rintro ⟨i, hi⟩
    have hunp : unpackBlocks (fun _ : Fin (N * N) ↦ false) i = fun _ ↦ false :=
      funext fun j ↦ unpackBlocks_apply _ _ _
    rw [hunp, h0_star] at hi
    exact Bool.false_ne_true hi
  let v0 : Fin t := ⟨0, by omega⟩
  let mkB (i : Fin N) : Block (N * N) :=
    (starBlock t v0).map ⟨fun j ↦ finProdFinEquiv (i, j),
      fun _ _ h ↦ (Prod.ext_iff.mp (finProdFinEquiv.injective h)).2⟩
  have hstar_ne : (starBlock t v0).Nonempty := by
    obtain ⟨e, he⟩ := exists_edge_between (u := v0) (v := ⟨1, by omega⟩) (by
      intro h; have := congrArg Fin.val h; norm_num at this)
    exact ⟨e, (he v0).mpr (Or.inl rfl)⟩
  have hmkB_inj : Function.Injective mkB := by
    intro i₁ i₂ heq
    obtain ⟨j, hj⟩ := hstar_ne
    have hmem : finProdFinEquiv (i₁, j) ∈ mkB i₂ := by
      rw [← heq]; exact Finset.mem_map.mpr ⟨j, hj, rfl⟩
    obtain ⟨j', -, hprod⟩ := Finset.mem_map.mp hmem
    exact (Prod.ext_iff.mp (finProdFinEquiv.injective hprod)).1.symm
  have hfam : IsMonotoneSensitiveFamily (gssFun t) (fun _ ↦ false) (Finset.univ.image mkB) := by
    refine ⟨fun W hW ↦ ?_, fun A hA B hB hne ↦ ?_⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hW
      refine ⟨fun _ _ ↦ rfl, ?_⟩
      rw [isSensitiveBlock_iff, h0_gss, gssFun, blockCompose_apply, orFun_apply]
      have hex : ∃ i' : Fin N,
          starExact t (unpackBlocks (flipBlock (mkB i) (fun _ ↦ false)) i') = true := by
        refine ⟨i, ?_⟩
        rw [unpackBlocks_flipBlock, starExact, decide_eq_true_eq]
        refine ⟨v0, ?_⟩
        have hsl : blockSlice (mkB i) i = starBlock t v0 := by
          ext j
          rw [mem_blockSlice]
          simp only [mkB, Finset.mem_map]
          constructor
          · rintro ⟨a, ha, heq⟩
            have hja : a = j := (Prod.ext_iff.mp (finProdFinEquiv.injective heq)).2
            exact hja ▸ ha
          · intro hj; exact ⟨j, hj, rfl⟩
        rw [hsl]
        ext e; rw [mem_suppCoords]
        have hunp : unpackBlocks (fun _ : Fin (N * N) ↦ false) i = fun _ ↦ false :=
          funext fun j ↦ unpackBlocks_apply _ _ _
        rw [hunp]
        by_cases he : e ∈ starBlock t v0
        · simp [he]
        · simp [he]
      rw [decide_eq_true_eq.mpr hex]; decide
    · obtain ⟨i₁, -, rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨i₂, -, rfl⟩ := Finset.mem_image.mp hB
      have hi : i₁ ≠ i₂ := fun h ↦ hne (congrArg mkB h)
      change Disjoint (mkB i₁) (mkB i₂)
      rw [Finset.disjoint_left]; intro p hp1 hp2
      obtain ⟨j₁, -, rfl⟩ := Finset.mem_map.mp hp1
      obtain ⟨j₂, -, heq⟩ := Finset.mem_map.mp hp2
      exact hi ((Prod.ext_iff.mp (finProdFinEquiv.injective heq)).1).symm
  calc N = (Finset.univ.image mkB).card := by
        rw [Finset.card_image_of_injective _ hmkB_inj, Finset.card_univ, Fintype.card_fin]
    _ ≤ monotoneBlockSensitivityAt (gssFun t) (fun _ ↦ false) :=
        card_le_monotoneBlockSensitivityAt hfam
    _ ≤ monotoneBlockSensitivity (gssFun t) :=
        monotoneBlockSensitivityAt_le_monotoneBlockSensitivity _ _

/-- Lower bound `(edgeCount t : ℝ) * (t : ℝ) / 2 ≤ fmbs(gssFun t)` for `3 ≤ t`. -/
theorem edgeCount_mul_half_le_fmbs_gssFun {t : ℕ} (ht : 3 ≤ t) :
    (edgeCount t : ℝ) * ((t : ℝ) / 2) ≤ fractionalMonotoneBlockSensitivity (gssFun t) := by
  set N := edgeCount t
  have hor0 : (N : ℝ) ≤ fractionalMonotoneBlockSensitivityFor (orFun N) false := by
    have hor_false : orFun N (fun _ ↦ false) = false := by
      rw [orFun_apply, decide_eq_false_iff_not]; simp
    have hms0 : N ≤ monotoneSensitivityAt (orFun N) (fun _ ↦ false) := by
      have hsens : ∀ i ∈ (Finset.univ : Finset (Fin N)),
          IsMonotoneSensitiveCoord (orFun N) (fun _ ↦ false) i := fun i _ ↦ by
        refine ⟨rfl, ?_⟩
        rw [isSensitiveCoord_iff, Bool.not_false, hor_false, orFun_apply]
        have hex : ∃ j : Fin N, Function.update (fun _ : Fin N ↦ false) i true j = true :=
          ⟨i, by simp⟩
        rw [decide_eq_true_eq.mpr hex]; decide
      simpa using card_le_monotoneSensitivityAt hsens
    calc (N : ℝ) ≤ (monotoneSensitivityAt (orFun N) (fun _ ↦ false) : ℝ) := by exact_mod_cast hms0
      _ ≤ (monotoneBlockSensitivityAt (orFun N) (fun _ ↦ false) : ℝ) := by
          exact_mod_cast monotoneSensitivityAt_le_monotoneBlockSensitivityAt _ _
      _ ≤ fractionalMonotoneBlockSensitivityAt (orFun N) (fun _ ↦ false) :=
          monotoneBlockSensitivityAt_le_fractionalMonotoneBlockSensitivityAt _ _
      _ ≤ fractionalMonotoneBlockSensitivityFor (orFun N) false :=
          fractionalMonotoneBlockSensitivityAt_le_fractionalMonotoneBlockSensitivityFor hor_false
  have hstar0 : (t : ℝ) / 2 ≤ fractionalMonotoneBlockSensitivityFor (starExact t) false := by
    calc (t : ℝ) / 2 ≤ fractionalBlockSensitivityAt (starExact t) (fun _ ↦ false) :=
          half_le_fbsAt_starExact_false ht
      _ = fractionalMonotoneBlockSensitivityAt (starExact t) (fun _ ↦ false) :=
          (fractionalMonotoneBlockSensitivityAt_false (starExact t)).symm
      _ ≤ fractionalMonotoneBlockSensitivityFor (starExact t) false :=
          fractionalMonotoneBlockSensitivityAt_le_fractionalMonotoneBlockSensitivityFor
            (starExact_false (by omega))
  calc (N : ℝ) * ((t : ℝ) / 2)
      ≤ fractionalMonotoneBlockSensitivityFor (orFun N) false *
          fractionalMonotoneBlockSensitivityFor (starExact t) false :=
        mul_le_mul hor0 hstar0 (by positivity) (fractionalMonotoneBlockSensitivityFor_nonneg _ _)
    _ ≤ fractionalMonotoneBlockSensitivityFor (gssFun t) false :=
        fractionalMonotoneBlockSensitivityFor_false_blockCompose_ge (orFun N) (starExact t)
    _ ≤ fractionalMonotoneBlockSensitivity (gssFun t) :=
        fractionalMonotoneBlockSensitivityFor_le_fractionalMonotoneBlockSensitivity _ _

/-- **Theorem `th: GSS`** (`arXiv:2406.07859`, Appendix E, L1688):
for every `t ≥ 3`, `gssFun t` satisfies `(1 / 8) · bs(gssFun t)^{3/2} ≤ fbs(gssFun t)` with
`bs(gssFun t) ≥ t(t-1)/2` unbounded as `t → ∞`. -/
theorem gss_fbs_bs_separation {t : ℕ} (ht : 3 ≤ t) :
    edgeCount t ≤ blockSensitivity (gssFun t) ∧
    (1 / 8 : ℝ) * (blockSensitivity (gssFun t) : ℝ) ^ ((3 : ℝ) / 2) ≤
      fractionalBlockSensitivity (gssFun t) := by
  have hlb_bs : edgeCount t ≤ blockSensitivity (gssFun t) :=
    (edgeCount_le_mbs_gssFun (by omega)).trans (monotoneBlockSensitivity_le_blockSensitivity _)
  refine ⟨hlb_bs, ?_⟩
  have hfmbs := (edgeCount_mul_half_le_fmbs_gssFun ht).trans
    (fractionalMonotoneBlockSensitivity_le_fractionalBlockSensitivity (gssFun t))
  have hbs := blockSensitivity_gssFun_le t
  have h2N : 2 * edgeCount t = t * (t - 1) := two_mul_edgeCount t
  have h2N_le_tsq : 2 * edgeCount t ≤ t ^ 2 := by
    rw [h2N, sq]; exact Nat.mul_le_mul_left t (Nat.sub_le t 1)
  have hsq : ((blockSensitivity (gssFun t) : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 ≤
      (8 * fractionalBlockSensitivity (gssFun t)) ^ 2 := by
    have hpow3 : ((blockSensitivity (gssFun t) : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 =
        (blockSensitivity (gssFun t) : ℝ) ^ 3 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg _)]
      norm_num
    rw [hpow3]
    have hN_nn : (0 : ℝ) ≤ (edgeCount t : ℝ) := Nat.cast_nonneg _
    have h1 : (blockSensitivity (gssFun t) : ℝ) ^ 3 ≤ 27 * (edgeCount t : ℝ) ^ 3 := by
      have hcast : (blockSensitivity (gssFun t) : ℝ) ≤ 3 * (edgeCount t : ℝ) := by
        exact_mod_cast hbs
      calc (blockSensitivity (gssFun t) : ℝ) ^ 3
          ≤ (3 * (edgeCount t : ℝ)) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hcast 3
        _ = 27 * (edgeCount t : ℝ) ^ 3 := by ring
    have h2 : (2 : ℝ) * (edgeCount t : ℝ) ≤ (t : ℝ) ^ 2 := by exact_mod_cast h2N_le_tsq
    have h3 : (edgeCount t : ℝ) ^ 3 / 2 ≤ ((edgeCount t : ℝ) * ((t : ℝ) / 2)) ^ 2 := by
      have hNsq_nn : 0 ≤ (edgeCount t : ℝ) ^ 2 := sq_nonneg _
      nlinarith
    have h4 : ((edgeCount t : ℝ) * ((t : ℝ) / 2)) ^ 2 ≤
        (fractionalBlockSensitivity (gssFun t)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hfmbs 2
    nlinarith [pow_nonneg hN_nn 3]
  have hle : (blockSensitivity (gssFun t) : ℝ) ^ ((3 : ℝ) / 2) ≤
      8 * fractionalBlockSensitivity (gssFun t) := by
    have h_abs := sq_le_sq.mp hsq
    rw [abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
      abs_of_nonneg (mul_nonneg (by norm_num) (fractionalBlockSensitivity_nonneg _))] at h_abs
    exact h_abs
  linarith

/-- **Lemma `lem: separation between fmbs and msb`** (`arXiv:2406.07859`, Appendix E, L1694):
for every `t ≥ 3`, `gssFun t` satisfies `(1 / 8) · mbs(gssFun t)^{3/2} ≤ fmbs(gssFun t)` with
`mbs(gssFun t) ≥ t(t-1)/2` unbounded as `t → ∞`. -/
theorem gss_fmbs_mbs_separation {t : ℕ} (ht : 3 ≤ t) :
    edgeCount t ≤ monotoneBlockSensitivity (gssFun t) ∧
    (1 / 8 : ℝ) * (monotoneBlockSensitivity (gssFun t) : ℝ) ^ ((3 : ℝ) / 2) ≤
      fractionalMonotoneBlockSensitivity (gssFun t) := by
  refine ⟨edgeCount_le_mbs_gssFun (by omega), ?_⟩
  have hfmbs := edgeCount_mul_half_le_fmbs_gssFun ht
  have hmbs : monotoneBlockSensitivity (gssFun t) ≤ 3 * edgeCount t :=
    (monotoneBlockSensitivity_le_blockSensitivity _).trans (blockSensitivity_gssFun_le t)
  have h2N : 2 * edgeCount t = t * (t - 1) := two_mul_edgeCount t
  have h2N_le_tsq : 2 * edgeCount t ≤ t ^ 2 := by
    rw [h2N, sq]; exact Nat.mul_le_mul_left t (Nat.sub_le t 1)
  have hsq : ((monotoneBlockSensitivity (gssFun t) : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 ≤
      (8 * fractionalMonotoneBlockSensitivity (gssFun t)) ^ 2 := by
    have hpow3 : ((monotoneBlockSensitivity (gssFun t) : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 =
        (monotoneBlockSensitivity (gssFun t) : ℝ) ^ 3 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg _)]
      norm_num
    rw [hpow3]
    have hN_nn : (0 : ℝ) ≤ (edgeCount t : ℝ) := Nat.cast_nonneg _
    have h1 : (monotoneBlockSensitivity (gssFun t) : ℝ) ^ 3 ≤ 27 * (edgeCount t : ℝ) ^ 3 := by
      have hcast : (monotoneBlockSensitivity (gssFun t) : ℝ) ≤ 3 * (edgeCount t : ℝ) := by
        exact_mod_cast hmbs
      calc (monotoneBlockSensitivity (gssFun t) : ℝ) ^ 3
          ≤ (3 * (edgeCount t : ℝ)) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hcast 3
        _ = 27 * (edgeCount t : ℝ) ^ 3 := by ring
    have h2 : (2 : ℝ) * (edgeCount t : ℝ) ≤ (t : ℝ) ^ 2 := by exact_mod_cast h2N_le_tsq
    have h3 : (edgeCount t : ℝ) ^ 3 / 2 ≤ ((edgeCount t : ℝ) * ((t : ℝ) / 2)) ^ 2 := by
      have hNsq_nn : 0 ≤ (edgeCount t : ℝ) ^ 2 := sq_nonneg _
      nlinarith
    have h4 : ((edgeCount t : ℝ) * ((t : ℝ) / 2)) ^ 2 ≤
        (fractionalMonotoneBlockSensitivity (gssFun t)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hfmbs 2
    nlinarith [pow_nonneg hN_nn 3]
  have hle : (monotoneBlockSensitivity (gssFun t) : ℝ) ^ ((3 : ℝ) / 2) ≤
      8 * fractionalMonotoneBlockSensitivity (gssFun t) := by
    have h_abs := sq_le_sq.mp hsq
    rw [abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
      abs_of_nonneg (mul_nonneg (by norm_num) (fractionalMonotoneBlockSensitivity_nonneg _))]
      at h_abs
    exact h_abs
  linarith

/-- Asymptotic form of **Lemma `lem: separation between fmbs and msb`**:
for every bound `M : ℕ`, there exists a Boolean function `f` with `M ≤ mbs(f)` and
`(1 / 8) · mbs(f)^{3/2} ≤ fmbs(f)`. -/
theorem exists_fmbs_ge_const_mul_mbs_rpow_three_halves (M : ℕ) :
    ∃ (n : ℕ) (f : BooleanFunction n),
      M ≤ monotoneBlockSensitivity f ∧
      (1 / 8 : ℝ) * (monotoneBlockSensitivity f : ℝ) ^ ((3 : ℝ) / 2) ≤
        fractionalMonotoneBlockSensitivity f := by
  let t := max 3 (M + 3)
  have h2N := two_mul_edgeCount t
  have hM_le : M ≤ edgeCount t := by
    have ht3 : 3 ≤ t := le_max_left _ _
    have htM : M + 3 ≤ t := le_max_right _ _
    have ht1 : 2 ≤ t - 1 := by omega
    have hprod : 2 * M ≤ t * (t - 1) := by nlinarith
    omega
  obtain ⟨h1, h2⟩ := gss_fmbs_mbs_separation (t := t) (le_max_left _ _)
  exact ⟨_, gssFun t, hM_le.trans h1, h2⟩

/-! ### Joint-Hypothesis Non-Vacuity Witnesses (`lift_intro` and `s(f)-deg`) -/

/-- Certificate complexity is invariant under coordinate reindexing. -/
theorem certificateComplexity_reindexFun {m n : ℕ} (e : Fin m ≃ Fin n) (f : BooleanFunction n) :
    certificateComplexity (reindexFun e f) = certificateComplexity f := by
  classical
  have hle : ∀ {a b : ℕ} (e' : Fin a ≃ Fin b) (g : BooleanFunction b),
      certificateComplexity (reindexFun e' g) ≤ certificateComplexity g := by
    intro a b e' g
    refine Finset.sup_le fun x _ ↦ ?_
    obtain ⟨T, hT, hTcard⟩ := exists_isCertificate_card_eq g (fun i ↦ x (e'.symm i))
    let S := T.map e'.symm.toEmbedding
    have hS : IsCertificate (reindexFun e' g) x S := by
      intro y hy
      rw [reindexFun_apply, reindexFun_apply]
      exact hT (fun i ↦ y (e'.symm i)) fun i hi ↦
        hy (e'.symm i) (Finset.mem_map.mpr ⟨i, hi, rfl⟩)
    calc certificateComplexityAt (reindexFun e' g) x ≤ S.card := certificateComplexityAt_le hS
      _ = T.card := Finset.card_map _
      _ = certificateComplexityAt g (fun i ↦ x (e'.symm i)) := hTcard
      _ ≤ certificateComplexity g := certificateComplexityAt_le_certificateComplexity g _
  refine le_antisymm (hle e f) ?_
  have hinv : reindexFun e.symm (reindexFun e f) = f := by
    funext x; simp [reindexFun_apply]
  simpa [hinv] using hle e.symm (reindexFun e f)

/-- Certificate complexity is submultiplicative under block composition:
`C(f ∘ g) ≤ C(f) · C(g)`. -/
theorem certificateComplexity_blockCompose_le {n m : ℕ} (f : BooleanFunction n)
    (g : BooleanFunction m) :
    certificateComplexity (blockCompose f g) ≤
      certificateComplexity f * certificateComplexity g := by
  classical
  refine Finset.sup_le fun x _ ↦ ?_
  let y : BitString n := fun i ↦ g (unpackBlocks x i)
  obtain ⟨S, hS, hScard⟩ := exists_isCertificate_card_eq f y
  have hinner : ∀ i : Fin n, ∃ T : Finset (Fin m),
      IsCertificate g (unpackBlocks x i) T ∧
      T.card = certificateComplexityAt g (unpackBlocks x i) :=
    fun i ↦ exists_isCertificate_card_eq g (unpackBlocks x i)
  let T (i : Fin n) : Finset (Fin m) := (hinner i).choose
  let C : Finset (Fin (n * m)) := S.biUnion fun i ↦
    (T i).map ⟨fun j ↦ finProdFinEquiv (i, j),
      fun _ _ h ↦ (Prod.ext_iff.mp (finProdFinEquiv.injective h)).2⟩
  have hC : IsCertificate (blockCompose f g) x C := by
    intro z hz
    rw [blockCompose_apply, blockCompose_apply]
    refine hS (fun i ↦ g (unpackBlocks z i)) fun i hi ↦ ?_
    exact (hinner i).choose_spec.1 (unpackBlocks z i) fun j hj ↦ by
      rw [unpackBlocks_apply, unpackBlocks_apply]
      exact hz (finProdFinEquiv (i, j))
        (Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_map.mpr ⟨j, hj, rfl⟩⟩)
  calc certificateComplexityAt (blockCompose f g) x ≤ C.card := certificateComplexityAt_le hC
    _ ≤ ∑ i ∈ S, ((T i).map ⟨fun j ↦ finProdFinEquiv (i, j),
          fun _ _ h ↦ (Prod.ext_iff.mp (finProdFinEquiv.injective h)).2⟩).card :=
        Finset.card_biUnion_le
    _ = ∑ i ∈ S, (T i).card := Finset.sum_congr rfl fun i _ ↦ Finset.card_map _
    _ ≤ ∑ _i ∈ S, certificateComplexity g := Finset.sum_le_sum fun i _ ↦ by
        rw [(hinner i).choose_spec.2]
        exact certificateComplexityAt_le_certificateComplexity g _
    _ = S.card * certificateComplexity g := by rw [Finset.sum_const, smul_eq_mul]
    _ = certificateComplexityAt f y * certificateComplexity g := by rw [hScard]
    _ ≤ certificateComplexity f * certificateComplexity g :=
        Nat.mul_le_mul_right _ (certificateComplexityAt_le_certificateComplexity f y)

/-- Joint-hypothesis non-vacuity witness for **Corollary `lift_intro`**:
instantiating `fmbs_le_rpow_of_submultiplicative_not` with the canonical submultiplicative measure
`M(f) := (certificateComplexity f : ℝ)` recovers `fmbs(f) ≤ C(f)` on every Boolean function `f`
(including non-degenerate `gssFun 4` with `6 ≤ mbs(gssFun 4)` and `12 ≤ fmbs(gssFun 4)`). -/
theorem lift_intro_witness_certificateComplexity {n : ℕ} (f : BooleanFunction n) :
    fractionalMonotoneBlockSensitivity f ≤ (certificateComplexity f : ℝ) := by
  have h := fmbs_le_rpow_of_submultiplicative_not
    (M := fun {k} (g : BooleanFunction k) ↦ (certificateComplexity g : ℝ))
    (C := 1) (α := 1) (K := 1)
    (fun g ↦ Nat.cast_nonneg _)
    (fun e g ↦ by exact_mod_cast certificateComplexity_reindexFun e g)
    (fun g₁ g₂ ↦ by exact_mod_cast certificateComplexity_blockCompose_le g₁ g₂)
    zero_lt_one zero_le_one zero_lt_one
    (fun g ↦ by rw [certificateComplexity_not, one_mul])
    (fun g ↦ by
      rw [one_mul, Real.rpow_one]
      exact_mod_cast (monotoneBlockSensitivity_le_monotoneCertificate g).trans
        (monotoneCertificate_le_certificateComplexity g))
    f
  simpa using h

/-- Joint-hypothesis non-vacuity witness for **Theorem `s(f)-deg`**:
instantiating `sensitivity_le_const_mul_degree_rpow_of_mbs_le_log_sparsity_rpow` with `α = 2` via
the unconditional KLMY bound `monotoneBlockSensitivity_le_eight_mul_clog_sparsity_sq` yields
`∃ C' > 0, ∀ f, s(f) ≤ C' · deg(f)^2`. -/
theorem sensitivity_deg_witness_quadratic :
    ∃ C' : ℝ, 0 < C' ∧ ∀ {n : ℕ} (f : BooleanFunction n),
      (sensitivity f : ℝ) ≤ C' * (QueryComplexity.degree f : ℝ) ^ (2 : ℝ) := by
  refine sensitivity_le_const_mul_degree_rpow_of_mbs_le_log_sparsity_rpow
    (α := 2) (C := 72 / (Real.log 2) ^ 2) fun {n} f hspar ↦ ?_
  have h1 : (monotoneBlockSensitivity f : ℝ) ≤
      8 * ((Nat.clog 2 (2 * sparsity f) : ℝ)) ^ 2 := by
    exact_mod_cast monotoneBlockSensitivity_le_eight_mul_clog_sparsity_sq f
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_ge1 : (1 : ℝ) ≤ Real.logb 2 (sparsity f : ℝ) := by
    have : Real.logb 2 (2 : ℝ) ≤ Real.logb 2 (sparsity f : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hspar)
    simpa [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using this
  have hclog_le : (Nat.clog 2 (2 * sparsity f) : ℝ) ≤ 3 * Real.logb 2 (sparsity f : ℝ) := by
    set c := Nat.clog 2 (2 * sparsity f) with hc_def
    have hc_pos : 1 ≤ c := by
      have hne : c ≠ 0 := by
        intro hc0
        have hle := Nat.le_pow_clog (by norm_num : 1 < 2) (2 * sparsity f)
        rw [← hc_def, hc0] at hle; omega
      omega
    have hlt : 2 ^ (c - 1) < 2 * sparsity f :=
      Nat.pow_pred_clog_lt_self 2 (by omega : 1 < 2 * sparsity f)
    have hlt_r : (2 : ℝ) ^ (c - 1) < 2 * (sparsity f : ℝ) := by exact_mod_cast hlt
    have hlog_lt : ((c - 1 : ℕ) : ℝ) < Real.logb 2 (2 * (sparsity f : ℝ)) := by
      have h := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hlt_r
      rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at h
    have hlog_mul : Real.logb 2 (2 * (sparsity f : ℝ)) = 1 + Real.logb 2 (sparsity f : ℝ) := by
      rw [Real.logb_mul (by norm_num) (by positivity),
        Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    have hc_cast : ((c - 1 : ℕ) : ℝ) = (c : ℝ) - 1 := by
      rw [Nat.cast_sub hc_pos, Nat.cast_one]
    linarith
  have hclog_nn : (0 : ℝ) ≤ (Nat.clog 2 (2 * sparsity f) : ℝ) := Nat.cast_nonneg _
  rw [Real.rpow_two]
  calc (monotoneBlockSensitivity f : ℝ)
      ≤ 8 * (Nat.clog 2 (2 * sparsity f) : ℝ) ^ 2 := h1
    _ ≤ 8 * (3 * Real.logb 2 (sparsity f : ℝ)) ^ 2 := by gcongr
    _ = 72 / (Real.log 2) ^ 2 * (Real.log (sparsity f : ℝ)) ^ 2 := by
        rw [Real.logb]; ring

end Papers.arxiv_2406_07859
